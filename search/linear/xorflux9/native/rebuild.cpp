// rebuild.cpp -- see rebuild.hpp.  Line references "py:" are to moves/rebuild.py.
#include "rebuild.hpp"

#include "moves.hpp"

#include <algorithm>
#include <climits>
#include <stdexcept>

namespace xf {
namespace rb {

namespace {
constexpr int32_t kAbsent = INT32_MIN;

inline Slot other(const ValueSet& st, Slot v, Slot a) {
    Slot b = st.slot_of(st.mask(v) ^ st.mask(a));
    if (b < 0) throw std::logic_error("rebuild: recipe operand not in U");
    return b;
}
}  // namespace

// ------------------------------------------------------------------------------ helpers
Value clip_masks(std::vector<Mask> values, int64_t limit) {
    std::sort(values.begin(), values.end());
    Value out = Value::list();
    for (size_t i = 0; i < values.size(); ++i) {
        if (static_cast<int64_t>(values.size()) > limit && static_cast<int64_t>(i) >= limit) break;
        out.append(Value::mask(values[i]));
    }
    return out;
}

void diff_fields_into(Value& trace, const std::vector<Mask>& added, const std::vector<Mask>& removed,
                      int64_t limit) {
    trace["removed"] = clip_masks(removed, limit);
    trace["added"] = clip_masks(added, limit);
    trace["n_removed"] = static_cast<int64_t>(removed.size());
    trace["n_added"] = static_cast<int64_t>(added.size());
}

void helpers_of(const ValueSet& st, std::vector<Mask>& out) {
    out.clear();
    for (Slot s : st.sorted_values())
        if (!st.is_target(s)) out.push_back(st.mask(s));
}

void commit_choice(ValueSet& st, const std::vector<Mask>& chosen) {
    TempMaskSet keep;
    for (const Mask& m : chosen) keep.insert(m);
    st.retain(keep);
    st.trim();
}

void recipes_within(const ValueSet& st, const std::vector<Slot>& chosen, Recipes& out) {
    // py: for v in chosen: the smallest operand a (ascending sorted(tri[v])) of a recipe whose
    // operands are both chosen-or-input and strictly below level[v].  The condition is symmetric
    // in (a, v ^ a), so it is the minimum of min(x, y) over the qualifying recipes.
    out.clear();
    std::vector<uint8_t> in(st.slot_capacity(), 0);
    for (Slot s : chosen) in[static_cast<size_t>(s)] = 1;
    for (Slot v : chosen) {
        int32_t lv = st.level(v);
        if (lv < 0) continue;
        Slot best = -1;
        st.for_each_recipe(v, [&](Slot x, Slot y) {
            if (!(in[static_cast<size_t>(x)] || st.is_input(x))) return;
            if (!(in[static_cast<size_t>(y)] || st.is_input(y))) return;
            int32_t lx = st.level(x), ly = st.level(y);
            if (lx < 0 || ly < 0 || lx >= lv || ly >= lv) return;
            Slot a = st.mask(x) < st.mask(y) ? x : y;
            if (best < 0 || st.mask(a) < st.mask(best)) best = a;
        });
        if (best >= 0) out.emplace_back(v, best);
    }
}

void witness_recipes(const ValueSet& st, Recipes& out) {
    out.clear();
    std::vector<Slot> live;
    st.live(live);
    for (Slot v : live) out.emplace_back(v, st.par(v));
}

int min_depth_of(const ValueSet& st) {
    int best = 0;
    for (const Mask& r : st.targets()) {
        if (r.is_zero()) continue;
        uint64_t w = static_cast<uint64_t>(r.popcount() - 1);
        int bl = PyRandom::bit_length(w);
        if (bl > best) best = bl;
    }
    return best;
}

Value ReconStats::to_value() const {
    Value d = Value::dict();
    d["states"] = states;
    d["completions"] = completions;
    d["improving"] = improving;
    d["baseline"] = has_baseline ? Value(baseline) : Value();
    d["gates"] = has_gates ? Value(gates) : Value();
    d["state_limit"] = state_limit;
    d["budget_hit"] = budget_hit;
    return d;
}

// ------------------------------------------------------------------------------ beam internals
const std::vector<std::pair<Slot, Slot>>& Reconstructor::alts_range(Slot m, uint32_t& b, uint32_t& e) {
    // py alts_of: sorted (x, y), x < y, over levelled values (memoised per call)
    if (alts_idx_.has(m)) {
        b = alts_idx_.at(m).first;
        e = alts_idx_.at(m).second;
        return alts_pool_;
    }
    const ValueSet& st = *st_;
    b = static_cast<uint32_t>(alts_pool_.size());
    st.for_each_recipe(m, [&](Slot x, Slot y) {
        if (st.level(x) < 0 || st.level(y) < 0) return;
        if (st.mask(y) < st.mask(x)) std::swap(x, y);
        alts_pool_.emplace_back(x, y);
    });
    e = static_cast<uint32_t>(alts_pool_.size());
    std::sort(alts_pool_.begin() + b, alts_pool_.begin() + e,
              [&st](const std::pair<Slot, Slot>& p, const std::pair<Slot, Slot>& q) {
                  return st.mask(p.first) < st.mask(q.first);
              });
    alts_idx_.set(m, {b, e});
    return alts_pool_;
}

bool Reconstructor::mincost(Slot m, int32_t& out) {
    // py mincost(m, needed): needed is nd_
    const ValueSet& st = *st_;
    const int32_t lim = nd_.at(m) - 1;
    uint32_t b, e;
    alts_range(m, b, e);
    bool found = false;
    int32_t bestc = 0;
    for (uint32_t i = b; i < e; ++i) {
        Slot x = alts_pool_[i].first, y = alts_pool_[i].second;
        if (st.level(x) > lim || st.level(y) > lim) continue;
        int32_t c = static_cast<int32_t>(!st.is_input(x) && !nd_.has(x)) +
                    static_cast<int32_t>(!st.is_input(y) && !nd_.has(y));
        if (!found || c < bestc) {
            found = true;
            bestc = c;
            if (c == 0) break;
        }
    }
    out = bestc;
    return found;
}

bool Reconstructor::evaluate(bool use_chosen, const Slot* inc, Result& out) {
    // py _evaluate: same DFS order (targets in order, LIFO stack, operands (a, v ^ a))
    const ValueSet& st = *st_;
    dep_.reset(cap_slots_);
    grey_.reset(cap_slots_);
    out.rec.clear();
    int64_t ndep = 0;
    int64_t top = 0;
    for (Slot t : targets_) {
        if (dep_.has(t)) continue;
        stack_.clear();
        stack_.push_back(t);
        while (!stack_.empty()) {
            Slot v = stack_.back();
            if (dep_.has(v)) {
                stack_.pop_back();
                continue;
            }
            Slot a = -1;
            if (use_chosen && ch_.has(v)) a = ch_.at(v);
            if (a < 0 && inc != nullptr) a = inc[static_cast<size_t>(v)];
            if (a < 0) {
                a = st.par(v);
                if (a < 0) return false;
            }
            Slot b = other(st, v, a);
            if (grey_.has(v)) {
                int32_t da = st.is_input(a) ? 0 : dep_.at(a);
                int32_t db = st.is_input(b) ? 0 : dep_.at(b);
                int32_t d = 1 + (da > db ? da : db);
                if (d > deadline_) return false;
                dep_.set(v, d);
                ++ndep;
                out.rec.emplace_back(v, a);
                if (d > top) top = d;
                grey_.erase(v);
                stack_.pop_back();
                continue;
            }
            grey_.set(v, 1);
            const Slot ps[2] = {a, b};
            for (Slot p : ps) {
                if (!st.is_input(p) && !dep_.has(p)) {
                    if (grey_.has(p)) return false;
                    stack_.push_back(p);
                }
            }
        }
    }
    out.count = ndep;
    out.depth = top;
    return true;
}

void Reconstructor::build_completer(Completer& c, const Recipes* inc) {
    // py _Completer.__init__
    const ValueSet& st = *st_;
    c.has_inc = inc != nullptr;
    if (c.has_inc) {
        c.inc.assign(cap_slots_, -1);
        for (const auto& r : *inc) c.inc[static_cast<size_t>(r.first)] = r.second;
    } else {
        c.inc.clear();
    }
    c.ref.assign(cap_slots_, 0);
    c.count = 0;
    c.valid = true;
    cstack_.clear();
    for (Slot t : targets_) cstack_.push_back(t);
    while (!cstack_.empty()) {
        Slot x = cstack_.back();
        cstack_.pop_back();
        if (st.is_input(x)) continue;
        int32_t r = c.ref[static_cast<size_t>(x)];
        c.ref[static_cast<size_t>(x)] = r + 1;
        if (r) continue;
        ++c.count;
        Slot a = default_of(c, x);
        if (a < 0) {
            c.valid = false;
            break;
        }
        cstack_.push_back(a);
        cstack_.push_back(other(st, x, a));
    }
}

bool Reconstructor::count_with(const Completer& c, const Recipes& order, Slot xv, Slot xa, int64_t& n) {
    // py _Completer.count_with(chosen): chosen = ch_, iterated in insertion order (order + (xv, xa))
    if (!c.valid) return false;
    const ValueSet& st = *st_;
    delta_.reset(cap_slots_);
    counted_.reset(cap_slots_);
    n = c.count;
    const size_t total = order.size() + 1;
    for (size_t i = 0; i < total; ++i) {
        Slot v = i < order.size() ? order[i].first : xv;
        Slot a_new = i < order.size() ? order[i].second : xa;
        if (a_new == default_of(c, v)) continue;
        int32_t r = delta_.has(v) ? delta_.at(v) : c.ref[static_cast<size_t>(v)];
        if (r == 0) continue;
        Slot a_old = counted_.has(v) ? counted_.at(v) : default_of(c, v);
        if (a_old == a_new) continue;
        counted_.set(v, a_new);
        cstack_.clear();
        cstack_.push_back(a_new);
        cstack_.push_back(other(st, v, a_new));
        while (!cstack_.empty()) {
            Slot x = cstack_.back();
            cstack_.pop_back();
            if (st.is_input(x)) continue;
            int32_t rx = delta_.has(x) ? delta_.at(x) : c.ref[static_cast<size_t>(x)];
            delta_.set(x, rx + 1);
            if (rx) continue;
            ++n;
            Slot a = ch_.has(x) ? ch_.at(x) : default_of(c, x);
            if (a < 0) return false;
            counted_.set(x, a);
            cstack_.push_back(a);
            cstack_.push_back(other(st, x, a));
        }
        if (a_old < 0) throw std::logic_error("rebuild: completer lost a recipe");
        cstack_.clear();
        cstack_.push_back(a_old);
        cstack_.push_back(other(st, v, a_old));
        while (!cstack_.empty()) {
            Slot x = cstack_.back();
            cstack_.pop_back();
            if (st.is_input(x)) continue;
            int32_t rx = (delta_.has(x) ? delta_.at(x) : c.ref[static_cast<size_t>(x)]) - 1;
            delta_.set(x, rx);
            if (rx) continue;
            --n;
            Slot a;
            if (counted_.has(x)) {
                a = counted_.at(x);
                counted_.erase(x);
            } else {
                a = default_of(c, x);
            }
            if (a < 0) throw std::logic_error("rebuild: completer lost a recipe");
            cstack_.push_back(a);
            cstack_.push_back(other(st, x, a));
        }
    }
    return true;
}

bool Reconstructor::two_cycle(const Completer& c, const Recipes& order, Slot xv, Slot xa) {
    // py _two_cycle(chosen, fill.default, iset)
    const ValueSet& st = *st_;
    const size_t total = order.size() + 1;
    for (size_t i = 0; i < total; ++i) {
        Slot v = i < order.size() ? order[i].first : xv;
        Slot a = i < order.size() ? order[i].second : xa;
        const Slot ps[2] = {a, other(st, v, a)};
        for (Slot p : ps) {
            if (st.is_input(p)) continue;
            Slot b = ch_.has(p) ? ch_.at(p) : default_of(c, p);
            if (b < 0) continue;
            if (b == v || (st.mask(p) ^ st.mask(b)) == st.mask(v)) return true;
        }
    }
    return false;
}

bool Reconstructor::reaches(Slot x, Slot y, Slot goal) {
    // py _reaches(chosen, (x, y), goal, iset) over the branch's chosen (ch_)
    const ValueSet& st = *st_;
    seen_r_.reset(cap_slots_);
    stack_.clear();
    if (!st.is_input(x)) stack_.push_back(x);
    if (!st.is_input(y)) stack_.push_back(y);
    while (!stack_.empty()) {
        Slot u = stack_.back();
        stack_.pop_back();
        if (u == goal) return true;
        if (seen_r_.has(u)) continue;
        seen_r_.set(u, 1);
        if (ch_.has(u)) {
            Slot a = ch_.at(u);
            if (!st.is_input(a)) stack_.push_back(a);
            Slot b = other(st, u, a);
            if (!st.is_input(b)) stack_.push_back(b);
        }
    }
    return false;
}

// ------------------------------------------------------------------------------ reconstruct
bool Reconstructor::run(ValueSet& st, PyRandom& rng, const DeadlineParams& params, Budget& budget, int cap,
                        const std::vector<double>* pref, const std::vector<const Recipes*>& incumbents,
                        std::vector<Slot>& out, ReconStats& stats) {
    st_ = &st;
    pref_ = pref;
    cap_slots_ = st.slot_capacity();
    out.clear();
    stats = ReconStats();
    targets_.clear();
    for (const Mask& t : st.targets()) {
        if (t.is_zero() || st.is_input_mask(t)) continue;
        Slot s = st.slot_of(t);
        if (s < 0) throw std::logic_error("rebuild: target not in U");
        targets_.push_back(s);
    }
    deadline_ = cap >= 0 ? static_cast<int64_t>(cap) : static_cast<int64_t>(st.universe());
    for (Slot t : targets_) {
        int32_t lt = st.level(t);
        if (lt < 0 || lt > deadline_) return false;
    }

    // ---- starting best: the live witness DAG, then any better incumbent
    Result best;
    {
        std::vector<Slot> live;
        st.live(live);
        best.count = static_cast<int64_t>(live.size());
        int64_t md = 0;
        for (Slot t : targets_)
            if (st.level(t) > md) md = st.level(t);
        best.depth = md;
        for (Slot v : live) best.rec.emplace_back(v, st.par(v));
    }
    incarr_.assign(cap_slots_, -1);
    for (const Recipes* inc : incumbents) {
        for (const auto& r : *inc) incarr_[static_cast<size_t>(r.first)] = r.second;
        Result cand;
        if (evaluate(false, incarr_.data(), cand) &&
            (cand.count < best.count || (cand.count == best.count && cand.depth < best.depth)))
            best = std::move(cand);
        for (const auto& r : *inc) incarr_[static_cast<size_t>(r.first)] = -1;
    }
    stats.has_baseline = true;
    stats.baseline = best.count;
    auto finish_best = [&]() {
        out.clear();
        for (const auto& r : best.rec) out.push_back(r.first);
    };
    if (targets_.empty() || params.max_states <= 0) {
        stats.has_gates = true;
        stats.gates = best.count;
        finish_best();
        return true;
    }

    alts_idx_.reset(cap_slots_);
    alts_pool_.clear();

    // ---- root branch
    std::vector<Branch> beam(1);
    {
        Branch& root = beam[0];
        nd_.reset(cap_slots_);
        for (Slot t : targets_) {
            root.needed.emplace_back(t, static_cast<int32_t>(deadline_));
            nd_.set(t, static_cast<int32_t>(deadline_));
        }
        const uint64_t hd = py_hash_int(deadline_);
        for (Slot t : targets_) root.sig ^= py_hash_tuple3(1, py_hash_mask(st.mask(t)), hd);
        for (Slot t : targets_) {
            int32_t c;
            if (!mincost(t, c)) {
                stats.has_gates = true;
                stats.gates = best.count;
                finish_best();
                return true;
            }
            root.mc.emplace_back(t, c);
            root.mcsum += c;
        }
        std::vector<double> pv;
        for (Slot t : targets_) pv.push_back(pref_of(t));
        root.prefsum = py_sum(pv);
    }

    std::unordered_set<uint64_t> seen;
    int64_t states = 0, completions = 0, improving = 0;
    const int64_t max_states = params.max_states;
    const int64_t width = params.beam_width;
    const double lookahead = params.lookahead;
    const int64_t head = params.complete_head * width;
    const int64_t every = params.complete_every;
    if (every <= 0) throw std::invalid_argument("rebuild: complete_every must be >= 1");
    bool halted = false;

    Completer fill_base;
    build_completer(fill_base, nullptr);
    std::shared_ptr<Completer> fill_best = std::make_shared<Completer>();
    build_completer(*fill_best, &best.rec);

    auto consider = [&](Result& r) {
        if (r.count < best.count || (r.count == best.count && r.depth < best.depth)) {
            best = r;
            ++improving;
            fill_best = std::make_shared<Completer>();
            build_completer(*fill_best, &best.rec);
        }
    };
    Result scratch;
    auto complete = [&](const Recipes& order, Slot xv, Slot xa) {
        // py complete(chosen): for fill in (fill_best, fill_base) -- the tuple is built once
        std::shared_ptr<Completer> fb = fill_best;
        const Completer* fills[2] = {fb.get(), &fill_base};
        for (const Completer* fill : fills) {
            int64_t c;
            if (count_with(*fill, order, xv, xa, c) && c < best.count && !two_cycle(*fill, order, xv, xa)) {
                if (evaluate(true, fill->has_inc ? fill->inc.data() : nullptr, scratch)) consider(scratch);
            }
        }
    };

    std::vector<size_t> idx;
    while (!beam.empty() && states < max_states && !halted) {
        children_.clear();
        nmods_.clear();
        mmods_.clear();
        for (size_t bi = 0; bi < beam.size(); ++bi) {
            if (states >= max_states || halted) break;
            const Branch& B = beam[bi];
            ch_.reset(cap_slots_);
            for (const auto& r : B.chosen) ch_.set(r.first, r.second);
            if (B.mc.empty()) {
                ++completions;
                if (evaluate(true, nullptr, scratch)) consider(scratch);
                continue;
            }
            nd_.reset(cap_slots_);
            for (const auto& r : B.needed) nd_.set(r.first, r.second);
            nd_size_ = B.needed.size();
            mcm_.reset(cap_slots_);
            for (const auto& r : B.mc) mcm_.set(r.first, r.second);
            // value = min(rk.values())[2]: rk[m] = (needed[m] - level[m], -level[m], m)
            Slot value = -1;
            int64_t k1 = 0, k2 = 0;
            for (const auto& r : B.mc) {
                Slot m = r.first;
                int64_t lm = st.level(m);
                int64_t a1 = nd_.at(m) - lm, a2 = -lm;
                if (value < 0 || a1 < k1 || (a1 == k1 && (a2 < k2 || (a2 == k2 && st.mask(m) < st.mask(value))))) {
                    value = m;
                    k1 = a1;
                    k2 = a2;
                }
            }
            const int32_t pd = nd_.at(value) - 1;
            uint32_t ab, ae;
            alts_range(value, ab, ae);
            choices_.clear();
            for (uint32_t i = ab; i < ae; ++i) {
                const auto& p = alts_pool_[i];
                if (st.level(p.first) <= pd && st.level(p.second) <= pd) choices_.push_back(p);
            }
            rng.shuffle(choices_);
            // choices.sort(key=rank_pair): (new demands, their pref sum, max operand level), stable
            {
                const size_t nc = choices_.size();
                std::vector<std::pair<std::pair<int64_t, double>, int32_t>> keys(nc);
                for (size_t i = 0; i < nc; ++i) {
                    Slot x = choices_[i].first, y = choices_[i].second;
                    int64_t c = 0;
                    double s = 0.0;
                    if (!st.is_input(x) && !nd_.has(x)) {
                        c += 1;
                        s += pref_of(x);
                    }
                    if (!st.is_input(y) && !nd_.has(y)) {
                        c += 1;
                        s += pref_of(y);
                    }
                    int32_t lx = st.level(x), ly = st.level(y);
                    keys[i] = {{c, s}, lx > ly ? lx : ly};
                }
                idx.resize(nc);
                for (size_t i = 0; i < nc; ++i) idx[i] = i;
                std::stable_sort(idx.begin(), idx.end(), [&keys](size_t a, size_t b) {
                    const auto& ka = keys[a];
                    const auto& kb = keys[b];
                    if (ka.first.first != kb.first.first) return ka.first.first < kb.first.first;
                    if (ka.first.second != kb.first.second) return ka.first.second < kb.first.second;
                    return ka.second < kb.second;
                });
            }
            const size_t nchoices = idx.size();
            std::vector<std::pair<Slot, Slot>> sorted_choices(nchoices);
            for (size_t i = 0; i < nchoices; ++i) sorted_choices[i] = choices_[idx[i]];

            for (const auto& choice : sorted_choices) {
                const Slot x = choice.first, y = choice.second;
                if (states >= max_states) break;
                ++states;
                if (!budget.tick(1)) {
                    halted = true;
                    stats.budget_hit = true;
                    break;
                }
                if (reaches(x, y, value)) continue;

                // ---- extend (scratch edits are undone at the end of the child)
                ch_.set(value, x);
                nd_undo_.clear();
                mc_undo_.clear();
                nd_changed_.clear();
                nd_chg_mark_.reset(cap_slots_);
                changed_.clear();
                size_t nd_size2 = nd_size_;
                uint64_t sig2 = B.sig ^ py_hash_tuple3(0, py_hash_mask(st.mask(value)), py_hash_mask(st.mask(x)));
                bool ok = true;
                queue_.clear();
                queue_.push_back(value);
                while (!queue_.empty() && ok) {
                    Slot node = queue_.back();
                    queue_.pop_back();
                    if (!ch_.has(node)) continue;
                    Slot an = ch_.at(node);
                    int32_t ndl = nd_.at(node) - 1;
                    const Slot ps[2] = {an, other(st, node, an)};
                    for (Slot p : ps) {
                        if (st.is_input(p)) {
                            if (ndl < 0) {
                                ok = false;
                                break;
                            }
                            continue;
                        }
                        int32_t lp = st.level(p);
                        if (lp < 0 || lp > ndl) {
                            ok = false;
                            break;
                        }
                        const bool present = nd_.has(p);
                        const int32_t prev = present ? nd_.at(p) : kAbsent;
                        if (!present || ndl < prev) {
                            nd_undo_.emplace_back(p, prev);
                            nd_.set(p, ndl);
                            if (!present) ++nd_size2;
                            if (nd_chg_mark_.has(p) == false) {
                                nd_chg_mark_.set(p, 1);
                                nd_changed_.push_back(p);
                            }
                            const uint64_t hp = py_hash_mask(st.mask(p));
                            if (present) sig2 ^= py_hash_tuple3(1, hp, py_hash_int(prev));
                            sig2 ^= py_hash_tuple3(1, hp, py_hash_int(ndl));
                            changed_.emplace_back(p, prev);
                            if (ch_.has(p)) queue_.push_back(p);
                        }
                    }
                }
                auto undo = [&]() {
                    for (size_t i = mc_undo_.size(); i-- > 0;) {
                        if (mc_undo_[i].second == kAbsent) mcm_.erase(mc_undo_[i].first);
                        else mcm_.set(mc_undo_[i].first, mc_undo_[i].second);
                    }
                    for (size_t i = nd_undo_.size(); i-- > 0;) {
                        if (nd_undo_[i].second == kAbsent) nd_.erase(nd_undo_[i].first);
                        else nd_.set(nd_undo_[i].first, nd_undo_[i].second);
                    }
                    ch_.erase(value);
                };
                if (!ok) {
                    undo();
                    continue;
                }
                if (static_cast<int64_t>(nd_size2) > best.count) {
                    undo();
                    continue;
                }
                if (seen.count(sig2)) {
                    undo();
                    continue;
                }
                seen.insert(sig2);
                const int64_t pending_left = static_cast<int64_t>(nd_size2) - static_cast<int64_t>(B.chosen.size() + 1);
                if (pending_left == 0) {
                    completions += 1;
                    if (evaluate(true, nullptr, scratch)) consider(scratch);
                    undo();
                    continue;
                }
                if (states <= head || states % every == 0) {
                    completions += 2;
                    complete(B.chosen, value, x);
                }
                // ---- incremental look-ahead
                const size_t mm0 = mmods_.size();
                int64_t mcsum2 = B.mcsum - mcm_.at(value);
                mc_undo_.emplace_back(value, mcm_.at(value));
                mcm_.erase(value);
                double prefsum2 = B.prefsum;
                touch_.clear();
                for (const auto& cp : changed_) {
                    Slot p = cp.first;
                    if (!ch_.has(p)) touch_.push_back(p);
                    if (cp.second == kAbsent) {
                        prefsum2 += pref_of(p);
                        // touch.extend(tri[p]): order-free below (see the notes in the report)
                        st.for_each_recipe(p, [this](Slot a, Slot b) {
                            touch_.push_back(a);
                            touch_.push_back(b);
                        });
                    }
                }
                for (Slot m : touch_) {
                    if (ch_.has(m) || !nd_.has(m)) continue;
                    int32_t c;
                    if (!mincost(m, c)) {
                        ok = false;
                        break;
                    }
                    if (!mcm_.has(m)) {
                        mcsum2 += c;
                        mc_undo_.emplace_back(m, kAbsent);
                    } else {
                        mcsum2 += c - mcm_.at(m);
                        mc_undo_.emplace_back(m, mcm_.at(m));
                    }
                    mcm_.set(m, c);
                    mmods_.emplace_back(m, c);
                }
                if (!ok) {
                    mmods_.resize(mm0);
                    undo();
                    continue;
                }
                Child ch;
                ch.s0 = static_cast<double>(nd_size2) + lookahead * static_cast<double>(mcsum2);
                ch.s1 = static_cast<int64_t>(nd_size2);
                ch.s2 = prefsum2;
                ch.s3 = rng.random();
                ch.parent = bi;
                ch.value = value;
                ch.x = x;
                ch.nmod0 = static_cast<uint32_t>(nmods_.size());
                for (Slot p : nd_changed_) nmods_.emplace_back(p, nd_.at(p));
                ch.nmod1 = static_cast<uint32_t>(nmods_.size());
                ch.mmod0 = static_cast<uint32_t>(mm0);
                ch.mmod1 = static_cast<uint32_t>(mmods_.size());
                ch.sig = sig2;
                ch.mcsum = mcsum2;
                ch.prefsum = prefsum2;
                children_.push_back(ch);
                undo();
            }
        }
        if (halted) break;
        // next_beam.sort(key=score), stable; keep the first ``width``
        idx.resize(children_.size());
        for (size_t i = 0; i < idx.size(); ++i) idx[i] = i;
        std::stable_sort(idx.begin(), idx.end(), [this](size_t a, size_t b) {
            const Child& A = children_[a];
            const Child& Bc = children_[b];
            if (A.s0 != Bc.s0) return A.s0 < Bc.s0;
            if (A.s1 != Bc.s1) return A.s1 < Bc.s1;
            if (A.s2 != Bc.s2) return A.s2 < Bc.s2;
            return A.s3 < Bc.s3;
        });
        size_t keep = idx.size();
        if (width >= 0 && static_cast<size_t>(width) < keep) keep = static_cast<size_t>(width);
        std::vector<Branch> nbeam(keep);
        for (size_t i = 0; i < keep; ++i) {
            const Child& C = children_[idx[i]];
            const Branch& P = beam[C.parent];
            Branch& N = nbeam[i];
            N.chosen = P.chosen;
            N.chosen.emplace_back(C.value, C.x);
            N.needed = P.needed;
            pos_.reset(cap_slots_);
            for (size_t k = 0; k < N.needed.size(); ++k) pos_.set(N.needed[k].first, static_cast<int32_t>(k));
            for (uint32_t k = C.nmod0; k < C.nmod1; ++k) {
                Slot p = nmods_[k].first;
                if (pos_.has(p)) {
                    N.needed[static_cast<size_t>(pos_.at(p))].second = nmods_[k].second;
                } else {
                    pos_.set(p, static_cast<int32_t>(N.needed.size()));
                    N.needed.push_back(nmods_[k]);
                }
            }
            N.mc.reserve(P.mc.size() + (C.mmod1 - C.mmod0));
            pos_.reset(cap_slots_);
            for (const auto& r : P.mc) {
                if (r.first == C.value) continue;
                pos_.set(r.first, static_cast<int32_t>(N.mc.size()));
                N.mc.push_back(r);
            }
            for (uint32_t k = C.mmod0; k < C.mmod1; ++k) {
                Slot m = mmods_[k].first;
                if (pos_.has(m)) {
                    N.mc[static_cast<size_t>(pos_.at(m))].second = mmods_[k].second;
                } else {
                    pos_.set(m, static_cast<int32_t>(N.mc.size()));
                    N.mc.push_back(mmods_[k]);
                }
            }
            N.sig = C.sig;
            N.mcsum = C.mcsum;
            N.prefsum = C.prefsum;
        }
        beam.swap(nbeam);
    }
    stats.states = states;
    stats.completions = completions;
    stats.improving = improving;
    stats.has_gates = true;
    stats.gates = best.count;
    stats.state_limit = states >= max_states;
    finish_best();
    return true;
}

}  // namespace rb

// ------------------------------------------------------------------------------ test hooks
// Function-level access for tests/test_native_lns_depth.py through the move-call path (no
// binding change).  Neither name is a Python move, so the engine never schedules them; they
// leave the state untouched.
//   "native.rebuild.reconstruct"  best_key = [cap or None, max_states, preferred, incumbents]
//       preferred: [[v, cost], ...] or None; incumbents: [[[v, a], ...], ...]
//       trace = {"chosen": sorted list or None, "stats": {...}}
//   "native.rebuild.greedy"       best_key = [noise, [[v, cost], ...]]
//       trace = {"chosen": sorted list or None}
namespace {

class TestReconstruct : public NativeMove {
public:
    explicit TestReconstruct(const Params& p) {
        params_.beam_width = p.get_int("moves.rebuild.beam_width");
        params_.lookahead = p.get_double("moves.rebuild.lookahead");
        params_.complete_head = p.get_int("moves.rebuild.complete_head");
        params_.complete_every = p.get_int("moves.rebuild.complete_every");
    }
    MoveResult propose(ValueSet& st, PyRandom& rng, Budget& budget, const MoveContextN& ctx) override {
        const auto& a = ctx.best_key.items();
        if (a.size() != 4) throw std::invalid_argument("reconstruct hook: 4 arguments");
        const int cap = a[0].is_none() ? -1 : static_cast<int>(a[0].as_int());
        rb::DeadlineParams P = params_;
        P.max_states = a[1].as_int();
        std::vector<double> pref;
        const bool has_pref = !a[2].is_none();
        if (has_pref) {
            pref.assign(st.slot_capacity(), 1.0);
            for (const Value& kv : a[2].items()) {
                Slot s = st.slot_of(kv.items()[0].as_mask());
                if (s >= 0) pref[static_cast<size_t>(s)] = kv.items()[1].as_double();
            }
        }
        std::vector<rb::Recipes> incs;
        for (const Value& inc : a[3].items()) {
            rb::Recipes r;
            for (const Value& kv : inc.items()) {
                Slot v = st.slot_of(kv.items()[0].as_mask());
                Slot x = st.slot_of(kv.items()[1].as_mask());
                if (v < 0 || x < 0) throw std::invalid_argument("reconstruct hook: incumbent value not in U");
                r.emplace_back(v, x);
            }
            incs.push_back(std::move(r));
        }
        std::vector<const rb::Recipes*> ip;
        for (const auto& r : incs) ip.push_back(&r);
        MoveResult res;
        const int64_t work0 = budget.used;
        std::vector<Slot> out;
        rb::ReconStats stats;
        bool got = recon_.run(st, rng, P, budget, cap, has_pref ? &pref : nullptr, ip, out, stats);
        if (got) {
            std::vector<Mask> m;
            for (Slot s : out) m.push_back(st.mask(s));
            res.trace["chosen"] = rb::clip_masks(m, INT64_MAX);
        } else {
            res.trace["chosen"] = Value();
        }
        res.trace["stats"] = stats.to_value();
        res.work = budget.used - work0;
        return res;
    }

private:
    rb::DeadlineParams params_;
    rb::Reconstructor recon_;
};

MoveResult test_greedy(ValueSet& st, PyRandom& rng, Budget& budget, const Params&, const MoveContextN& ctx) {
    const auto& a = ctx.best_key.items();
    if (a.size() != 2) throw std::invalid_argument("greedy hook: 2 arguments");
    std::vector<double> cost(st.slot_capacity(), 1.0);
    for (const Value& kv : a[1].items()) {
        Slot s = st.slot_of(kv.items()[0].as_mask());
        if (s >= 0) cost[static_cast<size_t>(s)] = kv.items()[1].as_double();
    }
    MoveResult res;
    const int64_t work0 = budget.used;
    std::vector<Slot> out;
    if (rb::greedy(st, cost, rng, a[0].as_double(), out)) {
        std::vector<Mask> m;
        for (Slot s : out) m.push_back(st.mask(s));
        res.trace["chosen"] = rb::clip_masks(m, INT64_MAX);
    } else {
        res.trace["chosen"] = Value();
    }
    res.work = budget.used - work0;
    return res;
}

}  // namespace

std::unique_ptr<NativeMove> make_test_reconstruct(const Params& p) {
    return std::unique_ptr<NativeMove>(new TestReconstruct(p));
}
std::unique_ptr<NativeMove> make_test_greedy(const Params& p) { return make_function_move<&test_greedy>(p); }

}  // namespace xf
