// budget.hpp -- native twin of core/budget.py (exact semantics).
//
//   Python                               C++
//   Budget(limit, deadline, stop, ce)    Budget(has_limit, limit, has_deadline, deadline, ce)
//   b.tick(units) -> bool                b.tick(units)
//   b.exhausted()                        b.exhausted()
//   b.child(limit)                       b.child(has_limit, limit)
//   b.used / b.limit                     b.used / b.limit (has_limit false == None)
//
// The deadline is a time.monotonic() value; it is polled (CLOCK_MONOTONIC, converted to
// seconds exactly as CPython's _PyTime_AsSecondsDouble does) only every check_every ticks.
// An optional stop hook (a C function pointer) is polled with the clock, like Python's
// ``stop`` callable; the Python binding uses it to call a Python ``stop`` when one is set.
#pragma once

#include <cstdint>
#include <ctime>

namespace xf {

// time.monotonic() bit for bit (CPython 3.12 on Linux: clock_gettime(CLOCK_MONOTONIC) in ns,
// then _PyTime_AsSecondsDouble).
inline double monotonic_seconds() {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    int64_t t = static_cast<int64_t>(ts.tv_sec) * 1000000000LL + ts.tv_nsec;
    volatile double d;
    if (t % 1000000000LL == 0) {
        d = static_cast<double>(t / 1000000000LL);
    } else {
        d = static_cast<double>(t);
        d /= 1e9;
    }
    return d;
}

class Budget {
public:
    bool has_limit = false;
    int64_t limit = 0;
    int64_t used = 0;
    bool has_deadline = false;
    double deadline = 0.0;
    int64_t check_every = 128;
    int64_t next_check = 128;
    bool expired = false;
    // Optional stop hook: returns true to expire the budget (polled after the deadline).
    bool (*stop_fn)(void*) = nullptr;
    void* stop_ctx = nullptr;

    Budget() = default;
    Budget(bool has_limit_, int64_t limit_, bool has_deadline_ = false, double deadline_ = 0.0,
           int64_t check_every_ = 128)
        : has_limit(has_limit_), limit(limit_), has_deadline(has_deadline_), deadline(deadline_),
          check_every(check_every_), next_check(check_every_) {}

    // Spend ``units``; true while the budget lasts (false once the work limit is reached,
    // including by this tick, or a poll has seen the deadline / stop hook).
    bool tick(int64_t units = 1) {
        used += units;
        if (has_limit && used >= limit) return false;
        if (used >= next_check) {
            next_check = used + check_every;
            poll();
        }
        return !expired;
    }

    bool exhausted() const { return expired || (has_limit && used >= limit); }

    // A sub-budget of at most ``limit_`` units (has_limit_ false: what remains here), sharing
    // the deadline and stop hook.  Work spent in the child is not charged here.
    Budget child(bool has_limit_, int64_t limit_) const {
        bool hl = has_limit_;
        int64_t lim = limit_;
        if (has_limit) {
            int64_t remaining = limit - used;
            if (remaining < 0) remaining = 0;
            if (!hl) {
                hl = true;
                lim = remaining;
            } else if (remaining < lim) {
                lim = remaining;
            }
        }
        Budget sub(hl, lim, has_deadline, deadline, check_every);
        sub.stop_fn = stop_fn;
        sub.stop_ctx = stop_ctx;
        sub.expired = expired;
        return sub;
    }

private:
    void poll() {
        if (has_deadline && monotonic_seconds() >= deadline) {
            expired = true;
        } else if (stop_fn != nullptr && stop_fn(stop_ctx)) {
            expired = true;
        }
    }
};

}  // namespace xf
