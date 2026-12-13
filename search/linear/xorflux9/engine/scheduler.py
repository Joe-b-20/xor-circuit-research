"""Move selection: which move the next proposal uses.

Role in the method (DESIGN.md section 2): every proposal starts with the scheduler picking a move
for the current phase.  The phase controller supplies one prior weight vector per phase (from the
moves' ``weight`` / ``burst_weight`` / ``repair_weight`` knobs); the scheduler turns it into
selection probabilities.  Weights are *cost shares*: a move with weight 1 of 10 gets about 10%
of the chain's time (``scheduler.cost``), not 10% of its proposals; the shares are divided by
each move's measured mean cost per proposal to pick the next move.

Modes (``scheduler.mode``):

``fixed``
    Cost shares are the normalised prior weights.
``adaptive`` (default)
    A bandit over moves.  Each move earns discounted *credit per unit of cost*: a chain-best
    improvement is worth ``reward_chain``, a worker-best improvement adds ``reward_worker``, a new
    frontier point ``reward_frontier``, and a kept neutral move that changed the state
    ``reward_neutral`` (plateau movement is the frequent, weak signal; best improvements are rare
    and strong).  Each move's rate is shrunk toward the fleet rate with ``prior_pulls`` pseudo
    pulls, and its probability is ``prior * (rate / mean rate) ** sensitivity``, capped at
    ``max_boost``, then mixed with a ``min_share`` floor so no applicable move starves.  Evidence:
    the framework campaigns spent 52.7% of CPU on engines that never improved anything under
    round-robin; a credit-driven share moves that CPU to the walk/LNS moves that did.

Tightness.  Improvements are not equally hard: the closer a point is to the best known one,
the longer the next step takes (2026-10-28, mean time at a worker-best level before the next
improvement: 4,393 s one gate above the best known point at that depth, 1,616 s two above,
827 s three, 272 s four, 80-200 s beyond).  So best-type rewards (chain, worker, frontier) are
multiplied by ``Tightness.weight(gates, depth)`` = max(``tight_base`` ** -gap, ``tight_floor``)
with gap = gates - G*(depth), G*(depth) the fewest gates of a ``scheduler.reference`` point
(the campaign's goals, e.g. the records) at that depth or shallower.  No reference: weight 1.

Cost (``scheduler.cost``) is what a proposal is charged.  ``seconds`` (default) is the measured
time of the proposal, the only unit comparable across moves: work units count different things
per move (a walk candidate test versus a vendored constructor trial), and charging them let a
40 ms structural proposal look as cheap as a 1 ms walk proposal.  ``work`` keeps the whole
trajectory, scheduler included, exactly replayable from a checkpoint, at the price of that bias.

Discounting is per unit of cost (``half_life`` seconds of the chain's time by default), not
per proposal: tight improvements come every 1,000-4,000 s, and a half-life of 5,000 proposals
(30-75 s) had forgotten them long before the next one.  ``half_life_proposals`` (v9, opt-in)
counts the half-life in proposals instead, so an engine faster than v8 keeps v8's memory per
proposal (``profiles/v9.toml``).  A growing global scale replaces
decaying every arm every step, so ``credit`` is O(1).  Probabilities are recomputed every ``refresh_every`` credits, and ``pick`` is one
``rng.random()`` plus a bisect over a cached cumulative list.

Move-mix fidelity (v9, all opt-in, defaults keep the behaviour above exactly).  Native moves run
faster than in v8 (3.0-11.8 times as many proposals per CPU-second over the 12 cases of
``bench9/results/v8-vs-v9-standard-2026-12-12.md``) while bridged ones (``structural.*``,
``depth3.anneal``) do not, so under ``cost = seconds`` the bridged moves keep their v8 share of
the *time* but get fewer proposals per walk proposal (structural.* about 0.04% of proposals in
v8 and 0.006% in v9 on MixColumns cap 4; epoch counts of the same runs, not kept at that
precision).  ``bridge_cost_divisor`` / ``cost_divisors`` price such moves in
v8-equivalent seconds (pricing only; the discount clock is untouched).  ``exhausted_proposals``
instead escalates: after that many proposals without a chain best, the plateau phase picks
with ``exhausted_families`` boosted (``EXHAUSTED`` phase priors).  ``cost_prior_pulls`` sets
the shrinkage of each move's mean cost separately from the reward shrinkage.

The burst phase uses its prior weights as given (near-uniform by construction) unless
``burst_adaptive`` is set: right after a new best every local move deserves a fair shot.  The
repair phase does too unless ``repair_adaptive``: credit learned on the plateau diluted
depth.repair's configured 0.8 share to a median 0.17-0.59 while repairing (2026-10-28).
"""
from __future__ import annotations

from bisect import bisect_right

from ..config.schema import Knob, Section

KNOBS = Section("scheduler", "Move selection per phase.", {
    "mode": Knob("adaptive", "adaptive: bandit on discounted credit per unit of cost (default). "
                 "fixed: normalised prior weights.", choices=("adaptive", "fixed")),
    "cost": Knob("seconds", "What a proposal is charged. seconds: measured proposal time "
                 "(comparable across moves). work: the move's work units (replayable "
                 "scheduling, but units differ between moves).", choices=("seconds", "work")),
    "reward_chain": Knob(1.0, "Credit for a new chain best.", min=0),
    "reward_worker": Knob(4.0, "Extra credit for a new worker best (the outcome that matters).",
                          min=0),
    "reward_frontier": Knob(1.0, "Extra credit for a new nondominated point.", min=0),
    "reward_neutral": Knob(0.01, "Credit for a kept neutral move that changed the state (weak "
                           "plateau-movement signal; 'accepted' alone measured nothing in v2/v3).",
                           min=0),
    "half_life": Knob(900.0, "Credit half-life in units of cost (seconds of the chain's time "
                      "with scheduler.cost = seconds).", min=1e-9),
    "half_life_proposals": Knob(0, "v9, opt-in: credit half-life in proposals instead of cost "
                                "units (every proposal advances the discount by one step, "
                                "whatever it cost; the cost still prices the moves). 0 = off: "
                                "half_life in cost units (v8). With scheduler.cost = seconds "
                                "v8's 900 s half-life held 900 s x v8's proposals/s: 0.20 M "
                                "(fox-mu8) to 3.1 M (4x4 GF(16) maps), geometric mean 0.97 M "
                                "over 54 production maps of the 2026-10/11 NIST batches; an "
                                "engine with 3.0-11.8 times as many proposals per second, "
                                "kept in seconds, would remember that many times more "
                                "proposals. profiles/v9.toml uses 1.0 M (DESIGN.md "
                                "section 6.1).", min=0),
    "prior_pulls": Knob(50.0, "Pseudo pulls at the mean rate that every move starts with; "
                        "larger values trust the configured weights longer.", min=0),
    "sensitivity": Knob(1.0, "Exponent on a move's rate relative to the mean rate.", min=0),
    "max_boost": Knob(10.0, "Cap on a move's rate relative to the mean rate.", min=1),
    "min_share": Knob(0.02, "Cost-share floor (fraction of the chain's time) for every move "
                      "with a nonzero prior in the phase.", min=0, max=1),
    "refresh_every": Knob(64, "Credits between probability recomputations.", min=1),
    "burst_adaptive": Knob(False, "Let credit reshape the burst phase too (default: burst uses "
                           "its near-uniform priors)."),
    "repair_adaptive": Knob(False, "Let credit reshape the repair phase too (default: repair "
                            "uses its priors, depth.repair first)."),
    "reference": Knob([], "Reference (gates, depth) points for tightness, e.g. the campaign's "
                      "goals: a list of [gates, depth]. Empty: every improvement weighs 1.",
                      kind=list),
    "tight_base": Knob(2.3, "Tightness weight per gate of gap: weight = base ** -gap (measured "
                       "x2.3 per gate in time-to-next-improvement, gaps 1-5).", min=1),
    "tight_floor": Knob(0.035, "Smallest tightness weight (gaps beyond ~4 took about equally "
                        "long: 80-200 s).", min=0, max=1),
    "bridge_cost_divisor": Knob(1.0, "v9, opt-in move-mix fidelity: on a native chain, a "
                                "proposal by a move without a native body (run through the "
                                "bridge at Python speed: structural.*, depth3.anneal) is "
                                "priced at its seconds / this divisor, i.e. in v8-equivalent "
                                "seconds next to native moves that run faster than in v8. "
                                "Pricing only: the discount clock still advances by the "
                                "measured cost. 1 = off (bridged moves then get fewer "
                                "proposals per walk proposal than in v8: structural.* 0.04% "
                                "of proposals in v8, 0.006% in v9, MixColumns cap 4, bench9 "
                                "runs of 2026-12-12, epoch counts not kept). Not benchmarked "
                                "for search quality. "
                                "Only with scheduler.cost = seconds.", min=1),
    "cost_divisors": Knob([], "v9, opt-in: per-move pricing divisors, a list of [move name, "
                          "divisor >= 1]; overrides bridge_cost_divisor for that move (any "
                          "backend). Empty: none.", kind=list),
    "cost_prior_pulls": Knob(None, "v9, opt-in: pseudo pulls of the fleet-mean cost in each "
                             "move's mean cost per proposal (the pricing of cost shares). None: "
                             "prior_pulls. With 50, a fresh 45 ms structural move is "
                             "priced near the 0.1 ms fleet mean for its first ~50-100 pulls and "
                             "takes 20-50% of a native chain's CPU for the first several "
                             "seconds of a worker; 1 prices it from its own measurements "
                             "almost at once.", min=0, kind=float, nullable=True),
    "exhausted_proposals": Knob(0, "v9, opt-in escalation: once the chain has spent this many "
                                "proposals since its last chain best (or start) without a new "
                                "one, the plateau phase uses its priors with the cost shares "
                                "of exhausted_families multiplied by exhausted_boost (the "
                                "bandit and floor still apply). Evidence (v8 campaign logs, "
                                "analysis not kept): plateaus are exhausted in 0.1-0.6M "
                                "proposals, and the long waits that ended in a drop ended "
                                "with one big move. 0 = off. Not benchmarked.", min=0),
    "exhausted_families": Knob(["lns", "structural"], "Move families (or full move names) "
                               "boosted by the exhausted-room escalation."),
    "exhausted_boost": Knob(4.0, "Prior cost-share multiplier for exhausted_families in an "
                            "exhausted room.", min=1),
})

#: Phase name the engine passes to ``pick`` in an exhausted plateau room (scheduler-only).
EXHAUSTED = "exhausted"


class Tightness:
    """Reward weight of an improvement landing at (gates, depth): see the module docstring."""

    def __init__(self, cfg):
        self.base = float(cfg.tight_base)
        self.floor = float(cfg.tight_floor)
        # Best gates at each reference depth, as (depth, gates) sorted by depth.
        best: dict[int, int] = {}
        for g, d in (tuple(p) for p in cfg.reference):
            best[int(d)] = min(int(g), best.get(int(d), int(g)))
        self.points = sorted(best.items())

    def weight(self, gates: int, depth: int) -> float:
        ref = None
        for d, g in self.points:
            if d > depth:
                break
            if ref is None or g < ref:
                ref = g
        if ref is None:
            return 1.0
        gap = gates - ref
        if gap <= 0:
            return 1.0
        return max(self.base ** -gap, self.floor)

PHASES = ("plateau", "burst", "repair")

# Rescale the discounted sums once the global scale passes this, long before float overflow.
_RESCALE_AT = 1e100


class Scheduler:
    """Selection probabilities per phase over a fixed list of moves.

    ``names`` lists the moves (index = arm).  ``priors`` maps each phase to a list of
    non-negative weights; a phase whose weights are all zero falls back to ``plateau``.
    """

    def __init__(self, cfg, names, priors, boosted=None):
        """``boosted``: per-move flags of the exhausted-room escalation (None: off)."""
        self.names = list(names)
        k = len(self.names)
        self.priors = {}
        for phase in PHASES:
            weights = [float(w) for w in priors.get(phase, priors["plateau"])]
            if len(weights) != k:
                raise ValueError(f"phase {phase}: {len(weights)} weights for {k} moves")
            if sum(weights) <= 0:
                weights = [float(w) for w in priors["plateau"]]
            self.priors[phase] = weights
        if sum(self.priors["plateau"]) <= 0:
            raise ValueError("every move has zero weight in the plateau phase")
        # Exhausted room: plateau priors with the boosted moves' shares multiplied.
        boost = float(cfg.get("exhausted_boost", 1.0) or 1.0)
        self.priors[EXHAUSTED] = [w * boost if boosted and boosted[i] else w
                                  for i, w in enumerate(self.priors["plateau"])]
        # Pricing divisors (1.0 = charge the measured cost); see set_divisor.
        self.div = [1.0] * k
        self.adaptive = cfg.mode == "adaptive"
        self.adaptive_phases = {"plateau", EXHAUSTED}
        if cfg.burst_adaptive:
            self.adaptive_phases.add("burst")
        if cfg.repair_adaptive:
            self.adaptive_phases.add("repair")
        self.r_chain = cfg.reward_chain
        self.r_worker = cfg.reward_worker
        self.r_frontier = cfg.reward_frontier
        self.r_neutral = cfg.reward_neutral
        # The discount clock: cost units (v8), or proposals with half_life_proposals (v9).
        hl_proposals = cfg.get("half_life_proposals", 0) or 0
        self.per_proposal = hl_proposals > 0
        self.decay = 0.5 ** (1.0 / (hl_proposals if self.per_proposal else cfg.half_life))
        self.prior_pulls = cfg.prior_pulls
        cpp = cfg.get("cost_prior_pulls", None)
        self.cost_prior_pulls = self.prior_pulls if cpp is None else float(cpp)
        self.sensitivity = cfg.sensitivity
        self.max_boost = cfg.max_boost
        self.min_share = cfg.min_share
        self.refresh_every = cfg.refresh_every
        # Discounted sums, stored multiplied by `scale` (true value = stored / scale).
        self.scale = 1.0
        self.inv_decay = 1.0 / self.decay
        self.R = [0.0] * k
        self.N = [0.0] * k
        self.W = [0.0] * k
        self.pulls = [0] * k            # undiscounted, for reports
        self._since_refresh = 0
        self._cum: dict[str, list[float]] = {}

    # -- hot path -------------------------------------------------------------------------
    def pick(self, phase: str, rng) -> int:
        """Index of the move for the next proposal."""
        cum = self._cum.get(phase)
        if cum is None:
            cum = self._cum[phase] = self._cumulative(phase)
        return bisect_right(cum, rng.random() * cum[-1])

    def pick_without(self, phase: str, rng, skip) -> int | None:
        """Index of a move drawn from ``phase``'s probabilities with the arms in ``skip``
        removed (one ``rng.random()``), or None when nothing else has probability
        (``engine.skip_futile``)."""
        cum = self._cum.get(phase)
        if cum is None:
            cum = self._cum[phase] = self._cumulative(phase)
        probs = [c - (cum[i - 1] if i else 0.0) for i, c in enumerate(cum)]
        total = sum(p for i, p in enumerate(probs) if i not in skip)
        if total <= 0.0:
            return None
        x = rng.random() * total
        acc = 0.0
        last = None
        for i, p in enumerate(probs):
            if i in skip or p <= 0.0:
                continue
            acc += p
            last = i
            if x < acc:
                return i
        return last

    def credit(self, idx: int, work: float, neutral: bool, chain: bool, worker: bool,
               frontier: bool, weight: float = 1.0) -> None:
        """Record the outcome of one proposal by move ``idx`` that cost ``work`` (seconds or
        work units, per ``scheduler.cost``; the engine passes the right one).  ``weight``
        scales the best-type rewards (the improvement's tightness)."""
        reward = 0.0
        if neutral:
            reward = self.r_neutral
        if chain or worker or frontier:
            best = 0.0
            if chain:
                best += self.r_chain
            if worker:
                best += self.r_worker
            if frontier:
                best += self.r_frontier
            reward += best * weight
        if self.per_proposal:
            scale = self.scale * self.inv_decay
        else:
            scale = self.scale * self.inv_decay ** work
        self.scale = scale
        self.R[idx] += reward * scale
        self.N[idx] += scale
        div = self.div[idx]
        self.W[idx] += (work if div == 1.0 else work / div) * scale
        self.pulls[idx] += 1
        if scale > _RESCALE_AT:
            self._rescale()
        self._since_refresh += 1
        if self._since_refresh >= self.refresh_every:
            self._since_refresh = 0
            # Every phase: even fixed shares turn into proposal probabilities through the
            # measured costs, which keep changing.
            self._cum.clear()

    def set_divisor(self, idx: int, divisor: float) -> None:
        """Price move ``idx``'s future proposals at cost / ``divisor`` (``bridge_cost_divisor``,
        ``cost_divisors``).  Pricing only: the discount clock keeps the measured cost.  A
        pure function of the settings and the move's backend, so the engine re-derives it
        after a resume instead of checkpointing it."""
        self.div[idx] = float(divisor)

    # -- probabilities --------------------------------------------------------------------

    def probabilities(self, phase: str) -> list[float]:
        """Selection probability of every move in ``phase``.

        Priors, the bandit and the ``min_share`` floor all act on *cost shares* (the fraction
        of the chain's seconds, or work units, each move gets); the shares become proposal
        probabilities at the end, divided by each move's mean cost per proposal.  Evidence
        (2026-10-28 campaigns): with the floor on proposals, five 30-40 ms structural moves
        held at 2% of proposals each took 66% of the fleet's CPU next to a 0.8 ms walk.
        """
        prior = self.priors[phase]
        active = [i for i, w in enumerate(prior) if w > 0]
        total = sum(prior[i] for i in active)
        shares = [0.0] * len(prior)
        for i in active:
            shares[i] = prior[i] / total
        if self.adaptive and phase in self.adaptive_phases:
            shares = self._adapt(shares, active)
        # Exact floor: s_i = f + (1 - K f) s_i, so every active move gets at least f.
        k = len(active)
        f = min(self.min_share, 1.0 / k)
        if f > 0:
            rest = 1.0 - k * f
            for i in active:
                shares[i] = f + rest * shares[i]
        return self._per_proposal(shares, active)

    def _per_proposal(self, shares, active):
        """Cost shares -> proposal probabilities (p_i ~ s_i / mean cost_i).  Each mean cost is
        shrunk toward the fleet mean with ``prior_pulls`` pseudo pulls, so a move with few
        pulls is priced like the average one; with no evidence yet the shares are returned."""
        inv = 1.0 / self.scale
        n_tot = sum(self.N[i] for i in active) * inv
        w_tot = sum(self.W[i] for i in active) * inv
        if n_tot <= 0.0 or w_tot <= 0.0:
            return shares
        w_bar = w_tot / n_tot
        k = self.cost_prior_pulls
        probs = [0.0] * len(shares)
        for i in active:
            n = self.N[i] * inv
            w = (self.W[i] * inv + k * w_bar) / (n + k) if n + k > 0 else w_bar
            probs[i] = shares[i] / (w if w > 0 else w_bar)
        total = sum(probs)
        return [p / total for p in probs] if total > 0 else shares

    def _adapt(self, probs, active):
        inv = 1.0 / self.scale
        n_tot = sum(self.N[i] for i in active) * inv
        r_tot = sum(self.R[i] for i in active) * inv
        w_tot = sum(self.W[i] for i in active) * inv
        if r_tot <= 0.0 or n_tot <= 0.0 or w_tot <= 0.0:
            return probs                   # no evidence yet: priors only
        rho_bar = r_tot / n_tot
        w_bar = w_tot / n_tot
        c_bar = rho_bar / w_bar
        k = self.prior_pulls
        kc = self.cost_prior_pulls
        beta = self.sensitivity
        cap = self.max_boost
        out = [0.0] * len(probs)
        for i in active:
            n = self.N[i] * inv
            rho = (self.R[i] * inv + k * rho_bar) / (n + k) if n + k > 0 else rho_bar
            w = (self.W[i] * inv + kc * w_bar) / (n + kc) if n + kc > 0 else w_bar
            q = (rho / w) / c_bar if w > 0 else cap
            if q > cap:
                q = cap
            out[i] = probs[i] * (q ** beta)
        total = sum(out)
        if total <= 0.0:
            return probs
        return [p / total for p in out]

    def _cumulative(self, phase):
        cum = []
        acc = 0.0
        for p in self.probabilities(phase):
            acc += p
            cum.append(acc)
        return cum

    def weights(self, phase: str | None = None) -> dict:
        """``{move: probability}`` for one phase, or ``{phase: {...}}`` for all."""
        if phase is None:
            return {ph: self.weights(ph) for ph in PHASES}
        return {name: round(p, 6) for name, p in zip(self.names, self.probabilities(phase))}

    def summary(self) -> dict:
        """Per-move undiscounted pulls and discounted reward / work (for epochs)."""
        inv = 1.0 / self.scale
        return {name: {"pulls": self.pulls[i], "reward": self.R[i] * inv, "work": self.W[i] * inv}
                for i, name in enumerate(self.names)}

    # -- persistence ----------------------------------------------------------------------
    def _rescale(self):
        inv = 1.0 / self.scale
        self.R = [x * inv for x in self.R]
        self.N = [x * inv for x in self.N]
        self.W = [x * inv for x in self.W]
        self.scale = 1.0

    def state(self) -> dict:
        """JSON-safe state; leaves the scheduler untouched.

        ``R``/``N``/``W`` are the normalised sums (v8's format).  ``exact`` holds what a
        restored scheduler needs to continue bit-identically: the raw scaled sums, the scale
        and the cached cumulative probability lists (``refresh_every`` credits old at most).
        v8's ``state()`` instead rescaled in place and dropped the cache, so taking a checkpoint
        changed the running engine's next picks (DESIGN.md "Deviations from v8", A1).  Floats
        survive JSON exactly (``repr`` round-trips), and the cache is keyed by phase name."""
        inv = 1.0 / self.scale
        return {"names": list(self.names), "R": [x * inv for x in self.R],
                "N": [x * inv for x in self.N], "W": [x * inv for x in self.W],
                "pulls": list(self.pulls), "since_refresh": self._since_refresh,
                "exact": {"scale": self.scale, "R": list(self.R), "N": list(self.N),
                          "W": list(self.W),
                          "cum": {phase: list(cum) for phase, cum in self._cum.items()}}}

    def load_state(self, data: dict) -> None:
        """Restore ``state()``; moves are matched by name, unknown ones start fresh.

        With ``exact`` (v9 checkpoints) and the same move list, the raw sums, scale and cached
        probabilities are restored, so the scheduler continues exactly.  Otherwise (v8
        checkpoints, or a changed move list) the normalised sums are loaded with scale 1 and
        the cache is dropped, as v8 did."""
        exact = data.get("exact")
        if exact is not None and list(data.get("names", [])) == self.names:
            self.R = [float(x) for x in exact["R"]]
            self.N = [float(x) for x in exact["N"]]
            self.W = [float(x) for x in exact["W"]]
            self.pulls = [int(x) for x in data["pulls"]]
            self.scale = float(exact["scale"])
            self._since_refresh = data.get("since_refresh", 0)
            self._cum.clear()
            for phase, cum in (exact.get("cum") or {}).items():
                self._cum[phase] = [float(x) for x in cum]
            return
        index = {name: i for i, name in enumerate(data.get("names", []))}
        for i, name in enumerate(self.names):
            j = index.get(name)
            if j is None:
                continue
            self.R[i] = data["R"][j]
            self.N[i] = data["N"][j]
            self.W[i] = data["W"][j]
            self.pulls[i] = data["pulls"][j]
        self.scale = 1.0
        self._since_refresh = data.get("since_refresh", 0)
        self._cum.clear()
