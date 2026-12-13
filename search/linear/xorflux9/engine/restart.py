"""Stall detection and restart-source selection.

Role in the method (DESIGN.md section 2): a chain whose best has not improved for a while is
restarted from a fresh randomized constructor root, a distinct archive elite, a distinct elite
from the shared campaign pool, or the worker best.  Evidence behind the defaults:

* Fresh roots are the diversity mechanism that worked [historical S]: 7 of 58 naive roots reached
  88 (median 2,234 s, range 626-3,855 s), and every 88-reaching restart landed in a new pocket.
  So ``w_fresh`` dominates.
* Restarts ended on stall in 52 of 58 cases with stall 2,400 s; the report recommends a stall of
  about 1,500-2,400 s and a per-root budget of about 1-1.5 h for ~100-value circuits, hence
  ``stall_seconds`` 2,000 and ``root_seconds`` 5,400, scaled up with circuit size
  (``size_ref``/``size_exponent``) because large circuits run proportionally fewer proposals per
  second (walk: 695 it/s at 88 values, 119 it/s at 540).
* Long chains broke every long plateau in the framework runs (2.5-24 h old), and adoption that
  reset chains hurt.  So a chain that *holds the worker best* (a feasible chain best at least as
  good) is never cut by root age and gets ``incumbent_factor`` times the stall allowance.
  Fully persistent workers set ``restart.enabled = false``.
* 2026-10-28 (1-2 h, 20 workers): with stall 2,000 s and incumbent factor 3 (6,000 s), 9
  restarts happened in 240 worker-hours, all after 3,000 s.  The improvement rate after a
  loose point fell from 21/h (1-5 min) to 2.1/h at 15-30 min and 0 beyond 30 min; after a
  tight point, 4.4/h, then 1.1/h at 15-30 min and 0.5/h at 30-60 min.  Hence 900 s and x2.
* Pull-on-stall sharing of distinct elites replaced forced adoption (diversity collapse); ``w_shared``
  is the pull probability.
* The opt-in ``foundation`` source (``w_foundation``, default 0; ``restart.foundation.*``) keeps a
  donor's level-1 set, builds a restricted root over it and pins the new chain to it for
  ``pin_proposals`` proposals (``Engine._foundation_source``, ``Engine._unpin``).  2026-11-02
  foundations: on MixColumns cap 4 the level-1 set largely decides the reachable gate count; with
  the 89@4 set held fixed the engine re-found 89@4 in 9 of 13 runs within 300 s.  The 2026-11-09
  benchmarks of this in-engine source (two random swaps, 150,000-proposal pins) showed no
  benefit on MixColumns cap 4 and a slight cost on InvMixColumns cap 5; hence opt-in.  Ported to
  v9 from branch phase-2026-11-09.

Seconds-based triggers depend on the wall clock and so are not replayable across runs; the
``stall_work`` / ``stall_proposals`` / ``root_proposals`` triggers are, and either kind may be
used alone.  The seconds triggers were calibrated at v8's speed; a faster engine keeps v8's
behaviour per proposal with the counted ones (``profiles/v9.toml``, which also sets
``proposals_size_exponent``: v8's seconds-based size scaling mostly compensated for slower
proposals on bigger circuits, see DESIGN.md section 6.1).
The controller is consulted only every ``engine.periodic_every`` proposals.
"""
from __future__ import annotations

from ..config.schema import Knob, Section

RESTART_KNOBS = Section("restart", "When and from where a stalled chain restarts.", {
    "enabled": Knob(True, "Restart stalled chains (false: one persistent chain per worker)."),
    "stall_seconds": Knob(900.0, "Restart after this long without a chain-best improvement "
                          "(2026-10-28: next-improvement rate after 15 min was 1/10 of the "
                          "first minutes'; historical single-chain runs used 1,500-2,400 s). "
                          "0 disables.", min=0),
    "stall_work": Knob(0, "Restart after this much work without a chain-best improvement "
                       "(replayable alternative). 0 disables.", min=0),
    "stall_proposals": Knob(0, "Restart after this many proposals without a chain-best "
                            "improvement (replayable alternative). 0 disables.", min=0),
    "root_seconds": Knob(3600.0, "Per-root time budget (historical: every 88 arrived within "
                         "3,855 s of its root, median 2,234 s). 0 disables.", min=0),
    "root_proposals": Knob(0, "v9, opt-in: per-root budget in proposals, the replayable "
                           "counterpart of root_seconds (same rules: scaled by size, not for a "
                           "chain holding the worker best). 0 disables (v8). v8's 3,600 s are "
                           "4x its 900 s stall, which held a median 1.48 M proposals per map "
                           "(56 maps of the 2026-10/11 NIST batches): profiles/v9.toml uses "
                           "6.0 M (DESIGN.md section 6.1).", min=0),
    "size_ref": Knob(100, "Circuit size (gates) at which the timers apply unscaled.", min=1),
    "size_exponent": Knob(1.0, "Timers scale by (gates / size_ref) ** size_exponent above "
                          "size_ref (never below 1).", min=0),
    "proposals_size_exponent": Knob(None, "v9: size exponent of the counted timers "
                                    "(stall_work, stall_proposals, root_proposals) when it "
                                    "should differ from size_exponent (null: size_exponent, "
                                    "v8). The seconds timers' size scaling compensates for "
                                    "slower proposals on bigger circuits (v8 proposals/s ~ "
                                    "gates ** -0.73 over 56 production maps, ** -0.80 over 12 "
                                    "bench9 scenarios): v8's 900 s stall in proposals has no "
                                    "size trend (fitted exponent 0.005 production, 0.018 "
                                    "bench), so profiles/v9.toml sets 0 (DESIGN.md 6.1).",
                                    kind=float, nullable=True, min=0),
    "incumbent_factor": Knob(2.0, "Stall allowance multiplier while the (feasible) chain best "
                             "equals the worker best; such chains are also exempt from "
                             "root_seconds (long chains broke every long plateau).", min=1),
    "w_fresh": Knob(0.6, "Weight of a fresh randomized constructor root (0: only as a last "
                    "resort, when no source with a weight is available).", min=0),
    "w_elite": Knob(0.1, "Weight of a distinct elite from the worker archive (0: last resort).",
                    min=0),
    "w_shared": Knob(0.2, "Weight of a distinct elite pulled from the campaign pool, up to "
                     "the worker's search cap (0: last resort; sharing.mode = off disables "
                     "pulls).", min=0),
    "w_best": Knob(0.1, "Weight of the worker best (0: last resort).", min=0),
    "w_foundation": Knob(0.0, "Weight of a foundation restart: a fresh root built over the "
                         "level-1 set of the worker best or an archive elite, then a pinned "
                         "phase that adds no other level-1 value (restart.foundation). Opt-in: "
                         "0 never uses it, not even as a last resort. Evidence both ways: "
                         "2026-11-02 foundations (prototype, MixColumns cap 4): the 89@4 "
                         "level-1 set held fixed re-found 89@4 in 9 of 13 runs, NIST's set "
                         "gave 90 in 11 of 11; 2026-11-09 benchmarks of this source "
                         "(research/phase-2026-11-09/REPORT-2026-11-09.md section 5, branch "
                         "phase-2026-11-09; "
                         "swap_pairs 2, pin 150,000): no demonstrated benefit (0 of 12 vs 0 of "
                         "12 reached 89@4 from 90@4 starts; InvMixColumns cap 5 roots started "
                         "at 177-199 gates, slight cost).",
                         min=0),
    "build_work": Knob(0, "Work budget for building a constructor root (0 = unbounded).", min=0),
    "repair_exit": Knob(5, "Restart a chain whose repair expired this many times in a row while the "
                        "worker has no feasible best to revert to (2026-10-29: two FOX Mu8 cap-9 "
                        "workers failed 25 and 31 repairs and never restarted). 0 disables.",
                        min=0),
    "repair_loop": Knob(0, "v9, opt-in: after this many repair expiries in a row that reverted "
                        "the chain to the same worker best (no new worker best in between), "
                        "the next expiry restarts through the normal restart sources (reason "
                        "repair_loop, event repair_loop) instead of reverting again. 0 = off "
                        "(v8: revert every time). Evidence: in the 2026-10-31 runs 3,341 of "
                        "3,471 restarts were repair_expired reverts, one worker reverted to the "
                        "same 102@7 circuit 1,684 times in 7.6 h with no new best; a revert "
                        "restarts the chain, which resets the stall and root timers, so such a "
                        "chain never reached a stall restart (DESIGN.md section 2, repair loop). "
                        "Not benchmarked.",
                        min=0),
})

FOUNDATION_KNOBS = Section("restart.foundation", "Foundation restarts (restart.w_foundation): "
                           "keep a donor circuit's level-1 set (its XORs of two inputs), "
                           "rebuild everything above it from a restricted root, and hold the "
                           "level-1 set within that set for a pinned phase.", {
    "elite_p": Knob(0.5, "Probability that the donor is a distinct archive elite instead of "
                    "the worker best (either one when the other is missing).", min=0, max=1),
    "swap_pairs": Knob(0, "Perturbation: replace this many donor level-1 pairs by random "
                       "useful pairs (two inputs that occur together in some output row) not "
                       "in the set (2026-11-02: one swap or drop on the 89's set gave at "
                       "best 92-93, two 92-97, four 97-102; 2026-11-09: two swaps on 90@4 "
                       "sets ended pinned phases at 91-101).", min=0),
    "drop_pairs": Knob(0, "Perturbation: remove this many donor level-1 pairs without "
                       "replacement (weight-2 output rows are never removed).", min=0),
    "pin_proposals": Knob(200_000, "Proposals of the pinned phase, in which no weight-2 value "
                          "outside the allowed set can be added (members may still be "
                          "dropped). Lifted at the first periodic check after this many "
                          "proposals (replayable). 2026-11-02 prototype: pinned completions "
                          "of the 89's set reached 89@4 within 4-230 s on MixColumns cap 4 "
                          "(about 300 s, ~200,000 proposals); not re-checked with this engine "
                          "(the 2026-11-09 report lists the zero-swap control as missing).",
                          min=1),
    "constructors": Knob(["l1tree", "paar", "naive"], "Root constructors tried in order under "
                         "the restriction (first one that completes wins; none: the source "
                         "fails and the next restart source is tried). l1tree builds each "
                         "row over allowed pairs (2026-11-02 l1root.py); naive/paar/bp/anneal3 "
                         "run unchanged with their forbidden-pair recipes dropped and rarely "
                         "complete."),
})

KNOBS = (RESTART_KNOBS, FOUNDATION_KNOBS)

SOURCES = ("fresh", "elite", "shared", "best", "foundation")
OPT_IN = frozenset({"foundation"})
"""Sources never used with weight 0, not even as a last resort (they change what a restart
does, so they must be asked for)."""


class RestartController:
    """Remembers when the chain started and last improved; says when to restart and from where.

    Times are ``recorder.now()`` seconds, work is the engine's cumulative work counter, and
    ``it`` its proposal counter.
    """

    def __init__(self, cfg):
        self.enabled = cfg.enabled
        self.stall_seconds = cfg.stall_seconds
        self.stall_work = cfg.stall_work
        self.stall_proposals = cfg.stall_proposals
        self.root_seconds = cfg.root_seconds
        self.root_proposals = cfg.get("root_proposals", 0) or 0
        self.size_ref = cfg.size_ref
        self.size_exponent = cfg.size_exponent
        exp = cfg.get("proposals_size_exponent")
        self.count_exponent = self.size_exponent if exp is None else exp
        self.incumbent_factor = cfg.incumbent_factor
        self.weights = {"fresh": cfg.w_fresh, "elite": cfg.w_elite, "shared": cfg.w_shared,
                        "best": cfg.w_best, "foundation": cfg.w_foundation}
        self.build_work = cfg.build_work
        self.root_t = self.root_it = self.root_work = 0
        self.best_t = self.best_it = self.best_work = 0
        self.restarts = 0
        self.by_reason: dict[str, int] = {}
        self.by_source: dict[str, int] = {}

    # -- bookkeeping ----------------------------------------------------------------------
    def started(self, it: int, work: int, t: float) -> None:
        """A chain (re)started now."""
        self.root_t = self.best_t = t
        self.root_it = self.best_it = it
        self.root_work = self.best_work = work

    def improved(self, it: int, work: int, t: float) -> None:
        """The chain best improved now."""
        self.best_t = t
        self.best_it = it
        self.best_work = work

    def restarted(self, reason: str, source: str) -> None:
        """Count one executed restart."""
        self.restarts += 1
        self.by_reason[reason] = self.by_reason.get(reason, 0) + 1
        self.by_source[source] = self.by_source.get(source, 0) + 1

    # -- decisions ------------------------------------------------------------------------
    def scale(self, gates: int, exponent: float | None = None) -> float:
        """Timer multiplier for a chain of ``gates`` gates (``exponent`` defaults to
        ``size_exponent``)."""
        ratio = gates / self.size_ref
        if exponent is None:
            exponent = self.size_exponent
        return ratio ** exponent if ratio > 1.0 else 1.0

    def due(self, it: int, work: int, t: float, gates: int, incumbent: bool) -> str | None:
        """The restart reason if the chain should restart now, else None."""
        if not self.enabled:
            return None
        scale = self.scale(gates)
        factor = self.incumbent_factor if incumbent else 1.0
        stall = scale * factor
        if self.count_exponent == self.size_exponent:
            cscale, cstall = scale, stall
        else:                               # v9 proposals_size_exponent
            cscale = self.scale(gates, self.count_exponent)
            cstall = cscale * factor
        if self.stall_seconds and t - self.best_t >= self.stall_seconds * stall:
            return "stall_seconds"
        if self.stall_work and work - self.best_work >= self.stall_work * cstall:
            return "stall_work"
        if self.stall_proposals and it - self.best_it >= self.stall_proposals * cstall:
            return "stall_proposals"
        if self.root_seconds and not incumbent and t - self.root_t >= self.root_seconds * scale:
            return "root_seconds"
        if (self.root_proposals and not incumbent
                and it - self.root_it >= self.root_proposals * cscale):
            return "root_proposals"
        return None

    def limits(self, gates: int, incumbent: bool) -> dict:
        """The effective (size- and incumbent-scaled) limits of the enabled timers for a chain
        of ``gates`` gates (telemetry and tests)."""
        scale = self.scale(gates)
        cscale = self.scale(gates, self.count_exponent)
        factor = self.incumbent_factor if incumbent else 1.0
        out = {}
        if self.stall_seconds:
            out["stall_seconds"] = self.stall_seconds * scale * factor
        if self.stall_work:
            out["stall_work"] = self.stall_work * cscale * factor
        if self.stall_proposals:
            out["stall_proposals"] = self.stall_proposals * cscale * factor
        if self.root_seconds and not incumbent:
            out["root_seconds"] = self.root_seconds * scale
        if self.root_proposals and not incumbent:
            out["root_proposals"] = self.root_proposals * cscale
        return out

    def order(self, rng, available: dict) -> list[str]:
        """Restart sources to try, in order: one drawn by weight among the available ones, then
        the remaining available ones by decreasing weight (fallbacks if the first fails).
        Zero-weight sources are tried only when no weighted source is available, except the
        ``OPT_IN`` ones (``foundation``), which need a weight; an empty list (nothing available)
        makes the engine log ``restart_failed`` and wait another stall period."""
        cands = [s for s in SOURCES if available.get(s) and self.weights[s] > 0]
        if not cands:
            return [s for s in SOURCES if available.get(s) and s not in OPT_IN]
        total = sum(self.weights[s] for s in cands)
        r = rng.random() * total
        acc = 0.0
        first = cands[-1]
        for s in cands:
            acc += self.weights[s]
            if r < acc:
                first = s
                break
        rest = sorted((s for s in cands if s != first), key=lambda s: -self.weights[s])
        return [first] + rest

    def ages(self, it: int, work: int, t: float) -> dict:
        """Chain age and stall length (for restart events and dossiers)."""
        return {"root_s": t - self.root_t, "root_it": it - self.root_it,
                "stall_s": t - self.best_t, "stall_it": it - self.best_it,
                "stall_work": work - self.best_work}

    # -- persistence ----------------------------------------------------------------------
    def state(self, t: float) -> dict:
        """JSON-safe state.  Times are stored as ages so a resumed run continues the timers."""
        return {"root_age_s": t - self.root_t, "best_age_s": t - self.best_t,
                "root_it": self.root_it, "best_it": self.best_it,
                "root_work": self.root_work, "best_work": self.best_work,
                "restarts": self.restarts, "by_reason": dict(self.by_reason),
                "by_source": dict(self.by_source)}

    def load_state(self, data: dict, t: float) -> None:
        """Restore ``state()`` relative to the new clock reading ``t``."""
        self.root_t = t - data.get("root_age_s", 0.0)
        self.best_t = t - data.get("best_age_s", 0.0)
        self.root_it = data.get("root_it", 0)
        self.best_it = data.get("best_it", 0)
        self.root_work = data.get("root_work", 0)
        self.best_work = data.get("best_work", 0)
        self.restarts = data.get("restarts", 0)
        self.by_reason = dict(data.get("by_reason", {}))
        self.by_source = dict(data.get("by_source", {}))
