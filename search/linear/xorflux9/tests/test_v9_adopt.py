"""The 2026-10-31 "v9 prototype" options, each opt-in (search/linear/HISTORY.md, "v9 prototype";
the prototype diff is circuits/aes-invmixcolumns/logs/aes-invmixcolumns-xor118-depth5/
v9-prototype.diff):

* adopt-on-improve (``sharing.adopt_seconds`` / ``sharing.adopt_proposals``): ``Pool.better``
  on the campaign side, the engine's ``_adopt`` between proposals;
* archive sampling past the record cap (``engine.archive_past_cap``);
* the log-only group watcher (``campaign.watch``).
"""
import json
import random
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace

from xorflux9.campaign.checkpoint import atomic_json, read_json
from xorflux9.campaign.coordinator import Collector
from xorflux9.campaign.freeze import freeze, frozen_target, load_campaign, resolve
from xorflux9.campaign.records import RecordWriter, circuit_values
from xorflux9.campaign.sharing import NullPool, Pool, PoolBook
from xorflux9.config.settings import build
from xorflux9.core.objective import Objective
from xorflux9.core.target import load_map
from xorflux9.engine import Engine
from xorflux9.moves.base import load_all
from xorflux9.telemetry.recorder import NullRecorder
from xorflux9.tests.test_campaign_stub import (LADDER, ListLog, StubBackend, circuit, toy_campaign,
                                                toy_target, write_campaign)

DETERMINISTIC = tuple(f"moves.structural.{name}.{knob}=0.0" for name in ("translate", "cores")
                      for knob in ("weight", "burst_weight")) + (
    "scheduler.cost=work", "restart.stall_seconds=0.0", "restart.root_seconds=0.0",
    "telemetry.null_keep_events=100000")


def fixed_moves(settings):
    """Every registered move in one fixed (sorted) order: ``load_all()`` returns the registry
    in module import order, which depends on what the test run imported first, and the
    scheduler's choices depend on the order; the trajectories these tests rely on must not."""
    registry = load_all()
    return [registry[name](settings) for name in sorted(registry)]


# --------------------------------------------------------------------------------------------
# Campaign side: Pool.better
# --------------------------------------------------------------------------------------------
def cfg(**overrides):
    base = {"mode": "pull", "scope": "target", "sample_points": 1, "exclude_own": True}
    return SimpleNamespace(**{**base, **overrides})


class PoolBetterTest(unittest.TestCase):
    """LADDER[3] is 3@3 and LADDER[2] 4@2 on toy4 (both nondominated); LADDER[1] is 5@3."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.run = Path(self.tmp.name)
        self.backend = StubBackend()
        self.target = toy_target()
        self.book = PoolBook(self.run, per_point=8)

    def tearDown(self):
        self.tmp.cleanup()

    def record(self, worker, group, gates):
        spec = {"id": worker, "objective": "gates", "depth_cap": None, "gate_limit": None}
        context = {"run_id": "r", "worker": worker, "group": group, "target": "toy4",
                   "matrix_sha256": self.target.matrix_sha256}
        writer = RecordWriter(self.run / "workers" / worker, self.run, context, self.backend,
                              self.target, spec, 4, 32, True)
        entry = writer.add({"circuit": circuit(gates)})
        self.book.add("toy4", entry)
        self.book.write("toy4", self.target.matrix_sha256)
        return entry

    def pool(self, worker="me", group="g1", depth_cap=None, **overrides):
        spec = {"id": worker, "group": group, "target": "toy4", "objective": "gates",
                "depth_cap": depth_cap, "gate_limit": None}
        return Pool(self.run, spec, self.target.matrix_sha256, cfg(**overrides), self.backend,
                    self.target, 4, search_cap=None if depth_cap is None else depth_cap + 1)

    def test_only_strictly_better(self):
        self.record("w2", "g1", LADDER[3])                                 # 3@3
        pool = self.pool()
        self.assertIsNone(pool.better((3, 3), set(), random.Random(0)))    # equal: no
        self.assertIsNone(pool.better((2, 9), set(), random.Random(0)))    # worse: no
        elite = pool.better((4, 3), set(), random.Random(0))
        self.assertEqual((elite["gates"], elite["depth"], elite["donor"]), (3, 3, "w2"))
        self.assertEqual(elite["values"], circuit_values(circuit(LADDER[3]), 4))
        self.assertIsNotNone(pool.better(None, set()))                     # no worker best yet

    def test_real_cap_not_search_cap(self):
        self.record("w2", "g1", LADDER[3])                                 # 3@3
        # Depth cap 2 (search cap 3): sample() may hand out the 3@3 for repair, better() not.
        pool = self.pool(depth_cap=2)
        self.assertIsNotNone(pool.sample(set(), random.Random(0)))
        self.assertIsNone(pool.better((9, 2), set(), random.Random(0)))

    def test_group_scope_own_records_exclusions_and_mode(self):
        self.record("w2", "g2", LADDER[3])                                 # 3@3, other group
        self.record("w3", "g1", LADDER[2])                                 # 4@2, own group
        self.assertEqual(self.pool().better((5, 3), set())["donor"], "w2")
        # scope = group: the other group's better point is invisible; the own group's is next.
        elite = self.pool(scope="group").better((5, 3), set(), random.Random(0))
        self.assertEqual((elite["donor"], elite["gates"]), ("w3", 4))
        self.assertIsNone(self.pool(scope="group").better((4, 2), set()))
        self.assertIsNone(self.pool(worker="w3", scope="group").better((5, 3), set()))  # own
        dag = self.pool().better((5, 3), set())["dag_sha256"]
        self.assertIsNone(self.pool().better((3, 9), {dag}))               # excluded by hash
        self.assertIsNone(self.pool(mode="off").better((9, 9), set()))
        self.assertIsNone(NullPool().better((9, 9), set()))


class PoolKeepTest(unittest.TestCase):
    """sharing.pool_keep: which DAGs a full pool slot keeps."""

    @staticmethod
    def offers():
        import hashlib
        # Worker w0 reaches the point first with 8 DAGs, then w1..w4 with 8 each.
        return [{"gates": 9, "depth": 3, "group": "g", "worker": f"w{w}",
                 "path": f"workers/w{w}/records/{i}.json",
                 "dag_sha256": hashlib.sha256(f"{w}-{i}".encode()).hexdigest()}
                for w in range(5) for i in range(8)]

    def kept(self, keep, entries):
        with tempfile.TemporaryDirectory() as tmp:
            book = PoolBook(Path(tmp), 4, keep)
            for e in entries:
                book.add("t", e)
            return book, [e["dag_sha256"] for e in book.pools["t"][(9, 3)]["g"]]

    def test_first_keeps_the_earliest(self):
        entries = self.offers()
        book, kept = self.kept("first", entries)
        self.assertEqual(kept, [e["dag_sha256"] for e in entries[:4]])   # all w0's
        self.assertNotIn("replaced", book.changes["t"][(9, 3)])

    def test_sample_is_bottom_k_whatever_the_order(self):
        entries = self.offers()
        smallest = sorted(e["dag_sha256"] for e in entries)[:4]
        book, kept = self.kept("sample", entries)
        self.assertEqual(sorted(kept), smallest)
        _, kept_rev = self.kept("sample", entries[::-1])
        self.assertEqual(sorted(kept_rev), smallest)       # order-independent (resume-safe)
        donors = {e["worker"] for e in entries if e["dag_sha256"] in smallest}
        self.assertGreater(len(donors), 1)                 # not only the first worker's DAGs
        change = book.changes["t"][(9, 3)]
        self.assertTrue(change["replaced"])
        # A duplicate or a larger hash than the slot's largest changes nothing.
        biggest = max(entries, key=lambda e: e["dag_sha256"])
        with tempfile.TemporaryDirectory() as tmp:
            b = PoolBook(Path(tmp), 4, "sample")
            for e in entries:
                b.add("t", e)
            self.assertFalse(b.add("t", dict(biggest)))
            self.assertFalse(b.add("t", {**entries[0], "dag_sha256": smallest[0]}))


# --------------------------------------------------------------------------------------------
# Engine side: _adopt
# --------------------------------------------------------------------------------------------
_DONORS = {}


def donor_elite(steps=64):
    """A verified-looking pooled elite, as ``Pool.better`` would return it: the worker best of
    a ``steps``-proposal run (engine seed 99) on small-scale-aes at cap 4.  With the fixed move
    order: 49@4 after 64 proposals, 48@4 after 128; the adopting engine (seed 5) is at 50@4 at
    proposal 64 and 49@4 from about 128 to 600."""
    if steps not in _DONORS:
        settings = build(assignments=DETERMINISTIC)
        engine = Engine(load_map("small-scale-aes"), Objective("gates", depth_cap=4), settings,
                        rng_seed=99, recorder=NullRecorder(None, "w9", settings), worker_id="w9",
                        moves=fixed_moves(settings))
        engine.on_record(lambda record: None)
        for _ in range(steps):
            engine.step()
        _DONORS[steps] = {"values": sorted(engine.worker_best_values),
                          "gates": engine.worker_best_g, "depth": engine.worker_best_d,
                          "dag_sha256": "d" * 64, "donor": "w9", "group": "g",
                          "record": "workers/w9/records/x.json", "ref": "w9-000042",
                          "pool_version": 1}
    return dict(_DONORS[steps])


class FakePool:
    """``Pool.better``'s contract over one fixed elite: returned when strictly better than the
    worker key (and, with ``available_from``, only from that proposal on: published later).
    Records every call with what the engine looked like at that moment."""

    def __init__(self, elite, engine=None, available_from=0):
        self.elite, self.engine, self.available_from = elite, engine, available_from
        self.calls = []

    def sample(self, exclude_keys=(), rng=None):
        return None

    def better(self, worker_key, exclude_keys=(), rng=None):
        engine = self.engine
        self.calls.append({"it": engine.it, "worker_key": worker_key,
                           "engine_worker_key": engine.worker_best_key,
                           "open_journals": len(getattr(engine.state, "_open", ()))})
        elite = self.elite
        if engine.it < self.available_from:
            return None
        if worker_key is not None and (elite["gates"], elite["depth"]) >= tuple(worker_key):
            return None
        return dict(elite)


class EngineAdoptTest(unittest.TestCase):
    def engine(self, *assignments, pool=None, rng_seed=5):
        settings = build(assignments=(*DETERMINISTIC, *assignments))
        target = load_map("small-scale-aes")
        obj = Objective("gates", depth_cap=4)
        engine = Engine(target, obj, settings, rng_seed=rng_seed,
                        recorder=NullRecorder(None, "w0", settings), worker_id="w0", pool=pool,
                        moves=fixed_moves(settings))
        engine.on_record(lambda record: None)
        if pool is not None:
            pool.engine = engine
        return engine, target, obj, settings

    def events(self, engine, name):
        return [e for e in engine.recorder.events if e.get("ev") == name]

    def test_off_never_asks_the_pool(self):
        pool = FakePool(donor_elite())
        engine, *_ = self.engine(pool=pool)
        for _ in range(500):
            engine.step()
        self.assertEqual(pool.calls, [])
        self.assertNotIn("adopt", engine.restarter.by_reason)
        self.assertNotIn("adopt", engine.checkpoint())

    def test_adopts_a_strictly_better_circuit_between_proposals(self):
        elite = donor_elite()
        pool = FakePool(elite)
        engine, *_ = self.engine("sharing.adopt_proposals=128", pool=pool)
        adopted_at = None
        for _ in range(1500):
            r = engine.step()
            if adopted_at is None and engine.restarter.by_reason.get("adopt"):
                adopted_at = r.it
        self.assertIsNotNone(adopted_at)
        every = engine._periodic_every
        self.assertTrue(pool.calls)
        for call in pool.calls:
            self.assertEqual(call["it"] % every, 0)          # from the periodic check only,
            self.assertEqual(call["open_journals"], 0)       # never inside a proposal
            self.assertEqual(call["worker_key"], call["engine_worker_key"])
        # Calls at the first periodic check, then every >= 128 proposals.
        its = [c["it"] for c in pool.calls]
        self.assertEqual(its[0], every)
        self.assertTrue(all(b - a >= 128 for a, b in zip(its, its[1:])))
        self.assertEqual(engine.restarter.by_reason["adopt"], 1)   # strictly better: once
        restart = next(e for e in self.events(engine, "restart") if e["reason"] == "adopt")
        self.assertEqual(restart["source"], "shared")
        self.assertTrue(restart["root"]["adopt"])
        self.assertEqual(restart["root"]["improvement"], "w9-000042")   # lineage parent
        self.assertEqual(restart["parent"], "w9-000042")
        self.assertEqual(restart["donor"], "w9")
        pull = [e for e in self.events(engine, "pull") if e.get("adopt")]
        self.assertEqual(len(pull), 1)
        adopt_best = self.events(engine, "adopt_best")
        self.assertEqual(adopt_best[0]["point"], {"gates": elite["gates"], "depth": elite["depth"]})
        self.assertLessEqual(engine.worker_best_g, elite["gates"])
        # Improvements made on the adopted chain carry the adoption in their dossiers.
        later = [d for d in engine.recorder.dossiers.values() if d["it"] > adopted_at]
        self.assertTrue(later, "the adopted chain should improve within the run")
        on_chain = [d for d in later if d["chain"]["engine_chain"] == restart["engine_chain"]]
        self.assertTrue(on_chain)
        for d in on_chain:
            self.assertTrue(d["chain"]["root"]["adopt"])
            self.assertEqual(d["chain"]["source"], "shared")
            self.assertEqual(d["lineage"]["donor"], "w9")
        # The first one's lineage parent is the donor's improvement.
        self.assertEqual(min(on_chain, key=lambda d: d["it"])["lineage"].get("parent"),
                         "w9-000042")

    def test_not_better_means_no_restart(self):
        elite = donor_elite()
        worse = {**elite, "gates": 10_000}
        pool = FakePool(worse)
        engine, *_ = self.engine("sharing.adopt_proposals=64", pool=pool)
        for _ in range(500):
            engine.step()
        self.assertTrue(pool.calls)
        self.assertNotIn("adopt", engine.restarter.by_reason)

    def test_checkpoint_resume_keeps_the_schedule(self):
        elite = donor_elite(128)
        pool_a = FakePool(elite, available_from=180)
        a, target, obj, settings = self.engine("sharing.adopt_proposals=100", pool=pool_a)
        for _ in range(170):
            a.step()
        data = json.loads(json.dumps(a.checkpoint()))
        self.assertEqual(data["adopt"]["next_it"], a._next_adopt_it)
        pool_b = FakePool(elite, available_from=180)
        b = Engine.resume(data, target, obj, settings, pool=pool_b,
                          recorder=NullRecorder(None, "w0", settings), moves=fixed_moves(settings))
        pool_b.engine = b
        b.on_record(lambda record: None)
        for _ in range(700):
            self.assertEqual(a.step(), b.step())
        self.assertEqual(a.state.key(), b.state.key())
        self.assertEqual(a.restarter.by_reason.get("adopt"), 1)
        self.assertEqual(b.restarter.by_reason.get("adopt"), 1)
        self.assertEqual([c["it"] for c in pool_a.calls if c["it"] > 170],
                         [c["it"] for c in pool_b.calls])

    def test_seconds_trigger(self):
        """The prototype's trigger: campaign seconds (recorder.now()), first check at once."""
        pool = FakePool(donor_elite())
        engine, *_ = self.engine("sharing.adopt_seconds=3600.0", pool=pool)
        for _ in range(64 * 5):
            engine.step()
        self.assertEqual([c["it"] for c in pool.calls], [64])       # then not due for an hour
        self.assertEqual(engine.restarter.by_reason.get("adopt"), 1)


class BoundedAdoptTest(unittest.TestCase):
    """sharing.adopt_window_proposals: return to the replaced chain when the adopted one has
    not improved the worker best within the window."""

    engine = EngineAdoptTest.engine
    events = EngineAdoptTest.events

    def run_until_adopt(self, *assignments):
        pool = FakePool(donor_elite())
        engine, target, obj, settings = self.engine("sharing.adopt_proposals=64", *assignments,
                                                    pool=pool)
        before = None
        for _ in range(256):
            before = (engine.state.key(), engine.chain_seq)
            engine.step()
            if engine.restarter.by_reason.get("adopt"):
                break
        self.assertEqual(engine.restarter.by_reason.get("adopt"), 1)
        return engine, pool, before, (target, obj, settings)

    def test_window_zero_is_permanent(self):
        engine, _, _, _ = self.run_until_adopt()
        self.assertIsNone(engine._adopt_return)
        self.assertNotIn("adopt_returns", engine.counters)
        for _ in range(300):
            engine.step()
        self.assertNotIn("adopt_return", engine.restarter.by_reason)
        self.assertFalse(self.events(engine, "adopt_window"))
        self.assertNotIn("return", engine.checkpoint()["adopt"])

    def test_returns_to_the_replaced_chain(self):
        # Positive control: the window ends with the worker best unchanged.
        engine, _, (prev_values, prev_chain), _ = self.run_until_adopt(
            "sharing.adopt_window_proposals=1000000")
        adopted_chain = engine.chain_seq
        wkey = engine.worker_best_key
        ret = engine._adopt_return
        self.assertEqual(ret["prev"]["engine_chain"], prev_chain)
        self.assertEqual(ret["until"], engine.it + 1000000)
        self.assertTrue(engine._adopt_window_end(ret))
        self.assertEqual(engine.worker_best_key, wkey)
        ev = self.events(engine, "adopt_window")
        self.assertEqual([e["kept"] for e in ev], [False])
        self.assertEqual(ev[0]["adopted_chain"], adopted_chain)
        restart = self.events(engine, "restart")[-1]
        self.assertEqual((restart["reason"], restart["source"]), ("adopt_return",) * 2)
        self.assertEqual(restart["root"]["prev_chain"], prev_chain)
        self.assertEqual(engine.restarter.by_reason.get("adopt_return"), 1)
        # Back in the state the adoption interrupted (a start polish may only remove values).
        self.assertTrue(engine.root_values <= prev_values)
        self.assertEqual(engine.counters["adopt_returns"], 1)
        self.assertIsNone(engine._adopt_return)
        # The worker best is the adopted point: the same elite is not adopted again.
        for _ in range(300):
            engine.step()
        self.assertEqual(engine.restarter.by_reason.get("adopt"), 1)

    def test_kept_when_the_worker_best_improved(self):
        engine, _, _, _ = self.run_until_adopt("sharing.adopt_window_proposals=1000000")
        chain = engine.chain_seq
        ret = engine._adopt_return
        ret["worker_key"] = (10 ** 6, 10 ** 6)      # as if the worker best improved since
        self.assertFalse(engine._adopt_window_end(ret))
        self.assertEqual(engine.chain_seq, chain)    # the adopted chain goes on
        self.assertEqual([e["kept"] for e in self.events(engine, "adopt_window")], [True])
        self.assertEqual(engine.counters["adopt_kept"], 1)
        self.assertIsNone(engine._adopt_return)

    def test_window_ends_at_the_periodic_check(self):
        engine, _, _, _ = self.run_until_adopt("sharing.adopt_window_proposals=128")
        start = engine.it
        wbest = {"gates": engine.worker_best_g, "depth": engine.worker_best_d}
        for _ in range(256):
            engine.step()
        ev = self.events(engine, "adopt_window")
        self.assertEqual(len(ev), 1)
        self.assertTrue(128 <= ev[0]["proposals"] < 128 + engine._periodic_every)
        self.assertEqual(ev[0]["kept"], ev[0]["worker_best"] != wbest)   # improved since
        self.assertEqual(engine.restarter.by_reason.get("adopt_return", 0), 0 if ev[0]["kept"] else 1)
        self.assertGreater(engine.it, start)

    def test_checkpoint_resume_inside_the_window(self):
        engine, _, _, (target, obj, settings) = self.run_until_adopt(
            "sharing.adopt_window_proposals=128")
        for _ in range(40):
            engine.step()
        self.assertIsNotNone(engine._adopt_return)
        data = json.loads(json.dumps(engine.checkpoint(), sort_keys=True))
        self.assertIn("return", data["adopt"])
        pool_b = FakePool(donor_elite())
        b = Engine.resume(data, target, obj, settings, pool=pool_b,
                          recorder=NullRecorder(None, "w0", settings), moves=fixed_moves(settings))
        pool_b.engine = b
        b.on_record(lambda record: None)
        self.assertEqual(b._adopt_return, engine._adopt_return)
        for _ in range(300):
            self.assertEqual(engine.step(), b.step())
        self.assertEqual(engine.state.key(), b.state.key())
        self.assertEqual(engine.restarter.by_reason, b.restarter.by_reason)
        self.assertEqual(len(self.events(engine, "adopt_window")), 1)
        self.assertEqual(self.events(engine, "adopt_window")[0]["kept"],
                         self.events(b, "adopt_window")[0]["kept"])


class ArchivePastCapTest(unittest.TestCase):
    PER_POINT = 2

    def run_engine(self, *assignments):
        settings = build(assignments=(*DETERMINISTIC, f"engine.records_per_point={self.PER_POINT}",
                                      "engine.record_stride=2", *assignments))
        target = load_map("small-scale-aes")
        seed = json.loads(Path(target.seeds[0].path).read_text())
        engine = Engine(target, Objective("gates", depth_cap=None), settings, rng_seed=3,
                        recorder=NullRecorder(None, "w0", settings), worker_id="w0",
                        seed_circuit=seed, moves=fixed_moves(settings))
        origins, sampled = [], []
        offer = engine.archive.offer

        def spy(key, gates, depth, score, feasible, origin=""):
            origins.append(origin)
            return offer(key, gates, depth, score, feasible, origin)
        engine.archive.offer = spy

        def save(record):
            if record["kind"] == "record":            # a sampled distinct DAG
                sampled.append(len(engine._best_seen))
        engine.on_record(save)
        for _ in range(1500):
            engine.step()
        return engine, origins, sampled

    def test_past_cap_offers_archive_but_writes_no_records(self):
        _, origins_off, sampled_off = self.run_engine()
        _, origins_on, sampled_on = self.run_engine("engine.archive_past_cap=true")
        self.assertFalse([o for o in origins_off if o.startswith("sample")])
        self.assertTrue([o for o in origins_on if o.startswith("sample")])
        # Record files stay capped at records_per_point per worker-best point.
        self.assertTrue(sampled_on)
        self.assertLessEqual(max(sampled_on + sampled_off), self.PER_POINT)


# --------------------------------------------------------------------------------------------
# Coordinator side: the group watcher
# --------------------------------------------------------------------------------------------
GROUPS = """
[[workers]]
name = "a"
target = "toy4"
count = 2
[[workers]]
name = "b"
target = "toy4"
count = 1
depth_cap = 2
"""


class WatchTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        base = Path(self.tmp.name)
        path = write_campaign(base, toy_campaign(GROUPS))
        self.run = base / "run"
        self.plan = freeze(resolve(load_campaign(path), campaign_path=path), self.run,
                           freeze_source=False)
        self.backend = StubBackend()
        self.targets = {"toy4": frozen_target(self.run, self.plan, "toy4", self.backend)}
        self.log = ListLog()
        self.collector = Collector(self.run, self.plan, self.backend, self.targets, 8, self.log,
                                   0.05)

    def tearDown(self):
        self.tmp.cleanup()

    def chain(self, wid, best, chain):
        atomic_json(self.run / "workers" / wid / "chain.json", {
            "t": 1.0, "steps": 10, "best_values": circuit_values(circuit(best), 4),
            "chain_values": circuit_values(circuit(chain), 4)})

    def test_pending_records(self):
        """campaign.collect_on_change: Collector.pending sees uncollected record bytes."""
        self.assertFalse(self.collector.pending())                    # no records file yet
        path = self.run / "workers" / "a-01" / "records.jsonl"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text('{"marker": 1}\n')
        self.assertTrue(self.collector.pending())
        self.collector.collect()
        self.assertFalse(self.collector.pending())
        with open(path, "a") as fh:
            fh.write('{"marker": 2}\n')
        self.assertTrue(self.collector.pending())

    def test_off_by_default(self):
        self.chain("a-00", LADDER[3], LADDER[1])
        self.collector.fleet_diversity()
        self.assertFalse(self.log.of("group_watch"))
        self.assertFalse((self.run / "watch").exists())

    def test_per_group_events_and_files(self):
        self.collector.watch = True
        self.chain("a-00", LADDER[3], LADDER[1])
        self.chain("a-01", LADDER[3], LADDER[0])
        self.chain("b-00", LADDER[2], LADDER[2])
        self.collector.fleet_diversity(announce=False)                 # resume pass: silent
        self.assertFalse(self.log.of("group_watch"))
        self.collector.fleet_diversity()
        events = {e["group"]: e for e in self.log.of("group_watch")}
        self.assertEqual(sorted(events), ["a", "b"])
        rows = {r["worker"]: r for r in events["a"]["workers"]}
        self.assertEqual(rows["a-00"]["best_peer"], 0.0)                 # identical bests
        self.assertIn("chain_peer", rows["a-00"])
        self.assertEqual(events["a"]["bests"]["pairs"], 1)
        self.assertNotIn("bests", events["b"])                          # one worker: no pairs
        lines = (self.run / "watch" / "a.jsonl").read_text().splitlines()
        self.assertEqual([json.loads(x)["worker"] for x in lines], ["a-00", "a-01"])
        self.assertEqual(json.loads(lines[0])["best"], circuit_values(circuit(LADDER[3]), 4))


if __name__ == "__main__":
    unittest.main()
