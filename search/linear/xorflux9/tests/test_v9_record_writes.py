"""v9, 2026-12-12: worker.record_writes = background."""
import tempfile
import unittest
from pathlib import Path
from unittest import mock


class BackgroundRecordWritesTest(unittest.TestCase):
    """worker.record_writes = background writes the same files and index as sync."""

    def _run(self, background, root):
        from xorflux9.campaign.records import RecordWriter
        from xorflux9.tests.test_campaign_records import SPEC
        from xorflux9.tests.test_campaign_stub import LADDER, StubBackend, circuit, toy_target
        target = toy_target()
        context = {"run_id": "run1", "worker": "w-00", "group": "w", "target": "toy4",
                   "matrix_sha256": target.matrix_sha256}
        from xorflux9.campaign import records
        stamp = mock.patch.object(records, "utc_now", return_value="2026-12-13T00:00:00Z")
        stamp.start()
        self.addCleanup(stamp.stop)
        writer = RecordWriter(root / "workers" / "w-00", root, context, StubBackend(), target,
                              SPEC, 4, 32, True, clock=lambda: 1.5, background=background)
        out = []
        same_dag = circuit([[1, 0], [2, 4], [3, 5]])
        for kind, gates in (("record", LADDER[1]), ("record", LADDER[2]), ("gates", LADDER[3]),
                            ("record", LADDER[3]), ("record", LADDER[2] + [[0, 2]])):
            out.append(writer.save({"circuit": circuit(gates), "kind": kind, "ref": "r"}))
        out.append(writer.save({"circuit": same_dag, "kind": "record"}))
        writer.flush()
        files = {p.relative_to(root).as_posix(): p.read_bytes()
                 for p in sorted((root / "workers").rglob("*")) if p.is_file()}
        return out, files, writer.frontier(), writer.skipped

    def test_same_files_index_and_answers(self):
        with tempfile.TemporaryDirectory() as a, tempfile.TemporaryDirectory() as b:
            sync = self._run(False, Path(a))
            bg = self._run(True, Path(b))
        self.assertEqual(sync[0], bg[0])
        self.assertEqual(sorted(sync[1]), sorted(bg[1]))
        for name, data in sync[1].items():
            self.assertEqual(data, bg[1][name], name)
        self.assertEqual(sync[2:], bg[2:])
        self.assertTrue(any(name.endswith(".ncff") for name in sync[1]))

    def test_write_error_surfaces_on_the_engine_thread(self):
        from xorflux9.campaign.records import RecordError
        with tempfile.TemporaryDirectory() as a:
            root = Path(a)
            from xorflux9.campaign import records
            with mock.patch.object(records, "atomic_bytes", side_effect=OSError("disk full")):
                with self.assertRaises(RecordError):
                    self._run(True, root)

if __name__ == "__main__":
    unittest.main()
