"""v9, 2026-12-12: record sidecars skip the directory fsync (the commit marker's covers them)."""
import os
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from xorflux9.campaign import checkpoint


class RecordSidecarFsyncTest(unittest.TestCase):
    def test_sync_dir_false_skips_only_the_directory_fsync(self):
        with tempfile.TemporaryDirectory() as tmp:
            calls = []
            with mock.patch.object(checkpoint, "_fsync_directory",
                                   side_effect=lambda d: calls.append(d)), \
                    mock.patch.object(checkpoint.os, "fsync", wraps=os.fsync) as fsync:
                checkpoint.atomic_text(Path(tmp) / "a.ncff", "x", sync_dir=False)
                checkpoint.atomic_json(Path(tmp) / "a.v.json", {"a": 1}, sync_dir=False)
                self.assertEqual((fsync.call_count, calls), (2, []))
                checkpoint.atomic_json(Path(tmp) / "a.json", {"a": 1})
                self.assertEqual((fsync.call_count, len(calls)), (3, 1))
            self.assertEqual((Path(tmp) / "a.ncff").read_text(), "x")

if __name__ == "__main__":
    unittest.main()
