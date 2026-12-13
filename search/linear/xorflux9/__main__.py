"""Entry point: ``python3 search/linear/xorflux9 ...`` from the repository root, or
``python3 -m xorflux9 ...`` with ``search/linear/`` on the path (see ``cli.py``)."""
import os
import sys

if not __package__:
    # Run as a directory (`python3 search/linear/xorflux9`): import the package from its parent
    # instead of putting the package directory itself on sys.path.
    _here = os.path.dirname(os.path.abspath(__file__))
    sys.path[0] = os.path.dirname(_here)
    _prog = "python3 " + os.path.relpath(_here)
else:
    _prog = "python3 -m xorflux9"

from xorflux9.cli import main  # noqa: E402

raise SystemExit(main(prog=_prog))
