"""Copied 64-bit v2 kernels used by ``moves/structural.py``.

The files are copies of the v2 kernels of an earlier version of the search (``search/engines/
vendor_v2/`` of the framework; v4's copy is in ``search/linear/versions/v4-search-framework/engines/
vendor_v2/``). Each one starts with a header that gives
its origin, the SHA-256 of the source file and every change made here. They keep their own
budgets (``max_seconds``), read through a ``clock`` (``v2_deadline_search.WorkClock``): the wall
clock by default, so moves built on them return ``deterministic=False`` proposals, or virtual
time counted in work ticks (``moves.structural.*.budget = "work"``), which makes them replayable.

  v2_deadline_search.py    earliest_witness, deadline-aware reconstruct, optimize_depth3
  v2_structured_search.py  propose(kind='translate' | 'cores')
"""
