"""Collect every module's ``KNOBS`` section into one schema.

Add a module here when it declares knobs.  A module may declare one ``Section`` as ``KNOBS`` or
several as a tuple ``KNOBS = (Section(...), Section(...))``.
"""
from __future__ import annotations

import importlib
from functools import lru_cache

from .schema import Schema, Section

MODULES = (
    "xorflux9.core.budget",
    "xorflux9.core.objective",
    "xorflux9.moves.walk",
    "xorflux9.moves.lns",
    "xorflux9.moves.rebuild",
    "xorflux9.moves.depth",
    "xorflux9.moves.structural",
    "xorflux9.moves.depth3",
    "xorflux9.moves.construct",
    "xorflux9.engine.loop",
    "xorflux9.engine.acceptance",
    "xorflux9.engine.scheduler",
    "xorflux9.engine.archive",
    "xorflux9.engine.restart",
    "xorflux9.engine.phase",
    "xorflux9.telemetry.recorder",
    "xorflux9.campaign.coordinator",
    "xorflux9.campaign.worker",
    "xorflux9.campaign.sharing",
)


def sections():
    """Every declared Section, in module order."""
    out = []
    for name in MODULES:
        module = importlib.import_module(name)
        declared = getattr(module, "KNOBS", ())
        if isinstance(declared, Section):
            declared = (declared,)
        out.extend(declared)
    return out


@lru_cache(maxsize=1)
def schema() -> Schema:
    """The full schema (cached; modules are imported once)."""
    return Schema(sections())
