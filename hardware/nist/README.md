# NIST's AES MixColumns and InvMixColumns circuits

Byte-identical copies of the NIST circuits that the hardware benchmark compares with XORFlux's
AES MixColumns and InvMixColumns circuits, from [NIST's circuit repository](https://github.com/usnistgov/Circuits)
at commit `3d807741` (the commit of the S-box seeds in `search/nonlinear/seeds/` when the benchmarks
ran, 2026-11-17; the seeds are now at `12030e31`, where NIST also has MixColumns 89@4 and
InvMixColumns 117@5, 103@6, 89@14 and 88@16, which are not benchmarked).
[MANIFEST.json](MANIFEST.json) gives each file's path and URL at that commit and its SHA-256.
NIST's S-box circuits are those of [search/nonlinear/seeds/](../../search/nonlinear/seeds/).
