# Provenance and review status

**Author:** Joe Bachir.
**Artifact:** the Lean 4 project `mixcolumns88`, Route98 edition (December 2026), shipped by the
author as `AES-MixColumns-Lean-Route98.zip` inside the later archive
`AES-MixColumns-Lean-JointRank.zip` (received 2026-12-24).
**Package edition:** 1 January 2027, assembled with language-model assistance at the author's
request; the verification runs were executed on the author's servers.

The Lean development was written with large-language-model assistance under the author's direction.
Its mathematics is checked by the Lean kernel (trusted base in [README.md](README.md)). No
independent human referee has reviewed the informal notes, and none is claimed.

## Pinned source

- Archive: `AES-MixColumns-Lean-Route98.zip`, 3,429,571 bytes,
  SHA-256 `84a55d693bfb3934fcdb913cdf0a89fe3206c7c138d78554249df5f21ddc5294`.
- Contents: one directory `full/`, copied here verbatim as `lean/` (1,786 files: 1,703 `.lean`
  modules, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `verify.sh`, `SHA256SUMS`,
  `checks/` with the audit sources, Python checkers, their recorded outputs and the author's run
  logs, and the notes `*.md`). Nothing was added to or removed from `lean/`.
- `lean/SHA256SUMS` is the author's manifest; it was re-checked on the copy in this repository
  (`sha256sum --quiet -c SHA256SUMS` passes). [SHA256SUMS.txt](SHA256SUMS.txt) covers this
  package's own documents and the manifest file.

## Relationship to the other folders

`mixcolumns-lb75` is a written proof note with exact certificates, not formalized. This folder is a
different argument, entirely inside Lean, and gives the stronger bound. `mixcolumns-lb75-open-cases`
records partial progress toward 76 inside the 75 note's framework; it stays as a record and is no
longer the frontier. The author's December 2026 JointRank checkpoint (necessary conditions for a
76-gate circuit, two explicitly external premises) is not part of this repository.

## Verification history

See [VERIFICATION.md](VERIFICATION.md#records).
