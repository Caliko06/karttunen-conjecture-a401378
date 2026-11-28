# Cryptographic commitment

`HASHES.sha256` lists the SHA-256 of every file in release v1.0: the arXiv paper (`paper/a401378.pdf`, `paper/a401378.tex`, `paper/arxiv-source.tar.gz`), the Lean 4 formalization (`lean/Karttunen.lean`), the C++ search and pruning engines, the data, and the proof documentation. It excludes only itself, its `.ots` proof, and this file. Its own SHA-256 is the single cryptographic fingerprint of the release:

```
1b0e642ffdda7f53d7821e0c5f8f849efc367fddf8ea79b214f5862f479d4f7a
```

`HASHES.sha256.ots` is the OpenTimestamps proof of that file, submitted on 2026-11-28 to four public calendars (`a.pool.opentimestamps.org`, `b.pool.opentimestamps.org`, `eternitywall`, `catallaxy`), anchoring it in the Bitcoin blockchain. Until a Bitcoin block confirms it, `ots verify` reports it as pending.

## Authors

Angel Miranda, Petronila Petrovich, Glenn Weri

## Verify

```sh
shasum -a 256 -c HASHES.sha256     # every file matches the commitment
shasum -a 256 HASHES.sha256        # prints the fingerprint above
ots verify HASHES.sha256.ots       # Bitcoin-anchored timestamp (pip install opentimestamps-client)
```

The git tag `v1.0` and the GitHub release carry the same fingerprint.
