# Cryptographic commitment

`HASHES.sha256` lists the SHA-256 of every file in release v1.2: the arXiv paper (`paper/a401378.pdf`, `paper/a401378.tex`, `paper/arxiv-source.tar.gz`), the Lean 4 formalization (`lean/Karttunen.lean`), the C++ search and pruning engines, the data, and the proof documentation. It excludes only itself, its `.ots` proof, and this file. Its own SHA-256 is the single cryptographic fingerprint of the release:

```
7cc53f2c2d2befa935ff2a7d262aea52ff5ba90a77e1bfdbf1ded7eb69fb969e
```

`HASHES.sha256.ots` is the OpenTimestamps proof of that file, submitted on 2026-11-29 to four public calendars (`a.pool.opentimestamps.org`, `b.pool.opentimestamps.org`, `eternitywall`, `catallaxy`), anchoring it in the Bitcoin blockchain. Until a Bitcoin block confirms it, `ots verify` reports it as pending.

## Author

Angel Miranda

## Earlier releases

v1.1 was stamped with fingerprint `24cf7856c5e2b59cd16bfbb118653f7591f89e4a84ea027933c810f9fa7fce0b`. v1.2 corrects arithmetic errors (resultant table, sigma(1386^2)), adds an AI-use declaration and LICENSE (CC BY 4.0 + MIT), and removes draft comments and unused hypotheses from one proof in `lean/Karttunen.lean`; it recompiles with rc=0 (`lean/compile_v1.2.log`).

v1.0 was stamped with fingerprint `1b0e642ffdda7f53d7821e0c5f8f849efc367fddf8ea79b214f5862f479d4f7a`. v1.1 corrects the author list: Angel Miranda is the sole author. It changes only the paper (the author line), README and CITATION; the Lean file, engines and data are byte-identical.

## Verify

```sh
git checkout v1.2                  # the manifest certifies the v1.2 tag
shasum -a 256 -c HASHES.sha256     # every file matches the commitment
shasum -a 256 HASHES.sha256        # prints the fingerprint above
ots verify HASHES.sha256.ots       # Bitcoin-anchored timestamp (pip install opentimestamps-client)
```

The git tag `v1.1` and the GitHub release carry the same fingerprint.

After the v1.2 tag, `README.md`, `CITATION.cff` and this file were edited on `main` only to add the Zenodo DOI 10.5281/zenodo.24660683; the Zenodo deposit carries the same `HASHES.sha256`.
