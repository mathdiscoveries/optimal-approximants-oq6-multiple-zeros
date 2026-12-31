# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact checks for the optimal-approximants manuscript. | Sections 1, 5, 7 | 1 s |
| `paper/figures/make_discovery_architecture.py` | Generate the discovery and proof architecture figure (300 DPI). | Section 1 | 2 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
The timed runs used Python 3.11.2.
The Python import scan found matplotlib.

A folder that the paper names is here inside `paper/`: `data/` is `paper/data/`.

These files belong to the edition 2026-12-31-v8 of the paper.
<!-- One edition, two numbers: readers count the editions that were published, the folder below is numbered by draft. -->
<!-- edition folder 2026-12-31-v10 -->

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `compute.py`: the name of the file format it writes is `paper-numbers-v1`; nothing else differs. SHA-256 of the original: `3e493446631acd4292e6da1b46601b17c0fea40cc5f14bb3691f2176fe515f09`; of this copy: `ba28ec110f4ae8b7f1aae53246d7ba5455ecf5b7083f5993e53f39a4e2cac765`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `e78dfa2351d672dde3235021f3f17a032d63c61ddcaf984ae0a087c5d5af034f`; of this copy: `bfecfa465d623f180dc16c2bae319d22bec48daa3125671651c636c190e5b5db`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
