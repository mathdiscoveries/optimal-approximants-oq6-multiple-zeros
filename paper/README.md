# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact checks for the optimal-approximants manuscript. | Sections 1, 5, 7 | 7 s |
| `paper/figures/make_discovery_architecture.py` | Generate the discovery and proof architecture figure (300 DPI). | Section 1 | 182 s |
| `paper/figures/make_hero.py` | Generate the page-1 hero: threshold, cubic growth, doubling decay. | not named in the text | 12 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.

A folder that the paper names is here inside `paper/`: `data/` is `paper/data/`.

These files belong to the edition 2026-12-24-v8 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `compute.py`: the name of the file format it writes is `paper-numbers-v1`; nothing else differs. SHA-256 of the original: `000976a44cf6bcefa2fb32a7f531f9904b7f7f031d70127664d6205567d88419`; of this copy: `2dc0f3104a95e65086241315744778d475baef113bc0cea1a1864c2704f7df64`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `d950405e6d04a9d315b90e5b6499219b17789d67054e672ba4f738be204407dc`; of this copy: `90234aeaa6798b7e9748e93baaa98a49ec05359ca9bfad42b1252a0648410b41`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
