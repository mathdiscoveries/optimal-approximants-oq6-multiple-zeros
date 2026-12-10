# Optimal polynomial approximants with repeated boundary zeros: a criterion under the doubling condition and a cubic counterexample

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/optimal-approximants-oq6-multiple-zeros
- **Repository:** https://github.com/mathdiscoveries/optimal-approximants-oq6-multiple-zeros
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

`Challenge.lean` holds the intentional Palomar Comparator `sorry` placeholders for the 24 compared theorem statements, while `Solution.lean` and the audited library (`OptimalApproximantsOq6MultipleZeros/`) contain zero `sorry`, zero `native_decide`, and standard axioms only (`propext`, `Quot.sound`, `Classical.choice`). Local axiom verification in `OptimalApproximantsOq6MultipleZeros/Verify.lean` checks 434 explicitly listed declarations. Palomar Comparator checks `Solution.lean` against `Challenge.lean` after submission.

## Prior Work and Antecedents

- **A. Acuaviva and D. Seco**, *"Equidistribution of zeros of some polynomials related to cyclic functions"* (`https://arxiv.org/abs/2110.06788`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Definition 1.2; Theorem 1.4 and Theorem 1.5 for simple zeros; stated expectation quoted verbatim; pointer to Felder and Le.
- **C. Bénéteau and R. Centner**, *"A survey of optimal polynomial approximants, applications to digital filter design, and related open problems"* (`https://arxiv.org/abs/2102.01725`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Open Question 6 (p. 24), Theorem 5.5, and the remark after it.
- **C. Bénéteau, M. Manolaki, and D. Seco**, *"Boundary behavior of optimal polynomial approximants"* (`https://arxiv.org/abs/1901.00694`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Conditions (27) and (28); Theorem 6.1; Theorem 7.1; several-zero outline in (G).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `source_sha256` records reader-copy edits, and `dossier_sha256` records Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts are reissued on each recertification, so their digests can differ from the printed ones.
