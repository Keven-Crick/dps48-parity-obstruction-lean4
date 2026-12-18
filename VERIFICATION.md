# Verification record

All checks used the official Lean 4.37.0 release binaries (commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d), with one worker, an 8 GiB Lean memory limit and a 64 GiB address-space limit.

- x86_64 `bin/lean` SHA-256: d42bdbe506509e88ecadfef183c0df6f55ddb4dd0c7a9933cb224000c0688490
- aarch64 `bin/lean` SHA-256: 0575085986a3f5e80231fe297f710449847b31248919325df4af334b8cd33735

Each file was checked as delivered. The two dotted modules were also checked with their `#print axioms` lines appended. Every check reported 0 errors and 0 warnings. Both architectures gave identical axiom sets, theorem by theorem.

| File | Audited theorems | Axioms | x86_64 time | aarch64 time |
|---|---|---|---:|---:|
| `DPS48Obstruction/Solution.lean` | 27 (see `comparator.json`) | ⊆ {propext, Classical.choice, Quot.sound} | 8.2 s | 2.9 s |
| `DPS48Obstruction/Challenge.lean` | 27 (same statements) | same as Solution, theorem by theorem | 7.9 s | 3.0 s |
| `RankAudit/Point.lean` | `digitBound`, `scaledPoint` | propext, Classical.choice | 1.2 s | 0.5 s |
| `RankAudit/Basis.lean` | `dualBasis`, `projected2`, `spans2_12` | propext, Classical.choice | 2.6 s | 1.1 s |
| `RankAudit/Rank.lean` | `rankWitness` | propext, Classical.choice | 181.4 s | 79.5 s |

`Rank.lean` was run with a 64 MiB thread stack (`-s65536`), and its peak resident memory was about 2.5 GiB.

In Solution, `linearity` and `trilinear` depend on {propext, Quot.sound}, `red_total` depends on {Quot.sound}, and the other 24 theorems depend on all three standard axioms.

## Comparator

The Lake package was built from a clean source tree, producing `lake-manifest.json`. `lake comparator --config comparator.json` then accepted all 27 theorem names with the permitted axioms {propext, Quot.sound, Classical.choice}.

A second run registered the bundled external kernel, and both the Lean default kernel and the nanoda kernel accepted the solution.

## Independent cross-checks

All of these were computed outside Lean from the files in this archive.

- The 32 outer products produced by the frame construction, at the parameters (1,1), (1,1), (−1,−1) of the DPS48 point, coincide exactly with products 0–31 of the point.
- The label complement used by `bitPair` is a fixed-point-free involution on those products.
- The packed input of `Point.lean` decodes exactly to `RankAudit/data/DPS_twice.json`.

A separate kernel check confirmed three further facts:

- The coordinate tensor `target` agrees with the row-major convention [b=c][d=e][f=a] on all 4,096 coordinates.
- At the DPS48 point all 96 outer incidences are ±1, so the reciprocal hypothesis of `noPairedCore` holds over ℤ with the identity as reciprocal.
- `noPairedCore` instantiates at that point.

## Specification-mutation test

The 99 declarations of `DPS48Obstruction/Solution.lean` were mutated deterministically. The test used several operator families covering hypotheses, conclusions, constants, predicates and definitions, and each mutant was re-checked with the full module.

| Outcome | Count |
|---|---:|
| Mutants | 372 |
| Killed | 335 |
| Survived | 35 |
| Syntactically invalid | 2 |
| Vacuity probes (none triggered) | 64 |

Every survivor was reviewed:

- **Equivalent controls (12).** These duplicate an existing hypothesis.
- **Heartbeat-limit perturbations (3).** These change no statement.
- **Five arithmetic perturbations of `minor` and `det4`.** Each leaves det4(K(a,b)) unchanged. `detK` therefore still holds, and no other theorem uses it. The unmutated `det4` agrees with the Leibniz determinant on random integer matrices.
- **Replacing the check predicate `supported` by `true` (1).** `supported` appears only inside the finite table check `outerTable`.
- **Changing the frame index of the second covector in `factor` (1).** The binary reductions of the frame lines do not depend on the frame parameters, so the theorems remain true for the altered family. Independently, the delivered `factor` reproduces products 0–31 of the DPS48 point exactly.
- **Weakening of the length hypotheses of `noPaired48` and `noPairedCore` (6 hypothesis drops, replacements and negations, plus 4 ±1 changes of the length).** The proofs do not use these hypotheses.
- **Conjunct drops in `fixedVectors` and `outerTable`, and a modulus change in the helper `parity_cases` (3).** Each yields a weaker statement that remains true.
