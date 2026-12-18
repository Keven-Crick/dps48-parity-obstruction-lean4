# A parity obstruction for paired 4 × 4 matrix multiplication

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25389447.svg)](https://doi.org/10.5281/zenodo.25389447) · **Zenodo (PDF + archive):** [10.5281/zenodo.25389447](https://zenodo.org/records/25389447) (Concept DOI: [10.5281/zenodo.25389446](https://doi.org/10.5281/zenodo.25389446)) · **Writeup:** [kevencrick.com/p/dps48-parity-obstruction-lean4/](https://kevencrick.com/p/dps48-parity-obstruction-lean4/)

Keven Crick (ORCID 0009-0005-1705-5205) · 18 December 2026 · Apache-2.0

This record gives a SAT-free, human-checkable companion obstruction for the DPS48 branch of target A3, which asks for a rank-48 decomposition of the 4 × 4 matrix multiplication tensor over ℤ. The formal part is a pure-core Lean 4.37.0 development. It uses `Init` only: no Mathlib, no `sorry`, no `native_decide` and no added axioms.

## What is proved in Lean

Write T for the 4 × 4 × 4 matrix multiplication tensor. Its coefficient at ((a,b),(c,d),(e,f)) is [b=c][d=e][f=a]; this is the theorem `brent`.

Let H be the 4 × 4 binary matrix with zeros on the diagonal and ones elsewhere. Let ℓ = (1,1,0,0) and r = (1,0,1,0). Over the two-element field, H is symmetric, H² = I, Hℓ = ℓ, Hr = r and ℓᵀr = 1.

1. Put φ(A) = ℓᵀAr. Then φ(HAH) = φ(A).
2. Let Λ be the trilinear functional with Λ(A ⊗ B ⊗ C) = φ(A)φ(B)φ(C). Then every pair P + gP has Λ = 0, where g is conjugation by H in all three slots.
3. Λ(T) = (ℓᵀr)³ = 1.

The following statements are proved and checked by the kernel.

- `DPS48.noPaired48`: T is not a sum of 24 binary pairs P + gP.
- `DPS48.noLift`, `DPS48.noInteger`: the same holds after reduction. Here R is any commutative ring with a unital ring map to the two-element field, and ℤ is the special case using parity. The hypothesis is that each of 24 R-tensors reduces to such a pair.
- `DPS48.frameReduction`, `DPS48.descendFrame`: the frame algebra of the six-parameter outer construction. Suppose the frame is a primitive lattice frame with integral incidence projectors over a local ring whose residue field is the two-element field. Then the parameters a and b are units, Δ = 1 − b + a is a unit, and each H_m reduces to H.
- `DPS48.outerZero`, `DPS48.noPairedCore`: take the 32 normalized outer products of the frame, at **any** admissible parameters. Their reduced contraction vanishes automatically. Hence the outer products plus **eight** further R-tensors whose reductions are pairs P + gP never sum to T.

The length hypotheses (24 pairs, 8 core pairs) are not used by the proofs, so the obstructions hold for any number of pairs.

**Hypothesis.** The pairing of the 16 core products is a named hypothesis. It is `IsPair (red ρ ·)` on the eight core pair sums, together with `Frame` and `Reciprocals`. Three steps are written mathematics and are not formalized:

- the passage from a ℚ₂-point on an irreducible component through the DPS48 point to this hypothesis, which is the local analysis and Zariski-closure argument;
- the construction of a primitive lattice frame from geometric data;
- the persistence of the labeled pairing.

## Scope

- **Residue field.** The argument needs a ring map to the two-element field. It says nothing about extensions whose residue field has more than two elements. Chen's division-free rank-48 schemes over ℤ[ω] and ℤ[φ] have residue field of order four at 2, and they are consistent with this.
- **No general lower bound.** No lower bound of 49 over ℤ is claimed. The full connected-component question is not decided.
- **Chen's SAT-0030.** This is a different statement. It fixes the 32 integral DPS terms and allows an arbitrary completion. The paired-core hypothesis here leaves that broader completion problem untouched. This record is a companion to that result, not a replacement for it.

## Exact finite witnesses at the DPS48 point (`RankAudit/`)

The DPS48 point p is stored as twice its factors in `RankAudit/data/DPS_twice.json`. That integer array represents eight times T. Three standalone Lean files check finite witnesses by kernel reduction.

| File | What the kernel checks | What is mathematical interpretation (not formalized) |
|---|---|---|
| `Point.lean` | The digit range of the packed input (`digitBound`). One packed-integer equality: positive part = negative part + 8T (`scaledPoint`). | Deducing the 4,096 coordinate equations from the packed equality, using the stated no-carry bound 48·4³ + 8 < 4096. |
| `Basis.lean` | Signs, projections, an explicit dual basis in each mode, and the expansion of the core matrices in the three 8-dimensional spans (`dualBasis`, `projected*`, `spans*`). | That the 256 invariant directions are independent, so that dim L_p = 256. |
| `Rank.lean` | **Acceptance** of an explicit linked elimination certificate over the three-element field: 2,153 pivots in the 2,304 Jacobian columns and 2,237 pivots in the 2,560 augmented columns. Also the **arithmetic** identities 2237 − 256 = 1981, 2304 − 323 = 1981 and 2304 − 2153 = 151 (`rankWitness`). | That an accepted certificate determines the rank. That the rank over ℚ is at least the rank modulo 3. That dim L_p = 256. The bound rank(J mod L_p) ≥ 1981, which needs only that L_p has at most 256 columns. The upper bound 2304 − 323 from the family dimension 323 = 45 + 6 + 8·22 + 96. |

No general theorem about vector spaces or the correctness of Gaussian elimination is formalized. The local-dimension and smoothness statements are outside the Lean files. Smoothness at p and local dimension 151 are reported independently by Soares de Souza.

## Replay

Use the official Lean 4.37.0 release. Check the hashes first.

```sh
sha256sum -c SHA256SUMS
lake build
for f in Point Basis Rank; do lean -s65536 -j1 RankAudit/$f.lean; done
```

The Rank check needs a 64 MiB thread stack (`-s65536`). It takes a few minutes and about 2.5 GiB of resident memory. See `VERIFICATION.md` for the recorded checks.

## References

- Zhiyang Chen, *Low-Rank Schemes for 4x4 Matrix Multiplication: Accuracy Records, Rank-48 Schemes Without 1/2, and Verified Negative Results*, 20 November 2026. https://doi.org/10.5281/zenodo.24404332
- Edson Soares de Souza, *Exact Local Dimensions of the Brent Varieties V(4,4,4 | 47) and V(4,4,4 | 48) at Binary Decompositions and the DPS48 Point*, v1.4.0, 14 December 2026. https://doi.org/10.5281/zenodo.25175221
- Ziping Li (Hushan Tech), *Breaking the gamma_max = 128 Stability Barrier, Factored Linear Complexity, and Lean 4 Subspace Obstructions for <4,4,4>:48 Matrix Multiplication*, v1.0.0, 17 December 2026. https://doi.org/10.5281/zenodo.25334083

The normalized coefficients of the DPS48 point derive from data of the Cloudroom Math campaign (Apache-2.0); see `NOTICE`.

---

## Manuscript & Fail-Closed Verification

- **Manuscript:** `latex/main.pdf` (sources in `latex/main.tex`, `latex/references.bib`, `latex/main.bbl`, Version `v1.0.0`, Apache-2.0)
- **Fail-Closed Verification:** `python3 -IB repro/verify_all.py` (add `--lean /path/to/lean [--all]` for live Lean 4.37.0 elaboration)
