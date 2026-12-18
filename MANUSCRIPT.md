# A SAT-free parity obstruction for paired rank-48 decompositions of 4 × 4 matrix multiplication on the DPS48 branch

**Keven Crick** · ORCID 0009-0005-1705-5205 · 18 December 2026

## Abstract

Let T be the 4 × 4 × 4 matrix multiplication tensor. We give a SAT-free, human-checkable companion obstruction for the DPS48 branch of target A3, which asks for a rank-48 decomposition of T over ℤ.

Over any commutative ring with a unital ring map to the two-element field, T is not the sum of 24 tensors whose reductions are pairs P + gP. Here g is conjugation by the off-diagonal involution H in all three slots. The 32 normalized outer products of the six-parameter DPS48 frame cancel automatically, so the obstruction needs a pairing hypothesis on only the 16 core products.

The binary argument, the frame algebra and the outer cancellation are formalized in pure-core Lean 4.37.0. Exact finite witnesses at the DPS48 point are checked by kernel reduction. The geometric passage from irreducible components through the DPS48 point to the pairing hypothesis remains a written argument.

## 1. Statement

Index each of the three tensor slots by ordered pairs (a,b) ∈ {0,1,2,3}². Then T_{(a,b),(c,d),(e,f)} = [b=c][d=e][f=a].

Over F₂, let H have zeros on the diagonal and ones elsewhere. Let ℓ = (1,1,0,0)ᵀ and r = (1,0,1,0)ᵀ.

**Theorem A.** Let R be a commutative ring with a unital ring map ρ : R → F₂. Then T, lifted to R with coefficients 0 and 1, is not a sum of 24 R-tensors whose reductions under ρ have the form P + gP with P pure. In particular this holds over ℤ, using reduction modulo 2.

**Theorem B.** Take the normalized DPS48 frame over R at any parameters a, b. The parameters a, b and Δ = 1 − b + a are required to be units, and the incidences are required to be invertible. Then the sum of the 32 outer products plus any eight R-tensors whose reductions are pairs P + gP is not T.

## 2. Proof of Theorem A

1. Over F₂ we have H² = I, Hᵀ = H, Hℓ = ℓ, Hr = r and ℓᵀr = 1.
2. Put φ(A) = ℓᵀAr, and extend Λ(A ⊗ B ⊗ C) = φ(A)φ(B)φ(C) linearly.
3. Since φ(HAH) = (Hℓ)ᵀA(Hr) = φ(A), we get Λ(gP) = Λ(P). Hence Λ(P + gP) = 0, and a sum of 24 such pairs has Λ = 0.
4. On the other hand, Λ(T) = Σ ℓ_a r_b ℓ_b r_d ℓ_d r_a = (ℓᵀr)³ = 1.
5. Reduction by ρ commutes with sums. This gives Theorem A.

## 3. Frames and the outer products

At each of the three spaces, let K be the 4 × 4 matrix with rows (0,1,1,1), (−1,0,a,b), (−1,−a,0,1), (−1,−b,−1,0), and put H_m = K·diag(−ab, 1, −b, a). Then det K = Δ² and H_m² = abΔ·I.

Suppose the frame is a primitive lattice frame with integral incidence projectors and full off-diagonal support, over a local ring whose residue field is F₂. Explicit ratios of frame entries then recover a and b as units. Both reduce to 1, so Δ does too, and every H_m reduces to H.

The reduction of each normalized outer product is a binary pure tensor. The label complement pairs these reductions as P + gP, so the outer sum has Λ = 0 at every admissible parameter. Theorem B follows from Theorem A applied to the eight remaining pair sums.

## 4. What is formalized

The Lean development uses `Init` only. Its 27 declarations are listed in `comparator.json`, and they depend at most on propext, Classical.choice and Quot.sound.

- Theorem A is `DPS48.noPaired48`, `DPS48.noLift` and `DPS48.noInteger`.
- The frame algebra is `DPS48.detK`, `DPS48.inverseK`, `DPS48.squareH`, `DPS48.entry_unit`, `DPS48.tree_units`, `DPS48.frameReduction` and `DPS48.descendFrame`.
- The outer cancellation and Theorem B are `DPS48.outerTable`, `DPS48.redOuter`, `DPS48.outerZero` and `DPS48.noPairedCore`.

**Hypothesis, not formalized.** The core pairing is the named hypothesis `IsPair (red ρ ·)`, together with `Frame` and `Reciprocals`. Two things are not formalized:

- the passage from a ℚ₂-point with integral summands, lying on an irreducible component through the DPS48 point, to this hypothesis;
- the construction of the primitive lattice frame from geometric data.

## 5. Finite witnesses at the DPS48 point

The DPS48 point p is stored as twice its factors, an integer array representing 8T.

- **`Point.lean`** kernel-checks one packed-integer identity encoding Σ (twice factors) = 8T. The step to the 4,096 coordinate equations is a no-carry argument.
- **`Basis.lean`** kernel-checks the signs, projections, dual basis and core spans used for the 256 invariant directions L_p.
- **`Rank.lean`** kernel-checks **acceptance** of an explicit elimination certificate over F₃. It has 2,153 pivots in the 2,304 columns of the Jacobian J = dF_p in the raw factor variables, and 2,237 pivots in the 2,560 columns of [J | L_p]. It also checks the **arithmetic** 2237 − 256 = 1981, 2304 − 323 = 1981 and 2304 − 2153 = 151.

The following are mathematical interpretation and are not formalized:

- that acceptance of the certificate determines these ranks;
- that the rank over ℚ is at least the rank modulo 3;
- that dim L_p = 256;
- the lower bound rank(J mod L_p) ≥ 1981, which needs only that L_p has at most 256 columns;
- the matching upper bound 2304 − 323, where 323 = 45 + 6 + 8(3·8 − 2) + 96 is the dimension of the comparison family.

Smoothness and local dimension 151 at p are due to Soares de Souza.

## 6. Scope and relation to prior work

Chen's SAT-0030 states that no rank-48 scheme over ℤ or ℤ₍₂₎ contains the 32 integral DPS terms. That result fixes the outer terms and allows an arbitrary completion. The present obstruction lets the outer terms move with the frame, but it assumes that the core pairs. Neither statement implies the other, and this work is a companion to SAT-0030, not a replacement for it.

The argument needs residue field F₂. Chen's division-free rank-48 schemes over ℤ[ω] and ℤ[φ] have residue field of order four at 2 and are consistent with it. No lower bound of 49 over ℤ is claimed, and the connected-component question is not decided. Li (Hushan Tech) [3] publishes rational reference representatives of this orbit together with Lean subspace obstructions for a fixed residual; those results concern different statements.

## References

1. Zhiyang Chen. *Low-Rank Schemes for 4x4 Matrix Multiplication: Accuracy Records, Rank-48 Schemes Without 1/2, and Verified Negative Results.* Zenodo, 2026. doi:10.5281/zenodo.24404332
2. Edson Soares de Souza. *Exact Local Dimensions of the Brent Varieties V(4,4,4 | 47) and V(4,4,4 | 48) at Binary Decompositions and the DPS48 Point.* Zenodo, v1.4.0, 2026. doi:10.5281/zenodo.25175221
3. Ziping Li. *Breaking the gamma_max = 128 Stability Barrier, Factored Linear Complexity, and Lean 4 Subspace Obstructions for <4,4,4>:48 Matrix Multiplication.* Zenodo, v1.0.0, 2026. doi:10.5281/zenodo.25334083

The normalized coefficients of the DPS48 point derive from data of the Cloudroom Math campaign (Apache-2.0).
