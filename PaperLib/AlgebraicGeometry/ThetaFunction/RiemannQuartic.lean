module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weber's Bitangent Matrix and Riemann's Plane Quartic Reconstruction

This module develops the genus-$3$ algebraic reconstruction of a non-hyperelliptic plane quartic
from Weber's bitangent matrix and Riemann's linear system:

1. **Weber's $3 \times 3$ Bitangent Matrix and Normalized Theta Squares**:
   Given theta constants $\vartheta : \mathrm{Fin}\,64 \to K$ over a field $K$, we define Weber's
   bitangent matrix `weberBitangentMatrix ϑ : Matrix (Fin 3) (Fin 3) K` and the normalized theta
   squares `normalizedThetaSq ϑ m = (ϑ m) ^ 2 / (ϑ 0) ^ 2`, proving the first-column square
   formulas in terms of `normalizedThetaSq` and the three column-product square identities.
2. **Riemann's Quartic Theta Relations and Sign-Free Bitangent Recovery**:
   We define the three quartic theta relations `RiemannQuarticThetaRel ϑ` over any commutative ring,
   derive all six squared octic identities, deduce all six normalized-theta-square formulas for
   `2 * α_{i, 0} * α_{i, 1}` and `2 * α_{i, 0} * α_{i, 2}` over a field with explicit nonzero
   denominator guards, and establish sign-choice invariance (`ε ∈ {±1}`) of the recovered bitangent
   lines.
3. **Riemann's Linear System and Plane Quartic Bitangency**:
   We define the linear system predicates `IsRiemannUVector`, `IsRiemannKVector`,
   `SatisfiesRiemannXiRows`, and `SatisfiesRiemannSystem`, prove consistency of the overdetermined
   $4 \times 3$ system (`sum_xi_eq_neg_add_of_satisfiesRiemannXiRows`,
   `satisfiesRiemannSystem_iff_rows`), define Riemann's quartic polynomial `riemannQuarticPoly`,
   prove its three symmetric forms, and prove bitangency along all seven Aronhold lines with
   explicit square roots.
4. **Non-Vacuity and Non-Tautology Witnesses**:
   We exhibit explicit rational theta values `exampleWeberTheta` satisfying
   `RiemannQuarticThetaRel` with all entries nonzero, together with rational vectors satisfying
   `IsRiemannUVector`, `IsRiemannKVector`, and `SatisfiesRiemannSystem` for
   `exampleRiemannAlpha = weberBitangentMatrix exampleWeberTheta`, as well as negative witnesses
   refuting each predicate.

## Main declarations

- `AlgebraicGeometry.weberBitangentMatrix`, `AlgebraicGeometry.normalizedThetaSq`,
  `AlgebraicGeometry.weberBitangentMatrix_sq_zero_zero`,
  `AlgebraicGeometry.weberBitangentMatrix_sq_one_zero`,
  `AlgebraicGeometry.weberBitangentMatrix_sq_two_zero`,
  `AlgebraicGeometry.weberBitangentMatrix_col_prod_zero`,
  `AlgebraicGeometry.weberBitangentMatrix_col_prod_one`,
  `AlgebraicGeometry.weberBitangentMatrix_col_prod_two`.
- `AlgebraicGeometry.RiemannQuarticThetaRel`,
  `AlgebraicGeometry.two_mul_weberBitangentMatrix_zero_zero_mul_zero_one`,
  `AlgebraicGeometry.two_mul_weberBitangentMatrix_zero_zero_mul_zero_two`,
  `AlgebraicGeometry.two_mul_weberBitangentMatrix_one_zero_mul_one_one`,
  `AlgebraicGeometry.two_mul_weberBitangentMatrix_one_zero_mul_one_two`,
  `AlgebraicGeometry.two_mul_weberBitangentMatrix_two_zero_mul_two_one`,
  `AlgebraicGeometry.two_mul_weberBitangentMatrix_two_zero_mul_two_two`,
  `AlgebraicGeometry.div_eps_mul_weberBitangentMatrix`,
  `AlgebraicGeometry.weberBitangentLine_smul_iff`.
- `AlgebraicGeometry.IsRiemannUVector`, `AlgebraicGeometry.IsRiemannKVector`,
  `AlgebraicGeometry.SatisfiesRiemannXiRows`, `AlgebraicGeometry.SatisfiesRiemannSystem`,
  `AlgebraicGeometry.sum_xi_eq_neg_add_of_satisfiesRiemannXiRows`,
  `AlgebraicGeometry.satisfiesRiemannSystem_iff_rows`,
  `AlgebraicGeometry.riemannQuarticPoly`,
  `AlgebraicGeometry.riemannQuarticPoly_bitangent_x`,
  `AlgebraicGeometry.riemannQuarticPoly_bitangent_y`,
  `AlgebraicGeometry.riemannQuarticPoly_bitangent_z`,
  `AlgebraicGeometry.riemannQuarticPoly_bitangent_sum`,
  `AlgebraicGeometry.riemannQuarticPoly_bitangent_row`.
- `AlgebraicGeometry.exampleWeberTheta`, `AlgebraicGeometry.exampleRiemannAlpha`,
  `AlgebraicGeometry.exampleRiemannU`, `AlgebraicGeometry.exampleRiemannK`,
  `AlgebraicGeometry.exampleRiemannXi`.
-/

public section

namespace AlgebraicGeometry

open scoped BigOperators

/-! ### Weber's Bitangent Matrix and Normalized Theta Squares -/

section WeberBitangentMatrix

variable {K : Type*} [Field K]

/-- Weber's $3 \times 3$ bitangent matrix $(\alpha_{i,j})_{0 \le i,j < 3}$ formed from genus-$3$
theta constants $\vartheta : \mathrm{Fin}\,64 \to K$ over a field $K$. -/
def weberBitangentMatrix (ϑ : Fin 64 → K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => ϑ 5 * ϑ 12 / (ϑ 33 * ϑ 40)
    | 0, 1 => ϑ 21 * ϑ 28 / (ϑ 49 * ϑ 56)
    | 0, 2 => ϑ 7 * ϑ 14 / (ϑ 35 * ϑ 42)
    | 1, 0 => ϑ 5 * ϑ 27 / (ϑ 40 * ϑ 54)
    | 1, 1 => ϑ 2 * ϑ 28 / (ϑ 47 * ϑ 49)
    | 1, 2 => ϑ 14 * ϑ 16 / (ϑ 35 * ϑ 61)
    | 2, 0 => -(ϑ 12 * ϑ 27 / (ϑ 33 * ϑ 54))
    | 2, 1 => ϑ 2 * ϑ 21 / (ϑ 47 * ϑ 56)
    | 2, 2 => ϑ 7 * ϑ 16 / (ϑ 42 * ϑ 61)

/-- Unfolding identity for `weberBitangentMatrix`. -/
theorem weberBitangentMatrix_def (ϑ : Fin 64 → K) :
    weberBitangentMatrix ϑ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => ϑ 5 * ϑ 12 / (ϑ 33 * ϑ 40)
        | 0, 1 => ϑ 21 * ϑ 28 / (ϑ 49 * ϑ 56)
        | 0, 2 => ϑ 7 * ϑ 14 / (ϑ 35 * ϑ 42)
        | 1, 0 => ϑ 5 * ϑ 27 / (ϑ 40 * ϑ 54)
        | 1, 1 => ϑ 2 * ϑ 28 / (ϑ 47 * ϑ 49)
        | 1, 2 => ϑ 14 * ϑ 16 / (ϑ 35 * ϑ 61)
        | 2, 0 => -(ϑ 12 * ϑ 27 / (ϑ 33 * ϑ 54))
        | 2, 1 => ϑ 2 * ϑ 21 / (ϑ 47 * ϑ 56)
        | 2, 2 => ϑ 7 * ϑ 16 / (ϑ 42 * ϑ 61) := (rfl)

@[simp, grind =]
lemma weberBitangentMatrix_zero_zero (ϑ : Fin 64 → K) :
    weberBitangentMatrix ϑ 0 0 = ϑ 5 * ϑ 12 / (ϑ 33 * ϑ 40) := (rfl)

@[simp, grind =]
lemma weberBitangentMatrix_zero_one (ϑ : Fin 64 → K) :
    weberBitangentMatrix ϑ 0 1 = ϑ 21 * ϑ 28 / (ϑ 49 * ϑ 56) := (rfl)

@[simp, grind =]
lemma weberBitangentMatrix_zero_two (ϑ : Fin 64 → K) :
    weberBitangentMatrix ϑ 0 2 = ϑ 7 * ϑ 14 / (ϑ 35 * ϑ 42) := (rfl)

@[simp, grind =]
lemma weberBitangentMatrix_one_zero (ϑ : Fin 64 → K) :
    weberBitangentMatrix ϑ 1 0 = ϑ 5 * ϑ 27 / (ϑ 40 * ϑ 54) := (rfl)

@[simp, grind =]
lemma weberBitangentMatrix_one_one (ϑ : Fin 64 → K) :
    weberBitangentMatrix ϑ 1 1 = ϑ 2 * ϑ 28 / (ϑ 47 * ϑ 49) := (rfl)

@[simp, grind =]
lemma weberBitangentMatrix_one_two (ϑ : Fin 64 → K) :
    weberBitangentMatrix ϑ 1 2 = ϑ 14 * ϑ 16 / (ϑ 35 * ϑ 61) := (rfl)

@[simp, grind =]
lemma weberBitangentMatrix_two_zero (ϑ : Fin 64 → K) :
    weberBitangentMatrix ϑ 2 0 = -(ϑ 12 * ϑ 27 / (ϑ 33 * ϑ 54)) := (rfl)

@[simp, grind =]
lemma weberBitangentMatrix_two_one (ϑ : Fin 64 → K) :
    weberBitangentMatrix ϑ 2 1 = ϑ 2 * ϑ 21 / (ϑ 47 * ϑ 56) := (rfl)

@[simp, grind =]
lemma weberBitangentMatrix_two_two (ϑ : Fin 64 → K) :
    weberBitangentMatrix ϑ 2 2 = ϑ 7 * ϑ 16 / (ϑ 42 * ϑ 61) := (rfl)

/-- Normalized theta square $\vartheta_m^2 / \vartheta_0^2$ for a genus-$3$ theta function
$\vartheta : \mathrm{Fin}\,64 \to K$ over a field $K$. -/
def normalizedThetaSq (ϑ : Fin 64 → K) (m : Fin 64) : K :=
  (ϑ m) ^ 2 / (ϑ 0) ^ 2

/-- Unfolding identity for `normalizedThetaSq`. -/
theorem normalizedThetaSq_def (ϑ : Fin 64 → K) (m : Fin 64) :
    normalizedThetaSq ϑ m = (ϑ m) ^ 2 / (ϑ 0) ^ 2 := (rfl)

@[simp, grind =]
lemma normalizedThetaSq_apply (ϑ : Fin 64 → K) (m : Fin 64) :
    normalizedThetaSq ϑ m = (ϑ m) ^ 2 / (ϑ 0) ^ 2 := (rfl)

/-- At the zero characteristic, `normalizedThetaSq ϑ 0 = 1` whenever `ϑ 0 ≠ 0`. -/
theorem normalizedThetaSq_zero {ϑ : Fin 64 → K} (h0 : ϑ 0 ≠ 0) :
    normalizedThetaSq ϑ 0 = 1 := by
  simp only [normalizedThetaSq_apply]
  exact div_self (pow_ne_zero 2 h0)

/-- Projective invariance of `normalizedThetaSq` under nonzero uniform scaling of `ϑ`. -/
theorem normalizedThetaSq_smul {ϑ : Fin 64 → K} {c : K} (hc : c ≠ 0) (m : Fin 64) :
    normalizedThetaSq (fun i ↦ c * ϑ i) m = normalizedThetaSq ϑ m := by
  simp only [normalizedThetaSq_apply, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hc)

private lemma sq_div_mul_eq_normalized {a b c d e : K} (he : e ≠ 0) :
    (a * b / (c * d)) ^ 2 = (a ^ 2 / e ^ 2) * (b ^ 2 / e ^ 2) /
      ((c ^ 2 / e ^ 2) * (d ^ 2 / e ^ 2)) := by
  have he2 : e ^ 2 ≠ 0 := pow_ne_zero 2 he
  have hnum : (a ^ 2 / e ^ 2) * (b ^ 2 / e ^ 2) = (a * b) ^ 2 / (e ^ 2 * e ^ 2) := by ring
  have hden : (c ^ 2 / e ^ 2) * (d ^ 2 / e ^ 2) = (c * d) ^ 2 / (e ^ 2 * e ^ 2) := by ring
  rw [hnum, hden, div_div_div_cancel_right₀ (mul_ne_zero he2 he2), div_pow]

/-- First-column square identity for entry `(0, 0)` of `weberBitangentMatrix` in terms of
`normalizedThetaSq` when `ϑ 0 ≠ 0`. -/
theorem weberBitangentMatrix_sq_zero_zero {ϑ : Fin 64 → K} (h0 : ϑ 0 ≠ 0) :
    (weberBitangentMatrix ϑ 0 0) ^ 2 =
      normalizedThetaSq ϑ 5 * normalizedThetaSq ϑ 12 /
        (normalizedThetaSq ϑ 33 * normalizedThetaSq ϑ 40) :=
  sq_div_mul_eq_normalized h0

/-- First-column square identity for entry `(1, 0)` of `weberBitangentMatrix` in terms of
`normalizedThetaSq` when `ϑ 0 ≠ 0`. -/
theorem weberBitangentMatrix_sq_one_zero {ϑ : Fin 64 → K} (h0 : ϑ 0 ≠ 0) :
    (weberBitangentMatrix ϑ 1 0) ^ 2 =
      normalizedThetaSq ϑ 5 * normalizedThetaSq ϑ 27 /
        (normalizedThetaSq ϑ 40 * normalizedThetaSq ϑ 54) :=
  sq_div_mul_eq_normalized h0

/-- First-column square identity for entry `(2, 0)` of `weberBitangentMatrix` in terms of
`normalizedThetaSq` when `ϑ 0 ≠ 0`. -/
theorem weberBitangentMatrix_sq_two_zero {ϑ : Fin 64 → K} (h0 : ϑ 0 ≠ 0) :
    (weberBitangentMatrix ϑ 2 0) ^ 2 =
      normalizedThetaSq ϑ 12 * normalizedThetaSq ϑ 27 /
        (normalizedThetaSq ϑ 33 * normalizedThetaSq ϑ 54) := by
  simp only [weberBitangentMatrix_two_zero, neg_sq]
  exact sq_div_mul_eq_normalized h0

/-- Column-0 product identity for `weberBitangentMatrix`:
`α_{0,0} * α_{1,0} * α_{2,0} = -(ϑ 5 * ϑ 12 * ϑ 27 / (ϑ 33 * ϑ 40 * ϑ 54)) ^ 2`. -/
theorem weberBitangentMatrix_col_prod_zero (ϑ : Fin 64 → K) :
    weberBitangentMatrix ϑ 0 0 * weberBitangentMatrix ϑ 1 0 * weberBitangentMatrix ϑ 2 0 =
      -(ϑ 5 * ϑ 12 * ϑ 27 / (ϑ 33 * ϑ 40 * ϑ 54)) ^ 2 := by
  simp only [weberBitangentMatrix_zero_zero, weberBitangentMatrix_one_zero,
    weberBitangentMatrix_two_zero, div_eq_mul_inv, mul_inv]
  ring

/-- Column-1 product identity for `weberBitangentMatrix`:
`α_{0,1} * α_{1,1} * α_{2,1} = (ϑ 2 * ϑ 21 * ϑ 28 / (ϑ 47 * ϑ 49 * ϑ 56)) ^ 2`. -/
theorem weberBitangentMatrix_col_prod_one (ϑ : Fin 64 → K) :
    weberBitangentMatrix ϑ 0 1 * weberBitangentMatrix ϑ 1 1 * weberBitangentMatrix ϑ 2 1 =
      (ϑ 2 * ϑ 21 * ϑ 28 / (ϑ 47 * ϑ 49 * ϑ 56)) ^ 2 := by
  simp only [weberBitangentMatrix_zero_one, weberBitangentMatrix_one_one,
    weberBitangentMatrix_two_one, div_eq_mul_inv, mul_inv]
  ring

/-- Column-2 product identity for `weberBitangentMatrix`:
`α_{0,2} * α_{1,2} * α_{2,2} = (ϑ 7 * ϑ 14 * ϑ 16 / (ϑ 35 * ϑ 42 * ϑ 61)) ^ 2`. -/
theorem weberBitangentMatrix_col_prod_two (ϑ : Fin 64 → K) :
    weberBitangentMatrix ϑ 0 2 * weberBitangentMatrix ϑ 1 2 * weberBitangentMatrix ϑ 2 2 =
      (ϑ 7 * ϑ 14 * ϑ 16 / (ϑ 35 * ϑ 42 * ϑ 61)) ^ 2 := by
  simp only [weberBitangentMatrix_zero_two, weberBitangentMatrix_one_two,
    weberBitangentMatrix_two_two, div_eq_mul_inv, mul_inv]
  ring

end WeberBitangentMatrix

/-! ### Riemann's Quartic Theta Relations and Sign-Free Bitangent Recovery -/

section RiemannQuarticThetaRel

/-- Riemann's three quartic theta relations governing the rows of Weber's bitangent matrix over
any commutative ring $R$. -/
def RiemannQuarticThetaRel {R : Type*} [CommRing R] (ϑ : Fin 64 → R) : Prop :=
  ϑ 5 * ϑ 12 * ϑ 33 * ϑ 40 - ϑ 21 * ϑ 28 * ϑ 49 * ϑ 56 - ϑ 42 * ϑ 35 * ϑ 14 * ϑ 7 = 0 ∧
  ϑ 49 * ϑ 47 * ϑ 28 * ϑ 2 - ϑ 54 * ϑ 40 * ϑ 27 * ϑ 5 - ϑ 61 * ϑ 35 * ϑ 16 * ϑ 14 = 0 ∧
  ϑ 54 * ϑ 33 * ϑ 27 * ϑ 12 - ϑ 56 * ϑ 47 * ϑ 21 * ϑ 2 + ϑ 61 * ϑ 42 * ϑ 16 * ϑ 7 = 0

/-- Unfolding identity for `RiemannQuarticThetaRel`. -/
theorem riemannQuarticThetaRel_def {R : Type*} [CommRing R] (ϑ : Fin 64 → R) :
    RiemannQuarticThetaRel ϑ =
      (ϑ 5 * ϑ 12 * ϑ 33 * ϑ 40 - ϑ 21 * ϑ 28 * ϑ 49 * ϑ 56 - ϑ 42 * ϑ 35 * ϑ 14 * ϑ 7 = 0 ∧
       ϑ 49 * ϑ 47 * ϑ 28 * ϑ 2 - ϑ 54 * ϑ 40 * ϑ 27 * ϑ 5 - ϑ 61 * ϑ 35 * ϑ 16 * ϑ 14 = 0 ∧
       ϑ 54 * ϑ 33 * ϑ 27 * ϑ 12 - ϑ 56 * ϑ 47 * ϑ 21 * ϑ 2 + ϑ 61 * ϑ 42 * ϑ 16 * ϑ 7 = 0) :=
  (rfl)

@[simp, grind =]
lemma riemannQuarticThetaRel_iff {R : Type*} [CommRing R] (ϑ : Fin 64 → R) :
    RiemannQuarticThetaRel ϑ ↔
      ϑ 5 * ϑ 12 * ϑ 33 * ϑ 40 - ϑ 21 * ϑ 28 * ϑ 49 * ϑ 56 - ϑ 42 * ϑ 35 * ϑ 14 * ϑ 7 = 0 ∧
      ϑ 49 * ϑ 47 * ϑ 28 * ϑ 2 - ϑ 54 * ϑ 40 * ϑ 27 * ϑ 5 - ϑ 61 * ϑ 35 * ϑ 16 * ϑ 14 = 0 ∧
      ϑ 54 * ϑ 33 * ϑ 27 * ϑ 12 - ϑ 56 * ϑ 47 * ϑ 21 * ϑ 2 + ϑ 61 * ϑ 42 * ϑ 16 * ϑ 7 = 0 :=
  Iff.rfl

section OcticIdentities

variable {R : Type*} [CommRing R] {ϑ : Fin 64 → R}

/-- Squared octic identity from the first Riemann quartic relation isolating the `(0, 2)` term. -/
theorem RiemannQuarticThetaRel.sq_zero_two (h : RiemannQuarticThetaRel ϑ) :
    (ϑ 42 * ϑ 35 * ϑ 14 * ϑ 7) ^ 2 =
      (ϑ 5 * ϑ 12 * ϑ 33 * ϑ 40) ^ 2 + (ϑ 21 * ϑ 28 * ϑ 49 * ϑ 56) ^ 2 -
        2 * (ϑ 5 * ϑ 12 * ϑ 33 * ϑ 40) * (ϑ 21 * ϑ 28 * ϑ 49 * ϑ 56) := by
  linear_combination
    -(ϑ 5 * ϑ 12 * ϑ 33 * ϑ 40 - ϑ 21 * ϑ 28 * ϑ 49 * ϑ 56 + ϑ 42 * ϑ 35 * ϑ 14 * ϑ 7) * h.1

/-- Squared octic identity from the first Riemann quartic relation isolating the `(0, 1)` term. -/
theorem RiemannQuarticThetaRel.sq_zero_one (h : RiemannQuarticThetaRel ϑ) :
    (ϑ 21 * ϑ 28 * ϑ 49 * ϑ 56) ^ 2 =
      (ϑ 5 * ϑ 12 * ϑ 33 * ϑ 40) ^ 2 + (ϑ 42 * ϑ 35 * ϑ 14 * ϑ 7) ^ 2 -
        2 * (ϑ 5 * ϑ 12 * ϑ 33 * ϑ 40) * (ϑ 42 * ϑ 35 * ϑ 14 * ϑ 7) := by
  linear_combination
    -(ϑ 5 * ϑ 12 * ϑ 33 * ϑ 40 + ϑ 21 * ϑ 28 * ϑ 49 * ϑ 56 - ϑ 42 * ϑ 35 * ϑ 14 * ϑ 7) * h.1

/-- Squared octic identity from the second Riemann quartic relation isolating the `(1, 2)` term. -/
theorem RiemannQuarticThetaRel.sq_one_two (h : RiemannQuarticThetaRel ϑ) :
    (ϑ 61 * ϑ 35 * ϑ 16 * ϑ 14) ^ 2 =
      (ϑ 49 * ϑ 47 * ϑ 28 * ϑ 2) ^ 2 + (ϑ 54 * ϑ 40 * ϑ 27 * ϑ 5) ^ 2 -
        2 * (ϑ 49 * ϑ 47 * ϑ 28 * ϑ 2) * (ϑ 54 * ϑ 40 * ϑ 27 * ϑ 5) := by
  linear_combination
    -(ϑ 49 * ϑ 47 * ϑ 28 * ϑ 2 - ϑ 54 * ϑ 40 * ϑ 27 * ϑ 5 + ϑ 61 * ϑ 35 * ϑ 16 * ϑ 14) * h.2.1

/-- Squared octic identity from the second Riemann quartic relation isolating the `(1, 1)` term. -/
theorem RiemannQuarticThetaRel.sq_one_one (h : RiemannQuarticThetaRel ϑ) :
    (ϑ 49 * ϑ 47 * ϑ 28 * ϑ 2) ^ 2 =
      (ϑ 54 * ϑ 40 * ϑ 27 * ϑ 5) ^ 2 + (ϑ 61 * ϑ 35 * ϑ 16 * ϑ 14) ^ 2 +
        2 * (ϑ 54 * ϑ 40 * ϑ 27 * ϑ 5) * (ϑ 61 * ϑ 35 * ϑ 16 * ϑ 14) := by
  linear_combination
    (ϑ 49 * ϑ 47 * ϑ 28 * ϑ 2 + ϑ 54 * ϑ 40 * ϑ 27 * ϑ 5 + ϑ 61 * ϑ 35 * ϑ 16 * ϑ 14) * h.2.1

/-- Squared octic identity from the third Riemann quartic relation isolating the `(2, 2)` term. -/
theorem RiemannQuarticThetaRel.sq_two_two (h : RiemannQuarticThetaRel ϑ) :
    (ϑ 61 * ϑ 42 * ϑ 16 * ϑ 7) ^ 2 =
      (ϑ 54 * ϑ 33 * ϑ 27 * ϑ 12) ^ 2 + (ϑ 56 * ϑ 47 * ϑ 21 * ϑ 2) ^ 2 -
        2 * (ϑ 54 * ϑ 33 * ϑ 27 * ϑ 12) * (ϑ 56 * ϑ 47 * ϑ 21 * ϑ 2) := by
  linear_combination
    -(ϑ 54 * ϑ 33 * ϑ 27 * ϑ 12 - ϑ 56 * ϑ 47 * ϑ 21 * ϑ 2 - ϑ 61 * ϑ 42 * ϑ 16 * ϑ 7) * h.2.2

/-- Squared octic identity from the third Riemann quartic relation isolating the `(2, 1)` term. -/
theorem RiemannQuarticThetaRel.sq_two_one (h : RiemannQuarticThetaRel ϑ) :
    (ϑ 56 * ϑ 47 * ϑ 21 * ϑ 2) ^ 2 =
      (ϑ 54 * ϑ 33 * ϑ 27 * ϑ 12) ^ 2 + (ϑ 61 * ϑ 42 * ϑ 16 * ϑ 7) ^ 2 +
        2 * (ϑ 54 * ϑ 33 * ϑ 27 * ϑ 12) * (ϑ 61 * ϑ 42 * ϑ 16 * ϑ 7) := by
  linear_combination
    -(ϑ 54 * ϑ 33 * ϑ 27 * ϑ 12 + ϑ 56 * ϑ 47 * ϑ 21 * ϑ 2 + ϑ 61 * ϑ 42 * ϑ 16 * ϑ 7) * h.2.2

end OcticIdentities

section PairProductsAndSignRecovery

variable {K : Type*} [Field K]

private lemma normalizedThetaSq_quad (ϑ : Fin 64 → K) (a b c d : Fin 64) :
    normalizedThetaSq ϑ a * normalizedThetaSq ϑ b *
      normalizedThetaSq ϑ c * normalizedThetaSq ϑ d =
      (ϑ a * ϑ b * ϑ c * ϑ d) ^ 2 / (ϑ 0) ^ 8 := by
  simp only [normalizedThetaSq_apply]
  ring

/-- Normalized-theta-square formula for `2 * α_{0,0} * α_{0,1}` under `RiemannQuarticThetaRel`
with nonzero denominator guards. -/
theorem two_mul_weberBitangentMatrix_zero_zero_mul_zero_one {ϑ : Fin 64 → K}
    (hrel : RiemannQuarticThetaRel ϑ) (h0 : ϑ 0 ≠ 0) (h33 : ϑ 33 ≠ 0) (h40 : ϑ 40 ≠ 0)
    (h49 : ϑ 49 ≠ 0) (h56 : ϑ 56 ≠ 0) :
    2 * weberBitangentMatrix ϑ 0 0 * weberBitangentMatrix ϑ 0 1 =
      (normalizedThetaSq ϑ 5 * normalizedThetaSq ϑ 12 *
          normalizedThetaSq ϑ 33 * normalizedThetaSq ϑ 40 +
        normalizedThetaSq ϑ 21 * normalizedThetaSq ϑ 28 *
          normalizedThetaSq ϑ 49 * normalizedThetaSq ϑ 56 -
        normalizedThetaSq ϑ 42 * normalizedThetaSq ϑ 35 *
          normalizedThetaSq ϑ 14 * normalizedThetaSq ϑ 7) /
        (normalizedThetaSq ϑ 33 * normalizedThetaSq ϑ 40 *
          normalizedThetaSq ϑ 49 * normalizedThetaSq ϑ 56) := by
  have hsq := hrel.sq_zero_two
  simp only [weberBitangentMatrix_zero_zero, weberBitangentMatrix_zero_one, normalizedThetaSq_quad]
  field_simp
  linear_combination hsq

/-- Normalized-theta-square formula for `2 * α_{0,0} * α_{0,2}` under `RiemannQuarticThetaRel`
with nonzero denominator guards. -/
theorem two_mul_weberBitangentMatrix_zero_zero_mul_zero_two {ϑ : Fin 64 → K}
    (hrel : RiemannQuarticThetaRel ϑ) (h0 : ϑ 0 ≠ 0) (h33 : ϑ 33 ≠ 0) (h40 : ϑ 40 ≠ 0)
    (h35 : ϑ 35 ≠ 0) (h42 : ϑ 42 ≠ 0) :
    2 * weberBitangentMatrix ϑ 0 0 * weberBitangentMatrix ϑ 0 2 =
      (normalizedThetaSq ϑ 5 * normalizedThetaSq ϑ 12 *
          normalizedThetaSq ϑ 33 * normalizedThetaSq ϑ 40 +
        normalizedThetaSq ϑ 42 * normalizedThetaSq ϑ 35 *
          normalizedThetaSq ϑ 14 * normalizedThetaSq ϑ 7 -
        normalizedThetaSq ϑ 21 * normalizedThetaSq ϑ 28 *
          normalizedThetaSq ϑ 49 * normalizedThetaSq ϑ 56) /
        (normalizedThetaSq ϑ 33 * normalizedThetaSq ϑ 40 *
          normalizedThetaSq ϑ 35 * normalizedThetaSq ϑ 42) := by
  have hsq := hrel.sq_zero_one
  simp only [weberBitangentMatrix_zero_zero, weberBitangentMatrix_zero_two, normalizedThetaSq_quad]
  field_simp
  linear_combination hsq

/-- Normalized-theta-square formula for `2 * α_{1,0} * α_{1,1}` under `RiemannQuarticThetaRel`
with nonzero denominator guards. -/
theorem two_mul_weberBitangentMatrix_one_zero_mul_one_one {ϑ : Fin 64 → K}
    (hrel : RiemannQuarticThetaRel ϑ) (h0 : ϑ 0 ≠ 0) (h40 : ϑ 40 ≠ 0) (h54 : ϑ 54 ≠ 0)
    (h47 : ϑ 47 ≠ 0) (h49 : ϑ 49 ≠ 0) :
    2 * weberBitangentMatrix ϑ 1 0 * weberBitangentMatrix ϑ 1 1 =
      (normalizedThetaSq ϑ 54 * normalizedThetaSq ϑ 40 *
          normalizedThetaSq ϑ 27 * normalizedThetaSq ϑ 5 +
        normalizedThetaSq ϑ 49 * normalizedThetaSq ϑ 47 *
          normalizedThetaSq ϑ 28 * normalizedThetaSq ϑ 2 -
        normalizedThetaSq ϑ 61 * normalizedThetaSq ϑ 35 *
          normalizedThetaSq ϑ 16 * normalizedThetaSq ϑ 14) /
        (normalizedThetaSq ϑ 40 * normalizedThetaSq ϑ 54 *
          normalizedThetaSq ϑ 47 * normalizedThetaSq ϑ 49) := by
  have hsq := hrel.sq_one_two
  simp only [weberBitangentMatrix_one_zero, weberBitangentMatrix_one_one, normalizedThetaSq_quad]
  field_simp
  linear_combination hsq

/-- Normalized-theta-square formula for `2 * α_{1,0} * α_{1,2}` under `RiemannQuarticThetaRel`
with nonzero denominator guards. -/
theorem two_mul_weberBitangentMatrix_one_zero_mul_one_two {ϑ : Fin 64 → K}
    (hrel : RiemannQuarticThetaRel ϑ) (h0 : ϑ 0 ≠ 0) (h40 : ϑ 40 ≠ 0) (h54 : ϑ 54 ≠ 0)
    (h35 : ϑ 35 ≠ 0) (h61 : ϑ 61 ≠ 0) :
    2 * weberBitangentMatrix ϑ 1 0 * weberBitangentMatrix ϑ 1 2 =
      (normalizedThetaSq ϑ 49 * normalizedThetaSq ϑ 47 *
          normalizedThetaSq ϑ 28 * normalizedThetaSq ϑ 2 -
        normalizedThetaSq ϑ 54 * normalizedThetaSq ϑ 40 *
          normalizedThetaSq ϑ 27 * normalizedThetaSq ϑ 5 -
        normalizedThetaSq ϑ 61 * normalizedThetaSq ϑ 35 *
          normalizedThetaSq ϑ 16 * normalizedThetaSq ϑ 14) /
        (normalizedThetaSq ϑ 40 * normalizedThetaSq ϑ 54 *
          normalizedThetaSq ϑ 35 * normalizedThetaSq ϑ 61) := by
  have hsq := hrel.sq_one_one
  simp only [weberBitangentMatrix_one_zero, weberBitangentMatrix_one_two, normalizedThetaSq_quad]
  field_simp
  linear_combination -hsq

/-- Normalized-theta-square formula for `2 * α_{2,0} * α_{2,1}` under `RiemannQuarticThetaRel`
with nonzero denominator guards. -/
theorem two_mul_weberBitangentMatrix_two_zero_mul_two_one {ϑ : Fin 64 → K}
    (hrel : RiemannQuarticThetaRel ϑ) (h0 : ϑ 0 ≠ 0) (h33 : ϑ 33 ≠ 0) (h54 : ϑ 54 ≠ 0)
    (h47 : ϑ 47 ≠ 0) (h56 : ϑ 56 ≠ 0) :
    2 * weberBitangentMatrix ϑ 2 0 * weberBitangentMatrix ϑ 2 1 =
      (normalizedThetaSq ϑ 61 * normalizedThetaSq ϑ 42 *
          normalizedThetaSq ϑ 16 * normalizedThetaSq ϑ 7 -
        normalizedThetaSq ϑ 54 * normalizedThetaSq ϑ 33 *
          normalizedThetaSq ϑ 27 * normalizedThetaSq ϑ 12 -
        normalizedThetaSq ϑ 56 * normalizedThetaSq ϑ 47 *
          normalizedThetaSq ϑ 21 * normalizedThetaSq ϑ 2) /
        (normalizedThetaSq ϑ 33 * normalizedThetaSq ϑ 54 *
          normalizedThetaSq ϑ 47 * normalizedThetaSq ϑ 56) := by
  have hsq := hrel.sq_two_two
  simp only [weberBitangentMatrix_two_zero, weberBitangentMatrix_two_one, normalizedThetaSq_quad]
  field_simp
  linear_combination -hsq

/-- Normalized-theta-square formula for `2 * α_{2,0} * α_{2,2}` under `RiemannQuarticThetaRel`
with nonzero denominator guards. -/
theorem two_mul_weberBitangentMatrix_two_zero_mul_two_two {ϑ : Fin 64 → K}
    (hrel : RiemannQuarticThetaRel ϑ) (h0 : ϑ 0 ≠ 0) (h33 : ϑ 33 ≠ 0) (h54 : ϑ 54 ≠ 0)
    (h42 : ϑ 42 ≠ 0) (h61 : ϑ 61 ≠ 0) :
    2 * weberBitangentMatrix ϑ 2 0 * weberBitangentMatrix ϑ 2 2 =
      (normalizedThetaSq ϑ 54 * normalizedThetaSq ϑ 33 *
          normalizedThetaSq ϑ 27 * normalizedThetaSq ϑ 12 +
        normalizedThetaSq ϑ 61 * normalizedThetaSq ϑ 42 *
          normalizedThetaSq ϑ 16 * normalizedThetaSq ϑ 7 -
        normalizedThetaSq ϑ 56 * normalizedThetaSq ϑ 47 *
          normalizedThetaSq ϑ 21 * normalizedThetaSq ϑ 2) /
        (normalizedThetaSq ϑ 33 * normalizedThetaSq ϑ 54 *
          normalizedThetaSq ϑ 42 * normalizedThetaSq ϑ 61) := by
  have hsq := hrel.sq_two_one
  simp only [weberBitangentMatrix_two_zero, weberBitangentMatrix_two_two, normalizedThetaSq_quad]
  field_simp
  linear_combination hsq

/-- Sign-choice recovery identity: for any sign `ε` with `ε ^ 2 = 1` and nonzero leading entry
`α_{i,0} ≠ 0`, dividing `α_{i,0} * α_{i,j}` by `ε * α_{i,0}` recovers `ε * α_{i,j}`. -/
theorem div_eps_mul_weberBitangentMatrix (ϑ : Fin 64 → K) (i j : Fin 3) {ε : K}
    (hε : ε ^ 2 = 1) (hα : weberBitangentMatrix ϑ i 0 ≠ 0) :
    weberBitangentMatrix ϑ i 0 * weberBitangentMatrix ϑ i j / (ε * weberBitangentMatrix ϑ i 0) =
      ε * weberBitangentMatrix ϑ i j := by
  have hε0 : ε ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hε
    exact zero_ne_one hε
  field_simp
  linear_combination -weberBitangentMatrix ϑ i j * hε

/-- Scaling a row of `weberBitangentMatrix ϑ` by any nonzero scalar `ε` (in particular `ε ∈ {±1}`)
preserves the vanishing locus of the corresponding bitangent linear form. -/
theorem weberBitangentLine_smul_iff (ϑ : Fin 64 → K) (i : Fin 3) {ε : K} (hε : ε ≠ 0)
    (x y z : K) :
    (ε * weberBitangentMatrix ϑ i 0) * x + (ε * weberBitangentMatrix ϑ i 1) * y +
        (ε * weberBitangentMatrix ϑ i 2) * z = 0 ↔
      weberBitangentMatrix ϑ i 0 * x + weberBitangentMatrix ϑ i 1 * y +
        weberBitangentMatrix ϑ i 2 * z = 0 := by
  have hfac :
      (ε * weberBitangentMatrix ϑ i 0) * x + (ε * weberBitangentMatrix ϑ i 1) * y +
          (ε * weberBitangentMatrix ϑ i 2) * z =
        ε * (weberBitangentMatrix ϑ i 0 * x + weberBitangentMatrix ϑ i 1 * y +
          weberBitangentMatrix ϑ i 2 * z) := by
    ring
  rw [hfac, mul_eq_zero]
  exact or_iff_right hε

end PairProductsAndSignRecovery

end RiemannQuarticThetaRel

/-! ### Riemann's Linear System and Plane Quartic Reconstruction -/

section RiemannLinearSystem

variable {K : Type*} [Field K]

/-- Predicate asserting that `u : Fin 3 → K` solves Riemann's first linear system
`∑ i, (α i j)⁻¹ * u i = -1` for every column `j : Fin 3`. -/
def IsRiemannUVector (α : Matrix (Fin 3) (Fin 3) K) (u : Fin 3 → K) : Prop :=
  ∀ j : Fin 3, ∑ i : Fin 3, (α i j)⁻¹ * u i = -1

/-- Unfolding identity for `IsRiemannUVector`. -/
theorem isRiemannUVector_def (α : Matrix (Fin 3) (Fin 3) K) (u : Fin 3 → K) :
    IsRiemannUVector α u = (∀ j : Fin 3, ∑ i : Fin 3, (α i j)⁻¹ * u i = -1) := (rfl)

@[simp, grind =]
lemma isRiemannUVector_iff (α : Matrix (Fin 3) (Fin 3) K) (u : Fin 3 → K) :
    IsRiemannUVector α u ↔ ∀ j : Fin 3, ∑ i : Fin 3, (α i j)⁻¹ * u i = -1 := Iff.rfl

/-- Predicate asserting that `k : Fin 3 → K` solves Riemann's second linear system
`∑ i, (u i * α i j) * k i = -1` for every column `j : Fin 3`. -/
def IsRiemannKVector (α : Matrix (Fin 3) (Fin 3) K) (u k : Fin 3 → K) : Prop :=
  ∀ j : Fin 3, ∑ i : Fin 3, (u i * α i j) * k i = -1

/-- Unfolding identity for `IsRiemannKVector`. -/
theorem isRiemannKVector_def (α : Matrix (Fin 3) (Fin 3) K) (u k : Fin 3 → K) :
    IsRiemannKVector α u k = (∀ j : Fin 3, ∑ i : Fin 3, (u i * α i j) * k i = -1) := (rfl)

@[simp, grind =]
lemma isRiemannKVector_iff (α : Matrix (Fin 3) (Fin 3) K) (u k : Fin 3 → K) :
    IsRiemannKVector α u k ↔ ∀ j : Fin 3, ∑ i : Fin 3, (u i * α i j) * k i = -1 := Iff.rfl

/-- Predicate asserting that `ξ : Fin 3 → K` satisfies the three reciprocal-row equations of
Riemann's linear system at `(x, y, z)`. -/
def SatisfiesRiemannXiRows (α : Matrix (Fin 3) (Fin 3) K) (k : Fin 3 → K) (x y z : K)
    (ξ : Fin 3 → K) : Prop :=
  ∀ i : Fin 3, ∑ j : Fin 3, (α i j)⁻¹ * ξ j = -(k i * (α i 0 * x + α i 1 * y + α i 2 * z))

/-- Unfolding identity for `SatisfiesRiemannXiRows`. -/
theorem satisfiesRiemannXiRows_def (α : Matrix (Fin 3) (Fin 3) K) (k : Fin 3 → K) (x y z : K)
    (ξ : Fin 3 → K) :
    SatisfiesRiemannXiRows α k x y z ξ =
      (∀ i : Fin 3, ∑ j : Fin 3, (α i j)⁻¹ * ξ j =
        -(k i * (α i 0 * x + α i 1 * y + α i 2 * z))) := (rfl)

@[simp, grind =]
lemma satisfiesRiemannXiRows_iff (α : Matrix (Fin 3) (Fin 3) K) (k : Fin 3 → K) (x y z : K)
    (ξ : Fin 3 → K) :
    SatisfiesRiemannXiRows α k x y z ξ ↔
      ∀ i : Fin 3, ∑ j : Fin 3, (α i j)⁻¹ * ξ j =
        -(k i * (α i 0 * x + α i 1 * y + α i 2 * z)) := Iff.rfl

/-- Predicate asserting that `ξ : Fin 3 → K` satisfies the full overdetermined $4 \times 3$
Riemann linear system at `(x, y, z)`: `ξ 0 + ξ 1 + ξ 2 = -(x + y + z)` together with
`SatisfiesRiemannXiRows α k x y z ξ`. -/
def SatisfiesRiemannSystem (α : Matrix (Fin 3) (Fin 3) K) (k : Fin 3 → K) (x y z : K)
    (ξ : Fin 3 → K) : Prop :=
  ξ 0 + ξ 1 + ξ 2 = -(x + y + z) ∧ SatisfiesRiemannXiRows α k x y z ξ

/-- Unfolding identity for `SatisfiesRiemannSystem`. -/
theorem satisfiesRiemannSystem_def (α : Matrix (Fin 3) (Fin 3) K) (k : Fin 3 → K) (x y z : K)
    (ξ : Fin 3 → K) :
    SatisfiesRiemannSystem α k x y z ξ =
      (ξ 0 + ξ 1 + ξ 2 = -(x + y + z) ∧ SatisfiesRiemannXiRows α k x y z ξ) := (rfl)

@[simp, grind =]
lemma satisfiesRiemannSystem_iff (α : Matrix (Fin 3) (Fin 3) K) (k : Fin 3 → K) (x y z : K)
    (ξ : Fin 3 → K) :
    SatisfiesRiemannSystem α k x y z ξ ↔
      ξ 0 + ξ 1 + ξ 2 = -(x + y + z) ∧ SatisfiesRiemannXiRows α k x y z ξ := Iff.rfl

/-- Consistency of Riemann's overdetermined $4 \times 3$ system: whenever `u` and `k` satisfy
`IsRiemannUVector α u` and `IsRiemannKVector α u k`, the three reciprocal-row equations
automatically imply the first row `ξ 0 + ξ 1 + ξ 2 = -(x + y + z)`. -/
theorem sum_xi_eq_neg_add_of_satisfiesRiemannXiRows {α : Matrix (Fin 3) (Fin 3) K}
    {u k : Fin 3 → K} {x y z : K} {ξ : Fin 3 → K}
    (hu : IsRiemannUVector α u) (hk : IsRiemannKVector α u k)
    (hξ : SatisfiesRiemannXiRows α k x y z ξ) :
    ξ 0 + ξ 1 + ξ 2 = -(x + y + z) := by
  have hu0 := hu 0; have hu1 := hu 1; have hu2 := hu 2
  have hk0 := hk 0; have hk1 := hk 1; have hk2 := hk 2
  have hξ0 := hξ 0; have hξ1 := hξ 1; have hξ2 := hξ 2
  simp only [Fin.sum_univ_three] at hu0 hu1 hu2 hk0 hk1 hk2 hξ0 hξ1 hξ2
  linear_combination
    ξ 0 * hu0 + ξ 1 * hu1 + ξ 2 * hu2 + x * hk0 + y * hk1 + z * hk2 -
      u 0 * hξ0 - u 1 * hξ1 - u 2 * hξ2

/-- Equivalence between the full $4 \times 3$ Riemann system and its three reciprocal rows whenever
`u` and `k` satisfy `IsRiemannUVector α u` and `IsRiemannKVector α u k`. -/
theorem satisfiesRiemannSystem_iff_rows {α : Matrix (Fin 3) (Fin 3) K} {u k : Fin 3 → K}
    {x y z : K} {ξ : Fin 3 → K}
    (hu : IsRiemannUVector α u) (hk : IsRiemannKVector α u k) :
    SatisfiesRiemannSystem α k x y z ξ ↔ SatisfiesRiemannXiRows α k x y z ξ :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨sum_xi_eq_neg_add_of_satisfiesRiemannXiRows hu hk h, h⟩⟩

end RiemannLinearSystem

/-! ### Riemann's Quartic Polynomial and Bitangency Along the Seven Aronhold Lines -/

section RiemannQuarticPoly

/-- Riemann's plane quartic polynomial `(x * ξ₀ + y * ξ₁ - z * ξ₂) ^ 2 - 4 * x * y * ξ₀ * ξ₁`
over any commutative ring $R$. -/
def riemannQuarticPoly {R : Type*} [CommRing R] (x y z ξ₀ ξ₁ ξ₂ : R) : R :=
  (x * ξ₀ + y * ξ₁ - z * ξ₂) ^ 2 - 4 * x * y * ξ₀ * ξ₁

/-- Unfolding identity for `riemannQuarticPoly`. -/
theorem riemannQuarticPoly_def {R : Type*} [CommRing R] (x y z ξ₀ ξ₁ ξ₂ : R) :
    riemannQuarticPoly x y z ξ₀ ξ₁ ξ₂ =
      (x * ξ₀ + y * ξ₁ - z * ξ₂) ^ 2 - 4 * x * y * ξ₀ * ξ₁ := (rfl)

@[simp, grind =]
lemma riemannQuarticPoly_apply {R : Type*} [CommRing R] (x y z ξ₀ ξ₁ ξ₂ : R) :
    riemannQuarticPoly x y z ξ₀ ξ₁ ξ₂ =
      (x * ξ₀ + y * ξ₁ - z * ξ₂) ^ 2 - 4 * x * y * ξ₀ * ξ₁ := (rfl)

section CommRingIdentities

variable {R : Type*} [CommRing R]

/-- Expanded symmetric form of `riemannQuarticPoly`. -/
theorem riemannQuarticPoly_eq_expanded (x y z ξ₀ ξ₁ ξ₂ : R) :
    riemannQuarticPoly x y z ξ₀ ξ₁ ξ₂ =
      (x * ξ₀) ^ 2 + (y * ξ₁) ^ 2 + (z * ξ₂) ^ 2 -
        2 * x * y * ξ₀ * ξ₁ - 2 * x * z * ξ₀ * ξ₂ - 2 * y * z * ξ₁ * ξ₂ := by
  simp only [riemannQuarticPoly_apply]
  ring

/-- Second symmetric form of `riemannQuarticPoly`, isolating `4 * x * z * ξ₀ * ξ₂`. -/
theorem riemannQuarticPoly_eq_sub_four_xz (x y z ξ₀ ξ₁ ξ₂ : R) :
    riemannQuarticPoly x y z ξ₀ ξ₁ ξ₂ =
      (x * ξ₀ - y * ξ₁ + z * ξ₂) ^ 2 - 4 * x * z * ξ₀ * ξ₂ := by
  simp only [riemannQuarticPoly_apply]
  ring

/-- Third symmetric form of `riemannQuarticPoly`, isolating `4 * y * z * ξ₁ * ξ₂`. -/
theorem riemannQuarticPoly_eq_sub_four_yz (x y z ξ₀ ξ₁ ξ₂ : R) :
    riemannQuarticPoly x y z ξ₀ ξ₁ ξ₂ =
      (-x * ξ₀ + y * ξ₁ + z * ξ₂) ^ 2 - 4 * y * z * ξ₁ * ξ₂ := by
  simp only [riemannQuarticPoly_apply]
  ring

/-- Degree-$4$ homogeneity of `riemannQuarticPoly` when `(x, y, z)` and `(ξ₀, ξ₁, ξ₂)` scale
linearly by `lam`. -/
theorem riemannQuarticPoly_smul (lam x y z ξ₀ ξ₁ ξ₂ : R) :
    riemannQuarticPoly (lam * x) (lam * y) (lam * z) (lam * ξ₀) (lam * ξ₁) (lam * ξ₂) =
      lam ^ 4 * riemannQuarticPoly x y z ξ₀ ξ₁ ξ₂ := by
  simp only [riemannQuarticPoly_apply]
  ring

/-- Bitangency along the first Aronhold line `x = 0`: `riemannQuarticPoly` restricts to the
explicit square `(y * ξ₁ - z * ξ₂) ^ 2`. -/
theorem riemannQuarticPoly_bitangent_x (y z ξ₀ ξ₁ ξ₂ : R) :
    riemannQuarticPoly 0 y z ξ₀ ξ₁ ξ₂ = (y * ξ₁ - z * ξ₂) ^ 2 := by
  simp only [riemannQuarticPoly_apply]
  ring

/-- Bitangency along the second Aronhold line `y = 0`: `riemannQuarticPoly` restricts to the
explicit square `(x * ξ₀ - z * ξ₂) ^ 2`. -/
theorem riemannQuarticPoly_bitangent_y (x z ξ₀ ξ₁ ξ₂ : R) :
    riemannQuarticPoly x 0 z ξ₀ ξ₁ ξ₂ = (x * ξ₀ - z * ξ₂) ^ 2 := by
  simp only [riemannQuarticPoly_apply]
  ring

/-- Bitangency along the third Aronhold line `z = 0`: `riemannQuarticPoly` restricts to the
explicit square `(x * ξ₀ - y * ξ₁) ^ 2`. -/
theorem riemannQuarticPoly_bitangent_z (x y ξ₀ ξ₁ ξ₂ : R) :
    riemannQuarticPoly x y 0 ξ₀ ξ₁ ξ₂ = (x * ξ₀ - y * ξ₁) ^ 2 := by
  simp only [riemannQuarticPoly_apply]
  ring

/-- Bitangency along the fourth Aronhold line `x + y + z = 0` when
`ξ₀ + ξ₁ + ξ₂ = -(x + y + z)`: `riemannQuarticPoly` restricts to the explicit square
`(x * ξ₁ - y * ξ₀) ^ 2`. -/
theorem riemannQuarticPoly_bitangent_sum {x y z ξ₀ ξ₁ ξ₂ : R}
    (hxyz : x + y + z = 0) (hξ : ξ₀ + ξ₁ + ξ₂ = -(x + y + z)) :
    riemannQuarticPoly x y z ξ₀ ξ₁ ξ₂ = (x * ξ₁ - y * ξ₀) ^ 2 := by
  have hz : z = -(x + y) := by linear_combination hxyz
  have hξ2 : ξ₂ = -(ξ₀ + ξ₁) := by linear_combination hξ - hxyz
  simp only [riemannQuarticPoly_apply, hz, hξ2]
  ring

end CommRingIdentities

/-- Bitangency along each of the three Weber–Aronhold lines `α i 0 * x + α i 1 * y + α i 2 * z = 0`
(`i : Fin 3`): over a field `K` with `α i 0 ≠ 0`, `α i 1 ≠ 0`, `α i 2 ≠ 0` and
`SatisfiesRiemannXiRows α k x y z ξ`, `riemannQuarticPoly` restricts to the explicit square
`((α i 0 / α i 1) * x * ξ 1 - (α i 1 / α i 0) * y * ξ 0) ^ 2`. -/
theorem riemannQuarticPoly_bitangent_row {K : Type*} [Field K]
    {α : Matrix (Fin 3) (Fin 3) K} {k : Fin 3 → K} {x y z : K} {ξ : Fin 3 → K}
    (i : Fin 3) (h0 : α i 0 ≠ 0) (h1 : α i 1 ≠ 0) (h2 : α i 2 ≠ 0)
    (hξ : SatisfiesRiemannXiRows α k x y z ξ)
    (hline : α i 0 * x + α i 1 * y + α i 2 * z = 0) :
    riemannQuarticPoly x y z (ξ 0) (ξ 1) (ξ 2) =
      ((α i 0 / α i 1) * x * ξ 1 - (α i 1 / α i 0) * y * ξ 0) ^ 2 := by
  have hrow := hξ i
  rw [hline, mul_zero, neg_zero, Fin.sum_univ_three] at hrow
  have hz : z = -(α i 0 * x + α i 1 * y) / α i 2 := by
    field_simp
    linear_combination hline
  have hξ2 : ξ 2 = -(α i 2 * ((α i 0)⁻¹ * ξ 0 + (α i 1)⁻¹ * ξ 1)) := by
    have hmul := congrArg (α i 2 * ·) hrow
    simp only [mul_add, mul_zero] at hmul
    have hcancel : α i 2 * ((α i 2)⁻¹ * ξ 2) = ξ 2 := by
      rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul]
    rw [hcancel] at hmul
    linear_combination hmul
  simp only [riemannQuarticPoly_apply, hz, hξ2]
  field_simp
  ring

end RiemannQuarticPoly

/-! ### Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Explicit rational theta vector (`ϑ 2 = 2`, `ϑ 5 = 3`, `ϑ 28 = 2`, all other entries `1`)
witnessing `RiemannQuarticThetaRel` with all entries nonzero. -/
def exampleWeberTheta (m : Fin 64) : ℚ :=
  if m = 2 then 2 else if m = 5 then 3 else if m = 28 then 2 else 1

/-- Unfolding identity for `exampleWeberTheta`. -/
theorem exampleWeberTheta_def (m : Fin 64) :
    exampleWeberTheta m =
      if m = 2 then 2 else if m = 5 then 3 else if m = 28 then 2 else 1 := (rfl)

/-- Every entry of `exampleWeberTheta` is nonzero in `ℚ`. -/
theorem exampleWeberTheta_ne_zero (m : Fin 64) : exampleWeberTheta m ≠ 0 := by
  simp only [exampleWeberTheta_def]
  split_ifs <;> norm_num

/-- `exampleWeberTheta` satisfies all three quartic relations in `RiemannQuarticThetaRel`. -/
theorem riemannQuarticThetaRel_exampleWeberTheta :
    RiemannQuarticThetaRel exampleWeberTheta := by
  rw [riemannQuarticThetaRel_iff]
  simp only [exampleWeberTheta_def]
  norm_num

/-- Negative witness for `RiemannQuarticThetaRel`: the constant `1` vector over `ℚ` fails the
first quartic relation (`1 - 1 - 1 = -1 ≠ 0`). -/
theorem not_riemannQuarticThetaRel_const_one :
    ¬ RiemannQuarticThetaRel (fun _ ↦ (1 : ℚ)) := by
  intro h
  have h1 := h.1
  norm_num at h1

/-- Explicit rational $3 \times 3$ bitangent matrix `weberBitangentMatrix exampleWeberTheta` with
entries `[[3, 2, 1], [3, 4, 1], [-1, 2, 1]]`. -/
def exampleRiemannAlpha : Matrix (Fin 3) (Fin 3) ℚ :=
  weberBitangentMatrix exampleWeberTheta

/-- Unfolding identity for `exampleRiemannAlpha`. -/
theorem exampleRiemannAlpha_def :
    exampleRiemannAlpha = weberBitangentMatrix exampleWeberTheta := (rfl)

private lemma exampleRiemannAlpha_eq :
    exampleRiemannAlpha = Matrix.of fun i j ↦
      match i with
      | 0 => ![3, 2, 1] j
      | 1 => ![3, 4, 1] j
      | 2 => ![-1, 2, 1] j := by
  ext i j
  rw [exampleRiemannAlpha_def, weberBitangentMatrix_def]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, exampleWeberTheta_def] <;>
    norm_num

/-- Every entry of `exampleRiemannAlpha` is nonzero in `ℚ`. -/
theorem exampleRiemannAlpha_ne_zero (i j : Fin 3) : exampleRiemannAlpha i j ≠ 0 := by
  rw [exampleRiemannAlpha_eq]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Explicit all-nonzero rational solution `u = (-7/2, 2, 1/2)` to `IsRiemannUVector` for
`exampleRiemannAlpha`. -/
def exampleRiemannU : Fin 3 → ℚ := ![-7 / 2, 2, 1 / 2]

/-- Explicit all-nonzero rational solution `k = (2/7, 1/4, -1)` to `IsRiemannKVector` for
`exampleRiemannAlpha` and `exampleRiemannU`. -/
def exampleRiemannK : Fin 3 → ℚ := ![2 / 7, 1 / 4, -1]

/-- Explicit all-nonzero rational solution `ξ = (-21/2, 4, -5/2)` to `SatisfiesRiemannSystem` at
`(x, y, z) = (1, 3, 5)` for `exampleRiemannAlpha` and `exampleRiemannK`. -/
def exampleRiemannXi : Fin 3 → ℚ := ![-21 / 2, 4, -5 / 2]

/-- Every entry of `exampleRiemannU` is nonzero in `ℚ`. -/
theorem exampleRiemannU_ne_zero (i : Fin 3) : exampleRiemannU i ≠ 0 := by
  fin_cases i <;> simp only [exampleRiemannU] <;> norm_num

/-- Every entry of `exampleRiemannK` is nonzero in `ℚ`. -/
theorem exampleRiemannK_ne_zero (i : Fin 3) : exampleRiemannK i ≠ 0 := by
  fin_cases i <;> simp only [exampleRiemannK] <;> norm_num

/-- Every entry of `exampleRiemannXi` is nonzero in `ℚ`. -/
theorem exampleRiemannXi_ne_zero (i : Fin 3) : exampleRiemannXi i ≠ 0 := by
  fin_cases i <;> simp only [exampleRiemannXi] <;> norm_num

/-- Positive witness for `IsRiemannUVector` over `ℚ`. -/
theorem isRiemannUVector_exampleRiemannU :
    IsRiemannUVector exampleRiemannAlpha exampleRiemannU := by
  intro j
  rw [exampleRiemannAlpha_eq, Fin.sum_univ_three]
  fin_cases j <;> simp only [Matrix.of_apply, exampleRiemannU] <;> norm_num

/-- Positive witness for `IsRiemannKVector` over `ℚ`. -/
theorem isRiemannKVector_exampleRiemannK :
    IsRiemannKVector exampleRiemannAlpha exampleRiemannU exampleRiemannK := by
  intro j
  rw [exampleRiemannAlpha_eq, Fin.sum_univ_three]
  fin_cases j <;> simp only [Matrix.of_apply, exampleRiemannU, exampleRiemannK] <;> norm_num

/-- Positive witness for `SatisfiesRiemannXiRows` over `ℚ` at `(x, y, z) = (1, 3, 5)`. -/
theorem satisfiesRiemannXiRows_exampleRiemannXi :
    SatisfiesRiemannXiRows exampleRiemannAlpha exampleRiemannK 1 3 5 exampleRiemannXi := by
  intro i
  rw [exampleRiemannAlpha_eq, Fin.sum_univ_three]
  fin_cases i <;> simp only [Matrix.of_apply, exampleRiemannK, exampleRiemannXi] <;> norm_num

/-- Positive witness for `SatisfiesRiemannSystem` over `ℚ` at `(x, y, z) = (1, 3, 5)`. -/
theorem satisfiesRiemannSystem_exampleRiemannXi :
    SatisfiesRiemannSystem exampleRiemannAlpha exampleRiemannK 1 3 5 exampleRiemannXi :=
  (satisfiesRiemannSystem_iff_rows isRiemannUVector_exampleRiemannU
    isRiemannKVector_exampleRiemannK).mpr satisfiesRiemannXiRows_exampleRiemannXi

/-- Negative witness for `IsRiemannUVector`: the constant `1` vector fails column `2`. -/
theorem not_isRiemannUVector_const_one :
    ¬ IsRiemannUVector exampleRiemannAlpha (fun _ ↦ 1) := by
  intro h
  have h2 := h 2
  rw [exampleRiemannAlpha_eq, Fin.sum_univ_three] at h2
  simp only [Matrix.of_apply] at h2
  norm_num at h2

/-- Negative witness for `IsRiemannKVector`: the constant `1` vector fails column `0`. -/
theorem not_isRiemannKVector_const_one :
    ¬ IsRiemannKVector exampleRiemannAlpha exampleRiemannU (fun _ ↦ 1) := by
  intro h
  have h0 := h 0
  rw [exampleRiemannAlpha_eq, Fin.sum_univ_three] at h0
  simp only [Matrix.of_apply, exampleRiemannU] at h0
  norm_num at h0

/-- Negative witness for `SatisfiesRiemannXiRows`: the constant `1` vector fails row `0`. -/
theorem not_satisfiesRiemannXiRows_const_one :
    ¬ SatisfiesRiemannXiRows exampleRiemannAlpha exampleRiemannK 1 3 5 (fun _ ↦ 1) := by
  intro h
  have h0 := h 0
  rw [exampleRiemannAlpha_eq, Fin.sum_univ_three] at h0
  simp only [Matrix.of_apply, exampleRiemannK] at h0
  norm_num at h0

/-- Negative witness for `SatisfiesRiemannSystem`: the constant `1` vector fails the first row. -/
theorem not_satisfiesRiemannSystem_const_one :
    ¬ SatisfiesRiemannSystem exampleRiemannAlpha exampleRiemannK 1 3 5 (fun _ ↦ 1) := by
  intro h
  have hsum := h.1
  norm_num at hsum

/-- Combined non-vacuity and non-tautology witnesses over `ℚ` for `RiemannQuarticThetaRel`,
`IsRiemannUVector`, `IsRiemannKVector`, `SatisfiesRiemannXiRows`, and `SatisfiesRiemannSystem`. -/
theorem exists_nontrivial_riemannQuartic_witnesses :
    (∃ ϑ : Fin 64 → ℚ, RiemannQuarticThetaRel ϑ ∧ ∀ m, ϑ m ≠ 0) ∧
    (∃ ϑ : Fin 64 → ℚ, ¬ RiemannQuarticThetaRel ϑ) ∧
    (∃ u : Fin 3 → ℚ, IsRiemannUVector exampleRiemannAlpha u ∧ ∀ i, u i ≠ 0) ∧
    (∃ u : Fin 3 → ℚ, ¬ IsRiemannUVector exampleRiemannAlpha u) ∧
    (∃ k : Fin 3 → ℚ, IsRiemannKVector exampleRiemannAlpha exampleRiemannU k ∧ ∀ i, k i ≠ 0) ∧
    (∃ k : Fin 3 → ℚ, ¬ IsRiemannKVector exampleRiemannAlpha exampleRiemannU k) ∧
    (∃ ξ : Fin 3 → ℚ,
      SatisfiesRiemannXiRows exampleRiemannAlpha exampleRiemannK 1 3 5 ξ ∧ ∀ i, ξ i ≠ 0) ∧
    (∃ ξ : Fin 3 → ℚ, ¬ SatisfiesRiemannXiRows exampleRiemannAlpha exampleRiemannK 1 3 5 ξ) ∧
    (∃ ξ : Fin 3 → ℚ,
      SatisfiesRiemannSystem exampleRiemannAlpha exampleRiemannK 1 3 5 ξ ∧ ∀ i, ξ i ≠ 0) ∧
    (∃ ξ : Fin 3 → ℚ, ¬ SatisfiesRiemannSystem exampleRiemannAlpha exampleRiemannK 1 3 5 ξ) :=
  ⟨⟨exampleWeberTheta, riemannQuarticThetaRel_exampleWeberTheta, exampleWeberTheta_ne_zero⟩,
   ⟨fun _ ↦ 1, not_riemannQuarticThetaRel_const_one⟩,
   ⟨exampleRiemannU, isRiemannUVector_exampleRiemannU, exampleRiemannU_ne_zero⟩,
   ⟨fun _ ↦ 1, not_isRiemannUVector_const_one⟩,
   ⟨exampleRiemannK, isRiemannKVector_exampleRiemannK, exampleRiemannK_ne_zero⟩,
   ⟨fun _ ↦ 1, not_isRiemannKVector_const_one⟩,
   ⟨exampleRiemannXi, satisfiesRiemannXiRows_exampleRiemannXi, exampleRiemannXi_ne_zero⟩,
   ⟨fun _ ↦ 1, not_satisfiesRiemannXiRows_const_one⟩,
   ⟨exampleRiemannXi, satisfiesRiemannSystem_exampleRiemannXi, exampleRiemannXi_ne_zero⟩,
   ⟨fun _ ↦ 1, not_satisfiesRiemannSystem_const_one⟩⟩

end Witnesses

end AlgebraicGeometry
