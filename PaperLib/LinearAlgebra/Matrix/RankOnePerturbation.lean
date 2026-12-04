module

public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rank-One Perturbations of Scalar Matrices: Square Roots, Inverse Square Roots, and Inverses

Closed-form algebraic and spectral theory for symmetric rank-one perturbations
`S = r • 1 + c • Matrix.vecMulVec u u` over finite index types `n` with real entries (`ℝ`).

* **Closed-form operators**: `Matrix.rankOnePerturbSqrt`, `Matrix.rankOnePerturbInvSqrt`,
  `Matrix.shermanMorrisonInv`, together with `_def`/`_apply` API and symmetry lemmas
  (including `Matrix.isSymm_smul_one_add_vecMulVec`).
* **Multiplicative algebra**: `Matrix.vecMulVec_self_mul_vecMulVec_self`,
  `Matrix.smul_one_add_vecMulVec_mul`, `Matrix.rankOnePerturbSqrt_mul_self`, and inverse-square-root
  identities.
* **Definiteness**: sufficient conditions for `PosSemidef`/`PosDef` (all `c : ℝ` via
  Cauchy–Schwarz) and sharp `↔` characterizations when `2 ≤ Fintype.card n`.
* **Functional calculus & Sherman–Morrison**: `Matrix.cfcSqrt_smul_one_add_vecMulVec`,
  `Matrix.PosDef.invSqrt_smul_one_add_vecMulVec` (plus unit-scalar and `u ⬝ᵥ u` specializations),
  and `Matrix.isUnit_smul_one_add_vecMulVec_iff` / `Matrix.inv_smul_one_add_vecMulVec`.
* **Witnesses**: `Fin 2` witnesses (`c > 0`, `c < 0`, singular boundary) and `Fin 1` sharpness.

All results are proved from standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped MatrixOrder

namespace Matrix

/-! ### 1. Closed-Form Rank-One Operators -/

section RankOnePerturbDefs

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Closed-form symmetric square root of `r • 1 + c • Matrix.vecMulVec u u` for `0 ≤ r` and
`0 ≤ r + c * (u ⬝ᵥ u)`. -/
noncomputable def rankOnePerturbSqrt (r c : ℝ) (u : n → ℝ) : Matrix n n ℝ :=
  Real.sqrt r • 1 +
    (c / (Real.sqrt (r + c * (u ⬝ᵥ u)) + Real.sqrt r)) • Matrix.vecMulVec u u

/-- Definitional formula for `Matrix.rankOnePerturbSqrt`. -/
theorem rankOnePerturbSqrt_def (r c : ℝ) (u : n → ℝ) :
    rankOnePerturbSqrt r c u = Real.sqrt r • 1 +
      (c / (Real.sqrt (r + c * (u ⬝ᵥ u)) + Real.sqrt r)) • Matrix.vecMulVec u u := by rfl

/-- Coordinate evaluation of `Matrix.rankOnePerturbSqrt`. -/
@[simp]
theorem rankOnePerturbSqrt_apply (r c : ℝ) (u : n → ℝ) (i j : n) :
    rankOnePerturbSqrt r c u i j = Real.sqrt r * (1 : Matrix n n ℝ) i j +
      (c / (Real.sqrt (r + c * (u ⬝ᵥ u)) + Real.sqrt r)) * (u i * u j) := by rfl

/-- Symmetry of `Matrix.rankOnePerturbSqrt r c u`. -/
theorem isSymm_rankOnePerturbSqrt (r c : ℝ) (u : n → ℝ) :
    (rankOnePerturbSqrt r c u).IsSymm := by
  ext i j
  simp only [transpose_apply, rankOnePerturbSqrt_apply, Matrix.one_apply, eq_comm, mul_comm (u j)]

/-- Closed-form symmetric inverse square root of `r • 1 + c • Matrix.vecMulVec u u` for
`0 < r` and `0 < r + c * (u ⬝ᵥ u)`. -/
noncomputable def rankOnePerturbInvSqrt (r c : ℝ) (u : n → ℝ) : Matrix n n ℝ :=
  (Real.sqrt r)⁻¹ • 1 -
    (c / (Real.sqrt r * Real.sqrt (r + c * (u ⬝ᵥ u)) *
      (Real.sqrt (r + c * (u ⬝ᵥ u)) + Real.sqrt r))) • Matrix.vecMulVec u u

/-- Definitional formula for `Matrix.rankOnePerturbInvSqrt`. -/
theorem rankOnePerturbInvSqrt_def (r c : ℝ) (u : n → ℝ) :
    rankOnePerturbInvSqrt r c u = (Real.sqrt r)⁻¹ • 1 -
      (c / (Real.sqrt r * Real.sqrt (r + c * (u ⬝ᵥ u)) *
        (Real.sqrt (r + c * (u ⬝ᵥ u)) + Real.sqrt r))) • Matrix.vecMulVec u u := by rfl

/-- Coordinate evaluation of `Matrix.rankOnePerturbInvSqrt`. -/
@[simp]
theorem rankOnePerturbInvSqrt_apply (r c : ℝ) (u : n → ℝ) (i j : n) :
    rankOnePerturbInvSqrt r c u i j = (Real.sqrt r)⁻¹ * (1 : Matrix n n ℝ) i j -
      (c / (Real.sqrt r * Real.sqrt (r + c * (u ⬝ᵥ u)) *
        (Real.sqrt (r + c * (u ⬝ᵥ u)) + Real.sqrt r))) * (u i * u j) := by rfl

/-- Symmetry of `Matrix.rankOnePerturbInvSqrt r c u`. -/
theorem isSymm_rankOnePerturbInvSqrt (r c : ℝ) (u : n → ℝ) :
    (rankOnePerturbInvSqrt r c u).IsSymm := by
  ext i j
  simp only [transpose_apply, rankOnePerturbInvSqrt_apply, Matrix.one_apply, eq_comm,
    mul_comm (u j)]

/-- Closed-form Sherman–Morrison inverse of `r • 1 + c • Matrix.vecMulVec u u` when `r ≠ 0` and
`r + c * (u ⬝ᵥ u) ≠ 0`. -/
noncomputable def shermanMorrisonInv (r c : ℝ) (u : n → ℝ) : Matrix n n ℝ :=
  r⁻¹ • 1 - (c / (r * (r + c * (u ⬝ᵥ u)))) • Matrix.vecMulVec u u

/-- Definitional formula for `Matrix.shermanMorrisonInv`. -/
theorem shermanMorrisonInv_def (r c : ℝ) (u : n → ℝ) :
    shermanMorrisonInv r c u =
      r⁻¹ • 1 - (c / (r * (r + c * (u ⬝ᵥ u)))) • Matrix.vecMulVec u u := by rfl

/-- Coordinate evaluation of `Matrix.shermanMorrisonInv`. -/
@[simp]
theorem shermanMorrisonInv_apply (r c : ℝ) (u : n → ℝ) (i j : n) :
    shermanMorrisonInv r c u i j =
      r⁻¹ * (1 : Matrix n n ℝ) i j - (c / (r * (r + c * (u ⬝ᵥ u)))) * (u i * u j) := by rfl

/-- Symmetry of `Matrix.shermanMorrisonInv r c u`. -/
theorem isSymm_shermanMorrisonInv (r c : ℝ) (u : n → ℝ) :
    (shermanMorrisonInv r c u).IsSymm := by
  ext i j
  simp only [transpose_apply, shermanMorrisonInv_apply, Matrix.one_apply, eq_comm, mul_comm (u j)]

end RankOnePerturbDefs

/-- Symmetry of `r • 1 + c • Matrix.vecMulVec u u` over any commutative semiring. -/
theorem isSymm_smul_one_add_vecMulVec {n R : Type*} [DecidableEq n] [CommSemiring R]
    (r c : R) (u : n → R) :
    (r • (1 : Matrix n n R) + c • Matrix.vecMulVec u u).IsSymm := by
  rw [IsSymm, transpose_add, transpose_smul, transpose_smul, transpose_one, transpose_vecMulVec]

/-! ### 2. Multiplicative Algebra of Rank-One Perturbations -/

section RankOneAlgebra

/-- Squaring a symmetric rank-one matrix:
`vecMulVec u u * vecMulVec u u = (u ⬝ᵥ u) • vecMulVec u u`. -/
theorem vecMulVec_self_mul_vecMulVec_self {n R : Type*} [Fintype n] [CommSemiring R]
    (u : n → R) :
    Matrix.vecMulVec u u * Matrix.vecMulVec u u = (u ⬝ᵥ u) • Matrix.vecMulVec u u := by
  rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]

/-- Multiplication law for two scalar-plus-rank-one perturbations along the same vector `u`. -/
theorem smul_one_add_vecMulVec_mul {n R : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]
    (r₁ c₁ r₂ c₂ : R) (u : n → R) :
    (r₁ • (1 : Matrix n n R) + c₁ • Matrix.vecMulVec u u) *
        (r₂ • (1 : Matrix n n R) + c₂ • Matrix.vecMulVec u u) =
      (r₁ * r₂) • (1 : Matrix n n R) +
        (r₁ * c₂ + r₂ * c₁ + c₁ * c₂ * (u ⬝ᵥ u)) • Matrix.vecMulVec u u := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
    vecMulVec_self_mul_vecMulVec_self]
  simp only [smul_smul, add_assoc, ← add_smul, mul_comm c₁ r₂, mul_assoc]

private lemma smul_one_add_vecMulVec_mul_comm {n R : Type*} [Fintype n] [DecidableEq n]
    [CommSemiring R] (r₁ c₁ r₂ c₂ : R) (u : n → R) :
    (r₁ • (1 : Matrix n n R) + c₁ • Matrix.vecMulVec u u) *
        (r₂ • (1 : Matrix n n R) + c₂ • Matrix.vecMulVec u u) =
      (r₂ • (1 : Matrix n n R) + c₂ • Matrix.vecMulVec u u) *
        (r₁ • (1 : Matrix n n R) + c₁ • Matrix.vecMulVec u u) := by
  simp only [smul_one_add_vecMulVec_mul]
  congr 2
  · exact mul_comm r₁ r₂
  · ring

private lemma dotProduct_self_nonneg {n : Type*} [Fintype n] (u : n → ℝ) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)

private lemma eq_zero_of_dotProduct_self_eq_zero {n : Type*} [Fintype n] {u : n → ℝ}
    (hu : u ⬝ᵥ u = 0) : u = 0 := by
  ext i
  exact mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (u j)).mp hu i
      (Finset.mem_univ i))

private lemma dotProduct_self_pos_iff {n : Type*} [Fintype n] {u : n → ℝ} :
    0 < u ⬝ᵥ u ↔ u ≠ 0 :=
  ⟨fun hpos h0 ↦ by rw [h0, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos,
   fun hne ↦ lt_of_le_of_ne (dotProduct_self_nonneg u)
     fun h0 ↦ hne (eq_zero_of_dotProduct_self_eq_zero h0.symm)⟩

private lemma rankOne_sqrt_diff {r c s : ℝ} (hr : 0 ≤ r) (hrc : 0 ≤ r + c * s) :
    c * s = Real.sqrt (r + c * s) * Real.sqrt (r + c * s) - Real.sqrt r * Real.sqrt r := by
  rw [Real.mul_self_sqrt hrc, Real.mul_self_sqrt hr]; ring

private lemma rankOne_sqrt_coeff_sq_aux {c s α β : ℝ} (hdiff : c * s = β * β - α * α)
    (hsum : β + α ≠ 0) :
    α * (c / (β + α)) + α * (c / (β + α)) + (c / (β + α)) * (c / (β + α)) * s = c := by
  field_simp [hsum]; rw [hdiff]; ring

private lemma rankOne_sqrt_coeff_add_aux {c s α β : ℝ} (hdiff : c * s = β * β - α * α)
    (hsum : β + α ≠ 0) : α + (c / (β + α)) * s = β := by
  field_simp [hsum]; rw [hdiff]; ring

private lemma rankOne_invSqrt_coeff_add_aux {c s α β : ℝ} (hdiff : c * s = β * β - α * α)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hsum : β + α ≠ 0) :
    α⁻¹ + -(c / (α * β * (β + α))) * s = β⁻¹ := by
  field_simp [hα, hβ, hsum]; rw [hdiff]; ring

private lemma rankOne_sqrt_mul_invSqrt_coeff_aux {c s α β : ℝ}
    (hdiff : c * s = β * β - α * α) (hα : α ≠ 0) (hβ : β ≠ 0) (hsum : β + α ≠ 0) :
    α * -(c / (α * β * (β + α))) + α⁻¹ * (c / (β + α)) +
      (c / (β + α)) * -(c / (α * β * (β + α))) * s = 0 := by
  field_simp [hα, hβ, hsum]; rw [hdiff]; ring

private lemma rankOne_invSqrt_sq_coeff_aux {c s α β : ℝ} (hdiff : c * s = β * β - α * α)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hsum : β + α ≠ 0) :
    α⁻¹ * -(c / (α * β * (β + α))) + α⁻¹ * -(c / (α * β * (β + α))) +
      -(c / (α * β * (β + α))) * -(c / (α * β * (β + α))) * s = -(c / ((α * α) * (β * β))) := by
  field_simp [hα, hβ, hsum]; rw [hdiff]; ring

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Squaring `Matrix.rankOnePerturbSqrt r c u` recovers `r • 1 + c • Matrix.vecMulVec u u`
whenever `0 ≤ r` and `0 ≤ r + c * (u ⬝ᵥ u)`. -/
theorem rankOnePerturbSqrt_mul_self {r c : ℝ} {u : n → ℝ} (hr : 0 ≤ r)
    (hrc : 0 ≤ r + c * (u ⬝ᵥ u)) :
    rankOnePerturbSqrt r c u * rankOnePerturbSqrt r c u =
      r • 1 + c • Matrix.vecMulVec u u := by
  rw [rankOnePerturbSqrt_def, smul_one_add_vecMulVec_mul]
  have hαsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr
  by_cases hsum : Real.sqrt (r + c * (u ⬝ᵥ u)) + Real.sqrt r = 0
  · have hα0 : Real.sqrt r = 0 := by
      linarith [Real.sqrt_nonneg r, Real.sqrt_nonneg (r + c * (u ⬝ᵥ u))]
    have hβ0 : Real.sqrt (r + c * (u ⬝ᵥ u)) = 0 := by linarith
    have hr0 : r = 0 := by nlinarith
    have hcs0 : c * (u ⬝ᵥ u) = 0 := by nlinarith [Real.mul_self_sqrt hrc]
    rw [hαsq, hsum, hα0, hr0]
    rcases mul_eq_zero.mp hcs0 with hc0 | hs0
    · simp [hc0]
    · simp [eq_zero_of_dotProduct_self_eq_zero hs0]
  · rw [hαsq, rankOne_sqrt_coeff_sq_aux (rankOne_sqrt_diff hr hrc) hsum]

/-- `Matrix.rankOnePerturbInvSqrt` is a right inverse of `Matrix.rankOnePerturbSqrt` when
`0 < r` and `0 < r + c * (u ⬝ᵥ u)`. -/
theorem rankOnePerturbSqrt_mul_rankOnePerturbInvSqrt {r c : ℝ} {u : n → ℝ} (hr : 0 < r)
    (hrc : 0 < r + c * (u ⬝ᵥ u)) :
    rankOnePerturbSqrt r c u * rankOnePerturbInvSqrt r c u = 1 := by
  rw [rankOnePerturbSqrt_def, rankOnePerturbInvSqrt_def, sub_eq_add_neg, ← neg_smul,
    smul_one_add_vecMulVec_mul]
  have hαpos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hβpos : 0 < Real.sqrt (r + c * (u ⬝ᵥ u)) := Real.sqrt_pos.mpr hrc
  have hsum : Real.sqrt (r + c * (u ⬝ᵥ u)) + Real.sqrt r ≠ 0 := (add_pos hβpos hαpos).ne'
  rw [mul_inv_cancel₀ hαpos.ne',
    rankOne_sqrt_mul_invSqrt_coeff_aux (rankOne_sqrt_diff hr.le hrc.le) hαpos.ne' hβpos.ne' hsum,
    one_smul, zero_smul, add_zero]

/-- `Matrix.rankOnePerturbInvSqrt` is a left inverse of `Matrix.rankOnePerturbSqrt` when
`0 < r` and `0 < r + c * (u ⬝ᵥ u)`. -/
theorem rankOnePerturbInvSqrt_mul_rankOnePerturbSqrt {r c : ℝ} {u : n → ℝ} (hr : 0 < r)
    (hrc : 0 < r + c * (u ⬝ᵥ u)) :
    rankOnePerturbInvSqrt r c u * rankOnePerturbSqrt r c u = 1 := by
  rw [rankOnePerturbInvSqrt_def, rankOnePerturbSqrt_def, sub_eq_add_neg, ← neg_smul,
    smul_one_add_vecMulVec_mul_comm]
  simpa only [rankOnePerturbSqrt_def, rankOnePerturbInvSqrt_def, sub_eq_add_neg, ← neg_smul]
    using rankOnePerturbSqrt_mul_rankOnePerturbInvSqrt hr hrc

/-- Squaring `Matrix.rankOnePerturbInvSqrt r c u` yields `Matrix.shermanMorrisonInv r c u` when
`0 < r` and `0 < r + c * (u ⬝ᵥ u)`. -/
theorem rankOnePerturbInvSqrt_mul_self {r c : ℝ} {u : n → ℝ} (hr : 0 < r)
    (hrc : 0 < r + c * (u ⬝ᵥ u)) :
    rankOnePerturbInvSqrt r c u * rankOnePerturbInvSqrt r c u = shermanMorrisonInv r c u := by
  rw [rankOnePerturbInvSqrt_def, shermanMorrisonInv_def, sub_eq_add_neg, sub_eq_add_neg,
    ← neg_smul, ← neg_smul, smul_one_add_vecMulVec_mul]
  have hαpos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hβpos : 0 < Real.sqrt (r + c * (u ⬝ᵥ u)) := Real.sqrt_pos.mpr hrc
  have hsum : Real.sqrt (r + c * (u ⬝ᵥ u)) + Real.sqrt r ≠ 0 := (add_pos hβpos hαpos).ne'
  rw [← mul_inv, Real.mul_self_sqrt hr.le,
    rankOne_invSqrt_sq_coeff_aux (rankOne_sqrt_diff hr.le hrc.le) hαpos.ne' hβpos.ne' hsum,
    Real.mul_self_sqrt hr.le, Real.mul_self_sqrt hrc.le]

end RankOneAlgebra

/-! ### 3. Positive Semidefiniteness and Positive Definiteness -/

section RankOnePositivity

private lemma dotProduct_sq_le_dotProduct_mul_dotProduct {n : Type*} [Fintype n] (u x : n → ℝ) :
    (u ⬝ᵥ x) ^ 2 ≤ (u ⬝ᵥ u) * (x ⬝ᵥ x) := by
  simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u x

private lemma vecMulVec_self_mulVec_eq {n : Type*} [Fintype n] (u x : n → ℝ) :
    Matrix.vecMulVec u u *ᵥ x = (u ⬝ᵥ x) • u := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma quadForm_smul_one_add_vecMulVec {n : Type*} [Fintype n] [DecidableEq n]
    (r c : ℝ) (u x : n → ℝ) :
    star x ⬝ᵥ ((r • (1 : Matrix n n ℝ) + c • Matrix.vecMulVec u u) *ᵥ x) =
      r * (x ⬝ᵥ x) + c * (u ⬝ᵥ x) ^ 2 := by
  rw [star_trivial, add_mulVec, smul_mulVec, one_mulVec, smul_mulVec, vecMulVec_self_mulVec_eq]
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm x u]; ring

private lemma exists_ne_zero_dotProduct_eq_zero {n : Type*} [Fintype n]
    (hn : 2 ≤ Fintype.card n) (u : n → ℝ) :
    ∃ v : n → ℝ, v ≠ 0 ∧ u ⬝ᵥ v = 0 := by
  classical
  by_cases hzero : ∃ i : n, u i = 0
  · obtain ⟨i, hi⟩ := hzero
    refine ⟨Pi.single i 1, fun h ↦ ?_, ?_⟩
    · have h0 := congrFun h i
      simp only [Pi.single_eq_same, Pi.zero_apply, one_ne_zero] at h0
    · simp only [dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hi]
  · push Not at hzero
    obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (lt_of_lt_of_le (by norm_num) hn)
    refine ⟨u j • Pi.single i 1 - u i • Pi.single j 1, fun h ↦ ?_, ?_⟩
    · have hi := congrFun h i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
        Pi.single_eq_of_ne hij, mul_one, mul_zero, sub_zero, Pi.zero_apply] at hi
      exact hzero j hi
    · simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
        Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `r • 1 + c • Matrix.vecMulVec u u` is positive semidefinite whenever `0 ≤ r` and
`0 ≤ r + c * (u ⬝ᵥ u)`, for all `c : ℝ` (including negative `c`). -/
theorem posSemidef_smul_one_add_vecMulVec {r c : ℝ} {u : n → ℝ} (hr : 0 ≤ r)
    (hrc : 0 ≤ r + c * (u ⬝ᵥ u)) :
    (r • 1 + c • Matrix.vecMulVec u u).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (isSymm_smul_one_add_vecMulVec r c u)) fun x ↦ ?_
  rw [quadForm_smul_one_add_vecMulVec]
  have hxnn : 0 ≤ x ⬝ᵥ x := dotProduct_self_nonneg x
  by_cases hc : 0 ≤ c
  · exact add_nonneg (mul_nonneg hr hxnn) (mul_nonneg hc (sq_nonneg _))
  · have hmul : c * ((u ⬝ᵥ u) * (x ⬝ᵥ x)) ≤ c * (u ⬝ᵥ x) ^ 2 :=
      mul_le_mul_of_nonpos_left (dotProduct_sq_le_dotProduct_mul_dotProduct u x) (le_of_not_ge hc)
    nlinarith [mul_nonneg hrc hxnn]

/-- `r • 1 + c • Matrix.vecMulVec u u` is positive definite whenever `0 < r` and
`0 < r + c * (u ⬝ᵥ u)`, for all `c : ℝ` (including negative `c`). -/
theorem posDef_smul_one_add_vecMulVec {r c : ℝ} {u : n → ℝ} (hr : 0 < r)
    (hrc : 0 < r + c * (u ⬝ᵥ u)) :
    (r • 1 + c • Matrix.vecMulVec u u).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_smul_one_add_vecMulVec r c u)) fun x hx ↦ ?_
  rw [quadForm_smul_one_add_vecMulVec]
  have hxpos : 0 < x ⬝ᵥ x := dotProduct_self_pos_iff.mpr hx
  by_cases hc : 0 ≤ c
  · exact add_pos_of_pos_of_nonneg (mul_pos hr hxpos) (mul_nonneg hc (sq_nonneg _))
  · have hmul : c * ((u ⬝ᵥ u) * (x ⬝ᵥ x)) ≤ c * (u ⬝ᵥ x) ^ 2 :=
      mul_le_mul_of_nonpos_left (dotProduct_sq_le_dotProduct_mul_dotProduct u x) (le_of_not_ge hc)
    nlinarith [mul_pos hrc hxpos]

/-- Characterization of positive semidefiniteness for `r • 1 + c • Matrix.vecMulVec u u` when
`2 ≤ Fintype.card n`. -/
theorem posSemidef_smul_one_add_vecMulVec_iff (hn : 2 ≤ Fintype.card n) (r c : ℝ) (u : n → ℝ) :
    (r • 1 + c • Matrix.vecMulVec u u).PosSemidef ↔ 0 ≤ r ∧ 0 ≤ r + c * (u ⬝ᵥ u) := by
  refine ⟨fun hS ↦ ?_, fun ⟨hr, hrc⟩ ↦ posSemidef_smul_one_add_vecMulVec hr hrc⟩
  obtain ⟨v, hv0, huv⟩ := exists_ne_zero_dotProduct_eq_zero hn u
  have hvpos : 0 < v ⬝ᵥ v := dotProduct_self_pos_iff.mpr hv0
  have hqv := hS.dotProduct_mulVec_nonneg v
  rw [quadForm_smul_one_add_vecMulVec, huv] at hqv
  have hr_nn : 0 ≤ r := nonneg_of_mul_nonneg_left (by simpa using hqv) hvpos
  refine ⟨hr_nn, ?_⟩
  by_cases hu0 : u = 0
  · simp [hu0, hr_nn]
  · have hqu := hS.dotProduct_mulVec_nonneg u
    rw [quadForm_smul_one_add_vecMulVec] at hqu
    exact nonneg_of_mul_nonneg_right (by nlinarith : 0 ≤ (u ⬝ᵥ u) * (r + c * (u ⬝ᵥ u)))
      (dotProduct_self_pos_iff.mpr hu0)

/-- Characterization of positive definiteness for `r • 1 + c • Matrix.vecMulVec u u` when
`2 ≤ Fintype.card n`. -/
theorem posDef_smul_one_add_vecMulVec_iff (hn : 2 ≤ Fintype.card n) (r c : ℝ) (u : n → ℝ) :
    (r • 1 + c • Matrix.vecMulVec u u).PosDef ↔ 0 < r ∧ 0 < r + c * (u ⬝ᵥ u) := by
  refine ⟨fun hS ↦ ?_, fun ⟨hr, hrc⟩ ↦ posDef_smul_one_add_vecMulVec hr hrc⟩
  obtain ⟨v, hv0, huv⟩ := exists_ne_zero_dotProduct_eq_zero hn u
  have hvpos : 0 < v ⬝ᵥ v := dotProduct_self_pos_iff.mpr hv0
  have hqv := hS.dotProduct_mulVec_pos hv0
  rw [quadForm_smul_one_add_vecMulVec, huv] at hqv
  have hr_pos : 0 < r := pos_of_mul_pos_left (by simpa using hqv) hvpos.le
  refine ⟨hr_pos, ?_⟩
  by_cases hu0 : u = 0
  · simp [hu0, hr_pos]
  · have hqu := hS.dotProduct_mulVec_pos hu0
    rw [quadForm_smul_one_add_vecMulVec] at hqu
    exact pos_of_mul_pos_right (by nlinarith : 0 < (u ⬝ᵥ u) * (r + c * (u ⬝ᵥ u)))
      (dotProduct_self_pos_iff.mpr hu0).le

/-- `Matrix.rankOnePerturbSqrt r c u` is positive semidefinite when `0 ≤ r` and
`0 ≤ r + c * (u ⬝ᵥ u)`. -/
theorem posSemidef_rankOnePerturbSqrt {r c : ℝ} {u : n → ℝ} (hr : 0 ≤ r)
    (hrc : 0 ≤ r + c * (u ⬝ᵥ u)) :
    (rankOnePerturbSqrt r c u).PosSemidef := by
  rw [rankOnePerturbSqrt_def]
  have hαnn : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
  have hβnn : 0 ≤ Real.sqrt (r + c * (u ⬝ᵥ u)) := Real.sqrt_nonneg (r + c * (u ⬝ᵥ u))
  by_cases hsum : Real.sqrt (r + c * (u ⬝ᵥ u)) + Real.sqrt r = 0
  · have hα0 : Real.sqrt r = 0 := by linarith
    have hβ0 : Real.sqrt (r + c * (u ⬝ᵥ u)) = 0 := by linarith
    simpa [hα0, hβ0] using (PosSemidef.zero : (0 : Matrix n n ℝ).PosSemidef)
  · refine posSemidef_smul_one_add_vecMulVec hαnn ?_
    rwa [rankOne_sqrt_coeff_add_aux (rankOne_sqrt_diff hr hrc) hsum]

/-- `Matrix.rankOnePerturbSqrt r c u` is positive definite when `0 < r` and
`0 < r + c * (u ⬝ᵥ u)`. -/
theorem posDef_rankOnePerturbSqrt {r c : ℝ} {u : n → ℝ} (hr : 0 < r)
    (hrc : 0 < r + c * (u ⬝ᵥ u)) :
    (rankOnePerturbSqrt r c u).PosDef := by
  rw [rankOnePerturbSqrt_def]
  have hαpos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hβpos : 0 < Real.sqrt (r + c * (u ⬝ᵥ u)) := Real.sqrt_pos.mpr hrc
  refine posDef_smul_one_add_vecMulVec hαpos ?_
  rwa [rankOne_sqrt_coeff_add_aux (rankOne_sqrt_diff hr.le hrc.le) (add_pos hβpos hαpos).ne']

/-- `Matrix.rankOnePerturbInvSqrt r c u` is positive definite when `0 < r` and
`0 < r + c * (u ⬝ᵥ u)`. -/
theorem posDef_rankOnePerturbInvSqrt {r c : ℝ} {u : n → ℝ} (hr : 0 < r)
    (hrc : 0 < r + c * (u ⬝ᵥ u)) :
    (rankOnePerturbInvSqrt r c u).PosDef := by
  rw [rankOnePerturbInvSqrt_def, sub_eq_add_neg, ← neg_smul]
  have hαpos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hβpos : 0 < Real.sqrt (r + c * (u ⬝ᵥ u)) := Real.sqrt_pos.mpr hrc
  have hsum : Real.sqrt (r + c * (u ⬝ᵥ u)) + Real.sqrt r ≠ 0 := (add_pos hβpos hαpos).ne'
  refine posDef_smul_one_add_vecMulVec (inv_pos.mpr hαpos) ?_
  rw [rankOne_invSqrt_coeff_add_aux (rankOne_sqrt_diff hr.le hrc.le) hαpos.ne' hβpos.ne' hsum]
  exact inv_pos.mpr hβpos

/-- Positive definiteness of `(u ⬝ᵥ u) • 1 + Matrix.vecMulVec u u` for nonzero `u`. -/
theorem posDef_dotProduct_smul_one_add_vecMulVec {u : n → ℝ} (hu : u ≠ 0) :
    ((u ⬝ᵥ u) • 1 + Matrix.vecMulVec u u).PosDef := by
  have hupos : 0 < u ⬝ᵥ u := dotProduct_self_pos_iff.mpr hu
  simpa only [one_smul] using
    posDef_smul_one_add_vecMulVec (c := 1) (u := u) hupos (by linarith : 0 < u ⬝ᵥ u + 1 * (u ⬝ᵥ u))

end RankOnePositivity

/-! ### 4. Closed Forms for `CFC.sqrt` and `Matrix.PosDef.invSqrt` -/

section RankOneSqrtInvSqrt

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Closed-form continuous-functional-calculus square root of `r • 1 + c • Matrix.vecMulVec u u`
for `0 ≤ r` and `0 ≤ r + c * (u ⬝ᵥ u)`. -/
theorem cfcSqrt_smul_one_add_vecMulVec {r c : ℝ} {u : n → ℝ} (hr : 0 ≤ r)
    (hrc : 0 ≤ r + c * (u ⬝ᵥ u)) :
    CFC.sqrt (r • 1 + c • Matrix.vecMulVec u u) = rankOnePerturbSqrt r c u := by
  rw [CFC.sqrt_eq_iff _ _ (posSemidef_smul_one_add_vecMulVec hr hrc).nonneg
    (posSemidef_rankOnePerturbSqrt hr hrc).nonneg]
  exact rankOnePerturbSqrt_mul_self hr hrc

/-- Closed-form inverse square root `hS.invSqrt` of `S = r • 1 + c • Matrix.vecMulVec u u`
when `0 < r` and `0 < r + c * (u ⬝ᵥ u)`. -/
theorem PosDef.invSqrt_smul_one_add_vecMulVec {r c : ℝ} {u : n → ℝ}
    (hS : (r • 1 + c • Matrix.vecMulVec u u).PosDef) (hr : 0 < r)
    (hrc : 0 < r + c * (u ⬝ᵥ u)) :
    hS.invSqrt = rankOnePerturbInvSqrt r c u := by
  calc hS.invSqrt
      = hS.invSqrt * (CFC.sqrt _ * rankOnePerturbInvSqrt r c u) := by
        rw [cfcSqrt_smul_one_add_vecMulVec hr.le hrc.le,
          rankOnePerturbSqrt_mul_rankOnePerturbInvSqrt hr hrc, Matrix.mul_one]
    _ = rankOnePerturbInvSqrt r c u := by
        rw [← Matrix.mul_assoc, hS.invSqrt_mul_sqrt, Matrix.one_mul]

/-- Specialization of `Matrix.rankOnePerturbInvSqrt` to `r = 1`. -/
theorem rankOnePerturbInvSqrt_one (c : ℝ) (u : n → ℝ) :
    rankOnePerturbInvSqrt 1 c u =
      1 - (c / (Real.sqrt (1 + c * (u ⬝ᵥ u)) *
        (Real.sqrt (1 + c * (u ⬝ᵥ u)) + 1))) • Matrix.vecMulVec u u := by
  simp [rankOnePerturbInvSqrt_def]

/-- Closed-form inverse square root of `1 + c • Matrix.vecMulVec u u` when
`0 < 1 + c * (u ⬝ᵥ u)`. -/
theorem PosDef.invSqrt_one_add_smul_vecMulVec {c : ℝ} {u : n → ℝ}
    (hS : (1 + c • Matrix.vecMulVec u u).PosDef) (hc : 0 < 1 + c * (u ⬝ᵥ u)) :
    hS.invSqrt =
      1 - (c / (Real.sqrt (1 + c * (u ⬝ᵥ u)) *
        (Real.sqrt (1 + c * (u ⬝ᵥ u)) + 1))) • Matrix.vecMulVec u u := by
  have hS' : ((1 : ℝ) • (1 : Matrix n n ℝ) + c • Matrix.vecMulVec u u).PosDef := by
    simpa only [one_smul] using hS
  have hinv : hS.invSqrt = hS'.invSqrt := by simp only [PosDef.invSqrt_def, one_smul]
  rw [hinv, PosDef.invSqrt_smul_one_add_vecMulVec hS' zero_lt_one hc, rankOnePerturbInvSqrt_one]

/-- Closed-form inverse square root of `1 + (u ⬝ᵥ u)⁻¹ • Matrix.vecMulVec u u` for `u ≠ 0`. -/
theorem PosDef.invSqrt_one_add_inv_dotProduct_smul_vecMulVec {u : n → ℝ}
    (hS : (1 + (u ⬝ᵥ u)⁻¹ • Matrix.vecMulVec u u).PosDef) (hu : u ≠ 0) :
    hS.invSqrt =
      1 - ((Real.sqrt 2 - 1) / (Real.sqrt 2 * (u ⬝ᵥ u))) • Matrix.vecMulVec u u := by
  have husq : u ⬝ᵥ u ≠ 0 := (dotProduct_self_pos_iff.mpr hu).ne'
  have hsum : 1 + (u ⬝ᵥ u)⁻¹ * (u ⬝ᵥ u) = 2 := by rw [inv_mul_cancel₀ husq]; norm_num
  rw [PosDef.invSqrt_one_add_smul_vecMulVec hS (by rw [hsum]; norm_num), hsum]
  congr 2
  have hrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hrt2p1 : Real.sqrt 2 + 1 ≠ 0 := by positivity
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [husq, hrt2, hrt2p1]
  nlinarith [hsq2]

/-- Closed-form inverse square root of `(u ⬝ᵥ u) • 1 + Matrix.vecMulVec u u` for `u ≠ 0`. -/
theorem PosDef.invSqrt_dotProduct_smul_one_add_vecMulVec {u : n → ℝ}
    (hS : ((u ⬝ᵥ u) • 1 + Matrix.vecMulVec u u).PosDef) (hu : u ≠ 0) :
    hS.invSqrt =
      ‖WithLp.toLp 2 u‖⁻¹ • 1 -
        ((Real.sqrt 2 - 1) / (Real.sqrt 2 * ‖WithLp.toLp 2 u‖ ^ 3)) • Matrix.vecMulVec u u := by
  have hupos : 0 < u ⬝ᵥ u := dotProduct_self_pos_iff.mpr hu
  have hS' : ((u ⬝ᵥ u) • (1 : Matrix n n ℝ) + (1 : ℝ) • Matrix.vecMulVec u u).PosDef := by
    simpa only [one_smul] using hS
  have hinv : hS.invSqrt = hS'.invSqrt := by simp only [PosDef.invSqrt_def, one_smul]
  rw [hinv, PosDef.invSqrt_smul_one_add_vecMulVec hS' hupos (by linarith),
    rankOnePerturbInvSqrt_def]
  have hnorm_sq : ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq]
  have hnorm_pos : 0 < ‖WithLp.toLp 2 u‖ := by
    by_contra! hle
    have h0 : ‖WithLp.toLp 2 u‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0, zero_pow (by norm_num)] at hnorm_sq
    exact hupos.ne hnorm_sq
  have hsqrt_u : Real.sqrt (u ⬝ᵥ u) = ‖WithLp.toLp 2 u‖ := by
    rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hsqrt_2u : Real.sqrt (u ⬝ᵥ u + 1 * (u ⬝ᵥ u)) = Real.sqrt 2 * ‖WithLp.toLp 2 u‖ := by
    rw [show u ⬝ᵥ u + 1 * (u ⬝ᵥ u) = 2 * (u ⬝ᵥ u) by ring,
      Real.sqrt_mul (by norm_num), hsqrt_u]
  rw [hsqrt_u, hsqrt_2u]
  congr 2
  have hrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hrt2p1 : Real.sqrt 2 + 1 ≠ 0 := by positivity
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [show Real.sqrt 2 * ‖WithLp.toLp 2 u‖ + ‖WithLp.toLp 2 u‖ =
    (Real.sqrt 2 + 1) * ‖WithLp.toLp 2 u‖ by ring]
  field_simp [hnorm_pos.ne', hrt2, hrt2p1]
  nlinarith [hsq2]

end RankOneSqrtInvSqrt

/-! ### 5. Sherman–Morrison Invertibility and Explicit Inverse -/

section ShermanMorrison

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma smul_one_add_vecMulVec_mul_shermanMorrisonInv {r c : ℝ} {u : n → ℝ}
    (hr : r ≠ 0) (hrc : r + c * (u ⬝ᵥ u) ≠ 0) :
    (r • 1 + c • Matrix.vecMulVec u u) * shermanMorrisonInv r c u = 1 := by
  rw [shermanMorrisonInv_def, sub_eq_add_neg, ← neg_smul, smul_one_add_vecMulVec_mul]
  have hc1 : r * -(c / (r * (r + c * (u ⬝ᵥ u)))) + r⁻¹ * c +
      c * -(c / (r * (r + c * (u ⬝ᵥ u)))) * (u ⬝ᵥ u) = 0 := by
    field_simp [hr, hrc]; ring
  rw [mul_inv_cancel₀ hr, hc1, one_smul, zero_smul, add_zero]

private lemma shermanMorrisonInv_mul_smul_one_add_vecMulVec {r c : ℝ} {u : n → ℝ}
    (hr : r ≠ 0) (hrc : r + c * (u ⬝ᵥ u) ≠ 0) :
    shermanMorrisonInv r c u * (r • 1 + c • Matrix.vecMulVec u u) = 1 := by
  rw [shermanMorrisonInv_def, sub_eq_add_neg, ← neg_smul, smul_one_add_vecMulVec_mul_comm]
  simpa only [shermanMorrisonInv_def, sub_eq_add_neg, ← neg_smul]
    using smul_one_add_vecMulVec_mul_shermanMorrisonInv hr hrc

/-- `r • 1 + c • Matrix.vecMulVec u u` is invertible whenever `r ≠ 0` and
`r + c * (u ⬝ᵥ u) ≠ 0`. -/
theorem isUnit_smul_one_add_vecMulVec {r c : ℝ} {u : n → ℝ} (hr : r ≠ 0)
    (hrc : r + c * (u ⬝ᵥ u) ≠ 0) :
    IsUnit (r • 1 + c • Matrix.vecMulVec u u) :=
  ⟨⟨r • 1 + c • Matrix.vecMulVec u u, shermanMorrisonInv r c u,
    smul_one_add_vecMulVec_mul_shermanMorrisonInv hr hrc,
    shermanMorrisonInv_mul_smul_one_add_vecMulVec hr hrc⟩, rfl⟩

/-- Explicit Sherman–Morrison inverse of `r • 1 + c • Matrix.vecMulVec u u` when `r ≠ 0` and
`r + c * (u ⬝ᵥ u) ≠ 0`. -/
theorem inv_smul_one_add_vecMulVec {r c : ℝ} {u : n → ℝ} (hr : r ≠ 0)
    (hrc : r + c * (u ⬝ᵥ u) ≠ 0) :
    (r • 1 + c • Matrix.vecMulVec u u)⁻¹ = shermanMorrisonInv r c u :=
  Matrix.inv_eq_right_inv (smul_one_add_vecMulVec_mul_shermanMorrisonInv hr hrc)

/-- Characterization of invertibility of `r • 1 + c • Matrix.vecMulVec u u` when
`2 ≤ Fintype.card n`. -/
theorem isUnit_smul_one_add_vecMulVec_iff (hn : 2 ≤ Fintype.card n) (r c : ℝ) (u : n → ℝ) :
    IsUnit (r • 1 + c • Matrix.vecMulVec u u) ↔ r ≠ 0 ∧ r + c * (u ⬝ᵥ u) ≠ 0 := by
  refine ⟨fun hunit ↦ ?_, fun ⟨hr, hrc⟩ ↦ isUnit_smul_one_add_vecMulVec hr hrc⟩
  obtain ⟨v, hv0, huv⟩ := exists_ne_zero_dotProduct_eq_zero hn u
  have hmul_v : (r • (1 : Matrix n n ℝ) + c • Matrix.vecMulVec u u) *ᵥ v = r • v := by
    rw [add_mulVec, smul_mulVec, one_mulVec, smul_mulVec, vecMulVec_self_mulVec_eq,
      huv, zero_smul, smul_zero, add_zero]
  have hdet : (r • (1 : Matrix n n ℝ) + c • Matrix.vecMulVec u u).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  have hr_ne : r ≠ 0 := fun hr0 ↦
    hv0 (eq_zero_of_mulVec_eq_zero hdet (by rw [hmul_v, hr0, zero_smul]))
  refine ⟨hr_ne, ?_⟩
  by_cases hu0 : u = 0
  · simp [hu0, hr_ne]
  · intro hrc0
    have hmul_u : (r • (1 : Matrix n n ℝ) + c • Matrix.vecMulVec u u) *ᵥ u = 0 := by
      rw [add_mulVec, smul_mulVec, one_mulVec, smul_mulVec, vecMulVec_self_mulVec_eq,
        smul_smul, ← add_smul, hrc0, zero_smul]
    exact hu0 (eq_zero_of_mulVec_eq_zero hdet hmul_u)

end ShermanMorrison

/-! ### 6. Concrete Witnesses and Sharpness Counterexamples -/

section Witnesses

private lemma dotProduct_fin2_one_two : (![(1 : ℝ), 2] ⬝ᵥ ![1, 2]) = 5 := by
  simp [dotProduct, Fin.sum_univ_two]; norm_num

private lemma rankOne_fin2_witness_base {r c : ℝ} (u : Fin 2 → ℝ) (hudot : u ⬝ᵥ u = 5)
    (hr : 0 < r) (hrc : 0 < r + c * 5) :
    let S : Matrix (Fin 2) (Fin 2) ℝ := r • 1 + c • Matrix.vecMulVec u u
    ∃ hS : S.PosDef, IsUnit S ∧ CFC.sqrt S = rankOnePerturbSqrt r c u ∧
      hS.invSqrt = rankOnePerturbInvSqrt r c u ∧ S⁻¹ = shermanMorrisonInv r c u := by
  intro S
  have hrc' : 0 < r + c * (u ⬝ᵥ u) := by rwa [hudot]
  exact ⟨posDef_smul_one_add_vecMulVec hr hrc', isUnit_smul_one_add_vecMulVec hr.ne' hrc'.ne',
    cfcSqrt_smul_one_add_vecMulVec hr.le hrc'.le, PosDef.invSqrt_smul_one_add_vecMulVec _ hr hrc',
    inv_smul_one_add_vecMulVec hr.ne' hrc'.ne'⟩

/-- Non-vacuous `Fin 2` positive-`c` witness (`r = 4`, `c = 1`, `u = ![1, 2]`): verifies
positive definiteness, `CFC.sqrt`, `PosDef.invSqrt`, `IsUnit`, and `Matrix.inv`. -/
theorem exists_rankOnePerturb_pos_c_witness_fin_two :
    let u : Fin 2 → ℝ := ![1, 2]
    let S : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • 1 + (1 : ℝ) • Matrix.vecMulVec u u
    ∃ hS : S.PosDef,
      IsUnit S ∧
      CFC.sqrt S = rankOnePerturbSqrt 4 1 u ∧
      CFC.sqrt S = !![(11 / 5 : ℝ), 2 / 5; 2 / 5, 14 / 5] ∧
      hS.invSqrt = rankOnePerturbInvSqrt 4 1 u ∧
      hS.invSqrt = !![(7 / 15 : ℝ), -(1 / 15); -(1 / 15), 11 / 30] ∧
      S⁻¹ = shermanMorrisonInv 4 1 u ∧
      S⁻¹ = !![(2 / 9 : ℝ), -(1 / 18); -(1 / 18), 5 / 36] := by
  intro u S
  have hudot : u ⬝ᵥ u = 5 := dotProduct_fin2_one_two
  obtain ⟨hS, hunit, hcfc, hinvSqrt, hinv⟩ :=
    rankOne_fin2_witness_base (r := 4) (c := 1) u hudot (by norm_num) (by norm_num)
  have hrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrt9 : Real.sqrt (4 + 1 * (5 : ℝ)) = 3 := by
    rw [show (4 + 1 * (5 : ℝ)) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hS, hunit, hcfc, ?_, hinvSqrt, ?_, hinv, ?_⟩
  · rw [hcfc]; ext i j; fin_cases i <;> fin_cases j <;>
      · simp only [rankOnePerturbSqrt_apply, hudot, hrt4, hrt9]; norm_num [u]
  · rw [hinvSqrt]; ext i j; fin_cases i <;> fin_cases j <;>
      · simp only [rankOnePerturbInvSqrt_apply, hudot, hrt4, hrt9]; norm_num [u]
  · rw [hinv]; ext i j; fin_cases i <;> fin_cases j <;>
      · simp only [shermanMorrisonInv_apply, hudot]; norm_num [u]

/-- Non-vacuous `Fin 2` negative-`c` witness (`r = 9`, `c = -1`, `u = ![1, 2]`, so
`0 < r + c * (u ⬝ᵥ u) = 4`): verifies positive definiteness, `CFC.sqrt`, `PosDef.invSqrt`,
`IsUnit`, and `Matrix.inv`. -/
theorem exists_rankOnePerturb_neg_c_witness_fin_two :
    let u : Fin 2 → ℝ := ![1, 2]
    let S : Matrix (Fin 2) (Fin 2) ℝ := (9 : ℝ) • 1 + (-1 : ℝ) • Matrix.vecMulVec u u
    ∃ hS : S.PosDef,
      IsUnit S ∧
      CFC.sqrt S = rankOnePerturbSqrt 9 (-1) u ∧
      CFC.sqrt S = !![(14 / 5 : ℝ), -(2 / 5); -(2 / 5), 11 / 5] ∧
      hS.invSqrt = rankOnePerturbInvSqrt 9 (-1) u ∧
      hS.invSqrt = !![(11 / 30 : ℝ), 1 / 15; 1 / 15, 7 / 15] ∧
      S⁻¹ = shermanMorrisonInv 9 (-1) u ∧
      S⁻¹ = !![(5 / 36 : ℝ), 1 / 18; 1 / 18, 2 / 9] := by
  intro u S
  have hudot : u ⬝ᵥ u = 5 := dotProduct_fin2_one_two
  obtain ⟨hS, hunit, hcfc, hinvSqrt, hinv⟩ :=
    rankOne_fin2_witness_base (r := 9) (c := -1) u hudot (by norm_num) (by norm_num)
  have hrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrt4 : Real.sqrt (9 + (-1) * (5 : ℝ)) = 2 := by
    rw [show (9 + (-1) * (5 : ℝ)) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hS, hunit, hcfc, ?_, hinvSqrt, ?_, hinv, ?_⟩
  · rw [hcfc]; ext i j; fin_cases i <;> fin_cases j <;>
      · simp only [rankOnePerturbSqrt_apply, hudot, hrt9, hrt4]; norm_num [u]
  · rw [hinvSqrt]; ext i j; fin_cases i <;> fin_cases j <;>
      · simp only [rankOnePerturbInvSqrt_apply, hudot, hrt9, hrt4]; norm_num [u]
  · rw [hinv]; ext i j; fin_cases i <;> fin_cases j <;>
      · simp only [shermanMorrisonInv_apply, hudot]; norm_num [u]

/-- Singular negative-`c` sharpness witness (`Fin 2`, `r = 5`, `u = ![1, 2]`,
`c = -(r / (u ⬝ᵥ u))`): `S` is positive semidefinite with `CFC.sqrt S = rankOnePerturbSqrt`,
yet `u ≠ 0` lies in `ker S`, so `S` is neither invertible nor positive definite. -/
theorem exists_rankOnePerturb_singular_witness_fin_two :
    let u : Fin 2 → ℝ := ![1, 2]
    let c : ℝ := -((5 : ℝ) / (u ⬝ᵥ u))
    let S : Matrix (Fin 2) (Fin 2) ℝ := (5 : ℝ) • 1 + c • Matrix.vecMulVec u u
    u ≠ 0 ∧ S.PosSemidef ∧ S *ᵥ u = 0 ∧ ¬ IsUnit S ∧ ¬ S.PosDef ∧
      CFC.sqrt S = rankOnePerturbSqrt 5 c u := by
  intro u c S
  have hudot : u ⬝ᵥ u = 5 := dotProduct_fin2_one_two
  have hu0 : u ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [u] at h0
  have hrc : 5 + c * (u ⬝ᵥ u) = 0 := by dsimp [c]; rw [hudot]; norm_num
  have hmul : S *ᵥ u = 0 := by
    dsimp [S]
    rw [add_mulVec, smul_mulVec, one_mulVec, smul_mulVec, vecMulVec_self_mulVec_eq,
      smul_smul, ← add_smul, hrc, zero_smul]
  have hnot_unit : ¬ IsUnit S := fun hunit ↦
    hu0 (eq_zero_of_mulVec_eq_zero ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero hmul)
  have hnot_pos : ¬ S.PosDef := fun hpos ↦ by
    have hq := hpos.dotProduct_mulVec_pos hu0
    rw [hmul, dotProduct_zero] at hq
    exact lt_irrefl 0 hq
  exact ⟨hu0, posSemidef_smul_one_add_vecMulVec (by norm_num) hrc.symm.le, hmul, hnot_unit,
    hnot_pos, cfcSqrt_smul_one_add_vecMulVec (by norm_num) hrc.symm.le⟩

/-- `Fin 1` dimension-sharpness witness: `((-1) • 1 + 2 • vecMulVec ![1] ![1]).PosDef` holds
even though `r = -1 < 0`, showing why `2 ≤ Fintype.card n` is needed for the `↔`
characterizations `posSemidef_smul_one_add_vecMulVec_iff` and
`posDef_smul_one_add_vecMulVec_iff`. -/
theorem exists_rankOnePerturb_fin_one_neg_r_posDef :
    let u : Fin 1 → ℝ := ![1]
    ((-1 : ℝ) • 1 + (2 : ℝ) • Matrix.vecMulVec u u).PosDef ∧ ¬ (0 ≤ (-1 : ℝ)) := by
  intro u
  have heq : (-1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) + (2 : ℝ) • Matrix.vecMulVec u u = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [u]; norm_num
  exact ⟨by rw [heq]; exact PosDef.one, by norm_num⟩

end Witnesses

end Matrix
