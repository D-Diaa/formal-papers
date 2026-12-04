/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Analysis.Matrix.PrincipalPivot.Basic
import PaperLib.LinearAlgebra.Matrix.ConsensusProjection

/-!
# Hüsler–Reiss Variogram Matrices, Centering Projections, and Precision Matrices

Textbook matrix-algebraic foundations for Hüsler–Reiss variogram matrices and precision matrices
on arbitrary finite vertex types `V : Type*` (following Engelke and Hitz 2020 and Hentschel,
Engelke, and Segers 2024):

1. **Centering projection spectral and basis properties**: positive semidefiniteness, kernel and
   fixed-point characterizations, self-pseudoinverse law, rank `|V| - 1`, and existence of an
   orthonormal basis matrix `U : Matrix V (Fin (|V| - 1)) ℝ` of the zero-sum subspace
   (`Uᵀ * U = 1`, `U * Uᵀ = centeringProj V`, `Uᵀ *ᵥ 1 = 0`) for `Matrix.centeringProj V`.
2. **Conditionally negative definite variogram matrices (`Matrix.IsCondNegDef`)**: nonnegative
   symmetric zero-diagonal real matrices `Γ` satisfying `v ⬝ᵥ (Γ *ᵥ v) < 0` on nonzero mean-zero
   vectors, positivity of off-diagonal entries (`0 < Γ i j` for `i ≠ j`), positive scalar
   invariance, and closure under injective principal submatrices.
3. **Hüsler–Reiss precision and mean matrices**: `ProbabilityTheory.hueslerReissPrecision` defined
   as `(Π * (-(1 / 2) • Γ) * Π).pinv` (and identified with `.hermitianPseudoInverse`), together
   with `ProbabilityTheory.hueslerReissMean`.
4. **Main structural theorems for Hüsler–Reiss variograms**: positive semidefiniteness and kernel
   `span {1}` of `Π * (-(1 / 2) • Γ) * Π` and `Θ := hueslerReissPrecision Γ`, symmetry and
   rank `|V| - 1` of `Θ`, the pseudoinverse identity `Θ * (Π * (-(1 / 2) • Γ) * Π) = Π`, recovery
   of variogram entries via `(e_i - e_j) ⬝ᵥ (Θ.pinv *ᵥ (e_i - e_j)) = Γ i j`, strict positive
   definiteness of every proper principal submatrix of `Θ`, and exact inverse and quadratic-form
   formulas for the single-vertex-deleted submatrix `Θ_{-m,-m}⁻¹`.
5. **Three-vertex Markov chain witnesses**: explicit `Fin 3` path variogram witness verifying
   `IsCondNegDef`, the zero precision entry `Θ 0 2 = 0`, positive definiteness of a proper `2 × 2`
   submatrix, and a negative witness showing the zero matrix fails `IsCondNegDef`.

## Main declarations

- **Centering projection API**: `Matrix.posSemidef_centeringProj`,
  `Matrix.centeringProj_mulVec_eq_self_iff`, `Matrix.centeringProj_mulVec_eq_zero_iff`,
  `Matrix.ker_centeringProj`, `Matrix.centeringProj_pinv`, `Matrix.rank_centeringProj`,
  `Matrix.exists_orthonormalBasisMatrix_centeringProj`.
- **Variogram predicate**: `Matrix.IsCondNegDef`, `Matrix.isCondNegDef_def`,
  `Matrix.isCondNegDef_iff`, `Matrix.IsCondNegDef.nonneg`, `Matrix.IsCondNegDef.symm`,
  `Matrix.IsCondNegDef.isHermitian`, `Matrix.IsCondNegDef.diag_eq_zero`,
  `Matrix.IsCondNegDef.neg_quad_of_sum_zero_ne_zero`, `Matrix.IsCondNegDef.offDiag_pos`,
  `Matrix.IsCondNegDef.submatrix`, `Matrix.IsCondNegDef.smul`.
- **Hüsler–Reiss precision and mean**: `ProbabilityTheory.hueslerReissPrecision`,
  `ProbabilityTheory.hueslerReissPrecision_def`,
  `ProbabilityTheory.hueslerReissPrecision_eq_hermitianPseudoInverse`,
  `ProbabilityTheory.hueslerReissMean`, `ProbabilityTheory.hueslerReissMean_def`,
  `ProbabilityTheory.hueslerReissMean_apply`, `ProbabilityTheory.sum_hueslerReissMean`,
  `ProbabilityTheory.centeringProj_mulVec_hueslerReissMean`.
- **Precision matrix theory**: `ProbabilityTheory.posSemidef_centeringProj_neg_half_mul`,
  `ProbabilityTheory.ker_centeringProj_neg_half_mul`,
  `ProbabilityTheory.posSemidef_hueslerReissPrecision`,
  `ProbabilityTheory.isSymm_hueslerReissPrecision`,
  `ProbabilityTheory.isHermitian_hueslerReissPrecision`,
  `ProbabilityTheory.hueslerReissPrecision_mulVec_ones`,
  `ProbabilityTheory.ker_hueslerReissPrecision`, `ProbabilityTheory.rank_hueslerReissPrecision`,
  `ProbabilityTheory.hueslerReissPrecision_pinv_eq`,
  `ProbabilityTheory.hueslerReissPrecision_mul_neg_half_eq_centeringProj`,
  `ProbabilityTheory.dotProduct_sub_basis_hueslerReissPrecision_pinv`,
  `ProbabilityTheory.posDef_submatrix_hueslerReissPrecision`,
  `ProbabilityTheory.posDef_submatrix_finset_hueslerReissPrecision`,
  `ProbabilityTheory.submatrix_compl_inv_apply`,
  `ProbabilityTheory.submatrix_compl_inv_quadratic_eq_variogram`.
- **Witnesses**: `ProbabilityTheory.finThreePathVariogram`,
  `ProbabilityTheory.hueslerReissPrecision_finThreePathVariogram`,
  `ProbabilityTheory.exists_isCondNegDef_finThree_witness`,
  `ProbabilityTheory.not_isCondNegDef_zero_finThree_witness`.
-/

@[expose] public section

open scoped BigOperators Matrix

/-! ### 1. Centering Projection Positivity, Kernel, Rank, and Orthonormal Basis -/

namespace Matrix

section CenteringProjExtras

private lemma centeringProj_eq_consensusProjMatrix (V : Type*) [Fintype V] [DecidableEq V] :
    centeringProj V = consensusProjMatrix V := by
  ext u v
  rw [centeringProj_apply, consensusProjMatrix_apply]

/-- The centering orthogonal projection matrix `Matrix.centeringProj V` is positive semidefinite.
-/
theorem posSemidef_centeringProj (V : Type*) [Fintype V] [DecidableEq V] :
    (centeringProj V).PosSemidef :=
  centeringProj_eq_consensusProjMatrix V ▸ posSemidef_consensusProjMatrix

/-- A vector `v : V → ℝ` is fixed by `Matrix.centeringProj V` if and only if its entries sum to
zero. -/
theorem centeringProj_mulVec_eq_self_iff {V : Type*} [Fintype V] [DecidableEq V] (v : V → ℝ) :
    centeringProj V *ᵥ v = v ↔ ∑ i, v i = 0 :=
  ⟨fun hv ↦ by simpa [hv] using sum_centeringProj_mulVec V v,
    centeringProj_mulVec_eq_self_of_sum_eq_zero V⟩

/-- A vector `v : V → ℝ` lies in the kernel of `Matrix.centeringProj V` if and only if it is
constant. -/
theorem centeringProj_mulVec_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V] (v : V → ℝ) :
    centeringProj V *ᵥ v = 0 ↔ ∃ c : ℝ, v = fun _ ↦ c := by
  rw [centeringProj_eq_consensusProjMatrix V]
  exact consensusProjMatrix_mulVec_eq_zero_iff v

/-- The kernel of `Matrix.centeringProj V` is the one-dimensional span of the all-ones vector. -/
theorem ker_centeringProj (V : Type*) [Fintype V] [DecidableEq V] :
    LinearMap.ker (centeringProj V).mulVecLin = Submodule.span ℝ {fun _ : V ↦ (1 : ℝ)} := by
  ext v
  rw [LinearMap.mem_ker, mulVecLin_apply, centeringProj_mulVec_eq_zero_iff,
    Submodule.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, funext fun i ↦ ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, funext fun i ↦ ?_⟩⟩
  · simp [hc]
  · simp [← hc]

/-- The centering orthogonal projection matrix is its own Moore–Penrose pseudoinverse. -/
@[simp]
theorem centeringProj_pinv (V : Type*) [Fintype V] [DecidableEq V] :
    (centeringProj V).pinv = centeringProj V := by
  symm
  rw [eq_pinv_iff_isMoorePenroseInverse, isMoorePenroseInverse_iff]
  have hidem := centeringProj_mul_centeringProj V
  have hherm := isHermitian_centeringProj V
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hidem]
  · simp [hidem]
  · rw [hidem]; exact hherm
  · rw [hidem]; exact hherm

/-- For a nonempty finite vertex set `V`, there exists an `|V| × (|V| - 1)` matrix `U` whose
columns form an orthonormal basis of the mean-zero subspace: `Uᵀ * U = 1`,
`U * Uᵀ = centeringProj V`, and `Uᵀ *ᵥ 1 = 0`. -/
theorem exists_orthonormalBasisMatrix_centeringProj (V : Type*) [Fintype V] [DecidableEq V]
    [Nonempty V] :
    ∃ U : Matrix V (Fin (Fintype.card V - 1)) ℝ,
      Uᵀ * U = 1 ∧ U * Uᵀ = centeringProj V ∧ Uᵀ *ᵥ (fun _ ↦ 1) = 0 := by
  obtain ⟨U, hU⟩ := exists_isDisagreementBasis (ι := V)
  exact ⟨U, hU.transpose_mul_self,
    hU.mul_transpose.trans (centeringProj_eq_consensusProjMatrix V).symm,
    hU.transpose_mulVec_const 1⟩

/-- For a nonempty finite vertex set `V`, the rank of `Matrix.centeringProj V` is
`Fintype.card V - 1`. -/
theorem rank_centeringProj (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] :
    (centeringProj V).rank = Fintype.card V - 1 := by
  obtain ⟨U, hUtU, hUUt, _⟩ := exists_orthonormalBasisMatrix_centeringProj V
  have hle : (centeringProj V).rank ≤ Fintype.card V - 1 := by
    rw [← hUUt]
    exact (rank_mul_le_left U Uᵀ).trans
      (U.rank_le_card_width.trans (Fintype.card_fin (Fintype.card V - 1)).le)
  have h1 : Uᵀ * (centeringProj V * U) = 1 := by
    calc Uᵀ * (centeringProj V * U)
        = Uᵀ * ((U * Uᵀ) * U) := by rw [hUUt]
      _ = Uᵀ * (U * (Uᵀ * U)) := by rw [Matrix.mul_assoc U]
      _ = 1 := by rw [hUtU, Matrix.mul_one, hUtU]
  have hge : Fintype.card V - 1 ≤ (centeringProj V).rank := by
    calc Fintype.card V - 1
        = Fintype.card (Fin (Fintype.card V - 1)) := (Fintype.card_fin _).symm
      _ = (1 : Matrix (Fin (Fintype.card V - 1)) (Fin (Fintype.card V - 1)) ℝ).rank :=
          Matrix.rank_one.symm
      _ = (Uᵀ * (centeringProj V * U)).rank := by rw [h1]
      _ ≤ (centeringProj V * U).rank := rank_mul_le_right _ _
      _ ≤ (centeringProj V).rank := rank_mul_le_left _ _
  exact le_antisymm hle hge

end CenteringProjExtras

/-! ### 2. Conditionally Negative Definite Variogram Matrices -/

section IsCondNegDef

variable {V : Type*} [Fintype V]

/-- A real matrix `Γ : Matrix V V ℝ` is a *strictly conditionally negative definite variogram
matrix* if its entries are nonnegative, `Γ` is symmetric with zero diagonal, and
`v ⬝ᵥ (Γ *ᵥ v) < 0` for every nonzero vector `v : V → ℝ` whose entries sum to zero. -/
def IsCondNegDef (Γ : Matrix V V ℝ) : Prop :=
  (∀ i j, 0 ≤ Γ i j) ∧ Γ.IsSymm ∧ (∀ i, Γ i i = 0) ∧
    (∀ v : V → ℝ, v ≠ 0 → ∑ i, v i = 0 → v ⬝ᵥ (Γ *ᵥ v) < 0)

/-- Definitional characterization of `Matrix.IsCondNegDef`. -/
lemma isCondNegDef_def (Γ : Matrix V V ℝ) :
    Γ.IsCondNegDef ↔
      (∀ i j, 0 ≤ Γ i j) ∧ Γ.IsSymm ∧ (∀ i, Γ i i = 0) ∧
        (∀ v : V → ℝ, v ≠ 0 → ∑ i, v i = 0 → v ⬝ᵥ (Γ *ᵥ v) < 0) :=
  Iff.rfl

/-- Simp and grind characterization of `Matrix.IsCondNegDef`. -/
@[simp, grind =]
lemma isCondNegDef_iff {Γ : Matrix V V ℝ} :
    Γ.IsCondNegDef ↔
      (∀ i j, 0 ≤ Γ i j) ∧ Γ.IsSymm ∧ (∀ i, Γ i i = 0) ∧
        (∀ v : V → ℝ, v ≠ 0 → ∑ i, v i = 0 → v ⬝ᵥ (Γ *ᵥ v) < 0) :=
  Iff.rfl

/-- Every entry of a conditionally negative definite variogram matrix is nonnegative. -/
theorem IsCondNegDef.nonneg {Γ : Matrix V V ℝ} (hΓ : Γ.IsCondNegDef) (i j : V) :
    0 ≤ Γ i j :=
  hΓ.1 i j

/-- A conditionally negative definite variogram matrix is symmetric. -/
theorem IsCondNegDef.symm {Γ : Matrix V V ℝ} (hΓ : Γ.IsCondNegDef) : Γ.IsSymm :=
  hΓ.2.1

/-- A conditionally negative definite variogram matrix is Hermitian. -/
theorem IsCondNegDef.isHermitian {Γ : Matrix V V ℝ} (hΓ : Γ.IsCondNegDef) : Γ.IsHermitian :=
  isHermitian_iff_isSymm.mpr hΓ.symm

/-- Every diagonal entry of a conditionally negative definite variogram matrix vanishes. -/
theorem IsCondNegDef.diag_eq_zero {Γ : Matrix V V ℝ} (hΓ : Γ.IsCondNegDef) (i : V) :
    Γ i i = 0 :=
  hΓ.2.2.1 i

/-- A conditionally negative definite variogram matrix evaluates strictly negatively on every
nonzero vector whose coordinates sum to zero. -/
theorem IsCondNegDef.neg_quad_of_sum_zero_ne_zero {Γ : Matrix V V ℝ} (hΓ : Γ.IsCondNegDef)
    {v : V → ℝ} (hv : v ≠ 0) (hsum : ∑ i, v i = 0) :
    v ⬝ᵥ (Γ *ᵥ v) < 0 :=
  hΓ.2.2.2 v hv hsum

/-- Every off-diagonal entry of a conditionally negative definite variogram matrix is strictly
positive, proved by testing on `Pi.single i 1 - Pi.single j 1`. -/
theorem IsCondNegDef.offDiag_pos {Γ : Matrix V V ℝ} (hΓ : Γ.IsCondNegDef)
    {i j : V} (hij : i ≠ j) : 0 < Γ i j := by
  classical
  let v : V → ℝ := Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)
  have hv_ne : v ≠ 0 := by
    intro h0
    have hi : v i = 0 := congrFun h0 i
    simp [v, hij] at hi
  have hv_sum : ∑ k : V, v k = 0 := by
    simp [v, Finset.sum_sub_distrib]
  have hquad : v ⬝ᵥ (Γ *ᵥ v) = -2 * Γ i j := by
    simp only [v, mulVec_sub, mulVec_single_one, col_apply, dotProduct_sub, sub_dotProduct,
      single_dotProduct, one_mul, hΓ.diag_eq_zero, hΓ.symm.apply i j]
    ring
  have hlt := hΓ.neg_quad_of_sum_zero_ne_zero hv_ne hv_sum
  rw [hquad] at hlt
  linarith

/-- Positive scalar multiples of a conditionally negative definite variogram matrix remain
conditionally negative definite. -/
theorem IsCondNegDef.smul {Γ : Matrix V V ℝ} (hΓ : Γ.IsCondNegDef) {c : ℝ} (hc : 0 < c) :
    (c • Γ).IsCondNegDef := by
  refine ⟨fun i j ↦ mul_nonneg hc.le (hΓ.nonneg i j), hΓ.symm.smul c,
    fun i ↦ by simp [hΓ.diag_eq_zero i], fun v hv hsum ↦ ?_⟩
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_neg_of_pos_of_neg hc (hΓ.neg_quad_of_sum_zero_ne_zero hv hsum)

/-- Any principal submatrix along an injective map `f : W → V` of a conditionally negative
definite variogram matrix is again conditionally negative definite. -/
theorem IsCondNegDef.submatrix {W : Type*} [Fintype W] {Γ : Matrix V V ℝ} (hΓ : Γ.IsCondNegDef)
    {f : W → V} (hf : Function.Injective f) :
    (Γ.submatrix f f).IsCondNegDef := by
  classical
  refine ⟨fun i j ↦ hΓ.nonneg (f i) (f j), hΓ.symm.submatrix f,
    fun i ↦ hΓ.diag_eq_zero (f i), fun w hw hsum ↦ ?_⟩
  let v : V → ℝ := fun u ↦ ∑ a : W, if f a = u then w a else 0
  have hv_apply : ∀ a : W, v (f a) = w a := fun a ↦ by
    simp [v, hf.eq_iff]
  have hv_ne : v ≠ 0 := by
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hw
    exact Function.ne_iff.mpr ⟨f a, by simpa [hv_apply a] using ha⟩
  have hv_sum : ∑ u : V, v u = 0 := by
    calc ∑ u : V, v u
        = ∑ u : V, ∑ a : W, (if f a = u then w a else 0) := rfl
      _ = ∑ a : W, ∑ u : V, (if f a = u then w a else 0) := Finset.sum_comm
      _ = ∑ a : W, w a := by simp
      _ = 0 := hsum
  have hv_quad : v ⬝ᵥ (Γ *ᵥ v) = w ⬝ᵥ ((Γ.submatrix f f) *ᵥ w) := by
    simp only [dotProduct, mulVec, submatrix_apply]
    calc ∑ u : V, v u * ∑ u' : V, Γ u u' * v u'
        = ∑ u : V, ∑ a : W, (if f a = u then w a else 0) * ∑ u' : V, Γ u u' * v u' := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_mul]
      _ = ∑ a : W, ∑ u : V, (if f a = u then w a * ∑ u' : V, Γ u u' * v u' else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
          split_ifs <;> simp
      _ = ∑ a : W, w a * ∑ u' : V, Γ (f a) u' * v u' := by simp
      _ = ∑ a : W, w a * ∑ b : W, Γ (f a) (f b) * w b := by
          refine Finset.sum_congr rfl fun a _ ↦ congrArg (w a * ·) ?_
          calc ∑ u' : V, Γ (f a) u' * v u'
              = ∑ u' : V, ∑ b : W, (if f b = u' then Γ (f a) u' * w b else 0) := by
                refine Finset.sum_congr rfl fun u' _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ ↦ ?_
                split_ifs <;> simp
            _ = ∑ b : W, ∑ u' : V, (if f b = u' then Γ (f a) u' * w b else 0) := Finset.sum_comm
            _ = ∑ b : W, Γ (f a) (f b) * w b := by simp
  rw [← hv_quad]
  exact hΓ.neg_quad_of_sum_zero_ne_zero hv_ne hv_sum

end IsCondNegDef

end Matrix

/-! ### 3. Hüsler–Reiss Precision and Mean Parameters -/

namespace ProbabilityTheory

section HueslerReissDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **Hüsler–Reiss precision matrix** associated with a variogram matrix `Γ : Matrix V V ℝ`,
defined as the Moore–Penrose pseudoinverse `(Π * (-(1 / 2) • Γ) * Π).pinv` where
`Π = Matrix.centeringProj V`. -/
noncomputable def hueslerReissPrecision (Γ : Matrix V V ℝ) : Matrix V V ℝ :=
  (Matrix.centeringProj V * (-(1 / 2 : ℝ) • Γ) * Matrix.centeringProj V).pinv

/-- Definitional unfolding of `ProbabilityTheory.hueslerReissPrecision`. -/
lemma hueslerReissPrecision_def (Γ : Matrix V V ℝ) :
    hueslerReissPrecision Γ =
      (Matrix.centeringProj V * (-(1 / 2 : ℝ) • Γ) * Matrix.centeringProj V).pinv :=
  rfl

/-- For a symmetric variogram matrix `Γ`, `ProbabilityTheory.hueslerReissPrecision Γ` coincides
with the spectral Hermitian pseudoinverse
`(Π * (-(1 / 2) • Γ) * Π).hermitianPseudoInverse`. -/
theorem hueslerReissPrecision_eq_hermitianPseudoInverse {Γ : Matrix V V ℝ} (hΓ : Γ.IsSymm) :
    hueslerReissPrecision Γ =
      (Matrix.centeringProj V * (-(1 / 2 : ℝ) • Γ) *
        Matrix.centeringProj V).hermitianPseudoInverse := by
  have hsymm : (Matrix.centeringProj V * (-(1 / 2 : ℝ) • Γ) * Matrix.centeringProj V).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_smul,
      hΓ.eq, (Matrix.isSymm_centeringProj V).eq, Matrix.mul_assoc]
  rw [hueslerReissPrecision_def]
  exact (Matrix.isHermitian_iff_isSymm.mpr hsymm).pinv_eq_hermitianPseudoInverse

/-- The **Hüsler–Reiss canonical mean vector** associated with a variogram matrix
`Γ : Matrix V V ℝ`, defined by `(1 / |V|) • ((Matrix.centeringProj V * (-(1 / 2) • Γ)) *ᵥ 1)`
(following Engelke and Hitz 2020 and Hentschel, Engelke, and Segers 2024). -/
noncomputable def hueslerReissMean (Γ : Matrix V V ℝ) : V → ℝ :=
  ((Fintype.card V : ℝ)⁻¹) • ((Matrix.centeringProj V * (-(1 / 2 : ℝ) • Γ)).mulVec (fun _ ↦ 1))

/-- Definitional unfolding of `ProbabilityTheory.hueslerReissMean`. -/
lemma hueslerReissMean_def (Γ : Matrix V V ℝ) :
    hueslerReissMean Γ =
      ((Fintype.card V : ℝ)⁻¹) •
        ((Matrix.centeringProj V * (-(1 / 2 : ℝ) • Γ)).mulVec (fun _ ↦ 1)) :=
  rfl

/-- Coordinatewise formula for `ProbabilityTheory.hueslerReissMean`. -/
@[simp, grind =]
theorem hueslerReissMean_apply (Γ : Matrix V V ℝ) (i : V) :
    hueslerReissMean Γ i =
      -(1 / 2 : ℝ) * (Fintype.card V : ℝ)⁻¹ *
        (∑ j : V, Γ i j - (Fintype.card V : ℝ)⁻¹ * ∑ k : V, ∑ j : V, Γ k j) := by
  rw [hueslerReissMean_def, Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec,
    Matrix.centeringProj_mulVec_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, mul_one]
  simp_rw [← Finset.mul_sum]
  ring

/-- The entries of `ProbabilityTheory.hueslerReissMean Γ` sum to zero. -/
theorem sum_hueslerReissMean (Γ : Matrix V V ℝ) :
    ∑ i : V, hueslerReissMean Γ i = 0 := by
  rw [hueslerReissMean_def]
  simp_rw [Pi.smul_apply]
  rw [← Finset.smul_sum, ← Matrix.mulVec_mulVec, Matrix.sum_centeringProj_mulVec, smul_zero]

/-- `Matrix.centeringProj V` leaves `ProbabilityTheory.hueslerReissMean Γ` invariant. -/
theorem centeringProj_mulVec_hueslerReissMean (Γ : Matrix V V ℝ) :
    Matrix.centeringProj V *ᵥ hueslerReissMean Γ = hueslerReissMean Γ :=
  (Matrix.centeringProj_mulVec_eq_self_iff _).mpr (sum_hueslerReissMean Γ)

end HueslerReissDefs

/-! ### 4. Spectral, Kernel, Rank, and Submatrix Inversion Theory -/

section HueslerReissTheory

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma isSymm_centeringProj_neg_half_mul {Γ : Matrix V V ℝ} (hΓ : Γ.IsSymm) :
    (Matrix.centeringProj V * (-(1 / 2 : ℝ) • Γ) * Matrix.centeringProj V).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_smul,
    hΓ.eq, (Matrix.isSymm_centeringProj V).eq, Matrix.mul_assoc]

private lemma quad_centeringProj_neg_half_mul (Γ : Matrix V V ℝ) (v : V → ℝ) :
    v ⬝ᵥ ((Matrix.centeringProj V * (-(1 / 2 : ℝ) • Γ) * Matrix.centeringProj V) *ᵥ v) =
      -(1 / 2 : ℝ) *
        ((Matrix.centeringProj V *ᵥ v) ⬝ᵥ (Γ *ᵥ (Matrix.centeringProj V *ᵥ v))) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, (Matrix.isSymm_centeringProj V).eq, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]

/-- For a conditionally negative definite variogram matrix `Γ`, the centered covariance matrix
`Π * (-(1 / 2) • Γ) * Π` is positive semidefinite. -/
theorem posSemidef_centeringProj_neg_half_mul {Γ : Matrix V V ℝ} (hΓ : Γ.IsCondNegDef) :
    (Matrix.centeringProj V * (-(1 / 2 : ℝ) • Γ) * Matrix.centeringProj V).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_centeringProj_neg_half_mul hΓ.symm)) fun v ↦ ?_
  rw [star_trivial, quad_centeringProj_neg_half_mul]
  by_cases hv : Matrix.centeringProj V *ᵥ v = 0
  · simp [hv]
  · have hlt := hΓ.neg_quad_of_sum_zero_ne_zero hv (Matrix.sum_centeringProj_mulVec V v)
    linarith

/-- For a conditionally negative definite variogram matrix `Γ`, the kernel of
`Π * (-(1 / 2) • Γ) * Π` is the one-dimensional span of the all-ones vector. -/
theorem ker_centeringProj_neg_half_mul {Γ : Matrix V V ℝ} (hΓ : Γ.IsCondNegDef) :
    LinearMap.ker
        (Matrix.centeringProj V * (-(1 / 2 : ℝ) • Γ) * Matrix.centeringProj V).mulVecLin =
      Submodule.span ℝ {fun _ : V ↦ (1 : ℝ)} := by
  rw [← Matrix.ker_centeringProj V]
  ext v
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · have hq : v ⬝ᵥ ((Matrix.centeringProj V * (-(1 / 2 : ℝ) • Γ) *
        Matrix.centeringProj V) *ᵥ v) = 0 := by
      rw [hv, dotProduct_zero]
    rw [quad_centeringProj_neg_half_mul] at hq
    by_contra hnz
    have hlt := hΓ.neg_quad_of_sum_zero_ne_zero hnz (Matrix.sum_centeringProj_mulVec V v)
    linarith
  · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero,
      Matrix.mulVec_zero]

/-- For a conditionally negative definite variogram matrix `Γ`, `hueslerReissPrecision Γ` is
positive semidefinite. -/
theorem posSemidef_hueslerReissPrecision {Γ : Matrix V V ℝ} (hΓ : Γ.IsCondNegDef) :
    (hueslerReissPrecision Γ).PosSemidef := by
  rw [hueslerReissPrecision_eq_hermitianPseudoInverse hΓ.symm]
  exact Matrix.posSemidef_hermitianPseudoInverse (posSemidef_centeringProj_neg_half_mul hΓ)

/-- For any symmetric matrix `Γ`, `hueslerReissPrecision Γ` is symmetric. -/
theorem isSymm_hueslerReissPrecision {Γ : Matrix V V ℝ} (hΓ : Γ.IsSymm) :
    (hueslerReissPrecision Γ).IsSymm := by
  have hherm : (Matrix.centeringProj V * (-(1 / 2 : ℝ) • Γ) *
      Matrix.centeringProj V).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_centeringProj_neg_half_mul hΓ)
  rw [← Matrix.isHermitian_iff_isSymm, hueslerReissPrecision_def, Matrix.IsHermitian,
    ← Matrix.pinv_conjTranspose, hherm.eq]

/-- For any symmetric matrix `Γ`, `hueslerReissPrecision Γ` is Hermitian. -/
theorem isHermitian_hueslerReissPrecision {Γ : Matrix V V ℝ} (hΓ : Γ.IsSymm) :
    (hueslerReissPrecision Γ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_hueslerReissPrecision hΓ)

/-- The Hüsler–Reiss precision matrix annihilates the all-ones vector: `Θ *ᵥ 1 = 0`. -/
theorem hueslerReissPrecision_mulVec_ones (Γ : Matrix V V ℝ) :
    hueslerReissPrecision Γ *ᵥ (fun _ ↦ 1) = 0 := by
  let S : Matrix V V ℝ := Matrix.centeringProj V * (-(1 / 2 : ℝ) • Γ) * Matrix.centeringProj V
  have hS_pinv : S.pinv = S.pinv * S.pinvᴴ * Sᴴ := by
    calc S.pinv
        = S.pinv * (S * S.pinv) := by
          rw [← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]
      _ = S.pinv * (S * S.pinv)ᴴ := by rw [(Matrix.isHermitian_mul_pinv S).eq]
      _ = S.pinv * S.pinvᴴ * Sᴴ := by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hSt_one : Sᴴ *ᵥ (fun _ ↦ 1) = 0 := by
    have hST : Sᴴ = Matrix.centeringProj V * (-(1 / 2 : ℝ) • Γ)ᵀ * Matrix.centeringProj V := by
      simp only [S, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        (Matrix.isSymm_centeringProj V).eq, Matrix.mul_assoc]
    rw [hST, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have h1 : Matrix.centeringProj V *ᵥ (fun _ ↦ (1 : ℝ)) = 0 :=
      Matrix.centeringProj_mulVec_one V
    rw [h1, Matrix.mulVec_zero, Matrix.mulVec_zero]
  change S.pinv *ᵥ (fun _ ↦ 1) = 0
  rw [hS_pinv, ← Matrix.mulVec_mulVec, hSt_one, Matrix.mulVec_zero]

/-- For a conditionally negative definite variogram matrix `Γ`, the kernel of
`hueslerReissPrecision Γ` is the one-dimensional span of the all-ones vector. -/
theorem ker_hueslerReissPrecision {Γ : Matrix V V ℝ} (hΓ : Γ.IsCondNegDef) :
    LinearMap.ker (hueslerReissPrecision Γ).mulVecLin =
      Submodule.span ℝ {fun _ : V ↦ (1 : ℝ)} := by
  let S : Matrix V V ℝ := Matrix.centeringProj V * (-(1 / 2 : ℝ) • Γ) * Matrix.centeringProj V
  have hSherm : S.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_centeringProj_neg_half_mul hΓ.symm)
  rw [← ker_centeringProj_neg_half_mul hΓ]
  ext x
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  change S.pinv *ᵥ x = 0 ↔ S *ᵥ x = 0
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hS_eq : S = S * (S * S.pinv) := by
      calc S = (S * S.pinv * S)ᴴ := by rw [Matrix.mul_pinv_mul_self, hSherm.eq]
        _ = Sᴴ * (S * S.pinv)ᴴ := Matrix.conjTranspose_mul _ _
        _ = S * (S * S.pinv) := by rw [hSherm.eq, (Matrix.isHermitian_mul_pinv S).eq]
    have hmul : S *ᵥ x = S *ᵥ (S *ᵥ (S.pinv *ᵥ x)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc S S S.pinv, ← hS_eq]
    rw [hmul, h, Matrix.mulVec_zero, Matrix.mulVec_zero]
  · have hP_eq : S.pinv = (S.pinv * S.pinvᴴ) * S := by
      calc S.pinv
          = S.pinv * (S * S.pinv) := by
            rw [← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]
        _ = S.pinv * (S * S.pinv)ᴴ := by rw [(Matrix.isHermitian_mul_pinv S).eq]
        _ = (S.pinv * S.pinvᴴ) * S := by
            rw [Matrix.conjTranspose_mul, hSherm.eq, Matrix.mul_assoc]
    have hmul : S.pinv *ᵥ x = (S.pinv * S.pinvᴴ) *ᵥ (S *ᵥ x) := by
      rw [Matrix.mulVec_mulVec, ← hP_eq]
    rw [hmul, h, Matrix.mulVec_zero]

/-- For a nonempty finite vertex set `V` and conditionally negative definite `Γ`, the rank of
`hueslerReissPrecision Γ` equals `Fintype.card V - 1`. -/
theorem rank_hueslerReissPrecision [Nonempty V] {Γ : Matrix V V ℝ} (hΓ : Γ.IsCondNegDef) :
    (hueslerReissPrecision Γ).rank = Fintype.card V - 1 := by
  have h1_ne : (fun _ : V ↦ (1 : ℝ)) ≠ 0 := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact Function.ne_iff.mpr ⟨v₀, one_ne_zero⟩
  have hnull := (hueslerReissPrecision Γ).mulVecLin.finrank_range_add_finrank_ker
  have hker : Module.finrank ℝ (LinearMap.ker (hueslerReissPrecision Γ).mulVecLin) = 1 := by
    rw [ker_hueslerReissPrecision hΓ, finrank_span_singleton h1_ne]
  have hcard : Module.finrank ℝ (V → ℝ) = Fintype.card V := Module.finrank_fintype_fun_eq_card ℝ
  change (hueslerReissPrecision Γ).rank +
    Module.finrank ℝ (LinearMap.ker (hueslerReissPrecision Γ).mulVecLin) =
    Module.finrank ℝ (V → ℝ) at hnull
  omega

/-- Double-pseudoinverse identity `(hueslerReissPrecision Γ).pinv = Π * (-(1 / 2) • Γ) * Π`. -/
@[simp]
theorem hueslerReissPrecision_pinv_eq (Γ : Matrix V V ℝ) :
    (hueslerReissPrecision Γ).pinv =
      Matrix.centeringProj V * (-(1 / 2 : ℝ) • Γ) * Matrix.centeringProj V :=
  Matrix.pinv_pinv _

/-- Fundamental projection identity: for a conditionally negative definite variogram matrix `Γ`,
`hueslerReissPrecision Γ * (Π * (-(1 / 2) • Γ) * Π) = Π`. -/
theorem hueslerReissPrecision_mul_neg_half_eq_centeringProj {Γ : Matrix V V ℝ}
    (hΓ : Γ.IsCondNegDef) :
    hueslerReissPrecision Γ *
        (Matrix.centeringProj V * (-(1 / 2 : ℝ) • Γ) * Matrix.centeringProj V) =
      Matrix.centeringProj V := by
  have hker :
      LinearMap.ker
          (Matrix.centeringProj V * (-(1 / 2 : ℝ) • Γ) * Matrix.centeringProj V).mulVecLin =
        LinearMap.ker (Matrix.centeringProj V).mulVecLin := by
    rw [ker_centeringProj_neg_half_mul hΓ, Matrix.ker_centeringProj V]
  calc hueslerReissPrecision Γ *
        (Matrix.centeringProj V * (-(1 / 2 : ℝ) • Γ) * Matrix.centeringProj V)
      = (Matrix.centeringProj V).pinv * Matrix.centeringProj V :=
        Matrix.pinv_mul_eq_of_ker_eq hker
    _ = Matrix.centeringProj V := by
        rw [Matrix.centeringProj_pinv V, Matrix.centeringProj_mul_centeringProj V]

/-- Variogram recovery from the precision pseudoinverse: for every `i, j : V`,
`(e_i - e_j) ⬝ᵥ (hueslerReissPrecision Γ).pinv *ᵥ (e_i - e_j) = Γ i j`. -/
theorem dotProduct_sub_basis_hueslerReissPrecision_pinv {Γ : Matrix V V ℝ}
    (hΓ : Γ.IsCondNegDef) (i j : V) :
    (Pi.single i (1 : ℝ) - Pi.single j 1) ⬝ᵥ
        ((hueslerReissPrecision Γ).pinv *ᵥ (Pi.single i 1 - Pi.single j 1)) = Γ i j := by
  let d : V → ℝ := Pi.single i (1 : ℝ) - Pi.single j 1
  have hd_sum : ∑ k : V, d k = 0 := by
    simp [d, Finset.sum_sub_distrib]
  have hd_proj : Matrix.centeringProj V *ᵥ d = d :=
    (Matrix.centeringProj_mulVec_eq_self_iff d).mpr hd_sum
  have hd_quad : d ⬝ᵥ (Γ *ᵥ d) = -2 * Γ i j := by
    simp only [d, Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.col_apply, dotProduct_sub,
      sub_dotProduct, single_dotProduct, one_mul, hΓ.diag_eq_zero, hΓ.symm.apply i j]
    ring
  have hlhs :
      d ⬝ᵥ ((Matrix.centeringProj V * (-(1 / 2 : ℝ) • Γ) * Matrix.centeringProj V) *ᵥ d) =
        (Matrix.centeringProj V *ᵥ d) ⬝ᵥ
          ((-(1 / 2 : ℝ) • Γ) *ᵥ (Matrix.centeringProj V *ᵥ d)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (Matrix.isSymm_centeringProj V).eq]
  change d ⬝ᵥ ((hueslerReissPrecision Γ).pinv *ᵥ d) = Γ i j
  rw [hueslerReissPrecision_pinv_eq, hlhs, hd_proj, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, hd_quad]
  ring

/-- Every proper principal submatrix of `hueslerReissPrecision Γ` (along an injective map
`f : ι → V` whose range omits at least one vertex `v₀`) is strictly positive definite. -/
theorem posDef_submatrix_hueslerReissPrecision {ι : Type*} {Γ : Matrix V V ℝ}
    (hΓ : Γ.IsCondNegDef) {f : ι → V} (hf : Function.Injective f)
    (hproper : ∃ v₀ : V, v₀ ∉ Set.range f) :
    ((hueslerReissPrecision Γ).submatrix f f).PosDef := by
  classical
  have _ : Finite ι := Finite.of_injective f hf
  let _ := Fintype.ofFinite ι
  have hpsd : ((hueslerReissPrecision Γ).submatrix f f).PosSemidef :=
    (posSemidef_hueslerReissPrecision hΓ).submatrix f
  rw [Matrix.PosSemidef.posDef_iff_mulVec_injective hpsd]
  change Function.Injective ((hueslerReissPrecision Γ).submatrix f f).mulVecLin
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
  let y : V → ℝ := fun v ↦ ∑ a : ι, if f a = v then x a else 0
  have hy_apply : ∀ a : ι, y (f a) = x a := fun a ↦ by
    simp [y, hf.eq_iff]
  have hy_quad : y ⬝ᵥ (hueslerReissPrecision Γ *ᵥ y) =
      x ⬝ᵥ (((hueslerReissPrecision Γ).submatrix f f) *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
    calc ∑ u : V, y u * ∑ u' : V, hueslerReissPrecision Γ u u' * y u'
        = ∑ u : V, ∑ a : ι, (if f a = u then x a else 0) *
            ∑ u' : V, hueslerReissPrecision Γ u u' * y u' := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_mul]
      _ = ∑ a : ι, ∑ u : V,
            (if f a = u then x a * ∑ u' : V, hueslerReissPrecision Γ u u' * y u' else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
          split_ifs <;> simp
      _ = ∑ a : ι, x a * ∑ u' : V, hueslerReissPrecision Γ (f a) u' * y u' := by simp
      _ = ∑ a : ι, x a * ∑ b : ι, hueslerReissPrecision Γ (f a) (f b) * x b := by
          refine Finset.sum_congr rfl fun a _ ↦ congrArg (x a * ·) ?_
          calc ∑ u' : V, hueslerReissPrecision Γ (f a) u' * y u'
              = ∑ u' : V, ∑ b : ι,
                  (if f b = u' then hueslerReissPrecision Γ (f a) u' * x b else 0) := by
                refine Finset.sum_congr rfl fun u' _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ ↦ ?_
                split_ifs <;> simp
            _ = ∑ b : ι, ∑ u' : V,
                  (if f b = u' then hueslerReissPrecision Γ (f a) u' * x b else 0) :=
                Finset.sum_comm
            _ = ∑ b : ι, hueslerReissPrecision Γ (f a) (f b) * x b := by simp
  have hy_zero : y ⬝ᵥ (hueslerReissPrecision Γ *ᵥ y) = 0 := by
    rw [hy_quad, hx, dotProduct_zero]
  have hy_mul : hueslerReissPrecision Γ *ᵥ y = 0 :=
    (posSemidef_hueslerReissPrecision hΓ).dotProduct_mulVec_zero_iff.mp
      (by simpa only [star_trivial] using hy_zero)
  have hy_ker : y ∈ LinearMap.ker (hueslerReissPrecision Γ).mulVecLin := by
    simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hy_mul
  rw [ker_hueslerReissPrecision hΓ, Submodule.mem_span_singleton] at hy_ker
  obtain ⟨c, hc⟩ := hy_ker
  obtain ⟨v₀, hv₀⟩ := hproper
  have hy_v₀ : y v₀ = 0 := by
    simp [y, show ∀ a : ι, f a ≠ v₀ from fun a ha ↦ hv₀ ⟨a, ha⟩]
  have hc0 : c = 0 := by
    have hv₀' := congrFun hc v₀
    simpa [hy_v₀] using hv₀'
  ext a
  rw [← hy_apply a, ← hc, hc0]
  simp

/-- Every principal submatrix of `hueslerReissPrecision Γ` on a proper subset `s : Finset V`
(`s ≠ Finset.univ`) is strictly positive definite. -/
theorem posDef_submatrix_finset_hueslerReissPrecision {Γ : Matrix V V ℝ} (hΓ : Γ.IsCondNegDef)
    {s : Finset V} (hs : s ≠ Finset.univ) :
    ((hueslerReissPrecision Γ).submatrix (Subtype.val : s → V) Subtype.val).PosDef := by
  have hproper : ∃ v₀ : V, v₀ ∉ Set.range (Subtype.val : s → V) := by
    have hssub : s ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hs
    obtain ⟨v₀, _, hv₀⟩ := Finset.exists_of_ssubset hssub
    exact ⟨v₀, fun ⟨x, hx⟩ ↦ hv₀ (hx ▸ x.2)⟩
  exact posDef_submatrix_hueslerReissPrecision hΓ Subtype.val_injective hproper

/-- Explicit entrywise formula for the inverse of the single-vertex-deleted principal submatrix
`Θ_{-m,-m}` of `hueslerReissPrecision Γ`: for `i, j ≠ m`,
`(Θ_{-m,-m}⁻¹) i j = (1 / 2) * (Γ i m + Γ j m - Γ i j)`. -/
theorem submatrix_compl_inv_apply {Γ : Matrix V V ℝ} (hΓ : Γ.IsCondNegDef) (m : V)
    (i j : {k : V // k ≠ m}) :
    ((hueslerReissPrecision Γ).submatrix (Subtype.val : {k : V // k ≠ m} → V) Subtype.val)⁻¹ i j =
      (1 / 2 : ℝ) * (Γ i.1 m + Γ j.1 m - Γ i.1 j.1) := by
  let ι := {k : V // k ≠ m}
  let Θm : Matrix ι ι ℝ := (hueslerReissPrecision Γ).submatrix Subtype.val Subtype.val
  let M : Matrix ι ι ℝ := Matrix.of fun a b ↦ (1 / 2 : ℝ) * (Γ a.1 m + Γ b.1 m - Γ a.1 b.1)
  have hΘm_pos : Θm.PosDef :=
    posDef_submatrix_hueslerReissPrecision hΓ Subtype.val_injective ⟨m, fun ⟨k, hk⟩ ↦ k.2 hk⟩
  have hΘm_unit : IsUnit Θm.det := (Matrix.isUnit_iff_isUnit_det Θm).mp hΘm_pos.isUnit
  let S : Matrix V V ℝ := Matrix.centeringProj V * (-(1 / 2 : ℝ) • Γ) * Matrix.centeringProj V
  have hΘS : hueslerReissPrecision Γ * S = Matrix.centeringProj V :=
    hueslerReissPrecision_mul_neg_half_eq_centeringProj hΓ
  have hmul_eq_one : Θm * M = 1 := by
    ext a b
    let v : V → ℝ := Pi.single b.1 (1 : ℝ) - Pi.single m (1 : ℝ)
    have hv_sum : ∑ u : V, v u = 0 := by
      simp [v, Finset.sum_sub_distrib]
    have hv_proj : Matrix.centeringProj V *ᵥ v = v :=
      (Matrix.centeringProj_mulVec_eq_self_iff v).mpr hv_sum
    let c : ℝ := (S *ᵥ v) m
    let w : V → ℝ := fun u ↦ if h : u = m then 0 else M ⟨u, h⟩ b
    have hw_sum : S *ᵥ v = w + fun _ ↦ c := by
      ext u
      by_cases hu : u = m
      · subst hu
        simp [w, c]
      · let du : V → ℝ := Pi.single u (1 : ℝ) - Pi.single m 1
        have hdu_proj : Matrix.centeringProj V *ᵥ du = du := by
          refine (Matrix.centeringProj_mulVec_eq_self_iff du).mpr ?_
          simp [du, Finset.sum_sub_distrib]
        have hdot1 : du ⬝ᵥ (S *ᵥ v) = (S *ᵥ v) u - c := by
          simp [du, c, sub_dotProduct]
        have hdot2 : du ⬝ᵥ (S *ᵥ v) = M ⟨u, hu⟩ b := by
          have hstep : du ⬝ᵥ (S *ᵥ v) = du ⬝ᵥ ((-(1 / 2 : ℝ) • Γ) *ᵥ v) := by
            calc du ⬝ᵥ (S *ᵥ v)
                = du ⬝ᵥ (Matrix.centeringProj V *ᵥ
                    ((-(1 / 2 : ℝ) • Γ) *ᵥ (Matrix.centeringProj V *ᵥ v))) := by
                  simp only [S, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
              _ = (Matrix.centeringProj V *ᵥ du) ⬝ᵥ
                    ((-(1 / 2 : ℝ) • Γ) *ᵥ (Matrix.centeringProj V *ᵥ v)) := by
                  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
                    (Matrix.isSymm_centeringProj V).eq]
              _ = du ⬝ᵥ ((-(1 / 2 : ℝ) • Γ) *ᵥ v) := by rw [hdu_proj, hv_proj]
          rw [hstep, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
          calc -(1 / 2 : ℝ) * (du ⬝ᵥ (Γ *ᵥ v))
              = (1 / 2 : ℝ) * (Γ u m + Γ b.1 m - Γ u b.1) := by
                simp only [du, v, Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.col_apply,
                  dotProduct_sub, sub_dotProduct, single_dotProduct, one_mul, hΓ.diag_eq_zero,
                  hΓ.symm.apply b.1 m]
                ring
            _ = M ⟨u, hu⟩ b := rfl
        have hu_eq : (S *ᵥ v) u = M ⟨u, hu⟩ b + c := by linarith
        simpa [w, hu] using hu_eq
    have hΘw : hueslerReissPrecision Γ *ᵥ w = v := by
      have h1 : hueslerReissPrecision Γ *ᵥ (S *ᵥ v) = v := by
        rw [Matrix.mulVec_mulVec, hΘS, hv_proj]
      have h2 : hueslerReissPrecision Γ *ᵥ (w + fun _ ↦ c) = hueslerReissPrecision Γ *ᵥ w := by
        have hconst : hueslerReissPrecision Γ *ᵥ (fun _ : V ↦ c) = 0 := by
          have h1c : (fun _ : V ↦ c) = c • (fun _ : V ↦ (1 : ℝ)) := by ext; simp
          rw [h1c, Matrix.mulVec_smul, hueslerReissPrecision_mulVec_ones, smul_zero]
        rw [Matrix.mulVec_add, hconst, add_zero]
      rw [← h1, hw_sum, h2]
    have hrow : (Θm * M) a b = (hueslerReissPrecision Γ *ᵥ w) a.1 := by
      rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      calc ∑ k : ι, Θm a k * M k b
          = ∑ u ∈ Finset.univ.erase m, hueslerReissPrecision Γ a.1 u * w u := by
            refine Finset.sum_nbij (fun k : ι ↦ k.1)
              (fun k _ ↦ Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩)
              (fun k₁ _ k₂ _ h ↦ Subtype.ext h)
              (fun u hu ↦ ⟨⟨u, (Finset.mem_erase.mp hu).1⟩, Finset.mem_univ _, rfl⟩)
              (fun k _ ↦ ?_)
            simp [Θm, w, k.2]
        _ = ∑ u : V, hueslerReissPrecision Γ a.1 u * w u := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
            simp [w]
    rw [hrow, hΘw]
    simp only [v, Pi.sub_apply, Pi.single_apply, a.2, ↓reduceIte, sub_zero,
      Subtype.coe_inj, Matrix.one_apply]
  have hinv : Θm⁻¹ = M := by
    calc Θm⁻¹ = Θm⁻¹ * (Θm * M) := by rw [hmul_eq_one, Matrix.mul_one]
      _ = M := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul Θm hΘm_unit, Matrix.one_mul]
  change Θm⁻¹ i j = (1 / 2 : ℝ) * (Γ i.1 m + Γ j.1 m - Γ i.1 j.1)
  rw [hinv]
  rfl

/-- Conditional Gaussian covariance recovery from the single-vertex-deleted Hüsler–Reiss
precision submatrix `Θ_{-m,-m}`: for all `i, j ≠ m`,
`(e_i - e_j) ⬝ᵥ (Θ_{-m,-m}⁻¹ *ᵥ (e_i - e_j)) = Γ i j`, and for all `i ≠ m`,
`e_i ⬝ᵥ (Θ_{-m,-m}⁻¹ *ᵥ e_i) = Γ i m`. -/
theorem submatrix_compl_inv_quadratic_eq_variogram {Γ : Matrix V V ℝ} (hΓ : Γ.IsCondNegDef)
    (m : V) :
    (∀ i j : {k : V // k ≠ m},
      (Pi.single i (1 : ℝ) - Pi.single j 1) ⬝ᵥ
        (((hueslerReissPrecision Γ).submatrix (Subtype.val : {k : V // k ≠ m} → V)
          Subtype.val)⁻¹ *ᵥ (Pi.single i 1 - Pi.single j 1)) = Γ i.1 j.1) ∧
    (∀ i : {k : V // k ≠ m},
      Pi.single i (1 : ℝ) ⬝ᵥ
        (((hueslerReissPrecision Γ).submatrix (Subtype.val : {k : V // k ≠ m} → V)
          Subtype.val)⁻¹ *ᵥ Pi.single i 1) = Γ i.1 m) := by
  let ι := {k : V // k ≠ m}
  let Sm : Matrix ι ι ℝ :=
    ((hueslerReissPrecision Γ).submatrix (Subtype.val : ι → V) Subtype.val)⁻¹
  have hS : ∀ a b : ι, Sm a b = (1 / 2 : ℝ) * (Γ a.1 m + Γ b.1 m - Γ a.1 b.1) :=
    submatrix_compl_inv_apply hΓ m
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · change (Pi.single i (1 : ℝ) - Pi.single j 1) ⬝ᵥ
      (Sm *ᵥ (Pi.single i 1 - Pi.single j 1)) = Γ i.1 j.1
    simp only [Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.col_apply, dotProduct_sub,
      sub_dotProduct, single_dotProduct, one_mul, hS, hΓ.diag_eq_zero, hΓ.symm.apply j.1 i.1]
    ring
  · change Pi.single i (1 : ℝ) ⬝ᵥ (Sm *ᵥ Pi.single i 1) = Γ i.1 m
    rw [Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply]
    simp only [hS, hΓ.diag_eq_zero]
    ring

end HueslerReissTheory

/-! ### 5. Concrete Three-Vertex Path Variogram and Zero-Matrix Witnesses -/

section FinThreeWitnesses

/-- The canonical three-vertex path variogram `0 - 1 - 2` on `Fin 3` with entries
`Γ 0 1 = Γ 1 2 = 2` and `Γ 0 2 = 4`. -/
def finThreePathVariogram : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 0
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 4
    else 2

/-- Definitional unfolding of `ProbabilityTheory.finThreePathVariogram`. -/
lemma finThreePathVariogram_def :
    finThreePathVariogram =
      Matrix.of fun i j : Fin 3 ↦
        if i = j then 0
        else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 4
        else 2 := rfl

/-- Entrywise evaluation of `ProbabilityTheory.finThreePathVariogram`. -/
@[simp, grind =]
lemma finThreePathVariogram_apply (i j : Fin 3) :
    finThreePathVariogram i j =
      if i = j then 0
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 4
      else 2 := rfl

/-- `ProbabilityTheory.finThreePathVariogram` is conditionally negative definite. -/
theorem isCondNegDef_finThreePathVariogram : finThreePathVariogram.IsCondNegDef := by
  refine ⟨fun i j ↦ ?_, ?_, fun i ↦ by simp, fun v hv hsum ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have hvsum : v 0 + v 1 + v 2 = 0 := by simpa [Fin.sum_univ_three] using hsum
    have hv1 : v 1 = -(v 0 + v 2) := by linarith
    have hquad : v ⬝ᵥ (finThreePathVariogram *ᵥ v) = -4 * (v 0 ^ 2 + v 2 ^ 2) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, finThreePathVariogram_apply]
      norm_num
      rw [hv1]
      ring
    rw [hquad]
    have hpos : 0 < v 0 ^ 2 + v 2 ^ 2 := by
      by_contra hle
      have h0 : v 0 ^ 2 + v 2 ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
      have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 2)]
      have hv2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 2)]
      apply hv
      ext k
      fin_cases k <;> simp [hv0, hv1, hv2]
    linarith

/-- Explicit Hüsler–Reiss precision matrix of `ProbabilityTheory.finThreePathVariogram`, equal to
`1/2` times the graph Laplacian of the three-vertex path `0 - 1 - 2` (with `(0, 2)` zero). -/
theorem hueslerReissPrecision_finThreePathVariogram :
    hueslerReissPrecision finThreePathVariogram =
      Matrix.of fun i j : Fin 3 ↦
        if (i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = 2) then (1 / 2 : ℝ)
        else if i = 1 ∧ j = 1 then 1
        else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 0
        else -(1 / 2) := by
  let S : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.centeringProj (Fin 3) * (-(1 / 2 : ℝ) • finThreePathVariogram) *
      Matrix.centeringProj (Fin 3)
  let Θ₀ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j : Fin 3 ↦
      if (i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = 2) then (1 / 2 : ℝ)
      else if i = 1 ∧ j = 1 then 1
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 0
      else -(1 / 2)
  have hSΘ₀ : S * Θ₀ = Matrix.centeringProj (Fin 3) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, Θ₀, Matrix.mul_apply, Fin.sum_univ_three, Matrix.centeringProj_apply] <;>
      norm_num
  have hΘ₀S : Θ₀ * S = Matrix.centeringProj (Fin 3) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, Θ₀, Matrix.mul_apply, Fin.sum_univ_three, Matrix.centeringProj_apply] <;>
      norm_num
  have hproj_Θ₀ : Matrix.centeringProj (Fin 3) * Θ₀ = Θ₀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Θ₀, Matrix.mul_apply, Fin.sum_univ_three, Matrix.centeringProj_apply] <;>
      norm_num
  have hproj_S : Matrix.centeringProj (Fin 3) * S = S := by
    simp only [S, ← Matrix.mul_assoc, Matrix.centeringProj_mul_centeringProj]
  have hMP : Matrix.IsMoorePenroseInverse S Θ₀ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hSΘ₀, hproj_S]
    · rw [hΘ₀S, hproj_Θ₀]
    · rw [hSΘ₀]; exact Matrix.isHermitian_centeringProj (Fin 3)
    · rw [hΘ₀S]; exact Matrix.isHermitian_centeringProj (Fin 3)
  rw [hueslerReissPrecision_def]
  exact hMP.eq_pinv.symm

/-- Non-vacuity witness on `Fin 3`: `finThreePathVariogram` is `IsCondNegDef`, its precision
matrix has zero `(0, 2)` conditional-independence entry and `-(1 / 2)` entry at `(0, 1)`, and
its proper `2 × 2` submatrix on `{1, 2}` is strictly positive definite. -/
theorem exists_isCondNegDef_finThree_witness :
    ∃ Γ : Matrix (Fin 3) (Fin 3) ℝ,
      Γ.IsCondNegDef ∧
        (hueslerReissPrecision Γ) 0 2 = 0 ∧
        (hueslerReissPrecision Γ) 0 1 = -(1 / 2) ∧
        ((hueslerReissPrecision Γ).submatrix (Fin.succ : Fin 2 → Fin 3) Fin.succ).PosDef := by
  refine ⟨finThreePathVariogram, isCondNegDef_finThreePathVariogram, ?_, ?_, ?_⟩
  · simp [hueslerReissPrecision_finThreePathVariogram]
  · simp [hueslerReissPrecision_finThreePathVariogram]
  · exact posDef_submatrix_hueslerReissPrecision isCondNegDef_finThreePathVariogram
      (Fin.succ_injective 2) ⟨0, fun ⟨k, hk⟩ ↦ Fin.succ_ne_zero k hk⟩

/-- Negative sharpness witness: the zero matrix on `Fin 3` fails `Matrix.IsCondNegDef`. -/
theorem not_isCondNegDef_zero_finThree_witness :
    ¬ (0 : Matrix (Fin 3) (Fin 3) ℝ).IsCondNegDef := by
  intro h0
  let v : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else if i = 1 then -1 else 0
  have hv_ne : v ≠ 0 := fun h ↦ by
    have h0' := congrFun h 0
    simp [v] at h0'
  have hv_sum : ∑ i : Fin 3, v i = 0 := by
    simp [v, Fin.sum_univ_three]
  have hlt := h0.neg_quad_of_sum_zero_ne_zero hv_ne hv_sum
  simp at hlt

end FinThreeWitnesses

end ProbabilityTheory
