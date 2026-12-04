module

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Matrix.Sqrt

/-!
# $\ell_1$ Lewis Weights, Ellipsoid Comparison, and Cohen--Peng Iteration

This module develops the existence, uniqueness, basic bounds, ellipsoid equivalence, and iterative
approximation theory for $\ell_1$ Lewis weights of full-column-rank real matrices
`G : Matrix m r ℝ`.

Given `G : Matrix m r ℝ` and positive row weights `w : m → ℝ`, the weighted Gram matrix is
`lewisGramMatrix G w = ∑ j : m, (w j)⁻¹ • Matrix.vecMulVec (G j) (G j)`. A positive weight vector
`w` satisfies the $\ell_1$ Lewis weight condition `IsL1LewisWeights G w` when
`w i ^ 2 = G i ⬝ᵥ (lewisGramMatrix G w)⁻¹ *ᵥ G i` for every row `i : m`.

## Main declarations

- `Matrix.lewisGramMatrix`, `Matrix.lewisGramMatrix_def`, `Matrix.lewisGramMatrix_apply`,
  `Matrix.isSymm_lewisGramMatrix`, `Matrix.isHermitian_lewisGramMatrix`,
  `Matrix.lewisGramMatrix_eq_transpose_mul_diagonal_mul`, `Matrix.dotProduct_lewisGramMatrix`,
  `Matrix.posSemidef_lewisGramMatrix`, `Matrix.posDef_lewisGramMatrix`,
  `Matrix.lewisGramMatrix_smul`, `Matrix.lewisGramMatrix_le_of_le`,
  `Matrix.lewisGramMatrix_le_smul_of_mul_le`.
- `Matrix.IsL1LewisWeights`, `Matrix.isL1LewisWeights_def`, `Matrix.isL1LewisWeights_iff`,
  `Matrix.IsL1LewisWeights.pos`, `Matrix.IsL1LewisWeights.sq_eq`.
- `Matrix.l1LewisStep`, `Matrix.l1LewisStep_def`, `Matrix.l1LewisStep_apply`,
  `Matrix.isL1LewisWeights_iff_l1LewisStep_eq`, `Matrix.IsL1LewisWeights.l1LewisStep_eq`,
  `Matrix.l1LewisStep_pos`, `Matrix.l1LewisStep_le_of_mul_le`, `Matrix.mul_le_l1LewisStep_of_le`.
- `Matrix.existsUnique_isL1LewisWeights`: existence and uniqueness of $\ell_1$ Lewis weights for
  every full-column-rank matrix with nonzero rows via Banach's fixed-point theorem in log space.
- `Matrix.IsL1LewisWeights.sum_eq_card`, `Matrix.IsL1LewisWeights.le_one`: trace identity
  `∑ i, w i = card r` and unit upper bound `w i ≤ 1`.
- `Matrix.IsL1LewisWeights.ellipsoid_comparison`,
  `Matrix.IsL1LewisWeights.approx_ellipsoid_comparison`: exact and $\alpha$-approximate $\ell_1$
  ellipsoidal norm sandwiches `‖z‖_{M(w)} ≤ ∑ i, |G i ⬝ᵥ z| ≤ √(card r) ‖z‖_{M(w)}`.
- `Matrix.l1LewisIterate_first_update`, `Matrix.l1LewisIterate_bound`,
  `Matrix.rpow_two_inv_pow_le_of_log_le`, `Matrix.l1LewisIterate_bound_of_log_le`,
  `Matrix.l1LewisIterate_bound_const_two`: Cohen--Peng contractive iteration bounds from `w₀ = 1`.
- `Matrix.exists_isL1LewisWeights_fin_two`, `Matrix.exists_isL1LewisWeights_fin_three_two`,
  `Matrix.not_isL1LewisWeights_of_row_eq_zero`, `Matrix.not_isL1LewisWeights_zero`.
-/

public section

noncomputable section

open scoped MatrixOrder NNReal

namespace Matrix

/-! ### Weighted Gram Matrix for Lewis Weights -/

section GramMatrix

variable {m r : Type*} [Fintype m]

/-- The Lewis weighted Gram matrix `∑ j : m, (w j)⁻¹ • vecMulVec (G j) (G j)` associated with
rows of `G : Matrix m r ℝ` and row weights `w : m → ℝ`. -/
def lewisGramMatrix (G : Matrix m r ℝ) (w : m → ℝ) : Matrix r r ℝ :=
  ∑ j : m, (w j)⁻¹ • Matrix.vecMulVec (G j) (G j)

/-- Definitional expansion of `Matrix.lewisGramMatrix`. -/
theorem lewisGramMatrix_def (G : Matrix m r ℝ) (w : m → ℝ) :
    lewisGramMatrix G w = ∑ j : m, (w j)⁻¹ • Matrix.vecMulVec (G j) (G j) := by rfl

/-- Entrywise evaluation of `Matrix.lewisGramMatrix`. -/
@[simp, grind =]
theorem lewisGramMatrix_apply (G : Matrix m r ℝ) (w : m → ℝ) (a b : r) :
    lewisGramMatrix G w a b = ∑ j : m, (w j)⁻¹ * (G j a * G j b) := by
  simp [lewisGramMatrix_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Every `Matrix.lewisGramMatrix G w` is symmetric. -/
theorem isSymm_lewisGramMatrix (G : Matrix m r ℝ) (w : m → ℝ) :
    (lewisGramMatrix G w).IsSymm := by
  ext a b
  simp [Matrix.transpose_apply, mul_comm]

/-- Every `Matrix.lewisGramMatrix G w` is Hermitian over `ℝ`. -/
theorem isHermitian_lewisGramMatrix (G : Matrix m r ℝ) (w : m → ℝ) :
    (lewisGramMatrix G w).IsHermitian :=
  isSymm_lewisGramMatrix G w

/-- Factorized matrix expression `lewisGramMatrix G w = Gᵀ * diagonal (fun j ↦ (w j)⁻¹) * G`. -/
theorem lewisGramMatrix_eq_transpose_mul_diagonal_mul [DecidableEq m]
    (G : Matrix m r ℝ) (w : m → ℝ) :
    lewisGramMatrix G w = Gᵀ * diagonal (fun j ↦ (w j)⁻¹) * G := by
  ext a b
  simp only [lewisGramMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma posSemidef_vecMulVec_self (v : r → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  refine ⟨by ext a b; simp [Matrix.vecMulVec_apply, mul_comm], fun z ↦ ?_⟩
  have hsum : (z.sum fun i xi ↦ z.sum fun j xj ↦ star xi * Matrix.vecMulVec v v i j * xj) =
      (z.sum fun i xi ↦ xi * v i) ^ 2 := by
    rw [pow_two, Finsupp.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only
    rw [Finsupp.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [star_trivial, Matrix.vecMulVec_apply]
    ring
  rw [hsum]
  exact sq_nonneg _

/-- Quadratic-form expansion `z ⬝ᵥ lewisGramMatrix G w *ᵥ z = ∑ j : m, (w j)⁻¹ * (G j ⬝ᵥ z) ^ 2`.
-/
theorem dotProduct_lewisGramMatrix [Fintype r] (G : Matrix m r ℝ) (w : m → ℝ) (z : r → ℝ) :
    z ⬝ᵥ lewisGramMatrix G w *ᵥ z = ∑ j : m, (w j)⁻¹ * (G j ⬝ᵥ z) ^ 2 := by
  calc z ⬝ᵥ lewisGramMatrix G w *ᵥ z
      = ∑ a : r, z a * ∑ b : r, (∑ j : m, (w j)⁻¹ * (G j a * G j b)) * z b := by
          simp only [dotProduct, mulVec, lewisGramMatrix_apply]
    _ = ∑ a : r, ∑ b : r, ∑ j : m, (w j)⁻¹ * ((G j a * z a) * (G j b * z b)) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ a : r, ∑ j : m, ∑ b : r, (w j)⁻¹ * ((G j a * z a) * (G j b * z b)) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ j : m, ∑ a : r, ∑ b : r, (w j)⁻¹ * ((G j a * z a) * (G j b * z b)) := by
          exact Finset.sum_comm
    _ = ∑ j : m, (w j)⁻¹ * (G j ⬝ᵥ z) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [dotProduct, pow_two, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm

/-- When all weights `w j` are nonnegative, `lewisGramMatrix G w` is positive semidefinite. -/
theorem posSemidef_lewisGramMatrix (G : Matrix m r ℝ) {w : m → ℝ} (hw : ∀ j, 0 ≤ w j) :
    (lewisGramMatrix G w).PosSemidef := by
  rw [lewisGramMatrix_def]
  exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) PosSemidef.zero
    fun j _ ↦ (posSemidef_vecMulVec_self (G j)).smul (inv_nonneg.mpr (hw j))

/-- When all weights `w j` are strictly positive and `G` has trivial kernel,
`lewisGramMatrix G w` is positive definite. -/
theorem posDef_lewisGramMatrix [Fintype r] (G : Matrix m r ℝ) {w : m → ℝ} (hw : ∀ j, 0 < w j)
    (hker : LinearMap.ker G.mulVecLin = ⊥) : (lewisGramMatrix G w).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_lewisGramMatrix G w, fun z hz ↦ ?_⟩
  simp only [star_trivial, dotProduct_lewisGramMatrix]
  have hmul : G *ᵥ z ≠ 0 := by
    intro h0
    apply hz
    exact LinearMap.ker_eq_bot.mp hker (by simpa [Matrix.mulVecLin_apply] using h0)
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : m, G j₀ ⬝ᵥ z ≠ 0 := by
    by_contra! hall
    apply hmul
    ext j
    exact hall j
  have hterm : 0 < (w j₀)⁻¹ * (G j₀ ⬝ᵥ z) ^ 2 :=
    mul_pos (inv_pos.mpr (hw j₀)) (sq_pos_of_ne_zero hj₀)
  refine lt_of_lt_of_le hterm ?_
  exact Finset.single_le_sum (f := fun j ↦ (w j)⁻¹ * (G j ⬝ᵥ z) ^ 2)
    (fun j _ ↦ mul_nonneg (inv_nonneg.mpr (hw j).le) (sq_nonneg _)) (Finset.mem_univ j₀)

/-- Scalar homogeneity of `lewisGramMatrix`: scaling weights by `c` scales the Gram matrix by
`c⁻¹`. -/
theorem lewisGramMatrix_smul (G : Matrix m r ℝ) (w : m → ℝ) (c : ℝ) :
    lewisGramMatrix G (fun j ↦ c * w j) = c⁻¹ • lewisGramMatrix G w := by
  ext a b
  simp only [lewisGramMatrix_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_inv, mul_assoc]

/-- Loewner antitonicity of `lewisGramMatrix` in positive weights: `u ≤ v` implies
`lewisGramMatrix G v ≤ lewisGramMatrix G u`. -/
theorem lewisGramMatrix_le_of_le (G : Matrix m r ℝ) {u v : m → ℝ} (hu : ∀ j, 0 < u j)
    (huv : ∀ j, u j ≤ v j) : lewisGramMatrix G v ≤ lewisGramMatrix G u := by
  rw [Matrix.le_iff]
  have hdiff : lewisGramMatrix G u - lewisGramMatrix G v =
      ∑ j : m, ((u j)⁻¹ - (v j)⁻¹) • Matrix.vecMulVec (G j) (G j) := by
    simp only [lewisGramMatrix_def, ← Finset.sum_sub_distrib, sub_smul]
  rw [hdiff]
  refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) PosSemidef.zero
    fun j _ ↦ (posSemidef_vecMulVec_self (G j)).smul ?_
  exact sub_nonneg.mpr (inv_anti₀ (hu j) (huv j))

/-- Multiplicative Loewner comparison of `lewisGramMatrix`: if `u j ≤ c * v j` for `0 < c`, then
`lewisGramMatrix G v ≤ c • lewisGramMatrix G u`. -/
theorem lewisGramMatrix_le_smul_of_mul_le (G : Matrix m r ℝ) {u v : m → ℝ} {c : ℝ} (hc : 0 < c)
    (hu : ∀ j, 0 < u j) (huv : ∀ j, u j ≤ c * v j) :
    lewisGramMatrix G v ≤ c • lewisGramMatrix G u := by
  have hle : lewisGramMatrix G (fun j ↦ c * v j) ≤ lewisGramMatrix G u :=
    lewisGramMatrix_le_of_le G hu huv
  rw [lewisGramMatrix_smul] at hle
  rw [Matrix.le_iff] at hle ⊢
  have hdiff : c • lewisGramMatrix G u - lewisGramMatrix G v =
      c • (lewisGramMatrix G u - c⁻¹ • lewisGramMatrix G v) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  rw [hdiff]
  exact hle.smul hc.le

end GramMatrix

/-! ### Definition of $\ell_1$ Lewis Weights and Fixed-Point Step -/

section Defs

variable {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]

/-- A positive weight vector `w : m → ℝ` is a system of $\ell_1$ Lewis weights for
`G : Matrix m r ℝ` when `w i ^ 2 = G i ⬝ᵥ (lewisGramMatrix G w)⁻¹ *ᵥ G i` for every row `i : m`.
-/
def IsL1LewisWeights (G : Matrix m r ℝ) (w : m → ℝ) : Prop :=
  (∀ i, 0 < w i) ∧ ∀ i, w i ^ 2 = G i ⬝ᵥ (lewisGramMatrix G w)⁻¹ *ᵥ G i

/-- Definitional equality for `Matrix.IsL1LewisWeights`. -/
theorem isL1LewisWeights_def (G : Matrix m r ℝ) (w : m → ℝ) :
    IsL1LewisWeights G w =
      ((∀ i, 0 < w i) ∧ ∀ i, w i ^ 2 = G i ⬝ᵥ (lewisGramMatrix G w)⁻¹ *ᵥ G i) := by rfl

/-- Characterization of `Matrix.IsL1LewisWeights`. -/
theorem isL1LewisWeights_iff (G : Matrix m r ℝ) (w : m → ℝ) :
    IsL1LewisWeights G w ↔
      (∀ i, 0 < w i) ∧ ∀ i, w i ^ 2 = G i ⬝ᵥ (lewisGramMatrix G w)⁻¹ *ᵥ G i :=
  Iff.rfl

/-- Strict positivity of every coordinate of $\ell_1$ Lewis weights. -/
theorem IsL1LewisWeights.pos {G : Matrix m r ℝ} {w : m → ℝ} (hw : IsL1LewisWeights G w) (i : m) :
    0 < w i := hw.1 i

/-- Quadratic leverage-score identity satisfied by $\ell_1$ Lewis weights. -/
theorem IsL1LewisWeights.sq_eq {G : Matrix m r ℝ} {w : m → ℝ} (hw : IsL1LewisWeights G w)
    (i : m) : w i ^ 2 = G i ⬝ᵥ (lewisGramMatrix G w)⁻¹ *ᵥ G i := hw.2 i

/-- One step of the Cohen--Peng fixed-point operator for $\ell_1$ Lewis weights:
`l1LewisStep G w i = √(G i ⬝ᵥ (lewisGramMatrix G w)⁻¹ *ᵥ G i)`. -/
def l1LewisStep (G : Matrix m r ℝ) (w : m → ℝ) (i : m) : ℝ :=
  Real.sqrt (G i ⬝ᵥ (lewisGramMatrix G w)⁻¹ *ᵥ G i)

/-- Definitional expansion of `Matrix.l1LewisStep`. -/
theorem l1LewisStep_def (G : Matrix m r ℝ) (w : m → ℝ) :
    l1LewisStep G w = fun i ↦ Real.sqrt (G i ⬝ᵥ (lewisGramMatrix G w)⁻¹ *ᵥ G i) := by rfl

/-- Entrywise evaluation of `Matrix.l1LewisStep`. -/
@[simp, grind =]
theorem l1LewisStep_apply (G : Matrix m r ℝ) (w : m → ℝ) (i : m) :
    l1LewisStep G w i = Real.sqrt (G i ⬝ᵥ (lewisGramMatrix G w)⁻¹ *ᵥ G i) := by rfl

/-- Equivalence between `IsL1LewisWeights G w` and positive fixed points of `l1LewisStep G`. -/
theorem isL1LewisWeights_iff_l1LewisStep_eq (G : Matrix m r ℝ) (w : m → ℝ) :
    IsL1LewisWeights G w ↔ (∀ i, 0 < w i) ∧ ∀ i, l1LewisStep G w i = w i := by
  constructor
  · intro hw
    refine ⟨hw.1, fun i ↦ ?_⟩
    rw [l1LewisStep_apply, ← hw.2 i, Real.sqrt_sq (hw.1 i).le]
  · rintro ⟨hpos, heq⟩
    refine ⟨hpos, fun i ↦ ?_⟩
    have hpsd : (lewisGramMatrix G w)⁻¹.PosSemidef :=
      (posSemidef_lewisGramMatrix G fun j ↦ (hpos j).le).inv
    have hnn : 0 ≤ G i ⬝ᵥ (lewisGramMatrix G w)⁻¹ *ᵥ G i := by
      simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg (G i)
    calc w i ^ 2 = (l1LewisStep G w i) ^ 2 := by rw [heq i]
      _ = G i ⬝ᵥ (lewisGramMatrix G w)⁻¹ *ᵥ G i := by
        rw [l1LewisStep_apply, Real.sq_sqrt hnn]

/-- Every $\ell_1$ Lewis weight vector is fixed by `l1LewisStep G`. -/
theorem IsL1LewisWeights.l1LewisStep_eq {G : Matrix m r ℝ} {w : m → ℝ}
    (hw : IsL1LewisWeights G w) : l1LewisStep G w = w :=
  funext ((isL1LewisWeights_iff_l1LewisStep_eq G w).mp hw).2

/-- Strict positivity of `l1LewisStep G w i` when `G` has full column rank, `w > 0`, and
`G i ≠ 0`. -/
theorem l1LewisStep_pos {G : Matrix m r ℝ} {w : m → ℝ} (hw : ∀ j, 0 < w j)
    (hker : LinearMap.ker G.mulVecLin = ⊥) {i : m} (hi : G i ≠ 0) :
    0 < l1LewisStep G w i := by
  rw [l1LewisStep_apply]
  refine Real.sqrt_pos.mpr ?_
  have hM : (lewisGramMatrix G w).PosDef := posDef_lewisGramMatrix G hw hker
  simpa only [star_trivial] using hM.inv.dotProduct_mulVec_pos hi

private lemma inv_real_smul_matrix {n : Type*} [Fintype n] [DecidableEq n]
    (c : ℝ) (M : Matrix n n ℝ) : (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  by_cases hc : c = 0
  · simp [hc]
  · let _ : Invertible c := invertibleOfNonzero hc
    by_cases hdet : IsUnit M.det
    · rw [Matrix.inv_smul M c hdet, invOf_eq_inv]
    · have hcdet : ¬ IsUnit (c • M).det := by
        rw [Matrix.det_smul, IsUnit.mul_iff]
        exact fun h ↦ hdet h.2
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet,
        Matrix.nonsing_inv_apply_not_isUnit _ hcdet, smul_zero]

/-- Upper multiplicative monotonicity of `l1LewisStep` via Loewner antitonicity of inversion:
if `w₁ ≤ c • w₂`, then `l1LewisStep G w₁ ≤ √c • l1LewisStep G w₂`. -/
theorem l1LewisStep_le_of_mul_le {G : Matrix m r ℝ} {w₁ w₂ : m → ℝ}
    (hw₁ : ∀ j, 0 < w₁ j) (hw₂ : ∀ j, 0 < w₂ j) (hker : LinearMap.ker G.mulVecLin = ⊥)
    {c : ℝ} (hc : 0 < c) (hle : ∀ j, w₁ j ≤ c * w₂ j) (i : m) :
    l1LewisStep G w₁ i ≤ Real.sqrt c * l1LewisStep G w₂ i := by
  have hM₂ : (lewisGramMatrix G w₂).PosDef := posDef_lewisGramMatrix G hw₂ hker
  have hM₁ : (lewisGramMatrix G w₁).PosDef := posDef_lewisGramMatrix G hw₁ hker
  have hle_gram : c⁻¹ • lewisGramMatrix G w₂ ≤ lewisGramMatrix G w₁ := by
    rw [← lewisGramMatrix_smul]
    exact lewisGramMatrix_le_of_le G hw₁ hle
  have hinv : (lewisGramMatrix G w₁)⁻¹ ≤ c • (lewisGramMatrix G w₂)⁻¹ := by
    have hanti := Matrix.PosDef.antitoneOn_inv (𝕜 := ℝ) (n := r)
      (hM₂.smul (inv_pos.mpr hc)) hM₁ hle_gram
    dsimp only at hanti
    rwa [inv_real_smul_matrix, inv_inv] at hanti
  have hquad : G i ⬝ᵥ (lewisGramMatrix G w₁)⁻¹ *ᵥ G i ≤
      c * (G i ⬝ᵥ (lewisGramMatrix G w₂)⁻¹ *ᵥ G i) := by
    have hsub : 0 ≤ star (G i) ⬝ᵥ (c • (lewisGramMatrix G w₂)⁻¹ -
        (lewisGramMatrix G w₁)⁻¹) *ᵥ G i :=
      (Matrix.le_iff.mp hinv).dotProduct_mulVec_nonneg (G i)
    simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg] using hsub
  rw [l1LewisStep_apply, l1LewisStep_apply, ← Real.sqrt_mul hc.le]
  exact Real.sqrt_le_sqrt hquad

/-- Lower multiplicative monotonicity of `l1LewisStep` via Loewner antitonicity of inversion:
if `c • w₂ ≤ w₁`, then `√c • l1LewisStep G w₂ ≤ l1LewisStep G w₁`. -/
theorem mul_le_l1LewisStep_of_le {G : Matrix m r ℝ} {w₁ w₂ : m → ℝ}
    (hw₁ : ∀ j, 0 < w₁ j) (hw₂ : ∀ j, 0 < w₂ j) (hker : LinearMap.ker G.mulVecLin = ⊥)
    {c : ℝ} (hc : 0 < c) (hle : ∀ j, c * w₂ j ≤ w₁ j) (i : m) :
    Real.sqrt c * l1LewisStep G w₂ i ≤ l1LewisStep G w₁ i := by
  have hle' : ∀ j, w₂ j ≤ c⁻¹ * w₁ j := fun j ↦ by
    have h := mul_le_mul_of_nonneg_left (hle j) (inv_pos.mpr hc).le
    rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h
  have hstep := l1LewisStep_le_of_mul_le hw₂ hw₁ hker (inv_pos.mpr hc) hle' i
  have hmul := mul_le_mul_of_nonneg_left hstep (Real.sqrt_nonneg c)
  rwa [Real.sqrt_inv, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hc).ne', one_mul] at hmul

end Defs

/-! ### Existence and Uniqueness via Banach Fixed Point in Log Space -/

section ExistenceUniqueness

variable {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]

private noncomputable def l1LewisLogMap (G : Matrix m r ℝ) (u : m → ℝ) (i : m) : ℝ :=
  (1 / 2 : ℝ) * Real.log (G i ⬝ᵥ (lewisGramMatrix G (Real.exp ∘ u))⁻¹ *ᵥ G i)

private lemma quad_exp_pos (G : Matrix m r ℝ) (hker : LinearMap.ker G.mulVecLin = ⊥)
    (hrows : ∀ i, G i ≠ 0) (u : m → ℝ) (i : m) :
    0 < G i ⬝ᵥ (lewisGramMatrix G (Real.exp ∘ u))⁻¹ *ᵥ G i := by
  have hM : (lewisGramMatrix G (Real.exp ∘ u)).PosDef :=
    posDef_lewisGramMatrix G (fun j ↦ Real.exp_pos (u j)) hker
  simpa only [star_trivial] using hM.inv.dotProduct_mulVec_pos (hrows i)

private lemma contractingWith_l1LewisLogMap (G : Matrix m r ℝ)
    (hker : LinearMap.ker G.mulVecLin = ⊥) (hrows : ∀ i, G i ≠ 0) :
    ContractingWith (1 / 2 : ℝ≥0) (l1LewisLogMap G) := by
  refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ ?_⟩
  set δ : ℝ := dist u v
  have hδ : 0 ≤ δ := dist_nonneg
  change dist (l1LewisLogMap G u) (l1LewisLogMap G v) ≤ (1 / 2 : ℝ) * δ
  rw [dist_pi_le_iff (mul_nonneg (by norm_num) hδ)]
  intro i
  rw [Real.dist_eq, l1LewisLogMap, l1LewisLogMap, ← mul_sub, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  set qu : ℝ := G i ⬝ᵥ (lewisGramMatrix G (Real.exp ∘ u))⁻¹ *ᵥ G i
  set qv : ℝ := G i ⬝ᵥ (lewisGramMatrix G (Real.exp ∘ v))⁻¹ *ᵥ G i
  have hqu : 0 < qu := quad_exp_pos G hker hrows u i
  have hqv : 0 < qv := quad_exp_pos G hker hrows v i
  have hdist_comp : ∀ j : m, |u j - v j| ≤ δ := fun j ↦ by
    simpa only [Real.dist_eq] using dist_le_pi_dist u v j
  have hexp_le : ∀ j : m, Real.exp (u j) ≤ Real.exp δ * Real.exp (v j) := fun j ↦ by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hdist_comp j)).2])
  have hle_exp : ∀ j : m, Real.exp (-δ) * Real.exp (v j) ≤ Real.exp (u j) := fun j ↦ by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hdist_comp j)).1])
  have hstep_upper : l1LewisStep G (Real.exp ∘ u) i ≤
      Real.sqrt (Real.exp δ) * l1LewisStep G (Real.exp ∘ v) i :=
    l1LewisStep_le_of_mul_le (fun j ↦ Real.exp_pos _) (fun j ↦ Real.exp_pos _) hker
      (Real.exp_pos δ) hexp_le i
  have hstep_lower : Real.sqrt (Real.exp (-δ)) * l1LewisStep G (Real.exp ∘ v) i ≤
      l1LewisStep G (Real.exp ∘ u) i :=
    mul_le_l1LewisStep_of_le (fun j ↦ Real.exp_pos _) (fun j ↦ Real.exp_pos _) hker
      (Real.exp_pos (-δ)) hle_exp i
  have hsq_upper : qu ≤ Real.exp δ * qv := by
    rw [l1LewisStep_apply, l1LewisStep_apply] at hstep_upper
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hstep_upper 2
    rw [mul_pow, Real.sq_sqrt hqu.le, Real.sq_sqrt hqv.le, Real.sq_sqrt (Real.exp_pos δ).le] at hsq
    exact hsq
  have hsq_lower : Real.exp (-δ) * qv ≤ qu := by
    rw [l1LewisStep_apply, l1LewisStep_apply] at hstep_lower
    have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      hstep_lower 2
    rw [mul_pow, Real.sq_sqrt hqu.le, Real.sq_sqrt hqv.le,
      Real.sq_sqrt (Real.exp_pos (-δ)).le] at hsq
    exact hsq
  rw [abs_le]
  constructor
  · have hlog := Real.log_le_log (mul_pos (Real.exp_pos (-δ)) hqv) hsq_lower
    rw [Real.log_mul (Real.exp_pos (-δ)).ne' hqv.ne', Real.log_exp] at hlog
    linarith
  · have hlog := Real.log_le_log hqu hsq_upper
    rw [Real.log_mul (Real.exp_pos δ).ne' hqv.ne', Real.log_exp] at hlog
    linarith

private lemma isL1LewisWeights_iff_exists_fixedPt (G : Matrix m r ℝ)
    (hker : LinearMap.ker G.mulVecLin = ⊥) (hrows : ∀ i, G i ≠ 0) (w : m → ℝ) :
    IsL1LewisWeights G w ↔
      ∃ u : m → ℝ, w = Real.exp ∘ u ∧ Function.IsFixedPt (l1LewisLogMap G) u := by
  constructor
  · intro hw
    refine ⟨Real.log ∘ w, funext fun i ↦ (Real.exp_log (hw.1 i)).symm, funext fun i ↦ ?_⟩
    have hexp : Real.exp ∘ (Real.log ∘ w) = w := funext fun j ↦ Real.exp_log (hw.1 j)
    rw [l1LewisLogMap, hexp, ← hw.2 i, Function.comp_apply, Real.log_pow]
    ring
  · rintro ⟨u, rfl, hfix⟩
    refine ⟨fun i ↦ Real.exp_pos (u i), fun i ↦ ?_⟩
    have hi : l1LewisLogMap G u i = u i := congr_fun hfix i
    have h2 : Real.log (G i ⬝ᵥ (lewisGramMatrix G (Real.exp ∘ u))⁻¹ *ᵥ G i) = 2 * u i := by
      rw [l1LewisLogMap] at hi
      linarith
    have hq := quad_exp_pos G hker hrows u i
    calc (Real.exp (u i)) ^ 2 = Real.exp (2 * u i) := by rw [← Real.exp_nat_mul]; ring_nf
      _ = Real.exp (Real.log (G i ⬝ᵥ (lewisGramMatrix G (Real.exp ∘ u))⁻¹ *ᵥ G i)) := by rw [h2]
      _ = G i ⬝ᵥ (lewisGramMatrix G (Real.exp ∘ u))⁻¹ *ᵥ G i := Real.exp_log hq

/-- **Existence and uniqueness of $\ell_1$ Lewis weights**: every full-column-rank matrix `G`
with nonzero rows admits a unique positive weight vector `w : m → ℝ` satisfying
`w i ^ 2 = G i ⬝ᵥ (lewisGramMatrix G w)⁻¹ *ᵥ G i` for all `i : m`. -/
theorem existsUnique_isL1LewisWeights (G : Matrix m r ℝ)
    (hker : LinearMap.ker G.mulVecLin = ⊥) (hrows : ∀ i, G i ≠ 0) :
    ∃! w : m → ℝ, IsL1LewisWeights G w := by
  have hc : ContractingWith (1 / 2 : ℝ≥0) (l1LewisLogMap G) :=
    contractingWith_l1LewisLogMap G hker hrows
  refine ⟨Real.exp ∘ hc.fixedPoint (l1LewisLogMap G), ?_, ?_⟩
  · exact (isL1LewisWeights_iff_exists_fixedPt G hker hrows _).mpr
      ⟨hc.fixedPoint (l1LewisLogMap G), rfl, hc.fixedPoint_isFixedPt⟩
  · intro w hw
    obtain ⟨u, rfl, hfix⟩ := (isL1LewisWeights_iff_exists_fixedPt G hker hrows w).mp hw
    rw [hc.fixedPoint_unique hfix]

end ExistenceUniqueness

/-! ### Trace Sum Identity and `[0, 1]` Upper Bound -/

section SumAndUpperBound

private lemma transpose_inv_cfcSqrt {r : Type*} [Fintype r] [DecidableEq r] (M : Matrix r r ℝ) :
    ((CFC.sqrt M)⁻¹)ᵀ = (CFC.sqrt M)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq]

variable {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]

private lemma lewisGramMatrix_whitening_gram [DecidableEq m] {G : Matrix m r ℝ} {w : m → ℝ}
    (hker : LinearMap.ker G.mulVecLin = ⊥) (hw : IsL1LewisWeights G w) :
    let M := lewisGramMatrix G w
    let B : Matrix m r ℝ := diagonal (fun i ↦ (Real.sqrt (w i))⁻¹) * G * (CFC.sqrt M)⁻¹
    Bᵀ * B = 1 := by
  intro M B
  have hM : M.PosDef := posDef_lewisGramMatrix G hw.1 hker
  have hS_unit : IsUnit (CFC.sqrt M) := hM.isStrictlyPositive.isUnit_cfcSqrt M
  have hS_det : IsUnit (CFC.sqrt M).det := (Matrix.isUnit_iff_isUnit_det _).mp hS_unit
  have hSinv_symm : ((CFC.sqrt M)⁻¹)ᵀ = (CFC.sqrt M)⁻¹ := transpose_inv_cfcSqrt M
  have hD_sq : diagonal (fun i ↦ (Real.sqrt (w i))⁻¹) *
      diagonal (fun i ↦ (Real.sqrt (w i))⁻¹) = diagonal (fun i ↦ (w i)⁻¹) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    rw [← mul_inv, Real.mul_self_sqrt (hw.1 i).le]
  have hS_sq : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  let D : Matrix m m ℝ := diagonal (fun i ↦ (Real.sqrt (w i))⁻¹)
  have hB_t : Bᵀ = (CFC.sqrt M)⁻¹ * Gᵀ * D := by
    simp only [B, D, Matrix.transpose_mul, hSinv_symm, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hmid : D * D = diagonal (fun i ↦ (w i)⁻¹) := hD_sq
  calc Bᵀ * B
      = ((CFC.sqrt M)⁻¹ * Gᵀ * D) * (D * G * (CFC.sqrt M)⁻¹) := by rw [hB_t]
    _ = (CFC.sqrt M)⁻¹ * (Gᵀ * (D * D) * G) * (CFC.sqrt M)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (CFC.sqrt M)⁻¹ * M * (CFC.sqrt M)⁻¹ := by
        rw [hmid, ← lewisGramMatrix_eq_transpose_mul_diagonal_mul]
    _ = ((CFC.sqrt M)⁻¹ * CFC.sqrt M) * (CFC.sqrt M * (CFC.sqrt M)⁻¹) := by
        calc (CFC.sqrt M)⁻¹ * M * (CFC.sqrt M)⁻¹
            = (CFC.sqrt M)⁻¹ * (CFC.sqrt M * CFC.sqrt M) * (CFC.sqrt M)⁻¹ := by rw [hS_sq]
          _ = ((CFC.sqrt M)⁻¹ * CFC.sqrt M) * (CFC.sqrt M * (CFC.sqrt M)⁻¹) := by
              simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [Matrix.nonsing_inv_mul _ hS_det, Matrix.mul_nonsing_inv _ hS_det, Matrix.one_mul]

private lemma lewisGramMatrix_whitening_diag [DecidableEq m] {G : Matrix m r ℝ} {w : m → ℝ}
    (hker : LinearMap.ker G.mulVecLin = ⊥) (hw : IsL1LewisWeights G w) (i : m) :
    let M := lewisGramMatrix G w
    let B : Matrix m r ℝ := diagonal (fun j ↦ (Real.sqrt (w j))⁻¹) * G * (CFC.sqrt M)⁻¹
    (B * Bᵀ) i i = w i := by
  intro M B
  have hM : M.PosDef := posDef_lewisGramMatrix G hw.1 hker
  have hSinv_symm : ((CFC.sqrt M)⁻¹)ᵀ = (CFC.sqrt M)⁻¹ := transpose_inv_cfcSqrt M
  have hSinv_sq : (CFC.sqrt M)⁻¹ * (CFC.sqrt M)⁻¹ = M⁻¹ := by
    rw [hM.posSemidef.inv_sqrt, CFC.sqrt_mul_sqrt_self M⁻¹ hM.inv.posSemidef.nonneg]
  have hMinv_symm : (M⁻¹)ᵀ = M⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (isSymm_lewisGramMatrix G w).eq]
  have hBB : B * Bᵀ =
      diagonal (fun j ↦ (Real.sqrt (w j))⁻¹) * (G * M⁻¹ * Gᵀ) *
        diagonal (fun j ↦ (Real.sqrt (w j))⁻¹) := by
    calc B * Bᵀ
        = (diagonal (fun j ↦ (Real.sqrt (w j))⁻¹) * G * (CFC.sqrt M)⁻¹) *
            (((CFC.sqrt M)⁻¹)ᵀ * Gᵀ * (diagonal (fun j ↦ (Real.sqrt (w j))⁻¹))ᵀ) := by
          simp only [B, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = diagonal (fun j ↦ (Real.sqrt (w j))⁻¹) *
            (G * ((CFC.sqrt M)⁻¹ * (CFC.sqrt M)⁻¹) * Gᵀ) *
            diagonal (fun j ↦ (Real.sqrt (w j))⁻¹) := by
          rw [hSinv_symm, Matrix.diagonal_transpose]
          simp only [Matrix.mul_assoc]
      _ = diagonal (fun j ↦ (Real.sqrt (w j))⁻¹) * (G * M⁻¹ * Gᵀ) *
            diagonal (fun j ↦ (Real.sqrt (w j))⁻¹) := by rw [hSinv_sq]
  have hquad : (G * M⁻¹ * Gᵀ) i i = G i ⬝ᵥ M⁻¹ *ᵥ G i := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, mulVec,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Matrix.transpose_apply M⁻¹ b a, hMinv_symm]
    ring
  rw [hBB, Matrix.mul_diagonal, Matrix.diagonal_mul, hquad, ← hw.2 i]
  calc (Real.sqrt (w i))⁻¹ * w i ^ 2 * (Real.sqrt (w i))⁻¹
      = ((Real.sqrt (w i))⁻¹ * (Real.sqrt (w i))⁻¹) * w i ^ 2 := by ring
    _ = (w i)⁻¹ * (w i * w i) := by
        rw [← mul_inv, Real.mul_self_sqrt (hw.1 i).le, pow_two]
    _ = w i := by rw [← mul_assoc, inv_mul_cancel₀ (hw.1 i).ne', one_mul]

/-- The $\ell_1$ Lewis weights sum to the column rank `Fintype.card r`. -/
theorem IsL1LewisWeights.sum_eq_card {G : Matrix m r ℝ} {w : m → ℝ}
    (hker : LinearMap.ker G.mulVecLin = ⊥) (hw : IsL1LewisWeights G w) :
    ∑ i : m, w i = (Fintype.card r : ℝ) := by
  classical
  let M := lewisGramMatrix G w
  let B : Matrix m r ℝ := diagonal (fun j ↦ (Real.sqrt (w j))⁻¹) * G * (CFC.sqrt M)⁻¹
  have hdiag : ∀ i : m, w i = (B * Bᵀ) i i := fun i ↦
    (lewisGramMatrix_whitening_diag hker hw i).symm
  calc ∑ i : m, w i = ∑ i : m, (B * Bᵀ) i i := Finset.sum_congr rfl fun i _ ↦ hdiag i
    _ = (B * Bᵀ).trace := rfl
    _ = (Bᵀ * B).trace := Matrix.trace_mul_comm B Bᵀ
    _ = (1 : Matrix r r ℝ).trace := by rw [lewisGramMatrix_whitening_gram hker hw]
    _ = (Fintype.card r : ℝ) := by simp [Matrix.trace]

/-- Every $\ell_1$ Lewis weight satisfies `w i ≤ 1`. -/
theorem IsL1LewisWeights.le_one {G : Matrix m r ℝ} {w : m → ℝ}
    (hker : LinearMap.ker G.mulVecLin = ⊥) (hw : IsL1LewisWeights G w) (i : m) :
    w i ≤ 1 := by
  classical
  let M := lewisGramMatrix G w
  let B : Matrix m r ℝ := diagonal (fun j ↦ (Real.sqrt (w j))⁻¹) * G * (CFC.sqrt M)⁻¹
  let P : Matrix m m ℝ := B * Bᵀ
  have hgram : Bᵀ * B = 1 := lewisGramMatrix_whitening_gram hker hw
  have hP_symm : Pᵀ = P := by simp [P, Matrix.transpose_mul]
  have hP_idem : P * P = P := by
    calc P * P = B * (Bᵀ * B) * Bᵀ := by simp only [P, Matrix.mul_assoc]
      _ = P := by rw [hgram, Matrix.mul_one]
  have hQ_sq : (1 - P)ᴴ * (1 - P) = 1 - P := by
    have hQh : (1 - P)ᴴ = 1 - P := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
        Matrix.transpose_one, hP_symm]
    rw [hQh]
    calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hP_idem]; abel
  have hpsd : (1 - P).PosSemidef := by
    rw [← hQ_sq]
    exact Matrix.posSemidef_conjTranspose_mul_self (1 - P)
  have hdiag : 0 ≤ (1 - P) i i := by simpa using hpsd.diag_nonneg (i := i)
  have hPii : P i i = w i := lewisGramMatrix_whitening_diag hker hw i
  rw [Matrix.sub_apply, Matrix.one_apply_eq, sub_nonneg, hPii] at hdiag
  exact hdiag

end SumAndUpperBound

/-! ### Ellipsoid Comparison Theorems -/

section EllipsoidComparison

variable {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]

private lemma abs_row_dot_le_weight_mul_sqrt_gram {G : Matrix m r ℝ} {w : m → ℝ}
    (hker : LinearMap.ker G.mulVecLin = ⊥) (hw : IsL1LewisWeights G w) (i : m) (z : r → ℝ) :
    |G i ⬝ᵥ z| ≤ w i * Real.sqrt (z ⬝ᵥ lewisGramMatrix G w *ᵥ z) := by
  let M := lewisGramMatrix G w
  have hM : M.PosDef := posDef_lewisGramMatrix G hw.1 hker
  have hS_unit : IsUnit (CFC.sqrt M) := hM.isStrictlyPositive.isUnit_cfcSqrt M
  have hS_det : IsUnit (CFC.sqrt M).det := (Matrix.isUnit_iff_isUnit_det _).mp hS_unit
  have hS_symm : (CFC.sqrt M)ᵀ = CFC.sqrt M := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq
  have hSinv_symm : ((CFC.sqrt M)⁻¹)ᵀ = (CFC.sqrt M)⁻¹ := transpose_inv_cfcSqrt M
  have hSinv_sq : (CFC.sqrt M)⁻¹ * (CFC.sqrt M)⁻¹ = M⁻¹ := by
    rw [hM.posSemidef.inv_sqrt, CFC.sqrt_mul_sqrt_self M⁻¹ hM.inv.posSemidef.nonneg]
  have hS_sq : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  let u : r → ℝ := (CFC.sqrt M)⁻¹ *ᵥ G i
  let v : r → ℝ := CFC.sqrt M *ᵥ z
  have huv : u ⬝ᵥ v = G i ⬝ᵥ z := by
    calc u ⬝ᵥ v = (((CFC.sqrt M)⁻¹)ᵀ *ᵥ G i) ⬝ᵥ (CFC.sqrt M *ᵥ z) := by rw [hSinv_symm]
      _ = (G i ᵥ* (CFC.sqrt M)⁻¹) ⬝ᵥ (CFC.sqrt M *ᵥ z) := by rw [Matrix.mulVec_transpose]
      _ = G i ⬝ᵥ ((CFC.sqrt M)⁻¹ *ᵥ (CFC.sqrt M *ᵥ z)) := by rw [← Matrix.dotProduct_mulVec]
      _ = G i ⬝ᵥ (((CFC.sqrt M)⁻¹ * CFC.sqrt M) *ᵥ z) := by rw [Matrix.mulVec_mulVec]
      _ = G i ⬝ᵥ z := by rw [Matrix.nonsing_inv_mul _ hS_det, Matrix.one_mulVec]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hu2 : (∑ k : r, u k ^ 2) = w i ^ 2 := by
    calc (∑ k : r, u k ^ 2) = u ⬝ᵥ u := by simp [dotProduct, pow_two]
      _ = (((CFC.sqrt M)⁻¹)ᵀ *ᵥ G i) ⬝ᵥ ((CFC.sqrt M)⁻¹ *ᵥ G i) := by
        rw [hSinv_symm]
      _ = G i ⬝ᵥ ((CFC.sqrt M)⁻¹ * (CFC.sqrt M)⁻¹) *ᵥ G i := by
        rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = w i ^ 2 := by rw [hSinv_sq, ← hw.2 i]
  have hv2 : (∑ k : r, v k ^ 2) = z ⬝ᵥ M *ᵥ z := by
    calc (∑ k : r, v k ^ 2) = v ⬝ᵥ v := by simp [dotProduct, pow_two]
      _ = ((CFC.sqrt M)ᵀ *ᵥ z) ⬝ᵥ (CFC.sqrt M *ᵥ z) := by rw [hS_symm]
      _ = z ⬝ᵥ (CFC.sqrt M * CFC.sqrt M) *ᵥ z := by
        rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = z ⬝ᵥ M *ᵥ z := by rw [hS_sq]
  have hsq : (G i ⬝ᵥ z) ^ 2 ≤ (w i * Real.sqrt (z ⬝ᵥ M *ᵥ z)) ^ 2 := by
    have hnn : 0 ≤ z ⬝ᵥ M *ᵥ z := by
      simpa only [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg z
    rw [mul_pow, Real.sq_sqrt hnn, ← hu2, ← hv2, ← huv]
    simpa only [dotProduct] using hcs
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg (hw.1 i).le (Real.sqrt_nonneg _))] at hsqrt

/-- **Ellipsoid comparison theorem** for exact $\ell_1$ Lewis weights: for every `z : r → ℝ`,
`√(z ⬝ᵥ M(w) *ᵥ z) ≤ ∑ i, |G i ⬝ᵥ z| ≤ √(card r) * √(z ⬝ᵥ M(w) *ᵥ z)`. -/
theorem IsL1LewisWeights.ellipsoid_comparison {G : Matrix m r ℝ} {w : m → ℝ}
    (hker : LinearMap.ker G.mulVecLin = ⊥) (hw : IsL1LewisWeights G w) (z : r → ℝ) :
    Real.sqrt (z ⬝ᵥ lewisGramMatrix G w *ᵥ z) ≤ ∑ i : m, |G i ⬝ᵥ z| ∧
      ∑ i : m, |G i ⬝ᵥ z| ≤
        Real.sqrt (Fintype.card r) * Real.sqrt (z ⬝ᵥ lewisGramMatrix G w *ᵥ z) := by
  have hgram_nn : 0 ≤ z ⬝ᵥ lewisGramMatrix G w *ᵥ z := by
    simpa only [star_trivial] using
      (posSemidef_lewisGramMatrix G fun j ↦ (hw.1 j).le).dotProduct_mulVec_nonneg z
  constructor
  · by_cases hz0 : z ⬝ᵥ lewisGramMatrix G w *ᵥ z = 0
    · rw [hz0, Real.sqrt_zero]
      exact Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    · have hgram_pos : 0 < z ⬝ᵥ lewisGramMatrix G w *ᵥ z :=
        lt_of_le_of_ne hgram_nn (Ne.symm hz0)
      have hs_pos : 0 < Real.sqrt (z ⬝ᵥ lewisGramMatrix G w *ᵥ z) :=
        Real.sqrt_pos.mpr hgram_pos
      have hterm : ∀ i : m,
          (w i)⁻¹ * (G i ⬝ᵥ z) ^ 2 ≤
            Real.sqrt (z ⬝ᵥ lewisGramMatrix G w *ᵥ z) * |G i ⬝ᵥ z| := by
        intro i
        have hi := abs_row_dot_le_weight_mul_sqrt_gram hker hw i z
        have hi' : (w i)⁻¹ * |G i ⬝ᵥ z| ≤ Real.sqrt (z ⬝ᵥ lewisGramMatrix G w *ᵥ z) := by
          have := mul_le_mul_of_nonneg_left hi (inv_pos.mpr (hw.1 i)).le
          rwa [← mul_assoc, inv_mul_cancel₀ (hw.1 i).ne', one_mul] at this
        calc (w i)⁻¹ * (G i ⬝ᵥ z) ^ 2 = ((w i)⁻¹ * |G i ⬝ᵥ z|) * |G i ⬝ᵥ z| := by
              rw [← sq_abs (G i ⬝ᵥ z), pow_two, mul_assoc]
          _ ≤ Real.sqrt (z ⬝ᵥ lewisGramMatrix G w *ᵥ z) * |G i ⬝ᵥ z| :=
              mul_le_mul_of_nonneg_right hi' (abs_nonneg _)
      have hsum : z ⬝ᵥ lewisGramMatrix G w *ᵥ z ≤
          Real.sqrt (z ⬝ᵥ lewisGramMatrix G w *ᵥ z) * ∑ i : m, |G i ⬝ᵥ z| := by
        calc z ⬝ᵥ lewisGramMatrix G w *ᵥ z
            = ∑ i : m, (w i)⁻¹ * (G i ⬝ᵥ z) ^ 2 := dotProduct_lewisGramMatrix G w z
          _ ≤ ∑ i : m, Real.sqrt (z ⬝ᵥ lewisGramMatrix G w *ᵥ z) * |G i ⬝ᵥ z| :=
              Finset.sum_le_sum fun i _ ↦ hterm i
          _ = Real.sqrt (z ⬝ᵥ lewisGramMatrix G w *ᵥ z) * ∑ i : m, |G i ⬝ᵥ z| :=
              (Finset.mul_sum _ _ _).symm
      have hsq : Real.sqrt (z ⬝ᵥ lewisGramMatrix G w *ᵥ z) *
            Real.sqrt (z ⬝ᵥ lewisGramMatrix G w *ᵥ z) ≤
          Real.sqrt (z ⬝ᵥ lewisGramMatrix G w *ᵥ z) * ∑ i : m, |G i ⬝ᵥ z| := by
        rwa [Real.mul_self_sqrt hgram_nn]
      exact (mul_le_mul_iff_right₀ hs_pos).mp hsq
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : m ↦ Real.sqrt (w i)) (fun i : m ↦ Real.sqrt (w i)⁻¹ * |G i ⬝ᵥ z|)
    have hprod_eq : (∑ i : m, Real.sqrt (w i) * (Real.sqrt (w i)⁻¹ * |G i ⬝ᵥ z|)) =
        ∑ i : m, |G i ⬝ᵥ z| := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, Real.sqrt_inv, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hw.1 i)).ne', one_mul]
    have hsq1 : (∑ i : m, Real.sqrt (w i) ^ 2) = (Fintype.card r : ℝ) := by
      calc (∑ i : m, Real.sqrt (w i) ^ 2) = ∑ i : m, w i :=
            Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hw.1 i).le
        _ = (Fintype.card r : ℝ) := hw.sum_eq_card hker
    have hsq2 : (∑ i : m, (Real.sqrt (w i)⁻¹ * |G i ⬝ᵥ z|) ^ 2) =
        z ⬝ᵥ lewisGramMatrix G w *ᵥ z := by
      rw [dotProduct_lewisGramMatrix]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr (hw.1 i).le), sq_abs]
    rw [hprod_eq, hsq1, hsq2] at hcs
    have hsqrt := Real.sqrt_le_sqrt hcs
    rwa [Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ abs_nonneg _),
      Real.sqrt_mul (Nat.cast_nonneg _)] at hsqrt

/-- **Approximate ellipsoid comparison theorem**: for `α ≥ 1` and weights `wtilde` satisfying
`α⁻¹ * w i ≤ wtilde i ≤ α * w i`, the weighted $\ell_2$ norm of `lewisGramMatrix G wtilde`
approximates `‖G *ᵥ z‖₁` within factor `√α` on the left and `√(α * card r)` on the right. -/
theorem IsL1LewisWeights.approx_ellipsoid_comparison {G : Matrix m r ℝ} {w wtilde : m → ℝ}
    (hker : LinearMap.ker G.mulVecLin = ⊥) (hw : IsL1LewisWeights G w) {α : ℝ} (hα : 1 ≤ α)
    (happrox : ∀ i, α⁻¹ * w i ≤ wtilde i ∧ wtilde i ≤ α * w i) (z : r → ℝ) :
    (Real.sqrt α)⁻¹ * Real.sqrt (z ⬝ᵥ lewisGramMatrix G wtilde *ᵥ z) ≤ ∑ i : m, |G i ⬝ᵥ z| ∧
      ∑ i : m, |G i ⬝ᵥ z| ≤
        Real.sqrt (α * Fintype.card r) * Real.sqrt (z ⬝ᵥ lewisGramMatrix G wtilde *ᵥ z) := by
  have hα_pos : 0 < α := by linarith
  have hwtilde_pos : ∀ i : m, 0 < wtilde i := fun i ↦
    (mul_pos (inv_pos.mpr hα_pos) (hw.1 i)).trans_le (happrox i).1
  have hgram_upper : z ⬝ᵥ lewisGramMatrix G wtilde *ᵥ z ≤
      α * (z ⬝ᵥ lewisGramMatrix G w *ᵥ z) := by
    rw [dotProduct_lewisGramMatrix, dotProduct_lewisGramMatrix, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hinv : (wtilde i)⁻¹ ≤ α * (w i)⁻¹ := by
      have h := inv_anti₀ (mul_pos (inv_pos.mpr hα_pos) (hw.1 i)) (happrox i).1
      rwa [mul_inv, inv_inv] at h
    calc (wtilde i)⁻¹ * (G i ⬝ᵥ z) ^ 2 ≤ (α * (w i)⁻¹) * (G i ⬝ᵥ z) ^ 2 :=
          mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
      _ = α * ((w i)⁻¹ * (G i ⬝ᵥ z) ^ 2) := by ring
  have hgram_lower : z ⬝ᵥ lewisGramMatrix G w *ᵥ z ≤
      α * (z ⬝ᵥ lewisGramMatrix G wtilde *ᵥ z) := by
    rw [dotProduct_lewisGramMatrix, dotProduct_lewisGramMatrix, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hinv : (w i)⁻¹ ≤ α * (wtilde i)⁻¹ := by
      have h := inv_anti₀ (hwtilde_pos i) (happrox i).2
      rw [mul_inv] at h
      have hmul := mul_le_mul_of_nonneg_left h hα_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul] at hmul
    calc (w i)⁻¹ * (G i ⬝ᵥ z) ^ 2 ≤ (α * (wtilde i)⁻¹) * (G i ⬝ᵥ z) ^ 2 :=
          mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
      _ = α * ((wtilde i)⁻¹ * (G i ⬝ᵥ z) ^ 2) := by ring
  obtain ⟨hcmp_lo, hcmp_hi⟩ := hw.ellipsoid_comparison hker z
  constructor
  · have hsqrt_lo : Real.sqrt (z ⬝ᵥ lewisGramMatrix G wtilde *ᵥ z) ≤
        Real.sqrt α * Real.sqrt (z ⬝ᵥ lewisGramMatrix G w *ᵥ z) := by
      rw [← Real.sqrt_mul hα_pos.le]
      exact Real.sqrt_le_sqrt hgram_upper
    have h1 := hsqrt_lo.trans (mul_le_mul_of_nonneg_left hcmp_lo (Real.sqrt_nonneg α))
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr (Real.sqrt_pos.mpr hα_pos)).le
    rwa [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hα_pos).ne', one_mul] at h2
  · have hsqrt_hi : Real.sqrt (z ⬝ᵥ lewisGramMatrix G w *ᵥ z) ≤
        Real.sqrt α * Real.sqrt (z ⬝ᵥ lewisGramMatrix G wtilde *ᵥ z) := by
      rw [← Real.sqrt_mul hα_pos.le]
      exact Real.sqrt_le_sqrt hgram_lower
    have h1 :=
      hcmp_hi.trans (mul_le_mul_of_nonneg_left hsqrt_hi (Real.sqrt_nonneg (Fintype.card r)))
    rwa [← mul_assoc, mul_comm (Real.sqrt (Fintype.card r)) (Real.sqrt α),
      ← Real.sqrt_mul hα_pos.le] at h1

end EllipsoidComparison

/-! ### Cohen--Peng Contractive Iteration Guarantee -/

section CohenPengIteration

variable {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]

/-- **First Cohen--Peng update**: starting from `1 : m → ℝ`, one step of `l1LewisStep G` satisfies
`w i ≤ l1LewisStep G 1 i ≤ √(card m) * w i` against exact $\ell_1$ Lewis weights `w`. -/
theorem l1LewisIterate_first_update {G : Matrix m r ℝ} {w : m → ℝ}
    (hker : LinearMap.ker G.mulVecLin = ⊥) (hw : IsL1LewisWeights G w) (i : m) :
    w i ≤ l1LewisStep G 1 i ∧ l1LewisStep G 1 i ≤ Real.sqrt (Fintype.card m) * w i := by
  have h1pos : ∀ j : m, (0 : ℝ) < (1 : m → ℝ) j := fun _ ↦ zero_lt_one
  have hm_pos : 0 < (Fintype.card m : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
  have hM₁ : (lewisGramMatrix G (1 : m → ℝ)).PosDef := posDef_lewisGramMatrix G h1pos hker
  have hMw : (lewisGramMatrix G w).PosDef := posDef_lewisGramMatrix G hw.1 hker
  have hlow_gram : lewisGramMatrix G (1 : m → ℝ) ≤ lewisGramMatrix G w :=
    lewisGramMatrix_le_of_le G hw.1 (fun j ↦ hw.le_one hker j)
  have hup_gram : lewisGramMatrix G w ≤ (Fintype.card m : ℝ) • lewisGramMatrix G (1 : m → ℝ) := by
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(hM₁.smul hm_pos).isHermitian.sub hMw.isHermitian, fun z ↦ ?_⟩
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg]
    have hcmp := (hw.ellipsoid_comparison hker z).1
    have hsq1 : z ⬝ᵥ lewisGramMatrix G w *ᵥ z ≤ (∑ j : m, |G j ⬝ᵥ z|) ^ 2 := by
      have hnn : 0 ≤ z ⬝ᵥ lewisGramMatrix G w *ᵥ z := by
        simpa only [star_trivial] using
          (posSemidef_lewisGramMatrix G fun j ↦ (hw.1 j).le).dotProduct_mulVec_nonneg z
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hcmp 2
      rwa [Real.sq_sqrt hnn] at hsq
    have hcs : (∑ j : m, |G j ⬝ᵥ z|) ^ 2 ≤ (Fintype.card m : ℝ) * ∑ j : m, |G j ⬝ᵥ z| ^ 2 := by
      simpa only [Finset.card_univ] using
        (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : m ↦ |G j ⬝ᵥ z|))
    have hgram1 : (∑ j : m, |G j ⬝ᵥ z| ^ 2) = z ⬝ᵥ lewisGramMatrix G (1 : m → ℝ) *ᵥ z := by
      rw [dotProduct_lewisGramMatrix]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [sq_abs]
    exact hsq1.trans (hcs.trans_eq (by rw [hgram1]))
  have hinv_low : (lewisGramMatrix G w)⁻¹ ≤ (lewisGramMatrix G (1 : m → ℝ))⁻¹ :=
    Matrix.PosDef.antitoneOn_inv hM₁ hMw hlow_gram
  have hinv_up : ((Fintype.card m : ℝ) • lewisGramMatrix G (1 : m → ℝ))⁻¹ ≤
      (lewisGramMatrix G w)⁻¹ :=
    Matrix.PosDef.antitoneOn_inv hMw (hM₁.smul hm_pos) hup_gram
  rw [inv_real_smul_matrix] at hinv_up
  have hq_low : G i ⬝ᵥ (lewisGramMatrix G w)⁻¹ *ᵥ G i ≤
      G i ⬝ᵥ (lewisGramMatrix G (1 : m → ℝ))⁻¹ *ᵥ G i := by
    have hsub : 0 ≤ star (G i) ⬝ᵥ ((lewisGramMatrix G (1 : m → ℝ))⁻¹ -
        (lewisGramMatrix G w)⁻¹) *ᵥ G i :=
      (Matrix.le_iff.mp hinv_low).dotProduct_mulVec_nonneg (G i)
    simpa only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] using hsub
  have hq_up : G i ⬝ᵥ (lewisGramMatrix G (1 : m → ℝ))⁻¹ *ᵥ G i ≤
      (Fintype.card m : ℝ) * (G i ⬝ᵥ (lewisGramMatrix G w)⁻¹ *ᵥ G i) := by
    have hsub : 0 ≤ star (G i) ⬝ᵥ ((lewisGramMatrix G w)⁻¹ -
        (Fintype.card m : ℝ)⁻¹ • (lewisGramMatrix G (1 : m → ℝ))⁻¹) *ᵥ G i :=
      (Matrix.le_iff.mp hinv_up).dotProduct_mulVec_nonneg (G i)
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg] at hsub
    have hmul := mul_le_mul_of_nonneg_left hsub hm_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul] at hmul
  constructor
  · have hsqrt := Real.sqrt_le_sqrt hq_low
    rwa [← hw.2 i, Real.sqrt_sq (hw.1 i).le] at hsqrt
  · have hsqrt := Real.sqrt_le_sqrt hq_up
    rwa [← hw.2 i, Real.sqrt_mul hm_pos.le, Real.sqrt_sq (hw.1 i).le] at hsqrt

/-- **Cohen--Peng iteration bound**: for all `t ≥ 1`, the `t`-th iterate `(l1LewisStep G)^[t] 1`
satisfies `w i ≤ (l1LewisStep G)^[t] 1 i ≤ (card m : ℝ) ^ ((2⁻¹ : ℝ) ^ t) * w i`. -/
theorem l1LewisIterate_bound {G : Matrix m r ℝ} {w : m → ℝ}
    (hker : LinearMap.ker G.mulVecLin = ⊥) (hw : IsL1LewisWeights G w)
    {t : ℕ} (ht : 1 ≤ t) (i : m) :
    w i ≤ (l1LewisStep G)^[t] 1 i ∧
      (l1LewisStep G)^[t] 1 i ≤ (Fintype.card m : ℝ) ^ ((2⁻¹ : ℝ) ^ t) * w i := by
  induction t, ht using Nat.le_induction generalizing i with
  | base =>
    have h1 := l1LewisIterate_first_update hker hw i
    rw [Real.sqrt_eq_rpow, one_div] at h1
    simpa only [Function.iterate_one, pow_one] using h1
  | succ k hk ih =>
    have hpos_k : ∀ j : m, 0 < (l1LewisStep G)^[k] 1 j := fun j ↦
      (hw.1 j).trans_le (ih j).1
    have hcm_pos : 0 < (Fintype.card m : ℝ) ^ ((2⁻¹ : ℝ) ^ k) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)) _
    have hlo_step := mul_le_l1LewisStep_of_le hpos_k hw.1 hker zero_lt_one
      (fun j ↦ by simpa only [one_mul] using (ih j).1) i
    have hhi_step := l1LewisStep_le_of_mul_le hpos_k hw.1 hker hcm_pos
      (fun j ↦ (ih j).2) i
    rw [hw.l1LewisStep_eq] at hlo_step hhi_step
    rw [Real.sqrt_one, one_mul] at hlo_step
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_mul (Nat.cast_nonneg _), ← pow_succ] at hhi_step
    rw [Function.iterate_succ_apply']
    exact ⟨hlo_step, hhi_step⟩

/-- Exponential halving bound: for `θ ∈ (0, 1]` and `T ≥ 2 * Real.log (2 / θ)`,
`m ^ ((2⁻¹ : ℝ) ^ T) ≤ m ^ (θ / 2) ≤ m ^ θ` for every `m : ℕ`. -/
theorem rpow_two_inv_pow_le_of_log_le (m : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1)
    {T : ℕ} (hT : 2 * Real.log (2 / θ) ≤ T) :
    (m : ℝ) ^ ((2⁻¹ : ℝ) ^ T) ≤ (m : ℝ) ^ (θ / 2) ∧ (m : ℝ) ^ (θ / 2) ≤ (m : ℝ) ^ θ := by
  have hθ_pos : 0 < θ := hθ.1
  have h2θ : 2 ≤ 2 / θ := le_div_iff₀ hθ_pos |>.mpr (by nlinarith [hθ.2])
  have hlog_pos : 0 < Real.log (2 / θ) := Real.log_pos (by linarith)
  have h2log2 : (1 : ℝ) ≤ 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hexp_mul : Real.log (2 / θ) ≤ (T : ℝ) * Real.log 2 := by
    calc Real.log (2 / θ) = 1 * Real.log (2 / θ) := (one_mul _).symm
      _ ≤ (2 * Real.log 2) * Real.log (2 / θ) := mul_le_mul_of_nonneg_right h2log2 hlog_pos.le
      _ = (2 * Real.log (2 / θ)) * Real.log 2 := by ring
      _ ≤ (T : ℝ) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hT (Real.log_pos (by norm_num)).le
  have hpow : 2 / θ ≤ (2 : ℝ) ^ T := by
    rw [← Real.log_pow] at hexp_mul
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hexp_mul
  have hexp_le : (2⁻¹ : ℝ) ^ T ≤ θ / 2 := by
    have hinv := inv_anti₀ (by positivity : (0 : ℝ) < 2 / θ) hpow
    rwa [inv_div, ← inv_pow] at hinv
  have hhalf_le : θ / 2 ≤ θ := by linarith
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.cast_zero, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity),
      Real.zero_rpow hθ_pos.ne']
    exact ⟨le_rfl, le_rfl⟩
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact ⟨Real.rpow_le_rpow_of_exponent_le hm1 hexp_le,
      Real.rpow_le_rpow_of_exponent_le hm1 hhalf_le⟩

/-- **Logarithmic-step Cohen--Peng corollary**: for `θ ∈ (0, 1]` and `T ≥ 2 * Real.log (2 / θ)`,
`(l1LewisStep G)^[T] 1` is a multiplicative `(card m) ^ (θ / 2)` (and `(card m) ^ θ`)
approximation to `w`. -/
theorem l1LewisIterate_bound_of_log_le {G : Matrix m r ℝ} {w : m → ℝ}
    (hker : LinearMap.ker G.mulVecLin = ⊥) (hw : IsL1LewisWeights G w)
    {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) {T : ℕ} (hT : 2 * Real.log (2 / θ) ≤ T) (i : m) :
    w i ≤ (l1LewisStep G)^[T] 1 i ∧
      (l1LewisStep G)^[T] 1 i ≤ (Fintype.card m : ℝ) ^ (θ / 2) * w i ∧
      (l1LewisStep G)^[T] 1 i ≤ (Fintype.card m : ℝ) ^ θ * w i := by
  have h2θ : 2 ≤ 2 / θ := (le_div_iff₀ hθ.1).mpr (by nlinarith [hθ.2])
  have hlog_pos : 0 < Real.log (2 / θ) := Real.log_pos (by linarith)
  have hT_pos : 1 ≤ T := by
    have : (0 : ℝ) < (T : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨hlo, hhi⟩ := l1LewisIterate_bound hker hw hT_pos i
  obtain ⟨h1, h2⟩ := rpow_two_inv_pow_le_of_log_le (Fintype.card m) hθ hT
  have hw0 := (hw.1 i).le
  exact ⟨hlo, hhi.trans (mul_le_mul_of_nonneg_right h1 hw0),
    hhi.trans (mul_le_mul_of_nonneg_right (h1.trans h2) hw0)⟩

/-- **Constant-factor Cohen--Peng corollary**: when `2 ≤ Fintype.card m`, taking
`θ = Real.log 2 / Real.log (Fintype.card m)` and `T ≥ 2 * Real.log (2 / θ)` yields a constant
`√2` (hence `2`) approximation to the exact $\ell_1$ Lewis weights. -/
theorem l1LewisIterate_bound_const_two {G : Matrix m r ℝ} {w : m → ℝ}
    (hker : LinearMap.ker G.mulVecLin = ⊥) (hw : IsL1LewisWeights G w)
    (hm : 2 ≤ Fintype.card m)
    {T : ℕ} (hT : 2 * Real.log (2 / (Real.log 2 / Real.log (Fintype.card m))) ≤ T) (i : m) :
    w i ≤ (l1LewisStep G)^[T] 1 i ∧
      (l1LewisStep G)^[T] 1 i ≤ Real.sqrt 2 * w i ∧
      (l1LewisStep G)^[T] 1 i ≤ 2 * w i := by
  have hm2 : (2 : ℝ) ≤ (Fintype.card m : ℝ) := by exact_mod_cast hm
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogm : Real.log 2 ≤ Real.log (Fintype.card m) := Real.log_le_log (by norm_num) hm2
  have hlogm_pos : 0 < Real.log (Fintype.card m) := hlog2.trans_le hlogm
  set θ : ℝ := Real.log 2 / Real.log (Fintype.card m)
  have hθ : θ ∈ Set.Ioc (0 : ℝ) 1 := ⟨div_pos hlog2 hlogm_pos, div_le_one_of_le₀ hlogm hlogm_pos.le⟩
  obtain ⟨hlo, hhi, _⟩ := l1LewisIterate_bound_of_log_le hker hw hθ hT i
  have hm_pow : (Fintype.card m : ℝ) ^ (θ / 2) = Real.sqrt 2 := by
    have hm_pos : (0 : ℝ) < (Fintype.card m : ℝ) := by linarith
    rw [Real.rpow_def_of_pos hm_pos, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num)]
    congr 1
    simp only [θ]
    field_simp
  rw [hm_pow] at hhi
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    have hsq : Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at hsq
  exact ⟨hlo, hhi, hhi.trans (mul_le_mul_of_nonneg_right hsqrt2 (hw.1 i).le)⟩

end CohenPengIteration

/-! ### Positive and Negative Witnesses -/

section Witnesses

/-- Non-diagonal `2 × 2` positive witness for `Matrix.IsL1LewisWeights`:
`G = !![1, 1; 0, 1]` has trivial kernel, nonzero rows, and Lewis weights `w = ![1, 1]`. -/
theorem exists_isL1LewisWeights_fin_two :
    ∃ (G : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → ℝ),
      LinearMap.ker G.mulVecLin = ⊥ ∧ (∀ i, G i ≠ 0) ∧ IsL1LewisWeights G w := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  let w : Fin 2 → ℝ := fun _ ↦ 1
  have hker : LinearMap.ker G.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro z hz
    have h0 := congr_fun hz 0
    have h1 := congr_fun hz 1
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, G,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul,
      zero_add, Pi.zero_apply] at h0 h1
    ext i
    fin_cases i
    · dsimp; linarith
    · exact h1
  have hrows : ∀ i, G i ≠ 0 := by
    intro i hi
    fin_cases i
    · have h0 := congr_fun hi 0
      simp [G] at h0
    · have h1 := congr_fun hi 1
      simp [G] at h1
  let M : Matrix (Fin 2) (Fin 2) ℝ := lewisGramMatrix G w
  let Minv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -1], ![-1, 1]]
  have hMinv : M⁻¹ = Minv := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Minv, G, w, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  refine ⟨G, w, hker, hrows, fun _ ↦ zero_lt_one, fun i ↦ ?_⟩
  rw [hMinv]
  fin_cases i
  · simp [w, Minv, G, dotProduct, mulVec, Fin.sum_univ_two]; norm_num
  · simp [w, Minv, G, dotProduct, mulVec, Fin.sum_univ_two]

/-- Non-square `3 × 2` positive witness for `Matrix.IsL1LewisWeights` with strictly sub-unit
weights `w = ![1 / 2, 1 / 2, 1]`. -/
theorem exists_isL1LewisWeights_fin_three_two :
    ∃ (G : Matrix (Fin 3) (Fin 2) ℝ) (w : Fin 3 → ℝ),
      LinearMap.ker G.mulVecLin = ⊥ ∧ (∀ i, G i ≠ 0) ∧
        IsL1LewisWeights G w ∧ ∃ i, w i < 1 := by
  let G : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 0], ![0, 1]]
  let w : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1]
  have hker : LinearMap.ker G.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro z hz
    have h0 := congr_fun hz 0
    have h2 := congr_fun hz 2
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, G,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      one_mul, zero_mul, add_zero, zero_add, Pi.zero_apply] at h0 h2
    ext i
    fin_cases i <;> assumption
  have hrows : ∀ i, G i ≠ 0 := by
    intro i hi
    fin_cases i
    · have h0 := congr_fun hi 0; simp [G] at h0
    · have h0 := congr_fun hi 0; simp [G] at h0
    · have h1 := congr_fun hi 1; simp [G] at h1
  have hpos : ∀ i, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  let M : Matrix (Fin 2) (Fin 2) ℝ := lewisGramMatrix G w
  let Minv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 4, 0], ![0, 1]]
  have hMinv : M⁻¹ = Minv := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Minv, G, w, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
    · norm_num
  refine ⟨G, w, hker, hrows, ⟨hpos, fun i ↦ ?_⟩, ⟨0, by norm_num [w]⟩⟩
  rw [hMinv]
  fin_cases i
  · simp [w, Minv, G, dotProduct, mulVec, Fin.sum_univ_two]; norm_num
  · simp [w, Minv, G, dotProduct, mulVec, Fin.sum_univ_two]; norm_num
  · simp [w, Minv, G, dotProduct, mulVec, Fin.sum_univ_two]

/-- A matrix with a zero row cannot admit $\ell_1$ Lewis weights. -/
theorem not_isL1LewisWeights_of_row_eq_zero {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq r] {G : Matrix m r ℝ} {i : m} (hi : G i = 0) (w : m → ℝ) :
    ¬ IsL1LewisWeights G w := by
  intro hw
  have hsq := hw.2 i
  rw [hi, zero_dotProduct] at hsq
  have h0 : w i = 0 := sq_eq_zero_iff.mp hsq
  exact (hw.1 i).ne' h0

/-- On a nonempty row index set, the zero matrix admits no $\ell_1$ Lewis weights. -/
theorem not_isL1LewisWeights_zero {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    [Nonempty m] (w : m → ℝ) : ¬ IsL1LewisWeights (0 : Matrix m r ℝ) w :=
  let ⟨i⟩ := ‹Nonempty m›
  not_isL1LewisWeights_of_row_eq_zero (i := i) rfl w

end Witnesses

end Matrix
