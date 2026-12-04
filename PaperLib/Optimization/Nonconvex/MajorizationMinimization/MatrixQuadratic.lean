/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Nonconvex.MajorizationMinimization.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker

/-!
# Majorization–Minimization Criteria and Quadratic Surrogate Minimization

This module extends the bivariate majorization–minimization framework
`PaperLib.Optimization.IsMajorizerOn`
(`PaperLib.Optimization.Nonconvex.MajorizationMinimization.Basic`) with:

1. **Single-anchor majorization bridge and second-order ray majorization criteria**:
   `PaperLib.Optimization.IsMajorizerAt` (bridged to
   `PaperLib.Optimization.IsMajorizerOn` via
   `PaperLib.Optimization.isMajorizerOn_univ_iff_forall_isMajorizerAt`),
   `PaperLib.Optimization.IsMajorizerOn.add_const`,
   `PaperLib.Optimization.IsMajorizerOn.strict_descent_of_unique_min`,
   `PaperLib.Optimization.le_of_second_deriv_nonneg`,
   `PaperLib.Optimization.isMajorizerOn_univ_of_ray_second_deriv_nonneg`, and
   `PaperLib.Optimization.isMajorizerAt_of_ray_second_deriv_nonneg`.
2. **Positive definiteness of regularized weighted Gramians and Kronecker lifts**:
   `PaperLib.Matrix.PosSemidef.weighted_gram`,
   `PaperLib.Matrix.PosSemidef.add_smul_diagonal_posDef`,
   `PaperLib.Matrix.PosDef.weighted_gram_add_smul_diagonal`,
   `PaperLib.Matrix.PosDef.gram_add_smul_diagonal`,
   `PaperLib.Matrix.PosSemidef.kronecker_one_left`, and
   `PaperLib.Matrix.PosDef.kronecker_one_left`.
3. **Closed-form unique global minimization of strictly convex vector and matrix quadratics**:
   `PaperLib.Matrix.quadObj`, `PaperLib.Matrix.PosDef.quadObj_sub_min`,
   `PaperLib.Matrix.PosDef.quadObj_min_le`, `PaperLib.Matrix.PosDef.quadObj_min_lt_of_ne`,
   `PaperLib.Matrix.PosDef.quadObj_isMinOn_iff`, `PaperLib.Matrix.matrixQuadTaylor`,
   `PaperLib.Matrix.trace_mul_mul_transpose_eq_sum_dotProduct`,
   `PaperLib.Matrix.trace_mul_mul_transpose_eq_dotProduct_kronecker`,
   `PaperLib.Matrix.PosDef.trace_mul_mul_transpose_nonneg`,
   `PaperLib.Matrix.PosDef.trace_mul_mul_transpose_pos_of_ne_zero`,
   `PaperLib.Matrix.PosDef.matrixQuadTaylor_sub_min`,
   `PaperLib.Matrix.PosDef.matrixQuadTaylor_min_le`,
   `PaperLib.Matrix.PosDef.matrixQuadTaylor_min_lt_of_ne`, and
   `PaperLib.Matrix.PosDef.matrixQuadTaylor_isMinOn_iff`.
4. **Unregularized sharpness counterexample**:
   `PaperLib.Matrix.not_posDef_rankOne_gram_fin2`.

## Main declarations

* `PaperLib.Optimization.IsMajorizerAt`, `PaperLib.Optimization.isMajorizerAt_def`,
  `PaperLib.Optimization.isMajorizerAt_iff`,
  `PaperLib.Optimization.isMajorizerOn_univ_iff_forall_isMajorizerAt`,
  `PaperLib.Optimization.IsMajorizerOn.isMajorizerAt_of_univ`,
  `PaperLib.Optimization.IsMajorizerOn.add_const`,
  `PaperLib.Optimization.IsMajorizerOn.strict_descent_of_unique_min`,
  `PaperLib.Optimization.IsMajorizerAt.descent_of_isMinOn`,
  `PaperLib.Optimization.IsMajorizerAt.strict_descent_of_unique_min`.
* `PaperLib.Optimization.le_of_second_deriv_nonneg`,
  `PaperLib.Optimization.isMajorizerOn_univ_of_ray_second_deriv_nonneg`,
  `PaperLib.Optimization.isMajorizerAt_of_ray_second_deriv_nonneg`.
* `PaperLib.Matrix.PosSemidef.weighted_gram`,
  `PaperLib.Matrix.PosSemidef.add_smul_diagonal_posDef`,
  `PaperLib.Matrix.PosDef.weighted_gram_add_smul_diagonal`,
  `PaperLib.Matrix.PosDef.gram_add_smul_diagonal`,
  `PaperLib.Matrix.PosSemidef.kronecker_one_left`,
  `PaperLib.Matrix.PosDef.kronecker_one_left`.
* `PaperLib.Matrix.quadObj`, `PaperLib.Matrix.PosDef.quadObj_sub_min`,
  `PaperLib.Matrix.PosDef.quadObj_min_le`, `PaperLib.Matrix.PosDef.quadObj_min_lt_of_ne`,
  `PaperLib.Matrix.PosDef.quadObj_isMinOn_iff`.
* `PaperLib.Matrix.matrixQuadTaylor`,
  `PaperLib.Matrix.trace_mul_mul_transpose_eq_sum_dotProduct`,
  `PaperLib.Matrix.trace_mul_mul_transpose_eq_dotProduct_kronecker`,
  `PaperLib.Matrix.PosDef.trace_mul_mul_transpose_nonneg`,
  `PaperLib.Matrix.PosDef.trace_mul_mul_transpose_pos_of_ne_zero`,
  `PaperLib.Matrix.PosDef.matrixQuadTaylor_sub_min`,
  `PaperLib.Matrix.PosDef.matrixQuadTaylor_min_le`,
  `PaperLib.Matrix.PosDef.matrixQuadTaylor_min_lt_of_ne`,
  `PaperLib.Matrix.PosDef.matrixQuadTaylor_isMinOn_iff`.
* `PaperLib.Matrix.not_posDef_rankOne_gram_fin2`.
-/

public section

open scoped Kronecker Matrix

/-! ### Section 1: Single-Anchor Majorization Bridge and Second-Order Ray Criteria -/

namespace PaperLib.Optimization

section MajorizerBridge

variable {α : Type*}

/-- A univariate surrogate `g : α → ℝ` majorizes `f : α → ℝ` at a single anchor `x₀ : α` if
`g x₀ = f x₀` and `f x ≤ g x` for all `x : α`. -/
def IsMajorizerAt (f g : α → ℝ) (x₀ : α) : Prop :=
  g x₀ = f x₀ ∧ ∀ x, f x ≤ g x

/-- Definitional unfolding of `PaperLib.Optimization.IsMajorizerAt`. -/
theorem isMajorizerAt_def (f g : α → ℝ) (x₀ : α) :
    IsMajorizerAt f g x₀ = (g x₀ = f x₀ ∧ ∀ x, f x ≤ g x) := by
  rfl

/-- Characterization of `PaperLib.Optimization.IsMajorizerAt`. -/
theorem isMajorizerAt_iff (f g : α → ℝ) (x₀ : α) :
    IsMajorizerAt f g x₀ ↔ g x₀ = f x₀ ∧ ∀ x, f x ≤ g x := by
  rfl

/-- Global bivariate majorization `PaperLib.Optimization.IsMajorizerOn f g Set.univ` holds if and
only if `fun x ↦ g x x₀` majorizes `f` at every anchor `x₀ : α`. -/
theorem isMajorizerOn_univ_iff_forall_isMajorizerAt {f : α → ℝ} {g : α → α → ℝ} :
    IsMajorizerOn f g Set.univ ↔ ∀ x₀, IsMajorizerAt f (fun x ↦ g x x₀) x₀ := by
  simp [isMajorizerOn_iff, IsMajorizerAt]

/-- Extracting a single-anchor majorizer at `x₀` from a global majorizer on `Set.univ`. -/
theorem IsMajorizerOn.isMajorizerAt_of_univ {f : α → ℝ} {g : α → α → ℝ}
    (hg : IsMajorizerOn f g Set.univ) (x₀ : α) :
    IsMajorizerAt f (fun x ↦ g x x₀) x₀ :=
  isMajorizerOn_univ_iff_forall_isMajorizerAt.mp hg x₀

/-- Adding the same constant `c` to both objective and surrogate preserves `IsMajorizerOn`. -/
theorem IsMajorizerOn.add_const {f : α → ℝ} {g : α → α → ℝ} {s : Set α}
    (hg : IsMajorizerOn f g s) (c : ℝ) :
    IsMajorizerOn (fun x ↦ f x + c) (fun x y ↦ g x y + c) s :=
  isMajorizerOn_iff.mpr fun _x hx ↦
    ⟨congrArg (· + c) (hg.diag_eq hx), fun _y hy ↦ add_le_add_left (hg.le_surrogate hx hy) c⟩

/-- Strictly minimizing `y ↦ g y x₀` on `s` at a new point `x₁ ≠ x₀` yields strict objective
descent `f x₁ < f x₀`. -/
theorem IsMajorizerOn.strict_descent_of_unique_min {f : α → ℝ} {g : α → α → ℝ} {s : Set α}
    (hg : IsMajorizerOn f g s) {x₀ x₁ : α} (hx₀ : x₀ ∈ s) (hx₁ : x₁ ∈ s)
    (hmin : ∀ x ∈ s, x ≠ x₁ → g x₁ x₀ < g x x₀) (hne : x₁ ≠ x₀) :
    f x₁ < f x₀ :=
  hg.lt_of_lt hx₀ hx₁ (hmin x₀ hx₀ hne.symm)

namespace IsMajorizerAt

/-- Minimizing a single-anchor majorizer `g` over `Set.univ` produces `f x₁ ≤ f x₀`. -/
theorem descent_of_isMinOn {f g : α → ℝ} {x₀ x₁ : α} (h : IsMajorizerAt f g x₀)
    (hmin : IsMinOn g Set.univ x₁) : f x₁ ≤ f x₀ :=
  (h.2 x₁).trans ((hmin (Set.mem_univ x₀)).trans_eq h.1)

/-- Strictly minimizing a single-anchor majorizer `g` at a new point `x₁ ≠ x₀` yields strict
objective descent `f x₁ < f x₀`. -/
theorem strict_descent_of_unique_min {f g : α → ℝ} {x₀ x₁ : α} (h : IsMajorizerAt f g x₀)
    (hmin : ∀ x, x ≠ x₁ → g x₁ < g x) (hne : x₁ ≠ x₀) : f x₁ < f x₀ :=
  (h.2 x₁).trans_lt ((hmin x₀ hne.symm).trans_eq h.1)

end IsMajorizerAt

end MajorizerBridge

section SecondOrderRay

/-- Second-order nonnegativity on `[0, 1]`: if `φ 0 = 0`, `φ' 0 = 0`, `φ` and `φ'` are
differentiable on `[0, 1]` with derivatives `φ'` and `φ''`, and `0 ≤ φ''` on `[0, 1]`, then
`0 ≤ φ 1`. -/
theorem le_of_second_deriv_nonneg {φ φ' φ'' : ℝ → ℝ} (h0 : φ 0 = 0) (h'0 : φ' 0 = 0)
    (hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t)
    (h'' : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ φ'' t) :
    0 ≤ φ 1 := by
  have hsub : interior (Set.Icc (0 : ℝ) 1) ⊆ Set.Icc (0 : ℝ) 1 := interior_subset
  have hφ'_mono : MonotoneOn φ' (Set.Icc (0 : ℝ) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hφ' t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hφ' t (hsub ht)).hasDerivWithinAt)
      (fun t ht ↦ h'' t (hsub ht))
  have hφ'_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ φ' t := fun t ht ↦ by
    rw [← h'0]
    exact hφ'_mono (Set.left_mem_Icc.mpr zero_le_one) ht ht.1
  have hφ_mono : MonotoneOn φ (Set.Icc (0 : ℝ) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hφ t (hsub ht)).hasDerivWithinAt)
      (fun t ht ↦ hφ'_nonneg t (hsub ht))
  rw [← h0]
  exact hφ_mono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one

/-- Second-order ray criterion for single-anchor majorization on a real vector space `E`: if
`g x₀ = f x₀` and along every ray `t ↦ x₀ + t • (x - x₀)` (`t ∈ [0, 1]`) the gap `g - f` has
vanishing first derivative at `0` and nonnegative second derivative on `[0, 1]`, then
`IsMajorizerAt f g x₀`. -/
theorem isMajorizerAt_of_ray_second_deriv_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f g : E → ℝ} {x₀ : E} (h0 : g x₀ = f x₀)
    (hray : ∀ x : E, ∃ φ' φ'' : ℝ → ℝ,
      φ' 0 = 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ g (x₀ + s • (x - x₀)) - f (x₀ + s • (x - x₀))) (φ' t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ φ'' t)) :
    IsMajorizerAt f g x₀ := by
  refine ⟨h0, fun x ↦ ?_⟩
  obtain ⟨φ', φ'', h'0, hφ, hφ', h''⟩ := hray x
  have hφ0 : g (x₀ + (0 : ℝ) • (x - x₀)) - f (x₀ + (0 : ℝ) • (x - x₀)) = 0 := by
    simp [h0]
  have h1 := le_of_second_deriv_nonneg hφ0 h'0 hφ hφ' h''
  simp only [one_smul, add_sub_cancel, sub_nonneg] at h1
  exact h1

/-- Second-order ray criterion for global bivariate majorization
`PaperLib.Optimization.IsMajorizerOn f g Set.univ` on a real vector space `E`. -/
theorem isMajorizerOn_univ_of_ray_second_deriv_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} {g : E → E → ℝ} (h0 : ∀ x₀ : E, g x₀ x₀ = f x₀)
    (hray : ∀ x₀ x : E, ∃ φ' φ'' : ℝ → ℝ,
      φ' 0 = 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ g (x₀ + s • (x - x₀)) x₀ - f (x₀ + s • (x - x₀))) (φ' t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ φ'' t)) :
    IsMajorizerOn f g Set.univ :=
  isMajorizerOn_univ_iff_forall_isMajorizerAt.mpr fun x₀ ↦
    isMajorizerAt_of_ray_second_deriv_nonneg (h0 x₀) (hray x₀)

end SecondOrderRay

end PaperLib.Optimization

/-! ### Section 2: Regularized Weighted Gramians and Kronecker Lifts -/

open Matrix

namespace PaperLib.Matrix

section GramPosDef

variable {m n : Type*}

/-- A weighted real Gram matrix `Aᵀ * diagonal w * A` with nonnegative weights `w` is positive
semidefinite. -/
theorem PosSemidef.weighted_gram [Fintype m] [DecidableEq m] (A : Matrix m n ℝ) (w : m → ℝ)
    (hw : ∀ i, 0 ≤ w i) : (Aᵀ * Matrix.diagonal w * A).PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · have hd : (Matrix.diagonal w).IsHermitian := (Matrix.PosSemidef.diagonal hw).isHermitian
    simpa [conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_mul A hd
  · have hsum :
        (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (Aᵀ * Matrix.diagonal w * A) i j * xj) =
          ∑ k : m, w k * (x.sum fun i xi ↦ xi * A k i) ^ 2 := by
      have hentry (i j : n) :
          (Aᵀ * Matrix.diagonal w * A) i j = ∑ k : m, A k i * w k * A k j := by
        rw [Matrix.mul_apply]
        simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
      simp only [hentry, star_trivial, Finsupp.sum]
      calc ∑ i ∈ x.support, ∑ j ∈ x.support, x i * (∑ k : m, A k i * w k * A k j) * x j
          = ∑ i ∈ x.support, ∑ j ∈ x.support, ∑ k : m, w k * ((x i * A k i) * (x j * A k j)) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ i ∈ x.support, ∑ k : m, ∑ j ∈ x.support, w k * ((x i * A k i) * (x j * A k j)) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ k : m, ∑ i ∈ x.support, ∑ j ∈ x.support, w k * ((x i * A k i) * (x j * A k j)) :=
            Finset.sum_comm
        _ = ∑ k : m, w k * (∑ i ∈ x.support, x i * A k i) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
    rw [hsum]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) (sq_nonneg _)

/-- Adding a positively scaled positive diagonal matrix to a positive semidefinite real matrix
produces a positive definite matrix. -/
theorem PosSemidef.add_smul_diagonal_posDef [DecidableEq n] {V : Matrix n n ℝ} (hV : V.PosSemidef)
    {μ : ℝ} (hμ : 0 < μ) {d : n → ℝ} (hd : ∀ j, 0 < d j) :
    (V + μ • Matrix.diagonal d).PosDef :=
  Matrix.PosDef.posSemidef_add hV ((Matrix.PosDef.diagonal hd).smul hμ)

/-- A nonnegative-weighted real Gram matrix regularized by a positively scaled positive diagonal
matrix is positive definite. -/
theorem PosDef.weighted_gram_add_smul_diagonal [Fintype m] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (w : m → ℝ) (hw : ∀ i, 0 ≤ w i)
    {μ : ℝ} (hμ : 0 < μ) {d : n → ℝ} (hd : ∀ j, 0 < d j) :
    (Aᵀ * Matrix.diagonal w * A + μ • Matrix.diagonal d).PosDef :=
  PosSemidef.add_smul_diagonal_posDef (PosSemidef.weighted_gram A w hw) hμ hd

/-- A real Gram matrix `Aᵀ * A` regularized by a positively scaled positive diagonal matrix is
positive definite. -/
theorem PosDef.gram_add_smul_diagonal [Fintype m] [DecidableEq n] (A : Matrix m n ℝ)
    {μ : ℝ} (hμ : 0 < μ) {d : n → ℝ} (hd : ∀ j, 0 < d j) :
    (Aᵀ * A + μ • Matrix.diagonal d).PosDef := by
  classical
  have hgram : (Aᵀ * A).PosSemidef := by
    have h1 := PosSemidef.weighted_gram A (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
    simpa [Matrix.diagonal_one] using h1
  exact PosSemidef.add_smul_diagonal_posDef hgram hμ hd

/-- The block-diagonal Kronecker lift `1 ⊗ₖ M` of a positive semidefinite real matrix `M` is
positive semidefinite. -/
theorem PosSemidef.kronecker_one_left [DecidableEq m] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) : ((1 : Matrix m m ℝ) ⊗ₖ M).PosSemidef := by
  classical
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.one_kronecker, Matrix.isHermitian_reindex_iff,
      Matrix.isHermitian_blockDiagonal_iff]
    exact fun _ ↦ hM.isHermitian
  · rw [Matrix.finsupp_sum_one_kronecker]
    exact Finsupp.sum_nonneg fun _ _ ↦ hM.2 _

/-- The block-diagonal Kronecker lift `1 ⊗ₖ M` of a positive definite real matrix `M` is positive
definite. -/
theorem PosDef.kronecker_one_left [DecidableEq m] {M : Matrix n n ℝ}
    (hM : M.PosDef) : ((1 : Matrix m m ℝ) ⊗ₖ M).PosDef :=
  hM.one_kronecker

end GramPosDef

/-! ### Section 3: Unique Global Minimization of Vector and Matrix Quadratics -/

section VectorQuadratic

variable {n : Type*}

private lemma isSymm_of_posDef {H : Matrix n n ℝ} (hH : H.PosDef) : Hᵀ = H := by
  simpa [conjTranspose_eq_transpose_of_trivial] using hH.isHermitian.eq

variable [Fintype n]

/-- Vector quadratic objective `q(x) = q₀ + x ⬝ᵥ b + (1 / 2) * (x ⬝ᵥ H *ᵥ x)`. -/
noncomputable def quadObj (H : Matrix n n ℝ) (b : n → ℝ) (q₀ : ℝ) (x : n → ℝ) : ℝ :=
  q₀ + x ⬝ᵥ b + (1 / 2 : ℝ) * (x ⬝ᵥ H.mulVec x)

/-- Definitional unfolding of `PaperLib.Matrix.quadObj`. -/
theorem quadObj_def (H : Matrix n n ℝ) (b : n → ℝ) (q₀ : ℝ) :
    quadObj H b q₀ = fun x ↦ q₀ + x ⬝ᵥ b + (1 / 2 : ℝ) * (x ⬝ᵥ H.mulVec x) := by
  rfl

/-- Pointwise evaluation of `PaperLib.Matrix.quadObj`. -/
@[simp, grind =]
theorem quadObj_apply (H : Matrix n n ℝ) (b : n → ℝ) (q₀ : ℝ) (x : n → ℝ) :
    quadObj H b q₀ x = q₀ + x ⬝ᵥ b + (1 / 2 : ℝ) * (x ⬝ᵥ H.mulVec x) := by
  rfl

private lemma dotProduct_mulVec_symm {H : Matrix n n ℝ} (hH : Hᵀ = H) (u v : n → ℝ) :
    u ⬝ᵥ H.mulVec v = v ⬝ᵥ H.mulVec u := by
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hH, dotProduct_comm]

/-- Exact completion of the square for `PaperLib.Matrix.quadObj` around the unique minimizer
`-(H⁻¹ *ᵥ b)` when `H` is positive definite. -/
theorem PosDef.quadObj_sub_min [DecidableEq n] {H : Matrix n n ℝ} (hH : H.PosDef)
    (b : n → ℝ) (q₀ : ℝ) (x : n → ℝ) :
    quadObj H b q₀ x - quadObj H b q₀ (-(H⁻¹.mulVec b)) =
      (1 / 2 : ℝ) * ((x + H⁻¹.mulVec b) ⬝ᵥ H.mulVec (x + H⁻¹.mulVec b)) := by
  have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
  have hsymm : Hᵀ = H := isSymm_of_posDef hH
  have hHinv : H.mulVec (H⁻¹.mulVec b) = b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hdet, Matrix.one_mulVec]
  have hcross : H⁻¹.mulVec b ⬝ᵥ H.mulVec x = x ⬝ᵥ b := by
    rw [dotProduct_mulVec_symm hsymm, hHinv]
  simp only [quadObj_apply, Matrix.mulVec_add, Matrix.mulVec_neg, dotProduct_add,
    add_dotProduct, dotProduct_neg, neg_dotProduct, hHinv, hcross, dotProduct_comm (H⁻¹.mulVec b) b]
  ring

/-- For positive definite `H`, `-(H⁻¹ *ᵥ b)` globally minimizes
`PaperLib.Matrix.quadObj H b q₀`. -/
theorem PosDef.quadObj_min_le [DecidableEq n] {H : Matrix n n ℝ} (hH : H.PosDef)
    (b : n → ℝ) (q₀ : ℝ) (x : n → ℝ) :
    quadObj H b q₀ (-(H⁻¹.mulVec b)) ≤ quadObj H b q₀ x := by
  rw [← sub_nonneg, PosDef.quadObj_sub_min hH b q₀ x]
  have hnonneg : 0 ≤ (x + H⁻¹.mulVec b) ⬝ᵥ H.mulVec (x + H⁻¹.mulVec b) := by
    simpa using hH.posSemidef.dotProduct_mulVec_nonneg (x + H⁻¹.mulVec b)
  linarith

/-- For positive definite `H`, any point `x ≠ -(H⁻¹ *ᵥ b)` gives a strictly larger value of
`PaperLib.Matrix.quadObj H b q₀` than `-(H⁻¹ *ᵥ b)`. -/
theorem PosDef.quadObj_min_lt_of_ne [DecidableEq n] {H : Matrix n n ℝ} (hH : H.PosDef)
    (b : n → ℝ) (q₀ : ℝ) {x : n → ℝ} (hx : x ≠ -(H⁻¹.mulVec b)) :
    quadObj H b q₀ (-(H⁻¹.mulVec b)) < quadObj H b q₀ x := by
  rw [← sub_pos, PosDef.quadObj_sub_min hH b q₀ x]
  have hne : x + H⁻¹.mulVec b ≠ 0 := by
    intro hzero
    exact hx (eq_neg_of_add_eq_zero_left hzero)
  have hpos : 0 < (x + H⁻¹.mulVec b) ⬝ᵥ H.mulVec (x + H⁻¹.mulVec b) := by
    simpa using hH.dotProduct_mulVec_pos hne
  linarith

/-- For positive definite `H`, a point `x` is a global minimizer of
`PaperLib.Matrix.quadObj H b q₀` if and only if `x = -(H⁻¹ *ᵥ b)`. -/
theorem PosDef.quadObj_isMinOn_iff [DecidableEq n] {H : Matrix n n ℝ} (hH : H.PosDef)
    (b : n → ℝ) (q₀ : ℝ) (x : n → ℝ) :
    IsMinOn (quadObj H b q₀) Set.univ x ↔ x = -(H⁻¹.mulVec b) := by
  constructor
  · intro hmin
    by_contra hx
    have hlt := PosDef.quadObj_min_lt_of_ne hH b q₀ hx
    have hle : quadObj H b q₀ x ≤ quadObj H b q₀ (-(H⁻¹.mulVec b)) :=
      hmin (Set.mem_univ (-(H⁻¹.mulVec b)))
    linarith
  · rintro rfl y _
    exact PosDef.quadObj_min_le hH b q₀ y

end VectorQuadratic

section MatrixQuadratic

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Matrix quadratic Taylor surrogate around `X₀` with right curvature `M`, target linear term `G`,
and constant `q₀`:
`Q(X) = q₀ + tr((X - X₀)ᵀ (X₀ M - G)) + (1 / 2) tr((X - X₀) M (X - X₀)ᵀ)`. -/
noncomputable def matrixQuadTaylor (M : Matrix n n ℝ) (G X₀ : Matrix m n ℝ) (q₀ : ℝ)
    (X : Matrix m n ℝ) : ℝ :=
  q₀ + ((X - X₀)ᵀ * (X₀ * M - G)).trace + (1 / 2 : ℝ) * ((X - X₀) * M * (X - X₀)ᵀ).trace

/-- Definitional unfolding of `PaperLib.Matrix.matrixQuadTaylor`. -/
theorem matrixQuadTaylor_def (M : Matrix n n ℝ) (G X₀ : Matrix m n ℝ) (q₀ : ℝ) :
    matrixQuadTaylor M G X₀ q₀ =
      fun X ↦ q₀ + ((X - X₀)ᵀ * (X₀ * M - G)).trace +
        (1 / 2 : ℝ) * ((X - X₀) * M * (X - X₀)ᵀ).trace := by
  rfl

/-- Pointwise evaluation of `PaperLib.Matrix.matrixQuadTaylor`. -/
@[simp, grind =]
theorem matrixQuadTaylor_apply (M : Matrix n n ℝ) (G X₀ : Matrix m n ℝ) (q₀ : ℝ)
    (X : Matrix m n ℝ) :
    matrixQuadTaylor M G X₀ q₀ X =
      q₀ + ((X - X₀)ᵀ * (X₀ * M - G)).trace +
        (1 / 2 : ℝ) * ((X - X₀) * M * (X - X₀)ᵀ).trace := by
  rfl

/-- Row-wise quadratic form expansion of `tr(E M Eᵀ)`. -/
theorem trace_mul_mul_transpose_eq_sum_dotProduct (E : Matrix m n ℝ) (M : Matrix n n ℝ) :
    (E * M * Eᵀ).trace = ∑ i, E i ⬝ᵥ M.mulVec (E i) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc ∑ j, (∑ k, E i k * M k j) * E i j
      = ∑ j, ∑ k, E i k * M k j * E i j :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_mul ..
    _ = ∑ k, ∑ j, E i k * M k j * E i j := Finset.sum_comm
    _ = ∑ k, E i k * ∑ j, M k j * E i j :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Vectorized Kronecker representation of `tr(E M Eᵀ)` via `1 ⊗ₖ M`. -/
theorem trace_mul_mul_transpose_eq_dotProduct_kronecker [DecidableEq m]
    (E : Matrix m n ℝ) (M : Matrix n n ℝ) :
    (E * M * Eᵀ).trace =
      (fun ij : m × n ↦ E ij.1 ij.2) ⬝ᵥ
        (((1 : Matrix m m ℝ) ⊗ₖ M).mulVec (fun ij : m × n ↦ E ij.1 ij.2)) := by
  rw [trace_mul_mul_transpose_eq_sum_dotProduct]
  simpa using (Matrix.star_dotProduct_one_kronecker_mulVec M (fun ij : m × n ↦ E ij.1 ij.2)).symm

/-- For positive definite `M`, `tr(E M Eᵀ)` is nonnegative for every matrix `E`. -/
theorem PosDef.trace_mul_mul_transpose_nonneg {M : Matrix n n ℝ} (hM : M.PosDef)
    (E : Matrix m n ℝ) : 0 ≤ (E * M * Eᵀ).trace := by
  rw [trace_mul_mul_transpose_eq_sum_dotProduct]
  exact Finset.sum_nonneg fun i _ ↦ by simpa using hM.posSemidef.dotProduct_mulVec_nonneg (E i)

/-- For positive definite `M`, `tr(E M Eᵀ)` is strictly positive for every nonzero matrix `E`. -/
theorem PosDef.trace_mul_mul_transpose_pos_of_ne_zero {M : Matrix n n ℝ} (hM : M.PosDef)
    {E : Matrix m n ℝ} (hE : E ≠ 0) : 0 < (E * M * Eᵀ).trace := by
  rw [trace_mul_mul_transpose_eq_sum_dotProduct]
  have hrow : ∃ i : m, E i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hE
    ext i j
    exact congrFun (hall i) j
  obtain ⟨i₀, hi₀⟩ := hrow
  exact Finset.sum_pos'
    (fun i _ ↦ by simpa using hM.posSemidef.dotProduct_mulVec_nonneg (E i))
    ⟨i₀, Finset.mem_univ i₀, by simpa using hM.dotProduct_mulVec_pos hi₀⟩

private lemma trace_cross_eq {M : Matrix n n ℝ} (hM : Mᵀ = M) (A B : Matrix m n ℝ) :
    (A * M * Bᵀ).trace = (B * M * Aᵀ).trace := by
  calc (A * M * Bᵀ).trace
      = ((A * M * Bᵀ)ᵀ).trace := (Matrix.trace_transpose _).symm
    _ = (B * Mᵀ * Aᵀ).trace := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = (B * M * Aᵀ).trace := by rw [hM]

/-- Exact completion of the square for `PaperLib.Matrix.matrixQuadTaylor` around `G * M⁻¹` when
`M` is positive definite. -/
theorem PosDef.matrixQuadTaylor_sub_min [DecidableEq n] {M : Matrix n n ℝ} (hM : M.PosDef)
    (G X₀ : Matrix m n ℝ) (q₀ : ℝ) (X : Matrix m n ℝ) :
    matrixQuadTaylor M G X₀ q₀ X - matrixQuadTaylor M G X₀ q₀ (G * M⁻¹) =
      (1 / 2 : ℝ) * ((X - G * M⁻¹) * M * (X - G * M⁻¹)ᵀ).trace := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hsymm : Mᵀ = M := isSymm_of_posDef hM
  have hGM : G * M⁻¹ * M = G := Matrix.nonsing_inv_mul_cancel_right M G hdet
  set Xstar : Matrix m n ℝ := G * M⁻¹
  set E : Matrix m n ℝ := X - Xstar
  set D : Matrix m n ℝ := Xstar - X₀
  have hsplit : X - X₀ = E + D := by
    simp [E, D]
  have hlin : X₀ * M - G = -(D * M) := by
    calc X₀ * M - G
        = X₀ * M - Xstar * M := by rw [hGM]
      _ = -(Xstar * M - X₀ * M) := by rw [neg_sub]
      _ = -(D * M) := by rw [Matrix.sub_mul]
  have hlin_tr : ((X - X₀)ᵀ * (X₀ * M - G)).trace - ((Xstar - X₀)ᵀ * (X₀ * M - G)).trace =
      -(E * M * Dᵀ).trace := by
    have hsub_tr : ((X - X₀)ᵀ * (X₀ * M - G)).trace - ((Xstar - X₀)ᵀ * (X₀ * M - G)).trace =
        (Eᵀ * (X₀ * M - G)).trace := by
      rw [← Matrix.trace_sub, ← Matrix.sub_mul, ← Matrix.transpose_sub]
      have hdiff : X - X₀ - (Xstar - X₀) = E := by simp [E]
      rw [hdiff]
    rw [hsub_tr, hlin, Matrix.mul_neg, Matrix.trace_neg]
    congr 1
    calc (Eᵀ * (D * M)).trace
        = ((D * M) * Eᵀ).trace := Matrix.trace_mul_comm Eᵀ (D * M)
      _ = (D * M * Eᵀ).trace := rfl
      _ = (E * M * Dᵀ).trace := trace_cross_eq hsymm D E
  have hquad_tr : ((X - X₀) * M * (X - X₀)ᵀ).trace - (D * M * Dᵀ).trace =
      (E * M * Eᵀ).trace + 2 * (E * M * Dᵀ).trace := by
    have hexp : (E + D) * M * (E + D)ᵀ =
        E * M * Eᵀ + E * M * Dᵀ + D * M * Eᵀ + D * M * Dᵀ := by
      rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
      abel
    rw [hsplit, hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      trace_cross_eq hsymm D E]
    ring
  simp only [matrixQuadTaylor_apply]
  change (q₀ + ((X - X₀)ᵀ * (X₀ * M - G)).trace +
      (1 / 2 : ℝ) * ((X - X₀) * M * (X - X₀)ᵀ).trace) -
      (q₀ + ((Xstar - X₀)ᵀ * (X₀ * M - G)).trace + (1 / 2 : ℝ) * (D * M * Dᵀ).trace) =
      (1 / 2 : ℝ) * (E * M * Eᵀ).trace
  linarith

/-- For positive definite `M`, `G * M⁻¹` globally minimizes
`PaperLib.Matrix.matrixQuadTaylor M G X₀ q₀`. -/
theorem PosDef.matrixQuadTaylor_min_le [DecidableEq n] {M : Matrix n n ℝ} (hM : M.PosDef)
    (G X₀ : Matrix m n ℝ) (q₀ : ℝ) (X : Matrix m n ℝ) :
    matrixQuadTaylor M G X₀ q₀ (G * M⁻¹) ≤ matrixQuadTaylor M G X₀ q₀ X := by
  rw [← sub_nonneg, PosDef.matrixQuadTaylor_sub_min hM G X₀ q₀ X]
  have hnonneg := PosDef.trace_mul_mul_transpose_nonneg hM (X - G * M⁻¹)
  linarith

/-- For positive definite `M`, any matrix `X ≠ G * M⁻¹` gives a strictly larger value of
`PaperLib.Matrix.matrixQuadTaylor M G X₀ q₀` than `G * M⁻¹`. -/
theorem PosDef.matrixQuadTaylor_min_lt_of_ne [DecidableEq n] {M : Matrix n n ℝ} (hM : M.PosDef)
    (G X₀ : Matrix m n ℝ) (q₀ : ℝ) {X : Matrix m n ℝ} (hX : X ≠ G * M⁻¹) :
    matrixQuadTaylor M G X₀ q₀ (G * M⁻¹) < matrixQuadTaylor M G X₀ q₀ X := by
  rw [← sub_pos, PosDef.matrixQuadTaylor_sub_min hM G X₀ q₀ X]
  have hpos := PosDef.trace_mul_mul_transpose_pos_of_ne_zero hM (sub_ne_zero.mpr hX)
  linarith

/-- For positive definite `M`, a matrix `X` is a global minimizer of
`PaperLib.Matrix.matrixQuadTaylor M G X₀ q₀` if and only if `X = G * M⁻¹`. -/
theorem PosDef.matrixQuadTaylor_isMinOn_iff [DecidableEq n] {M : Matrix n n ℝ} (hM : M.PosDef)
    (G X₀ : Matrix m n ℝ) (q₀ : ℝ) (X : Matrix m n ℝ) :
    IsMinOn (matrixQuadTaylor M G X₀ q₀) Set.univ X ↔ X = G * M⁻¹ := by
  constructor
  · intro hmin
    by_contra hX
    have hlt := PosDef.matrixQuadTaylor_min_lt_of_ne hM G X₀ q₀ hX
    have hle : matrixQuadTaylor M G X₀ q₀ X ≤ matrixQuadTaylor M G X₀ q₀ (G * M⁻¹) :=
      hmin (Set.mem_univ (G * M⁻¹))
    linarith
  · rintro rfl Y _
    exact PosDef.matrixQuadTaylor_min_le hM G X₀ q₀ Y

end MatrixQuadratic

/-! ### Section 4: Sharpness Counterexample -/

section Counterexample

/-- Sharpness counterexample: when the regularization parameter `μ = 0`, the rank-1 Gram matrix
`Aᵀ * A` for `A = [[1, 1]]` fails to be positive definite because `(1, -1)` lies in its kernel. -/
theorem not_posDef_rankOne_gram_fin2 :
    ∃ A : Matrix (Fin 1) (Fin 2) ℝ,
      (Aᵀ * A).PosSemidef ∧ ¬ (Aᵀ * A).PosDef := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ))
  have hpsd : (Aᵀ * A).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self A
  refine ⟨A, hpsd, fun hpd ↦ ?_⟩
  let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  have hv : v ≠ 0 := by
    intro hzero
    have h0 := congrFun hzero 0
    simp [v] at h0
  have hpos : 0 < v ⬝ᵥ (Aᵀ * A).mulVec v := by
    simpa using hpd.dotProduct_mulVec_pos hv
  have hzero : v ⬝ᵥ (Aᵀ * A).mulVec v = 0 := by
    simp [A, v, dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two]
  linarith

end Counterexample

end PaperLib.Matrix
