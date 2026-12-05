module

public import PaperLib.Analysis.ODE.OperatorRiccati
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Continuous-Time Matrix Differential Riccati Equations and Finite-Horizon LQR

Continuous-time finite-horizon linear-quadratic regulation (LQR) and time-varying matrix
differential Riccati equations (DREs) on canonical `Matrix` carriers over $\mathbb{R}$ for general
finite index types `ι` and `κ` (without nonemptyness assumptions):

1. **Matrix DREs & Time-Reversal Bridge**: `Matrix.matrixDRERHS`, `Matrix.IsTimeVaryingMatrixDREOn`,
   `Matrix.IsMatrixDREOn`, time-reversal bridge via `Matrix.toEuclideanCLM` to
   `ODE.IsOperatorRiccatiSolOn`, uniqueness, symmetry/PSD preservation, existence on $[t_0, t_f]$,
   and canonical solutions `Matrix.timeVaryingMatrixDRESol` and `Matrix.matrixDRESol`.
2. **Backward Linear Matrix Sylvester ODE**: `Matrix.IsBackwardSylvesterOn`, interval uniqueness
   and existence via `ODE.{eqOn_Icc,exists}_hasDerivWithinAt_linear*`,
   `Matrix.backwardSylvesterSol`, and DRE reduction.
3. **Finite-Horizon LQR Completion of Squares & Optimality**: `Matrix.lqrContinuousFeedback`,
   `Matrix.lqrContinuousCost`, `Matrix.IsControlledStateTrajectoryOn`, integral completion of
   squares, closed-loop trajectory existence, feedback optimality, and optimal-control uniqueness.
4. **Block Positive-Definite Schur Complement Equivalences**:
   `Matrix.posDef_fromBlocks_iff_schurComplement₁₁` and
   `Matrix.posDef_fromBlocks_iff_schurComplement₂₂`.
5. **Concrete `Fin 2` Witnesses**: non-degenerate `Fin 2` DRE, LQR optimality gap, block Schur
   complement, and backward Sylvester witnesses.

## Main declarations

- `Matrix.matrixDRERHS`, `Matrix.IsTimeVaryingMatrixDREOn`, `Matrix.IsMatrixDREOn`,
  `Matrix.isOperatorRiccatiSolOn_toEuclideanCLM`,
  `Matrix.isTimeVaryingMatrixDREOn_of_isOperatorRiccatiSolOn`,
  `Matrix.eqOn_Icc_of_isTimeVaryingMatrixDREOn`, `Matrix.isSymm_of_isTimeVaryingMatrixDREOn`,
  `Matrix.posSemidef_of_isTimeVaryingMatrixDREOn`, `Matrix.existsUnique_isTimeVaryingMatrixDREOn`,
  `Matrix.timeVaryingMatrixDRESol`, `Matrix.matrixDRESol`.
- `Matrix.IsBackwardSylvesterOn`, `Matrix.eqOn_Icc_of_isBackwardSylvesterOn`,
  `Matrix.existsUnique_isBackwardSylvesterOn`, `Matrix.backwardSylvesterSol`,
  `Matrix.isMatrixDREOn_of_isBackwardSylvesterOn`,
  `Matrix.eqOn_matrixDRESol_of_isBackwardSylvesterOn`.
- `Matrix.lqrContinuousFeedback`, `Matrix.lqrContinuousCost`,
  `Matrix.IsControlledStateTrajectoryOn`, `Matrix.lqrContinuousCost_eq_completion_of_squares`,
  `Matrix.existsUnique_lqrClosedLoopTrajectoryOn`, `Matrix.lqrContinuousCost_feedback_eq`,
  `Matrix.lqrContinuousCost_feedback_le`, `Matrix.eqOn_feedback_of_lqrContinuousCost_eq`,
  `Matrix.eqOn_closedLoop_of_lqrContinuousCost_eq`.
- `Matrix.posDef_fromBlocks_iff_schurComplement₁₁`,
  `Matrix.posDef_fromBlocks_iff_schurComplement₂₂`.
- `Matrix.continuousFiniteHorizonLQR_fin2_witness`, `Matrix.posDef_fromBlocks_fin2_witnesses`,
  `Matrix.backwardSylvester_fin2_witness`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Matrix Topology

namespace Matrix

/-! ### Private algebraic, calculus, and operator-bridge helpers -/

section PrivateHelpers

private def clampIcc (a b s : ℝ) : ℝ := max a (min s b)

private lemma continuous_clampIcc (a b : ℝ) : Continuous (clampIcc a b) :=
  continuous_const.max (continuous_id.min continuous_const)

private lemma clampIcc_mem {a b : ℝ} (hab : a ≤ b) (s : ℝ) : clampIcc a b s ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩

private lemma clampIcc_eq {a b s : ℝ} (hs : s ∈ Icc a b) : clampIcc a b s = s := by
  simp only [clampIcc, min_eq_left hs.2, max_eq_right hs.1]

private lemma dotProduct_mulVec_symm {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.IsSymm)
    (x y : n → ℝ) : x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [dotProduct_mulVec, ← hM.eq, vecMul_transpose, dotProduct_comm, hM.eq]

private lemma transpose_mulVec_dotProduct {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix n m ℝ) (x : n → ℝ) (y : m → ℝ) : Mᵀ *ᵥ x ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y) := by
  rw [dotProduct_mulVec, ← vecMul_transpose, transpose_transpose]

private lemma posDef_quad_nonneg {m : Type*} [Fintype m] {R : Matrix m m ℝ}
    (hR : R.PosDef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (R *ᵥ v) := by
  simpa only [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg v

private lemma posDef_quad_eq_zero_iff {m : Type*} [Fintype m] {R : Matrix m m ℝ}
    (hR : R.PosDef) (v : m → ℝ) : v ⬝ᵥ (R *ᵥ v) = 0 ↔ v = 0 :=
  ⟨fun h ↦ hR.mulVec_injective
    (by simpa using hR.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h)),
    fun h ↦ by simp [h]⟩

private lemma isSymm_mul_mul_transpose {n m : Type*} [Fintype m] (M : Matrix n m ℝ)
    {S : Matrix m m ℝ} (hS : S.IsSymm) : (M * S * Mᵀ).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hS.eq, Matrix.mul_assoc]

private lemma posSemidef_mul_mul_transpose {n m : Type*} [Finite n] [Fintype m] (M : Matrix n m ℝ)
    {S : Matrix m m ℝ} (hS : S.PosSemidef) : (M * S * Mᵀ).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]; exact hS.mul_mul_conjTranspose_same M

private lemma continuousOn_matrix_mul {X l m n : Type*} [TopologicalSpace X] [Fintype m]
    {A : X → Matrix l m ℝ} {B : X → Matrix m n ℝ} {s : Set X}
    (hA : ContinuousOn A s) (hB : ContinuousOn B s) : ContinuousOn (fun t ↦ A t * B t) s :=
  (continuous_fst.matrix_mul continuous_snd).comp_continuousOn (hA.prodMk hB)

private lemma continuousOn_matrix_mulVec {X m n : Type*} [TopologicalSpace X] [Fintype n]
    {A : X → Matrix m n ℝ} {v : X → n → ℝ} {s : Set X}
    (hA : ContinuousOn A s) (hv : ContinuousOn v s) : ContinuousOn (fun t ↦ A t *ᵥ v t) s :=
  (continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn (hA.prodMk hv)

private lemma continuousOn_dotProduct {X n : Type*} [TopologicalSpace X] [Fintype n]
    {u v : X → n → ℝ} {s : Set X}
    (hu : ContinuousOn u s) (hv : ContinuousOn v s) : ContinuousOn (fun t ↦ u t ⬝ᵥ v t) s :=
  (continuous_fst.dotProduct continuous_snd).comp_continuousOn (hu.prodMk hv)

private lemma continuousOn_matrix_inv_of_isUnit {X m : Type*} [TopologicalSpace X]
    [Fintype m] [DecidableEq m] {R : X → Matrix m m ℝ} {s : Set X}
    (hR : ContinuousOn R s) (hunit : ∀ t ∈ s, IsUnit (R t)) :
    ContinuousOn (fun t ↦ (R t)⁻¹) s := fun t ht ↦
  (continuousAt_matrix_inv (R t) (by
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀
      (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp (hunit t ht))))).continuousWithinAt.comp
    (hR t ht) (fun _ _ ↦ mem_univ _)

private lemma continuous_matrix_inv_of_isUnit {X m : Type*} [TopologicalSpace X]
    [Fintype m] [DecidableEq m] {R : X → Matrix m m ℝ}
    (hR : Continuous R) (hunit : ∀ t, IsUnit (R t)) : Continuous (fun t ↦ (R t)⁻¹) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (continuousAt_matrix_inv (R t) (by
      simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀
        (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp (hunit t))))).comp hR.continuousAt

private lemma hasDerivWithinAt_dotProduct {n : Type*} [Fintype n] {f g : ℝ → n → ℝ}
    {df dg : n → ℝ} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f df s t) (hg : HasDerivWithinAt g dg s t) :
    HasDerivWithinAt (fun τ ↦ f τ ⬝ᵥ g τ) (df ⬝ᵥ g t + f t ⬝ᵥ dg) s t := by
  simpa only [dotProduct, Pi.mul_apply, Finset.sum_add_distrib] using
    HasDerivWithinAt.fun_sum fun i _ ↦
      (hasDerivWithinAt_pi.mp hf i).mul (hasDerivWithinAt_pi.mp hg i)

private lemma hasDerivWithinAt_quadForm_curve {n : Type*} [Fintype n] {z : ℝ → n → ℝ}
    {dz : n → ℝ} {P : ℝ → Matrix n n ℝ} {dP : Matrix n n ℝ} {s : Set ℝ} {t : ℝ}
    (hPsymm : (P t).IsSymm) (hz : HasDerivWithinAt z dz s t) (hP : HasDerivWithinAt P dP s t) :
    HasDerivWithinAt (fun τ ↦ z τ ⬝ᵥ (P τ *ᵥ z τ))
      (2 * (dz ⬝ᵥ (P t *ᵥ z t)) + z t ⬝ᵥ (dP *ᵥ z t)) s t := by
  open scoped Matrix.Norms.Elementwise in
  have hPz : HasDerivWithinAt (fun τ ↦ P τ *ᵥ z τ) (dP *ᵥ z t + P t *ᵥ dz) s t :=
    hasDerivWithinAt_pi.mpr fun i ↦ by
      simpa only [mulVec, dotProduct, Pi.add_apply, Pi.mul_apply, Finset.sum_add_distrib] using
        HasDerivWithinAt.fun_sum fun j _ ↦
          (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hP i) j).mul
            (hasDerivWithinAt_pi.mp hz j)
  convert hasDerivWithinAt_dotProduct hz hPz using 1
  rw [dotProduct_add, dotProduct_mulVec_symm hPsymm (z t) dz]; ring

private lemma isSelfAdjoint_toEuclideanCLM_iff {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) : IsSelfAdjoint (toEuclideanCLM (n := n) (𝕜 := ℝ) M) ↔ M.IsSymm := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_toEuclideanCLM,
    conjTranspose_eq_transpose_of_trivial]
  exact ⟨fun h ↦ (toEuclideanCLM (n := n) (𝕜 := ℝ)).injective h, fun h ↦ congrArg _ h⟩

private lemma nonneg_toEuclideanCLM_iff {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) :
    (0 : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) ≤ toEuclideanCLM (n := n) (𝕜 := ℝ) M ↔
      M.PosSemidef := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def',
    isSelfAdjoint_toEuclideanCLM_iff, posSemidef_iff_dotProduct_mulVec, isHermitian_iff_isSymm]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have hx := h (WithLp.toLp 2 x)
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, real_inner_comm,
      inner_toEuclideanCLM] at hx
    simpa only [star_trivial] using hx
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, real_inner_comm,
      inner_toEuclideanCLM]
    simpa only [star_trivial] using h x.ofLp

private lemma hasDerivWithinAt_toEuclideanCLM {n : Type*} [Fintype n] [DecidableEq n]
    {P : ℝ → Matrix n n ℝ} {dP : Matrix n n ℝ} {s : Set ℝ} {t : ℝ}
    (hP : HasDerivWithinAt P dP s t) :
    HasDerivWithinAt (fun τ ↦ toEuclideanCLM (n := n) (𝕜 := ℝ) (P τ))
      (toEuclideanCLM (n := n) (𝕜 := ℝ) dP) s t := by
  open scoped Matrix.Norms.Elementwise in
  let L : Matrix n n ℝ →L[ℝ] (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) :=
    (toEuclideanCLM (n := n) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap.toContinuousLinearMap
  exact L.hasFDerivAt.comp_hasDerivWithinAt t hP

private lemma continuousOn_rev_transpose_toEuclideanCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t₀ t_f : ℝ} {A : ℝ → Matrix ι ι ℝ} (hA : ContinuousOn A (Icc t₀ t_f)) :
    ContinuousOn (fun τ ↦ toEuclideanCLM (n := ι) (𝕜 := ℝ) (A (t_f - τ))ᵀ)
      (Icc 0 (t_f - t₀)) :=
  continuous_toEuclideanCLM.comp_continuousOn <|
    continuous_id.matrix_transpose.comp_continuousOn <|
      hA.comp (continuous_const.sub continuous_id).continuousOn
        fun _ hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩

private lemma continuousOn_rev_B_Rinv_Bt_toEuclideanCLM {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {t₀ t_f : ℝ} {B : ℝ → Matrix ι κ ℝ} {R : ℝ → Matrix κ κ ℝ}
    (hB : ContinuousOn B (Icc t₀ t_f)) (hR : ContinuousOn R (Icc t₀ t_f))
    (hR_unit : ∀ t ∈ Icc t₀ t_f, IsUnit (R t)) :
    ContinuousOn
      (fun τ ↦ toEuclideanCLM (n := ι) (𝕜 := ℝ) (B (t_f - τ) * (R (t_f - τ))⁻¹ * (B (t_f - τ))ᵀ))
      (Icc 0 (t_f - t₀)) :=
  continuous_toEuclideanCLM.comp_continuousOn <|
    (continuousOn_matrix_mul
      (continuousOn_matrix_mul hB (continuousOn_matrix_inv_of_isUnit hR hR_unit))
      (continuous_id.matrix_transpose.comp_continuousOn hB)).comp
      (continuous_const.sub continuous_id).continuousOn
      fun _ hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩

end PrivateHelpers

/-! ### 1. Matrix Differential Riccati Equations and Time-Reversal Bridge -/

section MatrixDRE

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The right-hand side vector field of the continuous-time matrix differential Riccati equation
`-(Aᵀ * P) - P * A + P * B * RInv * Bᵀ * P - Q`. -/
def matrixDRERHS (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (RInv : Matrix κ κ ℝ)
    (Q P : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  -(Aᵀ * P) - P * A + P * B * RInv * Bᵀ * P - Q

/-- Definitional formula for `Matrix.matrixDRERHS`. -/
theorem matrixDRERHS_def (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (RInv : Matrix κ κ ℝ)
    (Q P : Matrix ι ι ℝ) :
    matrixDRERHS A B RInv Q P = -(Aᵀ * P) - P * A + P * B * RInv * Bᵀ * P - Q := rfl

@[simp, grind =]
theorem matrixDRERHS_apply (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (RInv : Matrix κ κ ℝ)
    (Q P : Matrix ι ι ℝ) (i j : ι) :
    matrixDRERHS A B RInv Q P i j =
      (-(Aᵀ * P) - P * A + P * B * RInv * Bᵀ * P - Q) i j := rfl

/-- Symmetry preservation of `Matrix.matrixDRERHS` when `RInv`, `Q`, and `P` are symmetric. -/
theorem isSymm_matrixDRERHS (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    {RInv : Matrix κ κ ℝ} {Q P : Matrix ι ι ℝ}
    (hR : RInv.IsSymm) (hQ : Q.IsSymm) (hP : P.IsSymm) :
    (matrixDRERHS A B RInv Q P).IsSymm := by
  rw [matrixDRERHS_def, IsSymm, transpose_sub, transpose_add, transpose_sub, transpose_neg]
  simp only [transpose_mul, transpose_transpose, hP.eq, hQ.eq, hR.eq, Matrix.mul_assoc]; abel

section WithDecidableEqKappa

variable [DecidableEq κ]

/-- Predicate asserting that `P : ℝ → Matrix ι ι ℝ` solves the time-varying continuous-time matrix
differential Riccati equation `P'(t) = matrixDRERHS (A t) (B t) (R t)⁻¹ (Q t) (P t)` on
`Set.Icc t₀ t_f`. -/
def IsTimeVaryingMatrixDREOn (A Q : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (R : ℝ → Matrix κ κ ℝ) (P : ℝ → Matrix ι ι ℝ) (t₀ t_f : ℝ) : Prop :=
  ∀ t ∈ Icc t₀ t_f,
    HasDerivWithinAt P (matrixDRERHS (A t) (B t) (R t)⁻¹ (Q t) (P t)) (Icc t₀ t_f) t

/-- Definitional formula for `Matrix.IsTimeVaryingMatrixDREOn`. -/
theorem isTimeVaryingMatrixDREOn_def (A Q : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (R : ℝ → Matrix κ κ ℝ) (P : ℝ → Matrix ι ι ℝ) (t₀ t_f : ℝ) :
    IsTimeVaryingMatrixDREOn A Q B R P t₀ t_f =
      (∀ t ∈ Icc t₀ t_f,
        HasDerivWithinAt P (matrixDRERHS (A t) (B t) (R t)⁻¹ (Q t) (P t)) (Icc t₀ t_f) t) := rfl

@[simp, grind =]
theorem isTimeVaryingMatrixDREOn_iff {A Q : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    {R : ℝ → Matrix κ κ ℝ} {P : ℝ → Matrix ι ι ℝ} {t₀ t_f : ℝ} :
    IsTimeVaryingMatrixDREOn A Q B R P t₀ t_f ↔
      ∀ t ∈ Icc t₀ t_f,
        HasDerivWithinAt P (matrixDRERHS (A t) (B t) (R t)⁻¹ (Q t) (P t)) (Icc t₀ t_f) t :=
  Iff.rfl

/-- Every solution of `Matrix.IsTimeVaryingMatrixDREOn` is continuous on `Set.Icc t₀ t_f`. -/
theorem IsTimeVaryingMatrixDREOn.continuousOn {A Q : ℝ → Matrix ι ι ℝ}
    {B : ℝ → Matrix ι κ ℝ} {R : ℝ → Matrix κ κ ℝ} {P : ℝ → Matrix ι ι ℝ} {t₀ t_f : ℝ}
    (hP : IsTimeVaryingMatrixDREOn A Q B R P t₀ t_f) : ContinuousOn P (Icc t₀ t_f) := by
  open scoped Matrix.Norms.Elementwise in exact fun t ht ↦ (hP t ht).continuousWithinAt

/-- Subset monotonicity for `Matrix.IsTimeVaryingMatrixDREOn` on nested closed intervals. -/
theorem IsTimeVaryingMatrixDREOn.mono {A Q : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    {R : ℝ → Matrix κ κ ℝ} {P : ℝ → Matrix ι ι ℝ} {t₀ t_f t₀' t_f' : ℝ}
    (hP : IsTimeVaryingMatrixDREOn A Q B R P t₀ t_f) (hsub : Icc t₀' t_f' ⊆ Icc t₀ t_f) :
    IsTimeVaryingMatrixDREOn A Q B R P t₀' t_f' := by
  open scoped Matrix.Norms.Elementwise in exact fun t ht ↦ (hP t (hsub ht)).mono hsub

/-- Predicate asserting that `P : ℝ → Matrix ι ι ℝ` solves the constant-coefficient continuous-time
matrix differential Riccati equation on `Set.Icc t₀ t_f`. -/
def IsMatrixDREOn (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (Q : Matrix ι ι ℝ)
    (R : Matrix κ κ ℝ) (P : ℝ → Matrix ι ι ℝ) (t₀ t_f : ℝ) : Prop :=
  IsTimeVaryingMatrixDREOn (fun _ ↦ A) (fun _ ↦ Q) (fun _ ↦ B) (fun _ ↦ R) P t₀ t_f

/-- Definitional formula for `Matrix.IsMatrixDREOn`. -/
theorem isMatrixDREOn_def (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (Q : Matrix ι ι ℝ)
    (R : Matrix κ κ ℝ) (P : ℝ → Matrix ι ι ℝ) (t₀ t_f : ℝ) :
    IsMatrixDREOn A B Q R P t₀ t_f =
      IsTimeVaryingMatrixDREOn (fun _ ↦ A) (fun _ ↦ Q) (fun _ ↦ B) (fun _ ↦ R) P t₀ t_f := rfl

@[simp, grind =]
theorem isMatrixDREOn_iff {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {Q : Matrix ι ι ℝ}
    {R : Matrix κ κ ℝ} {P : ℝ → Matrix ι ι ℝ} {t₀ t_f : ℝ} :
    IsMatrixDREOn A B Q R P t₀ t_f ↔
      ∀ t ∈ Icc t₀ t_f,
        HasDerivWithinAt P (matrixDRERHS A B R⁻¹ Q (P t)) (Icc t₀ t_f) t := Iff.rfl

/-- Every solution of `Matrix.IsMatrixDREOn` is continuous on `Set.Icc t₀ t_f`. -/
theorem IsMatrixDREOn.continuousOn {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {Q : Matrix ι ι ℝ}
    {R : Matrix κ κ ℝ} {P : ℝ → Matrix ι ι ℝ} {t₀ t_f : ℝ}
    (hP : IsMatrixDREOn A B Q R P t₀ t_f) : ContinuousOn P (Icc t₀ t_f) :=
  IsTimeVaryingMatrixDREOn.continuousOn hP

/-- Subset monotonicity for `Matrix.IsMatrixDREOn` on nested closed intervals. -/
theorem IsMatrixDREOn.mono {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {Q : Matrix ι ι ℝ}
    {R : Matrix κ κ ℝ} {P : ℝ → Matrix ι ι ℝ} {t₀ t_f t₀' t_f' : ℝ}
    (hP : IsMatrixDREOn A B Q R P t₀ t_f) (hsub : Icc t₀' t_f' ⊆ Icc t₀ t_f) :
    IsMatrixDREOn A B Q R P t₀' t_f' := IsTimeVaryingMatrixDREOn.mono hP hsub

/-- **Time-reversal bridge from `Matrix.IsTimeVaryingMatrixDREOn` to `ODE.IsOperatorRiccatiSolOn`**:
`τ ↦ (P (t_f - τ)).toEuclideanCLM` solves the operator Riccati ODE on `[0, t_f - t₀]`. -/
theorem isOperatorRiccatiSolOn_toEuclideanCLM [DecidableEq ι]
    {A Q : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ} {R : ℝ → Matrix κ κ ℝ}
    {P : ℝ → Matrix ι ι ℝ} {t₀ t_f : ℝ}
    (hP : IsTimeVaryingMatrixDREOn A Q B R P t₀ t_f) :
    ODE.IsOperatorRiccatiSolOn
      (fun τ ↦ toEuclideanCLM (n := ι) (𝕜 := ℝ) (A (t_f - τ))ᵀ)
      (fun τ ↦ toEuclideanCLM (n := ι) (𝕜 := ℝ) (Q (t_f - τ)))
      (fun τ ↦ toEuclideanCLM (n := ι) (𝕜 := ℝ)
        (B (t_f - τ) * (R (t_f - τ))⁻¹ * (B (t_f - τ))ᵀ))
      (fun τ ↦ toEuclideanCLM (n := ι) (𝕜 := ℝ) (P (t_f - τ)))
      (Icc 0 (t_f - t₀)) := by
  rw [ODE.isOperatorRiccatiSolOn_iff]
  intro τ hτ
  have hmaps : MapsTo (fun u : ℝ ↦ t_f - u) (Icc 0 (t_f - t₀)) (Icc t₀ t_f) :=
    fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hrev : HasDerivWithinAt (fun u : ℝ ↦ t_f - u) (-1 : ℝ) (Icc 0 (t_f - t₀)) τ :=
    ((hasDerivAt_id' τ).const_sub t_f).hasDerivWithinAt.congr_deriv (by ring)
  open scoped Matrix.Norms.Elementwise in
  have hP_rev := ((hP (t_f - τ) (hmaps hτ)).scomp τ hrev hmaps)
  refine (hasDerivWithinAt_toEuclideanCLM hP_rev).congr_deriv ?_
  change toEuclideanCLM (n := ι) (𝕜 := ℝ)
    ((-1 : ℝ) • matrixDRERHS (A (t_f - τ)) (B (t_f - τ)) (R (t_f - τ))⁻¹ (Q (t_f - τ))
      (P (t_f - τ))) = _
  rw [neg_one_smul, adjoint_toEuclideanCLM, conjTranspose_eq_transpose_of_trivial,
    transpose_transpose]
  simp only [← ContinuousLinearMap.mul_def, ← map_mul, ← map_add, ← map_sub]
  congr 1; rw [matrixDRERHS_def]; simp only [Matrix.mul_assoc]; noncomm_ring

/-- **Converse time-reversal bridge from `ODE.IsOperatorRiccatiSolOn` to
`Matrix.IsTimeVaryingMatrixDREOn`**: any operator Riccati solution `Y` on `[0, t_f - t₀]` pulls
back via `(Matrix.toEuclideanCLM).symm (Y (t_f - t))` to a backward matrix DRE solution on
`[t₀, t_f]`. -/
theorem isTimeVaryingMatrixDREOn_of_isOperatorRiccatiSolOn [DecidableEq ι]
    {A Q : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ} {R : ℝ → Matrix κ κ ℝ}
    {Y : ℝ → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)} {t₀ t_f : ℝ}
    (hY : ODE.IsOperatorRiccatiSolOn
      (fun τ ↦ toEuclideanCLM (n := ι) (𝕜 := ℝ) (A (t_f - τ))ᵀ)
      (fun τ ↦ toEuclideanCLM (n := ι) (𝕜 := ℝ) (Q (t_f - τ)))
      (fun τ ↦ toEuclideanCLM (n := ι) (𝕜 := ℝ)
        (B (t_f - τ) * (R (t_f - τ))⁻¹ * (B (t_f - τ))ᵀ))
      Y (Icc 0 (t_f - t₀))) :
    IsTimeVaryingMatrixDREOn A Q B R
      (fun t ↦ (toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm (Y (t_f - t))) t₀ t_f := by
  rw [isTimeVaryingMatrixDREOn_iff]
  intro t ht
  have hmaps : MapsTo (fun u : ℝ ↦ t_f - u) (Icc t₀ t_f) (Icc 0 (t_f - t₀)) :=
    fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hrev : HasDerivWithinAt (fun u : ℝ ↦ t_f - u) (-1 : ℝ) (Icc t₀ t_f) t :=
    ((hasDerivAt_id' t).const_sub t_f).hasDerivWithinAt.congr_deriv (by ring)
  open scoped Matrix.Norms.Elementwise in
  let S : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) →L[ℝ] Matrix ι ι ℝ :=
    (toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm.toAlgEquiv.toLinearEquiv.toLinearMap
      |>.toContinuousLinearMap
  refine (S.hasFDerivAt.comp_hasDerivWithinAt t
    ((hY (t_f - t) (hmaps ht)).scomp t hrev hmaps)).congr_deriv ?_
  change (toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm ((-1 : ℝ) • _) = _
  rw [neg_one_smul, adjoint_toEuclideanCLM, conjTranspose_eq_transpose_of_trivial,
    transpose_transpose]
  simp only [← ContinuousLinearMap.mul_def, map_neg, map_sub, map_add, map_mul,
    StarAlgEquiv.symm_apply_apply, sub_sub_cancel, matrixDRERHS_def, Matrix.mul_assoc]
  noncomm_ring

/-- **Uniqueness of time-varying matrix DRE solutions on `[t₀, t_f]`** given equal terminal values
at `t_f`, continuous `A, B, R`, and invertibility of `R t` on `[t₀, t_f]`. -/
theorem eqOn_Icc_of_isTimeVaryingMatrixDREOn {t₀ t_f : ℝ}
    {A Q : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ} {R : ℝ → Matrix κ κ ℝ}
    {P₁ P₂ : ℝ → Matrix ι ι ℝ}
    (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    (hR : ContinuousOn R (Icc t₀ t_f)) (hR_unit : ∀ t ∈ Icc t₀ t_f, IsUnit (R t))
    (hP₁ : IsTimeVaryingMatrixDREOn A Q B R P₁ t₀ t_f)
    (hP₂ : IsTimeVaryingMatrixDREOn A Q B R P₂ t₀ t_f) (hf : P₁ t_f = P₂ t_f) :
    EqOn P₁ P₂ (Icc t₀ t_f) := by
  classical
  intro t ht
  have heq := ODE.eqOn_Icc_of_isOperatorRiccatiSolOn
    (continuousOn_rev_transpose_toEuclideanCLM hA)
    (continuousOn_rev_B_Rinv_Bt_toEuclideanCLM hB hR hR_unit)
    (isOperatorRiccatiSolOn_toEuclideanCLM hP₁) (isOperatorRiccatiSolOn_toEuclideanCLM hP₂)
    (by simp [hf]) (⟨by linarith [ht.2], by linarith [ht.1]⟩ : t_f - t ∈ Icc 0 (t_f - t₀))
  simpa using congrArg (toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm heq

/-- **Symmetry preservation for time-varying matrix DRE solutions on `[t₀, t_f]`** when `Q t`,
`R t` are symmetric, `R t` is invertible on `[t₀, t_f]`, and `P t_f` is symmetric. -/
theorem isSymm_of_isTimeVaryingMatrixDREOn {t₀ t_f : ℝ}
    {A Q : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ} {R : ℝ → Matrix κ κ ℝ}
    {P : ℝ → Matrix ι ι ℝ}
    (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    (hR : ContinuousOn R (Icc t₀ t_f)) (hR_unit : ∀ t ∈ Icc t₀ t_f, IsUnit (R t))
    (hQ_symm : ∀ t ∈ Icc t₀ t_f, (Q t).IsSymm) (hR_symm : ∀ t ∈ Icc t₀ t_f, (R t).IsSymm)
    (hP : IsTimeVaryingMatrixDREOn A Q B R P t₀ t_f) (hF : (P t_f).IsSymm) :
    ∀ t ∈ Icc t₀ t_f, (P t).IsSymm := by
  classical
  have hmaps : MapsTo (fun u : ℝ ↦ t_f - u) (Icc 0 (t_f - t₀)) (Icc t₀ t_f) :=
    fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hsa := ODE.isSelfAdjoint_of_isOperatorRiccatiSolOn
    (continuousOn_rev_transpose_toEuclideanCLM hA)
    (continuousOn_rev_B_Rinv_Bt_toEuclideanCLM hB hR hR_unit)
    (fun τ hτ ↦ (isSelfAdjoint_toEuclideanCLM_iff _).mpr (hQ_symm _ (hmaps hτ)))
    (fun τ hτ ↦ (isSelfAdjoint_toEuclideanCLM_iff _).mpr
      (isSymm_mul_mul_transpose (B (t_f - τ)) (hR_symm _ (hmaps hτ)).inv))
    (isOperatorRiccatiSolOn_toEuclideanCLM hP)
    (by simpa [isSelfAdjoint_toEuclideanCLM_iff] using hF)
  intro t ht
  simpa [isSelfAdjoint_toEuclideanCLM_iff] using
    hsa (t_f - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- **Positive semidefiniteness preservation for time-varying matrix DRE solutions on
`[t₀, t_f]`** when `Q t ≥ 0`, `R t > 0` on `[t₀, t_f]`, and `P t_f ≥ 0`. -/
theorem posSemidef_of_isTimeVaryingMatrixDREOn {t₀ t_f : ℝ}
    {A Q : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ} {R : ℝ → Matrix κ κ ℝ}
    {P : ℝ → Matrix ι ι ℝ}
    (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    (hR : ContinuousOn R (Icc t₀ t_f)) (hQ_psd : ∀ t ∈ Icc t₀ t_f, (Q t).PosSemidef)
    (hR_pd : ∀ t ∈ Icc t₀ t_f, (R t).PosDef)
    (hP : IsTimeVaryingMatrixDREOn A Q B R P t₀ t_f) (hF : (P t_f).PosSemidef) :
    ∀ t ∈ Icc t₀ t_f, (P t).PosSemidef := by
  classical
  have hmaps : MapsTo (fun u : ℝ ↦ t_f - u) (Icc 0 (t_f - t₀)) (Icc t₀ t_f) :=
    fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hnn := ODE.nonneg_of_isOperatorRiccatiSolOn
    (continuousOn_rev_transpose_toEuclideanCLM hA)
    (continuousOn_rev_B_Rinv_Bt_toEuclideanCLM hB hR fun t ht ↦ (hR_pd t ht).isUnit)
    (fun τ hτ ↦ (nonneg_toEuclideanCLM_iff _).mpr (hQ_psd _ (hmaps hτ)))
    (fun τ hτ ↦ (nonneg_toEuclideanCLM_iff _).mpr
      (posSemidef_mul_mul_transpose (B (t_f - τ)) (hR_pd _ (hmaps hτ)).inv.posSemidef))
    (isOperatorRiccatiSolOn_toEuclideanCLM hP)
    (by simpa [nonneg_toEuclideanCLM_iff] using hF)
  intro t ht
  simpa [nonneg_toEuclideanCLM_iff] using hnn (t_f - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- **Global existence and uniqueness on `[t₀, t_f]` for the time-varying matrix differential
Riccati equation** with continuous coefficients on `[t₀, t_f]`, `Q t ≥ 0`, `R t > 0`, and
terminal condition `F ≥ 0`. -/
theorem existsUnique_isTimeVaryingMatrixDREOn {t₀ t_f : ℝ} (ht : t₀ ≤ t_f)
    {A Q : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ} {R : ℝ → Matrix κ κ ℝ} {F : Matrix ι ι ℝ}
    (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    (hQ : ContinuousOn Q (Icc t₀ t_f)) (hR : ContinuousOn R (Icc t₀ t_f))
    (hQ_psd : ∀ t ∈ Icc t₀ t_f, (Q t).PosSemidef) (hR_pd : ∀ t ∈ Icc t₀ t_f, (R t).PosDef)
    (hF_psd : F.PosSemidef) :
    ∃ P : ℝ → Matrix ι ι ℝ, P t_f = F ∧ IsTimeVaryingMatrixDREOn A Q B R P t₀ t_f ∧
      (∀ t ∈ Icc t₀ t_f, (P t).PosSemidef) ∧
      ∀ P' : ℝ → Matrix ι ι ℝ,
        P' t_f = F → IsTimeVaryingMatrixDREOn A Q B R P' t₀ t_f → EqOn P' P (Icc t₀ t_f) := by
  classical
  let φ : ℝ → ℝ := fun τ ↦ clampIcc t₀ t_f (t_f - τ)
  have hφ_cont : Continuous φ :=
    (continuous_clampIcc t₀ t_f).comp (continuous_const.sub continuous_id)
  have hφ_mem (τ : ℝ) : φ τ ∈ Icc t₀ t_f := clampIcc_mem ht (t_f - τ)
  have hφ_eq {τ : ℝ} (hτ : τ ∈ Icc 0 (t_f - t₀)) : φ τ = t_f - τ :=
    clampIcc_eq ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hB_c := hB.comp_continuous hφ_cont hφ_mem
  have hRinv_c := continuous_matrix_inv_of_isUnit (hR.comp_continuous hφ_cont hφ_mem)
    fun τ ↦ (hR_pd _ (hφ_mem τ)).isUnit
  obtain ⟨Y, hY0, hY_sol, hY_nn⟩ := ODE.exists_nonneg_operatorRiccati_Ici (t₀ := 0)
    (continuous_toEuclideanCLM.comp (continuous_id.matrix_transpose.comp
      (hA.comp_continuous hφ_cont hφ_mem))).continuousOn
    (continuous_toEuclideanCLM.comp (hQ.comp_continuous hφ_cont hφ_mem)).continuousOn
    (continuous_toEuclideanCLM.comp
      ((hB_c.matrix_mul hRinv_c).matrix_mul
        (continuous_id.matrix_transpose.comp hB_c))).continuousOn
    (fun τ _ ↦ (nonneg_toEuclideanCLM_iff _).mpr (hQ_psd _ (hφ_mem τ)))
    (fun τ _ ↦ (nonneg_toEuclideanCLM_iff _).mpr
      (posSemidef_mul_mul_transpose (B (φ τ)) (hR_pd _ (hφ_mem τ)).inv.posSemidef))
    ((nonneg_toEuclideanCLM_iff F).mpr hF_psd)
  have hY_sub : ODE.IsOperatorRiccatiSolOn
      (fun τ ↦ toEuclideanCLM (n := ι) (𝕜 := ℝ) (A (t_f - τ))ᵀ)
      (fun τ ↦ toEuclideanCLM (n := ι) (𝕜 := ℝ) (Q (t_f - τ)))
      (fun τ ↦ toEuclideanCLM (n := ι) (𝕜 := ℝ)
        (B (t_f - τ) * (R (t_f - τ))⁻¹ * (B (t_f - τ))ᵀ)) Y (Icc 0 (t_f - t₀)) :=
    (hY_sol.mono Icc_subset_Ici_self).congr
      (fun τ hτ ↦ by dsimp only [Function.comp_def, id_eq]; rw [hφ_eq hτ])
      (fun τ hτ ↦ by dsimp only [Function.comp_def]; rw [hφ_eq hτ])
      (fun τ hτ ↦ by dsimp only [Function.comp_def, id_eq]; rw [hφ_eq hτ])
      (fun _ _ ↦ rfl)
  let P : ℝ → Matrix ι ι ℝ := fun t ↦ (toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm (Y (t_f - t))
  have hP_end : P t_f = F := by simp only [P, sub_self, hY0, StarAlgEquiv.symm_apply_apply]
  have hP_sol := isTimeVaryingMatrixDREOn_of_isOperatorRiccatiSolOn hY_sub
  refine ⟨P, hP_end, hP_sol, fun t ht' ↦ ?_, fun P' hP'_end hP'_sol ↦
    eqOn_Icc_of_isTimeVaryingMatrixDREOn hA hB hR (fun t ht' ↦ (hR_pd t ht').isUnit)
      hP'_sol hP_sol (hP'_end.trans hP_end.symm)⟩
  simpa only [P, ← nonneg_toEuclideanCLM_iff, StarAlgEquiv.apply_symm_apply] using
    hY_nn (t_f - t) (by simp only [mem_Ici]; linarith [ht'.2])

/-- Canonical solution of the time-varying matrix differential Riccati equation on `[t₀, t_f]`
with terminal value `F`, totalized to `fun _ ↦ F` outside the well-posedness domain. -/
noncomputable def timeVaryingMatrixDRESol (A Q : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (R : ℝ → Matrix κ κ ℝ) (F : Matrix ι ι ℝ) (t₀ t_f : ℝ) : ℝ → Matrix ι ι ℝ := by
  classical
  exact if h : t₀ ≤ t_f ∧ ContinuousOn A (Icc t₀ t_f) ∧ ContinuousOn B (Icc t₀ t_f) ∧
      ContinuousOn Q (Icc t₀ t_f) ∧ ContinuousOn R (Icc t₀ t_f) ∧
      (∀ t ∈ Icc t₀ t_f, (Q t).PosSemidef) ∧ (∀ t ∈ Icc t₀ t_f, (R t).PosDef) ∧ F.PosSemidef
    then Classical.choose (existsUnique_isTimeVaryingMatrixDREOn h.1 h.2.1 h.2.2.1 h.2.2.2.1
      h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2)
    else fun _ ↦ F

/-- Definitional formula for `Matrix.timeVaryingMatrixDRESol`. -/
theorem timeVaryingMatrixDRESol_def (A Q : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (R : ℝ → Matrix κ κ ℝ) (F : Matrix ι ι ℝ) (t₀ t_f : ℝ) :
    timeVaryingMatrixDRESol A Q B R F t₀ t_f = by
      classical
      exact if h : t₀ ≤ t_f ∧ ContinuousOn A (Icc t₀ t_f) ∧ ContinuousOn B (Icc t₀ t_f) ∧
          ContinuousOn Q (Icc t₀ t_f) ∧ ContinuousOn R (Icc t₀ t_f) ∧
          (∀ t ∈ Icc t₀ t_f, (Q t).PosSemidef) ∧ (∀ t ∈ Icc t₀ t_f, (R t).PosDef) ∧ F.PosSemidef
        then Classical.choose (existsUnique_isTimeVaryingMatrixDREOn h.1 h.2.1 h.2.2.1 h.2.2.2.1
          h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2)
        else fun _ ↦ F := rfl

section TimeVaryingDRESolProps

variable {t₀ t_f : ℝ} {A Q : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
  {R : ℝ → Matrix κ κ ℝ} {F : Matrix ι ι ℝ}

/-- Full specification of `Matrix.timeVaryingMatrixDRESol` under well-posedness hypotheses. -/
theorem timeVaryingMatrixDRESol_spec (ht : t₀ ≤ t_f)
    (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    (hQ : ContinuousOn Q (Icc t₀ t_f)) (hR : ContinuousOn R (Icc t₀ t_f))
    (hQ_psd : ∀ t ∈ Icc t₀ t_f, (Q t).PosSemidef) (hR_pd : ∀ t ∈ Icc t₀ t_f, (R t).PosDef)
    (hF_psd : F.PosSemidef) :
    let P := timeVaryingMatrixDRESol A Q B R F t₀ t_f
    P t_f = F ∧ IsTimeVaryingMatrixDREOn A Q B R P t₀ t_f ∧
      (∀ t ∈ Icc t₀ t_f, (P t).PosSemidef) ∧
      ∀ P' : ℝ → Matrix ι ι ℝ,
        P' t_f = F → IsTimeVaryingMatrixDREOn A Q B R P' t₀ t_f → EqOn P' P (Icc t₀ t_f) := by
  classical
  have h : t₀ ≤ t_f ∧ ContinuousOn A (Icc t₀ t_f) ∧ ContinuousOn B (Icc t₀ t_f) ∧
      ContinuousOn Q (Icc t₀ t_f) ∧ ContinuousOn R (Icc t₀ t_f) ∧
      (∀ t ∈ Icc t₀ t_f, (Q t).PosSemidef) ∧ (∀ t ∈ Icc t₀ t_f, (R t).PosDef) ∧ F.PosSemidef :=
    ⟨ht, hA, hB, hQ, hR, hQ_psd, hR_pd, hF_psd⟩
  dsimp only [timeVaryingMatrixDRESol]; rw [dite_eq_left h]
  exact Classical.choose_spec (existsUnique_isTimeVaryingMatrixDREOn h.1 h.2.1 h.2.2.1 h.2.2.2.1
    h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2)

/-- `Matrix.timeVaryingMatrixDRESol` solves `Matrix.IsTimeVaryingMatrixDREOn` on `[t₀, t_f]`. -/
theorem isTimeVaryingMatrixDREOn_timeVaryingMatrixDRESol (ht : t₀ ≤ t_f)
    (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    (hQ : ContinuousOn Q (Icc t₀ t_f)) (hR : ContinuousOn R (Icc t₀ t_f))
    (hQ_psd : ∀ t ∈ Icc t₀ t_f, (Q t).PosSemidef) (hR_pd : ∀ t ∈ Icc t₀ t_f, (R t).PosDef)
    (hF_psd : F.PosSemidef) :
    IsTimeVaryingMatrixDREOn A Q B R (timeVaryingMatrixDRESol A Q B R F t₀ t_f) t₀ t_f :=
  (timeVaryingMatrixDRESol_spec ht hA hB hQ hR hQ_psd hR_pd hF_psd).2.1

/-- `Matrix.timeVaryingMatrixDRESol` attains the terminal matrix `F` at `t_f`. -/
@[simp] theorem timeVaryingMatrixDRESol_end :
    timeVaryingMatrixDRESol A Q B R F t₀ t_f t_f = F := by
  classical
  dsimp only [timeVaryingMatrixDRESol]; split_ifs with h
  · exact (Classical.choose_spec (existsUnique_isTimeVaryingMatrixDREOn h.1 h.2.1 h.2.2.1
      h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2)).1
  · rfl

/-- `Matrix.timeVaryingMatrixDRESol` is positive semidefinite throughout `[t₀, t_f]`. -/
theorem posSemidef_timeVaryingMatrixDRESol (ht : t₀ ≤ t_f)
    (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    (hQ : ContinuousOn Q (Icc t₀ t_f)) (hR : ContinuousOn R (Icc t₀ t_f))
    (hQ_psd : ∀ t ∈ Icc t₀ t_f, (Q t).PosSemidef) (hR_pd : ∀ t ∈ Icc t₀ t_f, (R t).PosDef)
    (hF_psd : F.PosSemidef) :
    ∀ t ∈ Icc t₀ t_f, (timeVaryingMatrixDRESol A Q B R F t₀ t_f t).PosSemidef :=
  (timeVaryingMatrixDRESol_spec ht hA hB hQ hR hQ_psd hR_pd hF_psd).2.2.1

/-- `Matrix.timeVaryingMatrixDRESol` is symmetric throughout `[t₀, t_f]`. -/
theorem isSymm_timeVaryingMatrixDRESol (ht : t₀ ≤ t_f)
    (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    (hQ : ContinuousOn Q (Icc t₀ t_f)) (hR : ContinuousOn R (Icc t₀ t_f))
    (hQ_psd : ∀ t ∈ Icc t₀ t_f, (Q t).PosSemidef) (hR_pd : ∀ t ∈ Icc t₀ t_f, (R t).PosDef)
    (hF_psd : F.PosSemidef) :
    ∀ t ∈ Icc t₀ t_f, (timeVaryingMatrixDRESol A Q B R F t₀ t_f t).IsSymm := fun t ht' ↦
  (posSemidef_timeVaryingMatrixDRESol ht hA hB hQ hR hQ_psd hR_pd hF_psd t ht').isHermitian.isSymm

/-- `Matrix.timeVaryingMatrixDRESol` is continuous on `Set.Icc t₀ t_f`. -/
theorem continuousOn_timeVaryingMatrixDRESol (ht : t₀ ≤ t_f)
    (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    (hQ : ContinuousOn Q (Icc t₀ t_f)) (hR : ContinuousOn R (Icc t₀ t_f))
    (hQ_psd : ∀ t ∈ Icc t₀ t_f, (Q t).PosSemidef) (hR_pd : ∀ t ∈ Icc t₀ t_f, (R t).PosDef)
    (hF_psd : F.PosSemidef) :
    ContinuousOn (timeVaryingMatrixDRESol A Q B R F t₀ t_f) (Icc t₀ t_f) :=
  (isTimeVaryingMatrixDREOn_timeVaryingMatrixDRESol ht hA hB hQ hR hQ_psd hR_pd hF_psd).continuousOn

/-- Uniqueness of `Matrix.timeVaryingMatrixDRESol` on `Set.Icc t₀ t_f`. -/
theorem eqOn_timeVaryingMatrixDRESol (ht : t₀ ≤ t_f)
    (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    (hQ : ContinuousOn Q (Icc t₀ t_f)) (hR : ContinuousOn R (Icc t₀ t_f))
    (hQ_psd : ∀ t ∈ Icc t₀ t_f, (Q t).PosSemidef) (hR_pd : ∀ t ∈ Icc t₀ t_f, (R t).PosDef)
    (hF_psd : F.PosSemidef) {P : ℝ → Matrix ι ι ℝ} (hP_end : P t_f = F)
    (hP : IsTimeVaryingMatrixDREOn A Q B R P t₀ t_f) :
    EqOn P (timeVaryingMatrixDRESol A Q B R F t₀ t_f) (Icc t₀ t_f) :=
  (timeVaryingMatrixDRESol_spec ht hA hB hQ hR hQ_psd hR_pd hF_psd).2.2.2 P hP_end hP

end TimeVaryingDRESolProps

/-- Canonical constant-coefficient matrix DRE solution on `[t₀, t_f]` with `P t_f = F`. -/
noncomputable def matrixDRESol (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (Q : Matrix ι ι ℝ)
    (R : Matrix κ κ ℝ) (F : Matrix ι ι ℝ) (t₀ t_f : ℝ) : ℝ → Matrix ι ι ℝ :=
  timeVaryingMatrixDRESol (fun _ ↦ A) (fun _ ↦ Q) (fun _ ↦ B) (fun _ ↦ R) F t₀ t_f

/-- Definitional formula for `Matrix.matrixDRESol`. -/
theorem matrixDRESol_def (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (Q : Matrix ι ι ℝ)
    (R : Matrix κ κ ℝ) (F : Matrix ι ι ℝ) (t₀ t_f : ℝ) :
    matrixDRESol A B Q R F t₀ t_f =
      timeVaryingMatrixDRESol (fun _ ↦ A) (fun _ ↦ Q) (fun _ ↦ B) (fun _ ↦ R) F t₀ t_f := rfl

section MatrixDRESolProps

variable {t₀ t_f : ℝ} {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {Q : Matrix ι ι ℝ}
  {R : Matrix κ κ ℝ} {F : Matrix ι ι ℝ}

/-- Full specification of `Matrix.matrixDRESol` under `t₀ ≤ t_f`, `Q ≥ 0`, `R > 0`, and `F ≥ 0`. -/
theorem matrixDRESol_spec (ht : t₀ ≤ t_f) (hQ : Q.PosSemidef) (hR : R.PosDef) (hF : F.PosSemidef) :
    let P := matrixDRESol A B Q R F t₀ t_f
    P t_f = F ∧ IsMatrixDREOn A B Q R P t₀ t_f ∧ (∀ t ∈ Icc t₀ t_f, (P t).PosSemidef) ∧
      ∀ P' : ℝ → Matrix ι ι ℝ, P' t_f = F → IsMatrixDREOn A B Q R P' t₀ t_f →
        EqOn P' P (Icc t₀ t_f) :=
  timeVaryingMatrixDRESol_spec ht continuousOn_const continuousOn_const continuousOn_const
    continuousOn_const (fun _ _ ↦ hQ) (fun _ _ ↦ hR) hF

/-- `Matrix.matrixDRESol` solves `Matrix.IsMatrixDREOn` on `[t₀, t_f]`. -/
theorem isMatrixDREOn_matrixDRESol (ht : t₀ ≤ t_f) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hF : F.PosSemidef) : IsMatrixDREOn A B Q R (matrixDRESol A B Q R F t₀ t_f) t₀ t_f :=
  (matrixDRESol_spec ht hQ hR hF).2.1

/-- `Matrix.matrixDRESol` attains the terminal matrix `F` at `t_f`. -/
@[simp] theorem matrixDRESol_end : matrixDRESol A B Q R F t₀ t_f t_f = F :=
  timeVaryingMatrixDRESol_end

/-- `Matrix.matrixDRESol` is positive semidefinite throughout `[t₀, t_f]`. -/
theorem posSemidef_matrixDRESol (ht : t₀ ≤ t_f) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hF : F.PosSemidef) : ∀ t ∈ Icc t₀ t_f, (matrixDRESol A B Q R F t₀ t_f t).PosSemidef :=
  (matrixDRESol_spec ht hQ hR hF).2.2.1

/-- `Matrix.matrixDRESol` is symmetric throughout `[t₀, t_f]`. -/
theorem isSymm_matrixDRESol (ht : t₀ ≤ t_f) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hF : F.PosSemidef) : ∀ t ∈ Icc t₀ t_f, (matrixDRESol A B Q R F t₀ t_f t).IsSymm :=
  fun t ht' ↦ (posSemidef_matrixDRESol ht hQ hR hF t ht').isHermitian.isSymm

/-- `Matrix.matrixDRESol` is continuous on `Set.Icc t₀ t_f`. -/
theorem continuousOn_matrixDRESol (ht : t₀ ≤ t_f) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hF : F.PosSemidef) : ContinuousOn (matrixDRESol A B Q R F t₀ t_f) (Icc t₀ t_f) :=
  (isMatrixDREOn_matrixDRESol ht hQ hR hF).continuousOn

/-- Uniqueness of `Matrix.matrixDRESol` on `Set.Icc t₀ t_f`. -/
theorem eqOn_matrixDRESol (ht : t₀ ≤ t_f) (hQ : Q.PosSemidef) (hR : R.PosDef) (hF : F.PosSemidef)
    {P : ℝ → Matrix ι ι ℝ} (hP_end : P t_f = F) (hP : IsMatrixDREOn A B Q R P t₀ t_f) :
    EqOn P (matrixDRESol A B Q R F t₀ t_f) (Icc t₀ t_f) :=
  (matrixDRESol_spec ht hQ hR hF).2.2.2 P hP_end hP

end MatrixDRESolProps

end WithDecidableEqKappa

end MatrixDRE

/-! ### 2. Backward Linear Matrix Sylvester ODE -/

section BackwardSylvester

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Predicate asserting that `P : ℝ → Matrix ι ι ℝ` solves the backward linear matrix Sylvester ODE
`P'(t) = -(Aᵀ * P t) - P t * (A + B * K t) - Q` on `Set.Icc t₀ t_f`. -/
def IsBackwardSylvesterOn (A Q : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (K : ℝ → Matrix κ ι ℝ)
    (P : ℝ → Matrix ι ι ℝ) (t₀ t_f : ℝ) : Prop :=
  ∀ t ∈ Icc t₀ t_f, HasDerivWithinAt P (-(Aᵀ * P t) - P t * (A + B * K t) - Q) (Icc t₀ t_f) t

/-- Definitional formula for `Matrix.IsBackwardSylvesterOn`. -/
theorem isBackwardSylvesterOn_def (A Q : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (K : ℝ → Matrix κ ι ℝ) (P : ℝ → Matrix ι ι ℝ) (t₀ t_f : ℝ) :
    IsBackwardSylvesterOn A Q B K P t₀ t_f =
      (∀ t ∈ Icc t₀ t_f,
        HasDerivWithinAt P (-(Aᵀ * P t) - P t * (A + B * K t) - Q) (Icc t₀ t_f) t) := rfl

@[simp, grind =]
theorem isBackwardSylvesterOn_iff {A Q : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {K : ℝ → Matrix κ ι ℝ} {P : ℝ → Matrix ι ι ℝ} {t₀ t_f : ℝ} :
    IsBackwardSylvesterOn A Q B K P t₀ t_f ↔
      ∀ t ∈ Icc t₀ t_f,
        HasDerivWithinAt P (-(Aᵀ * P t) - P t * (A + B * K t) - Q) (Icc t₀ t_f) t := Iff.rfl

/-- Every solution of `Matrix.IsBackwardSylvesterOn` is continuous on `Set.Icc t₀ t_f`. -/
theorem IsBackwardSylvesterOn.continuousOn {A Q : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {K : ℝ → Matrix κ ι ℝ} {P : ℝ → Matrix ι ι ℝ} {t₀ t_f : ℝ}
    (hP : IsBackwardSylvesterOn A Q B K P t₀ t_f) : ContinuousOn P (Icc t₀ t_f) := by
  open scoped Matrix.Norms.Elementwise in exact fun t ht ↦ (hP t ht).continuousWithinAt

/-- Subset monotonicity for `Matrix.IsBackwardSylvesterOn` on nested closed intervals. -/
theorem IsBackwardSylvesterOn.mono {A Q : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {K : ℝ → Matrix κ ι ℝ} {P : ℝ → Matrix ι ι ℝ} {t₀ t_f t₀' t_f' : ℝ}
    (hP : IsBackwardSylvesterOn A Q B K P t₀ t_f) (hsub : Icc t₀' t_f' ⊆ Icc t₀ t_f) :
    IsBackwardSylvesterOn A Q B K P t₀' t_f' := by
  open scoped Matrix.Norms.Elementwise in exact fun t ht ↦ (hP t (hsub ht)).mono hsub

private noncomputable def sylvOpRev (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (K : ℝ → Matrix κ ι ℝ)
    (t_f τ : ℝ) :
    let _ := Matrix.normedAddCommGroup (m := ι) (n := ι) (α := ℝ)
    let _ := Matrix.normedSpace (R := ℝ) (m := ι) (n := ι) (α := ℝ)
    Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
  let _ := Matrix.normedAddCommGroup (m := ι) (n := ι) (α := ℝ)
  let _ := Matrix.normedSpace (R := ℝ) (m := ι) (n := ι) (α := ℝ)
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ Aᵀ * X + X * (A + B * K (t_f - τ))
      map_add' := fun X Y ↦ by simp only [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun c X ↦ by
        simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_add] }

private lemma continuousOn_sylvOpRev (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    {K : ℝ → Matrix κ ι ℝ} {t₀ t_f : ℝ} (hK : ContinuousOn K (Icc t₀ t_f)) :
    let _ := Matrix.normedAddCommGroup (m := ι) (n := ι) (α := ℝ)
    let _ := Matrix.normedSpace (R := ℝ) (m := ι) (n := ι) (α := ℝ)
    ContinuousOn (sylvOpRev A B K t_f) (Icc 0 (t_f - t₀)) := by
  open scoped Matrix.Norms.Elementwise in
  let rightCLM : Matrix ι ι ℝ →L[ℝ] (Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ LinearMap.toContinuousLinearMap
          { toFun := fun X ↦ X * M
            map_add' := fun X Y ↦ Matrix.add_mul X Y M
            map_smul' := fun c X ↦ Matrix.smul_mul c X M }
        map_add' := fun M N ↦ ContinuousLinearMap.ext fun X ↦ Matrix.mul_add X M N
        map_smul' := fun c M ↦ ContinuousLinearMap.ext fun X ↦ Matrix.mul_smul X c M }
  let leftCLM : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ Aᵀ * X
        map_add' := fun X Y ↦ Matrix.mul_add Aᵀ X Y
        map_smul' := fun c X ↦ Matrix.mul_smul Aᵀ c X }
  have hcont : ContinuousOn (fun τ ↦ leftCLM + rightCLM (A + B * K (t_f - τ)))
      (Icc 0 (t_f - t₀)) :=
    continuousOn_const.add (rightCLM.continuous.comp_continuousOn <|
      continuousOn_const.add <| continuousOn_matrix_mul continuousOn_const <|
        hK.comp (continuous_const.sub continuous_id).continuousOn
          fun _ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
  exact hcont.congr fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl

/-- **Uniqueness for the backward linear matrix Sylvester ODE** on `Set.Icc t₀ t_f`. -/
theorem eqOn_Icc_of_isBackwardSylvesterOn {t₀ t_f : ℝ}
    {A Q : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {K : ℝ → Matrix κ ι ℝ}
    {P₁ P₂ : ℝ → Matrix ι ι ℝ} (hK : ContinuousOn K (Icc t₀ t_f))
    (hP₁ : IsBackwardSylvesterOn A Q B K P₁ t₀ t_f)
    (hP₂ : IsBackwardSylvesterOn A Q B K P₂ t₀ t_f) (hf : P₁ t_f = P₂ t_f) :
    EqOn P₁ P₂ (Icc t₀ t_f) := by
  open scoped Matrix.Norms.Elementwise in
  have hmaps : MapsTo (fun τ : ℝ ↦ t_f - τ) (Icc 0 (t_f - t₀)) (Icc t₀ t_f) :=
    fun τ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hrev_deriv {P : ℝ → Matrix ι ι ℝ} (hP : IsBackwardSylvesterOn A Q B K P t₀ t_f) :
      ∀ τ ∈ Icc 0 (t_f - t₀),
        HasDerivWithinAt (fun u ↦ P (t_f - u)) (sylvOpRev A B K t_f τ (P (t_f - τ)) + Q)
          (Icc 0 (t_f - t₀)) τ := fun τ hτ ↦ by
    have hd : HasDerivWithinAt (fun u : ℝ ↦ t_f - u) (-1 : ℝ) (Icc 0 (t_f - t₀)) τ :=
      ((hasDerivAt_id' τ).const_sub t_f).hasDerivWithinAt.congr_deriv (by ring)
    refine ((hP (t_f - τ) (hmaps hτ)).scomp τ hd hmaps).congr_deriv ?_
    change (-1 : ℝ) • (-(Aᵀ * P (t_f - τ)) - P (t_f - τ) * (A + B * K (t_f - τ)) - Q) =
      (Aᵀ * P (t_f - τ) + P (t_f - τ) * (A + B * K (t_f - τ))) + Q
    rw [neg_one_smul]; abel
  intro t ht
  simpa using ODE.eqOn_Icc_of_hasDerivWithinAt_linear (continuousOn_sylvOpRev A B hK)
    (hrev_deriv hP₁) (hrev_deriv hP₂) (by simp [hf])
    (⟨by linarith [ht.2], by linarith [ht.1]⟩ : t_f - t ∈ Icc 0 (t_f - t₀))

/-- **Existence and uniqueness for the backward linear matrix Sylvester ODE** on `[t₀, t_f]` with
terminal condition `P t_f = F`. -/
theorem existsUnique_isBackwardSylvesterOn {t₀ t_f : ℝ} (ht : t₀ ≤ t_f)
    {A Q : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {K : ℝ → Matrix κ ι ℝ}
    (hK : ContinuousOn K (Icc t₀ t_f)) (F : Matrix ι ι ℝ) :
    ∃ P : ℝ → Matrix ι ι ℝ, P t_f = F ∧ IsBackwardSylvesterOn A Q B K P t₀ t_f ∧
      ∀ P' : ℝ → Matrix ι ι ℝ,
        P' t_f = F → IsBackwardSylvesterOn A Q B K P' t₀ t_f → EqOn P' P (Icc t₀ t_f) := by
  open scoped Matrix.Norms.Elementwise in
  obtain ⟨Y, hY0, hY_deriv, -⟩ := ODE.exists_hasDerivWithinAt_linear_Icc (sub_nonneg.mpr ht)
    (continuousOn_sylvOpRev A B hK) (continuousOn_const (c := Q)) F
  let P : ℝ → Matrix ι ι ℝ := fun t ↦ Y (t_f - t)
  have hP_end : P t_f = F := by simp [P, hY0]
  have hP_sol : IsBackwardSylvesterOn A Q B K P t₀ t_f := by
    rw [isBackwardSylvesterOn_iff]; intro t ht'
    have hmaps_fwd : MapsTo (fun u : ℝ ↦ t_f - u) (Icc t₀ t_f) (Icc 0 (t_f - t₀)) :=
      fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hd : HasDerivWithinAt (fun u : ℝ ↦ t_f - u) (-1 : ℝ) (Icc t₀ t_f) t :=
      ((hasDerivAt_id' t).const_sub t_f).hasDerivWithinAt.congr_deriv (by ring)
    refine ((hY_deriv (t_f - t) (hmaps_fwd ht')).scomp t hd hmaps_fwd).congr_deriv ?_
    change (-1 : ℝ) • ((Aᵀ * Y (t_f - t) + Y (t_f - t) * (A + B * K (t_f - (t_f - t)))) + Q) =
      -(Aᵀ * P t) - P t * (A + B * K t) - Q
    rw [sub_sub_cancel, neg_one_smul]; dsimp only [P]; abel
  refine ⟨P, hP_end, hP_sol, fun P' hP'_end hP'_sol ↦
    eqOn_Icc_of_isBackwardSylvesterOn hK hP'_sol hP_sol (hP'_end.trans hP_end.symm)⟩

/-- Canonical solution of the backward linear matrix Sylvester ODE on `[t₀, t_f]` with terminal
value `F`, totalized to `fun _ ↦ F` outside the well-posedness domain. -/
noncomputable def backwardSylvesterSol (A Q : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (K : ℝ → Matrix κ ι ℝ) (F : Matrix ι ι ℝ) (t₀ t_f : ℝ) : ℝ → Matrix ι ι ℝ := by
  classical
  exact if h : t₀ ≤ t_f ∧ ContinuousOn K (Icc t₀ t_f) then
    Classical.choose (existsUnique_isBackwardSylvesterOn h.1 (A := A) (Q := Q) (B := B) h.2 F)
  else fun _ ↦ F

/-- Definitional formula for `Matrix.backwardSylvesterSol`. -/
theorem backwardSylvesterSol_def (A Q : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (K : ℝ → Matrix κ ι ℝ) (F : Matrix ι ι ℝ) (t₀ t_f : ℝ) :
    backwardSylvesterSol A Q B K F t₀ t_f = by
      classical
      exact if h : t₀ ≤ t_f ∧ ContinuousOn K (Icc t₀ t_f) then
        Classical.choose (existsUnique_isBackwardSylvesterOn h.1 (A := A) (Q := Q) (B := B) h.2 F)
      else fun _ ↦ F := rfl

section BackwardSylvesterSolProps

variable {t₀ t_f : ℝ} {A Q : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
  {K : ℝ → Matrix κ ι ℝ} {F : Matrix ι ι ℝ}

/-- Full specification of `Matrix.backwardSylvesterSol` under `t₀ ≤ t_f` and continuous `K`. -/
theorem backwardSylvesterSol_spec (ht : t₀ ≤ t_f) (hK : ContinuousOn K (Icc t₀ t_f)) :
    let P := backwardSylvesterSol A Q B K F t₀ t_f
    P t_f = F ∧ IsBackwardSylvesterOn A Q B K P t₀ t_f ∧
      ∀ P' : ℝ → Matrix ι ι ℝ,
        P' t_f = F → IsBackwardSylvesterOn A Q B K P' t₀ t_f → EqOn P' P (Icc t₀ t_f) := by
  classical
  have h : t₀ ≤ t_f ∧ ContinuousOn K (Icc t₀ t_f) := ⟨ht, hK⟩
  dsimp only [backwardSylvesterSol]; rw [dite_eq_left h]
  exact Classical.choose_spec
    (existsUnique_isBackwardSylvesterOn h.1 (A := A) (Q := Q) (B := B) h.2 F)

/-- `Matrix.backwardSylvesterSol` solves `Matrix.IsBackwardSylvesterOn` on `[t₀, t_f]`. -/
theorem isBackwardSylvesterOn_backwardSylvesterSol (ht : t₀ ≤ t_f)
    (hK : ContinuousOn K (Icc t₀ t_f)) :
    IsBackwardSylvesterOn A Q B K (backwardSylvesterSol A Q B K F t₀ t_f) t₀ t_f :=
  (backwardSylvesterSol_spec ht hK).2.1

/-- `Matrix.backwardSylvesterSol` attains the terminal matrix `F` at `t_f`. -/
@[simp]
theorem backwardSylvesterSol_end : backwardSylvesterSol A Q B K F t₀ t_f t_f = F := by
  classical
  dsimp only [backwardSylvesterSol]
  split_ifs with h
  · exact (Classical.choose_spec
      (existsUnique_isBackwardSylvesterOn h.1 (A := A) (Q := Q) (B := B) h.2 F)).1
  · rfl

/-- `Matrix.backwardSylvesterSol` is continuous on `Set.Icc t₀ t_f`. -/
theorem continuousOn_backwardSylvesterSol (ht : t₀ ≤ t_f) (hK : ContinuousOn K (Icc t₀ t_f)) :
    ContinuousOn (backwardSylvesterSol A Q B K F t₀ t_f) (Icc t₀ t_f) :=
  (isBackwardSylvesterOn_backwardSylvesterSol ht hK).continuousOn

/-- Any solution of `Matrix.IsBackwardSylvesterOn` on `[t₀, t_f]` with terminal value `F`
coincides with `Matrix.backwardSylvesterSol` on `Set.Icc t₀ t_f`. -/
theorem eqOn_backwardSylvesterSol (ht : t₀ ≤ t_f) (hK : ContinuousOn K (Icc t₀ t_f))
    {P : ℝ → Matrix ι ι ℝ} (hP_end : P t_f = F) (hP : IsBackwardSylvesterOn A Q B K P t₀ t_f) :
    EqOn P (backwardSylvesterSol A Q B K F t₀ t_f) (Icc t₀ t_f) :=
  (backwardSylvesterSol_spec ht hK).2.2 P hP_end hP

end BackwardSylvesterSolProps

/-- **Reduction from backward Sylvester ODE to constant-coefficient DRE**: if `P` solves
`IsBackwardSylvesterOn A Q B K P t₀ t_f`, `R` is invertible, and `Bᵀ * P t = -R * K t` on
`Set.Icc t₀ t_f`, then `P` solves `IsMatrixDREOn A B Q R P t₀ t_f`. -/
theorem isMatrixDREOn_of_isBackwardSylvesterOn [DecidableEq κ]
    {A Q : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    {K : ℝ → Matrix κ ι ℝ} {P : ℝ → Matrix ι ι ℝ} {t₀ t_f : ℝ}
    (hR : IsUnit R) (hP : IsBackwardSylvesterOn A Q B K P t₀ t_f)
    (hK : ∀ t ∈ Icc t₀ t_f, Bᵀ * P t = -R * K t) :
    IsMatrixDREOn A B Q R P t₀ t_f := by
  rw [isMatrixDREOn_iff]
  intro t ht
  have hKt : K t = -(R⁻¹ * (Bᵀ * P t)) := by
    have hmul := congrArg (R⁻¹ * ·) (hK t ht)
    rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc R⁻¹ R (K t),
      Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hR), Matrix.one_mul] at hmul
    rw [hmul, neg_neg]
  open scoped Matrix.Norms.Elementwise in
  refine (hP t ht).congr_deriv ?_
  rw [hKt, matrixDRERHS_def]
  simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.mul_assoc]; abel

/-- Any backward Sylvester solution satisfying `Bᵀ * P t = -R * K t` on `[t₀, t_f]` and `P t_f = F`
agrees with the canonical DRE solution `Matrix.matrixDRESol A B Q R F t₀ t_f` on `Set.Icc t₀ t_f`.
-/
theorem eqOn_matrixDRESol_of_isBackwardSylvesterOn [DecidableEq κ] {t₀ t_f : ℝ} (ht : t₀ ≤ t_f)
    {A Q : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    {K : ℝ → Matrix κ ι ℝ} {P : ℝ → Matrix ι ι ℝ} {F : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hF : F.PosSemidef)
    (hP : IsBackwardSylvesterOn A Q B K P t₀ t_f)
    (hK : ∀ t ∈ Icc t₀ t_f, Bᵀ * P t = -R * K t) (hPf : P t_f = F) :
    EqOn P (matrixDRESol A B Q R F t₀ t_f) (Icc t₀ t_f) :=
  eqOn_matrixDRESol ht hQ hR hF hPf (isMatrixDREOn_of_isBackwardSylvesterOn hR.isUnit hP hK)

end BackwardSylvester

/-! ### 3. Continuous-Time Finite-Horizon LQR Completion of Squares and Optimality -/

section FiniteHorizonLQR

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The finite-horizon continuous-time LQR cost functional
`x(t_f)ᵀ F x(t_f) + ∫ t in t₀..t_f, (x(t)ᵀ Q(t) x(t) + u(t)ᵀ R(t) u(t))`. -/
noncomputable def lqrContinuousCost (Q : ℝ → Matrix ι ι ℝ) (R : ℝ → Matrix κ κ ℝ)
    (F : Matrix ι ι ℝ) (t₀ t_f : ℝ) (x : ℝ → ι → ℝ) (u : ℝ → κ → ℝ) : ℝ :=
  x t_f ⬝ᵥ (F *ᵥ x t_f) + ∫ t in t₀..t_f, (x t ⬝ᵥ (Q t *ᵥ x t) + u t ⬝ᵥ (R t *ᵥ u t))

/-- Definitional formula for `Matrix.lqrContinuousCost`. -/
theorem lqrContinuousCost_def (Q : ℝ → Matrix ι ι ℝ) (R : ℝ → Matrix κ κ ℝ)
    (F : Matrix ι ι ℝ) (t₀ t_f : ℝ) (x : ℝ → ι → ℝ) (u : ℝ → κ → ℝ) :
    lqrContinuousCost Q R F t₀ t_f x u =
      x t_f ⬝ᵥ (F *ᵥ x t_f) + ∫ t in t₀..t_f, (x t ⬝ᵥ (Q t *ᵥ x t) + u t ⬝ᵥ (R t *ᵥ u t)) := rfl

@[simp, grind =]
theorem lqrContinuousCost_same (Q : ℝ → Matrix ι ι ℝ) (R : ℝ → Matrix κ κ ℝ)
    (F : Matrix ι ι ℝ) (t₀ : ℝ) (x : ℝ → ι → ℝ) (u : ℝ → κ → ℝ) :
    lqrContinuousCost Q R F t₀ t₀ x u = x t₀ ⬝ᵥ (F *ᵥ x t₀) := by simp [lqrContinuousCost_def]

/-- Predicate asserting that `x : ℝ → ι → ℝ` solves the controlled linear state equation
`x'(t) = A(t) *ᵥ x(t) + B(t) *ᵥ u(t)` within `Set.Icc t₀ t_f`. -/
def IsControlledStateTrajectoryOn (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (x : ℝ → ι → ℝ) (u : ℝ → κ → ℝ) (t₀ t_f : ℝ) : Prop :=
  ∀ t ∈ Icc t₀ t_f, HasDerivWithinAt x (A t *ᵥ x t + B t *ᵥ u t) (Icc t₀ t_f) t

/-- Definitional formula for `Matrix.IsControlledStateTrajectoryOn`. -/
theorem isControlledStateTrajectoryOn_def (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (x : ℝ → ι → ℝ) (u : ℝ → κ → ℝ) (t₀ t_f : ℝ) :
    IsControlledStateTrajectoryOn A B x u t₀ t_f =
      (∀ t ∈ Icc t₀ t_f, HasDerivWithinAt x (A t *ᵥ x t + B t *ᵥ u t) (Icc t₀ t_f) t) := rfl

@[simp, grind =]
theorem isControlledStateTrajectoryOn_iff {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    {x : ℝ → ι → ℝ} {u : ℝ → κ → ℝ} {t₀ t_f : ℝ} :
    IsControlledStateTrajectoryOn A B x u t₀ t_f ↔
      ∀ t ∈ Icc t₀ t_f, HasDerivWithinAt x (A t *ᵥ x t + B t *ᵥ u t) (Icc t₀ t_f) t := Iff.rfl

/-- Every trajectory satisfying `Matrix.IsControlledStateTrajectoryOn` is continuous on
`Set.Icc t₀ t_f`. -/
theorem IsControlledStateTrajectoryOn.continuousOn {A : ℝ → Matrix ι ι ℝ}
    {B : ℝ → Matrix ι κ ℝ} {x : ℝ → ι → ℝ} {u : ℝ → κ → ℝ} {t₀ t_f : ℝ}
    (hx : IsControlledStateTrajectoryOn A B x u t₀ t_f) : ContinuousOn x (Icc t₀ t_f) :=
  fun t ht ↦ (hx t ht).continuousWithinAt

/-- Subset monotonicity for `Matrix.IsControlledStateTrajectoryOn` on nested closed intervals. -/
theorem IsControlledStateTrajectoryOn.mono {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    {x : ℝ → ι → ℝ} {u : ℝ → κ → ℝ} {t₀ t_f t₀' t_f' : ℝ}
    (hx : IsControlledStateTrajectoryOn A B x u t₀ t_f) (hsub : Icc t₀' t_f' ⊆ Icc t₀ t_f) :
    IsControlledStateTrajectoryOn A B x u t₀' t_f' :=
  fun t ht ↦ (hx t (hsub ht)).mono hsub

section WithDecidableEqKappa

variable [DecidableEq κ]

/-- The optimal continuous-time LQR state-feedback control law `-(R⁻¹ * Bᵀ * P *ᵥ x)`. -/
noncomputable def lqrContinuousFeedback (B : Matrix ι κ ℝ) (R : Matrix κ κ ℝ)
    (P : Matrix ι ι ℝ) (x : ι → ℝ) : κ → ℝ :=
  -((R⁻¹ * Bᵀ * P) *ᵥ x)

/-- Definitional formula for `Matrix.lqrContinuousFeedback`. -/
theorem lqrContinuousFeedback_def (B : Matrix ι κ ℝ) (R : Matrix κ κ ℝ)
    (P : Matrix ι ι ℝ) (x : ι → ℝ) :
    lqrContinuousFeedback B R P x = -((R⁻¹ * Bᵀ * P) *ᵥ x) := rfl

@[simp, grind =]
theorem lqrContinuousFeedback_apply (B : Matrix ι κ ℝ) (R : Matrix κ κ ℝ)
    (P : Matrix ι ι ℝ) (x : ι → ℝ) (j : κ) :
    lqrContinuousFeedback B R P x j = -(((R⁻¹ * Bᵀ * P) *ᵥ x) j) := rfl

@[simp]
theorem lqrContinuousFeedback_zero (B : Matrix ι κ ℝ) (R : Matrix κ κ ℝ) (P : Matrix ι ι ℝ) :
    lqrContinuousFeedback B R P 0 = 0 := by simp [lqrContinuousFeedback_def]

private lemma continuousOn_lqrContinuousFeedback {B : ℝ → Matrix ι κ ℝ} {R : ℝ → Matrix κ κ ℝ}
    {P : ℝ → Matrix ι ι ℝ} {x : ℝ → ι → ℝ} {t₀ t_f : ℝ}
    (hB : ContinuousOn B (Icc t₀ t_f)) (hR : ContinuousOn R (Icc t₀ t_f))
    (hR_unit : ∀ t ∈ Icc t₀ t_f, IsUnit (R t)) (hP : ContinuousOn P (Icc t₀ t_f))
    (hx : ContinuousOn x (Icc t₀ t_f)) :
    ContinuousOn (fun t ↦ lqrContinuousFeedback (B t) (R t) (P t) (x t)) (Icc t₀ t_f) := by
  simp only [lqrContinuousFeedback_def]
  exact (continuousOn_matrix_mulVec
    (continuousOn_matrix_mul
      (continuousOn_matrix_mul (continuousOn_matrix_inv_of_isUnit hR hR_unit)
        (continuous_id.matrix_transpose.comp_continuousOn hB)) hP) hx).neg

private lemma pointwise_lqr_completion_of_squares (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Q : Matrix ι ι ℝ) {R : Matrix κ κ ℝ} {P : Matrix ι ι ℝ}
    (hR : R.PosDef) (hP : P.IsSymm) (x : ι → ℝ) (u : κ → ℝ) :
    (x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u)) +
        (2 * ((A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ x)) + x ⬝ᵥ (matrixDRERHS A B R⁻¹ Q P *ᵥ x)) =
      (u - lqrContinuousFeedback B R P x) ⬝ᵥ (R *ᵥ (u - lqrContinuousFeedback B R P x)) := by
  set uStar := lqrContinuousFeedback B R P x
  have hRu : R *ᵥ uStar = -(Bᵀ *ᵥ (P *ᵥ x)) := by
    dsimp only [uStar]
    rw [lqrContinuousFeedback_def, mulVec_neg, mulVec_mulVec, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hR.isUnit),
      Matrix.one_mul, mulVec_mulVec]
  have hcross : u ⬝ᵥ (R *ᵥ uStar) = -((B *ᵥ u) ⬝ᵥ (P *ᵥ x)) := by
    rw [hRu, dotProduct_neg, dotProduct_comm u _, transpose_mulVec_dotProduct, dotProduct_comm]
  have hquad : uStar ⬝ᵥ (R *ᵥ uStar) = x ⬝ᵥ ((P * B * R⁻¹ * Bᵀ * P) *ᵥ x) := by
    rw [hRu]; dsimp only [uStar]
    rw [lqrContinuousFeedback_def, neg_dotProduct, dotProduct_neg, neg_neg,
      dotProduct_comm _ (Bᵀ *ᵥ (P *ᵥ x)), transpose_mulVec_dotProduct, dotProduct_comm,
      dotProduct_mulVec_symm hP]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  have hAx1 : x ⬝ᵥ ((Aᵀ * P) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
    rw [← mulVec_mulVec, dotProduct_comm x _, transpose_mulVec_dotProduct, dotProduct_comm]
  have hAx2 : x ⬝ᵥ ((P * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
    rw [← mulVec_mulVec, dotProduct_mulVec_symm hP]
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_mulVec_symm hR.isHermitian.isSymm uStar u, hcross, hquad,
    matrixDRERHS_def, sub_mulVec, add_mulVec, sub_mulVec, neg_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_sub, dotProduct_neg, add_dotProduct, hAx1, hAx2]
  ring

section LQROptimalityProps

variable {A Q : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ} {R : ℝ → Matrix κ κ ℝ}
  {P : ℝ → Matrix ι ι ℝ} {F : Matrix ι ι ℝ} {t₀ t_f : ℝ}

/-- **Continuous-time finite-horizon LQR completion-of-squares identity**: for `t₀ ≤ t_f`, along
any controlled state trajectory `(x, u)` with continuous `u` and DRE solution `P` with
`P t_f = F` (assuming `A, B, Q, R` continuous, `Q t` and `F` symmetric, and `R t > 0` on
`[t₀, t_f]`), the cost splits into `x t₀ ⬝ᵥ (P t₀ *ᵥ x t₀)` plus the quadratic feedback
residual integral. -/
theorem lqrContinuousCost_eq_completion_of_squares {x : ℝ → ι → ℝ} {u : ℝ → κ → ℝ} (ht : t₀ ≤ t_f)
    (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    (hQ : ContinuousOn Q (Icc t₀ t_f)) (hR : ContinuousOn R (Icc t₀ t_f))
    (hQ_symm : ∀ t ∈ Icc t₀ t_f, (Q t).IsSymm) (hR_pd : ∀ t ∈ Icc t₀ t_f, (R t).PosDef)
    (hF_symm : F.IsSymm) (hP : IsTimeVaryingMatrixDREOn A Q B R P t₀ t_f) (hPf : P t_f = F)
    (hx : IsControlledStateTrajectoryOn A B x u t₀ t_f) (hu : ContinuousOn u (Icc t₀ t_f)) :
    lqrContinuousCost Q R F t₀ t_f x u =
      x t₀ ⬝ᵥ (P t₀ *ᵥ x t₀) +
        ∫ t in t₀..t_f,
          (u t - lqrContinuousFeedback (B t) (R t) (P t) (x t)) ⬝ᵥ
            (R t *ᵥ (u t - lqrContinuousFeedback (B t) (R t) (P t) (x t))) := by
  have hP_symm := isSymm_of_isTimeVaryingMatrixDREOn hA hB hR
    (fun t ht' ↦ (hR_pd t ht').isUnit) hQ_symm
    (fun t ht' ↦ (hR_pd t ht').isHermitian.isSymm) hP (hPf ▸ hF_symm)
  have hx_cont := hx.continuousOn
  have huStar_cont := continuousOn_lqrContinuousFeedback hB hR
    (fun t ht' ↦ (hR_pd t ht').isUnit) hP.continuousOn hx_cont
  have hint_stage : IntervalIntegrable
      (fun t ↦ x t ⬝ᵥ (Q t *ᵥ x t) + u t ⬝ᵥ (R t *ᵥ u t)) volume t₀ t_f :=
    ((continuousOn_dotProduct hx_cont (continuousOn_matrix_mulVec hQ hx_cont)).add
      (continuousOn_dotProduct hu (continuousOn_matrix_mulVec hR hu))).intervalIntegrable_of_Icc ht
  have hint_res : IntervalIntegrable
      (fun t ↦ (u t - lqrContinuousFeedback (B t) (R t) (P t) (x t)) ⬝ᵥ
        (R t *ᵥ (u t - lqrContinuousFeedback (B t) (R t) (P t) (x t)))) volume t₀ t_f :=
    (continuousOn_dotProduct (hu.sub huStar_cont)
      (continuousOn_matrix_mulVec hR (hu.sub huStar_cont))).intervalIntegrable_of_Icc ht
  let φ : ℝ → ℝ := fun t ↦ x t ⬝ᵥ (P t *ᵥ x t)
  have hφ_deriv : ∀ t ∈ Icc t₀ t_f, HasDerivWithinAt φ
      ((u t - lqrContinuousFeedback (B t) (R t) (P t) (x t)) ⬝ᵥ
          (R t *ᵥ (u t - lqrContinuousFeedback (B t) (R t) (P t) (x t))) -
        (x t ⬝ᵥ (Q t *ᵥ x t) + u t ⬝ᵥ (R t *ᵥ u t))) (Icc t₀ t_f) t := fun t ht' ↦ by
    refine (hasDerivWithinAt_quadForm_curve (hP_symm t ht') (hx t ht') (hP t ht')).congr_deriv ?_
    have hid := pointwise_lqr_completion_of_squares (A t) (B t) (Q t) (hR_pd t ht')
      (hP_symm t ht') (x t) (u t)
    linarith
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
    (fun t ht' ↦ (hφ_deriv t ht').continuousWithinAt)
    (fun t ht' ↦ ((hφ_deriv t (Ioo_subset_Icc_self ht')).hasDerivAt
      (Icc_mem_nhds ht'.1 ht'.2)).hasDerivWithinAt)
    (hint_res.sub hint_stage)
  rw [intervalIntegral.integral_sub hint_res hint_stage] at hftc
  simp only [φ, hPf] at hftc
  rw [lqrContinuousCost_def]; linarith

/-- **Existence and uniqueness of the closed-loop optimal state trajectory** solving
`x' t = A t *ᵥ x t + B t *ᵥ lqrContinuousFeedback (B t) (R t) (P t) (x t)` on `Set.Icc t₀ t_f`
with `x t₀ = x₀`, via `ODE.exists_hasDerivWithinAt_linear_Icc` and
`ODE.eqOn_Icc_of_hasDerivWithinAt_linear`. -/
theorem existsUnique_lqrClosedLoopTrajectoryOn (ht : t₀ ≤ t_f)
    (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    (hR : ContinuousOn R (Icc t₀ t_f)) (hR_pd : ∀ t ∈ Icc t₀ t_f, (R t).PosDef)
    (hP : ContinuousOn P (Icc t₀ t_f)) (x₀ : ι → ℝ) :
    ∃ xStar : ℝ → ι → ℝ, xStar t₀ = x₀ ∧
      IsControlledStateTrajectoryOn A B xStar
        (fun t ↦ lqrContinuousFeedback (B t) (R t) (P t) (xStar t)) t₀ t_f ∧
      ContinuousOn (fun t ↦ lqrContinuousFeedback (B t) (R t) (P t) (xStar t)) (Icc t₀ t_f) ∧
      ∀ x : ℝ → ι → ℝ, x t₀ = x₀ →
        IsControlledStateTrajectoryOn A B x
          (fun t ↦ lqrContinuousFeedback (B t) (R t) (P t) (x t)) t₀ t_f →
        EqOn x xStar (Icc t₀ t_f) := by
  have hRinv := continuousOn_matrix_inv_of_isUnit hR fun t ht' ↦ (hR_pd t ht').isUnit
  let A_cl : ℝ → Matrix ι ι ℝ := fun t ↦ A t - B t * (R t)⁻¹ * (B t)ᵀ * P t
  have hA_cl : ContinuousOn A_cl (Icc t₀ t_f) :=
    hA.sub (continuousOn_matrix_mul
      (continuousOn_matrix_mul (continuousOn_matrix_mul hB hRinv)
        (continuous_id.matrix_transpose.comp_continuousOn hB)) hP)
  let mulVecCLM : Matrix ι ι ℝ →L[ℝ] ((ι → ℝ) →L[ℝ] (ι → ℝ)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)
        map_add' := fun M N ↦ ContinuousLinearMap.ext fun z ↦ Matrix.add_mulVec M N z
        map_smul' := fun c M ↦ ContinuousLinearMap.ext fun z ↦ Matrix.smul_mulVec c M z }
  let L : ℝ → ((ι → ℝ) →L[ℝ] (ι → ℝ)) := fun t ↦ mulVecCLM (A_cl t)
  have hL : ContinuousOn L (Icc t₀ t_f) := mulVecCLM.continuous.comp_continuousOn hA_cl
  obtain ⟨xStar, hx₀, hx_deriv, -⟩ := ODE.exists_hasDerivWithinAt_linear_Icc ht hL
    (continuousOn_const (c := (0 : ι → ℝ))) x₀
  have hrew (x : ℝ → ι → ℝ) (t : ℝ) :
      L t (x t) + 0 = A t *ᵥ x t + B t *ᵥ lqrContinuousFeedback (B t) (R t) (P t) (x t) := by
    change (A t - B t * (R t)⁻¹ * (B t)ᵀ * P t) *ᵥ x t + 0 = _
    simp only [sub_eq_add_neg, lqrContinuousFeedback_def, Matrix.add_mulVec, Matrix.neg_mulVec,
      Matrix.mulVec_neg, Matrix.mul_assoc, Matrix.mulVec_mulVec, add_zero]
  have hx_traj : IsControlledStateTrajectoryOn A B xStar
      (fun t ↦ lqrContinuousFeedback (B t) (R t) (P t) (xStar t)) t₀ t_f := fun t ht' ↦
    (hx_deriv t ht').congr_deriv (hrew xStar t)
  exact ⟨xStar, hx₀, hx_traj,
    continuousOn_lqrContinuousFeedback hB hR (fun t ht' ↦ (hR_pd t ht').isUnit) hP
      hx_traj.continuousOn,
    fun x hx0 hx_traj' ↦ ODE.eqOn_Icc_of_hasDerivWithinAt_linear hL
      (fun t ht' ↦ (hx_traj' t ht').congr_deriv (hrew x t).symm) hx_deriv (hx0.trans hx₀.symm)⟩

/-- **Exact value of the closed-loop Riccati feedback trajectory**: along any trajectory `xStar`
driven by `uStar t = lqrContinuousFeedback (B t) (R t) (P t) (xStar t)` from `xStar t₀ = x₀`,
the finite-horizon LQR cost equals `x₀ ⬝ᵥ (P t₀ *ᵥ x₀)`. -/
theorem lqrContinuousCost_feedback_eq {xStar : ℝ → ι → ℝ} {x₀ : ι → ℝ} (ht : t₀ ≤ t_f)
    (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    (hQ : ContinuousOn Q (Icc t₀ t_f)) (hR : ContinuousOn R (Icc t₀ t_f))
    (hQ_symm : ∀ t ∈ Icc t₀ t_f, (Q t).IsSymm) (hR_pd : ∀ t ∈ Icc t₀ t_f, (R t).PosDef)
    (hF_symm : F.IsSymm) (hP : IsTimeVaryingMatrixDREOn A Q B R P t₀ t_f) (hPf : P t_f = F)
    (hxStar₀ : xStar t₀ = x₀)
    (hxStar : IsControlledStateTrajectoryOn A B xStar
      (fun t ↦ lqrContinuousFeedback (B t) (R t) (P t) (xStar t)) t₀ t_f) :
    lqrContinuousCost Q R F t₀ t_f xStar
        (fun t ↦ lqrContinuousFeedback (B t) (R t) (P t) (xStar t)) = x₀ ⬝ᵥ (P t₀ *ᵥ x₀) := by
  have hu_cont := continuousOn_lqrContinuousFeedback hB hR
    (fun t ht' ↦ (hR_pd t ht').isUnit) hP.continuousOn hxStar.continuousOn
  rw [lqrContinuousCost_eq_completion_of_squares ht hA hB hQ hR hQ_symm hR_pd hF_symm hP hPf
    hxStar hu_cont, hxStar₀]; simp

/-- **Global optimality of continuous-time finite-horizon LQR feedback**: for `t₀ ≤ t_f`, any
controlled trajectory `(x, u)` from `x₀` with continuous `u` incurs cost at least the closed-loop
Riccati feedback cost. -/
theorem lqrContinuousCost_feedback_le {xStar x : ℝ → ι → ℝ} {u : ℝ → κ → ℝ} {x₀ : ι → ℝ}
    (ht : t₀ ≤ t_f) (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    (hQ : ContinuousOn Q (Icc t₀ t_f)) (hR : ContinuousOn R (Icc t₀ t_f))
    (hQ_symm : ∀ t ∈ Icc t₀ t_f, (Q t).IsSymm) (hR_pd : ∀ t ∈ Icc t₀ t_f, (R t).PosDef)
    (hF_symm : F.IsSymm) (hP : IsTimeVaryingMatrixDREOn A Q B R P t₀ t_f) (hPf : P t_f = F)
    (hxStar₀ : xStar t₀ = x₀)
    (hxStar : IsControlledStateTrajectoryOn A B xStar
      (fun t ↦ lqrContinuousFeedback (B t) (R t) (P t) (xStar t)) t₀ t_f)
    (hx₀ : x t₀ = x₀) (hx : IsControlledStateTrajectoryOn A B x u t₀ t_f)
    (hu : ContinuousOn u (Icc t₀ t_f)) :
    lqrContinuousCost Q R F t₀ t_f xStar
        (fun t ↦ lqrContinuousFeedback (B t) (R t) (P t) (xStar t)) ≤
      lqrContinuousCost Q R F t₀ t_f x u := by
  rw [lqrContinuousCost_feedback_eq ht hA hB hQ hR hQ_symm hR_pd hF_symm hP hPf hxStar₀ hxStar,
    lqrContinuousCost_eq_completion_of_squares ht hA hB hQ hR hQ_symm hR_pd hF_symm hP hPf hx hu,
    hx₀]
  exact le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg ht fun t ht' ↦ posDef_quad_nonneg (hR_pd t ht') _)

/-- **Feedback uniqueness of optimal controls for continuous-time finite-horizon LQR** on
`t₀ < t_f`: any controlled trajectory `(x, u)` from `x₀` with continuous `u` achieving
`x₀ ⬝ᵥ (P t₀ *ᵥ x₀)` satisfies `u t = lqrContinuousFeedback (B t) (R t) (P t) (x t)` on
`Set.Icc t₀ t_f`. -/
theorem eqOn_feedback_of_lqrContinuousCost_eq {x : ℝ → ι → ℝ} {u : ℝ → κ → ℝ} {x₀ : ι → ℝ}
    (ht : t₀ < t_f) (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    (hQ : ContinuousOn Q (Icc t₀ t_f)) (hR : ContinuousOn R (Icc t₀ t_f))
    (hQ_symm : ∀ t ∈ Icc t₀ t_f, (Q t).IsSymm) (hR_pd : ∀ t ∈ Icc t₀ t_f, (R t).PosDef)
    (hF_symm : F.IsSymm) (hP : IsTimeVaryingMatrixDREOn A Q B R P t₀ t_f) (hPf : P t_f = F)
    (hx₀ : x t₀ = x₀) (hx : IsControlledStateTrajectoryOn A B x u t₀ t_f)
    (hu : ContinuousOn u (Icc t₀ t_f))
    (hcost : lqrContinuousCost Q R F t₀ t_f x u = x₀ ⬝ᵥ (P t₀ *ᵥ x₀)) :
    EqOn u (fun t ↦ lqrContinuousFeedback (B t) (R t) (P t) (x t)) (Icc t₀ t_f) := by
  have hcomp := lqrContinuousCost_eq_completion_of_squares ht.le hA hB hQ hR hQ_symm hR_pd
    hF_symm hP hPf hx hu
  rw [hx₀, hcost] at hcomp
  let g : ℝ → ℝ := fun t ↦
    (u t - lqrContinuousFeedback (B t) (R t) (P t) (x t)) ⬝ᵥ
      (R t *ᵥ (u t - lqrContinuousFeedback (B t) (R t) (P t) (x t)))
  have hint_zero : ∫ t in t₀..t_f, g t = 0 := by dsimp only [g]; linarith
  have huStar_cont := continuousOn_lqrContinuousFeedback hB hR
    (fun t ht' ↦ (hR_pd t ht').isUnit) hP.continuousOn hx.continuousOn
  have hg_cont : ContinuousOn g (Icc t₀ t_f) := continuousOn_dotProduct (hu.sub huStar_cont)
    (continuousOn_matrix_mulVec hR (hu.sub huStar_cont))
  have hg_nn : ∀ t ∈ Icc t₀ t_f, 0 ≤ g t := fun t ht' ↦ posDef_quad_nonneg (hR_pd t ht') _
  intro t ht'
  have hgt : g t = 0 := le_antisymm (by
    by_contra! hpos
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      ht continuousOn_const hg_cont (fun s hs ↦ hg_nn s ⟨hs.1.le, hs.2⟩) ⟨t, ht', hpos⟩
    rw [intervalIntegral.integral_zero] at hlt; exact hlt.ne' hint_zero) (hg_nn t ht')
  exact sub_eq_zero.mp ((posDef_quad_eq_zero_iff (hR_pd t ht') _).mp hgt)

/-- **Joint state-control uniqueness for continuous-time finite-horizon LQR** on `t₀ < t_f`:
any optimal admissible pair `(x, u)` from `x₀` matches the closed-loop trajectory `xStar` and
optimal feedback control `uStar` on `Set.Icc t₀ t_f`. -/
theorem eqOn_closedLoop_of_lqrContinuousCost_eq {xStar x : ℝ → ι → ℝ} {u : ℝ → κ → ℝ}
    {x₀ : ι → ℝ} (ht : t₀ < t_f) (hA : ContinuousOn A (Icc t₀ t_f))
    (hB : ContinuousOn B (Icc t₀ t_f)) (hQ : ContinuousOn Q (Icc t₀ t_f))
    (hR : ContinuousOn R (Icc t₀ t_f)) (hQ_symm : ∀ t ∈ Icc t₀ t_f, (Q t).IsSymm)
    (hR_pd : ∀ t ∈ Icc t₀ t_f, (R t).PosDef) (hF_symm : F.IsSymm)
    (hP : IsTimeVaryingMatrixDREOn A Q B R P t₀ t_f) (hPf : P t_f = F)
    (hxStar₀ : xStar t₀ = x₀)
    (hxStar : IsControlledStateTrajectoryOn A B xStar
      (fun t ↦ lqrContinuousFeedback (B t) (R t) (P t) (xStar t)) t₀ t_f)
    (hx₀ : x t₀ = x₀) (hx : IsControlledStateTrajectoryOn A B x u t₀ t_f)
    (hu : ContinuousOn u (Icc t₀ t_f))
    (hcost : lqrContinuousCost Q R F t₀ t_f x u =
      lqrContinuousCost Q R F t₀ t_f xStar
        (fun t ↦ lqrContinuousFeedback (B t) (R t) (P t) (xStar t))) :
    EqOn x xStar (Icc t₀ t_f) ∧
      EqOn u (fun t ↦ lqrContinuousFeedback (B t) (R t) (P t) (xStar t)) (Icc t₀ t_f) := by
  rw [lqrContinuousCost_feedback_eq ht.le hA hB hQ hR hQ_symm hR_pd hF_symm hP hPf
    hxStar₀ hxStar] at hcost
  have hu_eq := eqOn_feedback_of_lqrContinuousCost_eq ht hA hB hQ hR hQ_symm hR_pd hF_symm hP hPf
    hx₀ hx hu hcost
  have hx_fb : IsControlledStateTrajectoryOn A B x
      (fun t ↦ lqrContinuousFeedback (B t) (R t) (P t) (x t)) t₀ t_f := fun t ht' ↦
    (hx t ht').congr_deriv (by rw [hu_eq ht'])
  obtain ⟨y, _, _, -, hy_uniq⟩ := existsUnique_lqrClosedLoopTrajectoryOn ht.le hA hB hR
    hR_pd hP.continuousOn x₀
  have hx_eq : EqOn x xStar (Icc t₀ t_f) := fun t ht' ↦
    (hy_uniq x hx₀ hx_fb ht').trans (hy_uniq xStar hxStar₀ hxStar ht').symm
  refine ⟨hx_eq, fun t ht' ↦ ?_⟩
  change u t = lqrContinuousFeedback (B t) (R t) (P t) (xStar t)
  rw [hu_eq ht']
  dsimp only
  rw [hx_eq ht']

end LQROptimalityProps

end WithDecidableEqKappa

end FiniteHorizonLQR

/-! ### 4. Schur Complement Positive-Definiteness Equivalences over `ℝ` -/

section SchurComplementPosDef

/-- **Block positive-definiteness via upper-left Schur complement** over `ℝ`:
`fromBlocks A B Bᵀ D` is positive definite iff `A` and `D - Bᵀ * A⁻¹ * B` are positive definite.
-/
theorem posDef_fromBlocks_iff_schurComplement₁₁ {ι κ : Type*} [Fintype ι] [Finite κ]
    [DecidableEq ι] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {D : Matrix κ κ ℝ} :
    (fromBlocks A B Bᵀ D).PosDef ↔ A.PosDef ∧ (D - Bᵀ * A⁻¹ * B).PosDef := by
  have := Fintype.ofFinite κ
  have hcomp_quad (u : ι → ℝ) (y : κ → ℝ) (hA : A.PosDef) :
      (u ⊕ᵥ y) ⬝ᵥ (fromBlocks A B Bᵀ D *ᵥ (u ⊕ᵥ y)) =
        (u + (A⁻¹ * B) *ᵥ y) ⬝ᵥ (A *ᵥ (u + (A⁻¹ * B) *ᵥ y)) +
          y ⬝ᵥ ((D - Bᵀ * A⁻¹ * B) *ᵥ y) := by
    have hA_mul : A *ᵥ ((A⁻¹ * B) *ᵥ y) = B *ᵥ y := by
      rw [mulVec_mulVec, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hA.isUnit), Matrix.one_mul]
    have hcross : u ⬝ᵥ (B *ᵥ y) = y ⬝ᵥ (Bᵀ *ᵥ u) := by
      rw [← transpose_mulVec_dotProduct B u y, dotProduct_comm]
    have hquad : ((A⁻¹ * B) *ᵥ y) ⬝ᵥ (B *ᵥ y) = y ⬝ᵥ ((Bᵀ * A⁻¹ * B) *ᵥ y) := by
      rw [← transpose_mulVec_dotProduct B, dotProduct_comm, Matrix.mul_assoc, mulVec_mulVec]
    simp only [fromBlocks_mulVec, dotProduct_block, Sum.elim_comp_inl, Sum.elim_comp_inr,
      mulVec_add, add_dotProduct, dotProduct_add, sub_mulVec, dotProduct_sub, hA_mul,
      dotProduct_mulVec_symm hA.isHermitian.isSymm ((A⁻¹ * B) *ᵥ y) u, hcross, hquad]; ring
  constructor
  · intro hM
    have hA : A.PosDef :=
      (show (fromBlocks A B Bᵀ D).submatrix Sum.inl Sum.inl = A from by ext; rfl) ▸
        hM.submatrix Sum.inl_injective
    refine ⟨hA, PosDef.of_dotProduct_mulVec_pos
      ((isHermitian_fromBlocks_iff.mp hM.isHermitian).2.2.2.sub
        (isHermitian_conjTranspose_mul_mul B hA.inv.isHermitian)) fun y hy ↦ ?_⟩
    set u := -((A⁻¹ * B) *ᵥ y)
    have hne : u ⊕ᵥ y ≠ 0 := fun h0 ↦ hy (funext fun j ↦ by
      simpa only [Sum.elim_inr, Pi.zero_apply] using congrFun h0 (Sum.inr j))
    simpa only [star_trivial, hcomp_quad u y hA, u, neg_add_cancel, mulVec_zero, dotProduct_zero,
      zero_add] using hM.dotProduct_mulVec_pos hne
  · rintro ⟨hA, hS⟩
    have hD_herm : D.IsHermitian := by
      rw [← sub_add_cancel D (Bᵀ * A⁻¹ * B)]
      exact hS.isHermitian.add (isHermitian_conjTranspose_mul_mul B hA.inv.isHermitian)
    refine PosDef.of_dotProduct_mulVec_pos
      (isHermitian_fromBlocks_iff.mpr ⟨hA.isHermitian, rfl, rfl, hD_herm⟩) fun z hz ↦ ?_
    set u : ι → ℝ := z ∘ Sum.inl; set y : κ → ℝ := z ∘ Sum.inr
    have hz_eq : z = u ⊕ᵥ y := (Sum.elim_comp_inl_inr z).symm
    rw [hz_eq, star_trivial, hcomp_quad u y hA]
    by_cases hy : y = 0
    · have hu : u ≠ 0 := fun hu0 ↦ hz (hz_eq.trans (by simp [hu0, hy]))
      simpa [hy] using hA.dotProduct_mulVec_pos (by simpa [hy] using hu)
    · exact add_pos_of_nonneg_of_pos (posDef_quad_nonneg hA _)
        (by simpa only [star_trivial] using hS.dotProduct_mulVec_pos hy)

/-- **Block positive-definiteness via lower-right Schur complement** over `ℝ`:
`fromBlocks A B Bᵀ D` is positive definite iff `D` and `A - B * D⁻¹ * Bᵀ` are positive definite.
-/
theorem posDef_fromBlocks_iff_schurComplement₂₂ {ι κ : Type*} [Finite ι] [Fintype κ]
    [DecidableEq κ] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {D : Matrix κ κ ℝ} :
    (fromBlocks A B Bᵀ D).PosDef ↔ D.PosDef ∧ (A - B * D⁻¹ * Bᵀ).PosDef := by
  have := Fintype.ofFinite ι
  have heq : (fromBlocks A B Bᵀ D).submatrix (Equiv.sumComm κ ι) (Equiv.sumComm κ ι) =
      fromBlocks D Bᵀ Bᵀᵀ A := by ext (i | i) (j | j) <;> rfl
  have hiff : (fromBlocks A B Bᵀ D).PosDef ↔ (fromBlocks D Bᵀ Bᵀᵀ A).PosDef := by
    rw [← heq]
    refine ⟨fun h ↦ h.submatrix (Equiv.sumComm κ ι).injective, fun h ↦ ?_⟩
    have hsub := h.submatrix (Equiv.sumComm κ ι).symm.injective
    rwa [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] at hsub
  rw [hiff, posDef_fromBlocks_iff_schurComplement₁₁, transpose_transpose]

end SchurComplementPosDef

/-! ### 5. Concrete `Fin 2` Witnesses -/

section FinTwoWitnesses

private lemma rotGenFin2_transpose_add_self (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : A = Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0) : Aᵀ + A = 0 := by
  subst hA; ext i j; fin_cases i <;> fin_cases j <;> simp [Function.swap]

private lemma rotGenFin2_mulVec (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : A = Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0)
    (v : Fin 2 → ℝ) : A *ᵥ v = fun i ↦ if i = 0 then v 1 else -v 0 := by
  subst hA; ext i; fin_cases i <;> simp [mulVec, dotProduct]

private lemma hasDerivWithinAt_inv_two_sub_smul_one_fin2 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s : ℝ ↦ (2 - s)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (((2 - t)⁻¹ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (Icc 0 1) t := by
  have hne : 2 - t ≠ 0 := by linarith [ht.2]
  have hd_scalar : HasDerivWithinAt (fun s : ℝ ↦ (2 - s)⁻¹) ((2 - t)⁻¹ ^ 2) (Icc 0 1) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 - s) (-1 : ℝ) t :=
      ((hasDerivAt_id' t).const_sub (2 : ℝ)).congr_deriv (by ring)
    refine (hlin.inv hne).hasDerivWithinAt.congr_deriv ?_; field_simp [hne]
  open scoped Matrix.Norms.Elementwise in
  exact hasDerivWithinAt_pi.mpr fun i ↦ hasDerivWithinAt_pi.mpr fun j ↦ by
    simpa using hd_scalar.smul_const ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)

private lemma rotGenFin2_skew_smul_one {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A = Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0) (c : ℝ) :
    -(Aᵀ * (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))) -
      (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * A = 0 := by
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, sub_eq_add_neg,
    ← smul_neg, ← smul_add]
  rw [show -Aᵀ + -A = -(Aᵀ + A) by abel, rotGenFin2_transpose_add_self A hA, neg_zero, smul_zero]

/-- **Concrete non-degenerate `Fin 2` continuous-time finite-horizon LQR and DRE witness**:
for `A = [[0, 1], [-1, 0]]`, `B = Q_f = R = I₂`, `Q = 0` on `[0, 1]` with `x₀ = (2, 1)`,
`P(t) = (2 - t)⁻¹ • I₂` solves `IsMatrixDREOn`, is positive semidefinite, equals
`Matrix.matrixDRESol`, and achieves optimal cost `5 / 2 < 5` against zero control. -/
theorem continuousFiniteHorizonLQR_fin2_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 0
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let F : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ (2 - t)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let x₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 1
    Nontrivial (Fin 2) ∧ A ≠ 0 ∧ P 0 ≠ P 1 ∧ IsMatrixDREOn A B Q R P 0 1 ∧ P 1 = F ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (P t).PosSemidef) ∧ EqOn P (matrixDRESol A B Q R F 0 1) (Icc 0 1) ∧
      ∃ xStar xSub : ℝ → Fin 2 → ℝ, xStar 0 = x₀ ∧
        IsControlledStateTrajectoryOn (fun _ ↦ A) (fun _ ↦ B) xStar
          (fun t ↦ lqrContinuousFeedback B R (P t) (xStar t)) 0 1 ∧
        xSub 0 = x₀ ∧
        IsControlledStateTrajectoryOn (fun _ ↦ A) (fun _ ↦ B) xSub (fun _ _ ↦ 0) 0 1 ∧
        lqrContinuousCost (fun _ ↦ Q) (fun _ ↦ R) F 0 1 xStar
          (fun t ↦ lqrContinuousFeedback B R (P t) (xStar t)) = (5 / 2 : ℝ) ∧
        lqrContinuousCost (fun _ ↦ Q) (fun _ ↦ R) F 0 1 xSub (fun _ _ ↦ 0) = 5 ∧
        lqrContinuousCost (fun _ ↦ Q) (fun _ ↦ R) F 0 1 xStar
          (fun t ↦ lqrContinuousFeedback B R (P t) (xStar t)) <
          lqrContinuousCost (fun _ ↦ Q) (fun _ ↦ R) F 0 1 xSub (fun _ _ ↦ 0) := by
  intro A B Q R F P x₀
  have hA_ne : A ≠ 0 := fun h ↦ by have h01 := congr_fun₂ h 0 1; simp [A] at h01
  have hP01 : P 0 ≠ P 1 := fun h ↦ by have h00 := congr_fun₂ h 0 0; norm_num [P] at h00
  have hP_end : P 1 = F := by simp only [P, F]; norm_num
  have hP_dre : IsMatrixDREOn A B Q R P 0 1 := by
    rw [isMatrixDREOn_iff]; intro t ht
    open scoped Matrix.Norms.Elementwise in
    refine (hasDerivWithinAt_inv_two_sub_smul_one_fin2 ht).congr_deriv ?_
    rw [matrixDRERHS_def, rotGenFin2_skew_smul_one rfl (2 - t)⁻¹, zero_add]
    ext i j; simp [P, B, R, Q, sq]; ring
  have hP_psd : ∀ t ∈ Icc (0 : ℝ) 1, (P t).PosSemidef := fun t ht ↦
    PosSemidef.one.smul (inv_nonneg.mpr (by linarith [ht.2]))
  have hP_eq_sol : EqOn P (matrixDRESol A B Q R F 0 1) (Icc 0 1) :=
    eqOn_matrixDRESol zero_le_one PosSemidef.zero PosDef.one PosDef.one.posSemidef hP_end hP_dre
  let rotVec : ℝ → Fin 2 → ℝ := fun t i ↦
    if i = 0 then 2 * Real.cos t + Real.sin t else -2 * Real.sin t + Real.cos t
  let xStar : ℝ → Fin 2 → ℝ := fun t ↦ ((2 - t) / 2) • rotVec t
  have hrot_deriv : ∀ t : ℝ, HasDerivAt rotVec (A *ᵥ rotVec t) t := fun t ↦ by
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · have h0 : HasDerivAt (fun s : ℝ ↦ 2 * Real.cos s + Real.sin s)
          (-2 * Real.sin t + Real.cos t) t := by
        convert ((Real.hasDerivAt_cos t).const_mul 2).add (Real.hasDerivAt_sin t) using 1; ring
      convert h0 using 1
      · ext s; simp [rotVec]
      · rw [rotGenFin2_mulVec A rfl]; simp [rotVec]
    · have h1 : HasDerivAt (fun s : ℝ ↦ -2 * Real.sin s + Real.cos s)
          (-(2 * Real.cos t + Real.sin t)) t := by
        convert ((Real.hasDerivAt_sin t).const_mul (-2)).add (Real.hasDerivAt_cos t) using 1; ring
      convert h1 using 1
      · ext s; simp [rotVec]
      · rw [rotGenFin2_mulVec A rfl]; simp [rotVec]
  have hrot_norm : ∀ t : ℝ, rotVec t ⬝ᵥ rotVec t = 5 := fun t ↦ by
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, rotVec, ↓reduceIte, Fin.one_eq_zero_iff,
      Nat.succ_ne_self]
    nlinarith [Real.sin_sq_add_cos_sq t]
  have hxStar₀ : xStar 0 = x₀ := by ext i; fin_cases i <;> simp [xStar, rotVec, x₀]
  have hxStar_traj : IsControlledStateTrajectoryOn (fun _ ↦ A) (fun _ ↦ B) xStar
      (fun t ↦ lqrContinuousFeedback B R (P t) (xStar t)) 0 1 := fun t ht ↦ by
    have h2t : 2 - t ≠ 0 := by linarith [ht.2]
    have hsc : HasDerivWithinAt (fun s : ℝ ↦ (2 - s) / 2) (-1 / 2 : ℝ) (Icc 0 1) t :=
      (((hasDerivAt_id' t).const_sub (2 : ℝ)).div_const (2 : ℝ)).hasDerivWithinAt.congr_deriv
        (by ring)
    refine (hsc.smul (hrot_deriv t).hasDerivWithinAt).congr_deriv ?_
    ext i
    simp only [xStar, lqrContinuousFeedback_def, B, R, P, inv_one, transpose_one, Matrix.one_mul,
      Matrix.mulVec_smul, one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_neg, Pi.add_apply,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [h2t]
  have hxSub₀ : rotVec 0 = x₀ := by ext i; fin_cases i <;> simp [rotVec, x₀]
  have hxSub_traj : IsControlledStateTrajectoryOn (fun _ ↦ A) (fun _ ↦ B) rotVec
      (fun _ _ ↦ 0) 0 1 := fun t _ ↦ by
    convert (hrot_deriv t).hasDerivWithinAt using 1; ext i; simp [B]
  have hcost_star : lqrContinuousCost (fun _ ↦ Q) (fun _ ↦ R) F 0 1 xStar
      (fun t ↦ lqrContinuousFeedback B R (P t) (xStar t)) = (5 / 2 : ℝ) := by
    rw [lqrContinuousCost_feedback_eq zero_le_one continuousOn_const continuousOn_const
      continuousOn_const continuousOn_const (fun _ _ ↦ isSymm_zero) (fun _ _ ↦ PosDef.one)
      isSymm_one hP_dre hP_end hxStar₀ hxStar_traj]
    simp only [P, sub_zero, smul_mulVec, one_mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      x₀, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self]
    norm_num
  have hcost_sub : lqrContinuousCost (fun _ ↦ Q) (fun _ ↦ R) F 0 1 rotVec (fun _ _ ↦ 0) = 5 := by
    rw [lqrContinuousCost_def]; simp [F, Q, R, hrot_norm 1]
  refine ⟨inferInstance, hA_ne, hP01, hP_dre, hP_end, hP_psd, hP_eq_sol,
    xStar, rotVec, hxStar₀, hxStar_traj, hxSub₀, hxSub_traj, hcost_star, hcost_sub, ?_⟩
  linarith

/-- **Concrete `Fin 2` positive and negative block Schur complement witnesses** for
`Matrix.posDef_fromBlocks_iff_schurComplement₁₁` and
`Matrix.posDef_fromBlocks_iff_schurComplement₂₂`. -/
theorem posDef_fromBlocks_fin2_witnesses :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let D_pos : Matrix (Fin 2) (Fin 2) ℝ := 1
    let D_bad : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    Nontrivial (Fin 2) ∧ (fromBlocks A B Bᵀ D_pos).PosDef ∧ ¬ (fromBlocks A B Bᵀ D_bad).PosDef := by
  intro A B D_pos D_bad
  have hA : A.PosDef := PosDef.one.smul (by norm_num)
  have hAinv : A⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine inv_eq_left_inv ?_; ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hS1 : (D_pos - Bᵀ * A⁻¹ * B).PosDef := by
    have heq : D_pos - Bᵀ * A⁻¹ * B = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hAinv]; ext i j; fin_cases i <;> fin_cases j <;> simp [D_pos, B] <;> norm_num
    rw [heq]; exact PosDef.one.smul (by norm_num)
  have hS2 : ¬ (D_bad - Bᵀ * A⁻¹ * B).PosDef := by
    have heq : D_bad - Bᵀ * A⁻¹ * B = 0 := by
      rw [hAinv]; ext i j; fin_cases i <;> fin_cases j <;> simp [D_bad, B]
    rw [heq]; intro h0; exact (h0.diag_pos (i := (0 : Fin 2))).ne' rfl
  exact ⟨inferInstance, posDef_fromBlocks_iff_schurComplement₁₁.mpr ⟨hA, hS1⟩,
    fun hbad ↦ hS2 (posDef_fromBlocks_iff_schurComplement₁₁.mp hbad).2⟩

/-- **Concrete `Fin 2` backward Sylvester ODE and DRE-reduction witness** on `[0, 1]` for
`A = [[0, 1], [-1, 0]]`, `B = R = F = I₂`, `Q = 0`, `P(t) = (2 - t)⁻¹ • I₂`, and
`K(t) = -P(t)`. -/
theorem backwardSylvester_fin2_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 0
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let F : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ (2 - t)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let K : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ -P t
    Nontrivial (Fin 2) ∧ IsBackwardSylvesterOn A Q B K P 0 1 ∧
      EqOn P (backwardSylvesterSol A Q B K F 0 1) (Icc 0 1) ∧
      EqOn P (matrixDRESol A B Q R F 0 1) (Icc 0 1) := by
  intro A B Q R F P K
  have hP_end : P 1 = F := by simp only [P, F]; norm_num
  have hP_sylv : IsBackwardSylvesterOn A Q B K P 0 1 := by
    rw [isBackwardSylvesterOn_iff]; intro t ht
    open scoped Matrix.Norms.Elementwise in
    refine (hasDerivWithinAt_inv_two_sub_smul_one_fin2 ht).congr_deriv ?_
    rw [show -(Aᵀ * P t) - P t * (A + B * K t) - Q = (-(Aᵀ * P t) - P t * A) + P t * P t by
      simp only [K, B, Q, Matrix.one_mul, Matrix.mul_add, Matrix.mul_neg, sub_zero]; abel]
    rw [show -(Aᵀ * P t) - P t * A = 0 from rotGenFin2_skew_smul_one rfl (2 - t)⁻¹, zero_add]
    ext i j; simp [P, sq]; ring
  exact ⟨inferInstance, hP_sylv,
    eqOn_backwardSylvesterSol zero_le_one hP_sylv.continuousOn.neg hP_end hP_sylv,
    eqOn_matrixDRESol_of_isBackwardSylvesterOn zero_le_one PosSemidef.zero PosDef.one
      PosDef.one.posSemidef hP_sylv (fun t _ ↦ by simp [B, R, K]) hP_end⟩

end FinTwoWitnesses

end Matrix
