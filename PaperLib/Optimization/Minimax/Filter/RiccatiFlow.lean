module

public import PaperLib.Optimization.Minimax.Filter.ContinuousRiccati
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Optimization.Minimax.Filter.LinearODE
import PaperLib.Optimization.Minimax.Filter.MobiusIntegrator
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Matrix Differential Riccati Well-Posedness, Symmetry, and Positivity

Compact-interval existence, uniqueness, symmetry preservation, and positive-semidefinite /
positive-definite cone invariance for the continuous-time matrix differential Riccati equation
`P'(τ) = A(τ) P(τ) + P(τ) A(τ)ᵀ + V(τ) Q⁻¹(τ) V(τ)ᵀ - P(τ) H(τ)ᵀ R⁻¹(τ) H(τ) P(τ)` on `[t₀, t₁]`
(proved under standard Lean axioms):

- Matrix continuity and Cramer–adjugate inverse continuity
  (`PaperLib.Matrix.continuousOn_matrix_mul`, `PaperLib.Matrix.continuousOn_matrix_transpose`,
  `PaperLib.Matrix.continuousOn_matrix_mulVec`, `PaperLib.Matrix.continuousOn_quadForm`,
  `PaperLib.Matrix.continuousOn_matrix_det`, `PaperLib.Matrix.continuousOn_matrix_inv`,
  `PaperLib.Matrix.continuousOn_posDef_inv`).
- Existence and continuity of the closed-loop optimal backward adjoint trajectory
  (`PaperLib.Matrix.exists_hasDerivAt_closedLoopAdjoint`).
- Compact-interval Riccati uniqueness via Gronwall's inequality
  (`PaperLib.Matrix.eqOn_of_hasDerivAt_matrixRiccati`) and automatic symmetry preservation
  (`PaperLib.Matrix.isSymm_of_hasDerivAt_matrixRiccati`).
- Positive-semidefinite and positive-definite preservation along any Riccati solution
  (`PaperLib.Matrix.posSemidef_of_hasDerivAt_matrixRiccati`,
  `PaperLib.Matrix.posDef_of_hasDerivAt_matrixRiccati`).
- Global no-escape Riccati existence on `[t₀, t₁]` via the lifted `2n × 2n` linear Hamiltonian
  Möbius flow (`PaperLib.Matrix.exists_hasDerivAt_matrixRiccati`,
  `PaperLib.Matrix.exists_unique_hasDerivAt_matrixRiccati_posSemidef`,
  `PaperLib.Matrix.exists_unique_hasDerivAt_matrixRiccati_posDef`).

## Main declarations

- `PaperLib.Matrix.continuousOn_matrix_mul`, `PaperLib.Matrix.continuousOn_matrix_transpose`,
  `PaperLib.Matrix.continuousOn_matrix_mulVec`, `PaperLib.Matrix.continuousOn_quadForm`,
  `PaperLib.Matrix.continuousOn_matrix_det`, `PaperLib.Matrix.continuousOn_matrix_inv`,
  `PaperLib.Matrix.continuousOn_posDef_inv`: interval continuity helpers for matrix operations and
  inverses.
- `PaperLib.Matrix.exists_hasDerivAt_closedLoopAdjoint`: existence and continuity of the
  closed-loop backward optimal adjoint trajectory `z` with `z(t₁) = ℓ`.
- `PaperLib.Matrix.dualQuadraticCost_eq_min_iff_eqOn`: pointwise `EqOn` uniqueness of the optimal
  Riccati adjoint control on `Icc t₀ t₁` when `t₀ < t₁`.
- `PaperLib.Matrix.eqOn_of_hasDerivAt_matrixRiccati`,
  `PaperLib.Matrix.isSymm_of_hasDerivAt_matrixRiccati`: uniqueness and symmetry invariance of
  continuous-time Riccati solutions on `[t₀, t₁]`.
- `PaperLib.Matrix.posSemidef_of_hasDerivAt_matrixRiccati`,
  `PaperLib.Matrix.posDef_of_hasDerivAt_matrixRiccati`: preservation of `_root_.Matrix.PosSemidef`
  and `_root_.Matrix.PosDef` along Riccati solutions on `[t₀, t₁]`.
- `PaperLib.Matrix.exists_hasDerivAt_matrixRiccati`,
  `PaperLib.Matrix.exists_unique_hasDerivAt_matrixRiccati_posSemidef`,
  `PaperLib.Matrix.exists_unique_hasDerivAt_matrixRiccati_posDef`: global compact-interval existence
  and unique symmetric positive-(semi)definite Riccati flow.

## References

- H. Abou-Kandil, G. Freiling, V. Ionescu, and G. Jank, *Matrix Riccati Equations in Control and
  Systems Theory*, Birkhäuser, 2003, doi:10.1007/978-3-0348-8081-7.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  doi:10.1017/cbo9781139020411.
-/

public section

open MeasureTheory Set _root_.Matrix
open scoped Matrix Topology

namespace PaperLib.Matrix

section PrivateHelpers

private lemma transpose_mulVec_dotProduct {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix n m ℝ) (x : n → ℝ) (y : m → ℝ) : Mᵀ *ᵥ x ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y) := by
  rw [dotProduct_mulVec, ← vecMul_transpose, transpose_transpose]

private lemma quadForm_conj_eq {n p : Type*} [Fintype n] [Fintype p]
    (G : Matrix n p ℝ) (S : Matrix p p ℝ) (z : n → ℝ) :
    (Gᵀ *ᵥ z) ⬝ᵥ (S *ᵥ (Gᵀ *ᵥ z)) = z ⬝ᵥ ((G * S * Gᵀ) *ᵥ z) := by
  rw [transpose_mulVec_dotProduct, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

private lemma continuousOn_matrix_of_hasDerivAt {a b : Type*} [Finite a] [Finite b]
    {M dM : ℝ → Matrix a b ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hM : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt M (dM τ) τ) : ContinuousOn M (Icc t₀ t₁) := by
  have _ := Fintype.ofFinite a
  have _ := Fintype.ofFinite b
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j τ hτ ↦ ?_
  exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp (hM τ (uIcc_of_le ht ▸ hτ)) i)
    j).continuousAt.continuousWithinAt

private lemma exists_entryBound_of_continuousOn {n : Type*} [Finite n]
    {M : ℝ → Matrix n n ℝ} {t₀ t₁ : ℝ} (hM : ContinuousOn M (Icc t₀ t₁)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ τ ∈ Icc t₀ t₁, ∀ i j : n, |M τ i j| ≤ B := by
  have _ := Fintype.ofFinite n
  have hflat : ContinuousOn (fun τ (p : n × n) ↦ M τ p.1 p.2) (Icc t₀ t₁) :=
    continuousOn_pi.mpr fun p ↦ (continuous_matrix_entry p.1 p.2).comp_continuousOn hM
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hflat
  refine ⟨max 0 C, le_max_left 0 C, fun τ hτ i j ↦ ?_⟩
  have hij : |M τ i j| ≤ ‖(fun p : n × n ↦ M τ p.1 p.2)‖ :=
    Real.norm_eq_abs _ ▸ norm_le_pi_norm (fun p : n × n ↦ M τ p.1 p.2) (i, j)
  exact hij.trans ((hC τ hτ).trans (le_max_right 0 C))

private lemma posSemidef_quad_nonneg {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.PosSemidef)
    (x : n → ℝ) : 0 ≤ x ⬝ᵥ (M *ᵥ x) := by
  simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg x

private lemma mulVec_eq_zero_of_quad_eq_zero {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) {x : n → ℝ} (hx : x ⬝ᵥ (M *ᵥ x) = 0) : M *ᵥ x = 0 := by
  have hsymm : M.IsSymm := isHermitian_iff_isSymm.mp hM.isHermitian
  set y := M *ᵥ x
  have hyy : y ⬝ᵥ y = 0 := by
    by_contra hne
    have hpos : 0 < y ⬝ᵥ y := lt_of_le_of_ne
      (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (y i)) (Ne.symm hne)
    have hpoly (t : ℝ) : 0 ≤ 2 * t * (y ⬝ᵥ y) + t ^ 2 * (y ⬝ᵥ (M *ᵥ y)) := by
      have hnn := posSemidef_quad_nonneg hM (x + t • y)
      have hsym : y ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (M *ᵥ y) := by
        rw [dotProduct_mulVec, ← hsymm.eq, vecMul_transpose, dotProduct_comm, hsymm.eq]
      rw [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
        dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul, hx, zero_add,
        ← hsym] at hnn
      change 0 ≤ t * (y ⬝ᵥ y) + (t * (y ⬝ᵥ y) + t * (t * (y ⬝ᵥ (M *ᵥ y)))) at hnn
      linarith
    set A := y ⬝ᵥ (M *ᵥ y)
    by_cases hA0 : A = 0
    · have h1 := hpoly (-1)
      change 0 ≤ 2 * (-1) * (y ⬝ᵥ y) + (-1) ^ 2 * A at h1
      rw [hA0] at h1
      linarith
    · have hApos : 0 < A := lt_of_le_of_ne (posSemidef_quad_nonneg hM y) (Ne.symm hA0)
      have h2 := hpoly (-(y ⬝ᵥ y) / A)
      have hid : A * (2 * (-(y ⬝ᵥ y) / A) * (y ⬝ᵥ y) + (-(y ⬝ᵥ y) / A) ^ 2 * A) =
          -(y ⬝ᵥ y) ^ 2 := by
        field_simp [hA0]; ring
      have hmul := mul_nonneg hApos.le h2
      rw [hid] at hmul
      nlinarith [sq_pos_of_pos hpos]
  ext i
  have hsum : ∑ j : n, y j * y j = 0 := hyy
  have hi : y i * y i = 0 :=
    le_antisymm ((Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (y j)) (Finset.mem_univ i)).trans
      hsum.le) (mul_self_nonneg (y i))
  exact mul_self_eq_zero.mp hi

private lemma eq_zero_of_continuousOn_nonneg_integral_nonpos {t₀ t₁ : ℝ} {φ : ℝ → ℝ}
    (hlt : t₀ < t₁) (hcont : ContinuousOn φ (Icc t₀ t₁)) (hnn : ∀ τ ∈ Icc t₀ t₁, 0 ≤ φ τ)
    (hint_le : ∫ τ in t₀..t₁, φ τ ≤ 0) : ∀ τ ∈ Icc t₀ t₁, φ τ = 0 := by
  intro c hc
  by_contra hne
  have hpos : 0 < φ c := lt_of_le_of_ne (hnn c hc) (Ne.symm hne)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont c hc) (φ c / 2) (half_pos hpos)
  set a := max t₀ (c - δ / 2)
  set b := min t₁ (c + δ / 2)
  have hab : a < b := by
    simp only [a, b, lt_min_iff, max_lt_iff]
    exact ⟨⟨hlt, by linarith [hc.2]⟩, ⟨by linarith [hc.1], by linarith⟩⟩
  have ha_ge : t₀ ≤ a := le_max_left _ _
  have hb_le : b ≤ t₁ := min_le_left _ _
  have hsub_ge : ∀ τ ∈ Icc a b, φ c / 2 ≤ φ τ := fun τ hτ ↦ by
    have hτ_Icc : τ ∈ Icc t₀ t₁ := ⟨ha_ge.trans hτ.1, hτ.2.trans hb_le⟩
    have hdist : dist τ c < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hτ.1, le_max_right t₀ (c - δ / 2)],
        by linarith [hτ.2, min_le_right t₁ (c + δ / 2)]⟩
    have hd := hball hτ_Icc hdist
    rw [Real.dist_eq, abs_lt] at hd
    linarith [hd.1]
  have hint_φ : ∀ x y, x ∈ Icc t₀ t₁ → y ∈ Icc t₀ t₁ →
      IntervalIntegrable φ volume x y := fun x y hx hy ↦
    (hcont.mono (uIcc_subset_Icc hx hy)).intervalIntegrable
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hint_φ t₀ a ⟨le_rfl, hlt.le⟩ ⟨ha_ge, hab.le.trans hb_le⟩)
    (hint_φ a t₁ ⟨ha_ge, hab.le.trans hb_le⟩ ⟨hlt.le, le_rfl⟩)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hint_φ a b ⟨ha_ge, hab.le.trans hb_le⟩ ⟨ha_ge.trans hab.le, hb_le⟩)
    (hint_φ b t₁ ⟨ha_ge.trans hab.le, hb_le⟩ ⟨hlt.le, le_rfl⟩)
  have hI1 : 0 ≤ ∫ τ in t₀..a, φ τ :=
    intervalIntegral.integral_nonneg ha_ge fun τ hτ ↦ hnn τ ⟨hτ.1, hτ.2.trans (hab.le.trans hb_le)⟩
  have hI3 : 0 ≤ ∫ τ in b..t₁, φ τ :=
    intervalIntegral.integral_nonneg hb_le fun τ hτ ↦ hnn τ ⟨(ha_ge.trans hab.le).trans hτ.1, hτ.2⟩
  have hI2 : (b - a) * (φ c / 2) ≤ ∫ τ in a..b, φ τ := by
    have hmono := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
      (hint_φ a b ⟨ha_ge, hab.le.trans hb_le⟩ ⟨ha_ge.trans hab.le, hb_le⟩) hsub_ge
    rwa [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hpos_prod : 0 < (b - a) * (φ c / 2) := mul_pos (sub_pos.mpr hab) (half_pos hpos)
  linarith

end PrivateHelpers

/-! ### 1. Matrix continuity and Cramer–adjugate inverse continuity -/

section MatrixContinuity

/-- Matrix multiplication preserves `ContinuousOn` over finite index types. -/
theorem continuousOn_matrix_mul {a b c : Type*} [Fintype b] {S : Set ℝ}
    {X : ℝ → Matrix a b ℝ} {Y : ℝ → Matrix b c ℝ}
    (hX : ContinuousOn X S) (hY : ContinuousOn Y S) :
    ContinuousOn (fun τ ↦ X τ * Y τ) S :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
    continuousOn_finsetSum Finset.univ fun k _ ↦
      ((continuous_matrix_entry i k).comp_continuousOn hX).mul
        ((continuous_matrix_entry k j).comp_continuousOn hY)

/-- Matrix transposition preserves `ContinuousOn`. -/
theorem continuousOn_matrix_transpose {a b : Type*} {S : Set ℝ} {X : ℝ → Matrix a b ℝ}
    (hX : ContinuousOn X S) : ContinuousOn (fun τ ↦ (X τ)ᵀ) S :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
    (continuous_matrix_entry j i).comp_continuousOn hX

/-- Matrix-vector multiplication preserves `ContinuousOn` over finite index types. -/
theorem continuousOn_matrix_mulVec {a b : Type*} [Fintype b] {S : Set ℝ}
    {M : ℝ → Matrix a b ℝ} {v : ℝ → b → ℝ}
    (hM : ContinuousOn M S) (hv : ContinuousOn v S) :
    ContinuousOn (fun τ ↦ M τ *ᵥ v τ) S :=
  continuousOn_pi.mpr fun i ↦ continuousOn_finsetSum Finset.univ fun j _ ↦
    ((continuous_matrix_entry i j).comp_continuousOn hM).mul
      ((continuous_apply j).comp_continuousOn hv)

/-- Quadratic forms `τ ↦ v τ ⬝ᵥ (M τ *ᵥ v τ)` preserve `ContinuousOn`. -/
theorem continuousOn_quadForm {a : Type*} [Fintype a] {S : Set ℝ}
    {M : ℝ → Matrix a a ℝ} {v : ℝ → a → ℝ}
    (hM : ContinuousOn M S) (hv : ContinuousOn v S) :
    ContinuousOn (fun τ ↦ v τ ⬝ᵥ (M τ *ᵥ v τ)) S :=
  continuousOn_finsetSum Finset.univ fun i _ ↦
    ((continuous_apply i).comp_continuousOn hv).mul
      ((continuous_apply i).comp_continuousOn (continuousOn_matrix_mulVec hM hv))

/-- Matrix determinant preserves `ContinuousOn` over finite index types. -/
theorem continuousOn_matrix_det {n : Type*} [Fintype n] [DecidableEq n] {S : Set ℝ}
    {M : ℝ → Matrix n n ℝ} (hM : ContinuousOn M S) :
    ContinuousOn (fun τ ↦ (M τ).det) S := by
  simp_rw [Matrix.det_apply']
  exact continuousOn_finsetSum Finset.univ fun σ _ ↦ continuousOn_const.mul
    (continuousOn_finsetProd Finset.univ fun i _ ↦
      (continuous_matrix_entry (σ i) i).comp_continuousOn hM)

/-- **Continuity of nonsingular matrix inversion on any set `S`.** If `M` is continuous on `S` and
`IsUnit (M τ).det` for every `τ ∈ S`, then `τ ↦ (M τ)⁻¹` is continuous on `S`. -/
theorem continuousOn_matrix_inv {n : Type*} [Fintype n] [DecidableEq n] {S : Set ℝ}
    {M : ℝ → Matrix n n ℝ} (hM : ContinuousOn M S) (hdet : ∀ τ ∈ S, IsUnit (M τ).det) :
    ContinuousOn (fun τ ↦ (M τ)⁻¹) S := by
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  have hadj : ContinuousOn (fun τ ↦ (M τ).adjugate i j) S := by
    simp_rw [Matrix.adjugate_apply]
    refine continuousOn_matrix_det <| continuousOn_pi.mpr fun r ↦ continuousOn_pi.mpr fun c ↦ ?_
    by_cases hr : r = j
    · subst hr; simp only [Matrix.updateRow_self]; exact continuousOn_const
    · simp only [Matrix.updateRow_ne hr]; exact (continuous_matrix_entry r c).comp_continuousOn hM
  have hfn : (fun τ ↦ (M τ)⁻¹ i j) = fun τ ↦ ((M τ).det)⁻¹ * (M τ).adjugate i j := by
    ext τ; simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hfn]
  exact ((continuousOn_matrix_det hM).inv₀ fun τ hτ ↦ isUnit_iff_ne_zero.mp (hdet τ hτ)).mul hadj

/-- **Continuity of matrix inversion for positive-definite matrix families.** -/
theorem continuousOn_posDef_inv {n : Type*} [Fintype n] [DecidableEq n] {S : Set ℝ}
    {M : ℝ → Matrix n n ℝ} (hM : ContinuousOn M S) (hpos : ∀ τ ∈ S, (M τ).PosDef) :
    ContinuousOn (fun τ ↦ (M τ)⁻¹) S :=
  continuousOn_matrix_inv hM fun τ hτ ↦ (hpos τ hτ).det_pos.ne'.isUnit

end MatrixContinuity

/-! ### 2. Closed-loop optimal backward adjoint existence -/

section ClosedLoopAdjoint

/-- **Existence and continuity of the closed-loop optimal backward adjoint trajectory.** Given
`t₀ ≤ t₁`, continuous `A`, `H`, `RInv` on `Icc t₀ t₁`, and a differentiable Riccati solution `P` on
`uIcc t₀ t₁`, there exists `z : ℝ → n → ℝ` with `Continuous z`, `z(t₁) = ℓ`, and
`z'(τ) = -A(τ)ᵀ z(τ) + H(τ)ᵀ (R⁻¹(τ) H(τ) P(τ) z(τ))` for all `τ ∈ uIcc t₀ t₁`. -/
theorem exists_hasDerivAt_closedLoopAdjoint {n m s : Type*} [Fintype n] [Fintype m] [Fintype s]
    {A P : ℝ → Matrix n n ℝ} {V : ℝ → Matrix n m ℝ} {QInv : ℝ → Matrix m m ℝ}
    {H : ℝ → Matrix s n ℝ} {RInv : ℝ → Matrix s s ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hA : ContinuousOn A (Icc t₀ t₁)) (hH : ContinuousOn H (Icc t₀ t₁))
    (hRInv : ContinuousOn RInv (Icc t₀ t₁))
    (hP : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt P
      (matrixRiccatiRHS (A τ) (V τ) (QInv τ) (H τ) (RInv τ) (P τ)) τ)
    (ℓ : n → ℝ) :
    ∃ z : ℝ → n → ℝ, Continuous z ∧ z t₁ = ℓ ∧
      ∀ τ ∈ uIcc t₀ t₁, HasDerivAt z
        (adjointRHS (A τ) (H τ) (optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ)) (z τ)) τ := by
  have hP_cont : ContinuousOn P (Icc t₀ t₁) := continuousOn_matrix_of_hasDerivAt ht hP
  let M : ℝ → Matrix n n ℝ := fun τ ↦ -(A τ)ᵀ + (H τ)ᵀ * RInv τ * H τ * P τ
  have hM_cont : ContinuousOn M (Icc t₀ t₁) :=
    (continuousOn_matrix_transpose hA).neg.add
      (continuousOn_matrix_mul
        (continuousOn_matrix_mul
          (continuousOn_matrix_mul (continuousOn_matrix_transpose hH) hRInv) hH) hP_cont)
  obtain ⟨z, hz_cont, hz_end, hz_deriv⟩ :=
    exists_hasDerivAt_linearODE_terminal ht hM_cont continuousOn_const ℓ
  refine ⟨z, hz_cont, hz_end, fun τ hτ ↦ ?_⟩
  have h_rhs : adjointRHS (A τ) (H τ)
      (optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ)) (z τ) = M τ *ᵥ z τ + 0 := by
    simp only [adjointRHS_def, optimalAdjointControl_def, M, add_zero, add_mulVec, neg_mulVec,
      mulVec_mulVec, Matrix.mul_assoc]
  exact h_rhs ▸ hz_deriv τ hτ

end ClosedLoopAdjoint

section RiccatiControlUniqueness

/-- **Pointwise uniqueness of the optimal Riccati adjoint control on nondegenerate horizons.**
When `t₀ < t₁`, `RCov` is continuous and positive definite on `Icc t₀ t₁`, and `u - û` is
continuous on `Icc t₀ t₁`, the dual LQ cost equals `ℓᵀ P(t₁) ℓ` if and only if `u = û` throughout
`Icc t₀ t₁`. -/
theorem dualQuadraticCost_eq_min_iff_eqOn {n m s : Type*} [Fintype n] [Fintype m] [Fintype s]
    [DecidableEq s] {A P : ℝ → Matrix n n ℝ} {V : ℝ → Matrix n m ℝ}
    {QInv : ℝ → Matrix m m ℝ} {H : ℝ → Matrix s n ℝ} {RCov RInv : ℝ → Matrix s s ℝ}
    {z : ℝ → n → ℝ} {u : ℝ → s → ℝ} {ℓ : n → ℝ} {t₀ t₁ : ℝ} (hlt : t₀ < t₁)
    (hPsymm : ∀ τ ∈ uIcc t₀ t₁, (P τ).IsSymm)
    (hRInv : ∀ τ ∈ uIcc t₀ t₁, RCov τ * RInv τ = 1)
    (hP : ∀ τ ∈ uIcc t₀ t₁,
      HasDerivAt P (matrixRiccatiRHS (A τ) (V τ) (QInv τ) (H τ) (RInv τ) (P τ)) τ)
    (hz : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt z (adjointRHS (A τ) (H τ) (u τ) (z τ)) τ)
    (hz_end : z t₁ = ℓ)
    (hint_cost : IntervalIntegrable
      (fun τ ↦ z τ ⬝ᵥ ((V τ * QInv τ * (V τ)ᵀ) *ᵥ z τ) + u τ ⬝ᵥ (RCov τ *ᵥ u τ)) volume t₀ t₁)
    (hRCov_cont : ContinuousOn RCov (Icc t₀ t₁))
    (hRCov_pd : ∀ τ ∈ Icc t₀ t₁, (RCov τ).PosDef)
    (hu_cont : ContinuousOn
      (fun τ ↦ u τ - optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ)) (Icc t₀ t₁)) :
    dualQuadraticCost (P t₀) V QInv RCov t₀ t₁ z u = ℓ ⬝ᵥ (P t₁ *ᵥ ℓ) ↔
      EqOn u (fun τ ↦ optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ)) (Icc t₀ t₁) := by
  set δ : ℝ → s → ℝ := fun τ ↦ u τ - optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ)
  have hφ_cont : ContinuousOn (fun τ ↦ δ τ ⬝ᵥ (RCov τ *ᵥ δ τ)) (Icc t₀ t₁) :=
    continuousOn_quadForm hRCov_cont hu_cont
  have hint_res : IntervalIntegrable (fun τ ↦ δ τ ⬝ᵥ (RCov τ *ᵥ δ τ)) volume t₀ t₁ :=
    (uIcc_of_le hlt.le ▸ hφ_cont).intervalIntegrable
  have hRCovSymm : ∀ τ ∈ uIcc t₀ t₁, (RCov τ).IsSymm := fun τ hτ ↦
    isHermitian_iff_isSymm.mp (hRCov_pd τ (uIcc_of_le hlt.le ▸ hτ)).isHermitian
  rw [dualQuadraticCost_eq_min_iff hPsymm hRInv hP hz hz_end hint_cost hint_res hRCovSymm]
  constructor
  · intro hint0 τ hτ
    have hq0 := eq_zero_of_continuousOn_nonneg_integral_nonpos hlt hφ_cont
      (fun s hs ↦ posSemidef_quad_nonneg (hRCov_pd s hs).posSemidef (δ s)) hint0.le τ hτ
    have hδ0 : δ τ = 0 := by
      by_contra hne
      have hpos : 0 < δ τ ⬝ᵥ (RCov τ *ᵥ δ τ) := by
        simpa only [star_trivial] using (hRCov_pd τ hτ).dotProduct_mulVec_pos hne
      linarith
    exact sub_eq_zero.mp hδ0
  · intro heq
    have hcongr : ∫ τ in t₀..t₁, δ τ ⬝ᵥ (RCov τ *ᵥ δ τ) = ∫ _ in t₀..t₁, (0 : ℝ) :=
      intervalIntegral.integral_congr fun τ hτ ↦ by
        have h0 : δ τ = 0 := sub_eq_zero.mpr (heq (uIcc_of_le hlt.le ▸ hτ))
        simp [h0]
    rw [hcongr, intervalIntegral.integral_zero]

end RiccatiControlUniqueness

/-! ### 3. Uniqueness, symmetry invariance, and positivity invariance of Riccati solutions -/

section RiccatiUniquenessAndPositivity
variable {n m s : Type*} [Fintype n] [Fintype m] [Fintype s]
variable {A P P₁ P₂ : ℝ → Matrix n n ℝ} {V : ℝ → Matrix n m ℝ} {QInv : ℝ → Matrix m m ℝ}
variable {H : ℝ → Matrix s n ℝ} {RCov RInv : ℝ → Matrix s s ℝ} {t₀ t₁ : ℝ}

/-- **Compact-interval uniqueness for the matrix differential Riccati equation.** Any two solutions
`P₁, P₂` of `P' = matrixRiccatiRHS A V QInv H RInv P` on `uIcc t₀ t₁` (`t₀ ≤ t₁`) with continuous
`A`, `H`, `RInv` on `Icc t₀ t₁` and `P₁ t₀ = P₂ t₀` coincide throughout `Icc t₀ t₁`. -/
theorem eqOn_of_hasDerivAt_matrixRiccati (ht : t₀ ≤ t₁)
    (hA : ContinuousOn A (Icc t₀ t₁)) (hH : ContinuousOn H (Icc t₀ t₁))
    (hRInv : ContinuousOn RInv (Icc t₀ t₁)) (h₀ : P₁ t₀ = P₂ t₀)
    (hP₁ : ∀ τ ∈ uIcc t₀ t₁,
      HasDerivAt P₁ (matrixRiccatiRHS (A τ) (V τ) (QInv τ) (H τ) (RInv τ) (P₁ τ)) τ)
    (hP₂ : ∀ τ ∈ uIcc t₀ t₁,
      HasDerivAt P₂ (matrixRiccatiRHS (A τ) (V τ) (QInv τ) (H τ) (RInv τ) (P₂ τ)) τ) :
    EqOn P₁ P₂ (Icc t₀ t₁) := by
  have hP₁_cont : ContinuousOn P₁ (Icc t₀ t₁) := continuousOn_matrix_of_hasDerivAt ht hP₁
  have hP₂_cont : ContinuousOn P₂ (Icc t₀ t₁) := continuousOn_matrix_of_hasDerivAt ht hP₂
  let S : ℝ → Matrix n n ℝ := fun τ ↦ (H τ)ᵀ * RInv τ * H τ
  have hS_cont : ContinuousOn S (Icc t₀ t₁) :=
    continuousOn_matrix_mul (continuousOn_matrix_mul (continuousOn_matrix_transpose hH) hRInv) hH
  let L₁ : ℝ → Matrix n n ℝ := fun τ ↦ A τ - P₁ τ * S τ
  let L₂ : ℝ → Matrix n n ℝ := fun τ ↦ (A τ)ᵀ - S τ * P₂ τ
  obtain ⟨B₁, hB₁_nn, hB₁⟩ := exists_entryBound_of_continuousOn
    (hA.sub (continuousOn_matrix_mul hP₁_cont hS_cont))
  obtain ⟨B₂, _hB₂_nn, hB₂⟩ := exists_entryBound_of_continuousOn
    ((continuousOn_matrix_transpose hA).sub (continuousOn_matrix_mul hS_cont hP₂_cont))
  set B : ℝ := max B₁ B₂
  have hB_nn : 0 ≤ B := hB₁_nn.trans (le_max_left B₁ B₂)
  set K : ℝ := 2 * (Fintype.card n : ℝ) * B
  let δ : ℝ → n × n → ℝ := fun τ p ↦ (P₁ τ - P₂ τ) p.1 p.2
  let dδ : ℝ → n × n → ℝ :=
    fun τ p ↦ (L₁ τ * (P₁ τ - P₂ τ) + (P₁ τ - P₂ τ) * L₂ τ) p.1 p.2
  have hdiff : ∀ τ ∈ Icc t₀ t₁, HasDerivWithinAt δ (dδ τ) (Icc t₀ t₁) τ := by
    intro τ hτ
    have hτu : τ ∈ uIcc t₀ t₁ := uIcc_of_le ht ▸ hτ
    have hmat_eq : matrixRiccatiRHS (A τ) (V τ) (QInv τ) (H τ) (RInv τ) (P₁ τ) -
        matrixRiccatiRHS (A τ) (V τ) (QInv τ) (H τ) (RInv τ) (P₂ τ) =
        L₁ τ * (P₁ τ - P₂ τ) + (P₁ τ - P₂ τ) * L₂ τ := by
      simp only [matrixRiccatiRHS_def, L₁, L₂, S, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    refine (hasDerivAt_pi.mpr fun p ↦ ?_).hasDerivWithinAt
    have hd1 := hasDerivAt_pi.mp (hasDerivAt_pi.mp (hP₁ τ hτu) p.1) p.2
    have hd2 := hasDerivAt_pi.mp (hasDerivAt_pi.mp (hP₂ τ hτu) p.1) p.2
    exact (hd1.sub hd2).congr_deriv (congrArg (fun M : Matrix n n ℝ ↦ M p.1 p.2) hmat_eq)
  have hbound : ∀ τ ∈ Icc t₀ t₁, ‖dδ τ‖ ≤ K * ‖δ τ‖ := fun τ hτ ↦ by
    have hK_nn : 0 ≤ K * ‖δ τ‖ := by positivity
    refine (pi_norm_le_iff_of_nonneg hK_nn).mpr fun p ↦ ?_
    rw [Real.norm_eq_abs]
    change |(L₁ τ * (P₁ τ - P₂ τ)) p.1 p.2 + ((P₁ τ - P₂ τ) * L₂ τ) p.1 p.2| ≤ K * ‖δ τ‖
    have h1 : |(L₁ τ * (P₁ τ - P₂ τ)) p.1 p.2| ≤ (Fintype.card n : ℝ) * B * ‖δ τ‖ := by
      rw [Matrix.mul_apply]
      calc |∑ k : n, L₁ τ p.1 k * (P₁ τ - P₂ τ) k p.2|
          ≤ ∑ k : n, |L₁ τ p.1 k * (P₁ τ - P₂ τ) k p.2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : n, B * ‖δ τ‖ := Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul]
            exact mul_le_mul ((hB₁ τ hτ p.1 k).trans (le_max_left B₁ B₂))
              (Real.norm_eq_abs _ ▸ norm_le_pi_norm (δ τ) (k, p.2)) (abs_nonneg _) hB_nn
        _ = (Fintype.card n : ℝ) * B * ‖δ τ‖ := by simp [mul_assoc]
    have h2 : |((P₁ τ - P₂ τ) * L₂ τ) p.1 p.2| ≤ (Fintype.card n : ℝ) * B * ‖δ τ‖ := by
      rw [Matrix.mul_apply]
      calc |∑ k : n, (P₁ τ - P₂ τ) p.1 k * L₂ τ k p.2|
          ≤ ∑ k : n, |(P₁ τ - P₂ τ) p.1 k * L₂ τ k p.2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : n, ‖δ τ‖ * B := Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul]
            exact mul_le_mul (Real.norm_eq_abs _ ▸ norm_le_pi_norm (δ τ) (p.1, k))
              ((hB₂ τ hτ k p.2).trans (le_max_right B₁ B₂)) (abs_nonneg _) (norm_nonneg _)
        _ = (Fintype.card n : ℝ) * B * ‖δ τ‖ := by simp [mul_comm (‖δ τ‖) B, mul_assoc]
    calc |(L₁ τ * (P₁ τ - P₂ τ)) p.1 p.2 + ((P₁ τ - P₂ τ) * L₂ τ) p.1 p.2|
        ≤ |(L₁ τ * (P₁ τ - P₂ τ)) p.1 p.2| + |((P₁ τ - P₂ τ) * L₂ τ) p.1 p.2| := abs_add_le _ _
      _ ≤ (Fintype.card n : ℝ) * B * ‖δ τ‖ + (Fintype.card n : ℝ) * B * ‖δ τ‖ := add_le_add h1 h2
      _ = K * ‖δ τ‖ := by simp only [K]; ring
  have hδ0 : δ t₀ = 0 := by ext p; simp [δ, h₀]
  have hzero := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc hdiff hbound
    ⟨le_rfl, ht⟩ hδ0
  intro τ hτ
  ext i j
  exact sub_eq_zero.mp (congrFun (hzero τ hτ) (i, j))

/-- **Automatic symmetry invariance of Riccati solutions.** Any solution `P` of
`P' = matrixRiccatiRHS A V QInv H RInv P` on `uIcc t₀ t₁` (`t₀ ≤ t₁`) with `(P t₀).IsSymm`,
symmetric `QInv τ` and `RInv τ`, and continuous `A`, `H`, `RInv` on `Icc t₀ t₁` remains symmetric
for all `τ ∈ uIcc t₀ t₁`. -/
theorem isSymm_of_hasDerivAt_matrixRiccati (ht : t₀ ≤ t₁)
    (hA : ContinuousOn A (Icc t₀ t₁)) (hH : ContinuousOn H (Icc t₀ t₁))
    (hRInv : ContinuousOn RInv (Icc t₀ t₁))
    (hQsymm : ∀ τ ∈ uIcc t₀ t₁, (QInv τ).IsSymm) (hRsymm : ∀ τ ∈ uIcc t₀ t₁, (RInv τ).IsSymm)
    (hP₀ : (P t₀).IsSymm)
    (hP : ∀ τ ∈ uIcc t₀ t₁,
      HasDerivAt P (matrixRiccatiRHS (A τ) (V τ) (QInv τ) (H τ) (RInv τ) (P τ)) τ) :
    ∀ τ ∈ uIcc t₀ t₁, (P τ).IsSymm := by
  have hPT : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt (fun t ↦ (P t)ᵀ)
      (matrixRiccatiRHS (A τ) (V τ) (QInv τ) (H τ) (RInv τ) (P τ)ᵀ) τ := by
    intro τ hτ
    have hRHS_T : (matrixRiccatiRHS (A τ) (V τ) (QInv τ) (H τ) (RInv τ) (P τ))ᵀ =
        matrixRiccatiRHS (A τ) (V τ) (QInv τ) (H τ) (RInv τ) (P τ)ᵀ := by
      rw [matrixRiccatiRHS_def, matrixRiccatiRHS_def, transpose_sub, transpose_add, transpose_add]
      simp only [transpose_mul, transpose_transpose, (hQsymm τ hτ).eq, (hRsymm τ hτ).eq,
        Matrix.mul_assoc]
      rw [add_comm ((P τ)ᵀ * (A τ)ᵀ) (A τ * (P τ)ᵀ)]
    rw [← hRHS_T]
    exact hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦
      hasDerivAt_pi.mp (hasDerivAt_pi.mp (hP τ hτ) j) i
  have heq := eqOn_of_hasDerivAt_matrixRiccati ht hA hH hRInv hP₀.eq hPT hP
  exact fun τ hτ ↦ heq (uIcc_of_le ht ▸ hτ)

/-- **Positive-semidefinite cone invariance of Riccati solutions.** Along any solution `P` on
`uIcc t₀ t₁` (`t₀ ≤ t₁`) with `(P t₀).PosSemidef`, `(QInv τ).PosSemidef`, `(RCov τ).PosSemidef`,
`RCov τ * RInv τ = 1`, `(RInv τ).IsSymm`, and continuous coefficients on `Icc t₀ t₁`, `(P τ)` is
positive semidefinite for every `τ ∈ Icc t₀ t₁`. -/
theorem posSemidef_of_hasDerivAt_matrixRiccati [DecidableEq s] (ht : t₀ ≤ t₁)
    (hA : ContinuousOn A (Icc t₀ t₁)) (hV : ContinuousOn V (Icc t₀ t₁))
    (hQInv : ContinuousOn QInv (Icc t₀ t₁)) (hH : ContinuousOn H (Icc t₀ t₁))
    (hRInv : ContinuousOn RInv (Icc t₀ t₁)) (hRCov : ContinuousOn RCov (Icc t₀ t₁))
    (hQPSD : ∀ τ ∈ Icc t₀ t₁, (QInv τ).PosSemidef)
    (hRCovPSD : ∀ τ ∈ Icc t₀ t₁, (RCov τ).PosSemidef)
    (hRsymm : ∀ τ ∈ Icc t₀ t₁, (RInv τ).IsSymm)
    (hRCovRInv : ∀ τ ∈ Icc t₀ t₁, RCov τ * RInv τ = 1)
    (hP₀ : (P t₀).PosSemidef)
    (hP : ∀ τ ∈ uIcc t₀ t₁,
      HasDerivAt P (matrixRiccatiRHS (A τ) (V τ) (QInv τ) (H τ) (RInv τ) (P τ)) τ) :
    ∀ τ ∈ Icc t₀ t₁, (P τ).PosSemidef := by
  have hQsymm : ∀ τ ∈ uIcc t₀ t₁, (QInv τ).IsSymm := fun τ hτ ↦
    isHermitian_iff_isSymm.mp (hQPSD τ (uIcc_of_le ht ▸ hτ)).isHermitian
  have hPsymm := isSymm_of_hasDerivAt_matrixRiccati ht hA hH hRInv hQsymm
    (fun τ hτ ↦ hRsymm τ (uIcc_of_le ht ▸ hτ))
    (isHermitian_iff_isSymm.mp hP₀.isHermitian) hP
  intro τ₁ hτ₁
  have hsub : Icc t₀ τ₁ ⊆ Icc t₀ t₁ := Icc_subset_Icc_right hτ₁.2
  have hsub_u : uIcc t₀ τ₁ ⊆ uIcc t₀ t₁ := by
    rw [uIcc_of_le hτ₁.1, uIcc_of_le ht]; exact hsub
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_iff_isSymm.mpr (hPsymm τ₁ (uIcc_of_le ht ▸ hτ₁)), fun ℓ ↦ ?_⟩
  obtain ⟨z, hz_cont, hz_end, hz_deriv⟩ := exists_hasDerivAt_closedLoopAdjoint hτ₁.1
    (hA.mono hsub) (hH.mono hsub) (hRInv.mono hsub) (fun τ hτ ↦ hP τ (hsub_u hτ)) ℓ
  have hP_cont : ContinuousOn P (Icc t₀ τ₁) := (continuousOn_matrix_of_hasDerivAt ht hP).mono hsub
  have hVQ_cont : ContinuousOn (fun τ ↦ V τ * QInv τ * (V τ)ᵀ) (Icc t₀ τ₁) :=
    continuousOn_matrix_mul (continuousOn_matrix_mul (hV.mono hsub) (hQInv.mono hsub))
      (continuousOn_matrix_transpose (hV.mono hsub))
  have hu_cont : ContinuousOn (fun τ ↦ optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ))
      (Icc t₀ τ₁) :=
    continuousOn_matrix_mulVec
      (continuousOn_matrix_mul (continuousOn_matrix_mul (hRInv.mono hsub) (hH.mono hsub)) hP_cont)
      hz_cont.continuousOn
  have hint_zVQ : IntervalIntegrable (fun τ ↦ z τ ⬝ᵥ ((V τ * QInv τ * (V τ)ᵀ) *ᵥ z τ))
      volume t₀ τ₁ :=
    (uIcc_of_le hτ₁.1 ▸ continuousOn_quadForm hVQ_cont hz_cont.continuousOn).intervalIntegrable
  have hint_uRu : IntervalIntegrable (fun τ ↦ optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ) ⬝ᵥ
      (RCov τ *ᵥ optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ))) volume t₀ τ₁ :=
    (uIcc_of_le hτ₁.1 ▸ continuousOn_quadForm (hRCov.mono hsub) hu_cont).intervalIntegrable
  have hopt := dualQuadraticCost_optimal_eq
    (fun τ hτ ↦ hPsymm τ (hsub_u hτ))
    (fun τ hτ ↦ hRCovRInv τ (hsub (uIcc_of_le hτ₁.1 ▸ hτ)))
    (fun τ hτ ↦ hP τ (hsub_u hτ))
    (fun τ hτ ↦ isHermitian_iff_isSymm.mp
      (hRCovPSD τ (hsub (uIcc_of_le hτ₁.1 ▸ hτ))).isHermitian)
    hz_deriv hz_end (hint_zVQ.add hint_uRu)
  rw [star_trivial, ← hopt, dualQuadraticCost_def]
  refine add_nonneg (posSemidef_quad_nonneg hP₀ (z t₀))
    (intervalIntegral.integral_nonneg hτ₁.1 fun τ hτ ↦ add_nonneg ?_
      (posSemidef_quad_nonneg (hRCovPSD τ (hsub hτ)) _))
  rw [← quadForm_conj_eq (V τ) (QInv τ) (z τ)]
  exact posSemidef_quad_nonneg (hQPSD τ (hsub hτ)) _

/-- **Positive-definite cone invariance of Riccati solutions.** Under the hypotheses of
`PaperLib.Matrix.posSemidef_of_hasDerivAt_matrixRiccati`, if `(P t₀).PosDef`, then `(P τ).PosDef`
for every `τ ∈ Icc t₀ t₁`. -/
theorem posDef_of_hasDerivAt_matrixRiccati [DecidableEq s] (ht : t₀ ≤ t₁)
    (hA : ContinuousOn A (Icc t₀ t₁)) (hV : ContinuousOn V (Icc t₀ t₁))
    (hQInv : ContinuousOn QInv (Icc t₀ t₁)) (hH : ContinuousOn H (Icc t₀ t₁))
    (hRInv : ContinuousOn RInv (Icc t₀ t₁)) (hRCov : ContinuousOn RCov (Icc t₀ t₁))
    (hQPSD : ∀ τ ∈ Icc t₀ t₁, (QInv τ).PosSemidef)
    (hRCovPSD : ∀ τ ∈ Icc t₀ t₁, (RCov τ).PosSemidef)
    (hRsymm : ∀ τ ∈ Icc t₀ t₁, (RInv τ).IsSymm)
    (hRCovRInv : ∀ τ ∈ Icc t₀ t₁, RCov τ * RInv τ = 1)
    (hP₀ : (P t₀).PosDef)
    (hP : ∀ τ ∈ uIcc t₀ t₁,
      HasDerivAt P (matrixRiccatiRHS (A τ) (V τ) (QInv τ) (H τ) (RInv τ) (P τ)) τ) :
    ∀ τ ∈ Icc t₀ t₁, (P τ).PosDef := by
  have hPSD := posSemidef_of_hasDerivAt_matrixRiccati ht hA hV hQInv hH hRInv hRCov hQPSD
    hRCovPSD hRsymm hRCovRInv hP₀.posSemidef hP
  intro τ₁ hτ₁
  have hsub : Icc t₀ τ₁ ⊆ Icc t₀ t₁ := Icc_subset_Icc_right hτ₁.2
  have hsub_u : uIcc t₀ τ₁ ⊆ uIcc t₀ t₁ := by
    rw [uIcc_of_le hτ₁.1, uIcc_of_le ht]; exact hsub
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(hPSD τ₁ hτ₁).isHermitian, fun ℓ hℓ ↦ ?_⟩
  obtain ⟨z, hz_cont, hz_end, hz_deriv⟩ := exists_hasDerivAt_closedLoopAdjoint hτ₁.1
    (hA.mono hsub) (hH.mono hsub) (hRInv.mono hsub) (fun τ hτ ↦ hP τ (hsub_u hτ)) ℓ
  have hP_cont : ContinuousOn P (Icc t₀ τ₁) := (continuousOn_matrix_of_hasDerivAt ht hP).mono hsub
  have hz0_ne : z t₀ ≠ 0 := by
    intro hz0
    let M : ℝ → Matrix n n ℝ := fun τ ↦ -(A τ)ᵀ + (H τ)ᵀ * RInv τ * H τ * P τ
    have hM_cont : ContinuousOn M (Icc t₀ τ₁) :=
      (continuousOn_matrix_transpose (hA.mono hsub)).neg.add
        (continuousOn_matrix_mul
          (continuousOn_matrix_mul
            (continuousOn_matrix_mul (continuousOn_matrix_transpose (hH.mono hsub))
              (hRInv.mono hsub)) (hH.mono hsub)) hP_cont)
    have hz_lin : ∀ τ ∈ uIcc t₀ τ₁, HasDerivAt z (M τ *ᵥ z τ + 0) τ := fun τ hτ ↦ by
      have h_rhs : M τ *ᵥ z τ + 0 = adjointRHS (A τ) (H τ)
          (optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ)) (z τ) := by
        simp only [adjointRHS_def, optimalAdjointControl_def, M, add_zero, add_mulVec, neg_mulVec,
          mulVec_mulVec, Matrix.mul_assoc]
      exact h_rhs.symm ▸ hz_deriv τ hτ
    have h0_lin : ∀ τ ∈ uIcc t₀ τ₁, HasDerivAt (fun _ : ℝ ↦ (0 : n → ℝ))
        (M τ *ᵥ (0 : n → ℝ) + 0) τ := fun τ _ ↦ by
      simpa using hasDerivAt_const τ (0 : n → ℝ)
    have heq := eqOn_of_hasDerivAt_linearODE_init hτ₁.1 hM_cont hz0 hz_lin h0_lin
    exact hℓ (hz_end.symm.trans (heq ⟨hτ₁.1, le_rfl⟩))
  have hVQ_cont : ContinuousOn (fun τ ↦ V τ * QInv τ * (V τ)ᵀ) (Icc t₀ τ₁) :=
    continuousOn_matrix_mul (continuousOn_matrix_mul (hV.mono hsub) (hQInv.mono hsub))
      (continuousOn_matrix_transpose (hV.mono hsub))
  have hu_cont : ContinuousOn (fun τ ↦ optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ))
      (Icc t₀ τ₁) :=
    continuousOn_matrix_mulVec
      (continuousOn_matrix_mul (continuousOn_matrix_mul (hRInv.mono hsub) (hH.mono hsub)) hP_cont)
      hz_cont.continuousOn
  have hint_zVQ : IntervalIntegrable (fun τ ↦ z τ ⬝ᵥ ((V τ * QInv τ * (V τ)ᵀ) *ᵥ z τ))
      volume t₀ τ₁ :=
    (uIcc_of_le hτ₁.1 ▸ continuousOn_quadForm hVQ_cont hz_cont.continuousOn).intervalIntegrable
  have hint_uRu : IntervalIntegrable (fun τ ↦ optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ) ⬝ᵥ
      (RCov τ *ᵥ optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ))) volume t₀ τ₁ :=
    (uIcc_of_le hτ₁.1 ▸ continuousOn_quadForm (hRCov.mono hsub) hu_cont).intervalIntegrable
  have hopt := dualQuadraticCost_optimal_eq
    (fun τ hτ ↦ isHermitian_iff_isSymm.mp
      (hPSD τ (hsub (uIcc_of_le hτ₁.1 ▸ hτ))).isHermitian)
    (fun τ hτ ↦ hRCovRInv τ (hsub (uIcc_of_le hτ₁.1 ▸ hτ)))
    (fun τ hτ ↦ hP τ (hsub_u hτ))
    (fun τ hτ ↦ isHermitian_iff_isSymm.mp
      (hRCovPSD τ (hsub (uIcc_of_le hτ₁.1 ▸ hτ))).isHermitian)
    hz_deriv hz_end (hint_zVQ.add hint_uRu)
  rw [star_trivial, ← hopt, dualQuadraticCost_def]
  have hinit_pos : 0 < z t₀ ⬝ᵥ (P t₀ *ᵥ z t₀) := by
    simpa only [star_trivial] using hP₀.dotProduct_mulVec_pos hz0_ne
  have hint_nn : 0 ≤ ∫ τ in t₀..τ₁, (z τ ⬝ᵥ ((V τ * QInv τ * (V τ)ᵀ) *ᵥ z τ) +
      optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ) ⬝ᵥ
        (RCov τ *ᵥ optimalAdjointControl (P τ) (H τ) (RInv τ) (z τ))) :=
    intervalIntegral.integral_nonneg hτ₁.1 fun τ hτ ↦ add_nonneg
      (by
        rw [← quadForm_conj_eq (V τ) (QInv τ) (z τ)]
        exact posSemidef_quad_nonneg (hQPSD τ (hsub hτ)) _)
      (posSemidef_quad_nonneg (hRCovPSD τ (hsub hτ)) _)
  linarith

end RiccatiUniquenessAndPositivity

/-! ### 4. Global no-escape existence of the matrix differential Riccati flow -/

section RiccatiExistence
variable {n m s : Type*} [Fintype n] [Fintype m] [Fintype s]

/-- **Global compact-interval existence for the matrix differential Riccati IVP.** Given
`t₀ ≤ t₁`, continuous `A`, `V`, `QInv`, `H`, `RInv` on `Icc t₀ t₁`, and positive-semidefinite
`P₀`, `QInv τ`, `RInv τ`, the lifted `2n × 2n` Hamiltonian flow remains nonsingular throughout
`Icc t₀ t₁` and `P(τ) = V_m(τ) U(τ)⁻¹` globally solves `P' = matrixRiccatiRHS A V QInv H RInv P` on
`uIcc t₀ t₁` with `P(t₀) = P₀` and `(P τ).IsSymm` on `uIcc t₀ t₁`. -/
theorem exists_hasDerivAt_matrixRiccati {A : ℝ → Matrix n n ℝ} {V : ℝ → Matrix n m ℝ}
    {QInv : ℝ → Matrix m m ℝ} {H : ℝ → Matrix s n ℝ} {RInv : ℝ → Matrix s s ℝ}
    {P₀ : Matrix n n ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hA : ContinuousOn A (Icc t₀ t₁)) (hV : ContinuousOn V (Icc t₀ t₁))
    (hQInv : ContinuousOn QInv (Icc t₀ t₁)) (hH : ContinuousOn H (Icc t₀ t₁))
    (hRInv : ContinuousOn RInv (Icc t₀ t₁)) (hP₀ : P₀.PosSemidef)
    (hQPSD : ∀ τ ∈ Icc t₀ t₁, (QInv τ).PosSemidef)
    (hRPSD : ∀ τ ∈ Icc t₀ t₁, (RInv τ).PosSemidef) :
    ∃ P : ℝ → Matrix n n ℝ, P t₀ = P₀ ∧ (∀ τ ∈ uIcc t₀ t₁, (P τ).IsSymm) ∧
      ∀ τ ∈ uIcc t₀ t₁,
        HasDerivAt P (matrixRiccatiRHS (A τ) (V τ) (QInv τ) (H τ) (RInv τ) (P τ)) τ := by
  classical
  let QBar : ℝ → Matrix n n ℝ := fun τ ↦ V τ * QInv τ * (V τ)ᵀ
  let S : ℝ → Matrix n n ℝ := fun τ ↦ (H τ)ᵀ * RInv τ * H τ
  let Ham : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ := fun τ ↦ riccatiHamiltonian (A τ) (QBar τ) (S τ)
  have hQBar_cont : ContinuousOn QBar (Icc t₀ t₁) :=
    continuousOn_matrix_mul (continuousOn_matrix_mul hV hQInv) (continuousOn_matrix_transpose hV)
  have hS_cont : ContinuousOn S (Icc t₀ t₁) :=
    continuousOn_matrix_mul (continuousOn_matrix_mul (continuousOn_matrix_transpose hH) hRInv) hH
  have hHam_cont : ContinuousOn Ham (Icc t₀ t₁) := by
    refine continuousOn_pi.mpr fun r ↦ continuousOn_pi.mpr fun c ↦ ?_
    cases r with
    | inl i =>
      cases c with
      | inl j =>
        change ContinuousOn (fun τ ↦ -(A τ j i)) (Icc t₀ t₁)
        exact ((continuous_matrix_entry j i).comp_continuousOn hA).neg
      | inr j =>
        change ContinuousOn (fun τ ↦ S τ i j) (Icc t₀ t₁)
        exact (continuous_matrix_entry i j).comp_continuousOn hS_cont
    | inr i =>
      cases c with
      | inl j =>
        change ContinuousOn (fun τ ↦ QBar τ i j) (Icc t₀ t₁)
        exact (continuous_matrix_entry i j).comp_continuousOn hQBar_cont
      | inr j =>
        change ContinuousOn (fun τ ↦ A τ i j) (Icc t₀ t₁)
        exact (continuous_matrix_entry i j).comp_continuousOn hA
  have hcol (j : n) : ∃ x : ℝ → n ⊕ n → ℝ, Continuous x ∧
      x t₀ = Sum.elim (fun i ↦ (1 : Matrix n n ℝ) i j) (fun i ↦ P₀ i j) ∧
      ∀ τ ∈ uIcc t₀ t₁, HasDerivAt x (Ham τ *ᵥ x τ + 0) τ :=
    exists_hasDerivAt_linearODE_init ht hHam_cont continuousOn_const _
  choose X hX_cont hX_init hX_deriv using hcol
  let U : ℝ → Matrix n n ℝ := fun τ ↦ Matrix.of fun i j ↦ X j τ (Sum.inl i)
  let Vm : ℝ → Matrix n n ℝ := fun τ ↦ Matrix.of fun i j ↦ X j τ (Sum.inr i)
  have hU_init : U t₀ = 1 := by
    ext i j; simp [U, hX_init j]
  have hVm_init : Vm t₀ = P₀ := by
    ext i j; simp [Vm, hX_init j]
  have hU_deriv : ∀ τ ∈ uIcc t₀ t₁, ∀ i j,
      HasDerivAt (fun t ↦ U t i j) ((-(A τ)ᵀ * U τ + S τ * Vm τ) i j) τ := by
    intro τ hτ i j
    have hd := hasDerivAt_pi.mp (hX_deriv j τ hτ) (Sum.inl i)
    refine hd.congr_deriv ?_
    simp [U, Vm, Ham, riccatiHamiltonian_def, mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.mul_apply]
  have hVm_deriv : ∀ τ ∈ uIcc t₀ t₁, ∀ i j,
      HasDerivAt (fun t ↦ Vm t i j) ((QBar τ * U τ + A τ * Vm τ) i j) τ := by
    intro τ hτ i j
    have hd := hasDerivAt_pi.mp (hX_deriv j τ hτ) (Sum.inr i)
    refine hd.congr_deriv ?_
    simp [U, Vm, Ham, riccatiHamiltonian_def, mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.mul_apply]
  have hU_cont : Continuous U := continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply (Sum.inl i)).comp (hX_cont j)
  have hVm_cont : Continuous Vm := continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply (Sum.inr i)).comp (hX_cont j)
  have hQBar_PSD : ∀ τ ∈ Icc t₀ t₁, (QBar τ).PosSemidef := fun τ hτ ↦ by
    have hEq : QBar τ = ((V τ)ᵀ)ᴴ * QInv τ * (V τ)ᵀ := by
      simp [QBar, conjTranspose_eq_transpose_of_trivial]
    rw [hEq]; exact (hQPSD τ hτ).conjTranspose_mul_mul_same (V τ)ᵀ
  have hS_PSD : ∀ τ ∈ Icc t₀ t₁, (S τ).PosSemidef := fun τ hτ ↦ by
    have hEq : S τ = (H τ)ᴴ * RInv τ * H τ := by
      simp [S, conjTranspose_eq_transpose_of_trivial]
    rw [hEq]; exact (hRPSD τ hτ).conjTranspose_mul_mul_same (H τ)
  have hdet : ∀ τ₁ ∈ Icc t₀ t₁, IsUnit (U τ₁).det := by
    intro τ₁ hτ₁
    rw [isUnit_iff_ne_zero]
    intro hdet0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    rcases eq_or_lt_of_le hτ₁.1 with rfl | hlt
    · rw [hU_init, one_mulVec] at hv0
      exact hv_ne hv0
    · have hsub : Icc t₀ τ₁ ⊆ Icc t₀ t₁ := Icc_subset_Icc_right hτ₁.2
      have hsub_u : uIcc t₀ τ₁ ⊆ uIcc t₀ t₁ := by
        rw [uIcc_of_le hlt.le, uIcc_of_le ht]; exact hsub
      let u : ℝ → n → ℝ := fun τ ↦ U τ *ᵥ v
      let w : ℝ → n → ℝ := fun τ ↦ Vm τ *ᵥ v
      have hu_deriv : ∀ τ ∈ uIcc t₀ τ₁, HasDerivAt u (-(A τ)ᵀ *ᵥ u τ + S τ *ᵥ w τ) τ := by
        intro τ hτ
        refine hasDerivAt_pi.mpr fun i ↦ ?_
        have hsum : HasDerivAt (fun t ↦ ∑ j : n, U t i j * v j)
            (∑ j : n, (-(A τ)ᵀ * U τ + S τ * Vm τ) i j * v j) τ :=
          HasDerivAt.fun_sum fun j _ ↦ (hU_deriv τ (hsub_u hτ) i j).mul_const (v j)
        refine hsum.congr_deriv ?_
        simp only [u, w, Matrix.add_apply, add_mul, Finset.sum_add_distrib, Pi.add_apply,
          mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
        congr 1 <;> {
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
        }
      have hw_deriv : ∀ τ ∈ uIcc t₀ τ₁, HasDerivAt w (QBar τ *ᵥ u τ + A τ *ᵥ w τ) τ := by
        intro τ hτ
        refine hasDerivAt_pi.mpr fun i ↦ ?_
        have hsum : HasDerivAt (fun t ↦ ∑ j : n, Vm t i j * v j)
            (∑ j : n, (QBar τ * U τ + A τ * Vm τ) i j * v j) τ :=
          HasDerivAt.fun_sum fun j _ ↦ (hVm_deriv τ (hsub_u hτ) i j).mul_const (v j)
        refine hsum.congr_deriv ?_
        simp only [u, w, Matrix.add_apply, add_mul, Finset.sum_add_distrib, Pi.add_apply,
          mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
        congr 1 <;> {
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
        }
      let φ : ℝ → ℝ := fun τ ↦ w τ ⬝ᵥ (S τ *ᵥ w τ) + u τ ⬝ᵥ (QBar τ *ᵥ u τ)
      have hpair_deriv : ∀ τ ∈ uIcc t₀ τ₁, HasDerivAt (fun t ↦ u t ⬝ᵥ w t) (φ τ) τ := by
        intro τ hτ
        have hd : HasDerivAt (fun t ↦ ∑ i : n, u t i * w t i)
            (∑ i : n, ((-(A τ)ᵀ *ᵥ u τ + S τ *ᵥ w τ) i * w τ i +
              u τ i * (QBar τ *ᵥ u τ + A τ *ᵥ w τ) i)) τ :=
          HasDerivAt.fun_sum fun i _ ↦
            (hasDerivAt_pi.mp (hu_deriv τ hτ) i).mul (hasDerivAt_pi.mp (hw_deriv τ hτ) i)
        refine hd.congr_deriv ?_
        have h1 : (∑ i : n, ((-(A τ)ᵀ *ᵥ u τ + S τ *ᵥ w τ) i * w τ i +
            u τ i * (QBar τ *ᵥ u τ + A τ *ᵥ w τ) i)) =
            (-(A τ)ᵀ *ᵥ u τ + S τ *ᵥ w τ) ⬝ᵥ w τ + u τ ⬝ᵥ (QBar τ *ᵥ u τ + A τ *ᵥ w τ) := by
          simp [dotProduct, Finset.sum_add_distrib]
        have hA_cancel : ((A τ)ᵀ *ᵥ u τ) ⬝ᵥ w τ = u τ ⬝ᵥ (A τ *ᵥ w τ) :=
          transpose_mulVec_dotProduct (A τ) (u τ) (w τ)
        have hS_symm : (S τ *ᵥ w τ) ⬝ᵥ w τ = w τ ⬝ᵥ (S τ *ᵥ w τ) := dotProduct_comm _ _
        rw [h1, add_dotProduct, neg_mulVec, neg_dotProduct, dotProduct_add, hA_cancel, hS_symm]
        dsimp only [φ]
        ring
      have hu_cont : ContinuousOn u (Icc t₀ τ₁) :=
        continuousOn_matrix_mulVec hU_cont.continuousOn continuousOn_const
      have hw_cont : ContinuousOn w (Icc t₀ τ₁) :=
        continuousOn_matrix_mulVec hVm_cont.continuousOn continuousOn_const
      have hφ_cont : ContinuousOn φ (Icc t₀ τ₁) :=
        (continuousOn_quadForm (hS_cont.mono hsub) hw_cont).add
          (continuousOn_quadForm (hQBar_cont.mono hsub) hu_cont)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hpair_deriv
        (uIcc_of_le hlt.le ▸ hφ_cont).intervalIntegrable
      have hu_end : u τ₁ = 0 := hv0
      have hu_init : u t₀ = v := by simp [u, hU_init]
      have hw_init : w t₀ = P₀ *ᵥ v := by simp [w, hVm_init]
      rw [hu_end, zero_dotProduct, hu_init, hw_init, zero_sub] at hftc
      have hint_le : ∫ τ in t₀..τ₁, φ τ ≤ 0 := by
        linarith [posSemidef_quad_nonneg hP₀ v]
      have hφ_nn : ∀ τ ∈ Icc t₀ τ₁, 0 ≤ φ τ := fun τ hτ ↦
        add_nonneg (posSemidef_quad_nonneg (hS_PSD τ (hsub hτ)) (w τ))
          (posSemidef_quad_nonneg (hQBar_PSD τ (hsub hτ)) (u τ))
      have hφ_zero := eq_zero_of_continuousOn_nonneg_integral_nonpos hlt hφ_cont hφ_nn hint_le
      have hSw_zero : ∀ τ ∈ Icc t₀ τ₁, S τ *ᵥ w τ = 0 := fun τ hτ ↦ by
        have h0 := hφ_zero τ hτ
        have hq1 := posSemidef_quad_nonneg (hS_PSD τ (hsub hτ)) (w τ)
        have hq2 := posSemidef_quad_nonneg (hQBar_PSD τ (hsub hτ)) (u τ)
        exact mulVec_eq_zero_of_quad_eq_zero (hS_PSD τ (hsub hτ)) (by linarith)
      have hu_hom : ∀ τ ∈ uIcc t₀ τ₁, HasDerivAt u (-(A τ)ᵀ *ᵥ u τ + 0) τ := fun τ hτ ↦ by
        have h0 := hSw_zero τ (uIcc_of_le hlt.le ▸ hτ)
        simpa only [h0, neg_mulVec] using hu_deriv τ hτ
      have h0_hom : ∀ τ ∈ uIcc t₀ τ₁, HasDerivAt (fun _ : ℝ ↦ (0 : n → ℝ))
          (-(A τ)ᵀ *ᵥ (0 : n → ℝ) + 0) τ := fun τ _ ↦ by
        simpa using hasDerivAt_const τ (0 : n → ℝ)
      have heq := eqOn_of_hasDerivAt_linearODE_terminal hlt.le
        ((continuousOn_matrix_transpose (hA.mono hsub)).neg) hu_end hu_hom h0_hom
      exact hv_ne (hu_init.symm.trans (heq ⟨le_rfl, hlt.le⟩))
  let P : ℝ → Matrix n n ℝ := fun τ ↦ mobiusQuotient (U τ) (Vm τ)
  have hP_init : P t₀ = P₀ := by
    simp [P, mobiusQuotient_def, hU_init, hVm_init]
  have hP_deriv : ∀ τ ∈ uIcc t₀ t₁,
      HasDerivAt P (matrixRiccatiRHS (A τ) (V τ) (QInv τ) (H τ) (RInv τ) (P τ)) τ := by
    intro τ hτ
    refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
    convert hasDerivAt_mobiusQuotient_riccati (hU_deriv τ hτ) (hVm_deriv τ hτ)
      (hdet τ (uIcc_of_le ht ▸ hτ)) i j using 1
    simp only [P, QBar, S, matrixRiccatiRHS_def, Matrix.mul_assoc]
  have hPsymm := isSymm_of_hasDerivAt_matrixRiccati ht hA hH hRInv
    (fun τ hτ ↦ isHermitian_iff_isSymm.mp (hQPSD τ (uIcc_of_le ht ▸ hτ)).isHermitian)
    (fun τ hτ ↦ isHermitian_iff_isSymm.mp (hRPSD τ (uIcc_of_le ht ▸ hτ)).isHermitian)
    (hP_init.symm ▸ isHermitian_iff_isSymm.mp hP₀.isHermitian) hP_deriv
  exact ⟨P, hP_init, hPsymm, hP_deriv⟩

/-- **Global existence and uniqueness of symmetric positive-semidefinite Riccati solutions.** For
continuous `A`, `V`, `Q`, `H`, `R` on `Icc t₀ t₁` (`t₀ ≤ t₁`) with positive-semidefinite `P₀` and
positive-definite `Q τ` and `R τ`, there exists a Riccati solution `P` on `uIcc t₀ t₁` with
`P t₀ = P₀` that is symmetric and positive semidefinite throughout `Icc t₀ t₁` and unique on
`Icc t₀ t₁`. -/
theorem exists_unique_hasDerivAt_matrixRiccati_posSemidef [DecidableEq m] [DecidableEq s]
    {A : ℝ → Matrix n n ℝ} {V : ℝ → Matrix n m ℝ} {Q : ℝ → Matrix m m ℝ}
    {H : ℝ → Matrix s n ℝ} {R : ℝ → Matrix s s ℝ} {P₀ : Matrix n n ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) (hA : ContinuousOn A (Icc t₀ t₁)) (hV : ContinuousOn V (Icc t₀ t₁))
    (hQ_cont : ContinuousOn Q (Icc t₀ t₁)) (hH : ContinuousOn H (Icc t₀ t₁))
    (hR_cont : ContinuousOn R (Icc t₀ t₁)) (hP₀ : P₀.PosSemidef)
    (hQ : ∀ τ ∈ Icc t₀ t₁, (Q τ).PosDef) (hR : ∀ τ ∈ Icc t₀ t₁, (R τ).PosDef) :
    ∃ P : ℝ → Matrix n n ℝ, P t₀ = P₀ ∧
      (∀ τ ∈ Icc t₀ t₁, (P τ).IsSymm ∧ (P τ).PosSemidef) ∧
      (∀ τ ∈ uIcc t₀ t₁, HasDerivAt P
        (matrixRiccatiRHS (A τ) (V τ) (Q τ)⁻¹ (H τ) (R τ)⁻¹ (P τ)) τ) ∧
      ∀ P' : ℝ → Matrix n n ℝ, P' t₀ = P₀ →
        (∀ τ ∈ uIcc t₀ t₁, HasDerivAt P'
          (matrixRiccatiRHS (A τ) (V τ) (Q τ)⁻¹ (H τ) (R τ)⁻¹ (P' τ)) τ) →
        EqOn P' P (Icc t₀ t₁) := by
  have hQInv_cont := continuousOn_posDef_inv hQ_cont hQ
  have hRInv_cont := continuousOn_posDef_inv hR_cont hR
  have hQInv_PSD : ∀ τ ∈ Icc t₀ t₁, ((Q τ)⁻¹).PosSemidef :=
    fun τ hτ ↦ (hQ τ hτ).inv.posSemidef
  have hRInv_PSD : ∀ τ ∈ Icc t₀ t₁, ((R τ)⁻¹).PosSemidef :=
    fun τ hτ ↦ (hR τ hτ).inv.posSemidef
  obtain ⟨P, hP_init, hPsymm, hP_deriv⟩ := exists_hasDerivAt_matrixRiccati ht hA hV hQInv_cont hH
    hRInv_cont hP₀ hQInv_PSD hRInv_PSD
  have hP_psd := posSemidef_of_hasDerivAt_matrixRiccati ht hA hV hQInv_cont hH hRInv_cont hR_cont
    hQInv_PSD (fun τ hτ ↦ (hR τ hτ).posSemidef)
    (fun τ hτ ↦ isHermitian_iff_isSymm.mp (hRInv_PSD τ hτ).isHermitian)
    (fun τ hτ ↦ Matrix.mul_nonsing_inv (R τ) (hR τ hτ).det_pos.ne'.isUnit)
    (hP_init.symm ▸ hP₀) hP_deriv
  refine ⟨P, hP_init, fun τ hτ ↦ ⟨hPsymm τ (uIcc_of_le ht ▸ hτ), hP_psd τ hτ⟩, hP_deriv,
    fun P' hP'_init hP'_deriv ↦
      eqOn_of_hasDerivAt_matrixRiccati ht hA hH hRInv_cont (hP'_init.trans hP_init.symm)
        hP'_deriv hP_deriv⟩

/-- **Global existence and uniqueness of symmetric positive-definite Riccati solutions.** For
continuous `A`, `V`, `Q`, `H`, `R` on `Icc t₀ t₁` (`t₀ ≤ t₁`) with positive-definite `P₀`, `Q τ`,
and `R τ`, there exists a Riccati solution `P` on `uIcc t₀ t₁` with `P t₀ = P₀` that is symmetric
and positive definite throughout `Icc t₀ t₁` and unique on `Icc t₀ t₁`. -/
theorem exists_unique_hasDerivAt_matrixRiccati_posDef [DecidableEq m] [DecidableEq s]
    {A : ℝ → Matrix n n ℝ} {V : ℝ → Matrix n m ℝ} {Q : ℝ → Matrix m m ℝ}
    {H : ℝ → Matrix s n ℝ} {R : ℝ → Matrix s s ℝ} {P₀ : Matrix n n ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) (hA : ContinuousOn A (Icc t₀ t₁)) (hV : ContinuousOn V (Icc t₀ t₁))
    (hQ_cont : ContinuousOn Q (Icc t₀ t₁)) (hH : ContinuousOn H (Icc t₀ t₁))
    (hR_cont : ContinuousOn R (Icc t₀ t₁)) (hP₀ : P₀.PosDef)
    (hQ : ∀ τ ∈ Icc t₀ t₁, (Q τ).PosDef) (hR : ∀ τ ∈ Icc t₀ t₁, (R τ).PosDef) :
    ∃ P : ℝ → Matrix n n ℝ, P t₀ = P₀ ∧
      (∀ τ ∈ Icc t₀ t₁, (P τ).IsSymm ∧ (P τ).PosDef) ∧
      (∀ τ ∈ uIcc t₀ t₁, HasDerivAt P
        (matrixRiccatiRHS (A τ) (V τ) (Q τ)⁻¹ (H τ) (R τ)⁻¹ (P τ)) τ) ∧
      ∀ P' : ℝ → Matrix n n ℝ, P' t₀ = P₀ →
        (∀ τ ∈ uIcc t₀ t₁, HasDerivAt P'
          (matrixRiccatiRHS (A τ) (V τ) (Q τ)⁻¹ (H τ) (R τ)⁻¹ (P' τ)) τ) →
        EqOn P' P (Icc t₀ t₁) := by
  have hQInv_cont := continuousOn_posDef_inv hQ_cont hQ
  have hRInv_cont := continuousOn_posDef_inv hR_cont hR
  have hQInv_PSD : ∀ τ ∈ Icc t₀ t₁, ((Q τ)⁻¹).PosSemidef :=
    fun τ hτ ↦ (hQ τ hτ).inv.posSemidef
  have hRInv_PSD : ∀ τ ∈ Icc t₀ t₁, ((R τ)⁻¹).PosSemidef :=
    fun τ hτ ↦ (hR τ hτ).inv.posSemidef
  obtain ⟨P, hP_init, hPsymm, hP_deriv⟩ := exists_hasDerivAt_matrixRiccati ht hA hV hQInv_cont hH
    hRInv_cont hP₀.posSemidef hQInv_PSD hRInv_PSD
  have hP_posDef := posDef_of_hasDerivAt_matrixRiccati ht hA hV hQInv_cont hH hRInv_cont hR_cont
    hQInv_PSD (fun τ hτ ↦ (hR τ hτ).posSemidef)
    (fun τ hτ ↦ isHermitian_iff_isSymm.mp (hRInv_PSD τ hτ).isHermitian)
    (fun τ hτ ↦ Matrix.mul_nonsing_inv (R τ) (hR τ hτ).det_pos.ne'.isUnit)
    (hP_init.symm ▸ hP₀) hP_deriv
  refine ⟨P, hP_init, fun τ hτ ↦ ⟨hPsymm τ (uIcc_of_le ht ▸ hτ), hP_posDef τ hτ⟩, hP_deriv,
    fun P' hP'_init hP'_deriv ↦
      eqOn_of_hasDerivAt_matrixRiccati ht hA hH hRInv_cont (hP'_init.trans hP_init.symm)
        hP'_deriv hP_deriv⟩

end RiccatiExistence

/-! ### 5. Positive and negative witnesses -/

section Witnesses

/-- Non-degenerate `Fin 2` witness for
`PaperLib.Matrix.exists_unique_hasDerivAt_matrixRiccati_posDef` with skew-symmetric drift and
identity diffusion and observation matrices on `[0, 1]`. -/
private theorem exists_hasDerivAt_matrixRiccati_fin2_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else if i = 0 then 1 else -1
    let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    ∃ P : ℝ → Matrix (Fin 2) (Fin 2) ℝ, P 0 = I₂ ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, (P τ).IsSymm ∧ (P τ).PosDef) ∧
      ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt P (matrixRiccatiRHS A I₂ I₂ I₂ I₂ (P τ)) τ := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else if i = 0 then 1 else -1
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  obtain ⟨P, hP0, hPpos, hPderiv, _⟩ := exists_unique_hasDerivAt_matrixRiccati_posDef
    (A := fun _ ↦ A) (V := fun _ ↦ I₂) (Q := fun _ ↦ I₂) (H := fun _ ↦ I₂) (R := fun _ ↦ I₂)
    (P₀ := I₂) (t₀ := 0) (t₁ := 1)
    zero_le_one continuousOn_const continuousOn_const continuousOn_const continuousOn_const
    continuousOn_const PosDef.one (fun _ _ ↦ PosDef.one) (fun _ _ ↦ PosDef.one)
  exact ⟨P, hP0, hPpos, fun τ hτ ↦ by simpa only [I₂, inv_one] using hPderiv τ hτ⟩

/-- Sharpness witness for `PaperLib.Matrix.exists_hasDerivAt_matrixRiccati`: without positive
semidefiniteness of `P₀`, the scalar Riccati IVP `P' = -P²`, `P(0) = -1` on `Fin 1` blows up at
`τ = 1` and admits no differentiable solution on `[0, 1]`. -/
private theorem not_posDef_riccati_neg_init_witness :
    let I₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    ¬ ∃ P : ℝ → Matrix (Fin 1) (Fin 1) ℝ, P 0 = -I₁ ∧
      ∀ τ ∈ uIcc (0 : ℝ) 1,
        HasDerivAt P (matrixRiccatiRHS (0 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ)
          0 I₁ I₁ (P τ)) τ := by
  dsimp only
  rintro ⟨P, hP0, hP⟩
  let p : ℝ → ℝ := fun τ ↦ P τ 0 0
  have hp0 : p 0 = -1 := by simp [p, hP0]
  have hp_deriv : ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt p (-(p τ) ^ 2) τ := fun τ hτ ↦ by
    have hd := hasDerivAt_pi.mp (hasDerivAt_pi.mp (hP τ hτ) 0) 0
    refine hd.congr_deriv ?_
    rw [matrixRiccatiRHS_def]
    simp [p, Matrix.mul_apply, sq]
  have hp_cont : ContinuousOn p (Icc 0 1) := fun τ hτ ↦
    (hp_deriv τ (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hτ)).continuousAt.continuousWithinAt
  have hp_neg : ∀ τ ∈ Icc (0 : ℝ) 1, p τ ≤ -1 := fun τ hτ ↦ by
    have hsub : uIcc 0 τ ⊆ uIcc 0 1 := by
      rw [uIcc_of_le hτ.1, uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      exact Icc_subset_Icc_right hτ.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hp_deriv s (hsub hs))
      (uIcc_of_le hτ.1 ▸ ((hp_cont.mono (Icc_subset_Icc_right hτ.2)).pow 2).neg).intervalIntegrable
    rw [intervalIntegral.integral_neg] at hftc
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..τ, (p s) ^ 2 :=
      intervalIntegral.integral_nonneg hτ.1 fun s _ ↦ sq_nonneg _
    linarith
  have hinv_deriv : ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s ↦ (p s)⁻¹) 1 τ := fun τ hτ ↦ by
    have hne : p τ ≠ 0 := by
      linarith [hp_neg τ (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hτ)]
    convert (hp_deriv τ hτ).inv hne using 1
    field_simp [hne]
  have hftc_inv := intervalIntegral.integral_eq_sub_of_hasDerivAt hinv_deriv
    intervalIntegrable_const
  rw [intervalIntegral.integral_const, hp0] at hftc_inv
  have hp1 : p 1 ≤ -1 := hp_neg 1 ⟨zero_le_one, le_rfl⟩
  have : (p 1)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
  norm_num at hftc_inv
  linarith

end Witnesses

end PaperLib.Matrix
