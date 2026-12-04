module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.MetricSpace.Antilipschitz

/-!
# Hackbusch Two-Grid Convergence, Symmetrized Energy Bounds, and W-Cycle Multigrid

Abstract Hilbert-space convergence theory for two-grid and multilevel Galerkin multigrid methods on
real Hilbert spaces, proved under standard Lean axioms.

## Main Definitions & Results

- `NumericalAnalysis.MultigridSchwarz.TwoGridOperator`: two-grid operator triple with energy inner
  product/norm, Lax--Milgram inverses, Galerkin coarse operator, coarse-grid correction, and
  error propagation operators.
- `NumericalAnalysis.MultigridSchwarz.HasSmoothingProperty`,
  `NumericalAnalysis.MultigridSchwarz.HasApproximationProperty`,
  `NumericalAnalysis.MultigridSchwarz.richardsonSmoother`,
  `NumericalAnalysis.MultigridSchwarz.preconditionedSmoother`,
  `NumericalAnalysis.MultigridSchwarz.richardsonSmoother_hasSmoothingProperty`, and
  `NumericalAnalysis.MultigridSchwarz.hackbusch_twoGrid_contraction`.
- `NumericalAnalysis.MultigridSchwarz.HasWeakApproximationProperty`,
  `NumericalAnalysis.MultigridSchwarz.symmetrizedTwoGrid_energyNorm_le`, and
  `NumericalAnalysis.MultigridSchwarz.symmetrizedTwoGrid_energyNorm_lt_one`.
- `NumericalAnalysis.MultigridSchwarz.wCycleFixedPoint`,
  `NumericalAnalysis.MultigridSchwarz.MultigridHierarchy`,
  `NumericalAnalysis.MultigridSchwarz.wCycle_recurrence_le`, and
  `NumericalAnalysis.MultigridSchwarz.wCycle_uniform_contraction`.
- `NumericalAnalysis.MultigridSchwarz.exists_twoGridOperator_hackbusch_witness` and
  `NumericalAnalysis.MultigridSchwarz.exists_multigridHierarchy_wCycle_witness`.
-/

open scoped InnerProductSpace

universe u v

namespace NumericalAnalysis.MultigridSchwarz

public section

/-! ### Private Hilbert-space helper lemmas -/

private lemma inner_selfAdjoint_comm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {T : H →L[ℝ] H}
    (hT : IsSelfAdjoint T) (x y : H) : ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ := by
  have hstar : T.adjoint = T := hT.star_eq
  rw [← ContinuousLinearMap.adjoint_inner_right, hstar]

private lemma inner_psd_cauchy_schwarz {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {T : H →L[ℝ] H}
    (hT : IsSelfAdjoint T) (hpos : ∀ x : H, 0 ≤ ⟪T x, x⟫_ℝ) (x y : H) :
    ⟪T x, y⟫_ℝ ^ 2 ≤ ⟪T x, x⟫_ℝ * ⟪T y, y⟫_ℝ := by
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * ⟪T x, x⟫_ℝ + 2 * t * ⟪T x, y⟫_ℝ + ⟪T y, y⟫_ℝ := fun t ↦ by
    have h0 := hpos (t • x + y)
    have hsym : ⟪T y, x⟫_ℝ = ⟪T x, y⟫_ℝ := by rw [inner_selfAdjoint_comm hT, real_inner_comm]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, hsym] at h0; linarith
  by_cases ha0 : ⟪T x, x⟫_ℝ = 0
  · have hb0 : ⟪T x, y⟫_ℝ = 0 := by
      by_contra hb
      have h1 := hquad (-(⟪T y, y⟫_ℝ + 1) / (2 * ⟪T x, y⟫_ℝ)); rw [ha0] at h1
      have hcalc : 2 * (-(⟪T y, y⟫_ℝ + 1) / (2 * ⟪T x, y⟫_ℝ)) * ⟪T x, y⟫_ℝ =
          -(⟪T y, y⟫_ℝ + 1) := by field_simp [mul_ne_zero two_ne_zero hb]
      linarith
    simp [ha0, hb0]
  · have hmul := mul_nonneg (le_of_lt (lt_of_le_of_ne (hpos x) (Ne.symm ha0)))
      (hquad (-(⟪T x, y⟫_ℝ) / ⟪T x, x⟫_ℝ))
    have hident : ⟪T x, x⟫_ℝ * ((-(⟪T x, y⟫_ℝ) / ⟪T x, x⟫_ℝ) ^ 2 * ⟪T x, x⟫_ℝ +
        2 * (-(⟪T x, y⟫_ℝ) / ⟪T x, x⟫_ℝ) * ⟪T x, y⟫_ℝ + ⟪T y, y⟫_ℝ) =
        ⟪T x, x⟫_ℝ * ⟪T y, y⟫_ℝ - ⟪T x, y⟫_ℝ ^ 2 := by field_simp [ha0]; ring
    linarith

private lemma opNorm_le_of_selfAdjoint_quad_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {B : H →L[ℝ] H} {M : ℝ}
    (hB : IsSelfAdjoint B) (hM : 0 ≤ M) (hquad : ∀ z : H, |⟪B z, z⟫_ℝ| ≤ M * ‖z‖ ^ 2) :
    ‖B‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound B hM (fun x ↦ ?_)
  by_cases hBx : B x = 0
  · rw [hBx, norm_zero]; exact mul_nonneg hM (norm_nonneg x)
  · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr (fun hx ↦ hBx (by rw [hx, map_zero]))
    have hBxn : 0 < ‖B x‖ := norm_pos_iff.mpr hBx
    let y : H := (‖x‖ / ‖B x‖) • B x
    have hy_norm : ‖y‖ = ‖x‖ := by
      simp only [y, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hxn hBxn)]
      field_simp [ne_of_gt hBxn]
    have hpol : 4 * ⟪B x, y⟫_ℝ = ⟪B (x + y), x + y⟫_ℝ - ⟪B (x - y), x - y⟫_ℝ := by
      have hsym : ⟪B y, x⟫_ℝ = ⟪B x, y⟫_ℝ := by rw [inner_selfAdjoint_comm hB, real_inner_comm]
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, hsym]; ring
    have hinner : ⟪B x, y⟫_ℝ = ‖x‖ * ‖B x‖ := by
      simp only [y, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [ne_of_gt hBxn]
    have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
      linarith [parallelogram_law_with_norm ℝ x y, sq (‖x + y‖), sq (‖x - y‖), sq (‖x‖), sq (‖y‖)]
    have hle1 := (le_abs_self _).trans (hquad (x + y))
    have hle2 := (neg_le_abs _).trans (hquad (x - y))
    have h4 : 4 * (‖x‖ * ‖B x‖) ≤ 4 * (M * ‖x‖ ^ 2) := by
      calc 4 * (‖x‖ * ‖B x‖) = ⟪B (x + y), x + y⟫_ℝ - ⟪B (x - y), x - y⟫_ℝ := by
            rw [← hpol, hinner]
        _ ≤ M * (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) := by linarith
        _ = 4 * (M * ‖x‖ ^ 2) := by rw [hpar, hy_norm]; ring
    nlinarith

private noncomputable def coerciveEquiv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : H →L[ℝ] H)
    (hcoerc : ∃ α : ℝ, 0 < α ∧ ∀ x : H, α * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ) : H ≃L[ℝ] H := by
  classical
  have hα_pos := hcoerc.choose_spec.1; have hα_bound := hcoerc.choose_spec.2
  have hbelow : ∀ x : H, hcoerc.choose * ‖x‖ ≤ ‖A x‖ := fun x ↦ by
    by_cases hx : x = 0
    · simp [hx]
    · have hxn := norm_pos_iff.mpr hx; have h1 := (hα_bound x).trans (real_inner_le_norm (A x) x)
      nlinarith
  have hinj : Function.Injective A := fun x y hxy ↦ by
    have hle := hbelow (x - y); rw [map_sub, hxy, sub_self, norm_zero] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg _)))
  have hanti : AntilipschitzWith (Real.toNNReal hcoerc.choose⁻¹) A := by
    refine AntilipschitzWith.of_le_mul_dist (fun x y ↦ ?_)
    rw [dist_eq_norm, dist_eq_norm, ← map_sub,
      Real.coe_toNNReal _ (inv_nonneg.mpr (le_of_lt hα_pos))]
    calc ‖x - y‖ = hcoerc.choose⁻¹ * (hcoerc.choose * ‖x - y‖) := by field_simp [ne_of_gt hα_pos]
      _ ≤ hcoerc.choose⁻¹ * ‖A (x - y)‖ :=
          mul_le_mul_of_nonneg_left (hbelow (x - y)) (inv_nonneg.mpr (le_of_lt hα_pos))
  have hsurj : Function.Surjective A := by
    let R : Submodule ℝ H := LinearMap.range A.toLinearMap
    have hR_closed : IsClosed (R : Set H) := hanti.isClosed_range A.uniformContinuous
    have hR_orth : Rᗮ = ⊥ := by
      rw [eq_bot_iff]; intro z hz; rw [Submodule.mem_orthogonal] at hz
      have hle := hα_bound z; rw [hz (A z) ⟨z, rfl⟩] at hle
      have hz0 : z = 0 := by
        by_contra hne; linarith [mul_pos hα_pos (sq_pos_of_pos (norm_pos_iff.mpr hne))]
      simp [hz0]
    have hR_top : R = ⊤ := by
      have h1 := Submodule.orthogonal_orthogonal_eq_closure R
      rw [hR_orth, Submodule.bot_orthogonal_eq_top, hR_closed.submodule_topologicalClosure_eq] at h1
      exact h1.symm
    intro y; have hy : y ∈ R := hR_top ▸ Submodule.mem_top; exact hy
  let eLin : H ≃ₗ[ℝ] H := LinearEquiv.ofBijective A.toLinearMap ⟨hinj, hsurj⟩
  have hinv_bound : ∀ y : H, ‖eLin.symm y‖ ≤ hcoerc.choose⁻¹ * ‖y‖ := fun y ↦ by
    have h1 := hbelow (eLin.symm y)
    rw [show A (eLin.symm y) = y from eLin.apply_symm_apply y] at h1
    calc ‖eLin.symm y‖ = hcoerc.choose⁻¹ * (hcoerc.choose * ‖eLin.symm y‖) := by
          field_simp [ne_of_gt hα_pos]
      _ ≤ hcoerc.choose⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hα_pos))
  exact { eLin with
    continuous_toFun := A.continuous
    continuous_invFun :=
      (eLin.symm.toLinearMap.mkContinuous hcoerc.choose⁻¹ hinv_bound).continuous }

private lemma coerciveEquiv_toContinuousLinearMap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : H →L[ℝ] H)
    (hcoerc : ∃ α : ℝ, 0 < α ∧ ∀ x : H, α * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ) :
    (coerciveEquiv A hcoerc).toContinuousLinearMap = A := by ext x; rfl

private lemma isSelfAdjoint_inv_of_isSelfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A B : H →L[ℝ] H}
    (hA : IsSelfAdjoint A) (hAB : A ∘L B = ContinuousLinearMap.id ℝ H) : IsSelfAdjoint B := by
  change B.adjoint = B
  refine ContinuousLinearMap.ext (fun y ↦ ext_inner_left ℝ (fun x ↦ ?_))
  rw [ContinuousLinearMap.adjoint_inner_right]
  have hBx : A (B x) = x := DFunLike.congr_fun hAB x
  have hBy : A (B y) = y := DFunLike.congr_fun hAB y
  calc ⟪B x, y⟫_ℝ = ⟪B x, A (B y)⟫_ℝ := by rw [hBy]
    _ = ⟪A (B x), B y⟫_ℝ := (inner_selfAdjoint_comm hA (B x) (B y)).symm
    _ = ⟪x, B y⟫_ℝ := by rw [hBx]

/-! ### Section 1: Two-Grid Operator, Energy Geometry, and Galerkin Projection -/

/-- A two-grid multigrid operator on real Hilbert spaces `V` (fine) and `Vc` (coarse). -/
@[ext]
structure TwoGridOperator (V : Type u) (Vc : Type v)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Vc] [InnerProductSpace ℝ Vc] [CompleteSpace Vc] where
  /-- The symmetric positive-definite fine-grid operator `A`. -/
  fineOp : V →L[ℝ] V
  /-- The coarse-to-fine prolongation operator `P`. -/
  prolongation : Vc →L[ℝ] V
  /-- The fine-grid pre-smoothing iteration operator `S_pre`. -/
  preSmoother : V →L[ℝ] V
  /-- The fine-grid post-smoothing iteration operator `S_post`. -/
  postSmoother : V →L[ℝ] V
  /-- Self-adjointness of the fine-grid operator. -/
  isSelfAdjoint_fineOp : IsSelfAdjoint fineOp
  /-- Coercivity of the fine-grid operator. -/
  coercive_fineOp : ∃ α : ℝ, 0 < α ∧ ∀ x : V, α * ‖x‖ ^ 2 ≤ ⟪fineOp x, x⟫_ℝ
  /-- Lower bound ensuring injectivity and closed range of the prolongation. -/
  boundedBelow_prolongation : ∃ c : ℝ, 0 < c ∧ ∀ v : Vc, c * ‖v‖ ≤ ‖prolongation v‖

namespace TwoGridOperator

variable {V : Type u} {Vc : Type v}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Vc] [InnerProductSpace ℝ Vc] [CompleteSpace Vc]

/-- The energy inner product `⟪A x, y⟫_ℝ`. -/
def energyInner (TG : TwoGridOperator V Vc) (x y : V) : ℝ := ⟪TG.fineOp x, y⟫_ℝ
/-- The squared energy norm `⟪A x, x⟫_ℝ`. -/
def energyNormSq (TG : TwoGridOperator V Vc) (x : V) : ℝ := TG.energyInner x x
/-- The energy norm `√⟪A x, x⟫_ℝ`. -/
noncomputable def energyNorm (TG : TwoGridOperator V Vc) (x : V) : ℝ :=
  Real.sqrt (TG.energyNormSq x)
theorem energyInner_def (TG : TwoGridOperator V Vc) (x y : V) :
    TG.energyInner x y = ⟪TG.fineOp x, y⟫_ℝ := by rfl
theorem energyNormSq_def (TG : TwoGridOperator V Vc) (x : V) :
    TG.energyNormSq x = TG.energyInner x x := by rfl
theorem energyNorm_def (TG : TwoGridOperator V Vc) (x : V) :
    TG.energyNorm x = Real.sqrt (TG.energyNormSq x) := by rfl
theorem energyInner_symm (TG : TwoGridOperator V Vc) (x y : V) :
    TG.energyInner x y = TG.energyInner y x := by
  rw [energyInner_def, energyInner_def, inner_selfAdjoint_comm TG.isSelfAdjoint_fineOp,
    real_inner_comm]
@[simp] theorem energyInner_zero_left (TG : TwoGridOperator V Vc) (y : V) :
    TG.energyInner 0 y = 0 := by simp [energyInner_def]
@[simp] theorem energyInner_zero_right (TG : TwoGridOperator V Vc) (x : V) :
    TG.energyInner x 0 = 0 := by simp [energyInner_def]
@[simp] theorem energyInner_neg_left (TG : TwoGridOperator V Vc) (x y : V) :
    TG.energyInner (-x) y = -TG.energyInner x y := by simp [energyInner_def]
@[simp] theorem energyInner_neg_right (TG : TwoGridOperator V Vc) (x y : V) :
    TG.energyInner x (-y) = -TG.energyInner x y := by simp [energyInner_def]
theorem energyInner_smul_left (TG : TwoGridOperator V Vc) (c : ℝ) (x y : V) :
    TG.energyInner (c • x) y = c * TG.energyInner x y := by simp [energyInner_def, inner_smul_left]
theorem energyInner_smul_right (TG : TwoGridOperator V Vc) (c : ℝ) (x y : V) :
    TG.energyInner x (c • y) = c * TG.energyInner x y := by simp [energyInner_def, inner_smul_right]
theorem energyNormSq_nonneg (TG : TwoGridOperator V Vc) (x : V) : 0 ≤ TG.energyNormSq x := by
  rcases TG.coercive_fineOp with ⟨α, hα, hcoerc⟩
  exact (mul_nonneg (le_of_lt hα) (sq_nonneg _)).trans (hcoerc x)
theorem energyNormSq_pos (TG : TwoGridOperator V Vc) {x : V} (hx : x ≠ 0) :
    0 < TG.energyNormSq x := by
  rcases TG.coercive_fineOp with ⟨α, hα, hcoerc⟩
  exact lt_of_lt_of_le (mul_pos hα (sq_pos_of_pos (norm_pos_iff.mpr hx))) (hcoerc x)
theorem energyNormSq_eq_zero_iff (TG : TwoGridOperator V Vc) (x : V) :
    TG.energyNormSq x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by by_contra hx; linarith [TG.energyNormSq_pos hx],
   fun hx ↦ by simp [hx, energyNormSq_def]⟩
@[simp] theorem energyNormSq_zero (TG : TwoGridOperator V Vc) : TG.energyNormSq 0 = 0 := by
  simp [energyNormSq_def]
@[simp] theorem energyNormSq_neg (TG : TwoGridOperator V Vc) (x : V) :
    TG.energyNormSq (-x) = TG.energyNormSq x := by simp [energyNormSq_def, energyInner_def]
theorem energyNormSq_smul (TG : TwoGridOperator V Vc) (c : ℝ) (x : V) :
    TG.energyNormSq (c • x) = c ^ 2 * TG.energyNormSq x := by
  rw [energyNormSq_def, energyInner_smul_left, energyInner_smul_right, energyNormSq_def]; ring
theorem energyNormSq_add (TG : TwoGridOperator V Vc) (x y : V) :
    TG.energyNormSq (x + y) = TG.energyNormSq x + 2 * TG.energyInner x y + TG.energyNormSq y := by
  have hsym : ⟪TG.fineOp y, x⟫_ℝ = ⟪TG.fineOp x, y⟫_ℝ := TG.energyInner_symm y x
  simp only [energyNormSq_def, energyInner_def, map_add, inner_add_left, inner_add_right, hsym]
  ring
theorem energyNormSq_sub (TG : TwoGridOperator V Vc) (x y : V) :
    TG.energyNormSq (x - y) = TG.energyNormSq x - 2 * TG.energyInner x y + TG.energyNormSq y := by
  have hsym : ⟪TG.fineOp y, x⟫_ℝ = ⟪TG.fineOp x, y⟫_ℝ := TG.energyInner_symm y x
  simp only [energyNormSq_def, energyInner_def, map_sub, inner_sub_left, inner_sub_right, hsym]
  ring
theorem energyNorm_sq (TG : TwoGridOperator V Vc) (x : V) :
    TG.energyNorm x ^ 2 = TG.energyNormSq x := Real.sq_sqrt (TG.energyNormSq_nonneg x)
theorem energyNorm_nonneg (TG : TwoGridOperator V Vc) (x : V) : 0 ≤ TG.energyNorm x :=
  Real.sqrt_nonneg _
theorem energyNorm_pos (TG : TwoGridOperator V Vc) {x : V} (hx : x ≠ 0) :
    0 < TG.energyNorm x := Real.sqrt_pos.mpr (TG.energyNormSq_pos hx)
theorem energyNorm_eq_zero_iff (TG : TwoGridOperator V Vc) (x : V) :
    TG.energyNorm x = 0 ↔ x = 0 := by
  rw [energyNorm_def, Real.sqrt_eq_zero (TG.energyNormSq_nonneg x), TG.energyNormSq_eq_zero_iff]
@[simp] theorem energyNorm_zero (TG : TwoGridOperator V Vc) : TG.energyNorm 0 = 0 := by
  simp [energyNorm_def]
@[simp] theorem energyNorm_neg (TG : TwoGridOperator V Vc) (x : V) :
    TG.energyNorm (-x) = TG.energyNorm x := by simp [energyNorm_def]
theorem energyNorm_smul (TG : TwoGridOperator V Vc) (c : ℝ) (x : V) :
    TG.energyNorm (c • x) = |c| * TG.energyNorm x := by
  rw [energyNorm_def, energyNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    energyNorm_def]
theorem energyInner_cauchy_schwarz (TG : TwoGridOperator V Vc) (x y : V) :
    |TG.energyInner x y| ≤ TG.energyNorm x * TG.energyNorm y := by
  have hsq := inner_psd_cauchy_schwarz TG.isSelfAdjoint_fineOp TG.energyNormSq_nonneg x y
  have hprod : (TG.energyNorm x * TG.energyNorm y) ^ 2 = TG.energyNormSq x * TG.energyNormSq y := by
    rw [mul_pow, TG.energyNorm_sq, TG.energyNorm_sq]
  rw [← Real.sqrt_sq_eq_abs]
  exact (Real.sqrt_le_sqrt (hprod ▸ hsq)).trans
    (le_of_eq (Real.sqrt_sq (mul_nonneg (TG.energyNorm_nonneg x) (TG.energyNorm_nonneg y))))
theorem energyNorm_add_le (TG : TwoGridOperator V Vc) (x y : V) :
    TG.energyNorm (x + y) ≤ TG.energyNorm x + TG.energyNorm y := by
  have hcs := (le_abs_self _).trans (TG.energyInner_cauchy_schwarz x y)
  have hsq : TG.energyNormSq (x + y) ≤ (TG.energyNorm x + TG.energyNorm y) ^ 2 := by
    rw [TG.energyNormSq_add]; nlinarith [TG.energyNorm_sq x, TG.energyNorm_sq y]
  rw [energyNorm_def]
  exact (Real.sqrt_le_sqrt hsq).trans
    (le_of_eq (Real.sqrt_sq (add_nonneg (TG.energyNorm_nonneg x) (TG.energyNorm_nonneg y))))

/-- The variational restriction operator `R = P^*`. -/
noncomputable def restriction (TG : TwoGridOperator V Vc) : V →L[ℝ] Vc := TG.prolongation.adjoint
theorem restriction_def (TG : TwoGridOperator V Vc) :
    TG.restriction = TG.prolongation.adjoint := by rfl
/-- The Galerkin coarse-grid operator `A_c = R ∘L A ∘L P`. -/
noncomputable def coarseOp (TG : TwoGridOperator V Vc) : Vc →L[ℝ] Vc :=
  TG.restriction ∘L TG.fineOp ∘L TG.prolongation
theorem coarseOp_def (TG : TwoGridOperator V Vc) :
    TG.coarseOp = TG.restriction ∘L TG.fineOp ∘L TG.prolongation := by rfl
theorem isSelfAdjoint_coarseOp (TG : TwoGridOperator V Vc) : IsSelfAdjoint TG.coarseOp := by
  change TG.coarseOp.adjoint = TG.coarseOp
  have hA : TG.fineOp.adjoint = TG.fineOp := TG.isSelfAdjoint_fineOp.star_eq
  rw [coarseOp_def, restriction_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, hA, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_assoc]
theorem coercive_coarseOp (TG : TwoGridOperator V Vc) :
    ∃ αc : ℝ, 0 < αc ∧ ∀ v : Vc, αc * ‖v‖ ^ 2 ≤ ⟪TG.coarseOp v, v⟫_ℝ := by
  rcases TG.coercive_fineOp with ⟨α, hα, hA⟩
  rcases TG.boundedBelow_prolongation with ⟨c, hc, hP⟩
  refine ⟨α * c ^ 2, mul_pos hα (sq_pos_of_pos hc), fun v ↦ ?_⟩
  rw [coarseOp_def, restriction_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  have h1 : (c * ‖v‖) ^ 2 ≤ ‖TG.prolongation v‖ ^ 2 := by
    nlinarith [hP v, mul_nonneg (le_of_lt hc) (norm_nonneg v), norm_nonneg (TG.prolongation v)]
  calc α * c ^ 2 * ‖v‖ ^ 2 = α * (c * ‖v‖) ^ 2 := by ring
    _ ≤ α * ‖TG.prolongation v‖ ^ 2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hα)
    _ ≤ ⟪TG.fineOp (TG.prolongation v), TG.prolongation v⟫_ℝ := hA (TG.prolongation v)

/-- The Lax--Milgram equivalence induced by `A`. -/
noncomputable def fineEquiv (TG : TwoGridOperator V Vc) : V ≃L[ℝ] V :=
  coerciveEquiv TG.fineOp TG.coercive_fineOp
theorem fineEquiv_toContinuousLinearMap (TG : TwoGridOperator V Vc) :
    TG.fineEquiv.toContinuousLinearMap = TG.fineOp :=
  coerciveEquiv_toContinuousLinearMap TG.fineOp TG.coercive_fineOp
@[simp] theorem fineEquiv_apply (TG : TwoGridOperator V Vc) (x : V) :
    TG.fineEquiv x = TG.fineOp x := DFunLike.congr_fun TG.fineEquiv_toContinuousLinearMap x
/-- The bounded inverse `A⁻¹`. -/
noncomputable def fineInv (TG : TwoGridOperator V Vc) : V →L[ℝ] V :=
  TG.fineEquiv.symm.toContinuousLinearMap
theorem fineInv_def (TG : TwoGridOperator V Vc) :
    TG.fineInv = TG.fineEquiv.symm.toContinuousLinearMap := by rfl
@[simp] theorem fineOp_comp_fineInv (TG : TwoGridOperator V Vc) :
    TG.fineOp ∘L TG.fineInv = ContinuousLinearMap.id ℝ V := by
  ext x; simp [fineInv_def, ← fineEquiv_apply]
@[simp] theorem fineInv_comp_fineOp (TG : TwoGridOperator V Vc) :
    TG.fineInv ∘L TG.fineOp = ContinuousLinearMap.id ℝ V := by
  ext x; simp [fineInv_def, ← fineEquiv_apply]
theorem isSelfAdjoint_fineInv (TG : TwoGridOperator V Vc) : IsSelfAdjoint TG.fineInv :=
  isSelfAdjoint_inv_of_isSelfAdjoint TG.isSelfAdjoint_fineOp TG.fineOp_comp_fineInv

/-- The Lax--Milgram equivalence induced by `A_c`. -/
noncomputable def coarseEquiv (TG : TwoGridOperator V Vc) : Vc ≃L[ℝ] Vc :=
  coerciveEquiv TG.coarseOp TG.coercive_coarseOp
theorem coarseEquiv_toContinuousLinearMap (TG : TwoGridOperator V Vc) :
    TG.coarseEquiv.toContinuousLinearMap = TG.coarseOp :=
  coerciveEquiv_toContinuousLinearMap TG.coarseOp TG.coercive_coarseOp
@[simp] theorem coarseEquiv_apply (TG : TwoGridOperator V Vc) (v : Vc) :
    TG.coarseEquiv v = TG.coarseOp v := DFunLike.congr_fun TG.coarseEquiv_toContinuousLinearMap v
/-- The bounded inverse `A_c⁻¹`. -/
noncomputable def coarseInv (TG : TwoGridOperator V Vc) : Vc →L[ℝ] Vc :=
  TG.coarseEquiv.symm.toContinuousLinearMap
theorem coarseInv_def (TG : TwoGridOperator V Vc) :
    TG.coarseInv = TG.coarseEquiv.symm.toContinuousLinearMap := by rfl
@[simp] theorem coarseOp_comp_coarseInv (TG : TwoGridOperator V Vc) :
    TG.coarseOp ∘L TG.coarseInv = ContinuousLinearMap.id ℝ Vc := by
  ext v; simp [coarseInv_def, ← coarseEquiv_apply]
@[simp] theorem coarseInv_comp_coarseOp (TG : TwoGridOperator V Vc) :
    TG.coarseInv ∘L TG.coarseOp = ContinuousLinearMap.id ℝ Vc := by
  ext v; simp [coarseInv_def, ← coarseEquiv_apply]
theorem isSelfAdjoint_coarseInv (TG : TwoGridOperator V Vc) : IsSelfAdjoint TG.coarseInv :=
  isSelfAdjoint_inv_of_isSelfAdjoint TG.isSelfAdjoint_coarseOp TG.coarseOp_comp_coarseInv

/-- The energy-orthogonal projection `Π = P ∘L A_c⁻¹ ∘L R ∘L A`. -/
noncomputable def coarseProjection (TG : TwoGridOperator V Vc) : V →L[ℝ] V :=
  TG.prolongation ∘L TG.coarseInv ∘L TG.restriction ∘L TG.fineOp
theorem coarseProjection_def (TG : TwoGridOperator V Vc) :
    TG.coarseProjection = TG.prolongation ∘L TG.coarseInv ∘L TG.restriction ∘L TG.fineOp := by rfl
/-- The Galerkin coarse-grid correction operator `K = I - Π`. -/
noncomputable def coarseGridCorrection (TG : TwoGridOperator V Vc) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V - TG.coarseProjection
theorem coarseGridCorrection_def (TG : TwoGridOperator V Vc) :
    TG.coarseGridCorrection = ContinuousLinearMap.id ℝ V - TG.coarseProjection := by rfl
/-- The two-grid error propagation operator `E(ν₁, ν₂) = (S_post ^ ν₂) ∘L K ∘L (S_pre ^ ν₁)`. -/
noncomputable def errorOp (TG : TwoGridOperator V Vc) (ν₁ ν₂ : ℕ) : V →L[ℝ] V :=
  (TG.postSmoother ^ ν₂) ∘L TG.coarseGridCorrection ∘L (TG.preSmoother ^ ν₁)
theorem errorOp_def (TG : TwoGridOperator V Vc) (ν₁ ν₂ : ℕ) :
    TG.errorOp ν₁ ν₂ =
      (TG.postSmoother ^ ν₂) ∘L TG.coarseGridCorrection ∘L (TG.preSmoother ^ ν₁) := by rfl
/-- The symmetrized two-grid error propagation operator `E(ν, ν)`. -/
noncomputable def symmetrizedErrorOp (TG : TwoGridOperator V Vc) (ν : ℕ) : V →L[ℝ] V :=
  TG.errorOp ν ν
theorem symmetrizedErrorOp_def (TG : TwoGridOperator V Vc) (ν : ℕ) :
    TG.symmetrizedErrorOp ν = TG.errorOp ν ν := by rfl
@[simp] theorem coarseProjection_comp_prolongation (TG : TwoGridOperator V Vc) :
    TG.coarseProjection ∘L TG.prolongation = TG.prolongation := by
  calc TG.coarseProjection ∘L TG.prolongation
      = TG.prolongation ∘L (TG.coarseInv ∘L TG.coarseOp) := by
        simp only [coarseProjection_def, coarseOp_def, ContinuousLinearMap.comp_assoc]
    _ = TG.prolongation := by rw [coarseInv_comp_coarseOp, ContinuousLinearMap.comp_id]
@[simp] theorem coarseGridCorrection_comp_prolongation (TG : TwoGridOperator V Vc) :
    TG.coarseGridCorrection ∘L TG.prolongation = 0 := by
  rw [coarseGridCorrection_def, ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp,
    coarseProjection_comp_prolongation, sub_self]
@[simp] theorem coarseProjection_idempotent (TG : TwoGridOperator V Vc) :
    TG.coarseProjection ∘L TG.coarseProjection = TG.coarseProjection := by
  calc TG.coarseProjection ∘L TG.coarseProjection
      = (TG.coarseProjection ∘L TG.prolongation) ∘L
          (TG.coarseInv ∘L TG.restriction ∘L TG.fineOp) := by
        simp only [coarseProjection_def, ContinuousLinearMap.comp_assoc]
    _ = TG.coarseProjection := by rw [coarseProjection_comp_prolongation, coarseProjection_def]
@[simp] theorem coarseGridCorrection_idempotent (TG : TwoGridOperator V Vc) :
    TG.coarseGridCorrection ∘L TG.coarseGridCorrection = TG.coarseGridCorrection := by
  rw [coarseGridCorrection_def, ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id, coarseProjection_idempotent]; abel
theorem coarseProjection_energy_symm (TG : TwoGridOperator V Vc) (x y : V) :
    TG.energyInner (TG.coarseProjection x) y = TG.energyInner x (TG.coarseProjection y) := by
  have hA : TG.fineOp.adjoint = TG.fineOp := TG.isSelfAdjoint_fineOp.star_eq
  have hAc : TG.coarseInv.adjoint = TG.coarseInv := TG.isSelfAdjoint_coarseInv.star_eq
  have hself : IsSelfAdjoint (TG.fineOp ∘L TG.coarseProjection) := by
    change (TG.fineOp ∘L TG.coarseProjection).adjoint = TG.fineOp ∘L TG.coarseProjection
    rw [coarseProjection_def, restriction_def]
    simp only [ContinuousLinearMap.adjoint_comp, hA, hAc, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.comp_assoc]
  calc TG.energyInner (TG.coarseProjection x) y
      = ⟪(TG.fineOp ∘L TG.coarseProjection) x, y⟫_ℝ := rfl
    _ = ⟪x, TG.fineOp (TG.coarseProjection y)⟫_ℝ := inner_selfAdjoint_comm hself x y
    _ = ⟪TG.fineOp x, TG.coarseProjection y⟫_ℝ :=
        (inner_selfAdjoint_comm TG.isSelfAdjoint_fineOp x (TG.coarseProjection y)).symm
theorem coarseGridCorrection_energy_symm (TG : TwoGridOperator V Vc) (x y : V) :
    TG.energyInner (TG.coarseGridCorrection x) y =
      TG.energyInner x (TG.coarseGridCorrection y) := by
  have hp := TG.coarseProjection_energy_symm x y
  simp only [coarseGridCorrection_def, energyInner_def, sub_apply, ContinuousLinearMap.id_apply,
    map_sub, inner_sub_left, inner_sub_right] at hp ⊢; rw [hp]
theorem coarseGridCorrection_energy_orth (TG : TwoGridOperator V Vc) (u : V) (w : Vc) :
    TG.energyInner (TG.coarseGridCorrection u) (TG.prolongation w) = 0 := by
  rw [TG.coarseGridCorrection_energy_symm]
  have h0 : TG.coarseGridCorrection (TG.prolongation w) = 0 := by
    have hc := DFunLike.congr_fun TG.coarseGridCorrection_comp_prolongation w
    simpa only [ContinuousLinearMap.comp_apply, zero_apply] using hc
  rw [h0, energyInner_zero_right]
theorem coarseGridCorrection_energy_pythagorean (TG : TwoGridOperator V Vc) (u : V) :
    TG.energyNormSq u =
      TG.energyNormSq (TG.coarseGridCorrection u) + TG.energyNormSq (TG.coarseProjection u) := by
  have hu : u = TG.coarseGridCorrection u + TG.coarseProjection u := by
    simp [coarseGridCorrection_def]
  have horth : TG.energyInner (TG.coarseGridCorrection u) (TG.coarseProjection u) = 0 :=
    TG.coarseGridCorrection_energy_orth u ((TG.coarseInv ∘L TG.restriction ∘L TG.fineOp) u)
  conv_lhs => rw [hu]
  rw [TG.energyNormSq_add, horth]; ring
theorem coarseGridCorrection_energyNorm_le (TG : TwoGridOperator V Vc) (u : V) :
    TG.energyNorm (TG.coarseGridCorrection u) ≤ TG.energyNorm u := by
  rw [energyNorm_def, energyNorm_def]; apply Real.sqrt_le_sqrt
  linarith [TG.coarseGridCorrection_energy_pythagorean u,
    TG.energyNormSq_nonneg (TG.coarseProjection u)]
theorem coarseProjection_energyNorm_le (TG : TwoGridOperator V Vc) (u : V) :
    TG.energyNorm (TG.coarseProjection u) ≤ TG.energyNorm u := by
  rw [energyNorm_def, energyNorm_def]; apply Real.sqrt_le_sqrt
  linarith [TG.coarseGridCorrection_energy_pythagorean u,
    TG.energyNormSq_nonneg (TG.coarseGridCorrection u)]
theorem coarseGridCorrection_energy_best_approx (TG : TwoGridOperator V Vc) (u : V) (w : Vc) :
    TG.energyNorm (TG.coarseGridCorrection u) ≤ TG.energyNorm (u - TG.prolongation w) := by
  let v : Vc := (TG.coarseInv ∘L TG.restriction ∘L TG.fineOp) u - w
  have hsplit : u - TG.prolongation w = TG.coarseGridCorrection u + TG.prolongation v := by
    simp only [v, map_sub, coarseGridCorrection_def, coarseProjection_def, sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply]; abel
  rw [energyNorm_def, energyNorm_def]; apply Real.sqrt_le_sqrt
  rw [hsplit, TG.energyNormSq_add, TG.coarseGridCorrection_energy_orth u v]
  linarith [TG.energyNormSq_nonneg (TG.prolongation v)]
theorem coarseGridCorrection_factorization (TG : TwoGridOperator V Vc) :
    TG.coarseGridCorrection =
      (TG.fineInv - TG.prolongation ∘L TG.coarseInv ∘L TG.restriction) ∘L TG.fineOp := by
  rw [ContinuousLinearMap.sub_comp, TG.fineInv_comp_fineOp, coarseGridCorrection_def,
    coarseProjection_def]; simp only [ContinuousLinearMap.comp_assoc]

end TwoGridOperator

/-! ### Section 2: Smoothing & Approximation Properties, Smoothers, and Hackbusch's Theorem -/

section HackbuschDefs

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Hackbusch's smoothing property: `‖A ∘L S ^ ν‖ ≤ η ν * ‖A‖` with `η ≥ 0` and `η ν → 0`. -/
def HasSmoothingProperty (A S : V →L[ℝ] V) (η : ℕ → ℝ) : Prop :=
  (∀ ν : ℕ, 0 ≤ η ν) ∧ Filter.Tendsto η Filter.atTop (nhds 0) ∧ ∀ ν : ℕ, ‖A ∘L S ^ ν‖ ≤ η ν * ‖A‖
theorem hasSmoothingProperty_def (A S : V →L[ℝ] V) (η : ℕ → ℝ) :
    HasSmoothingProperty A S η = ((∀ ν : ℕ, 0 ≤ η ν) ∧ Filter.Tendsto η Filter.atTop (nhds 0) ∧
      ∀ ν : ℕ, ‖A ∘L S ^ ν‖ ≤ η ν * ‖A‖) := by rfl
theorem hasSmoothingProperty_iff (A S : V →L[ℝ] V) (η : ℕ → ℝ) :
    HasSmoothingProperty A S η ↔ (∀ ν : ℕ, 0 ≤ η ν) ∧ Filter.Tendsto η Filter.atTop (nhds 0) ∧
      ∀ ν : ℕ, ‖A ∘L S ^ ν‖ ≤ η ν * ‖A‖ := by rfl
theorem HasSmoothingProperty.nonneg {A S : V →L[ℝ] V} {η : ℕ → ℝ}
    (h : HasSmoothingProperty A S η) (ν : ℕ) : 0 ≤ η ν := h.1 ν
theorem HasSmoothingProperty.tendsto_zero {A S : V →L[ℝ] V} {η : ℕ → ℝ}
    (h : HasSmoothingProperty A S η) : Filter.Tendsto η Filter.atTop (nhds 0) := h.2.1
theorem HasSmoothingProperty.bound {A S : V →L[ℝ] V} {η : ℕ → ℝ}
    (h : HasSmoothingProperty A S η) (ν : ℕ) : ‖A ∘L S ^ ν‖ ≤ η ν * ‖A‖ := h.2.2 ν
theorem HasSmoothingProperty.mono {A S : V →L[ℝ] V} {η₁ η₂ : ℕ → ℝ}
    (h : HasSmoothingProperty A S η₁) (hle : ∀ ν, η₁ ν ≤ η₂ ν)
    (htend : Filter.Tendsto η₂ Filter.atTop (nhds 0)) : HasSmoothingProperty A S η₂ :=
  ⟨fun ν ↦ (h.nonneg ν).trans (hle ν), htend,
   fun ν ↦ (h.bound ν).trans (mul_le_mul_of_nonneg_right (hle ν) (norm_nonneg A))⟩
/-- The damped Richardson smoother `S_ω = I - ω • A`. -/
def richardsonSmoother (A : V →L[ℝ] V) (ω : ℝ) : V →L[ℝ] V := ContinuousLinearMap.id ℝ V - ω • A
theorem richardsonSmoother_def (A : V →L[ℝ] V) (ω : ℝ) :
    richardsonSmoother A ω = ContinuousLinearMap.id ℝ V - ω • A := by rfl
@[simp] theorem richardsonSmoother_apply (A : V →L[ℝ] V) (ω : ℝ) (u : V) :
    richardsonSmoother A ω u = u - ω • A u := by rfl
/-- A preconditioned smoother `I - ω • (Binv ∘L A)` (e.g., damped Jacobi for `Binv = D⁻¹`). -/
def preconditionedSmoother (A Binv : V →L[ℝ] V) (ω : ℝ) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V - ω • (Binv ∘L A)
theorem preconditionedSmoother_def (A Binv : V →L[ℝ] V) (ω : ℝ) :
    preconditionedSmoother A Binv ω = ContinuousLinearMap.id ℝ V - ω • (Binv ∘L A) := by rfl
@[simp] theorem preconditionedSmoother_apply (A Binv : V →L[ℝ] V) (ω : ℝ) (u : V) :
    preconditionedSmoother A Binv ω u = u - ω • Binv (A u) := by rfl

end HackbuschDefs

section Hackbusch

variable {V : Type u} {Vc : Type v}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Vc] [InnerProductSpace ℝ Vc] [CompleteSpace Vc]

/-- Hackbusch's approximation property: `‖A⁻¹ - P ∘L A_c⁻¹ ∘L R‖ * ‖A‖ ≤ C_A`. -/
def HasApproximationProperty (TG : TwoGridOperator V Vc) (C_A : ℝ) : Prop :=
  0 ≤ C_A ∧ ‖TG.fineInv - TG.prolongation ∘L TG.coarseInv ∘L TG.restriction‖ * ‖TG.fineOp‖ ≤ C_A
theorem hasApproximationProperty_def (TG : TwoGridOperator V Vc) (C_A : ℝ) :
    HasApproximationProperty TG C_A = (0 ≤ C_A ∧
      ‖TG.fineInv - TG.prolongation ∘L TG.coarseInv ∘L TG.restriction‖ * ‖TG.fineOp‖ ≤ C_A) := by
  rfl
@[simp] theorem hasApproximationProperty_iff (TG : TwoGridOperator V Vc) (C_A : ℝ) :
    HasApproximationProperty TG C_A ↔ 0 ≤ C_A ∧
      ‖TG.fineInv - TG.prolongation ∘L TG.coarseInv ∘L TG.restriction‖ * ‖TG.fineOp‖ ≤ C_A := by
  rfl
theorem HasApproximationProperty.nonneg {TG : TwoGridOperator V Vc} {C_A : ℝ}
    (h : HasApproximationProperty TG C_A) : 0 ≤ C_A := h.1
theorem HasApproximationProperty.bound {TG : TwoGridOperator V Vc} {C_A : ℝ}
    (h : HasApproximationProperty TG C_A) :
    ‖TG.fineInv - TG.prolongation ∘L TG.coarseInv ∘L TG.restriction‖ * ‖TG.fineOp‖ ≤ C_A := h.2
theorem HasApproximationProperty.mono {TG : TwoGridOperator V Vc} {C₁ C₂ : ℝ}
    (h : HasApproximationProperty TG C₁) (hle : C₁ ≤ C₂) : HasApproximationProperty TG C₂ :=
  ⟨h.nonneg.trans hle, h.bound.trans hle⟩

theorem richardsonSmoother_isSelfAdjoint {A : V →L[ℝ] V} (hA : IsSelfAdjoint A) (ω : ℝ) :
    IsSelfAdjoint (richardsonSmoother A ω) := by
  change (richardsonSmoother A ω).adjoint = richardsonSmoother A ω
  have hAstar : A.adjoint = A := hA.star_eq
  rw [richardsonSmoother_def, map_sub, ContinuousLinearMap.adjoint_id, map_smulₛₗ,
    starRingEnd_apply, star_trivial, hAstar]

/-- Energy dissipation inequality for the damped Richardson smoother. -/
theorem richardsonSmoother_energy_dissipation {A : V →L[ℝ] V}
    (hA : IsSelfAdjoint A) (ω : ℝ) (u : V) :
    ⟪A (richardsonSmoother A ω u), richardsonSmoother A ω u⟫_ℝ ≤
      ⟪A u, u⟫_ℝ - ω * (2 - ω * ‖A‖) * ‖A u‖ ^ 2 := by
  have h1 : ⟪A (A u), u⟫_ℝ = ‖A u‖ ^ 2 := by
    rw [inner_selfAdjoint_comm hA, real_inner_self_eq_norm_sq]
  have h3 : ⟪A (A u), A u⟫_ℝ ≤ ‖A‖ * ‖A u‖ ^ 2 := by
    calc ⟪A (A u), A u⟫_ℝ ≤ ‖A (A u)‖ * ‖A u‖ := real_inner_le_norm (A (A u)) (A u)
      _ ≤ (‖A‖ * ‖A u‖) * ‖A u‖ := mul_le_mul_of_nonneg_right (A.le_opNorm (A u)) (norm_nonneg _)
      _ = ‖A‖ * ‖A u‖ ^ 2 := by ring
  have hexp : ⟪A (richardsonSmoother A ω u), richardsonSmoother A ω u⟫_ℝ =
      ⟪A u, u⟫_ℝ - 2 * ω * ‖A u‖ ^ 2 + ω ^ 2 * ⟪A (A u), A u⟫_ℝ := by
    simp only [richardsonSmoother_apply, map_sub, map_smul, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, h1, real_inner_self_eq_norm_sq]; ring
  rw [hexp]; nlinarith [sq_nonneg ω]

/-- The damped Richardson smoother is energy-nonexpansive whenever `0 ≤ ω` and `ω * ‖A‖ ≤ 2`. -/
theorem richardsonSmoother_energy_contraction {A : V →L[ℝ] V}
    (hA : IsSelfAdjoint A) {ω : ℝ} (hω : 0 ≤ ω) (hωA : ω * ‖A‖ ≤ 2) (u : V) :
    ⟪A (richardsonSmoother A ω u), richardsonSmoother A ω u⟫_ℝ ≤ ⟪A u, u⟫_ℝ := by
  have h := richardsonSmoother_energy_dissipation hA ω u
  linarith [mul_nonneg (mul_nonneg hω (by linarith : 0 ≤ 2 - ω * ‖A‖)) (sq_nonneg ‖A u‖)]

private lemma commute_mul_selfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P Q : H →L[ℝ] H}
    (hP : IsSelfAdjoint P) (hQ : IsSelfAdjoint Q) (hcomm : Commute P Q) :
    IsSelfAdjoint (P * Q) := by
  change (P * Q).adjoint = P * Q
  have h1 : P.adjoint = P := hP.star_eq; have h2 : Q.adjoint = Q := hQ.star_eq
  calc (P * Q).adjoint = Q.adjoint * P.adjoint := ContinuousLinearMap.adjoint_comp P Q
    _ = Q * P := by rw [h1, h2]
    _ = P * Q := hcomm.eq.symm

private lemma commute_pow_selfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {T : H →L[ℝ] H}
    (hT : IsSelfAdjoint T) (k : ℕ) : IsSelfAdjoint (T ^ k) := by
  induction k with
  | zero => change (1 : H →L[ℝ] H).adjoint = 1; exact ContinuousLinearMap.adjoint_id
  | succ k ih => rw [pow_succ]; exact commute_mul_selfAdjoint ih hT (Commute.pow_self T k)

private lemma quad_nonneg_of_unit_interval_monomial {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {T : H →L[ℝ] H}
    (hT : IsSelfAdjoint T) (hT0 : ∀ x : H, 0 ≤ ⟪T x, x⟫_ℝ)
    (hT1 : ∀ x : H, ⟪T x, x⟫_ℝ ≤ ‖x‖ ^ 2) (k m : ℕ) (x : H) :
    0 ≤ ⟪((T ^ k) * ((1 - T) ^ m)) x, x⟫_ℝ := by
  let S : H →L[ℝ] H := 1 - T
  have hS_sa : IsSelfAdjoint S := by
    change (1 - T).adjoint = 1 - T; have hTstar : T.adjoint = T := hT.star_eq
    rw [map_sub, ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id, hTstar]
  have hS0 : ∀ y : H, 0 ≤ ⟪S y, y⟫_ℝ := fun y ↦ by
    have hsy : ⟪S y, y⟫_ℝ = ‖y‖ ^ 2 - ⟪T y, y⟫_ℝ := by simp [S, inner_sub_left]
    linarith [hT1 y]
  have hTS_comm : Commute T S := by
    change T * (1 - T) = (1 - T) * T; rw [mul_sub, sub_mul, mul_one, one_mul]
  have hTS0 : ∀ y : H, 0 ≤ ⟪(T * S) y, y⟫_ℝ := fun y ↦ by
    have hnorm_sq : ‖T y‖ ^ 2 ≤ ⟪T y, y⟫_ℝ := by
      have hcs := inner_psd_cauchy_schwarz hT hT0 y (T y)
      rw [real_inner_self_eq_norm_sq] at hcs
      have hprod := hcs.trans (mul_le_mul_of_nonneg_left (hT1 (T y)) (hT0 y))
      by_cases h0 : ‖T y‖ = 0
      · rw [h0]; simpa using hT0 y
      · have hpos := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)); nlinarith
    have hTT : ⟪T (T y), y⟫_ℝ = ‖T y‖ ^ 2 := by
      rw [inner_selfAdjoint_comm hT, real_inner_self_eq_norm_sq]
    have hmul : (T * S) y = T y - T (T y) := by simp [S, mul_sub]
    rw [hmul, inner_sub_left, hTT]; linarith
  let j := k / 2; let r₁ := k % 2; let s := m / 2; let r₂ := m % 2
  have hk : k = j + (r₁ + j) := by omega
  have hm : m = s + (r₂ + s) := by omega
  let W : H →L[ℝ] H := T ^ j * S ^ s
  have hW_sa : IsSelfAdjoint W :=
    commute_mul_selfAdjoint (commute_pow_selfAdjoint hT j) (commute_pow_selfAdjoint hS_sa s)
      ((hTS_comm.pow_left j).pow_right s)
  have hfact : T ^ k * S ^ m = W * (T ^ r₁ * S ^ r₂) * W := by
    have hc1 := (hTS_comm.pow_left j).pow_right s
    have hc2 := (hTS_comm.pow_left r₁).pow_right s
    have hc3 := (hTS_comm.pow_left j).pow_right r₂
    calc T ^ k * S ^ m = T ^ (j + (r₁ + j)) * S ^ (s + (r₂ + s)) := by rw [← hk, ← hm]
      _ = T ^ j * (T ^ r₁ * (T ^ j * S ^ s)) * (S ^ r₂ * S ^ s) := by simp only [pow_add, mul_assoc]
      _ = T ^ j * ((T ^ r₁ * S ^ s) * (T ^ j * S ^ r₂)) * S ^ s := by
          rw [hc1.eq]; simp only [mul_assoc]
      _ = T ^ j * ((S ^ s * T ^ r₁) * (S ^ r₂ * T ^ j)) * S ^ s := by rw [hc2.eq, hc3.eq]
      _ = W * (T ^ r₁ * S ^ r₂) * W := by simp only [W, mul_assoc]
  rw [hfact, mul_apply_eq_comp, mul_apply_eq_comp, inner_selfAdjoint_comm hW_sa]
  rcases (by omega : r₁ = 0 ∨ r₁ = 1) with h1 | h1 <;>
    rcases (by omega : r₂ = 0 ∨ r₂ = 1) with h2 | h2
  · simp [h1, h2]
  · simp [h1, h2, hS0]
  · simp [h1, h2, hT0]
  · simpa [h1, h2] using hTS0 (W x)

/-- Elementary binomial-expansion proof of Hackbusch's `O(1 / (ν + 1))` smoothing property for
damped Richardson `I - ω • A`. -/
theorem richardsonSmoother_hasSmoothingProperty {A : V →L[ℝ] V}
    (hA : IsSelfAdjoint A) (hpos : ∀ x : V, 0 ≤ ⟪A x, x⟫_ℝ) (hAne : A ≠ 0)
    {ω : ℝ} (hω : 0 < ω) (hωA : ω * ‖A‖ ≤ 1) :
    HasSmoothingProperty A (richardsonSmoother A ω)
      (fun ν ↦ 1 / ((ω * ‖A‖) * ((ν : ℝ) + 1))) := by
  have hAnorm : 0 < ‖A‖ := norm_pos_iff.mpr hAne
  have hωA_pos : 0 < ω * ‖A‖ := mul_pos hω hAnorm
  refine ⟨fun ν ↦ by positivity, ?_, fun ν ↦ ?_⟩
  · have hmul := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / (ω * ‖A‖))
    rw [mul_zero] at hmul; exact hmul.congr (fun ν ↦ by field_simp)
  · let T : V →L[ℝ] V := ω • A; let S : V →L[ℝ] V := richardsonSmoother A ω
    have hS_eq : S = 1 - T := by ext x; rfl
    have hT_sa : IsSelfAdjoint T := by
      change (ω • A).adjoint = ω • A; have hAstar : A.adjoint = A := hA.star_eq
      rw [map_smulₛₗ, starRingEnd_apply, star_trivial, hAstar]
    have hT0 : ∀ x : V, 0 ≤ ⟪T x, x⟫_ℝ := fun x ↦ by
      simp only [T, smul_apply, inner_smul_left, RCLike.conj_to_real]
      exact mul_nonneg (le_of_lt hω) (hpos x)
    have hT1 : ∀ x : V, ⟪T x, x⟫_ℝ ≤ ‖x‖ ^ 2 := fun x ↦ by
      simp only [T, smul_apply, inner_smul_left, RCLike.conj_to_real]
      calc ω * ⟪A x, x⟫_ℝ ≤ ω * (‖A x‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left (real_inner_le_norm (A x) x) (le_of_lt hω)
        _ ≤ ω * (‖A‖ * ‖x‖ * ‖x‖) := by gcongr; exact A.le_opNorm x
        _ = (ω * ‖A‖) * ‖x‖ ^ 2 := by ring
        _ ≤ 1 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hωA (sq_nonneg _)
        _ = ‖x‖ ^ 2 := one_mul _
    have hTS_comm : Commute T S := by
      rw [hS_eq]; change T * (1 - T) = (1 - T) * T; rw [mul_sub, sub_mul, mul_one, one_mul]
    have hB_sa : IsSelfAdjoint (T * S ^ ν) :=
      commute_mul_selfAdjoint hT_sa
        (commute_pow_selfAdjoint (richardsonSmoother_isSelfAdjoint hA ω) ν)
        (hTS_comm.pow_right ν)
    have hquad : ∀ x : V, |⟪(T * S ^ ν) x, x⟫_ℝ| ≤ (1 / ((ν : ℝ) + 1)) * ‖x‖ ^ 2 := fun x ↦ by
      have hterm0 : 0 ≤ ⟪(T * S ^ ν) x, x⟫_ℝ := by
        simpa [pow_one, hS_eq] using quad_nonneg_of_unit_interval_monomial hT_sa hT0 hT1 1 ν x
      have hsum_id : (1 : V →L[ℝ] V) =
          ∑ k ∈ Finset.range (ν + 2), T ^ k * S ^ (ν + 1 - k) * ((ν + 1).choose k : V →L[ℝ] V) := by
        have h1 : T + S = 1 := by simp [hS_eq]
        rw [← one_pow (ν + 1), ← h1, hTS_comm.add_pow]
      have hterm_le : ((ν : ℝ) + 1) * ⟪(T * S ^ ν) x, x⟫_ℝ ≤ ‖x‖ ^ 2 := by
        have hinner_sum : ‖x‖ ^ 2 = ∑ k ∈ Finset.range (ν + 2),
            (((ν + 1).choose k : ℝ) * ⟪(T ^ k * S ^ (ν + 1 - k)) x, x⟫_ℝ) := by
          have h1x : ⟪(1 : V →L[ℝ] V) x, x⟫_ℝ = ‖x‖ ^ 2 := by simp
          rw [← h1x]; conv_lhs => rw [hsum_id]
          rw [sum_apply, sum_inner]; refine Finset.sum_congr rfl (fun k _ ↦ ?_)
          have hnat : ((T ^ k * S ^ (ν + 1 - k) * ((ν + 1).choose k : V →L[ℝ] V)) x) =
              ((ν + 1).choose k : ℝ) • ((T ^ k * S ^ (ν + 1 - k)) x) := by
            rw [mul_apply_eq_comp, ContinuousLinearMap.natCast_apply,
              map_nsmul, Nat.cast_smul_eq_nsmul]
          rw [hnat, inner_smul_left, RCLike.conj_to_real]
        have hnonneg : ∀ k ∈ Finset.range (ν + 2),
            0 ≤ (((ν + 1).choose k : ℝ) * ⟪(T ^ k * S ^ (ν + 1 - k)) x, x⟫_ℝ) := fun k _ ↦
          mul_nonneg (Nat.cast_nonneg _) (by simpa [hS_eq] using
            quad_nonneg_of_unit_interval_monomial hT_sa hT0 hT1 k (ν + 1 - k) x)
        have hsingle := Finset.single_le_sum hnonneg (Finset.mem_range.mpr (by omega : 1 < ν + 2))
        rw [← hinner_sum] at hsingle
        simpa [Nat.choose_one_right, pow_one, Nat.cast_add, Nat.cast_one] using hsingle
      rw [abs_of_nonneg hterm0]; have hνpos : (0 : ℝ) < (ν : ℝ) + 1 := by positivity
      calc ⟪(T * S ^ ν) x, x⟫_ℝ = (1 / ((ν : ℝ) + 1)) * (((ν : ℝ) + 1) * ⟪(T * S ^ ν) x, x⟫_ℝ) := by
            field_simp [ne_of_gt hνpos]
        _ ≤ (1 / ((ν : ℝ) + 1)) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left hterm_le (by positivity)
    have hnorm := opNorm_le_of_selfAdjoint_quad_bound hB_sa (by positivity) hquad
    have hsmul : T * S ^ ν = ω • (A ∘L S ^ ν) := by ext x; simp [T]
    rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_pos hω] at hnorm
    calc ‖A ∘L S ^ ν‖ = ω⁻¹ * (ω * ‖A ∘L S ^ ν‖) := by field_simp [ne_of_gt hω]
      _ ≤ ω⁻¹ * (1 / ((ν : ℝ) + 1)) := mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = 1 / ((ω * ‖A‖) * ((ν : ℝ) + 1)) * ‖A‖ := by field_simp [ne_of_gt hω, ne_of_gt hAnorm]

/-- When `A` and `Binv` are self-adjoint, `preconditionedSmoother A Binv ω` is `A`-self-adjoint. -/
theorem preconditionedSmoother_energy_adjoint {A Binv : V →L[ℝ] V}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint Binv) (ω : ℝ) :
    A ∘L preconditionedSmoother A Binv ω = (preconditionedSmoother A Binv ω).adjoint ∘L A := by
  have hAstar : A.adjoint = A := hA.star_eq; have hBstar : Binv.adjoint = Binv := hB.star_eq
  rw [preconditionedSmoother_def, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.comp_smul, map_sub, ContinuousLinearMap.adjoint_id, map_smulₛₗ,
    starRingEnd_apply, star_trivial, ContinuousLinearMap.adjoint_comp, hAstar, hBstar,
    ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_assoc]

/-- Energy dissipation for the preconditioned smoother `I - ω • (Binv ∘L A)`. -/
theorem preconditionedSmoother_energy_dissipation {A Binv : V →L[ℝ] V} {β : ℝ}
    (hA : IsSelfAdjoint A) (hA_pos : ∀ x : V, 0 ≤ ⟪A x, x⟫_ℝ)
    (hB : IsSelfAdjoint Binv) (hB_pos : ∀ x : V, 0 ≤ ⟪Binv x, x⟫_ℝ)
    (hβ : 0 ≤ β) (hB_bound : ∀ v : V, ⟪Binv (A v), A v⟫_ℝ ≤ β * ⟪A v, v⟫_ℝ) (ω : ℝ) (u : V) :
    ⟪A (preconditionedSmoother A Binv ω u), preconditionedSmoother A Binv ω u⟫_ℝ ≤
      ⟪A u, u⟫_ℝ - ω * (2 - ω * β) * ⟪Binv (A u), A u⟫_ℝ := by
  let v : V := Binv (A u)
  have hcross1 : ⟪A u, v⟫_ℝ = ⟪Binv (A u), A u⟫_ℝ := real_inner_comm _ _
  have hcross2 : ⟪A v, u⟫_ℝ = ⟪Binv (A u), A u⟫_ℝ := by
    rw [inner_selfAdjoint_comm hA, real_inner_comm]
  have hquad_v : ⟪A v, v⟫_ℝ ≤ β * ⟪Binv (A u), A u⟫_ℝ := by
    have hcs := inner_psd_cauchy_schwarz hB hB_pos (A u) (A v)
    rw [real_inner_comm (A v) (Binv (A u))] at hcs
    have hprod : ⟪A v, v⟫_ℝ ^ 2 ≤ (β * ⟪Binv (A u), A u⟫_ℝ) * ⟪A v, v⟫_ℝ := by
      calc ⟪A v, v⟫_ℝ ^ 2 ≤ ⟪Binv (A u), A u⟫_ℝ * (β * ⟪A v, v⟫_ℝ) :=
            hcs.trans (mul_le_mul_of_nonneg_left (hB_bound v) (hB_pos (A u)))
        _ = (β * ⟪Binv (A u), A u⟫_ℝ) * ⟪A v, v⟫_ℝ := by ring
    by_cases h0 : ⟪A v, v⟫_ℝ = 0
    · rw [h0]; exact mul_nonneg hβ (hB_pos (A u))
    · have hpos := lt_of_le_of_ne (hA_pos v) (Ne.symm h0); nlinarith
  have hexp : ⟪A (preconditionedSmoother A Binv ω u), preconditionedSmoother A Binv ω u⟫_ℝ =
      ⟪A u, u⟫_ℝ - 2 * ω * ⟪Binv (A u), A u⟫_ℝ + ω ^ 2 * ⟪A v, v⟫_ℝ := by
    simp only [preconditionedSmoother_apply, map_sub, map_smul, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    change ⟪A u, u⟫_ℝ - ω * ⟪A v, u⟫_ℝ - ω * (⟪A u, v⟫_ℝ - ω * ⟪A v, v⟫_ℝ) = _
    rw [hcross1, hcross2]; ring
  rw [hexp]; nlinarith [sq_nonneg ω]

/-- The preconditioned smoother is energy-nonexpansive whenever `0 ≤ ω` and `ω * β ≤ 2`. -/
theorem preconditionedSmoother_energy_contraction {A Binv : V →L[ℝ] V} {β : ℝ}
    (hA : IsSelfAdjoint A) (hA_pos : ∀ x : V, 0 ≤ ⟪A x, x⟫_ℝ)
    (hB : IsSelfAdjoint Binv) (hB_pos : ∀ x : V, 0 ≤ ⟪Binv x, x⟫_ℝ)
    (hβ : 0 ≤ β) (hB_bound : ∀ v : V, ⟪Binv (A v), A v⟫_ℝ ≤ β * ⟪A v, v⟫_ℝ)
    {ω : ℝ} (hω : 0 ≤ ω) (hωβ : ω * β ≤ 2) (u : V) :
    ⟪A (preconditionedSmoother A Binv ω u), preconditionedSmoother A Binv ω u⟫_ℝ ≤ ⟪A u, u⟫_ℝ := by
  have h := preconditionedSmoother_energy_dissipation hA hA_pos hB hB_pos hβ hB_bound ω u
  linarith [mul_nonneg (mul_nonneg hω (by linarith : 0 ≤ 2 - ω * β)) (hB_pos (A u))]

/-- **Hackbusch's Two-Grid Convergence Theorem**: `‖TG.errorOp ν 0‖ ≤ C_A * η ν`. -/
theorem hackbusch_twoGrid_contraction (TG : TwoGridOperator V Vc) {η : ℕ → ℝ} {C_A : ℝ}
    (hsmooth : HasSmoothingProperty TG.fineOp TG.preSmoother η)
    (happrox : HasApproximationProperty TG C_A) (ν : ℕ) : ‖TG.errorOp ν 0‖ ≤ C_A * η ν := by
  have hfac : TG.errorOp ν 0 =
      (TG.fineInv - TG.prolongation ∘L TG.coarseInv ∘L TG.restriction) ∘L
        (TG.fineOp ∘L TG.preSmoother ^ ν) := by
    rw [TwoGridOperator.errorOp_def, pow_zero, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_comp, TG.coarseGridCorrection_factorization,
      ContinuousLinearMap.comp_assoc]
  rw [hfac]
  calc ‖(TG.fineInv - TG.prolongation ∘L TG.coarseInv ∘L TG.restriction) ∘L
          (TG.fineOp ∘L TG.preSmoother ^ ν)‖
      ≤ ‖TG.fineInv - TG.prolongation ∘L TG.coarseInv ∘L TG.restriction‖ *
          ‖TG.fineOp ∘L TG.preSmoother ^ ν‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖TG.fineInv - TG.prolongation ∘L TG.coarseInv ∘L TG.restriction‖ * (η ν * ‖TG.fineOp‖) :=
        mul_le_mul_of_nonneg_left (hsmooth.bound ν) (norm_nonneg _)
    _ = (‖TG.fineInv - TG.prolongation ∘L TG.coarseInv ∘L TG.restriction‖ * ‖TG.fineOp‖) * η ν := by
        ring
    _ ≤ C_A * η ν := mul_le_mul_of_nonneg_right happrox.bound (hsmooth.nonneg ν)

/-- Hackbusch's two-grid contraction bound with post-smoothing `‖TG.postSmoother‖ ≤ C_post`. -/
theorem hackbusch_twoGrid_contraction_post (TG : TwoGridOperator V Vc) {η : ℕ → ℝ} {C_A C_post : ℝ}
    (hsmooth : HasSmoothingProperty TG.fineOp TG.preSmoother η)
    (happrox : HasApproximationProperty TG C_A)
    (hC_post : 0 ≤ C_post) (hpost : ‖TG.postSmoother‖ ≤ C_post) (ν₁ ν₂ : ℕ) :
    ‖TG.errorOp ν₁ ν₂‖ ≤ C_post ^ ν₂ * (C_A * η ν₁) := by
  have hpow : ‖TG.postSmoother ^ ν₂‖ ≤ C_post ^ ν₂ := by
    induction ν₂ with
    | zero =>
      rw [pow_zero, pow_zero, ContinuousLinearMap.one_def]; exact ContinuousLinearMap.norm_id_le
    | succ k ih =>
      rw [pow_succ, pow_succ, ContinuousLinearMap.mul_def]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul ih hpost (norm_nonneg _) (pow_nonneg hC_post k))
  have hsplit : TG.errorOp ν₁ ν₂ = (TG.postSmoother ^ ν₂) ∘L TG.errorOp ν₁ 0 := by
    rw [TwoGridOperator.errorOp_def, TwoGridOperator.errorOp_def, pow_zero,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
  rw [hsplit]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hpow (hackbusch_twoGrid_contraction TG hsmooth happrox ν₁)
      (norm_nonneg _) (pow_nonneg hC_post ν₂))

/-- For sufficiently many pre-smoothing steps, `‖TG.errorOp ν 0‖ < 1`. -/
theorem hackbusch_twoGrid_contraction_eventually_lt_one (TG : TwoGridOperator V Vc)
    {η : ℕ → ℝ} {C_A : ℝ}
    (hsmooth : HasSmoothingProperty TG.fineOp TG.preSmoother η)
    (happrox : HasApproximationProperty TG C_A) : ∃ ν₀ : ℕ, ∀ ν ≥ ν₀, ‖TG.errorOp ν 0‖ < 1 := by
  have htend : Filter.Tendsto (fun ν ↦ C_A * η ν) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using hsmooth.tendsto_zero.const_mul C_A
  rcases Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
    with ⟨ν₀, hν₀⟩
  exact ⟨ν₀, fun ν hν ↦ lt_of_le_of_lt (hackbusch_twoGrid_contraction TG hsmooth happrox ν)
    (hν₀ ν hν)⟩

end Hackbusch

/-! ### Section 3: McCormick--Ruge / Xu--Zikatanov Symmetrized Energy-Norm Contraction -/

section SymmetrizedEnergy

variable {V : Type u} {Vc : Type v}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Vc] [InnerProductSpace ℝ Vc] [CompleteSpace Vc]

/-- The McCormick--Ruge / Xu--Zikatanov weak approximation property in an SPD metric `M`. -/
def HasWeakApproximationProperty (TG : TwoGridOperator V Vc) (M : V →L[ℝ] V) (K_A : ℝ) : Prop :=
  0 < K_A ∧ ∀ v : V, ∃ w : Vc,
    ⟪M (v - TG.prolongation w), v - TG.prolongation w⟫_ℝ ≤ K_A * TG.energyNormSq v
theorem hasWeakApproximationProperty_def (TG : TwoGridOperator V Vc) (M : V →L[ℝ] V) (K_A : ℝ) :
    HasWeakApproximationProperty TG M K_A =
      (0 < K_A ∧ ∀ v : V, ∃ w : Vc,
        ⟪M (v - TG.prolongation w), v - TG.prolongation w⟫_ℝ ≤ K_A * TG.energyNormSq v) := by rfl
theorem hasWeakApproximationProperty_iff (TG : TwoGridOperator V Vc) (M : V →L[ℝ] V)
    (K_A : ℝ) :
    HasWeakApproximationProperty TG M K_A ↔
      0 < K_A ∧ ∀ v : V, ∃ w : Vc,
        ⟪M (v - TG.prolongation w), v - TG.prolongation w⟫_ℝ ≤ K_A * TG.energyNormSq v := by rfl
theorem HasWeakApproximationProperty.mono {TG : TwoGridOperator V Vc} {M : V →L[ℝ] V}
    {K₁ K₂ : ℝ} (h : HasWeakApproximationProperty TG M K₁) (hle : K₁ ≤ K₂) :
    HasWeakApproximationProperty TG M K₂ :=
  ⟨lt_of_lt_of_le h.1 hle, fun v ↦ let ⟨w, hw⟩ := h.2 v
    ⟨w, hw.trans (mul_le_mul_of_nonneg_right hle (TG.energyNormSq_nonneg v))⟩⟩

private lemma energyNorm_le_of_energyAdjoint_bound (TG : TwoGridOperator V Vc)
    {T T' : V →L[ℝ] V} {C : ℝ} (hC : 0 ≤ C)
    (hadj : ∀ x y : V, TG.energyInner (T x) y = TG.energyInner x (T' y))
    (hT : ∀ x : V, TG.energyNorm (T x) ≤ C * TG.energyNorm x) (y : V) :
    TG.energyNorm (T' y) ≤ C * TG.energyNorm y := by
  have hsq : TG.energyNorm (T' y) ^ 2 ≤ (C * TG.energyNorm y) * TG.energyNorm (T' y) := by
    calc TG.energyNorm (T' y) ^ 2 = TG.energyInner (T' y) (T' y) := TG.energyNorm_sq (T' y)
      _ = TG.energyInner (T (T' y)) y := by rw [TG.energyInner_symm, ← hadj, TG.energyInner_symm]
      _ ≤ TG.energyNorm (T (T' y)) * TG.energyNorm y :=
        (le_abs_self _).trans (TG.energyInner_cauchy_schwarz _ _)
      _ ≤ (C * TG.energyNorm (T' y)) * TG.energyNorm y :=
        mul_le_mul_of_nonneg_right (hT (T' y)) (TG.energyNorm_nonneg y)
      _ = (C * TG.energyNorm y) * TG.energyNorm (T' y) := by ring
  by_cases h0 : TG.energyNorm (T' y) = 0
  · rw [h0]; exact mul_nonneg hC (TG.energyNorm_nonneg y)
  · have hpos : 0 < TG.energyNorm (T' y) := lt_of_le_of_ne (TG.energyNorm_nonneg _) (Ne.symm h0)
    nlinarith

private lemma energyNorm_pow_nonexpansive (TG : TwoGridOperator V Vc) {S : V →L[ℝ] V}
    (hS : ∀ v : V, TG.energyNorm (S v) ≤ TG.energyNorm v) (k : ℕ) (v : V) :
    TG.energyNorm ((S ^ k) v) ≤ TG.energyNorm v := by
  induction k generalizing v with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact (hS _).trans (ih v)

/-- **McCormick--Ruge / Xu--Zikatanov Symmetrized Energy-Norm Contraction Bound**. -/
theorem symmetrizedTwoGrid_energyNorm_le (TG : TwoGridOperator V Vc)
    {M Minv : V →L[ℝ] V} {c_S K_A : ℝ}
    (hadj : TG.fineOp ∘L TG.postSmoother = TG.preSmoother.adjoint ∘L TG.fineOp)
    (hM_right : M ∘L Minv = ContinuousLinearMap.id ℝ V)
    (hM_sa : IsSelfAdjoint M) (hM_pos : ∀ x : V, 0 ≤ ⟪M x, x⟫_ℝ) (hc_S : 0 < c_S)
    (hsmooth : ∀ v : V,
      TG.energyNormSq (TG.postSmoother v) ≤
        TG.energyNormSq v - c_S * ⟪Minv (TG.fineOp v), TG.fineOp v⟫_ℝ)
    (hwap : HasWeakApproximationProperty TG M K_A) {ν : ℕ} (hν : 1 ≤ ν) (u : V) :
    TG.energyNorm (TG.symmetrizedErrorOp ν u) ≤ max 0 (1 - c_S / K_A) * TG.energyNorm u := by
  have hMinv_pos : ∀ x : V, 0 ≤ ⟪Minv x, x⟫_ℝ := fun x ↦ by
    have hMx : M (Minv x) = x := DFunLike.congr_fun hM_right x
    calc 0 ≤ ⟪M (Minv x), Minv x⟫_ℝ := hM_pos (Minv x)
      _ = ⟪Minv x, x⟫_ℝ := by rw [hMx, real_inner_comm]
  have hpost_nonexp : ∀ v : V, TG.energyNorm (TG.postSmoother v) ≤ TG.energyNorm v := fun v ↦ by
    rw [TwoGridOperator.energyNorm_def, TwoGridOperator.energyNorm_def]; apply Real.sqrt_le_sqrt
    linarith [hsmooth v, mul_nonneg (le_of_lt hc_S) (hMinv_pos (TG.fineOp v))]
  have hadj_inner : ∀ x y : V,
      TG.energyInner (TG.postSmoother x) y = TG.energyInner x (TG.preSmoother y) := fun x y ↦ by
    simp only [TwoGridOperator.energyInner_def]
    calc ⟪TG.fineOp (TG.postSmoother x), y⟫_ℝ
        = ⟪TG.preSmoother.adjoint (TG.fineOp x), y⟫_ℝ := by
          simpa [ContinuousLinearMap.comp_apply] using
            congrArg (fun z ↦ ⟪z, y⟫_ℝ) (DFunLike.congr_fun hadj x)
      _ = ⟪TG.fineOp x, TG.preSmoother y⟫_ℝ :=
          ContinuousLinearMap.adjoint_inner_left TG.preSmoother y (TG.fineOp x)
  have hpre_nonexp : ∀ v : V, TG.energyNorm (TG.preSmoother v) ≤ TG.energyNorm v := fun v ↦ by
    simpa [one_mul] using energyNorm_le_of_energyAdjoint_bound TG zero_le_one hadj_inner
      (fun x ↦ by simpa [one_mul] using hpost_nonexp x) v
  let ρ : ℝ := max 0 (1 - c_S / K_A)
  have hρ_nonneg : 0 ≤ ρ := le_max_left _ _
  let T : V →L[ℝ] V := TG.postSmoother ∘L TG.coarseGridCorrection
  let T' : V →L[ℝ] V := TG.coarseGridCorrection ∘L TG.preSmoother
  have hT_bound : ∀ v : V, TG.energyNorm (T v) ≤ Real.sqrt ρ * TG.energyNorm v := fun v ↦ by
    let z : V := TG.coarseGridCorrection v
    have hK_lower : TG.energyNormSq z ≤ K_A * ⟪Minv (TG.fineOp z), TG.fineOp z⟫_ℝ := by
      rcases hwap.2 z with ⟨w, hw⟩
      have hM_id : M (Minv (TG.fineOp z)) = TG.fineOp z := DFunLike.congr_fun hM_right _
      have horth : ⟪TG.fineOp z, TG.prolongation w⟫_ℝ = 0 :=
        TG.coarseGridCorrection_energy_orth v w
      have hz_eq : TG.energyNormSq z = ⟪M (Minv (TG.fineOp z)), z - TG.prolongation w⟫_ℝ := by
        rw [hM_id, inner_sub_right, horth, sub_zero]; rfl
      have hcs := inner_psd_cauchy_schwarz hM_sa hM_pos (Minv (TG.fineOp z)) (z - TG.prolongation w)
      rw [← hz_eq, hM_id, real_inner_comm (Minv (TG.fineOp z)) (TG.fineOp z)] at hcs
      have hprod : TG.energyNormSq z ^ 2 ≤
          (K_A * ⟪Minv (TG.fineOp z), TG.fineOp z⟫_ℝ) * TG.energyNormSq z := by
        calc TG.energyNormSq z ^ 2
            ≤ ⟪Minv (TG.fineOp z), TG.fineOp z⟫_ℝ * (K_A * TG.energyNormSq z) :=
              hcs.trans (mul_le_mul_of_nonneg_left hw (hMinv_pos (TG.fineOp z)))
          _ = (K_A * ⟪Minv (TG.fineOp z), TG.fineOp z⟫_ℝ) * TG.energyNormSq z := by ring
      by_cases hz0 : TG.energyNormSq z = 0
      · rw [hz0]; exact mul_nonneg (le_of_lt hwap.1) (hMinv_pos (TG.fineOp z))
      · have hzpos := lt_of_le_of_ne (TG.energyNormSq_nonneg z) (Ne.symm hz0); nlinarith
    have hTsq : TG.energyNormSq (T v) ≤ ρ * TG.energyNormSq v := by
      have h1 : (1 / K_A) * TG.energyNormSq z ≤ ⟪Minv (TG.fineOp z), TG.fineOp z⟫_ℝ := by
        rw [one_div, inv_mul_le_iff₀ hwap.1]; exact hK_lower
      have h2 : TG.energyNormSq (TG.postSmoother z) ≤ (1 - c_S / K_A) * TG.energyNormSq z := by
        have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hc_S)
        have hrew : c_S * ((1 / K_A) * TG.energyNormSq z) = (c_S / K_A) * TG.energyNormSq z := by
          ring
        linarith [hsmooth z]
      have hKz : TG.energyNormSq z ≤ TG.energyNormSq v := by
        linarith [TG.coarseGridCorrection_energy_pythagorean v,
          TG.energyNormSq_nonneg (TG.coarseProjection v)]
      calc TG.energyNormSq (T v) ≤ (1 - c_S / K_A) * TG.energyNormSq z := h2
        _ ≤ ρ * TG.energyNormSq z :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (TG.energyNormSq_nonneg z)
        _ ≤ ρ * TG.energyNormSq v := mul_le_mul_of_nonneg_left hKz hρ_nonneg
    rw [TwoGridOperator.energyNorm_def, TwoGridOperator.energyNorm_def, ← Real.sqrt_mul hρ_nonneg]
    exact Real.sqrt_le_sqrt hTsq
  have hTT'_adj : ∀ x y : V, TG.energyInner (T x) y = TG.energyInner x (T' y) := fun x y ↦
    (hadj_inner _ y).trans (TG.coarseGridCorrection_energy_symm x (TG.preSmoother y))
  have hT'_bound := energyNorm_le_of_energyAdjoint_bound TG (Real.sqrt_nonneg ρ) hTT'_adj hT_bound
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, ν = k + 1 := ⟨ν - 1, by omega⟩
  have hsplit : TG.symmetrizedErrorOp (k + 1) u =
      (TG.postSmoother ^ k) (T (T' ((TG.preSmoother ^ k) u))) := by
    have hcomp : TG.symmetrizedErrorOp (k + 1) =
        (TG.postSmoother ^ k) ∘L T ∘L T' ∘L (TG.preSmoother ^ k) := by
      rw [TwoGridOperator.symmetrizedErrorOp_def, TwoGridOperator.errorOp_def, pow_succ,
        pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
      dsimp only [T, T']; simp only [ContinuousLinearMap.comp_assoc]
      have hmid : TG.coarseGridCorrection ∘L
          (TG.coarseGridCorrection ∘L (TG.preSmoother ∘L TG.preSmoother ^ k)) =
          TG.coarseGridCorrection ∘L (TG.preSmoother ∘L TG.preSmoother ^ k) := by
        rw [← ContinuousLinearMap.comp_assoc, TG.coarseGridCorrection_idempotent]
      rw [hmid]
    simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hcomp u
  rw [hsplit]
  calc TG.energyNorm ((TG.postSmoother ^ k) (T (T' ((TG.preSmoother ^ k) u))))
      ≤ TG.energyNorm (T (T' ((TG.preSmoother ^ k) u))) :=
        energyNorm_pow_nonexpansive TG hpost_nonexp k _
    _ ≤ Real.sqrt ρ * TG.energyNorm (T' ((TG.preSmoother ^ k) u)) := hT_bound _
    _ ≤ Real.sqrt ρ * (Real.sqrt ρ * TG.energyNorm ((TG.preSmoother ^ k) u)) :=
        mul_le_mul_of_nonneg_left (hT'_bound _) (Real.sqrt_nonneg ρ)
    _ = ρ * TG.energyNorm ((TG.preSmoother ^ k) u) := by
        rw [← mul_assoc, Real.mul_self_sqrt hρ_nonneg]
    _ ≤ ρ * TG.energyNorm u :=
        mul_le_mul_of_nonneg_left (energyNorm_pow_nonexpansive TG hpre_nonexp k u) hρ_nonneg

/-- Strict energy-norm contraction for the symmetrized two-grid operator for every `ν ≥ 1`. -/
theorem symmetrizedTwoGrid_energyNorm_lt_one (TG : TwoGridOperator V Vc)
    {M Minv : V →L[ℝ] V} {c_S K_A : ℝ}
    (hadj : TG.fineOp ∘L TG.postSmoother = TG.preSmoother.adjoint ∘L TG.fineOp)
    (hM_right : M ∘L Minv = ContinuousLinearMap.id ℝ V) (hM_sa : IsSelfAdjoint M)
    (hM_pos : ∀ x : V, 0 ≤ ⟪M x, x⟫_ℝ) (hc_S : 0 < c_S)
    (hsmooth : ∀ v : V,
      TG.energyNormSq (TG.postSmoother v) ≤
        TG.energyNormSq v - c_S * ⟪Minv (TG.fineOp v), TG.fineOp v⟫_ℝ)
    (hwap : HasWeakApproximationProperty TG M K_A) {ν : ℕ} (hν : 1 ≤ ν) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ u : V, TG.energyNorm (TG.symmetrizedErrorOp ν u) ≤ ρ * TG.energyNorm u :=
  ⟨max 0 (1 - c_S / K_A), le_max_left _ _,
   max_lt (by norm_num) (by linarith [div_pos hc_S hwap.1]),
   fun u ↦ symmetrizedTwoGrid_energyNorm_le TG hadj hM_right hM_sa hM_pos hc_S hsmooth hwap hν u⟩

/-- Direct `M = I` damped-Richardson corollary of `symmetrizedTwoGrid_energyNorm_lt_one`. -/
theorem symmetrizedTwoGrid_richardson_energyNorm_lt_one (TG : TwoGridOperator V Vc) {ω K_A : ℝ}
    (hpre : TG.preSmoother = richardsonSmoother TG.fineOp ω)
    (hpost : TG.postSmoother = richardsonSmoother TG.fineOp ω)
    (hω : 0 < ω) (hωA : ω * ‖TG.fineOp‖ < 2)
    (hwap : HasWeakApproximationProperty TG (ContinuousLinearMap.id ℝ V) K_A)
    {ν : ℕ} (hν : 1 ≤ ν) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ u : V, TG.energyNorm (TG.symmetrizedErrorOp ν u) ≤ ρ * TG.energyNorm u := by
  have hSadj : (richardsonSmoother TG.fineOp ω).adjoint = richardsonSmoother TG.fineOp ω :=
    (richardsonSmoother_isSelfAdjoint TG.isSelfAdjoint_fineOp ω).star_eq
  have hadj : TG.fineOp ∘L TG.postSmoother = TG.preSmoother.adjoint ∘L TG.fineOp := by
    rw [hpre, hpost, hSadj, richardsonSmoother_def, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]
  have hM_sa : IsSelfAdjoint (ContinuousLinearMap.id ℝ V) := by
    change (ContinuousLinearMap.id ℝ V).adjoint = _; exact ContinuousLinearMap.adjoint_id
  refine symmetrizedTwoGrid_energyNorm_lt_one TG (c_S := ω * (2 - ω * ‖TG.fineOp‖))
    hadj (ContinuousLinearMap.id_comp _) hM_sa (fun _ ↦ real_inner_self_nonneg)
    (mul_pos hω (by linarith)) (fun v ↦ ?_) hwap hν
  rw [hpost, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  exact richardsonSmoother_energy_dissipation TG.isSelfAdjoint_fineOp ω v

end SymmetrizedEnergy

/-! ### Section 4: Recursive W-Cycle Multigrid Hierarchy and Uniform Contraction -/

section WCycle

/-- The smaller fixed point `(1 - √(1 - 4 C ρ)) / (2 C)` of `x ↦ ρ + C x ^ 2`. -/
noncomputable def wCycleFixedPoint (C ρ : ℝ) : ℝ := (1 - Real.sqrt (1 - 4 * C * ρ)) / (2 * C)
theorem wCycleFixedPoint_def (C ρ : ℝ) :
    wCycleFixedPoint C ρ = (1 - Real.sqrt (1 - 4 * C * ρ)) / (2 * C) := by rfl
theorem wCycleFixedPoint_nonneg {C ρ : ℝ} (hC : 0 < C) (hρ : 0 ≤ ρ) :
    0 ≤ wCycleFixedPoint C ρ := by
  rw [wCycleFixedPoint_def]
  have hsqrt : Real.sqrt (1 - 4 * C * ρ) ≤ 1 :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans (le_of_eq Real.sqrt_one)
  exact div_nonneg (by linarith) (by linarith)
theorem wCycleFixedPoint_le_two_mul {C ρ : ℝ} (hC : 0 < C) (hρ : 0 ≤ ρ)
    (hdisc : 4 * C * ρ ≤ 1) : wCycleFixedPoint C ρ ≤ 2 * ρ := by
  rw [wCycleFixedPoint_def, div_le_iff₀ (by linarith)]
  have hs0 : 0 ≤ Real.sqrt (1 - 4 * C * ρ) := Real.sqrt_nonneg _
  have hs1 : Real.sqrt (1 - 4 * C * ρ) ≤ 1 :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans (le_of_eq Real.sqrt_one)
  have hsq : Real.sqrt (1 - 4 * C * ρ) ^ 2 = 1 - 4 * C * ρ := Real.sq_sqrt (by linarith)
  nlinarith
theorem wCycleFixedPoint_le_inv_two_mul {C ρ : ℝ} (hC : 0 < C) :
    wCycleFixedPoint C ρ ≤ 1 / (2 * C) := by
  rw [wCycleFixedPoint_def]
  exact div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg (1 - 4 * C * ρ)]) (by linarith)
theorem wCycleFixedPoint_lt_one {C ρ : ℝ} (hC : 1 / 2 < C) : wCycleFixedPoint C ρ < 1 :=
  (wCycleFixedPoint_le_inv_two_mul (by linarith)).trans_lt
    (by rw [div_lt_one (by linarith)]; linarith)
theorem wCycleFixedPoint_eq_fixedPoint {C ρ : ℝ} (hC : C ≠ 0) (hdisc : 4 * C * ρ ≤ 1) :
    ρ + C * wCycleFixedPoint C ρ ^ 2 = wCycleFixedPoint C ρ := by
  rw [wCycleFixedPoint_def]; set s := Real.sqrt (1 - 4 * C * ρ)
  have hsq : s ^ 2 = 1 - 4 * C * ρ := Real.sq_sqrt (by linarith)
  field_simp [mul_ne_zero two_ne_zero hC]; nlinarith

/-- Scalar quadratic W-cycle recurrence bound. -/
theorem wCycle_recurrence_le {C ρ : ℝ} {δ : ℕ → ℝ}
    (hC : 0 < C) (hρ : 0 ≤ ρ) (hdisc : 4 * C * ρ ≤ 1)
    (h0 : δ 0 = 0) (hnonneg : ∀ ℓ, 0 ≤ δ ℓ) (hrec : ∀ ℓ, δ (ℓ + 1) ≤ ρ + C * δ ℓ ^ 2) :
    ∀ ℓ, δ ℓ ≤ wCycleFixedPoint C ρ := fun ℓ ↦ by
  induction ℓ with
  | zero => rw [h0]; exact wCycleFixedPoint_nonneg hC hρ
  | succ k ih =>
    have hsq : δ k ^ 2 ≤ wCycleFixedPoint C ρ ^ 2 := by
      nlinarith [hnonneg k, wCycleFixedPoint_nonneg hC hρ]
    calc δ (k + 1) ≤ ρ + C * δ k ^ 2 := hrec k
      _ ≤ ρ + C * wCycleFixedPoint C ρ ^ 2 :=
        add_le_add_right (mul_le_mul_of_nonneg_left hsq (le_of_lt hC)) ρ
      _ = wCycleFixedPoint C ρ := wCycleFixedPoint_eq_fixedPoint (ne_of_gt hC) hdisc

/-- A Galerkin multigrid hierarchy over real Hilbert spaces `V : ℕ → Type u`. -/
structure MultigridHierarchy (V : ℕ → Type u)
    [∀ ℓ, NormedAddCommGroup (V ℓ)] [∀ ℓ, InnerProductSpace ℝ (V ℓ)] [∀ ℓ, CompleteSpace (V ℓ)]
    where
  /-- The two-grid operator linking level `ℓ + 1` to level `ℓ`. -/
  level : ∀ ℓ : ℕ, TwoGridOperator (V (ℓ + 1)) (V ℓ)
  /-- Galerkin variational compatibility across consecutive levels. -/
  galerkin_compat : ∀ ℓ : ℕ, (level (ℓ + 1)).coarseOp = (level ℓ).fineOp

namespace MultigridHierarchy

variable {V : ℕ → Type u}
  [∀ ℓ, NormedAddCommGroup (V ℓ)] [∀ ℓ, InnerProductSpace ℝ (V ℓ)] [∀ ℓ, CompleteSpace (V ℓ)]

/-- The system operator `A_ℓ` on level `ℓ`. -/
noncomputable def levelOp (H : MultigridHierarchy V) (ℓ : ℕ) : V ℓ →L[ℝ] V ℓ :=
  (H.level ℓ).coarseOp
theorem levelOp_def (H : MultigridHierarchy V) (ℓ : ℕ) :
    H.levelOp ℓ = (H.level ℓ).coarseOp := by rfl
theorem levelOp_succ_eq_fineOp (H : MultigridHierarchy V) (ℓ : ℕ) :
    H.levelOp (ℓ + 1) = (H.level ℓ).fineOp := H.galerkin_compat ℓ
/-- The energy norm `‖u‖_{A_ℓ} = √⟪A_ℓ u, u⟫_ℝ` on level `ℓ`. -/
noncomputable def levelEnergyNorm (H : MultigridHierarchy V) (ℓ : ℕ) (u : V ℓ) : ℝ :=
  Real.sqrt ⟪H.levelOp ℓ u, u⟫_ℝ
theorem levelEnergyNorm_def (H : MultigridHierarchy V) (ℓ : ℕ) (u : V ℓ) :
    H.levelEnergyNorm ℓ u = Real.sqrt ⟪H.levelOp ℓ u, u⟫_ℝ := by rfl
theorem levelEnergyNorm_nonneg (H : MultigridHierarchy V) (ℓ : ℕ) (u : V ℓ) :
    0 ≤ H.levelEnergyNorm ℓ u := Real.sqrt_nonneg _
theorem levelEnergyNorm_succ_eq (H : MultigridHierarchy V) (ℓ : ℕ) (u : V (ℓ + 1)) :
    H.levelEnergyNorm (ℓ + 1) u = (H.level ℓ).energyNorm u := by
  rw [levelEnergyNorm_def, H.levelOp_succ_eq_fineOp ℓ, TwoGridOperator.energyNorm_def,
    TwoGridOperator.energyNormSq_def, TwoGridOperator.energyInner_def]
/-- Prolongation is an exact energy isometry from level `ℓ` into level `ℓ + 1`. -/
theorem energyNorm_prolongation (H : MultigridHierarchy V) (ℓ : ℕ) (v : V ℓ) :
    H.levelEnergyNorm (ℓ + 1) ((H.level ℓ).prolongation v) = H.levelEnergyNorm ℓ v := by
  rw [levelEnergyNorm_def, H.levelOp_succ_eq_fineOp ℓ, levelEnergyNorm_def, levelOp_def,
    TwoGridOperator.coarseOp_def, TwoGridOperator.restriction_def,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left]
/-- The Galerkin coarse-grid transfer `A_c⁻¹ ∘L R ∘L A` is energy-nonexpansive. -/
theorem energyNorm_coarseProjection_le (H : MultigridHierarchy V) (ℓ : ℕ) (u : V (ℓ + 1)) :
    H.levelEnergyNorm ℓ
        (((H.level ℓ).coarseInv ∘L (H.level ℓ).restriction ∘L (H.level ℓ).fineOp) u) ≤
      H.levelEnergyNorm (ℓ + 1) u := by
  rw [← H.energyNorm_prolongation ℓ, H.levelEnergyNorm_succ_eq ℓ, H.levelEnergyNorm_succ_eq ℓ]
  exact (H.level ℓ).coarseProjection_energyNorm_le u
/-- The recursive `γ`-cycle multigrid error propagation operator on level `ℓ`. -/
noncomputable def cycleErrorOp (H : MultigridHierarchy V) (γ ν₁ ν₂ : ℕ) :
    ∀ ℓ : ℕ, V ℓ →L[ℝ] V ℓ
  | 0 => 0
  | ℓ + 1 =>
      let TG := H.level ℓ; let Ec := H.cycleErrorOp γ ν₁ ν₂ ℓ
      (TG.postSmoother ^ ν₂) ∘L
        (TG.coarseGridCorrection +
          TG.prolongation ∘L (Ec ^ γ) ∘L TG.coarseInv ∘L TG.restriction ∘L TG.fineOp) ∘L
        (TG.preSmoother ^ ν₁)
@[simp] theorem cycleErrorOp_zero (H : MultigridHierarchy V) (γ ν₁ ν₂ : ℕ) :
    H.cycleErrorOp γ ν₁ ν₂ 0 = 0 := by rfl
theorem cycleErrorOp_succ_eq_twoGrid_add (H : MultigridHierarchy V) (γ ν₁ ν₂ ℓ : ℕ) :
    H.cycleErrorOp γ ν₁ ν₂ (ℓ + 1) =
      (H.level ℓ).errorOp ν₁ ν₂ +
        ((H.level ℓ).postSmoother ^ ν₂) ∘L (H.level ℓ).prolongation ∘L
          ((H.cycleErrorOp γ ν₁ ν₂ ℓ) ^ γ) ∘L (H.level ℓ).coarseInv ∘L
            (H.level ℓ).restriction ∘L (H.level ℓ).fineOp ∘L ((H.level ℓ).preSmoother ^ ν₁) := by
  simp only [cycleErrorOp, TwoGridOperator.errorOp_def, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_assoc]

end MultigridHierarchy

private lemma levelEnergyNorm_pow_le {V : ℕ → Type u}
    [∀ ℓ, NormedAddCommGroup (V ℓ)] [∀ ℓ, InnerProductSpace ℝ (V ℓ)] [∀ ℓ, CompleteSpace (V ℓ)]
    (H : MultigridHierarchy V) (ℓ : ℕ) {T : V ℓ →L[ℝ] V ℓ} {c : ℝ} (hc : 0 ≤ c)
    (hT : ∀ v : V ℓ, H.levelEnergyNorm ℓ (T v) ≤ c * H.levelEnergyNorm ℓ v)
    (γ : ℕ) (v : V ℓ) :
    H.levelEnergyNorm ℓ ((T ^ γ) v) ≤ c ^ γ * H.levelEnergyNorm ℓ v := by
  induction γ generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp]
    calc H.levelEnergyNorm ℓ (T ((T ^ k) v)) ≤ c * H.levelEnergyNorm ℓ ((T ^ k) v) := hT _
      _ ≤ c * (c ^ k * H.levelEnergyNorm ℓ v) := mul_le_mul_of_nonneg_left (ih v) hc
      _ = c * c ^ k * H.levelEnergyNorm ℓ v := by ring

/-- **Uniform W-Cycle Multigrid Contraction Theorem**. -/
theorem wCycle_uniform_contraction {V : ℕ → Type u}
    [∀ ℓ, NormedAddCommGroup (V ℓ)] [∀ ℓ, InnerProductSpace ℝ (V ℓ)] [∀ ℓ, CompleteSpace (V ℓ)]
    (H : MultigridHierarchy V) {ν₁ ν₂ : ℕ} {ρ_TG : ℝ}
    (hρ_nonneg : 0 ≤ ρ_TG) (hρ_disc : 4 * ρ_TG ≤ 1)
    (hTG : ∀ ℓ (u : V (ℓ + 1)),
      H.levelEnergyNorm (ℓ + 1) ((H.level ℓ).errorOp ν₁ ν₂ u) ≤
        ρ_TG * H.levelEnergyNorm (ℓ + 1) u)
    (hpre : ∀ ℓ (u : V (ℓ + 1)),
      H.levelEnergyNorm (ℓ + 1) ((H.level ℓ).preSmoother u) ≤ H.levelEnergyNorm (ℓ + 1) u)
    (hpost : ∀ ℓ (u : V (ℓ + 1)),
      H.levelEnergyNorm (ℓ + 1) ((H.level ℓ).postSmoother u) ≤ H.levelEnergyNorm (ℓ + 1) u) :
    (∀ ℓ (u : V ℓ),
      H.levelEnergyNorm ℓ (H.cycleErrorOp 2 ν₁ ν₂ ℓ u) ≤
        wCycleFixedPoint 1 ρ_TG * H.levelEnergyNorm ℓ u) ∧ wCycleFixedPoint 1 ρ_TG ≤ 1 / 2 := by
  let δ : ℕ → ℝ := Nat.rec 0 (fun _ d ↦ ρ_TG + d ^ 2)
  have hδ_nonneg : ∀ ℓ, 0 ≤ δ ℓ := fun ℓ ↦ by
    induction ℓ with
    | zero => exact le_refl 0
    | succ k _ => change 0 ≤ ρ_TG + δ k ^ 2; linarith [sq_nonneg (δ k)]
  have hδ_bound : ∀ ℓ, δ ℓ ≤ wCycleFixedPoint 1 ρ_TG :=
    wCycle_recurrence_le zero_lt_one hρ_nonneg (by linarith) rfl hδ_nonneg
      (fun ℓ ↦ by change ρ_TG + δ ℓ ^ 2 ≤ ρ_TG + 1 * δ ℓ ^ 2; linarith)
  have hlevel : ∀ ℓ (u : V ℓ),
      H.levelEnergyNorm ℓ (H.cycleErrorOp 2 ν₁ ν₂ ℓ u) ≤ δ ℓ * H.levelEnergyNorm ℓ u := fun ℓ ↦ by
    induction ℓ with
    | zero =>
      intro u; rw [H.cycleErrorOp_zero, MultigridHierarchy.levelEnergyNorm_def]
      change Real.sqrt ⟪H.levelOp 0 0, 0⟫_ℝ ≤ 0 * _; simp
    | succ k ih =>
      intro u
      let w : V (k + 1) := ((H.level k).preSmoother ^ ν₁) u
      let vc : V k := ((H.level k).coarseInv ∘L (H.level k).restriction ∘L (H.level k).fineOp) w
      let rem : V (k + 1) := ((H.level k).postSmoother ^ ν₂)
        ((H.level k).prolongation (((H.cycleErrorOp 2 ν₁ ν₂ k) ^ 2) vc))
      have hpre_pow : H.levelEnergyNorm (k + 1) w ≤ H.levelEnergyNorm (k + 1) u := by
        simpa [one_pow, one_mul] using levelEnergyNorm_pow_le H (k + 1) zero_le_one
          (fun x ↦ by simpa [one_mul] using hpre k x) ν₁ u
      have hpost_pow : H.levelEnergyNorm (k + 1) rem ≤
          H.levelEnergyNorm (k + 1)
            ((H.level k).prolongation (((H.cycleErrorOp 2 ν₁ ν₂ k) ^ 2) vc)) := by
        simpa [one_pow, one_mul] using levelEnergyNorm_pow_le H (k + 1) zero_le_one
          (fun y ↦ by simpa [one_mul] using hpost k y) ν₂ _
      have h2 : H.levelEnergyNorm (k + 1) rem ≤ δ k ^ 2 * H.levelEnergyNorm (k + 1) u := by
        calc H.levelEnergyNorm (k + 1) rem
            ≤ H.levelEnergyNorm k (((H.cycleErrorOp 2 ν₁ ν₂ k) ^ 2) vc) := by
              rw [← H.energyNorm_prolongation k]; exact hpost_pow
          _ ≤ δ k ^ 2 * H.levelEnergyNorm k vc := levelEnergyNorm_pow_le H k (hδ_nonneg k) ih 2 vc
          _ ≤ δ k ^ 2 * H.levelEnergyNorm (k + 1) w :=
              mul_le_mul_of_nonneg_left (H.energyNorm_coarseProjection_le k w) (sq_nonneg _)
          _ ≤ δ k ^ 2 * H.levelEnergyNorm (k + 1) u :=
              mul_le_mul_of_nonneg_left hpre_pow (sq_nonneg _)
      rw [H.cycleErrorOp_succ_eq_twoGrid_add 2 ν₁ ν₂ k, add_apply]
      have htri := (H.level k).energyNorm_add_le ((H.level k).errorOp ν₁ ν₂ u) rem
      rw [← H.levelEnergyNorm_succ_eq k, ← H.levelEnergyNorm_succ_eq k,
        ← H.levelEnergyNorm_succ_eq k] at htri
      calc H.levelEnergyNorm (k + 1) ((H.level k).errorOp ν₁ ν₂ u + rem)
          ≤ ρ_TG * H.levelEnergyNorm (k + 1) u + δ k ^ 2 * H.levelEnergyNorm (k + 1) u :=
            htri.trans (add_le_add (hTG k u) h2)
        _ = δ (k + 1) * H.levelEnergyNorm (k + 1) u := by change _ = (ρ_TG + δ k ^ 2) * _; ring
  refine ⟨fun ℓ u ↦ (hlevel ℓ u).trans
    (mul_le_mul_of_nonneg_right (hδ_bound ℓ) (H.levelEnergyNorm_nonneg ℓ u)), ?_⟩
  simpa using wCycleFixedPoint_le_inv_two_mul (C := 1) (ρ := ρ_TG) zero_lt_one

end WCycle

/-! ### Section 5: Concrete Non-Vacuity Witnesses -/

section Witnesses

private lemma inner_fin2 (x y : EuclideanSpace ℝ (Fin 2)) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_two, mul_comm]
private lemma inner_fin1 (x y : EuclideanSpace ℝ (Fin 1)) : ⟪x, y⟫_ℝ = x 0 * y 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
private noncomputable def diagFin2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0, 4 * x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp; ring }
private noncomputable def embedFin1ToFin2 :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![v 0, 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
private lemma diagFin2_0 (x : EuclideanSpace ℝ (Fin 2)) : diagFin2 x 0 = x 0 := rfl
private lemma diagFin2_1 (x : EuclideanSpace ℝ (Fin 2)) : diagFin2 x 1 = 4 * x 1 := rfl
private lemma embed12_0 (v : EuclideanSpace ℝ (Fin 1)) : embedFin1ToFin2 v 0 = v 0 := rfl
private lemma embed12_1 (v : EuclideanSpace ℝ (Fin 1)) : embedFin1ToFin2 v 1 = 0 := rfl
private noncomputable def embedCastSucc (ℓ : ℕ) :
    EuclideanSpace ℝ (Fin (ℓ + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (ℓ + 3)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (Fin.snoc v 0)
      map_add' := fun x y ↦ by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      map_smul' := fun c x ↦ by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp }
private lemma inner_embedCastSucc (ℓ : ℕ) (v w : EuclideanSpace ℝ (Fin (ℓ + 2))) :
    ⟪embedCastSucc ℓ v, embedCastSucc ℓ w⟫_ℝ = ⟪v, w⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp [embedCastSucc, dotProduct, Fin.sum_univ_castSucc]

/-- Concrete non-vacuity witness for `TwoGridOperator`, Hackbusch's smoothing and approximation
properties, the weak approximation property, and strict contraction on `ℝ²` (`A = diag(1, 4)`,
`P(c) = (c, 0)`, damped Richardson `ω = 1 / 4`). -/
theorem exists_twoGridOperator_hackbusch_witness :
    ∃ (V Vc : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
      (_ : CompleteSpace V) (_ : NormedAddCommGroup Vc) (_ : InnerProductSpace ℝ Vc)
      (_ : CompleteSpace Vc) (TG : TwoGridOperator V Vc) (η : ℕ → ℝ) (C_A K_A : ℝ),
      Nontrivial V ∧ Nontrivial Vc ∧ HasSmoothingProperty TG.fineOp TG.preSmoother η ∧
      HasApproximationProperty TG C_A ∧
      HasWeakApproximationProperty TG (ContinuousLinearMap.id ℝ V) K_A ∧
      ∃ ν : ℕ, ‖TG.errorOp ν 0‖ < 1 := by
  have hA_sa : IsSelfAdjoint diagFin2 := by
    change diagFin2.adjoint = diagFin2
    refine ContinuousLinearMap.ext (fun y ↦ ext_inner_left ℝ (fun x ↦ ?_))
    rw [ContinuousLinearMap.adjoint_inner_right, inner_fin2, inner_fin2, diagFin2_0, diagFin2_1,
      diagFin2_0, diagFin2_1]; ring
  have hA_coerc : ∃ α : ℝ, 0 < α ∧
      ∀ x : EuclideanSpace ℝ (Fin 2), α * ‖x‖ ^ 2 ≤ ⟪diagFin2 x, x⟫_ℝ :=
    ⟨1, zero_lt_one, fun x ↦ by
      rw [one_mul, ← real_inner_self_eq_norm_sq, inner_fin2, inner_fin2, diagFin2_0, diagFin2_1]
      nlinarith [sq_nonneg (x 1)]⟩
  have hP_below : ∃ c : ℝ, 0 < c ∧
      ∀ v : EuclideanSpace ℝ (Fin 1), c * ‖v‖ ≤ ‖embedFin1ToFin2 v‖ :=
    ⟨1, zero_lt_one, fun v ↦ by
      rw [one_mul]
      have hsq : ‖v‖ ^ 2 = ‖embedFin1ToFin2 v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_fin1, inner_fin2,
          embed12_0, embed12_1]; ring
      nlinarith [norm_nonneg v, norm_nonneg (embedFin1ToFin2 v)]⟩
  let S := richardsonSmoother diagFin2 (1 / 4)
  let TG : TwoGridOperator (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)) :=
    { fineOp := diagFin2, prolongation := embedFin1ToFin2, preSmoother := S, postSmoother := S,
      isSelfAdjoint_fineOp := hA_sa, coercive_fineOp := hA_coerc,
      boundedBelow_prolongation := hP_below }
  have hAnorm_le : ‖diagFin2‖ ≤ 4 :=
    ContinuousLinearMap.opNorm_le_bound diagFin2 (by norm_num) (fun x ↦ by
      have hsq : ‖diagFin2 x‖ ^ 2 ≤ (4 * ‖x‖) ^ 2 := by
        rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_fin2,
          inner_fin2, diagFin2_0, diagFin2_1]; nlinarith [sq_nonneg (x 0)]
      nlinarith [norm_nonneg (diagFin2 x), norm_nonneg x])
  have hAne : diagFin2 ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun f : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      f (WithLp.toLp 2 ![0, 1]) 1) h0
    simp [diagFin2] at hval
  have hsmooth := richardsonSmoother_hasSmoothingProperty hA_sa TG.energyNormSq_nonneg hAne
    (ω := 1 / 4) (by norm_num) (by linarith)
  have hfineInv_apply : ∀ x : EuclideanSpace ℝ (Fin 2),
      TG.fineInv x = WithLp.toLp 2 ![x 0, (1 / 4) * x 1] := fun x ↦ by
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x 0, (1 / 4) * x 1]
    have hAy : TG.fineOp y = x := by ext i; fin_cases i <;> simp [TG, diagFin2, y]
    calc TG.fineInv x = TG.fineInv (TG.fineOp y) := by rw [hAy]
      _ = y := DFunLike.congr_fun TG.fineInv_comp_fineOp y
  have hR_apply : ∀ x : EuclideanSpace ℝ (Fin 2), TG.restriction x = WithLp.toLp 2 ![x 0] := by
    intro x; refine ext_inner_right ℝ (fun v ↦ ?_)
    rw [TwoGridOperator.restriction_def, ContinuousLinearMap.adjoint_inner_left, inner_fin2,
      inner_fin1]; simp [TG, embed12_0, embed12_1]
  have hAc_eq : TG.coarseOp = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    ext v i; fin_cases i
    rw [TwoGridOperator.coarseOp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hR_apply]
    simp [TG, diagFin2_0, embed12_0]
  have hAcInv_eq : TG.coarseInv = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    calc TG.coarseInv = TG.coarseInv ∘L TG.coarseOp := by rw [hAc_eq, ContinuousLinearMap.comp_id]
      _ = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := TG.coarseInv_comp_coarseOp
  have hdiff_le : ‖TG.fineInv - TG.prolongation ∘L TG.coarseInv ∘L TG.restriction‖ ≤ 1 / 4 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun x ↦ ?_)
    have hval : (TG.fineInv - TG.prolongation ∘L TG.coarseInv ∘L TG.restriction) x =
        WithLp.toLp 2 ![0, (1 / 4) * x 1] := by
      ext i; rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        hfineInv_apply, hR_apply, hAcInv_eq]; fin_cases i <;> simp [TG, embed12_0, embed12_1]
    rw [hval]
    have hsq : ‖(WithLp.toLp 2 ![0, (1 / 4) * x 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤
        ((1 / 4 : ℝ) * ‖x‖) ^ 2 := by
      rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_fin2,
        inner_fin2]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (x 0)]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![0, (1 / 4) * x 1] : EuclideanSpace ℝ (Fin 2)),
      norm_nonneg x]
  have happrox : HasApproximationProperty TG 1 :=
    ⟨by norm_num, (mul_le_mul hdiff_le hAnorm_le (norm_nonneg _) (by norm_num)).trans (by norm_num)⟩
  have hwap : HasWeakApproximationProperty TG
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) (1 / 4) := by
    refine ⟨by norm_num, fun v ↦ ⟨WithLp.toLp 2 ![v 0], ?_⟩⟩
    rw [ContinuousLinearMap.id_apply, TwoGridOperator.energyNormSq_def,
      TwoGridOperator.energyInner_def, inner_fin2, inner_fin2]
    simp only [TG, PiLp.sub_apply, embed12_0, embed12_1, diagFin2_0, diagFin2_1,
      Matrix.cons_val_zero]
    nlinarith [sq_nonneg (v 0)]
  obtain ⟨ν₀, hν₀⟩ := hackbusch_twoGrid_contraction_eventually_lt_one TG hsmooth happrox
  exact ⟨EuclideanSpace ℝ (Fin 2), EuclideanSpace ℝ (Fin 1), inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, TG, _, 1, 1 / 4, inferInstance,
    inferInstance, hsmooth, happrox, hwap, ν₀, hν₀ ν₀ (le_refl ν₀)⟩

/-- Concrete non-vacuity witness for `MultigridHierarchy` and `wCycle_uniform_contraction` on
`V ℓ = EuclideanSpace ℝ (Fin (ℓ + 2))` starting at `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_multigridHierarchy_wCycle_witness :
    ∃ (V : ℕ → Type) (_ : ∀ ℓ, NormedAddCommGroup (V ℓ))
      (_ : ∀ ℓ, InnerProductSpace ℝ (V ℓ)) (_ : ∀ ℓ, CompleteSpace (V ℓ))
      (H : MultigridHierarchy V) (ρ_TG : ℝ), (∀ ℓ, Nontrivial (V ℓ)) ∧
      0 ≤ ρ_TG ∧ 4 * ρ_TG ≤ 1 ∧
      (∀ ℓ u, H.levelEnergyNorm (ℓ + 1) ((H.level ℓ).errorOp 1 1 u) ≤
        ρ_TG * H.levelEnergyNorm (ℓ + 1) u) ∧
      (∀ ℓ u, H.levelEnergyNorm ℓ (H.cycleErrorOp 2 1 1 ℓ u) ≤
        wCycleFixedPoint 1 ρ_TG * H.levelEnergyNorm ℓ u) ∧ wCycleFixedPoint 1 ρ_TG ≤ 1 / 2 := by
  let V : ℕ → Type := fun ℓ ↦ EuclideanSpace ℝ (Fin (ℓ + 2))
  have hP_isom : ∀ (ℓ : ℕ) (v : V ℓ), ‖embedCastSucc ℓ v‖ = ‖v‖ := fun ℓ v ↦ by
    have hsq : ‖embedCastSucc ℓ v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      exact inner_embedCastSucc ℓ v v
    nlinarith [norm_nonneg (embedCastSucc ℓ v), norm_nonneg v]
  let mkLevel : ∀ ℓ : ℕ, TwoGridOperator (V (ℓ + 1)) (V ℓ) := fun ℓ ↦
    { fineOp := ContinuousLinearMap.id ℝ (V (ℓ + 1)), prolongation := embedCastSucc ℓ
      preSmoother := richardsonSmoother (ContinuousLinearMap.id ℝ (V (ℓ + 1))) (1 / 2)
      postSmoother := richardsonSmoother (ContinuousLinearMap.id ℝ (V (ℓ + 1))) (1 / 2)
      isSelfAdjoint_fineOp := by
        change (ContinuousLinearMap.id ℝ (V (ℓ + 1))).adjoint = _
        exact ContinuousLinearMap.adjoint_id
      coercive_fineOp := ⟨1, zero_lt_one, fun x ↦ by simp⟩
      boundedBelow_prolongation := ⟨1, zero_lt_one, fun v ↦ by rw [one_mul, hP_isom ℓ v]⟩ }
  have hcompat : ∀ ℓ : ℕ, (mkLevel (ℓ + 1)).coarseOp = (mkLevel ℓ).fineOp := fun ℓ ↦ by
    refine ContinuousLinearMap.ext (fun v ↦ ext_inner_right ℝ (fun w ↦ ?_))
    rw [TwoGridOperator.coarseOp_def, TwoGridOperator.restriction_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left]
    exact inner_embedCastSucc (ℓ + 1) v w
  let H : MultigridHierarchy V := { level := mkLevel, galerkin_compat := hcompat }
  have hsm : ∀ (ℓ : ℕ) (u : V (ℓ + 1)),
      richardsonSmoother (ContinuousLinearMap.id ℝ (V (ℓ + 1))) (1 / 2) u = (1 / 2 : ℝ) • u :=
    fun ℓ u ↦ by rw [richardsonSmoother_apply, ContinuousLinearMap.id_apply]; module
  have hpre : ∀ ℓ (u : V (ℓ + 1)),
      H.levelEnergyNorm (ℓ + 1) ((H.level ℓ).preSmoother u) ≤ H.levelEnergyNorm (ℓ + 1) u :=
    fun ℓ u ↦ by
      rw [H.levelEnergyNorm_succ_eq ℓ, H.levelEnergyNorm_succ_eq ℓ]
      change (H.level ℓ).energyNorm (richardsonSmoother _ (1 / 2) u) ≤ _
      rw [hsm ℓ u, TwoGridOperator.energyNorm_smul, abs_of_pos (by norm_num)]
      linarith [(H.level ℓ).energyNorm_nonneg u]
  have hTG : ∀ ℓ (u : V (ℓ + 1)),
      H.levelEnergyNorm (ℓ + 1) ((H.level ℓ).errorOp 1 1 u) ≤
        (1 / 4 : ℝ) * H.levelEnergyNorm (ℓ + 1) u := fun ℓ u ↦ by
    rw [H.levelEnergyNorm_succ_eq ℓ, H.levelEnergyNorm_succ_eq ℓ, TwoGridOperator.errorOp_def,
      pow_one, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change (H.level ℓ).energyNorm
      (richardsonSmoother _ (1 / 2)
        ((H.level ℓ).coarseGridCorrection (richardsonSmoother _ (1 / 2) u))) ≤ _
    rw [hsm ℓ, hsm ℓ, map_smul, smul_smul, TwoGridOperator.energyNorm_smul,
      abs_of_pos (by norm_num)]
    calc (1 / 2 : ℝ) * (1 / 2) * (H.level ℓ).energyNorm ((H.level ℓ).coarseGridCorrection u)
        ≤ (1 / 2) * (1 / 2) * (H.level ℓ).energyNorm u :=
          mul_le_mul_of_nonneg_left ((H.level ℓ).coarseGridCorrection_energyNorm_le u) (by norm_num)
      _ = (1 / 4) * (H.level ℓ).energyNorm u := by ring
  obtain ⟨hw_bound, hw_half⟩ := wCycle_uniform_contraction H (ν₁ := 1) (ν₂ := 1) (ρ_TG := 1 / 4)
    (by norm_num) (by norm_num) hTG hpre hpre
  exact ⟨V, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance, H, 1 / 4,
    fun _ ↦ inferInstance, by norm_num, by norm_num, hTG, hw_bound, hw_half⟩

end Witnesses

end

end NumericalAnalysis.MultigridSchwarz
