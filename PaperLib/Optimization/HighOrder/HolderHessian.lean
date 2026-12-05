module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.Morse.Linearization

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact

/-!
# Hölder-Continuous Hessians, Taylor Bounds, and Controllable-Error Moduli

Calculus and second-order Taylor approximation theory for $C^2$ functions on real Hilbert spaces
with $\nu$-Hölder continuous Hessian operators ($\nu \in [0, 1]$): integral gradient identities,
Grapiglia--Nesterov remainder bounds, the Young-inequality inexact-Lipschitz modulus, ray local
minimizer existence, compact sublevel derivative bounds, and an explicit $C^{2, 1/2}$ witness
with non-Lipschitz Hessian near the origin. All results hold under standard Lean axioms.

## Main declarations

- `Optimization.HasHolderHessianOn`, `Optimization.hasHolderHessianOn_one_iff`,
  `Optimization.exists_hasHolderHessianOn_zero_iff_bdd`.
- `Optimization.gradient_sub_eq_integral`,
  `Optimization.HasHolderHessianOn.norm_gradient_sub_hessianOperator_le`,
  `Optimization.HasHolderHessianOn.abs_sub_quadratic_le`,
  `Optimization.HasHolderHessianOn.apply_le_quadratic_add`.
- `Optimization.inexactHessianLip`,
  `Optimization.HasHolderHessianOn.norm_gradient_sub_hessianOperator_le_inexactHessianLip`.
- `Optimization.hasDerivAt_comp_ray`, `Optimization.hasDerivAt_inner_gradient_ray`,
  `Optimization.exists_ray_minimizer_of_neg_slope`,
  `Optimization.exists_ray_minimizer_of_nonpos_slope_neg_curv`,
  `Optimization.exists_sublevel_bounds_of_isCompact`,
  `Optimization.exists_hasHolderHessianOn_half_not_lipschitz`.
-/

public section

open Filter InnerProductSpace MeasureTheory Set Topology

namespace Optimization

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### Hölder-Continuous Hessian Predicate and Endpoint Characterizations -/

/-- A function `f : E → ℝ` has a `(ν, H_ν)`-Hölder continuous Hessian operator on `Ω` when
`ν ∈ [0, 1]`, `0 ≤ H_ν`, `f` is globally $C^2$, and `‖∇²f(x) - ∇²f(y)‖ ≤ H_ν * ‖x - y‖ ^ ν`. -/
def HasHolderHessianOn (ν H_ν : ℝ) (f : E → ℝ) (Ω : Set E) : Prop :=
  0 ≤ ν ∧ ν ≤ 1 ∧ 0 ≤ H_ν ∧ ContDiff ℝ 2 f ∧ ∀ ⦃x⦄, x ∈ Ω → ∀ ⦃y⦄, y ∈ Ω →
    ‖TauCeti.hessianOperator f x - TauCeti.hessianOperator f y‖ ≤ H_ν * ‖x - y‖ ^ ν

theorem hasHolderHessianOn_def :
    HasHolderHessianOn (E := E) = fun ν H_ν f Ω ↦
      0 ≤ ν ∧ ν ≤ 1 ∧ 0 ≤ H_ν ∧ ContDiff ℝ 2 f ∧ ∀ ⦃x⦄, x ∈ Ω → ∀ ⦃y⦄, y ∈ Ω →
        ‖TauCeti.hessianOperator f x - TauCeti.hessianOperator f y‖ ≤ H_ν * ‖x - y‖ ^ ν := by rfl

section HolderAPI
variable {ν H_ν : ℝ} {f : E → ℝ} {Ω : Set E}

/-- Unfolding characterization of `HasHolderHessianOn ν H_ν f Ω`. -/
theorem hasHolderHessianOn_iff :
    HasHolderHessianOn ν H_ν f Ω ↔
      0 ≤ ν ∧ ν ≤ 1 ∧ 0 ≤ H_ν ∧ ContDiff ℝ 2 f ∧ ∀ ⦃x⦄, x ∈ Ω → ∀ ⦃y⦄, y ∈ Ω →
        ‖TauCeti.hessianOperator f x - TauCeti.hessianOperator f y‖ ≤ H_ν * ‖x - y‖ ^ ν := by rfl

/-- The Hölder exponent `ν` of `HasHolderHessianOn ν H_ν f Ω` is nonnegative. -/
theorem HasHolderHessianOn.nu_nonneg (h : HasHolderHessianOn ν H_ν f Ω) : 0 ≤ ν := by exact h.1

/-- The Hölder exponent `ν` of `HasHolderHessianOn ν H_ν f Ω` is at most `1`. -/
theorem HasHolderHessianOn.nu_le_one (h : HasHolderHessianOn ν H_ν f Ω) : ν ≤ 1 := by exact h.2.1

/-- The Hölder modulus `H_ν` of `HasHolderHessianOn ν H_ν f Ω` is nonnegative. -/
theorem HasHolderHessianOn.const_nonneg (h : HasHolderHessianOn ν H_ν f Ω) : 0 ≤ H_ν := by
  exact h.2.2.1

/-- A function satisfying `HasHolderHessianOn ν H_ν f Ω` is twice continuously differentiable. -/
theorem HasHolderHessianOn.contDiff (h : HasHolderHessianOn ν H_ν f Ω) : ContDiff ℝ 2 f := by
  exact h.2.2.2.1

/-- Operator-norm Hölder bound on `TauCeti.hessianOperator f` for points `x, y ∈ Ω`. -/
theorem HasHolderHessianOn.norm_hessianOperator_sub_le (h : HasHolderHessianOn ν H_ν f Ω)
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    ‖TauCeti.hessianOperator f x - TauCeti.hessianOperator f y‖ ≤ H_ν * ‖x - y‖ ^ ν := by
  exact h.2.2.2.2 hx hy

/-- Monotonicity of `HasHolderHessianOn` in the Hölder constant `H_ν`. -/
theorem HasHolderHessianOn.mono_const {H' : ℝ} (h : HasHolderHessianOn ν H_ν f Ω)
    (hH : H_ν ≤ H') : HasHolderHessianOn ν H' f Ω :=
  ⟨h.nu_nonneg, h.nu_le_one, h.const_nonneg.trans hH, h.contDiff, fun _ hx _ hy ↦
    (h.norm_hessianOperator_sub_le hx hy).trans
      (mul_le_mul_of_nonneg_right hH (Real.rpow_nonneg (norm_nonneg _) _))⟩

/-- Antitonicity of `HasHolderHessianOn` with respect to domain inclusion `Ω' ⊆ Ω`. -/
theorem HasHolderHessianOn.mono_set {Ω' : Set E} (h : HasHolderHessianOn ν H_ν f Ω)
    (hsub : Ω' ⊆ Ω) : HasHolderHessianOn ν H_ν f Ω' :=
  ⟨h.nu_nonneg, h.nu_le_one, h.const_nonneg, h.contDiff, fun _ hx _ hy ↦
    h.norm_hessianOperator_sub_le (hsub hx) (hsub hy)⟩

end HolderAPI

/-- At `ν = 1`, `HasHolderHessianOn 1 L f Ω` coincides with `L`-Lipschitz continuity of
`TauCeti.hessianOperator f` on `Ω` for a $C^2$ function `f` with `0 ≤ L`. -/
theorem hasHolderHessianOn_one_iff {L : ℝ} {f : E → ℝ} {Ω : Set E} :
    HasHolderHessianOn 1 L f Ω ↔ 0 ≤ L ∧ ContDiff ℝ 2 f ∧ ∀ ⦃x⦄, x ∈ Ω → ∀ ⦃y⦄, y ∈ Ω →
      ‖TauCeti.hessianOperator f x - TauCeti.hessianOperator f y‖ ≤ L * ‖x - y‖ := by
  simp [hasHolderHessianOn_iff]

/-- At `ν = 0` on a nonempty set `Ω`, a $C^2$ function `f` admits some `(0, H₀)`-Hölder Hessian
constant on `Ω` if and only if its Hessian operator is uniformly bounded in norm on `Ω`. -/
theorem exists_hasHolderHessianOn_zero_iff_bdd {f : E → ℝ} {Ω : Set E}
    (hΩ : Ω.Nonempty) (hf : ContDiff ℝ 2 f) :
    (∃ H₀, HasHolderHessianOn 0 H₀ f Ω) ↔
      ∃ M ≥ 0, ∀ x ∈ Ω, ‖TauCeti.hessianOperator f x‖ ≤ M := by
  constructor
  · rintro ⟨H₀, hH₀⟩
    obtain ⟨x₀, hx₀⟩ := hΩ
    refine ⟨‖TauCeti.hessianOperator f x₀‖ + H₀, add_nonneg (norm_nonneg _) hH₀.const_nonneg, ?_⟩
    intro x hx
    have hsub := hH₀.norm_hessianOperator_sub_le hx hx₀
    rw [Real.rpow_zero, mul_one] at hsub
    linarith [norm_sub_norm_le (TauCeti.hessianOperator f x) (TauCeti.hessianOperator f x₀)]
  · rintro ⟨M, hM, hbound⟩
    refine ⟨2 * M, le_rfl, zero_le_one, by linarith, hf, fun x hx y hy ↦ ?_⟩
    rw [Real.rpow_zero, mul_one]
    linarith [norm_sub_le (TauCeti.hessianOperator f x) (TauCeti.hessianOperator f y),
      hbound x hx, hbound y hy]

/-! ### Ray Derivatives Along Affine Lines -/

omit [CompleteSpace E] in
private lemma hasDerivAt_ray (x d : E) (α : ℝ) : HasDerivAt (fun t : ℝ ↦ x + t • d) d α := by
  simpa using ((hasDerivAt_id α).smul_const d).const_add x

private lemma continuous_gradient {f : E → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (gradient f) :=
  Differentiable.continuous fun z ↦ (hf.contDiffAt (x := z)).hasFDerivAt_gradient.differentiableAt

private lemma continuous_hessian {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (TauCeti.hessianOperator f) :=
  (hf.contDiff_hessianOperator (m := 0) (by norm_num)).continuous

/-- First derivative of a $C^2$ function `f` along the ray `α ↦ x + α • d`. -/
theorem hasDerivAt_comp_ray {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x d : E) (α : ℝ) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • d)) ⟪gradient f (x + α • d), d⟫_ℝ α := by
  have hdf : DifferentiableAt ℝ f (x + α • d) :=
    (hf.differentiable (by norm_num)).differentiableAt
  rw [← toDual_apply_apply]
  exact (hasGradientAt_iff_hasFDerivAt.mp hdf.hasGradientAt).comp_hasDerivAt α
    (hasDerivAt_ray x d α)

/-- Derivative of the directional slope `α ↦ ⟪gradient f (x + α • d), d⟫_ℝ` along the ray
`α ↦ x + α • d` for a $C^2$ function `f`. -/
theorem hasDerivAt_inner_gradient_ray {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x d : E) (α : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ⟪gradient f (x + t • d), d⟫_ℝ)
      ⟪TauCeti.hessianOperator f (x + α • d) d, d⟫_ℝ α := by
  simpa using ((hf.contDiffAt (x := x + α • d)).hasDerivAt_gradient_comp
    (hasDerivAt_ray x d α)).inner ℝ (hasDerivAt_const α d)

/-! ### Grapiglia--Nesterov Taylor Bounds Along Line Segments -/

omit [CompleteSpace E] in
private lemma add_smul_sub_mem_segment {x y : E} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    x + t • (y - x) ∈ segment ℝ x y := by
  have heq : x + t • (y - x) = (1 - t) • x + t • y := by rw [sub_smul, smul_sub, one_smul]; abel
  exact heq ▸ ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩

/-- Fundamental-theorem-of-calculus integral representation of `gradient f y - gradient f x` along
the line segment from `x` to `y` for any $C^2$ function `f`. -/
theorem gradient_sub_eq_integral {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x y : E) :
    gradient f y - gradient f x =
      ∫ t in (0 : ℝ)..1, TauCeti.hessianOperator f (x + t • (y - x)) (y - x) := by
  have hint : Continuous (fun t : ℝ ↦ TauCeti.hessianOperator f (x + t • (y - x)) (y - x)) :=
    ((continuous_hessian hf).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  simpa [add_sub_cancel] using (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ (hf.contDiffAt (x := x + t • (y - x))).hasDerivAt_gradient_comp
      (hasDerivAt_ray x (y - x) t)) (hint.intervalIntegrable 0 1)).symm

@[inherit_doc gradient_sub_eq_integral]
theorem HasHolderHessianOn.gradient_sub_eq_integral {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x y : E) :
    gradient f y - gradient f x =
      ∫ t in (0 : ℝ)..1, TauCeti.hessianOperator f (x + t • (y - x)) (y - x) :=
  _root_.Optimization.gradient_sub_eq_integral hf x y

section TaylorBounds
variable {ν H_ν : ℝ} {f : E → ℝ} {Ω : Set E}

/-- First-order gradient-linearization error bound along `segment ℝ x y ⊆ Ω` under
`(ν, H_ν)`-Hölder continuity of the Hessian operator. -/
theorem HasHolderHessianOn.norm_gradient_sub_hessianOperator_le_of_segment
    (h : HasHolderHessianOn ν H_ν f Ω) {x y : E} (hseg : segment ℝ x y ⊆ Ω) :
    ‖gradient f y - gradient f x - TauCeti.hessianOperator f x (y - x)‖ ≤
      H_ν * ‖y - x‖ ^ (1 + ν) / (1 + ν) := by
  have hint₁ : IntervalIntegrable
      (fun t : ℝ ↦ TauCeti.hessianOperator f (x + t • (y - x)) (y - x)) volume 0 1 :=
    (((continuous_hessian h.contDiff).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
      continuous_const).intervalIntegrable 0 1
  have hrepr : gradient f y - gradient f x - TauCeti.hessianOperator f x (y - x) =
      ∫ t in (0 : ℝ)..1,
        (TauCeti.hessianOperator f (x + t • (y - x)) - TauCeti.hessianOperator f x) (y - x) := by
    rw [gradient_sub_eq_integral h.contDiff x y,
      show TauCeti.hessianOperator f x (y - x) =
        ∫ _ in (0 : ℝ)..1, TauCeti.hessianOperator f x (y - x) by
        simp [intervalIntegral.integral_const],
      ← intervalIntegral.integral_sub hint₁ (continuous_const.intervalIntegrable 0 1)]; rfl
  rw [hrepr]
  have hν_pos : 0 < 1 + ν := by linarith [h.nu_nonneg]
  have hg_int : IntervalIntegrable (fun t : ℝ ↦ H_ν * ‖y - x‖ ^ (1 + ν) * t ^ ν) volume 0 1 :=
    (continuousOn_const.mul
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr h.nu_nonneg)).intervalIntegrable
  have hbound : ∀ t ∈ Ioc (0 : ℝ) 1,
      ‖(TauCeti.hessianOperator f (x + t • (y - x)) - TauCeti.hessianOperator f x) (y - x)‖ ≤
        H_ν * ‖y - x‖ ^ (1 + ν) * t ^ ν := by
    intro t ht
    have hxtΩ : x + t • (y - x) ∈ Ω := hseg (add_smul_sub_mem_segment ⟨ht.1.le, ht.2⟩)
    calc
      ‖(TauCeti.hessianOperator f (x + t • (y - x)) - TauCeti.hessianOperator f x) (y - x)‖
        ≤ (H_ν * ‖x + t • (y - x) - x‖ ^ ν) * ‖y - x‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
            (h.norm_hessianOperator_sub_le hxtΩ (hseg (left_mem_segment ℝ x y))) (norm_nonneg _))
      _ = H_ν * ‖y - x‖ ^ (1 + ν) * t ^ ν := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le,
            Real.mul_rpow ht.1.le (norm_nonneg _),
            show H_ν * (t ^ ν * ‖y - x‖ ^ ν) * ‖y - x‖ = H_ν * (‖y - x‖ * ‖y - x‖ ^ ν) * t ^ ν
              by ring, ← Real.rpow_one_add' (norm_nonneg _) hν_pos.ne']
  exact (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall hbound) hg_int).trans_eq (by
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith [h.nu_nonneg] : -1 < ν)), Real.one_rpow,
        Real.zero_rpow (by linarith [h.nu_nonneg] : ν + 1 ≠ 0), sub_zero, add_comm ν 1,
        mul_one_div])

/-- First-order gradient-linearization error bound on a convex domain `Ω` under
`(ν, H_ν)`-Hölder continuity of the Hessian operator. -/
theorem HasHolderHessianOn.norm_gradient_sub_hessianOperator_le
    (h : HasHolderHessianOn ν H_ν f Ω) (hΩ : Convex ℝ Ω) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    ‖gradient f y - gradient f x - TauCeti.hessianOperator f x (y - x)‖ ≤
      H_ν * ‖y - x‖ ^ (1 + ν) / (1 + ν) :=
  h.norm_gradient_sub_hessianOperator_le_of_segment (hΩ.segment_subset hx hy)

/-- Second-order Taylor remainder bound along `segment ℝ x y ⊆ Ω` under `(ν, H_ν)`-Hölder
continuity of the Hessian operator. -/
theorem HasHolderHessianOn.abs_sub_quadratic_le_of_segment
    (h : HasHolderHessianOn ν H_ν f Ω) {x y : E} (hseg : segment ℝ x y ⊆ Ω) :
    |f y - f x - ⟪gradient f x, y - x⟫_ℝ -
        (1 / 2) * ⟪TauCeti.hessianOperator f x (y - x), y - x⟫_ℝ| ≤
      H_ν * ‖y - x‖ ^ (2 + ν) / ((1 + ν) * (2 + ν)) := by
  have hint_f : IntervalIntegrable
      (fun t : ℝ ↦ ⟪gradient f (x + t • (y - x)), y - x⟫_ℝ) volume 0 1 :=
    (((continuous_gradient h.contDiff).comp
      (continuous_const.add (continuous_id.smul continuous_const))).inner
      continuous_const).intervalIntegrable 0 1
  have hftc_f : f y - f x = ∫ t in (0 : ℝ)..1, ⟪gradient f (x + t • (y - x)), y - x⟫_ℝ := by
    simpa [add_sub_cancel] using (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_comp_ray h.contDiff x (y - x) t) hint_f).symm
  set q := ⟪TauCeti.hessianOperator f x (y - x), y - x⟫_ℝ
  have hq_cont : Continuous (fun t : ℝ ↦ t * q) := continuous_id.mul continuous_const
  have hint_lin : IntervalIntegrable (fun t : ℝ ↦ ⟪gradient f x, y - x⟫_ℝ + t * q) volume 0 1 :=
    (continuous_const.add hq_cont).intervalIntegrable 0 1
  have hftc_lin : ⟪gradient f x, y - x⟫_ℝ + (1 / 2) * q =
      ∫ t in (0 : ℝ)..1, (⟪gradient f x, y - x⟫_ℝ + t * q) := by
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 1)
      (hq_cont.intervalIntegrable 0 1), intervalIntegral.integral_const,
      intervalIntegral.integral_mul_const, integral_id]; ring
  have hrepr : f y - f x - ⟪gradient f x, y - x⟫_ℝ - (1 / 2) * q =
      ∫ t in (0 : ℝ)..1, ⟪gradient f (x + t • (y - x)) - gradient f x -
        TauCeti.hessianOperator f x (t • (y - x)), y - x⟫_ℝ := by
    rw [show f y - f x - ⟪gradient f x, y - x⟫_ℝ - (1 / 2) * q =
        (f y - f x) - (⟪gradient f x, y - x⟫_ℝ + (1 / 2) * q) by ring,
      hftc_f, hftc_lin, ← intervalIntegral.integral_sub hint_f hint_lin]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [q, map_smul, inner_sub_left, real_inner_smul_left]; ring
  rw [hrepr, ← Real.norm_eq_abs]
  have h1ν : 0 < 1 + ν := by linarith [h.nu_nonneg]
  have hg_int : IntervalIntegrable
      (fun t : ℝ ↦ (H_ν * ‖y - x‖ ^ (2 + ν) / (1 + ν)) * t ^ (1 + ν)) volume 0 1 :=
    (continuousOn_const.mul
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr h1ν.le)).intervalIntegrable
  have hbound : ∀ t ∈ Ioc (0 : ℝ) 1,
      ‖⟪gradient f (x + t • (y - x)) - gradient f x -
          TauCeti.hessianOperator f x (t • (y - x)), y - x⟫_ℝ‖ ≤
        (H_ν * ‖y - x‖ ^ (2 + ν) / (1 + ν)) * t ^ (1 + ν) := by
    intro t ht
    have hgrad_le := h.norm_gradient_sub_hessianOperator_le_of_segment
      (((convex_segment x y).segment_subset (left_mem_segment ℝ x y)
        (add_smul_sub_mem_segment ⟨ht.1.le, ht.2⟩)).trans hseg)
    rw [add_sub_cancel_left] at hgrad_le
    rw [Real.norm_eq_abs]
    calc
      |⟪gradient f (x + t • (y - x)) - gradient f x -
          TauCeti.hessianOperator f x (t • (y - x)), y - x⟫_ℝ|
        ≤ (H_ν * ‖t • (y - x)‖ ^ (1 + ν) / (1 + ν)) * ‖y - x‖ :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right hgrad_le (norm_nonneg _))
      _ = (H_ν * ‖y - x‖ ^ (2 + ν) / (1 + ν)) * t ^ (1 + ν) := by
          rw [norm_smul, Real.norm_of_nonneg ht.1.le, Real.mul_rpow ht.1.le (norm_nonneg _),
            show (H_ν * (t ^ (1 + ν) * ‖y - x‖ ^ (1 + ν)) / (1 + ν)) * ‖y - x‖ =
              (H_ν * (‖y - x‖ * ‖y - x‖ ^ (1 + ν)) / (1 + ν)) * t ^ (1 + ν) by ring,
            show (2 : ℝ) + ν = 1 + (1 + ν) by ring,
            Real.rpow_one_add' (norm_nonneg _) (by linarith : 1 + (1 + ν) ≠ 0)]
  exact (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall hbound) hg_int).trans_eq (by
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith [h.nu_nonneg] : -1 < 1 + ν)), Real.one_rpow,
        Real.zero_rpow (by linarith [h.nu_nonneg] : (1 + ν) + 1 ≠ 0), sub_zero,
        show (1 + ν) + 1 = 2 + ν by ring, div_mul_div_comm, mul_one])

/-- Second-order Taylor remainder bound on a convex domain `Ω` under `(ν, H_ν)`-Hölder continuity
of the Hessian operator. -/
theorem HasHolderHessianOn.abs_sub_quadratic_le
    (h : HasHolderHessianOn ν H_ν f Ω) (hΩ : Convex ℝ Ω) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    |f y - f x - ⟪gradient f x, y - x⟫_ℝ -
        (1 / 2) * ⟪TauCeti.hessianOperator f x (y - x), y - x⟫_ℝ| ≤
      H_ν * ‖y - x‖ ^ (2 + ν) / ((1 + ν) * (2 + ν)) :=
  h.abs_sub_quadratic_le_of_segment (hΩ.segment_subset hx hy)

/-- Upper Taylor majorization of `f y` along `segment ℝ x y ⊆ Ω` under `(ν, H_ν)`-Hölder
continuity of the Hessian operator. -/
theorem HasHolderHessianOn.apply_le_quadratic_add_of_segment
    (h : HasHolderHessianOn ν H_ν f Ω) {x y : E} (hseg : segment ℝ x y ⊆ Ω) :
    f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ +
      (1 / 2) * ⟪TauCeti.hessianOperator f x (y - x), y - x⟫_ℝ +
      H_ν * ‖y - x‖ ^ (2 + ν) / ((1 + ν) * (2 + ν)) := by
  linarith [(abs_le.mp (h.abs_sub_quadratic_le_of_segment hseg)).2]

/-- Upper Taylor majorization of `f y` on a convex domain `Ω` under `(ν, H_ν)`-Hölder continuity
of the Hessian operator. -/
theorem HasHolderHessianOn.apply_le_quadratic_add
    (h : HasHolderHessianOn ν H_ν f Ω) (hΩ : Convex ℝ Ω) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ +
      (1 / 2) * ⟪TauCeti.hessianOperator f x (y - x), y - x⟫_ℝ +
      H_ν * ‖y - x‖ ^ (2 + ν) / ((1 + ν) * (2 + ν)) :=
  h.apply_le_quadratic_add_of_segment (hΩ.segment_subset hx hy)

end TaylorBounds

/-! ### Controllable-Error Inexact Hessian Lipschitz Modulus -/

/-- Effective Lipschitz-Hessian modulus turning a `(ν, H_ν)`-Hölder gradient-linearization error
into a quadratic remainder plus controllable additive tolerance `δ > 0`. -/
noncomputable def inexactHessianLip (ν H_ν δ : ℝ) : ℝ :=
  ((1 - ν) / (2 * δ * (1 + ν))) ^ ((1 - ν) / (1 + ν)) * H_ν ^ (2 / (1 + ν))

theorem inexactHessianLip_def :
    inexactHessianLip = fun ν H_ν δ ↦
      ((1 - ν) / (2 * δ * (1 + ν))) ^ ((1 - ν) / (1 + ν)) * H_ν ^ (2 / (1 + ν)) := by rfl

@[simp, grind =]
theorem inexactHessianLip_apply (ν H_ν δ : ℝ) :
    inexactHessianLip ν H_ν δ =
      ((1 - ν) / (2 * δ * (1 + ν))) ^ ((1 - ν) / (1 + ν)) * H_ν ^ (2 / (1 + ν)) := by rfl

/-- Nonnegativity of `inexactHessianLip ν H_ν δ` for `ν ∈ [0, 1]`, `0 ≤ H_ν`, and `0 < δ`. -/
theorem inexactHessianLip_nonneg {ν H_ν δ : ℝ}
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hH : 0 ≤ H_ν) (hδ : 0 < δ) :
    0 ≤ inexactHessianLip ν H_ν δ := by
  rw [inexactHessianLip_apply]
  exact mul_nonneg (Real.rpow_nonneg (div_nonneg (sub_nonneg.mpr hν₁) (by positivity)) _)
    (Real.rpow_nonneg hH _)

/-- At `ν = 1`, `inexactHessianLip 1 H_ν δ` equals `H_ν` independently of `δ`. -/
theorem inexactHessianLip_one {H_ν δ : ℝ} (hH : 0 ≤ H_ν) : inexactHessianLip 1 H_ν δ = H_ν := by
  rw [inexactHessianLip_apply, sub_self, zero_div, zero_div, Real.rpow_zero, one_mul,
    show (2 : ℝ) / (1 + 1) = 1 by norm_num]
  rcases eq_or_lt_of_le hH with rfl | hH_pos
  · simp
  · rw [Real.rpow_def_of_pos hH_pos, mul_one, Real.exp_log hH_pos]

/-- Controllable-error quadratic bound on the gradient-linearization remainder via weighted
arithmetic-geometric mean / Young's inequality across `ν ∈ [0, 1]`. -/
theorem HasHolderHessianOn.norm_gradient_sub_hessianOperator_le_inexactHessianLip
    {ν H_ν : ℝ} {f : E → ℝ} {Ω : Set E} (h : HasHolderHessianOn ν H_ν f Ω)
    (hΩ : Convex ℝ Ω) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) {δ : ℝ} (hδ : 0 < δ) :
    ‖gradient f y - gradient f x - TauCeti.hessianOperator f x (y - x)‖ ≤
      (1 / 2) * inexactHessianLip ν H_ν δ * ‖y - x‖ ^ 2 + δ := by
  refine (h.norm_gradient_sub_hessianOperator_le hΩ hx hy).trans ?_
  set t := ‖y - x‖
  have ht : 0 ≤ t := norm_nonneg _
  have hν₀ := h.nu_nonneg; have hν₁ := h.nu_le_one; have hH := h.const_nonneg
  rcases eq_or_lt_of_le hν₁ with rfl | hν_lt
  · rw [inexactHessianLip_one hH, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two]; linarith
  · have h1sub : 0 < 1 - ν := sub_pos.mpr hν_lt
    have h1add : 0 < 1 + ν := by linarith
    set w₁ := (1 - ν) / 2; set w₂ := (1 + ν) / 2
    have hw₁ : 0 ≤ w₁ := div_nonneg h1sub.le zero_le_two
    have hw₂ : 0 ≤ w₂ := div_nonneg h1add.le zero_le_two
    set L := inexactHessianLip ν H_ν δ
    have hL : 0 ≤ L := inexactHessianLip_nonneg hν₀ hν₁ hH hδ
    set p₁ := 2 * δ / (1 - ν); set p₂ := L * t ^ 2 / (1 + ν)
    have hp₁ : 0 < p₁ := div_pos (by positivity) h1sub
    have hp₂ : 0 ≤ p₂ := div_nonneg (mul_nonneg hL (sq_nonneg t)) h1add.le
    have hw : w₁ + w₂ = 1 := by simp only [w₁, w₂]; ring
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ hp₁.le hp₂ hw
    have hrhs : w₁ * p₁ + w₂ * p₂ = (1 / 2) * L * t ^ 2 + δ := by
      simp only [w₁, w₂, p₁, p₂]; field_simp [h1sub.ne', h1add.ne']; ring
    suffices hlhs : H_ν * t ^ (1 + ν) / (1 + ν) = p₁ ^ w₁ * p₂ ^ w₂ from
      hlhs.trans_le (hamgm.trans_eq hrhs)
    set A := (1 - ν) / (2 * δ * (1 + ν))
    have hA : 0 < A := div_pos h1sub (by positivity)
    have hLw₂ : L ^ w₂ = A ^ w₁ * H_ν := by
      simp only [L, inexactHessianLip_apply]
      rw [Real.mul_rpow (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg hH _),
        ← Real.rpow_mul hA.le, ← Real.rpow_mul hH,
        show (1 - ν) / (1 + ν) * w₂ = w₁ by simp only [w₁, w₂]; field_simp [h1add.ne'],
        show 2 / (1 + ν) * w₂ = 1 by simp only [w₂]; field_simp [h1add.ne'], Real.rpow_one]
    have htw₂ : (t ^ 2) ^ w₂ = t ^ (1 + ν) := by
      rw [← Real.rpow_two, ← Real.rpow_mul ht]; congr 1; simp only [w₂]; ring
    have hp₂w₂ : p₂ ^ w₂ = L ^ w₂ * (t ^ 2) ^ w₂ * ((1 + ν)⁻¹) ^ w₂ := by
      rw [show p₂ = L * t ^ 2 * (1 + ν)⁻¹ from div_eq_mul_inv _ _,
        Real.mul_rpow (mul_nonneg hL (sq_nonneg t)) (inv_nonneg.mpr h1add.le),
        Real.mul_rpow hL (sq_nonneg t)]
    have hp₁A : p₁ ^ w₁ * A ^ w₁ * ((1 + ν)⁻¹) ^ w₂ = (1 + ν)⁻¹ := by
      rw [← Real.mul_rpow hp₁.le hA.le,
        show p₁ * A = (1 + ν)⁻¹ by simp only [p₁, A]; field_simp [h1sub.ne', hδ.ne', h1add.ne'],
        ← Real.rpow_add (inv_pos.mpr h1add), hw, Real.rpow_one]
    calc
      H_ν * t ^ (1 + ν) / (1 + ν) = (1 + ν)⁻¹ * H_ν * t ^ (1 + ν) := by ring
      _ = (p₁ ^ w₁ * A ^ w₁ * ((1 + ν)⁻¹) ^ w₂) * H_ν * t ^ (1 + ν) := by rw [hp₁A]
      _ = p₁ ^ w₁ * p₂ ^ w₂ := by rw [hp₂w₂, hLw₂, htw₂]; ring

/-! ### Interior Ray Minimizers on `[0, T]` and Compact Sublevel Bounds -/

private lemma eventually_lt_of_hasDerivAt_neg {g : ℝ → ℝ} {a g' : ℝ}
    (hg : HasDerivAt g g' a) (hg' : g' < 0) : ∀ᶠ t in 𝓝[>] a, g t < g a := by
  have hslope : Tendsto (slope g a) (𝓝[>] a) (𝓝 g') :=
    (hasDerivAt_iff_tendsto_slope.mp hg).mono_left
      (nhdsWithin_mono a fun t (ht : a < t) ↦ ht.ne')
  filter_upwards [hslope.eventually (Iio_mem_nhds hg'), self_mem_nhdsWithin] with t hlt
    (ht : a < t)
  rw [slope_def_field] at hlt
  linarith [((div_neg_iff.mp hlt).resolve_left
    (not_and_of_not_right _ (not_lt.mpr (sub_pos.mpr ht).le))).1]

private lemma lt_of_deriv_neg_on_Ioo {φ φ' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hneg : ∀ c ∈ Ioo a b, φ' c < 0) : φ b < φ a := by
  have hcont : Continuous φ := Differentiable.continuous fun t ↦ (hφ t).differentiableAt
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hab hcont.continuousOn fun t _ ↦ hφ t
  have hdiv : (φ b - φ a) / (b - a) < 0 := hc_eq ▸ hneg c hc
  linarith [((div_neg_iff.mp hdiv).resolve_left
    (not_and_of_not_right _ (not_lt.mpr (sub_pos.mpr hab).le))).1]

private lemma exists_ray_minimizer_of_exists_lt {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x d : E}
    {T : ℝ} (hT : 0 < T) (hfT : f x < f (x + T • d))
    (hex : ∃ t₁ ∈ Ioo 0 T, f (x + t₁ • d) < f x) :
    ∃ α ∈ Ioo 0 T, f (x + α • d) < f x ∧
      ⟪gradient f (x + α • d), d⟫_ℝ = 0 ∧
      0 ≤ ⟪TauCeti.hessianOperator f (x + α • d) d, d⟫_ℝ := by
  let φ : ℝ → ℝ := fun α ↦ f (x + α • d)
  let φ' : ℝ → ℝ := fun α ↦ ⟪gradient f (x + α • d), d⟫_ℝ
  let φ'' : ℝ → ℝ := fun α ↦ ⟪TauCeti.hessianOperator f (x + α • d) d, d⟫_ℝ
  have hφ : ∀ α, HasDerivAt φ (φ' α) α := hasDerivAt_comp_ray hf x d
  have hφ' : ∀ α, HasDerivAt φ' (φ'' α) α := hasDerivAt_inner_gradient_ray hf x d
  have hcont : Continuous φ := Differentiable.continuous fun t ↦ (hφ t).differentiableAt
  obtain ⟨α, hαIcc, hmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hT.le⟩ hcont.continuousOn
  obtain ⟨t₁, ht₁, hlt₁⟩ := hex
  have hφ0 : φ 0 = f x := by simp [φ]
  have hlt0 : φ α < φ 0 := (hmin (Ioo_subset_Icc_self ht₁)).trans_lt (hφ0.symm ▸ hlt₁)
  have hne0 : α ≠ 0 := by rintro rfl; exact lt_irrefl _ hlt0
  have hneT : α ≠ T := by rintro rfl; exact lt_irrefl _ (hlt0.trans (by simpa [φ] using hfT))
  have hαIoo : α ∈ Ioo 0 T := ⟨lt_of_le_of_ne hαIcc.1 hne0.symm, lt_of_le_of_ne hαIcc.2 hneT⟩
  have hloc : IsLocalMin φ α := hmin.isLocalMin (Icc_mem_nhds hαIoo.1 hαIoo.2)
  have hd0 : φ' α = 0 := hloc.hasDerivAt_eq_zero (hφ α)
  refine ⟨α, hαIoo, hφ0 ▸ hlt0, hd0, ?_⟩
  by_contra hneg
  push Not at hneg
  have hev1 : ∀ᶠ s in 𝓝[>] α, φ' s < 0 := hd0 ▸ eventually_lt_of_hasDerivAt_neg (hφ' α) hneg
  obtain ⟨u, hu_gt : α < u, hu_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hev1.and (hloc.filter_mono nhdsWithin_le_nhds))
  have hs_mem : (α + u) / 2 ∈ Ioo α u := ⟨by linarith, by linarith⟩
  have hlt_s := lt_of_deriv_neg_on_Ioo hs_mem.1 hφ fun c hc ↦
    (hu_sub ⟨hc.1, hc.2.trans hs_mem.2⟩).1
  linarith [(hu_sub hs_mem).2]

/-- If a $C^2$ function `f` has strictly negative directional slope at `x` along `d` yet takes a
strictly larger value at `x + T • d` (`0 < T`), then `(0, T)` contains an interior point `α` with
strictly lower objective value, zero directional slope, and nonnegative directional curvature. -/
theorem exists_ray_minimizer_of_neg_slope {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x d : E}
    {T : ℝ} (hT : 0 < T) (hfT : f x < f (x + T • d)) (hg : ⟪gradient f x, d⟫_ℝ < 0) :
    ∃ α ∈ Ioo 0 T, f (x + α • d) < f x ∧
      ⟪gradient f (x + α • d), d⟫_ℝ = 0 ∧
      0 ≤ ⟪TauCeti.hessianOperator f (x + α • d) d, d⟫_ℝ := by
  have hd0 : HasDerivAt (fun α : ℝ ↦ f (x + α • d)) ⟪gradient f x, d⟫_ℝ 0 := by
    simpa using hasDerivAt_comp_ray hf x d 0
  obtain ⟨t₁, ht₁, hlt₁⟩ := ((eventually_of_mem (Ioo_mem_nhdsGT hT) fun _ h ↦ h).and
    (eventually_lt_of_hasDerivAt_neg hd0 hg)).exists
  exact exists_ray_minimizer_of_exists_lt hf hT hfT ⟨t₁, ht₁, by simpa using hlt₁⟩

/-- If a $C^2$ function `f` has nonpositive directional slope and strictly negative directional
curvature at `x` along `d`, yet `f x < f (x + T • d)` (`0 < T`), then `(0, T)` contains `α`
with strictly lower objective value, zero slope, and nonnegative directional curvature. -/
theorem exists_ray_minimizer_of_nonpos_slope_neg_curv {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {x d : E} {T : ℝ} (hT : 0 < T) (hfT : f x < f (x + T • d))
    (hg : ⟪gradient f x, d⟫_ℝ ≤ 0) (hH : ⟪TauCeti.hessianOperator f x d, d⟫_ℝ < 0) :
    ∃ α ∈ Ioo 0 T, f (x + α • d) < f x ∧
      ⟪gradient f (x + α • d), d⟫_ℝ = 0 ∧
      0 ≤ ⟪TauCeti.hessianOperator f (x + α • d) d, d⟫_ℝ := by
  rcases lt_or_eq_of_le hg with hg_lt | hg_eq
  · exact exists_ray_minimizer_of_neg_slope hf hT hfT hg_lt
  · have hd2 : HasDerivAt (fun α : ℝ ↦ ⟪gradient f (x + α • d), d⟫_ℝ)
        ⟪TauCeti.hessianOperator f x d, d⟫_ℝ 0 := by
      simpa using hasDerivAt_inner_gradient_ray hf x d 0
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), ⟪gradient f (x + s • d), d⟫_ℝ < 0 :=
      (eventually_lt_of_hasDerivAt_neg hd2 hH).mono fun _ hs ↦ by
        rwa [zero_smul, add_zero, hg_eq] at hs
    obtain ⟨u, hu_pos : 0 < u, hu_neg⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
    set t₁ := min (u / 2) (T / 2)
    have ht₁_pos : 0 < t₁ := lt_min (half_pos hu_pos) (half_pos hT)
    have ht₁_ltT : t₁ < T := (min_le_right _ _).trans_lt (half_lt_self hT)
    have hlt₁ := lt_of_deriv_neg_on_Ioo ht₁_pos (hasDerivAt_comp_ray hf x d) fun c hc ↦
      hu_neg ⟨hc.1, hc.2.trans_le ((min_le_left _ _).trans (half_lt_self hu_pos).le)⟩
    exact exists_ray_minimizer_of_exists_lt hf hT hfT
      ⟨t₁, ⟨ht₁_pos, ht₁_ltT⟩, by simpa using hlt₁⟩

/-- On any compact sublevel set `{x : E | f x ≤ f x₀}` of a $C^2$ function `f`, `f` is bounded
below while `‖gradient f x‖` and `‖TauCeti.hessianOperator f x‖` admit positive upper bounds. -/
theorem exists_sublevel_bounds_of_isCompact {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x₀ : E}
    (hK : IsCompact {x : E | f x ≤ f x₀}) :
    ∃ (f_low U_g U_H : ℝ), 0 < U_g ∧ 0 < U_H ∧
      ∀ x : E, f x ≤ f x₀ →
        f_low ≤ f x ∧ ‖gradient f x‖ ≤ U_g ∧ ‖TauCeti.hessianOperator f x‖ ≤ U_H := by
  have hS : {x : E | f x ≤ f x₀}.Nonempty := ⟨x₀, show f x₀ ≤ f x₀ from le_rfl⟩
  obtain ⟨x_min, _, hmin⟩ := hK.exists_isMinOn hS hf.continuous.continuousOn
  obtain ⟨x_g, _, hmax_g⟩ := hK.exists_isMaxOn hS (continuous_gradient hf).norm.continuousOn
  obtain ⟨x_H, _, hmax_H⟩ := hK.exists_isMaxOn hS (continuous_hessian hf).norm.continuousOn
  exact ⟨f x_min, ‖gradient f x_g‖ + 1, ‖TauCeti.hessianOperator f x_H‖ + 1, by positivity,
    by positivity, fun x hx ↦
      ⟨hmin hx, (hmax_g hx).trans (by linarith), (hmax_H hx).trans (by linarith)⟩⟩

end Hilbert

/-! ### Nontrivial Fractional-Exponent Witness -/

section Witness

private abbrev E₁ := EuclideanSpace ℝ (Fin 1)

private noncomputable def ψ₀ (t : ℝ) : ℝ := (4 / 15 : ℝ) * |t| ^ ((5 : ℝ) / 2)

private noncomputable def ψ₁ (t : ℝ) : ℝ := (2 / 3 : ℝ) * t * |t| ^ ((1 : ℝ) / 2)

private noncomputable def ψ₂ (t : ℝ) : ℝ := |t| ^ ((1 : ℝ) / 2)

private lemma tendsto_zero_nhdsNE {g : ℝ → ℝ} (hg : Continuous g) (h0 : g 0 = 0) :
    Tendsto g (𝓝[≠] 0) (𝓝 0) := by
  simpa [h0] using (hg.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

private lemma hasDerivAt_ψ₀_pos {t : ℝ} (ht : 0 < t) : HasDerivAt ψ₀ (ψ₁ t) t := by
  have hd := (Real.hasDerivAt_rpow_const (x := t) (p := (5 : ℝ) / 2)
    (Or.inr (by norm_num))).const_mul (4 / 15 : ℝ)
  have heq : (fun s : ℝ ↦ (4 / 15 : ℝ) * s ^ ((5 : ℝ) / 2)) =ᶠ[𝓝 t] ψ₀ := by
    filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s); simp [ψ₀, abs_of_pos hs]
  have hval : (4 / 15 : ℝ) * ((5 : ℝ) / 2 * t ^ ((5 : ℝ) / 2 - 1)) = ψ₁ t := by
    rw [show (5 : ℝ) / 2 - 1 = 1 + (1 : ℝ) / 2 by norm_num,
      Real.rpow_one_add' ht.le (by norm_num)]; simp only [ψ₁, abs_of_pos ht]; ring
  exact hval ▸ hd.congr_of_eventuallyEq heq.symm

private lemma hasDerivAt_ψ₀ (t : ℝ) : HasDerivAt ψ₀ (ψ₁ t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hd := (hasDerivAt_ψ₀_pos (neg_pos.mpr ht)).comp t (hasDerivAt_id t).neg
    exact (by simp [ψ₁] : ψ₁ (-t) * (-1) = ψ₁ t) ▸
      ((by ext s; simp [ψ₀] : ψ₀ ∘ Neg.neg = ψ₀) ▸ hd)
  · rw [hasDerivAt_iff_tendsto_slope, show ψ₁ 0 = 0 by simp [ψ₁]]
    have hcont : Continuous (fun s : ℝ ↦ (4 / 15 : ℝ) * s * |s| ^ ((1 : ℝ) / 2)) :=
      (continuous_const.mul continuous_id).mul
        (continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num))
    refine (tendsto_zero_nhdsNE hcont (by simp)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    rw [slope_def_field, show ψ₀ 0 = 0 by simp [ψ₀], sub_zero, sub_zero]
    simp only [ψ₀]; rw [show ((5 : ℝ) / 2) = 1 + (1 + (1 : ℝ) / 2) by norm_num,
      Real.rpow_one_add' (y := 1 + (1 : ℝ) / 2) (abs_nonneg s) (by norm_num),
      Real.rpow_one_add' (y := (1 : ℝ) / 2) (abs_nonneg s) (by norm_num),
      show |s| * (|s| * |s| ^ ((1 : ℝ) / 2)) = (|s| * |s|) * |s| ^ ((1 : ℝ) / 2) by ring,
      abs_mul_abs_self]; field_simp [hs]
  · exact hasDerivAt_ψ₀_pos ht

private lemma hasDerivAt_ψ₁_pos {t : ℝ} (ht : 0 < t) : HasDerivAt ψ₁ (ψ₂ t) t := by
  have hd := (Real.hasDerivAt_rpow_const (x := t) (p := (3 : ℝ) / 2)
    (Or.inr (by norm_num))).const_mul (2 / 3 : ℝ)
  have heq : (fun s : ℝ ↦ (2 / 3 : ℝ) * s ^ ((3 : ℝ) / 2)) =ᶠ[𝓝 t] ψ₁ := by
    filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
    rw [ψ₁, abs_of_pos hs, show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num,
      Real.rpow_one_add' (y := (1 : ℝ) / 2) hs.le (by norm_num)]; ring
  have hval : (2 / 3 : ℝ) * ((3 : ℝ) / 2 * t ^ ((3 : ℝ) / 2 - 1)) = ψ₂ t := by
    rw [show (3 : ℝ) / 2 - 1 = (1 : ℝ) / 2 by norm_num]; simp only [ψ₂, abs_of_pos ht]; ring
  exact hval ▸ hd.congr_of_eventuallyEq heq.symm

private lemma hasDerivAt_ψ₁ (t : ℝ) : HasDerivAt ψ₁ (ψ₂ t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hd := ((hasDerivAt_ψ₁_pos (neg_pos.mpr ht)).comp t (hasDerivAt_id t).neg).neg
    exact (by simp [ψ₂] : -(ψ₂ (-t) * (-1)) = ψ₂ t) ▸
      ((by ext s; simp [ψ₁] : (fun s ↦ -ψ₁ (-s)) = ψ₁) ▸ hd)
  · rw [hasDerivAt_iff_tendsto_slope, show ψ₂ 0 = 0 by simp [ψ₂]]
    have hcont : Continuous (fun s : ℝ ↦ (2 / 3 : ℝ) * |s| ^ ((1 : ℝ) / 2)) :=
      continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num))
    refine (tendsto_zero_nhdsNE hcont (by simp)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    rw [slope_def_field, show ψ₁ 0 = 0 by simp [ψ₁], sub_zero, sub_zero]
    simp only [ψ₁]; field_simp [hs]
  · exact hasDerivAt_ψ₁_pos ht

private lemma contDiff_ψ₀ : ContDiff ℝ 2 ψ₀ := by
  have hcont2 : Continuous ψ₂ := continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num)
  have hcd1 : ContDiff ℝ 1 ψ₁ := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_ψ₁ t).differentiableAt, by simp, ?_⟩
    exact (funext fun t ↦ (hasDerivAt_ψ₁ t).deriv).symm ▸ contDiff_zero.mpr hcont2
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_ψ₀ t).differentiableAt, by simp, ?_⟩
  exact (funext fun t ↦ (hasDerivAt_ψ₀ t).deriv).symm ▸ hcd1

private lemma abs_sqrt_sub_sqrt_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |√a - √b| ≤ √(|a - b|) := by
  wlog hba : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this b a hb ha (le_of_not_ge hba)
  have hle_sqrt : √b ≤ √a := Real.sqrt_le_sqrt hba
  rw [abs_of_nonneg (sub_nonneg.mpr hle_sqrt), abs_of_nonneg (sub_nonneg.mpr hba)]
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [Real.mul_self_sqrt ha, Real.mul_self_sqrt hb,
    mul_le_mul_of_nonneg_right hle_sqrt (Real.sqrt_nonneg b)]

private lemma norm_E₁ (x : E₁) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

private lemma hessianOperator_witness_eq (x : E₁) :
    TauCeti.hessianOperator (fun y : E₁ ↦ (4 / 15 : ℝ) * |y 0| ^ ((5 : ℝ) / 2)) x =
      ψ₂ (x 0) • ContinuousLinearMap.id ℝ E₁ := by
  let f : E₁ → ℝ := fun y ↦ (4 / 15 : ℝ) * |y 0| ^ ((5 : ℝ) / 2)
  let π₀ : E₁ →L[ℝ] ℝ := EuclideanSpace.proj 0
  let e₀ : E₁ := EuclideanSpace.single 0 1
  have hgrad_eq : ∀ y : E₁, gradient f y = ψ₁ (y 0) • e₀ := fun y ↦ by
    have hfd := (hasDerivAt_ψ₀ (π₀ y)).comp_hasFDerivAt y π₀.hasFDerivAt
    refine (hasGradientAt_iff_hasFDerivAt.mpr (hfd.congr_fderiv ?_)).gradient
    ext v; simp [π₀, e₀, toDual_apply_apply, EuclideanSpace.inner_single_left]
  have hsmul : HasFDerivAt (fun y : E₁ ↦ ψ₁ (y 0) • e₀) ((ψ₂ (π₀ x) • π₀).smulRight e₀) x :=
    ((hasDerivAt_ψ₁ (π₀ x)).comp_hasFDerivAt x π₀.hasFDerivAt).smul_const e₀
  change TauCeti.hessianOperator f x = _
  rw [← TauCeti.fderiv_gradient, funext hgrad_eq]
  refine (hsmul.congr_fderiv ?_).fderiv
  ext v i; fin_cases i; simp [π₀, e₀, mul_comm]

/-- There exists an explicit $C^2$ function on `EuclideanSpace ℝ (Fin 1)`—namely
`x ↦ (4 / 15) * |x 0| ^ (5 / 2)`—whose Hessian operator is globally `(1 / 2, 1)`-Hölder on
`Set.univ`, yet fails to satisfy `HasHolderHessianOn 1 L f (Metric.ball 0 1)` for any `L`. -/
theorem exists_hasHolderHessianOn_half_not_lipschitz :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (H : ℝ),
      0 < H ∧ HasHolderHessianOn (1 / 2) H f Set.univ ∧
        ¬ ∃ L, HasHolderHessianOn 1 L f (Metric.ball 0 1) := by
  let f : E₁ → ℝ := fun x ↦ (4 / 15 : ℝ) * |x 0| ^ ((5 : ℝ) / 2)
  have hf_cd : ContDiff ℝ 2 f :=
    contDiff_ψ₀.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hnorm_id : ‖ContinuousLinearMap.id ℝ E₁‖ = 1 := ContinuousLinearMap.norm_id
  refine ⟨f, 1, zero_lt_one, ⟨by norm_num, by norm_num, zero_le_one, hf_cd, ?_⟩, ?_⟩
  · intro x _ y _
    rw [hessianOperator_witness_eq x, hessianOperator_witness_eq y, ← sub_smul, norm_smul,
      hnorm_id, mul_one, one_mul, Real.norm_eq_abs]
    simp only [ψ₂, ← Real.sqrt_eq_rpow]
    exact (abs_sqrt_sub_sqrt_le |x 0| |y 0| (abs_nonneg _) (abs_nonneg _)).trans
      ((Real.sqrt_le_sqrt (abs_abs_sub_abs_le (x 0) (y 0))).trans_eq
        (by rw [norm_E₁, PiLp.sub_apply]))
  · rintro ⟨L, hL⟩
    have hL0 : 0 ≤ L := hL.const_nonneg
    set t := min (1 / 2 : ℝ) (1 / (2 * (L + 1) ^ 2))
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let x : E₁ := t • EuclideanSpace.single 0 1
    have hx_norm : ‖x‖ = t := by simp [x, norm_E₁, abs_of_pos ht_pos]
    have hx_ball : x ∈ Metric.ball (0 : E₁) 1 := by simpa [hx_norm] using ht_lt1
    have hlip := (hasHolderHessianOn_one_iff.mp hL).2.2 hx_ball (Metric.mem_ball_self zero_lt_one)
    rw [sub_zero, hx_norm, hessianOperator_witness_eq x, hessianOperator_witness_eq 0,
      show x 0 = t by simp [x], show ψ₂ ((0 : E₁) 0) = 0 by simp [ψ₂], zero_smul, sub_zero,
      norm_smul, hnorm_id, mul_one, Real.norm_eq_abs, ψ₂, abs_of_pos ht_pos,
      ← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg t)] at hlip
    have h1 : 1 < (L + 1) * √t := by
      have hlt : √t < (L + 1) * (√t * √t) := by rw [Real.mul_self_sqrt ht_pos.le]; nlinarith
      nlinarith [Real.sqrt_pos.mpr ht_pos]
    have hsq : 1 < (L + 1) ^ 2 * t := by
      have hsq' := sq_lt_sq' (by linarith [Real.sqrt_pos.mpr ht_pos]) h1
      rw [one_pow, mul_pow, Real.sq_sqrt ht_pos.le] at hsq'; exact hsq'
    have hprod : (L + 1) ^ 2 * t ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
        (by field_simp [show L + 1 ≠ 0 by linarith])
    linarith

end Witness

end Optimization
