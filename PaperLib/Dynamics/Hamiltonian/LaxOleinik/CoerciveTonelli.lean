module

public import PaperLib.Dynamics.AubryMather.Legendre
public import PaperLib.Dynamics.AubryMather.TonelliHamiltonian
public import PaperLib.Dynamics.Hamiltonian.LaxOleinik.Basic
public import PaperLib.Dynamics.Hamiltonian.LaxOleinik.Semigroup

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.ODE.LocalFlow
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Coercive Tonelli Lagrangians, Higher-Order Legendre Duality, and Local Flows

This module develops coercive `C²` Tonelli Lagrangians on finite-dimensional real inner product
spaces `E`, extending periodic Aubry–Mather theory to general non-periodic state spaces under
standard Lean axioms:

- `Dynamics.IsCoerciveTonelliLagrangian`: global `C²` Lagrangians with locally uniformly convex
  velocity fibers, a global lower bound, and uniform superlinear velocity growth, together with
  affine minorants, compact-ball `C²` bounds, equivalence with a uniform nonnegative superlinear
  minorant `c₀ + θ v`, bridge from `Dynamics.IsTonelliLagrangian`, and nontrivial positive and
  negative witnesses.
- Higher-order `C^k` Legendre duality: `ContDiff ℝ k (legendreMomentum L)` and
  `ContDiff ℝ (k + 1) (fenchelLagrangian L)` for `k : ℕ∞` when `L` is `C^(k + 1)`, fiberwise
  derivative and gradient identities, involutive gradient inversion `∇_p H(x, ∇_v L(x, v)) = v`
  and `∇_v L(x, ∇_p H(x, p)) = p`, and Young–Fenchel equality characterization.
- Local Euler–Lagrange acceleration (`Dynamics.elAcceleration`) and local `C^(n + 1)`
  Euler–Lagrange flows (`Dynamics.localEulerLagrangeFlow`) near every `(x₀, v₀, 0)` when `L` is
  `C^(n + 2)` via conjugation of the Hamiltonian flow of `fenchelLagrangian L`.
- Coercive variational minimal action (`Dynamics.IsCoerciveActionCurve`,
  `Dynamics.coerciveActionValueSet`, `Dynamics.coerciveMinimalAction`), segment and linear
  bounds, bridge to `Dynamics.minimalAction`, and Tonelli's existence theorem
  (`Dynamics.IsCoerciveTonelliLagrangian.exists_isCoerciveActionCurve_eq_coerciveMinimalAction`).

## Main declarations

- `Dynamics.IsCoerciveTonelliLagrangian`,
  `Dynamics.isCoerciveTonelliLagrangian_iff_exists_superlinear`,
  `Dynamics.IsTonelliLagrangian.isCoerciveTonelliLagrangian`.
- `Dynamics.IsCoerciveTonelliLagrangian.contDiff_legendreMomentum`,
  `Dynamics.IsCoerciveTonelliLagrangian.contDiff_fenchelLagrangian`,
  `Dynamics.IsCoerciveTonelliLagrangian.gradient_fenchelLagrangian_gradient`,
  `Dynamics.IsCoerciveTonelliLagrangian.gradient_gradient_fenchelLagrangian`,
  `Dynamics.IsCoerciveTonelliLagrangian.inner_eq_add_fenchelLagrangian_iff`.
- `Dynamics.elAcceleration`, `Dynamics.localEulerLagrangeFlow`.
- `Dynamics.IsCoerciveActionCurve`, `Dynamics.coerciveActionValueSet`,
  `Dynamics.coerciveMinimalAction`, `Dynamics.coerciveMinimalAction_eq_minimalAction`,
  `Dynamics.IsCoerciveTonelliLagrangian.exists_isCoerciveActionCurve_eq_coerciveMinimalAction`.
-/

@[expose] public section

namespace Dynamics

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ContDiff ENNReal RealInnerProductSpace

/-! ### Coercive `C²` Tonelli Lagrangians and basic bounds -/

section CoercivePredicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A Lagrangian `L : E × E → ℝ` is a **coercive `C²` Tonelli Lagrangian** if it is globally
`C²`, each velocity fiber `v ↦ L (x, v)` is locally uniformly convex, `L` is globally bounded
below, and `L` is uniformly superlinear in the velocity `v`. -/
def IsCoerciveTonelliLagrangian (L : E × E → ℝ) : Prop :=
  ContDiff ℝ 2 L ∧
    (∀ x : E, IsLocallyUniformlyConvex (fun v ↦ L (x, v))) ∧
    (∃ m₀ : ℝ, ∀ x v : E, m₀ ≤ L (x, v)) ∧
    (∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ x v : E, R ≤ ‖v‖ → M * ‖v‖ ≤ L (x, v))

lemma isCoerciveTonelliLagrangian_def (L : E × E → ℝ) :
    IsCoerciveTonelliLagrangian L =
      (ContDiff ℝ 2 L ∧
        (∀ x : E, IsLocallyUniformlyConvex (fun v ↦ L (x, v))) ∧
        (∃ m₀ : ℝ, ∀ x v : E, m₀ ≤ L (x, v)) ∧
        (∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ x v : E, R ≤ ‖v‖ → M * ‖v‖ ≤ L (x, v))) := rfl

@[simp, grind =]
lemma isCoerciveTonelliLagrangian_iff {L : E × E → ℝ} :
    IsCoerciveTonelliLagrangian L ↔
      ContDiff ℝ 2 L ∧
        (∀ x : E, IsLocallyUniformlyConvex (fun v ↦ L (x, v))) ∧
        (∃ m₀ : ℝ, ∀ x v : E, m₀ ≤ L (x, v)) ∧
        (∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ x v : E, R ≤ ‖v‖ → M * ‖v‖ ≤ L (x, v)) := Iff.rfl

section CoerciveAPI

variable {L : E × E → ℝ}

lemma IsCoerciveTonelliLagrangian.contDiff (hL : IsCoerciveTonelliLagrangian L) :
    ContDiff ℝ 2 L := hL.1

lemma IsCoerciveTonelliLagrangian.isLocallyUniformlyConvex_fiber
    (hL : IsCoerciveTonelliLagrangian L) (x : E) :
    IsLocallyUniformlyConvex (fun v ↦ L (x, v)) := hL.2.1 x

lemma IsCoerciveTonelliLagrangian.exists_lower_bound
    (hL : IsCoerciveTonelliLagrangian L) : ∃ m₀ : ℝ, ∀ x v : E, m₀ ≤ L (x, v) := hL.2.2.1

lemma IsCoerciveTonelliLagrangian.uniform_superlinear
    (hL : IsCoerciveTonelliLagrangian L) (M : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ x v : E, R ≤ ‖v‖ → M * ‖v‖ ≤ L (x, v) := hL.2.2.2 M

theorem IsCoerciveTonelliLagrangian.isSuperlinear_fiber
    (hL : IsCoerciveTonelliLagrangian L) (x : E) :
    IsSuperlinear (fun v ↦ L (x, v)) := fun M ↦
  let ⟨R, hR, htail⟩ := hL.uniform_superlinear M
  ⟨R, hR, fun v hv ↦ htail x v hv⟩

/-- Uniform global affine minorant of any slope `M` for a coercive Tonelli Lagrangian. -/
theorem IsCoerciveTonelliLagrangian.exists_linear_lower_bound
    (hL : IsCoerciveTonelliLagrangian L) (M : ℝ) :
    ∃ C : ℝ, ∀ x v : E, M * ‖v‖ - C ≤ L (x, v) := by
  obtain ⟨m₀, hm₀⟩ := hL.exists_lower_bound
  obtain ⟨R, _, htail⟩ := hL.uniform_superlinear M
  refine ⟨max 0 (|M| * R - m₀), fun x v ↦ ?_⟩
  by_cases hv : ‖v‖ ≤ R
  · have hMv : M * ‖v‖ ≤ |M| * R := (mul_le_mul_of_nonneg_right (le_abs_self M)
      (norm_nonneg v)).trans (mul_le_mul_of_nonneg_left hv (abs_nonneg M))
    linarith [hm₀ x v, le_max_right (0 : ℝ) (|M| * R - m₀)]
  · linarith [htail x v (le_of_not_ge hv), le_max_left (0 : ℝ) (|M| * R - m₀)]

/-- Uniform `C²` bounds for a coercive Tonelli Lagrangian on `closedBall 0 Rx ×ˢ closedBall 0 Rv`.
-/
theorem IsCoerciveTonelliLagrangian.exists_c2_bounds_on_closedBall [FiniteDimensional ℝ E]
    (hL : IsCoerciveTonelliLagrangian L) (Rx Rv : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x v : E, ‖x‖ ≤ Rx → ‖v‖ ≤ Rv →
      |L (x, v)| ≤ B ∧ ‖fderiv ℝ L (x, v)‖ ≤ B ∧ ‖iteratedFDeriv ℝ 2 L (x, v)‖ ≤ B := by
  let S : Set (E × E) := Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv
  have hS : IsCompact S := (isCompact_closedBall 0 Rx).prod (isCompact_closedBall 0 Rv)
  obtain ⟨B₀, hB₀⟩ := hS.exists_bound_of_continuousOn hL.contDiff.continuous.continuousOn
  obtain ⟨B₁, hB₁⟩ := hS.exists_bound_of_continuousOn
    (hL.contDiff.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨B₂, hB₂⟩ := hS.exists_bound_of_continuousOn
    (hL.contDiff.continuous_iteratedFDeriv (m := 2) le_rfl).continuousOn
  refine ⟨max 0 (max B₀ (max B₁ B₂)), le_max_left _ _, fun x v hx hv ↦ ?_⟩
  have hmem : (x, v) ∈ S := by
    simp only [S, Set.mem_prod, Metric.mem_closedBall, dist_zero_right]
    exact ⟨hx, hv⟩
  have h0 : |L (x, v)| ≤ B₀ := by simpa only [Real.norm_eq_abs] using hB₀ (x, v) hmem
  exact ⟨h0.trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hB₁ (x, v) hmem).trans (((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)),
    (hB₂ (x, v) hmem).trans (((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _))⟩

end CoerciveAPI

/-- Characterization of `IsCoerciveTonelliLagrangian` via existence of a uniform nonnegative
superlinear minorant `c₀ + θ v`. -/
theorem isCoerciveTonelliLagrangian_iff_exists_superlinear {L : E × E → ℝ} :
    IsCoerciveTonelliLagrangian L ↔
      ContDiff ℝ 2 L ∧ (∀ x : E, IsLocallyUniformlyConvex (fun v ↦ L (x, v))) ∧
        ∃ c₀ : ℝ, ∃ θ : E → ℝ,
          (∀ v : E, 0 ≤ θ v) ∧ IsSuperlinear θ ∧ ∀ x v : E, c₀ + θ v ≤ L (x, v) := by
  constructor
  · intro hL
    obtain ⟨m₀, hm₀⟩ := hL.exists_lower_bound
    let θ : E → ℝ := fun v ↦ ⨅ x : E, (L (x, v) - m₀)
    have hbdd : ∀ v : E, BddBelow (Set.range fun x : E ↦ L (x, v) - m₀) := fun _ ↦
      ⟨0, by rintro _ ⟨x, rfl⟩; exact sub_nonneg.mpr (hm₀ x _)⟩
    refine ⟨hL.contDiff, hL.isLocallyUniformlyConvex_fiber, m₀, θ,
      fun v ↦ le_ciInf fun x ↦ sub_nonneg.mpr (hm₀ x v), fun M ↦ ?_,
      fun x v ↦ by linarith [ciInf_le (hbdd v) x]⟩
    obtain ⟨R₀, _, htail⟩ := hL.uniform_superlinear (M + 1)
    refine ⟨max R₀ (max m₀ 1), lt_of_lt_of_le one_pos
      ((le_max_right _ _).trans (le_max_right _ _)), fun v hv ↦ le_ciInf fun x ↦ ?_⟩
    have h1 : R₀ ≤ ‖v‖ := (le_max_left _ _).trans hv
    have h2 : m₀ ≤ ‖v‖ := ((le_max_left _ _).trans (le_max_right _ _)).trans hv
    linarith [htail x v h1]
  · rintro ⟨hcd, hconv, c₀, θ, hθ_nn, hθ_sup, hmin⟩
    refine ⟨hcd, hconv, ⟨c₀, fun x v ↦ by linarith [hθ_nn v, hmin x v]⟩, fun M ↦ ?_⟩
    obtain ⟨R₀, _, htail⟩ := hθ_sup (M + 1)
    refine ⟨max R₀ (max (-c₀) 1), lt_of_lt_of_le one_pos
      ((le_max_right _ _).trans (le_max_right _ _)), fun x v hv ↦ ?_⟩
    have h1 : R₀ ≤ ‖v‖ := (le_max_left _ _).trans hv
    have h2 : -c₀ ≤ ‖v‖ := ((le_max_left _ _).trans (le_max_right _ _)).trans hv
    linarith [htail v h1, hmin x v]

/-- Every periodic `C²` Tonelli Lagrangian on `EuclideanSpace ℝ (Fin d)` is a coercive
Tonelli Lagrangian. -/
theorem IsTonelliLagrangian.isCoerciveTonelliLagrangian {d : ℕ}
    {L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hL : IsTonelliLagrangian L) : IsCoerciveTonelliLagrangian L :=
  ⟨hL.contDiff, hL.isLocallyUniformlyConvex_fiber, hL.exists_lower_bound, hL.uniform_superlinear⟩

end CoercivePredicates

section CoerciveWitnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Positive witness: `(x, v) ↦ (1 / 2) ‖v‖²` is a coercive Tonelli Lagrangian. -/
theorem isCoerciveTonelliLagrangian_half_norm_sq :
    IsCoerciveTonelliLagrangian (fun xv : E × E ↦ (1 / 2 : ℝ) * ‖xv.2‖ ^ 2) :=
  ⟨(contDiff_const.mul (contDiff_norm_sq ℝ)).comp contDiff_snd,
    fun _ ↦ isLocallyUniformlyConvex_half_norm_sq, ⟨0, fun _ _ ↦ by positivity⟩,
    fun M ↦ let ⟨R, hR, ht⟩ := isSuperlinear_half_norm_sq (E := E) M
      ⟨R, hR, fun _ v hv ↦ ht v hv⟩⟩

/-- Positive superquadratic witness: `(x, v) ↦ (1 / 2) ‖v‖² + (1 / 4) ‖v‖⁴` is a coercive
Tonelli Lagrangian. -/
theorem isCoerciveTonelliLagrangian_half_norm_sq_add_quartic :
    IsCoerciveTonelliLagrangian
      (fun xv : E × E ↦ (1 / 2 : ℝ) * ‖xv.2‖ ^ 2 + (1 / 4 : ℝ) * ‖xv.2‖ ^ 4) := by
  let f : E → ℝ := fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 + (1 / 4 : ℝ) * ‖v‖ ^ 4
  have hf_rew : f = fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 + (1 / 4 : ℝ) * (‖v‖ ^ 2) ^ 2 := by
    ext v; ring
  have hf_cd : ContDiff ℝ 2 f := by
    rw [hf_rew]
    exact (contDiff_const.mul (contDiff_norm_sq ℝ)).add
      (contDiff_const.mul ((contDiff_norm_sq ℝ).pow 2))
  have hgrad : ∀ v : E, fderiv ℝ f v = (1 + ‖v‖ ^ 2) • innerSL ℝ v := fun v ↦ by
    have hns := (hasStrictFDerivAt_norm_sq v).hasFDerivAt
    have h1 : HasFDerivAt (fun u : E ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) (innerSL ℝ v) v := by
      refine (hns.const_mul (1 / 2 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
    have h2 : HasFDerivAt (fun u : E ↦ (1 / 4 : ℝ) * (‖u‖ ^ 2) ^ 2)
        (‖v‖ ^ 2 • innerSL ℝ v) v := by
      refine ((hns.pow 2).const_mul (1 / 4 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
    rw [hf_rew]
    exact ((h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun w ↦ by
      simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]; ring)).fderiv
  refine ⟨hf_cd.comp contDiff_snd, fun _ ↦ ⟨hf_cd, fun _ _ ↦ ⟨1, one_pos, fun v h _ ↦ ?_⟩⟩,
    ⟨0, fun _ _ ↦ by positivity⟩, fun M ↦ ?_⟩
  · let T : E →L[ℝ] StrongDual ℝ E := innerSL ℝ
    have hT_apply : ∀ u w : E, T u w = ⟪u, w⟫_ℝ := fun _ _ ↦ rfl
    have hgrad' : fderiv ℝ f = fun u ↦ (1 + ‖u‖ ^ 2) • T u := funext hgrad
    have hfd2 : HasFDerivAt (fun u : E ↦ (1 + ‖u‖ ^ 2) • T u)
        ((1 + ‖v‖ ^ 2) • T + ((2 : ℝ) • T v).smulRight (T v)) v := by
      have hsc : HasFDerivAt (fun u : E ↦ 1 + ‖u‖ ^ 2) ((2 : ℝ) • T v) v :=
        ((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_add 1).congr_fderiv
          (ContinuousLinearMap.ext fun w ↦ by
            simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, hT_apply]; ring)
      exact hsc.smul T.hasFDerivAt
    rw [iteratedFDeriv_two_apply, hgrad', hfd2.fderiv]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul,
      add_apply, smulRight_apply, smul_apply, smul_eq_mul, hT_apply, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ⟪v, h⟫_ℝ, sq_nonneg ‖v‖, sq_nonneg ‖h‖]
  · obtain ⟨R, hR, ht⟩ := isSuperlinear_half_norm_sq (E := E) M
    exact ⟨R, hR, fun _ v hv ↦ (ht v hv).trans (by dsimp only; linarith [sq_nonneg (‖v‖ ^ 2)])⟩

/-- Negative witness: on any nontrivial inner product space, the zero Lagrangian is not a
coercive Tonelli Lagrangian. -/
theorem not_isCoerciveTonelliLagrangian_zero [Nontrivial E] :
    ¬ IsCoerciveTonelliLagrangian (fun _ : E × E ↦ (0 : ℝ)) := fun hL ↦
  not_isLocallyUniformlyConvex_zero (E := E) (hL.isLocallyUniformlyConvex_fiber 0)

/-- Negative witness: on any nontrivial inner product space, `(x, v) ↦ (1 / 2) ‖v‖² - ‖x‖²`
fails global lower boundedness and hence is not a coercive Tonelli Lagrangian. -/
theorem not_isCoerciveTonelliLagrangian_half_norm_sq_sub_norm_sq [Nontrivial E] :
    ¬ IsCoerciveTonelliLagrangian
      (fun xv : E × E ↦ (1 / 2 : ℝ) * ‖xv.2‖ ^ 2 - ‖xv.1‖ ^ 2) := by
  intro hL
  obtain ⟨m₀, hm₀⟩ := hL.exists_lower_bound
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  set r : ℝ := max 1 (-m₀ + 1)
  have hr1 : 1 ≤ r := le_max_left _ _
  have hr_pos : 0 < r := lt_of_lt_of_le one_pos hr1
  set x : E := (r / ‖e‖) • e
  have hnorm : ‖x‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr_pos.le (norm_nonneg e)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr he)]
  have hle := hm₀ x 0
  dsimp only at hle
  rw [norm_zero, zero_pow two_ne_zero, mul_zero, zero_sub, hnorm] at hle
  nlinarith [le_max_right (1 : ℝ) (-m₀ + 1)]

/-- On any nontrivial real inner product space, there exist both a coercive Tonelli Lagrangian
and a smooth Lagrangian failing the coercive Tonelli condition. -/
theorem exists_isCoerciveTonelliLagrangian_and_not [Nontrivial E] :
    ∃ L₁ L₂ : E × E → ℝ, IsCoerciveTonelliLagrangian L₁ ∧ ¬ IsCoerciveTonelliLagrangian L₂ :=
  ⟨fun xv ↦ (1 / 2 : ℝ) * ‖xv.2‖ ^ 2, fun _ ↦ 0,
    isCoerciveTonelliLagrangian_half_norm_sq, not_isCoerciveTonelliLagrangian_zero⟩

end CoerciveWitnesses

/-! ### Higher-order `C^k` Legendre–Fenchel duality -/

section HigherOrderLegendre

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma contDiff_fiberGradient_order {k : ℕ∞} {L : E × E → ℝ}
    (hL_cd : ContDiff ℝ ((k : ℕ∞ω) + 1) L) :
    ContDiff ℝ k (fun xv : E × E ↦ gradient (fun v' ↦ L (xv.1, v')) xv.2) := by
  have heq : (fun xv : E × E ↦ gradient (fun v' ↦ L (xv.1, v')) xv.2) =
      fun xv ↦ (toDual ℝ E).symm (((compL ℝ E (E × E) ℝ).flip (inr ℝ E E)) (fderiv ℝ L xv)) := by
    ext ⟨x, v⟩
    change (toDual ℝ E).symm (fderiv ℝ (fun v' ↦ L (x, v')) v) = _
    have hdiff : DifferentiableAt ℝ L (x, v) :=
      (hL_cd.differentiable (by
        rw [← WithTop.coe_one, ← WithTop.coe_add]
        exact WithTop.coe_ne_zero.mpr (by simp)) (x, v))
    rw [TauCeti.fderiv_slice_right hdiff]; rfl
  rw [heq]
  exact ((toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap).contDiff.comp
    (((compL ℝ E (E × E) ℝ).flip (inr ℝ E E)).contDiff.comp (hL_cd.fderiv_right (m := k) le_rfl))

/-- **Higher-order regularity of `Dynamics.legendreMomentum`.** If `L : E × E → ℝ` is a coercive
Tonelli Lagrangian of class `C^(k + 1)` (`k : ℕ∞`), then `legendreMomentum L` is `C^k` on
`E × E`. -/
theorem IsCoerciveTonelliLagrangian.contDiff_legendreMomentum {k : ℕ∞} {L : E × E → ℝ}
    (hL : IsCoerciveTonelliLagrangian L) (hL_cd : ContDiff ℝ ((k : ℕ∞ω) + 1) L) :
    ContDiff ℝ k (legendreMomentum L) := by
  have hfib := fun x ↦ And.intro (hL.isLocallyUniformlyConvex_fiber x) (hL.isSuperlinear_fiber x)
  rcases eq_or_ne k 0 with rfl | hk0
  · exact (_root_.Dynamics.contDiff_legendreMomentum hL.contDiff hfib).of_le (by simp)
  · have hk_ne : (k : ℕ∞ω) ≠ 0 := WithTop.coe_ne_zero.mpr hk0
    let Φ : E × E → E × E := fun xv ↦ (xv.1, gradient (fun v' ↦ L (xv.1, v')) xv.2)
    let Ψ : E × E → E × E := fun xp ↦ (xp.1, legendreMomentum L xp)
    have hΦ_cd : ContDiff ℝ k Φ := contDiff_fst.prodMk (contDiff_fiberGradient_order hL_cd)
    have hΨΦ : ∀ xv : E × E, Ψ (Φ xv) = xv := fun ⟨x, v⟩ ↦
      Prod.ext rfl (legendreInv_gradient (hfib x).1 v)
    have hΦΨ : ∀ xp : E × E, Φ (Ψ xp) = xp := fun ⟨x, p⟩ ↦
      Prod.ext rfl (gradient_legendreInv (hfib x).1 (hfib x).2 p)
    have hΨ_cd : ContDiff ℝ k Ψ := by
      rw [contDiff_iff_contDiffAt]
      rintro ⟨x, p⟩
      let v : E := legendreMomentum L (x, p)
      let u : E × E → E := fun z ↦ gradient (fun v' ↦ L (z.1, v')) z.2
      have hu_diff : DifferentiableAt ℝ u (x, v) :=
        ((contDiff_fiberGradient_order (k := 1) hL.contDiff).differentiable one_ne_zero) (x, v)
      let A : E →L[ℝ] E := fderiv ℝ (fun q ↦ u (q, v)) x
      let B : E ≃L[ℝ] E := fderivGradientEquiv (hfib x).1 v
      let e : (E × E) ≃L[ℝ] (E × E) := (ContinuousLinearEquiv.refl ℝ E).skewProd B A
      have hΦ_fd : HasFDerivAt Φ (e : (E × E) →L[ℝ] (E × E)) (x, v) :=
        ((hasFDerivAt_fst (𝕜 := ℝ) (p := (x, v))).prodMk hu_diff.hasFDerivAt).congr_fderiv
          (ContinuousLinearMap.ext fun δ ↦ Prod.ext rfl <| by
            simpa only [ContinuousLinearMap.prod_apply, ContinuousLinearEquiv.coe_coe, e, A, B, u,
              ContinuousLinearEquiv.skewProd_apply, ContinuousLinearEquiv.refl_apply,
              fderivGradientEquiv_apply, add_comm] using
              TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hu_diff δ)
      have hΦ_strict := hΦ_cd.contDiffAt.hasStrictFDerivAt hΦ_fd hk_ne
      have heq := hΦ_strict.localInverse_unique (Filter.Eventually.of_forall hΨΦ)
      rw [← hΦΨ (x, p)]
      exact (hΦ_cd.contDiffAt.to_localInverse hΦ_fd hk_ne).congr_of_eventuallyEq heq
    exact contDiff_snd.comp hΨ_cd

/-- **Higher-order regularity of `Dynamics.fenchelLagrangian`.** If `L : E × E → ℝ` is a coercive
Tonelli Lagrangian of class `C^(k + 1)` (`k : ℕ∞`), then its Legendre–Fenchel dual
`fenchelLagrangian L` is also `C^(k + 1)` on `E × E`. -/
theorem IsCoerciveTonelliLagrangian.contDiff_fenchelLagrangian {k : ℕ∞} {L : E × E → ℝ}
    (hL : IsCoerciveTonelliLagrangian L) (hL_cd : ContDiff ℝ ((k : ℕ∞ω) + 1) L) :
    ContDiff ℝ ((k : ℕ∞ω) + 1) (fenchelLagrangian L) := by
  have hfib := fun x ↦ And.intro (hL.isLocallyUniformlyConvex_fiber x) (hL.isSuperlinear_fiber x)
  rw [contDiff_succ_iff_fderiv]
  refine ⟨fun xp ↦ (_root_.Dynamics.hasFDerivAt_fenchelLagrangian hL.contDiff hfib xp
      |>.differentiableAt),
    fun h ↦ by simp at h, ?_⟩
  have hmom_cd := hL.contDiff_legendreMomentum hL_cd
  have hfd_eq : fderiv ℝ (fenchelLagrangian L) =
      fun xp ↦
        -((compL ℝ (E × E) E ℝ).flip (fst ℝ E E))
          (((compL ℝ E (E × E) ℝ).flip (inl ℝ E E))
            (fderiv ℝ L (xp.1, legendreMomentum L xp))) +
        ((compL ℝ (E × E) E ℝ).flip (snd ℝ E E))
          (toDual ℝ E (legendreMomentum L xp)) := by
    refine funext fun xp ↦ ContinuousLinearMap.ext fun δ ↦ ?_
    rw [(_root_.Dynamics.hasFDerivAt_fenchelLagrangian hL.contDiff hfib xp).fderiv]
    have hslice := TauCeti.fderiv_slice_left
      ((hL.contDiff.differentiable (by norm_num)) (xp.1, legendreMomentum L xp))
    simp only [ContinuousLinearMap.coprod_apply, add_apply, neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', hslice]
  rw [hfd_eq]
  have h1 := (hL_cd.fderiv_right (m := k) le_rfl).comp (contDiff_fst.prodMk hmom_cd)
  exact ((((compL ℝ (E × E) E ℝ).flip (fst ℝ E E)).contDiff.comp
    (((compL ℝ E (E × E) ℝ).flip (inl ℝ E E)).contDiff.comp h1)).neg).add
    (((compL ℝ (E × E) E ℝ).flip (snd ℝ E E)).contDiff.comp
      (((toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap).contDiff.comp hmom_cd))

section CoerciveLegendreAPI

variable {L : E × E → ℝ}

theorem IsCoerciveTonelliLagrangian.hasFDerivAt_fenchelLagrangian
    (hL : IsCoerciveTonelliLagrangian L) (xp : E × E) :
    HasFDerivAt (fenchelLagrangian L)
      ((-fderiv ℝ (fun q ↦ L (q, legendreMomentum L xp)) xp.1).coprod
        (toDual ℝ E (legendreMomentum L xp))) xp :=
  _root_.Dynamics.hasFDerivAt_fenchelLagrangian hL.contDiff
    (fun x ↦ ⟨hL.isLocallyUniformlyConvex_fiber x, hL.isSuperlinear_fiber x⟩) xp

theorem IsCoerciveTonelliLagrangian.hasFDerivAt_fenchelLagrangian_fiber
    (hL : IsCoerciveTonelliLagrangian L) (x p : E) :
    HasFDerivAt (fun q ↦ fenchelLagrangian L (x, q))
      (toDual ℝ E (legendreMomentum L (x, p))) p :=
  hasFDerivAt_fenchelDual (hL.isLocallyUniformlyConvex_fiber x) (hL.isSuperlinear_fiber x) p

theorem IsCoerciveTonelliLagrangian.fderiv_fenchelLagrangian_fiber
    (hL : IsCoerciveTonelliLagrangian L) (x p : E) :
    fderiv ℝ (fun q ↦ fenchelLagrangian L (x, q)) p =
      toDual ℝ E (legendreMomentum L (x, p)) :=
  (hL.hasFDerivAt_fenchelLagrangian_fiber x p).fderiv

theorem IsCoerciveTonelliLagrangian.gradient_fenchelLagrangian_fiber
    (hL : IsCoerciveTonelliLagrangian L) (x : E) :
    gradient (fun p ↦ fenchelLagrangian L (x, p)) = legendreInv (fun v ↦ L (x, v)) :=
  gradient_fenchelDual (hL.isLocallyUniformlyConvex_fiber x) (hL.isSuperlinear_fiber x)

theorem IsCoerciveTonelliLagrangian.gradient_fenchelLagrangian_apply
    (hL : IsCoerciveTonelliLagrangian L) (x p : E) :
    gradient (fun q ↦ fenchelLagrangian L (x, q)) p = legendreMomentum L (x, p) :=
  gradient_fenchelDual_apply (hL.isLocallyUniformlyConvex_fiber x) (hL.isSuperlinear_fiber x) p

/-- Involutive identity `∇_p H(x, ∇_v L(x, v)) = v`. -/
theorem IsCoerciveTonelliLagrangian.gradient_fenchelLagrangian_gradient
    (hL : IsCoerciveTonelliLagrangian L) (x v : E) :
    gradient (fun p ↦ fenchelLagrangian L (x, p)) (gradient (fun u ↦ L (x, u)) v) = v := by
  rw [hL.gradient_fenchelLagrangian_apply, legendreMomentum_apply]
  exact legendreInv_gradient (hL.isLocallyUniformlyConvex_fiber x) v

/-- Involutive identity `∇_v L(x, ∇_p H(x, p)) = p`. -/
theorem IsCoerciveTonelliLagrangian.gradient_gradient_fenchelLagrangian
    (hL : IsCoerciveTonelliLagrangian L) (x p : E) :
    gradient (fun v ↦ L (x, v)) (gradient (fun q ↦ fenchelLagrangian L (x, q)) p) = p := by
  rw [hL.gradient_fenchelLagrangian_apply, legendreMomentum_apply]
  exact gradient_legendreInv (hL.isLocallyUniformlyConvex_fiber x) (hL.isSuperlinear_fiber x) p

/-- Young–Fenchel inequality `⟪v, p⟫ ≤ L(x, v) + H(x, p)`. -/
theorem IsCoerciveTonelliLagrangian.inner_le_add_fenchelLagrangian
    (hL : IsCoerciveTonelliLagrangian L) (x v p : E) :
    ⟪v, p⟫_ℝ ≤ L (x, v) + fenchelLagrangian L (x, p) :=
  inner_le_add_fenchelDual (hL.isLocallyUniformlyConvex_fiber x) (hL.isSuperlinear_fiber x) v p

/-- Young–Fenchel equality characterization:
`⟪v, p⟫ = L(x, v) + H(x, p) ↔ p = ∇_v L(x, v)`. -/
theorem IsCoerciveTonelliLagrangian.inner_eq_add_fenchelLagrangian_iff
    (hL : IsCoerciveTonelliLagrangian L) (x v p : E) :
    ⟪v, p⟫_ℝ = L (x, v) + fenchelLagrangian L (x, p) ↔ p = gradient (fun u ↦ L (x, u)) v := by
  rw [fenchelLagrangian_apply,
    inner_eq_add_fenchelDual_iff (hL.isLocallyUniformlyConvex_fiber x)
      (hL.isSuperlinear_fiber x) v p, eq_comm]

theorem IsCoerciveTonelliLagrangian.isLocallyUniformlyConvex_fenchelLagrangian_fiber
    (hL : IsCoerciveTonelliLagrangian L) (x : E) :
    IsLocallyUniformlyConvex (fun p ↦ fenchelLagrangian L (x, p)) :=
  isLocallyUniformlyConvex_fenchelDual (hL.isLocallyUniformlyConvex_fiber x)
    (hL.isSuperlinear_fiber x)

theorem IsCoerciveTonelliLagrangian.isSuperlinear_fenchelLagrangian_fiber
    (hL : IsCoerciveTonelliLagrangian L) (x : E) :
    IsSuperlinear (fun p ↦ fenchelLagrangian L (x, p)) :=
  isSuperlinear_fenchelDual (hL.isLocallyUniformlyConvex_fiber x) (hL.isSuperlinear_fiber x)

theorem IsCoerciveTonelliLagrangian.fenchelLagrangian_fenchelLagrangian
    (hL : IsCoerciveTonelliLagrangian L) :
    fenchelLagrangian (fenchelLagrangian L) = L :=
  funext fun ⟨x, v⟩ ↦ fenchelDual_fenchelLagrangian
    (hL.isLocallyUniformlyConvex_fiber x) (hL.isSuperlinear_fiber x) v

end CoerciveLegendreAPI

end HigherOrderLegendre

/-! ### Euler–Lagrange acceleration and local `C^n` Euler–Lagrange flows -/

section EulerLagrangeFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The **Euler–Lagrange acceleration** `(D²_{vv} L)⁻¹ (∇_x L - D²_{vx} L · v)` for a coercive
Tonelli Lagrangian `L`. -/
noncomputable def elAcceleration {L : E × E → ℝ} (hL : IsCoerciveTonelliLagrangian L)
    (x v : E) : E :=
  (fderivGradientEquiv (hL.isLocallyUniformlyConvex_fiber x) v).symm
    (gradient (fun q ↦ L (q, v)) x - fderiv ℝ (fun y ↦ gradient (fun u ↦ L (y, u)) v) x v)

lemma elAcceleration_def {L : E × E → ℝ} (hL : IsCoerciveTonelliLagrangian L) :
    elAcceleration hL = fun x v ↦
      (fderivGradientEquiv (hL.isLocallyUniformlyConvex_fiber x) v).symm
        (gradient (fun q ↦ L (q, v)) x -
          fderiv ℝ (fun y ↦ gradient (fun u ↦ L (y, u)) v) x v) := rfl

@[simp, grind =]
lemma elAcceleration_apply {L : E × E → ℝ} (hL : IsCoerciveTonelliLagrangian L) (x v : E) :
    elAcceleration hL x v =
      (fderivGradientEquiv (hL.isLocallyUniformlyConvex_fiber x) v).symm
        (gradient (fun q ↦ L (q, v)) x -
          fderiv ℝ (fun y ↦ gradient (fun u ↦ L (y, u)) v) x v) := rfl

theorem fderivGradientEquiv_elAcceleration {L : E × E → ℝ} (hL : IsCoerciveTonelliLagrangian L)
    (x v : E) :
    fderivGradientEquiv (hL.isLocallyUniformlyConvex_fiber x) v (elAcceleration hL x v) =
      gradient (fun q ↦ L (q, v)) x - fderiv ℝ (fun y ↦ gradient (fun u ↦ L (y, u)) v) x v :=
  (fderivGradientEquiv (hL.isLocallyUniformlyConvex_fiber x) v).apply_symm_apply _

private lemma fderivGradientEquiv_symm_eq_fderiv_legendreMomentum {L : E × E → ℝ}
    (hL : IsCoerciveTonelliLagrangian L) (x v : E) :
    ((fderivGradientEquiv (hL.isLocallyUniformlyConvex_fiber x) v).symm : E →L[ℝ] E) =
      (fderiv ℝ (legendreMomentum L) (x, gradient (fun u ↦ L (x, u)) v)).comp
        (ContinuousLinearMap.inr ℝ E E) := by
  have hst := (hasStrictFDerivAt_and_contDiffAt_legendreInv
    (hL.isLocallyUniformlyConvex_fiber x) v).1
  have hmom_cd := hL.contDiff_legendreMomentum (k := 1) hL.contDiff
  have hdiff : DifferentiableAt ℝ (legendreMomentum L)
      (x, gradient (fun u ↦ L (x, u)) v) :=
    (hmom_cd.differentiable one_ne_zero) (x, gradient (fun u ↦ L (x, u)) v)
  rw [← TauCeti.fderiv_slice_right hdiff]
  change _ = fderiv ℝ (legendreInv (fun u ↦ L (x, u))) (gradient (fun u ↦ L (x, u)) v)
  exact hst.hasFDerivAt.fderiv.symm

/-- Along differentiable `(q, v)` with `q'(t) = v(t)`, the Euler–Lagrange equation
`d/dt (∇_v L(q, v)) = ∇_x L(q, v)` holds at `t` if and only if
`v'(t) = elAcceleration hL (q t) (v t)`. -/
theorem hasDerivAt_eulerLagrange_iff_elAcceleration {L : E × E → ℝ}
    (hL : IsCoerciveTonelliLagrangian L) {q v : ℝ → E} {t : ℝ} {a : E}
    (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v a t) :
    HasDerivAt (fun s ↦ gradient (fun u ↦ L (q s, u)) (v s))
        (gradient (fun q' ↦ L (q', v t)) (q t)) t ↔
      a = elAcceleration hL (q t) (v t) := by
  let G : E × E → E := fun z ↦ gradient (fun u ↦ L (z.1, u)) z.2
  have hG_diff : DifferentiableAt ℝ G (q t, v t) :=
    (contDiff_fiberGradient_order (k := 1) hL.contDiff).differentiable one_ne_zero (q t, v t)
  have hchain : HasDerivAt (fun s ↦ G (q s, v s))
      (fderiv ℝ (fun y ↦ G (y, v t)) (q t) (v t) +
        fderiv ℝ (fun u ↦ G (q t, u)) (v t) a) t := by
    refine (hG_diff.hasFDerivAt.comp_hasDerivAt t (hq.prodMk hv)).congr_deriv ?_
    exact TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hG_diff (v t, a)
  constructor
  · intro hEL
    have heq := hchain.unique hEL
    rw [elAcceleration_apply]
    refine (fderivGradientEquiv (hL.isLocallyUniformlyConvex_fiber (q t)) (v t)).injective ?_
    rw [ContinuousLinearEquiv.apply_symm_apply, fderivGradientEquiv_apply]
    exact eq_sub_of_add_eq' heq
  · rintro rfl
    have heq : fderiv ℝ (fun y ↦ G (y, v t)) (q t) (v t) +
        fderiv ℝ (fun u ↦ G (q t, u)) (v t) (elAcceleration hL (q t) (v t)) =
        gradient (fun q' ↦ L (q', v t)) (q t) := by
      have h1 := fderivGradientEquiv_elAcceleration hL (q t) (v t)
      rw [fderivGradientEquiv_apply] at h1
      rw [h1]; abel
    exact heq ▸ hchain

private lemma contDiff_fiberGradientX_order {k : ℕ∞} {L : E × E → ℝ}
    (hL_cd : ContDiff ℝ ((k : ℕ∞ω) + 1) L) :
    ContDiff ℝ k (fun xv : E × E ↦ gradient (fun q ↦ L (q, xv.2)) xv.1) := by
  have heq : (fun xv : E × E ↦ gradient (fun q ↦ L (q, xv.2)) xv.1) =
      fun xv ↦ (toDual ℝ E).symm (((compL ℝ E (E × E) ℝ).flip (inl ℝ E E)) (fderiv ℝ L xv)) := by
    ext ⟨x, v⟩
    change (toDual ℝ E).symm (fderiv ℝ (fun q ↦ L (q, v)) x) = _
    have hdiff : DifferentiableAt ℝ L (x, v) :=
      (hL_cd.differentiable (by
        rw [← WithTop.coe_one, ← WithTop.coe_add]
        exact WithTop.coe_ne_zero.mpr (by simp)) (x, v))
    rw [TauCeti.fderiv_slice_left hdiff]; rfl
  rw [heq]
  exact ((toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap).contDiff.comp
    (((compL ℝ E (E × E) ℝ).flip (inl ℝ E E)).contDiff.comp (hL_cd.fderiv_right (m := k) le_rfl))

/-- When `L` is `C^(n + 2)` (`n : ℕ∞`), the Euler–Lagrange acceleration `elAcceleration hL` is
jointly `C^n` on `E × E`. -/
theorem IsCoerciveTonelliLagrangian.contDiff_elAcceleration {n : ℕ∞} {L : E × E → ℝ}
    (hL : IsCoerciveTonelliLagrangian L) (hL_cd : ContDiff ℝ ((n : ℕ∞ω) + 2) L) :
    ContDiff ℝ n (fun xv : E × E ↦ elAcceleration hL xv.1 xv.2) := by
  have hL_cd' : ContDiff ℝ (((n + 1 : ℕ∞) : ℕ∞ω) + 1) L := by
    rwa [WithTop.coe_add, WithTop.coe_one, add_assoc,
      show (1 : ℕ∞ω) + 1 = 2 from by norm_num]
  have hmom_cd := hL.contDiff_legendreMomentum hL_cd'
  let G : E × E → E := fun z ↦ gradient (fun u ↦ L (z.1, u)) z.2
  have hG_cd : ContDiff ℝ (n + 1 : ℕ∞) G := contDiff_fiberGradient_order hL_cd'
  have hG_n : ContDiff ℝ n G := hG_cd.of_le (by exact_mod_cast le_self_add)
  have hgx_cd : ContDiff ℝ n (fun xv : E × E ↦ gradient (fun q ↦ L (q, xv.2)) xv.1) :=
    (contDiff_fiberGradientX_order hL_cd').of_le (by exact_mod_cast le_self_add)
  have hdvx_eq : (fun xv : E × E ↦ fderiv ℝ (fun y ↦ G (y, xv.2)) xv.1) =
      fun xv ↦ (fderiv ℝ G xv).comp (inl ℝ E E) := funext fun ⟨x, v⟩ ↦
    TauCeti.fderiv_slice_left ((hG_cd.differentiable (by simp)) (x, v))
  have hdvx_cd : ContDiff ℝ n (fun xv : E × E ↦ fderiv ℝ (fun y ↦ G (y, xv.2)) xv.1) := by
    rw [hdvx_eq]
    exact ((compL ℝ E (E × E) E).flip (inl ℝ E E)).contDiff.comp
      (hG_cd.fderiv_right (m := n) (by
        rw [WithTop.coe_add, WithTop.coe_one]))
  have hinv_eq : (fun xv : E × E ↦
      ((fderivGradientEquiv (hL.isLocallyUniformlyConvex_fiber xv.1) xv.2).symm : E →L[ℝ] E)) =
      fun xv ↦ (fderiv ℝ (legendreMomentum L) (xv.1, G xv)).comp (inr ℝ E E) :=
    funext fun ⟨x, v⟩ ↦ fderivGradientEquiv_symm_eq_fderiv_legendreMomentum hL x v
  have hinv_cd : ContDiff ℝ n (fun xv : E × E ↦
      ((fderivGradientEquiv (hL.isLocallyUniformlyConvex_fiber xv.1) xv.2).symm :
        E →L[ℝ] E)) := by
    rw [hinv_eq]
    exact ((compL ℝ E (E × E) E).flip (inr ℝ E E)).contDiff.comp
      ((hmom_cd.fderiv_right (m := n) (by
        rw [WithTop.coe_add, WithTop.coe_one])).comp (contDiff_fst.prodMk hG_n))
  have hel_eq : (fun xv : E × E ↦ elAcceleration hL xv.1 xv.2) =
      fun xv ↦
        ((fderivGradientEquiv (hL.isLocallyUniformlyConvex_fiber xv.1) xv.2).symm : E →L[ℝ] E)
          (gradient (fun q ↦ L (q, xv.2)) xv.1 -
            fderiv ℝ (fun y ↦ G (y, xv.2)) xv.1 xv.2) :=
    funext fun ⟨x, v⟩ ↦ rfl
  rw [hel_eq]
  exact hinv_cd.clm_apply (hgx_cd.sub (hdvx_cd.clm_apply contDiff_snd))

/-- **Existence of the local `C^(n + 1)` Euler–Lagrange flow** when `L` is `C^(n + 2)` (`n : ℕ∞`),
obtained by conjugating `ODE.exists_contDiffAt_localFlow` of the Hamiltonian vector field of
`fenchelLagrangian L` through the Legendre diffeomorphism. -/
theorem exists_localEulerLagrangeFlow {n : ℕ∞} {L : E × E → ℝ}
    (hL : IsCoerciveTonelliLagrangian L) (hL_cd : ContDiff ℝ ((n : ℕ∞ω) + 2) L) (x₀ v₀ : E) :
    ∃ Φ : (E × E) → ℝ → E × E,
      ContDiffAt ℝ ((n : ℕ∞ω) + 1) (fun p : (E × E) × ℝ ↦ Φ p.1 p.2) ((x₀, v₀), 0) ∧
      (∀ z : E × E, Φ z 0 = z) ∧
      (∀ (z : E × E) (t u : ℝ), Φ z (t + u) = Φ (Φ z t) u) ∧
      ∀ᶠ p : (E × E) × ℝ in 𝓝 ((x₀, v₀), 0),
        HasDerivAt (fun s ↦ (Φ p.1 s).1) (Φ p.1 p.2).2 p.2 ∧
        HasDerivAt (fun s ↦ gradient (fun u ↦ L ((Φ p.1 s).1, u)) (Φ p.1 s).2)
          (gradient (fun q ↦ L (q, (Φ p.1 p.2).2)) (Φ p.1 p.2).1) p.2 ∧
        HasDerivAt (Φ p.1)
          ((Φ p.1 p.2).2, elAcceleration hL (Φ p.1 p.2).1 (Φ p.1 p.2).2) p.2 := by
  have hL_cd' : ContDiff ℝ (((n + 1 : ℕ∞) : ℕ∞ω) + 1) L := by
    rwa [WithTop.coe_add, WithTop.coe_one, add_assoc,
      show (1 : ℕ∞ω) + 1 = 2 from by norm_num]
  have hmom_cd : ContDiff ℝ (n + 1 : ℕ∞) (legendreMomentum L) :=
    hL.contDiff_legendreMomentum hL_cd'
  let G : E × E → E := fun z ↦ gradient (fun u ↦ L (z.1, u)) z.2
  have hG_cd : ContDiff ℝ (n + 1 : ℕ∞) G := contDiff_fiberGradient_order hL_cd'
  have hgx_cd : ContDiff ℝ (n + 1 : ℕ∞) (fun z : E × E ↦ gradient (fun q ↦ L (q, z.2)) z.1) :=
    contDiff_fiberGradientX_order hL_cd'
  let FL : E × E → E × E := fun xv ↦ (xv.1, G xv)
  let FL_inv : E × E → E × E := fun xp ↦ (xp.1, legendreMomentum L xp)
  have hFL_cd : ContDiff ℝ ((n : ℕ∞ω) + 1) FL := by
    simpa only [WithTop.coe_add, WithTop.coe_one] using contDiff_fst.prodMk hG_cd
  have hFL_inv_cd : ContDiff ℝ ((n : ℕ∞ω) + 1) FL_inv := by
    simpa only [WithTop.coe_add, WithTop.coe_one] using contDiff_fst.prodMk hmom_cd
  have hL_fib := fun x ↦
    And.intro (hL.isLocallyUniformlyConvex_fiber x) (hL.isSuperlinear_fiber x)
  have hinv1 : ∀ xp : E × E, FL (FL_inv xp) = xp := fun ⟨x, p⟩ ↦
    Prod.ext rfl (gradient_legendreInv (hL_fib x).1 (hL_fib x).2 p)
  have hinv2 : ∀ xv : E × E, FL_inv (FL xv) = xv := fun ⟨x, v⟩ ↦
    Prod.ext rfl (legendreInv_gradient (hL_fib x).1 v)
  let XH : E × E → E × E := fun xp ↦
    (legendreMomentum L xp, gradient (fun q ↦ L (q, legendreMomentum L xp)) xp.1)
  have hXH_cd : ContDiff ℝ ((n : ℕ∞ω) + 1) XH := by
    have h := hmom_cd.prodMk (hgx_cd.comp (contDiff_fst.prodMk hmom_cd))
    simpa only [XH, Function.comp_def, WithTop.coe_add, WithTop.coe_one] using h
  obtain ⟨Ψ, hΨ_cd, hΨ0, hΨ_add, hΨ_ode⟩ :=
    ODE.exists_contDiffAt_localFlow (n := n) XH (a := FL (x₀, v₀)) hXH_cd.contDiffOn univ_mem
  let Φ : (E × E) → ℝ → E × E := fun z t ↦ FL_inv (Ψ (FL z) t)
  have hΦ_cd : ContDiffAt ℝ ((n : ℕ∞ω) + 1) (fun p : (E × E) × ℝ ↦ Φ p.1 p.2) ((x₀, v₀), 0) :=
    hFL_inv_cd.contDiffAt.comp _ (hΨ_cd.comp ((x₀, v₀), 0)
      ((hFL_cd.contDiffAt.comp _ contDiffAt_fst).prodMk contDiffAt_snd))
  have hΦ0 : ∀ z : E × E, Φ z 0 = z := fun z ↦ by dsimp only [Φ]; rw [hΨ0, hinv2]
  have hΦ_add : ∀ (z : E × E) (t u : ℝ), Φ z (t + u) = Φ (Φ z t) u := fun z t u ↦ by
    dsimp only [Φ]; rw [hΨ_add, hinv1]
  have hmap_tend : Tendsto (fun p : (E × E) × ℝ ↦ (FL p.1, p.2))
      (𝓝 ((x₀, v₀), 0)) (𝓝 (FL (x₀, v₀), 0)) :=
    ((hFL_cd.continuous.comp continuous_fst).prodMk continuous_snd).continuousAt.tendsto
  refine ⟨Φ, hΦ_cd, hΦ0, hΦ_add, ?_⟩
  filter_upwards [hmap_tend.eventually hΨ_ode] with p hp
  have hp1 : HasDerivAt (fun s ↦ (Φ p.1 s).1) (Φ p.1 p.2).2 p.2 := by
    have hfst := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt p.2 hp
    simpa only [Function.comp_def, ContinuousLinearMap.coe_fst', Φ, FL_inv, XH] using hfst
  have hlift : ∀ s : ℝ, gradient (fun u ↦ L ((Φ p.1 s).1, u)) (Φ p.1 s).2 = (Ψ (FL p.1) s).2 :=
    fun s ↦ by
      have heq := congrArg Prod.snd (hinv1 (Ψ (FL p.1) s))
      simpa only [Φ, FL, FL_inv, G] using heq
  have hp2 : HasDerivAt (fun s ↦ gradient (fun u ↦ L ((Φ p.1 s).1, u)) (Φ p.1 s).2)
      (gradient (fun q ↦ L (q, (Φ p.1 p.2).2)) (Φ p.1 p.2).1) p.2 := by
    have hsnd := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt p.2 hp
    simpa only [Function.comp_def, ContinuousLinearMap.coe_snd', funext hlift, XH, Φ, FL_inv]
      using hsnd
  have hFL_inv_diff : DifferentiableAt ℝ FL_inv (Ψ (FL p.1) p.2) :=
    (hL.contDiff_legendreMomentum (k := 1) hL.contDiff |> fun hm ↦
      (contDiff_fst.prodMk hm).differentiable one_ne_zero _)
  have hv_deriv : HasDerivAt (fun s ↦ (Φ p.1 s).2)
      (fderiv ℝ FL_inv (Ψ (FL p.1) p.2) (XH (Ψ (FL p.1) p.2))).2 p.2 :=
    ((ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt p.2
      (hFL_inv_diff.hasFDerivAt.comp_hasDerivAt p.2 hp)).congr_deriv rfl
  have hEL_eq := (hasDerivAt_eulerLagrange_iff_elAcceleration hL hp1 hv_deriv).mp hp2
  exact ⟨hp1, hp2, (hp1.prodMk (hEL_eq ▸ hv_deriv)).congr_deriv rfl⟩

/-- **Local `C^(n + 1)` Euler–Lagrange flow** of a `C^(n + 2)` coercive Tonelli Lagrangian near
`(x₀, v₀, 0)`. -/
noncomputable def localEulerLagrangeFlow {n : ℕ∞} {L : E × E → ℝ}
    (hL : IsCoerciveTonelliLagrangian L) (hL_cd : ContDiff ℝ ((n : ℕ∞ω) + 2) L) (x₀ v₀ : E) :
    (E × E) → ℝ → E × E :=
  (exists_localEulerLagrangeFlow hL hL_cd x₀ v₀).choose

theorem contDiffAt_localEulerLagrangeFlow {n : ℕ∞} {L : E × E → ℝ}
    (hL : IsCoerciveTonelliLagrangian L) (hL_cd : ContDiff ℝ ((n : ℕ∞ω) + 2) L) (x₀ v₀ : E) :
    ContDiffAt ℝ ((n : ℕ∞ω) + 1)
      (fun p : (E × E) × ℝ ↦ localEulerLagrangeFlow hL hL_cd x₀ v₀ p.1 p.2) ((x₀, v₀), 0) :=
  (exists_localEulerLagrangeFlow hL hL_cd x₀ v₀).choose_spec.1

theorem localEulerLagrangeFlow_zero {n : ℕ∞} {L : E × E → ℝ}
    (hL : IsCoerciveTonelliLagrangian L) (hL_cd : ContDiff ℝ ((n : ℕ∞ω) + 2) L) (x₀ v₀ : E)
    (z : E × E) : localEulerLagrangeFlow hL hL_cd x₀ v₀ z 0 = z :=
  (exists_localEulerLagrangeFlow hL hL_cd x₀ v₀).choose_spec.2.1 z

theorem localEulerLagrangeFlow_add {n : ℕ∞} {L : E × E → ℝ}
    (hL : IsCoerciveTonelliLagrangian L) (hL_cd : ContDiff ℝ ((n : ℕ∞ω) + 2) L) (x₀ v₀ : E)
    (z : E × E) (t u : ℝ) :
    localEulerLagrangeFlow hL hL_cd x₀ v₀ z (t + u) =
      localEulerLagrangeFlow hL hL_cd x₀ v₀ (localEulerLagrangeFlow hL hL_cd x₀ v₀ z t) u :=
  (exists_localEulerLagrangeFlow hL hL_cd x₀ v₀).choose_spec.2.2.1 z t u

theorem eventually_hasDerivAt_localEulerLagrangeFlow {n : ℕ∞} {L : E × E → ℝ}
    (hL : IsCoerciveTonelliLagrangian L) (hL_cd : ContDiff ℝ ((n : ℕ∞ω) + 2) L) (x₀ v₀ : E) :
    ∀ᶠ p : (E × E) × ℝ in 𝓝 ((x₀, v₀), 0),
      HasDerivAt (fun s ↦ (localEulerLagrangeFlow hL hL_cd x₀ v₀ p.1 s).1)
        (localEulerLagrangeFlow hL hL_cd x₀ v₀ p.1 p.2).2 p.2 ∧
      HasDerivAt (fun s ↦ gradient (fun u ↦ L
          ((localEulerLagrangeFlow hL hL_cd x₀ v₀ p.1 s).1, u))
        (localEulerLagrangeFlow hL hL_cd x₀ v₀ p.1 s).2)
        (gradient (fun q ↦ L (q, (localEulerLagrangeFlow hL hL_cd x₀ v₀ p.1 p.2).2))
          (localEulerLagrangeFlow hL hL_cd x₀ v₀ p.1 p.2).1) p.2 ∧
      HasDerivAt (localEulerLagrangeFlow hL hL_cd x₀ v₀ p.1)
        ((localEulerLagrangeFlow hL hL_cd x₀ v₀ p.1 p.2).2,
          elAcceleration hL (localEulerLagrangeFlow hL hL_cd x₀ v₀ p.1 p.2).1
            (localEulerLagrangeFlow hL hL_cd x₀ v₀ p.1 p.2).2) p.2 :=
  (exists_localEulerLagrangeFlow hL hL_cd x₀ v₀).choose_spec.2.2.2

end EulerLagrangeFlow

/-! ### Coercive variational minimal action and Tonelli's existence theorem -/

section CoerciveMinimalAction

section ActionDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `γ : ℝ → E` is **admissible** for `L` on `[0, τ]` connecting `x` to `y` if it is
absolutely continuous on `[0, τ]`, satisfies `γ 0 = x` and `γ τ = y`, and has interval-integrable
action `t ↦ L (γ t, deriv γ t)` on `0..τ`. -/
def IsCoerciveActionCurve (L : E × E → ℝ) (τ : ℝ) (x y : E) (γ : ℝ → E) : Prop :=
  AbsolutelyContinuousOnInterval γ 0 τ ∧ γ 0 = x ∧ γ τ = y ∧
    IntervalIntegrable (fun t ↦ L (γ t, deriv γ t)) volume 0 τ

lemma isCoerciveActionCurve_def (L : E × E → ℝ) (τ : ℝ) (x y : E) (γ : ℝ → E) :
    IsCoerciveActionCurve L τ x y γ =
      (AbsolutelyContinuousOnInterval γ 0 τ ∧ γ 0 = x ∧ γ τ = y ∧
        IntervalIntegrable (fun t ↦ L (γ t, deriv γ t)) volume 0 τ) := rfl

@[simp, grind =]
lemma isCoerciveActionCurve_iff {L : E × E → ℝ} {τ : ℝ} {x y : E} {γ : ℝ → E} :
    IsCoerciveActionCurve L τ x y γ ↔
      AbsolutelyContinuousOnInterval γ 0 τ ∧ γ 0 = x ∧ γ τ = y ∧
        IntervalIntegrable (fun t ↦ L (γ t, deriv γ t)) volume 0 τ := Iff.rfl

/-- Set of action values `∫_0^τ L(γ t, deriv γ t) dt` achieved by coercive action curves. -/
noncomputable def coerciveActionValueSet (L : E × E → ℝ) (τ : ℝ) (x y : E) : Set ℝ :=
  (fun γ ↦ ∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t)) '' {γ | IsCoerciveActionCurve L τ x y γ}

lemma coerciveActionValueSet_def (L : E × E → ℝ) (τ : ℝ) (x y : E) :
    coerciveActionValueSet L τ x y =
      (fun γ ↦ ∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t)) ''
        {γ | IsCoerciveActionCurve L τ x y γ} := rfl

@[simp, grind =]
lemma mem_coerciveActionValueSet_iff {L : E × E → ℝ} {τ : ℝ} {x y : E} {a : ℝ} :
    a ∈ coerciveActionValueSet L τ x y ↔
      ∃ γ, IsCoerciveActionCurve L τ x y γ ∧
        (∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t)) = a := Iff.rfl

/-- Variational **coercive minimal action** `inf { ∫_0^τ L(γ, γ') }` over absolutely continuous
curves from `x` to `y` on `[0, τ]`. -/
noncomputable def coerciveMinimalAction (L : E × E → ℝ) (τ : ℝ) (x y : E) : ℝ :=
  sInf (coerciveActionValueSet L τ x y)

lemma coerciveMinimalAction_def (L : E × E → ℝ) (τ : ℝ) (x y : E) :
    coerciveMinimalAction L τ x y = sInf (coerciveActionValueSet L τ x y) := rfl

@[simp, grind =]
lemma coerciveMinimalAction_apply (L : E × E → ℝ) (τ : ℝ) (x y : E) :
    coerciveMinimalAction L τ x y = sInf (coerciveActionValueSet L τ x y) := rfl

/-- Every piecewise-`C¹` curve on `[0, τ]` for a continuous Lagrangian is a coercive action curve.
-/
theorem isCoerciveActionCurve_of_isPiecewiseC1On {L : E × E → ℝ} (hL_cont : Continuous L)
    {τ : ℝ} {γ : ℝ → E} (hγ : TauCeti.IsPiecewiseC1On γ 0 τ) :
    IsCoerciveActionCurve L τ (γ 0) (γ τ) γ := by
  obtain ⟨P, hP, hd⟩ := hγ.exists_countable_differentiableAt
  exact ⟨hγ.continuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable hP
      (fun s hs ↦ (hd s hs).hasDerivAt) hγ.intervalIntegrable_deriv,
    rfl, rfl, intervalIntegrable_lagrangian_of_isPiecewiseC1On hL_cont hγ⟩

end ActionDefs

section ActionBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : E × E → ℝ}

private lemma deriv_segment_coercive (τ : ℝ) (x y : E) (t : ℝ) :
    deriv (fun s : ℝ ↦ x + (s / τ) • (y - x)) t = τ⁻¹ • (y - x) := by
  rw [show (fun s : ℝ ↦ x + (s / τ) • (y - x)) = fun s ↦ x + s • (τ⁻¹ • (y - x)) from
    funext fun s ↦ by simp only [div_eq_mul_inv, mul_smul]]
  simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (τ⁻¹ • (y - x))).const_add x).deriv

/-- The straight-line segment connecting `x` to `y` in time `τ > 0` is admissible. -/
theorem IsCoerciveTonelliLagrangian.isCoerciveActionCurve_segment
    (hL : IsCoerciveTonelliLagrangian L) {τ : ℝ} (hτ : 0 < τ) (x y : E) :
    IsCoerciveActionCurve L τ x y (fun t ↦ x + (t / τ) • (y - x)) := by
  set v := τ⁻¹ • (y - x)
  have hlip : LipschitzWith ‖v‖₊ (fun t : ℝ ↦ x + t • v) :=
    LipschitzWith.of_dist_le_mul fun t s ↦ by
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
        ← Real.dist_eq, mul_comm]; rfl
  refine ⟨(show (fun t : ℝ ↦ x + (t / τ) • (y - x)) = fun t ↦ x + t • v from
      funext fun t ↦ by simp only [v, div_eq_mul_inv, mul_smul]) ▸
      hlip.lipschitzOnWith.absolutelyContinuousOnInterval,
    by simp, by simp [div_self hτ.ne'], ?_⟩
  simp_rw [deriv_segment_coercive]
  exact (hL.contDiff.continuous.comp ((continuous_const.add ((continuous_id.div_const τ).smul
    continuous_const)).prodMk continuous_const)).intervalIntegrable 0 τ

theorem IsCoerciveTonelliLagrangian.nonempty_coerciveActionValueSet
    (hL : IsCoerciveTonelliLagrangian L) {τ : ℝ} (hτ : 0 < τ) (x y : E) :
    (coerciveActionValueSet L τ x y).Nonempty :=
  ⟨_, _, hL.isCoerciveActionCurve_segment hτ x y, rfl⟩

theorem IsCoerciveTonelliLagrangian.bddBelow_coerciveActionValueSet
    (hL : IsCoerciveTonelliLagrangian L) {τ : ℝ} (hτ : 0 < τ) (x y : E) :
    BddBelow (coerciveActionValueSet L τ x y) := by
  obtain ⟨m₀, hm₀⟩ := hL.exists_lower_bound
  refine ⟨τ * m₀, ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using
    intervalIntegral.integral_mono_on hτ.le intervalIntegrable_const hγ.2.2.2
      fun t _ ↦ hm₀ (γ t) (deriv γ t)

theorem IsCoerciveTonelliLagrangian.coerciveMinimalAction_le_integral_of_isCoerciveActionCurve
    (hL : IsCoerciveTonelliLagrangian L) {τ : ℝ} (hτ : 0 < τ) {x y : E} {γ : ℝ → E}
    (hγ : IsCoerciveActionCurve L τ x y γ) :
    coerciveMinimalAction L τ x y ≤ ∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t) :=
  csInf_le (hL.bddBelow_coerciveActionValueSet hτ x y) ⟨γ, hγ, rfl⟩

/-- Global lower bound on `coerciveMinimalAction` from a uniform lower bound `m₀ ≤ L`. -/
theorem IsCoerciveTonelliLagrangian.mul_le_coerciveMinimalAction
    (hL : IsCoerciveTonelliLagrangian L) {τ m₀ : ℝ} (hτ : 0 < τ)
    (hm₀ : ∀ q v : E, m₀ ≤ L (q, v)) (x y : E) :
    τ * m₀ ≤ coerciveMinimalAction L τ x y := by
  rw [coerciveMinimalAction_apply]
  refine le_csInf (hL.nonempty_coerciveActionValueSet hτ x y) ?_
  rintro _ ⟨γ, hγ, rfl⟩
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using
    intervalIntegral.integral_mono_on hτ.le intervalIntegrable_const hγ.2.2.2
      fun t _ ↦ hm₀ (γ t) (deriv γ t)

/-- Linear lower bound on `coerciveMinimalAction`: for any `M ≥ 0` and `C` with
`M * ‖v‖ - C ≤ L (q, v)`, one has `M * ‖y - x‖ - C * τ ≤ coerciveMinimalAction L τ x y`. -/
theorem IsCoerciveTonelliLagrangian.linear_lower_bound_le_coerciveMinimalAction
    [FiniteDimensional ℝ E] (hL : IsCoerciveTonelliLagrangian L) {τ M C : ℝ} (hτ : 0 < τ)
    (hM : 0 ≤ M) (hC : ∀ q v : E, M * ‖v‖ - C ≤ L (q, v)) (x y : E) :
    M * ‖y - x‖ - C * τ ≤ coerciveMinimalAction L τ x y := by
  rw [coerciveMinimalAction_apply]
  refine le_csInf (hL.nonempty_coerciveActionValueSet hτ x y) ?_
  rintro _ ⟨γ, hγ, rfl⟩
  have hdi := hγ.1.intervalIntegrable_deriv_of_finiteDimensional
  have hnorm : ‖y - x‖ ≤ ∫ t in (0 : ℝ)..τ, ‖deriv γ t‖ := by
    rw [← hγ.2.1, ← hγ.2.2.1, ← hγ.1.integral_deriv_eq_sub_of_finiteDimensional]
    exact intervalIntegral.norm_integral_le_integral_norm hτ.le
  have hmono := intervalIntegral.integral_mono_on hτ.le
    ((hdi.norm.const_mul M).sub intervalIntegrable_const) hγ.2.2.2
    fun t _ ↦ hC (γ t) (deriv γ t)
  rw [intervalIntegral.integral_sub (hdi.norm.const_mul M) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul] at hmono
  linarith [mul_le_mul_of_nonneg_left hnorm hM]

/-- **Segment upper bound** by the straight-line action integral. -/
theorem IsCoerciveTonelliLagrangian.coerciveMinimalAction_le_segment
    (hL : IsCoerciveTonelliLagrangian L) {τ : ℝ} (hτ : 0 < τ) (x y : E) :
    coerciveMinimalAction L τ x y ≤
      ∫ t in (0 : ℝ)..τ, L (x + (t / τ) • (y - x), τ⁻¹ • (y - x)) := by
  have hγ := hL.isCoerciveActionCurve_segment hτ x y
  simpa only [deriv_segment_coercive] using
    hL.coerciveMinimalAction_le_integral_of_isCoerciveActionCurve hτ hγ

/-- **Compact-ball segment upper bound**: `coerciveMinimalAction L τ x y` is at most `τ` times
the supremum of `L` on `closedBall x ‖y - x‖ ×ˢ closedBall 0 (‖y - x‖ / τ)`. -/
theorem IsCoerciveTonelliLagrangian.coerciveMinimalAction_le_segment_sup [FiniteDimensional ℝ E]
    (hL : IsCoerciveTonelliLagrangian L) {τ : ℝ} (hτ : 0 < τ) (x y : E) :
    coerciveMinimalAction L τ x y ≤ τ * sSup (L '' (Metric.closedBall x ‖y - x‖ ×ˢ
      Metric.closedBall (0 : E) (‖y - x‖ / τ))) := by
  let S := Metric.closedBall x ‖y - x‖ ×ˢ Metric.closedBall (0 : E) (‖y - x‖ / τ)
  have hbdd : BddAbove (L '' S) := ((isCompact_closedBall x ‖y - x‖).prod
    (isCompact_closedBall 0 (‖y - x‖ / τ))).image hL.contDiff.continuous |>.bddAbove
  have hγ := hL.isCoerciveActionCurve_segment hτ x y
  have hv_norm : ‖τ⁻¹ • (y - x)‖ = ‖y - x‖ / τ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ.le), div_eq_inv_mul]
  refine (hL.coerciveMinimalAction_le_integral_of_isCoerciveActionCurve hτ hγ).trans <|
    (intervalIntegral.integral_mono_on hτ.le hγ.2.2.2
      (intervalIntegrable_const (c := sSup (L '' S))) fun t ht ↦ ?_).trans (by simp [S])
  rw [deriv_segment_coercive]
  refine le_csSup hbdd ⟨(_, _), ⟨?_, ?_⟩, rfl⟩
  · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg ht.1 hτ.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hτ).mpr ht.2)
  · simpa only [Metric.mem_closedBall, dist_zero_right] using hv_norm.le

end ActionBounds

section EuclideanBridge

variable {d : ℕ}

lemma isCoerciveActionCurve_iff_isAdmissibleActionCurve
    (L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) (γ : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsCoerciveActionCurve L τ x y γ ↔ IsAdmissibleActionCurve L τ x y γ := Iff.rfl

lemma coerciveActionValueSet_eq_admissibleActionValueSet
    (L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    coerciveActionValueSet L τ x y = admissibleActionValueSet L τ x y := rfl

/-- On `EuclideanSpace ℝ (Fin d)`, `coerciveMinimalAction` coincides definitionally with
`minimalAction`. -/
theorem coerciveMinimalAction_eq_minimalAction
    (L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    coerciveMinimalAction L τ x y = minimalAction L τ x y := rfl

end EuclideanBridge

section ActionWitnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Positive witness: the constant curve `0` is an admissible coercive action curve for
`(1 / 2) ‖v‖²` on `[0, 1]`. -/
theorem isCoerciveActionCurve_const_zero :
    IsCoerciveActionCurve (fun xv : E × E ↦ (1 / 2 : ℝ) * ‖xv.2‖ ^ 2) 1 0 0 (fun _ ↦ 0) := by
  simpa using isCoerciveTonelliLagrangian_half_norm_sq.isCoerciveActionCurve_segment one_pos
    (0 : E) 0

/-- Negative witness: the constant curve `0` fails admissibility when `y ≠ 0`. -/
theorem not_isCoerciveActionCurve_const_ne {y : E} (hy : y ≠ 0) :
    ¬ IsCoerciveActionCurve (fun xv : E × E ↦ (1 / 2 : ℝ) * ‖xv.2‖ ^ 2) 1 0 y (fun _ ↦ 0) :=
  fun h ↦ hy h.2.2.1.symm

/-- On any nontrivial real inner product space, there exist admissible and inadmissible curves for
`(1 / 2) ‖v‖²`. -/
theorem exists_isCoerciveActionCurve_and_not [Nontrivial E] :
    ∃ (y : E) (γ₁ γ₂ : ℝ → E),
      IsCoerciveActionCurve (fun xv : E × E ↦ (1 / 2 : ℝ) * ‖xv.2‖ ^ 2) 1 0 0 γ₁ ∧
      ¬ IsCoerciveActionCurve (fun xv : E × E ↦ (1 / 2 : ℝ) * ‖xv.2‖ ^ 2) 1 0 y γ₂ :=
  let ⟨y, hy⟩ := exists_ne (0 : E)
  ⟨y, fun _ ↦ 0, fun _ ↦ 0, isCoerciveActionCurve_const_zero,
    not_isCoerciveActionCurve_const_ne hy⟩

end ActionWitnesses

/-! ### Tonelli's existence theorem on finite-dimensional inner product spaces -/

section CoerciveTonelliExistence

section PrivateExistenceHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : E × E → ℝ} {τ : ℝ} {x y : E}

private lemma exists_fenchel_bound_on_closedBall (hL : IsCoerciveTonelliLagrangian L)
    (x₀ : E) (Rx Rp : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q p : E, q ∈ Metric.closedBall x₀ Rx → ‖p‖ ≤ Rp →
      |fenchelLagrangian L (q, p)| ≤ B := by
  have hH_cont := (hL.contDiff_fenchelLagrangian (k := 1) hL.contDiff).continuous
  let S := Metric.closedBall x₀ Rx ×ˢ Metric.closedBall (0 : E) Rp
  obtain ⟨B, hB⟩ := ((isCompact_closedBall x₀ Rx).prod
    (isCompact_closedBall 0 Rp)).exists_bound_of_continuousOn hH_cont.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun q p hq hp ↦ ?_⟩
  have hmem : (q, p) ∈ S := ⟨hq, by simpa only [Metric.mem_closedBall, dist_zero_right] using hp⟩
  simpa only [Real.norm_eq_abs] using (hB (q, p) hmem).trans (le_max_left B 0)

private lemma inner_deriv_intervalIntegrable_and_integral_coercive
    {γ : ℝ → E} {a b : ℝ} (hγ : AbsolutelyContinuousOnInterval γ a b) (c : E) :
    IntervalIntegrable (fun t ↦ ⟪c, deriv γ t⟫_ℝ) volume a b ∧
      (∫ t in a..b, ⟪c, deriv γ t⟫_ℝ) = ⟪c, γ b - γ a⟫_ℝ := by
  have hdi := hγ.intervalIntegrable_deriv_of_finiteDimensional
  set φ := toDual ℝ E c
  have hc := φ.intervalIntegral_comp_comm hdi
  rw [hγ.integral_deriv_eq_sub_of_finiteDimensional] at hc
  exact ⟨⟨φ.integrable_comp hdi.1, φ.integrable_comp hdi.2⟩, by simpa [φ] using hc⟩

private lemma mul_norm_sub_le_coerciveAction_subinterval (hτ : 0 < τ) {η : ℝ → E}
    (hη : IsCoerciveActionCurve L τ x y η) {M C : ℝ} (m₀ : ℝ) (hM : 0 < M)
    (hC : ∀ q v : E, M * ‖v‖ - C ≤ L (q, v)) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) τ)
    (hb : b ∈ Icc (0 : ℝ) τ) (hab : a ≤ b) :
    M * ‖η b - η a‖ ≤
      (∫ t in Ioc a b, (L (η t, deriv η t) - m₀)) + (max (C + m₀) 0 + 1) * (b - a) := by
  have hηs := hη.1.mono (by rw [uIcc_of_le hab, uIcc_of_le hτ.le]; exact Icc_subset_Icc ha.1 hb.2)
  have hLi : IntegrableOn (fun t ↦ L (η t, deriv η t) - m₀) (Ioc a b) volume :=
    (hη.2.2.2.sub intervalIntegrable_const).1.mono_set (Ioc_subset_Ioc ha.1 hb.2)
  have hKi : IntegrableOn (fun _ : ℝ ↦ max (C + m₀) 0 + 1) (Ioc a b) volume :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hmono : (∫ t in Ioc a b, M * ‖deriv η t‖) ≤
      ∫ t in Ioc a b, ((L (η t, deriv η t) - m₀) + (max (C + m₀) 0 + 1)) :=
    integral_mono (hηs.integrableOn_deriv_Ioc.norm.const_mul M) (hLi.add hKi)
      fun t ↦ by linarith [hC (η t) (deriv η t), le_max_left (C + m₀) 0]
  rw [integral_const_mul, integral_add hLi hKi, setIntegral_const, Measure.real_def,
    Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul,
    mul_comm (b - a)] at hmono
  exact (mul_le_mul_of_nonneg_left (by
    rw [← hηs.integral_deriv_eq_sub_of_finiteDimensional, ← intervalIntegral.integral_of_le hab]
    exact intervalIntegral.norm_integral_le_integral_norm hab) hM.le).trans hmono

private lemma exists_equi_ac_and_ball_of_coerciveAction_le (hL : IsCoerciveTonelliLagrangian L)
    (hτ : 0 < τ) (A : ℝ) :
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ η, IsCoerciveActionCurve L τ x y η →
      (∫ t in (0 : ℝ)..τ, L (η t, deriv η t)) ≤ A →
      ∀ P ∈ AbsolutelyContinuousOnInterval.disjWithin 0 τ,
        (∑ i ∈ Finset.range P.1, dist (P.2 i).1 (P.2 i).2) < δ →
        (∑ i ∈ Finset.range P.1, dist (η (P.2 i).1) (η (P.2 i).2)) ≤ ε / 2) ∧
    (∃ R : ℝ, 0 ≤ R ∧ ∀ η, IsCoerciveActionCurve L τ x y η →
      (∫ t in (0 : ℝ)..τ, L (η t, deriv η t)) ≤ A →
      ∀ t ∈ Icc (0 : ℝ) τ, η t ∈ Metric.closedBall x R) := by
  obtain ⟨m₀, hm₀⟩ := hL.exists_lower_bound
  set D := max (A - τ * m₀) 0 + 1; have hD : 0 < D := by linarith [le_max_right (A - τ * m₀) 0]
  have htot : ∀ η, IsCoerciveActionCurve L τ x y η →
      (∫ t in (0 : ℝ)..τ, L (η t, deriv η t)) ≤ A →
      (∫ t in Ioc 0 τ, (L (η t, deriv η t) - m₀)) ≤ D := fun η hη hηA ↦ by
    have : (∫ t in Ioc 0 τ, (L (η t, deriv η t) - m₀)) =
        (∫ t in (0 : ℝ)..τ, L (η t, deriv η t)) - τ * m₀ := by
      rw [← intervalIntegral.integral_of_le hτ.le,
        intervalIntegral.integral_sub hη.2.2.2 intervalIntegrable_const]; simp
    linarith [le_max_left (A - τ * m₀) 0]
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  · set M := 4 * D / ε; have hM : 0 < M := by positivity
    obtain ⟨C, hC⟩ := hL.exists_linear_lower_bound M
    set K := max (C + m₀) 0 + 1; have hK : 0 < K := by linarith [le_max_right (C + m₀) 0]
    refine ⟨D / K, div_pos hD hK, fun η hη hηA P hP hlen ↦ ?_⟩
    have hLi := (hη.2.2.2.sub (intervalIntegrable_const (c := m₀))).1
    have hsum := Finset.sum_le_sum (s := Finset.range P.1) fun i hi ↦
        show M * dist (η (P.2 i).1) (η (P.2 i).2) ≤
          (∫ t in uIoc (P.2 i).1 (P.2 i).2, (L (η t, deriv η t) - m₀)) +
            K * dist (P.2 i).1 (P.2 i).2 by
      have h1 : (P.2 i).1 ∈ Icc 0 τ := uIcc_of_le hτ.le ▸ (hP.1 i hi).1
      have h2 : (P.2 i).2 ∈ Icc 0 τ := uIcc_of_le hτ.le ▸ (hP.1 i hi).2
      rw [show dist (η (P.2 i).1) (η (P.2 i).2) =
          ‖η (max (P.2 i).1 (P.2 i).2) - η (min (P.2 i).1 (P.2 i).2)‖ by
        rcases le_total (P.2 i).1 (P.2 i).2 with h | h <;> simp [h, dist_eq_norm, norm_sub_rev],
        Real.dist_eq, ← max_sub_min_eq_abs', uIoc]
      exact mul_norm_sub_le_coerciveAction_subinterval hτ hη m₀ hM hC
        ⟨le_min h1.1 h2.1, min_le_of_left_le h1.2⟩
        ⟨le_max_of_le_left h1.1, max_le h1.2 h2.2⟩ min_le_max
    have hunion := (integral_biUnion_finset (Finset.range P.1) (fun _ _ ↦ measurableSet_uIoc) hP.2
      fun i hi ↦ hLi.mono_set (by
        have h := AbsolutelyContinuousOnInterval.uIoc_subset_of_mem_disjWithin hP
          (Finset.mem_range.mp hi); rwa [uIoc_of_le hτ.le] at h)).symm
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hunion] at hsum
    have hleD := (setIntegral_mono_set hLi
      (Eventually.of_forall fun t ↦ sub_nonneg.mpr (hm₀ (η t) (deriv η t)))
      (by
        have hsub : (⋃ i ∈ Finset.range P.1, uIoc (P.2 i).1 (P.2 i).2) ⊆ Ioc 0 τ := by
          simpa only [uIoc_of_le hτ.le] using
            AbsolutelyContinuousOnInterval.biUnion_uIoc_subset_of_mem_disjWithin hP
        exact hsub.eventuallySubset))
      |>.trans (htot η hη hηA)
    have hKle : K * ∑ i ∈ Finset.range P.1, dist (P.2 i).1 (P.2 i).2 ≤ D := by
      have := mul_le_mul_of_nonneg_left hlen.le hK.le; rwa [mul_div_cancel₀ D hK.ne'] at this
    rw [← show 2 * D / M = ε / 2 by dsimp only [M]; field_simp [hD.ne', hε.ne']; ring,
      le_div_iff₀ hM, mul_comm]; linarith
  · obtain ⟨C, hC⟩ := hL.exists_linear_lower_bound 1
    set K := max (C + m₀) 0 + 1; have hK : 0 < K := by linarith [le_max_right (C + m₀) 0]
    refine ⟨D + K * τ, by positivity, fun η hη hηA t ht ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, ← hη.2.1]
    have h1 := mul_norm_sub_le_coerciveAction_subinterval hτ hη m₀ one_pos hC
      (left_mem_Icc.mpr hτ.le) ht ht.1
    have h2 := (setIntegral_mono_set (hη.2.2.2.sub (intervalIntegrable_const (c := m₀))).1
      (Eventually.of_forall fun s ↦ sub_nonneg.mpr (hm₀ (η s) (deriv η s)))
      (Ioc_subset_Ioc_right ht.2).eventuallySubset).trans (htot η hη hηA)
    linarith [mul_le_mul_of_nonneg_left ht.2 hK.le]

private lemma exists_ac_subseq_of_coerciveAction_le (hL : IsCoerciveTonelliLagrangian L)
    (hτ : 0 < τ) {A : ℝ} {γ_seq : ℕ → ℝ → E}
    (hγ_seq : ∀ n, IsCoerciveActionCurve L τ x y (γ_seq n))
    (hγ_leA : ∀ n, (∫ t in (0 : ℝ)..τ, L (γ_seq n t, deriv (γ_seq n) t)) ≤ A) :
    ∃ (φ : ℕ → ℕ) (γ : ℝ → E) (R : ℝ), 0 ≤ R ∧ StrictMono φ ∧
      AbsolutelyContinuousOnInterval γ 0 τ ∧ γ 0 = x ∧ γ τ = y ∧
      (∀ t : ℝ, γ t ∈ Metric.closedBall x R) ∧
      (∀ n (t : ℝ), t ∈ Icc 0 τ → γ_seq n t ∈ Metric.closedBall x R) ∧
      TendstoUniformlyOn (fun n ↦ γ_seq (φ n)) γ atTop (Icc 0 τ) := by
  obtain ⟨hequi, R, hR, hball⟩ := exists_equi_ac_and_ball_of_coerciveAction_le hL hτ A
  let I : Type := Icc (0 : ℝ) τ
  let F : ℕ → (I →ᵇ E) := fun n ↦ BoundedContinuousFunction.mkOfBound
    ⟨fun t : I ↦ γ_seq n t.1, (hγ_seq n).1.continuousOn.comp_continuous continuous_subtype_val
      fun t ↦ by rw [uIcc_of_le hτ.le]; exact t.2⟩
    (2 * R) fun s t ↦ (dist_triangle_right (γ_seq n s.1) (γ_seq n t.1) x).trans (by
      linarith [Metric.mem_closedBall.mp (hball _ (hγ_seq n) (hγ_leA n) s.1 s.2),
        Metric.mem_closedBall.mp (hball _ (hγ_seq n) (hγ_leA n) t.1 t.2)])
  have hF_eq : Equicontinuous ((↑) : range F → I → E) := fun t₀ ↦ by
    rw [Metric.equicontinuousAt_iff_right]; intro ε hε; obtain ⟨δ, hδ, hδ_ac⟩ := hequi ε hε
    rw [Metric.eventually_nhds_iff]; refine ⟨δ, hδ, fun t ht ⟨u, hu⟩ ↦ ?_⟩; obtain ⟨n, rfl⟩ := hu
    let P : ℕ × (ℕ → ℝ × ℝ) := (1, fun _ ↦ (t₀.1, t.1))
    have hP : P ∈ AbsolutelyContinuousOnInterval.disjWithin 0 τ :=
      ⟨fun i hi ↦ by simp only [P, Finset.mem_range, Nat.lt_one_iff] at hi ⊢; subst hi
                     rw [uIcc_of_le hτ.le]; exact ⟨t₀.2, t.2⟩,
       fun i hi j hj hij ↦ by simp only [P, Finset.coe_range, mem_Iio, Nat.lt_one_iff] at hi hj
                              exact (hij (hi.trans hj.symm)).elim⟩
    have hle := hδ_ac _ (hγ_seq n) (hγ_leA n) P hP (by
      simpa only [P, Finset.range_one, Finset.sum_singleton, dist_comm,
        ← Subtype.dist_eq] using ht)
    simp only [P, Finset.range_one, Finset.sum_singleton] at hle
    exact lt_of_le_of_lt hle (by linarith)
  obtain ⟨G, -, φ, hφ_mono, hφ_lim⟩ := (BoundedContinuousFunction.arzela_ascoli
    (Metric.closedBall x R) (isCompact_closedBall x R) (range F)
    (fun _ t ⟨n, hn⟩ ↦ hn ▸ hball _ (hγ_seq n) (hγ_leA n) t.1 t.2) hF_eq).isSeqCompact
    (fun n ↦ subset_closure (mem_range_self n))
  let γ : ℝ → E := fun t ↦ G ⟨max 0 (min τ t), le_max_left _ _, max_le hτ.le (min_le_left _ _)⟩
  have hγ_unif : TendstoUniformlyOn (fun n ↦ γ_seq (φ n)) γ atTop (Icc 0 τ) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp
      (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hφ_lim) ε hε)
    exact eventually_atTop.mpr ⟨N, fun n hn t ht ↦ by
      rw [show γ t = G ⟨t, ht⟩ by dsimp only [γ]; congr 1; ext; simp [ht.1, ht.2]]
      exact hN n hn _⟩
  have hpt : ∀ t ∈ Icc 0 τ, ∀ c, (∀ n, γ_seq (φ n) t = c) → γ t = c := fun t ht c hc ↦
    tendsto_nhds_unique (by simpa only [show (fun n ↦ γ_seq (φ n) t) = fun _ ↦ c from funext hc]
      using hγ_unif.tendsto_at ht) tendsto_const_nhds
  have hγ_ball : ∀ t : ℝ, γ t ∈ Metric.closedBall x R := fun t ↦ by
    set s := max 0 (min τ t)
    have hs : s ∈ Icc 0 τ := ⟨le_max_left _ _, max_le hτ.le (min_le_left _ _)⟩
    have hlim := hγ_unif.tendsto_at hs
    have hmem := Metric.isClosed_closedBall.mem_of_tendsto hlim
      (Eventually.of_forall fun n ↦ hball _ (hγ_seq (φ n)) (hγ_leA (φ n)) s hs)
    have hγeq : γ t = γ s := by
      dsimp only [γ]; congr 2; rw [min_eq_right hs.2, max_eq_right hs.1]
    exact hγeq ▸ hmem
  refine ⟨φ, γ, R, hR, hφ_mono, ?_, hpt 0 (left_mem_Icc.mpr hτ.le) x fun n ↦ (hγ_seq (φ n)).2.1,
    hpt τ (right_mem_Icc.mpr hτ.le) y fun n ↦ (hγ_seq (φ n)).2.2.1, hγ_ball,
    fun n t ht ↦ hball _ (hγ_seq n) (hγ_leA n) t ht, hγ_unif⟩
  rw [absolutelyContinuousOnInterval_iff]; intro ε hε; obtain ⟨δ, hδ, hδ_ac⟩ := hequi ε hε
  refine ⟨δ, hδ, fun P hP hlen ↦ ?_⟩
  linarith [le_of_tendsto (tendsto_finsetSum (Finset.range P.1) fun i hi ↦
    (hγ_unif.tendsto_at (uIcc_of_le hτ.le ▸ (hP.1 i hi).1)).dist
      (hγ_unif.tendsto_at (uIcc_of_le hτ.le ▸ (hP.1 i hi).2)))
    (Eventually.of_forall fun n ↦ hδ_ac _ (hγ_seq (φ n)) (hγ_leA (φ n)) P hP hlen)]

private lemma integral_supporting_le_of_continuous_coercive (hL : IsCoerciveTonelliLagrangian L)
    (hτ : 0 < τ) {R : ℝ} {γ_seq : ℕ → ℝ → E} {γ : ℝ → E}
    (hγ_seq : ∀ n, IsCoerciveActionCurve L τ x y (γ_seq n))
    (hγ_ball : ∀ n (t : ℝ), t ∈ Icc 0 τ → γ_seq n t ∈ Metric.closedBall x R)
    (hγ_ac : AbsolutelyContinuousOnInterval γ 0 τ)
    (hγ_unif : TendstoUniformlyOn γ_seq γ atTop (Icc 0 τ))
    (hact_lim : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..τ, L (γ_seq n s, deriv (γ_seq n) s))
      atTop (𝓝 (coerciveMinimalAction L τ x y))) {q : ℝ → E} (hq : Continuous q) :
    ∫ s in (0 : ℝ)..τ, (⟪q s, deriv γ s⟫_ℝ - fenchelLagrangian L (γ s, q s)) ≤
      coerciveMinimalAction L τ x y := by
  set H := fenchelLagrangian L
  have hH_cont := (hL.contDiff_fenchelLagrangian (k := 1) hL.contDiff).continuous
  obtain ⟨s₀, _, hs₀⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hτ.le⟩ hq.norm.continuousOn
  obtain ⟨B, _, hB⟩ := exists_fenchel_bound_on_closedBall hL x R ‖q s₀‖
  have hγ_di := hγ_ac.intervalIntegrable_deriv_of_finiteDimensional
  have hγ_c : ContinuousOn γ (Icc 0 τ) := uIcc_of_le hτ.le ▸ hγ_ac.continuousOn
  have hint_in : IntervalIntegrable (fun s ↦ ⟪q s, deriv γ s⟫_ℝ) volume 0 τ :=
    ⟨(hγ_ac.integrableOn_deriv_Ioc.norm.const_mul ‖q s₀‖).mono'
      (continuous_inner.comp_aestronglyMeasurable
        (hq.aestronglyMeasurable.prodMk hγ_ac.integrableOn_deriv_Ioc.aestronglyMeasurable))
      (by rw [ae_restrict_iff' measurableSet_Ioc]; exact Eventually.of_forall fun s hs ↦
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          (hs₀ (Ioc_subset_Icc_self hs)) (norm_nonneg _))), by simp [Ioc_eq_empty_of_le hτ.le]⟩
  have hint_H : IntervalIntegrable (fun s ↦ H (γ s, q s)) volume 0 τ :=
    (hH_cont.comp_continuousOn (hγ_ac.continuousOn.prodMk hq.continuousOn)).intervalIntegrable
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set S_n := (∫ s in (0 : ℝ)..τ, ‖deriv γ s‖) + τ + 1
  have hS : 0 < S_n := by
    have : 0 ≤ ∫ s in (0 : ℝ)..τ, ‖deriv γ s‖ :=
      intervalIntegral.integral_nonneg hτ.le fun _ _ ↦ norm_nonneg _
    linarith
  set η := ε / S_n; have hη : 0 < η := div_pos hε hS
  obtain ⟨δ₁, hδ₁, hq_δ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hq.continuousOn) η hη
  obtain ⟨δ₂, hδ₂, hH_δ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous <|
      hH_cont.comp_continuousOn ((hγ_c.comp continuousOn_fst mapsTo_fst_prod).prodMk
        (hq.continuousOn.comp continuousOn_snd mapsTo_snd_prod))) η hη
  set δ := min δ₁ δ₂; have hδ : 0 < δ := lt_min hδ₁ hδ₂
  obtain ⟨m, hm⟩ := exists_nat_gt (τ / δ); have hm_r : (0 : ℝ) < m := (div_pos hτ hδ).trans hm
  have hstep : τ / m < δ := (div_lt_iff₀ hm_r).mpr (by rwa [div_lt_iff₀ hδ, mul_comm] at hm)
  set t : ℕ → ℝ := fun k ↦ (k : ℝ) * τ / m
  have ht0 : t 0 = 0 := by simp [t]
  have htm : t m = τ := by simp [t, mul_div_cancel_left₀ τ hm_r.ne']
  have ht_mono : ∀ k < m, t k ≤ t (k + 1) := fun k _ ↦ by dsimp only [t]; gcongr; simp
  have ht_mem : ∀ k ≤ m, t k ∈ Icc (0 : ℝ) τ := fun k hk ↦ ⟨by dsimp only [t]; positivity, by
    dsimp only [t]; rw [div_le_iff₀ hm_r]; nlinarith [show (k : ℝ) ≤ m from Nat.cast_le.mpr hk]⟩
  have hsub_k : ∀ k < m, uIcc (t k) (t (k + 1)) ⊆ uIcc 0 τ := fun k hkm ↦ by
    rw [uIcc_of_le (ht_mono k hkm), uIcc_of_le hτ.le]
    exact Icc_subset_Icc (ht_mem k hkm.le).1 (ht_mem (k + 1) hkm).2
  let G_step : (ℝ → E) → ℕ → ℝ := fun η k ↦
    ⟪q (t k), η (t (k + 1)) - η (t k)⟫_ℝ - ∫ s in (t k)..(t (k + 1)), H (η s, q (t k))
  have hG_eq : ∀ {η : ℝ → E} {k}, k < m → AbsolutelyContinuousOnInterval η 0 τ →
      IntervalIntegrable (fun s ↦ ⟪q (t k), deriv η s⟫_ℝ - H (η s, q (t k)))
        volume (t k) (t (k + 1)) ∧
      G_step η k = ∫ s in (t k)..(t (k + 1)), (⟪q (t k), deriv η s⟫_ℝ - H (η s, q (t k))) := by
    intro η k hkm hη_ac; have hac := hη_ac.mono (hsub_k k hkm)
    obtain ⟨hin, heq⟩ := inner_deriv_intervalIntegrable_and_integral_coercive hac (q (t k))
    have hHi : IntervalIntegrable (fun s ↦ H (η s, q (t k))) volume (t k) (t (k + 1)) :=
      (hH_cont.comp_continuousOn (hac.continuousOn.prodMk continuousOn_const)).intervalIntegrable
    exact ⟨hin.sub hHi, by dsimp only [G_step]; rw [← heq, intervalIntegral.integral_sub hin hHi]⟩
  have hgrid : (∑ k ∈ Finset.range m, G_step γ k) ≤ coerciveMinimalAction L τ x y := by
    refine le_of_tendsto_of_tendsto (tendsto_finsetSum (f := fun k n ↦ G_step (γ_seq n) k)
      (Finset.range m) fun k hk ↦ ?_) hact_lim (Eventually.of_forall fun n ↦ ?_)
    · have hkm := Finset.mem_range.mp hk
      refine (tendsto_const_nhds.inner ((hγ_unif.tendsto_at (ht_mem (k + 1) hkm)).sub
        (hγ_unif.tendsto_at (ht_mem k hkm.le)))).sub
        (intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B)
          (Eventually.of_forall fun n ↦ ((hH_cont.comp_continuousOn
            (((hγ_seq n).1.mono (hsub_k k hkm)).continuousOn.prodMk continuousOn_const)).mono
              uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
          (Eventually.of_forall fun n ↦ Eventually.of_forall fun s hs ↦ by
            have hsu : s ∈ Icc 0 τ := by
              rw [uIoc_of_le (ht_mono k hkm)] at hs
              exact ⟨le_trans (ht_mem k hkm.le).1 hs.1.le, le_trans hs.2 (ht_mem (k + 1) hkm).2⟩
            simpa only [Real.norm_eq_abs] using
              hB (γ_seq n s) (q (t k)) (hγ_ball n s hsu) (hs₀ (ht_mem k hkm.le)))
          intervalIntegrable_const (Eventually.of_forall fun s hs ↦ by
            rw [uIoc_of_le (ht_mono k hkm)] at hs
            exact (hH_cont.tendsto (γ s, q (t k))).comp ((hγ_unif.tendsto_at
              ⟨le_trans (ht_mem k hkm.le).1 hs.1.le, le_trans hs.2 (ht_mem (k + 1) hkm).2⟩)
                |>.prodMk_nhds tendsto_const_nhds)))
    · have hsum := Finset.sum_le_sum (s := Finset.range m) fun k hk ↦
          show G_step (γ_seq n) k ≤ ∫ s in (t k)..(t (k + 1)), L (γ_seq n s, deriv (γ_seq n) s) by
        have hkm := Finset.mem_range.mp hk; obtain ⟨hGi, hGe⟩ := hG_eq hkm (hγ_seq n).1; rw [hGe]
        refine intervalIntegral.integral_mono_on (ht_mono k hkm) hGi
          ((hγ_seq n).2.2.2.mono_set (hsub_k k hkm)) fun s _ ↦ ?_
        have h := hL.inner_le_add_fenchelLagrangian (γ_seq n s) (deriv (γ_seq n) s) (q (t k))
        rw [real_inner_comm] at h; linarith
      rwa [intervalIntegral.sum_integral_adjacent_intervals
        (fun k hkm ↦ (hγ_seq n).2.2.2.mono_set (hsub_k k hkm)), ht0, htm] at hsum
  have hsum := Finset.sum_le_sum (s := Finset.range m) fun k hk ↦
      show (∫ s in (t k)..(t (k + 1)), (⟪q s, deriv γ s⟫_ℝ - H (γ s, q s))) ≤
        G_step γ k + ∫ s in (t k)..(t (k + 1)), (η * ‖deriv γ s‖ + η) by
    have hkm := Finset.mem_range.mp hk; obtain ⟨hGi, hGe⟩ := hG_eq hkm hγ_ac
    have hdi := ((hγ_di.norm.const_mul η).add
      (intervalIntegrable_const (c := η))).mono_set (hsub_k k hkm)
    rw [hGe, ← intervalIntegral.integral_add hGi hdi]
    refine intervalIntegral.integral_mono_on (ht_mono k hkm)
      ((hint_in.sub hint_H).mono_set (hsub_k k hkm)) (hGi.add hdi) fun s hs ↦ ?_
    have hsm : s ∈ Icc 0 τ :=
      ⟨le_trans (ht_mem k hkm.le).1 hs.1, le_trans hs.2 (ht_mem (k + 1) hkm).2⟩
    have hdst : dist s (t k) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      have : t (k + 1) - t k = τ / m := by dsimp only [t]; push_cast; ring
      linarith [hs.2]
    have hqc : ‖q s - q (t k)‖ ≤ η := by simpa only [dist_eq_norm] using
      (hq_δ s hsm (t k) (ht_mem k hkm.le) (lt_of_lt_of_le hdst (min_le_left _ _))).le
    have hHc : |H (γ s, q (t k)) - H (γ s, q s)| ≤ η := by
      simpa only [Real.dist_eq, Function.comp_apply] using
        (hH_δ (s, t k) ⟨hsm, ht_mem k hkm.le⟩ (s, s) ⟨hsm, hsm⟩
          (by rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]
              exact lt_of_lt_of_le hdst (min_le_right _ _))).le
    have hind : ⟪q s, deriv γ s⟫_ℝ - ⟪q (t k), deriv γ s⟫_ℝ ≤ η * ‖deriv γ s‖ := by
      rw [← inner_sub_left]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hqc (norm_nonneg _))
    linarith [le_abs_self (H (γ s, q (t k)) - H (γ s, q s))]
  rw [Finset.sum_add_distrib,
    intervalIntegral.sum_integral_adjacent_intervals
      (fun k hkm ↦ (hint_in.sub hint_H).mono_set (hsub_k k hkm)),
    intervalIntegral.sum_integral_adjacent_intervals
      (fun k hkm ↦
        ((hγ_di.norm.const_mul η).add intervalIntegrable_const).mono_set (hsub_k k hkm)),
    ht0, htm, intervalIntegral.integral_add (hγ_di.norm.const_mul η) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul] at hsum
  have h1 := mul_le_mul_of_nonneg_left
    (show (∫ s in (0 : ℝ)..τ, ‖deriv γ s‖) + τ ≤ S_n by dsimp only [S_n]; linarith) hη.le
  rw [div_mul_cancel₀ ε hS.ne'] at h1; linarith

private lemma integral_truncated_gradient_le_coercive (hL : IsCoerciveTonelliLagrangian L)
    (hτ : 0 < τ) {R_x : ℝ} {γ : ℝ → E} (hγ_ac : AbsolutelyContinuousOnInterval γ 0 τ)
    (hγ_ball : ∀ s : ℝ, γ s ∈ Metric.closedBall x R_x)
    (hcont_bound : ∀ q : ℝ → E, Continuous q →
      ∫ s in (0 : ℝ)..τ, (⟪q s, deriv γ s⟫_ℝ - fenchelLagrangian L (γ s, q s)) ≤
        coerciveMinimalAction L τ x y) (R : ℝ) :
    let pR := fun s ↦ if ‖deriv γ s‖ ≤ R then gradient (fun v ↦ L (γ s, v)) (deriv γ s) else 0
    IntegrableOn (fun s ↦ ⟪pR s, deriv γ s⟫_ℝ - fenchelLagrangian L (γ s, pR s))
        (Ioc 0 τ) volume ∧
      (∫ s in Ioc 0 τ, (⟪pR s, deriv γ s⟫_ℝ - fenchelLagrangian L (γ s, pR s))) ≤
        coerciveMinimalAction L τ x y := by
  intro pR; set H := fenchelLagrangian L
  have hH_cont := (hL.contDiff_fenchelLagrangian (k := 1) hL.contDiff).continuous
  set μ : Measure ℝ := volume.restrict (Ioc 0 τ)
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  set G : E × E → E := fun xv ↦ gradient (fun v' ↦ L (xv.1, v')) xv.2
  have hG_c : Continuous G :=
    continuous_snd.comp (contDiff_fiberGradientMap hL.contDiff).continuous
  obtain ⟨M₀, hM₀⟩ := ((isCompact_closedBall x R_x).prod
    (isCompact_closedBall (0 : E) R)).exists_bound_of_continuousOn hG_c.continuousOn
  set MR := max M₀ 1; have hMR : 0 < MR := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hpR_bdd : ∀ s, ‖pR s‖ ≤ MR := fun s ↦ by
    dsimp only [pR]; split_ifs with hs
    · exact (hM₀ (γ s, deriv γ s) ⟨hγ_ball s,
        by simpa only [Metric.mem_closedBall, dist_zero_right] using hs⟩).trans (le_max_left _ _)
    · rw [norm_zero]; exact hMR.le
  have hγ_c : ContinuousOn γ (Ioc 0 τ) :=
    hγ_ac.continuousOn.mono (Ioc_subset_Icc_self.trans (uIcc_of_le hτ.le).symm.subset)
  have hv_m : AEStronglyMeasurable (deriv γ) μ :=
    hγ_ac.integrableOn_deriv_Ioc.aestronglyMeasurable
  let v₀ : ℝ → E := hv_m.mk (deriv γ)
  have hS_m : MeasurableSet {s : ℝ | ‖v₀ s‖ ≤ R} :=
    measurableSet_le hv_m.stronglyMeasurable_mk.norm.measurable measurable_const
  have hpR_m : AEStronglyMeasurable pR μ := by
    refine ((hG_c.comp_aestronglyMeasurable ((hγ_c.aestronglyMeasurable measurableSet_Ioc).prodMk
      hv_m.stronglyMeasurable_mk.aestronglyMeasurable)).indicator hS_m).congr ?_
    filter_upwards [hv_m.ae_eq_mk] with s hs
    change Set.indicator {s : ℝ | ‖v₀ s‖ ≤ R} (fun s ↦ G (γ s, v₀ s)) s = pR s
    dsimp only [pR]
    rw [Set.indicator_apply]
    split_ifs with h1 h2
    · exact congrArg (fun u ↦ G (γ s, u)) hs.symm
    · exact (h2 (by change ‖v₀ s‖ ≤ R at h1; dsimp only [v₀] at h1; rwa [hs])).elim
    · exact (h1 (by change ‖v₀ s‖ ≤ R; dsimp only [v₀]; rwa [← hs])).elim
    · rfl
  have hpR_int : Integrable pR μ := Integrable.of_bound hpR_m MR (Eventually.of_forall hpR_bdd)
  choose g hg_err hg_int using fun k : ℕ ↦
    hpR_int.exists_boundedContinuous_lintegral_sub_le (ε := ((k : ℝ≥0∞) + 1)⁻¹)
      (ENNReal.inv_ne_zero.mpr (by simp))
  have hg_eLp : Tendsto (fun k ↦ eLpNorm (fun s ↦ g k s - pR s) 1 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [Nat.cast_add, Nat.cast_one] using
        ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
      (fun _ ↦ zero_le) fun k ↦ by
        rw [eLpNorm_one_eq_lintegral_eNorm
          (show AEStronglyMeasurable (fun s ↦ g k s - pR s) μ from
            ((hg_int k).sub hpR_int).aestronglyMeasurable)]
        simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_one,
          show (fun s ↦ ‖g k s - pR s‖ₑ) = fun s ↦ ‖pR s - g k s‖ₑ from
            funext fun s ↦ by rw [← eNorm_neg, neg_sub]] using hg_err k
  obtain ⟨ψ, _, hψ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hg_eLp).exists_seq_tendsto_ae
  let cl : E → E := fun v ↦ (MR / max MR ‖v‖) • v
  have hcl_c : Continuous cl := (continuous_const.div (continuous_const.max continuous_norm)
    fun v ↦ (lt_of_lt_of_le hMR (le_max_left MR ‖v‖)).ne').smul continuous_id
  have hcl_n : ∀ v, ‖cl v‖ ≤ MR := fun v ↦ by
    have hd : 0 < max MR ‖v‖ := lt_of_lt_of_le hMR (le_max_left MR ‖v‖)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hMR.le hd.le),
      div_mul_eq_mul_div, div_le_iff₀ hd]
    exact mul_le_mul_of_nonneg_left (le_max_right MR ‖v‖) hMR.le
  let q : ℕ → ℝ → E := fun k s ↦ cl (g (ψ k) s)
  have hq_c : ∀ k, Continuous (q k) := fun k ↦ hcl_c.comp (g (ψ k)).continuous
  let Φ : (ℝ → E) → ℝ → ℝ := fun v s ↦ ⟪v s, deriv γ s⟫_ℝ - H (γ s, v s)
  obtain ⟨BH, _, hBH⟩ := exists_fenchel_bound_on_closedBall hL x R_x MR
  let bnd := fun s ↦ MR * ‖deriv γ s‖ + BH
  have hbnd_i : Integrable bnd μ := (hγ_ac.integrableOn_deriv_Ioc.norm.const_mul MR).add
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
  have hnb : ∀ v : ℝ → E, (∀ s, ‖v s‖ ≤ MR) → ∀ s, ‖Φ v s‖ ≤ bnd s :=
    fun v hv s ↦ (norm_sub_le _ _).trans (add_le_add
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hv s) (norm_nonneg _)))
      (hBH (γ s) (v s) (hγ_ball s) (hv s)))
  have hpm : ∀ v : ℝ → E, AEStronglyMeasurable v μ → AEStronglyMeasurable (Φ v) μ := fun v hv ↦
    (continuous_inner.comp_aestronglyMeasurable
      (hv.prodMk hγ_ac.integrableOn_deriv_Ioc.aestronglyMeasurable)).sub
        (hH_cont.comp_aestronglyMeasurable
          ((hγ_c.aestronglyMeasurable measurableSet_Ioc).prodMk hv))
  have hlim := tendsto_integral_of_dominated_convergence bnd
    (fun k ↦ hpm (q k) (hq_c k).aestronglyMeasurable) hbnd_i
    (fun k ↦ Eventually.of_forall (hnb (q k) fun s ↦ hcl_n (g (ψ k) s)))
    (by filter_upwards [hψ_ae] with s hs
        have hq_s : Tendsto (fun k ↦ q k s) atTop (𝓝 (pR s)) :=
          (show cl (pR s) = pR s by
            simp only [cl, max_eq_left (hpR_bdd s), div_self hMR.ne', one_smul]) ▸
            (hcl_c.tendsto (pR s)).comp hs
        exact (hq_s.inner tendsto_const_nhds).sub ((hH_cont.tendsto (γ s, pR s)).comp
          (tendsto_const_nhds.prodMk_nhds hq_s)))
  exact ⟨hbnd_i.mono' (hpm pR hpR_m) (Eventually.of_forall (hnb pR hpR_bdd)),
    le_of_tendsto hlim (Eventually.of_forall fun k ↦ by
      simpa only [μ, ← intervalIntegral.integral_of_le hτ.le] using hcont_bound (q k) (hq_c k))⟩

end PrivateExistenceHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Tonelli's existence theorem for coercive Tonelli Lagrangians.** For any coercive `C²`
Tonelli Lagrangian `L : E × E → ℝ` on a finite-dimensional real inner product space, duration
`τ > 0`, and endpoints `x, y : E`, there exists an admissible absolutely continuous curve `γ`
connecting `x` to `y` in time `τ` attaining `coerciveMinimalAction L τ x y`. -/
theorem IsCoerciveTonelliLagrangian.exists_isCoerciveActionCurve_eq_coerciveMinimalAction
    {L : E × E → ℝ} (hL : IsCoerciveTonelliLagrangian L) {τ : ℝ} (hτ : 0 < τ) (x y : E) :
    ∃ γ : ℝ → E, IsCoerciveActionCurve L τ x y γ ∧
      (∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t)) = coerciveMinimalAction L τ x y := by
  have hne := hL.nonempty_coerciveActionValueSet hτ x y
  have hex : ∀ n : ℕ, ∃ η, IsCoerciveActionCurve L τ x y η ∧
      (∫ t in (0 : ℝ)..τ, L (η t, deriv η t)) <
        coerciveMinimalAction L τ x y + 1 / ((n : ℝ) + 1) :=
    fun n ↦
      let ⟨_, ⟨η, hη, rfl⟩, ha⟩ :=
        exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ (by positivity))
      ⟨η, hη, ha⟩
  choose γ_seq hγ_seq hγ_lt using hex
  have hact_lim : Tendsto (fun n ↦ ∫ t in (0 : ℝ)..τ, L (γ_seq n t, deriv (γ_seq n) t))
      atTop (𝓝 (coerciveMinimalAction L τ x y)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (fun n ↦ hL.coerciveMinimalAction_le_integral_of_isCoerciveActionCurve hτ (hγ_seq n))
      (fun n ↦ (hγ_lt n).le)
  obtain ⟨φ, γ, R_x, _, hφ_mono, hγ_ac, hγ0, hγτ, hγ_ball, hseq_ball, hγ_unif⟩ :=
    exists_ac_subseq_of_coerciveAction_le hL hτ hγ_seq
      (A := coerciveMinimalAction L τ x y + 1) fun n ↦ by
        linarith [hγ_lt n,
          show (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 from div_le_one_of_le₀ (by linarith) (by positivity)]
  have hcont_bound : ∀ q : ℝ → E, Continuous q →
      ∫ s in (0 : ℝ)..τ, (⟪q s, deriv γ s⟫_ℝ - fenchelLagrangian L (γ s, q s)) ≤
        coerciveMinimalAction L τ x y :=
    fun q hq ↦ integral_supporting_le_of_continuous_coercive hL hτ (fun n ↦ hγ_seq (φ n))
      (fun n t ht ↦ hseq_ball (φ n) t ht) hγ_ac hγ_unif (hact_lim.comp hφ_mono.tendsto_atTop) hq
  set H := fenchelLagrangian L
  obtain ⟨m₀, hm₀⟩ := hL.exists_lower_bound
  obtain ⟨B₀, _, hB₀⟩ := exists_fenchel_bound_on_closedBall hL x R_x 0
  set c₀ := min m₀ (-B₀); set μ : Measure ℝ := volume.restrict (Ioc 0 τ)
  have hc₀_i : Integrable (fun _ : ℝ ↦ c₀) μ := integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hsub_eq : ∀ f : ℝ → ℝ, Integrable f μ →
      (∫ s, (f s - c₀) ∂μ) = (∫ s, f s ∂μ) - τ * c₀ := fun f hf ↦ by
    rw [integral_sub hf hc₀_i, setIntegral_const, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hτ.le), sub_zero, smul_eq_mul]
  let pN : ℕ → ℝ → E := fun n s ↦
    if ‖deriv γ s‖ ≤ (n : ℝ) then gradient (fun v ↦ L (γ s, v)) (deriv γ s) else 0
  let gN : ℕ → ℝ → ℝ := fun n s ↦ ⟪pN n s, deriv γ s⟫_ℝ - H (γ s, pN n s) - c₀
  have hopt : ∀ s, ⟪gradient (fun v ↦ L (γ s, v)) (deriv γ s), deriv γ s⟫_ℝ -
      H (γ s, gradient (fun v ↦ L (γ s, v)) (deriv γ s)) = L (γ s, deriv γ s) := fun s ↦ by
    have heq := (hL.inner_eq_add_fenchelLagrangian_iff (γ s) (deriv γ s)
      (gradient (fun v ↦ L (γ s, v)) (deriv γ s))).mpr rfl
    rw [real_inner_comm] at heq; linarith
  have hgN_nn : ∀ n s, 0 ≤ gN n s := fun n s ↦ by
    dsimp only [gN, pN]; split_ifs with hs
    · rw [hopt s]; linarith [hm₀ (γ s) (deriv γ s), min_le_left m₀ (-B₀)]
    · rw [inner_zero_left, zero_sub]
      linarith [le_abs_self (H (γ s, 0)), hB₀ (γ s) 0 (hγ_ball s) (by simp),
        min_le_right m₀ (-B₀)]
  have hgN_lim : ∀ s, Tendsto (fun n ↦ ENNReal.ofReal (gN n s)) atTop
      (𝓝 (ENNReal.ofReal (L (γ s, deriv γ s) - c₀))) := fun s ↦ tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_ge_atTop ⌈‖deriv γ s‖⌉₊] with n hn
    simp only [gN, pN, (Nat.le_ceil _).trans (Nat.cast_le.mpr hn), ↓reduceIte, hopt s]
  have hgN_le : ∀ n : ℕ, Integrable (gN n) μ ∧
      (∫⁻ s, ENNReal.ofReal (gN n s) ∂μ) ≤
        ENNReal.ofReal (coerciveMinimalAction L τ x y - τ * c₀) := fun n ↦ by
    obtain ⟨hint, hle⟩ :=
      integral_truncated_gradient_le_coercive hL hτ hγ_ac hγ_ball hcont_bound n
    have hint' : Integrable (gN n) μ := hint.sub hc₀_i
    refine ⟨hint', ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint' (Eventually.of_forall (hgN_nn n))]
    exact ENNReal.ofReal_le_ofReal (by rw [hsub_eq _ hint]; linarith)
  have hfatou : ∫⁻ s, ENNReal.ofReal (L (γ s, deriv γ s) - c₀) ∂μ ≤
      ENNReal.ofReal (coerciveMinimalAction L τ x y - τ * c₀) := by
    calc ∫⁻ s, ENNReal.ofReal (L (γ s, deriv γ s) - c₀) ∂μ
        = ∫⁻ s, liminf (fun n ↦ ENNReal.ofReal (gN n s)) atTop ∂μ := by
            simp_rw [(hgN_lim _).liminf_eq]
      _ ≤ liminf (fun n ↦ ∫⁻ s, ENNReal.ofReal (gN n s) ∂μ) atTop :=
          lintegral_liminf_le' fun n ↦ (hgN_le n).1.aemeasurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal (coerciveMinimalAction L τ x y - τ * c₀) :=
          liminf_le_of_frequently_le' (Eventually.of_forall fun n ↦ (hgN_le n).2).frequently
  have hL_nn : ∀ s, 0 ≤ L (γ s, deriv γ s) - c₀ := fun s ↦ by
    linarith [hm₀ (γ s) (deriv γ s), min_le_left m₀ (-B₀)]
  have hL_sub_i : Integrable (fun s ↦ L (γ s, deriv γ s) - c₀) μ :=
    ⟨(hL.contDiff.continuous.comp_aestronglyMeasurable
      (((hγ_ac.continuousOn.mono (Ioc_subset_Icc_self.trans
        (uIcc_of_le hτ.le).symm.subset)).aestronglyMeasurable measurableSet_Ioc).prodMk
          hγ_ac.integrableOn_deriv_Ioc.aestronglyMeasurable)).sub aestronglyMeasurable_const, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hL_nn)]
      exact lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top⟩
  have hL_i : IntegrableOn (fun s ↦ L (γ s, deriv γ s)) (Ioc 0 τ) volume :=
    (hL_sub_i.add hc₀_i).congr (Eventually.of_forall fun s ↦ sub_add_cancel _ _)
  have hγ_adm : IsCoerciveActionCurve L τ x y γ :=
    ⟨hγ_ac, hγ0, hγτ, ⟨hL_i, by simp [Ioc_eq_empty_of_le hτ.le]⟩⟩
  have hmin_ge : 0 ≤ coerciveMinimalAction L τ x y - τ * c₀ := sub_nonneg.mpr <| le_csInf hne (by
    rintro _ ⟨η, hη, rfl⟩
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using
      intervalIntegral.integral_mono_on hτ.le intervalIntegrable_const hη.2.2.2
        fun s _ ↦ (min_le_left m₀ (-B₀)).trans (hm₀ (η s) (deriv η s)))
  have hact_le : (∫ s in (0 : ℝ)..τ, L (γ s, deriv γ s)) ≤ coerciveMinimalAction L τ x y := by
    rw [← ofReal_integral_eq_lintegral_ofReal hL_sub_i (Eventually.of_forall hL_nn),
      ENNReal.ofReal_le_ofReal_iff hmin_ge, hsub_eq _ hL_i,
      ← intervalIntegral.integral_of_le hτ.le] at hfatou; linarith
  exact ⟨γ, hγ_adm, le_antisymm hact_le
    (hL.coerciveMinimalAction_le_integral_of_isCoerciveActionCurve hτ hγ_adm)⟩

end CoerciveTonelliExistence

end CoerciveMinimalAction

end Dynamics
