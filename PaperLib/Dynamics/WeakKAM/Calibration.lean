/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.WeakKAM.ClosedMeasure
public import PaperLib.Dynamics.WeakKAM.Comparison
public import PaperLib.Dynamics.WeakKAM.MinimalAction

import PaperLib.Dynamics.WeakKAM.SmoothApprox
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Distance

/-!
# Domination, Calibrated Curves, Subsolution Closure, and Critical Value Min-Max

This module establishes the variational characterization of stationary Hamilton–Jacobi viscosity
subsolutions via the domination inequality, introduces finite-interval and backward infinite
calibrated curves together with their subinterval restriction and uniform Lipschitz regularity,
proves the closed-measure action lower bound for Mañé's variational principle, derives closure of
stationary viscosity subsolutions under equi-Lipschitz infima and convex combinations via quadratic
coercification, and proves the smooth min-max characterizations of Mañé's critical value.

## Main declarations

- `Dynamics.IsDominationSubsolution`: continuous functions dominated by `L + c` along every
  action-admissible curve.
- `Dynamics.IsStationaryHJSubsolution.sub_le_curveAction_add`,
  `Dynamics.IsStationaryHJSubsolution.sub_le_curveAction_add_of_lipschitzOnWith`,
  `Dynamics.isStationaryHJSubsolution_fenchelHamiltonian_of_isDominationSubsolution`,
  `Dynamics.isStationaryHJSubsolution_of_domination`,
  `Dynamics.isStationaryHJSubsolution_iff_isDominationSubsolution`,
  `Dynamics.isStationaryHJSubsolution_iff_domination`: equivalence between stationary viscosity
  subsolutions of `H (x, d_x u) = c` and domination by `L + c` (`L = fenchelLagrangianBundle I H`).
- `Dynamics.IsCalibratedCurveOn`, `Dynamics.IsBackwardCalibratedCurve`: finite-interval and
  backward infinite `u`-calibrated curves for `L + c`, with subinterval restriction
  (`Dynamics.IsCalibratedCurveOn.mono`, `Dynamics.IsBackwardCalibratedCurve.on_Icc`) and uniform
  a.e. velocity and Lipschitz bounds (`Dynamics.exists_calibrated_lipschitzConst`).
- `Dynamics.le_integral_fenchelLagrangian_add_const_of_isClosedMeasure`,
  `Dynamics.neg_le_integral_fenchelLagrangian_of_isClosedMeasure`: lower bound half of Mañé's
  variational principle for closed probability measures on `TangentBundle I M`.
- `Dynamics.isStationaryHJSubsolution_sInf_of_lipschitzWith`,
  `Dynamics.isStationaryHJSubsolution_sInf_set_of_lipschitzWith`,
  `Dynamics.isStationaryHJSubsolution_sum_of_lipschitzWith`,
  `Dynamics.isStationaryHJSubsolution_integral_weight_of_lipschitzWith`,
  `Dynamics.isStationaryHJSubsolution_integral_of_lipschitzWith`,
  `Dynamics.isStationaryHJSubsolution_sInf_of_superlinear`,
  `Dynamics.isStationaryHJSubsolution_sum_of_superlinear`,
  `Dynamics.isStationaryHJSubsolution_integral_of_superlinear`: closure of stationary viscosity
  subsolutions under equi-Lipschitz (and superlinear) infima, finite convex combinations, and
  normalized weight / probability integrals.
- `Dynamics.criticalValue_eq_sInf_sSup_contMDiff_top`,
  `Dynamics.criticalValue_eq_sInf_sSup_contMDiff_one`: `C^∞` and `C¹` min-max characterizations of
  Mañé's critical value for continuous fiberwise convex superlinear Hamiltonians.
-/

@[expose] public section

open Bundle Filter Manifold MeasureTheory Metric Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff ENNReal Manifold NNReal

noncomputable section

namespace Dynamics

/-! ### Domination subsolutions -/

section DominationDefs

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] (I : ModelWithCorners ℝ E H_mod)
  {M : Type*} [PseudoMetricSpace M] [ChartedSpace H_mod M]

/-- A function `u : M → ℝ` is a **domination subsolution** for `L + c` if `u` is continuous and
satisfies `u (γ b) - u (γ a) ≤ curveAction I L γ a b + c * (b - a)` along every action-admissible
curve `γ` on `[a, b]` (`a ≤ b`). -/
def IsDominationSubsolution (L : TangentBundle I M → ℝ) (c : ℝ) (u : M → ℝ) : Prop :=
  Continuous u ∧
    ∀ a b : ℝ, a ≤ b → ∀ γ : ℝ → M, IsActionAdmissibleOn I L γ a b →
      u (γ b) - u (γ a) ≤ curveAction I L γ a b + c * (b - a)

/-- Definitional equality for `Dynamics.IsDominationSubsolution`. -/
lemma isDominationSubsolution_def (L : TangentBundle I M → ℝ) (c : ℝ) (u : M → ℝ) :
    IsDominationSubsolution I L c u =
      (Continuous u ∧
        ∀ a b : ℝ, a ≤ b → ∀ γ : ℝ → M, IsActionAdmissibleOn I L γ a b →
          u (γ b) - u (γ a) ≤ curveAction I L γ a b + c * (b - a)) := rfl

variable {I}

/-- Unfolding characterization of `Dynamics.IsDominationSubsolution`. -/
@[simp, grind =]
lemma isDominationSubsolution_iff {L : TangentBundle I M → ℝ} {c : ℝ} {u : M → ℝ} :
    IsDominationSubsolution I L c u ↔
      Continuous u ∧
        ∀ a b : ℝ, a ≤ b → ∀ γ : ℝ → M, IsActionAdmissibleOn I L γ a b →
          u (γ b) - u (γ a) ≤ curveAction I L γ a b + c * (b - a) := Iff.rfl

/-- Every domination subsolution is continuous. -/
lemma IsDominationSubsolution.continuous {L : TangentBundle I M → ℝ} {c : ℝ} {u : M → ℝ}
    (hu : IsDominationSubsolution I L c u) : Continuous u := hu.1

/-- Unpacking the domination inequality along an action-admissible curve `γ` on `[a, b]`. -/
lemma IsDominationSubsolution.sub_le_curveAction_add {L : TangentBundle I M → ℝ} {c : ℝ}
    {u : M → ℝ} (hu : IsDominationSubsolution I L c u) {a b : ℝ} (hab : a ≤ b)
    {γ : ℝ → M} (hγ : IsActionAdmissibleOn I L γ a b) :
    u (γ b) - u (γ a) ≤ curveAction I L γ a b + c * (b - a) :=
  hu.2 a b hab γ hγ

/-- Adding a constant preserves `Dynamics.IsDominationSubsolution`. -/
lemma IsDominationSubsolution.add_const {L : TangentBundle I M → ℝ} {c : ℝ} {u : M → ℝ}
    (hu : IsDominationSubsolution I L c u) (k : ℝ) :
    IsDominationSubsolution I L c (fun x ↦ u x + k) :=
  ⟨hu.1.add continuous_const, fun a b hab γ hγ ↦ by
    have h := hu.2 a b hab γ hγ
    linarith⟩

/-- Monotonicity of `Dynamics.IsDominationSubsolution` in the energy level `c`. -/
lemma IsDominationSubsolution.mono_level {L : TangentBundle I M → ℝ} {c₁ c₂ : ℝ} {u : M → ℝ}
    (hc : c₁ ≤ c₂) (hu : IsDominationSubsolution I L c₁ u) :
    IsDominationSubsolution I L c₂ u :=
  ⟨hu.1, fun a b hab γ hγ ↦ by
    have h := hu.2 a b hab γ hγ
    have hsub : 0 ≤ b - a := sub_nonneg.2 hab
    nlinarith⟩

end DominationDefs

section DominationLipschitz

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- On a compact smooth Riemannian manifold, a domination subsolution for a continuous Lagrangian
`L` satisfies the domination inequality along every Lipschitz curve `γ` on `[a, b]`. -/
theorem IsDominationSubsolution.sub_le_curveAction_add_of_lipschitzOnWith
    {L : TangentBundle I M → ℝ} (hL_cont : Continuous L) {c : ℝ} {u : M → ℝ}
    (hu : IsDominationSubsolution I L c u) {a b : ℝ} {K : ℝ≥0} (hab : a ≤ b)
    {γ : ℝ → M} (hLip : LipschitzOnWith K γ (Icc a b)) :
    u (γ b) - u (γ a) ≤ curveAction I L γ a b + c * (b - a) :=
  hu.sub_le_curveAction_add hab (isActionAdmissibleOn_of_lipschitzOnWith hL_cont hab hLip)

end DominationLipschitz

/-! ### Subsolution–domination equivalence -/

section DominationConverseGeneral

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **Converse domination implication (general continuous Lagrangian).** On a boundaryless `C¹`
Riemannian manifold, any domination subsolution `u` for `L + c` with continuous `L` is a
stationary viscosity subsolution of `fenchelHamiltonian I L (x, d_x u) = c`. -/
theorem isStationaryHJSubsolution_fenchelHamiltonian_of_isDominationSubsolution
    {L : TangentBundle I M → ℝ} (hL_cont : Continuous L) {c : ℝ} {u : M → ℝ}
    (hu : IsDominationSubsolution I L c u) :
    IsStationaryHJSubsolution I (fenchelHamiltonian I L) c u := by
  refine isStationaryHJSubsolution_iff.2 ⟨hu.continuous, fun x₀ φ hφ hmax ↦ ?_⟩
  rw [fenchelHamiltonian_apply]
  refine csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_
  rintro _ ⟨v, rfl⟩
  let p : TangentSpace I x₀ →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) φ x₀
  suffices hle : p v ≤ L (TotalSpace.mk' E x₀ v) + c by
    change p v - L (TotalSpace.mk' E x₀ v) ≤ c
    linarith
  obtain ⟨γ, hγ0, hγ_c1, hγ_vel⟩ :=
    TauCeti.Manifold.exists_contMDiffAt_curveVelocity_eq (I := I) (n := 1) le_rfl x₀ v (0 : ℝ)
  have hopen_c1 : IsOpen {s : ℝ | ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ s} :=
    TauCeti.isOpen_setOfPred_contMDiffAt (by simp)
  obtain ⟨δ₁, hδ₁, hδ₁_c1⟩ := Metric.isOpen_iff.1 hopen_c1 0 hγ_c1
  obtain ⟨δ₂, hδ₂, K, hLip⟩ :=
    TauCeti.IsRiemannianManifold.exists_lipschitzOnWith_of_contMDiffAt hγ_c1
  have hmax_ev : ∀ᶠ s in 𝓝 (0 : ℝ), u (γ s) - φ (γ s) ≤ u x₀ - φ x₀ := by
    have ht : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 x₀) := by
      simpa [hγ0] using hγ_c1.continuousAt.tendsto
    exact ht.eventually hmax
  obtain ⟨δ₃, hδ₃, hδ₃_max⟩ := Metric.eventually_nhds_iff_ball.1 hmax_ev
  let δ : ℝ := min δ₁ (min δ₂ δ₃)
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
  have hγ_on : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (ball (0 : ℝ) δ) := fun s hs ↦
    (hδ₁_c1 (ball_subset_ball (min_le_left _ _) hs)).contMDiffWithinAt
  have hlift_cont : ContinuousOn (curveVelocityLift I γ) (ball (0 : ℝ) δ) :=
    ContMDiffOn.continuousOn_curveVelocityLift hγ_on isOpen_ball
  let f : ℝ → ℝ := fun s ↦ L (curveVelocityLift I γ s) + c
  have hf_cont : ContinuousOn f (ball (0 : ℝ) δ) :=
    (hL_cont.comp_continuousOn hlift_cont).add continuousOn_const
  have hf_cont0 : ContinuousAt f 0 :=
    hf_cont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ))
  let g : ℝ → ℝ := φ ∘ γ
  have hg_deriv : HasDerivAt g (p v) 0 := by
    have hcd := TauCeti.Manifold.hasDerivAt_comp_curve (g := φ)
      (by rw [hγ0]; exact hφ.mdifferentiableAt one_ne_zero)
      (TauCeti.Manifold.hasMFDerivAt_curveVelocity (hγ_c1.mdifferentiableAt one_ne_zero))
    have hmv : mvfderiv I φ (γ 0) (curveVelocity I γ 0) = p v := by
      have h : (mvfderiv I φ (γ 0) (curveVelocity I γ 0) : ℝ) =
          (mfderiv I 𝓘(ℝ) φ (γ 0) : TangentSpace I (γ 0) →L[ℝ] ℝ) (curveVelocity I γ 0) := rfl
      rw [h, hγ_vel]
      dsimp only [p]
      rw [hγ0]
      rfl
    rwa [hmv] at hcd
  let F : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, f s
  have hF_deriv : HasDerivAt F (f 0) 0 := by
    have hint : IntervalIntegrable f volume 0 0 := IntervalIntegrable.refl
    have hsm : StronglyMeasurableAtFilter f (𝓝 (0 : ℝ)) volume :=
      hf_cont.stronglyMeasurableAtFilter isOpen_ball 0 (mem_ball_self hδ)
    exact intervalIntegral.integral_hasDerivAt_right hint hsm hf_cont0
  have hneg : Tendsto (fun t : ℝ ↦ -t) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact neg_ne_zero.2 (ne_of_gt ht)
  have hlim_g : Tendsto (fun t : ℝ ↦ slope g 0 (-t)) (𝓝[>] (0 : ℝ)) (𝓝 (p v)) :=
    (hasDerivAt_iff_tendsto_slope.1 hg_deriv).comp hneg
  have hlim_F : Tendsto (fun t : ℝ ↦ slope F 0 (-t)) (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
    (hasDerivAt_iff_tendsto_slope.1 hF_deriv).comp hneg
  have hslope_le : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope g 0 (-t) ≤ slope F 0 (-t) := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    have ht_pos : 0 < t := ht.1
    have hIcc_sub : Icc (-t) 0 ⊆ ball (0 : ℝ) δ := fun s hs ↦ by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [hs.1, hs.2, ht.2]
    have hLip_t : LipschitzOnWith K γ (Icc (-t) 0) :=
      hLip.mono (hIcc_sub.trans (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))))
    have hAC : AbsolutelyContinuousOnInterval γ (-t) 0 :=
      (hLip_t.mono (uIcc_of_le (by linarith)).subset).absolutelyContinuousOnInterval
    have hint_L : IntervalIntegrable (fun s ↦ L (curveVelocityLift I γ s)) volume (-t) 0 := by
      have hcont_L : ContinuousOn (fun s ↦ L (curveVelocityLift I γ s)) (uIcc (-t) 0) := by
        rw [uIcc_of_le (by linarith)]
        exact (hL_cont.comp_continuousOn hlift_cont).mono hIcc_sub
      exact hcont_L.intervalIntegrable
    have hadm : IsActionAdmissibleOn I L γ (-t) 0 := ⟨hAC, hint_L⟩
    have hdom := hu.sub_le_curveAction_add (by linarith : -t ≤ 0) hadm
    have hmax_t : u (γ (-t)) - φ (γ (-t)) ≤ u x₀ - φ x₀ := by
      refine hδ₃_max (-t)
        (ball_subset_ball (show δ ≤ δ₃ from (min_le_right _ _).trans (min_le_right _ _)) ?_)
      exact hIcc_sub (left_mem_Icc.2 (by linarith))
    have hφ_le : g 0 - g (-t) ≤ ∫ s in (-t)..0, f s := by
      have hint_f : ∫ s in (-t)..0, f s = curveAction I L γ (-t) 0 + c * (0 - -t) := by
        rw [intervalIntegral.integral_add hint_L intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul, mul_comm (0 - -t) c, curveAction_apply]
      dsimp only [g, Function.comp_apply]
      rw [hγ0] at hdom ⊢
      linarith
    have hF_eq : F 0 - F (-t) = ∫ s in (-t)..0, f s := by
      dsimp only [F]
      rw [intervalIntegral.integral_same, zero_sub, intervalIntegral.integral_symm, neg_neg]
    rw [slope_def_field, slope_def_field]
    have h1 : (g (-t) - g 0) / (-t - 0) = (g 0 - g (-t)) / t := by
      field_simp [ht_pos.ne']; ring
    have h2 : (F (-t) - F 0) / (-t - 0) = (F 0 - F (-t)) / t := by
      field_simp [ht_pos.ne']; ring
    rw [h1, h2, hF_eq]
    exact div_le_div_of_nonneg_right hφ_le ht_pos.le
  have hle0 : p v ≤ f 0 := le_of_tendsto_of_tendsto hlim_g hlim_F hslope_le
  have hf0 : f 0 = L (TotalSpace.mk' E x₀ v) + c := by
    dsimp only [f]
    have hlift0 : curveVelocityLift I γ 0 = TotalSpace.mk' E x₀ v := by
      rw [curveVelocityLift_apply, hγ_vel]
      exact TotalSpace.ext hγ0 (by cases hγ0; rfl)
    rw [hlift0]
  rwa [hf0] at hle0

end DominationConverseGeneral

section SubsolutionDominationEquiv

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **Forward domination inequality.** On a compact finite-dimensional smooth Riemannian manifold
without boundary, if `H` is continuous, fiberwise convex, and fiberwise superlinear, then any
stationary viscosity subsolution `u` of `H (x, d_x u) = c` satisfies
`u (γ b) - u (γ a) ≤ curveAction I (fenchelLagrangianBundle I H) γ a b + c * (b - a)` along every
action-admissible curve `γ` on `[a, b]` (`a ≤ b`). -/
theorem IsStationaryHJSubsolution.sub_le_curveAction_add
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {c : ℝ} {u : M → ℝ} (hu : IsStationaryHJSubsolution I H c u)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → M}
    (hγ : IsActionAdmissibleOn I (fenchelLagrangianBundle I H) γ a b) :
    u (γ b) - u (γ a) ≤ curveAction I (fenchelLagrangianBundle I H) γ a b + c * (b - a) := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hden : 0 < 2 + (b - a) := by linarith
  let ε : ℝ := δ / (2 + (b - a))
  have hε : 0 < ε := div_pos hδ hden
  obtain ⟨v, hv_sm, hv_close, hv_H⟩ :=
    exists_contMDiff_approx_of_isStationaryHJSubsolution hH_cont hH_conv hH_sup hu hε
  have hv1 : ContMDiff I 𝓘(ℝ) 1 v := hv_sm.of_le (by simp)
  have heq_dv : (fun t ↦ differentialLift I v (curveVelocityLift I γ t)) =
      fun t ↦ mfderiv I 𝓘(ℝ) v (γ t) (curveVelocity I γ t) := by
    ext t
    rw [differentialLift_apply, curveVelocityLift_proj, curveVelocityLift_snd]
  have hftc : ∫ t in a..b, differentialLift I v (curveVelocityLift I γ t) = v (γ b) - v (γ a) := by
    rw [heq_dv]
    exact hγ.1.integral_mfderiv_curveVelocity_eq_sub (I := I) hv1
  have hint_lhs :
      IntervalIntegrable (fun t ↦ differentialLift I v (curveVelocityLift I γ t)) volume a b := by
    rw [heq_dv]
    exact hγ.1.intervalIntegrable_mfderiv_curveVelocity (I := I) hv1
  have hint_rhs : IntervalIntegrable
      (fun t ↦ fenchelLagrangianBundle I H (curveVelocityLift I γ t) + (c + ε)) volume a b :=
    hγ.2.add intervalIntegrable_const
  have hpt : ∀ t : ℝ, differentialLift I v (curveVelocityLift I γ t) ≤
      fenchelLagrangianBundle I H (curveVelocityLift I γ t) + (c + ε) := fun t ↦ by
    let p : TangentSpace I (γ t) →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) v (γ t)
    have hYF := apply_le_fenchelLagrangianBundle_add hH_cont hH_sup (curveVelocityLift I γ t) p
    have hH : H (TotalSpace.mk' (E →L[ℝ] ℝ) (γ t) p) ≤ c + ε := hv_H (γ t)
    rw [curveVelocityLift_proj, curveVelocityLift_snd] at hYF
    rw [differentialLift_apply, curveVelocityLift_proj, curveVelocityLift_snd]
    change p (curveVelocity I γ t) ≤ _
    linarith
  have hint_le := intervalIntegral.integral_mono hab hint_lhs hint_rhs hpt
  rw [hftc, intervalIntegral.integral_add hγ.2 intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a) (c + ε),
    ← curveAction_apply] at hint_le
  have hb := (abs_le.1 (hv_close (γ b))).1
  have ha := (abs_le.1 (hv_close (γ a))).2
  have hε_mul : (2 + (b - a)) * ε = δ := mul_div_cancel₀ δ hden.ne'
  linarith

/-- **Forward domination inequality for Lipschitz curves.** Every curve `γ` that is `K`-Lipschitz
on `[a, b]` (`a ≤ b`) is automatically action-admissible for `fenchelLagrangianBundle I H`, so any
stationary viscosity subsolution `u` of `H (x, d_x u) = c` satisfies the domination inequality
along `γ`. -/
theorem IsStationaryHJSubsolution.sub_le_curveAction_add_of_lipschitzOnWith
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {c : ℝ} {u : M → ℝ} (hu : IsStationaryHJSubsolution I H c u)
    {a b : ℝ} {K : ℝ≥0} (hab : a ≤ b) {γ : ℝ → M} (hLip : LipschitzOnWith K γ (Icc a b)) :
    u (γ b) - u (γ a) ≤ curveAction I (fenchelLagrangianBundle I H) γ a b + c * (b - a) :=
  hu.sub_le_curveAction_add hH_cont hH_conv hH_sup hab
    (isActionAdmissibleOn_of_lipschitzOnWith
      (continuous_fenchelLagrangianBundle hH_cont hH_sup) hab hLip)

/-- Every stationary viscosity subsolution of `H (x, d_x u) = c` is a domination subsolution for
`fenchelLagrangianBundle I H + c`. -/
theorem IsStationaryHJSubsolution.isDominationSubsolution
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {c : ℝ} {u : M → ℝ} (hu : IsStationaryHJSubsolution I H c u) :
    IsDominationSubsolution I (fenchelLagrangianBundle I H) c u :=
  ⟨hu.continuous, fun _ _ hab _ hγ ↦
    hu.sub_le_curveAction_add hH_cont hH_conv hH_sup hab hγ⟩

/-- **Converse domination implication for a Fenchel Lagrangian.** On a compact finite-dimensional
smooth Riemannian manifold without boundary, a domination subsolution `u` for
`fenchelLagrangianBundle I H + c` is a stationary viscosity subsolution of `H (x, d_x u) = c`. -/
theorem IsDominationSubsolution.isStationaryHJSubsolution
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {c : ℝ} {u : M → ℝ}
    (hu : IsDominationSubsolution I (fenchelLagrangianBundle I H) c u) :
    IsStationaryHJSubsolution I H c u := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  have hL_cont : Continuous (fenchelLagrangianBundle I H) :=
    continuous_fenchelLagrangianBundle hH_cont hH_sup
  have hsub := isStationaryHJSubsolution_fenchelHamiltonian_of_isDominationSubsolution hL_cont hu
  rwa [fenchelHamiltonian_fenchelLagrangianBundle hH_conv hH_cont hH_sup] at hsub

/-- **Converse domination implication (unbundled form).** If `u : M → ℝ` is continuous and
satisfies `u (γ b) - u (γ a) ≤ curveAction I (fenchelLagrangianBundle I H) γ a b + c * (b - a)`
along every action-admissible curve `γ` on `[a, b]` (`a ≤ b`), then `u` is a stationary viscosity
subsolution of `H (x, d_x u) = c`. -/
theorem isStationaryHJSubsolution_of_domination
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {c : ℝ} {u : M → ℝ} (hu_cont : Continuous u)
    (hdom : ∀ a b : ℝ, a ≤ b → ∀ γ : ℝ → M,
      IsActionAdmissibleOn I (fenchelLagrangianBundle I H) γ a b →
        u (γ b) - u (γ a) ≤ curveAction I (fenchelLagrangianBundle I H) γ a b + c * (b - a)) :
    IsStationaryHJSubsolution I H c u :=
  IsDominationSubsolution.isStationaryHJSubsolution hH_cont hH_conv hH_sup ⟨hu_cont, hdom⟩

/-- **Subsolution–Domination Equivalence (predicate form).** On a compact finite-dimensional
smooth Riemannian manifold without boundary, `u` is a stationary viscosity subsolution of
`H (x, d_x u) = c` if and only if `u` is a domination subsolution for
`fenchelLagrangianBundle I H + c`. -/
theorem isStationaryHJSubsolution_iff_isDominationSubsolution
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {c : ℝ} {u : M → ℝ} :
    IsStationaryHJSubsolution I H c u ↔
      IsDominationSubsolution I (fenchelLagrangianBundle I H) c u :=
  ⟨fun hu ↦ hu.isDominationSubsolution hH_cont hH_conv hH_sup,
    fun hu ↦ hu.isStationaryHJSubsolution hH_cont hH_conv hH_sup⟩

/-- **Subsolution–Domination Equivalence.** On a compact finite-dimensional smooth Riemannian
manifold without boundary, `u : M → ℝ` is a stationary viscosity subsolution of `H (x, d_x u) = c`
if and only if `u` is continuous and satisfies
`u (γ b) - u (γ a) ≤ curveAction I (fenchelLagrangianBundle I H) γ a b + c * (b - a)` along every
action-admissible curve `γ` on `[a, b]` (`a ≤ b`). -/
theorem isStationaryHJSubsolution_iff_domination
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {c : ℝ} {u : M → ℝ} :
    IsStationaryHJSubsolution I H c u ↔
      Continuous u ∧
        ∀ a b : ℝ, a ≤ b → ∀ γ : ℝ → M,
          IsActionAdmissibleOn I (fenchelLagrangianBundle I H) γ a b →
            u (γ b) - u (γ a) ≤
              curveAction I (fenchelLagrangianBundle I H) γ a b + c * (b - a) :=
  isStationaryHJSubsolution_iff_isDominationSubsolution hH_cont hH_conv hH_sup

end SubsolutionDominationEquiv

/-! ### Calibrated curves -/

section CalibratedDefs

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] (I : ModelWithCorners ℝ E H_mod)
  {M : Type*} [PseudoMetricSpace M] [ChartedSpace H_mod M]

/-- A curve `γ : ℝ → M` is **`u`-calibrated for `L + c` on `[a, b]`** if it is action-admissible
on `[a, b]` and achieves equality in the domination inequality:
`u (γ b) - u (γ a) = curveAction I L γ a b + c * (b - a)`. -/
def IsCalibratedCurveOn (L : TangentBundle I M → ℝ) (c : ℝ) (u : M → ℝ) (γ : ℝ → M)
    (a b : ℝ) : Prop :=
  IsActionAdmissibleOn I L γ a b ∧
    u (γ b) - u (γ a) = curveAction I L γ a b + c * (b - a)

/-- Definitional equality for `Dynamics.IsCalibratedCurveOn`. -/
lemma isCalibratedCurveOn_def (L : TangentBundle I M → ℝ) (c : ℝ) (u : M → ℝ) (γ : ℝ → M)
    (a b : ℝ) :
    IsCalibratedCurveOn I L c u γ a b =
      (IsActionAdmissibleOn I L γ a b ∧
        u (γ b) - u (γ a) = curveAction I L γ a b + c * (b - a)) := rfl

/-- A curve `γ : ℝ → M` is a **backward infinite `u`-calibrated curve** for `L + c` if it is
`u`-calibrated for `L + c` on `[-t, 0]` for every `t ≥ 0`. -/
def IsBackwardCalibratedCurve (L : TangentBundle I M → ℝ) (c : ℝ) (u : M → ℝ)
    (γ : ℝ → M) : Prop :=
  ∀ t : ℝ, 0 ≤ t → IsCalibratedCurveOn I L c u γ (-t) 0

/-- Definitional equality for `Dynamics.IsBackwardCalibratedCurve`. -/
lemma isBackwardCalibratedCurve_def (L : TangentBundle I M → ℝ) (c : ℝ) (u : M → ℝ)
    (γ : ℝ → M) :
    IsBackwardCalibratedCurve I L c u γ =
      (∀ t : ℝ, 0 ≤ t → IsCalibratedCurveOn I L c u γ (-t) 0) := rfl

variable {I}

/-- Unfolding characterization of `Dynamics.IsCalibratedCurveOn`. -/
@[simp, grind =]
lemma isCalibratedCurveOn_iff {L : TangentBundle I M → ℝ} {c : ℝ} {u : M → ℝ} {γ : ℝ → M}
    {a b : ℝ} :
    IsCalibratedCurveOn I L c u γ a b ↔
      IsActionAdmissibleOn I L γ a b ∧
        u (γ b) - u (γ a) = curveAction I L γ a b + c * (b - a) := Iff.rfl

/-- Unfolding characterization of `Dynamics.IsBackwardCalibratedCurve`. -/
@[simp, grind =]
lemma isBackwardCalibratedCurve_iff {L : TangentBundle I M → ℝ} {c : ℝ} {u : M → ℝ} {γ : ℝ → M} :
    IsBackwardCalibratedCurve I L c u γ ↔
      ∀ t : ℝ, 0 ≤ t → IsCalibratedCurveOn I L c u γ (-t) 0 := Iff.rfl

/-- Every calibrated curve is action-admissible on `[a, b]`. -/
lemma IsCalibratedCurveOn.admissible {L : TangentBundle I M → ℝ} {c : ℝ} {u : M → ℝ} {γ : ℝ → M}
    {a b : ℝ} (hγ : IsCalibratedCurveOn I L c u γ a b) :
    IsActionAdmissibleOn I L γ a b := hγ.1

/-- Calibration identity `u (γ b) - u (γ a) = curveAction I L γ a b + c * (b - a)`. -/
lemma IsCalibratedCurveOn.action_eq {L : TangentBundle I M → ℝ} {c : ℝ} {u : M → ℝ} {γ : ℝ → M}
    {a b : ℝ} (hγ : IsCalibratedCurveOn I L c u γ a b) :
    u (γ b) - u (γ a) = curveAction I L γ a b + c * (b - a) := hγ.2

/-- Adding a constant to `u` preserves `Dynamics.IsCalibratedCurveOn`. -/
lemma IsCalibratedCurveOn.add_const {L : TangentBundle I M → ℝ} {c : ℝ} {u : M → ℝ} {γ : ℝ → M}
    {a b : ℝ} (hγ : IsCalibratedCurveOn I L c u γ a b) (k : ℝ) :
    IsCalibratedCurveOn I L c (fun x ↦ u x + k) γ a b :=
  ⟨hγ.1, by have h := hγ.2; linarith⟩

/-- Extracting finite-interval calibration on `[-t, 0]` (`0 ≤ t`) from a backward calibrated
curve. -/
lemma IsBackwardCalibratedCurve.on_neg_zero {L : TangentBundle I M → ℝ} {c : ℝ} {u : M → ℝ}
    {γ : ℝ → M} (hγ : IsBackwardCalibratedCurve I L c u γ) {t : ℝ} (ht : 0 ≤ t) :
    IsCalibratedCurveOn I L c u γ (-t) 0 := hγ t ht

/-- Adding a constant to `u` preserves `Dynamics.IsBackwardCalibratedCurve`. -/
lemma IsBackwardCalibratedCurve.add_const {L : TangentBundle I M → ℝ} {c : ℝ} {u : M → ℝ}
    {γ : ℝ → M} (hγ : IsBackwardCalibratedCurve I L c u γ) (k : ℝ) :
    IsBackwardCalibratedCurve I L c (fun x ↦ u x + k) γ :=
  fun t ht ↦ (hγ t ht).add_const k

end CalibratedDefs

section CalibratedClosure

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M]

/-- Any curve is calibrated on a degenerate interval `[a, a]`. -/
theorem IsCalibratedCurveOn.refl (L : TangentBundle I M → ℝ) (c : ℝ) (u : M → ℝ) (γ : ℝ → M)
    (a : ℝ) : IsCalibratedCurveOn I L c u γ a a :=
  ⟨isActionAdmissibleOn_refl L γ a, by simp [curveAction_apply]⟩

/-- Time-translation `s ↦ γ (s + τ)` preserves calibration from `[a + τ, b + τ]` to `[a, b]`. -/
theorem IsCalibratedCurveOn.comp_add_right {L : TangentBundle I M → ℝ} {c : ℝ} {u : M → ℝ}
    {γ : ℝ → M} {a b τ : ℝ} (hγ : IsCalibratedCurveOn I L c u γ (a + τ) (b + τ)) :
    IsCalibratedCurveOn I L c u (fun s ↦ γ (s + τ)) a b :=
  ⟨isActionAdmissibleOn_comp_add_right hγ.1, by
    rw [curveAction_comp_add_right]
    have h := hγ.2
    linarith⟩

/-- Concatenating two calibrated curves matching at the junction yields a calibrated curve on the
combined interval. -/
theorem IsCalibratedCurveOn.piecewise {L : TangentBundle I M → ℝ} {c : ℝ} {u : M → ℝ}
    {γ₁ γ₂ : ℝ → M} {a b d : ℝ} (hab : a ≤ b) (hbd : b ≤ d)
    (h₁ : IsCalibratedCurveOn I L c u γ₁ a b) (h₂ : IsCalibratedCurveOn I L c u γ₂ b d)
    (hjoin : γ₁ b = γ₂ b) :
    IsCalibratedCurveOn I L c u (fun t ↦ if t ≤ b then γ₁ t else γ₂ t) a d := by
  refine ⟨isActionAdmissibleOn_piecewise hab hbd h₁.1 h₂.1 hjoin, ?_⟩
  rw [curveAction_piecewise hab hbd h₁.1 h₂.1 hjoin]
  have ha : (if a ≤ b then γ₁ a else γ₂ a) = γ₁ a := ite_eq_left hab
  have hd : (if d ≤ b then γ₁ d else γ₂ d) = γ₂ d := by
    rcases hbd.eq_or_lt with rfl | hlt
    · simp [hjoin]
    · exact ite_eq_right hlt.not_ge
  dsimp only
  rw [ha, hd]
  have h1 := h₁.2
  have h2 := h₂.2
  rw [hjoin] at h1
  linarith

/-- **Subinterval restriction for calibrated curves (domination form).** If `u` is a domination
subsolution for `L + c` and `γ` is `u`-calibrated on `[a, b]`, then `γ` is `u`-calibrated on every
subinterval `[a', b'] ⊆ [a, b]` (`a ≤ a' ≤ b' ≤ b`). -/
theorem IsCalibratedCurveOn.mono_of_isDominationSubsolution
    {L : TangentBundle I M → ℝ} {c : ℝ} {u : M → ℝ}
    (hu : IsDominationSubsolution I L c u) {γ : ℝ → M} {a b a' b' : ℝ}
    (hγ : IsCalibratedCurveOn I L c u γ a b)
    (haa' : a ≤ a') (ha'b' : a' ≤ b') (hb'b : b' ≤ b) :
    IsCalibratedCurveOn I L c u γ a' b' := by
  have hab : a ≤ b := haa'.trans (ha'b'.trans hb'b)
  have hsub₁ : uIcc a a' ⊆ uIcc a b := by
    rw [uIcc_of_le haa', uIcc_of_le hab]; exact Icc_subset_Icc le_rfl (ha'b'.trans hb'b)
  have hsub₂ : uIcc a' b' ⊆ uIcc a b := by
    rw [uIcc_of_le ha'b', uIcc_of_le hab]; exact Icc_subset_Icc haa' hb'b
  have hsub₃ : uIcc b' b ⊆ uIcc a b := by
    rw [uIcc_of_le hb'b, uIcc_of_le hab]; exact Icc_subset_Icc (haa'.trans ha'b') le_rfl
  have hadm₁ := isActionAdmissibleOn_mono hγ.1 hsub₁
  have hadm₂ := isActionAdmissibleOn_mono hγ.1 hsub₂
  have hadm₃ := isActionAdmissibleOn_mono hγ.1 hsub₃
  have hdom₁ := hu.sub_le_curveAction_add haa' hadm₁
  have hdom₂ := hu.sub_le_curveAction_add ha'b' hadm₂
  have hdom₃ := hu.sub_le_curveAction_add hb'b hadm₃
  have hadd₁₂ : curveAction I L γ a a' + curveAction I L γ a' b' = curveAction I L γ a b' :=
    intervalIntegral.integral_add_adjacent_intervals hadm₁.2 hadm₂.2
  have hadd₁₂₃ : curveAction I L γ a b' + curveAction I L γ b' b = curveAction I L γ a b :=
    intervalIntegral.integral_add_adjacent_intervals (hadm₁.2.trans hadm₂.2) hadm₃.2
  exact ⟨hadm₂, by linarith [hγ.2]⟩

/-- **Subinterval restriction for backward calibrated curves (domination form).** If `u` is a
domination subsolution for `L + c` and `γ` is backward `u`-calibrated, then `γ` is `u`-calibrated
on every subinterval `[a', b'] ⊆ (-∞, 0]` (`a' ≤ b' ≤ 0`). -/
theorem IsBackwardCalibratedCurve.on_subinterval
    {L : TangentBundle I M → ℝ} {c : ℝ} {u : M → ℝ}
    (hu : IsDominationSubsolution I L c u) {γ : ℝ → M}
    (hγ : IsBackwardCalibratedCurve I L c u γ) {a' b' : ℝ}
    (ha'b' : a' ≤ b') (hb'0 : b' ≤ 0) :
    IsCalibratedCurveOn I L c u γ a' b' := by
  have ha'0 : 0 ≤ -a' := by linarith
  have hcal := hγ (-a') ha'0
  exact hcal.mono_of_isDominationSubsolution hu (by linarith) ha'b' hb'0

end CalibratedClosure

/-! ### Restriction and uniform Lipschitz regularity of calibrated curves -/

section CalibratedLipschitz

private lemma ae_nonpos_of_forall_integral_nonpos {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b)
    (hle : ∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ b → ∫ r in s..t, f r ≤ 0) :
    ∀ᵐ r ∂(volume.restrict (Icc a b)), f r ≤ 0 := by
  rcases le_or_gt b a with hba | hab
  · have hmeas : volume (Icc a b) = 0 := by
      rcases hba.eq_or_lt with rfl | hlt
      · simp
      · simp [Icc_eq_empty_of_lt hlt]
    rw [Measure.restrict_eq_zero.2 hmeas]
    simp
  · rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hf.ae_hasDerivAt_integral] with r hr hrIoo
    have hr_uIcc : r ∈ uIcc a b := by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self hrIoo
    have ha_uIcc : a ∈ uIcc a b := left_mem_uIcc
    have hderiv : HasDerivAt (fun x ↦ ∫ s in a..x, f s) (f r) r := hr hr_uIcc a ha_uIcc
    have hlim : Tendsto (slope (fun x ↦ ∫ s in a..x, f s) r) (𝓝[>] r) (𝓝 (f r)) :=
      (hasDerivAt_iff_tendsto_slope.1 hderiv).mono_left
        (nhdsWithin_mono r fun _ hx ↦ ne_of_gt hx)
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hrIoo.2] with t ht
    rw [slope_def_field]
    have hsub₁ : uIcc a r ⊆ uIcc a b := by
      rw [uIcc_of_le hrIoo.1.le, uIcc_of_le hab.le]; exact Icc_subset_Icc le_rfl hrIoo.2.le
    have hsub₂ : uIcc r t ⊆ uIcc a b := by
      rw [uIcc_of_le ht.1.le, uIcc_of_le hab.le]; exact Icc_subset_Icc hrIoo.1.le ht.2.le
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hf.mono_set hsub₁) (hf.mono_set hsub₂)
    have hdiff : (∫ s in a..t, f s) - ∫ s in a..r, f s = ∫ s in r..t, f s := by linarith
    rw [hdiff]
    exact div_nonpos_of_nonpos_of_nonneg (hle r t hrIoo.1.le ht.1.le ht.2.le)
      (sub_pos.2 ht.1).le

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **Subinterval restriction for calibrated curves.** If `u` is a stationary viscosity subsolution
of `H (x, d_x u) = c` and `γ` is `u`-calibrated for `fenchelLagrangianBundle I H + c` on `[a, b]`,
then `γ` is `u`-calibrated on every subinterval `[a', b'] ⊆ [a, b]` (`a ≤ a' ≤ b' ≤ b`). -/
theorem IsCalibratedCurveOn.mono
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {c : ℝ} {u : M → ℝ} (hu : IsStationaryHJSubsolution I H c u)
    {γ : ℝ → M} {a b a' b' : ℝ}
    (hγ : IsCalibratedCurveOn I (fenchelLagrangianBundle I H) c u γ a b)
    (haa' : a ≤ a') (ha'b' : a' ≤ b') (hb'b : b' ≤ b) :
    IsCalibratedCurveOn I (fenchelLagrangianBundle I H) c u γ a' b' :=
  hγ.mono_of_isDominationSubsolution (hu.isDominationSubsolution hH_cont hH_conv hH_sup)
    haa' ha'b' hb'b

/-- **Subinterval restriction for backward calibrated curves.** If `u` is a stationary viscosity
subsolution of `H (x, d_x u) = c` and `γ` is backward `u`-calibrated for
`fenchelLagrangianBundle I H + c`, then `γ` is `u`-calibrated on every `[a', b'] ⊆ (-∞, 0]`. -/
theorem IsBackwardCalibratedCurve.on_Icc
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {c : ℝ} {u : M → ℝ} (hu : IsStationaryHJSubsolution I H c u)
    {γ : ℝ → M} (hγ : IsBackwardCalibratedCurve I (fenchelLagrangianBundle I H) c u γ)
    {a' b' : ℝ} (ha'b' : a' ≤ b') (hb'0 : b' ≤ 0) :
    IsCalibratedCurveOn I (fenchelLagrangianBundle I H) c u γ a' b' :=
  hγ.on_subinterval (hu.isDominationSubsolution hH_cont hH_conv hH_sup) ha'b' hb'0

private lemma lipschitzOnWith_of_ae_norm_curveVelocity_le
    {γ : ℝ → M} {a b R : ℝ} (hR : 0 ≤ R) (hab : a ≤ b)
    (hAC : AbsolutelyContinuousOnInterval γ a b)
    (hae : ∀ᵐ r ∂(volume.restrict (Icc a b)), ‖curveVelocity I γ r‖ ≤ R) :
    LipschitzOnWith R.toNNReal γ (Icc a b) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro s hs t ht
  rw [Real.coe_toNNReal R hR]
  have hordered : ∀ {p q : ℝ}, p ∈ Icc a b → q ∈ Icc a b → p ≤ q →
      dist (γ p) (γ q) ≤ R * (q - p) := fun {p q} hp hq hpq ↦ by
    have hsub : uIcc p q ⊆ uIcc a b := by
      rw [uIcc_of_le hpq, uIcc_of_le hab]; exact Icc_subset_Icc hp.1 hq.2
    have hAC_pq := hAC.mono hsub
    have hdist := dist_le_integral_norm_curveVelocity (I := I) hpq hAC_pq
    have hint_vel : IntegrableOn (fun r ↦ ‖curveVelocity I γ r‖) (Ioc p q) volume :=
      (hAC_pq.intervalIntegrable_norm_curveVelocity (I := I)).1
    have hae_pq : ∀ᵐ r ∂(volume.restrict (Ioc p q)), ‖curveVelocity I γ r‖ ≤ R :=
      ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc hp.1 hq.2)) hae
    have hint_le : ∫ r in p..q, ‖curveVelocity I γ r‖ ≤ ∫ _ in p..q, R := by
      rw [intervalIntegral.integral_of_le hpq, intervalIntegral.integral_of_le hpq]
      exact integral_mono_ae hint_vel (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hae_pq
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (q - p) R] at hint_le
    exact hdist.trans hint_le
  rcases le_total s t with hst | hts
  · have h := hordered hs ht hst
    rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
  · have h := hordered ht hs hts
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hts)]
    exact h

/-- **Uniform velocity and Lipschitz bound for calibrated curves.** On a compact finite-dimensional
smooth Riemannian manifold without boundary, for a continuous fiberwise convex superlinear
Hamiltonian `H` and energy level `c : ℝ`, there exists `R > 0` depending only on `H` and `c`
(independent of `u`, `γ`, `a`, and `b`) such that every finite-interval or backward infinite
`u`-calibrated curve `γ` for `fenchelLagrangianBundle I H + c` (with `u` any stationary viscosity
subsolution of `H (x, d_x u) = c`) has a.e. Riemannian speed at most `R` and is `R`-Lipschitz on
its domain. -/
theorem exists_calibrated_lipschitzConst
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    (c : ℝ) :
    ∃ R : ℝ, 0 < R ∧
      (∀ {u : M → ℝ}, IsStationaryHJSubsolution I H c u →
        ∀ {γ : ℝ → M} {a b : ℝ}, a ≤ b →
          IsCalibratedCurveOn I (fenchelLagrangianBundle I H) c u γ a b →
            (∀ᵐ t ∂(volume.restrict (Icc a b)), ‖curveVelocity I γ t‖ ≤ R) ∧
              LipschitzOnWith R.toNNReal γ (Icc a b)) ∧
      (∀ {u : M → ℝ}, IsStationaryHJSubsolution I H c u →
        ∀ {γ : ℝ → M}, IsBackwardCalibratedCurve I (fenchelLagrangianBundle I H) c u γ →
          (∀ᵐ t ∂(volume.restrict (Iic (0 : ℝ))), ‖curveVelocity I γ t‖ ≤ R) ∧
            LipschitzOnWith R.toNNReal γ (Iic (0 : ℝ))) := by
  let L := fenchelLagrangianBundle I H
  have hL_cont : Continuous L := continuous_fenchelLagrangianBundle hH_cont hH_sup
  have hL_sup : IsFiberSuperlinearLagrangian I L :=
    isFiberSuperlinearLagrangian_fenchelLagrangianBundle hH_cont hH_sup
  let K_c : ℝ := ((coercivityBound I H c).toNNReal : ℝ)
  have hK_c_nn : 0 ≤ K_c := NNReal.coe_nonneg _
  obtain ⟨C, hC⟩ := hL_sup.exists_bound hL_cont (K_c + 1)
  let R : ℝ := max (C - c) 1
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hfin : ∀ {u : M → ℝ}, IsStationaryHJSubsolution I H c u →
      ∀ {γ : ℝ → M} {a b : ℝ}, a ≤ b → IsCalibratedCurveOn I L c u γ a b →
        (∀ᵐ t ∂(volume.restrict (Icc a b)), ‖curveVelocity I γ t‖ ≤ R) ∧
          LipschitzOnWith R.toNNReal γ (Icc a b) := by
    intro u hu γ a b hab hcal
    have hu_lip := lipschitzWith_coercivityBound_of_isStationaryHJSubsolution hH_sup hu
    let f : ℝ → ℝ := fun r ↦ L (curveVelocityLift I γ r) + c - K_c * ‖curveVelocity I γ r‖
    have hf_int : IntervalIntegrable f volume a b :=
      (hcal.admissible.2.add intervalIntegrable_const).sub
        ((hcal.admissible.1.intervalIntegrable_norm_curveVelocity (I := I)).const_mul K_c)
    have hf_le : ∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ b → ∫ r in s..t, f r ≤ 0 := by
      intro s t has hst htb
      have hsub : uIcc s t ⊆ uIcc a b := by
        rw [uIcc_of_le hst, uIcc_of_le hab]; exact Icc_subset_Icc has htb
      have hcal_st := hcal.mono hH_cont hH_conv hH_sup hu has hst htb
      have hdist_u : u (γ t) - u (γ s) ≤ K_c * dist (γ s) (γ t) := by
        have h1 := hu_lip.dist_le_mul (γ t) (γ s)
        rw [Real.dist_eq, dist_comm (γ t) (γ s)] at h1
        exact (le_abs_self _).trans h1
      have hdist_γ := dist_le_integral_norm_curveVelocity (I := I) hst (hcal.admissible.1.mono hsub)
      have h1 : ∫ r in s..t, f r =
          (curveAction I L γ s t + c * (t - s)) - K_c * ∫ r in s..t, ‖curveVelocity I γ r‖ := by
        have hint_L := hcal_st.admissible.2
        have hint_v := hcal_st.admissible.1.intervalIntegrable_norm_curveVelocity (I := I)
        dsimp only [f]
        rw [intervalIntegral.integral_sub (hint_L.add intervalIntegrable_const)
            (hint_v.const_mul K_c),
          intervalIntegral.integral_add hint_L intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - s) c,
          intervalIntegral.integral_const_mul, ← curveAction_apply]
      rw [h1, ← hcal_st.action_eq]
      nlinarith
    have hae_f := ae_nonpos_of_forall_integral_nonpos hf_int hf_le
    have hae_R : ∀ᵐ r ∂(volume.restrict (Icc a b)), ‖curveVelocity I γ r‖ ≤ R := by
      filter_upwards [hae_f] with r hr
      have hlb := hC (curveVelocityLift I γ r)
      rw [curveVelocityLift_proj, curveVelocityLift_snd] at hlb
      dsimp only [f] at hr
      have hCc : ‖curveVelocity I γ r‖ ≤ C - c := by nlinarith
      exact hCc.trans (le_max_left _ _)
    exact ⟨hae_R, lipschitzOnWith_of_ae_norm_curveVelocity_le hR_pos.le hab hcal.admissible.1 hae_R⟩
  refine ⟨R, hR_pos, hfin, fun {u} hu {γ} hback ↦ ⟨?_, ?_⟩⟩
  · have hcover : Iic (0 : ℝ) = ⋃ n : ℕ, Icc (-(n : ℝ)) 0 := by
      ext t
      simp only [mem_Iic, mem_iUnion, mem_Icc]
      refine ⟨fun ht ↦ ?_, fun ⟨_, _, ht⟩ ↦ ht⟩
      obtain ⟨n, hn⟩ := exists_nat_ge (-t)
      exact ⟨n, by linarith, ht⟩
    rw [hcover, ae_restrict_iff' (MeasurableSet.iUnion fun _ ↦ measurableSet_Icc)]
    have hall : ∀ᵐ t ∂volume, ∀ n : ℕ, t ∈ Icc (-(n : ℝ)) 0 → ‖curveVelocity I γ t‖ ≤ R := by
      rw [ae_all_iff]
      intro n
      have hcal_n := hback.on_neg_zero (Nat.cast_nonneg n)
      exact (ae_restrict_iff' measurableSet_Icc).1 (hfin hu (by simp) hcal_n).1
    filter_upwards [hall] with t ht htmem
    obtain ⟨n, hn⟩ := mem_iUnion.1 htmem
    exact ht n hn
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro s hs t ht
    let T : ℝ := max (-s) (-t)
    have hT : 0 ≤ T := le_trans (neg_nonneg.2 hs) (le_max_left _ _)
    have hLipT := (hfin hu (by linarith : -T ≤ 0) (hback.on_neg_zero hT)).2
    have hsT : s ∈ Icc (-T) 0 := ⟨by linarith [le_max_left (-s) (-t)], hs⟩
    have htT : t ∈ Icc (-T) 0 := ⟨by linarith [le_max_right (-s) (-t)], ht⟩
    exact hLipT.dist_le_mul s hsT t htT

end CalibratedLipschitz

/-! ### Closed-measure action lower bound for Mañé's variational principle -/

section ClosedMeasureLowerBound

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  [MeasurableSpace (TangentBundle I M)] [OpensMeasurableSpace (TangentBundle I M)]

/-- **Lower bound half of Mañé's variational principle.** On a compact finite-dimensional smooth
Riemannian manifold without boundary, if `u` is a stationary viscosity subsolution of
`H (x, d_x u) = c` (with `H` continuous, fiberwise convex, and fiberwise superlinear) and `μ` is a
closed probability measure on `TangentBundle I M` against which `fenchelLagrangianBundle I H` is
integrable, then `0 ≤ ∫ z, (fenchelLagrangianBundle I H z + c) ∂μ`. -/
theorem le_integral_fenchelLagrangian_add_const_of_isClosedMeasure
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {c : ℝ} {u : M → ℝ} (hu : IsStationaryHJSubsolution I H c u)
    {μ : ProbabilityMeasure (TangentBundle I M)} (hμ : IsClosedMeasure I μ)
    (hL_int : Integrable (fenchelLagrangianBundle I H) (μ : Measure (TangentBundle I M))) :
    0 ≤ ∫ z, (fenchelLagrangianBundle I H z + c) ∂(μ : Measure (TangentBundle I M)) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨v, hv_sm, _, hv_H⟩ :=
    exists_contMDiff_approx_of_isStationaryHJSubsolution hH_cont hH_conv hH_sup hu hε
  have hv1 : ContMDiff I 𝓘(ℝ) 1 v := hv_sm.of_le (by simp)
  have hint_dv : Integrable (differentialLift I v) (μ : Measure (TangentBundle I M)) :=
    integrable_differentialLift hμ.integrable_norm hv1
  have hint_rhs : Integrable (fun z ↦ (fenchelLagrangianBundle I H z + c) + ε)
      (μ : Measure (TangentBundle I M)) :=
    (hL_int.add (integrable_const c)).add (integrable_const ε)
  have hpt : ∀ z : TangentBundle I M,
      differentialLift I v z ≤ (fenchelLagrangianBundle I H z + c) + ε := fun z ↦ by
    let p : TangentSpace I z.1 →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) v z.1
    have hYF := apply_le_fenchelLagrangianBundle_add hH_cont hH_sup z p
    have hH : H (TotalSpace.mk' (E →L[ℝ] ℝ) z.1 p) ≤ c + ε := hv_H z.1
    change p z.2 ≤ _
    linarith
  have hmono := integral_mono hint_dv hint_rhs hpt
  rw [hμ.integral_differentialLift_eq_zero hv1,
    integral_add (f := fun z ↦ fenchelLagrangianBundle I H z + c) (g := fun _ ↦ ε)
      (hL_int.add (integrable_const c)) (integrable_const ε),
    integral_const, probReal_univ, one_smul] at hmono
  exact hmono

/-- Corollary of `Dynamics.le_integral_fenchelLagrangian_add_const_of_isClosedMeasure`: under the
same hypotheses, `-c ≤ ∫ z, fenchelLagrangianBundle I H z ∂μ`. -/
theorem neg_le_integral_fenchelLagrangian_of_isClosedMeasure
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {c : ℝ} {u : M → ℝ} (hu : IsStationaryHJSubsolution I H c u)
    {μ : ProbabilityMeasure (TangentBundle I M)} (hμ : IsClosedMeasure I μ)
    (hL_int : Integrable (fenchelLagrangianBundle I H) (μ : Measure (TangentBundle I M))) :
    -c ≤ ∫ z, fenchelLagrangianBundle I H z ∂(μ : Measure (TangentBundle I M)) := by
  have h := le_integral_fenchelLagrangian_add_const_of_isClosedMeasure
    hH_cont hH_conv hH_sup hu hμ hL_int
  rw [integral_add hL_int (integrable_const c), integral_const, probReal_univ, one_smul] at h
  linarith

end ClosedMeasureLowerBound

/-! ### Subsolution closure under equi-Lipschitz infima and convex combinations -/

section SubsolutionClosure

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

private lemma norm_mfderiv_le_of_lipschitzWith_isLocalMax
    {K : ℝ≥0} {u : M → ℝ} (hu_lip : LipschitzWith K u) {x₀ : M} {φ : M → ℝ}
    (hφ : ContMDiffAt I 𝓘(ℝ) 1 φ x₀) (hmax : IsLocalMax (fun x ↦ u x - φ x) x₀) :
    ‖(TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) φ x₀) : CotangentBundle I M).2‖ ≤ (K : ℝ) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  let L₀ : TangentBundle I M → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z.2‖ ^ 2
  have hL₀_cont : Continuous L₀ :=
    continuous_const.mul ((TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)).pow 2)
  have hdom : IsDominationSubsolution I L₀ ((1 / 2 : ℝ) * (K : ℝ) ^ 2) u := by
    refine ⟨hu_lip.continuous, fun a b hab γ hγ ↦ ?_⟩
    have hact := sub_le_curveAction_dist_of_bound (L := L₀) (A := (K : ℝ))
      (B := (1 / 2 : ℝ) * (K : ℝ) ^ 2) (NNReal.coe_nonneg K)
      (fun z ↦ by dsimp only [L₀]; nlinarith [sq_nonneg (‖z.2‖ - (K : ℝ))]) hab hγ
    have hdu : u (γ b) - u (γ a) ≤ (K : ℝ) * dist (γ a) (γ b) := by
      have h1 := hu_lip.dist_le_mul (γ b) (γ a)
      rw [Real.dist_eq, dist_comm (γ b) (γ a)] at h1
      exact (le_abs_self _).trans h1
    linarith
  let z₀ : CotangentBundle I M := TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) φ x₀)
  have hH₀_le : fenchelHamiltonian I L₀ z₀ ≤ (1 / 2 : ℝ) * (K : ℝ) ^ 2 :=
    (isStationaryHJSubsolution_iff.1
      (isStationaryHJSubsolution_fenchelHamiltonian_of_isDominationSubsolution hL₀_cont hdom)).2
      x₀ φ hφ hmax
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set K' : ℝ := (K : ℝ) + ε
  have hK'_pos : 0 < K' := add_pos_of_nonneg_of_pos (NNReal.coe_nonneg K) hε
  refine z₀.2.opNorm_le_bound hK'_pos.le fun w ↦ ?_
  rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hw_pos
  · rw [← hw0, norm_eq_zero.1 hw0.symm, map_zero, norm_zero, mul_zero]
  · let s : ℝ := if 0 ≤ z₀.2 w then K' / ‖w‖ else -(K' / ‖w‖)
    have hs_abs : |s| = K' / ‖w‖ := by
      dsimp only [s]; split_ifs <;> simp [abs_of_pos (div_pos hK'_pos hw_pos)]
    have hsw_norm : ‖s • w‖ = K' := by
      rw [norm_smul, Real.norm_eq_abs, hs_abs, div_mul_cancel₀ _ hw_pos.ne']
    have hsw_app : z₀.2 (s • w) = (K' / ‖w‖) * ‖z₀.2 w‖ := by
      rw [map_smul, smul_eq_mul, Real.norm_eq_abs]
      dsimp only [s]
      split_ifs with hsign
      · rw [abs_of_nonneg hsign]
      · rw [abs_of_neg (lt_of_not_ge hsign), neg_mul, mul_neg]
    have hYF := apply_le_fenchelHamiltonian_add hL₀_cont
      (isFiberSuperlinearLagrangian_half_norm_sq I) z₀ (s • w)
    dsimp only [L₀] at hYF
    rw [hsw_app, hsw_norm] at hYF
    have hK_le : (1 / 2 : ℝ) * (K : ℝ) ^ 2 ≤ (1 / 2 : ℝ) * K' ^ 2 := by
      dsimp only [K']; nlinarith [NNReal.coe_nonneg K]
    have hdiv_le : (K' / ‖w‖) * ‖z₀.2 w‖ ≤ K' ^ 2 := by linarith
    have hmul : K' * ‖z₀.2 w‖ ≤ K' ^ 2 * ‖w‖ := calc
      K' * ‖z₀.2 w‖ = (K' / ‖w‖) * ‖z₀.2 w‖ * ‖w‖ := by field_simp [hw_pos.ne']
      _ ≤ K' ^ 2 * ‖w‖ := mul_le_mul_of_nonneg_right hdiv_le hw_pos.le
    nlinarith

private lemma isStationaryHJSubsolution_of_lipschitz_domination_transfer
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) {c : ℝ} (K : ℝ≥0) {u : M → ℝ}
    (hu_cont : Continuous u)
    (htransfer : ∀ (L : TangentBundle I M → ℝ),
      (∀ v : M → ℝ, LipschitzWith K v → IsStationaryHJSubsolution I H c v →
        ∀ a b : ℝ, a ≤ b → ∀ γ : ℝ → M, IsActionAdmissibleOn I L γ a b →
          v (γ b) - v (γ a) ≤ curveAction I L γ a b + c * (b - a)) →
      ∀ a b : ℝ, a ≤ b → ∀ γ : ℝ → M, IsActionAdmissibleOn I L γ a b →
        u (γ b) - u (γ a) ≤ curveAction I L γ a b + c * (b - a)) :
    IsStationaryHJSubsolution I H c u := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  let H_K : CotangentBundle I M → ℝ := fun z ↦
    max (H z) ((1 / 2 : ℝ) * ‖z.2‖ ^ 2 + (c - (1 / 2 : ℝ) * (K : ℝ) ^ 2))
  have hHK_cont : Continuous H_K :=
    hH_cont.max ((continuous_const.mul
      ((TauCeti.CotangentBundle.continuous_norm_snd (I := I) (M := M)).pow 2)).add continuous_const)
  have hHK_conv : IsFiberConvexHamiltonian I H_K := fun x ↦
    (hH_conv x).sup ((isFiberConvexHamiltonian_half_norm_sq I x).add (convexOn_const _ convex_univ))
  have hHK_sup : IsFiberSuperlinearHamiltonian I H_K :=
    IsFiberSuperlinearHamiltonian.of_exists_bound fun A _ ↦
      ⟨(1 / 2 : ℝ) * A ^ 2 - c + (1 / 2 : ℝ) * (K : ℝ) ^ 2, fun z ↦ by
        have hle : (1 / 2 : ℝ) * ‖z.2‖ ^ 2 + (c - (1 / 2 : ℝ) * (K : ℝ) ^ 2) ≤ H_K z :=
          le_max_right _ _
        nlinarith [sq_nonneg (‖z.2‖ - A)]⟩
  have hHK_lift : ∀ v : M → ℝ, LipschitzWith K v → IsStationaryHJSubsolution I H c v →
      IsStationaryHJSubsolution I H_K c v := fun v hv_lip hv_sub ↦ by
    refine isStationaryHJSubsolution_iff.2 ⟨hv_sub.continuous, fun x₀ φ hφ hmax ↦ max_le ?_ ?_⟩
    · exact (isStationaryHJSubsolution_iff.1 hv_sub).2 x₀ φ hφ hmax
    · have hnorm := norm_mfderiv_le_of_lipschitzWith_isLocalMax hv_lip hφ hmax
      nlinarith [norm_nonneg (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) φ x₀) :
        CotangentBundle I M).2, NNReal.coe_nonneg K]
  have hHK_u : IsStationaryHJSubsolution I H_K c u :=
    isStationaryHJSubsolution_of_domination hHK_cont hHK_conv hHK_sup hu_cont
      (htransfer (fenchelLagrangianBundle I H_K) fun v hv_lip hv_sub a b hab γ hγ ↦
        (hHK_lift v hv_lip hv_sub).sub_le_curveAction_add hHK_cont hHK_conv hHK_sup hab hγ)
  exact hHK_u.mono_hamiltonian fun _ ↦ le_max_left _ _

/-- **Closure of stationary viscosity subsolutions under equi-Lipschitz indexed infima.** On a
compact finite-dimensional smooth Riemannian manifold without boundary, if `H` is continuous and
fiberwise convex (without assuming fiberwise superlinearity) and `(F i)` is a nonempty pointwise
bounded-below `K`-equi-Lipschitz family of stationary viscosity subsolutions of `H (x, d_x u) = c`,
then `x ↦ ⨅ i, F i x` is `K`-Lipschitz and is a stationary viscosity subsolution of
`H (x, d_x u) = c`. -/
theorem isStationaryHJSubsolution_sInf_of_lipschitzWith
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) {c : ℝ}
    {ι : Type*} [Nonempty ι] {F : ι → M → ℝ} {K : ℝ≥0}
    (hLip : ∀ i, LipschitzWith K (F i))
    (hsub : ∀ i, IsStationaryHJSubsolution I H c (F i))
    (hbdd : ∀ x, BddBelow (Set.range fun i ↦ F i x)) :
    LipschitzWith K (fun x ↦ ⨅ i, F i x) ∧
      IsStationaryHJSubsolution I H c (fun x ↦ ⨅ i, F i x) := by
  have hw_lip : LipschitzWith K (fun x ↦ ⨅ i, F i x) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, abs_le]
    have hside : ∀ p q : M, (⨅ i, F i p) - (⨅ i, F i q) ≤ (K : ℝ) * dist p q := fun p q ↦ by
      have h0 : (⨅ i, F i p) - (K : ℝ) * dist p q ≤ ⨅ i, F i q :=
        le_ciInf fun i ↦ by
          have hp : (⨅ j, F j p) ≤ F i p := ciInf_le (hbdd p) i
          have hd := (hLip i).dist_le_mul p q
          rw [Real.dist_eq] at hd
          linarith [(abs_le.1 hd).2]
      linarith
    have hyx := hside y x
    rw [dist_comm] at hyx
    exact ⟨by linarith, hside x y⟩
  refine ⟨hw_lip, isStationaryHJSubsolution_of_lipschitz_domination_transfer hH_cont hH_conv K
    hw_lip.continuous fun L hdom a b hab γ hγ ↦ ?_⟩
  have hle : (⨅ i, F i (γ b)) - (curveAction I L γ a b + c * (b - a)) ≤ ⨅ i, F i (γ a) :=
    le_ciInf fun i ↦ by
      have hi := hdom (F i) (hLip i) (hsub i) a b hab γ hγ
      have hbi : (⨅ j, F j (γ b)) ≤ F i (γ b) := ciInf_le (hbdd (γ b)) i
      linarith
  linarith

/-- **Closure of stationary viscosity subsolutions under equi-Lipschitz set infima.** On a compact
finite-dimensional smooth Riemannian manifold without boundary, if `H` is continuous and fiberwise
convex and `S` is a nonempty pointwise bounded-below `K`-equi-Lipschitz set of stationary viscosity
subsolutions of `H (x, d_x u) = c`, then `x ↦ sInf ((· x) '' S)` is `K`-Lipschitz and is a
stationary viscosity subsolution of `H (x, d_x u) = c`. -/
theorem isStationaryHJSubsolution_sInf_set_of_lipschitzWith
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) {c : ℝ}
    {S : Set (M → ℝ)} (hS : S.Nonempty) {K : ℝ≥0}
    (hLip : ∀ u ∈ S, LipschitzWith K u)
    (hsub : ∀ u ∈ S, IsStationaryHJSubsolution I H c u)
    (hbdd : ∀ x, BddBelow ((· x) '' S)) :
    LipschitzWith K (fun x ↦ sInf ((· x) '' S)) ∧
      IsStationaryHJSubsolution I H c (fun x ↦ sInf ((· x) '' S)) := by
  have : Nonempty S := hS.to_subtype
  have heq : (fun x : M ↦ sInf ((· x) '' S)) = fun x ↦ ⨅ u : S, u.1 x := by
    ext x
    rw [Set.image_eq_range, sInf_range]
  rw [heq]
  exact isStationaryHJSubsolution_sInf_of_lipschitzWith hH_cont hH_conv
    (fun u ↦ hLip u.1 u.2) (fun u ↦ hsub u.1 u.2)
    (fun x ↦ by
      obtain ⟨b, hb⟩ := hbdd x
      exact ⟨b, by rintro _ ⟨u, rfl⟩; exact hb ⟨u.1, u.2, rfl⟩⟩)

/-- **Closure of stationary viscosity subsolutions under finite convex combinations of Lipschitz
subsolutions.** On a compact finite-dimensional smooth Riemannian manifold without boundary, if `H`
is continuous and fiberwise convex and `F i` (`i ∈ s`) are Lipschitz stationary viscosity
subsolutions of `H (x, d_x u) = c`, then for any nonnegative weights `w i` summing to `1` on `s`,
`x ↦ ∑ i ∈ s, w i * F i x` is a stationary viscosity subsolution of `H (x, d_x u) = c`. -/
theorem isStationaryHJSubsolution_sum_of_lipschitzWith
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) {c : ℝ}
    {ι : Type*} {s : Finset ι} {w : ι → ℝ} {F : ι → M → ℝ} {K : ι → ℝ≥0}
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (hLip : ∀ i ∈ s, LipschitzWith (K i) (F i))
    (hsub : ∀ i ∈ s, IsStationaryHJSubsolution I H c (F i)) :
    IsStationaryHJSubsolution I H c (fun x ↦ ∑ i ∈ s, w i * F i x) := by
  have hu_cont : Continuous (fun x ↦ ∑ i ∈ s, w i * F i x) := by
    have haux : ∀ t : Finset ι, (∀ i ∈ t, Continuous (F i)) →
        Continuous (fun x ↦ ∑ i ∈ t, w i * F i x) := by
      classical
      intro t ht
      induction t using Finset.induction with
      | empty => simpa using continuous_const
      | insert i t hi ih =>
        simp_rw [Finset.sum_insert hi]
        exact (continuous_const.mul (ht i (Finset.mem_insert_self i t))).add
          (ih fun j hj ↦ ht j (Finset.mem_insert_of_mem hj))
    exact haux s fun i hi ↦ (hsub i hi).continuous
  refine isStationaryHJSubsolution_of_lipschitz_domination_transfer hH_cont hH_conv (s.sup K)
    hu_cont fun L hdom a b hab γ hγ ↦ ?_
  have hsum : ∑ i ∈ s, (w i * F i (γ b) - w i * F i (γ a)) ≤
      ∑ i ∈ s, w i * (curveAction I L γ a b + c * (b - a)) :=
    Finset.sum_le_sum fun i hi ↦ by
      have hi_dom := hdom (F i) ((hLip i hi).weaken (Finset.le_sup hi)) (hsub i hi) a b hab γ hγ
      have hmul := mul_le_mul_of_nonneg_left hi_dom (hw_nn i hi)
      linarith
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul] at hsum
  exact hsum

/-- **Closure of stationary viscosity subsolutions under normalized nonnegative weight integrals.**
On a compact finite-dimensional smooth Riemannian manifold without boundary, if `H` is continuous
and fiberwise convex, `w ≥ 0` is `ν`-integrable with `∫ a, w a ∂ν = 1`, and `(F a)` is a
`K`-equi-Lipschitz family of stationary viscosity subsolutions of `H (x, d_x u) = c` with integrable
weighted evaluations `a ↦ F a x * w a`, then `x ↦ ∫ a, F a x * w a ∂ν` is `K`-Lipschitz and is a
stationary viscosity subsolution of `H (x, d_x u) = c`. -/
theorem isStationaryHJSubsolution_integral_weight_of_lipschitzWith
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) {c : ℝ}
    {α : Type*} [MeasurableSpace α] {ν : Measure α} {w : α → ℝ} {F : α → M → ℝ} {K : ℝ≥0}
    (hw_nn : ∀ a, 0 ≤ w a) (hw_int : Integrable w ν) (hw_one : ∫ a, w a ∂ν = 1)
    (hLip : ∀ a, LipschitzWith K (F a))
    (hsub : ∀ a, IsStationaryHJSubsolution I H c (F a))
    (hF_int : ∀ x, Integrable (fun a ↦ F a x * w a) ν) :
    LipschitzWith K (fun x ↦ ∫ a, F a x * w a ∂ν) ∧
      IsStationaryHJSubsolution I H c (fun x ↦ ∫ a, F a x * w a ∂ν) := by
  have hu_lip : LipschitzWith K (fun x ↦ ∫ a, F a x * w a ∂ν) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    calc dist (∫ a, F a x * w a ∂ν) (∫ a, F a y * w a ∂ν)
        = ‖∫ a, (F a x * w a - F a y * w a) ∂ν‖ := by
          rw [dist_eq_norm, ← integral_sub (hF_int x) (hF_int y)]
      _ ≤ ∫ a, ‖F a x * w a - F a y * w a‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ a, ((K : ℝ) * dist x y) * w a ∂ν :=
          integral_mono (((hF_int x).sub (hF_int y)).norm) (hw_int.const_mul _) fun a ↦ by
            change ‖F a x * w a - F a y * w a‖ ≤ ((K : ℝ) * dist x y) * w a
            rw [← sub_mul, norm_mul, Real.norm_of_nonneg (hw_nn a), ← dist_eq_norm]
            exact mul_le_mul_of_nonneg_right ((hLip a).dist_le_mul x y) (hw_nn a)
      _ = (K : ℝ) * dist x y := by rw [integral_const_mul, hw_one, mul_one]
  refine ⟨hu_lip, isStationaryHJSubsolution_of_lipschitz_domination_transfer hH_cont hH_conv K
    hu_lip.continuous fun L hdom t₁ t₂ ht γ hγ ↦ ?_⟩
  have hint_le : ∫ a, (F a (γ t₂) * w a - F a (γ t₁) * w a) ∂ν ≤
      ∫ a, (curveAction I L γ t₁ t₂ + c * (t₂ - t₁)) * w a ∂ν :=
    integral_mono ((hF_int (γ t₂)).sub (hF_int (γ t₁))) (hw_int.const_mul _) fun a ↦ by
      have ha_dom := hdom (F a) (hLip a) (hsub a) t₁ t₂ ht γ hγ
      have hmul := mul_le_mul_of_nonneg_right ha_dom (hw_nn a)
      change F a (γ t₂) * w a - F a (γ t₁) * w a ≤ (curveAction I L γ t₁ t₂ + c * (t₂ - t₁)) * w a
      linarith
  have hsub_int : ∫ a, (F a (γ t₂) * w a - F a (γ t₁) * w a) ∂ν =
      (∫ a, F a (γ t₂) * w a ∂ν) - ∫ a, F a (γ t₁) * w a ∂ν :=
    integral_sub (hF_int (γ t₂)) (hF_int (γ t₁))
  rw [hsub_int, integral_const_mul, hw_one, mul_one] at hint_le
  exact hint_le

/-- **Closure of stationary viscosity subsolutions under probability-measure averages.** On a
compact finite-dimensional smooth Riemannian manifold without boundary, if `H` is continuous and
fiberwise convex, `ν` is a probability measure on `α`, and `(F a)` is a `K`-equi-Lipschitz family
of stationary viscosity subsolutions of `H (x, d_x u) = c` with integrable point evaluations, then
`x ↦ ∫ a, F a x ∂ν` is `K`-Lipschitz and is a stationary viscosity subsolution of
`H (x, d_x u) = c`. -/
theorem isStationaryHJSubsolution_integral_of_lipschitzWith
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) {c : ℝ}
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {F : α → M → ℝ} {K : ℝ≥0}
    (hLip : ∀ a, LipschitzWith K (F a))
    (hsub : ∀ a, IsStationaryHJSubsolution I H c (F a))
    (hF_int : ∀ x, Integrable (fun a ↦ F a x) ν) :
    LipschitzWith K (fun x ↦ ∫ a, F a x ∂ν) ∧
      IsStationaryHJSubsolution I H c (fun x ↦ ∫ a, F a x ∂ν) := by
  have h := isStationaryHJSubsolution_integral_weight_of_lipschitzWith hH_cont hH_conv
    (ν := ν) (w := fun _ : α ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) (integrable_const (1 : ℝ))
    (by rw [integral_const, probReal_univ, one_smul]) hLip hsub
    (fun x ↦ by simpa only [mul_one] using hF_int x)
  simpa only [mul_one] using h

/-- **Superlinear infimum closure for stationary viscosity subsolutions.** When `H` is continuous,
fiberwise convex, and fiberwise superlinear, any nonempty pointwise bounded-below family of
stationary viscosity subsolutions of `H (x, d_x u) = c` is automatically equi-Lipschitz, so its
pointwise infimum is a stationary viscosity subsolution of `H (x, d_x u) = c`. -/
theorem isStationaryHJSubsolution_sInf_of_superlinear
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {c : ℝ} {ι : Type*} [Nonempty ι] {F : ι → M → ℝ}
    (hsub : ∀ i, IsStationaryHJSubsolution I H c (F i))
    (hbdd : ∀ x, BddBelow (Set.range fun i ↦ F i x)) :
    IsStationaryHJSubsolution I H c (fun x ↦ ⨅ i, F i x) :=
  (isStationaryHJSubsolution_sInf_of_lipschitzWith hH_cont hH_conv
    (fun i ↦ lipschitzWith_coercivityBound_of_isStationaryHJSubsolution hH_sup (hsub i))
    hsub hbdd).2

/-- **Superlinear finite convex-combination closure for stationary viscosity subsolutions.** When
`H` is continuous, fiberwise convex, and fiberwise superlinear, any finite convex combination of
stationary viscosity subsolutions of `H (x, d_x u) = c` is a stationary viscosity subsolution of
`H (x, d_x u) = c`. -/
theorem isStationaryHJSubsolution_sum_of_superlinear
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {c : ℝ} {ι : Type*} {s : Finset ι} {w : ι → ℝ} {F : ι → M → ℝ}
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (hsub : ∀ i ∈ s, IsStationaryHJSubsolution I H c (F i)) :
    IsStationaryHJSubsolution I H c (fun x ↦ ∑ i ∈ s, w i * F i x) :=
  isStationaryHJSubsolution_sum_of_lipschitzWith hH_cont hH_conv hw_nn hw_sum
    (fun i hi ↦ lipschitzWith_coercivityBound_of_isStationaryHJSubsolution hH_sup (hsub i hi)) hsub

/-- **Superlinear probability-average closure for stationary viscosity subsolutions.** When `H` is
continuous, fiberwise convex, and fiberwise superlinear, any probability-measure integral of
stationary viscosity subsolutions of `H (x, d_x u) = c` with integrable point evaluations is a
stationary viscosity subsolution of `H (x, d_x u) = c`. -/
theorem isStationaryHJSubsolution_integral_of_superlinear
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {c : ℝ} {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {F : α → M → ℝ}
    (hsub : ∀ a, IsStationaryHJSubsolution I H c (F a))
    (hF_int : ∀ x, Integrable (fun a ↦ F a x) ν) :
    IsStationaryHJSubsolution I H c (fun x ↦ ∫ a, F a x ∂ν) :=
  (isStationaryHJSubsolution_integral_of_lipschitzWith hH_cont hH_conv
    (fun a ↦ lipschitzWith_coercivityBound_of_isStationaryHJSubsolution hH_sup (hsub a))
    hsub hF_int).2

end SubsolutionClosure

/-! ### Smooth min-max characterizations of Mañé's critical value -/

section SmoothCriticalValue

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [CompactSpace M]
  [Nonempty M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

private lemma criticalValue_eq_sInf_sSup_contMDiff_aux
    {n : ℕ∞ω} (h1 : 1 ≤ n) (htop : n ≤ (∞ : ℕ∞ω))
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H) :
    criticalValue I H =
      sInf {r : ℝ | ∃ φ : M → ℝ, ContMDiff I 𝓘(ℝ) n φ ∧
        r = sSup (Set.range fun x : M ↦
          H (TotalSpace.mk' (E →L[ℝ] ℝ) x (mfderiv I 𝓘(ℝ) φ x)))} := by
  let S : Set ℝ := {r : ℝ | ∃ φ : M → ℝ, ContMDiff I 𝓘(ℝ) n φ ∧
    r = sSup (Set.range fun x : M ↦ H (TotalSpace.mk' (E →L[ℝ] ℝ) x (mfderiv I 𝓘(ℝ) φ x)))}
  have hne : S.Nonempty := ⟨_, fun _ ↦ 0, contMDiff_const, rfl⟩
  have hlb : ∀ r ∈ S, criticalValue I H ≤ r := by
    rintro _ ⟨φ, hφ, rfl⟩
    exact criticalValue_le_sSup_contMDiff hH_cont (hφ.of_le h1)
  refine le_antisymm (le_csInf hne hlb) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨u, hu⟩ := exists_isStationaryHJSolution_criticalValue hH_cont hH_sup
  obtain ⟨v, hv_sm, _, hv_H⟩ :=
    exists_contMDiff_approx_of_isStationaryHJSubsolution hH_cont hH_conv hH_sup hu.1 hε
  have hv_sup : sSup (Set.range fun x : M ↦
      H (TotalSpace.mk' (E →L[ℝ] ℝ) x (mfderiv I 𝓘(ℝ) v x))) ≤ criticalValue I H + ε :=
    csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hv_H x)
  exact (csInf_le ⟨criticalValue I H, hlb⟩ ⟨v, hv_sm.of_le htop, rfl⟩).trans hv_sup

/-- **Smooth (`C^∞`) min-max characterization of Mañé's critical value.** On a compact nonempty
finite-dimensional smooth Riemannian manifold without boundary, if `H` is continuous, fiberwise
convex, and fiberwise superlinear, then `criticalValue I H` equals the infimum over all smooth
functions `φ : M → ℝ` of `sup_{x ∈ M} H (x, d_x φ)`. -/
theorem criticalValue_eq_sInf_sSup_contMDiff_top
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H) :
    criticalValue I H =
      sInf {r : ℝ | ∃ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ ∧
        r = sSup (Set.range fun x : M ↦
          H (TotalSpace.mk' (E →L[ℝ] ℝ) x (mfderiv I 𝓘(ℝ) φ x)))} :=
  criticalValue_eq_sInf_sSup_contMDiff_aux (by simp) le_rfl hH_cont hH_conv hH_sup

/-- **Continuously differentiable (`C¹`) min-max characterization of Mañé's critical value.** On a
compact nonempty finite-dimensional smooth Riemannian manifold without boundary, if `H` is
continuous, fiberwise convex, and fiberwise superlinear, then `criticalValue I H` equals the
infimum over all `C¹` functions `φ : M → ℝ` of `sup_{x ∈ M} H (x, d_x φ)`. -/
theorem criticalValue_eq_sInf_sSup_contMDiff_one
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H) :
    criticalValue I H =
      sInf {r : ℝ | ∃ φ : M → ℝ, ContMDiff I 𝓘(ℝ) 1 φ ∧
        r = sSup (Set.range fun x : M ↦
          H (TotalSpace.mk' (E →L[ℝ] ℝ) x (mfderiv I 𝓘(ℝ) φ x)))} :=
  criticalValue_eq_sInf_sSup_contMDiff_aux le_rfl (by simp) hH_cont hH_conv hH_sup

end SmoothCriticalValue

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

private def quadLagrangianReal (z : TangentBundle 𝓘(ℝ, ℝ) ℝ) : ℝ :=
  let w : ℝ := z.2
  (1 / 2 : ℝ) * w ^ 2

private lemma quadLagrangianReal_id_eq :
    (fun t : ℝ ↦ quadLagrangianReal (curveVelocityLift 𝓘(ℝ, ℝ) id t)) = fun _ ↦ (1 / 2 : ℝ) := by
  ext t
  dsimp only [quadLagrangianReal]
  rw [curveVelocityLift_snd, curveVelocity_eq_deriv, deriv_id']
  norm_num

private lemma quadLagrangianReal_zero_eq :
    (fun t : ℝ ↦ quadLagrangianReal (curveVelocityLift 𝓘(ℝ, ℝ) (fun _ : ℝ ↦ (0 : ℝ)) t)) =
      fun _ ↦ 0 := by
  ext t
  dsimp only [quadLagrangianReal]
  rw [curveVelocityLift_snd, curveVelocity_const]
  change (1 / 2 : ℝ) * (0 : ℝ) ^ 2 = 0
  norm_num

private lemma isActionAdmissibleOn_id_quad :
    IsActionAdmissibleOn 𝓘(ℝ, ℝ) quadLagrangianReal id 0 1 := by
  refine ⟨LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval, ?_⟩
  rw [quadLagrangianReal_id_eq]
  exact intervalIntegrable_const

private lemma curveAction_id_quad (a b : ℝ) :
    curveAction 𝓘(ℝ, ℝ) quadLagrangianReal id a b = (1 / 2 : ℝ) * (b - a) := by
  rw [curveAction_apply, quadLagrangianReal_id_eq, intervalIntegral.integral_const, smul_eq_mul,
    mul_comm]

/-- Positive and negative witnesses on `ℝ` for `Dynamics.IsDominationSubsolution` with
`L (x, v) = (1 / 2) * ‖v‖ ^ 2` and `c = 0`: `u₁ = 0` is a domination subsolution while `u₂ = id`
is not. -/
theorem exists_isDominationSubsolution_and_not :
    ∃ (L : TangentBundle 𝓘(ℝ, ℝ) ℝ → ℝ) (u₁ u₂ : ℝ → ℝ),
      IsDominationSubsolution 𝓘(ℝ, ℝ) L 0 u₁ ∧ ¬ IsDominationSubsolution 𝓘(ℝ, ℝ) L 0 u₂ := by
  refine ⟨quadLagrangianReal, fun _ ↦ 0, id, ?_, ?_⟩
  · refine ⟨continuous_const, fun a b hab γ _ ↦ ?_⟩
    rw [sub_self, zero_mul, add_zero, curveAction_apply]
    exact intervalIntegral.integral_nonneg hab fun t _ ↦ by
      dsimp only [quadLagrangianReal]
      positivity
  · intro hdom
    have h := hdom.sub_le_curveAction_add zero_le_one isActionAdmissibleOn_id_quad
    rw [curveAction_id_quad] at h
    norm_num at h

/-- Positive and negative witnesses on `ℝ` for `Dynamics.IsCalibratedCurveOn` with
`L (x, v) = (1 / 2) * ‖v‖ ^ 2`, `c = 0`, and `u = 0`: the constant curve `0` is calibrated on
`[0, 1]` while `id` is not. -/
theorem exists_isCalibratedCurveOn_and_not :
    ∃ (L : TangentBundle 𝓘(ℝ, ℝ) ℝ → ℝ) (u γ₁ γ₂ : ℝ → ℝ),
      IsCalibratedCurveOn 𝓘(ℝ, ℝ) L 0 u γ₁ 0 1 ∧
        ¬ IsCalibratedCurveOn 𝓘(ℝ, ℝ) L 0 u γ₂ 0 1 := by
  refine ⟨quadLagrangianReal, fun _ ↦ 0, fun _ ↦ 0, id, ?_, ?_⟩
  · refine ⟨⟨(LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval, ?_⟩, ?_⟩
    · rw [quadLagrangianReal_zero_eq]
      exact intervalIntegrable_const
    · rw [curveAction_apply, quadLagrangianReal_zero_eq]
      simp
  · intro hcal
    have h := hcal.action_eq
    rw [curveAction_id_quad] at h
    norm_num at h

/-- Positive and negative witnesses on `ℝ` for `Dynamics.IsBackwardCalibratedCurve` with
`L (x, v) = (1 / 2) * ‖v‖ ^ 2`, `c = 0`, and `u = 0`: the constant curve `0` is backward
calibrated while `id` is not. -/
theorem exists_isBackwardCalibratedCurve_and_not :
    ∃ (L : TangentBundle 𝓘(ℝ, ℝ) ℝ → ℝ) (u γ₁ γ₂ : ℝ → ℝ),
      IsBackwardCalibratedCurve 𝓘(ℝ, ℝ) L 0 u γ₁ ∧
        ¬ IsBackwardCalibratedCurve 𝓘(ℝ, ℝ) L 0 u γ₂ := by
  refine ⟨quadLagrangianReal, fun _ ↦ 0, fun _ ↦ 0, id, fun t _ ↦ ?_, fun hback ↦ ?_⟩
  · refine ⟨⟨(LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval, ?_⟩, ?_⟩
    · rw [quadLagrangianReal_zero_eq]
      exact intervalIntegrable_const
    · rw [curveAction_apply, quadLagrangianReal_zero_eq]
      simp
  · have h := (hback.on_neg_zero zero_le_one).action_eq
    rw [curveAction_id_quad] at h
    norm_num at h

end Witnesses

end Dynamics
