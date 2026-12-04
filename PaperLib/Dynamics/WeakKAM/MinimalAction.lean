/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.WeakKAM.CurveVelocity
public import PaperLib.Dynamics.WeakKAM.LagrangianHamiltonian

import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation

/-!
# Curve Action, Tonelli Compactness, and Lower Semicontinuity

Curve action, finite-action admissibility guards against totalized Bochner integrals, endpoint
distance bounds via integrated speed, and pure-`C⁰` Tonelli compactness and lower semicontinuity
on compact smooth Riemannian manifolds. The minimal action kernel and Lax–Oleinik semigroup
built on these foundations are developed in `PaperLib.Dynamics.WeakKAM.LaxOleinik`.

## Main declarations

- `Dynamics.curveAction`: action integral `∫ t in a..b, L (curveVelocityLift I γ t)` of a curve.
- `Dynamics.IsActionAdmissibleOn`: admissibility guard combining `AbsolutelyContinuousOnInterval`
  with `IntervalIntegrable` of the Lagrangian along the velocity lift.
- `Dynamics.dist_le_integral_norm_curveVelocity`: endpoint distance bounded by integrated speed.
- `Dynamics.exists_tendstoUniformlyOn_of_curveAction_le`,
  `Dynamics.isActionAdmissibleOn_and_curveAction_le_of_tendstoUniformlyOn`: pure-`C⁰` Tonelli
  compactness and action lower semicontinuity.
-/

@[expose] public section

open Bundle Filter Manifold MeasureTheory Metric Set TauCeti.Manifold Topology
open scoped ContDiff ENNReal Manifold NNReal

noncomputable section

namespace Dynamics

/-! ### Curve action and finite-action admissibility -/

section CurveActionDefs

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] (I : ModelWithCorners ℝ E H_mod)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M]

/-- The **Lagrangian action** of a curve `γ : ℝ → M` over `[a, b]` with respect to
`L : TangentBundle I M → ℝ`, defined as `∫ t in a..b, L (curveVelocityLift I γ t)`.

Since Mathlib's Bochner interval integral returns `0` when the integrand is not integrable,
variational infima over curves must be guarded by `Dynamics.IsActionAdmissibleOn`. -/
def curveAction (L : TangentBundle I M → ℝ) (γ : ℝ → M) (a b : ℝ) : ℝ :=
  ∫ t in a..b, L (curveVelocityLift I γ t)

/-- Definitional equality for `Dynamics.curveAction`. -/
lemma curveAction_def (L : TangentBundle I M → ℝ) :
    curveAction I L = fun γ a b ↦ ∫ t in a..b, L (curveVelocityLift I γ t) := rfl

/-- Pointwise evaluation of `Dynamics.curveAction`. -/
@[simp, grind =]
lemma curveAction_apply (L : TangentBundle I M → ℝ) (γ : ℝ → M) (a b : ℝ) :
    curveAction I L γ a b = ∫ t in a..b, L (curveVelocityLift I γ t) := rfl

end CurveActionDefs

section AdmissibilityDefs

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] (I : ModelWithCorners ℝ E H_mod)
  {M : Type*} [PseudoMetricSpace M] [ChartedSpace H_mod M]

/-- **Finite-action admissibility guard**: a curve `γ : ℝ → M` is action-admissible on `[a, b]` for
`L : TangentBundle I M → ℝ` if `γ` is absolutely continuous on `[a, b]` and
`t ↦ L (curveVelocityLift I γ t)` is interval-integrable on `a..b`.

Guarding variational infima with this predicate prevents curves with non-integrable action (for
which Mathlib's Bochner integral defaults to `0`, e.g. `γ(t) = √t` with `L(v) = ‖v‖^2 / 2` on
`[0, 1]`) from polluting `sInf` with `0`. -/
def IsActionAdmissibleOn (L : TangentBundle I M → ℝ) (γ : ℝ → M) (a b : ℝ) : Prop :=
  AbsolutelyContinuousOnInterval γ a b ∧
    IntervalIntegrable (fun t ↦ L (curveVelocityLift I γ t)) volume a b

/-- Definitional equality for `Dynamics.IsActionAdmissibleOn`. -/
lemma isActionAdmissibleOn_def (L : TangentBundle I M → ℝ) (γ : ℝ → M) (a b : ℝ) :
    IsActionAdmissibleOn I L γ a b =
      (AbsolutelyContinuousOnInterval γ a b ∧
        IntervalIntegrable (fun t ↦ L (curveVelocityLift I γ t)) volume a b) := rfl

/-- Characterization of `Dynamics.IsActionAdmissibleOn`. -/
@[simp, grind =]
lemma isActionAdmissibleOn_iff {L : TangentBundle I M → ℝ} {γ : ℝ → M} {a b : ℝ} :
    IsActionAdmissibleOn I L γ a b ↔
      AbsolutelyContinuousOnInterval γ a b ∧
        IntervalIntegrable (fun t ↦ L (curveVelocityLift I γ t)) volume a b := Iff.rfl

end AdmissibilityDefs

section AdmissibilityClosure

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M]

/-- Any curve is action-admissible on a degenerate interval `[a, a]`. -/
theorem isActionAdmissibleOn_refl (L : TangentBundle I M → ℝ) (γ : ℝ → M) (a : ℝ) :
    IsActionAdmissibleOn I L γ a a :=
  ⟨AbsolutelyContinuousOnInterval.refl γ a, IntervalIntegrable.refl⟩

/-- Action-admissibility is preserved under restriction to subintervals `uIcc c d ⊆ uIcc a b`. -/
theorem isActionAdmissibleOn_mono {L : TangentBundle I M → ℝ} {γ : ℝ → M} {a b c d : ℝ}
    (hγ : IsActionAdmissibleOn I L γ a b) (hsub : uIcc c d ⊆ uIcc a b) :
    IsActionAdmissibleOn I L γ c d :=
  ⟨hγ.1.mono hsub, hγ.2.mono_set hsub⟩

/-- Action-admissibility is symmetric in the interval endpoints. -/
theorem isActionAdmissibleOn_symm {L : TangentBundle I M → ℝ} {γ : ℝ → M} {a b : ℝ}
    (hγ : IsActionAdmissibleOn I L γ a b) : IsActionAdmissibleOn I L γ b a :=
  ⟨hγ.1.symm, hγ.2.symm⟩

private lemma curveVelocityLift_piecewise_left {γ₁ γ₂ : ℝ → M} {a b t : ℝ} (ht : t ∈ Ico a b) :
    curveVelocityLift I (fun s ↦ if s ≤ b then γ₁ s else γ₂ s) t = curveVelocityLift I γ₁ t := by
  have hev : (fun s ↦ if s ≤ b then γ₁ s else γ₂ s) =ᶠ[𝓝 t] γ₁ :=
    Filter.eventually_of_mem (Iio_mem_nhds ht.2) fun s hs ↦ by simp [hs.le]
  have h := (nhdsWithin_univ t ▸ hev).curveVelocityLiftWithin_eq (I := I) (by simp [ht.2.le])
  simpa only [curveVelocityLiftWithin_univ] using h

private lemma curveVelocityLift_piecewise_right {γ₁ γ₂ : ℝ → M} {b c t : ℝ} (ht : t ∈ Ioc b c) :
    curveVelocityLift I (fun s ↦ if s ≤ b then γ₁ s else γ₂ s) t = curveVelocityLift I γ₂ t := by
  have hev : (fun s ↦ if s ≤ b then γ₁ s else γ₂ s) =ᶠ[𝓝 t] γ₂ :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht.1) fun s hs ↦ by simp [hs.not_ge]
  have h := (nhdsWithin_univ t ▸ hev).curveVelocityLiftWithin_eq (I := I) (by simp [ht.1.not_ge])
  simpa only [curveVelocityLiftWithin_univ] using h

/-- On `[a, b]` with `a ≤ b`, concatenation of two action-admissible curves matching at the
junction preserves `Dynamics.IsActionAdmissibleOn`. -/
theorem isActionAdmissibleOn_piecewise {L : TangentBundle I M → ℝ} {γ₁ γ₂ : ℝ → M}
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h₁ : IsActionAdmissibleOn I L γ₁ a b) (h₂ : IsActionAdmissibleOn I L γ₂ b c)
    (hjoin : γ₁ b = γ₂ b) :
    IsActionAdmissibleOn I L (fun t ↦ if t ≤ b then γ₁ t else γ₂ t) a c := by
  refine ⟨absolutelyContinuousOnInterval_piecewise hab hbc h₁.1 h₂.1 hjoin, ?_⟩
  have hint₁ : IntervalIntegrable
      (fun t ↦ L (curveVelocityLift I (fun s ↦ if s ≤ b then γ₁ s else γ₂ s) t)) volume a b := by
    refine h₁.2.congr_ae ?_; rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hab]
    filter_upwards [volume.ae_ne b] with t htb ht
    exact congrArg L (curveVelocityLift_piecewise_left ⟨ht.1.le, lt_of_le_of_ne ht.2 htb⟩).symm
  have hint₂ : IntervalIntegrable
      (fun t ↦ L (curveVelocityLift I (fun s ↦ if s ≤ b then γ₁ s else γ₂ s) t)) volume b c := by
    refine h₂.2.congr_ae ?_; rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hbc]
    filter_upwards with t ht; exact congrArg L (curveVelocityLift_piecewise_right ht).symm
  exact hint₁.trans hint₂

/-- On `[a, b]` and `[b, c]` (`a ≤ b ≤ c`), the action of a piecewise concatenation equals the sum
of the actions of its two pieces. -/
theorem curveAction_piecewise {L : TangentBundle I M → ℝ} {γ₁ γ₂ : ℝ → M}
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h₁ : IsActionAdmissibleOn I L γ₁ a b) (h₂ : IsActionAdmissibleOn I L γ₂ b c)
    (hjoin : γ₁ b = γ₂ b) :
    curveAction I L (fun t ↦ if t ≤ b then γ₁ t else γ₂ t) a c =
      curveAction I L γ₁ a b + curveAction I L γ₂ b c := by
  let γ : ℝ → M := fun t ↦ if t ≤ b then γ₁ t else γ₂ t
  have hadm := isActionAdmissibleOn_piecewise hab hbc h₁ h₂ hjoin
  have hint₁ := (isActionAdmissibleOn_mono hadm
    (uIcc_of_le hab ▸ uIcc_of_le (hab.trans hbc) ▸ Icc_subset_Icc le_rfl hbc)).2
  have hint₂ := (isActionAdmissibleOn_mono hadm
    (uIcc_of_le hbc ▸ uIcc_of_le (hab.trans hbc) ▸ Icc_subset_Icc hab le_rfl)).2
  have h1 : curveAction I L γ a b = curveAction I L γ₁ a b := by
    refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le hab]
    filter_upwards [volume.ae_ne b] with t htb ht
    exact congrArg L (curveVelocityLift_piecewise_left ⟨ht.1.le, lt_of_le_of_ne ht.2 htb⟩)
  have h2 : curveAction I L γ b c = curveAction I L γ₂ b c := by
    refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le hbc]
    filter_upwards with t ht; exact congrArg L (curveVelocityLift_piecewise_right ht)
  rw [← h1, ← h2]; exact (intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂).symm

private lemma curveVelocityLift_comp_add_right {γ : ℝ → M} (τ t : ℝ) :
    curveVelocityLift I (fun s ↦ γ (s + τ)) t = curveVelocityLift I γ (t + τ) := by
  rw [curveVelocityLift_apply, curveVelocityLift_apply]; congr 1
  have hback : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ ↦ s - τ) (t + τ) :=
    ((contDiff_id.sub contDiff_const).contMDiff.mdifferentiableAt one_ne_zero)
  by_cases hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (t + τ)
  · exact (TauCeti.Manifold.curveVelocity_comp ((hasDerivAt_id t).add_const τ) hγ).trans
      (one_smul ℝ _)
  · have hnot : ¬ MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s ↦ γ (s + τ)) t := fun hc ↦ by
      have hc' := hc.comp_of_eq (t + τ) hback (add_sub_cancel_right t τ)
      rw [show (fun s ↦ γ (s + τ)) ∘ (fun s ↦ s - τ) = γ by ext s; simp] at hc'; exact hγ hc'
    rw [curveVelocity_apply, curveVelocity_apply,
      mfderiv_zero_of_not_mdifferentiableAt hγ, mfderiv_zero_of_not_mdifferentiableAt hnot]
    exact zero_apply _

/-- Time-translation `s ↦ γ (s + τ)` maps `IsActionAdmissibleOn I L γ (a + τ) (b + τ)` to
`IsActionAdmissibleOn I L (fun s ↦ γ (s + τ)) a b`. -/
theorem isActionAdmissibleOn_comp_add_right {L : TangentBundle I M → ℝ} {γ : ℝ → M}
    {a b τ : ℝ} (hγ : IsActionAdmissibleOn I L γ (a + τ) (b + τ)) :
    IsActionAdmissibleOn I L (fun s ↦ γ (s + τ)) a b := by
  refine ⟨?_, ?_⟩
  · have hmap : MapsTo (fun s : ℝ ↦ 1 * s + τ) (uIcc a b) (uIcc (a + τ) (b + τ)) := fun s hs ↦ by
      simp only [one_mul, mem_uIcc] at hs ⊢
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [left; right] <;> constructor <;> linarith
    simpa [one_mul, Function.comp_def] using hγ.1.comp_affine 1 τ hmap
  · have hcomp := hγ.2.comp_add_right τ; simp only [add_sub_cancel_right] at hcomp
    simpa only [curveVelocityLift_comp_add_right] using hcomp

/-- Time-translation `s ↦ γ (s + τ)` preserves `curveAction` from `[a + τ, b + τ]` to `[a, b]`. -/
theorem curveAction_comp_add_right (L : TangentBundle I M → ℝ) (γ : ℝ → M) (a b τ : ℝ) :
    curveAction I L (fun s ↦ γ (s + τ)) a b = curveAction I L γ (a + τ) (b + τ) := by
  simp only [curveAction_apply, curveVelocityLift_comp_add_right]
  exact intervalIntegral.integral_comp_add_right (fun s ↦ L (curveVelocityLift I γ s)) τ

end AdmissibilityClosure

section LipschitzAndBounds

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- On a compact smooth Riemannian manifold, every curve `γ` that is `K`-Lipschitz on `[a, b]`
(`a ≤ b`) is action-admissible for any continuous Lagrangian `L`. -/
theorem isActionAdmissibleOn_of_lipschitzOnWith [CompactSpace M]
    {L : TangentBundle I M → ℝ} (hL_cont : Continuous L) {γ : ℝ → M} {a b : ℝ} {K : ℝ≥0}
    (hab : a ≤ b) (hLip : LipschitzOnWith K γ (Icc a b)) :
    IsActionAdmissibleOn I L γ a b := by
  have hAC : AbsolutelyContinuousOnInterval γ a b :=
    (hLip.mono (uIcc_of_le hab).subset).absolutelyContinuousOnInterval
  refine ⟨hAC, (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 ?_⟩
  have hasm :=
    hL_cont.comp_aestronglyMeasurable (hAC.aestronglyMeasurable_curveVelocityLift (I := I))
  have hcomp : IsCompact {z : TangentBundle I M | ‖z.2‖ ≤ K} := by
    have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
      (F := E) (V := fun x : M ↦ TangentSpace I x)
    convert (isCompact_univ (X := M)).norm_le_bundle (F := E)
      (E := fun x : M ↦ TangentSpace I x) (K : ℝ) using 1
    ext; simp
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · have hE : Ioc a b = ∅ := by
      ext t; simp only [mem_empty_iff_false, iff_false]; intro _; exact hM.false (γ t)
    simp [hE]
  · obtain ⟨z₀, _, hz₀⟩ := hcomp.exists_isMaxOn ⟨TotalSpace.mk' E x₀ 0, by simp⟩
      hL_cont.abs.continuousOn
    refine IntegrableOn.of_bound measure_Ioc_lt_top hasm |L z₀| ?_
    filter_upwards [hLip.ae_norm_curveVelocity_le (I := I)] with t ht
    rw [Real.norm_eq_abs]; exact hz₀ (by simpa [curveVelocityLift_apply] using ht)

private theorem metricDerivative_le_enorm_curveVelocity {γ : ℝ → M} {t : ℝ}
    (hγt : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) :
    TauCeti.metricDerivative γ t ≤ ‖curveVelocity I γ t‖ₑ := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  set p : M := γ t
  obtain ⟨r, hr, hnorm⟩ := exists_isNormalDomain_ball (I := I) (M := M) p
  set U := Metric.ball (0 : TangentSpace I p) r
  set w : ℝ → TangentSpace I p := fun s ↦ riemannianLog I M p U (γ s)
  have hlog_diff := hnorm.mdifferentiableAt_riemannianLog hnorm.self_mem_image
  have hexp_diff : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p)
      (riemannianLog I M p U p) := by
    rw [hnorm.riemannianLog_self]
    exact (contMDiffAt_riemannianExp (zero_mem_expDomain p)).mdifferentiableAt (by simp)
  have hcomp_deriv := hasMFDerivAt_unique (hexp_diff.hasMFDerivAt.comp p hlog_diff.hasMFDerivAt)
    ((hasMFDerivAt_id p).congr_of_eventuallyEq_abuse
      (Filter.eventually_of_mem hnorm.image_mem_nhds fun q hq ↦ riemannianExp_riemannianLog hq))
  have hmf : mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U) p
      (curveVelocity I γ t) = curveVelocity I γ t := by
    have hcomp_v := DFunLike.congr_fun hcomp_deriv (curveVelocity I γ t)
    have h0 : mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (riemannianLog I M p U p)
        (mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U) p (curveVelocity I γ t)) =
        mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U) p (curveVelocity I γ t) := by
      rw [hnorm.riemannianLog_self]; exact mfderiv_riemannianExp_apply_zero p _
    rwa [ContinuousLinearMap.comp_apply, h0] at hcomp_v
  have hderiv := TauCeti.Manifold.hasDerivAt_comp_curve hlog_diff
    (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγt)
  have hnorm_mv : ‖mvfderiv I (riemannianLog I M p U) p (curveVelocity I γ t)‖ₑ =
      ‖curveVelocity I γ t‖ₑ := by
    change ‖NormedSpace.fromTangentSpace (riemannianLog I M p U p)
      (mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U) p (curveVelocity I γ t))‖ₑ = _
    rw [hmf]; rfl
  have hwt : w t = 0 := by simp [w, p, hnorm.riemannianLog_self]
  have hev : ∀ᶠ s in 𝓝[≠] t,
      edist (γ s) (γ t) / edist s t ≤ edist (w s) (w t) / edist s t := by
    filter_upwards [(hγt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      hnorm.image_mem_nhds] with s hs
    refine ENNReal.div_le_div_right ?_ _
    rw [edist_comm, show γ t = p from rfl, ← riemannianExp_riemannianLog hs, hwt, edist_zero_right]
    exact TauCeti.Manifold.edist_riemannianExp_le p (w s)
  calc TauCeti.metricDerivative γ t
      = limsup (fun s ↦ edist (γ s) (γ t) / edist s t) (𝓝[≠] t) :=
        TauCeti.metricDerivative_def γ t
    _ ≤ limsup (fun s ↦ edist (w s) (w t) / edist s t) (𝓝[≠] t) := limsup_le_limsup hev
    _ = ‖curveVelocity I γ t‖ₑ := by rw [← hnorm_mv]; exact hderiv.tendsto_edist_div.limsup_eq

/-- For an absolutely continuous curve `γ` on `[a, b]` (`a ≤ b`) on a compact smooth Riemannian
manifold, the endpoint distance `dist (γ a) (γ b)` is bounded above by the integral of its
Riemannian speed `∫ t in a..b, ‖curveVelocity I γ t‖`. -/
theorem dist_le_integral_norm_curveVelocity [CompactSpace M]
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b) (hγ : AbsolutelyContinuousOnInterval γ a b) :
    dist (γ a) (γ b) ≤ ∫ t in a..b, ‖curveVelocity I γ t‖ := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  have hI : IntegrableOn (fun t ↦ ‖curveVelocity I γ t‖) (Ioc a b) volume :=
    (hγ.intervalIntegrable_norm_curveVelocity (I := I)).1
  have hed : edist (γ a) (γ b) ≤ ∫⁻ t in Ioc a b, ‖curveVelocity I γ t‖ₑ := calc
    edist (γ a) (γ b) ≤ eVariationOn γ (Icc a b) :=
        eVariationOn.edist_le γ (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
    _ = ∫⁻ t in Ioc a b, TauCeti.metricDerivative γ t := by
        simpa only [uIcc_of_le hab, uIoc_of_le hab] using
          hγ.eVariationOn_eq_lintegral_metricDerivative
    _ ≤ ∫⁻ t in Ioc a b, ‖curveVelocity I γ t‖ₑ := lintegral_mono_ae (by
        filter_upwards [hγ.ae_mdifferentiableAt (I := I)] with t ht
        exact metricDerivative_le_enorm_curveVelocity ht)
  have hint_top : (∫⁻ t in Ioc a b, ‖curveVelocity I γ t‖ₑ) ≠ ⊤ := by
    simpa [HasFiniteIntegral] using hI.hasFiniteIntegral.ne
  rw [dist_edist, intervalIntegral.integral_of_le hab, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hI.aestronglyMeasurable]
  simp_rw [ofReal_norm]; exact ENNReal.toReal_mono hint_top hed

/-- If `L` satisfies `A * ‖z.2‖ - B ≤ L z`, then for any action-admissible curve `γ` on `[a, b]`
(`a ≤ b`), `A * ∫ t in a..b, ‖curveVelocity I γ t‖ - B * (b - a) ≤ curveAction I L γ a b`. -/
theorem sub_le_curveAction_integral_norm_of_bound [CompactSpace M]
    {L : TangentBundle I M → ℝ} {A B : ℝ} (hbound : ∀ z : TangentBundle I M, A * ‖z.2‖ - B ≤ L z)
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b) (hγ : IsActionAdmissibleOn I L γ a b) :
    A * (∫ t in a..b, ‖curveVelocity I γ t‖) - B * (b - a) ≤ curveAction I L γ a b := by
  have hint_vel : IntervalIntegrable (fun t ↦ A * ‖curveVelocity I γ t‖ - B) volume a b :=
    ((hγ.1.intervalIntegrable_norm_curveVelocity (I := I)).const_mul A).sub
      intervalIntegrable_const
  have hm := intervalIntegral.integral_mono hab hint_vel hγ.2 fun t ↦ by
    have ht := hbound (curveVelocityLift I γ t)
    rwa [curveVelocityLift_proj, curveVelocityLift_snd] at ht
  rwa [intervalIntegral.integral_sub
      ((hγ.1.intervalIntegrable_norm_curveVelocity (I := I)).const_mul A)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a) B] at hm

/-- If `L` satisfies `A * ‖z.2‖ - B ≤ L z` with `0 ≤ A`, then for any action-admissible curve `γ`
on `[a, b]` (`a ≤ b`), `A * dist (γ a) (γ b) - B * (b - a) ≤ curveAction I L γ a b`. -/
theorem sub_le_curveAction_dist_of_bound [CompactSpace M]
    {L : TangentBundle I M → ℝ} {A B : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ z : TangentBundle I M, A * ‖z.2‖ - B ≤ L z)
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b) (hγ : IsActionAdmissibleOn I L γ a b) :
    A * dist (γ a) (γ b) - B * (b - a) ≤ curveAction I L γ a b := by
  have h1 := sub_le_curveAction_integral_norm_of_bound hbound hab hγ
  have h2 := dist_le_integral_norm_curveVelocity (I := I) hab hγ.1; nlinarith

end LipschitzAndBounds

/-! ### Pure-`C⁰` Tonelli compactness and lower semicontinuity -/

section TonelliHelpers

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}

private lemma exists_dense_cotangent_smooth [I.Boundaryless] [FiniteDimensional ℝ E]
    {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (x₀ : M) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ∃ φ : ℕ → M → ℝ, φ 0 = 0 ∧ (∀ m, ContMDiff I 𝓘(ℝ) ∞ (φ m)) ∧
        ∀ y ∈ U, ∀ (ζ : TangentSpace I y →L[ℝ] ℝ) (ε : ℝ), 0 < ε →
          ∃ m : ℕ, ‖(TotalSpace.mk' (E →L[ℝ] ℝ) y (mfderiv I 𝓘(ℝ) (φ m) y) :
            TauCeti.CotangentBundle I M).2 - ζ‖ < ε := by
  obtain ⟨f⟩ := (inferInstance : Nonempty (SmoothBumpFunction I x₀))
  let U : Set M := (chartAt H_mod x₀).source ∩ extChartAt I x₀ ⁻¹' ball (extChartAt I x₀ x₀) f.rIn
  let ξ : ℕ → (E →L[ℝ] ℝ) := fun m ↦ match m with
    | 0 => 0
    | k + 1 => TopologicalSpace.denseSeq (E →L[ℝ] ℝ) k
  let φ : ℕ → M → ℝ := fun m ↦ match m with
    | 0 => 0
    | k + 1 => fun y ↦ f y * ξ (k + 1) (extChartAt I x₀ y)
  refine ⟨U, isOpen_extChartAt_preimage x₀ isOpen_ball,
    ⟨mem_chart_source _ _, by simpa using f.rIn_pos⟩, φ, rfl, fun m ↦ ?_, fun y hy ζ ε hε ↦ ?_⟩
  · cases m with
    | zero => exact contMDiff_const
    | succ k =>
      have hg : ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ ξ (k + 1) (extChartAt I x₀ y))
          (chartAt H_mod x₀).source := (ξ (k + 1)).contDiff.contMDiff.comp_contMDiffOn
        fun z hz ↦ (contMDiffAt_extChartAt' (n := ∞) hz).contMDiffWithinAt
      simpa [φ, smul_eq_mul] using f.contMDiff_smul hg
  · have hfeq : f =ᶠ[𝓝 y] 1 := f.eventuallyEq_one_of_dist_lt hy.1 hy.2
    have hsrc : y ∈ (extChartAt I x₀).source := by simpa [extChartAt_source] using hy.1
    have htgt := (extChartAt I x₀).map_source hsrc
    have hext : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I x₀) y :=
      (contMDiffAt_extChartAt' (n := ∞) hy.1).mdifferentiableAt (by simp)
    have hsymm : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x₀).symm (extChartAt I x₀ y) :=
      ((contMDiffWithinAt_extChartAt_symm_target (n := ∞) x₀ htgt).contMDiffAt
        (extChartAt_target_mem_nhds' htgt)).mdifferentiableAt (by simp)
    let T : TangentSpace I y →L[ℝ] E := mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y
    let S : E →L[ℝ] TangentSpace I y := mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm (extChartAt I x₀ y)
    have hST : S.comp T = ContinuousLinearMap.id ℝ (TangentSpace I y) :=
      hasMFDerivAt_unique (hsymm.hasMFDerivAt.comp y hext.hasMFDerivAt)
        ((hasMFDerivAt_id _).congr_of_eventuallyEq_abuse (Filter.eventually_of_mem
          (extChartAt_source_mem_nhds' hsrc) fun z hz ↦ (extChartAt I x₀).left_inv hz))
    have hderiv_eq : ∀ k : ℕ, (TotalSpace.mk' (E →L[ℝ] ℝ) y (mfderiv I 𝓘(ℝ) (φ (k + 1)) y) :
        TauCeti.CotangentBundle I M).2 = (ξ (k + 1)).comp T := fun k ↦ by
      have hφeq : φ (k + 1) =ᶠ[𝓝 y] fun z ↦ ξ (k + 1) (extChartAt I x₀ z) :=
        hfeq.mono fun z hz ↦ by simp [φ, hz]
      change mfderiv I 𝓘(ℝ) (φ (k + 1)) y = (ξ (k + 1)).comp T; rw [hφeq.mfderiv_eq]
      exact (((ξ (k + 1)).hasFDerivAt.hasMFDerivAt).comp y hext.hasMFDerivAt).mfderiv
    have hcomp_surj : Function.Surjective (fun η : E →L[ℝ] ℝ ↦ η.comp T) := fun ζ' ↦
      ⟨ζ'.comp S, by
        dsimp only; rw [ContinuousLinearMap.comp_assoc, hST, ContinuousLinearMap.comp_id]⟩
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.1 ((hcomp_surj.denseRange).comp
      (TopologicalSpace.denseRange_denseSeq (E →L[ℝ] ℝ))
      ((ContinuousLinearMap.compL ℝ (TangentSpace I y) E ℝ).flip T).continuous) ζ ε hε
    refine ⟨k + 1, ?_⟩; rw [hderiv_eq k, ← dist_eq_norm, dist_comm]; exact hk

private lemma continuous_mk_mfderiv {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M]
    [IsManifold I ∞ M] {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) :
    Continuous (fun x ↦
      (TotalSpace.mk' (E →L[ℝ] ℝ) x (mfderiv I 𝓘(ℝ) ψ x) : TauCeti.CotangentBundle I M)) := by
  have hΨ : ContMDiff I (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) (1 : WithTop ℕ∞)
      (fun x : M ↦ (TotalSpace.mk' (ℝ →L[ℝ] ℝ) (ψ x) (ContinuousLinearMap.id ℝ ℝ) :
        TauCeti.CotangentBundle 𝓘(ℝ) ℝ)) := fun x₀ ↦ by
    rw [contMDiffAt_hom_bundle]; refine ⟨(hψ.of_le (by decide)) x₀, ?_⟩
    have hconst : (fun x : M ↦ ContinuousLinearMap.inCoordinates ℝ (TangentSpace 𝓘(ℝ)) ℝ
        (fun _ : ℝ ↦ ℝ) (ψ x₀) (ψ x) (ψ x₀) (ψ x) (ContinuousLinearMap.id ℝ ℝ)) =
        fun _ ↦ ContinuousLinearMap.id ℝ ℝ := by
      funext x
      exact ContinuousLinearMap.ext_ring (by simp [ContinuousLinearMap.inCoordinates]; rfl)
    change ContMDiffAt I 𝓘(ℝ, ℝ →L[ℝ] ℝ) 1
      (fun x : M ↦ ContinuousLinearMap.inCoordinates ℝ (TangentSpace 𝓘(ℝ)) ℝ
        (fun _ : ℝ ↦ ℝ) (ψ x₀) (ψ x) (ψ x₀) (ψ x) (ContinuousLinearMap.id ℝ ℝ)) x₀
    rw [hconst]; exact contMDiffAt_const
  have hcont := (TauCeti.CotangentBundle.contMDiff_mk_comp_mfderiv (m := 1) (n := ∞)
    (Ψ := fun x ↦ (TotalSpace.mk' (ℝ →L[ℝ] ℝ) (ψ x) (ContinuousLinearMap.id ℝ ℝ) :
      TauCeti.CotangentBundle 𝓘(ℝ) ℝ)) (g := id) (f := ψ)
    (fun _ ↦ rfl) hΨ (contMDiff_id (n := 1)) hψ (by decide)).continuous
  have heq : (fun x : M ↦ (TotalSpace.mk' (E →L[ℝ] ℝ) (id x)
      ((ContinuousLinearMap.id ℝ ℝ).comp (mfderiv I 𝓘(ℝ) ψ (id x))) :
      TauCeti.CotangentBundle I M)) =
      fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (mfderiv I 𝓘(ℝ) ψ x) := by funext x; congr 1
  exact heq ▸ hcont

private lemma continuous_totalSpace_smul {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M]
    [IsManifold I 1 M] (c : ℝ) :
    Continuous (fun z : TangentBundle I M ↦ TotalSpace.mk' E z.1 (c • z.2)) := by
  rw [continuous_iff_continuousAt]; intro z₀; let e := trivializationAt E (TangentSpace I) z₀.1
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨(FiberBundle.continuous_proj E (TangentSpace I)).continuousAt, ?_⟩
  have hbase := e.open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) z₀.1)
  have hev : (fun z : TangentBundle I M ↦ (e (TotalSpace.mk' E z.1 (c • z.2))).2) =ᶠ[𝓝 z₀]
      fun z ↦ c • (e z).2 := by
    filter_upwards [(FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.preimage_mem_nhds
      hbase] with z hz
    simp only [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hz, map_smul]
  exact (continuousAt_const.smul (continuousAt_snd.comp (e.continuousAt
    (e.mem_source.2 (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I)
      z₀.1))))).congr_of_eventuallyEq hev

private lemma integral_rescaled_add_const {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M]
    {L : TangentBundle I M → ℝ} {γ : ℝ → M} {a b τ B₀ : ℝ}
    (hint : IntervalIntegrable
      (fun s ↦ τ * L (TotalSpace.mk' E (γ s) (τ⁻¹ • curveVelocity I γ s))) volume a b) :
    ∫ s in a..b, τ * (L (TotalSpace.mk' E (γ s) (τ⁻¹ • curveVelocity I γ s)) + B₀) =
      (∫ s in a..b, τ * L (TotalSpace.mk' E (γ s) (τ⁻¹ • curveVelocity I γ s))) +
        τ * B₀ * (b - a) := by
  simp_rw [mul_add]; rw [intervalIntegral.integral_add hint intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a)]

private lemma insertInterval_pairwiseDisjoint (S : Finset (ℝ × ℝ))
    (hS_lt : ∀ p ∈ S, p.1 < p.2)
    (hS_disj : (S : Set (ℝ × ℝ)).PairwiseDisjoint fun p ↦ Icc p.1 p.2) {u v : ℝ} (huv : u < v) :
    ∃ S' : Finset (ℝ × ℝ), (∀ p ∈ S', p.1 < p.2) ∧
      (S' : Set (ℝ × ℝ)).PairwiseDisjoint (fun p ↦ Icc p.1 p.2) ∧
      (⋃ p ∈ S', Icc p.1 p.2) = (⋃ p ∈ S, Icc p.1 p.2) ∪ Icc u v := by
  classical
  let hit := S.filter fun p ↦ ¬ Disjoint (Icc p.1 p.2) (Icc u v)
  let miss := S.filter fun p ↦ Disjoint (Icc p.1 p.2) (Icc u v)
  let u' := hit.fold min u Prod.fst; let v' := hit.fold max v Prod.snd
  have hu' : u' ≤ u := (Finset.fold_min_le (c := u)).2 (Or.inl le_rfl)
  have hv' : v ≤ v' := (Finset.le_fold_max (c := v)).2 (Or.inl le_rfl)
  have hIcc_eq : Icc u' v' = (⋃ p ∈ hit, Icc p.1 p.2) ∪ Icc u v := by
    apply Subset.antisymm
    · intro x hx; by_cases hx_lt : x < u
      · obtain ⟨p, hp, hpx⟩ : ∃ p ∈ hit, p.1 ≤ x := by
          by_contra hnone; push Not at hnone
          exact ((Finset.lt_fold_min (c := x)).2 ⟨hx_lt, hnone⟩).not_ge hx.1
        obtain ⟨_, hy1, hy2⟩ := Set.not_disjoint_iff.1 (Finset.mem_filter.1 hp).2
        exact Or.inl (mem_biUnion hp ⟨hpx, hx_lt.le.trans (hy2.1.trans hy1.2)⟩)
      · by_cases hx_gt : v < x
        · obtain ⟨p, hp, hxp⟩ : ∃ p ∈ hit, x ≤ p.2 := by
            by_contra hnone; push Not at hnone
            exact ((Finset.fold_max_lt (c := x)).2 ⟨hx_gt, hnone⟩).not_ge hx.2
          obtain ⟨_, hy1, hy2⟩ := Set.not_disjoint_iff.1 (Finset.mem_filter.1 hp).2
          exact Or.inl (mem_biUnion hp ⟨hy1.1.trans (hy2.2.trans hx_gt.le), hxp⟩)
        · exact Or.inr ⟨not_lt.1 hx_lt, not_lt.1 hx_gt⟩
    · exact union_subset (iUnion₂_subset fun p hp ↦ Icc_subset_Icc
        ((Finset.fold_min_le (c := p.1)).2 (Or.inr ⟨p, hp, le_rfl⟩))
        ((Finset.le_fold_max (c := p.2)).2 (Or.inr ⟨p, hp, le_rfl⟩))) (Icc_subset_Icc hu' hv')
  refine ⟨insert (u', v') miss, fun p hp ↦ ?_, ?_, ?_⟩
  · rcases Finset.mem_insert.1 hp with rfl | hpm
    · exact lt_of_le_of_lt hu' (lt_of_lt_of_le huv hv')
    · exact hS_lt p (Finset.mem_filter.1 hpm).1
  · rw [Finset.coe_insert, pairwiseDisjoint_insert]
    refine ⟨hS_disj.subset (Finset.filter_subset _ _), fun q hq _ ↦ ?_⟩
    rw [hIcc_eq, disjoint_union_left]
    exact ⟨disjoint_iUnion₂_left.2 fun p hp ↦ hS_disj (Finset.mem_filter.1 hp).1
      (Finset.mem_filter.1 hq).1 fun h ↦ (Finset.mem_filter.1 hp).2
      (h ▸ (Finset.mem_filter.1 hq).2), (Finset.mem_filter.1 hq).2.symm⟩
  · rw [Finset.set_biUnion_insert, hIcc_eq]
    ext x; simp only [mem_union, mem_iUnion, exists_prop, hit, miss, Finset.mem_filter]
    constructor
    · rintro ((⟨p, ⟨hp, _⟩, hx⟩ | hx) | ⟨p, ⟨hp, _⟩, hx⟩) <;>
        [exact Or.inl ⟨p, hp, hx⟩; exact Or.inr hx; exact Or.inl ⟨p, hp, hx⟩]
    · rintro (⟨p, hp, hx⟩ | hx)
      · by_cases h : Disjoint (Icc p.1 p.2) (Icc u v)
        · exact Or.inr ⟨p, ⟨hp, h⟩, hx⟩
        · exact Or.inl (Or.inl ⟨p, ⟨hp, h⟩, hx⟩)
      · exact Or.inl (Or.inr hx)

private lemma exists_pairwiseDisjoint_interval_approx
    {c d : ℝ} {N : ℕ} (h : Fin (N + 1) → ℝ → ℝ) (hh : ∀ m, IntegrableOn (h m) (Ioc c d) volume)
    (E_part : Fin (N + 1) → Set ℝ) (hE_meas : ∀ m, MeasurableSet (E_part m))
    (hE_sub : ∀ m, E_part m ⊆ Ioo c d)
    (hE_disj : (univ : Set (Fin (N + 1))).PairwiseDisjoint E_part) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Fin (N + 1) → Finset (ℝ × ℝ),
      (∀ m, ∀ p ∈ S m, p.1 < p.2 ∧ Icc p.1 p.2 ⊆ Ioo c d) ∧
      (∀ m, (S m : Set (ℝ × ℝ)).PairwiseDisjoint fun p ↦ Icc p.1 p.2) ∧
      (∀ m₁ m₂, m₁ ≠ m₂ → ∀ p₁ ∈ S m₁, ∀ p₂ ∈ S m₂, Disjoint (Icc p₁.1 p₁.2) (Icc p₂.1 p₂.2)) ∧
      ∀ m, (∫ s in E_part m, h m s) - ε / (N + 1) ≤ ∑ p ∈ S m, ∫ s in p.1..p.2, h m s := by
  classical
  let δ : ℝ := ε / (N + 1); have hδ : 0 < δ := by positivity
  let μ₀ := volume.restrict (Ioc c d)
  have h_small : ∀ m : Fin (N + 1), ∃ η > 0, ∀ A : Set ℝ, MeasurableSet A →
      volume A < ENNReal.ofReal η → ∫ s in A ∩ Ioc c d, ‖h m s‖ < δ := fun m ↦ by
    obtain ⟨U, hU, hUint⟩ := Filter.mem_comap.1
      ((((hh m).integrable.norm).tendsto_setIntegral_nhds_zero
        (l := Filter.comap μ₀ (𝓝 0)) (s := id) tendsto_comap).eventually
        (Metric.ball_mem_nhds 0 hδ))
    obtain ⟨b, hb_pos, hb⟩ := (nhds_bot_basis : (𝓝 (0 : ℝ≥0∞)).HasBasis _ _).mem_iff.1 hU
    let η : ℝ := if b = ⊤ then 1 else min 1 (b.toReal / 2)
    have hη_pos : 0 < η := by
      by_cases htop : b = ⊤
      · simp only [η, htop, ↓reduceIte, zero_lt_one]
      · simp only [η, htop, ↓reduceIte]
        exact lt_min one_pos (half_pos (ENNReal.toReal_pos hb_pos.ne' htop))
    have hη_lt : ENNReal.ofReal η < b := by
      by_cases htop : b = ⊤
      · simp [η, htop]
      · simp only [η, htop, ↓reduceIte]
        have hbr := ENNReal.toReal_pos hb_pos.ne' htop
        exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_lt
          (((ENNReal.ofReal_lt_ofReal_iff hbr).2 (half_lt_self hbr)).trans_eq
            (ENNReal.ofReal_toReal htop))
    refine ⟨η, hη_pos, fun A hAm hAv ↦ ?_⟩
    have hnorm : dist (∫ x in A, ‖h m x‖ ∂μ₀) 0 < δ :=
      hUint (hb ((Measure.restrict_apply_le _ _).trans_lt (hAv.trans hη_lt)))
    rwa [dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (setIntegral_nonneg hAm fun _ _ ↦ norm_nonneg _),
      Measure.restrict_restrict hAm] at hnorm
  choose η hη_pos hη using h_small
  choose K hK_sub hK_comp hK_vol using fun m : Fin (N + 1) ↦
    (hE_meas m).exists_isCompact_sdiff_lt ((measure_mono ((hE_sub m).trans
      Ioo_subset_Ioc_self)).trans_lt (measure_Ioc_lt_top (μ := volume))).ne
      (ENNReal.ofReal_pos.2 (half_pos (hη_pos m))).ne'
  choose U_open hU_sup hU_open hU_vol using fun m ↦ (hK_comp m).exists_isOpen_lt_add
    (μ := volume) (ENNReal.ofReal_pos.2 (half_pos (hη_pos m))).ne'
  choose ρ_m hρ_pos hρ_disj using fun m : Fin (N + 1) ↦ Disjoint.exists_thickenings (by
    rw [disjoint_union_right]
    exact ⟨disjoint_iUnion₂_right.2 fun j hj ↦ (hE_disj (mem_univ m) (mem_univ j)
      (Finset.ne_of_mem_erase hj).symm).mono (hK_sub m) (hK_sub j),
      disjoint_compl_right.mono_left ((hK_sub m).trans (hE_sub m))⟩)
    (hK_comp m) ((Finset.isCompact_biUnion (Finset.univ.erase m) fun j _ ↦
      hK_comp j).isClosed.union isOpen_Ioo.isClosed_compl)
  let ρ : ℝ := Finset.univ.inf' Finset.univ_nonempty ρ_m
  have hρ : 0 < ρ := (Finset.lt_inf'_iff _).2 fun m _ ↦ hρ_pos m
  let V : Fin (N + 1) → Set ℝ := fun m ↦ U_open m ∩ thickening ρ (K m)
  have hV_sub_Ioo : ∀ m, V m ⊆ Ioo c d := fun m ↦ by
    have h1 := thickening_mono (Finset.inf'_le (f := ρ_m) (Finset.mem_univ m)) (K m)
    have h2 : (⋃ i ∈ Finset.univ.erase m, K i) ∪ (Ioo c d)ᶜ ⊆
        thickening (ρ_m m) ((⋃ i ∈ Finset.univ.erase m, K i) ∪ (Ioo c d)ᶜ) :=
      self_subset_thickening (hρ_pos m) _
    simpa only [compl_compl] using inter_subset_right.trans
      (h1.trans ((hρ_disj m).mono_right (subset_union_right.trans h2)).subset_compl_right)
  have hV_disj : ∀ m₁ m₂, m₁ ≠ m₂ → Disjoint (V m₁) (V m₂) := fun m₁ m₂ hne ↦ (hρ_disj m₁).mono
    (inter_subset_right.trans (thickening_mono (Finset.inf'_le (f := ρ_m) (Finset.mem_univ m₁)) _))
    (inter_subset_right.trans ((thickening_mono (Finset.inf'_le (f := ρ_m)
      (Finset.mem_univ m₁)) _).trans (thickening_subset_of_subset (ρ_m m₁)
      ((subset_biUnion_of_mem (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ m₂⟩)).trans
        subset_union_left))))
  have hS_ex : ∀ m : Fin (N + 1), ∃ S : Finset (ℝ × ℝ),
      (∀ p ∈ S, p.1 < p.2 ∧ Icc p.1 p.2 ⊆ V m) ∧
      (S : Set (ℝ × ℝ)).PairwiseDisjoint (fun p ↦ Icc p.1 p.2) ∧
      K m ⊆ ⋃ p ∈ S, Icc p.1 p.2 := fun m ↦ by
    have hcov : ∀ x ∈ K m, ∃ r > 0, Icc (x - r) (x + r) ⊆ V m := fun x hx ↦ by
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 ((hU_open m).inter isOpen_thickening) x
        ⟨hU_sup m hx, self_subset_thickening hρ _ hx⟩
      exact ⟨r / 2, half_pos hr, fun y hy ↦ hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])⟩
    choose r hr_pos hr_sub using fun x : K m ↦ hcov x.1 x.2
    obtain ⟨F, hF_cov⟩ := (hK_comp m).elim_finite_subcover
      (fun x : K m ↦ Ioo (x.1 - r x) (x.1 + r x)) (fun _ ↦ isOpen_Ioo) (fun x hx ↦ mem_iUnion.2
        ⟨⟨x, hx⟩, by
          let hrx := hr_pos ⟨x, hx⟩; exact ⟨sub_lt_self x hrx, lt_add_of_pos_right x hrx⟩⟩)
    have hF_ind : ∀ F₀ : Finset (K m), ∃ S : Finset (ℝ × ℝ),
        (∀ p ∈ S, p.1 < p.2 ∧ Icc p.1 p.2 ⊆ V m) ∧
        (S : Set (ℝ × ℝ)).PairwiseDisjoint (fun p ↦ Icc p.1 p.2) ∧
        (⋃ x ∈ F₀, Ioo (x.1 - r x) (x.1 + r x)) ⊆ ⋃ p ∈ S, Icc p.1 p.2 := by
      intro F₀; induction F₀ using Finset.induction_on with
      | empty => exact ⟨∅, by simp, by simp, by simp⟩
      | @insert x F₁ _ ih =>
        obtain ⟨S₁, hS₁_lt, hS₁_disj, hS₁_cov⟩ := ih
        obtain ⟨S₂, hS₂_lt, hS₂_disj, hS₂_eq⟩ := insertInterval_pairwiseDisjoint S₁
          (fun p hp ↦ (hS₁_lt p hp).1) hS₁_disj
          (lt_trans (sub_lt_self x.1 (hr_pos x)) (lt_add_of_pos_right x.1 (hr_pos x)))
        refine ⟨S₂, fun p hp ↦ ⟨hS₂_lt p hp, fun y hy ↦ ?_⟩, hS₂_disj, ?_⟩
        · rcases (hS₂_eq ▸ mem_biUnion hp hy) with hy₁ | hy₂
          · obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 hy₁; exact (hS₁_lt q hq).2 hyq
          · exact hr_sub x hy₂
        · rw [Finset.set_biUnion_insert, hS₂_eq]
          exact union_subset (Ioo_subset_Icc_self.trans subset_union_right)
            (hS₁_cov.trans subset_union_left)
    obtain ⟨S, hS_sub, hS_disj, hS_cov⟩ := hF_ind F; exact ⟨S, hS_sub, hS_disj, hF_cov.trans hS_cov⟩
  choose S hS_sub hS_disj hS_cov using hS_ex
  refine ⟨S, fun m p hp ↦ ⟨(hS_sub m p hp).1, (hS_sub m p hp).2.trans (hV_sub_Ioo m)⟩, hS_disj,
    fun m₁ m₂ hne p₁ hp₁ p₂ hp₂ ↦ (hV_disj m₁ m₂ hne).mono
      (hS_sub m₁ p₁ hp₁).2 (hS_sub m₂ p₂ hp₂).2, fun m ↦ ?_⟩
  let T : Set ℝ := ⋃ p ∈ S m, Icc p.1 p.2
  have hT_sub_V : T ⊆ V m := iUnion₂_subset fun p hp ↦ (hS_sub m p hp).2
  have hT_sub_Ioc : T ⊆ Ioc c d := hT_sub_V.trans ((hV_sub_Ioo m).trans Ioo_subset_Ioc_self)
  have hT_meas : MeasurableSet T := Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Icc
  have h_sum_eq : ∑ p ∈ S m, ∫ s in p.1..p.2, h m s = ∫ s in T, h m s := by
    rw [Finset.sum_congr rfl fun p hp ↦ by
      rw [intervalIntegral.integral_of_le (hS_sub m p hp).1.le, ← integral_Icc_eq_integral_Ioc]]
    exact (integral_biUnion_finset (S m) (fun _ _ ↦ measurableSet_Icc) (hS_disj m) fun p hp ↦
      (hh m).mono_set ((hS_sub m p hp).2.trans ((hV_sub_Ioo m).trans Ioo_subset_Ioc_self))).symm
  have h_diff_vol : volume (T \ E_part m ∪ E_part m \ T) < ENNReal.ofReal (η m) := by
    have hV_diff : volume (V m \ K m) < ENNReal.ofReal (η m / 2) := by
      have h2 : volume (U_open m \ K m) < ENNReal.ofReal (η m / 2) := by
        rw [measure_sdiff (hU_sup m) (hK_comp m).measurableSet.nullMeasurableSet
          (hK_comp m).measure_lt_top.ne]
        exact ENNReal.sub_lt_of_lt_add (measure_mono (hU_sup m))
          (add_comm (volume (K m)) (ENNReal.ofReal (η m / 2)) ▸ hU_vol m)
      exact (measure_mono (sdiff_subset_sdiff_left inter_subset_left)).trans_lt h2
    have hsub_D : T \ E_part m ∪ E_part m \ T ⊆ (V m \ K m) ∪ (E_part m \ K m) := by
      rintro s (⟨hsT, hsE⟩ | ⟨hsE, hsT⟩)
      · exact Or.inl ⟨hT_sub_V hsT, fun hsK ↦ hsE (hK_sub m hsK)⟩
      · exact Or.inr ⟨hsE, fun hsK ↦ hsT (hS_cov m hsK)⟩
    calc volume (T \ E_part m ∪ E_part m \ T)
        ≤ volume (V m \ K m) + volume (E_part m \ K m) :=
          (measure_mono hsub_D).trans (measure_union_le _ _)
      _ < ENNReal.ofReal (η m / 2) + ENNReal.ofReal (η m / 2) :=
          ENNReal.add_lt_add hV_diff (hK_vol m)
      _ = ENNReal.ofReal (η m) := by
          rw [← ENNReal.ofReal_add (half_pos (hη_pos m)).le (half_pos (hη_pos m)).le, add_halves]
  have h_small_D := hη m (T \ E_part m ∪ E_part m \ T)
    ((hT_meas.diff (hE_meas m)).union ((hE_meas m).diff hT_meas)) h_diff_vol
  rw [inter_eq_left.2 (union_subset (sdiff_subset.trans hT_sub_Ioc)
    (sdiff_subset.trans ((hE_sub m).trans Ioo_subset_Ioc_self)))] at h_small_D
  have hT_int := (hh m).mono_set hT_sub_Ioc
  have hE_int := (hh m).mono_set ((hE_sub m).trans Ioo_subset_Ioc_self)
  have hTE1 := setIntegral_union (disjoint_sdiff_inter : Disjoint (T \ E_part m) (T ∩ E_part m))
    (hT_meas.inter (hE_meas m)) (hT_int.mono_set sdiff_subset) (hT_int.mono_set inter_subset_left)
  have hTE2 := setIntegral_union (disjoint_sdiff_inter : Disjoint (E_part m \ T) (E_part m ∩ T))
    ((hE_meas m).inter hT_meas) (hE_int.mono_set sdiff_subset) (hE_int.mono_set inter_subset_left)
  rw [sdiff_union_inter] at hTE1; rw [sdiff_union_inter, inter_comm (E_part m) T] at hTE2
  have h_bound : |(∫ s in T, h m s) - (∫ s in E_part m, h m s)| ≤
      ∫ s in T \ E_part m ∪ E_part m \ T, ‖h m s‖ := calc
    |(∫ s in T, h m s) - (∫ s in E_part m, h m s)|
        = ‖(∫ s in T \ E_part m, h m s) - (∫ s in E_part m \ T, h m s)‖ := by
            rw [← Real.norm_eq_abs, hTE1, hTE2]; congr 1; ring
    _ ≤ ‖∫ s in T \ E_part m, h m s‖ + ‖∫ s in E_part m \ T, h m s‖ := norm_sub_le _ _
    _ ≤ (∫ s in T \ E_part m, ‖h m s‖) + ∫ s in E_part m \ T, ‖h m s‖ :=
        add_le_add (norm_integral_le_integral_norm _) (norm_integral_le_integral_norm _)
    _ = ∫ s in T \ E_part m ∪ E_part m \ T, ‖h m s‖ := by
        rw [setIntegral_union disjoint_sdiff_sdiff ((hE_meas m).diff hT_meas)
          ((hh m).mono_set (sdiff_subset.trans hT_sub_Ioc)).norm
          ((hh m).mono_set (sdiff_subset.trans ((hE_sub m).trans Ioo_subset_Ioc_self))).norm]
  rw [h_sum_eq]; dsimp only [δ] at h_small_D; linarith [(abs_lt.1 (h_bound.trans_lt h_small_D)).1]

private lemma partition_Ioc_props {a b : ℝ} (hab_lt : a < b) {K : ℕ} (hK_pos : 0 < K) :
    let t : ℕ → ℝ := fun j ↦ a + (j : ℝ) * ((b - a) / K)
    (∀ j, t j < t (j + 1)) ∧ (∀ j : Fin K, Icc (t j) (t (j + 1)) ⊆ Icc a b) ∧
    (univ : Set (Fin K)).PairwiseDisjoint (fun j ↦ Ioc (t j) (t (j + 1))) ∧
    (⋃ j : Fin K, Ioc (t j) (t (j + 1))) = Ioc a b := by
  intro t
  have hstep_pos : 0 < (b - a) / K := div_pos (sub_pos.2 hab_lt) (Nat.cast_pos.2 hK_pos)
  have hKstep : (K : ℝ) * ((b - a) / K) = b - a := mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hK_pos.ne')
  have ht_mono : ∀ j, t j < t (j + 1) := fun j ↦ by dsimp [t]; push_cast; linarith
  have ht_sub : ∀ j : Fin K, Icc (t j) (t (j + 1)) ⊆ Icc a b := fun j s hs ↦ by
    have hle : ((j : ℝ) + 1) * ((b - a) / K) ≤ b - a :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast j.isLt) hstep_pos.le).trans_eq hKstep
    refine ⟨by dsimp [t] at hs; linarith [hs.1, mul_nonneg (Nat.cast_nonneg j.1) hstep_pos.le],
      by dsimp [t] at hs; push_cast at hs; linarith [hs.2]⟩
  have ht_disj : (univ : Set (Fin K)).PairwiseDisjoint fun j ↦ Ioc (t j) (t (j + 1)) := by
    intro j₁ _ j₂ _ hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact Ioc_disjoint_Ioc_of_le (by
        have hle := mul_le_mul_of_nonneg_right
          (by exact_mod_cast hlt : ((j₁.1 + 1 : ℕ) : ℝ) ≤ j₂.1) hstep_pos.le
        dsimp [t]; push_cast at hle ⊢; linarith)
    · exact (Ioc_disjoint_Ioc_of_le (by
        have hle := mul_le_mul_of_nonneg_right
          (by exact_mod_cast hgt : ((j₂.1 + 1 : ℕ) : ℝ) ≤ j₁.1) hstep_pos.le
        dsimp [t]; push_cast at hle ⊢; linarith)).symm
  refine ⟨ht_mono, ht_sub, ht_disj, Subset.antisymm (iUnion_subset fun j s hs ↦
    ⟨lt_of_le_of_lt (ht_sub j (left_mem_Icc.2 (ht_mono j).le)).1 hs.1,
      hs.2.trans (ht_sub j (right_mem_Icc.2 (ht_mono j).le)).2⟩) fun s hs ↦ ?_⟩
  let P := Finset.univ.filter fun j : Fin K ↦ s ≤ t (j.1 + 1)
  have hK_mem : (⟨K - 1, Nat.sub_lt hK_pos one_pos⟩ : Fin K) ∈ P := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have htK : t ((K - 1) + 1) = b := by
      rw [Nat.sub_add_cancel hK_pos]; dsimp [t]; rw [hKstep]; ring
    exact htK ▸ hs.2
  let j := P.min' ⟨_, hK_mem⟩
  refine mem_iUnion.2 ⟨j, ?_, (Finset.mem_filter.1 (Finset.min'_mem P ⟨_, hK_mem⟩)).2⟩
  rcases eq_or_ne j.1 0 with hj0 | hj0
  · rw [show t j.1 = a by simp [t, hj0]]; exact hs.1
  · let j' : Fin K := ⟨j.1 - 1, Nat.lt_of_lt_of_le (Nat.pred_lt hj0) j.isLt.le⟩
    have hlt := lt_of_not_ge fun hle ↦ (Finset.min'_le P j'
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hle⟩)).not_gt (Nat.pred_lt hj0)
    rwa [show j'.1 + 1 = j.1 from Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)] at hlt

end TonelliHelpers

section TonelliCompactness

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M]

private lemma integral_ftc_sub_const {γ : ℝ → M} {c d τ B₀ : ℝ}
    (hcd : c ≤ d) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) {ψ : M → ℝ} (hψ : Continuous ψ)
    (hγ_ac : AbsolutelyContinuousOnInterval γ c d) :
    let dφ : (x : M) → (TangentSpace I x →L[ℝ] ℝ) := fun x ↦ mfderiv I 𝓘(ℝ) φ x
    ∫ s in c..d, (dφ (γ s) (curveVelocity I γ s) - τ * ψ (γ s) + τ * B₀) =
      φ (γ d) - φ (γ c) - τ * (∫ s in c..d, ψ (γ s)) + τ * B₀ * (d - c) := by
  intro dφ
  have hint_df : IntervalIntegrable (fun s ↦ dφ (γ s) (curveVelocity I γ s)) volume c d :=
    hγ_ac.intervalIntegrable_mfderiv_curveVelocity (hφ.of_le (by simp))
  have hint_ψ : IntervalIntegrable (fun s ↦ τ * ψ (γ s)) volume c d :=
    (continuous_const.continuousOn.mul (hψ.comp_continuousOn
      (uIcc_of_le hcd ▸ hγ_ac.continuousOn'))).intervalIntegrable_of_Icc hcd
  have hftc : ∫ s in c..d, dφ (γ s) (curveVelocity I γ s) = φ (γ d) - φ (γ c) :=
    hγ_ac.integral_mfderiv_curveVelocity_eq_sub (hφ.of_le (by simp))
  rw [intervalIntegral.integral_add (hint_df.sub hint_ψ) intervalIntegrable_const,
    intervalIntegral.integral_sub hint_df hint_ψ, hftc,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    mul_comm (d - c)]

private lemma equiAC_of_rescaled_action_le
    {L : TangentBundle I M → ℝ} (hL_cont : Continuous L)
    (hL_sup : IsFiberSuperlinearLagrangian I L)
    {a b : ℝ} (hab : a ≤ b) {τ : ℕ → ℝ} {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (hτ_lim : Tendsto τ atTop (𝓝 τ₀)) (hτ_pos : ∀ n, 0 < τ n)
    {γ_n : ℕ → ℝ → M} {C : ℝ}
    (h_ac : ∀ n, AbsolutelyContinuousOnInterval (γ_n n) a b)
    (h_int : ∀ n, IntervalIntegrable
      (fun s ↦ τ n * L (TotalSpace.mk' E (γ_n n s) ((τ n)⁻¹ • curveVelocity I (γ_n n) s)))
      volume a b)
    (h_le : ∀ n, ∫ s in a..b,
      τ n * L (TotalSpace.mk' E (γ_n n s) ((τ n)⁻¹ • curveVelocity I (γ_n n) s)) ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ E_coll ∈ AbsolutelyContinuousOnInterval.disjWithin a b,
        ∑ i ∈ Finset.range E_coll.1, dist (E_coll.2 i).1 (E_coll.2 i).2 < δ →
        ∑ i ∈ Finset.range E_coll.1, dist (γ_n n (E_coll.2 i).1) (γ_n n (E_coll.2 i).2) < ε := by
  obtain ⟨B₀', hB₀'⟩ := hL_sup.exists_lower_bound hL_cont
  let B₀ : ℝ := max 0 (-B₀')
  have hB₀_nonneg : 0 ≤ B₀ := le_max_left _ _
  have hB₀ : ∀ z : TangentBundle I M, 0 ≤ L z + B₀ :=
    fun z ↦ by linarith [hB₀' z, le_max_right (0 : ℝ) (-B₀')]
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
    (hτ_lim.eventually (Icc_mem_nhds (by linarith : τ₀ / 2 < τ₀) (by linarith : τ₀ < 2 * τ₀)))
  let M_act : ℝ := |C| + 2 * τ₀ * B₀ * (b - a) + 1
  have hM_act_pos : 0 < M_act := by
    have := mul_nonneg (by positivity : 0 ≤ 2 * τ₀ * B₀) (sub_nonneg.2 hab); linarith [abs_nonneg C]
  let A : ℝ := max 1 (2 * M_act / ε)
  have hA_pos : 0 < A := lt_of_lt_of_le one_pos (le_max_left _ _)
  obtain ⟨B_A', hB_A'⟩ := hL_sup.exists_bound hL_cont A
  let B_A : ℝ := max 0 B_A'
  have hB_A : ∀ z : TangentBundle I M, A * ‖z.2‖ - B_A ≤ L z :=
    fun z ↦ by linarith [hB_A' z, le_max_right (0 : ℝ) B_A']
  let K_lip : ℝ := 2 * τ₀ * B_A / A
  let δ : ℝ := (ε / 2) / (K_lip + 1)
  refine ⟨δ, by positivity, N₀, fun n hn ⟨m, P⟩ ⟨hmem, hdisj⟩ hsum ↦ ?_⟩
  have hτ_le : τ n ≤ 2 * τ₀ := (hN₀ n hn).2; have hτn : 0 < τ n := hτ_pos n
  let s : ℕ → ℝ := fun i ↦ min (P i).1 (P i).2; let t : ℕ → ℝ := fun i ↦ max (P i).1 (P i).2
  have hst : ∀ i, s i ≤ t i := fun _ ↦ min_le_max
  have hmem_Icc : ∀ i ∈ Finset.range m, s i ∈ Icc a b ∧ t i ∈ Icc a b := fun i hi ↦ by
    have hi' := uIcc_of_le hab ▸ hmem i hi; exact ⟨min_rec' _ hi'.1 hi'.2, max_rec' _ hi'.1 hi'.2⟩
  let g : ℝ → ℝ := fun u ↦
    τ n * (L (TotalSpace.mk' E (γ_n n u) ((τ n)⁻¹ • curveVelocity I (γ_n n) u)) + B₀)
  have hg_int_ab : IntegrableOn g (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
      (by simpa [g, mul_add] using (h_int n).add (intervalIntegrable_const (c := τ n * B₀)))
  have hpiece : ∀ i ∈ Finset.range m, dist (γ_n n (P i).1) (γ_n n (P i).2) ≤
      K_lip * dist (P i).1 (P i).2 + (∫ u in Ioc (s i) (t i), g u) / A := fun i hi ↦ by
    have hsub : uIcc (s i) (t i) ⊆ uIcc a b := by
      rw [uIcc_of_le (hst i), uIcc_of_le hab]
      exact Icc_subset_Icc (hmem_Icc i hi).1.1 (hmem_Icc i hi).2.2
    have hdist_eq : dist (γ_n n (P i).1) (γ_n n (P i).2) = dist (γ_n n (s i)) (γ_n n (t i)) := by
      rcases le_total (P i).1 (P i).2 with hle | hle
      · simp [s, t, min_eq_left hle, max_eq_right hle]
      · rw [dist_comm]; simp [s, t, min_eq_right hle, max_eq_left hle]
    have hvel_le := dist_le_integral_norm_curveVelocity (I := I) (hst i) ((h_ac n).mono hsub)
    have hint_g : IntervalIntegrable (fun u ↦ g u / A) volume (s i) (t i) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hst i)).2 (hg_int_ab.mono_set
        (Ioc_subset_Ioc (hmem_Icc i hi).1.1 (hmem_Icc i hi).2.2))).div_const A
    have hpt : ∀ u, ‖curveVelocity I (γ_n n) u‖ ≤ K_lip + g u / A := fun u ↦ by
      have hL := hB_A (TotalSpace.mk' E (γ_n n u) ((τ n)⁻¹ • curveVelocity I (γ_n n) u))
      dsimp only at hL; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hτn.le)] at hL
      have h1 := mul_le_mul_of_nonneg_left hL hτn.le
      have h2 : τ n * (A * ((τ n)⁻¹ * ‖curveVelocity I (γ_n n) u‖) - B_A) =
          A * ‖curveVelocity I (γ_n n) u‖ - τ n * B_A := by field_simp [hτn.ne']
      have h3 : τ n * B_A ≤ 2 * τ₀ * B_A := by gcongr
      have h4 : A * (K_lip + g u / A) = 2 * τ₀ * B_A + g u := by
        dsimp [K_lip]; field_simp [hA_pos.ne']
      have h5 : τ n * L (TotalSpace.mk' E (γ_n n u) ((τ n)⁻¹ • curveVelocity I (γ_n n) u)) ≤
          g u := by dsimp [g]; linarith [mul_nonneg hτn.le hB₀_nonneg]
      nlinarith
    have hm := intervalIntegral.integral_mono (hst i)
      ((h_ac n).mono hsub).intervalIntegrable_norm_curveVelocity
      (intervalIntegrable_const.add hint_g) hpt
    rw [intervalIntegral.integral_add intervalIntegrable_const hint_g,
      intervalIntegral.integral_const, smul_eq_mul,
      show t i - s i = dist (P i).1 (P i).2 from by rw [Real.dist_eq, max_sub_min_eq_abs'],
      intervalIntegral.integral_div] at hm
    simp_rw [intervalIntegral.integral_of_le (hst i)] at hm hvel_le; rw [hdist_eq]; linarith
  have hsum_g : ∑ i ∈ Finset.range m, ∫ u in Ioc (s i) (t i), g u ≤
      C + 2 * τ₀ * B₀ * (b - a) := by
    have hun := (integral_biUnion_finset (Finset.range m) (fun _ _ ↦ measurableSet_Ioc)
      (fun i hi j hj hij ↦ by simpa only [uIoc, s, t] using hdisj hi hj hij)
      (fun i hi ↦ hg_int_ab.mono_set (Ioc_subset_Ioc (hmem_Icc i hi).1.1 (hmem_Icc i hi).2.2))).symm
    have hmono := setIntegral_mono_set hg_int_ab
      (Eventually.of_forall fun u ↦ mul_nonneg hτn.le (hB₀ _))
      (iUnion₂_subset fun i hi ↦
        Ioc_subset_Ioc (hmem_Icc i hi).1.1 (hmem_Icc i hi).2.2).eventuallySubset
    have hab_eq : ∫ u in Ioc a b, g u = (∫ u in a..b,
        τ n * L (TotalSpace.mk' E (γ_n n u) ((τ n)⁻¹ • curveVelocity I (γ_n n) u))) +
        τ n * B₀ * (b - a) :=
      (intervalIntegral.integral_of_le hab).symm.trans (integral_rescaled_add_const (h_int n))
    have h2 : τ n * B₀ * (b - a) ≤ 2 * τ₀ * B₀ * (b - a) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτ_le hB₀_nonneg) (sub_nonneg.2 hab)
    linarith [h_le n]
  have hsum_le : ∑ i ∈ Finset.range m, dist (γ_n n (P i).1) (γ_n n (P i).2) ≤
      K_lip * (∑ i ∈ Finset.range m, dist (P i).1 (P i).2) +
        (C + 2 * τ₀ * B₀ * (b - a)) / A := by
    refine (Finset.sum_le_sum hpiece).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]; gcongr
  have hterm1 : K_lip * (∑ i ∈ Finset.range m, dist (P i).1 (P i).2) < ε / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hsum.le (by positivity : 0 ≤ K_lip)
    have h2 : K_lip * δ < (K_lip + 1) * δ := by nlinarith [show 0 < δ by positivity]
    have h3 : (K_lip + 1) * δ = ε / 2 := by dsimp [δ]; field_simp [(by positivity : K_lip + 1 ≠ 0)]
    linarith
  have hterm2 : (C + 2 * τ₀ * B₀ * (b - a)) / A < ε / 2 := by
    have hnum : C + 2 * τ₀ * B₀ * (b - a) < M_act := by dsimp [M_act]; linarith [le_abs_self C]
    have hMA : M_act / A ≤ ε / 2 := by
      rw [div_le_iff₀ hA_pos]
      calc M_act = (ε / 2) * (2 * M_act / ε) := by field_simp [hε.ne']
        _ ≤ (ε / 2) * A := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    exact (div_lt_div_of_pos_right hnum hA_pos).trans_le hMA
  linarith

private lemma ac_of_tendstoUniformlyOn_rescaled
    {L : TangentBundle I M → ℝ} (hL_cont : Continuous L)
    (hL_sup : IsFiberSuperlinearLagrangian I L)
    {a b : ℝ} (hab : a ≤ b) {τ : ℕ → ℝ} {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (hτ_lim : Tendsto τ atTop (𝓝 τ₀)) (hτ_pos : ∀ n, 0 < τ n)
    {γ_n : ℕ → ℝ → M} {γ : ℝ → M} {C : ℝ}
    (h_ac : ∀ n, AbsolutelyContinuousOnInterval (γ_n n) a b)
    (h_int : ∀ n, IntervalIntegrable
      (fun s ↦ τ n * L (TotalSpace.mk' E (γ_n n s) ((τ n)⁻¹ • curveVelocity I (γ_n n) s)))
      volume a b)
    (h_le : ∀ n, ∫ s in a..b,
      τ n * L (TotalSpace.mk' E (γ_n n s) ((τ n)⁻¹ • curveVelocity I (γ_n n) s)) ≤ C)
    (hunif : TendstoUniformlyOn γ_n γ atTop (Icc a b)) :
    AbsolutelyContinuousOnInterval γ a b := by
  rw [absolutelyContinuousOnInterval_iff]; intro ε hε
  obtain ⟨δ, hδ, N₀, hN₀⟩ := equiAC_of_rescaled_action_le hL_cont hL_sup hab hτ₀ hτ_lim hτ_pos
    h_ac h_int h_le (ε := ε / 3) (by positivity)
  refine ⟨δ, hδ, fun E_coll hE hsum ↦ ?_⟩
  let η : ℝ := ε / (3 * ((E_coll.1 : ℝ) + 1))
  obtain ⟨N₁, hN₁⟩ :=
    Filter.eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hunif η (by positivity))
  let n : ℕ := max N₀ N₁
  have htri : ∀ i ∈ Finset.range E_coll.1, dist (γ (E_coll.2 i).1) (γ (E_coll.2 i).2) ≤
      dist (γ_n n (E_coll.2 i).1) (γ_n n (E_coll.2 i).2) + 2 * η := fun i hi ↦ by
    have hm := uIcc_of_le hab ▸ hE.1 i hi
    have d1 := hN₁ n (le_max_right _ _) _ hm.1
    have d2 : dist (γ_n n (E_coll.2 i).2) (γ (E_coll.2 i).2) < η :=
      (dist_comm _ _).trans_lt (hN₁ n (le_max_right _ _) _ hm.2)
    linarith [dist_triangle (γ (E_coll.2 i).1) (γ_n n (E_coll.2 i).1) (γ (E_coll.2 i).2),
      dist_triangle (γ_n n (E_coll.2 i).1) (γ_n n (E_coll.2 i).2) (γ (E_coll.2 i).2)]
  have hsum_tri : ∑ i ∈ Finset.range E_coll.1, dist (γ (E_coll.2 i).1) (γ (E_coll.2 i).2) ≤
      (∑ i ∈ Finset.range E_coll.1, dist (γ_n n (E_coll.2 i).1) (γ_n n (E_coll.2 i).2)) +
        2 * (E_coll.1 : ℝ) * η := by
    refine (Finset.sum_le_sum htri).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have h2η : 2 * (E_coll.1 : ℝ) * η < 2 * ε / 3 := by
    rw [show 2 * (E_coll.1 : ℝ) * η = (2 * ε / 3) * ((E_coll.1 : ℝ) / ((E_coll.1 : ℝ) + 1)) from by
      dsimp [η]; field_simp]
    exact (mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).2 (by linarith))
      (by positivity)).trans_eq (mul_one _)
  linarith [hN₀ n (le_max_left _ _) E_coll hE hsum]

private lemma exists_subseq_tendstoUniformlyOn_rescaled
    {L : TangentBundle I M → ℝ} (hL_cont : Continuous L)
    (hL_sup : IsFiberSuperlinearLagrangian I L)
    {a b : ℝ} (hab : a ≤ b) {τ : ℕ → ℝ} {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (hτ_lim : Tendsto τ atTop (𝓝 τ₀)) (hτ_pos : ∀ n, 0 < τ n)
    {γ_n : ℕ → ℝ → M} {C : ℝ}
    (h_ac : ∀ n, AbsolutelyContinuousOnInterval (γ_n n) a b)
    (h_int : ∀ n, IntervalIntegrable
      (fun s ↦ τ n * L (TotalSpace.mk' E (γ_n n s) ((τ n)⁻¹ • curveVelocity I (γ_n n) s)))
      volume a b)
    (h_le : ∀ n, ∫ s in a..b,
      τ n * L (TotalSpace.mk' E (γ_n n s) ((τ n)⁻¹ • curveVelocity I (γ_n n) s)) ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ γ : ℝ → M, AbsolutelyContinuousOnInterval γ a b ∧
      TendstoUniformlyOn (fun k ↦ γ_n (φ k)) γ atTop (Icc a b) := by
  have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.1 isCompact_Icc
  let f : ℕ → BoundedContinuousFunction (Icc a b) M := fun n ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t : Icc a b ↦ γ_n n t,
        continuousOn_iff_continuous_domRestrict.1 (uIcc_of_le hab ▸ (h_ac n).continuousOn')⟩
  have hequi : Equicontinuous (fun n (t : Icc a b) ↦ f n t) := by
    refine UniformEquicontinuous.equicontinuous (Metric.uniformEquicontinuous_iff.2 fun ε hε ↦ ?_)
    obtain ⟨δ, hδ, N₁, hN₁⟩ := equiAC_of_rescaled_action_le hL_cont hL_sup hab hτ₀ hτ_lim hτ_pos
      h_ac h_int h_le hε
    have hcont : ∀ n : Fin N₁, ∃ δn > 0, ∀ s t : Icc a b, dist s t < δn →
        dist (f n s) (f n t) < ε := fun n ↦ Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous (f n).continuous) ε hε
    choose δn hδn_pos hδn using hcont
    let S : Finset ℝ := insert δ (Finset.univ.image fun n : Fin N₁ ↦ δn n)
    let δ' : ℝ := S.min' ⟨δ, Finset.mem_insert_self _ _⟩
    have hδ'_pos : 0 < δ' := (Finset.lt_min'_iff _ _).2 fun x hx ↦ by
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hδ
      · obtain ⟨n, _, rfl⟩ := Finset.mem_image.1 hx; exact hδn_pos n
    refine ⟨δ', hδ'_pos, fun s t hst n ↦ ?_⟩
    by_cases hn : n < N₁
    · exact hδn ⟨n, hn⟩ s t (hst.trans_le (Finset.min'_le _ _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))
    · have hlt : dist s.1 t.1 < δ := hst.trans_le (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
      have hres := hN₁ n (Nat.le_of_not_lt hn) (1, fun _ ↦ (s.1, t.1))
        ⟨fun _ _ ↦ ⟨(uIcc_of_le hab).symm ▸ s.2, (uIcc_of_le hab).symm ▸ t.2⟩, by simp⟩
        (by simpa using hlt)
      have hres' : dist (γ_n n s.1) (γ_n n t.1) < ε := by
        simpa only [Finset.range_one, Finset.sum_singleton] using hres
      exact hres'
  have hequi_range : Equicontinuous (fun g : Set.range f ↦ (g.1 : Icc a b → M)) := by
    rw [show (fun g : Set.range f ↦ (g.1 : Icc a b → M)) =
      (fun n (t : Icc a b) ↦ f n t) ∘ (fun g : Set.range f ↦ g.2.choose) by
      ext g t; exact congrArg (fun h : BoundedContinuousFunction (Icc a b) M ↦ h t)
        g.2.choose_spec.symm]
    exact hequi.comp _
  have hcomp := BoundedContinuousFunction.arzela_ascoli₁ _ isClosed_closure
    (hequi_range.closure' (u := fun g : BoundedContinuousFunction (Icc a b) M ↦ (g : Icc a b → M))
      BoundedContinuousFunction.continuous_coe)
  obtain ⟨g, _, φ, hφ, hlim⟩ := hcomp.tendsto_subseq fun n ↦ subset_closure (mem_range_self n)
  let γ : ℝ → M := fun t ↦ if ht : t ∈ Icc a b then g ⟨t, ht⟩ else g ⟨a, left_mem_Icc.2 hab⟩
  have hunif : TendstoUniformlyOn (fun k ↦ γ_n (φ k)) γ atTop (Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.1
      (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 hlim) ε hε] with k hk t ht
    have hk' : dist (g ⟨t, ht⟩) (γ_n (φ k) t) < ε := hk ⟨t, ht⟩
    simpa only [γ, dite_eq_left ht] using hk'
  exact ⟨φ, hφ, γ, ac_of_tendstoUniformlyOn_rescaled hL_cont hL_sup hab hτ₀
    (hτ_lim.comp hφ.tendsto_atTop) (fun k ↦ hτ_pos (φ k)) (fun k ↦ h_ac (φ k))
    (fun k ↦ h_int (φ k)) (fun k ↦ h_le (φ k)) hunif, hunif⟩

private lemma action_lsc_rescaled
    {L : TangentBundle I M → ℝ} (hL_conv : IsFiberConvexLagrangian I L)
    (hL_cont : Continuous L) (hL_sup : IsFiberSuperlinearLagrangian I L)
    {a b : ℝ} (hab : a ≤ b) {τ : ℕ → ℝ} {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (hτ_lim : Tendsto τ atTop (𝓝 τ₀)) (hτ_pos : ∀ n, 0 < τ n)
    {γ_n : ℕ → ℝ → M} {γ : ℝ → M} {C : ℝ}
    (h_ac : ∀ n, AbsolutelyContinuousOnInterval (γ_n n) a b)
    (h_int : ∀ n, IntervalIntegrable
      (fun s ↦ τ n * L (TotalSpace.mk' E (γ_n n s) ((τ n)⁻¹ • curveVelocity I (γ_n n) s)))
      volume a b)
    (h_le : ∀ n, ∫ s in a..b,
      τ n * L (TotalSpace.mk' E (γ_n n s) ((τ n)⁻¹ • curveVelocity I (γ_n n) s)) ≤ C)
    (hγ_ac : AbsolutelyContinuousOnInterval γ a b)
    (hunif : TendstoUniformlyOn γ_n γ atTop (Icc a b)) :
    IntervalIntegrable
      (fun s ↦ τ₀ * L (TotalSpace.mk' E (γ s) (τ₀⁻¹ • curveVelocity I γ s))) volume a b ∧
    ∫ s in a..b, τ₀ * L (TotalSpace.mk' E (γ s) (τ₀⁻¹ • curveVelocity I γ s)) ≤ C := by
  classical
  rcases hab.eq_or_lt with rfl | hab_lt
  · exact ⟨IntervalIntegrable.refl, by simpa using h_le 0⟩
  let H : TauCeti.CotangentBundle I M → ℝ := fenchelHamiltonian I L
  have hH_cont : Continuous H := continuous_fenchelHamiltonian hL_cont hL_sup
  obtain ⟨B₀', hB₀'⟩ := hL_sup.exists_lower_bound hL_cont
  let B₀ : ℝ := max 0 (-B₀')
  have hB₀_L : ∀ z : TangentBundle I M, 0 ≤ L z + B₀ :=
    fun z ↦ by linarith [hB₀' z, le_max_right (0 : ℝ) (-B₀')]
  have hB₀_H : ∀ x : M, 0 ≤ -H (TotalSpace.mk' (E →L[ℝ] ℝ) x 0) + B₀ := fun x ↦ by
    have hHle : H (TotalSpace.mk' (E →L[ℝ] ℝ) x 0) ≤ B₀ := by
      change fenchelHamiltonian I L (TotalSpace.mk' (E →L[ℝ] ℝ) x 0) ≤ B₀
      rw [fenchelHamiltonian_apply]; refine csSup_le ⟨-L (TotalSpace.mk' E x 0), ⟨0, by simp⟩⟩ ?_
      rintro _ ⟨v, rfl⟩; simp only [zero_apply, zero_sub, neg_le_iff_add_nonneg]
      linarith [hB₀_L (TotalSpace.mk' E x v)]
    linarith
  choose U_cov hU_open hx_mem φ hφ_zero hφ_diff hφ_dense using
    fun x : M ↦ exists_dense_cotangent_smooth (I := I) (M := M) x
  obtain ⟨δ₀, hδ₀_pos, hδ₀_cov⟩ :=
    lebesgue_number_lemma_of_metric isCompact_univ hU_open fun x _ ↦ mem_iUnion.2 ⟨x, hx_mem x⟩
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (uIcc_of_le hab ▸ hγ_ac.continuousOn'))
    δ₀ hδ₀_pos
  obtain ⟨K, hK⟩ := exists_nat_gt ((b - a) / η)
  have hK_pos : 0 < K := by
    by_contra hK0
    rw [Nat.eq_zero_of_not_pos hK0] at hK; linarith [div_pos (sub_pos.2 hab_lt) hη_pos]
  let t : ℕ → ℝ := fun j ↦ a + (j : ℝ) * ((b - a) / K)
  obtain ⟨ht_mono, ht_sub, ht_disj, h_Ioc_eq⟩ := partition_Ioc_props hab_lt hK_pos
  have h_patch : ∀ j : Fin K, ∃ x_j : M, γ '' Icc (t j) (t (j + 1)) ⊆ U_cov x_j := fun j ↦ by
    obtain ⟨x_j, hx_j⟩ := hδ₀_cov (γ (t j)) (mem_univ _)
    refine ⟨x_j, ?_⟩; rintro _ ⟨s, hs, rfl⟩; refine hx_j ?_; rw [Metric.mem_ball, dist_comm]
    refine hη (t j) (ht_sub j (left_mem_Icc.2 (ht_mono j).le)) s (ht_sub j hs) ?_
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hs.1)]
    have hlt_eta : (b - a) / K < η := (div_lt_iff₀ (Nat.cast_pos.2 hK_pos)).2
      ((div_lt_iff₀ hη_pos).1 hK |>.trans_eq (mul_comm _ _))
    have hlen : t (j + 1) - t j = (b - a) / K := by dsimp [t]; push_cast; ring
    linarith [hs.2]
  choose x_patch hx_patch using h_patch
  let dφ_fn : Fin K → ℕ → (x : M) → (TangentSpace I x →L[ℝ] ℝ) :=
    fun j m x ↦ mfderiv I 𝓘(ℝ) (φ (x_patch j) m) x
  let ψ : Fin K → ℕ → M → ℝ := fun j m y ↦ H (TotalSpace.mk' (E →L[ℝ] ℝ) y (dφ_fn j m y))
  have hψ_cont : ∀ j m, Continuous (ψ j m) :=
    fun j m ↦ hH_cont.comp (continuous_mk_mfderiv (hφ_diff (x_patch j) m))
  let h_fn : Fin K → ℕ → ℝ → ℝ :=
    fun j m s ↦ dφ_fn j m (γ s) (curveVelocity I γ s) - τ₀ * ψ j m (γ s) + τ₀ * B₀
  have hh_zero_nonneg : ∀ j s, 0 ≤ h_fn j 0 s := fun j s ↦ by
    have hmf0 : dφ_fn j 0 (γ s) = 0 := by
      dsimp [dφ_fn]; rw [hφ_zero (x_patch j)]; exact mfderiv_const
    have hψ0 : ψ j 0 (γ s) = H (TotalSpace.mk' (E →L[ℝ] ℝ) (γ s) 0) :=
      congrArg (fun d ↦ H (TotalSpace.mk' (E →L[ℝ] ℝ) (γ s) d)) hmf0
    dsimp [h_fn]; rw [hmf0, zero_apply, hψ0]; nlinarith [hB₀_H (γ s)]
  have h_yfa : ∀ {τ' : ℝ} (_ : 0 < τ') {j : Fin K} {m : ℕ} {y : M} {w : TangentSpace I y},
      dφ_fn j m y w - τ' * ψ j m y + τ' * B₀ ≤ τ' * (L (TotalSpace.mk' E y (τ'⁻¹ • w)) + B₀) := by
    intro τ' hτ' j m y w
    have hYF := apply_le_fenchelHamiltonian_add hL_cont hL_sup
      (TotalSpace.mk' (E →L[ℝ] ℝ) y (dφ_fn j m y)) (τ'⁻¹ • w)
    dsimp only at hYF; rw [map_smul, smul_eq_mul] at hYF
    have hmul := mul_le_mul_of_nonneg_left hYF hτ'.le
    have h1 : τ' * (τ'⁻¹ * dφ_fn j m y w) = dφ_fn j m y w := by field_simp [hτ'.ne']
    rw [mul_add, h1] at hmul; dsimp [ψ, H] at hmul ⊢; linarith
  have hh_int : ∀ j m, IntegrableOn (h_fn j m) (Ioc (t j) (t (j + 1))) volume := fun j m ↦ by
    have hsub_u : uIcc (t j) (t (j + 1)) ⊆ uIcc a b := by
      rw [uIcc_of_le (ht_mono j).le, uIcc_of_le hab]; exact ht_sub j
    have hint1 : IntervalIntegrable (fun s ↦ dφ_fn j m (γ s) (curveVelocity I γ s))
        volume (t j) (t (j + 1)) :=
      (hγ_ac.mono hsub_u).intervalIntegrable_mfderiv_curveVelocity
        ((hφ_diff (x_patch j) m).of_le (by simp))
    have hint2 : IntervalIntegrable (fun s ↦ τ₀ * ψ j m (γ s)) volume (t j) (t (j + 1)) :=
      (continuous_const.continuousOn.mul ((hψ_cont j m).comp_continuousOn
        ((uIcc_of_le hab ▸ hγ_ac.continuousOn').mono (ht_sub j)))).intervalIntegrable_of_Icc
        (ht_mono j).le
    exact ((hint1.sub hint2).add intervalIntegrable_const).1
  let h_rep : Fin K → ℕ → ℝ → ℝ := fun j m ↦ (hh_int j m).aestronglyMeasurable.mk (h_fn j m)
  have hh_rep_meas : ∀ j m, Measurable (h_rep j m) :=
    fun j m ↦ (hh_int j m).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hh_rep_ae : ∀ j m, h_fn j m =ᵐ[volume.restrict (Ioc (t j) (t (j + 1)))] h_rep j m :=
    fun j m ↦ (hh_int j m).aestronglyMeasurable.ae_eq_mk
  have hh_rep_int : ∀ j m, IntegrableOn (h_rep j m) (Ioc (t j) (t (j + 1))) volume :=
    fun j m ↦ (hh_int j m).congr_fun_ae (hh_rep_ae j m)
  have h_sup_meas : ∀ (j : Fin K) (N : ℕ), Measurable
      (fun s ↦ Finset.univ.sup' Finset.univ_nonempty (fun m : Fin (N + 1) ↦ h_rep j m s)) := by
    intro j N
    rw [show (fun s ↦ Finset.univ.sup' Finset.univ_nonempty (fun m : Fin (N + 1) ↦ h_rep j m s)) =
        Finset.univ.sup' Finset.univ_nonempty (fun m : Fin (N + 1) ↦ h_rep j m) from
      funext fun s ↦
        (Finset.sup'_apply Finset.univ_nonempty (fun m : Fin (N + 1) ↦ h_rep j m) s).symm]
    exact Finset.measurable_sup' Finset.univ_nonempty (f := fun m : Fin (N + 1) ↦ h_rep j m)
      fun m _ ↦ hh_rep_meas j m
  have hG_int : ∀ (N : ℕ) (j : Fin K), IntegrableOn
      (fun s ↦ Finset.univ.sup' Finset.univ_nonempty (fun m : Fin (N + 1) ↦ h_rep j m s))
      (Ioc (t j) (t (j + 1))) volume := fun N j ↦ by
    refine (integrable_finsetSum (Finset.univ : Finset (Fin (N + 1)))
        fun m _ ↦ (hh_rep_int j m).norm).mono' (h_sup_meas j N).aestronglyMeasurable
      (Eventually.of_forall fun s ↦ ?_)
    obtain ⟨m₀, _, hm₀⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun m : Fin (N + 1) ↦ h_rep j m s)
    rw [hm₀]
    exact Finset.single_le_sum (f := fun m : Fin (N + 1) ↦ ‖h_rep j m s‖)
      (fun m _ ↦ norm_nonneg _) (Finset.mem_univ m₀)
  have h_sum_bound : ∀ (N : ℕ) (S : Fin K → Fin (N + 1) → Finset (ℝ × ℝ)),
      (∀ j m, ∀ p ∈ S j m, p.1 < p.2 ∧ Icc p.1 p.2 ⊆ Ioo (t j) (t (j + 1))) →
      (∀ j m, (S j m : Set (ℝ × ℝ)).PairwiseDisjoint fun p ↦ Icc p.1 p.2) →
      (∀ j m₁ m₂, m₁ ≠ m₂ → ∀ p₁ ∈ S j m₁, ∀ p₂ ∈ S j m₂,
        Disjoint (Icc p₁.1 p₁.2) (Icc p₂.1 p₂.2)) →
      ∑ j : Fin K, ∑ m : Fin (N + 1), ∑ p ∈ S j m, ∫ s in p.1..p.2, h_fn j m s ≤
        C + τ₀ * B₀ * (b - a) := by
    intro N S hS_sub hS_disj_m hS_disj_diff
    have h_n_bound : ∀ n : ℕ, ∑ j : Fin K, ∑ m : Fin (N + 1), ∑ p ∈ S j m,
        (φ (x_patch j) m (γ_n n p.2) - φ (x_patch j) m (γ_n n p.1) -
          τ n * (∫ s in p.1..p.2, ψ j m (γ_n n s)) + τ n * B₀ * (p.2 - p.1)) ≤
        C + τ n * B₀ * (b - a) := fun n ↦ by
      let g_n : ℝ → ℝ := fun s ↦
        τ n * (L (TotalSpace.mk' E (γ_n n s) ((τ n)⁻¹ • curveVelocity I (γ_n n) s)) + B₀)
      have hg_int : IntegrableOn g_n (Ioc a b) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
          (by simpa [g_n, mul_add] using (h_int n).add (intervalIntegrable_const (c := τ n * B₀)))
      have h_piece : ∀ j m, ∀ p ∈ S j m,
          φ (x_patch j) m (γ_n n p.2) - φ (x_patch j) m (γ_n n p.1) -
            τ n * (∫ s in p.1..p.2, ψ j m (γ_n n s)) + τ n * B₀ * (p.2 - p.1) ≤
            ∫ s in Ioc p.1 p.2, g_n s := fun j m p hp ↦ by
        have hp_lt := (hS_sub j m p hp).1
        have hp_Icc : Icc p.1 p.2 ⊆ Icc a b :=
          (hS_sub j m p hp).2.trans (Ioo_subset_Icc_self.trans (ht_sub j))
        have hsub_u : uIcc p.1 p.2 ⊆ uIcc a b := by rwa [uIcc_of_le hp_lt.le, uIcc_of_le hab]
        have hint_df : IntervalIntegrable (fun s ↦ dφ_fn j m (γ_n n s) (curveVelocity I (γ_n n) s))
            volume p.1 p.2 :=
          ((h_ac n).mono hsub_u).intervalIntegrable_mfderiv_curveVelocity
            ((hφ_diff (x_patch j) m).of_le (by simp))
        have hint_ψ : IntervalIntegrable (fun s ↦ τ n * ψ j m (γ_n n s)) volume p.1 p.2 :=
          (continuous_const.continuousOn.mul ((hψ_cont j m).comp_continuousOn
            ((uIcc_of_le hab ▸ (h_ac n).continuousOn').mono hp_Icc))).intervalIntegrable_of_Icc
            hp_lt.le
        have hint_g : IntervalIntegrable g_n volume p.1 p.2 :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hp_lt.le).2 (hg_int.mono_set
            (Ioc_subset_Ioc (hp_Icc (left_mem_Icc.2 hp_lt.le)).1
              (hp_Icc (right_mem_Icc.2 hp_lt.le)).2))
        have hm := intervalIntegral.integral_mono hp_lt.le
          ((hint_df.sub hint_ψ).add intervalIntegrable_const) hint_g fun s ↦ h_yfa (hτ_pos n)
        rw [integral_ftc_sub_const hp_lt.le (hφ_diff (x_patch j) m) (hψ_cont j m)
          ((h_ac n).mono hsub_u)] at hm
        rwa [← intervalIntegral.integral_of_le hp_lt.le]
      let P_idx := (Σ j : Fin K, Fin (N + 1))
      let T_all : Finset (Σ a : P_idx, ℝ × ℝ) := Finset.univ.sigma fun a : P_idx ↦ S a.1 a.2
      have hT_disj : (T_all : Set (Σ a : P_idx, ℝ × ℝ)).PairwiseDisjoint
          fun q ↦ Ioc q.2.1 q.2.2 := by
        rintro ⟨⟨j₁, m₁⟩, p₁⟩ h₁ ⟨⟨j₂, m₂⟩, p₂⟩ h₂ hne
        simp only [T_all, Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, true_and] at h₁ h₂
        refine Disjoint.mono Ioc_subset_Icc_self Ioc_subset_Icc_self ?_
        by_cases hj : j₁ = j₂
        · subst hj; by_cases hm : m₁ = m₂
          · subst hm; exact hS_disj_m j₁ m₁ h₁ h₂ fun h ↦
              hne (congrArg (fun p : ℝ × ℝ ↦ (⟨⟨j₁, m₁⟩, p⟩ : Σ a : P_idx, ℝ × ℝ)) h)
          · exact hS_disj_diff j₁ m₁ m₂ hm p₁ h₁ p₂ h₂
        · exact (ht_disj (mem_univ _) (mem_univ _) hj).mono
            ((hS_sub j₁ m₁ p₁ h₁).2.trans Ioo_subset_Ioc_self)
            ((hS_sub j₂ m₂ p₂ h₂).2.trans Ioo_subset_Ioc_self)
      have hT_sub : (⋃ q ∈ T_all, Ioc q.2.1 q.2.2) ⊆ Ioc a b :=
        iUnion₂_subset fun ⟨⟨j, m⟩, p⟩ hq ↦ by
        simp only [T_all, Finset.mem_sigma, Finset.mem_univ, true_and] at hq
        have hpI := (hS_sub j m p hq).2.trans (Ioo_subset_Icc_self.trans (ht_sub j))
        exact Ioc_subset_Ioc (hpI (left_mem_Icc.2 (hS_sub j m p hq).1.le)).1
          (hpI (right_mem_Icc.2 (hS_sub j m p hq).1.le)).2
      have h_ab_eq : ∫ s in Ioc a b, g_n s = (∫ s in a..b,
          τ n * L (TotalSpace.mk' E (γ_n n s) ((τ n)⁻¹ • curveVelocity I (γ_n n) s))) +
          τ n * B₀ * (b - a) :=
        (intervalIntegral.integral_of_le hab).symm.trans (integral_rescaled_add_const (h_int n))
      calc ∑ j : Fin K, ∑ m : Fin (N + 1), ∑ p ∈ S j m,
              (φ (x_patch j) m (γ_n n p.2) - φ (x_patch j) m (γ_n n p.1) -
                τ n * (∫ s in p.1..p.2, ψ j m (γ_n n s)) + τ n * B₀ * (p.2 - p.1))
          ≤ ∑ q ∈ T_all, ∫ s in Ioc q.2.1 q.2.2, g_n s := by
            refine (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun m _ ↦
              Finset.sum_le_sum fun p hp ↦ h_piece j m p hp).trans_eq ?_
            dsimp [T_all]; rw [Finset.sum_sigma', Finset.sum_sigma']; rfl
        _ = ∫ s in (⋃ q ∈ T_all, Ioc q.2.1 q.2.2), g_n s :=
            (integral_biUnion_finset T_all (fun _ _ ↦ measurableSet_Ioc) hT_disj fun q hq ↦ by
              simp only [T_all, Finset.mem_sigma, Finset.mem_univ, true_and] at hq
              have hpI := (hS_sub q.1.1 q.1.2 q.2 hq).2.trans
                (Ioo_subset_Icc_self.trans (ht_sub q.1.1))
              exact hg_int.mono_set (Ioc_subset_Ioc
                (hpI (left_mem_Icc.2 (hS_sub q.1.1 q.1.2 q.2 hq).1.le)).1
                (hpI (right_mem_Icc.2 (hS_sub q.1.1 q.1.2 q.2 hq).1.le)).2)).symm
        _ ≤ ∫ s in Ioc a b, g_n s :=
            setIntegral_mono_set hg_int (Eventually.of_forall fun _ ↦
              mul_nonneg (hτ_pos n).le (hB₀_L _)) hT_sub.eventuallySubset
        _ ≤ C + τ n * B₀ * (b - a) := by rw [h_ab_eq]; linarith [h_le n]
    have h_lim_lhs : Tendsto (fun n ↦
        ∑ j : Fin K, ∑ m : Fin (N + 1), ∑ p ∈ S j m,
          (φ (x_patch j) m (γ_n n p.2) - φ (x_patch j) m (γ_n n p.1) -
            τ n * (∫ s in p.1..p.2, ψ j m (γ_n n s)) + τ n * B₀ * (p.2 - p.1)))
        atTop (𝓝 (∑ j : Fin K, ∑ m : Fin (N + 1), ∑ p ∈ S j m, ∫ s in p.1..p.2, h_fn j m s)) := by
      refine tendsto_finsetSum _ fun j _ ↦ tendsto_finsetSum _ fun m _ ↦
        tendsto_finsetSum _ fun p hp ↦ ?_
      have hp_lt := (hS_sub j m p hp).1
      have hp_Icc : Icc p.1 p.2 ⊆ Icc a b :=
        (hS_sub j m p hp).2.trans (Ioo_subset_Icc_self.trans (ht_sub j))
      have hsub_u : uIcc p.1 p.2 ⊆ uIcc a b := by rwa [uIcc_of_le hp_lt.le, uIcc_of_le hab]
      have h_int_lim : Tendsto (fun n ↦ ∫ s in p.1..p.2, ψ j m (γ_n n s)) atTop
          (𝓝 (∫ s in p.1..p.2, ψ j m (γ s))) := by
        obtain ⟨y₀, _, hy₀⟩ := (isCompact_univ (X := M)).exists_isMaxOn
          ⟨γ a, mem_univ _⟩ (hψ_cont j m).abs.continuousOn
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (fun _ ↦ |ψ j m y₀|) (Eventually.of_forall fun n ↦ by
            rw [uIoc_of_le hp_lt.le]
            exact ((hψ_cont j m).comp_continuousOn ((uIcc_of_le hab ▸ (h_ac n).continuousOn').mono
              hp_Icc)).aestronglyMeasurable measurableSet_Icc |>.mono_measure
              (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
          (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ _ ↦ by
            rw [Real.norm_eq_abs]; exact hy₀ (mem_univ _))
          intervalIntegrable_const ?_
        filter_upwards with s hs
        exact ((hψ_cont j m).continuousAt.tendsto).comp (hunif.tendsto_at
          (hp_Icc ((uIcc_of_le hp_lt.le).subset (uIoc_subset_uIcc (uIoc_of_le hp_lt.le ▸ hs)))))
      rw [show ∫ s in p.1..p.2, h_fn j m s = φ (x_patch j) m (γ p.2) - φ (x_patch j) m (γ p.1) -
          τ₀ * (∫ s in p.1..p.2, ψ j m (γ s)) + τ₀ * B₀ * (p.2 - p.1) from
        integral_ftc_sub_const hp_lt.le (hφ_diff (x_patch j) m) (hψ_cont j m) (hγ_ac.mono hsub_u)]
      exact (((((hφ_diff (x_patch j) m).continuous.continuousAt.tendsto).comp
          (hunif.tendsto_at (hp_Icc (right_mem_Icc.2 hp_lt.le)))).sub
          (((hφ_diff (x_patch j) m).continuous.continuousAt.tendsto).comp
          (hunif.tendsto_at (hp_Icc (left_mem_Icc.2 hp_lt.le))))).sub
          (hτ_lim.mul h_int_lim)).add ((hτ_lim.mul tendsto_const_nhds).mul tendsto_const_nhds)
    exact le_of_tendsto_of_tendsto' h_lim_lhs
      (tendsto_const_nhds.add ((hτ_lim.mul tendsto_const_nhds).mul tendsto_const_nhds)) h_n_bound
  have hG_bound : ∀ N : ℕ, ∑ j : Fin K, ∫ s in Ioc (t j) (t (j + 1)),
      Finset.univ.sup' Finset.univ_nonempty (fun m : Fin (N + 1) ↦ h_rep j m s) ≤
      C + τ₀ * B₀ * (b - a) := fun N ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let G : Fin K → ℝ → ℝ := fun j s ↦
      Finset.univ.sup' Finset.univ_nonempty (fun m : Fin (N + 1) ↦ h_rep j m s)
    let E_part : Fin K → Fin (N + 1) → Set ℝ := fun j m ↦
      Ioo (t j) (t (j + 1)) ∩ ((⋂ k ∈ Finset.univ.filter (· < m), {s | h_rep j k s < G j s}) ∩
        {s | h_rep j m s = G j s})
    have hE_meas : ∀ j m, MeasurableSet (E_part j m) := fun j m ↦
      measurableSet_Ioo.inter ((Finset.measurableSet_biInter (Finset.univ.filter (· < m)) fun k _ ↦
        measurableSet_lt (hh_rep_meas j k) (h_sup_meas j N)).inter
        (measurableSet_eq_fun (hh_rep_meas j m) (h_sup_meas j N)))
    have hE_disj : ∀ j : Fin K, (univ : Set (Fin (N + 1))).PairwiseDisjoint (E_part j) := by
      intro j m₁ _ m₂ _ hne; change Disjoint (E_part j m₁) (E_part j m₂)
      rw [disjoint_left]; intro s hs₁ hs₂
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact (mem_iInter₂.1 hs₂.2.1 m₁ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩)).ne hs₁.2.2
      · exact (mem_iInter₂.1 hs₁.2.1 m₂ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩)).ne hs₂.2.2
    have hE_cov : ∀ j : Fin K, (⋃ m : Fin (N + 1), E_part j m) = Ioo (t j) (t (j + 1)) := fun j ↦ by
      refine Subset.antisymm (iUnion_subset fun _ _ hs ↦ hs.1) fun s hs ↦ ?_
      obtain ⟨m₀, _, hm₀⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun m : Fin (N + 1) ↦ h_rep j m s)
      let S_att := Finset.univ.filter fun m : Fin (N + 1) ↦ h_rep j m s = G j s
      have hS_ne : S_att.Nonempty := ⟨m₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hm₀.symm⟩⟩
      refine mem_iUnion.2 ⟨S_att.min' hS_ne, hs, mem_iInter₂.2 fun k hk ↦ ?_,
        (Finset.mem_filter.1 (S_att.min'_mem hS_ne)).2⟩
      exact lt_of_le_of_ne (Finset.le_sup' (fun m : Fin (N + 1) ↦ h_rep j m s) (Finset.mem_univ k))
        fun heq ↦ (S_att.min'_le k (Finset.mem_filter.2 ⟨Finset.mem_univ _, heq⟩)).not_gt
          (Finset.mem_filter.1 hk).2
    choose S hS_sub hS_disj_m hS_disj_diff hS_ge using fun j : Fin K ↦
      exists_pairwiseDisjoint_interval_approx (fun m ↦ h_rep j m)
        (fun m ↦ hh_rep_int j m) (E_part j) (hE_meas j) (fun _ _ hs ↦ hs.1) (hE_disj j)
        (ε := ε / K) (by positivity)
    have h_G_split : ∀ j : Fin K, ∫ s in Ioc (t j) (t (j + 1)), G j s =
        ∑ m : Fin (N + 1), ∫ s in E_part j m, h_rep j m s := fun j ↦ by
      rw [integral_Ioc_eq_integral_Ioo, ← hE_cov j,
        integral_iUnion (hE_meas j) (fun m₁ m₂ hne ↦ hE_disj j (mem_univ _) (mem_univ _) hne)
          ((hG_int N j).mono_set (hE_cov j ▸ Ioo_subset_Ioc_self))]
      exact (tsum_fintype _).trans (Finset.sum_congr rfl fun m _ ↦
        setIntegral_congr_fun (hE_meas j m) fun s hs ↦ hs.2.2.symm)
    have h_each : ∀ j : Fin K, (∫ s in Ioc (t j) (t (j + 1)), G j s) - ε / K ≤
        ∑ m : Fin (N + 1), ∑ p ∈ S j m, ∫ s in p.1..p.2, h_fn j m s := fun j ↦ by
      rw [h_G_split j, show (∑ m : Fin (N + 1), ∫ s in E_part j m, h_rep j m s) - ε / K =
        ∑ m : Fin (N + 1), ((∫ s in E_part j m, h_rep j m s) - ε / K / (N + 1)) from by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ (by positivity)]]
      refine (Finset.sum_le_sum fun m _ ↦ hS_ge j m).trans_eq (Finset.sum_congr rfl fun m _ ↦
        Finset.sum_congr rfl fun p hp ↦ ?_)
      rw [intervalIntegral.integral_of_le (hS_sub j m p hp).1.le,
        intervalIntegral.integral_of_le (hS_sub j m p hp).1.le]
      exact integral_congr_ae ((hh_rep_ae j m).symm.filter_mono (ae_mono (Measure.restrict_mono
        (Ioc_subset_Icc_self.trans ((hS_sub j m p hp).2.trans Ioo_subset_Ioc_self)) le_rfl)))
    have h_sum_ge : (∑ j : Fin K, ∫ s in Ioc (t j) (t (j + 1)), G j s) - ε ≤
        ∑ j : Fin K, ∑ m : Fin (N + 1), ∑ p ∈ S j m, ∫ s in p.1..p.2, h_fn j m s := by
      rw [show (∑ j : Fin K, ∫ s in Ioc (t j) (t (j + 1)), G j s) - ε =
        ∑ j : Fin K, ((∫ s in Ioc (t j) (t (j + 1)), G j s) - ε / K) from by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hK_pos.ne')]]
      exact Finset.sum_le_sum fun j _ ↦ h_each j
    linarith [h_sum_bound N S hS_sub hS_disj_m hS_disj_diff]
  let g_lim : ℝ → ℝ :=
    fun s ↦ τ₀ * (L (TotalSpace.mk' E (γ s) (τ₀⁻¹ • curveVelocity I γ s)) + B₀)
  have hg_nonneg : ∀ s, 0 ≤ g_lim s := fun s ↦ mul_nonneg hτ₀.le (hB₀_L _)
  have hg_asm : AEStronglyMeasurable g_lim (volume.restrict (Ioc a b)) := by
    have hL' : Continuous
        (fun z : TangentBundle I M ↦ τ₀ * (L (TotalSpace.mk' E z.1 (τ₀⁻¹ • z.2)) + B₀)) :=
      continuous_const.mul
        ((hL_cont.comp (continuous_totalSpace_smul (I := I) (M := M) τ₀⁻¹)).add continuous_const)
    have heq : g_lim = fun s ↦ τ₀ * (L (TotalSpace.mk' E (curveVelocityLift I γ s).1
        (τ₀⁻¹ • (curveVelocityLift I γ s).2)) + B₀) := by
      ext s; dsimp only [g_lim]; rw [curveVelocityLift_proj, curveVelocityLift_snd]
    rw [heq]
    exact hL'.comp_aestronglyMeasurable
      (by simpa only [uIoc_of_le hab] using hγ_ac.aestronglyMeasurable_curveVelocityLift (I := I))
  have h_ae_sup : ∀ j : Fin K, ∀ᵐ s ∂(volume.restrict (Ioc (t j) (t (j + 1)))),
      (⨆ N : ℕ, ENNReal.ofReal
        (Finset.univ.sup' Finset.univ_nonempty (fun m : Fin (N + 1) ↦ h_rep j m s))) =
        ENNReal.ofReal (g_lim s) := fun j ↦ by
    have hae_diff : ∀ᵐ s ∂(volume.restrict (Ioc (t j) (t (j + 1)))),
        MDifferentiableAt 𝓘(ℝ, ℝ) I γ s := by
      have hsub_u : uIcc (t j) (t (j + 1)) ⊆ uIcc a b := by
        rw [uIcc_of_le (ht_mono j).le, uIcc_of_le hab]; exact ht_sub j
      simpa only [uIoc_of_le (ht_mono j).le] using (hγ_ac.mono hsub_u).ae_mdifferentiableAt
    filter_upwards [hae_diff, ae_all_iff.2 fun m ↦ (hh_rep_ae j m).symm,
      ae_restrict_mem measurableSet_Ioc] with s _ hs_rep hs_Ioc
    have hγs_U := hx_patch j (mem_image_of_mem γ (Ioc_subset_Icc_self hs_Ioc))
    have hle_all : ∀ N : ℕ,
        Finset.univ.sup' Finset.univ_nonempty (fun m : Fin (N + 1) ↦ h_rep j m s) ≤ g_lim s :=
      fun N ↦ Finset.sup'_le _ _ fun m _ ↦ by
        rw [hs_rep m]
        have hm' := h_yfa hτ₀ (j := j) (m := m) (y := γ s) (w := curveVelocity I γ s)
        dsimp [h_fn, g_lim]; linarith
    refine le_antisymm (iSup_le fun N ↦ ENNReal.ofReal_le_ofReal (hle_all N))
      (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
    let x := γ s; let v : TangentSpace I x := τ₀⁻¹ • curveVelocity I γ s
    have hFM := fenchelLagrangianBundle_fenchelHamiltonian_apply hL_conv hL_cont hL_sup
      (TotalSpace.mk' E x v)
    rw [fenchelLagrangianBundle_apply] at hFM
    have h_bdd : BddAbove (Set.range fun p : TangentSpace I x →L[ℝ] ℝ ↦
        p v - H (TotalSpace.mk' (E →L[ℝ] ℝ) x p)) := ⟨L (TotalSpace.mk' E x v), by
      rintro _ ⟨p, rfl⟩
      linarith [apply_le_fenchelHamiltonian_add hL_cont hL_sup (TotalSpace.mk' (E →L[ℝ] ℝ) x p) v]⟩
    have h_lt : L (TotalSpace.mk' E x v) - (ε : ℝ) / (2 * τ₀) <
        sSup (Set.range fun p : TangentSpace I x →L[ℝ] ℝ ↦
          p v - H (TotalSpace.mk' (E →L[ℝ] ℝ) x p)) := by
      rw [hFM]; linarith [show 0 < (ε : ℝ) / (2 * τ₀) by positivity]
    obtain ⟨_, ⟨ζ, rfl⟩, hζ⟩ := (lt_csSup_iff h_bdd ⟨_, ⟨0, rfl⟩⟩).1 h_lt
    have hcont_p : Continuous (fun p : TangentSpace I x →L[ℝ] ℝ ↦
        p v - H (TotalSpace.mk' (E →L[ℝ] ℝ) x p)) :=
      (ContinuousLinearMap.apply ℝ ℝ v).continuous.sub
        (hH_cont.comp (FiberBundle.totalSpaceMk_isEmbedding (E →L[ℝ] ℝ)
          (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x).continuous)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1 hcont_p.continuousAt
      ((ε : ℝ) / (2 * τ₀)) (by positivity)
    obtain ⟨m, hm⟩ := hφ_dense (x_patch j) (γ s) hγs_U ζ δ hδ_pos
    let dφ' : TangentSpace I x →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) (φ (x_patch j) m) x
    have hm_bound : L (TotalSpace.mk' E x v) - (ε : ℝ) / τ₀ <
        dφ' v - H (TotalSpace.mk' (E →L[ℝ] ℝ) x dφ') := by
      have hsub := (abs_lt.1 (Real.dist_eq _ _ ▸ hδ (by simpa [dist_eq_norm] using hm))).1
      linarith [show (ε : ℝ) / τ₀ = (ε : ℝ) / (2 * τ₀) + (ε : ℝ) / (2 * τ₀) by ring]
    have hm_mul := mul_lt_mul_of_pos_left hm_bound hτ₀
    have h1 : τ₀ * dφ' v = dφ' (curveVelocity I γ s) := by
      change τ₀ * dφ' (τ₀⁻¹ • curveVelocity I γ s) = _
      rw [map_smul, smul_eq_mul]; field_simp [hτ₀.ne']
    have h_fn_gt : g_lim s - ε < h_rep j m s := by
      rw [hs_rep m]
      have h2 : τ₀ * (L (TotalSpace.mk' E x v) - (ε : ℝ) / τ₀) =
          τ₀ * L (TotalSpace.mk' E x v) - ε := by field_simp [hτ₀.ne']
      rw [h2, mul_sub, h1] at hm_mul
      have hg_eq : g_lim s = τ₀ * L (TotalSpace.mk' E x v) + τ₀ * B₀ := by dsimp [g_lim, x, v]; ring
      dsimp [h_fn, ψ]; linarith
    have h_sup_ge : ENNReal.ofReal (g_lim s - ε) ≤ ⨆ N : ℕ, ENNReal.ofReal
        (Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (N + 1) ↦ h_rep j k s)) :=
      le_iSup_of_le m (ENNReal.ofReal_le_ofReal (h_fn_gt.le.trans
        (Finset.le_sup' (fun k : Fin (m + 1) ↦ h_rep j k s) (Finset.mem_univ (Fin.last m)))))
    calc ENNReal.ofReal (g_lim s)
        ≤ ENNReal.ofReal (g_lim s - ε + ε) := ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ ENNReal.ofReal (g_lim s - ε) + ENNReal.ofReal ε := ENNReal.ofReal_add_le
      _ ≤ (⨆ N : ℕ, ENNReal.ofReal
            (Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (N + 1) ↦ h_rep j k s))) +
          ↑ε := by simpa [ENNReal.ofReal_coe_nnreal] using add_le_add_right h_sup_ge (↑ε : ℝ≥0∞)
  have h_lint_sum : ∑ j : Fin K, ∫⁻ s in Ioc (t j) (t (j + 1)), ENNReal.ofReal (g_lim s) ≤
      ENNReal.ofReal (C + τ₀ * B₀ * (b - a)) := by
    let F : Fin K → ℕ → ℝ≥0∞ := fun j N ↦ ∫⁻ s in Ioc (t j) (t (j + 1)), ENNReal.ofReal
      (Finset.univ.sup' Finset.univ_nonempty (fun m : Fin (N + 1) ↦ h_rep j m s))
    have hF_mono : ∀ j, Monotone (F j) := fun j N₁ N₂ hN ↦ lintegral_mono fun s ↦
      ENNReal.ofReal_le_ofReal (Finset.sup'_le _ _ fun m _ ↦ Finset.le_sup'
        (fun k : Fin (N₂ + 1) ↦ h_rep j k s) (Finset.mem_univ (Fin.castLE (Nat.succ_le_succ hN) m)))
    have h_sup_sum : ∀ s : Finset (Fin K), ∑ j ∈ s, ⨆ N : ℕ, F j N = ⨆ N : ℕ, ∑ j ∈ s, F j N := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        simp_rw [Finset.sum_insert hj]; rw [ih]
        exact ENNReal.iSup_add_iSup_of_monotone (hF_mono j)
          (fun _ _ hN ↦ Finset.sum_le_sum fun i _ ↦ hF_mono i hN)
    have h_piece_eq : ∀ j : Fin K,
        ∫⁻ s in Ioc (t j) (t (j + 1)), ENNReal.ofReal (g_lim s) = ⨆ N : ℕ, F j N := fun j ↦ by
      rw [← lintegral_congr_ae (h_ae_sup j)]
      exact lintegral_iSup (fun N ↦ (h_sup_meas j N).ennreal_ofReal) fun N₁ N₂ hN s ↦
        ENNReal.ofReal_le_ofReal (Finset.sup'_le _ _ fun m _ ↦ Finset.le_sup'
          (fun k : Fin (N₂ + 1) ↦ h_rep j k s)
          (Finset.mem_univ (Fin.castLE (Nat.succ_le_succ hN) m)))
    simp_rw [h_piece_eq]; rw [h_sup_sum Finset.univ]
    refine iSup_le fun N ↦ ?_
    have hae_nonneg : ∀ j : Fin K, ∀ᵐ s ∂(volume.restrict (Ioc (t j) (t (j + 1)))),
        0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun m : Fin (N + 1) ↦ h_rep j m s) := fun j ↦ by
      filter_upwards [hh_rep_ae j 0] with s hs
      exact (hs ▸ hh_zero_nonneg j s).trans
        (Finset.le_sup' (fun m : Fin (N + 1) ↦ h_rep j m s) (Finset.mem_univ 0))
    have hF_eq : ∀ j : Fin K, F j N = ENNReal.ofReal (∫ s in Ioc (t j) (t (j + 1)),
        Finset.univ.sup' Finset.univ_nonempty (fun m : Fin (N + 1) ↦ h_rep j m s)) := fun j ↦
      (ofReal_integral_eq_lintegral_ofReal (hG_int N j) (hae_nonneg j)).symm
    simp_rw [hF_eq]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ integral_nonneg_of_ae (hae_nonneg j)]
    exact ENNReal.ofReal_le_ofReal (hG_bound N)
  have h_lint_ab : ∫⁻ s in Ioc a b, ENNReal.ofReal (g_lim s) ≤
      ENNReal.ofReal (C + τ₀ * B₀ * (b - a)) := by
    have hun : (⋃ j ∈ (Finset.univ : Finset (Fin K)), Ioc (t j) (t (j + 1))) = Ioc a b := by
      simpa [t] using h_Ioc_eq
    rw [← hun, lintegral_biUnion_finset (by simpa [t] using ht_disj) (fun _ _ ↦ measurableSet_Ioc)]
    exact h_lint_sum
  have hg_int : IntegrableOn g_lim (Ioc a b) volume := ⟨hg_asm, by
    rw [HasFiniteIntegral]; simp_rw [Real.eNorm_of_nonneg (hg_nonneg _)]
    exact h_lint_ab.trans_lt ENNReal.ofReal_lt_top⟩
  have hC_nonneg : 0 ≤ C + τ₀ * B₀ * (b - a) := by
    refine ge_of_tendsto (tendsto_const_nhds.add ((hτ_lim.mul tendsto_const_nhds).mul
      tendsto_const_nhds)) (Eventually.of_forall fun n ↦ ?_)
    have hnonneg := intervalIntegral.integral_nonneg (μ := volume) hab fun s _ ↦
      mul_nonneg (hτ_pos n).le
        (hB₀_L (TotalSpace.mk' E (γ_n n s) ((τ n)⁻¹ • curveVelocity I (γ_n n) s)))
    rw [integral_rescaled_add_const (h_int n)] at hnonneg; linarith [h_le n]
  have h_int_le : ∫ s in a..b, g_lim s ≤ C + τ₀ * B₀ * (b - a) := by
    rw [intervalIntegral.integral_of_le hab,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg_nonneg) hg_asm]
    exact ENNReal.toReal_le_of_le_ofReal hC_nonneg h_lint_ab
  have hg_sub_int : IntervalIntegrable
      (fun s ↦ τ₀ * L (TotalSpace.mk' E (γ s) (τ₀⁻¹ • curveVelocity I γ s))) volume a b := by
    simpa [g_lim, mul_add] using ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hg_int).sub
      (intervalIntegrable_const (c := τ₀ * B₀))
  refine ⟨hg_sub_int, ?_⟩
  have heq : ∫ s in a..b, g_lim s =
      (∫ s in a..b, τ₀ * L (TotalSpace.mk' E (γ s) (τ₀⁻¹ • curveVelocity I γ s))) +
        τ₀ * B₀ * (b - a) :=
    integral_rescaled_add_const (B₀ := B₀) hg_sub_int
  linarith

/-- **Tonelli compactness** on a compact smooth Riemannian manifold: every sequence of
action-admissible curves on `[a, b]` (`a ≤ b`) with uniformly bounded `C⁰` fiberwise-superlinear
Lagrangian action admits a subsequence converging uniformly on `[a, b]` to an absolutely
continuous curve. -/
theorem exists_tendstoUniformlyOn_of_curveAction_le
    {L : TangentBundle I M → ℝ} (hL_cont : Continuous L)
    (hL_sup : IsFiberSuperlinearLagrangian I L)
    {a b : ℝ} (hab : a ≤ b) {γ_n : ℕ → ℝ → M} {C : ℝ}
    (h_adm : ∀ n, IsActionAdmissibleOn I L (γ_n n) a b)
    (h_le : ∀ n, curveAction I L (γ_n n) a b ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ γ : ℝ → M, AbsolutelyContinuousOnInterval γ a b ∧
      TendstoUniformlyOn (fun k ↦ γ_n (φ k)) γ atTop (Icc a b) :=
  exists_subseq_tendstoUniformlyOn_rescaled hL_cont hL_sup hab one_pos tendsto_const_nhds
    (fun _ ↦ one_pos) (fun n ↦ (h_adm n).1)
    (fun n ↦ by simpa [curveVelocityLift_apply] using (h_adm n).2)
    (fun n ↦ by simpa [curveAction_apply, curveVelocityLift_apply] using h_le n)

/-- **Tonelli lower semicontinuity** for pure-`C⁰` fiberwise convex superlinear Lagrangians on
compact smooth Riemannian manifolds: if `γ_n → γ` uniformly on `[a, b]` (`a ≤ b`) with
`IsActionAdmissibleOn I L (γ_n n) a b` and `curveAction I L (γ_n n) a b ≤ C` for all `n`, then the
limit curve `γ` is action-admissible on `[a, b]` and satisfies `curveAction I L γ a b ≤ C`. -/
theorem isActionAdmissibleOn_and_curveAction_le_of_tendstoUniformlyOn
    {L : TangentBundle I M → ℝ} (hL_conv : IsFiberConvexLagrangian I L)
    (hL_cont : Continuous L) (hL_sup : IsFiberSuperlinearLagrangian I L)
    {a b : ℝ} (hab : a ≤ b) {γ_n : ℕ → ℝ → M} {γ : ℝ → M} {C : ℝ}
    (h_adm : ∀ n, IsActionAdmissibleOn I L (γ_n n) a b)
    (h_le : ∀ n, curveAction I L (γ_n n) a b ≤ C)
    (hunif : TendstoUniformlyOn γ_n γ atTop (Icc a b)) :
    IsActionAdmissibleOn I L γ a b ∧ curveAction I L γ a b ≤ C := by
  have hγ_ac : AbsolutelyContinuousOnInterval γ a b :=
    ac_of_tendstoUniformlyOn_rescaled hL_cont hL_sup hab one_pos tendsto_const_nhds
      (fun _ ↦ one_pos) (fun n ↦ (h_adm n).1)
      (fun n ↦ by simpa [curveVelocityLift_apply] using (h_adm n).2)
      (fun n ↦ by simpa [curveAction_apply, curveVelocityLift_apply] using h_le n) hunif
  obtain ⟨h_int, h_act⟩ := action_lsc_rescaled hL_conv hL_cont hL_sup hab one_pos
    tendsto_const_nhds (fun _ ↦ one_pos) (fun n ↦ (h_adm n).1)
    (fun n ↦ by simpa [curveVelocityLift_apply] using (h_adm n).2)
    (fun n ↦ by simpa [curveAction_apply, curveVelocityLift_apply] using h_le n) hγ_ac hunif
  refine ⟨⟨hγ_ac, ?_⟩, ?_⟩
  · simpa [curveVelocityLift_apply] using h_int
  · simpa [curveAction_apply, curveVelocityLift_apply] using h_act

end TonelliCompactness

end Dynamics

end
