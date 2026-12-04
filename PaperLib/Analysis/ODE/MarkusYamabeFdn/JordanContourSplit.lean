/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.MarkusYamabeFdn.JordanExitDomain

import PaperLib.Geometry.PlanarCurve.RayCrossing
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.TangentJump
import TauCeti.Analysis.Green.Jordan
import TauCeti.Topology.JordanCurve.Interval

/-!
# Planar Jordan Contour Chord Splitting and Orthogonal Periodic-Orbit Exclusion

This module develops winding-number translation invariance, $C^1$ ODE regularity, non-stationarity
trapping for forward-compact trajectories, exclusion of periodic orbits for planar Hurwitz
orthogonal fields inside Jordan exit domains, and the piecewise-$C^1$ Jordan-sign chord-splitting
lemma under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`):

* `windingNumber_shift` — translation invariance of contour winding numbers
* `contDiff_one_of_hasDerivAt_cont`, `not_bdd_forward_nonneg_of_invariant_no_periodic`
* `rescaled_no_periodicOrbit`, `orthField_no_periodicOrbit_in`
* `jordanSign_chord_split` — orientation-sign preservation when splitting a piecewise-$C^1$
  Jordan loop along an interior chord
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Manifold NNReal

namespace PaperLib.Analysis.ODE.MarkusYamabeFdn.JordanContourSplit

open PaperLib.Analysis.ODE.MarkusYamabeFdn.HurwitzInjectivityBendixson
open PaperLib.Analysis.ODE.MarkusYamabeFdn.HalfReebExclusion
open PaperLib.Analysis.ODE.MarkusYamabeFdn.RescaledFlow
open PaperLib.Analysis.ODE.MarkusYamabeFdn.TransversalMonotonicity
open PaperLib.Analysis.ODE.MarkusYamabeFdn.PlanarBasinEscape
open PaperLib.Analysis.ODE.MarkusYamabeFdn.JordanExitDomain

private lemma intervalIntegrable_logDeriv_pc1 {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ}
    (hab : a ≤ b) (hγ : TauCeti.IsPiecewiseC1On γ a b) (havoid : ∀ t ∈ Icc a b, γ t ≠ z) :
    IntervalIntegrable (fun t ↦ (γ t - z)⁻¹ * deriv γ t) volume a b := by
  have hcont : ContinuousOn (fun t ↦ (γ t - z)⁻¹) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact (hγ.continuousOn.mono (by rw [uIcc_of_le hab]) |>.sub continuousOn_const).inv₀
      fun t ht ↦ sub_ne_zero.mpr (havoid t ht)
  exact hγ.intervalIntegrable_deriv.continuousOn_mul hcont

private lemma exists_add_int_mul_Ico {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    ∃ k : ℤ, x + (k : ℝ) * τ ∈ Ico (0 : ℝ) τ := by
  let k : ℤ := -⌊x / τ⌋
  refine ⟨k, ?_, ?_⟩
  · have h1 := Int.floor_le (x / τ)
    rw [le_div_iff₀ hτ] at h1
    dsimp only [k]; push_cast; linarith
  · have h2 := Int.lt_floor_add_one (x / τ)
    rw [div_lt_iff₀ hτ] at h2
    dsimp only [k]; push_cast; linarith

/-- Translation invariance of complex contour winding numbers along `C¹` arcs. -/
lemma windingNumber_shift {η : ℝ → ℂ} {a b c : ℝ} {z : ℂ} (hab : a ≤ b)
    (hη : ContDiff ℝ 1 η) (havoid : ∀ t ∈ Icc (a + c) (b + c), η t ≠ z) :
    TauCeti.Contour.windingNumber (fun u ↦ η (u + c)) a b z =
      TauCeti.Contour.windingNumber η (a + c) (b + c) z := by
  let ξ : ℝ → ℂ := fun u ↦ η (u + c)
  have hξ_c1 : ContDiff ℝ 1 ξ := hη.comp (contDiff_id.add contDiff_const)
  have hξ_pc1 : TauCeti.IsPiecewiseC1On ξ a b :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn hξ_c1.contDiffOn
  have hη_pc1 : TauCeti.IsPiecewiseC1On η (a + c) (b + c) :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn hη.contDiffOn
  have hav_ξ : ∀ u ∈ Icc a b, ξ u ≠ z := fun u hu ↦
    havoid (u + c) ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hint_ξ := intervalIntegrable_logDeriv_pc1 hab hξ_pc1 hav_ξ
  have hint_η := intervalIntegrable_logDeriv_pc1 (by linarith : a + c ≤ b + c) hη_pc1 havoid
  rw [TauCeti.Contour.windingNumber_eq_integral_of_avoidance hξ_pc1.continuousOn
      (by rwa [uIcc_of_le hab]) hint_ξ,
    TauCeti.Contour.windingNumber_eq_integral_of_avoidance hη_pc1.continuousOn
      (by rw [uIcc_of_le (by linarith)]; exact havoid) hint_η]
  congr 1
  have hderiv : ∀ u : ℝ,
      (ξ u - z)⁻¹ * deriv ξ u = (η (u + c) - z)⁻¹ * deriv η (u + c) := fun u ↦ by
    have hadd : HasDerivAt (fun x : ℝ ↦ x + c) 1 u := (hasDerivAt_id u).add_const c
    have h1 : HasDerivAt (fun x : ℝ ↦ η (x + c)) (deriv η (u + c)) u := by
      simpa [Function.comp_def, Complex.real_smul] using
        (hη.differentiable one_ne_zero (u + c)).hasDerivAt.scomp u hadd
    dsimp only [ξ]; rw [h1.deriv]
  simp_rw [hderiv, intervalIntegral.integral_comp_add_right (fun t ↦ (η t - z)⁻¹ * deriv η t) c]

/-- Any trajectory `η` solving `η'(t) = V (η t)` with continuous vector field `V` is $C^1$. -/
lemma contDiff_one_of_hasDerivAt_cont {V : ℝ × ℝ → ℝ × ℝ} (hV : Continuous V)
    {η : ℝ → ℝ × ℝ} (hη : ∀ t, HasDerivAt η (V (η t)) t) : ContDiff ℝ 1 η :=
  contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hη t).differentiableAt, by
    have hd : deriv η = fun t ↦ V (η t) := funext fun t ↦ (hη t).deriv
    rw [hd]
    exact hV.comp (continuous_iff_continuousAt.mpr fun t ↦ (hη t).continuousAt)⟩

/-- No two-sided orbit of a $C^1$ planar vector field `V` without equilibria or non-constant
periodic orbits in a closed set `S` can stay inside a compact subset `K ⊆ S` for all `t ≥ 0`. -/
lemma not_bdd_forward_nonneg_of_invariant_no_periodic {V : ℝ × ℝ → ℝ × ℝ}
    (hV : ContDiff ℝ 1 V) {S K : Set (ℝ × ℝ)} (hS : IsClosed S) (hK : IsCompact K)
    (hKS : K ⊆ S) (hV_ne : ∀ p ∈ S, V p ≠ 0)
    (hno_per : ¬ ∃ (η : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ Function.Periodic η T ∧
      (¬ ∃ c, ∀ t, η t = c) ∧ (∀ t, η t ∈ S) ∧ ∀ t, HasDerivAt η (V (η t)) t)
    {γ : ℝ → ℝ × ℝ} (hγ : PaperLib.ODE.IsTwoSidedODESol V Set.univ (γ 0) γ)
    (hγK : ∀ t ≥ 0, γ t ∈ K) : False := by
  have hγ_deriv : ∀ t ≥ 0, HasDerivWithinAt γ (V (γ t)) (Ici 0) t := fun t _ ↦
    (hγ.hasDerivAt t).hasDerivWithinAt
  obtain ⟨⟨p, hp⟩, _, _, _, hω_inv⟩ := PaperLib.ODE.omegaLimitSet_isCompact_isConnected_invariant
    hK hV.continuous.continuousOn hγK hγ_deriv
  obtain ⟨η, hη_sol, hη_ω⟩ := hω_inv p hp
  have hωK : _root_.ODE.omegaLimitSet γ ⊆ K := by
    refine Subset.trans ((_root_.ODE.omegaLimitSet_eq_iInter_closure γ).le.trans
      (iInter_subset _ (0 : ℝ))) ?_
    exact hK.isClosed.closure_subset_iff.mpr (image_subset_iff.mpr fun t ht ↦ hγK t ht)
  have hη_S : ∀ t, η t ∈ S := fun t ↦ hKS (hωK (hη_ω t))
  have hη_univ : PaperLib.ODE.IsTwoSidedODESol V Set.univ (η 0) η :=
    ⟨rfl, fun _ ↦ mem_univ _, hη_sol.hasDerivAt⟩
  exact not_bdd_forward_of_invariant_no_periodic hV hS hV_ne hno_per hη_univ hη_S
    (t₀ := 0) hK (fun t _ ↦ hωK (hη_ω t))

/-- The time-rescaled vector field `rescaledField G` of a planar $C^1$ everywhere-Hurwitz field
admits no non-constant periodic orbits on `ℝ²`. -/
lemma rescaled_no_periodicOrbit {G : ℝ × ℝ → ℝ × ℝ} (hG : ContDiff ℝ 1 G)
    (hH : ∀ q, IsHurwitz2 (planarJac G q)) :
    ¬ ∃ (η : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ Function.Periodic η T ∧
      (¬ ∃ c, ∀ t, η t = c) ∧ ∀ t, HasDerivAt η (rescaledField G (η t)) t := by
  rintro ⟨η, T, hT, hper, hnc, hη⟩
  have hV : ContDiff ℝ 1 (rescaledField G) := rescaledField_contDiff hG
  obtain ⟨τ, hτ, hperτ, hinjτ⟩ :=
    PaperLib.Dynamics.PlanarODE.exists_minimalPeriod_of_periodicOrbit
      isOpen_univ hV.contDiffOn (fun _ ↦ mem_univ _) hη hper hT hnc
  let e := _root_.ODE.prodComplexEquiv
  let ηz : ℝ → ℂ := fun t ↦ e (η t)
  have hη_c1 : ContDiff ℝ 1 η := contDiff_one_of_hasDerivAt_cont hV.continuous hη
  have hηz_c1 : ContDiff ℝ 1 ηz := e.contDiff.comp hη_c1
  have hηz_pc1 : TauCeti.IsPiecewiseC1On ηz 0 τ :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn hηz_c1.contDiffOn
  have hcl : ηz 0 = ηz τ := by simpa [ηz] using congrArg e (hperτ 0).symm
  have hinj_z : InjOn ηz (Ico 0 τ) := fun a ha b hb hab ↦ hinjτ ha hb (e.injective hab)
  have hV_ne : ∀ t, rescaledField G (η t) ≠ 0 :=
    PaperLib.Dynamics.PlanarODE.vecField_ne_zero_of_nonconstant_solution
      isOpen_univ hV.contDiffOn (fun _ ↦ mem_univ _) hη hnc
  have hd_mid : HasDerivAt ηz (e (rescaledField G (η (τ / 2)))) (τ / 2) :=
    e.hasFDerivAt.comp_hasDerivAt (τ / 2) (hη (τ / 2))
  have hv_ne : e (rescaledField G (η (τ / 2))) ≠ 0 := fun h0 ↦
    hV_ne (τ / 2) (e.injective (by simpa using h0))
  obtain ⟨hj_pm, -⟩ := jordanSign_pm_one_and_side_of_hasDerivAt hτ hηz_pc1 hcl hinj_z
    ⟨half_pos hτ, half_lt_self hτ⟩ hd_mid hv_ne
  have hflux := flux_green_div_lt_zero hG hH 0 hτ hηz_pc1 hcl hinj_z hj_pm
  dsimp only at hflux
  have hint_zero : ∫ t in (0 : ℝ)..τ,
      ((G (0 + _root_.ODE.prodComplexEquiv.symm (ηz t))).1 * (deriv ηz t).im -
        (G (0 + _root_.ODE.prodComplexEquiv.symm (ηz t))).2 * (deriv ηz t).re) = 0 := by
    have hpt : ∀ t : ℝ,
        (G (0 + _root_.ODE.prodComplexEquiv.symm (ηz t))).1 * (deriv ηz t).im -
          (G (0 + _root_.ODE.prodComplexEquiv.symm (ηz t))).2 * (deriv ηz t).re = 0 := fun t ↦ by
      have hd : HasDerivAt ηz (e (rescaledField G (η t))) t :=
        e.hasFDerivAt.comp_hasDerivAt t (hη t)
      have he_id : e.symm (ηz t) = η t := e.symm_apply_apply (η t)
      rw [hd.deriv]
      change (G (0 + e.symm (ηz t))).1 * (e (rescaledField G (η t))).im -
        (G (0 + e.symm (ηz t))).2 * (e (rescaledField G (η t))).re = 0
      rw [zero_add, he_id]
      simp only [e, rescaledField_def, _root_.ODE.prodComplexEquiv_apply, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]
      ring
    simp_rw [hpt, intervalIntegral.integral_zero]
  rw [hint_zero, mul_zero] at hflux
  exact lt_irrefl (0 : ℝ) hflux

/-- The rescaled orthogonal vector field `rescaledField (-G₂, G₁)` of a $C^1$ everywhere-Hurwitz
field admits no non-constant periodic orbit inside the closure of any Jordan domain on which `G`
is nonvanishing. -/
lemma orthField_no_periodicOrbit_in {G : ℝ × ℝ → ℝ × ℝ} (hG : ContDiff ℝ 1 G)
    (hH : ∀ q, IsHurwitz2 (planarJac G q)) {C : ℝ → ℂ}
    (hJC : TauCeti.IsJordanCurve (C '' Icc 0 2))
    (hG_ne : ∀ q, _root_.ODE.prodComplexEquiv q ∈ closure (TauCeti.jordanInside (C '' Icc 0 2)) →
      G q ≠ 0) :
    let F_orth : ℝ × ℝ → ℝ × ℝ := fun q ↦ (-(G q).2, (G q).1)
    let V : ℝ × ℝ → ℝ × ℝ := rescaledField F_orth
    let S : Set (ℝ × ℝ) :=
      _root_.ODE.prodComplexEquiv.symm '' closure (TauCeti.jordanInside (C '' Icc 0 2))
    ¬ ∃ (η : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ Function.Periodic η T ∧
      (¬ ∃ c, ∀ t, η t = c) ∧ (∀ t, η t ∈ S) ∧ ∀ t, HasDerivAt η (V (η t)) t := by
  intro F_orth V S ⟨η, T, hT, hper, hnc, hηS, hη⟩
  have hF_orth : ContDiff ℝ 1 F_orth :=
    (contDiff_snd.comp hG).neg.prodMk (contDiff_fst.comp hG)
  have hV : ContDiff ℝ 1 V := rescaledField_contDiff hF_orth
  obtain ⟨τ, hτ, hperτ, hinjτ⟩ :=
    PaperLib.Dynamics.PlanarODE.exists_minimalPeriod_of_periodicOrbit
      isOpen_univ hV.contDiffOn (fun _ ↦ mem_univ _) hη hper hT hnc
  let e := _root_.ODE.prodComplexEquiv
  let ηz : ℝ → ℂ := fun t ↦ e (η t)
  have hη_c1 : ContDiff ℝ 1 η := contDiff_one_of_hasDerivAt_cont hV.continuous hη
  have hηz_c1 : ContDiff ℝ 1 ηz := e.contDiff.comp hη_c1
  have hηz_pc1 : TauCeti.IsPiecewiseC1On ηz 0 τ :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn hηz_c1.contDiffOn
  have hcl : ηz 0 = ηz τ := by simpa [ηz] using congrArg e (hperτ 0).symm
  have hinj_z : InjOn ηz (Ico 0 τ) := fun a ha b hb hab ↦ hinjτ ha hb (e.injective hab)
  have hη_Gne : ∀ t, G (η t) ≠ 0 := fun t ↦ hG_ne (η t) (by
    obtain ⟨w, hw, hwe⟩ := hηS t
    have he_id : e (e.symm w) = w := e.apply_symm_apply w
    simpa [← hwe, he_id] using hw)
  have hV_ne_η : ∀ t, V (η t) ≠ 0 := fun t h0 ↦ by
    apply hη_Gne t
    have hd_pos : (0 : ℝ) < 1 + (F_orth (η t)).1 ^ 2 + (F_orth (η t)).2 ^ 2 := by positivity
    have hF0 : F_orth (η t) = 0 := by
      have := congrArg ((1 + (F_orth (η t)).1 ^ 2 + (F_orth (η t)).2 ^ 2) • ·) h0
      simpa [V, rescaledField_def, smul_smul, mul_inv_cancel₀ hd_pos.ne'] using this
    ext
    · simpa [F_orth] using congrArg Prod.snd hF0
    · have := congrArg Prod.fst hF0; simp only [F_orth, Prod.fst_zero, neg_eq_zero] at this
      exact this
  have hd_mid : HasDerivAt ηz (e (V (η (τ / 2)))) (τ / 2) :=
    e.hasFDerivAt.comp_hasDerivAt (τ / 2) (hη (τ / 2))
  have hv_ne : e (V (η (τ / 2))) ≠ 0 := fun h0 ↦
    hV_ne_η (τ / 2) (e.injective (by simpa using h0))
  obtain ⟨hj_pm, -⟩ := jordanSign_pm_one_and_side_of_hasDerivAt hτ hηz_pc1 hcl hinj_z
    ⟨half_pos hτ, half_lt_self hτ⟩ hd_mid hv_ne
  have hflux_neg := flux_green_div_lt_zero hG hH 0 hτ hηz_pc1 hcl hinj_z hj_pm
  have hint_pos_fn : ∀ t : ℝ,
      0 < (G (0 + e.symm (ηz t))).1 * (deriv ηz t).im -
        (G (0 + e.symm (ηz t))).2 * (deriv ηz t).re := fun t ↦ by
    have hd : HasDerivAt ηz (e (V (η t))) t := e.hasFDerivAt.comp_hasDerivAt t (hη t)
    have he_id : e.symm (ηz t) = η t := e.symm_apply_apply (η t)
    rw [hd.deriv, zero_add, he_id]
    have hd_pos : (0 : ℝ) < 1 + (F_orth (η t)).1 ^ 2 + (F_orth (η t)).2 ^ 2 := by positivity
    have hsq_pos : 0 < (G (η t)).1 ^ 2 + (G (η t)).2 ^ 2 := by
      by_contra hle; simp only [not_lt] at hle
      have h1 : (G (η t)).1 = 0 := sq_eq_zero_iff.mp
        (by linarith [sq_nonneg (G (η t)).1, sq_nonneg (G (η t)).2])
      have h2 : (G (η t)).2 = 0 := sq_eq_zero_iff.mp
        (by linarith [sq_nonneg (G (η t)).1, sq_nonneg (G (η t)).2])
      exact hη_Gne t (Prod.ext h1 h2)
    have hid : (G (η t)).1 * (e (V (η t))).im - (G (η t)).2 * (e (V (η t))).re =
        (1 + (F_orth (η t)).1 ^ 2 + (F_orth (η t)).2 ^ 2)⁻¹ *
          ((G (η t)).1 ^ 2 + (G (η t)).2 ^ 2) := by
      simp only [e, V, F_orth, rescaledField_def, _root_.ODE.prodComplexEquiv_apply,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [hid]; exact mul_pos (inv_pos.mpr hd_pos) hsq_pos
  have hint_pos : 0 < ∫ t in (0 : ℝ)..τ,
      ((G (0 + e.symm (ηz t))).1 * (deriv ηz t).im -
        (G (0 + e.symm (ηz t))).2 * (deriv ηz t).re) := by
    have hcont_d : Continuous (deriv ηz) := hηz_c1.continuous_deriv le_rfl
    exact intervalIntegral.integral_pos hτ (Continuous.continuousOn (by fun_prop))
      (fun t _ ↦ (hint_pos_fn t).le) ⟨0, left_mem_Icc.mpr hτ.le, hint_pos_fn 0⟩
  have hj_neg : TauCeti.Contour.jordanSign ηz 0 τ = -1 := by
    rcases hj_pm with hj | hj
    · exfalso; simp only [hj, Int.cast_one, one_mul] at hflux_neg; linarith
    · exact hj
  let K_η : Set ℂ := ηz '' Icc 0 τ
  have hJC_η : TauCeti.IsJordanCurve K_η :=
    TauCeti.isJordanCurve_image_Icc hτ (hηz_pc1.continuousOn.mono (by rw [uIcc_of_le hτ.le]))
      hcl hinj_z
  have hK_η_sub : K_η ⊆ closure (TauCeti.jordanInside (C '' Icc 0 2)) := by
    rintro _ ⟨t, _, rfl⟩
    obtain ⟨w, hw, hwe⟩ := hηS t
    have hw' : e (η t) ∈ closure (TauCeti.jordanInside (C '' Icc 0 2)) := by
      rw [← hwe, e.apply_symm_apply]; exact hw
    exact hw'
  have hfill_sub : TauCeti.filledHull K_η ⊆ TauCeti.filledHull (C '' Icc 0 2) := by
    rw [hJC.closure_jordanInside] at hK_η_sub
    exact (TauCeti.filledHull_mono hK_η_sub).trans_eq (TauCeti.filledHull_filledHull _)
  have hG_ne_η : ∀ q, e q ∈ closure (TauCeti.jordanInside K_η) → G q ≠ 0 := fun q hq ↦ by
    apply hG_ne q
    rw [hJC.closure_jordanInside]
    rw [hJC_η.closure_jordanInside] at hq
    exact hfill_sub hq
  obtain ⟨w₀, hw₀⟩ := hJC_η.isConnected_jordanInside.nonempty
  let p₀ : ℝ × ℝ := e.symm w₀
  have hstay : ∀ t ≥ 0, e (rescaledFlow G t p₀) ∈ TauCeti.jordanInside K_η := by
    intro t ht
    by_contra hnot
    let E_set : Set ℝ := {s : ℝ | 0 ≤ s ∧ e (rescaledFlow G s p₀) ∉ TauCeti.jordanInside K_η}
    have hE_ne : E_set.Nonempty := ⟨t, ht, hnot⟩
    let t_ex := sInf E_set
    have ht_ex_nn : 0 ≤ t_ex := le_csInf hE_ne fun s hs ↦ hs.1
    have ht_ex_not : e (rescaledFlow G t_ex p₀) ∉ TauCeti.jordanInside K_η := by
      intro hin
      have hcont_s : Continuous (fun s ↦ e (rescaledFlow G s p₀)) :=
        e.continuous.comp
          ((rescaledFlow_continuous hG).comp (continuous_id.prodMk continuous_const))
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp
        (hJC_η.isOpen_jordanInside.preimage hcont_s) t_ex hin
      obtain ⟨s, hs_mem, _⟩ := exists_lt_of_csInf_lt hE_ne (lt_add_of_pos_right t_ex hδ)
      have hs_ge : t_ex ≤ s := csInf_le ⟨0, fun _ h ↦ h.1⟩ hs_mem
      have hs_ball : s ∈ Metric.ball t_ex δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
      exact hs_mem.2 (hδ_sub hs_ball)
    have ht_ex_pos : 0 < t_ex := by
      rcases eq_or_lt_of_le ht_ex_nn with h0 | hpos
      · exfalso; apply ht_ex_not
        have hsol0 := (rescaledFlow_isTwoSidedODESol hG p₀).1
        simpa [← h0, hsol0, p₀] using hw₀
      · exact hpos
    have hpre_in : ∀ s ∈ Ico 0 t_ex, e (rescaledFlow G s p₀) ∈ TauCeti.jordanInside K_η := by
      intro s hs
      by_contra hs_not
      exact (not_le_of_gt hs.2) (csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hs.1, hs_not⟩)
    have ht_ex_cl : e (rescaledFlow G t_ex p₀) ∈ closure (TauCeti.jordanInside K_η) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hcont_s : ContinuousAt (fun s ↦ e (rescaledFlow G s p₀)) t_ex :=
        (e.continuous.comp ((rescaledFlow_continuous hG).comp
          (continuous_id.prodMk continuous_const))).continuousAt
      obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont_s ε hε
      let s := max 0 (t_ex - δ / 2)
      have hs_in : s ∈ Ico 0 t_ex := ⟨le_max_left _ _, max_lt ht_ex_pos (by linarith)⟩
      have hs_dist : dist s t_ex < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right (0 : ℝ) (t_ex - δ / 2)], by linarith [hs_in.2]⟩
      exact ⟨e (rescaledFlow G s p₀), hpre_in s hs_in,
        by simpa [dist_comm] using hδ_ball hs_dist⟩
    have ht_ex_fr : e (rescaledFlow G t_ex p₀) ∈ K_η := by
      rw [← hJC_η.frontier_jordanInside]
      exact ⟨ht_ex_cl, by rwa [hJC_η.isOpen_jordanInside.interior_eq]⟩
    obtain ⟨s₀, -, he_s₀⟩ := ht_ex_fr
    let η_sh : ℝ → ℝ × ℝ := fun u ↦ η (u + (s₀ - τ / 2))
    let ηz_sh : ℝ → ℂ := fun u ↦ e (η_sh u)
    have hη_sh_per : Function.Periodic η_sh τ := fun u ↦ by
      dsimp only [η_sh]; rw [show u + τ + (s₀ - τ / 2) = u + (s₀ - τ / 2) + τ by ring, hperτ]
    have hη_sh_deriv : ∀ t, HasDerivAt η_sh (V (η_sh t)) t := fun t ↦ by
      have h1 := (hη (t + (s₀ - τ / 2))).scomp t ((hasDerivAt_id t).add_const (s₀ - τ / 2))
      simpa [η_sh, Function.comp_def] using h1
    have hη_sh_c1 : ContDiff ℝ 1 η_sh := contDiff_one_of_hasDerivAt_cont hV.continuous hη_sh_deriv
    have hηz_sh_c1 : ContDiff ℝ 1 ηz_sh := e.contDiff.comp hη_sh_c1
    have hηz_sh_pc1 : TauCeti.IsPiecewiseC1On ηz_sh 0 τ :=
      TauCeti.IsPiecewiseC1On.of_contDiffOn hηz_sh_c1.contDiffOn
    have hcl_sh : ηz_sh 0 = ηz_sh τ := by simpa [ηz_sh] using congrArg e (hη_sh_per 0).symm
    have hinj_sh : InjOn ηz_sh (Ico 0 τ) := by
      intro a ha b hb hab
      have hdiff : η (a + (s₀ - τ / 2)) = η (b + (s₀ - τ / 2)) := e.injective hab
      obtain ⟨ka, hka⟩ := exists_add_int_mul_Ico hτ (a + (s₀ - τ / 2))
      obtain ⟨kb, hkb⟩ := exists_add_int_mul_Ico hτ (b + (s₀ - τ / 2))
      have heq_red : η (a + (s₀ - τ / 2) + ka * τ) = η (b + (s₀ - τ / 2) + kb * τ) := by
        rw [hperτ.int_mul, hperτ.int_mul, hdiff]
      have hab_red := hinjτ hka hkb heq_red
      have h_eq_mod : (a - b) = (kb - ka : ℤ) * τ := by
        have := sub_eq_zero.mpr hab_red
        push_cast; linarith
      have h_abs : |a - b| < τ := abs_sub_lt_iff.mpr ⟨by linarith [ha.2, hb.1],
        by linarith [ha.1, hb.2]⟩
      have hk0 : (kb - ka : ℤ) = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ |((kb - ka : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        have h2 : τ ≤ |(kb - ka : ℤ) * τ| := by
          rw [abs_mul, abs_of_pos hτ]
          exact le_mul_of_one_le_left hτ.le h1
        rw [← h_eq_mod] at h2
        linarith
      rw [hk0, Int.cast_zero, zero_mul] at h_eq_mod
      linarith
    have himg_sh : ηz_sh '' Icc 0 τ = K_η := by
      ext z; constructor
      · rintro ⟨u, -, rfl⟩
        obtain ⟨k, hk⟩ := exists_add_int_mul_Ico hτ (u + (s₀ - τ / 2))
        refine ⟨u + (s₀ - τ / 2) + k * τ, ⟨hk.1, hk.2.le⟩, ?_⟩
        simp only [ηz, ηz_sh, η_sh]
        rw [hperτ.int_mul]
      · rintro ⟨t, -, rfl⟩
        obtain ⟨k, hk⟩ := exists_add_int_mul_Ico hτ (t - (s₀ - τ / 2))
        refine ⟨t - (s₀ - τ / 2) + k * τ, ⟨hk.1, hk.2.le⟩, ?_⟩
        simp only [ηz, ηz_sh, η_sh]
        have : t - (s₀ - τ / 2) + ↑k * τ + (s₀ - τ / 2) = t + ↑k * τ := by ring
        rw [this, hperτ.int_mul]
    have hd_sh_mid : HasDerivAt ηz_sh (e (V (η_sh (τ / 2)))) (τ / 2) :=
      e.hasFDerivAt.comp_hasDerivAt (τ / 2) (hη_sh_deriv (τ / 2))
    have hv_sh_ne : e (V (η_sh (τ / 2))) ≠ 0 := fun h0 ↦
      hV_ne_η (τ / 2 + (s₀ - τ / 2)) (e.injective (by simpa [η_sh] using h0))
    obtain ⟨hj_sh_pm, -⟩ := jordanSign_pm_one_and_side_of_hasDerivAt hτ hηz_sh_pc1 hcl_sh hinj_sh
      ⟨half_pos hτ, half_lt_self hτ⟩ hd_sh_mid hv_sh_ne
    have hflux_sh := flux_green_div_lt_zero hG hH 0 hτ hηz_sh_pc1 hcl_sh hinj_sh hj_sh_pm
    have hint_sh_pos : 0 < ∫ t in (0 : ℝ)..τ,
        ((G (0 + e.symm (ηz_sh t))).1 * (deriv ηz_sh t).im -
          (G (0 + e.symm (ηz_sh t))).2 * (deriv ηz_sh t).re) := by
      have hpos_fn : ∀ t : ℝ,
          0 < (G (0 + e.symm (ηz_sh t))).1 * (deriv ηz_sh t).im -
            (G (0 + e.symm (ηz_sh t))).2 * (deriv ηz_sh t).re := fun t ↦ by
        have hd : HasDerivAt ηz_sh (e (V (η_sh t))) t :=
          e.hasFDerivAt.comp_hasDerivAt t (hη_sh_deriv t)
        have he_id : e.symm (ηz_sh t) = η_sh t := e.symm_apply_apply (η_sh t)
        rw [hd.deriv, zero_add, he_id]
        have hd_pos : (0 : ℝ) < 1 + (F_orth (η_sh t)).1 ^ 2 + (F_orth (η_sh t)).2 ^ 2 := by
          positivity
        have hsq_pos : 0 < (G (η_sh t)).1 ^ 2 + (G (η_sh t)).2 ^ 2 := by
          have hne := hη_Gne (t + (s₀ - τ / 2))
          by_contra hle; simp only [not_lt] at hle
          have h1 : (G (η_sh t)).1 = 0 := sq_eq_zero_iff.mp
            (by linarith [sq_nonneg (G (η_sh t)).1, sq_nonneg (G (η_sh t)).2])
          have h2 : (G (η_sh t)).2 = 0 := sq_eq_zero_iff.mp
            (by linarith [sq_nonneg (G (η_sh t)).1, sq_nonneg (G (η_sh t)).2])
          exact hne (Prod.ext h1 h2)
        have hid : (G (η_sh t)).1 * (e (V (η_sh t))).im -
            (G (η_sh t)).2 * (e (V (η_sh t))).re =
            (1 + (F_orth (η_sh t)).1 ^ 2 + (F_orth (η_sh t)).2 ^ 2)⁻¹ *
              ((G (η_sh t)).1 ^ 2 + (G (η_sh t)).2 ^ 2) := by
          simp only [e, V, F_orth, rescaledField_def, _root_.ODE.prodComplexEquiv_apply,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        rw [hid]; exact mul_pos (inv_pos.mpr hd_pos) hsq_pos
      have hcont_d : Continuous (deriv ηz_sh) := hηz_sh_c1.continuous_deriv le_rfl
      exact intervalIntegral.integral_pos hτ (Continuous.continuousOn (by fun_prop))
        (fun t _ ↦ (hpos_fn t).le) ⟨0, left_mem_Icc.mpr hτ.le, hpos_fn 0⟩
    have hj_sh_neg : TauCeti.Contour.jordanSign ηz_sh 0 τ = -1 := by
      rcases hj_sh_pm with hj | hj
      · exfalso; simp only [hj, Int.cast_one, one_mul] at hflux_sh; linarith
      · exact hj
    let Ψ : ℝ × ℝ → ℂ := fun q ↦ e (rescaledFlow G q.2 (η_sh q.1))
    have hΨ_c1 : ContDiff ℝ 1 Ψ :=
      e.contDiff.comp ((rescaledFlow_contDiff hG).comp
        (contDiff_snd.prodMk (hη_sh_c1.comp contDiff_fst)))
    have hΨ_zero : ∀ u : ℝ, Ψ (u, 0) = ηz_sh u := fun u ↦ by
      simp [Ψ, ηz_sh, (rescaledFlow_isTwoSidedODESol hG (η_sh u)).1]
    have hd_flow : HasDerivAt (fun s ↦ rescaledFlow G s (η_sh (τ / 2)))
        (rescaledField G (η_sh (τ / 2))) 0 := by
      have h0 := (rescaledFlow_isTwoSidedODESol hG (η_sh (τ / 2))).hasDerivAt 0
      have h0_eq : rescaledFlow G 0 (η_sh (τ / 2)) = η_sh (τ / 2) :=
        (rescaledFlow_isTwoSidedODESol hG (η_sh (τ / 2))).1
      rwa [h0_eq] at h0
    have hds : HasDerivAt (fun s ↦ Ψ (τ / 2, s)) (e (rescaledField G (η_sh (τ / 2)))) 0 :=
      e.hasFDerivAt.comp_hasDerivAt 0 hd_flow
    let q_mid := η_sh (τ / 2)
    let d_G := 1 + (G q_mid).1 ^ 2 + (G q_mid).2 ^ 2
    let d_O := 1 + (F_orth q_mid).1 ^ 2 + (F_orth q_mid).2 ^ 2
    let lam₀ := d_O / d_G
    have hd_G_pos : 0 < d_G := by positivity
    have hd_O_pos : 0 < d_O := by positivity
    have hlam₀_pos : 0 < lam₀ := div_pos hd_O_pos hd_G_pos
    have hvec_eq : e (rescaledField G q_mid) =
        lam₀ • ((TauCeti.Contour.jordanSign ηz_sh 0 τ : ℝ) •
          (Complex.I * e (V q_mid))) := by
      rw [hj_sh_neg]
      apply Complex.ext
      · simp only [e, rescaledField_def, V, F_orth, lam₀, _root_.ODE.prodComplexEquiv_apply,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        field_simp [hd_G_pos.ne', hd_O_pos.ne']
        simp only [d_G, d_O, F_orth]; ring
      · simp only [e, rescaledField_def, V, F_orth, lam₀, _root_.ODE.prodComplexEquiv_apply,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.real_smul, Complex.mul_im,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        field_simp [hd_G_pos.ne', hd_O_pos.ne']
        simp only [d_G, d_O, F_orth]; ring
    rw [hvec_eq] at hds
    obtain ⟨δ_loc, hδ_loc, -, h_out⟩ := localInverse_side_of_hasDerivAt hΨ_c1 hτ hηz_sh_pc1 hcl_sh
      hinj_sh ⟨half_pos hτ, half_lt_self hτ⟩ (Eventually.of_forall hΨ_zero) hd_sh_mid hv_sh_ne
      hlam₀_pos hds
    let s_neg := -(min δ_loc t_ex / 2)
    have hs_neg_mem : s_neg ∈ Ioo (-δ_loc) 0 := by
      have hm : 0 < min δ_loc t_ex := lt_min hδ_loc ht_ex_pos
      dsimp only [s_neg]
      exact ⟨by linarith [min_le_left δ_loc t_ex], by linarith⟩
    have h_ts_mem : t_ex + s_neg ∈ Ico 0 t_ex := by
      have hm : 0 < min δ_loc t_ex := lt_min hδ_loc ht_ex_pos
      dsimp only [s_neg]
      exact ⟨by linarith [min_le_right δ_loc t_ex], by linarith⟩
    have hΨ_eq : Ψ (τ / 2, s_neg) = e (rescaledFlow G (t_ex + s_neg) p₀) := by
      have h_mid : η_sh (τ / 2) = rescaledFlow G t_ex p₀ := by
        apply e.injective
        simpa [η_sh, ηz] using he_s₀
      dsimp only [Ψ]
      rw [h_mid, show t_ex + s_neg = s_neg + t_ex by ring, rescaledFlow_add hG s_neg t_ex p₀]
    have h_in := hpre_in (t_ex + s_neg) h_ts_mem
    have h_out' := h_out s_neg hs_neg_mem
    rw [uIcc_of_le hτ.le, himg_sh, hΨ_eq] at h_out'
    exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside K_η) h_in h_out'
  have hno_per_G : ¬ ∃ (μ : ℝ → ℝ × ℝ) (T' : ℝ), 0 < T' ∧ Function.Periodic μ T' ∧
      (¬ ∃ c, ∀ t, μ t = c) ∧
      (∀ t, μ t ∈ e.symm '' closure (TauCeti.jordanInside K_η)) ∧
      ∀ t, HasDerivAt μ (rescaledField G (μ t)) t := by
    rintro ⟨μ, T', hT', hper', hnc', -, hμ'⟩
    exact rescaled_no_periodicOrbit hG hH ⟨μ, T', hT', hper', hnc', hμ'⟩
  have hV_G_ne : ∀ q ∈ e.symm '' closure (TauCeti.jordanInside K_η), rescaledField G q ≠ 0 := by
    rintro q ⟨w, hw, rfl⟩ h0
    apply hG_ne_η (e.symm w) (by simpa using hw)
    have hd_pos : (0 : ℝ) < 1 + (G (e.symm w)).1 ^ 2 + (G (e.symm w)).2 ^ 2 := by positivity
    have := congrArg ((1 + (G (e.symm w)).1 ^ 2 + (G (e.symm w)).2 ^ 2) • ·) h0
    simpa [rescaledField_def, smul_smul, mul_inv_cancel₀ hd_pos.ne'] using this
  have hK_comp : IsCompact (e.symm '' closure (TauCeti.jordanInside K_η)) :=
    (isCompact_iff_isClosed_bounded.mpr
      ⟨isClosed_closure, hJC_η.isBounded_jordanInside.closure⟩).image e.symm.continuous
  have hstay_K : ∀ t ≥ 0, rescaledFlow G t p₀ ∈ e.symm '' closure (TauCeti.jordanInside K_η) :=
    fun t ht ↦ ⟨e (rescaledFlow G t p₀), subset_closure (hstay t ht), by simp⟩
  have hsol_p₀ : PaperLib.ODE.IsTwoSidedODESol (rescaledField G) Set.univ
      (rescaledFlow G 0 p₀) (fun t ↦ rescaledFlow G t p₀) := by
    simpa [(rescaledFlow_isTwoSidedODESol hG p₀).1] using rescaledFlow_isTwoSidedODESol hG p₀
  exact not_bdd_forward_nonneg_of_invariant_no_periodic (rescaledField_contDiff hG)
    hK_comp.isClosed hK_comp Subset.rfl hV_G_ne hno_per_G hsol_p₀ hstay_K

/-- **Jordan-sign chord-splitting lemma**: splitting a simple closed piecewise-$C^1$ curve `C` on
`[0, 2]` (smooth on `[0, 1]` and `[1, 2]`) along an interior simple $C^1$ chord `eγ` from
`C u₀` (`u₀ ∈ (0, 1)`) to `C u_exit` (`u_exit ∈ [1, 2]`) produces a simple closed piecewise-$C^1$
sub-loop `Γ₂` on `[u_exit - 1, u₀ + 2]` with `jordanSign Γ₂ = jordanSign C 0 2`. -/
theorem jordanSign_chord_split
    {C arc_z circ_z eγ : ℝ → ℂ} {u₀ u_exit s_exit : ℝ}
    (hu₀_mem : u₀ ∈ Ioo (0 : ℝ) 1) (hu_exit_mem : u_exit ∈ Icc (1 : ℝ) 2)
    (hs_exit_pos : 0 < s_exit)
    (hC_pc1 : TauCeti.IsPiecewiseC1On C 0 2) (hC_cl : C 0 = C 2) (hC_inj : InjOn C (Ico 0 2))
    (harc_c1 : ContDiff ℝ 1 arc_z) (hcirc_c1 : ContDiff ℝ 1 circ_z) (heγ_c1 : ContDiff ℝ 1 eγ)
    (harc_C_eq : ∀ u ∈ Icc (0 : ℝ) 1, arc_z u = C u)
    (hcirc_C_eq : ∀ u ∈ Icc (1 : ℝ) 2, circ_z u = C u)
    (heγ0 : eγ 0 = C u₀) (heγ_exit : eγ s_exit = C u_exit)
    (heγ_inj : InjOn eγ (Icc 0 s_exit))
    (h_in_U : ∀ s ∈ Ioo 0 s_exit, eγ s ∈ TauCeti.jordanInside (C '' Icc 0 2))
    (hv_half_ne : deriv eγ (s_exit / 2) ≠ 0)
    (hj_pm : TauCeti.Contour.jordanSign C 0 2 = 1 ∨ TauCeti.Contour.jordanSign C 0 2 = -1) :
    let Γ₂ : ℝ → ℂ := fun u ↦
      if u ≤ u_exit then eγ ((u - (u_exit - 1)) * s_exit)
      else if u ≤ 2 then circ_z u else arc_z (u - 2)
    TauCeti.IsPiecewiseC1On Γ₂ (u_exit - 1) (u₀ + 2) ∧
      Γ₂ (u_exit - 1) = Γ₂ (u₀ + 2) ∧
      InjOn Γ₂ (Ico (u_exit - 1) (u₀ + 2)) ∧
      TauCeti.Contour.jordanSign Γ₂ (u_exit - 1) (u₀ + 2) =
        TauCeti.Contour.jordanSign C 0 2 := by
  intro Γ₂
  let U : Set ℂ := TauCeti.jordanInside (C '' Icc 0 2)
  have hJC : TauCeti.IsJordanCurve (C '' Icc 0 2) :=
    TauCeti.isJordanCurve_image_Icc (by norm_num)
      (hC_pc1.continuousOn.mono (by rw [uIcc_of_le (by norm_num)])) hC_cl hC_inj
  let j_C : ℤ := TauCeti.Contour.jordanSign C 0 2
  have hC_arc0 : C u₀ = eγ 0 := heγ0.symm
  have hCu_exit : C u_exit = eγ s_exit := heγ_exit.symm
  have harc_circ_1 : arc_z 1 = circ_z 1 := by
    rw [harc_C_eq 1 ⟨zero_le_one, le_rfl⟩, hcirc_C_eq 1 ⟨le_rfl, by norm_num⟩]
  have hcirc_arc_2 : circ_z 2 = arc_z 0 := by
    rw [hcirc_C_eq 2 ⟨by norm_num, le_rfl⟩, hC_cl.symm, harc_C_eq 0 ⟨le_rfl, zero_le_one⟩]
  have heγ_u_exit : eγ s_exit = circ_z u_exit := heγ_exit.trans (hcirc_C_eq u_exit hu_exit_mem).symm
  let Γ₁ : ℝ → ℂ := fun u ↦
    if u ≤ 1 then arc_z u else if u ≤ u_exit then circ_z u else eγ ((u_exit + 1 - u) * s_exit)
  have hΓ₁_lt : u₀ < u_exit + 1 := by linarith [hu₀_mem.2, hu_exit_mem.1]
  have hΓ₂_lt : u_exit - 1 < u₀ + 2 := by linarith [hu₀_mem.1, hu_exit_mem.2]
  have hΓ₁_pc1 : TauCeti.IsPiecewiseC1On Γ₁ u₀ (u_exit + 1) := by
    have h1 := TauCeti.IsPiecewiseC1On.of_contDiffOn harc_c1.contDiffOn (a := u₀) (b := 1)
    have h2 := TauCeti.IsPiecewiseC1On.of_contDiffOn hcirc_c1.contDiffOn (a := 1) (b := u_exit)
    let seg1 : ℝ → ℂ := fun u ↦ eγ ((u_exit + 1 - u) * s_exit)
    have hseg1_c1 : ContDiff ℝ 1 seg1 :=
      heγ_c1.comp ((contDiff_const.sub contDiff_id).mul contDiff_const)
    have h3 : TauCeti.IsPiecewiseC1On seg1 u_exit (u_exit + 1) :=
      TauCeti.IsPiecewiseC1On.of_contDiffOn hseg1_c1.contDiffOn
    have h23 : TauCeti.IsPiecewiseC1On
        (fun u ↦ if u ≤ u_exit then circ_z u else eγ ((u_exit + 1 - u) * s_exit))
        1 (u_exit + 1) :=
      h2.if_le h3 hu_exit_mem.1 (by linarith) (by simp [heγ_u_exit])
    have hb1 : arc_z 1 = (if (1 : ℝ) ≤ u_exit then circ_z 1
        else eγ ((u_exit + 1 - 1) * s_exit)) := by
      simp [hu_exit_mem.1, harc_circ_1]
    exact h1.if_le h23 hu₀_mem.2.le (by linarith [hu_exit_mem.1]) hb1
  have hΓ₂_pc1 : TauCeti.IsPiecewiseC1On Γ₂ (u_exit - 1) (u₀ + 2) := by
    let seg2 : ℝ → ℂ := fun u ↦ eγ ((u - (u_exit - 1)) * s_exit)
    have hseg2_c1 : ContDiff ℝ 1 seg2 :=
      heγ_c1.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)
    have h1 : TauCeti.IsPiecewiseC1On seg2 (u_exit - 1) u_exit :=
      TauCeti.IsPiecewiseC1On.of_contDiffOn hseg2_c1.contDiffOn
    have h2 := TauCeti.IsPiecewiseC1On.of_contDiffOn hcirc_c1.contDiffOn (a := u_exit) (b := 2)
    let seg3 : ℝ → ℂ := fun u ↦ arc_z (u - 2)
    have hseg3_c1 : ContDiff ℝ 1 seg3 := harc_c1.comp (contDiff_id.sub contDiff_const)
    have h3 : TauCeti.IsPiecewiseC1On seg3 2 (u₀ + 2) :=
      TauCeti.IsPiecewiseC1On.of_contDiffOn hseg3_c1.contDiffOn
    have h23 : TauCeti.IsPiecewiseC1On
        (fun u ↦ if u ≤ 2 then circ_z u else arc_z (u - 2)) u_exit (u₀ + 2) :=
      h2.if_le h3 hu_exit_mem.2 (by linarith [hu₀_mem.1]) (by simp [hcirc_arc_2])
    have hb1 : seg2 u_exit = (if u_exit ≤ 2 then circ_z u_exit else arc_z (u_exit - 2)) := by
      simp [seg2, hu_exit_mem.2, heγ_u_exit]
    exact h1.if_le h23 (by linarith) (by linarith [hu_exit_mem.2, hu₀_mem.1]) hb1
  have hΓ₁_cl : Γ₁ u₀ = Γ₁ (u_exit + 1) := by
    dsimp only [Γ₁]
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hu₀_mem.2.le)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (by linarith [hu_exit_mem.1])),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (by linarith))]
    simp [harc_C_eq u₀ ⟨hu₀_mem.1.le, hu₀_mem.2.le⟩, hC_arc0]
  have hΓ₂_cl : Γ₂ (u_exit - 1) = Γ₂ (u₀ + 2) := by
    dsimp only [Γ₂]
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by linarith))),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (by linarith [hu₀_mem.1, hu_exit_mem.2])),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (by linarith [hu₀_mem.1]))]
    simp [harc_C_eq u₀ ⟨hu₀_mem.1.le, hu₀_mem.2.le⟩, hC_arc0]
  have hΓ₁_inj : InjOn Γ₁ (Ico u₀ (u_exit + 1)) := by
    intro a ha b hb hab
    have hmem_C_of_lt2 : ∀ u ∈ Ico u₀ (u_exit + 1), u ≤ u_exit → u < 2 →
        Γ₁ u = C u ∧ u ∈ Ico (0 : ℝ) 2 := fun u hu _ hu_lt2 ↦ by
      dsimp only [Γ₁]
      split_ifs with hu1
      · exact ⟨harc_C_eq u ⟨by linarith [hu₀_mem.1, hu.1], hu1⟩,
          ⟨by linarith [hu₀_mem.1, hu.1], by linarith⟩⟩
      · exact ⟨hcirc_C_eq u ⟨(not_le.mp hu1).le, hu_lt2.le⟩,
          ⟨by linarith [hu₀_mem.1, hu.1], hu_lt2⟩⟩
    by_cases ha_le : a ≤ u_exit <;> by_cases hb_le : b ≤ u_exit
    · by_cases ha2 : a = 2 <;> by_cases hb2 : b = 2
      · rw [ha2, hb2]
      · exfalso
        have hba := hmem_C_of_lt2 b hb hb_le (lt_of_le_of_ne (hb_le.trans hu_exit_mem.2) hb2)
        have ha_eq : Γ₁ a = C 0 := by
          dsimp only [Γ₁]
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by linarith)),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h ha_le)), ha2,
            hcirc_C_eq 2 ⟨by norm_num, le_rfl⟩, hC_cl]
        have := hC_inj ⟨le_rfl, zero_lt_two⟩ hba.2 (ha_eq.symm.trans (hab.trans hba.1))
        linarith [hb.1, hu₀_mem.1]
      · exfalso
        have haa := hmem_C_of_lt2 a ha ha_le (lt_of_le_of_ne (ha_le.trans hu_exit_mem.2) ha2)
        have hb_eq : Γ₁ b = C 0 := by
          dsimp only [Γ₁]
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by linarith)),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h hb_le)), hb2,
            hcirc_C_eq 2 ⟨by norm_num, le_rfl⟩, hC_cl]
        have := hC_inj ⟨le_rfl, zero_lt_two⟩ haa.2 (hb_eq.symm.trans (hab.symm.trans haa.1))
        linarith [ha.1, hu₀_mem.1]
      · have haa := hmem_C_of_lt2 a ha ha_le (lt_of_le_of_ne (ha_le.trans hu_exit_mem.2) ha2)
        have hbb := hmem_C_of_lt2 b hb hb_le (lt_of_le_of_ne (hb_le.trans hu_exit_mem.2) hb2)
        exact hC_inj haa.2 hbb.2 (haa.1.symm.trans (hab.trans hbb.1))
    · exfalso
      have hb_ioo : (u_exit + 1 - b) * s_exit ∈ Ioo 0 s_exit :=
        ⟨mul_pos (by linarith [hb.2]) hs_exit_pos,
         mul_lt_of_lt_one_left hs_exit_pos (by linarith [not_le.mp hb_le])⟩
      have hΓ₁_b : Γ₁ b = eγ ((u_exit + 1 - b) * s_exit) := by
        dsimp only [Γ₁]
        rw [ite_eq_right_iff.mpr
            (fun _ ↦ False.elim (by linarith [not_le.mp hb_le, hu_exit_mem.1])),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hb_le h))]
      have hΓ₁_a_in : Γ₁ a ∈ C '' Icc 0 2 := by
        dsimp only [Γ₁]
        split_ifs with ha1
        · exact ⟨a, ⟨by linarith [hu₀_mem.1, ha.1], ha1.trans (by norm_num)⟩,
            (harc_C_eq a ⟨by linarith [hu₀_mem.1, ha.1], ha1⟩).symm⟩
        · exact ⟨a, ⟨by linarith [not_le.mp ha1], ha_le.trans hu_exit_mem.2⟩,
            (hcirc_C_eq a ⟨(not_le.mp ha1).le, ha_le.trans hu_exit_mem.2⟩).symm⟩
      have h_in := h_in_U _ hb_ioo
      rw [← hΓ₁_b, ← hab] at h_in
      exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_self (C '' Icc 0 2)) h_in hΓ₁_a_in
    · exfalso
      have ha_ioo : (u_exit + 1 - a) * s_exit ∈ Ioo 0 s_exit :=
        ⟨mul_pos (by linarith [ha.2]) hs_exit_pos,
         mul_lt_of_lt_one_left hs_exit_pos (by linarith [not_le.mp ha_le])⟩
      have hΓ₁_a : Γ₁ a = eγ ((u_exit + 1 - a) * s_exit) := by
        dsimp only [Γ₁]
        rw [ite_eq_right_iff.mpr
            (fun _ ↦ False.elim (by linarith [not_le.mp ha_le, hu_exit_mem.1])),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (ha_le h))]
      have hΓ₁_b_in : Γ₁ b ∈ C '' Icc 0 2 := by
        dsimp only [Γ₁]
        split_ifs with hb1
        · exact ⟨b, ⟨by linarith [hu₀_mem.1, hb.1], hb1.trans (by norm_num)⟩,
            (harc_C_eq b ⟨by linarith [hu₀_mem.1, hb.1], hb1⟩).symm⟩
        · exact ⟨b, ⟨by linarith [not_le.mp hb1], hb_le.trans hu_exit_mem.2⟩,
            (hcirc_C_eq b ⟨(not_le.mp hb1).le, hb_le.trans hu_exit_mem.2⟩).symm⟩
      have h_in := h_in_U _ ha_ioo
      rw [← hΓ₁_a, hab] at h_in
      exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_self (C '' Icc 0 2)) h_in hΓ₁_b_in
    · have ha_icc : (u_exit + 1 - a) * s_exit ∈ Icc 0 s_exit :=
        ⟨mul_nonneg (by linarith [ha.2]) hs_exit_pos.le,
         mul_le_of_le_one_left hs_exit_pos.le (by linarith [not_le.mp ha_le])⟩
      have hb_icc : (u_exit + 1 - b) * s_exit ∈ Icc 0 s_exit :=
        ⟨mul_nonneg (by linarith [hb.2]) hs_exit_pos.le,
         mul_le_of_le_one_left hs_exit_pos.le (by linarith [not_le.mp hb_le])⟩
      have hΓ₁_a : Γ₁ a = eγ ((u_exit + 1 - a) * s_exit) := by
        dsimp only [Γ₁]
        rw [ite_eq_right_iff.mpr
            (fun _ ↦ False.elim (by linarith [not_le.mp ha_le, hu_exit_mem.1])),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (ha_le h))]
      have hΓ₁_b : Γ₁ b = eγ ((u_exit + 1 - b) * s_exit) := by
        dsimp only [Γ₁]
        rw [ite_eq_right_iff.mpr
            (fun _ ↦ False.elim (by linarith [not_le.mp hb_le, hu_exit_mem.1])),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hb_le h))]
      rw [hΓ₁_a, hΓ₁_b] at hab
      have := mul_right_cancel₀ hs_exit_pos.ne' (heγ_inj ha_icc hb_icc hab)
      linarith
  have hΓ₂_inj : InjOn Γ₂ (Ico (u_exit - 1) (u₀ + 2)) := by
    intro a ha b hb hab
    have hΓ₂_at_C : ∀ u ∈ Ico u_exit (u₀ + 2),
        (u < 2 → Γ₂ u = C u) ∧ (u = 2 → Γ₂ u = C 0) ∧ (2 < u → Γ₂ u = C (u - 2)) := by
      intro u hu
      refine ⟨fun hu2 ↦ ?_, fun hu2 ↦ ?_, fun hu2 ↦ ?_⟩
      · dsimp only [Γ₂]
        by_cases hux : u = u_exit
        · rw [hux, ite_eq_left_iff.mpr (fun h ↦ False.elim (h le_rfl)),
            show ((u_exit - (u_exit - 1)) * s_exit) = s_exit by ring, heγ_exit]
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hux (le_antisymm h hu.1))),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h hu2.le))]
          exact hcirc_C_eq u ⟨hu_exit_mem.1.trans hu.1, hu2.le⟩
      · subst hu2
        dsimp only [Γ₂]
        by_cases h2x : (2 : ℝ) ≤ u_exit
        · have hx2 : u_exit = 2 := le_antisymm hu_exit_mem.2 h2x
          rw [hx2, ite_eq_left_iff.mpr (fun h ↦ False.elim (h le_rfl)),
            show ((2 - (2 - 1)) * s_exit) = s_exit by ring, heγ_exit, hx2, ← hC_cl]
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h2x h)),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h le_rfl)),
            hcirc_C_eq 2 ⟨by norm_num, le_rfl⟩, hC_cl]
      · dsimp only [Γ₂]
        rw [ite_eq_right_iff.mpr (fun _ ↦ False.elim (by linarith [hu_exit_mem.2])),
          ite_eq_right_iff.mpr (fun _ ↦ False.elim (by linarith))]
        exact harc_C_eq (u - 2) ⟨by linarith, by linarith [hu.2, hu₀_mem.2]⟩
    have h_in_C : ∀ u ∈ Ico u_exit (u₀ + 2), Γ₂ u ∈ C '' Icc 0 2 := fun u hu ↦ by
      rcases lt_trichotomy u 2 with hu2 | rfl | hu2
      · exact ⟨u, ⟨zero_le_one.trans (hu_exit_mem.1.trans hu.1), hu2.le⟩,
          ((hΓ₂_at_C u hu).1 hu2).symm⟩
      · exact ⟨0, ⟨le_rfl, by norm_num⟩, ((hΓ₂_at_C 2 hu).2.1 rfl).symm⟩
      · exact ⟨u - 2, ⟨by linarith, by linarith [hu.2, hu₀_mem.2]⟩,
          ((hΓ₂_at_C u hu).2.2 hu2).symm⟩
    have h_C_inj_tail : ∀ u ∈ Ico u_exit (u₀ + 2), ∀ v ∈ Ico u_exit (u₀ + 2),
        Γ₂ u = Γ₂ v → u = v := fun u hu v hv huv ↦ by
      have hmap : ∀ w ∈ Ico u_exit (u₀ + 2), ∃ w' ∈ Ico (0 : ℝ) 2,
          Γ₂ w = C w' ∧ ((w < 2 ∧ w' = w) ∨ (w = 2 ∧ w' = 0) ∨ (2 < w ∧ w' = w - 2)) := by
        intro w hw
        rcases lt_trichotomy w 2 with hw_lt | rfl | hw_gt
        · exact ⟨w, ⟨zero_le_one.trans (hu_exit_mem.1.trans hw.1), hw_lt⟩,
            (hΓ₂_at_C w hw).1 hw_lt, Or.inl ⟨hw_lt, rfl⟩⟩
        · exact ⟨0, ⟨le_rfl, zero_lt_two⟩, (hΓ₂_at_C 2 hw).2.1 rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        · exact ⟨w - 2, ⟨by linarith, by linarith [hw.2, hu₀_mem.2]⟩,
            (hΓ₂_at_C w hw).2.2 hw_gt, Or.inr (Or.inr ⟨hw_gt, rfl⟩)⟩
      obtain ⟨u', hu', hGu, hcu⟩ := hmap u hu
      obtain ⟨v', hv', hGv, hcv⟩ := hmap v hv
      have hu'v' : u' = v' := hC_inj hu' hv' (hGu.symm.trans (huv.trans hGv))
      rcases hcu with ⟨hu_lt, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hu_gt, rfl⟩ <;>
        rcases hcv with ⟨hv_lt, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hv_gt, rfl⟩
      · exact hu'v'
      · linarith [hu.1, hu_exit_mem.1]
      · linarith [hu.1, hu_exit_mem.1, hv.2, hu₀_mem.2]
      · linarith [hv.1, hu_exit_mem.1]
      · rfl
      · linarith [hv_gt]
      · linarith [hv.1, hu_exit_mem.1, hu.2, hu₀_mem.2]
      · linarith [hu_gt]
      · linarith
    by_cases ha_lt : a < u_exit <;> by_cases hb_lt : b < u_exit
    · rcases eq_or_lt_of_le ha.1 with rfl | _ <;>
        rcases eq_or_lt_of_le hb.1 with rfl | _
      · rfl
      · exfalso
        have hΓ₂_a : Γ₂ (u_exit - 1) = eγ 0 := by simp [Γ₂]
        have hΓ₂_b : Γ₂ b = eγ ((b - (u_exit - 1)) * s_exit) := by simp [Γ₂, hb_lt.le]
        have h_in := h_in_U ((b - (u_exit - 1)) * s_exit)
          ⟨mul_pos (by linarith) hs_exit_pos, mul_lt_of_lt_one_left hs_exit_pos (by linarith)⟩
        rw [← hΓ₂_b, ← hab, hΓ₂_a, ← hC_arc0] at h_in
        exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_self (C '' Icc 0 2)) h_in
          ⟨u₀, ⟨hu₀_mem.1.le, hu₀_mem.2.le.trans (by norm_num)⟩, rfl⟩
      · exfalso
        have hΓ₂_b : Γ₂ (u_exit - 1) = eγ 0 := by simp [Γ₂]
        have hΓ₂_a : Γ₂ a = eγ ((a - (u_exit - 1)) * s_exit) := by simp [Γ₂, ha_lt.le]
        have h_in := h_in_U ((a - (u_exit - 1)) * s_exit)
          ⟨mul_pos (by linarith) hs_exit_pos, mul_lt_of_lt_one_left hs_exit_pos (by linarith)⟩
        rw [← hΓ₂_a, hab, hΓ₂_b, ← hC_arc0] at h_in
        exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_self (C '' Icc 0 2)) h_in
          ⟨u₀, ⟨hu₀_mem.1.le, hu₀_mem.2.le.trans (by norm_num)⟩, rfl⟩
      · have ha_icc : (a - (u_exit - 1)) * s_exit ∈ Icc 0 s_exit :=
          ⟨mul_nonneg (by linarith) hs_exit_pos.le,
           mul_le_of_le_one_left hs_exit_pos.le (by linarith)⟩
        have hb_icc : (b - (u_exit - 1)) * s_exit ∈ Icc 0 s_exit :=
          ⟨mul_nonneg (by linarith) hs_exit_pos.le,
           mul_le_of_le_one_left hs_exit_pos.le (by linarith)⟩
        have hΓ₂_a : Γ₂ a = eγ ((a - (u_exit - 1)) * s_exit) := by simp [Γ₂, ha_lt.le]
        have hΓ₂_b : Γ₂ b = eγ ((b - (u_exit - 1)) * s_exit) := by simp [Γ₂, hb_lt.le]
        rw [hΓ₂_a, hΓ₂_b] at hab
        have := mul_right_cancel₀ hs_exit_pos.ne' (heγ_inj ha_icc hb_icc hab)
        linarith
    · exfalso
      rcases eq_or_lt_of_le ha.1 with rfl | _
      · have hΓ₂_a : Γ₂ (u_exit - 1) = C u₀ := by simp [Γ₂, hC_arc0]
        have hb_eq_C : C u₀ = Γ₂ b := hΓ₂_a.symm.trans hab
        have hb_mem : b ∈ Ico u_exit (u₀ + 2) := ⟨not_lt.mp hb_lt, hb.2⟩
        rcases lt_trichotomy b 2 with hb2 | rfl | hb2
        · have hC_b := (hΓ₂_at_C b hb_mem).1 hb2
          have := hC_inj ⟨hu₀_mem.1.le, by linarith [hu₀_mem.2]⟩
            ⟨zero_le_one.trans (hu_exit_mem.1.trans hb_mem.1), hb2⟩ (hb_eq_C.trans hC_b)
          linarith [hu₀_mem.2, hu_exit_mem.1, hb_mem.1]
        · have hC_2 := (hΓ₂_at_C 2 hb_mem).2.1 rfl
          have := hC_inj ⟨hu₀_mem.1.le, by linarith [hu₀_mem.2]⟩ ⟨le_rfl, zero_lt_two⟩
            (hb_eq_C.trans hC_2)
          linarith [hu₀_mem.1]
        · have hC_b := (hΓ₂_at_C b hb_mem).2.2 hb2
          have := hC_inj ⟨hu₀_mem.1.le, by linarith [hu₀_mem.2]⟩
            ⟨by linarith, by linarith [hb.2, hu₀_mem.2]⟩ (hb_eq_C.trans hC_b)
          linarith [hb.2]
      · have ha_ioo : (a - (u_exit - 1)) * s_exit ∈ Ioo 0 s_exit :=
          ⟨mul_pos (by linarith) hs_exit_pos, mul_lt_of_lt_one_left hs_exit_pos (by linarith)⟩
        have hΓ₂_a : Γ₂ a = eγ ((a - (u_exit - 1)) * s_exit) := by simp [Γ₂, ha_lt.le]
        have h_in := h_in_U _ ha_ioo
        rw [← hΓ₂_a, hab] at h_in
        exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_self (C '' Icc 0 2)) h_in
          (h_in_C b ⟨not_lt.mp hb_lt, hb.2⟩)
    · exfalso
      rcases eq_or_lt_of_le hb.1 with rfl | _
      · have hΓ₂_b : Γ₂ (u_exit - 1) = C u₀ := by simp [Γ₂, hC_arc0]
        have ha_eq_C : C u₀ = Γ₂ a := hΓ₂_b.symm.trans hab.symm
        have ha_mem : a ∈ Ico u_exit (u₀ + 2) := ⟨not_lt.mp ha_lt, ha.2⟩
        rcases lt_trichotomy a 2 with ha2 | rfl | ha2
        · have hC_a := (hΓ₂_at_C a ha_mem).1 ha2
          have := hC_inj ⟨hu₀_mem.1.le, by linarith [hu₀_mem.2]⟩
            ⟨zero_le_one.trans (hu_exit_mem.1.trans ha_mem.1), ha2⟩ (ha_eq_C.trans hC_a)
          linarith [hu₀_mem.2, hu_exit_mem.1, ha_mem.1]
        · have hC_2 := (hΓ₂_at_C 2 ha_mem).2.1 rfl
          have := hC_inj ⟨hu₀_mem.1.le, by linarith [hu₀_mem.2]⟩ ⟨le_rfl, zero_lt_two⟩
            (ha_eq_C.trans hC_2)
          linarith [hu₀_mem.1]
        · have hC_a := (hΓ₂_at_C a ha_mem).2.2 ha2
          have := hC_inj ⟨hu₀_mem.1.le, by linarith [hu₀_mem.2]⟩
            ⟨by linarith, by linarith [ha.2, hu₀_mem.2]⟩ (ha_eq_C.trans hC_a)
          linarith [ha.2]
      · have hb_ioo : (b - (u_exit - 1)) * s_exit ∈ Ioo 0 s_exit :=
          ⟨mul_pos (by linarith) hs_exit_pos, mul_lt_of_lt_one_left hs_exit_pos (by linarith)⟩
        have hΓ₂_b : Γ₂ b = eγ ((b - (u_exit - 1)) * s_exit) := by simp [Γ₂, hb_lt.le]
        have h_in := h_in_U _ hb_ioo
        rw [← hΓ₂_b, ← hab] at h_in
        exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_self (C '' Icc 0 2)) h_in
          (h_in_C a ⟨not_lt.mp ha_lt, ha.2⟩)
    · exact h_C_inj_tail a ⟨not_lt.mp ha_lt, ha.2⟩ b ⟨not_lt.mp hb_lt, hb.2⟩ hab
  have hw_add : ∀ z : ℂ, z ∉ C '' Icc 0 2 → z ∉ eγ '' Icc 0 s_exit →
      TauCeti.Contour.windingNumber Γ₁ u₀ (u_exit + 1) z +
        TauCeti.Contour.windingNumber Γ₂ (u_exit - 1) (u₀ + 2) z =
        TauCeti.Contour.windingNumber C 0 2 z := by
    intro z hzC hzγ
    have hz_arc : ∀ u ∈ Icc (0 : ℝ) 1, arc_z u ≠ z := fun u hu h ↦
      hzC ⟨u, ⟨hu.1, hu.2.trans (by norm_num)⟩, (harc_C_eq u hu).symm.trans h⟩
    have hz_circ : ∀ u ∈ Icc (1 : ℝ) 2, circ_z u ≠ z := fun u hu h ↦
      hzC ⟨u, ⟨zero_le_one.trans hu.1, hu.2⟩, (hcirc_C_eq u hu).symm.trans h⟩
    have hz_eγ : ∀ s ∈ Icc 0 s_exit, eγ s ≠ z := fun s hs h ↦ hzγ ⟨s, hs, h⟩
    have h1_pc1 := TauCeti.IsPiecewiseC1On.of_contDiffOn harc_c1.contDiffOn (a := u₀) (b := 1)
    have h2_pc1 := TauCeti.IsPiecewiseC1On.of_contDiffOn hcirc_c1.contDiffOn (a := 1) (b := u_exit)
    let seg1 : ℝ → ℂ := fun u ↦ eγ ((u_exit + 1 - u) * s_exit)
    have hseg1_c1 : ContDiff ℝ 1 seg1 :=
      heγ_c1.comp ((contDiff_const.sub contDiff_id).mul contDiff_const)
    have h3_pc1 : TauCeti.IsPiecewiseC1On seg1 u_exit (u_exit + 1) :=
      TauCeti.IsPiecewiseC1On.of_contDiffOn hseg1_c1.contDiffOn
    have h23_pc1 := h2_pc1.if_le h3_pc1 hu_exit_mem.1 (by linarith) (by simp [seg1, heγ_u_exit])
    have hw1 : TauCeti.Contour.windingNumber Γ₁ u₀ (u_exit + 1) z =
        TauCeti.Contour.windingNumber arc_z u₀ 1 z +
        TauCeti.Contour.windingNumber circ_z 1 u_exit z +
        TauCeti.Contour.windingNumber (fun u ↦ eγ ((u_exit + 1 - u) * s_exit))
          u_exit (u_exit + 1) z := by
      have hw_outer := windingNumber_if_le hu₀_mem.2.le (by linarith [hu_exit_mem.1]) h1_pc1 h23_pc1
        (by simp [hu_exit_mem.1, harc_circ_1])
        (fun u hu ↦ hz_arc u ⟨hu₀_mem.1.le.trans hu.1, hu.2⟩)
        (fun u hu ↦ by
          split_ifs with hux
          · exact hz_circ u ⟨hu.1, hux.trans hu_exit_mem.2⟩
          · exact hz_eγ _ ⟨mul_nonneg (by linarith [hu.2]) hs_exit_pos.le,
              mul_le_of_le_one_left hs_exit_pos.le (by linarith [not_le.mp hux])⟩)
      have hw_inner := windingNumber_if_le hu_exit_mem.1 (by linarith) h2_pc1 h3_pc1
        (by simp [seg1, heγ_u_exit])
        (fun u hu ↦ hz_circ u ⟨hu.1, hu.2.trans hu_exit_mem.2⟩)
        (fun u hu ↦ hz_eγ _ ⟨mul_nonneg (by linarith [hu.2]) hs_exit_pos.le,
          mul_le_of_le_one_left hs_exit_pos.le (by linarith [hu.1])⟩)
      change TauCeti.Contour.windingNumber Γ₁ u₀ (u_exit + 1) z = _ at hw_outer
      rw [hw_outer, hw_inner, add_assoc]
    let seg2 : ℝ → ℂ := fun u ↦ eγ ((u - (u_exit - 1)) * s_exit)
    have hseg2_c1 : ContDiff ℝ 1 seg2 :=
      heγ_c1.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)
    have h4_pc1 : TauCeti.IsPiecewiseC1On seg2 (u_exit - 1) u_exit :=
      TauCeti.IsPiecewiseC1On.of_contDiffOn hseg2_c1.contDiffOn
    have h5_pc1 := TauCeti.IsPiecewiseC1On.of_contDiffOn hcirc_c1.contDiffOn (a := u_exit) (b := 2)
    let seg3 : ℝ → ℂ := fun u ↦ arc_z (u - 2)
    have hseg3_c1 : ContDiff ℝ 1 seg3 := harc_c1.comp (contDiff_id.sub contDiff_const)
    have h6_pc1 : TauCeti.IsPiecewiseC1On seg3 2 (u₀ + 2) :=
      TauCeti.IsPiecewiseC1On.of_contDiffOn hseg3_c1.contDiffOn
    have h56_pc1 := h5_pc1.if_le h6_pc1 hu_exit_mem.2 (by linarith [hu₀_mem.1])
      (by simp [seg3, hcirc_arc_2])
    have hw2 : TauCeti.Contour.windingNumber Γ₂ (u_exit - 1) (u₀ + 2) z =
        TauCeti.Contour.windingNumber (fun u ↦ eγ ((u - (u_exit - 1)) * s_exit))
          (u_exit - 1) u_exit z +
        TauCeti.Contour.windingNumber circ_z u_exit 2 z +
        TauCeti.Contour.windingNumber (fun u ↦ arc_z (u - 2)) 2 (u₀ + 2) z := by
      have hw_outer := windingNumber_if_le (by linarith : u_exit - 1 ≤ u_exit)
        (by linarith [hu_exit_mem.2, hu₀_mem.1]) h4_pc1 h56_pc1
        (by simp [seg2, hu_exit_mem.2, heγ_u_exit])
        (fun u hu ↦ hz_eγ _ ⟨mul_nonneg (by linarith [hu.1]) hs_exit_pos.le,
          mul_le_of_le_one_left hs_exit_pos.le (by linarith [hu.2])⟩)
        (fun u hu ↦ by
          split_ifs with hu2
          · exact hz_circ u ⟨hu_exit_mem.1.trans hu.1, hu2⟩
          · exact hz_arc (u - 2) ⟨by linarith [not_le.mp hu2], by linarith [hu.2, hu₀_mem.2]⟩)
      have hw_inner := windingNumber_if_le hu_exit_mem.2 (by linarith [hu₀_mem.1]) h5_pc1 h6_pc1
        (by simp [seg3, hcirc_arc_2])
        (fun u hu ↦ hz_circ u ⟨hu_exit_mem.1.trans hu.1, hu.2⟩)
        (fun u hu ↦ hz_arc (u - 2) ⟨by linarith [hu.1], by linarith [hu.2, hu₀_mem.2]⟩)
      change TauCeti.Contour.windingNumber Γ₂ (u_exit - 1) (u₀ + 2) z = _ at hw_outer
      rw [hw_outer, hw_inner, add_assoc]
    have hs_rev : TauCeti.Contour.windingNumber (fun u ↦ eγ ((u_exit + 1 - u) * s_exit))
        u_exit (u_exit + 1) z = -TauCeti.Contour.windingNumber eγ 0 s_exit z := by
      let f_rev : ℝ → ℂ := fun v ↦ eγ (s_exit - v * (s_exit - 0))
      have hf_c1 : ContDiff ℝ 1 f_rev :=
        heγ_c1.comp (contDiff_const.sub (contDiff_id.mul contDiff_const))
      have h1 := windingNumber_shift (η := f_rev) (a := u_exit) (b := u_exit + 1) (c := -u_exit)
        (by linarith) hf_c1 (fun t ht ↦ hz_eγ _ (by
          simp only [add_neg_cancel, add_neg_cancel_comm] at ht
          rw [sub_zero]
          exact ⟨sub_nonneg.mpr (mul_le_of_le_one_left hs_exit_pos.le ht.2),
            sub_le_self _ (mul_nonneg ht.1 hs_exit_pos.le)⟩))
      have h2 := windingNumber_reparam_rev_unit hs_exit_pos.le heγ_c1 hz_eγ
      simp only [add_neg_cancel, add_neg_cancel_comm] at h1
      rw [show (fun u ↦ eγ ((u_exit + 1 - u) * s_exit)) = fun u ↦ f_rev (u + -u_exit) from by
        funext u; dsimp only [f_rev]; congr 1; ring, h1]
      exact h2
    have hs_fwd : TauCeti.Contour.windingNumber (fun u ↦ eγ ((u - (u_exit - 1)) * s_exit))
        (u_exit - 1) u_exit z = TauCeti.Contour.windingNumber eγ 0 s_exit z := by
      let f_fwd : ℝ → ℂ := fun v ↦ eγ (0 + v * (s_exit - 0))
      have hf_c1 : ContDiff ℝ 1 f_fwd :=
        heγ_c1.comp (contDiff_const.add (contDiff_id.mul contDiff_const))
      have h1 := windingNumber_shift (η := f_fwd) (a := u_exit - 1) (b := u_exit)
        (c := -(u_exit - 1)) (by linarith) hf_c1 (fun t ht ↦ hz_eγ _ (by
          rw [show u_exit - 1 + -(u_exit - 1) = 0 by ring,
            show u_exit + -(u_exit - 1) = 1 by ring] at ht
          exact ⟨by nlinarith [ht.1, hs_exit_pos], by nlinarith [ht.2, hs_exit_pos]⟩))
      have h2 := windingNumber_reparam_unit hs_exit_pos.le heγ_c1 hz_eγ
      rw [show u_exit - 1 + -(u_exit - 1) = 0 by ring,
        show u_exit + -(u_exit - 1) = 1 by ring] at h1
      rw [show (fun u ↦ eγ ((u - (u_exit - 1)) * s_exit)) =
          fun u ↦ f_fwd (u + -(u_exit - 1)) from by
        funext u; dsimp only [f_fwd]; congr 1; ring, h1]
      exact h2
    have harc_sh : TauCeti.Contour.windingNumber (fun u ↦ arc_z (u - 2)) 2 (u₀ + 2) z =
        TauCeti.Contour.windingNumber arc_z 0 u₀ z := by
      have h1 := windingNumber_shift (a := 2) (b := u₀ + 2) (c := -2) (by linarith [hu₀_mem.1])
        harc_c1 (fun t ht ↦ hz_arc t ⟨by linarith [ht.1], by linarith [ht.2, hu₀_mem.2]⟩)
      simpa [sub_eq_add_neg] using h1
    have harc_sum : TauCeti.Contour.windingNumber arc_z 0 u₀ z +
        TauCeti.Contour.windingNumber arc_z u₀ 1 z = TauCeti.Contour.windingNumber arc_z 0 1 z := by
      rw [← windingNumber_if_le hu₀_mem.1.le hu₀_mem.2.le
        (TauCeti.IsPiecewiseC1On.of_contDiffOn harc_c1.contDiffOn)
        (TauCeti.IsPiecewiseC1On.of_contDiffOn harc_c1.contDiffOn) rfl
        (fun u hu ↦ hz_arc u ⟨hu.1, hu.2.trans hu₀_mem.2.le⟩)
        (fun u hu ↦ hz_arc u ⟨hu₀_mem.1.le.trans hu.1, hu.2⟩)]
      simp only [ite_self]
    have hcirc_sum : TauCeti.Contour.windingNumber circ_z 1 u_exit z +
        TauCeti.Contour.windingNumber circ_z u_exit 2 z =
        TauCeti.Contour.windingNumber circ_z 1 2 z := by
      rw [← windingNumber_if_le hu_exit_mem.1 hu_exit_mem.2
        (TauCeti.IsPiecewiseC1On.of_contDiffOn hcirc_c1.contDiffOn)
        (TauCeti.IsPiecewiseC1On.of_contDiffOn hcirc_c1.contDiffOn) rfl
        (fun u hu ↦ hz_circ u ⟨hu.1, hu.2.trans hu_exit_mem.2⟩)
        (fun u hu ↦ hz_circ u ⟨hu_exit_mem.1.trans hu.1, hu.2⟩)]
      simp only [ite_self]
    have hC_split : TauCeti.Contour.windingNumber C 0 2 z =
        TauCeti.Contour.windingNumber arc_z 0 1 z + TauCeti.Contour.windingNumber circ_z 1 2 z := by
      have h_if := windingNumber_if_le zero_le_one one_le_two
        (TauCeti.IsPiecewiseC1On.of_contDiffOn harc_c1.contDiffOn)
        (TauCeti.IsPiecewiseC1On.of_contDiffOn hcirc_c1.contDiffOn) harc_circ_1 hz_arc hz_circ
      rw [← h_if]
      have hint_eq : ∀ a' b' : ℝ, ∀ f₁ f₂ : ℝ → ℂ, a' ≤ b' →
          TauCeti.IsPiecewiseC1On f₁ a' b' → TauCeti.IsPiecewiseC1On f₂ a' b' →
          EqOn f₁ f₂ (Icc a' b') → (∀ t ∈ Icc a' b', f₁ t ≠ z) →
          TauCeti.Contour.windingNumber f₁ a' b' z =
            TauCeti.Contour.windingNumber f₂ a' b' z := by
        intro a' b' f₁ f₂ hab h₁ h₂ heq hav
        rw [TauCeti.Contour.windingNumber_eq_integral_of_avoidance h₁.continuousOn
            (by rwa [uIcc_of_le hab]) (intervalIntegrable_logDeriv_pc1 hab h₁ hav),
          TauCeti.Contour.windingNumber_eq_integral_of_avoidance h₂.continuousOn
            (by rw [uIcc_of_le hab]; exact fun t ht h ↦ hav t ht (heq ht ▸ h))
            (intervalIntegrable_logDeriv_pc1 hab h₂ fun t ht h ↦ hav t ht (heq ht ▸ h))]
        congr 1
        refine intervalIntegral.integral_congr_ae ?_
        have hne : ({a', b'} : Set ℝ)ᶜ ∈ ae volume := by
          rw [compl_mem_ae_iff]; exact (Set.toFinite {a', b'}).measure_zero volume
        filter_upwards [hne] with t ht_ne ht_u
        rw [uIoc_of_le hab] at ht_u
        have h_ioo : t ∈ Ioo a' b' := ⟨ht_u.1, lt_of_le_of_ne ht_u.2 (fun h ↦ ht_ne (Or.inr h))⟩
        have hev : f₁ =ᶠ[𝓝 t] f₂ := by
          filter_upwards [(isOpen_Ioo (a := a') (b := b')).mem_nhds h_ioo] with s hs
          exact heq ⟨hs.1.le, hs.2.le⟩
        rw [hev.eq_of_nhds, hev.deriv_eq]
      refine hint_eq 0 2 _ _ (by norm_num) hC_pc1
        ((TauCeti.IsPiecewiseC1On.of_contDiffOn harc_c1.contDiffOn).if_le
          (TauCeti.IsPiecewiseC1On.of_contDiffOn hcirc_c1.contDiffOn) zero_le_one one_le_two
          harc_circ_1) (fun u hu ↦ ?_) (fun u hu h ↦ hzC ⟨u, hu, h⟩)
      split_ifs with hu1
      · exact (harc_C_eq u ⟨hu.1, hu1⟩).symm
      · exact (hcirc_C_eq u ⟨(not_le.mp hu1).le, hu.2⟩).symm
    rw [hw1, hw2, hs_rev, hs_fwd, harc_sh]
    linear_combination harc_sum + hcirc_sum - hC_split
  have hd_half : HasDerivAt eγ (deriv eγ (s_exit / 2)) (s_exit / 2) :=
    (heγ_c1.differentiable one_ne_zero (s_exit / 2)).hasDerivAt
  have ht₁_Γ₁ : u_exit + 1 / 2 ∈ Ioo u₀ (u_exit + 1) :=
    ⟨by linarith [hu₀_mem.2, hu_exit_mem.1], by linarith⟩
  have ht₂_Γ₂ : u_exit - 1 / 2 ∈ Ioo (u_exit - 1) (u₀ + 2) :=
    ⟨by linarith, by linarith [hu₀_mem.1, hu_exit_mem.2]⟩
  have hΓ₁_d : HasDerivAt Γ₁ ((-s_exit) • deriv eγ (s_exit / 2)) (u_exit + 1 / 2) := by
    have hlin : HasDerivAt (fun u : ℝ ↦ (u_exit + 1 - u) * s_exit) (-s_exit) (u_exit + 1 / 2) := by
      simpa using ((hasDerivAt_const (u_exit + 1 / 2) (u_exit + 1)).sub
        (hasDerivAt_id (u_exit + 1 / 2))).mul_const s_exit
    have hd_half' : HasDerivAt eγ (deriv eγ (s_exit / 2))
        ((u_exit + 1 - (u_exit + 1 / 2)) * s_exit) := by
      rwa [show (u_exit + 1 - (u_exit + 1 / 2)) * s_exit = s_exit / 2 by ring]
    have h_eγ := hd_half'.scomp (u_exit + 1 / 2) hlin
    refine h_eγ.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show u_exit < u_exit + 1 / 2 by linarith)] with u hu
    dsimp only [Γ₁, Function.comp_def]
    rw [ite_eq_right_iff.mpr (fun _ ↦ False.elim (by linarith [hu_exit_mem.1, hu.out])),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (not_le.mpr hu.out h))]
  have hΓ₂_d : HasDerivAt Γ₂ (s_exit • deriv eγ (s_exit / 2)) (u_exit - 1 / 2) := by
    have hlin : HasDerivAt (fun u : ℝ ↦ (u - (u_exit - 1)) * s_exit) s_exit (u_exit - 1 / 2) := by
      simpa using ((hasDerivAt_id (u_exit - 1 / 2)).sub
        (hasDerivAt_const (u_exit - 1 / 2) (u_exit - 1))).mul_const s_exit
    have hd_half' : HasDerivAt eγ (deriv eγ (s_exit / 2))
        ((u_exit - 1 / 2 - (u_exit - 1)) * s_exit) := by
      rwa [show (u_exit - 1 / 2 - (u_exit - 1)) * s_exit = s_exit / 2 by ring]
    have h_eγ := hd_half'.scomp (u_exit - 1 / 2) hlin
    refine h_eγ.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (show u_exit - 1 / 2 < u_exit by linarith)] with u hu
    dsimp only [Γ₂, Function.comp_def]
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hu.out.le))]
  let v₁ : ℂ := (-s_exit) • deriv eγ (s_exit / 2)
  let v₂ : ℂ := s_exit • deriv eγ (s_exit / 2)
  have hv₁_ne : v₁ ≠ 0 := smul_ne_zero (neg_ne_zero.mpr hs_exit_pos.ne') hv_half_ne
  have hv₂_ne : v₂ ≠ 0 := smul_ne_zero hs_exit_pos.ne' hv_half_ne
  obtain ⟨hj₁_pm, hside₁⟩ := jordanSign_pm_one_and_side_of_hasDerivAt hΓ₁_lt hΓ₁_pc1 hΓ₁_cl hΓ₁_inj
    ht₁_Γ₁ hΓ₁_d hv₁_ne
  obtain ⟨hj₂_pm, hside₂⟩ := jordanSign_pm_one_and_side_of_hasDerivAt hΓ₂_lt hΓ₂_pc1 hΓ₂_cl hΓ₂_inj
    ht₂_Γ₂ hΓ₂_d hv₂_ne
  have hΓ₁_val : Γ₁ (u_exit + 1 / 2) = eγ (s_exit / 2) := by
    dsimp only [Γ₁]
    rw [ite_eq_right_iff.mpr (fun _ ↦ False.elim (by linarith [hu_exit_mem.1])),
      ite_eq_right_iff.mpr (fun _ ↦ False.elim (by linarith))]
    congr 1; ring
  have h_in_U_half : eγ (s_exit / 2) ∈ U :=
    h_in_U (s_exit / 2) ⟨half_pos hs_exit_pos, half_lt_self hs_exit_pos⟩
  have hev_U : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      eγ (s_exit / 2) + h • ((TauCeti.Contour.jordanSign Γ₁ u₀ (u_exit + 1) : ℝ) •
        (Complex.I * v₁)) ∈ U ∧
      eγ (s_exit / 2) - h • ((TauCeti.Contour.jordanSign Γ₁ u₀ (u_exit + 1) : ℝ) •
        (Complex.I * v₁)) ∈ U := by
    have hcont_p : ContinuousAt (fun h : ℝ ↦ eγ (s_exit / 2) +
        h • ((TauCeti.Contour.jordanSign Γ₁ u₀ (u_exit + 1) : ℝ) • (Complex.I * v₁))) 0 := by
      fun_prop
    have hcont_m : ContinuousAt (fun h : ℝ ↦ eγ (s_exit / 2) -
        h • ((TauCeti.Contour.jordanSign Γ₁ u₀ (u_exit + 1) : ℝ) • (Complex.I * v₁))) 0 := by
      fun_prop
    have hz_eq_p : eγ (s_exit / 2) + (0 : ℝ) •
        ((TauCeti.Contour.jordanSign Γ₁ u₀ (u_exit + 1) : ℝ) • (Complex.I * v₁)) =
        eγ (s_exit / 2) := by simp
    have hz_eq_m : eγ (s_exit / 2) - (0 : ℝ) •
        ((TauCeti.Contour.jordanSign Γ₁ u₀ (u_exit + 1) : ℝ) • (Complex.I * v₁)) =
        eγ (s_exit / 2) := by simp
    have hp := (hcont_p.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).eventually
      (by rw [hz_eq_p]; exact hJC.isOpen_jordanInside.mem_nhds h_in_U_half)
    have hm := (hcont_m.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).eventually
      (by rw [hz_eq_m]; exact hJC.isOpen_jordanInside.mem_nhds h_in_U_half)
    exact hp.and hm
  have h_av_img : ∀ {z : ℂ}, z ∈ U → z ∉ C '' Icc 0 2 := fun hzu hzc ↦
    Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_self (C '' Icc 0 2)) hzu hzc
  obtain ⟨h, ⟨h1_in, h1_out⟩, _, ⟨_, hm_U⟩⟩ := (hside₁.and (hside₂.and hev_U)).exists
  rw [hΓ₁_val] at h1_in h1_out
  let j₁ := TauCeti.Contour.jordanSign Γ₁ u₀ (u_exit + 1)
  let j₂ := TauCeti.Contour.jordanSign Γ₂ (u_exit - 1) (u₀ + 2)
  let z_m := eγ (s_exit / 2) - h • ((j₁ : ℝ) • (Complex.I * v₁))
  have hz_not_eγ : ∀ {z : ℂ}, z ∉ Γ₁ '' uIcc u₀ (u_exit + 1) → z ∈ U →
      z ∉ eγ '' Icc 0 s_exit := by
    rintro z hz1 hzU ⟨s, hs, hsz⟩
    subst hsz
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · exact h_av_img hzU ⟨u₀, ⟨hu₀_mem.1.le, by linarith [hu₀_mem.2]⟩, hC_arc0⟩
    · rcases eq_or_lt_of_le hs.2 with rfl | hss
      · exact h_av_img hzU ⟨u_exit, ⟨zero_le_one.trans hu_exit_mem.1, hu_exit_mem.2⟩, hCu_exit⟩
      · apply hz1
        refine ⟨u_exit + 1 - s / s_exit, ?_, ?_⟩
        · rw [uIcc_of_le hΓ₁_lt.le]
          have hdiv_lt : s / s_exit < 1 := (div_lt_one hs_exit_pos).mpr hss
          have hdiv_pos : 0 < s / s_exit := div_pos hs0 hs_exit_pos
          exact ⟨by linarith [hu₀_mem.2, hu_exit_mem.1], by linarith⟩
        · have hdiv_lt : s / s_exit < 1 := (div_lt_one hs_exit_pos).mpr hss
          dsimp only [Γ₁]
          rw [ite_eq_right_iff.mpr (fun _ ↦ False.elim (by linarith [hu_exit_mem.1])),
            ite_eq_right_iff.mpr (fun _ ↦ False.elim (by linarith))]
          congr 1; field_simp [hs_exit_pos.ne']; ring
  have hzm_not_γ : z_m ∉ eγ '' Icc 0 s_exit := by
    apply hz_not_eγ _ hm_U
    intro hm1; apply h1_out
    exact TauCeti.subset_filledHull hm1
  have hw_C_eq : ∀ {z : ℂ}, z ∈ U → (TauCeti.Contour.windingNumber C 0 2 z).re = (j_C : ℝ) := by
    intro z hz
    rw [← Geometry.realWindingNumber_eq_windingNumber_re hC_pc1 hC_cl
        (fun t ht h ↦ h_av_img hz ⟨t, by rwa [← uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)], h⟩)]
    exact Geometry.realWindingNumber_eq_jordanSign_of_mem_filledHull_sdiff (by norm_num)
      hC_pc1 hC_cl hC_inj (by simpa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2), U] using hz)
  have hw_Γ₁_m : (TauCeti.Contour.windingNumber Γ₁ u₀ (u_exit + 1) z_m).re = 0 := by
    have hz_not_img : z_m ∉ Γ₁ '' uIcc u₀ (u_exit + 1) := fun hm ↦
      h1_out (TauCeti.subset_filledHull hm)
    rw [← Geometry.realWindingNumber_eq_windingNumber_re hΓ₁_pc1 hΓ₁_cl
      (fun t ht h ↦ hz_not_img ⟨t, ht, h⟩)]
    exact Geometry.realWindingNumber_eq_zero_of_notMem_filledHull hΓ₁_pc1 hΓ₁_cl h1_out
  classical
  have hw_Γ₂_val : ∀ {z : ℂ}, z ∉ Γ₂ '' uIcc (u_exit - 1) (u₀ + 2) →
      (TauCeti.Contour.windingNumber Γ₂ (u_exit - 1) (u₀ + 2) z).re =
        if z ∈ TauCeti.filledHull (Γ₂ '' uIcc (u_exit - 1) (u₀ + 2)) then (j₂ : ℝ) else 0 := by
    intro z hz
    rw [← Geometry.realWindingNumber_eq_windingNumber_re hΓ₂_pc1 hΓ₂_cl
      (fun t ht h ↦ hz ⟨t, ht, h⟩)]
    split_ifs with hmem
    · exact Geometry.realWindingNumber_eq_jordanSign_of_mem_filledHull_sdiff hΓ₂_lt hΓ₂_pc1
        hΓ₂_cl hΓ₂_inj ⟨hmem, hz⟩
    · exact Geometry.realWindingNumber_eq_zero_of_notMem_filledHull hΓ₂_pc1 hΓ₂_cl hmem
  have hre_sum_m : (TauCeti.Contour.windingNumber Γ₁ u₀ (u_exit + 1) z_m).re +
      (TauCeti.Contour.windingNumber Γ₂ (u_exit - 1) (u₀ + 2) z_m).re =
      (TauCeti.Contour.windingNumber C 0 2 z_m).re := by
    have := congrArg Complex.re (hw_add z_m (h_av_img hm_U) hzm_not_γ)
    simpa using this
  rw [hw_Γ₁_m, zero_add, hw_C_eq hm_U] at hre_sum_m
  classical
  have hj₂_eq_jC : j₂ = j_C := by
    have hz_m_not_Γ₂ : z_m ∉ Γ₂ '' uIcc (u_exit - 1) (u₀ + 2) := by
      intro ⟨t, ht, h⟩
      rw [uIcc_of_le hΓ₂_lt.le] at ht
      by_cases htu : t ≤ u_exit
      · apply hzm_not_γ
        refine ⟨(t - (u_exit - 1)) * s_exit, ⟨mul_nonneg (by linarith [ht.1]) hs_exit_pos.le,
          mul_le_of_le_one_left hs_exit_pos.le (by linarith)⟩, ?_⟩
        simpa [Γ₂, htu] using h
      · have h' : Γ₂ t ∈ C '' Icc 0 2 := by
          dsimp only [Γ₂]; rw [ite_eq_right_iff.mpr (fun hh ↦ False.elim (htu hh))]
          by_cases ht2 : t ≤ 2
          · rw [ite_eq_left_iff.mpr (fun hh ↦ False.elim (hh ht2))]
            exact ⟨t, ⟨zero_le_one.trans (hu_exit_mem.1.trans (not_le.mp htu).le), ht2⟩,
              (hcirc_C_eq t ⟨hu_exit_mem.1.trans (not_le.mp htu).le, ht2⟩).symm⟩
          · rw [ite_eq_right_iff.mpr (fun hh ↦ False.elim (ht2 hh))]
            exact ⟨t - 2, ⟨by linarith [not_le.mp ht2], by linarith [ht.2, hu₀_mem.2]⟩,
              (harc_C_eq (t - 2) ⟨by linarith [not_le.mp ht2], by linarith [ht.2, hu₀_mem.2]⟩).symm⟩
        rw [h] at h'
        exact h_av_img hm_U h'
    rw [hw_Γ₂_val hz_m_not_Γ₂] at hre_sum_m
    by_cases hmem : z_m ∈ TauCeti.filledHull (Γ₂ '' uIcc (u_exit - 1) (u₀ + 2))
    · rw [ite_eq_left_iff.mpr (fun hh ↦ False.elim (hh hmem))] at hre_sum_m
      exact Int.cast_injective hre_sum_m
    · exfalso
      rw [ite_eq_right_iff.mpr (fun hh ↦ False.elim (hmem hh))] at hre_sum_m
      rcases hj_pm with hj | hj <;> simp [j_C, hj] at hre_sum_m
  exact ⟨hΓ₂_pc1, hΓ₂_cl, hΓ₂_inj, hj₂_eq_jC⟩

end PaperLib.Analysis.ODE.MarkusYamabeFdn.JordanContourSplit
