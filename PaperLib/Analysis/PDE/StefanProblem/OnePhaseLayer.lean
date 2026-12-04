/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.OnePhaseStefan.LayerRepresentation
public import PaperLib.Analysis.PDE.StefanProblem.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.PDE.OnePhaseStefan.HeatKernelBounds
import PaperLib.Analysis.PDE.OnePhaseStefan.InitialPotential
import PaperLib.Analysis.PDE.OnePhaseStefan.SingleLayerPotential
import PaperLib.Analysis.PDE.OnePhaseStefan.VolterraContraction
import PaperLib.Analysis.PDE.StefanProblem.InteriorTruncation
import PaperLib.Analysis.PDE.StefanProblem.MaximumPrinciple
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz

/-!
# Global Lipschitz Bounds and Green's Identity Layer Representation for One-Phase Stefan Solutions

This module establishes global interface-gradient and Lipschitz bounds, Green's identity
single-layer potential representation, and finite-horizon Volterra pair extraction for classical
solutions of the 1D one-phase Stefan problem under bounded piecewise-continuous boundary fluxes.

## Main results

- `PaperLib.StefanProblem.onePhaseClassicalSol_global_lipschitz`: uniform interface-gradient and
  global Lipschitz bounds for arbitrary classical one-phase Stefan solutions.
- `PaperLib.StefanProblem.onePhaseClassicalSol_layer_representation`: Green's identity
  layer-potential representation of any normalized classical one-phase Stefan solution.
- `PaperLib.StefanProblem.onePhaseClassicalSol_volterra_pair`: extraction of a finite-horizon
  Volterra pair from any normalized classical one-phase Stefan solution.
- `PaperLib.StefanProblem.isOnePhaseStefanSolution_layer_volterra_pair`: finite-horizon Volterra
  pair and closed-domain layer representation for normalized `PDE.IsOnePhaseStefanSolution` pairs.

## References

- J. R. Cannon, *The One-Dimensional Heat Equation*, Encyclopedia of Mathematics and its
  Applications, Vol. 23, Addison-Wesley, 1984, Ch. 17, Theorems 17.3.1–17.3.2.
- A. Friedman, *Partial Differential Equations of Parabolic Type*, Prentice-Hall, 1964, Ch. 8.
-/

public section

namespace PaperLib.StefanProblem

open Filter MeasureTheory Set Topology intervalIntegral
open PaperLib.PDE
open _root_.StefanProblem

/-! ### 1. Piecewise Flux, Jump Propagation, and Kernel Helpers -/

private theorem flux_to_isPiecewiseContinuousOnIci {q : ℝ → ℝ} {J : Set ℝ}
    (hq : IsBoundedPiecewiseContinuousFlux q J) :
    PDE.IsPiecewiseContinuousOnIci q := by
  intro b hb
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · refine ⟨∅, fun t ht _ ↦ ?_, fun _ ht ↦ (not_lt_of_ge ht.1 ht.2).elim,
      fun _ ht ↦ (not_lt_of_ge ht.2 ht.1).elim⟩
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    rw [ht0]
    exact hq.continuousWithinAt_zero
  · classical
    refine ⟨(hq.jump_locally_finite b hb_pos).toFinset, ?_, ?_, ?_⟩
    · intro t ht htD
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · exact hq.continuousWithinAt_zero
      · have htJ : t ∉ J := fun hJ ↦
          htD ((hq.jump_locally_finite b hb_pos).mem_toFinset.mpr ⟨hJ, ht_pos, ht.2⟩)
        exact hq.continuousWithinAt_compl t ⟨ht.1, htJ⟩
    · intro t ht
      by_cases htJ : t ∈ J
      · exact hq.exists_right_limit t htJ
      · refine ⟨q t, (hq.continuousWithinAt_compl t ⟨ht.1, htJ⟩).tendsto.mono_left ?_⟩
        exact nhdsWithin_mono t fun r hr ↦ ht.1.trans (le_of_lt hr)
    · intro t ht
      by_cases htJ : t ∈ J
      · exact hq.exists_left_limit t htJ
      · exact ⟨q t, (hq.continuousAt_compl ⟨ht.1, htJ⟩).tendsto.mono_left nhdsWithin_le_nhds⟩

private lemma propagate_monotone_across_jumps {J : Set ℝ}
    (hJ : ∀ T_max > 0, (J ∩ Ioc 0 T_max).Finite) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0))
    (hf_diff : ∀ t ∈ Ioi 0 \ J, DifferentiableAt ℝ f t)
    (hf_deriv : ∀ t ∈ Ioi 0 \ J, 0 ≤ deriv f t) :
    MonotoneOn f (Ici 0) := by
  intro t₁ ht₁ t₂ _ ht₁₂
  rcases eq_or_lt_of_le ht₁₂ with rfl | hlt
  · exact le_rfl
  classical
  let F₀ : Finset ℝ := (hJ t₂ (lt_of_le_of_lt ht₁ hlt)).toFinset
  let S : ℝ → Finset ℝ := fun a ↦ F₀.filter fun r ↦ a < r ∧ r < t₂
  have hmemS : ∀ {a r : ℝ}, t₁ ≤ a → (r ∈ S a ↔ r ∈ J ∧ a < r ∧ r < t₂) := fun ha ↦ by
    simp only [S, Finset.mem_filter, F₀, Finite.mem_toFinset, mem_inter_iff, mem_Ioc]
    exact ⟨fun ⟨⟨hrJ, _⟩, har, hrt⟩ ↦ ⟨hrJ, har, hrt⟩,
      fun ⟨hrJ, har, hrt⟩ ↦ ⟨⟨hrJ, lt_of_le_of_lt (ht₁.trans ha) har, hrt.le⟩, har, hrt⟩⟩
  have hstep : ∀ a b : ℝ, t₁ ≤ a → a < b → Ioo a b ⊆ Ioi 0 \ J → f a ≤ f b := by
    intro a b ha hab hsub
    have hmono : MonotoneOn f (Icc a b) :=
      monotoneOn_of_deriv_nonneg (convex_Icc a b)
        (hf_cont.mono fun r hr ↦ ht₁.trans (ha.trans hr.1))
        (fun r hr ↦ by
          rw [interior_Icc] at hr
          exact (hf_diff r (hsub hr)).differentiableWithinAt)
        (fun r hr ↦ by
          rw [interior_Icc] at hr
          exact hf_deriv r (hsub hr))
    exact hmono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
  suffices hrec : ∀ n : ℕ, ∀ a : ℝ, t₁ ≤ a → a ≤ t₂ → f t₁ ≤ f a → (S a).card = n →
      f t₁ ≤ f t₂ from hrec (S t₁).card t₁ le_rfl hlt.le le_rfl rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a ha₁ hat₂ hfa hcard
    rcases eq_or_lt_of_le hat₂ with rfl | ha_lt
    · exact hfa
    rcases (S a).eq_empty_or_nonempty with hemp | hne
    · refine hfa.trans (hstep a t₂ ha₁ ha_lt fun r hr ↦ ⟨lt_of_le_of_lt (ht₁.trans ha₁) hr.1, ?_⟩)
      exact fun hrJ ↦ Finset.notMem_empty r (hemp ▸ (hmemS ha₁).mpr ⟨hrJ, hr.1, hr.2⟩)
    · let tm := (S a).min' hne
      obtain ⟨_, hatm, htmt₂⟩ := (hmemS ha₁).mp ((S a).min'_mem hne)
      have hsub_atm : Ioo a tm ⊆ Ioi 0 \ J := fun r hr ↦
        ⟨lt_of_le_of_lt (ht₁.trans ha₁) hr.1, fun hrJ ↦
          not_le_of_gt hr.2 ((S a).min'_le r ((hmemS ha₁).mpr ⟨hrJ, hr.1, hr.2.trans htmt₂⟩))⟩
      have hftm : f t₁ ≤ f tm := hfa.trans (hstep a tm ha₁ hatm hsub_atm)
      have hssub : S tm ⊂ S a := Finset.ssubset_iff_subset_ne.mpr
        ⟨fun r hr ↦ by
          obtain ⟨hrJ, htmr, hrt₂⟩ := (hmemS (ha₁.trans hatm.le)).mp hr
          exact (hmemS ha₁).mpr ⟨hrJ, hatm.trans htmr, hrt₂⟩,
        fun heq ↦ by
          have hmem : tm ∈ S tm := heq ▸ (S a).min'_mem hne
          exact lt_irrefl tm ((hmemS (ha₁.trans hatm.le)).mp hmem).2.1⟩
      exact ih (S tm).card (hcard ▸ Finset.card_lt_card hssub) tm (ha₁.trans hatm.le) htmt₂.le
        hftm rfl

private lemma eq_const_on_Icc_of_eq_on_jumpFree_Icc {J : Set ℝ} {Φ : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hJ : ∀ T_max > 0, (J ∩ Ioc 0 T_max).Finite)
    (hΦ_cont : ContinuousOn Φ (Icc 0 t))
    (heq : ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ < t₂ → t₂ < t → Icc t₁ t₂ ⊆ Ioi 0 \ J → Φ t₂ = Φ t₁) :
    ∀ τ ∈ Icc 0 t, Φ τ = Φ 0 := by
  let Φ_ext : ℝ → ℝ := fun τ ↦ Φ (min τ t)
  have hΦ_ext_cont : ContinuousOn Φ_ext (Ici 0) :=
    hΦ_cont.comp (continuous_id.min continuous_const).continuousOn
      fun τ hτ ↦ ⟨le_min hτ ht, min_le_right τ t⟩
  have hJ' : ∀ T_max > 0, ((J ∪ {t}) ∩ Ioc 0 T_max).Finite := fun T_max hT ↦ by
    rw [union_inter_distrib_right]
    exact (hJ T_max hT).union ((finite_singleton t).inter_of_left _)
  have hconst := eq_const_on_Ici_of_eq_on_jumpFree_Icc hJ' hΦ_ext_cont fun t₁ t₂ ht₁ ht₁₂ hsub ↦ by
    have hnot : t ∉ Icc t₁ t₂ := fun ht_mem ↦ (hsub ht_mem).2 (Or.inr rfl)
    rcases lt_or_ge t₂ t with ht₂_lt | ht_le₂
    · have hsubJ : Icc t₁ t₂ ⊆ Ioi 0 \ J :=
        fun r hr ↦ ⟨(hsub hr).1, fun hrJ ↦ (hsub hr).2 (Or.inl hrJ)⟩
      dsimp only [Φ_ext]
      rw [min_eq_left ht₂_lt.le, min_eq_left (ht₁₂.trans ht₂_lt).le]
      exact heq t₁ t₂ ht₁ ht₁₂ ht₂_lt hsubJ
    · have ht_lt₁ : t < t₁ := by
        by_contra h
        exact hnot ⟨le_of_not_gt h, ht_le₂⟩
      dsimp only [Φ_ext]
      rw [min_eq_right ht_le₂, min_eq_right ht_lt₁.le]
  intro τ hτ
  have h := hconst τ hτ.1
  dsimp only [Φ_ext] at h
  rwa [min_eq_left hτ.2, min_eq_left ht] at h

private lemma initPotential_eq_sum_kernel_Icc {b ε : ℝ} {f : ℝ → ℝ}
    (hb : 0 ≤ b) (hε : 0 < ε) (hf : ContinuousOn f (Icc 0 b)) (hbc : f b = 0) (x : ℝ) :
    initPotential b f x ε =
      ∫ ξ in (0 : ℝ)..b, (causalHeatKernel (x - ξ) ε + causalHeatKernel (x + ξ) ε) * f ξ := by
  rw [initPotential_eq_intervalIntegral hb hf hbc x hε]
  have hev_cont : Continuous (evenSupportExt b f) := continuous_evenSupportExt hb hf hbc
  have hker_m : Continuous (fun z : ℝ ↦ causalHeatKernel (x - z) ε) :=
    continuous_iff_continuousAt.mpr fun z ↦
      (continuousAt_causalHeatKernel_of_pos (x - z) hε).1.comp_of_eq
        (f := fun w : ℝ ↦ (x - w, ε)) (by fun_prop) rfl
  have hker_p : Continuous (fun z : ℝ ↦ causalHeatKernel (x + z) ε) :=
    continuous_iff_continuousAt.mpr fun z ↦
      (continuousAt_causalHeatKernel_of_pos (x + z) hε).1.comp_of_eq
        (f := fun w : ℝ ↦ (x + w, ε)) (by fun_prop) rfl
  have hc_ev : Continuous (fun z ↦ causalHeatKernel (x - z) ε * evenSupportExt b f z) :=
    hker_m.mul hev_cont
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc_ev.intervalIntegrable (-b) 0)
    (hc_ev.intervalIntegrable 0 b)]
  have hneg : (∫ z in (-b)..(0 : ℝ), causalHeatKernel (x - z) ε * evenSupportExt b f z) =
      ∫ ξ in (0 : ℝ)..b, causalHeatKernel (x + ξ) ε * f ξ := by
    have hcomp := intervalIntegral.integral_comp_neg
      (fun z ↦ causalHeatKernel (x - z) ε * evenSupportExt b f z) (a := 0) (b := b)
    rw [neg_zero] at hcomp; rw [← hcomp]
    exact intervalIntegral.integral_congr fun ξ hξ ↦ by
      rw [uIcc_of_le hb] at hξ
      rw [sub_neg_eq_add, evenSupportExt_neg, evenSupportExt_of_mem_Icc f hξ]
  have hpos : (∫ z in (0 : ℝ)..b, causalHeatKernel (x - z) ε * evenSupportExt b f z) =
      ∫ ξ in (0 : ℝ)..b, causalHeatKernel (x - ξ) ε * f ξ :=
    intervalIntegral.integral_congr fun ξ hξ ↦ by
      rw [uIcc_of_le hb] at hξ; rw [evenSupportExt_of_mem_Icc f hξ]
  rw [hneg, hpos, add_comm,
    ← intervalIntegral.integral_add
      ((show ContinuousOn (fun ξ ↦ causalHeatKernel (x - ξ) ε * f ξ) (Icc 0 b) from
        hker_m.continuousOn.mul hf).intervalIntegrable_of_Icc hb)
      ((show ContinuousOn (fun ξ ↦ causalHeatKernel (x + ξ) ε * f ξ) (Icc 0 b) from
        hker_p.continuousOn.mul hf).intervalIntegrable_of_Icc hb)]
  exact intervalIntegral.integral_congr fun ξ _ ↦ by ring

/-! ### 2. Global Lipschitz Bound for Arbitrary Classical Solutions -/

/-- Global interface-gradient and Lipschitz bounds for any classical one-phase Stefan solution:
if `T₀ ∈ C¹([0, s₀])` satisfies `T_m ≤ T₀` on `[0, s₀]`, `T₀(s₀) = T_m`, and `|T₀'| ≤ G` on
`[0, s₀]`, and `0 ≤ q_c ≤ qBar` is bounded piecewise continuous with jump set `J`, then with
`K = max (qBar / k) G` one has `-K ≤ ∂_x^{rel} T(s(t), t) ≤ 0` and `0 ≤ s'(t) ≤ β K` on
`(0, ∞) \ J`, and `s` is globally `(β K)`-Lipschitz and nondecreasing on `[0, ∞)`. -/
theorem onePhaseClassicalSol_global_lipschitz
    {M : OnePhaseMaterial} {s₀ G qBar : ℝ}
    {T₀ q_c : ℝ → ℝ} {J : Set ℝ} {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hs₀ : 0 < s₀)
    (hsol : IsOnePhaseClassicalSol M s₀ T₀ q_c J T s)
    (hT₀_c1 : ContDiffOn ℝ 1 T₀ (Icc 0 s₀))
    (hT₀_ge : ∀ x ∈ Icc 0 s₀, M.meltingTemp ≤ T₀ x)
    (hT₀_s₀ : T₀ s₀ = M.meltingTemp)
    (hG : ∀ x ∈ Icc 0 s₀, |derivWithin T₀ (Icc 0 s₀) x| ≤ G)
    (hqc_flux : IsBoundedPiecewiseContinuousFlux q_c J)
    (hqc_nonneg : ∀ t ≥ 0, 0 ≤ q_c t)
    (hqBar : ∀ t ≥ 0, q_c t ≤ qBar) :
    let K : ℝ := max (qBar / M.conductivity) G
    (∀ t ∈ Ioi 0 \ J,
      -K ≤ derivWithin (fun y ↦ T y t) (Icc 0 (s t)) (s t) ∧
        derivWithin (fun y ↦ T y t) (Icc 0 (s t)) (s t) ≤ 0 ∧
        0 ≤ deriv s t ∧ deriv s t ≤ M.stefanCoeff * K) ∧
    (∀ t₁ ≥ 0, ∀ t₂ ≥ 0, t₁ ≤ t₂ →
      0 ≤ s t₂ - s t₁ ∧ s t₂ - s t₁ ≤ M.stefanCoeff * K * (t₂ - t₁)) ∧
    (∀ t₁ ≥ 0, ∀ t₂ ≥ 0, |s t₁ - s t₂| ≤ M.stefanCoeff * K * |t₁ - t₂|) := by
  dsimp only
  set K : ℝ := max (qBar / M.conductivity) G
  have hG_nn : 0 ≤ G := (abs_nonneg _).trans (hG 0 (left_mem_Icc.mpr hs₀.le))
  have hqBar_nn : 0 ≤ qBar := (hqc_nonneg 0 le_rfl).trans (hqBar 0 le_rfl)
  have hT₀_bar : ∀ x ∈ Icc 0 s₀,
      M.meltingTemp ≤ T₀ x ∧ T₀ x ≤ (G * s₀) * (1 - x / s₀) + M.meltingTemp := fun x hx ↦ by
    refine ⟨hT₀_ge x hx, ?_⟩
    have hmv := (convex_Icc 0 s₀).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := T₀) (f' := derivWithin T₀ (Icc 0 s₀)) (C := G)
      (fun y hy ↦ (hT₀_c1.differentiableOn one_ne_zero y hy).hasDerivWithinAt)
      (fun y hy ↦ by rw [Real.norm_eq_abs]; exact hG y hy) (right_mem_Icc.mpr hs₀.le) hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hT₀_s₀, abs_of_nonpos (sub_nonpos.mpr hx.2)] at hmv
    have hle : T₀ x - M.meltingTemp ≤ G * (s₀ - x) := (le_abs_self _).trans (by linarith)
    have hid : (G * s₀) * (1 - x / s₀) = G * (s₀ - x) := by field_simp [hs₀.ne']
    linarith
  have hbar := onePhase_linear_upper_barrier (dT₀ := G * s₀) (qBar := qBar) hsol
    hqc_flux.jump_locally_finite (mul_nonneg hG_nn hs₀.le) hqBar_nn hT₀_bar
    (fun t ht ↦ ⟨hqc_nonneg t ht.1.le, hqBar t ht.1.le⟩)
  rw [mul_div_cancel_right₀ G hs₀.ne'] at hbar
  have hderiv : ∀ t ∈ Ioi 0 \ J,
      -K ≤ derivWithin (fun y ↦ T y t) (Icc 0 (s t)) (s t) ∧
        derivWithin (fun y ↦ T y t) (Icc 0 (s t)) (s t) ≤ 0 ∧
        0 ≤ deriv s t ∧ deriv s t ≤ M.stefanCoeff * K := fun t ht ↦ by
    have hs_pos : 0 < s t := hsol.interface_pos t ht.1.le
    have hmem_s : s t ∈ Icc 0 (s t) := right_mem_Icc.mpr hs_pos.le
    have hdiff := hsol.temp_diffOn_space_compl t ht (s t) hmem_s
    have hne : (𝓝[Icc 0 (s t) \ {s t}] (s t)).NeBot :=
      accPt_principal_iff_nhdsWithin.mp
        (uniqueDiffWithinAt_iff_accPt.mp (uniqueDiffOn_Icc hs_pos (s t) hmem_s))
    have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hdiff.hasDerivWithinAt
    have hlo : -K ≤ derivWithin (fun y ↦ T y t) (Icc 0 (s t)) (s t) :=
      ge_of_tendsto hslope (Filter.Eventually.mono self_mem_nhdsWithin fun y hy ↦ by
        rw [slope_def_field, hsol.temp_interface t ht.1,
          le_div_iff_of_neg (sub_neg.mpr (lt_of_le_of_ne hy.1.2 hy.2))]
        linarith [(hbar t ht.1.le y hy.1).2])
    have hhi : derivWithin (fun y ↦ T y t) (Icc 0 (s t)) (s t) ≤ 0 :=
      le_of_tendsto hslope (Filter.Eventually.mono self_mem_nhdsWithin fun y hy ↦ by
        rw [slope_def_field, hsol.temp_interface t ht.1]
        exact div_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr (hbar t ht.1.le y hy.1).1) (sub_neg.mpr (lt_of_le_of_ne hy.1.2 hy.2)).le)
    have hβ := M.stefanCoeff_pos; have hds := hsol.deriv_interface_eq ht
    exact ⟨hlo, hhi, by nlinarith, by nlinarith⟩
  have hmono_s : MonotoneOn s (Ici 0) :=
    propagate_monotone_across_jumps hqc_flux.jump_locally_finite hsol.interface_continuousOn
      hsol.interface_differentiable_compl fun t ht ↦ (hderiv t ht).2.2.1
  have hmono_sub : MonotoneOn (fun t ↦ M.stefanCoeff * K * t - s t) (Ici 0) :=
    propagate_monotone_across_jumps hqc_flux.jump_locally_finite
      ((continuousOn_const.mul continuousOn_id).sub hsol.interface_continuousOn)
      (fun t ht ↦ (differentiableAt_id.const_mul _).sub (hsol.interface_differentiable_compl t ht))
      fun t ht ↦ by
        have hd : HasDerivAt (fun r ↦ M.stefanCoeff * K * r - s r)
            (M.stefanCoeff * K - deriv s t) t :=
          ((hasDerivAt_id t).const_mul (M.stefanCoeff * K) |>.congr_deriv (mul_one _)).sub
            (hsol.interface_differentiable_compl t ht).hasDerivAt
        rw [hd.deriv]; linarith [(hderiv t ht).2.2.2]
  have hinc : ∀ t₁ ≥ 0, ∀ t₂ ≥ 0, t₁ ≤ t₂ →
      0 ≤ s t₂ - s t₁ ∧ s t₂ - s t₁ ≤ M.stefanCoeff * K * (t₂ - t₁) := fun t₁ ht₁ t₂ ht₂ ht₁₂ ↦
    ⟨sub_nonneg.mpr (hmono_s ht₁ ht₂ ht₁₂), by linarith [hmono_sub ht₁ ht₂ ht₁₂]⟩
  refine ⟨hderiv, hinc, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  rcases le_total t₁ t₂ with hle | hle
  · obtain ⟨h1, h2⟩ := hinc t₁ ht₁ t₂ ht₂ hle
    rwa [abs_sub_comm, abs_of_nonneg h1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  · obtain ⟨h1, h2⟩ := hinc t₂ ht₂ t₁ ht₁ hle
    rwa [abs_of_nonneg h1, abs_of_nonneg (sub_nonneg.mpr hle)]

/-! ### 3. Core Normalized Structure for Green's Identity and Volterra Extraction -/

/-- Normalized (`α = β = k = 1`, `T_m = 0`) classical solution core on `[0, T]` without requiring
up-to-the-boundary `C^{2,1}` smooth-flux regularity, shared between arbitrary classical solutions
and Volterra-constructed solutions. -/
private structure NormalizedCoreSol (T s₀ L Mv : ℝ) (u₀ q : ℝ → ℝ) (J : Set ℝ)
    (u : ℝ → ℝ → ℝ) (s : ℝ → ℝ) : Prop where
  s_init : s 0 = s₀
  s_pos : ∀ t ∈ Icc 0 T, 0 < s t
  s_cont : ContinuousOn s (Icc 0 T)
  s_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, |s t₁ - s t₂| ≤ L * |t₁ - t₂|
  s_diff : ∀ t ∈ Ioc 0 T \ J, DifferentiableAt ℝ s t
  s_deriv_cont : ContinuousOn (deriv s) (Ioc 0 T \ J)
  u_cont : ContinuousOn (Function.uncurry u) {p : ℝ × ℝ | p.2 ∈ Icc 0 T ∧ p.1 ∈ Icc 0 (s p.2)}
  u_init : ∀ x ∈ Icc 0 s₀, u x 0 = u₀ x
  u_iface : ∀ t ∈ Ioc 0 T, u (s t) t = 0
  u_dx : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 (s t), DifferentiableAt ℝ (fun y ↦ u y t) x
  u_dxx : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 (s t), DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x
  u_dt : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 (s t), DifferentiableAt ℝ (fun τ ↦ u x τ) t
  u_dxx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ u y p.2)) p.1)
    {p : ℝ × ℝ | p.2 ∈ Ioc 0 T ∧ p.1 ∈ Ioo 0 (s p.2)}
  u_dt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ u p.1 τ) p.2)
    {p : ℝ × ℝ | p.2 ∈ Ioc 0 T ∧ p.1 ∈ Ioo 0 (s p.2)}
  u_heat : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 (s t),
    deriv (fun τ ↦ u x τ) t = deriv (deriv (fun y ↦ u y t)) x
  u_dw_eq : ∀ t ∈ Ioc 0 T \ J, ∀ x ∈ Ioo 0 (s t),
    derivWithin (fun y ↦ u y t) (Icc 0 (s t)) x = deriv (fun y ↦ u y t) x
  u_dw_cont : ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun y ↦ u y p.2) (Icc 0 (s p.2)) p.1)
    {p : ℝ × ℝ | p.2 ∈ Ioc 0 T \ J ∧ p.1 ∈ Icc 0 (s p.2)}
  left_neumann : ∀ t ∈ Ioc 0 T \ J, -derivWithin (fun y ↦ u y t) (Icc 0 (s t)) 0 = q t
  stefan_cond : ∀ t ∈ Ioc 0 T \ J,
    HasDerivAt s (-derivWithin (fun y ↦ u y t) (Icc 0 (s t)) (s t)) t
  v_bdd : ∀ t ∈ Ioc 0 T \ J, |derivWithin (fun y ↦ u y t) (Icc 0 (s t)) (s t)| ≤ Mv

private lemma isCompact_coreTrapezoid {t₁ t₂ : ℝ} {s : ℝ → ℝ} (ht₁₂ : t₁ ≤ t₂)
    (hs_cont : ContinuousOn s (Icc t₁ t₂)) :
    IsCompact {p : ℝ × ℝ | p.2 ∈ Icc t₁ t₂ ∧ p.1 ∈ Icc 0 (s p.2)} := by
  obtain ⟨tM, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht₁₂) hs_cont
  let g : ℝ → ℝ := fun t ↦ s (max t₁ (min t₂ t))
  have hg_cont : Continuous g :=
    hs_cont.comp_continuous (by fun_prop) fun _ ↦ ⟨le_max_left _ _, max_le ht₁₂ (min_le_left _ _)⟩
  have heq : {p : ℝ × ℝ | p.2 ∈ Icc t₁ t₂ ∧ p.1 ∈ Icc 0 (s p.2)} =
      (Icc 0 (s tM) ×ˢ Icc t₁ t₂) ∩ {p : ℝ × ℝ | p.1 ≤ g p.2} := by
    ext p
    have hge : p.2 ∈ Icc t₁ t₂ → g p.2 = s p.2 := fun hp ↦ by
      simp only [g, min_eq_right hp.2, max_eq_right hp.1]
    exact ⟨fun ⟨hp2, hp1⟩ ↦ ⟨⟨⟨hp1.1, hp1.2.trans (hmax hp2)⟩, hp2⟩,
        show p.1 ≤ g p.2 by rw [hge hp2]; exact hp1.2⟩,
      fun ⟨⟨⟨hp0, _⟩, hp2⟩, hple⟩ ↦
        ⟨hp2, hp0, show p.1 ≤ s p.2 by rw [← hge hp2]; exact hple⟩⟩
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_fst (hg_cont.comp continuous_snd))

private lemma normalizedCoreSol_v_meas_bdd {T s₀ L Mv : ℝ} {u₀ q : ℝ → ℝ} {J : Set ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hq_flux : IsBoundedPiecewiseContinuousFlux q J)
    (hcore : NormalizedCoreSol T s₀ L Mv u₀ q J u s) :
    let v : ℝ → ℝ := Set.indicator (Ioc 0 T \ J)
      (fun τ ↦ derivWithin (fun y ↦ u y τ) (Icc 0 (s τ)) (s τ))
    AEStronglyMeasurable v (volume.restrict (Ioc 0 T)) ∧
      (∀ τ ∈ Icc 0 T, |v τ| ≤ max Mv 0) ∧
      (∀ t ∈ Ioc 0 T \ J, ContinuousWithinAt v (Icc 0 T) t) := by
  dsimp only
  let v : ℝ → ℝ := Set.indicator (Ioc 0 T \ J)
    (fun τ ↦ derivWithin (fun y ↦ u y τ) (Icc 0 (s τ)) (s τ))
  have hv_eq_neg : ∀ τ ∈ Ioc 0 T \ J, v τ = -deriv s τ := fun τ hτ ↦ by
    dsimp only [v]
    rw [Set.indicator_of_mem hτ, (hcore.stefan_cond τ hτ).deriv, neg_neg]
  have hv_cont_compl : ∀ t ∈ Ioc 0 T \ J, ContinuousWithinAt v (Icc 0 T) t := by
    intro t ht
    have hopen : IsOpen (Ioi 0 \ J) := hq_flux.isOpen_Ioi_sdiff
    have hmem_open : Ioi 0 \ J ∈ 𝓝 t := hopen.mem_nhds ⟨ht.1.1, ht.2⟩
    have hc_ds : ContinuousWithinAt (fun τ ↦ -deriv s τ) (Icc 0 T) t := by
      have h1 : ContinuousWithinAt (fun τ ↦ -deriv s τ) (Ioc 0 T \ J) t :=
        (hcore.s_deriv_cont t ht).neg
      refine h1.mono_of_mem_nhdsWithin ?_
      refine Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds hmem_open)) fun τ ⟨hτ_icc, hτ_open⟩ ↦ ⟨⟨hτ_open.1, hτ_icc.2⟩, hτ_open.2⟩
    refine hc_ds.congr_of_eventuallyEq ?_ (hv_eq_neg t ht)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hmem_open] with τ hτ_icc hτ_open
    exact hv_eq_neg τ ⟨⟨hτ_open.1, hτ_icc.2⟩, hτ_open.2⟩
  have hv_meas : StronglyMeasurable v := by
    refine StronglyMeasurable.of_countable_not_continuousAt
      (((hq_flux.jump_countable.insert 0).insert T).mono fun t ht ↦ ?_)
    by_contra hnot
    simp only [mem_insert_iff, not_or] at hnot
    rcases hnot with ⟨htT, ht0, htJ⟩
    apply ht
    rcases lt_or_gt_of_ne ht0 with hlt0 | hgt0
    · have hev : v =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hlt0] with τ hτ
        exact Set.indicator_of_notMem (fun h : τ ∈ Ioc 0 T \ J ↦ not_lt_of_ge hτ.le h.1.1) _
      exact continuousAt_const.congr hev.symm
    · rcases lt_or_gt_of_ne htT with hltT | hgtT
      · exact (hv_cont_compl t ⟨⟨hgt0, hltT.le⟩, htJ⟩).continuousAt (Icc_mem_nhds hgt0 hltT)
      · have hev : v =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Ioi_mem_nhds hgtT] with τ hτ
          exact Set.indicator_of_notMem (fun h : τ ∈ Ioc 0 T \ J ↦ not_lt_of_ge h.1.2 hτ) _
        exact continuousAt_const.congr hev.symm
  refine ⟨hv_meas.aestronglyMeasurable, fun τ _ ↦ ?_, hv_cont_compl⟩
  by_cases hτ : τ ∈ Ioc 0 T \ J
  · rw [Set.indicator_of_mem hτ]
    exact (hcore.v_bdd τ hτ).trans (le_max_left Mv 0)
  · rw [Set.indicator_of_notMem hτ, abs_zero]
    exact le_max_right Mv 0

/-! ### 4. Green's Identity Layer Representation -/

private lemma green_identity_eps_core {T s₀ L Mv : ℝ} {u₀ q : ℝ → ℝ} {J : Set ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hs₀ : 0 < s₀) (hq_flux : IsBoundedPiecewiseContinuousFlux q J)
    (hcore : NormalizedCoreSol T s₀ L Mv u₀ q J u s)
    {t x ε : ℝ} (ht : t ∈ Ioc 0 T) (hε : 0 < ε) :
    let v : ℝ → ℝ := Set.indicator (Ioc 0 T \ J)
      (fun τ ↦ derivWithin (fun y ↦ u y τ) (Icc 0 (s τ)) (s τ))
    let GN : ℝ → ℝ → ℝ := fun ξ τ ↦
      causalHeatKernel (x - ξ) (t + ε - τ) + causalHeatKernel (x + ξ) (t + ε - τ)
    (∫ ξ in (0 : ℝ)..(s t), u ξ t * GN ξ t) =
      (∫ ξ in (0 : ℝ)..s₀, u₀ ξ * GN ξ 0) +
      2 * (∫ τ in (0 : ℝ)..t, causalHeatKernel x (t + ε - τ) * q τ) +
      (∫ τ in (0 : ℝ)..t, GN (s τ) τ * v τ) := by
  dsimp only
  let v : ℝ → ℝ := Set.indicator (Ioc 0 T \ J)
    (fun τ ↦ derivWithin (fun y ↦ u y τ) (Icc 0 (s τ)) (s τ))
  let GN : ℝ → ℝ → ℝ := fun ξ τ ↦
    causalHeatKernel (x - ξ) (t + ε - τ) + causalHeatKernel (x + ξ) (t + ε - τ)
  let GNx : ℝ → ℝ → ℝ := fun ξ τ ↦
    -causalHeatKernelX (x - ξ) (t + ε - τ) + causalHeatKernelX (x + ξ) (t + ε - τ)
  let GNxx : ℝ → ℝ → ℝ := fun ξ τ ↦
    causalHeatKernelXX (x - ξ) (t + ε - τ) + causalHeatKernelXX (x + ξ) (t + ε - τ)
  have ht_pos : 0 < t := ht.1
  have htT : t ≤ T := ht.2
  have hsub_t : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right htT
  have harg_m : Continuous (fun p : ℝ × ℝ ↦ (x - p.1, t + ε - p.2)) := by fun_prop
  have harg_p : Continuous (fun p : ℝ × ℝ ↦ (x + p.1, t + ε - p.2)) := by fun_prop
  have hGN_cont : ContinuousOn (Function.uncurry GN) (univ ×ˢ Icc 0 t) := fun ⟨ξ₀, τ₀⟩ ⟨_, hτ₀⟩ ↦
    (((continuousAt_causalHeatKernel_of_pos (x - ξ₀) (by linarith [hτ₀.2])).1.comp_of_eq
        harg_m.continuousAt rfl).add
      ((continuousAt_causalHeatKernel_of_pos (x + ξ₀) (by linarith [hτ₀.2])).1.comp_of_eq
        harg_p.continuousAt rfl)).continuousWithinAt
  have hGNx_cont : ContinuousOn (Function.uncurry GNx) (univ ×ˢ Icc 0 t) := fun ⟨ξ₀, τ₀⟩ ⟨_, hτ₀⟩ ↦
    (((continuousAt_causalHeatKernel_of_pos (x - ξ₀) (by linarith [hτ₀.2])).2.1.comp_of_eq
        harg_m.continuousAt rfl).neg.add
      ((continuousAt_causalHeatKernel_of_pos (x + ξ₀) (by linarith [hτ₀.2])).2.1.comp_of_eq
        harg_p.continuousAt rfl)).continuousWithinAt
  have hGNxx_cont : ContinuousOn (Function.uncurry GNxx) (univ ×ˢ Icc 0 t) :=
    fun ⟨ξ₀, τ₀⟩ ⟨_, hτ₀⟩ ↦
      (((continuousAt_causalHeatKernel_of_pos (x - ξ₀) (by linarith [hτ₀.2])).2.2.comp_of_eq
          harg_m.continuousAt rfl).add
        ((continuousAt_causalHeatKernel_of_pos (x + ξ₀) (by linarith [hτ₀.2])).2.2.comp_of_eq
          harg_p.continuousAt rfl)).continuousWithinAt
  have hGN_dx : ∀ ξ τ : ℝ, HasDerivAt (fun y ↦ GN y τ) (GNx ξ τ) ξ := fun ξ τ ↦
    (((hasDerivAt_causalHeatKernel_x (x - ξ) (t + ε - τ)).comp ξ
        ((hasDerivAt_id' ξ).const_sub x)).congr_deriv (by ring)).add
      (((hasDerivAt_causalHeatKernel_x (x + ξ) (t + ε - τ)).comp ξ
        ((hasDerivAt_id' ξ).const_add x)).congr_deriv (by ring))
  have hGNx_dx : ∀ ξ τ : ℝ, HasDerivAt (fun y ↦ GNx y τ) (GNxx ξ τ) ξ := fun ξ τ ↦
    ((((hasDerivAt_causalHeatKernelX_x (x - ξ) (t + ε - τ)).comp ξ
        ((hasDerivAt_id' ξ).const_sub x)).neg).congr_deriv (by ring)).add
      (((hasDerivAt_causalHeatKernelX_x (x + ξ) (t + ε - τ)).comp ξ
        ((hasDerivAt_id' ξ).const_add x)).congr_deriv (by ring))
  have hGN_dt : ∀ ξ : ℝ, ∀ τ ∈ Icc 0 t, HasDerivAt (fun r ↦ GN ξ r) (-GNxx ξ τ) τ :=
    fun ξ τ hτ ↦
      (((hasDerivAt_causalHeatKernel_t_pos (x - ξ) (by linarith [hτ.2])).comp τ
          ((hasDerivAt_id' τ).const_sub (t + ε))).add
        ((hasDerivAt_causalHeatKernel_t_pos (x + ξ) (by linarith [hτ.2])).comp τ
          ((hasDerivAt_id' τ).const_sub (t + ε)))).congr_deriv
        (by dsimp only [GNxx]; ring)
  have hGN_zero : ∀ τ : ℝ, GN 0 τ = 2 * causalHeatKernel x (t + ε - τ) := fun τ ↦ by
    dsimp only [GN]; rw [sub_zero, add_zero]; ring
  have hGNx_zero : ∀ τ : ℝ, GNx 0 τ = 0 := fun τ ↦ by
    dsimp only [GNx]; rw [sub_zero, add_zero]; ring
  obtain ⟨hv_meas, hv_bdd, _⟩ := normalizedCoreSol_v_meas_bdd hq_flux hcore
  obtain ⟨qBar, _, hqBar⟩ := hq_flux.exists_bound
  have hq_meas_T : AEStronglyMeasurable q (volume.restrict (Ioc 0 T)) :=
    aestronglyMeasurable_of_isPiecewiseContinuousOnIci (flux_to_isPiecewiseContinuousOnIci hq_flux)
      (ht_pos.le.trans htT)
  have hint_q : IntervalIntegrable (fun τ ↦ 2 * (causalHeatKernel x (t + ε - τ) * q τ))
      volume 0 t := by
    have h0 := (intervalIntegrable_curveKernel_mul (γ := fun _ ↦ 0) le_rfl ht_pos.le htT
      continuousOn_const hq_meas_T (fun τ hτ ↦ hqBar τ hτ.1) x (t + ε)).const_mul 2
    simpa only [sub_zero] using h0
  have hint_v : IntervalIntegrable (fun τ ↦ GN (s τ) τ * v τ) volume 0 t := by
    have hneg_s : ContinuousOn (fun τ ↦ -s τ) (Icc 0 T) := hcore.s_cont.neg
    have h1 := intervalIntegrable_curveKernel_mul le_rfl ht_pos.le htT hcore.s_cont
      hv_meas hv_bdd x (t + ε)
    have h2 := intervalIntegrable_curveKernel_mul (γ := fun τ ↦ -s τ) le_rfl ht_pos.le htT hneg_s
      hv_meas hv_bdd x (t + ε)
    have heq : (fun τ ↦ causalHeatKernel (x - s τ) (t + ε - τ) * v τ +
        causalHeatKernel (x - -s τ) (t + ε - τ) * v τ) = fun τ ↦ GN (s τ) τ * v τ :=
      funext fun τ ↦ by dsimp only [GN]; rw [sub_neg_eq_add]; ring
    exact heq ▸ h1.add h2
  let H₀ : ℝ → ℝ := fun τ ↦ 2 * (causalHeatKernel x (t + ε - τ) * q τ) + GN (s τ) τ * v τ
  have hint_H₀ : IntervalIntegrable H₀ volume 0 t := hint_q.add hint_v
  let Φ : ℝ → ℝ := fun τ ↦ (∫ ξ in (0 : ℝ)..(s τ), u ξ τ * GN ξ τ) - ∫ r in (0 : ℝ)..τ, H₀ r
  have hΦ_cont : ContinuousOn Φ (Icc 0 t) := by
    have h1 : ContinuousOn (fun τ ↦ ∫ ξ in (0 : ℝ)..(s τ), u ξ τ * GN ξ τ) (Icc 0 t) :=
      continuousOn_liquid_integral_Icc ht_pos.le (hcore.s_cont.mono hsub_t)
        (fun τ hτ ↦ (hcore.s_pos τ (hsub_t hτ)).le) continuousOn_const (hcore.s_cont.mono hsub_t)
        (fun τ hτ ↦ ⟨le_rfl, (hcore.s_pos τ (hsub_t hτ)).le⟩)
        (fun τ hτ ↦ ⟨(hcore.s_pos τ (hsub_t hτ)).le, le_rfl⟩)
        ((hcore.u_cont.mono (t := {p : ℝ × ℝ | p.2 ∈ Icc 0 t ∧ p.1 ∈ Icc 0 (s p.2)})
            fun p hp ↦ ⟨hsub_t hp.1, hp.2⟩).mul
          (hGN_cont.mono (t := {p : ℝ × ℝ | p.2 ∈ Icc 0 t ∧ p.1 ∈ Icc 0 (s p.2)})
            fun p hp ↦ ⟨trivial, hp.1⟩))
    have h2 : ContinuousOn (fun τ ↦ ∫ r in (0 : ℝ)..τ, H₀ r) (Icc 0 t) :=
      (intervalIntegral.continuousOn_primitive_interval' hint_H₀ left_mem_uIcc).mono
        (uIcc_of_le ht_pos.le ▸ Subset.rfl)
    exact h1.sub h2
  have hΦ_eq_on_jf : ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ < t₂ → t₂ < t → Icc t₁ t₂ ⊆ Ioi 0 \ J →
      Φ t₂ = Φ t₁ := by
    intro t₁ t₂ ht₁ ht₁₂ ht₂t hsub_jf
    have hsub_t12 : Icc t₁ t₂ ⊆ Icc 0 t := fun r hr ↦ ⟨ht₁.le.trans hr.1, hr.2.trans ht₂t.le⟩
    have hsub_T12 : Icc t₁ t₂ ⊆ Icc 0 T := hsub_t12.trans hsub_t
    have hsub_IocJ : Icc t₁ t₂ ⊆ Ioc 0 T \ J := fun r hr ↦
      ⟨⟨(hsub_jf hr).1, (hsub_T12 hr).2⟩, (hsub_jf hr).2⟩
    let Q := {p : ℝ × ℝ | p.2 ∈ Icc t₁ t₂ ∧ p.1 ∈ Icc 0 (s p.2)}
    have hQ_cpt : IsCompact Q := isCompact_coreTrapezoid ht₁₂.le (hcore.s_cont.mono hsub_T12)
    obtain ⟨τm, hτm, hs_min_le⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht₁₂.le)
      (hcore.s_cont.mono hsub_T12)
    let s_min : ℝ := s τm
    have hs_min : ∀ τ ∈ Icc t₁ t₂, s_min ≤ s τ := fun _ hτ ↦ hs_min_le hτ
    have hs_min_pos : 0 < s_min := hcore.s_pos τm (hsub_T12 hτm)
    obtain ⟨S', hS'_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hcore.s_deriv_cont.mono hsub_IocJ)
    let M_s : ℝ := max S' 0 + 1
    have hMs_pos : 0 < M_s := by positivity
    have hMs_bd : ∀ τ ∈ Icc t₁ t₂, |deriv s τ| ≤ M_s := fun τ hτ ↦ by
      have h := hS'_raw τ hτ; rw [Real.norm_eq_abs] at h; dsimp [M_s]; linarith [le_max_left S' 0]
    let ux : ℝ → ℝ → ℝ := fun ξ τ ↦ derivWithin (fun y ↦ u y τ) (Icc 0 (s τ)) ξ
    let F : ℝ → ℝ → ℝ := fun ξ τ ↦ u ξ τ * GN ξ τ
    let B : ℝ → ℝ → ℝ := fun ξ τ ↦ ux ξ τ * GN ξ τ - u ξ τ * GNx ξ τ
    have hF_cont : ContinuousOn (Function.uncurry F) Q :=
      (hcore.u_cont.mono fun p (hp : p ∈ Q) ↦ ⟨hsub_T12 hp.1, hp.2⟩).mul
        (hGN_cont.mono fun p (hp : p ∈ Q) ↦ ⟨trivial, hsub_t12 hp.1⟩)
    have hB_cont : ContinuousOn (Function.uncurry B) Q :=
      ((hcore.u_dw_cont.mono fun p (hp : p ∈ Q) ↦ ⟨hsub_IocJ hp.1, hp.2⟩).mul
        (hGN_cont.mono fun p (hp : p ∈ Q) ↦ ⟨trivial, hsub_t12 hp.1⟩)).sub
        ((hcore.u_cont.mono fun p (hp : p ∈ Q) ↦ ⟨hsub_T12 hp.1, hp.2⟩).mul
          (hGNx_cont.mono fun p (hp : p ∈ Q) ↦ ⟨trivial, hsub_t12 hp.1⟩))
    let H : ℝ → ℝ → ℝ := fun δ τ ↦
      F (s τ - δ) τ * deriv s τ + (B (s τ - δ) τ - B δ τ)
    have hH₀_eq : ∀ τ ∈ Icc t₁ t₂, H₀ τ = B (s τ) τ - B 0 τ := fun τ hτ ↦ by
      have hτJ : τ ∈ Ioc 0 T \ J := hsub_IocJ hτ
      have hu_s : u (s τ) τ = 0 := hcore.u_iface τ hτJ.1
      have hux_s : ux (s τ) τ = v τ := by
        dsimp only [ux, v]; rw [Set.indicator_of_mem hτJ]
      have hux_0 : ux 0 τ = -q τ := by
        have h := hcore.left_neumann τ hτJ
        dsimp only [ux]; linarith
      dsimp only [H₀, B]
      rw [hu_s, hux_s, hux_0, hGN_zero, hGNx_zero]
      ring
    have hH₀_cont : ContinuousOn H₀ (Icc t₁ t₂) := by
      have hB_s : ContinuousOn (fun τ ↦ B (s τ) τ) (Icc t₁ t₂) :=
        hB_cont.comp ((hcore.s_cont.mono hsub_T12).prodMk continuousOn_id)
          fun τ hτ ↦ ⟨hτ, (hcore.s_pos τ (hsub_T12 hτ)).le, le_rfl⟩
      have hB_0 : ContinuousOn (fun τ ↦ B 0 τ) (Icc t₁ t₂) :=
        hB_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun τ hτ ↦ ⟨hτ, le_rfl, (hcore.s_pos τ (hsub_T12 hτ)).le⟩
      exact (hB_s.sub hB_0).congr fun τ hτ ↦ hH₀_eq τ hτ
    have hH_cont : ∀ {δ : ℝ}, 0 < δ → 4 * δ < s_min → ContinuousOn (H δ) (Icc t₁ t₂) := by
      intro δ hδ hδ4
      have hF_sd : ContinuousOn (fun τ ↦ F (s τ - δ) τ) (Icc t₁ t₂) :=
        hF_cont.comp (((hcore.s_cont.mono hsub_T12).sub continuousOn_const).prodMk continuousOn_id)
          fun τ hτ ↦ ⟨hτ, by dsimp; linarith [hs_min τ hτ], by dsimp; linarith⟩
      have hB_sd : ContinuousOn (fun τ ↦ B (s τ - δ) τ) (Icc t₁ t₂) :=
        hB_cont.comp (((hcore.s_cont.mono hsub_T12).sub continuousOn_const).prodMk continuousOn_id)
          fun τ hτ ↦ ⟨hτ, by dsimp; linarith [hs_min τ hτ], by dsimp; linarith⟩
      have hB_d : ContinuousOn (fun τ ↦ B δ τ) (Icc t₁ t₂) :=
        hB_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun τ hτ ↦ ⟨hτ, hδ.le, by dsimp; linarith [hs_min τ hτ]⟩
      exact (hF_sd.mul (hcore.s_deriv_cont.mono hsub_IocJ)).add (hB_sd.sub hB_d)
    have htrunc : ∀ {δ : ℝ}, 0 < δ → 4 * δ < s_min →
        (∫ ξ in δ..(s t₂ - δ), F ξ t₂) - (∫ ξ in δ..(s t₁ - δ), F ξ t₁) =
          ∫ τ in t₁..t₂, H δ τ := by
      intro δ hδ hδ4
      have hhd : ∀ τ₀ ∈ Icc t₁ t₂,
          HasDerivWithinAt (fun τ ↦ ∫ ξ in δ..(s τ - δ), F ξ τ) (H δ τ₀) (Icc t₁ t₂) τ₀ := by
        intro τ₀ hτ₀
        obtain ⟨η, hη_pos, hη⟩ := Metric.continuousWithinAt_iff.mp
          ((hcore.s_cont.mono hsub_T12) τ₀ hτ₀) (δ / 3) (by positivity)
        let r₁ : ℝ := max t₁ (τ₀ - η / 2)
        let r₂ : ℝ := min t₂ (τ₀ + η / 2)
        have hr_sub : Icc r₁ r₂ ⊆ Icc t₁ t₂ :=
          fun _ hτ ↦ ⟨(le_max_left _ _).trans hτ.1, hτ.2.trans (min_le_left _ _)⟩
        have hs_close : ∀ τ ∈ Icc r₁ r₂, |s τ - s τ₀| < δ / 3 := fun τ hτ ↦ by
          have hd : dist τ τ₀ < η := by
            rw [Real.dist_eq, abs_lt]
            exact ⟨by linarith [le_max_right t₁ (τ₀ - η / 2), hτ.1],
              by linarith [min_le_right t₂ (τ₀ + η / 2), hτ.2]⟩
          simpa only [Real.dist_eq] using hη (hr_sub hτ) hd
        let Bmax : ℝ := s τ₀ - 2 * δ / 3
        have hδB : δ ≤ Bmax := by dsimp [Bmax]; linarith [hs_min τ₀ hτ₀]
        have hbox_sub : Icc δ Bmax ×ˢ Icc r₁ r₂ ⊆
            {p : ℝ × ℝ | p.2 ∈ Icc t₁ t₂ ∧ p.1 ∈ Ioo 0 (s p.2)} := fun p hp ↦ by
          refine ⟨hr_sub hp.2, lt_of_lt_of_le hδ hp.1.1, ?_⟩
          have hc := (abs_lt.mp (hs_close p.2 hp.2)).1
          dsimp [Bmax] at hp; linarith [hp.1.2]
        have hbox_open : Icc δ Bmax ×ˢ Icc r₁ r₂ ⊆
            {p : ℝ × ℝ | p.2 ∈ Ioc 0 T ∧ p.1 ∈ Ioo 0 (s p.2)} :=
          fun p hp ↦ ⟨(hsub_IocJ (hbox_sub hp).1).1, (hbox_sub hp).2⟩
        let Ft : ℝ → ℝ → ℝ := fun ξ τ ↦
          deriv (fun r ↦ u ξ r) τ * GN ξ τ + u ξ τ * (-GNxx ξ τ)
        have hFt_cont : ContinuousOn (Function.uncurry Ft) (Icc δ Bmax ×ˢ Icc r₁ r₂) :=
          ((hcore.u_dt_cont.mono hbox_open).mul
            (hGN_cont.mono fun p hp ↦ ⟨trivial, hsub_t12 (hbox_sub hp).1⟩)).add
            ((hcore.u_cont.mono fun p hp ↦
                ⟨hsub_T12 (hbox_sub hp).1, Ioo_subset_Icc_self (hbox_sub hp).2⟩).mul
              (hGNxx_cont.mono fun p hp ↦ ⟨trivial, hsub_t12 (hbox_sub hp).1⟩).neg)
        have hs_mem : ∀ᶠ τ in 𝓝[Icc r₁ r₂] τ₀, s τ - δ ∈ Icc δ Bmax := by
          filter_upwards [self_mem_nhdsWithin] with τ hτ
          exact ⟨by linarith [hs_min τ (hr_sub hτ)],
            by dsimp [Bmax]; linarith [(abs_lt.mp (hs_close τ hτ)).2]⟩
        have hd_loc := hasDerivWithinAt_integral_upper_of_continuousOn
          (hF_cont.mono fun p hp ↦ ⟨(hbox_sub hp).1, Ioo_subset_Icc_self (hbox_sub hp).2⟩)
          hFt_cont
          (fun ξ hξ τ hτ ↦ by
            have hmem := hbox_open (show (ξ, τ) ∈ Icc δ Bmax ×ˢ Icc r₁ r₂ from ⟨hξ, hτ⟩)
            exact ((hcore.u_dt τ hmem.1 ξ hmem.2).hasDerivAt.mul
              (hGN_dt ξ τ (hsub_t12 (hr_sub hτ)))).hasDerivWithinAt)
          ⟨le_rfl, hδB⟩ ⟨max_le hτ₀.1 (by linarith), le_min hτ₀.2 (by linarith)⟩ hs_mem
          (((hcore.s_diff τ₀ (hsub_IocJ hτ₀)).hasDerivAt).sub_const δ).hasDerivWithinAt
        have hmem_r : Icc r₁ r₂ ∈ 𝓝[Icc t₁ t₂] τ₀ := mem_nhdsWithin.mpr
          ⟨Ioo (τ₀ - η / 2) (τ₀ + η / 2), isOpen_Ioo, ⟨by linarith, by linarith⟩,
            fun _ hr ↦ ⟨max_le hr.2.1 hr.1.1.le, le_min hr.2.2 hr.1.2.le⟩⟩
        have hd_sub := hd_loc.mono_of_mem_nhdsWithin hmem_r
        have hle_sp : δ ≤ s τ₀ - δ := by linarith [hs_min τ₀ hτ₀]
        have hsub_sp : Icc δ (s τ₀ - δ) ⊆ Ioo 0 (s τ₀) :=
          fun _ hξ ↦ ⟨lt_of_lt_of_le hδ hξ.1, by linarith [hξ.2]⟩
        have hτ₀_Ioc : τ₀ ∈ Ioc 0 T := (hsub_IocJ hτ₀).1
        have hsp_ftc : (∫ ξ in δ..(s τ₀ - δ), Ft ξ τ₀) = B (s τ₀ - δ) τ₀ - B δ τ₀ := by
          have hc_ft : ContinuousOn (fun ξ ↦ Ft ξ τ₀) (Icc δ (s τ₀ - δ)) := by
            have h1 := (hcore.u_dt_cont.comp (continuousOn_id.prodMk continuousOn_const)
              fun _ hξ ↦ ⟨hτ₀_Ioc, hsub_sp hξ⟩).mul
              (hGN_cont.comp (continuousOn_id.prodMk continuousOn_const)
                fun _ _ ↦ ⟨trivial, hsub_t12 hτ₀⟩)
            have h2 := (hcore.u_cont.comp (continuousOn_id.prodMk continuousOn_const)
              fun _ hξ ↦ ⟨hsub_T12 hτ₀, Ioo_subset_Icc_self (hsub_sp hξ)⟩).mul
              (hGNxx_cont.comp (continuousOn_id.prodMk continuousOn_const)
                fun _ _ ↦ ⟨trivial, hsub_t12 hτ₀⟩).neg
            exact h1.add h2
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (a := δ) (b := s τ₀ - δ)
            (f := fun ξ ↦ deriv (fun y ↦ u y τ₀) ξ * GN ξ τ₀ - u ξ τ₀ * GNx ξ τ₀)
            (f' := fun ξ ↦ Ft ξ τ₀)
            (fun ξ hξ ↦ by
              have hξ' : ξ ∈ Ioo 0 (s τ₀) := hsub_sp (uIcc_of_le hle_sp ▸ hξ)
              have hprod1 := (hcore.u_dxx τ₀ hτ₀_Ioc ξ hξ').hasDerivAt.mul (hGN_dx ξ τ₀)
              have hprod2 := (hcore.u_dx τ₀ hτ₀_Ioc ξ hξ').hasDerivAt.mul (hGNx_dx ξ τ₀)
              refine (hprod1.sub hprod2).congr_deriv ?_
              dsimp only [Ft]
              rw [hcore.u_heat τ₀ hτ₀_Ioc ξ hξ']
              ring)
            (hc_ft.intervalIntegrable_of_Icc hle_sp)
          rw [hftc]
          dsimp only [B, ux]
          rw [hcore.u_dw_eq τ₀ (hsub_IocJ hτ₀) (s τ₀ - δ) (hsub_sp ⟨hle_sp, le_rfl⟩),
            hcore.u_dw_eq τ₀ (hsub_IocJ hτ₀) δ (hsub_sp ⟨le_rfl, hle_sp⟩)]
        exact hd_sub.congr_deriv (by dsimp only [H]; rw [hsp_ftc])
      exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht₁₂.le
        (fun τ hτ ↦ (hhd τ hτ).continuousWithinAt)
        (fun τ hτ ↦ ((hhd τ (Ioo_subset_Icc_self hτ)).hasDerivAt
          (Icc_mem_nhds hτ.1 hτ.2)).hasDerivWithinAt)
        ((hH_cont hδ hδ4).intervalIntegrable_of_Icc ht₁₂.le)).symm
    have hdist_s : ∀ {δ τ : ℝ}, 0 < δ → dist (s τ - δ, τ) (s τ, τ) = δ := fun hδ ↦ by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_sub_cancel_left,
        abs_neg, abs_of_pos hδ]
    have hdist_0 : ∀ {δ τ : ℝ}, 0 < δ → dist (δ, τ) ((0 : ℝ), τ) = δ := fun hδ ↦ by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero, abs_of_pos hδ]
    have hunif : ∀ ε₁ > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ τ ∈ Icc t₁ t₂, |H δ τ - H₀ τ| ≤ ε₁ := by
      intro ε₁ hε₁
      obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.uniformContinuousOn_iff.mp
        (hQ_cpt.uniformContinuousOn_of_continuous hF_cont) (ε₁ / (3 * M_s)) (by positivity)
      obtain ⟨η₂, hη₂_pos, hη₂⟩ := Metric.uniformContinuousOn_iff.mp
        (hQ_cpt.uniformContinuousOn_of_continuous hB_cont) (ε₁ / 3) (by positivity)
      filter_upwards [Ioo_mem_nhdsGT (lt_min (div_pos hs_min_pos (by norm_num : (0 : ℝ) < 5))
        (lt_min hη₁_pos hη₂_pos))] with δ hδ τ hτ
      have hδ_min5 : δ < s_min / 5 := lt_of_lt_of_le hδ.2 (min_le_left _ _)
      have hδη₁ : δ < η₁ := lt_of_lt_of_le hδ.2 ((min_le_right _ _).trans (min_le_left _ _))
      have hδη₂ : δ < η₂ := lt_of_lt_of_le hδ.2 ((min_le_right _ _).trans (min_le_right _ _))
      have hF_s : F (s τ) τ = 0 := by
        dsimp only [F]; rw [hcore.u_iface τ (hsub_IocJ hτ).1, zero_mul]
      have hF_lt : |F (s τ - δ) τ| < ε₁ / (3 * M_s) := by
        have h := hη₁ (s τ - δ, τ) ⟨hτ, by linarith [hs_min τ hτ], by linarith [hδ.1]⟩
          (s τ, τ) ⟨hτ, (hcore.s_pos τ (hsub_T12 hτ)).le, le_rfl⟩ (by rw [hdist_s hδ.1]; exact hδη₁)
        simpa only [Function.uncurry_apply_pair, Real.dist_eq, hF_s, sub_zero] using h
      have hB1_lt : |B (s τ - δ) τ - B (s τ) τ| < ε₁ / 3 := by
        simpa only [Function.uncurry_apply_pair, Real.dist_eq] using
          hη₂ (s τ - δ, τ) ⟨hτ, by linarith [hs_min τ hτ], by linarith [hδ.1]⟩
            (s τ, τ) ⟨hτ, (hcore.s_pos τ (hsub_T12 hτ)).le,
              le_rfl⟩ (by rw [hdist_s hδ.1]; exact hδη₂)
      have hB2_lt : |B δ τ - B 0 τ| < ε₁ / 3 := by
        simpa only [Function.uncurry_apply_pair, Real.dist_eq] using
          hη₂ (δ, τ) ⟨hτ, hδ.1.le, by linarith [hs_min τ hτ]⟩
            ((0 : ℝ), τ) ⟨hτ, le_rfl, (hcore.s_pos τ (hsub_T12 hτ)).le⟩
            (by rw [hdist_0 hδ.1]; exact hδη₂)
      have hb1 : |F (s τ - δ) τ * deriv s τ| ≤ ε₁ / 3 := by
        rw [abs_mul]
        calc |F (s τ - δ) τ| * |deriv s τ|
            ≤ (ε₁ / (3 * M_s)) * M_s :=
              mul_le_mul hF_lt.le (hMs_bd τ hτ) (abs_nonneg _) (by positivity)
          _ = ε₁ / 3 := by field_simp [hMs_pos.ne']
      rw [hH₀_eq τ hτ]
      have hdiff : H δ τ - (B (s τ) τ - B 0 τ) =
          F (s τ - δ) τ * deriv s τ + (B (s τ - δ) τ - B (s τ) τ) + -(B δ τ - B 0 τ) := by
        dsimp only [H]; ring
      rw [hdiff]
      have htri1 := abs_add_le (F (s τ - δ) τ * deriv s τ + (B (s τ - δ) τ - B (s τ) τ))
        (-(B δ τ - B 0 τ))
      have htri2 := abs_add_le (F (s τ - δ) τ * deriv s τ) (B (s τ - δ) τ - B (s τ) τ)
      rw [abs_neg] at htri1
      linarith
    have hLHS_lim : Tendsto
        (fun δ ↦ (∫ ξ in δ..(s t₂ - δ), F ξ t₂) - (∫ ξ in δ..(s t₁ - δ), F ξ t₁)) (𝓝[>] 0)
        (𝓝 ((∫ ξ in (0 : ℝ)..(s t₂), F ξ t₂) - (∫ ξ in (0 : ℝ)..(s t₁), F ξ t₁))) := by
      have hslice : ∀ b : ℝ, 0 < b → ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 b) →
          Tendsto (fun δ ↦ ∫ ξ in δ..(b - δ), g ξ) (𝓝[>] 0) (𝓝 (∫ ξ in (0 : ℝ)..b, g ξ)) := by
        intro b hb g hg
        let η : ℝ := b / 3
        have hη : 0 < η := by positivity
        have hF_g : ContinuousOn (Function.uncurry fun x (_ : ℝ) ↦ g x) (Icc 0 b ×ˢ Icc 0 η) :=
          hg.comp continuousOn_fst fun _ hp ↦ hp.1
        have hc := continuousOn_integral_of_continuousOn hF_g
          (by fun_prop : ContinuousOn (fun δ : ℝ ↦ δ) (Icc 0 η))
          (by fun_prop : ContinuousOn (fun δ : ℝ ↦ b - δ) (Icc 0 η))
          (fun _ hδ ↦ ⟨hδ.1, hδ.2.trans (by dsimp [η]; linarith)⟩)
          (fun _ hδ ↦ ⟨by dsimp [η] at hδ; linarith [hδ.2], by linarith [hδ.1]⟩)
          0 ⟨le_rfl, hη.le⟩
        change Tendsto (fun δ ↦ ∫ ξ in δ..(b - δ), g ξ) (𝓝[Icc 0 η] 0)
          (𝓝 (∫ ξ in (0 : ℝ)..(b - 0), g ξ)) at hc
        rw [sub_zero] at hc
        exact hc.mono_left (nhdsWithin_le_iff.mpr
          (mem_nhdsWithin.mpr ⟨Iio η, isOpen_Iio, hη, fun _ hδ ↦ ⟨hδ.2.le, hδ.1.le⟩⟩))
      exact (hslice (s t₂) (hcore.s_pos t₂ (hsub_T12 (right_mem_Icc.mpr ht₁₂.le))) _
        (hF_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun _ hξ ↦ ⟨right_mem_Icc.mpr ht₁₂.le, hξ⟩)).sub
        (hslice (s t₁) (hcore.s_pos t₁ (hsub_T12 (left_mem_Icc.mpr ht₁₂.le))) _
          (hF_cont.comp (continuousOn_id.prodMk continuousOn_const)
            fun _ hξ ↦ ⟨left_mem_Icc.mpr ht₁₂.le, hξ⟩))
    have hRHS_lim : Tendsto
        (fun δ ↦ (∫ ξ in δ..(s t₂ - δ), F ξ t₂) - (∫ ξ in δ..(s t₁ - δ), F ξ t₁)) (𝓝[>] 0)
        (𝓝 (∫ τ in t₁..t₂, H₀ τ)) := by
      have hlim : Tendsto (fun δ ↦ ∫ τ in t₁..t₂, H δ τ) (𝓝[>] 0) (𝓝 (∫ τ in t₁..t₂, H₀ τ)) := by
        rw [Metric.tendsto_nhds]; intro ε₁ hε₁
        let ε₂ : ℝ := ε₁ / (t₂ - t₁ + 1); have hε₂ : 0 < ε₂ := div_pos hε₁ (by linarith)
        filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < s_min / 5), hunif ε₂ hε₂]
          with δ hδ hδ_bd
        rw [Real.dist_eq, ← intervalIntegral.integral_sub
          ((hH_cont hδ.1 (by linarith [hδ.2])).intervalIntegrable_of_Icc ht₁₂.le)
          (hH₀_cont.intervalIntegrable_of_Icc ht₁₂.le)]
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₁) (b := t₂)
          (C := ε₂) fun τ hτ ↦ (Real.norm_eq_abs _).trans_le
            (hδ_bd τ (uIcc_of_le ht₁₂.le ▸ uIoc_subset_uIcc hτ))
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht₁₂.le)] at hle
        calc |∫ τ in t₁..t₂, (H δ τ - H₀ τ)| ≤ ε₂ * (t₂ - t₁) := hle
          _ < ε₂ * (t₂ - t₁ + 1) := mul_lt_mul_of_pos_left (by linarith) hε₂
          _ = ε₁ := by dsimp [ε₂]; field_simp [(by linarith : t₂ - t₁ + 1 ≠ 0)]
      exact hlim.congr' (Filter.Eventually.mono (Ioo_mem_nhdsGT (by positivity : 0 < s_min / 5))
        fun δ hδ ↦ (htrunc hδ.1 (by linarith [hδ.2])).symm)
    have hdiff_eq : (∫ ξ in (0 : ℝ)..(s t₂), F ξ t₂) - (∫ ξ in (0 : ℝ)..(s t₁), F ξ t₁) =
        ∫ τ in t₁..t₂, H₀ τ := tendsto_nhds_unique hLHS_lim hRHS_lim
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hint_H₀.mono_set (uIcc_subset_uIcc_left
        (by rw [uIcc_of_le ht_pos.le]; exact ⟨ht₁.le, (ht₁₂.trans ht₂t).le⟩)))
      (hint_H₀.mono_set (by
        rw [uIcc_of_le ht₁₂.le, uIcc_of_le ht_pos.le]
        exact fun r hr ↦ ⟨ht₁.le.trans hr.1, hr.2.trans ht₂t.le⟩))
    dsimp only [Φ, F] at hdiff_eq ⊢; linarith
  have hΦt := eq_const_on_Icc_of_eq_on_jumpFree_Icc ht_pos.le hq_flux.jump_locally_finite hΦ_cont
    hΦ_eq_on_jf t (right_mem_Icc.mpr ht_pos.le)
  dsimp only [Φ] at hΦt; rw [intervalIntegral.integral_same, sub_zero, hcore.s_init] at hΦt
  have hinit_eq : (∫ ξ in (0 : ℝ)..s₀, u ξ 0 * GN ξ 0) = ∫ ξ in (0 : ℝ)..s₀, u₀ ξ * GN ξ 0 :=
    intervalIntegral.integral_congr fun ξ hξ ↦ by
      rw [uIcc_of_le hs₀.le] at hξ; rw [hcore.u_init ξ hξ]
  have hsplit_H₀ : (∫ τ in (0 : ℝ)..t, H₀ τ) =
      2 * (∫ τ in (0 : ℝ)..t, causalHeatKernel x (t + ε - τ) * q τ) +
      (∫ τ in (0 : ℝ)..t, GN (s τ) τ * v τ) := by
    dsimp only [H₀]; rw [intervalIntegral.integral_add hint_q hint_v,
      intervalIntegral.integral_const_mul]
  rw [hinit_eq] at hΦt; linarith

private lemma layer_representation_core {T s₀ L Mv : ℝ} {u₀ q : ℝ → ℝ} {J : Set ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hT : 0 < T) (hs₀ : 0 < s₀) (hu₀_cont : ContinuousOn u₀ (Icc 0 s₀)) (hu₀_s₀ : u₀ s₀ = 0)
    (hq_flux : IsBoundedPiecewiseContinuousFlux q J)
    (hcore : NormalizedCoreSol T s₀ L Mv u₀ q J u s) :
    let v : ℝ → ℝ := Set.indicator (Ioc 0 T \ J)
      (fun τ ↦ derivWithin (fun y ↦ u y τ) (Icc 0 (s τ)) (s τ))
    ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 (s t),
      u x t = stefanLayerTemp T s₀ u₀ q s v x t := by
  dsimp only
  let v : ℝ → ℝ := Set.indicator (Ioc 0 T \ J)
    (fun τ ↦ derivWithin (fun y ↦ u y τ) (Icc 0 (s τ)) (s τ))
  obtain ⟨hv_meas, hv_bdd, _⟩ := normalizedCoreSol_v_meas_bdd hq_flux hcore
  obtain ⟨qBar, hqBar_nn, hqBar⟩ := hq_flux.exists_bound
  have hq_meas_T : AEStronglyMeasurable q (volume.restrict (Ioc 0 T)) :=
    aestronglyMeasurable_of_isPiecewiseContinuousOnIci (flux_to_isPiecewiseContinuousOnIci hq_flux)
      hT.le
  intro t ht x hx
  have ht_pos : 0 < t := ht.1
  have ht_Icc : t ∈ Icc 0 T := ⟨ht_pos.le, ht.2⟩
  have hst_pos : 0 < s t := hcore.s_pos t ht_Icc
  set T' : ℝ := t + 1
  have hT'_pos : 0 < T' := by dsimp [T']; linarith
  let s_ext : ℝ → ℝ := fun τ ↦ s (min τ t)
  have hs_ext_cont : ContinuousOn s_ext (Icc 0 T') :=
    (hcore.s_cont.mono (Icc_subset_Icc_right ht.2)).comp
      (continuous_id.min continuous_const).continuousOn
      fun τ hτ ↦ ⟨le_min hτ.1 ht_pos.le, min_le_right τ t⟩
  let q_t : ℝ → ℝ := Set.indicator (Iic t) q
  let v_t : ℝ → ℝ := Set.indicator (Iic t) v
  have hqt_meas : AEStronglyMeasurable q_t (volume.restrict (Ioc 0 T')) := by
    have h1 : AEStronglyMeasurable q (volume.restrict (Ioc 0 T')) :=
      aestronglyMeasurable_of_isPiecewiseContinuousOnIci
        (flux_to_isPiecewiseContinuousOnIci hq_flux) hT'_pos.le
    exact h1.indicator measurableSet_Iic
  have hqt_bdd : ∀ τ ∈ Icc 0 T', |q_t τ| ≤ qBar := fun τ hτ ↦ by
    dsimp only [q_t]
    by_cases h : τ ∈ Iic t
    · rw [Set.indicator_of_mem h]; exact hqBar τ hτ.1
    · rw [Set.indicator_of_notMem h, abs_zero]; exact hqBar_nn
  have hvt_meas : AEStronglyMeasurable v_t (volume.restrict (Ioc 0 T')) := by
    have hsplit : volume.restrict (Ioc 0 T') =
        volume.restrict (Ioc 0 t) + volume.restrict (Ioc t T') := by
      rw [← Measure.restrict_union
        (disjoint_left.mpr fun r (hr1 : r ∈ Ioc 0 t)
          (hr2 : r ∈ Ioc t T') ↦ not_lt_of_ge hr1.2 hr2.1)
        measurableSet_Ioc, Ioc_union_Ioc_eq_Ioc ht_pos.le (by dsimp [T']; linarith)]
    have hmeas_l : AEStronglyMeasurable v_t (volume.restrict (Ioc 0 t)) :=
      (hv_meas.mono_set (Ioc_subset_Ioc_right ht.2)).congr
        (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦
          (Set.indicator_of_mem hτ.2 v).symm)
    have hmeas_r : AEStronglyMeasurable v_t (volume.restrict (Ioc t T')) :=
      aestronglyMeasurable_const.congr
        (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦
          (Set.indicator_of_notMem (not_le.mpr hτ.1) v).symm)
    rw [hsplit]
    exact hmeas_l.add_measure hmeas_r
  have hvt_bdd : ∀ τ ∈ Icc 0 T', |v_t τ| ≤ max Mv 0 := fun τ hτ ↦ by
    dsimp only [v_t]
    by_cases h : τ ∈ Iic t
    · rw [Set.indicator_of_mem h]; exact hv_bdd τ ⟨hτ.1, h.trans ht.2⟩
    · rw [Set.indicator_of_notMem h, abs_zero]; exact le_max_right Mv 0
  have hLHS : Tendsto
      (fun ε ↦ ∫ ξ in (0 : ℝ)..(s t),
        u ξ t * (causalHeatKernel (x - ξ) ε + causalHeatKernel (x + ξ) ε))
      (𝓝[>] 0) (𝓝 (u x t)) := by
    have hslice_cont : ContinuousOn (fun ξ ↦ u ξ t) (Icc 0 (s t)) :=
      hcore.u_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ hξ ↦ ⟨ht_Icc, hξ⟩
    have hc := (continuous_initPotential hst_pos.le hslice_cont (hcore.u_iface t ht)).continuousAt
      (x := (x, (0 : ℝ)))
    have hlim : Tendsto (fun ε ↦ initPotential (s t) (fun ξ ↦ u ξ t) x ε)
        (𝓝[>] 0) (𝓝 (initPotential (s t) (fun ξ ↦ u ξ t) x 0)) :=
      (hc.tendsto.comp ((continuous_const.prodMk continuous_id).continuousAt.tendsto)).mono_left
        nhdsWithin_le_nhds
    rw [initPotential_zero_of_mem_Icc _ (Ioo_subset_Icc_self hx)] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [initPotential_eq_sum_kernel_Icc hst_pos.le hε hslice_cont (hcore.u_iface t ht) x]
    exact intervalIntegral.integral_congr fun ξ _ ↦ mul_comm _ _
  have hRHS : Tendsto
      (fun ε ↦
        (∫ ξ in (0 : ℝ)..s₀,
          u₀ ξ * (causalHeatKernel (x - ξ) (t + ε) + causalHeatKernel (x + ξ) (t + ε))) +
        2 * (∫ τ in (0 : ℝ)..t, causalHeatKernel x (t + ε - τ) * q τ) +
        (∫ τ in (0 : ℝ)..t,
          (causalHeatKernel (x - s τ) (t + ε - τ) + causalHeatKernel (x + s τ) (t + ε - τ)) * v τ))
      (𝓝[>] 0) (𝓝 (stefanLayerTemp T s₀ u₀ q s v x t)) := by
    have harg_cont : Continuous (fun ε : ℝ ↦ (x, t + ε)) := by fun_prop
    have h1 : Tendsto (fun ε ↦ initPotential s₀ u₀ x (t + ε))
        (𝓝[>] 0) (𝓝 (initPotential s₀ u₀ x t)) := by
      have hc := (continuous_initPotential hs₀.le hu₀_cont hu₀_s₀).continuousAt (x := (x, t))
      have harg : Tendsto (fun ε : ℝ ↦ (x, t + ε)) (𝓝[>] 0) (𝓝 (x, t)) := by
        simpa only [add_zero] using (harg_cont.tendsto 0).mono_left nhdsWithin_le_nhds
      exact hc.tendsto.comp harg
    have hcp_lim : ∀ (γ γ_ext μ μ_t : ℝ → ℝ) (Mμ : ℝ),
        ContinuousOn γ (Icc 0 T) → ContinuousOn γ_ext (Icc 0 T') →
        (∀ τ ∈ Icc 0 t, γ_ext τ = γ τ) →
        AEStronglyMeasurable μ (volume.restrict (Ioc 0 T)) →
        (∀ τ ∈ Icc 0 T, |μ τ| ≤ Mμ) →
        AEStronglyMeasurable μ_t (volume.restrict (Ioc 0 T')) →
        (∀ τ ∈ Icc 0 T', |μ_t τ| ≤ Mμ) →
        (∀ τ, μ_t τ = Set.indicator (Iic t) μ τ) →
        Tendsto (fun ε ↦ ∫ τ in (0 : ℝ)..t, causalHeatKernel (x - γ τ) (t + ε - τ) * μ τ)
          (𝓝[>] 0) (𝓝 (curvePotential T γ μ x t)) := by
      intro γ γ_ext μ μ_t Mμ hγ hγ_ext hγ_eq hμ_m hμ_b hμt_m hμt_b hμt_def
      have hc := continuousOn_curvePotential hT'_pos.le hγ_ext hμt_m hμt_b (x, t)
        (show t ≤ T' by dsimp [T']; linarith)
      have harg : Tendsto (fun ε : ℝ ↦ (x, t + ε)) (𝓝[Ioo 0 1] 0)
          (𝓝[{p : ℝ × ℝ | p.2 ≤ T'}] (x, t)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · simpa only [add_zero] using (harg_cont.tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with ε hε
          dsimp [T']; linarith [hε.2]
      have hlim0 : Tendsto (fun ε ↦ curvePotential T' γ_ext μ_t x (t + ε))
          (𝓝[>] 0) (𝓝 (curvePotential T' γ_ext μ_t x t)) := by
        rw [← nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))]
        have hsub_ioo : Iio (1 : ℝ) ∩ Ioi (0 : ℝ) = Ioo 0 1 := by
          ext r; simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_Ioo, and_comm]
        rw [hsub_ioo]
        exact hc.tendsto.comp harg
      have hval_t : curvePotential T' γ_ext μ_t x t = curvePotential T γ μ x t := by
        rw [curvePotential_eq_integral_t hγ_ext hμt_m hμt_b x ⟨ht_pos.le, by dsimp [T']; linarith⟩,
          curvePotential_eq_integral_t hγ hμ_m hμ_b x ht_Icc]
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [uIcc_of_le ht_pos.le] at hτ
        rw [hγ_eq τ hτ, hμt_def τ, Set.indicator_of_mem hτ.2]
      rw [hval_t] at hlim0
      refine hlim0.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      have hte_mem : t + ε ∈ Icc 0 T' := ⟨by linarith [hε.1], by dsimp [T']; linarith [hε.2]⟩
      rw [curvePotential_eq_integral_t hγ_ext hμt_m hμt_b x hte_mem]
      have hi1 := intervalIntegrable_curveKernel_mul le_rfl ht_pos.le
        (by dsimp [T']; linarith : t ≤ T') hγ_ext hμt_m hμt_b x (t + ε)
      have hi2 := intervalIntegrable_curveKernel_mul ht_pos.le (by linarith [hε.1] : t ≤ t + ε)
        hte_mem.2 hγ_ext hμt_m hμt_b x (t + ε)
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have hzero : ∫ τ in t..(t + ε), causalHeatKernel (x - γ_ext τ) (t + ε - τ) * μ_t τ = 0 := by
        rw [intervalIntegral.integral_of_le (by linarith [hε.1])]
        refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
        rw [hμt_def τ, Set.indicator_of_notMem (not_le.mpr hτ.1), mul_zero]
      rw [hzero, add_zero]
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le ht_pos.le] at hτ
      rw [hγ_eq τ hτ, hμt_def τ, Set.indicator_of_mem hτ.2]
    have h2 := (hcp_lim (fun _ ↦ 0) (fun _ ↦ 0) q q_t qBar continuousOn_const continuousOn_const
      (fun _ _ ↦ rfl) hq_meas_T (fun τ hτ ↦ hqBar τ hτ.1) hqt_meas hqt_bdd
      (fun _ ↦ rfl)).const_mul 2
    have h3 := hcp_lim s s_ext v v_t (max Mv 0) hcore.s_cont hs_ext_cont
      (fun τ hτ ↦ by dsimp only [s_ext]; rw [min_eq_left hτ.2])
      hv_meas hv_bdd hvt_meas hvt_bdd (fun _ ↦ rfl)
    have h4 := hcp_lim (fun τ ↦ -s τ) (fun τ ↦ -s_ext τ) v v_t (max Mv 0)
      hcore.s_cont.neg hs_ext_cont.neg
      (fun τ hτ ↦ by dsimp only [s_ext]; rw [min_eq_left hτ.2])
      hv_meas hv_bdd hvt_meas hvt_bdd (fun _ ↦ rfl)
    have htot := ((h1.add h2).add h3).add h4
    rw [← stefanLayerTemp_def] at htot
    refine htot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hinit_rew : initPotential s₀ u₀ x (t + ε) =
        ∫ ξ in (0 : ℝ)..s₀,
          u₀ ξ * (causalHeatKernel (x - ξ) (t + ε) + causalHeatKernel (x + ξ) (t + ε)) := by
      rw [initPotential_eq_sum_kernel_Icc hs₀.le (add_pos ht_pos hε) hu₀_cont hu₀_s₀ x]
      exact intervalIntegral.integral_congr fun ξ _ ↦ mul_comm _ _
    have hq_rew : (∫ τ in (0 : ℝ)..t, causalHeatKernel (x - 0) (t + ε - τ) * q τ) =
        ∫ τ in (0 : ℝ)..t, causalHeatKernel x (t + ε - τ) * q τ :=
      intervalIntegral.integral_congr fun _ _ ↦ by rw [sub_zero]
    have hi_s := intervalIntegrable_curveKernel_mul le_rfl ht_pos.le ht.2 hcore.s_cont
      hv_meas hv_bdd x (t + ε)
    have hneg_s : ContinuousOn (fun τ ↦ -s τ) (Icc 0 T) := hcore.s_cont.neg
    have hi_ns := intervalIntegrable_curveKernel_mul (γ := fun τ ↦ -s τ) le_rfl ht_pos.le ht.2
      hneg_s hv_meas hv_bdd x (t + ε)
    have hv_rew : (∫ τ in (0 : ℝ)..t, causalHeatKernel (x - s τ) (t + ε - τ) * v τ) +
        (∫ τ in (0 : ℝ)..t, causalHeatKernel (x - -s τ) (t + ε - τ) * v τ) =
        ∫ τ in (0 : ℝ)..t,
          (causalHeatKernel (x - s τ) (t + ε - τ) + causalHeatKernel (x + s τ) (t + ε - τ)) *
            v τ := by
      rw [← intervalIntegral.integral_add hi_s hi_ns]
      exact intervalIntegral.integral_congr fun τ _ ↦ by rw [sub_neg_eq_add]; ring
    rw [hinit_rew, hq_rew, add_assoc, hv_rew]
  have heq_ev : (fun ε ↦ ∫ ξ in (0 : ℝ)..(s t),
        u ξ t * (causalHeatKernel (x - ξ) ε + causalHeatKernel (x + ξ) ε)) =ᶠ[𝓝[>] 0]
      fun ε ↦
        (∫ ξ in (0 : ℝ)..s₀,
          u₀ ξ * (causalHeatKernel (x - ξ) (t + ε) + causalHeatKernel (x + ξ) (t + ε))) +
        2 * (∫ τ in (0 : ℝ)..t, causalHeatKernel x (t + ε - τ) * q τ) +
        (∫ τ in (0 : ℝ)..t,
          (causalHeatKernel (x - s τ) (t + ε - τ) + causalHeatKernel (x + s τ) (t +
            ε - τ)) * v τ) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hg := green_identity_eps_core hs₀ hq_flux hcore ht hε (x := x)
    have hsub_t : t + ε - t = ε := by ring
    simpa only [hsub_t, sub_zero] using hg
  exact tendsto_nhds_unique (hLHS.congr' heq_ev) hRHS

private lemma volterra_pair_core {T s₀ L Mv : ℝ} {u₀ q : ℝ → ℝ} {J : Set ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hT : 0 < T) (hs₀ : 0 < s₀) (hu₀_c1 : ContDiffOn ℝ 1 u₀ (Icc 0 s₀)) (hu₀_s₀ : u₀ s₀ = 0)
    (hq_flux : IsBoundedPiecewiseContinuousFlux q J)
    (hcore : NormalizedCoreSol T s₀ L Mv u₀ q J u s) :
    let v : ℝ → ℝ := Set.indicator (Ioc 0 T \ J)
      (fun τ ↦ derivWithin (fun y ↦ u y τ) (Icc 0 (s τ)) (s τ))
    let v_cont : ℝ → ℝ := fun t ↦
      if t ≤ 0 then derivWithin u₀ (Icc 0 s₀) s₀
      else 2 * stefanLayerTempX T s₀ u₀ q s v (s t) t
    IsHorizonVolterraPair T s₀ u₀ q v_cont s ∧
      ∀ τ ∈ Ioc 0 T \ J, v τ = v_cont τ := by
  dsimp only
  let v : ℝ → ℝ := Set.indicator (Ioc 0 T \ J)
    (fun τ ↦ derivWithin (fun y ↦ u y τ) (Icc 0 (s τ)) (s τ))
  let v_cont : ℝ → ℝ := fun t ↦
    if t ≤ 0 then derivWithin u₀ (Icc 0 s₀) s₀
    else 2 * stefanLayerTempX T s₀ u₀ q s v (s t) t
  have hneg_s : ContinuousOn (fun τ ↦ -s τ) (Icc 0 T) := hcore.s_cont.neg
  obtain ⟨hv_meas, hv_bdd, hv_cont_compl⟩ := normalizedCoreSol_v_meas_bdd hq_flux hcore
  obtain ⟨qBar, _, hqBar⟩ := hq_flux.exists_bound
  have hq_meas_T : AEStronglyMeasurable q (volume.restrict (Ioc 0 T)) :=
    aestronglyMeasurable_of_isPiecewiseContinuousOnIci (flux_to_isPiecewiseContinuousOnIci hq_flux)
      hT.le
  have hrep := layer_representation_core hT hs₀ hu₀_c1.continuousOn hu₀_s₀ hq_flux hcore
  have hv_eq_vc : ∀ t ∈ Ioc 0 T \ J, v t = v_cont t := by
    intro t ht
    have ht_pos : 0 < t := ht.1.1
    have ht_Icc : t ∈ Icc 0 T := ⟨ht_pos.le, ht.1.2⟩
    have hst_pos : 0 < s t := hcore.s_pos t ht_Icc
    have hdx_eq : ∀ x ∈ Ioo 0 (s t),
        derivWithin (fun y ↦ u y t) (Icc 0 (s t)) x = stefanLayerTempX T s₀ u₀ q s v x t := by
      intro x hx
      have hev : (fun y ↦ u y t) =ᶠ[𝓝 x] fun y ↦ stefanLayerTemp T s₀ u₀ q s v y t := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        exact hrep t ht.1 y hy
      have hd1 := (hasDerivAt_initPotential_pos hs₀.le hu₀_c1.continuousOn hu₀_s₀ x ht_pos).1
      have hd2 := (offCurve_c21_curvePotential (x₀ := x) (t₀ := t) (γ := fun _ ↦ 0)
        continuousOn_const hq_meas_T (fun τ hτ ↦ hqBar τ hτ.1) ht_Icc hx.1.ne').2.1.const_mul 2
      have hd3 := (offCurve_c21_curvePotential (x₀ := x) (t₀ := t)
        hcore.s_cont hv_meas hv_bdd ht_Icc hx.2.ne).2.1
      have hd4 := (offCurve_c21_curvePotential (x₀ := x) (t₀ := t) (γ := fun τ ↦ -s τ)
        hneg_s hv_meas hv_bdd ht_Icc (by linarith [hx.1, hst_pos])).2.1
      have hd_tot : HasDerivAt (fun y ↦ stefanLayerTemp T s₀ u₀ q s v y t)
          (stefanLayerTempX T s₀ u₀ q s v x t) x :=
        ((((hd1.add hd2).add hd3).add hd4).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ stefanLayerTemp_def T s₀ u₀ q s v y t)).congr_deriv
          (stefanLayerTempX_def T s₀ u₀ q s v x t).symm
      rw [hcore.u_dw_eq t ht x hx, (hd_tot.congr_of_eventuallyEq hev).deriv]
    have hLHS : Tendsto (fun x ↦ derivWithin (fun y ↦ u y t) (Icc 0 (s t)) x)
        (𝓝[<] (s t)) (𝓝 (v t)) := by
      have hc := hcore.u_dw_cont (s t, t) ⟨ht, hst_pos.le, le_rfl⟩
      have hmap : Tendsto (fun x ↦ (x, t)) (𝓝[<] (s t))
          (𝓝[{p : ℝ × ℝ | p.2 ∈ Ioc 0 T \ J ∧ p.1 ∈ Icc 0 (s p.2)}] (s t, t)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · exact ((continuous_id.prodMk continuous_const).tendsto (s t)).mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsLT hst_pos] with x hx
          exact ⟨ht, hx.1.le, hx.2.le⟩
      have hv_val : derivWithin (fun y ↦ u y t) (Icc 0 (s t)) (s t) = v t := by
        dsimp only [v]; rw [Set.indicator_of_mem ht]
      rw [← hv_val]
      exact (hc.tendsto.comp hmap).congr fun _ ↦ rfl
    have hRHS : Tendsto (fun x ↦ stefanLayerTempX T s₀ u₀ q s v x t)
        (𝓝[<] (s t)) (𝓝 ((1 / 2) * v t + stefanLayerTempX T s₀ u₀ q s v (s t) t)) := by
      have hc1 := (continuousAt_initPotential_derivs_pos hs₀.le hu₀_c1.continuousOn hu₀_s₀
        (s t) ht_pos).1
      have hc2 := (offCurve_c21_curvePotential (x₀ := s t) (t₀ := t) (γ := fun _ ↦ 0)
        continuousOn_const hq_meas_T (fun τ hτ ↦ hqBar τ hτ.1) ht_Icc hst_pos.ne').1.1
      have hc4 := (offCurve_c21_curvePotential (x₀ := s t) (t₀ := t) (γ := fun τ ↦ -s τ)
        hneg_s hv_meas hv_bdd ht_Icc (by linarith : s t ≠ -s t)).1.1
      have hj := tendsto_curvePotentialX_lt hcore.s_lip hv_meas hv_bdd ht.1 (hv_cont_compl t ht)
      have hmap : Tendsto (fun x ↦ (x, t)) (𝓝[<] (s t))
          (𝓝[{p : ℝ × ℝ | p.2 ∈ Icc 0 T ∧ p.1 < s p.2}] (s t, t)) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨((continuous_id.prodMk continuous_const).tendsto (s t)).mono_left nhdsWithin_le_nhds,
            Filter.mem_of_superset self_mem_nhdsWithin fun _ hx ↦ ⟨ht_Icc, hx⟩⟩
      have hmap_n : Tendsto (fun x ↦ (x, t)) (𝓝[<] (s t)) (𝓝 (s t, t)) :=
        ((continuous_id.prodMk continuous_const).tendsto (s t)).mono_left nhdsWithin_le_nhds
      have htot := (((hc1.tendsto.comp hmap_n).add ((hc2.tendsto.comp hmap_n).const_mul 2)).add
        (hj.comp hmap)).add (hc4.tendsto.comp hmap_n)
      have hval : initPotentialX s₀ u₀ (s t) t + 2 * curvePotentialX T (fun _ ↦ 0) q (s t) t +
          ((1 / 2) * v t + curvePotentialX T s v (s t) t) +
          curvePotentialX T (fun τ ↦ -s τ) v (s t) t =
          (1 / 2) * v t + stefanLayerTempX T s₀ u₀ q s v (s t) t := by
        rw [stefanLayerTempX_def]; ring
      change Tendsto (fun x ↦ initPotentialX s₀ u₀ x t + 2 * curvePotentialX T (fun _ ↦ 0) q x t +
          curvePotentialX T s v x t + curvePotentialX T (fun τ ↦ -s τ) v x t) (𝓝[<] (s t))
          (𝓝 (initPotentialX s₀ u₀ (s t) t + 2 * curvePotentialX T (fun _ ↦ 0) q (s t) t +
            ((1 / 2) * v t + curvePotentialX T s v (s t) t) +
            curvePotentialX T (fun τ ↦ -s τ) v (s t) t)) at htot
      rw [hval] at htot
      exact htot.congr fun x ↦ (stefanLayerTempX_def T s₀ u₀ q s v x t).symm
    have hev_lt : (fun x ↦ derivWithin (fun y ↦ u y t) (Icc 0 (s t)) x) =ᶠ[𝓝[<] (s t)]
        fun x ↦ stefanLayerTempX T s₀ u₀ q s v x t := by
      filter_upwards [Ioo_mem_nhdsLT hst_pos] with x hx
      exact hdx_eq x hx
    have heq := tendsto_nhds_unique (hLHS.congr' hev_lt) hRHS
    dsimp only [v_cont]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht_pos)]
    linarith
  have hae_v : ∀ᵐ τ ∂volume, τ ∈ uIoc 0 T → v τ = v_cont τ := by
    have hzero : volume J = 0 := hq_flux.jump_countable.measure_zero volume
    filter_upwards [compl_mem_ae_iff.mpr hzero] with τ hτ hτ_mem
    rw [uIoc_of_le hT.le] at hτ_mem
    exact hv_eq_vc τ ⟨hτ_mem, hτ⟩
  have hvc_cont : ContinuousOn v_cont (Icc 0 T) := by
    have h1_pos : ContinuousOn (fun t ↦ 2 * initPotentialX s₀ u₀ (s t) t) (Ioc 0 T) := by
      intro t ht
      have hc := (continuousAt_initPotential_derivs_pos hs₀.le hu₀_c1.continuousOn hu₀_s₀
        (s t) ht.1).1
      have hs_c : ContinuousWithinAt s (Ioc 0 T) t :=
        (hcore.s_cont t ⟨ht.1.le, ht.2⟩).mono Ioc_subset_Icc_self
      exact (hc.comp_continuousWithinAt (f := fun τ ↦ (s τ, τ))
        (hs_c.prodMk continuousWithinAt_id)).const_mul 2
    have hs_rate : Tendsto (fun t : ℝ ↦ (s t - s₀) / Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun t ↦ max L 0 * Real.sqrt t) ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT hT] with t ht
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.mpr ht.1), ← hcore.s_init]
        have hlip := hcore.s_lip t ⟨ht.1.le, ht.2.le⟩ 0 ⟨le_rfl, hT.le⟩
        rw [sub_zero, abs_of_pos ht.1] at hlip
        have hlip' : |s t - s 0| ≤ max L 0 * t :=
          hlip.trans (mul_le_mul_of_nonneg_right (le_max_left L 0) ht.1.le)
        rw [div_le_iff₀ (Real.sqrt_pos.mpr ht.1)]
        calc |s t - s 0| ≤ max L 0 * t := hlip'
          _ = max L 0 * Real.sqrt t * Real.sqrt t := by
              rw [mul_assoc, Real.mul_self_sqrt ht.1.le]
      · simpa only [Real.sqrt_zero, mul_zero] using
          ((Real.continuous_sqrt.tendsto 0).const_mul (max L 0)).mono_left nhdsWithin_le_nhds
    have h1_zero : Tendsto (fun t ↦ 2 * initPotentialX s₀ u₀ (s t) t) (𝓝[>] 0)
        (𝓝 (derivWithin u₀ (Icc 0 s₀) s₀)) :=
      tendsto_two_mul_initPotentialX_at_zero hs₀ hu₀_c1 hu₀_s₀ hs_rate
    have h2_cont : ContinuousOn (fun t ↦ 4 * curvePotentialX T (fun _ ↦ 0) q (s t) t) (Icc 0 T)
      := by
      intro t ht
      have hc := (offCurve_c21_curvePotential (x₀ := s t) (t₀ := t) (γ := fun _ ↦ 0)
        continuousOn_const hq_meas_T (fun τ hτ ↦ hqBar τ hτ.1) ht (hcore.s_pos t ht).ne').1.1
      exact (hc.comp_continuousWithinAt (f := fun τ ↦ (s τ, τ))
        ((hcore.s_cont t ht).prodMk continuousWithinAt_id)).const_mul 4
    have h3_cont : ContinuousOn (fun t ↦ 2 * curvePotentialX T s v (s t) t) (Icc 0 T) :=
      (continuousOn_onCurve_curvePotentialX hT.le hcore.s_lip hv_meas hv_bdd).const_mul 2
    have h4_cont : ContinuousOn (fun t ↦ 2 * curvePotentialX T (fun τ ↦ -s τ) v (s t) t)
        (Icc 0 T) := by
      intro t ht
      have hc := (offCurve_c21_curvePotential (x₀ := s t) (t₀ := t) hcore.s_cont.neg hv_meas hv_bdd
        ht (by linarith [hcore.s_pos t ht] : s t ≠ -s t)).1.1
      exact (hc.comp_continuousWithinAt (f := fun τ ↦ (s τ, τ))
        ((hcore.s_cont t ht).prodMk continuousWithinAt_id)).const_mul 2
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have hval0 : v_cont 0 = derivWithin u₀ (Icc 0 s₀) s₀ := by
        dsimp only [v_cont]; exact ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h
      rw [ContinuousWithinAt, hval0]
      have h20 : Tendsto (fun τ ↦ 4 * curvePotentialX T (fun _ ↦ 0) q (s τ) τ)
          (𝓝[Ioc 0 T] 0) (𝓝 0) := by
        simpa only [curvePotentialX_of_nonpos hT.le _ _ _ le_rfl, mul_zero] using
          ((h2_cont 0 ⟨le_rfl, hT.le⟩).mono Ioc_subset_Icc_self).tendsto
      have h30 : Tendsto (fun τ ↦ 2 * curvePotentialX T s v (s τ) τ) (𝓝[Ioc 0 T] 0) (𝓝 0) := by
        simpa only [curvePotentialX_of_nonpos hT.le _ _ _ le_rfl, mul_zero] using
          ((h3_cont 0 ⟨le_rfl, hT.le⟩).mono Ioc_subset_Icc_self).tendsto
      have h40 : Tendsto (fun τ ↦ 2 * curvePotentialX T (fun r ↦ -s r) v (s τ) τ)
          (𝓝[Ioc 0 T] 0) (𝓝 0) := by
        simpa only [curvePotentialX_of_nonpos hT.le _ _ _ le_rfl, mul_zero] using
          ((h4_cont 0 ⟨le_rfl, hT.le⟩).mono Ioc_subset_Icc_self).tendsto
      have hsum : Tendsto v_cont (𝓝[Ioc 0 T] 0) (𝓝 (derivWithin u₀ (Icc 0 s₀) s₀)) := by
        have h := (((h1_zero.mono_left (nhdsWithin_mono 0 fun _ (h : _ ∈ Ioc 0 T) ↦ h.1)).add
          h20).add h30).add h40
        simp only [add_zero] at h
        refine h.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun τ hτ ↦ ?_)
        dsimp only [v_cont]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hτ.1), stefanLayerTempX_def]; ring
      have hsplit : Icc (0 : ℝ) T = {0} ∪ Ioc 0 T := by
        ext r; simp only [mem_Icc, mem_union, mem_singleton_iff, mem_Ioc]
        exact ⟨fun ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h1).imp Eq.symm (fun h ↦ ⟨h, h2⟩),
          fun h ↦ h.elim (fun hr ↦ by rw [hr]; exact ⟨le_rfl, hT.le⟩) (fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩)⟩
      rw [hsplit, nhdsWithin_union, tendsto_sup]
      refine ⟨?_, hsum⟩
      rw [nhdsWithin_singleton, tendsto_pure_left]
      exact fun _ hU ↦ mem_of_mem_nhds (hval0 ▸ hU)
    · have hsum_c : ContinuousWithinAt
          (fun τ ↦ 2 * initPotentialX s₀ u₀ (s τ) τ +
            4 * curvePotentialX T (fun _ ↦ 0) q (s τ) τ +
            2 * curvePotentialX T s v (s τ) τ +
            2 * curvePotentialX T (fun r ↦ -s r) v (s τ) τ) (Ioc 0 T) t :=
        (((h1_pos t ⟨ht_pos, ht.2⟩).add ((h2_cont t ht).mono Ioc_subset_Icc_self)).add
          ((h3_cont t ht).mono Ioc_subset_Icc_self)).add ((h4_cont t ht).mono Ioc_subset_Icc_self)
      have hvc_eq : ∀ τ ∈ Ioc 0 T,
          v_cont τ = 2 * initPotentialX s₀ u₀ (s τ) τ +
            4 * curvePotentialX T (fun _ ↦ 0) q (s τ) τ +
            2 * curvePotentialX T s v (s τ) τ +
            2 * curvePotentialX T (fun r ↦ -s r) v (s τ) τ := fun τ hτ ↦ by
        dsimp only [v_cont]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hτ.1), stefanLayerTempX_def]; ring
      have hc_ioc : ContinuousWithinAt v_cont (Ioc 0 T) t :=
        hsum_c.congr (fun τ hτ ↦ hvc_eq τ hτ) (hvc_eq t ⟨ht_pos, ht.2⟩)
      exact hc_ioc.mono_of_mem_nhdsWithin (Filter.mem_of_superset
        (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds ht_pos)))
        fun τ ⟨hτ1, hτ2⟩ ↦ ⟨hτ2, hτ1.2⟩)
  have hint_v_T : IntervalIntegrable v volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    exact (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := max Mv 0)).mono' hv_meas
      (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦
        (Real.norm_eq_abs _).trans_le (hv_bdd τ ⟨hτ.1.le, hτ.2⟩))
  have hs_int_v : ∀ t ∈ Icc 0 T, s t = s₀ - ∫ τ in (0 : ℝ)..t, v τ := by
    let Φ : ℝ → ℝ := fun τ ↦ s τ + ∫ r in (0 : ℝ)..τ, v r
    have hΦ_cont : ContinuousOn Φ (Icc 0 T) :=
      hcore.s_cont.add
        ((intervalIntegral.continuousOn_primitive_interval' hint_v_T left_mem_uIcc).mono
          (uIcc_of_le hT.le ▸ Subset.rfl))
    have hΦ_eq := eq_const_on_Icc_of_eq_on_jumpFree_Icc hT.le hq_flux.jump_locally_finite hΦ_cont
      fun t₁ t₂ ht₁ ht₁₂ ht₂T hsub ↦ by
        have hsub_IocJ : Icc t₁ t₂ ⊆ Ioc 0 T \ J :=
          fun r hr ↦ ⟨⟨(hsub hr).1, hr.2.trans ht₂T.le⟩, (hsub hr).2⟩
        have hftc : (∫ τ in t₁..t₂, deriv s τ) = s t₂ - s t₁ :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun τ hτ ↦ (hcore.s_diff τ (hsub_IocJ (uIcc_of_le ht₁₂.le ▸ hτ))).hasDerivAt)
            ((hcore.s_deriv_cont.mono hsub_IocJ).intervalIntegrable_of_Icc ht₁₂.le)
        have hv_neg : (∫ τ in t₁..t₂, v τ) = -(∫ τ in t₁..t₂, deriv s τ) := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
          have hτ' := hsub_IocJ (uIcc_of_le ht₁₂.le ▸ hτ)
          dsimp only [v]; rw [Set.indicator_of_mem hτ', (hcore.stefan_cond τ hτ').deriv, neg_neg]
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hint_v_T.mono_set (uIcc_subset_uIcc_left
            (by rw [uIcc_of_le hT.le]; exact ⟨ht₁.le, (ht₁₂.trans ht₂T).le⟩)))
          (hint_v_T.mono_set (by
            rw [uIcc_of_le ht₁₂.le, uIcc_of_le hT.le]
            exact fun r hr ↦ ⟨ht₁.le.trans hr.1, hr.2.trans ht₂T.le⟩))
        dsimp only [Φ]; linarith
    intro t ht
    have h := hΦ_eq t ht
    dsimp only [Φ] at h
    rw [intervalIntegral.integral_same, add_zero, hcore.s_init] at h
    linarith
  have hcpX_eq : ∀ (γ : ℝ → ℝ) (x t : ℝ),
      curvePotentialX T γ v x t = curvePotentialX T γ v_cont x t := fun γ x t ↦ by
    rw [curvePotentialX_def, curvePotentialX_def]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae_v] with τ hτ hτ_mem
    rw [hτ hτ_mem]
  refine ⟨⟨hvc_cont, by dsimp only [v_cont]; exact ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
    fun t ht ↦ ⟨?_, hcore.s_pos t ht⟩, fun t ht ↦ ?_⟩, hv_eq_vc⟩
  · rw [hs_int_v t ht]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae_v] with τ hτ hτ_mem
    rw [uIoc_of_le ht.1] at hτ_mem
    exact hτ (uIoc_of_le hT.le ▸ ⟨hτ_mem.1, hτ_mem.2.trans ht.2⟩)
  · dsimp only [v_cont]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht.1),
      stefanLayerTempX_def, stefanLayerTempX_def,
      hcpX_eq s (s t) t, hcpX_eq (fun τ ↦ -s τ) (s t) t]

private lemma normalizedCoreSol_of_classicalSol
    {s₀ T : ℝ} {u₀ q : ℝ → ℝ} {J : Set ℝ} {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hs₀ : 0 < s₀)
    (hu₀_c1 : ContDiffOn ℝ 1 u₀ (Icc 0 s₀))
    (hu₀_nn : ∀ x ∈ Icc 0 s₀, 0 ≤ u₀ x)
    (hu₀_s₀ : u₀ s₀ = 0)
    (hq_flux : IsBoundedPiecewiseContinuousFlux q J)
    (hq_nn : ∀ t ≥ 0, 0 ≤ q t)
    (hsol : IsOnePhaseClassicalSol (unitOnePhaseMaterial 0) s₀ u₀ q J u s) :
    ∃ K : ℝ, 0 ≤ K ∧ NormalizedCoreSol T s₀ K K u₀ q J u s := by
  obtain ⟨ymax, _, hmax_G⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hs₀.le⟩
    (continuous_abs.comp_continuousOn
      (hu₀_c1.continuousOn_derivWithin (uniqueDiffOn_Icc hs₀) le_rfl))
  set G : ℝ := |derivWithin u₀ (Icc 0 s₀) ymax|
  obtain ⟨qBar, hqBar_nn, hqBar⟩ := hq_flux.exists_bound
  have hlip := onePhaseClassicalSol_global_lipschitz hs₀ hsol hu₀_c1 hu₀_nn hu₀_s₀
    (fun x hx ↦ isMaxOn_iff.mp hmax_G x hx) hq_flux hq_nn
    (fun t ht ↦ (le_abs_self _).trans (hqBar t ht))
  simp only [unitOnePhaseMaterial_conductivity, div_one, stefanCoeff_unitOnePhaseMaterial,
    one_mul] at hlip
  set K : ℝ := max qBar G
  have hK_nn : 0 ≤ K := hqBar_nn.trans (le_max_left qBar G)
  refine ⟨K, hK_nn, ?_⟩
  exact
    { s_init := hsol.interface_init
      s_pos := fun t ht ↦ hsol.interface_pos t ht.1
      s_cont := hsol.interface_continuousOn.mono fun _ ht ↦ ht.1
      s_lip := fun t₁ ht₁ t₂ ht₂ ↦ hlip.2.2 t₁ ht₁.1 t₂ ht₂.1
      s_diff := fun t ht ↦ hsol.interface_differentiable_compl t ⟨ht.1.1, ht.2⟩
      s_deriv_cont := hsol.interface_deriv_continuousOn.mono fun _ ht ↦ ⟨ht.1.1, ht.2⟩
      u_cont := hsol.temp_continuousOn.mono fun p hp ↦ ⟨hp.1.1, hp.2⟩
      u_init := hsol.temp_init
      u_iface := fun t ht ↦ hsol.temp_interface t ht.1
      u_dx := fun t ht ↦ hsol.temp_diff_space_interior t ht.1
      u_dxx := fun t ht ↦ hsol.temp_diff2_space_interior t ht.1
      u_dt := fun t ht ↦ hsol.temp_diff_time_interior t ht.1
      u_dxx_cont := hsol.temp_deriv2_space_continuousOn_interior.mono fun p hp ↦ ⟨hp.1.1, hp.2⟩
      u_dt_cont := hsol.temp_deriv_time_continuousOn_interior.mono fun p hp ↦ ⟨hp.1.1, hp.2⟩
      u_heat := fun t ht x hx ↦ by
        simpa only [thermalDiffusivity_unitOnePhaseMaterial, one_mul] using
          hsol.heat_eq t ht.1 x hx
      u_dw_eq := fun t ht x hx ↦ hsol.derivWithin_eq_deriv_interior ⟨ht.1.1, ht.2⟩ hx
      u_dw_cont := hsol.temp_derivWithin_space_continuousOn.mono
        fun p hp ↦ ⟨⟨hp.1.1.1, hp.1.2⟩, hp.2⟩
      left_neumann := fun t ht ↦ by
        have h := hsol.left_neumann t ⟨ht.1.1, ht.2⟩
        simp only [unitOnePhaseMaterial_conductivity, neg_mul, one_mul] at h
        exact h
      stefan_cond := fun t ht ↦ by
        have h := hsol.stefan_cond t ⟨ht.1.1, ht.2⟩
        simp only [stefanCoeff_unitOnePhaseMaterial, neg_mul, one_mul] at h
        exact h
      v_bdd := fun t ht ↦ by
        obtain ⟨hlo, hhi, _, _⟩ := hlip.1 t ⟨ht.1.1, ht.2⟩
        exact abs_le.mpr ⟨hlo, hhi.trans hK_nn⟩ }

/-- **Green's identity layer-potential representation**: every normalized (`α = β = k = 1`,
`T_m = 0`) classical one-phase Stefan solution `(u, s)` equals its Stefan layer potential
`stefanLayerTemp T s₀ u₀ q s v` throughout `(0, s(t)) × (0, T]`, where
`v(τ) = ∂_x^{rel} u(s(τ), τ)` on `(0, T] \ J` and `0` otherwise. -/
theorem onePhaseClassicalSol_layer_representation
    {s₀ T : ℝ} {u₀ q : ℝ → ℝ} {J : Set ℝ} {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hT : 0 < T) (hs₀ : 0 < s₀)
    (hu₀_c1 : ContDiffOn ℝ 1 u₀ (Icc 0 s₀))
    (hu₀_nn : ∀ x ∈ Icc 0 s₀, 0 ≤ u₀ x)
    (hu₀_s₀ : u₀ s₀ = 0)
    (hq_flux : IsBoundedPiecewiseContinuousFlux q J)
    (hq_nn : ∀ t ≥ 0, 0 ≤ q t)
    (hsol : IsOnePhaseClassicalSol (unitOnePhaseMaterial 0) s₀ u₀ q J u s) :
    let v : ℝ → ℝ := Set.indicator (Ioc 0 T \ J)
      (fun τ ↦ derivWithin (fun y ↦ u y τ) (Icc 0 (s τ)) (s τ))
    ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 (s t),
      u x t = stefanLayerTemp T s₀ u₀ q s v x t := by
  obtain ⟨K, _, hcore⟩ := normalizedCoreSol_of_classicalSol (T := T) hs₀ hu₀_c1 hu₀_nn hu₀_s₀
    hq_flux hq_nn hsol
  exact layer_representation_core hT hs₀ hu₀_c1.continuousOn hu₀_s₀ hq_flux hcore

/-- **Volterra pair extraction**: for every normalized (`α = β = k = 1`, `T_m = 0`) classical
one-phase Stefan solution `(u, s)` and every horizon `T > 0`, the continuous trace
`v_cont(t) = 2 * stefanLayerTempX T s₀ u₀ q s v (s t) t` (extended by `u₀'(s₀)` for `t ≤ 0`)
forms an `IsHorizonVolterraPair` with `s` on `[0, T]`. -/
theorem onePhaseClassicalSol_volterra_pair
    {s₀ T : ℝ} {u₀ q : ℝ → ℝ} {J : Set ℝ} {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hT : 0 < T) (hs₀ : 0 < s₀)
    (hu₀_c1 : ContDiffOn ℝ 1 u₀ (Icc 0 s₀))
    (hu₀_nn : ∀ x ∈ Icc 0 s₀, 0 ≤ u₀ x)
    (hu₀_s₀ : u₀ s₀ = 0)
    (hq_flux : IsBoundedPiecewiseContinuousFlux q J)
    (hq_nn : ∀ t ≥ 0, 0 ≤ q t)
    (hsol : IsOnePhaseClassicalSol (unitOnePhaseMaterial 0) s₀ u₀ q J u s) :
    let v : ℝ → ℝ := Set.indicator (Ioc 0 T \ J)
      (fun τ ↦ derivWithin (fun y ↦ u y τ) (Icc 0 (s τ)) (s τ))
    let v_cont : ℝ → ℝ := fun t ↦
      if t ≤ 0 then derivWithin u₀ (Icc 0 s₀) s₀
      else 2 * stefanLayerTempX T s₀ u₀ q s v (s t) t
    IsHorizonVolterraPair T s₀ u₀ q v_cont s := by
  obtain ⟨K, _, hcore⟩ := normalizedCoreSol_of_classicalSol (T := T) hs₀ hu₀_c1 hu₀_nn hu₀_s₀
    hq_flux hq_nn hsol
  exact (volterra_pair_core hT hs₀ hu₀_c1 hu₀_s₀ hq_flux hcore).1

/-- **Volterra pair and closed-domain layer representation for `PDE.IsOnePhaseStefanSolution`**:
every normalized (`α = β = k = 1`, `T_m = 0`) solution `(u, s)` of `PDE.IsOnePhaseStefanSolution`
with `C¹([0, s₀])` compatible initial data and bounded piecewise-continuous flux admits on every
horizon `T > 0` a continuous Volterra density `v_cont` forming an `IsHorizonVolterraPair` with `s`
such that `u(x, t) = stefanLayerTemp T s₀ u₀ q s v_cont x t` for all `t ∈ (0, T]` and
`x ∈ [0, s(t)]`. -/
theorem isOnePhaseStefanSolution_layer_volterra_pair
    {s₀ T : ℝ} {u₀ q : ℝ → ℝ} {J : Set ℝ} {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hT : 0 < T) (hs₀ : 0 < s₀)
    (hu₀_c1 : ContDiffOn ℝ 1 u₀ (Icc 0 s₀)) (hu₀_s₀ : u₀ s₀ = 0)
    (hq_flux : IsBoundedPiecewiseContinuousFlux q J)
    (hsol : PDE.IsOnePhaseStefanSolution 1 1 1 0 s₀ u₀ q u s) :
    ∃ v_cont : ℝ → ℝ,
      IsHorizonVolterraPair T s₀ u₀ q v_cont s ∧
      ∀ t ∈ Ioc 0 T, ∀ x ∈ Icc 0 (s t),
        u x t = stefanLayerTemp T s₀ u₀ q s v_cont x t := by
  obtain ⟨Tx, Txx, Tt, hTxx, hTt, hTx_rlat, hTx_s, hint, hstefan, hleft⟩ := hsol.exists_derivatives
  obtain ⟨τm, _, hmax_v⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT.le⟩
    (continuous_abs.comp_continuousOn (hTx_s.mono fun _ h ↦ h.1))
  set Mv : ℝ := |Tx (s τm) τm|
  have hMv_bd : ∀ τ ∈ Icc 0 T, |Tx (s τ) τ| ≤ Mv := fun τ hτ ↦ isMaxOn_iff.mp hmax_v τ hτ
  have hs_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, |s t₁ - s t₂| ≤ Mv * |t₁ - t₂| :=
    fun t₁ h₁ t₂ h₂ ↦ by
    have hmv := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := s) (f' := fun τ ↦ -1 * Tx (s τ) τ) (C := Mv)
      (fun τ (hτ : τ ∈ Icc 0 T) ↦ (hstefan τ hτ.1).2.mono fun _ (hr : _ ∈ Icc 0 T) ↦ hr.1)
      (fun τ hτ ↦ by rw [Real.norm_eq_abs, neg_one_mul, abs_neg]; exact hMv_bd τ hτ) h₂ h₁
    simpa only [Real.norm_eq_abs] using hmv
  have hdw_eq : ∀ t ∈ Ioc 0 T \ J, ∀ x ∈ Icc 0 (s t),
      derivWithin (fun y ↦ u y t) (Icc 0 (s t)) x = Tx x t := fun t ht x hx ↦ by
    have hu_uniq := uniqueDiffOn_Icc (hsol.s_pos ht.1.1.le) x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · exact (hleft t ht.1.1 (hq_flux.continuousAt_compl ⟨ht.1.1, ht.2⟩)).2.1.derivWithin hu_uniq
    · rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
      · exact (hstefan t ht.1.1.le).1.derivWithin hu_uniq
      · exact (hint t ht.1.1 x ⟨hx_pos, hx_lt⟩).1.hasDerivWithinAt.derivWithin hu_uniq
  have hTx_cont_compl : ContinuousOn (Function.uncurry Tx)
      {p : ℝ × ℝ | p.2 ∈ Ioc 0 T \ J ∧ p.1 ∈ Icc 0 (s p.2)} := by
    rintro ⟨x₀, t₀⟩ ⟨ht₀, hx₀⟩
    rcases eq_or_lt_of_le hx₀.1 with rfl | hx_pos
    · exact ((hleft t₀ ht₀.1.1 (hq_flux.continuousAt_compl ⟨ht₀.1.1, ht₀.2⟩)).1).mono
        fun p hp ↦ ⟨hp.1.1.1, hp.2⟩
    · exact (hTx_rlat (x₀, t₀) ⟨ht₀.1.1, hx_pos, hx₀.2⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds ((isOpen_lt continuous_const continuous_fst).mem_nhds hx_pos)))
          fun p ⟨hp1, hp2⟩ ↦ ⟨hp1.1.1.1, hp2, hp1.2.2⟩)
  have hcore : NormalizedCoreSol T s₀ Mv Mv u₀ q J u s :=
    { s_init := hsol.s_zero
      s_pos := fun t ht ↦ hsol.s_pos ht.1
      s_cont := hsol.continuousOn_s.mono fun _ ht ↦ ht.1
      s_lip := hs_lip
      s_diff := fun t ht ↦ (hsol.hasDerivAt_s ht.1.1).differentiableAt
      s_deriv_cont := (continuousOn_const.mul (hTx_s.mono (t :=
        Ioc 0 T \ J) fun _ ht ↦ ht.1.1.le)).congr
        fun t ht ↦ ((hstefan t ht.1.1.le).2.hasDerivAt (Ici_mem_nhds ht.1.1)).deriv
      u_cont := hsol.continuousOn_T.mono fun p hp ↦ ⟨hp.1.1, hp.2⟩
      u_init := fun _ hx ↦ hsol.init_eq hx
      u_iface := fun t ht ↦ hsol.interface_eq ht.1.le
      u_dx := fun t ht x hx ↦ (hint t ht.1 x hx).1.differentiableAt
      u_dxx := fun t ht x hx ↦ ((hint t ht.1 x hx).2.1.congr_of_eventuallyEq
        (Filter.Eventually.mono (Ioo_mem_nhds hx.1 hx.2)
          fun y hy ↦ (hint t ht.1 y hy).1.deriv)).differentiableAt
      u_dt := fun t ht x hx ↦ (hint t ht.1 x hx).2.2.1.differentiableAt
      u_dxx_cont := (hTxx.mono (t := {p : ℝ × ℝ | p.2 ∈ Ioc 0 T ∧ p.1 ∈ Ioo 0 (s p.2)})
        fun p hp ↦ ⟨hp.1.1, hp.2⟩).congr fun p hp ↦
          ((hint p.2 hp.1.1 p.1 hp.2).2.1.congr_of_eventuallyEq
            (Filter.Eventually.mono (Ioo_mem_nhds hp.2.1 hp.2.2)
              fun y hy ↦ (hint p.2 hp.1.1 y hy).1.deriv)).deriv
      u_dt_cont := (hTt.mono (t := {p : ℝ × ℝ | p.2 ∈ Ioc 0 T ∧ p.1 ∈ Ioo 0 (s p.2)})
        fun p hp ↦ ⟨hp.1.1, hp.2⟩).congr fun p hp ↦ (hint p.2 hp.1.1 p.1 hp.2).2.2.1.deriv
      u_heat := fun t ht x hx ↦ by
        have hev : deriv (fun y ↦ u y t) =ᶠ[𝓝 x] fun y ↦ Tx y t :=
          Filter.Eventually.mono (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ (hint t ht.1 y hy).1.deriv
        rw [(hint t ht.1 x hx).2.2.1.deriv,
          ((hint t ht.1 x hx).2.1.congr_of_eventuallyEq hev).deriv, (hint t ht.1 x hx).2.2.2,
          one_mul]
      u_dw_eq := fun t ht x hx ↦ by
        rw [hdw_eq t ht x (Ioo_subset_Icc_self hx), (hint t ht.1.1 x hx).1.deriv]
      u_dw_cont := hTx_cont_compl.congr fun p hp ↦ hdw_eq p.2 hp.1 p.1 hp.2
      left_neumann := fun t ht ↦ by
        rw [hdw_eq t ht 0 (left_mem_Icc.mpr (hsol.s_pos ht.1.1.le).le)]
        simpa only [neg_one_mul] using (hleft t ht.1.1 (hq_flux.continuousAt_compl ⟨ht.1.1,
          ht.2⟩)).2.2
      stefan_cond := fun t ht ↦ by
        rw [hdw_eq t ht (s t) (right_mem_Icc.mpr (hsol.s_pos ht.1.1.le).le)]
        simpa only [neg_one_mul] using (hstefan t ht.1.1.le).2.hasDerivAt (Ici_mem_nhds ht.1.1)
      v_bdd := fun t ht ↦ by
        rw [hdw_eq t ht (s t) (right_mem_Icc.mpr (hsol.s_pos ht.1.1.le).le)]
        exact hMv_bd t ⟨ht.1.1.le, ht.1.2⟩ }
  let v : ℝ → ℝ := Set.indicator (Ioc 0 T \ J)
    (fun τ ↦ derivWithin (fun y ↦ u y τ) (Icc 0 (s τ)) (s τ))
  let v_cont : ℝ → ℝ := fun t ↦
    if t ≤ 0 then derivWithin u₀ (Icc 0 s₀) s₀
    else 2 * stefanLayerTempX T s₀ u₀ q s v (s t) t
  obtain ⟨hp_vp, hv_eq_vc⟩ := volterra_pair_core hT hs₀ hu₀_c1 hu₀_s₀ hq_flux hcore
  have hrep := layer_representation_core hT hs₀ hu₀_c1.continuousOn hu₀_s₀ hq_flux hcore
  have hae_v : ∀ᵐ τ ∂volume, τ ∈ uIoc 0 T → v τ = v_cont τ := by
    filter_upwards [compl_mem_ae_iff.mpr (hq_flux.jump_countable.measure_zero volume)]
      with τ hτ hτ_mem
    rw [uIoc_of_le hT.le] at hτ_mem; exact hv_eq_vc τ ⟨hτ_mem, hτ⟩
  have hlayer_eq : ∀ x t, stefanLayerTemp T s₀ u₀ q s v x t =
      stefanLayerTemp T s₀ u₀ q s v_cont x t := fun x t ↦ by
    rw [stefanLayerTemp_def, stefanLayerTemp_def]
    have hcp : ∀ γ : ℝ → ℝ, curvePotential T γ v x t = curvePotential T γ v_cont x t := fun γ ↦ by
      rw [curvePotential_def, curvePotential_def]
      exact intervalIntegral.integral_congr_ae (by filter_upwards [hae_v] with τ hτ h; rw [hτ h])
    rw [hcp s, hcp (fun τ ↦ -s τ)]
  refine ⟨v_cont, hp_vp, fun t ht x hx ↦ ?_⟩
  have hst : 0 < s t := hsol.s_pos ht.1.le
  have hc1 : ContinuousOn (fun y ↦ u y t) (Icc 0 (s t)) := hsol.continuousOn_T_slice ht.1.le
  have hc2 : ContinuousOn (fun y ↦ stefanLayerTemp T s₀ u₀ q s v_cont y t) (Icc 0 (s t)) :=
    (continuousOn_stefanLayerTemp hT.le hs₀.le hu₀_c1.continuousOn hu₀_s₀
      (flux_to_isPiecewiseContinuousOnIci hq_flux) hp_vp).comp
      (continuousOn_id.prodMk continuousOn_const) fun _ _ ↦ ht.2
  have hne : (𝓝[Ioo 0 (s t)] x).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hst.ne]; exact hx)
  have h1 : Tendsto (fun y ↦ u y t) (𝓝[Ioo 0 (s t)] x) (𝓝 (u x t)) :=
    (hc1 x hx).mono Ioo_subset_Icc_self
  have h2 : Tendsto (fun y ↦ stefanLayerTemp T s₀ u₀ q s v_cont y t) (𝓝[Ioo 0 (s t)] x)
      (𝓝 (stefanLayerTemp T s₀ u₀ q s v_cont x t)) := (hc2 x hx).mono Ioo_subset_Icc_self
  exact tendsto_nhds_unique h1 (h2.congr' (Filter.Eventually.mono self_mem_nhdsWithin
    fun y hy ↦ ((hrep t ht y hy).trans (hlayer_eq y t)).symm))

end PaperLib.StefanProblem
