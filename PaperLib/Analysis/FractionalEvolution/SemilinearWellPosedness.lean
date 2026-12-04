/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FractionalEvolution.GraphDomainSemilinear

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Classical and Strong Semilinear Well-Posedness via Graph-Norm and Smoothing Spaces

Establishes three local well-posedness theorems for semilinear evolution problems
`u'(t) = -B u(t) + F(u(t))` driven by a nonnegative self-adjoint `B : H →ₗ.[ℝ] H`:
1. classical well-posedness (`exists_classical_semilinear_of_graphDom_lipschitz`,
   `unique_classical_semilinear_of_graphDom_lipschitz`) for nonlinearities locally Lipschitz on
   the graph domain `GraphDom B`;
2. Pazy's classical regularity theorem (`duhamel_isClassical_of_holder`) for inhomogeneous
   Duhamel integrals with Hölder-continuous forcing;
3. intermediate-space strong well-posedness (`exists_strong_semilinear_of_intermediate_space`,
   `unique_strong_semilinear_of_intermediate_space`) under analytic semigroup smoothing bounds.

## Main declarations

* `FractionalEvolution.exists_classical_semilinear_of_graphDom_lipschitz`,
  `unique_classical_semilinear_of_graphDom_lipschitz`: graph-Lipschitz classical well-posedness.
* `FractionalEvolution.duhamel_isClassical_of_holder`: Pazy Hölder inhomogeneous classicality.
* `FractionalEvolution.exists_strong_semilinear_of_intermediate_space`,
  `unique_strong_semilinear_of_intermediate_space`: intermediate-space strong well-posedness.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped InnerProductSpace LinearPMap NNReal Topology

namespace FractionalEvolution

private lemma continuousOn_comp_lipschitz_ball {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] {F : X → Y} {r L : ℝ} (_hL : 0 ≤ L)
    (hFlip : ∀ x y : X, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖F x - F y‖ ≤ L * ‖x - y‖)
    {s : Set ℝ} {u : ℝ → X} (hu : ContinuousOn u s) (hbd : ∀ t ∈ s, ‖u t‖ ≤ r) :
    ContinuousOn (fun t ↦ F (u t)) s := fun t₀ ht₀ ↦ by
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_nhdsWithin_of_forall fun t ht ↦ hFlip _ _ (hbd t ht) (hbd t₀ ht₀)) ?_
  simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp (hu t₀ ht₀).tendsto).const_mul L

/-! ### 3. Graph-Lipschitz, Pazy Hölder, and intermediate-space well-posedness -/

section WellPosednessHelpers

private lemma clamp_mem_Icc {T : ℝ} (hT : 0 ≤ T) (s : ℝ) : min (max s 0) T ∈ Icc 0 T :=
  ⟨le_min (le_max_right s 0) hT, min_le_right _ _⟩

private lemma clamp_eq_of_mem {T s : ℝ} (hs : s ∈ Icc 0 T) : min (max s 0) T = s := by
  simp only [max_eq_left hs.1, min_eq_left hs.2]

private lemma continuous_clamp (T : ℝ) : Continuous (fun s : ℝ ↦ min (max s 0) T) :=
  (continuous_id.max continuous_const).min continuous_const

private lemma integrableOn_Ioc_of_continuousOn_Icc {X : Type*} [NormedAddCommGroup X]
    {f : ℝ → X} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) : IntegrableOn f (Ioc a b) volume :=
  (hf.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

private lemma integrableOn_Ioc_realOp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (S : StronglyContinuousSemigroup X) {f : ℝ → X} {T t : ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    IntegrableOn (fun s ↦ S.realOperator (t - s) (f s)) (Ioc 0 t) volume :=
  integrableOn_Ioc_of_continuousOn_Icc (S.continuousOn_realOperator_apply
    (continuous_const.sub continuous_id).continuousOn (hf.mono (Icc_subset_Icc_right ht.2)))

private lemma ae_Ioc_sub_pos {a t : ℝ} : ∀ᵐ s ∂volume.restrict (Ioc a t), 0 < t - s := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (Real.volume_singleton (a := t)))] with s hs hne
  exact sub_pos.mpr (lt_of_le_of_ne hs.2 hne)

private lemma integrableOn_const_add_mul_sub_rpow {α a t C₀ C₁ : ℝ} (hα : -1 < α) (hat : a ≤ t) :
    IntegrableOn (fun s ↦ C₀ + C₁ * (t - s) ^ α) (Ioc a t) volume ∧
      ∫ s in Ioc a t, (C₀ + C₁ * (t - s) ^ α) =
        C₀ * (t - a) + C₁ * ((t - a) ^ (α + 1) / (α + 1)) := by
  have hrp : IntervalIntegrable (fun s ↦ (t - s) ^ α) volume a t := by
    simpa only [sub_zero, sub_sub_cancel] using
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - a) hα).comp_sub_left t).symm
  refine ⟨(integrableOn_const (hs := measure_Ioc_lt_top.ne)).add
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mp (hrp.const_mul C₁)), ?_⟩
  rw [← intervalIntegral.integral_of_le hat,
    intervalIntegral.integral_add intervalIntegrable_const (hrp.const_mul C₁),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun r : ℝ ↦ r ^ α) t,
    integral_rpow (Or.inl hα), sub_self, Real.zero_rpow (by linarith), sub_zero, mul_comm (t - a)]

private lemma continuousOn_of_holder {X : Type*} [NormedAddCommGroup X] {f : ℝ → X}
    {s : Set ℝ} {C ν : ℝ} (hν : 0 < ν)
    (hf : ∀ a ∈ s, ∀ b ∈ s, ‖f b - f a‖ ≤ C * |b - a| ^ ν) : ContinuousOn f s := fun a ha ↦ by
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_nhdsWithin_of_forall fun b hb ↦ hf a ha b hb) ?_
  simpa only [sub_self, abs_zero, Real.zero_rpow hν.ne', mul_zero] using
    ((((continuous_sub_right a).abs.rpow_const fun _ ↦ Or.inr hν.le).const_mul
      C).continuousAt (x := a)).tendsto.mono_left nhdsWithin_le_nhds

private lemma continuousOn_linear_Ioi_prod {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] (K : ℝ → X → Y) (M : ℝ → ℝ)
    (hK_sub : ∀ {r : ℝ}, 0 < r → ∀ x y : X, ‖K r x - K r y‖ ≤ M r * ‖x - y‖)
    (hM_anti : AntitoneOn M (Ioi 0))
    (hK_cont : ∀ x : X, ContinuousOn (fun r ↦ K r x) (Ioi 0)) :
    ContinuousOn (fun p : ℝ × X ↦ K p.1 p.2) (Ioi 0 ×ˢ univ) := by
  rintro ⟨r₀, x₀⟩ hr₀; rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  let B₀ : ℝ := max (M (r₀ / 2)) 0
  have hev : ∀ᶠ p : ℝ × X in 𝓝[Ioi 0 ×ˢ univ] (r₀, x₀),
      ‖K p.1 p.2 - K r₀ x₀‖ ≤ B₀ * ‖p.2 - x₀‖ + ‖K p.1 x₀ - K r₀ x₀‖ := by
    filter_upwards [nhdsWithin_le_nhds (continuous_fst.continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (half_lt_self hr₀.1)))] with p hp
    calc ‖K p.1 p.2 - K r₀ x₀‖
        ≤ ‖K p.1 p.2 - K p.1 x₀‖ + ‖K p.1 x₀ - K r₀ x₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ M p.1 * ‖p.2 - x₀‖ + ‖K p.1 x₀ - K r₀ x₀‖ :=
          add_le_add (hK_sub ((half_pos hr₀.1).trans hp) p.2 x₀) le_rfl
      _ ≤ B₀ * ‖p.2 - x₀‖ + ‖K p.1 x₀ - K r₀ x₀‖ := by
          gcongr; exact (hM_anti (half_pos hr₀.1) ((half_pos hr₀.1).trans hp) hp.le).trans
            (le_max_left _ _)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hev ?_
  have h1 : Tendsto (fun p : ℝ × X ↦ B₀ * ‖p.2 - x₀‖) (𝓝[Ioi 0 ×ˢ univ] (r₀, x₀)) (𝓝 0) := by
    simpa only [Pi.sub_apply, sub_self, norm_zero, mul_zero] using
      ((((continuous_snd.sub (continuous_const : Continuous (fun _ : ℝ × X ↦ x₀))).norm.const_mul
        B₀).continuousAt (x := (r₀, x₀))).tendsto.mono_left nhdsWithin_le_nhds)
  have h2 : Tendsto (fun p : ℝ × X ↦ ‖K p.1 x₀ - K r₀ x₀‖) (𝓝[Ioi 0 ×ˢ univ] (r₀, x₀)) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp ((hK_cont x₀ r₀ hr₀.1).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ hp ↦ hp.1⟩))
  simpa only [add_zero] using h1.add h2

private lemma continuousOn_singular_conv {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {K : ℝ → X → Y} {g : ℝ → ℝ → X}
    {T α C₀ C₁ : ℝ} (hT : 0 < T) (hα : -1 < α) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hK_cont : ContinuousOn (fun p : ℝ × X ↦ K p.1 p.2) (Ioi 0 ×ˢ univ))
    (hg_cont : Continuous (fun p : ℝ × ℝ ↦ g p.1 p.2))
    (hbd : ∀ t ∈ Icc 0 T, ∀ r ∈ Ioo 0 t, ‖K r (g t (t - r))‖ ≤ C₀ + C₁ * r ^ α) :
    ContinuousOn (fun t ↦ ∫ s in Ioc 0 t, K (t - s) (g t s)) (Icc 0 T) := by
  let μ_T : Measure ℝ := volume.restrict (Ioc 0 T)
  let F : ℝ → ℝ → Y := fun t r ↦ K r (g t (t - r))
  let G : ℝ → ℝ → Y := fun t r ↦ (Iio t).indicator (F t) r
  have hIoo_eq : ∀ t ≤ T, Iio t ∩ Ioc 0 T = Ioo 0 t := fun t ht ↦ by
    ext r; exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans ht⟩⟩
  have hI_eq : ∀ t ∈ Icc 0 T, (∫ s in Ioc 0 t, K (t - s) (g t s)) = ∫ r, G t r ∂μ_T := fun t ht ↦ by
    rw [← intervalIntegral.integral_of_le ht.1, show (∫ s in (0 : ℝ)..t, K (t - s) (g t s)) =
        ∫ s in (0 : ℝ)..t, K (t - s) (g t (t - (t - s))) from
      intervalIntegral.integral_congr fun s _ ↦ by rw [sub_sub_cancel],
      intervalIntegral.integral_comp_sub_left (fun r ↦ K r (g t (t - r))) t, sub_self, sub_zero,
      intervalIntegral.integral_of_le ht.1, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      setIntegral_indicator measurableSet_Iio, inter_comm, hIoo_eq t ht.2]
  have hbound_int : Integrable (fun r : ℝ ↦ C₀ + C₁ * r ^ α) μ_T :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).add
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
        ((intervalIntegral.intervalIntegrable_rpow' hα).const_mul C₁))
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) μ_T := fun t ↦
    (hK_cont.comp (s := Ioc 0 T) (continuousOn_id.prodMk (hg_cont.comp
      (continuous_const.prodMk (continuous_const.sub continuous_id))).continuousOn)
      fun r hr ↦ ⟨hr.1, mem_univ _⟩).aestronglyMeasurable measurableSet_Ioc
  intro t₀ ht₀; rcases ht₀.1.eq_or_lt with rfl | ht₀_pos
  · have hc : Continuous (fun t : ℝ ↦ C₀ * t + C₁ * (t ^ (α + 1) / (α + 1))) :=
      (continuous_const.mul continuous_id).add (continuous_const.mul
        ((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).div_const (α + 1)))
    have hlim0 : Tendsto (fun t : ℝ ↦ C₀ * t + C₁ * (t ^ (α + 1) / (α + 1)))
        (𝓝[Icc 0 T] 0) (𝓝 0) := by
      simpa only [mul_zero, Real.zero_rpow (by linarith : α + 1 ≠ 0), zero_div, add_zero] using
        (hc.continuousAt (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds
    have hbd0 : ∀ᶠ t in 𝓝[Icc 0 T] 0,
        ‖∫ s in Ioc 0 t, K (t - s) (g t s)‖ ≤ C₀ * t + C₁ * (t ^ (α + 1) / (α + 1)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hI_eq t ht]; dsimp only [G, μ_T]
      rw [setIntegral_indicator measurableSet_Iio, inter_comm, hIoo_eq t ht.2]
      have hmono : volume.restrict (Ioo 0 t) ≤ volume.restrict (Ioc 0 T) :=
        Measure.restrict_mono (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right ht.2)) le_rfl
      have hint_dom := hbound_int.mono_measure hmono
      have hint_F := hint_dom.mono' ((hF_meas t).mono_measure hmono)
        (ae_restrict_of_forall_mem measurableSet_Ioo (hbd t ht))
      calc ‖∫ r in Ioo 0 t, F t r‖ ≤ ∫ r in Ioo 0 t, ‖F t r‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ r in Ioo 0 t, (C₀ + C₁ * r ^ α) :=
            setIntegral_mono_on hint_F.norm hint_dom measurableSet_Ioo (hbd t ht)
        _ = C₀ * t + C₁ * (t ^ (α + 1) / (α + 1)) := by
            rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ht.1,
              intervalIntegral.integral_add intervalIntegrable_const
                ((intervalIntegral.intervalIntegrable_rpow' hα).const_mul _),
              intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t C₀,
              intervalIntegral.integral_const_mul, integral_rpow (Or.inl hα),
              Real.zero_rpow (by linarith), sub_zero]
    rw [ContinuousWithinAt, Ioc_self, setIntegral_empty, tendsto_iff_norm_sub_tendsto_zero]
    simpa only [sub_zero] using
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd0 hlim0
  · have hG_bound : ∀ᶠ t in 𝓝[Icc 0 T] t₀, ∀ᵐ r ∂μ_T, ‖G t r‖ ≤ C₀ + C₁ * r ^ α := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      by_cases hrt : r < t
      · simp only [G, indicator_of_mem (mem_Iio.mpr hrt)]; exact hbd t ht r ⟨hr.1, hrt⟩
      · simp only [G, indicator_of_notMem (notMem_Iio.mpr (not_lt.mp hrt)), norm_zero]
        exact add_nonneg hC₀ (mul_nonneg hC₁ (Real.rpow_nonneg hr.1.le _))
    have hG_lim : ∀ᵐ r ∂μ_T, Tendsto (fun t ↦ G t r) (𝓝[Icc 0 T] t₀) (𝓝 (G t₀ r)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (Real.volume_singleton (a := t₀)))] with r hr hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hev : ∀ᶠ t in 𝓝[Icc 0 T] t₀, G t r = F t r :=
          Filter.Eventually.mono (nhdsWithin_le_nhds (Ioi_mem_nhds hlt)) fun t ht ↦
            indicator_of_mem (mem_Iio.mpr ht) _
        have hct : ContinuousAt (fun t ↦ F t r) t₀ := ContinuousAt.comp
          (g := fun p : ℝ × X ↦ K p.1 p.2) (f := fun t ↦ (r, g t (t - r)))
          (hK_cont.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hr.1, mem_univ _⟩))
          (continuousAt_const.prodMk (hg_cont.comp
            (continuous_id.prodMk (continuous_id.sub continuous_const))).continuousAt)
        rw [show G t₀ r = F t₀ r from indicator_of_mem (mem_Iio.mpr hlt) _]
        exact (hct.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun _ h ↦ h.symm)
      · have hev : ∀ᶠ t in 𝓝[Icc 0 T] t₀, G t r = 0 :=
          Filter.Eventually.mono (nhdsWithin_le_nhds (Iio_mem_nhds hgt)) fun t ht ↦
            indicator_of_notMem (notMem_Iio.mpr (le_of_lt ht)) _
        rw [show G t₀ r = 0 from indicator_of_notMem (notMem_Iio.mpr hgt.le) _]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    rw [ContinuousWithinAt, hI_eq t₀ ht₀]
    exact (tendsto_integral_filter_of_dominated_convergence (fun r ↦ C₀ + C₁ * r ^ α)
      (Eventually.of_forall fun t ↦ (hF_meas t).indicator measurableSet_Iio) hG_bound hbound_int
      hG_lim).congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦
        (hI_eq t ht).symm))

end WellPosednessHelpers

section WellPosednessTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma closed_setIntegral_Ioc_mem_graph {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B)
    {φ ψ : ℝ → H} {t : ℝ} (hφ : IntegrableOn φ (Ioc 0 t) volume)
    (hψ : IntegrableOn ψ (Ioc 0 t) volume)
    (hmem : ∀ s ∈ Ioo 0 t, ∃ h : φ s ∈ B.domain, B ⟨φ s, h⟩ = ψ s) :
    ∃ hdom : (∫ s in Ioc 0 t, φ s) ∈ B.domain,
      B ⟨∫ s in Ioc 0 t, φ s, hdom⟩ = ∫ s in Ioc 0 t, ψ s := by
  classical
  let φ₀ : ℝ → H := fun s ↦ if s ∈ Ioo 0 t then φ s else 0
  let ψ₀ : ℝ → H := fun s ↦ if s ∈ Ioo 0 t then ψ s else 0
  have hae : ∀ᵐ s ∂volume.restrict (Ioc 0 t), s ∈ Ioo 0 t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_Ioc_sub_pos] with s hs hts
    exact ⟨hs.1, sub_pos.mp hts⟩
  have hφ_eq : φ₀ =ᵐ[volume.restrict (Ioc 0 t)] φ :=
    hae.mono fun s hs ↦ by dsimp only [φ₀]; split_ifs; rfl
  have hψ_eq : ψ₀ =ᵐ[volume.restrict (Ioc 0 t)] ψ :=
    hae.mono fun s hs ↦ by dsimp only [ψ₀]; split_ifs; rfl
  have : CompleteSpace B.graph := hB.isClosed.isComplete.completeSpace_coe
  let g : ℝ → B.graph := fun s ↦ if hs : s ∈ Ioo 0 t then
    ⟨(φ s, ψ s), by obtain ⟨hd, he⟩ := hmem s hs; exact he ▸ B.mem_graph ⟨φ s, hd⟩⟩ else 0
  have hg_val : ∀ s, (g s : H × H) = (φ₀ s, ψ₀ s) := fun s ↦ by dsimp [g, φ₀, ψ₀]; split_ifs <;> rfl
  have hp : (∫ s in Ioc 0 t, (φ₀ s, ψ₀ s)) ∈ B.graph := by
    rw [show (∫ s in Ioc 0 t, (φ₀ s, ψ₀ s)) = B.graph.subtypeₗᵢ (∫ s in Ioc 0 t, g s) by
      rw [← B.graph.subtypeₗᵢ.integral_comp_comm]
      exact integral_congr_ae (Eventually.of_forall fun s ↦ (hg_val s).symm)]
    exact (∫ s in Ioc 0 t, g s).property
  rw [integral_pair (hφ.congr_fun_ae hφ_eq.symm) (hψ.congr_fun_ae hψ_eq.symm)] at hp
  obtain ⟨z, hz1, hz2⟩ := (LinearPMap.mem_graph_iff B).mp hp; dsimp only at hz1 hz2
  have h1 : ∫ s in Ioc 0 t, φ s = z.1 := (integral_congr_ae hφ_eq).symm.trans hz1.symm
  exact ⟨h1 ▸ z.2, (congrArg B (Subtype.ext h1)).trans (hz2.trans (integral_congr_ae hψ_eq))⟩

/-- **Local classical PDE well-posedness for graph-Lipschitz nonlinearities**. -/
theorem exists_classical_semilinear_of_graphDom_lipschitz (B : H →ₗ.[ℝ] H)
    (hB : IsSelfAdjoint B) (hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : H)⟫_ℝ)
    {F_H : H → H} {F_G : GraphDom B → GraphDom B}
    (hF_agree : ∀ u : GraphDom B, (F_G u : H) = F_H (u : H))
    (hF_lip : ∀ r : ℝ, 0 ≤ r → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x y : GraphDom B, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖F_G x - F_G y‖ ≤ L * ‖x - y‖)
    {u₀ : H} (hu₀ : u₀ ∈ B.domain) :
    ∃ T : ℝ, 0 < T ∧ ∃ u : ℝ → H, IsClassicalSemilinearSolution B F_H u₀ T u := by
  let _instG : CompleteSpace (GraphDom B) := GraphDom.completeSpace B hB
  let S_G := (graphSemigroup B hB hB_nn).toStronglyContinuousSemigroup
  let S := (realSelfAdjointSemigroup B hB hB_nn).toStronglyContinuousSemigroup
  have hS_G : ∀ t : ℝ, 0 ≤ t → ‖S_G.realOperator t‖ ≤ 1 * Real.exp (0 * t) := fun t _ ↦ by
    simpa only [zero_mul, Real.exp_zero, one_mul] using
      (graphSemigroup B hB hB_nn).contracting_real t
  obtain ⟨T, hT_pos, u_G, hu_G⟩ :=
    exists_semilinear_mild_solution_local S_G one_pos le_rfl hS_G hF_lip (GraphDom.mk u₀ hu₀)
  let clamp : ℝ → ℝ := fun s ↦ min (max s 0) T
  obtain ⟨r₀, hr₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_G.continuousOn
  obtain ⟨L, hL, hFlip⟩ := hF_lip (max r₀ 0) (le_max_right _ _)
  have huGc_c : ContinuousOn (fun s ↦ u_G (clamp s)) (Ici 0) :=
    hu_G.continuousOn.comp (continuous_clamp T).continuousOn fun s _ ↦ clamp_mem_Icc hT_pos.le s
  have hFG_c : ContinuousOn (fun s ↦ F_G (u_G (clamp s))) (Ici 0) :=
    continuousOn_comp_lipschitz_ball hL hFlip huGc_c fun s _ ↦
      (hr₀ (clamp s) (clamp_mem_Icc hT_pos.le s)).trans (le_max_left _ _)
  let f_ext : ℝ → H := fun s ↦ (F_G (u_G (clamp s)) : H)
  have hf_c : ContinuousOn f_ext (Ici 0) :=
    ((GraphDom.val B).continuous.comp_continuousOn hFG_c).congr fun s _ ↦
      (GraphDom.val_apply _).symm
  have hgen : S.generator = -B := generator_realSelfAdjointSemigroup B hB hB_nn
  have hu₀_S : u₀ ∈ S.domain := by rw [← S.generator_domain, hgen, LinearPMap.neg_domain]; exact hu₀
  have hAf : ∃ g : ℝ → H, ContinuousOn g (Ici 0) ∧ ∀ s : ℝ, 0 ≤ s → ∃ hs : f_ext s ∈ S.domain,
      S.generator ⟨f_ext s, by rw [S.generator_domain]; exact hs⟩ = g s := by
    refine ⟨fun s ↦ -GraphDom.apply B (F_G (u_G (clamp s))),
      ((GraphDom.apply B).continuous.comp_continuousOn hFG_c).neg, fun s _ ↦ ?_⟩
    have hm : f_ext s ∈ B.domain := (F_G (u_G (clamp s))).mem_domain
    refine ⟨by rw [← S.generator_domain, hgen, LinearPMap.neg_domain]; exact hm, ?_⟩
    rw [LinearPMap.congr_fun hgen _ hm, LinearPMap.neg_apply]
    exact congrArg (-·) (GraphDom.apply_eq _).symm
  have hcl := isInhomogeneousClassicalSolution_iff.mp
    (S.isInhomogeneousClassicalSolution_duhamel hu₀_S hf_c hAf)
  let u : ℝ → H := fun s ↦ (u_G (clamp s) : H)
  have hu_eq : EqOn (S.duhamel f_ext u₀) u (Icc 0 T) := fun t ht ↦ by
    have hci : IntervalIntegrable (fun s ↦ S_G.realOperator (t - s) (F_G (u_G s))) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
        (integrableOn_Ioc_realOp S_G (continuousOn_comp_lipschitz_ball hL hFlip
          hu_G.continuousOn fun s hs ↦ (hr₀ s hs).trans (le_max_left _ _)) ht)
    rw [show u t = GraphDom.val B (u_G t) by
        dsimp only [u, clamp]; rw [clamp_eq_of_mem ht, GraphDom.val_apply],
      hu_G.eq_integral ht, map_add, ← (GraphDom.val B).intervalIntegral_comp_comm hci,
      S.duhamel_eq_add_intervalIntegral f_ext u₀ ht.1]
    dsimp only [S_G, S]; congr 1
    · simp only [GraphDom.val_apply, graphSemigroup_realOperator_coe, GraphDom.mk_coe]
    · refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs; dsimp only [f_ext, clamp]
      rw [clamp_eq_of_mem ⟨hs.1, hs.2.trans ht.2⟩, GraphDom.val_apply,
        graphSemigroup_realOperator_coe]
  obtain ⟨u', hu'_c, hderiv⟩ := hcl.2
  refine ⟨T, hT_pos, u, isClassicalSemilinearSolution_iff.mpr ⟨hT_pos,
    (hu_eq (left_mem_Icc.mpr hT_pos.le)).symm.trans hcl.1,
    ((GraphDom.val B).continuous.comp_continuousOn (huGc_c.mono Icc_subset_Ici_self)).congr
      (fun _ _ ↦ (GraphDom.val_apply _).symm),
    -(u' - f_ext), ((hu'_c.sub hf_c).neg.mono Icc_subset_Ici_self), fun t ht ↦ ?_⟩⟩
  obtain ⟨hut, hd, hueq⟩ := hderiv t ht.1
  have hm : u t ∈ B.domain := by
    have h1 := hut; rw [hu_eq ht, hgen, LinearPMap.neg_domain] at h1; exact h1
  have hge : S.generator ⟨S.duhamel f_ext u₀ t, hut⟩ = -B ⟨u t, hm⟩ := by
    rw [LinearPMap.congr_fun hgen hut (hu_eq ht ▸ hm), LinearPMap.neg_apply]
    exact congrArg (-B ·) (Subtype.ext (hu_eq ht))
  refine ⟨hm, by simp only [Pi.neg_apply, Pi.sub_apply, hueq, add_sub_cancel_right, hge, neg_neg],
    ?_⟩
  have hd' := (hd.mono Icc_subset_Ici_self).congr (fun s hs ↦ (hu_eq hs).symm) (hu_eq ht).symm
  have hf_eq : f_ext t = F_H (u t) := by
    dsimp only [f_ext, u, clamp]; rw [clamp_eq_of_mem ht, hF_agree]
  simpa only [Pi.neg_apply, Pi.sub_apply, neg_sub, sub_add_cancel, hf_eq] using hd'

/-- **Uniqueness of classical PDE solutions for graph-Lipschitz nonlinearities**. -/
theorem unique_classical_semilinear_of_graphDom_lipschitz (B : H →ₗ.[ℝ] H)
    (hB : IsSelfAdjoint B) (hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : H)⟫_ℝ)
    {F_H : H → H} {F_G : GraphDom B → GraphDom B}
    (hF_agree : ∀ u : GraphDom B, (F_G u : H) = F_H (u : H))
    (hF_lip : ∀ r : ℝ, 0 ≤ r → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x y : GraphDom B, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖F_G x - F_G y‖ ≤ L * ‖x - y‖)
    {u₀ : H} {T : ℝ} {u v : ℝ → H}
    (hu : IsClassicalSemilinearSolution B F_H u₀ T u)
    (hv : IsClassicalSemilinearSolution B F_H u₀ T v) : EqOn u v (Icc 0 T) := by
  classical
  let _instG : CompleteSpace (GraphDom B) := GraphDom.completeSpace B hB
  let S_G := (graphSemigroup B hB hB_nn).toStronglyContinuousSemigroup
  have hT_pos : 0 < T := (isClassicalSemilinearSolution_iff.mp hu).1
  have hu₀_dom : u₀ ∈ B.domain := hu.apply_zero ▸ hu.mem_domain (left_mem_Icc.mpr hT_pos.le)
  have hlift : ∀ {w : ℝ → H}, IsClassicalSemilinearSolution B F_H u₀ T w →
      IsSemilinearMildSolutionOn S_G F_G (GraphDom.mk u₀ hu₀_dom) T (fun t ↦
        if h : w t ∈ B.domain then GraphDom.mk (w t) h else 0) := fun {w} hw ↦ by
    let w_G : ℝ → GraphDom B := fun t ↦ if h : w t ∈ B.domain then GraphDom.mk (w t) h else 0
    obtain ⟨_, _, _, Bu, hBu_c, hBu⟩ := isClassicalSemilinearSolution_iff.mp hw
    have hwG_coe : ∀ t ∈ Icc 0 T, (w_G t : H) = w t := fun t ht ↦ by
      simp only [w_G, dite_eq_left (hw.mem_domain ht), GraphDom.mk_coe]
    have hBw_eq : ∀ t ∈ Icc 0 T, GraphDom.apply B (w_G t) = Bu t := fun t ht ↦ by
      obtain ⟨hut, hBeq, _⟩ := hBu t ht
      simp only [w_G, dite_eq_left hut, GraphDom.apply_mk, ← hBeq]
    have hwG_c := GraphDom.continuousOn_of_continuousOn hwG_coe hBw_eq hw.continuousOn hBu_c
    obtain ⟨rw₀, hrw₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hwG_c
    obtain ⟨L, hL, hFlip⟩ := hF_lip (max rw₀ 0) (le_max_right _ _)
    have hFGw_c : ContinuousOn (fun t ↦ F_G (w_G t)) (Icc 0 T) :=
      continuousOn_comp_lipschitz_ball hL hFlip hwG_c fun t ht ↦
        (hrw₀ t ht).trans (le_max_left _ _)
    have hmild := hw.isStrong.isSemilinearMildSolutionOn hB hB_nn
      (((GraphDom.val B).continuous.comp_continuousOn hFGw_c).congr fun t ht ↦ by
        simp only [Function.comp_apply, GraphDom.val_apply, hF_agree, hwG_coe t ht])
    rw [isSemilinearMildSolutionOn_iff]; refine ⟨hwG_c, fun t ht ↦ ?_⟩
    have hci : IntervalIntegrable (fun s ↦ S_G.realOperator (t - s) (F_G (w_G s))) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
        (integrableOn_Ioc_realOp S_G hFGw_c ht)
    apply GraphDom.ext
    rw [hwG_coe t ht, hmild.eq_integral ht, GraphDom.coe_add, graphSemigroup_realOperator_coe,
      GraphDom.mk_coe, ← GraphDom.val_apply (B := B)
        (∫ s in (0 : ℝ)..t, S_G.realOperator (t - s) (F_G (w_G s))),
      ← (GraphDom.val B).intervalIntegral_comp_comm hci]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    rw [GraphDom.val_apply, graphSemigroup_realOperator_coe, hF_agree,
      hwG_coe s ⟨hs.1, hs.2.trans ht.2⟩]
  intro t ht
  have hG := congrArg (fun z : GraphDom B ↦ (z : H))
    (unique_semilinear_mild_solution hT_pos.le hF_lip (hlift hu) (hlift hv) ht)
  simpa only [dite_eq_left (hu.mem_domain ht), dite_eq_left (hv.mem_domain ht),
    GraphDom.mk_coe] using hG

/-! #### 3b. Pazy Hölder inhomogeneous classical solution theorem -/

/-- **Pazy classical regularity theorem for Duhamel integrals with Hölder forcing**. -/
theorem duhamel_isClassical_of_holder (B : H →ₗ.[ℝ] H) (hB : IsSelfAdjoint B)
    (hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : H)⟫_ℝ) {f : ℝ → H} {u₀ : H} (hu₀ : u₀ ∈ B.domain)
    {T ν C_f : ℝ} (hT : 0 < T) (hν : ν ∈ Ioc 0 1) (hCf : 0 ≤ C_f)
    (hf_holder : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖f t - f s‖ ≤ C_f * |t - s| ^ ν) :
    IsInhomogeneousClassicalSolutionOn B f u₀ T
      ((realSelfAdjointSemigroup B hB hB_nn).toStronglyContinuousSemigroup.duhamel f u₀) := by
  let S := (realSelfAdjointSemigroup B hB hB_nn).toStronglyContinuousSemigroup
  have hgen : S.generator = -B := generator_realSelfAdjointSemigroup B hB hB_nn
  have hf_cont : ContinuousOn f (Icc 0 T) := continuousOn_of_holder hν.1 hf_holder
  let W := applyRealSelfAdjointSemigroup B hB hB_nn
  let clamp : ℝ → ℝ := fun s ↦ min (max s 0) T
  let f_ext : ℝ → H := fun s ↦ f (clamp s)
  have hf_ext_c : Continuous f_ext := (continuousOn_iff_continuous_domRestrict.mp hf_cont).comp
    (Continuous.subtype_mk (continuous_clamp T) (clamp_mem_Icc hT.le))
  have hW_Ioi : ContinuousOn (fun p : ℝ × H ↦ W p.1 p.2) (Ioi 0 ×ˢ univ) := by
    refine continuousOn_linear_Ioi_prod W (fun r ↦ r⁻¹) (fun {r} hr x y ↦ ?_)
      (fun _ ha _ hb hab ↦ inv_anti₀ ha hab) (continuousOn_applyRealSelfAdjointSemigroup B hB hB_nn)
    simp only [W, applyRealSelfAdjointSemigroup_of_pos B hB hB_nn hr]
    rw [← LinearPMap.map_sub, show (⟨_, mem_domain_realSelfAdjointSemigroup B hB hB_nn
        (Real.toNNReal_pos.mpr hr) x⟩ : B.domain) - ⟨_, mem_domain_realSelfAdjointSemigroup B hB
          hB_nn (Real.toNNReal_pos.mpr hr) y⟩ =
        ⟨realSelfAdjointSemigroup B hB hB_nn r.toNNReal (x - y),
          mem_domain_realSelfAdjointSemigroup B hB hB_nn (Real.toNNReal_pos.mpr hr) (x - y)⟩
      from Subtype.ext (map_sub _ x y).symm]
    exact norm_apply_realSelfAdjointSemigroup_le B hB hB_nn (Real.toNNReal_pos.mpr hr) (x - y)
      |>.trans_eq (by rw [Real.coe_toNNReal r hr.le])
  have hW_bd : ∀ t ∈ Icc 0 T, ∀ r ∈ Ioo 0 t,
      ‖W r (f_ext (t - r) - f_ext t)‖ ≤ 0 + C_f * r ^ (ν - 1) := fun t ht r hr ↦ by
    have htr : t - r ∈ Icc 0 T := ⟨by linarith [hr.2], by linarith [hr.1, ht.2]⟩
    simp only [zero_add, f_ext, clamp, clamp_eq_of_mem htr, clamp_eq_of_mem ht]
    calc ‖W r (f (t - r) - f t)‖ ≤ r⁻¹ * ‖f (t - r) - f t‖ :=
          norm_applyRealSelfAdjointSemigroup_le B hB hB_nn hr.1 _
      _ ≤ r⁻¹ * (C_f * |(t - r) - t| ^ ν) :=
          mul_le_mul_of_nonneg_left (hf_holder t ht (t - r) htr) (inv_nonneg.mpr hr.1.le)
      _ = C_f * r ^ (ν - 1) := by
          rw [show (t - r) - t = -r by ring, abs_neg, abs_of_pos hr.1, ← Real.rpow_neg_one,
            mul_left_comm, ← Real.rpow_add hr.1]; ring_nf
  let v : ℝ → H := fun t ↦ ∫ s in Ioc 0 t, S.realOperator (t - s) (f s)
  let I : ℝ → H := fun t ↦ ∫ s in Ioc 0 t, W (t - s) (f_ext s - f_ext t)
  let Bv : ℝ → H := fun t ↦ I t + (f t - S.realOperator t (f t))
  have hBv_cont : ContinuousOn Bv (Icc 0 T) :=
    (continuousOn_singular_conv hT (by linarith [hν.1]) le_rfl hCf hW_Ioi
      ((hf_ext_c.comp continuous_snd).sub (hf_ext_c.comp continuous_fst)) hW_bd).add
      (hf_cont.sub (S.continuousOn_realOperator_apply continuousOn_id hf_cont))
  have hv_mem : ∀ t ∈ Icc 0 T, ∃ hvt : v t ∈ B.domain, B ⟨v t, hvt⟩ = Bv t := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp only [v, Bv, I, Ioc_self, setIntegral_empty, zero_add, S.realOperator_zero_apply,
        sub_self]; exact ⟨B.domain.zero_mem, B.map_zero⟩
    · have hint_S1 : IntegrableOn (fun s ↦ S.realOperator (t - s) (f s - f t))
          (Ioc 0 t) volume := integrableOn_Ioc_realOp S
        ((hf_cont.mono (Icc_subset_Icc_right ht.2)).sub continuousOn_const) ⟨ht.1, le_rfl⟩
      have hint_S2 := integrableOn_Ioc_realOp S
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ f t) (Icc 0 t)) ⟨ht.1, le_rfl⟩
      have hmeas_W : AEStronglyMeasurable
          (fun s ↦ W (t - s) (f s - f t)) (volume.restrict (Ioc 0 t)) := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact (hW_Ioi.comp ((continuous_const.sub continuous_id).continuousOn.prodMk
          ((hf_cont.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))).sub
            continuousOn_const)) fun s hs ↦ ⟨sub_pos.mpr hs.2, trivial⟩).aestronglyMeasurable
          measurableSet_Ioo
      have hint_W : IntegrableOn (fun s ↦ W (t - s) (f s - f t)) (Ioc 0 t) volume := by
        refine (integrableOn_const_add_mul_sub_rpow (α := ν - 1) (C₀ := 0) (C₁ := C_f)
          (by linarith [hν.1]) ht.1).1.mono' hmeas_W ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_Ioc_sub_pos] with s hs hts
        simpa only [f_ext, clamp, clamp_eq_of_mem ⟨hs.1.le, hs.2.trans ht.2⟩, clamp_eq_of_mem ht,
          sub_sub_cancel] using hW_bd t ht (t - s) ⟨hts, by linarith [hs.1]⟩
      have hv_split : v t = (∫ s in Ioc 0 t, S.realOperator (t - s) (f s - f t)) +
          ∫ s in Ioc 0 t, S.realOperator (t - s) (f t) := by
        dsimp only [v]; symm; rw [← integral_add hint_S1 hint_S2]
        exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by rw [← map_add, sub_add_cancel]
      obtain ⟨h1, hB1⟩ := closed_setIntegral_Ioc_mem_graph hB hint_S1 hint_W fun s hs ↦ by
        have hts := sub_pos.mpr hs.2
        have hm : S.realOperator (t - s) (f s - f t) ∈ B.domain := by
          rw [S.realOperator_def]
          exact mem_domain_realSelfAdjointSemigroup B hB hB_nn (Real.toNNReal_pos.mpr hts) _
        have hS_eq : S.realOperator (t - s) (f s - f t) =
            realSelfAdjointSemigroup B hB hB_nn (t - s).toNNReal (f s - f t) := by
          simp only [S, StronglyContinuousSemigroup.realOperator_def,
            ContractionSemigroup.toStronglyContinuousSemigroup_apply]
        exact ⟨hm, (congrArg B (Subtype.ext hS_eq)).trans
          (applyRealSelfAdjointSemigroup_of_pos B hB hB_nn hts _).symm⟩
      have hsub_eq : (∫ s in Ioc 0 t, S.realOperator (t - s) (f t)) =
          ∫ u in Ioc 0 t, S.realOperator u (f t) := by
        rw [← intervalIntegral.integral_of_le ht.1, ← intervalIntegral.integral_of_le ht.1,
          intervalIntegral.integral_comp_sub_left (fun u ↦ S.realOperator u (f t)) t, sub_self,
          sub_zero]
      have h2 : (∫ s in Ioc 0 t, S.realOperator (t - s) (f t)) ∈ B.domain := by
        rw [hsub_eq, ← LinearPMap.neg_domain B, ← hgen, S.generator_domain]
        exact S.integral_orbit_mem_domain (f t) t
      have hB2 : B ⟨∫ s in Ioc 0 t, S.realOperator (t - s) (f t), h2⟩ =
          f t - S.realOperator t (f t) := by
        have hgo := S.generator_integral_orbit (f t) t
        have hm := S.integral_orbit_mem_domain (f t) t
        rw [LinearPMap.congr_fun hgen (S.generator_domain.symm ▸ hm) (hsub_eq ▸ h2),
          LinearPMap.neg_apply, neg_eq_iff_eq_neg, neg_sub] at hgo
        exact (congrArg B (Subtype.ext hsub_eq)).trans hgo
      refine ⟨hv_split ▸ B.domain.add_mem h1 h2, ?_⟩
      dsimp only [Bv]; rw [show (⟨v t, hv_split ▸ B.domain.add_mem h1 h2⟩ : B.domain) =
        ⟨_, h1⟩ + ⟨_, h2⟩ from Subtype.ext hv_split, B.map_add, hB1, hB2]
      congr 1; exact (setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        simp [f_ext, clamp, clamp_eq_of_mem ⟨hs.1.le, hs.2.trans ht.2⟩, clamp_eq_of_mem ht]).symm
  have hmild := S.isInhomogeneousMildSolution_duhamel hf_ext_c.continuousOn 0
  have hv_eq_du : EqOn v (S.duhamel f_ext 0) (Icc 0 T) := fun t ht ↦ by
    simp only [v, S.duhamel_apply, map_zero, zero_add]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      simp [f_ext, clamp, clamp_eq_of_mem ⟨hs.1.le, hs.2.trans ht.2⟩]
  have hv_int_eq : ∀ t ∈ Icc 0 T, v t = ∫ s in (0 : ℝ)..t, (-Bv s + f s) := fun t ht ↦ by
    have hv_c : ContinuousOn v (Icc 0 T) :=
      ((S.continuousOn_duhamel hf_ext_c.continuousOn 0).mono Icc_subset_Ici_self).congr hv_eq_du
    have hint_Bv := integrableOn_Ioc_of_continuousOn_Icc (hBv_cont.mono (Icc_subset_Icc_right ht.2))
    obtain ⟨hdom_int, hmap_int⟩ := closed_setIntegral_Ioc_mem_graph hB
      (integrableOn_Ioc_of_continuousOn_Icc (hv_c.mono (Icc_subset_Icc_right ht.2))) hint_Bv
      fun s hs ↦ hv_mem s ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hm1 := hmild.map_integral_eq ht.1
    have hv_i : ∫ s in Ioc 0 t, S.duhamel f_ext 0 s = ∫ s in Ioc 0 t, v s :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ (hv_eq_du ⟨hs.1.le, hs.2.trans ht.2⟩).symm
    have hB_eq_lhs : S.generator ⟨∫ s in Ioc 0 t, S.duhamel f_ext 0 s,
        hmild.integral_mem_domain ht.1⟩ = -∫ s in Ioc 0 t, Bv s := by
      rw [LinearPMap.congr_fun hgen _ (hv_i ▸ hdom_int), LinearPMap.neg_apply]
      exact (congrArg (-B ·) (Subtype.ext hv_i : (_ : B.domain) = ⟨_, hdom_int⟩)).trans
        (congrArg (-·) hmap_int)
    have hf_i : ∫ s in Ioc 0 t, f_ext s = ∫ s in Ioc 0 t, f s :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        simp [f_ext, clamp, clamp_eq_of_mem ⟨hs.1.le, hs.2.trans ht.2⟩]
    rw [hB_eq_lhs, ← hv_eq_du ht, sub_zero, hf_i] at hm1
    rw [intervalIntegral.integral_of_le ht.1, show (∫ s in Ioc 0 t, (-Bv s + f s)) =
        (-∫ s in Ioc 0 t, Bv s) + ∫ s in Ioc 0 t, f s by
      rw [← integral_neg]; exact integral_add hint_Bv.neg
        (integrableOn_Ioc_of_continuousOn_Icc (hf_cont.mono (Icc_subset_Icc_right ht.2)))]
    exact eq_add_of_sub_eq hm1.symm
  have hv_cl : IsInhomogeneousClassicalSolutionOn B f 0 T v := by
    let g_ext : ℝ → H := fun s ↦ -Bv (clamp s) + f_ext s
    have hg_c : Continuous g_ext :=
      (continuousOn_iff_continuous_domRestrict.mp (hBv_cont.neg.add hf_cont)).comp
        (Continuous.subtype_mk (continuous_clamp T) (clamp_mem_Icc hT.le))
    refine isInhomogeneousClassicalSolutionOn_iff.mpr
      ⟨hT, by simp [v], Bv, hBv_cont, fun t ht ↦ ⟨(hv_mem t ht).1, (hv_mem t ht).2.symm, ?_⟩⟩
    refine ((hg_c.integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt
      (s := Icc 0 T)).congr (fun s hs ↦ ?_) ?_ |>.congr_deriv ?_
    · rw [hv_int_eq s hs]; exact intervalIntegral.integral_congr fun r hr ↦ by
        rw [uIcc_of_le hs.1] at hr
        simp [g_ext, f_ext, clamp, clamp_eq_of_mem ⟨hr.1, hr.2.trans hs.2⟩]
    · rw [hv_int_eq t ht]; exact intervalIntegral.integral_congr fun r hr ↦ by
        rw [uIcc_of_le ht.1] at hr
        simp [g_ext, f_ext, clamp, clamp_eq_of_mem ⟨hr.1, hr.2.trans ht.2⟩]
    · simp [g_ext, f_ext, clamp, clamp_eq_of_mem ht]
  have hu₀_S : u₀ ∈ S.domain := by rw [← S.generator_domain, hgen, LinearPMap.neg_domain]; exact hu₀
  obtain ⟨_, _, hder_h⟩ := (isClassicalSolution_iff.mp
    (S.isClassicalSolution_realOperator ⟨u₀, hu₀_S⟩)).2
  obtain ⟨_, _, Bv', hBv'_c, hder_v⟩ := isInhomogeneousClassicalSolutionOn_iff.mp hv_cl
  refine isInhomogeneousClassicalSolutionOn_iff.mpr
    ⟨hT, S.duhamel_zero_right f u₀, fun t ↦ S.realOperator t (B ⟨u₀, hu₀⟩) + Bv' t,
      ((S.realOperator_continuousOn_Ici (B ⟨u₀, hu₀⟩)).mono Icc_subset_Ici_self).add hBv'_c,
      fun t ht ↦ ?_⟩
  obtain ⟨hut_h, hd_h, hueq_h⟩ := hder_h t ht.1
  obtain ⟨hut_v, hBv'_eq, hd_v⟩ := hder_v t ht; dsimp only at hut_h hd_h hueq_h
  have hut_hB : S.realOperator t u₀ ∈ B.domain := by
    rw [← LinearPMap.neg_domain B, ← hgen]; exact hut_h
  have hB_orb : B ⟨S.realOperator t u₀, hut_hB⟩ = S.realOperator t (B ⟨u₀, hu₀⟩) := by
    have hS_eq : S.realOperator t u₀ = realSelfAdjointSemigroup B hB hB_nn t.toNNReal u₀ := by
      simp only [S, StronglyContinuousSemigroup.realOperator_def,
        ContractionSemigroup.toStronglyContinuousSemigroup_apply]
    exact (congrArg B (Subtype.ext hS_eq)).trans
      ((realSelfAdjointSemigroup_comm_apply B hB hB_nn t.toNNReal hu₀).trans
        (by simp only [S, StronglyContinuousSemigroup.realOperator_def,
          ContractionSemigroup.toStronglyContinuousSemigroup_apply]))
  have hm : S.duhamel f u₀ t ∈ B.domain := by
    rw [S.duhamel_apply]; exact B.domain.add_mem hut_hB hut_v
  refine ⟨hm, ?_, ?_⟩
  · have hmk : (⟨S.duhamel f u₀ t, hm⟩ : B.domain) = ⟨S.realOperator t u₀, hut_hB⟩ + ⟨v t, hut_v⟩ :=
      Subtype.ext (by simp [StronglyContinuousSemigroup.duhamel_apply, v])
    dsimp only; rw [hmk, B.map_add, hB_orb, hBv'_eq]
  · refine (((hd_h.mono Icc_subset_Ici_self).add hd_v).congr
      (fun _ _ ↦ by dsimp only [S, v]; simp only [Pi.add_apply,
        StronglyContinuousSemigroup.duhamel_apply])
      (by dsimp only [S, v]; simp only [Pi.add_apply,
        StronglyContinuousSemigroup.duhamel_apply])).congr_deriv ?_
    rw [hueq_h, LinearPMap.congr_fun hgen _ hut_hB, LinearPMap.neg_apply, hB_orb]; dsimp only; abel

/-! #### 3c. Intermediate-space strong well-posedness -/

private lemma continuousOn_liftS_Ioi {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B)
    (hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : H)⟫_ℝ) {ι : V →L[ℝ] H} (hι : Function.Injective ι)
    (S_V : StronglyContinuousSemigroup V)
    (hSV_inter : ∀ (t : ℝ≥0) (v : V), ι (S_V t v) = realSelfAdjointSemigroup B hB hB_nn t (ι v))
    {liftS : ℝ → H →L[ℝ] V} (hliftS_inter : ∀ {t : ℝ}, 0 < t → ∀ y : H, ι (liftS t y) =
      (realSelfAdjointSemigroup B hB hB_nn).toStronglyContinuousSemigroup.realOperator t y)
    {θ C_S : ℝ} (hθ : 0 ≤ θ) (hCS : 0 ≤ C_S)
    (hliftS_norm : ∀ {t : ℝ}, 0 < t → ∀ y : H, ‖liftS t y‖ ≤ C_S * (1 + t ^ (-θ)) * ‖y‖) :
    ContinuousOn (fun p : ℝ × H ↦ liftS p.1 p.2) (Ioi 0 ×ˢ univ) := by
  let S := (realSelfAdjointSemigroup B hB hB_nn).toStronglyContinuousSemigroup
  refine continuousOn_linear_Ioi_prod (fun r y ↦ liftS r y) (fun r ↦ C_S * (1 + r ^ (-θ)))
    (fun {r} hr x y ↦ by rw [← map_sub]; exact hliftS_norm hr _)
    (fun _ ha _ hb hab ↦ mul_le_mul_of_nonneg_left
      (add_le_add_right (Real.rpow_le_rpow_of_nonpos ha hab (neg_nonpos.mpr hθ)) 1) hCS)
    fun y t₀ ht₀ ↦ ?_
  let r₀ : ℝ := t₀ / 2; have hr₀ : 0 < r₀ := half_pos ht₀
  have heq : ∀ t ∈ Ioi r₀, liftS t y = S_V.realOperator (t - r₀) (liftS r₀ y) := fun t ht ↦ hι (by
    rw [hliftS_inter (hr₀.trans ht), S_V.realOperator_def, hSV_inter,
      ← ContractionSemigroup.toStronglyContinuousSemigroup_apply, ← S.realOperator_def,
      hliftS_inter hr₀, ← S.realOperator_add_apply (t - r₀) r₀ (sub_nonneg.mpr ht.le) hr₀.le,
      sub_add_cancel])
  exact (((S_V.continuous_realOperator_apply (liftS r₀ y)).comp
    (continuous_id.sub continuous_const)).continuousAt.congr_of_eventuallyEq
      (eventually_nhds_iff.mpr ⟨Ioi r₀, heq, isOpen_Ioi, half_lt_self ht₀⟩)).continuousWithinAt

omit [CompleteSpace H] in
private lemma integrableOn_liftS {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {liftS : ℝ → H →L[ℝ] V} {α C_S a t B_w : ℝ} (hα : -1 < α) (hCS : 0 ≤ C_S)
    (_hBw : 0 ≤ B_w) (hat : a ≤ t)
    (hliftS_norm : ∀ {r : ℝ}, 0 < r → ∀ y : H, ‖liftS r y‖ ≤ C_S * (1 + r ^ α) * ‖y‖)
    (hcont : ContinuousOn (fun p : ℝ × H ↦ liftS p.1 p.2) (Ioi 0 ×ˢ univ))
    {w : ℝ → H} (hw_cont : ContinuousOn w (Icc a t)) (hw_bd : ∀ s ∈ Ioc a t, ‖w s‖ ≤ B_w) :
    IntegrableOn (fun s ↦ liftS (t - s) (w s)) (Ioc a t) volume := by
  have hmeas : AEStronglyMeasurable (fun s ↦ liftS (t - s) (w s)) (volume.restrict (Ioc a t)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (hcont.comp (s := Ioo a t) ((continuous_const.sub continuous_id).continuousOn.prodMk
      (hw_cont.mono Ioo_subset_Icc_self))
      fun s hs ↦ ⟨sub_pos.mpr hs.2, mem_univ _⟩).aestronglyMeasurable measurableSet_Ioo
  refine (integrableOn_const_add_mul_sub_rpow (C₀ := C_S * B_w) (C₁ := C_S * B_w)
    hα hat).1.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_Ioc_sub_pos] with s hs hts
  calc ‖liftS (t - s) (w s)‖ ≤ C_S * (1 + (t - s) ^ α) * ‖w s‖ := hliftS_norm hts _
    _ ≤ C_S * (1 + (t - s) ^ α) * B_w := mul_le_mul_of_nonneg_left (hw_bd s hs) (by positivity)
    _ = C_S * B_w + C_S * B_w * (t - s) ^ α := by ring

omit [CompleteSpace H] in
private lemma norm_integral_liftS_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {liftS : ℝ → H →L[ℝ] V} {θ C_S a t B : ℝ} (hθ : θ < 1) (hCS : 0 ≤ C_S)
    (hB : 0 ≤ B) (hat : a ≤ t)
    (hliftS_norm : ∀ {r : ℝ}, 0 < r → ∀ y : H, ‖liftS r y‖ ≤ C_S * (1 + r ^ (-θ)) * ‖y‖)
    (hcont : ContinuousOn (fun p : ℝ × H ↦ liftS p.1 p.2) (Ioi 0 ×ˢ univ))
    {w : ℝ → H} (hw_cont : ContinuousOn w (Icc a t)) (hw_bd : ∀ s ∈ Ioc a t, ‖w s‖ ≤ B) :
    ‖∫ s in Ioc a t, liftS (t - s) (w s)‖ ≤ C_S * B * ((t - a) + (t - a) ^ (1 - θ) / (1 - θ)) := by
  have hint_f := integrableOn_liftS (by linarith) hCS hB hat hliftS_norm hcont hw_cont hw_bd
  obtain ⟨hdom, hint_dom⟩ := integrableOn_const_add_mul_sub_rpow (α := -θ) (C₀ := C_S * B)
    (C₁ := C_S * B) (by linarith) hat
  have hle : ∀ᵐ s ∂volume.restrict (Ioc a t),
      ‖liftS (t - s) (w s)‖ ≤ C_S * B + C_S * B * (t - s) ^ (-θ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_Ioc_sub_pos] with s hs hts
    calc ‖liftS (t - s) (w s)‖ ≤ C_S * (1 + (t - s) ^ (-θ)) * ‖w s‖ := hliftS_norm hts _
      _ ≤ C_S * (1 + (t - s) ^ (-θ)) * B := mul_le_mul_of_nonneg_left (hw_bd s hs) (by positivity)
      _ = C_S * B + C_S * B * (t - s) ^ (-θ) := by ring
  calc ‖∫ s in Ioc a t, liftS (t - s) (w s)‖ ≤ ∫ s in Ioc a t, ‖liftS (t - s) (w s)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ s in Ioc a t, (C_S * B + C_S * B * (t - s) ^ (-θ)) :=
        integral_mono_ae hint_f.norm hdom hle
    _ = C_S * B * ((t - a) + (t - a) ^ (1 - θ) / (1 - θ)) := by
        rw [hint_dom, show -θ + 1 = 1 - θ by ring]; ring

private lemma coe_integral_liftS {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B)
    (hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : H)⟫_ℝ) (ι : V →L[ℝ] H) (liftS : ℝ → H →L[ℝ] V)
    (hliftS_inter : ∀ {t : ℝ}, 0 < t → ∀ y : H, ι (liftS t y) =
      (realSelfAdjointSemigroup B hB hB_nn).toStronglyContinuousSemigroup.realOperator t y)
    {w : ℝ → H} {t : ℝ} (ht : 0 ≤ t)
    (hint : IntegrableOn (fun s ↦ liftS (t - s) (w s)) (Ioc 0 t) volume) :
    ι (∫ s in Ioc 0 t, liftS (t - s) (w s)) = ∫ s in Ioc 0 t,
      (realSelfAdjointSemigroup B hB hB_nn).toStronglyContinuousSemigroup.realOperator
        (t - s) (w s) := by
  rw [← intervalIntegral.integral_of_le ht,
    ← ι.intervalIntegral_comp_comm ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hint),
    intervalIntegral.integral_of_le ht]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := t))] with s hne hs
  exact hliftS_inter (sub_pos.mpr (lt_of_le_of_ne hs.2 hne)) _

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma choose_small_rpow_step {θ M : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hM : 0 ≤ M) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ M * (τ + τ ^ (1 - θ) / (1 - θ)) ≤ 1 / 2 := by
  let A₀ : ℝ := 2 * M * (1 + (1 - θ)⁻¹) + 2
  have h0M : 0 ≤ 2 * M * (1 + (1 - θ)⁻¹) :=
    mul_nonneg (mul_nonneg zero_le_two hM) (add_nonneg zero_le_one (inv_nonneg.mpr (by linarith)))
  have hA₀ : 2 ≤ A₀ := by dsimp only [A₀]; linarith
  let τ : ℝ := (1 / A₀) ^ (1 / (1 - θ))
  have hτ : 0 < τ := Real.rpow_pos_of_pos (one_div_pos.mpr (by linarith)) _
  have hτ_le : τ ≤ 1 := Real.rpow_le_one (by positivity)
    (div_le_one_of_le₀ (by linarith) (by positivity)) (by positivity)
  have hτ_pow : τ ^ (1 - θ) = 1 / A₀ := by
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]
  have h1 : τ ≤ τ ^ (1 - θ) :=
    (Real.rpow_one τ).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge hτ hτ_le (by linarith))
  rw [hτ_pow] at h1
  refine ⟨τ, hτ, hτ_le, ?_⟩
  calc M * (τ + τ ^ (1 - θ) / (1 - θ))
      ≤ M * ((1 + (1 - θ)⁻¹) / A₀) := mul_le_mul_of_nonneg_left
          (by rw [hτ_pow]; linarith [show 1 / A₀ / (1 - θ) = (1 - θ)⁻¹ / A₀ by ring,
            show (1 + (1 - θ)⁻¹) / A₀ = 1 / A₀ + (1 - θ)⁻¹ / A₀ by ring]) hM
    _ = (2 * M * (1 + (1 - θ)⁻¹)) / (2 * A₀) := by ring_nf
    _ ≤ A₀ / (2 * A₀) := by gcongr; linarith
    _ = 1 / 2 := by field_simp [show A₀ ≠ 0 by linarith]

omit [CompleteSpace H] in
private lemma diff_integral_liftS_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {liftS : ℝ → H →L[ℝ] V} {θ δ C_S K T s t : ℝ} (hθ : 0 ≤ θ) (hδ : 0 < δ)
    (hθδ : θ + δ < 1) (hCS : 0 ≤ C_S) (hK : 0 ≤ K) (hs0 : 0 < s) (hst : s < t) (htT : t ≤ T)
    (hliftS_norm : ∀ {r : ℝ}, 0 < r → ∀ y : H, ‖liftS r y‖ ≤ C_S * (1 + r ^ (-θ)) * ‖y‖)
    (hliftS_diff : ∀ {r h : ℝ}, 0 < r → 0 ≤ h → ∀ y : H,
      ‖liftS (r + h) y - liftS r y‖ ≤ C_S * (1 + r ^ (-θ - δ)) * h ^ δ * ‖y‖)
    (hcont : ContinuousOn (fun p : ℝ × H ↦ liftS p.1 p.2) (Ioi 0 ×ˢ univ))
    {w : ℝ → H} (hw_cont : ContinuousOn w (Icc 0 T)) (hw_bd : ∀ r ∈ Icc 0 T, ‖w r‖ ≤ K) :
    ‖(∫ r in Ioc 0 t, liftS (t - r) (w r)) - ∫ r in Ioc 0 s, liftS (s - r) (w r)‖ ≤
      C_S * K * (T + T ^ (1 - θ - δ) / (1 - θ - δ) + T ^ (1 - δ) +
        T ^ (1 - θ - δ) / (1 - θ)) * (t - s) ^ δ := by
  have hθ1 : θ < 1 := by linarith
  have hint_t := integrableOn_liftS (by linarith) hCS hK (hs0.trans hst).le hliftS_norm hcont
    (hw_cont.mono (Icc_subset_Icc_right htT)) fun r hr ↦ hw_bd r ⟨hr.1.le, hr.2.trans htT⟩
  have hint_s := integrableOn_liftS (by linarith) hCS hK hs0.le hliftS_norm hcont
    (hw_cont.mono (Icc_subset_Icc_right (hst.le.trans htT)))
    fun r hr ↦ hw_bd r ⟨hr.1.le, hr.2.trans (hst.le.trans htT)⟩
  have hint_t1 := hint_t.mono_set (Ioc_subset_Ioc_right hst.le)
  have hint_t2 := hint_t.mono_set (Ioc_subset_Ioc_left hs0.le)
  have hsplit : (∫ r in Ioc 0 t, liftS (t - r) (w r)) - ∫ r in Ioc 0 s, liftS (s - r) (w r) =
      (∫ r in Ioc 0 s, (liftS (t - r) (w r) - liftS (s - r) (w r))) +
        ∫ r in Ioc s t, liftS (t - r) (w r) := by
    rw [← Ioc_union_Ioc_eq_Ioc hs0.le hst.le,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint_t1 hint_t2,
      add_sub_right_comm, ← integral_sub hint_t1 hint_s]
  obtain ⟨hdom, hint_dom⟩ := integrableOn_const_add_mul_sub_rpow (α := -θ - δ)
    (C₀ := C_S * K * (t - s) ^ δ) (C₁ := C_S * K * (t - s) ^ δ) (by linarith) hs0.le
  have hle_pt : ∀ᵐ r ∂volume.restrict (Ioc 0 s),
      ‖liftS (t - r) (w r) - liftS (s - r) (w r)‖ ≤
        C_S * K * (t - s) ^ δ + C_S * K * (t - s) ^ δ * (s - r) ^ (-θ - δ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_Ioc_sub_pos] with r hr hsr
    calc ‖liftS (t - r) (w r) - liftS (s - r) (w r)‖
        ≤ C_S * (1 + (s - r) ^ (-θ - δ)) * (t - s) ^ δ * ‖w r‖ := by
            rw [show t - r = (s - r) + (t - s) by ring]
            exact hliftS_diff hsr (sub_nonneg.mpr hst.le) _
      _ ≤ C_S * (1 + (s - r) ^ (-θ - δ)) * (t - s) ^ δ * K :=
            mul_le_mul_of_nonneg_left (hw_bd r ⟨hr.1.le, hr.2.trans (hst.le.trans htT)⟩)
              (by positivity)
      _ = C_S * K * (t - s) ^ δ + C_S * K * (t - s) ^ δ * (s - r) ^ (-θ - δ) := by ring
  have h_p1 : ‖∫ r in Ioc 0 s, (liftS (t - r) (w r) - liftS (s - r) (w r))‖ ≤
      C_S * K * (T + T ^ (1 - θ - δ) / (1 - θ - δ)) * (t - s) ^ δ :=
    calc ‖∫ r in Ioc 0 s, (liftS (t - r) (w r) - liftS (s - r) (w r))‖
        ≤ ∫ r in Ioc 0 s, ‖liftS (t - r) (w r) - liftS (s - r) (w r)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ r in Ioc 0 s, (C_S * K * (t - s) ^ δ +
            C_S * K * (t - s) ^ δ * (s - r) ^ (-θ - δ)) :=
          integral_mono_ae (hint_t1.sub hint_s).norm hdom hle_pt
      _ = C_S * K * (s + s ^ (1 - θ - δ) / (1 - θ - δ)) * (t - s) ^ δ := by
          rw [hint_dom, sub_zero, show -θ - δ + 1 = 1 - θ - δ by ring]; ring
      _ ≤ C_S * K * (T + T ^ (1 - θ - δ) / (1 - θ - δ)) * (t - s) ^ δ := by
          gcongr <;> first | exact hst.le.trans htT | linarith
  have hts_pos : 0 < t - s := sub_pos.mpr hst
  have hts_le : t - s ≤ T := by linarith
  have hbd2 := norm_integral_liftS_le hθ1 hCS hK hst.le hliftS_norm hcont
    (hw_cont.mono (Icc_subset_Icc hs0.le htT))
    fun r hr ↦ hw_bd r ⟨hs0.le.trans hr.1.le, hr.2.trans htT⟩
  have h1 : t - s ≤ T ^ (1 - δ) * (t - s) ^ δ :=
    (by rw [← Real.rpow_add hts_pos, sub_add_cancel, Real.rpow_one] :
      t - s = (t - s) ^ (1 - δ) * (t - s) ^ δ).trans_le
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hts_pos.le hts_le (by linarith))
        (by positivity))
  have h2 : (t - s) ^ (1 - θ) ≤ T ^ (1 - θ - δ) * (t - s) ^ δ :=
    (by rw [← Real.rpow_add hts_pos, sub_add_cancel] :
      (t - s) ^ (1 - θ) = (t - s) ^ (1 - θ - δ) * (t - s) ^ δ).trans_le
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hts_pos.le hts_le (by linarith))
        (by positivity))
  have h_p2 : ‖∫ r in Ioc s t, liftS (t - r) (w r)‖ ≤
      C_S * K * (T ^ (1 - δ) + T ^ (1 - θ - δ) / (1 - θ)) * (t - s) ^ δ :=
    calc ‖∫ r in Ioc s t, liftS (t - r) (w r)‖
        ≤ C_S * K * ((t - s) + (t - s) ^ (1 - θ) / (1 - θ)) :=
          hbd2
      _ ≤ C_S * K * (T ^ (1 - δ) * (t - s) ^ δ + (T ^ (1 - θ - δ) * (t - s) ^ δ) / (1 - θ)) := by
          gcongr
      _ = C_S * K * (T ^ (1 - δ) + T ^ (1 - θ - δ) / (1 - θ)) * (t - s) ^ δ := by ring
  calc ‖(∫ r in Ioc 0 t, liftS (t - r) (w r)) - ∫ r in Ioc 0 s, liftS (s - r) (w r)‖
      ≤ ‖∫ r in Ioc 0 s, (liftS (t - r) (w r) - liftS (s - r) (w r))‖ +
          ‖∫ r in Ioc s t, liftS (t - r) (w r)‖ := hsplit ▸ norm_add_le _ _
    _ ≤ C_S * K * (T + T ^ (1 - θ - δ) / (1 - θ - δ)) * (t - s) ^ δ +
          C_S * K * (T ^ (1 - δ) + T ^ (1 - θ - δ) / (1 - θ)) * (t - s) ^ δ := add_le_add h_p1 h_p2
    _ = _ := by ring

/-- **Local strong PDE well-posedness via intermediate Banach space and smoothing estimates**. -/
theorem exists_strong_semilinear_of_intermediate_space {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] (B : H →ₗ.[ℝ] H) (hB : IsSelfAdjoint B)
    (hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : H)⟫_ℝ) (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (S_V : StronglyContinuousSemigroup V)
    (hSV_inter : ∀ (t : ℝ≥0) (v : V), ι (S_V t v) = realSelfAdjointSemigroup B hB hB_nn t (ι v))
    (liftS : ℝ → H →L[ℝ] V) (hliftS_inter : ∀ {t : ℝ}, 0 < t → ∀ y : H, ι (liftS t y) =
      (realSelfAdjointSemigroup B hB hB_nn).toStronglyContinuousSemigroup.realOperator t y)
    {θ δ C_S : ℝ} (hθ : 0 ≤ θ) (hδ : 0 < δ) (hθδ : θ + δ < 1) (hCS : 0 ≤ C_S)
    (hliftS_norm : ∀ {t : ℝ}, 0 < t → ∀ y : H, ‖liftS t y‖ ≤ C_S * (1 + t ^ (-θ)) * ‖y‖)
    (hliftS_diff : ∀ {t h : ℝ}, 0 < t → 0 ≤ h → ∀ y : H,
      ‖liftS (t + h) y - liftS t y‖ ≤ C_S * (1 + t ^ (-θ - δ)) * h ^ δ * ‖y‖)
    {F_H : H → H} {F_V : V → H} (hF_agree : ∀ v : V, F_V v = F_H (ι v))
    (hF_lip : ∀ r : ℝ, 0 ≤ r → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x y : V, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖F_V x - F_V y‖ ≤ L * ‖x - y‖)
    (u₀ : V) :
    ∃ T : ℝ, 0 < T ∧ ∃ u : ℝ → V, ContinuousOn u (Icc 0 T) ∧ u 0 = u₀ ∧
      IsStrongSemilinearSolution B F_H (ι u₀) T (fun t ↦ ι (u t)) := by
  classical
  let S := (realSelfAdjointSemigroup B hB hB_nn).toStronglyContinuousSemigroup
  have hθ1 : θ < 1 := by linarith
  have hcont_Ioi := continuousOn_liftS_Ioi hB hB_nn hι S_V hSV_inter hliftS_inter hθ hCS hliftS_norm
  obtain ⟨ω_V, M_V, hbV⟩ := S_V.existsGrowthBound
  let M₁ : ℝ := M_V * Real.exp (max ω_V 0 * 1)
  have hM₁_nn : 0 ≤ M₁ := mul_nonneg (zero_le_one.trans hbV.one_le) (Real.exp_nonneg _)
  let r : ℝ := M₁ * ‖u₀‖ + 1
  obtain ⟨L, hL, hFlip⟩ := hF_lip r (by positivity)
  let K : ℝ := L * r + ‖F_V 0‖; have hK : 0 ≤ K := by positivity
  have hFV_bd : ∀ x : V, ‖x‖ ≤ r → ‖F_V x‖ ≤ K := fun x hx ↦ by
    have h1 := hFlip x 0 hx ((norm_zero : ‖(0 : V)‖ = 0) ▸ by positivity); rw [sub_zero] at h1
    linarith [norm_le_insert' (F_V x) (F_V 0), mul_le_mul_of_nonneg_left hx hL]
  obtain ⟨T, hT_pos, hT_le_one, hstep_T⟩ := choose_small_rpow_step hθ hθ1
    (show 0 ≤ C_S * (K + L) by positivity)
  have hCKT : C_S * K * (T + T ^ (1 - θ) / (1 - θ)) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hCS)
      (by positivity)).trans (hstep_T.trans (by norm_num))
  have hCLT : C_S * L * (T + T ^ (1 - θ) / (1 - θ)) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hCS)
      (by positivity)).trans hstep_T
  let clamp : ℝ → Icc (0 : ℝ) T := fun s ↦ ⟨min (max s 0) T, clamp_mem_Icc hT_pos.le s⟩
  have hclamp_c : Continuous clamp := (continuous_clamp T).subtype_mk _
  let B_V : Set C(Icc (0 : ℝ) T, V) := {g | ∀ t, ‖g t - S_V.realOperator t.1 u₀‖ ≤ 1}
  have hBV_closed : IsClosed B_V := by
    rw [show B_V = ⋂ t : Icc (0 : ℝ) T, {g : C(Icc (0 : ℝ) T, V) |
        ‖g t - S_V.realOperator t.1 u₀‖ ≤ 1} by ext; simp [B_V]]
    refine isClosed_iInter fun t ↦ isClosed_le (((LipschitzWith.of_dist_le_mul (K := 1) fun g₁ g₂ ↦
      by simpa only [NNReal.coe_one, one_mul] using
        ContinuousMap.dist_apply_le_dist t).continuous).sub continuous_const).norm continuous_const
  let g₀ : C(Icc (0 : ℝ) T, V) := ⟨fun t ↦ S_V.realOperator t.1 u₀,
    (S_V.continuous_realOperator_apply u₀).comp continuous_subtype_val⟩
  have hg₀_mem : g₀ ∈ B_V := fun t ↦ by simp [g₀]
  have hnorm_le_r : ∀ g ∈ B_V, ∀ t : Icc (0 : ℝ) T, ‖g t‖ ≤ r := fun g hg t ↦ by
    have h1 : ‖S_V.realOperator t.1 u₀‖ ≤ M₁ * ‖u₀‖ := ((S_V.realOperator t.1).le_opNorm u₀).trans
      (mul_le_mul_of_nonneg_right (hbV.norm_le_mul_exp_max_zero_mul_of_le t.2.1
        (t.2.2.trans hT_le_one)) (norm_nonneg _))
    linarith [norm_le_insert' (g t) (S_V.realOperator t.1 u₀), hg t]
  have hFg_cont : ∀ g ∈ B_V, Continuous (fun s ↦ F_V (g (clamp s))) := fun g hg ↦
    continuousOn_univ.mp (continuousOn_comp_lipschitz_ball hL hFlip
      (g.continuous.comp hclamp_c).continuousOn fun s _ ↦ hnorm_le_r g hg (clamp s))
  have hconv_cont : ∀ (w : ℝ → H), Continuous w → (∀ s, ‖w s‖ ≤ K) →
      ContinuousOn (fun t ↦ ∫ s in Ioc 0 t, liftS (t - s) (w s)) (Icc 0 T) := fun w hw hbd ↦
    continuousOn_singular_conv hT_pos (α := -θ) (C₀ := C_S * K) (C₁ := C_S * K)
      (by linarith) (by positivity) (by positivity) hcont_Ioi (hw.comp continuous_snd)
      fun t _ r hr ↦ ((hliftS_norm hr.1 _).trans (mul_le_mul_of_nonneg_left (hbd _)
        (mul_nonneg hCS (add_nonneg zero_le_one (Real.rpow_nonneg hr.1.le _))))).trans_eq (by ring)
  let Φ : C(Icc (0 : ℝ) T, V) → C(Icc (0 : ℝ) T, V) := fun g ↦
    if hg : g ∈ B_V then
      ⟨fun t ↦ S_V.realOperator t.1 u₀ + ∫ s in Ioc 0 t.1, liftS (t.1 - s) (F_V (g (clamp s))),
        (((S_V.realOperator_continuousOn_Ici u₀).mono Icc_subset_Ici_self).add
          (hconv_cont _ (hFg_cont g hg) fun s ↦ hFV_bd _ (hnorm_le_r g hg _))).comp_continuous
          continuous_subtype_val fun t ↦ t.2⟩
    else g₀
  have hΦ_apply : ∀ g ∈ B_V, ∀ t : Icc (0 : ℝ) T,
      Φ g t = S_V.realOperator t.1 u₀ + ∫ s in Ioc 0 t.1, liftS (t.1 - s) (F_V (g (clamp s))) :=
    fun g hg t ↦ by dsimp only [Φ]; split_ifs; rfl
  have hΦ_maps : MapsTo Φ B_V B_V := fun g hg t ↦ by
    rw [hΦ_apply g hg t, add_sub_cancel_left]
    have hbd := norm_integral_liftS_le hθ1 hCS hK t.2.1 hliftS_norm hcont_Ioi
      ((hFg_cont g hg).continuousOn) fun s _ ↦ hFV_bd _ (hnorm_le_r g hg (clamp s))
    rw [sub_zero] at hbd
    exact hbd.trans ((mul_le_mul_of_nonneg_left (add_le_add t.2.2 (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow t.2.1 t.2.2 (by linarith)) (by linarith))) (mul_nonneg hCS hK)).trans hCKT)
  have hΦ_contr : ContractingWith (1 / 2 : ℝ≥0) (hΦ_maps.restrict Φ B_V B_V) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_⟩
    change dist (Φ g₁.1) (Φ g₂.1) ≤ (1 / 2 : ℝ) * dist g₁.1 g₂.1
    rw [ContinuousMap.dist_le (by positivity)]; intro t
    rw [dist_eq_norm, hΦ_apply g₁.1 g₁.2 t, hΦ_apply g₂.1 g₂.2 t, add_sub_add_left_eq_sub]
    have hint : ∀ g ∈ B_V, IntegrableOn (fun s ↦ liftS (t.1 - s) (F_V (g (clamp s))))
        (Ioc 0 t.1) volume := fun g hg ↦ integrableOn_liftS (by linarith) hCS hK t.2.1
      hliftS_norm hcont_Ioi (hFg_cont g hg).continuousOn fun s _ ↦ hFV_bd _ (hnorm_le_r g hg _)
    rw [← integral_sub (hint g₁.1 g₁.2) (hint g₂.1 g₂.2),
      setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ (map_sub _ _ _).symm]
    have hbd := norm_integral_liftS_le (B := L * dist g₁.1 g₂.1) hθ1 hCS (mul_nonneg hL dist_nonneg)
      t.2.1 hliftS_norm hcont_Ioi ((hFg_cont g₁.1 g₁.2).sub (hFg_cont g₂.1 g₂.2)).continuousOn
      fun s _ ↦ (hFlip _ _ (hnorm_le_r g₁.1 g₁.2 _) (hnorm_le_r g₂.1 g₂.2 _)).trans
        (mul_le_mul_of_nonneg_left
          (by rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist _) hL)
    rw [sub_zero] at hbd
    have hpow_le : t.1 + t.1 ^ (1 - θ) / (1 - θ) ≤ T + T ^ (1 - θ) / (1 - θ) :=
      add_le_add t.2.2 (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow t.2.1 t.2.2 (by linarith)) (by linarith))
    exact (hbd.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))).trans
      ((by ring : C_S * (L * dist g₁.1 g₂.1) * (T + T ^ (1 - θ) / (1 - θ)) =
        C_S * L * (T + T ^ (1 - θ) / (1 - θ)) * dist g₁.1 g₂.1) ▸
        mul_le_mul_of_nonneg_right hCLT dist_nonneg)
  obtain ⟨g_fix, hg_mem, hg_fix, _, _⟩ :=
    hΦ_contr.exists_fixedPoint' hBV_closed.isComplete hΦ_maps hg₀_mem (edist_ne_top g₀ (Φ g₀))
  let u : ℝ → V := fun s ↦ g_fix (clamp s)
  have hu_cont : ContinuousOn u (Icc 0 T) := (g_fix.continuous.comp hclamp_c).continuousOn
  have hu_eq : ∀ t ∈ Icc 0 T,
      u t = S_V.realOperator t u₀ + ∫ s in Ioc 0 t, liftS (t - s) (F_V (u s)) := fun t ht ↦ by
    have hpt : g_fix ⟨t, ht⟩ = Φ g_fix ⟨t, ht⟩ := by rw [hg_fix.eq]
    dsimp only [u]; rw [show clamp t = ⟨t, ht⟩ from Subtype.ext (clamp_eq_of_mem ht), hpt,
      hΦ_apply g_fix hg_mem ⟨t, ht⟩]
  have hu_0 : u 0 = u₀ := by
    simpa only [S_V.realOperator_zero_apply, Ioc_self, setIntegral_empty, add_zero] using
      hu_eq 0 (left_mem_Icc.mpr hT_pos.le)
  have hu_bd : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ r := fun t _ ↦ hnorm_le_r g_fix hg_mem (clamp t)
  have hFu_cont : ContinuousOn (fun s ↦ F_V (u s)) (Icc 0 T) :=
    continuousOn_comp_lipschitz_ball hL hFlip hu_cont hu_bd
  have hSV_eq_lift : ∀ {t : ℝ}, 0 < t → S_V.realOperator t u₀ = liftS t (ι u₀) := fun {t} ht ↦
    hι (by rw [hliftS_inter ht, S.realOperator_def,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply, ← hSV_inter, S_V.realOperator_def])
  have hu_mild : ∀ t ∈ Icc 0 T,
      ι (u t) = S.realOperator t (ι u₀) + ∫ s in Ioc 0 t, S.realOperator (t - s) (F_V (u s)) := by
    intro t ht; rw [hu_eq t ht, map_add]
    rw [show ι (S_V.realOperator t u₀) = S.realOperator t (ι u₀) by
      rw [S_V.realOperator_def, S.realOperator_def,
        ContractionSemigroup.toStronglyContinuousSemigroup_apply, hSV_inter],
      coe_integral_liftS hB hB_nn ι liftS hliftS_inter ht.1
      (integrableOn_liftS (by linarith) hCS hK ht.1 hliftS_norm hcont_Ioi
        (hFu_cont.mono (Icc_subset_Icc_right ht.2))
        fun s hs ↦ hFV_bd _ (hu_bd s ⟨hs.1.le, hs.2.trans ht.2⟩))]
  have hf_all_c : Continuous (fun s ↦ F_V (u s)) := hFg_cont g_fix hg_mem
  have hdu_eq_mild : ∀ t ∈ Icc 0 T, S.duhamel (fun s ↦ F_V (u s)) (ι u₀) t = ι (u t) :=
    fun t ht ↦ (S.duhamel_apply _ _ _).trans (hu_mild t ht).symm
  have hu_holder : ∀ {ε : ℝ}, 0 < ε → ε < T → ∃ C_ε : ℝ, 0 ≤ C_ε ∧
      ∀ a ∈ Icc (ε / 2) T, ∀ b ∈ Icc (ε / 2) T, ‖u b - u a‖ ≤ C_ε * |b - a| ^ δ := by
    intro ε hε _
    have h1θδ_pos : 0 < 1 - θ - δ := by linarith
    have h1θ_pos : 0 < 1 - θ := by linarith
    let C₁ : ℝ := C_S * (1 + (ε / 2) ^ (-θ - δ)) * ‖ι u₀‖
    let C₂ : ℝ := C_S * K * (T + T ^ (1 - θ - δ) / (1 - θ - δ) + T ^ (1 - δ) +
      T ^ (1 - θ - δ) / (1 - θ))
    refine ⟨C₁ + C₂, by positivity, fun a ha b hb ↦ ?_⟩
    suffices hle : ∀ s ∈ Icc (ε / 2) T, ∀ t ∈ Icc (ε / 2) T, s ≤ t →
        ‖u t - u s‖ ≤ (C₁ + C₂) * (t - s) ^ δ by
      rcases le_or_gt a b with hab | hba
      · rw [abs_of_nonneg (sub_nonneg.mpr hab)]; exact hle a ha b hb hab
      · rw [norm_sub_rev, abs_of_neg (sub_neg.mpr hba), neg_sub]; exact hle b hb a ha hba.le
    intro s hs t ht hst
    rcases eq_or_lt_of_le hst with rfl | hst_lt
    · simp [Real.zero_rpow hδ.ne']
    have hs_pos : 0 < s := (half_pos hε).trans_le hs.1
    have ht_pos : 0 < t := hs_pos.trans hst_lt
    rw [hu_eq t ⟨ht_pos.le, ht.2⟩, hu_eq s ⟨hs_pos.le, hs.2⟩, add_sub_add_comm]
    have h_hom : ‖S_V.realOperator t u₀ - S_V.realOperator s u₀‖ ≤ C₁ * (t - s) ^ δ := by
      rw [hSV_eq_lift ht_pos, hSV_eq_lift hs_pos]
      have hpow_le : s ^ (-θ - δ) ≤ (ε / 2) ^ (-θ - δ) :=
        Real.rpow_le_rpow_of_nonpos (half_pos hε) hs.1 (by linarith)
      calc ‖liftS t (ι u₀) - liftS s (ι u₀)‖
          = ‖liftS (s + (t - s)) (ι u₀) - liftS s (ι u₀)‖ := by rw [show s + (t - s) = t by ring]
        _ ≤ C_S * (1 + s ^ (-θ - δ)) * (t - s) ^ δ * ‖ι u₀‖ :=
            hliftS_diff hs_pos (sub_nonneg.mpr hst_lt.le) _
        _ ≤ C_S * (1 + (ε / 2) ^ (-θ - δ)) * (t - s) ^ δ * ‖ι u₀‖ := by gcongr
        _ = C₁ * (t - s) ^ δ := by dsimp only [C₁]; ring
    exact (norm_add_le _ _).trans ((add_le_add h_hom (diff_integral_liftS_le hθ hδ hθδ hCS hK
      hs_pos hst_lt ht.2 hliftS_norm hliftS_diff hcont_Ioi hFu_cont
      fun r hr ↦ hFV_bd _ (hu_bd r hr))).trans_eq (by ring))
  let Bu : ℝ → H := fun t ↦ if h : ι (u t) ∈ B.domain then B ⟨ι (u t), h⟩ else 0
  have hcl_eps : ∀ {t₀ : ℝ}, t₀ ∈ Ioc 0 T → ∃ ε ∈ Ioo 0 t₀, ContinuousOn Bu (Icc ε T) ∧
      ∀ t ∈ Icc ε T, ∃ hut : ι (u t) ∈ B.domain, Bu t = B ⟨ι (u t), hut⟩ ∧
        HasDerivWithinAt (fun s ↦ ι (u s)) (-Bu t + F_H (ι (u t))) (Icc ε T) t := by
    intro t₀ ht₀
    let ε : ℝ := t₀ / 2; have hε : 0 < ε := half_pos ht₀.1
    have hεt₀ : ε < t₀ := half_lt_self ht₀.1; have hεT : ε < T := hεt₀.trans_le ht₀.2
    obtain ⟨C_ε, hCε_nn, hhold_ε⟩ := hu_holder hε hεT
    have hF_sh : ∀ {c : ℝ}, ε / 2 ≤ c → c ≤ T →
        ∀ a ∈ Icc 0 (T - c), ∀ b ∈ Icc 0 (T - c),
          ‖F_V (u (c + b)) - F_V (u (c + a))‖ ≤ (L * C_ε) * |b - a| ^ δ :=
      fun {c} hc1 _ a ha b hb ↦ by
        have ha' : c + a ∈ Icc (ε / 2) T := ⟨by linarith [ha.1], by linarith [ha.2]⟩
        have hb' : c + b ∈ Icc (ε / 2) T := ⟨by linarith [hb.1], by linarith [hb.2]⟩
        calc ‖F_V (u (c + b)) - F_V (u (c + a))‖ ≤ L * ‖u (c + b) - u (c + a)‖ :=
              hFlip _ _ (hu_bd _ ⟨(half_pos hε).le.trans hb'.1, hb'.2⟩)
                (hu_bd _ ⟨(half_pos hε).le.trans ha'.1, ha'.2⟩)
          _ ≤ L * (C_ε * |(c + b) - (c + a)| ^ δ) :=
              mul_le_mul_of_nonneg_left (hhold_ε _ ha' _ hb') hL
          _ = (L * C_ε) * |b - a| ^ δ := by rw [add_sub_add_left_eq_sub, mul_assoc]
    have hdom_ε : ι (u ε) ∈ B.domain := by
      have hsh := S.duhamel_add_eq_duhamel_shift hf_all_c.continuousOn (ι u₀)
        (half_pos hε).le (half_pos hε).le
      rw [add_halves, hdu_eq_mild ε ⟨hε.le, hεT.le⟩,
        S.duhamel_eq_realOperator_add_duhamel_zero] at hsh
      have hd1 : S.realOperator (ε / 2)
          (S.duhamel (fun s ↦ F_V (u s)) (ι u₀) (ε / 2)) ∈ B.domain := by
        rw [S.realOperator_def]
        exact mem_domain_realSelfAdjointSemigroup B hB hB_nn (Real.toNNReal_pos.mpr (half_pos hε)) _
      have hpazy := duhamel_isClassical_of_holder B hB hB_nn B.domain.zero_mem (half_pos hε)
        ⟨hδ, by linarith⟩ (mul_nonneg hL hCε_nn) fun a ha b hb ↦ hF_sh le_rfl (by linarith) a
          ⟨ha.1, by linarith [ha.2, hεT]⟩ b ⟨hb.1, by linarith [hb.2, hεT]⟩
      exact hsh ▸ B.domain.add_mem hd1 (hpazy.mem_domain (right_mem_Icc.mpr (half_pos hε).le))
    have hdu_eq : EqOn (S.duhamel (fun τ ↦ F_V (u (ε + τ))) (ι (u ε)))
        (fun τ ↦ ι (u (ε + τ))) (Icc 0 (T - ε)) := fun τ hτ ↦ by
      rw [← hdu_eq_mild ε ⟨hε.le, hεT.le⟩,
        ← S.duhamel_add_eq_duhamel_shift hf_all_c.continuousOn (ι u₀) hε.le hτ.1,
        hdu_eq_mild (ε + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩]
    obtain ⟨_, _, Bw, hBw_cont, hBw⟩ := isInhomogeneousClassicalSolutionOn_iff.mp
      ((duhamel_isClassical_of_holder B hB hB_nn hdom_ε (sub_pos.mpr hεT) ⟨hδ, by linarith⟩
        (mul_nonneg hL hCε_nn) (hF_sh (half_le_self hε.le) hεT.le)).congr (fun _ _ ↦ rfl) hdu_eq)
    have hBu_eq_Bw : EqOn Bu (fun t ↦ Bw (t - ε)) (Icc ε T) := fun t ht ↦ by
      obtain ⟨hut, hBeq, _⟩ := hBw (t - ε) ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
      have hut' : ι (u t) ∈ B.domain := by simpa only [add_sub_cancel] using hut
      have hsub : (⟨ι (u (ε + (t - ε))), hut⟩ : B.domain) = ⟨ι (u t), hut'⟩ :=
        Subtype.ext (by simp only [add_sub_cancel])
      have hBu_t : Bu t = B ⟨ι (u t), hut'⟩ := by dsimp only [Bu]; split_ifs; rfl
      exact hBu_t.trans ((congrArg B hsub.symm).trans hBeq.symm)
    have hBw_c : ContinuousOn (fun t ↦ Bw (t - ε)) (Icc ε T) :=
      hBw_cont.comp (continuous_id.sub continuous_const).continuousOn
        fun t ht ↦ ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
    refine ⟨ε, ⟨hε, hεt₀⟩, hBw_c.congr hBu_eq_Bw, fun t ht ↦ ?_⟩
    obtain ⟨hut, hBeq, hd⟩ := hBw (t - ε) ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
    have hut' : ι (u t) ∈ B.domain := by simpa only [add_sub_cancel] using hut
    have hBeq' : Bw (t - ε) = B ⟨ι (u t), hut'⟩ :=
      hBeq.trans (congrArg B (Subtype.ext (by simp only [add_sub_cancel])))
    have hBu_t : Bu t = B ⟨ι (u t), hut'⟩ := by dsimp only [Bu]; split_ifs; rfl
    have hd_sub := hd.scomp_of_eq t
      (((hasDerivAt_id' t).sub_const ε).hasDerivWithinAt (s := Icc ε T))
      (fun s (hs : s ∈ Icc ε T) ↦ ⟨sub_nonneg.mpr hs.1, by linarith [hs.2]⟩) rfl
    refine ⟨hut', hBu_t, (hd_sub.congr (fun s _ ↦ by simp only [Function.comp_apply,
      add_sub_cancel]) (by simp only [Function.comp_apply, add_sub_cancel])).congr_deriv ?_⟩
    rw [one_smul, add_sub_cancel, hF_agree, hBeq', ← hBu_t]
  refine ⟨T, hT_pos, u, hu_cont, hu_0, isStrongSemilinearSolution_iff.mpr ⟨hT_pos, congrArg ι hu_0,
    ι.continuous.comp_continuousOn hu_cont, Bu, fun t₀ ht₀ ↦ ?_, fun t₀ ht₀ ↦ ?_⟩⟩
  · obtain ⟨ε, hε, hBc, _⟩ := hcl_eps ht₀
    exact (hBc t₀ ⟨hε.2.le, ht₀.2⟩).mono_of_mem_nhdsWithin (mem_of_superset
      (inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hε.2)) self_mem_nhdsWithin)
      fun s hs ↦ ⟨hs.1.le, hs.2.2⟩)
  · obtain ⟨ε, hε, _, hsol⟩ := hcl_eps ht₀; obtain ⟨hut, hBeq, hd⟩ := hsol t₀ ⟨hε.2.le, ht₀.2⟩
    exact ⟨hut, hBeq, hd.mono_of_mem_nhdsWithin (mem_of_superset
      (inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hε.2)) self_mem_nhdsWithin)
      fun s hs ↦ ⟨hs.1.le, hs.2.2⟩)⟩

/-- **Uniqueness of strong PDE solutions in the intermediate Banach space `V`**. -/
theorem unique_strong_semilinear_of_intermediate_space {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] (B : H →ₗ.[ℝ] H) (hB : IsSelfAdjoint B)
    (hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : H)⟫_ℝ) (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (S_V : StronglyContinuousSemigroup V)
    (hSV_inter : ∀ (t : ℝ≥0) (v : V), ι (S_V t v) = realSelfAdjointSemigroup B hB hB_nn t (ι v))
    (liftS : ℝ → H →L[ℝ] V)
    (hliftS_inter : ∀ {t : ℝ}, 0 < t → ∀ y : H,
      ι (liftS t y) =
        (realSelfAdjointSemigroup B hB hB_nn).toStronglyContinuousSemigroup.realOperator t y)
    {θ C_S : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hCS : 0 ≤ C_S)
    (hliftS_norm : ∀ {t : ℝ}, 0 < t → ∀ y : H, ‖liftS t y‖ ≤ C_S * (1 + t ^ (-θ)) * ‖y‖)
    {F_H : H → H} {F_V : V → H} (hF_agree : ∀ v : V, F_V v = F_H (ι v))
    (hF_lip : ∀ r : ℝ, 0 ≤ r → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x y : V, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖F_V x - F_V y‖ ≤ L * ‖x - y‖)
    {u₀ : V} {T : ℝ} (hT : 0 < T) {u v : ℝ → V}
    (hu_cont : ContinuousOn u (Icc 0 T)) (hv_cont : ContinuousOn v (Icc 0 T))
    (hu_sol : IsStrongSemilinearSolution B F_H (ι u₀) T (fun t ↦ ι (u t)))
    (hv_sol : IsStrongSemilinearSolution B F_H (ι u₀) T (fun t ↦ ι (v t))) :
    EqOn u v (Icc 0 T) := by
  let S := (realSelfAdjointSemigroup B hB hB_nn).toStronglyContinuousSemigroup
  have hcont_Ioi := continuousOn_liftS_Ioi hB hB_nn hι S_V hSV_inter hliftS_inter hθ hCS hliftS_norm
  obtain ⟨ru, hru⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
  obtain ⟨rv, hrv⟩ := isCompact_Icc.exists_bound_of_continuousOn hv_cont
  let r : ℝ := max (max ru rv) 0
  obtain ⟨L, hL, hFlip⟩ := hF_lip r (le_max_right _ _)
  have hu_le : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ r := fun t ht ↦
    (hru t ht).trans ((le_max_left ru rv).trans (le_max_left _ _))
  have hv_le : ∀ t ∈ Icc 0 T, ‖v t‖ ≤ r := fun t ht ↦
    (hrv t ht).trans ((le_max_right ru rv).trans (le_max_left _ _))
  have hFu_V := continuousOn_comp_lipschitz_ball hL hFlip hu_cont hu_le
  have hFv_V := continuousOn_comp_lipschitz_ball hL hFlip hv_cont hv_le
  have hm_u := hu_sol.isSemilinearMildSolutionOn hB hB_nn
    (hFu_V.congr fun t _ ↦ (hF_agree (u t)).symm)
  have hm_v := hv_sol.isSemilinearMildSolutionOn hB hB_nn
    (hFv_V.congr fun t _ ↦ (hF_agree (v t)).symm)
  obtain ⟨τ, hτ_pos, _, hτ_sum⟩ := choose_small_rpow_step hθ hθ1 (mul_nonneg hCS hL)
  have hstep : ∀ k : ℕ, ∀ t ∈ Icc 0 T, t ≤ (k : ℝ) * τ → u t = v t := by
    intro k; induction k with
    | zero =>
      intro t ht ht0; have : t = 0 := le_antisymm (by simpa using ht0) ht.1; subst this
      exact hι (hu_sol.apply_zero.trans hv_sol.apply_zero.symm)
    | succ k ih =>
      let Tₖ : ℝ := min T (((k : ℝ) + 1) * τ); have hTₖ_nn : 0 ≤ Tₖ := le_min hT.le (by positivity)
      let a : ℝ := min T ((k : ℝ) * τ); have ha_nn : 0 ≤ a := le_min hT.le (by positivity)
      have hsub_T : Icc 0 Tₖ ⊆ Icc 0 T := Icc_subset_Icc_right (min_le_left _ _)
      obtain ⟨t_m, htm_mem, htm_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hTₖ_nn)
        ((hu_cont.sub hv_cont).norm.mono hsub_T)
      have hm0 : ‖u t_m - v t_m‖ = 0 := by
        rcases le_or_gt t_m a with hle | hlt
        · simp [ih t_m (hsub_T htm_mem) (hle.trans (min_le_right _ _))]
        · let M : ℝ := ‖u t_m - v t_m‖
          have ha_tm : a ≤ t_m := hlt.le
          have htm_sub : t_m - a ≤ τ := by
            dsimp only [a]; rcases le_or_gt T ((k : ℝ) * τ) with hTk | hTk
            · rw [min_eq_left hTk]; linarith [htm_mem.2, min_le_left T (((k : ℝ) + 1) * τ), hτ_pos]
            · rw [min_eq_right hTk.le]; linarith [htm_mem.2, min_le_right T (((k : ℝ) + 1) * τ)]
          have hw_cont : ContinuousOn (fun s ↦ F_V (u s) - F_V (v s)) (Icc 0 T) := hFu_V.sub hFv_V
          have hι_eq : ι (u t_m - v t_m) =
              ∫ s in Ioc 0 t_m, S.realOperator (t_m - s) (F_V (u s) - F_V (v s)) := by
            have htm_T := hsub_T htm_mem
            rw [map_sub, hm_u.eq_integral htm_T, hm_v.eq_integral htm_T, add_sub_add_left_eq_sub,
              intervalIntegral.integral_of_le htm_T.1, intervalIntegral.integral_of_le htm_T.1,
              ← integral_sub (integrableOn_Ioc_realOp S
                (hFu_V.congr fun t _ ↦ (hF_agree _).symm) htm_T)
                (integrableOn_Ioc_realOp S (hFv_V.congr fun t _ ↦ (hF_agree _).symm) htm_T)]
            exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
              rw [← map_sub, hF_agree, hF_agree]
          have hint_m : IntegrableOn (fun s ↦ liftS (t_m - s) (F_V (u s) - F_V (v s)))
              (Ioc 0 t_m) volume := integrableOn_liftS (B_w := 2 * (L * r + ‖F_V 0‖)) (by linarith)
            hCS (by positivity) htm_mem.1 hliftS_norm hcont_Ioi
            (hw_cont.mono (Icc_subset_Icc_right (hsub_T htm_mem).2)) fun s hs ↦ by
              have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans (hsub_T htm_mem).2⟩
              have h1 := hFlip (u s) 0 (hu_le s hsT)
                ((norm_zero : ‖(0 : V)‖ = 0) ▸ le_max_right _ _)
              have h2 := hFlip (v s) 0 (hv_le s hsT)
                ((norm_zero : ‖(0 : V)‖ = 0) ▸ le_max_right _ _)
              rw [sub_zero] at h1 h2
              calc ‖F_V (u s) - F_V (v s)‖ ≤ ‖F_V (u s) - F_V 0‖ + ‖F_V 0 - F_V (v s)‖ :=
                    norm_sub_le_norm_sub_add_norm_sub _ _ _
                _ = ‖F_V (u s) - F_V 0‖ + ‖F_V (v s) - F_V 0‖ := by
                    rw [norm_sub_rev (F_V 0) (F_V (v s))]
                _ ≤ 2 * (L * r + ‖F_V 0‖) := by
                    nlinarith [hu_le s hsT, hv_le s hsT, norm_nonneg (F_V 0)]
          have hu_v_eq : u t_m - v t_m =
              ∫ s in Ioc 0 t_m, liftS (t_m - s) (F_V (u s) - F_V (v s)) :=
            hι (hι_eq.trans (coe_integral_liftS hB hB_nn ι liftS hliftS_inter htm_mem.1
              hint_m).symm)
          have hcut : (∫ s in Ioc 0 t_m, liftS (t_m - s) (F_V (u s) - F_V (v s))) =
              ∫ s in Ioc a t_m, liftS (t_m - s) (F_V (u s) - F_V (v s)) := by
            have hun : ∫ s in Ioc 0 t_m, liftS (t_m - s) (F_V (u s) - F_V (v s)) =
                (∫ s in Ioc 0 a, liftS (t_m - s) (F_V (u s) - F_V (v s))) +
                  ∫ s in Ioc a t_m, liftS (t_m - s) (F_V (u s) - F_V (v s)) := by
              rw [← Ioc_union_Ioc_eq_Ioc ha_nn ha_tm,
                setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
                  (hint_m.mono_set (Ioc_subset_Ioc_right ha_tm))
                  (hint_m.mono_set (Ioc_subset_Ioc_left ha_nn))]
            have h0 : ∫ s in Ioc 0 a, liftS (t_m - s) (F_V (u s) - F_V (v s)) = 0 :=
              setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
                rw [ih s ⟨hs.1.le, hs.2.trans (min_le_left _ _)⟩ (hs.2.trans (min_le_right _ _)),
                  sub_self, map_zero]
            rw [hun, h0, zero_add]
          have hbd := norm_integral_liftS_le (B := L * M) hθ1 hCS (mul_nonneg hL (norm_nonneg _))
            ha_tm hliftS_norm hcont_Ioi
            (hw_cont.mono (Icc_subset_Icc ha_nn (hsub_T htm_mem).2)) fun s hs ↦
              (hFlip _ _ (hu_le s ⟨ha_nn.trans hs.1.le, hs.2.trans (hsub_T htm_mem).2⟩)
                (hv_le s ⟨ha_nn.trans hs.1.le, hs.2.trans (hsub_T htm_mem).2⟩)).trans
                (mul_le_mul_of_nonneg_left
                  (htm_max ⟨ha_nn.trans hs.1.le, hs.2.trans htm_mem.2⟩) hL)
          have hM_le : M ≤ (1 / 2) * M := by
            calc M = ‖∫ s in Ioc a t_m, liftS (t_m - s) (F_V (u s) - F_V (v s))‖ := by
                  rw [← hcut, ← hu_v_eq]
              _ ≤ C_S * (L * M) * ((t_m - a) + (t_m - a) ^ (1 - θ) / (1 - θ)) := hbd
              _ ≤ C_S * (L * M) * (τ + τ ^ (1 - θ) / (1 - θ)) := mul_le_mul_of_nonneg_left
                  (add_le_add htm_sub (div_le_div_of_nonneg_right
                    (Real.rpow_le_rpow (sub_nonneg.mpr ha_tm) htm_sub (by linarith)) (by linarith)))
                  (by positivity)
              _ = C_S * L * (τ + τ ^ (1 - θ) / (1 - θ)) * M := by ring
              _ ≤ (1 / 2) * M := mul_le_mul_of_nonneg_right hτ_sum (norm_nonneg _)
          linarith [norm_nonneg (u t_m - v t_m)]
      intro t ht ht_le
      exact sub_eq_zero.mp (norm_le_zero_iff.mp ((htm_max ⟨ht.1, le_min ht.2
        (by simpa only [Nat.cast_add, Nat.cast_one] using ht_le)⟩).trans_eq hm0))
  obtain ⟨k, hk⟩ := exists_nat_gt (T / τ)
  intro t ht; exact hstep k t ht (ht.2.trans ((div_lt_iff₀ hτ_pos).mp hk).le)

end WellPosednessTheory

end FractionalEvolution
end
end
