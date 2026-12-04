/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SobolevSymmetrization.CoareaRadialProfile

import TauCeti.Analysis.BoundedVariation.SchwarzRearrangement
import TauCeti.Analysis.Sobolev.W1p.LevelSet
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Distribution Continuity and Pólya–Szegő Equality / Perimeter-Deficit Bridge

This module builds on `PaperLib.Analysis.SobolevSymmetrization.CoareaRadialProfile` to establish
the coarea-distribution bridge for Schwarz symmetrization `u*` of `u ∈ W^{1,p}_0(Ω)` (`1 < p < ∞`)
on bounded open subsets `Ω ⊆ ℝⁿ`:

1. **Distribution equality and continuity under non-flatness**: `μ_{u*}(t) = μ_u(t)` on `[0, ∞)`,
   and `μ_u` is continuous on `(0, M₀)` whenever `{∇u* = 0} ∩ {0 < u* < M₀}` is null.
2. **Pólya–Szegő equality and `p = 2` perimeter-deficit bridge**: under Pólya–Szegő equality
   `∫_Ω ‖∇u‖^p = ∫_{Ω*} ‖∇u*‖^p`, superlevel perimeters agree a.e. on `(0, ∞)`; for `p = 2`,
   we obtain the quantitative Cianchi–Esposito–Fusco–Trombetti (CEFT) perimeter-deficit
   inequalities.
3. **Non-vacuity witness**: explicit verification on the planar unit-disk torsion stress function.

## Main declarations

* `TauCeti.distributionFun_schwarzSymmetrization_eq_of_nonneg`,
  `TauCeti.continuousAt_distributionFun_of_schwarzSymmetrization_flat_null`,
  `TauCeti.continuousOn_distributionFun_Ioo_of_schwarzSymmetrization_flat_null`.
* `TauCeti.ae_perimeter_eq_perimeter_schwarzSymmetrization_of_polyaSzego_eq`,
  `TauCeti.continuousOn_and_ae_perimeter_eq_of_polyaSzego_eq`.
* `TauCeti.setIntegral_perimeter_sq_sub_schwarzSymmetrization_sq_div_le`,
  `TauCeti.setIntegral_perimeter_sub_schwarzSymmetrization_sq_div_le`,
  `TauCeti.sq_setIntegral_perimeter_sub_schwarzSymmetrization_Ioo_le`.
* `TauCeti.exists_coarea_distribution_witness`.
-/

public section

noncomputable section

namespace TauCeti

open Bornology Filter _root_.MeasureTheory Metric Module
  PaperLib.Analysis.SobolevSymmetrization Set TopologicalSpace Topology
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal

/-! ### 1. Distribution Equality and Continuity Under Non-Flatness -/

section DistributionContinuity

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- On `[0, ∞)`, the distribution function of `u*` on `Ω*` coincides with `μ_u` on `Ω`. -/
theorem distributionFun_schwarzSymmetrization_eq_of_nonneg (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω p)
    {t : ℝ} (ht : 0 ≤ t) :
    distributionFun (volume.restrict (symmetrizedBallOpens volume Ω :
        Set (EuclideanSpace ℝ (Fin n))))
      (W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p volume (symmetrizedBallOpens volume Ω) p)) t =
      distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        (W1p.value (u : W1p volume Ω p)) t := by
  let uStar := W1p0.schwarzSymmetrization hΩ hp1 hp_top u
  have hequi := equimeasurable_iff.1 (W1p0.equimeasurable_schwarzSymmetrization hΩ hp1 hp_top u)
    (ENNReal.ofReal t)
  rw [distributionFun_def, distributionFun_def, Measure.real_def, Measure.real_def]
  congr 1
  have hset : (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) =
      symmetrizedBall volume (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    coe_symmetrizedBallOpens volume Ω
  have hL : (volume.restrict (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))))
      {x | t < |W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) p) x|} =
      (volume.restrict (symmetrizedBall volume (Ω : Set (EuclideanSpace ℝ (Fin n)))))
        {x | ENNReal.ofReal t <
          ‖W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) p) x‖ₑ} := by
    rw [Measure.restrict_apply' (symmetrizedBallOpens volume Ω).isOpen.measurableSet,
      Measure.restrict_apply' (measurableSet_symmetrizedBall volume _)]
    refine measure_congr (ae_eq_set.2 ⟨?_, ?_⟩) <;> rw [measure_eq_zero_iff_ae_notMem] <;>
      filter_upwards [(ae_restrict_iff' (measurableSet_symmetrizedBall volume _)).1
        (W1p0.schwarzSymmetrization_nonneg_ae hΩ hp1 hp_top u)] with x hnn hm
    · rw [Set.mem_sdiff] at hm
      have hxs : x ∈ symmetrizedBall volume (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
        hset ▸ hm.1.2
      refine hm.2 ⟨?_, hxs⟩
      rw [mem_ofPred_eq, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn hxs)]
      have hm1 : t < W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) p) x := by
        have h := hm.1.1
        dsimp only [mem_ofPred_eq] at h
        rwa [abs_of_nonneg (hnn hxs)] at h
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).2 hm1
    · rw [Set.mem_sdiff] at hm
      have hxs : x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) :=
        hset.symm ▸ hm.1.2
      refine hm.2 ⟨?_, hxs⟩
      rw [mem_ofPred_eq, abs_of_nonneg (hnn hm.1.2)]
      have h1 := hm.1.1
      rw [mem_ofPred_eq, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn hm.1.2),
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht] at h1
      exact h1
  have hR : (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
      {y | t < |W1p.value (u : W1p volume Ω p) y|} =
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        {y | ENNReal.ofReal t < ‖W1p.value (u : W1p volume Ω p) y‖ₑ} := by
    congr 1; ext y; simp only [mem_ofPred_eq, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht]
  exact hL.trans (hequi.trans hR.symm)

private lemma deriv_distributionFun_schwarzSymmetrization_eq (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω p)
    {t : ℝ} (ht : 0 < t) :
    deriv (distributionFun (volume.restrict (symmetrizedBallOpens volume Ω :
        Set (EuclideanSpace ℝ (Fin n))))
      (W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p volume (symmetrizedBallOpens volume Ω) p))) t =
      deriv (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        (W1p.value (u : W1p volume Ω p))) t :=
  Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun _ hs ↦
    distributionFun_schwarzSymmetrization_eq_of_nonneg hp1 hp_top hΩ u (le_of_lt hs))

/-- **Continuity of the distribution function under non-flatness of `u*`**: if `u*` has zero
flat-gradient set `{∇u* = 0} ∩ {0 < u* < M₀}`, then `μ_u` is continuous at every `t₀ ∈ (0, M₀)`.
-/
theorem continuousAt_distributionFun_of_schwarzSymmetrization_flat_null
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω p) {M₀ t₀ : ℝ} (ht₀_pos : 0 < t₀) (ht₀_lt : t₀ < M₀)
    (hflat : volume {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
        W1p.gradient (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
          W1p volume (symmetrizedBallOpens volume Ω) p) x = 0 ∧
        0 < W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
          W1p volume (symmetrizedBallOpens volume Ω) p) x ∧
        W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
          W1p volume (symmetrizedBallOpens volume Ω) p) x < M₀} = 0) :
    ContinuousAt (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (W1p.value (u : W1p volume Ω p))) t₀ := by
  let Ωs : Opens (EuclideanSpace ℝ (Fin n)) := symmetrizedBallOpens volume Ω
  let uStar : W1p0 volume Ωs p := W1p0.schwarzSymmetrization hΩ hp1 hp_top u
  let μu := distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (W1p.value (u : W1p volume Ω p))
  have hΩs_bdd : IsBounded (Ωs : Set (EuclideanSpace ℝ (Fin n))) :=
    isBounded_symmetrizedBallOpens volume hΩ
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Ωs : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hΩs_bdd.measure_lt_top.ne
  have hlevel0 : volume {x ∈ (Ωs : Set (EuclideanSpace ℝ (Fin n))) |
      W1p.value (uStar : W1p volume Ωs p) x = t₀} = 0 := by
    have hsub : {x ∈ (Ωs : Set (EuclideanSpace ℝ (Fin n))) |
          W1p.value (uStar : W1p volume Ωs p) x = t₀} ≤ᵐ[volume]
        {x ∈ (Ωs : Set (EuclideanSpace ℝ (Fin n))) |
          W1p.gradient (uStar : W1p volume Ωs p) x = 0 ∧
          0 < W1p.value (uStar : W1p volume Ωs p) x ∧
          W1p.value (uStar : W1p volume Ωs p) x < M₀} := by
      filter_upwards [(ae_restrict_iff' Ωs.isOpen.measurableSet).1
        (W1p.gradient_ae_eq_zero_on_level_set hp_top (uStar : W1p volume Ωs p) t₀)]
        with x hx ⟨hxΩ, hxt⟩
      exact ⟨hxΩ, hx hxΩ hxt, hxt ▸ ht₀_pos, hxt ▸ ht₀_lt⟩
    exact le_antisymm ((measure_mono_ae hsub).trans hflat.le) zero_le
  have hm_s : AEMeasurable (W1p.value (uStar : W1p volume Ωs p)) (volume.restrict Ωs) :=
    (Lp.aestronglyMeasurable _).aemeasurable
  let g := hm_s.mk (W1p.value (uStar : W1p volume Ωs p))
  let S : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦
    {x ∈ (Ωs : Set (EuclideanSpace ℝ (Fin n))) |
      max 0 (t₀ - 1 / ((k : ℝ) + 1)) < g x ∧ g x ≤ t₀}
  have hS_anti : Antitone S := fun _ _ hjk x hx ↦ ⟨hx.1, (max_le_max_left 0
    (sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hjk)) t₀)).trans_lt hx.2.1, hx.2.2⟩
  have hS_iInter : ⋂ k : ℕ, S k = {x ∈ (Ωs : Set (EuclideanSpace ℝ (Fin n))) | g x = t₀} := by
    ext x; simp only [S, mem_iInter, mem_ofPred_eq]
    refine ⟨fun hx ↦ ⟨(hx 0).1, le_antisymm (hx 0).2.2 (le_of_forall_pos_le_add fun ε hε ↦ ?_)⟩,
      fun ⟨hx1, hx2⟩ k ↦ ⟨hx1, max_lt (hx2 ▸ ht₀_pos)
        (by rw [hx2]; exact sub_lt_self _ (by positivity)), hx2.le⟩⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    have hk' := (le_max_right 0 _).trans_lt (hx k).2.1
    linarith
  have hS_tendsto : Tendsto (fun k ↦ volume.real (S k)) atTop (𝓝 0) := by
    have hm0 : volume (S 0) ≠ ∞ :=
      ((measure_mono (sep_subset _ _)).trans_lt hΩs_bdd.measure_lt_top).ne
    have hvol := tendsto_measure_iInter_atTop (fun k ↦ (Ωs.isOpen.measurableSet.inter
      ((measurableSet_lt measurable_const hm_s.measurable_mk).inter
        (measurableSet_le hm_s.measurable_mk measurable_const))).nullMeasurableSet)
      hS_anti ⟨0, hm0⟩
    change Tendsto (fun k ↦ volume (S k)) atTop (𝓝 (volume (⋂ k, S k))) at hvol
    rw [hS_iInter, measure_congr (ae_eq_set_sep_of_ae_eq hm_s.ae_eq_mk.symm (· = t₀)),
      hlevel0] at hvol
    simpa only [Measure.real_def, ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hvol
  have hS_eq : ∀ k : ℕ, volume.real (S k) =
      μu (max 0 (t₀ - 1 / ((k : ℝ) + 1))) - μu t₀ := fun k ↦ by
    have h1 := measureReal_shell_abs_eq hΩs_bdd uStar
      (max_le ht₀_pos.le (sub_le_self t₀ (by positivity))) (t₁ := max 0 (t₀ - 1 / ((k : ℝ) + 1)))
    have hnn := W1p0.schwarzSymmetrization_nonneg_ae hΩ hp1 hp_top u
    rw [← coe_symmetrizedBallOpens] at hnn
    have h2 := ae_eq_set_shell_abs_of_nonneg hnn (max 0 (t₀ - 1 / ((k : ℝ) + 1))) t₀
    have h3 := ae_eq_set_sep_of_ae_eq hm_s.ae_eq_mk.symm
      (fun r ↦ max 0 (t₀ - 1 / ((k : ℝ) + 1)) < r ∧ r ≤ t₀)
    rw [measureReal_congr (h3.trans h2), h1,
      distributionFun_schwarzSymmetrization_eq_of_nonneg hp1 hp_top hΩ u (le_max_left _ _),
      distributionFun_schwarzSymmetrization_eq_of_nonneg hp1 hp_top hΩ u ht₀_pos.le]
  have hleft : ContinuousWithinAt μu (Iio t₀) t₀ := by
    refine tendsto_order.2 ⟨fun c hc ↦ eventually_nhdsWithin_of_forall fun _ (hs : _ < t₀) ↦
        hc.trans_le (antitone_distributionFun _ _ hs.le), fun c hc ↦ ?_⟩
    obtain ⟨k, hk⟩ := ((tendsto_order.1 hS_tendsto).2 (c - μu t₀) (sub_pos.2 hc)).exists
    rw [hS_eq k] at hk
    refine nhdsWithin_le_nhds ?_
    filter_upwards [Ioo_mem_nhds
      (max_lt ht₀_pos (sub_lt_self t₀ (one_div_pos.2 (by positivity : (0 : ℝ) < (k : ℝ) + 1))))
      (lt_add_one t₀)] with s hs
    exact (antitone_distributionFun _ _ hs.1.le).trans_lt (by linarith)
  have hright : ContinuousWithinAt μu (Ici t₀) t₀ := continuousWithinAt_distributionFun_Ici _ _ t₀
  rw [ContinuousAt, ← nhdsWithin_univ, ← Iio_union_Ici (a := t₀), nhdsWithin_union]
  exact tendsto_sup.2 ⟨hleft, hright⟩

/-- Continuity of `μ_u` on `(0, M₀)` under zero flat-gradient set on `{0 < u* < M₀}`. -/
theorem continuousOn_distributionFun_Ioo_of_schwarzSymmetrization_flat_null
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω p) (M₀ : ℝ)
    (hflat : volume {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
        W1p.gradient (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
          W1p volume (symmetrizedBallOpens volume Ω) p) x = 0 ∧
        0 < W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
          W1p volume (symmetrizedBallOpens volume Ω) p) x ∧
        W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
          W1p volume (symmetrizedBallOpens volume Ω) p) x < M₀} = 0) :
    ContinuousOn (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (W1p.value (u : W1p volume Ω p))) (Ioo 0 M₀) :=
  fun _ ht ↦ (continuousAt_distributionFun_of_schwarzSymmetrization_flat_null
    hp1 hp_top hΩ u ht.1 ht.2 hflat).continuousWithinAt

end DistributionContinuity

/-! ### 2. Pólya–Szegő Equality and `p = 2` Perimeter-Deficit Bridge -/

section PolyaSzegoEqualityAndDeficitBridge

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma perimeter_schwarzSymmetrization_le (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω p)
    {t : ℝ} (ht : 0 ≤ t) :
    perimeter volume ⊤
        {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
          t < W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
            W1p volume (symmetrizedBallOpens volume Ω) p) x} ≤
      perimeter volume ⊤
        {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
          t < |W1p.value (u : W1p volume Ω p) x|} := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ωs := symmetrizedBallOpens volume Ω
  let uStar := W1p0.schwarzSymmetrization hΩ hp1 hp_top u
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let S : Set (EuclideanSpace ℝ (Fin 0)) :=
      {x ∈ (Ωs : Set (EuclideanSpace ℝ (Fin 0))) | t < W1p.value (uStar : W1p volume Ωs p) x}
    change perimeter volume ⊤ S ≤ _
    rcases S.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
    · simp [h0]
    · have h1 : S = univ := eq_univ_of_forall fun y ↦ Subsingleton.elim y x ▸ hx
      simp [h1]
  have : Nontrivial E := by have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; infer_instance
  let f_u : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω p) y|
  let g_u : E → ℝ≥0∞ := symmDecreasingRearr volume (Ω : Set E) f_u
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hpr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hf_aem : AEMeasurable f_u (volume.restrict (Ω : Set E)) :=
    (ENNReal.continuous_ofReal.measurable.comp continuous_abs.measurable).comp_aemeasurable
      (Lp.aestronglyMeasurable _).aemeasurable
  have heLp_g : eLpNorm g_u p (volume.restrict (symmetrizedBall volume (Ω : Set E))) < ∞ := by
    dsimp only [g_u]
    rw [eLpNorm_restrict_symmDecreasingRearr volume Ω.isOpen.measurableSet.nullMeasurableSet
      hf_aem p]
    have hcongr : eLpNorm f_u p (volume.restrict (Ω : Set E)) =
        eLpNorm (W1p.value (u : W1p volume Ω p)) p (volume.restrict (Ω : Set E)) :=
      eLpNorm_congr_eNorm_ae hf_aem.aestronglyMeasurable (Lp.aestronglyMeasurable _)
        (.of_forall fun y ↦ by simp [f_u, eNorm_eq_self, Real.eNorm_eq_ofReal_abs])
    rw [hcongr]
    exact (Lp.memLp _).eLpNorm_lt_top
  have hg_lt_top : ∀ᵐ x ∂volume.restrict (symmetrizedBall volume (Ω : Set E)), g_u x ≠ ∞ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
      (measurable_symmDecreasingRearr volume (Ω : Set E) _).aestronglyMeasurable] at heLp_g
    have hint_ne : (∫⁻ x in symmetrizedBall volume (Ω : Set E), g_u x ^ p.toReal) ≠ ∞ :=
      fun htop ↦ by
        have h1 : (∫⁻ x in symmetrizedBall volume (Ω : Set E), ‖g_u x‖ₑ ^ p.toReal) = ∞ := by
          simpa [eNorm_eq_self] using htop
        rw [h1, ENNReal.top_rpow_of_pos (one_div_pos.2 hpr0)] at heLp_g
        exact heLp_g.ne rfl
    filter_upwards [ae_lt_top'
      ((measurable_symmDecreasingRearr volume (Ω : Set E) _).pow_const p.toReal).aemeasurable
        hint_ne] with x hx htop
    change g_u x ^ p.toReal < ∞ at hx
    rw [htop, ENNReal.top_rpow_of_pos hpr0] at hx
    exact hx.ne rfl
  have hset_eq : {x ∈ (Ωs : Set E) | t < W1p.value (uStar : W1p volume Ωs p) x} =ᵐ[volume]
      {x | ENNReal.ofReal t < schwarzRearrangement volume ((Ω : Set E).indicator f_u) x} := by
    have hval := (ae_restrict_iff' (measurableSet_symmetrizedBall volume _)).1
      (W1p0.schwarzSymmetrization_value_ae hΩ hp1 hp_top u)
    have hnt := (ae_restrict_iff' (measurableSet_symmetrizedBall volume _)).1 hg_lt_top
    refine ae_eq_set.2 ⟨?_, ?_⟩ <;> rw [measure_eq_zero_iff_ae_notMem] <;>
      filter_upwards [hval, hnt] with x hv hn hm
    · rw [Set.mem_sdiff, mem_ofPred_eq, mem_ofPred_eq] at hm
      have hxs : x ∈ symmetrizedBall volume (Ω : Set E) :=
        coe_symmetrizedBallOpens volume Ω ▸ hm.1.1
      refine hm.2 ?_
      rw [← symmDecreasingRearr_def]
      change ENNReal.ofReal t < g_u x
      have h1 := hm.1.2
      rw [hv hxs] at h1
      exact (ENNReal.ofReal_lt_iff_lt_toReal ht (hn hxs)).2 h1
    · rw [Set.mem_sdiff, mem_ofPred_eq, mem_ofPred_eq] at hm
      rw [← symmDecreasingRearr_def] at hm
      by_cases hxs : x ∈ symmetrizedBall volume (Ω : Set E)
      · refine hm.2 ⟨(coe_symmetrizedBallOpens volume Ω).symm ▸ hxs, ?_⟩
        rw [hv hxs]
        exact (ENNReal.ofReal_lt_iff_lt_toReal ht (hn hxs)).1 hm.1
      · exact absurd hm.1
          (by rw [symmDecreasingRearr_eq_zero_of_notMem _ _ hxs]; exact not_lt.2 zero_le)
  have hsrc : {x | ENNReal.ofReal t < (Ω : Set E).indicator f_u x} =
      {x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω p) x|} := by
    ext x; by_cases hx : x ∈ Ω <;>
      simp [hx, SetLike.mem_coe, f_u, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht]
  have hs_null : NullMeasurableSet
      {x | ENNReal.ofReal t < (Ω : Set E).indicator f_u x} volume := by
    have hind : AEMeasurable ((Ω : Set E).indicator f_u) volume :=
      (aemeasurable_indicator_iff Ω.isOpen.measurableSet).2 hf_aem
    exact nullMeasurableSet_lt aemeasurable_const hind
  rw [perimeter_congr_ae (ae_restrict_of_ae hset_eq), ← hsrc]
  exact hs_null.perimeter_setOf_lt_schwarzRearrangement_le

/-- **Pólya–Szegő equality implies a.e. superlevel perimeter equality (`1 < p < ∞`)**: if
`∫_Ω ‖∇u‖^p = ∫_{Ω*} ‖∇u*‖^p`, then `P({|u| > t}) = P({u* > t})` for almost every `t > 0`. -/
theorem ae_perimeter_eq_perimeter_schwarzSymmetrization_of_polyaSzego_eq
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω p)
    (heq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (u : W1p volume Ω p) x‖ ^ p.toReal =
      ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
          W1p volume (symmetrizedBallOpens volume Ω) p) x‖ ^ p.toReal) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      perimeter volume ⊤ {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
          t < |W1p.value (u : W1p volume Ω p) x|} =
        perimeter volume ⊤
          {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
            t < W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
              W1p volume (symmetrizedBallOpens volume Ω) p) x} := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ωs := symmetrizedBallOpens volume Ω
  let uStar := W1p0.schwarzSymmetrization hΩ hp1 hp_top u
  let μu := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω p))
  let Pu : ℝ → ℝ := fun t ↦
    (perimeter volume ⊤ {x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω p) x|}).toReal
  let Ps : ℝ → ℝ := fun t ↦
    (perimeter volume ⊤ {x ∈ (Ωs : Set E) | t < W1p.value (uStar : W1p volume Ωs p) x}).toReal
  let Fu : ℝ → ℝ := fun t ↦ Pu t ^ p.toReal / (-deriv μu t) ^ (p.toReal - 1)
  let Fs : ℝ → ℝ := fun t ↦ Ps t ^ p.toReal / (-deriv μu t) ^ (p.toReal - 1)
  have hΩs_bdd : IsBounded (Ωs : Set E) := isBounded_symmetrizedBallOpens volume hΩ
  have hnn : 0 ≤ᵐ[volume.restrict (Ωs : Set E)] W1p.value (uStar : W1p volume Ωs p) := by
    have h := W1p0.schwarzSymmetrization_nonneg_ae hΩ hp1 hp_top u
    rwa [← coe_symmetrizedBallOpens volume Ω] at h
  have hFu_int : IntegrableOn Fu (Ioi 0) volume :=
    (integrableOn_perimeter_rpow_div_neg_deriv_distributionFun hp1 hp_top hΩ u
      measurableSet_Ioi subset_rfl).1
  have hFs_int : IntegrableOn Fs (Ioi 0) volume := by
    have h0 := (integrableOn_perimeter_rpow_div_neg_deriv_distributionFun hp1 hp_top hΩs_bdd uStar
      measurableSet_Ioi subset_rfl).1
    refine h0.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    dsimp only [Fs, Ps, μu]
    rw [perimeter_congr_ae (ae_restrict_of_ae (ae_eq_set_lt_abs_of_nonneg hnn t)),
      deriv_distributionFun_schwarzSymmetrization_eq hp1 hp_top hΩ u ht]
  have hFs_eq_energy : ∫ t in Ioi (0 : ℝ), Fs t =
      ∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs p) x‖ ^ p.toReal := by
    rw [setIntegral_norm_gradient_rpow_schwarzSymmetrization_eq_perimeter_div hp1 hp_top hΩ u]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    dsimp only [Fs, Ps, μu]
    rw [deriv_distributionFun_schwarzSymmetrization_eq hp1 hp_top hΩ u ht]
  have hFu_le_Fs : ∫ t in Ioi (0 : ℝ), Fu t ≤ ∫ t in Ioi (0 : ℝ), Fs t := by
    calc ∫ t in Ioi (0 : ℝ), Fu t
        ≤ ∫ x in {x ∈ (Ω : Set E) | |W1p.value (u : W1p volume Ω p) x| ∈ Ioi (0 : ℝ)},
            ‖W1p.gradient (u : W1p volume Ω p) x‖ ^ p.toReal :=
          setIntegral_perimeter_rpow_div_neg_deriv_distributionFun_le hp1 hp_top hΩ u
            measurableSet_Ioi subset_rfl
      _ ≤ ∫ x in (Ω : Set E), ‖W1p.gradient (u : W1p volume Ω p) x‖ ^ p.toReal := by
          refine setIntegral_mono_set ?_ (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            (Eventually.of_forall (sep_subset _ _))
          have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
          exact (Lp.memLp (W1p.gradient (u : W1p volume Ω p))).integrable_norm_rpow hp0 hp_top
      _ = ∫ t in Ioi (0 : ℝ), Fs t := heq.trans hFs_eq_energy.symm
  have hsub_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun t ↦ Fu t - Fs t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_perimeter_setOf_lt_abs_lt_top_Ioi hp_top hΩ u] with t ht htop
    have hP_le : Ps t ≤ Pu t := ENNReal.toReal_mono htop.ne
      (perimeter_schwarzSymmetrization_le hp1 hp_top hΩ u ht.le)
    refine sub_nonneg.2 (div_le_div_of_nonneg_right ?_
      (Real.rpow_nonneg (neg_nonneg.2 (deriv_distributionFun_nonpos hΩ u t)) _))
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg hP_le
      (zero_lt_one.trans
        (by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono hp_top hp1)).le
  have hsub_zero : ∫ t in Ioi (0 : ℝ), (Fu t - Fs t) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hsub_nn)
    rw [integral_sub hFu_int hFs_int]
    linarith
  have hF_ae_eq : (fun t ↦ Fu t - Fs t) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hsub_nn (hFu_int.sub hFs_int)).1 hsub_zero
  have hpr0 : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_perimeter_setOf_lt_abs_lt_top_Ioi hp_top hΩ u,
    ae_neg_deriv_distributionFun_pos_of_perimeter_pos hp1 hp_top hΩ u,
    hF_ae_eq] with t ht hPu_top hneg_pos hdiff
  have hPle := perimeter_schwarzSymmetrization_le hp1 hp_top hΩ u ht.le
  have hPs_top : perimeter volume ⊤
      {x ∈ (Ωs : Set E) | t < W1p.value (uStar : W1p volume Ωs p) x} < ∞ :=
    hPle.trans_lt hPu_top
  rcases eq_or_lt_of_le (zero_le (a := perimeter volume ⊤
      {x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω p) x|})) with h0 | hpos
  · rw [← h0] at hPle
    exact ((le_antisymm hPle zero_le).trans h0).symm
  · have hPu_pos : 0 < Pu t := ENNReal.toReal_pos hpos.ne' hPu_top.ne
    have hd_pos : 0 < (-deriv μu t) ^ (p.toReal - 1) :=
      Real.rpow_pos_of_pos (hneg_pos hPu_pos) _
    have hFeq : Pu t ^ p.toReal / (-deriv μu t) ^ (p.toReal - 1) =
        Ps t ^ p.toReal / (-deriv μu t) ^ (p.toReal - 1) := sub_eq_zero.1 hdiff
    rw [div_eq_div_iff hd_pos.ne' hd_pos.ne', mul_right_cancel_iff_of_pos hd_pos] at hFeq
    have hP_eq : Pu t = Ps t := Real.rpow_left_injOn hpr0.ne'
      (mem_Ici.2 ENNReal.toReal_nonneg) (mem_Ici.2 ENNReal.toReal_nonneg) hFeq
    exact (ENNReal.toReal_eq_toReal_iff' hPu_top.ne hPs_top.ne).1 hP_eq

/-- **Simultaneous distribution continuity and a.e. level-set perimeter equality**: if `u`
achieves Pólya–Szegő equality and `u*` has zero flat-gradient set on `{0 < u* < M₀}`, then `μ_u`
is continuous on `(0, M₀)` and `P({|u| > t}) = P({u* > t})` for almost every `t > 0`. -/
theorem continuousOn_and_ae_perimeter_eq_of_polyaSzego_eq
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω p) (M₀ : ℝ)
    (heq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (u : W1p volume Ω p) x‖ ^ p.toReal =
      ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
          W1p volume (symmetrizedBallOpens volume Ω) p) x‖ ^ p.toReal)
    (hflat : volume {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
        W1p.gradient (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
          W1p volume (symmetrizedBallOpens volume Ω) p) x = 0 ∧
        0 < W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
          W1p volume (symmetrizedBallOpens volume Ω) p) x ∧
        W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
          W1p volume (symmetrizedBallOpens volume Ω) p) x < M₀} = 0) :
    ContinuousOn (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (W1p.value (u : W1p volume Ω p))) (Ioo 0 M₀) ∧
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      perimeter volume ⊤ {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
          t < |W1p.value (u : W1p volume Ω p) x|} =
        perimeter volume ⊤
          {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
            t < W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
              W1p volume (symmetrizedBallOpens volume Ω) p) x} :=
  ⟨continuousOn_distributionFun_Ioo_of_schwarzSymmetrization_flat_null hp1 hp_top hΩ u M₀ hflat,
    ae_perimeter_eq_perimeter_schwarzSymmetrization_of_polyaSzego_eq hp1 hp_top hΩ u heq⟩

private lemma ceft_p2_integrableOn_sq {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2) :
    let hp1 : (1 : ℝ≥0∞) < 2 := by norm_num
    let hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
    let Ωs := symmetrizedBallOpens volume Ω
    let uStar := @W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
      volume _ Ω 2 ⟨by norm_num⟩ hΩ hp1 hp_top u
    let μu := distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (W1p.value (u : W1p volume Ω 2))
    let Pu : ℝ → ℝ := fun t ↦ (perimeter volume ⊤
      {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) | t < |W1p.value (u : W1p volume Ω 2) x|}).toReal
    let Ps : ℝ → ℝ := fun t ↦ (perimeter volume ⊤
      {x ∈ (Ωs : Set (EuclideanSpace ℝ (Fin n))) |
        t < W1p.value (uStar : W1p volume Ωs 2) x}).toReal
    let d : ℝ → ℝ := fun t ↦ -deriv μu t
    IntegrableOn (fun t ↦ Pu t ^ 2 / d t) (Ioi 0) volume ∧
      IntegrableOn (fun t ↦ Ps t ^ 2 / d t) (Ioi 0) volume := by
  intro hp1 hp_top Ωs uStar μu Pu Ps d
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hΩs_bdd : IsBounded (Ωs : Set (EuclideanSpace ℝ (Fin n))) :=
    isBounded_symmetrizedBallOpens volume hΩ
  have hnn : 0 ≤ᵐ[volume.restrict (Ωs : Set (EuclideanSpace ℝ (Fin n)))]
      W1p.value (uStar : W1p volume Ωs 2) := by
    have h := W1p0.schwarzSymmetrization_nonneg_ae hΩ hp1 hp_top u
    rwa [← coe_symmetrizedBallOpens volume Ω] at h
  have hPu : IntegrableOn (fun t ↦ Pu t ^ 2 / d t) (Ioi 0) volume := by
    simpa only [Pu, d, μu, show (2 : ℝ≥0∞).toReal = 2 by norm_num,
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_two, Real.rpow_one] using
      (integrableOn_perimeter_rpow_div_neg_deriv_distributionFun hp1 hp_top hΩ u
        measurableSet_Ioi subset_rfl).1
  have hPs : IntegrableOn (fun t ↦ Ps t ^ 2 / d t) (Ioi 0) volume := by
    have h0 := (integrableOn_perimeter_rpow_div_neg_deriv_distributionFun hp1 hp_top hΩs_bdd uStar
      measurableSet_Ioi subset_rfl).1
    refine h0.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    simp only [Ps, d, μu, show (2 : ℝ≥0∞).toReal = 2 by norm_num,
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_two, Real.rpow_one]
    rw [perimeter_congr_ae (ae_restrict_of_ae (ae_eq_set_lt_abs_of_nonneg hnn t)),
      deriv_distributionFun_schwarzSymmetrization_eq hp1 hp_top hΩ u ht]
  exact ⟨hPu, hPs⟩

private lemma ceft_p2_aemeasurable_Ps {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2)
    {A : Set ℝ} (hA_sub : A ⊆ Ioi 0) :
    let uStar := @W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
      volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u
    AEMeasurable (fun t ↦ (perimeter volume ⊤
      {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
        t < W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x}).toReal)
      (volume.restrict A) := by
  intro uStar
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hnn : 0 ≤ᵐ[volume.restrict (symmetrizedBallOpens volume Ω :
      Set (EuclideanSpace ℝ (Fin n)))]
      W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) := by
    have h := W1p0.schwarzSymmetrization_nonneg_ae hΩ (by norm_num) (by norm_num) u
    rwa [← coe_symmetrizedBallOpens volume Ω] at h
  have h0 := (aemeasurable_perimeter_setOf_lt_abs_Ioi uStar).mono_measure
    (Measure.restrict_mono hA_sub le_rfl)
  refine h0.ennreal_toReal.congr ?_
  filter_upwards with t
  exact congrArg ENNReal.toReal
    (perimeter_congr_ae (ae_restrict_of_ae (ae_eq_set_lt_abs_of_nonneg hnn t))).symm

private lemma ceft_p2_diff_sq_integrableOn_and_le {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2)
    {A : Set ℝ} (hA : MeasurableSet A) (hA_sub : A ⊆ Ioi 0) :
    let Ωs := symmetrizedBallOpens volume Ω
    let uStar := @W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
      volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u
    let μu := distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (W1p.value (u : W1p volume Ω 2))
    let Pu : ℝ → ℝ := fun t ↦ (perimeter volume ⊤
      {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) | t < |W1p.value (u : W1p volume Ω 2) x|}).toReal
    let Ps : ℝ → ℝ := fun t ↦ (perimeter volume ⊤
      {x ∈ (Ωs : Set (EuclideanSpace ℝ (Fin n))) |
        t < W1p.value (uStar : W1p volume Ωs 2) x}).toReal
    let d : ℝ → ℝ := fun t ↦ -deriv μu t
    IntegrableOn (fun t ↦ (Pu t - Ps t) ^ 2 / d t) A volume ∧
      (∫ t in A, (Pu t - Ps t) ^ 2 / d t ≤ ∫ t in A, (Pu t ^ 2 - Ps t ^ 2) / d t) := by
  intro Ωs uStar μu Pu Ps d
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hp1 : (1 : ℝ≥0∞) < 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  obtain ⟨hPu_int, hPs_int⟩ := ceft_p2_integrableOn_sq hΩ u
  have hsq_int : IntegrableOn (fun t ↦ (Pu t ^ 2 - Ps t ^ 2) / d t) A volume :=
    ((hPu_int.sub hPs_int).mono_set hA_sub).congr_fun (fun t _ ↦ (sub_div _ _ _).symm) hA
  have hle_ae : ∀ᵐ t ∂volume.restrict A,
      (Pu t - Ps t) ^ 2 / d t ≤ (Pu t ^ 2 - Ps t ^ 2) / d t := by
    filter_upwards [ae_restrict_mem hA,
      ae_restrict_of_ae_restrict_of_subset hA_sub
        (ae_perimeter_setOf_lt_abs_lt_top_Ioi hp_top hΩ u)] with t ht htop
    have hP_le : Ps t ≤ Pu t := ENNReal.toReal_mono htop.ne
      (perimeter_schwarzSymmetrization_le hp1 hp_top hΩ u (hA_sub ht).le)
    refine div_le_div_of_nonneg_right ?_ (neg_nonneg.2 (deriv_distributionFun_nonpos hΩ u t))
    nlinarith [ENNReal.toReal_nonneg (a := perimeter volume ⊤
      {x ∈ (Ωs : Set (EuclideanSpace ℝ (Fin n))) |
        t < W1p.value (uStar : W1p volume Ωs 2) x})]
  have hm_Pu := ((aemeasurable_perimeter_setOf_lt_abs_Ioi u).mono_measure
    (Measure.restrict_mono hA_sub le_rfl)).ennreal_toReal
  have hm_Ps := ceft_p2_aemeasurable_Ps hΩ u hA_sub
  have hm_d : Measurable d := measurable_deriv μu |>.neg
  have hmeas : AEStronglyMeasurable (fun t ↦ (Pu t - Ps t) ^ 2 / d t) (volume.restrict A) :=
    (((hm_Pu.sub hm_Ps).pow_const 2).div hm_d.aemeasurable).aestronglyMeasurable
  have hdiff_int : IntegrableOn (fun t ↦ (Pu t - Ps t) ^ 2 / d t) A volume := by
    refine Integrable.mono hsq_int hmeas ?_
    filter_upwards [hle_ae] with t ht
    have hnn_t : 0 ≤ (Pu t - Ps t) ^ 2 / d t :=
      div_nonneg (sq_nonneg _) (neg_nonneg.2 (deriv_distributionFun_nonpos hΩ u t))
    rw [Real.norm_of_nonneg hnn_t]
    exact ht.trans (le_abs_self _)
  exact ⟨hdiff_int, integral_mono_ae hdiff_int hsq_int hle_ae⟩

/-- **CEFT `p = 2` squared perimeter-deficit bound**: for any bounded open `Ω ⊆ ℝⁿ`,
`u ∈ W^{1,2}_0(Ω)`, and measurable `A ⊆ (0, ∞)`,
`∫_A (P({|u| > t})^2 - P({u* > t})^2) / (-μ_u'(t)) dt ≤ ∫_Ω ‖∇u‖^2 - ∫_{Ω*} ‖∇u*‖^2`. -/
theorem setIntegral_perimeter_sq_sub_schwarzSymmetrization_sq_div_le
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2)
    {A : Set ℝ} (hA : MeasurableSet A) (hA_sub : A ⊆ Ioi 0) :
    ∫ t in A,
        ((perimeter volume ⊤ {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
            t < |W1p.value (u : W1p volume Ω 2) x|}).toReal ^ 2 -
          (perimeter volume ⊤
            {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
              t < W1p.value (W1p0.schwarzSymmetrization hΩ (by norm_num : (1 : ℝ≥0∞) < 2)
                (by norm_num : (2 : ℝ≥0∞) ≠ ∞) u :
                W1p volume (symmetrizedBallOpens volume Ω) 2) x}).toReal ^ 2) /
          (-deriv (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
            (W1p.value (u : W1p volume Ω 2))) t) ≤
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖W1p.gradient (u : W1p volume Ω 2) x‖ ^ 2) -
        ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖W1p.gradient (W1p0.schwarzSymmetrization hΩ (by norm_num : (1 : ℝ≥0∞) < 2)
            (by norm_num : (2 : ℝ≥0∞) ≠ ∞) u :
            W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hp1 : (1 : ℝ≥0∞) < 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  let E := EuclideanSpace ℝ (Fin n)
  let Ωs := symmetrizedBallOpens volume Ω
  let uStar := W1p0.schwarzSymmetrization hΩ hp1 hp_top u
  let μu := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω 2))
  let Pu : ℝ → ℝ := fun t ↦
    (perimeter volume ⊤ {x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|}).toReal
  let Ps : ℝ → ℝ := fun t ↦
    (perimeter volume ⊤ {x ∈ (Ωs : Set E) | t < W1p.value (uStar : W1p volume Ωs 2) x}).toReal
  let Fu : ℝ → ℝ := fun t ↦ Pu t ^ 2 / (-deriv μu t)
  let Fs : ℝ → ℝ := fun t ↦ Ps t ^ 2 / (-deriv μu t)
  obtain ⟨hFu_int, hFs_int⟩ := ceft_p2_integrableOn_sq hΩ u
  have hFs_eq : ∫ t in Ioi (0 : ℝ), Fs t =
      ∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2 := by
    have h := setIntegral_norm_gradient_rpow_schwarzSymmetrization_eq_perimeter_div hp1 hp_top hΩ u
    simp only [show (2 : ℝ≥0∞).toReal = 2 by norm_num,
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_two, Real.rpow_one] at h
    dsimp only [Fs, Ps, μu, uStar, Ωs]
    rw [h]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [deriv_distributionFun_schwarzSymmetrization_eq hp1 hp_top hΩ u ht]
  have hFu_le : ∫ t in Ioi (0 : ℝ), Fu t ≤
      ∫ x in (Ω : Set E), ‖W1p.gradient (u : W1p volume Ω 2) x‖ ^ 2 := by
    have h0 := setIntegral_perimeter_rpow_div_neg_deriv_distributionFun_le hp1 hp_top hΩ u
      measurableSet_Ioi subset_rfl
    simp only [show (2 : ℝ≥0∞).toReal = 2 by norm_num,
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_two, Real.rpow_one] at h0
    have hmono : ∫ x in {x ∈ (Ω : Set E) | |W1p.value (u : W1p volume Ω 2) x| ∈ Ioi (0 : ℝ)},
          ‖W1p.gradient (u : W1p volume Ω 2) x‖ ^ 2 ≤
        ∫ x in (Ω : Set E), ‖W1p.gradient (u : W1p volume Ω 2) x‖ ^ 2 := by
      refine setIntegral_mono_set ?_ (.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall (sep_subset _ _))
      change Integrable (fun x ↦ ‖W1p.gradient (u : W1p volume Ω 2) x‖ ^ 2)
        (volume.restrict (Ω : Set E))
      simpa only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] using
        (Lp.memLp (W1p.gradient (u : W1p volume Ω 2))).integrable_norm_rpow
          (by norm_num : (2 : ℝ≥0∞) ≠ 0) hp_top
    exact h0.trans hmono
  have hdiff_nn : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ Fu t - Fs t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_perimeter_setOf_lt_abs_lt_top_Ioi hp_top hΩ u] with t ht htop
    have hP_le : Ps t ≤ Pu t := ENNReal.toReal_mono htop.ne
      (perimeter_schwarzSymmetrization_le hp1 hp_top hΩ u ht.le)
    refine sub_nonneg.2 (div_le_div_of_nonneg_right ?_
      (neg_nonneg.2 (deriv_distributionFun_nonpos hΩ u t)))
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hP_le 2
  have hA_le_Ioi : ∫ t in A, (Fu t - Fs t) ≤ ∫ t in Ioi (0 : ℝ), (Fu t - Fs t) :=
    setIntegral_mono_set (hFu_int.sub hFs_int) hdiff_nn (Eventually.of_forall hA_sub)
  calc ∫ t in A, (Pu t ^ 2 - Ps t ^ 2) / (-deriv μu t)
      = ∫ t in A, (Fu t - Fs t) :=
          setIntegral_congr_fun hA fun t _ ↦ by dsimp only [Fu, Fs]; ring
    _ ≤ ∫ t in Ioi (0 : ℝ), (Fu t - Fs t) := hA_le_Ioi
    _ = (∫ t in Ioi (0 : ℝ), Fu t) - ∫ t in Ioi (0 : ℝ), Fs t := integral_sub hFu_int hFs_int
    _ ≤ (∫ x in (Ω : Set E), ‖W1p.gradient (u : W1p volume Ω 2) x‖ ^ 2) -
          ∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2 := by linarith

/-- **CEFT `p = 2` perimeter-difference squared deficit bound**:
`∫_A (P({|u| > t}) - P({u* > t}))^2 / (-μ_u'(t)) dt ≤ ∫_Ω ‖∇u‖^2 - ∫_{Ω*} ‖∇u*‖^2`. -/
theorem setIntegral_perimeter_sub_schwarzSymmetrization_sq_div_le
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2)
    {A : Set ℝ} (hA : MeasurableSet A) (hA_sub : A ⊆ Ioi 0) :
    ∫ t in A,
        ((perimeter volume ⊤ {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
            t < |W1p.value (u : W1p volume Ω 2) x|}).toReal -
          (perimeter volume ⊤
            {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
              t < W1p.value (W1p0.schwarzSymmetrization hΩ (by norm_num : (1 : ℝ≥0∞) < 2)
                (by norm_num : (2 : ℝ≥0∞) ≠ ∞) u :
                W1p volume (symmetrizedBallOpens volume Ω) 2) x}).toReal) ^ 2 /
          (-deriv (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
            (W1p.value (u : W1p volume Ω 2))) t) ≤
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖W1p.gradient (u : W1p volume Ω 2) x‖ ^ 2) -
        ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖W1p.gradient (W1p0.schwarzSymmetrization hΩ (by norm_num : (1 : ℝ≥0∞) < 2)
            (by norm_num : (2 : ℝ≥0∞) ≠ ∞) u :
            W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2 :=
  (ceft_p2_diff_sq_integrableOn_and_le hΩ u hA hA_sub).2.trans
    (setIntegral_perimeter_sq_sub_schwarzSymmetrization_sq_div_le hΩ u hA hA_sub)

/-- **CEFT `p = 2` integrated shell perimeter-difference bound**: for `0 ≤ t₁ ≤ t₂` and
`u ∈ W^{1,2}_0(Ω)`,
`(∫_{t₁}^{t₂} (P({|u| > t}) - P({u* > t})) dt)^2 ≤ (μ_u(t₁) - μ_u(t₂)) * (∫ ‖∇u‖^2 - ∫ ‖∇u*‖^2)`.
-/
theorem sq_setIntegral_perimeter_sub_schwarzSymmetrization_Ioo_le
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    (∫ t in Ioo t₁ t₂,
        ((perimeter volume ⊤ {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
            t < |W1p.value (u : W1p volume Ω 2) x|}).toReal -
          (perimeter volume ⊤
            {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
              t < W1p.value (W1p0.schwarzSymmetrization hΩ (by norm_num : (1 : ℝ≥0∞) < 2)
                (by norm_num : (2 : ℝ≥0∞) ≠ ∞) u :
                W1p volume (symmetrizedBallOpens volume Ω) 2) x}).toReal)) ^ 2 ≤
      (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
          (W1p.value (u : W1p volume Ω 2)) t₁ -
        distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
          (W1p.value (u : W1p volume Ω 2)) t₂) *
        ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            ‖W1p.gradient (u : W1p volume Ω 2) x‖ ^ 2) -
          ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
            ‖W1p.gradient (W1p0.schwarzSymmetrization hΩ (by norm_num : (1 : ℝ≥0∞) < 2)
              (by norm_num : (2 : ℝ≥0∞) ≠ ∞) u :
              W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ωs := symmetrizedBallOpens volume Ω
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hp1 : (1 : ℝ≥0∞) < 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  let uStar := W1p0.schwarzSymmetrization hΩ hp1 hp_top u
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  let μu := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω 2))
  let Pu : ℝ → ℝ := fun t ↦
    (perimeter volume ⊤ {x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|}).toReal
  let Ps : ℝ → ℝ := fun t ↦
    (perimeter volume ⊤ {x ∈ (Ωs : Set E) | t < W1p.value (uStar : W1p volume Ωs 2) x}).toReal
  let d : ℝ → ℝ := fun t ↦ -deriv μu t
  let f : ℝ → ℝ := fun t ↦ (Pu t - Ps t) / Real.sqrt (d t)
  let g : ℝ → ℝ := fun t ↦ Real.sqrt (d t)
  have hsub_Ioi : Ioo t₁ t₂ ⊆ Ioi (0 : ℝ) := fun _ ht ↦ ht₁.trans_lt ht.1
  have hdiff_int := (ceft_p2_diff_sq_integrableOn_and_le hΩ u measurableSet_Ioo hsub_Ioi).1
  have hm_Pu : AEMeasurable Pu (volume.restrict (Ioo t₁ t₂)) :=
    ((aemeasurable_perimeter_setOf_lt_abs_Ioi u).mono_measure
      (Measure.restrict_mono hsub_Ioi le_rfl)).ennreal_toReal
  have hm_Ps : AEMeasurable Ps (volume.restrict (Ioo t₁ t₂)) :=
    ceft_p2_aemeasurable_Ps hΩ u hsub_Ioi
  have hm_d : Measurable d := measurable_deriv μu |>.neg
  have hf_mem : MemLp f 2 (volume.restrict (Ioo t₁ t₂)) := by
    refine (memLp_two_iff_integrable_sq
      ((hm_Pu.sub hm_Ps).div (hm_d.sqrt.aemeasurable)).aestronglyMeasurable).2 ?_
    refine hdiff_int.congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
    dsimp only [f]
    simp only [Pi.div_apply, Pi.sub_apply]
    rw [div_pow, Real.sq_sqrt (neg_nonneg.2 (deriv_distributionFun_nonpos hΩ u t))]
  have hg_mem : MemLp g 2 (volume.restrict (Ioo t₁ t₂)) := by
    refine (memLp_two_iff_integrable_sq hm_d.sqrt.aemeasurable.aestronglyMeasurable).2 ?_
    have hd_int := (integrable_neg_deriv_distributionFun hΩ u).integrableOn (s := Ioo t₁ t₂)
    refine hd_int.congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
    exact (Real.sq_sqrt (neg_nonneg.2 (deriv_distributionFun_nonpos hΩ u t))).symm
  have hprod : (fun t ↦ f t * g t) =ᵐ[volume.restrict (Ioo t₁ t₂)] (fun t ↦ Pu t - Ps t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset hsub_Ioi
        (ae_perimeter_setOf_lt_abs_lt_top_Ioi hp_top hΩ u),
      ae_restrict_of_ae_restrict_of_subset hsub_Ioi
        (ae_neg_deriv_distributionFun_pos_of_perimeter_pos hp1 hp_top hΩ u)]
      with t ht htop hd_imp
    have hd_nn : 0 ≤ d t := neg_nonneg.2 (deriv_distributionFun_nonpos hΩ u t)
    rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
    · have hPu0 : Pu t = 0 := by
        by_contra hne
        have hpos : 0 < Pu t := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
        exact (hd_imp hpos).ne' hd0.symm
      have hP_le : Ps t ≤ Pu t := ENNReal.toReal_mono htop.ne
        (perimeter_schwarzSymmetrization_le hp1 hp_top hΩ u (hsub_Ioi ht).le)
      have hPs0 : Ps t = 0 := le_antisymm (hP_le.trans_eq hPu0) ENNReal.toReal_nonneg
      simp [f, g, ← hd0, hPu0, hPs0]
    · dsimp only [f, g]
      rw [div_mul_cancel₀ _ (Real.sqrt_pos.2 hd_pos).ne']
  have hCS := sq_integral_mul_le_integral_sq_mul_integral_sq hf_mem hg_mem
  rw [integral_congr_ae hprod] at hCS
  have hA_bound : ∫ t in Ioo t₁ t₂, f t ^ 2 ≤
      (∫ x in (Ω : Set E), ‖W1p.gradient (u : W1p volume Ω 2) x‖ ^ 2) -
        ∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2 := by
    have hcon : ∫ t in Ioo t₁ t₂, f t ^ 2 = ∫ t in Ioo t₁ t₂, (Pu t - Ps t) ^ 2 / d t :=
      setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
        dsimp only [f]
        rw [div_pow, Real.sq_sqrt (neg_nonneg.2 (deriv_distributionFun_nonpos hΩ u t))]
    rw [hcon]
    exact setIntegral_perimeter_sub_schwarzSymmetrization_sq_div_le hΩ u measurableSet_Ioo hsub_Ioi
  have hB_bound : ∫ t in Ioo t₁ t₂, g t ^ 2 ≤ μu t₁ - μu t₂ := by
    have hcon : ∫ t in Ioo t₁ t₂, g t ^ 2 = ∫ t in Ioo t₁ t₂, d t :=
      setIntegral_congr_fun measurableSet_Ioo fun t _ ↦
        Real.sq_sqrt (neg_nonneg.2 (deriv_distributionFun_nonpos hΩ u t))
    rw [hcon]
    exact setIntegral_neg_deriv_distributionFun_le hΩ u ht₁₂
  have hf_nn : 0 ≤ ∫ t in Ioo t₁ t₂, f t ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  exact hCS.trans ((mul_le_mul hA_bound hB_bound (integral_nonneg fun _ ↦ sq_nonneg _)
    (hf_nn.trans hA_bound)).trans_eq (mul_comm _ _))

end PolyaSzegoEqualityAndDeficitBridge

/-! ### 3. Non-Vacuity Witness -/

section Witness

private lemma coarea_schwarzSymmetrization_eq_canonical
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {hΩ₁ hΩ₂ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))}
    {f₁ f₂ : Fact ((1 : ℝ≥0∞) ≤ 2)} {p₁ p₂ : (1 : ℝ≥0∞) < 2} {q₁ q₂ : (2 : ℝ≥0∞) ≠ ∞}
    (u : W1p0 volume Ω 2)
    (uStar : W1p0 volume (symmetrizedBallOpens volume Ω) 2)
    (huStar : uStar = @W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin 2)) _ _ _ _ _
      volume _ Ω 2 f₂ hΩ₂ p₂ q₂ u) :
    @W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin 2)) _ _ _ _ _
      volume _ Ω 2 f₁ hΩ₁ p₁ q₁ u = uStar := by
  rw [Subsingleton.elim hΩ₁ hΩ₂, Subsingleton.elim f₁ f₂, Subsingleton.elim p₁ p₂,
    Subsingleton.elim q₁ q₂, huStar]

private lemma coarea_distribution_witness_of_ball
    (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (u : W1p0 volume Ω 2)
    (hΩ_ball : (Ω : Set (EuclideanSpace ℝ (Fin 2))) = ball 0 1)
    (hΩs_eq : symmetrizedBallOpens volume Ω = Ω)
    (hdef : polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) = 0)
    (hgrad_eq : W1p.gradient ((@W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin 2)) _ _ _ _ _
        volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u) :
        W1p volume (symmetrizedBallOpens volume Ω) 2)
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)]
      W1p.gradient (u : W1p volume Ω 2))
    (hgt : W1p.gradient (u : W1p volume Ω 2) =ᵐ[volume.restrict (ball 0 1)]
      fun x : EuclideanSpace ℝ (Fin 2) ↦ -(1 / 2 : ℝ) • x) :
    polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) = 0 ∧
    (∀ t : ℝ, 0 ≤ t →
      distributionFun (volume.restrict (symmetrizedBallOpens volume Ω :
          Set (EuclideanSpace ℝ (Fin 2))))
        (W1p.value ((@W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin 2)) _ _ _ _ _
          volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u) :
          W1p volume (symmetrizedBallOpens volume Ω) 2)) t =
      distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))
        (W1p.value (u : W1p volume Ω 2)) t) ∧
    ContinuousOn (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))
      (W1p.value (u : W1p volume Ω 2))) (Ioo 0 (1 / 4)) ∧
    (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      perimeter volume ⊤ {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) |
          t < |W1p.value (u : W1p volume Ω 2) x|} =
        perimeter volume ⊤
          {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin 2))) |
            t < W1p.value ((@W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin 2)) _ _ _ _ _
              volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u) :
              W1p volume (symmetrizedBallOpens volume Ω) 2) x}) ∧
    (∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin 2))),
        ‖W1p.gradient ((@W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin 2)) _ _ _ _ _
          volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u) :
          W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ (2 : ℝ) =
      ∫ t in Ioi (0 : ℝ),
        (perimeter volume ⊤
          {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin 2))) |
            t < W1p.value ((@W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin 2)) _ _ _ _ _
              volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u) :
              W1p volume (symmetrizedBallOpens volume Ω) 2) x}).toReal ^ 2 /
        (-deriv (distributionFun (volume.restrict (symmetrizedBallOpens volume Ω :
            Set (EuclideanSpace ℝ (Fin 2))))
          (W1p.value ((@W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin 2)) _ _ _ _ _
            volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u) :
            W1p volume (symmetrizedBallOpens volume Ω) 2))) t)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hp1 : (1 : ℝ≥0∞) < 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  let uStar := @W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin 2)) _ _ _ _ _
    volume _ Ω 2 this hΩ hp1 hp_top u
  have hΩs_ball : (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin 2))) = ball 0 1 := by
    rw [hΩs_eq, hΩ_ball]
  have heq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        ‖W1p.gradient (u : W1p volume Ω 2) x‖ ^ (2 : ℝ≥0∞).toReal =
      ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin 2))),
        ‖W1p.gradient (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^
          (2 : ℝ≥0∞).toReal := by
    rw [setIntegral_congr_set (by rw [hΩ_ball] :
        (Ω : Set (EuclideanSpace ℝ (Fin 2))) =ᵐ[volume] ball 0 1),
      setIntegral_congr_set (by rw [hΩs_ball] :
        (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin 2))) =ᵐ[volume] ball 0 1)]
    refine setIntegral_congr_ae isOpen_ball.measurableSet ?_
    filter_upwards [(ae_restrict_iff' isOpen_ball.measurableSet).1 hgrad_eq] with x hx hxB
    exact congrArg (‖·‖ ^ (2 : ℝ≥0∞).toReal) (hx hxB).symm
  have hflat : volume {x ∈ (symmetrizedBallOpens volume Ω :
      Set (EuclideanSpace ℝ (Fin 2))) |
      W1p.gradient (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x = 0 ∧
      0 < W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x ∧
      W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x < 1 / 4} = 0 := by
    have hgrad_ball := (ae_restrict_iff' measurableSet_ball).1 (hgrad_eq.trans hgt)
    have hsub : {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin 2))) |
        W1p.gradient (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x = 0 ∧
        0 < W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x ∧
        W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x < 1 / 4} ≤ᵐ[volume]
        ({0} : Set (EuclideanSpace ℝ (Fin 2))) := by
      filter_upwards [hgrad_ball] with x hxg hmem
      have hxs : -(1 / 2 : ℝ) • x = 0 := (hxg (hΩs_ball ▸ hmem.1)).symm.trans hmem.2.1
      exact mem_singleton_iff.2 ((smul_eq_zero.1 hxs).resolve_left (by norm_num))
    exact le_antisymm ((measure_mono_ae hsub).trans_eq (measure_singleton 0)) zero_le
  have hcont := continuousOn_distributionFun_Ioo_of_schwarzSymmetrization_flat_null
    hp1 hp_top hΩ u (1 / 4) hflat
  have haeP := ae_perimeter_eq_perimeter_schwarzSymmetrization_of_polyaSzego_eq
    hp1 hp_top hΩ u heq
  have hcoarea := setIntegral_norm_gradient_rpow_schwarzSymmetrization_eq_perimeter_div
    hp1 hp_top hΩ u
  have hcoarea2 : ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin 2))),
        ‖W1p.gradient (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ (2 : ℝ) =
      ∫ t in Ioi (0 : ℝ),
        (perimeter volume ⊤
          {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin 2))) |
            t < W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x}).toReal ^ 2 /
        (-deriv (distributionFun (volume.restrict (symmetrizedBallOpens volume Ω :
            Set (EuclideanSpace ℝ (Fin 2))))
          (W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2))) t) := by
    have hp2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    refine (hp2 ▸ hcoarea).trans (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_)
    congr 1
    · rw [Real.rpow_two]
    · rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  exact ⟨hdef, fun _ ht ↦ distributionFun_schwarzSymmetrization_eq_of_nonneg hp1 hp_top hΩ u ht,
    hcont, haeP, hcoarea2⟩

/-- **Non-vacuity witness for coarea-distribution bridge**: the planar unit-disk torsion stress
function `u ∈ W^{1,2}_0(B(0, 1))` attains Pólya–Szegő equality (`polyaSzegoDeficit = 0`), satisfies
`μ_{u*} = μ_u` on `[0, ∞)`, has continuous `μ_u` on `(0, 1 / 4)`, achieves a.e. superlevel perimeter
equality `P({|u| > t}) = P({u* > t})`, and obeys the exact coarea energy identity. -/
theorem exists_coarea_distribution_witness :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := PDE.ballOpen 0 1
    let hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) := PDE.isBounded_ballOpen 0 1
    let u : W1p0 volume Ω 2 := PDE.torsionStressFunction hΩ
    let uStar := @W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin 2)) _ _ _ _ _
      volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u
    polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) = 0 ∧
    (∀ t : ℝ, 0 ≤ t →
      distributionFun (volume.restrict (symmetrizedBallOpens volume Ω :
          Set (EuclideanSpace ℝ (Fin 2))))
        (W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2)) t =
      distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))
        (W1p.value (u : W1p volume Ω 2)) t) ∧
    ContinuousOn (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))
      (W1p.value (u : W1p volume Ω 2))) (Ioo 0 (1 / 4)) ∧
    (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      perimeter volume ⊤ {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) |
          t < |W1p.value (u : W1p volume Ω 2) x|} =
        perimeter volume ⊤
          {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin 2))) |
            t < W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x}) ∧
    (∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin 2))),
        ‖W1p.gradient (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ (2 : ℝ) =
      ∫ t in Ioi (0 : ℝ),
        (perimeter volume ⊤
          {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin 2))) |
            t < W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x}).toReal ^ 2 /
        (-deriv (distributionFun (volume.restrict (symmetrizedBallOpens volume Ω :
            Set (EuclideanSpace ℝ (Fin 2))))
          (W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2))) t)) := by
  intro Ω hΩ u uStar
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let f : ℝ → ℝ := fun r ↦ (1 - r ^ 2) / 4
  have hf_cont : ContinuousOn f (Icc 0 1) :=
    ((continuous_const.sub (continuous_pow 2)).div_const 4).continuousOn
  have hf_nn : ∀ r ∈ Icc 0 1, 0 ≤ f r := fun r hr ↦ by
    dsimp only [f]
    have : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
    linarith
  have hf_anti : AntitoneOn f (Icc 0 1) := fun r₁ hr₁ r₂ hr₂ hle ↦ by
    dsimp only [f]; nlinarith [hr₁.1, hr₂.1]
  have hu_val : W1p.value (u : W1p volume Ω 2)
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)] fun x ↦ f ‖x‖ := by
    filter_upwards [PDE.value_torsionStressFunction_ball_ae (d := 2)
      (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one] with x hx
    dsimp only [f]; rw [hx, sub_zero, one_pow]; norm_num
  have hgt : W1p.gradient (u : W1p volume Ω 2) =ᵐ[volume.restrict (ball 0 1)]
      fun x : EuclideanSpace ℝ (Fin 2) ↦ -(1 / 2 : ℝ) • x := by
    simpa [sub_zero] using PDE.gradient_torsionStressFunction_ball_ae (d := 2)
      (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one
  have hgrad_eq := (schwarzSymmetrization_ballOpen_of_radial_antitone
    (by decide : 0 < 2) (by norm_num : (1 : ℝ≥0∞) < 2) (by decide : (2 : ℝ≥0∞) ≠ ∞)
    u hf_cont hf_nn hf_anti hu_val).2
  have hdef : polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) = 0 :=
    torsionStress_unitDisk_polyaSzego.2.2.2.1
  dsimp only [uStar]
  refine coarea_distribution_witness_of_ball Ω hΩ u (PDE.coe_ballOpen 0 1)
    (symmetrizedBallOpens_ballOpen_zero 1) hdef ?_ hgt
  convert hgrad_eq using 2

end Witness

end TauCeti

end
