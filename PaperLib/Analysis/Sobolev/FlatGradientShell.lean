/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.AsymmetryBounds

import Mathlib.Analysis.Calculus.Monotone
import TauCeti.Analysis.BoundedVariation.Ball
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.MutuallySingular
import PaperLib.Analysis.SobolevSymmetrization.RadialPLaplacian

/-!
# Flat-Gradient Pushforward and Radial Shell Truncation Bounds

This module establishes the Stieltjes singular-part and flat-slope distribution-derivative
pushforward bounds together with the radial shell truncation and bad-set measure estimate in
dimension `n ≥ 2` for `u ∈ W^{1,2}_0(Ω)` on a bounded open set `Ω ⊆ ℝⁿ` (`\label{lem:fgs-shell}`):

* Stieltjes singular-part bound `M_st^sing((0, t_max)) ≤ m₀ M_{u*}^norm(0)` and flat-slope
  distribution-derivative bound `∫_{F_δ} (-μ'(t)) dt ≤ m₀ M_{u*}^norm(δ)`.
* Radial shell truncation and bad-set measure estimate `exists_radial_shell_truncation` on
  `(R₁, R₀)`.

## Main results

* `PaperLib.Analysis.Sobolev.stieltjes_singularPart_and_flat_slope_le`
* `PaperLib.Analysis.Sobolev.exists_radial_shell_truncation`
-/

public section

noncomputable section

namespace PaperLib.Analysis.Sobolev

open Bornology Filter MeasureTheory Metric Module PaperLib.Analysis.SobolevSymmetrization
  PaperLib.Geometry.MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Pointwise

/-! ### Flat-Gradient Pushforward and Radial Shell Truncation (`\label{lem:fgs-shell}`) -/

private lemma schwarzSymm_eq_canonical {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ₂ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {f₂ : Fact ((1 : ℝ≥0∞) ≤ 2)} {p₂ : (1 : ℝ≥0∞) < 2} {q₂ : (2 : ℝ≥0∞) ≠ ∞}
    (u : W1p0 volume Ω 2) (uStar : W1p0 volume (symmetrizedBallOpens volume Ω) 2)
    (huStar : uStar = @W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
      volume _ Ω 2 f₂ hΩ₂ p₂ q₂ u) :
    ∀ (hΩ₁ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (f₁ : Fact ((1 : ℝ≥0∞) ≤ 2)) (p₁ : (1 : ℝ≥0∞) < 2) (q₁ : (2 : ℝ≥0∞) ≠ ∞),
      @W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
        volume _ Ω 2 f₁ hΩ₁ p₁ q₁ u = uStar := by
  intro hΩ₁ f₁ p₁ q₁
  rw [Subsingleton.elim hΩ₁ hΩ₂, Subsingleton.elim f₁ f₂, Subsingleton.elim p₁ p₂,
    Subsingleton.elim q₁ q₂, huStar]

private lemma distributionFun_zero_eq_support {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p0 volume Ω p) :
    distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (W1p.value (u : W1p volume Ω p)) 0 =
      volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        W1p.value (u : W1p volume Ω p) x ≠ 0} := by
  rw [distributionFun_restrict_eq]
  congr 1; ext x
  simp only [mem_sep_iff, abs_pos]

private lemma exists_measurable_ae_w1p0 {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u : W1p0 volume Ω 2) :
    ∃ v_mk : EuclideanSpace ℝ (Fin n) → ℝ, Measurable v_mk ∧
      W1p.value (u : W1p volume Ω 2)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] v_mk := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hm : AEMeasurable (W1p.value (u : W1p volume Ω 2))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (Lp.aestronglyMeasurable _).aemeasurable
  exact ⟨hm.mk _, hm.measurable_mk, hm.ae_eq_mk⟩

private lemma ae_imp_of_ae_restrict {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {f g : α → β} (h : f =ᵐ[μ.restrict s] g) (hs : MeasurableSet s) :
    ∀ᵐ x ∂μ, x ∈ s → f x = g x :=
  (ae_restrict_iff' hs).1 h

private lemma radial_pushforward_le_volume {a R : ℝ} (ha : 0 < a)
    {v g' : ℝ → ℝ} (hv_meas : Measurable v) (hg'_meas : Measurable g')
    (hv_cont : ContinuousOn v (Ioi 0))
    (hg'_Ioo : IntegrableOn g' (Ioo a R) volume)
    (hftc : ∀ s ∈ Icc a R, ∀ t ∈ Icc a R, ∫ r in s..t, g' r = v t - v s)
    (hderiv_ae : ∀ᵐ r ∂volume.restrict (Ioo a R), HasDerivAt v (g' r) r ∧ g' r ≤ 0) :
    ((volume.restrict (Ioo a R)).withDensity
      (fun r ↦ ENNReal.ofReal (max (-g' r) 0))).map v ≤ volume := by
  let ρ : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (max (-g' r) 0)
  let μ₀ : Measure ℝ := (volume.restrict (Ioo a R)).withDensity ρ
  have hμ₀_fin : IsFiniteMeasure μ₀ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    refine lt_of_le_of_lt ?_ hg'_Ioo.2
    refine setLIntegral_mono' measurableSet_Ioo fun r _ ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (max_le (neg_le_abs _) (abs_nonneg _))
  refine measure_le_volume_of_Ioc_le fun α β _ ↦ ?_
  rw [Measure.map_apply hv_meas measurableSet_Ioc]
  let S : Set ℝ := Ioo a R ∩ v ⁻¹' Ioc α β
  have hμ₀_S : μ₀ (v ⁻¹' Ioc α β) = ∫⁻ r in S, ρ r := by
    rw [withDensity_apply _ (hv_meas measurableSet_Ioc),
      Measure.restrict_restrict (hv_meas measurableSet_Ioc), inter_comm]
  rw [hμ₀_S]
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · simp [hS_empty]
  have hS_sub : S ⊆ Icc a R := inter_subset_left.trans Ioo_subset_Icc_self
  let c := sInf S
  let d := sSup S
  have hc_mem : c ∈ Icc a R := ⟨le_csInf hS_ne fun r hr ↦ (hS_sub hr).1,
    (csInf_le ⟨a, fun _ hr ↦ (hS_sub hr).1⟩ hS_ne.some_mem).trans (hS_sub hS_ne.some_mem).2⟩
  have hd_mem : d ∈ Icc a R := ⟨(hS_sub hS_ne.some_mem).1.trans
    (le_csSup ⟨R, fun _ hr ↦ (hS_sub hr).2⟩ hS_ne.some_mem),
    csSup_le hS_ne fun r hr ↦ (hS_sub hr).2⟩
  have hcd : c ≤ d := (csInf_le ⟨a, fun _ hr ↦ (hS_sub hr).1⟩ hS_ne.some_mem).trans
    (le_csSup ⟨R, fun _ hr ↦ (hS_sub hr).2⟩ hS_ne.some_mem)
  have hS_Icc : S ⊆ Icc c d := fun r hr ↦
    ⟨csInf_le ⟨a, fun _ h ↦ (hS_sub h).1⟩ hr, le_csSup ⟨R, fun _ h ↦ (hS_sub h).2⟩ hr⟩
  have hvc_le : v c ≤ β := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.1
      (hv_cont c (ha.trans_le hc_mem.1)) ε hε
    obtain ⟨r, hrS, hrc⟩ := Real.lt_sInf_add_pos hS_ne hδ_pos
    have hcr : c ≤ r := csInf_le ⟨a, fun _ h ↦ (hS_sub h).1⟩ hrS
    have hdist : dist r c < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hcr)]; linarith
    have hvr := hδ (ha.trans hrS.1.1) hdist
    rw [Real.dist_eq] at hvr
    linarith [(abs_lt.1 hvr).1, hrS.2.2]
  have hα_le_vd : α ≤ v d := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.1
      (hv_cont d (ha.trans_le hd_mem.1)) ε hε
    obtain ⟨r, hrS, hdr⟩ := exists_lt_of_lt_csSup hS_ne (sub_lt_self d hδ_pos)
    have hrd : r ≤ d := le_csSup ⟨R, fun _ h ↦ (hS_sub h).2⟩ hrS
    have hdist : dist r d < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hrd)]; linarith
    have hvd := hδ (ha.trans hrS.1.1) hdist
    rw [Real.dist_eq] at hvd
    linarith [(abs_lt.1 hvd).2, hrS.2.1]
  have hg'_Ioc : IntegrableOn g' (Ioc c d) volume :=
    (hg'_Ioo.mono_set (Ioo_subset_Ioo hc_mem.1 hd_mem.2)).congr_set_ae Ioo_ae_eq_Ioc.symm
  have hg'_max_int : IntegrableOn (fun r ↦ max (-g' r) 0) (Ioc c d) volume :=
    hg'_Ioc.norm.mono' (hg'_meas.neg.max measurable_const).aestronglyMeasurable
      (.of_forall fun r ↦ by
        rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
        exact max_le (neg_le_abs _) (abs_nonneg _))
  have hint_cd : ∫ r in Ioc c d, max (-g' r) 0 ≤ β - α := by
    have hneg_ae : (fun r ↦ max (-g' r) 0) =ᵐ[volume.restrict (Ioc c d)] (fun r ↦ -g' r) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo hc_mem.1 hd_mem.2) hderiv_ae] with r hr
      exact max_eq_left (neg_nonneg.2 hr.2)
    rw [integral_congr_ae hneg_ae, ← intervalIntegral.integral_of_le hcd,
      intervalIntegral.integral_neg, hftc c hc_mem d hd_mem, neg_sub]
    linarith
  calc ∫⁻ r in S, ρ r
      ≤ ∫⁻ r in Icc c d, ρ r := lintegral_mono_set hS_Icc
    _ = ∫⁻ r in Ioc c d, ρ r := setLIntegral_congr Ioc_ae_eq_Icc.symm
    _ = ENNReal.ofReal (∫ r in Ioc c d, max (-g' r) 0) :=
        (ofReal_integral_eq_lintegral_ofReal hg'_max_int
          (.of_forall fun _ ↦ le_max_right _ _)).symm
    _ ≤ ENNReal.ofReal (β - α) := ENNReal.ofReal_le_ofReal hint_cd
    _ = volume (Ioc α β) := Real.volume_Ioc.symm

private lemma radial_deriv_zero_ae_on_null {a R : ℝ} (ha : 0 < a)
    {v g' : ℝ → ℝ} (hv_meas : Measurable v) (hg'_meas : Measurable g')
    (hv_cont : ContinuousOn v (Ioi 0))
    (hg'_Ioo : IntegrableOn g' (Ioo a R) volume)
    (hftc : ∀ s ∈ Icc a R, ∀ t ∈ Icc a R, ∫ r in s..t, g' r = v t - v s)
    (hderiv_ae : ∀ᵐ r ∂volume.restrict (Ioo a R), HasDerivAt v (g' r) r ∧ g' r ≤ 0)
    {A : Set ℝ} (hA_meas : MeasurableSet A) (hA_zero : volume A = 0) :
    ∀ᵐ r ∂volume.restrict (Ioo a R), v r ∈ A → g' r = 0 := by
  let ρ : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (max (-g' r) 0)
  have hρ_meas : Measurable ρ := ENNReal.measurable_ofReal.comp (hg'_meas.neg.max measurable_const)
  have hσ_le := radial_pushforward_le_volume ha hv_meas hg'_meas hv_cont hg'_Ioo hftc hderiv_ae
  have hA_null : ((volume.restrict (Ioo a R)).withDensity ρ) (v ⁻¹' A) = 0 := by
    have h := hσ_le A
    rw [hA_zero, nonpos_iff_eq_zero, Measure.map_apply hv_meas hA_meas] at h
    exact h
  rw [withDensity_apply _ (hv_meas hA_meas),
    setLIntegral_eq_zero_iff' (hv_meas hA_meas) hρ_meas.aemeasurable] at hA_null
  filter_upwards [hA_null, hderiv_ae] with r hr ⟨_, hg_np⟩ hvA
  have hρ0 := hr hvA
  dsimp only [ρ] at hρ0
  rw [ENNReal.ofReal_eq_zero] at hρ0
  linarith [le_max_left (-g' r) 0]

private lemma ae_Ioo_of_div_nat {R : ℝ} {P : ℝ → Prop}
    (h : ∀ k : ℕ, ∀ᵐ r ∂volume.restrict (Ioo (R / ((k : ℝ) + 2)) R), P r) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R), P r := by
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
  have hsub : {r : ℝ | ¬ P r} ∩ Ioo 0 R ⊆
      ⋃ k : ℕ, {r : ℝ | ¬ P r} ∩ Ioo (R / ((k : ℝ) + 2)) R := by
    rintro r ⟨hrP, hr0, hrR⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (R / r)
    refine mem_iUnion.2 ⟨k, hrP, ?_, hrR⟩
    rw [div_lt_iff₀ hr0] at hk
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [hr0]
  refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
  have hk := h k
  rwa [ae_iff, Measure.restrict_apply' measurableSet_Ioo] at hk

private lemma ae_hasDerivAt_radial_Ioo {R_Ω : ℝ} (hRΩ_pos : 0 < R_Ω) {v g' : ℝ → ℝ}
    (hg'_prop : ∀ a : ℝ, 0 < a → a < R_Ω →
      IntegrableOn g' (Ioo a (R_Ω + 1)) volume ∧
      (∀ s ∈ Icc a R_Ω, ∀ t ∈ Icc a R_Ω, ∫ r in s..t, g' r = v t - v s) ∧
      ∀ᵐ r ∂volume.restrict (Ioo a R_Ω), HasDerivAt v (g' r) r ∧ g' r ≤ 0) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R_Ω), HasDerivAt v (g' r) r ∧ g' r ≤ 0 :=
  ae_Ioo_of_div_nat fun k ↦ (hg'_prop _ (div_pos hRΩ_pos (by positivity))
    (div_lt_self hRΩ_pos (by linarith))).2.2

private lemma deriv_comp_radial_eq_ball_perimeter {n : ℕ} (hn1 : 1 ≤ n)
    {R_Ω r P_val : ℝ} (hr : r ∈ Ioo 0 R_Ω)
    {μu v g' : ℝ → ℝ}
    (hdv : HasDerivAt v (g' r) r) (hg_neg : g' r < 0) (hvr_pos : 0 < v r)
    (hdμ : HasDerivAt μu (deriv μu (v r)) (v r))
    (hP_vr : P_val = (n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) * r ^ (n - 1))
    (hμ_vr : μu (v r) = volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r))
    (hμ_le_vol : ∀ z ∈ Ioo r R_Ω,
      μu (v z) ≤ volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) z))
    (hμ_ge_vol_tz : ∀ᶠ z in 𝓝[>] r,
      0 < v z - (z - r) ^ 2 →
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) z) ≤ μu (v z - (z - r) ^ 2)) :
    P_val / (-deriv μu (v r)) = -g' r := by
  let E := EuclideanSpace ℝ (Fin n)
  let ωₙ := volume.real (ball (0 : E) 1)
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hω_pos : 0 < ωₙ := ENNReal.toReal_pos
    (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  have hvol_deriv : HasDerivAt (fun s : ℝ ↦ volume.real (ball (0 : E) s))
      ((n : ℝ) * ωₙ * r ^ (n - 1)) r := by
    have hhd : HasDerivAt (fun s : ℝ ↦ s ^ n * ωₙ) ((n : ℝ) * r ^ (n - 1) * ωₙ) r :=
      (hasDerivAt_pow n r).mul_const _
    have hcongr : (fun s : ℝ ↦ s ^ n * ωₙ) =ᶠ[𝓝 r]
        fun s : ℝ ↦ volume.real (ball (0 : E) s) := by
      filter_upwards [Ioi_mem_nhds hr.1] with s (hs : 0 < s)
      exact (measureReal_ball_eq_pow_mul hn1 (0 : E) hs.le).symm
    exact (hhd.congr_of_eventuallyEq hcongr.symm).congr_deriv (by ring)
  have hderiv_le : deriv μu (v r) * g' r ≤ (n : ℝ) * ωₙ * r ^ (n - 1) := by
    have hcomp : HasDerivAt (fun z ↦ μu (v z)) (deriv μu (v r) * g' r) r := hdμ.comp r hdv
    have hslope_le : ∀ᶠ z in 𝓝[>] r,
        slope (fun z ↦ μu (v z)) r z ≤ slope (fun s ↦ volume.real (ball (0 : E) s)) r z := by
      filter_upwards [Ioo_mem_nhdsGT hr.2] with z hz
      rw [slope_def_field, slope_def_field]
      exact div_le_div_of_nonneg_right (sub_le_sub (hμ_le_vol z hz) hμ_vr.ge)
        (sub_nonneg.2 hz.1.le)
    exact le_of_tendsto_of_tendsto
      (hcomp.tendsto_slope.mono_left (nhdsGT_le_nhdsNE r))
      (hvol_deriv.tendsto_slope.mono_left (nhdsGT_le_nhdsNE r)) hslope_le
  have hderiv_ge : (n : ℝ) * ωₙ * r ^ (n - 1) ≤ deriv μu (v r) * g' r := by
    let tz : ℝ → ℝ := fun z ↦ v z - (z - r) ^ 2
    have hdt : HasDerivAt tz (g' r) r := by
      have hsq : HasDerivAt (fun z : ℝ ↦ (z - r) ^ 2) ((2 : ℝ) * (r - r) ^ 1 * 1) r :=
        ((hasDerivAt_id r).sub_const r).pow 2
      rw [sub_self, pow_one, mul_zero, mul_one] at hsq
      simpa only [tz, sub_zero] using hdv.fun_sub hsq
    have hcomp : HasDerivAt (fun z ↦ μu (tz z)) (deriv μu (v r) * g' r) r := by
      have hμd : HasDerivAt μu (deriv μu (v r)) (tz r) := by
        simpa only [tz, sub_self, sq, mul_zero, sub_zero] using hdμ
      exact hμd.comp r hdt
    have ht_pos : ∀ᶠ z in 𝓝 r, 0 < tz z := by
      refine hdt.continuousAt.eventually (Ioi_mem_nhds ?_)
      simpa only [tz, sub_self, sq, mul_zero, sub_zero] using hvr_pos
    have hslope_ge : ∀ᶠ z in 𝓝[>] r,
        slope (fun s ↦ volume.real (ball (0 : E) s)) r z ≤ slope (fun z ↦ μu (tz z)) r z := by
      filter_upwards [Ioo_mem_nhdsGT hr.2, ht_pos.filter_mono nhdsWithin_le_nhds,
        hμ_ge_vol_tz] with z hz htz hge
      rw [slope_def_field, slope_def_field]
      simpa [tz] using div_le_div_of_nonneg_right (sub_le_sub (hge htz) hμ_vr.le)
        (sub_nonneg.2 hz.1.le)
    exact le_of_tendsto_of_tendsto
      (hvol_deriv.tendsto_slope.mono_left (nhdsGT_le_nhdsNE r))
      (hcomp.tendsto_slope.mono_left (nhdsGT_le_nhdsNE r)) hslope_ge
  have hderiv_eq : -deriv μu (v r) * (-g' r) = (n : ℝ) * ωₙ * r ^ (n - 1) := by
    linarith [le_antisymm hderiv_le hderiv_ge]
  have hng_pos : 0 < -g' r := neg_pos.2 hg_neg
  have hr_pow_pos : 0 < (n : ℝ) * ωₙ * r ^ (n - 1) :=
    mul_pos (mul_pos hn_pos hω_pos) (pow_pos hr.1 _)
  dsimp only [ωₙ] at hderiv_eq hr_pow_pos
  rw [hP_vr, eq_div_of_mul_eq hng_pos.ne' hderiv_eq, div_div_cancel₀ hr_pow_pos.ne']

private lemma strict_anti_left_of_neg_deriv {v : ℝ → ℝ} (hv_anti : AntitoneOn v (Ioi 0))
    {r g_r : ℝ} (hr_pos : 0 < r) (hdv : HasDerivAt v g_r r) (hg_neg : g_r < 0) :
    ∀ y ∈ Ioo 0 r, v r < v y := fun y hy ↦ by
  refine lt_of_le_of_ne (hv_anti hy.1 hr_pos hy.2.le) fun heq ↦ hg_neg.ne ?_
  have hslope : ∀ᶠ z in 𝓝[<] r, slope v r z = 0 := by
    filter_upwards [Ioo_mem_nhdsLT hy.2] with z hz
    have hvz : v z = v r := le_antisymm
      ((hv_anti hy.1 (hy.1.trans hz.1) hz.1.le).trans_eq heq.symm)
      (hv_anti (hy.1.trans hz.1) hr_pos hz.2.le)
    rw [slope_def_field, hvz, sub_self, zero_div]
  exact tendsto_nhds_unique (hdv.tendsto_slope.mono_left (nhdsLT_le_nhdsNE r))
    (tendsto_const_nhds.congr' (hslope.mono fun _ h ↦ h.symm))

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma radial_perimeter_and_slope_ae {n : ℕ} (hn : 2 ≤ n) {Ω : Opens (Euc n)}
    (hΩ : IsBounded (Ω : Set (Euc n))) (u : W1p0 volume Ω 2)
    (uStar : W1p0 volume (symmetrizedBallOpens volume Ω) 2)
    (huStar_eq : ∀ (hΩ₁ : IsBounded (Ω : Set (Euc n))) (f₁ : Fact ((1 : ℝ≥0∞) ≤ 2))
      (p₁ : (1 : ℝ≥0∞) < 2) (q₁ : (2 : ℝ≥0∞) ≠ ∞),
      @W1p0.schwarzSymmetrization (Euc n) _ _ _ _ _ volume _ Ω 2 f₁ hΩ₁ p₁ q₁ u = uStar)
    {R_Ω : ℝ} (hRΩ_pos : 0 < R_Ω)
    (hΩs_ball : (symmetrizedBallOpens volume Ω : Set (Euc n)) = ball 0 R_Ω)
    {v g' : ℝ → ℝ} (hv_m : Measurable v) (hg'_m : Measurable g')
    (hv_cont : ContinuousOn v (Ioi 0)) (hv_anti : AntitoneOn v (Ioi 0)) (hv_nn : ∀ r, 0 ≤ v r)
    (huStar_v : ⇑(W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2))
      =ᵐ[volume.restrict (ball (0 : Euc n) R_Ω)] (fun x ↦ v ‖x‖))
    (hg'_prop : ∀ a : ℝ, 0 < a → a < R_Ω →
      IntegrableOn g' (Ioo a (R_Ω + 1)) volume ∧
      (∀ s ∈ Icc a R_Ω, ∀ t ∈ Icc a R_Ω, ∫ r in s..t, g' r = v t - v s) ∧
      ∀ᵐ r ∂volume.restrict (Ioo a R_Ω), HasDerivAt v (g' r) r ∧ g' r ≤ 0) :
    let Ωs := symmetrizedBallOpens volume Ω
    let ωₙ := volume.real (ball (0 : Euc n) 1)
    let μu := distributionFun (volume.restrict (Ω : Set (Euc n))) (W1p.value (u : W1p volume Ω 2))
    let Ps : ℝ → ℝ := fun t ↦
      (perimeter volume ⊤
        {x ∈ (Ωs : Set (Euc n)) | t < W1p.value (uStar : W1p volume Ωs 2) x}).toReal
    ∀ᵐ r ∂volume.restrict (Ioo 0 R_Ω),
      0 < v r → g' r < 0 →
        Ps (v r) = (n : ℝ) * ωₙ * r ^ (n - 1) ∧ Ps (v r) / (-deriv μu (v r)) = -g' r := by
  intro Ωs ωₙ μu Ps; let E := Euc n
  have hp1 : (1 : ℝ≥0∞) < 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have : Nontrivial E := Module.finrank_pos_iff.1 (by rw [finrank_euclideanSpace_fin]; exact hn0)
  have hΩs_bdd : IsBounded (Ωs : Set E) := isBounded_symmetrizedBallOpens volume hΩ
  let f : E → ℝ := W1p.value (uStar : W1p volume Ωs 2)
  have hμu_eq_uS : ∀ s : ℝ, 0 ≤ s → μu s = volume.real {x ∈ (Ωs : Set E) | s < f x} := by
    have hnn_uS : 0 ≤ᵐ[volume.restrict (Ωs : Set E)] W1p.value (uStar : W1p volume Ωs 2) := by
      have h := W1p0.schwarzSymmetrization_nonneg_ae hΩ hp1 hp_top u
      rwa [← coe_symmetrizedBallOpens volume Ω, huStar_eq] at h
    intro s hs
    have h1 : distributionFun (volume.restrict (Ωs : Set E))
        (W1p.value (uStar : W1p volume Ωs 2)) s = μu s := by
      have h := distributionFun_schwarzSymmetrization_eq_of_nonneg hp1 hp_top hΩ u hs
      rwa [huStar_eq] at h
    rw [← h1, distributionFun_restrict_eq_of_nonneg hnn_uS s]
  have hae_dμ : ∀ᵐ t ∂volume, HasDerivAt μu (deriv μu t) t ∧ deriv μu t ≤ 0 :=
    ae_hasDerivAt_distributionFun hΩ u
  obtain ⟨M_bad, hMb_sub, hMb_meas, hMb_vol⟩ := exists_measurable_superset_of_null (ae_iff.1 hae_dμ)
  clear hae_dμ
  change f =ᵐ[volume.restrict (ball (0 : E) R_Ω)] (fun x ↦ v ‖x‖) at huStar_v
  have hPs_def : ∀ t, Ps t = (perimeter volume ⊤ {x ∈ (Ωs : Set E) | t < f x}).toReal :=
    fun _ ↦ rfl
  clear_value f μu Ps; clear huStar_eq uStar u
  have hMb_Ioo : ∀ᵐ r ∂volume.restrict (Ioo 0 R_Ω), v r ∈ M_bad → g' r = 0 := by
    refine ae_Ioo_of_div_nat fun k ↦ ?_
    have hk_pos : 0 < R_Ω / ((k : ℝ) + 2) := div_pos hRΩ_pos (by positivity)
    have hk_lt : R_Ω / ((k : ℝ) + 2) < R_Ω :=
      div_lt_self hRΩ_pos (by linarith only [Nat.cast_nonneg (α := ℝ) k])
    obtain ⟨hg'_int, hftc, hderiv_ae⟩ := hg'_prop _ hk_pos hk_lt
    exact radial_deriv_zero_ae_on_null hk_pos hv_m hg'_m hv_cont
      (hg'_int.mono_set (Ioo_subset_Ioo_right (le_add_of_nonneg_right zero_le_one)))
      hftc hderiv_ae hMb_meas hMb_vol
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_hasDerivAt_radial_Ioo hRΩ_pos hg'_prop,
    hMb_Ioo] with r hr ⟨hdv, _⟩ hmb hvr_pos hg_neg
  have hv_not_bad : v r ∉ M_bad := fun hm ↦ hg_neg.ne (hmb hm)
  have hdμ : HasDerivAt μu (deriv μu (v r)) (v r) :=
    (by_contra fun hnot ↦ hv_not_bad (hMb_sub hnot)).1
  have hv_lt := strict_anti_left_of_neg_deriv hv_anti hr.1 hdv hg_neg
  have hsub_r : {x ∈ (Ωs : Set E) | v r < f x} ≤ᵐ[volume] ball (0 : E) r := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : E)),
      ae_imp_of_ae_restrict huStar_v measurableSet_ball] with x hx0 hxv ⟨hxΩ, hlt⟩
    rw [hxv (hΩs_ball ▸ hxΩ)] at hlt
    exact mem_ball_zero_iff.2 (lt_of_not_ge fun hle ↦
      hlt.not_ge (hv_anti hr.1 (norm_pos_iff.2 hx0) hle))
  have hsup_r : ball (0 : E) r ≤ᵐ[volume] {x ∈ (Ωs : Set E) | v r < f x} := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : E)),
      ae_imp_of_ae_restrict huStar_v measurableSet_ball] with x hx0 hxv hxr
    have hm1 := mem_ball_zero_iff.1 hxr
    have hxB : x ∈ ball (0 : E) R_Ω := mem_ball_zero_iff.2 (hm1.trans hr.2)
    exact ⟨hΩs_ball.symm ▸ hxB, by rw [hxv hxB]; exact hv_lt ‖x‖ ⟨norm_pos_iff.2 hx0, hm1⟩⟩
  have hset_vr : {x ∈ (Ωs : Set E) | v r < f x} =ᵐ[volume]
      ball (0 : E) r := (hsub_r.and hsup_r).mono fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2⟩
  have hP_vr : Ps (v r) = (n : ℝ) * ωₙ * r ^ (n - 1) := by
    rw [hPs_def (v r), perimeter_congr_ae (ae_restrict_of_ae hset_vr), perimeter_ball hr.1,
      finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (pow_nonneg hr.1.le _), ← measureReal_def]
    ring
  refine ⟨hP_vr, deriv_comp_radial_eq_ball_perimeter hn1 hr hdv hg_neg hvr_pos hdμ hP_vr
    (by rw [hμu_eq_uS (v r) (hv_nn r), measureReal_congr hset_vr]) (fun z hz ↦ ?_) ?_⟩
  · rw [hμu_eq_uS (v z) (hv_nn z), measureReal_def, measureReal_def]
    refine ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono_ae ?_)
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : E)),
      ae_imp_of_ae_restrict huStar_v measurableSet_ball] with x hx0 hxv ⟨hxΩ, hlt⟩
    rw [hxv (hΩs_ball ▸ hxΩ)] at hlt
    exact mem_ball_zero_iff.2 (lt_of_not_ge fun hle ↦
      hlt.not_ge (hv_anti (hr.1.trans hz.1) (norm_pos_iff.2 hx0) hle))
  · filter_upwards [Ioo_mem_nhdsGT hr.2] with z hz htz
    rw [hμu_eq_uS _ htz.le, measureReal_def, measureReal_def]
    refine ENNReal.toReal_mono
      (((measure_mono (sep_subset _ _)).trans_lt hΩs_bdd.measure_lt_top).ne) (measure_mono_ae ?_)
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : E)),
      ae_imp_of_ae_restrict huStar_v measurableSet_ball] with x hx0 hxv hxz
    have hxR : x ∈ ball (0 : E) R_Ω := mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hxz).trans hz.2)
    refine ⟨hΩs_ball.symm ▸ hxR, ?_⟩
    rw [hxv hxR]
    exact (sub_lt_self (v z) (sq_pos_of_pos (sub_pos.2 hz.1))).trans_le
      (hv_anti (norm_pos_iff.2 hx0) (hr.1.trans hz.1) (mem_ball_zero_iff.1 hxz).le)

private lemma nonempty_fin_of_two_le {n : ℕ} (hn : 2 ≤ n) : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩

private lemma dim_and_unitBall_pos {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ n ∧ (0 : ℝ) < n ∧ 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact ⟨by omega, Nat.cast_pos.2 (by omega),
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne⟩

private def flatGradSet {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (u : W1p0 volume Ω 2) (uStar : W1p0 volume (symmetrizedBallOpens volume Ω) 2) (η : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  let E := EuclideanSpace ℝ (Fin n)
  let Ωs := symmetrizedBallOpens volume Ω
  let m₀ := volume.real {x ∈ (Ω : Set E) | W1p.value (u : W1p volume Ω 2) x ≠ 0}
  let σ := Real.sqrt ((∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2) / m₀)
  {x ∈ (Ωs : Set E) |
    ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ≤ η * σ ∧
    0 < W1p.value (uStar : W1p volume Ωs 2) x ∧
    ENNReal.ofReal (W1p.value (uStar : W1p volume Ωs 2) x) <
      essSup (fun y ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω 2) y|)
        (volume.restrict (Ω : Set E))}

private lemma flatGradSet_measure_props {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω 2) (uStar : W1p0 volume (symmetrizedBallOpens volume Ω) 2)
    (huStar_eq : ∀ (hΩ₁ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (f₁ : Fact ((1 : ℝ≥0∞) ≤ 2)) (p₁ : (1 : ℝ≥0∞) < 2) (q₁ : (2 : ℝ≥0∞) ≠ ∞),
      @W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
        volume _ Ω 2 f₁ hΩ₁ p₁ q₁ u = uStar)
    (hsupp : 0 < volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
      W1p.value (u : W1p volume Ω 2) x ≠ 0}) (η : ℝ) :
    volume (flatGradSet u uStar η) ≠ ∞ ∧
      volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        W1p.value (u : W1p volume Ω 2) x ≠ 0} * normalizedFlatGradientRatio hΩ u η =
        volume.real (flatGradSet u uStar η) := by
  have hΩs_bdd := isBounded_symmetrizedBallOpens volume hΩ
  refine ⟨((measure_mono (sep_subset _ _)).trans_lt hΩs_bdd.measure_lt_top).ne, ?_⟩
  rw [normalizedFlatGradientRatio_def]; dsimp only [flatGradSet]
  rw [huStar_eq]; exact mul_div_cancel₀ _ hsupp.ne'

private lemma lt_essSup_abs_w1p0_of_pos_distributionFun {n : ℕ} {Ω : Opens (Euc n)}
    {f : Euc n → ℝ} {tMax : ℝ}
    (hμ_pos_on : ∀ t ∈ Ioo 0 tMax, 0 < distributionFun (volume.restrict (Ω : Set (Euc n))) f t)
    {t : ℝ} (ht : t ∈ Ioo 0 tMax) :
    ENNReal.ofReal t < essSup (fun y ↦ ENNReal.ofReal |f y|)
      (volume.restrict (Ω : Set (Euc n))) := by
  let E := Euc n; let μu := distributionFun (volume.restrict (Ω : Set E)) f
  let t' := (t + tMax) / 2
  have ht1 : 0 < t := ht.1; have ht2 : t < tMax := ht.2
  have ht'_mem : t' ∈ Ioo 0 tMax :=
    ⟨by dsimp only [t']; linarith only [ht1, ht2], by dsimp only [t']; linarith only [ht1, ht2]⟩
  have hlt_t' : ENNReal.ofReal t < ENNReal.ofReal t' :=
    (ENNReal.ofReal_lt_ofReal_iff ht'_mem.1).2 (by dsimp only [t']; linarith only [ht1, ht2])
  refine hlt_t'.trans_le ?_
  by_contra hlt_sup; rw [not_le] at hlt_sup
  have hae_le : ∀ᵐ y ∂volume.restrict (Ω : Set E), ENNReal.ofReal |f y| ≤
      essSup (fun z ↦ ENNReal.ofReal |f z|) (volume.restrict (Ω : Set E)) := ae_le_essSup
  have hvol0 : volume {y ∈ (Ω : Set E) | t' < |f y|} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 hae_le] with y hy ⟨hyΩ, hty⟩
    exact ((ENNReal.ofReal_lt_ofReal_iff (ht'_mem.1.trans hty)).2 hty).not_ge
      ((hy hyΩ).trans hlt_sup.le)
  have hμt'0 : μu t' = 0 := by
    dsimp only [μu]; rw [distributionFun_restrict_eq, measureReal_def, hvol0, ENNReal.toReal_zero]
  exact (hμ_pos_on t' ht'_mem).ne' hμt'0

private lemma stieltjes_measure_eq_map_on_Ioo {n : ℕ} {Ω : Opens (Euc n)}
    (hΩ : IsBounded (Ω : Set (Euc n))) (u : W1p0 volume Ω 2)
    (uStar : W1p0 volume (symmetrizedBallOpens volume Ω) 2)
    (huStar_eq : ∀ (hΩ₁ : IsBounded (Ω : Set (Euc n))) (f₁ : Fact ((1 : ℝ≥0∞) ≤ 2))
      (p₁ : (1 : ℝ≥0∞) < 2) (q₁ : (2 : ℝ≥0∞) ≠ ∞),
      @W1p0.schwarzSymmetrization (Euc n) _ _ _ _ _ volume _ Ω 2 f₁ hΩ₁ p₁ q₁ u = uStar)
    {g_mk : Euc n → ℝ} (hg_m : Measurable g_mk)
    (hg_ae : W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) =ᵐ[volume.restrict
      (symmetrizedBallOpens volume Ω : Set (Euc n))] g_mk) {tMax : ℝ} :
    let μu := distributionFun (volume.restrict (Ω : Set (Euc n))) (W1p.value (u : W1p volume Ω 2))
    let hmono : Monotone (fun t : ℝ ↦ -μu t) :=
      have : IsFiniteMeasure (volume.restrict (Ω : Set (Euc n))) :=
        isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
      fun _ _ hle ↦ neg_le_neg (antitone_distributionFun _ _ hle)
    let M_st : Measure ℝ := hmono.stieltjesFunction.measure
    let ν : Measure ℝ :=
      (volume.restrict (symmetrizedBallOpens volume Ω : Set (Euc n))).map (fun x ↦ |g_mk x|)
    (⇑hmono.stieltjesFunction = fun t ↦ -μu t) ∧
      ∀ {S : Set ℝ}, MeasurableSet S → S ⊆ Ioo 0 tMax → M_st S = ν S := by
  intro μu hmono M_st ν
  let E := Euc n; let Ωs := symmetrizedBallOpens volume Ω
  have hp1 : (1 : ℝ≥0∞) < 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hΩs_bdd : IsBounded (Ωs : Set E) := isBounded_symmetrizedBallOpens volume hΩ
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hg_abs_m : Measurable (fun x : E ↦ |g_mk x|) := continuous_abs.measurable.comp hg_m
  have hst_apply : ⇑hmono.stieltjesFunction = fun t ↦ -μu t := by
    ext t; exact (continuousWithinAt_distributionFun_Ici _ _ t).neg.rightLim_eq
  have hM_Ioc : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → M_st (Ioc a b) = ν (Ioc a b) := by
    intro a b ha hab
    rw [hmono.stieltjesFunction.measure_Ioc, hst_apply,
      Measure.map_apply hg_abs_m measurableSet_Ioc,
      Measure.restrict_apply' Ωs.isOpen.measurableSet]
    have hset : (fun x : E ↦ |g_mk x|) ⁻¹' Ioc a b ∩ (Ωs : Set E) =
        {x ∈ (Ωs : Set E) | a < |g_mk x| ∧ |g_mk x| ≤ b} := by ext x; exact and_comm
    rw [hset, measure_congr (ae_eq_set_sep_of_ae_eq hg_ae.symm (fun r ↦ a < |r| ∧ |r| ≤ b))]
    have hshell := measureReal_shell_abs_eq hΩs_bdd uStar hab
    have hfin : volume {x ∈ (Ωs : Set E) |
        a < |W1p.value (uStar : W1p volume Ωs 2) x| ∧
        |W1p.value (uStar : W1p volume Ωs 2) x| ≤ b} ≠ ∞ :=
      ((measure_mono (sep_subset _ _)).trans_lt hΩs_bdd.measure_lt_top).ne
    have hμa : distributionFun (volume.restrict (Ωs : Set E))
        (W1p.value (uStar : W1p volume Ωs 2)) a = μu a := by
      have h := distributionFun_schwarzSymmetrization_eq_of_nonneg hp1 hp_top hΩ u ha
      rwa [huStar_eq] at h
    have hμb : distributionFun (volume.restrict (Ωs : Set E))
        (W1p.value (uStar : W1p volume Ωs 2)) b = μu b := by
      have h := distributionFun_schwarzSymmetrization_eq_of_nonneg hp1 hp_top hΩ u (ha.trans hab)
      rwa [huStar_eq] at h
    rw [← ENNReal.ofReal_toReal hfin, ← Measure.real_def, hshell, hμa, hμb]; congr 1; ring
  have hM_restrict : M_st.restrict (Ioi 0) = ν.restrict (Ioi 0) := by
    refine Measure.ext_of_Ioc _ _ fun a b hab ↦ ?_
    rcases le_or_gt b 0 with hb0 | hb0
    · have hem : Ioc a b ∩ Ioi 0 = ∅ := by
        ext s; simp only [mem_inter_iff, mem_Ioc, mem_Ioi, mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, hsb⟩, hs0⟩; linarith
      rw [Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc,
        hem, measure_empty, measure_empty]
    · rcases le_or_gt 0 a with ha0 | ha0
      · have hinter : Ioc a b ∩ Ioi 0 = Ioc a b := inter_eq_left.2 fun _ hs ↦ ha0.trans_lt hs.1
        rw [Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc,
          hinter, hM_Ioc ha0 hab.le]
      · have hinter : Ioc a b ∩ Ioi 0 = Ioc 0 b := by
          ext s; simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
          exact ⟨fun ⟨⟨_, hsb⟩, hs0⟩ ↦ ⟨hs0, hsb⟩, fun ⟨hs0, hsb⟩ ↦ ⟨⟨ha0.trans hs0, hsb⟩, hs0⟩⟩
        rw [Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc,
          hinter, hM_Ioc le_rfl hb0.le]
  refine ⟨hst_apply, fun {S} hSm hS_sub ↦ ?_⟩
  have hsub0 : S ⊆ Ioi 0 := fun _ hs ↦ (hS_sub hs).1
  rw [← inter_eq_left.2 hsub0, ← Measure.restrict_apply hSm, hM_restrict,
    Measure.restrict_apply hSm, inter_eq_left.2 hsub0]

private lemma flat_slope_setIntegral_le_aux {n : ℕ} (hn : 2 ≤ n) {Ω : Opens (Euc n)}
    (hΩ : IsBounded (Ω : Set (Euc n))) (u : W1p0 volume Ω 2)
    (uStar : W1p0 volume (symmetrizedBallOpens volume Ω) 2)
    (huStar_eq : ∀ (hΩ₁ : IsBounded (Ω : Set (Euc n))) (f₁ : Fact ((1 : ℝ≥0∞) ≤ 2))
      (p₁ : (1 : ℝ≥0∞) < 2) (q₁ : (2 : ℝ≥0∞) ≠ ∞),
      @W1p0.schwarzSymmetrization (Euc n) _ _ _ _ _ volume _ Ω 2 f₁ hΩ₁ p₁ q₁ u = uStar)
    (hsupp : 0 < volume.real {x ∈ (Ω : Set (Euc n)) | W1p.value (u : W1p volume Ω 2) x ≠ 0})
    {tMax δ : ℝ} (hδ : 0 ≤ δ)
    (hμ_pos_on : ∀ t ∈ Ioo 0 tMax,
      0 < distributionFun (volume.restrict (Ω : Set (Euc n))) (W1p.value (u : W1p volume Ω 2)) t)
    {v g' : ℝ → ℝ} (hv_m : Measurable v) (hg'_m : Measurable g')
    (hv_cont : ContinuousOn v (Ioi 0)) (hv_anti : AntitoneOn v (Ioi 0)) (hv_nn : ∀ r : ℝ, 0 ≤ v r)
    (huStar_v : W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2)
      =ᵐ[volume.restrict (ball (0 : Euc n) (symmetrizedRadius volume (Ω : Set (Euc n))))]
      fun x ↦ v ‖x‖)
    (hgrad_v : W1p.gradient (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2)
      =ᵐ[volume.restrict (ball (0 : Euc n) (symmetrizedRadius volume (Ω : Set (Euc n))))]
      fun x ↦ (g' ‖x‖ / ‖x‖) • x)
    (hg'_prop : ∀ a : ℝ, 0 < a → a < symmetrizedRadius volume (Ω : Set (Euc n)) →
      IntegrableOn g' (Ioo a (symmetrizedRadius volume (Ω : Set (Euc n)) + 1)) volume ∧
      (∀ s ∈ Icc a (symmetrizedRadius volume (Ω : Set (Euc n))),
        ∀ t ∈ Icc a (symmetrizedRadius volume (Ω : Set (Euc n))), ∫ r in s..t, g' r = v t - v s) ∧
      ∀ᵐ r ∂volume.restrict (Ioo a (symmetrizedRadius volume (Ω : Set (Euc n)))),
        HasDerivAt v (g' r) r ∧ g' r ≤ 0)
    (hRΩ_pos : 0 < symmetrizedRadius volume (Ω : Set (Euc n)))
    {g_mk : Euc n → ℝ} (hg_m : Measurable g_mk)
    (hg_ae : W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) =ᵐ[volume.restrict
      (symmetrizedBallOpens volume Ω : Set (Euc n))] g_mk) :
    let E := EuclideanSpace ℝ (Fin n)
    let Ωs := symmetrizedBallOpens volume Ω
    let m₀ := volume.real {x ∈ (Ω : Set E) | W1p.value (u : W1p volume Ω 2) x ≠ 0}
    let σ := Real.sqrt
      ((∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2) / m₀)
    let μu := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω 2))
    let Ps : ℝ → ℝ := fun t ↦
      (perimeter volume ⊤ {x ∈ (Ωs : Set E) | t < W1p.value (uStar : W1p volume Ωs 2) x}).toReal
    ∫ t in {t ∈ Ioo 0 tMax | Ps t / (-deriv μu t) ≤ δ * σ}, (-deriv μu t) ≤
      m₀ * normalizedFlatGradientRatio hΩ u δ := by
  intro E Ωs m₀ σ μu Ps
  have hn0 : 0 < n := by omega
  have := nonempty_fin_of_two_le hn
  let ωₙ := volume.real (ball (0 : E) 1)
  let R_Ω := symmetrizedRadius volume (Ω : Set E)
  have hΩs_bdd : IsBounded (Ωs : Set E) := isBounded_symmetrizedBallOpens volume hΩ
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Ωs : Set E)) :=
    isFiniteMeasure_restrict.2 hΩs_bdd.measure_lt_top.ne
  have hΩs_ball : (Ωs : Set E) = ball 0 R_Ω := by
    rw [coe_symmetrizedBallOpens, symmetrizedBall_eq_ball_symmetrizedRadius volume
      hΩ.measure_lt_top.ne]
  have hg_abs_m : Measurable (fun x : E ↦ |g_mk x|) := continuous_abs.measurable.comp hg_m
  let ν : Measure ℝ := (volume.restrict (Ωs : Set E)).map (fun x ↦ |g_mk x|)
  have hν_fin : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  let hmono : Monotone (fun t : ℝ ↦ -μu t) :=
    fun _ _ hle ↦ neg_le_neg (antitone_distributionFun _ _ hle)
  let M_st : Measure ℝ := hmono.stieltjesFunction.measure
  obtain ⟨hst_apply, hM_eq_ν_on⟩ :=
    stieltjes_measure_eq_map_on_Ioo hΩ u uStar huStar_eq hg_m hg_ae (tMax := tMax)
  let Fδ : Set ℝ := {t ∈ Ioo 0 tMax | Ps t / (-deriv μu t) ≤ δ * σ}
  have hm_Ps_nonneg : EqOn Ps
      (fun t : ℝ ↦ (n : ℝ) * ωₙ ^ (n : ℝ)⁻¹ * (μu t) ^ (((n : ℝ) - 1) / (n : ℝ))) (Ioi 0) :=
    fun t (ht : 0 < t) ↦ by
      obtain ⟨_, hPs_val⟩ := superlevel_schwarzSymmetrization_ae_eq_ball hn hΩ u ht.le
      rw [huStar_eq] at hPs_val; exact hPs_val
  have hm_Fδ : MeasurableSet Fδ := by
    have heq_set : Fδ = {t ∈ Ioo 0 tMax |
        ((n : ℝ) * ωₙ ^ (n : ℝ)⁻¹ * (μu t) ^ (((n : ℝ) - 1) / (n : ℝ))) / (-deriv μu t) ≤
          δ * σ} := by
      ext t; simp only [Fδ, mem_sep_iff]
      exact and_congr_right fun ht ↦ by rw [hm_Ps_nonneg ht.1]
    rw [heq_set]
    exact measurableSet_Ioo.inter (measurableSet_le
      ((((antitone_distributionFun _ _).measurable.pow_const _).const_mul _).div
        (measurable_deriv μu).neg) measurable_const)
  have hint_le_ν : ∫ t in Fδ, (-deriv μu t) ≤ ν.real Fδ := by
    have hrn_ae : (fun t ↦ -deriv μu t) =ᵐ[volume] fun t ↦ (M_st.rnDeriv volume t).toReal := by
      filter_upwards [hmono.stieltjesFunction.ae_hasDerivAt] with t ht
      have ht' : HasDerivAt (fun s ↦ -μu s) ((M_st.rnDeriv volume t).toReal) t := by
        simpa only [hst_apply] using ht
      rw [(by simpa only [neg_neg] using ht'.fun_neg : HasDerivAt μu _ t).deriv, neg_neg]
    rw [integral_congr_ae (ae_restrict_of_ae hrn_ae),
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ ENNReal.toReal_nonneg)
        (Measure.integrableOn_toReal_rnDeriv
          ((hM_eq_ν_on hm_Fδ (sep_subset _ _)).trans_lt (measure_lt_top ν Fδ)).ne
          ).aestronglyMeasurable,
      Measure.real_def, ← hM_eq_ν_on hm_Fδ (sep_subset _ _)]
    exact ENNReal.toReal_mono
      (((hM_eq_ν_on hm_Fδ (sep_subset _ _)).trans_lt (measure_lt_top ν Fδ)).ne)
      (calc ∫⁻ t in Fδ, ENNReal.ofReal (M_st.rnDeriv volume t).toReal
          ≤ ∫⁻ t in Fδ, M_st.rnDeriv volume t :=
            setLIntegral_mono' hm_Fδ fun _ _ ↦ ENNReal.ofReal_toReal_le
        _ = (volume.withDensity (M_st.rnDeriv volume)) Fδ := (withDensity_apply _ hm_Fδ).symm
        _ ≤ M_st Fδ := Measure.withDensity_rnDeriv_le M_st volume Fδ)
  have hderiv_Ioo := ae_hasDerivAt_radial_Ioo hRΩ_pos hg'_prop
  have hslope_Ioo := radial_perimeter_and_slope_ae hn hΩ u uStar huStar_eq hRΩ_pos hΩs_ball
    hv_m hg'_m hv_cont hv_anti hv_nn huStar_v hg'_prop
  have hball_deriv := ae_ball_of_ae_Ioo hn0 R_Ω hderiv_Ioo
  have hball_slope := ae_ball_of_ae_Ioo hn0 R_Ω hslope_Ioo
  have hsub_ae_δ : (fun x : E ↦ |g_mk x|) ⁻¹' Fδ ∩ (Ωs : Set E) ≤ᵐ[volume]
      flatGradSet u uStar δ := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : E)),
      ae_imp_of_ae_restrict hg_ae Ωs.isOpen.measurableSet,
      ae_imp_of_ae_restrict huStar_v measurableSet_ball,
      ae_imp_of_ae_restrict hgrad_v measurableSet_ball,
      (ae_restrict_iff' (measurableSet_ball (x := (0 : E)) (ε := R_Ω))).1 hball_deriv,
      (ae_restrict_iff' (measurableSet_ball (x := (0 : E)) (ε := R_Ω))).1 hball_slope]
      with x hx0 hxg hxv hxgrad hxd hxs ⟨hxpre, hxΩ⟩
    have hxB : x ∈ ball (0 : E) R_Ω := hΩs_ball ▸ hxΩ
    have hv_eq : v ‖x‖ = |g_mk x| := by
      rw [← hxg hxΩ, hxv hxB, abs_of_nonneg (hv_nn ‖x‖)]
    have hvF : v ‖x‖ ∈ Fδ := hv_eq ▸ hxpre
    have hg_np : g' ‖x‖ ≤ 0 := (hxd hxB).2.2
    have hgrad_le : ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ≤ δ * σ := by
      rcases eq_or_lt_of_le hg_np with hg0 | hg_neg
      · rw [hxgrad hxB, hg0, zero_div, zero_smul, norm_zero]
        exact mul_nonneg hδ (Real.sqrt_nonneg _)
      · rw [hxgrad hxB, norm_smul, Real.norm_eq_abs, abs_div, abs_norm,
          div_mul_cancel₀ _ (norm_ne_zero_iff.2 hx0), abs_of_neg hg_neg,
          ← ((hxs hxB).2 hvF.1.1 hg_neg).2]
        exact hvF.2
    exact ⟨hxΩ, hgrad_le, hxv hxB ▸ hvF.1.1,
      hxv hxB ▸ lt_essSup_abs_w1p0_of_pos_distributionFun hμ_pos_on hvF.1⟩
  have hν_real : ν.real Fδ = volume.real ((fun x : E ↦ |g_mk x|) ⁻¹' Fδ ∩ (Ωs : Set E)) := by
    rw [Measure.real_def, Measure.map_apply hg_abs_m hm_Fδ,
      Measure.restrict_apply' Ωs.isOpen.measurableSet, ← Measure.real_def]
  obtain ⟨hfin_flat_δ, hflat_vol_eq⟩ := flatGradSet_measure_props hΩ u uStar huStar_eq hsupp δ
  refine hint_le_ν.trans ?_
  rw [hν_real, hflat_vol_eq, measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono hfin_flat_δ (measure_mono_ae hsub_ae_δ)

/-- **Stieltjes singular-part and flat-slope pushforward bounds** (`\label{lem:fgs-shell}`):
for `n ≥ 2`, bounded open `Ω ⊆ ℝⁿ`, `u ∈ W^{1,2}_0(Ω)` with `0 < m₀`, `0 < ∫_{Ω*} ‖∇u*‖²`,
`t_max > 0` satisfying `∀ t ∈ Ioo 0 t_max, 0 < μ_u(t)`, and `δ ≥ 0`,
`M_st^sing((0, t_max)) ≤ ENNReal.ofReal (m₀ * normalizedFlatGradientRatio hΩ u 0)` and
`∫_{t ∈ (0, t_max) : P_*(t) / (-μ_u'(t)) ≤ δ * σ} (-μ_u'(t)) dt ≤ m₀ * M_{u*}^norm(δ)`. -/
theorem stieltjes_singularPart_and_flat_slope_le {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω 2)
    (hsupp : 0 < volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
      W1p.value (u : W1p volume Ω 2) x ≠ 0})
    (_hE : 0 < ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient ((@W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
        volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u) :
        W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2)
    {tMax δ : ℝ} (_htMax : 0 < tMax)
    (hμ_pos_on : ∀ t ∈ Ioo 0 tMax,
      0 < distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        (W1p.value (u : W1p volume Ω 2)) t)
    (hδ : 0 ≤ δ) :
    let E := EuclideanSpace ℝ (Fin n)
    let Ωs := symmetrizedBallOpens volume Ω
    let uStar := @W1p0.schwarzSymmetrization E _ _ _ _ _
      volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u
    let m₀ := volume.real {x ∈ (Ω : Set E) | W1p.value (u : W1p volume Ω 2) x ≠ 0}
    let σ := Real.sqrt
      ((∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2) / m₀)
    let μu := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω 2))
    let hmono : Monotone (fun t : ℝ ↦ -μu t) :=
      have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
        isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
      fun _ _ hle ↦ neg_le_neg (antitone_distributionFun _ _ hle)
    let M_st : Measure ℝ := hmono.stieltjesFunction.measure
    let Ps : ℝ → ℝ := fun t ↦
      (perimeter volume ⊤ {x ∈ (Ωs : Set E) | t < W1p.value (uStar : W1p volume Ωs 2) x}).toReal
    (M_st.singularPart volume) (Ioo 0 tMax) ≤
        ENNReal.ofReal (m₀ * normalizedFlatGradientRatio hΩ u 0) ∧
      ∫ t in {t ∈ Ioo 0 tMax | Ps t / (-deriv μu t) ≤ δ * σ}, (-deriv μu t) ≤
        m₀ * normalizedFlatGradientRatio hΩ u δ := by
  intro E Ωs uStar m₀ σ μu hmono M_st Ps
  have huStar_eq := schwarzSymm_eq_canonical u uStar rfl
  have hσ_def : σ = Real.sqrt
      ((∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2) / m₀) := rfl
  clear_value uStar σ
  have hn0 : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  let ωₙ := volume.real (ball (0 : E) 1)
  have hω_pos : 0 < ωₙ := ENNReal.toReal_pos
    (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  obtain ⟨_, hR₀_le, v, g', hv_m, hg'_m, hv_cont, hv_anti, hv_nn, _, _,
    huStar_v, hgrad_v, _, hg'_prop⟩ :=
    exists_radialProfile_schwarzSymmetrization_p2 hn hΩ u hsupp
  rw [huStar_eq] at huStar_v hgrad_v
  let R_Ω := symmetrizedRadius volume (Ω : Set E)
  have hRΩ_pos : 0 < R_Ω := (Real.rpow_pos_of_pos (div_pos hsupp hω_pos) _).trans_le hR₀_le
  have hΩs_ball : (Ωs : Set E) = ball 0 R_Ω := by
    rw [coe_symmetrizedBallOpens, symmetrizedBall_eq_ball_symmetrizedRadius volume
      hΩ.measure_lt_top.ne]
  obtain ⟨g_mk, hg_m, hg_ae⟩ := exists_measurable_ae_w1p0 uStar
  have hg_abs_m : Measurable (fun x : E ↦ |g_mk x|) := continuous_abs.measurable.comp hg_m
  let ν : Measure ℝ := (volume.restrict (Ωs : Set E)).map (fun x ↦ |g_mk x|)
  obtain ⟨_, hM_eq_ν_on⟩ :=
    stieltjes_measure_eq_map_on_Ioo hΩ u uStar huStar_eq hg_m hg_ae (tMax := tMax)
  refine ⟨?_, ?_⟩
  · have hsing := Measure.mutuallySingular_singularPart M_st volume
    let N₀ : Set ℝ := hsing.nullSetᶜ ∩ Ioo 0 tMax
    have hN₀_meas : MeasurableSet N₀ := hsing.measurableSet_nullSet.compl.inter measurableSet_Ioo
    have hN₀_vol : volume N₀ = 0 := measure_mono_null inter_subset_left hsing.measure_compl_nullSet
    have hsing_eq : (M_st.singularPart volume) (Ioo 0 tMax) =
        (M_st.singularPart volume) N₀ := by
      have hsplit := measure_inter_add_sdiff (μ := M_st.singularPart volume)
        (Ioo 0 tMax) hsing.measurableSet_nullSet
      have h1 : (M_st.singularPart volume) (Ioo 0 tMax ∩ hsing.nullSet) = 0 :=
        measure_mono_null inter_subset_right hsing.measure_nullSet
      have h2 : Ioo 0 tMax \ hsing.nullSet = N₀ := by ext t; simp [Set.mem_sdiff, N₀, and_comm]
      rw [← hsplit, h1, zero_add, h2]
    have hN₀_le_ν : (M_st.singularPart volume) N₀ ≤ ν N₀ :=
      (Measure.singularPart_le M_st volume N₀).trans_eq (hM_eq_ν_on hN₀_meas inter_subset_right)
    have hN₀_Ioo : ∀ᵐ r ∂volume.restrict (Ioo 0 R_Ω), v r ∈ N₀ → g' r = 0 := by
      refine ae_Ioo_of_div_nat fun k ↦ ?_
      have hk_pos : 0 < R_Ω / ((k : ℝ) + 2) := div_pos hRΩ_pos (by positivity)
      have hk_lt : R_Ω / ((k : ℝ) + 2) < R_Ω := div_lt_self hRΩ_pos (by linarith)
      obtain ⟨hg'_int, hftc, hderiv_ae⟩ := hg'_prop _ hk_pos hk_lt
      exact radial_deriv_zero_ae_on_null hk_pos hv_m hg'_m hv_cont
        (hg'_int.mono_set (Ioo_subset_Ioo_right (by linarith))) hftc hderiv_ae hN₀_meas hN₀_vol
    have hball_N₀ := ae_ball_of_ae_Ioo hn0 R_Ω hN₀_Ioo
    have hsub_ae : (fun x : E ↦ |g_mk x|) ⁻¹' N₀ ∩ (Ωs : Set E) ≤ᵐ[volume]
        flatGradSet u uStar 0 := by
      filter_upwards [ae_imp_of_ae_restrict hg_ae Ωs.isOpen.measurableSet,
        ae_imp_of_ae_restrict huStar_v measurableSet_ball,
        ae_imp_of_ae_restrict hgrad_v measurableSet_ball,
        (ae_restrict_iff' (measurableSet_ball (x := (0 : E)) (ε := R_Ω))).1 hball_N₀]
        with x hxg hxv hxgrad hxN ⟨hxpre, hxΩ⟩
      have hxB : x ∈ ball (0 : E) R_Ω := hΩs_ball ▸ hxΩ
      have hv_eq : v ‖x‖ = |g_mk x| := by
        rw [← hxg hxΩ, hxv hxB, abs_of_nonneg (hv_nn ‖x‖)]
      have hvN : v ‖x‖ ∈ N₀ := hv_eq ▸ hxpre
      have hg0 : g' ‖x‖ = 0 := (hxN hxB).2 hvN
      have hgrad0 : ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ≤
          0 * Real.sqrt ((∫ y in (Ωs : Set E),
            ‖W1p.gradient (uStar : W1p volume Ωs 2) y‖ ^ 2) / m₀) := by
        rw [hxgrad hxB, hg0, zero_div, zero_smul, norm_zero, zero_mul]
      exact ⟨hxΩ, hgrad0, hxv hxB ▸ hvN.2.1,
        hxv hxB ▸ lt_essSup_abs_w1p0_of_pos_distributionFun hμ_pos_on hvN.2⟩
    have hν_eq : ν N₀ = volume ((fun x : E ↦ |g_mk x|) ⁻¹' N₀ ∩ (Ωs : Set E)) := by
      rw [Measure.map_apply hg_abs_m hN₀_meas, Measure.restrict_apply' Ωs.isOpen.measurableSet]
    obtain ⟨hfin_flat, hflat0⟩ := flatGradSet_measure_props hΩ u uStar huStar_eq hsupp 0
    rw [hsing_eq, hflat0, measureReal_def, ENNReal.ofReal_toReal hfin_flat]
    exact hN₀_le_ν.trans (hν_eq ▸ measure_mono_ae hsub_ae)
  · rw [hσ_def]
    exact flat_slope_setIntegral_le_aux hn hΩ u uStar huStar_eq hsupp hδ hμ_pos_on hv_m hg'_m
      hv_cont hv_anti hv_nn huStar_v hgrad_v hg'_prop hRΩ_pos hg_m hg_ae

private lemma radial_tMax_le_and_mu_le {n : ℕ} (hn : 2 ≤ n) {Ω : Opens (Euc n)}
    (hΩ : IsBounded (Ω : Set (Euc n))) (u : W1p0 volume Ω 2)
    (uStar : W1p0 volume (symmetrizedBallOpens volume Ω) 2)
    (huStar_eq : ∀ (hΩ₁ : IsBounded (Ω : Set (Euc n))) (f₁ : Fact ((1 : ℝ≥0∞) ≤ 2))
      (p₁ : (1 : ℝ≥0∞) < 2) (q₁ : (2 : ℝ≥0∞) ≠ ∞),
      @W1p0.schwarzSymmetrization (Euc n) _ _ _ _ _ volume _ Ω 2 f₁ hΩ₁ p₁ q₁ u = uStar)
    (hsupp : 0 < volume.real {x ∈ (Ω : Set (Euc n)) | W1p.value (u : W1p volume Ω 2) x ≠ 0})
    {θ_top R₀ R_top : ℝ} (hθ_pos : 0 < θ_top) (hRtop_pos : 0 < R_top) (hRtop_lt : R_top < R₀)
    (hR₀_le : R₀ ≤ symmetrizedRadius volume (Ω : Set (Euc n)))
    (hRtop_pow : R_top ^ n * volume.real (ball (0 : Euc n) 1) =
      θ_top * volume.real {x ∈ (Ω : Set (Euc n)) | W1p.value (u : W1p volume Ω 2) x ≠ 0})
    {v : ℝ → ℝ} (hv_anti : AntitoneOn v (Ioi 0)) (hv_pos_on : ∀ r : ℝ, 0 < r → r < R₀ → 0 < v r)
    (huStar_v : W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2)
      =ᵐ[volume.restrict (ball (0 : Euc n) (symmetrizedRadius volume (Ω : Set (Euc n))))]
      fun x ↦ v ‖x‖) :
    let E := Euc n; let m₀ := volume.real {x ∈ (Ω : Set E) | W1p.value (u : W1p volume Ω 2) x ≠ 0}
    let ωₙ := volume.real (ball (0 : E) 1); let Ωs := symmetrizedBallOpens volume Ω
    let μu := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω 2))
    (∀ s : ℝ, 0 ≤ s →
      μu s = volume.real {x ∈ (Ωs : Set E) | s < W1p.value (uStar : W1p volume Ωs 2) x}) ∧
      v R_top ≤ ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ) * θ_top⁻¹ * m₀ ^ ((n : ℝ)⁻¹ - (2 : ℝ)⁻¹) *
        Real.sqrt (∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2) ∧
      μu (v R_top) ≤ θ_top * m₀ := by
  intro E m₀ ωₙ Ωs μu
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have := nonempty_fin_of_two_le hn
  have : IsFiniteMeasure (volume.restrict (Ωs : Set E)) :=
    isFiniteMeasure_restrict.2 (isBounded_symmetrizedBallOpens volume hΩ).measure_lt_top.ne
  have hp1 : (1 : ℝ≥0∞) < 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hn1 : 1 ≤ n := by omega
  let R_Ω := symmetrizedRadius volume (Ω : Set E)
  have hΩs_ball : (Ωs : Set E) = ball 0 R_Ω := by
    rw [coe_symmetrizedBallOpens, symmetrizedBall_eq_ball_symmetrizedRadius volume
      hΩ.measure_lt_top.ne]
  let tMax := v R_top
  have htMax_pos : 0 < tMax := hv_pos_on R_top hRtop_pos hRtop_lt
  have hμu_eq_uS : ∀ s : ℝ, 0 ≤ s →
      μu s = volume.real {x ∈ (Ωs : Set E) | s < W1p.value (uStar : W1p volume Ωs 2) x} := by
    have hnn_uS : 0 ≤ᵐ[volume.restrict (Ωs : Set E)] W1p.value (uStar : W1p volume Ωs 2) := by
      have h := W1p0.schwarzSymmetrization_nonneg_ae hΩ hp1 hp_top u
      rwa [← coe_symmetrizedBallOpens volume Ω, huStar_eq] at h
    intro s hs
    have h1 : distributionFun (volume.restrict (Ωs : Set E))
        (W1p.value (uStar : W1p volume Ωs 2)) s = μu s := by
      have h := distributionFun_schwarzSymmetrization_eq_of_nonneg hp1 hp_top hΩ u hs
      rwa [huStar_eq] at h
    rw [← h1, distributionFun_restrict_eq_of_nonneg hnn_uS s]
  refine ⟨hμu_eq_uS, ?_⟩
  let f : E → ℝ := W1p.value (uStar : W1p volume Ωs 2)
  let G : ℝ := Real.sqrt (∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2)
  have hint_max : IntegrableOn (fun x : E ↦ max (f x - 0) 0) (Ωs : Set E) volume :=
    (((Lp.memLp (W1p.value (uStar : W1p volume Ωs 2))).integrable one_le_two).sub
      (integrable_const 0)).sup (integrable_const 0)
  have h4 : ∫ x in (Ωs : Set E), max (f x - 0) 0 ≤
      ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ) * m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * G := by
    have h := setIntegral_posPartAbove_schwarzSymmetrization_le hn hΩ u le_rfl
    dsimp only at h; rw [huStar_eq, distributionFun_zero_eq_support u] at h; exact h
  have hm0_pos : 0 < m₀ := hsupp
  have hRt_m0 : R_top ^ n * ωₙ = θ_top * m₀ := hRtop_pow
  change f =ᵐ[volume.restrict (ball (0 : E) R_Ω)] fun x ↦ v ‖x‖ at huStar_v
  change ∀ s : ℝ, 0 ≤ s → μu s = volume.real {x ∈ (Ωs : Set E) | s < f x} at hμu_eq_uS
  change tMax ≤ ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ) * θ_top⁻¹ * m₀ ^ ((n : ℝ)⁻¹ - (2 : ℝ)⁻¹) * G ∧
    μu tMax ≤ θ_top * m₀
  clear_value f G m₀ μu; clear hsupp hRtop_pow huStar_eq uStar u
  refine ⟨?_, ?_⟩
  · have hsub_Ωs : ball (0 : E) R_top ⊆ (Ωs : Set E) :=
      hΩs_ball.symm ▸ ball_subset_ball (hRtop_lt.le.trans hR₀_le)
    have hae_ge : (fun _ : E ↦ tMax) ≤ᵐ[volume.restrict (ball (0 : E) R_top)]
        fun x ↦ max (f x - 0) 0 := by
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton (0 : E))),
        ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (hRtop_lt.le.trans hR₀_le))
          huStar_v,
        ae_restrict_mem measurableSet_ball] with x hx0 hxv hxb
      rw [hxv, sub_zero]
      exact (hv_anti (norm_pos_iff.2 hx0) hRtop_pos (mem_ball_zero_iff.1 hxb).le).trans
        (le_max_left _ _)
    have hmarkov : tMax * (θ_top * m₀) ≤
        ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ) * m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * G := by
      have h1 : tMax * (θ_top * m₀) = ∫ _ in ball (0 : E) R_top, tMax := by
        rw [setIntegral_const, smul_eq_mul, measureReal_ball_eq_pow_mul hn1 (0 : E) hRtop_pos.le,
          hRt_m0, mul_comm]
      have h2 := integral_mono_ae (integrableOn_const (hs := measure_ball_lt_top.ne))
        (hint_max.mono_set hsub_Ωs) hae_ge
      have h3 := setIntegral_mono_set hint_max (.of_forall fun _ ↦ le_max_right _ _)
        (Eventually.of_forall hsub_Ωs)
      exact h1.trans_le (h2.trans (h3.trans h4))
    rw [← le_div_iff₀ (mul_pos hθ_pos hm0_pos)] at hmarkov
    refine hmarkov.trans_eq ?_
    have hm_pow : m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) / m₀ = m₀ ^ ((n : ℝ)⁻¹ - (2 : ℝ)⁻¹) := by
      conv_lhs => rhs; rw [← Real.rpow_one m₀]
      rw [← Real.rpow_sub hm0_pos]; congr 1; ring
    rw [← hm_pow]; field_simp [hθ_pos.ne', hm0_pos.ne']
  · rw [hμu_eq_uS tMax htMax_pos.le, ← hRt_m0,
      ← measureReal_ball_eq_pow_mul hn1 (0 : E) hRtop_pos.le, measureReal_def, measureReal_def]
    refine ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono_ae ?_)
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : E)),
      ae_imp_of_ae_restrict huStar_v measurableSet_ball] with x hx0 hxv ⟨hxΩ, hlt⟩
    rw [hxv (hΩs_ball ▸ hxΩ)] at hlt
    exact mem_ball_zero_iff.2 (lt_of_not_ge fun hle ↦
      hlt.not_ge (hv_anti hRtop_pos (norm_pos_iff.2 hx0) hle))

private lemma radial_R1_and_Ioo_props {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (uStar : W1p0 volume (symmetrizedBallOpens volume Ω) 2)
    {R₀ R_top : ℝ} (hR₀_pos : 0 < R₀)
    (hR₀_le : R₀ ≤ symmetrizedRadius volume (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hRtop_pos : 0 < R_top) (hRtop_lt : R_top < R₀)
    {v μu : ℝ → ℝ} (hv_cont : ContinuousOn v (Ioi 0)) (hv_anti : AntitoneOn v (Ioi 0))
    (hv_pos_on : ∀ r : ℝ, 0 < r → r < R₀ → 0 < v r) (hv_zero_R0 : ∀ r : ℝ, R₀ ≤ r → v r = 0)
    (huStar_v : W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2)
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n))
        (symmetrizedRadius volume (Ω : Set (EuclideanSpace ℝ (Fin n)))))] fun x ↦ v ‖x‖)
    (hμu_eq_uS : ∀ s : ℝ, 0 ≤ s → μu s = volume.real
      {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
        s < W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x}) :
    let ωₙ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    let tMax := v R_top
    let R₁ := sSup {r ∈ Icc R_top R₀ | v r = tMax}
    R_top ≤ R₁ ∧ R₁ < R₀ ∧ (∀ r ∈ Ioo R₁ R₀, v r < tMax) ∧
      ∀ t ∈ Ioo 0 tMax,
        0 < μu t ∧ R₁ < (μu t / ωₙ) ^ (n : ℝ)⁻¹ ∧ (μu t / ωₙ) ^ (n : ℝ)⁻¹ < R₀ := by
  intro ωₙ tMax R₁
  let E := EuclideanSpace ℝ (Fin n)
  let Ωs := symmetrizedBallOpens volume Ω
  have := nonempty_fin_of_two_le hn
  obtain ⟨hn1, hn_pos, hω_pos⟩ := dim_and_unitBall_pos hn
  have hΩs_bdd : IsBounded (Ωs : Set E) := isBounded_symmetrizedBallOpens volume hΩ
  let R_Ω := symmetrizedRadius volume (Ω : Set E)
  have hΩs_ball : (Ωs : Set E) = ball 0 R_Ω := by
    rw [coe_symmetrizedBallOpens, symmetrizedBall_eq_ball_symmetrizedRadius volume
      hΩ.measure_lt_top.ne]
  have htMax_pos : 0 < tMax := hv_pos_on R_top hRtop_pos hRtop_lt
  let S_top : Set ℝ := {r ∈ Icc R_top R₀ | v r = tMax}
  have hStop_ne : S_top.Nonempty := ⟨R_top, ⟨le_rfl, hRtop_lt.le⟩, rfl⟩
  have hStop_bdd : BddAbove S_top := ⟨R₀, fun _ hr ↦ hr.1.2⟩
  have hRtop_le_R₁ : R_top ≤ R₁ := le_csSup hStop_bdd ⟨⟨le_rfl, hRtop_lt.le⟩, rfl⟩
  have hR₁_pos : 0 < R₁ := hRtop_pos.trans_le hRtop_le_R₁
  have hR₁_le_R₀ : R₁ ≤ R₀ := csSup_le hStop_ne fun _ hr ↦ hr.1.2
  have hvR₁ : v R₁ = tMax := by
    refine le_antisymm (hv_anti hRtop_pos hR₁_pos hRtop_le_R₁) ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousWithinAt_iff.1 (hv_cont R₁ hR₁_pos) ε hε
    obtain ⟨r, hrS, hr_gt⟩ := exists_lt_of_lt_csSup hStop_ne (sub_lt_self R₁ hη_pos)
    have hr_le : r ≤ R₁ := le_csSup hStop_bdd hrS
    have hdist : dist r R₁ < η := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hr_le)]
      linarith only [hr_gt]
    have hvr := hη (hRtop_pos.trans_le hrS.1.1) hdist
    rw [Real.dist_eq, hrS.2] at hvr
    have hv2 := (abs_lt.1 hvr).2; linarith only [hv2]
  have hR₁_lt_R₀ : R₁ < R₀ :=
    lt_of_le_of_ne hR₁_le_R₀ fun heq ↦
      htMax_pos.ne' (hvR₁.symm.trans (heq ▸ hv_zero_R0 R₀ le_rfl))
  have hv_lt_tMax : ∀ r ∈ Ioo R₁ R₀, v r < tMax := fun r hr ↦ by
    refine lt_of_le_of_ne ((hv_anti hR₁_pos (hR₁_pos.trans hr.1) hr.1.le).trans_eq hvR₁)
      fun heq ↦ ?_
    exact hr.1.not_ge (le_csSup hStop_bdd ⟨⟨hRtop_le_R₁.trans hr.1.le, hr.2.le⟩, heq⟩)
  refine ⟨hRtop_le_R₁, hR₁_lt_R₀, hv_lt_tMax, fun t ht ↦ ?_⟩
  have ht1 : 0 < t := ht.1; have ht2 : t < tMax := ht.2
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.continuousWithinAt_iff.1 (hv_cont R₁ hR₁_pos)
    ((tMax - t) / 2) (by linarith only [ht2])
  let r' := min (R₁ + η₁ / 2) ((R₁ + R₀) / 2)
  have hr'_gt : R₁ < r' := lt_min (by linarith only [hη₁_pos]) (by linarith only [hR₁_lt_R₀])
  have hr'_lt : r' < R₀ := (min_le_right _ _).trans_lt (by linarith only [hR₁_lt_R₀])
  have hvr'_gt : t < v r' := by
    have hd : dist r' R₁ < η₁ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 hr'_gt)]
      have hm : r' ≤ R₁ + η₁ / 2 := min_le_left _ _; linarith only [hm, hη₁_pos]
    have hv_d := hη₁ (hR₁_pos.trans hr'_gt) hd
    rw [Real.dist_eq, hvR₁] at hv_d
    have hv1 := (abs_lt.1 hv_d).1; linarith only [hv1, ht2]
  have hsub_r' : ball (0 : E) r' ≤ᵐ[volume]
      {x ∈ (Ωs : Set E) | t < W1p.value (uStar : W1p volume Ωs 2) x} := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : E)),
      ae_imp_of_ae_restrict huStar_v measurableSet_ball] with x hx0 hxv hxr'
    have hxB : x ∈ ball (0 : E) R_Ω :=
      mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hxr').trans (hr'_lt.trans_le hR₀_le))
    refine ⟨hΩs_ball.symm ▸ hxB, ?_⟩; rw [hxv hxB]
    exact hvr'_gt.trans_le
      (hv_anti (norm_pos_iff.2 hx0) (hR₁_pos.trans hr'_gt) (mem_ball_zero_iff.1 hxr').le)
  have hμt_ge : r' ^ n * ωₙ ≤ μu t := by
    rw [← measureReal_ball_eq_pow_mul hn1 (0 : E) (hR₁_pos.trans hr'_gt).le,
      hμu_eq_uS t ht.1.le, measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono
      (((measure_mono (sep_subset _ _)).trans_lt hΩs_bdd.measure_lt_top).ne)
      (measure_mono_ae hsub_r')
  have hμt_pos : 0 < μu t :=
    (mul_pos (pow_pos (hR₁_pos.trans hr'_gt) _) hω_pos).trans_le hμt_ge
  have hρ_gt : R₁ < (μu t / ωₙ) ^ (n : ℝ)⁻¹ := by
    refine hr'_gt.trans_le ?_
    have hdiv : r' ^ n ≤ μu t / ωₙ := (le_div_iff₀ hω_pos).2 hμt_ge
    have hrp := Real.rpow_le_rpow (pow_nonneg (hR₁_pos.trans hr'_gt).le _) hdiv
      (inv_pos.2 hn_pos).le
    rwa [← Real.rpow_natCast r' n, ← Real.rpow_mul (hR₁_pos.trans hr'_gt).le,
      mul_inv_cancel₀ hn_pos.ne', Real.rpow_one] at hrp
  obtain ⟨η₂, hη₂_pos, hη₂⟩ := Metric.continuousWithinAt_iff.1 (hv_cont R₀ hR₀_pos)
    (t / 2) (by linarith only [ht1])
  let r'' := max (R₀ - η₂ / 2) (R₀ / 2)
  have hr''_pos : 0 < r'' := (half_pos hR₀_pos).trans_le (le_max_right _ _)
  have hr''_lt : r'' < R₀ := max_lt (by linarith only [hη₂_pos]) (half_lt_self hR₀_pos)
  have hvr''_lt : v r'' < t := by
    have hd : dist r'' R₀ < η₂ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 hr''_lt)]
      have hm : R₀ - η₂ / 2 ≤ r'' := le_max_left _ _; linarith only [hm, hη₂_pos]
    have hv_d := hη₂ hr''_pos hd
    rw [Real.dist_eq, hv_zero_R0 R₀ le_rfl, sub_zero] at hv_d
    have hv2 := (abs_lt.1 hv_d).2; linarith only [hv2, ht1]
  have hsup_r'' : {x ∈ (Ωs : Set E) | t < W1p.value (uStar : W1p volume Ωs 2) x} ≤ᵐ[volume]
      ball (0 : E) r'' := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : E)),
      ae_imp_of_ae_restrict huStar_v measurableSet_ball] with x hx0 hxv ⟨hxΩ, hlt⟩
    rw [hxv (hΩs_ball ▸ hxΩ)] at hlt
    exact mem_ball_zero_iff.2 (lt_of_not_ge fun hle ↦
      hlt.not_ge ((hv_anti hr''_pos (norm_pos_iff.2 hx0) hle).trans hvr''_lt.le))
  have hμt_le : μu t ≤ r'' ^ n * ωₙ := by
    rw [← measureReal_ball_eq_pow_mul hn1 (0 : E) hr''_pos.le,
      hμu_eq_uS t ht.1.le, measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono_ae hsup_r'')
  have hρ_lt : (μu t / ωₙ) ^ (n : ℝ)⁻¹ < R₀ := by
    refine lt_of_le_of_lt ?_ hr''_lt
    have hdiv : μu t / ωₙ ≤ r'' ^ n := (div_le_iff₀ hω_pos).2 hμt_le
    have hrp := Real.rpow_le_rpow (div_pos hμt_pos hω_pos).le hdiv (inv_pos.2 hn_pos).le
    rwa [← Real.rpow_natCast r'' n, ← Real.rpow_mul hr''_pos.le,
      mul_inv_cancel₀ hn_pos.ne', Real.rpow_one] at hrp
  exact ⟨hμt_pos, hρ_gt, hρ_lt⟩

private lemma bad_flat_radii_measure_le {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω 2) (uStar : W1p0 volume (symmetrizedBallOpens volume Ω) 2)
    (huStar_eq : ∀ (hΩ₁ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (f₁ : Fact ((1 : ℝ≥0∞) ≤ 2)) (p₁ : (1 : ℝ≥0∞) < 2) (q₁ : (2 : ℝ≥0∞) ≠ ∞),
      @W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
        volume _ Ω 2 f₁ hΩ₁ p₁ q₁ u = uStar)
    (hsupp : 0 < volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
      W1p.value (u : W1p volume Ω 2) x ≠ 0})
    {tMax R₁ R₀ δ : ℝ} (hR₁_pos : 0 < R₁)
    (hR₀_le : R₀ ≤ symmetrizedRadius volume (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hμ_pos_on : ∀ t ∈ Ioo 0 tMax,
      0 < distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        (W1p.value (u : W1p volume Ω 2)) t)
    {v g' : ℝ → ℝ} (hg'_m : Measurable g')
    (hv_pos_on : ∀ r : ℝ, 0 < r → r < R₀ → 0 < v r)
    (hv_lt_tMax : ∀ r ∈ Ioo R₁ R₀, v r < tMax)
    (hderiv_Ioo : ∀ᵐ r ∂volume.restrict
      (Ioo 0 (symmetrizedRadius volume (Ω : Set (EuclideanSpace ℝ (Fin n))))),
      HasDerivAt v (g' r) r ∧ g' r ≤ 0)
    (huStar_v : W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2)
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n))
        (symmetrizedRadius volume (Ω : Set (EuclideanSpace ℝ (Fin n)))))] fun x ↦ v ‖x‖)
    (hgrad_v : W1p.gradient (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2)
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n))
        (symmetrizedRadius volume (Ω : Set (EuclideanSpace ℝ (Fin n)))))]
      fun x ↦ (g' ‖x‖ / ‖x‖) • x) :
    let E := EuclideanSpace ℝ (Fin n)
    let m₀ := volume.real {x ∈ (Ω : Set E) | W1p.value (u : W1p volume Ω 2) x ≠ 0}
    let ωₙ := volume.real (ball (0 : E) 1)
    let Ωs := symmetrizedBallOpens volume Ω
    let σ := Real.sqrt
      ((∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2) / m₀)
    volume.real {r ∈ Ioo R₁ R₀ | -g' r ≤ δ * σ} ≤
      (1 / (n : ℝ)) * normalizedFlatGradientRatio hΩ u δ * (m₀ / (ωₙ * R₁ ^ (n - 1))) := by
  intro E m₀ ωₙ Ωs σ
  have hn0 : 0 < n := by omega
  have := nonempty_fin_of_two_le hn
  obtain ⟨_, hn_pos, hω_pos⟩ := dim_and_unitBall_pos hn
  let R_Ω := symmetrizedRadius volume (Ω : Set E)
  have hΩs_ball : (Ωs : Set E) = ball 0 R_Ω := by
    rw [coe_symmetrizedBallOpens, symmetrizedBall_eq_ball_symmetrizedRadius volume
      hΩ.measure_lt_top.ne]
  let B_flat : Set ℝ := {r ∈ Ioo R₁ R₀ | -g' r ≤ δ * σ}
  have hm_Bflat : MeasurableSet B_flat :=
    measurableSet_Ioo.inter (measurableSet_le hg'_m.neg measurable_const)
  have hball_deriv := ae_ball_of_ae_Ioo hn0 R_Ω hderiv_Ioo
  have hsub_flat : ball (0 : E) R_Ω ∩ {x : E | ‖x‖ ∈ B_flat} ≤ᵐ[volume]
      flatGradSet u uStar δ := by
    filter_upwards [ae_imp_of_ae_restrict huStar_v measurableSet_ball,
      ae_imp_of_ae_restrict hgrad_v measurableSet_ball,
      (ae_restrict_iff' (measurableSet_ball (x := (0 : E)) (ε := R_Ω))).1 hball_deriv]
      with x hxv hxgrad hxd ⟨hxB, hxBf⟩
    have hx_pos : 0 < ‖x‖ := hR₁_pos.trans hxBf.1.1
    have hg_np : g' ‖x‖ ≤ 0 := (hxd hxB).2.2
    have hgrad_le : ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ≤ δ * σ := by
      rw [hxgrad hxB, norm_smul, Real.norm_eq_abs, abs_div, abs_norm,
        div_mul_cancel₀ _ hx_pos.ne', abs_of_nonpos hg_np]
      exact hxBf.2
    have hv_mem : v ‖x‖ ∈ Ioo 0 tMax := ⟨hv_pos_on ‖x‖ hx_pos hxBf.1.2, hv_lt_tMax ‖x‖ hxBf.1⟩
    exact ⟨hΩs_ball.symm ▸ hxB, hgrad_le, hxv hxB ▸ hv_mem.1,
      hxv hxB ▸ lt_essSup_abs_w1p0_of_pos_distributionFun hμ_pos_on hv_mem⟩
  have hpolar : ENNReal.ofReal ((n : ℝ) * ωₙ * R₁ ^ (n - 1) * volume.real B_flat) ≤
      volume (ball (0 : E) R_Ω ∩ {x : E | ‖x‖ ∈ B_flat}) := by
    have hm_pre : MeasurableSet {x : E | ‖x‖ ∈ B_flat} := measurable_norm hm_Bflat
    have h1 : volume (ball (0 : E) R_Ω ∩ {x : E | ‖x‖ ∈ B_flat}) =
        ∫⁻ x in ball (0 : E) R_Ω, B_flat.indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) ‖x‖ := by
      have hcomp : (fun x : E ↦ B_flat.indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) ‖x‖) =
          ({x : E | ‖x‖ ∈ B_flat}).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext x; by_cases hx : ‖x‖ ∈ B_flat <;> simp [hx]
      rw [hcomp, setLIntegral_indicator hm_pre, setLIntegral_one, inter_comm]
    rw [h1, setLIntegral_fun_norm_ball hn0 R_Ω (measurable_const.indicator hm_Bflat)]
    have hind_eq : ∫⁻ r in Ioc 0 R_Ω,
        ENNReal.ofReal (r ^ (n - 1)) * B_flat.indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) r =
        ∫⁻ r in B_flat, ENNReal.ofReal (r ^ (n - 1)) := by
      have hc : (fun r : ℝ ↦ ENNReal.ofReal (r ^ (n - 1)) *
          B_flat.indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) r) =
          B_flat.indicator (fun r ↦ ENNReal.ofReal (r ^ (n - 1))) := by
        ext r; by_cases hr : r ∈ B_flat <;> simp [hr]
      have hinter : B_flat ∩ Ioc 0 R_Ω = B_flat := inter_eq_left.2 fun _ hr ↦
        ⟨hR₁_pos.trans hr.1.1, hr.1.2.le.trans hR₀_le⟩
      rw [hc, setLIntegral_indicator hm_Bflat, hinter]
    rw [hind_eq]
    have hfin_Bf : volume B_flat ≠ ∞ :=
      ((measure_mono (sep_subset _ _)).trans_lt measure_Ioo_lt_top).ne
    have hωp : 0 < ωₙ := hω_pos
    calc ENNReal.ofReal ((n : ℝ) * ωₙ * R₁ ^ (n - 1) * volume.real B_flat)
        = (n : ℝ≥0∞) * volume (ball (0 : E) 1) *
            (ENNReal.ofReal (R₁ ^ (n - 1)) * volume B_flat) := by
          dsimp only [ωₙ]
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul hn_pos.le, ENNReal.ofReal_natCast,
            Measure.real_def volume (ball (0 : E) 1), ENNReal.ofReal_toReal measure_ball_lt_top.ne,
            Measure.real_def volume B_flat, ENNReal.ofReal_toReal hfin_Bf]; ring
      _ = (n : ℝ≥0∞) * volume (ball (0 : E) 1) *
            ∫⁻ _ in B_flat, ENNReal.ofReal (R₁ ^ (n - 1)) := by rw [setLIntegral_const]
      _ ≤ (n : ℝ≥0∞) * volume (ball (0 : E) 1) *
            ∫⁻ r in B_flat, ENNReal.ofReal (r ^ (n - 1)) :=
          mul_le_mul_of_nonneg_left (setLIntegral_mono' hm_Bflat fun r hr ↦
            ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hR₁_pos.le hr.1.1.le _)) zero_le
  obtain ⟨hfin_flat, hflat_eq⟩ := flatGradSet_measure_props hΩ u uStar huStar_eq hsupp δ
  have hmul_le : (n : ℝ) * ωₙ * R₁ ^ (n - 1) * volume.real B_flat ≤
      m₀ * normalizedFlatGradientRatio hΩ u δ := by
    dsimp only [m₀] at hflat_eq ⊢
    rw [hflat_eq, Measure.real_def volume (flatGradSet u uStar δ),
      ← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin_flat]
    exact hpolar.trans (measure_mono_ae hsub_flat)
  generalize normalizedFlatGradientRatio hΩ u δ = M_rat at hmul_le ⊢
  have hωp : 0 < ωₙ := hω_pos
  have hden_pos : 0 < (n : ℝ) * ωₙ * R₁ ^ (n - 1) :=
    mul_pos (mul_pos hn_pos hωp) (pow_pos hR₁_pos _)
  rw [← le_div_iff₀' hden_pos] at hmul_le
  refine hmul_le.trans_eq ?_
  field_simp [hn_pos.ne', hωp.ne', (pow_pos hR₁_pos _).ne']

private lemma bad_asym_radii_measure_le {n : ℕ} (hn : 2 ≤ n) {Ω : Opens (Euc n)}
    (hΩ : IsBounded (Ω : Set (Euc n))) (u : W1p0 volume Ω 2)
    (uStar : W1p0 volume (symmetrizedBallOpens volume Ω) 2)
    (huStar_eq : ∀ (hΩ₁ : IsBounded (Ω : Set (Euc n))) (f₁ : Fact ((1 : ℝ≥0∞) ≤ 2))
      (p₁ : (1 : ℝ≥0∞) < 2) (q₁ : (2 : ℝ≥0∞) ≠ ∞),
      @W1p0.schwarzSymmetrization (Euc n) _ _ _ _ _ volume _ Ω 2 f₁ hΩ₁ p₁ q₁ u = uStar)
    (hsupp : 0 < volume.real {x ∈ (Ω : Set (Euc n)) | W1p.value (u : W1p volume Ω 2) x ≠ 0})
    (hE_orig : 0 < ∫ x in (symmetrizedBallOpens volume Ω : Set (Euc n)),
      ‖W1p.gradient ((@W1p0.schwarzSymmetrization (Euc n) _ _ _ _ _
        volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u) :
        W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2)
    {R₁ R₀ δ β : ℝ} (hR₁_pos : 0 < R₁) (hR₁_lt_R₀ : R₁ < R₀)
    (hR₀_le : R₀ ≤ symmetrizedRadius volume (Ω : Set (Euc n)))
    (hδ_pos : 0 < δ) (hβ_pos : 0 < β)
    {v g' : ℝ → ℝ} (hv_m : Measurable v) (hg'_m : Measurable g')
    (hv_cont : ContinuousOn v (Ioi 0)) (hv_anti : AntitoneOn v (Ioi 0)) (hv_nn : ∀ r : ℝ, 0 ≤ v r)
    (hv_pos_on : ∀ r : ℝ, 0 < r → r < R₀ → 0 < v r)
    (huStar_v : W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2)
      =ᵐ[volume.restrict (ball (0 : Euc n) (symmetrizedRadius volume (Ω : Set (Euc n))))]
      fun x ↦ v ‖x‖)
    (hg'_prop : ∀ a : ℝ, 0 < a → a < symmetrizedRadius volume (Ω : Set (Euc n)) →
      IntegrableOn g' (Ioo a (symmetrizedRadius volume (Ω : Set (Euc n)) + 1)) volume ∧
      (∀ s ∈ Icc a (symmetrizedRadius volume (Ω : Set (Euc n))),
        ∀ t ∈ Icc a (symmetrizedRadius volume (Ω : Set (Euc n))), ∫ r in s..t, g' r = v t - v s) ∧
      ∀ᵐ r ∂volume.restrict (Ioo a (symmetrizedRadius volume (Ω : Set (Euc n)))),
        HasDerivAt v (g' r) r ∧ g' r ≤ 0) :
    let E := Euc n; let m₀ := volume.real {x ∈ (Ω : Set E) | W1p.value (u : W1p volume Ω 2) x ≠ 0}
    let ωₙ := volume.real (ball (0 : E) 1); let Ωs := symmetrizedBallOpens volume Ω
    let σ := Real.sqrt
      ((∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2) / m₀)
    let α : ℝ → ℝ := fun t ↦
      fraenkelAsymmetry volume {x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|}
    volume.real {r ∈ Ioo R₁ R₀ | δ * σ < -g' r ∧ β < α (v r)} ≤
      (fmpIsoperimetricConst n / (2 * (n : ℝ))) *
        (polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) / (δ ^ 2 * β ^ 2)) *
          (m₀ / (ωₙ * R₁ ^ (n - 1))) := by
  intro E m₀ ωₙ Ωs σ α
  have := nonempty_fin_of_two_le hn
  obtain ⟨hn1, hn_pos, hω_pos⟩ := dim_and_unitBall_pos hn
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hm0p : 0 < m₀ := hsupp; have hωp : 0 < ωₙ := hω_pos
  let Eg : ℝ := ∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2
  let D_ps : ℝ := polyaSzegoDeficit hΩ u (by norm_num) (by norm_num)
  have hE : 0 < Eg := by have h := hE_orig; rwa [huStar_eq] at h
  have hσ_def : σ = Real.sqrt (Eg / m₀) := rfl
  have hdef_nn : 0 ≤ D_ps := polyaSzegoDeficit_nonneg hΩ u (by norm_num) (by norm_num)
  let R_Ω := symmetrizedRadius volume (Ω : Set E)
  have hRΩ_pos : 0 < R_Ω := (hR₁_pos.trans hR₁_lt_R₀).trans_le hR₀_le
  have hΩs_ball : (Ωs : Set E) = ball 0 R_Ω := by
    rw [coe_symmetrizedBallOpens, symmetrizedBall_eq_ball_symmetrizedRadius volume
      hΩ.measure_lt_top.ne]
  let μu := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω 2))
  have hanti_μu : Antitone μu := antitone_distributionFun _ _
  have hderiv_μu_np : ∀ t, deriv μu t ≤ 0 := deriv_distributionFun_nonpos hΩ u
  have hm_α : Measurable α := measurable_fraenkelAsymmetry_superlevel hn1 hΩ u
  let Ps : ℝ → ℝ := fun t ↦
    (perimeter volume ⊤ {x ∈ (Ωs : Set E) | t < W1p.value (uStar : W1p volume Ωs 2) x}).toReal
  have hPs_eq_on : ∀ t > (0 : ℝ),
      Ps t = (n : ℝ) * ωₙ ^ (n : ℝ)⁻¹ * (μu t) ^ (((n : ℝ) - 1) / (n : ℝ)) := fun t ht ↦ by
    obtain ⟨_, hp⟩ := superlevel_schwarzSymmetrization_ae_eq_ball hn hΩ u ht.le
    rw [huStar_eq] at hp; exact hp
  obtain ⟨hF_int, hF_le⟩ := setIntegral_perimeter_sq_div_mul_fraenkelAsymmetry_sq_le hn hΩ u hE_orig
  dsimp only [Ωs, μu, α] at hF_int hF_le; rw [huStar_eq] at hF_int hF_le
  change IntegrableOn (fun t ↦ Ps t ^ 2 / (-deriv μu t) * α t ^ 2) (Ioi 0) volume at hF_int
  change ∫ t in Ioi 0, Ps t ^ 2 / (-deriv μu t) * α t ^ 2 ≤
    (fmpIsoperimetricConst n / 2) * D_ps * Eg at hF_le
  have hslope_Ioo : ∀ᵐ r ∂volume.restrict (Ioo 0 R_Ω), 0 < v r → g' r < 0 →
      Ps (v r) = (n : ℝ) * ωₙ * r ^ (n - 1) ∧ Ps (v r) / (-deriv μu (v r)) = -g' r :=
    radial_perimeter_and_slope_ae hn hΩ u uStar huStar_eq hRΩ_pos hΩs_ball hv_m hg'_m
      hv_cont hv_anti hv_nn huStar_v hg'_prop
  change volume.real {r ∈ Ioo R₁ R₀ | δ * σ < -g' r ∧ β < α (v r)} ≤
    (fmpIsoperimetricConst n / (2 * (n : ℝ))) * (D_ps / (δ ^ 2 * β ^ 2)) *
      (m₀ / (ωₙ * R₁ ^ (n - 1)))
  clear_value m₀ Eg D_ps σ μu α Ps; clear hsupp hE_orig huStar_v huStar_eq uStar u
  have hσ_pos : 0 < σ := by rw [hσ_def]; exact Real.sqrt_pos.2 (div_pos hE hm0p)
  let B_asym : Set ℝ := {r ∈ Ioo R₁ R₀ | δ * σ < -g' r ∧ β < α (v r)}
  have hm_Basym : MeasurableSet B_asym :=
    measurableSet_Ioo.inter ((measurableSet_lt measurable_const hg'_m.neg).inter
      (measurableSet_lt measurable_const (hm_α.comp hv_m)))
  let F₀ : ℝ → ℝ := fun t ↦
    if 0 < t then
      ((n : ℝ) * ωₙ ^ (n : ℝ)⁻¹ * (μu t) ^ (((n : ℝ) - 1) / (n : ℝ))) ^ 2 / (-deriv μu t) * α t ^ 2
    else 0
  have hm_F₀ : Measurable F₀ :=
    Measurable.ite measurableSet_Ioi
      ((((((hanti_μu.measurable.pow_const _).const_mul _).pow_const 2).div
        (measurable_deriv μu).neg).mul (hm_α.pow_const 2))) measurable_const
  have hF₀_eq_on : ∀ t > (0 : ℝ), F₀ t = Ps t ^ 2 / (-deriv μu t) * α t ^ 2 := fun t ht ↦ by
    dsimp only [F₀]; rw [ite_eq_left ht, ← hPs_eq_on t ht]
  let a := R₁ / 2
  have ha_pos : 0 < a := half_pos hR₁_pos
  have ha_lt : a < R_Ω := (half_lt_self hR₁_pos).trans (hR₁_lt_R₀.trans_le hR₀_le)
  obtain ⟨hg'_int, hftc, hderiv_a⟩ := hg'_prop a ha_pos ha_lt
  have hg'_Ioo : IntegrableOn g' (Ioo a R_Ω) volume :=
    hg'_int.mono_set (Ioo_subset_Ioo_right (le_add_of_nonneg_right zero_le_one))
  have hσ_le := radial_pushforward_le_volume ha_pos hv_m hg'_m hv_cont hg'_Ioo hftc hderiv_a
  let ρ : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (max (-g' r) 0)
  have hρ_meas : Measurable ρ := ENNReal.measurable_ofReal.comp (hg'_m.neg.max measurable_const)
  let g_ind : ℝ → ℝ≥0∞ := (Ioi (0 : ℝ)).indicator (fun t ↦ ENNReal.ofReal (F₀ t))
  have hg_ind_meas : Measurable g_ind :=
    (ENNReal.measurable_ofReal.comp hm_F₀).indicator measurableSet_Ioi
  have hpush_le : ∫⁻ r in Ioo a R_Ω, g_ind (v r) * ρ r ≤
      ENNReal.ofReal ((fmpIsoperimetricConst n / 2) * D_ps * Eg) := by
    calc ∫⁻ r in Ioo a R_Ω, g_ind (v r) * ρ r
        = ∫⁻ r in Ioo a R_Ω, ρ r * (g_ind ∘ v) r := lintegral_congr fun _ ↦ mul_comm _ _
      _ = ∫⁻ r, (g_ind ∘ v) r ∂((volume.restrict (Ioo a R_Ω)).withDensity ρ) :=
          (lintegral_withDensity_eq_lintegral_mul (volume.restrict (Ioo a R_Ω)) hρ_meas
            (hg_ind_meas.comp hv_m)).symm
      _ = ∫⁻ t, g_ind t ∂(((volume.restrict (Ioo a R_Ω)).withDensity ρ).map v) :=
          (lintegral_map hg_ind_meas hv_m).symm
      _ ≤ ∫⁻ t, g_ind t ∂volume := lintegral_mono' hσ_le le_rfl
      _ = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Ps t ^ 2 / (-deriv μu t) * α t ^ 2) := by
          rw [lintegral_indicator measurableSet_Ioi]
          exact setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [hF₀_eq_on t ht]
      _ = ENNReal.ofReal (∫ t in Ioi (0 : ℝ), Ps t ^ 2 / (-deriv μu t) * α t ^ 2) :=
          (ofReal_integral_eq_lintegral_ofReal hF_int (.of_forall fun t ↦
            mul_nonneg (div_nonneg (sq_nonneg _)
              (neg_nonneg.2 (hderiv_μu_np t))) (sq_nonneg _))).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hF_le
  have hBasym_sub : B_asym ⊆ Ioo a R_Ω := fun r hr ↦
    ⟨(half_lt_self hR₁_pos).trans hr.1.1, hr.1.2.trans_le hR₀_le⟩
  let K := (n : ℝ) * ωₙ * R₁ ^ (n - 1) * (δ * σ) ^ 2 * β ^ 2
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hpt_ae : ∀ᵐ r ∂volume.restrict B_asym, ENNReal.ofReal K ≤ g_ind (v r) * ρ r := by
    filter_upwards [ae_restrict_mem hm_Basym,
      ae_restrict_of_ae_restrict_of_subset
        (hBasym_sub.trans (Ioo_subset_Ioo_left ha_pos.le)) hslope_Ioo]
      with r hr hsl
    have hr_pos : 0 < r := hR₁_pos.trans hr.1.1
    have hvr_pos : 0 < v r := hv_pos_on r hr_pos hr.1.2
    have hg_neg : g' r < 0 := neg_pos.1 ((mul_pos hδ_pos hσ_pos).trans hr.2.1)
    obtain ⟨hP_eq, hsl_eq⟩ := hsl hvr_pos hg_neg
    dsimp only [g_ind, ρ]
    rw [indicator_of_mem hvr_pos, hF₀_eq_on (v r) hvr_pos,
      max_eq_left (neg_pos.2 hg_neg).le, ← ENNReal.ofReal_mul
        (mul_nonneg (div_nonneg (sq_nonneg _) (neg_nonneg.2 (hderiv_μu_np (v r)))) (sq_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hid : Ps (v r) ^ 2 / (-deriv μu (v r)) * α (v r) ^ 2 * (-g' r) =
        Ps (v r) * (Ps (v r) / (-deriv μu (v r))) * (-g' r) * α (v r) ^ 2 := by ring
    rw [hid, hsl_eq, hP_eq]
    have h1 : (n : ℝ) * ωₙ * R₁ ^ (n - 1) ≤ (n : ℝ) * ωₙ * r ^ (n - 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₁_pos.le hr.1.1.le _) (by positivity)
    have h2 : (δ * σ) ^ 2 ≤ (-g' r) * (-g' r) := by
      rw [sq]; exact mul_le_mul hr.2.1.le hr.2.1.le (by positivity) (neg_pos.2 hg_neg).le
    have h3 : β ^ 2 ≤ α (v r) ^ 2 := pow_le_pow_left₀ hβ_pos.le hr.2.2.le 2
    dsimp only [K]
    exact (mul_le_mul (mul_le_mul h1 h2 (sq_nonneg _) (by positivity)) h3 (sq_nonneg _)
      (mul_nonneg (by positivity) (mul_self_nonneg _))).trans_eq (by ring)
  have hfin_Ba : volume B_asym ≠ ∞ :=
    ((measure_mono (sep_subset _ _)).trans_lt measure_Ioo_lt_top).ne
  have hK_mul : ENNReal.ofReal (K * volume.real B_asym) ≤
      ENNReal.ofReal ((fmpIsoperimetricConst n / 2) * D_ps * Eg) := by
    calc ENNReal.ofReal (K * volume.real B_asym)
        = ENNReal.ofReal K * volume B_asym := by
          rw [ENNReal.ofReal_mul hK_pos.le, measureReal_def, ENNReal.ofReal_toReal hfin_Ba]
      _ = ∫⁻ _ in B_asym, ENNReal.ofReal K := (setLIntegral_const B_asym _).symm
      _ ≤ ∫⁻ r in B_asym, g_ind (v r) * ρ r := lintegral_mono_ae hpt_ae
      _ ≤ ∫⁻ r in Ioo a R_Ω, g_ind (v r) * ρ r := lintegral_mono_set hBasym_sub
      _ ≤ _ := hpush_le
  have hreal_K := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
    (mul_nonneg (div_nonneg (fmpIsoperimetricConst_pos hn).le zero_le_two) hdef_nn) hE.le)).1
    hK_mul
  rw [← le_div_iff₀' hK_pos] at hreal_K
  refine hreal_K.trans_eq ?_; dsimp only [K]
  rw [hσ_def, mul_pow, Real.sq_sqrt (div_pos hE hm0p).le]
  field_simp [hn_pos.ne', hωp.ne', (pow_pos hR₁_pos _).ne', hδ_pos.ne', hβ_pos.ne',
    hE.ne', hm0p.ne']

/-- **Radial shell truncation and bad-set measure estimate** (`\label{lem:fgs-shell}`):
for `θ_top ∈ (0, 1)` and `δ, β > 0`, constructs `tMax = v(R_top) > 0`,
`R₁ = sSup {r ∈ [R_top, R₀] | v r = tMax} ∈ [R_top, R₀)`, and Borel `B_bad ⊆ Ioo R₁ R₀` with
controlled 1D measure and regular level-set radii on `Ioo R₁ R₀ \ B_bad`. -/
theorem exists_radial_shell_truncation {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω 2)
    (hsupp : 0 < volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
      W1p.value (u : W1p volume Ω 2) x ≠ 0})
    (hE : 0 < ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient ((@W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
        volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u) :
        W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2)
    {θ_top δ β : ℝ} (hθ_pos : 0 < θ_top) (hθ_lt : θ_top < 1)
    (hδ_pos : 0 < δ) (hβ_pos : 0 < β) :
    let E := EuclideanSpace ℝ (Fin n)
    let m₀ := volume.real {x ∈ (Ω : Set E) | W1p.value (u : W1p volume Ω 2) x ≠ 0}
    let ωₙ := volume.real (ball (0 : E) 1)
    let R₀ := (m₀ / ωₙ) ^ (n : ℝ)⁻¹
    let R_top := θ_top ^ (n : ℝ)⁻¹ * R₀
    let Ωs := symmetrizedBallOpens volume Ω
    let uStar := @W1p0.schwarzSymmetrization E _ _ _ _ _
      volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u
    let μu := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω 2))
    let α : ℝ → ℝ := fun t ↦
      fraenkelAsymmetry volume {x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|}
    ∃ (tMax R₁ : ℝ) (v : ℝ → ℝ) (B_bad : Set ℝ),
      0 < tMax ∧
      tMax ≤ ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ) * θ_top⁻¹ *
        m₀ ^ ((n : ℝ)⁻¹ - (2 : ℝ)⁻¹) *
        Real.sqrt (∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2) ∧
      μu tMax ≤ θ_top * m₀ ∧
      R_top ≤ R₁ ∧ R₁ < R₀ ∧
      (∀ t ∈ Ioo 0 tMax, 0 < μu t ∧
        R₁ < (μu t / ωₙ) ^ (n : ℝ)⁻¹ ∧ (μu t / ωₙ) ^ (n : ℝ)⁻¹ < R₀) ∧
      AntitoneOn v (Ioi 0) ∧
      MeasurableSet B_bad ∧ B_bad ⊆ Ioo R₁ R₀ ∧
      volume.real B_bad ≤
        ((1 / (n : ℝ)) * normalizedFlatGradientRatio hΩ u δ +
          (fmpIsoperimetricConst n / (2 * (n : ℝ))) *
            (polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) / (δ ^ 2 * β ^ 2))) *
          θ_top ^ (-((n : ℝ) - 1) / (n : ℝ)) * R₀ ∧
      (∀ r ∈ Ioo R₁ R₀ \ B_bad,
        v r ∈ Ioo 0 tMax ∧
        (μu (v r) / ωₙ) ^ (n : ℝ)⁻¹ = r ∧
        α (v r) ≤ β ∧
        ∀ y ∈ Ioo 0 r, v r < v y) := by
  intro E m₀ ωₙ R₀ R_top Ωs uStar μu α
  have huStar_eq := schwarzSymm_eq_canonical u uStar rfl
  have hE_orig := hE; rw [huStar_eq] at hE; clear_value uStar
  have := nonempty_fin_of_two_le hn
  obtain ⟨hn1, hn_pos, hω_pos⟩ := dim_and_unitBall_pos hn
  obtain ⟨hR₀_pos, hR₀_le, v, g', hv_m, hg'_m, hv_cont, hv_anti, hv_nn, hv_pos_on, hv_zero_R0,
    huStar_v, hgrad_v, hρ_vr, hg'_prop⟩ :=
    exists_radialProfile_schwarzSymmetrization_p2 hn hΩ u hsupp
  rw [huStar_eq] at huStar_v hgrad_v
  let R_Ω := symmetrizedRadius volume (Ω : Set E)
  have hRΩ_pos : 0 < R_Ω := hR₀_pos.trans_le hR₀_le
  have hR₀_pow : R₀ ^ n * ωₙ = m₀ := by
    dsimp only [R₀]
    rw [← Real.rpow_natCast (_ ^ (n : ℝ)⁻¹) n, ← Real.rpow_mul (div_pos hsupp hω_pos).le,
      inv_mul_cancel₀ hn_pos.ne', Real.rpow_one, div_mul_cancel₀ _ hω_pos.ne']
  have hRtop_pos : 0 < R_top := mul_pos (Real.rpow_pos_of_pos hθ_pos _) hR₀_pos
  have hRtop_lt : R_top < R₀ :=
    mul_lt_of_lt_one_left hR₀_pos (Real.rpow_lt_one hθ_pos.le hθ_lt (inv_pos.2 hn_pos))
  have hRtop_pow : R_top ^ n * ωₙ = θ_top * m₀ := by
    dsimp only [R_top]
    rw [mul_pow, ← Real.rpow_natCast (θ_top ^ _) n, ← Real.rpow_mul hθ_pos.le,
      inv_mul_cancel₀ hn_pos.ne', Real.rpow_one, mul_assoc, hR₀_pow]
  let tMax := v R_top
  have htMax_pos : 0 < tMax := hv_pos_on R_top hRtop_pos hRtop_lt
  obtain ⟨hμu_eq_uS, htMax_le, hμ_tMax_le⟩ := radial_tMax_le_and_mu_le hn hΩ u uStar huStar_eq
    hsupp hθ_pos hRtop_pos hRtop_lt hR₀_le hRtop_pow hv_anti hv_pos_on huStar_v
  let R₁ := sSup {r ∈ Icc R_top R₀ | v r = tMax}
  obtain ⟨hRtop_le_R₁, hR₁_lt_R₀, hv_lt_tMax, hρ_on_Ioo⟩ := radial_R1_and_Ioo_props hn hΩ uStar
    hR₀_pos hR₀_le hRtop_pos hRtop_lt hv_cont hv_anti hv_pos_on hv_zero_R0 huStar_v hμu_eq_uS
  have hR₁_pos : 0 < R₁ := hRtop_pos.trans_le hRtop_le_R₁
  let σ := Real.sqrt ((∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2) / m₀)
  have hσ_pos : 0 < σ := Real.sqrt_pos.2 (div_pos hE hsupp)
  have hderiv_Ioo := ae_hasDerivAt_radial_Ioo hRΩ_pos hg'_prop
  have hnull_d : volume ({r : ℝ | ¬ (HasDerivAt v (g' r) r ∧ g' r ≤ 0)} ∩ Ioo 0 R_Ω) = 0 := by
    have h := ae_iff.1 hderiv_Ioo
    rwa [Measure.restrict_apply' measurableSet_Ioo] at h
  obtain ⟨N_deriv, hNd_sub, hNd_meas, hNd_vol⟩ := exists_measurable_superset_of_null hnull_d
  have hm_α : Measurable α := measurable_fraenkelAsymmetry_superlevel hn1 hΩ u
  let B_flat : Set ℝ := {r ∈ Ioo R₁ R₀ | -g' r ≤ δ * σ}
  let B_asym : Set ℝ := {r ∈ Ioo R₁ R₀ | δ * σ < -g' r ∧ β < α (v r)}
  let B_bad : Set ℝ := (N_deriv ∩ Ioo R₁ R₀) ∪ B_flat ∪ B_asym
  have hm_Bflat : MeasurableSet B_flat :=
    measurableSet_Ioo.inter (measurableSet_le hg'_m.neg measurable_const)
  have hm_Basym : MeasurableSet B_asym :=
    measurableSet_Ioo.inter ((measurableSet_lt measurable_const hg'_m.neg).inter
      (measurableSet_lt measurable_const (hm_α.comp hv_m)))
  have hm_Bbad : MeasurableSet B_bad :=
    ((hNd_meas.inter measurableSet_Ioo).union hm_Bflat).union hm_Basym
  have hBbad_sub : B_bad ⊆ Ioo R₁ R₀ :=
    union_subset (union_subset inter_subset_right (sep_subset _ _)) (sep_subset _ _)
  have hgood : ∀ r ∈ Ioo R₁ R₀ \ B_bad,
      v r ∈ Ioo 0 tMax ∧ (μu (v r) / ωₙ) ^ (n : ℝ)⁻¹ = r ∧ α (v r) ≤ β ∧
        ∀ y ∈ Ioo 0 r, v r < v y := fun r ⟨hr, hnot⟩ ↦ by
    have hr_pos : 0 < r := hR₁_pos.trans hr.1
    have hr_Ioo : r ∈ Ioo 0 R_Ω := ⟨hr_pos, hr.2.trans_le hR₀_le⟩
    have hnot_Nd : r ∉ N_deriv := fun hm ↦ hnot (Or.inl (Or.inl ⟨hm, hr⟩))
    have ⟨hdv, _⟩ : HasDerivAt v (g' r) r ∧ g' r ≤ 0 :=
      by_contra fun hnP ↦ hnot_Nd (hNd_sub ⟨hnP, hr_Ioo⟩)
    have hng_gt : δ * σ < -g' r := lt_of_not_ge fun hle ↦ hnot (Or.inl (Or.inr ⟨hr, hle⟩))
    have hg_neg : g' r < 0 := neg_pos.1 ((mul_pos hδ_pos hσ_pos).trans hng_gt)
    have hα_le : α (v r) ≤ β := le_of_not_gt fun hgt ↦ hnot (Or.inr ⟨hr, hng_gt, hgt⟩)
    exact ⟨⟨hv_pos_on r hr_pos hr.2, hv_lt_tMax r hr⟩, hρ_vr r hr_pos hr.2 hdv hg_neg, hα_le,
      strict_anti_left_of_neg_deriv hv_anti hr_pos hdv hg_neg⟩
  have hBflat_le := bad_flat_radii_measure_le hn hΩ u uStar huStar_eq hsupp hR₁_pos hR₀_le
    (fun t ht ↦ (hρ_on_Ioo t ht).1) hg'_m hv_pos_on hv_lt_tMax hderiv_Ioo huStar_v hgrad_v (δ := δ)
  have hBasym_le := bad_asym_radii_measure_le hn hΩ u uStar huStar_eq hsupp hE_orig hR₁_pos
    hR₁_lt_R₀ hR₀_le hδ_pos hβ_pos hv_m hg'_m hv_cont hv_anti hv_nn hv_pos_on huStar_v hg'_prop
  have hBbad_vol_le : volume.real B_bad ≤ volume.real B_flat + volume.real B_asym := by
    have hN0 : volume (N_deriv ∩ Ioo R₁ R₀) = 0 := measure_mono_null inter_subset_left hNd_vol
    have h1 := measureReal_union_le (μ := volume) ((N_deriv ∩ Ioo R₁ R₀) ∪ B_flat) B_asym
    have h2 := measureReal_union_le (μ := volume) (N_deriv ∩ Ioo R₁ R₀) B_flat
    have h3 : volume.real (N_deriv ∩ Ioo R₁ R₀) = 0 := by simp [measureReal_def, hN0]
    dsimp only [B_bad]; linarith only [h1, h2, h3]
  have hratio_R1 : m₀ / (ωₙ * R₁ ^ (n - 1)) ≤ θ_top ^ (-((n : ℝ) - 1) / (n : ℝ)) * R₀ := by
    have hle_Rtop : m₀ / (ωₙ * R₁ ^ (n - 1)) ≤ m₀ / (ωₙ * R_top ^ (n - 1)) :=
      div_le_div_of_nonneg_left hsupp.le (mul_pos hω_pos (pow_pos hRtop_pos _))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hRtop_pos.le hRtop_le_R₁ _) hω_pos.le)
    refine hle_Rtop.trans_eq ?_
    have hRt_p : R_top ^ (n - 1) = θ_top ^ (((n : ℝ) - 1) / (n : ℝ)) * R₀ ^ (n - 1) := by
      dsimp only [R_top]
      rw [mul_pow, ← Real.rpow_natCast (θ_top ^ _) (n - 1), ← Real.rpow_mul hθ_pos.le,
        Nat.cast_sub hn1, Nat.cast_one,
        show (n : ℝ)⁻¹ * ((n : ℝ) - 1) = ((n : ℝ) - 1) / (n : ℝ) by ring]
    have hR0_p : R₀ ^ n = R₀ ^ (n - 1) * R₀ := by
      conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ]
    have hθ_inv : (θ_top ^ (((n : ℝ) - 1) / (n : ℝ)))⁻¹ =
        θ_top ^ (-((n : ℝ) - 1) / (n : ℝ)) := by
      rw [← Real.rpow_neg hθ_pos.le, neg_div]
    rw [← hR₀_pow, hR0_p, hRt_p, ← hθ_inv]
    have hθp_ne : θ_top ^ (((n : ℝ) - 1) / (n : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hθ_pos _).ne'
    have hωp : 0 < ωₙ := hω_pos; have hR0p : 0 < R₀ := hR₀_pos
    field_simp [hωp.ne', (pow_pos hR0p (n - 1)).ne', hθp_ne]
  have hcoef_nn : 0 ≤ (1 / (n : ℝ)) * normalizedFlatGradientRatio hΩ u δ +
      (fmpIsoperimetricConst n / (2 * (n : ℝ))) *
        (polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) / (δ ^ 2 * β ^ 2)) :=
    add_nonneg (mul_nonneg (by positivity) (normalizedFlatGradientRatio_nonneg hΩ u δ))
      (mul_nonneg (div_nonneg (fmpIsoperimetricConst_pos hn).le (by positivity))
        (div_nonneg (polyaSzegoDeficit_nonneg hΩ u (by norm_num) (by norm_num)) (by positivity)))
  refine ⟨tMax, R₁, v, B_bad, htMax_pos, htMax_le, hμ_tMax_le, hRtop_le_R₁, hR₁_lt_R₀,
    hρ_on_Ioo, hv_anti, hm_Bbad, hBbad_sub, ?_, hgood⟩
  dsimp only [B_flat, B_asym] at hBflat_le hBasym_le ⊢
  exact (hBbad_vol_le.trans ((add_le_add hBflat_le hBasym_le).trans_eq
    (add_mul _ _ _).symm)).trans
    ((mul_le_mul_of_nonneg_left hratio_R1 hcoef_nn).trans_eq (mul_assoc _ _ _).symm)

end PaperLib.Analysis.Sobolev

end
