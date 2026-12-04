module

public import PaperLib.Analysis.Complex.BekolleBonami.DyadicB1Extension
public import PaperLib.Analysis.Complex.BekolleBonami.DyadicFactorization
public import PaperLib.Analysis.Complex.BekolleBonami.DyadicOscillation

import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.Basic

/-!
# Pointwise Dyadic Rubio de Francia Iteration and Interpolation Bounds

This module establishes the Marcinkiewicz-interpolated dyadic maximal bounds on restricted
weighted spaces $L^p(\Omega, u_0\,dA)$
(`Complex.lintegral_dyadicBekolleBonamiMaximal_rpow_le_of_Bp`),
power and monotonicity properties of $B_{p,\mathcal{D}(\alpha),\Omega}$, and the constructive
Rubio de Francia iteration series `Complex.rfSeries` used in `DyadicExtension`.

## Main declarations

* `Complex.isDyadicBekolleBonamiBp_rpow_of_lt_one`, `Complex.isDyadicBekolleBonamiBp_mono_p`,
  `Complex.IsDyadicBekolleBonamiBp.dual_general`: power, monotonicity in $p$, and restricted
  duality for `IsDyadicBekolleBonamiBp`.
* `Complex.lintegral_dyadicBekolleBonamiMaximal_rpow_le_of_Bp`: Marcinkiewicz-interpolated
  weighted $L^p(\Omega)$ bound for `dyadicBekolleBonamiMaximal`.
* `Complex.rfConstReal`, `Complex.rfOp`, `Complex.rfSeries`, `Complex.measurable_rfSeries_prod`,
  `Complex.rfSeries_props`: constructive Rubio de Francia dualizing weight series for
  $1 < p \le 2$, with pointwise top-half oscillation, $L^{p'}(\Omega)$ norm control, and
  joint $(\alpha, z)$ measurability.
-/

@[expose] public section

namespace Complex

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

/-! ### 1. Restricted $B_p$ power, duality, monotonicity, and Marcinkiewicz interpolation -/

/-- Raising a `B_{p, D(α), Ω}` weight to power `δ ∈ (0, 1)` gives `B_{δ p + 1 - δ, D(α), Ω}`. -/
lemma isDyadicBekolleBonamiBp_rpow_of_lt_one {α : ℝ} {Ω : Set ℂ}
    (hΩ_meas : MeasurableSet Ω) {p : ℝ} {w : ℂ → ℝ≥0∞}
    (hw : IsDyadicBekolleBonamiBp α Ω p w) (hw_meas : Measurable w)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let p₁ := δ * p + (1 - δ)
    IsDyadicBekolleBonamiBp α Ω p₁ (fun z ↦ w z ^ δ) ∧
      dyadicBekolleBonamiChar α Ω p₁ (fun z ↦ w z ^ δ) ≤
        dyadicBekolleBonamiChar α Ω p w ^ δ := by
  intro p₁
  obtain ⟨hp, hw_ae, hw_int, hchar⟩ := isDyadicBekolleBonamiBp_iff.mp hw
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp₁_sub : p₁ - 1 = δ * (p - 1) := by dsimp [p₁]; ring
  have hp₁ : 1 < p₁ := by linarith [mul_pos hδ0 hp1]
  have hconj : (1 / δ).HolderConjugate (1 / (1 - δ)) :=
    Real.holderConjugate_iff.mpr ⟨(one_lt_div hδ0).mpr (by linarith), by
      have : (0 : ℝ) < 1 - δ := sub_pos.mpr hδ1
      field_simp; ring⟩
  have hholder : ∀ (E : Set ℂ), MeasurableSet E →
      ∫⁻ z in E, w z ^ δ ∂diskArea ≤
        (∫⁻ z in E, w z ∂diskArea) ^ δ * diskArea E ^ (1 - δ) := fun E _ ↦ by
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (diskArea.restrict E) hconj
      (hw_meas.pow_const δ).aemeasurable
      (aemeasurable_const : AEMeasurable (fun _ : ℂ ↦ (1 : ℝ≥0∞)) (diskArea.restrict E))
    simp only [Pi.mul_apply, mul_one, one_div_one_div, ENNReal.one_rpow, setLIntegral_one,
      ← ENNReal.rpow_mul, mul_one_div_cancel hδ0.ne', ENNReal.rpow_one] at h1
    exact h1
  have hwδ_int : ∫⁻ z in Ω, w z ^ δ ∂diskArea < ∞ :=
    (hholder Ω hΩ_meas).trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hδ0.le hw_int.ne)
      (ENNReal.rpow_lt_top_of_nonneg (sub_pos.mpr hδ1).le (measure_ne_top diskArea Ω)))
  have hchar_le : dyadicBekolleBonamiChar α Ω p₁ (fun z ↦ w z ^ δ) ≤
      dyadicBekolleBonamiChar α Ω p w ^ δ := by
    rw [dyadicBekolleBonamiChar_def]
    refine iSup₂_le fun n k ↦ iSup_le fun hk ↦ ?_
    set S := dyadicSquare α n k
    set E := S ∩ Ω
    have hS0 : diskArea S ≠ 0 := (diskArea_dyadicSquare_pos α n k).ne'
    have hStop : diskArea S ≠ ∞ := diskArea_dyadicSquare_ne_top α n k
    have havg1 : (diskArea S)⁻¹ * ∫⁻ z in E, w z ^ δ ∂diskArea ≤
        ((diskArea S)⁻¹ * ∫⁻ z in E, w z ∂diskArea) ^ δ := by
      have hE_le : diskArea E ^ (1 - δ) ≤ diskArea S ^ (1 - δ) :=
        ENNReal.rpow_le_rpow (measure_mono inter_subset_left) (sub_pos.mpr hδ1).le
      have hsplit : (diskArea S)⁻¹ = (diskArea S)⁻¹ ^ δ * (diskArea S)⁻¹ ^ (1 - δ) := by
        rw [← ENNReal.rpow_add _ _ (ENNReal.inv_ne_zero.mpr hStop) (ENNReal.inv_ne_top.mpr hS0),
          add_sub_cancel, ENNReal.rpow_one]
      calc (diskArea S)⁻¹ * ∫⁻ z in E, w z ^ δ ∂diskArea
          ≤ (diskArea S)⁻¹ * ((∫⁻ z in E, w z ∂diskArea) ^ δ * diskArea E ^ (1 - δ)) :=
            mul_le_mul_right (hholder E (measurableSet_dyadicSquare.inter hΩ_meas)) _
        _ ≤ (diskArea S)⁻¹ * ((∫⁻ z in E, w z ∂diskArea) ^ δ * diskArea S ^ (1 - δ)) := by
            gcongr
        _ = ((diskArea S)⁻¹ ^ δ * (∫⁻ z in E, w z ∂diskArea) ^ δ) *
              ((diskArea S)⁻¹ ^ (1 - δ) * diskArea S ^ (1 - δ)) := by
            nth_rw 1 [hsplit]; ring
        _ = ((diskArea S)⁻¹ * ∫⁻ z in E, w z ∂diskArea) ^ δ := by
            rw [← ENNReal.mul_rpow_of_nonneg _ _ (sub_pos.mpr hδ1).le,
              ENNReal.inv_mul_cancel hS0 hStop, ENNReal.one_rpow, mul_one,
              ENNReal.mul_rpow_of_nonneg _ _ hδ0.le]
    have havg2 : ((diskArea S)⁻¹ *
          ∫⁻ ζ in E, (w ζ ^ δ) ^ (-1 / (p₁ - 1)) ∂diskArea) ^ (p₁ - 1) =
        (((diskArea S)⁻¹ * ∫⁻ ζ in E, w ζ ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1)) ^ δ := by
      have hexp : ∀ ζ, (w ζ ^ δ) ^ (-1 / (p₁ - 1)) = w ζ ^ (-1 / (p - 1)) := fun ζ ↦ by
        rw [← ENNReal.rpow_mul, hp₁_sub, show δ * (-1 / (δ * (p - 1))) = -1 / (p - 1) by
          field_simp]
      simp_rw [hexp]
      rw [hp₁_sub, mul_comm δ (p - 1), ENNReal.rpow_mul]
    calc ((diskArea S)⁻¹ * ∫⁻ z in E, w z ^ δ ∂diskArea) *
          ((diskArea S)⁻¹ * ∫⁻ ζ in E, (w ζ ^ δ) ^ (-1 / (p₁ - 1)) ∂diskArea) ^ (p₁ - 1)
        ≤ ((diskArea S)⁻¹ * ∫⁻ z in E, w z ∂diskArea) ^ δ *
            (((diskArea S)⁻¹ * ∫⁻ ζ in E, w ζ ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1)) ^ δ := by
          rw [havg2]; gcongr
      _ = (((diskArea S)⁻¹ * ∫⁻ z in E, w z ∂diskArea) *
            ((diskArea S)⁻¹ * ∫⁻ ζ in E, w ζ ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1)) ^ δ := by
          rw [← ENNReal.mul_rpow_of_nonneg _ _ hδ0.le]
      _ ≤ dyadicBekolleBonamiChar α Ω p w ^ δ := by
          refine ENNReal.rpow_le_rpow ?_ hδ0.le
          rw [dyadicBekolleBonamiChar_def]
          exact le_iSup₂_of_le n k (le_iSup_of_le hk le_rfl)
  refine ⟨⟨hp₁, hw_ae.mono fun _ hz ↦ ⟨ENNReal.rpow_pos hz.1 hz.2.ne,
    ENNReal.rpow_lt_top_of_nonneg hδ0.le hz.2.ne⟩, hwδ_int,
    hchar_le.trans_lt (ENNReal.rpow_lt_top_of_nonneg hδ0.le hchar.ne)⟩, hchar_le⟩

/-- Restricted duality for `IsDyadicBekolleBonamiBp α Ω`. -/
lemma IsDyadicBekolleBonamiBp.dual_general {α : ℝ} {Ω : Set ℂ}
    (hΩ_meas : MeasurableSet Ω) (hΩ_sub : Ω ⊆ ball (0 : ℂ) 1) (hΩ_pos : 0 < diskArea Ω)
    {p : ℝ} {w : ℂ → ℝ≥0∞} (hw : IsDyadicBekolleBonamiBp α Ω p w) (hw_meas : Measurable w) :
    IsDyadicBekolleBonamiBp α Ω (p / (p - 1)) (fun z ↦ w z ^ (-1 / (p - 1))) := by
  obtain ⟨hp, hw_ae, _, hchar⟩ := isDyadicBekolleBonamiBp_iff.mp hw
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  refine ⟨(one_lt_div hp1).mpr (by linarith), hw_ae.mono fun _ h ↦ ⟨ENNReal.rpow_pos h.1 h.2.ne,
      (ENNReal.rpow_ne_top_of_ne_zero h.1.ne' h.2.ne).lt_top⟩, ?_, ?_⟩
  · have h0 : ((diskArea (dyadicSquare α 0 0))⁻¹ *
          ∫⁻ z in dyadicSquare α 0 0 ∩ Ω, w z ∂diskArea) *
        ((diskArea (dyadicSquare α 0 0))⁻¹ *
          ∫⁻ ζ in dyadicSquare α 0 0 ∩ Ω, w ζ ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1) < ∞ :=
      (by rw [dyadicBekolleBonamiChar_def]
          exact le_iSup₂_of_le 0 0 (le_iSup_of_le (by norm_num) le_rfl) : _ ≤ _).trans_lt hchar
    rw [dyadicSquare_zero_zero, Set.inter_eq_right.mpr hΩ_sub, diskArea_ball, inv_one,
      one_mul, one_mul] at h0
    have hW_pos := setLIntegral_pos_of_ae_pos_mem hΩ_meas hΩ_pos hw_meas
      (hw_ae.mono fun _ h ↦ h.1)
    by_contra htop; push Not at htop
    rw [top_le_iff.mp htop, ENNReal.top_rpow_of_pos hp1, ENNReal.mul_top hW_pos.ne'] at h0
    exact lt_irrefl _ h0
  · rw [dyadicBekolleBonamiChar_dual α Ω hp w]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hchar.ne

/-- Any upper bound `ENNReal.ofReal B` on `dyadicBekolleBonamiChar` over positive-area `Ω`
forces `0 < B`. -/
lemma dyadicBekolleBonamiBp_B_pos {α : ℝ} {Ω : Set ℂ}
    (hΩ_meas : MeasurableSet Ω) (hΩ_sub : Ω ⊆ ball (0 : ℂ) 1) (hΩ_pos : 0 < diskArea Ω)
    {p : ℝ} {w : ℂ → ℝ≥0∞} (hw : IsDyadicBekolleBonamiBp α Ω p w) (hw_meas : Measurable w)
    {B : ℝ} (hB : dyadicBekolleBonamiChar α Ω p w ≤ ENNReal.ofReal B) : 0 < B := by
  obtain ⟨hp, hw_ae, _, _⟩ := isDyadicBekolleBonamiBp_iff.mp hw
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h0 : (∫⁻ z in Ω, w z ∂diskArea) *
      (∫⁻ ζ in Ω, w ζ ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1) ≤ ENNReal.ofReal B := by
    refine le_trans ?_ hB
    rw [dyadicBekolleBonamiChar_def]
    refine le_iSup₂_of_le 0 0 (le_iSup_of_le one_pos ?_)
    rw [dyadicSquare_zero_zero, Set.inter_eq_right.mpr hΩ_sub, diskArea_ball, inv_one,
      one_mul, one_mul]
  have h1 := setLIntegral_pos_of_ae_pos_mem hΩ_meas hΩ_pos hw_meas (hw_ae.mono fun _ h ↦ h.1)
  have h2 := setLIntegral_pos_of_ae_pos_mem hΩ_meas hΩ_pos (hw_meas.pow_const (-1 / (p - 1)))
    (hw_ae.mono fun u h ↦ ENNReal.rpow_pos h.1 h.2.ne)
  have hpos : 0 < (∫⁻ z in Ω, w z ∂diskArea) *
      (∫⁻ ζ in Ω, w ζ ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1) :=
    ENNReal.mul_pos h1.ne' (ENNReal.rpow_pos h2
      (isDyadicBekolleBonamiBp_iff.mp (hw.dual_general hΩ_meas hΩ_sub hΩ_pos hw_meas)).2.2.1.ne).ne'
  exact ENNReal.ofReal_pos.mp (hpos.trans_le h0)

/-- Weighted $L^p(\Omega, u_0\,dA)$ boundedness of `dyadicBekolleBonamiMaximal α Ω` from
`u₀ ∈ B_{p₁, D(α), Ω}` (`p₁ < p`) via Marcinkiewicz interpolation. -/
lemma lintegral_dyadicBekolleBonamiMaximal_rpow_le_of_Bp {α : ℝ} {Ω : Set ℂ}
    (hΩ_meas : MeasurableSet Ω) {p p₁ : ℝ} (hp₁ : 1 < p₁) (hp₁_lt : p₁ < p)
    {u₀ : ℂ → ℝ≥0∞} (hu₀_meas : Measurable u₀) (hu₀ : IsDyadicBekolleBonamiBp α Ω p₁ u₀)
    {B₁ : ℝ≥0∞} (hB₁ : dyadicBekolleBonamiChar α Ω p₁ u₀ ≤ B₁)
    {f : ℂ → ℝ≥0∞} (hf_meas : Measurable f) :
    ∫⁻ z in Ω, dyadicBekolleBonamiMaximal α Ω f z ^ p * u₀ z ∂diskArea ≤
      ENNReal.ofReal (p * (2 : ℝ) ^ p / (p - p₁)) * B₁ *
        ∫⁻ z in Ω, f z ^ p * u₀ z ∂diskArea := by
  have hp₁0 : 0 < p₁ := zero_lt_one.trans hp₁
  have hp0 : 0 < p := hp₁0.trans hp₁_lt
  let ν : Measure ℂ := (diskArea.restrict Ω).withDensity u₀
  let r : ℝ := p / p₁
  have hr : 1 < r := (one_lt_div hp₁0).mpr hp₁_lt
  let c₀ : ℝ := (2 : ℝ) ^ (-p₁)
  have hc₀ : 0 < c₀ := by positivity
  let u : ℂ → ℝ≥0∞ := fun z ↦ dyadicBekolleBonamiMaximal α Ω f z ^ p₁
  let F : ℂ → ℝ≥0∞ := fun z ↦ f z ^ p₁
  have hu_meas : Measurable u := (measurable_dyadicBekolleBonamiMaximal α hΩ_meas f).pow_const p₁
  have hF_meas : Measurable F := hf_meas.pow_const p₁
  have hweak : ∀ t : ℝ, 0 < t → ENNReal.ofReal t * ν {y | ENNReal.ofReal t < u y} ≤
      (ENNReal.ofReal ((2 : ℝ) ^ p₁) * B₁) *
        ∫⁻ x in {x | ENNReal.ofReal (c₀ * t) < F x}, F x ∂ν := fun t ht ↦ by
    let s : ℝ := t ^ (1 / p₁) / 2
    have hs : 0 < s := by positivity
    have hs_pow : s ^ p₁ = c₀ * t := by
      dsimp [s, c₀]
      rw [div_eq_mul_inv, Real.mul_rpow (Real.rpow_nonneg ht.le _) (by positivity),
        ← Real.rpow_mul ht.le, one_div_mul_cancel hp₁0.ne', Real.rpow_one,
        Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), mul_comm]
    let S_cut : Set ℂ := {x | ENNReal.ofReal s < f x}
    have hS_cut : MeasurableSet S_cut := measurableSet_lt measurable_const hf_meas
    let f₁ : ℂ → ℝ≥0∞ := S_cut.indicator f
    let f₂ : ℂ → ℝ≥0∞ := S_cutᶜ.indicator f
    have hf₁_meas : Measurable f₁ := hf_meas.indicator hS_cut
    have hf_eq : f = f₁ + f₂ := by
      ext x; by_cases hx : x ∈ S_cut <;> simp [f₁, f₂, hx]
    have hf₂_le : ∀ z, dyadicBekolleBonamiMaximal α Ω f₂ z ≤ ENNReal.ofReal s := fun z ↦ by
      rw [dyadicBekolleBonamiMaximal_def]
      refine iSup₂_le fun n k ↦ iSup₂_le fun _ _ ↦ ?_
      have hpt : ∀ x, f₂ x ≤ ENNReal.ofReal s := fun x ↦ by
        by_cases hx : x ∈ S_cut
        · simp [f₂, hx]
        · simpa [f₂, hx] using le_of_not_gt hx
      calc (diskArea (dyadicSquare α n k))⁻¹ * ∫⁻ x in dyadicSquare α n k ∩ Ω, f₂ x ∂diskArea
          ≤ (diskArea (dyadicSquare α n k))⁻¹ *
              ∫⁻ _ in dyadicSquare α n k ∩ Ω, ENNReal.ofReal s ∂diskArea :=
            mul_le_mul_right (setLIntegral_mono' (measurableSet_dyadicSquare.inter hΩ_meas)
              fun x _ ↦ hpt x) _
        _ = (diskArea (dyadicSquare α n k))⁻¹ *
              (ENNReal.ofReal s * diskArea (dyadicSquare α n k ∩ Ω)) := by
            rw [setLIntegral_const]
        _ ≤ (diskArea (dyadicSquare α n k))⁻¹ *
              (ENNReal.ofReal s * diskArea (dyadicSquare α n k)) :=
            mul_le_mul_right (mul_le_mul_right (measure_mono inter_subset_left) _) _
        _ = ENNReal.ofReal s := by
            rw [mul_left_comm, ENNReal.inv_mul_cancel (diskArea_dyadicSquare_pos α n k).ne'
              (diskArea_dyadicSquare_ne_top α n k), mul_one]
    have hsub_set : {y | ENNReal.ofReal t < u y} ∩ Ω ⊆
        {z ∈ Ω | ENNReal.ofReal s < dyadicBekolleBonamiMaximal α Ω f₁ z} := fun z ⟨hzu, hzΩ⟩ ↦ by
      refine ⟨hzΩ, ?_⟩
      have hpow_lt : ENNReal.ofReal (t ^ (1 / p₁)) < dyadicBekolleBonamiMaximal α Ω f z := by
        rw [← ENNReal.ofReal_rpow_of_pos ht]
        have hrpow := ENNReal.rpow_lt_rpow hzu (by positivity : 0 < 1 / p₁)
        rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp₁0.ne', ENNReal.rpow_one] at hrpow
      have hadd : dyadicBekolleBonamiMaximal α Ω f z ≤
          dyadicBekolleBonamiMaximal α Ω f₁ z + ENNReal.ofReal s := by
        rw [hf_eq]
        exact (dyadicBekolleBonamiMaximal_add_le hf₁_meas.aemeasurable.restrict z).trans
          (add_le_add le_rfl (hf₂_le z))
      have h2s : ENNReal.ofReal (t ^ (1 / p₁)) = ENNReal.ofReal s + ENNReal.ofReal s := by
        rw [← ENNReal.ofReal_add hs.le hs.le]
        congr 1; dsimp [s]; ring
      rw [h2s] at hpow_lt
      by_contra! hle
      exact hpow_lt.not_ge (hadd.trans (add_le_add hle le_rfl))
    have hν_set : ν {y | ENNReal.ofReal t < u y} ≤
        ∫⁻ z in {z ∈ Ω | ENNReal.ofReal s < dyadicBekolleBonamiMaximal α Ω f₁ z},
          u₀ z ∂diskArea := by
      have hmeas_u : MeasurableSet {y | ENNReal.ofReal t < u y} :=
        measurableSet_lt measurable_const hu_meas
      rw [withDensity_apply _ hmeas_u, Measure.restrict_restrict hmeas_u]
      exact lintegral_mono_set hsub_set
    have hsuper :=
      hu₀.lintegral_dyadicBekolleBonamiMaximal_superlevel_le hΩ_meas hu₀_meas hs hf₁_meas
    have hF_cut : {x | ENNReal.ofReal (c₀ * t) < F x} = S_cut := by
      ext x
      simp only [mem_ofPred_eq, F, S_cut, ← hs_pow, ← ENNReal.ofReal_rpow_of_pos hs]
      exact ENNReal.rpow_lt_rpow_iff hp₁0
    have hF_int : ∫⁻ x in Ω, f₁ x ^ p₁ * u₀ x ∂diskArea =
        ∫⁻ x in {x | ENNReal.ofReal (c₀ * t) < F x}, F x ∂ν := by
      rw [hF_cut, restrict_withDensity hS_cut,
        lintegral_withDensity_eq_lintegral_mul _ hu₀_meas hF_meas,
        Measure.restrict_restrict hS_cut, ← lintegral_indicator (hS_cut.inter hΩ_meas)]
      have heq : ∫⁻ x in Ω, f₁ x ^ p₁ * u₀ x ∂diskArea =
          ∫⁻ x, (S_cut ∩ Ω).indicator (fun x ↦ u₀ x * F x) x ∂diskArea := by
        rw [← lintegral_indicator hΩ_meas]
        refine lintegral_congr fun x ↦ ?_
        by_cases hxΩ : x ∈ Ω <;> by_cases hxs : x ∈ S_cut
        · simp [f₁, F, hxΩ, hxs, mul_comm]
        · simp [f₁, hxΩ, hxs, ENNReal.zero_rpow_of_pos hp₁0]
        · simp [hxΩ, hxs]
        · simp [hxΩ, hxs]
      exact heq
    have ht_eq : ENNReal.ofReal t * (ENNReal.ofReal s) ^ (-p₁) = ENNReal.ofReal ((2 : ℝ) ^ p₁) := by
      have hsp : (ENNReal.ofReal s) ^ (-p₁) = ENNReal.ofReal (s ^ (-p₁)) :=
        ENNReal.ofReal_rpow_of_pos hs
      rw [hsp, Real.rpow_neg hs.le, hs_pow, ← ENNReal.ofReal_mul ht.le]
      congr 1; dsimp [c₀]
      rw [Real.rpow_neg (by norm_num)]; field_simp
    calc ENNReal.ofReal t * ν {y | ENNReal.ofReal t < u y}
        ≤ ENNReal.ofReal t * (dyadicBekolleBonamiChar α Ω p₁ u₀ * (ENNReal.ofReal s) ^ (-p₁) *
            ∫⁻ x in Ω, f₁ x ^ p₁ * u₀ x ∂diskArea) :=
          mul_le_mul_right (hν_set.trans hsuper) _
      _ = (ENNReal.ofReal t * (ENNReal.ofReal s) ^ (-p₁)) * dyadicBekolleBonamiChar α Ω p₁ u₀ *
            ∫⁻ x in Ω, f₁ x ^ p₁ * u₀ x ∂diskArea := by ring
      _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ p₁) * B₁) *
            ∫⁻ x in {x | ENNReal.ofReal (c₀ * t) < F x}, F x ∂ν := by
          rw [ht_eq, hF_int]; gcongr
  have hinterp := TauCeti.lintegral_rpow_le_of_mul_meas_ofReal_lt_le hF_meas.aemeasurable
    hu_meas.aemeasurable hr hc₀ hweak
  have hL : ∫⁻ y, u y ^ r ∂ν =
      ∫⁻ z in Ω, dyadicBekolleBonamiMaximal α Ω f z ^ p * u₀ z ∂diskArea := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hu₀_meas (hu_meas.pow_const r)]
    refine setLIntegral_congr_fun hΩ_meas fun z _ ↦ ?_
    dsimp [u, r]; rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp₁0.ne', mul_comm]
  have hR : ∫⁻ x, F x ^ r ∂ν = ∫⁻ z in Ω, f z ^ p * u₀ z ∂diskArea := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hu₀_meas (hF_meas.pow_const r)]
    refine setLIntegral_congr_fun hΩ_meas fun z _ ↦ ?_
    dsimp [F, r]; rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp₁0.ne', mul_comm]
  have hC : ENNReal.ofReal (r * c₀ ^ (1 - r) / (r - 1)) * (ENNReal.ofReal ((2 : ℝ) ^ p₁) * B₁) =
      ENNReal.ofReal (p * (2 : ℝ) ^ p / (p - p₁)) * B₁ := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    dsimp [r, c₀]
    have hpow : ((2 : ℝ) ^ (-p₁)) ^ (1 - p / p₁) * (2 : ℝ) ^ p₁ = (2 : ℝ) ^ p := by
      rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; field_simp; ring
    calc (p / p₁) * ((2 : ℝ) ^ (-p₁)) ^ (1 - p / p₁) / (p / p₁ - 1) * (2 : ℝ) ^ p₁
        = ((p / p₁) / (p / p₁ - 1)) * (((2 : ℝ) ^ (-p₁)) ^ (1 - p / p₁) * (2 : ℝ) ^ p₁) := by
          ring
      _ = (p / (p - p₁)) * (2 : ℝ) ^ p := by rw [hpow]; congr 1; field_simp
      _ = p * (2 : ℝ) ^ p / (p - p₁) := by ring
  rwa [hL, hR, hC] at hinterp

/-- Monotonicity of `IsDyadicBekolleBonamiBp α Ω p w` in the exponent `p`. -/
lemma isDyadicBekolleBonamiBp_mono_p {α : ℝ} {Ω : Set ℂ}
    {p₁ p₂ : ℝ} (hp₁ : 1 < p₁) (hp₁₂ : p₁ ≤ p₂) {w : ℂ → ℝ≥0∞}
    (hw : IsDyadicBekolleBonamiBp α Ω p₁ w) (hw_meas : Measurable w) :
    IsDyadicBekolleBonamiBp α Ω p₂ w ∧
      dyadicBekolleBonamiChar α Ω p₂ w ≤ dyadicBekolleBonamiChar α Ω p₁ w := by
  obtain ⟨_, hw_ae, hw_int, hchar⟩ := isDyadicBekolleBonamiBp_iff.mp hw
  have hp₁1 : 0 < p₁ - 1 := sub_pos.mpr hp₁
  have hp₂ : 1 < p₂ := hp₁.trans_le hp₁₂
  have hp₂1 : 0 < p₂ - 1 := sub_pos.mpr hp₂
  have hchar_le : dyadicBekolleBonamiChar α Ω p₂ w ≤ dyadicBekolleBonamiChar α Ω p₁ w := by
    rcases eq_or_lt_of_le hp₁₂ with rfl | hp_lt
    · exact le_rfl
    · set θ : ℝ := (p₁ - 1) / (p₂ - 1)
      have hθ0 : 0 < θ := div_pos hp₁1 hp₂1
      have hθ1 : θ < 1 := (div_lt_one hp₂1).mpr (by linarith)
      have hconj : (1 / θ).HolderConjugate (1 / (1 - θ)) :=
        Real.holderConjugate_iff.mpr ⟨(one_lt_div hθ0).mpr (by linarith), by
          have : (0 : ℝ) < 1 - θ := sub_pos.mpr hθ1; field_simp; ring⟩
      rw [dyadicBekolleBonamiChar_def]
      refine iSup₂_le fun n k ↦ iSup_le fun hk ↦ ?_
      set S := dyadicSquare α n k; set E := S ∩ Ω
      have hS0 : diskArea S ≠ 0 := (diskArea_dyadicSquare_pos α n k).ne'
      have hStop : diskArea S ≠ ∞ := diskArea_dyadicSquare_ne_top α n k
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (diskArea.restrict E) hconj
        (hw_meas.pow_const (-1 / (p₂ - 1))).aemeasurable
        (aemeasurable_const : AEMeasurable (fun _ : ℂ ↦ (1 : ℝ≥0∞)) (diskArea.restrict E))
      simp only [Pi.mul_apply, mul_one, one_div_one_div, ENNReal.one_rpow, setLIntegral_one,
        ← ENNReal.rpow_mul,
        show (-1 / (p₂ - 1)) * (1 / θ) = -1 / (p₁ - 1) by dsimp [θ]; field_simp] at hhold
      have hpow2 : ((diskArea S)⁻¹ * ∫⁻ ζ in E, w ζ ^ (-1 / (p₂ - 1)) ∂diskArea) ^ (p₂ - 1) ≤
          ((diskArea S)⁻¹ * ∫⁻ ζ in E, w ζ ^ (-1 / (p₁ - 1)) ∂diskArea) ^ (p₁ - 1) := by
        have hsplit : (diskArea S)⁻¹ = (diskArea S)⁻¹ ^ θ * (diskArea S)⁻¹ ^ (1 - θ) := by
          rw [← ENNReal.rpow_add _ _ (ENNReal.inv_ne_zero.mpr hStop) (ENNReal.inv_ne_top.mpr hS0),
            add_sub_cancel, ENNReal.rpow_one]
        have hE_le : diskArea E ^ (1 - θ) ≤ diskArea S ^ (1 - θ) :=
          ENNReal.rpow_le_rpow (measure_mono (inter_subset_left : E ⊆ S)) (sub_pos.mpr hθ1).le
        have havg : (diskArea S)⁻¹ * ∫⁻ ζ in E, w ζ ^ (-1 / (p₂ - 1)) ∂diskArea ≤
            ((diskArea S)⁻¹ * ∫⁻ ζ in E, w ζ ^ (-1 / (p₁ - 1)) ∂diskArea) ^ θ := by
          calc (diskArea S)⁻¹ * ∫⁻ ζ in E, w ζ ^ (-1 / (p₂ - 1)) ∂diskArea
              ≤ (diskArea S)⁻¹ * ((∫⁻ ζ in E, w ζ ^ (-1 / (p₁ - 1)) ∂diskArea) ^ θ *
                  diskArea E ^ (1 - θ)) := mul_le_mul_right hhold _
            _ ≤ (diskArea S)⁻¹ * ((∫⁻ ζ in E, w ζ ^ (-1 / (p₁ - 1)) ∂diskArea) ^ θ *
                  diskArea S ^ (1 - θ)) := by gcongr
            _ = ((diskArea S)⁻¹ ^ θ * (∫⁻ ζ in E, w ζ ^ (-1 / (p₁ - 1)) ∂diskArea) ^ θ) *
                  ((diskArea S)⁻¹ ^ (1 - θ) * diskArea S ^ (1 - θ)) := by
                nth_rw 1 [hsplit]; ring
            _ = ((diskArea S)⁻¹ * ∫⁻ ζ in E, w ζ ^ (-1 / (p₁ - 1)) ∂diskArea) ^ θ := by
                rw [← ENNReal.mul_rpow_of_nonneg _ _ (sub_pos.mpr hθ1).le,
                  ENNReal.inv_mul_cancel hS0 hStop, ENNReal.one_rpow, mul_one,
                  ENNReal.mul_rpow_of_nonneg _ _ hθ0.le]
        have hr := ENNReal.rpow_le_rpow havg hp₂1.le
        rwa [← ENNReal.rpow_mul, show θ * (p₂ - 1) = p₁ - 1 by dsimp [θ]; field_simp] at hr
      calc ((diskArea S)⁻¹ * ∫⁻ z in E, w z ∂diskArea) *
            ((diskArea S)⁻¹ * ∫⁻ ζ in E, w ζ ^ (-1 / (p₂ - 1)) ∂diskArea) ^ (p₂ - 1)
          ≤ ((diskArea S)⁻¹ * ∫⁻ z in E, w z ∂diskArea) *
              ((diskArea S)⁻¹ * ∫⁻ ζ in E, w ζ ^ (-1 / (p₁ - 1)) ∂diskArea) ^ (p₁ - 1) := by
            gcongr
        _ ≤ dyadicBekolleBonamiChar α Ω p₁ w := by
            rw [dyadicBekolleBonamiChar_def]; exact le_iSup₂_of_le n k (le_iSup_of_le hk le_rfl)
  refine ⟨⟨hp₂, hw_ae, hw_int, hchar_le.trans_lt hchar⟩, hchar_le⟩

/-- Explicit Rubio de Francia operator norm bound on $L^{p'}(\Omega)$ in terms of `p`, `q`,
and the `B_p` bound `B`. -/
noncomputable def rfConstReal (p q B : ℝ) : ℝ :=
  let δ := (3 * q + 1) / (4 * q)
  let p' := p / (p - 1)
  let p₁ := δ * p + (1 - δ)
  let r₁ := δ * p' + (1 - δ)
  let Bpos := max B 0
  let K₁ := (p' * (2 : ℝ) ^ p' / (p' - r₁)) * Bpos ^ (δ / (p - 1))
  let K₂ := (p * (2 : ℝ) ^ p / (p - p₁)) * Bpos ^ δ
  max 1 (K₁ ^ (1 / p') + K₂ ^ (1 / p'))

/-- Definitional unfolding of `rfConstReal`. -/
lemma rfConstReal_def (p q B : ℝ) :
    rfConstReal p q B =
      let δ := (3 * q + 1) / (4 * q)
      let p' := p / (p - 1)
      let p₁ := δ * p + (1 - δ)
      let r₁ := δ * p' + (1 - δ)
      let Bpos := max B 0
      let K₁ := (p' * (2 : ℝ) ^ p' / (p' - r₁)) * Bpos ^ (δ / (p - 1))
      let K₂ := (p * (2 : ℝ) ^ p / (p - p₁)) * Bpos ^ δ
      max 1 (K₁ ^ (1 / p') + K₂ ^ (1 / p')) := rfl

lemma one_le_rfConstReal (p q B : ℝ) : 1 ≤ rfConstReal p q B := le_max_left _ _

lemma rfConstReal_mono {p q B₁ B₂ : ℝ} (hp : 1 < p) (hq : 1 < q) (hB : B₁ ≤ B₂) :
    rfConstReal p q B₁ ≤ rfConstReal p q B₂ := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hδ0 : 0 ≤ (3 * q + 1) / (4 * q) := by positivity
  have hp'0 : 0 < p / (p - 1) := by positivity
  have hBpos : max B₁ 0 ≤ max B₂ 0 := max_le_max hB le_rfl
  have hp_sub : 0 ≤ p * (2 : ℝ) ^ p / (p - ((3 * q + 1) / (4 * q) * p +
      (1 - (3 * q + 1) / (4 * q)))) := by
    have hδ1 : (3 * q + 1) / (4 * q) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have : (3 * q + 1) / (4 * q) * p + (1 - (3 * q + 1) / (4 * q)) < p := by nlinarith
    exact div_nonneg (by positivity) (sub_pos.mpr this).le
  have hp'_sub : 0 ≤ p / (p - 1) * (2 : ℝ) ^ (p / (p - 1)) /
      (p / (p - 1) - ((3 * q + 1) / (4 * q) * (p / (p - 1)) +
        (1 - (3 * q + 1) / (4 * q)))) := by
    have hp'1 : 1 < p / (p - 1) := (one_lt_div hp1).mpr (by linarith)
    have hδ1 : (3 * q + 1) / (4 * q) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have : (3 * q + 1) / (4 * q) * (p / (p - 1)) + (1 - (3 * q + 1) / (4 * q)) < p / (p - 1) := by
      nlinarith
    exact div_nonneg (by positivity) (sub_pos.mpr this).le
  refine max_le_max le_rfl (add_le_add ?_ ?_)
  · exact Real.rpow_le_rpow (mul_nonneg hp'_sub (Real.rpow_nonneg (le_max_right _ _) _))
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (le_max_right _ _) hBpos (div_nonneg hδ0 hp1.le)) hp'_sub)
      (by positivity)
  · exact Real.rpow_le_rpow (mul_nonneg hp_sub (Real.rpow_nonneg (le_max_right _ _) _))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_max_right _ _) hBpos hδ0) hp_sub)
      (by positivity)

private lemma measurable_rfConstReal (p q : ℝ) : Measurable (rfConstReal p q) := by
  have hm1 : Measurable (fun B : ℝ ↦ (max B 0) ^ (((3 * q + 1) / (4 * q)) / (p - 1))) :=
    (measurable_id.max measurable_const).pow_const _
  have hm2 : Measurable (fun B : ℝ ↦ (max B 0) ^ ((3 * q + 1) / (4 * q))) :=
    (measurable_id.max measurable_const).pow_const _
  exact measurable_const.max
    (((hm1.const_mul _).pow_const _).add ((hm2.const_mul _).pow_const _))

/-- Pointwise Rubio de Francia operator for `1 < p ≤ 2` and `w^q ∈ B_{p, D(α), Ω}`. -/
noncomputable def rfOp (α : ℝ) (Ω : Set ℂ) (p q : ℝ) (w g : ℂ → ℝ≥0∞)
    (z : ℂ) : ℝ≥0∞ :=
  let δ := (3 * q + 1) / (4 * q)
  w z ^ (-(δ * q / p)) *
      dyadicBekolleBonamiMaximal α Ω (fun u ↦ g u * w u ^ (δ * q / p)) z +
    w z ^ (δ * q * (p - 1) / p) *
      (dyadicBekolleBonamiMaximal α Ω
        (fun u ↦ g u ^ (1 / (p - 1)) * w u ^ (-(δ * q / p))) z) ^ (p - 1)

/-- Definitional unfolding of `rfOp`. -/
lemma rfOp_def (α : ℝ) (Ω : Set ℂ) (p q : ℝ) (w g : ℂ → ℝ≥0∞) :
    rfOp α Ω p q w g = fun z ↦
      let δ := (3 * q + 1) / (4 * q)
      w z ^ (-(δ * q / p)) *
          dyadicBekolleBonamiMaximal α Ω (fun u ↦ g u * w u ^ (δ * q / p)) z +
        w z ^ (δ * q * (p - 1) / p) *
          (dyadicBekolleBonamiMaximal α Ω
            (fun u ↦ g u ^ (1 / (p - 1)) * w u ^ (-(δ * q / p))) z) ^ (p - 1) := rfl

/-- Pointwise evaluation formula for `rfOp`. -/
lemma rfOp_apply (α : ℝ) (Ω : Set ℂ) (p q : ℝ) (w g : ℂ → ℝ≥0∞) (z : ℂ) :
    rfOp α Ω p q w g z =
      let δ := (3 * q + 1) / (4 * q)
      w z ^ (-(δ * q / p)) *
          dyadicBekolleBonamiMaximal α Ω (fun u ↦ g u * w u ^ (δ * q / p)) z +
        w z ^ (δ * q * (p - 1) / p) *
          (dyadicBekolleBonamiMaximal α Ω
            (fun u ↦ g u ^ (1 / (p - 1)) * w u ^ (-(δ * q / p))) z) ^ (p - 1) := rfl

/-- $k$-fold iterate of `rfOp α Ω p q w` starting from the constant function `1`. -/
noncomputable def rfIter (α : ℝ) (Ω : Set ℂ) (p q : ℝ) (w : ℂ → ℝ≥0∞) (k : ℕ) :
    ℂ → ℝ≥0∞ :=
  (rfOp α Ω p q w)^[k] (fun _ ↦ 1)

/-- Definitional unfolding of `rfIter`. -/
lemma rfIter_def (α : ℝ) (Ω : Set ℂ) (p q : ℝ) (w : ℂ → ℝ≥0∞) (k : ℕ) :
    rfIter α Ω p q w k = (rfOp α Ω p q w)^[k] (fun _ ↦ 1) := rfl

@[simp, grind =]
lemma rfIter_zero (α : ℝ) (Ω : Set ℂ) (p q : ℝ) (w : ℂ → ℝ≥0∞) (z : ℂ) :
    rfIter α Ω p q w 0 z = 1 := rfl

@[simp, grind =]
lemma rfIter_succ (α : ℝ) (Ω : Set ℂ) (p q : ℝ) (w : ℂ → ℝ≥0∞) (k : ℕ) (z : ℂ) :
    rfIter α Ω p q w (k + 1) z = rfOp α Ω p q w (rfIter α Ω p q w k) z := by
  simp [rfIter_def, Function.iterate_succ_apply']

/-- Constructive Rubio de Francia series `R := ∑' k, (2 * rfConstReal p q B₀)⁻¹^k * rfIter k`. -/
noncomputable def rfSeries (α : ℝ) (Ω : Set ℂ) (p q : ℝ) (w : ℂ → ℝ≥0∞) (z : ℂ) :
    ℝ≥0∞ :=
  let B₀ := (dyadicBekolleBonamiChar α Ω p (fun u ↦ w u ^ q)).toReal
  let c := (ENNReal.ofReal (2 * rfConstReal p q B₀))⁻¹
  ∑' k : ℕ, c ^ k * rfIter α Ω p q w k z

/-- Definitional unfolding of `rfSeries`. -/
lemma rfSeries_def (α : ℝ) (Ω : Set ℂ) (p q : ℝ) (w : ℂ → ℝ≥0∞) :
    rfSeries α Ω p q w = fun z ↦
      let B₀ := (dyadicBekolleBonamiChar α Ω p (fun u ↦ w u ^ q)).toReal
      let c := (ENNReal.ofReal (2 * rfConstReal p q B₀))⁻¹
      ∑' k : ℕ, c ^ k * rfIter α Ω p q w k z := rfl

@[simp, grind =]
lemma rfSeries_apply (α : ℝ) (Ω : Set ℂ) (p q : ℝ) (w : ℂ → ℝ≥0∞) (z : ℂ) :
    rfSeries α Ω p q w z =
      let B₀ := (dyadicBekolleBonamiChar α Ω p (fun u ↦ w u ^ q)).toReal
      let c := (ENNReal.ofReal (2 * rfConstReal p q B₀))⁻¹
      ∑' k : ℕ, c ^ k * rfIter α Ω p q w k z := rfl

private lemma measurable_rfOp_prod {Ω : ℝ → Set ℂ}
    (hΩ : MeasurableSet {p : ℝ × ℂ | p.2 ∈ Ω p.1}) (p q : ℝ)
    {w g : ℝ → ℂ → ℝ≥0∞} (hw : Measurable (Function.uncurry w))
    (hg : Measurable (Function.uncurry g)) :
    Measurable (fun x : ℝ × ℂ ↦ rfOp x.1 (Ω x.1) p q (w x.1) (g x.1) x.2) := by
  let δ := (3 * q + 1) / (4 * q)
  have hm1 : Measurable (Function.uncurry fun α u ↦ g α u * w α u ^ (δ * q / p)) :=
    hg.mul (hw.pow_const _)
  have hm2 : Measurable (Function.uncurry fun α u ↦
      g α u ^ (1 / (p - 1)) * w α u ^ (-(δ * q / p))) :=
    (hg.pow_const _).mul (hw.pow_const _)
  have hM1 := measurable_dyadicBekolleBonamiMaximal_prod hΩ hm1
  have hM2 := measurable_dyadicBekolleBonamiMaximal_prod hΩ hm2
  exact ((hw.pow_const _).mul hM1).add ((hw.pow_const _).mul (hM2.pow_const _))

private lemma measurable_rfIter_prod {Ω : ℝ → Set ℂ}
    (hΩ : MeasurableSet {p : ℝ × ℂ | p.2 ∈ Ω p.1}) (p q : ℝ)
    {w : ℝ → ℂ → ℝ≥0∞} (hw : Measurable (Function.uncurry w)) (k : ℕ) :
    Measurable (fun x : ℝ × ℂ ↦ rfIter x.1 (Ω x.1) p q (w x.1) k x.2) := by
  induction k with
  | zero => simp [rfIter]
  | succ k ih =>
    simp only [rfIter, Function.iterate_succ', Function.comp_apply]
    exact measurable_rfOp_prod hΩ p q hw (g := fun α u ↦ rfIter α (Ω α) p q (w α) k u) ih

/-- Joint measurability of `rfSeries` in `(α, z)` for a measurable family `(Ω, w)`. -/
lemma measurable_rfSeries_prod {Ω : ℝ → Set ℂ}
    (hΩ : MeasurableSet {p : ℝ × ℂ | p.2 ∈ Ω p.1}) (p q : ℝ)
    {w : ℝ → ℂ → ℝ≥0∞} (hw : Measurable (Function.uncurry w)) :
    Measurable (fun x : ℝ × ℂ ↦ rfSeries x.1 (Ω x.1) p q (w x.1) x.2) := by
  have hchar : Measurable (fun α : ℝ ↦
      (ENNReal.ofReal (2 * rfConstReal p q
        (dyadicBekolleBonamiChar α (Ω α) p (fun u ↦ w α u ^ q)).toReal))⁻¹) :=
    ((ENNReal.measurable_ofReal.comp
      (((measurable_rfConstReal p q).comp
        ((measurable_dyadicBekolleBonamiChar_param hΩ p (w := fun α u ↦ w α u ^ q)
          (hw.pow_const q)).ennreal_toReal)).const_mul 2)).inv)
  simp_rw [rfSeries, ENNReal.tsum_eq_iSup_nat]
  refine Measurable.iSup fun N ↦ Finset.measurable_sum _ fun k _ ↦ ?_
  exact ((hchar.comp measurable_fst).pow_const k).mul (measurable_rfIter_prod hΩ p q hw k)

lemma one_le_rfSeries {α : ℝ} {Ω : Set ℂ} {p q : ℝ} {w : ℂ → ℝ≥0∞} (z : ℂ) :
    1 ≤ rfSeries α Ω p q w z := by
  dsimp [rfSeries]
  refine le_trans ?_ (Summable.le_tsum CompleteLattice.summable 0 (fun _ _ ↦ bot_le))
  simp [rfIter]

private lemma rfOp_topHalf_ratio {α : ℝ} {Ω : Set ℂ} (hΩ : IsUnionOfDyadicTopHalves α Ω)
    {p q L_w : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) (hq : 1 < q) {w : ℂ → ℝ≥0∞}
    (hw_osc : HasDyadicBddHypOscOnWith α Ω L_w w) (g : ℂ → ℝ≥0∞)
    {z : ℂ} (hz : z ∈ Ω) {u : ℂ} (hu : u ∈ dyadicTopHalf α (1 / 2) (dyadicGen z) (dyadicIdx α z)) :
    rfOp α Ω p q w g z ≤
      ENNReal.ofReal (Real.exp ((3 * q + 1) / (4 * p) * L_w)) * rfOp α Ω p q w g u := by
  have hΩ_sub := hΩ.subset_ball
  have huΩ : u ∈ Ω := hΩ.dyadicTopHalf_subset_of_mem hz hu
  have hk : dyadicIdx α z < 2 ^ dyadicGen z := dyadicIdx_lt_two_pow α z
  obtain ⟨hgu, hku⟩ := eq_dyadicGen_and_dyadicIdx_of_mem_dyadicTopHalf hk hu
  have hzT : z ∈ dyadicTopHalf α (1 / 2) (dyadicGen z) (dyadicIdx α z) ∩ Ω :=
    ⟨mem_dyadicTopHalf_dyadicGen_dyadicIdx α (hΩ_sub hz), hz⟩
  have huT : u ∈ dyadicTopHalf α (1 / 2) (dyadicGen z) (dyadicIdx α z) ∩ Ω := ⟨hu, huΩ⟩
  have hc1 := dyadicBekolleBonamiMaximal_const_on_dyadicTopHalf Ω
    (fun v ↦ g v * w v ^ (((3 * q + 1) / (4 * q)) * q / p)) hk hzT huT
  have hc2 := dyadicBekolleBonamiMaximal_const_on_dyadicTopHalf Ω
    (fun v ↦ g v ^ (1 / (p - 1)) * w v ^ (-(((3 * q + 1) / (4 * q)) * q / p))) hk hzT huT
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hL0 : 0 ≤ L_w := (hasDyadicBddHypOscOnWith_iff.mp hw_osc).1
  have hw_pos : 0 ≤ (3 * q + 1) / (4 * p) * L_w := by positivity
  have he1 : -((3 * q + 1) / (4 * q) * q / p) = -((3 * q + 1) / (4 * p)) := by field_simp
  have he2 : (3 * q + 1) / (4 * q) * q * (p - 1) / p = (3 * q + 1) / (4 * p) * (p - 1) := by
    field_simp
  have hw1_osc : HasDyadicBddHypOscOnWith α Ω ((3 * q + 1) / (4 * p) * L_w)
      (fun v ↦ w v ^ (-((3 * q + 1) / (4 * q) * q / p))) := by
    have h := hasDyadicBddHypOscOnWith_rpow hw_osc (-((3 * q + 1) / (4 * p)))
    have heq : (fun v ↦ w v ^ (-((3 * q + 1) / (4 * q) * q / p))) =
        fun v ↦ w v ^ (-((3 * q + 1) / (4 * p))) := by ext v; rw [he1]
    rw [heq]
    rwa [abs_neg, abs_of_nonneg (by positivity)] at h
  have hw2_osc : HasDyadicBddHypOscOnWith α Ω ((3 * q + 1) / (4 * p) * L_w)
      (fun v ↦ w v ^ ((3 * q + 1) / (4 * q) * q * (p - 1) / p)) := by
    have h := hasDyadicBddHypOscOnWith_rpow hw_osc ((3 * q + 1) / (4 * p) * (p - 1))
    have heq : (fun v ↦ w v ^ ((3 * q + 1) / (4 * q) * q * (p - 1) / p)) =
        fun v ↦ w v ^ ((3 * q + 1) / (4 * p) * (p - 1)) := by ext v; rw [he2]
    rw [heq]
    rw [abs_of_nonneg (by have : 0 < p - 1 := sub_pos.mpr hp; positivity)] at h
    obtain ⟨_, hfin', hosc'⟩ := h
    refine ⟨hw_pos, hfin', fun x hx y hy ↦ (hosc' x hx y hy).trans ?_⟩
    refine mul_le_mul_of_nonneg_right ?_
      (add_nonneg zero_le_one (dyadicHyperbolicDist_nonneg α x y))
    nlinarith [show (3 * q + 1) / (4 * p) * L_w ≥ 0 by positivity]
  have h1 := mem_dyadicTopHalf_ratio_le hw1_osc hz huΩ hgu hku (hΩ_sub hz) (hΩ_sub huΩ)
  have h2 := mem_dyadicTopHalf_ratio_le hw2_osc hz huΩ hgu hku (hΩ_sub hz) (hΩ_sub huΩ)
  dsimp [rfOp]
  rw [mul_add]
  refine add_le_add ?_ ?_
  · rw [hc1, ← mul_assoc]; gcongr
  · rw [hc2, ← mul_assoc]; gcongr

private lemma rfSeries_topHalf_ratio {α : ℝ} {Ω : Set ℂ} (hΩ : IsUnionOfDyadicTopHalves α Ω)
    {p q L_w : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) (hq : 1 < q) {w : ℂ → ℝ≥0∞}
    (hw_osc : HasDyadicBddHypOscOnWith α Ω L_w w)
    {z : ℂ} (hz : z ∈ Ω) {u : ℂ} (hu : u ∈ dyadicTopHalf α (1 / 2) (dyadicGen z) (dyadicIdx α z)) :
    rfSeries α Ω p q w z ≤
      ENNReal.ofReal (Real.exp ((3 * q + 1) / (4 * p) * L_w)) * rfSeries α Ω p q w u := by
  have hL0 : 0 ≤ L_w := (hasDyadicBddHypOscOnWith_iff.mp hw_osc).1
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hexp_ge : 1 ≤ ENNReal.ofReal (Real.exp ((3 * q + 1) / (4 * p) * L_w)) :=
    ENNReal.one_le_ofReal.mpr (Real.one_le_exp (by positivity))
  have hiter : ∀ k : ℕ, rfIter α Ω p q w k z ≤
      ENNReal.ofReal (Real.exp ((3 * q + 1) / (4 * p) * L_w)) * rfIter α Ω p q w k u := by
    intro k
    cases k with
    | zero => simpa [rfIter] using hexp_ge
    | succ k =>
      simp only [rfIter, Function.iterate_succ', Function.comp_apply]
      exact rfOp_topHalf_ratio hΩ hp hp2 hq hw_osc _ hz hu
  dsimp [rfSeries]
  rw [← ENNReal.tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k ↦ ?_) CompleteLattice.summable CompleteLattice.summable
  calc _ * rfIter α Ω p q w k z
      ≤ _ * (ENNReal.ofReal (Real.exp ((3 * q + 1) / (4 * p) * L_w)) * rfIter α Ω p q w k u) := by
        gcongr; exact hiter k
    _ = ENNReal.ofReal (Real.exp ((3 * q + 1) / (4 * p) * L_w)) * (_ * rfIter α Ω p q w k u) := by
        ring

private lemma lintegral_rfOp_rpow_le {α : ℝ} {Ω : Set ℂ} (hΩ_meas : MeasurableSet Ω)
    (hΩ_sub : Ω ⊆ ball (0 : ℂ) 1) (hΩ_pos : 0 < diskArea Ω)
    {p q B : ℝ} (hp : 1 < p) (hq : 1 < q) {w : ℂ → ℝ≥0∞} (hw_meas : Measurable w)
    (hw_Bp : IsDyadicBekolleBonamiBp α Ω p (fun z ↦ w z ^ q))
    (hB : dyadicBekolleBonamiChar α Ω p (fun z ↦ w z ^ q) ≤ ENNReal.ofReal B)
    {g : ℂ → ℝ≥0∞} (hg_meas : Measurable g) :
    (∫⁻ z in Ω, rfOp α Ω p q w g z ^ (p / (p - 1)) ∂diskArea) ^ ((p - 1) / p) ≤
      ENNReal.ofReal (rfConstReal p q B) *
        (∫⁻ z in Ω, g z ^ (p / (p - 1)) ∂diskArea) ^ ((p - 1) / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hB0 : 0 < B :=
    dyadicBekolleBonamiBp_B_pos hΩ_meas hΩ_sub hΩ_pos hw_Bp (hw_meas.pow_const q) hB
  let δ := (3 * q + 1) / (4 * q)
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by dsimp [δ]; rw [div_lt_one (by positivity)]; linarith
  let p' := p / (p - 1)
  have hp' : 1 < p' := (one_lt_div hp1).mpr (by linarith)
  have hp'0 : 0 < p' := zero_lt_one.trans hp'
  have hinv_p' : 1 / p' = (p - 1) / p := by dsimp [p']; field_simp
  let u₀ : ℂ → ℝ≥0∞ := fun z ↦ (w z ^ q) ^ δ
  have hu₀_meas : Measurable u₀ := (hw_meas.pow_const q).pow_const δ
  obtain ⟨hu₀_Bp, hu₀_char⟩ :=
    isDyadicBekolleBonamiBp_rpow_of_lt_one hΩ_meas hw_Bp (hw_meas.pow_const q) hδ0 hδ1
  let p₁ := δ * p + (1 - δ)
  have hp₁ : 1 < p₁ := (isDyadicBekolleBonamiBp_iff.mp hu₀_Bp).1
  have hp₁_lt : p₁ < p := by dsimp [p₁]; nlinarith
  have hu₀_char' : dyadicBekolleBonamiChar α Ω p₁ u₀ ≤ ENNReal.ofReal (B ^ δ) := by
    refine hu₀_char.trans ((ENNReal.rpow_le_rpow hB hδ0.le).trans_eq ?_)
    rw [← ENNReal.ofReal_rpow_of_pos hB0]
  let σ : ℂ → ℝ≥0∞ := fun z ↦ (w z ^ q) ^ (-1 / (p - 1))
  have hσ_meas : Measurable σ := (hw_meas.pow_const q).pow_const _
  have hσ_Bp : IsDyadicBekolleBonamiBp α Ω p' σ :=
    hw_Bp.dual_general hΩ_meas hΩ_sub hΩ_pos (hw_meas.pow_const q)
  have hσ_char : dyadicBekolleBonamiChar α Ω p' σ ≤ ENNReal.ofReal (B ^ (1 / (p - 1))) := by
    rw [dyadicBekolleBonamiChar_dual α Ω hp]
    refine (ENNReal.rpow_le_rpow hB (by positivity)).trans_eq ?_
    rw [← ENNReal.ofReal_rpow_of_pos hB0]
  let σ₀ : ℂ → ℝ≥0∞ := fun z ↦ σ z ^ δ
  have hσ₀_meas : Measurable σ₀ := hσ_meas.pow_const δ
  obtain ⟨hσ₀_Bp, hσ₀_char⟩ :=
    isDyadicBekolleBonamiBp_rpow_of_lt_one hΩ_meas hσ_Bp hσ_meas hδ0 hδ1
  let r₁ := δ * p' + (1 - δ)
  have hr₁ : 1 < r₁ := (isDyadicBekolleBonamiBp_iff.mp hσ₀_Bp).1
  have hr₁_lt : r₁ < p' := by dsimp [r₁]; nlinarith
  have hσ₀_char' : dyadicBekolleBonamiChar α Ω r₁ σ₀ ≤ ENNReal.ofReal (B ^ (δ / (p - 1))) := by
    refine hσ₀_char.trans ((ENNReal.rpow_le_rpow hσ_char hδ0.le).trans_eq ?_)
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hB0 (1 / (p - 1))),
      ← Real.rpow_mul hB0.le, one_div_mul_eq_div]
  obtain ⟨_, hw_ae, _, _⟩ := isDyadicBekolleBonamiBp_iff.mp hw_Bp
  have hw_ae_pos : ∀ᵐ z ∂diskArea.restrict Ω, 0 < w z ∧ w z < ∞ := by
    filter_upwards [hw_ae] with z hz
    constructor
    · by_contra! h0
      rw [nonpos_iff_eq_zero.mp h0, ENNReal.zero_rpow_of_pos hq0] at hz
      exact hz.1.false
    · by_contra! htop
      rw [top_le_iff.mp htop, ENNReal.top_rpow_of_pos hq0] at hz
      exact hz.2.false
  let f₁ : ℂ → ℝ≥0∞ := fun u ↦ g u * w u ^ (δ * q / p)
  let f₂ : ℂ → ℝ≥0∞ := fun u ↦ g u ^ (1 / (p - 1)) * w u ^ (-(δ * q / p))
  let T₁ : ℂ → ℝ≥0∞ := fun z ↦ w z ^ (-(δ * q / p)) * dyadicBekolleBonamiMaximal α Ω f₁ z
  let T₂ : ℂ → ℝ≥0∞ := fun z ↦
    w z ^ (δ * q * (p - 1) / p) * dyadicBekolleBonamiMaximal α Ω f₂ z ^ (p - 1)
  have hf₁_meas : Measurable f₁ := hg_meas.mul (hw_meas.pow_const _)
  have hf₂_meas : Measurable f₂ := (hg_meas.pow_const _).mul (hw_meas.pow_const _)
  have hT₁_meas : Measurable T₁ :=
    (hw_meas.pow_const _).mul (measurable_dyadicBekolleBonamiMaximal α hΩ_meas f₁)
  have hT₂_meas : Measurable T₂ :=
    (hw_meas.pow_const _).mul ((measurable_dyadicBekolleBonamiMaximal α hΩ_meas f₂).pow_const _)
  have hM₁ := lintegral_dyadicBekolleBonamiMaximal_rpow_le_of_Bp hΩ_meas hr₁ hr₁_lt
    hσ₀_meas hσ₀_Bp hσ₀_char' hf₁_meas
  have hM₂ := lintegral_dyadicBekolleBonamiMaximal_rpow_le_of_Bp hΩ_meas hp₁ hp₁_lt
    hu₀_meas hu₀_Bp hu₀_char' hf₂_meas
  let K₁ := (p' * (2 : ℝ) ^ p' / (p' - r₁)) * B ^ (δ / (p - 1))
  let K₂ := (p * (2 : ℝ) ^ p / (p - p₁)) * B ^ δ
  have hK₁_pos : 0 < K₁ := by
    have : 0 < p' - r₁ := sub_pos.mpr hr₁_lt
    positivity
  have hK₂_pos : 0 < K₂ := by
    have : 0 < p - p₁ := sub_pos.mpr hp₁_lt
    positivity
  have hT₁_int : (∫⁻ z in Ω, T₁ z ^ p' ∂diskArea) ^ (1 / p') ≤
      ENNReal.ofReal (K₁ ^ (1 / p')) * (∫⁻ z in Ω, g z ^ p' ∂diskArea) ^ (1 / p') := by
    have hL₁ : ∫⁻ z in Ω, T₁ z ^ p' ∂diskArea =
        ∫⁻ z in Ω, dyadicBekolleBonamiMaximal α Ω f₁ z ^ p' * σ₀ z ∂diskArea := by
      refine setLIntegral_congr_fun hΩ_meas fun z _ ↦ ?_
      dsimp [T₁, σ₀, σ]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp'0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul, mul_comm]
      congr 2; dsimp [p']; field_simp
    have hR₁ : ∫⁻ z in Ω, f₁ z ^ p' * σ₀ z ∂diskArea = ∫⁻ z in Ω, g z ^ p' ∂diskArea := by
      refine lintegral_congr_ae (hw_ae_pos.mono fun z hz ↦ ?_)
      dsimp [f₁, σ₀, σ]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp'0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul, mul_assoc, ← ENNReal.rpow_add _ _ hz.1.ne' hz.2.ne,
        show (δ * q / p) * p' + q * (-1 / (p - 1) * δ) = 0 by dsimp [p']; field_simp; ring,
        ENNReal.rpow_zero, mul_one]
    rw [← hL₁, hR₁] at hM₁
    have hr := ENNReal.rpow_le_rpow hM₁ (by positivity : 0 ≤ 1 / p')
    rwa [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (by positivity) (by positivity))
        (sub_pos.mpr hr₁_lt).le),
      ENNReal.ofReal_rpow_of_pos hK₁_pos] at hr
  have hT₂_int : (∫⁻ z in Ω, T₂ z ^ p' ∂diskArea) ^ (1 / p') ≤
      ENNReal.ofReal (K₂ ^ (1 / p')) * (∫⁻ z in Ω, g z ^ p' ∂diskArea) ^ (1 / p') := by
    have hL₂ : ∫⁻ z in Ω, T₂ z ^ p' ∂diskArea =
        ∫⁻ z in Ω, dyadicBekolleBonamiMaximal α Ω f₂ z ^ p * u₀ z ∂diskArea := by
      refine setLIntegral_congr_fun hΩ_meas fun z _ ↦ ?_
      dsimp [T₂, u₀]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp'0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul, show (p - 1) * p' = p by dsimp [p']; field_simp,
        show δ * q * (p - 1) / p * p' = q * δ by dsimp [p']; field_simp, mul_comm]
    have hR₂ : ∫⁻ z in Ω, f₂ z ^ p * u₀ z ∂diskArea = ∫⁻ z in Ω, g z ^ p' ∂diskArea := by
      refine lintegral_congr_ae (hw_ae_pos.mono fun z hz ↦ ?_)
      dsimp [f₂, u₀]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul, show (1 / (p - 1)) * p = p' by dsimp [p']; ring, mul_assoc,
        ← ENNReal.rpow_add _ _ hz.1.ne' hz.2.ne,
        show -(δ * q / p) * p + q * δ = 0 by field_simp; ring, ENNReal.rpow_zero, mul_one]
    rw [← hL₂, hR₂] at hM₂
    have hr := ENNReal.rpow_le_rpow hM₂ (by positivity : 0 ≤ 1 / p')
    rwa [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (by positivity) (by positivity))
        (sub_pos.mpr hp₁_lt).le),
      ENNReal.ofReal_rpow_of_pos hK₂_pos] at hr
  have hmink := ENNReal.lintegral_Lp_add_le (μ := diskArea.restrict Ω)
    hT₁_meas.aemeasurable hT₂_meas.aemeasurable hp'.le
  have hsum_eq : rfOp α Ω p q w g = T₁ + T₂ := rfl
  have hc_le : ENNReal.ofReal (K₁ ^ (1 / p')) + ENNReal.ofReal (K₂ ^ (1 / p')) ≤
      ENNReal.ofReal (rfConstReal p q B) := by
    rw [← ENNReal.ofReal_add (Real.rpow_nonneg hK₁_pos.le _) (Real.rpow_nonneg hK₂_pos.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp [rfConstReal, K₁, K₂, δ, p', p₁, r₁]
    rw [max_eq_left hB0.le]
    exact le_max_right _ _
  rw [← hinv_p']
  change (∫⁻ z in Ω, rfOp α Ω p q w g z ^ p' ∂diskArea) ^ (1 / p') ≤
    ENNReal.ofReal (rfConstReal p q B) * (∫⁻ z in Ω, g z ^ p' ∂diskArea) ^ (1 / p')
  rw [hsum_eq]
  calc (∫⁻ z in Ω, (T₁ + T₂) z ^ p' ∂diskArea) ^ (1 / p')
      ≤ (∫⁻ z in Ω, T₁ z ^ p' ∂diskArea) ^ (1 / p') +
          (∫⁻ z in Ω, T₂ z ^ p' ∂diskArea) ^ (1 / p') := hmink
    _ ≤ ENNReal.ofReal (K₁ ^ (1 / p')) * (∫⁻ z in Ω, g z ^ p' ∂diskArea) ^ (1 / p') +
          ENNReal.ofReal (K₂ ^ (1 / p')) * (∫⁻ z in Ω, g z ^ p' ∂diskArea) ^ (1 / p') :=
        add_le_add hT₁_int hT₂_int
    _ = (ENNReal.ofReal (K₁ ^ (1 / p')) + ENNReal.ofReal (K₂ ^ (1 / p'))) *
          (∫⁻ z in Ω, g z ^ p' ∂diskArea) ^ (1 / p') := by ring
    _ ≤ ENNReal.ofReal (rfConstReal p q B) * (∫⁻ z in Ω, g z ^ p' ∂diskArea) ^ (1 / p') := by
        gcongr

private lemma rfOp_tsum_le {α : ℝ} {Ω : Set ℂ} (hΩ_meas : MeasurableSet Ω)
    {p q : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) {w : ℂ → ℝ≥0∞} (hw_meas : Measurable w)
    {c : ℕ → ℝ≥0∞} (hc : ∀ k, c k ≠ ∞) {g : ℕ → ℂ → ℝ≥0∞} (hg : ∀ k, Measurable (g k))
    (z : ℂ) :
    rfOp α Ω p q w (fun u ↦ ∑' k, c k * g k u) z ≤
      ∑' k, c k * rfOp α Ω p q w (g k) z := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hb1 : 1 ≤ 1 / (p - 1) := (one_le_div hp1).mpr (by linarith)
  have hb0 : 0 < 1 / (p - 1) := zero_lt_one.trans_le hb1
  let δ := (3 * q + 1) / (4 * q)
  have h1 : w z ^ (-(δ * q / p)) * dyadicBekolleBonamiMaximal α Ω
        (fun u ↦ (∑' k, c k * g k u) * w u ^ (δ * q / p)) z ≤
      ∑' k, c k * (w z ^ (-(δ * q / p)) *
        dyadicBekolleBonamiMaximal α Ω (fun u ↦ g k u * w u ^ (δ * q / p)) z) := by
    have hM1 : dyadicBekolleBonamiMaximal α Ω
          (fun u ↦ (∑' k, c k * g k u) * w u ^ (δ * q / p)) z ≤
        ∑' k, c k * dyadicBekolleBonamiMaximal α Ω (fun u ↦ g k u * w u ^ (δ * q / p)) z := by
      rw [dyadicBekolleBonamiMaximal_def]
      refine iSup₂_le fun n k ↦ iSup₂_le fun hk hz ↦ ?_
      have heq_int : ∫⁻ u in dyadicSquare α n k ∩ Ω,
            (∑' m, c m * g m u) * w u ^ (δ * q / p) ∂diskArea =
          ∑' m, c m * ∫⁻ u in dyadicSquare α n k ∩ Ω, g m u * w u ^ (δ * q / p) ∂diskArea := by
        have hsum : (fun u ↦ (∑' m, c m * g m u) * w u ^ (δ * q / p)) =
            fun u ↦ ∑' m, c m * (g m u * w u ^ (δ * q / p)) := by
          ext u; rw [← ENNReal.tsum_mul_right]
          refine tsum_congr fun m ↦ by ring
        rw [hsum, lintegral_tsum (f := fun m u ↦ c m * (g m u * w u ^ (δ * q / p)))
          (fun m ↦ (((hg m).mul (hw_meas.pow_const _)).const_mul (c m)).aemeasurable)]
        exact tsum_congr fun m ↦ lintegral_const_mul' (c m) _ (hc m)
      calc (diskArea (dyadicSquare α n k))⁻¹ *
            ∫⁻ u in dyadicSquare α n k ∩ Ω, (∑' m, c m * g m u) * w u ^ (δ * q / p) ∂diskArea
          = ∑' m, c m * ((diskArea (dyadicSquare α n k))⁻¹ *
              ∫⁻ u in dyadicSquare α n k ∩ Ω, g m u * w u ^ (δ * q / p) ∂diskArea) := by
            rw [heq_int, ← ENNReal.tsum_mul_left]
            exact tsum_congr fun m ↦ by ring
        _ ≤ ∑' m, c m * dyadicBekolleBonamiMaximal α Ω
              (fun u ↦ g m u * w u ^ (δ * q / p)) z := by
            refine Summable.tsum_le_tsum (fun m ↦ ?_)
              CompleteLattice.summable CompleteLattice.summable
            gcongr; rw [dyadicBekolleBonamiMaximal_def]
            exact le_iSup₂_of_le n k (le_iSup₂_of_le hk hz le_rfl)
    calc w z ^ (-(δ * q / p)) *
          dyadicBekolleBonamiMaximal α Ω (fun u ↦ (∑' k, c k * g k u) * w u ^ (δ * q / p)) z
        ≤ w z ^ (-(δ * q / p)) *
            ∑' k, c k * dyadicBekolleBonamiMaximal α Ω (fun u ↦ g k u * w u ^ (δ * q / p)) z := by
          gcongr
      _ = ∑' k, c k * (w z ^ (-(δ * q / p)) *
            dyadicBekolleBonamiMaximal α Ω (fun u ↦ g k u * w u ^ (δ * q / p)) z) := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun k ↦ by ring
  have h2 : w z ^ (δ * q * (p - 1) / p) *
        (dyadicBekolleBonamiMaximal α Ω
          (fun u ↦ (∑' k, c k * g k u) ^ (1 / (p - 1)) * w u ^ (-(δ * q / p))) z) ^ (p - 1) ≤
      ∑' k, c k * (w z ^ (δ * q * (p - 1) / p) *
        (dyadicBekolleBonamiMaximal α Ω
          (fun u ↦ g k u ^ (1 / (p - 1)) * w u ^ (-(δ * q / p))) z) ^ (p - 1)) := by
    have hM2 : (dyadicBekolleBonamiMaximal α Ω
          (fun u ↦ (∑' k, c k * g k u) ^ (1 / (p - 1)) * w u ^ (-(δ * q / p))) z) ^ (p - 1) ≤
        ∑' k, c k * (dyadicBekolleBonamiMaximal α Ω
          (fun u ↦ g k u ^ (1 / (p - 1)) * w u ^ (-(δ * q / p))) z) ^ (p - 1) := by
      rw [← ENNReal.rpow_le_rpow_iff hb0, ← ENNReal.rpow_mul, mul_one_div_cancel hp1.ne',
        ENNReal.rpow_one, dyadicBekolleBonamiMaximal_def]
      refine iSup₂_le fun n k ↦ iSup₂_le fun hk hz ↦ ?_
      let E := dyadicSquare α n k ∩ Ω
      have hE_meas : MeasurableSet E := measurableSet_dyadicSquare.inter hΩ_meas
      let μ := (diskArea (dyadicSquare α n k))⁻¹ • diskArea.restrict E
      let S : ℕ → ℂ → ℝ≥0∞ := fun N u ↦ ∑ m ∈ Finset.range N, c m * g m u
      let F : ℕ → ℂ → ℝ≥0∞ := fun N u ↦ (S N u) ^ (1 / (p - 1)) * w u ^ (-(δ * q / p))
      have hF_mono : Monotone F := fun _ _ hmn u ↦ by
        dsimp [F, S]
        gcongr
      have hF_meas : ∀ N, Measurable (F N) := fun N ↦
        ((Finset.measurable_sum _ fun m _ ↦ (hg m).const_mul (c m)).pow_const _).mul
          (hw_meas.pow_const _)
      have hF_sup : ∀ u, (⨆ N : ℕ, F N u) =
          (∑' m, c m * g m u) ^ (1 / (p - 1)) * w u ^ (-(δ * q / p)) := fun u ↦ by
        have hS_sup : (⨆ N : ℕ, S N u) = ∑' m, c m * g m u := ENNReal.tsum_eq_iSup_nat.symm
        rw [← hS_sup]
        refine le_antisymm (iSup_le fun N ↦ mul_le_mul_left
          (ENNReal.rpow_le_rpow (le_iSup (fun N ↦ S N u) N) hb0.le) _) ?_
        have hmono_S : Monotone (fun N ↦ S N u) := fun _ _ hmn ↦
          Finset.sum_le_sum_of_subset (Finset.range_mono hmn)
        have htend_S : Tendsto (fun N ↦ S N u) atTop (𝓝 (⨆ N, S N u)) :=
          tendsto_atTop_iSup hmono_S
        have htend_r : Tendsto (fun N ↦ S N u ^ (1 / (p - 1))) atTop
            (𝓝 ((⨆ N, S N u) ^ (1 / (p - 1)))) :=
          (ENNReal.continuous_rpow_const.tendsto _).comp htend_S
        have hsup_r : (⨆ N, S N u) ^ (1 / (p - 1)) ≤ ⨆ N, S N u ^ (1 / (p - 1)) :=
          le_of_tendsto htend_r (.of_forall fun N ↦ le_iSup (fun N ↦ S N u ^ (1 / (p - 1))) N)
        calc (⨆ N, S N u) ^ (1 / (p - 1)) * w u ^ (-(δ * q / p))
            ≤ (⨆ N, S N u ^ (1 / (p - 1))) * w u ^ (-(δ * q / p)) :=
              mul_le_mul_left hsup_r _
          _ = ⨆ N, F N u := ENNReal.iSup_mul _ _
      have hfin_N : ∀ N : ℕ, (∫⁻ u, F N u ∂μ) ^ (p - 1) ≤
          ∑' m, c m * (dyadicBekolleBonamiMaximal α Ω
            (fun u ↦ g m u ^ (1 / (p - 1)) * w u ^ (-(δ * q / p))) z) ^ (p - 1) := by
        intro N
        let G : ℕ → ℂ → ℝ≥0∞ := fun m u ↦
          c m * g m u * (w u ^ (-(δ * q / p))) ^ (p - 1)
        have hG_meas : ∀ m, Measurable (G m) := fun m ↦
          ((hg m).const_mul (c m)).mul ((hw_meas.pow_const _).pow_const _)
        have hF_eq : F N = fun u ↦ (∑ m ∈ Finset.range N, G m u) ^ (1 / (p - 1)) := by
          ext u; dsimp [F, S, G]
          rw [← Finset.sum_mul, ENNReal.mul_rpow_of_nonneg _ _ hb0.le, ← ENNReal.rpow_mul,
            mul_one_div_cancel hp1.ne', ENNReal.rpow_one]
        have hmink_N : ∀ M : ℕ, (∫⁻ u, (∑ m ∈ Finset.range M, G m u) ^ (1 / (p - 1)) ∂μ) ^ (p - 1) ≤
            ∑ m ∈ Finset.range M, (∫⁻ u, G m u ^ (1 / (p - 1)) ∂μ) ^ (p - 1) := by
          intro M
          induction M with
          | zero =>
            simp_rw [Finset.range_zero, Finset.sum_empty, ENNReal.zero_rpow_of_pos hb0,
              lintegral_zero, ENNReal.zero_rpow_of_pos hp1, le_refl]
          | succ M ih =>
            simp_rw [Finset.sum_range_succ]
            have hadd := ENNReal.lintegral_Lp_add_le
              (f := fun u ↦ ∑ m ∈ Finset.range M, G m u) (g := G M) (μ := μ)
              (Finset.measurable_sum _ fun m _ ↦ hG_meas m).aemeasurable
              (hG_meas M).aemeasurable hb1
            rw [show (1 : ℝ) / (1 / (p - 1)) = p - 1 by field_simp] at hadd
            exact hadd.trans (add_le_add ih le_rfl)
        rw [hF_eq]
        refine (hmink_N N).trans ((Finset.sum_le_sum fun m _ ↦ ?_).trans
          (Summable.sum_le_tsum (Finset.range N) (fun _ _ ↦ bot_le) CompleteLattice.summable))
        have hGm_eq : (fun u ↦ G m u ^ (1 / (p - 1))) =
            fun u ↦ c m ^ (1 / (p - 1)) * (g m u ^ (1 / (p - 1)) * w u ^ (-(δ * q / p))) := by
          ext u; dsimp [G]
          rw [ENNReal.mul_rpow_of_nonneg _ _ hb0.le, ENNReal.mul_rpow_of_nonneg _ _ hb0.le,
            ← ENNReal.rpow_mul, mul_one_div_cancel hp1.ne', ENNReal.rpow_one, mul_assoc]
        rw [hGm_eq, lintegral_const_mul (f := fun u ↦ g m u ^ (1 / (p - 1)) * w u ^ (-(δ * q / p)))
          (c m ^ (1 / (p - 1))) (((hg m).pow_const _).mul (hw_meas.pow_const _)),
          ENNReal.mul_rpow_of_nonneg _ _ hp1.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp1.ne', ENNReal.rpow_one]
        gcongr
        dsimp [μ]
        rw [lintegral_smul_measure, smul_eq_mul, dyadicBekolleBonamiMaximal_def]
        exact le_iSup₂_of_le n k (le_iSup₂_of_le hk hz le_rfl)
      have hl_eq : (diskArea (dyadicSquare α n k))⁻¹ * ∫⁻ u in E,
            (∑' k, c k * g k u) ^ (1 / (p - 1)) * w u ^ (-(δ * q / p)) ∂diskArea =
          ⨆ N : ℕ, ∫⁻ u, F N u ∂μ := by
        rw [← lintegral_iSup hF_meas hF_mono]
        dsimp [μ]
        rw [lintegral_smul_measure, smul_eq_mul]
        congr 1
        exact setLIntegral_congr_fun hE_meas fun u _ ↦ (hF_sup u).symm
      rw [hl_eq]
      refine iSup_le fun N ↦ (ENNReal.rpow_le_rpow_iff hp1).mp ?_
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp1.ne', ENNReal.rpow_one]
      exact hfin_N N
    calc w z ^ (δ * q * (p - 1) / p) *
          (dyadicBekolleBonamiMaximal α Ω
            (fun u ↦ (∑' k, c k * g k u) ^ (1 / (p - 1)) * w u ^ (-(δ * q / p))) z) ^ (p - 1)
        ≤ w z ^ (δ * q * (p - 1) / p) * ∑' k, c k *
            (dyadicBekolleBonamiMaximal α Ω
              (fun u ↦ g k u ^ (1 / (p - 1)) * w u ^ (-(δ * q / p))) z) ^ (p - 1) := by gcongr
      _ = ∑' k, c k * (w z ^ (δ * q * (p - 1) / p) *
            (dyadicBekolleBonamiMaximal α Ω
              (fun u ↦ g k u ^ (1 / (p - 1)) * w u ^ (-(δ * q / p))) z) ^ (p - 1)) := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun k ↦ by ring
  dsimp [rfOp]
  calc _ ≤ (∑' k, c k * (w z ^ (-(δ * q / p)) *
          dyadicBekolleBonamiMaximal α Ω (fun u ↦ g k u * w u ^ (δ * q / p)) z)) +
        (∑' k, c k * (w z ^ (δ * q * (p - 1) / p) *
          (dyadicBekolleBonamiMaximal α Ω
            (fun u ↦ g k u ^ (1 / (p - 1)) * w u ^ (-(δ * q / p))) z) ^ (p - 1))) :=
      add_le_add h1 h2
    _ = ∑' k, c k * rfOp α Ω p q w (g k) z := by
        rw [← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
        exact tsum_congr fun k ↦ by dsimp [rfOp]; ring

/-- Quantitative properties of `rfSeries α Ω p q w` for `1 < p ≤ 2`: pointwise bounds on `Ω`,
top-half oscillation ratio, $L^{p'}(\Omega)$ norm bound, and `rfOp R ≤ 2 * B_op * R`. -/
lemma rfSeries_props {α : ℝ} {Ω : Set ℂ} (hΩ : IsUnionOfDyadicTopHalves α Ω)
    (hΩ_pos : 0 < diskArea Ω) {p q L_w B : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) (hq : 1 < q)
    {w : ℂ → ℝ≥0∞} (hw_meas : Measurable w) (hw_osc : HasDyadicBddHypOscOnWith α Ω L_w w)
    (hw_Bp : IsDyadicBekolleBonamiBp α Ω p (fun z ↦ w z ^ q))
    (hB : dyadicBekolleBonamiChar α Ω p (fun z ↦ w z ^ q) ≤ ENNReal.ofReal B) :
    let R := rfSeries α Ω p q w
    let B_op := rfConstReal p q B
    let L_R := (3 * q + 1) / (4 * p) * L_w
    (∀ z ∈ Ω, 1 ≤ R z ∧ R z < ∞) ∧
      (∀ z ∈ Ω, ∀ u ∈ dyadicTopHalf α (1 / 2) (dyadicGen z) (dyadicIdx α z),
        R z ≤ ENNReal.ofReal (Real.exp L_R) * R u) ∧
      (∫⁻ z in Ω, R z ^ (p / (p - 1)) ∂diskArea) ^ ((p - 1) / p) ≤
        ENNReal.ofReal 2 * diskArea Ω ^ ((p - 1) / p) ∧
      (∀ z : ℂ, rfOp α Ω p q w R z ≤ ENNReal.ofReal (2 * B_op) * R z) := by
  intro R B_op L_R
  have hΩ_meas := hΩ.measurableSet
  have hΩ_sub := hΩ.subset_ball
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let p' := p / (p - 1)
  have hp' : 1 < p' := (one_lt_div hp1).mpr (by linarith)
  have hp'0 : 0 < p' := zero_lt_one.trans hp'
  have hinv_p' : 1 / p' = (p - 1) / p := by dsimp [p']; field_simp
  have hB0 : 0 < B :=
    dyadicBekolleBonamiBp_B_pos hΩ_meas hΩ_sub hΩ_pos hw_Bp (hw_meas.pow_const q) hB
  let B₀ := (dyadicBekolleBonamiChar α Ω p (fun u ↦ w u ^ q)).toReal
  have hB₀_le : B₀ ≤ B := by
    dsimp [B₀]
    simpa [ENNReal.toReal_ofReal hB0.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hB
  let B_act := rfConstReal p q B₀
  have hB_act_ge : 1 ≤ B_act := one_le_rfConstReal p q B₀
  have hB_act_le : B_act ≤ B_op := rfConstReal_mono hp hq hB₀_le
  have hB_act_char : dyadicBekolleBonamiChar α Ω p (fun u ↦ w u ^ q) ≤ ENNReal.ofReal B₀ := by
    dsimp [B₀]
    rw [ENNReal.ofReal_toReal (isDyadicBekolleBonamiBp_iff.mp hw_Bp).2.2.2.ne]
  have hiter_meas : ∀ k : ℕ, Measurable (rfIter α Ω p q w k) := fun k ↦ by
    induction k with
    | zero => simp [rfIter]
    | succ k ih =>
      simp only [rfIter, Function.iterate_succ', Function.comp_apply]
      exact ((hw_meas.pow_const _).mul (measurable_dyadicBekolleBonamiMaximal α hΩ_meas _)).add
        ((hw_meas.pow_const _).mul
          ((measurable_dyadicBekolleBonamiMaximal α hΩ_meas _).pow_const _))
  have hiter_norm : ∀ k : ℕ,
      (∫⁻ z in Ω, rfIter α Ω p q w k z ^ p' ∂diskArea) ^ (1 / p') ≤
        ENNReal.ofReal B_act ^ k * diskArea Ω ^ (1 / p') := fun k ↦ by
    induction k with
    | zero => simp [rfIter]
    | succ k ih =>
      simp only [rfIter, Function.iterate_succ', Function.comp_apply]
      have hstep := lintegral_rfOp_rpow_le hΩ_meas hΩ_sub hΩ_pos hp hq hw_meas hw_Bp
        hB_act_char (hiter_meas k)
      rw [← hinv_p'] at hstep
      calc (∫⁻ z in Ω, rfOp α Ω p q w (rfIter α Ω p q w k) z ^ p' ∂diskArea) ^ (1 / p')
          ≤ ENNReal.ofReal B_act *
              (∫⁻ z in Ω, rfIter α Ω p q w k z ^ p' ∂diskArea) ^ (1 / p') := hstep
        _ ≤ ENNReal.ofReal B_act * (ENNReal.ofReal B_act ^ k * diskArea Ω ^ (1 / p')) := by gcongr
        _ = ENNReal.ofReal B_act ^ (k + 1) * diskArea Ω ^ (1 / p') := by
            rw [pow_succ']; ring
  let c₀ : ℝ≥0∞ := (ENNReal.ofReal (2 * B_act))⁻¹
  have hc₀_ne_top : c₀ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hR_int : (∫⁻ z in Ω, R z ^ p' ∂diskArea) ^ (1 / p') ≤
      ENNReal.ofReal 2 * diskArea Ω ^ (1 / p') := by
    let S : ℕ → ℂ → ℝ≥0∞ := fun N z ↦ ∑ k ∈ Finset.range N, c₀ ^ k * rfIter α Ω p q w k z
    have hS_mono : Monotone S := fun _ _ hmn z ↦
      Finset.sum_le_sum_of_subset (Finset.range_mono hmn)
    have hS_meas : ∀ N, Measurable (S N) := fun N ↦
      Finset.measurable_sum _ fun k _ ↦ (hiter_meas k).const_mul (c₀ ^ k)
    have hS_sup : ∀ z, (⨆ N : ℕ, S N z ^ p') = R z ^ p' := fun z ↦ by
      have h1 : (⨆ N : ℕ, S N z) = R z := ENNReal.tsum_eq_iSup_nat.symm
      rw [← h1]
      refine le_antisymm (iSup_le fun N ↦ ENNReal.rpow_le_rpow (le_iSup (fun N ↦ S N z) N)
        hp'0.le) ?_
      have htend : Tendsto (fun N ↦ S N z ^ p') atTop (𝓝 ((⨆ N, S N z) ^ p')) :=
        (ENNReal.continuous_rpow_const.tendsto _).comp
          (tendsto_atTop_iSup fun _ _ hmn ↦ Finset.sum_le_sum_of_subset (Finset.range_mono hmn))
      exact le_of_tendsto htend (.of_forall fun N ↦ le_iSup (fun N ↦ S N z ^ p') N)
    have hS_norm : ∀ N : ℕ, (∫⁻ z in Ω, S N z ^ p' ∂diskArea) ^ (1 / p') ≤
        ENNReal.ofReal 2 * diskArea Ω ^ (1 / p') := fun N ↦ by
      have hmink_N : ∀ M : ℕ,
          (∫⁻ z in Ω, (∑ k ∈ Finset.range M, c₀ ^ k * rfIter α Ω p q w k z) ^ p' ∂diskArea) ^
              (1 / p') ≤
            ∑ k ∈ Finset.range M,
              (∫⁻ z in Ω, (c₀ ^ k * rfIter α Ω p q w k z) ^ p' ∂diskArea) ^ (1 / p') := by
        intro M
        induction M with
        | zero =>
          simp_rw [Finset.range_zero, Finset.sum_empty, ENNReal.zero_rpow_of_pos hp'0,
            lintegral_zero, ENNReal.zero_rpow_of_pos (by positivity : 0 < 1 / p'), le_refl]
        | succ M ih =>
          simp_rw [Finset.sum_range_succ]
          have hadd := ENNReal.lintegral_Lp_add_le
            (f := fun z ↦ ∑ k ∈ Finset.range M, c₀ ^ k * rfIter α Ω p q w k z)
            (g := fun z ↦ c₀ ^ M * rfIter α Ω p q w M z) (μ := diskArea.restrict Ω)
            (Finset.measurable_sum _ fun k _ ↦ (hiter_meas k).const_mul (c₀ ^ k)).aemeasurable
            ((hiter_meas M).const_mul (c₀ ^ M)).aemeasurable hp'.le
          exact hadd.trans (add_le_add ih le_rfl)
      have hterm_le : ∀ k : ℕ,
          (∫⁻ z in Ω, (c₀ ^ k * rfIter α Ω p q w k z) ^ p' ∂diskArea) ^ (1 / p') ≤
            (2⁻¹ : ℝ≥0∞) ^ k * diskArea Ω ^ (1 / p') := fun k ↦ by
        have heq : (fun z ↦ (c₀ ^ k * rfIter α Ω p q w k z) ^ p') =
            fun z ↦ (c₀ ^ k) ^ p' * rfIter α Ω p q w k z ^ p' := by
          ext z; exact ENNReal.mul_rpow_of_nonneg _ _ hp'0.le
        rw [heq, lintegral_const_mul _ ((hiter_meas k).pow_const p'),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp'0.ne', ENNReal.rpow_one]
        have hcB : c₀ ^ k * ENNReal.ofReal B_act ^ k = (2⁻¹ : ℝ≥0∞) ^ k := by
          rw [← mul_pow]
          congr 1
          dsimp [c₀]
          rw [ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 2 = 2 by norm_num,
            ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num)), mul_assoc,
            ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by linarith)).ne'
              ENNReal.ofReal_ne_top, mul_one]
        calc c₀ ^ k * (∫⁻ z in Ω, rfIter α Ω p q w k z ^ p' ∂diskArea) ^ (1 / p')
            ≤ c₀ ^ k * (ENNReal.ofReal B_act ^ k * diskArea Ω ^ (1 / p')) := by
              gcongr; exact hiter_norm k
          _ = (2⁻¹ : ℝ≥0∞) ^ k * diskArea Ω ^ (1 / p') := by rw [← mul_assoc, hcB]
      calc (∫⁻ z in Ω, S N z ^ p' ∂diskArea) ^ (1 / p')
          ≤ ∑ k ∈ Finset.range N,
              (∫⁻ z in Ω, (c₀ ^ k * rfIter α Ω p q w k z) ^ p' ∂diskArea) ^ (1 / p') :=
            hmink_N N
        _ ≤ ∑ k ∈ Finset.range N, (2⁻¹ : ℝ≥0∞) ^ k * diskArea Ω ^ (1 / p') :=
            Finset.sum_le_sum fun k _ ↦ hterm_le k
        _ = (∑ k ∈ Finset.range N, (2⁻¹ : ℝ≥0∞) ^ k) * diskArea Ω ^ (1 / p') := by
            rw [← Finset.sum_mul]
        _ ≤ (∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k) * diskArea Ω ^ (1 / p') := by
            gcongr
            exact Summable.sum_le_tsum (Finset.range N) (fun _ _ ↦ bot_le)
              CompleteLattice.summable
        _ = ENNReal.ofReal 2 * diskArea Ω ^ (1 / p') := by
            rw [ENNReal.tsum_geometric]; norm_num
    have hL_sup : ∫⁻ z in Ω, R z ^ p' ∂diskArea = ⨆ N : ℕ, ∫⁻ z in Ω, S N z ^ p' ∂diskArea := by
      rw [← lintegral_iSup (fun N ↦ (hS_meas N).pow_const p')
        (fun _ _ hmn z ↦ ENNReal.rpow_le_rpow (hS_mono hmn z) hp'0.le)]
      exact setLIntegral_congr_fun hΩ_meas fun z _ ↦ (hS_sup z).symm
    rw [hL_sup, ← ENNReal.rpow_le_rpow_iff hp'0, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp'0.ne', ENNReal.rpow_one]
    exact iSup_le fun N ↦ (ENNReal.rpow_le_rpow_iff (by positivity : 0 < 1 / p')).mp <| by
      simpa only [← ENNReal.rpow_mul, mul_one_div_cancel hp'0.ne', ENNReal.rpow_one] using hS_norm N
  have hR_ae_fin : ∀ᵐ z ∂diskArea.restrict Ω, R z < ∞ := by
    have hR_pow_lt : ∫⁻ z in Ω, R z ^ p' ∂diskArea < ∞ := by
      have hbd := hR_int.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) (measure_ne_top diskArea Ω)))
      rwa [← ENNReal.rpow_lt_rpow_iff hp'0, ← ENNReal.rpow_mul, one_div_mul_cancel hp'0.ne',
        ENNReal.rpow_one, ENNReal.top_rpow_of_pos hp'0] at hbd
    have hR_meas : Measurable R := by
      have heq : R = fun z ↦ ⨆ N : ℕ, ∑ k ∈ Finset.range N, c₀ ^ k * rfIter α Ω p q w k z := by
        ext z; exact ENNReal.tsum_eq_iSup_nat
      rw [heq]
      exact .iSup fun _ ↦ Finset.measurable_sum _ fun k _ ↦ (hiter_meas k).const_mul _
    exact (ae_lt_top (hR_meas.pow_const p') hR_pow_lt.ne).mono fun z hz ↦ by
      by_contra! htop
      rw [top_le_iff.mp htop, ENNReal.top_rpow_of_pos hp'0] at hz
      exact lt_irrefl _ hz
  have hR_pt : ∀ z ∈ Ω, 1 ≤ R z ∧ R z < ∞ := fun z hz ↦ by
    refine ⟨one_le_rfSeries z, ?_⟩
    let n := dyadicGen z; let k := dyadicIdx α z
    let T := dyadicTopHalf α (1 / 2) n k
    have hT_meas : MeasurableSet T := by
      dsimp [T]; rw [dyadicTopHalf_def]; exact measurableSet_carlesonTopHalf
    have hT_pos : 0 < diskArea T := diskArea_dyadicTopHalf_pos (by norm_num) (by norm_num) n k
    have hT_sub : T ⊆ Ω := hΩ.dyadicTopHalf_subset_of_mem hz
    have hae_T : ∀ᵐ u ∂diskArea.restrict T, u ∈ T ∧ R u < ∞ :=
      (ae_restrict_mem hT_meas).and (ae_mono (Measure.restrict_mono hT_sub le_rfl) hR_ae_fin)
    have : NeBot (ae (diskArea.restrict T)) :=
      ae_neBot.mpr (by simpa [Measure.restrict_apply' hT_meas] using hT_pos.ne')
    obtain ⟨u, huT, hu_fin⟩ := hae_T.exists
    have hrat := rfSeries_topHalf_ratio hΩ hp hp2 hq hw_osc hz huT
    exact hrat.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu_fin)
  have hR_op : ∀ z : ℂ, rfOp α Ω p q w R z ≤ ENNReal.ofReal (2 * B_op) * R z := fun z ↦ by
    have hR_eq : R = fun u ↦ ∑' k : ℕ, c₀ ^ k * rfIter α Ω p q w k u := rfl
    have htsum := rfOp_tsum_le (α := α) (q := q) hΩ_meas hp hp2 hw_meas (c := fun k ↦ c₀ ^ k)
      (fun k ↦ ENNReal.pow_ne_top hc₀_ne_top) hiter_meas z
    rw [hR_eq]
    refine htsum.trans ?_
    have hstep : ∀ k, c₀ ^ k * rfOp α Ω p q w (rfIter α Ω p q w k) z =
        ENNReal.ofReal (2 * B_act) * (c₀ ^ (k + 1) * rfIter α Ω p q w (k + 1) z) := fun k ↦ by
      have hsucc : rfOp α Ω p q w (rfIter α Ω p q w k) z = rfIter α Ω p q w (k + 1) z := by
        rw [rfIter, rfIter, Function.iterate_succ_apply']
      rw [hsucc, pow_succ', ← mul_assoc, ← mul_assoc (ENNReal.ofReal (2 * B_act))]
      dsimp [c₀]
      rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top,
        one_mul]
    have htsum_eq : (∑' k : ℕ, c₀ ^ k * rfOp α Ω p q w (rfIter α Ω p q w k) z) =
        ENNReal.ofReal (2 * B_act) * ∑' k, c₀ ^ (k + 1) * rfIter α Ω p q w (k + 1) z := by
      simp_rw [hstep, ENNReal.tsum_mul_left]
    have htail : (∑' k : ℕ, c₀ ^ (k + 1) * rfIter α Ω p q w (k + 1) z) ≤ R z := by
      have hR_sum : R z = ∑' k : ℕ, c₀ ^ k * rfIter α Ω p q w k z := rfl
      rw [hR_sum, ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
      refine iSup_le fun N ↦ ?_
      calc ∑ k ∈ Finset.range N, c₀ ^ (k + 1) * rfIter α Ω p q w (k + 1) z
          ≤ ∑ k ∈ Finset.range N, c₀ ^ (k + 1) * rfIter α Ω p q w (k + 1) z +
              c₀ ^ 0 * rfIter α Ω p q w 0 z := le_self_add
        _ = ∑ k ∈ Finset.range (N + 1), c₀ ^ k * rfIter α Ω p q w k z :=
              (Finset.sum_range_succ' (fun k ↦ c₀ ^ k * rfIter α Ω p q w k z) N).symm
        _ ≤ ⨆ M : ℕ, ∑ k ∈ Finset.range M, c₀ ^ k * rfIter α Ω p q w k z :=
              le_iSup (fun M ↦ ∑ k ∈ Finset.range M, c₀ ^ k * rfIter α Ω p q w k z) (N + 1)
    calc (∑' k, c₀ ^ k * rfOp α Ω p q w (rfIter α Ω p q w k) z)
        = ENNReal.ofReal (2 * B_act) * ∑' k, c₀ ^ (k + 1) * rfIter α Ω p q w (k + 1) z :=
          htsum_eq
      _ ≤ ENNReal.ofReal (2 * B_act) * R z := by gcongr
      _ ≤ ENNReal.ofReal (2 * B_op) * R z := by gcongr
  refine ⟨hR_pt, fun z hz u hu ↦ rfSeries_topHalf_ratio hΩ hp hp2 hq hw_osc hz hu, ?_, hR_op⟩
  rwa [← hinv_p']

end Complex


