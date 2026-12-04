module

public import PaperLib.InformationTheory.Entropy.CumulativePast.Basic
public import PaperLib.Statistics.Survival.Orderings

import Mathlib.Analysis.Convex.Deriv

/-!
# Density-Free Stochastic and Dispersive Ordering for WFGCPE

Density-free comparisons for weighted fractional generalized cumulative past entropy (WFGCPE):
Shaked–Shanthikumar Theorem 3.B.13(a) (`DispersiveLe μ ν` + left-support condition implies
`StochOrderLe μ ν`), the unimodal superlevel-set decomposition of `u ↦ u * (-log u) ^ γ`, and
monotone-weight WFGCPE comparisons under `DispersiveLe` and `StochOrderLe` (including finite-horizon
truncation corollaries).

## Main declarations

- `InformationTheory.stochOrderLe_of_dispersiveLe_of_Iio_zero_of_cdf_pos`:
  Shaked–Shanthikumar Theorem 3.B.13(a).
- `InformationTheory.weightedFracCumPastEntropy_le_of_dispersiveLe_of_stochOrderLe`:
  unimodal layer-cake WFGCPE comparison under `DispersiveLe` and `StochOrderLe`.
- `InformationTheory.weightedFracCumPastEntropy_ofReal_le_of_measure_Ioi_eq_zero`,
  `InformationTheory.weightedFracCumPastEntropy_ofReal_le_top_of_measure_Ioi_eq_zero`:
  finite-horizon corollaries.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace InformationTheory

section StochasticOrdering

/-- Shaked–Shanthikumar Theorem 3.B.13(a): if `μ ≤_disp ν`, `ν (Set.Iio 0) = 0`, and
`0 < cdf μ x` for every `x > 0`, then `μ ≤_st ν` (`StochOrderLe μ ν`). -/
theorem stochOrderLe_of_dispersiveLe_of_Iio_zero_of_cdf_pos {μ ν : Measure ℝ}
    [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iio 0) = 0) (hcdf_pos : ∀ x > 0, 0 < cdf μ x)
    (hdisp : DispersiveLe μ ν) : StochOrderLe μ ν := by
  rw [stochOrderLe_iff_quantile_le]
  intro q hq0 hq1
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set p : ℝ := min q (cdf μ ε) / 2
  have hq_min : p < q := by
    have : p ≤ q / 2 := by dsimp only [p]; linarith [min_le_left q (cdf μ ε)]
    linarith
  have hp0 : 0 < p := by
    dsimp only [p]
    exact half_pos (lt_min hq0 (hcdf_pos ε hε))
  have hp1 : p < 1 := hq_min.trans hq1
  have hp_cdf : p ≤ cdf μ ε := (min_le_right q (cdf μ ε)).trans' (by
    have := lt_min hq0 (hcdf_pos ε hε); dsimp only [p]; linarith)
  have hμp : μ.quantile p ≤ ε := (Measure.quantile_le_iff μ hp0 hp1).mpr hp_cdf
  have hν_ae : ∀ᵐ x ∂ν, x ∈ Set.Ici (0 : ℝ) := by
    rw [ae_iff]; convert hν0 using 2; ext x; simp
  have hνp : 0 ≤ ν.quantile p := ordConnected_Ici.quantile_mem hν_ae hp0 hp1
  have hd := (dispersiveLe_iff.mp hdisp) hp0 hq_min hq1
  linarith

private lemma mul_neg_log_rpow_strictMonoOn {γ : ℝ} (hγ : 0 < γ) :
    StrictMonoOn (fun u : ℝ ↦ u * (-Real.log u) ^ γ) (Set.Ioc 0 (Real.exp (-γ))) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  set t₁ : ℝ := -Real.log u₁
  set t₂ : ℝ := -Real.log u₂
  have ht2_ge : γ ≤ t₂ := by
    dsimp only [t₂]
    have := Real.log_le_log hu₂.1 hu₂.2
    rw [Real.log_exp] at this
    linarith
  have ht_lt : t₂ < t₁ := neg_lt_neg (Real.log_lt_log hu₁.1 hlt)
  set g : ℝ → ℝ := fun t ↦ Real.exp (-t) * t ^ γ
  have hgu1 : u₁ * (-Real.log u₁) ^ γ = g t₁ := by simp [g, t₁, Real.exp_log hu₁.1]
  have hgu2 : u₂ * (-Real.log u₂) ^ γ = g t₂ := by simp [g, t₂, Real.exp_log hu₂.1]
  dsimp only
  rw [hgu1, hgu2]
  have hg_anti : StrictAntiOn g (Set.Ici γ) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici γ) ?_ ?_
    · exact ((Real.continuous_exp.comp continuous_neg).mul
        (Real.continuous_rpow_const hγ.le)).continuousOn
    · intro t ht
      have ht_gt : γ < t := by simpa [interior_Ici] using ht
      have ht_pos : 0 < t := hγ.trans ht_gt
      have hd1 : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_neg t).exp
      have hd2 : HasDerivAt (fun s ↦ s ^ γ) (γ * t ^ (γ - 1)) t := by
        simpa using (hasDerivAt_id t).rpow_const (Or.inl ht_pos.ne')
      have hd : HasDerivAt g ((-Real.exp (-t)) * t ^ γ + Real.exp (-t) * (γ * t ^ (γ - 1))) t :=
        hd1.mul hd2
      rw [hd.deriv]
      have hpow : t ^ γ = t * t ^ (γ - 1) := by
        rw [← Real.rpow_one_add' ht_pos.le (by linarith : 1 + (γ - 1) ≠ 0)]
        congr 1; ring
      have hsimp : (-Real.exp (-t)) * t ^ γ + Real.exp (-t) * (γ * t ^ (γ - 1)) =
          Real.exp (-t) * t ^ (γ - 1) * (γ - t) := by rw [hpow]; ring
      rw [hsimp]
      exact mul_neg_of_pos_of_neg (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos ht_pos _))
        (by linarith)
  exact hg_anti ht2_ge (ht2_ge.trans ht_lt.le) ht_lt

private lemma mul_neg_log_rpow_strictAntiOn {γ : ℝ} (hγ : 0 < γ) :
    StrictAntiOn (fun u : ℝ ↦ u * (-Real.log u) ^ γ) (Set.Ico (Real.exp (-γ)) 1) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  have hu1_pos : 0 < u₁ := (Real.exp_pos _).trans_le hu₁.1
  have hu2_pos : 0 < u₂ := hu1_pos.trans hlt
  set t₁ : ℝ := -Real.log u₁
  set t₂ : ℝ := -Real.log u₂
  have ht2_pos : 0 < t₂ := neg_pos.mpr (Real.log_neg hu2_pos hu₂.2)
  have ht1_le : t₁ ≤ γ := by
    dsimp only [t₁]
    have := Real.log_le_log (Real.exp_pos _) hu₁.1
    rw [Real.log_exp] at this
    linarith
  have ht_lt : t₂ < t₁ := neg_lt_neg (Real.log_lt_log hu1_pos hlt)
  set g : ℝ → ℝ := fun t ↦ Real.exp (-t) * t ^ γ
  have hgu1 : u₁ * (-Real.log u₁) ^ γ = g t₁ := by simp [g, t₁, Real.exp_log hu1_pos]
  have hgu2 : u₂ * (-Real.log u₂) ^ γ = g t₂ := by simp [g, t₂, Real.exp_log hu2_pos]
  dsimp only
  rw [hgu1, hgu2]
  have hg_mono : StrictMonoOn g (Set.Ioc 0 γ) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 γ) ?_ ?_
    · exact ((Real.continuous_exp.comp continuous_neg).mul
        (Real.continuous_rpow_const hγ.le)).continuousOn
    · intro t ht
      have ht_mem : t ∈ Set.Ioo 0 γ := by simpa [interior_Ioc] using ht
      have hd1 : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_neg t).exp
      have hd2 : HasDerivAt (fun s ↦ s ^ γ) (γ * t ^ (γ - 1)) t := by
        simpa using (hasDerivAt_id t).rpow_const (Or.inl ht_mem.1.ne')
      have hd : HasDerivAt g ((-Real.exp (-t)) * t ^ γ + Real.exp (-t) * (γ * t ^ (γ - 1))) t :=
        hd1.mul hd2
      rw [hd.deriv]
      have hpow : t ^ γ = t * t ^ (γ - 1) := by
        rw [← Real.rpow_one_add' ht_mem.1.le (by linarith : 1 + (γ - 1) ≠ 0)]
        congr 1; ring
      have hsimp : (-Real.exp (-t)) * t ^ γ + Real.exp (-t) * (γ * t ^ (γ - 1)) =
          Real.exp (-t) * t ^ (γ - 1) * (γ - t) := by rw [hpow]; ring
      rw [hsimp]
      exact mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos ht_mem.1 _))
        (by linarith [ht_mem.2])
  exact hg_mono ⟨ht2_pos, ht_lt.le.trans ht1_le⟩ ⟨ht2_pos.trans ht_lt, ht1_le⟩ ht_lt

private lemma superlevel_mul_neg_log_rpow_eq_Ioo {γ y : ℝ} (hγ : 0 < γ) (hy : 0 < y)
    (hne : {u ∈ Set.Icc (0 : ℝ) 1 | y < u * (-Real.log u) ^ γ}.Nonempty) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧
      {u ∈ Set.Icc (0 : ℝ) 1 | y < u * (-Real.log u) ^ γ} = Set.Ioo a b := by
  set φ : ℝ → ℝ := fun u ↦ u * (-Real.log u) ^ γ
  set U : Set ℝ := {u ∈ Set.Icc (0 : ℝ) 1 | y < φ u}
  have hcont : ContinuousOn φ (Set.Icc 0 1) := continuousOn_mul_neg_log_rpow hγ
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = 0 := by simp [φ, Real.zero_rpow hγ.ne']
  have hU_sub : U ⊆ Set.Ioo (0 : ℝ) 1 := fun u hu ↦
    ⟨hu.1.1.lt_of_ne fun h ↦ by have hlt : y < φ 0 := h ▸ hu.2; rw [hφ0] at hlt; linarith,
      hu.1.2.lt_of_ne fun h ↦ by have hlt : y < φ 1 := h ▸ hu.2; rw [hφ1] at hlt; linarith⟩
  have hU_ord : U.OrdConnected := by
    refine ⟨fun u₁ hu₁ u₂ hu₂ s hs ↦ ?_⟩
    have hu1_pos : 0 < u₁ := (hU_sub hu₁).1
    have hu2_lt1 : u₂ < 1 := (hU_sub hu₂).2
    refine ⟨⟨hu1_pos.le.trans hs.1, hs.2.trans hu2_lt1.le⟩, ?_⟩
    set m : ℝ := Real.exp (-γ)
    rcases le_or_gt s m with hsm | hms
    · exact hu₁.2.trans_le ((mul_neg_log_rpow_strictMonoOn hγ).monotoneOn
        ⟨hu1_pos, hs.1.trans hsm⟩ ⟨hu1_pos.trans_le hs.1, hsm⟩ hs.1)
    · exact hu₂.2.trans_le ((mul_neg_log_rpow_strictAntiOn hγ).antitoneOn
        ⟨hms.le, (hs.2.trans_lt hu2_lt1)⟩ ⟨hms.le.trans hs.2, hu2_lt1⟩ hs.2)
  have hU_open : IsOpen U := isOpen_iff_mem_nhds.mpr fun s hs ↦ by
    have hsIoo := hU_sub hs
    filter_upwards [Ioo_mem_nhds hsIoo.1 hsIoo.2,
      (hcont.continuousAt (Icc_mem_nhds hsIoo.1 hsIoo.2)).eventually (eventually_gt_nhds hs.2)]
      with _ ht hgt
    exact ⟨Set.Ioo_subset_Icc_self ht, hgt⟩
  have hU_bddB : BddBelow U := ⟨0, fun _ h ↦ h.1.1⟩
  have hU_bddA : BddAbove U := ⟨1, fun _ h ↦ h.1.2⟩
  set a : ℝ := sInf U; set b : ℝ := sSup U
  have hU_eq : U = Set.Ioo a b := by
    ext s; constructor
    · intro hs
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open s hs
      have h1 : s - ε / 2 ∈ U := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith)
      have h2 : s + ε / 2 ∈ U := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith)
      exact ⟨(csInf_le hU_bddB h1).trans_lt (by linarith),
        (by linarith : s < s + ε / 2).trans_le (le_csSup hU_bddA h2)⟩
    · rintro ⟨has, hsb⟩
      obtain ⟨u, huU, hus⟩ := exists_lt_of_csInf_lt hne has
      obtain ⟨v, hvU, hsv⟩ := exists_lt_of_lt_csSup hne hsb
      exact hU_ord.out huU hvU ⟨hus.le, hsv.le⟩
  have ha0 : 0 ≤ a := le_csInf hne fun _ hs ↦ hs.1.1
  have hb1 : b ≤ 1 := csSup_le hne fun _ hs ↦ hs.1.2
  obtain ⟨s₀, hs₀⟩ := hne
  have hab : a < b := by rw [hU_eq] at hs₀; exact hs₀.1.trans hs₀.2
  have ha_pos : 0 < a := by
    by_contra ha_le; have ha_eq : a = 0 := le_antisymm (not_lt.mp ha_le) ha0
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousWithinAt_iff.mp
      (hcont 0 (Set.left_mem_Icc.mpr zero_le_one)) (y / 2) (half_pos hy)
    have hxU : min (b / 2) (δ / 2) ∈ U := by
      rw [hU_eq, ha_eq]; exact ⟨lt_min (half_pos (by linarith)) (half_pos hδ),
        (min_le_left _ _).trans_lt (half_lt_self (by linarith))⟩
    have hgx := hδ_lt hxU.1 (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos (by linarith)) (half_pos hδ))]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ))
    rw [Real.dist_eq, hφ0, sub_zero, abs_lt] at hgx; linarith [hxU.2]
  have hb_lt1 : b < 1 := by
    by_contra hb_ge; have hb_eq : b = 1 := le_antisymm hb1 (not_lt.mp hb_ge)
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousWithinAt_iff.mp
      (hcont 1 (Set.right_mem_Icc.mpr zero_le_one)) (y / 2) (half_pos hy)
    have hxU : max ((a + 1) / 2) (1 - δ / 2) ∈ U := by
      rw [hU_eq, hb_eq]; exact ⟨(by linarith : a < (a + 1) / 2).trans_le (le_max_left _ _),
        max_lt (by linarith) (by linarith)⟩
    have hgx := hδ_lt hxU.1 (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (max_lt (by linarith) (by linarith)))]
      linarith [le_max_right ((a + 1) / 2) (1 - δ / 2)])
    rw [Real.dist_eq, hφ1, sub_zero, abs_lt] at hgx; linarith [hxU.2]
  exact ⟨a, b, ha_pos, hab, hb_lt1, hU_eq⟩

private lemma upperQuantile_le_of_stochOrderLe {μ ν : Measure ℝ} (hst : StochOrderLe μ ν)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : μ.upperQuantile a ≤ ν.upperQuantile a := by
  have hcdf : ∀ x, cdf ν x ≤ cdf μ x := stochOrderLe_iff_cdf_le.mp hst
  rw [Measure.upperQuantile_def, Measure.upperQuantile_def]
  exact csInf_le_csInf (Measure.bddBelow_setOf_lt_cdf μ ha0)
    (Measure.nonempty_setOf_lt_cdf ν ha1) fun x hx ↦ hx.trans_le (hcdf x)

private lemma upperQuantile_sub_le_of_dispersiveLe' {μ ν : Measure ℝ} (hdisp : DispersiveLe μ ν)
    {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1) :
    μ.quantile q - μ.upperQuantile p ≤ ν.quantile q - ν.upperQuantile p := by
  have htend : ∀ η : Measure ℝ,
      Tendsto η.quantile (𝓝[>] p) (𝓝 (η.upperQuantile p)) := fun η ↦ by
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT hpq] with r hr
      exact ha.trans_le (Measure.upperQuantile_le_quantile η hp hr.1 (hr.2.trans hq))
    · filter_upwards [Ioo_mem_nhdsGT hpq,
        (Measure.continuousWithinAt_Ioi_upperQuantile η hp).eventually
          (eventually_lt_nhds hb)] with r hr hrb
      exact (Measure.quantile_le_upperQuantile η (hp.trans hr.1) (hr.2.trans hq)).trans_lt hrb
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.sub (htend μ))
    (tendsto_const_nhds.sub (htend ν)) ?_
  filter_upwards [Ioo_mem_nhdsGT hpq] with r hr
  exact (dispersiveLe_iff.mp hdisp) (hp.trans hr.1) hr.2 hq

/-- Density-free unimodal layer-cake comparison for WFGCPE: if `μ, ν` are probability laws on
`[0, ∞)` satisfying `DispersiveLe μ ν` and `StochOrderLe μ ν`, `0 < γ`, and `ψ ≥ 0` is monotone on
`(0, ∞)`, then `weightedFracCumPastEntropy μ ψ γ ⊤ ≤ weightedFracCumPastEntropy ν ψ γ ⊤`.
Atoms are allowed. -/
theorem weightedFracCumPastEntropy_le_of_dispersiveLe_of_stochOrderLe {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ0 : μ (Set.Iio 0) = 0) (hν0 : ν (Set.Iio 0) = 0)
    (hdisp : DispersiveLe μ ν) (hst : StochOrderLe μ ν)
    {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ) (hψ_nn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ ψ x)
    (hψ_mono : MonotoneOn ψ (Set.Ioi 0)) {γ : ℝ} (hγ : 0 < γ)
    (hν_int : IntegrableOn (fun x ↦ ψ x * cdf ν x * (-Real.log (cdf ν x)) ^ γ)
      (Set.Ioi 0)) :
    weightedFracCumPastEntropy μ ψ γ ⊤ ≤ weightedFracCumPastEntropy ν ψ γ ⊤ := by
  rw [weightedFracCumPastEntropy_def, weightedFracCumPastEntropy_def, supportInterval_top]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith)).le)
  set φ : ℝ → ℝ := fun u ↦ u * (-Real.log u) ^ γ
  have hφ_nn : ∀ u, 0 ≤ u → u ≤ 1 → 0 ≤ φ u := fun u hu0 hu1 ↦
    mul_nonneg hu0 (Real.rpow_nonneg (neg_log_nonneg_of_Icc hu0 hu1) γ)
  have hton_id : ∀ η : Measure ℝ,
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (ψ x * φ (cdf η x)) =
        ∫⁻ y in Set.Ioi (0 : ℝ),
          ∫⁻ x in {x : ℝ | 0 < x ∧ y < φ (cdf η x)}, ENNReal.ofReal (ψ x) := fun η ↦ by
    have hK_meas : Measurable (uncurry fun x y : ℝ ↦
        if y < φ (cdf η x) then ENNReal.ofReal (ψ x) else 0) :=
      Measurable.ite
        (measurableSet_lt measurable_snd
          (((monotone_cdf η).measurable.mul
            (((monotone_cdf η).measurable.log.neg).pow_const γ)).comp measurable_fst))
        (hψ_meas.comp measurable_fst).ennreal_ofReal measurable_const
    have hinner_x : ∀ x ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal (ψ x * φ (cdf η x)) =
          ∫⁻ y in Set.Ioi (0 : ℝ),
            if y < φ (cdf η x) then ENNReal.ofReal (ψ x) else 0 := fun x hx ↦ by
      have hind : (fun y : ℝ ↦ if y < φ (cdf η x) then ENNReal.ofReal (ψ x) else 0) =
          (Set.Iio (φ (cdf η x))).indicator (fun _ ↦ ENNReal.ofReal (ψ x)) := by
        ext y; by_cases hy : y < φ (cdf η x) <;> simp [hy]
      rw [hind, lintegral_indicator measurableSet_Iio, lintegral_const,
        Measure.restrict_restrict measurableSet_Iio, Set.Iio_inter_Ioi,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo,
        sub_zero, ENNReal.ofReal_mul (hψ_nn x hx), mul_comm]
    calc ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (ψ x * φ (cdf η x))
        = ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ),
            if y < φ (cdf η x) then ENNReal.ofReal (ψ x) else 0 :=
          setLIntegral_congr_fun measurableSet_Ioi hinner_x
      _ = ∫⁻ y in Set.Ioi (0 : ℝ), ∫⁻ x in Set.Ioi (0 : ℝ),
            if y < φ (cdf η x) then ENNReal.ofReal (ψ x) else 0 :=
          lintegral_lintegral_swap hK_meas.aemeasurable
      _ = ∫⁻ y in Set.Ioi (0 : ℝ),
            ∫⁻ x in {x : ℝ | 0 < x ∧ y < φ (cdf η x)}, ENNReal.ofReal (ψ x) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
          have hset : {x : ℝ | 0 < x ∧ y < φ (cdf η x)} =
              Set.Ioi (0 : ℝ) ∩ {x : ℝ | y < φ (cdf η x)} := by ext x; simp
          have hmeas_s : MeasurableSet {x : ℝ | y < φ (cdf η x)} :=
            measurableSet_lt measurable_const
              ((monotone_cdf η).measurable.mul
                (((monotone_cdf η).measurable.log.neg).pow_const γ))
          rw [hset, ← lintegral_indicator measurableSet_Ioi,
            ← lintegral_indicator (measurableSet_Ioi.inter hmeas_s)]
          congr 1; ext x
          by_cases hx1 : 0 < x <;> by_cases hx2 : y < φ (cdf η x) <;> simp [hx1, hx2]
  have h_le_lin :
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (ψ x * φ (cdf μ x)) ≤
        ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (ψ x * φ (cdf ν x)) := by
    rw [hton_id μ, hton_id ν]
    refine setLIntegral_mono' measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    by_cases hne : {u ∈ Set.Icc (0 : ℝ) 1 | y < φ u}.Nonempty
    · obtain ⟨a, b, ha, hab, hb, hU⟩ := superlevel_mul_neg_log_rpow_eq_Ioo hγ hy hne
      have hset_eq : ∀ (η : Measure ℝ) [IsProbabilityMeasure η], η (Set.Iio 0) = 0 →
          ∫⁻ x in {x : ℝ | 0 < x ∧ y < φ (cdf η x)}, ENNReal.ofReal (ψ x) =
            ∫⁻ x in Set.Ioo (η.upperQuantile a) (η.quantile b), ENNReal.ofReal (ψ x) :=
        fun η _ hη0 ↦ by
        have hη_ae : ∀ᵐ x ∂η, x ∈ Set.Ici (0 : ℝ) := by
          rw [ae_iff]; convert hη0 using 2; ext x; simp
        have h0_up : 0 ≤ η.upperQuantile a :=
          (ordConnected_Ici.quantile_mem hη_ae ha (hab.trans hb)).trans
            (Measure.quantile_le_upperQuantile η ha (hab.trans hb))
        have hsub1 : Set.Ioo (η.upperQuantile a) (η.quantile b) ⊆
            {x : ℝ | 0 < x ∧ y < φ (cdf η x)} := fun x hx ↦ by
          refine ⟨h0_up.trans_lt hx.1, ?_⟩
          have hmem : cdf η x ∈ Set.Ioo a b :=
            ⟨Measure.lt_cdf_of_upperQuantile_lt η (hab.trans hb) hx.1,
              (Measure.lt_quantile_iff η (ha.trans hab) hb).mp hx.2⟩
          have hmemU : cdf η x ∈ {u ∈ Set.Icc (0 : ℝ) 1 | y < φ u} := hU ▸ hmem
          exact hmemU.2
        have hsub2 : {x : ℝ | 0 < x ∧ y < φ (cdf η x)} ⊆
            Set.Icc (η.upperQuantile a) (η.quantile b) := fun x hx ↦ by
          have hmemU : cdf η x ∈ {u ∈ Set.Icc (0 : ℝ) 1 | y < φ u} :=
            ⟨⟨cdf_nonneg η x, cdf_le_one η x⟩, hx.2⟩
          rw [hU] at hmemU
          exact ⟨Measure.upperQuantile_le_of_lt_cdf η ha hmemU.1,
            ((Measure.lt_quantile_iff η (ha.trans hab) hb).mpr hmemU.2).le⟩
        exact le_antisymm
          ((lintegral_mono_set hsub2).trans_eq (setLIntegral_congr Ioo_ae_eq_Icc).symm)
          (lintegral_mono_set hsub1)
      rw [hset_eq μ hμ0, hset_eq ν hν0]
      set u₁ := μ.upperQuantile a; set u₂ := μ.quantile b
      set v₁ := ν.upperQuantile a; set v₂ := ν.quantile b
      have hu1_nn : 0 ≤ u₁ := by
        have hμ_ae : ∀ᵐ x ∂μ, x ∈ Set.Ici (0 : ℝ) := by
          rw [ae_iff]; convert hμ0 using 2; ext x; simp
        exact (ordConnected_Ici.quantile_mem hμ_ae ha (hab.trans hb)).trans
          (Measure.quantile_le_upperQuantile μ ha (hab.trans hb))
      rcases le_or_gt u₂ u₁ with hle | hlt
      · rw [Set.Ioo_eq_empty (not_lt.mpr hle), setLIntegral_empty]
        exact bot_le
      · set δ : ℝ := u₂ - u₁
        have huv : u₁ ≤ v₁ := upperQuantile_le_of_stochOrderLe hst ha (hab.trans hb)
        have hdisp_ab : δ ≤ v₂ - v₁ := upperQuantile_sub_le_of_dispersiveLe' hdisp ha hab hb
        have hv_sub : Set.Ioo v₁ (v₁ + δ) ⊆ Set.Ioo v₁ v₂ :=
          Set.Ioo_subset_Ioo_right (by linarith)
        have hshift_u : ∫⁻ x in Set.Ioo u₁ u₂, ENNReal.ofReal (ψ x) =
            ∫⁻ t in Set.Ioo (0 : ℝ) δ, ENNReal.ofReal (ψ (u₁ + t)) := by
          rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
            ← lintegral_add_left_eq_self
              (fun t ↦ (Set.Ioo (0 : ℝ) δ).indicator (fun t ↦ ENNReal.ofReal (ψ (u₁ + t))) t)
              (-u₁)]
          refine lintegral_congr fun x ↦ ?_
          by_cases hx : x ∈ Set.Ioo u₁ u₂
          · have hx0 : -u₁ + x ∈ Set.Ioo (0 : ℝ) δ :=
              ⟨by linarith [hx.1], by dsimp [δ]; linarith [hx.2]⟩
            rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx0, add_neg_cancel_left]
          · have hx0 : -u₁ + x ∉ Set.Ioo (0 : ℝ) δ := fun h ↦ hx ⟨by linarith [h.1], by
              dsimp [δ] at h; linarith [h.2]⟩
            rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx0]
        have hshift_v : ∫⁻ x in Set.Ioo v₁ (v₁ + δ), ENNReal.ofReal (ψ x) =
            ∫⁻ t in Set.Ioo (0 : ℝ) δ, ENNReal.ofReal (ψ (v₁ + t)) := by
          rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
            ← lintegral_add_left_eq_self
              (fun t ↦ (Set.Ioo (0 : ℝ) δ).indicator (fun t ↦ ENNReal.ofReal (ψ (v₁ + t))) t)
              (-v₁)]
          refine lintegral_congr fun x ↦ ?_
          by_cases hx : x ∈ Set.Ioo v₁ (v₁ + δ)
          · have hx0 : -v₁ + x ∈ Set.Ioo (0 : ℝ) δ := ⟨by linarith [hx.1], by linarith [hx.2]⟩
            rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx0, add_neg_cancel_left]
          · have hx0 : -v₁ + x ∉ Set.Ioo (0 : ℝ) δ :=
              fun h ↦ hx ⟨by linarith [h.1], by linarith [h.2]⟩
            rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx0]
        rw [hshift_u]
        refine (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_).trans
          (hshift_v.symm ▸ lintegral_mono_set hv_sub)
        exact ENNReal.ofReal_le_ofReal (hψ_mono (hu1_nn.trans_lt (by linarith [ht.1]))
          ((hu1_nn.trans huv).trans_lt (by linarith [ht.1])) (by linarith))
    · have hemp : ∀ η : Measure ℝ, {x : ℝ | 0 < x ∧ y < φ (cdf η x)} = ∅ := fun η ↦
        eq_empty_of_forall_notMem fun x hx ↦ hne ⟨cdf η x, ⟨cdf_nonneg η x, cdf_le_one η x⟩, hx.2⟩
      rw [hemp μ, hemp ν, setLIntegral_empty]
  have hmeas_g : ∀ η : Measure ℝ,
      AEStronglyMeasurable (fun x ↦ ψ x * φ (cdf η x)) (volume.restrict (Set.Ioi 0)) := fun η ↦
    (hψ_meas.mul ((monotone_cdf η).measurable.mul
      (((monotone_cdf η).measurable.log.neg).pow_const γ))).aestronglyMeasurable
  have hnn_g : ∀ η : Measure ℝ,
      0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun x ↦ ψ x * φ (cdf η x) := fun η ↦
    ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
      mul_nonneg (hψ_nn x hx) (hφ_nn _ (cdf_nonneg η x) (cdf_le_one η x))
  have hν_ne_top : (∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (ψ x * φ (cdf ν x))) ≠ ⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable (hmeas_g ν) (hnn_g ν)).mpr
      (hν_int.congr_fun (fun x _ ↦ by dsimp [φ]; ring) measurableSet_Ioi)
  rw [show (fun x ↦ ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ) = fun x ↦ ψ x * φ (cdf μ x) from
        funext fun x ↦ by simp [φ, mul_assoc],
    show (fun x ↦ ψ x * cdf ν x * (-Real.log (cdf ν x)) ^ γ) = fun x ↦ ψ x * φ (cdf ν x) from
        funext fun x ↦ by simp [φ, mul_assoc],
    integral_eq_lintegral_of_nonneg_ae (hnn_g μ) (hmeas_g μ),
    integral_eq_lintegral_of_nonneg_ae (hnn_g ν) (hmeas_g ν)]
  exact ENNReal.toReal_mono hν_ne_top h_le_lin

/-- Finite-horizon dispersive/stochastic-order comparison when `ν (Set.Ioi b) = 0`:
since `StochOrderLe μ ν` forces `μ (Set.Ioi b) = 0`, both truncated entropies coincide with their
infinite-horizon values. -/
theorem weightedFracCumPastEntropy_ofReal_le_of_measure_Ioi_eq_zero {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ0 : μ (Set.Iio 0) = 0) (hν0 : ν (Set.Iio 0) = 0)
    {b : ℝ} (hνb : ν (Set.Ioi b) = 0)
    (hdisp : DispersiveLe μ ν) (hst : StochOrderLe μ ν)
    {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ) (hψ_nn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ ψ x)
    (hψ_mono : MonotoneOn ψ (Set.Ioi 0)) {γ : ℝ} (hγ : 0 < γ)
    (hν_int : IntegrableOn (fun x ↦ ψ x * cdf ν x * (-Real.log (cdf ν x)) ^ γ)
      (Set.Ioo 0 b)) :
    weightedFracCumPastEntropy μ ψ γ (ENNReal.ofReal b) ≤
      weightedFracCumPastEntropy ν ψ γ (ENNReal.ofReal b) := by
  have hcdf_νb : cdf ν b = 1 := by
    have hreal : 1 - cdf ν b = ν.real (Set.Ioi b) :=
      (Measure.measureReal_Ioi_eq_one_sub_cdf ν b).symm
    rw [measureReal_def, hνb, ENNReal.toReal_zero] at hreal
    linarith
  have hcdf_μb : cdf μ b = 1 :=
    le_antisymm (cdf_le_one μ b) (hcdf_νb ▸ stochOrderLe_iff_cdf_le.mp hst b)
  have hμb : μ (Set.Ioi b) = 0 := by
    have hreal : 1 - cdf μ b = μ.real (Set.Ioi b) :=
      (Measure.measureReal_Ioi_eq_one_sub_cdf μ b).symm
    rw [hcdf_μb, sub_self, eq_comm] at hreal
    exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp hreal
  have hν_int_top : IntegrableOn (fun x ↦ ψ x * cdf ν x * (-Real.log (cdf ν x)) ^ γ)
      (Set.Ioi 0) := by
    have hae : (Set.Ioi (0 : ℝ)).indicator
        (fun x ↦ ψ x * cdf ν x * (-Real.log (cdf ν x)) ^ γ) =ᵐ[volume]
        (Set.Ioo 0 b).indicator (fun x ↦ ψ x * cdf ν x * (-Real.log (cdf ν x)) ^ γ) := by
      filter_upwards [(Set.countable_singleton b).ae_notMem volume] with x hxb
      by_cases hx1 : x ∈ Set.Ioo (0 : ℝ) b
      · rw [Set.indicator_of_mem hx1.1, Set.indicator_of_mem hx1]
      · rw [Set.indicator_of_notMem hx1]
        by_cases hx0 : 0 < x
        · have hbx : b < x := lt_of_le_of_ne (not_lt.mp fun h ↦ hx1 ⟨hx0, h⟩) (Ne.symm hxb)
          have hμx : ν (Set.Ioi x) = 0 := measure_mono_null (Set.Ioi_subset_Ioi hbx.le) hνb
          have hcdf1 : cdf ν x = 1 := by
            have hreal : 1 - cdf ν x = ν.real (Set.Ioi x) :=
              (Measure.measureReal_Ioi_eq_one_sub_cdf ν x).symm
            rw [measureReal_def, hμx, ENNReal.toReal_zero] at hreal; linarith
          simp [hx0, hcdf1, Real.zero_rpow hγ.ne']
        · simp [hx0]
    rw [← integrable_indicator_iff measurableSet_Ioi]
    exact ((integrable_indicator_iff measurableSet_Ioo).mpr hν_int).congr hae.symm
  rw [weightedFracCumPastEntropy_eq_top_of_measure_Ioi_eq_zero hμb ψ hγ.ne' le_rfl,
    weightedFracCumPastEntropy_eq_top_of_measure_Ioi_eq_zero hνb ψ hγ.ne' le_rfl]
  exact weightedFracCumPastEntropy_le_of_dispersiveLe_of_stochOrderLe hμ0 hν0 hdisp hst
    hψ_meas hψ_nn hψ_mono hγ hν_int_top

/-- Mixed-horizon dispersive/stochastic-order comparison when `μ (Set.Ioi b) = 0`: the truncated
entropy of `μ` on `(0, b)` is bounded by the full-horizon entropy of `ν` on `(0, ∞)`. -/
theorem weightedFracCumPastEntropy_ofReal_le_top_of_measure_Ioi_eq_zero {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ0 : μ (Set.Iio 0) = 0) (hν0 : ν (Set.Iio 0) = 0)
    {b : ℝ} (hμb : μ (Set.Ioi b) = 0)
    (hdisp : DispersiveLe μ ν) (hst : StochOrderLe μ ν)
    {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ) (hψ_nn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ ψ x)
    (hψ_mono : MonotoneOn ψ (Set.Ioi 0)) {γ : ℝ} (hγ : 0 < γ)
    (hν_int : IntegrableOn (fun x ↦ ψ x * cdf ν x * (-Real.log (cdf ν x)) ^ γ)
      (Set.Ioi 0)) :
    weightedFracCumPastEntropy μ ψ γ (ENNReal.ofReal b) ≤
      weightedFracCumPastEntropy ν ψ γ ⊤ := by
  rw [weightedFracCumPastEntropy_eq_top_of_measure_Ioi_eq_zero hμb ψ hγ.ne' le_rfl]
  exact weightedFracCumPastEntropy_le_of_dispersiveLe_of_stochOrderLe hμ0 hν0 hdisp hst
    hψ_meas hψ_nn hψ_mono hγ hν_int

end StochasticOrdering

end InformationTheory
