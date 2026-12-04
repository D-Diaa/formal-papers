module

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Statistics.Nonparametric.DkwUniformMartingale
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The Dvoretzky–Kiefer–Wolfowitz–Massart–Reeve Inequality

This module establishes the sharp finite-sample Dvoretzky–Kiefer–Wolfowitz–Massart–Reeve (DKWMR)
concentration inequalities for `ProbabilityTheory.empiricalCdfOfFintype` and
`ProbabilityTheory.kolmogorovSmirnovDist` of i.i.d. real random variables with arbitrary Borel
probability law `Q`, including non-continuous distributions with atoms.

## Main declarations

- `ProbabilityTheory.dkw_one_sided_uniform`: sharp one-sided DKWMR bounds `exp (-2 * n * ε ^ 2)`
  for both deviations `F̂_n - F_U` and `F_U - F̂_n` on `n` i.i.d. `Uniform(0, 1)` variables.
- `ProbabilityTheory.dkw_one_sided_sSup_empirical_sub_cdf`,
  `ProbabilityTheory.dkw_one_sided_sSup_cdf_sub_empirical`: one-sided supremum tail bounds for any
  Borel probability measure `Q` on `ℝ` and any nonempty finite sample index `κ`.
- `ProbabilityTheory.dkw_one_sided_empirical_sub_cdf_ge`,
  `ProbabilityTheory.dkw_one_sided_cdf_sub_empirical_ge`: existential-threshold one-sided DKWMR
  inequalities on `(Measure.pi fun _ : κ ↦ Q)`.
- `ProbabilityTheory.dkw_two_sided`, `ProbabilityTheory.dkw_two_sided_lt`: two-sided Massart
  concentration `2 * exp (-2 * |κ| * ε ^ 2)` for `ProbabilityTheory.kolmogorovSmirnovDist`.
- `ProbabilityTheory.iIndepFun.dkw_one_sided_empirical_sub_cdf_ge`,
  `ProbabilityTheory.iIndepFun.dkw_one_sided_cdf_sub_empirical_ge`,
  `ProbabilityTheory.iIndepFun.dkw_two_sided`,
  `ProbabilityTheory.iIndepFun.dkw_two_sided_lt`: probability-space formulations for mutually
  independent identically distributed real random variables.
- `ProbabilityTheory.exists_dkw_uniform_pos_witness`,
  `ProbabilityTheory.exists_dkw_binomial_sharpness_witness`: non-vacuity and sharpness witnesses
  on `TauCeti.Probability.uniformMeasure 0 1`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Reflection Symmetry and Quantile Reduction -/

section ReflectionAndQuantile

private lemma exists_rat_of_rightContinuous {f : ℝ → ℝ}
    (hrc : ∀ t : ℝ, ContinuousWithinAt f (Set.Ici t) t) {ε : ℝ} :
    (∃ t : ℝ, ε < f t) ↔ (∃ q : ℚ, ε < f q) := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨δ, hδ, hsub_δ⟩ := Metric.mem_nhdsWithin_iff.mp ((hrc t).eventually (Ioi_mem_nhds ht))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right t hδ)
    refine ⟨q, hsub_δ ⟨?_, hq1.le⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hq1)]
    linarith
  · rintro ⟨q, hq⟩
    exact ⟨q, hq⟩

private lemma uniformMeasure_zero_one_eq_volume_Ioo :
    TauCeti.Probability.uniformMeasure (0 : ℝ) 1 = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, show (1 : ℝ) - 0 = 1 by norm_num,
    ENNReal.ofReal_one, inv_one, one_smul, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]

private lemma map_one_sub_uniformMeasure :
    (TauCeti.Probability.uniformMeasure 0 1).map (fun x : ℝ ↦ 1 - x) =
      TauCeti.Probability.uniformMeasure 0 1 := by
  let ν : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  have hmeas : Measurable (fun x : ℝ ↦ 1 - x) := measurable_const.sub measurable_id
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  have hpre : (fun x : ℝ ↦ 1 - x) ⁻¹' Set.Iic t = Set.Ici (1 - t) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
    constructor <;> intro h <;> linarith
  rw [Measure.map_apply hmeas measurableSet_Iic, hpre]
  have h01 : (0 : ℝ) < 1 := zero_lt_one
  have hcdf_eq : cdf ν t = if t ≤ 0 then 0 else if 1 ≤ t then 1 else t := by
    have h1 := TauCeti.Probability.cdf_uniformMeasure h01 t
    rwa [show (1 : ℝ) - 0 = 1 by norm_num, sub_zero, div_one] at h1
  rw [← ofReal_cdf ν t]
  rcases le_or_gt t 0 with ht0 | ht0
  · have hcdf0 : cdf ν t = 0 := by simp [hcdf_eq, ht0]
    have hIci_le : Set.Ici (1 - t) ⊆ Set.Ici (1 : ℝ) := Set.Ici_subset_Ici.mpr (by linarith)
    have hIci1 : ν (Set.Ici (1 : ℝ)) = 0 := by
      have h := TauCeti.Probability.uniformMeasure_Ici (a := (0 : ℝ)) (b := 1) (t := 1) h01
        zero_le_one
      simpa using h
    rw [hcdf0, ENNReal.ofReal_zero]
    exact le_antisymm ((measure_mono hIci_le).trans hIci1.le) bot_le
  · rcases le_or_gt 1 t with ht1 | ht1
    · have hcdf1 : cdf ν t = 1 := by
        rw [hcdf_eq]
        split_ifs <;> linarith
      have hIoc_sub : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ici (1 - t) := fun x hx ↦ by
        simp only [Set.mem_Ici]
        linarith [hx.1]
      have hae : ∀ᵐ x ∂ν, x ∈ Set.Ici (1 - t) :=
        TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ hx ↦ hIoc_sub hx
      have hcompl : ν (Set.Ici (1 - t))ᶜ = 0 := hae
      have heq1 : ν (Set.Ici (1 - t)) = 1 := by
        have h := measure_add_measure_compl (s := Set.Ici (1 - t)) (μ := ν) measurableSet_Ici
        rw [hcompl, add_zero, measure_univ] at h
        exact h
      rw [heq1, hcdf1, ENNReal.ofReal_one]
    · have hcdf_t : cdf ν t = t := by
        rw [hcdf_eq]
        split_ifs <;> linarith
      have hIci := TauCeti.Probability.uniformMeasure_Ici (a := (0 : ℝ)) (b := 1) (t := 1 - t) h01
        (by linarith)
      rw [hIci, hcdf_t, show (1 - (1 - t)) / (1 - (0 : ℝ)) = t by ring]

private lemma dkw_uniform_strict_gt_rev_succ (m : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (Measure.pi fun _ : Fin (m + 1) ↦ TauCeti.Probability.uniformMeasure 0 1).real
      {v : Fin (m + 1) → ℝ | ∃ t : ℝ,
        ε < empiricalCdfOfFintype v t - cdf (TauCeti.Probability.uniformMeasure 0 1) t} ≤
      Real.exp (-2 * ((m + 1 : ℕ) : ℝ) * ε ^ 2) := by
  let n : ℕ := m + 1
  let ν : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ ν
  let flip : (Fin n → ℝ) → (Fin n → ℝ) := fun v i ↦ 1 - v i
  have hflip_meas : Measurable flip :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.sub (measurable_pi_apply i)
  have hmap_flip : μ.map flip = μ := by
    have h1 := Measure.pi_map_pi (μ := fun _ : Fin n ↦ ν) (f := fun (_ : Fin n) (x : ℝ) ↦ 1 - x)
      (fun _ ↦ (measurable_const.sub measurable_id).aemeasurable)
    have hmap1 : ν.map (fun x : ℝ ↦ 1 - x) = ν := map_one_sub_uniformMeasure
    simpa [flip, μ, ν, hmap1] using h1
  have h01 : (0 : ℝ) < 1 := zero_lt_one
  have hcdf_eq : ∀ t : ℝ, cdf ν t = if t ≤ 0 then 0 else if 1 ≤ t then 1 else t := fun t ↦ by
    have h1 := TauCeti.Probability.cdf_uniformMeasure h01 t
    rwa [show (1 : ℝ) - 0 = 1 by norm_num, sub_zero, div_one] at h1
  have hsub :
      {v : Fin n → ℝ | ∃ t : ℝ, ε < empiricalCdfOfFintype v t - cdf ν t} ⊆
        (flip ⁻¹' {w : Fin n → ℝ | ∃ s : ℝ, ε < cdf ν s - empiricalCdfOfFintype w s}) ∪
          {v : Fin n → ℝ | ¬ ∀ i, v i ∈ Set.Ioo (0 : ℝ) 1} := by
    intro v hv
    by_cases hIoo : ∀ i : Fin n, v i ∈ Set.Ioo (0 : ℝ) 1
    · left
      rcases hv with ⟨t, ht⟩
      have ht_pos : 0 < t := by
        by_contra hle
        push Not at hle
        have hcdf0 : cdf ν t = 0 := by simp [hcdf_eq t, hle]
        have hemp0 : empiricalCdfOfFintype v t = 0 := by
          rw [empiricalCdfOfFintype_apply]
          have hind : ∀ i : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (v i) = 0 := fun i ↦ by
            have hnot : ¬ (v i ≤ t) := not_le.mpr (lt_of_le_of_lt hle (hIoo i).1)
            simp [hnot]
          simp [hind]
        linarith
      have ht_lt1 : t < 1 := by
        by_contra hge
        push Not at hge
        have hcdf1 : cdf ν t = 1 := by
          rw [hcdf_eq t]
          split_ifs <;> linarith
        have hemp1 : empiricalCdfOfFintype v t ≤ 1 := empiricalCdfOfFintype_le_one v t
        linarith
      have hct : cdf ν t = t := by
        rw [hcdf_eq t]
        split_ifs <;> linarith
      rw [hct] at ht
      let w := flip v
      let k : ℕ := (Finset.univ.filter fun i : Fin n ↦ w i < 1 - t).card
      have hk_eq : (k : ℝ) + (Finset.univ.filter fun i : Fin n ↦ v i ≤ t).card = n := by
        have hfil : Finset.univ.filter (fun i : Fin n ↦ w i < 1 - t) =
            Finset.univ \ (Finset.univ.filter fun i : Fin n ↦ v i ≤ t) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, w, flip]
          constructor <;> intro h <;> linarith
        rw [show k = (Finset.univ.filter fun i : Fin n ↦ w i < 1 - t).card from rfl, hfil,
          Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        have hle : (Finset.univ.filter fun i : Fin n ↦ v i ≤ t).card ≤ n := by
          simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin n ↦ v i ≤ t)
        rw [← Nat.cast_add, Nat.sub_add_cancel hle]
      have hemp_v : empiricalCdfOfFintype v t =
          ((Finset.univ.filter fun i : Fin n ↦ v i ≤ t).card : ℝ) / n := by
        rw [empiricalCdfOfFintype_apply, Fintype.card_fin]
        have h1 : ∀ i : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (v i) =
            if v i ≤ t then (1 : ℝ) else 0 := fun i ↦ by
          by_cases hvi : v i ≤ t <;> simp [hvi]
        simp_rw [h1, Finset.sum_boole]
        ring
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.succ_pos m
      have hgap : (k : ℝ) / n + ε < 1 - t := by
        rw [hemp_v] at ht
        have heq1 : ((Finset.univ.filter fun i : Fin n ↦ v i ≤ t).card : ℝ) / n =
            1 - (k : ℝ) / n := by
          have : ((Finset.univ.filter fun i : Fin n ↦ v i ≤ t).card : ℝ) = n - k := by linarith
          rw [this]
          field_simp [hn_pos.ne']
        linarith
      let s0 : ℝ := ((k : ℝ) / n + ε + (1 - t)) / 2
      have hs0_gt : (k : ℝ) / n + ε < s0 := by dsimp [s0]; linarith
      have hs0_lt : s0 < 1 - t := by dsimp [s0]; linarith
      have hs0_pos : 0 < s0 := by
        have : 0 ≤ (k : ℝ) / n := by positivity
        linarith
      have hs0_lt1 : s0 < 1 := by linarith
      have hcs0 : cdf ν s0 = s0 := by
        rw [hcdf_eq s0]
        split_ifs <;> linarith
      have hemp_w : empiricalCdfOfFintype w s0 ≤ (k : ℝ) / n := by
        rw [empiricalCdfOfFintype_apply, Fintype.card_fin]
        have h1 : ∀ i : Fin n, (Set.Iic s0).indicator (1 : ℝ → ℝ) (w i) =
            if w i ≤ s0 then (1 : ℝ) else 0 := fun i ↦ by
          by_cases hwi : w i ≤ s0 <;> simp [hwi]
        simp_rw [h1, Finset.sum_boole]
        have hcard : (Finset.univ.filter fun i : Fin n ↦ w i ≤ s0).card ≤ k :=
          Finset.card_le_card fun i hi ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact hi.trans_lt hs0_lt
        have hcard' : ((Finset.univ.filter fun i : Fin n ↦ w i ≤ s0).card : ℝ) ≤ k := by
          exact_mod_cast hcard
        rw [← div_eq_inv_mul]
        exact div_le_div_of_nonneg_right hcard' hn_pos.le
      exact ⟨s0, by rw [hcs0]; linarith⟩
    · right
      exact hIoo
  have hnull_Ioo : μ {v : Fin n → ℝ | ¬ ∀ i, v i ∈ Set.Ioo (0 : ℝ) 1} = 0 := by
    have hsub2 : {v : Fin n → ℝ | ¬ ∀ i, v i ∈ Set.Ioo (0 : ℝ) 1} =
        ⋃ i : Fin n, {v : Fin n → ℝ | v i ∉ Set.Ioo (0 : ℝ) 1} := by
      ext v; simp
    rw [hsub2]
    refine measure_iUnion_null fun i ↦ ?_
    have hpre : {v : Fin n → ℝ | v i ∉ Set.Ioo (0 : ℝ) 1} =
        (fun v : Fin n → ℝ ↦ v i) ⁻¹' (Set.Ioo (0 : ℝ) 1)ᶜ := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply i) measurableSet_Ioo.compl,
      (measurePreserving_eval (fun _ : Fin n ↦ ν) i).map_eq]
    dsimp [ν]
    rw [uniformMeasure_zero_one_eq_volume_Ioo]
    exact ae_restrict_mem measurableSet_Ioo
  have hpre_meas : MeasurableSet
      {w : Fin n → ℝ | ∃ s : ℝ, ε < cdf ν s - empiricalCdfOfFintype w s} := by
    have heq_rat :
        {w : Fin n → ℝ | ∃ s : ℝ, ε < cdf ν s - empiricalCdfOfFintype w s} =
          ⋃ q : ℚ, {w : Fin n → ℝ | ε < cdf ν q - empiricalCdfOfFintype w q} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      exact exists_rat_of_rightContinuous fun t ↦
        ((cdf ν).right_continuous t).sub (continuousWithinAt_empiricalCdfOfFintype_Ici w t)
    rw [heq_rat]
    exact MeasurableSet.iUnion fun q ↦
      (measurable_const.sub (measurable_empiricalCdfOfFintype_apply (q : ℝ))) measurableSet_Ioi
  have hmap_real :
      μ.real (flip ⁻¹' {w : Fin n → ℝ | ∃ s : ℝ, ε < cdf ν s - empiricalCdfOfFintype w s}) =
        μ.real {w : Fin n → ℝ | ∃ s : ℝ, ε < cdf ν s - empiricalCdfOfFintype w s} := by
    rw [measureReal_def, measureReal_def, ← Measure.map_apply hflip_meas hpre_meas, hmap_flip]
  calc
    μ.real {v : Fin n → ℝ | ∃ t : ℝ, ε < empiricalCdfOfFintype v t - cdf ν t}
      ≤ μ.real ((flip ⁻¹' {w : Fin n → ℝ | ∃ s : ℝ, ε < cdf ν s - empiricalCdfOfFintype w s}) ∪
          {v : Fin n → ℝ | ¬ ∀ i, v i ∈ Set.Ioo (0 : ℝ) 1}) :=
        measureReal_mono hsub
    _ ≤ μ.real (flip ⁻¹' {w : Fin n → ℝ | ∃ s : ℝ, ε < cdf ν s - empiricalCdfOfFintype w s}) +
          μ.real {v : Fin n → ℝ | ¬ ∀ i, v i ∈ Set.Ioo (0 : ℝ) 1} :=
        measureReal_union_le _ _
    _ = μ.real {w : Fin n → ℝ | ∃ s : ℝ, ε < cdf ν s - empiricalCdfOfFintype w s} := by
        rw [hmap_real, measureReal_def, measureReal_def, hnull_Ioo, ENNReal.toReal_zero, add_zero]
    _ ≤ Real.exp (-2 * (n : ℝ) * ε ^ 2) :=
        dkw_uniform_one_sided_cdf_sub_empirical_strict hε0 hε1

private lemma sSup_range_eq_sSup_rat_of_right_cont {f : ℝ → ℝ}
    (hrc : ∀ t : ℝ, ContinuousWithinAt f (Set.Ici t) t)
    (hbdd : BddAbove (Set.range f)) :
    sSup (Set.range f) = sSup (Set.range fun q : ℚ ↦ f q) := by
  have hbddQ : BddAbove (Set.range fun q : ℚ ↦ f q) := by
    rcases hbdd with ⟨M, hM⟩
    exact ⟨M, by rintro _ ⟨q, rfl⟩; exact hM ⟨q, rfl⟩⟩
  apply le_antisymm
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    obtain ⟨u, _, hu_gt, hu_lim⟩ := exists_seq_strictAnti_tendsto t
    choose q hq1 hq2 using fun k ↦ exists_rat_btwn (hu_gt k)
    have hq_lim : Tendsto (fun k ↦ (q k : ℝ)) atTop (𝓝[≥] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu_lim
          (fun k ↦ (hq1 k).le) (fun k ↦ (hq2 k).le))
        (Eventually.of_forall fun k ↦ (hq1 k).le)
    have hf_lim : Tendsto (fun k ↦ f (q k)) atTop (𝓝 (f t)) :=
      (hrc t).tendsto.comp hq_lim
    exact le_of_tendsto hf_lim (Eventually.of_forall fun k ↦ le_csSup hbddQ ⟨q k, rfl⟩)
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨q, rfl⟩
    exact le_csSup hbdd ⟨q, rfl⟩

private lemma bddAbove_empirical_sub_cdf {κ : Type*} [Fintype κ] [Nonempty κ]
    (Q : Measure ℝ) (x : κ → ℝ) :
    BddAbove (Set.range fun t : ℝ ↦ empiricalCdfOfFintype x t - cdf Q t) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨t, rfl⟩
  linarith [empiricalCdfOfFintype_le_one x t, cdf_nonneg Q t]

private lemma bddAbove_cdf_sub_empirical {κ : Type*} [Fintype κ] [Nonempty κ]
    (Q : Measure ℝ) (x : κ → ℝ) :
    BddAbove (Set.range fun t : ℝ ↦ cdf Q t - empiricalCdfOfFintype x t) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨t, rfl⟩
  linarith [cdf_le_one Q t, empiricalCdfOfFintype_nonneg x t]

private lemma measurable_sSup_empirical_sub_cdf {κ : Type*} [Fintype κ] [Nonempty κ]
    (Q : Measure ℝ) :
    Measurable (fun x : κ → ℝ ↦
      sSup (Set.range fun t : ℝ ↦ empiricalCdfOfFintype x t - cdf Q t)) := by
  have heq : (fun x : κ → ℝ ↦ sSup (Set.range fun t : ℝ ↦ empiricalCdfOfFintype x t - cdf Q t)) =
      fun x : κ → ℝ ↦ ⨆ q : ℚ, (empiricalCdfOfFintype x q - cdf Q q) := by
    ext x
    rw [sSup_range_eq_sSup_rat_of_right_cont _ (bddAbove_empirical_sub_cdf Q x), iSup]
    intro t
    exact (continuousWithinAt_empiricalCdfOfFintype_Ici x t).sub ((cdf Q).right_continuous t)
  rw [heq]
  exact Measurable.iSup fun q : ℚ ↦
    (measurable_empiricalCdfOfFintype_apply (q : ℝ)).sub measurable_const

private lemma measurable_sSup_cdf_sub_empirical {κ : Type*} [Fintype κ] [Nonempty κ]
    (Q : Measure ℝ) :
    Measurable (fun x : κ → ℝ ↦
      sSup (Set.range fun t : ℝ ↦ cdf Q t - empiricalCdfOfFintype x t)) := by
  have heq : (fun x : κ → ℝ ↦ sSup (Set.range fun t : ℝ ↦ cdf Q t - empiricalCdfOfFintype x t)) =
      fun x : κ → ℝ ↦ ⨆ q : ℚ, (cdf Q q - empiricalCdfOfFintype x q) := by
    ext x
    rw [sSup_range_eq_sSup_rat_of_right_cont _ (bddAbove_cdf_sub_empirical Q x), iSup]
    intro t
    exact ((cdf Q).right_continuous t).sub (continuousWithinAt_empiricalCdfOfFintype_Ici x t)
  rw [heq]
  exact Measurable.iSup fun q : ℚ ↦
    measurable_const.sub (measurable_empiricalCdfOfFintype_apply (q : ℝ))

private lemma dkw_strict_gt_general_succ (m : ℕ) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (Measure.pi fun _ : Fin (m + 1) ↦ Q).real
        {x : Fin (m + 1) → ℝ | ∃ t : ℝ, ε < empiricalCdfOfFintype x t - cdf Q t} ≤
        Real.exp (-2 * ((m + 1 : ℕ) : ℝ) * ε ^ 2) ∧
      (Measure.pi fun _ : Fin (m + 1) ↦ Q).real
        {x : Fin (m + 1) → ℝ | ∃ t : ℝ, ε < cdf Q t - empiricalCdfOfFintype x t} ≤
        Real.exp (-2 * ((m + 1 : ℕ) : ℝ) * ε ^ 2) := by
  let n : ℕ := m + 1
  let ν : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let μU : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ ν
  let μQ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ Q
  let qmap : (Fin n → ℝ) → (Fin n → ℝ) := fun u i ↦ Q.quantile (u i)
  have hqm : Measurable Q.quantile := Q.measurable_quantile
  have hqmap_meas : Measurable qmap :=
    measurable_pi_iff.mpr fun i ↦ hqm.comp (measurable_pi_apply i)
  have hq_push : ν.map Q.quantile = Q := by
    dsimp [ν]
    rw [uniformMeasure_zero_one_eq_volume_Ioo]
    exact Q.map_quantile_volume_Ioo
  have hmap_Q : μU.map qmap = μQ := by
    have h1 := Measure.pi_map_pi (μ := fun _ : Fin n ↦ ν)
      (f := fun (_ : Fin n) ↦ Q.quantile) (fun _ ↦ hqm.aemeasurable)
    simpa [qmap, μU, μQ, hq_push] using h1
  have hemp_pull : ∀ (u : Fin n → ℝ), (∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) → ∀ t : ℝ,
      empiricalCdfOfFintype (qmap u) t = empiricalCdfOfFintype u (cdf Q t) := by
    intro u hu t
    rw [empiricalCdfOfFintype_apply, empiricalCdfOfFintype_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiff : qmap u i ≤ t ↔ u i ≤ cdf Q t :=
      Q.quantile_le_iff (hu i).1 (hu i).2
    by_cases h1 : qmap u i ≤ t
    · have h2 : u i ≤ cdf Q t := hiff.mp h1
      simp [h1, h2]
    · have h2 : ¬ (u i ≤ cdf Q t) := fun hle ↦ h1 (hiff.mpr hle)
      simp [h1, h2]
  have hcdf_uniform_cdf : ∀ t : ℝ, cdf ν (cdf Q t) = cdf Q t := fun t ↦ by
    have h1 := TauCeti.Probability.cdf_uniformMeasure (a := (0 : ℝ)) (b := 1) zero_lt_one (cdf Q t)
    rw [show (1 : ℝ) - 0 = 1 by norm_num, sub_zero, div_one] at h1
    have h0 := cdf_nonneg Q t
    have hle1 := cdf_le_one Q t
    rw [h1]
    split_ifs <;> linarith
  have hnull_Ioo : μU {u : Fin n → ℝ | ¬ ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1} = 0 := by
    have hsub : {u : Fin n → ℝ | ¬ ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1} =
        ⋃ i : Fin n, {u : Fin n → ℝ | u i ∉ Set.Ioo (0 : ℝ) 1} := by
      ext u; simp
    rw [hsub]
    refine measure_iUnion_null fun i ↦ ?_
    have hpre : {u : Fin n → ℝ | u i ∉ Set.Ioo (0 : ℝ) 1} =
        (fun u : Fin n → ℝ ↦ u i) ⁻¹' (Set.Ioo (0 : ℝ) 1)ᶜ := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply i) measurableSet_Ioo.compl,
      (measurePreserving_eval (fun _ : Fin n ↦ ν) i).map_eq]
    dsimp [ν]
    rw [uniformMeasure_zero_one_eq_volume_Ioo]
    exact ae_restrict_mem measurableSet_Ioo
  have hmeas_ev1 : MeasurableSet
      {x : Fin n → ℝ | ∃ t : ℝ, ε < empiricalCdfOfFintype x t - cdf Q t} := by
    have heq_rat :
        {x : Fin n → ℝ | ∃ t : ℝ, ε < empiricalCdfOfFintype x t - cdf Q t} =
          ⋃ q : ℚ, {x : Fin n → ℝ | ε < empiricalCdfOfFintype x q - cdf Q q} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      exact exists_rat_of_rightContinuous fun t ↦
        (continuousWithinAt_empiricalCdfOfFintype_Ici x t).sub ((cdf Q).right_continuous t)
    rw [heq_rat]
    exact MeasurableSet.iUnion fun q ↦
      ((measurable_empiricalCdfOfFintype_apply (q : ℝ)).sub measurable_const) measurableSet_Ioi
  have hmeas_ev2 : MeasurableSet
      {x : Fin n → ℝ | ∃ t : ℝ, ε < cdf Q t - empiricalCdfOfFintype x t} := by
    have heq_rat :
        {x : Fin n → ℝ | ∃ t : ℝ, ε < cdf Q t - empiricalCdfOfFintype x t} =
          ⋃ q : ℚ, {x : Fin n → ℝ | ε < cdf Q q - empiricalCdfOfFintype x q} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      exact exists_rat_of_rightContinuous fun t ↦
        ((cdf Q).right_continuous t).sub (continuousWithinAt_empiricalCdfOfFintype_Ici x t)
    rw [heq_rat]
    exact MeasurableSet.iUnion fun q ↦
      (measurable_const.sub (measurable_empiricalCdfOfFintype_apply (q : ℝ))) measurableSet_Ioi
  constructor
  · have hsub : qmap ⁻¹' {x : Fin n → ℝ | ∃ t : ℝ, ε < empiricalCdfOfFintype x t - cdf Q t} ⊆
        {u : Fin n → ℝ | ∃ s : ℝ, ε < empiricalCdfOfFintype u s - cdf ν s} ∪
          {u : Fin n → ℝ | ¬ ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1} := by
      intro u hu
      by_cases hIoo : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1
      · left
        rcases hu with ⟨t, ht⟩
        refine ⟨cdf Q t, ?_⟩
        rwa [← hemp_pull u hIoo t, hcdf_uniform_cdf t]
      · right
        exact hIoo
    calc
      μQ.real {x : Fin n → ℝ | ∃ t : ℝ, ε < empiricalCdfOfFintype x t - cdf Q t}
        = μU.real (qmap ⁻¹'
            {x : Fin n → ℝ | ∃ t : ℝ, ε < empiricalCdfOfFintype x t - cdf Q t}) := by
          rw [measureReal_def, measureReal_def, ← hmap_Q, Measure.map_apply hqmap_meas hmeas_ev1]
      _ ≤ μU.real ({u : Fin n → ℝ | ∃ s : ℝ, ε < empiricalCdfOfFintype u s - cdf ν s} ∪
            {u : Fin n → ℝ | ¬ ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1}) :=
          measureReal_mono hsub
      _ ≤ μU.real {u : Fin n → ℝ | ∃ s : ℝ, ε < empiricalCdfOfFintype u s - cdf ν s} +
            μU.real {u : Fin n → ℝ | ¬ ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1} :=
          measureReal_union_le _ _
      _ = μU.real {u : Fin n → ℝ | ∃ s : ℝ, ε < empiricalCdfOfFintype u s - cdf ν s} := by
          rw [measureReal_def, measureReal_def, hnull_Ioo, ENNReal.toReal_zero, add_zero]
      _ ≤ Real.exp (-2 * (n : ℝ) * ε ^ 2) := dkw_uniform_strict_gt_rev_succ m hε0 hε1
  · have hsub : qmap ⁻¹' {x : Fin n → ℝ | ∃ t : ℝ, ε < cdf Q t - empiricalCdfOfFintype x t} ⊆
        {u : Fin n → ℝ | ∃ s : ℝ, ε < cdf ν s - empiricalCdfOfFintype u s} ∪
          {u : Fin n → ℝ | ¬ ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1} := by
      intro u hu
      by_cases hIoo : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1
      · left
        rcases hu with ⟨t, ht⟩
        refine ⟨cdf Q t, ?_⟩
        rwa [← hemp_pull u hIoo t, hcdf_uniform_cdf t]
      · right
        exact hIoo
    calc
      μQ.real {x : Fin n → ℝ | ∃ t : ℝ, ε < cdf Q t - empiricalCdfOfFintype x t}
        = μU.real (qmap ⁻¹'
            {x : Fin n → ℝ | ∃ t : ℝ, ε < cdf Q t - empiricalCdfOfFintype x t}) := by
          rw [measureReal_def, measureReal_def, ← hmap_Q, Measure.map_apply hqmap_meas hmeas_ev2]
      _ ≤ μU.real ({u : Fin n → ℝ | ∃ s : ℝ, ε < cdf ν s - empiricalCdfOfFintype u s} ∪
            {u : Fin n → ℝ | ¬ ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1}) :=
          measureReal_mono hsub
      _ ≤ μU.real {u : Fin n → ℝ | ∃ s : ℝ, ε < cdf ν s - empiricalCdfOfFintype u s} +
            μU.real {u : Fin n → ℝ | ¬ ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1} :=
          measureReal_union_le _ _
      _ = μU.real {u : Fin n → ℝ | ∃ s : ℝ, ε < cdf ν s - empiricalCdfOfFintype u s} := by
          rw [measureReal_def, measureReal_def, hnull_Ioo, ENNReal.toReal_zero, add_zero]
      _ ≤ Real.exp (-2 * (n : ℝ) * ε ^ 2) :=
          dkw_uniform_one_sided_cdf_sub_empirical_strict hε0 hε1

private lemma dkw_sSup_succ (m : ℕ) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin (m + 1) ↦ Q).real
        {x : Fin (m + 1) → ℝ |
          ε ≤ sSup (Set.range fun t : ℝ ↦ empiricalCdfOfFintype x t - cdf Q t)} ≤
        Real.exp (-2 * ((m + 1 : ℕ) : ℝ) * ε ^ 2) ∧
      (Measure.pi fun _ : Fin (m + 1) ↦ Q).real
        {x : Fin (m + 1) → ℝ |
          ε ≤ sSup (Set.range fun t : ℝ ↦ cdf Q t - empiricalCdfOfFintype x t)} ≤
        Real.exp (-2 * ((m + 1 : ℕ) : ℝ) * ε ^ 2) := by
  rcases eq_or_lt_of_le hε with rfl | hε0
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.exp_zero]
    exact ⟨measureReal_le_one, measureReal_le_one⟩
  · rcases le_or_gt ε 1 with hε1 | hε1
    · let δ : ℕ → ℝ := fun k ↦ ε * (1 - 1 / ((k : ℝ) + 2))
      have hδ_mem : ∀ k : ℕ, δ k ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦ by
        have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith
        have h1 : 0 < 1 - 1 / ((k : ℝ) + 2) := by
          rw [sub_pos, div_lt_one (by linarith)]
          linarith
        have h2 : 1 - 1 / ((k : ℝ) + 2) < 1 := by
          rw [sub_lt_self_iff]
          positivity
        exact ⟨mul_pos hε0 h1, (mul_lt_of_lt_one_right hε0 h2).trans_le hε1⟩
      have hδ_lt : ∀ k : ℕ, δ k < ε := fun k ↦ by
        have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have h2 : 1 - 1 / ((k : ℝ) + 2) < 1 := by
          rw [sub_lt_self_iff]
          positivity
        exact mul_lt_of_lt_one_right hε0 h2
      have hlim : Tendsto (fun k : ℕ ↦ Real.exp (-2 * ((m + 1 : ℕ) : ℝ) * δ k ^ 2))
          atTop (𝓝 (Real.exp (-2 * ((m + 1 : ℕ) : ℝ) * ε ^ 2))) := by
        have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hδ_lim : Tendsto δ atTop (𝓝 ε) := by
          have h1 : Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
            tendsto_const_nhds.sub hinv
          simpa [δ] using (tendsto_const_nhds (x := ε)).mul h1
        exact Real.continuous_exp.continuousAt.tendsto.comp
          ((tendsto_const_nhds (x := -2 * ((m + 1 : ℕ) : ℝ))).mul (hδ_lim.pow 2))
      constructor
      · refine le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun k ↦ ?_
        have hsub :
            {x : Fin (m + 1) → ℝ |
              ε ≤ sSup (Set.range fun t : ℝ ↦ empiricalCdfOfFintype x t - cdf Q t)} ⊆
              {x : Fin (m + 1) → ℝ | ∃ t : ℝ, δ k < empiricalCdfOfFintype x t - cdf Q t} := by
          intro x hx
          have hlt : δ k < sSup (Set.range fun t : ℝ ↦ empiricalCdfOfFintype x t - cdf Q t) :=
            (hδ_lt k).trans_le hx
          obtain ⟨_, ⟨t, rfl⟩, htx⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hlt
          exact ⟨t, htx⟩
        exact (measureReal_mono hsub).trans
          (dkw_strict_gt_general_succ m Q (hδ_mem k).1 (hδ_mem k).2).1
      · refine le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun k ↦ ?_
        have hsub :
            {x : Fin (m + 1) → ℝ |
              ε ≤ sSup (Set.range fun t : ℝ ↦ cdf Q t - empiricalCdfOfFintype x t)} ⊆
              {x : Fin (m + 1) → ℝ | ∃ t : ℝ, δ k < cdf Q t - empiricalCdfOfFintype x t} := by
          intro x hx
          have hlt : δ k < sSup (Set.range fun t : ℝ ↦ cdf Q t - empiricalCdfOfFintype x t) :=
            (hδ_lt k).trans_le hx
          obtain ⟨_, ⟨t, rfl⟩, htx⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hlt
          exact ⟨t, htx⟩
        exact (measureReal_mono hsub).trans
          (dkw_strict_gt_general_succ m Q (hδ_mem k).1 (hδ_mem k).2).2
    · have hemp1 : ∀ x : Fin (m + 1) → ℝ,
          sSup (Set.range fun t : ℝ ↦ empiricalCdfOfFintype x t - cdf Q t) ≤ 1 := fun x ↦ by
        refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨t, rfl⟩
        linarith [empiricalCdfOfFintype_le_one x t, cdf_nonneg Q t]
      have hemp2 : ∀ x : Fin (m + 1) → ℝ,
          sSup (Set.range fun t : ℝ ↦ cdf Q t - empiricalCdfOfFintype x t) ≤ 1 := fun x ↦ by
        refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨t, rfl⟩
        linarith [cdf_le_one Q t, empiricalCdfOfFintype_nonneg x t]
      have he1 : {x : Fin (m + 1) → ℝ |
          ε ≤ sSup (Set.range fun t : ℝ ↦ empiricalCdfOfFintype x t - cdf Q t)} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        linarith [hemp1 x]
      have he2 : {x : Fin (m + 1) → ℝ |
          ε ≤ sSup (Set.range fun t : ℝ ↦ cdf Q t - empiricalCdfOfFintype x t)} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        linarith [hemp2 x]
      rw [he1, he2, measureReal_empty]
      exact ⟨(Real.exp_pos _).le, (Real.exp_pos _).le⟩

end ReflectionAndQuantile

/-! ### General One-Sided and Two-Sided DKWMR Inequalities -/

section PublicTheorems

/-- **One-sided DKWMR inequality for `Uniform(0, 1)`**: for `n : ℕ` with `[NeZero n]` i.i.d.
`Uniform(0, 1)` random variables and any `ε ≥ 0`, both one-sided empirical-process suprema exceed
`ε` with probability at most `exp(-2 n ε^2)`. -/
theorem dkw_one_sided_uniform {n : ℕ} [NeZero n] {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {u : Fin n → ℝ |
          ε ≤ sSup (Set.range fun t : ℝ ↦
            empiricalCdfOfFintype (fun i : Fin n ↦ u i) t -
              cdf (TauCeti.Probability.uniformMeasure 0 1) t)} ≤
        Real.exp (-2 * (n : ℝ) * ε ^ 2) ∧
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {u : Fin n → ℝ |
          ε ≤ sSup (Set.range fun t : ℝ ↦
            cdf (TauCeti.Probability.uniformMeasure 0 1) t -
              empiricalCdfOfFintype (fun i : Fin n ↦ u i) t)} ≤
        Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact dkw_sSup_succ m (TauCeti.Probability.uniformMeasure 0 1) hε

private lemma dkw_sSup_pair {κ : Type*} [Fintype κ] [Nonempty κ]
    (Q : Measure ℝ) [IsProbabilityMeasure Q] {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : κ ↦ Q).real
        {x : κ → ℝ | ε ≤ sSup (Set.range fun t : ℝ ↦ empiricalCdfOfFintype x t - cdf Q t)} ≤
        Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) ∧
      (Measure.pi fun _ : κ ↦ Q).real
        {x : κ → ℝ | ε ≤ sSup (Set.range fun t : ℝ ↦ cdf Q t - empiricalCdfOfFintype x t)} ≤
        Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := κ))
  let e0 : Fin (Fintype.card κ) ≃ Fin (m + 1) := (Fin.castOrderIso hm).toEquiv
  let e : Fin (m + 1) ≃ κ := e0.symm.trans (Fintype.equivFin κ).symm
  let E := MeasurableEquiv.piCongrLeft (fun _ : κ ↦ ℝ) e
  have hmp : MeasurePreserving E
      (Measure.pi fun _ : Fin (m + 1) ↦ Q) (Measure.pi fun _ : κ ↦ Q) :=
    measurePreserving_piCongrLeft (fun _ : κ ↦ Q) e
  have hemp_E : ∀ w : Fin (m + 1) → ℝ,
      empiricalCdfOfFintype (E w) = empiricalCdfOfFintype w := fun w ↦ by
    have hcomp : E w ∘ e = w := by
      ext j
      change (MeasurableEquiv.piCongrLeft (fun _ : κ ↦ ℝ) e w) (e j) = w j
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    simpa [hcomp] using (empiricalCdfOfFintype_comp_equiv e (E w)).symm
  have h1 := dkw_sSup_succ m Q hε
  have hcard : ((m + 1 : ℕ) : ℝ) = (Fintype.card κ : ℝ) := by exact_mod_cast hm.symm
  have hmeas1 : MeasurableSet
      {x : κ → ℝ | ε ≤ sSup (Set.range fun t : ℝ ↦ empiricalCdfOfFintype x t - cdf Q t)} :=
    (measurable_sSup_empirical_sub_cdf Q) measurableSet_Ici
  have hmeas2 : MeasurableSet
      {x : κ → ℝ | ε ≤ sSup (Set.range fun t : ℝ ↦ cdf Q t - empiricalCdfOfFintype x t)} :=
    (measurable_sSup_cdf_sub_empirical Q) measurableSet_Ici
  have hpre1 :
      E ⁻¹' {x : κ → ℝ | ε ≤ sSup (Set.range fun t : ℝ ↦ empiricalCdfOfFintype x t - cdf Q t)} =
        {w : Fin (m + 1) → ℝ |
          ε ≤ sSup (Set.range fun t : ℝ ↦ empiricalCdfOfFintype w t - cdf Q t)} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hemp_E w]
  have hpre2 :
      E ⁻¹' {x : κ → ℝ | ε ≤ sSup (Set.range fun t : ℝ ↦ cdf Q t - empiricalCdfOfFintype x t)} =
        {w : Fin (m + 1) → ℝ |
          ε ≤ sSup (Set.range fun t : ℝ ↦ cdf Q t - empiricalCdfOfFintype w t)} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hemp_E w]
  constructor
  · rw [measureReal_def, ← hmp.map_eq, Measure.map_apply E.measurable hmeas1, hpre1, ← hcard]
    exact h1.1
  · rw [measureReal_def, ← hmp.map_eq, Measure.map_apply E.measurable hmeas2, hpre2, ← hcard]
    exact h1.2

/-- **One-sided DKWMR supremum inequality (empirical minus true CDF)**: for any Borel probability
measure `Q` on `ℝ`, any nonempty finite sample index `κ`, and any `ε ≥ 0`,
$\mathbb{P}_{Q^{\otimes \kappa}}(\sup_{t \in \mathbb{R}} (\hat{F}_x(t) - F_Q(t)) \ge \varepsilon)
\le \exp(-2|\kappa|\varepsilon^2)$. -/
theorem dkw_one_sided_sSup_empirical_sub_cdf {κ : Type*} [Fintype κ] [Nonempty κ]
    (Q : Measure ℝ) [IsProbabilityMeasure Q] {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : κ ↦ Q).real
        {x : κ → ℝ | ε ≤ sSup (Set.range fun t : ℝ ↦ empiricalCdfOfFintype x t - cdf Q t)} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) :=
  (dkw_sSup_pair Q hε).1

/-- **One-sided DKWMR supremum inequality (true CDF minus empirical)**: for any Borel probability
measure `Q` on `ℝ`, any nonempty finite sample index `κ`, and any `ε ≥ 0`,
$\mathbb{P}_{Q^{\otimes \kappa}}(\sup_{t \in \mathbb{R}} (F_Q(t) - \hat{F}_x(t)) \ge \varepsilon)
\le \exp(-2|\kappa|\varepsilon^2)$. -/
theorem dkw_one_sided_sSup_cdf_sub_empirical {κ : Type*} [Fintype κ] [Nonempty κ]
    (Q : Measure ℝ) [IsProbabilityMeasure Q] {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : κ ↦ Q).real
        {x : κ → ℝ | ε ≤ sSup (Set.range fun t : ℝ ↦ cdf Q t - empiricalCdfOfFintype x t)} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) :=
  (dkw_sSup_pair Q hε).2

/-- **One-sided DKWMR inequality at some threshold (empirical minus true CDF)** on product
space `(Measure.pi fun _ : κ ↦ Q)`. -/
theorem dkw_one_sided_empirical_sub_cdf_ge {κ : Type*} [Fintype κ] [Nonempty κ]
    (Q : Measure ℝ) [IsProbabilityMeasure Q] {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : κ ↦ Q).real
        {x : κ → ℝ | ∃ t : ℝ, ε ≤ empiricalCdfOfFintype x t - cdf Q t} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) := by
  refine (measureReal_mono fun x hx ↦ ?_).trans (dkw_one_sided_sSup_empirical_sub_cdf Q hε)
  rcases hx with ⟨t, ht⟩
  exact ht.trans (le_csSup (bddAbove_empirical_sub_cdf Q x) ⟨t, rfl⟩)

/-- **One-sided DKWMR inequality at some threshold (true CDF minus empirical)** on product
space `(Measure.pi fun _ : κ ↦ Q)`. -/
theorem dkw_one_sided_cdf_sub_empirical_ge {κ : Type*} [Fintype κ] [Nonempty κ]
    (Q : Measure ℝ) [IsProbabilityMeasure Q] {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : κ ↦ Q).real
        {x : κ → ℝ | ∃ t : ℝ, ε ≤ cdf Q t - empiricalCdfOfFintype x t} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) := by
  refine (measureReal_mono fun x hx ↦ ?_).trans (dkw_one_sided_sSup_cdf_sub_empirical Q hε)
  rcases hx with ⟨t, ht⟩
  exact ht.trans (le_csSup (bddAbove_cdf_sub_empirical Q x) ⟨t, rfl⟩)

/-- **Two-sided Dvoretzky–Kiefer–Wolfowitz–Massart–Reeve inequality**: for any Borel probability
measure `Q` on `ℝ`, any nonempty finite sample index `κ`, and any `ε ≥ 0`,
$\mathbb{P}_{Q^{\otimes \kappa}}(D_{\mathrm{KS}}(\hat{P}_x, Q) \ge \varepsilon)
\le 2 \exp(-2|\kappa|\varepsilon^2)$. -/
theorem dkw_two_sided {κ : Type*} [Fintype κ] [Nonempty κ]
    (Q : Measure ℝ) [IsProbabilityMeasure Q] {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : κ ↦ Q).real
        {x : κ → ℝ | ε ≤ kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) := by
  have hsub :
      {x : κ → ℝ | ε ≤ kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q} ⊆
        {x : κ → ℝ | ε ≤ sSup (Set.range fun t : ℝ ↦ empiricalCdfOfFintype x t - cdf Q t)} ∪
          {x : κ → ℝ | ε ≤ sSup (Set.range fun t : ℝ ↦ cdf Q t - empiricalCdfOfFintype x t)} := by
    intro x hx
    have hks : kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q ≤
        max (sSup (Set.range fun t : ℝ ↦ empiricalCdfOfFintype x t - cdf Q t))
          (sSup (Set.range fun t : ℝ ↦ cdf Q t - empiricalCdfOfFintype x t)) := by
      rw [kolmogorovSmirnovDist_le_iff]
      intro t
      change |empiricalCdfOfFintype x t - cdf Q t| ≤ _
      rw [abs_le]
      constructor
      · refine neg_le_iff_add_nonneg.mpr ?_
        have hle := le_csSup (bddAbove_cdf_sub_empirical Q x) ⟨t, rfl⟩
        have hmax := le_max_right
          (sSup (Set.range fun t : ℝ ↦ empiricalCdfOfFintype x t - cdf Q t))
          (sSup (Set.range fun t : ℝ ↦ cdf Q t - empiricalCdfOfFintype x t))
        linarith
      · exact (le_csSup (bddAbove_empirical_sub_cdf Q x) ⟨t, rfl⟩).trans (le_max_left _ _)
    exact le_max_iff.mp (hx.trans hks)
  calc
    (Measure.pi fun _ : κ ↦ Q).real
        {x : κ → ℝ | ε ≤ kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q}
      ≤ (Measure.pi fun _ : κ ↦ Q).real
          ({x : κ → ℝ | ε ≤ sSup (Set.range fun t : ℝ ↦ empiricalCdfOfFintype x t - cdf Q t)} ∪
            {x : κ → ℝ | ε ≤ sSup (Set.range fun t : ℝ ↦ cdf Q t - empiricalCdfOfFintype x t)}) :=
        measureReal_mono hsub
    _ ≤ (Measure.pi fun _ : κ ↦ Q).real
            {x : κ → ℝ | ε ≤ sSup (Set.range fun t : ℝ ↦ empiricalCdfOfFintype x t - cdf Q t)} +
          (Measure.pi fun _ : κ ↦ Q).real
            {x : κ → ℝ | ε ≤ sSup (Set.range fun t : ℝ ↦ cdf Q t - empiricalCdfOfFintype x t)} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) +
          Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) :=
        add_le_add (dkw_one_sided_sSup_empirical_sub_cdf Q hε)
          (dkw_one_sided_sSup_cdf_sub_empirical Q hε)
    _ = 2 * Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) := by ring

/-- Strict-threshold two-sided DKWMR tail bound:
$\mathbb{P}_{Q^{\otimes \kappa}}(D_{\mathrm{KS}}(\hat{P}_x, Q) > \varepsilon)
\le 2 \exp(-2|\kappa|\varepsilon^2)$ for all `ε ≥ 0`. -/
theorem dkw_two_sided_lt {κ : Type*} [Fintype κ] [Nonempty κ]
    (Q : Measure ℝ) [IsProbabilityMeasure Q] {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : κ ↦ Q).real
        {x : κ → ℝ | ε < kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) :=
  (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt)).trans (dkw_two_sided Q hε)

private lemma iIndepFun_map_pi {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype κ] {Q : Measure ℝ} {X : κ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q) :
    MeasurePreserving (fun ω i ↦ X i ω) μ (Measure.pi fun _ : κ ↦ Q) := by
  refine ⟨measurable_pi_iff.mpr hX, ?_⟩
  have h1 := (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hX i).aemeasurable)).mp hindep
  simpa [hmap] using h1

/-- One-sided DKWMR inequality (empirical minus true CDF) for a mutually independent i.i.d.
family `(X_i)_{i ∈ κ}` on an arbitrary probability space `(Ω, μ)`. -/
theorem iIndepFun.dkw_one_sided_empirical_sub_cdf_ge {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ] [Nonempty κ] {Q : Measure ℝ}
    [IsProbabilityMeasure Q] {X : κ → Ω → ℝ} (hindep : iIndepFun X μ)
    (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω : Ω | ∃ t : ℝ, ε ≤ empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) := by
  have hmp := iIndepFun_map_pi hindep hX hmap
  have hsub : {ω : Ω | ∃ t : ℝ, ε ≤ empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t} ⊆
      (fun ω i ↦ X i ω) ⁻¹'
        {x : κ → ℝ | ε ≤ sSup (Set.range fun s : ℝ ↦ empiricalCdfOfFintype x s - cdf Q s)} :=
    fun ω ⟨t, ht⟩ ↦ ht.trans (le_csSup (bddAbove_empirical_sub_cdf Q (fun i ↦ X i ω)) ⟨t, rfl⟩)
  have hmeas : MeasurableSet
      {x : κ → ℝ | ε ≤ sSup (Set.range fun s : ℝ ↦ empiricalCdfOfFintype x s - cdf Q s)} :=
    (measurable_sSup_empirical_sub_cdf Q) measurableSet_Ici
  refine (measureReal_mono hsub).trans ?_
  rw [measureReal_def, ← Measure.map_apply hmp.measurable hmeas, hmp.map_eq, ← measureReal_def]
  exact dkw_one_sided_sSup_empirical_sub_cdf Q hε

/-- One-sided DKWMR inequality (true CDF minus empirical) for a mutually independent i.i.d.
family `(X_i)_{i ∈ κ}` on an arbitrary probability space `(Ω, μ)`. -/
theorem iIndepFun.dkw_one_sided_cdf_sub_empirical_ge {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ] [Nonempty κ] {Q : Measure ℝ}
    [IsProbabilityMeasure Q] {X : κ → Ω → ℝ} (hindep : iIndepFun X μ)
    (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω : Ω | ∃ t : ℝ, ε ≤ cdf Q t - empiricalCdfOfFintype (fun i ↦ X i ω) t} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) := by
  have hmp := iIndepFun_map_pi hindep hX hmap
  have hsub : {ω : Ω | ∃ t : ℝ, ε ≤ cdf Q t - empiricalCdfOfFintype (fun i ↦ X i ω) t} ⊆
      (fun ω i ↦ X i ω) ⁻¹'
        {x : κ → ℝ | ε ≤ sSup (Set.range fun s : ℝ ↦ cdf Q s - empiricalCdfOfFintype x s)} :=
    fun ω ⟨t, ht⟩ ↦ ht.trans (le_csSup (bddAbove_cdf_sub_empirical Q (fun i ↦ X i ω)) ⟨t, rfl⟩)
  have hmeas : MeasurableSet
      {x : κ → ℝ | ε ≤ sSup (Set.range fun s : ℝ ↦ cdf Q s - empiricalCdfOfFintype x s)} :=
    (measurable_sSup_cdf_sub_empirical Q) measurableSet_Ici
  refine (measureReal_mono hsub).trans ?_
  rw [measureReal_def, ← Measure.map_apply hmp.measurable hmeas, hmp.map_eq, ← measureReal_def]
  exact dkw_one_sided_sSup_cdf_sub_empirical Q hε

/-- Two-sided DKWMR inequality for a mutually independent i.i.d. family `(X_i)_{i ∈ κ}` on an
arbitrary probability space `(Ω, μ)`. -/
theorem iIndepFun.dkw_two_sided {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ] [Nonempty κ] {Q : Measure ℝ}
    [IsProbabilityMeasure Q] {X : κ → Ω → ℝ} (hindep : iIndepFun X μ)
    (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω : Ω | ε ≤ kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) := by
  have hmp := iIndepFun_map_pi hindep hX hmap
  have hmeas : MeasurableSet {x : κ → ℝ | ε ≤ kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q} :=
    (measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype Q) measurableSet_Ici
  change μ.real ((fun ω i ↦ X i ω) ⁻¹' {x : κ → ℝ | ε ≤ kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q}) ≤ _
  rw [measureReal_def, ← Measure.map_apply hmp.measurable hmeas, hmp.map_eq, ← measureReal_def]
  exact ProbabilityTheory.dkw_two_sided Q hε

/-- Strict-threshold two-sided DKWMR inequality for a mutually independent i.i.d. family
`(X_i)_{i ∈ κ}` on an arbitrary probability space `(Ω, μ)`. -/
theorem iIndepFun.dkw_two_sided_lt {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ] [Nonempty κ] {Q : Measure ℝ}
    [IsProbabilityMeasure Q] {X : κ → Ω → ℝ} (hindep : iIndepFun X μ)
    (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω : Ω | ε < kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) :=
  (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt)).trans
    (hindep.dkw_two_sided hX hmap hε)

end PublicTheorems

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness on a continuous law: for a single `Uniform(0, 1)` sample and `ε = 1/2`,
the one-sided deviation event has strictly positive probability `1/2`, bounded above by
`exp(-1/2)`. -/
theorem exists_dkw_uniform_pos_witness :
    let Q : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
    let μ : Measure (Fin 1 → ℝ) := Measure.pi fun _ ↦ Q
    (0 : ℝ) < μ.real {x : Fin 1 → ℝ | ∃ t : ℝ, (1 / 2 : ℝ) ≤ empiricalCdfOfFintype x t - cdf Q t} ∧
      μ.real {x : Fin 1 → ℝ | ∃ t : ℝ, (1 / 2 : ℝ) ≤ empiricalCdfOfFintype x t - cdf Q t} ≤
        Real.exp (-2 * ((1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 2) := by
  let Q : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let μ : Measure (Fin 1 → ℝ) := Measure.pi fun _ ↦ Q
  have hcdf_half : cdf Q (1 / 2) = 1 / 2 := by
    have h := TauCeti.Probability.cdf_uniformMeasure (a := (0 : ℝ)) (b := 1) zero_lt_one (1 / 2)
    norm_num at h
    exact h
  have hsub : {x : Fin 1 → ℝ | x 0 ≤ 1 / 2} ⊆
      {x : Fin 1 → ℝ | ∃ t : ℝ, (1 / 2 : ℝ) ≤ empiricalCdfOfFintype x t - cdf Q t} := by
    intro x hx
    refine ⟨1 / 2, ?_⟩
    rw [empiricalCdfOfFintype_apply, Fintype.card_fin]
    have hx' : x 0 ≤ 1 / 2 := hx
    rw [Fin.sum_univ_one, Set.indicator_of_mem hx', Pi.one_apply, Nat.cast_one, inv_one,
      one_mul, hcdf_half]
    norm_num
  have hpos_pre : (0 : ℝ) < μ.real {x : Fin 1 → ℝ | x 0 ≤ 1 / 2} := by
    have heq : {x : Fin 1 → ℝ | x 0 ≤ 1 / 2} = (fun x : Fin 1 → ℝ ↦ x 0) ⁻¹' Set.Iic (1 / 2) := rfl
    have hIic : Q (Set.Iic (1 / 2 : ℝ)) = ENNReal.ofReal (1 / 2) := by
      have h := (ofReal_cdf Q (1 / 2)).symm
      rwa [hcdf_half] at h
    rw [heq, measureReal_def, ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Iic,
      (measurePreserving_eval (fun _ : Fin 1 ↦ Q) 0).map_eq, hIic,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hdkw := dkw_one_sided_empirical_sub_cdf_ge (κ := Fin 1) Q (ε := 1 / 2) (by norm_num)
  exact ⟨lt_of_lt_of_le hpos_pre (measureReal_mono hsub), by simpa using hdkw⟩

/-- Sharpness witness for the DKWMR exponent constant `2`: for `n = 1`, `ε = 1/2`, and
`Q = Uniform(0, 1)`, the one-sided exceedance probability equals `1/2`, which satisfies the
DKWMR bound `exp(-1/2)` while strictly exceeding `exp(-4 * 1 * (1/2)^2) = exp(-1)`. -/
theorem exists_dkw_binomial_sharpness_witness :
    let Q : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
    let μ : Measure (Fin 1 → ℝ) := Measure.pi fun _ ↦ Q
    (1 / 2 : ℝ) ≤ μ.real {x : Fin 1 → ℝ |
        ∃ t : ℝ, (1 / 2 : ℝ) ≤ empiricalCdfOfFintype x t - cdf Q t} ∧
      Real.exp (-4 * ((1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 2) <
        μ.real {x : Fin 1 → ℝ | ∃ t : ℝ, (1 / 2 : ℝ) ≤ empiricalCdfOfFintype x t - cdf Q t} := by
  let Q : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let μ : Measure (Fin 1 → ℝ) := Measure.pi fun _ ↦ Q
  have hcdf_half : cdf Q (1 / 2) = 1 / 2 := by
    have h := TauCeti.Probability.cdf_uniformMeasure (a := (0 : ℝ)) (b := 1) zero_lt_one (1 / 2)
    norm_num at h
    exact h
  have hsub : {x : Fin 1 → ℝ | x 0 ≤ 1 / 2} ⊆
      {x : Fin 1 → ℝ | ∃ t : ℝ, (1 / 2 : ℝ) ≤ empiricalCdfOfFintype x t - cdf Q t} := by
    intro x hx
    refine ⟨1 / 2, ?_⟩
    rw [empiricalCdfOfFintype_apply, Fintype.card_fin]
    have hx' : x 0 ≤ 1 / 2 := hx
    rw [Fin.sum_univ_one, Set.indicator_of_mem hx', Pi.one_apply, Nat.cast_one, inv_one,
      one_mul, hcdf_half]
    norm_num
  have hval : μ.real {x : Fin 1 → ℝ | x 0 ≤ 1 / 2} = 1 / 2 := by
    have heq : {x : Fin 1 → ℝ | x 0 ≤ 1 / 2} = (fun x : Fin 1 → ℝ ↦ x 0) ⁻¹' Set.Iic (1 / 2) := rfl
    have hIic : Q (Set.Iic (1 / 2 : ℝ)) = ENNReal.ofReal (1 / 2) := by
      have h := (ofReal_cdf Q (1 / 2)).symm
      rwa [hcdf_half] at h
    rw [heq, measureReal_def, ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Iic,
      (measurePreserving_eval (fun _ : Fin 1 ↦ Q) 0).map_eq, hIic,
      ENNReal.toReal_ofReal (by norm_num)]
  have hge : (1 / 2 : ℝ) ≤
      μ.real {x : Fin 1 → ℝ | ∃ t : ℝ, (1 / 2 : ℝ) ≤ empiricalCdfOfFintype x t - cdf Q t} :=
    hval.symm.trans_le (measureReal_mono hsub)
  have hexp_lt : Real.exp (-4 * ((1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 2) < 1 / 2 := by
    rw [show (-4 * ((1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 2) = -1 by norm_num, Real.exp_neg]
    have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
  exact ⟨hge, hexp_lt.trans_le hge⟩

end Witnesses

end ProbabilityTheory
