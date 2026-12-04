module

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Uniform Coupling Reduction for Empirical Cumulative Distribution Functions

This module proves the probability integral transform with randomized tie-breaking on
$\mathbb{R} \times (0, 1)$ and the resulting i.i.d. uniform coupling for empirical cumulative
distribution functions under standard Lean axioms:

1. For any Borel probability measure $\mu$ on $\mathbb{R}$ and $U \sim \mathrm{Uniform}(0, 1)$
   independent of $X \sim \mu$, the randomized PIT variable
   $$W = \mu((-\infty, X)) + \mu(\{X\}) U$$
   is distributed according to $\mathrm{Uniform}(0, 1)$
   (`PaperLib.ProbabilityTheory.hasLaw_randomizedPit`).
2. Given $n \ge 1$ i.i.d. real observations $X_1, \dots, X_n \sim \mu$, coupling with an
   independent $\mathrm{Uniform}(0, 1)^n$ sample yields i.i.d. $\mathrm{Uniform}(0, 1)$
   variables $W_1, \dots, W_n$ satisfying $W_i \le F_\mu(t) \iff X_i \le t$ and
   $\hat{F}_{n, W}(F_\mu(t)) = \hat{F}_{n, X}(t)$ almost surely simultaneously for all
   $t \in \mathbb{R}$ (`PaperLib.ProbabilityTheory.exists_uniform_empiricalCdf_coupling`).
3. As a corollary, variance-weighted empirical CDF deviation probabilities reduce from arbitrary
   Borel probability measures $\mu$ on $\mathbb{R}$ to $\mathrm{Uniform}(0, 1)$
   (`ProbabilityTheory.exists_uniform_coupling_reduction`).

## Main declarations

- `PaperLib.ProbabilityTheory.randomizedPit`: randomized probability integral transform map.
- `PaperLib.ProbabilityTheory.measurable_randomizedPit`: Borel measurability of `randomizedPit`.
- `PaperLib.ProbabilityTheory.hasLaw_randomizedPit`: randomized probability integral transform on
  $\mu \otimes \mathrm{Uniform}(0, 1)$ (also exported as
  `ProbabilityTheory.hasLaw_uniformize_prod`).
- `PaperLib.ProbabilityTheory.exists_uniform_empiricalCdf_coupling`: simultaneous sample-path
  empirical CDF coupling to i.i.d. $\mathrm{Uniform}(0, 1)$ random variables.
- `ProbabilityTheory.exists_uniform_coupling_reduction`: corollary reducing variance-weighted
  empirical CDF deviation probabilities from $\mu$ to $\mathrm{Uniform}(0, 1)$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

private lemma volume_Ioo_unit_compl :
    (volume.restrict (Set.Ioo (0 : ℝ) 1)) (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
  have hfin : (volume.restrict (Set.Ioo (0 : ℝ) 1)) (Set.Ioo (0 : ℝ) 1) ≠ ⊤ := by
    simp [Real.volume_Ioo]
  rw [measure_compl measurableSet_Ioo hfin, Measure.restrict_apply_univ,
    Measure.restrict_apply measurableSet_Ioo, Set.inter_self, Real.volume_Ioo, sub_zero,
    ENNReal.ofReal_one, tsub_self]

private lemma cdf_flat_interval_null (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {r : ℝ} (hr1 : r < 1) (a : ℝ) (ha : r ≤ μ.real (Set.Iic a)) :
    μ {x : ℝ | a < x ∧ μ.real (Set.Iic x) ≤ r} = 0 := by
  let F : ℝ → ℝ := fun x ↦ μ.real (Set.Iic x)
  have hF_mono : Monotone F := fun x y hxy ↦ measureReal_mono (μ := μ) (Set.Iic_subset_Iic.mpr hxy)
  have hF_eq_cdf : F = cdf μ := by ext x; rw [cdf_eq_real]
  set A : Set ℝ := {x : ℝ | a < x ∧ F x ≤ r}
  rcases Set.eq_empty_or_nonempty A with hA_empty | hA_ne
  · rw [hA_empty, measure_empty]
  · have hA_bdd : BddAbove A := by
      have htend : Tendsto F atTop (𝓝 1) := by rw [hF_eq_cdf]; exact tendsto_cdf_atTop μ
      rcases (htend.eventually (Ioi_mem_nhds hr1)).exists with ⟨M, hM⟩
      refine ⟨M, fun x hx ↦ ?_⟩
      by_contra! hMx
      have hle : F M ≤ F x := hF_mono hMx.le
      linarith [hx.2, hM]
    set b : ℝ := sSup A
    have ha_lt_b : a < b := hA_ne.some_mem.1.trans_le (le_csSup hA_bdd hA_ne.some_mem)
    have hIoc_null : ∀ x ∈ A, μ (Set.Ioc a x) = 0 := by
      intro x hx
      have hdiff : Set.Iic x \ Set.Iic a = Set.Ioc a x := by
        ext y; simp [and_comm]
      rw [← measureReal_eq_zero_iff (measure_ne_top μ _), ← hdiff,
        measureReal_sdiff (Set.Iic_subset_Iic.mpr hx.1.le) measurableSet_Iic]
      change F x - F a = 0
      exact le_antisymm (by linarith [hx.2, show r ≤ F a from ha])
        (sub_nonneg.mpr (hF_mono hx.1.le))
    have hIoo_null : μ (Set.Ioo a b) = 0 := by
      rcases exists_seq_tendsto_sSup hA_ne hA_bdd with ⟨u, _, hu_tend, hu_mem⟩
      have hsub_u : Set.Ioo a b ⊆ ⋃ m : ℕ, Set.Ioc a (u m) := by
        intro x ⟨hax, hxb⟩
        rcases (hu_tend.eventually (Ioi_mem_nhds hxb)).exists with ⟨m, hm⟩
        exact Set.mem_iUnion.mpr ⟨m, hax, le_of_lt hm⟩
      exact measure_mono_null hsub_u (measure_iUnion_null fun m ↦ hIoc_null (u m) (hu_mem m))
    rcases em (b ∈ A) with hbA | hbA
    · have hsub_union : A ⊆ Set.Ioo a b ∪ {b} := fun x hx ↦ by
        rcases (le_csSup hA_bdd hx).eq_or_lt with rfl | hxb
        · exact Or.inr rfl
        · exact Or.inl ⟨hx.1, hxb⟩
      have hb_mem : b ∈ Set.Ioc a b := ⟨ha_lt_b, le_rfl⟩
      have hb_null : μ {b} = 0 :=
        measure_mono_null (Set.singleton_subset_iff.mpr hb_mem) (hIoc_null b hbA)
      exact measure_mono_null hsub_union (measure_union_null hIoo_null hb_null)
    · have hsubA : A ⊆ Set.Ioo a b := fun x hx ↦
        ⟨hx.1, lt_of_le_of_ne (le_csSup hA_bdd hx) (fun h ↦ hbA (h ▸ hx))⟩
      exact measure_mono_null hsubA hIoo_null

/-- The randomized probability integral transform map on $\mathbb{R} \times \mathbb{R}$,
sending $(x, u)$ to $\mu((-\infty, x)) + (\mu((-\infty, x]) - \mu((-\infty, x))) u$. -/
@[expose] def randomizedPit (μ : Measure ℝ) (x u : ℝ) : ℝ :=
  μ.real (Set.Iio x) + (μ.real (Set.Iic x) - μ.real (Set.Iio x)) * u

/-- The randomized probability integral transform map is Borel measurable on
$\mathbb{R} \times \mathbb{R}$. -/
theorem measurable_randomizedPit (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Measurable (fun z : ℝ × ℝ ↦ randomizedPit μ z.1 z.2) := by
  have hF_mono : Monotone (fun x : ℝ ↦ μ.real (Set.Iic x)) :=
    fun _ _ hxy ↦ measureReal_mono (μ := μ) (Set.Iic_subset_Iic.mpr hxy)
  have hF__mono : Monotone (fun x : ℝ ↦ μ.real (Set.Iio x)) :=
    fun _ _ hxy ↦ measureReal_mono (μ := μ) (Set.Iio_subset_Iio hxy)
  exact (hF__mono.measurable.comp measurable_fst).add
    (((hF_mono.measurable.comp measurable_fst).sub
      (hF__mono.measurable.comp measurable_fst)).mul measurable_snd)

/-- Randomized probability integral transform: for any Borel probability measure $\mu$ on
$\mathbb{R}$ and $U \sim \mathrm{Uniform}(0, 1)$ independent of $X \sim \mu$,
$\mathrm{randomizedPit}\,\mu\,X\,U = \mu((-\infty, X)) + \mu(\{X\}) U$ has law
$\mathrm{Uniform}(0, 1)$. -/
theorem hasLaw_randomizedPit (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    HasLaw (fun z : ℝ × ℝ ↦ randomizedPit μ z.1 z.2)
      (volume.restrict (Set.Ioo (0 : ℝ) 1))
      (μ.prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
  let ν : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hν_prob : IsProbabilityMeasure ν := ⟨by simp [ν, Real.volume_Ioo]⟩
  let F : ℝ → ℝ := fun x ↦ μ.real (Set.Iic x)
  let F_ : ℝ → ℝ := fun x ↦ μ.real (Set.Iio x)
  let g : ℝ × ℝ → ℝ := fun z ↦ F_ z.1 + (F z.1 - F_ z.1) * z.2
  have hF_mono : Monotone F := fun x y hxy ↦ measureReal_mono (μ := μ) (Set.Iic_subset_Iic.mpr hxy)
  have hg_meas : Measurable g := measurable_randomizedPit μ
  have hF_eq_cdf : F = cdf μ := by ext x; rw [cdf_eq_real]
  have hν_Iic : ∀ r : ℝ, ν.real (Set.Iic r) = max 0 (min r 1) := by
    intro r
    rcases le_total r 0 with hr0 | hr0
    · have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic r = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic, Set.mem_empty_iff_false,
          iff_false, not_and]; intro h _; linarith
      rw [measureReal_def, Measure.restrict_apply measurableSet_Iic, Set.inter_comm, hinter,
        measure_empty, ENNReal.toReal_zero, min_eq_left (hr0.trans zero_le_one), max_eq_left hr0]
    · rcases lt_or_ge r 1 with hr1 | hr1
      · have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic r = Set.Ioc 0 r := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic, Set.mem_Ioc]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans_lt hr1⟩, h2⟩⟩
        rw [measureReal_def, Measure.restrict_apply measurableSet_Iic, Set.inter_comm, hinter,
          Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hr0,
          min_eq_left hr1.le, max_eq_right hr0]
      · have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic r = Set.Ioo 0 1 := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic]
          exact ⟨fun ⟨h1, _⟩ ↦ h1, fun h ↦ ⟨h, h.2.le.trans hr1⟩⟩
        rw [measureReal_def, Measure.restrict_apply measurableSet_Iic, Set.inter_comm, hinter,
          Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one,
          min_eq_right hr1, max_eq_right zero_le_one]
  have hcdf_eq : ∀ r : ℝ, ((μ.prod ν).map g) (Set.Iic r) = ν (Set.Iic r) := by
    intro r
    have hmap_prob : IsProbabilityMeasure ((μ.prod ν).map g) :=
      ⟨by rw [Measure.map_apply hg_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    rw [← measureReal_eq_measureReal_iff, measureReal_def,
      Measure.map_apply hg_meas measurableSet_Iic, ← measureReal_def, hν_Iic r]
    have hg_bounds : ∀ᵐ z ∂(μ.prod ν), 0 ≤ g z ∧ g z ≤ 1 := by
      have hnu_ae : ∀ᵐ z : ℝ × ℝ ∂(μ.prod ν), z.2 ∈ Set.Ioo (0 : ℝ) 1 := by
        rw [ae_iff]
        have hset : {z : ℝ × ℝ | z.2 ∉ Set.Ioo (0 : ℝ) 1} =
            Set.univ ×ˢ (Set.Ioo (0 : ℝ) 1)ᶜ := by ext z; simp
        rw [hset, Measure.prod_prod, volume_Ioo_unit_compl, mul_zero]
      filter_upwards [hnu_ae] with z ⟨hz0, hz1⟩
      have hdiff_nonneg : 0 ≤ F z.1 - F_ z.1 :=
        sub_nonneg.mpr (measureReal_mono (μ := μ) Set.Iio_subset_Iic_self)
      have hF1 : F z.1 ≤ 1 := measureReal_le_one
      have hF_0 : 0 ≤ F_ z.1 := measureReal_nonneg
      refine ⟨by nlinarith, by nlinarith⟩
    have hzero_null : (μ.prod ν) (g ⁻¹' Set.Iic 0) = 0 := by
      have hF0_null : μ {x : ℝ | F x ≤ 0} = 0 := by
        have htend : Tendsto F atTop (𝓝 1) := by rw [hF_eq_cdf]; exact tendsto_cdf_atTop μ
        rcases (htend.eventually (Ioi_mem_nhds zero_lt_one)).exists with ⟨M, hM⟩
        set B0 : Set ℝ := {x : ℝ | F x ≤ 0}
        rcases Set.eq_empty_or_nonempty B0 with hB_empty | hB_ne
        · rw [hB_empty, measure_empty]
        · have hB_bdd : BddAbove B0 := ⟨M, fun x hx ↦ by
            by_contra! hMx
            have hle : F M ≤ F x := hF_mono hMx.le
            linarith [show F x ≤ 0 from hx]⟩
          set b : ℝ := sSup B0
          rcases em (b ∈ B0) with hbB | hbB
          · have hFb0 : μ (Set.Iic b) = 0 := by
              rw [← measureReal_eq_zero_iff (measure_ne_top μ _)]
              exact le_antisymm hbB measureReal_nonneg
            exact measure_mono_null (fun x hx ↦ le_csSup hB_bdd hx) hFb0
          · rcases exists_seq_tendsto_sSup hB_ne hB_bdd with ⟨u, _, hu_tend, hu_mem⟩
            have hsub_seq : B0 ⊆ ⋃ m : ℕ, Set.Iic (u m) := by
              intro x hx
              have hlt : x < b := lt_of_le_of_ne (le_csSup hB_bdd hx) (fun h ↦ hbB (h ▸ hx))
              rcases (hu_tend.eventually (Ioi_mem_nhds hlt)).exists with ⟨m, hm⟩
              exact Set.mem_iUnion.mpr ⟨m, le_of_lt hm⟩
            exact measure_mono_null hsub_seq (measure_iUnion_null fun m ↦ by
              rw [← measureReal_eq_zero_iff (measure_ne_top μ _)]
              exact le_antisymm (hu_mem m) measureReal_nonneg)
      have hsub : g ⁻¹' Set.Iic 0 ⊆ ({x : ℝ | F x ≤ 0} ×ˢ Set.univ) ∪
          (Set.univ ×ˢ (Set.Ioo (0 : ℝ) 1)ᶜ) := by
        rintro ⟨x, u⟩ hxu
        by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
        · left
          simp only [Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true]
          have hdiff : 0 ≤ F x - F_ x :=
            sub_nonneg.mpr (measureReal_mono (μ := μ) Set.Iio_subset_Iic_self)
          have hF_0 : 0 ≤ F_ x := measureReal_nonneg
          by_contra! hFx_pos
          have hgx : g (x, u) ≤ 0 := hxu
          dsimp only [g] at hgx
          have hprod_nonneg : 0 ≤ (F x - F_ x) * u := mul_nonneg hdiff hu.1.le
          have hF_0' : F_ x = 0 := le_antisymm (by linarith) hF_0
          rw [hF_0', sub_zero, zero_add] at hgx
          have h1 : 0 < F x * u := mul_pos hFx_pos hu.1
          linarith
        · exact Set.mem_union_right _ ⟨Set.mem_univ _, hu⟩
      exact measure_mono_null hsub (measure_union_null
        (by rw [Measure.prod_prod, hF0_null, zero_mul])
        (by rw [Measure.prod_prod, volume_Ioo_unit_compl, mul_zero]))
    rcases le_total r 0 with hr0 | hr0
    · rw [min_eq_left (hr0.trans zero_le_one), max_eq_left hr0]
      rcases hr0.lt_or_eq with hr_lt0 | rfl
      · have hnull : (μ.prod ν) (g ⁻¹' Set.Iic r) = 0 :=
          measure_mono_null (Set.preimage_mono (Set.Iic_subset_Iic.mpr hr_lt0.le)) hzero_null
        rw [measureReal_def, hnull, ENNReal.toReal_zero]
      · simp [measureReal_def, hzero_null]
    · rcases le_total 1 r with hr1 | hr1
      · rw [min_eq_right hr1, max_eq_right zero_le_one]
        have huniv : (μ.prod ν) (g ⁻¹' Set.Iic r) = 1 := by
          rw [← measure_univ (μ := μ.prod ν)]
          exact measure_congr (ae_eq_univ.mpr (hg_bounds.mono fun z ⟨_, hz1⟩ ↦ hz1.trans hr1))
        rw [measureReal_def, huniv, ENNReal.toReal_one]
      · rcases hr0.eq_or_lt with rfl | hr_pos
        · simp [measureReal_def, hzero_null]
        rcases hr1.eq_or_lt with rfl | hr_lt1
        · have huniv : (μ.prod ν) (g ⁻¹' Set.Iic 1) = 1 := by
            rw [← measure_univ (μ := μ.prod ν)]
            exact measure_congr (ae_eq_univ.mpr (hg_bounds.mono fun z ⟨_, hz1⟩ ↦ hz1))
          simp [measureReal_def, huniv]
        rw [min_eq_left hr1, max_eq_right hr0]
        set S_r : Set ℝ := {x : ℝ | r ≤ F x}
        have hS_ne : S_r.Nonempty := by
          have htend : Tendsto F atTop (𝓝 1) := by rw [hF_eq_cdf]; exact tendsto_cdf_atTop μ
          exact (htend.eventually (Ioi_mem_nhds hr_lt1)).exists.imp fun x hx ↦ hx.le
        have hS_bdd : BddBelow S_r := by
          have htend : Tendsto F atBot (𝓝 0) := by rw [hF_eq_cdf]; exact tendsto_cdf_atBot μ
          rcases (htend.eventually (Iio_mem_nhds hr_pos)).exists with ⟨M, hM⟩
          refine ⟨M, fun x hx ↦ ?_⟩
          by_contra! hxM
          have hle : F x ≤ F M := hF_mono hxM.le
          linarith [show r ≤ F x from hx]
        set x_r : ℝ := sInf S_r
        have hx_r_ge : r ≤ F x_r := by
          have hcont : ContinuousWithinAt F (Set.Ici x_r) x_r := by
            rw [hF_eq_cdf]; exact (cdf μ).right_continuous x_r
          rcases exists_seq_tendsto_sInf hS_ne hS_bdd with ⟨u, _, hu_tend, hu_mem⟩
          have hu_ici : Tendsto u atTop (𝓝[Set.Ici x_r] x_r) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tend
              (Eventually.of_forall fun m ↦ csInf_le hS_bdd (hu_mem m))
          exact ge_of_tendsto (hcont.tendsto.comp hu_ici)
            (Eventually.of_forall fun m ↦ hu_mem m)
        have hx_r_le : F_ x_r ≤ r := by
          have hseq : (⋃ m : ℕ, Set.Iic (x_r - 1 / ((m : ℝ) + 1))) = Set.Iio x_r := by
            ext x; simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_Iio]
            constructor
            · rintro ⟨m, hm⟩; linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
            · intro hx
              rcases exists_nat_one_div_lt (sub_pos.mpr hx) with ⟨m, hm⟩
              exact ⟨m, by linarith⟩
          have hmono_seq : Monotone (fun m : ℕ ↦ Set.Iic (x_r - 1 / ((m : ℝ) + 1))) :=
            fun _ _ hm ↦ Set.Iic_subset_Iic.mpr (by gcongr)
          have htend_m : Tendsto (fun m : ℕ ↦ μ (Set.Iic (x_r - 1 / ((m : ℝ) + 1))))
              atTop (𝓝 (μ (Set.Iio x_r))) :=
            hseq ▸ tendsto_measure_iUnion_atTop hmono_seq
          have hle_m : ∀ m : ℕ, μ (Set.Iic (x_r - 1 / ((m : ℝ) + 1))) ≤ ENNReal.ofReal r := by
            intro m
            have hlt_xr : x_r - 1 / ((m : ℝ) + 1) < x_r := by
              linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
            have hF_lt : F (x_r - 1 / ((m : ℝ) + 1)) < r := by
              by_contra! hge
              exact absurd (csInf_le hS_bdd hge) (not_le_of_gt hlt_xr)
            rw [← ofReal_measureReal]
            exact ENNReal.ofReal_le_ofReal hF_lt.le
          have hIio_le := le_of_tendsto htend_m (Eventually.of_forall hle_m)
          dsimp only [F_]
          rw [measureReal_def]
          exact ENNReal.toReal_le_of_le_ofReal hr0 hIio_le
        let U_r : Set ℝ := {u : ℝ | F_ x_r + (F x_r - F_ x_r) * u ≤ r}
        have hU_meas : MeasurableSet U_r := by measurability
        have hU_prob : (F x_r - F_ x_r) * ν.real U_r = r - F_ x_r := by
          rcases (sub_nonneg.mpr (hx_r_le.trans hx_r_ge)).eq_or_lt with hdiff0 | hdiff_pos
          · have h1 : F_ x_r = r := by linarith
            rw [← hdiff0, zero_mul, h1, sub_self]
          · set pu : ℝ := (r - F_ x_r) / (F x_r - F_ x_r)
            have hpu0 : 0 ≤ pu := div_nonneg (sub_nonneg.mpr hx_r_le) hdiff_pos.le
            have hpu1 : pu ≤ 1 := (div_le_one hdiff_pos).mpr (by linarith)
            have hU_eq : U_r = Set.Iic pu := by
              ext u
              simp only [U_r, Set.mem_ofPred_eq, Set.mem_Iic, pu, le_div_iff₀ hdiff_pos]
              constructor <;> intro h <;> linarith
            rw [hU_eq, hν_Iic pu, min_eq_left hpu1, max_eq_right hpu0]
            dsimp only [pu]
            field_simp
        let A_r : Set ℝ := {x : ℝ | x_r < x ∧ F x ≤ r}
        have hAr_null : μ A_r = 0 := cdf_flat_interval_null μ hr_lt1 x_r hx_r_ge
        let T_r : Set (ℝ × ℝ) := (Set.Iio x_r ×ˢ Set.univ) ∪ ({x_r} ×ˢ U_r)
        have hae_eq_T : (g ⁻¹' Set.Iic r : Set (ℝ × ℝ)) =ᵐ[μ.prod ν] T_r := by
          have hsub : symmDiff (g ⁻¹' Set.Iic r) T_r ⊆
              (A_r ×ˢ Set.univ) ∪ (Set.univ ×ˢ (Set.Ioo (0 : ℝ) 1)ᶜ) := by
            rintro ⟨x, u⟩ hxu
            by_cases hxA : x ∈ A_r
            · exact Set.mem_union_left _ ⟨hxA, Set.mem_univ _⟩
            · by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
              · exfalso
                have hiff : g (x, u) ≤ r ↔ (x, u) ∈ T_r := by
                  rcases lt_trichotomy x x_r with hlt | rfl | hgt
                  · have hFx_lt : F x < r := by
                      by_contra! hge
                      exact absurd (csInf_le hS_bdd hge) (not_le_of_gt hlt)
                    have hdiff : 0 ≤ F x - F_ x :=
                      sub_nonneg.mpr (measureReal_mono (μ := μ) Set.Iio_subset_Iic_self)
                    have hg_lt : g (x, u) < r := by
                      have h1 : g (x, u) ≤ F x := by dsimp only [g]; nlinarith [hu.2]
                      exact h1.trans_lt hFx_lt
                    simp only [T_r, Set.mem_union, Set.mem_prod, Set.mem_Iio, Set.mem_univ,
                      and_true, Set.mem_singleton_iff]
                    exact iff_of_true hg_lt.le (Or.inl hlt)
                  · simp only [T_r, Set.mem_union, Set.mem_prod, Set.mem_Iio, lt_irrefl,
                      Set.mem_univ, and_true, Set.mem_singleton_iff, true_and, false_or, U_r,
                      Set.mem_ofPred_eq, g]
                  · have hFx_gt : r < F x := by
                      by_contra! hle
                      exact hxA ⟨hgt, hle⟩
                    have hF_x_ge : r ≤ F_ x := by
                      rcases (exists_lt_of_csInf_lt hS_ne hgt) with ⟨y, hyS, hyx⟩
                      exact hyS.trans (measureReal_mono (μ := μ) (Set.Iic_subset_Iio.mpr hyx))
                    have hg_gt : r < g (x, u) := by
                      have h1 : (1 - u) * r ≤ (1 - u) * F_ x :=
                        mul_le_mul_of_nonneg_left hF_x_ge (by linarith [hu.2])
                      have h2 : u * r < u * F x := mul_lt_mul_of_pos_left hFx_gt hu.1
                      dsimp only [g]
                      linarith
                    simp only [T_r, Set.mem_union, Set.mem_prod, Set.mem_Iio, Set.mem_univ,
                      and_true, Set.mem_singleton_iff]
                    exact iff_of_false (not_le_of_gt hg_gt)
                      (by rintro (h | ⟨rfl, _⟩) <;> linarith)
                simp only [Set.mem_symmDiff, Set.mem_preimage, Set.mem_Iic] at hxu
                tauto
              · exact Set.mem_union_right _ ⟨Set.mem_univ _, hu⟩
          have hnull_symm : (μ.prod ν) (symmDiff (g ⁻¹' Set.Iic r) T_r) = 0 :=
            measure_mono_null hsub (measure_union_null
              (by rw [Measure.prod_prod, hAr_null, zero_mul])
              (by rw [Measure.prod_prod, volume_Ioo_unit_compl, mul_zero]))
          exact ae_eq_set.mpr
            ⟨measure_mono_null (fun z hz ↦ Or.inl hz) hnull_symm,
             measure_mono_null (fun z hz ↦ Or.inr hz) hnull_symm⟩
        have hT_prob : (μ.prod ν).real T_r = r := by
          have hdisj : Disjoint (Set.Iio x_r ×ˢ (Set.univ : Set ℝ)) ({x_r} ×ˢ U_r) := by
            rw [Set.disjoint_prod]
            left
            simp [Set.disjoint_singleton_right]
          have hsing : μ.real {x_r} = F x_r - F_ x_r := by
            have hdiff : Set.Iic x_r \ Set.Iio x_r = ({x_r} : Set ℝ) := by
              ext x; simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Iio, not_lt,
                Set.mem_singleton_iff]
              exact le_antisymm_iff.symm
            rw [← hdiff, measureReal_sdiff Set.Iio_subset_Iic_self measurableSet_Iio]
          rw [measureReal_union hdisj ((measurableSet_singleton x_r).prod hU_meas),
            measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
            ← measureReal_def, measureReal_def (s := {x_r} ×ˢ U_r), Measure.prod_prod,
            ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
            show ν.real Set.univ = 1 from by simp [measureReal_def], mul_one, hsing, hU_prob]
          ring
        rw [measureReal_congr hae_eq_T, hT_prob]
  exact ⟨hg_meas.aemeasurable, Measure.ext_of_Iic ((μ.prod ν).map g) ν hcdf_eq⟩

/-- Simultaneous sample-path uniform empirical CDF coupling: given i.i.d. real observations
$X_1, \dots, X_n \sim \mu$, coupling with an independent $\mathrm{Uniform}(0, 1)^n$ sample yields
i.i.d. $\mathrm{Uniform}(0, 1)$ random variables $W_1, \dots, W_n$ satisfying
$W_i(z) = \mathrm{randomizedPit}\,\mu\,(X_i(z_1))\,(z_2(i))$,
$W_i(z) \le F_\mu(t) \iff X_i(z_1) \le t$, and
$\hat{F}_{n, W}(F_\mu(t)) = \hat{F}_{n, X}(t)$ almost surely simultaneously for all $i$ and
$t \in \mathbb{R}$. -/
theorem exists_uniform_empiricalCdf_coupling (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (n : ℕ) [NeZero n] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) μ P) :
    ∃ W : Fin n → Ω × (Fin n → ℝ) → ℝ,
      iIndepFun W (P.prod (Measure.pi fun _ : Fin n ↦ volume.restrict (Set.Ioo (0 : ℝ) 1))) ∧
      (∀ i, HasLaw (W i) (volume.restrict (Set.Ioo (0 : ℝ) 1))
        (P.prod (Measure.pi fun _ : Fin n ↦ volume.restrict (Set.Ioo (0 : ℝ) 1)))) ∧
      (∀ᵐ z ∂(P.prod (Measure.pi fun _ : Fin n ↦ volume.restrict (Set.Ioo (0 : ℝ) 1))),
        (∀ i, W i z = randomizedPit μ (X i z.1) (z.2 i)) ∧
        (∀ i t, W i z ≤ cdf μ t ↔ X i z.1 ≤ t) ∧
        (∀ t : ℝ, empiricalCdfOfFintype (fun i ↦ W i z) (cdf μ t) =
          empiricalCdfOfFintype (fun i ↦ X i z.1) t)) := by
  let ν : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hν_prob : IsProbabilityMeasure ν := ⟨by simp [ν, Real.volume_Ioo]⟩
  let νPi : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ ν
  have hνPi_prob : IsProbabilityMeasure νPi := Measure.pi.instIsProbabilityMeasure _
  let Ω' : Type _ := Ω × (Fin n → ℝ)
  let P' : Measure Ω' := P.prod νPi
  have hP'_prob : IsProbabilityMeasure P' := inferInstance
  let F : ℝ → ℝ := fun x ↦ μ.real (Set.Iic x)
  let F_ : ℝ → ℝ := fun x ↦ μ.real (Set.Iio x)
  let g : ℝ × ℝ → ℝ := fun z ↦ randomizedPit μ z.1 z.2
  have hF_mono : Monotone F := fun x y hxy ↦ measureReal_mono (μ := μ) (Set.Iic_subset_Iic.mpr hxy)
  have hg_meas : Measurable g := measurable_randomizedPit μ
  let Y : Fin n → Ω → ℝ := fun i ↦ (hX i).aemeasurable.mk (X i)
  have hYm : ∀ i, Measurable (Y i) := fun i ↦ (hX i).aemeasurable.measurable_mk
  have haeXY : ∀ i, X i =ᵐ[P] Y i := fun i ↦ (hX i).aemeasurable.ae_eq_mk
  have hY_law : ∀ i, HasLaw (Y i) μ P := fun i ↦
    ⟨(hYm i).aemeasurable, (Measure.map_congr (haeXY i)).symm.trans (hX i).map_eq⟩
  have hindY : iIndepFun Y P := hindep.congr haeXY
  let W : Fin n → Ω' → ℝ := fun i z ↦ g (Y i z.1, z.2 i)
  have hWm : ∀ i, Measurable (W i) := fun i ↦ hg_meas.comp
    (((hYm i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hWtuple_meas : Measurable (fun z : Ω' ↦ fun i ↦ W i z) := Measurable.of_eval hWm
  have hmap_pi : P'.map (fun z i ↦ W i z) = νPi := by
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    symm
    have hpre : (fun z : Ω' ↦ fun i ↦ W i z) ⁻¹' Set.univ.pi s =
        {z : Ω × (Fin n → ℝ) | z.2 ∈ Set.univ.pi fun i ↦ {u | g (Y i z.1, u) ∈ s i}} := by
      ext ⟨ω, u⟩; exact Iff.rfl
    have hmeas_pre : MeasurableSet
        {z : Ω × (Fin n → ℝ) | z.2 ∈ Set.univ.pi fun i ↦ {u | g (Y i z.1, u) ∈ s i}} :=
      hpre ▸ (MeasurableSet.univ_pi hs).preimage hWtuple_meas
    rw [Measure.map_apply hWtuple_meas (MeasurableSet.univ_pi hs), hpre,
      Measure.prod_apply hmeas_pre]
    have hsec : ∀ ω : Ω,
        νPi (Prod.mk ω ⁻¹'
          {z : Ω × (Fin n → ℝ) | z.2 ∈ Set.univ.pi fun i ↦ {u | g (Y i z.1, u) ∈ s i}}) =
        ∏ i : Fin n, ∫⁻ u, (s i).indicator (1 : ℝ → ℝ≥0∞) (g (Y i ω, u)) ∂ν := by
      intro ω
      have hset_eq : Prod.mk ω ⁻¹'
          {z : Ω × (Fin n → ℝ) | z.2 ∈ Set.univ.pi fun i ↦ {u | g (Y i z.1, u) ∈ s i}} =
          Set.univ.pi fun i ↦ {u | g (Y i ω, u) ∈ s i} := rfl
      rw [hset_eq, Measure.pi_pi]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hmeas_sec : Measurable (fun u : ℝ ↦ g (Y i ω, u)) :=
        hg_meas.comp (measurable_const.prodMk measurable_id)
      change ν ((fun u : ℝ ↦ g (Y i ω, u)) ⁻¹' s i) = _
      rw [← Measure.map_apply hmeas_sec (hs i), ← lintegral_indicator_one (hs i)]
      exact lintegral_map (measurable_const.indicator (hs i)) hmeas_sec
    rw [lintegral_congr hsec]
    let φ : Fin n → ℝ → ℝ≥0∞ := fun i x ↦ ∫⁻ u, (s i).indicator (1 : ℝ → ℝ≥0∞) (g (x, u)) ∂ν
    have hφ_meas : ∀ i, Measurable (φ i) := fun i ↦
      ((measurable_const.indicator (hs i)).comp hg_meas).lintegral_prod_right
        (f := fun x u ↦ (s i).indicator (1 : ℝ → ℝ≥0∞) (g (x, u)))
    have hind_φ : iIndepFun (fun i ω ↦ φ i (Y i ω)) P := hindY.comp φ hφ_meas
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind_φ
      (fun i ↦ (hφ_meas i).comp (hYm i))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h1 : ∫⁻ ω, φ i (Y i ω) ∂P = ∫⁻ x, φ i x ∂μ := by
      rw [← lintegral_map (hφ_meas i) (hYm i), (hY_law i).map_eq]
    have h2 : ∫⁻ x, φ i x ∂μ = ∫⁻ z, (s i).indicator (1 : ℝ → ℝ≥0∞) (g z) ∂(μ.prod ν) :=
      (lintegral_prod (fun z ↦ (s i).indicator (1 : ℝ → ℝ≥0∞) (g z))
        ((measurable_const.indicator (hs i)).comp hg_meas).aemeasurable).symm
    have h3 : ∫⁻ z, (s i).indicator (1 : ℝ → ℝ≥0∞) (g z) ∂(μ.prod ν) = ν (s i) := by
      have hmap_lint : ∫⁻ x, (s i).indicator (1 : ℝ → ℝ≥0∞) x ∂((μ.prod ν).map g) =
          ∫⁻ z, (s i).indicator (1 : ℝ → ℝ≥0∞) (g z) ∂(μ.prod ν) :=
        lintegral_map (measurable_const.indicator (hs i)) hg_meas
      rw [← hmap_lint, (hasLaw_randomizedPit μ).map_eq, lintegral_indicator_one (hs i)]
    exact (h1.trans (h2.trans h3)).symm
  have hW_law : ∀ i, HasLaw (W i) ν P' := fun i ↦ by
    refine ⟨(hWm i).aemeasurable, ?_⟩
    have heval : (W i) = Function.eval i ∘ (fun z : Ω' ↦ fun j ↦ W j z) := rfl
    rw [heval, ← Measure.map_map (measurable_pi_apply i) hWtuple_meas, hmap_pi, Measure.pi_map_eval]
    simp
  have hindW : iIndepFun W P' :=
    (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hWm i).aemeasurable).mpr
      (by simp_rw [(hW_law _).map_eq]; exact hmap_pi)
  refine ⟨W, hindW, hW_law, ?_⟩
  let P_μ : Set ℝ := ⋃ q : ℚ, {x : ℝ | (q : ℝ) < x ∧ F x ≤ F (q : ℝ)}
  have hPμ_null : μ P_μ = 0 := by
    refine measure_iUnion_null fun q ↦ ?_
    rcases (measureReal_le_one (μ := μ) (s := Set.Iic (q : ℝ))).eq_or_lt with hFq1 | hFq1
    · have hsub : {x : ℝ | (q : ℝ) < x ∧ F x ≤ F (q : ℝ)} ⊆ Set.Ioi (q : ℝ) := fun x hx ↦ hx.1
      have hIoi0 : μ (Set.Ioi (q : ℝ)) = 0 := by
        rw [← Set.compl_Iic, measure_compl measurableSet_Iic (measure_ne_top μ _), measure_univ]
        have hIic1 : μ (Set.Iic (q : ℝ)) = 1 := by
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def, hFq1,
            ENNReal.ofReal_one]
        rw [hIic1, tsub_self]
      exact measure_mono_null hsub hIoi0
    · exact cdf_flat_interval_null μ hFq1 (q : ℝ) le_rfl
  have hGood_ae : ∀ᵐ z : Ω' ∂P', (∀ i, X i z.1 = Y i z.1) ∧ (∀ i, Y i z.1 ∉ P_μ) ∧
      (∀ i, z.2 i ∈ Set.Ioo (0 : ℝ) 1) := by
    have h1 : ∀ᵐ z : Ω' ∂P', ∀ i, X i z.1 = Y i z.1 :=
      ae_all_iff.mpr fun i ↦ Measure.quasiMeasurePreserving_fst.ae (haeXY i)
    have h2 : ∀ᵐ z : Ω' ∂P', ∀ i, Y i z.1 ∉ P_μ := by
      refine ae_all_iff.mpr fun i ↦ ?_
      rw [ae_iff]
      simp only [not_not]
      have hpre : {z : Ω' | Y i z.1 ∈ P_μ} = (Y i ⁻¹' P_μ) ×ˢ Set.univ := by
        ext ⟨ω, u⟩; exact ⟨fun h ↦ ⟨h, Set.mem_univ _⟩, fun ⟨h, _⟩ ↦ h⟩
      rw [hpre, Measure.prod_prod]
      have hYP : P (Y i ⁻¹' P_μ) = 0 := by
        have hmeas_Pμ : MeasurableSet P_μ := MeasurableSet.iUnion fun q ↦
          (measurableSet_lt measurable_const measurable_id).inter
            (measurableSet_le hF_mono.measurable measurable_const)
        rw [← Measure.map_apply (hYm i) hmeas_Pμ, (hY_law i).map_eq, hPμ_null]
      rw [hYP, zero_mul]
    have h3 : ∀ᵐ z : Ω' ∂P', ∀ i, z.2 i ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ae_all_iff.mpr fun i ↦ ?_
      rw [ae_iff]
      have hpre : {z : Ω' | z.2 i ∉ Set.Ioo (0 : ℝ) 1} =
          Set.univ ×ˢ (Function.eval i ⁻¹' (Set.Ioo (0 : ℝ) 1)ᶜ) := by
        ext ⟨ω, u⟩; exact ⟨fun h ↦ ⟨Set.mem_univ _, h⟩, fun ⟨_, h⟩ ↦ h⟩
      have hnu_univ : (∏ _j ∈ Finset.univ.erase i, ν Set.univ) = 1 := by simp
      have hnuPi_eval : (Measure.map (Function.eval i) νPi) (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
        rw [Measure.pi_map_eval, smul_apply, hnu_univ, one_smul]
        exact volume_Ioo_unit_compl
      rw [hpre, Measure.prod_prod,
        ← Measure.map_apply (measurable_pi_apply i) measurableSet_Ioo.compl, hnuPi_eval, mul_zero]
    exact h1.and (h2.and h3)
  filter_upwards [hGood_ae] with ⟨ω, u⟩ ⟨hXY, hnotP, hu_oo⟩
  have hW_eq : ∀ i, W i (ω, u) = randomizedPit μ (X i ω) (u i) := fun i ↦ by
    change randomizedPit μ (Y i ω) (u i) = randomizedPit μ (X i ω) (u i)
    rw [hXY i]
  have hiff : ∀ i t, W i (ω, u) ≤ cdf μ t ↔ X i ω ≤ t := fun i t ↦ by
    rw [hXY i, cdf_eq_real μ t]
    change F_ (Y i ω) + (F (Y i ω) - F_ (Y i ω)) * u i ≤ F t ↔ Y i ω ≤ t
    constructor
    · intro hWle
      by_contra! ht_lt
      have hFt_le : F t ≤ F_ (Y i ω) :=
        measureReal_mono (μ := μ) (Set.Iic_subset_Iio.mpr ht_lt)
      have hdiff : 0 ≤ F (Y i ω) - F_ (Y i ω) :=
        sub_nonneg.mpr (measureReal_mono (μ := μ) Set.Iio_subset_Iic_self)
      have hu0 : 0 < u i := (hu_oo i).1
      have hprod_nonpos : (F (Y i ω) - F_ (Y i ω)) * u i ≤ 0 := by linarith
      have hdiff_nonpos : F (Y i ω) - F_ (Y i ω) ≤ 0 :=
        nonpos_of_mul_nonpos_left hprod_nonpos hu0
      have hF_le_Ft : F_ (Y i ω) ≤ F t := by nlinarith
      have hFeq : F (Y i ω) = F t :=
        le_antisymm ((sub_nonpos.mp hdiff_nonpos).trans hF_le_Ft) (hF_mono ht_lt.le)
      rcases exists_rat_btwn ht_lt with ⟨q, hqt, hqY⟩
      exact hnotP i (Set.mem_iUnion.mpr ⟨q, hqY, hFeq ▸ hF_mono hqt.le⟩)
    · intro hYle
      have hdiff : 0 ≤ F (Y i ω) - F_ (Y i ω) :=
        sub_nonneg.mpr (measureReal_mono (μ := μ) Set.Iio_subset_Iic_self)
      have hu1 : u i < 1 := (hu_oo i).2
      calc
        F_ (Y i ω) + (F (Y i ω) - F_ (Y i ω)) * u i
          ≤ F_ (Y i ω) + (F (Y i ω) - F_ (Y i ω)) * 1 := by gcongr
        _ = F (Y i ω) := by ring
        _ ≤ F t := hF_mono hYle
  refine ⟨hW_eq, hiff, fun t ↦ ?_⟩
  simp only [empiricalCdfOfFintype_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : W i (ω, u) ≤ cdf μ t
  · have h' : X i ω ≤ t := (hiff i t).mp h
    simp [h, h']
  · have h' : ¬ (X i ω ≤ t) := fun hXle ↦ h ((hiff i t).mpr hXle)
    simp [h, h']

end PaperLib.ProbabilityTheory

namespace ProbabilityTheory

/-- Randomized probability integral transform: for any Borel probability measure $\mu$ on
$\mathbb{R}$ and $U \sim \mathrm{Uniform}(0, 1)$ independent of $X \sim \mu$,
$\mu((-\infty, X)) + \mu(\{X\}) U$ has law $\mathrm{Uniform}(0, 1)$. -/
theorem hasLaw_uniformize_prod (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    HasLaw (fun z : ℝ × ℝ ↦
        μ.real (Set.Iio z.1) + (μ.real (Set.Iic z.1) - μ.real (Set.Iio z.1)) * z.2)
      (volume.restrict (Set.Ioo (0 : ℝ) 1))
      (μ.prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) :=
  PaperLib.ProbabilityTheory.hasLaw_randomizedPit μ

/-- Coupling reduction of variance-weighted empirical CDF deviation events from an arbitrary Borel
probability measure $\mu$ on $\mathbb{R}$ to i.i.d. $\mathrm{Uniform}(0, 1)$ random variables. -/
theorem exists_uniform_coupling_reduction (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (n : ℕ) [NeZero n] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) μ P) {Δ : ℝ} (hΔ_pos : 0 < Δ) :
    ∃ W : Fin n → Ω × (Fin n → ℝ) → ℝ,
      iIndepFun W (P.prod (Measure.pi fun _ : Fin n ↦ volume.restrict (Set.Ioo (0 : ℝ) 1))) ∧
      (∀ i, HasLaw (W i) (volume.restrict (Set.Ioo (0 : ℝ) 1))
        (P.prod (Measure.pi fun _ : Fin n ↦ volume.restrict (Set.Ioo (0 : ℝ) 1)))) ∧
      P.real {ω | ∃ t : ℝ, Δ ≤ cdf μ t * (1 - cdf μ t) ∧
        Real.sqrt (Δ * (cdf μ t * (1 - cdf μ t))) ≤
          |cdf μ t - empiricalCdfOfFintype (fun i ↦ X i ω) t|} ≤
      (P.prod (Measure.pi fun _ : Fin n ↦ volume.restrict (Set.Ioo (0 : ℝ) 1))).real
        {z | ∃ p ∈ Set.Ioo (0 : ℝ) 1, Δ ≤ p * (1 - p) ∧
          Real.sqrt (Δ * (p * (1 - p))) ≤
            |p - empiricalCdfOfFintype (fun i ↦ W i z) p|} := by
  let ν : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hν_prob : IsProbabilityMeasure ν := ⟨by simp [ν, Real.volume_Ioo]⟩
  let νPi : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ ν
  have hνPi_prob : IsProbabilityMeasure νPi := Measure.pi.instIsProbabilityMeasure _
  let P' : Measure (Ω × (Fin n → ℝ)) := P.prod νPi
  have hP'_prob : IsProbabilityMeasure P' := inferInstance
  rcases PaperLib.ProbabilityTheory.exists_uniform_empiricalCdf_coupling μ n hindep hX with
    ⟨W, hindW, hW_law, hcoupling_ae⟩
  refine ⟨W, hindW, hW_law, ?_⟩
  let E_X : Set Ω := {ω | ∃ t : ℝ, Δ ≤ cdf μ t * (1 - cdf μ t) ∧
    Real.sqrt (Δ * (cdf μ t * (1 - cdf μ t))) ≤
      |cdf μ t - empiricalCdfOfFintype (fun i ↦ X i ω) t|}
  let E_W : Set (Ω × (Fin n → ℝ)) := {z | ∃ p ∈ Set.Ioo (0 : ℝ) 1, Δ ≤ p * (1 - p) ∧
    Real.sqrt (Δ * (p * (1 - p))) ≤ |p - empiricalCdfOfFintype (fun i ↦ W i z) p|}
  have hP_eq_P' : P.real E_X = P'.real (E_X ×ˢ Set.univ) := by
    rw [measureReal_def, measureReal_def, Measure.prod_prod, measure_univ, mul_one]
  have hae_sub : ∀ᵐ z : Ω × (Fin n → ℝ) ∂P', z ∈ E_X ×ˢ Set.univ → z ∈ E_W := by
    filter_upwards [hcoupling_ae] with z ⟨_, _, hemp_eq⟩
    rintro ⟨⟨t, htΔ, ht_diff⟩, -⟩
    set p : ℝ := cdf μ t
    have hp0 : 0 ≤ p := cdf_nonneg μ t
    have hp1 : p ≤ 1 := cdf_le_one μ t
    have hp_oo : p ∈ Set.Ioo (0 : ℝ) 1 := by
      constructor
      · by_contra! hp_le0
        have hp_eq0 : p = 0 := le_antisymm hp_le0 hp0
        rw [hp_eq0] at htΔ
        linarith
      · by_contra! hp_ge1
        have hp_eq1 : p = 1 := le_antisymm hp1 hp_ge1
        rw [hp_eq1] at htΔ
        linarith
    refine ⟨p, hp_oo, htΔ, ?_⟩
    rw [show empiricalCdfOfFintype (fun i ↦ W i z) p =
      empiricalCdfOfFintype (fun i ↦ X i z.1) t from hemp_eq t]
    exact ht_diff
  rw [hP_eq_P', measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top P' _) (measure_mono_ae hae_sub)

end ProbabilityTheory
