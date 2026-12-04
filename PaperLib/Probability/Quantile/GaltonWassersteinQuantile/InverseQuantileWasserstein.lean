/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Basic

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Dirac

/-!
# Generalized Inverse Quantile Extensions, Countermonotonic Couplings, and 1D Wasserstein Geometry

This module extends the canonical `Mathlib` and `TauCeti` quantile and one-dimensional optimal
transport foundations (`MeasureTheory.Measure.quantile`, `MeasureTheory.Measure.quantileCoupling`,
`TauCeti.wassersteinEDist`, `TauCeti.IsCoupling`, `TauCeti.HasFiniteMoment`, and
`ProbabilityTheory.cdf`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Probability.Quantile.countermonotonicCoupling`: the countermonotonic coupling of two
  real measures as the law of `(μ.quantile U, ν.quantile (1 - U))` for `U ~ Uniform(0, 1)`.

## Main results

* **Quantile & Skorokhod change-of-variables extensions**:
  `PaperLib.Probability.Quantile.quantile_cdf_le`,
  `PaperLib.Probability.Quantile.skorokhodQuantile_comp_pushforward_eq_law`,
  `PaperLib.Probability.Quantile.integrableOn_quantile_comp_iff`,
  `PaperLib.Probability.Quantile.integral_quantile_eq_integral`, and
  `PaperLib.Probability.Quantile.lintegral_quantile_eq_lintegral`.
* **Countermonotonic coupling & Fréchet–Hoeffding bounds**:
  `PaperLib.Probability.Quantile.countermonotonicCoupling_def`,
  `PaperLib.Probability.Quantile.isProbabilityMeasure_countermonotonicCoupling`,
  `PaperLib.Probability.Quantile.isCoupling_countermonotonicCoupling`,
  `PaperLib.Probability.Quantile.map_swap_countermonotonicCoupling`,
  `PaperLib.Probability.Quantile.frechetHoeffding_bounds`,
  `PaperLib.Probability.Quantile.countermonotonicCoupling_measureReal_Iic_prod`, and
  `PaperLib.Probability.Quantile.frechetHoeffding_attainment`.
* **Compact-rectangle concordance, supermodular & quadratic transport optimality**:
  `PaperLib.Probability.Quantile.integral_le_of_measureReal_Iic_prod_le`,
  `PaperLib.Probability.Quantile.integral_supermodular_le_quantileCoupling`,
  `PaperLib.Probability.Quantile.integral_countermonotonicCoupling_le_supermodular`,
  `PaperLib.Probability.Quantile.integral_mul_le_quantileCoupling`,
  `PaperLib.Probability.Quantile.integral_countermonotonicCoupling_le_mul`, and
  `PaperLib.Probability.Quantile.integral_sub_sq_extremal_couplings`.
* **One-dimensional `p`-Wasserstein and Vallender `L¹` CDF identities**:
  `PaperLib.Probability.Quantile.integrableOn_abs_quantile_sub_rpow`,
  `PaperLib.Probability.Quantile.oneDimWassersteinP_toReal_rpow_eq_integral`,
  `PaperLib.Probability.Quantile.oneDimWassersteinP_map_mul_pos`,
  `PaperLib.Probability.Quantile.integrable_abs_cdf_sub_of_hasFiniteMoment`,
  `PaperLib.Probability.Quantile.oneDimWassersteinOne_toReal_eq_integral_abs_cdf_sub`, and
  `PaperLib.Probability.Quantile.oneDimWassersteinOne_toReal_eq_mean_sub_of_stochasticDominance`.
* **Dirac collapse and strict coupling separation**:
  `PaperLib.Probability.Quantile.quantileCoupling_dirac_eq_countermonotonicCoupling`,
  `PaperLib.Probability.Quantile.exists_strict_coupling_product_gap`, and
  `PaperLib.Probability.Quantile.exists_supermodular_coupling_gap`.

## References

* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021, Ch. 4,
  ISBN 978-3-030-61870-4, `doi:10.1007/978-3-030-61871-1`.
* V. I. Bogachev, *Measure Theory. Vol. I, II*, Springer-Verlag, Berlin, 2007,
  Vol. I, Ch. 2–3; Vol. II, Ch. 8, ISBN 978-3-540-34513-8, `doi:10.1007/978-3-540-34514-5`.
* F. Santambrogio, *Optimal Transport for Applied Mathematicians: Calculus of Variations, PDEs,
  and Modeling*, Birkhäuser, Cham, 2015, Ch. 2, ISBN 978-3-319-20827-5,
  `doi:10.1007/978-3-319-20828-2`.
* C. Villani, *Optimal Transport: Old and New*, Springer-Verlag, Berlin-Heidelberg, 2009,
  Ch. 5–6, ISBN 978-3-540-71049-3, `doi:10.1007/978-3-540-71050-9`.

## Tags

quantile function, countermonotonic coupling, Fréchet–Hoeffding bounds, Wasserstein distance,
Skorokhod representation
-/

open scoped ENNReal MeasureTheory ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set

namespace PaperLib.Probability.Quantile

public section

/-! ### Section 1: Quantile Extensions and Skorokhod Change of Variables -/

/-- Whenever `0 < cdf μ x`, the generalized inverse quantile satisfies
`μ.quantile (cdf μ x) ≤ x`. -/
theorem quantile_cdf_le (μ : Measure ℝ) {x : ℝ}
    (h0 : 0 < cdf μ x) : μ.quantile (cdf μ x) ≤ x := by
  rw [μ.quantile_def]
  exact csInf_le (μ.bddBelow_setOf_le_cdf h0) (show cdf μ x ≤ cdf μ x from le_rfl)

/-- General Skorokhod representation on an arbitrary probability space: if `U : Ω → ℝ` has
distribution `Uniform(0, 1)`, then `μ.quantile ∘ U` has distribution `μ`. -/
theorem skorokhodQuantile_comp_pushforward_eq_law {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Ω → ℝ} (hU : AEMeasurable U P)
    (hlaw : P.map U = volume.restrict (Set.Ioo (0 : ℝ) 1))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] : P.map (μ.quantile ∘ U) = μ := by
  rw [← AEMeasurable.map_map_of_aemeasurable μ.measurable_quantile.aemeasurable hU,
    hlaw, μ.map_quantile_volume_Ioo]

/-- Integrability transfer along the Skorokhod quantile representation. -/
theorem integrableOn_quantile_comp_iff (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (hf : AEStronglyMeasurable f μ) :
    IntegrableOn (f ∘ μ.quantile) (Set.Ioo (0 : ℝ) 1) ↔ Integrable f μ := by
  have hf' : AEStronglyMeasurable f
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).map μ.quantile) := by
    rwa [μ.map_quantile_volume_Ioo]
  have h := integrable_map_measure hf' μ.measurable_quantile.aemeasurable
  rw [μ.map_quantile_volume_Ioo] at h; exact h.symm

/-- Bochner change of variables along the Skorokhod quantile representation. -/
theorem integral_quantile_eq_integral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : AEStronglyMeasurable f μ) :
    ∫ u in Set.Ioo (0 : ℝ) 1, f (μ.quantile u) = ∫ x, f x ∂μ := by
  have h := integral_map μ.measurable_quantile.aemeasurable
    (by rwa [μ.map_quantile_volume_Ioo] :
      AEStronglyMeasurable f ((volume.restrict (Set.Ioo (0 : ℝ) 1)).map μ.quantile))
  simpa [μ.map_quantile_volume_Ioo] using h.symm

/-- Lebesgue integral change of variables along the Skorokhod quantile representation. -/
theorem lintegral_quantile_eq_lintegral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ∫⁻ u in Set.Ioo (0 : ℝ) 1, f (μ.quantile u) = ∫⁻ x, f x ∂μ := by
  have h := lintegral_map'
    (by rwa [μ.map_quantile_volume_Ioo] :
      AEMeasurable f ((volume.restrict (Set.Ioo (0 : ℝ) 1)).map μ.quantile))
    μ.measurable_quantile.aemeasurable
  simpa [μ.map_quantile_volume_Ioo] using h.symm

/-! ### Section 2: Countermonotonic Coupling and Fréchet–Hoeffding Bounds -/

/-- The **countermonotonic coupling** of `μ` and `ν`, defined as the law of
`(μ.quantile U, ν.quantile (1 - U))` for `U ~ Uniform(0, 1)`. -/
noncomputable def countermonotonicCoupling (μ ν : Measure ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Ioo (0 : ℝ) 1)).map fun u ↦ (μ.quantile u, ν.quantile (1 - u))

/-- The countermonotonic coupling is the pushforward of the uniform law along the antithetic pair
of quantile functions. The definition's body is not exposed, so downstream modules should rewrite
with this lemma. -/
theorem countermonotonicCoupling_def (μ ν : Measure ℝ) :
    countermonotonicCoupling μ ν =
      (volume.restrict (Set.Ioo (0 : ℝ) 1)).map
        fun u ↦ (μ.quantile u, ν.quantile (1 - u)) := by rfl

private lemma isProbabilityMeasure_volume_Ioo :
    IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]⟩

private lemma measurePreserving_one_sub_Ioo :
    MeasurePreserving (fun u : ℝ ↦ 1 - u)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have hpre : (fun u : ℝ ↦ 1 - u) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext u
    simp only [Set.mem_preimage, Set.mem_Ioo]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linarith [h1], by linarith [h0]⟩,
      fun ⟨h0, h1⟩ ↦ ⟨sub_pos.mpr h1, sub_lt_self 1 h0⟩⟩
  simpa [hpre] using
    (Measure.measurePreserving_sub_left volume (1 : ℝ)).restrict_preimage_emb
      (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding (Set.Ioo (0 : ℝ) 1)

private lemma measurable_countermonotonicPair (μ ν : Measure ℝ) :
    Measurable fun u : ℝ ↦ (μ.quantile u, ν.quantile (1 - u)) :=
  μ.measurable_quantile.prodMk (ν.measurable_quantile.comp (measurable_const.sub measurable_id))

/-- `PaperLib.Probability.Quantile.countermonotonicCoupling μ ν` is always a probability
measure. -/
instance isProbabilityMeasure_countermonotonicCoupling (μ ν : Measure ℝ) :
    IsProbabilityMeasure (countermonotonicCoupling μ ν) := by
  have := isProbabilityMeasure_volume_Ioo
  rw [countermonotonicCoupling_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_countermonotonicPair μ ν).aemeasurable).mpr inferInstance

/-- `PaperLib.Probability.Quantile.countermonotonicCoupling μ ν` is a genuine coupling of `μ`
and `ν`. -/
theorem isCoupling_countermonotonicCoupling (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.IsCoupling (countermonotonicCoupling μ ν) μ ν := by
  refine ⟨?_, ?_⟩
  · rw [Measure.fst, countermonotonicCoupling_def,
      Measure.map_map measurable_fst (measurable_countermonotonicPair μ ν)]
    exact μ.map_quantile_volume_Ioo
  · have hsub : Measurable (fun u : ℝ ↦ 1 - u) := measurable_const.sub measurable_id
    rw [Measure.snd, countermonotonicCoupling_def,
      Measure.map_map measurable_snd (measurable_countermonotonicPair μ ν)]
    change ((volume.restrict (Set.Ioo (0 : ℝ) 1)).map (ν.quantile ∘ fun u : ℝ ↦ 1 - u)) = ν
    rw [← Measure.map_map ν.measurable_quantile hsub,
      measurePreserving_one_sub_Ioo.map_eq, ν.map_quantile_volume_Ioo]

/-- Exchanging the coordinates of the countermonotonic coupling of `μ` and `ν` yields the
countermonotonic coupling of `ν` and `μ`. -/
@[simp]
theorem map_swap_countermonotonicCoupling (μ ν : Measure ℝ) :
    (countermonotonicCoupling μ ν).map Prod.swap = countermonotonicCoupling ν μ := by
  have hsub : Measurable (fun u : ℝ ↦ 1 - u) := measurable_const.sub measurable_id
  have hcomp : Prod.swap ∘ (fun u ↦ (μ.quantile u, ν.quantile (1 - u))) =
      (fun v : ℝ ↦ (ν.quantile v, μ.quantile (1 - v))) ∘ (fun u : ℝ ↦ 1 - u) := by
    ext u <;> simp [sub_sub_cancel]
  rw [countermonotonicCoupling_def, countermonotonicCoupling_def,
    Measure.map_map measurable_swap (measurable_countermonotonicPair μ ν), hcomp,
    ← Measure.map_map (measurable_countermonotonicPair ν μ) hsub,
    measurePreserving_one_sub_Ioo.map_eq]

private lemma isProbabilityMeasure_of_isCoupling {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] (hπ : TauCeti.IsCoupling π μ ν) : IsProbabilityMeasure π := by
  refine ⟨?_⟩
  have h1 : π Set.univ = π.fst Set.univ := by
    rw [Measure.fst, Measure.map_apply measurable_fst MeasurableSet.univ]; simp
  rw [h1, hπ.fst_eq, measure_univ]

private lemma measureReal_preimage_fst_Iic (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    (x : ℝ) : π.real (Prod.fst ⁻¹' Set.Iic x) = cdf π.fst x := by
  rw [ProbabilityTheory.cdf_eq_real, Measure.fst, Measure.real, Measure.real,
    Measure.map_apply measurable_fst measurableSet_Iic]

private lemma measureReal_preimage_snd_Iic (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    (y : ℝ) : π.real (Prod.snd ⁻¹' Set.Iic y) = cdf π.snd y := by
  rw [ProbabilityTheory.cdf_eq_real, Measure.snd, Measure.real, Measure.real,
    Measure.map_apply measurable_snd measurableSet_Iic]

/-- **Fréchet–Hoeffding coupling bounds**: for every coupling `π` of probability measures `μ`
and `ν`, the bivariate CDF satisfies
`max (cdf μ x + cdf ν y - 1) 0 ≤ π.real (Iic x ×ˢ Iic y) ≤ min (cdf μ x) (cdf ν y)`. -/
theorem frechetHoeffding_bounds {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] (hπ : TauCeti.IsCoupling π μ ν) (x y : ℝ) :
    max (cdf μ x + cdf ν y - 1) 0 ≤ π.real (Set.Iic x ×ˢ Set.Iic y) ∧
      π.real (Set.Iic x ×ˢ Set.Iic y) ≤ min (cdf μ x) (cdf ν y) := by
  have : IsProbabilityMeasure π := isProbabilityMeasure_of_isCoupling hπ
  let A : Set (ℝ × ℝ) := Prod.fst ⁻¹' Set.Iic x
  let B : Set (ℝ × ℝ) := Prod.snd ⁻¹' Set.Iic y
  have hB_meas : MeasurableSet B := measurableSet_Iic.preimage measurable_snd
  have hA : π.real A = cdf μ x := by rw [measureReal_preimage_fst_Iic, hπ.fst_eq]
  have hB : π.real B = cdf ν y := by rw [measureReal_preimage_snd_Iic, hπ.snd_eq]
  change max _ 0 ≤ π.real (A ∩ B) ∧ π.real (A ∩ B) ≤ _
  refine ⟨max_le ?_ measureReal_nonneg,
    le_min (hA ▸ measureReal_mono Set.inter_subset_left)
      (hB ▸ measureReal_mono Set.inter_subset_right)⟩
  have hadd := measureReal_union_add_inter (μ := π) (s := A) hB_meas
  have huniv : π.real (A ∪ B) ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  linarith

private lemma quantileCoupling_measureReal_Iic_prod (μ ν : Measure ℝ) (x y : ℝ) :
    (μ.quantileCoupling ν).real (Set.Iic x ×ˢ Set.Iic y) = min (cdf μ x) (cdf ν y) := by
  have hmeas : Measurable fun u : ℝ ↦ (μ.quantile u, ν.quantile u) :=
    μ.measurable_quantile.prodMk ν.measurable_quantile
  rw [Measure.quantileCoupling_def, Measure.real,
    Measure.map_apply hmeas (measurableSet_Iic.prod measurableSet_Iic),
    Measure.restrict_apply (hmeas (measurableSet_Iic.prod measurableSet_Iic))]
  set m : ℝ := min (cdf μ x) (cdf ν y)
  have hset : (fun u ↦ (μ.quantile u, ν.quantile u)) ⁻¹'
      (Set.Iic x ×ˢ Set.Iic y) ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioc (0 : ℝ) m \ {1} := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_Iic, Set.mem_Ioo,
      Set.mem_sdiff, Set.mem_Ioc, Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨hx, hy⟩, h0, h1⟩ ↦ ⟨⟨h0, le_min ((μ.quantile_le_iff h0 h1).mp hx)
      ((ν.quantile_le_iff h0 h1).mp hy)⟩, h1.ne⟩, fun ⟨⟨h0, hum⟩, hu1⟩ ↦ ?_⟩
    have h1 : u < 1 := lt_of_le_of_ne (hum.trans (min_le_of_left_le (cdf_le_one μ x))) hu1
    exact ⟨⟨(μ.quantile_le_iff h0 h1).mpr (hum.trans (min_le_left _ _)),
      (ν.quantile_le_iff h0 h1).mpr (hum.trans (min_le_right _ _))⟩, h0, h1⟩
  rw [hset, measure_sdiff_null (by simp : volume ({1} : Set ℝ) = 0), Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal (le_min (cdf_nonneg μ x) (cdf_nonneg ν y))]

/-- The countermonotonic coupling attains the lower Fréchet–Hoeffding bound identically for all
`x, y ∈ ℝ` (including when `μ` or `ν` has atoms). -/
theorem countermonotonicCoupling_measureReal_Iic_prod (μ ν : Measure ℝ) (x y : ℝ) :
    (countermonotonicCoupling μ ν).real (Set.Iic x ×ˢ Set.Iic y) =
      max (cdf μ x + cdf ν y - 1) 0 := by
  have hmeas := measurable_countermonotonicPair μ ν
  rw [countermonotonicCoupling_def, Measure.real,
    Measure.map_apply hmeas (measurableSet_Iic.prod measurableSet_Iic),
    Measure.restrict_apply (hmeas (measurableSet_Iic.prod measurableSet_Iic))]
  have hset : (fun u ↦ (μ.quantile u, ν.quantile (1 - u))) ⁻¹'
      (Set.Iic x ×ˢ Set.Iic y) ∩ Set.Ioo (0 : ℝ) 1 =
      Set.Icc (1 - cdf ν y) (cdf μ x) \ ({0} ∪ {1}) := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_Iic, Set.mem_Ioo,
      Set.mem_sdiff, Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff, not_or]
    refine ⟨fun ⟨⟨hx, hy⟩, h0, h1⟩ ↦
      ⟨⟨by linarith [(ν.quantile_le_iff (by linarith) (by linarith)).mp hy],
        (μ.quantile_le_iff h0 h1).mp hx⟩, h0.ne', h1.ne⟩,
      fun ⟨⟨hlo, hhi⟩, hu0, hu1⟩ ↦ ?_⟩
    have h0 : 0 < u := lt_of_le_of_ne (by linarith [cdf_le_one ν y]) (Ne.symm hu0)
    have h1 : u < 1 := lt_of_le_of_ne (hhi.trans (cdf_le_one μ x)) hu1
    exact ⟨⟨(μ.quantile_le_iff h0 h1).mpr hhi,
      (ν.quantile_le_iff (sub_pos.mpr h1) (sub_lt_self 1 h0)).mpr (sub_le_comm.mp hlo)⟩, h0, h1⟩
  have hnull : volume (({0} : Set ℝ) ∪ {1}) = 0 := by
    rw [measure_union_null_iff]; exact ⟨by simp, by simp⟩
  rw [hset, measure_sdiff_null hnull, Real.volume_Icc,
    show cdf μ x - (1 - cdf ν y) = cdf μ x + cdf ν y - 1 by ring, ENNReal.toReal_ofReal']

/-- Exact Fréchet–Hoeffding attainment: `μ.quantileCoupling ν` attains the upper bound
`min (cdf μ x) (cdf ν y)` and `PaperLib.Probability.Quantile.countermonotonicCoupling μ ν`
attains the lower bound `max (cdf μ x + cdf ν y - 1) 0` for all `x, y ∈ ℝ`. -/
theorem frechetHoeffding_attainment (μ ν : Measure ℝ) (x y : ℝ) :
    (μ.quantileCoupling ν).real (Set.Iic x ×ˢ Set.Iic y) = min (cdf μ x) (cdf ν y) ∧
      (countermonotonicCoupling μ ν).real (Set.Iic x ×ˢ Set.Iic y) =
        max (cdf μ x + cdf ν y - 1) 0 :=
  ⟨quantileCoupling_measureReal_Iic_prod μ ν x y,
    countermonotonicCoupling_measureReal_Iic_prod μ ν x y⟩

/-! ### Section 3: Compact-Rectangle Concordance, Supermodular and Quadratic Optimality -/

private lemma ae_mem_Icc_prod_of_isCoupling {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    {a b c d : ℝ} (hπ : TauCeti.IsCoupling π μ ν)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) (hν : ∀ᵐ y ∂ν, y ∈ Set.Icc c d) :
    ∀ᵐ p ∂π, p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc c d := by
  have hμ' : ∀ᵐ x ∂π.fst, x ∈ Set.Icc a b := by rwa [hπ.fst_eq]
  have hν' : ∀ᵐ y ∂π.snd, y ∈ Set.Icc c d := by rwa [hπ.snd_eq]
  exact ((ae_map_iff measurable_fst.aemeasurable measurableSet_Icc).mp hμ').and
    ((ae_map_iff measurable_snd.aemeasurable measurableSet_Icc).mp hν')

private lemma continuous_uncurry_integrable_of_ae_mem_Icc {π : Measure (ℝ × ℝ)}
    [IsFiniteMeasure π] {a b c d : ℝ}
    (hsupp : ∀ᵐ p ∂π, p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc c d)
    {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Integrable (Function.uncurry f) π := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.mono' (integrable_const C) hf.aestronglyMeasurable
    (hsupp.mono fun p hp ↦ hC p ⟨hp.1, hp.2⟩)

private lemma survival_eq_of_isProbabilityMeasure (π : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] (x y : ℝ) :
    π.real (Set.Ioi x ×ˢ Set.Ioi y) =
      1 - cdf π.fst x - cdf π.snd y + π.real (Set.Iic x ×ˢ Set.Iic y) := by
  let A : Set (ℝ × ℝ) := Prod.fst ⁻¹' Set.Iic x
  let B : Set (ℝ × ℝ) := Prod.snd ⁻¹' Set.Iic y
  have hA_meas : MeasurableSet A := measurableSet_Iic.preimage measurable_fst
  have hB_meas : MeasurableSet B := measurableSet_Iic.preimage measurable_snd
  have hcompl : Set.Ioi x ×ˢ Set.Ioi y = (A ∪ B)ᶜ := by ext ⟨u, v⟩; simp [A, B, not_le]
  have hadd := measureReal_union_add_inter (μ := π) (s := A) hB_meas
  rw [hcompl, probReal_compl_eq_one_sub (hA_meas.union hB_meas)]
  have hAB : A ∩ B = Set.Iic x ×ˢ Set.Iic y := rfl
  rw [measureReal_preimage_fst_Iic, measureReal_preimage_snd_Iic, hAB] at hadd; linarith

private noncomputable def gridPt (a b : ℝ) (n i : ℕ) : ℝ :=
  a + (i : ℝ) * ((b - a) / (n : ℝ))

private noncomputable def stepApprox (a b c d : ℝ) (f : ℝ → ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  f a c
    + ∑ i ∈ Finset.range n, (f (gridPt a b n (i + 1)) c - f (gridPt a b n i) c) *
        (Prod.fst ⁻¹' Set.Ioi (gridPt a b n i)).indicator (1 : ℝ × ℝ → ℝ) p
    + ∑ j ∈ Finset.range n, (f a (gridPt c d n (j + 1)) - f a (gridPt c d n j)) *
        (Prod.snd ⁻¹' Set.Ioi (gridPt c d n j)).indicator (1 : ℝ × ℝ → ℝ) p
    + ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        (f (gridPt a b n (i + 1)) (gridPt c d n (j + 1)) - f (gridPt a b n (i + 1)) (gridPt c d n j)
          - f (gridPt a b n i) (gridPt c d n (j + 1)) + f (gridPt a b n i) (gridPt c d n j))
        * (Set.Ioi (gridPt a b n i) ×ˢ Set.Ioi (gridPt c d n j)).indicator (1 : ℝ × ℝ → ℝ) p

private lemma integrable_finsetSum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧ (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hih := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    exact ⟨(hf a (Finset.mem_insert_self a s)).add hih.1,
      by rw [integral_add (hf a (Finset.mem_insert_self a s)) hih.1, hih.2]⟩

private lemma exists_gridIdx {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ∃ k ≤ n, |gridPt a b n k - x| ≤ (b - a) / n ∧
      ∀ i < n, gridPt a b n i < x ↔ i < k := by
  classical
  have hba : 0 < b - a := sub_pos.mpr hab; have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmono {i j : ℕ} (hij : i ≤ j) : gridPt a b n i ≤ gridPt a b n j :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (div_nonneg hba.le hn'.le))
  have h0 : gridPt a b n 0 = a := by simp [gridPt]
  have htop : gridPt a b n n = b := by simp only [gridPt]; field_simp; ring
  have hstep (i : ℕ) : gridPt a b n (i + 1) - gridPt a b n i = (b - a) / n := by
    simp only [gridPt, Nat.cast_add, Nat.cast_one]; ring
  -- Step 1: handle the left endpoint `x = a` directly at index `k = 0`.
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · refine ⟨0, Nat.zero_le n, by rw [h0, sub_self, abs_zero]; exact div_nonneg hba.le hn'.le,
      fun i _ ↦ ?_⟩
    simp only [Nat.not_lt_zero, iff_false, not_lt]; linarith [h0, hmono (Nat.zero_le i)]
  · -- Step 2: for `a < x`, let `m` be the largest grid index below `x` and set `k = m + 1`.
    let S : Finset ℕ := (Finset.range n).filter fun i ↦ gridPt a b n i < x
    have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, h0.symm ▸ hax⟩⟩
    let m : ℕ := S.max' hS
    have hm_mem : m ∈ S := Finset.max'_mem S hS
    have hm_lt : m < n := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
    have hxm : gridPt a b n m < x := (Finset.mem_filter.mp hm_mem).2
    have hx_le : x ≤ gridPt a b n (m + 1) := by
      rcases eq_or_lt_of_le (Nat.add_one_le_iff.mpr hm_lt) with hm1 | hm1
      · rw [hm1, htop]; exact hx.2
      · by_contra hgt; push Not at hgt
        exact Nat.not_succ_le_self m (Finset.le_max' S (m + 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm1, hgt⟩))
    refine ⟨m + 1, Nat.succ_le_of_lt hm_lt,
      by rw [abs_of_nonneg (sub_nonneg.mpr hx_le)]; linarith [hstep m], fun i hi ↦ ?_⟩
    exact ⟨fun hxi ↦ Nat.lt_succ_of_le (Finset.le_max' S i
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hxi⟩)),
      fun hik ↦ (hmono (Nat.lt_succ_iff.mp hik)).trans_lt hxm⟩

private lemma telescope_indicator {a b : ℝ} {n k : ℕ} (hk : k ≤ n) (u : ℕ → ℝ) {x : ℝ}
    (hidx : ∀ i < n, gridPt a b n i < x ↔ i < k) :
    u 0 + ∑ i ∈ Finset.range n,
      (u (i + 1) - u i) * (Set.Ioi (gridPt a b n i)).indicator (1 : ℝ → ℝ) x = u k := by
  rw [(Finset.union_sdiff_of_subset (Finset.range_mono hk)).symm,
    Finset.sum_union Finset.disjoint_sdiff]
  have htail : ∑ i ∈ Finset.range n \ Finset.range k,
      (u (i + 1) - u i) * (Set.Ioi (gridPt a b n i)).indicator (1 : ℝ → ℝ) x = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi
      have hnot : ¬gridPt a b n i < x := by rw [hidx i hi.1]; exact hi.2
      simp [hnot]
  have hhead : ∑ i ∈ Finset.range k,
      (u (i + 1) - u i) * (Set.Ioi (gridPt a b n i)).indicator (1 : ℝ → ℝ) x =
      ∑ i ∈ Finset.range k, (u (i + 1) - u i) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hik := Finset.mem_range.mp hi; simp [(hidx i (hik.trans_le hk)).mpr hik]
  rw [htail, add_zero, hhead, Finset.sum_range_sub u k]; ring

private lemma exists_stepApprox {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∀ p : ℝ × ℝ, p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc c d →
      |stepApprox a b c d f n p - f p.1 p.2| ≤ ε := by
  -- Step 1: pick a mesh `n` finer than the uniform-continuity modulus `δ` on `[a, b] × [c, d]`.
  have huc : UniformContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.Icc c d) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hfc.continuousOn
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (max (b - a) (d - c) / δ)
  let n : ℕ := m + 1; have hn : 0 < n := Nat.succ_pos m
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hstep {w : ℝ} (hw : w ≤ max (b - a) (d - c)) : w / n < δ := (div_lt_iff₀ hn').mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ hδ).mp ((div_le_div_of_nonneg_right hw hδ.le).trans_lt
      (hm.trans (by exact_mod_cast Nat.lt_succ_self m))))
  refine ⟨n, hn, fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_⟩
  -- Step 2: locate `(x, y)` inside cell `(k, l)` and collapse `stepApprox` by two-way telescoping.
  obtain ⟨k, hkn, hkx, hidx_x⟩ := exists_gridIdx hab hn hx
  obtain ⟨l, hln, hly, hidx_y⟩ := exists_gridIdx hcd hn hy
  have hval : stepApprox a b c d f n (x, y) = f (gridPt a b n k) (gridPt c d n l) := by
    let A : ℕ → ℝ := fun i ↦ f (gridPt a b n i) c + ∑ j ∈ Finset.range n,
      (f (gridPt a b n i) (gridPt c d n (j + 1)) - f (gridPt a b n i) (gridPt c d n j)) *
        (Set.Ioi (gridPt c d n j)).indicator (1 : ℝ → ℝ) y
    have hpx (i : ℕ) : (Prod.fst ⁻¹' Set.Ioi (gridPt a b n i)).indicator (1 : ℝ × ℝ → ℝ) (x, y) =
        (Set.Ioi (gridPt a b n i)).indicator (1 : ℝ → ℝ) x := by
      by_cases h1 : gridPt a b n i < x <;> simp [h1]
    have hpy (j : ℕ) : (Prod.snd ⁻¹' Set.Ioi (gridPt c d n j)).indicator (1 : ℝ × ℝ → ℝ) (x, y) =
        (Set.Ioi (gridPt c d n j)).indicator (1 : ℝ → ℝ) y := by
      by_cases h2 : gridPt c d n j < y <;> simp [h2]
    have hpxy (i j : ℕ) :
        (Set.Ioi (gridPt a b n i) ×ˢ Set.Ioi (gridPt c d n j)).indicator (1 : ℝ × ℝ → ℝ) (x, y) =
          (Set.Ioi (gridPt a b n i)).indicator (1 : ℝ → ℝ) x *
            (Set.Ioi (gridPt c d n j)).indicator (1 : ℝ → ℝ) y := by
      by_cases h1 : gridPt a b n i < x <;> by_cases h2 : gridPt c d n j < y <;> simp [h1, h2]
    have hrew : stepApprox a b c d f n (x, y) = A 0 + ∑ i ∈ Finset.range n,
        (A (i + 1) - A i) * (Set.Ioi (gridPt a b n i)).indicator (1 : ℝ → ℝ) x := by
      have hdiff (i : ℕ) : (A (i + 1) - A i) * (Set.Ioi (gridPt a b n i)).indicator (1 : ℝ → ℝ) x =
          (f (gridPt a b n (i + 1)) c - f (gridPt a b n i) c) *
            (Set.Ioi (gridPt a b n i)).indicator (1 : ℝ → ℝ) x +
          ∑ j ∈ Finset.range n,
            (f (gridPt a b n (i + 1)) (gridPt c d n (j + 1))
              - f (gridPt a b n (i + 1)) (gridPt c d n j)
              - f (gridPt a b n i) (gridPt c d n (j + 1)) + f (gridPt a b n i) (gridPt c d n j))
            * (Set.Ioi (gridPt a b n i) ×ˢ Set.Ioi (gridPt c d n j)).indicator
                (1 : ℝ × ℝ → ℝ) (x, y) := by
        dsimp only [A]; rw [add_sub_add_comm, ← Finset.sum_sub_distrib, add_mul, Finset.sum_mul]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [hpxy i j]; ring
      simp_rw [hdiff]; rw [Finset.sum_add_distrib]
      have h0 : gridPt a b n 0 = a := by simp [gridPt]
      simp only [A, h0, stepApprox, hpx, hpy]; ring
    have hA : A k = f (gridPt a b n k) (gridPt c d n l) := by
      have h0 : gridPt c d n 0 = c := by simp [gridPt]
      simpa only [A, h0] using
        telescope_indicator hln (fun j ↦ f (gridPt a b n k) (gridPt c d n j)) hidx_y
    rw [hrew, telescope_indicator hkn A hidx_x, hA]
  -- Step 3: apply uniform continuity between `(gridPt a b n k, gridPt c d n l)` and `(x, y)`.
  have hpt {u v : ℝ} (huv : u < v) {j : ℕ} (hj : j ≤ n) : gridPt u v n j ∈ Set.Icc u v := by
    have hvu : 0 < v - u := sub_pos.mpr huv
    refine ⟨by simp only [gridPt]
               linarith [mul_nonneg (Nat.cast_nonneg j) (div_nonneg hvu.le hn'.le)], ?_⟩
    calc gridPt u v n j ≤ u + (n : ℝ) * ((v - u) / n) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj)
            (div_nonneg hvu.le hn'.le))
      _ = v := by field_simp; ring
  have hd : dist (gridPt a b n k, gridPt c d n l) (x, y) < δ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (hkx.trans_lt (hstep (le_max_left _ _))) (hly.trans_lt (hstep (le_max_right _ _)))
  rw [hval]; simpa [Real.dist_eq] using (hδ_spec _ ⟨hpt hab hkn, hpt hcd hln⟩ _ ⟨hx, hy⟩ hd).le

private lemma integral_stepApprox_le {π₁ π₂ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (hfst : π₁.fst = π₂.fst) (hsnd : π₁.snd = π₂.snd)
    (hcdf : ∀ x y, π₁.real (Set.Iic x ×ˢ Set.Iic y) ≤ π₂.real (Set.Iic x ×ˢ Set.Iic y))
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) {f : ℝ → ℝ → ℝ}
    (hfsm : ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → f x₁ y₂ + f x₂ y₁ ≤ f x₁ y₁ + f x₂ y₂)
    {n : ℕ} (hn : 0 < n) :
    Integrable (stepApprox a b c d f n) π₁ ∧ Integrable (stepApprox a b c d f n) π₂ ∧
    (∫ p, stepApprox a b c d f n p ∂π₁) ≤ ∫ p, stepApprox a b c d f n p ∂π₂ := by
  -- Step 1: decompose `stepApprox` into constant, 1D-marginal, and 2D-quadrant terms and integrate.
  let S₁ : ℝ × ℝ → ℝ := fun p ↦ ∑ i ∈ Finset.range n,
    (f (gridPt a b n (i + 1)) c - f (gridPt a b n i) c) *
      (Prod.fst ⁻¹' Set.Ioi (gridPt a b n i)).indicator (1 : ℝ × ℝ → ℝ) p
  let S₂ : ℝ × ℝ → ℝ := fun p ↦ ∑ j ∈ Finset.range n,
    (f a (gridPt c d n (j + 1)) - f a (gridPt c d n j)) *
      (Prod.snd ⁻¹' Set.Ioi (gridPt c d n j)).indicator (1 : ℝ × ℝ → ℝ) p
  let Δ (i j : ℕ) : ℝ :=
    f (gridPt a b n (i + 1)) (gridPt c d n (j + 1)) - f (gridPt a b n (i + 1)) (gridPt c d n j)
      - f (gridPt a b n i) (gridPt c d n (j + 1)) + f (gridPt a b n i) (gridPt c d n j)
  let S₃ : ℝ × ℝ → ℝ := fun p ↦ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
    Δ i j * (Set.Ioi (gridPt a b n i) ×ˢ Set.Ioi (gridPt c d n j)).indicator (1 : ℝ × ℝ → ℝ) p
  have hS₁ (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π] := integrable_finsetSum_real (μ := π)
    (Finset.range n) (f := fun i p ↦ (f (gridPt a b n (i + 1)) c - f (gridPt a b n i) c) *
      (Prod.fst ⁻¹' Set.Ioi (gridPt a b n i)).indicator (1 : ℝ × ℝ → ℝ) p) fun i _ ↦
      ((integrable_const 1).indicator (measurableSet_Ioi.preimage measurable_fst)).const_mul _
  have hS₂ (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π] := integrable_finsetSum_real (μ := π)
    (Finset.range n) (f := fun j p ↦ (f a (gridPt c d n (j + 1)) - f a (gridPt c d n j)) *
      (Prod.snd ⁻¹' Set.Ioi (gridPt c d n j)).indicator (1 : ℝ × ℝ → ℝ) p) fun j _ ↦
      ((integrable_const 1).indicator (measurableSet_Ioi.preimage measurable_snd)).const_mul _
  have hS₃ (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π] := integrable_finsetSum_real (μ := π)
    (Finset.range n) (f := fun i p ↦ ∑ j ∈ Finset.range n,
      Δ i j * (Set.Ioi (gridPt a b n i) ×ˢ Set.Ioi (gridPt c d n j)).indicator (1 : ℝ × ℝ → ℝ) p)
    fun i _ ↦ (integrable_finsetSum_real (μ := π) (Finset.range n) fun j _ ↦
      ((integrable_const 1).indicator (measurableSet_Ioi.prod measurableSet_Ioi)).const_mul _).1
  have hbi_int (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π] : Integrable (stepApprox a b c d f n) π :=
    (((integrable_const _).add (hS₁ π).1).add (hS₂ π).1).add (hS₃ π).1
  refine ⟨hbi_int π₁, hbi_int π₂, ?_⟩
  have hexp (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π] : (∫ p, stepApprox a b c d f n p ∂π) =
      f a c + (∫ p, S₁ p ∂π) + (∫ p, S₂ p ∂π) + ∫ p, S₃ p ∂π := by
    have h12 : Integrable (fun p : ℝ × ℝ ↦ f a c + S₁ p) π := (integrable_const _).add (hS₁ π).1
    have h123 : Integrable (fun p : ℝ × ℝ ↦ f a c + S₁ p + S₂ p) π := h12.add (hS₂ π).1
    change (∫ p, (f a c + S₁ p + S₂ p) + S₃ p ∂π) = _
    rw [integral_add h123 (hS₃ π).1, integral_add h12 (hS₂ π).1,
      integral_add (f := fun _ ↦ f a c) (g := S₁) (integrable_const _) (hS₁ π).1,
      integral_const, probReal_univ, one_smul]
  rw [hexp π₁, hexp π₂]
  -- Step 2: cancel the marginal sums `S₁` and `S₂` using `hfst` and `hsnd`.
  have h1_eq : (∫ p, S₁ p ∂π₁) = ∫ p, S₁ p ∂π₂ := by
    have hs (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π] : (∫ p, S₁ p ∂π) = ∑ i ∈ Finset.range n,
        (f (gridPt a b n (i + 1)) c - f (gridPt a b n i) c) *
          π.fst.real (Set.Ioi (gridPt a b n i)) := by
      rw [(hS₁ π).2]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [integral_const_mul, integral_indicator_one (measurableSet_Ioi.preimage measurable_fst),
          Measure.fst, Measure.real, Measure.real,
          Measure.map_apply measurable_fst measurableSet_Ioi]
    rw [hs π₁, hs π₂, hfst]
  have h2_eq : (∫ p, S₂ p ∂π₁) = ∫ p, S₂ p ∂π₂ := by
    have hs (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π] : (∫ p, S₂ p ∂π) = ∑ j ∈ Finset.range n,
        (f a (gridPt c d n (j + 1)) - f a (gridPt c d n j)) *
          π.snd.real (Set.Ioi (gridPt c d n j)) := by
      rw [(hS₂ π).2]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [integral_const_mul, integral_indicator_one (measurableSet_Ioi.preimage measurable_snd),
          Measure.snd, Measure.real, Measure.real,
          Measure.map_apply measurable_snd measurableSet_Ioi]
    rw [hs π₁, hs π₂, hsnd]
  -- Step 3: compare the quadrant sum `S₃` termwise via supermodularity (`0 ≤ Δ i j`) and survival.
  have h3_le : (∫ p, S₃ p ∂π₁) ≤ ∫ p, S₃ p ∂π₂ := by
    have hs (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π] : (∫ p, S₃ p ∂π) =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          Δ i j * π.real (Set.Ioi (gridPt a b n i) ×ˢ Set.Ioi (gridPt c d n j)) := by
      rw [(hS₃ π).2]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(integrable_finsetSum_real (μ := π) (Finset.range n)
        (f := fun j p ↦ Δ i j * (Set.Ioi (gridPt a b n i) ×ˢ Set.Ioi (gridPt c d n j)).indicator
          (1 : ℝ × ℝ → ℝ) p) fun j _ ↦
        ((integrable_const 1).indicator (measurableSet_Ioi.prod measurableSet_Ioi)).const_mul _).2]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [integral_const_mul, integral_indicator_one (measurableSet_Ioi.prod measurableSet_Ioi)]
    rw [hs π₁, hs π₂]; refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hxi : gridPt a b n i ≤ gridPt a b n (i + 1) := by
      simp only [gridPt, Nat.cast_add, Nat.cast_one]; linarith [div_pos (sub_pos.mpr hab) hn']
    have hyj : gridPt c d n j ≤ gridPt c d n (j + 1) := by
      simp only [gridPt, Nat.cast_add, Nat.cast_one]; linarith [div_pos (sub_pos.mpr hcd) hn']
    refine mul_le_mul_of_nonneg_left ?_ (by linarith [hfsm hxi hyj])
    rw [survival_eq_of_isProbabilityMeasure π₁, survival_eq_of_isProbabilityMeasure π₂, hfst, hsnd]
    linarith [hcdf (gridPt a b n i) (gridPt c d n j)]
  linarith

/-- **Concordance-to-supermodular integral comparison on arbitrary compact rectangles**: for
bivariate probability measures with equal marginals supported a.e. in `[a, b] × [c, d]`,
pointwise ordering of bivariate CDFs implies `∫ f(x, y) dπ₁ ≤ ∫ f(x, y) dπ₂` for every
continuous supermodular function `f : ℝ → ℝ → ℝ`. -/
theorem integral_le_of_measureReal_Iic_prod_le {π₁ π₂ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂] {a b c d : ℝ}
    (hsupp₁ : ∀ᵐ p ∂π₁, p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc c d)
    (hsupp₂ : ∀ᵐ p ∂π₂, p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc c d)
    (hfst : π₁.fst = π₂.fst) (hsnd : π₁.snd = π₂.snd)
    (hcdf : ∀ x y : ℝ, π₁.real (Set.Iic x ×ˢ Set.Iic y) ≤ π₂.real (Set.Iic x ×ˢ Set.Iic y))
    {f : ℝ → ℝ → ℝ} (hf_cont : Continuous (Function.uncurry f))
    (hf_sm : ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → f x₁ y₂ + f x₂ y₁ ≤ f x₁ y₁ + f x₂ y₂) :
    ∫ p, f p.1 p.2 ∂π₁ ≤ ∫ p, f p.1 p.2 ∂π₂ := by
  -- Step 1: widen `[a, b] × [c, d]` to a non-degenerate compact box `[a, b'] × [c, d']`.
  set b' : ℝ := max b (a + 1); set d' : ℝ := max d (c + 1)
  have hab' : a < b' := lt_of_lt_of_le (lt_add_one a) (le_max_right _ _)
  have hcd' : c < d' := lt_of_lt_of_le (lt_add_one c) (le_max_right _ _)
  have hs₁' : ∀ᵐ p ∂π₁, p.1 ∈ Set.Icc a b' ∧ p.2 ∈ Set.Icc c d' :=
    hsupp₁.mono fun p hp ↦ ⟨⟨hp.1.1, hp.1.2.trans (le_max_left _ _)⟩,
      ⟨hp.2.1, hp.2.2.trans (le_max_left _ _)⟩⟩
  have hs₂' : ∀ᵐ p ∂π₂, p.1 ∈ Set.Icc a b' ∧ p.2 ∈ Set.Icc c d' :=
    hsupp₂.mono fun p hp ↦ ⟨⟨hp.1.1, hp.1.2.trans (le_max_left _ _)⟩,
      ⟨hp.2.1, hp.2.2.trans (le_max_left _ _)⟩⟩
  have hint₁ : Integrable (fun p : ℝ × ℝ ↦ f p.1 p.2) π₁ :=
    continuous_uncurry_integrable_of_ae_mem_Icc hs₁' hf_cont
  have hint₂ : Integrable (fun p : ℝ × ℝ ↦ f p.1 p.2) π₂ :=
    continuous_uncurry_integrable_of_ae_mem_Icc hs₂' hf_cont
  -- Step 2: approximate within `ε / 2` by `stepApprox` and apply `integral_stepApprox_le`.
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨n, hn, happrox⟩ := exists_stepApprox hab' hcd' hf_cont (half_pos hε)
  obtain ⟨hbi₁, hbi₂, hbi_le⟩ := integral_stepApprox_le hfst hsnd hcdf hab' hcd' hf_sm hn
  have herr₁ : (∫ p, f p.1 p.2 ∂π₁) - (∫ p, stepApprox a b' c d' f n p ∂π₁) ≤ ε / 2 := by
    rw [← integral_sub hint₁ hbi₁]
    exact (integral_mono_ae (hint₁.sub hbi₁) (integrable_const (ε / 2)) (hs₁'.mono fun p hp ↦ by
      change f p.1 p.2 - stepApprox a b' c d' f n p ≤ ε / 2
      linarith [(abs_le.mp (happrox p hp)).1])).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  have herr₂ : (∫ p, stepApprox a b' c d' f n p ∂π₂) - (∫ p, f p.1 p.2 ∂π₂) ≤ ε / 2 := by
    rw [← integral_sub hbi₂ hint₂]
    exact (integral_mono_ae (hbi₂.sub hint₂) (integrable_const (ε / 2))
      (hs₂'.mono fun p hp ↦ (abs_le.mp (happrox p hp)).2)).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  linarith

/-- **Supermodular upper optimality of the comonotonic coupling**: for compactly supported
probability measures `μ, ν` and any continuous supermodular function `f : ℝ → ℝ → ℝ`,
`μ.quantileCoupling ν` maximizes `∫ f(x, y) dπ` over all couplings `π` of `μ` and `ν`. -/
theorem integral_supermodular_le_quantileCoupling
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a b c d : ℝ} (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) (hν : ∀ᵐ y ∂ν, y ∈ Set.Icc c d)
    {f : ℝ → ℝ → ℝ} (hf_cont : Continuous (Function.uncurry f))
    (hf_sm : ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → f x₁ y₂ + f x₂ y₁ ≤ f x₁ y₁ + f x₂ y₂)
    {π : Measure (ℝ × ℝ)} (hπ : TauCeti.IsCoupling π μ ν) :
    ∫ p, f p.1 p.2 ∂π ≤ ∫ p, f p.1 p.2 ∂(μ.quantileCoupling ν) := by
  have : IsProbabilityMeasure π := isProbabilityMeasure_of_isCoupling hπ
  have hcom := μ.isCoupling_quantileCoupling ν
  refine integral_le_of_measureReal_Iic_prod_le
    (ae_mem_Icc_prod_of_isCoupling hπ hμ hν) (ae_mem_Icc_prod_of_isCoupling hcom hμ hν)
    (by rw [hπ.fst_eq, hcom.fst_eq]) (by rw [hπ.snd_eq, hcom.snd_eq]) (fun x y ↦ ?_)
    hf_cont hf_sm
  rw [quantileCoupling_measureReal_Iic_prod]; exact (frechetHoeffding_bounds hπ x y).2

/-- **Supermodular lower optimality of the countermonotonic coupling**: for compactly supported
probability measures `μ, ν` and any continuous supermodular function `f : ℝ → ℝ → ℝ`,
`PaperLib.Probability.Quantile.countermonotonicCoupling μ ν` minimizes `∫ f(x, y) dπ` over all
couplings `π` of `μ` and `ν`. -/
theorem integral_countermonotonicCoupling_le_supermodular
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a b c d : ℝ} (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) (hν : ∀ᵐ y ∂ν, y ∈ Set.Icc c d)
    {f : ℝ → ℝ → ℝ} (hf_cont : Continuous (Function.uncurry f))
    (hf_sm : ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → f x₁ y₂ + f x₂ y₁ ≤ f x₁ y₁ + f x₂ y₂)
    {π : Measure (ℝ × ℝ)} (hπ : TauCeti.IsCoupling π μ ν) :
    ∫ p, f p.1 p.2 ∂(countermonotonicCoupling μ ν) ≤ ∫ p, f p.1 p.2 ∂π := by
  have : IsProbabilityMeasure π := isProbabilityMeasure_of_isCoupling hπ
  have hcnt := isCoupling_countermonotonicCoupling μ ν
  refine integral_le_of_measureReal_Iic_prod_le
    (ae_mem_Icc_prod_of_isCoupling hcnt hμ hν) (ae_mem_Icc_prod_of_isCoupling hπ hμ hν)
    (by rw [hcnt.fst_eq, hπ.fst_eq]) (by rw [hcnt.snd_eq, hπ.snd_eq]) (fun x y ↦ ?_)
    hf_cont hf_sm
  rw [countermonotonicCoupling_measureReal_Iic_prod]; exact (frechetHoeffding_bounds hπ x y).1

private lemma memLp_fst_of_isCoupling {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    (hπ : TauCeti.IsCoupling π μ ν) (hμ : MemLp id 2 μ) : MemLp Prod.fst 2 π := by
  have h : MemLp id 2 (π.map Prod.fst) := by change MemLp id 2 π.fst; rwa [hπ.fst_eq]
  exact (memLp_map_measure_iff h.aestronglyMeasurable measurable_fst.aemeasurable).mp h

private lemma memLp_snd_of_isCoupling {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    (hπ : TauCeti.IsCoupling π μ ν) (hν : MemLp id 2 ν) : MemLp Prod.snd 2 π := by
  have h : MemLp id 2 (π.map Prod.snd) := by change MemLp id 2 π.snd; rwa [hπ.snd_eq]
  exact (memLp_map_measure_iff h.aestronglyMeasurable measurable_snd.aemeasurable).mp h

private lemma integral_sub_sq_expand {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    (hπ : TauCeti.IsCoupling π μ ν) (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    ∫ p, (p.1 - p.2) ^ 2 ∂π =
      (∫ x, x ^ 2 ∂μ) - 2 * (∫ p, p.1 * p.2 ∂π) + ∫ y, y ^ 2 ∂ν := by
  have hf := memLp_fst_of_isCoupling hπ hμ; have hs := memLp_snd_of_isCoupling hπ hν
  have hf2 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) π := hf.integrable_sq
  have hs2 : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) π := hs.integrable_sq
  have h2fs : Integrable (fun p : ℝ × ℝ ↦ 2 * (p.1 * p.2)) π := (hf.integrable_mul hs).const_mul 2
  have hf2s : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 - 2 * (p.1 * p.2)) π := hf2.sub h2fs
  have heq : (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) = fun p ↦ (p.1 ^ 2 - 2 * (p.1 * p.2)) + p.2 ^ 2 := by
    ext p; ring
  have h1 : ∫ p, p.1 ^ 2 ∂π = ∫ x, x ^ 2 ∂μ := by
    rw [← hπ.fst_eq, Measure.fst,
      integral_map measurable_fst.aemeasurable (continuous_pow 2).aestronglyMeasurable]
  have h2 : ∫ p, p.2 ^ 2 ∂π = ∫ y, y ^ 2 ∂ν := by
    rw [← hπ.snd_eq, Measure.snd,
      integral_map measurable_snd.aemeasurable (continuous_pow 2).aestronglyMeasurable]
  rw [heq, integral_add hf2s hs2, integral_sub hf2 h2fs, integral_const_mul, h1, h2]

private lemma integral_sub_sq_quantileCoupling_le {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν)
    {π : Measure (ℝ × ℝ)} (hπ : TauCeti.IsCoupling π μ ν) :
    ∫ p, (p.1 - p.2) ^ 2 ∂(μ.quantileCoupling ν) ≤ ∫ p, (p.1 - p.2) ^ 2 ∂π := by
  have hle := TauCeti.lintegral_edist_rpow_quantileCoupling_le hπ (p := 2) (by norm_num)
  have hconv (ρ : Measure (ℝ × ℝ)) (hρ : TauCeti.IsCoupling ρ μ ν) :
      ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂ρ = ENNReal.ofReal (∫ p, (p.1 - p.2) ^ 2 ∂ρ) := by
    have hint : Integrable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) ρ :=
      ((memLp_fst_of_isCoupling hρ hμ).sub (memLp_snd_of_isCoupling hρ hν)).integrable_sq
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun z ↦ ?_
    rw [edist_dist, Real.dist_eq,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [hconv (μ.quantileCoupling ν) (μ.isCoupling_quantileCoupling ν), hconv π hπ] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).mp hle

/-- **Second-moment product upper optimality (Hardy–Littlewood–Hoeffding)**: for any
square-integrable probability measures `μ, ν` and any coupling `π` of `μ` and `ν`,
`∫ x y dπ ≤ ∫₀¹ μ.quantile u * ν.quantile u du`. -/
theorem integral_mul_le_quantileCoupling {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν)
    {π : Measure (ℝ × ℝ)} (hπ : TauCeti.IsCoupling π μ ν) :
    ∫ p, p.1 * p.2 ∂π ≤ ∫ u in Set.Ioo (0 : ℝ) 1, μ.quantile u * ν.quantile u := by
  have hsq := integral_sub_sq_quantileCoupling_le hμ hν hπ
  rw [integral_sub_sq_expand (μ.isCoupling_quantileCoupling ν) hμ hν,
    integral_sub_sq_expand hπ hμ hν] at hsq
  have hmul_cont : Continuous fun p : ℝ × ℝ ↦ p.1 * p.2 := continuous_fst.mul continuous_snd
  have heq : ∫ p, p.1 * p.2 ∂(μ.quantileCoupling ν) =
      ∫ u in Set.Ioo (0 : ℝ) 1, μ.quantile u * ν.quantile u := by
    rw [Measure.quantileCoupling_def,
      integral_map (μ.measurable_quantile.prodMk ν.measurable_quantile).aemeasurable
        hmul_cont.aestronglyMeasurable]
  linarith

private lemma quantile_map_neg_ae_eq (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (ν.map Neg.neg).quantile =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun u ↦ -ν.quantile (1 - u) := by
  let f : ℝ → ℝ := fun u ↦ -ν.quantile (1 - u)
  have hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) 1) := fun u hu v hv huv ↦
    neg_le_neg (ν.monotoneOn_quantile ⟨by linarith [hv.2], by linarith [hv.1]⟩
      ⟨by linarith [hu.2], by linarith [hu.1]⟩ (by linarith))
  have hsub : Measurable (fun u : ℝ ↦ 1 - u) := measurable_const.sub measurable_id
  have hmap : (volume.restrict (Set.Ioo (0 : ℝ) 1)).map f = ν.map Neg.neg := by
    change (volume.restrict (Set.Ioo (0 : ℝ) 1)).map
      (Neg.neg ∘ (ν.quantile ∘ fun u : ℝ ↦ 1 - u)) = ν.map Neg.neg
    rw [← Measure.map_map measurable_neg (ν.measurable_quantile.comp hsub),
      ← Measure.map_map ν.measurable_quantile hsub,
      measurePreserving_one_sub_Ioo.map_eq, ν.map_quantile_volume_Ioo]
  have hae := Measure.quantile_map_volume_Ioo_ae hf_mono
  rw [hmap] at hae; exact hae

/-- **Second-moment product lower optimality**: for any square-integrable probability measures
`μ, ν` and any coupling `π` of `μ` and `ν`,
`∫₀¹ μ.quantile u * ν.quantile (1 - u) du ≤ ∫ x y dπ`. -/
theorem integral_countermonotonicCoupling_le_mul {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν)
    {π : Measure (ℝ × ℝ)} (hπ : TauCeti.IsCoupling π μ ν) :
    ∫ u in Set.Ioo (0 : ℝ) 1, μ.quantile u * ν.quantile (1 - u) ≤
      ∫ p, p.1 * p.2 ∂π := by
  let ν' : Measure ℝ := ν.map Neg.neg
  have : IsProbabilityMeasure ν' :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have hν' : MemLp id 2 ν' :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_neg.aemeasurable).mpr hν.neg
  let T : ℝ × ℝ → ℝ × ℝ := Prod.map id Neg.neg
  have hT : Measurable T := measurable_id.prodMap measurable_neg
  have hπ' : TauCeti.IsCoupling (π.map T) μ ν' := by
    refine ⟨by rw [Measure.fst, Measure.map_map measurable_fst hT]; exact hπ.fst_eq, ?_⟩
    rw [Measure.snd, Measure.map_map measurable_snd hT]
    change π.map (Neg.neg ∘ Prod.snd) = ν.map Neg.neg
    rw [← Measure.map_map measurable_neg measurable_snd, ← Measure.snd, hπ.snd_eq]
  have hup := integral_mul_le_quantileCoupling hμ hν' hπ'
  have hmul_cont : Continuous fun p : ℝ × ℝ ↦ p.1 * p.2 := continuous_fst.mul continuous_snd
  have hlhs : ∫ p, p.1 * p.2 ∂(π.map T) = -(∫ p, p.1 * p.2 ∂π) := by
    rw [integral_map hT.aemeasurable hmul_cont.aestronglyMeasurable]
    simp only [T, Prod.map_fst, Prod.map_snd, id_eq, mul_neg, integral_neg]
  have hrhs : ∫ u in Set.Ioo (0 : ℝ) 1, μ.quantile u * ν'.quantile u =
      -(∫ u in Set.Ioo (0 : ℝ) 1, μ.quantile u * ν.quantile (1 - u)) := by
    rw [integral_congr_ae ((quantile_map_neg_ae_eq ν).mono fun u hu ↦ by rw [hu, mul_neg]),
      integral_neg]
  linarith

/-- **Quadratic transport optimality of comonotonic and countermonotonic couplings**: for any
square-integrable probability measures `μ, ν` and any coupling `π` of `μ` and `ν`,
`∫ (x - y)² d(μ.quantileCoupling ν) ≤ ∫ (x - y)² dπ ≤ ∫ (x - y)² d(countermonotonic)`. -/
theorem integral_sub_sq_extremal_couplings {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν)
    {π : Measure (ℝ × ℝ)} (hπ : TauCeti.IsCoupling π μ ν) :
    ∫ p, (p.1 - p.2) ^ 2 ∂(μ.quantileCoupling ν) ≤ ∫ p, (p.1 - p.2) ^ 2 ∂π ∧
      ∫ p, (p.1 - p.2) ^ 2 ∂π ≤ ∫ p, (p.1 - p.2) ^ 2 ∂(countermonotonicCoupling μ ν) := by
  refine ⟨integral_sub_sq_quantileCoupling_le hμ hν hπ, ?_⟩
  rw [integral_sub_sq_expand hπ hμ hν,
    integral_sub_sq_expand (isCoupling_countermonotonicCoupling μ ν) hμ hν]
  have hmul_cont : Continuous fun p : ℝ × ℝ ↦ p.1 * p.2 := continuous_fst.mul continuous_snd
  have heq : ∫ p, p.1 * p.2 ∂(countermonotonicCoupling μ ν) =
      ∫ u in Set.Ioo (0 : ℝ) 1, μ.quantile u * ν.quantile (1 - u) := by
    rw [countermonotonicCoupling_def,
      integral_map (measurable_countermonotonicPair μ ν).aemeasurable
        hmul_cont.aestronglyMeasurable]
  linarith [integral_countermonotonicCoupling_le_mul hμ hν hπ]

/-! ### Section 4: Exact One-Dimensional `p`-Wasserstein and `p = 1` Vallender CDF Identities -/

private lemma lintegral_ofReal_abs_quantile_sub_rpow {p : ℝ≥0∞} (hp : 1 ≤ p)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist p μ ν ^ p.toReal =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (|μ.quantile u - ν.quantile u| ^ p.toReal) := by
  rw [TauCeti.wassersteinEDist_rpow_eq_lintegral_rpow_enorm_quantile_sub hp μ ν]
  refine lintegral_congr fun u ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs,
    ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ENNReal.toReal_nonneg]

/-- Under finite `p`-th moments (`1 ≤ p`), `u ↦ |μ.quantile u - ν.quantile u| ^ p.toReal` is
integrable on `(0, 1)` (at `p = ∞`, where `p.toReal = 0`, the integrand equals `1`). -/
theorem integrableOn_abs_quantile_sub_rpow {p : ℝ≥0∞} (hp : 1 ≤ p)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment p μ) (hν : TauCeti.HasFiniteMoment p ν) :
    IntegrableOn (fun u ↦ |μ.quantile u - ν.quantile u| ^ p.toReal) (Set.Ioo (0 : ℝ) 1) := by
  have hmeas : Measurable fun u ↦ |μ.quantile u - ν.quantile u| ^ p.toReal :=
    (continuous_abs.measurable.comp
      (μ.measurable_quantile.sub ν.measurable_quantile)).pow_const p.toReal
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, show (∫⁻ u in Set.Ioo (0 : ℝ) 1,
      ‖|μ.quantile u - ν.quantile u| ^ p.toReal‖ₑ) =
      TauCeti.wassersteinEDist p μ ν ^ p.toReal by
    rw [lintegral_ofReal_abs_quantile_sub_rpow hp μ ν]
    exact lintegral_congr fun u ↦ Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _)]
  exact ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
    ((TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      continuous_edist.measurable hμ).mp hν)

private lemma eq_of_rpow_eq {x y : ℝ≥0∞} {r : ℝ} (hr : 0 < r) (h : x ^ r = y ^ r) : x = y := by
  calc x = (x ^ r) ^ (1 / r) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one]
    _ = (y ^ r) ^ (1 / r) := by rw [h]
    _ = y := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one]

/-- Real-valued `p`-th power Wasserstein formula (`1 ≤ p`) under finite `p`-th moments
(at `p = ∞`, where `p.toReal = 0`, both sides equal `1`). -/
theorem oneDimWassersteinP_toReal_rpow_eq_integral {p : ℝ≥0∞} (hp : 1 ≤ p)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment p μ) (hν : TauCeti.HasFiniteMoment p ν) :
    (TauCeti.wassersteinEDist p μ ν).toReal ^ p.toReal =
      ∫ u in Set.Ioo (0 : ℝ) 1, |μ.quantile u - ν.quantile u| ^ p.toReal := by
  have hnonneg : ∀ᵐ u ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      0 ≤ |μ.quantile u - ν.quantile u| ^ p.toReal :=
    Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [ENNReal.toReal_rpow, lintegral_ofReal_abs_quantile_sub_rpow hp μ ν,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_abs_quantile_sub_rpow hp hμ hν)
      hnonneg,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnonneg)]

/-- Positive homogeneity of the one-dimensional `p`-Wasserstein distance (`a > 0`, `1 ≤ p < ∞`). -/
theorem oneDimWassersteinP_map_mul_pos {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {a : ℝ} (ha : 0 < a) :
    TauCeti.wassersteinEDist p (μ.map fun x ↦ a * x) (ν.map fun x ↦ a * x) =
      ENNReal.ofReal a * TauCeti.wassersteinEDist p μ ν := by
  have : IsProbabilityMeasure (μ.map fun x ↦ a * x) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_mul a).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ν.map fun x ↦ a * x) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_mul a).aemeasurable).mpr inferInstance
  have hmul_eq (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
      (ρ.map fun x ↦ a * x).quantile u = a * ρ.quantile u := by
    have h := TauCeti.Probability.quantile_map_affine_pos (μ := ρ) (a := 0) (b := a) ha h0 h1
    simpa only [zero_add] using h
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
  refine eq_of_rpow_eq hp_pos ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
    lintegral_ofReal_abs_quantile_sub_rpow hp,
    lintegral_ofReal_abs_quantile_sub_rpow hp,
    ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  rw [hmul_eq μ hu.1 hu.2, hmul_eq ν hu.1 hu.2, ← mul_sub, abs_mul, abs_of_pos ha,
    Real.mul_rpow ha.le (abs_nonneg _), ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _),
    ENNReal.ofReal_rpow_of_nonneg ha.le hp_pos.le]

private lemma lintegral_ofReal_abs_cdf_sub
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist 1 μ ν = ∫⁻ x : ℝ, ENNReal.ofReal |cdf μ x - cdf ν x| := by
  rw [TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub μ ν]
  exact lintegral_congr fun x ↦ Real.eNorm_eq_ofReal_abs _

/-- Under finite first moments, `x ↦ |cdf μ x - cdf ν x|` is Lebesgue integrable on `ℝ`. -/
@[scoped fun_prop]
theorem integrable_abs_cdf_sub_of_hasFiniteMoment
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    Integrable (fun x : ℝ ↦ |cdf μ x - cdf ν x|) volume := by
  have hmeas : Measurable fun x : ℝ ↦ |cdf μ x - cdf ν x| :=
    continuous_abs.measurable.comp (((cdf μ).mono.measurable).sub ((cdf ν).mono.measurable))
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, show (∫⁻ x : ℝ, ‖|cdf μ x - cdf ν x|‖ₑ) = TauCeti.wassersteinEDist 1 μ ν by
    rw [lintegral_ofReal_abs_cdf_sub μ ν]
    exact lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (abs_nonneg _)]
  exact ((TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    continuous_edist.measurable hμ).mp hν).lt_top

/-- **Real-valued Vallender `L¹` CDF formula** under finite first moments:
`(W_1(μ, ν)).toReal = ∫ x : ℝ, |cdf μ x - cdf ν x|`. -/
theorem oneDimWassersteinOne_toReal_eq_integral_abs_cdf_sub
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    (TauCeti.wassersteinEDist 1 μ ν).toReal = ∫ x : ℝ, |cdf μ x - cdf ν x| := by
  have hnonneg : ∀ᵐ x : ℝ ∂volume, 0 ≤ |cdf μ x - cdf ν x| :=
    Eventually.of_forall fun _ ↦ abs_nonneg _
  rw [lintegral_ofReal_abs_cdf_sub μ ν,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_abs_cdf_sub_of_hasFiniteMoment hμ hν) hnonneg,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnonneg)]

/-- Under first-order stochastic dominance `cdf ν ≤ cdf μ` and finite first moments, the
real-valued `1`-Wasserstein distance equals the mean difference `(∫ y, y ∂ν) - (∫ x, x ∂μ)`. -/
theorem oneDimWassersteinOne_toReal_eq_mean_sub_of_stochasticDominance
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν)
    (hdom : ∀ x : ℝ, cdf ν x ≤ cdf μ x) :
    (TauCeti.wassersteinEDist 1 μ ν).toReal = (∫ y, y ∂ν) - (∫ x, x ∂μ) := by
  have h1 := oneDimWassersteinP_toReal_rpow_eq_integral (p := 1) le_rfl hμ hν
  simp only [ENNReal.toReal_one, Real.rpow_one] at h1
  have hintμ : IntegrableOn μ.quantile (Set.Ioo (0 : ℝ) 1) :=
    μ.integrableOn_quantile_iff.mpr (memLp_one_iff_integrable.mp hμ.memLp_id)
  have hintν : IntegrableOn ν.quantile (Set.Ioo (0 : ℝ) 1) :=
    ν.integrableOn_quantile_iff.mpr (memLp_one_iff_integrable.mp hν.memLp_id)
  rw [h1, setIntegral_congr_fun measurableSet_Ioo (fun u hu ↦ by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
      ((μ.cdf_le_iff_quantile_le ν).mp hdom u hu.1 hu.2))]),
    integral_sub hintν hintμ,
    μ.setIntegral_quantile_eq_integral, ν.setIntegral_quantile_eq_integral]

/-! ### Section 5: Dirac Collapse and Strict Coupling Separation -/

/-- For Dirac point masses `δ_a` and `δ_b`, the comonotonic and countermonotonic couplings both
collapse to `δ_(a, b)`. -/
theorem quantileCoupling_dirac_eq_countermonotonicCoupling (a b : ℝ) :
    (Measure.dirac a).quantileCoupling (Measure.dirac b) = Measure.dirac (a, b) ∧
      countermonotonicCoupling (Measure.dirac a) (Measure.dirac b) = Measure.dirac (a, b) := by
  have := isProbabilityMeasure_volume_Ioo
  refine ⟨?_, ?_⟩
  · have hae : (fun u ↦ ((Measure.dirac a).quantile u, (Measure.dirac b).quantile u)) =ᵐ[
        volume.restrict (Set.Ioo (0 : ℝ) 1)] fun _ ↦ (a, b) :=
      (ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
        simp [Measure.quantile_dirac a hu.1 hu.2.le, Measure.quantile_dirac b hu.1 hu.2.le]
    rw [Measure.quantileCoupling_def, Measure.map_congr hae, Measure.map_const, measure_univ,
      one_smul]
  · have hae : (fun u ↦ ((Measure.dirac a).quantile u,
        (Measure.dirac b).quantile (1 - u))) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun _ ↦ (a, b) := (ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
      have h1 : 0 < 1 - u := sub_pos.mpr hu.2
      have h2 : 1 - u ≤ 1 := by linarith [hu.1]
      simp [Measure.quantile_dirac a hu.1 hu.2.le, Measure.quantile_dirac b h1 h2]
    rw [countermonotonicCoupling_def, Measure.map_congr hae, Measure.map_const, measure_univ,
      one_smul]

private noncomputable def fairBernoulliMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)

private lemma isProbabilityMeasure_fairBernoulli : IsProbabilityMeasure fairBernoulliMeasure := by
  refine ⟨?_⟩
  simp only [fairBernoulliMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← two_mul, one_div, ENNReal.mul_inv_cancel (by simp) (by simp)]

private lemma cdf_fairBernoulli (x : ℝ) :
    cdf fairBernoulliMeasure x =
      (if (0 : ℝ) ≤ x then (1 / 2 : ℝ) else 0) + (if (1 : ℝ) ≤ x then (1 / 2 : ℝ) else 0) := by
  have := isProbabilityMeasure_fairBernoulli
  rw [ProbabilityTheory.cdf_eq_real]
  simp only [fairBernoulliMeasure, Measure.real, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ measurableSet_Iic, Set.indicator, Set.mem_Iic, Pi.one_apply]
  rw [ENNReal.toReal_add (by split_ifs <;> simp) (by split_ifs <;> simp)]; split_ifs <;> simp

private lemma quantile_fairBernoulli {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    fairBernoulliMeasure.quantile u = if u ≤ 1 / 2 then 0 else 1 := by
  split_ifs with hu
  · refine le_antisymm ((fairBernoulliMeasure.quantile_le_iff h0 h1).mpr (by
      rw [cdf_fairBernoulli]; norm_num; exact hu)) ?_
    by_contra hlt; push Not at hlt
    have hle := fairBernoulliMeasure.le_cdf_quantile h1
    rw [cdf_fairBernoulli] at hle
    have h0' : ¬(0 : ℝ) ≤ fairBernoulliMeasure.quantile u := not_le.mpr hlt
    have h1' : ¬(1 : ℝ) ≤ fairBernoulliMeasure.quantile u := by linarith
    simp only [h0', h1', ↓reduceIte] at hle; linarith
  · push Not at hu
    refine le_antisymm ((fairBernoulliMeasure.quantile_le_iff h0 h1).mpr (by
      rw [cdf_fairBernoulli]; norm_num; exact h1.le)) ?_
    by_contra hlt; push Not at hlt
    have hle := fairBernoulliMeasure.le_cdf_quantile h1; rw [cdf_fairBernoulli] at hle
    have h1' : ¬(1 : ℝ) ≤ fairBernoulliMeasure.quantile u := not_le.mpr hlt
    simp only [h1', ↓reduceIte] at hle; split_ifs at hle <;> linarith

private lemma fairBernoulli_product_expectations :
    (∫ p, p.1 * p.2 ∂(countermonotonicCoupling fairBernoulliMeasure fairBernoulliMeasure)) = 0 ∧
    (∫ p, p.1 * p.2 ∂(fairBernoulliMeasure.prod fairBernoulliMeasure)) = 1 / 4 ∧
    (∫ p, p.1 * p.2 ∂(fairBernoulliMeasure.quantileCoupling fairBernoulliMeasure)) = 1 / 2 := by
  have := isProbabilityMeasure_fairBernoulli
  have hmul_cont : Continuous fun p : ℝ × ℝ ↦ p.1 * p.2 := continuous_fst.mul continuous_snd
  have hid : ∫ x, x ∂fairBernoulliMeasure = 1 / 2 := by
    rw [fairBernoulliMeasure, integral_add_measure
        ((integrable_dirac (by simp)).smul_measure (by simp))
        ((integrable_dirac (by simp)).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]; simp
  refine ⟨?_, ?_, ?_⟩
  · -- Step 1: evaluate the countermonotonic coupling product integral to `0`.
    rw [countermonotonicCoupling_def, integral_map
      (measurable_countermonotonicPair _ _).aemeasurable hmul_cont.aestronglyMeasurable]
    have hne : ∀ᵐ u ∂volume.restrict (Set.Ioo (0 : ℝ) 1), u ≠ (1 / 2 : ℝ) := by
      rw [ae_iff, show {u : ℝ | ¬u ≠ 1 / 2} = {1 / 2} by ext; simp,
        Measure.restrict_apply (measurableSet_singleton _)]
      exact measure_mono_null Set.inter_subset_left (by simp)
    have hae : (fun u ↦ fairBernoulliMeasure.quantile u *
        fairBernoulliMeasure.quantile (1 - u)) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hne] with u hu hune
      rw [quantile_fairBernoulli hu.1 hu.2,
        quantile_fairBernoulli (sub_pos.mpr hu.2) (sub_lt_self 1 hu.1)]
      split_ifs with h1 h2
      · exact False.elim (hune (by linarith))
      · simp
      · simp
      · linarith
    rw [integral_congr_ae hae, integral_zero]
  · -- Step 2: evaluate the independent product integral to `1 / 4`.
    rw [integral_prod_mul (f := fun x : ℝ ↦ x) (g := fun y : ℝ ↦ y), hid]; norm_num
  · -- Step 3: evaluate the comonotonic coupling product integral to `1 / 2`.
    rw [Measure.quantileCoupling_def, integral_map
      (fairBernoulliMeasure.measurable_quantile.prodMk
        fairBernoulliMeasure.measurable_quantile).aemeasurable
      hmul_cont.aestronglyMeasurable]
    have hae : (fun u ↦ fairBernoulliMeasure.quantile u *
        fairBernoulliMeasure.quantile u) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
        (Set.Ioo (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [quantile_fairBernoulli hu.1 hu.2]; simp only [Set.indicator, Set.mem_Ioo]
      split_ifs with h1 h2 h3
      · linarith [h1, h2.1]
      · norm_num
      · norm_num
      · exact (h3 ⟨lt_of_not_ge h1, hu.2⟩).elim
    have hinter : Set.Ioo (1 / 2 : ℝ) 1 ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (1 / 2 : ℝ) 1 :=
      Set.inter_eq_left.mpr fun u hu ↦ ⟨by linarith [hu.1], hu.2⟩
    rw [integral_congr_ae hae, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, hinter, setIntegral_const, smul_eq_mul,
      mul_one, Measure.real, Real.volume_Ioo]; norm_num

/-- **Strict separation in the Hardy–Littlewood–Hoeffding product inequality**: there exists a
Borel probability measure `μ` on `ℝ` whose countermonotonic, independent product, and
comonotonic couplings achieve strictly ordered product expectations `0`, `1 / 4`, and `1 / 2`. -/
theorem exists_strict_coupling_product_gap :
    ∃ (μ : Measure ℝ), IsProbabilityMeasure μ ∧
      (∫ p, p.1 * p.2 ∂(countermonotonicCoupling μ μ)) = 0 ∧
      (∫ p, p.1 * p.2 ∂(μ.prod μ)) = 1 / 4 ∧
      (∫ p, p.1 * p.2 ∂(μ.quantileCoupling μ)) = 1 / 2 :=
  ⟨fairBernoulliMeasure, isProbabilityMeasure_fairBernoulli, fairBernoulli_product_expectations⟩

/-- **Strict separation in compact-rectangle supermodular optimality**: there exist a Borel
probability measure `μ` on `ℝ` and a continuous supermodular function `f : ℝ → ℝ → ℝ` whose
expectations under the countermonotonic, independent product, and comonotonic couplings satisfy
`∫ f dπ_- < ∫ f d(μ ⊗ μ) < ∫ f dπ_+`. -/
theorem exists_supermodular_coupling_gap :
    ∃ (μ : Measure ℝ) (f : ℝ → ℝ → ℝ),
      IsProbabilityMeasure μ ∧
      Continuous (Function.uncurry f) ∧
      (∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → f x₁ y₂ + f x₂ y₁ ≤ f x₁ y₁ + f x₂ y₂) ∧
      (∫ p, f p.1 p.2 ∂(countermonotonicCoupling μ μ)) < (∫ p, f p.1 p.2 ∂(μ.prod μ)) ∧
      (∫ p, f p.1 p.2 ∂(μ.prod μ)) < (∫ p, f p.1 p.2 ∂(μ.quantileCoupling μ)) := by
  have := isProbabilityMeasure_fairBernoulli
  let f : ℝ → ℝ → ℝ := fun x y ↦ min x y
  have hf_cont : Continuous (Function.uncurry f) := continuous_fst.min continuous_snd
  have hf_sm : ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄,
      x₁ ≤ x₂ → y₁ ≤ y₂ → f x₁ y₂ + f x₂ y₁ ≤ f x₁ y₁ + f x₂ y₂ := by
    intro x₁ x₂ y₁ y₂ hx hy
    dsimp only [f]
    rcases le_total x₁ y₁ with h11 | h11 <;> rcases le_total x₂ y₂ with h22 | h22 <;>
      rcases le_total x₁ y₂ with h12 | h12 <;> rcases le_total x₂ y₁ with h21 | h21 <;>
      simp only [min_eq_left, min_eq_right, h11, h22, h12, h21] <;> linarith
  have hmeas01 : MeasurableSet ({(0 : ℝ), 1} : Set ℝ) :=
    (measurableSet_singleton (1 : ℝ)).insert (0 : ℝ)
  have hsupp : ∀ᵐ x ∂fairBernoulliMeasure, x ∈ ({(0 : ℝ), 1} : Set ℝ) := by
    rw [ae_iff, fairBernoulliMeasure]
    simp
  have heq_on (ρ : Measure (ℝ × ℝ)) (hρ : TauCeti.IsCoupling ρ fairBernoulliMeasure
      fairBernoulliMeasure) :
      ∫ p, f p.1 p.2 ∂ρ = ∫ p, p.1 * p.2 ∂ρ := by
    refine integral_congr_ae ?_
    have h1 : ∀ᵐ p ∂ρ, p.1 ∈ ({(0 : ℝ), 1} : Set ℝ) := by
      have hm : ∀ᵐ x ∂ρ.fst, x ∈ ({(0 : ℝ), 1} : Set ℝ) := by rwa [hρ.fst_eq]
      exact (ae_map_iff measurable_fst.aemeasurable hmeas01).mp hm
    have h2 : ∀ᵐ p ∂ρ, p.2 ∈ ({(0 : ℝ), 1} : Set ℝ) := by
      have hm : ∀ᵐ y ∂ρ.snd, y ∈ ({(0 : ℝ), 1} : Set ℝ) := by rwa [hρ.snd_eq]
      exact (ae_map_iff measurable_snd.aemeasurable hmeas01).mp hm
    filter_upwards [h1, h2] with p hp1 hp2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp1 hp2
    rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2 <;> simp [f, h1, h2]
  have hprod_coup : TauCeti.IsCoupling (fairBernoulliMeasure.prod fairBernoulliMeasure)
      fairBernoulliMeasure fairBernoulliMeasure := ⟨by simp, by simp⟩
  obtain ⟨h0, h14, h12⟩ := fairBernoulli_product_expectations
  rw [← heq_on _ (isCoupling_countermonotonicCoupling _ _)] at h0
  rw [← heq_on _ hprod_coup] at h14
  rw [← heq_on _ (fairBernoulliMeasure.isCoupling_quantileCoupling _)] at h12
  exact ⟨fairBernoulliMeasure, f, isProbabilityMeasure_fairBernoulli, hf_cont, hf_sm,
    by linarith, by linarith⟩

example :
    (TauCeti.wassersteinEDist 1
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ))
      (Measure.dirac (0 : ℝ))).toReal = 1 / 2 := by
  change (TauCeti.wassersteinEDist 1 fairBernoulliMeasure (Measure.dirac (0 : ℝ))).toReal = 1 / 2
  have := isProbabilityMeasure_fairBernoulli
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) := ⟨by simp⟩
  have hfb : TauCeti.HasFiniteMoment 1 fairBernoulliMeasure :=
    ((TauCeti.hasFiniteMoment_dirac 1 (0 : ℝ)).smul_measure (by simp)).add_measure
      ((TauCeti.hasFiniteMoment_dirac 1 (1 : ℝ)).smul_measure (by simp))
  rw [oneDimWassersteinOne_toReal_eq_integral_abs_cdf_sub hfb
    (TauCeti.hasFiniteMoment_dirac 1 (0 : ℝ))]
  have hae : (fun x : ℝ ↦ |cdf fairBernoulliMeasure x - cdf (Measure.dirac (0 : ℝ)) x|) =
      (Set.Ico (0 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ)) := by
    ext x; rw [cdf_fairBernoulli, TauCeti.Probability.cdf_dirac]
    simp only [Set.indicator, Set.mem_Ico]
    by_cases hx0 : (0 : ℝ) ≤ x <;> by_cases hx1 : (1 : ℝ) ≤ x
    · simp only [hx0, hx1, not_lt.mpr hx1, and_false, ↓reduceIte]; norm_num
    · simp only [hx0, hx1, lt_of_not_ge hx1, and_self, ↓reduceIte]; norm_num
    · linarith
    · simp only [hx0, hx1, false_and, ↓reduceIte]; norm_num
  rw [hae, integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul,
    Measure.real, Real.volume_Ico]; norm_num

end

end PaperLib.Probability.Quantile
