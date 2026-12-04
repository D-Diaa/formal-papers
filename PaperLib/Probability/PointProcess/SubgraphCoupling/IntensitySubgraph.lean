module

public import Mathlib.Topology.EMetricSpace.Weak
public import TauCeti.Analysis.SpecialFunctions.Exp.Negative
public import TauCeti.Probability.PointProcess.Poisson.Basic

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic

/-!
# Intensity Subgraphs and Kurtz–Kingman Poisson Subgraph Coupling

This module develops intensity subgraphs and projected subgraph measures on `X × ℝ`, proves exact
Lebesgue symmetric-difference formulas for both `μ.prod volume` and
`μ.prod (volume.restrict (Set.Ioi 0))`, and establishes the Kurtz–Kingman realization of
`μ.withDensity g` together with sharp exponential and `L¹` window-disagreement bounds across
`ℝ≥0∞`-valued and real nonnegative densities.

## Main declarations

- `ProbabilityTheory.intensitySubgraph`, `ProbabilityTheory.subgraphMeasure`: the intensity
  subgraph `{p : X × ℝ | 0 < p.2 ∧ ENNReal.ofReal p.2 ≤ g p.1}` and the projected subgraph measure
  `(Ξ.restrict (intensitySubgraph g)).map Prod.fst`, with measurability, monotonicity, Lebesgue
  integral, and product-measure section formulas.
- `ProbabilityTheory.measure_prod_volume_symmDiff_intensitySubgraph_inter`,
  `ProbabilityTheory.measure_prod_restrict_Ioi_symmDiff_intensitySubgraph_inter`,
  `ProbabilityTheory.subgraphMeasure_restrict_eq_of_measure_symmDiff_eq_zero`: exact
  symmetric-difference mass identities and pathwise window-agreement criterion.
- `ENNReal.one_sub_expNeg_le`: the elementary inequality `1 - ENNReal.expNeg x ≤ x` on `ℝ≥0∞`.
- `TauCeti.Probability.IsPoissonRandomMeasure.subgraphMeasure_of_prod_volume`,
  `TauCeti.Probability.IsPoissonRandomMeasure.subgraphMeasure_of_prod_restrict_Ioi`: Kurtz–Kingman
  realization of `μ.withDensity g` from an ambient Poisson random measure of intensity
  `μ.prod volume` or `μ.prod (volume.restrict (Set.Ioi 0))`.
- `IsPoissonRandomMeasure.measure_symmDiff_intensitySubgraph_ne_zero`,
  `IsPoissonRandomMeasure.measure_subgraphMeasure_restrict_ne_le_one_sub_expNeg`,
  `IsPoissonRandomMeasure.measure_subgraphMeasure_restrict_ne_le`,
  `IsPoissonRandomMeasure.measure_subgraphMeasure_restrict_Ioi_ne_le_one_sub_expNeg`,
  `IsPoissonRandomMeasure.measure_subgraphMeasure_restrict_Ioi_ne_le`,
  `IsPoissonRandomMeasure.measure_subgraphMeasure_restrict_ne_le_ofReal`: sharp exponential and
  linear `L¹` window-discrepancy bounds in `TauCeti.Probability`.
-/

public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal symmDiff

/-! ### Intensity subgraphs and projected subgraph measures -/

namespace ProbabilityTheory

section IntensitySubgraph

variable {X : Type*}

/-- The **intensity subgraph** `{p : X × ℝ | 0 < p.2 ∧ ENNReal.ofReal p.2 ≤ g p.1}` associated to
an extended nonnegative density `g : X → ℝ≥0∞`. -/
def intensitySubgraph (g : X → ℝ≥0∞) : Set (X × ℝ) :=
  {p : X × ℝ | 0 < p.2 ∧ ENNReal.ofReal p.2 ≤ g p.1}

/-- Defining formula for `ProbabilityTheory.intensitySubgraph`. -/
theorem intensitySubgraph_def (g : X → ℝ≥0∞) :
    intensitySubgraph g = {p : X × ℝ | 0 < p.2 ∧ ENNReal.ofReal p.2 ≤ g p.1} := (rfl)

/-- Membership characterization for `ProbabilityTheory.intensitySubgraph`. -/
@[simp, grind =]
theorem mem_intensitySubgraph_iff {g : X → ℝ≥0∞} {p : X × ℝ} :
    p ∈ intensitySubgraph g ↔ 0 < p.2 ∧ ENNReal.ofReal p.2 ≤ g p.1 := (Iff.rfl)

/-- The intensity subgraph of the identically zero density is empty. -/
@[simp, grind =]
theorem intensitySubgraph_zero : intensitySubgraph (0 : X → ℝ≥0∞) = ∅ := by
  ext ⟨x, t⟩
  simp only [mem_intensitySubgraph_iff, Pi.zero_apply, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero,
    mem_empty_iff_false, iff_false, not_and]
  intro ht hle; linarith

/-- The intensity subgraph of the constant density `∞` is the upper half-space `univ ×ˢ Ioi 0`. -/
@[simp, grind =]
theorem intensitySubgraph_top : intensitySubgraph (fun _ : X ↦ (∞ : ℝ≥0∞)) = univ ×ˢ Ioi 0 := by
  ext ⟨x, t⟩; simp

/-- Pointwise order on `g : X → ℝ≥0∞` induces inclusion of intensity subgraphs. -/
theorem intensitySubgraph_mono {g₁ g₂ : X → ℝ≥0∞} (h : g₁ ≤ g₂) :
    intensitySubgraph g₁ ⊆ intensitySubgraph g₂ :=
  fun p ⟨ht0, hle⟩ ↦ ⟨ht0, hle.trans (h p.1)⟩

/-- Positive witness: `(x, 1)` belongs to `intensitySubgraph` for the constant density `2`. -/
theorem mk_one_mem_intensitySubgraph_const_two (x : X) :
    (x, (1 : ℝ)) ∈ intensitySubgraph (fun _ : X ↦ (2 : ℝ≥0∞)) := by
  rw [mem_intensitySubgraph_iff]; exact ⟨zero_lt_one, by norm_num⟩

/-- Negative witness: `(x, 0)` never belongs to `intensitySubgraph g`. -/
theorem mk_zero_notMem_intensitySubgraph (g : X → ℝ≥0∞) (x : X) :
    (x, (0 : ℝ)) ∉ intensitySubgraph g := by simp

end IntensitySubgraph

section SubgraphMeasurable

variable {X : Type*} [MeasurableSpace X]

/-- Product measurability of `intensitySubgraph g` for any measurable `g : X → ℝ≥0∞`. -/
theorem measurableSet_intensitySubgraph {g : X → ℝ≥0∞} (hg : Measurable g) :
    MeasurableSet (intensitySubgraph g) := by
  change MeasurableSet ({p : X × ℝ | (0 : ℝ) < p.2} ∩ {p : X × ℝ | ENNReal.ofReal p.2 ≤ g p.1})
  exact (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le (ENNReal.measurable_ofReal.comp measurable_snd) (hg.comp measurable_fst))

private lemma volume_setOf_pos_and_ofReal_le (r : ℝ≥0∞) :
    (volume : Measure ℝ) {t : ℝ | 0 < t ∧ ENNReal.ofReal t ≤ r} = r := by
  rcases eq_or_ne r 0 with rfl | hr0
  · have hemp : {t : ℝ | 0 < t ∧ ENNReal.ofReal t ≤ 0} = ∅ := by
      ext t; simp only [mem_ofPred_eq, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero,
        mem_empty_iff_false, iff_false, not_and]; intro ht hle; linarith
    rw [hemp, measure_empty]
  · rcases eq_or_ne r ∞ with rfl | hr_top
    · have htop : {t : ℝ | 0 < t ∧ ENNReal.ofReal t ≤ ∞} = Ioi 0 := by ext t; simp
      rw [htop, Real.volume_Ioi]
    · have hioc : {t : ℝ | 0 < t ∧ ENNReal.ofReal t ≤ r} = Ioc 0 r.toReal := by
        ext t; simp only [mem_ofPred_eq, mem_Ioc]
        exact and_congr_right fun _ ↦ ENNReal.ofReal_le_iff_le_toReal hr_top
      rw [hioc, Real.volume_Ioc, sub_zero, ENNReal.ofReal_toReal hr_top]

/-- Product-measure section identity
`(μ.prod volume) (intensitySubgraph g ∩ Prod.fst ⁻¹' A) = ∫⁻ x in A, g x ∂μ`. -/
theorem measure_prod_volume_intensitySubgraph_inter (μ : Measure X)
    {g : X → ℝ≥0∞} (hg : Measurable g) {A : Set X} (hA : MeasurableSet A) :
    (μ.prod (volume : Measure ℝ)) (intensitySubgraph g ∩ Prod.fst ⁻¹' A) =
      ∫⁻ x in A, g x ∂μ := by
  have hm := (measurableSet_intensitySubgraph hg).inter (measurable_fst hA)
  rw [Measure.prod_apply hm, ← lintegral_indicator hA]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ A
  · have hpre : Prod.mk x ⁻¹' (intensitySubgraph g ∩ Prod.fst ⁻¹' A) =
        {t : ℝ | 0 < t ∧ ENNReal.ofReal t ≤ g x} := by ext t; simp [hx]
    rw [hpre, volume_setOf_pos_and_ofReal_le, indicator_of_mem hx]
  · have hpre : Prod.mk x ⁻¹' (intensitySubgraph g ∩ Prod.fst ⁻¹' A) = ∅ := by ext t; simp [hx]
    rw [hpre, measure_empty, indicator_of_notMem hx]

/-- Half-line product-measure identity for `μ.prod (volume.restrict (Set.Ioi 0))`. -/
theorem measure_prod_restrict_Ioi_intensitySubgraph_inter (μ : Measure X)
    {g : X → ℝ≥0∞} (hg : Measurable g) {A : Set X} (hA : MeasurableSet A) :
    (μ.prod ((volume : Measure ℝ).restrict (Ioi 0))) (intensitySubgraph g ∩ Prod.fst ⁻¹' A) =
      ∫⁻ x in A, g x ∂μ := by
  have hm := (measurableSet_intensitySubgraph hg).inter (measurable_fst hA)
  rw [Measure.prod_apply hm, ← measure_prod_volume_intensitySubgraph_inter μ hg hA,
    Measure.prod_apply hm]
  exact lintegral_congr fun x ↦ Measure.restrict_eq_self _ fun t ht ↦ ht.1.1

/-- The **subgraph projection measure** `(Ξ.restrict (intensitySubgraph g)).map Prod.fst` induced
on `X` by a measure `Ξ` on `X × ℝ` and an intensity profile `g : X → ℝ≥0∞`. -/
def subgraphMeasure (g : X → ℝ≥0∞) (Ξ : Measure (X × ℝ)) : Measure X :=
  (Ξ.restrict (intensitySubgraph g)).map Prod.fst

/-- Defining formula for `ProbabilityTheory.subgraphMeasure`. -/
theorem subgraphMeasure_def (g : X → ℝ≥0∞) (Ξ : Measure (X × ℝ)) :
    subgraphMeasure g Ξ = (Ξ.restrict (intensitySubgraph g)).map Prod.fst := (rfl)

/-- Set evaluation of `subgraphMeasure g Ξ` on a measurable set `A`. -/
@[simp, grind =]
theorem subgraphMeasure_apply {g : X → ℝ≥0∞} {Ξ : Measure (X × ℝ)} {A : Set X}
    (hA : MeasurableSet A) :
    subgraphMeasure g Ξ A = Ξ (Prod.fst ⁻¹' A ∩ intensitySubgraph g) := by
  rw [subgraphMeasure_def, Measure.map_apply measurable_fst hA,
    Measure.restrict_apply (measurable_fst hA)]

/-- The projected subgraph measure of the identically zero density vanishes. -/
@[simp, grind =]
theorem subgraphMeasure_zero_density (Ξ : Measure (X × ℝ)) : subgraphMeasure 0 Ξ = 0 := by
  simp [subgraphMeasure_def]

/-- Projecting the zero ambient measure yields the zero measure. -/
@[simp, grind =]
theorem subgraphMeasure_zero_measure (g : X → ℝ≥0∞) : subgraphMeasure g 0 = 0 := by
  simp [subgraphMeasure_def]

/-- Lebesgue integration against `subgraphMeasure g Ξ` reduces to set integration over
`intensitySubgraph g`. -/
theorem lintegral_subgraphMeasure {g : X → ℝ≥0∞} (Ξ : Measure (X × ℝ))
    {h : X → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x, h x ∂subgraphMeasure g Ξ = ∫⁻ p in intensitySubgraph g, h p.1 ∂Ξ := by
  rw [subgraphMeasure_def, lintegral_map hh measurable_fst]

/-- Monotonicity of `subgraphMeasure g Ξ` in the density `g`. -/
theorem subgraphMeasure_mono {g₁ g₂ : X → ℝ≥0∞} (h : g₁ ≤ g₂) (Ξ : Measure (X × ℝ)) :
    subgraphMeasure g₁ Ξ ≤ subgraphMeasure g₂ Ξ :=
  Measure.map_mono (Measure.restrict_mono (intensitySubgraph_mono h) le_rfl) measurable_fst

/-- Monotonicity of `subgraphMeasure g Ξ` in the ambient measure `Ξ`. -/
theorem subgraphMeasure_mono_measure (g : X → ℝ≥0∞) {Ξ₁ Ξ₂ : Measure (X × ℝ)} (h : Ξ₁ ≤ Ξ₂) :
    subgraphMeasure g Ξ₁ ≤ subgraphMeasure g Ξ₂ :=
  Measure.map_mono (Measure.restrict_mono Subset.rfl h) measurable_fst

/-- Windowwise monotonicity of `subgraphMeasure`: if `g₁ x ≤ g₂ x` for all `x ∈ W`, then
`(subgraphMeasure g₁ Ξ).restrict W ≤ (subgraphMeasure g₂ Ξ).restrict W`. -/
theorem subgraphMeasure_restrict_mono {g₁ g₂ : X → ℝ≥0∞} {W : Set X} (hW : MeasurableSet W)
    (hle : ∀ x ∈ W, g₁ x ≤ g₂ x) (Ξ : Measure (X × ℝ)) :
    (subgraphMeasure g₁ Ξ).restrict W ≤ (subgraphMeasure g₂ Ξ).restrict W := by
  refine Measure.le_iff.mpr fun B hB ↦ ?_
  rw [Measure.restrict_apply hB, Measure.restrict_apply hB,
    subgraphMeasure_apply (hB.inter hW), subgraphMeasure_apply (hB.inter hW)]
  exact measure_mono fun p ⟨hpBW, hp1⟩ ↦ ⟨hpBW, hp1.1, hp1.2.trans (hle p.1 hpBW.2)⟩

/-- Giry measurability of `subgraphMeasure g : Measure (X × ℝ) → Measure X` whenever `g` is
measurable. -/
@[fun_prop]
theorem measurable_subgraphMeasure {g : X → ℝ≥0∞} (hg : Measurable g) :
    Measurable (subgraphMeasure g) :=
  (Measure.measurable_map Prod.fst measurable_fst).comp <|
    Measure.measurable_of_measurable_coe _ fun B hB ↦ by
      simpa only [Measure.restrict_apply hB] using
        Measure.measurable_coe (hB.inter (measurableSet_intensitySubgraph hg))

/-- Projecting the product measure `μ.prod volume` along `intensitySubgraph g` yields
`μ.withDensity g` for any measurable `g : X → ℝ≥0∞`. -/
@[simp]
theorem subgraphMeasure_prod_volume (μ : Measure X) {g : X → ℝ≥0∞} (hg : Measurable g) :
    subgraphMeasure g (μ.prod (volume : Measure ℝ)) = μ.withDensity g := by
  ext A hA
  rw [subgraphMeasure_apply hA, inter_comm,
    measure_prod_volume_intensitySubgraph_inter μ hg hA, withDensity_apply g hA]

/-- Projecting the half-line product measure `μ.prod (volume.restrict (Set.Ioi 0))` along
`intensitySubgraph g` yields `μ.withDensity g` for any measurable `g : X → ℝ≥0∞`. -/
@[simp]
theorem subgraphMeasure_prod_restrict_Ioi (μ : Measure X) {g : X → ℝ≥0∞} (hg : Measurable g) :
    subgraphMeasure g (μ.prod ((volume : Measure ℝ).restrict (Ioi 0))) = μ.withDensity g := by
  ext A hA
  rw [subgraphMeasure_apply hA, inter_comm,
    measure_prod_restrict_Ioi_intensitySubgraph_inter μ hg hA, withDensity_apply g hA]

private lemma volume_symmDiff_setOf_pos_and_ofReal_le (r₁ r₂ : ℝ≥0∞) :
    (volume : Measure ℝ)
      ({t : ℝ | 0 < t ∧ ENNReal.ofReal t ≤ r₁} ∆ {t : ℝ | 0 < t ∧ ENNReal.ofReal t ≤ r₂}) =
      edist r₁ r₂ := by
  have hle : ∀ {a b : ℝ≥0∞}, a ≤ b →
      (volume : Measure ℝ)
        ({t : ℝ | 0 < t ∧ ENNReal.ofReal t ≤ a} ∆ {t : ℝ | 0 < t ∧ ENNReal.ofReal t ≤ b}) =
        b - a := by
    intro a b hab
    have hsub : {t : ℝ | 0 < t ∧ ENNReal.ofReal t ≤ a} ⊆
        {t : ℝ | 0 < t ∧ ENNReal.ofReal t ≤ b} := fun t ⟨ht0, hta⟩ ↦ ⟨ht0, hta.trans hab⟩
    have hsd : {t : ℝ | 0 < t ∧ ENNReal.ofReal t ≤ a} ∆ {t : ℝ | 0 < t ∧ ENNReal.ofReal t ≤ b} =
        {t : ℝ | 0 < t ∧ ENNReal.ofReal t ≤ b} \ {t : ℝ | 0 < t ∧ ENNReal.ofReal t ≤ a} := by
      ext t; simp [symmDiff_def, Set.sdiff_eq_empty.mpr hsub]
    rw [hsd]
    rcases eq_or_ne a ∞ with rfl | ha
    · obtain rfl : b = ∞ := top_unique hab; simp
    · rcases eq_or_ne b ∞ with rfl | hb
      · have htop : {t : ℝ | 0 < t ∧ ENNReal.ofReal t ≤ ∞} \
            {t : ℝ | 0 < t ∧ ENNReal.ofReal t ≤ a} = Ioi a.toReal := by
          ext t; simp only [mem_sdiff, mem_ofPred_eq, le_top, and_true, not_and, not_le, mem_Ioi]
          refine ⟨fun ⟨ht0, hna⟩ ↦ ?_, fun hta ↦ ⟨lt_of_le_of_lt ENNReal.toReal_nonneg hta,
            fun _ ↦ (ENNReal.lt_ofReal_iff_toReal_lt ha).mpr hta⟩⟩
          by_contra! hle_a
          exact not_le_of_gt (hna ht0) ((ENNReal.ofReal_le_iff_le_toReal ha).mpr hle_a)
        rw [htop, Real.volume_Ioi, ENNReal.top_sub ha]
      · have hioc : {t : ℝ | 0 < t ∧ ENNReal.ofReal t ≤ b} \
            {t : ℝ | 0 < t ∧ ENNReal.ofReal t ≤ a} = Ioc a.toReal b.toReal := by
          ext t; simp only [mem_sdiff, mem_ofPred_eq, mem_Ioc, not_and, not_le]
          refine ⟨fun ⟨⟨ht0, htb⟩, hna⟩ ↦ ⟨?_, (ENNReal.ofReal_le_iff_le_toReal hb).mp htb⟩,
            fun ⟨hta, htb⟩ ↦ ⟨⟨lt_of_le_of_lt ENNReal.toReal_nonneg hta,
              (ENNReal.ofReal_le_iff_le_toReal hb).mpr htb⟩,
              fun _ ↦ (ENNReal.lt_ofReal_iff_toReal_lt ha).mpr hta⟩⟩
          by_contra! hle_a
          exact not_le_of_gt (hna ht0) ((ENNReal.ofReal_le_iff_le_toReal ha).mpr hle_a)
        rw [hioc, Real.volume_Ioc, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hb, ENNReal.ofReal_toReal ha]
  rcases le_total r₁ r₂ with h12 | h21
  · rw [hle h12, ENNReal.edist_eq_max, max_eq_right (by rw [tsub_eq_zero_of_le h12]; exact bot_le)]
  · rw [symmDiff_comm, hle h21, ENNReal.edist_eq_max,
      max_eq_left (by rw [tsub_eq_zero_of_le h21]; exact bot_le)]

/-- **Exact symmetric-difference product-measure identity**: for measurable `g₁, g₂ : X → ℝ≥0∞`
(including `∞` values) and measurable `W : Set X`, the `μ.prod volume`-mass of
`(intensitySubgraph g₁ ∆ intensitySubgraph g₂) ∩ Prod.fst ⁻¹' W` equals
`∫⁻ x in W, edist (g₁ x) (g₂ x) ∂μ`. -/
theorem measure_prod_volume_symmDiff_intensitySubgraph_inter (μ : Measure X)
    {g₁ g₂ : X → ℝ≥0∞} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    {W : Set X} (hW : MeasurableSet W) :
    (μ.prod (volume : Measure ℝ))
      ((intensitySubgraph g₁ ∆ intensitySubgraph g₂) ∩ Prod.fst ⁻¹' W) =
      ∫⁻ x in W, edist (g₁ x) (g₂ x) ∂μ := by
  have hm := ((measurableSet_intensitySubgraph hg₁).symmDiff
    (measurableSet_intensitySubgraph hg₂)).inter (measurable_fst hW)
  rw [Measure.prod_apply hm, ← lintegral_indicator hW]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ W
  · have hpre : Prod.mk x ⁻¹' ((intensitySubgraph g₁ ∆ intensitySubgraph g₂) ∩ Prod.fst ⁻¹' W) =
        {t : ℝ | 0 < t ∧ ENNReal.ofReal t ≤ g₁ x} ∆
          {t : ℝ | 0 < t ∧ ENNReal.ofReal t ≤ g₂ x} := by ext t; simp [symmDiff_def, hx]
    rw [hpre, volume_symmDiff_setOf_pos_and_ofReal_le, indicator_of_mem hx]
  · have hpre : Prod.mk x ⁻¹' ((intensitySubgraph g₁ ∆ intensitySubgraph g₂) ∩ Prod.fst ⁻¹' W) =
        ∅ := by ext t; simp [hx]
    rw [hpre, measure_empty, indicator_of_notMem hx]

/-- Half-line version of `measure_prod_volume_symmDiff_intensitySubgraph_inter` for
`μ.prod (volume.restrict (Set.Ioi 0))`. -/
theorem measure_prod_restrict_Ioi_symmDiff_intensitySubgraph_inter (μ : Measure X)
    {g₁ g₂ : X → ℝ≥0∞} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    {W : Set X} (hW : MeasurableSet W) :
    (μ.prod ((volume : Measure ℝ).restrict (Ioi 0)))
      ((intensitySubgraph g₁ ∆ intensitySubgraph g₂) ∩ Prod.fst ⁻¹' W) =
      ∫⁻ x in W, edist (g₁ x) (g₂ x) ∂μ := by
  have hm := ((measurableSet_intensitySubgraph hg₁).symmDiff
    (measurableSet_intensitySubgraph hg₂)).inter (measurable_fst hW)
  rw [Measure.prod_apply hm, ← measure_prod_volume_symmDiff_intensitySubgraph_inter μ hg₁ hg₂ hW,
    Measure.prod_apply hm]
  exact lintegral_congr fun x ↦ Measure.restrict_eq_self _ fun t ht ↦
    ht.1.elim (fun h1 ↦ h1.1.1) (fun h2 ↦ h2.1.1)

/-- Pathwise equality criterion: if `Ξ` assigns zero mass to
`(intensitySubgraph g₁ ∆ intensitySubgraph g₂) ∩ Prod.fst ⁻¹' W`, then `subgraphMeasure g₁ Ξ` and
`subgraphMeasure g₂ Ξ` have equal restrictions to `W`. -/
theorem subgraphMeasure_restrict_eq_of_measure_symmDiff_eq_zero
    {g₁ g₂ : X → ℝ≥0∞} {W : Set X} (hW : MeasurableSet W) {Ξ : Measure (X × ℝ)}
    (h0 : Ξ ((intensitySubgraph g₁ ∆ intensitySubgraph g₂) ∩ Prod.fst ⁻¹' W) = 0) :
    (subgraphMeasure g₁ Ξ).restrict W = (subgraphMeasure g₂ Ξ).restrict W := by
  ext B hB
  rw [Measure.restrict_apply hB, Measure.restrict_apply hB,
    subgraphMeasure_apply (hB.inter hW), subgraphMeasure_apply (hB.inter hW)]
  refine measure_congr (ae_iff.mpr (measure_mono_null (fun p hp ↦ ?_) h0))
  change ¬ (p ∈ Prod.fst ⁻¹' (B ∩ W) ∩ intensitySubgraph g₁ ↔
    p ∈ Prod.fst ⁻¹' (B ∩ W) ∩ intensitySubgraph g₂) at hp
  by_cases h1 : p ∈ Prod.fst ⁻¹' (B ∩ W) ∩ intensitySubgraph g₁
  · have h2 : p ∉ Prod.fst ⁻¹' (B ∩ W) ∩ intensitySubgraph g₂ :=
      fun h2 ↦ hp ⟨fun _ ↦ h2, fun _ ↦ h1⟩
    exact ⟨Or.inl ⟨h1.2, fun hg2 ↦ h2 ⟨h1.1, hg2⟩⟩, h1.1.2⟩
  · have h2 : p ∈ Prod.fst ⁻¹' (B ∩ W) ∩ intensitySubgraph g₂ := by
      by_contra h2; exact hp ⟨fun h ↦ (h1 h).elim, fun h ↦ (h2 h).elim⟩
    exact ⟨Or.inr ⟨h2.2, fun hg1 ↦ h1 ⟨h2.1, hg1⟩⟩, h2.1.2⟩

end SubgraphMeasurable

end ProbabilityTheory

/-! ### Kurtz–Kingman Poisson subgraph coupling and exact discrepancy bounds -/

namespace ENNReal

/-- The elementary inequality `1 - exp(-x) ≤ x` on `ℝ≥0∞`, including `x = ∞`. -/
theorem one_sub_expNeg_le (x : ℝ≥0∞) : 1 - (ENNReal.expNeg x : ℝ≥0∞) ≤ x := by
  cases x with
  | top => simp
  | coe r =>
    rw [ENNReal.expNeg_coe]
    have h0 : 0 ≤ Real.exp (-(r : ℝ)) := (Real.exp_pos _).le
    have hsub : 1 - (Real.toNNReal (Real.exp (-(r : ℝ))) : ℝ≥0∞) =
        ENNReal.ofReal (1 - Real.exp (-(r : ℝ))) := by
      rw [ENNReal.ofReal_sub 1 h0, ENNReal.ofReal_one, ENNReal.ofReal]
    rw [hsub, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-(r : ℝ))])

end ENNReal

namespace TauCeti.Probability

section ExpNegHelpers

private lemma prm_measure_ne_zero_eq {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    (h : IsPoissonRandomMeasure P N Λ) {A : Set X} (hA : MeasurableSet A) :
    P {ω | N ω A ≠ 0} = 1 - (ENNReal.expNeg (Λ A) : ℝ≥0∞) := by
  let := h.isProbabilityMeasure
  have hm : MeasurableSet {ω | N ω A = 0} :=
    measurableSet_eq_fun ((Measure.measurable_coe hA).comp h.measurable) measurable_const
  change P {ω | N ω A = 0}ᶜ = _
  rw [measure_compl hm (measure_ne_top P _), measure_univ,
    ← Measure.voidProb_def, h.voidProb_eq hA]

end ExpNegHelpers

section KurtzKingman

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {Ξ : Ω → Measure (X × ℝ)} {μ : Measure X}

/-- **Kurtz–Kingman subgraph coupling (`μ.prod volume`)**: if `Ξ` is a Poisson random measure with
intensity `μ.prod volume` and `g : X → ℝ≥0∞` is measurable, then `ω ↦ subgraphMeasure g (Ξ ω)` is a
Poisson random measure with intensity `μ.withDensity g`. -/
theorem IsPoissonRandomMeasure.subgraphMeasure_of_prod_volume
    (hΞ : IsPoissonRandomMeasure P Ξ (μ.prod (volume : Measure ℝ)))
    {g : X → ℝ≥0∞} (hg : Measurable g) :
    IsPoissonRandomMeasure P (fun ω ↦ subgraphMeasure g (Ξ ω)) (μ.withDensity g) := by
  have hint := subgraphMeasure_prod_volume μ hg
  simpa only [subgraphMeasure_def] using
    hint ▸ (hΞ.restrict (measurableSet_intensitySubgraph hg)).map measurable_fst

/-- **Kurtz–Kingman subgraph coupling (`μ.prod (volume.restrict (Set.Ioi 0))`)**: if `Ξ` is a
Poisson random measure with half-space product intensity `μ.prod (volume.restrict (Set.Ioi 0))` and
`g : X → ℝ≥0∞` is measurable, then `ω ↦ subgraphMeasure g (Ξ ω)` is a Poisson random measure with
intensity `μ.withDensity g`. -/
theorem IsPoissonRandomMeasure.subgraphMeasure_of_prod_restrict_Ioi
    (hΞ : IsPoissonRandomMeasure P Ξ (μ.prod ((volume : Measure ℝ).restrict (Ioi 0))))
    {g : X → ℝ≥0∞} (hg : Measurable g) :
    IsPoissonRandomMeasure P (fun ω ↦ subgraphMeasure g (Ξ ω)) (μ.withDensity g) := by
  have hint := subgraphMeasure_prod_restrict_Ioi μ hg
  simpa only [subgraphMeasure_def] using
    hint ▸ (hΞ.restrict (measurableSet_intensitySubgraph hg)).map measurable_fst

/-- Exact void-complement formula for the ambient Poisson random measure on the symmetric
difference of two intensity subgraphs over `W`. -/
theorem IsPoissonRandomMeasure.measure_symmDiff_intensitySubgraph_ne_zero
    (hΞ : IsPoissonRandomMeasure P Ξ (μ.prod (volume : Measure ℝ)))
    {g₁ g₂ : X → ℝ≥0∞} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    {W : Set X} (hW : MeasurableSet W) :
    P {ω | Ξ ω ((intensitySubgraph g₁ ∆ intensitySubgraph g₂) ∩ Prod.fst ⁻¹' W) ≠ 0} =
      1 - (ENNReal.expNeg (∫⁻ x in W, edist (g₁ x) (g₂ x) ∂μ) : ℝ≥0∞) := by
  have hm := ((measurableSet_intensitySubgraph hg₁).symmDiff
    (measurableSet_intensitySubgraph hg₂)).inter (measurable_fst hW)
  rw [prm_measure_ne_zero_eq hΞ hm,
    measure_prod_volume_symmDiff_intensitySubgraph_inter μ hg₁ hg₂ hW]

/-- **Sharp exponential window-discrepancy bound (`μ.prod volume`)**: for any measurable
`g₁, g₂ : X → ℝ≥0∞` and measurable `W : Set X`,
`P {ω | (subgraphMeasure g₁ (Ξ ω)).restrict W ≠ (subgraphMeasure g₂ (Ξ ω)).restrict W}` is at most
`1 - ENNReal.expNeg (∫⁻ x in W, edist (g₁ x) (g₂ x) ∂μ)`. -/
theorem IsPoissonRandomMeasure.measure_subgraphMeasure_restrict_ne_le_one_sub_expNeg
    (hΞ : IsPoissonRandomMeasure P Ξ (μ.prod (volume : Measure ℝ)))
    {g₁ g₂ : X → ℝ≥0∞} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    {W : Set X} (hW : MeasurableSet W) :
    P {ω | (subgraphMeasure g₁ (Ξ ω)).restrict W ≠ (subgraphMeasure g₂ (Ξ ω)).restrict W} ≤
      1 - (ENNReal.expNeg (∫⁻ x in W, edist (g₁ x) (g₂ x) ∂μ) : ℝ≥0∞) := by
  rw [← hΞ.measure_symmDiff_intensitySubgraph_ne_zero hg₁ hg₂ hW]
  exact measure_mono fun ω hne h0 ↦
    hne (subgraphMeasure_restrict_eq_of_measure_symmDiff_eq_zero hW h0)

/-- Linear `L¹` window-discrepancy bound (`μ.prod volume`). -/
theorem IsPoissonRandomMeasure.measure_subgraphMeasure_restrict_ne_le
    (hΞ : IsPoissonRandomMeasure P Ξ (μ.prod (volume : Measure ℝ)))
    {g₁ g₂ : X → ℝ≥0∞} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    {W : Set X} (hW : MeasurableSet W) :
    P {ω | (subgraphMeasure g₁ (Ξ ω)).restrict W ≠ (subgraphMeasure g₂ (Ξ ω)).restrict W} ≤
      ∫⁻ x in W, edist (g₁ x) (g₂ x) ∂μ :=
  (hΞ.measure_subgraphMeasure_restrict_ne_le_one_sub_expNeg hg₁ hg₂ hW).trans
    (ENNReal.one_sub_expNeg_le _)

/-- **Sharp exponential window-discrepancy bound (`μ.prod (volume.restrict (Set.Ioi 0))`)**. -/
theorem IsPoissonRandomMeasure.measure_subgraphMeasure_restrict_Ioi_ne_le_one_sub_expNeg
    (hΞ : IsPoissonRandomMeasure P Ξ (μ.prod ((volume : Measure ℝ).restrict (Ioi 0))))
    {g₁ g₂ : X → ℝ≥0∞} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    {W : Set X} (hW : MeasurableSet W) :
    P {ω | (subgraphMeasure g₁ (Ξ ω)).restrict W ≠ (subgraphMeasure g₂ (Ξ ω)).restrict W} ≤
      1 - (ENNReal.expNeg (∫⁻ x in W, edist (g₁ x) (g₂ x) ∂μ) : ℝ≥0∞) := by
  have hm := ((measurableSet_intensitySubgraph hg₁).symmDiff
    (measurableSet_intensitySubgraph hg₂)).inter (measurable_fst hW)
  calc
    P {ω | (subgraphMeasure g₁ (Ξ ω)).restrict W ≠ (subgraphMeasure g₂ (Ξ ω)).restrict W}
      ≤ P {ω | Ξ ω ((intensitySubgraph g₁ ∆ intensitySubgraph g₂) ∩ Prod.fst ⁻¹' W) ≠ 0} :=
        measure_mono fun ω hne h0 ↦
          hne (subgraphMeasure_restrict_eq_of_measure_symmDiff_eq_zero hW h0)
    _ = 1 - (ENNReal.expNeg (∫⁻ x in W, edist (g₁ x) (g₂ x) ∂μ) : ℝ≥0∞) := by
        rw [prm_measure_ne_zero_eq hΞ hm,
          measure_prod_restrict_Ioi_symmDiff_intensitySubgraph_inter μ hg₁ hg₂ hW]

/-- Linear `L¹` window-discrepancy bound (`μ.prod (volume.restrict (Set.Ioi 0))`). -/
theorem IsPoissonRandomMeasure.measure_subgraphMeasure_restrict_Ioi_ne_le
    (hΞ : IsPoissonRandomMeasure P Ξ (μ.prod ((volume : Measure ℝ).restrict (Ioi 0))))
    {g₁ g₂ : X → ℝ≥0∞} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    {W : Set X} (hW : MeasurableSet W) :
    P {ω | (subgraphMeasure g₁ (Ξ ω)).restrict W ≠ (subgraphMeasure g₂ (Ξ ω)).restrict W} ≤
      ∫⁻ x in W, edist (g₁ x) (g₂ x) ∂μ :=
  (hΞ.measure_subgraphMeasure_restrict_Ioi_ne_le_one_sub_expNeg hg₁ hg₂ hW).trans
    (ENNReal.one_sub_expNeg_le _)

/-- Window-discrepancy bound specialized to real nonnegative measurable densities
`f₁, f₂ : X → ℝ` with `f₁ - f₂` integrable on `W`. -/
theorem IsPoissonRandomMeasure.measure_subgraphMeasure_restrict_ne_le_ofReal
    (hΞ : IsPoissonRandomMeasure P Ξ (μ.prod (volume : Measure ℝ)))
    {f₁ f₂ : X → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₁_nn : ∀ x, 0 ≤ f₁ x) (hf₂_nn : ∀ x, 0 ≤ f₂ x)
    {W : Set X} (hW : MeasurableSet W) (hint : IntegrableOn (fun x ↦ f₁ x - f₂ x) W μ) :
    P {ω | (subgraphMeasure (fun x ↦ ENNReal.ofReal (f₁ x)) (Ξ ω)).restrict W ≠
        (subgraphMeasure (fun x ↦ ENNReal.ofReal (f₂ x)) (Ξ ω)).restrict W} ≤
      ENNReal.ofReal (∫ x in W, |f₁ x - f₂ x| ∂μ) := by
  refine (hΞ.measure_subgraphMeasure_restrict_ne_le
    hf₁.ennreal_ofReal hf₂.ennreal_ofReal hW).trans_eq ?_
  rw [lintegral_congr (g := fun x ↦ ENNReal.ofReal |f₁ x - f₂ x|) fun x ↦ by
      rw [ENNReal.ofReal_eq_coe_nnreal (hf₁_nn x), ENNReal.ofReal_eq_coe_nnreal (hf₂_nn x),
        ENNReal.edist_coe, edist_dist, NNReal.dist_eq]; rfl,
    ofReal_integral_eq_lintegral_ofReal hint.abs (ae_of_all _ fun _ ↦ abs_nonneg _)]

end KurtzKingman

end TauCeti.Probability
