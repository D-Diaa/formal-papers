module

public import PaperLib.Probability.LevyProcess.StableTubeSupport

import Mathlib.Analysis.Subadditive
import TauCeti.Probability.Distributions.Stable.Support
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.Law

/-!
# Small-Deviation Strip Exit Rate for Strictly `α`-Stable Lévy Processes

This module establishes pathwise `α`-self-similarity, intensity scaling, Markov renewal
identities, exact submultiplicativity, and the existence, strict positivity, and scaling laws of
the small-deviation strip exit-rate constant `C_*(α, c₀) ∈ (0, ∞)` for the canonical strictly
`α`-stable spectrally one-sided Lévy processes (`1 < α < 2`, `c₀ > 0`), building on
`PaperLib.Probability.LevyProcess.StableTubeSupport`.

## Main declarations

- `strictlyAlphaStableLaw_strip_scale`, `strictlyAlphaStableLaw_strip_scale_c0`
- `stableStripSupProb`, `stableStripSupProb_zero`, `stableStripSupProb_antitoneOn`,
  `stableStripSupProb_add_le`, `stableStripSupProb_one_lt_one`
- `stableExitRate`, `stableExitRate_pos`, `stableExitRate_eq_mul_one`
- `tendsto_neg_div_log_stableStripSupProb`,
  `tendsto_neg_div_log_strictlyAlphaStablePosProcess_strip_half`,
  `tendsto_neg_div_log_strictlyAlphaStablePosProcess_strip`,
  `tendsto_neg_div_log_strictlyAlphaStableNegProcess_strip_half`,
  `tendsto_neg_div_log_strictlyAlphaStableNegProcess_strip`,
  `exists_stableExitRate_three_halves`
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open TauCeti.Probability (stableLevyMeasure stableLevyDensity stableMeasure
  IsPoissonRandomMeasure)
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace ProbabilityTheory

section TimeShiftAndScaling

private theorem lintegral_Ioi_pow_lt_top_of_good_local {α c₀ : ℝ} {ω : Measure (ℝ × ℝ)}
    (hω : ω ∈ alphaStableGoodSet α c₀) (m N : ℕ) :
    ∫⁻ p in Ioc (0 : ℝ) N ×ˢ Ioi ((2 : ℝ)⁻¹ ^ m), ENNReal.ofReal p.2 ∂ω < ∞ := by
  induction m with
  | zero => simpa using hω.2.1 N
  | succ k ih =>
    have hsplit : Ioi ((2 : ℝ)⁻¹ ^ (k + 1)) = alphaStableDyadicBand k ∪ Ioi ((2 : ℝ)⁻¹ ^ k) := by
      rw [alphaStableDyadicBand_def, Ioc_union_Ioi_eq_Ioi (pow_le_pow_of_le_one (by positivity)
        (by norm_num) (Nat.le_succ k))]
    rw [hsplit, prod_union, lintegral_union (measurableSet_Ioc.prod measurableSet_Ioi)
      (Set.disjoint_prod.mpr (Or.inr (disjoint_left.mpr fun _ h1 h2 ↦
        not_lt_of_ge (by rw [alphaStableDyadicBand_def] at h1; exact h1.2) h2)))]
    exact ENNReal.add_lt_top.mpr ⟨hω.1 k N, ih⟩

private theorem measurableSet_prod_strip (α c₀ r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    MeasurableSet {p : ℝ × Measure (ℝ × ℝ) |
      ∀ s ∈ Icc (0 : ℝ) t, |p.1 + strictlyAlphaStablePosProcess α c₀ s p.2| ≤ r} := by
  have heq : {p : ℝ × Measure (ℝ × ℝ) |
      ∀ s ∈ Icc (0 : ℝ) t, |p.1 + strictlyAlphaStablePosProcess α c₀ s p.2| ≤ r} =
      {p : ℝ × Measure (ℝ × ℝ) | ∀ q : ℚ, (q : ℝ) ∈ Icc (0 : ℝ) t →
        |p.1 + strictlyAlphaStablePosProcess α c₀ q p.2| ≤ r} ∩
      {p : ℝ × Measure (ℝ × ℝ) | |p.1 + strictlyAlphaStablePosProcess α c₀ t p.2| ≤ r} := by
    ext ⟨y, ω⟩
    have hiff := forall_Icc_le_iff_rat_and_right
      (x := fun s ↦ strictlyAlphaStablePosProcess α c₀ s ω)
      (isSpectrallyPositivePath_strictlyAlphaStablePosProcess α c₀ ω).1 ht
      (continuousOn_const (c := -r - y)) (continuousOn_const (c := r - y))
    simp only [mem_inter_iff, mem_ofPred_eq, abs_le]
    simpa [le_sub_iff_add_le', sub_le_iff_le_add', add_comm, neg_le_iff_add_nonneg] using hiff
  rw [heq]
  have hm (u : ℝ) : Measurable (fun p : ℝ × Measure (ℝ × ℝ) ↦
      |p.1 + strictlyAlphaStablePosProcess α c₀ u p.2|) :=
    continuous_abs.measurable.comp
      (measurable_fst.add ((measurable_strictlyAlphaStablePosProcess α c₀ u).comp measurable_snd))
  refine MeasurableSet.inter ?_ (measurableSet_le (hm t) measurable_const)
  simp only [ofPred_forall]
  exact .iInter fun q ↦ .iInter fun _ ↦ measurableSet_le (hm q) measurable_const

private theorem map_volume_restrict_Ioi_mul {a : ℝ} (ha : 0 < a) :
    (volume.restrict (Ioi (0 : ℝ))).map (fun t : ℝ ↦ a * t) =
      ENNReal.ofReal a⁻¹ • volume.restrict (Ioi (0 : ℝ)) := by
  ext A hA
  rw [Measure.map_apply (measurable_const_mul a) hA,
    Measure.restrict_apply ((measurable_const_mul a) hA), smul_apply, smul_eq_mul,
    Measure.restrict_apply hA]
  have hpre : (fun t : ℝ ↦ a * t) ⁻¹' A ∩ Ioi 0 = (fun t : ℝ ↦ a * t) ⁻¹' (A ∩ Ioi 0) := by
    ext t; simp only [mem_inter_iff, mem_preimage, mem_Ioi]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, mul_pos ha h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, pos_of_mul_pos_right h2 ha.le⟩⟩
  rw [hpre, ← Measure.map_apply (measurable_const_mul a) (hA.inter measurableSet_Ioi),
    Real.map_volume_mul_left ha.ne', abs_of_pos (inv_pos.mpr ha), smul_apply, smul_eq_mul]

private theorem lintegral_map_prod_mul {a b t ε : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ω : Measure (ℝ × ℝ)) :
    ∫⁻ p in Ioc (0 : ℝ) (a * t) ×ˢ Ioi (b * ε), ENNReal.ofReal p.2
      ∂(ω.map (Prod.map (fun u : ℝ ↦ a * u) (fun x : ℝ ↦ b * x))) =
      ENNReal.ofReal b * ∫⁻ p in Ioc (0 : ℝ) t ×ˢ Ioi ε, ENNReal.ofReal p.2 ∂ω := by
  have hm : Measurable (Prod.map (fun u : ℝ ↦ a * u) (fun x : ℝ ↦ b * x)) :=
    (measurable_const_mul a).prodMap (measurable_const_mul b)
  have hf : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2) :=
    ENNReal.measurable_ofReal.comp measurable_snd
  rw [← lintegral_indicator (measurableSet_Ioc.prod measurableSet_Ioi),
    lintegral_map (hf.indicator (measurableSet_Ioc.prod measurableSet_Ioi)) hm,
    ← lintegral_indicator (measurableSet_Ioc.prod measurableSet_Ioi),
    ← lintegral_const_mul _ (hf.indicator (measurableSet_Ioc.prod measurableSet_Ioi))]
  refine lintegral_congr fun ⟨s, x⟩ ↦ ?_
  have hmem : Prod.map (fun u ↦ a * u) (fun y ↦ b * y) (s, x) ∈
      Ioc (0 : ℝ) (a * t) ×ˢ Ioi (b * ε) ↔ (s, x) ∈ Ioc (0 : ℝ) t ×ˢ Ioi ε := by
    simp only [Prod.map_apply, mem_prod, mem_Ioc, mem_Ioi]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨pos_of_mul_pos_right h1 ha.le, le_of_mul_le_mul_left h2 ha⟩,
        lt_of_mul_lt_mul_left h3 hb.le⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨mul_pos ha h1, mul_le_mul_of_nonneg_left h2 ha.le⟩,
        mul_lt_mul_of_pos_left h3 hb⟩⟩
  by_cases h : (s, x) ∈ Ioc (0 : ℝ) t ×ˢ Ioi ε
  · rw [indicator_of_mem (hmem.mpr h), indicator_of_mem h, Prod.map_apply, ENNReal.ofReal_mul hb.le]
  · rw [indicator_of_notMem (mt hmem.mp h), indicator_of_notMem h, mul_zero]

private def timeShiftMap (s : ℝ) : ℝ × ℝ → ℝ × ℝ := Prod.map (fun t ↦ t - s) id

private def timeShiftPRM (s : ℝ) (ω : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  (ω.restrict (Ioi s ×ˢ univ)).map (timeShiftMap s)

private lemma measurable_restrict_set {X : Type*} [MeasurableSpace X] {s : Set X}
    (hs : MeasurableSet s) : Measurable (fun ω : Measure X ↦ ω.restrict s) :=
  Measure.measurable_measure.mpr fun A hA ↦ by
    simpa only [Measure.restrict_apply hA, comp_apply] using Measure.measurable_coe (hA.inter hs)

private theorem measurable_timeShiftPRM (s : ℝ) : Measurable (timeShiftPRM s) :=
  (Measure.measurable_map _ ((measurable_id.sub measurable_const).prodMap measurable_id)).comp
    (measurable_restrict_set (measurableSet_Ioi.prod .univ))

private theorem measurePreserving_timeShiftPRM {α c₀ s : ℝ} (hs : 0 ≤ s) :
    MeasurePreserving (timeShiftPRM s) (strictlyAlphaStableLaw α c₀)
      (strictlyAlphaStableLaw α c₀) := by
  have hm1 : Measurable (fun t : ℝ ↦ t - s) := measurable_id.sub measurable_const
  have hint : ((strictlyAlphaStableIntensity α c₀).restrict (Ioi s ×ˢ univ)).map
      (timeShiftMap s) = strictlyAlphaStableIntensity α c₀ := by
    rw [strictlyAlphaStableIntensity_def, ← Measure.restrict_prod_eq_prod_univ,
      Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioi, max_eq_left hs,
      timeShiftMap, ← Measure.map_prod_map _ _ hm1 measurable_id, Measure.map_id]
    congr 1; ext A hA
    rw [Measure.map_apply hm1 hA, Measure.restrict_apply (hm1 hA), Measure.restrict_apply hA]
    have hpre : (fun t : ℝ ↦ t - s) ⁻¹' A ∩ Ioi s = (fun t : ℝ ↦ t + (-s)) ⁻¹' (A ∩ Ioi 0) := by
      ext t; simp only [mem_inter_iff, mem_preimage, mem_Ioi, sub_eq_add_neg]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩
    rw [hpre, measure_preimage_add_right]
  have hprm : IsPoissonRandomMeasure (strictlyAlphaStableLaw α c₀) (timeShiftPRM s)
      (strictlyAlphaStableIntensity α c₀) := by
    rw [← hint]
    exact ((isPRM_strictlyAlphaStableLaw α c₀).restrict (measurableSet_Ioi.prod .univ)).map
      (hm1.prodMap measurable_id)
  exact ⟨measurable_timeShiftPRM s, by
    simpa only [Measure.map_id] using
      (hprm.identDistrib (isPRM_strictlyAlphaStableLaw α c₀)).map_eq⟩

private theorem indepFun_restrict_Ioc_timeShiftPRM (α c₀ s : ℝ) :
    IndepFun (fun ω : Measure (ℝ × ℝ) ↦ ω.restrict (Ioc 0 s ×ˢ univ)) (timeShiftPRM s)
      (strictlyAlphaStableLaw α c₀) :=
  ((isPRM_strictlyAlphaStableLaw α c₀).indepFun_restrict (measurableSet_Ioc.prod .univ)
    (measurableSet_Ioi.prod .univ) (Set.disjoint_prod.mpr (Or.inl (disjoint_left.mpr fun _ h1 h2 ↦
      not_lt_of_ge h1.2 h2)))).comp measurable_id
    (Measure.measurable_map _ ((measurable_id.sub measurable_const).prodMap measurable_id))

private theorem ae_strictlyAlphaStablePosProcess_add_eq {α c₀ s : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀) (hs : 0 ≤ s) :
    ∀ᵐ ω ∂strictlyAlphaStableLaw α c₀, ∀ v : ℝ, 0 ≤ v →
      strictlyAlphaStablePosProcess α c₀ (s + v) ω -
        strictlyAlphaStablePosProcess α c₀ s ω =
      strictlyAlphaStablePosProcess α c₀ v (timeShiftPRM s ω) := by
  filter_upwards [ae_alphaStableGoodSet hα1 hα2 hc₀,
    (measurePreserving_timeShiftPRM hs).quasiMeasurePreserving.ae
      (ae_alphaStableGoodSet hα1 hα2 hc₀)] with ω hω1 hω2 v hv
  obtain ⟨N, hN⟩ := exists_nat_ge (s + v)
  have hlim1 := tendstoUniformlyOn_prmCompBand_Ioi_strictlyAlphaStablePosProcess hα1 hα2 hc₀ hω1 N
  have hlim2 := tendstoUniformlyOn_prmCompBand_Ioi_strictlyAlphaStablePosProcess hα1 hα2 hc₀ hω2 N
  refine tendsto_nhds_unique ((hlim1.tendsto_at ⟨by linarith, hN⟩).sub
    (hlim1.tendsto_at ⟨hs, by linarith⟩)) ((hlim2.tendsto_at ⟨hv, by linarith⟩).congr fun n ↦ ?_)
  have hlint : ∫⁻ p in Ioc (0 : ℝ) v ×ˢ Ioi ((2 : ℝ)⁻¹ ^ n), ENNReal.ofReal p.2
      ∂(timeShiftPRM s ω) =
      ∫⁻ p in Ioc s (s + v) ×ˢ Ioi ((2 : ℝ)⁻¹ ^ n), ENNReal.ofReal p.2 ∂ω := by
    have hf : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2) :=
      ENNReal.measurable_ofReal.comp measurable_snd
    rw [timeShiftPRM, ← lintegral_indicator (measurableSet_Ioc.prod measurableSet_Ioi),
      lintegral_map (hf.indicator (measurableSet_Ioc.prod measurableSet_Ioi))
        (show Measurable (timeShiftMap s) from
          (measurable_id.sub measurable_const).prodMap measurable_id),
      ← lintegral_indicator (measurableSet_Ioi.prod .univ),
      ← lintegral_indicator (measurableSet_Ioc.prod measurableSet_Ioi)]
    refine lintegral_congr fun ⟨t, x⟩ ↦ ?_
    by_cases h : (t, x) ∈ Ioc s (s + v) ×ˢ Ioi ((2 : ℝ)⁻¹ ^ n)
    · rw [indicator_of_mem (show (t, x) ∈ Ioi s ×ˢ (univ : Set ℝ) from ⟨h.1.1, trivial⟩),
        indicator_of_mem (show timeShiftMap s (t, x) ∈ Ioc (0 : ℝ) v ×ˢ Ioi ((2 : ℝ)⁻¹ ^ n) from
          ⟨⟨sub_pos.mpr h.1.1, sub_le_iff_le_add'.mpr h.1.2⟩, h.2⟩), indicator_of_mem h]; rfl
    · rw [indicator_of_notMem h]
      by_cases h1 : (t, x) ∈ Ioi s ×ˢ (univ : Set ℝ)
      · rw [indicator_of_mem h1, indicator_of_notMem fun (hm2 : timeShiftMap s (t, x) ∈
            Ioc (0 : ℝ) v ×ˢ Ioi ((2 : ℝ)⁻¹ ^ n)) ↦
          h ⟨⟨h1.1, by have hle : t - s ≤ v := hm2.1.2; linarith⟩, hm2.2⟩]
      · rw [indicator_of_notMem h1]
  have hfin_sv : ∫⁻ p in Ioc (0 : ℝ) (s + v) ×ˢ Ioi ((2 : ℝ)⁻¹ ^ n), ENNReal.ofReal p.2 ∂ω ≠ ∞ :=
    ((lintegral_mono_set (μ := ω) (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2)
      (Set.prod_mono (Ioc_subset_Ioc_right hN) Subset.rfl)).trans_lt
      (lintegral_Ioi_pow_lt_top_of_good_local hω1 n N)).ne
  have hsplit : ∫⁻ p in Ioc (0 : ℝ) (s + v) ×ˢ Ioi ((2 : ℝ)⁻¹ ^ n), ENNReal.ofReal p.2 ∂ω =
      (∫⁻ p in Ioc (0 : ℝ) s ×ˢ Ioi ((2 : ℝ)⁻¹ ^ n), ENNReal.ofReal p.2 ∂ω) +
      (∫⁻ p in Ioc s (s + v) ×ˢ Ioi ((2 : ℝ)⁻¹ ^ n), ENNReal.ofReal p.2 ∂ω) := by
    rw [← lintegral_union (measurableSet_Ioc.prod measurableSet_Ioi)
      (Set.disjoint_prod.mpr (Or.inl (disjoint_left.mpr fun _ (h1 : _ ∈ Ioc _ _)
        (h2 : _ ∈ Ioc _ _) ↦ not_lt_of_ge h1.2 h2.1))),
      ← union_prod, Ioc_union_Ioc_eq_Ioc hs (by linarith)]
  have hfin1 : ∫⁻ p in Ioc (0 : ℝ) s ×ˢ Ioi ((2 : ℝ)⁻¹ ^ n), ENNReal.ofReal p.2 ∂ω ≠ ∞ :=
    ne_top_of_le_ne_top hfin_sv (by rw [hsplit]; exact le_self_add)
  have hfin2 : ∫⁻ p in Ioc s (s + v) ×ˢ Ioi ((2 : ℝ)⁻¹ ^ n), ENNReal.ofReal p.2 ∂ω ≠ ∞ :=
    ne_top_of_le_ne_top hfin_sv (by rw [hsplit]; exact le_add_self)
  simp only [prmCompBand_def, hv, hs, add_nonneg hs hv, ↓reduceIte, hlint, hsplit]
  rw [ENNReal.toReal_add hfin1 hfin2]; ring

private def prmTruncLimit (α c₀ u : ℝ) (μ : Measure (ℝ × ℝ)) : ℝ :=
  limUnder atTop fun n ↦
    prmCompBand (strictlyAlphaStableLevyMeasure α c₀) (Ioi ((2 : ℝ)⁻¹ ^ n)) u μ

private theorem measurable_prmTruncLimit (α c₀ u : ℝ) : Measurable (prmTruncLimit α c₀ u) :=
  (StronglyMeasurable.limUnder fun _ ↦
    (measurable_prmCompBand measurableSet_Ioi u).stronglyMeasurable).measurable

private theorem prmTruncLimit_restrict_eq {α c₀ s u : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀)
    {ω : Measure (ℝ × ℝ)} (hω : ω ∈ alphaStableGoodSet α c₀) (hu0 : 0 ≤ u) (hus : u ≤ s) :
    prmTruncLimit α c₀ u (ω.restrict (Ioc 0 s ×ˢ univ)) =
      strictlyAlphaStablePosProcess α c₀ u ω := by
  obtain ⟨N, hN⟩ := exists_nat_ge s
  refine ((tendstoUniformlyOn_prmCompBand_Ioi_strictlyAlphaStablePosProcess hα1 hα2 hc₀ hω
    N).tendsto_at ⟨hu0, hus.trans hN⟩ |>.congr fun n ↦ ?_).limUnder_eq
  simp only [prmCompBand_def, hu0, ↓reduceIte]; congr 2
  rw [Measure.restrict_restrict (measurableSet_Ioc.prod measurableSet_Ioi), Set.prod_inter_prod,
    inter_univ, inter_eq_left.mpr (Ioc_subset_Ioc_right hus)]

private theorem strictlyAlphaStableLaw_markov_tonelli {α c₀ s : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀) (hs : 0 ≤ s)
    (x r : ℝ) {H : Set ℝ} (hH : MeasurableSet H)
    {Q : ℝ → Measure (ℝ × ℝ) → Prop} (hQ : MeasurableSet {p : ℝ × Measure (ℝ × ℝ) | Q p.1 p.2}) :
    strictlyAlphaStableLaw α c₀ {ω | (∀ u ∈ Icc (0 : ℝ) s,
        |x + strictlyAlphaStablePosProcess α c₀ u ω| ≤ r) ∧
        strictlyAlphaStablePosProcess α c₀ s ω ∈ H ∧
        Q (x + strictlyAlphaStablePosProcess α c₀ s ω) (timeShiftPRM s ω)} =
      ∫⁻ ω in {ω | (∀ u ∈ Icc (0 : ℝ) s,
          |x + strictlyAlphaStablePosProcess α c₀ u ω| ≤ r) ∧
          strictlyAlphaStablePosProcess α c₀ s ω ∈ H},
        strictlyAlphaStableLaw α c₀ {ω' | Q (x + strictlyAlphaStablePosProcess α c₀ s ω) ω'}
        ∂strictlyAlphaStableLaw α c₀ := by
  let P := strictlyAlphaStableLaw α c₀
  let M₁ : Measure (ℝ × ℝ) → Measure (ℝ × ℝ) := fun ω ↦ ω.restrict (Ioc 0 s ×ˢ univ)
  let M₂ : Measure (ℝ × ℝ) → Measure (ℝ × ℝ) := timeShiftPRM s
  have hM₁m : Measurable M₁ := measurable_restrict_set (measurableSet_Ioc.prod .univ)
  have hM₂m : Measurable M₂ := measurable_timeShiftPRM s
  let A₁ : Set (Measure (ℝ × ℝ)) :=
    {μ | ∀ q : ℚ, (q : ℝ) ∈ Icc (0 : ℝ) s → |x + prmTruncLimit α c₀ q μ| ≤ r} ∩
      ({μ | |x + prmTruncLimit α c₀ s μ| ≤ r} ∩ {μ | prmTruncLimit α c₀ s μ ∈ H})
  have hA₁m : MeasurableSet A₁ := by
    refine MeasurableSet.inter ?_ ((measurableSet_le (continuous_abs.measurable.comp
      (measurable_const.add (measurable_prmTruncLimit α c₀ s))) measurable_const).inter
      ((measurable_prmTruncLimit α c₀ s) hH))
    simp only [ofPred_forall]
    exact .iInter fun q ↦ .iInter fun _ ↦ measurableSet_le
      (continuous_abs.measurable.comp (measurable_const.add (measurable_prmTruncLimit α c₀ q)))
      measurable_const
  let E : Set (Measure (ℝ × ℝ) × Measure (ℝ × ℝ)) :=
    {p | p.1 ∈ A₁ ∧ Q (x + prmTruncLimit α c₀ s p.1) p.2}
  have hEm : MeasurableSet E := (hA₁m.preimage measurable_fst).inter
    (hQ.preimage ((measurable_const.add ((measurable_prmTruncLimit α c₀ s).comp
      measurable_fst)).prodMk measurable_snd))
  have hmem_iff (ω : Measure (ℝ × ℝ)) (hω : ω ∈ alphaStableGoodSet α c₀) :
      M₁ ω ∈ A₁ ↔ (∀ u ∈ Icc (0 : ℝ) s, |x + strictlyAlphaStablePosProcess α c₀ u ω| ≤ r) ∧
        strictlyAlphaStablePosProcess α c₀ s ω ∈ H := by
    have hiff := forall_Icc_le_iff_rat_and_right
      (x := fun u ↦ strictlyAlphaStablePosProcess α c₀ u ω)
      (isSpectrallyPositivePath_strictlyAlphaStablePosProcess α c₀ ω).1 hs
      (continuousOn_const (c := -r - x)) (continuousOn_const (c := r - x))
    have hrat : (∀ u ∈ Icc (0 : ℝ) s, |x + strictlyAlphaStablePosProcess α c₀ u ω| ≤ r) ↔
        (∀ q : ℚ, (q : ℝ) ∈ Icc (0 : ℝ) s → |x + strictlyAlphaStablePosProcess α c₀ q ω| ≤ r) ∧
          |x + strictlyAlphaStablePosProcess α c₀ s ω| ≤ r := by
      simp only [abs_le]
      simpa [le_sub_iff_add_le', sub_le_iff_le_add', add_comm, neg_le_iff_add_nonneg] using hiff
    rw [hrat]; simp only [A₁, M₁, mem_inter_iff, mem_ofPred_eq,
      prmTruncLimit_restrict_eq hα1 hα2 hc₀ hω hs le_rfl]
    exact ⟨fun ⟨hq, hs1, hs2⟩ ↦ ⟨⟨fun q hqm ↦ by
        have := hq q hqm; rwa [prmTruncLimit_restrict_eq hα1 hα2 hc₀ hω hqm.1 hqm.2] at this,
        hs1⟩, hs2⟩,
      fun ⟨⟨hq, hs1⟩, hs2⟩ ↦ ⟨fun q hqm ↦ by
        rw [prmTruncLimit_restrict_eq hα1 hα2 hc₀ hω hqm.1 hqm.2]; exact hq q hqm, hs1, hs2⟩⟩
  have hLHS_ae : {ω | (∀ u ∈ Icc (0 : ℝ) s, |x + strictlyAlphaStablePosProcess α c₀ u ω| ≤ r) ∧
        strictlyAlphaStablePosProcess α c₀ s ω ∈ H ∧
        Q (x + strictlyAlphaStablePosProcess α c₀ s ω) (M₂ ω)} =ᵐ[P]
      (fun ω ↦ (M₁ ω, M₂ ω)) ⁻¹' E := by
    filter_upwards [ae_alphaStableGoodSet hα1 hα2 hc₀] with ω hω
    change ((∀ u ∈ Icc (0 : ℝ) s, |x + strictlyAlphaStablePosProcess α c₀ u ω| ≤ r) ∧
        strictlyAlphaStablePosProcess α c₀ s ω ∈ H ∧
        Q (x + strictlyAlphaStablePosProcess α c₀ s ω) (M₂ ω)) ↔
      (M₁ ω ∈ A₁ ∧ Q (x + prmTruncLimit α c₀ s (M₁ ω)) (M₂ ω))
    rw [hmem_iff ω hω, prmTruncLimit_restrict_eq hα1 hα2 hc₀ hω hs le_rfl]; tauto
  rw [measure_congr hLHS_ae, ← Measure.map_apply (hM₁m.prodMk hM₂m) hEm,
    (indepFun_iff_map_prod_eq_prod_map_map hM₁m.aemeasurable hM₂m.aemeasurable).mp
      (indepFun_restrict_Ioc_timeShiftPRM α c₀ s),
    (measurePreserving_timeShiftPRM hs).map_eq, Measure.prod_apply hEm,
    lintegral_map (measurable_measure_prodMk_left hEm) hM₁m]
  let S₁ : Set (Measure (ℝ × ℝ)) :=
    {ω | (∀ u ∈ Icc (0 : ℝ) s, |x + strictlyAlphaStablePosProcess α c₀ u ω| ≤ r) ∧
      strictlyAlphaStablePosProcess α c₀ s ω ∈ H}
  have hS₁m : MeasurableSet S₁ :=
    (measurableSet_strictlyAlphaStablePosProcess_strip α c₀ x r hs).inter
      ((measurable_strictlyAlphaStablePosProcess α c₀ s) hH)
  have hRHS_eq : ∀ᵐ ω ∂P, P (Prod.mk (M₁ ω) ⁻¹' E) =
      S₁.indicator (fun ω ↦ P {ω' | Q (x + strictlyAlphaStablePosProcess α c₀ s ω) ω'}) ω := by
    filter_upwards [ae_alphaStableGoodSet hα1 hα2 hc₀] with ω hω
    by_cases h : M₁ ω ∈ A₁
    · rw [indicator_of_mem ((hmem_iff ω hω).mp h)]
      congr 1; ext ω'
      simp only [E, mem_preimage, mem_ofPred_eq, h, true_and]
      dsimp only [M₁]
      rw [prmTruncLimit_restrict_eq hα1 hα2 hc₀ hω hs le_rfl]
    · rw [indicator_of_notMem (mt (hmem_iff ω hω).mpr h),
        show Prod.mk (M₁ ω) ⁻¹' E = ∅ by ext ω'; simp [E, h], measure_empty]
  rw [lintegral_congr_ae hRHS_eq, lintegral_indicator hS₁m]

private theorem strictlyAlphaStableLaw_strip_add_eq {α c₀ s t : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (x r : ℝ) {H : Set ℝ} (hH : MeasurableSet H) :
    strictlyAlphaStableLaw α c₀ {ω | (∀ u ∈ Icc (0 : ℝ) (s + t),
        |x + strictlyAlphaStablePosProcess α c₀ u ω| ≤ r) ∧
        strictlyAlphaStablePosProcess α c₀ s ω ∈ H} =
      ∫⁻ ω in {ω | (∀ u ∈ Icc (0 : ℝ) s,
          |x + strictlyAlphaStablePosProcess α c₀ u ω| ≤ r) ∧
          strictlyAlphaStablePosProcess α c₀ s ω ∈ H},
        strictlyAlphaStableLaw α c₀ {ω' | ∀ v ∈ Icc (0 : ℝ) t,
          |x + strictlyAlphaStablePosProcess α c₀ s ω +
            strictlyAlphaStablePosProcess α c₀ v ω'| ≤ r}
        ∂strictlyAlphaStableLaw α c₀ := by
  have hae : {ω | (∀ u ∈ Icc (0 : ℝ) (s + t),
        |x + strictlyAlphaStablePosProcess α c₀ u ω| ≤ r) ∧
        strictlyAlphaStablePosProcess α c₀ s ω ∈ H} =ᵐ[strictlyAlphaStableLaw α c₀]
      {ω | (∀ u ∈ Icc (0 : ℝ) s, |x + strictlyAlphaStablePosProcess α c₀ u ω| ≤ r) ∧
        strictlyAlphaStablePosProcess α c₀ s ω ∈ H ∧
        ∀ v ∈ Icc (0 : ℝ) t, |x + strictlyAlphaStablePosProcess α c₀ s ω +
          strictlyAlphaStablePosProcess α c₀ v (timeShiftPRM s ω)| ≤ r} := by
    filter_upwards [ae_strictlyAlphaStablePosProcess_add_eq hα1 hα2 hc₀ hs] with ω hω
    constructor
    · rintro ⟨hall, hHs⟩
      refine ⟨fun u hu ↦ hall u ⟨hu.1, hu.2.trans (by linarith)⟩, hHs, fun v hv ↦ ?_⟩
      rw [← hω v hv.1, show x + strictlyAlphaStablePosProcess α c₀ s ω +
        (strictlyAlphaStablePosProcess α c₀ (s + v) ω -
          strictlyAlphaStablePosProcess α c₀ s ω) =
        x + strictlyAlphaStablePosProcess α c₀ (s + v) ω by ring]
      exact hall (s + v) ⟨by linarith [hv.1], by linarith [hv.2]⟩
    · rintro ⟨h1, hHs, h2⟩
      refine ⟨fun u hu ↦ ?_, hHs⟩
      by_cases hus : u ≤ s
      · exact h1 u ⟨hu.1, hus⟩
      · have hv : u - s ∈ Icc (0 : ℝ) t := ⟨by linarith, by linarith [hu.2]⟩
        have h2v := h2 (u - s) hv
        rwa [← hω (u - s) hv.1, show s + (u - s) = u by ring,
          show x + strictlyAlphaStablePosProcess α c₀ s ω +
            (strictlyAlphaStablePosProcess α c₀ u ω -
              strictlyAlphaStablePosProcess α c₀ s ω) =
            x + strictlyAlphaStablePosProcess α c₀ u ω by ring] at h2v
  rw [measure_congr hae]
  exact strictlyAlphaStableLaw_markov_tonelli hα1 hα2 hc₀ hs x r hH
    (Q := fun y ω' ↦ ∀ v ∈ Icc (0 : ℝ) t, |y + strictlyAlphaStablePosProcess α c₀ v ω'| ≤ r)
    (measurableSet_prod_strip α c₀ r ht)

private theorem map_mul_stableLevyMeasure {α lam : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (hlam : 0 < lam) :
    (stableLevyMeasure α 1).map (fun x : ℝ ↦ lam * x) =
      ENNReal.ofReal (lam ^ α) • stableLevyMeasure α 1 := by
  ext A hA
  rw [Measure.map_apply (measurable_const_mul lam) hA, smul_apply, smul_eq_mul,
    TauCeti.Probability.stableLevyMeasure_def, withDensity_apply _ ((measurable_const_mul lam) hA),
    withDensity_apply _ hA, ← lintegral_indicator ((measurable_const_mul lam) hA),
    ← lintegral_indicator hA]
  have hf2 : Measurable (fun y : ℝ ↦ ENNReal.ofReal (stableLevyDensity α 1 (lam⁻¹ * y))) :=
    ((TauCeti.Probability.measurable_stableLevyDensity_apply α 1).comp
      (measurable_const_mul lam⁻¹)).ennreal_ofReal
  have hf1 : Measurable (fun x : ℝ ↦ ENNReal.ofReal (stableLevyDensity α 1 x)) :=
    (TauCeti.Probability.measurable_stableLevyDensity_apply α 1).ennreal_ofReal
  have hchange := lintegral_map (μ := volume) (f := A.indicator fun y ↦
      ENNReal.ofReal (stableLevyDensity α 1 (lam⁻¹ * y))) (hf2.indicator hA)
    (measurable_const_mul lam)
  rw [Real.map_volume_mul_left hlam.ne', abs_of_pos (inv_pos.mpr hlam),
    lintegral_smul_measure, smul_eq_mul] at hchange
  have h1 : ∫⁻ x, ((fun y ↦ lam * y) ⁻¹' A).indicator
      (fun x ↦ ENNReal.ofReal (stableLevyDensity α 1 x)) x =
      ∫⁻ x, A.indicator (fun y ↦ ENNReal.ofReal (stableLevyDensity α 1 (lam⁻¹ * y))) (lam * x) :=
    lintegral_congr fun x ↦ by
      by_cases hx : lam * x ∈ A <;> simp [hx, inv_mul_cancel_left₀ hlam.ne']
  rw [h1, ← hchange, ← lintegral_const_mul _ (hf1.indicator hA),
    ← lintegral_const_mul _ (hf2.indicator hA)]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ A
  · simp only [indicator_of_mem hy]
    by_cases hy0 : y = 0
    · simp [hy0, TauCeti.Probability.stableLevyDensity_zero]
    · have hly0 : lam⁻¹ * y ≠ 0 := mul_ne_zero (inv_ne_zero hlam.ne') hy0
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hlam.le),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le α)]; congr 1
      rw [TauCeti.Probability.stableLevyDensity_of_ne_zero ⟨by linarith, hα2⟩ (by norm_num) hly0,
        TauCeti.Probability.stableLevyDensity_of_ne_zero ⟨by linarith, hα2⟩ (by norm_num) hy0]
      by_cases hypos : 0 < y
      · have hlypos : 0 < lam⁻¹ * y := mul_pos (inv_pos.mpr hlam) hypos
        rw [ite_eq_left hlypos, ite_eq_left hypos, abs_of_pos hlypos, abs_of_pos hypos,
          Real.mul_rpow (inv_nonneg.mpr hlam.le) hypos.le, Real.inv_rpow hlam.le,
          ← Real.rpow_neg hlam.le, neg_neg]
        have hp : lam⁻¹ * lam ^ (α + 1) = lam ^ α := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hlam]; congr 1; ring
        rw [← hp]; ring
      · have hlynot : ¬ 0 < lam⁻¹ * y := fun h ↦ hypos (by
          have := mul_pos hlam h; rwa [mul_inv_cancel_left₀ hlam.ne'] at this)
        simp [hypos, hlynot]
  · simp [hy]

private theorem measurePreserving_spaceTimeScale {α c₀ lam : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hlam : 0 < lam) :
    MeasurePreserving
      (fun ω : Measure (ℝ × ℝ) ↦ ω.map (Prod.map (fun t ↦ lam ^ α * t) (fun x ↦ lam * x)))
      (strictlyAlphaStableLaw α c₀) (strictlyAlphaStableLaw α c₀) := by
  have hlamα : 0 < lam ^ α := Real.rpow_pos_of_pos hlam α
  have hint : (strictlyAlphaStableIntensity α c₀).map
      (Prod.map (fun t ↦ lam ^ α * t) (fun x ↦ lam * x)) = strictlyAlphaStableIntensity α c₀ := by
    rw [strictlyAlphaStableIntensity_def,
      ← Measure.map_prod_map _ _ (measurable_const_mul _) (measurable_const_mul _),
      map_volume_restrict_Ioi_mul hlamα, strictlyAlphaStableLevyMeasure_def,
      Measure.map_smul _ (measurable_const_mul lam).aemeasurable,
      map_mul_stableLevyMeasure hα1 hα2 hlam, smul_comm, ← strictlyAlphaStableLevyMeasure_def,
      Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hlamα.le), inv_mul_cancel₀ hlamα.ne',
      ENNReal.ofReal_one, one_smul]
  have hprm : IsPoissonRandomMeasure (strictlyAlphaStableLaw α c₀)
      (fun ω : Measure (ℝ × ℝ) ↦ ω.map (Prod.map (fun t ↦ lam ^ α * t) (fun x ↦ lam * x)))
      (strictlyAlphaStableIntensity α c₀) := by
    rw [← hint]
    exact (isPRM_strictlyAlphaStableLaw α c₀).map
      ((measurable_const_mul _).prodMap (measurable_const_mul _))
  exact ⟨Measure.measurable_map _ ((measurable_const_mul _).prodMap (measurable_const_mul _)), by
    simpa only [Measure.map_id] using
      (hprm.identDistrib (isPRM_strictlyAlphaStableLaw α c₀)).map_eq⟩

private theorem ae_strictlyAlphaStablePosProcess_scale {α c₀ lam : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀) (hlam : 0 < lam) :
    ∀ᵐ ω ∂strictlyAlphaStableLaw α c₀, ∀ s : ℝ, 0 ≤ s →
      strictlyAlphaStablePosProcess α c₀ (lam ^ α * s)
          (ω.map (Prod.map (fun t ↦ lam ^ α * t) (fun x ↦ lam * x))) =
        lam * strictlyAlphaStablePosProcess α c₀ s ω := by
  let P := strictlyAlphaStableLaw α c₀
  let ν := strictlyAlphaStableLevyMeasure α c₀
  let Φ : Measure (ℝ × ℝ) → Measure (ℝ × ℝ) :=
    fun ω ↦ ω.map (Prod.map (fun t ↦ lam ^ α * t) (fun x ↦ lam * x))
  have hlamα : 0 < lam ^ α := Real.rpow_pos_of_pos hlam α
  have hmp : MeasurePreserving Φ P P := measurePreserving_spaceTimeScale hα1 hα2 hlam
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt lam
  have hlam_le : lam ≤ (2 : ℝ) ^ k₀ :=
    hk₀.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := k₀)).le)
  have hq_ae (q : ℚ) (hq : (0 : ℝ) ≤ q) : ∀ᵐ ω ∂P,
      strictlyAlphaStablePosProcess α c₀ (lam ^ α * q) (Φ ω) =
        lam * strictlyAlphaStablePosProcess α c₀ q ω := by
    let T : ℝ≥0 := ⟨lam ^ α * (q : ℝ), mul_nonneg hlamα.le hq⟩
    let B (n : ℕ) : Set ℝ := Ioc (lam * (2 : ℝ)⁻¹ ^ (n + k₀)) ((2 : ℝ)⁻¹ ^ n)
    have hB_eq (n : ℕ) : Ioi (lam * (2 : ℝ)⁻¹ ^ (n + k₀)) = B n ∪ Ioi ((2 : ℝ)⁻¹ ^ n) := by
      have h1 : lam * (2 : ℝ)⁻¹ ^ k₀ ≤ 1 := by
        rw [inv_pow, mul_inv_le_iff₀ (by positivity), one_mul]; exact hlam_le
      have hle : lam * (2 : ℝ)⁻¹ ^ (n + k₀) ≤ (2 : ℝ)⁻¹ ^ n := by
        rw [pow_add, mul_left_comm]
        exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (mul_one _)
      exact (Ioc_union_Ioi_eq_Ioi hle).symm
    have hB_disj (n : ℕ) : Disjoint (B n) (Ioi ((2 : ℝ)⁻¹ ^ n)) :=
      disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
    let thr (n : ℕ) : ℝ := ((2 : ℝ)⁻¹ ^ n) ^ ((2 - α) / 4)
    let E (n : ℕ) : Set (Measure (ℝ × ℝ)) := {μ | thr n < |prmCompBand ν (B n) (T : ℝ) μ|}
    have hE_sum : ∑' n, P (E n) ≠ ∞ := by
      let C : ℝ := (T : ℝ) * (c₀ * (2 * (Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2) /
        Real.pi) / (2 - α)))
      have hCnn : 0 ≤ C := by
        have := TauCeti.Probability.stableLevyDensity_coefficient_pos ⟨by linarith, hα2⟩
        dsimp [C]; positivity
      have hterm (n : ℕ) : P (E n) ≤ ENNReal.ofReal (C * ((2 : ℝ)⁻¹ ^ ((2 - α) / 2)) ^ n) :=
        (measure_mono (t := {μ | ∃ u : ℝ≥0, u ≤ T ∧
          ((2 : ℝ)⁻¹ ^ n) ^ ((2 - α) / 4) <
            |prmCompBand ν (Ioc (lam * (2 : ℝ)⁻¹ ^ (n + k₀)) ((2 : ℝ)⁻¹ ^ n)) (u : ℝ) μ|})
          fun _ hμ ↦ ⟨T, le_rfl, hμ⟩).trans
          (doob_prmCompBand_sub_Ioc hα1 hα2 hc₀ (by positivity) n T)
      refine ne_of_lt ((tsum_le_tsum hterm).trans_lt ?_)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        ((summable_geometric_of_lt_one (by positivity)
          (Real.rpow_lt_one (by positivity) (by norm_num) (by linarith))).mul_left C)]
      exact ENNReal.ofReal_lt_top
    have hBC : ∀ᵐ ω ∂P, ∃ M : ℕ, ∀ n ≥ M, |prmCompBand ν (B n) (T : ℝ) (Φ ω)| ≤ thr n := by
      have h0 : ∀ᵐ μ ∂P, μ ∉ limsup E atTop := by
        rw [ae_iff]; simpa only [Classical.not_not, Set.ofPred_mem_eq] using
          measure_limsup_atTop_eq_zero hE_sum
      filter_upwards [hmp.quasiMeasurePreserving.ae h0] with ω hω
      rw [mem_limsup_iff_frequently_mem, Filter.not_frequently, Filter.eventually_atTop] at hω
      exact let ⟨M, hM⟩ := hω; ⟨M, fun n hn ↦ not_lt.mp (hM n hn)⟩
    filter_upwards [ae_alphaStableGoodSet hα1 hα2 hc₀,
      hmp.quasiMeasurePreserving.ae (ae_alphaStableGoodSet hα1 hα2 hc₀), hBC] with ω hω1 hω2 ⟨M, hM⟩
    obtain ⟨N₁, hN₁⟩ := exists_nat_ge (q : ℝ)
    obtain ⟨N₂, hN₂⟩ := exists_nat_ge (T : ℝ)
    have hlim1 := ((tendstoUniformlyOn_prmCompBand_Ioi_strictlyAlphaStablePosProcess hα1 hα2 hc₀
      hω1 N₁).tendsto_at ⟨hq, hN₁⟩ |>.comp (tendsto_add_atTop_nat k₀)).const_mul lam
    have hlim2 := (tendstoUniformlyOn_prmCompBand_Ioi_strictlyAlphaStablePosProcess hα1 hα2 hc₀
      hω2 N₂).tendsto_at ⟨T.2, hN₂⟩
    have hthr_lim : Tendsto (fun n ↦ prmCompBand ν (B n) (T : ℝ) (Φ ω)) atTop (𝓝 0) :=
      squeeze_zero_norm' (eventually_atTop.mpr ⟨M, hM⟩) (by
        have hrew : thr = fun n : ℕ ↦ ((2 : ℝ)⁻¹ ^ ((2 - α) / 4)) ^ n := funext fun n ↦ by
          dsimp [thr]; rw [← Real.rpow_natCast, ← Real.rpow_natCast,
            ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm]
        rw [hrew]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (Real.rpow_lt_one (by positivity) (by norm_num) (by linarith)))
    have hsum := hthr_lim.add hlim2; rw [zero_add] at hsum
    refine tendsto_nhds_unique hsum (hlim1.congr fun n ↦ ?_)
    have hlint_eq := lintegral_map_prod_mul hlamα hlam (t := (q : ℝ)) (ε := (2 : ℝ)⁻¹ ^ (n + k₀)) ω
    have hfin_lhs : ∫⁻ p in Ioc (0 : ℝ) (T : ℝ) ×ˢ Ioi (lam * (2 : ℝ)⁻¹ ^ (n + k₀)),
        ENNReal.ofReal p.2 ∂(Φ ω) ≠ ∞ := by
      change ∫⁻ p in Ioc (0 : ℝ) (lam ^ α * q) ×ˢ Ioi (lam * (2 : ℝ)⁻¹ ^ (n + k₀)),
        ENNReal.ofReal p.2 ∂(Φ ω) ≠ ∞
      rw [hlint_eq]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((lintegral_mono_set (μ := ω)
        (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2)
        (Set.prod_mono (Ioc_subset_Ioc_right hN₁) Subset.rfl)).trans_lt
        (lintegral_Ioi_pow_lt_top_of_good_local hω1 (n + k₀) N₁)).ne
    have hlin : ∫⁻ p in Ioc (0 : ℝ) (T : ℝ) ×ˢ Ioi (lam * (2 : ℝ)⁻¹ ^ (n + k₀)),
        ENNReal.ofReal p.2 ∂(Φ ω) =
        (∫⁻ p in Ioc (0 : ℝ) (T : ℝ) ×ˢ B n, ENNReal.ofReal p.2 ∂(Φ ω)) +
        (∫⁻ p in Ioc (0 : ℝ) (T : ℝ) ×ˢ Ioi ((2 : ℝ)⁻¹ ^ n), ENNReal.ofReal p.2 ∂(Φ ω)) := by
      rw [hB_eq n, prod_union, lintegral_union (measurableSet_Ioc.prod measurableSet_Ioi)
        (Set.disjoint_prod.mpr (Or.inr (hB_disj n)))]
    have hint : ∫ x in Ioi (lam * (2 : ℝ)⁻¹ ^ (n + k₀)), x ∂ν =
        (∫ x in B n, x ∂ν) + ∫ x in Ioi ((2 : ℝ)⁻¹ ^ n), x ∂ν := by
      rw [hB_eq n]
      exact setIntegral_union (hB_disj n) measurableSet_Ioi
        ((integrableOn_id_strictlyAlphaStableLevyMeasure_Ioi hα1 hα2
          (by positivity : 0 < lam * (2 : ℝ)⁻¹ ^ (n + k₀))).mono_set fun _ hx ↦ hx.1)
        (integrableOn_id_strictlyAlphaStableLevyMeasure_Ioi hα1 hα2 (by positivity))
    have hpow : lam ^ α * lam ^ (1 - α) = lam := by rw [← Real.rpow_add hlam]; simp
    have hT0 : (0 : ℝ) ≤ (T : ℝ) := T.2
    have hTcoe : (T : ℝ) = lam ^ α * (q : ℝ) := rfl
    have hscale : lam * prmCompBand ν (Ioi ((2 : ℝ)⁻¹ ^ (n + k₀))) q ω =
        prmCompBand ν (Ioi (lam * (2 : ℝ)⁻¹ ^ (n + k₀))) (T : ℝ) (Φ ω) := by
      rw [prmCompBand_def, prmCompBand_def, ite_eq_left hq, ite_eq_left hT0, hTcoe, hlint_eq,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam.le,
        integral_id_strictlyAlphaStableLevyMeasure_Ioi hα1 hα2 hc₀.le (by positivity),
        integral_id_strictlyAlphaStableLevyMeasure_Ioi hα1 hα2 hc₀.le
          (mul_pos hlam (by positivity)), Real.mul_rpow hlam.le (by positivity)]
      calc lam * ((∫⁻ p in Ioc (0 : ℝ) q ×ˢ Ioi ((2 : ℝ)⁻¹ ^ (n + k₀)),
              ENNReal.ofReal p.2 ∂ω).toReal - q * (c₀ * (2 * (Real.Gamma (1 + α) *
              Real.sin (Real.pi * α / 2) / Real.pi)) * (((2 : ℝ)⁻¹ ^ (n + k₀)) ^ (1 - α) /
              (α - 1))))
          = lam * (∫⁻ p in Ioc (0 : ℝ) q ×ˢ Ioi ((2 : ℝ)⁻¹ ^ (n + k₀)),
              ENNReal.ofReal p.2 ∂ω).toReal - (lam ^ α * lam ^ (1 - α)) * (q * (c₀ * (2 *
              (Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2) / Real.pi)) *
              (((2 : ℝ)⁻¹ ^ (n + k₀)) ^ (1 - α) / (α - 1)))) := by rw [hpow]; ring
        _ = _ := by ring
    have hsplit_final : prmCompBand ν (Ioi (lam * (2 : ℝ)⁻¹ ^ (n + k₀))) (T : ℝ) (Φ ω) =
        prmCompBand ν (B n) (T : ℝ) (Φ ω) + prmCompBand ν (Ioi ((2 : ℝ)⁻¹ ^ n)) (T : ℝ) (Φ ω) := by
      rw [prmCompBand_def, prmCompBand_def, prmCompBand_def, ite_eq_left hT0, ite_eq_left hT0,
        ite_eq_left hT0, hlin,
        ENNReal.toReal_add (ne_top_of_le_ne_top hfin_lhs (by rw [hlin]; exact le_self_add))
          (ne_top_of_le_ne_top hfin_lhs (by rw [hlin]; exact le_add_self)), hint]; ring
    exact hscale.trans hsplit_final
  have hall_q : ∀ᵐ ω ∂P, ∀ q : ℚ, (0 : ℝ) ≤ q →
      strictlyAlphaStablePosProcess α c₀ (lam ^ α * q) (Φ ω) =
        lam * strictlyAlphaStablePosProcess α c₀ q ω :=
    ae_all_iff.mpr fun q ↦ by
      by_cases hq : (0 : ℝ) ≤ q
      · exact (hq_ae q hq).mono fun _ hω _ ↦ hω
      · exact ae_of_all _ fun _ h ↦ absurd h hq
  filter_upwards [hall_q] with ω hω s hs
  choose q hqs hqlt using fun n : ℕ ↦ exists_rat_btwn (lt_add_of_pos_right s
    (by positivity : 0 < 1 / (n + 1 : ℝ)))
  have hq_real : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 s) := by
    have h0 : Tendsto (fun n : ℕ ↦ (q n : ℝ) - s) atTop (𝓝 0) :=
      squeeze_zero_norm' (.of_forall fun n ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (hqs n))]; linarith [hqlt n])
        tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [sub_add_cancel] using h0.add_const s
  have hq_tend : Tendsto (fun n : ℕ ↦ (⟨(q n : ℝ), hs.trans (hqs n).le⟩ : ℝ≥0)) atTop
      (𝓝[>] (⟨s, hs⟩ : ℝ≥0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (NNReal.tendsto_coe.mp hq_real)
      (.of_forall fun n ↦ NNReal.coe_lt_coe.mp (hqs n))
  have hq_scaled : Tendsto
      (fun n : ℕ ↦ (⟨lam ^ α * (q n : ℝ), mul_nonneg hlamα.le (hs.trans (hqs n).le)⟩ : ℝ≥0))
      atTop (𝓝[>] (⟨lam ^ α * s, mul_nonneg hlamα.le hs⟩ : ℝ≥0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (NNReal.tendsto_coe.mp (hq_real.const_mul (lam ^ α)))
      (.of_forall fun n ↦ NNReal.coe_lt_coe.mp (mul_lt_mul_of_pos_left (hqs n) hlamα))
  exact tendsto_nhds_unique
    (((isSpectrallyPositivePath_strictlyAlphaStablePosProcess α c₀ (Φ ω)).1.isRightContinuous
      ⟨lam ^ α * s, mul_nonneg hlamα.le hs⟩).tendsto.comp hq_scaled)
    ((((isSpectrallyPositivePath_strictlyAlphaStablePosProcess α c₀ ω).1.isRightContinuous
      ⟨s, hs⟩).tendsto.comp hq_tend).const_mul lam |>.congr
      fun n ↦ (hω (q n) (hs.trans (hqs n).le)).symm)

/-- Pathwise `α`-self-similarity of shifted strip survival probabilities: for any `lam > 0`,
scaling space by `lam` and time by `lam ^ α` preserves the strip survival probability. -/
theorem strictlyAlphaStableLaw_strip_scale {α c₀ lam : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀) (hlam : 0 < lam)
    (x r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    strictlyAlphaStableLaw α c₀ {ω | ∀ s ∈ Icc (0 : ℝ) t,
        |x + strictlyAlphaStablePosProcess α c₀ s ω| ≤ r} =
      strictlyAlphaStableLaw α c₀ {ω | ∀ s ∈ Icc (0 : ℝ) (lam ^ α * t),
        |lam * x + strictlyAlphaStablePosProcess α c₀ s ω| ≤ lam * r} := by
  have hlamα : 0 < lam ^ α := Real.rpow_pos_of_pos hlam α
  rw [← (measurePreserving_spaceTimeScale (c₀ := c₀) hα1 hα2 hlam).measure_preimage
    (measurableSet_strictlyAlphaStablePosProcess_strip α c₀ (lam * x) (lam * r)
      (mul_nonneg hlamα.le ht)).nullMeasurableSet]
  refine measure_congr ?_
  filter_upwards [ae_strictlyAlphaStablePosProcess_scale hα1 hα2 hc₀ hlam] with ω hω
  constructor
  · intro h u hu
    have hs : u / lam ^ α ∈ Icc (0 : ℝ) t :=
      ⟨div_nonneg hu.1 hlamα.le, (div_le_iff₀ hlamα).mpr (by linarith [hu.2])⟩
    have heq := hω (u / lam ^ α) hs.1; rw [mul_div_cancel₀ u hlamα.ne'] at heq
    rw [heq, ← mul_add, abs_mul, abs_of_pos hlam]
    exact mul_le_mul_of_nonneg_left (h _ hs) hlam.le
  · intro h s hs
    have hle := h (lam ^ α * s) ⟨mul_nonneg hlamα.le hs.1, mul_le_mul_of_nonneg_left hs.2 hlamα.le⟩
    rw [hω s hs.1, ← mul_add, abs_mul, abs_of_pos hlam] at hle
    exact le_of_mul_le_mul_left hle hlam

/-- Scaling in the intensity parameter `c₀ > 0`: changing scale `c₀` to `1` rescales time by
`c₀`. -/
theorem strictlyAlphaStableLaw_strip_scale_c0 {α c₀ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀) (x r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    strictlyAlphaStableLaw α c₀ {ω | ∀ s ∈ Icc (0 : ℝ) t,
        |x + strictlyAlphaStablePosProcess α c₀ s ω| ≤ r} =
      strictlyAlphaStableLaw α 1 {ω | ∀ s ∈ Icc (0 : ℝ) (c₀ * t),
        |x + strictlyAlphaStablePosProcess α 1 s ω| ≤ r} := by
  let Φ : Measure (ℝ × ℝ) → Measure (ℝ × ℝ) :=
    fun ω ↦ ω.map (Prod.map (fun u : ℝ ↦ c₀ * u) (fun y : ℝ ↦ 1 * y))
  have hint : (strictlyAlphaStableIntensity α c₀).map
      (Prod.map (fun u : ℝ ↦ c₀ * u) (fun y : ℝ ↦ 1 * y)) = strictlyAlphaStableIntensity α 1 := by
    rw [strictlyAlphaStableIntensity_def, strictlyAlphaStableIntensity_def,
      ← Measure.map_prod_map _ _ (measurable_const_mul c₀) (measurable_const_mul 1),
      map_volume_restrict_Ioi_mul hc₀, show (fun y : ℝ ↦ 1 * y) = id from funext one_mul,
      Measure.map_id, strictlyAlphaStableLevyMeasure_def, strictlyAlphaStableLevyMeasure_def,
      ENNReal.ofReal_one, one_smul, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hc₀.le), inv_mul_cancel₀ hc₀.ne', ENNReal.ofReal_one,
      one_smul]
  have hprm : IsPoissonRandomMeasure (strictlyAlphaStableLaw α c₀) Φ
      (strictlyAlphaStableIntensity α 1) := by
    rw [← hint]
    exact (isPRM_strictlyAlphaStableLaw α c₀).map
      ((measurable_const_mul c₀).prodMap (measurable_const_mul 1))
  have hmp : MeasurePreserving Φ (strictlyAlphaStableLaw α c₀) (strictlyAlphaStableLaw α 1) :=
    ⟨Measure.measurable_map _ ((measurable_const_mul c₀).prodMap (measurable_const_mul 1)), by
      simpa only [Measure.map_id] using
        (hprm.identDistrib (isPRM_strictlyAlphaStableLaw α 1)).map_eq⟩
  rw [← hmp.measure_preimage (measurableSet_strictlyAlphaStablePosProcess_strip α 1 x r
    (mul_nonneg hc₀.le ht)).nullMeasurableSet]
  refine measure_congr ?_
  filter_upwards [ae_alphaStableGoodSet hα1 hα2 hc₀,
    hmp.quasiMeasurePreserving.ae (ae_alphaStableGoodSet hα1 hα2 one_pos)] with ω hω1 hω2
  have hpath (s : ℝ) (hs : 0 ≤ s) :
      strictlyAlphaStablePosProcess α 1 (c₀ * s) (Φ ω) =
        strictlyAlphaStablePosProcess α c₀ s ω := by
    obtain ⟨N₁, hN₁⟩ := exists_nat_ge s
    obtain ⟨N₂, hN₂⟩ := exists_nat_ge (c₀ * s)
    refine tendsto_nhds_unique
      ((tendstoUniformlyOn_prmCompBand_Ioi_strictlyAlphaStablePosProcess hα1 hα2 one_pos hω2
        N₂).tendsto_at ⟨mul_nonneg hc₀.le hs, hN₂⟩)
      (((tendstoUniformlyOn_prmCompBand_Ioi_strictlyAlphaStablePosProcess hα1 hα2 hc₀ hω1
        N₁).tendsto_at ⟨hs, hN₁⟩).congr fun n ↦ ?_)
    have hlint := lintegral_map_prod_mul hc₀ one_pos (t := s) (ε := (2 : ℝ)⁻¹ ^ n) ω
    rw [one_mul, ENNReal.ofReal_one, one_mul] at hlint
    rw [prmCompBand_def, prmCompBand_def, ite_eq_left hs, ite_eq_left (mul_nonneg hc₀.le hs),
      hlint, integral_id_strictlyAlphaStableLevyMeasure_Ioi hα1 hα2 hc₀.le (by positivity),
      integral_id_strictlyAlphaStableLevyMeasure_Ioi hα1 hα2 zero_le_one (by positivity)]; ring
  change (∀ s ∈ Icc (0 : ℝ) t, |x + strictlyAlphaStablePosProcess α c₀ s ω| ≤ r) ↔
    (∀ u ∈ Icc (0 : ℝ) (c₀ * t), |x + strictlyAlphaStablePosProcess α 1 u (Φ ω)| ≤ r)
  constructor
  · intro h u hu
    have hs : u / c₀ ∈ Icc (0 : ℝ) t :=
      ⟨div_nonneg hu.1 hc₀.le, (div_le_iff₀ hc₀).mpr (by linarith [hu.2])⟩
    have heq := hpath (u / c₀) hs.1; rw [mul_div_cancel₀ u hc₀.ne'] at heq
    rw [heq]; exact h _ hs
  · intro h s hs
    rw [← hpath s hs.1]
    exact h (c₀ * s) ⟨mul_nonneg hc₀.le hs.1, mul_le_mul_of_nonneg_left hs.2 hc₀.le⟩

end TimeShiftAndScaling

section StableExitRate

/-- Uniform-in-starting-point survival probability in the closed unit strip `[-1/2, 1/2]` on
`[0, t]`: `sup_{x ∈ [-1/2, 1/2]} P(∀ s ∈ [0, t], |x + Y_s| ≤ 1/2)`. -/
def stableStripSupProb (α c₀ t : ℝ) : ℝ :=
  sSup ((fun x : ℝ ↦ (strictlyAlphaStableLaw α c₀
    {ω | ∀ s ∈ Icc (0 : ℝ) t,
      |x + strictlyAlphaStablePosProcess α c₀ s ω| ≤ 1 / 2}).toReal) ''
      Icc (-(1 / 2 : ℝ)) (1 / 2))

/-- Definitional unfolding of `stableStripSupProb`. -/
theorem stableStripSupProb_def (α c₀ t : ℝ) :
    stableStripSupProb α c₀ t =
      sSup ((fun x : ℝ ↦ (strictlyAlphaStableLaw α c₀
        {ω | ∀ s ∈ Icc (0 : ℝ) t,
          |x + strictlyAlphaStablePosProcess α c₀ s ω| ≤ 1 / 2}).toReal) ''
          Icc (-(1 / 2 : ℝ)) (1 / 2)) := rfl

private theorem stableStripSupProb_bddAbove (α c₀ t : ℝ) :
    BddAbove ((fun x : ℝ ↦ (strictlyAlphaStableLaw α c₀
      {ω | ∀ s ∈ Icc (0 : ℝ) t,
        |x + strictlyAlphaStablePosProcess α c₀ s ω| ≤ 1 / 2}).toReal) ''
        Icc (-(1 / 2 : ℝ)) (1 / 2)) :=
  ⟨1, by
    rintro _ ⟨_, -, rfl⟩
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)⟩

/-- Any starting point `x ∈ [-1/2, 1/2]` has strip survival probability at most
`stableStripSupProb α c₀ t`. -/
theorem strip_stay_le_stableStripSupProb {α c₀ x t : ℝ} (hx : |x| ≤ 1 / 2) :
    (strictlyAlphaStableLaw α c₀
      {ω | ∀ s ∈ Icc (0 : ℝ) t,
        |x + strictlyAlphaStablePosProcess α c₀ s ω| ≤ 1 / 2}).toReal ≤
      stableStripSupProb α c₀ t :=
  le_csSup (stableStripSupProb_bddAbove α c₀ t) ⟨x, abs_le.mp hx, rfl⟩

/-- Nonnegativity of `stableStripSupProb`. -/
theorem stableStripSupProb_nonneg (α c₀ t : ℝ) : 0 ≤ stableStripSupProb α c₀ t :=
  ENNReal.toReal_nonneg.trans (strip_stay_le_stableStripSupProb (x := 0) (by norm_num))

/-- `stableStripSupProb` is bounded above by `1`. -/
theorem stableStripSupProb_le_one (α c₀ t : ℝ) : stableStripSupProb α c₀ t ≤ 1 :=
  csSup_le ⟨_, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ fun _ ⟨_, _, h⟩ ↦
    h ▸ ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-- At time `0`, `stableStripSupProb α c₀ 0 = 1`. -/
@[simp]
theorem stableStripSupProb_zero (α c₀ : ℝ) : stableStripSupProb α c₀ 0 = 1 := by
  refine le_antisymm (stableStripSupProb_le_one α c₀ 0) ?_
  have h1 : (strictlyAlphaStableLaw α c₀
      {ω | ∀ s ∈ Icc (0 : ℝ) 0,
        |(0 : ℝ) + strictlyAlphaStablePosProcess α c₀ s ω| ≤ 1 / 2}).toReal = 1 := by
    rw [show {ω | ∀ s ∈ Icc (0 : ℝ) 0,
        |(0 : ℝ) + strictlyAlphaStablePosProcess α c₀ s ω| ≤ 1 / 2} = univ by ext ω; simp,
      measure_univ, ENNReal.toReal_one]
  exact h1.symm.trans_le (strip_stay_le_stableStripSupProb (x := 0) (by norm_num))

/-- `stableStripSupProb α c₀` is antitone on `[0, ∞)`. -/
theorem stableStripSupProb_antitoneOn (α c₀ : ℝ) :
    AntitoneOn (stableStripSupProb α c₀) (Ici 0) := by
  intro s _ t _ hst
  refine csSup_le ⟨_, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  have hsub : {ω | ∀ u ∈ Icc (0 : ℝ) t, |x + strictlyAlphaStablePosProcess α c₀ u ω| ≤ 1 / 2} ⊆
      {ω | ∀ u ∈ Icc (0 : ℝ) s, |x + strictlyAlphaStablePosProcess α c₀ u ω| ≤ 1 / 2} :=
    fun _ h u hu ↦ h u ⟨hu.1, hu.2.trans hst⟩
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans
    (strip_stay_le_stableStripSupProb (abs_le.mpr hx))

/-- Exact submultiplicativity of `stableStripSupProb`: `u (s + t) ≤ u s * u t` for `s, t ≥ 0`. -/
theorem stableStripSupProb_add_le {α c₀ s t : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    stableStripSupProb α c₀ (s + t) ≤
      stableStripSupProb α c₀ s * stableStripSupProb α c₀ t := by
  let P := strictlyAlphaStableLaw α c₀
  refine csSup_le ⟨_, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  have hmark := strictlyAlphaStableLaw_strip_add_eq hα1 hα2 hc₀ hs ht x (1 / 2) MeasurableSet.univ
  simp only [mem_univ, and_true] at hmark
  let A : Set (Measure (ℝ × ℝ)) :=
    {ω | ∀ u ∈ Icc (0 : ℝ) s, |x + strictlyAlphaStablePosProcess α c₀ u ω| ≤ 1 / 2}
  have hle : P {ω | ∀ u ∈ Icc (0 : ℝ) (s + t),
      |x + strictlyAlphaStablePosProcess α c₀ u ω| ≤ 1 / 2} ≤
      ENNReal.ofReal (stableStripSupProb α c₀ t) * P A := by
    rw [hmark]
    calc ∫⁻ ω in A, P {ω' | ∀ v ∈ Icc (0 : ℝ) t,
            |x + strictlyAlphaStablePosProcess α c₀ s ω +
              strictlyAlphaStablePosProcess α c₀ v ω'| ≤ 1 / 2} ∂P
        ≤ ∫⁻ _ in A, ENNReal.ofReal (stableStripSupProb α c₀ t) ∂P :=
          setLIntegral_mono_ae measurable_const.aemeasurable
            (ae_of_all _ fun ω (hω : ω ∈ A) ↦ by
              rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
              exact ENNReal.ofReal_le_ofReal
                (strip_stay_le_stableStripSupProb (hω s ⟨hs, le_rfl⟩)))
      _ = ENNReal.ofReal (stableStripSupProb α c₀ t) * P A := setLIntegral_const _ _
  have hPA : P A ≤ ENNReal.ofReal (stableStripSupProb α c₀ s) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P A)]
    exact ENNReal.ofReal_le_ofReal (strip_stay_le_stableStripSupProb (abs_le.mpr hx))
  have hprod : P {ω | ∀ u ∈ Icc (0 : ℝ) (s + t),
      |x + strictlyAlphaStablePosProcess α c₀ u ω| ≤ 1 / 2} ≤
      ENNReal.ofReal (stableStripSupProb α c₀ s * stableStripSupProb α c₀ t) := by
    rw [ENNReal.ofReal_mul (stableStripSupProb_nonneg α c₀ s), mul_comm]
    exact hle.trans (mul_le_mul_right hPA _)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (stableStripSupProb_nonneg α c₀ s)
      (stableStripSupProb_nonneg α c₀ t)))

/-- Strict contraction at unit time: `stableStripSupProb α c₀ 1 < 1`. -/
theorem stableStripSupProb_one_lt_one {α c₀ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀) :
    stableStripSupProb α c₀ 1 < 1 := by
  let P := strictlyAlphaStableLaw α c₀
  have hlaw := hasLaw_strictlyAlphaStablePosProcess hα1 hα2 hc₀ zero_le_one
  have hs_pos : (0 : ℝ≥0) < (Real.toNNReal (1 * c₀)) ^ α⁻¹ :=
    NNReal.rpow_pos (Real.toNNReal_pos.mpr (by linarith))
  have hsupp := TauCeti.Probability.support_stableMeasure_of_one_le
    (β := 1) ⟨hα1.le, hα2.le⟩ (by norm_num) hs_pos
    ((((Real.toNNReal (1 * c₀)) ^ α⁻¹ : ℝ≥0) : ℝ) * Real.tan (Real.pi * α / 2))
  have htail_pos : 0 < P {ω | (1 : ℝ) < strictlyAlphaStablePosProcess α c₀ 1 ω} := by
    have hpos_m : 0 < stableMeasure α 1 ((Real.toNNReal (1 * c₀)) ^ α⁻¹)
        ((((Real.toNNReal (1 * c₀)) ^ α⁻¹ : ℝ≥0) : ℝ) * Real.tan (Real.pi * α / 2))
          (Ioi (1 : ℝ)) :=
      (Measure.mem_support_iff_forall 2).mp (by rw [hsupp]; trivial) (Ioi (1 : ℝ))
        (isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) < 2))
    rwa [← hlaw.map_eq, Measure.map_apply (measurable_strictlyAlphaStablePosProcess α c₀ 1)
      measurableSet_Ioi] at hpos_m
  have hcompl_lt : (P {ω | strictlyAlphaStablePosProcess α c₀ 1 ω ≤ 1}).toReal < 1 := by
    have hsum : P {ω | strictlyAlphaStablePosProcess α c₀ 1 ω ≤ 1} +
        P {ω | (1 : ℝ) < strictlyAlphaStablePosProcess α c₀ 1 ω} = 1 := by
      rw [← measure_union (disjoint_left.mpr fun _ h1 h2 ↦
            not_lt_of_ge (show _ ≤ (1 : ℝ) from h1) h2)
        (measurableSet_lt measurable_const (measurable_strictlyAlphaStablePosProcess α c₀ 1)),
        show {ω | strictlyAlphaStablePosProcess α c₀ 1 ω ≤ 1} ∪
          {ω | (1 : ℝ) < strictlyAlphaStablePosProcess α c₀ 1 ω} = univ by ext ω; simp [le_or_gt],
        measure_univ]
    have hlt1 : P {ω | strictlyAlphaStablePosProcess α c₀ 1 ω ≤ 1} < 1 := by
      by_contra hge; push Not at hge
      rw [le_antisymm prob_le_one hge] at hsum
      exact htail_pos.ne' ((ENNReal.add_right_inj (by simp : (1 : ℝ≥0∞) ≠ ∞)).mp
        (hsum.trans (add_zero 1).symm))
    exact ((ENNReal.toReal_lt_toReal (measure_ne_top P _) ENNReal.one_ne_top).mpr hlt1).trans_eq
      ENNReal.toReal_one
  refine lt_of_le_of_lt (csSup_le ⟨_, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ ?_) hcompl_lt
  rintro _ ⟨x, hx, rfl⟩
  have hsub : {ω | ∀ s ∈ Icc (0 : ℝ) 1, |x + strictlyAlphaStablePosProcess α c₀ s ω| ≤ 1 / 2} ⊆
      {ω | strictlyAlphaStablePosProcess α c₀ 1 ω ≤ 1} := fun ω hω ↦ by
    have h1 := abs_le.mp (hω 1 ⟨zero_le_one, le_rfl⟩)
    change strictlyAlphaStablePosProcess α c₀ 1 ω ≤ 1; linarith [hx.1]
  exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)

private theorem exists_pow_le_stableStripSupProb {α c₀ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀) :
    ∃ c > 0, ∀ n : ℕ, c ^ n ≤ stableStripSupProb α c₀ n := by
  let P := strictlyAlphaStableLaw α c₀
  have hp1 := strictlyAlphaStablePosProcess_openTube_target_pos_unit hα1 hα2 hc₀
    (f := fun _ ↦ -(1 / 4 : ℝ)) (g := fun _ ↦ (1 / 2 : ℝ)) continuousOn_const continuousOn_const
    (fun _ _ ↦ by norm_num) (by norm_num) (by norm_num) (u := 0) (v := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  have hp2 := strictlyAlphaStablePosProcess_openTube_target_pos_unit hα1 hα2 hc₀
    (f := fun _ ↦ -(1 / 2 : ℝ)) (g := fun _ ↦ (1 / 4 : ℝ)) continuousOn_const continuousOn_const
    (fun _ _ ↦ by norm_num) (by norm_num) (by norm_num) (u := -(1 / 4 : ℝ)) (v := 0)
    (by norm_num) (by norm_num) (by norm_num)
  let c : ℝ := min
    (P {ω | (∀ s ∈ Icc (0 : ℝ) 1, -(1 / 4 : ℝ) < strictlyAlphaStablePosProcess α c₀ s ω ∧
        strictlyAlphaStablePosProcess α c₀ s ω < 1 / 2) ∧
      0 < strictlyAlphaStablePosProcess α c₀ 1 ω ∧
      strictlyAlphaStablePosProcess α c₀ 1 ω < 1 / 4}).toReal
    (P {ω | (∀ s ∈ Icc (0 : ℝ) 1, -(1 / 2 : ℝ) < strictlyAlphaStablePosProcess α c₀ s ω ∧
        strictlyAlphaStablePosProcess α c₀ s ω < 1 / 4) ∧
      -(1 / 4 : ℝ) < strictlyAlphaStablePosProcess α c₀ 1 ω ∧
      strictlyAlphaStablePosProcess α c₀ 1 ω < 0}).toReal
  have hc_pos : 0 < c := lt_min (ENNReal.toReal_pos hp1.ne' (measure_ne_top P _))
    (ENNReal.toReal_pos hp2.ne' (measure_ne_top P _))
  have hstep (x : ℝ) (hx : |x| ≤ 1 / 4) :
      ENNReal.ofReal c ≤ P {ω | (∀ s ∈ Icc (0 : ℝ) 1,
          |x + strictlyAlphaStablePosProcess α c₀ s ω| ≤ 1 / 2) ∧
        strictlyAlphaStablePosProcess α c₀ 1 ω ∈ Icc (-(1 / 4) - x) (1 / 4 - x)} := by
    have hxb := abs_le.mp hx
    by_cases hx0 : x ≤ 0
    · refine (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans ?_
      rw [ENNReal.ofReal_toReal (measure_ne_top P _)]
      exact measure_mono fun ω ⟨h1, h2, h3⟩ ↦
        ⟨fun s hs ↦ abs_le.mpr ⟨by linarith [(h1 s hs).1], by linarith [(h1 s hs).2]⟩,
          ⟨by linarith, by linarith⟩⟩
    · refine (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans ?_
      rw [ENNReal.ofReal_toReal (measure_ne_top P _)]
      exact measure_mono fun ω ⟨h1, h2, h3⟩ ↦
        ⟨fun s hs ↦ abs_le.mpr ⟨by linarith [(h1 s hs).1], by linarith [(h1 s hs).2]⟩,
          ⟨by linarith, by linarith⟩⟩
  have hind (n : ℕ) : ∀ x : ℝ, |x| ≤ 1 / 4 →
      (ENNReal.ofReal c) ^ n ≤ P {ω | (∀ s ∈ Icc (0 : ℝ) n,
          |x + strictlyAlphaStablePosProcess α c₀ s ω| ≤ 1 / 2) ∧
        |x + strictlyAlphaStablePosProcess α c₀ n ω| ≤ 1 / 4} := by
    induction n with
    | zero =>
      intro x hx
      have huniv : {ω | (∀ s ∈ Icc (0 : ℝ) 0,
          |x + strictlyAlphaStablePosProcess α c₀ s ω| ≤ 1 / 2) ∧
          |x + strictlyAlphaStablePosProcess α c₀ 0 ω| ≤ 1 / 4} = univ := by
        ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true, mem_Icc,
          strictlyAlphaStablePosProcess_zero, add_zero]
        exact ⟨fun s hs ↦ by
          have : s = 0 := le_antisymm hs.2 hs.1
          subst this; simpa only [strictlyAlphaStablePosProcess_zero, add_zero] using
            hx.trans (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2), hx⟩
      rw [pow_zero, Nat.cast_zero, huniv, measure_univ]
    | succ k ih =>
      intro x hx
      let Q (y : ℝ) (ω' : Measure (ℝ × ℝ)) : Prop :=
        (∀ v ∈ Icc (0 : ℝ) k, |y + strictlyAlphaStablePosProcess α c₀ v ω'| ≤ 1 / 2) ∧
          |y + strictlyAlphaStablePosProcess α c₀ k ω'| ≤ 1 / 4
      have hQ_meas : MeasurableSet {p : ℝ × Measure (ℝ × ℝ) | Q p.1 p.2} :=
        (measurableSet_prod_strip α c₀ (1 / 2) (Nat.cast_nonneg k)).inter (measurableSet_le
          (continuous_abs.measurable.comp (measurable_fst.add
            ((measurable_strictlyAlphaStablePosProcess α c₀ k).comp measurable_snd)))
          measurable_const)
      let H : Set ℝ := Icc (-(1 / 4) - x) (1 / 4 - x)
      let A : Set (Measure (ℝ × ℝ)) := {ω | (∀ u ∈ Icc (0 : ℝ) 1,
          |x + strictlyAlphaStablePosProcess α c₀ u ω| ≤ 1 / 2) ∧
          strictlyAlphaStablePosProcess α c₀ 1 ω ∈ H}
      have hsub_ae : ({ω | (∀ u ∈ Icc (0 : ℝ) 1,
            |x + strictlyAlphaStablePosProcess α c₀ u ω| ≤ 1 / 2) ∧
            strictlyAlphaStablePosProcess α c₀ 1 ω ∈ H ∧
            Q (x + strictlyAlphaStablePosProcess α c₀ 1 ω)
              (timeShiftPRM 1 ω)} : Set (Measure (ℝ × ℝ))) ≤ᵐ[P]
          {ω | (∀ s ∈ Icc (0 : ℝ) ((k + 1 : ℕ) : ℝ),
              |x + strictlyAlphaStablePosProcess α c₀ s ω| ≤ 1 / 2) ∧
            |x + strictlyAlphaStablePosProcess α c₀ ((k + 1 : ℕ) : ℝ) ω| ≤ 1 / 4} := by
        filter_upwards [ae_strictlyAlphaStablePosProcess_add_eq hα1 hα2 hc₀ zero_le_one] with ω hω
        rintro ⟨h1, -, h2, h3⟩
        rw [show ((k + 1 : ℕ) : ℝ) = 1 + (k : ℝ) by push_cast; ring]
        refine ⟨fun s hs ↦ ?_, ?_⟩
        · by_cases hs1 : s ≤ 1
          · exact h1 s ⟨hs.1, hs1⟩
          · have hv : s - 1 ∈ Icc (0 : ℝ) k := ⟨by linarith, by linarith [hs.2]⟩
            have h2v := h2 (s - 1) hv
            rwa [← hω (s - 1) hv.1, show 1 + (s - 1) = s by ring, show x +
              strictlyAlphaStablePosProcess α c₀ 1 ω + (strictlyAlphaStablePosProcess α c₀ s ω -
                strictlyAlphaStablePosProcess α c₀ 1 ω) =
              x + strictlyAlphaStablePosProcess α c₀ s ω by ring] at h2v
        · rwa [← hω k (Nat.cast_nonneg k), show x + strictlyAlphaStablePosProcess α c₀ 1 ω +
            (strictlyAlphaStablePosProcess α c₀ (1 + k) ω -
              strictlyAlphaStablePosProcess α c₀ 1 ω) =
            x + strictlyAlphaStablePosProcess α c₀ (1 + k) ω by ring] at h3
      have hmark := strictlyAlphaStableLaw_markov_tonelli hα1 hα2 hc₀ zero_le_one x (1 / 2)
        (H := H) measurableSet_Icc hQ_meas
      have hAm : MeasurableSet A :=
        (measurableSet_strictlyAlphaStablePosProcess_strip α c₀ x (1 / 2) zero_le_one).inter
          ((measurable_strictlyAlphaStablePosProcess α c₀ 1) measurableSet_Icc)
      calc (ENNReal.ofReal c) ^ (k + 1)
          = (ENNReal.ofReal c) ^ k * ENNReal.ofReal c := by rw [pow_succ]
        _ ≤ (ENNReal.ofReal c) ^ k * P A := mul_le_mul_right (hstep x hx) _
        _ = ∫⁻ _ in A, (ENNReal.ofReal c) ^ k ∂P := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ ω in A, P {ω' | Q (x + strictlyAlphaStablePosProcess α c₀ 1 ω) ω'} ∂P :=
            setLIntegral_mono_ae' hAm (ae_of_all _ fun ω hω ↦
              ih (x + strictlyAlphaStablePosProcess α c₀ 1 ω)
                (abs_le.mpr ⟨by linarith [hω.2.1], by linarith [hω.2.2]⟩))
        _ = P {ω | (∀ u ∈ Icc (0 : ℝ) 1,
              |x + strictlyAlphaStablePosProcess α c₀ u ω| ≤ 1 / 2) ∧
              strictlyAlphaStablePosProcess α c₀ 1 ω ∈ H ∧
              Q (x + strictlyAlphaStablePosProcess α c₀ 1 ω) (timeShiftPRM 1 ω)} := hmark.symm
        _ ≤ _ := measure_mono_ae hsub_ae
  refine ⟨c, hc_pos, fun n ↦ ?_⟩
  have hsub0 : {ω | (∀ s ∈ Icc (0 : ℝ) n,
        |(0 : ℝ) + strictlyAlphaStablePosProcess α c₀ s ω| ≤ 1 / 2) ∧
      |(0 : ℝ) + strictlyAlphaStablePosProcess α c₀ n ω| ≤ 1 / 4} ⊆
      {ω | ∀ s ∈ Icc (0 : ℝ) n, |(0 : ℝ) + strictlyAlphaStablePosProcess α c₀ s ω| ≤ 1 / 2} :=
    fun _ h ↦ h.1
  have hreal := ENNReal.toReal_mono (measure_ne_top P _)
    ((hind n 0 (by norm_num)).trans (measure_mono hsub0))
  rw [← ENNReal.ofReal_pow hc_pos.le, ENNReal.toReal_ofReal (pow_nonneg hc_pos.le n)] at hreal
  exact hreal.trans (strip_stay_le_stableStripSupProb (x := 0) (by norm_num))

/-- The small-deviation strip exit-rate constant `C_*(α, c₀) ∈ (0, ∞)` for the canonical
strictly `α`-stable Lévy process (`1 < α < 2`, `c₀ > 0`). -/
def stableExitRate (α c₀ : ℝ) : ℝ :=
  -Real.log (sInf ((fun n : ℕ ↦ (stableStripSupProb α c₀ n) ^ (n : ℝ)⁻¹) '' Ici 1))

/-- Definitional unfolding of `stableExitRate`. -/
theorem stableExitRate_def (α c₀ : ℝ) :
    stableExitRate α c₀ =
      -Real.log (sInf ((fun n : ℕ ↦ (stableStripSupProb α c₀ n) ^ (n : ℝ)⁻¹) '' Ici 1)) := rfl

private theorem stableStripSupProb_submult {α c₀ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀) :
    Submultiplicative (fun n : ℕ ↦ stableStripSupProb α c₀ n) := fun m n ↦ by
  simpa only [Nat.cast_add] using
    stableStripSupProb_add_le hα1 hα2 hc₀ (Nat.cast_nonneg m) (Nat.cast_nonneg n)

private theorem stableStripSupProb_fekete_bounds {α c₀ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀) :
    0 < (stableStripSupProb_submult hα1 hα2 hc₀).lim ∧
      (stableStripSupProb_submult hα1 hα2 hc₀).lim < 1 := by
  let hsub := stableStripSupProb_submult hα1 hα2 hc₀
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pow_le_stableStripSupProb hα1 hα2 hc₀
  have hpos : 0 < hsub.lim := by
    refine hc_pos.trans_le (le_csInf ⟨_, ⟨1, mem_Ici.mpr le_rfl, rfl⟩⟩ ?_)
    rintro _ ⟨n, hn, rfl⟩
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (mem_Ici.mp hn)
    calc c = (c ^ (n : ℝ)) ^ (n : ℝ)⁻¹ := by
          rw [← Real.rpow_mul hc_pos.le, mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
      _ = (c ^ n) ^ (n : ℝ)⁻¹ := by rw [Real.rpow_natCast]
      _ ≤ (stableStripSupProb α c₀ n) ^ (n : ℝ)⁻¹ :=
          Real.rpow_le_rpow (pow_nonneg hc_pos.le n) (hc_le n) (inv_nonneg.mpr hn_pos.le)
  have hlt1 : hsub.lim < 1 := by
    have h1 := hsub.lim_le_rpow (fun n ↦ stableStripSupProb_nonneg α c₀ n) one_ne_zero
    simp only [Nat.cast_one, inv_one, Real.rpow_one] at h1
    exact h1.trans_lt (stableStripSupProb_one_lt_one hα1 hα2 hc₀)
  exact ⟨hpos, hlt1⟩

/-- Strict positivity of the small-deviation exit rate: `0 < stableExitRate α c₀`. -/
theorem stableExitRate_pos {α c₀ : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀) :
    0 < stableExitRate α c₀ := by
  obtain ⟨hpos, hlt1⟩ := stableStripSupProb_fekete_bounds hα1 hα2 hc₀
  exact neg_pos.mpr (Real.log_neg hpos hlt1)

/-- Continuous-time exponential decay limit for `stableStripSupProb`. -/
theorem tendsto_neg_div_log_stableStripSupProb {α c₀ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀) :
    Tendsto (fun t : ℝ ↦ -(1 / t) * Real.log (stableStripSupProb α c₀ t))
      atTop (𝓝 (stableExitRate α c₀)) := by
  let hsub := stableStripSupProb_submult hα1 hα2 hc₀
  obtain ⟨hL_pos, -⟩ := stableStripSupProb_fekete_bounds hα1 hα2 hc₀
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pow_le_stableStripSupProb hα1 hα2 hc₀
  have hu_pos (n : ℕ) : 0 < stableStripSupProb α c₀ n := (pow_pos hc_pos n).trans_le (hc_le n)
  have hnat : Tendsto (fun n : ℕ ↦ -(1 / (n : ℝ)) * Real.log (stableStripSupProb α c₀ n))
      atTop (𝓝 (stableExitRate α c₀)) := by
    refine (((Real.continuousAt_log hL_pos.ne').tendsto.comp
      (hsub.tendsto_lim fun n ↦ stableStripSupProb_nonneg α c₀ n)).neg).congr'
      ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
    simp only [comp_apply, Real.log_rpow (hu_pos n), one_div, neg_mul]
  have hfloor : Tendsto (fun t : ℝ ↦ ⌊t⌋₊) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun t ht ↦ Nat.le_floor ht⟩
  have hratio_lo : Tendsto (fun t : ℝ ↦ (⌊t⌋₊ : ℝ) / ((⌊t⌋₊ : ℝ) + 1)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 ((1 : ℝ) - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at h0
    exact (h0.congr fun n ↦ by
      have : (n : ℝ) + 1 ≠ 0 := by positivity
      change (1 : ℝ) - 1 / ((n : ℝ) + 1) = (n : ℝ) / ((n : ℝ) + 1); field_simp; ring).comp hfloor
  have hratio_hi : Tendsto (fun t : ℝ ↦ ((⌊t⌋₊ : ℝ) + 1) / (⌊t⌋₊ : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 ((1 : ℝ) + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at h0
    exact (h0.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
      have : (n : ℝ) ≠ 0 := by positivity
      change (1 : ℝ) + 1 / (n : ℝ) = ((n : ℝ) + 1) / (n : ℝ); field_simp)).comp hfloor
  have hlo : Tendsto (fun t : ℝ ↦ ((⌊t⌋₊ : ℝ) / ((⌊t⌋₊ : ℝ) + 1)) *
      (-(1 / (⌊t⌋₊ : ℝ)) * Real.log (stableStripSupProb α c₀ (⌊t⌋₊ : ℝ))))
      atTop (𝓝 (stableExitRate α c₀)) := by
    simpa [one_mul] using hratio_lo.mul (hnat.comp hfloor)
  have hhi : Tendsto (fun t : ℝ ↦ (((⌊t⌋₊ : ℝ) + 1) / (⌊t⌋₊ : ℝ)) *
      (-(1 / ((⌊t⌋₊ + 1 : ℕ) : ℝ)) * Real.log (stableStripSupProb α c₀ ((⌊t⌋₊ + 1 : ℕ) : ℝ))))
      atTop (𝓝 (stableExitRate α c₀)) := by
    simpa [one_mul] using hratio_hi.mul ((hnat.comp (tendsto_add_atTop_nat 1)).comp hfloor)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hn1 : (1 : ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast (Nat.le_floor (by simpa using ht))
    have hnt : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
    have htlt : t ≤ ((⌊t⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact (Nat.lt_floor_add_one t).le
    have hlog_le := Real.log_le_log
      ((hu_pos (⌊t⌋₊ + 1)).trans_le (stableStripSupProb_antitoneOn α c₀
        (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (Nat.cast_nonneg _)) htlt))
      (stableStripSupProb_antitoneOn α c₀ (mem_Ici.mpr (Nat.cast_nonneg _))
        (mem_Ici.mpr (by linarith)) hnt)
    have hlog_nonpos := Real.log_nonpos (stableStripSupProb_nonneg α c₀ ⌊t⌋₊)
      (stableStripSupProb_le_one α c₀ ⌊t⌋₊)
    have h1 : ((⌊t⌋₊ : ℝ) / ((⌊t⌋₊ : ℝ) + 1)) * (-(1 / (⌊t⌋₊ : ℝ)) *
        Real.log (stableStripSupProb α c₀ ⌊t⌋₊)) =
        (1 / ((⌊t⌋₊ : ℝ) + 1)) * (-Real.log (stableStripSupProb α c₀ ⌊t⌋₊)) := by
      have : (⌊t⌋₊ : ℝ) ≠ 0 := by linarith
      field_simp
    rw [h1, show -(1 / t) * Real.log (stableStripSupProb α c₀ t) =
      (1 / t) * (-Real.log (stableStripSupProb α c₀ t)) by ring]
    exact mul_le_mul (one_div_le_one_div_of_le (by linarith) (by simpa using htlt))
      (neg_le_neg hlog_le) (neg_nonneg.mpr hlog_nonpos) (by positivity)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hn1 : (1 : ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast (Nat.le_floor (by simpa using ht))
    have hnt : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
    have htlt : t ≤ ((⌊t⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact (Nat.lt_floor_add_one t).le
    have hlog_ge := Real.log_le_log (hu_pos (⌊t⌋₊ + 1))
      (stableStripSupProb_antitoneOn α c₀ (mem_Ici.mpr (by linarith))
        (mem_Ici.mpr (Nat.cast_nonneg _)) htlt)
    have hlog_nonpos := Real.log_nonpos (stableStripSupProb_nonneg α c₀ t)
      (stableStripSupProb_le_one α c₀ t)
    have h1 : (((⌊t⌋₊ : ℝ) + 1) / (⌊t⌋₊ : ℝ)) * (-(1 / ((⌊t⌋₊ + 1 : ℕ) : ℝ)) *
        Real.log (stableStripSupProb α c₀ ((⌊t⌋₊ + 1 : ℕ) : ℝ))) =
        (1 / (⌊t⌋₊ : ℝ)) * (-Real.log (stableStripSupProb α c₀ ((⌊t⌋₊ + 1 : ℕ) : ℝ))) := by
      push_cast; have : (⌊t⌋₊ : ℝ) + 1 ≠ 0 := by linarith
      field_simp
    rw [h1, show -(1 / t) * Real.log (stableStripSupProb α c₀ t) =
      (1 / t) * (-Real.log (stableStripSupProb α c₀ t)) by ring]
    exact mul_le_mul (one_div_le_one_div_of_le (by linarith) hnt) (neg_le_neg hlog_ge)
      (neg_nonneg.mpr hlog_nonpos) (by positivity)

/-- Small-deviation exit-rate limit at the origin in `[-1/2, 1/2]` for
`strictlyAlphaStablePosProcess`:
`-(1 / t) * log P(∀ s ∈ [0, t], |Y_s| ≤ 1/2) → stableExitRate α c₀` as `t → ∞`. -/
theorem tendsto_neg_div_log_strictlyAlphaStablePosProcess_strip_half {α c₀ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀) :
    Tendsto (fun t : ℝ ↦ -(1 / t) * Real.log (strictlyAlphaStableLaw α c₀
        {ω | ∀ s ∈ Icc (0 : ℝ) t, |strictlyAlphaStablePosProcess α c₀ s ω| ≤ 1 / 2}).toReal)
      atTop (𝓝 (stableExitRate α c₀)) := by
  let P := strictlyAlphaStableLaw α c₀
  let p₀ (t : ℝ) : ℝ := (P {ω | ∀ s ∈ Icc (0 : ℝ) t,
    |strictlyAlphaStablePosProcess α c₀ s ω| ≤ 1 / 2}).toReal
  have hp₀_pos (t : ℝ) (ht : 0 ≤ t) : 0 < p₀ t :=
    ENNReal.toReal_pos (strictlyAlphaStablePosProcess_strip_pos hα1 hα2 hc₀
      (by norm_num) ht).ne' (measure_ne_top P _)
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [(tendsto_neg_div_log_stableStripSupProb hα1 hα2 hc₀).eventually
      (Ioi_mem_nhds ha), eventually_gt_atTop (0 : ℝ)] with t ht htp
    have hlog := Real.log_le_log (hp₀_pos t htp.le) (by
      simpa only [p₀, zero_add] using strip_stay_le_stableStripSupProb (α := α) (c₀ := c₀)
        (x := 0) (t := t) (by norm_num))
    exact ht.trans_le (by
      have := mul_le_mul_of_nonneg_left (neg_le_neg hlog) (by positivity : 0 ≤ 1 / t)
      linarith)
  · have hlim_eps : Tendsto (fun ε : ℝ ↦ stableExitRate α c₀ / (1 - 2 * ε) ^ α)
        (𝓝[>] 0) (𝓝 (stableExitRate α c₀)) := by
      have hc : ContinuousAt (fun ε : ℝ ↦ stableExitRate α c₀ / (1 - 2 * ε) ^ α) 0 :=
        continuousAt_const.div
          (((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).rpow
            continuousAt_const (Or.inl (by norm_num)))) (by norm_num)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    obtain ⟨ε, hε_b, hε_pos, hε_lt⟩ := ((hlim_eps.eventually (Iio_mem_nhds hb)).and
      (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8))).exists
    let lam : ℝ := 1 - 2 * ε
    have hlam_pos : 0 < lam := by dsimp [lam]; linarith
    have hlamα : 0 < lam ^ α := Real.rpow_pos_of_pos hlam_pos α
    let r : ℝ := 1 / 2 - ε
    have hr_pos : 0 < r := by dsimp [r]; linarith
    let M : ℕ := ⌈1 / ε⌉₊
    have hM_pos : 0 < M := Nat.ceil_pos.mpr (by positivity)
    have hrM : r / M ≤ ε / 2 := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hM_pos)]
      have : 1 ≤ (M : ℝ) * ε := (div_le_iff₀ hε_pos).mp (Nat.le_ceil (1 / ε))
      dsimp [r]; linarith
    let c (j : Fin M) : ℝ := -r + (2 * (j : ℝ) + 1) * (r / M)
    have hc_in (j : Fin M) : -(1 / 2 : ℝ) < c j - ε / 2 ∧ c j + ε / 2 < 1 / 2 := by
      have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
      have hjM : ((j : ℕ) + 1 : ℝ) ≤ M := by exact_mod_cast j.isLt
      have h1 : (2 * (j : ℝ) + 1) * (r / M) ≤ 2 * r := by
        rw [mul_div_assoc', div_le_iff₀ (Nat.cast_pos.mpr hM_pos)]; nlinarith
      have h2 : 0 < (2 * (j : ℝ) + 1) * (r / M) := by positivity
      dsimp [c, r] at *; exact ⟨by linarith, by linarith⟩
    let q (j : Fin M) : ℝ := (P {ω | (∀ s ∈ Icc (0 : ℝ) 1,
        -(1 / 2 : ℝ) < strictlyAlphaStablePosProcess α c₀ s ω ∧
        strictlyAlphaStablePosProcess α c₀ s ω < 1 / 2) ∧
      c j - ε / 2 < strictlyAlphaStablePosProcess α c₀ 1 ω ∧
      strictlyAlphaStablePosProcess α c₀ 1 ω < c j + ε / 2}).toReal
    have hq_pos (j : Fin M) : 0 < q j := ENNReal.toReal_pos
      (strictlyAlphaStablePosProcess_openTube_target_pos_unit hα1 hα2 hc₀
        continuousOn_const continuousOn_const (fun _ _ ↦ by norm_num) (by norm_num) (by norm_num)
        (hc_in j).1 (by linarith) (hc_in j).2).ne' (measure_ne_top P _)
    have hFin_ne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM_pos⟩, Finset.mem_univ _⟩
    let p_min : ℝ := (Finset.univ.image q).min' (hFin_ne.image q)
    have hp_min_pos : 0 < p_min := by
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hFin_ne.image q))
      dsimp [p_min]; rw [← hj]; exact hq_pos j
    have hp_min_le (j : Fin M) : p_min ≤ q j :=
      Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
    have hcover (y : ℝ) (hy : |y| ≤ r) : ∃ j : Fin M, |y - c j| ≤ ε / 2 := by
      have hyb := abs_le.mp hy
      let step : ℝ := 2 * r / M
      have hstep : 0 < step := by dsimp [step]; positivity
      let idx : ℕ := min (M - 1) ⌊(y + r) / step⌋₊
      have hidx_lt : idx < M := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hM_pos one_pos)
      refine ⟨⟨idx, hidx_lt⟩, (?_ : |y - c ⟨idx, hidx_lt⟩| ≤ r / M).trans hrM⟩
      have hlo : (idx : ℝ) * step ≤ y + r := (le_div_iff₀ hstep).mp
        ((Nat.cast_le.mpr (min_le_right _ _)).trans
          (Nat.floor_le (div_nonneg (by linarith) hstep.le)))
      have hhi : y + r ≤ ((idx : ℝ) + 1) * step := by
        by_cases hM1 : M - 1 ≤ ⌊(y + r) / step⌋₊
        · have hidx1 : (idx : ℝ) + 1 = M := by
            have : idx + 1 = M := by dsimp [idx]; rw [min_eq_left hM1]; omega
            exact_mod_cast this
          rw [hidx1]; dsimp [step]; field_simp; linarith
        · exact ((div_lt_iff₀ hstep).mp (by
            rw [show idx = ⌊(y + r) / step⌋₊ from min_eq_right (le_of_not_ge hM1)]
            exact Nat.lt_floor_add_one _)).le
      have hrew : y - c ⟨idx, hidx_lt⟩ = (y + r) - ((idx : ℝ) * step + r / M) := by
        dsimp [c, step]; ring
      have hstep_eq : step = 2 * (r / M) := by dsimp [step]; ring
      rw [hrew]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hbound (t : ℝ) (ht : 2 ≤ t) :
        (p_min / 2) * stableStripSupProb α c₀ ((t - 1) / lam ^ α) ≤ p₀ t := by
      let s' : ℝ := (t - 1) / lam ^ α
      have hs'_pos : 0 < s' := div_pos (by linarith) hlamα
      have hu_pos : 0 < stableStripSupProb α c₀ s' :=
        (hp₀_pos s' hs'_pos.le).trans_le (by
          simpa only [p₀, zero_add] using strip_stay_le_stableStripSupProb (α := α) (c₀ := c₀)
            (x := 0) (t := s') (by norm_num))
      obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hx₀_gt⟩ := exists_lt_of_lt_csSup
        (⟨_, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ : ((fun x : ℝ ↦ (strictlyAlphaStableLaw α c₀
          {ω | ∀ s ∈ Icc (0 : ℝ) s',
            |x + strictlyAlphaStablePosProcess α c₀ s ω| ≤ 1 / 2}).toReal) ''
          Icc (-(1 / 2 : ℝ)) (1 / 2)).Nonempty)
        (half_lt_self hu_pos)
      let y : ℝ := lam * x₀
      have hy_le : |y| ≤ r := by
        rw [abs_mul, abs_of_pos hlam_pos]
        exact (mul_le_mul_of_nonneg_left (abs_le.mpr hx₀) hlam_pos.le).trans_eq
          (by dsimp [lam, r]; ring)
      obtain ⟨j, hj⟩ := hcover y hy_le
      have hscale := strictlyAlphaStableLaw_strip_scale hα1 hα2 hc₀ hlam_pos x₀ (1 / 2) hs'_pos.le
      rw [show lam ^ α * s' = t - 1 by dsimp [s']; field_simp,
        show lam * (1 / 2 : ℝ) = r by dsimp [lam, r]; ring] at hscale
      let H : Set ℝ := Ioo (c j - ε / 2) (c j + ε / 2)
      have hmark := strictlyAlphaStableLaw_strip_add_eq hα1 hα2 hc₀ zero_le_one
        (by linarith : 0 ≤ t - 1) 0 (1 / 2) (H := H) measurableSet_Ioo
      rw [show 1 + (t - 1) = t by ring] at hmark
      have hlow_P : ENNReal.ofReal ((p_min / 2) * stableStripSupProb α c₀ s') ≤
          P {ω | ∀ s ∈ Icc (0 : ℝ) t, |strictlyAlphaStablePosProcess α c₀ s ω| ≤ 1 / 2} := by
        have hsub_ev : {ω | (∀ u ∈ Icc (0 : ℝ) t,
              |(0 : ℝ) + strictlyAlphaStablePosProcess α c₀ u ω| ≤ 1 / 2) ∧
              strictlyAlphaStablePosProcess α c₀ 1 ω ∈ H} ⊆
            {ω | ∀ s ∈ Icc (0 : ℝ) t, |strictlyAlphaStablePosProcess α c₀ s ω| ≤ 1 / 2} :=
          fun ω hω s hs ↦ by simpa only [zero_add] using hω.1 s hs
        refine le_trans ?_ (measure_mono hsub_ev)
        rw [hmark]
        let A : Set (Measure (ℝ × ℝ)) := {ω | (∀ u ∈ Icc (0 : ℝ) 1,
            |(0 : ℝ) + strictlyAlphaStablePosProcess α c₀ u ω| ≤ 1 / 2) ∧
            strictlyAlphaStablePosProcess α c₀ 1 ω ∈ H}
        have hPA : ENNReal.ofReal p_min ≤ P A := by
          refine (ENNReal.ofReal_le_ofReal (hp_min_le j)).trans ?_
          rw [ENNReal.ofReal_toReal (measure_ne_top P _)]
          exact measure_mono fun ω ⟨h1, h2, h3⟩ ↦
            ⟨fun s hs ↦ by rw [zero_add]; exact abs_le.mpr ⟨(h1 s hs).1.le, (h1 s hs).2.le⟩,
              ⟨h2, h3⟩⟩
        have hker : ∀ ω ∈ A, ENNReal.ofReal (stableStripSupProb α c₀ s' / 2) ≤
            P {ω' | ∀ v ∈ Icc (0 : ℝ) (t - 1),
              |(0 : ℝ) + strictlyAlphaStablePosProcess α c₀ 1 ω +
                strictlyAlphaStablePosProcess α c₀ v ω'| ≤ 1 / 2} := fun ω hω ↦ by
          refine (ENNReal.ofReal_le_ofReal hx₀_gt.le).trans ?_
          rw [ENNReal.ofReal_toReal (measure_ne_top P _), hscale]
          refine measure_mono fun ω' hω' v hv ↦ ?_
          have h1 : |strictlyAlphaStablePosProcess α c₀ 1 ω - c j| ≤ ε / 2 :=
            abs_le.mpr ⟨by linarith [hω.2.1], by linarith [hω.2.2]⟩
          have hdiff : |strictlyAlphaStablePosProcess α c₀ 1 ω - y| ≤ ε := by
            rw [show strictlyAlphaStablePosProcess α c₀ 1 ω - y =
              (strictlyAlphaStablePosProcess α c₀ 1 ω - c j) + (c j - y) by ring]
            exact (abs_add_le _ _).trans (by rw [abs_sub_comm (c j) y]; linarith)
          rw [zero_add, show strictlyAlphaStablePosProcess α c₀ 1 ω +
              strictlyAlphaStablePosProcess α c₀ v ω' =
              (strictlyAlphaStablePosProcess α c₀ 1 ω - y) +
                (y + strictlyAlphaStablePosProcess α c₀ v ω') by ring]
          have hv' : |y + strictlyAlphaStablePosProcess α c₀ v ω'| ≤ 1 / 2 - ε := hω' v hv
          exact (abs_add_le _ _).trans (by linarith)
        calc ENNReal.ofReal ((p_min / 2) * stableStripSupProb α c₀ s')
            = ENNReal.ofReal (stableStripSupProb α c₀ s' / 2) * ENNReal.ofReal p_min := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
          _ ≤ ENNReal.ofReal (stableStripSupProb α c₀ s' / 2) * P A := mul_le_mul_right hPA _
          _ = ∫⁻ _ in A, ENNReal.ofReal (stableStripSupProb α c₀ s' / 2) ∂P :=
              (setLIntegral_const _ _).symm
          _ ≤ _ := setLIntegral_mono_ae' (measurableSet_strictlyAlphaStablePosProcess_strip
              α c₀ 0 (1 / 2) zero_le_one |>.inter
              ((measurable_strictlyAlphaStablePosProcess α c₀ 1) measurableSet_Ioo))
              (ae_of_all _ hker)
      exact (ENNReal.toReal_ofReal (by positivity)).symm.trans_le
        (ENNReal.toReal_mono (measure_ne_top P _) hlow_P)
    have hscaled : Tendsto (fun t : ℝ ↦ (t - 1) / lam ^ α) atTop atTop :=
      (tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).atTop_div_const hlamα
    have hcoeff : Tendsto (fun t : ℝ ↦ (t - 1) / (t * lam ^ α)) atTop (𝓝 (1 / lam ^ α)) := by
      have h1 : Tendsto (fun t : ℝ ↦ (1 - 1 / t) / lam ^ α) atTop (𝓝 ((1 - 0) / lam ^ α)) :=
        (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)).div_const _
      rw [sub_zero] at h1
      exact h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by field_simp)
    have hconst : Tendsto (fun t : ℝ ↦ -(1 / t) * Real.log (p_min / 2)) atTop (𝓝 0) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).neg.mul_const
        (Real.log (p_min / 2)))
    have hupper : Tendsto (fun t : ℝ ↦ -(1 / t) * Real.log (p_min / 2) +
        ((t - 1) / (t * lam ^ α)) * (-(1 / ((t - 1) / lam ^ α)) *
          Real.log (stableStripSupProb α c₀ ((t - 1) / lam ^ α))))
        atTop (𝓝 (stableExitRate α c₀ / lam ^ α)) := by
      have h := hconst.add (hcoeff.mul
        ((tendsto_neg_div_log_stableStripSupProb hα1 hα2 hc₀).comp hscaled))
      rwa [zero_add, one_div, inv_mul_eq_div] at h
    filter_upwards [hupper.eventually (Iio_mem_nhds hε_b), eventually_ge_atTop (2 : ℝ)] with t ht h2
    have hu_pos : 0 < stableStripSupProb α c₀ ((t - 1) / lam ^ α) :=
      (hp₀_pos ((t - 1) / lam ^ α) (div_nonneg (by linarith) hlamα.le)).trans_le (by
        simpa only [p₀, zero_add] using strip_stay_le_stableStripSupProb (α := α) (c₀ := c₀)
          (x := 0) (t := (t - 1) / lam ^ α) (by norm_num))
    have hlog := Real.log_le_log (mul_pos (half_pos hp_min_pos) hu_pos) (hbound t h2)
    rw [Real.log_mul (half_pos hp_min_pos).ne' hu_pos.ne'] at hlog
    have hmul : -(1 / t) * Real.log (p₀ t) ≤ -(1 / t) * (Real.log (p_min / 2) +
        Real.log (stableStripSupProb α c₀ ((t - 1) / lam ^ α))) := by
      have := mul_le_mul_of_nonneg_left (neg_le_neg hlog) (by positivity : 0 ≤ 1 / t)
      linarith
    have heq : -(1 / t) * (Real.log (p_min / 2) +
        Real.log (stableStripSupProb α c₀ ((t - 1) / lam ^ α))) =
        -(1 / t) * Real.log (p_min / 2) + ((t - 1) / (t * lam ^ α)) *
          (-(1 / ((t - 1) / lam ^ α)) *
            Real.log (stableStripSupProb α c₀ ((t - 1) / lam ^ α))) := by
      have ht0 : t ≠ 0 := by linarith
      have ht1 : t - 1 ≠ 0 := by linarith
      field_simp [ht0, ht1, hlamα.ne']; ring
    exact (hmul.trans_eq heq).trans_lt ht

/-- Small-deviation exit-rate limit in any symmetric strip `[-r, r]` (`r > 0`) for
`strictlyAlphaStablePosProcess`: the rate scales as `stableExitRate α c₀ / (2 * r) ^ α`. -/
theorem tendsto_neg_div_log_strictlyAlphaStablePosProcess_strip {α c₀ r : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀) (hr : 0 < r) :
    Tendsto (fun t : ℝ ↦ -(1 / t) * Real.log (strictlyAlphaStableLaw α c₀
        {ω | ∀ s ∈ Icc (0 : ℝ) t, |strictlyAlphaStablePosProcess α c₀ s ω| ≤ r}).toReal)
      atTop (𝓝 (stableExitRate α c₀ / (2 * r) ^ α)) := by
  have h2r : 0 < 2 * r := by positivity
  have h2rα : 0 < (2 * r) ^ α := Real.rpow_pos_of_pos h2r α
  have h1 := ((tendsto_neg_div_log_strictlyAlphaStablePosProcess_strip_half hα1 hα2 hc₀).comp
    (tendsto_id.atTop_div_const h2rα)).div_const ((2 * r) ^ α)
  refine h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
  have hscale := strictlyAlphaStableLaw_strip_scale hα1 hα2 hc₀ (lam := (2 * r)⁻¹)
    (inv_pos.mpr h2r) 0 r ht.le
  simp only [mul_zero, zero_add, Real.inv_rpow h2r.le, inv_mul_eq_div,
    show (2 * r)⁻¹ * r = 1 / 2 by field_simp] at hscale
  change -(1 / (t / (2 * r) ^ α)) * Real.log (strictlyAlphaStableLaw α c₀
      {ω | ∀ s ∈ Icc (0 : ℝ) (t / (2 * r) ^ α),
        |strictlyAlphaStablePosProcess α c₀ s ω| ≤ 1 / 2}).toReal / (2 * r) ^ α =
    -(1 / t) * Real.log (strictlyAlphaStableLaw α c₀
      {ω | ∀ s ∈ Icc (0 : ℝ) t, |strictlyAlphaStablePosProcess α c₀ s ω| ≤ r}).toReal
  rw [hscale, mul_div_right_comm,
    show -(1 / (t / (2 * r) ^ α)) / (2 * r) ^ α = -(1 / t) by field_simp [h2rα.ne', ht.ne']]

/-- Small-deviation exit-rate limit in `[-1/2, 1/2]` for `strictlyAlphaStableNegProcess`. -/
theorem tendsto_neg_div_log_strictlyAlphaStableNegProcess_strip_half {α c₀ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀) :
    Tendsto (fun t : ℝ ↦ -(1 / t) * Real.log (strictlyAlphaStableLaw α c₀
        {ω | ∀ s ∈ Icc (0 : ℝ) t, |strictlyAlphaStableNegProcess α c₀ s ω| ≤ 1 / 2}).toReal)
      atTop (𝓝 (stableExitRate α c₀)) := by
  simpa only [strictlyAlphaStableNegProcess_def, abs_neg] using
    tendsto_neg_div_log_strictlyAlphaStablePosProcess_strip_half hα1 hα2 hc₀

/-- Small-deviation exit-rate limit in `[-r, r]` (`r > 0`) for `strictlyAlphaStableNegProcess`. -/
theorem tendsto_neg_div_log_strictlyAlphaStableNegProcess_strip {α c₀ r : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀) (hr : 0 < r) :
    Tendsto (fun t : ℝ ↦ -(1 / t) * Real.log (strictlyAlphaStableLaw α c₀
        {ω | ∀ s ∈ Icc (0 : ℝ) t, |strictlyAlphaStableNegProcess α c₀ s ω| ≤ r}).toReal)
      atTop (𝓝 (stableExitRate α c₀ / (2 * r) ^ α)) := by
  simpa only [strictlyAlphaStableNegProcess_def, abs_neg] using
    tendsto_neg_div_log_strictlyAlphaStablePosProcess_strip hα1 hα2 hc₀ hr

/-- Linearity of the exit rate in the intensity parameter `c₀ > 0`:
`stableExitRate α c₀ = c₀ * stableExitRate α 1`. -/
theorem stableExitRate_eq_mul_one {α c₀ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀) :
    stableExitRate α c₀ = c₀ * stableExitRate α 1 := by
  have h1 := tendsto_neg_div_log_strictlyAlphaStablePosProcess_strip_half hα1 hα2 hc₀
  have h2 := ((tendsto_neg_div_log_strictlyAlphaStablePosProcess_strip_half hα1 hα2 one_pos).comp
    (tendsto_id.const_mul_atTop hc₀)).const_mul c₀
  refine tendsto_nhds_unique h1 (h2.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_))
  have hsc := strictlyAlphaStableLaw_strip_scale_c0 hα1 hα2 hc₀ 0 (1 / 2) ht.le
  simp only [zero_add] at hsc
  change c₀ * (-(1 / (c₀ * t)) * Real.log (strictlyAlphaStableLaw α 1
      {ω | ∀ s ∈ Icc (0 : ℝ) (c₀ * t),
        |strictlyAlphaStablePosProcess α 1 s ω| ≤ 1 / 2}).toReal) =
    -(1 / t) * Real.log (strictlyAlphaStableLaw α c₀
      {ω | ∀ s ∈ Icc (0 : ℝ) t, |strictlyAlphaStablePosProcess α c₀ s ω| ≤ 1 / 2}).toReal
  rw [hsc, ← mul_assoc, show c₀ * -(1 / (c₀ * t)) = -(1 / t) by field_simp [hc₀.ne', ht.ne']]

/-- Non-vacuity witness at `α = 3 / 2`, `c₀ = 1`: `stableExitRate (3 / 2) 1 > 0` and gives the
exact exponential decay limit of strip survival probabilities. -/
theorem exists_stableExitRate_three_halves :
    0 < stableExitRate (3 / 2) 1 ∧
      Tendsto (fun t : ℝ ↦ -(1 / t) * Real.log (strictlyAlphaStableLaw (3 / 2) 1
          {ω | ∀ s ∈ Icc (0 : ℝ) t,
            |strictlyAlphaStablePosProcess (3 / 2) 1 s ω| ≤ 1 / 2}).toReal)
        atTop (𝓝 (stableExitRate (3 / 2) 1)) :=
  ⟨stableExitRate_pos (by norm_num) (by norm_num) one_pos,
    tendsto_neg_div_log_strictlyAlphaStablePosProcess_strip_half (by norm_num) (by norm_num)
      one_pos⟩

end StableExitRate

end ProbabilityTheory
