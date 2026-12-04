module

public import PaperLib.Probability.LevyProcess.StableExitRate
public import PaperLib.Probability.LevyProcess.StableProkhorov

import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.Law

/-!
# Lévy Open-Strip Return Bounds and Walk Block Machinery

This module establishes the space-time rescaled open-strip with terminal return-window lower bound
for totally skewed strictly $\alpha$-stable Lévy processes ($1 < \alpha < 2$), together with the
single-block degree-capped random walk lower bounds and Markovian prefix-extension step used to
assemble Mogul'skii small-deviation lower bounds.

## Main declarations

* `ProbabilityTheory.levy_openStrip_return_lower`,
  `ProbabilityTheory.levy_openStrip_return_lower_neg`: space-time rescaled open-strip with open
  terminal target-window lower bound for `strictlyAlphaStablePosD01` and
  `strictlyAlphaStableNegD01`.
* `ProbabilityTheory.gridMidpoint`, `ProbabilityTheory.mogCellCenter`,
  `ProbabilityTheory.blockEventSet`, `ProbabilityTheory.goodPrefixEvent`: cell-grid and walk-block
  event primitives for the Mogul'skii lower-bound block decomposition.
* `ProbabilityTheory.walk_block_cap_exp_lower`,
  `ProbabilityTheory.walk_block_cap_lower_of_bounded_ratio`: single-block degree-capped random walk
  open-strip and terminal-window lower bounds via functional Prokhorov convergence.
* `ProbabilityTheory.step_goodPrefixEvent_mul`: Markovian block-concatenation step propagating a
  lower bound on the enriched tube-and-cap prefix event across independent walk blocks.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Real Set WithLp
open TauCeti.Probability (IsPoissonRandomMeasure)
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology unitInterval

namespace ProbabilityTheory

/-! ### Section 1: Lévy Open-Strip with Return-Window Lower Bound -/

section LevyOpenStripReturn

private lemma lintegral_Ioi_pow_lt_top_of_good {α c₀ : ℝ} {ω : Measure (ℝ × ℝ)}
    (hω : ω ∈ alphaStableGoodSet α c₀) (m N : ℕ) :
    ∫⁻ p in Ioc (0 : ℝ) N ×ˢ Ioi ((2 : ℝ)⁻¹ ^ m), ENNReal.ofReal p.2 ∂ω < ∞ := by
  induction m with
  | zero => simpa using hω.2.1 N
  | succ k ih =>
    have hsplit :
        Ioi ((2 : ℝ)⁻¹ ^ (k + 1)) = alphaStableDyadicBand k ∪ Ioi ((2 : ℝ)⁻¹ ^ k) := by
      rw [alphaStableDyadicBand_def, Ioc_union_Ioi_eq_Ioi
        (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ k))]
    rw [hsplit, prod_union, lintegral_union (measurableSet_Ioc.prod measurableSet_Ioi)
      (Set.disjoint_prod.mpr (Or.inr (disjoint_left.mpr fun _ h1 h2 ↦
        not_lt_of_ge (by rw [alphaStableDyadicBand_def] at h1; exact h1.2) h2)))]
    exact ENNReal.add_lt_top.mpr ⟨hω.1 k N, ih⟩

private def shiftPRM (s : ℝ) (ω : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  (ω.restrict (Ioi s ×ˢ univ)).map (Prod.map (fun t ↦ t - s) id)

private lemma measurable_restrict_set' {X : Type*} [MeasurableSpace X] {s : Set X}
    (hs : MeasurableSet s) : Measurable (fun ω : Measure X ↦ ω.restrict s) :=
  Measure.measurable_measure.mpr fun A hA ↦ by
    simpa only [Measure.restrict_apply hA, comp_apply] using Measure.measurable_coe (hA.inter hs)

private lemma measurable_shiftPRM (s : ℝ) : Measurable (shiftPRM s) :=
  (Measure.measurable_map _ ((measurable_id.sub measurable_const).prodMap measurable_id)).comp
    (measurable_restrict_set' (measurableSet_Ioi.prod .univ))

private lemma measurePreserving_shiftPRM {α c₀ s : ℝ} (hs : 0 ≤ s) :
    MeasurePreserving (shiftPRM s) (strictlyAlphaStableLaw α c₀)
      (strictlyAlphaStableLaw α c₀) := by
  have hm1 : Measurable (fun t : ℝ ↦ t - s) := measurable_id.sub measurable_const
  have hint : ((strictlyAlphaStableIntensity α c₀).restrict (Ioi s ×ˢ univ)).map
      (Prod.map (fun t ↦ t - s) id) = strictlyAlphaStableIntensity α c₀ := by
    rw [strictlyAlphaStableIntensity_def, ← Measure.restrict_prod_eq_prod_univ,
      Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioi, max_eq_left hs,
      ← Measure.map_prod_map _ _ hm1 measurable_id, Measure.map_id]
    congr 1; ext A hA
    rw [Measure.map_apply hm1 hA, Measure.restrict_apply (hm1 hA), Measure.restrict_apply hA]
    have hpre : (fun t : ℝ ↦ t - s) ⁻¹' A ∩ Ioi s =
        (fun t : ℝ ↦ t + (-s)) ⁻¹' (A ∩ Ioi 0) := by
      ext t; simp only [mem_inter_iff, mem_preimage, mem_Ioi, sub_eq_add_neg]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩
    rw [hpre, measure_preimage_add_right]
  have hprm : IsPoissonRandomMeasure (strictlyAlphaStableLaw α c₀) (shiftPRM s)
      (strictlyAlphaStableIntensity α c₀) := by
    rw [← hint]
    exact ((isPRM_strictlyAlphaStableLaw α c₀).restrict (measurableSet_Ioi.prod .univ)).map
      (hm1.prodMap measurable_id)
  exact ⟨measurable_shiftPRM s, by
    simpa only [Measure.map_id] using
      (hprm.identDistrib (isPRM_strictlyAlphaStableLaw α c₀)).map_eq⟩

private lemma indepFun_restrict_Ioc_shiftPRM (α c₀ s : ℝ) :
    IndepFun (fun ω : Measure (ℝ × ℝ) ↦ ω.restrict (Ioc 0 s ×ˢ univ)) (shiftPRM s)
      (strictlyAlphaStableLaw α c₀) :=
  ((isPRM_strictlyAlphaStableLaw α c₀).indepFun_restrict (measurableSet_Ioc.prod .univ)
    (measurableSet_Ioi.prod .univ) (Set.disjoint_prod.mpr (Or.inl (disjoint_left.mpr fun _ h1 h2 ↦
      not_lt_of_ge h1.2 h2)))).comp measurable_id
    (Measure.measurable_map _ ((measurable_id.sub measurable_const).prodMap measurable_id))

private lemma ae_posProcess_add_eq {α c₀ s : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀) (hs : 0 ≤ s) :
    ∀ᵐ ω ∂strictlyAlphaStableLaw α c₀, ∀ v : ℝ, 0 ≤ v →
      strictlyAlphaStablePosProcess α c₀ (s + v) ω -
        strictlyAlphaStablePosProcess α c₀ s ω =
      strictlyAlphaStablePosProcess α c₀ v (shiftPRM s ω) := by
  filter_upwards [ae_alphaStableGoodSet hα1 hα2 hc₀,
    (measurePreserving_shiftPRM hs).quasiMeasurePreserving.ae
      (ae_alphaStableGoodSet hα1 hα2 hc₀)] with ω hω1 hω2 v hv
  obtain ⟨N, hN⟩ := exists_nat_ge (s + v)
  have hlim1 :=
    tendstoUniformlyOn_prmCompBand_Ioi_strictlyAlphaStablePosProcess hα1 hα2 hc₀ hω1 N
  have hlim2 :=
    tendstoUniformlyOn_prmCompBand_Ioi_strictlyAlphaStablePosProcess hα1 hα2 hc₀ hω2 N
  refine tendsto_nhds_unique ((hlim1.tendsto_at ⟨by linarith, hN⟩).sub
    (hlim1.tendsto_at ⟨hs, by linarith⟩))
    ((hlim2.tendsto_at ⟨hv, by linarith⟩).congr fun n ↦ ?_)
  have hlint : ∫⁻ p in Ioc (0 : ℝ) v ×ˢ Ioi ((2 : ℝ)⁻¹ ^ n),
      ENNReal.ofReal p.2 ∂(shiftPRM s ω) =
      ∫⁻ p in Ioc s (s + v) ×ˢ Ioi ((2 : ℝ)⁻¹ ^ n), ENNReal.ofReal p.2 ∂ω := by
    have hf : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2) :=
      ENNReal.measurable_ofReal.comp measurable_snd
    rw [shiftPRM, ← lintegral_indicator (measurableSet_Ioc.prod measurableSet_Ioi),
      lintegral_map (hf.indicator (measurableSet_Ioc.prod measurableSet_Ioi))
        (show Measurable (Prod.map (fun t : ℝ ↦ t - s) id) from
          (measurable_id.sub measurable_const).prodMap measurable_id),
      ← lintegral_indicator (measurableSet_Ioi.prod .univ),
      ← lintegral_indicator (measurableSet_Ioc.prod measurableSet_Ioi)]
    refine lintegral_congr fun ⟨t, x⟩ ↦ ?_
    by_cases h : (t, x) ∈ Ioc s (s + v) ×ˢ Ioi ((2 : ℝ)⁻¹ ^ n)
    · rw [indicator_of_mem (⟨h.1.1, trivial⟩ : (t, x) ∈ Ioi s ×ˢ (univ : Set ℝ)),
        indicator_of_mem (⟨⟨sub_pos.mpr h.1.1, sub_le_iff_le_add'.mpr h.1.2⟩, h.2⟩ :
          Prod.map (fun t ↦ t - s) id (t, x) ∈ Ioc (0 : ℝ) v ×ˢ Ioi ((2 : ℝ)⁻¹ ^ n)),
        indicator_of_mem h]; rfl
    · rw [indicator_of_notMem h]
      by_cases h1 : (t, x) ∈ Ioi s ×ˢ (univ : Set ℝ)
      · rw [indicator_of_mem h1, indicator_of_notMem fun (hm2 : Prod.map (fun t ↦ t - s) id
            (t, x) ∈ Ioc (0 : ℝ) v ×ˢ Ioi ((2 : ℝ)⁻¹ ^ n)) ↦
          h ⟨⟨h1.1, by have hle : t - s ≤ v := hm2.1.2; linarith⟩, hm2.2⟩]
      · rw [indicator_of_notMem h1]
  have hfin_sv : ∫⁻ p in Ioc (0 : ℝ) (s + v) ×ˢ Ioi ((2 : ℝ)⁻¹ ^ n),
      ENNReal.ofReal p.2 ∂ω ≠ ∞ :=
    ((lintegral_mono_set (μ := ω) (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2)
      (Set.prod_mono (Ioc_subset_Ioc_right hN) Subset.rfl)).trans_lt
      (lintegral_Ioi_pow_lt_top_of_good hω1 n N)).ne
  have hsplit : ∫⁻ p in Ioc (0 : ℝ) (s + v) ×ˢ Ioi ((2 : ℝ)⁻¹ ^ n), ENNReal.ofReal p.2 ∂ω =
      (∫⁻ p in Ioc (0 : ℝ) s ×ˢ Ioi ((2 : ℝ)⁻¹ ^ n), ENNReal.ofReal p.2 ∂ω) +
      (∫⁻ p in Ioc s (s + v) ×ˢ Ioi ((2 : ℝ)⁻¹ ^ n), ENNReal.ofReal p.2 ∂ω) := by
    rw [← lintegral_union (measurableSet_Ioc.prod measurableSet_Ioi)
      (Set.disjoint_prod.mpr (Or.inl (disjoint_left.mpr fun _ (h1 : _ ∈ Ioc _ _)
        (h2 : _ ∈ Ioc _ _) ↦ not_lt_of_ge h1.2 h2.1))),
      ← union_prod, Ioc_union_Ioc_eq_Ioc hs (by linarith)]
  simp only [prmCompBand_def, hv, hs, add_nonneg hs hv, ↓reduceIte, hlint, hsplit]
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top hfin_sv (by rw [hsplit]; exact le_self_add))
    (ne_top_of_le_ne_top hfin_sv (by rw [hsplit]; exact le_add_self))]; ring

private def truncLim (α c₀ u : ℝ) (μ : Measure (ℝ × ℝ)) : ℝ :=
  limUnder atTop fun n ↦
    prmCompBand (strictlyAlphaStableLevyMeasure α c₀) (Ioi ((2 : ℝ)⁻¹ ^ n)) u μ

private lemma measurable_truncLim (α c₀ u : ℝ) : Measurable (truncLim α c₀ u) :=
  (StronglyMeasurable.limUnder fun _ ↦
    (measurable_prmCompBand measurableSet_Ioi u).stronglyMeasurable).measurable

private lemma truncLim_restrict_eq {α c₀ s u : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀)
    {ω : Measure (ℝ × ℝ)} (hω : ω ∈ alphaStableGoodSet α c₀) (hu0 : 0 ≤ u) (hus : u ≤ s) :
    truncLim α c₀ u (ω.restrict (Ioc 0 s ×ˢ univ)) =
      strictlyAlphaStablePosProcess α c₀ u ω := by
  obtain ⟨N, hN⟩ := exists_nat_ge s
  refine ((tendstoUniformlyOn_prmCompBand_Ioi_strictlyAlphaStablePosProcess hα1 hα2 hc₀ hω
    N).tendsto_at ⟨hu0, hus.trans hN⟩ |>.congr fun n ↦ ?_).limUnder_eq
  simp only [prmCompBand_def, hu0, ↓reduceIte]; congr 2
  rw [Measure.restrict_restrict (measurableSet_Ioc.prod measurableSet_Ioi), Set.prod_inter_prod,
    inter_univ, inter_eq_left.mpr (Ioc_subset_Ioc_right hus)]

private def scaledPosD01 (α c₀ T : ℝ) (hT : 0 < T) (ω : Measure (ℝ × ℝ)) : SkorokhodD01 :=
  ⟨fun t : I ↦ T ^ (-(1 / α)) * strictlyAlphaStablePosProcess α c₀ (T * (t : ℝ)) ω, by
    let ι : I → ℝ≥0 := fun t ↦ ⟨T * (t : ℝ), mul_nonneg hT.le t.2.1⟩
    have hι : Continuous ι := (continuous_const.mul continuous_subtype_val).subtype_mk _
    have hcad := (isSpectrallyPositivePath_strictlyAlphaStablePosProcess α c₀ ω).1
    refine ⟨fun t _ ↦ ((hcad.isRightContinuous (ι t)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ι
        ((hι.tendsto t).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun s (hs : s ∈ Ioi t) ↦ NNReal.coe_lt_coe.mp
          (mul_lt_mul_of_pos_left (show (t : ℝ) < (s : ℝ) from hs) hT)))).const_mul _,
      fun t _ ↦ let ⟨L, hL⟩ := hcad.tendsto_nhdsLT (ι t)
      ⟨T ^ (-(1 / α)) * L, (hL.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ι
          ((hι.tendsto t).mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun s (hs : s ∈ Iio t) ↦ NNReal.coe_lt_coe.mp
            (mul_lt_mul_of_pos_left (show (s : ℝ) < (t : ℝ) from hs) hT)))).const_mul _⟩⟩⟩

private lemma measurable_scaledPosD01 (α c₀ T : ℝ) (hT : 0 < T) :
    Measurable (scaledPosD01 α c₀ T hT) := by
  change Measurable[inferInstance, inferInstance] (scaledPosD01 α c₀ T hT)
  rw [measurable_iff_comap_le, SkorokhodD01.instMeasurableSpace_eq_cylindricalMeasurableSpace,
    SkorokhodD01.cylindricalMeasurableSpace_def, MeasurableSpace.comap_iSup]
  refine iSup_le fun t ↦ ?_; rw [MeasurableSpace.comap_comp]
  exact ((measurable_strictlyAlphaStablePosProcess α c₀ (T * (t : ℝ))).const_mul _).comap_le

private lemma map_scaledPosD01_eq {α c₀ T : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀)
    (hT : 0 < T) :
    (strictlyAlphaStableLaw α c₀).map (scaledPosD01 α c₀ T hT) =
      (strictlyAlphaStableLaw α c₀).map (strictlyAlphaStablePosD01 α c₀) := by
  let P := strictlyAlphaStableLaw α c₀
  let Y := strictlyAlphaStablePosProcess α c₀
  have _ : IsProbabilityMeasure (P.map (scaledPosD01 α c₀ T hT)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_scaledPosD01 α c₀ T hT).aemeasurable).mpr
      inferInstance
  have _ : IsProbabilityMeasure (P.map (strictlyAlphaStablePosD01 α c₀)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_strictlyAlphaStablePosD01 α c₀).aemeasurable).mpr inferInstance
  refine SkorokhodD01.measure_eq_of_map_eval fun k t ↦ ?_
  classical
  let J : Finset I := Finset.univ.image t
  let proj : EuclideanSpace ℝ J → (Fin k → ℝ) := fun v i ↦
    v.ofLp ⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩
  have hproj : Measurable proj := measurable_pi_iff.mpr fun _ ↦
    (continuous_apply _).measurable.comp (PiLp.continuous_ofLp 2 _).measurable
  have hLp_eq : P.map (fun ω ↦ toLp 2 fun s : J ↦ scaledPosD01 α c₀ T hT ω s.1) =
      P.map (fun ω ↦ toLp 2 fun s : J ↦ strictlyAlphaStablePosD01 α c₀ ω s.1) := by
    have _ : IsFiniteMeasure (P.map (fun ω ↦ toLp 2 fun s : J ↦ scaledPosD01 α c₀ T hT ω s.1)) :=
      Measure.isFiniteMeasure_map _ _
    have _ : IsFiniteMeasure (P.map (fun ω ↦ toLp 2 fun s : J ↦
      strictlyAlphaStablePosD01 α c₀ ω s.1)) := Measure.isFiniteMeasure_map _ _
    refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
    have hLevy := isSpectrallyPositiveLevyProcess_strictlyAlphaStablePosProcess hα1 hα2 hc₀
    let e : Fin J.card ≃o J := J.orderIsoOfFin rfl
    let node : Fin (J.card + 1) → ℝ := Fin.cases 0 fun ℓ ↦ (e ℓ : ℝ)
    have hnode0 : node 0 = 0 := Fin.cases_zero
    have hnode_nn (i : Fin (J.card + 1)) : 0 ≤ node i := Fin.cases le_rfl (fun ℓ ↦ (e ℓ).1.2.1) i
    have hnode_mono : Monotone node := fun i j ↦ Fin.cases (fun _ ↦ hnode0 ▸ hnode_nn j) (fun ℓ₁ ↦
      Fin.cases (fun h ↦ (Fin.not_lt_zero _ (Fin.lt_of_lt_of_le (Fin.succ_pos ℓ₁) h)).elim)
        (fun _ h ↦ Subtype.coe_le_coe.mpr
          (Subtype.coe_le_coe.mpr (e.monotone (Fin.succ_le_succ_iff.mp h)))) j) i
    let η (ℓ : Fin J.card) : ℝ :=
      ∑ q ∈ Finset.univ.filter (fun q : Fin J.card ↦ ℓ ≤ q), ξ.ofLp (e q)
    have hchar_gen (S : ℝ) (hS : 0 < S) :
        charFun (P.map (fun ω ↦ toLp 2 fun s : J ↦ S ^ (-(1 / α)) * Y (S * (s.1 : ℝ)) ω)) ξ =
          ∏ ℓ : Fin J.card, Complex.exp (-(((node ℓ.succ - node ℓ.castSucc) * c₀ : ℝ) : ℂ) *
            ((|η ℓ| ^ α : ℝ) : ℂ) *
            (1 - Complex.I * (Real.sign (η ℓ) : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ))) := by
      let Δ (ℓ : Fin J.card) (ω : Measure (ℝ × ℝ)) : ℝ :=
        Y (S * node ℓ.succ) ω - Y (S * node ℓ.castSucc) ω
      have hΔ_indep : iIndepFun Δ P := hLevy.1.hasIndepIncrements J.card
        (fun i ↦ ⟨S * node i, mul_nonneg hS.le (hnode_nn i)⟩)
        (fun _ _ hij ↦ mul_le_mul_of_nonneg_left (hnode_mono hij) hS.le)
      have hΔ_meas (ℓ : Fin J.card) : Measurable (Δ ℓ) :=
        (measurable_strictlyAlphaStablePosProcess α c₀ _).sub
          (measurable_strictlyAlphaStablePosProcess α c₀ _)
      have hvec_meas : Measurable (fun ω ↦ toLp 2 fun s : J ↦
          S ^ (-(1 / α)) * Y (S * (s.1 : ℝ)) ω) :=
        (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun _ ↦
          (measurable_strictlyAlphaStablePosProcess α c₀ _).const_mul _)
      have htele (ω : Measure (ℝ × ℝ)) : ∀ i : Fin (J.card + 1),
          (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin J.card ↦ ℓ.castSucc < i), Δ ℓ ω) =
            Y (S * node i) ω := Fin.induction
        (by rw [show Finset.univ.filter (fun ℓ : Fin J.card ↦
              ℓ.castSucc < (0 : Fin (J.card + 1))) = ∅ by ext; simp,
            Finset.sum_empty, hnode0, mul_zero]
            exact (strictlyAlphaStablePosProcess_zero α c₀ ω).symm)
        fun q ih ↦ by
          have hf : Finset.univ.filter (fun ℓ : Fin J.card ↦ ℓ.castSucc < q.succ) =
              insert q (Finset.univ.filter (fun ℓ : Fin J.card ↦ ℓ.castSucc < q.castSucc)) := by
            ext ℓ; simp [Fin.castSucc_lt_succ_iff, le_iff_eq_or_lt]
          rw [hf, Finset.sum_insert (by simp), ih]; dsimp only [Δ]; ring
      have hinner : (fun ω ↦ ⟪toLp 2 fun s : J ↦ S ^ (-(1 / α)) * Y (S * (s.1 : ℝ)) ω, ξ⟫) =
          fun ω ↦ ∑ ℓ : Fin J.card, (S ^ (-(1 / α)) * η ℓ) * Δ ℓ ω := by
        ext ω; rw [PiLp.inner_apply, ← e.toEquiv.sum_comp]; simp_rw [e.coe_toEquiv]
        have hlhs : (∑ q : Fin J.card, inner ℝ (S ^ (-(1 / α)) * Y (S * (e q : ℝ)) ω)
              (ξ.ofLp (e q))) = ∑ q : Fin J.card, ∑ ℓ : Fin J.card,
              if ℓ ≤ q then (S ^ (-(1 / α)) * ξ.ofLp (e q)) * Δ ℓ ω else 0 :=
          Finset.sum_congr rfl fun q _ ↦ by
            simp only [RCLike.inner_apply, conj_trivial]
            have hfilt : Finset.univ.filter (fun ℓ : Fin J.card ↦ ℓ ≤ q) =
                Finset.univ.filter (fun ℓ : Fin J.card ↦ ℓ.castSucc < q.succ) := by
              ext ℓ; simp [Fin.castSucc_lt_succ_iff]
            rw [show Y (S * (e q : ℝ)) ω = Y (S * node q.succ) ω from rfl, ← htele ω q.succ,
              ← hfilt, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
            exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
        rw [hlhs, Finset.sum_comm]
        exact Finset.sum_congr rfl fun ℓ _ ↦ by
          dsimp only [η]; rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_filter]
      rw [charFun_map_eq_charFun_map_inner_one hvec_meas.aemeasurable ξ, hinner]
      have hprod := congrFun ((hΔ_indep.comp (fun ℓ x ↦ (S ^ (-(1 / α)) * η ℓ) * x)
        (fun _ ↦ by fun_prop)).charFun_map_fun_sum_eq_prod
        (fun ℓ ↦ (hΔ_meas ℓ).aemeasurable.const_mul _)) (1 : ℝ)
      simp only [Finset.prod_apply] at hprod; rw [hprod]
      refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
      have hst : S * node ℓ.castSucc ≤ S * node ℓ.succ :=
        mul_le_mul_of_nonneg_left (hnode_mono ℓ.castSucc_le_succ) hS.le
      rw [charFun_map_mul_comp (hΔ_meas ℓ).aemeasurable, mul_one,
        hLevy.1.map_sub_eq (mul_nonneg hS.le (hnode_nn ℓ.castSucc)) hst,
        charFun_map_strictlyAlphaStablePosProcess hα1 hα2 hc₀ (sub_nonneg.mpr hst)]
      have hSp : 0 < S ^ (-(1 / α)) := Real.rpow_pos_of_pos hS _
      have habs : |S ^ (-(1 / α)) * η ℓ| ^ α = S⁻¹ * |η ℓ| ^ α := by
        rw [abs_mul, abs_of_pos hSp, Real.mul_rpow hSp.le (abs_nonneg _), ← Real.rpow_mul hS.le,
          neg_mul, one_div_mul_cancel (by linarith : α ≠ 0), Real.rpow_neg_one]
      have hsign : Real.sign (S ^ (-(1 / α)) * η ℓ) = Real.sign (η ℓ) := by
        rcases lt_trichotomy (η ℓ) 0 with hlt | heq | hgt
        · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hSp hlt), Real.sign_of_neg hlt]
        · simp [heq]
        · rw [Real.sign_of_pos (mul_pos hSp hgt), Real.sign_of_pos hgt]
      rw [habs, hsign]; congr 1
      have hSsubC : (((S * node ℓ.succ - S * node ℓ.castSucc) * c₀ : ℝ) : ℂ) *
          ((S⁻¹ * |η ℓ| ^ α : ℝ) : ℂ) =
          (((node ℓ.succ - node ℓ.castSucc) * c₀ : ℝ) : ℂ) * ((|η ℓ| ^ α : ℝ) : ℂ) := by
        exact_mod_cast (show (S * node ℓ.succ - S * node ℓ.castSucc) * c₀ * (S⁻¹ * |η ℓ| ^ α) =
          (node ℓ.succ - node ℓ.castSucc) * c₀ * |η ℓ| ^ α by field_simp [hS.ne'])
      calc -(((S * node ℓ.succ - S * node ℓ.castSucc) * c₀ : ℝ) : ℂ) *
            ((S⁻¹ * |η ℓ| ^ α : ℝ) : ℂ) *
            (1 - Complex.I * (Real.sign (η ℓ) : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ))
          = -((((S * node ℓ.succ - S * node ℓ.castSucc) * c₀ : ℝ) : ℂ) *
              ((S⁻¹ * |η ℓ| ^ α : ℝ) : ℂ)) *
            (1 - Complex.I * (Real.sign (η ℓ) : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) := by ring
        _ = _ := by rw [hSsubC]; ring
    rw [show (fun ω ↦ toLp 2 fun s : J ↦ scaledPosD01 α c₀ T hT ω s.1) =
          (fun ω ↦ toLp 2 fun s : J ↦ T ^ (-(1 / α)) * Y (T * (s.1 : ℝ)) ω) from rfl,
      hchar_gen T hT, ← hchar_gen 1 one_pos]
    congr 2; ext ω s; simp [Y]
  have hm_ev : Measurable (fun f : SkorokhodD01 ↦ fun i : Fin k ↦ f (t i)) :=
    Measurable.of_eval fun i ↦ SkorokhodD01.measurable_eval (t i)
  have hm_v1 : Measurable (fun ω ↦ toLp 2 fun s : J ↦ scaledPosD01 α c₀ T hT ω s.1) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun s : J ↦
      (SkorokhodD01.measurable_eval s.1).comp (measurable_scaledPosD01 α c₀ T hT))
  have hm_v2 : Measurable (fun ω ↦ toLp 2 fun s : J ↦ strictlyAlphaStablePosD01 α c₀ ω s.1) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun s : J ↦
      (SkorokhodD01.measurable_eval s.1).comp (measurable_strictlyAlphaStablePosD01 α c₀))
  rw [Measure.map_map hm_ev (measurable_scaledPosD01 α c₀ T hT),
    Measure.map_map hm_ev (measurable_strictlyAlphaStablePosD01 α c₀)]
  change P.map (proj ∘ fun ω ↦ toLp 2 fun s : J ↦ scaledPosD01 α c₀ T hT ω s.1) =
    P.map (proj ∘ fun ω ↦ toLp 2 fun s : J ↦ strictlyAlphaStablePosD01 α c₀ ω s.1)
  rw [← Measure.map_map hproj hm_v1, ← Measure.map_map hproj hm_v2, hLp_eq]

/-- **Lévy open-strip with return-window lower bound** (`strictlyAlphaStablePosD01`):
for $\alpha \in (1, 2)$, $c_0 > 0$, strip half-width $r > 0$, open target window
$(u, v) \subset (-r, r)$, and $\varepsilon > 0$, eventually as $T \to \infty$ the space-time
rescaled open-strip and open-endpoint probability on `SkorokhodD01` is bounded below by
$\exp(T (-C_*(\alpha, c_0)/(2r)^\alpha - \varepsilon))$. -/
theorem levy_openStrip_return_lower {α c₀ r u v ε : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀)
    (hr : 0 < r) (hru : -r < u) (huv : u < v) (hvr : v < r) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop,
      Real.exp (T * (-(stableExitRate α c₀ / (2 * r) ^ α) - ε)) ≤
        (strictlyAlphaStableLaw α c₀
          {ω | (-r / T ^ (1 / α)) < infFunctional (strictlyAlphaStablePosD01 α c₀ ω) ∧
            supFunctional (strictlyAlphaStablePosD01 α c₀ ω) < r / T ^ (1 / α) ∧
            u / T ^ (1 / α) < strictlyAlphaStablePosD01 α c₀ ω 1 ∧
            strictlyAlphaStablePosD01 α c₀ ω 1 < v / T ^ (1 / α)}).toReal := by
  let P := strictlyAlphaStableLaw α c₀
  let Y := strictlyAlphaStablePosProcess α c₀
  let rate : ℝ := stableExitRate α c₀ / (2 * r) ^ α
  have hcont_rate : ContinuousAt (fun δ : ℝ ↦ stableExitRate α c₀ / (2 * (r - 2 * δ)) ^ α) 0 :=
    continuousAt_const.div
      (((continuousAt_const.mul (continuousAt_const.sub
        (continuousAt_const.mul continuousAt_id))).rpow continuousAt_const
          (Or.inl (by linarith : 2 * (r - 2 * (0 : ℝ)) ≠ 0))))
      (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < 2 * (r - 2 * 0)) α).ne'
  obtain ⟨δ, hδ_rate, hδ_pos, hδ_lt⟩ :=
    (((hcont_rate.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (show stableExitRate α c₀ / (2 * (r - 2 * 0)) ^ α < rate + ε / 4 by
        dsimp [rate]; norm_num; linarith))).and
      (Ioo_mem_nhdsGT (lt_min (lt_min (by linarith : 0 < r / 4) (by linarith : 0 < (v - u) / 4))
        (lt_min (by linarith : 0 < (r + u) / 4) (by linarith : 0 < (r - v) / 4))))).exists
  have hδ_r : 4 * δ < r := by
    have := hδ_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _)); linarith
  have hδ_uv : 4 * δ < v - u := by
    have := hδ_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _)); linarith
  have hδ_ru : 4 * δ < r + u := by
    have := hδ_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have hδ_vr : 4 * δ < r - v := by
    have := hδ_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)); linarith
  let r' : ℝ := r - 2 * δ
  have hr' : 0 < r' := by dsimp [r']; linarith
  let Q : ℕ := ⌈4 * r' / δ⌉₊
  have hQ_pos : 0 < Q := Nat.ceil_pos.mpr (by positivity)
  let step : ℝ := 2 * r' / (Q : ℝ)
  have hstep_pos : 0 < step := by dsimp [step]; positivity
  have hstep_le : step ≤ δ / 2 := by
    dsimp [step]; rw [div_le_iff₀ (Nat.cast_pos.mpr hQ_pos)]
    linarith [(div_le_iff₀ hδ_pos).mp (Nat.le_ceil (4 * r' / δ))]
  let J (q : Fin Q) : Set ℝ :=
    if (q : ℕ) + 1 = Q then Icc (-r' + (q : ℝ) * step) r'
    else Ico (-r' + (q : ℝ) * step) (-r' + ((q : ℕ) + 1 : ℝ) * step)
  let center (q : Fin Q) : ℝ := -r' + ((q : ℝ) + 1 / 2) * step
  have hJ_meas (q : Fin Q) : MeasurableSet (J q) := by
    dsimp [J]; split_ifs <;> [exact measurableSet_Icc; exact measurableSet_Ico]
  have hJ_disj : Pairwise (Disjoint on J) := fun i j hij ↦ by
    wlog hlt : i < j generalizing i j
    · exact (this j i hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    have hi_ne : (i : ℕ) + 1 ≠ Q := by omega
    refine disjoint_left.mpr fun y hyi hyj ↦ ?_
    simp only [J, hi_ne, ↓reduceIte, mem_Ico] at hyi
    have hle : ((i : ℕ) + 1 : ℝ) ≤ (j : ℕ) := by exact_mod_cast hlt
    have hyj_lo : -r' + (j : ℝ) * step ≤ y := by dsimp [J] at hyj; split_ifs at hyj <;> exact hyj.1
    nlinarith
  have hJ_cover : Icc (-r') r' ⊆ ⋃ q : Fin Q, J q := fun y hy ↦ by
    let idx : ℕ := min (Q - 1) ⌊(y + r') / step⌋₊
    refine mem_iUnion.mpr ⟨⟨idx, lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hQ_pos one_pos)⟩, ?_⟩
    have hlo : -r' + (idx : ℝ) * step ≤ y := by
      have h1 := (le_div_iff₀ hstep_pos).mp ((Nat.cast_le.mpr (min_le_right (Q - 1)
        ⌊(y + r') / step⌋₊)).trans (Nat.floor_le (div_nonneg (by linarith [hy.1]) hstep_pos.le)))
      linarith
    dsimp only [J]; split_ifs with hlast
    · exact ⟨hlo, hy.2⟩
    · have hnot : ¬ Q - 1 ≤ ⌊(y + r') / step⌋₊ := fun h ↦ hlast (by
        dsimp [idx] at h ⊢; rw [min_eq_left h]; omega)
      have hhi := (div_lt_iff₀ hstep_pos).mp
        (min_eq_right (le_of_not_ge hnot) ▸ Nat.lt_floor_add_one ((y + r') / step))
      exact ⟨hlo, by linarith⟩
  have hQ_step : (Q : ℝ) * step = 2 * r' := by dsimp [step]; field_simp
  have hJ_near (q : Fin Q) {y : ℝ} (hy : y ∈ J q) : |y - center q| ≤ δ / 4 := by
    have hhi : y ≤ -r' + ((q : ℕ) + 1 : ℝ) * step := by
      dsimp [J] at hy; split_ifs at hy with hlast
      · rw [show ((q : ℕ) + 1 : ℝ) = Q by exact_mod_cast hlast, hQ_step]; linarith [hy.2]
      · exact hy.2.le
    have hlo : -r' + (q : ℝ) * step ≤ y := by dsimp [J] at hy; split_ifs at hy <;> exact hy.1
    dsimp [center]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hstep_pos_q (q : Fin Q) : ∃ ηq > 0, 0 < P
      {ω | (∀ t ∈ Icc (0 : ℝ) 1,
          (-(r - δ) - center q + δ / 4) + ηq ≤ Y t ω ∧
          Y t ω ≤ ((r - δ) - center q - δ / 4) - ηq) ∧
        (u - center q + δ / 4) + ηq ≤ Y 1 ω ∧ Y 1 ω ≤ (v - center q - δ / 4) - ηq} := by
    have hq1 : (q : ℝ) + 1 / 2 ≤ Q := by
      have : ((q : ℕ) + 1 : ℝ) ≤ Q := by exact_mod_cast q.isLt
      linarith
    have hc : -r' ≤ center q ∧ center q ≤ r' := by
      dsimp [center]; exact ⟨by nlinarith, by nlinarith⟩
    exact strictlyAlphaStablePosProcess_tube_target_pos hα1 hα2 hc₀ one_pos
      (f := fun _ ↦ -(r - δ) - center q + δ / 4) (g := fun _ ↦ (r - δ) - center q - δ / 4)
      (u := u - center q + δ / 4) (v := v - center q - δ / 4)
      continuousOn_const continuousOn_const (fun _ _ ↦ by dsimp [r'] at hc; linarith)
      (by dsimp [r'] at hc; linarith) (by dsimp [r'] at hc; linarith)
      (by linarith) (by linarith) (by linarith)
  choose ηq hηq_pos hBq_pos using hstep_pos_q
  let B (q : Fin Q) : Set (Measure (ℝ × ℝ)) :=
    {ω | (∀ t ∈ Icc (0 : ℝ) 1,
        (-(r - δ) - center q + δ / 4) + ηq q ≤ Y t ω ∧
        Y t ω ≤ ((r - δ) - center q - δ / 4) - ηq q) ∧
      (u - center q + δ / 4) + ηq q ≤ Y 1 ω ∧ Y 1 ω ≤ (v - center q - δ / 4) - ηq q}
  have hB_meas (q : Fin Q) : MeasurableSet (B q) :=
    (measurableSet_strictlyAlphaStablePosProcess_tube α c₀ zero_le_one
      continuousOn_const continuousOn_const).inter
      ((measurableSet_le measurable_const (measurable_strictlyAlphaStablePosProcess α c₀ 1)).inter
        (measurableSet_le (measurable_strictlyAlphaStablePosProcess α c₀ 1) measurable_const))
  let fB (q : Fin Q) : ℝ := (P (B q)).toReal
  have hFin_ne : (Finset.univ : Finset (Fin Q)).Nonempty := ⟨⟨0, hQ_pos⟩, Finset.mem_univ _⟩
  let p_min : ℝ := (Finset.univ.image fB).min' (hFin_ne.image fB)
  have hp_min_pos : 0 < p_min := by
    obtain ⟨q, -, hq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hFin_ne.image fB))
    dsimp [p_min]; rw [← hq]; exact ENNReal.toReal_pos (hBq_pos q).ne' (measure_ne_top P _)
  have hp_min_le (q : Fin Q) : ENNReal.ofReal p_min ≤ P (B q) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P (B q))]
    exact ENNReal.ofReal_le_ofReal
      (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩))
  have hstrip_lim : Tendsto (fun T : ℝ ↦ -(1 / (T - 1)) * Real.log (P
      {ω | ∀ s ∈ Icc (0 : ℝ) (T - 1), |Y s ω| ≤ r'}).toReal)
      atTop (𝓝 (stableExitRate α c₀ / (2 * r') ^ α)) :=
    (tendsto_neg_div_log_strictlyAlphaStablePosProcess_strip hα1 hα2 hc₀ hr').comp
      (tendsto_id.atTop_add tendsto_const_nhds)
  have hlog_pmin : Tendsto (fun T : ℝ ↦ Real.log p_min / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    hstrip_lim.eventually (Iio_mem_nhds (show stableExitRate α c₀ / (2 * r') ^ α <
      rate + ε / 2 by dsimp [r']; linarith)),
    hlog_pmin.eventually (Ioi_mem_nhds (show -(ε / 2) < 0 by linarith))] with T hT2 hstrip hpmin_ev
  have hT0 : 0 < T := by linarith
  have hs0 : 0 ≤ T - 1 := by linarith
  have hTα_pos : 0 < T ^ (1 / α) := Real.rpow_pos_of_pos hT0 _
  let U_open : Set SkorokhodD01 :=
    {f | (-r / T ^ (1 / α)) < infFunctional f ∧ supFunctional f < r / T ^ (1 / α) ∧
      u / T ^ (1 / α) < f 1 ∧ f 1 < v / T ^ (1 / α)}
  have hU_meas : MeasurableSet U_open :=
    (isOpen_strip_Ioo_endpoint (-r / T ^ (1 / α)) (r / T ^ (1 / α))
      (u / T ^ (1 / α)) (v / T ^ (1 / α))).measurableSet
  have hscale_eq : P (strictlyAlphaStablePosD01 α c₀ ⁻¹' U_open) =
      P (scaledPosD01 α c₀ T hT0 ⁻¹' U_open) := by
    rw [← Measure.map_apply (measurable_strictlyAlphaStablePosD01 α c₀) hU_meas,
      ← Measure.map_apply (measurable_scaledPosD01 α c₀ T hT0) hU_meas,
      map_scaledPosD01_eq hα1 hα2 hc₀ hT0]
  let E_T : Set (Measure (ℝ × ℝ)) :=
    {ω | (∀ t ∈ Icc (0 : ℝ) T, |Y t ω| ≤ r - δ) ∧ u < Y T ω ∧ Y T ω < v}
  have hE_sub : E_T ⊆ scaledPosD01 α c₀ T hT0 ⁻¹' U_open := fun ω ⟨hstripT, huT, hvT⟩ ↦ by
    have hpow_eq : T ^ (-(1 / α)) = (T ^ (1 / α))⁻¹ := Real.rpow_neg hT0.le _
    have hTα_inv : 0 ≤ (T ^ (1 / α))⁻¹ := inv_nonneg.mpr hTα_pos.le
    refine ⟨lt_of_lt_of_le (div_lt_div_of_pos_right (by linarith : -r < -(r - δ)) hTα_pos)
        (le_infFunctional fun t ↦ ?_),
      lt_of_le_of_lt (supFunctional_le fun t ↦ ?_)
        (div_lt_div_of_pos_right (by linarith : r - δ < r) hTα_pos), ?_, ?_⟩
    · change -(r - δ) / T ^ (1 / α) ≤ T ^ (-(1 / α)) * Y (T * (t : ℝ)) ω
      rw [hpow_eq, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left
        (abs_le.mp (hstripT (T * (t : ℝ)) ⟨mul_nonneg hT0.le t.2.1, by nlinarith [t.2.2]⟩)).1
        hTα_inv
    · change T ^ (-(1 / α)) * Y (T * (t : ℝ)) ω ≤ (r - δ) / T ^ (1 / α)
      rw [hpow_eq, div_eq_inv_mul (r - δ)]
      exact mul_le_mul_of_nonneg_left
        (abs_le.mp (hstripT (T * (t : ℝ)) ⟨mul_nonneg hT0.le t.2.1, by nlinarith [t.2.2]⟩)).2
        hTα_inv
    · change u / T ^ (1 / α) < T ^ (-(1 / α)) * Y (T * 1) ω
      rw [mul_one, hpow_eq, div_eq_inv_mul u]
      exact mul_lt_mul_of_pos_left huT (inv_pos.mpr hTα_pos)
    · change T ^ (-(1 / α)) * Y (T * 1) ω < v / T ^ (1 / α)
      rw [mul_one, hpow_eq, div_eq_inv_mul v]
      exact mul_lt_mul_of_pos_left hvT (inv_pos.mpr hTα_pos)
  let s : ℝ := T - 1
  let M₁ : Measure (ℝ × ℝ) → Measure (ℝ × ℝ) := fun ω ↦ ω.restrict (Ioc 0 s ×ˢ univ)
  let A_q (q : Fin Q) : Set (Measure (ℝ × ℝ)) :=
    {μ | (∀ r_q : ℚ, (r_q : ℝ) ∈ Icc (0 : ℝ) s → |truncLim α c₀ r_q μ| ≤ r') ∧
      |truncLim α c₀ s μ| ≤ r' ∧ truncLim α c₀ s μ ∈ J q}
  have hA_meas (q : Fin Q) : MeasurableSet (A_q q) := by
    have heq : A_q q = ({μ | ∀ rq : ℚ, (rq : ℝ) ∈ Icc (0 : ℝ) s → |truncLim α c₀ rq μ| ≤ r'} ∩
        ({μ | |truncLim α c₀ s μ| ≤ r'} ∩ {μ | truncLim α c₀ s μ ∈ J q})) := by ext μ; simp [A_q]
    rw [heq]
    refine MeasurableSet.inter ?_ ((measurableSet_le
      (continuous_abs.measurable.comp (measurable_truncLim α c₀ s)) measurable_const).inter
      ((measurable_truncLim α c₀ s) (hJ_meas q)))
    simp only [ofPred_forall]
    exact .iInter fun rq ↦ .iInter fun _ ↦ measurableSet_le
      (continuous_abs.measurable.comp (measurable_truncLim α c₀ rq)) measurable_const
  let Past (q : Fin Q) : Set (Measure (ℝ × ℝ)) :=
    {ω | (∀ t ∈ Icc (0 : ℝ) s, |Y t ω| ≤ r') ∧ Y s ω ∈ J q}
  have hPast_ae (q : Fin Q) : Past q =ᵐ[P] M₁ ⁻¹' A_q q := by
    filter_upwards [ae_alphaStableGoodSet hα1 hα2 hc₀] with ω hω
    have hrat : (∀ t ∈ Icc (0 : ℝ) s, |Y t ω| ≤ r') ↔
        (∀ rq : ℚ, (rq : ℝ) ∈ Icc (0 : ℝ) s → |Y rq ω| ≤ r') ∧ |Y s ω| ≤ r' := by
      simp only [abs_le]
      exact forall_Icc_le_iff_rat_and_right
        (isSpectrallyPositivePath_strictlyAlphaStablePosProcess α c₀ ω).1 hs0
        continuousOn_const continuousOn_const
    change ((∀ t ∈ Icc (0 : ℝ) s, |Y t ω| ≤ r') ∧ Y s ω ∈ J q) ↔
      ((∀ rq : ℚ, (rq : ℝ) ∈ Icc (0 : ℝ) s → |truncLim α c₀ rq (M₁ ω)| ≤ r') ∧
        |truncLim α c₀ s (M₁ ω)| ≤ r' ∧ truncLim α c₀ s (M₁ ω) ∈ J q)
    rw [hrat, truncLim_restrict_eq hα1 hα2 hc₀ hω hs0 le_rfl]
    refine ⟨fun ⟨⟨hq, hs1⟩, hs2⟩ ↦ ⟨fun rq hrq ↦ ?_, hs1, hs2⟩,
      fun ⟨hq, hs1, hs2⟩ ↦ ⟨⟨fun rq hrq ↦ ?_, hs1⟩, hs2⟩⟩
    · rw [truncLim_restrict_eq hα1 hα2 hc₀ hω hrq.1 hrq.2]; exact hq rq hrq
    · have := hq rq hrq; rwa [truncLim_restrict_eq hα1 hα2 hc₀ hω hrq.1 hrq.2] at this
  have hPast_meas (q : Fin Q) : MeasurableSet (Past q) := by
    have hst : MeasurableSet {ω | ∀ t ∈ Icc (0 : ℝ) s, |Y t ω| ≤ r'} := by
      simpa only [zero_add] using measurableSet_strictlyAlphaStablePosProcess_strip α c₀ 0 r' hs0
    exact hst.inter ((measurable_strictlyAlphaStablePosProcess α c₀ s) (hJ_meas q))
  have hUnion_sub_ae : (⋃ q : Fin Q, Past q ∩ (shiftPRM s ⁻¹' B q)) ≤ᵐ[P] E_T := by
    filter_upwards [ae_posProcess_add_eq hα1 hα2 hc₀ (s := s) hs0] with ω hω hmem
    obtain ⟨q, hPast_q, hB_q⟩ := mem_iUnion.mp hmem
    have hnear := abs_le.mp (hJ_near q hPast_q.2)
    have hinc1 : Y (s + 1) ω - Y s ω = Y 1 (shiftPRM s ω) := hω 1 zero_le_one
    rw [show s + 1 = T by dsimp [s]; ring] at hinc1
    refine ⟨fun t ht ↦ ?_, by linarith [hB_q.2.1, hηq_pos q], by linarith [hB_q.2.2, hηq_pos q]⟩
    by_cases hts : t ≤ s
    · exact (hPast_q.1 t ⟨ht.1, hts⟩).trans (by dsimp [r']; linarith)
    · have hv : t - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by dsimp [s]; linarith [ht.2]⟩
      have hinc : Y (s + (t - s)) ω - Y s ω = Y (t - s) (shiftPRM s ω) := hω (t - s) hv.1
      rw [show s + (t - s) = t by ring] at hinc
      have hbt := hB_q.1 (t - s) hv; rw [← hinc] at hbt
      exact abs_le.mpr ⟨by linarith [hηq_pos q], by linarith [hηq_pos q]⟩
  have hP_low : ENNReal.ofReal p_min * P {ω | ∀ t ∈ Icc (0 : ℝ) s, |Y t ω| ≤ r'} ≤ P E_T := by
    have hsum_past : P {ω | ∀ t ∈ Icc (0 : ℝ) s, |Y t ω| ≤ r'} ≤ ∑ q : Fin Q, P (Past q) := by
      refine (measure_mono (t := ⋃ q : Fin Q, Past q) fun ω hω ↦ ?_).trans_eq ?_
      · obtain ⟨q, hq⟩ := mem_iUnion.mp (hJ_cover (abs_le.mp (hω s ⟨hs0, le_rfl⟩)))
        exact mem_iUnion.mpr ⟨q, hω, hq⟩
      · rw [measure_iUnion (fun i j hij ↦ disjoint_left.mpr fun ω (h1 : ω ∈ Past i)
          (h2 : ω ∈ Past j) ↦ disjoint_left.mp (hJ_disj hij) h1.2 h2.2) hPast_meas, tsum_fintype]
    calc ENNReal.ofReal p_min * P {ω | ∀ t ∈ Icc (0 : ℝ) s, |Y t ω| ≤ r'}
        ≤ ENNReal.ofReal p_min * ∑ q : Fin Q, P (Past q) := mul_le_mul_right hsum_past _
      _ = ∑ q : Fin Q, P (Past q) * ENNReal.ofReal p_min := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ ≤ ∑ q : Fin Q, P (Past q) * P (B q) :=
          Finset.sum_le_sum fun q _ ↦ mul_le_mul_right (hp_min_le q) _
      _ = ∑ q : Fin Q, P (Past q ∩ (shiftPRM s ⁻¹' B q)) := Finset.sum_congr rfl fun q _ ↦ by
          have hind := (indepFun_iff_measure_inter_preimage_eq_mul.mp
            (indepFun_restrict_Ioc_shiftPRM α c₀ s)) (A_q q) (B q) (hA_meas q) (hB_meas q)
          rw [measure_congr (hPast_ae q), measure_congr ((hPast_ae q).inter EventuallyEqSet.rfl),
            hind, (measurePreserving_shiftPRM hs0).measure_preimage (hB_meas q).nullMeasurableSet]
      _ = P (⋃ q : Fin Q, Past q ∩ (shiftPRM s ⁻¹' B q)) := by
          rw [measure_iUnion (fun i j hij ↦ disjoint_left.mpr fun ω
            (h1 : ω ∈ Past i ∩ shiftPRM s ⁻¹' B i) (h2 : ω ∈ Past j ∩ shiftPRM s ⁻¹' B j) ↦
              disjoint_left.mp (hJ_disj hij) h1.1.2 h2.1.2)
            (fun q ↦ (hPast_meas q).inter (measurable_shiftPRM s (hB_meas q))), tsum_fintype]
      _ ≤ P E_T := measure_mono_ae hUnion_sub_ae
  have hreal_low : p_min * (P {ω | ∀ t ∈ Icc (0 : ℝ) s, |Y t ω| ≤ r'}).toReal ≤
      (P (strictlyAlphaStablePosD01 α c₀ ⁻¹' U_open)).toReal := by
    have h1 := ENNReal.toReal_mono (measure_ne_top P _)
      (hP_low.trans ((measure_mono hE_sub).trans_eq hscale_eq.symm))
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp_min_pos.le] at h1
  have hstrip_pos : 0 < (P {ω | ∀ t ∈ Icc (0 : ℝ) s, |Y t ω| ≤ r'}).toReal :=
    ENNReal.toReal_pos (strictlyAlphaStablePosProcess_strip_pos hα1 hα2 hc₀ hr' hs0).ne'
      (measure_ne_top P _)
  have hlog_strip : -((T - 1) * (rate + ε / 2)) ≤
      Real.log (P {ω | ∀ t ∈ Icc (0 : ℝ) s, |Y t ω| ≤ r'}).toReal := by
    have hT1 : 0 < T - 1 := by linarith
    have := mul_lt_mul_of_pos_left hstrip hT1
    have hrew : (T - 1) * (-(1 / (T - 1)) * Real.log (P {ω | ∀ t ∈ Icc (0 : ℝ) s,
        |Y t ω| ≤ r'}).toReal) =
        -(Real.log (P {ω | ∀ t ∈ Icc (0 : ℝ) s, |Y t ω| ≤ r'}).toReal) := by field_simp [hT1.ne']
    linarith
  have hrate_nn : 0 ≤ rate + ε / 2 := by
    dsimp [rate]; have := stableExitRate_pos hα1 hα2 hc₀; positivity
  have hlog_pmin_mul : -(T * (ε / 2)) < Real.log p_min := by
    have h1 : -(ε / 2) * T < Real.log p_min / T * T := mul_lt_mul_of_pos_right hpmin_ev hT0
    rw [div_mul_cancel₀ _ hT0.ne'] at h1; linarith
  calc Real.exp (T * (-rate - ε))
      ≤ Real.exp (Real.log p_min + Real.log (P {ω | ∀ t ∈ Icc (0 : ℝ) s, |Y t ω| ≤ r'}).toReal) :=
        Real.exp_le_exp.mpr (by nlinarith)
    _ = p_min * (P {ω | ∀ t ∈ Icc (0 : ℝ) s, |Y t ω| ≤ r'}).toReal := by
        rw [Real.exp_add, Real.exp_log hp_min_pos, Real.exp_log hstrip_pos]
    _ ≤ _ := hreal_low

/-- **Lévy open-strip with return-window lower bound** (`strictlyAlphaStableNegD01`):
spectrally negative counterpart of `levy_openStrip_return_lower`. -/
theorem levy_openStrip_return_lower_neg {α c₀ r u v ε : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀)
    (hr : 0 < r) (hru : -r < u) (huv : u < v) (hvr : v < r) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop,
      Real.exp (T * (-(stableExitRate α c₀ / (2 * r) ^ α) - ε)) ≤
        (strictlyAlphaStableLaw α c₀
          {ω | (-r / T ^ (1 / α)) < infFunctional (strictlyAlphaStableNegD01 α c₀ ω) ∧
            supFunctional (strictlyAlphaStableNegD01 α c₀ ω) < r / T ^ (1 / α) ∧
            u / T ^ (1 / α) < strictlyAlphaStableNegD01 α c₀ ω 1 ∧
            strictlyAlphaStableNegD01 α c₀ ω 1 < v / T ^ (1 / α)}).toReal := by
  filter_upwards [levy_openStrip_return_lower hα1 hα2 hc₀ hr (by linarith : -r < -v)
    (neg_lt_neg huv) (by linarith : -u < r) hε] with T hT
  refine hT.trans_eq (congrArg ENNReal.toReal (congrArg (strictlyAlphaStableLaw α c₀) ?_))
  ext ω
  have hneg : strictlyAlphaStableNegD01 α c₀ ω = -(strictlyAlphaStablePosD01 α c₀ ω) := by
    ext t; rfl
  simp only [mem_ofPred_eq, hneg, infFunctional_neg, SkorokhodD01.neg_apply,
    show supFunctional (-(strictlyAlphaStablePosD01 α c₀ ω)) =
      -infFunctional (strictlyAlphaStablePosD01 α c₀ ω) by
      rw [infFunctional_eq_neg_supFunctional_neg, neg_neg], neg_div]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

end LevyOpenStripReturn

/-! ### Section 2: Block Independence, Identical Distribution, and Cell Helpers -/

section BlockHelpers

private lemma sum_filter_lt_eq_sum_range {m r : ℕ} (hr : r ≤ m) (g : ℕ → ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < r), g i) = ∑ j ∈ Finset.range r, g j :=
  Finset.sum_bij (fun i _ ↦ (i : ℕ))
    (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_range.mp hj).trans_le hr⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩) (fun _ _ ↦ rfl)

/-- Uniform midpoint grid on `[lo, hi]` with mesh at most `δ`. -/
def gridMidpoint (lo hi δ : ℝ) (k : Fin (max 1 ⌈(hi - lo) / δ⌉₊)) : ℝ :=
  lo + ((k : ℝ) + 1 / 2) * ((hi - lo) / ((max 1 ⌈(hi - lo) / δ⌉₊ : ℕ) : ℝ))

lemma gridMidpoint_def (lo hi δ : ℝ) (k : Fin (max 1 ⌈(hi - lo) / δ⌉₊)) :
    gridMidpoint lo hi δ k =
      lo + ((k : ℝ) + 1 / 2) * ((hi - lo) / ((max 1 ⌈(hi - lo) / δ⌉₊ : ℕ) : ℝ)) := rfl

/-- Every point of `[lo, hi]` lies within `δ / 2` of some `gridMidpoint lo hi δ k`, and all
midpoints stay in `[lo, hi]`. -/
lemma gridMidpoint_approx {lo hi δ : ℝ} (hle : lo ≤ hi) (hδ : 0 < δ) :
    0 < max 1 ⌈(hi - lo) / δ⌉₊ ∧
      (∀ k, lo ≤ gridMidpoint lo hi δ k ∧ gridMidpoint lo hi δ k ≤ hi) ∧
      (∀ y ∈ Icc lo hi, ∃ k, |y - gridMidpoint lo hi δ k| ≤ δ / 2) := by
  let K : ℕ := max 1 ⌈(hi - lo) / δ⌉₊
  have hK_pos : 0 < K := lt_of_lt_of_le one_pos (le_max_left _ _)
  let step : ℝ := (hi - lo) / (K : ℝ)
  have hstep_nn : 0 ≤ step := div_nonneg (sub_nonneg.mpr hle) (Nat.cast_nonneg K)
  have hstep_le : step ≤ δ := by
    dsimp [step]; rw [div_le_iff₀ (Nat.cast_pos.mpr hK_pos)]
    by_cases h0 : hi - lo ≤ 0
    · linarith [mul_nonneg (Nat.cast_nonneg K) hδ.le]
    · have hceil := (div_le_iff₀ hδ).mp (Nat.le_ceil ((hi - lo) / δ))
      have hK_ge : (⌈(hi - lo) / δ⌉₊ : ℝ) ≤ K := Nat.cast_le.mpr (le_max_right _ _)
      nlinarith
  have hK_step : (K : ℝ) * step = hi - lo := by dsimp [step]; field_simp
  refine ⟨hK_pos, fun k ↦ ?_, fun y hy ↦ ?_⟩
  · have hk1 : (k : ℝ) + 1 / 2 ≤ K := by
      have : ((k : ℕ) + 1 : ℝ) ≤ K := by exact_mod_cast k.isLt
      linarith
    have hgm : gridMidpoint lo hi δ k = lo + ((k : ℝ) + 1 / 2) * step := rfl
    rw [hgm]
    exact ⟨by nlinarith, by nlinarith⟩
  · by_cases h0 : step = 0
    · have hhi_eq : hi = lo := by
        dsimp [step] at h0
        rcases div_eq_zero_iff.mp h0 with hsub | hK0
        · linarith
        · exact absurd hK0 (Nat.cast_pos.mpr hK_pos).ne'
      have hy_eq : y = lo := le_antisymm (hy.2.trans_eq hhi_eq) hy.1
      refine ⟨⟨0, hK_pos⟩, ?_⟩
      have hgm0 : gridMidpoint lo hi δ ⟨0, hK_pos⟩ = lo + (((0 : ℕ) : ℝ) + 1 / 2) * step := rfl
      rw [hgm0, h0, mul_zero, add_zero, hy_eq, sub_self, abs_zero]; positivity
    · have hst_pos : 0 < step := lt_of_le_of_ne hstep_nn (Ne.symm h0)
      let idx : ℕ := min (K - 1) ⌊(y - lo) / step⌋₊
      have hidx_lt : idx < K := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hK_pos one_pos)
      refine ⟨⟨idx, hidx_lt⟩, ?_⟩
      have hlo : (idx : ℝ) * step ≤ y - lo :=
        (le_div_iff₀ hst_pos).mp ((Nat.cast_le.mpr (min_le_right (K - 1) ⌊(y - lo) / step⌋₊)).trans
          (Nat.floor_le (div_nonneg (sub_nonneg.mpr hy.1) hst_pos.le)))
      have hhi : y - lo ≤ ((idx : ℝ) + 1) * step := by
        by_cases hlast : K - 1 ≤ ⌊(y - lo) / step⌋₊
        · have hidx1 : (idx : ℝ) + 1 = K := by
            have : idx + 1 = K := by dsimp [idx]; rw [min_eq_left hlast]; omega
            exact_mod_cast this
          rw [hidx1, hK_step]; linarith [hy.2]
        · have hidx_eq : idx = ⌊(y - lo) / step⌋₊ := min_eq_right (le_of_not_ge hlast)
          have hlt : (y - lo) / step < (idx : ℝ) + 1 := by
            rw [hidx_eq]; exact Nat.lt_floor_add_one _
          exact ((div_lt_iff₀ hst_pos).mp hlt).le
      have hrew : y - gridMidpoint lo hi δ ⟨idx, hidx_lt⟩ =
          (y - lo) - ((idx : ℝ) + 1 / 2) * step := by
        change y - (lo + ((idx : ℝ) + 1 / 2) * step) = _; ring
      rw [hrew]; exact abs_le.mpr ⟨by linarith, by linarith⟩

private def mogCell (η : ℝ) : Fin 4 → Set ℝ
  | ⟨0, _⟩ => Icc (-η) (-(η / 2))
  | ⟨1, _⟩ => Ioc (-(η / 2)) 0
  | ⟨2, _⟩ => Ioc 0 (η / 2)
  | ⟨3, _⟩ => Ioc (η / 2) η

/-- Midpoint of the `q`-th quarter-interval in the four-cell partition of `[-η, η]`. -/
def mogCellCenter (η : ℝ) (q : Fin 4) : ℝ := -η + (2 * (q : ℝ) + 1) * (η / 4)

lemma mogCellCenter_def (η : ℝ) (q : Fin 4) :
    mogCellCenter η q = -η + (2 * (q : ℝ) + 1) * (η / 4) := rfl

private lemma measurableSet_mogCell (η : ℝ) (q : Fin 4) : MeasurableSet (mogCell η q) := by
  fin_cases q <;> simp only [mogCell] <;> first | exact measurableSet_Icc | exact measurableSet_Ioc

private lemma pairwiseDisjoint_mogCell (η : ℝ) : Pairwise (Disjoint on mogCell η) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  all_goals
    simp only [Function.onFun, mogCell, Set.disjoint_left, mem_Icc, mem_Ioc]
    rintro _ ⟨_, _⟩ ⟨_, _⟩; linarith

private lemma cover_mogCell {η w : ℝ} (hw : |w| ≤ η) : ∃ q : Fin 4, w ∈ mogCell η q := by
  have hwb := abs_le.mp hw
  by_cases h1 : w ≤ -(η / 2)
  · exact ⟨0, hwb.1, h1⟩
  · by_cases h2 : w ≤ 0
    · exact ⟨1, not_le.mp h1, h2⟩
    · by_cases h3 : w ≤ η / 2
      · exact ⟨2, not_le.mp h2, h3⟩
      · exact ⟨3, not_le.mp h3, hwb.2⟩

private lemma abs_sub_mogCellCenter_le {η w : ℝ} {q : Fin 4}
    (hw : w ∈ mogCell η q) : |w - mogCellCenter η q| ≤ η / 4 := by
  fin_cases q
  all_goals
    simp only [mogCell, mogCellCenter, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      mem_Icc, mem_Ioc] at hw ⊢
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Each four-cell midpoint `mogCellCenter η q` satisfies `|mogCellCenter η q| ≤ 3 * η / 4`. -/
lemma abs_mogCellCenter_le {η : ℝ} (hη : 0 ≤ η) (q : Fin 4) :
    |mogCellCenter η q| ≤ 3 * η / 4 := by
  fin_cases q <;> dsimp [mogCellCenter] <;> push_cast
  all_goals exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma map_shift_block_eq {Ω α_t : Type*} [MeasurableSpace Ω] [MeasurableSpace α_t]
    {P : Measure Ω} {Z : ℕ → Ω → α_t}
    (hIndep : iIndepFun Z P) (hIdent : ∀ k, IdentDistrib (Z k) (Z 0) P P) (j₀ len : ℕ) :
    P.map (fun ω (i : Fin len) ↦ Z (j₀ + i) ω) = P.map (fun ω (i : Fin len) ↦ Z i ω) := by
  have hmeas (k : ℕ) : AEMeasurable (Z k) P := (hIdent k).aemeasurable_fst
  rw [iIndepFun.map_fun_eq_pi_map (fun i : Fin len ↦ hmeas (j₀ + i))
      (hIndep.precomp fun _ _ h ↦ Fin.ext (Nat.add_left_cancel h)),
    iIndepFun.map_fun_eq_pi_map (fun i : Fin len ↦ hmeas i) (hIndep.precomp Fin.val_injective)]
  congr 1; ext i : 1; exact (hIdent (j₀ + i)).map_eq.trans (hIdent i).map_eq.symm

private lemma block_step_measure_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {υ : ℕ → Ω → ℕ}
    (hIndep : iIndepFun (fun j ω ↦ (X j ω, υ j ω)) P)
    (hIdent : ∀ k, IdentDistrib (fun ω ↦ (X k ω, υ k ω)) (fun ω ↦ (X 0 ω, υ 0 ω)) P P)
    (j₀ len : ℕ) {Q : ℕ} {Past : Set Ω}
    (hPast_eq : ∃ S : Set (Fin j₀ → ℝ × ℕ), MeasurableSet S ∧
      Past = (fun ω (i : Fin j₀) ↦ (X i ω, υ i ω)) ⁻¹' S)
    {Cell : Fin Q → Set ℝ} (hCell_disj : Pairwise (Disjoint on Cell))
    (hCell_meas : ∀ q, MeasurableSet (Cell q)) (z m cn : ℝ)
    (hCover : ∀ ω ∈ Past, ∃ q : Fin Q, (z + ∑ i ∈ Finset.range j₀, X i ω) / cn - m ∈ Cell q)
    {Bset : Fin Q → Set (Fin len → ℝ × ℕ)} (hB_meas : ∀ q, MeasurableSet (Bset q)) :
    (⨅ q : Fin Q, P ((fun ω (i : Fin len) ↦ (X i ω, υ i ω)) ⁻¹' Bset q)) * P Past ≤
      P (⋃ q : Fin Q, (Past ∩ {ω | (z + ∑ i ∈ Finset.range j₀, X i ω) / cn - m ∈ Cell q}) ∩
        ((fun ω (i : Fin len) ↦ (X (j₀ + i) ω, υ (j₀ + i) ω)) ⁻¹' Bset q)) := by
  let Z (j : ℕ) (ω : Ω) : ℝ × ℕ := (X j ω, υ j ω)
  have hZ_meas (j : ℕ) : AEMeasurable (Z j) P := (hIdent j).aemeasurable_fst
  obtain ⟨Spast, hSpast_m, rfl⟩ := hPast_eq
  let V₁ (ω : Ω) (i : Fin j₀) : ℝ × ℕ := Z i ω
  let V₂ (ω : Ω) (i : Fin len) : ℝ × ℕ := Z (j₀ + i) ω
  let V₀ (ω : Ω) (i : Fin len) : ℝ × ℕ := Z i ω
  let emb₁ : (Finset.range j₀ → ℝ × ℕ) → (Fin j₀ → ℝ × ℕ) :=
    fun f i ↦ f ⟨i.1, Finset.mem_range.mpr i.2⟩
  let emb₂ : (Finset.Ico j₀ (j₀ + len) → ℝ × ℕ) → (Fin len → ℝ × ℕ) :=
    fun f i ↦ f ⟨j₀ + i.1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
  have hind_V : IndepFun V₁ V₂ P :=
    (hIndep.indepFun_finset₀ (Finset.range j₀) (Finset.Ico j₀ (j₀ + len))
      (Finset.disjoint_left.mpr fun _ hk1 hk2 ↦
        (Finset.mem_range.mp hk1).not_ge (Finset.mem_Ico.mp hk2).1) hZ_meas).comp
      (φ := emb₁) (ψ := emb₂)
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  let wMap : (Fin j₀ → ℝ × ℕ) → ℝ := fun f ↦ (z + ∑ i : Fin j₀, (f i).1) / cn - m
  have hwMap_m : Measurable wMap :=
    (((Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_fst.comp (measurable_pi_apply i)).const_add z).div_const cn).sub_const m
  have hw_eq (ω : Ω) : (z + ∑ i ∈ Finset.range j₀, X i ω) / cn - m = wMap (V₁ ω) := by
    dsimp only [wMap, V₁, Z]; rw [Fin.sum_univ_eq_sum_range (fun i ↦ X i ω)]
  let S_q (q : Fin Q) : Set (Fin j₀ → ℝ × ℕ) := Spast ∩ (wMap ⁻¹' Cell q)
  have hSq_m (q : Fin Q) : MeasurableSet (S_q q) := hSpast_m.inter (hwMap_m (hCell_meas q))
  have hCell_pre (q : Fin Q) :
      (V₁ ⁻¹' Spast) ∩ {ω | (z + ∑ i ∈ Finset.range j₀, X i ω) / cn - m ∈ Cell q} =
        V₁ ⁻¹' S_q q := by ext ω; simp only [S_q, mem_inter_iff, mem_preimage, mem_ofPred_eq, hw_eq]
  have hm1 : AEMeasurable V₁ P := aemeasurable_pi_iff.mpr fun i ↦ hZ_meas i
  have hm2 : AEMeasurable V₂ P := aemeasurable_pi_iff.mpr fun i ↦ hZ_meas (j₀ + i)
  have hm0 : AEMeasurable V₀ P := aemeasurable_pi_iff.mpr fun i ↦ hZ_meas i
  have hshift_prob (q : Fin Q) : P (V₂ ⁻¹' Bset q) = P (V₀ ⁻¹' Bset q) := by
    rw [← Measure.map_apply_of_aemeasurable hm2 (hB_meas q),
      ← Measure.map_apply_of_aemeasurable hm0 (hB_meas q), map_shift_block_eq hIndep hIdent j₀ len]
  have hPast_sum : P (V₁ ⁻¹' Spast) ≤ ∑ q : Fin Q, P (V₁ ⁻¹' S_q q) := by
    refine (measure_mono (t := ⋃ q : Fin Q, V₁ ⁻¹' S_q q) fun ω hω ↦ ?_).trans_eq ?_
    · obtain ⟨q, hq⟩ := hCover ω hω
      exact mem_iUnion.mpr ⟨q, by rw [← hCell_pre q]; exact ⟨hω, hq⟩⟩
    · rw [measure_iUnion₀ (fun i j hij ↦ (disjoint_left.mpr fun ω
        (h1 : ω ∈ V₁ ⁻¹' S_q i) (h2 : ω ∈ V₁ ⁻¹' S_q j) ↦
          disjoint_left.mp (hCell_disj hij) h1.2 h2.2).aedisjoint)
        (fun q ↦ hm1.nullMeasurable (hSq_m q)), tsum_fintype]
  let c_inf : ℝ≥0∞ := ⨅ q : Fin Q, P (V₀ ⁻¹' Bset q)
  calc c_inf * P (V₁ ⁻¹' Spast)
      ≤ c_inf * ∑ q : Fin Q, P (V₁ ⁻¹' S_q q) := mul_le_mul_right hPast_sum _
    _ = ∑ q : Fin Q, P (V₁ ⁻¹' S_q q) * c_inf := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ ≤ ∑ q : Fin Q, P (V₁ ⁻¹' S_q q) * P (V₂ ⁻¹' Bset q) :=
        Finset.sum_le_sum fun q _ ↦ by rw [hshift_prob q]; exact mul_le_mul_right (iInf_le _ q) _
    _ = ∑ q : Fin Q, P ((V₁ ⁻¹' S_q q) ∩ (V₂ ⁻¹' Bset q)) :=
        Finset.sum_congr rfl fun q _ ↦
          (hind_V.measure_inter_preimage_eq_mul _ _ (hSq_m q) (hB_meas q)).symm
    _ = P (⋃ q : Fin Q, (V₁ ⁻¹' S_q q) ∩ (V₂ ⁻¹' Bset q)) := by
        rw [measure_iUnion₀ (fun i j hij ↦ (disjoint_left.mpr fun ω
            (h1 : ω ∈ (V₁ ⁻¹' S_q i) ∩ (V₂ ⁻¹' Bset i))
            (h2 : ω ∈ (V₁ ⁻¹' S_q j) ∩ (V₂ ⁻¹' Bset j)) ↦
              disjoint_left.mp (hCell_disj hij) h1.1.2 h2.1.2).aedisjoint)
          (fun q ↦ (hm1.nullMeasurable (hSq_m q)).inter (hm2.nullMeasurable (hB_meas q))),
          tsum_fintype]
    _ = _ := by congr 1; exact iUnion_congr fun q ↦ by rw [← hCell_pre q]

/-- Single-block walk event on `Fin len → ℝ × ℕ`: rescaled partial sums stay inside `(a, b)`,
the terminal rescaled sum lands in `(u, v)`, and every auxiliary degree coordinate satisfies
`≤ R`. -/
def blockEventSet (len : ℕ) (cn R a b u v : ℝ) : Set (Fin len → ℝ × ℕ) :=
  {f : Fin len → ℝ × ℕ |
    (∀ r ≤ len, a < (∑ i ∈ Finset.univ.filter (fun i : Fin len ↦ (i : ℕ) < r), (f i).1) / cn ∧
      (∑ i ∈ Finset.univ.filter (fun i : Fin len ↦ (i : ℕ) < r), (f i).1) / cn < b) ∧
    u < (∑ i : Fin len, (f i).1) / cn ∧ (∑ i : Fin len, (f i).1) / cn < v ∧
    (∀ i : Fin len, ((f i).2 : ℝ) ≤ R)}

lemma blockEventSet_def (len : ℕ) (cn R a b u v : ℝ) :
    blockEventSet len cn R a b u v =
      {f : Fin len → ℝ × ℕ |
        (∀ r ≤ len,
          a < (∑ i ∈ Finset.univ.filter (fun i : Fin len ↦ (i : ℕ) < r), (f i).1) / cn ∧
          (∑ i ∈ Finset.univ.filter (fun i : Fin len ↦ (i : ℕ) < r), (f i).1) / cn < b) ∧
        u < (∑ i : Fin len, (f i).1) / cn ∧ (∑ i : Fin len, (f i).1) / cn < v ∧
        (∀ i : Fin len, ((f i).2 : ℝ) ≤ R)} := rfl

lemma mem_preimage_blockEventSet_iff {Ω : Type*} (X : ℕ → Ω → ℝ) (υ : ℕ → Ω → ℕ)
    (len : ℕ) (cn R a b u v : ℝ) (ω : Ω) :
    ω ∈ (fun ω (i : Fin len) ↦ (X i ω, υ i ω)) ⁻¹' blockEventSet len cn R a b u v ↔
      (∀ r ≤ len, a < (∑ i ∈ Finset.range r, X i ω) / cn ∧
        (∑ i ∈ Finset.range r, X i ω) / cn < b) ∧
      u < (∑ i ∈ Finset.range len, X i ω) / cn ∧
      (∑ i ∈ Finset.range len, X i ω) / cn < v ∧
      (∀ j < len, (υ j ω : ℝ) ≤ R) := by
  simp only [blockEventSet, mem_preimage, mem_ofPred_eq]
  have htot : (∑ i : Fin len, X i ω) = ∑ i ∈ Finset.range len, X i ω :=
    Fin.sum_univ_eq_sum_range (fun i ↦ X i ω) len
  rw [htot]
  refine and_congr (forall₂_congr fun r hr ↦ ?_) (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  · rw [sum_filter_lt_eq_sum_range hr (fun i ↦ X i ω)]
  · exact ⟨fun h j hj ↦ h ⟨j, hj⟩, fun h i ↦ h i.1 i.2⟩

private lemma measurableSet_blockEvent (len : ℕ) (cn R a b u v : ℝ) :
    MeasurableSet (blockEventSet len cn R a b u v) := by
  have hm_part (r : ℕ) : Measurable (fun f : Fin len → ℝ × ℕ ↦
      (∑ i ∈ Finset.univ.filter (fun i : Fin len ↦ (i : ℕ) < r), (f i).1) / cn) :=
    (Finset.measurable_sum _ fun i _ ↦ measurable_fst.comp (measurable_pi_apply i)).div_const cn
  have hm_tot : Measurable (fun f : Fin len → ℝ × ℕ ↦ (∑ i : Fin len, (f i).1) / cn) :=
    (Finset.measurable_sum _ fun i _ ↦ measurable_fst.comp (measurable_pi_apply i)).div_const cn
  have h1 : MeasurableSet {f : Fin len → ℝ × ℕ | ∀ r ≤ len,
      a < (∑ i ∈ Finset.univ.filter (fun i : Fin len ↦ (i : ℕ) < r), (f i).1) / cn ∧
      (∑ i ∈ Finset.univ.filter (fun i : Fin len ↦ (i : ℕ) < r), (f i).1) / cn < b} := by
    simp only [ofPred_forall]
    exact .iInter fun r ↦ .iInter fun _ ↦
      (measurableSet_lt measurable_const (hm_part r)).inter
        (measurableSet_lt (hm_part r) measurable_const)
  have hm_cast : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
  have h4 : MeasurableSet {f : Fin len → ℝ × ℕ | ∀ i : Fin len, ((f i).2 : ℝ) ≤ R} := by
    simp only [ofPred_forall]
    exact .iInter fun i ↦ measurableSet_le
      (hm_cast.comp (measurable_snd.comp (measurable_pi_apply i))) measurable_const
  have heq : blockEventSet len cn R a b u v =
      {f | ∀ r ≤ len, a < (∑ i ∈ Finset.univ.filter (fun i : Fin len ↦ (i : ℕ) < r), (f i).1) / cn ∧
        (∑ i ∈ Finset.univ.filter (fun i : Fin len ↦ (i : ℕ) < r), (f i).1) / cn < b} ∩
      ({f | u < (∑ i : Fin len, (f i).1) / cn} ∩
        ({f | (∑ i : Fin len, (f i).1) / cn < v} ∩
          {f | ∀ i : Fin len, ((f i).2 : ℝ) ≤ R})) := by ext f; simp [blockEventSet]
  rw [heq]
  exact h1.inter ((measurableSet_lt measurable_const hm_tot).inter
    ((measurableSet_lt hm_tot measurable_const).inter h4))

private lemma walk_block_cap_core {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {υ : ℕ → Ω → ℕ}
    (hIdent : ∀ k, IdentDistrib (fun ω ↦ (X k ω, υ k ω)) (fun ω ↦ (X 0 ω, υ 0 ω)) P P)
    {m : ℕ} (hm1 : 1 ≤ m) {α cn R a b u v a' b' u' v' p : ℝ} (hcn : 0 < cn) (hp : 0 < p)
    (ha : a * (cn * (m : ℝ) ^ (-(1 / α))) < a') (hb : b' < b * (cn * (m : ℝ) ^ (-(1 / α))))
    (hu : u * (cn * (m : ℝ) ^ (-(1 / α))) < u') (hv : v' < v * (cn * (m : ℝ) ^ (-(1 / α))))
    (hport : ENNReal.ofReal (3 * p / 4) < P {ω |
      (∀ r ≤ m, a' < (m : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range r, X j ω ∧
        (m : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range r, X j ω < b') ∧
      u' < (m : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range m, X j ω ∧
      (m : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range m, X j ω < v'})
    (hcap : (m : ℝ) * (P {ω | R < (υ 0 ω : ℝ)}).toReal ≤ p / 4) :
    p / 2 ≤
      (P ((fun ω (i : Fin m) ↦ (X i ω, υ i ω)) ⁻¹' blockEventSet m cn R a b u v)).toReal := by
  have hm_rpow : 0 < (m : ℝ) ^ (-(1 / α)) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm1) _
  let E_walk : Set Ω := {ω |
    (∀ r ≤ m, a' < (m : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range r, X j ω ∧
      (m : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range r, X j ω < b') ∧
    u' < (m : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range m, X j ω ∧
    (m : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range m, X j ω < v'}
  let E_target : Set Ω := (fun ω (i : Fin m) ↦ (X i ω, υ i ω)) ⁻¹' blockEventSet m cn R a b u v
  let E_bad : Set Ω := ⋃ i : Fin m, {ω | R < (υ i ω : ℝ)}
  have hsub_union : E_walk ⊆ E_target ∪ E_bad := fun ω hω ↦ by
    by_cases hbad : ω ∈ E_bad
    · exact Or.inr hbad
    · refine Or.inl ⟨fun r hr ↦ ?_, ?_, ?_, fun i ↦ not_lt.mp fun hgt ↦
        hbad (mem_iUnion.mpr ⟨i, hgt⟩)⟩
      · change a < (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < r), X i ω) / cn ∧
          (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < r), X i ω) / cn < b
        rw [sum_filter_lt_eq_sum_range hr (fun j ↦ X j ω), lt_div_iff₀ hcn, div_lt_iff₀ hcn]
        have h1 := ha.trans (hω.1 r hr).1
        have h2 := (hω.1 r hr).2.trans hb
        exact ⟨lt_of_mul_lt_mul_right (by linarith) hm_rpow.le,
          lt_of_mul_lt_mul_right (by linarith) hm_rpow.le⟩
      · change u < (∑ i : Fin m, X i ω) / cn
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ X j ω), lt_div_iff₀ hcn]
        exact lt_of_mul_lt_mul_right (by linarith [hu.trans hω.2.1]) hm_rpow.le
      · change (∑ i : Fin m, X i ω) / cn < v
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ X j ω), div_lt_iff₀ hcn]
        exact lt_of_mul_lt_mul_right (by linarith [hω.2.2.trans hv]) hm_rpow.le
  have hbad_prob (i : Fin m) : P {ω | R < (υ i ω : ℝ)} = P {ω | R < (υ 0 ω : ℝ)} := by
    have hid_u : IdentDistrib (υ i) (υ 0) P P := (hIdent i).comp measurable_snd
    have hm_set : MeasurableSet {k : ℕ | R < (k : ℝ)} := MeasurableSet.of_discrete
    rw [show {ω | R < (υ i ω : ℝ)} = υ i ⁻¹' {k : ℕ | R < (k : ℝ)} from rfl,
      show {ω | R < (υ 0 ω : ℝ)} = υ 0 ⁻¹' {k : ℕ | R < (k : ℝ)} from rfl,
      ← Measure.map_apply_of_aemeasurable hid_u.aemeasurable_fst hm_set,
      ← Measure.map_apply_of_aemeasurable hid_u.aemeasurable_snd hm_set, hid_u.map_eq]
  have hbad_le : (P E_bad).toReal ≤ p / 4 := by
    have hle1 : P E_bad ≤ ∑ _i : Fin m, P {ω | R < (υ 0 ω : ℝ)} :=
      (measure_iUnion_fintype_le P _).trans_eq (Finset.sum_congr rfl fun i _ ↦ hbad_prob i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle1
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) (measure_ne_top P _)) hle1
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal; linarith
  have hwalk_ge : 3 * p / 4 ≤ (P E_walk).toReal := by
    have h1 := ENNReal.toReal_mono (measure_ne_top P _) hport.le
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have hadd : (P E_walk).toReal ≤ (P E_target).toReal + (P E_bad).toReal := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top P _, measure_ne_top P _⟩)
      ((measure_mono hsub_union).trans (measure_union_le E_target E_bad))
    rwa [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at h1
  linarith

/-- Single-block exponential open-strip and terminal-window lower bound with degree cap
`υ j ≤ R n` on blocks of length `⌊T * (cn n) ^ α⌋₊` for right-tailed i.i.d. pairs `(X j, υ j)`. -/
theorem walk_block_cap_exp_lower {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {υ : ℕ → Ω → ℕ} {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 < c)
    (hIndep : iIndepFun (fun j ω ↦ (X j ω, υ j ω)) P)
    (hIdent : ∀ k, IdentDistrib (fun ω ↦ (X k ω, υ k ω)) (fun ω ↦ (X 0 ω, υ 0 ω)) P P)
    (hLaw0 : HasLaw (X 0) μ P) (hInt : Integrable id μ) (hMean : ∫ x, x ∂μ = 0)
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 c))
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 0))
    {cn R : ℕ → ℝ} (hcn_pos : ∀ n, 0 < cn n) (hcn_top : Tendsto cn atTop atTop)
    (hCap : Tendsto (fun n ↦ (cn n) ^ α * (P {ω | R n < (υ 0 ω : ℝ)}).toReal) atTop (𝓝 0))
    {r u v ε_rate : ℝ} (hr : 0 < r) (hru : -r < u) (huv : u < v) (hvr : v < r)
    (hε : 0 < ε_rate) :
    ∀ᶠ T : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      Real.exp (T * (-(stableExitRate α ((stableAttrScale α c : ℝ) ^ α) / (2 * r) ^ α) -
          ε_rate)) ≤
        (P ((fun ω (i : Fin ⌊T * (cn n) ^ α⌋₊) ↦ (X i ω, υ i ω)) ⁻¹'
          blockEventSet ⌊T * (cn n) ^ α⌋₊ (cn n) (R n) (-r) r u v)).toReal := by
  let c₀ : ℝ := (stableAttrScale α c : ℝ) ^ α
  have hc₀ : 0 < c₀ := Real.rpow_pos_of_pos (NNReal.coe_pos.mpr (stableAttrScale_pos hα hc)) α
  have hX_indep : iIndepFun X P := hIndep.comp (fun _ p ↦ p.1) (fun _ ↦ measurable_fst)
  have hX_law (k : ℕ) : HasLaw (X k) μ P :=
    let hidk : IdentDistrib (X k) (X 0) P P := (hIdent k).comp measurable_fst
    ⟨hidk.aemeasurable_fst, hidk.map_eq.trans hLaw0.map_eq⟩
  let rate : ℝ := stableExitRate α c₀ / (2 * r) ^ α
  have hcont_rate : ContinuousAt (fun δ : ℝ ↦ stableExitRate α c₀ / (2 * (r - δ)) ^ α) 0 :=
    continuousAt_const.div
      (((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).rpow continuousAt_const
        (Or.inl (by linarith : 2 * (r - (0 : ℝ)) ≠ 0))))
      (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < 2 * (r - 0)) α).ne'
  obtain ⟨δ, hδ_rate, hδ_pos, hδ_lt⟩ :=
    (((hcont_rate.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (show stableExitRate α c₀ / (2 * (r - 0)) ^ α < rate + ε_rate / 4 by
        dsimp [rate]; norm_num; linarith))).and
      (Ioo_mem_nhdsGT (lt_min (lt_min (by linarith : 0 < r / 4) (by linarith : 0 < (v - u) / 4))
        (lt_min (by linarith : 0 < (r + u) / 4) (by linarith : 0 < (r - v) / 4))))).exists
  have hδ_r : 4 * δ < r := by
    have := hδ_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _)); linarith
  have hδ_uv : 4 * δ < v - u := by
    have := hδ_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _)); linarith
  have hδ_ru : 4 * δ < r + u := by
    have := hδ_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have hδ_vr : 4 * δ < r - v := by
    have := hδ_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)); linarith
  have hev_levy := levy_openStrip_return_lower hα.1 hα.2 hc₀
    (by linarith : 0 < r - δ) (by linarith : -(r - δ) < u + δ)
    (by linarith : u + δ < v - δ) (by linarith : v - δ < r - δ) (by positivity : 0 < ε_rate / 4)
  have hlog_half : Tendsto (fun T : ℝ ↦ Real.log (1 / 2 : ℝ) / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_ge_atTop (2 : ℝ), hev_levy,
    hlog_half.eventually (Ioi_mem_nhds (show -(ε_rate / 2) < 0 by linarith))]
    with T hT2 hT_levy hT_half
  have hT_pos : 0 < T := by linarith
  have hTα_pos : 0 < T ^ (1 / α) := Real.rpow_pos_of_pos hT_pos _
  let aT : ℝ := -(r - δ) / T ^ (1 / α)
  let bT : ℝ := (r - δ) / T ^ (1 / α)
  let uT : ℝ := (u + δ) / T ^ (1 / α)
  let vT : ℝ := (v - δ) / T ^ (1 / α)
  let p_T : ℝ := (strictlyAlphaStableLaw α c₀
    {ω | aT < infFunctional (strictlyAlphaStablePosD01 α c₀ ω) ∧
      supFunctional (strictlyAlphaStablePosD01 α c₀ ω) < bT ∧
      uT < strictlyAlphaStablePosD01 α c₀ ω 1 ∧
      strictlyAlphaStablePosD01 α c₀ ω 1 < vT}).toReal
  have hpT_pos : 0 < p_T := (Real.exp_pos _).trans_le hT_levy
  have hPort := le_liminf_measure_walk_strip_Ioo_endpoint_of_right_tail hα hc
    hX_indep hX_law hInt hMean hRight hLeft aT bT uT vT
  have hev_port : ∀ᶠ m : ℕ in atTop, ENNReal.ofReal (3 * p_T / 4) < P {ω |
      (∀ k ≤ m, aT < (m : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range k, X j ω ∧
        (m : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range k, X j ω < bT) ∧
      uT < (m : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range m, X j ω ∧
      (m : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range m, X j ω < vT} := by
    refine eventually_lt_of_lt_liminf (lt_of_lt_of_le ?_ hPort)
    rw [← ENNReal.ofReal_toReal (measure_ne_top (strictlyAlphaStableLaw α c₀) _)]
    exact (ENNReal.ofReal_lt_ofReal_iff hpT_pos).mpr (by linarith)
  let len (n : ℕ) : ℕ := ⌊T * (cn n) ^ α⌋₊
  have hcnα_top : Tendsto (fun n ↦ (cn n) ^ α) atTop atTop :=
    (tendsto_rpow_atTop (by linarith [hα.1] : 0 < α)).comp hcn_top
  have hlen_top : Tendsto len atTop atTop :=
    tendsto_nat_floor_atTop.comp (hcnα_top.const_mul_atTop' hT_pos)
  have hRatio : Tendsto (fun n ↦ (len n : ℝ) / (cn n) ^ α) atTop (𝓝 T) := by
    have hlo_lim : Tendsto (fun n ↦ T - (1 : ℝ) / (cn n) ^ α) atTop (𝓝 T) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hcnα_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds
      (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
    · have hcα : 0 < (cn n) ^ α := Real.rpow_pos_of_pos (hcn_pos n) α
      rw [sub_div' hcα.ne', div_le_div_iff_of_pos_right hcα]
      linarith [Nat.lt_floor_add_one (T * (cn n) ^ α)]
    · have hcα : 0 < (cn n) ^ α := Real.rpow_pos_of_pos (hcn_pos n) α
      exact (div_le_iff₀ hcα).mpr (Nat.floor_le (by positivity))
  have hScale_lim : Tendsto (fun n ↦ cn n * (len n : ℝ) ^ (-(1 / α))) atTop
      (𝓝 ((T ^ (1 / α))⁻¹)) := by
    rw [← Real.rpow_neg hT_pos.le]
    refine (hRatio.rpow_const (p := -(1 / α)) (Or.inl hT_pos.ne')).congr'
      ((hlen_top.eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hln_pos : (0 : ℝ) < len n := Nat.cast_pos.mpr hn
    have hcn0 : 0 < cn n := hcn_pos n
    rw [Real.div_rpow hln_pos.le (Real.rpow_nonneg hcn0.le α), ← Real.rpow_mul hcn0.le,
      mul_neg, mul_one_div_cancel (by linarith [hα.1] : α ≠ 0), Real.rpow_neg_one,
      div_inv_eq_mul, mul_comm]
  let M_b : ℝ := max r (max |u| |v|) + 1
  have hMb_pos : 0 < M_b := by dsimp [M_b]; positivity
  let δT : ℝ := δ / T ^ (1 / α)
  have hδT_pos : 0 < δT := div_pos hδ_pos hTα_pos
  filter_upwards [hlen_top.eventually (hev_port.and (eventually_ge_atTop 1)),
    Metric.tendsto_nhds.mp hScale_lim (δT / (2 * M_b)) (div_pos hδT_pos (by positivity)),
    hCap.eventually (Iio_mem_nhds (div_pos (by positivity : 0 < p_T / 4) hT_pos))]
    with n ⟨hport_n, hlen1⟩ hsc_n hcap_n
  rw [Real.dist_eq] at hsc_n
  let γ_n : ℝ := cn n * (len n : ℝ) ^ (-(1 / α))
  have herr (y : ℝ) (hy : |y| < M_b) : |y * γ_n - y / T ^ (1 / α)| < δT := by
    rw [div_eq_mul_inv y, ← mul_sub, abs_mul]
    calc |y| * |γ_n - (T ^ (1 / α))⁻¹|
        ≤ M_b * (δT / (2 * M_b)) := mul_le_mul hy.le hsc_n.le (abs_nonneg _) hMb_pos.le
      _ = δT / 2 := by field_simp [hMb_pos.ne']
      _ < δT := half_lt_self hδT_pos
  have hpt_half : p_T / 2 ≤
      (P ((fun ω (i : Fin (len n)) ↦ (X i ω, υ i ω)) ⁻¹'
        blockEventSet (len n) (cn n) (R n) (-r) r u v)).toReal := by
    refine walk_block_cap_core hIdent hlen1 (hcn_pos n) hpT_pos ?_ ?_ ?_ ?_ hport_n ?_
    · have h1 := (abs_lt.mp (herr (-r) (by
        rw [abs_neg, abs_of_pos hr]; dsimp [M_b]; linarith [le_max_left r (max |u| |v|)]))).2
      have hrew : aT = (-r) / T ^ (1 / α) + δT := by dsimp [aT, δT]; ring
      linarith
    · have h1 := (abs_lt.mp (herr r (by
        rw [abs_of_pos hr]; dsimp [M_b]; linarith [le_max_left r (max |u| |v|)]))).1
      have hrew : bT = r / T ^ (1 / α) - δT := by dsimp [bT, δT]; ring
      linarith
    · have h1 := (abs_lt.mp (herr u (by
        dsimp [M_b]; linarith [le_max_right r (max |u| |v|), le_max_left |u| |v|]))).2
      have hrew : uT = u / T ^ (1 / α) + δT := by dsimp [uT, δT]; ring
      linarith
    · have h1 := (abs_lt.mp (herr v (by
        dsimp [M_b]; linarith [le_max_right r (max |u| |v|), le_max_right |u| |v|]))).1
      have hrew : vT = v / T ^ (1 / α) - δT := by dsimp [vT, δT]; ring
      linarith
    · have hcα : 0 < (cn n) ^ α := Real.rpow_pos_of_pos (hcn_pos n) α
      have hlen_le : (len n : ℝ) ≤ T * (cn n) ^ α := Nat.floor_le (by positivity)
      have hprod_le : (len n : ℝ) * (P {ω | R n < (υ 0 ω : ℝ)}).toReal ≤
          T * ((cn n) ^ α * (P {ω | R n < (υ 0 ω : ℝ)}).toReal) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hlen_le ENNReal.toReal_nonneg
      exact hprod_le.trans ((lt_div_iff₀' hT_pos).mp hcap_n).le
  have hlog_half_mul : -(T * (ε_rate / 2)) < Real.log (1 / 2 : ℝ) := by
    have h1 : -(ε_rate / 2) * T < Real.log (1 / 2 : ℝ) / T * T :=
      mul_lt_mul_of_pos_right hT_half hT_pos
    rw [div_mul_cancel₀ _ hT_pos.ne'] at h1; linarith
  refine (?_ : Real.exp (T * (-rate - ε_rate)) ≤ p_T / 2).trans hpt_half
  calc Real.exp (T * (-rate - ε_rate))
      ≤ Real.exp (Real.log (1 / 2 : ℝ) +
          T * (-(stableExitRate α c₀ / (2 * (r - δ)) ^ α) - ε_rate / 4)) :=
        Real.exp_le_exp.mpr (by nlinarith)
    _ = (1 / 2 : ℝ) *
          Real.exp (T * (-(stableExitRate α c₀ / (2 * (r - δ)) ^ α) - ε_rate / 4)) := by
        rw [Real.exp_add, Real.exp_log (by positivity : (0 : ℝ) < 1 / 2)]
    _ ≤ p_T / 2 := by linarith [hT_levy]

/-- Single-block positive probability lower bound with degree cap `υ j ≤ R n` whenever the block
length `rem n` stays in `[A_lo * (cn n) ^ α, A_hi * (cn n) ^ α]` for fixed `0 < A_lo ≤ A_hi`. -/
theorem walk_block_cap_lower_of_bounded_ratio {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {υ : ℕ → Ω → ℕ} {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 < c)
    (hIndep : iIndepFun (fun j ω ↦ (X j ω, υ j ω)) P)
    (hIdent : ∀ k, IdentDistrib (fun ω ↦ (X k ω, υ k ω)) (fun ω ↦ (X 0 ω, υ 0 ω)) P P)
    (hLaw0 : HasLaw (X 0) μ P) (hInt : Integrable id μ) (hMean : ∫ x, x ∂μ = 0)
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 c))
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 0))
    {cn R : ℕ → ℝ} (hcn_pos : ∀ n, 0 < cn n) (hcn_top : Tendsto cn atTop atTop)
    (hCap : Tendsto (fun n ↦ (cn n) ^ α * (P {ω | R n < (υ 0 ω : ℝ)}).toReal) atTop (𝓝 0))
    {rem : ℕ → ℕ} {A_lo A_hi : ℝ} (hAlo : 0 < A_lo) (hA_le : A_lo ≤ A_hi)
    (hBounds : ∀ᶠ n : ℕ in atTop,
      A_lo * (cn n) ^ α ≤ (rem n : ℝ) ∧ (rem n : ℝ) ≤ A_hi * (cn n) ^ α)
    {a b u v : ℝ} (hab : a < 0 ∧ 0 < b) (huv : a < u ∧ u < v ∧ v < b) :
    ∃ p₀ > 0, ∀ᶠ n : ℕ in atTop,
      p₀ ≤ (P ((fun ω (i : Fin (rem n)) ↦ (X i ω, υ i ω)) ⁻¹'
        blockEventSet (rem n) (cn n) (R n) a b u v)).toReal := by
  let c₀ : ℝ := (stableAttrScale α c : ℝ) ^ α
  have hc₀ : 0 < c₀ := Real.rpow_pos_of_pos (NNReal.coe_pos.mpr (stableAttrScale_pos hα hc)) α
  have hX_indep : iIndepFun X P := hIndep.comp (fun _ p ↦ p.1) (fun _ ↦ measurable_fst)
  have hX_law (k : ℕ) : HasLaw (X k) μ P :=
    let hidk : IdentDistrib (X k) (X 0) P P := (hIdent k).comp measurable_fst
    ⟨hidk.aemeasurable_fst, hidk.map_eq.trans hLaw0.map_eq⟩
  let γ_lo : ℝ := A_hi ^ (-(1 / α))
  let γ_hi : ℝ := A_lo ^ (-(1 / α))
  have hAhi : 0 < A_hi := hAlo.trans_le hA_le
  have hγ_lo_pos : 0 < γ_lo := Real.rpow_pos_of_pos hAhi _
  have hneg_exp : -(1 / α) ≤ 0 := neg_nonpos.mpr (div_nonneg zero_le_one (by linarith [hα.1]))
  have hγ_le : γ_lo ≤ γ_hi := Real.rpow_le_rpow_of_nonpos hAlo hA_le hneg_exp
  let M_b : ℝ := max (max |a| |b|) (max |u| |v|) + 1
  have hMb_pos : 0 < M_b := by dsimp [M_b]; positivity
  let gap : ℝ := min (min (min (-a) b) (v - u)) (min (u - a) (b - v))
  have hgap_pos : 0 < gap := lt_min
    (lt_min (lt_min (by linarith) (by linarith)) (by linarith)) (lt_min (by linarith) (by linarith))
  let δ : ℝ := gap * γ_lo / (8 * M_b)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hMb_δ : M_b * δ = gap * γ_lo / 8 := by dsimp [δ]; field_simp [hMb_pos.ne']
  obtain ⟨hK_pos, hgPt_in, hgPt_approx⟩ := gridMidpoint_approx hγ_le hδ_pos
  let K : ℕ := max 1 ⌈(γ_hi - γ_lo) / δ⌉₊
  let a_k (k : Fin K) : ℝ := a * gridMidpoint γ_lo γ_hi δ k + M_b * δ
  let b_k (k : Fin K) : ℝ := b * gridMidpoint γ_lo γ_hi δ k - M_b * δ
  let u_k (k : Fin K) : ℝ := u * gridMidpoint γ_lo γ_hi δ k + M_b * δ
  let v_k (k : Fin K) : ℝ := v * gridMidpoint γ_lo γ_hi δ k - M_b * δ
  have hLevy_pos (k : Fin K) : 0 < strictlyAlphaStableLaw α c₀
      {ω | a_k k < infFunctional (strictlyAlphaStablePosD01 α c₀ ω) ∧
        supFunctional (strictlyAlphaStablePosD01 α c₀ ω) < b_k k ∧
        u_k k < strictlyAlphaStablePosD01 α c₀ ω 1 ∧
        strictlyAlphaStablePosD01 α c₀ ω 1 < v_k k} := by
    have hg_lo : γ_lo ≤ gridMidpoint γ_lo γ_hi δ k := (hgPt_in k).1
    have hg_pos : 0 < gridMidpoint γ_lo γ_hi δ k := hγ_lo_pos.trans_le hg_lo
    have h_na : gap ≤ -a := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    have h_b : gap ≤ b := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    have h_vu : gap ≤ v - u := (min_le_left _ _).trans (min_le_right _ _)
    have h_ua : gap ≤ u - a := (min_le_right _ _).trans (min_le_left _ _)
    have h_bv : gap ≤ b - v := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨η, hη, htube⟩ := strictlyAlphaStablePosProcess_tube_target_pos hα.1 hα.2 hc₀ one_pos
      (f := fun _ ↦ a_k k) (g := fun _ ↦ b_k k) (u := u_k k) (v := v_k k)
      continuousOn_const continuousOn_const
      (fun _ _ ↦ by dsimp [a_k, b_k]; rw [hMb_δ]; nlinarith)
      (by dsimp [a_k]; rw [hMb_δ]; nlinarith) (by dsimp [b_k]; rw [hMb_δ]; nlinarith)
      (by dsimp [a_k, u_k]; nlinarith) (by dsimp [u_k, v_k]; rw [hMb_δ]; nlinarith)
      (by dsimp [v_k, b_k]; nlinarith)
    refine htube.trans_le (measure_mono fun ω ⟨h1, h2, h3⟩ ↦ ⟨?_, ?_, ?_, ?_⟩)
    · exact lt_of_lt_of_le (by linarith) (le_infFunctional fun t ↦ (h1 (t : ℝ) ⟨t.2.1, t.2.2⟩).1)
    · exact lt_of_le_of_lt (supFunctional_le fun t ↦ (h1 (t : ℝ) ⟨t.2.1, t.2.2⟩).2) (by linarith)
    · change u_k k < strictlyAlphaStablePosProcess α c₀ 1 ω; linarith
    · change strictlyAlphaStablePosProcess α c₀ 1 ω < v_k k; linarith
  let p_k (k : Fin K) : ℝ := (strictlyAlphaStableLaw α c₀
    {ω | a_k k < infFunctional (strictlyAlphaStablePosD01 α c₀ ω) ∧
      supFunctional (strictlyAlphaStablePosD01 α c₀ ω) < b_k k ∧
      u_k k < strictlyAlphaStablePosD01 α c₀ ω 1 ∧
      strictlyAlphaStablePosD01 α c₀ ω 1 < v_k k}).toReal
  have hp_k_pos (k : Fin K) : 0 < p_k k := ENNReal.toReal_pos (hLevy_pos k).ne' (measure_ne_top _ _)
  have hFin_ne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK_pos⟩, Finset.mem_univ _⟩
  let p_min : ℝ := (Finset.univ.image p_k).min' (hFin_ne.image p_k)
  have hp_min_pos : 0 < p_min := by
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hFin_ne.image p_k))
    dsimp [p_min]; rw [← hk]; exact hp_k_pos k
  have hev_port_all : ∀ᶠ m : ℕ in atTop, ∀ k : Fin K, ENNReal.ofReal (3 * p_min / 4) < P {ω |
      (∀ r ≤ m, a_k k < (m : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range r, X j ω ∧
        (m : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range r, X j ω < b_k k) ∧
      u_k k < (m : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range m, X j ω ∧
      (m : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range m, X j ω < v_k k} := by
    refine Filter.eventually_all.mpr fun k ↦ ?_
    have hPort := le_liminf_measure_walk_strip_Ioo_endpoint_of_right_tail hα hc
      hX_indep hX_law hInt hMean hRight hLeft (a_k k) (b_k k) (u_k k) (v_k k)
    have hle_pk : p_min ≤ p_k k :=
      Finset.min'_le _ _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
    refine eventually_lt_of_lt_liminf (lt_of_lt_of_le ?_ hPort)
    rw [← ENNReal.ofReal_toReal (measure_ne_top (strictlyAlphaStableLaw α c₀) _)]
    exact (ENNReal.ofReal_lt_ofReal_iff (hp_k_pos k)).mpr (by linarith)
  have hrem_top : Tendsto rem atTop atTop := tendsto_atTop.mpr fun N ↦ by
    filter_upwards [hBounds, hcn_top.eventually_ge_atTop (((N : ℝ) / A_lo) ^ (1 / α))]
      with n hbn hcnN
    have hN_le : (N : ℝ) ≤ A_lo * (cn n) ^ α := by
      rcases Nat.eq_zero_or_pos N with rfl | hNp
      · rw [Nat.cast_zero]; exact mul_nonneg hAlo.le (Real.rpow_nonneg (hcn_pos n).le α)
      · have hNA_pos : 0 < (N : ℝ) / A_lo := by positivity
        have h1 : (((N : ℝ) / A_lo) ^ (1 / α)) ^ α ≤ (cn n) ^ α :=
          Real.rpow_le_rpow (Real.rpow_nonneg hNA_pos.le _) hcnN (by linarith [hα.1])
        rw [← Real.rpow_mul hNA_pos.le, one_div_mul_cancel (by linarith [hα.1] : α ≠ 0),
          Real.rpow_one, div_le_iff₀ hAlo, mul_comm] at h1
        exact h1
    exact Nat.cast_le.mp (hN_le.trans hbn.1)
  refine ⟨p_min / 2, half_pos hp_min_pos, ?_⟩
  filter_upwards [hBounds, hrem_top.eventually (hev_port_all.and (eventually_ge_atTop 1)),
    hCap.eventually (Iio_mem_nhds (div_pos (by positivity : 0 < p_min / 4) hAhi))]
    with n hbn ⟨hport_n, hrem1⟩ hcap_n
  have hcn0 : 0 < cn n := hcn_pos n
  have hrem_pos : (0 : ℝ) < rem n := Nat.cast_pos.mpr hrem1
  let γ_n : ℝ := cn n * (rem n : ℝ) ^ (-(1 / α))
  have hγ_bounds : γ_n ∈ Icc γ_lo γ_hi := by
    have hcα : 0 < (cn n) ^ α := Real.rpow_pos_of_pos hcn0 α
    have hγ_eq : ((rem n : ℝ) / (cn n) ^ α) ^ (-(1 / α)) = γ_n := by
      rw [Real.div_rpow hrem_pos.le hcα.le, ← Real.rpow_mul hcn0.le, mul_neg,
        mul_one_div_cancel (by linarith [hα.1] : α ≠ 0), Real.rpow_neg_one, div_inv_eq_mul,
        mul_comm]
    rw [← hγ_eq]
    exact ⟨Real.rpow_le_rpow_of_nonpos (div_pos hrem_pos hcα)
        ((div_le_iff₀ hcα).mpr hbn.2) hneg_exp,
      Real.rpow_le_rpow_of_nonpos hAlo ((le_div_iff₀ hcα).mpr hbn.1) hneg_exp⟩
  obtain ⟨k, hk_near⟩ := hgPt_approx γ_n hγ_bounds
  have herr (y : ℝ) (hy : |y| < M_b) : |y * γ_n - y * gridMidpoint γ_lo γ_hi δ k| < M_b * δ := by
    rw [← mul_sub, abs_mul]
    calc |y| * |γ_n - gridMidpoint γ_lo γ_hi δ k|
        ≤ M_b * (δ / 2) := mul_le_mul hy.le hk_near (abs_nonneg _) hMb_pos.le
      _ < M_b * δ := by nlinarith
  refine walk_block_cap_core hIdent hrem1 hcn0 hp_min_pos ?_ ?_ ?_ ?_ (hport_n k) ?_
  · have h1 := (abs_lt.mp (herr a (by
      dsimp [M_b]; linarith [le_max_left (max |a| |b|) (max |u| |v|), le_max_left |a| |b|]))).2
    dsimp [a_k]; linarith
  · have h1 := (abs_lt.mp (herr b (by
      dsimp [M_b]; linarith [le_max_left (max |a| |b|) (max |u| |v|), le_max_right |a| |b|]))).1
    dsimp [b_k]; linarith
  · have h1 := (abs_lt.mp (herr u (by
      dsimp [M_b]; linarith [le_max_right (max |a| |b|) (max |u| |v|), le_max_left |u| |v|]))).2
    dsimp [u_k]; linarith
  · have h1 := (abs_lt.mp (herr v (by
      dsimp [M_b]; linarith [le_max_right (max |a| |b|) (max |u| |v|), le_max_right |u| |v|]))).1
    dsimp [v_k]; linarith
  · have hrem_le : (rem n : ℝ) * (P {ω | R n < (υ 0 ω : ℝ)}).toReal ≤
        A_hi * ((cn n) ^ α * (P {ω | R n < (υ 0 ω : ℝ)}).toReal) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hbn.2 ENNReal.toReal_nonneg
    exact hrem_le.trans ((lt_div_iff₀' hAhi).mp hcap_n).le

end BlockHelpers

/-! ### Section 3: Enriched Prefix Event and Block Concatenation Step -/

section GoodPrefixStep

/-- Prefix event on the first `j₀` steps of a rescaled shifted walk `(z + ∑_{i<j} X_i) / cn`:
all partial sums up to `j₀` remain in `[f(j/n), g(j/n)]` and all degrees `υ j` for `j < j₀`
satisfy `υ j ≤ R`. -/
def goodPrefixEvent {Ω : Type*} (X : ℕ → Ω → ℝ) (υ : ℕ → Ω → ℕ)
    (z cn R : ℝ) (f g : ℝ → ℝ) (n j₀ : ℕ) : Set Ω :=
  {ω | (∀ j ≤ j₀, (z + ∑ i ∈ Finset.range j, X i ω) / cn ∈
      Icc (f ((j : ℝ) / (n : ℝ))) (g ((j : ℝ) / (n : ℝ)))) ∧
    (∀ j < j₀, (υ j ω : ℝ) ≤ R)}

lemma goodPrefixEvent_def {Ω : Type*} (X : ℕ → Ω → ℝ) (υ : ℕ → Ω → ℕ)
    (z cn R : ℝ) (f g : ℝ → ℝ) (n j₀ : ℕ) :
    goodPrefixEvent X υ z cn R f g n j₀ =
      {ω | (∀ j ≤ j₀, (z + ∑ i ∈ Finset.range j, X i ω) / cn ∈
          Icc (f ((j : ℝ) / (n : ℝ))) (g ((j : ℝ) / (n : ℝ)))) ∧
        (∀ j < j₀, (υ j ω : ℝ) ≤ R)} := rfl

@[simp]
lemma mem_goodPrefixEvent_iff {Ω : Type*} (X : ℕ → Ω → ℝ) (υ : ℕ → Ω → ℕ)
    (z cn R : ℝ) (f g : ℝ → ℝ) (n j₀ : ℕ) (ω : Ω) :
    ω ∈ goodPrefixEvent X υ z cn R f g n j₀ ↔
      (∀ j ≤ j₀, (z + ∑ i ∈ Finset.range j, X i ω) / cn ∈
          Icc (f ((j : ℝ) / (n : ℝ))) (g ((j : ℝ) / (n : ℝ)))) ∧
        (∀ j < j₀, (υ j ω : ℝ) ≤ R) := Iff.rfl

private lemma goodPrefixEvent_measurablePreimage {Ω : Type*}
    (X : ℕ → Ω → ℝ) (υ : ℕ → Ω → ℕ) (z cn R : ℝ) (f g : ℝ → ℝ) (n j₀ : ℕ) :
    ∃ S : Set (Fin j₀ → ℝ × ℕ), MeasurableSet S ∧
      goodPrefixEvent X υ z cn R f g n j₀ = (fun ω (i : Fin j₀) ↦ (X i ω, υ i ω)) ⁻¹' S := by
  let S : Set (Fin j₀ → ℝ × ℕ) :=
    {v | (∀ j ≤ j₀,
        (z + ∑ i ∈ Finset.univ.filter (fun i : Fin j₀ ↦ (i : ℕ) < j), (v i).1) / cn ∈
          Icc (f ((j : ℝ) / (n : ℝ))) (g ((j : ℝ) / (n : ℝ)))) ∧
      (∀ i : Fin j₀, ((v i).2 : ℝ) ≤ R)}
  refine ⟨S, ?_, ?_⟩
  · have hm_part (j : ℕ) : Measurable (fun v : Fin j₀ → ℝ × ℕ ↦
        (z + ∑ i ∈ Finset.univ.filter (fun i : Fin j₀ ↦ (i : ℕ) < j), (v i).1) / cn) :=
      (((Finset.measurable_sum _ fun i _ ↦
        measurable_fst.comp (measurable_pi_apply i)).const_add z)).div_const cn
    have hm_cast : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
    have h1 : MeasurableSet {v : Fin j₀ → ℝ × ℕ | ∀ j ≤ j₀,
        (z + ∑ i ∈ Finset.univ.filter (fun i : Fin j₀ ↦ (i : ℕ) < j), (v i).1) / cn ∈
          Icc (f ((j : ℝ) / (n : ℝ))) (g ((j : ℝ) / (n : ℝ)))} := by
      simp only [ofPred_forall]
      exact .iInter fun j ↦ .iInter fun _ ↦ (hm_part j) measurableSet_Icc
    have h2 : MeasurableSet {v : Fin j₀ → ℝ × ℕ | ∀ i : Fin j₀, ((v i).2 : ℝ) ≤ R} := by
      simp only [ofPred_forall]
      exact .iInter fun i ↦ measurableSet_le
        (hm_cast.comp (measurable_snd.comp (measurable_pi_apply i))) measurable_const
    exact h1.inter h2
  · ext ω; simp only [goodPrefixEvent, S, mem_ofPred_eq, mem_preimage]
    refine and_congr ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
      ⟨fun h i ↦ h i.1 i.2, fun h j hj ↦ h ⟨j, hj⟩⟩
    · have hsum := sum_filter_lt_eq_sum_range hj (fun k ↦ X k ω)
      change (z + ∑ i ∈ Finset.univ.filter (fun i : Fin j₀ ↦ (i : ℕ) < j), X i ω) / cn ∈ _
      rw [hsum]; exact h j hj
    · have hsum := sum_filter_lt_eq_sum_range hj (fun k ↦ X k ω)
      have h1 := h j hj
      change (z + ∑ i ∈ Finset.univ.filter (fun i : Fin j₀ ↦ (i : ℕ) < j), X i ω) / cn ∈ _ at h1
      rwa [hsum] at h1

/-- Markovian block-concatenation lower bound: extends an enriched prefix-and-window event at time
`j₀` (near center `m₁`) across an independent block of length `len` to time `j₀ + len` (near center
`m₂`), multiplying the probability lower bound by `p_step`. -/
theorem step_goodPrefixEvent_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {υ : ℕ → Ω → ℕ}
    (hIndep : iIndepFun (fun j ω ↦ (X j ω, υ j ω)) P)
    (hIdent : ∀ k, IdentDistrib (fun ω ↦ (X k ω, υ k ω)) (fun ω ↦ (X 0 ω, υ 0 ω)) P P)
    {n j₀ len : ℕ} {z m₁ m₂ cn R η : ℝ} (hcn : 0 < cn) {f g : ℝ → ℝ} {a_box b_box : ℝ}
    (hbox : ∀ r ≤ len, ∀ w : ℝ, |w| ≤ η / 4 →
      f (((j₀ + r : ℕ) : ℝ) / (n : ℝ)) ≤ m₁ + w + a_box ∧
      m₁ + w + b_box ≤ g (((j₀ + r : ℕ) : ℝ) / (n : ℝ)))
    {p_step : ℝ} (hp_nn : 0 ≤ p_step)
    (hp_bound : ∀ q : Fin 4,
      p_step ≤ (P ((fun ω (i : Fin len) ↦ (X i ω, υ i ω)) ⁻¹'
        blockEventSet len cn R (a_box - mogCellCenter η q) (b_box - mogCellCenter η q)
          (m₂ - m₁ - mogCellCenter η q - 3 * η / 4)
          (m₂ - m₁ - mogCellCenter η q + 3 * η / 4))).toReal) :
    p_step * (P (goodPrefixEvent X υ z cn R f g n j₀ ∩
        {ω | |(z + ∑ i ∈ Finset.range j₀, X i ω) / cn - m₁| ≤ η})).toReal ≤
      (P (goodPrefixEvent X υ z cn R f g n (j₀ + len) ∩
        {ω | |(z + ∑ i ∈ Finset.range (j₀ + len), X i ω) / cn - m₂| ≤ η})).toReal := by
  let Past : Set Ω := goodPrefixEvent X υ z cn R f g n j₀ ∩
    {ω | |(z + ∑ i ∈ Finset.range j₀, X i ω) / cn - m₁| ≤ η}
  have hPast_pre : ∃ S : Set (Fin j₀ → ℝ × ℕ), MeasurableSet S ∧
      Past = (fun ω (i : Fin j₀) ↦ (X i ω, υ i ω)) ⁻¹' S := by
    obtain ⟨S₀, hS₀_m, hS₀_eq⟩ := goodPrefixEvent_measurablePreimage X υ z cn R f g n j₀
    let wMap : (Fin j₀ → ℝ × ℕ) → ℝ := fun v ↦ |(z + ∑ i : Fin j₀, (v i).1) / cn - m₁|
    have hw_m : Measurable wMap := continuous_abs.measurable.comp
      ((((Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_fst.comp (measurable_pi_apply i)).const_add z).div_const cn).sub_const m₁)
    refine ⟨S₀ ∩ {v | wMap v ≤ η}, hS₀_m.inter (measurableSet_le hw_m measurable_const), ?_⟩
    ext ω
    have hsum : (∑ i : Fin j₀, X i ω) = ∑ i ∈ Finset.range j₀, X i ω :=
      Fin.sum_univ_eq_sum_range (fun i ↦ X i ω) j₀
    simp only [Past, mem_inter_iff, hS₀_eq, mem_preimage, mem_ofPred_eq, wMap, hsum]
  let Bset (q : Fin 4) : Set (Fin len → ℝ × ℕ) :=
    blockEventSet len cn R (a_box - mogCellCenter η q) (b_box - mogCellCenter η q)
      (m₂ - m₁ - mogCellCenter η q - 3 * η / 4) (m₂ - m₁ - mogCellCenter η q + 3 * η / 4)
  have hmul := block_step_measure_mul (Bset := Bset) hIndep hIdent j₀ len hPast_pre
    (pairwiseDisjoint_mogCell η) (measurableSet_mogCell η) z m₁ cn
    (fun _ hω ↦ cover_mogCell hω.2) (fun _ ↦ measurableSet_blockEvent _ _ _ _ _ _ _)
  have hsub : (⋃ q : Fin 4,
      (Past ∩ {ω | (z + ∑ i ∈ Finset.range j₀, X i ω) / cn - m₁ ∈ mogCell η q}) ∩
        ((fun ω (i : Fin len) ↦ (X (j₀ + i) ω, υ (j₀ + i) ω)) ⁻¹' Bset q)) ⊆
      goodPrefixEvent X υ z cn R f g n (j₀ + len) ∩
        {ω | |(z + ∑ i ∈ Finset.range (j₀ + len), X i ω) / cn - m₂| ≤ η} := by
    intro ω hω
    obtain ⟨q, ⟨⟨hpref, -⟩, hcell⟩, hblk⟩ := mem_iUnion.mp hω
    have hnear : |((z + ∑ i ∈ Finset.range j₀, X i ω) / cn - m₁) - mogCellCenter η q| ≤ η / 4 :=
      abs_sub_mogCellCenter_le hcell
    refine ⟨⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩, ?_⟩
    · by_cases hj0 : j ≤ j₀
      · exact hpref.1 j hj0
      · have hr_le : j - j₀ ≤ len := by omega
        have hj_eq : j = j₀ + (j - j₀) := by omega
        have hpart := hblk.1 (j - j₀) hr_le
        change a_box - mogCellCenter η q <
            (∑ i ∈ Finset.univ.filter (fun i : Fin len ↦ (i : ℕ) < j - j₀), X (j₀ + i) ω) / cn ∧
          (∑ i ∈ Finset.univ.filter (fun i : Fin len ↦ (i : ℕ) < j - j₀), X (j₀ + i) ω) / cn <
            b_box - mogCellCenter η q at hpart
        rw [sum_filter_lt_eq_sum_range hr_le (fun k ↦ X (j₀ + k) ω)] at hpart
        have hsum_j : ∑ i ∈ Finset.range j, X i ω =
            (∑ i ∈ Finset.range j₀, X i ω) + ∑ k ∈ Finset.range (j - j₀), X (j₀ + k) ω := by
          conv_lhs => rw [hj_eq]
          exact Finset.sum_range_add (fun i ↦ X i ω) j₀ (j - j₀)
        have hsplit : (z + ∑ i ∈ Finset.range j, X i ω) / cn =
            m₁ + (((z + ∑ i ∈ Finset.range j₀, X i ω) / cn - m₁) - mogCellCenter η q) +
              (mogCellCenter η q + (∑ k ∈ Finset.range (j - j₀), X (j₀ + k) ω) / cn) := by
          rw [hsum_j]; field_simp [hcn.ne']; ring
        have hb := hbox (j - j₀) hr_le
          (((z + ∑ i ∈ Finset.range j₀, X i ω) / cn - m₁) - mogCellCenter η q) hnear
        rw [← hj_eq] at hb; rw [hsplit]
        exact ⟨by linarith [hb.1, hpart.1], by linarith [hb.2, hpart.2]⟩
    · by_cases hj0 : j < j₀
      · exact hpref.2 j hj0
      · have hcap := hblk.2.2.2 ⟨j - j₀, by omega⟩
        change (υ (j₀ + (j - j₀)) ω : ℝ) ≤ R at hcap
        rwa [show j₀ + (j - j₀) = j by omega] at hcap
    · have hu_end : m₂ - m₁ - mogCellCenter η q - 3 * η / 4 <
          (∑ i : Fin len, X (j₀ + i) ω) / cn := hblk.2.1
      have hv_end : (∑ i : Fin len, X (j₀ + i) ω) / cn <
          m₂ - m₁ - mogCellCenter η q + 3 * η / 4 := hblk.2.2.1
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ X (j₀ + k) ω) len] at hu_end hv_end
      have hsplit : (z + ∑ i ∈ Finset.range (j₀ + len), X i ω) / cn - m₂ =
          (((z + ∑ i ∈ Finset.range j₀, X i ω) / cn - m₁) - mogCellCenter η q) +
            ((∑ k ∈ Finset.range len, X (j₀ + k) ω) / cn - (m₂ - m₁ - mogCellCenter η q)) := by
        rw [Finset.sum_range_add]; field_simp [hcn.ne']; ring
      have hnb := abs_le.mp hnear
      rw [mem_ofPred_eq, hsplit]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hinf_ge : ENNReal.ofReal p_step ≤
      ⨅ q : Fin 4, P ((fun ω (i : Fin len) ↦ (X i ω, υ i ω)) ⁻¹' Bset q) :=
    le_iInf fun q ↦ by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
      exact ENNReal.ofReal_le_ofReal (hp_bound q)
  have hreal := ENNReal.toReal_mono (measure_ne_top P _)
    ((mul_le_mul_left hinf_ge _).trans (hmul.trans (measure_mono hsub)))
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp_nn] at hreal

end GoodPrefixStep

end ProbabilityTheory
