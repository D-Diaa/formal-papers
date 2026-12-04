module

public import PaperLib.Probability.MarkovProcess.CompactFellerMarkov
public import PaperLib.Probability.SkorokhodSpace.ArzelaAscoli

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Etemadi Maximal Bound and Step-Modulus Tightness Estimates for Compact Feller Processes

This module proves, unconditionally under standard Lean axioms, two quantitative path-regularity
estimates for the canonical càdlàg path law `compactFellerPathLaw` of a positive conservative
strongly continuous contraction semigroup on `C(K₀, ℝ)` pushed forward along a continuous map
`ι₀ : K₀ → Z`:

## Main results

- `PaperLib.ProbabilityTheory.compactFellerPathLaw_sup_dist_le_of_step`: Etemadi's maximal exit-time
  inequality bounding the supremum displacement probability over `[0, θ]` by twice the uniform
  single-time displacement probability at radius `r / 3`.
- `PaperLib.ProbabilityTheory.compactFellerPathLaw_not_exists_stepModulus_le`: iterated
  stopping-time
  tail bound on the Skorokhod step modulus over a horizon `T ∈ [N, N + 1]`, yielding uniform
  tightness estimates via the Arzelà–Ascoli compactness criterion on `SkorokhodSpace Z`.
-/

open scoped NNReal ENNReal Topology ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory

public section

namespace PaperLib.ProbabilityTheory

universe u₁ u₃

section EtemadiAndStopping

private lemma eval_meas {K₀ : Type u₁} [MetricSpace K₀] [CompactSpace K₀]
    [MeasurableSpace K₀] [BorelSpace K₀] (t : ℝ≥0) :
    Measurable (fun ω : SkorokhodSpace K₀ ↦ ω t) :=
  (SkorokhodSpace.measurable_iff_forall_eval.mp measurable_id) t

private lemma countable_nnrat : Countable ℚ≥0 :=
  Function.Injective.countable (f := ((↑) : ℚ≥0 → ℚ)) NNRat.cast_injective

private lemma measurableSet_dist_gt {α : Type*} [m : MeasurableSpace α] {Z : Type u₃}
    [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
    {f g : α → Z} (hf : @Measurable α Z m _ f) (hg : @Measurable α Z m _ g)
    (r : ℝ) : @MeasurableSet α m {a | r < dist (f a) (g a)} :=
  (isOpen_lt continuous_const (continuous_fst.dist continuous_snd)).measurableSet.preimage
    (hf.prodMk hg)

private abbrev pathFilt (K₀ : Type u₁) [TopologicalSpace K₀] [MeasurableSpace K₀]
    (u : ℝ≥0) : MeasurableSpace (SkorokhodSpace K₀) :=
  ⨆ (s : ℝ≥0) (_ : s ≤ u),
    MeasurableSpace.comap (fun ω : SkorokhodSpace K₀ ↦ ω s) inferInstance

private lemma pathFilt_mono {K₀ : Type u₁} [TopologicalSpace K₀] [MeasurableSpace K₀]
    {u v : ℝ≥0} (huv : u ≤ v) : pathFilt K₀ u ≤ pathFilt K₀ v :=
  iSup₂_le fun s hs ↦ le_iSup₂_of_le s (hs.trans huv) le_rfl

private lemma pathFilt_le_borel {K₀ : Type u₁} [MetricSpace K₀] [CompactSpace K₀]
    [MeasurableSpace K₀] [BorelSpace K₀] (u : ℝ≥0) :
    pathFilt K₀ u ≤ SkorokhodSpace.instMeasurableSpace := by
  have hcyl : (SkorokhodSpace.instMeasurableSpace : MeasurableSpace (SkorokhodSpace K₀)) =
      SkorokhodSpace.cylindricalSigmaAlgebra K₀ :=
    SkorokhodSpace.instMeasurableSpace_eq_cylindricalSigmaAlgebra
  rw [hcyl, SkorokhodSpace.cylindricalSigmaAlgebra_def]
  exact iSup₂_le fun s _ ↦ le_iSup (fun r : ℝ≥0 ↦
    MeasurableSpace.comap (fun ω : SkorokhodSpace K₀ ↦ ω r) inferInstance) s

private lemma measurable_eval_pathFilt {K₀ : Type u₁} [TopologicalSpace K₀] [MeasurableSpace K₀]
    {s u : ℝ≥0} (hsu : s ≤ u) :
    @Measurable (SkorokhodSpace K₀) K₀ (pathFilt K₀ u) _ (fun ω ↦ ω s) :=
  Measurable.mono (comap_measurable (fun ω : SkorokhodSpace K₀ ↦ ω s))
    (le_iSup₂_of_le s hsu le_rfl) le_rfl

private lemma exists_nnrat_of_rightContinuous_gt {K₀ : Type u₁} [TopologicalSpace K₀]
    {Z : Type u₃} [MetricSpace Z] {ι₀ : K₀ → Z} (hι₀ : Continuous ι₀) (ω : SkorokhodSpace K₀)
    {s₀ u₀ : ℝ≥0} {z : Z} {r₀ : ℝ} (hsu : s₀ < u₀) (hgt : r₀ < dist (ι₀ (ω s₀)) z) :
    ∃ q : ℚ≥0, s₀ < (q : ℝ≥0) ∧ (q : ℝ≥0) < u₀ ∧ r₀ < dist (ι₀ (ω (q : ℝ≥0))) z := by
  have hrc : ContinuousWithinAt (fun t ↦ dist (ι₀ (ω t)) z) (Set.Ioi s₀) s₀ :=
    (hι₀.continuousAt.comp_continuousWithinAt (ω.isRightContinuous s₀)).dist
      continuousWithinAt_const
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp (hrc.eventually (lt_mem_nhds hgt))
  let gap : ℝ := min ((u₀ : ℝ) - (s₀ : ℝ)) δ
  have hgap : 0 < gap := lt_min (sub_pos.mpr hsu) hδ
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt (show 0 < gap / 2 by positivity)
  let j : ℕ := ⌊(s₀ : ℝ) * ((M : ℝ) + 1)⌋₊ + 1
  let q : ℚ≥0 := (j : ℚ≥0) / ((M : ℚ≥0) + 1)
  have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hq_val : ((q : ℝ≥0) : ℝ) = (j : ℝ) / ((M : ℝ) + 1) := by simp [q]
  have hs_lt_q : (s₀ : ℝ) < ((q : ℝ≥0) : ℝ) := by
    rw [hq_val, lt_div_iff₀ hMpos]
    have := Nat.lt_floor_add_one ((s₀ : ℝ) * ((M : ℝ) + 1)); push_cast [j]; linarith
  have hq_sub : ((q : ℝ≥0) : ℝ) - (s₀ : ℝ) < gap := by
    have hfl := Nat.floor_le (mul_nonneg (NNReal.coe_nonneg s₀) hMpos.le)
    rw [hq_val]
    have hstep : (j : ℝ) / ((M : ℝ) + 1) ≤ (s₀ : ℝ) + 1 / ((M : ℝ) + 1) := by
      push_cast [j]; rw [add_div]; gcongr; exact (div_le_iff₀ hMpos).mpr hfl
    linarith
  have hs_lt_q' : s₀ < (q : ℝ≥0) := by exact_mod_cast hs_lt_q
  refine ⟨q, hs_lt_q', by exact_mod_cast (show ((q : ℝ≥0) : ℝ) < (u₀ : ℝ) by
    linarith [min_le_left ((u₀ : ℝ) - (s₀ : ℝ)) δ]), hδ_sub ⟨?_, hs_lt_q'⟩⟩
  rw [Metric.mem_ball, NNReal.dist_eq, abs_of_pos (sub_pos.mpr hs_lt_q)]
  exact hq_sub.trans_le (min_le_right _ _)

private noncomputable def dyadCeil (θ : ℝ≥0) (k : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  min θ (((⌊(2 : ℝ) ^ k * (t : ℝ)⌋₊ + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ k)

private lemma dyad_lo_le_and_lt_hi (k : ℕ) (t : ℝ≥0) :
    let j : ℕ := ⌊(2 : ℝ) ^ k * (t : ℝ)⌋₊
    (j : ℝ≥0) / (2 : ℝ≥0) ^ k ≤ t ∧ t < ((j + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ k := by
  intro j; have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  refine ⟨NNReal.coe_le_coe.mp (by
      rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat, div_le_iff₀ hpos]
      linarith [Nat.floor_le (mul_nonneg hpos.le (NNReal.coe_nonneg t))]),
    NNReal.coe_lt_coe.mp (by
      rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat, lt_div_iff₀ hpos]
      have := Nat.lt_floor_add_one ((2 : ℝ) ^ k * (t : ℝ)); push_cast; linarith)⟩

private lemma dyad_bin_eq {k i j : ℕ} {t : ℝ≥0}
    (hi1 : (i : ℝ≥0) / (2 : ℝ≥0) ^ k ≤ t) (hi2 : t < ((i + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ k)
    (hj1 : (j : ℝ≥0) / (2 : ℝ≥0) ^ k ≤ t) (hj2 : t < ((j + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ k) :
    i = j := by
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_lt_of_ge ((show ((i + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ k ≤ (j : ℝ≥0) / (2 : ℝ≥0) ^ k by
      gcongr; exact_mod_cast Nat.succ_le_of_lt hlt).trans hj1) hi2
  · exact not_lt_of_ge ((show ((j + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ k ≤ (i : ℝ≥0) / (2 : ℝ≥0) ^ k by
      gcongr; exact_mod_cast Nat.succ_le_of_lt hgt).trans hi1) hj2

private lemma tendsto_of_isRightContinuous_dyadCeil {K₀ : Type u₁} [TopologicalSpace K₀]
    (ω : SkorokhodSpace K₀) (θ t : ℝ≥0) (ht : t ≤ θ) :
    Tendsto (fun k ↦ ω (dyadCeil θ k t)) atTop (𝓝 (ω t)) := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp_rw [show ∀ k, dyadCeil t k t = t from fun k ↦ min_eq_left (dyad_lo_le_and_lt_hi k t).2.le]
    exact tendsto_const_nhds
  · have hgt : ∀ k, t < dyadCeil θ k t := fun k ↦ lt_min hlt (dyad_lo_le_and_lt_hi k t).2
    refine (ω.isRightContinuous t).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨Metric.tendsto_atTop.mpr fun ε hε ↦ ?_, Eventually.of_forall hgt⟩)
    obtain ⟨K, hK⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).eventually (gt_mem_nhds hε)).exists_forall_of_atTop
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [NNReal.dist_eq, abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr (hgt k)))]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hle1 : (dyadCeil θ k t : ℝ) ≤ ((⌊(2 : ℝ) ^ k * (t : ℝ)⌋₊ : ℝ) + 1) / (2 : ℝ) ^ k := by
      have hm := NNReal.coe_le_coe.mpr (min_le_right θ
        (((⌊(2 : ℝ) ^ k * (t : ℝ)⌋₊ + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ k))
      simp only [dyadCeil, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat,
        Nat.cast_add, Nat.cast_one] at hm ⊢
      exact hm
    have hfl := Nat.floor_le (mul_nonneg hpos.le (NNReal.coe_nonneg t))
    have hstep : ((⌊(2 : ℝ) ^ k * (t : ℝ)⌋₊ : ℝ) + 1) / (2 : ℝ) ^ k ≤
      (t : ℝ) + 1 / (2 : ℝ) ^ k := by
        rw [add_div]; gcongr; exact (div_le_iff₀ hpos).mpr (by linarith)
    exact (show (dyadCeil θ k t : ℝ) - (t : ℝ) ≤ ((2 : ℝ)⁻¹) ^ k by
      rw [inv_pow, ← one_div]; linarith).trans_lt (hK k hk)

private noncomputable def exitTime {K₀ : Type u₁} [TopologicalSpace K₀] {Z : Type u₃}
    [MetricSpace Z] (ι₀ : K₀ → Z) (r : ℝ) (θ : ℝ≥0) (ω : SkorokhodSpace K₀) : ℝ≥0 :=
  sInf ({s : ℝ≥0 | r < dist (ι₀ (ω s)) (ι₀ (ω 0))} ∪ {θ})

private lemma exitTime_le {K₀ : Type u₁} [TopologicalSpace K₀] {Z : Type u₃} [MetricSpace Z]
    (ι₀ : K₀ → Z) (r : ℝ) (θ : ℝ≥0) (ω : SkorokhodSpace K₀) : exitTime ι₀ r θ ω ≤ θ :=
  csInf_le ⟨0, fun _ _ ↦ zero_le⟩ (Set.mem_union_right _ (Set.mem_singleton θ))

private lemma measurableSet_exitTime_lt {K₀ : Type u₁} [MetricSpace K₀]
    [MeasurableSpace K₀] [BorelSpace K₀] {Z : Type u₃} [MetricSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z] {ι₀ : K₀ → Z} (hι₀ : Continuous ι₀) (r : ℝ) (θ u : ℝ≥0) :
    @MeasurableSet (SkorokhodSpace K₀) (pathFilt K₀ u) {ω | exitTime ι₀ r θ ω < u} := by
  by_cases hu : u ≤ θ
  · have hEq : {ω : SkorokhodSpace K₀ | exitTime ι₀ r θ ω < u} =
        ⋃ (q : ℚ≥0) (_ : (q : ℝ≥0) < u), {ω | r < dist (ι₀ (ω (q : ℝ≥0))) (ι₀ (ω 0))} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      refine ⟨fun hlt ↦ ?_, fun ⟨q, hqu, hqd⟩ ↦
        (csInf_le ⟨0, fun _ _ ↦ zero_le⟩ (Set.mem_union_left _ hqd)).trans_lt hqu⟩
      obtain ⟨s, hs_mem, hsu⟩ := (csInf_lt_iff ⟨0, fun _ _ ↦ zero_le⟩
        ⟨θ, Set.mem_union_right _ (Set.mem_singleton θ)⟩).mp hlt
      rcases hs_mem with hs_dist | rfl
      · obtain ⟨q, _, hqu, hqd⟩ := exists_nnrat_of_rightContinuous_gt hι₀ ω hsu hs_dist
        exact ⟨q, hqu, hqd⟩
      · exact (not_lt_of_ge hu hsu).elim
    rw [hEq]; have := countable_nnrat
    exact @MeasurableSet.iUnion _ _ (pathFilt K₀ u) _ _ fun q ↦
      @MeasurableSet.iUnion _ _ (pathFilt K₀ u) _ _ fun hqu ↦
        measurableSet_dist_gt (m := pathFilt K₀ u)
          (hι₀.measurable.comp (measurable_eval_pathFilt hqu.le))
          (hι₀.measurable.comp (measurable_eval_pathFilt zero_le)) r
  · rw [show {ω : SkorokhodSpace K₀ | exitTime ι₀ r θ ω < u} = Set.univ by
      ext ω; simp [(exitTime_le ι₀ r θ ω).trans_lt (not_le.mp hu)]]
    exact @MeasurableSet.univ _ (pathFilt K₀ u)

private lemma measurableSet_stopping_lt {K₀ : Type u₁} [TopologicalSpace K₀] [MeasurableSpace K₀]
    {σ : SkorokhodSpace K₀ → ℝ≥0}
    (hσ : ∀ t u : ℝ≥0, t < u →
      @MeasurableSet (SkorokhodSpace K₀) (pathFilt K₀ u) {ω | σ ω ≤ t}) (v : ℝ≥0) :
    @MeasurableSet (SkorokhodSpace K₀) (pathFilt K₀ v) {ω | σ ω < v} := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ v) with rfl | hv
  · rw [show {ω : SkorokhodSpace K₀ | σ ω < 0} = ∅ by ext ω; simp]
    exact @MeasurableSet.empty _ (pathFilt K₀ 0)
  · have hfrac : ∀ m : ℕ, v * ((m + 1 : ℕ) : ℝ≥0) / ((m + 2 : ℕ) : ℝ≥0) < v := fun m ↦
      NNReal.coe_lt_coe.mp (by
        have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
        push_cast; rw [div_lt_iff₀ hm2]; nlinarith [NNReal.coe_pos.mpr hv])
    have hEq : {ω : SkorokhodSpace K₀ | σ ω < v} =
        ⋃ m : ℕ, {ω | σ ω ≤ v * ((m + 1 : ℕ) : ℝ≥0) / ((m + 2 : ℕ) : ℝ≥0)} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      refine ⟨fun hlt ↦ ?_, fun ⟨m, hm⟩ ↦ hm.trans_lt (hfrac m)⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt
        (div_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hlt)) (NNReal.coe_pos.mpr hv))
      refine ⟨m, NNReal.coe_le_coe.mp ?_⟩
      have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have h1 : (1 : ℝ) / ((m : ℝ) + 2) < ((v : ℝ) - (σ ω : ℝ)) / (v : ℝ) :=
        (by gcongr; linarith : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 / ((m : ℝ) + 1)).trans_lt hm
      have h2 := (div_lt_div_iff₀ hm2 (NNReal.coe_pos.mpr hv)).mp h1
      push_cast; rw [le_div_iff₀ hm2]; linarith
    rw [hEq]; exact @MeasurableSet.iUnion _ _ (pathFilt K₀ v) _ _ fun m ↦ hσ _ v (hfrac m)

/-- **Etemadi's maximal exit-time inequality for compact Feller processes**: if the single-time
displacement beyond `r / 3` up to horizon `θ` has probability at most `β` uniformly over starting
states `x : K₀`, then the supremum displacement beyond `r` over `[0, θ]` has probability at most
`2 * β`. -/
theorem compactFellerPathLaw_sup_dist_le_of_step
    {K₀ : Type u₁} [MetricSpace K₀] [CompactSpace K₀] [MeasurableSpace K₀] [BorelSpace K₀]
    {Z : Type u₃} [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
    {ι₀ : K₀ → Z} (hι₀ : Continuous ι₀)
    (S₀ : TauCeti.Semigroups.ContractionSemigroup C(K₀, ℝ))
    (hpos₀ : ∀ (t : ℝ≥0) (g : C(K₀, ℝ)), (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ S₀ t g x)
    (hcons₀ : ∀ t : ℝ≥0, S₀ t 1 = 1) {r β : ℝ} (hr : 0 < r) (hβ : 0 ≤ β) (θ : ℝ≥0)
    (hstep : ∀ (x : K₀) (h : ℝ≥0), h ≤ θ →
      compactFellerPathLaw S₀ hpos₀ hcons₀ x
        {ω : SkorokhodSpace K₀ | r / 3 < dist (ι₀ (ω h)) (ι₀ x)} ≤ ENNReal.ofReal β) (x : K₀) :
    compactFellerPathLaw S₀ hpos₀ hcons₀ x
      {ω : SkorokhodSpace K₀ | ∃ s ≤ θ, r < dist (ι₀ (ω s)) (ι₀ (ω 0))} ≤
      ENNReal.ofReal (2 * β) := by
  let P := compactFellerPathLaw S₀ hpos₀ hcons₀
  let τ : SkorokhodSpace K₀ → ℝ≥0 := exitTime ι₀ r θ
  have hge_at_τ : ∀ ω : SkorokhodSpace K₀, (∃ s ≤ θ, r < dist (ι₀ (ω s)) (ι₀ (ω 0))) →
      r ≤ dist (ι₀ (ω (τ ω))) (ι₀ (ω 0)) := by
    rintro ω ⟨s, hsθ, hsr⟩
    rcases eq_or_lt_of_le (exitTime_le ι₀ r θ ω) with hτ_eq | hτ_lt
    · have hθ_le_s : θ ≤ s := hτ_eq ▸ csInf_le ⟨0, fun _ _ ↦ zero_le⟩ (Set.mem_union_left _ hsr)
      dsimp only [τ]; rw [hτ_eq.trans (le_antisymm hθ_le_s hsθ)]; exact hsr.le
    · by_contra hlt; push Not at hlt
      have hrc := (hι₀.continuousAt.comp_continuousWithinAt (ω.isRightContinuous (τ ω))).dist
        (continuousWithinAt_const (b := ι₀ (ω 0)))
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp (hrc.eventually (gt_mem_nhds hlt))
      let u : ℝ≥0 := min θ (τ ω + Real.toNNReal (δ / 2))
      have hτ_lt_u : τ ω < u :=
        lt_min hτ_lt (lt_add_of_pos_right (τ ω) (Real.toNNReal_pos.mpr (half_pos hδ)))
      obtain ⟨t, ht_mem, htu⟩ := (csInf_lt_iff ⟨0, fun _ _ ↦ zero_le⟩
        ⟨θ, Set.mem_union_right _ (Set.mem_singleton θ)⟩).mp hτ_lt_u
      have hτ_le_t : τ ω ≤ t := csInf_le ⟨0, fun _ _ ↦ zero_le⟩ ht_mem
      rcases ht_mem with ht_dist | rfl
      · change r < dist (ι₀ (ω t)) (ι₀ (ω 0)) at ht_dist
        rcases eq_or_lt_of_le hτ_le_t with rfl | hτ_lt_t
        · linarith
        · have ht_ball : t ∈ Metric.ball (τ ω) δ := by
            rw [Metric.mem_ball, NNReal.dist_eq,
              abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hτ_lt_t))]
            have h1 : (t : ℝ) < (τ ω : ℝ) + (Real.toNNReal (δ / 2) : ℝ) := by
              have ht_lt : t < τ ω + Real.toNNReal (δ / 2) := lt_of_lt_of_le htu (min_le_right _ _)
              exact_mod_cast ht_lt
            rw [Real.coe_toNNReal _ (by positivity)] at h1; linarith
          linarith [show dist (ι₀ (ω t)) (ι₀ (ω 0)) < r from hδ_sub ⟨ht_ball, hτ_lt_t⟩]
      · exact not_lt_of_ge (min_le_left _ _) htu
  have hsub : {ω : SkorokhodSpace K₀ | ∃ s ≤ θ, r < dist (ι₀ (ω s)) (ι₀ (ω 0))} ⊆
      {ω | ω 0 ≠ x} ∪ ({ω | r / 3 < dist (ι₀ (ω θ)) (ι₀ x)} ∪
        {ω | r / 3 < dist (ι₀ (ω θ)) (ι₀ (ω (τ ω)))}) := by
    intro ω hω; by_cases h0 : ω 0 = x
    · right; have h1 := hge_at_τ ω hω; rw [h0] at h1
      have htri := dist_triangle (ι₀ (ω (τ ω))) (ι₀ (ω θ)) (ι₀ x)
      rw [dist_comm (ι₀ (ω (τ ω))) (ι₀ (ω θ))] at htri
      by_cases hθ : r / 3 < dist (ι₀ (ω θ)) (ι₀ x)
      · exact Or.inl hθ
      · right; push Not at hθ; change r / 3 < dist (ι₀ (ω θ)) (ι₀ (ω (τ ω))); linarith
    · exact Or.inl h0
  have hnull : ∀ y : K₀, P y {η | η 0 ≠ y} = 0 := fun y ↦ by
    have hm : MeasurableSet {η : SkorokhodSpace K₀ | η 0 = y} :=
      isClosed_singleton.measurableSet.preimage (eval_meas 0)
    change P y {η | η 0 = y}ᶜ = 0
    rw [prob_compl_eq_one_sub hm, compactFellerPathLaw_eval_zero S₀ hpos₀ hcons₀ y, tsub_self]
  have hdyad_bound : ∀ k : ℕ,
      P x {ω | r / 3 < dist (ι₀ (ω θ)) (ι₀ (ω (dyadCeil θ k (τ ω))))} ≤ ENNReal.ofReal β := by
    intro k
    let N : ℕ := ⌊(2 : ℝ) ^ k * (θ : ℝ)⌋₊ + 1
    let lvl : ℕ → ℝ≥0 := fun j ↦ ((j + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ k
    let lo : ℕ → ℝ≥0 := fun j ↦ (j : ℝ≥0) / (2 : ℝ≥0) ^ k
    let E : ℕ → Set (SkorokhodSpace K₀) := fun j ↦ {ω | lo j ≤ τ ω ∧ τ ω < lvl j}
    let S_idx : Finset ℕ := (Finset.range N).filter (fun j ↦ lvl j < θ)
    have hcov : {ω | r / 3 < dist (ι₀ (ω θ)) (ι₀ (ω (dyadCeil θ k (τ ω))))} ⊆
        ⋃ j ∈ S_idx, (E j ∩ {ω | r / 3 < dist (ι₀ (ω θ)) (ι₀ (ω (lvl j)))}) := by
      intro ω hω; let j : ℕ := ⌊(2 : ℝ) ^ k * (τ ω : ℝ)⌋₊
      have ⟨hj_lo, hj_hi⟩ := dyad_lo_le_and_lt_hi k (τ ω)
      have hj_lt_θ : lvl j < θ := by
        by_contra hge
        have hEq : dyadCeil θ k (τ ω) = θ := min_eq_left (not_lt.mp hge)
        change r / 3 < dist (ι₀ (ω θ)) (ι₀ (ω (dyadCeil θ k (τ ω)))) at hω
        rw [hEq, dist_self] at hω; linarith
      have hj_N : j < N := Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_left
        (NNReal.coe_le_coe.mpr (exitTime_le ι₀ r θ ω)) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)))
      simp only [Set.mem_iUnion, S_idx, Finset.mem_filter, Finset.mem_range]
      refine ⟨j, ⟨hj_N, hj_lt_θ⟩, ⟨hj_lo, hj_hi⟩, ?_⟩
      have hEq : dyadCeil θ k (τ ω) = lvl j := min_eq_right hj_lt_θ.le
      change r / 3 < dist (ι₀ (ω θ)) (ι₀ (ω (dyadCeil θ k (τ ω)))) at hω
      rwa [hEq] at hω
    have hE_filt : ∀ j ∈ S_idx,
        @MeasurableSet (SkorokhodSpace K₀) (pathFilt K₀ (lvl j)) (E j) := fun j _ ↦ by
      have hle : lo j ≤ lvl j := by dsimp only [lo, lvl]; gcongr; exact_mod_cast Nat.le_succ j
      have h2 := MeasurableSet.compl (m := pathFilt K₀ (lvl j))
        (pathFilt_mono hle _ (measurableSet_exitTime_lt hι₀ r θ (lo j)))
      have h2' : @MeasurableSet (SkorokhodSpace K₀) (pathFilt K₀ (lvl j)) {ω | lo j ≤ τ ω} := by
        convert h2 using 1; ext ω; simp [τ, not_lt]
      exact MeasurableSet.inter (m := pathFilt K₀ (lvl j)) h2'
        (measurableSet_exitTime_lt hι₀ r θ (lvl j))
    have hE_meas : ∀ j ∈ S_idx, MeasurableSet (E j) :=
      fun j hj ↦ pathFilt_le_borel (lvl j) _ (hE_filt j hj)
    have hdisj : Set.Pairwise (S_idx : Set ℕ) (Function.onFun Disjoint E) := fun i _ j _ hij ↦
      Set.disjoint_left.mpr fun _ ⟨hi1, hi2⟩ ⟨hj1, hj2⟩ ↦ hij (dyad_bin_eq hi1 hi2 hj1 hj2)
    have hterm : ∀ j ∈ S_idx,
        P x (E j ∩ {ω | r / 3 < dist (ι₀ (ω θ)) (ι₀ (ω (lvl j)))}) ≤
          ENNReal.ofReal β * P x (E j) := fun j hj ↦ by
      let h : ℝ≥0 := θ - lvl j
      have hh_add : lvl j + h = θ := add_tsub_cancel_of_le (Finset.mem_filter.mp hj).2.le
      let B : Set (SkorokhodSpace K₀) := {η | r / 3 < dist (ι₀ (η h)) (ι₀ (η 0))}
      have hB_meas : MeasurableSet B :=
        measurableSet_dist_gt (hι₀.measurable.comp (eval_meas h))
          (hι₀.measurable.comp (eval_meas 0)) (r / 3)
      have hEq : E j ∩ {ω | r / 3 < dist (ι₀ (ω θ)) (ι₀ (ω (lvl j)))} =
          E j ∩ {ω | shiftPath (lvl j) ω ∈ B} := by ext ω; simp [B, shiftPath_apply, hh_add]
      rw [hEq, markov_compactFellerPathLaw S₀ hpos₀ hcons₀ x (lvl j) (hE_filt j hj) hB_meas]
      have hBy : ∀ y : K₀, P y B ≤ ENNReal.ofReal β := fun y ↦ by
        have hsubB : B ⊆ {η | η 0 ≠ y} ∪ {η | r / 3 < dist (ι₀ (η h)) (ι₀ y)} := fun η hη ↦ by
          by_cases h0 : η 0 = y
          · right; change r / 3 < dist (ι₀ (η h)) (ι₀ (η 0)) at hη; rwa [h0] at hη
          · exact Or.inl h0
        calc P y B ≤ P y {η | η 0 ≠ y} + P y {η | r / 3 < dist (ι₀ (η h)) (ι₀ y)} :=
              (measure_mono hsubB).trans (measure_union_le _ _)
          _ ≤ ENNReal.ofReal β := by rw [hnull y, zero_add]; exact hstep y h tsub_le_self
      exact (setLIntegral_mono' (hE_meas j hj) fun ω _ ↦ hBy (ω (lvl j))).trans_eq
        (setLIntegral_const _ _)
    calc P x {ω | r / 3 < dist (ι₀ (ω θ)) (ι₀ (ω (dyadCeil θ k (τ ω))))}
        ≤ P x (⋃ j ∈ S_idx, (E j ∩ {ω | r / 3 < dist (ι₀ (ω θ)) (ι₀ (ω (lvl j)))})) :=
          measure_mono hcov
      _ ≤ ∑ j ∈ S_idx, P x (E j ∩ {ω | r / 3 < dist (ι₀ (ω θ)) (ι₀ (ω (lvl j)))}) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ j ∈ S_idx, ENNReal.ofReal β * P x (E j) := Finset.sum_le_sum hterm
      _ = ENNReal.ofReal β * P x (⋃ j ∈ S_idx, E j) := by
          rw [← Finset.mul_sum, measure_biUnion_finset hdisj hE_meas]
      _ ≤ ENNReal.ofReal β * 1 := by gcongr; exact prob_le_one
      _ = ENNReal.ofReal β := mul_one _
  have hsecond : P x {ω | r / 3 < dist (ι₀ (ω θ)) (ι₀ (ω (τ ω)))} ≤ ENNReal.ofReal β := by
    let A : ℕ → Set (SkorokhodSpace K₀) :=
      fun K ↦ ⋂ k ≥ K, {ω | r / 3 < dist (ι₀ (ω θ)) (ι₀ (ω (dyadCeil θ k (τ ω))))}
    have hlim_sub : {ω | r / 3 < dist (ι₀ (ω θ)) (ι₀ (ω (τ ω)))} ⊆ ⋃ K, A K := fun ω hω ↦ by
      have htend : Tendsto (fun k ↦ dist (ι₀ (ω θ)) (ι₀ (ω (dyadCeil θ k (τ ω))))) atTop
          (𝓝 (dist (ι₀ (ω θ)) (ι₀ (ω (τ ω))))) :=
        tendsto_const_nhds.dist (hι₀.continuousAt.tendsto.comp
          (tendsto_of_isRightContinuous_dyadCeil ω θ (τ ω) (exitTime_le ι₀ r θ ω)))
      obtain ⟨K, hK⟩ := eventually_atTop.mp (htend.eventually (lt_mem_nhds hω))
      exact Set.mem_iUnion.mpr ⟨K, Set.mem_iInter₂.mpr hK⟩
    have hmono : Monotone A := fun i j hij _ hω ↦
      Set.mem_iInter₂.mpr fun k hk ↦ Set.mem_iInter₂.mp hω k (hij.trans hk)
    calc P x {ω | r / 3 < dist (ι₀ (ω θ)) (ι₀ (ω (τ ω)))}
        ≤ P x (⋃ K, A K) := measure_mono hlim_sub
      _ = ⨆ K, P x (A K) := hmono.measure_iUnion
      _ ≤ ENNReal.ofReal β := iSup_le fun K ↦
          (measure_mono (fun _ hω ↦ Set.mem_iInter₂.mp hω K le_rfl)).trans (hdyad_bound K)
  calc P x {ω | ∃ s ≤ θ, r < dist (ι₀ (ω s)) (ι₀ (ω 0))}
      ≤ P x {ω | ω 0 ≠ x} + (P x {ω | r / 3 < dist (ι₀ (ω θ)) (ι₀ x)} +
          P x {ω | r / 3 < dist (ι₀ (ω θ)) (ι₀ (ω (τ ω)))}) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (by gcongr; exact measure_union_le _ _))
    _ ≤ 0 + (ENNReal.ofReal β + ENNReal.ofReal β) := by rw [hnull x]; gcongr; exact hstep x θ le_rfl
    _ = ENNReal.ofReal (2 * β) := by rw [zero_add, ← ENNReal.ofReal_add hβ hβ, two_mul]

private lemma measurable_eval_min_stopping {K₀ : Type u₁} [MetricSpace K₀]
    [MeasurableSpace K₀] [BorelSpace K₀] {σ : SkorokhodSpace K₀ → ℝ≥0}
    (hσ : ∀ t u : ℝ≥0, t < u →
      @MeasurableSet (SkorokhodSpace K₀) (pathFilt K₀ u) {ω | σ ω ≤ t}) (q : ℝ≥0) :
    @Measurable (SkorokhodSpace K₀) K₀ (pathFilt K₀ q) _ (fun ω ↦ ω (min q (σ ω))) := by
  have hdyad_meas : ∀ k : ℕ, @Measurable (SkorokhodSpace K₀) K₀ (pathFilt K₀ q) _
      (fun ω ↦ ω (dyadCeil q k (min q (σ ω)))) := fun k ↦ by
    let N : ℕ := ⌊(2 : ℝ) ^ k * (q : ℝ)⌋₊ + 1
    let lvl : ℕ → ℝ≥0 := fun j ↦ ((j + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ k
    let lo : ℕ → ℝ≥0 := fun j ↦ (j : ℝ≥0) / (2 : ℝ≥0) ^ k
    let S_idx : Finset ℕ := (Finset.range N).filter (fun j ↦ lvl j < q)
    let E : ℕ → Set (SkorokhodSpace K₀) := fun j ↦ {ω | lo j ≤ σ ω ∧ σ ω < lvl j}
    have hE_meas : ∀ j ∈ S_idx, @MeasurableSet (SkorokhodSpace K₀) (pathFilt K₀ q) (E j) := by
      intro j hj; have hjq : lvl j < q := (Finset.mem_filter.mp hj).2
      have hlo_le : lo j ≤ q := (show lo j ≤ lvl j by
        dsimp only [lo, lvl]; gcongr; exact_mod_cast Nat.le_succ j).trans hjq.le
      have h2 := MeasurableSet.compl (m := pathFilt K₀ q)
        (pathFilt_mono hlo_le _ (measurableSet_stopping_lt hσ (lo j)))
      have h2' : @MeasurableSet (SkorokhodSpace K₀) (pathFilt K₀ q) {ω | lo j ≤ σ ω} := by
        convert h2 using 1; ext ω; simp [not_lt]
      exact MeasurableSet.inter (m := pathFilt K₀ q) h2'
        (pathFilt_mono hjq.le _ (measurableSet_stopping_lt hσ (lvl j)))
    let topSet : Set (SkorokhodSpace K₀) := (⋃ j ∈ S_idx, E j)ᶜ
    have htop_meas : @MeasurableSet (SkorokhodSpace K₀) (pathFilt K₀ q) topSet :=
      MeasurableSet.compl (m := pathFilt K₀ q)
        (@MeasurableSet.biUnion _ _ (pathFilt K₀ q) _ _ (Finset.countable_toSet S_idx) hE_meas)
    intro B hB
    have hpre : (fun ω ↦ ω (dyadCeil q k (min q (σ ω)))) ⁻¹' B =
        (⋃ j ∈ S_idx, (E j ∩ {ω | ω (lvl j) ∈ B})) ∪ (topSet ∩ {ω | ω q ∈ B}) := by
      ext ω; simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_ofPred_eq, topSet, Set.mem_compl_iff]
      let m : ℝ≥0 := min q (σ ω); let j : ℕ := ⌊(2 : ℝ) ^ k * (m : ℝ)⌋₊
      have ⟨hj_lo_m, hj_hi_m⟩ := dyad_lo_le_and_lt_hi k m
      by_cases hlt_q : lvl j < q
      · have hσ_lt_q : σ ω < q := by
          by_contra hge; exact not_lt_of_ge hlt_q.le ((min_eq_left (not_lt.mp hge)) ▸ hj_hi_m)
        have hm_eq : m = σ ω := min_eq_right hσ_lt_q.le
        have hdyad_eq : dyadCeil q k m = lvl j := min_eq_right hlt_q.le
        have hj_S : j ∈ S_idx := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_left
            (NNReal.coe_le_coe.mpr (min_le_left q (σ ω))) (by positivity : (0 : ℝ) ≤
              (2 : ℝ) ^ k)))),
          hlt_q⟩
        have hωE : ω ∈ E j := ⟨hm_eq ▸ hj_lo_m, hm_eq ▸ hj_hi_m⟩
        refine ⟨fun hBω ↦ Or.inl ⟨j, hj_S, hωE, hdyad_eq ▸ hBω⟩, ?_⟩
        rintro (⟨j', _, hωE', hB'⟩ | ⟨hnot, _⟩)
        · have hj_eq : j' = j := dyad_bin_eq hωE'.1 hωE'.2 hωE.1 hωE.2
          subst hj_eq; rwa [hdyad_eq]
        · exact (hnot ⟨j, hj_S, hωE⟩).elim
      · have hdyad_eq : dyadCeil q k m = q := min_eq_left (not_lt.mp hlt_q)
        have hnotE : ¬ ∃ j' ∈ S_idx, ω ∈ E j' := by
          rintro ⟨j', hj'S, hωE'⟩
          have hj'q : lvl j' < q := (Finset.mem_filter.mp hj'S).2
          have hm_eq : m = σ ω := min_eq_right (hωE'.2.trans hj'q).le
          have hj_eq : j = j' := dyad_bin_eq hj_lo_m hj_hi_m (hm_eq ▸ hωE'.1) (hm_eq ▸ hωE'.2)
          exact hlt_q (by rwa [hj_eq])
        refine ⟨fun hBω ↦ Or.inr ⟨fun ⟨j', hj'S, hωE'⟩ ↦ hnotE ⟨j', hj'S, hωE'⟩,
          hdyad_eq ▸ hBω⟩, ?_⟩
        rintro (⟨j', hj'S, hωE', _⟩ | ⟨_, hBω⟩)
        · exact (hnotE ⟨j', hj'S, hωE'⟩).elim
        · rwa [hdyad_eq]
    rw [hpre]
    exact MeasurableSet.union (m := pathFilt K₀ q)
      (@MeasurableSet.biUnion _ _ (pathFilt K₀ q) _ _ (Finset.countable_toSet S_idx) fun j hj ↦
        MeasurableSet.inter (m := pathFilt K₀ q) (hE_meas j hj)
          (hB.preimage (measurable_eval_pathFilt (Finset.mem_filter.mp hj).2.le)))
      (MeasurableSet.inter (m := pathFilt K₀ q) htop_meas
        (hB.preimage (measurable_eval_pathFilt le_rfl)))
  exact @measurable_of_tendsto_metrizable (SkorokhodSpace K₀) K₀ (pathFilt K₀ q) _ _ _ _
    (fun k ω ↦ ω (dyadCeil q k (min q (σ ω)))) _ hdyad_meas
    (tendsto_pi_nhds.mpr fun ω ↦ tendsto_of_isRightContinuous_dyadCeil ω q _ (min_le_left _ _))

private lemma measurable_shiftPath_stopping {K₀ : Type u₁} [MetricSpace K₀] [CompactSpace K₀]
    [MeasurableSpace K₀] [BorelSpace K₀] {σ : SkorokhodSpace K₀ → ℝ≥0}
    (hσ : ∀ t u : ℝ≥0, t < u →
      @MeasurableSet (SkorokhodSpace K₀) (pathFilt K₀ u) {ω | σ ω ≤ t}) :
    Measurable (fun ω : SkorokhodSpace K₀ ↦ shiftPath (σ ω) ω) := by
  rw [SkorokhodSpace.measurable_iff_forall_eval]; intro u
  have hσu : ∀ t v : ℝ≥0, t < v →
      @MeasurableSet (SkorokhodSpace K₀) (pathFilt K₀ v) {ω | σ ω + u ≤ t} := fun t v htv ↦ by
    by_cases hut : u ≤ t
    · have hEq : {ω | σ ω + u ≤ t} = {ω | σ ω ≤ t - u} := by
        ext ω; simp only [Set.mem_ofPred_eq]
        constructor <;> intro h <;> exact NNReal.coe_le_coe.mp (by
          have h1 := NNReal.coe_le_coe.mpr h; have h2 := NNReal.coe_le_coe.mpr hut
          rw [NNReal.coe_add] at *; rw [NNReal.coe_sub hut] at *; linarith)
      rw [hEq]; exact hσ (t - u) v (lt_of_le_of_lt tsub_le_self htv)
    · rw [show {ω : SkorokhodSpace K₀ | σ ω + u ≤ t} = ∅ by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact lt_of_lt_of_le (not_le.mp hut) le_add_self]
      exact @MeasurableSet.empty _ (pathFilt K₀ v)
  refine measurable_of_tendsto_metrizable
    (f := fun n : ℕ ↦ fun ω : SkorokhodSpace K₀ ↦ ω (min (n : ℝ≥0) (σ ω + u)))
    (fun n ↦ (measurable_eval_min_stopping hσu n).mono (pathFilt_le_borel n) le_rfl)
    (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  obtain ⟨N, hN⟩ := exists_nat_ge (σ ω + u)
  exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ by
    simp only [shiftPath_apply, min_eq_right (hN.trans (Nat.cast_le.mpr hn))]⟩)

private noncomputable def iterExit {K₀ : Type u₁} [TopologicalSpace K₀] {Z : Type u₃}
    [MetricSpace Z] (ι₀ : K₀ → Z) (r : ℝ) (H : ℝ≥0) : ℕ → SkorokhodSpace K₀ → ℝ≥0
  | 0, _ => 0
  | k + 1, ω => min H (iterExit ι₀ r H k ω + exitTime ι₀ r H (shiftPath (iterExit ι₀ r H k ω) ω))

private lemma iterExit_le_H {K₀ : Type u₁} [TopologicalSpace K₀] {Z : Type u₃} [MetricSpace Z]
    (ι₀ : K₀ → Z) (r : ℝ) (H : ℝ≥0) : ∀ k ω, iterExit ι₀ r H k ω ≤ H
  | 0, _ => zero_le
  | _ + 1, _ => min_le_left _ _

private lemma iterExit_osc_le {K₀ : Type u₁} [TopologicalSpace K₀] {Z : Type u₃} [MetricSpace Z]
    {ι₀ : K₀ → Z} {r : ℝ} {H : ℝ≥0} (k : ℕ) (ω : SkorokhodSpace K₀)
    {u v : ℝ≥0} (hu1 : iterExit ι₀ r H k ω ≤ u) (hu2 : u < iterExit ι₀ r H (k + 1) ω)
    (hv1 : iterExit ι₀ r H k ω ≤ v) (hv2 : v < iterExit ι₀ r H (k + 1) ω) :
    dist (ι₀ (ω u)) (ι₀ (ω v)) ≤ 2 * r := by
  have hstep : ∀ w, iterExit ι₀ r H k ω ≤ w → w < iterExit ι₀ r H (k + 1) ω →
      dist (ι₀ (ω w)) (ι₀ (ω (iterExit ι₀ r H k ω))) ≤ r := fun w hw1 hw2 ↦ by
    have hlt_sum := lt_of_lt_of_le hw2 (min_le_right _ _)
    let d : ℝ≥0 := w - iterExit ι₀ r H k ω
    have hd_add : iterExit ι₀ r H k ω + d = w := add_tsub_cancel_of_le hw1
    have hd_lt : d < exitTime ι₀ r H (shiftPath (iterExit ι₀ r H k ω) ω) := by
      by_contra hge
      exact not_lt_of_ge (hd_add ▸ add_le_add_right (not_lt.mp hge) _) hlt_sum
    by_contra hgt; push Not at hgt
    exact not_lt_of_ge (csInf_le ⟨0, fun _ _ ↦ zero_le⟩
      (Set.mem_union_left _ (by simpa [shiftPath_apply, hd_add] using hgt))) hd_lt
  linarith [hstep u hu1 hu2, hstep v hv1 hv2,
    dist_triangle_right (ι₀ (ω u)) (ι₀ (ω v)) (ι₀ (ω (iterExit ι₀ r H k ω)))]

private lemma isStoppingTime_iterExit {K₀ : Type u₁} [MetricSpace K₀]
    [MeasurableSpace K₀] [BorelSpace K₀] {Z : Type u₃} [MetricSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z] {ι₀ : K₀ → Z} (hι₀ : Continuous ι₀) {r : ℝ} (hr : 0 < r)
    (H : ℝ≥0) :
    ∀ k (t u : ℝ≥0), t < u →
      @MeasurableSet (SkorokhodSpace K₀) (pathFilt K₀ u) {ω | iterExit ι₀ r H k ω ≤ t} := by
  intro k; induction k with
  | zero =>
    intro t u _
    rw [show {ω : SkorokhodSpace K₀ | iterExit ι₀ r H 0 ω ≤ t} = Set.univ by
      ext ω; simp [iterExit]]
    exact @MeasurableSet.univ _ (pathFilt K₀ u)
  | succ k ih =>
    have hlt_succ : ∀ v : ℝ≥0,
        @MeasurableSet (SkorokhodSpace K₀) (pathFilt K₀ v)
          {ω | iterExit ι₀ r H (k + 1) ω < v} := fun v ↦ by
      by_cases hv : v ≤ H
      · have hEq : {ω : SkorokhodSpace K₀ | iterExit ι₀ r H (k + 1) ω < v} =
            ⋃ (q : ℚ≥0) (_ : (q : ℝ≥0) < v), ({ω | iterExit ι₀ r H k ω < (q : ℝ≥0)} ∩
              {ω | r < dist (ι₀ (ω (q : ℝ≥0))) (ι₀ (ω (min (q : ℝ≥0) (iterExit ι₀ r H k ω))))})
                := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
          constructor
          · intro hlt
            have hsum_lt : iterExit ι₀ r H k ω +
                exitTime ι₀ r H (shiftPath (iterExit ι₀ r H k ω) ω) < v := by
              by_contra hge; exact not_lt_of_ge (le_min hv (not_lt.mp hge)) hlt
            have hle_v : iterExit ι₀ r H k ω ≤ v := le_trans le_self_add hsum_lt.le
            have hτ_lt : exitTime ι₀ r H (shiftPath (iterExit ι₀ r H k ω) ω) <
                v - iterExit ι₀ r H k ω :=
              lt_of_add_lt_add_left (by rwa [add_tsub_cancel_of_le hle_v])
            obtain ⟨s, hs_mem, hsv⟩ := (csInf_lt_iff ⟨0, fun _ _ ↦ zero_le⟩
              ⟨H, Set.mem_union_right _ (Set.mem_singleton H)⟩).mp hτ_lt
            rcases hs_mem with hs_dist | rfl
            · have hs_pos : 0 < s := by
                rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with rfl | hp
                · simp [shiftPath_apply] at hs_dist; linarith
                · exact hp
              have hbase_lt : iterExit ι₀ r H k ω + s < v := by
                have := add_lt_add_right hsv (iterExit ι₀ r H k ω)
                rwa [add_tsub_cancel_of_le hle_v] at this
              obtain ⟨q, hq_gt, hqv, hqd⟩ := exists_nnrat_of_rightContinuous_gt hι₀ ω hbase_lt
                (by simpa [shiftPath_apply] using hs_dist)
              have hσq : iterExit ι₀ r H k ω < (q : ℝ≥0) :=
                (lt_add_of_pos_right _ hs_pos).trans hq_gt
              exact ⟨q, hqv, hσq, by rwa [min_eq_right hσq.le]⟩
            · exact (not_lt_of_ge (tsub_le_self.trans hv) hsv).elim
          · rintro ⟨q, hqv, hσq, hdist⟩; rw [min_eq_right hσq.le] at hdist
            let d : ℝ≥0 := (q : ℝ≥0) - iterExit ι₀ r H k ω
            have hd_add : iterExit ι₀ r H k ω + d = (q : ℝ≥0) := add_tsub_cancel_of_le hσq.le
            have hτ_le : exitTime ι₀ r H (shiftPath (iterExit ι₀ r H k ω) ω) ≤ d :=
              csInf_le ⟨0, fun _ _ ↦ zero_le⟩
                (Set.mem_union_left _ (by simpa [shiftPath_apply, hd_add] using hdist))
            exact (min_le_right _ _).trans_lt ((hd_add ▸ add_le_add_right hτ_le _).trans_lt hqv)
        rw [hEq]; have := countable_nnrat
        exact @MeasurableSet.iUnion _ _ (pathFilt K₀ v) _ _ fun q ↦
          @MeasurableSet.iUnion _ _ (pathFilt K₀ v) _ _ fun hqv ↦
            MeasurableSet.inter (m := pathFilt K₀ v)
              (pathFilt_mono hqv.le _ (measurableSet_stopping_lt ih (q : ℝ≥0)))
              (measurableSet_dist_gt (m := pathFilt K₀ v)
                (hι₀.measurable.comp (measurable_eval_pathFilt hqv.le))
                (hι₀.measurable.comp ((measurable_eval_min_stopping ih (q : ℝ≥0)).mono
                  (pathFilt_mono hqv.le) le_rfl)) r)
      · rw [show {ω : SkorokhodSpace K₀ | iterExit ι₀ r H (k + 1) ω < v} = Set.univ by
          ext ω; simp [(iterExit_le_H ι₀ r H (k + 1) ω).trans_lt (not_le.mp hv)]]
        exact @MeasurableSet.univ _ (pathFilt K₀ v)
    intro t u htu
    have hEq : {ω : SkorokhodSpace K₀ | iterExit ι₀ r H (k + 1) ω ≤ t} =
        ⋂ m : ℕ, {ω | iterExit ι₀ r H (k + 1) ω < t + (u - t) / ((m + 2 : ℕ) : ℝ≥0)} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      refine ⟨fun hle m ↦ hle.trans_lt
        (lt_add_of_pos_right t (div_pos (tsub_pos_of_lt htu) (by positivity))), fun hall ↦ ?_⟩
      by_contra hgt; push Not at hgt
      have hut : (0 : ℝ) < ((u - t : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (tsub_pos_of_lt htu)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt
        (div_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hgt)) hut)
      have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have h1 : (1 : ℝ) / ((m : ℝ) + 2) <
          ((iterExit ι₀ r H (k + 1) ω : ℝ) - (t : ℝ)) / ((u - t : ℝ≥0) : ℝ) :=
        (by gcongr; linarith : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 / ((m : ℝ) + 1)).trans_lt hm
      have h2 := (div_lt_div_iff₀ hm2 hut).mp h1
      have h3 := NNReal.coe_lt_coe.mpr (hall m)
      push_cast at h3; rw [← sub_lt_iff_lt_add', lt_div_iff₀ hm2] at h3; linarith
    rw [hEq]
    refine @MeasurableSet.iInter _ _ (pathFilt K₀ u) _ _ fun m ↦ pathFilt_mono ?_ _ (hlt_succ _)
    have h1 : (u - t) / ((m + 2 : ℕ) : ℝ≥0) ≤ u - t :=
      div_le_self zero_le (by exact_mod_cast (by omega : 1 ≤ m + 2))
    exact (add_le_add_right h1 t).trans (add_tsub_cancel_of_le htu.le).le

@[instance_reducible]
private def stoppingFilt {K₀ : Type u₁} [TopologicalSpace K₀] [MeasurableSpace K₀]
    {σ : SkorokhodSpace K₀ → ℝ≥0}
    (hσ : ∀ t u : ℝ≥0, t < u →
      @MeasurableSet (SkorokhodSpace K₀) (pathFilt K₀ u) {ω | σ ω ≤ t}) :
    MeasurableSpace (SkorokhodSpace K₀) where
  MeasurableSet' A :=
    ∀ t u : ℝ≥0, t < u → @MeasurableSet (SkorokhodSpace K₀) (pathFilt K₀ u) (A ∩ {ω | σ ω ≤ t})
  measurableSet_empty t u _ := by rw [Set.empty_inter]; exact @MeasurableSet.empty _ (pathFilt K₀ u)
  measurableSet_compl A hA t u htu := by
    rw [show Aᶜ ∩ {ω | σ ω ≤ t} = {ω | σ ω ≤ t} \ (A ∩ {ω | σ ω ≤ t}) by ext ω; simp [and_comm]]
    exact MeasurableSet.diff (m := pathFilt K₀ u) (hσ t u htu) (hA t u htu)
  measurableSet_iUnion f hf t u htu := by
    rw [Set.iUnion_inter]; exact @MeasurableSet.iUnion _ _ (pathFilt K₀ u) _ _ fun n ↦ hf n t u htu

private lemma stoppingFilt_le_borel {K₀ : Type u₁} [MetricSpace K₀] [CompactSpace K₀]
    [MeasurableSpace K₀] [BorelSpace K₀] {σ : SkorokhodSpace K₀ → ℝ≥0}
    (hσ : ∀ t u : ℝ≥0, t < u →
      @MeasurableSet (SkorokhodSpace K₀) (pathFilt K₀ u) {ω | σ ω ≤ t}) :
    stoppingFilt hσ ≤ SkorokhodSpace.instMeasurableSpace := fun A hA ↦ by
  rw [show A = ⋃ n : ℕ, (A ∩ {ω | σ ω ≤ (n : ℝ≥0)}) by
    ext ω; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ let ⟨n, hn⟩ := exists_nat_ge (σ ω); ⟨n, h, hn⟩, fun ⟨_, h, _⟩ ↦ h⟩]
  exact MeasurableSet.iUnion fun n ↦
    pathFilt_le_borel ((n : ℝ≥0) + 1) _ (hA n ((n : ℝ≥0) + 1) (lt_add_one _))

private lemma measurable_self_stoppingFilt {K₀ : Type u₁} [TopologicalSpace K₀] [MeasurableSpace K₀]
    {σ : SkorokhodSpace K₀ → ℝ≥0}
    (hσ : ∀ t u : ℝ≥0, t < u →
      @MeasurableSet (SkorokhodSpace K₀) (pathFilt K₀ u) {ω | σ ω ≤ t}) :
    @Measurable (SkorokhodSpace K₀) ℝ≥0 (stoppingFilt hσ) _ σ := by
  refine @measurable_of_Iic ℝ≥0 (SkorokhodSpace K₀) _ _ _ (stoppingFilt hσ) _ _ _ _ fun a t u htu ↦
    ?_
  rw [show σ ⁻¹' Set.Iic a ∩ {ω | σ ω ≤ t} = {ω | σ ω ≤ min a t} by ext ω; simp [le_min_iff]]
  exact hσ (min a t) u (lt_of_le_of_lt (min_le_right a t) htu)

private lemma lintegral_strongMarkov_mul
    {K₀ : Type u₁} [MetricSpace K₀] [CompactSpace K₀] [MeasurableSpace K₀] [BorelSpace K₀]
    (S₀ : TauCeti.Semigroups.ContractionSemigroup C(K₀, ℝ))
    (hpos₀ : ∀ (t : ℝ≥0) (g : C(K₀, ℝ)), (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ S₀ t g x)
    (hcons₀ : ∀ t : ℝ≥0, S₀ t 1 = 1) (x : K₀) {σ : SkorokhodSpace K₀ → ℝ≥0}
    (hσ : ∀ t u : ℝ≥0, t < u →
      @MeasurableSet (SkorokhodSpace K₀) (pathFilt K₀ u) {ω | σ ω ≤ t})
    {B : Set (SkorokhodSpace K₀)} (hB : MeasurableSet B) {f : SkorokhodSpace K₀ → ℝ≥0∞}
    (hf : @Measurable (SkorokhodSpace K₀) ℝ≥0∞ (stoppingFilt hσ) _ f) :
    ∫⁻ ω in {ω | shiftPath (σ ω) ω ∈ B}, f ω ∂(compactFellerPathLaw S₀ hpos₀ hcons₀ x) =
      ∫⁻ ω, f ω * compactFellerPathLaw S₀ hpos₀ hcons₀ (ω (σ ω)) B
        ∂(compactFellerPathLaw S₀ hpos₀ hcons₀ x) := by
  let P := compactFellerPathLaw S₀ hpos₀ hcons₀
  let φ : ℕ → @SimpleFunc (SkorokhodSpace K₀) (stoppingFilt hσ) ℝ≥0∞ :=
    @SimpleFunc.eapprox (SkorokhodSpace K₀) (stoppingFilt hσ) f
  have hφ_m : ∀ n, Measurable (fun ω ↦ φ n ω) := fun n ↦
    (@SimpleFunc.measurable _ _ (stoppingFilt hσ) _ (φ n)).mono (stoppingFilt_le_borel hσ) le_rfl
  have hP_meas : Measurable (fun ω : SkorokhodSpace K₀ ↦ P (ω (σ ω)) B) :=
    (measurable_compactFellerPathLaw S₀ hpos₀ hcons₀ B hB).comp (by
      simpa [shiftPath_apply] using
        (SkorokhodSpace.measurable_iff_forall_eval.mp (measurable_shiftPath_stopping hσ)) 0)
  have hstep : ∀ g : @SimpleFunc (SkorokhodSpace K₀) (stoppingFilt hσ) ℝ≥0∞,
      ∫⁻ ω in {ω | shiftPath (σ ω) ω ∈ B}, g ω ∂(P x) = ∫⁻ ω, g ω * P (ω (σ ω)) B ∂(P x) :=
    fun g ↦ by
      refine @SimpleFunc.induction (SkorokhodSpace K₀) ℝ≥0∞ (stoppingFilt hσ) _
        (fun g ↦ ∫⁻ ω in {ω | shiftPath (σ ω) ω ∈ B}, g ω ∂(P x) =
          ∫⁻ ω, g ω * P (ω (σ ω)) B ∂(P x)) ?_ ?_ g
      · intro c A hA
        have hA_b : MeasurableSet A := stoppingFilt_le_borel hσ A hA
        have h1 : (fun ω ↦ (@SimpleFunc.piecewise _ _ (stoppingFilt hσ) A hA
            (@SimpleFunc.const _ ℝ≥0∞ (stoppingFilt hσ) c)
            (@SimpleFunc.const _ ℝ≥0∞ (stoppingFilt hσ) 0)) ω) =
            A.indicator (fun _ ↦ c) := by ext ω; by_cases h : ω ∈ A <;> simp [h]
        have h2 : (fun ω ↦ (@SimpleFunc.piecewise _ _ (stoppingFilt hσ) A hA
            (@SimpleFunc.const _ ℝ≥0∞ (stoppingFilt hσ) c)
            (@SimpleFunc.const _ ℝ≥0∞ (stoppingFilt hσ) 0)) ω * P (ω (σ ω)) B) =
            A.indicator (fun ω ↦ c * P (ω (σ ω)) B) := by ext ω; by_cases h : ω ∈ A <;> simp [h]
        rw [h1, h2, lintegral_indicator hA_b, Measure.restrict_restrict hA_b, setLIntegral_const,
          lintegral_indicator hA_b, lintegral_const_mul c hP_meas,
          strongMarkov_compactFellerPathLaw S₀ hpos₀ hcons₀ x σ A B hσ hA hB]
      · intro g₁ g₂ _ h1 h2
        have hm1 : Measurable (fun ω ↦ g₁ ω) :=
          (@SimpleFunc.measurable _ _ (stoppingFilt hσ) _ g₁).mono (stoppingFilt_le_borel hσ) le_rfl
        have hm1P : Measurable (fun ω ↦ g₁ ω * P (ω (σ ω)) B) := hm1.mul hP_meas
        simp only [FunLike.coe_add, Pi.add_apply, add_mul]
        rw [lintegral_add_left hm1, lintegral_add_left hm1P, h1, h2]
  have hsup : ∀ ω, f ω = ⨆ n, φ n ω := fun ω ↦
    (@SimpleFunc.iSup_eapprox_apply _ (stoppingFilt hσ) f hf ω).symm
  have hmono : Monotone (fun n ω ↦ φ n ω) := fun i j hij ω ↦
    @SimpleFunc.monotone_eapprox _ (stoppingFilt hσ) f i j hij ω
  have hL : ∫⁻ ω in {ω | shiftPath (σ ω) ω ∈ B}, f ω ∂(P x) =
      ⨆ n, ∫⁻ ω in {ω | shiftPath (σ ω) ω ∈ B}, φ n ω ∂(P x) := by
    rw [show f = fun ω ↦ ⨆ n, φ n ω from funext hsup, lintegral_iSup hφ_m hmono]
  have hR : ∫⁻ ω, f ω * P (ω (σ ω)) B ∂(P x) = ⨆ n, ∫⁻ ω, φ n ω * P (ω (σ ω)) B ∂(P x) := by
    rw [show (fun ω ↦ f ω * P (ω (σ ω)) B) = fun ω ↦ ⨆ n, φ n ω * P (ω (σ ω)) B from
      funext fun ω ↦ by rw [hsup ω, ENNReal.iSup_mul (fun n ↦ φ n ω)]]
    exact lintegral_iSup (f := fun n ω ↦ φ n ω * P (ω (σ ω)) B)
      (fun n ↦ (hφ_m n).mul hP_meas) (fun i j hij ω ↦ by dsimp only; gcongr; exact hmono hij ω)
  rw [hL, hR]; exact iSup_congr fun n ↦ hstep (φ n)

private lemma measurableSet_exists_dist_gt {K₀ : Type u₁} [MetricSpace K₀] [CompactSpace K₀]
    [MeasurableSpace K₀] [BorelSpace K₀] {Z : Type u₃} [MetricSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z] {ι₀ : K₀ → Z} (hι₀ : Continuous ι₀) (r : ℝ) (s₀ : ℝ≥0) :
    MeasurableSet {η : SkorokhodSpace K₀ | ∃ s ≤ s₀, r < dist (ι₀ (η s)) (ι₀ (η 0))} := by
  have hEq : {η : SkorokhodSpace K₀ | ∃ s ≤ s₀, r < dist (ι₀ (η s)) (ι₀ (η 0))} =
      {η | r < dist (ι₀ (η s₀)) (ι₀ (η 0))} ∪
        ⋃ (q : ℚ≥0) (_ : (q : ℝ≥0) < s₀), {η | r < dist (ι₀ (η (q : ℝ≥0))) (ι₀ (η 0))} := by
    ext η; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion]
    refine ⟨fun ⟨s, hs, hdist⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases eq_or_lt_of_le hs with rfl | hlt
      · exact Or.inl hdist
      · obtain ⟨q, _, hqs, hqd⟩ := exists_nnrat_of_rightContinuous_gt hι₀ η hlt hdist
        exact Or.inr ⟨q, hqs, hqd⟩
    · rcases h with h | ⟨q, hq, hdist⟩
      · exact ⟨s₀, le_rfl, h⟩
      · exact ⟨(q : ℝ≥0), hq.le, hdist⟩
  rw [hEq]; have := countable_nnrat
  have hm : ∀ t : ℝ≥0, MeasurableSet {η : SkorokhodSpace K₀ | r < dist (ι₀ (η t)) (ι₀ (η 0))} :=
    fun t ↦ measurableSet_dist_gt (hι₀.measurable.comp (eval_meas t))
      (hι₀.measurable.comp (eval_meas 0)) r
  exact (hm s₀).union (MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦ hm (q : ℝ≥0))

private lemma iterExit_badEvents_le
    {K₀ : Type u₁} [MetricSpace K₀] [CompactSpace K₀] [MeasurableSpace K₀] [BorelSpace K₀]
    {Z : Type u₃} [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
    {ι₀ : K₀ → Z} (hι₀ : Continuous ι₀)
    (S₀ : TauCeti.Semigroups.ContractionSemigroup C(K₀, ℝ))
    (hpos₀ : ∀ (t : ℝ≥0) (g : C(K₀, ℝ)), (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ S₀ t g x)
    (hcons₀ : ∀ t : ℝ≥0, S₀ t 1 = 1) {r : ℝ} (hr : 0 < r) (N : ℕ)
    {θ : ℝ≥0} (hθ_pos : 0 < θ) (hθ_small : (θ : ℝ) < 1 / 4)
    (hαθ : ∀ x : K₀, compactFellerPathLaw S₀ hpos₀ hcons₀ x
      {ω | ∃ s ≤ 2 * θ, r < dist (ι₀ (ω s)) (ι₀ (ω 0))} ≤ ENNReal.ofReal (1 / 4))
    {δ : ℝ≥0} (hδ_pos : 0 < δ) (hδ_small : (δ : ℝ) < 1 / 4) {γ : ℝ}
    (hαδ : ∀ x : K₀, compactFellerPathLaw S₀ hpos₀ hcons₀ x
      {ω | ∃ s ≤ 2 * δ, r < dist (ι₀ (ω s)) (ι₀ (ω 0))} ≤ ENNReal.ofReal γ)
    (x : K₀) (M : ℕ) :
    let H' : ℝ≥0 := (N : ℝ≥0) + 1 / 2
    let H : ℝ≥0 := (N : ℝ≥0) + 1
    let P := compactFellerPathLaw S₀ hpos₀ hcons₀ x
    P {ω | iterExit ι₀ r H M ω ≤ H'} ≤
        ENNReal.ofReal (Real.exp ((H' : ℝ) / (θ : ℝ))) * (ENNReal.ofReal (3 / 4)) ^ M ∧
      ∀ k < M, P {ω | iterExit ι₀ r H k ω ≤ H' ∧
        (iterExit ι₀ r H (k + 1) ω : ℝ) - (iterExit ι₀ r H k ω : ℝ) ≤ (δ : ℝ)} ≤
          ENNReal.ofReal γ := by
  intro H' H P; have hθ_coe_pos : (0 : ℝ) < (θ : ℝ) := hθ_pos
  have hexit_sub : ∀ {s₀ : ℝ≥0}, 0 < s₀ → 2 * s₀ < H →
      ∀ η, exitTime ι₀ r H η ≤ s₀ → ∃ s ≤ 2 * s₀, r < dist (ι₀ (η s)) (ι₀ (η 0)) := by
    intro s₀ hs₀ h2H η hle
    have hlt2 : s₀ < 2 * s₀ := NNReal.coe_lt_coe.mp (by
      rw [NNReal.coe_mul, NNReal.coe_ofNat]; linarith [NNReal.coe_pos.mpr hs₀])
    obtain ⟨s, hs_mem, hs_lt⟩ := (csInf_lt_iff ⟨0, fun _ _ ↦ zero_le⟩
      ⟨H, Set.mem_union_right _ (Set.mem_singleton H)⟩).mp (hle.trans_lt hlt2)
    rcases hs_mem with hs_dist | rfl
    · exact ⟨s, hs_lt.le, hs_dist⟩
    · exact (not_lt_of_ge h2H.le hs_lt).elim
  have hsum_of_lt : ∀ k ω, iterExit ι₀ r H (k + 1) ω < H →
      iterExit ι₀ r H (k + 1) ω =
        iterExit ι₀ r H k ω + exitTime ι₀ r H (shiftPath (iterExit ι₀ r H k ω) ω) :=
          fun k ω hlt ↦ by
    change min H (iterExit ι₀ r H k ω + exitTime ι₀ r H (shiftPath (iterExit ι₀ r H k ω) ω)) = _
    by_cases hle : iterExit ι₀ r H k ω + exitTime ι₀ r H (shiftPath (iterExit ι₀ r H k ω) ω) ≤ H
    · exact min_eq_right hle
    · exact (ne_of_lt hlt (min_eq_left (le_of_not_ge hle))).elim
  have hA_stop : ∀ k, @MeasurableSet (SkorokhodSpace K₀)
      (stoppingFilt (isStoppingTime_iterExit hι₀ hr H k)) {ω | iterExit ι₀ r H k ω ≤ H'} :=
    fun k t u htu ↦ by
      rw [show {ω | iterExit ι₀ r H k ω ≤ H'} ∩ {ω | iterExit ι₀ r H k ω ≤ t} =
          {ω | iterExit ι₀ r H k ω ≤ min H' t} by ext ω; simp [le_min_iff]]
      exact isStoppingTime_iterExit hι₀ hr H k (min H' t) u (lt_of_le_of_lt (min_le_right _ _) htu)
  constructor
  · let w : ℕ → SkorokhodSpace K₀ → ℝ≥0∞ := fun k ω ↦
      {ω | iterExit ι₀ r H k ω ≤ H'}.indicator
        (fun ω ↦ ENNReal.ofReal (Real.exp (-(iterExit ι₀ r H k ω : ℝ) / (θ : ℝ)))) ω
    have hw_step : ∀ k : ℕ, ∫⁻ ω, w (k + 1) ω ∂P ≤ ENNReal.ofReal (3 / 4) * ∫⁻ ω, w k ω ∂P := by
      intro k
      let Bθ : Set (SkorokhodSpace K₀) := {η | ∃ s ≤ 2 * θ, r < dist (ι₀ (η s)) (ι₀ (η 0))}
      have h2θ_lt_H : 2 * θ < H := NNReal.coe_lt_coe.mp (by
        simp only [H]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) N])
      have hpt : ∀ ω, w (k + 1) ω ≤
          {ω | shiftPath (iterExit ι₀ r H k ω) ω ∈ Bθ}.indicator (w k) ω +
            ENNReal.ofReal (Real.exp (-1)) * w k ω := fun ω ↦ by
        by_cases hsucc : iterExit ι₀ r H (k + 1) ω ≤ H'
        · have hprev : iterExit ι₀ r H k ω ≤ H' :=
            (le_min (iterExit_le_H ι₀ r H k ω) le_self_add).trans hsucc
          have hH'_lt_H : H' < H := NNReal.coe_lt_coe.mp (by simp only [H', H]; push_cast; linarith)
          have hsum_eq := hsum_of_lt k ω (hsucc.trans_lt hH'_lt_H)
          have hwk : w k ω =
              ENNReal.ofReal (Real.exp (-(iterExit ι₀ r H k ω : ℝ) / (θ : ℝ))) :=
            Set.indicator_of_mem (show ω ∈ {ω | iterExit ι₀ r H k ω ≤ H'} from hprev) _
          have hwk1 : w (k + 1) ω =
              ENNReal.ofReal (Real.exp (-(iterExit ι₀ r H (k + 1) ω : ℝ) / (θ : ℝ))) :=
            Set.indicator_of_mem (show ω ∈ {ω | iterExit ι₀ r H (k + 1) ω ≤ H'} from hsucc) _
          by_cases hτ : exitTime ι₀ r H (shiftPath (iterExit ι₀ r H k ω) ω) ≤ θ
          · rw [Set.indicator_of_mem (hexit_sub hθ_pos h2θ_lt_H _ hτ)]; change _ ≤ _
            rw [hwk1, hwk]
            have hnn := NNReal.coe_nonneg (exitTime ι₀ r H (shiftPath (iterExit ι₀ r H k ω) ω))
            refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
              rw [hsum_eq, NNReal.coe_add]
              exact div_le_div_of_nonneg_right (by linarith) hθ_coe_pos.le))).trans le_self_add
          · have hτ_gt : (θ : ℝ) < (exitTime ι₀ r H (shiftPath (iterExit ι₀ r H k ω) ω) : ℝ) :=
              not_le.mp hτ
            change _ ≤ _; rw [hwk1, hwk, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
            refine (ENNReal.ofReal_le_ofReal (by
              rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
              rw [hsum_eq, NNReal.coe_add,
                show (-1 : ℝ) = -(θ : ℝ) / (θ : ℝ) by field_simp [hθ_coe_pos.ne'], ← add_div]
              exact div_le_div_of_nonneg_right (by linarith) hθ_coe_pos.le)).trans le_add_self
        · simp [w, hsucc]
      have hσk := isStoppingTime_iterExit hι₀ hr H k
      have hw_meas : @Measurable (SkorokhodSpace K₀) ℝ≥0∞ (stoppingFilt hσk) _ (w k) :=
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (((NNReal.continuous_coe.measurable.comp
            (measurable_self_stoppingFilt hσk)).neg).div_const (θ : ℝ)))).indicator (hA_stop k)
      have hBθ_m : MeasurableSet Bθ := measurableSet_exists_dist_gt hι₀ r (2 * θ)
      have hBθ_shift : MeasurableSet {ω | shiftPath (iterExit ι₀ r H k ω) ω ∈ Bθ} :=
        hBθ_m.preimage (measurable_shiftPath_stopping hσk)
      have hw_borel : Measurable (w k) := hw_meas.mono (stoppingFilt_le_borel hσk) le_rfl
      have hterm1 : ∫⁻ ω in {ω | shiftPath (iterExit ι₀ r H k ω) ω ∈ Bθ}, w k ω ∂P ≤
          ENNReal.ofReal (1 / 4) * ∫⁻ ω, w k ω ∂P := by
        rw [lintegral_strongMarkov_mul S₀ hpos₀ hcons₀ x hσk hBθ_m hw_meas]
        calc ∫⁻ ω, w k ω * compactFellerPathLaw S₀ hpos₀ hcons₀ (ω (iterExit ι₀ r H k ω)) Bθ ∂P
            ≤ ∫⁻ ω, w k ω * ENNReal.ofReal (1 / 4) ∂P :=
              lintegral_mono fun ω ↦ by gcongr; exact hαθ (ω (iterExit ι₀ r H k ω))
          _ = ENNReal.ofReal (1 / 4) * ∫⁻ ω, w k ω ∂P := by
              simp_rw [mul_comm (w k _)]; exact lintegral_const_mul _ hw_borel
      have hsum_const : ENNReal.ofReal (1 / 4) + ENNReal.ofReal (Real.exp (-1)) ≤
          ENNReal.ofReal (3 / 4) := by
        have hexp : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
        calc ENNReal.ofReal (1 / 4) + ENNReal.ofReal (Real.exp (-1))
            ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 2) := by gcongr
          _ = ENNReal.ofReal (3 / 4) := by
              rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      calc ∫⁻ ω, w (k + 1) ω ∂P
          ≤ ∫⁻ ω, ({ω | shiftPath (iterExit ι₀ r H k ω) ω ∈ Bθ}.indicator (w k) ω +
              ENNReal.ofReal (Real.exp (-1)) * w k ω) ∂P := lintegral_mono hpt
        _ = (∫⁻ ω in {ω | shiftPath (iterExit ι₀ r H k ω) ω ∈ Bθ}, w k ω ∂P) +
              ENNReal.ofReal (Real.exp (-1)) * ∫⁻ ω, w k ω ∂P := by
            rw [lintegral_add_left (hw_borel.indicator hBθ_shift), lintegral_indicator hBθ_shift,
              lintegral_const_mul _ hw_borel]
        _ ≤ ENNReal.ofReal (1 / 4) * ∫⁻ ω, w k ω ∂P +
              ENNReal.ofReal (Real.exp (-1)) * ∫⁻ ω, w k ω ∂P := by gcongr
        _ = (ENNReal.ofReal (1 / 4) + ENNReal.ofReal (Real.exp (-1))) * ∫⁻ ω, w k ω ∂P :=
            (add_mul _ _ _).symm
        _ ≤ ENNReal.ofReal (3 / 4) * ∫⁻ ω, w k ω ∂P := by gcongr
    have hw_pow : ∀ k, ∫⁻ ω, w k ω ∂P ≤ (ENNReal.ofReal (3 / 4)) ^ k := fun k ↦ by
      induction k with
      | zero =>
        refine (lintegral_mono (g := fun _ ↦ (1 : ℝ≥0∞)) fun ω ↦ ?_).trans (by simp)
        dsimp only [w]; by_cases h : iterExit ι₀ r H 0 ω ≤ H'
        · rw [Set.indicator_of_mem h]; simp [iterExit]
        · rw [Set.indicator_of_notMem h]; exact zero_le_one
      | succ k ih =>
        calc ∫⁻ ω, w (k + 1) ω ∂P ≤ ENNReal.ofReal (3 / 4) * ∫⁻ ω, w k ω ∂P := hw_step k
          _ ≤ ENNReal.ofReal (3 / 4) * (ENNReal.ofReal (3 / 4)) ^ k := by gcongr
          _ = (ENNReal.ofReal (3 / 4)) ^ (k + 1) := by rw [pow_succ']
    have hlow : ENNReal.ofReal (Real.exp (-(H' : ℝ) / (θ : ℝ))) *
        P {ω | iterExit ι₀ r H M ω ≤ H'} ≤ ∫⁻ ω, w M ω ∂P := by
      have hA_m : MeasurableSet {ω | iterExit ι₀ r H M ω ≤ H'} :=
        pathFilt_le_borel (H' + 1) _ (isStoppingTime_iterExit hι₀ hr H M H' (H' + 1) (lt_add_one _))
      rw [← setLIntegral_const]
      exact (setLIntegral_mono' hA_m fun ω hω ↦ by
        dsimp only [w]; rw [Set.indicator_of_mem hω]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right (neg_le_neg (NNReal.coe_le_coe.mpr hω)) hθ_coe_pos.le))).trans
        (setLIntegral_le_lintegral _ _)
    have hinv : ENNReal.ofReal (Real.exp ((H' : ℝ) / (θ : ℝ))) *
        ENNReal.ofReal (Real.exp (-(H' : ℝ) / (θ : ℝ))) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
        show (H' : ℝ) / (θ : ℝ) + -(H' : ℝ) / (θ : ℝ) =
          0 by ring, Real.exp_zero, ENNReal.ofReal_one]
    calc P {ω | iterExit ι₀ r H M ω ≤ H'}
        = ENNReal.ofReal (Real.exp ((H' : ℝ) / (θ : ℝ))) *
            (ENNReal.ofReal (Real.exp (-(H' : ℝ) / (θ : ℝ))) *
              P {ω | iterExit ι₀ r H M ω ≤ H'}) := by rw [← mul_assoc, hinv, one_mul]
      _ ≤ ENNReal.ofReal (Real.exp ((H' : ℝ) / (θ : ℝ))) * (ENNReal.ofReal (3 / 4)) ^ M := by
          gcongr; exact hlow.trans (hw_pow M)
  · intro k _
    let A : Set (SkorokhodSpace K₀) := {ω | iterExit ι₀ r H k ω ≤ H'}
    let Bδ : Set (SkorokhodSpace K₀) := {η | ∃ s ≤ 2 * δ, r < dist (ι₀ (η s)) (ι₀ (η 0))}
    have h2δ_lt_H : 2 * δ < H := NNReal.coe_lt_coe.mp (by
      simp only [H]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) N])
    have hsub : {ω | iterExit ι₀ r H k ω ≤ H' ∧
        (iterExit ι₀ r H (k + 1) ω : ℝ) - (iterExit ι₀ r H k ω : ℝ) ≤ (δ : ℝ)} ⊆
        A ∩ {ω | shiftPath (iterExit ι₀ r H k ω) ω ∈ Bδ} := by
      rintro ω ⟨hk_le, hgap⟩; refine ⟨hk_le, hexit_sub hδ_pos h2δ_lt_H _ ?_⟩
      have hlt_H : iterExit ι₀ r H (k + 1) ω < H := NNReal.coe_lt_coe.mp (by
        have h1 : (iterExit ι₀ r H k ω : ℝ) ≤ (H' : ℝ) := NNReal.coe_le_coe.mpr hk_le
        simp only [H', H] at h1 ⊢; push_cast at h1 ⊢; linarith)
      have hEq := hsum_of_lt k ω hlt_H
      rw [hEq, NNReal.coe_add] at hgap; exact NNReal.coe_le_coe.mp (by linarith)
    have hσk := isStoppingTime_iterExit hι₀ hr H k
    have hA_m : MeasurableSet A := pathFilt_le_borel (H' + 1) _ (hσk H' (H' + 1) (lt_add_one _))
    calc P {ω | iterExit ι₀ r H k ω ≤ H' ∧
          (iterExit ι₀ r H (k + 1) ω : ℝ) - (iterExit ι₀ r H k ω : ℝ) ≤ (δ : ℝ)}
        ≤ P (A ∩ {ω | shiftPath (iterExit ι₀ r H k ω) ω ∈ Bδ}) := measure_mono hsub
      _ = ∫⁻ ω in A, compactFellerPathLaw S₀ hpos₀ hcons₀ (ω (iterExit ι₀ r H k ω)) Bδ ∂P :=
          strongMarkov_compactFellerPathLaw S₀ hpos₀ hcons₀ x (iterExit ι₀ r H k) A Bδ hσk
            (hA_stop k) (measurableSet_exists_dist_gt hι₀ r (2 * δ))
      _ ≤ ∫⁻ _ in A, ENNReal.ofReal γ ∂P :=
          setLIntegral_mono' hA_m fun ω _ ↦ hαδ (ω (iterExit ι₀ r H k ω))
      _ = ENNReal.ofReal γ * P A := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal γ * 1 := by gcongr; exact prob_le_one
      _ = ENNReal.ofReal γ := mul_one _

private lemma exists_horizon_stepModulus_of_iterExit_good
    {K₀ : Type u₁} [TopologicalSpace K₀] {Z : Type u₃} [MetricSpace Z]
    {ι₀ : K₀ → Z} (hι₀ : Continuous ι₀) {r : ℝ} (hr : 0 ≤ r) (N M : ℕ) {δ : ℝ≥0} (hδ : 0 < δ)
    (ω : SkorokhodSpace K₀)
    (hM : (N : ℝ≥0) + 1 / 2 < iterExit ι₀ r ((N : ℝ≥0) + 1) M ω)
    (hgap : ∀ k < M, iterExit ι₀ r ((N : ℝ≥0) + 1) k ω ≤ (N : ℝ≥0) + 1 / 2 →
      (δ : ℝ) < (iterExit ι₀ r ((N : ℝ≥0) + 1) (k + 1) ω : ℝ) -
        (iterExit ι₀ r ((N : ℝ≥0) + 1) k ω : ℝ)) :
    ∃ T ∈ Set.Icc (N : ℝ≥0) ((N : ℝ≥0) + 1),
      SkorokhodSpace.skorokhodStepModulusAt (SkorokhodSpace.map ι₀ hι₀ ω) T (δ : ℝ) ≤ 2 * r := by
  classical
  let H' : ℝ≥0 := (N : ℝ≥0) + 1 / 2; let H : ℝ≥0 := (N : ℝ≥0) + 1
  let σ : ℕ → ℝ≥0 := fun k ↦ iterExit ι₀ r H k ω
  have hex : ∃ m : ℕ, H' < σ m := ⟨M, hM⟩
  let m₀ : ℕ := Nat.find hex
  have hm₀_gt : H' < σ m₀ := Nat.find_spec hex
  have hm₀_le : m₀ ≤ M := Nat.find_min' hex hM
  have hm₀_pos : 0 < m₀ := by
    by_contra h0; have hm0 : m₀ = 0 := Nat.eq_zero_of_not_pos h0; simp [σ, hm0, iterExit] at hm₀_gt
  let m : ℕ := m₀ - 1; have hm_eq : m + 1 = m₀ := Nat.sub_add_cancel hm₀_pos
  refine ⟨σ (m + 1), ⟨hm_eq ▸ le_trans (le_add_of_nonneg_right (by positivity)) hm₀_gt.le,
    hm_eq ▸ iterExit_le_H ι₀ r H m₀ ω⟩, ?_⟩
  let s : Fin (m + 2) → ℝ≥0 := fun j ↦ σ j.1
  have hs_gap : ∀ j : Fin (m + 1), (δ : ℝ) < (s j.succ : ℝ) - (s j.castSucc : ℝ) := fun j ↦
    hgap j.1 (lt_of_lt_of_le (by omega) hm₀_le) (not_lt.mp (Nat.find_min hex (by omega)))
  have hs_mono : StrictMono s := Fin.strictMono_iff_lt_succ.mpr fun j ↦
    NNReal.coe_lt_coe.mp (by linarith [hs_gap j, NNReal.coe_pos.mpr hδ])
  refine SkorokhodSpace.skorokhodStepModulusAt_le_of_partition (by positivity)
    (s := s) (by simp [s, σ, iterExit]) (by simp [s]) hs_mono hs_gap fun j u v hu1 hu2 hv1 hv2 ↦ ?_
  simpa [SkorokhodSpace.map_apply] using iterExit_osc_le j.1 ω hu1 hu2 hv1 hv2

/-- **Iterated-exit step-modulus tail bound for compact Feller processes**: given uniform maximal
`r`-displacement bounds `1 / 4` over `[0, 2 * θ]` and `γ` over `[0, 2 * δ]` with
`0 < θ, δ < 1 / 4`, the probability that the pushed-forward càdlàg path fails to admit a
horizon `T ∈ [N, N + 1]` with `δ`-step modulus at most `2 * r` is at most
`exp((N + 1 / 2) / θ) * (3 / 4) ^ M + M * γ` for every `M : ℕ`. -/
theorem compactFellerPathLaw_not_exists_stepModulus_le
    {K₀ : Type u₁} [MetricSpace K₀] [CompactSpace K₀] [MeasurableSpace K₀] [BorelSpace K₀]
    {Z : Type u₃} [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
    {ι₀ : K₀ → Z} (hι₀ : Continuous ι₀)
    (S₀ : TauCeti.Semigroups.ContractionSemigroup C(K₀, ℝ))
    (hpos₀ : ∀ (t : ℝ≥0) (g : C(K₀, ℝ)), (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ S₀ t g x)
    (hcons₀ : ∀ t : ℝ≥0, S₀ t 1 = 1) {r : ℝ} (hr : 0 < r) (N M : ℕ)
    {θ : ℝ≥0} (hθ_pos : 0 < θ) (hθ_small : (θ : ℝ) < 1 / 4)
    (hαθ : ∀ x : K₀, compactFellerPathLaw S₀ hpos₀ hcons₀ x
      {ω | ∃ s ≤ 2 * θ, r < dist (ι₀ (ω s)) (ι₀ (ω 0))} ≤ ENNReal.ofReal (1 / 4))
    {δ : ℝ≥0} (hδ_pos : 0 < δ) (hδ_small : (δ : ℝ) < 1 / 4) {γ : ℝ}
    (hαδ : ∀ x : K₀, compactFellerPathLaw S₀ hpos₀ hcons₀ x
      {ω | ∃ s ≤ 2 * δ, r < dist (ι₀ (ω s)) (ι₀ (ω 0))} ≤ ENNReal.ofReal γ)
    (x : K₀) :
    compactFellerPathLaw S₀ hpos₀ hcons₀ x
      {ω : SkorokhodSpace K₀ | ¬ ∃ T ∈ Set.Icc (N : ℝ≥0) ((N : ℝ≥0) + 1),
        SkorokhodSpace.skorokhodStepModulusAt (SkorokhodSpace.map ι₀ hι₀ ω) T (δ : ℝ) ≤ 2 * r} ≤
      ENNReal.ofReal (Real.exp (((N : ℝ) + 1 / 2) / (θ : ℝ))) * (ENNReal.ofReal (3 / 4)) ^ M +
        (M : ℝ≥0∞) * ENNReal.ofReal γ := by
  let H' : ℝ≥0 := (N : ℝ≥0) + 1 / 2; let H : ℝ≥0 := (N : ℝ≥0) + 1
  let P := compactFellerPathLaw S₀ hpos₀ hcons₀ x
  obtain ⟨hbadM, hbadGap⟩ := iterExit_badEvents_le hι₀ S₀ hpos₀ hcons₀ hr N
    hθ_pos hθ_small hαθ hδ_pos hδ_small hαδ x M
  have hsub : {ω : SkorokhodSpace K₀ | ¬ ∃ T ∈ Set.Icc (N : ℝ≥0) ((N : ℝ≥0) + 1),
        SkorokhodSpace.skorokhodStepModulusAt (SkorokhodSpace.map ι₀ hι₀ ω) T (δ : ℝ) ≤ 2 * r} ⊆
      {ω | iterExit ι₀ r H M ω ≤ H'} ∪
        ⋃ j ∈ Finset.range M, {ω | iterExit ι₀ r H j ω ≤ H' ∧
          (iterExit ι₀ r H (j + 1) ω : ℝ) - (iterExit ι₀ r H j ω : ℝ) ≤ (δ : ℝ)} := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq,
      not_or, not_exists, not_and, not_le] at hnot
    exact hω (exists_horizon_stepModulus_of_iterExit_good hι₀ hr.le N M hδ_pos ω hnot.1 hnot.2)
  have hgap_sum : ∑ j ∈ Finset.range M,
      P {ω | iterExit ι₀ r H j ω ≤ H' ∧
        (iterExit ι₀ r H (j + 1) ω : ℝ) - (iterExit ι₀ r H j ω : ℝ) ≤ (δ : ℝ)} ≤
      (M : ℝ≥0∞) * ENNReal.ofReal γ := by
    calc ∑ j ∈ Finset.range M,
          P {ω | iterExit ι₀ r H j ω ≤ H' ∧
            (iterExit ι₀ r H (j + 1) ω : ℝ) - (iterExit ι₀ r H j ω : ℝ) ≤ (δ : ℝ)}
        ≤ ∑ _j ∈ Finset.range M, ENNReal.ofReal γ :=
          Finset.sum_le_sum fun j hj ↦ hbadGap j (Finset.mem_range.mp hj)
      _ = (M : ℝ≥0∞) * ENNReal.ofReal γ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc P {ω | ¬ ∃ T ∈ Set.Icc (N : ℝ≥0) ((N : ℝ≥0) + 1),
        SkorokhodSpace.skorokhodStepModulusAt (SkorokhodSpace.map ι₀ hι₀ ω) T (δ : ℝ) ≤ 2 * r}
      ≤ P {ω | iterExit ι₀ r H M ω ≤ H'} +
          P (⋃ j ∈ Finset.range M, {ω | iterExit ι₀ r H j ω ≤ H' ∧
            (iterExit ι₀ r H (j + 1) ω : ℝ) - (iterExit ι₀ r H j ω : ℝ) ≤ (δ : ℝ)}) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (Real.exp (((N : ℝ) + 1 / 2) / (θ : ℝ))) * (ENNReal.ofReal (3 / 4)) ^ M +
          (M : ℝ≥0∞) * ENNReal.ofReal γ := by
        gcongr
        · simpa [H', H, P] using hbadM
        · exact (measure_biUnion_finset_le _ _).trans hgap_sum

end EtemadiAndStopping

end PaperLib.ProbabilityTheory
