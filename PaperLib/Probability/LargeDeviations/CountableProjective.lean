module

public import PaperLib.Probability.LargeDeviations.SequentialSpeed
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import TauCeti.Probability.LargeDeviations.Contraction

import PaperLib.Probability.LargeDeviations.InverseContraction
import Mathlib.Topology.Order
import TauCeti.Data.EReal.Operations

/-!
# Contraction Without Domain Borelness, Directed Increasing-Topology LDP, and Ball Criteria

Extends `TauCeti.Probability.LargeDeviations.Contraction`, `SequentialSpeed`, and
`InverseContraction` with contraction without domain `[OpensMeasurableSpace X]`, directed and
countable increasing-topology Dawson–Gärtner theorems for
`⨅ i, τ i = generateFrom (⋃ i, {s | IsOpen[τ i] s})`, compact-metric ball characterizations of
`HasLDP`, and asymptotic speed-rescaling invariance (`ε₂ / ε₁ → r > 0`).
-/

public section

open Filter MeasureTheory Set TopologicalSpace Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Contraction Principle Without Domain OpensMeasurableSpace -/

section Contraction

variable {ι X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X]
  [MeasurableSpace Y] [OpensMeasurableSpace Y] [T2Space Y] {l : Filter ι} {ε : ι → ℝ≥0}
  {μ : ι → Measure X} {I : X → ℝ≥0∞} {f : X → Y}

/-- Contraction principle for continuous measurable maps without `[OpensMeasurableSpace X]`. -/
theorem hasLDP_map_of_continuous_of_measurable (h : HasLDP l ε μ I) (hI : IsGoodRateFunction I)
    (hf_cont : Continuous f) (hf_meas : Measurable f) :
    HasLDP l ε (fun i ↦ (μ i).map f) (contractedRate f I) := by
  refine ⟨(hI.contractedRate hf_cont).lowerSemicontinuous, fun G hG ↦ ?_, fun F hF ↦ ?_⟩
  · simp only [Measure.map_apply hf_meas hG.measurableSet, iInf_contractedRate]
    exact h.lower_bound _ (hG.preimage hf_cont)
  · simp only [Measure.map_apply hf_meas hF.measurableSet, iInf_contractedRate]
    exact h.upper_bound _ (hF.preimage hf_cont)

/-- Bundled form returning goodness of `contractedRate f I` and pushforward `HasLDP`. -/
theorem hasLDP_map_of_continuous_of_measurable_and_good (h : HasLDP l ε μ I)
    (hI : IsGoodRateFunction I) (hf_cont : Continuous f) (hf_meas : Measurable f) :
    IsGoodRateFunction (contractedRate f I) ∧
      HasLDP l ε (fun i ↦ (μ i).map f) (contractedRate f I) :=
  ⟨hI.contractedRate hf_cont, hasLDP_map_of_continuous_of_measurable h hI hf_cont hf_meas⟩

end Contraction

/-! ### 2. Directed and Countable Increasing-Topology Dawson–Gärtner Theorem -/

private lemma exists_le_finset {ι β : Type*} [Nonempty ι] [Preorder ι]
    [IsDirected ι (· ≤ ·)] (s : Finset β) (f : β → ι) : ∃ j : ι, ∀ x ∈ s, f x ≤ j := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨Classical.arbitrary ι, by simp⟩
  | @insert a t _ ih =>
    obtain ⟨j₀, hj₀⟩ := ih; obtain ⟨j, hj1, hj2⟩ := directed_of (· ≤ ·) (f a) j₀
    exact ⟨j, fun x hx ↦ (Finset.mem_insert.1 hx).elim (· ▸ hj1) fun h ↦ (hj₀ x h).trans hj2⟩

private lemma liminf_mul_log_mono_set {ι X : Type*} [MeasurableSpace X] {l : Filter ι}
    {ε : ι → ℝ≥0} {μ : ι → Measure X} {A B : Set X} (hAB : A ⊆ B) :
    liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i A)) l ≤
      liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i B)) l :=
  liminf_le_liminf <| Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
    (ENNReal.log_monotone (measure_mono hAB)) (EReal.coe_nonneg.2 (ε i).2)

private lemma limsup_mul_log_mono_set {ι X : Type*} [MeasurableSpace X] {l : Filter ι}
    {ε : ι → ℝ≥0} {μ : ι → Measure X} {A B : Set X} (hAB : A ⊆ B) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i A)) l ≤
      limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i B)) l :=
  limsup_le_limsup <| Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
    (ENNReal.log_monotone (measure_mono hAB)) (EReal.coe_nonneg.2 (ε i).2)

private lemma neg_coe_biInf_le_iff {X : Type*} {I : X → ℝ≥0∞} {S : Set X} {a : EReal} :
    -((⨅ x ∈ S, I x : ℝ≥0∞) : EReal) ≤ a ↔ ∀ x ∈ S, -(I x : EReal) ≤ a := by
  rw [EReal.neg_le, EReal.coe_ennreal_iInf]
  simp_rw [EReal.coe_ennreal_iInf, le_iInf_iff, EReal.neg_le]

private lemma ofReal_neg_lt_of_neg_lt {r : ℝ} (hr0 : 0 ≤ -r) {b : ℝ≥0∞}
    (h : -(b : EReal) < (r : EReal)) : ENNReal.ofReal (-r) < b := by
  rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hr0,
    EReal.coe_neg]; simpa using EReal.neg_lt_neg_iff.2 h

private lemma t2Space_of_le {X : Type*} {t₁ t₂ : TopologicalSpace X} (hle : t₁ ≤ t₂)
    (ht2 : @T2Space X t₂) : @T2Space X t₁ :=
  @T2Space.mk X t₁ fun x y hne ↦
    let ⟨u, v, hu, hv, hxu, hyv, huv⟩ := @t2_separation X t₂ ht2 x y hne
    ⟨u, v, hle u hu, hle v hv, hxu, hyv, huv⟩

private lemma lowerSemicontinuous_of_le {X : Type*} {t₁ t₂ : TopologicalSpace X}
    (hle : t₁ ≤ t₂) {I : X → ℝ≥0∞} (hI : @LowerSemicontinuous X ℝ≥0∞ t₂ _ I) :
    @LowerSemicontinuous X ℝ≥0∞ t₁ _ I := by
  let _ := t₁
  exact lowerSemicontinuous_iff_isOpen_preimage.2 fun α ↦
    hle _ (by let _ := t₂; exact hI.isOpen_preimage α)

private lemma isOpen_compl_diff_of_le {X : Type*} {t₁ t₂ : TopologicalSpace X}
    (hle : t₁ ≤ t₂) (ht2 : @T2Space X t₂) {K V : Set X} (hK : @IsCompact X t₁ K)
    (hV : IsOpen[t₁] V) : IsOpen[t₂] (K \ V)ᶜ := by
  have hK2 : @IsCompact X t₂ (K \ V) := by
    let _ := t₂; refine isCompact_of_finite_subcover fun {ι'} U hUo hSU ↦ ?_
    let _ := t₁; exact (hK.diff hV).elim_finite_subcover U (fun i ↦ hle _ (hUo i)) hSU
  let _ := t₂; exact hK2.isClosed.isOpen_compl

/-- The supremum topology `⨅ i, τ i` of a nonempty family of Hausdorff topologies is
Hausdorff. -/
theorem t2Space_iInf_of_t2Space {ι X : Type*} [Nonempty ι] (τ : ι → TopologicalSpace X)
    (ht2 : ∀ i, @T2Space X (τ i)) : @T2Space X (⨅ i, τ i) :=
  let i₀ := Classical.arbitrary ι; t2Space_of_le (iInf_le τ i₀) (ht2 i₀)

/-- Open sets in `⨅ i, τ i` for an antitone directed family are unions of `τ i`-open
neighborhoods. -/
theorem isOpen_iInf_iff_exists {ι X : Type*} [Nonempty ι] [Preorder ι]
    [IsDirected ι (· ≤ ·)] (τ : ι → TopologicalSpace X) (hmono : Antitone τ) (U : Set X) :
    IsOpen[⨅ i, τ i] U ↔ ∀ x ∈ U, ∃ i, ∃ V, IsOpen[τ i] V ∧ x ∈ V ∧ V ⊆ U := by
  constructor
  · intro hU; rw [← generateFrom_iUnion_isOpen τ] at hU
    change TopologicalSpace.GenerateOpen (⋃ i, {s | IsOpen[τ i] s}) U at hU
    induction hU with
    | basic s hs =>
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hs; exact fun x hx ↦ ⟨i, s, hi, hx, Subset.rfl⟩
    | univ =>
      intro x _; obtain ⟨i₀⟩ := ‹Nonempty ι›
      exact ⟨i₀, Set.univ, @isOpen_univ _ (τ i₀), mem_univ x, Subset.rfl⟩
    | inter s t _ _ ihs iht =>
      intro x ⟨hxs, hxt⟩; obtain ⟨i₁, V₁, hV₁, hx₁, hsub₁⟩ := ihs x hxs
      obtain ⟨i₂, V₂, hV₂, hx₂, hsub₂⟩ := iht x hxt
      obtain ⟨k, hik₁, hik₂⟩ := directed_of (· ≤ ·) i₁ i₂
      exact ⟨k, V₁ ∩ V₂, @IsOpen.inter _ (τ k) _ _ (hmono hik₁ _ hV₁) (hmono hik₂ _ hV₂),
        ⟨hx₁, hx₂⟩, Set.inter_subset_inter hsub₁ hsub₂⟩
    | sUnion S _ ih =>
      intro x ⟨U', hU'S, hxU'⟩; obtain ⟨i, V, hV, hxV, hsub⟩ := ih U' hU'S x hxU'
      exact ⟨i, V, hV, hxV, hsub.trans (Set.subset_sUnion_of_mem hU'S)⟩
  · intro h; choose i V hV hxV hsub using h
    have hEq : U = ⋃ x : U, V x.1 x.2 := by
      ext y; simp only [mem_iUnion, Subtype.exists]
      exact ⟨fun hy ↦ ⟨y, hy, hxV y hy⟩, fun ⟨x, hx, hyV⟩ ↦ hsub x hx hyV⟩
    rw [hEq]; let _ := ⨅ j, τ j; exact isOpen_iUnion fun x ↦ iInf_le τ (i x.1 x.2) _ (hV x.1 x.2)

/-- Goodness of a common rate function in every `τ i` passes to `⨅ i, τ i` for antitone
directed Hausdorff families. -/
theorem isGoodRateFunction_iInf_of_directed {ι X : Type*} [Nonempty ι] [Preorder ι]
    [IsDirected ι (· ≤ ·)] (τ : ι → TopologicalSpace X) (hmono : Antitone τ)
    (ht2 : ∀ i, @T2Space X (τ i)) {I : X → ℝ≥0∞}
    (hgood : ∀ i, @IsGoodRateFunction X (τ i) I) : @IsGoodRateFunction X (⨅ i, τ i) I := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  let _ := ⨅ i, τ i
  refine ⟨lowerSemicontinuous_of_le (iInf_le τ i₀)
    (@IsGoodRateFunction.lowerSemicontinuous X (τ i₀) I (hgood i₀)), fun α hα ↦ ?_⟩
  set K : Set X := {x | I x ≤ α}
  refine isCompact_of_finite_subcover fun {ι'} U hUo hKU ↦ ?_
  choose a ha using fun x : K ↦ mem_iUnion.1 (hKU x.2)
  choose j V hV hxV hVsub using fun x : K ↦
    (isOpen_iInf_iff_exists τ hmono (U (a x))).1 (hUo (a x)) x.1 (ha x)
  have hW_open : ∀ x : K, IsOpen[τ i₀] (K \ V x)ᶜ := fun x ↦ by
    obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i₀ (j x)
    exact isOpen_compl_diff_of_le (hmono hik) (ht2 i₀)
      (@IsGoodRateFunction.isCompact_sublevel X (τ k) I (hgood k) α hα) (hmono hjk _ (hV x))
  have ⟨s, hs⟩ : ∃ s : Finset K, K ⊆ ⋃ x ∈ s, (K \ V x)ᶜ := by
    let _ := τ i₀
    exact (@IsGoodRateFunction.isCompact_sublevel X (τ i₀) I (hgood i₀) α hα).elim_finite_subcover
      _ hW_open fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, fun hmem ↦ hmem.2 (hxV ⟨y, hy⟩)⟩
  refine ⟨s.image a, fun y hy ↦ ?_⟩
  obtain ⟨x, hx_s, hyW⟩ := mem_iUnion₂.1 (hs hy)
  exact mem_iUnion₂.2 ⟨a x, Finset.mem_image_of_mem a hx_s,
    hVsub x (Classical.byContradiction fun hy_not ↦ hyW ⟨hy, hy_not⟩)⟩

/-- `TopologicalSpace.generateFrom` variant of `isGoodRateFunction_iInf_of_directed`. -/
theorem isGoodRateFunction_generateFrom_iUnion_of_directed {ι X : Type*} [Nonempty ι] [Preorder ι]
    [IsDirected ι (· ≤ ·)] (τ : ι → TopologicalSpace X) (hmono : Antitone τ)
    (ht2 : ∀ i, @T2Space X (τ i)) {I : X → ℝ≥0∞} (hgood : ∀ i, @IsGoodRateFunction X (τ i) I) :
    @IsGoodRateFunction X (TopologicalSpace.generateFrom (⋃ i, {s | IsOpen[τ i] s})) I :=
  (generateFrom_iUnion_isOpen τ).symm ▸ isGoodRateFunction_iInf_of_directed τ hmono ht2 hgood

/-- Countable (`ℕ`-indexed) specialization of `isGoodRateFunction_iInf_of_directed`. -/
theorem isGoodRateFunction_iInf_nat_of_antitone {X : Type*} (τ : ℕ → TopologicalSpace X)
    (hmono : Antitone τ) (ht2 : @T2Space X (τ 0)) {I : X → ℝ≥0∞}
    (hgood : ∀ n, @IsGoodRateFunction X (τ n) I) : @IsGoodRateFunction X (⨅ n, τ n) I :=
  isGoodRateFunction_iInf_of_directed τ hmono
    (fun n ↦ t2Space_of_le (hmono (Nat.zero_le n)) ht2) hgood

/-- **Directed increasing-topology Dawson–Gärtner theorem.** If `μ` satisfies `HasLDP l ε μ I` in
every Hausdorff topology `τ i` of an antitone directed family with common good rate `I`, then
`μ` satisfies `HasLDP l ε μ I` in `⨅ i, τ i`. -/
theorem hasLDP_iInf_of_directed {ι κ X : Type*} [Nonempty ι] [Preorder ι]
    [IsDirected ι (· ≤ ·)] [MeasurableSpace X] (τ : ι → TopologicalSpace X)
    (hmono : Antitone τ) (ht2 : ∀ i, @T2Space X (τ i)) {l : Filter κ}
    {ε : κ → ℝ≥0} {μ : κ → Measure X} {I : X → ℝ≥0∞}
    (hgood : ∀ i, @IsGoodRateFunction X (τ i) I)
    (hldp : ∀ i, @HasLDP κ X (τ i) _ l ε μ I) : @HasLDP κ X (⨅ i, τ i) _ l ε μ I := by
  let i₀ : ι := Classical.arbitrary ι
  have hgood_inf := isGoodRateFunction_iInf_of_directed τ hmono ht2 hgood
  let _ := ⨅ i, τ i
  refine ⟨hgood_inf.lowerSemicontinuous, fun G hG ↦ ?_, fun F hF ↦ ?_⟩
  · rw [neg_coe_biInf_le_iff]; intro x hxG
    obtain ⟨i, V, hV, hxV, hVG⟩ := (isOpen_iInf_iff_exists τ hmono G).1 hG x hxG
    exact (EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2
      (biInf_le I hxV))).trans ((@HasLDP.lower_bound κ X (τ i) _ l ε μ I (hldp i) V hV).trans
        (liminf_mul_log_mono_set hVG))
  · refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
    rcases lt_or_ge (-z) 0 with hzn | hz0
    · exact (limsup_mul_log_mono_set (Set.subset_univ F)).trans
        (((@HasLDP.upper_bound κ X (τ i₀) _ l ε μ I (hldp i₀) _ (@isClosed_univ X (τ i₀))).trans
          (by simp [EReal.coe_ennreal_nonneg])).trans (EReal.coe_pos.2 (neg_neg_iff_pos.1 hzn)).le)
    · set β : ℝ≥0∞ := ENNReal.ofReal (-z)
      have hβ : β < ⨅ x ∈ F, I x := ofReal_neg_lt_of_neg_lt hz0 hz
      choose i V hV hxV hVsub using fun x : {x | I x ≤ β} ↦
        (isOpen_iInf_iff_exists τ hmono Fᶜ).1 hF.isOpen_compl x.1 fun hxF ↦
          not_lt_of_ge ((biInf_le I hxF).trans x.2) hβ
      obtain ⟨s, hs⟩ := (hgood_inf.isCompact_sublevel β ENNReal.ofReal_ne_top).elim_finite_subcover
        V (fun x ↦ iInf_le τ (i x) _ (hV x)) fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, hxV ⟨y, hy⟩⟩
      obtain ⟨j, hj⟩ := exists_le_finset s i
      have hUc_closed : IsClosed[τ j] (⋃ x ∈ s, V x)ᶜ := by
        let _ := τ j; exact (isOpen_biUnion fun x hx ↦ hmono (hj x hx) _ (hV x)).isClosed_compl
      have hβ_le : β ≤ ⨅ y ∈ (⋃ x ∈ s, V x)ᶜ, I y := le_iInf₂ fun y hyUc ↦
        Classical.byContradiction fun hlt ↦ hyUc (hs (not_le.1 hlt).le)
      exact (limsup_mul_log_mono_set (show F ⊆ (⋃ x ∈ s, V x)ᶜ from fun y hyF hyU ↦
        let ⟨x, _, hyV⟩ := mem_iUnion₂.1 hyU; hVsub x hyV hyF)).trans
        ((@HasLDP.upper_bound κ X (τ j) _ l ε μ I (hldp j) _ hUc_closed).trans
          (EReal.neg_le_of_neg_le (EReal.coe_neg z ▸ EReal.coe_le_coe_ennreal_of_ofReal_le hβ_le)))

/-- `TopologicalSpace.generateFrom` variant of `hasLDP_iInf_of_directed`. -/
theorem hasLDP_generateFrom_iUnion_of_directed {ι κ X : Type*} [Nonempty ι] [Preorder ι]
    [IsDirected ι (· ≤ ·)] [MeasurableSpace X] (τ : ι → TopologicalSpace X)
    (hmono : Antitone τ) (ht2 : ∀ i, @T2Space X (τ i)) {l : Filter κ}
    {ε : κ → ℝ≥0} {μ : κ → Measure X} {I : X → ℝ≥0∞}
    (hgood : ∀ i, @IsGoodRateFunction X (τ i) I) (hldp : ∀ i, @HasLDP κ X (τ i) _ l ε μ I) :
    @HasLDP κ X (TopologicalSpace.generateFrom (⋃ i, {s | IsOpen[τ i] s})) _ l ε μ I :=
  (generateFrom_iUnion_isOpen τ).symm ▸ hasLDP_iInf_of_directed τ hmono ht2 hgood hldp

/-- **Countable increasing-topology Dawson–Gärtner theorem (`⨅ n, τ n`).** -/
theorem hasLDP_iInf_nat_of_antitone {κ X : Type*} [MeasurableSpace X]
    (τ : ℕ → TopologicalSpace X) (hmono : Antitone τ) (ht2 : @T2Space X (τ 0))
    {l : Filter κ} {ε : κ → ℝ≥0} {μ : κ → Measure X} {I : X → ℝ≥0∞}
    (hgood : ∀ n, @IsGoodRateFunction X (τ n) I) (hldp : ∀ n, @HasLDP κ X (τ n) _ l ε μ I) :
    @HasLDP κ X (⨅ n, τ n) _ l ε μ I :=
  hasLDP_iInf_of_directed τ hmono (fun n ↦ t2Space_of_le (hmono (Nat.zero_le n)) ht2) hgood hldp

/-- **Countable increasing-topology Dawson–Gärtner theorem (`generateFrom`).** -/
theorem hasLDP_generateFrom_iUnion_nat {κ X : Type*} [MeasurableSpace X]
    (τ : ℕ → TopologicalSpace X) (hmono : Antitone τ) (ht2 : @T2Space X (τ 0))
    {l : Filter κ} {ε : κ → ℝ≥0} {μ : κ → Measure X} {I : X → ℝ≥0∞}
    (hgood : ∀ n, @IsGoodRateFunction X (τ n) I) (hldp : ∀ n, @HasLDP κ X (τ n) _ l ε μ I) :
    @HasLDP κ X (TopologicalSpace.generateFrom (⋃ n, {s | IsOpen[τ n] s})) _ l ε μ I :=
  (generateFrom_iUnion_isOpen τ).symm ▸ hasLDP_iInf_nat_of_antitone τ hmono ht2 hgood hldp

/-! ### 3. Compact-Metric Ball Characterization -/

private lemma tendsto_nhdsGT_of_monotoneOn {f : ℝ → EReal}
    (hf : ∀ {a b : ℝ}, 0 < a → a ≤ b → f a ≤ f b) :
    Tendsto f (𝓝[>] 0) (𝓝 (⨅ (δ : ℝ) (_ : 0 < δ), f δ)) := by
  rw [tendsto_order]
  refine ⟨fun c hc ↦ mem_of_superset self_mem_nhdsWithin fun δ hδ ↦
    hc.trans_le (iInf_le_of_le δ (iInf_le_of_le hδ le_rfl)), fun c hc ↦ ?_⟩
  simp only [iInf_lt_iff, exists_prop] at hc; obtain ⟨δ₀, hδ₀, hc₀⟩ := hc
  exact mem_of_superset (Ioo_mem_nhdsGT hδ₀) fun δ hδ ↦ (hf hδ.1 hδ.2.le).trans_lt hc₀

private lemma iInf_le_of_tendsto_nhdsGT {f : ℝ → EReal} {a : EReal}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 a)) : (⨅ (δ : ℝ) (_ : 0 < δ), f δ) ≤ a :=
  isClosed_Ici.mem_of_tendsto hf <| mem_of_superset self_mem_nhdsWithin fun δ hδ ↦
    show (⨅ (r : ℝ) (_ : 0 < r), f r) ≤ f δ from iInf_le_of_le δ (iInf_le_of_le hδ le_rfl)

section PseudoMetricBall

variable {ι X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {l : Filter ι}
  {ε : ι → ℝ≥0} {μ : ι → Measure X} {I : X → ℝ≥0∞}

private lemma iInf_limsup_closedBall_le_of_forall (hI : LowerSemicontinuous I) (x : X)
    (hub : ∀ δ : ℝ, 0 < δ →
      limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.closedBall x δ))) l ≤
        -((⨅ y ∈ Metric.closedBall x δ, I y : ℝ≥0∞) : EReal)) :
    (⨅ (δ : ℝ) (_ : 0 < δ),
      limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.closedBall x δ))) l) ≤
      -(I x : EReal) := by
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
  rcases lt_or_ge (-z) 0 with hzn | hz0
  · exact iInf₂_le_of_le 1 zero_lt_one <| (hub 1 zero_lt_one).trans <|
      (EReal.neg_le_of_neg_le (by simp [EReal.coe_ennreal_nonneg] : -(0 : EReal) ≤ _)).trans
        (EReal.coe_pos.2 (neg_neg_iff_pos.1 hzn)).le
  · obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1
      ((hI.isOpen_preimage (ENNReal.ofReal (-z))).mem_nhds (ofReal_neg_lt_of_neg_lt hz0 hz))
    refine iInf₂_le_of_le (r / 2) (half_pos hr_pos) <| (hub (r / 2) (half_pos hr_pos)).trans <|
      EReal.neg_le_of_neg_le <| EReal.coe_neg z ▸ EReal.coe_le_coe_ennreal_of_ofReal_le <|
        le_iInf₂ fun y hy ↦ (((Metric.closedBall_subset_ball (by linarith)).trans hr_sub) hy).le

/-- Pointwise open-ball lower bound from `HasLDP`. -/
theorem lower_bound_ball_of_hasLDP (h : HasLDP l ε μ I) (x : X) {δ : ℝ} (hδ : 0 < δ) :
    -(I x : EReal) ≤
      liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.ball x δ))) l :=
  (EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2
    (biInf_le I (Metric.mem_ball_self hδ)))).trans (h.lower_bound _ Metric.isOpen_ball)

/-- Closed-ball upper bound from `HasLDP` at every radius `δ`. -/
theorem upper_bound_closedBall_of_hasLDP (h : HasLDP l ε μ I) (x : X) (δ : ℝ) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.closedBall x δ))) l ≤
      -((⨅ y ∈ Metric.closedBall x δ, I y : ℝ≥0∞) : EReal) :=
  h.upper_bound _ Metric.isClosed_closedBall

/-- Infimal closed-ball upper bound from `HasLDP`. -/
theorem iInf_limsup_closedBall_le_of_hasLDP (h : HasLDP l ε μ I) (x : X) :
    (⨅ (δ : ℝ) (_ : 0 < δ),
      limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.closedBall x δ))) l) ≤
      -(I x : EReal) :=
  iInf_limsup_closedBall_le_of_forall h.lowerSemicontinuous x fun δ _ ↦
    upper_bound_closedBall_of_hasLDP h x δ

/-- Infimal open-ball upper bound from `HasLDP`. -/
theorem iInf_limsup_ball_le_of_hasLDP (h : HasLDP l ε μ I) (x : X) :
    (⨅ (δ : ℝ) (_ : 0 < δ),
      limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.ball x δ))) l) ≤
      -(I x : EReal) :=
  (iInf₂_mono fun _ _ ↦ limsup_mul_log_mono_set Metric.ball_subset_closedBall).trans
    (iInf_limsup_closedBall_le_of_hasLDP h x)

/-- Limit as `δ → 0+` of the closed-ball log-limsup from `HasLDP`. -/
theorem tendsto_limsup_closedBall_of_hasLDP [l.NeBot] (h : HasLDP l ε μ I) (x : X) :
    Tendsto (fun δ : ℝ ↦
      limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.closedBall x δ))) l)
      (𝓝[>] 0) (𝓝 (-(I x : EReal))) := by
  have hEq : (⨅ (δ : ℝ) (_ : 0 < δ), limsup (fun i ↦
      ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.closedBall x δ))) l) = -(I x : EReal) :=
    le_antisymm (iInf_limsup_closedBall_le_of_hasLDP h x) (le_iInf₂ fun δ hδ ↦
      (lower_bound_ball_of_hasLDP h x hδ).trans
        ((liminf_le_limsup).trans (limsup_mul_log_mono_set Metric.ball_subset_closedBall)))
  exact hEq ▸ tendsto_nhdsGT_of_monotoneOn fun _ hab ↦
    limsup_mul_log_mono_set (Metric.closedBall_subset_closedBall hab)

/-- Limit as `δ → 0+` of the open-ball log-limsup from `HasLDP`. -/
theorem tendsto_limsup_ball_of_hasLDP [l.NeBot] (h : HasLDP l ε μ I) (x : X) :
    Tendsto (fun δ : ℝ ↦
      limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.ball x δ))) l)
      (𝓝[>] 0) (𝓝 (-(I x : EReal))) := by
  have hEq : (⨅ (δ : ℝ) (_ : 0 < δ), limsup (fun i ↦
      ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.ball x δ))) l) = -(I x : EReal) :=
    le_antisymm (iInf_limsup_ball_le_of_hasLDP h x) (le_iInf₂ fun δ hδ ↦
      (lower_bound_ball_of_hasLDP h x hδ).trans liminf_le_limsup)
  exact hEq ▸ tendsto_nhdsGT_of_monotoneOn fun _ hab ↦
    limsup_mul_log_mono_set (Metric.ball_subset_ball hab)

end PseudoMetricBall

/-- Compact-metric open-ball characterization of `HasLDP`. -/
theorem hasLDP_iff_ball_bounds {ι X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    (hε_pos : ∀ᶠ i in l, 0 < ε i) {μ : ι → Measure X} {I : X → ℝ≥0∞}
    (hI : LowerSemicontinuous I) :
    HasLDP l ε μ I ↔
      (∀ x : X, ∀ δ > 0, -(I x : EReal) ≤
        liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.ball x δ))) l) ∧
      (∀ x : X, (⨅ (δ : ℝ) (_ : 0 < δ), limsup (fun i ↦
        ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.ball x δ))) l) ≤ -(I x : EReal)) :=
  ⟨fun h ↦ ⟨fun x _ hδ ↦ lower_bound_ball_of_hasLDP h x hδ, iInf_limsup_ball_le_of_hasLDP h⟩,
    fun p ↦ hasLDP_iff_hasWeakLDP.2 (hasWeakLDP_of_ball_bounds hε hε_pos hI p.1 p.2)⟩

/-- Compact-metric closed-ball infimum characterization of `HasLDP`. -/
theorem hasLDP_iff_closedBall_bounds {ι X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    (hε_pos : ∀ᶠ i in l, 0 < ε i) {μ : ι → Measure X} {I : X → ℝ≥0∞}
    (hI : LowerSemicontinuous I) :
    HasLDP l ε μ I ↔
      (∀ x : X, ∀ δ > 0, -(I x : EReal) ≤
        liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.ball x δ))) l) ∧
      (∀ x : X, (⨅ (δ : ℝ) (_ : 0 < δ), limsup (fun i ↦
        ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.closedBall x δ))) l) ≤ -(I x : EReal)) :=
  ⟨fun h ↦ ⟨fun x _ hδ ↦ lower_bound_ball_of_hasLDP h x hδ, iInf_limsup_closedBall_le_of_hasLDP h⟩,
    fun p ↦ hasLDP_iff_hasWeakLDP.2 (hasWeakLDP_of_closedBall_bounds hε hε_pos hI p.1 p.2)⟩

/-- Compact-metric `∀ δ > 0` closed-ball characterization of `HasLDP`. -/
theorem hasLDP_iff_forall_closedBall_bounds {ι X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    (hε_pos : ∀ᶠ i in l, 0 < ε i) {μ : ι → Measure X} {I : X → ℝ≥0∞}
    (hI : LowerSemicontinuous I) :
    HasLDP l ε μ I ↔
      (∀ x : X, ∀ δ > 0, -(I x : EReal) ≤
        liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.ball x δ))) l) ∧
      (∀ x : X, ∀ δ > 0,
        limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.closedBall x δ))) l ≤
          -((⨅ y ∈ Metric.closedBall x δ, I y : ℝ≥0∞) : EReal)) :=
  ⟨fun h ↦ ⟨fun x _ hδ ↦ lower_bound_ball_of_hasLDP h x hδ,
    fun x δ _ ↦ upper_bound_closedBall_of_hasLDP h x δ⟩, fun p ↦
      (hasLDP_iff_closedBall_bounds hε hε_pos hI).2
        ⟨p.1, fun x ↦ iInf_limsup_closedBall_le_of_forall hI x (p.2 x)⟩⟩

/-- Compact-metric `δ ↓ 0` open-ball limit characterization of `HasLDP`. -/
theorem hasLDP_iff_tendsto_ball_bounds {ι X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    (hε_pos : ∀ᶠ i in l, 0 < ε i) {μ : ι → Measure X} {I : X → ℝ≥0∞}
    (hI : LowerSemicontinuous I) :
    HasLDP l ε μ I ↔
      (∀ x : X, ∀ δ > 0, -(I x : EReal) ≤
        liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.ball x δ))) l) ∧
      (∀ x : X, Tendsto (fun δ : ℝ ↦ limsup (fun i ↦
        ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.ball x δ))) l)
        (𝓝[>] 0) (𝓝 (-(I x : EReal)))) :=
  ⟨fun h ↦ ⟨fun x _ hδ ↦ lower_bound_ball_of_hasLDP h x hδ, tendsto_limsup_ball_of_hasLDP h⟩,
    fun ⟨hlow, hlim⟩ ↦ (hasLDP_iff_ball_bounds hε hε_pos hI).2
      ⟨hlow, fun x ↦ iInf_le_of_tendsto_nhdsGT (hlim x)⟩⟩

/-- Compact-metric `δ ↓ 0` closed-ball limit characterization of `HasLDP`. -/
theorem hasLDP_iff_tendsto_closedBall_bounds {ι X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    (hε_pos : ∀ᶠ i in l, 0 < ε i) {μ : ι → Measure X} {I : X → ℝ≥0∞}
    (hI : LowerSemicontinuous I) :
    HasLDP l ε μ I ↔
      (∀ x : X, ∀ δ > 0, -(I x : EReal) ≤
        liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.ball x δ))) l) ∧
      (∀ x : X, Tendsto (fun δ : ℝ ↦ limsup (fun i ↦
        ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.closedBall x δ))) l)
        (𝓝[>] 0) (𝓝 (-(I x : EReal)))) :=
  ⟨fun h ↦ ⟨fun x _ hδ ↦ lower_bound_ball_of_hasLDP h x hδ, tendsto_limsup_closedBall_of_hasLDP h⟩,
    fun ⟨hlow, hlim⟩ ↦ (hasLDP_iff_closedBall_bounds hε hε_pos hI).2
      ⟨hlow, fun x ↦ iInf_le_of_tendsto_nhdsGT (hlim x)⟩⟩

/-! ### 4. Asymptotic Speed-Rescaling Invariance -/

private lemma ennreal_mul_biInf {ι' : Type*} {s : Set ι'} {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hctop : c ≠ ∞) (f : ι' → ℝ≥0∞) : c * (⨅ x ∈ s, f x) = ⨅ x ∈ s, c * f x := by
  refine le_antisymm (le_iInf₂ fun x hx ↦ by gcongr; exact biInf_le f hx) ?_
  rw [mul_comm c, ← ENNReal.div_le_iff hc0 hctop]; refine le_iInf₂ fun x hx ↦ ?_
  rw [ENNReal.div_le_iff hc0 hctop, mul_comm _ c]; exact biInf_le (fun y ↦ c * f y) hx

private lemma neg_coe_ennreal_ofReal_mul {r : ℝ} (hr : 0 < r) (a : ℝ≥0∞) :
    -((ENNReal.ofReal r * a : ℝ≥0∞) : EReal) = (r : EReal) * -(a : EReal) := by
  rcases eq_top_or_lt_top a with rfl | ha
  · rw [ENNReal.mul_top (ENNReal.ofReal_pos.2 hr).ne', EReal.coe_ennreal_top, EReal.neg_top,
      EReal.coe_mul_bot_of_pos hr]
  · lift a to ℝ≥0 using ha.ne
    rw [ENNReal.ofReal_eq_coe_nnreal hr.le, ← ENNReal.coe_mul, EReal.coe_nnreal_eq_coe_real,
      EReal.coe_nnreal_eq_coe_real, NNReal.coe_mul, NNReal.coe_mk]; simp [EReal.coe_mul, mul_neg]

private lemma coe_mul_liminf_le {ι : Type*} {l : Filter ι} {q : ι → ℝ} {c : ℝ}
    (hc : 0 < c) (hq : Tendsto q l (𝓝 c)) (u : ι → EReal) :
    (c : EReal) * liminf u l ≤ liminf (fun i ↦ (q i : EReal) * u i) l := by
  rw [le_liminf_iff]; intro b hb
  obtain ⟨z, hbz, hzL⟩ := EReal.exists_between_coe_real hb
  have hzcL : ((z / c : ℝ) : EReal) < liminf u l := not_le.1 fun hle ↦ by
    have hmul := mul_le_mul_of_nonneg_left hle (EReal.coe_nonneg.2 hc.le)
    rw [← EReal.coe_mul, mul_div_cancel₀ _ hc.ne'] at hmul; exact not_lt_of_ge hmul hzL
  obtain ⟨r', hzr', hr'L⟩ := EReal.exists_between_coe_real hzcL
  have hzr'_real : z < c * r' :=
    ((div_lt_iff₀ hc).1 (EReal.coe_lt_coe_iff.1 hzr')).trans_eq (mul_comm _ _)
  filter_upwards [(tendsto_order.1 hq).1 0 hc, (tendsto_order.1 (hq.mul_const r')).1 z hzr'_real,
    eventually_lt_of_lt_liminf hr'L] with i hqi hqir' hur'
  exact hbz.trans ((show (z : EReal) < (q i : EReal) * (r' : EReal) by
    rw [← EReal.coe_mul, EReal.coe_lt_coe_iff]; exact hqir').trans_le
      (mul_le_mul_of_nonneg_left hur'.le (EReal.coe_nonneg.2 hqi.le)))

private lemma liminf_coe_mul {ι : Type*} {l : Filter ι} {q : ι → ℝ} {c : ℝ}
    (hc : 0 < c) (hq : Tendsto q l (𝓝 c)) (u : ι → EReal) :
    liminf (fun i ↦ (q i : EReal) * u i) l = (c : EReal) * liminf u l := by
  refine le_antisymm ?_ (coe_mul_liminf_le hc hq u)
  have hinv := coe_mul_liminf_le (inv_pos.2 hc) (hq.inv₀ hc.ne') (fun i ↦ (q i : EReal) * u i)
  have hcongr : (fun i ↦ (((q i)⁻¹ : ℝ) : EReal) * ((q i : EReal) * u i)) =ᶠ[l] u :=
    ((tendsto_order.1 hq).1 0 hc).mono fun i hi ↦ by
      dsimp only; rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hi.ne', EReal.coe_one, one_mul]
  rw [liminf_congr hcongr] at hinv
  have hmul := mul_le_mul_of_nonneg_left hinv (EReal.coe_nonneg.2 hc.le)
  rwa [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hc.ne', EReal.coe_one, one_mul] at hmul

private lemma limsup_coe_mul {ι : Type*} {l : Filter ι} {q : ι → ℝ} {c : ℝ}
    (hc : 0 < c) (hq : Tendsto q l (𝓝 c)) (u : ι → EReal) :
    limsup (fun i ↦ (q i : EReal) * u i) l = (c : EReal) * limsup u l := by
  have hneg := liminf_coe_mul hc hq (-u)
  rw [show (fun i ↦ (q i : EReal) * (-u) i) = -(fun i ↦ (q i : EReal) * u i) from
    funext fun i ↦ by simp [mul_neg], EReal.liminf_neg, EReal.liminf_neg, mul_neg] at hneg
  exact neg_injective hneg

private lemma lowerSemicontinuous_const_mul {X : Type*} [TopologicalSpace X] {I : X → ℝ≥0∞}
    (hI : LowerSemicontinuous I) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ∞) :
    LowerSemicontinuous (fun x ↦ c * I x) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]; intro α
  rw [show (fun x ↦ c * I x) ⁻¹' Ioi α = I ⁻¹' Ioi (α / c) from by
    ext x; simp only [mem_preimage, mem_Ioi, mul_comm c (I x),
      ENNReal.div_lt_iff (.inl hc0) (.inl hctop)]]
  exact hI.isOpen_preimage (α / c)

private lemma eventually_pos_of_limsup_empty_bot {ι X : Type*} [MeasurableSpace X]
    {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure X}
    (hbot : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i ∅)) l = ⊥) :
    ∀ᶠ i in l, 0 < ε i := by
  by_contra hnot
  have h0_le : (0 : EReal) ≤ limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i ∅)) l :=
    le_limsup_of_frequently_le <| ((not_eventually.1 hnot).mono fun _ hi ↦
      le_zero_iff.1 (not_lt.1 hi)).mono fun i hi ↦ by simp [hi]
  exact absurd (hbot ▸ h0_le) (by simp)

/-- Along any filter `l`, a weak LDP forces `ε` to be eventually strictly positive. -/
theorem eventually_pos_of_hasWeakLDP {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure X} {I : X → ℝ≥0∞}
    (hw : HasWeakLDP l ε μ I) : ∀ᶠ i in l, 0 < ε i := by
  have hle : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i ∅)) l ≤ ⊥ := by
    simpa using hw.upper_bound ∅ isCompact_empty
  exact eventually_pos_of_limsup_empty_bot (le_bot_iff.1 hle)

/-- Along any filter `l`, a full LDP forces `ε` to be eventually strictly positive. -/
theorem eventually_pos_of_hasLDP {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure X} {I : X → ℝ≥0∞}
    (h : HasLDP l ε μ I) : ∀ᶠ i in l, 0 < ε i := by
  have hle : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i ∅)) l ≤ ⊥ := by
    simpa using h.upper_bound ∅ isClosed_empty
  exact eventually_pos_of_limsup_empty_bot (le_bot_iff.1 hle)

/-- Positive finite scalar multiplication preserves goodness of a rate function. -/
theorem isGoodRateFunction_const_mul {X : Type*} [TopologicalSpace X] {I : X → ℝ≥0∞}
    (hI : IsGoodRateFunction I) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ∞) :
    IsGoodRateFunction (fun x ↦ c * I x) where
  lowerSemicontinuous := lowerSemicontinuous_const_mul hI.lowerSemicontinuous hc0 hctop
  isCompact_sublevel α hα := by
    rw [show {x | c * I x ≤ α} = {x | I x ≤ α / c} from by
      ext x; simp only [mem_ofPred_eq, mul_comm c (I x),
        ← ENNReal.le_div_iff_mul_le (.inl hc0) (.inl hctop)]]
    exact hI.isCompact_sublevel (α / c) (ENNReal.div_ne_top hα hc0)

private lemma speed_ratio_congr {ι X : Type*} [MeasurableSpace X] {l : Filter ι}
    {ε₁ ε₂ : ι → ℝ≥0} (hpos : ∀ᶠ i in l, 0 < ε₁ i) (μ : ι → Measure X) (S : Set X) :
    (fun i ↦ ((ε₂ i : ℝ) : EReal) * ENNReal.log (μ i S)) =ᶠ[l]
      fun i ↦ (((ε₂ i : ℝ) / (ε₁ i : ℝ) : ℝ) : EReal) *
        (((ε₁ i : ℝ) : EReal) * ENNReal.log (μ i S)) :=
  hpos.mono fun i hi ↦ by
    dsimp only; rw [← mul_assoc, ← EReal.coe_mul, div_mul_cancel₀ _ (NNReal.coe_pos.2 hi).ne']

/-- **General speed-ratio invariance for `HasLDP`.** If `HasLDP l ε₁ μ I` and
`(ε₂ i : ℝ) / (ε₁ i : ℝ) → r > 0`, then `HasLDP l ε₂ μ (fun x ↦ ENNReal.ofReal r * I x)`. -/
theorem hasLDP_of_tendsto_speed_ratio {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {l : Filter ι} {ε₁ ε₂ : ι → ℝ≥0} {μ : ι → Measure X} {I : X → ℝ≥0∞}
    (h : HasLDP l ε₁ μ I) {r : ℝ} (hr : 0 < r)
    (hdiv : Tendsto (fun i ↦ (ε₂ i : ℝ) / (ε₁ i : ℝ)) l (𝓝 r)) :
    HasLDP l ε₂ μ (fun x ↦ ENNReal.ofReal r * I x) := by
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
  have hpos := eventually_pos_of_hasLDP h
  refine ⟨lowerSemicontinuous_const_mul h.lowerSemicontinuous hr0 ENNReal.ofReal_ne_top,
    fun G hG ↦ ?_, fun F hF ↦ ?_⟩
  · rw [liminf_congr (speed_ratio_congr hpos μ G), liminf_coe_mul hr hdiv,
      ← ennreal_mul_biInf hr0 ENNReal.ofReal_ne_top, neg_coe_ennreal_ofReal_mul hr]
    exact mul_le_mul_of_nonneg_left (h.lower_bound G hG) (EReal.coe_nonneg.2 hr.le)
  · rw [limsup_congr (speed_ratio_congr hpos μ F), limsup_coe_mul hr hdiv,
      ← ennreal_mul_biInf hr0 ENNReal.ofReal_ne_top, neg_coe_ennreal_ofReal_mul hr]
    exact mul_le_mul_of_nonneg_left (h.upper_bound F hF) (EReal.coe_nonneg.2 hr.le)

/-- **Sequential speed-asymptotic invariance for `HasLDP`.** If `HasLDP atTop (invSpeed v) μ I`
and `s n / v n → c > 0`, then `HasLDP atTop (invSpeed s) μ (fun x ↦ ENNReal.ofReal c⁻¹ * I x)`. -/
theorem hasLDP_of_tendsto_speed_div {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {v s : ℕ → ℝ} {μ : ℕ → Measure X} {I : X → ℝ≥0∞}
    (h : HasLDP atTop (invSpeed v) μ I) {c : ℝ} (hc : 0 < c)
    (hdiv : Tendsto (fun n ↦ s n / v n) atTop (𝓝 c)) :
    HasLDP atTop (invSpeed s) μ (fun x ↦ ENNReal.ofReal c⁻¹ * I x) := by
  have hv_pos : ∀ᶠ n in atTop, 0 < v n := (eventually_pos_of_hasLDP h).mono fun n hn ↦
    Real.toNNReal_pos.1 (by simpa [invSpeed_def] using hn)
  have hs_pos : ∀ᶠ n in atTop, 0 < s n := (hv_pos.and ((tendsto_order.1 hdiv).1 0 hc)).mono
    fun n ⟨hv, hsv⟩ ↦ Classical.byContradiction fun hs ↦
      not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hs) hv.le) hsv
  refine hasLDP_of_tendsto_speed_ratio h (inv_pos.2 hc) <| (hdiv.inv₀ hc.ne').congr' <|
    (hv_pos.and hs_pos).mono fun n ⟨hvn, hsn⟩ ↦ by
      dsimp only; rw [coe_invSpeed_of_nonneg hsn.le, coe_invSpeed_of_nonneg hvn.le, inv_div]
      field_simp [hvn.ne', hsn.ne']

/-- **Equivalence form of sequential speed-asymptotic invariance.** -/
theorem hasLDP_invSpeed_iff_of_tendsto_div {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {v s : ℕ → ℝ} {μ : ℕ → Measure X} {I : X → ℝ≥0∞} {c : ℝ} (hc : 0 < c)
    (hdiv : Tendsto (fun n ↦ s n / v n) atTop (𝓝 c)) :
    HasLDP atTop (invSpeed v) μ I ↔
      HasLDP atTop (invSpeed s) μ (fun x ↦ ENNReal.ofReal c⁻¹ * I x) := by
  refine ⟨fun h ↦ hasLDP_of_tendsto_speed_div h hc hdiv, fun hs ↦ ?_⟩
  have hback := hasLDP_of_tendsto_speed_div hs (inv_pos.2 hc)
    (by simpa [inv_div] using hdiv.inv₀ hc.ne')
  rwa [show (fun x : X ↦ ENNReal.ofReal (c⁻¹)⁻¹ * (ENNReal.ofReal c⁻¹ * I x)) = I from by
    ext x; rw [inv_inv, ← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne',
      ENNReal.ofReal_one, one_mul]] at hback

/-! ### 5. Non-Vacuity and Separation Witnesses -/

private lemma hasLDP_smul_dirac {ι X : Type*} (t : TopologicalSpace X) [MeasurableSpace X]
    [MeasurableSingletonClass X] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} (hε : ∀ i, 0 < ε i)
    {a : ι → ℝ≥0∞} {x₀ : X} {c : ℝ≥0∞}
    (ha : ∀ i, ((ε i : ℝ) : EReal) * ENNReal.log (a i) = -(c : EReal))
    (hlsc : @LowerSemicontinuous X ℝ≥0∞ t _ (Set.indicator ({x₀}ᶜ) (fun _ ↦ ∞) + (fun _ ↦ c))) :
    @HasLDP ι X t _ l ε (fun i ↦ a i • Measure.dirac x₀)
      (Set.indicator ({x₀}ᶜ) (fun _ ↦ ∞) + (fun _ ↦ c)) := by
  let _ := t; let I : X → ℝ≥0∞ := Set.indicator ({x₀}ᶜ) (fun _ ↦ ∞) + (fun _ ↦ c)
  have hval : ∀ {S : Set X}, x₀ ∈ S → (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log ((a i • Measure.dirac x₀) S)) = fun _ ↦ -(c : EReal) := fun h0 ↦
    funext fun i ↦ by rw [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem h0, mul_one, ha i]
  have hbi_mem : ∀ {S : Set X}, x₀ ∈ S → (⨅ x ∈ S, I x) = c := fun h0 ↦
    le_antisymm (iInf₂_le_of_le x₀ h0 (by simp [I])) (le_iInf₂ fun _ _ ↦ le_add_self)
  have hbi_not : ∀ {S : Set X}, x₀ ∉ S → (⨅ x ∈ S, I x) = ∞ := fun h0 ↦
    le_antisymm le_top (le_iInf₂ fun x hx ↦ by have h : x ≠ x₀ := fun e ↦ h0 (e ▸ hx); simp [I, h])
  refine ⟨hlsc, fun G _ ↦ ?_, fun F _ ↦ ?_⟩
  · by_cases h0 : x₀ ∈ G <;> [rw [hbi_mem h0, hval h0, liminf_const]; rw [hbi_not h0]]
    exact bot_le
  · by_cases h0 : x₀ ∈ F
    · rw [hbi_mem h0, hval h0, limsup_const]
    · rw [hbi_not h0, show (fun i ↦ ((ε i : ℝ) : EReal) *
          ENNReal.log ((a i • Measure.dirac x₀) F)) = fun _ ↦ ⊥ from funext fun i ↦ by
        rw [smul_apply, smul_eq_mul, Measure.dirac_apply, Set.indicator_of_notMem h0, mul_zero,
          ENNReal.log_zero]; exact EReal.coe_mul_bot_of_pos (NNReal.coe_pos.2 (hε i)),
        limsup_const_bot]; exact le_rfl

/-- Compact-metric ball witness on `[0, 1]` via `hasLDP_iff_ball_bounds`. -/
theorem hasLDP_dirac_unitInterval :
    HasLDP atTop (invSpeed (fun n : ℕ ↦ (n : ℝ) + 1))
      (fun _ : ℕ ↦ Measure.dirac (⟨1 / 2, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 1))
      (Set.indicator ({(⟨1 / 2, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 1)}ᶜ) (fun _ ↦ ∞)) := by
  let x₀ : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  let I : Set.Icc (0 : ℝ) 1 → ℝ≥0∞ := Set.indicator ({x₀}ᶜ) (fun _ ↦ ∞)
  let ε : ℕ → ℝ≥0 := invSpeed (fun n : ℕ ↦ (n : ℝ) + 1)
  have h0 : ∀ {r : ℝ}, 0 < r → (fun n : ℕ ↦ ((ε n : ℝ) : EReal) * ENNReal.log (Measure.dirac x₀
      (Metric.ball x₀ r))) = fun _ ↦ 0 := fun hr ↦ funext fun _ ↦ by simp [Metric.mem_ball_self hr]
  refine (hasLDP_iff_ball_bounds
    (tendsto_invSpeed_zero (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    (Eventually.of_forall fun n ↦ invSpeed_pos (Nat.cast_add_one_pos n))
    (isClosed_singleton.isOpen_compl.lowerSemicontinuous_indicator bot_le :
      LowerSemicontinuous I)).2 ⟨fun x δ hδ ↦ ?_, fun x ↦ ?_⟩
  · by_cases hx : x = x₀ <;> [(subst hx; rw [h0 hδ, liminf_const]; simp); simp [hx]]
  · by_cases hx : x = x₀
    · subst hx; refine iInf₂_le_of_le 1 zero_lt_one ?_; rw [h0 zero_lt_one, limsup_const]; simp
    · refine iInf₂_le_of_le (dist x x₀ / 2) (half_pos (dist_pos.2 hx)) ?_
      have hnot : x₀ ∉ Metric.ball x (dist x x₀ / 2) := by
        simp only [Metric.mem_ball, dist_comm x₀ x]; linarith [dist_pos.2 hx]
      rw [show (fun n : ℕ ↦ ((ε n : ℝ) : EReal) * ENNReal.log (Measure.dirac x₀
          (Metric.ball x (dist x x₀ / 2)))) = fun _ ↦ ⊥ from funext fun n ↦ by
        simp only [Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet,
          Set.indicator_of_notMem hnot, ENNReal.log_zero]
        exact EReal.coe_mul_bot_of_pos (NNReal.coe_pos.2 (invSpeed_pos (Nat.cast_add_one_pos n))),
        limsup_const_bot]; exact bot_le

/-- Countable increasing-topology witness on `ℝ` via `hasLDP_iInf_nat_of_antitone`. -/
theorem hasLDP_dirac_iInf_nat_real :
    let τ : ℕ → TopologicalSpace ℝ := fun n ↦
      (inferInstance : TopologicalSpace ℝ) ⊓
        TopologicalSpace.generateFrom { s : Set ℝ | ∃ k : ℕ, k < n ∧ s = {(k : ℝ)} }
    @HasLDP ℕ ℝ (⨅ n, τ n) _ atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun _ : ℕ ↦ Measure.dirac (1 / 2 : ℝ))
      (Set.indicator ({(1 / 2 : ℝ)}ᶜ) (fun _ ↦ ∞)) := by
  intro τ
  have hmono : Antitone τ := fun _ _ hmn ↦ inf_le_inf_left _
    (TopologicalSpace.generateFrom_anti fun _ ⟨k, hk, hs⟩ ↦ ⟨k, hk.trans_le hmn, hs⟩)
  let I : ℝ → ℝ≥0∞ := Set.indicator ({(1 / 2 : ℝ)}ᶜ) (fun _ ↦ ∞)
  have hI_std : LowerSemicontinuous I :=
    isClosed_singleton.isOpen_compl.lowerSemicontinuous_indicator bot_le
  have hgood : ∀ n : ℕ, @IsGoodRateFunction ℝ (τ n) I := fun n ↦ by
    refine @IsGoodRateFunction.mk ℝ (τ n) I
      (lowerSemicontinuous_of_le (inf_le_left : τ n ≤ _) hI_std) fun α _ ↦ ?_
    rw [show {x : ℝ | I x ≤ α} = {(1 / 2 : ℝ)} from by
      ext x; by_cases hx : x = 1 / 2 <;> simp_all [I]]
    exact @isCompact_singleton _ (τ n) _
  have hI_add : I + (fun _ ↦ (0 : ℝ≥0∞)) = I := add_zero I
  have hldp : ∀ n : ℕ, @HasLDP ℕ ℝ (τ n) _ atTop (fun m : ℕ ↦ ((m + 1 : ℝ≥0))⁻¹)
      (fun _ : ℕ ↦ Measure.dirac (1 / 2 : ℝ)) I := fun n ↦ by
    have h := hasLDP_smul_dirac (τ n) (l := atTop)
      (fun m ↦ by positivity : ∀ m : ℕ, 0 < ((m + 1 : ℝ≥0))⁻¹) (a := fun _ ↦ 1)
      (x₀ := (1 / 2 : ℝ)) (c := 0) (fun _ ↦ by simp)
      (hI_add.symm ▸ lowerSemicontinuous_of_le inf_le_left hI_std)
    simp only [one_smul] at h; rwa [hI_add] at h
  exact hasLDP_iInf_nat_of_antitone τ hmono (t2Space_of_le inf_le_left inferInstance) hgood hldp

/-- Speed-rescaling separation witness on `ℝ`: doubling the speed halves the rate at `0`. -/
theorem hasLDP_scaled_dirac_speed_double_real :
    let μ : ℕ → Measure ℝ := fun n ↦
      ENNReal.ofReal (Real.exp (-((n : ℝ) + 1))) • Measure.dirac (0 : ℝ)
    let I : ℝ → ℝ≥0∞ := fun x ↦ if x = 0 then 1 else ∞
    HasLDP atTop (invSpeed (fun n : ℕ ↦ (n : ℝ) + 1)) μ I ∧
      HasLDP atTop (invSpeed (fun n : ℕ ↦ 2 * ((n : ℝ) + 1))) μ
        (fun x ↦ ENNReal.ofReal 2⁻¹ * I x) ∧ ENNReal.ofReal 2⁻¹ * I 0 = ENNReal.ofReal (1 / 2) := by
  intro μ I
  have hIeq : Set.indicator ({(0 : ℝ)}ᶜ) (fun _ ↦ ∞) + (fun _ ↦ (1 : ℝ≥0∞)) = I := by
    ext x; by_cases hx : x = 0 <;> simp [I, hx]
  have hI_lsc :
      LowerSemicontinuous (Set.indicator ({(0 : ℝ)}ᶜ) (fun _ ↦ ∞) + (fun _ ↦ (1 : ℝ≥0∞))) :=
    (isClosed_singleton.isOpen_compl.lowerSemicontinuous_indicator bot_le).add
      lowerSemicontinuous_const
  have ha : ∀ n : ℕ, ((invSpeed (fun k : ℕ ↦ (k : ℝ) + 1) n : ℝ) : EReal) *
      ENNReal.log (ENNReal.ofReal (Real.exp (-((n : ℝ) + 1)))) = -((1 : ℝ≥0∞) : EReal) :=
    fun n ↦ by rw [coe_invSpeed_of_nonneg (Nat.cast_add_one_pos n).le,
      ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, ← EReal.coe_mul,
      show ((n : ℝ) + 1)⁻¹ * -((n : ℝ) + 1) = -1 by field_simp [(Nat.cast_add_one_pos n).ne']]; simp
  have hLDP : HasLDP atTop (invSpeed (fun n : ℕ ↦ (n : ℝ) + 1)) μ I :=
    hIeq ▸ hasLDP_smul_dirac inferInstance (fun n ↦ invSpeed_pos (Nat.cast_add_one_pos n)) ha hI_lsc
  refine ⟨hLDP, hasLDP_of_tendsto_speed_div hLDP (by norm_num) (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n ↦ (mul_div_cancel_right₀ 2 (Nat.cast_add_one_pos n).ne').symm)),
    ?_⟩; simp [I, one_div]

end ProbabilityTheory
