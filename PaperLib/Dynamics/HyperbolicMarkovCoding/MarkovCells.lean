module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.ReturnProjection

import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Bowen Cutting Family, Signature Cells, and Baire Orbit Core

Constructs Bowen's (1973, §3–4) finite cutting family `cutSet`, compact cut-frontier sets
`badDisk`, open signature cells `sigCell`, and regularized cross-section `markovSecSet` on a
fixed-step shadowing cover `StepShadowCover 𝒟`, proving:

1. Local transverse-disk projection, openness, and holonomy bracket helpers.
2. Compactness of every cutting set, empty interior of `rawBadDisk` inside
   `𝒟.outerDisk k ∩ Λ`, relative openness and pairwise disjointness of `sigCell 𝒮 k σ`,
   and bracket closure of every open signature cell and its closure.
3. Baire density in `Λ` of points whose entire flow orbit avoids `⋃ k, badDisk 𝒮 k`.
-/

open Bundle Filter Manifold Metric Set Topology
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology

namespace Dynamics

/-! ### 1. Local Disk Projection, Openness, and Holonomy Helpers -/

section DiskHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}
  {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
  {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} {B : FlowBracketParams P}
  {𝒟 : CrossSectionFamily B}

/-- Small time bound `3 * 𝒟.τD / 80 ≤ P.rBox / (4 * max P.BCh 1)`. -/
public lemma three_tauD_div_80_le_rBox (𝒟 : CrossSectionFamily B) :
    3 * 𝒟.τD / 80 ≤ P.rBox / (4 * max P.BCh 1) := by
  have hB1 : 1 ≤ max P.BCh 1 := le_max_right _ _
  have hB1p : 0 < max P.BCh 1 := lt_of_lt_of_le one_pos hB1
  have h1 : 𝒟.α ≤ P.rBox / (4 * max P.BCh 1 * max P.BCh 1) :=
    𝒟.α_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h2 : P.rBox / (4 * max P.BCh 1 * max P.BCh 1) ≤ P.rBox / (4 * max P.BCh 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : max P.BCh 1 ≤ max P.BCh 1 * max P.BCh 1 := le_mul_of_one_le_right hB1p.le hB1
    nlinarith [P.rBox_pos]
  linarith [𝒟.τD_le, 𝒟.τD_pos, h1.trans h2]

/-- Small time bound `𝒟.τD / 40 ≤ B.τBr`. -/
public lemma tauD_div_40_le_τBr (𝒟 : CrossSectionFamily B) :
    𝒟.τD / 40 ≤ B.τBr := by
  have h1 : 𝒟.α ≤ B.τBr / 2 := 𝒟.α_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  linarith [𝒟.τD_le, 𝒟.τD_pos, B.τBr_pos]

/-- Exact `diskCoord`, `timeToDisk`, and `projToDisk` evaluation at a small shift of an outer-disk
point. -/
public lemma projToDisk_flow_outerDisk
    (𝒟 : CrossSectionFamily B) {k : Fin 𝒟.count} {x : M} (hx : x ∈ 𝒟.outerDisk k)
    {s : ℝ} (hs : |s| ≤ P.rBox / (4 * max P.BCh 1)) :
    ‖diskCoord h 𝒜 P.rBox (𝒟.chartIdx k) (𝒟.center k) (φ s x)‖ ≤ 𝒟.rad k ∧
    timeToDisk h 𝒜 P.rBox (𝒟.chartIdx k) (𝒟.center k) (φ s x) = -s ∧
    projToDisk h 𝒜 P.rBox (𝒟.chartIdx k) (𝒟.center k) (φ s x) = x := by
  have hp_src : 𝒟.center k ∈ (𝒜.chart (𝒟.chartIdx k)).source :=
    𝒜.midSet_sub_source _ (𝒜.innerSet_sub_midSet _
      (𝒟.chart_cover k (Metric.mem_ball_self 𝒜.δAt_pos)))
  obtain ⟨v, hv0, hvn, rfl⟩ :=
    (mem_transDisk_iff_flowBox h 𝒜 (𝒟.center_mem k) hp_src).mp hx
  have hpr := projToDisk_flow_flowBox P (𝒟.center_mem k) (𝒟.chart_cover k) hv0
    (hvn.trans (𝒟.rad_le_rBox_quarter k)) hs
  exact ⟨hpr.1.symm ▸ hvn, hpr.2.1, hpr.2.2⟩

/-- Openness of `transDiskOpen k ρ ∩ Λ` inside `𝒟.outerDisk k ∩ Λ`
for `ρ ≤ 𝒟.rad k`. -/
public lemma isOpen_transDiskOpen_in_outerDisk
    (𝒟 : CrossSectionFamily B) (k : Fin 𝒟.count) {ρ : ℝ} (hρ : ρ ≤ 𝒟.rad k) :
    ∃ W : Set M, IsOpen W ∧
      transDiskOpen h 𝒜 (𝒟.chartIdx k) (𝒟.center k) ρ ∩ Λ =
        W ∩ (𝒟.outerDisk k ∩ Λ) := by
  have hp_src : 𝒟.center k ∈ (𝒜.chart (𝒟.chartIdx k)).source :=
    𝒜.midSet_sub_source _ (𝒜.innerSet_sub_midSet _
      (𝒟.chart_cover k (Metric.mem_ball_self 𝒜.δAt_pos)))
  let Ω := flowBoxDomain 𝒜 P.rBox P.ηBox P.BCh (𝒟.chartIdx k) (𝒟.center k)
  have hfp := flowBoxDomain_props P (𝒟.center_mem k) (𝒟.chart_cover k)
  let W : Set M := Ω ∩
    (fun z ↦ ‖diskCoord h 𝒜 P.rBox (𝒟.chartIdx k) (𝒟.center k) z‖) ⁻¹' Set.Iio ρ
  have hWo : IsOpen W := hfp.2.1.norm.isOpen_inter_preimage
    (isOpen_flowBoxDomain 𝒜 P.rBox P.ηBox P.BCh _ _) isOpen_Iio
  refine ⟨W, hWo, ?_⟩
  ext x
  constructor
  · rintro ⟨hxO, hxΛ⟩
    obtain ⟨v, hv0, hvn, rfl⟩ :=
      (mem_transDiskOpen_iff_flowBox h 𝒜 (𝒟.center_mem k) hp_src).mp hxO
    have hxD : flowBox h 𝒜 (𝒟.chartIdx k) (𝒟.center k) v ∈ 𝒟.outerDisk k :=
      (mem_transDisk_iff_flowBox h 𝒜 (𝒟.center_mem k) hp_src).mpr
        ⟨v, hv0, hvn.le.trans hρ, rfl⟩
    have hball : flowBox h 𝒜 (𝒟.chartIdx k) (𝒟.center k) v ∈
        Metric.ball (𝒟.center k)
          (min (𝒜.δAt / 2) (𝒜.cDist * P.rBox / (4 * max P.BCh 1))) := by
      rw [← B.δProj_eq]; exact 𝒟.mem_ball_δProj_of_mem_outerDisk hxD
    have hΩ := ball_subset_flowBoxDomain 𝒜 P.rBox_pos P.ηBox_le (𝒟.chart_cover k) hball
    have hpr := projToDisk_flow_flowBox P (𝒟.center_mem k) (𝒟.chart_cover k) hv0
      ((hvn.le.trans hρ).trans (𝒟.rad_le_rBox_quarter k)) (s := 0)
      (by rw [abs_zero]; positivity [P.rBox_pos])
    rw [h.1.zero_apply] at hpr
    exact ⟨⟨hΩ, by simpa only [Set.mem_preimage, Set.mem_Iio, hpr.1] using hvn⟩, hxD, hxΛ⟩
  · rintro ⟨⟨_, hnorm⟩, hxD, hxΛ⟩
    obtain ⟨v, hv0, hvn, rfl⟩ :=
      (mem_transDisk_iff_flowBox h 𝒜 (𝒟.center_mem k) hp_src).mp hxD
    have hpr := projToDisk_flow_flowBox P (𝒟.center_mem k) (𝒟.chart_cover k) hv0
      (hvn.trans (𝒟.rad_le_rBox_quarter k)) (s := 0)
      (by rw [abs_zero]; positivity [P.rBox_pos])
    rw [h.1.zero_apply] at hpr
    refine ⟨(mem_transDiskOpen_iff_flowBox h 𝒜 (𝒟.center_mem k) hp_src).mpr
      ⟨v, hv0, ?_, rfl⟩, hxΛ⟩
    simpa only [Set.mem_preimage, Set.mem_Iio, hpr.1] using hnorm

/-- Every point of `𝒮.secDisk k` lies in `transDiskOpen k (𝒟.rad k / bracketFac B)`. -/
public lemma secDisk_subset_midOpen
    (𝒮 : StepShadowCover 𝒟) (k : Fin 𝒟.count) :
    𝒮.secDisk k ⊆
      transDiskOpen h 𝒜 (𝒟.chartIdx k) (𝒟.center k) (𝒟.rad k / bracketFac B) := by
  have hp_src : 𝒟.center k ∈ (𝒜.chart (𝒟.chartIdx k)).source :=
    𝒜.midSet_sub_source _ (𝒜.innerSet_sub_midSet _
      (𝒟.chart_cover k (Metric.mem_ball_self 𝒜.δAt_pos)))
  intro x hx
  obtain ⟨i, hi, y, hy, rfl⟩ := Set.mem_iUnion₂.mp hx
  have hp := 𝒮.projMap_props (𝒮.coreIdx_subset_midIdx k hi) hy
  have hc := 𝒮.projMap_coreIdx_props hi hy
  obtain ⟨v, hv0, hvn, hfv⟩ :=
    (mem_transDisk_iff_flowBox h 𝒜 (𝒟.center_mem k) hp_src).mp hp.2.1.1
  have hpr := projToDisk_flow_flowBox P (𝒟.center_mem k) (𝒟.chart_cover k) hv0
    (hvn.trans (𝒟.rad_le_rBox_quarter k)) (s := 0)
    (by rw [abs_zero]; positivity [P.rBox_pos])
  rw [h.1.zero_apply, hfv] at hpr
  have hpos : 0 < 𝒟.rad k / bracketFac B := div_pos (𝒟.rad_pos k) (bracketFac_pos B)
  rw [← hfv, mem_transDiskOpen_iff_flowBox h 𝒜 (𝒟.center_mem k) hp_src]
  exact ⟨v, hv0, by rw [← hpr.1]; linarith [hc.2.1], rfl⟩

/-- `𝒟.midDisk k` is contained in `transDiskOpen k (𝒟.rad k / 2)`. -/
public lemma midDisk_subset_halfOpen (𝒟 : CrossSectionFamily B) (k : Fin 𝒟.count) :
    𝒟.midDisk k ⊆ transDiskOpen h 𝒜 (𝒟.chartIdx k) (𝒟.center k) (𝒟.rad k / 2) := by
  rintro _ ⟨v, ⟨hv0, hvn⟩, rfl⟩
  refine ⟨v, ⟨hv0, hvn.trans_lt ?_⟩, rfl⟩
  have hbf : 4 ≤ bracketFac B := four_le_bracketFac B
  rw [div_lt_div_iff₀ (bracketFac_pos B) (by norm_num)]
  nlinarith [𝒟.rad_pos k]

/-- Holonomy bracket identity: if `u, v ∈ 𝒟.midDisk k ∩ Λ`, `t ∈ [-1, 1]`,
`φ t u = x ∈ outerDisk l`, `φ t v = φ s₁ y` (`y ∈ outerDisk l`, `|s₁| ≤ τBr`), and
`φ t [u, v]_k = φ s₂ w` (`w ∈ outerDisk l`, `|s₂| ≤ rBox / (4 * max BCh 1)`), then
`w = [x, y]_l`. -/
public lemma holonomy_bracket_eq
    (𝒟 : CrossSectionFamily B) {k l : Fin 𝒟.count}
    {u v x y w : M} {t s₁ s₂ : ℝ}
    (hu : u ∈ 𝒟.midDisk k ∩ Λ) (hv : v ∈ 𝒟.midDisk k ∩ Λ)
    (hx : x ∈ 𝒟.outerDisk l ∩ Λ) (hy : y ∈ 𝒟.outerDisk l ∩ Λ)
    (hw : w ∈ 𝒟.outerDisk l)
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) (hs₁ : |s₁| ≤ B.τBr)
    (hs₂ : |s₂| ≤ P.rBox / (4 * max P.BCh 1))
    (hφu : φ t u = x) (hφv : φ t v = φ s₁ y)
    (hφbr : φ t (flowBracket P (𝒟.chartIdx k) (𝒟.center k) u v) = φ s₂ w) :
    w = flowBracket P (𝒟.chartIdx l) (𝒟.center l) x y := by
  have hhol := (B.projToDisk_flow_flowBracket (𝒟.center_mem k) (𝒟.chart_cover k)
    (𝒟.center_mem l) (𝒟.chart_cover l) hu.2 hv.2 ht
    (𝒟.dist_center_le_ρBrInner (𝒟.midDisk_subset_outerDisk k hu.1))
    (𝒟.dist_center_le_ρBrInner (𝒟.midDisk_subset_outerDisk k hv.1))
    (hφu.symm ▸ 𝒟.dist_center_le_ρBrInner hx.1)).2.2
  have hpr := (projToDisk_flow_outerDisk 𝒟 hw hs₂).2.2
  have hfl := B.flowBracket_flow (𝒟.center_mem l) (𝒟.chart_cover l) hx.2 hy.2
    ((𝒟.dist_center_le_ρBrInner_quarter hx.1).trans
      ((div_le_div_of_nonneg_right B.ρBrInner_le (by norm_num)).trans (by linarith [B.ρBr_pos])))
    ((𝒟.dist_center_le_ρBrInner_quarter hy.1).trans
      ((div_le_div_of_nonneg_right B.ρBrInner_le (by norm_num)).trans (by linarith [B.ρBr_pos])))
    (by rw [abs_zero]; exact B.τBr_pos.le) hs₁
  rw [h.1.zero_apply] at hfl
  rw [← hpr, ← hφbr, hhol, hφu, hφv, hfl]

end DiskHelpers

/-! ### 2. Bowen's Cutting Family and Open Signature Cells -/

section CuttingFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}
  {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
  {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} {B : FlowBracketParams P}
  {𝒟 : CrossSectionFamily B}

/-- Index type for Bowen's cutting family on each transverse disk: projected rectangles `R_j`,
stable-intersection strips `Cˢ(j, j')`, and unstable-intersection strips `Cᵘ(j, j')`. -/
public abbrev CutKey (𝒮 : StepShadowCover 𝒟) : Type :=
  Fin 𝒮.q ⊕ (Fin 𝒮.q × Fin 𝒮.q) ⊕ (Fin 𝒮.q × Fin 𝒮.q)

/-- Bowen's finite family of compact cutting sets on transverse disk `k`. -/
@[expose] public noncomputable def cutSet (𝒮 : StepShadowCover 𝒟) (k : Fin 𝒟.count) :
    CutKey 𝒮 → Set M
  | Sum.inl j => {x | j ∈ 𝒮.midIdx k ∧ x ∈ 𝒮.projRect k j}
  | Sum.inr (Sum.inl (j, j')) =>
      {x | j ∈ 𝒮.midIdx k ∧ j' ∈ 𝒮.midIdx k ∧ x ∈ 𝒮.projRect k j ∧
        ∃ p ∈ 𝒮.projRect k j ∩ 𝒮.projRect k j',
          flowBracket P (𝒟.chartIdx k) (𝒟.center k) p x = x}
  | Sum.inr (Sum.inr (j, j')) =>
      {x | j ∈ 𝒮.midIdx k ∧ j' ∈ 𝒮.midIdx k ∧ x ∈ 𝒮.projRect k j ∧
        ∃ q ∈ 𝒮.projRect k j ∩ 𝒮.projRect k j',
          flowBracket P (𝒟.chartIdx k) (𝒟.center k) x q = x}

/-- Characterization of rectangle cutting-set membership. -/
public lemma mem_cutSet_rect (𝒮 : StepShadowCover 𝒟) {k : Fin 𝒟.count} {j : Fin 𝒮.q}
    (hj : j ∈ 𝒮.midIdx k) {x : M} :
    x ∈ cutSet 𝒮 k (Sum.inl j) ↔ x ∈ 𝒮.projRect k j :=
  ⟨fun hx ↦ hx.2, fun hx ↦ ⟨hj, hx⟩⟩

/-- Rectangle cutting set is empty outside `𝒮.midIdx k`. -/
public lemma cutSet_rect_eq_empty (𝒮 : StepShadowCover 𝒟) {k : Fin 𝒟.count}
    {j : Fin 𝒮.q} (hj : j ∉ 𝒮.midIdx k) :
    cutSet 𝒮 k (Sum.inl j) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦ hj hx.1

/-- Characterization of stable-strip cutting-set membership. -/
public lemma mem_cutSet_stable (𝒮 : StepShadowCover 𝒟) {k : Fin 𝒟.count}
    {j j' : Fin 𝒮.q} (hj : j ∈ 𝒮.midIdx k) (hj' : j' ∈ 𝒮.midIdx k) {x : M} :
    x ∈ cutSet 𝒮 k (Sum.inr (Sum.inl (j, j'))) ↔
      x ∈ 𝒮.projRect k j ∧ ∃ p ∈ 𝒮.projRect k j ∩ 𝒮.projRect k j',
        flowBracket P (𝒟.chartIdx k) (𝒟.center k) p x = x :=
  ⟨fun hx ↦ hx.2.2, fun hx ↦ ⟨hj, hj', hx⟩⟩

/-- Stable-strip cutting set is empty when either index lies outside `𝒮.midIdx k`. -/
public lemma cutSet_stable_eq_empty (𝒮 : StepShadowCover 𝒟) {k : Fin 𝒟.count}
    {j j' : Fin 𝒮.q} (hnot : ¬(j ∈ 𝒮.midIdx k ∧ j' ∈ 𝒮.midIdx k)) :
    cutSet 𝒮 k (Sum.inr (Sum.inl (j, j'))) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦ hnot ⟨hx.1, hx.2.1⟩

/-- Characterization of unstable-strip cutting-set membership. -/
public lemma mem_cutSet_unstable (𝒮 : StepShadowCover 𝒟) {k : Fin 𝒟.count}
    {j j' : Fin 𝒮.q} (hj : j ∈ 𝒮.midIdx k) (hj' : j' ∈ 𝒮.midIdx k) {x : M} :
    x ∈ cutSet 𝒮 k (Sum.inr (Sum.inr (j, j'))) ↔
      x ∈ 𝒮.projRect k j ∧ ∃ q ∈ 𝒮.projRect k j ∩ 𝒮.projRect k j',
        flowBracket P (𝒟.chartIdx k) (𝒟.center k) x q = x :=
  ⟨fun hx ↦ hx.2.2, fun hx ↦ ⟨hj, hj', hx⟩⟩

/-- Unstable-strip cutting set is empty when either index lies outside `𝒮.midIdx k`. -/
public lemma cutSet_unstable_eq_empty (𝒮 : StepShadowCover 𝒟) {k : Fin 𝒟.count}
    {j j' : Fin 𝒮.q} (hnot : ¬(j ∈ 𝒮.midIdx k ∧ j' ∈ 𝒮.midIdx k)) :
    cutSet 𝒮 k (Sum.inr (Sum.inr (j, j'))) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦ hnot ⟨hx.1, hx.2.1⟩

/-- Every cutting set `cutSet 𝒮 k κ` lies in `𝒟.outerDisk k ∩ Λ`. -/
public lemma cutSet_subset_outerDisk (𝒮 : StepShadowCover 𝒟) (k : Fin 𝒟.count)
    (κ : CutKey 𝒮) : cutSet 𝒮 k κ ⊆ 𝒟.outerDisk k ∩ Λ := by
  rcases κ with j | ⟨j, j'⟩ | ⟨j, j'⟩
  · exact fun _ hx ↦ 𝒮.projRect_subset_outerDisk_inter_Lambda hx.1 hx.2
  · exact fun _ hx ↦ 𝒮.projRect_subset_outerDisk_inter_Lambda hx.1 hx.2.2.1
  · exact fun _ hx ↦ 𝒮.projRect_subset_outerDisk_inter_Lambda hx.1 hx.2.2.1

/-- Every cutting set `cutSet 𝒮 k κ` is compact. -/
public lemma isCompact_cutSet (𝒮 : StepShadowCover 𝒟) (k : Fin 𝒟.count)
    (κ : CutKey 𝒮) : IsCompact (cutSet 𝒮 k κ) := by
  have hcont := B.continuousOn_flowBracket (𝒟.center_mem k) (𝒟.chart_cover k)
  have hsub : ∀ {j : Fin 𝒮.q}, j ∈ 𝒮.midIdx k →
      𝒮.projRect k j ⊆ Λ ∩ Metric.closedBall (𝒟.center k) B.ρBr := fun hj _ hx ↦
    let h1 := 𝒮.projRect_subset_outerDisk_inter_Lambda hj hx
    ⟨h1.2, 𝒟.dist_center_le_ρBr h1.1⟩
  rcases κ with j | ⟨j, j'⟩ | ⟨j, j'⟩
  · by_cases hj : j ∈ 𝒮.midIdx k
    · have heq : cutSet 𝒮 k (Sum.inl j) = 𝒮.projRect k j :=
        Set.ext fun _ ↦ mem_cutSet_rect 𝒮 hj
      rw [heq]; exact 𝒮.isCompact_projRect hj
    · rw [cutSet_rect_eq_empty 𝒮 hj]; exact isCompact_empty
  · by_cases hcond : j ∈ 𝒮.midIdx k ∧ j' ∈ 𝒮.midIdx k
    · have hcomp : IsCompact ((𝒮.projRect k j ∩ 𝒮.projRect k j') ×ˢ 𝒮.projRect k j) :=
        ((𝒮.isCompact_projRect hcond.1).inter (𝒮.isCompact_projRect hcond.2)).prod
          (𝒮.isCompact_projRect hcond.1)
      have heq : cutSet 𝒮 k (Sum.inr (Sum.inl (j, j'))) =
          (fun z : M × M ↦ flowBracket P (𝒟.chartIdx k) (𝒟.center k) z.1 z.2) ''
            ((𝒮.projRect k j ∩ 𝒮.projRect k j') ×ˢ 𝒮.projRect k j) := by
        ext x; rw [mem_cutSet_stable 𝒮 hcond.1 hcond.2]; constructor
        · rintro ⟨hxj, p, hp, hbr⟩; exact ⟨(p, x), ⟨hp, hxj⟩, hbr⟩
        · rintro ⟨⟨p, y⟩, ⟨hp, hy⟩, rfl⟩
          refine ⟨𝒮.projRect_bracket_closed hcond.1 hp.1 hy, p, hp, ?_⟩
          have hpO := 𝒮.projRect_subset_outerDisk_inter_Lambda hcond.1 hp.1
          have hyO := 𝒮.projRect_subset_outerDisk_inter_Lambda hcond.1 hy
          exact B.flowBracket_right (𝒟.center_mem k) (𝒟.chart_cover k) hpO.2 hpO.2 hyO.2
            (𝒟.dist_center_le_ρBrInner hpO.1) (𝒟.dist_center_le_ρBrInner hpO.1)
            (𝒟.dist_center_le_ρBrInner hyO.1)
      rw [heq]
      exact hcomp.image_of_continuousOn
        (hcont.mono (Set.prod_mono (Set.inter_subset_left.trans (hsub hcond.1)) (hsub hcond.1)))
    · rw [cutSet_stable_eq_empty 𝒮 hcond]; exact isCompact_empty
  · by_cases hcond : j ∈ 𝒮.midIdx k ∧ j' ∈ 𝒮.midIdx k
    · have hcomp : IsCompact (𝒮.projRect k j ×ˢ (𝒮.projRect k j ∩ 𝒮.projRect k j')) :=
        (𝒮.isCompact_projRect hcond.1).prod
          ((𝒮.isCompact_projRect hcond.1).inter (𝒮.isCompact_projRect hcond.2))
      have heq : cutSet 𝒮 k (Sum.inr (Sum.inr (j, j'))) =
          (fun z : M × M ↦ flowBracket P (𝒟.chartIdx k) (𝒟.center k) z.1 z.2) ''
            (𝒮.projRect k j ×ˢ (𝒮.projRect k j ∩ 𝒮.projRect k j')) := by
        ext x; rw [mem_cutSet_unstable 𝒮 hcond.1 hcond.2]; constructor
        · rintro ⟨hxj, q, hq, hbr⟩; exact ⟨(x, q), ⟨hxj, hq⟩, hbr⟩
        · rintro ⟨⟨y, q⟩, ⟨hy, hq⟩, rfl⟩
          refine ⟨𝒮.projRect_bracket_closed hcond.1 hy hq.1, q, hq, ?_⟩
          have hyO := 𝒮.projRect_subset_outerDisk_inter_Lambda hcond.1 hy
          have hqO := 𝒮.projRect_subset_outerDisk_inter_Lambda hcond.1 hq.1
          exact B.flowBracket_left (𝒟.center_mem k) (𝒟.chart_cover k) hyO.2 hqO.2 hqO.2
            (𝒟.dist_center_le_ρBrInner hyO.1) (𝒟.dist_center_le_ρBrInner hqO.1)
            (𝒟.dist_center_le_ρBrInner hqO.1)
      rw [heq]
      exact hcomp.image_of_continuousOn
        (hcont.mono (Set.prod_mono (hsub hcond.1) (Set.inter_subset_left.trans (hsub hcond.1))))
    · rw [cutSet_unstable_eq_empty 𝒮 hcond]; exact isCompact_empty

/-- Unclipped union of cutting-set frontiers in `D_k = 𝒟.outerDisk k ∩ Λ`. -/
@[expose] public noncomputable def rawBadDisk (𝒮 : StepShadowCover 𝒟)
    (k : Fin 𝒟.count) : Set M :=
  ⋃ κ : CutKey 𝒮, (Subtype.val : ↥(𝒟.outerDisk k ∩ Λ) → M) ''
    frontier ((Subtype.val : ↥(𝒟.outerDisk k ∩ Λ) → M) ⁻¹' cutSet 𝒮 k κ)

/-- Compact cut set `F_k = 𝒮.secDisk k ∩ rawBadDisk 𝒮 k` on disk `k`. -/
@[expose] public noncomputable def badDisk (𝒮 : StepShadowCover 𝒟)
    (k : Fin 𝒟.count) : Set M :=
  𝒮.secDisk k ∩ rawBadDisk 𝒮 k

@[simp] public lemma badDisk_eq (𝒮 : StepShadowCover 𝒟) (k : Fin 𝒟.count) :
    badDisk 𝒮 k = 𝒮.secDisk k ∩ rawBadDisk 𝒮 k := rfl

/-- `rawBadDisk 𝒮 k` is compact and contained in `𝒟.outerDisk k ∩ Λ`. -/
public lemma isCompact_rawBadDisk (𝒮 : StepShadowCover 𝒟) (k : Fin 𝒟.count) :
    IsCompact (rawBadDisk 𝒮 k) ∧ rawBadDisk 𝒮 k ⊆ 𝒟.outerDisk k ∩ Λ := by
  have hDk_c : IsCompact (𝒟.outerDisk k ∩ Λ) :=
    (𝒟.isCompact_outerDisk k).inter_right h.2.1.isClosed
  have : CompactSpace ↥(𝒟.outerDisk k ∩ Λ) := isCompact_iff_compactSpace.mp hDk_c
  refine ⟨isCompact_iUnion fun κ ↦
    isClosed_frontier.isCompact.image continuous_subtype_val, ?_⟩
  intro x hx
  obtain ⟨_, ⟨y, _, rfl⟩⟩ := Set.mem_iUnion.mp hx
  exact y.2

/-- `badDisk 𝒮 k` is compact. -/
public lemma isCompact_badDisk (𝒮 : StepShadowCover 𝒟) (k : Fin 𝒟.count) :
    IsCompact (badDisk 𝒮 k) :=
  (𝒮.isCompact_secDisk k).inter (isCompact_rawBadDisk 𝒮 k).1

/-- `rawBadDisk 𝒮 k` has empty interior inside `D_k = 𝒟.outerDisk k ∩ Λ`. -/
public lemma empty_interior_rawBadDisk (𝒮 : StepShadowCover 𝒟) (k : Fin 𝒟.count) :
    interior ((Subtype.val : ↥(𝒟.outerDisk k ∩ Λ) → M) ⁻¹' rawBadDisk 𝒮 k) =
      ∅ := by
  let D := ↥(𝒟.outerDisk k ∩ Λ)
  let F : CutKey 𝒮 → Set D :=
    fun κ ↦ frontier ((Subtype.val : D → M) ⁻¹' cutSet 𝒮 k κ)
  have hpre : (Subtype.val : D → M) ⁻¹' rawBadDisk 𝒮 k = ⋃ κ : CutKey 𝒮, F κ := by
    ext x
    simp only [rawBadDisk, F, Set.mem_preimage, Set.mem_iUnion, Set.mem_image,
      Subtype.val_injective.eq_iff, exists_eq_right]
  rw [hpre]
  have hcl : ∀ κ : CutKey 𝒮, IsClosed (F κ) := fun _ ↦ isClosed_frontier
  have hint : ∀ κ : CutKey 𝒮, interior (F κ) = ∅ := fun κ ↦ by
    ext x; simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have hcs : IsClosed ((Subtype.val : D → M) ⁻¹' cutSet 𝒮 k κ) :=
      (isCompact_cutSet 𝒮 k κ).isClosed.preimage continuous_subtype_val
    have hsub : interior (F κ) ⊆ (Subtype.val : D → M) ⁻¹' cutSet 𝒮 k κ :=
      interior_subset.trans (hcs.closure_eq ▸ frontier_subset_closure)
    exact (interior_subset hx).2 (interior_maximal hsub isOpen_interior hx)
  have hfin : ∀ s : Finset (CutKey 𝒮), interior (⋃ κ ∈ s, F κ) = ∅ := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.notMem_empty, Set.iUnion_false, Set.iUnion_empty, interior_empty]
    | insert a s _ ih =>
      have hU : (⋃ κ ∈ insert a s, F κ) = F a ∪ ⋃ κ ∈ s, F κ := by
        ext x; simp only [Finset.mem_insert, Set.mem_iUnion, Set.mem_union]
        refine ⟨fun ⟨κ, hκ, hx⟩ ↦
            hκ.elim (fun h ↦ Or.inl (h ▸ hx)) (fun h ↦ Or.inr ⟨κ, h, hx⟩),
          fun h ↦ h.elim (fun ha ↦ ⟨a, Or.inl rfl, ha⟩) fun ⟨κ, hκ, hx⟩ ↦
            ⟨κ, Or.inr hκ, hx⟩⟩
      rw [hU]
      ext x; simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      obtain ⟨U, hUsub, hUo, hxU⟩ := mem_interior.mp hx
      have hnotA : ¬(U ⊆ F a) := fun hsub ↦ by
        have : x ∈ interior (F a) := mem_interior.mpr ⟨U, hsub, hUo, hxU⟩
        rw [hint a] at this; exact this
      obtain ⟨y, hyU, hyA⟩ := Set.not_subset.mp hnotA
      have hV : U ∩ (F a)ᶜ ⊆ ⋃ κ ∈ s, F κ :=
        fun z ⟨hzU, hzA⟩ ↦ (hUsub hzU).resolve_left hzA
      have hy_int : y ∈ interior (⋃ κ ∈ s, F κ) :=
        mem_interior.mpr ⟨U ∩ (F a)ᶜ, hV, hUo.inter (hcl a).isOpen_compl, hyU, hyA⟩
      rw [ih] at hy_int; exact hy_int
  have huniv : (⋃ κ : CutKey 𝒮, F κ) =
      ⋃ κ ∈ (Finset.univ : Finset (CutKey 𝒮)), F κ := by simp
  rw [huniv]
  exact hfin Finset.univ

/-- Signature cell on disk `k`: points of `𝒮.secDisk k \ rawBadDisk 𝒮 k` whose membership in
every `cutSet 𝒮 k κ` matches `σ κ`. -/
@[expose] public noncomputable def sigCell (𝒮 : StepShadowCover 𝒟) (k : Fin 𝒟.count)
    (σ : CutKey 𝒮 → Bool) : Set M :=
  {x ∈ 𝒮.secDisk k \ rawBadDisk 𝒮 k |
    ∀ κ : CutKey 𝒮, (x ∈ cutSet 𝒮 k κ) ↔ σ κ = true}

/-- Membership characterization for `sigCell 𝒮 k σ`. -/
public lemma mem_sigCell_iff (𝒮 : StepShadowCover 𝒟) (k : Fin 𝒟.count)
    (σ : CutKey 𝒮 → Bool) {x : M} :
    x ∈ sigCell 𝒮 k σ ↔
      x ∈ 𝒮.secDisk k ∧ x ∉ rawBadDisk 𝒮 k ∧
        ∀ κ : CutKey 𝒮, (x ∈ cutSet 𝒮 k κ) ↔ σ κ = true :=
  ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩

/-- Every `sigCell 𝒮 k σ` is relatively open in `𝒟.outerDisk k ∩ Λ`. -/
public lemma isOpen_sigCell (𝒮 : StepShadowCover 𝒟) (k : Fin 𝒟.count)
    (σ : CutKey 𝒮 → Bool) :
    ∃ W : Set M, IsOpen W ∧ sigCell 𝒮 k σ = W ∩ (𝒟.outerDisk k ∩ Λ) := by
  let D := ↥(𝒟.outerDisk k ∩ Λ)
  have hsub_D : sigCell 𝒮 k σ ⊆ 𝒟.outerDisk k ∩ Λ := fun _ hx ↦
    let h1 := 𝒮.secDisk_subset_midDisk k hx.1.1
    ⟨𝒟.midDisk_subset_outerDisk k h1.1, h1.2⟩
  have hopen_sub : IsOpen ((Subtype.val : D → M) ⁻¹' sigCell 𝒮 k σ) := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hnot : x ∉ (Subtype.val : D → M) ⁻¹' rawBadDisk 𝒮 k := hx.1.2
    obtain ⟨i₀, hi₀, hxi₀⟩ := Set.mem_iUnion₂.mp hx.1.1
    let Aκ : CutKey 𝒮 → Set D := fun κ ↦
      if σ κ = true then interior ((Subtype.val : D → M) ⁻¹' cutSet 𝒮 k κ)
      else ((Subtype.val : D → M) ⁻¹' cutSet 𝒮 k κ)ᶜ
    have hA_open : ∀ κ, IsOpen (Aκ κ) := fun κ ↦ by
      dsimp only [Aκ]; split_ifs
      · exact isOpen_interior
      · exact ((isCompact_cutSet 𝒮 k κ).isClosed.preimage continuous_subtype_val).isOpen_compl
    have hxA : ∀ κ, x ∈ Aκ κ := fun κ ↦ by
      have hnf : x ∉ frontier ((Subtype.val : D → M) ⁻¹' cutSet 𝒮 k κ) := fun hf ↦
        hnot (Set.mem_iUnion.mpr ⟨κ, x, hf, rfl⟩)
      dsimp only [Aκ]; split_ifs with hσ
      · have hmem : x ∈ (Subtype.val : D → M) ⁻¹' cutSet 𝒮 k κ := (hx.2 κ).mpr hσ
        by_contra hni; exact hnf ⟨subset_closure hmem, hni⟩
      · intro hmem; exact hσ ((hx.2 κ).mp hmem)
    let U : Set D := ⋂ κ : CutKey 𝒮, Aκ κ
    have hUo : IsOpen U := isOpen_iInter_of_finite hA_open
    have hxU : x ∈ U := Set.mem_iInter.mpr hxA
    have hUsub : U ⊆ (Subtype.val : D → M) ⁻¹' sigCell 𝒮 k σ := fun y hy ↦ by
      have hyA := Set.mem_iInter.mp hy
      have hy_sig : ∀ κ : CutKey 𝒮,
          (y.1 ∈ cutSet 𝒮 k κ) ↔ σ κ = true := fun κ ↦ by
        have h1 := hyA κ; dsimp only [Aκ] at h1
        split_ifs at h1 with hσ
        · refine ⟨fun _ ↦ hσ, fun _ ↦ ?_⟩
          exact (interior_subset h1 : y ∈ Subtype.val ⁻¹' cutSet 𝒮 k κ)
        · exact ⟨fun hm ↦ (h1 hm).elim, fun hs ↦ (hσ hs).elim⟩
      have hy_nbad : y.1 ∉ rawBadDisk 𝒮 k := fun hb ↦ by
        obtain ⟨κ, ⟨z, hzf, hzy⟩⟩ := Set.mem_iUnion.mp hb
        have hzeq : z = y := Subtype.ext hzy
        subst hzeq
        have h1 := hyA κ; dsimp only [Aκ] at h1
        split_ifs at h1 with hσ
        · exact hzf.2 h1
        · have hcl : IsClosed ((Subtype.val : D → M) ⁻¹' cutSet 𝒮 k κ) :=
            (isCompact_cutSet 𝒮 k κ).isClosed.preimage continuous_subtype_val
          exact h1 (hcl.closure_eq ▸ hzf.1)
      have hy_sec : y.1 ∈ 𝒮.secDisk k := by
        have hσi : σ (Sum.inl i₀) = true := (hx.2 (Sum.inl i₀)).mp
          ((mem_cutSet_rect 𝒮 (𝒮.coreIdx_subset_midIdx k hi₀)).mpr hxi₀)
        have hyi : y.1 ∈ 𝒮.projRect k i₀ :=
          (mem_cutSet_rect 𝒮 (𝒮.coreIdx_subset_midIdx k hi₀)).mp
            ((hy_sig (Sum.inl i₀)).mpr hσi)
        exact Set.mem_iUnion₂.mpr ⟨i₀, hi₀, hyi⟩
      exact ⟨⟨hy_sec, hy_nbad⟩, hy_sig⟩
    exact mem_nhds_iff.mpr ⟨U, hUsub, hUo, hxU⟩
  obtain ⟨W, hWo, hWpre⟩ := isOpen_induced_iff.mp hopen_sub
  refine ⟨W, hWo, ?_⟩
  ext x; constructor
  · intro hx
    have hxD := hsub_D hx
    have : (⟨x, hxD⟩ : D) ∈ (Subtype.val : D → M) ⁻¹' W := by rw [hWpre]; exact hx
    exact ⟨this, hxD⟩
  · rintro ⟨hxW, hxD⟩
    have : (⟨x, hxD⟩ : D) ∈ (Subtype.val : D → M) ⁻¹' sigCell 𝒮 k σ := by
      rw [← hWpre]; exact hxW
    exact this

/-- Open flow-box projection neighborhood of a signature cell `sigCell 𝒮 k σ`
with time shift `< ε`. -/
public lemma open_proj_nhd
    (𝒮 : StepShadowCover 𝒟) (k : Fin 𝒟.count) (σ : CutKey 𝒮 → Bool)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set M, IsOpen V ∧ sigCell 𝒮 k σ ⊆ V ∧
      V ⊆ flowBoxDomain 𝒜 P.rBox P.ηBox P.BCh (𝒟.chartIdx k) (𝒟.center k) ∧
      ∀ u ∈ V ∩ Λ,
        |timeToDisk h 𝒜 P.rBox (𝒟.chartIdx k) (𝒟.center k) u| < ε ∧
        projToDisk h 𝒜 P.rBox (𝒟.chartIdx k) (𝒟.center k) u ∈ sigCell 𝒮 k σ ∧
        φ (timeToDisk h 𝒜 P.rBox (𝒟.chartIdx k) (𝒟.center k) u) u =
          projToDisk h 𝒜 P.rBox (𝒟.chartIdx k) (𝒟.center k) u := by
  obtain ⟨Wk, hWko, hWkeq⟩ := isOpen_sigCell 𝒮 k σ
  let Ωk := flowBoxDomain 𝒜 P.rBox P.ηBox P.BCh (𝒟.chartIdx k) (𝒟.center k)
  have hfpk := flowBoxDomain_props P (𝒟.center_mem k) (𝒟.chart_cover k)
  have hΩk_o : IsOpen Ωk := isOpen_flowBoxDomain 𝒜 P.rBox P.ηBox P.BCh _ _
  have hp_src : 𝒟.center k ∈ (𝒜.chart (𝒟.chartIdx k)).source :=
    𝒜.midSet_sub_source _ (𝒜.innerSet_sub_midSet _
      (𝒟.chart_cover k (Metric.mem_ball_self 𝒜.δAt_pos)))
  let dc := diskCoord h 𝒜 P.rBox (𝒟.chartIdx k) (𝒟.center k)
  let td := timeToDisk h 𝒜 P.rBox (𝒟.chartIdx k) (𝒟.center k)
  let pr := projToDisk h 𝒜 P.rBox (𝒟.chartIdx k) (𝒟.center k)
  let V : Set M :=
    (Ωk ∩ (fun u ↦ ‖dc u‖) ⁻¹' Set.Iio (𝒟.rad k)) ∩
    (Ωk ∩ (fun u ↦ |td u|) ⁻¹' Set.Iio ε) ∩ (Ωk ∩ pr ⁻¹' Wk)
  have hVo : IsOpen V :=
    ((hfpk.2.1.norm.isOpen_inter_preimage hΩk_o isOpen_Iio).inter
      (hfpk.2.2.1.abs.isOpen_inter_preimage hΩk_o isOpen_Iio)).inter
      (hfpk.2.2.2.isOpen_inter_preimage hΩk_o hWko)
  refine ⟨V, hVo, ?_, fun _ hu ↦ hu.1.1.1, ?_⟩
  · intro u hu
    have huM := 𝒮.secDisk_subset_midDisk k hu.1.1
    have huO : u ∈ 𝒟.outerDisk k ∩ Λ := ⟨𝒟.midDisk_subset_outerDisk k huM.1, huM.2⟩
    have huΩ : u ∈ Ωk :=
      ball_subset_flowBoxDomain 𝒜 P.rBox_pos P.ηBox_le (𝒟.chart_cover k)
        (by rw [← B.δProj_eq]; exact 𝒟.mem_ball_δProj_of_mem_outerDisk huO.1)
    have hpr := projToDisk_flow_outerDisk 𝒟 huO.1 (s := 0)
      (by rw [abs_zero]; positivity [P.rBox_pos])
    rw [h.1.zero_apply] at hpr
    have huW : u ∈ Wk := (by rw [← hWkeq]; exact hu : u ∈ Wk ∩ (𝒟.outerDisk k ∩ Λ)).1
    have hrad : ‖dc u‖ < 𝒟.rad k := by
      obtain ⟨v, hv0, hvn, rfl⟩ :=
        (mem_transDiskOpen_iff_flowBox h 𝒜 (𝒟.center_mem k) hp_src).mp
          (secDisk_subset_midOpen 𝒮 k hu.1.1)
      have h0 := projToDisk_flow_flowBox P (𝒟.center_mem k) (𝒟.chart_cover k) hv0
        ((hvn.le.trans (div_le_self (𝒟.rad_pos k).le
          (le_trans (by norm_num) (four_le_bracketFac B)))).trans (𝒟.rad_le_rBox_quarter k))
        (s := 0) (by rw [abs_zero]; positivity [P.rBox_pos])
      rw [h.1.zero_apply] at h0
      dsimp only [dc]; rw [h0.1]
      exact hvn.trans_le (div_le_self (𝒟.rad_pos k).le
        (le_trans (by norm_num) (four_le_bracketFac B)))
    exact ⟨⟨⟨huΩ, hrad⟩, ⟨huΩ, by
        simp only [Set.mem_preimage, Set.mem_Iio, td, hpr.2.1, neg_zero, abs_zero]; exact hε⟩⟩,
      ⟨huΩ, by simp only [Set.mem_preimage, pr, hpr.2.2]; exact huW⟩⟩
  · rintro u ⟨huV, huΛ⟩
    have hfp := hfpk.1 u huV.1.1.1
    have hprO : pr u ∈ 𝒟.outerDisk k ∩ Λ := by
      refine ⟨(mem_transDisk_iff_flowBox h 𝒜 (𝒟.center_mem k) hp_src).mpr
        ⟨dc u, hfp.1, le_of_lt huV.1.1.2, rfl⟩, ?_⟩
      dsimp only [pr]; rw [← hfp.2.2.2]; exact h.mem_of_flow _ huΛ
    exact ⟨huV.1.2.2, by rw [hWkeq]; exact ⟨huV.2.2, hprO⟩, hfp.2.2.2⟩

/-- Distinct signature cells are pairwise disjoint. -/
public lemma sigCell_disjoint (𝒮 : StepShadowCover 𝒟) {k l : Fin 𝒟.count}
    {σ τ : CutKey 𝒮 → Bool} (hne : (k, σ) ≠ (l, τ)) :
    Disjoint (sigCell 𝒮 k σ) (sigCell 𝒮 l τ) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hkl : k = l := 𝒟.eq_of_mem_outerDisk
    (𝒟.midDisk_subset_outerDisk k (𝒮.secDisk_subset_midDisk k hx₁.1.1).1)
    (𝒟.midDisk_subset_outerDisk l (𝒮.secDisk_subset_midDisk l hx₂.1.1).1)
  subst hkl
  have hστ : σ = τ := funext fun κ ↦ by
    have h1 := hx₁.2 κ
    have h2 := hx₂.2 κ
    cases hσ : σ κ <;> cases hτ : τ κ <;> simp_all
  exact hne (Prod.ext rfl hστ)

/-- Union of all signature cells on disk `k` equals `𝒮.secDisk k \ badDisk 𝒮 k`. -/
public lemma iUnion_sigCell (𝒮 : StepShadowCover 𝒟) (k : Fin 𝒟.count) :
    (⋃ σ : CutKey 𝒮 → Bool, sigCell 𝒮 k σ) = 𝒮.secDisk k \ badDisk 𝒮 k := by
  classical
  ext x; constructor
  · intro hx
    obtain ⟨σ, hxs⟩ := Set.mem_iUnion.mp hx
    exact ⟨hxs.1.1, fun hb ↦ hxs.1.2 hb.2⟩
  · rintro ⟨hxS, hxnb⟩
    have hnr : x ∉ rawBadDisk 𝒮 k := fun hr ↦ hxnb ⟨hxS, hr⟩
    refine Set.mem_iUnion.mpr
      ⟨fun κ ↦ decide (x ∈ cutSet 𝒮 k κ), ⟨hxS, hnr⟩, fun κ ↦ ?_⟩
    simp only [decide_eq_true_eq]

/-- Closure of `𝒮.secDisk k \ badDisk 𝒮 k` contains `𝒟.coreOpen k ∩ Λ`. -/
public lemma coreOpen_subset_closure_secDisk_diff (𝒮 : StepShadowCover 𝒟)
    (k : Fin 𝒟.count) :
    𝒟.coreOpen k ∩ Λ ⊆ closure (𝒮.secDisk k \ badDisk 𝒮 k) := by
  rintro x ⟨hxC, hxΛ⟩
  rw [_root_.mem_closure_iff]
  intro U hUo hxU
  have hρ : 𝒟.rad k / (2 * bracketFac B) ≤ 𝒟.rad k :=
    div_le_self (𝒟.rad_pos k).le (by linarith [four_le_bracketFac B])
  obtain ⟨W, hWo, hWeq⟩ := isOpen_transDiskOpen_in_outerDisk 𝒟 k hρ
  let D := ↥(𝒟.outerDisk k ∩ Λ)
  have hxD : x ∈ 𝒟.outerDisk k ∩ Λ :=
    ⟨𝒟.midDisk_subset_outerDisk k
      (𝒟.coreDisk_subset_midDisk k (𝒟.coreOpen_subset_coreDisk k hxC)), hxΛ⟩
  let V : Set D := (Subtype.val : D → M) ⁻¹' (U ∩ W)
  have hVo : IsOpen V := (hUo.inter hWo).preimage continuous_subtype_val
  have hxV : (⟨x, hxD⟩ : D) ∈ V := by
    have hmem : x ∈ W ∩ (𝒟.outerDisk k ∩ Λ) := by rw [← hWeq]; exact ⟨hxC, hxΛ⟩
    exact ⟨hxU, hmem.1⟩
  have hnot_sub : ¬(V ⊆ (Subtype.val : D → M) ⁻¹' rawBadDisk 𝒮 k) := fun hsub ↦ by
    have : (⟨x, hxD⟩ : D) ∈ interior ((Subtype.val : D → M) ⁻¹' rawBadDisk 𝒮 k) :=
      mem_interior.mpr ⟨V, hsub, hVo, hxV⟩
    rw [empty_interior_rawBadDisk 𝒮 k] at this; exact this
  obtain ⟨y, hyV, hynr⟩ := Set.not_subset.mp hnot_sub
  have hyC : y.1 ∈ 𝒟.coreOpen k ∩ Λ := by
    rw [𝒟.coreOpen_eq, hWeq]; exact ⟨hyV.2, y.2⟩
  have hyS : y.1 ∈ 𝒮.secDisk k :=
    𝒮.coreDisk_inter_Lambda_subset_secDisk k ⟨𝒟.coreOpen_subset_coreDisk k hyC.1, hyC.2⟩
  exact ⟨y.1, hyV.1, hyS, fun hb ↦ hynr hb.2⟩

/-- Regularized compact Markov cross-section `⋃ k, closure (𝒮.secDisk k \ badDisk 𝒮 k)`. -/
@[expose] public noncomputable def markovSecSet (𝒮 : StepShadowCover 𝒟) : Set M :=
  ⋃ k : Fin 𝒟.count, closure (𝒮.secDisk k \ badDisk 𝒮 k)

/-- Basic compactness, covering, and decomposition properties of `markovSecSet 𝒮`. -/
public lemma markovSecSet_props (𝒮 : StepShadowCover 𝒟) :
    IsCompact (markovSecSet 𝒮) ∧
    𝒟.coreOpenUnion ∩ Λ ⊆ markovSecSet 𝒮 ∧
    markovSecSet 𝒮 ⊆ 𝒮.secUnion ∧
    markovSecSet 𝒮 ⊆ 𝒟.midUnion ∩ Λ ∧
    markovSecSet 𝒮 =
      ⋃ k : Fin 𝒟.count, ⋃ σ : CutKey 𝒮 → Bool, closure (sigCell 𝒮 k σ) ∧
    markovSecSet 𝒮 \ (⋃ k : Fin 𝒟.count, badDisk 𝒮 k) =
      ⋃ k : Fin 𝒟.count, ⋃ σ : CutKey 𝒮 → Bool, sigCell 𝒮 k σ := by
  have hsub_sec : ∀ k, closure (𝒮.secDisk k \ badDisk 𝒮 k) ⊆ 𝒮.secDisk k := fun k ↦
    closure_minimal Set.sdiff_subset (𝒮.isCompact_secDisk k).isClosed
  have hcomp : IsCompact (markovSecSet 𝒮) := isCompact_iUnion fun k ↦
    (𝒮.isCompact_secDisk k).of_isClosed_subset isClosed_closure (hsub_sec k)
  have hcore : 𝒟.coreOpenUnion ∩ Λ ⊆ markovSecSet 𝒮 := by
    rintro x ⟨hxC, hxΛ⟩
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxC
    exact Set.mem_iUnion.mpr ⟨k, coreOpen_subset_closure_secDisk_diff 𝒮 k ⟨hxk, hxΛ⟩⟩
  have hsec : markovSecSet 𝒮 ⊆ 𝒮.secUnion := Set.iUnion_mono hsub_sec
  have heq_cl : markovSecSet 𝒮 =
      ⋃ k : Fin 𝒟.count, ⋃ σ : CutKey 𝒮 → Bool, closure (sigCell 𝒮 k σ) := by
    dsimp only [markovSecSet]
    refine Set.iUnion_congr fun k ↦ ?_
    rw [← iUnion_sigCell 𝒮 k]
    refine Set.Subset.antisymm
      (closure_minimal (Set.iUnion_mono fun _ ↦ subset_closure)
        (isClosed_iUnion_of_finite fun _ ↦ isClosed_closure))
      (Set.iUnion_subset fun σ ↦ closure_mono (Set.subset_iUnion _ σ))
  have hdiff : markovSecSet 𝒮 \ (⋃ k : Fin 𝒟.count, badDisk 𝒮 k) =
      ⋃ k : Fin 𝒟.count, ⋃ σ : CutKey 𝒮 → Bool, sigCell 𝒮 k σ := by
    ext x; constructor
    · rintro ⟨hxM, hxnb⟩
      obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxM
      have hxkS : x ∈ 𝒮.secDisk k := hsub_sec k hxk
      have hxk_nb : x ∉ badDisk 𝒮 k := fun hb ↦ hxnb (Set.mem_iUnion.mpr ⟨k, hb⟩)
      exact Set.mem_iUnion.mpr ⟨k, (iUnion_sigCell 𝒮 k).symm ▸ ⟨hxkS, hxk_nb⟩⟩
    · intro hx
      obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
      rw [iUnion_sigCell 𝒮 k] at hxk
      refine ⟨Set.mem_iUnion.mpr ⟨k, subset_closure hxk⟩, fun hb ↦ ?_⟩
      obtain ⟨l, hbl⟩ := Set.mem_iUnion.mp hb
      have hkl : k = l := 𝒟.eq_of_mem_outerDisk
        (𝒟.midDisk_subset_outerDisk k (𝒮.secDisk_subset_midDisk k hxk.1).1)
        (𝒟.midDisk_subset_outerDisk l (𝒮.secDisk_subset_midDisk l hbl.1).1)
      subst hkl
      exact hxk.2 hbl
  exact ⟨hcomp, hcore, hsec, hsec.trans 𝒮.secUnion_subset_midUnion, heq_cl, hdiff⟩

end CuttingFamily

/-! ### 3. Bracket Closure of Signature Cells -/

section OpenBracketClosure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}
  {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
  {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} {B : FlowBracketParams P}
  {𝒟 : CrossSectionFamily B}

/-- If `x, y ∈ 𝒮.secDisk k` have the same signature `σ` on all `CutKey 𝒮`, then `[x, y]_k`
also lies in `𝒮.secDisk k` and has the exact same signature `σ`. -/
private lemma sig_flowBracket_of_same_sig
    (𝒮 : StepShadowCover 𝒟) {k : Fin 𝒟.count} {σ : CutKey 𝒮 → Bool}
    {x y : M} (hxS : x ∈ 𝒮.secDisk k) (hyS : y ∈ 𝒮.secDisk k)
    (hxσ : ∀ κ, (x ∈ cutSet 𝒮 k κ) ↔ σ κ = true)
    (hyσ : ∀ κ, (y ∈ cutSet 𝒮 k κ) ↔ σ κ = true) :
    flowBracket P (𝒟.chartIdx k) (𝒟.center k) x y ∈ 𝒮.secDisk k ∧
    ∀ κ, (flowBracket P (𝒟.chartIdx k) (𝒟.center k) x y ∈ cutSet 𝒮 k κ) ↔
      σ κ = true := by
  let br := flowBracket P (𝒟.chartIdx k) (𝒟.center k)
  let v := br x y
  have hxM := 𝒮.secDisk_subset_midDisk k hxS
  have hyM := 𝒮.secDisk_subset_midDisk k hyS
  have hxO : x ∈ 𝒟.outerDisk k ∩ Λ := ⟨𝒟.midDisk_subset_outerDisk k hxM.1, hxM.2⟩
  have hyO : y ∈ 𝒟.outerDisk k ∩ Λ := ⟨𝒟.midDisk_subset_outerDisk k hyM.1, hyM.2⟩
  have hvO : v ∈ 𝒟.outerDisk k ∩ Λ :=
    (𝒟.flowBracket_mem_outerDisk_of_mem_midDisk hxM.2 hyM.2 hxM.1 hyM.1).1
  have hxR := 𝒟.dist_center_le_ρBrInner hxO.1
  have hyR := 𝒟.dist_center_le_ρBrInner hyO.1
  have hvR := 𝒟.dist_center_le_ρBrInner hvO.1
  have hxx := B.flowBracket_self_of_mem_transDisk (𝒟.center_mem k) (𝒟.chart_cover k) hxO.2
    (𝒟.outerDisk_subset_rBox k hxO.1) (𝒟.dist_center_le_ρBr hxO.1)
  have hyy := B.flowBracket_self_of_mem_transDisk (𝒟.center_mem k) (𝒟.chart_cover k) hyO.2
    (𝒟.outerDisk_subset_rBox k hyO.1) (𝒟.dist_center_le_ρBr hyO.1)
  have hvx : br v x = x := by
    calc br (br x y) x = br x x :=
          B.flowBracket_left (𝒟.center_mem k) (𝒟.chart_cover k) hxO.2 hyO.2 hxO.2 hxR hyR hxR
      _ = x := hxx
  have hyv : br y v = y := by
    calc br y (br x y) = br y y :=
          B.flowBracket_right (𝒟.center_mem k) (𝒟.chart_cover k) hyO.2 hxO.2 hyO.2 hyR hxR hyR
      _ = y := hyy
  obtain ⟨i₀, hi₀, hxi₀⟩ := Set.mem_iUnion₂.mp hxS
  have hi₀_mid : i₀ ∈ 𝒮.midIdx k := 𝒮.coreIdx_subset_midIdx k hi₀
  have hyi₀ : y ∈ 𝒮.projRect k i₀ :=
    (mem_cutSet_rect 𝒮 hi₀_mid).mp ((hyσ (Sum.inl i₀)).mpr
      ((hxσ (Sum.inl i₀)).mp ((mem_cutSet_rect 𝒮 hi₀_mid).mpr hxi₀)))
  have hvi₀ : v ∈ 𝒮.projRect k i₀ := 𝒮.projRect_bracket_closed hi₀_mid hxi₀ hyi₀
  have hvS : v ∈ 𝒮.secDisk k := Set.mem_iUnion₂.mpr ⟨i₀, hi₀, hvi₀⟩
  have hrect : ∀ j : Fin 𝒮.q, j ∈ 𝒮.midIdx k →
      (v ∈ 𝒮.projRect k j ↔ x ∈ 𝒮.projRect k j) := by
    intro j hj
    constructor
    · intro hvj
      have hyCu : y ∈ cutSet 𝒮 k (Sum.inr (Sum.inr (i₀, j))) :=
        (mem_cutSet_unstable 𝒮 hi₀_mid hj).mpr ⟨hyi₀, v, ⟨hvi₀, hvj⟩, hyv⟩
      have hxCu := (mem_cutSet_unstable 𝒮 hi₀_mid hj).mp
        ((hxσ (Sum.inr (Sum.inr (i₀, j)))).mpr ((hyσ (Sum.inr (Sum.inr (i₀, j)))).mp hyCu))
      obtain ⟨_, q, ⟨_, hqj⟩, hxq⟩ := hxCu
      have hqO := 𝒮.projRect_subset_outerDisk_inter_Lambda hj hqj
      have hvq : br v q = x := by
        calc br (br x y) q = br x q :=
              B.flowBracket_left (𝒟.center_mem k) (𝒟.chart_cover k) hxO.2 hyO.2 hqO.2 hxR hyR
                (𝒟.dist_center_le_ρBrInner hqO.1)
          _ = x := hxq
      rw [← hvq]
      exact 𝒮.projRect_bracket_closed hj hvj hqj
    · intro hxj
      have hyj : y ∈ 𝒮.projRect k j :=
        (mem_cutSet_rect 𝒮 hj).mp ((hyσ (Sum.inl j)).mpr
          ((hxσ (Sum.inl j)).mp ((mem_cutSet_rect 𝒮 hj).mpr hxj)))
      exact 𝒮.projRect_bracket_closed hj hxj hyj
  refine ⟨hvS, fun κ ↦ ?_⟩
  rcases κ with j | ⟨j, j'⟩ | ⟨j, j'⟩
  · rw [← hxσ (Sum.inl j)]
    by_cases hj : j ∈ 𝒮.midIdx k
    · rw [mem_cutSet_rect 𝒮 hj, mem_cutSet_rect 𝒮 hj]; exact hrect j hj
    · rw [cutSet_rect_eq_empty 𝒮 hj]; simp
  · rw [← hxσ (Sum.inr (Sum.inl (j, j')))]
    by_cases hjj : j ∈ 𝒮.midIdx k ∧ j' ∈ 𝒮.midIdx k
    · rw [mem_cutSet_stable 𝒮 hjj.1 hjj.2, mem_cutSet_stable 𝒮 hjj.1 hjj.2]
      refine ⟨fun ⟨hvj, p, hp, hpv⟩ ↦ ?_, fun ⟨hxj, p, hp, hpx⟩ ↦ ?_⟩
      · have hpO := 𝒮.projRect_subset_outerDisk_inter_Lambda hjj.1 hp.1
        have hpR := 𝒟.dist_center_le_ρBrInner hpO.1
        have hvp : br v p = p := (𝒟.flowBracket_eq_right_iff hpO hvO).mp hpv
        refine ⟨(hrect j hjj.1).mp hvj, p, hp, ?_⟩
        calc br p x = br (br v p) x := by rw [hvp]
          _ = br v x := B.flowBracket_left (𝒟.center_mem k) (𝒟.chart_cover k)
                hvO.2 hpO.2 hxO.2 hvR hpR hxR
          _ = x := hvx
      · have hpO := 𝒮.projRect_subset_outerDisk_inter_Lambda hjj.1 hp.1
        have hpR := 𝒟.dist_center_le_ρBrInner hpO.1
        have hxp : br x p = p := (𝒟.flowBracket_eq_right_iff hpO hxO).mp hpx
        refine ⟨(hrect j hjj.1).mpr hxj, p, hp, ?_⟩
        calc br p v = br p y :=
              B.flowBracket_right (𝒟.center_mem k) (𝒟.chart_cover k)
                hpO.2 hxO.2 hyO.2 hpR hxR hyR
          _ = br (br x p) y := by rw [hxp]
          _ = v := B.flowBracket_left (𝒟.center_mem k) (𝒟.chart_cover k) hxO.2 hpO.2 hyO.2
                hxR hpR hyR
    · rw [cutSet_stable_eq_empty 𝒮 hjj]; simp
  · rw [← hyσ (Sum.inr (Sum.inr (j, j')))]
    by_cases hjj : j ∈ 𝒮.midIdx k ∧ j' ∈ 𝒮.midIdx k
    · rw [mem_cutSet_unstable 𝒮 hjj.1 hjj.2, mem_cutSet_unstable 𝒮 hjj.1 hjj.2]
      have hrectY : v ∈ 𝒮.projRect k j ↔ y ∈ 𝒮.projRect k j := by
        rw [hrect j hjj.1, ← mem_cutSet_rect 𝒮 hjj.1, hxσ (Sum.inl j), ← hyσ (Sum.inl j),
          mem_cutSet_rect 𝒮 hjj.1]
      refine ⟨fun ⟨hvj, q, hq, hvq⟩ ↦ ?_, fun ⟨hyj, q, hq, hyq⟩ ↦ ?_⟩
      · have hqO := 𝒮.projRect_subset_outerDisk_inter_Lambda hjj.1 hq.1
        have hqR := 𝒟.dist_center_le_ρBrInner hqO.1
        have hqv : br q v = q := (𝒟.flowBracket_eq_left_iff hvO hqO).mp hvq
        refine ⟨hrectY.mp hvj, q, hq, ?_⟩
        calc br y q = br y (br q v) := by rw [hqv]
          _ = br y v := B.flowBracket_right (𝒟.center_mem k) (𝒟.chart_cover k)
                hyO.2 hqO.2 hvO.2 hyR hqR hvR
          _ = y := hyv
      · have hqO := 𝒮.projRect_subset_outerDisk_inter_Lambda hjj.1 hq.1
        have hqR := 𝒟.dist_center_le_ρBrInner hqO.1
        have hqy : br q y = q := (𝒟.flowBracket_eq_left_iff hyO hqO).mp hyq
        refine ⟨hrectY.mpr hyj, q, hq, ?_⟩
        calc br v q = br x q :=
              B.flowBracket_left (𝒟.center_mem k) (𝒟.chart_cover k)
                hxO.2 hyO.2 hqO.2 hxR hyR hqR
          _ = br x (br q y) := by rw [hqy]
          _ = v := B.flowBracket_right (𝒟.center_mem k) (𝒟.chart_cover k) hxO.2 hqO.2 hyO.2
                hxR hqR hyR
    · rw [cutSet_unstable_eq_empty 𝒮 hjj]; simp

/-- Every signature cell `sigCell 𝒮 k σ` is closed under the local flow bracket on disk `k`. -/
public lemma sigCell_bracket_closed
    (𝒮 : StepShadowCover 𝒟) {k : Fin 𝒟.count} {σ : CutKey 𝒮 → Bool}
    {x y : M} (hx : x ∈ sigCell 𝒮 k σ) (hy : y ∈ sigCell 𝒮 k σ) :
    flowBracket P (𝒟.chartIdx k) (𝒟.center k) x y ∈ sigCell 𝒮 k σ := by
  have hsig := sig_flowBracket_of_same_sig 𝒮 hx.1.1 hy.1.1 hx.2 hy.2
  refine ⟨⟨hsig.1, ?_⟩, hsig.2⟩
  let D := ↥(𝒟.outerDisk k ∩ Λ)
  have hxM := 𝒮.secDisk_subset_midDisk k hx.1.1
  have hyM := 𝒮.secDisk_subset_midDisk k hy.1.1
  have hvM := 𝒮.secDisk_subset_midDisk k hsig.1
  have hvO : flowBracket P (𝒟.chartIdx k) (𝒟.center k) x y ∈ 𝒟.outerDisk k ∩ Λ :=
    ⟨𝒟.midDisk_subset_outerDisk k hvM.1, hvM.2⟩
  have hxO : x ∈ 𝒟.outerDisk k ∩ Λ := ⟨𝒟.midDisk_subset_outerDisk k hxM.1, hxM.2⟩
  have hyO : y ∈ 𝒟.outerDisk k ∩ Λ := ⟨𝒟.midDisk_subset_outerDisk k hyM.1, hyM.2⟩
  have huc := Metric.uniformContinuousOn_iff.mp
    (B.uniformContinuousOn_flowBracket (𝒟.center_mem k) (𝒟.chart_cover k))
  have hDsub : (𝒟.outerDisk k ∩ Λ) ⊆ Λ ∩ Metric.closedBall (𝒟.center k) B.ρBr :=
    fun _ hz ↦ ⟨hz.2, 𝒟.dist_center_le_ρBr hz.1⟩
  have hcontL :
      Continuous (fun z : D ↦ flowBracket P (𝒟.chartIdx k) (𝒟.center k) z.1 x) := by
    rw [Metric.continuous_iff]
    intro z₀ ε hε
    obtain ⟨δ, hδ, hlip⟩ := huc ε hε
    refine ⟨δ, hδ, fun z hz ↦ ?_⟩
    rw [Subtype.dist_eq] at hz
    exact hlip (z.1, x) ⟨hDsub z.2, hDsub hxO⟩ (z₀.1, x) ⟨hDsub z₀.2, hDsub hxO⟩
      (by rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hz)
  have hcontR :
      Continuous (fun z : D ↦ flowBracket P (𝒟.chartIdx k) (𝒟.center k) y z.1) := by
    rw [Metric.continuous_iff]
    intro z₀ ε hε
    obtain ⟨δ, hδ, hlip⟩ := huc ε hε
    refine ⟨δ, hδ, fun z hz ↦ ?_⟩
    rw [Subtype.dist_eq] at hz
    exact hlip (y, z.1) ⟨hDsub hyO, hDsub z.2⟩ (y, z₀.1) ⟨hDsub hyO, hDsub z₀.2⟩
      (by rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hz)
  obtain ⟨Wcell, hWcell_o, hWcell_eq⟩ := isOpen_sigCell 𝒮 k σ
  obtain ⟨Wmid, hWmid_o, hWmid_eq⟩ := isOpen_transDiskOpen_in_outerDisk 𝒟 k
    (div_le_self (𝒟.rad_pos k).le (le_trans (by norm_num) (four_le_bracketFac B)))
  let N : Set D := ((Subtype.val : D → M) ⁻¹' Wmid) ∩
    ((fun z : D ↦ flowBracket P (𝒟.chartIdx k) (𝒟.center k) z.1 x) ⁻¹' Wcell) ∩
    ((fun z : D ↦ flowBracket P (𝒟.chartIdx k) (𝒟.center k) y z.1) ⁻¹' Wcell)
  have hNo : IsOpen N :=
    ((hWmid_o.preimage continuous_subtype_val).inter (hWcell_o.preimage hcontL)).inter
      (hWcell_o.preimage hcontR)
  have hvx : flowBracket P (𝒟.chartIdx k) (𝒟.center k)
      (flowBracket P (𝒟.chartIdx k) (𝒟.center k) x y) x = x := by
    rw [B.flowBracket_left (𝒟.center_mem k) (𝒟.chart_cover k) hxO.2 hyO.2 hxO.2
      (𝒟.dist_center_le_ρBrInner hxO.1) (𝒟.dist_center_le_ρBrInner hyO.1)
      (𝒟.dist_center_le_ρBrInner hxO.1)]
    exact B.flowBracket_self_of_mem_transDisk (𝒟.center_mem k) (𝒟.chart_cover k) hxO.2
      (𝒟.outerDisk_subset_rBox k hxO.1) (𝒟.dist_center_le_ρBr hxO.1)
  have hyv : flowBracket P (𝒟.chartIdx k) (𝒟.center k) y
      (flowBracket P (𝒟.chartIdx k) (𝒟.center k) x y) = y := by
    rw [B.flowBracket_right (𝒟.center_mem k) (𝒟.chart_cover k) hyO.2 hxO.2 hyO.2
      (𝒟.dist_center_le_ρBrInner hyO.1) (𝒟.dist_center_le_ρBrInner hxO.1)
      (𝒟.dist_center_le_ρBrInner hyO.1)]
    exact B.flowBracket_self_of_mem_transDisk (𝒟.center_mem k) (𝒟.chart_cover k) hyO.2
      (𝒟.outerDisk_subset_rBox k hyO.1) (𝒟.dist_center_le_ρBr hyO.1)
  have hvN : (⟨flowBracket P (𝒟.chartIdx k) (𝒟.center k) x y, hvO⟩ : D) ∈ N := by
    have h1 : flowBracket P (𝒟.chartIdx k) (𝒟.center k) x y ∈
        Wmid ∩ (𝒟.outerDisk k ∩ Λ) := by
      rw [← hWmid_eq]; exact ⟨secDisk_subset_midOpen 𝒮 k hsig.1, hvO.2⟩
    have h2 : x ∈ Wcell ∩ (𝒟.outerDisk k ∩ Λ) := by rw [← hWcell_eq]; exact hx
    have h3 : y ∈ Wcell ∩ (𝒟.outerDisk k ∩ Λ) := by rw [← hWcell_eq]; exact hy
    refine ⟨⟨h1.1, ?_⟩, ?_⟩
    · change flowBracket P (𝒟.chartIdx k) (𝒟.center k)
        (flowBracket P (𝒟.chartIdx k) (𝒟.center k) x y) x ∈ Wcell
      rw [hvx]; exact h2.1
    · change flowBracket P (𝒟.chartIdx k) (𝒟.center k) y
        (flowBracket P (𝒟.chartIdx k) (𝒟.center k) x y) ∈ Wcell
      rw [hyv]; exact h3.1
  have hN_sig : ∀ z ∈ N, ∀ κ,
      (z.1 ∈ cutSet 𝒮 k κ) ↔ σ κ = true := fun z hz κ ↦ by
    have hzmid_open : z.1 ∈ transDiskOpen h 𝒜 (𝒟.chartIdx k) (𝒟.center k)
        (𝒟.rad k / bracketFac B) ∩ Λ := by
      rw [hWmid_eq]; exact ⟨hz.1.1, z.2⟩
    have hzM : z.1 ∈ 𝒟.midDisk k :=
      transDiskOpen_subset_transDisk h 𝒜 _ _ _ hzmid_open.1
    have hzx_cell :
        flowBracket P (𝒟.chartIdx k) (𝒟.center k) z.1 x ∈ sigCell 𝒮 k σ := by
      rw [hWcell_eq]
      exact ⟨hz.1.2, (𝒟.flowBracket_mem_outerDisk_of_mem_midDisk z.2.2 hxM.2 hzM hxM.1).1⟩
    have hyz_cell :
        flowBracket P (𝒟.chartIdx k) (𝒟.center k) y z.1 ∈ sigCell 𝒮 k σ := by
      rw [hWcell_eq]
      exact ⟨hz.2, (𝒟.flowBracket_mem_outerDisk_of_mem_midDisk hyM.2 z.2.2 hyM.1 hzM).1⟩
    have hbr_z : flowBracket P (𝒟.chartIdx k) (𝒟.center k)
        (flowBracket P (𝒟.chartIdx k) (𝒟.center k) z.1 x)
        (flowBracket P (𝒟.chartIdx k) (𝒟.center k) y z.1) = z.1 := by
      have hzR := 𝒟.dist_center_le_ρBrInner z.2.1
      have hxR := 𝒟.dist_center_le_ρBrInner hxO.1
      have hyR := 𝒟.dist_center_le_ρBrInner hyO.1
      have hyzO := (𝒟.flowBracket_mem_outerDisk_of_mem_midDisk hyM.2 z.2.2 hyM.1 hzM).1
      rw [B.flowBracket_left (𝒟.center_mem k) (𝒟.chart_cover k) z.2.2 hxO.2 hyzO.2 hzR hxR
            (𝒟.dist_center_le_ρBrInner hyzO.1),
          B.flowBracket_right (𝒟.center_mem k) (𝒟.chart_cover k)
            z.2.2 hyO.2 z.2.2 hzR hyR hzR]
      exact B.flowBracket_self_of_mem_transDisk (𝒟.center_mem k) (𝒟.chart_cover k) z.2.2
        (𝒟.outerDisk_subset_rBox k z.2.1) (𝒟.dist_center_le_ρBr z.2.1)
    have hs := (sig_flowBracket_of_same_sig 𝒮 hzx_cell.1.1 hyz_cell.1.1
      hzx_cell.2 hyz_cell.2).2 κ
    rw [hbr_z] at hs
    exact hs
  intro hbad
  obtain ⟨κ, ⟨z, hzf, hzv⟩⟩ := Set.mem_iUnion.mp hbad
  have hzeq : z = ⟨flowBracket P (𝒟.chartIdx k) (𝒟.center k) x y, hvO⟩ := Subtype.ext hzv
  have hvf : (⟨flowBracket P (𝒟.chartIdx k) (𝒟.center k) x y, hvO⟩ : D) ∈
      frontier ((Subtype.val : D → M) ⁻¹' cutSet 𝒮 k κ) := hzeq ▸ hzf
  cases hσκ : σ κ with
  | true =>
    have hsub : N ⊆ (Subtype.val : D → M) ⁻¹' cutSet 𝒮 k κ := fun u hu ↦
      (hN_sig u hu κ).mpr hσκ
    exact hvf.2 (mem_interior.mpr ⟨N, hsub, hNo, hvN⟩)
  | false =>
    have hsub : N ⊆ ((Subtype.val : D → M) ⁻¹' cutSet 𝒮 k κ)ᶜ := fun u hu hmem ↦ by
      have := (hN_sig u hu κ).mp hmem; rw [hσκ] at this; exact Bool.noConfusion this
    have hcl : IsClosed ((Subtype.val : D → M) ⁻¹' cutSet 𝒮 k κ) :=
      (isCompact_cutSet 𝒮 k κ).isClosed.preimage continuous_subtype_val
    exact hsub hvN (hcl.closure_eq ▸ hvf.1)

/-- Closure of a bracket-closed subset of `𝒟.midDisk k ∩ Λ` is bracket-closed. -/
public lemma closure_bracket_closed
    (𝒟 : CrossSectionFamily B) {k : Fin 𝒟.count} {A : Set M}
    (hAsub : A ⊆ 𝒟.midDisk k ∩ Λ)
    (hAbr : ∀ x ∈ A, ∀ y ∈ A, flowBracket P (𝒟.chartIdx k) (𝒟.center k) x y ∈ A)
    {x y : M} (hx : x ∈ closure A) (hy : y ∈ closure A) :
    flowBracket P (𝒟.chartIdx k) (𝒟.center k) x y ∈ closure A := by
  have hmid_cl : IsClosed (𝒟.midDisk k ∩ Λ) :=
    ((𝒟.isCompact_midDisk k).inter_right h.2.1.isClosed).isClosed
  have hcl_sub : closure A ⊆ Λ ∩ Metric.closedBall (𝒟.center k) B.ρBr := fun z hz ↦
    let h1 := closure_minimal hAsub hmid_cl hz
    ⟨h1.2, 𝒟.dist_center_le_ρBr (𝒟.midDisk_subset_outerDisk k h1.1)⟩
  have huc := Metric.uniformContinuousOn_iff.mp
    (B.uniformContinuousOn_flowBracket (𝒟.center_mem k) (𝒟.chart_cover k))
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ, hlip⟩ := huc ε hε
  obtain ⟨u, huA, hxu⟩ := Metric.mem_closure_iff.mp hx δ hδ
  obtain ⟨v, hvA, hyv⟩ := Metric.mem_closure_iff.mp hy δ hδ
  refine ⟨flowBracket P (𝒟.chartIdx k) (𝒟.center k) u v, hAbr u huA v hvA, ?_⟩
  exact hlip (x, y) ⟨hcl_sub hx, hcl_sub hy⟩
    (u, v) ⟨hcl_sub (subset_closure huA), hcl_sub (subset_closure hvA)⟩
    (by rw [Prod.dist_eq, max_lt_iff]; exact ⟨hxu, hyv⟩)

end OpenBracketClosure

/-! ### 4. Baire Density of Full Orbits Avoiding the Cut Set -/

section BaireOrbitCore

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}
  {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
  {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} {B : FlowBracketParams P}
  {𝒟 : CrossSectionFamily B}

/-- Baire density in `↥Λ` of points whose entire two-sided flow orbit avoids
`⋃ k, badDisk 𝒮 k`. -/
public theorem dense_full_orbit_core_badDisk (𝒮 : StepShadowCover 𝒟) :
    Dense {x : Λ | ∀ t : ℝ, φ t x.1 ∉ ⋃ k : Fin 𝒟.count, badDisk 𝒮 k} := by
  have : CompleteSpace ↥Λ := h.2.1.isComplete.completeSpace_coe
  let ε : ℝ := 𝒟.τD / 2
  have hε_pos : 0 < ε := half_pos 𝒟.τD_pos
  let K : ℤ × Fin 𝒟.count → Set ↥Λ := fun nk ↦
    Subtype.val ⁻¹' (⋃ s ∈ Set.Icc ((nk.1 : ℝ) * ε) (((nk.1 : ℝ) + 1) * ε),
      (fun y ↦ φ s y) '' badDisk 𝒮 nk.2)
  have hK_cl : ∀ nk, IsClosed (K nk) := fun ⟨n, k⟩ ↦ by
    have hcomp : IsCompact (Set.Icc ((n : ℝ) * ε) (((n : ℝ) + 1) * ε) ×ˢ badDisk 𝒮 k) :=
      isCompact_Icc.prod (isCompact_badDisk 𝒮 k)
    have himg : (⋃ s ∈ Set.Icc ((n : ℝ) * ε) (((n : ℝ) + 1) * ε),
        (fun y ↦ φ s y) '' badDisk 𝒮 k) =
        (fun p : ℝ × M ↦ φ p.1 p.2) ''
          (Set.Icc ((n : ℝ) * ε) (((n : ℝ) + 1) * ε) ×ˢ badDisk 𝒮 k) := by
      ext x; simp only [Set.mem_iUnion, Set.mem_image, Prod.exists, Set.mem_prod]
      exact ⟨fun ⟨s, hs, y, hy, heq⟩ ↦ ⟨s, y, ⟨hs, hy⟩, heq⟩,
        fun ⟨s, y, ⟨hs, hy⟩, heq⟩ ↦ ⟨s, hs, y, hy, heq⟩⟩
    exact (himg ▸ hcomp.image h.1.contMDiff.continuous).isClosed.preimage continuous_subtype_val
  have hK_dense : ∀ nk, Dense (K nk)ᶜ := fun ⟨n, k⟩ ↦ by
    rw [dense_iff_inter_open]
    intro U hUo ⟨x₀, hx₀U⟩
    by_contra hnone
    have hsub : U ⊆ K (n, k) := fun x hx ↦ by
      by_contra hnot
      exact hnone ⟨x, hx, hnot⟩
    obtain ⟨W, hWo, hWpre⟩ := isOpen_induced_iff.mp hUo
    have hx₀K : x₀ ∈ K (n, k) := hsub hx₀U
    obtain ⟨s₀, hs₀, y₀, hy₀_bad, hφs₀⟩ := Set.mem_iUnion₂.mp hx₀K
    have hy₀M := 𝒮.secDisk_subset_midDisk k hy₀_bad.1
    have hy₀O : y₀ ∈ 𝒟.outerDisk k ∩ Λ :=
      ⟨𝒟.midDisk_subset_outerDisk k hy₀M.1, hy₀M.2⟩
    obtain ⟨Whalf, hWhalf_o, hWhalf_eq⟩ := isOpen_transDiskOpen_in_outerDisk 𝒟 k
      (half_le_self (𝒟.rad_pos k).le)
    let D := ↥(𝒟.outerDisk k ∩ Λ)
    let V : Set D := (Subtype.val : D → M) ⁻¹' (((⇑(φ s₀)) ⁻¹' W) ∩ Whalf)
    have hVo : IsOpen V :=
      ((hWo.preimage (φ s₀).continuous).inter hWhalf_o).preimage continuous_subtype_val
    have hy₀W : φ s₀ y₀ ∈ W := by
      have : x₀ ∈ (Subtype.val : ↥Λ → M) ⁻¹' W := by rw [hWpre]; exact hx₀U
      simpa only [Set.mem_preimage, hφs₀] using this
    have hy₀Whalf : y₀ ∈ Whalf := by
      have : y₀ ∈ Whalf ∩ (𝒟.outerDisk k ∩ Λ) := by
        rw [← hWhalf_eq]; exact ⟨midDisk_subset_halfOpen 𝒟 k hy₀M.1, hy₀O.2⟩
      exact this.1
    have hy₀V : (⟨y₀, hy₀O⟩ : D) ∈ V := ⟨hy₀W, hy₀Whalf⟩
    have hVsub : V ⊆ (Subtype.val : D → M) ⁻¹' rawBadDisk 𝒮 k := fun y hyV ↦ by
      have hφy_mem : (⟨φ s₀ y.1, h.mem_of_flow s₀ y.2.2⟩ : ↥Λ) ∈ U := by
        rw [← hWpre]; exact hyV.1
      have hφyK : (⟨φ s₀ y.1, h.mem_of_flow s₀ y.2.2⟩ : ↥Λ) ∈ K (n, k) :=
        hsub hφy_mem
      obtain ⟨s₁, hs₁, y₁, hy₁_bad, hφs₁⟩ := Set.mem_iUnion₂.mp hφyK
      dsimp only at hφs₁
      have hy₁O : y₁ ∈ 𝒟.outerDisk k :=
        𝒟.midDisk_subset_outerDisk k (𝒮.secDisk_subset_midDisk k hy₁_bad.1).1
      have hdiff : |s₀ - s₁| ≤ 𝒟.τD := by
        rw [abs_le]
        exact ⟨by dsimp only [ε] at hs₀ hs₁; linarith [hs₀.1, hs₁.2, 𝒟.τD_pos],
          by dsimp only [ε] at hs₀ hs₁; linarith [hs₀.2, hs₁.1, 𝒟.τD_pos]⟩
      have hshift : φ (s₀ - s₁) y.1 = y₁ := by
        rw [sub_eq_add_neg, add_comm, h.1.add_apply, ← hφs₁, ← h.1.add_apply,
          neg_add_cancel, h.1.zero_apply]
      have hs_eq := (𝒟.return_sep k k y.1 y.2.1 (s₀ - s₁) hdiff (hshift.symm ▸ hy₁O)).2
      have hyeq : y.1 = y₁ := by
        rw [← hshift, hs_eq, h.1.zero_apply]
      change y.1 ∈ rawBadDisk 𝒮 k
      rw [hyeq]; exact hy₁_bad.2
    have hy₀_int : (⟨y₀, hy₀O⟩ : D) ∈
        interior ((Subtype.val : D → M) ⁻¹' rawBadDisk 𝒮 k) :=
      mem_interior.mpr ⟨V, hVsub, hVo, hy₀V⟩
    rw [empty_interior_rawBadDisk 𝒮 k] at hy₀_int
    exact hy₀_int
  have hbaire : Dense (⋂ nk : ℤ × Fin 𝒟.count, (K nk)ᶜ) :=
    dense_iInter_of_isOpen (fun nk ↦ (hK_cl nk).isOpen_compl) hK_dense
  refine hbaire.mono ?_
  intro x hx t hbad
  obtain ⟨k, hbk⟩ := Set.mem_iUnion.mp hbad
  let n : ℤ := ⌊-t / ε⌋
  have hlo : (n : ℝ) * ε ≤ -t := (le_div_iff₀ hε_pos).mp (Int.floor_le (-t / ε))
  have hhi : -t ≤ ((n : ℝ) + 1) * ε :=
    le_of_lt ((div_lt_iff₀ hε_pos).mp (Int.lt_floor_add_one (-t / ε)))
  have hxK : x ∈ K (n, k) :=
    Set.mem_iUnion₂.mpr ⟨-t, ⟨hlo, hhi⟩, φ t x.1, hbk, by
      dsimp only; rw [← h.1.add_apply, neg_add_cancel, h.1.zero_apply]⟩
  exact Set.mem_iInter.mp hx (n, k) hxK

end BaireOrbitCore

end Dynamics
