module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.MarkovCells

/-!
# Forward and Backward Markov Invariance for Signature Cells

Proves Bowen's (1973, §3–4) forward and backward Markov invariance for the first-return maps on
`markovSecSet 𝒮` across open signature cells `sigCell 𝒮 k σ`:

1. Metric continuity helpers `continuous_br_left` and `continuous_br_right` on
   `𝒟.outerDisk k ∩ Λ` via uniform continuity of `flowBracket`.
2. `forward_markov_sigCell`: pushing a local stable fiber forward under `firstRetMap` preserves
   signature cells and local stable fibers.
3. `backward_markov_sigCell`: pulling a local unstable fiber backward under `firstRetMapBack`
   preserves signature cells and local unstable fibers.
-/

open Bundle Filter Manifold Metric Set Topology
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology

namespace Dynamics

/-! ### 1. Local Bracket Continuity on Transverse Disks -/

section BracketContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}
  {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
  {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} {B : FlowBracketParams P}
  {𝒟 : CrossSectionFamily B}

/-- Metric continuity of `z ↦ [z, y]_k` on `𝒟.outerDisk k ∩ Λ` via uniform continuity,
avoiding product-topology unification overhead. -/
public lemma continuous_br_left (𝒟 : CrossSectionFamily B) (k : Fin 𝒟.count)
    {y : M} (hy : y ∈ 𝒟.outerDisk k ∩ Λ) :
    Continuous (fun z : ↥(𝒟.outerDisk k ∩ Λ) ↦
      flowBracket P (𝒟.chartIdx k) (𝒟.center k) z.1 y) := by
  have hunif := Metric.uniformContinuousOn_iff.mp
    (B.uniformContinuousOn_flowBracket (𝒟.center_mem k) (𝒟.chart_cover k))
  have hDsub : (𝒟.outerDisk k ∩ Λ) ⊆ Λ ∩ Metric.closedBall (𝒟.center k) B.ρBr :=
    fun _ hw ↦ ⟨hw.2, 𝒟.dist_center_le_ρBr hw.1⟩
  refine Metric.continuous_iff.mpr fun z₀ ε hε ↦ ?_
  obtain ⟨δ, hδ, hlip⟩ := hunif ε hε
  refine ⟨δ, hδ, fun z hz ↦ hlip (z.1, y) ⟨hDsub z.2, hDsub hy⟩
    (z₀.1, y) ⟨hDsub z₀.2, hDsub hy⟩ ?_⟩
  rw [Subtype.dist_eq] at hz
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hz

/-- Metric continuity of `z ↦ [x, z]_k` on `𝒟.outerDisk k ∩ Λ` via uniform continuity. -/
public lemma continuous_br_right (𝒟 : CrossSectionFamily B) (k : Fin 𝒟.count)
    {x : M} (hx : x ∈ 𝒟.outerDisk k ∩ Λ) :
    Continuous (fun z : ↥(𝒟.outerDisk k ∩ Λ) ↦
      flowBracket P (𝒟.chartIdx k) (𝒟.center k) x z.1) := by
  have hunif := Metric.uniformContinuousOn_iff.mp
    (B.uniformContinuousOn_flowBracket (𝒟.center_mem k) (𝒟.chart_cover k))
  have hDsub : (𝒟.outerDisk k ∩ Λ) ⊆ Λ ∩ Metric.closedBall (𝒟.center k) B.ρBr :=
    fun _ hw ↦ ⟨hw.2, 𝒟.dist_center_le_ρBr hw.1⟩
  refine Metric.continuous_iff.mpr fun z₀ ε hε ↦ ?_
  obtain ⟨δ, hδ, hlip⟩ := hunif ε hε
  refine ⟨δ, hδ, fun z hz ↦ hlip (x, z.1) ⟨hDsub hx, hDsub z.2⟩
    (x, z₀.1) ⟨hDsub hx, hDsub z₀.2⟩ ?_⟩
  rw [Subtype.dist_eq] at hz
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hz

end BracketContinuity

/-! ### 2. Forward Markov Property for Signature Cells -/

section ForwardMarkov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}
  {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
  {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} {B : FlowBracketParams P}
  {𝒟 : CrossSectionFamily B}

/-- One-way forward signature transfer along a local stable fiber. -/
private lemma forward_sig_imp
    (𝒮 : StepShadowCover 𝒟) {k l : Fin 𝒟.count}
    {x z : M} {t t_z : ℝ}
    (hxS : x ∈ 𝒮.secDisk k) (hzS : z ∈ 𝒮.secDisk k)
    (hsig : ∀ κ, x ∈ cutSet 𝒮 k κ ↔ z ∈ cutSet 𝒮 k κ)
    (hbr : flowBracket P (𝒟.chartIdx k) (𝒟.center k) x z = z)
    (ht : t ∈ Set.Ioo (5 * 𝒟.τD / 8) (15 * 𝒟.α / 32))
    (htz_close : |t_z - t| < 𝒟.τD / 80)
    (hφxO : φ t x ∈ 𝒟.outerDisk l ∩ Λ) (hφzO : φ t_z z ∈ 𝒟.outerDisk l ∩ Λ)
    (hbr' : flowBracket P (𝒟.chartIdx l) (𝒟.center l) (φ t x) (φ t_z z) = φ t_z z)
    (κ : CutKey 𝒮) (hκ : φ t x ∈ cutSet 𝒮 l κ) :
    φ t_z z ∈ cutSet 𝒮 l κ := by
  have hxM := 𝒮.secDisk_subset_midDisk k hxS
  have hzM := 𝒮.secDisk_subset_midDisk k hzS
  have ht_win : t ∈ Set.Ioo (𝒟.τD / 2) (𝒟.α / 2) :=
    ⟨by linarith [ht.1, 𝒟.τD_pos], by linarith [ht.2, 𝒟.α_pos]⟩
  have hrect_imp : ∀ j : Fin 𝒮.q, j ∈ 𝒮.midIdx l →
      φ t x ∈ 𝒮.projRect l j → φ t_z z ∈ 𝒮.projRect l j := by
    intro j hj hφxj
    obtain ⟨m, i, w, hm, hi, hw0, hwm, hx_eq, _, ht_eq⟩ :=
      𝒮.exists_forward_pullback hj hxM ht_win hφxj
    have hxi : x ∈ 𝒮.projRect k i := ⟨𝒮.shadow w, ⟨w, hw0, rfl⟩, hx_eq.symm⟩
    have hzi : z ∈ 𝒮.projRect k i := (mem_cutSet_rect 𝒮 hi).mp
      ((hsig (Sum.inl i)).mp ((mem_cutSet_rect 𝒮 hi).mpr hxi))
    obtain ⟨t', ht'_close, hφt'z, _⟩ :=
      𝒮.forward_push_stable_of_witness hi hj hm hw0 hwm hx_eq ht_eq hzi hbr
    have hφt'O := 𝒮.projRect_subset_outerDisk_inter_Lambda hj hφt'z
    have hdiff_le : |t' - t_z| ≤ 𝒟.τD := by
      have htri := abs_sub (t' - t) (t_z - t)
      rw [sub_sub_sub_cancel_right] at htri
      linarith [𝒟.τD_pos]
    have hshift : φ (t' - t_z) (φ t_z z) = φ t' z := by
      rw [← h.1.add_apply, sub_add_cancel]
    have hsep := (𝒟.return_sep l l (φ t_z z) hφzO.1 (t' - t_z) hdiff_le
      (hshift.symm ▸ hφt'O.1)).2
    have hteq : t' = t_z := sub_eq_zero.mp hsep
    rwa [← hteq]
  rcases κ with j | ⟨j, j'⟩ | ⟨j, j'⟩
  · by_cases hj : j ∈ 𝒮.midIdx l
    · exact (mem_cutSet_rect 𝒮 hj).mpr (hrect_imp j hj ((mem_cutSet_rect 𝒮 hj).mp hκ))
    · rw [cutSet_rect_eq_empty 𝒮 hj] at hκ; exact hκ.elim
  · by_cases hjj : j ∈ 𝒮.midIdx l ∧ j' ∈ 𝒮.midIdx l
    · obtain ⟨hφxj, v, hv, hvy⟩ := (mem_cutSet_stable 𝒮 hjj.1 hjj.2).mp hκ
      have hvO := 𝒮.projRect_subset_outerDisk_inter_Lambda hjj.1 hv.1
      have hyv : flowBracket P (𝒟.chartIdx l) (𝒟.center l) (φ t x) v = v :=
        (𝒟.flowBracket_eq_right_iff hvO hφxO).mp hvy
      refine (mem_cutSet_stable 𝒮 hjj.1 hjj.2).mpr ⟨hrect_imp j hjj.1 hφxj, v, hv, ?_⟩
      calc flowBracket P (𝒟.chartIdx l) (𝒟.center l) v (φ t_z z)
          = flowBracket P (𝒟.chartIdx l) (𝒟.center l)
              (flowBracket P (𝒟.chartIdx l) (𝒟.center l) (φ t x) v) (φ t_z z) := by rw [hyv]
        _ = flowBracket P (𝒟.chartIdx l) (𝒟.center l) (φ t x) (φ t_z z) :=
            B.flowBracket_left (𝒟.center_mem l) (𝒟.chart_cover l) hφxO.2 hvO.2 hφzO.2
              (𝒟.dist_center_le_ρBrInner hφxO.1) (𝒟.dist_center_le_ρBrInner hvO.1)
              (𝒟.dist_center_le_ρBrInner hφzO.1)
        _ = φ t_z z := hbr'
    · rw [cutSet_stable_eq_empty 𝒮 hjj] at hκ; exact hκ.elim
  · by_cases hjj : j ∈ 𝒮.midIdx l ∧ j' ∈ 𝒮.midIdx l
    · obtain ⟨hφxj, v, hv, hyv⟩ := (mem_cutSet_unstable 𝒮 hjj.1 hjj.2).mp hκ
      have hvO := 𝒮.projRect_subset_outerDisk_inter_Lambda hjj.1 hv.1
      have hvy : flowBracket P (𝒟.chartIdx l) (𝒟.center l) v (φ t x) = v :=
        (𝒟.flowBracket_eq_left_iff hφxO hvO).mp hyv
      obtain ⟨m, i, w, hm, hi, hw0, hwm, hx_eq, _, ht_eq⟩ :=
        𝒮.exists_forward_pullback hjj.1 hxM ht_win hφxj
      obtain ⟨u, hui, t_v, htv_close, hφtv_u, hxu, _⟩ :=
        𝒮.forward_pullback_unstable_of_witness hi hjj.1 hm hw0 hwm hx_eq ht_eq hv.1 hvy
      have hxi : x ∈ 𝒮.projRect k i := ⟨𝒮.shadow w, ⟨w, hw0, rfl⟩, hx_eq.symm⟩
      have huO := 𝒮.projRect_subset_outerDisk_inter_Lambda hi hui
      have huM : u ∈ 𝒟.midDisk k ∩ Λ :=
        ⟨𝒮.mem_midDisk_of_mem_projRect_inter_secDisk hi hxS hxi hui, huO.2⟩
      have htv_win : t_v ∈ Set.Ioo (𝒟.τD / 2) (𝒟.α / 2) := by
        have h1 := abs_lt.mp htv_close
        exact ⟨by linarith [ht.1, 𝒟.τD_pos], by linarith [ht.2, 𝒟.τD_le, 𝒟.α_pos]⟩
      obtain ⟨m', i', w', hm', hi', hw'0, hw'm', hu_eq, _, htv_eq⟩ :=
        𝒮.exists_forward_pullback hjj.2 huM htv_win (hφtv_u.symm ▸ hv.2)
      have hui' : u ∈ 𝒮.projRect k i' := ⟨𝒮.shadow w', ⟨w', hw'0, rfl⟩, hu_eq.symm⟩
      have hzCu := (hsig (Sum.inr (Sum.inr (i, i')))).mp
        ((mem_cutSet_unstable 𝒮 hi hi').mpr ⟨hxi, u, ⟨hui, hui'⟩, hxu⟩)
      obtain ⟨_, u', ⟨hu'i, hu'i'⟩, hzu'⟩ := (mem_cutSet_unstable 𝒮 hi hi').mp hzCu
      have hu'O := 𝒮.projRect_subset_outerDisk_inter_Lambda hi hu'i
      have hzO : z ∈ 𝒟.outerDisk k ∩ Λ := ⟨𝒟.midDisk_subset_outerDisk k hzM.1, hzM.2⟩
      have hu'z : flowBracket P (𝒟.chartIdx k) (𝒟.center k) u' z = u' :=
        (𝒟.flowBracket_eq_left_iff hzO hu'O).mp hzu'
      let u'' := flowBracket P (𝒟.chartIdx k) (𝒟.center k) u u'
      have hu''_i' : u'' ∈ 𝒮.projRect k i' := 𝒮.projRect_bracket_closed hi' hui' hu'i'
      have hu_u'' : flowBracket P (𝒟.chartIdx k) (𝒟.center k) u u'' = u'' :=
        B.flowBracket_right (𝒟.center_mem k) (𝒟.chart_cover k) huO.2 huO.2 hu'O.2
          (𝒟.dist_center_le_ρBrInner huO.1) (𝒟.dist_center_le_ρBrInner huO.1)
          (𝒟.dist_center_le_ρBrInner hu'O.1)
      have hu''_eq : u'' = flowBracket P (𝒟.chartIdx k) (𝒟.center k) u z := by
        dsimp only [u'']; rw [← hu'z]
        exact B.flowBracket_right (𝒟.center_mem k) (𝒟.chart_cover k) huO.2 hu'O.2 hzO.2
          (𝒟.dist_center_le_ρBrInner huO.1) (𝒟.dist_center_le_ρBrInner hu'O.1)
          (𝒟.dist_center_le_ρBrInner hzO.1)
      obtain ⟨t'', ht''_close, hv''_j', _⟩ :=
        𝒮.forward_push_stable_of_witness hi' hjj.2 hm' hw'0 hw'm' hu_eq htv_eq hu''_i' hu_u''
      let v'' := φ t'' u''
      have hv''O := 𝒮.projRect_subset_outerDisk_inter_Lambda hjj.2 hv''_j'
      have htv_icc : t_v ∈ Set.Icc (-1 : ℝ) 1 := by
        have hα1 : 𝒟.α ≤ 1 / 4 := 𝒟.α_le.trans (min_le_left _ _)
        exact ⟨by linarith [htv_win.1, 𝒟.τD_pos], by linarith [htv_win.2, hα1]⟩
      have htv_tz : |t_v - t_z| ≤ B.τBr := by
        have htri := abs_sub (t_v - t) (t_z - t)
        rw [sub_sub_sub_cancel_right] at htri
        exact (by linarith : |t_v - t_z| ≤ 𝒟.τD / 40).trans (tauD_div_40_le_τBr 𝒟)
      have htv_t'' : |t_v - t''| ≤ P.rBox / (4 * max P.BCh 1) := by
        rw [abs_sub_comm]
        exact (by linarith [𝒟.τD_pos] : |t'' - t_v| ≤ 3 * 𝒟.τD / 80).trans
          (three_tauD_div_80_le_rBox 𝒟)
      have hv''_eq : v'' = flowBracket P (𝒟.chartIdx l) (𝒟.center l) v (φ t_z z) :=
        holonomy_bracket_eq 𝒟 huM hzM hvO hφzO hv''O.1 htv_icc htv_tz htv_t'' hφtv_u
          (by rw [← h.1.add_apply, sub_add_cancel])
          (by rw [← hu''_eq]; dsimp only [v'']; rw [← h.1.add_apply, sub_add_cancel])
      have hφzj : φ t_z z ∈ 𝒮.projRect l j := hrect_imp j hjj.1 hφxj
      have hv''_j : v'' ∈ 𝒮.projRect l j := by
        rw [hv''_eq]; exact 𝒮.projRect_bracket_closed hjj.1 hv.1 hφzj
      refine (mem_cutSet_unstable 𝒮 hjj.1 hjj.2).mpr ⟨hφzj, v'', ⟨hv''_j, hv''_j'⟩, ?_⟩
      rw [hv''_eq]
      calc flowBracket P (𝒟.chartIdx l) (𝒟.center l) (φ t_z z)
            (flowBracket P (𝒟.chartIdx l) (𝒟.center l) v (φ t_z z))
          = flowBracket P (𝒟.chartIdx l) (𝒟.center l) (φ t_z z) (φ t_z z) :=
            B.flowBracket_right (𝒟.center_mem l) (𝒟.chart_cover l) hφzO.2 hvO.2 hφzO.2
              (𝒟.dist_center_le_ρBrInner hφzO.1) (𝒟.dist_center_le_ρBrInner hvO.1)
              (𝒟.dist_center_le_ρBrInner hφzO.1)
        _ = φ t_z z := B.flowBracket_self_of_mem_transDisk (𝒟.center_mem l) (𝒟.chart_cover l)
              hφzO.2 (𝒟.outerDisk_subset_rBox l hφzO.1) (𝒟.dist_center_le_ρBr hφzO.1)
    · rw [cutSet_unstable_eq_empty 𝒮 hjj] at hκ; exact hκ.elim

/-- Bidirectional forward signature preservation along a local stable fiber. -/
private lemma forward_sig_preserve
    (𝒮 : StepShadowCover 𝒟) {k l : Fin 𝒟.count} {σl : CutKey 𝒮 → Bool}
    {x z : M} {t : ℝ}
    (hxS : x ∈ 𝒮.secDisk k) (hzS : z ∈ 𝒮.secDisk k)
    (hsig : ∀ κ, x ∈ cutSet 𝒮 k κ ↔ z ∈ cutSet 𝒮 k κ)
    (hbr : flowBracket P (𝒟.chartIdx k) (𝒟.center k) x z = z)
    (ht : t ∈ Set.Ioo (3 * 𝒟.τD / 4) (7 * 𝒟.α / 16))
    (hφx : φ t x ∈ sigCell 𝒮 l σl) :
    ∃ t_z : ℝ, |t_z - t| < 𝒟.τD / 80 ∧
      φ t_z z ∈ 𝒮.secDisk l ∧
      flowBracket P (𝒟.chartIdx l) (𝒟.center l) (φ t x) (φ t_z z) = φ t_z z ∧
      ∀ κ, φ t_z z ∈ cutSet 𝒮 l κ ↔ σl κ = true := by
  have hxM := 𝒮.secDisk_subset_midDisk k hxS
  have hφxM := 𝒮.secDisk_subset_midDisk l hφx.1.1
  have hφxO : φ t x ∈ 𝒟.outerDisk l ∩ Λ :=
    ⟨𝒟.midDisk_subset_outerDisk l hφxM.1, hφxM.2⟩
  obtain ⟨j₀, hj₀, hφxj₀⟩ := Set.mem_iUnion₂.mp hφx.1.1
  have hj₀_mid := 𝒮.coreIdx_subset_midIdx l hj₀
  have ht_win : t ∈ Set.Ioo (𝒟.τD / 2) (𝒟.α / 2) :=
    ⟨by linarith [ht.1, 𝒟.τD_pos], by linarith [ht.2, 𝒟.α_pos]⟩
  obtain ⟨m, i, w, hm, hi, hw0, hwm, hx_eq, _, ht_eq⟩ :=
    𝒮.exists_forward_pullback hj₀_mid hxM ht_win hφxj₀
  have hxi : x ∈ 𝒮.projRect k i := ⟨𝒮.shadow w, ⟨w, hw0, rfl⟩, hx_eq.symm⟩
  have hzi : z ∈ 𝒮.projRect k i := (mem_cutSet_rect 𝒮 hi).mp
    ((hsig (Sum.inl i)).mp ((mem_cutSet_rect 𝒮 hi).mpr hxi))
  obtain ⟨t_z, htz_close, hφzj₀, hbr'⟩ :=
    𝒮.forward_push_stable_of_witness hi hj₀_mid hm hw0 hwm hx_eq ht_eq hzi hbr
  have hφzS : φ t_z z ∈ 𝒮.secDisk l := Set.mem_iUnion₂.mpr ⟨j₀, hj₀, hφzj₀⟩
  have hφzM := 𝒮.secDisk_subset_midDisk l hφzS
  have hφzO : φ t_z z ∈ 𝒟.outerDisk l ∩ Λ :=
    ⟨𝒟.midDisk_subset_outerDisk l hφzM.1, hφzM.2⟩
  have ht_ok : t ∈ Set.Ioo (5 * 𝒟.τD / 8) (15 * 𝒟.α / 32) :=
    ⟨by linarith [ht.1, 𝒟.τD_pos], by linarith [ht.2, 𝒟.α_pos]⟩
  have htz_ok : t_z ∈ Set.Ioo (5 * 𝒟.τD / 8) (15 * 𝒟.α / 32) := by
    have h1 := abs_lt.mp htz_close
    exact ⟨by linarith [ht.1, 𝒟.τD_pos], by linarith [ht.2, 𝒟.τD_le, 𝒟.α_pos]⟩
  have hxO : x ∈ 𝒟.outerDisk k ∩ Λ := ⟨𝒟.midDisk_subset_outerDisk k hxM.1, hxM.2⟩
  have hzO : z ∈ 𝒟.outerDisk k ∩ Λ :=
    ⟨𝒟.midDisk_subset_outerDisk k (𝒮.secDisk_subset_midDisk k hzS).1,
      (𝒮.secDisk_subset_midDisk k hzS).2⟩
  have hbr_rev : flowBracket P (𝒟.chartIdx k) (𝒟.center k) z x = x :=
    (𝒟.flowBracket_eq_right_iff hxO hzO).mp hbr
  have hbr'_rev : flowBracket P (𝒟.chartIdx l) (𝒟.center l) (φ t_z z) (φ t x) = φ t x :=
    (𝒟.flowBracket_eq_right_iff hφxO hφzO).mp hbr'
  refine ⟨t_z, htz_close, hφzS, hbr', fun κ ↦ ?_⟩
  rw [← hφx.2 κ]
  exact ⟨fun h1 ↦ forward_sig_imp 𝒮 hzS hxS (fun κ' ↦ (hsig κ').symm) hbr_rev htz_ok
      (by rwa [abs_sub_comm]) hφzO hφxO hbr'_rev κ h1,
    fun h1 ↦ forward_sig_imp 𝒮 hxS hzS hsig hbr ht_ok htz_close hφxO hφzO hbr' κ h1⟩

/-- Forward closure transfer along a local stable fiber in the window
`(7 * 𝒟.τD / 8, 13 * 𝒟.α / 32)`. -/
private lemma forward_push_mem_closure
    (𝒮 : StepShadowCover 𝒟) {k l : Fin 𝒟.count} {σk σl : CutKey 𝒮 → Bool}
    {x z : M} {t : ℝ}
    (hx : x ∈ sigCell 𝒮 k σk) (hz : z ∈ sigCell 𝒮 k σk)
    (hbr : flowBracket P (𝒟.chartIdx k) (𝒟.center k) x z = z)
    (ht : t ∈ Set.Ioo (7 * 𝒟.τD / 8) (13 * 𝒟.α / 32))
    (hφx : φ t x ∈ sigCell 𝒮 l σl) :
    ∃ t_z : ℝ, |t_z - t| < 𝒟.τD / 80 ∧
      φ t_z z ∈ closure (sigCell 𝒮 l σl) ∧
      (φ t_z z ∉ rawBadDisk 𝒮 l → φ t_z z ∈ sigCell 𝒮 l σl) ∧
      flowBracket P (𝒟.chartIdx l) (𝒟.center l) (φ t x) (φ t_z z) = φ t_z z := by
  have hsig : ∀ κ, x ∈ cutSet 𝒮 k κ ↔ z ∈ cutSet 𝒮 k κ :=
    fun κ ↦ (hx.2 κ).trans (hz.2 κ).symm
  have ht_mid : t ∈ Set.Ioo (3 * 𝒟.τD / 4) (7 * 𝒟.α / 16) :=
    ⟨by linarith [ht.1, 𝒟.τD_pos], by linarith [ht.2, 𝒟.α_pos]⟩
  obtain ⟨t_z, htz_close, hφzS, hbr', hφz_sig⟩ :=
    forward_sig_preserve 𝒮 hx.1.1 hz.1.1 hsig hbr ht_mid hφx
  refine ⟨t_z, htz_close, ?_, fun hnb ↦ ⟨⟨hφzS, hnb⟩, hφz_sig⟩, hbr'⟩
  let y := φ t x
  let z' := φ t_z z
  let Dl := ↥(𝒟.outerDisk l ∩ Λ)
  have hyM := 𝒮.secDisk_subset_midDisk l hφx.1.1
  have hz'M := 𝒮.secDisk_subset_midDisk l hφzS
  have hyO : y ∈ 𝒟.outerDisk l ∩ Λ := ⟨𝒟.midDisk_subset_outerDisk l hyM.1, hyM.2⟩
  have hz'O : z' ∈ 𝒟.outerDisk l ∩ Λ := ⟨𝒟.midDisk_subset_outerDisk l hz'M.1, hz'M.2⟩
  rw [_root_.mem_closure_iff]
  intro U hUo hz'U
  obtain ⟨Wl, hWlo, hWleq⟩ := isOpen_sigCell 𝒮 l σl
  obtain ⟨Wmid, hWmid_o, hWmid_eq⟩ := isOpen_transDiskOpen_in_outerDisk 𝒟 l
    (div_le_self (𝒟.rad_pos l).le (le_trans (by norm_num) (four_le_bracketFac B)))
  obtain ⟨V1, hV1o, hV1sub, _, hV1pr⟩ :=
    open_proj_nhd 𝒮 k σk (by positivity [𝒟.τD_pos] : 0 < 𝒟.τD / 160)
  let wu : Dl → M := fun w ↦ flowBracket P (𝒟.chartIdx l) (𝒟.center l) w.1 y
  have hcont_wu : Continuous wu := continuous_br_left 𝒟 l hyO
  have hwu_z' : wu ⟨z', hz'O⟩ = y := (𝒟.flowBracket_eq_right_iff hyO hz'O).mp hbr'
  let f1 : Dl → M := fun w ↦ φ (-t_z) w.1
  let f2 : Dl → M := fun w ↦ φ (-t) (wu w)
  have hcont_f1 : Continuous f1 := (φ (-t_z)).continuous.comp continuous_subtype_val
  have hcont_f2 : Continuous f2 := (φ (-t)).continuous.comp hcont_wu
  have hf1_z' : f1 ⟨z', hz'O⟩ = z := by
    dsimp only [f1, z']; rw [← h.1.add_apply, neg_add_cancel, h.1.zero_apply]
  have hf2_z' : f2 ⟨z', hz'O⟩ = x := by
    dsimp only [f2]; rw [hwu_z']; dsimp only [y]
    rw [← h.1.add_apply, neg_add_cancel, h.1.zero_apply]
  let O : Set Dl := ((Subtype.val : Dl → M) ⁻¹' (U ∩ Wmid)) ∩ (wu ⁻¹' Wl) ∩
    (f1 ⁻¹' V1) ∩ (f2 ⁻¹' V1)
  have hOo : IsOpen O :=
    ((((hUo.inter hWmid_o).preimage continuous_subtype_val).inter (hWlo.preimage hcont_wu)).inter
      (hV1o.preimage hcont_f1)).inter (hV1o.preimage hcont_f2)
  have hz'O_mem : (⟨z', hz'O⟩ : Dl) ∈ O := by
    have hmid : z' ∈ Wmid := (by rw [← hWmid_eq]; exact ⟨secDisk_subset_midOpen 𝒮 l hφzS,
      hz'O.2⟩ : z' ∈ Wmid ∩ (𝒟.outerDisk l ∩ Λ)).1
    have hwl : y ∈ Wl :=
      (by rw [← hWleq]; exact hφx : y ∈ Wl ∩ (𝒟.outerDisk l ∩ Λ)).1
    exact ⟨⟨⟨⟨hz'U, hmid⟩, by change wu ⟨z', hz'O⟩ ∈ Wl; rw [hwu_z']; exact hwl⟩,
      by change f1 ⟨z', hz'O⟩ ∈ V1; rw [hf1_z']; exact hV1sub hz⟩,
      by change f2 ⟨z', hz'O⟩ ∈ V1; rw [hf2_z']; exact hV1sub hx⟩
  have hnot_bad : ¬(O ⊆ (Subtype.val : Dl → M) ⁻¹' rawBadDisk 𝒮 l) := fun hsub ↦ by
    have : (⟨z', hz'O⟩ : Dl) ∈ interior ((Subtype.val : Dl → M) ⁻¹' rawBadDisk 𝒮 l) :=
      mem_interior.mpr ⟨O, hsub, hOo, hz'O_mem⟩
    rw [empty_interior_rawBadDisk 𝒮 l] at this; exact this
  obtain ⟨w, hwO, hwnb⟩ := Set.not_subset.mp hnot_bad
  have hwM : w.1 ∈ 𝒟.midDisk l ∩ Λ := by
    have : w.1 ∈ transDiskOpen h 𝒜 (𝒟.chartIdx l) (𝒟.center l)
        (𝒟.rad l / bracketFac B) ∩ Λ := by
      rw [hWmid_eq]; exact ⟨hwO.1.1.1.2, w.2⟩
    exact ⟨transDiskOpen_subset_transDisk h 𝒜 _ _ _ this.1, this.2⟩
  have hwu_O : wu w ∈ 𝒟.outerDisk l ∩ Λ :=
    (𝒟.flowBracket_mem_outerDisk_of_mem_midDisk hwM.2 hyM.2 hwM.1 hyM.1).1
  have hwu_cell : wu w ∈ sigCell 𝒮 l σl := by rw [hWleq]; exact ⟨hwO.1.1.2, hwu_O⟩
  have hwuM := 𝒮.secDisk_subset_midDisk l hwu_cell.1.1
  have hpr1 := hV1pr (f1 w) ⟨hwO.1.2, h.mem_of_flow _ w.2.2⟩
  have hpr2 := hV1pr (f2 w) ⟨hwO.2, h.mem_of_flow _ hwu_O.2⟩
  let τ1 := timeToDisk h 𝒜 P.rBox (𝒟.chartIdx k) (𝒟.center k) (f1 w)
  let q := projToDisk h 𝒜 P.rBox (𝒟.chartIdx k) (𝒟.center k) (f1 w)
  let τ2 := timeToDisk h 𝒜 P.rBox (𝒟.chartIdx k) (𝒟.center k) (f2 w)
  let p := projToDisk h 𝒜 P.rBox (𝒟.chartIdx k) (𝒟.center k) (f2 w)
  have hq_cell : q ∈ sigCell 𝒮 k σk := hpr1.2.1
  have hp_cell : p ∈ sigCell 𝒮 k σk := hpr2.2.1
  have hqM := 𝒮.secDisk_subset_midDisk k hq_cell.1.1
  have hpM := 𝒮.secDisk_subset_midDisk k hp_cell.1.1
  have hqO : q ∈ 𝒟.outerDisk k ∩ Λ := ⟨𝒟.midDisk_subset_outerDisk k hqM.1, hqM.2⟩
  have hpO : p ∈ 𝒟.outerDisk k ∩ Λ := ⟨𝒟.midDisk_subset_outerDisk k hpM.1, hpM.2⟩
  let t1 := t_z - τ1
  let t2 := t - τ2
  have hφq : φ t1 q = w.1 := by
    have hsum : t1 + τ1 + -t_z = 0 := by dsimp only [t1]; ring
    dsimp only [q]; rw [← hpr1.2.2]; dsimp only [f1]
    rw [← h.1.add_apply, ← h.1.add_apply, hsum, h.1.zero_apply]
  have hφp : φ t2 p = wu w := by
    have hsum : t2 + τ2 + -t = 0 := by dsimp only [t2]; ring
    dsimp only [p]; rw [← hpr2.2.2]; dsimp only [f2]
    rw [← h.1.add_apply, ← h.1.add_apply, hsum, h.1.zero_apply]
  have ht1_t2 : |t1 - t2| < 𝒟.τD / 40 := by
    have h1 := abs_lt.mp htz_close
    have h2 := abs_lt.mp hpr1.1
    have h3 := abs_lt.mp hpr2.1
    exact abs_lt.mpr ⟨by dsimp only [t1, t2, τ1, τ2]; linarith,
      by dsimp only [t1, t2, τ1, τ2]; linarith⟩
  have hbr_wu_w : flowBracket P (𝒟.chartIdx l) (𝒟.center l) (wu w) w.1 = w.1 := by
    calc flowBracket P (𝒟.chartIdx l) (𝒟.center l) (wu w) w.1
        = flowBracket P (𝒟.chartIdx l) (𝒟.center l) w.1 w.1 :=
          B.flowBracket_left (𝒟.center_mem l) (𝒟.chart_cover l) w.2.2 hyO.2 w.2.2
            (𝒟.dist_center_le_ρBrInner w.2.1) (𝒟.dist_center_le_ρBrInner hyO.1)
            (𝒟.dist_center_le_ρBrInner w.2.1)
      _ = w.1 := B.flowBracket_self_of_mem_transDisk (𝒟.center_mem l) (𝒟.chart_cover l) w.2.2
            (𝒟.outerDisk_subset_rBox l w.2.1) (𝒟.dist_center_le_ρBr w.2.1)
  have hmt2_icc : -t2 ∈ Set.Icc (-1 : ℝ) 1 := by
    have h2 := abs_lt.mp hpr2.1
    have hα1 : 𝒟.α ≤ 1 / 4 := 𝒟.α_le.trans (min_le_left _ _)
    exact ⟨by dsimp only [t2, τ2]; linarith [ht.2, 𝒟.τD_le, hα1],
      by dsimp only [t2, τ2]; linarith [ht.1, 𝒟.τD_pos]⟩
  have hpq_br : flowBracket P (𝒟.chartIdx k) (𝒟.center k) p q = q := by
    symm
    exact holonomy_bracket_eq 𝒟 hwuM hwM hpO hqO hqO.1 hmt2_icc
      (ht1_t2.le.trans (tauD_div_40_le_τBr 𝒟))
      ((by linarith [ht1_t2, 𝒟.τD_pos] : |t1 - t2| ≤ 3 * 𝒟.τD / 80).trans
        (three_tauD_div_80_le_rBox 𝒟))
      (by rw [← hφp, ← h.1.add_apply, neg_add_cancel, h.1.zero_apply])
      (by rw [← hφq, ← h.1.add_apply, show -t2 + t1 = t1 - t2 by ring])
      (by rw [hbr_wu_w, ← hφq, ← h.1.add_apply, show -t2 + t1 = t1 - t2 by ring])
  have ht2_win : t2 ∈ Set.Ioo (3 * 𝒟.τD / 4) (7 * 𝒟.α / 16) := by
    have h2 := abs_lt.mp hpr2.1
    exact ⟨by dsimp only [t2, τ2]; linarith [ht.1, 𝒟.τD_pos],
      by dsimp only [t2, τ2]; linarith [ht.2, 𝒟.τD_le, 𝒟.α_pos]⟩
  obtain ⟨t_q, htq_close, hφqS, _, hφq_sig⟩ :=
    forward_sig_preserve 𝒮 hp_cell.1.1 hq_cell.1.1
      (fun κ ↦ (hp_cell.2 κ).trans (hq_cell.2 κ).symm) hpq_br ht2_win (hφp.symm ▸ hwu_cell)
  have htq_eq : t_q = t1 := by
    have hdiff : |t_q - t1| ≤ 𝒟.τD := by
      have htri := abs_sub (t_q - t2) (t1 - t2)
      rw [sub_sub_sub_cancel_right] at htri
      linarith [𝒟.τD_pos]
    have hφqO : φ t_q q ∈ 𝒟.outerDisk l :=
      𝒟.midDisk_subset_outerDisk l (𝒮.secDisk_subset_midDisk l hφqS).1
    have hsh : φ (t_q - t1) w.1 = φ t_q q := by
      rw [← hφq, ← h.1.add_apply, sub_add_cancel]
    exact sub_eq_zero.mp (𝒟.return_sep l l w.1 w.2.1 (t_q - t1) hdiff (hsh.symm ▸ hφqO)).2
  rw [htq_eq, hφq] at hφqS hφq_sig
  exact ⟨w.1, hwO.1.1.1.1, ⟨⟨hφqS, hwnb⟩, hφq_sig⟩⟩

/-- Forward Markov property for the first-return map on `markovSecSet 𝒮`. -/
public theorem forward_markov_sigCell
    (𝒮 : StepShadowCover 𝒟) {k l : Fin 𝒟.count} {σk σl : CutKey 𝒮 → Bool}
    {x z : M} (hx : x ∈ sigCell 𝒮 k σk) (hz : z ∈ sigCell 𝒮 k σk)
    (hbr : flowBracket P (𝒟.chartIdx k) (𝒟.center k) x z = z)
    (hret : firstRetMap 𝒟 (markovSecSet 𝒮) x ∈ sigCell 𝒮 l σl) :
    firstRetMap 𝒟 (markovSecSet 𝒮) z ∈ closure (sigCell 𝒮 l σl) ∧
    (firstRetMap 𝒟 (markovSecSet 𝒮) z ∈
        (markovSecSet 𝒮 \ ⋃ m : Fin 𝒟.count, badDisk 𝒮 m) →
      firstRetMap 𝒟 (markovSecSet 𝒮) z ∈ sigCell 𝒮 l σl) ∧
    flowBracket P (𝒟.chartIdx l) (𝒟.center l)
      (firstRetMap 𝒟 (markovSecSet 𝒮) x) (firstRetMap 𝒟 (markovSecSet 𝒮) z) =
        firstRetMap 𝒟 (markovSecSet 𝒮) z := by
  have hSp := markovSecSet_props 𝒮
  have hS_outer : markovSecSet 𝒮 ⊆ 𝒟.outerUnion ∩ Λ := fun _ hu ↦
    ⟨𝒟.midUnion_subset_outerUnion (hSp.2.2.2.1 hu).1, (hSp.2.2.2.1 hu).2⟩
  have hxS : x ∈ markovSecSet 𝒮 := by
    rw [hSp.2.2.2.2.1]
    exact Set.mem_iUnion₂.mpr ⟨k, σk, subset_closure hx⟩
  have hzS : z ∈ markovSecSet 𝒮 := by
    rw [hSp.2.2.2.2.1]
    exact Set.mem_iUnion₂.mpr ⟨k, σk, subset_closure hz⟩
  have hsp_x := firstRetTime_spec 𝒟 hSp.1 hSp.2.1 hS_outer hxS
  let t := firstRetTime 𝒟 (markovSecSet 𝒮) x
  have ht_win : t ∈ Set.Ioo (7 * 𝒟.τD / 8) (13 * 𝒟.α / 32) :=
    ⟨by linarith [hsp_x.1.1, 𝒟.τD_pos], by linarith [hsp_x.1.2, 𝒟.α_pos]⟩
  obtain ⟨t_z, htz_close, hφz_cl, hφz_nb, hbr'⟩ :=
    forward_push_mem_closure 𝒮 hx hz hbr ht_win hret
  have hφzS : φ t_z z ∈ markovSecSet 𝒮 := by
    rw [hSp.2.2.2.2.1]; exact Set.mem_iUnion₂.mpr ⟨l, σl, hφz_cl⟩
  have htz_pos : 0 < t_z := by
    have h1 := abs_lt.mp htz_close; linarith [hsp_x.1.1, 𝒟.τD_pos]
  have htz_eq : firstRetTime 𝒟 (markovSecSet 𝒮) z = t_z := by
    refine eq_firstRetTime_of_hit 𝒟 hSp.1 hSp.2.1 hS_outer hzS htz_pos hφzS ?_
    intro s hs hsS
    have hs_gt : 𝒟.τD < s := by
      have h1 := 𝒟.tauD_lt_of_flow_mem_outerUnion (hS_outer hzS).1 (hS_outer hsS).1 hs.1.ne'
      rwa [abs_of_pos hs.1] at h1
    have htz_sub_s : 𝒟.τD < t_z - s := by
      have hφ_sh : φ (t_z - s) (φ s z) ∈ 𝒟.outerUnion := by
        rw [← h.1.add_apply, sub_add_cancel]; exact (hS_outer hφzS).1
      have h1 := 𝒟.tauD_lt_of_flow_mem_outerUnion (hS_outer hsS).1 hφ_sh (sub_pos.mpr hs.2).ne'
      rwa [abs_of_pos (sub_pos.mpr hs.2)] at h1
    rw [hSp.2.2.2.2.1] at hsS
    obtain ⟨m, σm, hφsz_cl⟩ := Set.mem_iUnion₂.mp hsS
    obtain ⟨w, hw_mem, hw_lim⟩ := mem_closure_iff_seq_limit.mp hφsz_cl
    obtain ⟨Vk, hVko, hVksub, hVkΩ, hVkpr⟩ :=
      open_proj_nhd 𝒮 k σk (by positivity [𝒟.τD_pos] : 0 < 𝒟.τD / 160)
    have hlim_back : Tendsto (fun n ↦ φ (-s) (w n)) atTop (𝓝 z) := by
      have h0 : φ (-s) (φ s z) = z := by rw [← h.1.add_apply, neg_add_cancel, h.1.zero_apply]
      simpa only [Function.comp_def, h0] using ((φ (-s)).continuous.tendsto (φ s z)).comp hw_lim
    have hev : ∀ᶠ n in atTop, φ (-s) (w n) ∈ Vk :=
      hlim_back.eventually (hVko.mem_nhds (hVksub hz))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    let τ : ℕ → ℝ := fun n ↦
      timeToDisk h 𝒜 P.rBox (𝒟.chartIdx k) (𝒟.center k) (φ (-s) (w (n + N)))
    let q : ℕ → M := fun n ↦
      projToDisk h 𝒜 P.rBox (𝒟.chartIdx k) (𝒟.center k) (φ (-s) (w (n + N)))
    have hfpk := flowBoxDomain_props P (𝒟.center_mem k) (𝒟.chart_cover k)
    have hzM := 𝒮.secDisk_subset_midDisk k hz.1.1
    have hxM := 𝒮.secDisk_subset_midDisk k hx.1.1
    have hzO : z ∈ 𝒟.outerDisk k ∩ Λ := ⟨𝒟.midDisk_subset_outerDisk k hzM.1, hzM.2⟩
    have hxO : x ∈ 𝒟.outerDisk k ∩ Λ := ⟨𝒟.midDisk_subset_outerDisk k hxM.1, hxM.2⟩
    have hz_pr0 := projToDisk_flow_outerDisk 𝒟 hzO.1 (s := 0)
      (by rw [abs_zero]; positivity [P.rBox_pos])
    rw [h.1.zero_apply] at hz_pr0
    have hlim_shift : Tendsto (fun n ↦ φ (-s) (w (n + N))) atTop (𝓝 z) :=
      hlim_back.comp (tendsto_add_atTop_nat N)
    have hq_lim : Tendsto q atTop (𝓝 z) := by
      have hc := hfpk.2.2.2.continuousAt (hVko.mem_nhds (hVksub hz) |>
        Filter.mem_of_superset <| hVkΩ)
      simpa only [Function.comp_def, hz_pr0.2.2] using hc.tendsto.comp hlim_shift
    have hq_cell : ∀ n, q n ∈ sigCell 𝒮 k σk := fun n ↦
      (hVkpr _ ⟨hN (n + N) (Nat.le_add_left N n),
        h.mem_of_flow _ (𝒮.secDisk_subset_midDisk m (hw_mem _).1.1).2⟩).2.1
    have hqO : ∀ n, q n ∈ 𝒟.outerDisk k ∩ Λ := fun n ↦
      let hm := 𝒮.secDisk_subset_midDisk k (hq_cell n).1.1
      ⟨𝒟.midDisk_subset_outerDisk k hm.1, hm.2⟩
    let p : ℕ → M := fun n ↦ flowBracket P (𝒟.chartIdx k) (𝒟.center k) (q n) x
    have hp_cell : ∀ n, p n ∈ sigCell 𝒮 k σk := fun n ↦
      sigCell_bracket_closed 𝒮 (hq_cell n) hx
    have hzx_eq : flowBracket P (𝒟.chartIdx k) (𝒟.center k) z x = x :=
      (𝒟.flowBracket_eq_right_iff hxO hzO).mp hbr
    have hp_lim : Tendsto p atTop (𝓝 x) := by
      have hq_sub : Tendsto (fun n ↦ (⟨q n, hqO n⟩ : ↥(𝒟.outerDisk k ∩ Λ)))
          atTop (𝓝 ⟨z, hzO⟩) := tendsto_subtype_rng.mpr hq_lim
      have hc := (continuous_br_left 𝒟 k hxO).tendsto ⟨z, hzO⟩
      simpa only [Function.comp_def, hzx_eq] using hc.comp hq_sub
    have hex_r : ∀ n, ∃ r_n : ℝ, r_n ∈ Set.Icc (s - 𝒟.τD / 40) (s + 𝒟.τD / 40) ∧
        φ r_n (p n) ∈ markovSecSet 𝒮 := fun n ↦ by
      have hprn := hVkpr _ ⟨hN (n + N) (Nat.le_add_left N n),
        h.mem_of_flow _ (𝒮.secDisk_subset_midDisk m (hw_mem _).1.1).2⟩
      have hqp_br : flowBracket P (𝒟.chartIdx k) (𝒟.center k) (q n) (p n) = p n :=
        B.flowBracket_right (𝒟.center_mem k) (𝒟.chart_cover k) (hqO n).2 (hqO n).2 hxO.2
          (𝒟.dist_center_le_ρBrInner (hqO n).1) (𝒟.dist_center_le_ρBrInner (hqO n).1)
          (𝒟.dist_center_le_ρBrInner hxO.1)
      have hs'_win : s - τ n ∈ Set.Ioo (7 * 𝒟.τD / 8) (13 * 𝒟.α / 32) := by
        have h1 := abs_lt.mp hprn.1
        have h2 := abs_lt.mp htz_close
        exact ⟨by dsimp only [τ]; linarith [𝒟.τD_pos],
          by dsimp only [τ]; linarith [hsp_x.1.2, 𝒟.τD_le, 𝒟.α_pos]⟩
      have hφq_eq : φ (s - τ n) (q n) = w (n + N) := by
        have hsum : (s - τ n) + τ n + -s = 0 := by ring
        dsimp only [q]
        rw [← hprn.2.2, ← h.1.add_apply, ← h.1.add_apply, hsum, h.1.zero_apply]
      obtain ⟨r_n, hr_close, hφp_cl, _, _⟩ :=
        forward_push_mem_closure 𝒮 (hq_cell n) (hp_cell n) hqp_br hs'_win
          (hφq_eq.symm ▸ hw_mem (n + N))
      have h1 := abs_lt.mp hr_close
      have h2 := abs_lt.mp hprn.1
      refine ⟨r_n, ⟨by dsimp only [τ] at h1; linarith [𝒟.τD_pos],
          by dsimp only [τ] at h1; linarith [𝒟.τD_pos]⟩, ?_⟩
      rw [hSp.2.2.2.2.1]; exact Set.mem_iUnion₂.mpr ⟨m, σm, hφp_cl⟩
    choose r_seq hr_mem hφp_mem using hex_r
    obtain ⟨r₀, hr₀_mem, ψ, hψ_mono, hr_lim⟩ := isCompact_Icc.tendsto_subseq hr_mem
    have hφ_lim : Tendsto (fun n ↦ φ (r_seq (ψ n)) (p (ψ n))) atTop (𝓝 (φ r₀ x)) :=
      (h.1.contMDiff.continuous.tendsto (r₀, x)).comp
        (hr_lim.prodMk_nhds (hp_lim.comp hψ_mono.tendsto_atTop))
    have hφr₀S : φ r₀ x ∈ markovSecSet 𝒮 :=
      hSp.1.isClosed.mem_of_tendsto hφ_lim (Eventually.of_forall fun n ↦ hφp_mem (ψ n))
    have hr₀_ioo : r₀ ∈ Set.Ioo (0 : ℝ) t := by
      have h1 := abs_lt.mp htz_close
      exact ⟨by linarith [hr₀_mem.1, hs_gt, 𝒟.τD_pos],
        by linarith [hr₀_mem.2, htz_sub_s, 𝒟.τD_pos]⟩
    exact hsp_x.2.2 r₀ hr₀_ioo hφr₀S
  have hmap_eq : firstRetMap 𝒟 (markovSecSet 𝒮) z = φ t_z z := by
    rw [firstRetMap_eq, htz_eq]
  rw [hmap_eq]
  have hφz_sec : φ t_z z ∈ 𝒮.secDisk l :=
    closure_minimal (s := sigCell 𝒮 l σl) (fun _ hu ↦ hu.1.1)
      (𝒮.isCompact_secDisk l).isClosed hφz_cl
  refine ⟨hφz_cl, fun hmem ↦ hφz_nb fun hbad ↦
    hmem.2 (Set.mem_iUnion.mpr ⟨l, hφz_sec, hbad⟩), hbr'⟩

end ForwardMarkov

/-! ### 3. Backward Markov Property for Signature Cells -/

section BackwardMarkov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}
  {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
  {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} {B : FlowBracketParams P}
  {𝒟 : CrossSectionFamily B}

/-- One-way backward signature transfer along a local unstable fiber. -/
private lemma backward_sig_imp
    (𝒮 : StepShadowCover 𝒟) {k l : Fin 𝒟.count}
    {x z : M} {t t_z : ℝ}
    (hxS : x ∈ 𝒮.secDisk l) (hzS : z ∈ 𝒮.secDisk l)
    (hsig : ∀ κ, x ∈ cutSet 𝒮 l κ ↔ z ∈ cutSet 𝒮 l κ)
    (hbr : flowBracket P (𝒟.chartIdx l) (𝒟.center l) z x = z)
    (ht : t ∈ Set.Ioo (5 * 𝒟.τD / 8) (15 * 𝒟.α / 32))
    (htz_close : |t_z - t| < 𝒟.τD / 80)
    (hφxO : φ (-t) x ∈ 𝒟.outerDisk k ∩ Λ)
    (hφzO : φ (-t_z) z ∈ 𝒟.outerDisk k ∩ Λ)
    (hbr' : flowBracket P (𝒟.chartIdx k) (𝒟.center k) (φ (-t_z) z) (φ (-t) x) = φ (-t_z) z)
    (κ : CutKey 𝒮) (hκ : φ (-t) x ∈ cutSet 𝒮 k κ) :
    φ (-t_z) z ∈ cutSet 𝒮 k κ := by
  have hxM := 𝒮.secDisk_subset_midDisk l hxS
  have hzM := 𝒮.secDisk_subset_midDisk l hzS
  have ht_win : t ∈ Set.Ioo (𝒟.τD / 2) (𝒟.α / 2) :=
    ⟨by linarith [ht.1, 𝒟.τD_pos], by linarith [ht.2, 𝒟.α_pos]⟩
  have hrect_imp : ∀ j : Fin 𝒮.q, j ∈ 𝒮.midIdx k →
      φ (-t) x ∈ 𝒮.projRect k j → φ (-t_z) z ∈ 𝒮.projRect k j := by
    intro j hj hφxj
    obtain ⟨m, i, w, hm, hi, hw0, hwm, hx_eq, _, ht_eq⟩ :=
      𝒮.exists_backward_pullback hj hxM ht_win hφxj
    have hxi : x ∈ 𝒮.projRect l i := ⟨𝒮.shadow w, ⟨w, hw0, rfl⟩, hx_eq.symm⟩
    have hzi : z ∈ 𝒮.projRect l i := (mem_cutSet_rect 𝒮 hi).mp
      ((hsig (Sum.inl i)).mp ((mem_cutSet_rect 𝒮 hi).mpr hxi))
    obtain ⟨t', ht'_close, hφt'z, _⟩ :=
      𝒮.backward_push_unstable_of_witness hi hj hm hw0 hwm hx_eq ht_eq hzi hbr
    have hφt'O := 𝒮.projRect_subset_outerDisk_inter_Lambda hj hφt'z
    have hdiff_le : |-(t' - t_z)| ≤ 𝒟.τD := by
      rw [abs_neg]
      have htri := abs_sub (t' - t) (t_z - t)
      rw [sub_sub_sub_cancel_right] at htri
      linarith [𝒟.τD_pos]
    have hshift : φ (-(t' - t_z)) (φ (-t_z) z) = φ (-t') z := by
      rw [← h.1.add_apply, show -(t' - t_z) + -t_z = -t' by ring]
    have hsep := (𝒟.return_sep k k (φ (-t_z) z) hφzO.1 (-(t' - t_z)) hdiff_le
      (hshift.symm ▸ hφt'O.1)).2
    have hteq : t' = t_z := sub_eq_zero.mp (neg_eq_zero.mp hsep)
    rwa [← hteq]
  rcases κ with j | ⟨j, j'⟩ | ⟨j, j'⟩
  · by_cases hj : j ∈ 𝒮.midIdx k
    · exact (mem_cutSet_rect 𝒮 hj).mpr (hrect_imp j hj ((mem_cutSet_rect 𝒮 hj).mp hκ))
    · rw [cutSet_rect_eq_empty 𝒮 hj] at hκ; exact hκ.elim
  · by_cases hjj : j ∈ 𝒮.midIdx k ∧ j' ∈ 𝒮.midIdx k
    · obtain ⟨hφxj, v, hv, hvy⟩ := (mem_cutSet_stable 𝒮 hjj.1 hjj.2).mp hκ
      have hvO := 𝒮.projRect_subset_outerDisk_inter_Lambda hjj.1 hv.1
      have hyv : flowBracket P (𝒟.chartIdx k) (𝒟.center k) (φ (-t) x) v = v :=
        (𝒟.flowBracket_eq_right_iff hvO hφxO).mp hvy
      obtain ⟨m, i, w, hm, hi, hw0, hwm, hx_eq, _, ht_eq⟩ :=
        𝒮.exists_backward_pullback hjj.1 hxM ht_win hφxj
      obtain ⟨u, hui, t_v, htv_close, hφtv_u, _, hux⟩ :=
        𝒮.backward_pullback_stable_of_witness hi hjj.1 hm hw0 hwm hx_eq ht_eq hv.1 hyv
      have hxi : x ∈ 𝒮.projRect l i := ⟨𝒮.shadow w, ⟨w, hw0, rfl⟩, hx_eq.symm⟩
      have huO := 𝒮.projRect_subset_outerDisk_inter_Lambda hi hui
      have huM : u ∈ 𝒟.midDisk l ∩ Λ :=
        ⟨𝒮.mem_midDisk_of_mem_projRect_inter_secDisk hi hxS hxi hui, huO.2⟩
      have htv_win : t_v ∈ Set.Ioo (𝒟.τD / 2) (𝒟.α / 2) := by
        have h1 := abs_lt.mp htv_close
        exact ⟨by linarith [ht.1, 𝒟.τD_pos], by linarith [ht.2, 𝒟.τD_le, 𝒟.α_pos]⟩
      obtain ⟨m', i', w', hm', hi', hw'0, hw'm', hu_eq, _, htv_eq⟩ :=
        𝒮.exists_backward_pullback hjj.2 huM htv_win (hφtv_u.symm ▸ hv.2)
      have hui' : u ∈ 𝒮.projRect l i' := ⟨𝒮.shadow w', ⟨w', hw'0, rfl⟩, hu_eq.symm⟩
      have hzCs := (hsig (Sum.inr (Sum.inl (i, i')))).mp
        ((mem_cutSet_stable 𝒮 hi hi').mpr ⟨hxi, u, ⟨hui, hui'⟩, hux⟩)
      obtain ⟨_, u', ⟨hu'i, hu'i'⟩, hu'z⟩ := (mem_cutSet_stable 𝒮 hi hi').mp hzCs
      have hu'O := 𝒮.projRect_subset_outerDisk_inter_Lambda hi hu'i
      have hzO : z ∈ 𝒟.outerDisk l ∩ Λ := ⟨𝒟.midDisk_subset_outerDisk l hzM.1, hzM.2⟩
      have hzu' : flowBracket P (𝒟.chartIdx l) (𝒟.center l) z u' = u' :=
        (𝒟.flowBracket_eq_right_iff hu'O hzO).mp hu'z
      let u'' := flowBracket P (𝒟.chartIdx l) (𝒟.center l) u' u
      have hu''_i' : u'' ∈ 𝒮.projRect l i' := 𝒮.projRect_bracket_closed hi' hu'i' hui'
      have hu''_u : flowBracket P (𝒟.chartIdx l) (𝒟.center l) u'' u = u'' :=
        B.flowBracket_left (𝒟.center_mem l) (𝒟.chart_cover l) hu'O.2 huO.2 huO.2
          (𝒟.dist_center_le_ρBrInner hu'O.1) (𝒟.dist_center_le_ρBrInner huO.1)
          (𝒟.dist_center_le_ρBrInner huO.1)
      have hu''_eq : u'' = flowBracket P (𝒟.chartIdx l) (𝒟.center l) z u := by
        dsimp only [u'']; rw [← hzu']
        exact B.flowBracket_left (𝒟.center_mem l) (𝒟.chart_cover l) hzO.2 hu'O.2 huO.2
          (𝒟.dist_center_le_ρBrInner hzO.1) (𝒟.dist_center_le_ρBrInner hu'O.1)
          (𝒟.dist_center_le_ρBrInner huO.1)
      obtain ⟨t'', ht''_close, hv''_j', _⟩ :=
        𝒮.backward_push_unstable_of_witness hi' hjj.2 hm' hw'0 hw'm' hu_eq htv_eq hu''_i' hu''_u
      let v'' := φ (-t'') u''
      have hv''O := 𝒮.projRect_subset_outerDisk_inter_Lambda hjj.2 hv''_j'
      have hmtz_icc : -t_z ∈ Set.Icc (-1 : ℝ) 1 := by
        have h1 := abs_lt.mp htz_close
        have hα1 : 𝒟.α ≤ 1 / 4 := 𝒟.α_le.trans (min_le_left _ _)
        exact ⟨by linarith [ht.2, 𝒟.τD_le, hα1], by linarith [ht.1, 𝒟.τD_pos]⟩
      have htv_tz : |t_v - t_z| ≤ B.τBr := by
        have htri := abs_sub (t_v - t) (t_z - t)
        rw [sub_sub_sub_cancel_right] at htri
        exact (by linarith : |t_v - t_z| ≤ 𝒟.τD / 40).trans (tauD_div_40_le_τBr 𝒟)
      have ht''_tz : |t'' - t_z| ≤ P.rBox / (4 * max P.BCh 1) := by
        have h1 := abs_lt.mp ht''_close
        have h2 := abs_lt.mp htv_close
        have h3 := abs_lt.mp htz_close
        have hle : |t'' - t_z| ≤ 3 * 𝒟.τD / 80 := abs_le.mpr ⟨by linarith, by linarith⟩
        exact hle.trans (three_tauD_div_80_le_rBox 𝒟)
      have hv''_eq : v'' = flowBracket P (𝒟.chartIdx k) (𝒟.center k) (φ (-t_z) z) v :=
        holonomy_bracket_eq 𝒟 hzM huM hφzO hvO hv''O.1 hmtz_icc htv_tz ht''_tz rfl
          (by rw [← hφtv_u, ← h.1.add_apply, show t_v - t_z + -t_v = -t_z by ring])
          (by rw [← hu''_eq]; dsimp only [v'']
              rw [← h.1.add_apply, show t'' - t_z + -t'' = -t_z by ring])
      have hφzj : φ (-t_z) z ∈ 𝒮.projRect k j := hrect_imp j hjj.1 hφxj
      have hv''_j : v'' ∈ 𝒮.projRect k j := by
        rw [hv''_eq]; exact 𝒮.projRect_bracket_closed hjj.1 hφzj hv.1
      refine (mem_cutSet_stable 𝒮 hjj.1 hjj.2).mpr ⟨hφzj, v'', ⟨hv''_j, hv''_j'⟩, ?_⟩
      rw [hv''_eq]
      calc flowBracket P (𝒟.chartIdx k) (𝒟.center k)
            (flowBracket P (𝒟.chartIdx k) (𝒟.center k) (φ (-t_z) z) v) (φ (-t_z) z)
          = flowBracket P (𝒟.chartIdx k) (𝒟.center k) (φ (-t_z) z) (φ (-t_z) z) :=
            B.flowBracket_left (𝒟.center_mem k) (𝒟.chart_cover k) hφzO.2 hvO.2 hφzO.2
              (𝒟.dist_center_le_ρBrInner hφzO.1) (𝒟.dist_center_le_ρBrInner hvO.1)
              (𝒟.dist_center_le_ρBrInner hφzO.1)
        _ = φ (-t_z) z :=
            B.flowBracket_self_of_mem_transDisk (𝒟.center_mem k) (𝒟.chart_cover k)
              hφzO.2 (𝒟.outerDisk_subset_rBox k hφzO.1) (𝒟.dist_center_le_ρBr hφzO.1)
    · rw [cutSet_stable_eq_empty 𝒮 hjj] at hκ; exact hκ.elim
  · by_cases hjj : j ∈ 𝒮.midIdx k ∧ j' ∈ 𝒮.midIdx k
    · obtain ⟨hφxj, v, hv, hyv⟩ := (mem_cutSet_unstable 𝒮 hjj.1 hjj.2).mp hκ
      have hvO := 𝒮.projRect_subset_outerDisk_inter_Lambda hjj.1 hv.1
      refine (mem_cutSet_unstable 𝒮 hjj.1 hjj.2).mpr ⟨hrect_imp j hjj.1 hφxj, v, hv, ?_⟩
      calc flowBracket P (𝒟.chartIdx k) (𝒟.center k) (φ (-t_z) z) v
          = flowBracket P (𝒟.chartIdx k) (𝒟.center k) (φ (-t_z) z)
              (flowBracket P (𝒟.chartIdx k) (𝒟.center k) (φ (-t) x) v) :=
            (B.flowBracket_right (𝒟.center_mem k) (𝒟.chart_cover k) hφzO.2 hφxO.2 hvO.2
              (𝒟.dist_center_le_ρBrInner hφzO.1) (𝒟.dist_center_le_ρBrInner hφxO.1)
              (𝒟.dist_center_le_ρBrInner hvO.1)).symm
        _ = flowBracket P (𝒟.chartIdx k) (𝒟.center k) (φ (-t_z) z) (φ (-t) x) := by rw [hyv]
        _ = φ (-t_z) z := hbr'
    · rw [cutSet_unstable_eq_empty 𝒮 hjj] at hκ; exact hκ.elim

/-- Bidirectional backward signature preservation along a local unstable fiber. -/
private lemma backward_sig_preserve
    (𝒮 : StepShadowCover 𝒟) {k l : Fin 𝒟.count} {σk : CutKey 𝒮 → Bool}
    {x z : M} {t : ℝ}
    (hxS : x ∈ 𝒮.secDisk l) (hzS : z ∈ 𝒮.secDisk l)
    (hsig : ∀ κ, x ∈ cutSet 𝒮 l κ ↔ z ∈ cutSet 𝒮 l κ)
    (hbr : flowBracket P (𝒟.chartIdx l) (𝒟.center l) z x = z)
    (ht : t ∈ Set.Ioo (3 * 𝒟.τD / 4) (7 * 𝒟.α / 16))
    (hφx : φ (-t) x ∈ sigCell 𝒮 k σk) :
    ∃ t_z : ℝ, |t_z - t| < 𝒟.τD / 80 ∧
      φ (-t_z) z ∈ 𝒮.secDisk k ∧
      flowBracket P (𝒟.chartIdx k) (𝒟.center k) (φ (-t_z) z) (φ (-t) x) = φ (-t_z) z ∧
      ∀ κ, φ (-t_z) z ∈ cutSet 𝒮 k κ ↔ σk κ = true := by
  have hxM := 𝒮.secDisk_subset_midDisk l hxS
  have hφxM := 𝒮.secDisk_subset_midDisk k hφx.1.1
  have hφxO : φ (-t) x ∈ 𝒟.outerDisk k ∩ Λ :=
    ⟨𝒟.midDisk_subset_outerDisk k hφxM.1, hφxM.2⟩
  obtain ⟨j₀, hj₀, hφxj₀⟩ := Set.mem_iUnion₂.mp hφx.1.1
  have hj₀_mid := 𝒮.coreIdx_subset_midIdx k hj₀
  have ht_win : t ∈ Set.Ioo (𝒟.τD / 2) (𝒟.α / 2) :=
    ⟨by linarith [ht.1, 𝒟.τD_pos], by linarith [ht.2, 𝒟.α_pos]⟩
  obtain ⟨m, i, w, hm, hi, hw0, hwm, hx_eq, _, ht_eq⟩ :=
    𝒮.exists_backward_pullback hj₀_mid hxM ht_win hφxj₀
  have hxi : x ∈ 𝒮.projRect l i := ⟨𝒮.shadow w, ⟨w, hw0, rfl⟩, hx_eq.symm⟩
  have hzi : z ∈ 𝒮.projRect l i := (mem_cutSet_rect 𝒮 hi).mp
    ((hsig (Sum.inl i)).mp ((mem_cutSet_rect 𝒮 hi).mpr hxi))
  obtain ⟨t_z, htz_close, hφzj₀, hbr'⟩ :=
    𝒮.backward_push_unstable_of_witness hi hj₀_mid hm hw0 hwm hx_eq ht_eq hzi hbr
  have hφzS : φ (-t_z) z ∈ 𝒮.secDisk k := Set.mem_iUnion₂.mpr ⟨j₀, hj₀, hφzj₀⟩
  have hφzM := 𝒮.secDisk_subset_midDisk k hφzS
  have hφzO : φ (-t_z) z ∈ 𝒟.outerDisk k ∩ Λ :=
    ⟨𝒟.midDisk_subset_outerDisk k hφzM.1, hφzM.2⟩
  have ht_ok : t ∈ Set.Ioo (5 * 𝒟.τD / 8) (15 * 𝒟.α / 32) :=
    ⟨by linarith [ht.1, 𝒟.τD_pos], by linarith [ht.2, 𝒟.α_pos]⟩
  have htz_ok : t_z ∈ Set.Ioo (5 * 𝒟.τD / 8) (15 * 𝒟.α / 32) := by
    have h1 := abs_lt.mp htz_close
    exact ⟨by linarith [ht.1, 𝒟.τD_pos], by linarith [ht.2, 𝒟.τD_le, 𝒟.α_pos]⟩
  have hxO : x ∈ 𝒟.outerDisk l ∩ Λ := ⟨𝒟.midDisk_subset_outerDisk l hxM.1, hxM.2⟩
  have hzO : z ∈ 𝒟.outerDisk l ∩ Λ :=
    ⟨𝒟.midDisk_subset_outerDisk l (𝒮.secDisk_subset_midDisk l hzS).1,
      (𝒮.secDisk_subset_midDisk l hzS).2⟩
  have hbr_rev : flowBracket P (𝒟.chartIdx l) (𝒟.center l) x z = x :=
    (𝒟.flowBracket_eq_left_iff hzO hxO).mp hbr
  have hbr'_rev :
      flowBracket P (𝒟.chartIdx k) (𝒟.center k) (φ (-t) x) (φ (-t_z) z) = φ (-t) x :=
    (𝒟.flowBracket_eq_left_iff hφzO hφxO).mp hbr'
  refine ⟨t_z, htz_close, hφzS, hbr', fun κ ↦ ?_⟩
  rw [← hφx.2 κ]
  exact ⟨fun h1 ↦ backward_sig_imp 𝒮 hzS hxS (fun κ' ↦ (hsig κ').symm) hbr_rev htz_ok
      (by rwa [abs_sub_comm]) hφzO hφxO hbr'_rev κ h1,
    fun h1 ↦ backward_sig_imp 𝒮 hxS hzS hsig hbr ht_ok htz_close hφxO hφzO hbr' κ h1⟩

/-- Backward closure transfer along a local unstable fiber in the window
`(7 * 𝒟.τD / 8, 13 * 𝒟.α / 32)`. -/
private lemma backward_push_mem_closure
    (𝒮 : StepShadowCover 𝒟) {k l : Fin 𝒟.count} {σk σl : CutKey 𝒮 → Bool}
    {x z : M} {t : ℝ}
    (hx : x ∈ sigCell 𝒮 l σl) (hz : z ∈ sigCell 𝒮 l σl)
    (hbr : flowBracket P (𝒟.chartIdx l) (𝒟.center l) z x = z)
    (ht : t ∈ Set.Ioo (7 * 𝒟.τD / 8) (13 * 𝒟.α / 32))
    (hφx : φ (-t) x ∈ sigCell 𝒮 k σk) :
    ∃ t_z : ℝ, |t_z - t| < 𝒟.τD / 80 ∧
      φ (-t_z) z ∈ closure (sigCell 𝒮 k σk) ∧
      (φ (-t_z) z ∉ rawBadDisk 𝒮 k → φ (-t_z) z ∈ sigCell 𝒮 k σk) ∧
      flowBracket P (𝒟.chartIdx k) (𝒟.center k) (φ (-t_z) z) (φ (-t) x) = φ (-t_z) z := by
  have hsig : ∀ κ, x ∈ cutSet 𝒮 l κ ↔ z ∈ cutSet 𝒮 l κ :=
    fun κ ↦ (hx.2 κ).trans (hz.2 κ).symm
  have ht_mid : t ∈ Set.Ioo (3 * 𝒟.τD / 4) (7 * 𝒟.α / 16) :=
    ⟨by linarith [ht.1, 𝒟.τD_pos], by linarith [ht.2, 𝒟.α_pos]⟩
  obtain ⟨t_z, htz_close, hφzS, hbr', hφz_sig⟩ :=
    backward_sig_preserve 𝒮 hx.1.1 hz.1.1 hsig hbr ht_mid hφx
  refine ⟨t_z, htz_close, ?_, fun hnb ↦ ⟨⟨hφzS, hnb⟩, hφz_sig⟩, hbr'⟩
  let y := φ (-t) x
  let z' := φ (-t_z) z
  let Dk := ↥(𝒟.outerDisk k ∩ Λ)
  have hyM := 𝒮.secDisk_subset_midDisk k hφx.1.1
  have hz'M := 𝒮.secDisk_subset_midDisk k hφzS
  have hyO : y ∈ 𝒟.outerDisk k ∩ Λ := ⟨𝒟.midDisk_subset_outerDisk k hyM.1, hyM.2⟩
  have hz'O : z' ∈ 𝒟.outerDisk k ∩ Λ := ⟨𝒟.midDisk_subset_outerDisk k hz'M.1, hz'M.2⟩
  rw [_root_.mem_closure_iff]
  intro U hUo hz'U
  obtain ⟨Wk, hWko, hWkeq⟩ := isOpen_sigCell 𝒮 k σk
  obtain ⟨Wmid, hWmid_o, hWmid_eq⟩ := isOpen_transDiskOpen_in_outerDisk 𝒟 k
    (div_le_self (𝒟.rad_pos k).le (le_trans (by norm_num) (four_le_bracketFac B)))
  obtain ⟨V1, hV1o, hV1sub, _, hV1pr⟩ :=
    open_proj_nhd 𝒮 l σl (by positivity [𝒟.τD_pos] : 0 < 𝒟.τD / 160)
  let ws : Dk → M := fun w ↦ flowBracket P (𝒟.chartIdx k) (𝒟.center k) y w.1
  have hcont_ws : Continuous ws := continuous_br_right 𝒟 k hyO
  have hws_z' : ws ⟨z', hz'O⟩ = y := (𝒟.flowBracket_eq_left_iff hz'O hyO).mp hbr'
  let f1 : Dk → M := fun w ↦ φ t_z w.1
  let f2 : Dk → M := fun w ↦ φ t (ws w)
  have hcont_f1 : Continuous f1 := (φ t_z).continuous.comp continuous_subtype_val
  have hcont_f2 : Continuous f2 := (φ t).continuous.comp hcont_ws
  have hf1_z' : f1 ⟨z', hz'O⟩ = z := by
    dsimp only [f1, z']; rw [← h.1.add_apply, add_neg_cancel, h.1.zero_apply]
  have hf2_z' : f2 ⟨z', hz'O⟩ = x := by
    dsimp only [f2]; rw [hws_z']; dsimp only [y]
    rw [← h.1.add_apply, add_neg_cancel, h.1.zero_apply]
  let O : Set Dk := ((Subtype.val : Dk → M) ⁻¹' (U ∩ Wmid)) ∩ (ws ⁻¹' Wk) ∩
    (f1 ⁻¹' V1) ∩ (f2 ⁻¹' V1)
  have hOo : IsOpen O :=
    ((((hUo.inter hWmid_o).preimage continuous_subtype_val).inter (hWko.preimage hcont_ws)).inter
      (hV1o.preimage hcont_f1)).inter (hV1o.preimage hcont_f2)
  have hz'O_mem : (⟨z', hz'O⟩ : Dk) ∈ O := by
    have hmid : z' ∈ Wmid := (by rw [← hWmid_eq]; exact ⟨secDisk_subset_midOpen 𝒮 k hφzS,
      hz'O.2⟩ : z' ∈ Wmid ∩ (𝒟.outerDisk k ∩ Λ)).1
    have hwk : y ∈ Wk :=
      (by rw [← hWkeq]; exact hφx : y ∈ Wk ∩ (𝒟.outerDisk k ∩ Λ)).1
    exact ⟨⟨⟨⟨hz'U, hmid⟩, by change ws ⟨z', hz'O⟩ ∈ Wk; rw [hws_z']; exact hwk⟩,
      by change f1 ⟨z', hz'O⟩ ∈ V1; rw [hf1_z']; exact hV1sub hz⟩,
      by change f2 ⟨z', hz'O⟩ ∈ V1; rw [hf2_z']; exact hV1sub hx⟩
  have hnot_bad : ¬(O ⊆ (Subtype.val : Dk → M) ⁻¹' rawBadDisk 𝒮 k) := fun hsub ↦ by
    have : (⟨z', hz'O⟩ : Dk) ∈ interior ((Subtype.val : Dk → M) ⁻¹' rawBadDisk 𝒮 k) :=
      mem_interior.mpr ⟨O, hsub, hOo, hz'O_mem⟩
    rw [empty_interior_rawBadDisk 𝒮 k] at this; exact this
  obtain ⟨w, hwO, hwnb⟩ := Set.not_subset.mp hnot_bad
  have hwM : w.1 ∈ 𝒟.midDisk k ∩ Λ := by
    have : w.1 ∈ transDiskOpen h 𝒜 (𝒟.chartIdx k) (𝒟.center k)
        (𝒟.rad k / bracketFac B) ∩ Λ := by
      rw [hWmid_eq]; exact ⟨hwO.1.1.1.2, w.2⟩
    exact ⟨transDiskOpen_subset_transDisk h 𝒜 _ _ _ this.1, this.2⟩
  have hws_O : ws w ∈ 𝒟.outerDisk k ∩ Λ :=
    (𝒟.flowBracket_mem_outerDisk_of_mem_midDisk hyM.2 hwM.2 hyM.1 hwM.1).1
  have hws_cell : ws w ∈ sigCell 𝒮 k σk := by rw [hWkeq]; exact ⟨hwO.1.1.2, hws_O⟩
  have hwsM := 𝒮.secDisk_subset_midDisk k hws_cell.1.1
  have hpr1 := hV1pr (f1 w) ⟨hwO.1.2, h.mem_of_flow _ w.2.2⟩
  have hpr2 := hV1pr (f2 w) ⟨hwO.2, h.mem_of_flow _ hws_O.2⟩
  let τ1 := timeToDisk h 𝒜 P.rBox (𝒟.chartIdx l) (𝒟.center l) (f1 w)
  let q := projToDisk h 𝒜 P.rBox (𝒟.chartIdx l) (𝒟.center l) (f1 w)
  let τ2 := timeToDisk h 𝒜 P.rBox (𝒟.chartIdx l) (𝒟.center l) (f2 w)
  let p := projToDisk h 𝒜 P.rBox (𝒟.chartIdx l) (𝒟.center l) (f2 w)
  have hq_cell : q ∈ sigCell 𝒮 l σl := hpr1.2.1
  have hp_cell : p ∈ sigCell 𝒮 l σl := hpr2.2.1
  have hqM := 𝒮.secDisk_subset_midDisk l hq_cell.1.1
  have hpM := 𝒮.secDisk_subset_midDisk l hp_cell.1.1
  have hqO : q ∈ 𝒟.outerDisk l ∩ Λ := ⟨𝒟.midDisk_subset_outerDisk l hqM.1, hqM.2⟩
  have hpO : p ∈ 𝒟.outerDisk l ∩ Λ := ⟨𝒟.midDisk_subset_outerDisk l hpM.1, hpM.2⟩
  let t1 := t_z + τ1
  let t2 := t + τ2
  have hφq_fwd : φ t1 w.1 = q := by
    dsimp only [t1, q, τ1]; rw [← hpr1.2.2]; dsimp only [f1]
    rw [← h.1.add_apply, add_comm]
  have hφp_fwd : φ t2 (ws w) = p := by
    dsimp only [t2, p, τ2]; rw [← hpr2.2.2]; dsimp only [f2]
    rw [← h.1.add_apply, add_comm]
  have hφq : φ (-t1) q = w.1 := by
    rw [← hφq_fwd, ← h.1.add_apply, neg_add_cancel, h.1.zero_apply]
  have hφp : φ (-t2) p = ws w := by
    rw [← hφp_fwd, ← h.1.add_apply, neg_add_cancel, h.1.zero_apply]
  have ht1_t2 : |t1 - t2| < 𝒟.τD / 40 := by
    have h1 := abs_lt.mp htz_close
    have h2 := abs_lt.mp hpr1.1
    have h3 := abs_lt.mp hpr2.1
    exact abs_lt.mpr ⟨by dsimp only [t1, t2, τ1, τ2]; linarith,
      by dsimp only [t1, t2, τ1, τ2]; linarith⟩
  have hbr_w_ws : flowBracket P (𝒟.chartIdx k) (𝒟.center k) w.1 (ws w) = w.1 := by
    calc flowBracket P (𝒟.chartIdx k) (𝒟.center k) w.1 (ws w)
        = flowBracket P (𝒟.chartIdx k) (𝒟.center k) w.1 w.1 :=
          B.flowBracket_right (𝒟.center_mem k) (𝒟.chart_cover k) w.2.2 hyO.2 w.2.2
            (𝒟.dist_center_le_ρBrInner w.2.1) (𝒟.dist_center_le_ρBrInner hyO.1)
            (𝒟.dist_center_le_ρBrInner w.2.1)
      _ = w.1 := B.flowBracket_self_of_mem_transDisk (𝒟.center_mem k) (𝒟.chart_cover k) w.2.2
            (𝒟.outerDisk_subset_rBox k w.2.1) (𝒟.dist_center_le_ρBr w.2.1)
  have ht1_icc : t1 ∈ Set.Icc (-1 : ℝ) 1 := by
    have h1 := abs_lt.mp htz_close
    have h2 := abs_lt.mp hpr1.1
    have hα1 : 𝒟.α ≤ 1 / 4 := 𝒟.α_le.trans (min_le_left _ _)
    exact ⟨by dsimp only [t1, τ1]; linarith [ht.1, 𝒟.τD_pos],
      by dsimp only [t1, τ1]; linarith [ht.2, 𝒟.τD_le, hα1]⟩
  have hqp_br : flowBracket P (𝒟.chartIdx l) (𝒟.center l) q p = q := by
    symm
    exact holonomy_bracket_eq 𝒟 hwM hwsM hqO hpO hqO.1 ht1_icc
      (ht1_t2.le.trans (tauD_div_40_le_τBr 𝒟))
      (by rw [abs_zero]; positivity [P.rBox_pos])
      hφq_fwd
      (by rw [← hφp_fwd, ← h.1.add_apply, sub_add_cancel])
      (by rw [hbr_w_ws, hφq_fwd, h.1.zero_apply])
  have ht2_win : t2 ∈ Set.Ioo (3 * 𝒟.τD / 4) (7 * 𝒟.α / 16) := by
    have h2 := abs_lt.mp hpr2.1
    exact ⟨by dsimp only [t2, τ2]; linarith [ht.1, 𝒟.τD_pos],
      by dsimp only [t2, τ2]; linarith [ht.2, 𝒟.τD_le, 𝒟.α_pos]⟩
  obtain ⟨t_q, htq_close, hφqS, _, hφq_sig⟩ :=
    backward_sig_preserve 𝒮 hp_cell.1.1 hq_cell.1.1
      (fun κ ↦ (hp_cell.2 κ).trans (hq_cell.2 κ).symm) hqp_br ht2_win (hφp.symm ▸ hws_cell)
  have htq_eq : t_q = t1 := by
    have hdiff : |-(t_q - t1)| ≤ 𝒟.τD := by
      rw [abs_neg]
      have htri := abs_sub (t_q - t2) (t1 - t2)
      rw [sub_sub_sub_cancel_right] at htri
      linarith [𝒟.τD_pos]
    have hφqO : φ (-t_q) q ∈ 𝒟.outerDisk k :=
      𝒟.midDisk_subset_outerDisk k (𝒮.secDisk_subset_midDisk k hφqS).1
    have hsh : φ (-(t_q - t1)) w.1 = φ (-t_q) q := by
      rw [← hφq, ← h.1.add_apply, show -(t_q - t1) + -t1 = -t_q by ring]
    exact sub_eq_zero.mp (neg_eq_zero.mp
      (𝒟.return_sep k k w.1 w.2.1 (-(t_q - t1)) hdiff (hsh.symm ▸ hφqO)).2)
  rw [htq_eq, hφq] at hφqS hφq_sig
  exact ⟨w.1, hwO.1.1.1.1, ⟨⟨hφqS, hwnb⟩, hφq_sig⟩⟩

/-- Backward Markov property for the first-return map on `markovSecSet 𝒮`. -/
public theorem backward_markov_sigCell
    (𝒮 : StepShadowCover 𝒟) {k l : Fin 𝒟.count} {σk σl : CutKey 𝒮 → Bool}
    {x z : M} (hx : x ∈ sigCell 𝒮 l σl) (hz : z ∈ sigCell 𝒮 l σl)
    (hbr : flowBracket P (𝒟.chartIdx l) (𝒟.center l) z x = z)
    (hret : firstRetMapBack 𝒟 (markovSecSet 𝒮) x ∈ sigCell 𝒮 k σk) :
    firstRetMapBack 𝒟 (markovSecSet 𝒮) z ∈ closure (sigCell 𝒮 k σk) ∧
    (firstRetMapBack 𝒟 (markovSecSet 𝒮) z ∈
        (markovSecSet 𝒮 \ ⋃ m : Fin 𝒟.count, badDisk 𝒮 m) →
      firstRetMapBack 𝒟 (markovSecSet 𝒮) z ∈ sigCell 𝒮 k σk) ∧
    flowBracket P (𝒟.chartIdx k) (𝒟.center k)
      (firstRetMapBack 𝒟 (markovSecSet 𝒮) z) (firstRetMapBack 𝒟 (markovSecSet 𝒮) x) =
        firstRetMapBack 𝒟 (markovSecSet 𝒮) z := by
  have hSp := markovSecSet_props 𝒮
  have hS_outer : markovSecSet 𝒮 ⊆ 𝒟.outerUnion ∩ Λ := fun _ hu ↦
    ⟨𝒟.midUnion_subset_outerUnion (hSp.2.2.2.1 hu).1, (hSp.2.2.2.1 hu).2⟩
  have hxS : x ∈ markovSecSet 𝒮 := by
    rw [hSp.2.2.2.2.1]; exact Set.mem_iUnion₂.mpr ⟨l, σl, subset_closure hx⟩
  have hzS : z ∈ markovSecSet 𝒮 := by
    rw [hSp.2.2.2.2.1]; exact Set.mem_iUnion₂.mpr ⟨l, σl, subset_closure hz⟩
  have hsp_x := firstRetTimeBack_spec 𝒟 hSp.1 hSp.2.1 hS_outer hxS
  let t := firstRetTimeBack 𝒟 (markovSecSet 𝒮) x
  have ht_win : t ∈ Set.Ioo (7 * 𝒟.τD / 8) (13 * 𝒟.α / 32) :=
    ⟨by linarith [hsp_x.1.1, 𝒟.τD_pos], by linarith [hsp_x.1.2, 𝒟.α_pos]⟩
  obtain ⟨t_z, htz_close, hφz_cl, hφz_nb, hbr'⟩ :=
    backward_push_mem_closure 𝒮 hx hz hbr ht_win hret
  have hφzS : φ (-t_z) z ∈ markovSecSet 𝒮 := by
    rw [hSp.2.2.2.2.1]; exact Set.mem_iUnion₂.mpr ⟨k, σk, hφz_cl⟩
  have htz_pos : 0 < t_z := by
    have h1 := abs_lt.mp htz_close; linarith [hsp_x.1.1, 𝒟.τD_pos]
  have htz_eq : firstRetTimeBack 𝒟 (markovSecSet 𝒮) z = t_z := by
    refine eq_firstRetTimeBack_of_hit 𝒟 hSp.1 hSp.2.1 hS_outer hzS htz_pos hφzS ?_
    intro s hs hsS
    have hs_gt : 𝒟.τD < s := by
      have h1 := 𝒟.tauD_lt_of_flow_mem_outerUnion (hS_outer hzS).1 (hS_outer hsS).1
        (neg_ne_zero.mpr hs.1.ne')
      rwa [abs_neg, abs_of_pos hs.1] at h1
    have htz_sub_s : 𝒟.τD < t_z - s := by
      have hφ_sh : φ (-(t_z - s)) (φ (-s) z) ∈ 𝒟.outerUnion := by
        rw [← h.1.add_apply, show -(t_z - s) + -s = -t_z by ring]; exact (hS_outer hφzS).1
      have h1 := 𝒟.tauD_lt_of_flow_mem_outerUnion (hS_outer hsS).1 hφ_sh
        (neg_ne_zero.mpr (sub_pos.mpr hs.2).ne')
      rwa [abs_neg, abs_of_pos (sub_pos.mpr hs.2)] at h1
    rw [hSp.2.2.2.2.1] at hsS
    obtain ⟨m, σm, hφsz_cl⟩ := Set.mem_iUnion₂.mp hsS
    obtain ⟨w, hw_mem, hw_lim⟩ := mem_closure_iff_seq_limit.mp hφsz_cl
    obtain ⟨Vl, hVlo, hVlsub, hVlΩ, hVlpr⟩ :=
      open_proj_nhd 𝒮 l σl (by positivity [𝒟.τD_pos] : 0 < 𝒟.τD / 160)
    have hlim_fwd : Tendsto (fun n ↦ φ s (w n)) atTop (𝓝 z) := by
      have h0 : φ s (φ (-s) z) = z := by rw [← h.1.add_apply, add_neg_cancel, h.1.zero_apply]
      simpa only [Function.comp_def, h0] using ((φ s).continuous.tendsto (φ (-s) z)).comp hw_lim
    have hev : ∀ᶠ n in atTop, φ s (w n) ∈ Vl :=
      hlim_fwd.eventually (hVlo.mem_nhds (hVlsub hz))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    let τ : ℕ → ℝ := fun n ↦
      timeToDisk h 𝒜 P.rBox (𝒟.chartIdx l) (𝒟.center l) (φ s (w (n + N)))
    let q : ℕ → M := fun n ↦
      projToDisk h 𝒜 P.rBox (𝒟.chartIdx l) (𝒟.center l) (φ s (w (n + N)))
    have hfpl := flowBoxDomain_props P (𝒟.center_mem l) (𝒟.chart_cover l)
    have hzM := 𝒮.secDisk_subset_midDisk l hz.1.1
    have hxM := 𝒮.secDisk_subset_midDisk l hx.1.1
    have hzO : z ∈ 𝒟.outerDisk l ∩ Λ := ⟨𝒟.midDisk_subset_outerDisk l hzM.1, hzM.2⟩
    have hxO : x ∈ 𝒟.outerDisk l ∩ Λ := ⟨𝒟.midDisk_subset_outerDisk l hxM.1, hxM.2⟩
    have hz_pr0 := projToDisk_flow_outerDisk 𝒟 hzO.1 (s := 0)
      (by rw [abs_zero]; positivity [P.rBox_pos])
    rw [h.1.zero_apply] at hz_pr0
    have hlim_shift : Tendsto (fun n ↦ φ s (w (n + N))) atTop (𝓝 z) :=
      hlim_fwd.comp (tendsto_add_atTop_nat N)
    have hq_lim : Tendsto q atTop (𝓝 z) := by
      have hc := hfpl.2.2.2.continuousAt (hVlo.mem_nhds (hVlsub hz) |>
        Filter.mem_of_superset <| hVlΩ)
      simpa only [Function.comp_def, hz_pr0.2.2] using hc.tendsto.comp hlim_shift
    have hq_cell : ∀ n, q n ∈ sigCell 𝒮 l σl := fun n ↦
      (hVlpr _ ⟨hN (n + N) (Nat.le_add_left N n),
        h.mem_of_flow _ (𝒮.secDisk_subset_midDisk m (hw_mem _).1.1).2⟩).2.1
    have hqO : ∀ n, q n ∈ 𝒟.outerDisk l ∩ Λ := fun n ↦
      let hm := 𝒮.secDisk_subset_midDisk l (hq_cell n).1.1
      ⟨𝒟.midDisk_subset_outerDisk l hm.1, hm.2⟩
    let p : ℕ → M := fun n ↦ flowBracket P (𝒟.chartIdx l) (𝒟.center l) x (q n)
    have hp_cell : ∀ n, p n ∈ sigCell 𝒮 l σl := fun n ↦
      sigCell_bracket_closed 𝒮 hx (hq_cell n)
    have hxz_eq : flowBracket P (𝒟.chartIdx l) (𝒟.center l) x z = x :=
      (𝒟.flowBracket_eq_left_iff hzO hxO).mp hbr
    have hp_lim : Tendsto p atTop (𝓝 x) := by
      have hq_sub : Tendsto (fun n ↦ (⟨q n, hqO n⟩ : ↥(𝒟.outerDisk l ∩ Λ)))
          atTop (𝓝 ⟨z, hzO⟩) := tendsto_subtype_rng.mpr hq_lim
      have hc := (continuous_br_right 𝒟 l hxO).tendsto ⟨z, hzO⟩
      simpa only [Function.comp_def, hxz_eq] using hc.comp hq_sub
    have hex_r : ∀ n, ∃ r_n : ℝ, r_n ∈ Set.Icc (s - 𝒟.τD / 40) (s + 𝒟.τD / 40) ∧
        φ (-r_n) (p n) ∈ markovSecSet 𝒮 := fun n ↦ by
      have hprn := hVlpr _ ⟨hN (n + N) (Nat.le_add_left N n),
        h.mem_of_flow _ (𝒮.secDisk_subset_midDisk m (hw_mem _).1.1).2⟩
      have hpq_br : flowBracket P (𝒟.chartIdx l) (𝒟.center l) (p n) (q n) = p n :=
        B.flowBracket_left (𝒟.center_mem l) (𝒟.chart_cover l) hxO.2 (hqO n).2 (hqO n).2
          (𝒟.dist_center_le_ρBrInner hxO.1) (𝒟.dist_center_le_ρBrInner (hqO n).1)
          (𝒟.dist_center_le_ρBrInner (hqO n).1)
      have hs'_win : s + τ n ∈ Set.Ioo (7 * 𝒟.τD / 8) (13 * 𝒟.α / 32) := by
        have h1 := abs_lt.mp hprn.1
        have h2 := abs_lt.mp htz_close
        exact ⟨by dsimp only [τ]; linarith [𝒟.τD_pos],
          by dsimp only [τ]; linarith [hsp_x.1.2, 𝒟.τD_le, 𝒟.α_pos]⟩
      have hφq_eq : φ (-(s + τ n)) (q n) = w (n + N) := by
        have hsum : -(s + τ n) + τ n + s = 0 := by ring
        dsimp only [q]
        rw [← hprn.2.2, ← h.1.add_apply, ← h.1.add_apply, hsum, h.1.zero_apply]
      obtain ⟨r_n, hr_close, hφp_cl, _, _⟩ :=
        backward_push_mem_closure 𝒮 (hq_cell n) (hp_cell n) hpq_br hs'_win
          (hφq_eq.symm ▸ hw_mem (n + N))
      have h1 := abs_lt.mp hr_close
      have h2 := abs_lt.mp hprn.1
      refine ⟨r_n, ⟨by dsimp only [τ] at h1; linarith [𝒟.τD_pos],
          by dsimp only [τ] at h1; linarith [𝒟.τD_pos]⟩, ?_⟩
      rw [hSp.2.2.2.2.1]; exact Set.mem_iUnion₂.mpr ⟨m, σm, hφp_cl⟩
    choose r_seq hr_mem hφp_mem using hex_r
    obtain ⟨r₀, hr₀_mem, ψ, hψ_mono, hr_lim⟩ := isCompact_Icc.tendsto_subseq hr_mem
    have hφ_lim : Tendsto (fun n ↦ φ (-r_seq (ψ n)) (p (ψ n))) atTop (𝓝 (φ (-r₀) x)) :=
      (h.1.contMDiff.continuous.tendsto (-r₀, x)).comp
        (hr_lim.neg.prodMk_nhds (hp_lim.comp hψ_mono.tendsto_atTop))
    have hφr₀S : φ (-r₀) x ∈ markovSecSet 𝒮 :=
      hSp.1.isClosed.mem_of_tendsto hφ_lim (Eventually.of_forall fun n ↦ hφp_mem (ψ n))
    have hr₀_ioo : r₀ ∈ Set.Ioo (0 : ℝ) t := by
      have h1 := abs_lt.mp htz_close
      exact ⟨by linarith [hr₀_mem.1, hs_gt, 𝒟.τD_pos],
        by linarith [hr₀_mem.2, htz_sub_s, 𝒟.τD_pos]⟩
    exact hsp_x.2.2 r₀ hr₀_ioo hφr₀S
  have hmap_eq : firstRetMapBack 𝒟 (markovSecSet 𝒮) z = φ (-t_z) z := by
    rw [firstRetMapBack_eq, htz_eq]
  rw [hmap_eq]
  have hφz_sec : φ (-t_z) z ∈ 𝒮.secDisk k :=
    closure_minimal (s := sigCell 𝒮 k σk) (fun _ hu ↦ hu.1.1)
      (𝒮.isCompact_secDisk k).isClosed hφz_cl
  refine ⟨hφz_cl, fun hmem ↦ hφz_nb fun hbad ↦
    hmem.2 (Set.mem_iUnion.mpr ⟨k, hφz_sec, hbad⟩), hbr'⟩

end BackwardMarkov

end Dynamics
