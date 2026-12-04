/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.QuantitativeRectifiability.CoronaParams

/-!
# Layered Corona Decomposition and Flat/Bad Packing Bounds

This module builds the recursive layered Corona decomposition `coronaLayer`, establishes global
cube uniqueness, tree-node disjointness, and `IsCoronaLayerStep` on the interior root cube
containing `0`, and proves uniform packing bounds for the scale-truncated bad measure `SB(N)`
and flat measure `SF(N)`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped NNReal ENNReal RealInnerProductSpace

namespace MeasureTheory

@[expose] public section

variable {n : ℕ}

section LayeredCorona

variable {C C_Riesz : ℝ} (P : CoronaParams n C)

/-- Single-layer child operator for the layered Corona decomposition on cubes intersecting
`ball 0 R₀`. -/
noncomputable def CoronaParams.stepChildren (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hKE : K ⊆ E) (hE : IsADRegularSetWith n C E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    (R₀ : ℝ) (p : ℕ × EuclideanSpace ℝ (Fin (n + 1))) :
    Set (ℕ × EuclideanSpace ℝ (Fin (n + 1))) :=
  @dite _ (P.kInit ≤ p.1 ∧ p.2 ∈ H.net p.1) (Classical.propDecidable _) (fun hp ↦
    @dite _ (P.IsFlatGood E R₀ p.1 p.2) (Classical.propDecidable _) (fun hfg ↦
      {q | (P.buildFlatTree hn hC_Riesz H hKE hE hdiam hRiesz hp.1 hp.2 hfg).IsStop q.1 q.2})
    (fun _ ↦ @ite _ (P.IsNonFlat E R₀ p.1 p.2) (Classical.propDecidable _)
      (↑(escapeFinset H (fun k' y ↦ P.IsFlatGood E R₀ k' y ∨ P.IsBad E R₀ k' y)
        (P.KEsc + 1) p.1 p.2))
      {q | q.1 = p.1 + 1 ∧ q.2 ∈ H.children p.1 p.2 ∧
        (H.cube q.1 q.2 ∩ Metric.ball 0 R₀).Nonempty}))
    (fun _ ↦ ∅)

lemma CoronaParams.stepChildren_of_flatGood (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hKE : K ⊆ E) (hE : IsADRegularSetWith n C E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    {R₀ : ℝ} {p : ℕ × EuclideanSpace ℝ (Fin (n + 1))}
    (hp1 : P.kInit ≤ p.1) (hp2 : p.2 ∈ H.net p.1) (hfg : P.IsFlatGood E R₀ p.1 p.2) :
    P.stepChildren hn hC_Riesz H hKE hE hdiam hRiesz R₀ p =
      {q | (P.buildFlatTree hn hC_Riesz H hKE hE hdiam hRiesz hp1 hp2 hfg).IsStop q.1 q.2} := by
  simp only [CoronaParams.stepChildren, hp1, hp2, and_self, hfg, ↓reduceDIte]

lemma CoronaParams.stepChildren_of_nonFlat (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hKE : K ⊆ E) (hE : IsADRegularSetWith n C E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    {R₀ : ℝ} {p : ℕ × EuclideanSpace ℝ (Fin (n + 1))}
    (hp1 : P.kInit ≤ p.1) (hp2 : p.2 ∈ H.net p.1) (hnf : P.IsNonFlat E R₀ p.1 p.2) :
    P.stepChildren hn hC_Riesz H hKE hE hdiam hRiesz R₀ p =
      ↑(escapeFinset H (fun k' y ↦ P.IsFlatGood E R₀ k' y ∨ P.IsBad E R₀ k' y)
        (P.KEsc + 1) p.1 p.2) := by
  simp only [CoronaParams.stepChildren, hp1, hp2, and_self, hnf.2, hnf, ↓reduceDIte, ↓reduceIte]

lemma CoronaParams.stepChildren_of_bad (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hKE : K ⊆ E) (hE : IsADRegularSetWith n C E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    {R₀ : ℝ} {p : ℕ × EuclideanSpace ℝ (Fin (n + 1))}
    (hp1 : P.kInit ≤ p.1) (hp2 : p.2 ∈ H.net p.1) (hbad : P.IsBad E R₀ p.1 p.2) :
    P.stepChildren hn hC_Riesz H hKE hE hdiam hRiesz R₀ p =
      {q | q.1 = p.1 + 1 ∧ q.2 ∈ H.children p.1 p.2 ∧
        (H.cube q.1 q.2 ∩ Metric.ball 0 R₀).Nonempty} := by
  have hfg : ¬ P.IsFlatGood E R₀ p.1 p.2 := fun h ↦ h.1 hbad
  have hnf : ¬ P.IsNonFlat E R₀ p.1 p.2 := fun h ↦ h.1 hbad
  simp only [CoronaParams.stepChildren, hp1, hp2, and_self, hfg, hnf, ↓reduceDIte, ↓reduceIte]

private lemma ennreal_sum_union_le {α : Type*} [DecidableEq α] (s t : Finset α)
    (f : α → ℝ≥0∞) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union Finset.disjoint_sdiff]
  exact add_le_add_right (Finset.sum_le_sum_of_subset Finset.sdiff_subset) _

private lemma ennreal_sum_biUnion_le {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ≥0∞) :
    ∑ y ∈ s.biUnion t, f y ≤ ∑ x ∈ s, ∑ y ∈ t x, f y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (ennreal_sum_union_le (t a) (s.biUnion t) f).trans (add_le_add_right ih _)

/-- Recursive layered Corona decomposition `L_full : ℕ → Set (ℕ × ℝ^{n+1})` covering
`E ∩ ball 0 R₀`. -/
noncomputable def CoronaParams.coronaLayer (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hKE : K ⊆ E) (hE : IsADRegularSetWith n C E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    (R₀ : ℝ) (j : ℕ) : Set (ℕ × EuclideanSpace ℝ (Fin (n + 1))) :=
  Nat.rec
    {p | p.1 = P.kInit ∧ p.2 ∈ H.net P.kInit ∧
      (H.cube p.1 p.2 ∩ Metric.ball 0 R₀).Nonempty}
    (fun _ prev ↦ ⋃ p ∈ prev, P.stepChildren hn hC_Riesz H hKE hE hdiam hRiesz R₀ p)
    j

@[simp] lemma CoronaParams.coronaLayer_zero (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hKE : K ⊆ E) (hE : IsADRegularSetWith n C E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    (R₀ : ℝ) :
    P.coronaLayer hn hC_Riesz H hKE hE hdiam hRiesz R₀ 0 =
      {p | p.1 = P.kInit ∧ p.2 ∈ H.net P.kInit ∧
        (H.cube p.1 p.2 ∩ Metric.ball 0 R₀).Nonempty} := rfl

@[simp] lemma CoronaParams.coronaLayer_succ (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hKE : K ⊆ E) (hE : IsADRegularSetWith n C E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    (R₀ : ℝ) (j : ℕ) :
    P.coronaLayer hn hC_Riesz H hKE hE hdiam hRiesz R₀ (j + 1) =
      ⋃ p ∈ P.coronaLayer hn hC_Riesz H hKE hE hdiam hRiesz R₀ j,
        P.stepChildren hn hC_Riesz H hKE hE hdiam hRiesz R₀ p := rfl

/-- Basic invariants of `P.stepChildren`: strict scale increase, net membership, cube inclusion,
intersection with `ball 0 R₀`, and pairwise disjointness. -/
lemma CoronaParams.stepChildren_spec (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hKcl : IsClosed K) (hKE : K ⊆ E) (hE : IsADRegularSetWith n C E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    (R₀ : ℝ) {p : ℕ × EuclideanSpace ℝ (Fin (n + 1))}
    (hp1 : P.kInit ≤ p.1) (hp2 : p.2 ∈ H.net p.1) :
    let ch := P.stepChildren hn hC_Riesz H hKE hE hdiam hRiesz R₀ p
    (∀ q ∈ ch, p.1 < q.1 ∧ q.2 ∈ H.net q.1 ∧ H.cube q.1 q.2 ⊆ H.cube p.1 p.2 ∧
      (H.cube q.1 q.2 ∩ Metric.ball 0 R₀).Nonempty) ∧
    ch.PairwiseDisjoint (fun q ↦ H.cube q.1 q.2) := by
  intro ch
  by_cases hfg : P.IsFlatGood E R₀ p.1 p.2
  · rw [show ch = _ from P.stepChildren_of_flatGood hn hC_Riesz H hKE hE hdiam hRiesz hp1 hp2 hfg]
    set T := P.buildFlatTree hn hC_Riesz H hKE hE hdiam hRiesz hp1 hp2 hfg
    refine ⟨fun q hq ↦ ?_, fun q₁ hq₁ q₂ hq₂ hne ↦ T.pairwiseDisjoint_stop hq₁ hq₂ hne⟩
    have hst_prop := P.buildFlatTree_stop_prop hn hC_Riesz H hKE hE hdiam hRiesz hp1 hp2 hfg
      q.1 q.2 hq
    refine ⟨hq.1, hq.2.1, T.isStop_subset_root hq,
      ⟨q.2, H.self_mem_cube hKcl hq.2.1, hst_prop.2.2.1 (H.self_mem_cube hKcl hq.2.1)⟩⟩
  · by_cases hnf : P.IsNonFlat E R₀ p.1 p.2
    · rw [show ch = _ from P.stepChildren_of_nonFlat hn hC_Riesz H hKE hE hdiam hRiesz hp1 hp2 hnf]
      set StopC := fun k' y ↦ P.IsFlatGood E R₀ k' y ∨ P.IsBad E R₀ k' y
      have hsp := escapeFinset_spec H StopC (P.KEsc + 1) p.1 p.2 hp2
      have hnb := (P.not_isBad_iff E R₀ p.1 p.2).mp hnf.1
      refine ⟨fun q hq ↦ ?_, hsp.2.2⟩
      rw [Finset.mem_coe] at hq
      obtain ⟨_, _, hq_net, hq_anc, hq_sub, hq_gt, _, _⟩ := hsp.1 q hq
      have hgt : p.1 < q.1 := hq_gt (by omega)
      have hint := interior_descendant_prop H hgt hq_net hq_anc hnb.1
      exact ⟨hgt, hq_net, hq_sub,
        ⟨q.2, H.self_mem_cube hKcl hq_net, hint.2.2 (H.self_mem_cube hKcl hq_net)⟩⟩
    · have hbad : P.IsBad E R₀ p.1 p.2 := by
        by_contra hnb; exact hnf ⟨hnb, hfg⟩
      rw [show ch = _ from P.stepChildren_of_bad hn hC_Riesz H hKE hE hdiam hRiesz hp1 hp2 hbad]
      refine ⟨fun q ⟨hq1, hq2, hqne⟩ ↦ ?_, fun q₁ hq₁ q₂ hq₂ hne ↦ ?_⟩
      · have hm := H.mem_children_iff.mp hq2
        refine ⟨by omega, hq1 ▸ hm.1, ?_, hqne⟩
        rw [hq1, H.cube_eq_biUnion_children p.1 hp2]
        exact subset_biUnion_of_mem hq2
      · rcases q₁ with ⟨k₁, x₁⟩; rcases q₂ with ⟨k₂, x₂⟩
        have hk₁ : k₁ = p.1 + 1 := hq₁.1
        have hk₂ : k₂ = p.1 + 1 := hq₂.1
        subst hk₁; subst hk₂
        have hxne : x₁ ≠ x₂ := fun heq ↦ hne (Prod.ext rfl heq)
        exact H.pairwiseDisjoint_cube (p.1 + 1) (H.mem_children_iff.mp hq₁.2.1).1
          (H.mem_children_iff.mp hq₂.2.1).1 hxne

/-- Layer invariants for `P.coronaLayer`: scale growth `k_init + j ≤ k`, net membership, norm
bound `‖q‖ ≤ 3`, cube membership in `closedBall 0 3`, and pairwise disjointness in each layer. -/
lemma CoronaParams.coronaLayer_spec (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hK : K = E ∩ Metric.closedBall 0 4) (hE : IsADRegularSetWith n C E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    {R₀ : ℝ} (hR₀ : R₀ ∈ Set.Icc (2 : ℝ) (5 / 2)) :
    let hKE : K ⊆ E := by rw [hK]; exact inter_subset_left
    let L := P.coronaLayer hn hC_Riesz H hKE hE hdiam hRiesz R₀
    ∀ j : ℕ,
      (∀ p ∈ L j, P.kInit + j ≤ p.1 ∧ p.2 ∈ H.net p.1 ∧ ‖p.2‖ ≤ 3 ∧
        (H.cube p.1 p.2 ∩ Metric.ball 0 R₀).Nonempty ∧
        H.cube p.1 p.2 ⊆ E ∩ Metric.closedBall 0 3) ∧
      (L j).PairwiseDisjoint (fun p ↦ H.cube p.1 p.2) := by
  intro hKE L j
  have hKcl : IsClosed K := by rw [hK]; exact hE.isClosed.inter Metric.isClosed_closedBall
  have hnorm3 : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))), P.kInit ≤ k →
      (H.cube k x ∩ Metric.ball 0 R₀).Nonempty →
      ‖x‖ ≤ 3 ∧ H.cube k x ⊆ E ∩ Metric.closedBall 0 3 := by
    intro k x hk ⟨z₀, hz₀c, hz₀B⟩
    have hsc : tenScale k ≤ 1 / 40 := by
      have := dyadicScale_antitone hk; linarith [P.hk_init_20]
    have hz₀_norm : ‖z₀‖ < 5 / 2 := by
      have h1 : ‖z₀‖ < R₀ := by simpa [Metric.mem_ball, dist_zero_right] using hz₀B
      linarith [hR₀.2]
    have hdz₀ : dist x z₀ ≤ (10 / 9 : ℝ) * tenScale k := by
      rw [dist_comm]; exact Metric.mem_closedBall.mp (H.cube_subset_closedBall k x hz₀c)
    have hx_norm : ‖x‖ ≤ ‖z₀‖ + dist x z₀ := by
      simpa [dist_eq_norm, norm_sub_rev] using norm_le_norm_add_norm_sub' x z₀
    refine ⟨by linarith, fun z hz ↦ ⟨hKE (H.cube_subset_K hKcl k x hz), ?_⟩⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hdz : dist z x ≤ (10 / 9 : ℝ) * tenScale k :=
      Metric.mem_closedBall.mp (H.cube_subset_closedBall k x hz)
    have htz : ‖z‖ ≤ ‖x‖ + dist z x := by
      simpa [dist_eq_norm, norm_sub_rev] using norm_le_norm_add_norm_sub' z x
    linarith
  induction j with
  | zero =>
    refine ⟨fun p hp ↦ ?_, fun p₁ hp₁ p₂ hp₂ hne ↦ ?_⟩
    · have hp1 : p.1 = P.kInit := hp.1
      have h1 : P.kInit + 0 ≤ p.1 := by omega
      have h2 : p.2 ∈ H.net p.1 := by rw [hp1]; exact hp.2.1
      have h3 := hnorm3 p.1 p.2 (by omega) hp.2.2
      exact ⟨h1, h2, h3.1, hp.2.2, h3.2⟩
    · rcases p₁ with ⟨k₁, x₁⟩; rcases p₂ with ⟨k₂, x₂⟩
      dsimp only [L, CoronaParams.coronaLayer] at hp₁ hp₂
      have hk₁ : k₁ = P.kInit := hp₁.1
      have hk₂ : k₂ = P.kInit := hp₂.1
      subst hk₁; subst hk₂
      have hxne : x₁ ≠ x₂ := fun heq ↦ hne (Prod.ext rfl heq)
      exact H.pairwiseDisjoint_cube P.kInit hp₁.2.1 hp₂.2.1 hxne
  | succ j ih =>
    refine ⟨fun q hq ↦ ?_, fun q₁ hq₁ q₂ hq₂ hne ↦ ?_⟩
    · rw [show L (j + 1) = ⋃ p ∈ L j, P.stepChildren hn hC_Riesz H hKE hE hdiam hRiesz R₀ p
        from rfl, mem_iUnion₂] at hq
      obtain ⟨p, hp, hq_ch⟩ := hq
      have hp_sp := ih.1 p hp
      have hcs := (P.stepChildren_spec hn hC_Riesz H hKcl hKE hE hdiam hRiesz R₀
        (by omega : P.kInit ≤ p.1) hp_sp.2.1).1 q hq_ch
      have h3 := hnorm3 q.1 q.2 (by omega) hcs.2.2.2
      exact ⟨by omega, hcs.2.1, h3.1, hcs.2.2.2, h3.2⟩
    · rw [show L (j + 1) = ⋃ p ∈ L j, P.stepChildren hn hC_Riesz H hKE hE hdiam hRiesz R₀ p
        from rfl, mem_iUnion₂] at hq₁ hq₂
      obtain ⟨p₁, hp₁, hq₁_ch⟩ := hq₁
      obtain ⟨p₂, hp₂, hq₂_ch⟩ := hq₂
      have hp₁_sp := ih.1 p₁ hp₁
      have hp₂_sp := ih.1 p₂ hp₂
      by_cases hpeq : p₁ = p₂
      · subst hpeq
        exact (P.stepChildren_spec hn hC_Riesz H hKcl hKE hE hdiam hRiesz R₀
          (by omega : P.kInit ≤ p₁.1) hp₁_sp.2.1).2 hq₁_ch hq₂_ch hne
      · have hsub1 := ((P.stepChildren_spec hn hC_Riesz H hKcl hKE hE hdiam hRiesz R₀
          (by omega : P.kInit ≤ p₁.1) hp₁_sp.2.1).1 q₁ hq₁_ch).2.2.1
        have hsub2 := ((P.stepChildren_spec hn hC_Riesz H hKcl hKE hE hdiam hRiesz R₀
          (by omega : P.kInit ≤ p₂.1) hp₂_sp.2.1).1 q₂ hq₂_ch).2.2.1
        exact (ih.2 hp₁ hp₂ hpeq).mono hsub1 hsub2

/-- Strict descent between distinct layers: if `j₁ < j₂`, `p₁ ∈ L j₁`, `p₂ ∈ L j₂`, and
`H.cube p₂ ∩ H.cube p₁` is nonempty, then `p₁.1 < p₂.1` and `H.cube p₂ ⊆ H.cube p₁`. In
particular, distinct layers are disjoint sets of cubes. -/
lemma CoronaParams.coronaLayer_strict_descent (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hK : K = E ∩ Metric.closedBall 0 4) (hE : IsADRegularSetWith n C E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    {R₀ : ℝ} (hR₀ : R₀ ∈ Set.Icc (2 : ℝ) (5 / 2)) :
    let hKE : K ⊆ E := by rw [hK]; exact inter_subset_left
    let L := P.coronaLayer hn hC_Riesz H hKE hE hdiam hRiesz R₀
    ∀ {j₁ j₂ : ℕ}, j₁ < j₂ → ∀ {p₁ p₂}, p₁ ∈ L j₁ → p₂ ∈ L j₂ →
      (H.cube p₂.1 p₂.2 ∩ H.cube p₁.1 p₁.2).Nonempty →
      p₁.1 < p₂.1 ∧ H.cube p₂.1 p₂.2 ⊆ H.cube p₁.1 p₁.2 ∧
        ∃ s ∈ P.stepChildren hn hC_Riesz H hKE hE hdiam hRiesz R₀ p₁,
          s.1 ≤ p₂.1 ∧ H.cube p₂.1 p₂.2 ⊆ H.cube s.1 s.2 := by
  intro hKE L j₁ j₂ hlt
  have hKcl : IsClosed K := by rw [hK]; exact hE.isClosed.inter Metric.isClosed_closedBall
  have hsp := P.coronaLayer_spec hn hC_Riesz H hK hE hdiam hRiesz hR₀
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
  clear hlt
  induction d with
  | zero =>
    intro p₁ p₂ hp₁ hp₂ ⟨z, hz2, hz1⟩
    rw [add_zero] at hp₂
    change p₂ ∈ ⋃ p ∈ L j₁, P.stepChildren hn hC_Riesz H hKE hE hdiam hRiesz R₀ p at hp₂
    rw [mem_iUnion₂] at hp₂
    obtain ⟨p', hp', hp₂_ch⟩ := hp₂
    have hp'_sp := (hsp j₁).1 p' hp'
    have hcs := (P.stepChildren_spec hn hC_Riesz H hKcl hKE hE hdiam hRiesz R₀
      (by omega : P.kInit ≤ p'.1) hp'_sp.2.1).1 p₂ hp₂_ch
    have hpeq : p' = p₁ := by
      by_contra hne
      exact Set.disjoint_left.mp ((hsp j₁).2 hp' hp₁ hne) (hcs.2.2.1 hz2) hz1
    subst hpeq
    exact ⟨hcs.1, hcs.2.2.1, p₂, hp₂_ch, le_rfl, Subset.rfl⟩
  | succ d ih =>
    intro p₁ p₂ hp₁ hp₂ ⟨z, hz2, hz1⟩
    change p₂ ∈ ⋃ p ∈ L (j₁ + 1 + d),
      P.stepChildren hn hC_Riesz H hKE hE hdiam hRiesz R₀ p at hp₂
    rw [mem_iUnion₂] at hp₂
    obtain ⟨q, hq, hp₂_ch⟩ := hp₂
    have hq_sp := (hsp (j₁ + 1 + d)).1 q hq
    have hcs := (P.stepChildren_spec hn hC_Riesz H hKcl hKE hE hdiam hRiesz R₀
      (by omega : P.kInit ≤ q.1) hq_sp.2.1).1 p₂ hp₂_ch
    obtain ⟨h1, h2, s, hs_ch, hs_le, hs_sub⟩ := ih hp₁ hq ⟨z, hcs.2.2.1 hz2, hz1⟩
    exact ⟨h1.trans hcs.1, hcs.2.2.1.trans h2, s, hs_ch, hs_le.trans hcs.1.le,
      hcs.2.2.1.trans hs_sub⟩

/-- Distinct layers of `P.coronaLayer` are disjoint sets of cubes. -/
lemma CoronaParams.coronaLayer_disjoint (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hK : K = E ∩ Metric.closedBall 0 4) (hE : IsADRegularSetWith n C E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    {R₀ : ℝ} (hR₀ : R₀ ∈ Set.Icc (2 : ℝ) (5 / 2)) {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) :
    let hKE : K ⊆ E := by rw [hK]; exact inter_subset_left
    Disjoint (P.coronaLayer hn hC_Riesz H hKE hE hdiam hRiesz R₀ j₁)
      (P.coronaLayer hn hC_Riesz H hKE hE hdiam hRiesz R₀ j₂) := by
  intro hKE
  have hKcl : IsClosed K := by rw [hK]; exact hE.isClosed.inter Metric.isClosed_closedBall
  have hsp := P.coronaLayer_spec hn hC_Riesz H hK hE hdiam hRiesz hR₀
  refine Set.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
  have hne_c : (H.cube p.1 p.2 ∩ H.cube p.1 p.2).Nonempty :=
    ⟨p.2, H.self_mem_cube hKcl ((hsp j₁).1 p hp1).2.1,
      H.self_mem_cube hKcl ((hsp j₁).1 p hp1).2.1⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (lt_irrefl p.1)
      (P.coronaLayer_strict_descent hn hC_Riesz H hK hE hdiam hRiesz hR₀ hlt hp1 hp2 hne_c).1
  · exact (lt_irrefl p.1)
      (P.coronaLayer_strict_descent hn hC_Riesz H hK hE hdiam hRiesz hR₀ hgt hp2 hp1 hne_c).1

/-- For the root cube `(k_init, q₀)` containing `0`, restricting `P.coronaLayer` to subcubes of
`H.cube k_init q₀` yields a valid `IsCoronaLayerStep` hierarchy with branching bound
`(21 ^ (n + 1)) ^ (K_esc + 1)`. -/
lemma CoronaParams.coronaLayer_root_isStep (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hK : K = E ∩ Metric.closedBall 0 4) (hE : IsADRegularSetWith n C E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    {R₀ : ℝ} (hR₀ : R₀ ∈ Set.Icc (2 : ℝ) (5 / 2))
    {q₀ : EuclideanSpace ℝ (Fin (n + 1))} (hq₀ : q₀ ∈ H.net P.kInit)
    (h0_in : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ H.cube P.kInit q₀) :
    let hKE : K ⊆ E := by rw [hK]; exact inter_subset_left
    let L := P.coronaLayer hn hC_Riesz H hKE hE hdiam hRiesz R₀
    let L_root : ℕ → Set (ℕ × EuclideanSpace ℝ (Fin (n + 1))) :=
      fun j ↦ {p ∈ L j | H.cube p.1 p.2 ⊆ H.cube P.kInit q₀}
    (P.kInit, q₀) ∈ L_root 0 ∧
      ∀ j : ℕ, ∀ p ∈ L_root j,
        IsCoronaLayerStep (E := E) H P.ε₂ P.α ((21 ^ (n + 1)) ^ (P.KEsc + 1))
          (L_root (j + 1)) p.1 p.2 := by
  intro hKE L L_root
  have hKcl : IsClosed K := by rw [hK]; exact hE.isClosed.inter Metric.isClosed_closedBall
  have hsp := P.coronaLayer_spec hn hC_Riesz H hK hE hdiam hRiesz hR₀
  have hq₀_int : ‖q₀‖ < R₀ - 20 * tenScale P.kInit := by
    have hd : dist (0 : EuclideanSpace ℝ (Fin (n + 1))) q₀ ≤ (10 / 9 : ℝ) * tenScale P.kInit :=
      Metric.mem_closedBall.mp (H.cube_subset_closedBall P.kInit q₀ h0_in)
    rw [dist_zero_left] at hd
    linarith [hR₀.1, P.hk_init_20, tenScale_pos P.kInit]
  have h0_mem : (P.kInit, q₀) ∈ L_root 0 :=
    ⟨⟨rfl, hq₀, ⟨0, h0_in, Metric.mem_ball.mpr (by rw [dist_self]; linarith [hR₀.1])⟩⟩, Subset.rfl⟩
  refine ⟨h0_mem, fun j p ⟨hpL, hpsub⟩ ↦ ?_⟩
  have hp_sp := (hsp j).1 p hpL
  have hp1 : P.kInit ≤ p.1 := by omega
  have hp2 : p.2 ∈ H.net p.1 := hp_sp.2.1
  by_cases hfg : P.IsFlatGood E R₀ p.1 p.2
  · left
    set T := P.buildFlatTree hn hC_Riesz H hKE hE hdiam hRiesz hp1 hp2 hfg
    refine ⟨P.chosenNormal E p.1 p.2, T, fun k' x' hst ↦ ?_⟩
    have hq_ch : (k', x') ∈ P.stepChildren hn hC_Riesz H hKE hE hdiam hRiesz R₀ p := by
      rw [P.stepChildren_of_flatGood hn hC_Riesz H hKE hE hdiam hRiesz hp1 hp2 hfg]; exact hst
    exact ⟨mem_biUnion hpL hq_ch, (T.isStop_subset_root hst).trans hpsub⟩
  · right
    by_cases hnf : P.IsNonFlat E R₀ p.1 p.2
    · set StopC := fun k' y ↦ P.IsFlatGood E R₀ k' y ∨ P.IsBad E R₀ k' y
      set F := escapeFinset H StopC (P.KEsc + 1) p.1 p.2
      have hesc_sp := escapeFinset_spec H StopC (P.KEsc + 1) p.1 p.2 hp2
      refine ⟨F, card_escapeFinset_le H StopC (P.KEsc + 1) p.1 p.2, fun q hq ↦ ?_,
        hesc_sp.2.1.subset⟩
      have hq_ch : q ∈ P.stepChildren hn hC_Riesz H hKE hE hdiam hRiesz R₀ p := by
        rw [P.stepChildren_of_nonFlat hn hC_Riesz H hKE hE hdiam hRiesz hp1 hp2 hnf]
        exact Finset.mem_coe.mpr hq
      obtain ⟨_, _, hq_net, _, hq_sub, hq_gt, _, _⟩ := hesc_sp.1 q hq
      exact ⟨⟨mem_biUnion hpL hq_ch, hq_sub.trans hpsub⟩, hq_gt (by omega), hq_net, hq_sub⟩
    · -- `IsBad` case: children of `p` stay inside `ball 0 R₀` since `p` is in `H.cube k_init q₀`
      have hbad : P.IsBad E R₀ p.1 p.2 := by
        by_contra hnb; exact hnf ⟨hnb, hfg⟩
      have hp_int : ‖p.2‖ < R₀ - 20 * tenScale p.1 := by
        rcases eq_or_lt_of_le hp1 with heq | hgt
        · have hpeq : p.2 = q₀ := by
            by_contra hne
            have hdisj := H.pairwiseDisjoint_cube P.kInit (heq ▸ hp2) hq₀ hne
            have hp_self : p.2 ∈ H.cube P.kInit p.2 := heq ▸ H.self_mem_cube hKcl hp2
            exact Set.disjoint_left.mp hdisj hp_self (hpsub (heq ▸ hp_self))
          rw [← heq, hpeq]; exact hq₀_int
        · have hanc : H.ancUp P.kInit p.1 p.2 = q₀ := by
            by_contra hne
            have ha := H.ancUp_mem_net hgt.le hp2
            have hdisj := H.pairwiseDisjoint_cube P.kInit ha hq₀ hne
            have hsub_a := H.cube_subset_ancUp hgt.le hp2
            have hp_self := H.self_mem_cube hKcl hp2
            exact Set.disjoint_left.mp hdisj (hsub_a hp_self) (hpsub hp_self)
          exact (interior_descendant_prop H hgt hp2 hanc hq₀_int).1
      set F : Finset (ℕ × EuclideanSpace ℝ (Fin (n + 1))) :=
        (H.children p.1 p.2).image fun y ↦ (p.1 + 1, y)
      have hcard : F.card ≤ (21 ^ (n + 1)) ^ (P.KEsc + 1) := by
        calc F.card ≤ (H.children p.1 p.2).card := Finset.card_image_le
          _ ≤ 21 ^ (n + 1) := card_rieszChildren_le H p.1 p.2
          _ = (21 ^ (n + 1)) ^ 1 := (pow_one _).symm
          _ ≤ (21 ^ (n + 1)) ^ (P.KEsc + 1) :=
              Nat.pow_le_pow_right (by positivity) (by omega)
      refine ⟨F, hcard, fun q hq ↦ ?_, ?_⟩
      · obtain ⟨y, hy_ch, rfl⟩ := Finset.mem_image.mp hq
        have hy_m := H.mem_children_iff.mp hy_ch
        have hy_anc : H.ancUp p.1 (p.1 + 1) y = p.2 := by
          change H.ancestor p.1 (p.1 + 1 - p.1) y = p.2
          rw [Nat.add_sub_cancel_left, H.ancestor_one]; exact hy_m.2
        have hy_ball := (interior_descendant_prop H (Nat.lt_succ_self p.1) hy_m.1 hy_anc hp_int).2.2
        have hy_ne : (H.cube (p.1 + 1) y ∩ Metric.ball 0 R₀).Nonempty :=
          ⟨y, H.self_mem_cube hKcl hy_m.1, hy_ball (H.self_mem_cube hKcl hy_m.1)⟩
        have hy_sub : H.cube (p.1 + 1) y ⊆ H.cube p.1 p.2 := by
          rw [H.cube_eq_biUnion_children p.1 hp2]; exact subset_biUnion_of_mem hy_ch
        have hq_ch : (p.1 + 1, y) ∈ P.stepChildren hn hC_Riesz H hKE hE hdiam hRiesz R₀ p := by
          rw [P.stepChildren_of_bad hn hC_Riesz H hKE hE hdiam hRiesz hp1 hp2 hbad]
          exact ⟨rfl, hy_ch, hy_ne⟩
        exact ⟨⟨mem_biUnion hpL hq_ch, hy_sub.trans hpsub⟩, Nat.lt_succ_self p.1, hy_m.1, hy_sub⟩
      · rw [H.cube_eq_biUnion_children p.1 hp2]
        refine iUnion₂_subset fun y hy ↦
          subset_biUnion_of_mem
            (u := fun q : ℕ × EuclideanSpace ℝ (Fin (n + 1)) ↦ H.cube q.1 q.2)
            (x := (p.1 + 1, y)) (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))

/-- Scale-truncated finset of all cubes of scale `< N` in `P.coronaLayer`. -/
noncomputable def CoronaParams.finCubesBelow (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hKE : K ⊆ E) (hE : IsADRegularSetWith n C E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    (R₀ : ℝ) (N : ℕ) : Finset (ℕ × EuclideanSpace ℝ (Fin (n + 1))) :=
  ((Finset.range N).biUnion fun k ↦ (H.net k).image fun x ↦ (k, x)).filter fun p ↦
    @Decidable.decide (∃ j < N, p ∈ P.coronaLayer hn hC_Riesz H hKE hE hdiam hRiesz R₀ j)
      (Classical.propDecidable _)

lemma CoronaParams.mem_finCubesBelow_iff (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hK : K = E ∩ Metric.closedBall 0 4) (hE : IsADRegularSetWith n C E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    {R₀ : ℝ} (hR₀ : R₀ ∈ Set.Icc (2 : ℝ) (5 / 2)) (N : ℕ)
    (p : ℕ × EuclideanSpace ℝ (Fin (n + 1))) :
    let hKE : K ⊆ E := by rw [hK]; exact inter_subset_left
    p ∈ P.finCubesBelow hn hC_Riesz H hKE hE hdiam hRiesz R₀ N ↔
      p.1 < N ∧ ∃ j : ℕ, p ∈ P.coronaLayer hn hC_Riesz H hKE hE hdiam hRiesz R₀ j := by
  intro hKE
  have hsp := P.coronaLayer_spec hn hC_Riesz H hK hE hdiam hRiesz hR₀
  dsimp only [CoronaParams.finCubesBelow]
  rw [Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨k, hk, hp_im⟩, hdec⟩
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp_im
    obtain ⟨j, _, hj⟩ : ∃ j < N, (k, x) ∈ P.coronaLayer hn hC_Riesz H hKE hE hdiam hRiesz R₀ j := by
      simpa using hdec
    exact ⟨Finset.mem_range.mp hk, j, hj⟩
  · rintro ⟨hp1, j, hpj⟩
    have hspec := (hsp j).1 p hpj
    have hjlt : j < N := by omega
    refine ⟨⟨p.1, Finset.mem_range.mpr hp1, Finset.mem_image.mpr ⟨p.2, hspec.2.1, rfl⟩⟩, ?_⟩
    simpa using ⟨j, hjlt, hpj⟩

/-- Scale-truncated flat, non-flat, and bad cube finsets below scale `N`. -/
noncomputable def CoronaParams.finFlat (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hKE : K ⊆ E) (hE : IsADRegularSetWith n C E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    (R₀ : ℝ) (N : ℕ) : Finset (ℕ × EuclideanSpace ℝ (Fin (n + 1))) :=
  (P.finCubesBelow hn hC_Riesz H hKE hE hdiam hRiesz R₀ N).filter fun p ↦
    @Decidable.decide (P.IsFlatGood E R₀ p.1 p.2) (Classical.propDecidable _)

/-- Scale-truncated non-flat good-energy cube finset below scale `N`. -/
noncomputable def CoronaParams.finNonFlat (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hKE : K ⊆ E) (hE : IsADRegularSetWith n C E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    (R₀ : ℝ) (N : ℕ) : Finset (ℕ × EuclideanSpace ℝ (Fin (n + 1))) :=
  (P.finCubesBelow hn hC_Riesz H hKE hE hdiam hRiesz R₀ N).filter fun p ↦
    @Decidable.decide (P.IsNonFlat E R₀ p.1 p.2) (Classical.propDecidable _)

/-- Scale-truncated bad cube finset below scale `N`. -/
noncomputable def CoronaParams.finBad (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hKE : K ⊆ E) (hE : IsADRegularSetWith n C E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    (R₀ : ℝ) (N : ℕ) : Finset (ℕ × EuclideanSpace ℝ (Fin (n + 1))) :=
  (P.finCubesBelow hn hC_Riesz H hKE hE hdiam hRiesz R₀ N).filter fun p ↦
    @Decidable.decide (P.IsBad E R₀ p.1 p.2) (Classical.propDecidable _)

@[simp] lemma CoronaParams.mem_finFlat_iff (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hKE : K ⊆ E) (hE : IsADRegularSetWith n C E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    (R₀ : ℝ) (N : ℕ) (p : ℕ × EuclideanSpace ℝ (Fin (n + 1))) :
    p ∈ P.finFlat hn hC_Riesz H hKE hE hdiam hRiesz R₀ N ↔
      p ∈ P.finCubesBelow hn hC_Riesz H hKE hE hdiam hRiesz R₀ N ∧
        P.IsFlatGood E R₀ p.1 p.2 := by
  simp [CoronaParams.finFlat]

@[simp] lemma CoronaParams.mem_finNonFlat_iff (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hKE : K ⊆ E) (hE : IsADRegularSetWith n C E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    (R₀ : ℝ) (N : ℕ) (p : ℕ × EuclideanSpace ℝ (Fin (n + 1))) :
    p ∈ P.finNonFlat hn hC_Riesz H hKE hE hdiam hRiesz R₀ N ↔
      p ∈ P.finCubesBelow hn hC_Riesz H hKE hE hdiam hRiesz R₀ N ∧
        P.IsNonFlat E R₀ p.1 p.2 := by
  simp [CoronaParams.finNonFlat]

@[simp] lemma CoronaParams.mem_finBad_iff (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hKE : K ⊆ E) (hE : IsADRegularSetWith n C E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    (R₀ : ℝ) (N : ℕ) (p : ℕ × EuclideanSpace ℝ (Fin (n + 1))) :
    p ∈ P.finBad hn hC_Riesz H hKE hE hdiam hRiesz R₀ N ↔
      p ∈ P.finCubesBelow hn hC_Riesz H hKE hE hdiam hRiesz R₀ N ∧
        P.IsBad E R₀ p.1 p.2 := by
  simp [CoronaParams.finBad]

/-- Distinct flat-good cubes in `P.finFlat N` generate `FlatTree`s with completely disjoint
node sets. -/
lemma CoronaParams.finFlat_trees_node_disjoint (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hK : K = E ∩ Metric.closedBall 0 4) (hE : IsADRegularSetWith n C E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    {R₀ : ℝ} (hR₀ : R₀ ∈ Set.Icc (2 : ℝ) (5 / 2)) (N : ℕ) :
    let hKE : K ⊆ E := by rw [hK]; exact inter_subset_left
    let treeMem : ℕ × EuclideanSpace ℝ (Fin (n + 1)) →
        ℕ → EuclideanSpace ℝ (Fin (n + 1)) → Prop := fun p k x ↦
      @dite _ (P.kInit ≤ p.1 ∧ p.2 ∈ H.net p.1 ∧ P.IsFlatGood E R₀ p.1 p.2)
        (Classical.propDecidable _)
        (fun hp ↦ (P.buildFlatTree hn hC_Riesz H hKE hE hdiam hRiesz hp.1 hp.2.1 hp.2.2).mem k x)
        (fun _ ↦ False)
    ∀ p₁ ∈ P.finFlat hn hC_Riesz H hKE hE hdiam hRiesz R₀ N,
    ∀ p₂ ∈ P.finFlat hn hC_Riesz H hKE hE hdiam hRiesz R₀ N,
    p₁ ≠ p₂ → ∀ k x, treeMem p₁ k x → ¬ treeMem p₂ k x := by
  intro hKE treeMem p₁ hp₁ p₂ hp₂ hne k x hm₁ hm₂
  have hKcl : IsClosed K := by rw [hK]; exact hE.isClosed.inter Metric.isClosed_closedBall
  have hsp := P.coronaLayer_spec hn hC_Riesz H hK hE hdiam hRiesz hR₀
  have hmem_iff := P.mem_finCubesBelow_iff hn hC_Riesz H hK hE hdiam hRiesz hR₀ N
  rw [CoronaParams.finFlat, Finset.mem_filter] at hp₁ hp₂
  obtain ⟨_, j₁, hj₁⟩ := (hmem_iff p₁).mp hp₁.1
  obtain ⟨_, j₂, hj₂⟩ := (hmem_iff p₂).mp hp₂.1
  have hfg₁ : P.IsFlatGood E R₀ p₁.1 p₁.2 := by simpa using hp₁.2
  have hfg₂ : P.IsFlatGood E R₀ p₂.1 p₂.2 := by simpa using hp₂.2
  have h1_sp := (hsp j₁).1 p₁ hj₁
  have h2_sp := (hsp j₂).1 p₂ hj₂
  have hcond₁ : P.kInit ≤ p₁.1 ∧ p₁.2 ∈ H.net p₁.1 ∧ P.IsFlatGood E R₀ p₁.1 p₁.2 :=
    ⟨by omega, h1_sp.2.1, hfg₁⟩
  have hcond₂ : P.kInit ≤ p₂.1 ∧ p₂.2 ∈ H.net p₂.1 ∧ P.IsFlatGood E R₀ p₂.1 p₂.2 :=
    ⟨by omega, h2_sp.2.1, hfg₂⟩
  simp only [treeMem, hcond₁, hcond₂, and_self, ↓reduceDIte] at hm₁ hm₂
  set T₁ := P.buildFlatTree hn hC_Riesz H hKE hE hdiam hRiesz hcond₁.1 hcond₁.2.1 hcond₁.2.2
  set T₂ := P.buildFlatTree hn hC_Riesz H hKE hE hdiam hRiesz hcond₂.1 hcond₂.2.1 hcond₂.2.2
  have hx_sub₁ : H.cube k x ⊆ H.cube p₁.1 p₁.2 := by
    have := H.cube_subset_ancUp (T₁.scale_ge k x hm₁) (T₁.net_mem k x hm₁)
    rwa [T₁.ancestor_root k x hm₁] at this
  have hx_sub₂ : H.cube k x ⊆ H.cube p₂.1 p₂.2 := by
    have := H.cube_subset_ancUp (T₂.scale_ge k x hm₂) (T₂.net_mem k x hm₂)
    rwa [T₂.ancestor_root k x hm₂] at this
  have hx_self : x ∈ H.cube k x := H.self_mem_cube hKcl (T₁.net_mem k x hm₁)
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · obtain ⟨_, _, s, hs_ch, hs_le, hs_sub⟩ :=
      P.coronaLayer_strict_descent hn hC_Riesz H hK hE hdiam hRiesz hR₀ hlt hj₁ hj₂
        ⟨x, hx_sub₂ hx_self, hx_sub₁ hx_self⟩
    have hs_stop : T₁.IsStop s.1 s.2 := by
      rw [P.stepChildren_of_flatGood hn hC_Riesz H hKE hE hdiam hRiesz
        hcond₁.1 hcond₁.2.1 hcond₁.2.2] at hs_ch
      exact hs_ch
    have hs_anc : H.ancUp s.1 k x = s.2 := by
      by_contra hane
      have hdisj := H.pairwiseDisjoint_cube s.1
        (H.ancUp_mem_net (hs_le.trans (T₂.scale_ge k x hm₂)) (T₁.net_mem k x hm₁)) hs_stop.2.1 hane
      exact Set.disjoint_left.mp hdisj
        (H.cube_subset_ancUp (hs_le.trans (T₂.scale_ge k x hm₂)) (T₁.net_mem k x hm₁) hx_self)
        (hs_sub (hx_sub₂ hx_self))
    have hmem_s := T₁.ancestor_closed k x s.1 hm₁ hs_stop.1.le (hs_le.trans (T₂.scale_ge k x hm₂))
    rw [hs_anc] at hmem_s
    exact hs_stop.2.2.1 hmem_s
  · exact Set.disjoint_left.mp ((hsp j₁).2 hj₁ hj₂ hne) (hx_sub₁ hx_self) (hx_sub₂ hx_self)
  · obtain ⟨_, _, s, hs_ch, hs_le, hs_sub⟩ :=
      P.coronaLayer_strict_descent hn hC_Riesz H hK hE hdiam hRiesz hR₀ hgt hj₂ hj₁
        ⟨x, hx_sub₁ hx_self, hx_sub₂ hx_self⟩
    have hs_stop : T₂.IsStop s.1 s.2 := by
      rw [P.stepChildren_of_flatGood hn hC_Riesz H hKE hE hdiam hRiesz
        hcond₂.1 hcond₂.2.1 hcond₂.2.2] at hs_ch
      exact hs_ch
    have hs_anc : H.ancUp s.1 k x = s.2 := by
      by_contra hane
      have hdisj := H.pairwiseDisjoint_cube s.1
        (H.ancUp_mem_net (hs_le.trans (T₁.scale_ge k x hm₁)) (T₂.net_mem k x hm₂)) hs_stop.2.1 hane
      exact Set.disjoint_left.mp hdisj
        (H.cube_subset_ancUp (hs_le.trans (T₁.scale_ge k x hm₁)) (T₂.net_mem k x hm₂) hx_self)
        (hs_sub (hx_sub₁ hx_self))
    have hmem_s := T₂.ancestor_closed k x s.1 hm₂ hs_stop.1.le (hs_le.trans (T₁.scale_ge k x hm₁))
    rw [hs_anc] at hmem_s
    exact hs_stop.2.2.1 hmem_s

/-- Uniform Carleson + boundary-cutoff bound for the total bad-cube measure `SB(N)`. -/
theorem CoronaParams.sum_measure_finBad_le (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hK : K = E ∩ Metric.closedBall 0 4) (hE : IsADRegularSetWith n C E)
    (h0E : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    {R₀ : ℝ} (hR₀ : R₀ ∈ Set.Icc (2 : ℝ) (5 / 2))
    (hR₀_cut : ∑' m : ℕ, μH[n] {z ∈ E ∩ Metric.closedBall 0 3 |
        |‖z‖ - R₀| ≤ 22 * tenScale (P.kInit + m)} ≤
      ENNReal.ofReal (100 * tenScale P.kInit) * μH[n] (E ∩ Metric.closedBall 0 3))
    (N : ℕ) :
    let hKE : K ⊆ E := by rw [hK]; exact inter_subset_left
    ∑ p ∈ P.finBad hn hC_Riesz H hKE hE hdiam hRiesz R₀ N, μH[n] (H.cube p.1 p.2) ≤
      ENNReal.ofReal (wideShellPackConst n C C_Riesz P.ηSmall P.LBig P.MBig) +
        ENNReal.ofReal (100 * tenScale P.kInit) * μH[n] (E ∩ Metric.closedBall 0 3) := by
  intro hKE
  have hsp := P.coronaLayer_spec hn hC_Riesz H hK hE hdiam hRiesz hR₀
  have hmem_iff := P.mem_finCubesBelow_iff hn hC_Riesz H hK hE hdiam hRiesz hR₀ N
  set FB := P.finBad hn hC_Riesz H hKE hE hdiam hRiesz R₀ N
  let FB_ws := FB.filter fun p ↦
    @Decidable.decide (P.ηSmall < wideShellEnergy n E p.2 (tenScale p.1) P.LBig P.MBig)
      (Classical.propDecidable _)
  let FB_bd := FB.filter fun p ↦
    @Decidable.decide (R₀ - 20 * tenScale p.1 ≤ ‖p.2‖) (Classical.propDecidable _)
  have hsplit : ∑ p ∈ FB, μH[n] (H.cube p.1 p.2) ≤
      (∑ p ∈ FB_ws, μH[n] (H.cube p.1 p.2)) + (∑ p ∈ FB_bd, μH[n] (H.cube p.1 p.2)) := by
    have hsub : FB ⊆ FB_ws ∪ FB_bd := fun p hp ↦ by
      rw [Finset.mem_union]
      have hbad : P.IsBad E R₀ p.1 p.2 := by
        simpa [FB, CoronaParams.finBad] using (Finset.mem_filter.mp hp).2
      rcases hbad with hbd | hws
      · exact Or.inr (Finset.mem_filter.mpr ⟨hp, by simpa using hbd⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨hp, by simpa using hws⟩)
    exact (Finset.sum_le_sum_of_subset hsub).trans (ennreal_sum_union_le _ _ _)
  have hws_le : ∑ p ∈ FB_ws, μH[n] (H.cube p.1 p.2) ≤
      ENNReal.ofReal (wideShellPackConst n C C_Riesz P.ηSmall P.LBig P.MBig) := by
    let target := (Finset.range N).biUnion fun k ↦
      ((H.net k).filter fun x ↦ @Decidable.decide
        (‖x‖ ≤ 3 ∧ P.ηSmall < wideShellEnergy n E x (tenScale k) P.LBig P.MBig)
        (Classical.propDecidable _)).image fun x ↦ (k, x)
    have hsub : FB_ws ⊆ target := fun p hp ↦ by
      rw [Finset.mem_filter] at hp
      have hws : P.ηSmall < wideShellEnergy n E p.2 (tenScale p.1) P.LBig P.MBig := by
        simpa using hp.2
      obtain ⟨hp1, j, hj⟩ := (hmem_iff p).mp (Finset.mem_filter.mp hp.1).1
      have hps := (hsp j).1 p hj
      refine Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_range.mpr hp1, Finset.mem_image.mpr
        ⟨p.2, Finset.mem_filter.mpr ⟨hps.2.1, by simpa using ⟨hps.2.2.1, hws⟩⟩, rfl⟩⟩
    calc ∑ p ∈ FB_ws, μH[n] (H.cube p.1 p.2)
        ≤ ∑ p ∈ target, μH[n] (H.cube p.1 p.2) := Finset.sum_le_sum_of_subset hsub
      _ = ∑ k ∈ Finset.range N,
            ∑ x ∈ (H.net k).filter (fun x ↦ @Decidable.decide
              (‖x‖ ≤ 3 ∧ P.ηSmall < wideShellEnergy n E x (tenScale k) P.LBig P.MBig)
              (Classical.propDecidable _)), μH[n] (H.cube k x) := by
          rw [Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_image fun _ _ _ _ h ↦ by simpa using h
          · intro k₁ _ k₂ _ hne
            refine Finset.disjoint_left.mpr fun p h1 h2 ↦ ?_
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
            exact hne (Prod.mk.inj heq).1.symm
      _ ≤ ENNReal.ofReal (wideShellPackConst n C C_Riesz P.ηSmall P.LBig P.MBig) :=
          sum_measure_badWideShell_le hn hC_Riesz P.hη_pos hE h0E hdiam hRiesz hK H
            P.LBig P.MBig N
  have hbd_le : ∑ p ∈ FB_bd, μH[n] (H.cube p.1 p.2) ≤
      ENNReal.ofReal (100 * tenScale P.kInit) * μH[n] (E ∩ Metric.closedBall 0 3) := by
    let fiber : ℕ → Finset (ℕ × EuclideanSpace ℝ (Fin (n + 1))) :=
      fun m ↦ FB_bd.filter fun p ↦ p.1 = P.kInit + m
    have hpart : FB_bd ⊆ (Finset.range N).biUnion fiber := fun p hp ↦ by
      obtain ⟨hp1, j, hj⟩ := (hmem_iff p).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      have hps := (hsp j).1 p hj
      refine Finset.mem_biUnion.mpr ⟨p.1 - P.kInit, Finset.mem_range.mpr (by omega),
        Finset.mem_filter.mpr ⟨hp, by omega⟩⟩
    have hdisj_f : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) fiber := by
      intro m₁ _ m₂ _ hne
      refine Finset.disjoint_left.mpr fun p h1 h2 ↦ hne ?_
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      omega
    have hterm : ∀ m ∈ Finset.range N, ∑ p ∈ fiber m, μH[n] (H.cube p.1 p.2) ≤
        μH[n] {z ∈ E ∩ Metric.closedBall 0 3 |
          |‖z‖ - R₀| ≤ 22 * tenScale (P.kInit + m)} := fun m _ ↦ by
      have hpw : (↑(fiber m) : Set (ℕ × EuclideanSpace ℝ (Fin (n + 1)))).PairwiseDisjoint
          fun p ↦ H.cube p.1 p.2 := by
        intro p₁ h1 p₂ h2 hne
        rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
        obtain ⟨_, j₁, hj₁⟩ :=
          (hmem_iff p₁).mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1.1).1).1
        obtain ⟨_, j₂, hj₂⟩ :=
          (hmem_iff p₂).mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2.1).1).1
        have hs1 := (hsp j₁).1 p₁ hj₁
        have hs2 := (hsp j₂).1 p₂ hj₂
        have hk1 : p₁.1 = P.kInit + m := h1.2
        have hk2 : p₂.1 = P.kInit + m := h2.2
        have hxne : p₁.2 ≠ p₂.2 := fun heq ↦ hne (Prod.ext (hk1.trans hk2.symm) heq)
        change Disjoint (H.cube p₁.1 p₁.2) (H.cube p₂.1 p₂.2)
        rw [hk1, hk2]
        exact H.pairwiseDisjoint_cube (P.kInit + m) (hk1 ▸ hs1.2.1) (hk2 ▸ hs2.2.1) hxne
      rw [← measure_biUnion_finset hpw fun p _ ↦ H.measurableSet_cube p.1 p.2]
      refine measure_mono (iUnion₂_subset fun p hp ↦ fun z hz ↦ ?_)
      rw [Finset.mem_filter] at hp
      have hbd_p : R₀ - 20 * tenScale p.1 ≤ ‖p.2‖ := by
        simpa using (Finset.mem_filter.mp hp.1).2
      obtain ⟨_, j, hj⟩ := (hmem_iff p).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp.1).1).1
      have hps := (hsp j).1 p hj
      obtain ⟨z₀, hz₀c, hz₀B⟩ := hps.2.2.2.1
      have hz₀_lt : ‖z₀‖ < R₀ := by simpa [Metric.mem_ball, dist_zero_right] using hz₀B
      have hdz₀ : dist p.2 z₀ ≤ (10 / 9 : ℝ) * tenScale p.1 := by
        rw [dist_comm]; exact Metric.mem_closedBall.mp (H.cube_subset_closedBall p.1 p.2 hz₀c)
      have hdz : dist z p.2 ≤ (10 / 9 : ℝ) * tenScale p.1 :=
        Metric.mem_closedBall.mp (H.cube_subset_closedBall p.1 p.2 hz)
      have hp_hi : ‖p.2‖ ≤ ‖z₀‖ + dist p.2 z₀ := by
        simpa [dist_eq_norm, norm_sub_rev] using norm_le_norm_add_norm_sub' p.2 z₀
      have hz_hi : ‖z‖ ≤ ‖p.2‖ + dist z p.2 := by
        simpa [dist_eq_norm, norm_sub_rev] using norm_le_norm_add_norm_sub' z p.2
      have hz_lo : ‖p.2‖ ≤ ‖z‖ + dist z p.2 := by
        simpa [dist_eq_norm, norm_sub_rev] using norm_le_norm_add_norm_sub' p.2 z
      refine ⟨hps.2.2.2.2 hz, ?_⟩
      rw [← hp.2, abs_le]
      exact ⟨by linarith [tenScale_pos p.1], by linarith [tenScale_pos p.1]⟩
    calc ∑ p ∈ FB_bd, μH[n] (H.cube p.1 p.2)
        ≤ ∑ p ∈ (Finset.range N).biUnion fiber, μH[n] (H.cube p.1 p.2) :=
          Finset.sum_le_sum_of_subset hpart
      _ = ∑ m ∈ Finset.range N, ∑ p ∈ fiber m, μH[n] (H.cube p.1 p.2) :=
          Finset.sum_biUnion hdisj_f
      _ ≤ ∑ m ∈ Finset.range N, μH[n] {z ∈ E ∩ Metric.closedBall 0 3 |
            |‖z‖ - R₀| ≤ 22 * tenScale (P.kInit + m)} := Finset.sum_le_sum hterm
      _ ≤ ∑' m : ℕ, μH[n] {z ∈ E ∩ Metric.closedBall 0 3 |
            |‖z‖ - R₀| ≤ 22 * tenScale (P.kInit + m)} :=
          sum_le_tsum (Finset.range N)
      _ ≤ ENNReal.ofReal (100 * tenScale P.kInit) * μH[n] (E ∩ Metric.closedBall 0 3) :=
          hR₀_cut
  exact hsplit.trans (add_le_add hws_le hbd_le)

/-- Flat-good packing inequality (`SF(N)`): every flat-good cube below scale `N` comes from
layer `0`, a `Stop_2` stopping cube of a flat-good parent, an `escapeFinset` child of a non-flat
parent, or a child of a bad parent. -/
theorem CoronaParams.sum_measure_finFlat_le (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hK : K = E ∩ Metric.closedBall 0 4) (hE : IsADRegularSetWith n C E)
    (h0E : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    {R₀ : ℝ} (hR₀ : R₀ ∈ Set.Icc (2 : ℝ) (5 / 2)) (N : ℕ) :
    let hKE : K ⊆ E := by rw [hK]; exact inter_subset_left
    let SF := ∑ p ∈ P.finFlat hn hC_Riesz H hKE hE hdiam hRiesz R₀ N, μH[n] (H.cube p.1 p.2)
    let SN := ∑ p ∈ P.finNonFlat hn hC_Riesz H hKE hE hdiam hRiesz R₀ N, μH[n] (H.cube p.1 p.2)
    let SB := ∑ p ∈ P.finBad hn hC_Riesz H hKE hE hdiam hRiesz R₀ N, μH[n] (H.cube p.1 p.2)
    SF ≤ μH[n] (E ∩ Metric.closedBall 0 3) + ENNReal.ofReal (1 / 16 : ℝ) * SF +
      ENNReal.ofReal ((P.C₂St / P.δV ^ 2) * (((P.MShell : ℝ) + 3) * (41 : ℝ) ^ (n + 1))) *
        (∫⁻ w in Metric.ball 0 25 ∩ Eᶜ,
          ENNReal.ofReal (Metric.infDist w E *
            ‖rieszFieldGrad n (μH[n].restrict E) w‖ ^ 2) ∂volume) +
      SN + SB := by
  intro hKE SF SN SB
  have hKcl : IsClosed K := by rw [hK]; exact hE.isClosed.inter Metric.isClosed_closedBall
  have hsp := P.coronaLayer_spec hn hC_Riesz H hK hE hdiam hRiesz hR₀
  have hmem_iff := P.mem_finCubesBelow_iff hn hC_Riesz H hK hE hdiam hRiesz hR₀ N
  set FF := P.finFlat hn hC_Riesz H hKE hE hdiam hRiesz R₀ N
  set FN := P.finNonFlat hn hC_Riesz H hKE hE hdiam hRiesz R₀ N
  set FB := P.finBad hn hC_Riesz H hKE hE hdiam hRiesz R₀ N
  set L := P.coronaLayer hn hC_Riesz H hKE hE hdiam hRiesz R₀
  let F0 := FF.filter fun p ↦ @Decidable.decide (p ∈ L 0) (Classical.propDecidable _)
  let chOf : ℕ × EuclideanSpace ℝ (Fin (n + 1)) → Finset (ℕ × EuclideanSpace ℝ (Fin (n + 1))) :=
    fun p ↦ FF.filter fun q ↦
      @Decidable.decide (q ∈ P.stepChildren hn hC_Riesz H hKE hE hdiam hRiesz R₀ p)
        (Classical.propDecidable _)
  have hcov : FF ⊆ F0 ∪ (FF.biUnion chOf ∪ FN.biUnion chOf ∪ FB.biUnion chOf) := by
    intro q hq
    obtain ⟨hq1, j, hqj⟩ := (hmem_iff q).mp (Finset.mem_filter.mp hq).1
    cases j with
    | zero =>
      exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hq, by simp only [decide_eq_true_eq]; exact hqj⟩)
    | succ j =>
      refine Finset.mem_union_right _ ?_
      rw [show P.coronaLayer hn hC_Riesz H hKE hE hdiam hRiesz R₀ (j + 1) =
          ⋃ p ∈ L j, P.stepChildren hn hC_Riesz H hKE hE hdiam hRiesz R₀ p from rfl,
        mem_iUnion₂] at hqj
      obtain ⟨p, hp, hq_ch⟩ := hqj
      have hp_sp := (hsp j).1 p hp
      have hp_lt : p.1 < N :=
        ((P.stepChildren_spec hn hC_Riesz H hKcl hKE hE hdiam hRiesz R₀
          (by omega : P.kInit ≤ p.1) hp_sp.2.1).1 q hq_ch).1.trans hq1
      have hp_below : p ∈ P.finCubesBelow hn hC_Riesz H hKE hE hdiam hRiesz R₀ N :=
        (hmem_iff p).mpr ⟨hp_lt, j, hp⟩
      have hq_in : q ∈ chOf p := Finset.mem_filter.mpr ⟨hq, by simpa using hq_ch⟩
      by_cases hfg : P.IsFlatGood E R₀ p.1 p.2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨p, Finset.mem_filter.mpr ⟨hp_below, by simpa using hfg⟩, hq_in⟩))
      · by_cases hbd : P.IsBad E R₀ p.1 p.2
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨p, Finset.mem_filter.mpr ⟨hp_below, by simpa using hbd⟩, hq_in⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨p, Finset.mem_filter.mpr ⟨hp_below, by simpa using ⟨hbd, hfg⟩⟩, hq_in⟩))
  have hF0_le : ∑ p ∈ F0, μH[n] (H.cube p.1 p.2) ≤ μH[n] (E ∩ Metric.closedBall 0 3) := by
    have hpw : (↑F0 : Set (ℕ × EuclideanSpace ℝ (Fin (n + 1)))).PairwiseDisjoint
        fun p ↦ H.cube p.1 p.2 := fun p₁ h1 p₂ h2 hne ↦ by
      have hm1 : p₁ ∈ L 0 := by simpa only [decide_eq_true_eq] using (Finset.mem_filter.mp h1).2
      have hm2 : p₂ ∈ L 0 := by simpa only [decide_eq_true_eq] using (Finset.mem_filter.mp h2).2
      exact (hsp 0).2 hm1 hm2 hne
    rw [← measure_biUnion_finset hpw fun p _ ↦ H.measurableSet_cube p.1 p.2]
    refine measure_mono (iUnion₂_subset fun p hp ↦ ?_)
    have hm : p ∈ L 0 := by simpa only [decide_eq_true_eq] using (Finset.mem_filter.mp hp).2
    exact ((hsp 0).1 p hm).2.2.2.2
  have hch_sub_parent : ∀ p ∈ P.finCubesBelow hn hC_Riesz H hKE hE hdiam hRiesz R₀ N,
      ∑ q ∈ chOf p, μH[n] (H.cube q.1 q.2) ≤ μH[n] (H.cube p.1 p.2) := by
    intro p hp
    obtain ⟨_, j, hj⟩ := (hmem_iff p).mp hp
    have hp_sp := (hsp j).1 p hj
    have hcs := P.stepChildren_spec hn hC_Riesz H hKcl hKE hE hdiam hRiesz R₀
      (by omega : P.kInit ≤ p.1) hp_sp.2.1
    have hpw : (↑(chOf p) : Set (ℕ × EuclideanSpace ℝ (Fin (n + 1)))).PairwiseDisjoint
        fun q ↦ H.cube q.1 q.2 := fun q₁ h1 q₂ h2 hne ↦
      hcs.2 (by simpa using (Finset.mem_filter.mp h1).2)
        (by simpa using (Finset.mem_filter.mp h2).2) hne
    rw [← measure_biUnion_finset hpw fun q _ ↦ H.measurableSet_cube q.1 q.2]
    exact measure_mono (iUnion₂_subset fun q hq ↦
      (hcs.1 q (by simpa using (Finset.mem_filter.mp hq).2)).2.2.1)
  -- Bound the `FF.biUnion chOf` term via `measure_stop2_le` + `sum_treeCarlesonEnergy_le`
  let treeMem : ℕ × EuclideanSpace ℝ (Fin (n + 1)) →
      ℕ → EuclideanSpace ℝ (Fin (n + 1)) → Prop := fun p k x ↦
    @dite _ (P.kInit ≤ p.1 ∧ p.2 ∈ H.net p.1 ∧ P.IsFlatGood E R₀ p.1 p.2)
      (Classical.propDecidable _)
      (fun hp ↦ (P.buildFlatTree hn hC_Riesz H hKE hE hdiam hRiesz hp.1 hp.2.1 hp.2.2).mem k x)
      (fun _ ↦ False)
  set g_car : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞ := fun w ↦
    ENNReal.ofReal (Metric.infDist w E * ‖rieszFieldGrad n (μH[n].restrict E) w‖ ^ 2)
  have hg_meas : Measurable g_car := by
    have hcont : ContinuousOn g_car Eᶜ := by
      refine ENNReal.continuous_ofReal.continuousOn.comp
        ((Metric.continuous_infDist_pt E).continuousOn.mul (ContinuousOn.pow ?_ 2))
        (mapsTo_univ _ _)
      intro w hw
      have hpos : 0 < Metric.infDist w E :=
        (hE.isClosed.notMem_iff_infDist_pos ⟨0, h0E⟩).mp hw
      have hzero : (μH[n].restrict E) (Metric.ball w (Metric.infDist w E)) = 0 := by
        rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet]
        have hdisj : Metric.ball w (Metric.infDist w E) ∩ E = ∅ := by
          ext y
          simp only [mem_inter_iff, Metric.mem_ball, mem_empty_iff_false, iff_false, not_and]
          intro hlt hyE
          exact not_lt_of_ge (Metric.infDist_le_dist_of_mem hyE) (by rwa [dist_comm])
        rw [hdisj, measure_empty]
      exact (continuousAt_rieszFieldGrad (hE.hasUpperGrowth_restrict hn) hpos
        hzero).norm.continuousWithinAt
    have hopen : IsOpen Eᶜ := hE.isClosed.isOpen_compl
    refine measurable_of_isOpen fun s hs ↦ ?_
    have hspl : g_car ⁻¹' s = (g_car ⁻¹' s ∩ Eᶜ) ∪ (g_car ⁻¹' s ∩ E) := by
      ext w; by_cases hw : w ∈ E <;> simp [hw]
    rw [hspl]
    have h1 : IsOpen (g_car ⁻¹' s ∩ Eᶜ) := by
      rw [inter_comm]; exact hcont.isOpen_inter_preimage hopen hs
    have h2 : MeasurableSet (g_car ⁻¹' s ∩ E) := by
      by_cases h0s : (0 : ℝ≥0∞) ∈ s
      · have heq : g_car ⁻¹' s ∩ E = E := by
          ext w; simp only [mem_inter_iff, mem_preimage, and_iff_right_iff_imp]
          intro hw; simp [g_car, Metric.infDist_zero_of_mem hw, h0s]
        rw [heq]; exact hE.isClosed.measurableSet
      · have heq : g_car ⁻¹' s ∩ E = ∅ := by
          ext w; simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
          intro hws hw
          simp only [g_car, Metric.infDist_zero_of_mem hw, zero_mul, ENNReal.ofReal_zero] at hws
          exact h0s hws
        rw [heq]; exact MeasurableSet.empty
    exact h1.measurableSet.union h2
  have hFF_term : ∀ p ∈ FF, ∑ q ∈ chOf p, μH[n] (H.cube q.1 q.2) ≤
      ENNReal.ofReal (1 / 16 : ℝ) * μH[n] (H.cube p.1 p.2) +
      ENNReal.ofReal (P.C₂St / P.δV ^ 2) *
        ∫⁻ w in treeCarlesonSet H E (treeMem p) P.MShell, g_car w ∂volume := by
    intro p hp
    obtain ⟨_, j, hj⟩ := (hmem_iff p).mp (Finset.mem_filter.mp hp).1
    have hp_sp := (hsp j).1 p hj
    have hfg : P.IsFlatGood E R₀ p.1 p.2 := by simpa [FF, CoronaParams.finFlat] using
      (Finset.mem_filter.mp hp).2
    have hcond : P.kInit ≤ p.1 ∧ p.2 ∈ H.net p.1 ∧ P.IsFlatGood E R₀ p.1 p.2 :=
      ⟨by omega, hp_sp.2.1, hfg⟩
    set T := P.buildFlatTree hn hC_Riesz H hKE hE hdiam hRiesz hcond.1 hcond.2.1 hcond.2.2
    have htm_eq : treeMem p = T.mem := by
      ext k x; simp only [treeMem, hcond, and_self, ↓reduceDIte]; exact Iff.rfl
    have hcs := P.stepChildren_spec hn hC_Riesz H hKcl hKE hE hdiam hRiesz R₀ hcond.1 hcond.2.1
    have hpw : (↑(chOf p) : Set (ℕ × EuclideanSpace ℝ (Fin (n + 1)))).PairwiseDisjoint
        fun q ↦ H.cube q.1 q.2 := fun q₁ h1 q₂ h2 hne ↦
      hcs.2 (by simpa using (Finset.mem_filter.mp h1).2)
        (by simpa using (Finset.mem_filter.mp h2).2) hne
    rw [← measure_biUnion_finset hpw fun q _ ↦ H.measurableSet_cube q.1 q.2, htm_eq]
    have hsub_st : (⋃ q ∈ chOf p, H.cube q.1 q.2) ⊆
        ⋃ (k : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1)))
          (_ : T.IsStop k x ∧ P.IsFlatGood E R₀ k x), H.cube k x := by
      refine iUnion₂_subset fun q hq ↦ ?_
      have hq_ch : q ∈ P.stepChildren hn hC_Riesz H hKE hE hdiam hRiesz R₀ p := by
        simpa using (Finset.mem_filter.mp hq).2
      have hq_fg : P.IsFlatGood E R₀ q.1 q.2 := by
        simpa [FF, CoronaParams.finFlat] using (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      have hq_st : T.IsStop q.1 q.2 := by
        rw [P.stepChildren_of_flatGood hn hC_Riesz H hKE hE hdiam hRiesz
          hcond.1 hcond.2.1 hfg] at hq_ch
        exact hq_ch
      exact subset_iUnion_of_subset q.1 (subset_iUnion_of_subset q.2
        (subset_iUnion_of_subset ⟨hq_st, hq_fg⟩ Subset.rfl))
    exact (measure_mono hsub_st).trans
      (P.measure_stop2_le hn hC_Riesz H hK hE h0E hdiam hRiesz hcond.1 hcond.2.1 hp_sp.2.2.1 hfg)
  have hFF_sum : ∑ p ∈ FF, ∑ q ∈ chOf p, μH[n] (H.cube q.1 q.2) ≤
      ENNReal.ofReal (1 / 16 : ℝ) * SF +
      ENNReal.ofReal ((P.C₂St / P.δV ^ 2) * (((P.MShell : ℝ) + 3) * (41 : ℝ) ^ (n + 1))) *
        ∫⁻ w in Metric.ball 0 25 ∩ Eᶜ, g_car w ∂volume := by
    have hsum1 := Finset.sum_le_sum hFF_term
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum1
    have hP3 : ∀ p ∈ FF, ∀ k x, treeMem p k x → ‖x‖ ≤ 3 := by
      intro p hp k x hm
      obtain ⟨_, j, hj⟩ := (hmem_iff p).mp (Finset.mem_filter.mp hp).1
      have hp_sp := (hsp j).1 p hj
      have hfg : P.IsFlatGood E R₀ p.1 p.2 := by
        simpa [FF, CoronaParams.finFlat] using (Finset.mem_filter.mp hp).2
      have hcond : P.kInit ≤ p.1 ∧ p.2 ∈ H.net p.1 ∧ P.IsFlatGood E R₀ p.1 p.2 :=
        ⟨by omega, hp_sp.2.1, hfg⟩
      simp only [treeMem, hcond, and_self, ↓reduceDIte] at hm
      set T := P.buildFlatTree hn hC_Riesz H hKE hE hdiam hRiesz hcond.1 hcond.2.1 hcond.2.2
      have hx_in : x ∈ H.cube p.1 p.2 := by
        have hsub := H.cube_subset_ancUp (T.scale_ge k x hm) (T.net_mem k x hm)
        rw [T.ancestor_root k x hm] at hsub
        exact hsub (H.self_mem_cube hKcl (T.net_mem k x hm))
      have hx_b3 := hp_sp.2.2.2.2 hx_in
      simpa [Metric.mem_closedBall, dist_zero_right] using hx_b3.2
    have hcar_sum := sum_treeCarlesonEnergy_le H hKE FF treeMem
      (P.finFlat_trees_node_disjoint hn hC_Riesz H hK hE hdiam hRiesz hR₀ N) hP3 P.MShell hg_meas
    refine hsum1.trans (add_le_add_right ?_ _)
    calc ENNReal.ofReal (P.C₂St / P.δV ^ 2) *
          ∑ p ∈ FF, ∫⁻ w in treeCarlesonSet H E (treeMem p) P.MShell, g_car w ∂volume
        ≤ ENNReal.ofReal (P.C₂St / P.δV ^ 2) *
            (ENNReal.ofReal (((P.MShell : ℝ) + 3) * (41 : ℝ) ^ (n + 1)) *
              ∫⁻ w in Metric.ball 0 25 ∩ Eᶜ, g_car w ∂volume) :=
          mul_le_mul_right hcar_sum _
      _ = ENNReal.ofReal ((P.C₂St / P.δV ^ 2) * (((P.MShell : ℝ) + 3) * (41 : ℝ) ^ (n + 1))) *
            ∫⁻ w in Metric.ball 0 25 ∩ Eᶜ, g_car w ∂volume := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by have := P.hC₂_st_pos; positivity)]
  have hFN_sum : ∑ p ∈ FN, ∑ q ∈ chOf p, μH[n] (H.cube q.1 q.2) ≤ SN :=
    Finset.sum_le_sum fun p hp ↦ hch_sub_parent p (Finset.mem_filter.mp hp).1
  have hFB_sum : ∑ p ∈ FB, ∑ q ∈ chOf p, μH[n] (H.cube q.1 q.2) ≤ SB :=
    Finset.sum_le_sum fun p hp ↦ hch_sub_parent p (Finset.mem_filter.mp hp).1
  calc SF ≤ ∑ p ∈ F0 ∪ (FF.biUnion chOf ∪ FN.biUnion chOf ∪ FB.biUnion chOf),
        μH[n] (H.cube p.1 p.2) := Finset.sum_le_sum_of_subset hcov
    _ ≤ (∑ p ∈ F0, μH[n] (H.cube p.1 p.2)) +
          (((∑ p ∈ FF.biUnion chOf, μH[n] (H.cube p.1 p.2)) +
            ∑ p ∈ FN.biUnion chOf, μH[n] (H.cube p.1 p.2)) +
            ∑ p ∈ FB.biUnion chOf, μH[n] (H.cube p.1 p.2)) :=
        (ennreal_sum_union_le _ _ _).trans (add_le_add_right
          ((ennreal_sum_union_le _ _ _).trans (add_le_add_left (ennreal_sum_union_le _ _ _) _)) _)
    _ ≤ (∑ p ∈ F0, μH[n] (H.cube p.1 p.2)) +
          (((∑ p ∈ FF, ∑ q ∈ chOf p, μH[n] (H.cube q.1 q.2)) +
            ∑ p ∈ FN, ∑ q ∈ chOf p, μH[n] (H.cube q.1 q.2)) +
            ∑ p ∈ FB, ∑ q ∈ chOf p, μH[n] (H.cube q.1 q.2)) :=
        add_le_add_right (add_le_add (add_le_add (ennreal_sum_biUnion_le _ _ _)
          (ennreal_sum_biUnion_le _ _ _)) (ennreal_sum_biUnion_le _ _ _)) _
    _ ≤ μH[n] (E ∩ Metric.closedBall 0 3) +
          ((ENNReal.ofReal (1 / 16 : ℝ) * SF +
            ENNReal.ofReal ((P.C₂St / P.δV ^ 2) *
              (((P.MShell : ℝ) + 3) * (41 : ℝ) ^ (n + 1))) *
              (∫⁻ w in Metric.ball 0 25 ∩ Eᶜ, g_car w ∂volume) + SN) + SB) :=
        add_le_add hF0_le (add_le_add (add_le_add hFF_sum hFN_sum) hFB_sum)
    _ = μH[n] (E ∩ Metric.closedBall 0 3) + ENNReal.ofReal (1 / 16 : ℝ) * SF +
          ENNReal.ofReal ((P.C₂St / P.δV ^ 2) *
            (((P.MShell : ℝ) + 3) * (41 : ℝ) ^ (n + 1))) *
            (∫⁻ w in Metric.ball 0 25 ∩ Eᶜ, g_car w ∂volume) + SN + SB := by
        simp only [add_assoc]

end LayeredCorona

end
end MeasureTheory
