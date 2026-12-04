/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.HereditaryGraph.RadiusTwoCore
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Biclique-Free Degeneracy for Universal Radius-Two Trees

This module proves the biclique-free degeneracy theorem for graphs forbidding a universal
radius-two tree `SimpleGraph.radiusTwoTree s s` as an induced subgraph and a complete bipartite
graph `completeBipartiteGraph (Fin a) (Fin b)` as a subgraph, together with the resulting
colorability bound for graphs excluding `completeEquipartiteGraph 2 t`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

Inside `namespace PaperLib.SimpleGraph`:

- `exists_isSubgraphDegenerate_of_radiusTwoTree_free_of_not_completeBipartiteGraph`:
  for `s : ℕ`, `a ≥ 1`, and `b ≥ 1`, every finite `(radiusTwoTree s s)`-free graph not
  containing `K_{a, b}` as a subgraph is `D`-degenerate for a constant `D` depending only on
  `s`, `a`, and `b`.
- `exists_colorable_of_radiusTwoTree_free_of_not_completeEquipartiteGraph_two`:
  for `s : ℕ` and `t ≥ 1`, every finite `(radiusTwoTree s s)`-free graph not containing
  `K_{t, t}` (`completeEquipartiteGraph 2 t`) as a subgraph is `C`-colorable for a constant `C`
  depending only on `s` and `t`.

## References

- H. A. Kierstead and S. G. Penrice, *Radius two trees specify $\chi$-bounded classes*,
  J. Combin. Theory Ser. B **60** (1994), 305–325.
- A. Scott and P. Seymour, *A survey of $\chi$-boundedness*,
  J. Graph Theory **95** (2020), 473–504.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section Helpers

/-- Embed `K_{a, b}` as a subgraph from two disjoint finsets of sizes at least `a` and `b`
that are complete to each other. -/
private lemma completeBipartiteGraph_isContained_of_finset {V : Type*} {G : SimpleGraph V}
    {a b : ℕ} {A B : Finset V} (hdisj : Disjoint A B)
    (hA : a ≤ A.card) (hB : b ≤ B.card)
    (hadj : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v) :
    completeBipartiteGraph (Fin a) (Fin b) ⊑ G := by
  have hEA : Nonempty (Fin a ↪ A) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hA)
  have hEB : Nonempty (Fin b ↪ B) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hB)
  let fA : Fin a ↪ A := Classical.choice hEA
  let fB : Fin b ↪ B := Classical.choice hEB
  let φ : Fin a ⊕ Fin b → V
    | Sum.inl i => (fA i).1
    | Sum.inr j => (fB j).1
  have hφ_inj : Function.Injective φ := by
    rintro (i₁ | j₁) (i₂ | j₂) h
    · exact congrArg Sum.inl (fA.injective (Subtype.ext h))
    · dsimp [φ] at h
      exact (Finset.disjoint_left.mp hdisj (fA i₁).2 (h ▸ (fB j₂).2)).elim
    · dsimp [φ] at h
      exact (Finset.disjoint_left.mp hdisj (fA i₂).2 (h.symm ▸ (fB j₁).2)).elim
    · exact congrArg Sum.inr (fB.injective (Subtype.ext h))
  have hφ_adj : ∀ {x y : Fin a ⊕ Fin b},
      (completeBipartiteGraph (Fin a) (Fin b)).Adj x y → G.Adj (φ x) (φ y) := by
    rintro (i | j) (i' | j') h
    · simp at h
    · exact hadj _ (fA i).2 _ (fB j').2
    · exact (hadj _ (fA i').2 _ (fB j).2).symm
    · simp at h
  exact ⟨⟨⟨φ, hφ_adj⟩, hφ_inj⟩⟩

/-- Subgraph exclusion passes to induced subgraphs. -/
private lemma not_isContained_induce {V W : Type*} {K : SimpleGraph W} {G : SimpleGraph V}
    (hnot : ¬ (K ⊑ G)) (S : Set V) : ¬ (K ⊑ G.induce S) := by
  rintro ⟨f⟩
  exact hnot ⟨⟨⟨fun x ↦ (f x).1, fun h ↦ f.toHom.map_rel h⟩,
    Subtype.val_injective.comp f.injective⟩⟩

/-- Excluding `K_{a+1, b}` in `H` forces `K_{a, b}`-freeness in every open neighborhood. -/
private lemma not_completeBipartiteGraph_induce_neighborSet {V : Type*} {H : SimpleGraph V}
    {a b : ℕ} (hnot : ¬ (completeBipartiteGraph (Fin (a + 1)) (Fin b) ⊑ H)) (r : V) :
    ¬ (completeBipartiteGraph (Fin a) (Fin b) ⊑ H.induce (H.neighborSet r)) := by
  rintro ⟨f⟩
  let φ : Fin (a + 1) ⊕ Fin b → V
    | Sum.inl i => Fin.lastCases r (fun j ↦ (f (Sum.inl j)).1) i
    | Sum.inr j => (f (Sum.inr j)).1
  have hr_ne : ∀ x, r ≠ (f x).1 := fun x ↦ (f x).2.ne
  have hφ_inj : Function.Injective φ := by
    rintro (i₁ | j₁) (i₂ | j₂) h
    · refine congrArg Sum.inl ?_
      revert h
      refine Fin.lastCases ?_ (fun k₁ ↦ ?_) i₁ <;> refine Fin.lastCases ?_ (fun k₂ ↦ ?_) i₂
      · intro _; rfl
      · intro h'
        simp only [φ, Fin.lastCases_last, Fin.lastCases_castSucc] at h'
        exact (hr_ne (Sum.inl k₂) h').elim
      · intro h'
        simp only [φ, Fin.lastCases_last, Fin.lastCases_castSucc] at h'
        exact (hr_ne (Sum.inl k₁) h'.symm).elim
      · intro h'
        simp only [φ, Fin.lastCases_castSucc] at h'
        have heq := f.injective (Subtype.ext h')
        exact congrArg Fin.castSucc (Sum.inl.inj heq)
    · revert h
      refine Fin.lastCases ?_ (fun k₁ ↦ ?_) i₁
      · intro h'
        simp only [φ, Fin.lastCases_last] at h'
        exact (hr_ne (Sum.inr j₂) h').elim
      · intro h'
        simp only [φ, Fin.lastCases_castSucc] at h'
        exact absurd (f.injective (Subtype.ext h')) (by simp)
    · revert h
      refine Fin.lastCases ?_ (fun k₂ ↦ ?_) i₂
      · intro h'
        simp only [φ, Fin.lastCases_last] at h'
        exact (hr_ne (Sum.inr j₁) h'.symm).elim
      · intro h'
        simp only [φ, Fin.lastCases_castSucc] at h'
        exact absurd (f.injective (Subtype.ext h')) (by simp)
    · have heq := f.injective (Subtype.ext h)
      exact congrArg Sum.inr (Sum.inr.inj heq)
  have hφ_adj : ∀ {x y : Fin (a + 1) ⊕ Fin b},
      (completeBipartiteGraph (Fin (a + 1)) (Fin b)).Adj x y → H.Adj (φ x) (φ y) := by
    rintro (i | j) (i' | j') h
    · simp at h
    · refine Fin.lastCases ?_ (fun k ↦ ?_) i
      · simp only [φ, Fin.lastCases_last]
        exact (f (Sum.inr j')).2
      · simp only [φ, Fin.lastCases_castSucc]
        exact f.toHom.map_rel (by simp)
    · refine Fin.lastCases ?_ (fun k ↦ ?_) i'
      · simp only [φ, Fin.lastCases_last]
        exact (f (Sum.inr j)).2.symm
      · simp only [φ, Fin.lastCases_castSucc]
        exact f.toHom.map_rel (by simp)
    · simp at h
  exact hnot ⟨⟨⟨φ, hφ_adj⟩, hφ_inj⟩⟩

/-- In a `K_{a+1, b}`-free graph, the number of vertices in `B` having at least `a + 1`
neighbors in a disjoint finset `A` is at most `A.card.choose (a + 1) * (b - 1)`. -/
private lemma card_filter_heavy_le {V : Type*} {H : SimpleGraph V}
    [DecidableRel H.Adj] {a b : ℕ}
    (hnot : ¬ (completeBipartiteGraph (Fin (a + 1)) (Fin b) ⊑ H))
    {A B : Finset V} (hdisj : Disjoint A B) :
    (B.filter fun w ↦ a + 1 ≤ (A.filter fun u ↦ H.Adj u w).card).card ≤
      A.card.choose (a + 1) * (b - 1) := by
  classical
  let heavy := B.filter fun w ↦ a + 1 ≤ (A.filter fun u ↦ H.Adj u w).card
  let cov : Finset V → Finset V := fun S ↦ B.filter fun w ↦ ∀ u ∈ S, H.Adj u w
  have hsub : heavy ⊆ (A.powersetCard (a + 1)).biUnion cov := by
    intro w hw
    simp only [heavy, Finset.mem_filter] at hw
    obtain ⟨S, hSA, hScard⟩ := Finset.exists_subset_card_eq hw.2
    refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨?_, hScard⟩, ?_⟩
    · intro u hu
      exact (Finset.mem_filter.mp (hSA hu)).1
    · simp only [cov, Finset.mem_filter]
      exact ⟨hw.1, fun u hu ↦ (Finset.mem_filter.mp (hSA hu)).2⟩
  have hcov : ∀ S ∈ A.powersetCard (a + 1), (cov S).card ≤ b - 1 := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    by_contra hlt
    have hb_le : b ≤ (cov S).card := by omega
    have hdisjS : Disjoint S (cov S) :=
      hdisj.mono hS.1 (Finset.filter_subset _ _)
    have hK := completeBipartiteGraph_isContained_of_finset hdisjS hS.2.ge hb_le
      (fun u hu w hw ↦ (Finset.mem_filter.mp hw).2 u hu)
    exact hnot hK
  calc
    heavy.card ≤ ((A.powersetCard (a + 1)).biUnion cov).card := Finset.card_le_card hsub
    _ ≤ ∑ S ∈ A.powersetCard (a + 1), (cov S).card := Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ A.powersetCard (a + 1), (b - 1) := Finset.sum_le_sum hcov
    _ = (A.powersetCard (a + 1)).card * (b - 1) := by simp
    _ = A.card.choose (a + 1) * (b - 1) := by rw [Finset.card_powersetCard]

/-- Every `c`-colorable induced subgraph on a finset `X` contains an independent subset `I ⊆ X`
with `X.card ≤ c * I.card`. -/
private lemma exists_indep_subset_of_colorable {V : Type*} {H : SimpleGraph V}
    {X : Finset V} {c : ℕ} (hcol : (H.induce (X : Set V)).Colorable c) :
    ∃ I : Finset V, I ⊆ X ∧ H.IsIndepSet (I : Set V) ∧ X.card ≤ c * I.card := by
  classical
  by_cases hX : X.Nonempty
  · obtain ⟨C⟩ := hcol
    obtain ⟨v₀, hv₀⟩ := hX
    have : Nonempty (Fin c) := ⟨C ⟨v₀, hv₀⟩⟩
    let cls : Fin c → Finset V := fun i ↦ X.filter fun v ↦ ∃ hv : v ∈ X, C ⟨v, hv⟩ = i
    have hcover : X ⊆ Finset.univ.biUnion cls := by
      intro v hv
      exact Finset.mem_biUnion.mpr ⟨C ⟨v, hv⟩, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨hv, hv, rfl⟩⟩
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_max_image Finset.univ (fun i : Fin c ↦ (cls i).card) Finset.univ_nonempty
    refine ⟨cls i₀, Finset.filter_subset _ _, ?_, ?_⟩
    · intro u hu v hv _ hadj
      simp only [Finset.mem_coe, cls, Finset.mem_filter] at hu hv
      rcases hu.2 with ⟨huX, huC⟩
      rcases hv.2 with ⟨hvX, hvC⟩
      have hne : C ⟨u, huX⟩ ≠ C ⟨v, hvX⟩ := C.valid (show (H.induce (X : Set V)).Adj _ _ from hadj)
      exact hne (huC.trans hvC.symm)
    · calc
        X.card ≤ (Finset.univ.biUnion cls).card := Finset.card_le_card hcover
        _ ≤ ∑ i : Fin c, (cls i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin c, (cls i₀).card := Finset.sum_le_sum (fun i _ ↦ hi₀ i (Finset.mem_univ i))
        _ = c * (cls i₀).card := by simp
  · rw [Finset.not_nonempty_iff_eq_empty] at hX
    subst hX
    exact ⟨∅, Finset.Subset.rfl, by simp [IsIndepSet], by simp⟩

/-- Inside a `D₀`-degenerate induced subgraph on a finset `N`, there is an independent subset
`I ⊆ N` of low internal degree (`≤ 4 * D₀`) satisfying `N.card ≤ 2 * (D₀ + 1) * I.card`. -/
private lemma exists_low_deg_indep_subset {V : Type*} {H : SimpleGraph V}
    [DecidableRel H.Adj] {N : Finset V} {D₀ : ℕ}
    (hdeg : (H.induce (N : Set V)).IsSubgraphDegenerate D₀) :
    ∃ I : Finset V, I ⊆ N ∧ H.IsIndepSet (I : Set V) ∧
      (∀ u ∈ I, (N.filter fun w ↦ H.Adj u w).card ≤ 4 * D₀) ∧
      N.card ≤ 2 * (D₀ + 1) * I.card := by
  classical
  let G_N := H.induce (N : Set V)
  have hcard_edge : G_N.edgeFinset.card ≤ D₀ * N.card := by
    have h1 := hdeg.isDegenerate.card_edgeFinset_le
    simpa [G_N, Fintype.card_coe] using h1
  have hdeg_eq : ∀ u : (N : Set V), G_N.degree u = (N.filter fun w ↦ H.Adj u.1 w).card := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ ↦ w.1) ?_ ?_ ?_
    · intro w hw
      rw [mem_neighborFinset] at hw
      exact Finset.mem_filter.mpr ⟨w.2, hw⟩
    · intro w₁ _ w₂ _ h
      exact Subtype.ext h
    · intro w hw
      rw [Finset.mem_filter] at hw
      exact ⟨⟨w, hw.1⟩, (mem_neighborFinset _ _ _).mpr hw.2, rfl⟩
  have hsum_deg : ∑ u ∈ N, (N.filter fun w ↦ H.Adj u w).card ≤ 2 * D₀ * N.card := by
    have hhs := G_N.sum_degrees_eq_twice_card_edges
    have hsum_eq : ∑ u ∈ N, (N.filter fun w ↦ H.Adj u w).card =
      ∑ u : (N : Set V), G_N.degree u := by
      rw [← Finset.sum_coe_sort N]
      exact Finset.sum_congr rfl fun u _ ↦ (hdeg_eq u).symm
    rw [hsum_eq, hhs]
    nlinarith
  let N_low := N.filter fun u ↦ (N.filter fun w ↦ H.Adj u w).card ≤ 4 * D₀
  let N_high := N.filter fun u ↦ 4 * D₀ < (N.filter fun w ↦ H.Adj u w).card
  have hpart : N_low.card + N_high.card = N.card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := N) (p := fun u ↦ (N.filter fun w ↦ H.Adj u w).card ≤ 4 * D₀)
    simpa [N_low, N_high, not_le] using h
  have hhigh_sum : (4 * D₀ + 1) * N_high.card ≤ ∑ u ∈ N, (N.filter fun w ↦ H.Adj u w).card := by
    calc
      (4 * D₀ + 1) * N_high.card = ∑ _u ∈ N_high, (4 * D₀ + 1) := by simp [mul_comm]
      _ ≤ ∑ u ∈ N_high, (N.filter fun w ↦ H.Adj u w).card := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          have := (Finset.mem_filter.mp hu).2
          omega
      _ ≤ ∑ u ∈ N, (N.filter fun w ↦ H.Adj u w).card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hlow_half : N.card ≤ 2 * N_low.card := by
    have : N_high.card ≤ N_low.card := by nlinarith
    omega
  have hcol_low : (H.induce (N_low : Set V)).Colorable (D₀ + 1) :=
    hdeg.colorable_of_finite.induce_mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  obtain ⟨I, hI_sub, hI_indep, hI_card⟩ := exists_indep_subset_of_colorable hcol_low
  refine ⟨I, hI_sub.trans (Finset.filter_subset _ _), hI_indep, ?_, ?_⟩
  · intro u hu
    exact (Finset.mem_filter.mp (hI_sub hu)).2
  · calc
      N.card ≤ 2 * N_low.card := hlow_half
      _ ≤ 2 * ((D₀ + 1) * I.card) := Nat.mul_le_mul_left 2 hI_card
      _ = 2 * (D₀ + 1) * I.card := by ring

/-- Recursive leaf-set size sequence used to clean all cross-edges between `s` pairwise disjoint
leaf finsets in a `K_{a+1, b}`-free graph. -/
private def bicliqueKSeq (s a b : ℕ) : ℕ → ℕ
  | 0 => s
  | r + 1 =>
      let n := bicliqueKSeq s a b r + s * a
      max n (s * n.choose (a + 1) * (b - 1) + s)

/-- Given `s` pairwise disjoint finsets `L₀ i` of size at least `bicliqueKSeq s a b s` in a
`K_{a+1, b}`-free graph, shrink them to pairwise anticomplete subsets of size at least `s`. -/
private lemma exists_anticomplete_subsets {V : Type*} {H : SimpleGraph V}
    {s a b : ℕ}
    (hnot : ¬ (completeBipartiteGraph (Fin (a + 1)) (Fin b) ⊑ H))
    (L₀ : Fin s → Finset V)
    (hcard : ∀ i, bicliqueKSeq s a b s ≤ (L₀ i).card)
    (hdisj : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (L₀ i₁) (L₀ i₂)) :
    ∃ L : Fin s → Finset V,
      (∀ i, L i ⊆ L₀ i) ∧
      (∀ i, s ≤ (L i).card) ∧
      (∀ i₁ i₂, i₁ ≠ i₂ → ∀ u ∈ L i₁, ∀ v ∈ L i₂, ¬ H.Adj u v) := by
  classical
  have hstep : ∀ j ≤ s, ∃ L : Fin s → Finset V,
      (∀ i, L i ⊆ L₀ i) ∧
      (∀ i : Fin s, i.val < j → s ≤ (L i).card) ∧
      (∀ i : Fin s, j ≤ i.val → bicliqueKSeq s a b (s - j) ≤ (L i).card) ∧
      (∀ i₁ i₂ : Fin s, i₁.val < j → i₁ ≠ i₂ → ∀ u ∈ L i₁, ∀ v ∈ L i₂, ¬ H.Adj u v) := by
    intro j
    induction j with
    | zero =>
        intro _
        exact ⟨L₀, fun _ ↦ Finset.Subset.rfl, fun i hi ↦ by omega,
          fun i _ ↦ by simpa using hcard i, fun i₁ _ hi₁ ↦ by omega⟩
    | succ j ih =>
        intro hjs
        obtain ⟨L, hL_sub, hL_lt, hL_ge, hL_anti⟩ := ih (by omega)
        let jfin : Fin s := ⟨j, by omega⟩
        let r := s - (j + 1)
        have hsr : s - j = r + 1 := by omega
        let nr := bicliqueKSeq s a b r + s * a
        have hK_ge_nr : nr ≤ bicliqueKSeq s a b (r + 1) := le_max_left _ _
        have hK_ge_bad : s * nr.choose (a + 1) * (b - 1) + s ≤ bicliqueKSeq s a b (r + 1) :=
          le_max_right _ _
        have hT_ex : ∀ q : Fin s, j < q.val → ∃ T : Finset V, T ⊆ L q ∧ T.card = nr := by
          intro q hq
          have hq_ge : nr ≤ (L q).card :=
            hK_ge_nr.trans (hsr ▸ hL_ge q (by omega))
          exact Finset.exists_subset_card_eq hq_ge
        let T : Fin s → Finset V := fun q ↦
          if hq : j < q.val then Classical.choose (hT_ex q hq) else L q
        have hT_sub : ∀ q, T q ⊆ L q := fun q ↦ by
          dsimp [T]
          split_ifs with hq
          · exact (Classical.choose_spec (hT_ex q hq)).1
          · exact Finset.Subset.rfl
        have hT_card : ∀ q : Fin s, j < q.val → (T q).card = nr := fun q hq ↦ by
          dsimp [T]
          split_ifs
          exact (Classical.choose_spec (hT_ex q hq)).2
        let Qgt : Finset (Fin s) := Finset.univ.filter fun q ↦ j < q.val
        let bad : Fin s → Finset V := fun q ↦
          (L jfin).filter fun w ↦ a + 1 ≤ ((T q).filter fun u ↦ H.Adj u w).card
        let allBad : Finset V := Qgt.biUnion bad
        have hallBad_card : allBad.card ≤ s * nr.choose (a + 1) * (b - 1) := by
          calc
            allBad.card ≤ ∑ q ∈ Qgt, (bad q).card := Finset.card_biUnion_le
            _ ≤ ∑ _q ∈ Qgt, (nr.choose (a + 1) * (b - 1)) := by
                refine Finset.sum_le_sum fun q hq ↦ ?_
                have hq_gt : j < q.val := (Finset.mem_filter.mp hq).2
                have hq_ne : q ≠ jfin := fun heq ↦ by
                  have : q.val = j := congrArg Fin.val heq
                  omega
                have hdisj_q : Disjoint (T q) (L jfin) :=
                  (hdisj q jfin hq_ne).mono ((hT_sub q).trans (hL_sub q)) (hL_sub jfin)
                have hbd := card_filter_heavy_le hnot hdisj_q
                simpa [bad, hT_card q hq_gt] using hbd
            _ = Qgt.card * (nr.choose (a + 1) * (b - 1)) := by simp
            _ ≤ s * (nr.choose (a + 1) * (b - 1)) := by
                have hQ : Qgt.card ≤ s := by
                  simpa using Finset.card_filter_le (s := (Finset.univ : Finset (Fin s)))
                    (p := fun q ↦ j < q.val)
                exact Nat.mul_le_mul_right _ hQ
            _ = s * nr.choose (a + 1) * (b - 1) := by ring
        let good : Finset V := L jfin \ allBad
        have hgood_card : s ≤ good.card := by
          have hj_card : bicliqueKSeq s a b (r + 1) ≤ (L jfin).card :=
            hsr ▸ hL_ge jfin (le_refl j)
          have hsub_u : L jfin ⊆ good ∪ allBad := by
            intro w hw
            by_cases hwb : w ∈ allBad
            · exact Finset.mem_union_right _ hwb
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, hwb⟩)
          have hle : (L jfin).card ≤ good.card + allBad.card :=
            (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
          omega
        obtain ⟨Bj, hBj_sub, hBj_card⟩ := Finset.exists_subset_card_eq hgood_card
        have hBj_L : Bj ⊆ L jfin := hBj_sub.trans Finset.sdiff_subset
        have hBj_deg : ∀ q : Fin s, j < q.val → ∀ w ∈ Bj,
            ((T q).filter fun u ↦ H.Adj u w).card ≤ a := by
          intro q hq w hw
          have hw_good := hBj_sub hw
          rw [Finset.mem_sdiff] at hw_good
          have hnot_bad : w ∉ bad q := fun hwb ↦
            hw_good.2 (Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩,
              hwb⟩)
          simp only [bad, Finset.mem_filter, not_and, not_le] at hnot_bad
          have := hnot_bad hw_good.1
          omega
        let L' : Fin s → Finset V := fun i ↦
          if i.val < j then L i
          else if i.val = j then Bj
          else (T i).filter fun u ↦ ∀ w ∈ Bj, ¬ H.Adj w u
        have hL'_le_L : ∀ i, L' i ⊆ L i := by
          intro i
          dsimp [L']
          split_ifs with h1 h2
          · exact Finset.Subset.rfl
          · have hi : i = jfin := Fin.ext h2
            simpa [hi] using hBj_L
          · exact (Finset.filter_subset _ _).trans (hT_sub i)
        refine ⟨L', fun i ↦ (hL'_le_L i).trans (hL_sub i), ?_, ?_, ?_⟩
        · intro i hi
          dsimp [L']
          split_ifs with h1 h2
          · exact hL_lt i h1
          · exact hBj_card.ge
          · omega
        · intro i hi
          have hgt : j < i.val := by omega
          have hL'_eq : L' i = (T i).filter fun u ↦ ∀ w ∈ Bj, ¬ H.Adj w u := by
            dsimp [L']
            split_ifs <;> first | omega | rfl
          rw [hL'_eq]
          let del := Bj.biUnion fun w ↦ (T i).filter fun u ↦ H.Adj u w
          have hT_cov : T i ⊆ ((T i).filter fun u ↦ ∀ w ∈ Bj, ¬ H.Adj w u) ∪ del := by
            intro u hu
            by_cases hclean : ∀ w ∈ Bj, ¬ H.Adj w u
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hclean⟩)
            · push Not at hclean
              rcases hclean with ⟨w, hw, hadj⟩
              exact Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_filter.mpr ⟨hu, hadj.symm⟩⟩)
          have hdel_card : del.card ≤ s * a := by
            calc
              del.card ≤ ∑ w ∈ Bj, ((T i).filter fun u ↦ H.Adj u w).card := Finset.card_biUnion_le
              _ ≤ ∑ _w ∈ Bj, a := Finset.sum_le_sum fun w hw ↦ hBj_deg i hgt w hw
              _ = Bj.card * a := by simp
              _ = s * a := by rw [hBj_card]
          have hle : (T i).card ≤ ((T i).filter fun u ↦ ∀ w ∈ Bj, ¬ H.Adj w u).card + del.card :=
            (Finset.card_le_card hT_cov).trans (Finset.card_union_le _ _)
          have hTi_eq : (T i).card = bicliqueKSeq s a b r + s * a := hT_card i hgt
          change bicliqueKSeq s a b r ≤ _
          omega
        · intro i₁ i₂ hi₁ hne u hu v hv
          by_cases h1 : i₁.val < j
          · have hu' : u ∈ L i₁ := hL'_le_L i₁ hu
            have hv' : v ∈ L i₂ := hL'_le_L i₂ hv
            exact hL_anti i₁ i₂ h1 hne u hu' v hv'
          · have h1eq : i₁.val = j := by omega
            have huBj : u ∈ Bj := by
              dsimp [L'] at hu
              split_ifs at hu
              exact hu
            by_cases h2 : i₂.val < j
            · have hv' : v ∈ L i₂ := hL'_le_L i₂ hv
              have hu' : u ∈ L i₁ := hL'_le_L i₁ hu
              exact fun hadj ↦ hL_anti i₂ i₁ h2 (Ne.symm hne) v hv' u hu' hadj.symm
            · have h2ne : i₂.val ≠ j := fun h2eq ↦ hne (Fin.ext (h1eq.trans h2eq.symm))
              dsimp [L'] at hv
              split_ifs at hv
              exact (Finset.mem_filter.mp hv).2 u huBj
  obtain ⟨L, hL_sub, hL_lt, _, hL_anti⟩ := hstep s (le_refl s)
  exact ⟨L, hL_sub, fun i ↦ hL_lt i i.isLt, fun i₁ i₂ hne ↦ hL_anti i₁ i₂ i₁.isLt hne⟩

/-- Explicit degeneracy bound for `(radiusTwoTree s s)`-free, `K_{a'+1, b}`-free graphs. -/
private def bicliqueDegBound (s b : ℕ) : ℕ → ℕ
  | 0 => b - 1
  | a' + 1 =>
      let a := a' + 1
      let D₀ := bicliqueDegBound s b a'
      let K := bicliqueKSeq s a b s
      let m := (2 * (K * a) + 1) * s
      max (2 * (D₀ + 1) * m) (4 * D₀ + m.choose (a + 1) * (b - 1) + (D₀ + 1) * K)

/-- Inductive proof of `IsSubgraphDegenerate (bicliqueDegBound s b a')` for all finite
`(radiusTwoTree s s)`-free, `K_{a'+1, b}`-free graphs. -/
private theorem isSubgraphDegenerate_bicliqueDegBound (s b : ℕ) (hb : 1 ≤ b) :
    ∀ (a' : ℕ) {V : Type*} [Finite V] (G : SimpleGraph V),
      G.IsInducedSubgraphFree (radiusTwoTree s s) →
      ¬ (completeBipartiteGraph (Fin (a' + 1)) (Fin b) ⊑ G) →
      G.IsSubgraphDegenerate (bicliqueDegBound s b a')
  | 0, V, _, G, _, hnot => by
      classical
      intro S _ hS_ne
      obtain ⟨v, hvS⟩ := hS_ne
      refine ⟨v, hvS, ?_⟩
      have hsub : {w ∈ S | G.Adj v w} ⊆ G.neighborSet v := fun w hw ↦ hw.2
      have hfin : (G.neighborSet v).Finite := Set.toFinite _
      have hlt : (G.neighborSet v).ncard < b := by
        by_contra hge
        push Not at hge
        have hcard : b ≤ hfin.toFinset.card := by
          rwa [← Set.ncard_eq_toFinset_card _ hfin]
        have hdisj : Disjoint ({v} : Finset V) hfin.toFinset := by
          rw [Finset.disjoint_singleton_left, Set.Finite.mem_toFinset]
          exact G.irrefl
        have hK := completeBipartiteGraph_isContained_of_finset hdisj
          (by simp : 1 ≤ ({v} : Finset V).card) hcard
          (fun u hu w hw ↦ by
            rw [Finset.mem_singleton.mp hu]
            exact (Set.Finite.mem_toFinset hfin).mp hw)
        exact hnot hK
      have hle : {w ∈ S | G.Adj v w}.ncard ≤ (G.neighborSet v).ncard :=
        Set.ncard_le_ncard hsub hfin
      change _ ≤ b - 1
      omega
  | a' + 1, V, _, G, hG_free, hG_not => by
      intro S hS_fin hS_ne
      have : Finite S := hS_fin.to_subtype
      have : Nonempty S := hS_ne.to_subtype
      have : Fintype S := Fintype.ofFinite S
      classical
      let H : SimpleGraph S := G.induce S
      have hH_free : H.IsInducedSubgraphFree (radiusTwoTree s s) := hG_free.induce S
      have hH_not : ¬ (completeBipartiteGraph (Fin (a' + 2)) (Fin b) ⊑ H) :=
        not_isContained_induce hG_not S
      let a := a' + 1
      let D₀ := bicliqueDegBound s b a'
      let K := bicliqueKSeq s a b s
      let m := (2 * (K * a) + 1) * s
      let D := bicliqueDegBound s b (a' + 1)
      have hD_m : 2 * (D₀ + 1) * m ≤ D := le_max_left _ _
      have hD_K : 4 * D₀ + m.choose (a + 1) * (b - 1) + (D₀ + 1) * K ≤ D := le_max_right _ _
      suffices hex : ∃ v : S, (H.neighborFinset v).card ≤ D by
        obtain ⟨v, hv⟩ := hex
        refine ⟨v.1, v.2, ?_⟩
        have heq : {w ∈ S | G.Adj v.1 w} = Subtype.val '' (H.neighborFinset v : Set S) := by
          ext w
          constructor
          · rintro ⟨hwS, hadj⟩
            exact ⟨⟨w, hwS⟩, by simpa [H] using hadj, rfl⟩
          · rintro ⟨⟨w, hwS⟩, hw, rfl⟩
            exact ⟨hwS, by simpa [H] using hw⟩
        rw [heq, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
        exact hv
      by_contra hall
      push Not at hall
      have hnb_deg : ∀ v : S, (H.induce (H.neighborSet v)).IsSubgraphDegenerate D₀ := fun v ↦
        isSubgraphDegenerate_bicliqueDegBound s b hb a' (H.induce (H.neighborSet v))
          (hH_free.induce _) (not_completeBipartiteGraph_induce_neighborSet hH_not v)
      let r : S := Classical.arbitrary S
      let N : Finset S := H.neighborFinset r
      have hN_coe : (N : Set S) = H.neighborSet r := by ext w; simp [N]
      have hN_deg : (H.induce (N : Set S)).IsSubgraphDegenerate D₀ := by
        rw [hN_coe]
        exact hnb_deg r
      obtain ⟨I, hI_sub, hI_indep, hI_low, hI_card⟩ := exists_low_deg_indep_subset hN_deg
      have hm_le_I : m ≤ I.card := by
        have hN_gt : 2 * (D₀ + 1) * m ≤ N.card := (hD_m.trans (hall r).le)
        have hpos : 0 < 2 * (D₀ + 1) := by omega
        exact Nat.le_of_mul_le_mul_left (hN_gt.trans hI_card) hpos
      obtain ⟨I₀, hI₀_sub, hI₀_card⟩ := Finset.exists_subset_card_eq hm_le_I
      let M : Finset S := Finset.univ.filter fun w ↦ w ≠ r ∧ ¬ H.Adj r w
      have hdisj_I₀M : Disjoint I₀ M := by
        rw [Finset.disjoint_left]
        intro u huI₀ huM
        have huN : u ∈ N := hI_sub (hI₀_sub huI₀)
        exact (Finset.mem_filter.mp huM).2.2 ((mem_neighborFinset H r u).mp huN)
      let heavy : Finset S := M.filter fun w ↦ a + 1 ≤ (I₀.filter fun u ↦ H.Adj u w).card
      have hheavy_card : heavy.card ≤ m.choose (a + 1) * (b - 1) := by
        simpa [heavy, hI₀_card] using card_filter_heavy_le hH_not hdisj_I₀M
      let M' : Finset S := M \ heavy
      have hM'_deg : ∀ w ∈ M', (I₀.filter fun u ↦ H.Adj u w).card ≤ a := by
        intro w hw
        rw [Finset.mem_sdiff] at hw
        have hnot_h : w ∉ heavy := hw.2
        simp only [heavy, Finset.mem_filter, not_and, not_le] at hnot_h
        have := hnot_h hw.1
        omega
      have hSu_ex : ∀ u ∈ I₀, ∃ Su : Finset S,
          Su ⊆ M' ∧ Su.card = K ∧ H.IsIndepSet (Su : Set S) ∧ ∀ w ∈ Su, H.Adj u w := by
        intro u hu
        let Xu : Finset S := M'.filter fun w ↦ H.Adj u w
        have hcov : H.neighborFinset u ⊆
            insert r ((N.filter fun w ↦ H.Adj u w) ∪ (heavy ∪ Xu)) := by
          intro w hw
          have hadj : H.Adj u w := (mem_neighborFinset H u w).mp hw
          by_cases hwr : w = r
          · exact Finset.mem_insert.mpr (Or.inl hwr)
          · refine Finset.mem_insert.mpr (Or.inr ?_)
            by_cases hradj : H.Adj r w
            · exact Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨(mem_neighborFinset H r w).mpr hradj, hadj⟩)
            · refine Finset.mem_union_right _ ?_
              have hwM : w ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwr, hradj⟩
              by_cases hwh : w ∈ heavy
              · exact Finset.mem_union_left _ hwh
              · exact Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwM, hwh⟩, hadj⟩)
        have hcard_nb : (H.neighborFinset u).card ≤
            1 + (N.filter fun w ↦ H.Adj u w).card + heavy.card + Xu.card := by
          have h1 := Finset.card_le_card hcov
          have h2 := Finset.card_insert_le r ((N.filter fun w ↦ H.Adj u w) ∪ (heavy ∪ Xu))
          have h3 := Finset.card_union_le (N.filter fun w ↦ H.Adj u w) (heavy ∪ Xu)
          have h4 := Finset.card_union_le heavy Xu
          omega
        have hlow_u : (N.filter fun w ↦ H.Adj u w).card ≤ 4 * D₀ := hI_low u (hI₀_sub hu)
        have hgt_u : D < (H.neighborFinset u).card := hall u
        have hXu_card : (D₀ + 1) * K ≤ Xu.card := by omega
        have hcol_Xu : (H.induce (Xu : Set S)).Colorable (D₀ + 1) := by
          refine (hnb_deg u).colorable_of_finite.induce_mono ?_
          intro w hw
          exact (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
        obtain ⟨Su', hSu'_sub, hSu'_indep, hSu'_card⟩ := exists_indep_subset_of_colorable hcol_Xu
        have hK_le : K ≤ Su'.card :=
          Nat.le_of_mul_le_mul_left (hXu_card.trans hSu'_card) (Nat.succ_pos D₀)
        obtain ⟨Su, hSu_sub, hSu_card⟩ := Finset.exists_subset_card_eq hK_le
        refine ⟨Su, hSu_sub.trans (hSu'_sub.trans (Finset.filter_subset _ _)), hSu_card,
          hSu'_indep.mono (Finset.coe_subset.mpr hSu_sub), fun w hw ↦
            (Finset.mem_filter.mp (hSu'_sub (hSu_sub hw))).2⟩
      let Sfam : S → Finset S := fun u ↦
        if hu : u ∈ I₀ then Classical.choose (hSu_ex u hu) else ∅
      have hSfam_spec : ∀ u ∈ I₀, Sfam u ⊆ M' ∧ (Sfam u).card = K ∧
          H.IsIndepSet (Sfam u : Set S) ∧ ∀ w ∈ Sfam u, H.Adj u w := fun u hu ↦ by
        dsimp [Sfam]
        split_ifs
        exact Classical.choose_spec (hSu_ex u hu)
      let R : S → S → Prop := fun u v ↦ ∃ w ∈ Sfam u, H.Adj v w
      have hR_deg : ∀ u ∈ I₀, {v ∈ (I₀ : Set S) | v ≠ u ∧ R u v}.ncard ≤ K * a := by
        intro u hu
        let B_u : Finset S := (Sfam u).biUnion fun w ↦ I₀.filter fun v ↦ H.Adj v w
        have hsub_Bu : {v ∈ (I₀ : Set S) | v ≠ u ∧ R u v} ⊆ (B_u : Set S) := by
          rintro v ⟨hvI₀, _, w, hw, hadj⟩
          exact Finset.mem_coe.mpr
            (Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_filter.mpr ⟨hvI₀, hadj⟩⟩)
        have hncard : {v ∈ (I₀ : Set S) | v ≠ u ∧ R u v}.ncard ≤ B_u.card := by
          rw [← Set.ncard_coe_finset]
          exact Set.ncard_le_ncard hsub_Bu (Finset.finite_toSet B_u)
        have hBu_card : B_u.card ≤ K * a := by
          calc
            B_u.card ≤ ∑ w ∈ Sfam u, (I₀.filter fun v ↦ H.Adj v w).card := Finset.card_biUnion_le
            _ ≤ ∑ _w ∈ Sfam u, a :=
                Finset.sum_le_sum fun w hw ↦ hM'_deg w ((hSfam_spec u hu).1 hw)
            _ = (Sfam u).card * a := by simp
            _ = K * a := by rw [(hSfam_spec u hu).2.1]
        exact hncard.trans hBu_card
      obtain ⟨J, hJ_sub, hJ_card, hJ_indep⟩ := exists_finset_indep_of_rel_outDegree_le I₀ R hR_deg
      have hs_le_J : s ≤ J.card := by
        have hm_eq : I₀.card = (2 * (K * a) + 1) * s := hI₀_card
        rw [hm_eq] at hJ_card
        exact Nat.le_of_mul_le_mul_left hJ_card (by omega)
      have hEJ : Nonempty (Fin s ↪ J) :=
        Function.Embedding.nonempty_of_card_le (by simpa using hs_le_J)
      let emb : Fin s ↪ J := Classical.choice hEJ
      let c : Fin s → S := fun i ↦ (emb i).1
      have hc_J : ∀ i, c i ∈ J := fun i ↦ (emb i).2
      have hc_I₀ : ∀ i, c i ∈ I₀ := fun i ↦ hJ_sub (hc_J i)
      have hc_inj : Function.Injective c := Subtype.val_injective.comp emb.injective
      let L₀ : Fin s → Finset S := fun i ↦ Sfam (c i)
      have hL₀_disj : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (L₀ i₁) (L₀ i₂) := by
        intro i₁ i₂ hne
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        have hadj₂ : H.Adj (c i₂) w := (hSfam_spec (c i₂) (hc_I₀ i₂)).2.2.2 w hw₂
        exact hJ_indep (c i₁) (hc_J i₁) (c i₂) (hc_J i₂) (fun h ↦ hne (hc_inj h)) ⟨w, hw₁, hadj₂⟩
      obtain ⟨L, hL_sub, hL_card, hL_anti⟩ := exists_anticomplete_subsets hH_not L₀
        (fun i ↦ (hSfam_spec (c i) (hc_I₀ i)).2.1.ge) hL₀_disj
      have htree : radiusTwoTree s s ⊴ H :=
        radiusTwoTree_isIndContained_of_finset_leaves r c L
          (fun i ↦ (mem_neighborFinset H r (c i)).mp (hI_sub (hI₀_sub (hc_I₀ i))))
          hc_inj
          (fun i j hadj ↦
            hI_indep (hI₀_sub (hc_I₀ i)) (hI₀_sub (hc_I₀ j)) hadj.ne hadj)
          hL_card
          (fun i u hu ↦ (hSfam_spec (c i) (hc_I₀ i)).2.2.2 u (hL_sub i hu))
          (fun i u hu ↦ by
            have huM' : u ∈ M' := (hSfam_spec (c i) (hc_I₀ i)).1 (hL_sub i hu)
            exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp huM').1).2)
          (fun i i' hne u hu ↦ by
            have huM' : u ∈ M' := (hSfam_spec (c i) (hc_I₀ i)).1 (hL_sub i hu)
            have hnot_r : ¬ H.Adj r u :=
              (Finset.mem_filter.mp (Finset.mem_sdiff.mp huM').1).2.2
            have hr_c' : H.Adj r (c i') :=
              (mem_neighborFinset H r (c i')).mp (hI_sub (hI₀_sub (hc_I₀ i')))
            refine ⟨fun heq ↦ hnot_r (heq ▸ hr_c'), fun hadj ↦ ?_⟩
            exact hJ_indep (c i) (hc_J i) (c i') (hc_J i') (fun h ↦ hne (hc_inj h))
              ⟨u, hL_sub i hu, hadj⟩)
          (fun i ↦ (hSfam_spec (c i) (hc_I₀ i)).2.2.1.mono (Finset.coe_subset.mpr (hL_sub i)))
          (fun i i' hne ↦ ⟨(hL₀_disj i i' hne).mono (hL_sub i) (hL_sub i'),
            hL_anti i i' hne⟩)
      exact hH_free htree

/-- Isomorphism between `completeBipartiteGraph (Fin t) (Fin t)` and
`completeEquipartiteGraph 2 t`. -/
private def completeBipartiteGraphIsoCompleteEquipartiteTwo (t : ℕ) :
    completeBipartiteGraph (Fin t) (Fin t) ≃g completeEquipartiteGraph 2 t where
  toFun
    | Sum.inl j => (0, j)
    | Sum.inr j => (1, j)
  invFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  left_inv
    | Sum.inl _ => rfl
    | Sum.inr _ => rfl
  right_inv p := by
    rcases p with ⟨i, j⟩
    fin_cases i <;> rfl
  map_rel_iff' {x y} := by
    rcases x with j₁ | j₁ <;> rcases y with j₂ | j₂ <;> simp

end Helpers

/-- Every finite `(radiusTwoTree s s)`-free graph not containing `K_{a, b}` as a subgraph is
`D`-degenerate for a constant `D` depending only on `s`, `a`, and `b`. -/
theorem exists_isSubgraphDegenerate_of_radiusTwoTree_free_of_not_completeBipartiteGraph
    (s a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ D : ℕ, ∀ {V : Type*} [Finite V] (G : SimpleGraph V),
      G.IsInducedSubgraphFree (radiusTwoTree s s) →
      ¬ (completeBipartiteGraph (Fin a) (Fin b) ⊑ G) →
      G.IsSubgraphDegenerate D := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha
  exact ⟨bicliqueDegBound s b a', fun G hfree hnot ↦
    isSubgraphDegenerate_bicliqueDegBound s b hb a' G hfree hnot⟩

/-- Every finite `(radiusTwoTree s s)`-free graph not containing `K_{t, t}`
(`completeEquipartiteGraph 2 t`) as a subgraph is `C`-colorable for a constant `C` depending
only on `s` and `t`. -/
theorem exists_colorable_of_radiusTwoTree_free_of_not_completeEquipartiteGraph_two
    (s t : ℕ) (ht : 1 ≤ t) :
    ∃ C : ℕ, ∀ {V : Type*} [Finite V] (G : SimpleGraph V),
      G.IsInducedSubgraphFree (radiusTwoTree s s) →
      ¬ (completeEquipartiteGraph 2 t ⊑ G) →
      G.Colorable C := by
  obtain ⟨D, hD⟩ :=
    exists_isSubgraphDegenerate_of_radiusTwoTree_free_of_not_completeBipartiteGraph
      s t t ht ht
  refine ⟨D + 1, fun G hfree hnot ↦ ?_⟩
  have hnot_bip : ¬ (completeBipartiteGraph (Fin t) (Fin t) ⊑ G) := by
    rintro ⟨f⟩
    let e := (completeBipartiteGraphIsoCompleteEquipartiteTwo t).symm
    exact hnot ⟨⟨⟨fun x ↦ f (e x), fun h ↦ f.toHom.map_rel (e.map_rel_iff.mpr h)⟩,
      f.injective.comp e.injective⟩⟩
  exact (hD G hfree hnot_bip).colorable_of_finite

end PaperLib.SimpleGraph

end
