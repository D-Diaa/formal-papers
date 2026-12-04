/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.Combinatorics.GraphMinor.HalinSFunction

/-!
# Constructive Clique-Sum Closure, Clique-Tree Models, and Unbreakable Localization

This module develops the constructive clique-sum closure of numerical graph invariants on
`SimpleGraph (Fin n)` together with bounded-adhesion clique-tree decompositions and Helly bag
localization for unbreakable vertex sets under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Constructive clique-sum closure (`PaperLib.SimpleGraph.BoundedAchievable`,
   `PaperLib.SimpleGraph.BoundedAchievable.of_clique_cover`,
   `PaperLib.SimpleGraph.BoundedAchievable.of_isMinor`)**:
   inductive generation under base bounds, spanning subgraphs, and clique-sums along complete
   graphs, clique-boundary minor-model restriction
   (`PaperLib.SimpleGraph.IsMinorModel.preimage_of_clique_boundary`), and minor isotonicity.
2. **Bounded-adhesion clique-tree models
   (`PaperLib.SimpleGraph.boundedAchievable_exists_clique_tree`)**: supergraph tree
   decompositions of clique adhesion `≤ k - 1` at arbitrary level `k : ℕ` whenever `P` is
   minor-monotone and excludes $K_{k+1}$-minors at level `k`.
3. **Unbreakable bag localization (`PaperLib.SimpleGraph.exists_bag_superset_of_unbreakable`,
   `PaperLib.SimpleGraph.not_boundedAchievable_of_unbreakable`)**: Helly localization of
   `d`-unbreakable sets into a single bag of any adhesion-`≤ d` tree decomposition, and
   non-achievability at level `k` for `(k - 1)`-unbreakable graphs of order `> k`
   not minor-contained in any `P`-bounded bag.

## References

* R. Halin, "S-functions for graphs", *Journal of Geometry* 8(1–2) (1976), 171–186.
* R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics 173, Springer, 2017,
  §§12.3–12.4.

## Main declarations

* `PaperLib.SimpleGraph.BoundedAchievable`, `PaperLib.SimpleGraph.BoundedAchievable.mono_bound`,
  `PaperLib.SimpleGraph.IsMinorModel.preimage_of_clique_boundary`,
  `PaperLib.SimpleGraph.cliqueSum_bnd_left`, `PaperLib.SimpleGraph.cliqueSum_bnd_right`,
  `PaperLib.SimpleGraph.cliqueSum_branch_inter_sep_nonempty`,
  `PaperLib.SimpleGraph.cliqueSum_minor_edge_sides`,
  `PaperLib.SimpleGraph.BoundedAchievable.of_clique_cover`,
  `PaperLib.SimpleGraph.BoundedAchievable.of_isMinor`.
* `PaperLib.SimpleGraph.boundedAchievable_exists_clique_tree`,
  `PaperLib.SimpleGraph.exists_bag_superset_of_unbreakable`,
  `PaperLib.SimpleGraph.not_boundedAchievable_of_unbreakable`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Constructive clique-sum closure and minor-model restriction -/

section MinorClosure

/-- Constructive downward-and-clique-sum closure of an upper bound `P n G ≤ m` on finite simple
graphs over `Fin n`. -/
inductive BoundedAchievable (P : ∀ n : ℕ, SimpleGraph (Fin n) → ℕ) :
    ∀ n : ℕ, SimpleGraph (Fin n) → ℕ → Prop where
  | base {n : ℕ} {G : SimpleGraph (Fin n)} {m : ℕ} (h : P n G ≤ m) :
      BoundedAchievable P n G m
  | mono_le {n : ℕ} {G G' : SimpleGraph (Fin n)} {m : ℕ} (hle : G ≤ G')
      (h : BoundedAchievable P n G' m) : BoundedAchievable P n G m
  | cliqueSum {k n₁ n₂ n : ℕ} {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
      (g₁ : Copy (completeGraph (Fin k)) G₁) (g₂ : Copy (completeGraph (Fin k)) G₂)
      {G : SimpleGraph (Fin n)} {m : ℕ} (he : G ≃g _root_.SimpleGraph.cliqueSum g₁ g₂)
      (h₁ : BoundedAchievable P n₁ G₁ m) (h₂ : BoundedAchievable P n₂ G₂ m) :
      BoundedAchievable P n G m

/-- Upward monotonicity of `PaperLib.SimpleGraph.BoundedAchievable` in the bound `m`. -/
theorem BoundedAchievable.mono_bound {P : ∀ n : ℕ, SimpleGraph (Fin n) → ℕ}
    {n m m' : ℕ} {G : SimpleGraph (Fin n)} (hm : m ≤ m')
    (h : BoundedAchievable P n G m) : BoundedAchievable P n G m' := by
  induction h with
  | base hP => exact .base (hP.trans hm)
  | mono_le hle _ ih => exact .mono_le hle (ih hm)
  | cliqueSum g₁ g₂ he _ _ ih₁ ih₂ => exact .cliqueSum g₁ g₂ he (ih₁ hm) (ih₂ hm)

private lemma walk_induce_first_exit {V₀ V : Type*} {G₀ : SimpleGraph V₀} {G : SimpleGraph V}
    (e : G₀ ↪g G) {S : Set V}
    (hbnd : ∀ ⦃c₁ c₂ : V⦄, c₁ ∈ Set.range e → c₂ ∉ Set.range e → G.Adj c₁ c₂ → c₁ ∈ S)
    {T : Set V} {x y : T} (p : (G.induce T).Walk x y)
    (u : V₀) (heu : e u = x.1) (hy : y.1 ∉ Set.range e) :
    ∃ (a : V₀) (hu : u ∈ e ⁻¹' T) (ha : a ∈ e ⁻¹' T),
      e a ∈ S ∧ (G₀.induce (e ⁻¹' T)).Reachable ⟨u, hu⟩ ⟨a, ha⟩ := by
  induction p generalizing u with
  | nil => exact (hy ⟨u, heu⟩).elim
  | @cons x z y hadj q ih =>
    have hu : u ∈ e ⁻¹' T := (heu.symm ▸ x.2 : e u ∈ T)
    by_cases hw : z.1 ∈ Set.range e
    · obtain ⟨w, hw_eq⟩ := hw
      obtain ⟨a, hwT, haT, haS, hreach⟩ := ih w hw_eq hy
      have hadj₀ : (G₀.induce (e ⁻¹' T)).Adj ⟨u, hu⟩ ⟨w, hwT⟩ :=
        e.map_adj_iff.mp (heu ▸ hw_eq ▸ hadj : G.Adj (e u) (e w))
      exact ⟨a, hu, haT, haS, (Adj.reachable hadj₀).trans hreach⟩
    · exact ⟨u, hu, hu, hbnd ⟨u, rfl⟩ hw (heu ▸ hadj : G.Adj (e u) z.1), Reachable.refl _⟩

private lemma walk_induce_stay_in_range {V₀ V : Type*} {G₀ : SimpleGraph V₀} {G : SimpleGraph V}
    (e : G₀ ↪g G) {T : Set V} {x y : T} (p : (G.induce T).Walk x y)
    (hT : ∀ z ∈ p.support, z.1 ∈ Set.range e) (u v : V₀) (heu : e u = x.1) (hev : e v = y.1) :
    ∃ (hu : u ∈ e ⁻¹' T) (hv : v ∈ e ⁻¹' T),
      (G₀.induce (e ⁻¹' T)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  induction p generalizing u with
  | @nil z =>
    obtain rfl := e.injective (heu.trans hev.symm)
    exact ⟨(heu.symm ▸ z.2 : e u ∈ T), (heu.symm ▸ z.2 : e u ∈ T), Reachable.refl _⟩
  | @cons x z y hadj q ih =>
    have hu : u ∈ e ⁻¹' T := (heu.symm ▸ x.2 : e u ∈ T)
    obtain ⟨w, hw_eq⟩ := hT z (List.mem_cons_of_mem _ q.start_mem_support)
    obtain ⟨hwT, hv, hreach⟩ :=
      ih (fun x' hx' ↦ hT x' (List.mem_cons_of_mem _ hx')) w hw_eq hev
    have hadj₀ : (G₀.induce (e ⁻¹' T)).Adj ⟨u, hu⟩ ⟨w, hwT⟩ :=
      e.map_adj_iff.mp (heu ▸ hw_eq ▸ hadj : G.Adj (e u) (e w))
    exact ⟨hu, hv, (Adj.reachable hadj₀).trans hreach⟩

/-- Restricting a minor model `B` of `H` in `G` along an induced embedding `e : G₀ ↪g G` whose
exit boundary lies in a clique `S` of `G` yields a minor model of `H` in `G₀` whenever every
branch `B w` meets `Set.range e`. -/
theorem IsMinorModel.preimage_of_clique_boundary {W V₀ V : Type*} {H : SimpleGraph W}
    {G₀ : SimpleGraph V₀} {G : SimpleGraph V} (e : G₀ ↪g G) {S : Set V} (hS_cl : G.IsClique S)
    (hbnd : ∀ ⦃c₁ c₂ : V⦄, c₁ ∈ Set.range e → c₂ ∉ Set.range e → G.Adj c₁ c₂ → c₁ ∈ S)
    {B : W → Set V} (hB : IsMinorModel H G B) (hmeet : ∀ w : W, (B w ∩ Set.range e).Nonempty) :
    IsMinorModel H G₀ (fun w ↦ e ⁻¹' B w) := by
  have hhit : ∀ (w : W) (c : V), c ∈ B w → c ∉ Set.range e →
      ∃ a : V₀, a ∈ e ⁻¹' B w ∧ e a ∈ S := fun w c hc hc_not ↦ by
    obtain ⟨_, hwB, u₀, rfl⟩ := hmeet w
    obtain ⟨pInd⟩ := (hB.connected w).preconnected ⟨e u₀, hwB⟩ ⟨c, hc⟩
    obtain ⟨a, _, ha, haS, _⟩ := walk_induce_first_exit e hbnd pInd u₀ rfl hc_not
    exact ⟨a, ha, haS⟩
  rw [isMinorModel_iff]
  refine ⟨fun w ↦ ?_, fun w ↦ ?_,
    fun w₁ w₂ hne ↦ Set.disjoint_iff.mpr fun _ ⟨h₁, h₂⟩ ↦ (hB.disjoint hne).le_bot ⟨h₁, h₂⟩, ?_⟩
  · obtain ⟨_, hwB, u, rfl⟩ := hmeet w
    exact ⟨u, hwB⟩
  · obtain ⟨_, hw₀, u₀, rfl⟩ := hmeet w
    refine { preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_, nonempty := ⟨⟨u₀, hw₀⟩⟩ }
    obtain ⟨p⟩ := (hB.connected w).preconnected ⟨e u, hu⟩ ⟨e v, hv⟩
    classical
    by_cases hall : ∀ z ∈ p.support, z.1 ∈ Set.range e
    · exact (walk_induce_stay_in_range e p hall u v rfl rfl).2.2
    · push Not at hall
      obtain ⟨z, hz_mem, hz_not⟩ := hall
      obtain ⟨a, _, ha, haS, hra⟩ :=
        walk_induce_first_exit e hbnd (p.takeUntil z hz_mem) u rfl hz_not
      obtain ⟨b, _, hb, hbS, hrb⟩ :=
        walk_induce_first_exit e hbnd (p.dropUntil z hz_mem).reverse v rfl hz_not
      have hab : (G₀.induce (e ⁻¹' B w)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ :=
        if heq : a = b then heq ▸ Reachable.refl _
        else Adj.reachable (G := G₀.induce (e ⁻¹' B w))
          (e.map_adj_iff.mp (hS_cl haS hbS (e.injective.ne heq)))
      exact hra.trans (hab.trans hrb.symm)
  · intro w₁ w₂ hadj
    obtain ⟨c₁, hc₁, c₂, hc₂, hc₁₂⟩ := hB.exists_adj hadj
    by_cases h₁ : c₁ ∈ Set.range e
    · obtain ⟨u, rfl⟩ := h₁
      by_cases h₂ : c₂ ∈ Set.range e
      · obtain ⟨v, rfl⟩ := h₂
        exact ⟨u, hc₁, v, hc₂, e.map_adj_iff.mp hc₁₂⟩
      · obtain ⟨b, hb, hbS⟩ := hhit w₂ c₂ hc₂ h₂
        exact ⟨u, hc₁, b, hb, e.map_adj_iff.mp (hS_cl (hbnd ⟨u, rfl⟩ h₂ hc₁₂) hbS
          fun h ↦ (hB.disjoint hadj.ne).le_bot ⟨hc₁, h ▸ hb⟩)⟩
    · obtain ⟨a, ha, haS⟩ := hhit w₁ c₁ hc₁ h₁
      by_cases h₂ : c₂ ∈ Set.range e
      · obtain ⟨v, rfl⟩ := h₂
        exact ⟨a, ha, v, hc₂, e.map_adj_iff.mp (hS_cl haS (hbnd ⟨v, rfl⟩ h₁ hc₁₂.symm)
          fun h ↦ (hB.disjoint hadj.ne).le_bot ⟨ha, h.symm ▸ hc₂⟩)⟩
      · obtain ⟨b, hb, hbS⟩ := hhit w₂ c₂ hc₂ h₂
        exact ⟨a, ha, b, hb, e.map_adj_iff.mp (hS_cl haS hbS
          fun h ↦ (hB.disjoint hadj.ne).le_bot ⟨ha, h ▸ hb⟩)⟩

/-- Every edge of `cliqueSum g₁ g₂` leaving the left summand has its inner endpoint in the
adhesion clique `hSumSep g₁ g₂`. -/
theorem cliqueSum_bnd_left {U V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (g₁ : Copy (completeGraph U) G₁) (g₂ : Copy (completeGraph U) G₂)
    ⦃c₁ c₂ : Quotient (amalgSetoid g₁ g₂)⦄
    (hc₁ : c₁ ∈ Set.range (cliqueSumInlEmbedding g₁ g₂))
    (hc₂ : c₂ ∉ Set.range (cliqueSumInlEmbedding g₁ g₂))
    (hadj : (_root_.SimpleGraph.cliqueSum g₁ g₂).Adj c₁ c₂) :
    c₁ ∈ hSumSep g₁ g₂ := by
  rcases hc₁ with ⟨x, rfl⟩
  rcases exists_amalgInl_or_amalgInr c₂ with ⟨x', rfl⟩ | ⟨y, rfl⟩
  · exact (hc₂ ⟨x', by simp⟩).elim
  · rw [cliqueSumInlEmbedding_apply] at hadj ⊢
    exact amalgInl_mem_hSumSep_iff.mpr (by_contra fun hx ↦ not_hSum_adj_of_notMem_range hx
      (fun ⟨u, hu⟩ ↦ hc₂ ⟨g₁ u, by simp [← hu, amalgInl_apply_f₁_eq_amalgInr]⟩) hadj)

/-- Every edge of `cliqueSum g₁ g₂` leaving the right summand has its inner endpoint in the
adhesion clique `hSumSep g₁ g₂`. -/
theorem cliqueSum_bnd_right {U V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (g₁ : Copy (completeGraph U) G₁) (g₂ : Copy (completeGraph U) G₂)
    ⦃c₁ c₂ : Quotient (amalgSetoid g₁ g₂)⦄
    (hc₁ : c₁ ∈ Set.range (cliqueSumInrEmbedding g₁ g₂))
    (hc₂ : c₂ ∉ Set.range (cliqueSumInrEmbedding g₁ g₂))
    (hadj : (_root_.SimpleGraph.cliqueSum g₁ g₂).Adj c₁ c₂) :
    c₁ ∈ hSumSep g₁ g₂ := by
  rcases hc₁ with ⟨y, rfl⟩
  rcases exists_amalgInl_or_amalgInr c₂ with ⟨x, rfl⟩ | ⟨y', rfl⟩
  · rw [cliqueSumInrEmbedding_apply] at hadj ⊢
    exact amalgInr_mem_hSumSep_iff.mpr (by_contra fun hy ↦ not_hSum_adj_of_notMem_range
      (fun ⟨u, hu⟩ ↦ hc₂ ⟨g₂ u, by simp [← hu, ← amalgInl_apply_f₁_eq_amalgInr]⟩) hy hadj.symm)
  · exact (hc₂ ⟨y', by simp⟩).elim

/-- Any branch `B w` of a minor model in `cliqueSum g₁ g₂` that intersects both summands also
intersects the adhesion clique `hSumSep g₁ g₂`. -/
theorem cliqueSum_branch_inter_sep_nonempty {U V₁ V₂ W : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {M : SimpleGraph W}
    (g₁ : Copy (completeGraph U) G₁) (g₂ : Copy (completeGraph U) G₂)
    {B : W → Set (Quotient (amalgSetoid g₁ g₂))}
    (hB : IsMinorModel M (_root_.SimpleGraph.cliqueSum g₁ g₂) B) {w : W}
    (hL : (B w ∩ Set.range (cliqueSumInlEmbedding g₁ g₂)).Nonempty)
    (hR : (B w ∩ Set.range (cliqueSumInrEmbedding g₁ g₂)).Nonempty) :
    (B w ∩ hSumSep g₁ g₂).Nonempty := by
  obtain ⟨_, hc₁B, x, rfl⟩ := hL
  obtain ⟨c₂, hc₂B, y, hy⟩ := hR
  by_cases hc₂L : c₂ ∈ Set.range (cliqueSumInlEmbedding g₁ g₂)
  · obtain ⟨x', hx'⟩ := hc₂L
    exact ⟨c₂, hc₂B, hSumSep_eq_range_inter_range g₁ g₂ ▸
      ⟨⟨x', by simpa using hx'⟩, ⟨y, by simpa using hy⟩⟩⟩
  · obtain ⟨p⟩ := (hB.connected w).preconnected ⟨cliqueSumInlEmbedding g₁ g₂ x, hc₁B⟩ ⟨c₂, hc₂B⟩
    obtain ⟨a, _, haB, haS, _⟩ :=
      walk_induce_first_exit (cliqueSumInlEmbedding g₁ g₂) (cliqueSum_bnd_left g₁ g₂) p x rfl hc₂L
    exact ⟨cliqueSumInlEmbedding g₁ g₂ a, haB, haS⟩

private def completeOnSet {V : Type*} (S : Set V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ u ∈ S ∧ v ∈ S
  symm := ⟨fun _ _ ⟨hne, hu, hv⟩ ↦ ⟨hne.symm, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma isMinorModel_sup_completeOnSet {U V₁ V₂ W : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {M : SimpleGraph W}
    (g₁ : Copy (completeGraph U) G₁) (g₂ : Copy (completeGraph U) G₂)
    {B : W → Set (Quotient (amalgSetoid g₁ g₂))}
    (hB : IsMinorModel M (_root_.SimpleGraph.cliqueSum g₁ g₂) B) :
    let WS : Set W := {w | (B w ∩ Set.range (cliqueSumInlEmbedding g₁ g₂)).Nonempty ∧
      (B w ∩ Set.range (cliqueSumInrEmbedding g₁ g₂)).Nonempty}
    IsMinorModel (M ⊔ completeOnSet WS) (_root_.SimpleGraph.cliqueSum g₁ g₂) B := by
  intro WS
  rw [isMinorModel_iff]
  refine ⟨hB.nonempty, hB.connected, fun _ _ hne ↦ hB.disjoint hne, fun u v hadj ↦ ?_⟩
  rcases hadj with hadjM | ⟨hne, hu, hv⟩
  · exact hB.exists_adj hadjM
  · obtain ⟨x, hxB, hxS⟩ := cliqueSum_branch_inter_sep_nonempty g₁ g₂ hB hu.1 hu.2
    obtain ⟨y, hyB, hyS⟩ := cliqueSum_branch_inter_sep_nonempty g₁ g₂ hB hv.1 hv.2
    exact ⟨x, hxB, y, hyB, isClique_hSumSep_cliqueSum g₁ g₂ hxS hyS
      fun h ↦ (hB.disjoint hne).le_bot ⟨hxB, h ▸ hyB⟩⟩

private lemma isMinorModel_induce_left {W V : Type*} {M : SimpleGraph W} {K : SimpleGraph V}
    {B : W → Set V} (hB : IsMinorModel M K B) (S : Set W) :
    IsMinorModel (M.induce S) K (fun w : S ↦ B w.1) := by
  rw [isMinorModel_iff]
  exact ⟨fun w ↦ hB.nonempty w.1, fun w ↦ hB.connected w.1,
    fun w₁ w₂ hne ↦ hB.disjoint (Subtype.coe_ne_coe.mpr hne),
    fun _ _ hadj ↦ hB.exists_adj hadj⟩

/-- Every edge `M.Adj u v` of a minor `M` in `cliqueSum g₁ g₂` has both branches `B u, B v`
meeting the left summand or both meeting the right summand. -/
theorem cliqueSum_minor_edge_sides {U V₁ V₂ W : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {M : SimpleGraph W}
    (g₁ : Copy (completeGraph U) G₁) (g₂ : Copy (completeGraph U) G₂)
    {B : W → Set (Quotient (amalgSetoid g₁ g₂))}
    (hB : IsMinorModel M (_root_.SimpleGraph.cliqueSum g₁ g₂) B) {u v : W} (hadj : M.Adj u v) :
    ((B u ∩ Set.range (cliqueSumInlEmbedding g₁ g₂)).Nonempty ∧
      (B v ∩ Set.range (cliqueSumInlEmbedding g₁ g₂)).Nonempty) ∨
    ((B u ∩ Set.range (cliqueSumInrEmbedding g₁ g₂)).Nonempty ∧
      (B v ∩ Set.range (cliqueSumInrEmbedding g₁ g₂)).Nonempty) := by
  let L := Set.range (cliqueSumInlEmbedding g₁ g₂)
  let R := Set.range (cliqueSumInrEmbedding g₁ g₂)
  have hcover : ∀ q : Quotient (amalgSetoid g₁ g₂), q ∈ L ∨ q ∈ R := fun q ↦ by
    rcases exists_amalgInl_or_amalgInr q with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inl ⟨x, cliqueSumInlEmbedding_apply g₁ g₂ x⟩
    · exact Or.inr ⟨y, cliqueSumInrEmbedding_apply g₁ g₂ y⟩
  by_contra hnot
  rcases not_or.mp hnot with ⟨hnotL, hnotR⟩
  obtain ⟨c₁, hc₁B, c₂, hc₂B, hc₁₂⟩ := hB.exists_adj hadj
  rcases hcover c₁ with hc₁L | hc₁R
  · by_cases hc₂L : c₂ ∈ L
    · exact hnotL ⟨⟨c₁, hc₁B, hc₁L⟩, ⟨c₂, hc₂B, hc₂L⟩⟩
    · have hc₁S := hSumSep_eq_range_inter_range g₁ g₂ ▸ cliqueSum_bnd_left g₁ g₂ hc₁L hc₂L hc₁₂
      obtain ⟨y₁, hy₁⟩ := hc₁S.2
      exact hnotR ⟨⟨c₁, hc₁B, y₁, (cliqueSumInrEmbedding_apply g₁ g₂ y₁).trans hy₁⟩,
        ⟨c₂, hc₂B, (hcover c₂).resolve_left hc₂L⟩⟩
  · by_cases hc₂R : c₂ ∈ R
    · exact hnotR ⟨⟨c₁, hc₁B, hc₁R⟩, ⟨c₂, hc₂B, hc₂R⟩⟩
    · have hc₁S := hSumSep_eq_range_inter_range g₁ g₂ ▸ cliqueSum_bnd_right g₁ g₂ hc₁R hc₂R hc₁₂
      obtain ⟨x₁, hx₁⟩ := hc₁S.1
      exact hnotL ⟨⟨c₁, hc₁B, x₁, (cliqueSumInlEmbedding_apply g₁ g₂ x₁).trans hx₁⟩,
        ⟨c₂, hc₂B, (hcover c₂).resolve_right hc₂R⟩⟩

private def coverCopySide {n m : ℕ} {G : SimpleGraph (Fin n)} {U S : Set (Fin n)}
    (hsub : S ⊆ U) (hcl : G.IsClique S) (eU : U ≃ Fin m) (eS : S ≃ Fin (Nat.card S)) :
    Copy (completeGraph (Fin (Nat.card S))) ((G.induce U).map eU) where
  toHom :=
    { toFun := fun i ↦ eU ⟨(eS.symm i).1, hsub (eS.symm i).2⟩
      map_rel' := fun {_ _} hij ↦
        (Iso.map eU (G.induce U)).map_adj_iff.mpr (hcl (eS.symm _).2 (eS.symm _).2
          (Subtype.coe_ne_coe.mpr (eS.symm.injective.ne hij))) }
  injective' _ _ hij :=
    eS.symm.injective (Subtype.ext (congrArg (Subtype.val : U → Fin n) (eU.injective hij)))

private noncomputable def isoCliqueSumOfCover {n n₁ n₂ : ℕ} {G : SimpleGraph (Fin n)}
    {U₁ U₂ : Set (Fin n)} (hcov : U₁ ∪ U₂ = Set.univ) (hcl : G.IsClique (U₁ ∩ U₂))
    (hedges : ∀ ⦃u v : Fin n⦄, G.Adj u v → (u ∈ U₁ ∧ v ∈ U₁) ∨ (u ∈ U₂ ∧ v ∈ U₂))
    (e₁ : U₁ ≃ Fin n₁) (e₂ : U₂ ≃ Fin n₂)
    (eS : ↥(U₁ ∩ U₂) ≃ Fin (Nat.card ↥(U₁ ∩ U₂))) :
    _root_.SimpleGraph.cliqueSum (coverCopySide Set.inter_subset_left hcl e₁ eS)
      (coverCopySide Set.inter_subset_right hcl e₂ eS) ≃g G := by
  let g₁ := coverCopySide Set.inter_subset_left hcl e₁ eS
  let g₂ := coverCopySide Set.inter_subset_right hcl e₂ eS
  have he₁_adj {a b : U₁} : ((G.induce U₁).map e₁).Adj (e₁ a) (e₁ b) ↔ G.Adj a.1 b.1 :=
    (Iso.map e₁ (G.induce U₁)).map_adj_iff
  have he₂_adj {a b : U₂} : ((G.induce U₂).map e₂).Adj (e₂ a) (e₂ b) ↔ G.Adj a.1 b.1 :=
    (Iso.map e₂ (G.induce U₂)).map_adj_iff
  let z₁ : (G.induce U₁).map e₁ →g G :=
    { toFun := fun x ↦ (e₁.symm x).1
      map_rel' := fun {x₁ x₂} hx ↦
        he₁_adj.mp (by rwa [e₁.apply_symm_apply, e₁.apply_symm_apply]) }
  let z₂ : (G.induce U₂).map e₂ →g G :=
    { toFun := fun y ↦ (e₂.symm y).1
      map_rel' := fun {y₁ y₂} hy ↦
        he₂_adj.mp (by rwa [e₂.apply_symm_apply, e₂.apply_symm_apply]) }
  have hcomm : z₁.comp g₁.toHom = z₂.comp g₂.toHom :=
    DFunLike.ext _ _ fun i ↦ by
      change (e₁.symm (e₁ ⟨(eS.symm i).1, (eS.symm i).2.1⟩)).1 =
        (e₂.symm (e₂ ⟨(eS.symm i).1, (eS.symm i).2.2⟩)).1
      rw [e₁.symm_apply_apply, e₂.symm_apply_apply]
  let fwd := hSumDesc g₁ g₂ z₁ z₂ hcomm
  have hfwdL (x) : fwd (amalgInl g₁ g₂ x) = (e₁.symm x).1 :=
    hSumDesc_apply_amalgInl g₁ g₂ z₁ z₂ hcomm x
  have hfwdR (y) : fwd (amalgInr g₁ g₂ y) = (e₂.symm y).1 :=
    hSumDesc_apply_amalgInr g₁ g₂ z₁ z₂ hcomm y
  have hcross {x : Fin n₁} {y : Fin n₂} (hq : (e₁.symm x).1 = (e₂.symm y).1) :
      amalgInl g₁ g₂ x = amalgInr g₁ g₂ y := by
    let s : ↥(U₁ ∩ U₂) := ⟨(e₁.symm x).1, (e₁.symm x).2, hq ▸ (e₂.symm y).2⟩
    have hy_eq : (⟨s.1, s.2.2⟩ : U₂) = e₂.symm y := Subtype.ext hq
    exact (amalgInl_eq_amalgInr_iff g₁.injective g₂.injective).mpr ⟨eS s,
      (congrArg (fun t : ↥(U₁ ∩ U₂) ↦ e₁ ⟨t.1, t.2.1⟩) (eS.symm_apply_apply s)).trans
        (e₁.apply_symm_apply x),
      (congrArg (fun t : ↥(U₁ ∩ U₂) ↦ e₂ ⟨t.1, t.2.2⟩) (eS.symm_apply_apply s)).trans
        (hy_eq.symm ▸ e₂.apply_symm_apply y)⟩
  have hbij : Function.Bijective fwd := by
    refine ⟨fun q₁ q₂ hq ↦ ?_, fun v ↦ ?_⟩
    · rcases exists_amalgInl_or_amalgInr q₁ with ⟨x₁, rfl⟩ | ⟨y₁, rfl⟩
      · rcases exists_amalgInl_or_amalgInr q₂ with ⟨x₂, rfl⟩ | ⟨y₂, rfl⟩
        · exact congrArg (amalgInl g₁ g₂)
            (e₁.symm.injective (Subtype.ext (by rwa [hfwdL, hfwdL] at hq)))
        · exact hcross (by rwa [hfwdL, hfwdR] at hq)
      · rcases exists_amalgInl_or_amalgInr q₂ with ⟨x₂, rfl⟩ | ⟨y₂, rfl⟩
        · exact (hcross (by rwa [hfwdR, hfwdL, eq_comm] at hq)).symm
        · exact congrArg (amalgInr g₁ g₂)
            (e₂.symm.injective (Subtype.ext (by rwa [hfwdR, hfwdR] at hq)))
    · rcases (hcov.symm ▸ Set.mem_univ v : v ∈ U₁ ∪ U₂) with hv₁ | hv₂
      · exact ⟨amalgInl g₁ g₂ (e₁ ⟨v, hv₁⟩), by rw [hfwdL, e₁.symm_apply_apply]⟩
      · exact ⟨amalgInr g₁ g₂ (e₂ ⟨v, hv₂⟩), by rw [hfwdR, e₂.symm_apply_apply]⟩
  exact
    { toEquiv := Equiv.ofBijective fwd hbij
      map_rel_iff' := fun {q₁ q₂} ↦ ⟨fun hadj ↦ by
        change G.Adj (fwd q₁) (fwd q₂) at hadj
        rcases hedges hadj with ⟨hu₁, hv₁⟩ | ⟨hu₂, hv₂⟩
        · rw [hbij.1 (by rw [hfwdL, e₁.symm_apply_apply] :
              fwd q₁ = fwd (amalgInl g₁ g₂ (e₁ ⟨fwd q₁, hu₁⟩))),
            hbij.1 (by rw [hfwdL, e₁.symm_apply_apply] :
              fwd q₂ = fwd (amalgInl g₁ g₂ (e₁ ⟨fwd q₂, hv₁⟩))),
            ← cliqueSumInlEmbedding_apply, ← cliqueSumInlEmbedding_apply]
          exact (cliqueSumInlEmbedding g₁ g₂).map_adj_iff.mpr (he₁_adj.mpr hadj)
        · rw [hbij.1 (by rw [hfwdR, e₂.symm_apply_apply] :
              fwd q₁ = fwd (amalgInr g₁ g₂ (e₂ ⟨fwd q₁, hu₂⟩))),
            hbij.1 (by rw [hfwdR, e₂.symm_apply_apply] :
              fwd q₂ = fwd (amalgInr g₁ g₂ (e₂ ⟨fwd q₂, hv₂⟩))),
            ← cliqueSumInrEmbedding_apply, ← cliqueSumInrEmbedding_apply]
          exact (cliqueSumInrEmbedding g₁ g₂).map_adj_iff.mpr (he₂_adj.mpr hadj), fwd.map_adj⟩ }

/-- If `G` is covered by `U₁` and `U₂` intersecting in a clique `U₁ ∩ U₂` with no cross-edges,
then `BoundedAchievable` transfers from the induced subgraphs on `U₁` and `U₂` to `G`. -/
theorem BoundedAchievable.of_clique_cover {P : ∀ n : ℕ, SimpleGraph (Fin n) → ℕ}
    {n n₁ n₂ m : ℕ} {G : SimpleGraph (Fin n)} {U₁ U₂ : Set (Fin n)}
    (hcov : U₁ ∪ U₂ = Set.univ) (hcl : G.IsClique (U₁ ∩ U₂))
    (hedges : ∀ ⦃u v : Fin n⦄, G.Adj u v → (u ∈ U₁ ∧ v ∈ U₁) ∨ (u ∈ U₂ ∧ v ∈ U₂))
    (e₁ : U₁ ≃ Fin n₁) (e₂ : U₂ ≃ Fin n₂)
    (h₁ : BoundedAchievable P n₁ ((G.induce U₁).map e₁) m)
    (h₂ : BoundedAchievable P n₂ ((G.induce U₂).map e₂) m) :
    BoundedAchievable P n G m :=
  let eS : ↥(U₁ ∩ U₂) ≃ Fin (Nat.card ↥(U₁ ∩ U₂)) := Finite.equivFin ↥(U₁ ∩ U₂)
  .cliqueSum _ _ (isoCliqueSumOfCover hcov hcl hedges e₁ e₂ eS).symm h₁ h₂

/-- Minor isotonicity of `PaperLib.SimpleGraph.BoundedAchievable` whenever the seed invariant `P`
is minor-monotone. -/
theorem BoundedAchievable.of_isMinor {P : ∀ n : ℕ, SimpleGraph (Fin n) → ℕ}
    (hP_mono : ∀ {a b : ℕ} {H : SimpleGraph (Fin a)} {G : SimpleGraph (Fin b)},
      IsMinor H G → P a H ≤ P b G)
    {l n m : ℕ} {H : SimpleGraph (Fin l)} {G : SimpleGraph (Fin n)}
    (hmin : IsMinor H G) (hG : BoundedAchievable P n G m) :
    BoundedAchievable P l H m := by
  induction hG generalizing l H with
  | base hPm => exact .base ((hP_mono hmin).trans hPm)
  | mono_le hle _ ih => exact ih (hmin.trans (IsMinor.of_le hle))
  | @cliqueSum k n₁ n₂ n₀ G₁ G₂ g₁ g₂ G₀ m₀ he _ _ ih₁ ih₂ =>
    obtain ⟨B, hB⟩ := (isMinor_iff _ _).mp ((he.isMinor_congr_right).mp hmin)
    let L := Set.range (cliqueSumInlEmbedding g₁ g₂)
    let R := Set.range (cliqueSumInrEmbedding g₁ g₂)
    let W₁ : Set (Fin l) := {w | (B w ∩ L).Nonempty}
    let W₂ : Set (Fin l) := {w | (B w ∩ R).Nonempty}
    let Hplus : SimpleGraph (Fin l) := H ⊔ completeOnSet (W₁ ∩ W₂)
    have hBplus : IsMinorModel Hplus (_root_.SimpleGraph.cliqueSum g₁ g₂) B :=
      isMinorModel_sup_completeOnSet g₁ g₂ hB
    have hcov : W₁ ∪ W₂ = Set.univ := Set.eq_univ_of_forall fun w ↦ by
      obtain ⟨c, hc⟩ := hB.nonempty w
      rcases exists_amalgInl_or_amalgInr c with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact Or.inl ⟨amalgInl g₁ g₂ x, hc, x, cliqueSumInlEmbedding_apply g₁ g₂ x⟩
      · exact Or.inr ⟨amalgInr g₁ g₂ y, hc, y, cliqueSumInrEmbedding_apply g₁ g₂ y⟩
    have hcl : Hplus.IsClique (W₁ ∩ W₂) := fun _ hu _ hv hne ↦ Or.inr ⟨hne, hu, hv⟩
    have hedges : ∀ ⦃u v : Fin l⦄, Hplus.Adj u v → (u ∈ W₁ ∧ v ∈ W₁) ∨ (u ∈ W₂ ∧ v ∈ W₂) :=
      fun _ _ hadj ↦ cliqueSum_minor_edge_sides g₁ g₂ hBplus hadj
    let e₁ : W₁ ≃ Fin (Nat.card W₁) := Finite.equivFin W₁
    let e₂ : W₂ ≃ Fin (Nat.card W₂) := Finite.equivFin W₂
    have hmin₁ : IsMinor ((Hplus.induce W₁).map e₁) G₁ :=
      ((Iso.map e₁ (Hplus.induce W₁)).isMinor_congr_left).mp ((isMinor_iff _ _).mpr ⟨_,
        IsMinorModel.preimage_of_clique_boundary
          (cliqueSumInlEmbedding g₁ g₂) (isClique_hSumSep_cliqueSum g₁ g₂)
          (cliqueSum_bnd_left g₁ g₂) (isMinorModel_induce_left hBplus W₁) fun w ↦ w.2⟩)
    have hmin₂ : IsMinor ((Hplus.induce W₂).map e₂) G₂ :=
      ((Iso.map e₂ (Hplus.induce W₂)).isMinor_congr_left).mp ((isMinor_iff _ _).mpr ⟨_,
        IsMinorModel.preimage_of_clique_boundary
          (cliqueSumInrEmbedding g₁ g₂) (isClique_hSumSep_cliqueSum g₁ g₂)
          (cliqueSum_bnd_right g₁ g₂) (isMinorModel_induce_left hBplus W₂) fun w ↦ w.2⟩)
    exact .mono_le le_sup_left
      (BoundedAchievable.of_clique_cover hcov hcl hedges e₁ e₂ (ih₁ hmin₁) (ih₂ hmin₂))

end MinorClosure

/-! ### 2. Bounded-adhesion clique-tree models and unbreakable bag localization -/

section CliqueTreeAndUnbreakable

private def isoCompleteGraphFinSuccJoin (n : ℕ) :
    completeGraph (Fin (n + 1)) ≃g (completeGraph (Fin n)).join (completeGraph (Fin 1)) where
  toEquiv := finSumFinEquiv.symm
  map_rel_iff' {a b} :=
    ⟨fun h hab ↦ h.ne (congrArg finSumFinEquiv.symm hab), fun h ↦ by
      cases ha : finSumFinEquiv.symm a with
      | inl u =>
        cases hb : finSumFinEquiv.symm b with
        | inl v =>
          exact join_adj_inl.mpr fun huv ↦
            h (finSumFinEquiv.symm.injective (by rw [ha, hb, huv]))
        | inr w => exact join_adj_inl_inr u w
      | inr w =>
        cases hb : finSumFinEquiv.symm b with
        | inl u => exact join_adj_inr_inl w u
        | inr z =>
          exact (h (finSumFinEquiv.symm.injective
            (by rw [ha, hb, Subsingleton.elim w z]))).elim⟩

private def HasBoundedCliqueTree (P : ∀ n : ℕ, SimpleGraph (Fin n) → ℕ)
    (k n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (K : SimpleGraph (Fin n)) (r : ℕ) (T : SimpleGraph (Fin r)) (X : Fin r → Set (Fin n)),
    G ≤ K ∧ K.IsTreeDecomposition T X ∧
    (∀ ⦃i j : Fin r⦄, T.Adj i j → (X i ∩ X j).ncard ≤ k - 1 ∧ K.IsClique (X i ∩ X j)) ∧
    (∀ i : Fin r, (X i).ncard ≤ k ∨
      ((∀ S' ⊆ X i, K.IsClique S' → S'.ncard ≤ k - 1) ∧
        ∃ (m : ℕ) (B : SimpleGraph (Fin m)), P m B ≤ k ∧ IsMinor (K.induce (X i)) B))

private lemma isTreeDecomposition_image {V W I : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {T : SimpleGraph I} {X : I → Set V}
    (hTD : G.IsTreeDecomposition T X) :
    H.IsTreeDecomposition T (fun i ↦ e '' X i) := by
  rw [isTreeDecomposition_iff]
  refine ⟨hTD.isTree, Set.eq_univ_of_forall fun w ↦ Set.mem_iUnion.mpr ?_, fun u v hadj ↦ ?_,
    fun w ↦ ?_⟩
  · obtain ⟨i, hi⟩ := hTD.exists_mem_of_vertex (e.symm w)
    exact ⟨i, e.symm w, hi, e.apply_symm_apply w⟩
  · obtain ⟨i, hu, hv⟩ := hTD.exists_bag_of_adj (e.symm.map_adj_iff.mpr hadj)
    exact ⟨i, ⟨e.symm u, hu, e.apply_symm_apply u⟩, ⟨e.symm v, hv, e.apply_symm_apply v⟩⟩
  · have hset : {i : I | w ∈ e '' X i} = {i : I | e.symm w ∈ X i} := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun ⟨x, hx, hxw⟩ ↦ hxw ▸ (e.symm_apply_apply x).symm ▸ hx,
        fun h ↦ ⟨e.symm w, h, e.apply_symm_apply w⟩⟩
    change (T.induce {i : I | w ∈ e '' X i}).Preconnected
    exact hset ▸ hTD.preconnected_fiber (e.symm w)

private lemma bag_prop_transfer {P : ∀ n : ℕ, SimpleGraph (Fin n) → ℕ}
    {k n₁ n : ℕ} {K₁ : SimpleGraph (Fin n₁)} {K : SimpleGraph (Fin n)}
    (emb : K₁ ↪g K) {B₁ : Set (Fin n₁)}
    (hbag : B₁.ncard ≤ k ∨
      ((∀ S' ⊆ B₁, K₁.IsClique S' → S'.ncard ≤ k - 1) ∧
        ∃ (m : ℕ) (B : SimpleGraph (Fin m)), P m B ≤ k ∧ IsMinor (K₁.induce B₁) B)) :
    (emb '' B₁).ncard ≤ k ∨
      ((∀ S' ⊆ emb '' B₁, K.IsClique S' → S'.ncard ≤ k - 1) ∧
        ∃ (m : ℕ) (B : SimpleGraph (Fin m)), P m B ≤ k ∧ IsMinor (K.induce (emb '' B₁)) B) := by
  rcases hbag with hlek | ⟨hclk, m, B, hPB, hmin⟩
  · exact Or.inl ((Set.ncard_image_of_injective B₁ emb.injective).trans_le hlek)
  · refine Or.inr ⟨fun S' hS'sub hS'cl ↦ ?_, m, B, hPB, ?_⟩
    · have himg : emb '' (emb ⁻¹' S') = S' :=
        Set.image_preimage_eq_iff.mpr (hS'sub.trans (Set.image_subset_range _ _))
      have hpre_sub : emb ⁻¹' S' ⊆ B₁ := fun x hx ↦ by
        obtain ⟨x', hx', hxx'⟩ := hS'sub hx
        exact emb.injective hxx' ▸ hx'
      have hpre_cl : K₁.IsClique (emb ⁻¹' S') := fun x hx y hy hne ↦
        emb.map_adj_iff.mp (hS'cl hx hy (emb.injective.ne hne))
      rw [← himg, Set.ncard_image_of_injective _ emb.injective]
      exact hclk (emb ⁻¹' S') hpre_sub hpre_cl
    · let f : K.induce (emb '' B₁) →g K₁.induce B₁ :=
        { toFun := fun z ↦ ⟨z.2.choose, z.2.choose_spec.1⟩
          map_rel' := fun {z₁ z₂} hadj ↦ by
            have hadjK : K.Adj z₁.1 z₂.1 := hadj
            rw [← z₁.2.choose_spec.2, ← z₂.2.choose_spec.2] at hadjK
            exact emb.map_adj_iff.mp hadjK }
      have hfinj : Function.Injective f := fun z₁ z₂ hz ↦
        Subtype.ext ((z₁.2.choose_spec.2).symm.trans
          ((congrArg emb (congrArg Subtype.val hz)).trans z₂.2.choose_spec.2))
      exact (IsMinor.of_injective_of_adj hfinj fun _ _ h ↦ f.map_adj h).trans hmin

private lemma adh_image_transfer {V₁ V : Type*} {K₁ : SimpleGraph V₁} {K : SimpleGraph V}
    (emb : K₁ ↪g K) {d : ℕ} {A B : Set V₁} (hcard : (A ∩ B).ncard ≤ d) (hcl : K₁.IsClique (A ∩ B)) :
    (emb '' A ∩ emb '' B).ncard ≤ d ∧ K.IsClique (emb '' A ∩ emb '' B) := by
  rw [← Set.image_inter emb.injective]
  refine ⟨(Set.ncard_image_of_injective _ emb.injective).trans_le hcard, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  exact emb.map_adj_iff.mpr (hcl hx hy fun hxy ↦ hne (congrArg emb hxy))

private def copyPoint {V : Type*} (G : SimpleGraph V) (v : V) :
    Copy (completeGraph (Fin 1)) G where
  toHom := { toFun := fun _ ↦ v, map_rel' := fun {a b} h ↦ (h (Subsingleton.elim a b)).elim }
  injective' a b _ := Subsingleton.elim a b

private lemma reachable_induce_of_surj_eq_or_adj {I Q : Type*} {T : SimpleGraph I}
    {T' : SimpleGraph Q} (π : I → Q)
    (hstep : ∀ ⦃a b : I⦄, T.Adj a b → π a = π b ∨ T'.Adj (π a) (π b))
    {F : Set Q} {s₁ s₂ : π ⁻¹' F}
    (p : (T.induce (π ⁻¹' F)).Walk s₁ s₂) :
    (T'.induce F).Reachable ⟨π s₁.1, s₁.2⟩ ⟨π s₂.1, s₂.2⟩ := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons a b c hadj rest ih =>
    rcases hstep hadj with heq | hadj'
    · exact (Subtype.ext heq : (⟨π a.1, a.2⟩ : F) = ⟨π b.1, b.2⟩) ▸ ih
    · have hadjF : (T'.induce F).Adj ⟨π a.1, a.2⟩ ⟨π b.1, b.2⟩ := hadj'
      exact hadjF.reachable.trans ih

private lemma hasBoundedCliqueTree_of_cliqueSum {P : ∀ n : ℕ, SimpleGraph (Fin n) → ℕ}
    {k s n₁ n₂ n : ℕ} {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    (g₁ : Copy (completeGraph (Fin s)) G₁) (g₂ : Copy (completeGraph (Fin s)) G₂)
    {G : SimpleGraph (Fin n)} (he : G ≃g _root_.SimpleGraph.cliqueSum g₁ g₂)
    (h₁ : HasBoundedCliqueTree P k n₁ G₁) (h₂ : HasBoundedCliqueTree P k n₂ G₂) :
    HasBoundedCliqueTree P k n G := by
  obtain ⟨K₁, r₁, T₁, X₁, hGK₁, hTD₁, hadh₁, hbag₁⟩ := h₁
  obtain ⟨K₂, r₂, T₂, X₂, hGK₂, hTD₂, hadh₂, hbag₂⟩ := h₂
  let gK₁ : Copy (completeGraph (Fin s)) K₁ := (Copy.ofLE G₁ K₁ hGK₁).comp g₁
  let gK₂ : Copy (completeGraph (Fin s)) K₂ := (Copy.ofLE G₂ K₂ hGK₂).comp g₂
  let K : SimpleGraph (Fin n) := (_root_.SimpleGraph.cliqueSum gK₁ gK₂).comap he.toEquiv
  let heK : _root_.SimpleGraph.cliqueSum gK₁ gK₂ ≃g K :=
    ({ toEquiv := he.toEquiv, map_rel_iff' := Iff.rfl } :
      K ≃g _root_.SimpleGraph.cliqueSum gK₁ gK₂).symm
  have hGK : G ≤ K := fun u v hadj ↦ by
    rcases hSum_adj_iff.mp (he.map_adj_iff.mpr hadj) with
      ⟨x₁, x₂, hx, hx₁, hx₂⟩ | ⟨y₁, y₂, hy, hy₁, hy₂⟩
    · exact hSum_adj_iff.mpr (Or.inl ⟨x₁, x₂, hGK₁ hx, hx₁, hx₂⟩)
    · exact hSum_adj_iff.mpr (Or.inr ⟨y₁, y₂, hGK₂ hy, hy₁, hy₂⟩)
  obtain ⟨i₁, hi₁⟩ := hTD₁.exists_subset_bag_of_isClique (Set.finite_range gK₁)
    (isClique_range_copy_top gK₁)
  obtain ⟨i₂, hi₂⟩ := hTD₂.exists_subset_bag_of_isClique (Set.finite_range gK₂)
    (isClique_range_copy_top gK₂)
  have hs_le_k : s ≤ k := by
    have hcard : (Set.range gK₁).ncard = s := by
      simpa using Set.ncard_range_of_injective gK₁.injective
    rcases hbag₁ i₁ with hlek | ⟨hclk, _⟩
    · exact (hcard ▸ Set.ncard_le_ncard hi₁ (Set.toFinite _)).trans hlek
    · exact (hcard ▸ hclk _ hi₁ (isClique_range_copy_top gK₁)).trans (Nat.sub_le k 1)
  let embL : K₁ ↪g K := heK.toEmbedding.comp (cliqueSumInlEmbedding gK₁ gK₂)
  let embR : K₂ ↪g K := heK.toEmbedding.comp (cliqueSumInrEmbedding gK₁ gK₂)
  let T_br := (T₁ ⊕g T₂) ⊔ edge (Sum.inl i₁) (Sum.inr i₂)
  let X_sum : Fin r₁ ⊕ Fin r₂ → Set (Quotient (amalgSetoid gK₁ gK₂)) :=
    Sum.elim (fun i ↦ amalgInl gK₁ gK₂ '' X₁ i) (fun j ↦ amalgInr gK₁ gK₂ '' X₂ j)
  let X_br : Fin r₁ ⊕ Fin r₂ → Set (Fin n) := fun q ↦ heK '' X_sum q
  have hTD_br : K.IsTreeDecomposition T_br X_br :=
    isTreeDecomposition_image heK (hTD₁.cliqueSum hTD₂ gK₁ gK₂ hi₁ hi₂)
  have hXbr_inl (i) : X_br (Sum.inl i) = embL '' X₁ i := by
    ext v
    simp [X_br, X_sum, embL]
  have hXbr_inr (j) : X_br (Sum.inr j) = embR '' X₂ j := by
    ext v
    simp [X_br, X_sum, embR]
  have hadhL {i i' : Fin r₁} (h : T₁.Adj i i') :
      (X_br (Sum.inl i) ∩ X_br (Sum.inl i')).ncard ≤ k - 1 ∧
        K.IsClique (X_br (Sum.inl i) ∩ X_br (Sum.inl i')) := by
    rw [hXbr_inl, hXbr_inl]
    exact adh_image_transfer embL (hadh₁ h).1 (hadh₁ h).2
  have hadhR {j j' : Fin r₂} (h : T₂.Adj j j') :
      (X_br (Sum.inr j) ∩ X_br (Sum.inr j')).ncard ≤ k - 1 ∧
        K.IsClique (X_br (Sum.inr j) ∩ X_br (Sum.inr j')) := by
    rw [hXbr_inr, hXbr_inr]
    exact adh_image_transfer embR (hadh₂ h).1 (hadh₂ h).2
  have hsep_inter : X_sum (Sum.inl i₁) ∩ X_sum (Sum.inr i₂) = hSumSep gK₁ gK₂ := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro q ⟨⟨x, _, rfl⟩, ⟨y, _, hy⟩⟩
      exact hSumSep_eq_range_inter_range gK₁ gK₂ ▸ ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    · intro q hq
      rw [hSumSep_def] at hq
      rcases hq with ⟨u, rfl⟩
      exact ⟨⟨gK₁ u, hi₁ ⟨u, rfl⟩, rfl⟩,
        ⟨gK₂ u, hi₂ ⟨u, rfl⟩, (amalgInl_apply_f₁_eq_amalgInr gK₁ gK₂ u).symm⟩⟩
  by_cases hs_le : s ≤ k - 1
  · let eT : Fin (r₁ + r₂) ≃ Fin r₁ ⊕ Fin r₂ := finSumFinEquiv.symm
    let T_out : SimpleGraph (Fin (r₁ + r₂)) := T_br.comap eT
    let heT : T_out ≃g T_br := { toEquiv := eT, map_rel_iff' := Iff.rfl }
    refine ⟨K, r₁ + r₂, T_out, X_br ∘ heT, hGK, hTD_br.comap_treeIso heT, ?_, ?_⟩
    · intro a b hadj
      dsimp only [Function.comp_apply]
      replace hadj : T_br.Adj (heT a) (heT b) := heT.map_adj_iff.mpr hadj
      rcases hadj with hsum | hbridge
      · rcases ha : heT a with i | j
        · rcases hb : heT b with i' | j'
          · rw [ha, hb] at hsum
            exact hadhL (sum_adj_inl.mp hsum)
          · rw [ha, hb] at hsum
            exact (not_adj_sum_inl_inr i j' hsum).elim
        · rcases hb : heT b with i' | j'
          · rw [ha, hb] at hsum
            exact (not_adj_sum_inl_inr i' j hsum.symm).elim
          · rw [ha, hb] at hsum
            exact hadhR (sum_adj_inr.mp hsum)
      · have hadh_bridge : (X_br (Sum.inl i₁) ∩ X_br (Sum.inr i₂)).ncard ≤ k - 1 ∧
            K.IsClique (X_br (Sum.inl i₁) ∩ X_br (Sum.inr i₂)) := by
          change (heK '' X_sum (Sum.inl i₁) ∩ heK '' X_sum (Sum.inr i₂)).ncard ≤ k - 1 ∧ _
          rw [← Set.image_inter heK.injective, hsep_inter]
          have hcard_sep : (heK '' hSumSep gK₁ gK₂).ncard ≤ k - 1 := by
            rw [Set.ncard_image_of_injective _ heK.injective, hSumSep_def]
            exact (Set.ncard_range_of_injective
              ((amalgInl_injective gK₁.injective gK₂.injective).comp gK₁.injective)).trans_le
              (by simpa using hs_le)
          refine ⟨hcard_sep, ?_⟩
          rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩ hne
          exact heK.map_adj_iff.mpr
            (isClique_hSumSep_cliqueSum gK₁ gK₂ hq₁ hq₂ fun hqq ↦ hne (congrArg heK hqq))
        rcases ((edge_adj _ _ _ _).mp hbridge).1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [ha, hb]
          exact hadh_bridge
        · rw [ha, hb, Set.inter_comm]
          exact hadh_bridge
    · intro a
      dsimp only [Function.comp_apply]
      rcases heT a with i | j
      · rw [hXbr_inl]
        exact bag_prop_transfer embL (hbag₁ i)
      · rw [hXbr_inr]
        exact bag_prop_transfer embR (hbag₂ j)
  · have hs_eq : s = k := by omega
    have hk1 : 1 ≤ k := by omega
    have hX₁_eq : X₁ i₁ = Set.range gK₁ := by
      have hc : (Set.range gK₁).ncard = k := by
        simpa [hs_eq] using Set.ncard_range_of_injective gK₁.injective
      rcases hbag₁ i₁ with hlek | ⟨hclk, _⟩
      · exact (Set.eq_of_subset_of_ncard_le hi₁ (by omega) (Set.toFinite _)).symm
      · have := hclk _ hi₁ (isClique_range_copy_top gK₁)
        omega
    have hX₂_eq : X₂ i₂ = Set.range gK₂ := by
      have hc : (Set.range gK₂).ncard = k := by
        simpa [hs_eq] using Set.ncard_range_of_injective gK₂.injective
      rcases hbag₂ i₂ with hlek | ⟨hclk, _⟩
      · exact (Set.eq_of_subset_of_ncard_le hi₂ (by omega) (Set.toFinite _)).symm
      · have := hclk _ hi₂ (isClique_range_copy_top gK₂)
        omega
    have hXbr_eq : X_br (Sum.inl i₁) = X_br (Sum.inr i₂) := by
      change heK '' (amalgInl gK₁ gK₂ '' X₁ i₁) = heK '' (amalgInr gK₁ gK₂ '' X₂ i₂)
      rw [hX₁_eq, hX₂_eq, ← hSumSep_eq_image_range_left, ← hSumSep_eq_image_range_right]
    let c₁ := copyPoint T₁ i₁
    let c₂ := copyPoint T₂ i₂
    let T_m := _root_.SimpleGraph.cliqueSum c₁ c₂
    let π : Fin r₁ ⊕ Fin r₂ → Quotient (amalgSetoid c₁ c₂) :=
      Sum.elim (amalgInl c₁ c₂) (amalgInr c₁ c₂)
    have hπ_surj : Function.Surjective π := surjective_sumElim_amalg c₁ c₂
    have hπ_step : ∀ ⦃s₁ s₂ : Fin r₁ ⊕ Fin r₂⦄,
        T_br.Adj s₁ s₂ → π s₁ = π s₂ ∨ T_m.Adj (π s₁) (π s₂) := by
      intro s₁ s₂ hadj
      rcases hadj with hsum | hbridge
      · rcases s₁ with i | j
        · rcases s₂ with i' | j'
          · right
            dsimp only [π, Sum.elim_inl]
            rw [← cliqueSumInlEmbedding_apply, ← cliqueSumInlEmbedding_apply]
            exact (cliqueSumInlEmbedding c₁ c₂).map_adj_iff.mpr (sum_adj_inl.mp hsum)
          · exact (not_adj_sum_inl_inr i j' hsum).elim
        · rcases s₂ with i' | j'
          · exact (not_adj_sum_inl_inr i' j hsum.symm).elim
          · right
            dsimp only [π, Sum.elim_inr]
            rw [← cliqueSumInrEmbedding_apply, ← cliqueSumInrEmbedding_apply]
            exact (cliqueSumInrEmbedding c₁ c₂).map_adj_iff.mpr (sum_adj_inr.mp hsum)
      · rcases ((edge_adj _ _ _ _).mp hbridge).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (amalgInl_apply_f₁_eq_amalgInr c₁ c₂ 0)
        · exact Or.inl (amalgInl_apply_f₁_eq_amalgInr c₁ c₂ 0).symm
    let X_m : Quotient (amalgSetoid c₁ c₂) → Set (Fin n) :=
      Quotient.lift X_br fun a b hab ↦ by
        rcases (amalgSetoid_rel_iff_of_injective c₁.injective c₂.injective).mp hab with
          rfl | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
        · rfl
        · exact hXbr_eq
        · exact hXbr_eq.symm
    have hXm_inl (i : Fin r₁) : X_m (amalgInl c₁ c₂ i) = X_br (Sum.inl i) := by
      rw [amalgInl_def]
      rfl
    have hXm_inr (j : Fin r₂) : X_m (amalgInr c₁ c₂ j) = X_br (Sum.inr j) := by
      rw [amalgInr_def]
      rfl
    have hXm_π : ∀ q : Fin r₁ ⊕ Fin r₂, X_m (π q) = X_br q := by
      rintro (i | j)
      · exact hXm_inl i
      · exact hXm_inr j
    have hTm_tree : T_m.IsTree := by
      refine ⟨?_, ?_⟩
      · obtain ⟨s₀⟩ := hTD_br.isTree.connected.nonempty
        refine { preconnected := fun q₁ q₂ ↦ ?_, nonempty := ⟨π s₀⟩ }
        obtain ⟨a, rfl⟩ := hπ_surj q₁
        obtain ⟨b, rfl⟩ := hπ_surj q₂
        obtain ⟨p⟩ := hTD_br.isTree.connected.preconnected a b
        have hp_univ : (T_br.induce (π ⁻¹' Set.univ)).Walk ⟨a, trivial⟩ ⟨b, trivial⟩ :=
          p.induce (π ⁻¹' Set.univ) fun _ _ ↦ trivial
        exact (reachable_induce_of_surj_eq_or_adj (F := Set.univ) π hπ_step hp_univ).map
          (Embedding.induce Set.univ).toHom
      · rw [← treewidth_le_one_iff_isAcyclic, treewidth_cliqueSum c₁ c₂]
        exact max_le (treewidth_le_one_iff_isAcyclic.mpr hTD₁.isTree.isAcyclic)
          (treewidth_le_one_iff_isAcyclic.mpr hTD₂.isTree.isAcyclic)
    have hTD_m : K.IsTreeDecomposition T_m X_m := by
      rw [isTreeDecomposition_iff]
      refine ⟨hTm_tree, Set.eq_univ_of_forall fun v ↦ Set.mem_iUnion.mpr ?_, fun u v hadj ↦ ?_,
        fun v ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ ↦ ?_⟩
      · obtain ⟨q, hq⟩ := hTD_br.exists_mem_of_vertex v
        exact ⟨π q, (hXm_π q).symm ▸ hq⟩
      · obtain ⟨q, hu, hv⟩ := hTD_br.exists_bag_of_adj hadj
        exact ⟨π q, (hXm_π q).symm ▸ hu, (hXm_π q).symm ▸ hv⟩
      · obtain ⟨s₁, rfl⟩ := hπ_surj q₁
        obtain ⟨s₂, rfl⟩ := hπ_surj q₂
        have hs₁ : v ∈ X_br s₁ := hXm_π s₁ ▸ hq₁
        have hs₂ : v ∈ X_br s₂ := hXm_π s₂ ▸ hq₂
        obtain ⟨p⟩ := hTD_br.preconnected_fiber v ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
        have hpre_eq : {q | v ∈ X_br q} ⊆ π ⁻¹' {q | v ∈ X_m q} :=
          fun q (hq : v ∈ X_br q) ↦ ((hXm_π q).symm ▸ hq : v ∈ X_m (π q))
        exact reachable_induce_of_surj_eq_or_adj π hπ_step
          (p.map (T_br.induceHomOfLE hpre_eq).toHom)
    let r := Nat.card (Quotient (amalgSetoid c₁ c₂))
    let eQ : Fin r ≃ Quotient (amalgSetoid c₁ c₂) :=
      (Finite.equivFin (Quotient (amalgSetoid c₁ c₂))).symm
    let T_out : SimpleGraph (Fin r) := T_m.comap eQ
    let heQ : T_out ≃g T_m := { toEquiv := eQ, map_rel_iff' := Iff.rfl }
    refine ⟨K, r, T_out, X_m ∘ heQ, hGK, hTD_m.comap_treeIso heQ, ?_, ?_⟩
    · intro a b hadj
      dsimp only [Function.comp_apply]
      replace hadj : T_m.Adj (heQ a) (heQ b) := heQ.map_adj_iff.mpr hadj
      rcases hSum_adj_iff.mp hadj with ⟨i, i', hi, ha, hb⟩ | ⟨j, j', hj, ha, hb⟩
      · rw [← ha, ← hb, hXm_inl, hXm_inl]
        exact hadhL hi
      · rw [← ha, ← hb, hXm_inr, hXm_inr]
        exact hadhR hj
    · intro a
      dsimp only [Function.comp_apply]
      rcases exists_amalgInl_or_amalgInr (heQ a) with ⟨i, hi⟩ | ⟨j, hj⟩
      · rw [← hi, hXm_inl, hXbr_inl]
        exact bag_prop_transfer embL (hbag₁ i)
      · rw [← hj, hXm_inr, hXbr_inr]
        exact bag_prop_transfer embR (hbag₂ j)

private lemma connected_singleton {V : Type*} (G : SimpleGraph V) (x : V) :
    (G.induce ({x} : Set V)).Connected :=
  { preconnected := fun a b ↦ Subsingleton.elim a b ▸ Reachable.refl a
    nonempty := ⟨⟨x, rfl⟩⟩ }

private lemma walk_induce_lift_reachable_comp {V : Type*} {G : SimpleGraph V} {S : Set V}
    (v₀ : S) {x y : S} (p : (G.induce S).Walk x y)
    (hx : (G.induce S).Reachable v₀ x) :
    let C : Set V := {u : V | ∃ hu : u ∈ S, (G.induce S).Reachable v₀ ⟨u, hu⟩}
    (G.induce C).Reachable ⟨x.1, x.2, hx⟩ ⟨y.1, y.2, hx.trans ⟨p⟩⟩ := by
  intro C
  induction p with
  | nil => exact Reachable.refl _
  | @cons a b c hadj rest ih =>
    have hb : (G.induce S).Reachable v₀ b := hx.trans (Adj.reachable hadj)
    have hadjC : (G.induce C).Adj ⟨a.1, a.2, hx⟩ ⟨b.1, b.2, hb⟩ := hadj
    exact hadjC.reachable.trans (ih hb)

private lemma hasBoundedCliqueTree_of_base {P : ∀ n : ℕ, SimpleGraph (Fin n) → ℕ}
    (hmono : ∀ {a b : ℕ} {H : SimpleGraph (Fin a)} {G : SimpleGraph (Fin b)},
      IsMinor H G → P a H ≤ P b G)
    {k : ℕ} (hnoK : ∀ n (B : SimpleGraph (Fin n)), P n B ≤ k → ¬ B.HasCliqueMinor (k + 1)) :
    ∀ n (G : SimpleGraph (Fin n)), P n G ≤ k → HasBoundedCliqueTree P k n G := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro G hPG
    classical
    by_cases hnk : n ≤ k
    · exact ⟨G, 1, ⊥, fun _ ↦ Set.univ, le_rfl, G.isTreeDecomposition_trivial,
        fun _ _ h ↦ h.elim, fun _ ↦ Or.inl (by simpa using hnk)⟩
    · by_cases hk0 : k = 0
      · subst hk0
        let v₀ : Fin n := ⟨0, by omega⟩
        let B₁ : Fin 1 → Set (Fin n) := fun _ ↦ {v₀}
        have hmod : IsMinorModel (completeGraph (Fin 1)) G B₁ := by
          rw [isMinorModel_iff]
          refine ⟨fun _ ↦ Set.singleton_nonempty _, fun _ ↦ connected_singleton G v₀,
            fun w₁ w₂ hne ↦ (hne (Subsingleton.elim w₁ w₂)).elim,
            fun w₁ w₂ hadj ↦ (hadj.ne (Subsingleton.elim w₁ w₂)).elim⟩
        exact (hnoK n G hPG ((hasCliqueMinor_iff _ _).mpr
          ((isMinor_iff _ _).mpr ⟨B₁, hmod⟩))).elim
      · by_cases hcl : ∀ S' : Set (Fin n), G.IsClique S' → S'.ncard ≤ k - 1
        · exact ⟨G, 1, ⊥, fun _ ↦ Set.univ, le_rfl, G.isTreeDecomposition_trivial,
            fun _ _ h ↦ h.elim, fun _ ↦ Or.inr ⟨fun S' _ hcl' ↦ hcl S' hcl', n, G, hPG,
              isMinor_induce G Set.univ⟩⟩
        · push Not at hcl
          obtain ⟨S₀, hS₀cl, hS₀card⟩ := hcl
          have hS₀fin : k ≤ S₀.toFinset.card := by
            have hc := Set.ncard_eq_toFinset_card' S₀
            omega
          obtain ⟨s, hssub, hscard⟩ := Finset.exists_subset_card_eq hS₀fin
          let S' : Set (Fin n) := (s : Set (Fin n))
          have hS'cl : G.IsClique S' := fun x hx y hy hne ↦
            hS₀cl (Set.mem_toFinset.mp (hssub hx)) (Set.mem_toFinset.mp (hssub hy)) hne
          have hS'ncard : S'.ncard = k := by rw [Set.ncard_coe_finset, hscard]
          have hcompl_ne : S'ᶜ.Nonempty := by
            by_contra hempty
            have huniv : S' = Set.univ := Set.eq_univ_of_forall fun v ↦
              by_contra fun hv ↦ hempty ⟨v, hv⟩
            rw [huniv, Set.ncard_univ, Nat.card_fin] at hS'ncard
            omega
          obtain ⟨v₀, hv₀⟩ := hcompl_ne
          let C : Set (Fin n) :=
            {u : Fin n | ∃ hu : u ∈ S'ᶜ, (G.induce S'ᶜ).Reachable ⟨v₀, hv₀⟩ ⟨u, hu⟩}
          have hv₀C : v₀ ∈ C := ⟨hv₀, Reachable.refl _⟩
          have hC_disj : Disjoint C S' := Set.disjoint_left.mpr fun _ ⟨hu, _⟩ huS ↦ hu huS
          have hC_conn : (G.induce C).Connected := by
            refine { preconnected := fun ⟨_, _, hrx⟩ ⟨_, _, hry⟩ ↦ ?_, nonempty := ⟨⟨v₀, hv₀C⟩⟩ }
            obtain ⟨px⟩ := hrx
            obtain ⟨py⟩ := hry
            exact (walk_induce_lift_reachable_comp ⟨v₀, hv₀⟩ px (Reachable.refl _)).symm.trans
              (walk_induce_lift_reachable_comp ⟨v₀, hv₀⟩ py (Reachable.refl _))
          have hC_bnd : ∀ ⦃c y : Fin n⦄, c ∈ C → y ∉ C → G.Adj c y → y ∈ S' :=
            fun _ _ ⟨_, hrc⟩ hyC hadj ↦
              by_contra fun hyS ↦ hyC ⟨hyS, hrc.trans (Adj.reachable (G := G.induce S'ᶜ) hadj)⟩
          let NS : Set (Fin n) := {x ∈ S' | ∃ c ∈ C, G.Adj c x}
          have hNS_sub : NS ⊆ S' := fun _ h ↦ h.1
          have hNS_cl : G.IsClique NS := fun x hx y hy hne ↦ hS'cl hx.1 hy.1 hne
          have hNS_ne : NS ≠ S' := fun heq ↦ by
            let ek : Fin k ≃ s := (Fintype.equivFinOfCardEq (by simpa using hscard)).symm
            let B_k : Fin k ⊕ Fin 1 → Set (Fin n) := Sum.elim (fun i ↦ {(ek i).1}) (fun _ ↦ C)
            have hmod : IsMinorModel ((completeGraph (Fin k)).join (completeGraph (Fin 1))) G B_k :=
              by
                rw [isMinorModel_iff]
                refine ⟨?_, ?_, ?_, ?_⟩
                · rintro (i | _)
                  · exact Set.singleton_nonempty _
                  · exact ⟨v₀, hv₀C⟩
                · rintro (i | _)
                  · exact connected_singleton G _
                  · exact hC_conn
                · rintro (i | w₁) (j | w₂) hne
                  · exact Set.disjoint_singleton.mpr
                      (Subtype.coe_ne_coe.mpr (ek.injective.ne fun h ↦ hne (congrArg Sum.inl h)))
                  · exact Set.disjoint_singleton_left.mpr fun hm ↦
                      Set.disjoint_left.mp hC_disj hm (ek i).2
                  · exact Set.disjoint_singleton_right.mpr fun hm ↦
                      Set.disjoint_left.mp hC_disj hm (ek j).2
                  · exact (hne (congrArg Sum.inr (Subsingleton.elim w₁ w₂))).elim
                · rintro (i | w₁) (j | w₂) hadj
                  · exact ⟨(ek i).1, rfl, (ek j).1, rfl, hS'cl (ek i).2 (ek j).2
                      (Subtype.coe_ne_coe.mpr (ek.injective.ne (join_adj_inl.mp hadj)))⟩
                  · obtain ⟨_, c, hcC, hc_adj⟩ : (ek i).1 ∈ NS := heq.symm ▸ (ek i).2
                    exact ⟨(ek i).1, rfl, c, hcC, hc_adj.symm⟩
                  · obtain ⟨_, c, hcC, hc_adj⟩ : (ek j).1 ∈ NS := heq.symm ▸ (ek j).2
                    exact ⟨c, hcC, (ek j).1, rfl, hc_adj⟩
                  · exact (hadj.ne (congrArg Sum.inr (Subsingleton.elim w₁ w₂))).elim
            exact hnoK n G hPG ((hasCliqueMinor_iff _ _).mpr
              (((isoCompleteGraphFinSuccJoin k).isMinor_congr_left).mpr
                ((isMinor_iff _ _).mpr ⟨B_k, hmod⟩)))
          obtain ⟨s₀, hs₀S, hs₀NS⟩ :=
            Set.not_subset.mp fun h ↦ hNS_ne (Set.Subset.antisymm hNS_sub h)
          let V₁ : Set (Fin n) := C ∪ NS
          let V₂ : Set (Fin n) := Cᶜ
          have hcov : V₁ ∪ V₂ = Set.univ := Set.eq_univ_of_forall fun x ↦
            (Classical.em (x ∈ C)).imp_left Or.inl
          have hinter : V₁ ∩ V₂ = NS := by
            ext x
            simp only [V₁, V₂, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
            exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left h2,
              fun hNS ↦ ⟨Or.inr hNS, fun hC ↦ Set.disjoint_left.mp hC_disj hC hNS.1⟩⟩
          have hcl_inter : G.IsClique (V₁ ∩ V₂) := hinter ▸ hNS_cl
          have hedges : ∀ ⦃u v : Fin n⦄, G.Adj u v → (u ∈ V₁ ∧ v ∈ V₁) ∨ (u ∈ V₂ ∧ v ∈ V₂) := by
            intro u v hadj
            by_cases huC : u ∈ C
            · by_cases hvC : v ∈ C
              · exact Or.inl ⟨Or.inl huC, Or.inl hvC⟩
              · exact Or.inl ⟨Or.inl huC, Or.inr ⟨hC_bnd huC hvC hadj, u, huC, hadj⟩⟩
            · by_cases hvC : v ∈ C
              · exact Or.inl ⟨Or.inr ⟨hC_bnd hvC huC hadj.symm, v, hvC, hadj.symm⟩, Or.inl hvC⟩
              · exact Or.inr ⟨huC, hvC⟩
          have hs₀_not_V₁ : s₀ ∉ V₁ := fun h ↦
            h.elim (fun hc ↦ Set.disjoint_left.mp hC_disj hc hs₀S) hs₀NS
          have hv₀_not_V₂ : v₀ ∉ V₂ := fun h ↦ h hv₀C
          have hn₁_lt : Nat.card V₁ < n := by
            rw [Nat.card_eq_fintype_card]
            exact (Fintype.card_lt_of_injective_of_notMem (Subtype.val : V₁ → Fin n)
              Subtype.coe_injective (by rwa [Subtype.range_coe])).trans_eq (Fintype.card_fin n)
          have hn₂_lt : Nat.card V₂ < n := by
            rw [Nat.card_eq_fintype_card]
            exact (Fintype.card_lt_of_injective_of_notMem (Subtype.val : V₂ → Fin n)
              Subtype.coe_injective (by rwa [Subtype.range_coe])).trans_eq (Fintype.card_fin n)
          let e₁ : V₁ ≃ Fin (Nat.card V₁) := Finite.equivFin V₁
          let e₂ : V₂ ≃ Fin (Nat.card V₂) := Finite.equivFin V₂
          let eS : ↥(V₁ ∩ V₂) ≃ Fin (Nat.card ↥(V₁ ∩ V₂)) := Finite.equivFin ↥(V₁ ∩ V₂)
          have hP₁ : P (Nat.card V₁) ((G.induce V₁).map e₁) ≤ k :=
            (hmono (((Iso.map e₁ (G.induce V₁)).isMinor_congr_left).mp
              (isMinor_induce G V₁))).trans hPG
          have hP₂ : P (Nat.card V₂) ((G.induce V₂).map e₂) ≤ k :=
            (hmono (((Iso.map e₂ (G.induce V₂)).isMinor_congr_left).mp
              (isMinor_induce G V₂))).trans hPG
          exact hasBoundedCliqueTree_of_cliqueSum _ _
            (isoCliqueSumOfCover hcov hcl_inter hedges e₁ e₂ eS).symm
            (ih (Nat.card V₁) hn₁_lt _ hP₁) (ih (Nat.card V₂) hn₂_lt _ hP₂)

/-- Every graph `G` satisfying `BoundedAchievable P n G k` (for minor-monotone `P` excluding
$K_{k+1}$-minors at level `k`) embeds into a supergraph `K` admitting a finite clique-tree
decomposition of adhesion `≤ k - 1` whose bags either have size `≤ k` or are minors of `P`-bounded
graphs. -/
theorem boundedAchievable_exists_clique_tree {P : ∀ n : ℕ, SimpleGraph (Fin n) → ℕ}
    (hmono : ∀ {a b : ℕ} {H : SimpleGraph (Fin a)} {G : SimpleGraph (Fin b)},
      IsMinor H G → P a H ≤ P b G)
    {k : ℕ} (hnoK : ∀ n (B : SimpleGraph (Fin n)), P n B ≤ k → ¬ B.HasCliqueMinor (k + 1))
    {n : ℕ} {G : SimpleGraph (Fin n)} (hBA : BoundedAchievable P n G k) :
    ∃ (K : SimpleGraph (Fin n)) (I : Type) (_ : Fintype I) (T : SimpleGraph I)
      (X : I → Set (Fin n)),
      G ≤ K ∧ K.IsTreeDecomposition T X ∧
      (∀ ⦃i j : I⦄, T.Adj i j → (X i ∩ X j).ncard ≤ k - 1 ∧ K.IsClique (X i ∩ X j)) ∧
      (∀ i : I, (X i).ncard ≤ k ∨
        ∃ (m : ℕ) (B : SimpleGraph (Fin m)), P m B ≤ k ∧ IsMinor (K.induce (X i)) B) := by
  suffices HasBoundedCliqueTree P k n G by
    obtain ⟨K, r, T, X, hGK, hTD, hadh, hbag⟩ := this
    exact ⟨K, Fin r, inferInstance, T, X, hGK, hTD, hadh, fun i ↦ (hbag i).imp_right And.right⟩
  have haux : ∀ {n m : ℕ} {G : SimpleGraph (Fin n)},
      BoundedAchievable P n G m → m = k → HasBoundedCliqueTree P k n G := by
    intro n m G h
    induction h with
    | @base n₀ G₀ m₀ hPm =>
      rintro rfl
      exact hasBoundedCliqueTree_of_base hmono hnoK n₀ G₀ hPm
    | mono_le hle _ ih =>
      intro hm
      obtain ⟨K, r, T, X, hGK, hTD, hadh, hbag⟩ := ih hm
      exact ⟨K, r, T, X, hle.trans hGK, hTD, hadh, hbag⟩
    | cliqueSum g₁ g₂ he _ _ ih₁ ih₂ =>
      intro hm
      exact hasBoundedCliqueTree_of_cliqueSum g₁ g₂ he (ih₁ hm) (ih₂ hm)
  exact haux hBA rfl

private lemma walk_reachable_sdiff_edge_of_notMem {I : Type*} {T : SimpleGraph I}
    {x y u v : I} (q : T.Walk u v) (hx : x ∉ q.support) :
    (T \ edge x y).Reachable u v := by
  induction q with
  | nil => exact Reachable.refl _
  | @cons z w v hzw rest ih =>
    have hz_ne : z ≠ x := fun h ↦ hx (h ▸ Walk.start_mem_support _)
    have hrest_not : x ∉ rest.support := fun h ↦ hx (List.mem_cons_of_mem _ h)
    have hw_ne : w ≠ x := fun h ↦ hrest_not (h ▸ Walk.start_mem_support _)
    have hnedge : ¬ (edge x y).Adj z w := fun hedge ↦
      (((edge_adj _ _ _ _).mp hedge).1).elim (fun ⟨h, _⟩ ↦ hz_ne h) (fun ⟨_, h⟩ ↦ hw_ne h)
    exact (Adj.reachable ((sdiff_adj T (edge x y) z w).mpr ⟨hzw, hnedge⟩)).trans (ih hrest_not)

private lemma exists_tree_edge_exit {I : Type*} {T : SimpleGraph I} {F : Set I}
    {x j₀ : I} (p : T.Walk x j₀) (hp : p.support.Nodup) (hx : x ∈ F) (hj₀ : j₀ ∉ F) :
    ∃ (a b : I), T.Adj a b ∧ a ∈ F ∧ b ∉ F ∧ (T \ edge a b).Reachable b j₀ := by
  induction p with
  | nil => exact (hj₀ hx).elim
  | @cons x y j₀ hadj q ih =>
    obtain ⟨hx_not, hq_nodup⟩ := List.nodup_cons.mp hp
    by_cases hy : y ∈ F
    · exact ih hq_nodup hy hj₀
    · exact ⟨x, y, hadj, hx, hy, walk_reachable_sdiff_edge_of_notMem q hx_not⟩

private lemma not_reachable_sdiff_edge_of_isTree {I : Type*} {T : SimpleGraph I}
    (hT : T.IsTree) {a b : I} (hadj : T.Adj a b) :
    ¬ (T \ edge a b).Reachable a b := by
  classical
  rintro ⟨q⟩
  let qPath := q.toPath
  let ι : (T \ edge a b) →g T := Hom.ofLE sdiff_le
  have hpathT : (qPath.1.map ι).IsPath := qPath.2.map fun _ _ h ↦ h
  have hedgePath : (Walk.cons hadj Walk.nil).IsPath :=
    Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne])
  have heq := (hT.existsUnique_path a b).unique hpathT hedgePath
  cases hq : qPath.1 with
  | nil =>
    rw [hq] at heq
    cases heq
  | @cons _ c _ hac _ =>
    rw [hq, Walk.map_cons] at heq
    have hc : c = b := by injection heq with hcb _
    rw [hc] at hac
    exact ((sdiff_adj T (edge a b) a b).mp hac).2
      ((edge_adj a b a b).mpr ⟨Or.inl ⟨rfl, rfl⟩, hadj.ne⟩)

/-- **Unbreakable Localization Lemma**: if `U` is a nonempty vertex set in a finite graph `K` that
cannot be separated by any vertex set `A` of cardinality `≤ d`, then in every tree decomposition
`(T, X)` of `K` with adhesion `≤ d`, some bag `X i` contains `U`. -/
theorem exists_bag_superset_of_unbreakable {V I : Type*} [Finite V]
    {K : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V}
    (hTD : K.IsTreeDecomposition T X) (d : ℕ)
    (hadh : ∀ ⦃i j : I⦄, T.Adj i j → (X i ∩ X j).ncard ≤ d)
    {U : Set V} (hU : U.Nonempty)
    (hunb : ∀ A : Set V, A.ncard ≤ d →
      ∀ u (hu : u ∈ U \ A) v (hv : v ∈ U \ A),
        (K.induce Aᶜ).Reachable ⟨u, hu.2⟩ ⟨v, hv.2⟩) :
    ∃ i : I, U ⊆ X i := by
  obtain ⟨s, rfl⟩ := U.toFinite.exists_finset_coe
  let F : V → Set I := fun v ↦ {i : I | v ∈ X i}
  have hinter : ∀ u ∈ s, ∀ v ∈ s, (F u ∩ F v).Nonempty := by
    intro u hu v hv
    by_contra hdisj
    obtain ⟨i₀, hi₀⟩ := hTD.exists_mem_of_vertex u
    obtain ⟨j₀, hj₀⟩ := hTD.exists_mem_of_vertex v
    obtain ⟨p, hp, _⟩ := hTD.isTree.existsUnique_path i₀ j₀
    obtain ⟨a, b, hadj, ha, hb, hreach_bj₀⟩ :=
      exists_tree_edge_exit p hp.support_nodup hi₀ fun hj₀u ↦ hdisj ⟨j₀, hj₀u, hj₀⟩
    let A : Set V := X a ∩ X b
    have hfiber_sdiff : ∀ {z : V}, z ∈ Aᶜ → ∀ {x y : F z}
        (wf : (T.induce (F z)).Walk x y), (T \ edge a b).Reachable x.1 y.1 := by
      intro z hzA x y wf
      induction wf with
      | nil => exact Reachable.refl _
      | @cons x y c hxy _ ihw =>
        have hnedge : ¬ (edge a b).Adj x.1 y.1 := fun hedge ↦
          (((edge_adj _ _ _ _).mp hedge).1).elim
            (fun ⟨hx, hy⟩ ↦ hzA ⟨hx ▸ x.2, hy ▸ y.2⟩)
            (fun ⟨hx, hy⟩ ↦ hzA ⟨hy ▸ y.2, hx ▸ x.2⟩)
        exact (Adj.reachable ((sdiff_adj T (edge a b) x.1 y.1).mpr ⟨hxy, hnedge⟩)).trans ihw
    obtain ⟨w⟩ := hunb A (hadh hadj) u ⟨hu, fun h ↦ hb h.2⟩ v ⟨hv, fun h ↦ hdisj ⟨a, ha, h.1⟩⟩
    have hwalk_reach : ∀ {z₁ z₂ : ↥Aᶜ} (wk : (K.induce Aᶜ).Walk z₁ z₂) {t₁ t₂ : I},
        z₁.1 ∈ X t₁ → z₂.1 ∈ X t₂ → (T \ edge a b).Reachable t₁ t₂ := by
      intro z₁ z₂ wk
      induction wk with
      | @nil z =>
        intro t₁ t₂ ht₁ ht₂
        obtain ⟨wf⟩ := hTD.preconnected_fiber z.1 ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
        exact hfiber_sdiff z.2 wf
      | @cons x y c hxy _ ihk =>
        intro t₁ t₂ ht₁ ht₂
        obtain ⟨m, hmx, hmy⟩ := hTD.exists_bag_of_adj hxy
        obtain ⟨wf⟩ := hTD.preconnected_fiber x.1 ⟨t₁, ht₁⟩ ⟨m, hmx⟩
        exact (hfiber_sdiff x.2 wf).trans (ihk hmy ht₂)
    exact not_reachable_sdiff_edge_of_isTree hTD.isTree hadj
      ((hwalk_reach w ha hj₀).trans hreach_bj₀.symm)
  obtain ⟨i, hi⟩ := hTD.isTree.helly_induce_preconnected (s := s) (F := F)
    (fun v _ ↦ hTD.preconnected_fiber v) hinter
  exact ⟨i, fun v hv ↦ Set.mem_iInter₂.mp hi v hv⟩

/-- A `(k - 1)`-unbreakable graph `H` of order `> k` cannot satisfy `BoundedAchievable P _ _ k` if
no graph `B` with `P m B ≤ k` contains `H` as a minor. -/
theorem not_boundedAchievable_of_unbreakable {P : ∀ n : ℕ, SimpleGraph (Fin n) → ℕ}
    (hmono : ∀ {a b : ℕ} {H : SimpleGraph (Fin a)} {G : SimpleGraph (Fin b)},
      IsMinor H G → P a H ≤ P b G)
    {k : ℕ} (hnoK : ∀ n (B : SimpleGraph (Fin n)), P n B ≤ k → ¬ B.HasCliqueMinor (k + 1))
    {V : Type*} [Finite V] {H : SimpleGraph V} (hcard : k < Nat.card V)
    (hunb : ∀ A : Set V, A.ncard ≤ k - 1 →
      ∀ u (hu : u ∈ Aᶜ) v (hv : v ∈ Aᶜ),
        (H.induce Aᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩)
    (hnoBag : ∀ (m : ℕ) (B : SimpleGraph (Fin m)), P m B ≤ k → ¬ IsMinor H B) :
    ¬ BoundedAchievable P (Nat.card V) (H.map (Finite.equivFin V)) k := by
  intro hBA
  let n := Nat.card V
  let eV : V ≃ Fin n := Finite.equivFin V
  obtain ⟨K, I, _, T, X, hHK, hTD, hadh, hbag⟩ :=
    boundedAchievable_exists_clique_tree hmono hnoK hBA
  have huniv_ne : (Set.univ : Set (Fin n)).Nonempty := ⟨⟨0, by omega⟩, trivial⟩
  have hunbK : ∀ A : Set (Fin n), A.ncard ≤ k - 1 →
      ∀ u (hu : u ∈ Set.univ \ A) v (hv : v ∈ Set.univ \ A),
        (K.induce Aᶜ).Reachable ⟨u, hu.2⟩ ⟨v, hv.2⟩ := by
    intro A hAncard u hu v hv
    let AV : Set V := eV ⁻¹' A
    have hAV_ncard : AV.ncard ≤ k - 1 := by
      have himg : eV '' AV = A := Set.image_preimage_eq A eV.surjective
      rwa [← himg, Set.ncard_image_of_injective _ eV.injective] at hAncard
    have huAV : eV.symm u ∈ AVᶜ := fun h : eV (eV.symm u) ∈ A ↦ hu.2 (eV.apply_symm_apply u ▸ h)
    have hvAV : eV.symm v ∈ AVᶜ := fun h : eV (eV.symm v) ∈ A ↦ hv.2 (eV.apply_symm_apply v ▸ h)
    obtain ⟨pw⟩ := hunb AV hAV_ncard (eV.symm u) huAV (eV.symm v) hvAV
    let φ : H.induce AVᶜ →g K.induce Aᶜ :=
      { toFun := fun z ↦ ⟨eV z.1, z.2⟩
        map_rel' := fun hadj ↦ hHK ((Iso.map eV H).map_adj_iff.mpr hadj) }
    exact ⟨(pw.map φ).copy (Subtype.ext (eV.apply_symm_apply u))
      (Subtype.ext (eV.apply_symm_apply v))⟩
  obtain ⟨i₀, hi₀⟩ := exists_bag_superset_of_unbreakable hTD (k - 1)
    (fun _ _ h ↦ (hadh h).1) huniv_ne hunbK
  have hXi₀ : X i₀ = Set.univ := Set.eq_univ_of_univ_subset hi₀
  rcases hbag i₀ with hlek | ⟨m, B, hPB, hminB⟩
  · rw [hXi₀, Set.ncard_univ, Nat.card_fin] at hlek
    omega
  · rw [hXi₀] at hminB
    have hHK_univ : IsMinor H (K.induce Set.univ) :=
      IsMinor.of_injective_of_adj (f := fun v ↦ ⟨eV v, trivial⟩)
        (fun _ _ h ↦ eV.injective (congrArg Subtype.val h))
        fun _ _ hadj ↦ hHK ((Iso.map eV H).map_adj_iff.mpr hadj)
    exact hnoBag m B hPB (hHK_univ.trans hminB)

end CliqueTreeAndUnbreakable

end PaperLib.SimpleGraph
