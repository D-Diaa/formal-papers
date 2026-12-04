/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.Combinatorics.GraphMinor.HalinSFunction

/-!
# Induced Connectivity, Clique-Sum Gluing, and Apex-Join Hadwiger Bounds

This module develops general graph-minor and connectivity infrastructure on canonical
`SimpleGraph` carriers under standard Lean axioms:

1. **Induced-subgraph connectivity and cutset-avoiding path lifting**:
   singleton connectivity (`PaperLib.SimpleGraph.connected_induce_singleton`),
   single-vertex adjacency extension (`PaperLib.SimpleGraph.connected_induce_insert_of_adj`),
   well-founded decreasing-neighbor connectivity
   (`PaperLib.SimpleGraph.connected_induce_of_lt_adj`),
   vertex-list path lifting into induced complements
   (`PaperLib.SimpleGraph.reachable_induce_compl_of_list`), cutset avoidance through internally
   disjoint path families
   (`PaperLib.SimpleGraph.reachable_induce_compl_of_internallyDisjoint_lists`),
   and walk lifting along vertex embeddings
   (`PaperLib.SimpleGraph.reachable_induce_compl_of_embedding_walk`).
2. **Gluing-to-clique-sum isomorphism and separator clique completion**:
   graph isomorphism between an overlapping edge union `M₁.map e₁ ⊔ M₂.map e₂` and the abstract
   clique-sum `SimpleGraph.cliqueSum g₁ g₂` (`PaperLib.SimpleGraph.cliqueSumIsoMapSup`),
   spanning-subgraph monotonicity under map-join (`PaperLib.SimpleGraph.le_map_sup_of_subgraphs`),
   and summand minor recovery under separator clique completion
   (`PaperLib.SimpleGraph.isMinor_induce_range_of_isClique`).
3. **Single-vertex clique-minor stability and apex-join Hadwiger bounds**:
   single-vertex stability of $K_k$-minor exclusion
   (`PaperLib.SimpleGraph.not_hasCliqueMinor_succ_of_off_vertex`),
   decomposition of $K_{t+1}$ as $K_t \star K_1$ (`PaperLib.SimpleGraph.isoCompleteGraphSuccJoin`),
   exact apex-join Hadwiger formula
   `(G.join (completeGraph (Fin t))).hadwigerNum = G.hadwigerNum + t`
   (`PaperLib.SimpleGraph.hadwigerNum_join_completeGraph`), and non-minor separation across all
   apex orders `t` (`PaperLib.SimpleGraph.not_isMinor_join_completeGraph_of_hadwigerNum_lt`).

## Main declarations

* `PaperLib.SimpleGraph.connected_induce_singleton`,
  `PaperLib.SimpleGraph.connected_induce_insert_of_adj`,
  `PaperLib.SimpleGraph.connected_induce_of_lt_adj`,
  `PaperLib.SimpleGraph.reachable_induce_compl_of_list`,
  `PaperLib.SimpleGraph.reachable_induce_compl_of_internallyDisjoint_lists`,
  `PaperLib.SimpleGraph.reachable_induce_compl_of_embedding_walk`.
* `PaperLib.SimpleGraph.cliqueSumIsoMapSup`, `PaperLib.SimpleGraph.le_map_sup_of_subgraphs`,
  `PaperLib.SimpleGraph.isMinor_induce_range_of_isClique`.
* `PaperLib.SimpleGraph.not_hasCliqueMinor_succ_of_off_vertex`,
  `PaperLib.SimpleGraph.isoCompleteGraphSuccJoin`,
  `PaperLib.SimpleGraph.hadwigerNum_join_completeGraph`,
  `PaperLib.SimpleGraph.not_isMinor_join_completeGraph_of_hadwigerNum_lt`.

## References

* R. Diestel, *Graph Theory*, 6th ed., Graduate Texts in Mathematics 173, Springer, 2025,
  doi:10.1007/978-3-662-70107-2, §§1.4, 12.3–12.4.
* R. Halin, "S-functions for graphs", *Journal of Geometry* 8(1–2) (1976), 171–186,
  doi:10.1007/bf01917434, Sections 1–4.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Induced-subgraph connectivity and cutset-avoiding path lifting -/

section InducedConnectivity

/-- Every singleton vertex subset `{x}` induces a connected subgraph of `G`. -/
theorem connected_induce_singleton {V : Type*} (G : SimpleGraph V) (x : V) :
    (G.induce ({x} : Set V)).Connected :=
  { preconnected := fun a b ↦ Subsingleton.elim a b ▸ Reachable.refl a
    nonempty := ⟨⟨x, rfl⟩⟩ }

/-- Extending a connected induced subgraph `G.induce S` by a vertex `a` adjacent to some `b ∈ S`
yields a connected induced subgraph `G.induce (insert a S)`. -/
theorem connected_induce_insert_of_adj {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : (G.induce S).Connected) {a b : V} (hb : b ∈ S) (hadj : G.Adj a b) :
    (G.induce (insert a S)).Connected := by
  let inc : G.induce S →g G.induce (insert a S) :=
    G.induceHomOfLE (Set.subset_insert a S)
  have hreach_b : ∀ x : (insert a S : Set V),
      (G.induce (insert a S)).Reachable ⟨b, Set.mem_insert_of_mem a hb⟩ x := by
    rintro ⟨x, rfl | hxS⟩
    · have he : (G.induce (insert x S)).Adj
          ⟨b, Set.mem_insert_of_mem x hb⟩ ⟨x, Set.mem_insert x S⟩ := hadj.symm
      exact he.reachable
    · exact (hS.preconnected ⟨b, hb⟩ ⟨x, hxS⟩).map inc
  exact
    { preconnected := fun x y ↦ (hreach_b x).symm.trans (hreach_b y)
      nonempty := ⟨⟨b, Set.mem_insert_of_mem a hb⟩⟩ }

/-- Well-founded decreasing-neighbor connectivity criterion: if `r ∈ S` and every vertex
`u ∈ S \ {r}` has a `G`-neighbor `w ∈ S` with `w < u` in a well-founded preorder, then
`G.induce S` is connected. -/
theorem connected_induce_of_lt_adj {V : Type*} [Preorder V] [WellFoundedLT V]
    {G : SimpleGraph V} {S : Set V} (r : V) (hr : r ∈ S)
    (hstep : ∀ u ∈ S, u ≠ r → ∃ w ∈ S, w < u ∧ G.Adj u w) :
    (G.induce S).Connected := by
  have hreach : ∀ u : V, ∀ hu : u ∈ S, (G.induce S).Reachable ⟨r, hr⟩ ⟨u, hu⟩ := by
    intro u
    induction u using WellFoundedLT.induction with
    | ind u ih =>
      intro hu
      classical
      by_cases hur : u = r
      · subst hur
        exact .refl _
      · obtain ⟨w, hw, hwlt, hadj⟩ := hstep u hu hur
        have hadjS : (G.induce S).Adj ⟨w, hw⟩ ⟨u, hu⟩ := hadj.symm
        exact (ih w hwlt hw).trans hadjS.reachable
  exact
    { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ (hreach a ha).symm.trans (hreach b hb)
      nonempty := ⟨⟨r, hr⟩⟩ }

/-- An adjacency chain `l` in `Aᶜ` linking `x ∈ Aᶜ` to `y ∈ Aᶜ` yields reachability of `⟨x, hx⟩`
and `⟨y, hy⟩` inside `G.induce Aᶜ`. -/
theorem reachable_induce_compl_of_list {V : Type*} {G : SimpleGraph V} {A : Set V}
    {x y : V} (hx : x ∈ Aᶜ) (hy : y ∈ Aᶜ) (l : List V)
    (hmem : ∀ z ∈ l, z ∈ Aᶜ)
    (hhead : match l with | [] => G.Adj x y | a :: _ => G.Adj x a)
    (hchain : l.IsChain G.Adj)
    (hlast : match l.getLast? with | none => True | some b => G.Adj b y) :
    (G.induce Aᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction l generalizing x with
  | nil =>
    have he : (G.induce Aᶜ).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hhead
    exact he.reachable
  | cons a rest ih =>
    have ha : a ∈ Aᶜ := hmem a List.mem_cons_self
    have he : (G.induce Aᶜ).Adj ⟨x, hx⟩ ⟨a, ha⟩ := hhead
    cases rest with
    | nil =>
      have hay : (G.induce Aᶜ).Adj ⟨a, ha⟩ ⟨y, hy⟩ := hlast
      exact he.reachable.trans hay.reachable
    | cons b tail =>
      have hchain_ab : G.Adj a b ∧ (b :: tail).IsChain G.Adj :=
        List.isChain_cons_cons.mp hchain
      have htail := ih ha (fun z hz ↦ hmem z (List.mem_cons_of_mem a hz))
        hchain_ab.1 hchain_ab.2 hlast
      exact he.reachable.trans htail

/-- Cutset-avoiding path lifting: if `A` is a finite set with `A.ncard ≤ k` and `mids` gives
`k + 1` pairwise vertex-disjoint adjacency chains from `x ∈ Aᶜ` to `y ∈ Aᶜ`, then `⟨x, hx⟩` and
`⟨y, hy⟩` are reachable in `G.induce Aᶜ`. -/
theorem reachable_induce_compl_of_internallyDisjoint_lists {V : Type*} {G : SimpleGraph V}
    {k : ℕ} {A : Set V} (hAfin : A.Finite) (hA : A.ncard ≤ k)
    {x y : V} (hx : x ∈ Aᶜ) (hy : y ∈ Aᶜ) (mids : Fin (k + 1) → List V)
    (hdisj : ∀ (i j : Fin (k + 1)), i ≠ j → ∀ z ∈ mids i, z ∉ mids j)
    (hhead : ∀ i : Fin (k + 1), match mids i with | [] => G.Adj x y | a :: _ => G.Adj x a)
    (hchain : ∀ i : Fin (k + 1), (mids i).IsChain G.Adj)
    (hlast : ∀ i : Fin (k + 1),
      match (mids i).getLast? with | none => True | some b => G.Adj b y) :
    (G.induce Aᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  classical
  have ⟨i, hi⟩ : ∃ i : Fin (k + 1), ∀ z ∈ mids i, z ∈ Aᶜ := by
    by_contra! hall
    let g : Fin (k + 1) → V := fun i ↦ (hall i).choose
    have hg_inj : Function.Injective g := by
      intro i j hij
      by_contra hne
      exact hdisj i j hne (g i) (hall i).choose_spec.1 (hij ▸ (hall j).choose_spec.1)
    have hsub : Set.range g ⊆ A := by
      rintro _ ⟨i, rfl⟩
      exact Classical.not_not.mp (hall i).choose_spec.2
    have hcard : (Set.range g).ncard = k + 1 := by
      rw [Set.ncard_range_of_injective hg_inj, Nat.card_fin]
    have hle := Set.ncard_le_ncard hsub hAfin
    omega
  have hh := hhead i
  have hc := hchain i
  have hl := hlast i
  cases hm : mids i with
  | nil =>
    rw [hm] at hh
    exact reachable_induce_compl_of_list hx hy [] (fun _ h ↦ by cases h) hh
      List.IsChain.nil trivial
  | cons a rest =>
    rw [hm] at hh hc hl hi
    exact reachable_induce_compl_of_list hx hy (a :: rest) hi hh hc hl

/-- Lifting a walk in `J.induce (e ⁻¹' A)ᶜ` along an embedding `e : V ↪ W` whenever every
`J`-edge between vertices outside `e ⁻¹' A` maps to a reachable pair in `G.induce Aᶜ`. -/
theorem reachable_induce_compl_of_embedding_walk {V W : Type*}
    {J : SimpleGraph V} {G : SimpleGraph W} (e : V ↪ W) {A : Set W}
    (hstep : ∀ ⦃x y : V⦄ (hx : e x ∈ Aᶜ) (hy : e y ∈ Aᶜ),
      J.Adj x y → (G.induce Aᶜ).Reachable ⟨e x, hx⟩ ⟨e y, hy⟩)
    {a b : ((e ⁻¹' A)ᶜ : Set V)} (p : (J.induce (e ⁻¹' A)ᶜ).Walk a b) :
    (G.induce Aᶜ).Reachable ⟨e a.1, a.2⟩ ⟨e b.1, b.2⟩ := by
  induction p with
  | nil => exact .refl _
  | @cons x y _ hxy _ ih => exact (hstep x.2 y.2 hxy).trans ih

end InducedConnectivity

/-! ### 2. Gluing-to-clique-sum isomorphism and separator clique completion -/

section GluingAndCliqueCompletion

/-- Graph isomorphism between the abstract clique-sum `SimpleGraph.cliqueSum g₁ g₂` and the
overlapping edge union `M₁.map e₁ ⊔ M₂.map e₂` induced by vertex embeddings `e₁ : V₁ ↪ W` and
`e₂ : V₂ ↪ W` whose ranges cover `W` and overlap precisely along the glued copy of
`completeGraph U`. -/
noncomputable def cliqueSumIsoMapSup {U V₁ V₂ W : Type*}
    {M₁ : SimpleGraph V₁} {M₂ : SimpleGraph V₂}
    (g₁ : _root_.SimpleGraph.Copy (completeGraph U) M₁)
    (g₂ : _root_.SimpleGraph.Copy (completeGraph U) M₂)
    (e₁ : V₁ ↪ W) (e₂ : V₂ ↪ W)
    (hcomm : ∀ u : U, e₁ (g₁ u) = e₂ (g₂ u))
    (hpull : ∀ (x : V₁) (y : V₂), e₁ x = e₂ y → ∃ u : U, g₁ u = x ∧ g₂ u = y)
    (hcover : Set.range e₁ ∪ Set.range e₂ = Set.univ) :
    _root_.SimpleGraph.cliqueSum g₁ g₂ ≃g (M₁.map e₁ ⊔ M₂.map e₂) := by
  let z₁ : M₁ →g (M₁.map e₁ ⊔ M₂.map e₂) :=
    { toFun := e₁
      map_rel' := fun h ↦ Or.inl ⟨e₁.injective.ne h.ne, _, _, h, rfl, rfl⟩ }
  let z₂ : M₂ →g (M₁.map e₁ ⊔ M₂.map e₂) :=
    { toFun := e₂
      map_rel' := fun h ↦ Or.inr ⟨e₂.injective.ne h.ne, _, _, h, rfl, rfl⟩ }
  have hcommHom : z₁.comp g₁.toHom = z₂.comp g₂.toHom :=
    DFunLike.ext _ _ fun u ↦ hcomm u
  let fwd : _root_.SimpleGraph.cliqueSum g₁ g₂ →g (M₁.map e₁ ⊔ M₂.map e₂) :=
    hSumDesc g₁ g₂ z₁ z₂ hcommHom
  have hc_inl : ∀ x : V₁, fwd (amalgInl g₁ g₂ x) = e₁ x :=
    fun x ↦ hSumDesc_apply_amalgInl g₁ g₂ z₁ z₂ hcommHom x
  have hc_inr : ∀ y : V₂, fwd (amalgInr g₁ g₂ y) = e₂ y :=
    fun y ↦ hSumDesc_apply_amalgInr g₁ g₂ z₁ z₂ hcommHom y
  have hinj : Function.Injective fwd := by
    intro p q hpq
    rcases exists_amalgInl_or_amalgInr p with ⟨x₁, rfl⟩ | ⟨y₁, rfl⟩
    · rcases exists_amalgInl_or_amalgInr q with ⟨x₂, rfl⟩ | ⟨y₂, rfl⟩
      · rw [hc_inl, hc_inl] at hpq
        exact congrArg _ (e₁.injective hpq)
      · rw [hc_inl, hc_inr] at hpq
        exact (amalgInl_eq_amalgInr_iff g₁.injective g₂.injective).mpr (hpull x₁ y₂ hpq)
    · rcases exists_amalgInl_or_amalgInr q with ⟨x₂, rfl⟩ | ⟨y₂, rfl⟩
      · rw [hc_inr, hc_inl] at hpq
        exact ((amalgInl_eq_amalgInr_iff g₁.injective g₂.injective).mpr (hpull x₂ y₁ hpq.symm)).symm
      · rw [hc_inr, hc_inr] at hpq
        exact congrArg _ (e₂.injective hpq)
  have hsurj : Function.Surjective fwd := by
    intro w
    have hw : w ∈ Set.range e₁ ∪ Set.range e₂ := by
      rw [hcover]
      exact Set.mem_univ w
    rcases hw with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨amalgInl g₁ g₂ x, hc_inl x⟩
    · exact ⟨amalgInr g₁ g₂ y, hc_inr y⟩
  let eqv := Equiv.ofBijective fwd ⟨hinj, hsurj⟩
  refine
    { toEquiv := eqv
      map_rel_iff' := fun {p q} ↦ ⟨fun hadj ↦ ?_, fun hadj ↦ fwd.map_adj hadj⟩ }
  change (M₁.map e₁ ⊔ M₂.map e₂).Adj (fwd p) (fwd q) at hadj
  rcases hadj with ⟨_, x₁, x₂, hx, hx₁, hx₂⟩ | ⟨_, y₁, y₂, hy, hy₁, hy₂⟩
  · have hp : p = amalgInl g₁ g₂ x₁ := hinj ((hc_inl x₁).trans hx₁).symm
    have hq : q = amalgInl g₁ g₂ x₂ := hinj ((hc_inl x₂).trans hx₂).symm
    rw [hp, hq]
    exact hSum_adj_iff.mpr (Or.inl ⟨x₁, x₂, hx, rfl, rfl⟩)
  · have hp : p = amalgInr g₁ g₂ y₁ := hinj ((hc_inr y₁).trans hy₁).symm
    have hq : q = amalgInr g₁ g₂ y₂ := hinj ((hc_inr y₂).trans hy₂).symm
    rw [hp, hq]
    exact hSum_adj_iff.mpr (Or.inr ⟨y₁, y₂, hy, rfl, rfl⟩)

/-- Monotonicity of `M₁.map e₁ ⊔ M₂.map e₂` under spanning subgraphs `H₁ ≤ M₁` and `H₂ ≤ M₂`. -/
theorem le_map_sup_of_subgraphs {V₁ V₂ W : Type*}
    {H₁ M₁ : SimpleGraph V₁} {H₂ M₂ : SimpleGraph V₂} {G : SimpleGraph W}
    (e₁ : V₁ ↪ W) (e₂ : V₂ ↪ W)
    (h₁ : H₁ ≤ M₁) (h₂ : H₂ ≤ M₂) (hG : G ≤ H₁.map e₁ ⊔ H₂.map e₂) :
    G ≤ M₁.map e₁ ⊔ M₂.map e₂ := by
  intro u v huv
  rcases hG huv with ⟨hne, x, y, hx, rfl, rfl⟩ | ⟨hne, x, y, hy, rfl, rfl⟩
  · exact Or.inl ⟨hne, x, y, h₁ hx, rfl, rfl⟩
  · exact Or.inr ⟨hne, x, y, h₂ hy, rfl, rfl⟩

/-- Minor recovery under separator clique completion: if `e : V ↪ W` embeds every edge of `H` into
`G ≤ K` and sends endpoints of every remaining edge of `M` into a `K`-clique `S`, then `M` is a
minor of `K.induce (Set.range e)`. -/
theorem isMinor_induce_range_of_isClique {V W : Type*}
    {H M : SimpleGraph V} {G K : SimpleGraph W} (e : V ↪ W) {S : Set W}
    (hGK : G ≤ K) (hS : K.IsClique S)
    (hH : ∀ ⦃x y : V⦄, H.Adj x y → G.Adj (e x) (e y))
    (hM : ∀ ⦃x y : V⦄, M.Adj x y → ¬ H.Adj x y → e x ∈ S ∧ e y ∈ S) :
    _root_.SimpleGraph.IsMinor M (K.induce (Set.range e)) := by
  let f : V → Set.range e := fun x ↦ ⟨e x, ⟨x, rfl⟩⟩
  have hf : Function.Injective f := fun x y h ↦ e.injective (congrArg Subtype.val h)
  refine IsMinor.of_injective_of_adj hf fun x y hxy ↦ ?_
  change K.Adj (e x) (e y)
  classical
  by_cases hHxy : H.Adj x y
  · exact hGK (hH hHxy)
  · obtain ⟨hxS, hyS⟩ := hM hxy hHxy
    exact hS hxS hyS (e.injective.ne hxy.ne)

end GluingAndCliqueCompletion

/-! ### 3. Single-vertex clique-minor stability and apex-join Hadwiger bounds -/

section HadwigerJoin

/-- Single-vertex clique-minor stability: if every edge of `M` not incident to `v₀` lies in `J` and
`J` has no $K_k$ minor, then `M` has no $K_{k+1}$ minor. -/
theorem not_hasCliqueMinor_succ_of_off_vertex {V : Type*} {M J : SimpleGraph V}
    (v₀ : V) {k : ℕ}
    (hoff : ∀ ⦃x y : V⦄, x ≠ v₀ → y ≠ v₀ → M.Adj x y → J.Adj x y)
    (hJ : ¬ J.HasCliqueMinor k) : ¬ M.HasCliqueMinor (k + 1) := by
  intro hM
  obtain ⟨B, hB⟩ := (isMinor_iff _ _).mp ((hasCliqueMinor_iff _ _).mp hM)
  have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (k + 1), ∀ i ≠ i₀, v₀ ∉ B i := by
    classical
    by_cases hex : ∃ i₀, v₀ ∈ B i₀
    · obtain ⟨i₀, hmem⟩ := hex
      exact ⟨i₀, fun i hne hi ↦ Set.disjoint_left.mp (hB.disjoint hne) hi hmem⟩
    · push Not at hex
      exact ⟨0, fun i _ ↦ hex i⟩
  let emb : Fin k ↪ Fin (k + 1) := i₀.succAboveEmb
  let B' : Fin k → Set V := fun j ↦ B (emb j)
  have hnot_v₀ : ∀ j : Fin k, v₀ ∉ B' j := fun j ↦ hi₀ (emb j) (Fin.succAbove_ne i₀ j)
  have hmodel : IsMinorModel (completeGraph (Fin k)) J B' := by
    rw [isMinorModel_iff]
    refine ⟨fun j ↦ hB.nonempty (emb j), fun j ↦ ?_,
      fun j₁ j₂ hne ↦ hB.disjoint (emb.injective.ne hne), fun j₁ j₂ hadj ↦ ?_⟩
    · have hle : M.induce (B' j) ≤ J.induce (B' j) := fun a b hab ↦
        hoff (fun ha ↦ hnot_v₀ j (ha ▸ a.2)) (fun hb ↦ hnot_v₀ j (hb ▸ b.2)) hab
      exact (hB.connected (emb j)).mono hle
    · obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj (emb.injective.ne hadj)
      exact ⟨x, hx, y, hy, hoff (fun h ↦ hnot_v₀ j₁ (h ▸ hx)) (fun h ↦ hnot_v₀ j₂ (h ▸ hy)) hxy⟩
  exact hJ ((hasCliqueMinor_iff _ _).mpr ((isMinor_iff _ _).mpr ⟨B', hmodel⟩))

/-- Canonical graph isomorphism `completeGraph (Fin (t + 1)) ≃g (completeGraph (Fin t)).join
(completeGraph (Fin 1))`. -/
def isoCompleteGraphSuccJoin (t : ℕ) :
    completeGraph (Fin (t + 1)) ≃g (completeGraph (Fin t)).join (completeGraph (Fin 1)) where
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

/-- Exact apex-join Hadwiger number formula: adjoining `t` universal apex vertices increases the
Hadwiger number of a finite simple graph by `t`. -/
theorem hadwigerNum_join_completeGraph {V : Type*} [Finite V] (G : SimpleGraph V) (t : ℕ) :
    (G.join (completeGraph (Fin t))).hadwigerNum = G.hadwigerNum + t := by
  induction t with
  | zero =>
    let iso0 : G.join (completeGraph (Fin 0)) ≃g G :=
      { toEquiv := Equiv.sumEmpty V (Fin 0)
        map_rel_iff' := fun {a b} ↦ by
          cases a with
          | inl u =>
            cases b with
            | inl v => exact Iff.rfl
            | inr w => exact w.elim0
          | inr w => exact w.elim0 }
    rw [iso0.hadwigerNum_eq, Nat.add_zero]
  | succ t ih =>
    let isoStep : G.join (completeGraph (Fin (t + 1))) ≃g
        (G.join (completeGraph (Fin t))).join (completeGraph (Fin 1)) :=
      (Iso.joinCongr Iso.refl (isoCompleteGraphSuccJoin t)).trans Iso.joinAssoc.symm
    rw [isoStep.hadwigerNum_eq, hadwigerNum_apex, ih]
    omega

/-- Non-minor separation across all apex orders `t`: if `G.hadwigerNum < H.hadwigerNum`, then
`H.join (completeGraph (Fin t))` is not a minor of `G.join (completeGraph (Fin t))`. -/
theorem not_isMinor_join_completeGraph_of_hadwigerNum_lt {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hlt : G.hadwigerNum < H.hadwigerNum) (t : ℕ) :
    ¬ _root_.SimpleGraph.IsMinor
      (H.join (completeGraph (Fin t))) (G.join (completeGraph (Fin t))) := by
  intro hmin
  have hle := hmin.hadwigerNum_le
  rw [hadwigerNum_join_completeGraph, hadwigerNum_join_completeGraph] at hle
  omega

end HadwigerJoin

end PaperLib.SimpleGraph
