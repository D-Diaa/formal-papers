module

public import PaperLib.Combinatorics.StructuralDecomposition.LayeredTreeDecomp
public import PaperLib.Combinatorics.StructuralDecomposition.TwinWidth
import Mathlib.Data.Finset.Sort

/-!
# Bounded Twin-Width from Layered Treewidth

This module proves under standard Lean axioms that every finite simple graph admitting a finite
layered tree decomposition of layered width at most `w` has twin-width at most
`3 * (2 * 2 ^ (3 * w) + w)` (in particular, layered width `3` yields twin-width at most `3081`).

## Main results

* `PaperLib.SimpleGraph.hasTwinWidthLe_of_layeredTreeDecomp`: if a finite simple graph `G` admits
  a finite `LayeredTreeDecomp G w`, then `_root_.SimpleGraph.HasTwinWidthLe G
  (3 * (2 * 2 ^ (3 * w) + w))`.

## References

* V. Dujmović, P. Morin, and D. R. Wood, "Layered Separators in Minor-Closed Graph Classes with
  Applications", *J. Combin. Theory Ser. B* **127** (2017), 111–147,
  `doi:10.1016/j.jctb.2017.05.006`.
* É. Bonnet, E. J. Kim, S. Thomassé, and R. Watrigant, "Twin-Width I: Tractable FO Model Checking",
  *J. ACM* **69**:1 (2022), Article 3, `doi:10.1145/3486655`.
* H. Jacob and M. Pilipczuk, "Bounding Twin-Width for Bounded-Treewidth Graphs, Planar Graphs,
  and Bipartite Graphs", in *Proc. WG 2022*, LNCS 13453, Springer, 2022, pp. 287–299,
  `doi:10.1007/978-3-031-15914-5_21`.
-/

public section

namespace PaperLib.SimpleGraph

open Finset

/-! ### Bounded Twin-Width from Layered Treewidth -/

section ContractionFromLayeredTD

variable {V : Type*}

/-- A bounded-width contraction chain from `P₁` to `P₂` whose merges stay inside `U`. -/
private def ValidChainIn [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V) (D : ℕ)
    (U : Finset V) (P₁ P₂ : Finset (Finset V)) : Prop :=
  ∃ (seq : List (Finset (Finset V))) (h0 : seq ≠ []),
    seq.head h0 = P₁ ∧ seq.getLast h0 = P₂ ∧
    (∀ P ∈ seq, _root_.SimpleGraph.IsFinsetPartition P) ∧
    _root_.SimpleGraph.IsContractionChain seq ∧
    (∀ P ∈ seq, G.partitionWidth P ≤ D) ∧
    (∀ P ∈ seq, ∀ Z ∈ P, Z ⊆ U ∨ Z ∈ P₁)

private lemma validChainIn_refl [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} {D : ℕ}
    {U : Finset V} {P : Finset (Finset V)} (hP : _root_.SimpleGraph.IsFinsetPartition P)
    (hw : G.partitionWidth P ≤ D) :
    ValidChainIn G D U P P :=
  ⟨[P], List.cons_ne_nil _ _, rfl, rfl,
    fun _ h ↦ by rw [List.mem_singleton.mp h]; exact hP, trivial,
    fun _ h ↦ by rw [List.mem_singleton.mp h]; exact hw,
    fun _ h Z hZ ↦ by rw [List.mem_singleton.mp h] at hZ; exact Or.inr hZ⟩

private lemma validChainIn_step [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} {D : ℕ}
    {U : Finset V} {P₁ P₂ : Finset (Finset V)}
    (hP₁ : _root_.SimpleGraph.IsFinsetPartition P₁)
    (hstep : _root_.SimpleGraph.IsContractionStep P₁ P₂)
    (hw₁ : G.partitionWidth P₁ ≤ D) (hw₂ : G.partitionWidth P₂ ≤ D)
    (hinside : ∀ Z ∈ P₂, Z ∉ P₁ → Z ⊆ U) :
    ValidChainIn G D U P₁ P₂ := by
  refine ⟨[P₁, P₂], List.cons_ne_nil _ _, rfl, rfl, ?_, ⟨hstep, trivial⟩, ?_, ?_⟩
  · intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl
    · exact hP₁
    · exact (hP₁.of_isContractionStep hstep).1
  · intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl
    · exact hw₁
    · exact hw₂
  · intro P hP Z hZ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl
    · exact Or.inr hZ
    · by_cases hm : Z ∈ P₁
      · exact Or.inr hm
      · exact Or.inl (hinside Z hZ hm)

private lemma validChainIn_mono [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} {D : ℕ}
    {U₁ U₂ : Finset V} {P₁ P₂ : Finset (Finset V)} (hU : U₁ ⊆ U₂)
    (h : ValidChainIn G D U₁ P₁ P₂) : ValidChainIn G D U₂ P₁ P₂ := by
  obtain ⟨seq, h0, hh, hl, hp, hc, hw, hi⟩ := h
  exact ⟨seq, h0, hh, hl, hp, hc, hw, fun P hP Z hZ ↦ (hi P hP Z hZ).imp (fun hs ↦ hs.trans hU) id⟩

private lemma validChainIn_trans [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} {D : ℕ}
    {U : Finset V} {P₁ P₂ P₃ : Finset (Finset V)}
    (h12 : ValidChainIn G D U P₁ P₂) (h23 : ValidChainIn G D U P₂ P₃) :
    ValidChainIn G D U P₁ P₃ := by
  obtain ⟨s₁, h0₁, hh₁, hl₁, hp₁, hc₁, hw₁, hi₁⟩ := h12
  obtain ⟨s₂, h0₂, hh₂, hl₂, hp₂, hc₂, hw₂, hi₂⟩ := h23
  cases s₂ with
  | nil => exact absurd rfl h0₂
  | cons Q rest =>
    rw [List.head_cons] at hh₂; subst hh₂
    have hne : s₁ ++ rest ≠ [] := by simp [h0₁]
    have hhead : (s₁ ++ rest).head hne = P₁ := by
      cases s₁ with
      | nil => exact absurd rfl h0₁
      | cons A tl => simpa using hh₁
    have hlast : (s₁ ++ rest).getLast hne = P₃ := by
      cases rest with
      | nil => simpa using hl₁.trans hl₂
      | cons B tl =>
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        simpa using hl₂
    have hchain_app : ∀ (l₁ : List (Finset (Finset V))) (hl : l₁ ≠ [])
        (l₂ : List (Finset (Finset V))),
        _root_.SimpleGraph.IsContractionChain l₁ →
        _root_.SimpleGraph.IsContractionChain (l₁.getLast hl :: l₂) →
        _root_.SimpleGraph.IsContractionChain (l₁ ++ l₂) := by
      intro l₁
      induction l₁ with
      | nil => intro hl; exact absurd rfl hl
      | cons A tl ih =>
        intro hl l₂ h1 h2
        cases tl with
        | nil => simpa using h2
        | cons B tl' =>
          exact ⟨h1.1, ih (List.cons_ne_nil _ _) l₂ h1.2 (by simpa using h2)⟩
    have hchain : _root_.SimpleGraph.IsContractionChain (s₁ ++ rest) :=
      hchain_app s₁ h0₁ rest hc₁ (by rw [hl₁]; exact hc₂)
    refine ⟨s₁ ++ rest, hne, hhead, hlast, ?_, hchain, ?_, ?_⟩
    · intro P hP
      rcases List.mem_append.mp hP with h1 | h2
      · exact hp₁ P h1
      · exact hp₂ P (List.mem_cons_of_mem _ h2)
    · intro P hP
      rcases List.mem_append.mp hP with h1 | h2
      · exact hw₁ P h1
      · exact hw₂ P (List.mem_cons_of_mem _ h2)
    · intro P hP Z hZ
      rcases List.mem_append.mp hP with h1 | h2
      · exact hi₁ P h1 Z hZ
      · rcases hi₂ P (List.mem_cons_of_mem _ h2) Z hZ with hZU | hZP₂
        · exact Or.inl hZU
        · exact hi₁ Q (hl₁ ▸ List.getLast_mem h0₁) Z hZP₂

/-- A part `Z` is homogeneous to a vertex set `B` if every vertex in `B` is either adjacent to
all of `Z` or to none of `Z`. -/
private def IsHomTo (G : _root_.SimpleGraph V) (B : Finset V) (Z : Finset V) : Prop :=
  ∀ b ∈ B, (∀ x ∈ Z, G.Adj x b) ∨ (∀ x ∈ Z, ¬G.Adj x b)

private lemma isHomTo_singleton (G : _root_.SimpleGraph V) (B : Finset V) (u : V) :
    IsHomTo G B {u} := by
  intro b _
  by_cases h : G.Adj u b
  · exact Or.inl (fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact h)
  · exact Or.inr (fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact h)

private lemma not_isMixedPair_of_isHomTo_singleton {G : _root_.SimpleGraph V} {B Z : Finset V}
    {b : V} (hb : b ∈ B) (hhom : IsHomTo G B Z) :
    ¬G.IsMixedPair (Z : Set V) (({b} : Finset V) : Set V) := by
  rintro ⟨⟨x₁, hx₁, y₁, hy₁, hadj⟩, ⟨x₂, hx₂, y₂, hy₂, hnot⟩⟩
  rw [Finset.coe_singleton, Set.mem_singleton_iff] at hy₁ hy₂
  rw [hy₁] at hadj; rw [hy₂] at hnot
  rcases hhom b hb with hall | hnone
  · exact hnot (hall x₂ (Finset.mem_coe.mp hx₂))
  · exact hnone x₁ (Finset.mem_coe.mp hx₁) hadj

private lemma not_isMixedPair_of_no_edges {G : _root_.SimpleGraph V} {Z₁ Z₂ : Finset V}
    (hno : ∀ x ∈ Z₁, ∀ y ∈ Z₂, ¬G.Adj x y) :
    ¬G.IsMixedPair (Z₁ : Set V) (Z₂ : Set V) := by
  rintro ⟨⟨x, hx, y, hy, hadj⟩, _⟩
  exact hno x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hadj

/-- Every part `Z` of `P` that lies inside a single layer `ℓ` of `U`, is homogeneous to `B`,
and has no edges outside `U ∪ B` satisfies a uniform mixed-degree bound controlled by the
per-layer count of active parts in `𝒜` and the untouched width of `P_orig`. -/
private lemma partitionWidth_le_of_layered_invariant [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} {layer : V → ℕ} {D N : ℕ}
    {U B : Finset V} {P_orig P 𝒜 : Finset (Finset V)}
    (hadj_layer : ∀ ⦃u v : V⦄, G.Adj u v → layer u ≤ layer v + 1 ∧ layer v ≤ layer u + 1)
    (hP_orig_w : G.partitionWidth P_orig ≤ D)
    (hN : 3 * N ≤ D)
    (hsep : ∀ u ∈ U, ∀ v : V, G.Adj u v → v ∈ U ∨ v ∈ B)
    (_hdisjUB : Disjoint U B)
    (hB_sing : ∀ b ∈ B, ({b} : Finset V) ∈ P_orig)
    (hP_orig_ext : ∀ Z ∈ P_orig, Disjoint Z U ∨ ∃ u ∈ U, Z = {u})
    (hP_ext : ∀ Z ∈ P, Z ⊆ U ∨ Z ∈ P_orig)
    (_hP_orig_keep : ∀ Z ∈ P_orig, Disjoint Z U → Z ∈ P)
    (_h𝒜_sub : 𝒜 ⊆ P)
    (_h𝒜_U : ∀ Z ∈ 𝒜, Z ⊆ U)
    (h𝒜_lay : ∀ Z ∈ 𝒜, ∃ ℓ : ℕ, ∀ x ∈ Z, layer x = ℓ)
    (h𝒜_hom : ∀ Z ∈ 𝒜, IsHomTo G B Z)
    (h𝒜_cnt : ∀ ℓ : ℕ, (𝒜.filter (fun Z ↦ ∃ x ∈ Z, layer x = ℓ)).card ≤ N)
    (hrest_sing : ∀ Z ∈ P, Z ⊆ U → Z ∉ 𝒜 → ∃ u ∈ U, Z = {u})
    (hrest_no_edge : ∀ Z₁ ∈ 𝒜, ∀ Z₂ ∈ P, Z₂ ⊆ U → Z₂ ∉ 𝒜 →
      ∀ x ∈ Z₁, ∀ y ∈ Z₂, ¬G.Adj x y)
    (_hP_part : _root_.SimpleGraph.IsFinsetPartition P)
    (hP_orig_part : _root_.SimpleGraph.IsFinsetPartition P_orig) :
    G.partitionWidth P ≤ D := by
  rw [_root_.SimpleGraph.partitionWidth_le_iff]
  intro Z hZ
  have hnot_mix_U_ext : ∀ X ∈ P, X ⊆ U → ∀ Y ∈ P, ¬Y ⊆ U →
      ¬G.IsMixedPair (X : Set V) (Y : Set V) := by
    intro X hX hXU Y hY hYnU
    have hY_orig : Y ∈ P_orig := (hP_ext Y hY).resolve_left hYnU
    have hY_disj : Disjoint Y U := by
      rcases hP_orig_ext Y hY_orig with hd | ⟨u, hu, rfl⟩
      · exact hd
      · exact absurd (Finset.singleton_subset_iff.mpr hu) hYnU
    have hX_hom : IsHomTo G B X := by
      by_cases hXA : X ∈ 𝒜
      · exact h𝒜_hom X hXA
      · obtain ⟨u, _, rfl⟩ := hrest_sing X hX hXU hXA
        exact isHomTo_singleton G B u
    by_cases hYB : ∃ b ∈ B, b ∈ Y
    · obtain ⟨b, hbB, hbY⟩ := hYB
      have hYeq : Y = {b} := by
        have hsing := hB_sing b hbB
        by_contra hne
        exact Finset.disjoint_left.mp (hP_orig_part.2.1 hY_orig hsing hne) hbY
          (Finset.mem_singleton_self b)
      subst hYeq
      exact not_isMixedPair_of_isHomTo_singleton hbB hX_hom
    · push Not at hYB
      refine not_isMixedPair_of_no_edges fun x hx y hy hadj ↦ ?_
      rcases hsep x (hXU hx) y hadj with hyU | hyB
      · exact Finset.disjoint_left.mp hY_disj hy hyU
      · exact hYB y hyB hy
  by_cases hZU : Z ⊆ U
  · by_cases hZA : Z ∈ 𝒜
    · obtain ⟨ℓ, hZℓ⟩ := h𝒜_lay Z hZA
      let nbrs := 𝒜.filter (fun W ↦ ∃ y ∈ W, layer y = ℓ - 1) ∪
        (𝒜.filter (fun W ↦ ∃ y ∈ W, layer y = ℓ) ∪
          𝒜.filter (fun W ↦ ∃ y ∈ W, layer y = ℓ + 1))
      have hsub : G.partitionMixedNeighbors P Z ⊆ nbrs := by
        intro W hW
        rw [_root_.SimpleGraph.mem_partitionMixedNeighbors] at hW
        obtain ⟨hWP, _, hmix⟩ := hW
        have hWU : W ⊆ U := by
          by_contra hWnU
          exact hnot_mix_U_ext Z hZ hZU W hWP hWnU hmix
        have hWA : W ∈ 𝒜 := by
          by_contra hWnA
          exact not_isMixedPair_of_no_edges (hrest_no_edge Z hZA W hWP hWU hWnA) hmix
        obtain ⟨⟨x, hx, y, hy, hadj⟩, _⟩ := hmix
        have hxℓ : layer x = ℓ := hZℓ x (Finset.mem_coe.mp hx)
        have hly := hadj_layer hadj
        have hy_cases : layer y = ℓ - 1 ∨ layer y = ℓ ∨ layer y = ℓ + 1 := by omega
        rcases hy_cases with h1 | h2 | h3
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hWA, y, Finset.mem_coe.mp hy, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hWA, y, Finset.mem_coe.mp hy, h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hWA, y, Finset.mem_coe.mp hy, h3⟩))
      rw [_root_.SimpleGraph.partitionMixedDegree_def]
      calc (G.partitionMixedNeighbors P Z).card
          ≤ nbrs.card := Finset.card_le_card hsub
        _ ≤ (𝒜.filter (fun W ↦ ∃ y ∈ W, layer y = ℓ - 1)).card +
            ((𝒜.filter (fun W ↦ ∃ y ∈ W, layer y = ℓ)).card +
              (𝒜.filter (fun W ↦ ∃ y ∈ W, layer y = ℓ + 1)).card) :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
        _ ≤ N + (N + N) := Nat.add_le_add (h𝒜_cnt _) (Nat.add_le_add (h𝒜_cnt _) (h𝒜_cnt _))
        _ = 3 * N := by omega
        _ ≤ D := hN
    · obtain ⟨u, huU, rfl⟩ := hrest_sing Z hZ hZU hZA
      have hemp : G.partitionMixedNeighbors P {u} = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro W hW
        rw [_root_.SimpleGraph.mem_partitionMixedNeighbors] at hW
        obtain ⟨hWP, _, hmix⟩ := hW
        by_cases hWU : W ⊆ U
        · by_cases hWA : W ∈ 𝒜
          · exact not_isMixedPair_of_no_edges
              (fun x hx y hy hxy ↦ hrest_no_edge W hWA {u} hZ hZU hZA y hy x hx hxy.symm) hmix
          · obtain ⟨v, _, rfl⟩ := hrest_sing W hWP hWU hWA
            obtain ⟨⟨x₁, hx₁, y₁, hy₁, hadj⟩, ⟨x₂, hx₂, y₂, hy₂, hnot⟩⟩ := hmix
            simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx₁ hy₁ hx₂ hy₂
            subst hx₁; subst hy₁; subst hx₂; subst hy₂; exact hnot hadj
        · exact hnot_mix_U_ext {u} hZ hZU W hWP hWU hmix
      rw [_root_.SimpleGraph.partitionMixedDegree_def, hemp, Finset.card_empty]
      exact Nat.zero_le D
  · have hZ_orig : Z ∈ P_orig := (hP_ext Z hZ).resolve_left hZU
    have hsub : G.partitionMixedNeighbors P Z ⊆ G.partitionMixedNeighbors P_orig Z := by
      intro W hW
      rw [_root_.SimpleGraph.mem_partitionMixedNeighbors] at hW ⊢
      obtain ⟨hWP, hWZ, hmix⟩ := hW
      have hWnU : ¬W ⊆ U := fun hWU ↦ hnot_mix_U_ext W hWP hWU Z hZ hZU hmix.symm
      exact ⟨(hP_ext W hWP).resolve_left hWnU, hWZ, hmix⟩
    rw [_root_.SimpleGraph.partitionMixedDegree_def]
    calc (G.partitionMixedNeighbors P Z).card
        ≤ (G.partitionMixedNeighbors P_orig Z).card := Finset.card_le_card hsub
      _ = G.partitionMixedDegree P_orig Z := rfl
      _ ≤ D := G.partitionWidth_le_iff.mp hP_orig_w Z hZ_orig

/-- Compress an active family `𝒜 ⊆ P` of single-layer `B`-homogeneous parts inside `U` (initially
at most `N` per layer) down to at most `2 ^ (3 * w)` parts per layer by merging any two parts in
the same layer that have the exact same adjacency to `B`. -/
private lemma compress_active_parts [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} {layer : V → ℕ} {w D N : ℕ}
    {U B S : Finset V} {P_orig : Finset (Finset V)}
    (hadj_layer : ∀ ⦃u v : V⦄, G.Adj u v → layer u ≤ layer v + 1 ∧ layer v ≤ layer u + 1)
    (hBw : ∀ ℓ : ℕ, (B.filter (fun b ↦ layer b = ℓ)).card ≤ w)
    (hP_orig_part : _root_.SimpleGraph.IsFinsetPartition P_orig)
    (hP_orig_w : G.partitionWidth P_orig ≤ D)
    (hN : 3 * N ≤ D)
    (hsep : ∀ u ∈ U, ∀ v : V, G.Adj u v → v ∈ U ∨ v ∈ B)
    (hdisjUB : Disjoint U B)
    (hB_sing : ∀ b ∈ B, ({b} : Finset V) ∈ P_orig)
    (hP_orig_ext : ∀ Z ∈ P_orig, Disjoint Z U ∨ ∃ u ∈ U, Z = {u})
    (hSU : S ⊆ U) :
    ∀ (k : ℕ) (P 𝒜 : Finset (Finset V)),
      𝒜.card = k →
      _root_.SimpleGraph.IsFinsetPartition P →
      (∀ Z ∈ P, Z ⊆ U ∨ Z ∈ P_orig) →
      (∀ Z ∈ P_orig, Disjoint Z U → Z ∈ P) →
      𝒜 ⊆ P →
      (∀ Z ∈ 𝒜, Z ⊆ S) →
      (∀ Z ∈ 𝒜, ∃ ℓ : ℕ, ∀ x ∈ Z, layer x = ℓ) →
      (∀ Z ∈ 𝒜, IsHomTo G B Z) →
      (∀ ℓ : ℕ, (𝒜.filter (fun Z ↦ ∃ x ∈ Z, layer x = ℓ)).card ≤ N) →
      (∀ Z ∈ P, Z ⊆ U → Z ∉ 𝒜 → ∃ u ∈ U \ S, Z = {u}) →
      (∀ Z₁ ∈ 𝒜, ∀ Z₂ ∈ P, Z₂ ⊆ U → Z₂ ∉ 𝒜 → ∀ x ∈ Z₁, ∀ y ∈ Z₂, ¬G.Adj x y) →
      ∃ (P' 𝒜' : Finset (Finset V)),
        ValidChainIn G D U P P' ∧
        _root_.SimpleGraph.IsFinsetPartition P' ∧
        (∀ Z ∈ P', Z ⊆ U ∨ Z ∈ P_orig) ∧
        (∀ Z ∈ P_orig, Disjoint Z U → Z ∈ P') ∧
        𝒜' ⊆ P' ∧
        (∀ Z ∈ 𝒜', Z ⊆ S) ∧
        (∀ Z ∈ 𝒜', ∃ ℓ : ℕ, ∀ x ∈ Z, layer x = ℓ) ∧
        (∀ Z ∈ 𝒜', IsHomTo G B Z) ∧
        (∀ ℓ : ℕ, (𝒜'.filter (fun Z ↦ ∃ x ∈ Z, layer x = ℓ)).card ≤ 2 ^ (3 * w)) ∧
        (∀ Z ∈ P', Z ⊆ U → Z ∉ 𝒜' → ∃ u ∈ U \ S, Z = {u}) ∧
        (∀ Z₁ ∈ 𝒜', ∀ Z₂ ∈ P', Z₂ ⊆ U → Z₂ ∉ 𝒜' → ∀ x ∈ Z₁, ∀ y ∈ Z₂, ¬G.Adj x y) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro P 𝒜 hk hP hP_ext hP_keep h𝒜_sub h𝒜_S h𝒜_lay h𝒜_hom h𝒜_cnt hrest_s hrest_e
    have h𝒜_U : ∀ Z ∈ 𝒜, Z ⊆ U := fun Z hZ ↦ (h𝒜_S Z hZ).trans hSU
    have hrest_sU : ∀ Z ∈ P, Z ⊆ U → Z ∉ 𝒜 → ∃ u ∈ U, Z = {u} := fun Z hZ hZU hZnA ↦
      let ⟨u, hu, hEq⟩ := hrest_s Z hZ hZU hZnA; ⟨u, (Finset.mem_sdiff.mp hu).1, hEq⟩
    have hwP : G.partitionWidth P ≤ D :=
      partitionWidth_le_of_layered_invariant hadj_layer hP_orig_w hN hsep hdisjUB hB_sing
        hP_orig_ext hP_ext hP_keep h𝒜_sub h𝒜_U h𝒜_lay h𝒜_hom h𝒜_cnt hrest_sU hrest_e hP
        hP_orig_part
    by_cases hdone : ∀ ℓ : ℕ, (𝒜.filter (fun Z ↦ ∃ x ∈ Z, layer x = ℓ)).card ≤ 2 ^ (3 * w)
    · exact ⟨P, 𝒜, validChainIn_refl hP hwP, hP, hP_ext, hP_keep, h𝒜_sub, h𝒜_S, h𝒜_lay, h𝒜_hom,
        hdone, hrest_s, hrest_e⟩
    · push Not at hdone
      obtain ⟨ℓ, hℓ_gt⟩ := hdone
      let 𝒜_ℓ := 𝒜.filter (fun Z ↦ ∃ x ∈ Z, layer x = ℓ)
      let B_ℓ : Finset V := B.filter (fun b ↦ layer b = ℓ - 1 ∨ layer b = ℓ ∨ layer b = ℓ + 1)
      have hBℓ_card : B_ℓ.card ≤ 3 * w := by
        have hsub : B_ℓ ⊆ B.filter (fun b ↦ layer b = ℓ - 1) ∪
            (B.filter (fun b ↦ layer b = ℓ) ∪ B.filter (fun b ↦ layer b = ℓ + 1)) := by
          intro b hb
          simp only [B_ℓ, Finset.mem_filter, Finset.mem_union] at hb ⊢
          rcases hb.2 with h1 | h2 | h3
          · exact Or.inl ⟨hb.1, h1⟩
          · exact Or.inr (Or.inl ⟨hb.1, h2⟩)
          · exact Or.inr (Or.inr ⟨hb.1, h3⟩)
        calc B_ℓ.card
            ≤ (B.filter (fun b ↦ layer b = ℓ - 1) ∪
                (B.filter (fun b ↦ layer b = ℓ) ∪ B.filter (fun b ↦ layer b = ℓ + 1))).card :=
              Finset.card_le_card hsub
          _ ≤ (B.filter (fun b ↦ layer b = ℓ - 1)).card +
              ((B.filter (fun b ↦ layer b = ℓ)).card +
                (B.filter (fun b ↦ layer b = ℓ + 1)).card) :=
            (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
          _ ≤ w + (w + w) := Nat.add_le_add (hBw _) (Nat.add_le_add (hBw _) (hBw _))
          _ = 3 * w := by omega
      let sig (Z : Finset V) : Finset V := B_ℓ.filter (fun b ↦ ∃ x ∈ Z, G.Adj x b)
      have hsig_sub : ∀ Z, sig Z ∈ B_ℓ.powerset := fun Z ↦
        Finset.mem_powerset.mpr (Finset.filter_subset _ _)
      have hlt_card : B_ℓ.powerset.card < 𝒜_ℓ.card := by
        rw [Finset.card_powerset]
        exact (Nat.pow_le_pow_right (by omega) hBℓ_card).trans_lt hℓ_gt
      obtain ⟨Z₁, hZ₁ℓ, Z₂, hZ₂ℓ, hZne, hsig_eq⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt_card (fun Z _ ↦ hsig_sub Z)
      have hZ₁A : Z₁ ∈ 𝒜 := (Finset.mem_filter.mp hZ₁ℓ).1
      have hZ₂A : Z₂ ∈ 𝒜 := (Finset.mem_filter.mp hZ₂ℓ).1
      have hZ₁P : Z₁ ∈ P := h𝒜_sub hZ₁A
      have hZ₂P : Z₂ ∈ P := h𝒜_sub hZ₂A
      have hZ₁lay : ∀ x ∈ Z₁, layer x = ℓ := by
        obtain ⟨ℓ₁, hℓ₁⟩ := h𝒜_lay Z₁ hZ₁A
        obtain ⟨x₀, hx₀, hx₀ℓ⟩ := (Finset.mem_filter.mp hZ₁ℓ).2
        have hEq : ℓ₁ = ℓ := (hℓ₁ x₀ hx₀).symm.trans hx₀ℓ
        subst hEq; exact hℓ₁
      have hZ₂lay : ∀ x ∈ Z₂, layer x = ℓ := by
        obtain ⟨ℓ₂, hℓ₂⟩ := h𝒜_lay Z₂ hZ₂A
        obtain ⟨x₀, hx₀, hx₀ℓ⟩ := (Finset.mem_filter.mp hZ₂ℓ).2
        have hEq : ℓ₂ = ℓ := (hℓ₂ x₀ hx₀).symm.trans hx₀ℓ
        subst hEq; exact hℓ₂
      have hhom12 : IsHomTo G B (Z₁ ∪ Z₂) := by
        intro b hbB
        by_cases hbℓ : b ∈ B_ℓ
        · by_cases h1 : ∃ x ∈ Z₁, G.Adj x b
          · have hb_sig : b ∈ sig Z₁ := Finset.mem_filter.mpr ⟨hbℓ, h1⟩
            have hb_sig2 : b ∈ sig Z₂ := hsig_eq ▸ hb_sig
            have h2 : ∃ x ∈ Z₂, G.Adj x b := (Finset.mem_filter.mp hb_sig2).2
            left; intro x hx
            rcases Finset.mem_union.mp hx with hx1 | hx2
            · rcases h𝒜_hom Z₁ hZ₁A b hbB with hall | hnone
              · exact hall x hx1
              · obtain ⟨x₀, hx₀, hadj⟩ := h1; exact (hnone x₀ hx₀ hadj).elim
            · rcases h𝒜_hom Z₂ hZ₂A b hbB with hall | hnone
              · exact hall x hx2
              · obtain ⟨x₀, hx₀, hadj⟩ := h2; exact (hnone x₀ hx₀ hadj).elim
          · right; intro x hx hadj
            rcases Finset.mem_union.mp hx with hx1 | hx2
            · exact h1 ⟨x, hx1, hadj⟩
            · have hb_sig : b ∈ sig Z₂ := Finset.mem_filter.mpr ⟨hbℓ, x, hx2, hadj⟩
              have hb_sig1 : b ∈ sig Z₁ := hsig_eq.symm ▸ hb_sig
              exact h1 (Finset.mem_filter.mp hb_sig1).2
        · right; intro x hx hadj
          have hxl : layer x = ℓ := by
            rcases Finset.mem_union.mp hx with hx1 | hx2
            · exact hZ₁lay x hx1
            · exact hZ₂lay x hx2
          have hlb := hadj_layer hadj
          exact hbℓ (Finset.mem_filter.mpr ⟨hbB, by omega⟩)
      let P₁ := insert (Z₁ ∪ Z₂) ((P.erase Z₁).erase Z₂)
      let 𝒜₁ := insert (Z₁ ∪ Z₂) ((𝒜.erase Z₁).erase Z₂)
      have hstep : _root_.SimpleGraph.IsContractionStep P P₁ :=
        _root_.SimpleGraph.isContractionStep_insert_erase hZ₁P hZ₂P hZne
      obtain ⟨hP₁_part, _⟩ := hP.of_isContractionStep hstep
      have hS12 : Z₁ ∪ Z₂ ⊆ S := Finset.union_subset (h𝒜_S Z₁ hZ₁A) (h𝒜_S Z₂ hZ₂A)
      have hU12 : Z₁ ∪ Z₂ ⊆ U := hS12.trans hSU
      have hZ12_not_P : Z₁ ∪ Z₂ ∉ (P.erase Z₁).erase Z₂ := by
        intro hm
        have hmP : Z₁ ∪ Z₂ ∈ P := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)
        have hne1 : Z₁ ∪ Z₂ ≠ Z₁ := fun h ↦ by
          obtain ⟨y, hy⟩ := hP.1 Z₂ hZ₂P
          exact Finset.disjoint_left.mp (hP.2.1 hZ₁P hZ₂P hZne)
            (h ▸ Finset.mem_union_right _ hy) hy
        obtain ⟨x, hx⟩ := hP.1 Z₁ hZ₁P
        exact Finset.disjoint_left.mp (hP.2.1 hmP hZ₁P hne1) (Finset.mem_union_left _ hx) hx
      have h𝒜₁_card : 𝒜₁.card < k := by
        have hnotA : Z₁ ∪ Z₂ ∉ (𝒜.erase Z₁).erase Z₂ := fun hm ↦
          hZ12_not_P (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hm,
            Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm),
              h𝒜_sub (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))⟩⟩)
        have h2 : Z₂ ∈ 𝒜.erase Z₁ := Finset.mem_erase.mpr ⟨hZne.symm, hZ₂A⟩
        have hge2 : 2 ≤ 𝒜.card := by
          rw [← Finset.card_pair hZne]
          exact Finset.card_le_card
            (Finset.insert_subset hZ₁A (Finset.singleton_subset_iff.mpr hZ₂A))
        rw [Finset.card_insert_of_notMem hnotA, Finset.card_erase_of_mem h2,
          Finset.card_erase_of_mem hZ₁A]
        omega
      have hP₁_ext : ∀ Z ∈ P₁, Z ⊆ U ∨ Z ∈ P_orig := by
        intro Z hZ
        rcases Finset.mem_insert.mp hZ with rfl | hZ'
        · exact Or.inl hU12
        · exact hP_ext Z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hZ'))
      have hP₁_keep : ∀ Z ∈ P_orig, Disjoint Z U → Z ∈ P₁ := by
        intro Z hZo hd
        have hZP : Z ∈ P := hP_keep Z hZo hd
        have hne1 : Z ≠ Z₁ := fun h ↦ by
          obtain ⟨x, hx⟩ := hP.1 Z₁ hZ₁P
          exact Finset.disjoint_left.mp hd (h ▸ hx) (h𝒜_U Z₁ hZ₁A hx)
        have hne2 : Z ≠ Z₂ := fun h ↦ by
          obtain ⟨x, hx⟩ := hP.1 Z₂ hZ₂P
          exact Finset.disjoint_left.mp hd (h ▸ hx) (h𝒜_U Z₂ hZ₂A hx)
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne2,
          Finset.mem_erase.mpr ⟨hne1, hZP⟩⟩)
      have h𝒜₁_sub : 𝒜₁ ⊆ P₁ := by
        intro Z hZ
        rcases Finset.mem_insert.mp hZ with rfl | hZ'
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hZ',
            Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hZ'),
              h𝒜_sub (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hZ'))⟩⟩)
      have h𝒜₁_S : ∀ Z ∈ 𝒜₁, Z ⊆ S := by
        intro Z hZ
        rcases Finset.mem_insert.mp hZ with rfl | hZ'
        · exact hS12
        · exact h𝒜_S Z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hZ'))
      have h𝒜₁_U : ∀ Z ∈ 𝒜₁, Z ⊆ U := fun Z hZ ↦ (h𝒜₁_S Z hZ).trans hSU
      have h𝒜₁_lay : ∀ Z ∈ 𝒜₁, ∃ ℓ' : ℕ, ∀ x ∈ Z, layer x = ℓ' := by
        intro Z hZ
        rcases Finset.mem_insert.mp hZ with rfl | hZ'
        · exact ⟨ℓ, fun x hx ↦ (Finset.mem_union.mp hx).elim (hZ₁lay x) (hZ₂lay x)⟩
        · exact h𝒜_lay Z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hZ'))
      have h𝒜₁_hom : ∀ Z ∈ 𝒜₁, IsHomTo G B Z := by
        intro Z hZ
        rcases Finset.mem_insert.mp hZ with rfl | hZ'
        · exact hhom12
        · exact h𝒜_hom Z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hZ'))
      have h𝒜₁_cnt : ∀ ℓ' : ℕ, (𝒜₁.filter (fun Z ↦ ∃ x ∈ Z, layer x = ℓ')).card ≤ N := by
        intro ℓ'
        by_cases hll : ℓ' = ℓ
        · subst hll
          have hsub : 𝒜₁.filter (fun Z ↦ ∃ x ∈ Z, layer x = ℓ') ⊆
              insert (Z₁ ∪ Z₂)
                (((𝒜.filter (fun Z ↦ ∃ x ∈ Z, layer x = ℓ')).erase Z₁).erase Z₂) := by
            intro Z hZ
            obtain ⟨hZA1, hZex⟩ := Finset.mem_filter.mp hZ
            rcases Finset.mem_insert.mp hZA1 with rfl | hZ'
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hZ',
                Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hZ'),
                  Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hZ'),
                    hZex⟩⟩⟩)
          have hcard_le : (insert (Z₁ ∪ Z₂)
              (((𝒜.filter (fun Z ↦ ∃ x ∈ Z, layer x = ℓ')).erase Z₁).erase Z₂)).card ≤
              (𝒜.filter (fun Z ↦ ∃ x ∈ Z, layer x = ℓ')).card := by
            have h1 : Z₁ ∈ 𝒜.filter (fun Z ↦ ∃ x ∈ Z, layer x = ℓ') := hZ₁ℓ
            have h2 : Z₂ ∈ (𝒜.filter (fun Z ↦ ∃ x ∈ Z, layer x = ℓ')).erase Z₁ :=
              Finset.mem_erase.mpr ⟨hZne.symm, hZ₂ℓ⟩
            have hge : 2 ≤ (𝒜.filter (fun Z ↦ ∃ x ∈ Z, layer x = ℓ')).card := by
              rw [← Finset.card_pair hZne]
              exact Finset.card_le_card
                (Finset.insert_subset h1 (Finset.singleton_subset_iff.mpr hZ₂ℓ))
            calc (insert (Z₁ ∪ Z₂)
                    (((𝒜.filter (fun Z ↦ ∃ x ∈ Z, layer x = ℓ')).erase Z₁).erase Z₂)).card
                ≤ (((𝒜.filter (fun Z ↦ ∃ x ∈ Z, layer x = ℓ')).erase Z₁).erase Z₂).card + 1 :=
                  Finset.card_insert_le _ _
              _ ≤ (𝒜.filter (fun Z ↦ ∃ x ∈ Z, layer x = ℓ')).card := by
                rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1]; omega
          exact (Finset.card_le_card hsub).trans (hcard_le.trans (h𝒜_cnt ℓ'))
        · have hsub : 𝒜₁.filter (fun Z ↦ ∃ x ∈ Z, layer x = ℓ') ⊆
              𝒜.filter (fun Z ↦ ∃ x ∈ Z, layer x = ℓ') := by
            intro Z hZ
            obtain ⟨hZA1, ⟨x, hxZ, hxℓ'⟩⟩ := Finset.mem_filter.mp hZ
            rcases Finset.mem_insert.mp hZA1 with rfl | hZ'
            · exfalso
              have hxℓ : layer x = ℓ := (Finset.mem_union.mp hxZ).elim (hZ₁lay x) (hZ₂lay x)
              exact hll (hxℓ'.symm.trans hxℓ)
            · exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hZ'),
                x, hxZ, hxℓ'⟩
          exact (Finset.card_le_card hsub).trans (h𝒜_cnt ℓ')
      have hrest₁_s : ∀ Z ∈ P₁, Z ⊆ U → Z ∉ 𝒜₁ → ∃ u ∈ U \ S, Z = {u} := by
        intro Z hZ hZU hZnA
        rcases Finset.mem_insert.mp hZ with rfl | hZ'
        · exact (hZnA (Finset.mem_insert_self _ _)).elim
        · have hZP : Z ∈ P := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hZ')
          have hZnA0 : Z ∉ 𝒜 := fun hZA ↦ hZnA (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hZ',
              Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hZ'), hZA⟩⟩))
          exact hrest_s Z hZP hZU hZnA0
      have hrest₁_e : ∀ W₁ ∈ 𝒜₁, ∀ W₂ ∈ P₁, W₂ ⊆ U → W₂ ∉ 𝒜₁ →
          ∀ x ∈ W₁, ∀ y ∈ W₂, ¬G.Adj x y := by
        intro W₁ hW₁ W₂ hW₂ hW₂U hW₂nA x hx y hy
        rcases Finset.mem_insert.mp hW₂ with rfl | hW₂'
        · exact (hW₂nA (Finset.mem_insert_self _ _)).elim
        · have hW₂P : W₂ ∈ P := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hW₂')
          have hW₂nA0 : W₂ ∉ 𝒜 := fun hA ↦ hW₂nA (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hW₂',
              Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hW₂'), hA⟩⟩))
          rcases Finset.mem_insert.mp hW₁ with rfl | hW₁'
          · rcases Finset.mem_union.mp hx with hx1 | hx2
            · exact hrest_e Z₁ hZ₁A W₂ hW₂P hW₂U hW₂nA0 x hx1 y hy
            · exact hrest_e Z₂ hZ₂A W₂ hW₂P hW₂U hW₂nA0 x hx2 y hy
          · exact hrest_e W₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hW₁'))
              W₂ hW₂P hW₂U hW₂nA0 x hx y hy
      have hwP₁ : G.partitionWidth P₁ ≤ D :=
        partitionWidth_le_of_layered_invariant hadj_layer hP_orig_w hN hsep hdisjUB hB_sing
          hP_orig_ext hP₁_ext hP₁_keep h𝒜₁_sub h𝒜₁_U h𝒜₁_lay h𝒜₁_hom h𝒜₁_cnt
          (fun Z hZ hZU hZnA ↦ let ⟨u, hu, hEq⟩ := hrest₁_s Z hZ hZU hZnA
            ⟨u, (Finset.mem_sdiff.mp hu).1, hEq⟩)
          hrest₁_e hP₁_part hP_orig_part
      have hvc_step : ValidChainIn G D U P P₁ :=
        validChainIn_step hP hstep hwP hwP₁ (fun Z hZ hZnP ↦ by
          rcases Finset.mem_insert.mp hZ with rfl | hZ'
          · exact hU12
          · exact (hZnP (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hZ'))).elim)
      obtain ⟨P', 𝒜', hvc', rest⟩ :=
        ih 𝒜₁.card h𝒜₁_card P₁ 𝒜₁ rfl hP₁_part hP₁_ext hP₁_keep h𝒜₁_sub h𝒜₁_S h𝒜₁_lay
          h𝒜₁_hom h𝒜₁_cnt hrest₁_s hrest₁_e
      exact ⟨P', 𝒜', validChainIn_trans hvc_step hvc', rest⟩

/-- Bottom-up contraction of every forgotten vertex `u ∈ T.union \ T.rootBag` into at most
`2 ^ (3 * w)` single-layer `B`-homogeneous parts per layer, keeping every vertex outside
`T.union \ T.rootBag` completely untouched. -/
private lemma contract_roseTree [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} {layer : V → ℕ} {w : ℕ}
    (hadj_layer : ∀ ⦃u v : V⦄, G.Adj u v → layer u ≤ layer v + 1 ∧ layer v ≤ layer u + 1) :
    ∀ (sz : ℕ) (T : BagRoseTree (Finset V)),
      T.size = sz →
      T.IsTreeDecomp G →
      T.AllNodes (fun B ↦ ∀ ℓ : ℕ, (B.filter (fun b ↦ layer b = ℓ)).card ≤ w) →
      (∀ u ∈ T.union \ T.rootBag, ∀ v : V, G.Adj u v → v ∈ T.union) →
      let D := 3 * (2 * 2 ^ (3 * w) + w)
      ∀ P₀ : Finset (Finset V),
        _root_.SimpleGraph.IsFinsetPartition P₀ →
        G.partitionWidth P₀ ≤ D →
        (∀ u ∈ T.union \ T.rootBag, ({u} : Finset V) ∈ P₀) →
        (∀ b ∈ T.rootBag, ({b} : Finset V) ∈ P₀) →
        (∀ Z ∈ P₀, Disjoint Z (T.union \ T.rootBag) ∨ ∃ u ∈ T.union \ T.rootBag, Z = {u}) →
        ∃ P_end : Finset (Finset V),
          ValidChainIn G D (T.union \ T.rootBag) P₀ P_end ∧
          _root_.SimpleGraph.IsFinsetPartition P_end ∧
          G.partitionWidth P_end ≤ D ∧
          (∀ Z ∈ P_end, Z ⊆ T.union \ T.rootBag ∨ Z ∈ P₀) ∧
          (∀ Z ∈ P₀, Disjoint Z (T.union \ T.rootBag) → Z ∈ P_end) ∧
          (∀ Z ∈ P_end, Z ⊆ T.union \ T.rootBag → ∃ ℓ : ℕ, ∀ x ∈ Z, layer x = ℓ) ∧
          (∀ Z ∈ P_end, Z ⊆ T.union \ T.rootBag → IsHomTo G T.rootBag Z) ∧
          (∀ ℓ : ℕ, (P_end.filter (fun Z ↦ Z ⊆ T.union \ T.rootBag ∧
            ∃ x ∈ Z, layer x = ℓ)).card ≤ 2 ^ (3 * w)) := by
  classical
  intro sz
  induction sz using Nat.strong_induction_on with
  | ind sz ihT =>
    intro T hsz hvalid hw hsep_ext D P₀ hP₀ hP₀_w hU_sing hB_sing hP₀_ext
    rcases T with ⟨B, cs⟩
    let U : Finset V := (BagRoseTree.node B cs).union \ B
    have hmem_foldr : ∀ (l : List (BagRoseTree (Finset V))) (x : V),
        x ∈ l.foldr (fun c acc ↦ c.union ∪ acc) ∅ ↔ ∃ c ∈ l, x ∈ c.union := by
      intro l x; induction l with | nil => simp | cons c r ih => simp [ih]
    have hU_eq : ∀ x : V, x ∈ U ↔ (∃ c ∈ cs, x ∈ c.union) ∧ x ∉ B := fun x ↦ by
      simp only [U, BagRoseTree.union_node, Finset.mem_sdiff, Finset.mem_union, hmem_foldr]
      tauto
    have hdisjUB : Disjoint U B := Finset.sdiff_disjoint
    have hsepU : ∀ u ∈ U, ∀ v : V, G.Adj u v → v ∈ U ∨ v ∈ B := fun u hu v huv ↦ by
      have hv := hsep_ext u hu v huv
      by_cases hvB : v ∈ B
      · exact Or.inr hvB
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨hv, hvB⟩)
    rw [BagRoseTree.isTreeDecomp_node_iff] at hvalid
    rw [BagRoseTree.allNodes_node_iff] at hw
    obtain ⟨hcs_val, hcs_sep, hcs_inter, hcs_disj⟩ := hvalid
    obtain ⟨hBw, hcs_w⟩ := hw
    have hprefix : ∀ (k : ℕ) (hk : k ≤ cs.length),
        let proc : Finset V := ((cs.take k).foldr (fun c acc ↦ c.union ∪ acc) ∅) \ B
        ∃ (P : Finset (Finset V)) (𝒜 : Finset (Finset V)),
          ValidChainIn G D U P₀ P ∧
          _root_.SimpleGraph.IsFinsetPartition P ∧
          G.partitionWidth P ≤ D ∧
          (∀ Z ∈ P, Z ⊆ U ∨ Z ∈ P₀) ∧
          (∀ Z ∈ P₀, Disjoint Z U → Z ∈ P) ∧
          𝒜 ⊆ P ∧
          (∀ Z ∈ 𝒜, Z ⊆ proc) ∧
          (∀ Z ∈ P, Z ⊆ U → Z ∉ 𝒜 → ∃ u ∈ U \ proc, Z = {u}) ∧
          (∀ Z ∈ 𝒜, ∃ ℓ : ℕ, ∀ x ∈ Z, layer x = ℓ) ∧
          (∀ Z ∈ 𝒜, IsHomTo G B Z) ∧
          (∀ ℓ : ℕ, (𝒜.filter (fun Z ↦ ∃ x ∈ Z, layer x = ℓ)).card ≤ 2 ^ (3 * w)) := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨P₀, ∅, validChainIn_refl hP₀ hP₀_w, hP₀, hP₀_w, fun _ h ↦ Or.inr h,
          fun _ h _ ↦ h, Finset.empty_subset _, fun _ h ↦ (Finset.notMem_empty _ h).elim,
          ?_, fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ h ↦ (Finset.notMem_empty _ h).elim,
          fun _ ↦ by simp⟩
        intro Z hZ hZU _
        rcases hP₀_ext Z hZ with hd | ⟨u, hu, rfl⟩
        · obtain ⟨x, hx⟩ := hP₀.1 Z hZ
          exact (Finset.disjoint_left.mp hd hx (hZU hx)).elim
        · exact ⟨u, Finset.mem_sdiff.mpr ⟨hu, by simp⟩, rfl⟩
      | succ k ih =>
        intro hk
        have hklt : k < cs.length := Nat.lt_of_succ_le hk
        obtain ⟨P₁, 𝒜₁, hvc₁, hP₁, hP₁_w, hP₁_ext, hP₁_keep, h𝒜₁_sub, h𝒜₁_proc, hrest₁,
          h𝒜₁_lay, h𝒜₁_hom, h𝒜₁_cnt⟩ := ih (Nat.le_of_lt hklt)
        let c := cs[k]
        have hc_mem : c ∈ cs := List.getElem_mem hklt
        let proc₁ : Finset V := ((cs.take k).foldr (fun t acc ↦ t.union ∪ acc) ∅) \ B
        let proc₂ : Finset V := ((cs.take (k + 1)).foldr (fun t acc ↦ t.union ∪ acc) ∅) \ B
        have hproc₂_eq : proc₂ = proc₁ ∪ (c.union \ B) := by
          ext x
          simp only [proc₂, proc₁, Finset.mem_union, Finset.mem_sdiff, hmem_foldr,
            List.take_succ_eq_append_getElem hklt, List.mem_append, List.mem_singleton]
          constructor
          · rintro ⟨⟨t, ht | rfl, hx⟩, hnB⟩
            · exact Or.inl ⟨⟨t, ht, hx⟩, hnB⟩
            · exact Or.inr ⟨hx, hnB⟩
          · rintro (⟨⟨t, ht, hx⟩, hnB⟩ | ⟨hx, hnB⟩)
            · exact ⟨⟨t, Or.inl ht, hx⟩, hnB⟩
            · exact ⟨⟨c, Or.inr rfl, hx⟩, hnB⟩
        have hproc₁_sub_U : proc₁ ⊆ U := by
          intro x hx
          obtain ⟨hxt, hnB⟩ := Finset.mem_sdiff.mp hx
          obtain ⟨t, ht, hxt'⟩ := (hmem_foldr _ x).mp hxt
          exact (hU_eq x).mpr ⟨⟨t, List.mem_of_mem_take ht, hxt'⟩, hnB⟩
        have hdisj_proc : Disjoint proc₁ (c.union \ B) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          obtain ⟨hx_take, hnB⟩ := Finset.mem_sdiff.mp hx1
          obtain ⟨t, ht_take, hxt⟩ := (hmem_foldr _ x).mp hx_take
          obtain ⟨i, hi_len, rfl⟩ := List.mem_iff_getElem.mp ht_take
          have hi_lt : i < k := by
            have := hi_len; rw [List.length_take] at this; omega
          have hi_cs : i < cs.length := hi_lt.trans hklt
          have ht_eq : (cs.take k)[i] = cs[i] := List.getElem_take
          rw [ht_eq] at hxt
          have hne : (⟨i, hi_cs⟩ : Fin cs.length) ≠ ⟨k, hklt⟩ := by
            intro h; have h' : i = k := congrArg Fin.val h; omega
          exact Finset.disjoint_left.mp (hcs_disj ⟨i, hi_cs⟩ ⟨k, hklt⟩ hne)
            (Finset.mem_sdiff.mpr ⟨hxt, hnB⟩) hx2
        have hcU_sub : c.union \ B ⊆ U := fun x hx ↦
          (hU_eq x).mpr ⟨⟨c, hc_mem, (Finset.mem_sdiff.mp hx).1⟩, (Finset.mem_sdiff.mp hx).2⟩
        have hUc_sub : c.union \ c.rootBag ⊆ c.union \ B := by
          intro x hx
          obtain ⟨hxc, hxnR⟩ := Finset.mem_sdiff.mp hx
          exact Finset.mem_sdiff.mpr ⟨hxc, fun hxB ↦
            hxnR (hcs_inter c hc_mem (Finset.mem_inter.mpr ⟨hxc, hxB⟩))⟩
        have hUc_sub_U : c.union \ c.rootBag ⊆ U := hUc_sub.trans hcU_sub
        have hsep_c : ∀ u ∈ c.union \ c.rootBag, ∀ v : V, G.Adj u v → v ∈ c.union :=
          fun u hu v huv ↦ hcs_sep c hc_mem u (hUc_sub hu) v huv
        have hP₁_sing_of_c : ∀ x ∈ c.union \ B, ({x} : Finset V) ∈ P₁ := by
          intro x hx
          have hxU : x ∈ U := hcU_sub hx
          obtain ⟨Z, hZP₁, hxZ⟩ := Finset.mem_biUnion.mp (hP₁.2.2 ▸ Finset.mem_univ x)
          by_cases hZA : Z ∈ 𝒜₁
          · exact (Finset.disjoint_left.mp hdisj_proc (h𝒜₁_proc Z hZA hxZ) hx).elim
          · by_cases hZU : Z ⊆ U
            · obtain ⟨u, _, rfl⟩ := hrest₁ Z hZP₁ hZU hZA
              rw [Finset.mem_singleton.mp hxZ]; exact hZP₁
            · have hZo : Z ∈ P₀ := (hP₁_ext Z hZP₁).resolve_left hZU
              rcases hP₀_ext Z hZo with hd | ⟨u, hu, rfl⟩
              · exact (Finset.disjoint_left.mp hd hxZ hxU).elim
              · exact (hZU (Finset.singleton_subset_iff.mpr hu)).elim
        have hP₁_c_sing : ∀ u ∈ c.union \ c.rootBag, ({u} : Finset V) ∈ P₁ :=
          fun u hu ↦ hP₁_sing_of_c u (hUc_sub hu)
        have hP₁_cB_sing : ∀ b ∈ c.rootBag, ({b} : Finset V) ∈ P₁ := by
          intro b hb
          by_cases hbB : b ∈ B
          · exact hP₁_keep {b} (hB_sing b hbB)
              (Finset.disjoint_singleton_left.mpr (Finset.disjoint_right.mp hdisjUB hbB))
          · exact hP₁_sing_of_c b
              (Finset.mem_sdiff.mpr ⟨BagRoseTree.rootBag_subset_union c hb, hbB⟩)
        have hP₁_c_ext : ∀ Z ∈ P₁, Disjoint Z (c.union \ c.rootBag) ∨
            ∃ u ∈ c.union \ c.rootBag, Z = {u} := by
          intro Z hZ
          by_cases hdisj : Disjoint Z (c.union \ c.rootBag)
          · exact Or.inl hdisj
          · rw [Finset.not_disjoint_iff] at hdisj
            obtain ⟨u, huZ, huUc⟩ := hdisj
            have hsing : ({u} : Finset V) ∈ P₁ := hP₁_c_sing u huUc
            have hZeq : Z = {u} := by
              by_contra hne
              exact Finset.disjoint_left.mp (hP₁.2.1 hZ hsing hne) huZ (Finset.mem_singleton_self u)
            exact Or.inr ⟨u, huUc, hZeq⟩
        have h_c_sz : c.size < sz := hsz ▸ BagRoseTree.size_lt_of_mem_children hc_mem
        obtain ⟨P₂, hvc_c, hP₂, hP₂_w, hP₂_ext, hP₂_keep, hP₂_lay, hP₂_hom, hP₂_cnt⟩ :=
          ihT c.size h_c_sz c rfl (hcs_val c hc_mem) (hcs_w c hc_mem) hsep_c P₁ hP₁ hP₁_w
            hP₁_c_sing hP₁_cB_sing hP₁_c_ext
        -- Define `𝒜₂ := 𝒜₁ ∪ {parts in P₂ inside c.union \ B}`
        let 𝒞 : Finset (Finset V) := P₂.filter (fun Z ↦ Z ⊆ c.union \ B)
        let 𝒜₂ : Finset (Finset V) := 𝒜₁ ∪ 𝒞
        have h𝒜₁_in_P₂ : 𝒜₁ ⊆ P₂ := fun Z hZ ↦
          hP₂_keep Z (h𝒜₁_sub hZ) (Finset.disjoint_of_subset_left (h𝒜₁_proc Z hZ)
            (Finset.disjoint_of_subset_right hUc_sub hdisj_proc))
        have h𝒜₂_sub : 𝒜₂ ⊆ P₂ := Finset.union_subset h𝒜₁_in_P₂ (Finset.filter_subset _ _)
        have h𝒜₂_proc₂ : ∀ Z ∈ 𝒜₂, Z ⊆ proc₂ := by
          intro Z hZ
          rw [hproc₂_eq]
          rcases Finset.mem_union.mp hZ with h1 | h2
          · exact (h𝒜₁_proc Z h1).trans Finset.subset_union_left
          · exact (Finset.mem_filter.mp h2).2.trans Finset.subset_union_right
        have h𝒜₂_U : ∀ Z ∈ 𝒜₂, Z ⊆ U := fun Z hZ ↦ by
          have := h𝒜₂_proc₂ Z hZ
          rw [hproc₂_eq] at this
          exact this.trans (Finset.union_subset hproc₁_sub_U hcU_sub)
        have h𝒞_split : ∀ Z ∈ 𝒞, Z ⊆ c.union \ c.rootBag ∨
            ∃ b ∈ c.rootBag \ B, Z = {b} := by
          intro Z hZ
          obtain ⟨hZP₂, hZcB⟩ := Finset.mem_filter.mp hZ
          rcases hP₂_ext Z hZP₂ with hUc | hZP₁
          · exact Or.inl hUc
          · obtain ⟨x, hxZ⟩ := hP₂.1 Z hZP₂
            have hxcB : x ∈ c.union \ B := hZcB hxZ
            have hsing := hP₁_sing_of_c x hxcB
            have hZeq : Z = {x} := by
              by_contra hne
              exact Finset.disjoint_left.mp (hP₁.2.1 hZP₁ hsing hne) hxZ
                (Finset.mem_singleton_self x)
            subst hZeq
            by_cases hxR : x ∈ c.rootBag
            · exact Or.inr ⟨x, Finset.mem_sdiff.mpr ⟨hxR, (Finset.mem_sdiff.mp hxcB).2⟩, rfl⟩
            · exact Or.inl (Finset.singleton_subset_iff.mpr
                (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hxcB).1, hxR⟩))
        have h𝒜₂_lay : ∀ Z ∈ 𝒜₂, ∃ ℓ : ℕ, ∀ x ∈ Z, layer x = ℓ := by
          intro Z hZ
          rcases Finset.mem_union.mp hZ with h1 | h2
          · exact h𝒜₁_lay Z h1
          · rcases h𝒞_split Z h2 with hUc | ⟨b, _, rfl⟩
            · exact hP₂_lay Z (Finset.mem_filter.mp h2).1 hUc
            · exact ⟨layer b, fun x hx ↦ by rw [Finset.mem_singleton.mp hx]⟩
        have h𝒜₂_hom : ∀ Z ∈ 𝒜₂, IsHomTo G B Z := by
          intro Z hZ
          rcases Finset.mem_union.mp hZ with h1 | h2
          · exact h𝒜₁_hom Z h1
          · rcases h𝒞_split Z h2 with hUc | ⟨b, _, rfl⟩
            · intro b hbB
              by_cases hbR : b ∈ c.rootBag
              · exact hP₂_hom Z (Finset.mem_filter.mp h2).1 hUc b hbR
              · right; intro x hxZ hadj
                have hbv : b ∈ c.union := hsep_c x (hUc hxZ) b hadj
                exact hbR (hcs_inter c hc_mem (Finset.mem_inter.mpr ⟨hbv, hbB⟩))
            · exact isHomTo_singleton G B b
        have h𝒜₂_cnt : ∀ ℓ : ℕ,
            (𝒜₂.filter (fun Z ↦ ∃ x ∈ Z, layer x = ℓ)).card ≤ 2 * 2 ^ (3 * w) + w := by
          intro ℓ
          have hsub : 𝒜₂.filter (fun Z ↦ ∃ x ∈ Z, layer x = ℓ) ⊆
              𝒜₁.filter (fun Z ↦ ∃ x ∈ Z, layer x = ℓ) ∪
              (P₂.filter (fun Z ↦ Z ⊆ c.union \ c.rootBag ∧ ∃ x ∈ Z, layer x = ℓ) ∪
                (c.rootBag.filter (fun b ↦ layer b = ℓ)).image (fun b ↦ ({b} : Finset V))) := by
            intro Z hZ
            obtain ⟨hZA₂, hZℓ⟩ := Finset.mem_filter.mp hZ
            rcases Finset.mem_union.mp hZA₂ with h1 | h2
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, hZℓ⟩)
            · rcases h𝒞_split Z h2 with hUc | ⟨b, hb, rfl⟩
              · exact Finset.mem_union_right _ (Finset.mem_union_left _
                  (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h2).1, hUc, hZℓ⟩))
              · obtain ⟨x, hx, hxℓ⟩ := hZℓ
                rw [Finset.mem_singleton.mp hx] at hxℓ
                exact Finset.mem_union_right _ (Finset.mem_union_right _
                  (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
                    ⟨(Finset.mem_sdiff.mp hb).1, hxℓ⟩)))
          have hcBw : (c.rootBag.filter (fun b ↦ layer b = ℓ)).card ≤ w :=
            (hcs_w c hc_mem).root ℓ
          calc (𝒜₂.filter (fun Z ↦ ∃ x ∈ Z, layer x = ℓ)).card
              ≤ (𝒜₁.filter (fun Z ↦ ∃ x ∈ Z, layer x = ℓ)).card +
                ((P₂.filter (fun Z ↦ Z ⊆ c.union \ c.rootBag ∧ ∃ x ∈ Z, layer x = ℓ)).card +
                  ((c.rootBag.filter (fun b ↦ layer b = ℓ)).image
                    (fun b ↦ ({b} : Finset V))).card) :=
                (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
                  (Nat.add_le_add_left (Finset.card_union_le _ _) _))
            _ ≤ 2 ^ (3 * w) + (2 ^ (3 * w) + w) :=
                Nat.add_le_add (h𝒜₁_cnt ℓ) (Nat.add_le_add (hP₂_cnt ℓ)
                  (Finset.card_image_le.trans hcBw))
            _ = 2 * 2 ^ (3 * w) + w := by omega
        have hP₂_extU : ∀ Z ∈ P₂, Z ⊆ U ∨ Z ∈ P₀ := by
          intro Z hZ
          rcases hP₂_ext Z hZ with hUc | hZP₁
          · exact Or.inl (hUc.trans hUc_sub_U)
          · exact hP₁_ext Z hZP₁
        have hP₂_keepU : ∀ Z ∈ P₀, Disjoint Z U → Z ∈ P₂ := fun Z hZo hd ↦
          hP₂_keep Z (hP₁_keep Z hZo hd) (Finset.disjoint_of_subset_right hUc_sub_U hd)
        have hrest₂ : ∀ Z ∈ P₂, Z ⊆ U → Z ∉ 𝒜₂ → ∃ u ∈ U \ proc₂, Z = {u} := by
          intro Z hZ hZU hZnA₂
          have hZnA₁ : Z ∉ 𝒜₁ := fun h ↦ hZnA₂ (Finset.mem_union_left _ h)
          have hZn𝒞 : Z ∉ 𝒞 := fun h ↦ hZnA₂ (Finset.mem_union_right _ h)
          have hZP₁ : Z ∈ P₁ := by
            rcases hP₂_ext Z hZ with hUc | hZP₁
            · exact (hZn𝒞 (Finset.mem_filter.mpr ⟨hZ, hUc.trans hUc_sub⟩)).elim
            · exact hZP₁
          obtain ⟨u, hu, rfl⟩ := hrest₁ Z hZP₁ hZU hZnA₁
          obtain ⟨huU, hunp₁⟩ := Finset.mem_sdiff.mp hu
          refine ⟨u, Finset.mem_sdiff.mpr ⟨huU, fun hup₂ ↦ ?_⟩, rfl⟩
          rw [hproc₂_eq] at hup₂
          rcases Finset.mem_union.mp hup₂ with hp1 | huc
          · exact hunp₁ hp1
          · exact hZn𝒞 (Finset.mem_filter.mpr ⟨hZ, Finset.singleton_subset_iff.mpr huc⟩)
        have hrest₂_no_edge : ∀ Z₁ ∈ 𝒜₂, ∀ Z₂ ∈ P₂, Z₂ ⊆ U → Z₂ ∉ 𝒜₂ →
            ∀ x ∈ Z₁, ∀ y ∈ Z₂, ¬G.Adj x y := by
          intro Z₁ hZ₁ Z₂ hZ₂ hZ₂U hZ₂nA x hx y hy hadj
          obtain ⟨u, hu, hZ₂eq⟩ := hrest₂ Z₂ hZ₂ hZ₂U hZ₂nA
          subst hZ₂eq; rw [Finset.mem_singleton.mp hy] at hadj
          obtain ⟨huU, hunp₂⟩ := Finset.mem_sdiff.mp hu
          have hx_p₂ : x ∈ proc₂ := h𝒜₂_proc₂ Z₁ hZ₁ hx
          obtain ⟨hxt, hxnB⟩ := Finset.mem_sdiff.mp hx_p₂
          obtain ⟨t, ht_take, hxt'⟩ := (hmem_foldr _ x).mp hxt
          have ht_cs : t ∈ cs := List.mem_of_mem_take ht_take
          have hu_t : u ∈ t.union := hcs_sep t ht_cs x (Finset.mem_sdiff.mpr ⟨hxt', hxnB⟩) u hadj
          have hunB : u ∉ B := (hU_eq u).mp huU |>.2
          exact hunp₂ (Finset.mem_sdiff.mpr ⟨(hmem_foldr _ u).mpr ⟨t, ht_take, hu_t⟩, hunB⟩)
        have hproc₂_sub_U : proc₂ ⊆ U := by
          rw [hproc₂_eq]
          exact Finset.union_subset hproc₁_sub_U hcU_sub
        obtain ⟨P₃, 𝒜₃, hvc_comp, hP₃, hP₃_ext, hP₃_keep, h𝒜₃_sub, h𝒜₃_proc₂, h𝒜₃_lay, h𝒜₃_hom,
          h𝒜₃_cnt, hrest₃_s, hrest₃_e⟩ :=
          compress_active_parts hadj_layer hBw hP₀ hP₀_w (le_refl D) hsepU hdisjUB hB_sing hP₀_ext
            hproc₂_sub_U 𝒜₂.card P₂ 𝒜₂ rfl hP₂ hP₂_extU hP₂_keepU h𝒜₂_sub h𝒜₂_proc₂ h𝒜₂_lay
            h𝒜₂_hom h𝒜₂_cnt hrest₂ hrest₂_no_edge
        have hvc_all : ValidChainIn G D U P₀ P₃ :=
          validChainIn_trans hvc₁
            (validChainIn_trans (validChainIn_mono hUc_sub_U hvc_c) hvc_comp)
        have hP₃_w : G.partitionWidth P₃ ≤ D :=
          partitionWidth_le_of_layered_invariant hadj_layer hP₀_w
            (by dsimp [D]; omega) hsepU hdisjUB hB_sing hP₀_ext hP₃_ext hP₃_keep h𝒜₃_sub
            (fun Z hZ ↦ (h𝒜₃_proc₂ Z hZ).trans hproc₂_sub_U)
            h𝒜₃_lay h𝒜₃_hom h𝒜₃_cnt
            (fun Z hZ hZU hZnA ↦ let ⟨u, hu, hEq⟩ := hrest₃_s Z hZ hZU hZnA
              ⟨u, (Finset.mem_sdiff.mp hu).1, hEq⟩)
            hrest₃_e hP₃ hP₀
        exact ⟨P₃, 𝒜₃, hvc_all, hP₃, hP₃_w, hP₃_ext, hP₃_keep, h𝒜₃_sub, h𝒜₃_proc₂, hrest₃_s,
          h𝒜₃_lay, h𝒜₃_hom, h𝒜₃_cnt⟩
    obtain ⟨P_end, 𝒜_end, hvc, hP_end, hP_end_w, hP_end_ext, hP_end_keep, h𝒜_sub, _, hrest,
      h𝒜_lay, h𝒜_hom, h𝒜_cnt⟩ := hprefix cs.length le_rfl
    have hproc_full : ((cs.take cs.length).foldr (fun c acc ↦ c.union ∪ acc) ∅) \ B = U := by
      rw [List.take_length]; ext x; rw [hU_eq]; simp [hmem_foldr]
    have hZ_mem_𝒜 : ∀ Z ∈ P_end, Z ⊆ U → Z ∈ 𝒜_end := by
      intro Z hZ hZU
      by_contra hZnA
      obtain ⟨u, hu, _⟩ := hrest Z hZ hZU hZnA
      rw [hproc_full, Finset.sdiff_self] at hu
      exact Finset.notMem_empty u hu
    refine ⟨P_end, hvc, hP_end, hP_end_w, hP_end_ext, hP_end_keep,
      fun Z hZ hZU ↦ h𝒜_lay Z (hZ_mem_𝒜 Z hZ hZU),
      fun Z hZ hZU ↦ h𝒜_hom Z (hZ_mem_𝒜 Z hZ hZU), fun ℓ ↦ ?_⟩
    have hsub : P_end.filter (fun Z ↦ Z ⊆ U ∧ ∃ x ∈ Z, layer x = ℓ) ⊆
        𝒜_end.filter (fun Z ↦ ∃ x ∈ Z, layer x = ℓ) := by
      intro Z hZ
      obtain ⟨hZP, hZU, hZℓ⟩ := Finset.mem_filter.mp hZ
      exact Finset.mem_filter.mpr ⟨hZ_mem_𝒜 Z hZP hZU, hZℓ⟩
    exact (Finset.card_le_card hsub).trans (h𝒜_cnt ℓ)

/-- Sweep-merge a partition whose parts are single-layer (with at most `K` parts per layer)
into at most one part while keeping partition width at most `D` (where `3 * K + 1 ≤ D`). -/
private lemma sweep_by_layer [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} {layer : V → ℕ} {K D : ℕ}
    (hadj_layer : ∀ ⦃u v : V⦄, G.Adj u v → layer u ≤ layer v + 1 ∧ layer v ≤ layer u + 1)
    (hKD : 3 * K + 1 ≤ D) :
    ∀ (k : ℕ) (P : Finset (Finset V)) (ℓ₀ : ℕ) (Q? : Option (Finset V)),
      P.card = k →
      _root_.SimpleGraph.IsFinsetPartition P →
      (∀ Q, Q? = some Q → Q ∈ P ∧ ∀ x ∈ Q, layer x ≤ ℓ₀) →
      (∀ Z ∈ P, Q? ≠ some Z → ∃ ℓ : ℕ, ℓ₀ ≤ ℓ ∧ ∀ x ∈ Z, layer x = ℓ) →
      (∀ ℓ : ℕ, (P.filter (fun Z ↦ Q? ≠ some Z ∧ ∃ x ∈ Z, layer x = ℓ)).card ≤ K) →
      ∃ P_end : Finset (Finset V),
        ValidChainIn G D Finset.univ P P_end ∧ P_end.card ≤ 1 := by
  classical
  have hwidth : ∀ (P : Finset (Finset V)) (ℓ₀ : ℕ) (Q? : Option (Finset V)),
      _root_.SimpleGraph.IsFinsetPartition P →
      (∀ Q, Q? = some Q → Q ∈ P ∧ ∀ x ∈ Q, layer x ≤ ℓ₀) →
      (∀ Z ∈ P, Q? ≠ some Z → ∃ ℓ : ℕ, ℓ₀ ≤ ℓ ∧ ∀ x ∈ Z, layer x = ℓ) →
      (∀ ℓ : ℕ, (P.filter (fun Z ↦ Q? ≠ some Z ∧ ∃ x ∈ Z, layer x = ℓ)).card ≤ K) →
      G.partitionWidth P ≤ D := by
    intro P ℓ₀ Q? _ hQ hlay hcnt
    rw [_root_.SimpleGraph.partitionWidth_le_iff]
    intro Z hZ
    by_cases hZQ : Q? = some Z
    · obtain ⟨_, hZle⟩ := hQ Z hZQ
      let nbrs := P.filter (fun W ↦ Q? ≠ some W ∧ ∃ y ∈ W, layer y = ℓ₀) ∪
        P.filter (fun W ↦ Q? ≠ some W ∧ ∃ y ∈ W, layer y = ℓ₀ + 1)
      have hsub : G.partitionMixedNeighbors P Z ⊆ nbrs := by
        intro W hW
        rw [_root_.SimpleGraph.mem_partitionMixedNeighbors] at hW
        obtain ⟨hWP, hWZ, ⟨x, hx, y, hy, hadj⟩, _⟩ := hW
        have hWnQ : Q? ≠ some W := fun h ↦ hWZ (Option.some.inj (h.symm.trans hZQ))
        obtain ⟨ℓ, hℓge, hWℓ⟩ := hlay W hWP hWnQ
        have hxle : layer x ≤ ℓ₀ := hZle x (Finset.mem_coe.mp hx)
        have hly := hadj_layer hadj
        have hyl : layer y = ℓ := hWℓ y (Finset.mem_coe.mp hy)
        have hcases : ℓ = ℓ₀ ∨ ℓ = ℓ₀ + 1 := by omega
        rcases hcases with rfl | rfl
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hWP, hWnQ, y, Finset.mem_coe.mp hy, hyl⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hWP, hWnQ, y, Finset.mem_coe.mp hy, hyl⟩)
      rw [_root_.SimpleGraph.partitionMixedDegree_def]
      calc (G.partitionMixedNeighbors P Z).card
          ≤ nbrs.card := Finset.card_le_card hsub
        _ ≤ K + K := (Finset.card_union_le _ _).trans (Nat.add_le_add (hcnt _) (hcnt _))
        _ ≤ D := by omega
    · obtain ⟨ℓ, _, hZℓ⟩ := hlay Z hZ hZQ
      let qset : Finset (Finset V) := Q?.toFinset
      let nbrs := qset ∪ (P.filter (fun W ↦ Q? ≠ some W ∧ ∃ y ∈ W, layer y = ℓ - 1) ∪
        (P.filter (fun W ↦ Q? ≠ some W ∧ ∃ y ∈ W, layer y = ℓ) ∪
          P.filter (fun W ↦ Q? ≠ some W ∧ ∃ y ∈ W, layer y = ℓ + 1)))
      have hsub : G.partitionMixedNeighbors P Z ⊆ nbrs := by
        intro W hW
        rw [_root_.SimpleGraph.mem_partitionMixedNeighbors] at hW
        obtain ⟨hWP, _, ⟨x, hx, y, hy, hadj⟩, _⟩ := hW
        by_cases hWQ : Q? = some W
        · exact Finset.mem_union_left _ (by simp [qset, hWQ])
        · have hxl : layer x = ℓ := hZℓ x (Finset.mem_coe.mp hx)
          have hly := hadj_layer hadj
          have hcases : layer y = ℓ - 1 ∨ layer y = ℓ ∨ layer y = ℓ + 1 := by omega
          rcases hcases with h1 | h2 | h3
          · exact Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨hWP, hWQ, y, Finset.mem_coe.mp hy, h1⟩))
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨hWP, hWQ, y, Finset.mem_coe.mp hy, h2⟩)))
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hWP, hWQ, y, Finset.mem_coe.mp hy, h3⟩)))
      have hqcard : qset.card ≤ 1 := by cases Q? <;> simp [qset]
      rw [_root_.SimpleGraph.partitionMixedDegree_def]
      calc (G.partitionMixedNeighbors P Z).card
          ≤ nbrs.card := Finset.card_le_card hsub
        _ ≤ 1 + (K + (K + K)) :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add hqcard
            ((Finset.card_union_le _ _).trans (Nat.add_le_add (hcnt _)
              ((Finset.card_union_le _ _).trans (Nat.add_le_add (hcnt _) (hcnt _))))))
        _ ≤ D := by omega
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro P ℓ₀ Q? hk hP hQ hlay hcnt
    have hwP : G.partitionWidth P ≤ D := hwidth P ℓ₀ Q? hP hQ hlay hcnt
    by_cases hle1 : P.card ≤ 1
    · exact ⟨P, validChainIn_refl hP hwP, hle1⟩
    · let rem : Finset (Finset V) := P.filter (fun Z ↦ Q? ≠ some Z)
      have hrem_ne : rem.Nonempty := by
        cases hQeq : Q? with
        | none =>
          obtain ⟨Z, hZ⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
          exact ⟨Z, Finset.mem_filter.mpr ⟨hZ, by simp [hQeq]⟩⟩
        | some Q =>
          have hlt : 1 < P.card := by omega
          obtain ⟨Z₁, hZ₁, Z₂, hZ₂, hne⟩ := Finset.one_lt_card.mp hlt
          by_cases h1 : Z₁ = Q
          · exact ⟨Z₂, Finset.mem_filter.mpr ⟨hZ₂, by
              simp only [hQeq, ne_eq, Option.some.injEq]; exact fun h ↦ hne (h1.trans h)⟩⟩
          · exact ⟨Z₁, Finset.mem_filter.mpr ⟨hZ₁, by
              simp only [hQeq, ne_eq, Option.some.injEq]; exact Ne.symm h1⟩⟩
      let getLay (Z : Finset V) : ℕ :=
        if h : ∃ ℓ : ℕ, ∀ x ∈ Z, layer x = ℓ then h.choose else 0
      have hgetLay : ∀ Z ∈ rem, ∀ x ∈ Z, layer x = getLay Z := by
        intro Z hZ
        obtain ⟨hZP, hZnQ⟩ := Finset.mem_filter.mp hZ
        obtain ⟨ℓ, _, hℓ⟩ := hlay Z hZP hZnQ
        have hex : ∃ ℓ : ℕ, ∀ x ∈ Z, layer x = ℓ := ⟨ℓ, hℓ⟩
        simpa [getLay, hex] using hex.choose_spec
      obtain ⟨Z₀, hZ₀rem, hZ₀min⟩ := Finset.exists_min_image rem getLay hrem_ne
      let ℓ₁ := getLay Z₀
      have hZ₀P : Z₀ ∈ P := (Finset.mem_filter.mp hZ₀rem).1
      have hZ₀nQ : Q? ≠ some Z₀ := (Finset.mem_filter.mp hZ₀rem).2
      have hℓ₀_le_ℓ₁ : ℓ₀ ≤ ℓ₁ := by
        obtain ⟨ℓ, hℓge, hℓ⟩ := hlay Z₀ hZ₀P hZ₀nQ
        obtain ⟨x, hx⟩ := hP.1 Z₀ hZ₀P
        have hEq : ℓ = ℓ₁ := (hℓ x hx).symm.trans (hgetLay Z₀ hZ₀rem x hx)
        omega
      cases hQeq : Q? with
      | none =>
        -- Pick Z₀ as the initial accumulator, then pick a second element Z₁ at minimum layer
        have hrem'_ne : (P.erase Z₀).Nonempty := by
          have : 1 < P.card := by omega
          rw [← Finset.card_pos, Finset.card_erase_of_mem hZ₀P]; omega
        obtain ⟨Z₁, hZ₁er, hZ₁min⟩ := Finset.exists_min_image (P.erase Z₀) getLay hrem'_ne
        have hZ₁P : Z₁ ∈ P := Finset.mem_of_mem_erase hZ₁er
        have hZ₁ne : Z₁ ≠ Z₀ := Finset.ne_of_mem_erase hZ₁er
        have hZ₁rem : Z₁ ∈ rem := Finset.mem_filter.mpr ⟨hZ₁P, by simp [hQeq]⟩
        let ℓ₂ := getLay Z₁
        have hℓ₁_le_ℓ₂ : ℓ₁ ≤ ℓ₂ := hZ₀min Z₁ hZ₁rem
        let P₁ := insert (Z₀ ∪ Z₁) ((P.erase Z₀).erase Z₁)
        have hstep : _root_.SimpleGraph.IsContractionStep P P₁ :=
          _root_.SimpleGraph.isContractionStep_insert_erase hZ₀P hZ₁P hZ₁ne.symm
        obtain ⟨hP₁, hcard₁⟩ := hP.of_isContractionStep hstep
        have hQ₁ : ∀ Q, some (Z₀ ∪ Z₁) = some Q → Q ∈ P₁ ∧ ∀ x ∈ Q, layer x ≤ ℓ₂ := by
          intro Q hEq; cases Option.some.inj hEq
          refine ⟨Finset.mem_insert_self _ _, fun x hx ↦ ?_⟩
          rcases Finset.mem_union.mp hx with hx0 | hx1
          · rw [hgetLay Z₀ hZ₀rem x hx0]; exact hℓ₁_le_ℓ₂
          · rw [hgetLay Z₁ hZ₁rem x hx1]
        have hlay₁ : ∀ Z ∈ P₁, some (Z₀ ∪ Z₁) ≠ some Z →
            ∃ ℓ : ℕ, ℓ₂ ≤ ℓ ∧ ∀ x ∈ Z, layer x = ℓ := by
          intro Z hZ hZn
          rcases Finset.mem_insert.mp hZ with rfl | hZ'
          · exact (hZn rfl).elim
          · have hZ_er : Z ∈ P.erase Z₀ := Finset.mem_of_mem_erase hZ'
            have hZP : Z ∈ P := Finset.mem_of_mem_erase hZ_er
            have hZrem : Z ∈ rem := Finset.mem_filter.mpr ⟨hZP, by simp [hQeq]⟩
            exact ⟨getLay Z, hZ₁min Z hZ_er, hgetLay Z hZrem⟩
        have hcnt₁ : ∀ ℓ : ℕ,
            (P₁.filter (fun Z ↦ some (Z₀ ∪ Z₁) ≠ some Z ∧ ∃ x ∈ Z, layer x = ℓ)).card ≤ K := by
          intro ℓ
          have hsub : P₁.filter (fun Z ↦ some (Z₀ ∪ Z₁) ≠ some Z ∧ ∃ x ∈ Z, layer x = ℓ) ⊆
              P.filter (fun Z ↦ Q? ≠ some Z ∧ ∃ x ∈ Z, layer x = ℓ) := by
            intro Z hZ
            obtain ⟨hZP₁, hZn, hZℓ⟩ := Finset.mem_filter.mp hZ
            rcases Finset.mem_insert.mp hZP₁ with rfl | hZ'
            · exact (hZn rfl).elim
            · exact Finset.mem_filter.mpr
                ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hZ'), by simp [hQeq], hZℓ⟩
          exact (Finset.card_le_card hsub).trans (hcnt ℓ)
        have hwP₁ : G.partitionWidth P₁ ≤ D := hwidth P₁ ℓ₂ (some (Z₀ ∪ Z₁)) hP₁ hQ₁ hlay₁ hcnt₁
        have hvc₁ : ValidChainIn G D Finset.univ P P₁ :=
          validChainIn_step hP hstep hwP hwP₁ (fun _ _ _ ↦ Finset.subset_univ _)
        obtain ⟨P_end, hvc₂, hcard_end⟩ :=
          ih P₁.card (by omega) P₁ ℓ₂ (some (Z₀ ∪ Z₁)) rfl hP₁ hQ₁ hlay₁ hcnt₁
        exact ⟨P_end, validChainIn_trans hvc₁ hvc₂, hcard_end⟩
      | some Q =>
        obtain ⟨hQP, hQle⟩ := hQ Q hQeq
        have hneQZ₀ : Q ≠ Z₀ := fun h ↦ hZ₀nQ (by rw [hQeq, h])
        let P₁ := insert (Q ∪ Z₀) ((P.erase Q).erase Z₀)
        have hstep : _root_.SimpleGraph.IsContractionStep P P₁ :=
          _root_.SimpleGraph.isContractionStep_insert_erase hQP hZ₀P hneQZ₀
        obtain ⟨hP₁, hcard₁⟩ := hP.of_isContractionStep hstep
        have hQ₁ : ∀ Q', some (Q ∪ Z₀) = some Q' → Q' ∈ P₁ ∧ ∀ x ∈ Q', layer x ≤ ℓ₁ := by
          intro Q' hEq; cases Option.some.inj hEq
          refine ⟨Finset.mem_insert_self _ _, fun x hx ↦ ?_⟩
          rcases Finset.mem_union.mp hx with hxQ | hx0
          · exact (hQle x hxQ).trans hℓ₀_le_ℓ₁
          · rw [hgetLay Z₀ hZ₀rem x hx0]
        have hlay₁ : ∀ Z ∈ P₁, some (Q ∪ Z₀) ≠ some Z →
            ∃ ℓ : ℕ, ℓ₁ ≤ ℓ ∧ ∀ x ∈ Z, layer x = ℓ := by
          intro Z hZ hZn
          rcases Finset.mem_insert.mp hZ with rfl | hZ'
          · exact (hZn rfl).elim
          · have hZ_er : Z ∈ P.erase Q := Finset.mem_of_mem_erase hZ'
            have hZP : Z ∈ P := Finset.mem_of_mem_erase hZ_er
            have hZneQ : Z ≠ Q := Finset.ne_of_mem_erase hZ_er
            have hZrem : Z ∈ rem := Finset.mem_filter.mpr
              ⟨hZP, by simp only [hQeq, ne_eq, Option.some.injEq]; exact hZneQ.symm⟩
            exact ⟨getLay Z, hZ₀min Z hZrem, hgetLay Z hZrem⟩
        have hcnt₁ : ∀ ℓ : ℕ,
            (P₁.filter (fun Z ↦ some (Q ∪ Z₀) ≠ some Z ∧ ∃ x ∈ Z, layer x = ℓ)).card ≤ K := by
          intro ℓ
          have hsub : P₁.filter (fun Z ↦ some (Q ∪ Z₀) ≠ some Z ∧ ∃ x ∈ Z, layer x = ℓ) ⊆
              P.filter (fun Z ↦ Q? ≠ some Z ∧ ∃ x ∈ Z, layer x = ℓ) := by
            intro Z hZ
            obtain ⟨hZP₁, hZn, hZℓ⟩ := Finset.mem_filter.mp hZ
            rcases Finset.mem_insert.mp hZP₁ with rfl | hZ'
            · exact (hZn rfl).elim
            · have hZ_er : Z ∈ P.erase Q := Finset.mem_of_mem_erase hZ'
              exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hZ_er,
                by simp only [hQeq, ne_eq, Option.some.injEq]
                   exact (Finset.ne_of_mem_erase hZ_er).symm,
                hZℓ⟩
          exact (Finset.card_le_card hsub).trans (hcnt ℓ)
        have hwP₁ : G.partitionWidth P₁ ≤ D := hwidth P₁ ℓ₁ (some (Q ∪ Z₀)) hP₁ hQ₁ hlay₁ hcnt₁
        have hvc₁ : ValidChainIn G D Finset.univ P P₁ :=
          validChainIn_step hP hstep hwP hwP₁ (fun _ _ _ ↦ Finset.subset_univ _)
        obtain ⟨P_end, hvc₂, hcard_end⟩ :=
          ih P₁.card (by omega) P₁ ℓ₁ (some (Q ∪ Z₀)) rfl hP₁ hQ₁ hlay₁ hcnt₁
        exact ⟨P_end, validChainIn_trans hvc₁ hvc₂, hcard_end⟩

/-- **Bounded twin-width from layered treewidth**: every finite simple graph admitting a finite
layered tree decomposition of layered width at most `w` has twin-width at most
`3 * (2 * 2 ^ (3 * w) + w)`. -/
theorem hasTwinWidthLe_of_layeredTreeDecomp {V ι : Type*} [Finite V] [Finite ι]
    {G : _root_.SimpleGraph V} {w : ℕ} (D : LayeredTreeDecomp G ι w) :
    _root_.SimpleGraph.HasTwinWidthLe G (3 * (2 * 2 ^ (3 * w) + w)) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨T, hunion_univ, hvalid, hw_all⟩ := D.exists_bagRoseTree
  let P₀ : Finset (Finset V) := Finset.univ.image (fun v : V ↦ ({v} : Finset V))
  have hP₀ : _root_.SimpleGraph.IsFinsetPartition P₀ :=
    _root_.SimpleGraph.isFinsetPartition_singletons V
  have hP₀_w : G.partitionWidth P₀ ≤ 3 * (2 * 2 ^ (3 * w) + w) := by
    rw [_root_.SimpleGraph.partitionWidth_singletons]; exact Nat.zero_le _
  have hU_sing : ∀ u ∈ T.union \ T.rootBag, ({u} : Finset V) ∈ P₀ := fun u _ ↦
    Finset.mem_image_of_mem _ (Finset.mem_univ u)
  have hB_sing : ∀ b ∈ T.rootBag, ({b} : Finset V) ∈ P₀ := fun b _ ↦
    Finset.mem_image_of_mem _ (Finset.mem_univ b)
  have hP₀_ext : ∀ Z ∈ P₀, Disjoint Z (T.union \ T.rootBag) ∨
      ∃ u ∈ T.union \ T.rootBag, Z = {u} := by
    intro Z hZ
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hZ
    by_cases hv : v ∈ T.union \ T.rootBag
    · exact Or.inr ⟨v, hv, rfl⟩
    · exact Or.inl (Finset.disjoint_singleton_left.mpr hv)
  obtain ⟨P₁, hvc₁, hP₁, _, hP₁_ext, _, hP₁_lay, _, hP₁_cnt⟩ :=
    contract_roseTree D.adj_layer T.size T rfl hvalid hw_all
      (fun _ _ v _ ↦ hunion_univ ▸ Finset.mem_univ v) P₀ hP₀ hP₀_w hU_sing hB_sing hP₀_ext
  have hP₁_all_lay : ∀ Z ∈ P₁, (none : Option (Finset V)) ≠ some Z →
      ∃ ℓ : ℕ, 0 ≤ ℓ ∧ ∀ x ∈ Z, D.layer x = ℓ := by
    intro Z hZ _
    rcases hP₁_ext Z hZ with hZU | hZP₀
    · obtain ⟨ℓ, hℓ⟩ := hP₁_lay Z hZ hZU
      exact ⟨ℓ, Nat.zero_le ℓ, hℓ⟩
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hZP₀
      exact ⟨D.layer v, Nat.zero_le _, fun x hx ↦ by rw [Finset.mem_singleton.mp hx]⟩
  have hP₁_cnt_all : ∀ ℓ : ℕ,
      (P₁.filter (fun Z ↦ (none : Option (Finset V)) ≠ some Z ∧
        ∃ x ∈ Z, D.layer x = ℓ)).card ≤ 2 ^ (3 * w) + w := by
    intro ℓ
    have hsub : P₁.filter (fun Z ↦ (none : Option (Finset V)) ≠ some Z ∧
        ∃ x ∈ Z, D.layer x = ℓ) ⊆
        P₁.filter (fun Z ↦ Z ⊆ T.union \ T.rootBag ∧ ∃ x ∈ Z, D.layer x = ℓ) ∪
          (T.rootBag.filter (fun b ↦ D.layer b = ℓ)).image (fun b ↦ ({b} : Finset V)) := by
      intro Z hZ
      obtain ⟨hZP₁, _, hZℓ⟩ := Finset.mem_filter.mp hZ
      rcases hP₁_ext Z hZP₁ with hZU | hZP₀
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hZP₁, hZU, hZℓ⟩)
      · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hZP₀
        by_cases hvB : v ∈ T.rootBag
        · obtain ⟨x, hx, hxℓ⟩ := hZℓ
          rw [Finset.mem_singleton.mp hx] at hxℓ
          exact Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hvB, hxℓ⟩))
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hZP₁,
            Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr
              ⟨hunion_univ ▸ Finset.mem_univ v, hvB⟩), hZℓ⟩)
    have hBw : (T.rootBag.filter (fun b ↦ D.layer b = ℓ)).card ≤ w :=
      hw_all.root ℓ
    calc (P₁.filter (fun Z ↦ (none : Option (Finset V)) ≠ some Z ∧
            ∃ x ∈ Z, D.layer x = ℓ)).card
        ≤ (P₁.filter (fun Z ↦ Z ⊆ T.union \ T.rootBag ∧ ∃ x ∈ Z, D.layer x = ℓ)).card +
          ((T.rootBag.filter (fun b ↦ D.layer b = ℓ)).image (fun b ↦ ({b} : Finset V))).card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      _ ≤ 2 ^ (3 * w) + w := Nat.add_le_add (hP₁_cnt ℓ) (Finset.card_image_le.trans hBw)
  have hKD : 3 * (2 ^ (3 * w) + w) + 1 ≤ 3 * (2 * 2 ^ (3 * w) + w) := by
    have hpos : 1 ≤ 2 ^ (3 * w) := Nat.one_le_two_pow
    omega
  obtain ⟨P_end, hvc₂, hcard_end⟩ :=
    sweep_by_layer D.adj_layer hKD P₁.card P₁ 0 none rfl hP₁ (fun _ h ↦ by cases h)
      hP₁_all_lay hP₁_cnt_all
  have hvc_total : ValidChainIn G (3 * (2 * 2 ^ (3 * w) + w)) Finset.univ P₀ P_end :=
    validChainIn_trans (validChainIn_mono (Finset.subset_univ _) hvc₁) hvc₂
  obtain ⟨seq, h0, hhead, hlast, hparts, hchain, hwidth, _⟩ := hvc_total
  refine (_root_.SimpleGraph.hasTwinWidthLe_iff_of_fintype inferInstance inferInstance).mpr
    ⟨seq, ⟨h0, hhead, hparts, hchain, ?_⟩,
      _root_.SimpleGraph.contractionSeqWidth_le_iff.mpr hwidth⟩
  intro Q hQ
  have hEq : Q = P_end := by
    rw [List.getLast?_eq_some_getLast h0, Option.mem_def, Option.some.injEq] at hQ
    exact hQ.symm.trans hlast
  exact hEq ▸ hcard_end

end ContractionFromLayeredTD

end PaperLib.SimpleGraph

