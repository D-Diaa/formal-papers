module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Girth

import Mathlib.Data.Set.Card

/-!
# Normal Graphs, Strong Normality, and the Co-Normal Product

This module develops the foundational theory of Körner's normal graphs, strongly normal graphs,
and the co-normal (OR / disjunctive) product of simple graphs under standard Lean axioms.

## Main definitions

* `PaperLib.SimpleGraph.IsNormalCovering`: Predicate that `(𝒞, 𝒮)` is a normal covering of `G`,
  meaning `𝒞` and `𝒮` cover `Set.univ`, every `C ∈ 𝒞` is a clique in `G`, every `S ∈ 𝒮` is an
  independent set in `G`, and `(C ∩ S).Nonempty` for all `C ∈ 𝒞` and `S ∈ 𝒮`.
* `PaperLib.SimpleGraph.IsNormal`: Predicate that a simple graph `G` admits a normal covering
  `(𝒞, 𝒮)`.
* `PaperLib.SimpleGraph.IsStronglyNormal`: Predicate that every induced subgraph `G.induce s` is
  normal.
* `PaperLib.SimpleGraph.conormalProd`: The co-normal (OR) product of two simple graphs `G₁` and
  `G₂` on `V₁ × V₂`, where `(u₁, u₂)` and `(v₁, v₂)` are adjacent iff
  `G₁.Adj u₁ v₁ ∨ G₂.Adj u₂ v₂`.
* `PaperLib.SimpleGraph.conormalProdComm` and `PaperLib.SimpleGraph.conormalProdAssoc`:
  Canonical commutativity and associativity isomorphisms for the co-normal product.

## Main results

* `PaperLib.SimpleGraph.isNormal_compl_iff`: A graph is normal iff its complement is normal.
* `PaperLib.SimpleGraph.Iso.isNormal_iff`: Normality is invariant under graph isomorphism.
* `PaperLib.SimpleGraph.IsBipartite.isNormal`: Every bipartite graph is normal (over arbitrary
  vertex sets).
* `PaperLib.SimpleGraph.IsAcyclic.isNormal`: Every acyclic graph (forest) is normal; hence any
  non-normal graph contains a cycle and has finite extended girth (`egirth ≠ ⊤`, `3 ≤ girth`).
* `PaperLib.SimpleGraph.IsNormal.conormalProd`: Körner's product theorem: co-normal products of
  normal graphs are normal.
* `PaperLib.SimpleGraph.cliqueFree_three_cycleGraph`,
  `PaperLib.SimpleGraph.two_mul_card_le_of_isIndepSet_cycleGraph`, and
  `PaperLib.SimpleGraph.isNormal_cycleGraph_nine`: Cycle-graph triangle-freeness, independence
  bound, and explicit normality of `C₉`.

## References

* J. Körner, *Coding of an information source having ambiguous alphabet and the entropy of
  graphs*, in *Transactions of the Sixth Prague Conference on Information Theory, Statistical
  Decision Functions, Random Processes*, Academia, Prague, 1973, 411--425.
* C. De Simone and J. Körner, *On the odd cycles of normal graphs*, Discrete Appl. Math.
  **94** (1999), no. 1--3, 161--169, doi:10.1016/s0166-218x(99)00018-9.
* L. Lovász, *Normal hypergraphs and the perfect graph conjecture*, Discrete Math. **2** (1972),
  no. 3, 253--267, doi:10.1016/0012-365x(72)90006-4.
* D. R. Fulkerson, *On the Perfect Graph Theorem*, in *Mathematical Programming*, Elsevier, 1973,
  69--76, doi:10.1016/b978-0-12-358350-5.50006-3.
* M. Chudnovsky, N. Robertson, P. Seymour, and R. Thomas, *The strong perfect graph theorem*,
  Ann. of Math. **164** (2006), no. 1, 51--229, doi:10.4007/annals.2006.164.51.
* L. Lovász, *Combinatorial Problems and Exercises*, AMS Chelsea Publishing, 2007,
  doi:10.1090/chel/361.
* R. Diestel, *Graph Theory*, Graduate Texts in Mathematics, Springer, 2025,
  doi:10.1007/978-3-662-70107-2.
-/

public section

open scoped Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section NormalGraph

variable {V W V₁ V₂ V₃ : Type*}

/-- A pair `(𝒞, 𝒮)` of families of vertex subsets is a normal covering of `G` if `𝒞` and `𝒮` both
cover `Set.univ`, every member of `𝒞` is a clique in `G`, every member of `𝒮` is an independent
set in `G`, and every `C ∈ 𝒞` intersects every `S ∈ 𝒮`. -/
def IsNormalCovering (G : SimpleGraph V) (𝒞 𝒮 : Set (Set V)) : Prop :=
  ⋃₀ 𝒞 = Set.univ ∧ ⋃₀ 𝒮 = Set.univ ∧
    (∀ C ∈ 𝒞, G.IsClique C) ∧ (∀ S ∈ 𝒮, G.IsIndepSet S) ∧
    ∀ C ∈ 𝒞, ∀ S ∈ 𝒮, (C ∩ S).Nonempty

/-- Unfolded characterization of a normal covering `(𝒞, 𝒮)` of `G`. -/
theorem isNormalCovering_def (G : SimpleGraph V) (𝒞 𝒮 : Set (Set V)) :
    IsNormalCovering G 𝒞 𝒮 ↔
      ⋃₀ 𝒞 = Set.univ ∧ ⋃₀ 𝒮 = Set.univ ∧
        (∀ C ∈ 𝒞, G.IsClique C) ∧ (∀ S ∈ 𝒮, G.IsIndepSet S) ∧
        ∀ C ∈ 𝒞, ∀ S ∈ 𝒮, (C ∩ S).Nonempty := by
  rfl

/-- Körner's normal graph predicate: `G` admits a clique covering `𝒞` and an independent-set
covering `𝒮` of `Set.univ` such that `(C ∩ S).Nonempty` for every `C ∈ 𝒞` and `S ∈ 𝒮`. -/
def IsNormal (G : SimpleGraph V) : Prop :=
  ∃ 𝒞 𝒮 : Set (Set V), IsNormalCovering G 𝒞 𝒮

/-- A graph `G` is normal iff it admits a normal covering `(𝒞, 𝒮)`. -/
theorem isNormal_def (G : SimpleGraph V) :
    IsNormal G ↔ ∃ 𝒞 𝒮 : Set (Set V), IsNormalCovering G 𝒞 𝒮 := by
  rfl

/-- Expanded characterization of `IsNormal G` in terms of clique and independent-set covers. -/
theorem isNormal_iff (G : SimpleGraph V) :
    IsNormal G ↔
      ∃ 𝒞 𝒮 : Set (Set V),
        ⋃₀ 𝒞 = Set.univ ∧ ⋃₀ 𝒮 = Set.univ ∧
          (∀ C ∈ 𝒞, G.IsClique C) ∧ (∀ S ∈ 𝒮, G.IsIndepSet S) ∧
          ∀ C ∈ 𝒞, ∀ S ∈ 𝒮, (C ∩ S).Nonempty := by
  rfl

/-- A graph `G` is strongly normal if every induced subgraph `G.induce s` is normal. -/
def IsStronglyNormal (G : SimpleGraph V) : Prop :=
  ∀ s : Set V, IsNormal (G.induce s)

/-- A graph `G` is strongly normal iff every induced subgraph `G.induce s` is normal. -/
theorem isStronglyNormal_def (G : SimpleGraph V) :
    IsStronglyNormal G ↔ ∀ s : Set V, IsNormal (G.induce s) := by
  rfl

/-- Swapping `𝒞` and `𝒮` turns a normal covering of `G` into a normal covering of `Gᶜ`. -/
theorem IsNormalCovering.compl {G : SimpleGraph V} {𝒞 𝒮 : Set (Set V)}
    (h : IsNormalCovering G 𝒞 𝒮) : IsNormalCovering Gᶜ 𝒮 𝒞 := by
  rcases h with ⟨hC, hS, hcl, hind, hinter⟩
  refine ⟨hS, hC, ?_, ?_, fun S hSm C hCm ↦ ?_⟩
  · intro S hSm
    simpa [isIndepSet_iff] using hind S hSm
  · intro C hCm x hx y hy hne hadj
    exact hadj.2 (hcl C hCm hx hy hne)
  · rw [Set.inter_comm]
    exact hinter C hCm S hSm

/-- The complement `Gᶜ` is normal iff `G` is normal. -/
@[simp]
theorem isNormal_compl_iff {G : SimpleGraph V} : IsNormal Gᶜ ↔ IsNormal G :=
  ⟨fun ⟨𝒞, 𝒮, h⟩ ↦ ⟨𝒮, 𝒞, compl_compl G ▸ h.compl⟩, fun ⟨𝒞, 𝒮, h⟩ ↦ ⟨𝒮, 𝒞, h.compl⟩⟩

/-- The complement of a normal graph is normal. -/
theorem IsNormal.compl {G : SimpleGraph V} (h : IsNormal G) : IsNormal Gᶜ :=
  isNormal_compl_iff.mpr h

/-- Graph isomorphisms transport normality forward. -/
theorem Iso.isNormal {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hG : IsNormal G) : IsNormal H := by
  rcases hG with ⟨𝒞, 𝒮, hC, hS, hcl, hind, hinter⟩
  refine ⟨(Set.image e) '' 𝒞, (Set.image e) '' 𝒮, ?_, ?_, ?_, ?_, ?_⟩
  · ext w
    simp only [Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and, Set.mem_univ, iff_true]
    rcases Set.mem_sUnion.mp (hC ▸ Set.mem_univ (e.symm w)) with ⟨C, hCm, hxC⟩
    exact ⟨C, hCm, e.symm w, hxC, by simp⟩
  · ext w
    simp only [Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and, Set.mem_univ, iff_true]
    rcases Set.mem_sUnion.mp (hS ▸ Set.mem_univ (e.symm w)) with ⟨S, hSm, hxS⟩
    exact ⟨S, hSm, e.symm w, hxS, by simp⟩
  · rintro _ ⟨C, hCm, rfl⟩ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    exact e.map_adj_iff.mpr (hcl C hCm hx hy (ne_of_apply_ne e hne))
  · rintro _ ⟨S, hSm, rfl⟩ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hadj
    exact hind S hSm hx hy (ne_of_apply_ne e hne) (e.map_adj_iff.mp hadj)
  · rintro _ ⟨C, hCm, rfl⟩ _ ⟨S, hSm, rfl⟩
    rcases hinter C hCm S hSm with ⟨x, hxC, hxS⟩
    exact ⟨e x, ⟨x, hxC, rfl⟩, ⟨x, hxS, rfl⟩⟩

/-- Graph isomorphism preserves and reflects normality. -/
theorem Iso.isNormal_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsNormal G ↔ IsNormal H :=
  ⟨Iso.isNormal e, Iso.isNormal e.symm⟩

/-- Every graph on an empty vertex type is normal. -/
theorem IsNormal.of_isEmpty [IsEmpty V] (G : SimpleGraph V) : IsNormal G := by
  refine ⟨∅, ∅, ?_, ?_, by simp, by simp, by simp⟩ <;> ext x <;> exact IsEmpty.elim ‹_› x

/-- The empty graph `⊥` on any vertex type is normal. -/
@[simp]
theorem isNormal_bot : IsNormal (⊥ : SimpleGraph V) := by
  by_cases hV : Nonempty V
  · refine ⟨Set.range singleton, {Set.univ}, by ext x; simp, by simp, ?_, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact isClique_singleton x
    · intro S hS
      rw [Set.mem_singleton_iff.mp hS]
      intro x _ y _ _ hadj
      exact hadj
    · rintro _ ⟨x, rfl⟩ S hS
      rw [Set.mem_singleton_iff.mp hS]
      exact ⟨x, rfl, trivial⟩
  · have : IsEmpty V := not_nonempty_iff.mp hV
    exact IsNormal.of_isEmpty _

/-- The complete graph `⊤` on any vertex type is normal. -/
@[simp]
theorem isNormal_top : IsNormal (⊤ : SimpleGraph V) := by
  rw [← compl_bot, isNormal_compl_iff]
  exact isNormal_bot

/-- Every strongly normal graph is normal. -/
theorem IsStronglyNormal.isNormal {G : SimpleGraph V} (h : IsStronglyNormal G) : IsNormal G :=
  (Iso.isNormal_iff G.induceUnivIso).mp (h Set.univ)

/-- Any graph admitting an induced-subgraph embedding into a strongly normal graph is normal. -/
theorem IsStronglyNormal.of_embedding {G : SimpleGraph V} {H : SimpleGraph W}
    (h : IsStronglyNormal G) (f : H ↪g G) : IsNormal H :=
  (Iso.isNormal_iff f.isoInduceRange).mpr (h (Set.range f))

/-- A graph `G` on `V` is strongly normal iff every graph on a subset of `V` embedding into `G`
is normal. -/
theorem isStronglyNormal_iff_forall_embedding {G : SimpleGraph V} :
    IsStronglyNormal G ↔ ∀ (U : Set V) (H : SimpleGraph U), Nonempty (H ↪g G) → IsNormal H := by
  refine ⟨fun h U H ⟨f⟩ ↦ h.of_embedding f, fun h s ↦ h s (G.induce s) ⟨Embedding.induce s⟩⟩

/-- Induced subgraphs of a strongly normal graph are strongly normal. -/
theorem IsStronglyNormal.induce {G : SimpleGraph V} (h : IsStronglyNormal G) (s : Set V) :
    IsStronglyNormal (G.induce s) := fun t ↦
  h.of_embedding ((Embedding.induce s).comp (Embedding.induce t))

/-- The complement `Gᶜ` is strongly normal iff `G` is strongly normal. -/
@[simp]
theorem isStronglyNormal_compl_iff {G : SimpleGraph V} :
    IsStronglyNormal Gᶜ ↔ IsStronglyNormal G := by
  have aux : ∀ {H : SimpleGraph V}, IsStronglyNormal H → IsStronglyNormal Hᶜ := by
    intro H hH s
    have hiso : Hᶜ.induce s ≃g (H.induce s)ᶜ :=
      { toEquiv := Equiv.refl s
        map_rel_iff' := fun {x y} ↦ by simp [compl_adj, Subtype.ext_iff] }
    exact (Iso.isNormal_iff hiso).mpr (hH s).compl
  exact ⟨fun h ↦ compl_compl G ▸ aux h, aux⟩

/-- Every bipartite simple graph is normal, over arbitrary (finite or infinite) vertex types. -/
theorem IsBipartiteWith.isNormal {G : SimpleGraph V} {s t : Set V}
    (h : G.IsBipartiteWith s t) : IsNormal G := by
  by_cases hedge : ∃ u v : V, G.Adj u v
  · let isoVerts : Set V := {x : V | ∀ y : V, ¬ G.Adj x y}
    let edgeCliques : Set (Set V) := {C : Set V | ∃ u v : V, G.Adj u v ∧ C = {u, v}}
    let isoCliques : Set (Set V) := (fun x : V ↦ ({x} : Set V)) '' isoVerts
    refine ⟨edgeCliques ∪ isoCliques, {s ∪ isoVerts, t ∪ isoVerts}, ?_, ?_, ?_, ?_, ?_⟩
    · ext x
      simp only [Set.mem_sUnion, Set.mem_union, Set.mem_univ, iff_true]
      by_cases hx : ∃ y : V, G.Adj x y
      · rcases hx with ⟨y, hxy⟩
        exact ⟨{x, y}, Or.inl ⟨x, y, hxy, rfl⟩, Set.mem_insert x {y}⟩
      · push Not at hx
        exact ⟨{x}, Or.inr ⟨x, hx, rfl⟩, rfl⟩
    · ext x
      simp only [Set.mem_sUnion, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
        exists_eq_left, Set.mem_union, Set.mem_univ, iff_true]
      by_cases hx : ∃ y : V, G.Adj x y
      · rcases hx with ⟨y, hxy⟩
        rcases h.mem_of_adj hxy with ⟨hxs, _⟩ | ⟨hxt, _⟩
        · exact Or.inl (Or.inl hxs)
        · exact Or.inr (Or.inl hxt)
      · push Not at hx
        exact Or.inl (Or.inr hx)
    · rintro C (⟨u, v, huv, rfl⟩ | ⟨x, _, rfl⟩)
      · rw [isClique_pair]
        exact fun _ ↦ huv
      · exact isClique_singleton x
    · intro S hSm x hx y hy _ hadj
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hSm
      rcases hSm with rfl | rfl
      · rcases hx with hxs | hxiso
        · rcases hy with hys | hyiso
          · exact Set.disjoint_left.mp h.disjoint hys (h.mem_of_mem_adj hxs hadj)
          · exact hyiso x hadj.symm
        · exact hxiso y hadj
      · rcases hx with hxt | hxiso
        · rcases hy with hyt | hyiso
          · exact Set.disjoint_left.mp h.symm.disjoint hyt (h.symm.mem_of_mem_adj hxt hadj)
          · exact hyiso x hadj.symm
        · exact hxiso y hadj
    · rintro C (⟨u, v, huv, rfl⟩ | ⟨x, hxiso, rfl⟩) S hSm
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hSm
        rcases h.mem_of_adj huv with ⟨hus, hvt⟩ | ⟨hut, hvs⟩
        · rcases hSm with rfl | rfl
          · exact ⟨u, Set.mem_insert u {v}, Or.inl hus⟩
          · exact ⟨v, Set.mem_insert_of_mem u rfl, Or.inl hvt⟩
        · rcases hSm with rfl | rfl
          · exact ⟨v, Set.mem_insert_of_mem u rfl, Or.inl hvs⟩
          · exact ⟨u, Set.mem_insert u {v}, Or.inl hut⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hSm
        rcases hSm with rfl | rfl
        · exact ⟨x, rfl, Or.inr hxiso⟩
        · exact ⟨x, rfl, Or.inr hxiso⟩
  · push Not at hedge
    have hbot : G = ⊥ := by
      ext u v
      simp [hedge u v]
    exact hbot ▸ isNormal_bot

/-- Every bipartite graph is normal. -/
theorem IsBipartite.isNormal {G : SimpleGraph V} (h : G.IsBipartite) : IsNormal G := by
  rcases isBipartite_iff_exists_isBipartiteWith.mp h with ⟨s, t, hst⟩
  exact IsBipartiteWith.isNormal hst

/-- Every bipartite graph is strongly normal. -/
theorem IsBipartite.isStronglyNormal {G : SimpleGraph V} (h : G.IsBipartite) :
    IsStronglyNormal G := by
  intro s
  rcases h with ⟨c⟩
  have hbi : (G.induce s).IsBipartite := ⟨c.comp (Embedding.induce s).toHom⟩
  exact IsBipartite.isNormal hbi

/-- Every acyclic graph (forest) is bipartite and hence strongly normal and normal. -/
theorem IsAcyclic.isStronglyNormal {G : SimpleGraph V} (h : G.IsAcyclic) : IsStronglyNormal G :=
  IsBipartite.isStronglyNormal h.isBipartite

/-- Every acyclic simple graph is normal. -/
theorem IsAcyclic.isNormal {G : SimpleGraph V} (h : G.IsAcyclic) : IsNormal G :=
  IsBipartite.isNormal h.isBipartite

/-- Any non-normal graph is non-acyclic, so its extended girth is finite (`egirth ≠ ⊤`). -/
theorem not_isAcyclic_of_not_isNormal {G : SimpleGraph V} (h : ¬ IsNormal G) : ¬ G.IsAcyclic :=
  fun hacyc ↦ h (IsAcyclic.isNormal hacyc)

/-- Any non-normal graph contains a cycle and therefore has girth at least `3`. -/
theorem three_le_girth_of_not_isNormal {G : SimpleGraph V} (h : ¬ IsNormal G) : 3 ≤ G.girth :=
  three_le_girth (not_isAcyclic_of_not_isNormal h)

/-- Any non-normal graph has finite extended girth equal to `(G.girth : ℕ∞)`. -/
theorem natCast_girth_eq_egirth_of_not_isNormal {G : SimpleGraph V} (h : ¬ IsNormal G) :
    (G.girth : ℕ∞) = G.egirth :=
  ENat.natCast_toNat (egirth_eq_top.not.mpr (not_isAcyclic_of_not_isNormal h))

/-! ### Co-normal (OR) product of simple graphs -/

/-- The co-normal (also called OR or disjunctive) product `conormalProd G₁ G₂` of two simple
graphs has vertex set `V₁ × V₂`, with `(u₁, u₂)` adjacent to `(v₁, v₂)` iff `G₁.Adj u₁ v₁` or
`G₂.Adj u₂ v₂`. -/
def conormalProd (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) : SimpleGraph (V₁ × V₂) where
  Adj x y := G₁.Adj x.1 y.1 ∨ G₂.Adj x.2 y.2
  symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ Or.inl h1.symm) (fun h2 ↦ Or.inr h2.symm)⟩
  loopless := ⟨fun x h ↦ h.elim (G₁.loopless.irrefl x.1) (G₂.loopless.irrefl x.2)⟩

/-- Two pairs are adjacent in `conormalProd G₁ G₂` iff their first or second coordinates are
adjacent. -/
@[simp]
theorem conormalProd_adj {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {x y : V₁ × V₂} :
    (conormalProd G₁ G₂).Adj x y ↔ G₁.Adj x.1 y.1 ∨ G₂.Adj x.2 y.2 := by
  rfl

/-- Commutativity of the co-normal product up to canonical isomorphism. -/
@[expose]
def conormalProdComm (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    conormalProd G₁ G₂ ≃g conormalProd G₂ G₁ where
  toEquiv := Equiv.prodComm V₁ V₂
  map_rel_iff' := by simp [or_comm]

/-- Associativity of the co-normal product up to canonical isomorphism. -/
@[expose]
def conormalProdAssoc (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃) :
    conormalProd (conormalProd G₁ G₂) G₃ ≃g conormalProd G₁ (conormalProd G₂ G₃) where
  toEquiv := Equiv.prodAssoc V₁ V₂ V₃
  map_rel_iff' := by simp [or_assoc]

/-- **Körner's Product Theorem**: Co-normal products of normal graphs are normal. -/
theorem IsNormal.conormalProd {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : IsNormal G₁) (h₂ : IsNormal G₂) : IsNormal (conormalProd G₁ G₂) := by
  rcases h₁ with ⟨𝒞₁, 𝒮₁, uC₁, uS₁, cl₁, ind₁, int₁⟩
  rcases h₂ with ⟨𝒞₂, 𝒮₂, uC₂, uS₂, cl₂, ind₂, int₂⟩
  refine ⟨{P | ∃ C₁ ∈ 𝒞₁, ∃ C₂ ∈ 𝒞₂, P = C₁ ×ˢ C₂},
    {Q | ∃ S₁ ∈ 𝒮₁, ∃ S₂ ∈ 𝒮₂, Q = S₁ ×ˢ S₂}, ?_, ?_, ?_, ?_, ?_⟩
  · ext ⟨x₁, x₂⟩
    simp only [Set.mem_sUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rcases Set.mem_sUnion.mp (uC₁ ▸ Set.mem_univ x₁) with ⟨C₁, hC₁, hx₁⟩
    rcases Set.mem_sUnion.mp (uC₂ ▸ Set.mem_univ x₂) with ⟨C₂, hC₂, hx₂⟩
    exact ⟨C₁ ×ˢ C₂, ⟨C₁, hC₁, C₂, hC₂, rfl⟩, hx₁, hx₂⟩
  · ext ⟨x₁, x₂⟩
    simp only [Set.mem_sUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rcases Set.mem_sUnion.mp (uS₁ ▸ Set.mem_univ x₁) with ⟨S₁, hS₁, hx₁⟩
    rcases Set.mem_sUnion.mp (uS₂ ▸ Set.mem_univ x₂) with ⟨S₂, hS₂, hx₂⟩
    exact ⟨S₁ ×ˢ S₂, ⟨S₁, hS₁, S₂, hS₂, rfl⟩, hx₁, hx₂⟩
  · rintro _ ⟨C₁, hC₁, C₂, hC₂, rfl⟩ ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩ ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩ hne
    rw [conormalProd_adj]
    by_cases h1 : x₁ = y₁
    · right
      exact cl₂ C₂ hC₂ hx₂ hy₂ fun h2 ↦ hne (Prod.ext h1 h2)
    · left
      exact cl₁ C₁ hC₁ hx₁ hy₁ h1
  · rintro _ ⟨S₁, hS₁, S₂, hS₂, rfl⟩ ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩ ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩ _ hadj
    rw [conormalProd_adj] at hadj
    rcases hadj with h1 | h2
    · exact ind₁ S₁ hS₁ hx₁ hy₁ h1.ne h1
    · exact ind₂ S₂ hS₂ hx₂ hy₂ h2.ne h2
  · rintro _ ⟨C₁, hC₁, C₂, hC₂, rfl⟩ _ ⟨S₁, hS₁, S₂, hS₂, rfl⟩
    rcases int₁ C₁ hC₁ S₁ hS₁ with ⟨x₁, hxC₁, hxS₁⟩
    rcases int₂ C₂ hC₂ S₂ hS₂ with ⟨x₂, hxC₂, hxS₂⟩
    exact ⟨(x₁, x₂), ⟨hxC₁, hxC₂⟩, ⟨hxS₁, hxS₂⟩⟩

/-! ### Cycle-graph triangle-freeness, independence bound, and normality of `C₉` -/

/-- Every cycle graph `cycleGraph n` with `4 ≤ n` is triangle-free (`CliqueFree 3`). -/
theorem cliqueFree_three_cycleGraph {n : ℕ} (hn : 4 ≤ n) : (cycleGraph n).CliqueFree 3 := by
  intro s hs
  rcases is3Clique_iff.mp hs with ⟨a, b, c, hab, hac, hbc, rfl⟩
  rcases n with _ | _ | _ | m
  · omega
  · omega
  · omega
  · rw [cycleGraph_adj'] at hab hac hbc
    have ha := a.isLt
    have hb := b.isLt
    have hc := c.isLt
    have sub_eq : ∀ x y : Fin (m + 3), (x - y).val = 1 →
        x.val = y.val + 1 ∨ (y.val = m + 2 ∧ x.val = 0) := by
      intro x y hxy
      by_cases hle : y ≤ x
      · rw [Fin.sub_val_of_le hle] at hxy
        exact Or.inl (by omega)
      · have hlt : x < y := not_le.mp hle
        rw [Fin.coe_sub_iff_lt.mpr hlt] at hxy
        exact Or.inr ⟨by omega, by omega⟩
    rcases hab with h1 | h1 <;> rcases hac with h2 | h2 <;> rcases hbc with h3 | h3
    all_goals
      have e1 := sub_eq _ _ h1
      have e2 := sub_eq _ _ h2
      have e3 := sub_eq _ _ h3
      omega

/-- In `cycleGraph n` with `3 ≤ n`, every independent set `S` satisfies `2 * #S ≤ n`. -/
theorem two_mul_card_le_of_isIndepSet_cycleGraph {n : ℕ} (hn : 3 ≤ n) {S : Finset (Fin n)}
    (hS : (cycleGraph n).IsIndepSet (S : Set (Fin n))) : 2 * #S ≤ n := by
  rcases n with _ | _ | _ | m
  · omega
  · omega
  · omega
  · let shift : Fin (m + 3) ↪ Fin (m + 3) :=
      { toFun := fun x ↦ x + 1
        inj' := fun _ _ h ↦ add_right_cancel h }
    have hdisj : Disjoint S (S.map shift) := by
      rw [Finset.disjoint_left]
      intro y hyS hyMap
      rcases Finset.mem_map.mp hyMap with ⟨x, hxS, rfl⟩
      have hne : x ≠ x + 1 := by
        intro heq
        have h1 : (1 : Fin (m + 3)) = 0 :=
          add_left_cancel (a := x) (b := 1) (c := 0) (by simpa using heq.symm)
        rw [Fin.ext_iff] at h1
        simp at h1
      have hadj : (cycleGraph (m + 3)).Adj x (x + 1) := by
        rw [cycleGraph_adj']
        right
        simp
      exact hS hxS hyS hne hadj
    calc
      2 * #S = #S + #(S.map shift) := by simp [two_mul]
      _ = #(S ∪ S.map shift) := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ #(Finset.univ : Finset (Fin (m + 3))) := Finset.card_le_univ _
      _ = m + 3 := Fintype.card_fin (m + 3)

/-- For `3 ≤ n`, the independence number of `cycleGraph n` is at most `n / 2`. -/
theorem indepNum_cycleGraph_le {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).indepNum ≤ n / 2 := by
  obtain ⟨S, hS⟩ := (cycleGraph n).exists_isNIndepSet_indepNum
  have h2 := two_mul_card_le_of_isIndepSet_cycleGraph hn hS.1
  rw [hS.2] at h2
  omega

/-- The 9-cycle `cycleGraph 9` is normal (providing the smallest odd hole that is normal yet
non-bipartite and imperfect). -/
theorem isNormal_cycleGraph_nine : IsNormal (cycleGraph 9) := by
  let cL : List (List (Fin 9)) := [[8, 0], [0, 1], [2, 3], [3, 4], [5, 6], [6, 7]]
  let sL : List (List (Fin 9)) := [[0, 2, 4, 6], [3, 5, 7, 0], [6, 8, 1, 3]]
  let toSet (L : List (Fin 9)) : Set (Fin 9) := {x | x ∈ L}
  refine ⟨toSet '' {L | L ∈ cL}, toSet '' {L | L ∈ sL}, ?_, ?_, ?_, ?_, ?_⟩
  · ext v
    simp only [toSet, Set.mem_sUnion, Set.mem_image, Set.mem_ofPred_eq, exists_exists_and_eq_and,
      Set.mem_univ, iff_true]
    exact (by decide : ∀ v : Fin 9, ∃ L ∈ cL, v ∈ L) v
  · ext v
    simp only [toSet, Set.mem_sUnion, Set.mem_image, Set.mem_ofPred_eq, exists_exists_and_eq_and,
      Set.mem_univ, iff_true]
    exact (by decide : ∀ v : Fin 9, ∃ L ∈ sL, v ∈ L) v
  · rintro _ ⟨L, hLm, rfl⟩ x hx y hy hne
    exact (by decide : ∀ L ∈ cL, ∀ x ∈ L, ∀ y ∈ L, x ≠ y → (cycleGraph 9).Adj x y)
      L hLm x hx y hy hne
  · rintro _ ⟨L, hLm, rfl⟩ x hx y hy hne
    exact (by decide : ∀ L ∈ sL, ∀ x ∈ L, ∀ y ∈ L, x ≠ y → ¬ (cycleGraph 9).Adj x y)
      L hLm x hx y hy hne
  · rintro _ ⟨L₁, h1, rfl⟩ _ ⟨L₂, h2, rfl⟩
    exact (by decide : ∀ L₁ ∈ cL, ∀ L₂ ∈ sL, ∃ x : Fin 9, x ∈ L₁ ∧ x ∈ L₂) L₁ h1 L₂ h2

end NormalGraph

end PaperLib.SimpleGraph
