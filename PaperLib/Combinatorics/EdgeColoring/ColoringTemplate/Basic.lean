module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling

/-!
# Edge-Coloring Templates and Realization Counting

This module develops edge-coloring templates (`SimpleGraph.ColoringTemplate`,
`SimpleGraph.TopColoringTemplate`) on simple graphs `G : SimpleGraph V` and complete graphs
`⊤ : SimpleGraph V`, together with template compatibility (`SimpleGraph.EdgeLabeling.ConformsTo`),
subtemplate containment (`SimpleGraph.EdgeLabeling.IsSubtemplate`), nonemptiness and palette-size
bounds (`SimpleGraph.EdgeLabeling.IsNonemptyTemplate`,
`SimpleGraph.EdgeLabeling.IsBoundedTemplate`), algebraic template constructors (`singleton`,
`const`, `mapColor`, `inter`, `union`), and exact and upper-bound realization counting formulas.

## Main declarations

- **Templates & compatibility**: `SimpleGraph.ColoringTemplate`,
  `SimpleGraph.TopColoringTemplate`, `SimpleGraph.EdgeLabeling.ConformsTo`,
  `SimpleGraph.EdgeLabeling.IsSubtemplate`, `SimpleGraph.EdgeLabeling.IsNonemptyTemplate`,
  `SimpleGraph.EdgeLabeling.IsBoundedTemplate`, `SimpleGraph.ColoringTemplate.singleton`,
  `SimpleGraph.ColoringTemplate.const`, `SimpleGraph.ColoringTemplate.mapColor`,
  `SimpleGraph.ColoringTemplate.inter`, `SimpleGraph.ColoringTemplate.union`.
- **Realization counting**: `SimpleGraph.ColoringTemplate.equivPi`,
  `SimpleGraph.ColoringTemplate.instFiniteConformsTo`,
  `SimpleGraph.ColoringTemplate.natCard_conformsTo`,
  `SimpleGraph.ColoringTemplate.card_conformsTo`,
  `SimpleGraph.ColoringTemplate.natCard_conformsTo_le_pow`,
  `SimpleGraph.ColoringTemplate.natCard_conformsTo_le_split`,
  `SimpleGraph.ColoringTemplate.natCard_conformsTo_pos`,
  `SimpleGraph.TopColoringTemplate.natCard_conformsTo_le_pow`.
- **Concrete `[Nontrivial]` witnesses**: `SimpleGraph.topFinThreeSingleZeroTemplate`,
  `SimpleGraph.topFinThreeEmptyTemplate`,
  `SimpleGraph.exists_conformsTo_and_not_conformsTo_top_fin_three`,
  `SimpleGraph.isNonemptyTemplate_topFinThreeSingleZeroTemplate`,
  `SimpleGraph.not_isNonemptyTemplate_topFinThreeEmptyTemplate`,
  `SimpleGraph.isBoundedTemplate_one_topFinThreeSingleZeroTemplate`,
  `SimpleGraph.not_isBoundedTemplate_one_const_pair_top_fin_three`.
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Coloring Templates, Compatibility, and Palette Bounds -/

section TemplateDefs

variable {V V' K K' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- A coloring template on `G : SimpleGraph V` with colors in `K` assigns to each edge of `G` a
finite set of allowed colors. -/
abbrev ColoringTemplate (G : SimpleGraph V) (K : Type*) :=
  G.EdgeLabeling (Finset K)

/-- A coloring template on the complete graph `⊤ : SimpleGraph V` with colors in `K`. -/
abbrev TopColoringTemplate (V K : Type*) :=
  TopEdgeLabeling V (Finset K)

namespace EdgeLabeling

/-- An edge labeling `C : G.EdgeLabeling K` conforms to (realizes) a coloring template `T` if
every edge receives an allowed color from `T`. -/
def ConformsTo (C : G.EdgeLabeling K) (T : G.ColoringTemplate K) : Prop :=
  ∀ e : G.edgeSet, C e ∈ T e

/-- Definitional expansion of `EdgeLabeling.ConformsTo`. -/
lemma conformsTo_def (C : G.EdgeLabeling K) (T : G.ColoringTemplate K) :
    C.ConformsTo T = (∀ e : G.edgeSet, C e ∈ T e) :=
  rfl

/-- Membership characterization of `EdgeLabeling.ConformsTo`. -/
@[simp, grind =]
lemma conformsTo_iff {C : G.EdgeLabeling K} {T : G.ColoringTemplate K} :
    C.ConformsTo T ↔ ∀ e : G.edgeSet, C e ∈ T e :=
  Iff.rfl

/-- Vertex-pair characterization of `EdgeLabeling.ConformsTo`. -/
lemma conformsTo_iff_get {C : G.EdgeLabeling K} {T : G.ColoringTemplate K} :
    C.ConformsTo T ↔ ∀ ⦃u v : V⦄ (h : G.Adj u v), C.get u v h ∈ T.get u v h := by
  refine ⟨fun hC u v huv ↦ hC ⟨s(u, v), huv⟩, fun hC ⟨e, he⟩ ↦ ?_⟩
  induction e using Sym2.inductionOn with
  | hf u v => exact hC he

/-- Extracting the allowed-color membership on a given edge from `C.ConformsTo T`. -/
lemma ConformsTo.get {C : G.EdgeLabeling K} {T : G.ColoringTemplate K}
    (hCT : C.ConformsTo T) {u v : V} (h : G.Adj u v) : C.get u v h ∈ T.get u v h :=
  hCT ⟨s(u, v), h⟩

/-- Pulling back a coloring along a graph homomorphism preserves template compatibility. -/
lemma ConformsTo.pullback {C : G.EdgeLabeling K} {T : G.ColoringTemplate K}
    (hCT : C.ConformsTo T) (f : G' →g G) : (C.pullback f).ConformsTo (T.pullback f) :=
  fun e ↦ hCT (f.mapEdgeSet e)

/-- Restricting a coloring to a subgraph `H ≤ G` preserves template compatibility. -/
lemma ConformsTo.ofLE {H : SimpleGraph V} (hle : H ≤ G) {C : G.EdgeLabeling K}
    {T : G.ColoringTemplate K} (hCT : C.ConformsTo T) :
    (C.pullback (.ofLE hle)).ConformsTo (T.pullback (.ofLE hle)) :=
  hCT.pullback (.ofLE hle)

/-- Post-composing a coloring with `g : K → K'` conforms to the image template. -/
lemma ConformsTo.compRight [DecidableEq K'] {C : G.EdgeLabeling K} {T : G.ColoringTemplate K}
    (hCT : C.ConformsTo T) (g : K → K') :
    (C.compRight g).ConformsTo (T.compRight (Finset.image g)) :=
  fun e ↦ Finset.mem_image_of_mem g (hCT e)

/-- Template containment `T₁ ≤ T₂`: every edge palette of `T₁` is a subset of the corresponding
edge palette of `T₂`. -/
def IsSubtemplate (T₁ T₂ : G.ColoringTemplate K) : Prop :=
  ∀ e : G.edgeSet, T₁ e ⊆ T₂ e

/-- Definitional expansion of `EdgeLabeling.IsSubtemplate`. -/
lemma isSubtemplate_def (T₁ T₂ : G.ColoringTemplate K) :
    T₁.IsSubtemplate T₂ = (∀ e : G.edgeSet, T₁ e ⊆ T₂ e) :=
  rfl

/-- Characterization of `EdgeLabeling.IsSubtemplate`. -/
@[simp, grind =]
lemma isSubtemplate_iff {T₁ T₂ : G.ColoringTemplate K} :
    T₁.IsSubtemplate T₂ ↔ ∀ e : G.edgeSet, T₁ e ⊆ T₂ e :=
  Iff.rfl

lemma isSubtemplate_refl (T : G.ColoringTemplate K) : T.IsSubtemplate T :=
  fun _ ↦ Finset.Subset.rfl

lemma IsSubtemplate.trans {T₁ T₂ T₃ : G.ColoringTemplate K} (h₁₂ : T₁.IsSubtemplate T₂)
    (h₂₃ : T₂.IsSubtemplate T₃) : T₁.IsSubtemplate T₃ :=
  fun e ↦ (h₁₂ e).trans (h₂₃ e)

lemma IsSubtemplate.antisymm {T₁ T₂ : G.ColoringTemplate K} (h₁₂ : T₁.IsSubtemplate T₂)
    (h₂₁ : T₂.IsSubtemplate T₁) : T₁ = T₂ := by
  funext e
  exact Finset.Subset.antisymm (h₁₂ e) (h₂₁ e)

lemma IsSubtemplate.conformsTo {T₁ T₂ : G.ColoringTemplate K} (h₁₂ : T₁.IsSubtemplate T₂)
    {C : G.EdgeLabeling K} (hC : C.ConformsTo T₁) : C.ConformsTo T₂ :=
  fun e ↦ h₁₂ e (hC e)

lemma IsSubtemplate.pullback {T₁ T₂ : G.ColoringTemplate K} (h₁₂ : T₁.IsSubtemplate T₂)
    (f : G' →g G) : (T₁.pullback f).IsSubtemplate (T₂.pullback f) :=
  fun e ↦ h₁₂ (f.mapEdgeSet e)

/-- A coloring template `T` is nonempty if every edge has at least one allowed color. -/
def IsNonemptyTemplate (T : G.ColoringTemplate K) : Prop :=
  ∀ e : G.edgeSet, (T e).Nonempty

/-- Definitional expansion of `EdgeLabeling.IsNonemptyTemplate`. -/
lemma isNonemptyTemplate_def (T : G.ColoringTemplate K) :
    T.IsNonemptyTemplate = (∀ e : G.edgeSet, (T e).Nonempty) :=
  rfl

/-- Characterization of `EdgeLabeling.IsNonemptyTemplate`. -/
@[simp, grind =]
lemma isNonemptyTemplate_iff {T : G.ColoringTemplate K} :
    T.IsNonemptyTemplate ↔ ∀ e : G.edgeSet, (T e).Nonempty :=
  Iff.rfl

lemma isNonemptyTemplate_iff_get {T : G.ColoringTemplate K} :
    T.IsNonemptyTemplate ↔ ∀ ⦃u v : V⦄ (h : G.Adj u v), (T.get u v h).Nonempty := by
  refine ⟨fun hT u v huv ↦ hT ⟨s(u, v), huv⟩, fun hT ⟨e, he⟩ ↦ ?_⟩
  induction e using Sym2.inductionOn with
  | hf u v => exact hT he

/-- A template `T` is nonempty on every edge if and only if it admits at least one conforming
edge labeling. -/
theorem isNonemptyTemplate_iff_exists_conformsTo {T : G.ColoringTemplate K} :
    T.IsNonemptyTemplate ↔ ∃ C : G.EdgeLabeling K, C.ConformsTo T := by
  classical
  constructor
  · intro hT
    exact ⟨fun e ↦ (hT e).choose, fun e ↦ (hT e).choose_spec⟩
  · rintro ⟨C, hC⟩ e
    exact ⟨C e, hC e⟩

lemma IsNonemptyTemplate.mono {T₁ T₂ : G.ColoringTemplate K} (h₁₂ : T₁.IsSubtemplate T₂)
    (hT₁ : T₁.IsNonemptyTemplate) : T₂.IsNonemptyTemplate :=
  fun e ↦ (hT₁ e).mono (h₁₂ e)

lemma IsNonemptyTemplate.pullback {T : G.ColoringTemplate K} (hT : T.IsNonemptyTemplate)
    (f : G' →g G) : (T.pullback f).IsNonemptyTemplate :=
  fun e ↦ hT (f.mapEdgeSet e)

/-- A coloring template `T` is `m`-bounded if every edge is assigned at most `m` allowed
colors. -/
def IsBoundedTemplate (T : G.ColoringTemplate K) (m : ℕ) : Prop :=
  ∀ e : G.edgeSet, (T e).card ≤ m

/-- Definitional expansion of `EdgeLabeling.IsBoundedTemplate`. -/
lemma isBoundedTemplate_def (T : G.ColoringTemplate K) (m : ℕ) :
    T.IsBoundedTemplate m = (∀ e : G.edgeSet, (T e).card ≤ m) :=
  rfl

/-- Characterization of `EdgeLabeling.IsBoundedTemplate`. -/
@[simp, grind =]
lemma isBoundedTemplate_iff {T : G.ColoringTemplate K} {m : ℕ} :
    T.IsBoundedTemplate m ↔ ∀ e : G.edgeSet, (T e).card ≤ m :=
  Iff.rfl

lemma isBoundedTemplate_iff_get {T : G.ColoringTemplate K} {m : ℕ} :
    T.IsBoundedTemplate m ↔ ∀ ⦃u v : V⦄ (h : G.Adj u v), (T.get u v h).card ≤ m := by
  refine ⟨fun hT u v huv ↦ hT ⟨s(u, v), huv⟩, fun hT ⟨e, he⟩ ↦ ?_⟩
  induction e using Sym2.inductionOn with
  | hf u v => exact hT he

lemma IsBoundedTemplate.mono_bound {T : G.ColoringTemplate K} {m₁ m₂ : ℕ}
    (hT : T.IsBoundedTemplate m₁) (hm : m₁ ≤ m₂) : T.IsBoundedTemplate m₂ :=
  fun e ↦ (hT e).trans hm

lemma IsBoundedTemplate.of_isSubtemplate {T₁ T₂ : G.ColoringTemplate K} {m : ℕ}
    (h₁₂ : T₁.IsSubtemplate T₂) (hT₂ : T₂.IsBoundedTemplate m) : T₁.IsBoundedTemplate m :=
  fun e ↦ (Finset.card_le_card (h₁₂ e)).trans (hT₂ e)

lemma IsBoundedTemplate.pullback {T : G.ColoringTemplate K} {m : ℕ}
    (hT : T.IsBoundedTemplate m) (f : G' →g G) : (T.pullback f).IsBoundedTemplate m :=
  fun e ↦ hT (f.mapEdgeSet e)

end EdgeLabeling

namespace ColoringTemplate

/-- The singleton template associated to an edge labeling `C`, allowing only `C e` on each edge
`e`. -/
def singleton (C : G.EdgeLabeling K) : G.ColoringTemplate K :=
  C.compRight ({·})

/-- Definitional expansion of `ColoringTemplate.singleton`. -/
lemma singleton_def (C : G.EdgeLabeling K) : singleton C = C.compRight ({·}) :=
  rfl

@[simp, grind =]
lemma singleton_apply (C : G.EdgeLabeling K) (e : G.edgeSet) : singleton C e = {C e} :=
  rfl

lemma singleton_get (C : G.EdgeLabeling K) {u v : V} (h : G.Adj u v) :
    (singleton C).get u v h = {C.get u v h} :=
  rfl

/-- An edge labeling `C'` conforms to `singleton C` if and only if `C' = C`. -/
lemma conformsTo_singleton_iff {C C' : G.EdgeLabeling K} :
    C'.ConformsTo (singleton C) ↔ C' = C := by
  simp only [EdgeLabeling.conformsTo_iff, singleton_apply, Finset.mem_singleton]
  exact ⟨fun h ↦ funext h, fun h e ↦ congrArg (fun f : G.EdgeLabeling K ↦ f e) h⟩

lemma isNonemptyTemplate_singleton (C : G.EdgeLabeling K) :
    (singleton C).IsNonemptyTemplate :=
  fun e ↦ Finset.singleton_nonempty (C e)

lemma isBoundedTemplate_singleton (C : G.EdgeLabeling K) {m : ℕ} (hm : 1 ≤ m) :
    (singleton C).IsBoundedTemplate m :=
  fun e ↦ by simpa using hm

/-- The constant template on `G` allowing the same palette `S : Finset K` on every edge. -/
def const (G : SimpleGraph V) (S : Finset K) : G.ColoringTemplate K :=
  fun _ ↦ S

/-- Definitional expansion of `ColoringTemplate.const`. -/
lemma const_def (G : SimpleGraph V) (S : Finset K) :
    const G S = (fun _ : G.edgeSet ↦ S) :=
  rfl

@[simp, grind =]
lemma const_apply (G : SimpleGraph V) (S : Finset K) (e : G.edgeSet) : const G S e = S :=
  rfl

lemma const_get (G : SimpleGraph V) (S : Finset K) {u v : V} (h : G.Adj u v) :
    (const G S).get u v h = S :=
  rfl

lemma conformsTo_const_iff {C : G.EdgeLabeling K} {S : Finset K} :
    C.ConformsTo (const G S) ↔ ∀ e : G.edgeSet, C e ∈ S :=
  Iff.rfl

lemma isNonemptyTemplate_const_iff [Nonempty G.edgeSet] {S : Finset K} :
    (const G S).IsNonemptyTemplate ↔ S.Nonempty :=
  ⟨fun h ↦ h (Classical.arbitrary G.edgeSet), fun h _ ↦ h⟩

lemma isBoundedTemplate_const_iff [Nonempty G.edgeSet] {S : Finset K} {m : ℕ} :
    (const G S).IsBoundedTemplate m ↔ S.card ≤ m :=
  ⟨fun h ↦ h (Classical.arbitrary G.edgeSet), fun h _ ↦ h⟩

/-- Mapping the color palette of a template `T` along `g : K → K'`. -/
def mapColor [DecidableEq K'] (T : G.ColoringTemplate K) (g : K → K') :
    G.ColoringTemplate K' :=
  T.compRight (Finset.image g)

/-- Definitional expansion of `ColoringTemplate.mapColor`. -/
lemma mapColor_def [DecidableEq K'] (T : G.ColoringTemplate K) (g : K → K') :
    T.mapColor g = T.compRight (Finset.image g) :=
  rfl

@[simp, grind =]
lemma mapColor_apply [DecidableEq K'] (T : G.ColoringTemplate K) (g : K → K')
    (e : G.edgeSet) : T.mapColor g e = (T e).image g :=
  rfl

lemma mapColor_get [DecidableEq K'] (T : G.ColoringTemplate K) (g : K → K') {u v : V}
    (h : G.Adj u v) : (T.mapColor g).get u v h = (T.get u v h).image g :=
  rfl

lemma isBoundedTemplate_mapColor [DecidableEq K'] {T : G.ColoringTemplate K} {m : ℕ}
    (hT : T.IsBoundedTemplate m) (g : K → K') : (T.mapColor g).IsBoundedTemplate m :=
  fun e ↦ Finset.card_image_le.trans (hT e)

/-- Pointwise intersection of two coloring templates on `G`. -/
def inter [DecidableEq K] (T₁ T₂ : G.ColoringTemplate K) : G.ColoringTemplate K :=
  fun e ↦ T₁ e ∩ T₂ e

/-- Definitional expansion of `ColoringTemplate.inter`. -/
lemma inter_def [DecidableEq K] (T₁ T₂ : G.ColoringTemplate K) :
    T₁.inter T₂ = (fun e ↦ T₁ e ∩ T₂ e) :=
  rfl

@[simp, grind =]
lemma inter_apply [DecidableEq K] (T₁ T₂ : G.ColoringTemplate K) (e : G.edgeSet) :
    (T₁.inter T₂) e = T₁ e ∩ T₂ e :=
  rfl

lemma conformsTo_inter_iff [DecidableEq K] {C : G.EdgeLabeling K}
    {T₁ T₂ : G.ColoringTemplate K} :
    C.ConformsTo (T₁.inter T₂) ↔ C.ConformsTo T₁ ∧ C.ConformsTo T₂ := by
  simp [EdgeLabeling.conformsTo_iff, forall_and]

/-- Pointwise union of two coloring templates on `G`. -/
def union [DecidableEq K] (T₁ T₂ : G.ColoringTemplate K) : G.ColoringTemplate K :=
  fun e ↦ T₁ e ∪ T₂ e

/-- Definitional expansion of `ColoringTemplate.union`. -/
lemma union_def [DecidableEq K] (T₁ T₂ : G.ColoringTemplate K) :
    T₁.union T₂ = (fun e ↦ T₁ e ∪ T₂ e) :=
  rfl

@[simp, grind =]
lemma union_apply [DecidableEq K] (T₁ T₂ : G.ColoringTemplate K) (e : G.edgeSet) :
    (T₁.union T₂) e = T₁ e ∪ T₂ e :=
  rfl

lemma isSubtemplate_union_left [DecidableEq K] (T₁ T₂ : G.ColoringTemplate K) :
    T₁.IsSubtemplate (T₁.union T₂) :=
  fun _ ↦ Finset.subset_union_left

lemma isSubtemplate_union_right [DecidableEq K] (T₁ T₂ : G.ColoringTemplate K) :
    T₂.IsSubtemplate (T₁.union T₂) :=
  fun _ ↦ Finset.subset_union_right

end ColoringTemplate

end TemplateDefs

/-! ### 2. Realization Counting for Coloring Templates -/

section RealizationCounting

variable {V K : Type*} {G : SimpleGraph V}

namespace ColoringTemplate

/-- Canonical equivalence between edge colorings conforming to `T` and dependent choices of a
color from `T e` for each edge `e`. -/
def equivPi (T : G.ColoringTemplate K) :
    {C : G.EdgeLabeling K // C.ConformsTo T} ≃ ∀ e : G.edgeSet, {c : K // c ∈ T e} where
  toFun C e := ⟨C.1 e, C.2 e⟩
  invFun f := ⟨fun e ↦ (f e).1, fun e ↦ (f e).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma equivPi_apply (T : G.ColoringTemplate K)
    (C : {C : G.EdgeLabeling K // C.ConformsTo T}) (e : G.edgeSet) :
    (T.equivPi C e).1 = C.1 e :=
  rfl

@[simp]
lemma equivPi_symm_apply (T : G.ColoringTemplate K)
    (f : ∀ e : G.edgeSet, {c : K // c ∈ T e}) (e : G.edgeSet) :
    ((T.equivPi.symm f).1) e = (f e).1 :=
  rfl

/-- On a graph with finitely many edges, the subtype of edge colorings conforming to any
coloring template is finite (even if the color type `K` is infinite). -/
instance instFiniteConformsTo [Finite G.edgeSet] (T : G.ColoringTemplate K) :
    Finite {C : G.EdgeLabeling K // C.ConformsTo T} := by
  have : ∀ e : G.edgeSet, Finite {c : K // c ∈ T e} := fun e ↦ (T e).finite_toSet
  exact Finite.of_equiv (∀ e : G.edgeSet, {c : K // c ∈ T e}) T.equivPi.symm

private lemma nat_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (h : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Nat.mul_le_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Exact `Nat.card` product formula for the number of edge colorings conforming to `T`. -/
theorem natCard_conformsTo [Fintype G.edgeSet] (T : G.ColoringTemplate K) :
    Nat.card {C : G.EdgeLabeling K // C.ConformsTo T} = ∏ e : G.edgeSet, (T e).card := by
  classical
  have : ∀ e : G.edgeSet, Finite {c : K // c ∈ T e} :=
    fun e ↦ Set.Finite.to_subtype (T e).finite_toSet
  have : ∀ e : G.edgeSet, Fintype {c : K // c ∈ T e} := fun e ↦ Fintype.ofFinite _
  rw [Nat.card_congr T.equivPi, Nat.card_eq_fintype_card, Fintype.card_pi]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [← Nat.card_eq_fintype_card]
  change Nat.card ((T e : Finset K) : Set K) = (T e).card
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- Exact product formula for the number of edge colorings conforming to a template `T` on a
graph with a `Fintype` edge set. -/
theorem card_conformsTo [Fintype G.edgeSet] (T : G.ColoringTemplate K)
    [Fintype {C : G.EdgeLabeling K // C.ConformsTo T}] :
    Fintype.card {C : G.EdgeLabeling K // C.ConformsTo T} = ∏ e : G.edgeSet, (T e).card := by
  rw [← Nat.card_eq_fintype_card, natCard_conformsTo]

/-- If `T` is `m`-bounded on a finite-edge graph `G`, then at most `m ^ |E(G)|` edge colorings
conform to `T`. -/
theorem natCard_conformsTo_le_pow [Fintype G.edgeSet] {T : G.ColoringTemplate K} {m : ℕ}
    (hm : T.IsBoundedTemplate m) :
    Nat.card {C : G.EdgeLabeling K // C.ConformsTo T} ≤ m ^ Fintype.card G.edgeSet := by
  rw [natCard_conformsTo]
  calc
    ∏ e : G.edgeSet, (T e).card ≤ ∏ _e : G.edgeSet, m :=
      nat_prod_le_prod Finset.univ _ _ fun e _ ↦ hm e
    _ = m ^ Fintype.card G.edgeSet := by simp

/-- Split product upper bound: if edges in `S` have at most `m₁` allowed colors and edges
outside `S` have at most `m₂` allowed colors, then the number of conforming colorings is at most
`m₁ ^ S.card * m₂ ^ (|E(G)| - S.card)`. -/
theorem natCard_conformsTo_le_split [Fintype G.edgeSet]
    {T : G.ColoringTemplate K} (S : Finset G.edgeSet) {m₁ m₂ : ℕ}
    (h₁ : ∀ e ∈ S, (T e).card ≤ m₁) (h₂ : ∀ e ∉ S, (T e).card ≤ m₂) :
    Nat.card {C : G.EdgeLabeling K // C.ConformsTo T} ≤
      m₁ ^ S.card * m₂ ^ (Fintype.card G.edgeSet - S.card) := by
  classical
  rw [natCard_conformsTo]
  have hsplit : (∏ e : G.edgeSet, (T e).card) =
      (∏ e ∈ S, (T e).card) * ∏ e ∈ Sᶜ, (T e).card := by
    rw [← Finset.prod_sdiff (Finset.subset_univ S)]
    simp [Finset.compl_eq_univ_sdiff, mul_comm]
  rw [hsplit]
  have hp₁ : ∏ e ∈ S, (T e).card ≤ m₁ ^ S.card := by
    calc
      ∏ e ∈ S, (T e).card ≤ ∏ _e ∈ S, m₁ := nat_prod_le_prod S _ _ h₁
      _ = m₁ ^ S.card := by simp
  have hp₂ : ∏ e ∈ Sᶜ, (T e).card ≤ m₂ ^ (Fintype.card G.edgeSet - S.card) := by
    calc
      ∏ e ∈ Sᶜ, (T e).card ≤ ∏ _e ∈ Sᶜ, m₂ :=
        nat_prod_le_prod Sᶜ _ _ fun e he ↦ h₂ e (Finset.mem_compl.mp he)
      _ = m₂ ^ Sᶜ.card := by simp
      _ = m₂ ^ (Fintype.card G.edgeSet - S.card) := by rw [Finset.card_compl]
  exact Nat.mul_le_mul hp₁ hp₂

/-- A nonempty template on a finite-edge graph has strictly positive realization count. -/
theorem natCard_conformsTo_pos [Finite G.edgeSet] {T : G.ColoringTemplate K}
    (hT : T.IsNonemptyTemplate) :
    0 < Nat.card {C : G.EdgeLabeling K // C.ConformsTo T} := by
  obtain ⟨C, hC⟩ := EdgeLabeling.isNonemptyTemplate_iff_exists_conformsTo.mp hT
  exact Nat.card_pos_iff.mpr ⟨⟨⟨C, hC⟩⟩, inferInstance⟩

end ColoringTemplate

/-- On a finite complete graph `K_V`, an `m`-bounded template admits at most
`m ^ (|V| choose 2)` conforming edge colorings. -/
theorem TopColoringTemplate.natCard_conformsTo_le_pow [Fintype V]
    {T : TopColoringTemplate V K} {m : ℕ} (hm : T.IsBoundedTemplate m) :
    Nat.card {C : TopEdgeLabeling V K // C.ConformsTo T} ≤ m ^ (Fintype.card V).choose 2 := by
  classical
  refine (ColoringTemplate.natCard_conformsTo_le_pow hm).trans_eq ?_
  rw [← Nat.card_eq_fintype_card]
  have h1 := SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := V)
  rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] at h1
  rw [h1]

end RealizationCounting

/-! ### 3. Concrete `[Nontrivial]` Template Witnesses on `Fin 3` -/

section BasicWitnesses

/-- Constant singleton palette `{0}` on the complete graph `⊤ : SimpleGraph (Fin 3)`. -/
def topFinThreeSingleZeroTemplate : TopColoringTemplate (Fin 3) (Fin 3) :=
  ColoringTemplate.const (⊤ : SimpleGraph (Fin 3)) {0}

/-- Constant empty palette `∅` on the complete graph `⊤ : SimpleGraph (Fin 3)`. -/
def topFinThreeEmptyTemplate : TopColoringTemplate (Fin 3) (Fin 3) :=
  ColoringTemplate.const (⊤ : SimpleGraph (Fin 3)) ∅

/-- Positive and negative `[Nontrivial]` witnesses for `EdgeLabeling.ConformsTo` on `Fin 3`. -/
theorem exists_conformsTo_and_not_conformsTo_top_fin_three :
    ∃ (T : TopColoringTemplate (Fin 3) (Fin 3)) (C₁ C₂ : TopEdgeLabeling (Fin 3) (Fin 3)),
      C₁.ConformsTo T ∧ ¬ C₂.ConformsTo T := by
  refine ⟨topFinThreeSingleZeroTemplate, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ by simp
    [topFinThreeSingleZeroTemplate], fun h ↦ ?_⟩
  have h01 : s((0 : Fin 3), 1) ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet := by decide
  have hm := h ⟨s(0, 1), h01⟩
  simp [topFinThreeSingleZeroTemplate] at hm

/-- Positive `[Nontrivial]` witness: `topFinThreeSingleZeroTemplate` is nonempty on every edge. -/
theorem isNonemptyTemplate_topFinThreeSingleZeroTemplate :
    topFinThreeSingleZeroTemplate.IsNonemptyTemplate :=
  fun _ ↦ Finset.singleton_nonempty 0

/-- Negative `[Nontrivial]` witness: `topFinThreeEmptyTemplate` is not a nonempty template. -/
theorem not_isNonemptyTemplate_topFinThreeEmptyTemplate :
    ¬ topFinThreeEmptyTemplate.IsNonemptyTemplate := by
  intro h
  have h01 : s((0 : Fin 3), 1) ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet := by decide
  simpa [topFinThreeEmptyTemplate] using h ⟨s(0, 1), h01⟩

/-- Positive `[Nontrivial]` witness: `topFinThreeSingleZeroTemplate` is `1`-bounded. -/
theorem isBoundedTemplate_one_topFinThreeSingleZeroTemplate :
    topFinThreeSingleZeroTemplate.IsBoundedTemplate 1 :=
  fun _ ↦ by simp [topFinThreeSingleZeroTemplate]

/-- Negative `[Nontrivial]` witness: the constant `{0, 1}` template on `⊤ : SimpleGraph (Fin 3)`
is not `1`-bounded. -/
theorem not_isBoundedTemplate_one_const_pair_top_fin_three :
    ¬ (ColoringTemplate.const (⊤ : SimpleGraph (Fin 3)) ({0, 1} : Finset (Fin 3))).IsBoundedTemplate
      1 := by
  intro h
  have h01 : s((0 : Fin 3), 1) ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet := by decide
  have hle := h ⟨s(0, 1), h01⟩
  simp at hle

end BasicWitnesses

end SimpleGraph
