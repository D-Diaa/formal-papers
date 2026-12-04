module

public import PaperLib.Combinatorics.GraphMinor.Bramble
public import PaperLib.Combinatorics.GraphMinor.ShallowMinor.Defs

/-!
# Depth-$r$ Brambles, $t$-Brambles, Tangles, and Touching-Set Distance Bounds

This module develops bounded-depth (shallow) bramble invariants and touching-set metric bounds on
`SimpleGraph`:

1. **Depth-`r` brambles (`PaperLib.SimpleGraph.IsShallowBramble`,
   `PaperLib.SimpleGraph.shallowBrambleNum`)**: brambles whose members each induce a subgraph of
   radius at most `r`, attainment, monotonicity, isomorphism invariance, and endpoints
   `shallowBrambleNum G ⊤ = brambleNumber G` and `shallowBrambleNum G 0 = G.cliqueNum`.
2. **Depth-`r` `t`-brambles (`PaperLib.SimpleGraph.IsShallowTBramble`,
   `PaperLib.SimpleGraph.shallowTBrambleNum`)**: depth-`r` brambles in which any `t` members
   intersect, arity antitonicity, and `shallowTBrambleNum G r 1 = shallowBrambleNum G r`.
3. **Depth-`r` tangles (`PaperLib.SimpleGraph.IsShallowTangle`,
   `PaperLib.SimpleGraph.shallowTangleNum`)**: depth-`r` brambles in which every triple either
   shares a vertex or meets a common edge of `G`, and
   `shallowTBrambleNum G r 3 ≤ shallowTangleNum G r` and
   `shallowTangleNum G r ≤ shallowBrambleNum G r`.
4. **Touching-set distance bounds**: uniform `3 * r + 1` and `4 * r + 1` bounds for touching
   radius-`≤ r` sets and unions of depth-`r` brambles.
5. **Concrete witnesses**: separations on `cycleGraph 4` and `completeGraph (Fin 3)`.

## Main definitions

* `PaperLib.SimpleGraph.IsShallowBramble`, `PaperLib.SimpleGraph.shallowBrambleNum`.
* `PaperLib.SimpleGraph.IsShallowTBramble`, `PaperLib.SimpleGraph.shallowTBrambleNum`.
* `PaperLib.SimpleGraph.IsShallowTangle`, `PaperLib.SimpleGraph.shallowTangleNum`.

## Main results

* `PaperLib.SimpleGraph.shallowBrambleNum_top_eq_brambleNumber`,
  `PaperLib.SimpleGraph.shallowBrambleNum_zero`.
* `PaperLib.SimpleGraph.shallowTBrambleNum_one_eq`,
  `PaperLib.SimpleGraph.shallowTBrambleNum_anti_arity`.
* `PaperLib.SimpleGraph.shallowTBrambleNum_three_le_shallowTangleNum`,
  `PaperLib.SimpleGraph.shallowTangleNum_le_shallowBrambleNum`.
* `PaperLib.SimpleGraph.edist_induce_le_three_mul_add_one_of_touches`,
  `PaperLib.SimpleGraph.edist_induce_compl_le_three_mul_add_one_of_touches`,
  `PaperLib.SimpleGraph.edist_induce_compl_le_four_mul_add_one_of_touches`,
  `PaperLib.SimpleGraph.radius_induce_sUnion_le_of_isShallowBramble`,
  `PaperLib.SimpleGraph.ediam_induce_sUnion_le_of_isShallowBramble`.

## References

* Jaroslav Nešetřil and Patrice Ossona de Mendez, *Sparsity: Graphs, Structures, and Algorithms*,
  Springer, 2012, DOI: 10.1007/978-3-642-27875-4.
* Reinhard Diestel, *Graph Theory* (5th ed.), Springer, 2017, DOI: 10.1007/978-3-662-53622-3.
* Neil Robertson and P. D. Seymour, *Graph minors. X. Obstructions to tree-decomposition*,
  Journal of Combinatorial Theory, Series B 52 (1991), no. 2, 153–190,
  DOI: 10.1016/0095-8956(91)90061-n.
* Zdeněk Dvořák and Sergey Norin, *Strongly Sublinear Separators and Polynomial Expansion*,
  SIAM Journal on Discrete Mathematics 30 (2016), no. 2, 1095–1101,
  DOI: 10.1137/15M1017569.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open PaperLib.SimpleGraph.Bramble

/-! ### Private metric helpers -/

section MetricHelpers

variable {U W V : Type*}

private lemma radius_anti {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) : G₂.radius ≤ G₁.radius := by
  cases isEmpty_or_nonempty V with
  | inl _ => rw [radius_eq_top_of_isEmpty, radius_eq_top_of_isEmpty]
  | inr _ =>
    obtain ⟨u, hu⟩ := G₁.exists_eccent_eq_radius
    refine G₂.radius_le_eccent.trans ((G₂.eccent_le_iff u G₁.radius).mpr fun v ↦ ?_)
    exact (edist_anti h).trans (G₁.edist_le_eccent.trans hu.le)

private lemma iso_radius_eq {G : SimpleGraph U} {H : SimpleGraph W} (e : G ≃g H) :
    G.radius = H.radius := by
  cases isEmpty_or_nonempty U with
  | inl _ =>
    have : IsEmpty W := e.symm.isEmpty
    rw [radius_eq_top_of_isEmpty, radius_eq_top_of_isEmpty]
  | inr _ =>
    have : Nonempty W := ⟨e (Classical.arbitrary U)⟩
    refine le_antisymm ?_ ?_
    · obtain ⟨w, hw⟩ := H.exists_eccent_eq_radius
      refine G.radius_le_eccent.trans ((G.eccent_le_iff (e.symm w) H.radius).mpr fun x ↦ ?_)
      simpa [← hw, ← e.edist_eq (e.symm w) x] using H.edist_le_eccent (u := w) (v := e x)
    · obtain ⟨u, hu⟩ := G.exists_eccent_eq_radius
      refine H.radius_le_eccent.trans ((H.eccent_le_iff (e u) G.radius).mpr fun y ↦ ?_)
      simpa [← hu, ← e.symm.edist_eq (e u) y] using G.edist_le_eccent (u := u) (v := e.symm y)

private lemma edist_induce_le_add_of_touches {G : SimpleGraph V} {U B₁ B₂ : Set V}
    (hB₁U : B₁ ⊆ U) (hB₂U : B₂ ⊆ U) (htouch : Touches G B₁ B₂) {u v : V}
    (hu : u ∈ U) (hv : v ∈ U) {d₁ d₂ : ℕ∞}
    (h₁ : ∀ (x : V) (hx : x ∈ B₁), (G.induce U).edist ⟨u, hu⟩ ⟨x, hB₁U hx⟩ ≤ d₁)
    (h₂ : ∀ (y : V) (hy : y ∈ B₂), (G.induce U).edist ⟨y, hB₂U hy⟩ ⟨v, hv⟩ ≤ d₂) :
    (G.induce U).edist ⟨u, hu⟩ ⟨v, hv⟩ ≤ d₁ + d₂ + 1 := by
  rcases htouch with ⟨z, hz₁, hz₂⟩ | ⟨z₁, hz₁, z₂, hz₂, hadj⟩
  · calc (G.induce U).edist ⟨u, hu⟩ ⟨v, hv⟩
        ≤ (G.induce U).edist ⟨u, hu⟩ ⟨z, hB₁U hz₁⟩ +
            (G.induce U).edist ⟨z, hB₂U hz₂⟩ ⟨v, hv⟩ := (G.induce U).edist_triangle
      _ ≤ d₁ + d₂ := add_le_add (h₁ z hz₁) (h₂ z hz₂)
      _ ≤ d₁ + d₂ + 1 := le_self_add
  · have hadj' : (G.induce U).Adj ⟨z₁, hB₁U hz₁⟩ ⟨z₂, hB₂U hz₂⟩ := hadj
    calc (G.induce U).edist ⟨u, hu⟩ ⟨v, hv⟩
        ≤ (G.induce U).edist ⟨u, hu⟩ ⟨z₁, hB₁U hz₁⟩ +
            ((G.induce U).edist ⟨z₁, hB₁U hz₁⟩ ⟨z₂, hB₂U hz₂⟩ +
              (G.induce U).edist ⟨z₂, hB₂U hz₂⟩ ⟨v, hv⟩) :=
          (G.induce U).edist_triangle.trans (add_le_add_right (G.induce U).edist_triangle _)
      _ ≤ d₁ + (1 + d₂) :=
          add_le_add (h₁ z₁ hz₁) (add_le_add (edist_eq_one_iff_adj.mpr hadj').le (h₂ z₂ hz₂))
      _ = d₁ + d₂ + 1 := by ring

end MetricHelpers

/-! ### Depth-r Brambles -/

section ShallowBrambles

variable {W V : Type*}

/-- A collection `ℬ : Set (Set V)` is a *depth-`r` bramble* in `G` if `ℬ` is a bramble in `G` and
every member `B ∈ ℬ` induces a subgraph of radius at most `r`. -/
@[expose]
def IsShallowBramble (G : SimpleGraph V) (r : ℕ∞) (ℬ : Set (Set V)) : Prop :=
  IsBramble G ℬ ∧ ∀ B ∈ ℬ, (G.induce B).radius ≤ r

lemma isShallowBramble_def (G : SimpleGraph V) (r : ℕ∞) (ℬ : Set (Set V)) :
    IsShallowBramble G r ℬ = (IsBramble G ℬ ∧ ∀ B ∈ ℬ, (G.induce B).radius ≤ r) := rfl

@[grind =]
lemma isShallowBramble_iff {G : SimpleGraph V} {r : ℕ∞} {ℬ : Set (Set V)} :
    IsShallowBramble G r ℬ ↔ IsBramble G ℬ ∧ ∀ B ∈ ℬ, (G.induce B).radius ≤ r := Iff.rfl

/-- Every depth-`r` bramble is a bramble. -/
theorem IsShallowBramble.isBramble {G : SimpleGraph V} {r : ℕ∞} {ℬ : Set (Set V)}
    (h : IsShallowBramble G r ℬ) : IsBramble G ℬ := h.1

/-- Every member of a depth-`r` bramble induces a subgraph of radius at most `r`. -/
theorem IsShallowBramble.radius_le {G : SimpleGraph V} {r : ℕ∞} {ℬ : Set (Set V)}
    (h : IsShallowBramble G r ℬ) {B : Set V} (hB : B ∈ ℬ) : (G.induce B).radius ≤ r := h.2 B hB

/-- The empty collection `∅` is a depth-`r` bramble in every simple graph `G`. -/
theorem isShallowBramble_empty (G : SimpleGraph V) (r : ℕ∞) : IsShallowBramble G r ∅ :=
  ⟨isBramble_empty G, fun _ h ↦ h.elim⟩

/-- For every vertex `v : V`, the singleton collection `{{v}}` is a depth-`r` bramble in `G`. -/
theorem isShallowBramble_singleton_singleton (G : SimpleGraph V) (r : ℕ∞) (v : V) :
    IsShallowBramble G r {{v}} := by
  refine ⟨isBramble_singleton_singleton G v, ?_⟩
  rintro B rfl
  rw [radius_eq_zero_iff.mpr ⟨⟨⟨v, rfl⟩⟩, inferInstance⟩]
  exact zero_le

/-- At radius `⊤`, depth-`⊤` brambles coincide with ordinary brambles. -/
theorem isShallowBramble_top_iff {G : SimpleGraph V} {ℬ : Set (Set V)} :
    IsShallowBramble G ⊤ ℬ ↔ IsBramble G ℬ :=
  ⟨fun h ↦ h.isBramble, fun h ↦ ⟨h, fun _ _ ↦ le_top⟩⟩

/-- Monotonicity of `PaperLib.SimpleGraph.IsShallowBramble` in the radius bound `r`. -/
theorem IsShallowBramble.mono_radius {G : SimpleGraph V} {r₁ r₂ : ℕ∞} {ℬ : Set (Set V)}
    (h : IsShallowBramble G r₁ ℬ) (hr : r₁ ≤ r₂) : IsShallowBramble G r₂ ℬ :=
  ⟨h.isBramble, fun _ hB ↦ (h.radius_le hB).trans hr⟩

/-- Monotonicity of `PaperLib.SimpleGraph.IsShallowBramble` under spanning supergraphs
`G₁ ≤ G₂`. -/
theorem IsShallowBramble.mono_graph {G₁ G₂ : SimpleGraph V} {r : ℕ∞} {ℬ : Set (Set V)}
    (hle : G₁ ≤ G₂) (h : IsShallowBramble G₁ r ℬ) : IsShallowBramble G₂ r ℬ :=
  ⟨h.isBramble.mono hle, fun B hB ↦
    (radius_anti (G₁ := G₁.induce B) (G₂ := G₂.induce B) fun _ _ hadj ↦ hle hadj).trans
      (h.radius_le hB)⟩

/-- Any subcollection of a depth-`r` bramble is a depth-`r` bramble. -/
theorem IsShallowBramble.subset {G : SimpleGraph V} {r : ℕ∞} {ℬ₁ ℬ₂ : Set (Set V)}
    (h : IsShallowBramble G r ℬ₂) (hsub : ℬ₁ ⊆ ℬ₂) : IsShallowBramble G r ℬ₁ :=
  ⟨h.isBramble.subset hsub, fun _ hB ↦ h.radius_le (hsub hB)⟩

/-- Graph isomorphism invariance of `PaperLib.SimpleGraph.IsShallowBramble`. -/
theorem Iso.isShallowBramble_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (r : ℕ∞) {ℬ : Set (Set V)} :
    IsShallowBramble G r ℬ ↔ IsShallowBramble H r (Set.image e '' ℬ) := by
  have hind (B : Set V) : (G.induce B).radius = (H.induce (e '' B)).radius :=
    iso_radius_eq { toEquiv := Equiv.Set.image e B e.injective, map_rel_iff' := e.map_rel_iff }
  refine ⟨fun h ↦ ⟨(Bramble.Iso.isBramble_iff e).mp h.isBramble, ?_⟩, fun h ↦
    ⟨(Bramble.Iso.isBramble_iff e).mpr h.isBramble, fun B hB ↦ ?_⟩⟩
  · rintro _ ⟨B, hB, rfl⟩; rw [← hind B]; exact h.radius_le hB
  · rw [hind B]; exact h.radius_le ⟨B, hB, rfl⟩

/-- The *depth-`r` bramble number* `shallowBrambleNum G r` of a finite graph `G` is the maximum
bramble order of a depth-`r` bramble of `G`. -/
@[expose]
noncomputable def shallowBrambleNum (G : SimpleGraph V) (r : ℕ∞) : ℕ :=
  sSup (brambleOrder '' {ℬ : Set (Set V) | IsShallowBramble G r ℬ})

lemma shallowBrambleNum_def (G : SimpleGraph V) (r : ℕ∞) :
    shallowBrambleNum G r = sSup (brambleOrder '' {ℬ : Set (Set V) | IsShallowBramble G r ℬ}) :=
  rfl

private lemma bddAbove_shallowBrambleNum [Finite V] (G : SimpleGraph V) (r : ℕ∞) :
    BddAbove (brambleOrder '' {ℬ : Set (Set V) | IsShallowBramble G r ℬ}) :=
  ⟨Nat.card V, by rintro _ ⟨_, hℬ, rfl⟩; exact hℬ.isBramble.brambleOrder_le_natCard⟩

/-- Every depth-`r` bramble `ℬ` satisfies `brambleOrder ℬ ≤ shallowBrambleNum G r`. -/
theorem IsShallowBramble.brambleOrder_le_shallowBrambleNum [Finite V] {G : SimpleGraph V}
    {r : ℕ∞} {ℬ : Set (Set V)} (h : IsShallowBramble G r ℬ) :
    brambleOrder ℬ ≤ shallowBrambleNum G r :=
  le_csSup (bddAbove_shallowBrambleNum G r) ⟨ℬ, h, rfl⟩

/-- Characterization of `shallowBrambleNum G r ≤ k`. -/
theorem shallowBrambleNum_le_iff [Finite V] {G : SimpleGraph V} {r : ℕ∞} {k : ℕ} :
    shallowBrambleNum G r ≤ k ↔ ∀ ℬ : Set (Set V), IsShallowBramble G r ℬ → brambleOrder ℬ ≤ k :=
  ⟨fun h _ hℬ ↦ hℬ.brambleOrder_le_shallowBrambleNum.trans h,
    fun h ↦ csSup_le ⟨brambleOrder (∅ : Set (Set V)), ∅, isShallowBramble_empty G r, rfl⟩
      (by rintro _ ⟨ℬ, hℬ, rfl⟩; exact h ℬ hℬ)⟩

/-- Every finite simple graph `G` admits a depth-`r` bramble attaining `shallowBrambleNum G r`. -/
theorem exists_isShallowBramble_brambleOrder_eq [Finite V] (G : SimpleGraph V) (r : ℕ∞) :
    ∃ ℬ : Set (Set V), IsShallowBramble G r ℬ ∧ brambleOrder ℬ = shallowBrambleNum G r :=
  Nat.sSup_mem (s := brambleOrder '' {ℬ : Set (Set V) | IsShallowBramble G r ℬ})
    ⟨brambleOrder (∅ : Set (Set V)), ∅, isShallowBramble_empty G r, rfl⟩
    (bddAbove_shallowBrambleNum G r)

/-- For every finite simple graph `G`, `shallowBrambleNum G r ≤ Nat.card V`. -/
theorem shallowBrambleNum_le_natCard [Finite V] (G : SimpleGraph V) (r : ℕ∞) :
    shallowBrambleNum G r ≤ Nat.card V :=
  shallowBrambleNum_le_iff.mpr fun _ hℬ ↦ hℬ.isBramble.brambleOrder_le_natCard

/-- For every nonempty finite simple graph `G`, `1 ≤ shallowBrambleNum G r`. -/
theorem one_le_shallowBrambleNum [Finite V] [Nonempty V] (G : SimpleGraph V) (r : ℕ∞) :
    1 ≤ shallowBrambleNum G r := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact (brambleOrder_singleton_singleton v) ▸
    (isShallowBramble_singleton_singleton G r v).brambleOrder_le_shallowBrambleNum

/-- At radius `⊤`, the shallow bramble number equals the ordinary bramble number. -/
theorem shallowBrambleNum_top_eq_brambleNumber (G : SimpleGraph V) :
    shallowBrambleNum G ⊤ = brambleNumber G := by
  simp only [shallowBrambleNum_def, brambleNumber_def, isShallowBramble_top_iff]

/-- Monotonicity of `PaperLib.SimpleGraph.shallowBrambleNum` in the radius bound `r`. -/
theorem shallowBrambleNum_mono [Finite V] (G : SimpleGraph V) {r₁ r₂ : ℕ∞} (hr : r₁ ≤ r₂) :
    shallowBrambleNum G r₁ ≤ shallowBrambleNum G r₂ :=
  shallowBrambleNum_le_iff.mpr fun _ hℬ ↦ (hℬ.mono_radius hr).brambleOrder_le_shallowBrambleNum

/-- Monotonicity of `PaperLib.SimpleGraph.shallowBrambleNum` under spanning supergraphs
`G₁ ≤ G₂`. -/
theorem shallowBrambleNum_mono_graph [Finite V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (r : ℕ∞) : shallowBrambleNum G₁ r ≤ shallowBrambleNum G₂ r :=
  shallowBrambleNum_le_iff.mpr fun _ hℬ ↦ (hℬ.mono_graph hle).brambleOrder_le_shallowBrambleNum

/-- Graph isomorphism invariance of `PaperLib.SimpleGraph.shallowBrambleNum`. -/
theorem Iso.shallowBrambleNum_eq [Finite W] [Finite V] {G₁ : SimpleGraph W} {G₂ : SimpleGraph V}
    (e : G₁ ≃g G₂) (r : ℕ∞) : shallowBrambleNum G₁ r = shallowBrambleNum G₂ r := by
  refine le_antisymm ?_ ?_
  · refine shallowBrambleNum_le_iff.mpr fun ℬ hℬ ↦ ?_
    rw [← brambleOrder_image_equiv e.toEquiv ℬ]
    exact ((Iso.isShallowBramble_iff e r).mp hℬ).brambleOrder_le_shallowBrambleNum
  · refine shallowBrambleNum_le_iff.mpr fun ℬ hℬ ↦ ?_
    rw [← brambleOrder_image_equiv e.symm.toEquiv ℬ]
    exact ((Iso.isShallowBramble_iff e.symm r).mp hℬ).brambleOrder_le_shallowBrambleNum

/-- At depth `0`, the shallow bramble number equals the clique number `G.cliqueNum`. -/
theorem shallowBrambleNum_zero [Finite V] (G : SimpleGraph V) :
    shallowBrambleNum G 0 = G.cliqueNum := by
  classical
  refine le_antisymm ?_ ?_
  · refine shallowBrambleNum_le_iff.mpr fun ℬ hℬ ↦ ?_
    have hsing : ∀ B ∈ ℬ, ∃ v : V, B = {v} := fun B hB ↦ by
      have hsub : Subsingleton B :=
        (radius_eq_zero_iff.mp (le_antisymm (hℬ.radius_le hB) zero_le)).2
      obtain ⟨v, hv⟩ := hℬ.isBramble.nonempty_of_mem hB
      exact ⟨v, Set.eq_singleton_iff_unique_mem.mpr
        ⟨hv, fun x hx ↦ congrArg Subtype.val (hsub.elim ⟨x, hx⟩ ⟨v, hv⟩)⟩⟩
    let C : Set V := {v : V | {v} ∈ ℬ}
    have hcov : IsBrambleCover ℬ C := fun B hB ↦ by
      obtain ⟨v, rfl⟩ := hsing B hB; exact ⟨v, hB, rfl⟩
    have hcl : G.IsClique ((Set.toFinite C).toFinset : Set V) := by
      intro u hu v hv huv
      rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hu hv
      rcases hℬ.isBramble.touches hu hv with ⟨w, hwu, hwv⟩ | ⟨x, hxu, y, hyv, hadj⟩
      · exact (huv (Set.mem_singleton_iff.mp hwu ▸ Set.mem_singleton_iff.mp hwv)).elim
      · rw [Set.mem_singleton_iff] at hxu hyv; rwa [← hxu, ← hyv]
    calc brambleOrder ℬ ≤ C.ncard := hcov.brambleOrder_le_ncard
      _ = (Set.toFinite C).toFinset.card := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      _ ≤ G.cliqueNum := hcl.card_le_cliqueNum
  · obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    let ℬ : Set (Set V) := {B | ∃ v ∈ (s : Set V), B = {v}}
    have hℬ : IsShallowBramble G 0 ℬ := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rintro _ ⟨v, _, rfl⟩
        exact (connected_iff _).mpr ⟨Preconnected.of_subsingleton, ⟨⟨v, rfl⟩⟩⟩
      · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
        by_cases huv : u = v
        · subst huv; exact Or.inl ⟨u, rfl, rfl⟩
        · exact Or.inr ⟨u, rfl, v, rfl, hs.isClique hu hv huv⟩
      · rintro _ ⟨v, _, rfl⟩
        exact (radius_eq_zero_iff.mpr ⟨⟨⟨v, rfl⟩⟩, inferInstance⟩).le
    obtain ⟨S, hS, hcard⟩ := hℬ.isBramble.exists_isBrambleCover_ncard_eq
    have hsub : (s : Set V) ⊆ S := fun v hv ↦ by
      obtain ⟨w, hwS, hwv⟩ := hS {v} ⟨v, hv, rfl⟩
      exact Set.mem_singleton_iff.mp hwv ▸ hwS
    have hle : G.cliqueNum ≤ brambleOrder ℬ := calc
      G.cliqueNum = s.card := hs.card_eq.symm
      _ = (s : Set V).ncard := (Set.ncard_coe_finset s).symm
      _ ≤ S.ncard := Set.ncard_le_ncard hsub (Set.toFinite S)
      _ = brambleOrder ℬ := hcard
    exact hle.trans hℬ.brambleOrder_le_shallowBrambleNum

end ShallowBrambles

/-! ### Depth-r t-Brambles -/

section ShallowTBrambles

variable {W V : Type*}

/-- A collection `ℬ : Set (Set V)` is a *depth-`r` `t`-bramble* in `G` if `ℬ` is a depth-`r`
bramble in `G` and any `t` (not necessarily distinct) members of `ℬ` have nonempty intersection. -/
@[expose]
def IsShallowTBramble (G : SimpleGraph V) (r : ℕ∞) (t : ℕ) (ℬ : Set (Set V)) : Prop :=
  IsShallowBramble G r ℬ ∧ ∀ F : Fin t → Set V, (∀ i, F i ∈ ℬ) → (⋂ i, F i).Nonempty

lemma isShallowTBramble_def (G : SimpleGraph V) (r : ℕ∞) (t : ℕ) (ℬ : Set (Set V)) :
    IsShallowTBramble G r t ℬ =
      (IsShallowBramble G r ℬ ∧ ∀ F : Fin t → Set V, (∀ i, F i ∈ ℬ) → (⋂ i, F i).Nonempty) :=
  rfl

@[grind =]
lemma isShallowTBramble_iff {G : SimpleGraph V} {r : ℕ∞} {t : ℕ} {ℬ : Set (Set V)} :
    IsShallowTBramble G r t ℬ ↔
      IsShallowBramble G r ℬ ∧ ∀ F : Fin t → Set V, (∀ i, F i ∈ ℬ) → (⋂ i, F i).Nonempty :=
  Iff.rfl

/-- Every depth-`r` `t`-bramble is a depth-`r` bramble. -/
theorem IsShallowTBramble.isShallowBramble {G : SimpleGraph V} {r : ℕ∞} {t : ℕ} {ℬ : Set (Set V)}
    (h : IsShallowTBramble G r t ℬ) : IsShallowBramble G r ℬ := h.1

/-- Every depth-`r` `t`-bramble is an ordinary bramble. -/
theorem IsShallowTBramble.isBramble {G : SimpleGraph V} {r : ℕ∞} {t : ℕ} {ℬ : Set (Set V)}
    (h : IsShallowTBramble G r t ℬ) : IsBramble G ℬ := h.1.isBramble

/-- Any `t`-tuple of members of a depth-`r` `t`-bramble has nonempty intersection. -/
theorem IsShallowTBramble.inter_nonempty {G : SimpleGraph V} {r : ℕ∞} {t : ℕ} {ℬ : Set (Set V)}
    (h : IsShallowTBramble G r t ℬ) {F : Fin t → Set V} (hF : ∀ i, F i ∈ ℬ) :
    (⋂ i, F i).Nonempty := h.2 F hF

/-- For `1 ≤ t`, the empty collection `∅` is a depth-`r` `t`-bramble in every graph `G`. -/
theorem isShallowTBramble_empty (G : SimpleGraph V) (r : ℕ∞) {t : ℕ} (ht : 1 ≤ t) :
    IsShallowTBramble G r t ∅ :=
  ⟨isShallowBramble_empty G r, fun _ hF ↦ (hF ⟨0, ht⟩).elim⟩

/-- For every vertex `v : V`, the singleton collection `{{v}}` is a depth-`r` `t`-bramble in `G`.
-/
theorem isShallowTBramble_singleton_singleton (G : SimpleGraph V) (r : ℕ∞) (t : ℕ) (v : V) :
    IsShallowTBramble G r t {{v}} :=
  ⟨isShallowBramble_singleton_singleton G r v, fun _ hF ↦
    ⟨v, Set.mem_iInter.mpr fun i ↦ (Set.mem_singleton_iff.mp (hF i)).symm ▸ rfl⟩⟩

/-- Monotonicity of `PaperLib.SimpleGraph.IsShallowTBramble` in the radius bound `r`. -/
theorem IsShallowTBramble.mono_radius {G : SimpleGraph V} {r₁ r₂ : ℕ∞} {t : ℕ} {ℬ : Set (Set V)}
    (h : IsShallowTBramble G r₁ t ℬ) (hr : r₁ ≤ r₂) : IsShallowTBramble G r₂ t ℬ :=
  ⟨h.isShallowBramble.mono_radius hr, h.2⟩

/-- Monotonicity of `PaperLib.SimpleGraph.IsShallowTBramble` under spanning supergraphs
`G₁ ≤ G₂`. -/
theorem IsShallowTBramble.mono_graph {G₁ G₂ : SimpleGraph V} {r : ℕ∞} {t : ℕ} {ℬ : Set (Set V)}
    (hle : G₁ ≤ G₂) (h : IsShallowTBramble G₁ r t ℬ) : IsShallowTBramble G₂ r t ℬ :=
  ⟨h.isShallowBramble.mono_graph hle, h.2⟩

/-- Any subcollection of a depth-`r` `t`-bramble is a depth-`r` `t`-bramble. -/
theorem IsShallowTBramble.subset {G : SimpleGraph V} {r : ℕ∞} {t : ℕ} {ℬ₁ ℬ₂ : Set (Set V)}
    (h : IsShallowTBramble G r t ℬ₂) (hsub : ℬ₁ ⊆ ℬ₂) : IsShallowTBramble G r t ℬ₁ :=
  ⟨h.isShallowBramble.subset hsub, fun _ hF ↦ h.inter_nonempty fun i ↦ hsub (hF i)⟩

/-- Downward monotonicity of `PaperLib.SimpleGraph.IsShallowTBramble` in the arity `t`
(for `1 ≤ t₁ ≤ t₂`). -/
theorem IsShallowTBramble.anti_arity {G : SimpleGraph V} {r : ℕ∞} {t₁ t₂ : ℕ} {ℬ : Set (Set V)}
    (ht₁ : 1 ≤ t₁) (hle : t₁ ≤ t₂) (h : IsShallowTBramble G r t₂ ℬ) :
    IsShallowTBramble G r t₁ ℬ := by
  refine ⟨h.isShallowBramble, fun F hF ↦ ?_⟩
  let F' : Fin t₂ → Set V := fun j ↦ if hj : j.1 < t₁ then F ⟨j.1, hj⟩ else F ⟨0, ht₁⟩
  have hF' : ∀ j, F' j ∈ ℬ := fun j ↦ by dsimp only [F']; split_ifs <;> exact hF _
  obtain ⟨v, hv⟩ := h.inter_nonempty hF'
  refine ⟨v, Set.mem_iInter.mpr fun i ↦ ?_⟩
  simpa only [F', i.isLt, ↓reduceDIte, Fin.eta] using
    Set.mem_iInter.mp hv ⟨i.1, lt_of_lt_of_le i.isLt hle⟩

/-- At arity `1`, depth-`r` `1`-brambles coincide with depth-`r` brambles. -/
theorem isShallowTBramble_one_iff {G : SimpleGraph V} {r : ℕ∞} {ℬ : Set (Set V)} :
    IsShallowTBramble G r 1 ℬ ↔ IsShallowBramble G r ℬ := by
  refine ⟨fun h ↦ h.isShallowBramble, fun h ↦ ⟨h, fun F hF ↦ ?_⟩⟩
  obtain ⟨v, hv⟩ := h.isBramble.nonempty_of_mem (hF 0)
  exact ⟨v, Set.mem_iInter.mpr fun i ↦ Subsingleton.elim i 0 ▸ hv⟩

/-- Graph isomorphism invariance of `PaperLib.SimpleGraph.IsShallowTBramble`. -/
theorem Iso.isShallowTBramble_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (r : ℕ∞) (t : ℕ) {ℬ : Set (Set V)} :
    IsShallowTBramble G r t ℬ ↔ IsShallowTBramble H r t (Set.image e '' ℬ) := by
  refine ⟨fun h ↦ ⟨(Iso.isShallowBramble_iff e r).mp h.isShallowBramble, fun F hF ↦ ?_⟩,
    fun h ↦ ⟨(Iso.isShallowBramble_iff e r).mpr h.isShallowBramble, fun F hF ↦ ?_⟩⟩
  · choose Gf hGf_mem hGf_eq using hF
    obtain ⟨v, hv⟩ := h.inter_nonempty hGf_mem
    exact ⟨e v, Set.mem_iInter.mpr fun i ↦ hGf_eq i ▸ ⟨v, Set.mem_iInter.mp hv i, rfl⟩⟩
  · obtain ⟨w, hw⟩ := h.inter_nonempty (F := fun i ↦ e '' F i) fun i ↦ ⟨F i, hF i, rfl⟩
    refine ⟨e.symm w, Set.mem_iInter.mpr fun i ↦ ?_⟩
    obtain ⟨x, hxF, hxw⟩ := Set.mem_iInter.mp hw i
    simpa [← hxw] using hxF

/-- The *depth-`r` `t`-bramble number* `shallowTBrambleNum G r t` of a finite graph `G`. -/
@[expose]
noncomputable def shallowTBrambleNum (G : SimpleGraph V) (r : ℕ∞) (t : ℕ) : ℕ :=
  sSup (brambleOrder '' {ℬ : Set (Set V) | IsShallowTBramble G r t ℬ})

lemma shallowTBrambleNum_def (G : SimpleGraph V) (r : ℕ∞) (t : ℕ) :
    shallowTBrambleNum G r t =
      sSup (brambleOrder '' {ℬ : Set (Set V) | IsShallowTBramble G r t ℬ}) := rfl

private lemma bddAbove_shallowTBrambleNum [Finite V] (G : SimpleGraph V) (r : ℕ∞) (t : ℕ) :
    BddAbove (brambleOrder '' {ℬ : Set (Set V) | IsShallowTBramble G r t ℬ}) :=
  ⟨Nat.card V, by rintro _ ⟨_, hℬ, rfl⟩; exact hℬ.isBramble.brambleOrder_le_natCard⟩

/-- Every depth-`r` `t`-bramble `ℬ` satisfies `brambleOrder ℬ ≤ shallowTBrambleNum G r t`. -/
theorem IsShallowTBramble.brambleOrder_le_shallowTBrambleNum [Finite V] {G : SimpleGraph V}
    {r : ℕ∞} {t : ℕ} {ℬ : Set (Set V)} (h : IsShallowTBramble G r t ℬ) :
    brambleOrder ℬ ≤ shallowTBrambleNum G r t :=
  le_csSup (bddAbove_shallowTBrambleNum G r t) ⟨ℬ, h, rfl⟩

/-- Characterization of `shallowTBrambleNum G r t ≤ k` for `1 ≤ t`. -/
theorem shallowTBrambleNum_le_iff [Finite V] {G : SimpleGraph V} {r : ℕ∞} {t : ℕ} (ht : 1 ≤ t)
    {k : ℕ} :
    shallowTBrambleNum G r t ≤ k ↔
      ∀ ℬ : Set (Set V), IsShallowTBramble G r t ℬ → brambleOrder ℬ ≤ k :=
  ⟨fun h _ hℬ ↦ hℬ.brambleOrder_le_shallowTBrambleNum.trans h,
    fun h ↦ csSup_le ⟨brambleOrder (∅ : Set (Set V)), ∅, isShallowTBramble_empty G r ht, rfl⟩
      (by rintro _ ⟨ℬ, hℬ, rfl⟩; exact h ℬ hℬ)⟩

/-- For `1 ≤ t`, every finite simple graph `G` admits a depth-`r` `t`-bramble attaining
`shallowTBrambleNum G r t`. -/
theorem exists_isShallowTBramble_brambleOrder_eq [Finite V] (G : SimpleGraph V) (r : ℕ∞)
    {t : ℕ} (ht : 1 ≤ t) :
    ∃ ℬ : Set (Set V), IsShallowTBramble G r t ℬ ∧ brambleOrder ℬ = shallowTBrambleNum G r t :=
  Nat.sSup_mem (s := brambleOrder '' {ℬ : Set (Set V) | IsShallowTBramble G r t ℬ})
    ⟨brambleOrder (∅ : Set (Set V)), ∅, isShallowTBramble_empty G r ht, rfl⟩
    (bddAbove_shallowTBrambleNum G r t)

private lemma csSup_image_le_of_forall {α : Type*} (s : Set α) (f : α → ℕ) (m : ℕ)
    (hf : ∀ x ∈ s, f x ≤ m) : sSup (f '' s) ≤ m := by
  rcases (f '' s).eq_empty_or_nonempty with h | h
  · rw [h, csSup_empty]; exact Nat.zero_le _
  · exact csSup_le h (by rintro _ ⟨x, hx, rfl⟩; exact hf x hx)

/-- Every depth-`r` `t`-bramble number is bounded above by the depth-`r` bramble number. -/
theorem shallowTBrambleNum_le_shallowBrambleNum [Finite V] (G : SimpleGraph V) (r : ℕ∞)
    (t : ℕ) : shallowTBrambleNum G r t ≤ shallowBrambleNum G r :=
  csSup_image_le_of_forall _ _ _ fun _ hℬ ↦
    hℬ.isShallowBramble.brambleOrder_le_shallowBrambleNum

/-- Monotonicity of `PaperLib.SimpleGraph.shallowTBrambleNum` in the radius bound `r`. -/
theorem shallowTBrambleNum_mono_radius [Finite V] (G : SimpleGraph V) {r₁ r₂ : ℕ∞}
    (hr : r₁ ≤ r₂) (t : ℕ) : shallowTBrambleNum G r₁ t ≤ shallowTBrambleNum G r₂ t :=
  csSup_image_le_of_forall _ _ _ fun _ hℬ ↦
    (hℬ.mono_radius hr).brambleOrder_le_shallowTBrambleNum

/-- Monotonicity of `PaperLib.SimpleGraph.shallowTBrambleNum` under spanning supergraphs
`G₁ ≤ G₂`. -/
theorem shallowTBrambleNum_mono_graph [Finite V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (r : ℕ∞) (t : ℕ) : shallowTBrambleNum G₁ r t ≤ shallowTBrambleNum G₂ r t :=
  csSup_image_le_of_forall _ _ _ fun _ hℬ ↦
    (hℬ.mono_graph hle).brambleOrder_le_shallowTBrambleNum

/-- Antitonicity of `PaperLib.SimpleGraph.shallowTBrambleNum` in the arity `t`
(for `1 ≤ t₁ ≤ t₂`). -/
theorem shallowTBrambleNum_anti_arity [Finite V] (G : SimpleGraph V) (r : ℕ∞) {t₁ t₂ : ℕ}
    (ht₁ : 1 ≤ t₁) (hle : t₁ ≤ t₂) :
    shallowTBrambleNum G r t₂ ≤ shallowTBrambleNum G r t₁ :=
  (shallowTBrambleNum_le_iff (le_trans ht₁ hle)).mpr fun _ hℬ ↦
    (hℬ.anti_arity ht₁ hle).brambleOrder_le_shallowTBrambleNum

/-- Graph isomorphism invariance of `PaperLib.SimpleGraph.shallowTBrambleNum`. -/
theorem Iso.shallowTBrambleNum_eq {G₁ : SimpleGraph W} {G₂ : SimpleGraph V}
    (e : G₁ ≃g G₂) (r : ℕ∞) (t : ℕ) :
    shallowTBrambleNum G₁ r t = shallowTBrambleNum G₂ r t := by
  have himg : brambleOrder '' {ℬ : Set (Set W) | IsShallowTBramble G₁ r t ℬ} =
      brambleOrder '' {ℬ : Set (Set V) | IsShallowTBramble G₂ r t ℬ} := by
    ext k; constructor
    · rintro ⟨ℬ, hℬ, rfl⟩
      exact ⟨Set.image e '' ℬ, (Iso.isShallowTBramble_iff e r t).mp hℬ,
        brambleOrder_image_equiv e.toEquiv ℬ⟩
    · rintro ⟨ℬ, hℬ, rfl⟩
      exact ⟨Set.image e.symm '' ℬ, (Iso.isShallowTBramble_iff e.symm r t).mp hℬ,
        brambleOrder_image_equiv e.symm.toEquiv ℬ⟩
  simp only [shallowTBrambleNum_def, himg]

/-- At arity `1`, `shallowTBrambleNum G r 1 = shallowBrambleNum G r`. -/
theorem shallowTBrambleNum_one_eq (G : SimpleGraph V) (r : ℕ∞) :
    shallowTBrambleNum G r 1 = shallowBrambleNum G r := by
  have hset : {ℬ : Set (Set V) | IsShallowTBramble G r 1 ℬ} =
      {ℬ : Set (Set V) | IsShallowBramble G r ℬ} := by
    ext ℬ; exact isShallowTBramble_one_iff
  simp only [shallowTBrambleNum_def, shallowBrambleNum_def, hset]

end ShallowTBrambles

/-! ### Depth-r Tangles -/

section ShallowTangles

variable {W V : Type*}

/-- A collection `𝒯 : Set (Set V)` is a *depth-`r` tangle* in `G` if `𝒯` is a depth-`r` bramble
in `G` such that any three members `T₁, T₂, T₃ ∈ 𝒯` either share a vertex or all contain an
endpoint of some edge `e ∈ G.edgeSet`. -/
@[expose]
def IsShallowTangle (G : SimpleGraph V) (r : ℕ∞) (𝒯 : Set (Set V)) : Prop :=
  IsShallowBramble G r 𝒯 ∧
    ∀ T₁ ∈ 𝒯, ∀ T₂ ∈ 𝒯, ∀ T₃ ∈ 𝒯,
      (T₁ ∩ T₂ ∩ T₃).Nonempty ∨
        ∃ e ∈ G.edgeSet, (∃ x ∈ T₁, x ∈ e) ∧ (∃ x ∈ T₂, x ∈ e) ∧ (∃ x ∈ T₃, x ∈ e)

lemma isShallowTangle_def (G : SimpleGraph V) (r : ℕ∞) (𝒯 : Set (Set V)) :
    IsShallowTangle G r 𝒯 =
      (IsShallowBramble G r 𝒯 ∧
        ∀ T₁ ∈ 𝒯, ∀ T₂ ∈ 𝒯, ∀ T₃ ∈ 𝒯,
          (T₁ ∩ T₂ ∩ T₃).Nonempty ∨
            ∃ e ∈ G.edgeSet, (∃ x ∈ T₁, x ∈ e) ∧ (∃ x ∈ T₂, x ∈ e) ∧ (∃ x ∈ T₃, x ∈ e)) := rfl

@[grind =]
lemma isShallowTangle_iff {G : SimpleGraph V} {r : ℕ∞} {𝒯 : Set (Set V)} :
    IsShallowTangle G r 𝒯 ↔
      IsShallowBramble G r 𝒯 ∧
        ∀ T₁ ∈ 𝒯, ∀ T₂ ∈ 𝒯, ∀ T₃ ∈ 𝒯,
          (T₁ ∩ T₂ ∩ T₃).Nonempty ∨
            ∃ e ∈ G.edgeSet, (∃ x ∈ T₁, x ∈ e) ∧ (∃ x ∈ T₂, x ∈ e) ∧ (∃ x ∈ T₃, x ∈ e) :=
  Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.IsShallowTangle` expressing edge-hitting via adjacent
vertices `u, v`. -/
theorem isShallowTangle_iff_exists_adj {G : SimpleGraph V} {r : ℕ∞} {𝒯 : Set (Set V)} :
    IsShallowTangle G r 𝒯 ↔
      IsShallowBramble G r 𝒯 ∧
        ∀ T₁ ∈ 𝒯, ∀ T₂ ∈ 𝒯, ∀ T₃ ∈ 𝒯,
          (T₁ ∩ T₂ ∩ T₃).Nonempty ∨
            ∃ u v : V, G.Adj u v ∧ (u ∈ T₁ ∨ v ∈ T₁) ∧ (u ∈ T₂ ∨ v ∈ T₂) ∧ (u ∈ T₃ ∨ v ∈ T₃) := by
  refine ⟨fun ⟨hb, ht⟩ ↦ ⟨hb, fun T₁ h₁ T₂ h₂ T₃ h₃ ↦ ?_⟩,
    fun ⟨hb, ht⟩ ↦ ⟨hb, fun T₁ h₁ T₂ h₂ T₃ h₃ ↦ ?_⟩⟩
  · rcases ht T₁ h₁ T₂ h₂ T₃ h₃ with hinter | ⟨e, he, h₁', h₂', h₃'⟩
    · exact Or.inl hinter
    · induction e using Sym2.ind with
      | _ u v =>
        refine Or.inr ⟨u, v, he, ?_, ?_, ?_⟩
        · obtain ⟨x, hx, hxe⟩ := h₁'
          rcases Sym2.mem_iff.mp hxe with rfl | rfl <;> [exact Or.inl hx; exact Or.inr hx]
        · obtain ⟨x, hx, hxe⟩ := h₂'
          rcases Sym2.mem_iff.mp hxe with rfl | rfl <;> [exact Or.inl hx; exact Or.inr hx]
        · obtain ⟨x, hx, hxe⟩ := h₃'
          rcases Sym2.mem_iff.mp hxe with rfl | rfl <;> [exact Or.inl hx; exact Or.inr hx]
  · rcases ht T₁ h₁ T₂ h₂ T₃ h₃ with hinter | ⟨u, v, huv, h₁', h₂', h₃'⟩
    · exact Or.inl hinter
    · exact Or.inr ⟨s(u, v), huv,
        h₁'.elim (fun h ↦ ⟨u, h, Sym2.mem_mk_left u v⟩) (fun h ↦ ⟨v, h, Sym2.mem_mk_right u v⟩),
        h₂'.elim (fun h ↦ ⟨u, h, Sym2.mem_mk_left u v⟩) (fun h ↦ ⟨v, h, Sym2.mem_mk_right u v⟩),
        h₃'.elim (fun h ↦ ⟨u, h, Sym2.mem_mk_left u v⟩) (fun h ↦ ⟨v, h, Sym2.mem_mk_right u v⟩)⟩

/-- Every depth-`r` tangle is a depth-`r` bramble. -/
theorem IsShallowTangle.isShallowBramble {G : SimpleGraph V} {r : ℕ∞} {𝒯 : Set (Set V)}
    (h : IsShallowTangle G r 𝒯) : IsShallowBramble G r 𝒯 := h.1

/-- Every depth-`r` tangle is an ordinary bramble. -/
theorem IsShallowTangle.isBramble {G : SimpleGraph V} {r : ℕ∞} {𝒯 : Set (Set V)}
    (h : IsShallowTangle G r 𝒯) : IsBramble G 𝒯 := h.1.isBramble

/-- Every depth-`r` `3`-bramble is a depth-`r` tangle. -/
theorem IsShallowTBramble.isShallowTangle {G : SimpleGraph V} {r : ℕ∞} {𝒯 : Set (Set V)}
    (h : IsShallowTBramble G r 3 𝒯) : IsShallowTangle G r 𝒯 := by
  refine ⟨h.isShallowBramble, fun T₁ h₁ T₂ h₂ T₃ h₃ ↦ Or.inl ?_⟩
  let F : Fin 3 → Set V := fun | 0 => T₁ | 1 => T₂ | 2 => T₃
  obtain ⟨v, hv⟩ := h.inter_nonempty (F := F) fun i ↦ by fin_cases i <;> assumption
  exact ⟨v, ⟨Set.mem_iInter.mp hv 0, Set.mem_iInter.mp hv 1⟩, Set.mem_iInter.mp hv 2⟩

/-- The empty collection `∅` is a depth-`r` tangle in every graph `G`. -/
theorem isShallowTangle_empty (G : SimpleGraph V) (r : ℕ∞) : IsShallowTangle G r ∅ :=
  ⟨isShallowBramble_empty G r, fun _ h ↦ h.elim⟩

/-- For every vertex `v : V`, the singleton collection `{{v}}` is a depth-`r` tangle in `G`. -/
theorem isShallowTangle_singleton_singleton (G : SimpleGraph V) (r : ℕ∞) (v : V) :
    IsShallowTangle G r {{v}} :=
  (isShallowTBramble_singleton_singleton G r 3 v).isShallowTangle

/-- Monotonicity of `PaperLib.SimpleGraph.IsShallowTangle` in the radius bound `r`. -/
theorem IsShallowTangle.mono_radius {G : SimpleGraph V} {r₁ r₂ : ℕ∞} {𝒯 : Set (Set V)}
    (h : IsShallowTangle G r₁ 𝒯) (hr : r₁ ≤ r₂) : IsShallowTangle G r₂ 𝒯 :=
  ⟨h.isShallowBramble.mono_radius hr, h.2⟩

/-- Monotonicity of `PaperLib.SimpleGraph.IsShallowTangle` under spanning supergraphs
`G₁ ≤ G₂`. -/
theorem IsShallowTangle.mono_graph {G₁ G₂ : SimpleGraph V} {r : ℕ∞} {𝒯 : Set (Set V)}
    (hle : G₁ ≤ G₂) (h : IsShallowTangle G₁ r 𝒯) : IsShallowTangle G₂ r 𝒯 := by
  refine ⟨h.isShallowBramble.mono_graph hle, fun T₁ h₁ T₂ h₂ T₃ h₃ ↦ ?_⟩
  rcases h.2 T₁ h₁ T₂ h₂ T₃ h₃ with hinter | ⟨e, he, h'⟩
  · exact Or.inl hinter
  · refine Or.inr ⟨e, ?_, h'⟩
    induction e using Sym2.ind with | _ u v => exact hle he

/-- Any subcollection of a depth-`r` tangle is a depth-`r` tangle. -/
theorem IsShallowTangle.subset {G : SimpleGraph V} {r : ℕ∞} {𝒯₁ 𝒯₂ : Set (Set V)}
    (h : IsShallowTangle G r 𝒯₂) (hsub : 𝒯₁ ⊆ 𝒯₂) : IsShallowTangle G r 𝒯₁ :=
  ⟨h.isShallowBramble.subset hsub, fun _ h₁ _ h₂ _ h₃ ↦ h.2 _ (hsub h₁) _ (hsub h₂) _ (hsub h₃)⟩

private lemma Iso.isShallowTangle_imp {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (r : ℕ∞) {𝒯 : Set (Set V)} (h : IsShallowTangle G r 𝒯) :
    IsShallowTangle H r (Set.image e '' 𝒯) := by
  rw [isShallowTangle_iff_exists_adj] at h ⊢
  refine ⟨(Iso.isShallowBramble_iff e r).mp h.1, ?_⟩
  rintro _ ⟨T₁, h₁, rfl⟩ _ ⟨T₂, h₂, rfl⟩ _ ⟨T₃, h₃, rfl⟩
  rcases h.2 T₁ h₁ T₂ h₂ T₃ h₃ with ⟨v, ⟨hv₁, hv₂⟩, hv₃⟩ | ⟨u, v, huv, hu₁, hu₂, hu₃⟩
  · exact Or.inl ⟨e v, ⟨⟨v, hv₁, rfl⟩, ⟨v, hv₂, rfl⟩⟩, ⟨v, hv₃, rfl⟩⟩
  · exact Or.inr ⟨e u, e v, e.map_adj_iff.mpr huv,
      hu₁.imp (fun h ↦ ⟨u, h, rfl⟩) (fun h ↦ ⟨v, h, rfl⟩),
      hu₂.imp (fun h ↦ ⟨u, h, rfl⟩) (fun h ↦ ⟨v, h, rfl⟩),
      hu₃.imp (fun h ↦ ⟨u, h, rfl⟩) (fun h ↦ ⟨v, h, rfl⟩)⟩

/-- Graph isomorphism invariance of `PaperLib.SimpleGraph.IsShallowTangle`. -/
theorem Iso.isShallowTangle_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (r : ℕ∞) {𝒯 : Set (Set V)} :
    IsShallowTangle G r 𝒯 ↔ IsShallowTangle H r (Set.image e '' 𝒯) := by
  refine ⟨Iso.isShallowTangle_imp e r, fun h ↦ ?_⟩
  have heq : Set.image e.symm '' (Set.image e '' 𝒯) = 𝒯 := by
    ext T
    refine ⟨?_, fun hT ↦ ⟨e '' T, ⟨T, hT, rfl⟩, by ext x; simp⟩⟩
    rintro ⟨_, ⟨T', hT', rfl⟩, rfl⟩
    have : e.symm '' (e '' T') = T' := by ext x; simp
    rwa [this]
  exact heq ▸ Iso.isShallowTangle_imp e.symm r h

/-- The *depth-`r` tangle number* `shallowTangleNum G r` of a finite graph `G`. -/
@[expose]
noncomputable def shallowTangleNum (G : SimpleGraph V) (r : ℕ∞) : ℕ :=
  sSup (brambleOrder '' {𝒯 : Set (Set V) | IsShallowTangle G r 𝒯})

lemma shallowTangleNum_def (G : SimpleGraph V) (r : ℕ∞) :
    shallowTangleNum G r = sSup (brambleOrder '' {𝒯 : Set (Set V) | IsShallowTangle G r 𝒯}) := rfl

private lemma bddAbove_shallowTangleNum [Finite V] (G : SimpleGraph V) (r : ℕ∞) :
    BddAbove (brambleOrder '' {𝒯 : Set (Set V) | IsShallowTangle G r 𝒯}) :=
  ⟨Nat.card V, by rintro _ ⟨_, h𝒯, rfl⟩; exact h𝒯.isBramble.brambleOrder_le_natCard⟩

/-- Every depth-`r` tangle `𝒯` satisfies `brambleOrder 𝒯 ≤ shallowTangleNum G r`. -/
theorem IsShallowTangle.brambleOrder_le_shallowTangleNum [Finite V] {G : SimpleGraph V}
    {r : ℕ∞} {𝒯 : Set (Set V)} (h : IsShallowTangle G r 𝒯) :
    brambleOrder 𝒯 ≤ shallowTangleNum G r :=
  le_csSup (bddAbove_shallowTangleNum G r) ⟨𝒯, h, rfl⟩

/-- Characterization of `shallowTangleNum G r ≤ k`. -/
theorem shallowTangleNum_le_iff [Finite V] {G : SimpleGraph V} {r : ℕ∞} {k : ℕ} :
    shallowTangleNum G r ≤ k ↔ ∀ 𝒯 : Set (Set V), IsShallowTangle G r 𝒯 → brambleOrder 𝒯 ≤ k :=
  ⟨fun h _ h𝒯 ↦ h𝒯.brambleOrder_le_shallowTangleNum.trans h,
    fun h ↦ csSup_le ⟨brambleOrder (∅ : Set (Set V)), ∅, isShallowTangle_empty G r, rfl⟩
      (by rintro _ ⟨𝒯, h𝒯, rfl⟩; exact h 𝒯 h𝒯)⟩

/-- Every finite simple graph `G` admits a depth-`r` tangle attaining `shallowTangleNum G r`. -/
theorem exists_isShallowTangle_brambleOrder_eq [Finite V] (G : SimpleGraph V) (r : ℕ∞) :
    ∃ 𝒯 : Set (Set V), IsShallowTangle G r 𝒯 ∧ brambleOrder 𝒯 = shallowTangleNum G r :=
  Nat.sSup_mem (s := brambleOrder '' {𝒯 : Set (Set V) | IsShallowTangle G r 𝒯})
    ⟨brambleOrder (∅ : Set (Set V)), ∅, isShallowTangle_empty G r, rfl⟩
    (bddAbove_shallowTangleNum G r)

/-- Lower bound `shallowTBrambleNum G r 3 ≤ shallowTangleNum G r`. -/
theorem shallowTBrambleNum_three_le_shallowTangleNum [Finite V] (G : SimpleGraph V) (r : ℕ∞) :
    shallowTBrambleNum G r 3 ≤ shallowTangleNum G r :=
  (shallowTBrambleNum_le_iff (by omega)).mpr fun _ h ↦
    h.isShallowTangle.brambleOrder_le_shallowTangleNum

/-- Upper bound `shallowTangleNum G r ≤ shallowBrambleNum G r`. -/
theorem shallowTangleNum_le_shallowBrambleNum [Finite V] (G : SimpleGraph V) (r : ℕ∞) :
    shallowTangleNum G r ≤ shallowBrambleNum G r :=
  shallowTangleNum_le_iff.mpr fun _ h ↦ h.isShallowBramble.brambleOrder_le_shallowBrambleNum

/-- Monotonicity of `PaperLib.SimpleGraph.shallowTangleNum` in the radius bound `r`. -/
theorem shallowTangleNum_mono [Finite V] (G : SimpleGraph V) {r₁ r₂ : ℕ∞} (hr : r₁ ≤ r₂) :
    shallowTangleNum G r₁ ≤ shallowTangleNum G r₂ :=
  shallowTangleNum_le_iff.mpr fun _ h𝒯 ↦ (h𝒯.mono_radius hr).brambleOrder_le_shallowTangleNum

/-- Monotonicity of `PaperLib.SimpleGraph.shallowTangleNum` under spanning supergraphs
`G₁ ≤ G₂`. -/
theorem shallowTangleNum_mono_graph [Finite V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (r : ℕ∞) : shallowTangleNum G₁ r ≤ shallowTangleNum G₂ r :=
  shallowTangleNum_le_iff.mpr fun _ h𝒯 ↦ (h𝒯.mono_graph hle).brambleOrder_le_shallowTangleNum

/-- Graph isomorphism invariance of `PaperLib.SimpleGraph.shallowTangleNum`. -/
theorem Iso.shallowTangleNum_eq [Finite W] [Finite V] {G₁ : SimpleGraph W} {G₂ : SimpleGraph V}
    (e : G₁ ≃g G₂) (r : ℕ∞) : shallowTangleNum G₁ r = shallowTangleNum G₂ r := by
  refine le_antisymm ?_ ?_
  · refine shallowTangleNum_le_iff.mpr fun 𝒯 h𝒯 ↦ ?_
    rw [← brambleOrder_image_equiv e.toEquiv 𝒯]
    exact ((Iso.isShallowTangle_iff e r).mp h𝒯).brambleOrder_le_shallowTangleNum
  · refine shallowTangleNum_le_iff.mpr fun 𝒯 h𝒯 ↦ ?_
    rw [← brambleOrder_image_equiv e.symm.toEquiv 𝒯]
    exact ((Iso.isShallowTangle_iff e.symm r).mp h𝒯).brambleOrder_le_shallowTangleNum

end ShallowTangles

/-! ### Touching-Set Distance Bounds -/

section TouchingDistanceBounds

variable {V : Type*}

/-- If `B₁, B₂ ⊆ U` touch in `G`, `u ∈ B₁` is within induced distance `r` of every vertex of
`B₁`, and `(G.induce B₂).radius ≤ r`, then every `y ∈ B₂` has distance at most `3 * r + 1` from `u`
in `G.induce U`. -/
theorem edist_induce_le_three_mul_add_one_of_touches {G : SimpleGraph V} {r : ℕ∞}
    {U B₁ B₂ : Set V} (hB₁U : B₁ ⊆ U) (hB₂U : B₂ ⊆ U) (htouch : Touches G B₁ B₂)
    {u : V} (hu : u ∈ B₁) (h₁ : ∀ x, ∀ hx : x ∈ B₁, (G.induce B₁).edist ⟨u, hu⟩ ⟨x, hx⟩ ≤ r)
    (hrad₂ : (G.induce B₂).radius ≤ r) {y : V} (hy : y ∈ B₂) :
    (G.induce U).edist ⟨u, hB₁U hu⟩ ⟨y, hB₂U hy⟩ ≤ 3 * r + 1 := by
  have hdiam₂ : (G.induce B₂).ediam ≤ 2 * r :=
    ediam_le_two_mul_radius.trans (mul_le_mul_right hrad₂ 2)
  have hbound : (G.induce U).edist ⟨u, hB₁U hu⟩ ⟨y, hB₂U hy⟩ ≤ r + 2 * r + 1 :=
    edist_induce_le_add_of_touches hB₁U hB₂U htouch (hB₁U hu) (hB₂U hy)
      (fun x hx ↦ ((G.induceHomOfLE hB₁U).toHom.edist_le ⟨u, hu⟩ ⟨x, hx⟩).trans (h₁ x hx))
      (fun z hz ↦ ((G.induceHomOfLE hB₂U).toHom.edist_le ⟨z, hz⟩ ⟨y, hy⟩).trans
        (edist_le_ediam.trans hdiam₂))
  exact hbound.trans_eq (by ring)

/-- Connected touching subsets `B₁, B₂ ⊆ U` are mutually reachable in `G.induce U`. -/
theorem reachable_induce_of_touches {G : SimpleGraph V} {U B₁ B₂ : Set V}
    (hB₁U : B₁ ⊆ U) (hB₂U : B₂ ⊆ U) (htouch : Touches G B₁ B₂)
    (hc₁ : (G.induce B₁).Connected) (hc₂ : (G.induce B₂).Connected)
    {x : V} (hx : x ∈ B₁) {y : V} (hy : y ∈ B₂) :
    (G.induce U).Reachable ⟨x, hB₁U hx⟩ ⟨y, hB₂U hy⟩ := by
  let ι₁ := (G.induceHomOfLE hB₁U).toHom
  let ι₂ := (G.induceHomOfLE hB₂U).toHom
  rcases htouch with ⟨z, hz₁, hz₂⟩ | ⟨z₁, hz₁, z₂, hz₂, hadj⟩
  · exact ((hc₁ ⟨x, hx⟩ ⟨z, hz₁⟩).map ι₁).trans ((hc₂ ⟨z, hz₂⟩ ⟨y, hy⟩).map ι₂)
  · have hadj' : (G.induce U).Adj ⟨z₁, hB₁U hz₁⟩ ⟨z₂, hB₂U hz₂⟩ := hadj
    exact (((hc₁ ⟨x, hx⟩ ⟨z₁, hz₁⟩).map ι₁).trans hadj'.reachable).trans
      ((hc₂ ⟨z₂, hz₂⟩ ⟨y, hy⟩).map ι₂)

/-- If `B₁, B₂ ⊆ U` touch in `G` and each has induced radius at most `r`, then every `x ∈ B₁` and
`y ∈ B₂` have distance at most `4 * r + 1` in `G.induce U`. -/
theorem edist_induce_le_four_mul_add_one_of_touches {G : SimpleGraph V} {r : ℕ∞}
    {U B₁ B₂ : Set V} (hB₁U : B₁ ⊆ U) (hB₂U : B₂ ⊆ U) (htouch : Touches G B₁ B₂)
    (hrad₁ : (G.induce B₁).radius ≤ r) (hrad₂ : (G.induce B₂).radius ≤ r)
    {x : V} (hx : x ∈ B₁) {y : V} (hy : y ∈ B₂) :
    (G.induce U).edist ⟨x, hB₁U hx⟩ ⟨y, hB₂U hy⟩ ≤ 4 * r + 1 := by
  have hdiam₁ : (G.induce B₁).ediam ≤ 2 * r :=
    ediam_le_two_mul_radius.trans (mul_le_mul_right hrad₁ 2)
  have hdiam₂ : (G.induce B₂).ediam ≤ 2 * r :=
    ediam_le_two_mul_radius.trans (mul_le_mul_right hrad₂ 2)
  have hbound : (G.induce U).edist ⟨x, hB₁U hx⟩ ⟨y, hB₂U hy⟩ ≤ 2 * r + 2 * r + 1 :=
    edist_induce_le_add_of_touches hB₁U hB₂U htouch (hB₁U hx) (hB₂U hy)
      (fun z hz ↦ ((G.induceHomOfLE hB₁U).toHom.edist_le ⟨x, hx⟩ ⟨z, hz⟩).trans
        (edist_le_ediam.trans hdiam₁))
      (fun z hz ↦ ((G.induceHomOfLE hB₂U).toHom.edist_le ⟨z, hz⟩ ⟨y, hy⟩).trans
        (edist_le_ediam.trans hdiam₂))
  exact hbound.trans_eq (by ring)

/-- Specialization of `PaperLib.SimpleGraph.edist_induce_le_three_mul_add_one_of_touches` to
`G - X`. -/
theorem edist_induce_compl_le_three_mul_add_one_of_touches {G : SimpleGraph V} {r : ℕ∞}
    {X B₁ B₂ : Set V} (h₁X : Disjoint B₁ X) (h₂X : Disjoint B₂ X) (htouch : Touches G B₁ B₂)
    {u : V} (hu : u ∈ B₁) (h₁ : ∀ x, ∀ hx : x ∈ B₁, (G.induce B₁).edist ⟨u, hu⟩ ⟨x, hx⟩ ≤ r)
    (hrad₂ : (G.induce B₂).radius ≤ r) {y : V} (hy : y ∈ B₂) :
    (G.induce Xᶜ).edist ⟨u, Set.subset_compl_iff_disjoint_right.mpr h₁X hu⟩
      ⟨y, Set.subset_compl_iff_disjoint_right.mpr h₂X hy⟩ ≤ 3 * r + 1 :=
  edist_induce_le_three_mul_add_one_of_touches
    (Set.subset_compl_iff_disjoint_right.mpr h₁X)
    (Set.subset_compl_iff_disjoint_right.mpr h₂X) htouch hu h₁ hrad₂ hy

/-- Specialization of `PaperLib.SimpleGraph.reachable_induce_of_touches` to `G - X`. -/
theorem reachable_induce_compl_of_touches {G : SimpleGraph V} {X B₁ B₂ : Set V}
    (h₁X : Disjoint B₁ X) (h₂X : Disjoint B₂ X) (htouch : Touches G B₁ B₂)
    (hc₁ : (G.induce B₁).Connected) (hc₂ : (G.induce B₂).Connected)
    {x : V} (hx : x ∈ B₁) {y : V} (hy : y ∈ B₂) :
    (G.induce Xᶜ).Reachable ⟨x, Set.subset_compl_iff_disjoint_right.mpr h₁X hx⟩
      ⟨y, Set.subset_compl_iff_disjoint_right.mpr h₂X hy⟩ :=
  reachable_induce_of_touches
    (Set.subset_compl_iff_disjoint_right.mpr h₁X)
    (Set.subset_compl_iff_disjoint_right.mpr h₂X) htouch hc₁ hc₂ hx hy

/-- Specialization of `PaperLib.SimpleGraph.edist_induce_le_four_mul_add_one_of_touches` to
`G - X`. -/
theorem edist_induce_compl_le_four_mul_add_one_of_touches {G : SimpleGraph V} {r : ℕ∞}
    {X B₁ B₂ : Set V} (h₁X : Disjoint B₁ X) (h₂X : Disjoint B₂ X) (htouch : Touches G B₁ B₂)
    (hrad₁ : (G.induce B₁).radius ≤ r) (hrad₂ : (G.induce B₂).radius ≤ r)
    {x : V} (hx : x ∈ B₁) {y : V} (hy : y ∈ B₂) :
    (G.induce Xᶜ).edist ⟨x, Set.subset_compl_iff_disjoint_right.mpr h₁X hx⟩
      ⟨y, Set.subset_compl_iff_disjoint_right.mpr h₂X hy⟩ ≤ 4 * r + 1 :=
  edist_induce_le_four_mul_add_one_of_touches
    (Set.subset_compl_iff_disjoint_right.mpr h₁X)
    (Set.subset_compl_iff_disjoint_right.mpr h₂X) htouch hrad₁ hrad₂ hx hy

/-- The union of a nonempty bramble induces a connected subgraph of `G`. -/
theorem connected_induce_sUnion_of_isBramble {G : SimpleGraph V} {ℬ₀ : Set (Set V)}
    (hne : ℬ₀.Nonempty) (hℬ₀ : IsBramble G ℬ₀) :
    (G.induce (⋃ B ∈ ℬ₀, B)).Connected := by
  obtain ⟨B₀, hB₀⟩ := hne
  obtain ⟨v₀, hv₀⟩ := hℬ₀.nonempty_of_mem hB₀
  refine (connected_iff _).mpr ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨v₀, Set.mem_biUnion hB₀ hv₀⟩⟩⟩
  obtain ⟨Bx, hBx, hxB⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨By, hBy, hyB⟩ := Set.mem_iUnion₂.mp hy
  exact reachable_induce_of_touches (Set.subset_biUnion_of_mem hBx)
    (Set.subset_biUnion_of_mem hBy) (hℬ₀.touches hBx hBy)
    (hℬ₀.connected_of_mem hBx) (hℬ₀.connected_of_mem hBy) hxB hyB

/-- The union of a nonempty depth-`r` bramble has induced radius at most `3 * r + 1`. -/
theorem radius_induce_sUnion_le_of_isShallowBramble {G : SimpleGraph V} {r : ℕ∞}
    {ℬ₀ : Set (Set V)} (hne : ℬ₀.Nonempty) (hℬ₀ : IsShallowBramble G r ℬ₀) :
    (G.induce (⋃ B ∈ ℬ₀, B)).radius ≤ 3 * r + 1 := by
  cases r with
  | top => simp
  | coe n =>
    obtain ⟨B₁, hB₁⟩ := hne
    obtain ⟨u, hu, hdist⟩ :=
      (radius_induce_le_nat_iff (hℬ₀.isBramble.nonempty_of_mem hB₁)).mp (hℬ₀.radius_le hB₁)
    refine (radius_induce_le_iff ⟨u, Set.mem_biUnion hB₁ hu⟩).mpr
      ⟨u, Set.mem_biUnion hB₁ hu, fun y hy ↦ ?_⟩
    obtain ⟨B₂, hB₂, hyB₂⟩ := Set.mem_iUnion₂.mp hy
    exact edist_induce_le_three_mul_add_one_of_touches (Set.subset_biUnion_of_mem hB₁)
      (Set.subset_biUnion_of_mem hB₂) (hℬ₀.isBramble.touches hB₁ hB₂) hu hdist
      (hℬ₀.radius_le hB₂) hyB₂

/-- The union of any depth-`r` bramble has induced extended diameter at most `4 * r + 1`. -/
theorem ediam_induce_sUnion_le_of_isShallowBramble {G : SimpleGraph V} {r : ℕ∞}
    {ℬ₀ : Set (Set V)} (hℬ₀ : IsShallowBramble G r ℬ₀) :
    (G.induce (⋃ B ∈ ℬ₀, B)).ediam ≤ 4 * r + 1 := by
  refine ediam_le_of_edist_le fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_
  obtain ⟨Bx, hBx, hxB⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨By, hBy, hyB⟩ := Set.mem_iUnion₂.mp hy
  exact edist_induce_le_four_mul_add_one_of_touches (Set.subset_biUnion_of_mem hBx)
    (Set.subset_biUnion_of_mem hBy) (hℬ₀.isBramble.touches hBx hBy)
    (hℬ₀.radius_le hBx) (hℬ₀.radius_le hBy) hxB hyB

end TouchingDistanceBounds

/-! ### Concrete Witnesses -/

section Witnesses

private lemma completeGraph_fin3_pair_conn_rad {a b : Fin 3} (hab : a ≠ b) :
    ((completeGraph (Fin 3)).induce {a, b}).Connected ∧
      ((completeGraph (Fin 3)).induce {a, b}).radius ≤ 1 := by
  have he : ((completeGraph (Fin 3)).induce {a, b}).Adj ⟨a, Or.inl rfl⟩ ⟨b, Or.inr rfl⟩ := hab
  refine ⟨(connected_iff _).mpr ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨a, Or.inl rfl⟩⟩⟩,
    (radius_induce_le_nat_iff (B := {a, b}) ⟨a, Or.inl rfl⟩).mpr ⟨a, Or.inl rfl, fun y hy ↦ ?_⟩⟩
  · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    exacts [.refl _, he.reachable, he.symm.reachable, .refl _]
  · rcases hy with rfl | rfl
    · simp
    · exact Walk.edist_le (Walk.cons he .nil)

private lemma singleton_induce_conn_rad {V : Type*} {G : SimpleGraph V} (v : V) :
    (G.induce {v}).Connected ∧ (G.induce {v}).radius ≤ (0 : ℕ∞) :=
  ⟨(connected_iff _).mpr ⟨Preconnected.of_subsingleton, ⟨⟨v, rfl⟩⟩⟩,
    (radius_eq_zero_iff.mpr ⟨⟨⟨v, rfl⟩⟩, inferInstance⟩).le⟩

/-- At radius `0`, `cycleGraph 4` has shallow bramble number `2`. -/
theorem shallowBrambleNum_cycleGraph_four_zero : shallowBrambleNum (cycleGraph 4) 0 = 2 := by
  rw [shallowBrambleNum_zero]
  refine le_antisymm ?_ ?_
  · by_contra! hgt
    obtain ⟨s, hs⟩ := (cycleGraph 4).exists_isNClique_cliqueNum
    obtain ⟨t, hts, ht3⟩ := Finset.exists_subset_card_eq (by have := hs.card_eq; omega : 3 ≤ s.card)
    have htc := hs.isClique.subset hts
    have hsub : ∀ a b : Fin 4, t ⊆ {a, b} → t.card ≤ 2 := fun a b hf ↦
      (Finset.card_le_card hf).trans Finset.card_le_two
    have hmem : (0 ∈ t ∧ 2 ∈ t) ∨ (1 ∈ t ∧ 3 ∈ t) := by
      by_contra h
      have h02 : 0 ∉ t ∨ 2 ∉ t := by tauto
      have h13 : 1 ∉ t ∨ 3 ∉ t := by tauto
      rcases h02 with h0 | h2 <;> rcases h13 with h1 | h3
      · exact absurd (hsub 2 3 fun x hx ↦ by fin_cases x <;> simp_all) (by omega)
      · exact absurd (hsub 1 2 fun x hx ↦ by fin_cases x <;> simp_all) (by omega)
      · exact absurd (hsub 0 3 fun x hx ↦ by fin_cases x <;> simp_all) (by omega)
      · exact absurd (hsub 0 1 fun x hx ↦ by fin_cases x <;> simp_all) (by omega)
    rcases hmem with ⟨h0, h2⟩ | ⟨h1, h3⟩
    · exact absurd (htc h0 h2 (by decide)) (by rw [cycleGraph_adj]; decide)
    · exact absurd (htc h1 h3 (by decide)) (by rw [cycleGraph_adj]; decide)
  · have hcl : (cycleGraph 4).IsClique (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact (hxy rfl).elim | (rw [cycleGraph_adj]; decide)
    simpa using hcl.card_le_cliqueNum

/-- At radius `1`, `cycleGraph 4` has shallow bramble number `3`. -/
theorem shallowBrambleNum_cycleGraph_four_one : shallowBrambleNum (cycleGraph 4) 1 = 3 := by
  refine le_antisymm (shallowBrambleNum_le_iff.mpr fun _ hℬ ↦ by
    have htw := hℬ.isBramble.brambleOrder_le_treewidth_add_one
    rwa [treewidth_cycleGraph_four] at htw) ?_
  let ℬ : Set (Set (Fin 4)) := {{0, 1}, {2}, {3}}
  have h01 : (cycleGraph 4).Adj 0 1 := by rw [cycleGraph_adj]; decide
  have h12 : (cycleGraph 4).Adj 1 2 := by rw [cycleGraph_adj]; decide
  have h23 : (cycleGraph 4).Adj 2 3 := by rw [cycleGraph_adj]; decide
  have h30 : (cycleGraph 4).Adj 3 0 := by rw [cycleGraph_adj]; decide
  have hℬ : IsShallowBramble (cycleGraph 4) 1 ℬ := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro B (rfl | rfl | hB)
      · refine (connected_iff _).mpr ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨0, Or.inl rfl⟩⟩⟩
        have he : ((cycleGraph 4).induce {0, 1}).Adj ⟨0, Or.inl rfl⟩ ⟨1, Or.inr rfl⟩ := h01
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        exacts [.refl _, he.reachable, he.symm.reachable, .refl _]
      · exact (singleton_induce_conn_rad (G := cycleGraph 4) 2).1
      · rw [Set.mem_singleton_iff] at hB; subst hB
        exact (singleton_induce_conn_rad (G := cycleGraph 4) 3).1
    · rintro B₁ (rfl | rfl | h₁) B₂ (rfl | rfl | h₂)
      all_goals try (rw [Set.mem_singleton_iff] at h₁; subst h₁)
      all_goals try (rw [Set.mem_singleton_iff] at h₂; subst h₂)
      · exact Or.inl ⟨0, Or.inl rfl, Or.inl rfl⟩
      · exact Or.inr ⟨1, Or.inr rfl, 2, rfl, h12⟩
      · exact Or.inr ⟨0, Or.inl rfl, 3, rfl, h30.symm⟩
      · exact Or.inr ⟨2, rfl, 1, Or.inr rfl, h12.symm⟩
      · exact Or.inl ⟨2, rfl, rfl⟩
      · exact Or.inr ⟨2, rfl, 3, rfl, h23⟩
      · exact Or.inr ⟨3, rfl, 0, Or.inl rfl, h30⟩
      · exact Or.inr ⟨3, rfl, 2, rfl, h23.symm⟩
      · exact Or.inl ⟨3, rfl, rfl⟩
    · rintro B (rfl | rfl | hB)
      · refine (radius_induce_le_nat_iff (B := {0, 1}) ⟨0, Or.inl rfl⟩).mpr
          ⟨0, Or.inl rfl, fun y hy ↦ ?_⟩
        rcases hy with rfl | rfl
        · simp
        · exact Walk.edist_le (Walk.cons (show ((cycleGraph 4).induce {0, 1}).Adj
            ⟨0, Or.inl rfl⟩ ⟨1, Or.inr rfl⟩ from h01) .nil)
      · exact (singleton_induce_conn_rad (G := cycleGraph 4) 2).2.trans zero_le
      · rw [Set.mem_singleton_iff] at hB; subst hB
        exact (singleton_induce_conn_rad (G := cycleGraph 4) 3).2.trans zero_le
  obtain ⟨S, hS, hcard⟩ := hℬ.isBramble.exists_isBrambleCover_ncard_eq
  obtain ⟨_, h2S, h2⟩ := hS {2} (Or.inr (Or.inl rfl))
  obtain ⟨_, h3S, h3⟩ := hS {3} (Or.inr (Or.inr rfl))
  obtain ⟨z, hzS, hz01⟩ := hS {0, 1} (Or.inl rfl)
  have hne : z ≠ 2 ∧ z ≠ 3 := by rcases hz01 with rfl | rfl <;> decide
  have hsub : ({z, 2, 3} : Set (Fin 4)) ⊆ S := by
    rintro w (rfl | rfl | hw)
    exacts [hzS, Set.mem_singleton_iff.mp h2 ▸ h2S,
      Set.mem_singleton_iff.mp hw ▸ Set.mem_singleton_iff.mp h3 ▸ h3S]
  have hcard3 : ({z, 2, 3} : Set (Fin 4)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hne]), Set.ncard_insert_of_notMem (by decide),
      Set.ncard_singleton]
  exact (by rw [← hcard, ← hcard3]; exact Set.ncard_le_ncard hsub (Set.toFinite S) :
    3 ≤ brambleOrder ℬ).trans hℬ.brambleOrder_le_shallowBrambleNum

/-- Strict separation of depth-`0` `3`-bramble number (`1`), tangle number (`2`), and bramble
number (`3`) on `completeGraph (Fin 3)`, together with positive and negative witnesses. -/
theorem completeGraph_fin_three_depth_zero_separation :
    shallowTBrambleNum (completeGraph (Fin 3)) 0 3 = 1 ∧
      shallowTangleNum (completeGraph (Fin 3)) 0 = 2 ∧
      shallowBrambleNum (completeGraph (Fin 3)) 0 = 3 ∧
      ¬ IsShallowTangle (completeGraph (Fin 3)) 0 {{(0 : Fin 3)}, {1}, {2}} ∧
      IsShallowTangle (completeGraph (Fin 3)) 1 {{(0 : Fin 3), 1}, {1, 2}, {0, 2}} ∧
      ¬ IsShallowTBramble (completeGraph (Fin 3)) 1 3 {{(0 : Fin 3), 1}, {1, 2}, {0, 2}} := by
  have hbn : shallowBrambleNum (completeGraph (Fin 3)) 0 = 3 := by
    rw [shallowBrambleNum_zero]
    exact le_antisymm (by simp) (by simp)
  have hsing : ∀ {ℬ : Set (Set (Fin 3))}, IsShallowBramble (completeGraph (Fin 3)) 0 ℬ →
      ∀ B ∈ ℬ, ∃ v : Fin 3, B = {v} := fun hℬ B hB ↦ by
    have hsub : Subsingleton B := (radius_eq_zero_iff.mp (le_antisymm (hℬ.radius_le hB) zero_le)).2
    obtain ⟨v, hv⟩ := hℬ.isBramble.nonempty_of_mem hB
    exact ⟨v, Set.eq_singleton_iff_unique_mem.mpr
      ⟨hv, fun x hx ↦ congrArg Subtype.val (hsub.elim ⟨x, hx⟩ ⟨v, hv⟩)⟩⟩
  have h3bn : shallowTBrambleNum (completeGraph (Fin 3)) 0 3 = 1 := by
    refine le_antisymm ((shallowTBrambleNum_le_iff (by omega)).mpr fun ℬ hℬ ↦ ?_) ?_
    · rcases ℬ.eq_empty_or_nonempty with rfl | ⟨B₀, hB₀⟩
      · simp
      · obtain ⟨v₀, rfl⟩ := hsing hℬ.isShallowBramble B₀ hB₀
        have hcov : IsBrambleCover ℬ {v₀} := fun B hB ↦ by
          obtain ⟨v, rfl⟩ := hsing hℬ.isShallowBramble B hB
          obtain ⟨x, hx⟩ := hℬ.inter_nonempty (F := fun | 0 => {v₀} | 1 => {v} | 2 => {v})
            fun i ↦ by fin_cases i <;> assumption
          exact ⟨x, Set.mem_iInter.mp hx 0, Set.mem_iInter.mp hx 1⟩
        simpa using hcov.brambleOrder_le_ncard
    · exact (brambleOrder_singleton_singleton (0 : Fin 3)) ▸
        (isShallowTBramble_singleton_singleton (completeGraph (Fin 3))
          0 3 0).brambleOrder_le_shallowTBrambleNum
  have hnot_triple : ∀ {𝒯 : Set (Set (Fin 3))}, IsShallowTangle (completeGraph (Fin 3)) 0 𝒯 →
      ({0} : Set (Fin 3)) ∈ 𝒯 → ({1} : Set (Fin 3)) ∈ 𝒯 → ({2} : Set (Fin 3)) ∈ 𝒯 → False := by
    intro 𝒯 h𝒯 h0 h1 h2
    rcases (isShallowTangle_iff_exists_adj.mp h𝒯).2 {0} h0 {1} h1 {2} h2 with
      ⟨x, ⟨hx0, hx1⟩, _⟩ | ⟨u, v, huv, hu0, hu1, hu2⟩
    · exact absurd (Set.mem_singleton_iff.mp hx0 ▸ Set.mem_singleton_iff.mp hx1) (by decide)
    · simp only [Set.mem_singleton_iff] at hu0 hu1 hu2
      fin_cases u <;> fin_cases v <;> simp_all
  have ht0 : shallowTangleNum (completeGraph (Fin 3)) 0 = 2 := by
    refine le_antisymm (shallowTangleNum_le_iff.mpr fun 𝒯 h𝒯 ↦ ?_) ?_
    · by_contra! hgt
      have hmem : ∀ a : Fin 3, ({a} : Set (Fin 3)) ∈ 𝒯 := fun a ↦ by
        by_contra hmiss
        let S : Finset (Fin 3) := Finset.univ.erase a
        have hcov : IsBrambleCover 𝒯 (S : Set (Fin 3)) := fun B hB ↦ by
          obtain ⟨v, rfl⟩ := hsing h𝒯.isShallowBramble B hB
          exact ⟨v, Finset.mem_coe.mpr (Finset.mem_erase.mpr
            ⟨fun hva ↦ hmiss (hva ▸ hB), Finset.mem_univ v⟩), rfl⟩
        have hle : brambleOrder 𝒯 ≤ S.card := by simpa using hcov.brambleOrder_le_ncard
        have hSc : S.card = 2 := by simp [S]
        omega
      exact hnot_triple h𝒯 (hmem 0) (hmem 1) (hmem 2)
    · let 𝒯₂ : Set (Set (Fin 3)) := {{0}, {1}}
      have h01 : ∀ T ∈ 𝒯₂, (0 : Fin 3) ∈ T ∨ (1 : Fin 3) ∈ T := by
        rintro T (rfl | hT)
        · exact Or.inl rfl
        · rw [Set.mem_singleton_iff] at hT; subst hT; exact Or.inr rfl
      have h𝒯₂ : IsShallowTangle (completeGraph (Fin 3)) 0 𝒯₂ := by
        refine isShallowTangle_iff_exists_adj.mpr ⟨⟨⟨?_, ?_⟩, ?_⟩,
          fun T₁ h₁ T₂ h₂ T₃ h₃ ↦ Or.inr ⟨0, 1, by decide, h01 T₁ h₁, h01 T₂ h₂, h01 T₃ h₃⟩⟩
        · rintro B (rfl | hB)
          · exact (singleton_induce_conn_rad (G := completeGraph (Fin 3)) 0).1
          · rw [Set.mem_singleton_iff] at hB; subst hB
            exact (singleton_induce_conn_rad (G := completeGraph (Fin 3)) 1).1
        · rintro B₁ (rfl | h₁) B₂ (rfl | h₂)
          all_goals try (rw [Set.mem_singleton_iff] at h₁; subst h₁)
          all_goals try (rw [Set.mem_singleton_iff] at h₂; subst h₂)
          exacts [Or.inl ⟨0, rfl, rfl⟩, Or.inr ⟨0, rfl, 1, rfl, by decide⟩,
            Or.inr ⟨1, rfl, 0, rfl, by decide⟩, Or.inl ⟨1, rfl, rfl⟩]
        · rintro B (rfl | hB)
          · exact (singleton_induce_conn_rad (G := completeGraph (Fin 3)) 0).2
          · rw [Set.mem_singleton_iff] at hB; subst hB
            exact (singleton_induce_conn_rad (G := completeGraph (Fin 3)) 1).2
      obtain ⟨S, hS, hcard⟩ := h𝒯₂.isBramble.exists_isBrambleCover_ncard_eq
      obtain ⟨_, h0S, h0eq⟩ := hS {0} (Or.inl rfl)
      obtain ⟨_, h1S, h1eq⟩ := hS {1} (Or.inr rfl)
      have hle : 2 ≤ brambleOrder 𝒯₂ := by
        rw [← hcard, ← (by simp : ({0, 1} : Set (Fin 3)).ncard = 2)]
        exact Set.ncard_le_ncard (by
          rintro x (rfl | hx)
          · exact Set.mem_singleton_iff.mp h0eq ▸ h0S
          · exact Set.mem_singleton_iff.mp hx ▸ Set.mem_singleton_iff.mp h1eq ▸ h1S)
          (Set.toFinite S)
      exact hle.trans h𝒯₂.brambleOrder_le_shallowTangleNum
  have hnot_t0 : ¬ IsShallowTangle (completeGraph (Fin 3)) 0 {{(0 : Fin 3)}, {1}, {2}} :=
    fun h ↦ hnot_triple h (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
  have ht1 : IsShallowTangle (completeGraph (Fin 3)) 1 {{(0 : Fin 3), 1}, {1, 2}, {0, 2}} := by
    have h01 : ∀ T ∈ ({{(0 : Fin 3), 1}, {1, 2}, {0, 2}} : Set (Set (Fin 3))),
        (0 : Fin 3) ∈ T ∨ (1 : Fin 3) ∈ T := by
      rintro T (rfl | rfl | hT)
      exacts [Or.inl (Or.inl rfl), Or.inr (Or.inl rfl),
        by rw [Set.mem_singleton_iff] at hT; subst hT; exact Or.inl (Or.inl rfl)]
    refine isShallowTangle_iff_exists_adj.mpr ⟨⟨⟨?_, ?_⟩, ?_⟩,
      fun T₁ h₁ T₂ h₂ T₃ h₃ ↦ Or.inr ⟨0, 1, by decide, h01 T₁ h₁, h01 T₂ h₂, h01 T₃ h₃⟩⟩
    · rintro B (rfl | rfl | hB)
      · exact (completeGraph_fin3_pair_conn_rad (by decide : (0 : Fin 3) ≠ 1)).1
      · exact (completeGraph_fin3_pair_conn_rad (by decide : (1 : Fin 3) ≠ 2)).1
      · rw [Set.mem_singleton_iff] at hB; subst hB
        exact (completeGraph_fin3_pair_conn_rad (by decide : (0 : Fin 3) ≠ 2)).1
    · rintro B₁ (rfl | rfl | h₁) B₂ (rfl | rfl | h₂)
      all_goals try (rw [Set.mem_singleton_iff] at h₁; subst h₁)
      all_goals try (rw [Set.mem_singleton_iff] at h₂; subst h₂)
      exacts [Or.inl ⟨0, Or.inl rfl, Or.inl rfl⟩, Or.inl ⟨1, Or.inr rfl, Or.inl rfl⟩,
        Or.inl ⟨0, Or.inl rfl, Or.inl rfl⟩, Or.inl ⟨1, Or.inl rfl, Or.inr rfl⟩,
        Or.inl ⟨1, Or.inl rfl, Or.inl rfl⟩, Or.inl ⟨2, Or.inr rfl, Or.inr rfl⟩,
        Or.inl ⟨0, Or.inl rfl, Or.inl rfl⟩, Or.inl ⟨2, Or.inr rfl, Or.inr rfl⟩,
        Or.inl ⟨0, Or.inl rfl, Or.inl rfl⟩]
    · rintro B (rfl | rfl | hB)
      · exact (completeGraph_fin3_pair_conn_rad (by decide : (0 : Fin 3) ≠ 1)).2
      · exact (completeGraph_fin3_pair_conn_rad (by decide : (1 : Fin 3) ≠ 2)).2
      · rw [Set.mem_singleton_iff] at hB; subst hB
        exact (completeGraph_fin3_pair_conn_rad (by decide : (0 : Fin 3) ≠ 2)).2
  have hnot_3b : ¬ IsShallowTBramble (completeGraph (Fin 3)) 1 3
      {{(0 : Fin 3), 1}, {1, 2}, {0, 2}} := by
    intro h3
    let F : Fin 3 → Set (Fin 3) := fun | 0 => {0, 1} | 1 => {1, 2} | 2 => {0, 2}
    obtain ⟨v, hv⟩ := h3.inter_nonempty (F := F) fun i ↦ by fin_cases i <;> simp [F]
    have h0 := Set.mem_iInter.mp hv 0
    have h1 := Set.mem_iInter.mp hv 1
    have h2 := Set.mem_iInter.mp hv 2
    fin_cases v <;> simp [F] at h0 h1 h2
  exact ⟨h3bn, ht0, hbn, hnot_t0, ht1, hnot_3b⟩

end Witnesses

end PaperLib.SimpleGraph
