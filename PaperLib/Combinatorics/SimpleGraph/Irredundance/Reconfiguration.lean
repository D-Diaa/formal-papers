module

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SimpleGraph.Irredundance.Basic
public import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric
public import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Sum

import Mathlib.Tactic.FinCases

/-!
# Irredundance Reconfiguration: Flip-Sets, Cycles, Diameter Bounds, and Conjectures

Reusable theory of irredundance reconfiguration, centered on Mynhardt–Roux flip-sets, cycle
obstructions, distance and diameter bounds for $G(\mathrm{IR})$, concrete realizability
constructions, and the canonical non-realizability conjectures for paths and cycles under
standard Lean axioms.

## Main definitions

- `PaperLib.SimpleGraph.flipSet`: the flip-set $(X \setminus Y) \cup f(Y)$ replacing each
  $y \in Y$ by $f(y)$.
- `PaperLib.SimpleGraph.completeGraphIrGraphIso`: graph isomorphism
  $K_\alpha(\mathrm{IR}) \cong K_\alpha$.
- `PaperLib.SimpleGraph.sumCompleteGraphIrGraphIso`: graph isomorphism
  $(K_\alpha \oplus K_\beta)(\mathrm{IR}) \cong K_\alpha \square K_\beta$.
- `PaperLib.SimpleGraph.cycleGraphFourIsoBoxProdFinTwo`: graph isomorphism
  $C_4 \cong K_2 \square K_2$.
- `PaperLib.SimpleGraph.PathNotIRGraphConjecture`: conjecture that $P_n$ is not an
  $\mathrm{IR}$-graph for $n \ge 3$.
- `PaperLib.SimpleGraph.CycleNotIRGraphConjecture`: conjecture that $C_n$ is not an
  $\mathrm{IR}$-graph for $n \ge 5$.

## Main results

- **Flip-sets**: `PaperLib.SimpleGraph.disjoint_flipSet_image`,
  `PaperLib.SimpleGraph.flipSet_injOn`, `PaperLib.SimpleGraph.sdiff_flipSet_eq`,
  `PaperLib.SimpleGraph.ncard_flipSet_eq`, `PaperLib.SimpleGraph.isIrredundantSet_flipSet`,
  `PaperLib.SimpleGraph.mem_extPrivateNeighborSet_flipSet`,
  `PaperLib.SimpleGraph.mem_privateNeighborSet_flipSet`,
  `PaperLib.SimpleGraph.isIRSet_flipSet`,
  `PaperLib.SimpleGraph.irGraph_adj_of_eq_insert_sdiff`.
- **Metric bounds and induced $4$-cycles**: `PaperLib.SimpleGraph.sdiff_ncard_le_walk_length`,
  `PaperLib.SimpleGraph.sdiff_ncard_le_edist`, `PaperLib.SimpleGraph.sdiff_ncard_le_dist`,
  `PaperLib.SimpleGraph.ediam_doubleStar`, `PaperLib.SimpleGraph.diam_doubleStar`,
  `PaperLib.SimpleGraph.hasInducedCycle_four_iff`,
  `PaperLib.SimpleGraph.HasInducedCycle.not_isAcyclic`,
  `PaperLib.SimpleGraph.HasInducedCycle.not_isTree`.
- **Cycle and diameter theorems for $G(\mathrm{IR})$**:
  `PaperLib.SimpleGraph.hasInducedCycle_four_irGraph_of_induce_unique_edge`,
  `PaperLib.SimpleGraph.hasInducedCycle_four_irGraph_of_isIndepSet_of_two_epn`,
  `PaperLib.SimpleGraph.hasInducedCycle_three_or_four_of_forall_isIndepSet`,
  `PaperLib.SimpleGraph.le_ediam_irGraph_of_ncard_pos_degree_or_epn`,
  `PaperLib.SimpleGraph.le_diam_irGraph_of_ncard_pos_degree_or_epn`.
- **Realizability and obstructions**:
  `PaperLib.SimpleGraph.isIRGraph_completeGraph`,
  `PaperLib.SimpleGraph.isIRGraph_boxProd_completeGraph`,
  `PaperLib.SimpleGraph.isIRGraph_pathGraph_one`,
  `PaperLib.SimpleGraph.isIRGraph_pathGraph_two`,
  `PaperLib.SimpleGraph.isIRGraph_cycleGraph_three`,
  `PaperLib.SimpleGraph.isIRGraph_cycleGraph_four`,
  `PaperLib.SimpleGraph.not_isIRGraph_of_isTree_of_ediam_le_two_of_three_le_card`,
  `PaperLib.SimpleGraph.not_isIRGraph_starGraph`,
  `PaperLib.SimpleGraph.not_isIRGraph_pathGraph_three`,
  `PaperLib.SimpleGraph.not_isIRGraph_pathGraph_zero`,
  `PaperLib.SimpleGraph.not_isIRGraph_cycleGraph_zero`.

## References

- E. J. Cockayne, S. T. Hedetniemi, and D. J. Miller, *Properties of Hereditary Hypergraphs and
  Middle Graphs*, Canadian Mathematical Bulletin 21 (1978), 461–468.
  DOI: `10.4153/cmb-1978-079-5`.
- B. Bollobás and E. J. Cockayne, *Graph-theoretic parameters concerning domination, independence,
  and irredundance*, Journal of Graph Theory 3 (1979), 241–249.
  DOI: `10.1002/jgt.3190030306`.
- C. M. Mynhardt and A. Roux, *Irredundance graphs*, Discrete Applied Mathematics 320 (2022),
  229–238. DOI: `10.1016/j.dam.2022.08.005`.
- B. Bollobás, *Modern Graph Theory*, Springer, 1998. DOI: `10.1007/978-1-4612-0619-4`.
- G. Chartrand, L. Lesniak, and P. Zhang, *Graphs & Digraphs*, CRC Press, 2015.
  DOI: `10.1201/b19731`.

## Tags

simple graph, irredundance, irredundance graph, reconfiguration, flip-set, induced cycle, diameter
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Flip-Sets -/

section FlipSet

variable {V W : Type*}

/-- The **flip-set** `(X \ Y) ∪ f '' Y` obtained by replacing each vertex `y ∈ Y` with `f y`. -/
def flipSet (X Y : Set V) (f : V → V) : Set V := (X \ Y) ∪ f '' Y

/-- Definitional expansion of `PaperLib.SimpleGraph.flipSet`. -/
lemma flipSet_def (X Y : Set V) (f : V → V) :
    flipSet X Y f = (X \ Y) ∪ f '' Y := by rfl

/-- Membership characterization of `PaperLib.SimpleGraph.flipSet`. -/
@[simp, grind =]
lemma mem_flipSet (X Y : Set V) (f : V → V) (w : V) :
    w ∈ flipSet X Y f ↔ (w ∈ X ∧ w ∉ Y) ∨ ∃ y ∈ Y, f y = w := Iff.rfl

@[simp]
lemma flipSet_empty_snd (X : Set V) (f : V → V) : flipSet X ∅ f = X := by simp [flipSet]

/-- Graph isomorphisms commute with `flipSet`. -/
lemma Iso.image_flipSet {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (X Y : Set V) (f : V → V) :
    e '' flipSet X Y f = flipSet (e '' X) (e '' Y) (fun w ↦ e (f (e.symm w))) := by
  ext w
  simp only [Set.mem_image, mem_flipSet, Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, (⟨hxX, hxY⟩ | ⟨y, hy, rfl⟩), rfl⟩
    · exact Or.inl ⟨⟨x, hxX, rfl⟩, fun ⟨u, huY, hue⟩ ↦ hxY (e.injective hue ▸ huY)⟩
    · exact Or.inr ⟨e y, ⟨y, hy, rfl⟩, by simp⟩
  · rintro (⟨⟨x, hxX, rfl⟩, hne⟩ | ⟨z, ⟨y, hy, rfl⟩, rfl⟩)
    · exact ⟨x, Or.inl ⟨hxX, fun hxY ↦ hne ⟨x, hxY, rfl⟩⟩, rfl⟩
    · exact ⟨f y, Or.inr ⟨y, hy, rfl⟩, by simp⟩

/-- If every `y ∈ Y` is mapped to an external `X`-private neighbor, `X \ Y` and `f '' Y` are
disjoint. -/
theorem disjoint_flipSet_image {G : SimpleGraph V} {X Y : Set V} {f : V → V}
    (hf : ∀ y ∈ Y, f y ∈ extPrivateNeighborSet G y X) : Disjoint (X \ Y) (f '' Y) := by
  rw [Set.disjoint_left]
  rintro _ ⟨hxX, _⟩ ⟨y, hy, rfl⟩
  exact not_mem_of_mem_extPrivateNeighborSet (hf y hy) hxX

/-- Choosing an external `X`-private neighbor for each `y ∈ Y ⊆ X` is injective on `Y`. -/
theorem flipSet_injOn {G : SimpleGraph V} {X Y : Set V} {f : V → V}
    (hYX : Y ⊆ X) (hf : ∀ y ∈ Y, f y ∈ extPrivateNeighborSet G y X) : Set.InjOn f Y := by
  intro y₁ hy₁ y₂ hy₂ hfeq
  by_contra hne
  have hdisj := disjoint_extPrivateNeighborSet (hYX hy₁) hne (G := G)
  exact Set.disjoint_left.mp hdisj (hf y₁ hy₁) (hfeq ▸ hf y₂ hy₂)

/-- The vertices removed from `X` in `flipSet X Y f` are precisely `Y`. -/
theorem sdiff_flipSet_eq {G : SimpleGraph V} {X Y : Set V} {f : V → V}
    (hYX : Y ⊆ X) (hf : ∀ y ∈ Y, f y ∈ extPrivateNeighborSet G y X) :
    X \ flipSet X Y f = Y := by
  ext x
  simp only [Set.mem_sdiff, mem_flipSet, not_or, not_and, not_not, not_exists]
  refine ⟨fun ⟨hxX, h1, _⟩ ↦ h1 hxX, fun hxY ↦ ⟨hYX hxY, fun _ ↦ hxY, fun y hy hfy ↦ ?_⟩⟩
  exact not_mem_of_mem_extPrivateNeighborSet (hf y hy) (hfy ▸ hYX hxY)

/-- The vertices added to `X` in `flipSet X Y f` are precisely `f '' Y`. -/
theorem flipSet_sdiff_eq {G : SimpleGraph V} {X Y : Set V} {f : V → V}
    (hf : ∀ y ∈ Y, f y ∈ extPrivateNeighborSet G y X) :
    flipSet X Y f \ X = f '' Y := by
  ext w
  simp only [Set.mem_sdiff, mem_flipSet, Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨hwX, _⟩ | ⟨y, hy, rfl⟩, hnw⟩
    · exact False.elim (hnw hwX)
    · exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨Or.inr ⟨y, hy, rfl⟩, not_mem_of_mem_extPrivateNeighborSet (hf y hy)⟩

/-- Flipping along external private neighbors preserves set cardinality on finite graphs. -/
theorem ncard_flipSet_eq [Finite V] {G : SimpleGraph V} {X Y : Set V} {f : V → V}
    (hYX : Y ⊆ X) (hf : ∀ y ∈ Y, f y ∈ extPrivateNeighborSet G y X) :
    (flipSet X Y f).ncard = X.ncard := by
  rw [flipSet_def, Set.ncard_union_eq (disjoint_flipSet_image hf) (Set.toFinite _) (Set.toFinite _),
    (flipSet_injOn hYX hf).ncard_image, Set.ncard_sdiff_add_ncard_of_subset hYX (Set.toFinite _)]

/-- Every vertex `f y` swapped into `flipSet X Y f` retains `y` as an external private
neighbor when every vertex of `X \ Y` is isolated in `G[X]`. -/
theorem mem_extPrivateNeighborSet_flipSet {G : SimpleGraph V} {X Y : Set V} {f : V → V}
    (hYX : Y ⊆ X) (hiso : ∀ x ∈ X \ Y, ∀ u ∈ X, u ≠ x → ¬ G.Adj u x)
    (hf : ∀ y ∈ Y, f y ∈ extPrivateNeighborSet G y X) {y : V} (hy : y ∈ Y) :
    y ∈ extPrivateNeighborSet G (f y) (flipSet X Y f) := by
  rw [mem_extPrivateNeighborSet]
  refine ⟨fun hmem ↦ ?_, (adj_of_mem_extPrivateNeighborSet (hf y hy)).symm, ?_⟩
  · rcases hmem with ⟨-, hy'⟩ | ⟨z, hz, hfz⟩
    · exact hy' hy
    · exact not_mem_of_mem_extPrivateNeighborSet (hf z hz) (hfz ▸ hYX hy)
  · rintro u (⟨huX, huY⟩ | ⟨z, hz, rfl⟩) hne hadj
    · exact hiso u ⟨huX, huY⟩ y (hYX hy) (fun h ↦ huY (h ▸ hy)) hadj.symm
    · have hzy : z ≠ y := fun h ↦ hne (congrArg f h)
      exact not_adj_of_mem_extPrivateNeighborSet (hf z hz) (hYX hy) hzy.symm hadj.symm

/-- Every vertex `x ∈ X \ Y` kept in `flipSet X Y f` remains its own private neighbor when `x` is
isolated in `G[X]`. -/
theorem mem_privateNeighborSet_flipSet {G : SimpleGraph V} {X Y : Set V} {f : V → V}
    (hiso : ∀ x ∈ X \ Y, ∀ u ∈ X, u ≠ x → ¬ G.Adj u x)
    (hf : ∀ y ∈ Y, f y ∈ extPrivateNeighborSet G y X) {x : V} (hx : x ∈ X \ Y) :
    x ∈ privateNeighborSet G x (flipSet X Y f) := by
  rw [self_mem_privateNeighborSet_iff]
  rintro u (⟨huX, _⟩ | ⟨y, hy, rfl⟩) hne hadj
  · exact hiso x hx u huX hne hadj
  · have hxy : x ≠ y := fun h ↦ hx.2 (h ▸ hy)
    exact not_adj_of_mem_extPrivateNeighborSet (hf y hy) hx.1 hxy hadj.symm

/-- **Flip-Set Theorem** (irredundance): if `X` is irredundant, every vertex of `X \ Y` is isolated
in `G[X]`, and every `y ∈ Y` flips to an external `X`-private neighbor `f y`, then `flipSet X Y f`
is irredundant. -/
theorem isIrredundantSet_flipSet {G : SimpleGraph V} {X Y : Set V} {f : V → V}
    (hYX : Y ⊆ X) (hiso : ∀ x ∈ X \ Y, ∀ u ∈ X, u ≠ x → ¬ G.Adj u x)
    (hf : ∀ y ∈ Y, f y ∈ extPrivateNeighborSet G y X) :
    IsIrredundantSet G (flipSet X Y f) := by
  rw [isIrredundantSet_iff]
  rintro w (⟨hwX, hwY⟩ | ⟨y, hy, rfl⟩)
  · exact ⟨w, mem_privateNeighborSet_flipSet hiso hf ⟨hwX, hwY⟩⟩
  · exact ⟨y, extPrivateNeighborSet_subset_privateNeighborSet _ _ _
      (mem_extPrivateNeighborSet_flipSet hYX hiso hf hy)⟩

/-- **Flip-Set Theorem** (`IR(G)`-sets): any flip-set of an `IR(G)`-set is an `IR(G)`-set. -/
theorem isIRSet_flipSet [Finite V] {G : SimpleGraph V} {X Y : Set V} {f : V → V}
    (hX : IsIRSet G X) (hYX : Y ⊆ X)
    (hiso : ∀ x ∈ X \ Y, ∀ u ∈ X, u ≠ x → ¬ G.Adj u x)
    (hf : ∀ y ∈ Y, f y ∈ extPrivateNeighborSet G y X) :
    IsIRSet G (flipSet X Y f) :=
  (isIRSet_iff _ _).mpr
    ⟨isIrredundantSet_flipSet hYX hiso hf, (ncard_flipSet_eq hYX hf).trans hX.ncard_eq⟩

/-- Direct single-vertex swap characterization of adjacency in `irGraph G`. -/
theorem irGraph_adj_of_eq_insert_sdiff {G : SimpleGraph V}
    {X Y : {D : Set V // IsIRSet G D}} {u v : V}
    (hu : u ∈ X.1) (hv : v ∉ X.1) (huv : G.Adj u v) (hY : Y.1 = insert v (X.1 \ {u})) :
    (irGraph G).Adj X Y := by
  have hvY : v ∈ Y.1 := by rw [hY]; exact Set.mem_insert v _
  exact (irGraph_adj G X Y).mpr ⟨u, hu, v, hvY, hv, huv, hY⟩

end FlipSet

/-! ### 2. Metric Lower Bounds, Double-Star Diameter, and Induced 4-Cycles -/

section MetricAndCycles

variable {V : Type*}

/-- Along any walk in `irGraph G`, the set difference `(X \ Y).ncard` is bounded by the walk's
length. -/
theorem sdiff_ncard_le_walk_length [Finite V] {G : SimpleGraph V}
    {X Y : {D : Set V // IsIRSet G D}} (p : (irGraph G).Walk X Y) :
    (X.1 \ Y.1).ncard ≤ p.length := by
  induction p with
  | nil => simp
  | @cons X Z Y h p ih =>
    have hsub : X.1 \ Y.1 ⊆ (X.1 \ Z.1) ∪ (Z.1 \ Y.1) := by
      intro x ⟨hxX, hxY⟩
      by_cases hxZ : x ∈ Z.1
      · exact Or.inr ⟨hxZ, hxY⟩
      · exact Or.inl ⟨hxX, hxZ⟩
    have hle : (X.1 \ Y.1).ncard ≤ (X.1 \ Z.1).ncard + (Z.1 \ Y.1).ncard :=
      (Set.ncard_le_ncard hsub).trans (Set.ncard_union_le _ _)
    have hstep := ncard_sdiff_eq_one_of_irGraph_adj h
    rw [Walk.length_cons]
    omega

/-- In `irGraph G`, the extended graph distance is at least `(X \ Y).ncard`. -/
theorem sdiff_ncard_le_edist [Finite V] (G : SimpleGraph V) (X Y : {D : Set V // IsIRSet G D}) :
    ((X.1 \ Y.1).ncard : ℕ∞) ≤ (irGraph G).edist X Y := by
  by_cases hr : (irGraph G).Reachable X Y
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
    rw [← hp]
    exact Nat.cast_le.mpr (sdiff_ncard_le_walk_length p)
  · rw [edist_eq_top_of_not_reachable hr]
    exact le_top

/-- In `irGraph G`, when `X` and `Y` are reachable, the graph distance is at least
`(X \ Y).ncard`. -/
theorem sdiff_ncard_le_dist [Finite V] {G : SimpleGraph V} {X Y : {D : Set V // IsIRSet G D}}
    (hr : (irGraph G).Reachable X Y) : (X.1 \ Y.1).ncard ≤ (irGraph G).dist X Y := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  exact hp ▸ sdiff_ncard_le_walk_length p

private lemma edist_le_one_of_adj {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    G.edist u v ≤ 1 :=
  edist_le_one_iff_adj_or_eq.mpr (Or.inl h)

private lemma edist_doubleStar_inl_none_le_two (m n : ℕ) (y : Option (Fin m) ⊕ Option (Fin n)) :
    (doubleStar m n).edist (.inl none) y ≤ 2 := by
  rcases y with (_ | j) | (_ | j)
  · simp
  · exact (edist_le_one_of_adj (by simp : (doubleStar m n).Adj _ _)).trans (by simp)
  · exact (edist_le_one_of_adj (by simp : (doubleStar m n).Adj _ _)).trans (by simp)
  · have h1 : (doubleStar m n).Adj (.inl none) (.inr none) := by simp
    have h2 : (doubleStar m n).Adj (.inr none) (.inr (some j)) := by simp
    calc (doubleStar m n).edist (.inl none) (.inr (some j))
      _ ≤ (doubleStar m n).edist (.inl none) (.inr none) +
          (doubleStar m n).edist (.inr none) (.inr (some j)) := _root_.SimpleGraph.edist_triangle
      _ ≤ 1 + 1 := add_le_add (edist_le_one_of_adj h1) (edist_le_one_of_adj h2)
      _ = 2 := by rw [one_add_one_eq_two]

private lemma edist_doubleStar_le_three (m n : ℕ) (x y : Option (Fin m) ⊕ Option (Fin n)) :
    (doubleStar m n).edist x y ≤ 3 := by
  have h12 : (2 : ℕ∞) ≤ 3 := Nat.cast_le.mpr (by decide)
  rcases x with (_ | i) | (_ | i)
  · exact (edist_doubleStar_inl_none_le_two m n y).trans h12
  · calc (doubleStar m n).edist (.inl (some i)) y
      _ ≤ (doubleStar m n).edist (.inl (some i)) (.inl none) +
          (doubleStar m n).edist (.inl none) y := _root_.SimpleGraph.edist_triangle
      _ ≤ 1 + 2 := add_le_add
          (edist_le_one_of_adj (by simp : (doubleStar m n).Adj _ _))
          (edist_doubleStar_inl_none_le_two m n y)
      _ = 3 := by rfl
  · have h2 : (doubleStar m n).edist (.inr none) y ≤ 2 := by
      have he := (doubleStarCommIso m n).edist_eq (.inr none) y
      rw [doubleStarCommIso_apply_inr] at he
      exact he ▸ edist_doubleStar_inl_none_le_two n m (doubleStarCommIso m n y)
    exact h2.trans h12
  · have h2 : (doubleStar m n).edist (.inr none) y ≤ 2 := by
      have he := (doubleStarCommIso m n).edist_eq (.inr none) y
      rw [doubleStarCommIso_apply_inr] at he
      exact he ▸ edist_doubleStar_inl_none_le_two n m (doubleStarCommIso m n y)
    calc (doubleStar m n).edist (.inr (some i)) y
      _ ≤ (doubleStar m n).edist (.inr (some i)) (.inr none) +
          (doubleStar m n).edist (.inr none) y := _root_.SimpleGraph.edist_triangle
      _ ≤ 1 + 2 := add_le_add
          (edist_le_one_of_adj (by simp : (doubleStar m n).Adj _ _)) h2
      _ = 3 := by rfl

/-- For `1 ≤ m` and `1 ≤ n`, the double star `doubleStar m n` has extended diameter `3`. -/
theorem ediam_doubleStar {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) : (doubleStar m n).ediam = 3 := by
  refine le_antisymm (ediam_le_of_edist_le (edist_doubleStar_le_three m n)) ?_
  let a : Option (Fin m) ⊕ Option (Fin n) := .inl (some ⟨0, hm⟩)
  let b : Option (Fin m) ⊕ Option (Fin n) := .inr (some ⟨0, hn⟩)
  have hlt : 2 < (doubleStar m n).edist a b := by
    rw [two_lt_edist_iff]
    refine ⟨by simp [a, b], by simp [a, b], ?_⟩
    ext ((_ | i) | (_ | j)) <;> simp [a, b, mem_commonNeighbors]
  exact le_trans (Order.add_one_le_of_lt hlt) edist_le_ediam

/-- For `1 ≤ m` and `1 ≤ n`, the double star `doubleStar m n` has diameter `3`. -/
theorem diam_doubleStar {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) : (doubleStar m n).diam = 3 := by
  rw [diam, ediam_doubleStar hm hn]
  rfl

/-- Explicit tuple characterization of having an induced `4`-cycle: four vertices `v₀, v₁, v₂, v₃`
with `v₀ ≠ v₂`, `v₁ ≠ v₃`, cycle edges `v₀ ~ v₁ ~ v₂ ~ v₃ ~ v₀`, and no chords `v₀ ≁ v₂`,
`v₁ ≁ v₃`. -/
theorem hasInducedCycle_four_iff (G : SimpleGraph V) :
    G.HasInducedCycle 4 ↔
      ∃ v₀ v₁ v₂ v₃ : V, v₀ ≠ v₂ ∧ v₁ ≠ v₃ ∧
        G.Adj v₀ v₁ ∧ G.Adj v₁ v₂ ∧ G.Adj v₂ v₃ ∧ G.Adj v₃ v₀ ∧
        ¬ G.Adj v₀ v₂ ∧ ¬ G.Adj v₁ v₃ := by
  rw [hasInducedCycle_iff]
  refine ⟨fun ⟨f⟩ ↦ ⟨f 0, f 1, f 2, f 3, f.injective.ne (by decide),
    f.injective.ne (by decide), f.map_adj_iff.mpr (by decide), f.map_adj_iff.mpr (by decide),
    f.map_adj_iff.mpr (by decide), f.map_adj_iff.mpr (by decide),
    mt f.map_adj_iff.mp (by decide), mt f.map_adj_iff.mp (by decide)⟩, ?_⟩
  rintro ⟨v₀, v₁, v₂, v₃, h02, h13, h01, h12, h23, h30, hn02, hn13⟩
  let f : Fin 4 → V | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃
  have hne : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [f] at hij
    · rfl
    · exact absurd hij h01.ne
    · exact absurd hij h02
    · exact absurd hij.symm h30.ne
    · exact absurd hij.symm h01.ne
    · rfl
    · exact absurd hij h12.ne
    · exact absurd hij h13
    · exact absurd hij.symm h02
    · exact absurd hij.symm h12.ne
    · rfl
    · exact absurd hij h23.ne
    · exact absurd hij h30.ne
    · exact absurd hij.symm h13
    · exact absurd hij.symm h23.ne
    · rfl
  have hn20 : ¬ G.Adj v₂ v₀ := fun h ↦ hn02 h.symm
  have hn31 : ¬ G.Adj v₃ v₁ := fun h ↦ hn13 h.symm
  have hadj : ∀ i j : Fin 4, G.Adj (f i) (f j) ↔ (cycleGraph 4).Adj i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [f, _root_.SimpleGraph.irrefl, h01, h01.symm, h12, h12.symm, h23, h23.symm, h30,
        h30.symm, hn02, hn20, hn13, hn31, true_iff, false_iff] <;> decide
  exact ⟨⟨⟨f, hne⟩, hadj _ _⟩⟩

/-- Any graph with an induced `k`-cycle (`3 ≤ k`) is not acyclic. -/
theorem HasInducedCycle.not_isAcyclic {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k)
    (h : G.HasInducedCycle k) : ¬ G.IsAcyclic := by
  intro ha
  obtain ⟨f⟩ := (hasInducedCycle_iff G k).mp h
  have hcyc : (cycleGraph k).IsAcyclic := ha.embedding f
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact hcyc _ cycleGraph.isCycle_cycle

/-- Any graph with an induced `k`-cycle (`3 ≤ k`) is not a tree. -/
theorem HasInducedCycle.not_isTree {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k)
    (h : G.HasInducedCycle k) : ¬ G.IsTree :=
  fun ht ↦ HasInducedCycle.not_isAcyclic hk h ht.isAcyclic

end MetricAndCycles

/-! ### 3. Cycle and Diameter Criteria for `irGraph G` -/

section IrGraphCriteria

variable {V : Type*}

/-- If `X` is an `IR(G)`-set whose induced subgraph `G[X]` has a unique edge `u ~ v`, then
`irGraph G` contains an induced `4`-cycle. -/
theorem hasInducedCycle_four_irGraph_of_induce_unique_edge [Finite V] {G : SimpleGraph V}
    {X : {D : Set V // IsIRSet G D}} {u v : V} (hu : u ∈ X.1) (hv : v ∈ X.1) (huv : G.Adj u v)
    (huniq : ∀ a ∈ X.1, ∀ b ∈ X.1, G.Adj a b → (a = u ∧ b = v) ∨ (a = v ∧ b = u)) :
    (irGraph G).HasInducedCycle 4 := by
  classical
  obtain ⟨u', hu'⟩ := X.2.isIrredundantSet.nonempty_extPrivateNeighborSet_of_adj hv hu huv
  obtain ⟨v', hv'⟩ := X.2.isIrredundantSet.nonempty_extPrivateNeighborSet_of_adj hu hv huv.symm
  have hne_uv' : u' ≠ v' := by
    intro heq
    exact Set.disjoint_left.mp (disjoint_extPrivateNeighborSet hu huv.ne) hu' (heq ▸ hv')
  have hu'X : u' ∉ X.1 := not_mem_of_mem_extPrivateNeighborSet hu'
  have hv'X : v' ∉ X.1 := not_mem_of_mem_extPrivateNeighborSet hv'
  have hindX₁ : G.IsIndepSet (insert u' (X.1 \ {u})) := by
    rintro a (rfl | ⟨haX, hau⟩) b (rfl | ⟨hbX, hbu⟩) hab hadj
    · exact hab rfl
    · exact not_adj_of_mem_extPrivateNeighborSet hu' hbX hbu hadj.symm
    · exact not_adj_of_mem_extPrivateNeighborSet hu' haX hau hadj
    · rcases huniq a haX b hbX hadj with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact hau rfl
      · exact hbu rfl
  have hIR₁ : IsIRSet G (insert u' (X.1 \ {u})) := by
    refine (isIRSet_iff _ _).mpr ⟨IsIndepSet.isIrredundantSet hindX₁, ?_⟩
    have hu'_not : u' ∉ X.1 \ {u} := fun ⟨h, _⟩ ↦ hu'X h
    rw [Set.ncard_insert_of_notMem hu'_not (Set.toFinite _),
      Set.ncard_sdiff_singleton_of_mem hu]
    have hpos : 1 ≤ X.1.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, hu⟩
    have hXcard := X.2.ncard_eq
    omega
  have hindX₃ : G.IsIndepSet (insert v' (X.1 \ {v})) := by
    rintro a (rfl | ⟨haX, hav⟩) b (rfl | ⟨hbX, hbv⟩) hab hadj
    · exact hab rfl
    · exact not_adj_of_mem_extPrivateNeighborSet hv' hbX hbv hadj.symm
    · exact not_adj_of_mem_extPrivateNeighborSet hv' haX hav hadj
    · rcases huniq a haX b hbX hadj with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact hbv rfl
      · exact hav rfl
  have hIR₃ : IsIRSet G (insert v' (X.1 \ {v})) := by
    refine (isIRSet_iff _ _).mpr ⟨IsIndepSet.isIrredundantSet hindX₃, ?_⟩
    have hv'_not : v' ∉ X.1 \ {v} := fun ⟨h, _⟩ ↦ hv'X h
    rw [Set.ncard_insert_of_notMem hv'_not (Set.toFinite _),
      Set.ncard_sdiff_singleton_of_mem hv]
    have hpos : 1 ≤ X.1.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hv⟩
    have hXcard := X.2.ncard_eq
    omega
  let f : V → V := fun w ↦ if w = u then u' else v'
  have hfu : f u = u' := by simp [f]
  have hfv : f v = v' := by simp [f, huv.ne.symm]
  have hsub : ({u, v} : Set V) ⊆ X.1 := Set.insert_subset hu (Set.singleton_subset_iff.mpr hv)
  have hiso : ∀ x ∈ X.1 \ {u, v}, ∀ w ∈ X.1, w ≠ x → ¬ G.Adj w x := by
    intro x ⟨hxX, hxuv⟩ w hwX _ hadj
    rcases huniq w hwX x hxX hadj with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hxuv (Or.inr rfl)
    · exact hxuv (Or.inl rfl)
  have hf : ∀ y ∈ ({u, v} : Set V), f y ∈ extPrivateNeighborSet G y X.1 := by
    intro y hy
    rcases hy with rfl | rfl
    · exact hfu ▸ hu'
    · exact hfv ▸ hv'
  have hIR₂ : IsIRSet G (flipSet X.1 {u, v} f) := isIRSet_flipSet X.2 hsub hiso hf
  let X₁ : {D : Set V // IsIRSet G D} := ⟨insert u' (X.1 \ {u}), hIR₁⟩
  let X₂ : {D : Set V // IsIRSet G D} := ⟨flipSet X.1 {u, v} f, hIR₂⟩
  let X₃ : {D : Set V // IsIRSet G D} := ⟨insert v' (X.1 \ {v}), hIR₃⟩
  have hX₁_eq : X₁.1 = insert u' (X.1 \ {u}) := rfl
  have hX₃_eq : X₃.1 = insert v' (X.1 \ {v}) := rfl
  have hX₂_eq1 : X₂.1 = insert v' (X₁.1 \ {v}) := by
    ext w
    simp only [X₂, flipSet_def, Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_image, X₁]
    refine ⟨?_, ?_⟩
    · rintro (⟨hwX, hwu⟩ | ⟨y, hy, rfl⟩)
      · rw [not_or] at hwu
        exact Or.inr ⟨Or.inr ⟨hwX, hwu.1⟩, hwu.2⟩
      · rcases hy with hyu | hyv
        · rw [hyu]
          exact Or.inr ⟨Or.inl hfu, fun h ↦ hu'X ((hfu.symm.trans h) ▸ hv)⟩
        · rw [hyv]
          exact Or.inl hfv
    · rintro (rfl | ⟨(rfl | ⟨hwX, hwu⟩), hwv⟩)
      · exact Or.inr ⟨v, Or.inr rfl, hfv⟩
      · exact Or.inr ⟨u, Or.inl rfl, hfu⟩
      · exact Or.inl ⟨hwX, fun h ↦ h.elim hwu hwv⟩
  have hX₂_eq3 : X₂.1 = insert u' (X₃.1 \ {u}) := by
    ext w
    simp only [X₂, flipSet_def, Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_image, X₃]
    refine ⟨?_, ?_⟩
    · rintro (⟨hwX, hwu⟩ | ⟨y, hy, rfl⟩)
      · rw [not_or] at hwu
        exact Or.inr ⟨Or.inr ⟨hwX, hwu.2⟩, hwu.1⟩
      · rcases hy with hyu | hyv
        · rw [hyu]
          exact Or.inl hfu
        · rw [hyv]
          exact Or.inr ⟨Or.inl hfv, fun h ↦ hv'X ((hfv.symm.trans h) ▸ hu)⟩
    · rintro (rfl | ⟨(rfl | ⟨hwX, hwv⟩), hwu⟩)
      · exact Or.inr ⟨u, Or.inl rfl, hfu⟩
      · exact Or.inr ⟨v, Or.inr rfl, hfv⟩
      · exact Or.inl ⟨hwX, fun h ↦ h.elim hwu hwv⟩
  have h01 : (irGraph G).Adj X X₁ :=
    irGraph_adj_of_eq_insert_sdiff hu hu'X (adj_of_mem_extPrivateNeighborSet hu') hX₁_eq
  have h12 : (irGraph G).Adj X₁ X₂ :=
    irGraph_adj_of_eq_insert_sdiff (Or.inr ⟨hv, huv.ne.symm⟩)
      (by simp [X₁, hv'X, hne_uv'.symm]) (adj_of_mem_extPrivateNeighborSet hv') hX₂_eq1
  have h32 : (irGraph G).Adj X₃ X₂ :=
    irGraph_adj_of_eq_insert_sdiff (Or.inr ⟨hu, huv.ne⟩)
      (by simp [X₃, hu'X, hne_uv']) (adj_of_mem_extPrivateNeighborSet hu') hX₂_eq3
  have h03 : (irGraph G).Adj X X₃ :=
    irGraph_adj_of_eq_insert_sdiff hv hv'X (adj_of_mem_extPrivateNeighborSet hv') hX₃_eq
  have hsdiff02 : (X.1 \ X₂.1).ncard = 2 := by
    change (X.1 \ flipSet X.1 {u, v} f).ncard = 2
    rw [sdiff_flipSet_eq hsub hf, Set.ncard_pair huv.ne]
  have hsdiff13 : (X₁.1 \ X₃.1).ncard = 2 := by
    have h13 : X₁.1 \ X₃.1 = {u', v} := by
      ext w
      simp only [X₁, X₃, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨rfl | ⟨hwX, hwu⟩, hnot⟩
        · exact Or.inl rfl
        · by_cases hwv : w = v
          · exact Or.inr hwv
          · exact False.elim (hnot (Or.inr ⟨hwX, hwv⟩))
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, fun h ↦ h.elim hne_uv' fun h' ↦ hu'X h'.1⟩
        · exact ⟨Or.inr ⟨hv, huv.ne.symm⟩,
            fun h ↦ h.elim (fun h' ↦ hv'X (h'.symm ▸ hv)) fun h' ↦ h'.2 rfl⟩
    have hu'v : u' ≠ v := fun h ↦ hu'X (h ▸ hv)
    rw [h13, Set.ncard_pair hu'v]
  have hne02 : X ≠ X₂ := fun h ↦ by simp [h] at hsdiff02
  have hne13 : X₁ ≠ X₃ := fun h ↦ by simp [h] at hsdiff13
  have hn02 : ¬ (irGraph G).Adj X X₂ := fun h ↦ by
    have := ncard_sdiff_eq_one_of_irGraph_adj h
    omega
  have hn13 : ¬ (irGraph G).Adj X₁ X₃ := fun h ↦ by
    have := ncard_sdiff_eq_one_of_irGraph_adj h
    omega
  exact (hasInducedCycle_four_iff (irGraph G)).mpr
    ⟨X, X₁, X₂, X₃, hne02, hne13, h01, h12, h32.symm, h03.symm, hn02, hn13⟩

/-- If `X` is an independent `IR(G)`-set and two distinct vertices `u, v ∈ X` both have external
`X`-private neighbors, then `irGraph G` contains an induced `4`-cycle. -/
theorem hasInducedCycle_four_irGraph_of_isIndepSet_of_two_epn [Finite V] {G : SimpleGraph V}
    {X : {D : Set V // IsIRSet G D}} {u v : V} (hu : u ∈ X.1) (hv : v ∈ X.1) (huv : u ≠ v)
    (hind : G.IsIndepSet X.1) (hepu : (extPrivateNeighborSet G u X.1).Nonempty)
    (hepv : (extPrivateNeighborSet G v X.1).Nonempty) : (irGraph G).HasInducedCycle 4 := by
  classical
  obtain ⟨u', hu'⟩ := hepu
  obtain ⟨v', hv'⟩ := hepv
  have hne_uv' : u' ≠ v' := fun heq ↦
    Set.disjoint_left.mp (disjoint_extPrivateNeighborSet hu huv) hu' (heq ▸ hv')
  have hu'X : u' ∉ X.1 := not_mem_of_mem_extPrivateNeighborSet hu'
  have hv'X : v' ∉ X.1 := not_mem_of_mem_extPrivateNeighborSet hv'
  have hiso_all : ∀ s : Set V, ∀ x ∈ X.1 \ s, ∀ w ∈ X.1, w ≠ x → ¬ G.Adj w x :=
    fun _ x ⟨hxX, _⟩ w hwX hne ↦ hind hwX hxX hne
  let X₁ : {D : Set V // IsIRSet G D} :=
    ⟨flipSet X.1 {u} (fun _ ↦ u'),
      isIRSet_flipSet X.2 (Set.singleton_subset_iff.mpr hu) (hiso_all {u})
        (fun _ hy ↦ (Set.mem_singleton_iff.mp hy) ▸ hu')⟩
  let X₃ : {D : Set V // IsIRSet G D} :=
    ⟨flipSet X.1 {v} (fun _ ↦ v'),
      isIRSet_flipSet X.2 (Set.singleton_subset_iff.mpr hv) (hiso_all {v})
        (fun _ hy ↦ (Set.mem_singleton_iff.mp hy) ▸ hv')⟩
  let f : V → V := fun w ↦ if w = u then u' else v'
  have hfu : f u = u' := by simp [f]
  have hfv : f v = v' := by simp [f, huv.symm]
  have hsub : ({u, v} : Set V) ⊆ X.1 := Set.insert_subset hu (Set.singleton_subset_iff.mpr hv)
  have hf : ∀ y ∈ ({u, v} : Set V), f y ∈ extPrivateNeighborSet G y X.1 := by
    intro y hy
    rcases hy with rfl | rfl
    · exact hfu ▸ hu'
    · exact hfv ▸ hv'
  let X₂ : {D : Set V // IsIRSet G D} :=
    ⟨flipSet X.1 {u, v} f, isIRSet_flipSet X.2 hsub (hiso_all {u, v}) hf⟩
  have hX₁_eq : X₁.1 = insert u' (X.1 \ {u}) := by
    ext w; simp [X₁, flipSet_def]
  have hX₃_eq : X₃.1 = insert v' (X.1 \ {v}) := by
    ext w; simp [X₃, flipSet_def]
  have hX₂_eq1 : X₂.1 = insert v' (X₁.1 \ {v}) := by
    ext w
    simp only [X₂, flipSet_def, Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_image, X₁]
    refine ⟨?_, ?_⟩
    · rintro (⟨hwX, hwu⟩ | ⟨y, hy, rfl⟩)
      · rw [not_or] at hwu
        exact Or.inr ⟨Or.inl ⟨hwX, hwu.1⟩, hwu.2⟩
      · rcases hy with hyu | hyv
        · rw [hyu]
          exact Or.inr ⟨Or.inr ⟨u, rfl, hfu.symm⟩, fun h ↦ hu'X ((hfu.symm.trans h) ▸ hv)⟩
        · rw [hyv]
          exact Or.inl hfv
    · rintro (rfl | ⟨(⟨hwX, hwu⟩ | ⟨_, _, rfl⟩), _⟩)
      · exact Or.inr ⟨v, Or.inr rfl, hfv⟩
      · exact Or.inl ⟨hwX, fun h ↦ h.elim hwu ‹_›⟩
      · exact Or.inr ⟨u, Or.inl rfl, hfu⟩
  have hX₂_eq3 : X₂.1 = insert u' (X₃.1 \ {u}) := by
    ext w
    simp only [X₂, flipSet_def, Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_image, X₃]
    refine ⟨?_, ?_⟩
    · rintro (⟨hwX, hwu⟩ | ⟨y, hy, rfl⟩)
      · rw [not_or] at hwu
        exact Or.inr ⟨Or.inl ⟨hwX, hwu.2⟩, hwu.1⟩
      · rcases hy with hyu | hyv
        · rw [hyu]
          exact Or.inl hfu
        · rw [hyv]
          exact Or.inr ⟨Or.inr ⟨v, rfl, hfv.symm⟩, fun h ↦ hv'X ((hfv.symm.trans h) ▸ hu)⟩
    · rintro (rfl | ⟨(⟨hwX, hwv⟩ | ⟨_, _, rfl⟩), _⟩)
      · exact Or.inr ⟨u, Or.inl rfl, hfu⟩
      · exact Or.inl ⟨hwX, fun h ↦ h.elim ‹_› hwv⟩
      · exact Or.inr ⟨v, Or.inr rfl, hfv⟩
  have h01 : (irGraph G).Adj X X₁ :=
    irGraph_adj_of_eq_insert_sdiff hu hu'X (adj_of_mem_extPrivateNeighborSet hu') hX₁_eq
  have h12 : (irGraph G).Adj X₁ X₂ :=
    irGraph_adj_of_eq_insert_sdiff (by rw [hX₁_eq]; exact Or.inr ⟨hv, huv.symm⟩)
      (by rw [hX₁_eq]; simp [hv'X, hne_uv'.symm]) (adj_of_mem_extPrivateNeighborSet hv') hX₂_eq1
  have h32 : (irGraph G).Adj X₃ X₂ :=
    irGraph_adj_of_eq_insert_sdiff (by rw [hX₃_eq]; exact Or.inr ⟨hu, huv⟩)
      (by rw [hX₃_eq]; simp [hu'X, hne_uv']) (adj_of_mem_extPrivateNeighborSet hu') hX₂_eq3
  have h03 : (irGraph G).Adj X X₃ :=
    irGraph_adj_of_eq_insert_sdiff hv hv'X (adj_of_mem_extPrivateNeighborSet hv') hX₃_eq
  have hsdiff02 : (X.1 \ X₂.1).ncard = 2 := by
    change (X.1 \ flipSet X.1 {u, v} f).ncard = 2
    rw [sdiff_flipSet_eq hsub hf, Set.ncard_pair huv]
  have hsdiff13 : (X₁.1 \ X₃.1).ncard = 2 := by
    have h13 : X₁.1 \ X₃.1 = {u', v} := by
      rw [hX₁_eq, hX₃_eq]
      ext w
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨rfl | ⟨hwX, hwu⟩, hnot⟩
        · exact Or.inl rfl
        · by_cases hwv : w = v
          · exact Or.inr hwv
          · exact False.elim (hnot (Or.inr ⟨hwX, hwv⟩))
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, fun h ↦ h.elim hne_uv' fun h' ↦ hu'X h'.1⟩
        · exact ⟨Or.inr ⟨hv, huv.symm⟩,
            fun h ↦ h.elim (fun h' ↦ hv'X (h'.symm ▸ hv)) fun h' ↦ h'.2 rfl⟩
    have hu'v : u' ≠ v := fun h ↦ hu'X (h ▸ hv)
    rw [h13, Set.ncard_pair hu'v]
  have hne02 : X ≠ X₂ := fun h ↦ by simp [h] at hsdiff02
  have hne13 : X₁ ≠ X₃ := fun h ↦ by simp [h] at hsdiff13
  have hn02 : ¬ (irGraph G).Adj X X₂ := fun h ↦ by
    have := ncard_sdiff_eq_one_of_irGraph_adj h
    omega
  have hn13 : ¬ (irGraph G).Adj X₁ X₃ := fun h ↦ by
    have := ncard_sdiff_eq_one_of_irGraph_adj h
    omega
  exact (hasInducedCycle_four_iff (irGraph G)).mpr
    ⟨X, X₁, X₂, X₃, hne02, hne13, h01, h12, h32.symm, h03.symm, hn02, hn13⟩

private lemma mem_extPrivateNeighborSet_of_irGraph_adj_of_isIndepSet {G : SimpleGraph V}
    {X Y : {D : Set V // IsIRSet G D}} {u v : V} (hv : v ∉ X.1) (huv : G.Adj u v)
    (hYeq : Y.1 = insert v (X.1 \ {u})) (hYind : G.IsIndepSet Y.1) :
    v ∈ extPrivateNeighborSet G u X.1 := by
  rw [mem_extPrivateNeighborSet]
  refine ⟨hv, huv, fun w hwX hwu hadj ↦ ?_⟩
  have hwY : w ∈ Y.1 := by rw [hYeq]; exact Or.inr ⟨hwX, hwu⟩
  have hvY : v ∈ Y.1 := by rw [hYeq]; exact Or.inl rfl
  exact hYind hwY hvY (fun h ↦ hv (h ▸ hwX)) hadj

/-- If every `IR(G)`-set of `G` is independent and `irGraph G` is connected with at least `3`
vertices, then `irGraph G` contains either a triangle (`C_3`) or an induced `4`-cycle (`C_4`). -/
theorem hasInducedCycle_three_or_four_of_forall_isIndepSet [Finite V] {G : SimpleGraph V}
    (hall : ∀ D : Set V, IsIRSet G D → G.IsIndepSet D) (hconn : (irGraph G).Connected)
    (hcard : 3 ≤ Nat.card {D : Set V // IsIRSet G D}) :
    (irGraph G).HasInducedCycle 3 ∨ (irGraph G).HasInducedCycle 4 := by
  obtain ⟨X, Y₁, hXY₁, Y₂, hXY₂, hY₁₂⟩ := hconn.exists_isNonLeaf hcard
  obtain ⟨u₁, hu₁X, v₁, hv₁Y, hv₁X, huv₁, hY₁⟩ := (irGraph_adj G X Y₁).mp hXY₁
  obtain ⟨u₂, hu₂X, v₂, hv₂Y, hv₂X, huv₂, hY₂⟩ := (irGraph_adj G X Y₂).mp hXY₂
  have hv₁epn : v₁ ∈ extPrivateNeighborSet G u₁ X.1 :=
    mem_extPrivateNeighborSet_of_irGraph_adj_of_isIndepSet hv₁X huv₁ hY₁ (hall Y₁.1 Y₁.2)
  have hv₂epn : v₂ ∈ extPrivateNeighborSet G u₂ X.1 :=
    mem_extPrivateNeighborSet_of_irGraph_adj_of_isIndepSet hv₂X huv₂ hY₂ (hall Y₂.1 Y₂.2)
  by_cases hu : u₁ = u₂
  · subst hu
    have hvne : v₁ ≠ v₂ := by
      rintro rfl
      exact hY₁₂ (Subtype.ext (hY₁.trans hY₂.symm))
    by_cases hadj : G.Adj v₁ v₂
    · refine Or.inl ((hasInducedCycle_three_iff (irGraph G)).mpr ⟨X, Y₁, Y₂, hXY₁, ?_, hXY₂.symm⟩)
      refine irGraph_adj_of_eq_insert_sdiff hv₁Y ?_ hadj ?_
      · rw [hY₁, Set.mem_insert_iff, Set.mem_sdiff]
        rintro (rfl | ⟨hv₂X', -⟩)
        · exact hvne rfl
        · exact hv₂X hv₂X'
      · ext w
        simp only [hY₂, hY₁, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
        refine ⟨?_, ?_⟩
        · rintro (rfl | ⟨hwX, hwu₁⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨Or.inr ⟨hwX, hwu₁⟩, fun h ↦ hv₁X (h ▸ hwX)⟩
        · rintro (rfl | ⟨(rfl | ⟨hwX, hwu₁⟩), hwv₁⟩)
          · exact Or.inl rfl
          · exact absurd rfl hwv₁
          · exact Or.inr ⟨hwX, hwu₁⟩
    · exfalso
      let Q : Set V := insert v₁ (insert v₂ (X.1 \ {u₁}))
      have hXind : G.IsIndepSet X.1 := hall X.1 X.2
      have hQind : G.IsIndepSet Q := by
        rintro a (rfl | rfl | ⟨haX, hau₁⟩) b (rfl | rfl | ⟨hbX, hbu₁⟩) hab hG
        · exact hab rfl
        · exact hadj hG
        · exact not_adj_of_mem_extPrivateNeighborSet hv₁epn hbX hbu₁ hG.symm
        · exact hadj hG.symm
        · exact hab rfl
        · exact not_adj_of_mem_extPrivateNeighborSet hv₂epn hbX hbu₁ hG.symm
        · exact not_adj_of_mem_extPrivateNeighborSet hv₁epn haX hau₁ hG
        · exact not_adj_of_mem_extPrivateNeighborSet hv₂epn haX hau₁ hG
        · exact hXind haX hbX hab hG
      have hQcard : Q.ncard = X.1.ncard + 1 := by
        have h1 : v₁ ∉ insert v₂ (X.1 \ {u₁}) := fun h ↦
          h.elim hvne fun h' ↦ hv₁X h'.1
        have h2 : v₂ ∉ X.1 \ {u₁} := fun h ↦ hv₂X h.1
        rw [show Q = insert v₁ (insert v₂ (X.1 \ {u₁})) from rfl,
          Set.ncard_insert_of_notMem h1 (Set.toFinite _),
          Set.ncard_insert_of_notMem h2 (Set.toFinite _),
          Set.ncard_sdiff_singleton_of_mem hu₁X]
        have hpos : 1 ≤ X.1.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨u₁, hu₁X⟩
        omega
      have hle := ncard_le_irNumber (IsIndepSet.isIrredundantSet hQind)
      rw [hQcard, X.2.ncard_eq] at hle
      omega
  · exact Or.inr (hasInducedCycle_four_irGraph_of_isIndepSet_of_two_epn
      hu₁X hu₂X hu (hall X.1 X.2) ⟨v₁, hv₁epn⟩ ⟨v₂, hv₂epn⟩)

/-- **Diameter lower bound for `irGraph G`** (extended diameter): if `S ⊆ X.1` is a subset of an
`IR(G)`-set every vertex of which has positive degree in `G[X]` or an external `X`-private
neighbor, then `S.ncard ≤ (irGraph G).ediam`. -/
theorem le_ediam_irGraph_of_ncard_pos_degree_or_epn [Finite V] {G : SimpleGraph V}
    {X : {D : Set V // IsIRSet G D}} {S : Set V} (hSX : S ⊆ X.1)
    (hS : ∀ x ∈ S, (∃ y ∈ X.1, G.Adj x y) ∨ (extPrivateNeighborSet G x X.1).Nonempty) :
    (S.ncard : ℕ∞) ≤ (irGraph G).ediam := by
  classical
  let Y : Set V := {x ∈ X.1 | (extPrivateNeighborSet G x X.1).Nonempty}
  have hYX : Y ⊆ X.1 := fun _ hx ↦ hx.1
  have hSY : S ⊆ Y := fun x hxS ↦ ⟨hSX hxS, by
    rcases hS x hxS with ⟨y, hyX, hxy⟩ | hep
    · exact X.2.isIrredundantSet.nonempty_extPrivateNeighborSet_of_adj hyX (hSX hxS) hxy
    · exact hep⟩
  have hiso : ∀ x ∈ X.1 \ Y, ∀ u ∈ X.1, u ≠ x → ¬ G.Adj u x := by
    intro x ⟨hxX, hxY⟩ u huX _ hux
    exact hxY ⟨hxX, X.2.isIrredundantSet.nonempty_extPrivateNeighborSet_of_adj huX hxX hux.symm⟩
  let f : V → V := fun x ↦ if h : x ∈ Y then h.2.choose else x
  have hf : ∀ y ∈ Y, f y ∈ extPrivateNeighborSet G y X.1 := fun y hy ↦ by
    simpa [f, hy] using hy.2.choose_spec
  let X' : {D : Set V // IsIRSet G D} := ⟨flipSet X.1 Y f, isIRSet_flipSet X.2 hYX hiso hf⟩
  have hdiff : X.1 \ X'.1 = Y := sdiff_flipSet_eq hYX hf
  calc (S.ncard : ℕ∞)
    _ ≤ (Y.ncard : ℕ∞) := Nat.cast_le.mpr (Set.ncard_le_ncard hSY (Set.toFinite Y))
    _ = ((X.1 \ X'.1).ncard : ℕ∞) := by rw [hdiff]
    _ ≤ (irGraph G).edist X X' := sdiff_ncard_le_edist G X X'
    _ ≤ (irGraph G).ediam := edist_le_ediam

/-- **Diameter lower bound for `irGraph G`**: when `irGraph G` is connected, if `S ⊆ X.1` is a
subset of an `IR(G)`-set every vertex of which has positive degree in `G[X]` or an external
`X`-private neighbor, then `S.ncard ≤ (irGraph G).diam`. -/
theorem le_diam_irGraph_of_ncard_pos_degree_or_epn [Finite V] {G : SimpleGraph V}
    (hconn : (irGraph G).Connected) {X : {D : Set V // IsIRSet G D}} {S : Set V} (hSX : S ⊆ X.1)
    (hS : ∀ x ∈ S, (∃ y ∈ X.1, G.Adj x y) ∨ (extPrivateNeighborSet G x X.1).Nonempty) :
    S.ncard ≤ (irGraph G).diam := by
  have hne : (irGraph G).ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  rw [← Nat.cast_le (α := ℕ∞), natCast_diam_eq_ediam_iff.mpr hne]
  exact le_ediam_irGraph_of_ncard_pos_degree_or_epn hSX hS

end IrGraphCriteria

/-! ### 4. Realizability Examples, Obstructions, and Canonical Open Conjectures -/

section ExamplesAndConjectures

variable {V W : Type*}

private lemma ediam_iso_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.ediam = H.ediam := by
  apply le_antisymm
  · exact ediam_le_of_edist_le fun u v ↦ (e.edist_eq u v) ▸ edist_le_ediam
  · exact ediam_le_of_edist_le fun u v ↦ (e.symm.edist_eq u v) ▸ edist_le_ediam

/-- Every singleton `{v}` is an `IR`-set of the complete graph `⊤`. -/
theorem isIRSet_singleton_top (α : Type*) [Finite α] (v : α) :
    IsIRSet (⊤ : SimpleGraph α) {v} := by
  have : Nonempty α := ⟨v⟩
  exact (isIRSet_iff _ _).mpr ⟨isIrredundantSet_singleton _ v, by simp⟩

/-- For any nonempty finite vertex type `α`, `irGraph (⊤ : SimpleGraph α)` is isomorphic to
`(⊤ : SimpleGraph α)`. -/
noncomputable def completeGraphIrGraphIso (α : Type*) [Finite α] [Nonempty α] :
    irGraph (⊤ : SimpleGraph α) ≃g (⊤ : SimpleGraph α) where
  toFun X :=
    (Set.ncard_eq_one.mp (X.2.ncard_eq.trans irNumber_top)).choose
  invFun v := ⟨{v}, isIRSet_singleton_top α v⟩
  left_inv X := Subtype.ext <|
    (Set.ncard_eq_one.mp (X.2.ncard_eq.trans irNumber_top)).choose_spec.symm
  right_inv v := by
    have hspec := (Set.ncard_eq_one.mp
      ((isIRSet_singleton_top α v).ncard_eq.trans irNumber_top)).choose_spec
    rw [Set.singleton_eq_singleton_iff] at hspec
    exact hspec.symm
  map_rel_iff' {X Y} := by
    have hX : X.1.ncard = 1 := X.2.ncard_eq.trans irNumber_top
    have hY : Y.1.ncard = 1 := Y.2.ncard_eq.trans irNumber_top
    let x := (Set.ncard_eq_one.mp hX).choose
    let y := (Set.ncard_eq_one.mp hY).choose
    have hx : X.1 = {x} := (Set.ncard_eq_one.mp hX).choose_spec
    have hy : Y.1 = {y} := (Set.ncard_eq_one.mp hY).choose_spec
    change (⊤ : SimpleGraph α).Adj x y ↔ (irGraph (⊤ : SimpleGraph α)).Adj X Y
    simp only [top_adj, irGraph_adj_iff_sdiff, hx, hy]
    refine ⟨fun hxy ↦ ⟨x, y, Set.sdiff_singleton_eq_self (by simpa using hxy.symm),
      Set.sdiff_singleton_eq_self (by simpa using hxy), hxy⟩,
      fun ⟨u, _, hXY, _, _⟩ hxeq ↦ ?_⟩
    rw [hxeq, Set.sdiff_self] at hXY
    exact Set.singleton_ne_empty u hXY.symm

/-- Every `IR`-set `X` of a nonempty finite complete graph `⊤` is the singleton of
`completeGraphIrGraphIso α X`. -/
lemma completeGraphIrGraphIso_spec (α : Type*) [Finite α] [Nonempty α]
    (X : {D : Set α // IsIRSet (⊤ : SimpleGraph α) D}) :
    X.1 = {completeGraphIrGraphIso α X} := by
  exact (Set.ncard_eq_one.mp (X.2.ncard_eq.trans irNumber_top)).choose_spec

/-- `completeGraphIrGraphIso α X = v` iff `X` has underlying set `{v}`. -/
lemma completeGraphIrGraphIso_apply_eq_iff (α : Type*) [Finite α] [Nonempty α]
    (X : {D : Set α // IsIRSet (⊤ : SimpleGraph α) D}) (v : α) :
    completeGraphIrGraphIso α X = v ↔ X.1 = {v} :=
  ⟨fun h ↦ h ▸ completeGraphIrGraphIso_spec α X,
    fun h ↦ (congrArg (completeGraphIrGraphIso α) (Subtype.ext h)).trans
      ((completeGraphIrGraphIso α).apply_symm_apply v)⟩

@[simp]
lemma completeGraphIrGraphIso_symm_apply (α : Type*) [Finite α] [Nonempty α] (v : α) :
    (completeGraphIrGraphIso α).symm v = ⟨{v}, isIRSet_singleton_top α v⟩ := by rfl

/-- The underlying vertex set of `(completeGraphIrGraphIso α).symm v` is `{v}`. -/
lemma completeGraphIrGraphIso_symm_apply_coe (α : Type*) [Finite α] [Nonempty α] (v : α) :
    ((completeGraphIrGraphIso α).symm v : Set α) = {v} := by rfl

@[simp]
lemma completeGraphIrGraphIso_apply_singleton (α : Type*) [Finite α] [Nonempty α] (v : α)
    (hv : IsIRSet (⊤ : SimpleGraph α) {v}) :
    completeGraphIrGraphIso α ⟨{v}, hv⟩ = v :=
  (completeGraphIrGraphIso_apply_eq_iff α ⟨{v}, hv⟩ v).mpr rfl

/-- Every nonempty finite complete graph is an `IR`-graph. -/
theorem isIRGraph_completeGraph (α : Type*) [Finite α] [Nonempty α] :
    IsIRGraph (⊤ : SimpleGraph α) :=
  (isIRGraph_iff _).mpr ⟨α, inferInstance, ⊤, ⟨completeGraphIrGraphIso α⟩⟩

private lemma eq_of_mem_sum_top_isIrredundantSet_inl {α β : Type*}
    {D : Set (α ⊕ β)} (hD : IsIrredundantSet ((⊤ : SimpleGraph α) ⊕g (⊤ : SimpleGraph β)) D)
    {a₁ a₂ : α} (h₁ : Sum.inl a₁ ∈ D) (h₂ : Sum.inl a₂ ∈ D) : a₁ = a₂ := by
  by_contra hne
  obtain ⟨w, hw⟩ := (isIrredundantSet_iff _ _).mp hD (.inl a₁) h₁
  rw [mem_privateNeighborSet] at hw
  rcases w with a | b
  · rcases eq_or_ne a a₂ with rfl | ha₂
    · exact hne (Sum.inl.inj (hw.2.1 h₂).symm)
    · exact hw.2.2 (.inl a₂) h₂ (fun h ↦ hne (Sum.inl.inj h).symm) (sum_adj_inl.mpr ha₂.symm)
  · rcases hw.1 with h | hadj
    · cases h
    · cases hadj

private lemma eq_of_mem_sum_top_isIrredundantSet_inr {α β : Type*}
    {D : Set (α ⊕ β)} (hD : IsIrredundantSet ((⊤ : SimpleGraph α) ⊕g (⊤ : SimpleGraph β)) D)
    {b₁ b₂ : β} (h₁ : Sum.inr b₁ ∈ D) (h₂ : Sum.inr b₂ ∈ D) : b₁ = b₂ := by
  by_contra hne
  obtain ⟨w, hw⟩ := (isIrredundantSet_iff _ _).mp hD (.inr b₁) h₁
  rw [mem_privateNeighborSet] at hw
  rcases w with a | b
  · rcases hw.1 with h | hadj
    · cases h
    · cases hadj
  · rcases eq_or_ne b b₂ with rfl | hb₂
    · exact hne (Sum.inr.inj (hw.2.1 h₂).symm)
    · exact hw.2.2 (.inr b₂) h₂ (fun h ↦ hne (Sum.inr.inj h).symm) (sum_adj_inr.mpr hb₂.symm)

private lemma ncard_le_two_of_sum_top_isIrredundantSet {α β : Type*} [Finite α] [Finite β]
    {D : Set (α ⊕ β)} (hD : IsIrredundantSet ((⊤ : SimpleGraph α) ⊕g (⊤ : SimpleGraph β)) D) :
    D.ncard ≤ 2 := by
  have hsub : D ⊆ (D ∩ Set.range Sum.inl) ∪ (D ∩ Set.range Sum.inr) := by
    rintro (a | b) hx
    · exact Or.inl ⟨hx, ⟨a, rfl⟩⟩
    · exact Or.inr ⟨hx, ⟨b, rfl⟩⟩
  have hs1 : (D ∩ Set.range Sum.inl).Subsingleton := by
    rintro _ ⟨hx, ⟨a₁, rfl⟩⟩ _ ⟨hy, ⟨a₂, rfl⟩⟩
    exact congrArg Sum.inl (eq_of_mem_sum_top_isIrredundantSet_inl hD hx hy)
  have hs2 : (D ∩ Set.range Sum.inr).Subsingleton := by
    rintro _ ⟨hx, ⟨b₁, rfl⟩⟩ _ ⟨hy, ⟨b₂, rfl⟩⟩
    exact congrArg Sum.inr (eq_of_mem_sum_top_isIrredundantSet_inr hD hx hy)
  have hc1 : (D ∩ Set.range Sum.inl).ncard ≤ 1 := by
    rcases hs1.eq_empty_or_singleton with h | ⟨_, h⟩ <;> simp [h]
  have hc2 : (D ∩ Set.range Sum.inr).ncard ≤ 1 := by
    rcases hs2.eq_empty_or_singleton with h | ⟨_, h⟩ <;> simp [h]
  have hle := (Set.ncard_le_ncard hsub).trans (Set.ncard_union_le _ _)
  omega

/-- Every pair `{.inl a, .inr b}` in the disjoint union of two nonempty finite complete graphs
is an `IR`-set, and `irNumber ((⊤ : SimpleGraph α) ⊕g (⊤ : SimpleGraph β)) = 2`. -/
theorem irNumber_sum_completeGraph {α β : Type*} [Finite α] [Finite β]
    [Nonempty α] [Nonempty β] :
    irNumber ((⊤ : SimpleGraph α) ⊕g (⊤ : SimpleGraph β)) = 2 := by
  obtain ⟨a⟩ := ‹Nonempty α›
  obtain ⟨b⟩ := ‹Nonempty β›
  have hind : ((⊤ : SimpleGraph α) ⊕g (⊤ : SimpleGraph β)).IsIndepSet {.inl a, .inr b} := by
    rintro x hx y hy hxy hadj
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hxy rfl
    · cases hadj
    · cases hadj
    · exact hxy rfl
  have hcard : ({.inl a, .inr b} : Set (α ⊕ β)).ncard = 2 := Set.ncard_pair Sum.inl_ne_inr
  refine le_antisymm ?_ (hcard ▸ ncard_le_irNumber (IsIndepSet.isIrredundantSet hind))
  obtain ⟨D, hD, hDc⟩ :=
    exists_isIrredundantSet_ncard_eq_irNumber ((⊤ : SimpleGraph α) ⊕g (⊤ : SimpleGraph β))
  exact hDc ▸ ncard_le_two_of_sum_top_isIrredundantSet hD

/-- Every cross-summand pair `{.inl a, .inr b}` is an `IR`-set of `K_α ⊕g K_β`. -/
theorem isIRSet_pair_sum_completeGraph {α β : Type*} [Finite α] [Finite β] (a : α) (b : β) :
    IsIRSet ((⊤ : SimpleGraph α) ⊕g (⊤ : SimpleGraph β)) {.inl a, .inr b} := by
  have hind : ((⊤ : SimpleGraph α) ⊕g (⊤ : SimpleGraph β)).IsIndepSet {.inl a, .inr b} := by
    rintro x hx y hy hxy hadj
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hxy rfl
    · cases hadj
    · cases hadj
    · exact hxy rfl
  have : Nonempty α := ⟨a⟩
  have : Nonempty β := ⟨b⟩
  exact (isIRSet_iff _ _).mpr ⟨IsIndepSet.isIrredundantSet hind,
    (Set.ncard_pair Sum.inl_ne_inr).trans irNumber_sum_completeGraph.symm⟩

/-- Every `IR`-set of `K_α ⊕g K_β` has the form `{.inl a, .inr b}`. -/
theorem exists_pair_of_isIRSet_sum_completeGraph {α β : Type*} [Finite α] [Finite β]
    [Nonempty α] [Nonempty β] {D : Set (α ⊕ β)}
    (hD : IsIRSet ((⊤ : SimpleGraph α) ⊕g (⊤ : SimpleGraph β)) D) :
    ∃ a b, D = {.inl a, .inr b} := by
  have hD2 : D.ncard = 2 := hD.ncard_eq.trans irNumber_sum_completeGraph
  obtain ⟨x, y, hxy, hDeq⟩ := Set.ncard_eq_two.mp hD2
  have hx : x ∈ D := hDeq ▸ Set.mem_insert x {y}
  have hy : y ∈ D := hDeq ▸ Set.mem_insert_of_mem x rfl
  rcases x with a | b <;> rcases y with a' | b'
  · exact False.elim
      (hxy (congrArg Sum.inl (eq_of_mem_sum_top_isIrredundantSet_inl hD.isIrredundantSet hx hy)))
  · exact ⟨a, b', hDeq⟩
  · exact ⟨a', b, by rw [hDeq, Set.pair_comm]⟩
  · exact False.elim
      (hxy (congrArg Sum.inr (eq_of_mem_sum_top_isIrredundantSet_inr hD.isIrredundantSet hx hy)))

/-- For any nonempty finite vertex types `α` and `β`, the irredundance graph of `K_α ⊕g K_β` is
isomorphic to the Cartesian box product `K_α □ K_β`. -/
noncomputable def sumCompleteGraphIrGraphIso (α β : Type*) [Finite α] [Finite β]
    [Nonempty α] [Nonempty β] :
    irGraph ((⊤ : SimpleGraph α) ⊕g (⊤ : SimpleGraph β)) ≃g
      ((⊤ : SimpleGraph α) □ (⊤ : SimpleGraph β)) where
  toFun X :=
    let h := exists_pair_of_isIRSet_sum_completeGraph X.2
    (h.choose, h.choose_spec.choose)
  invFun p := ⟨{.inl p.1, .inr p.2}, isIRSet_pair_sum_completeGraph p.1 p.2⟩
  left_inv X := Subtype.ext <|
    (exists_pair_of_isIRSet_sum_completeGraph X.2).choose_spec.choose_spec.symm
  right_inv p := by
    let h := exists_pair_of_isIRSet_sum_completeGraph (isIRSet_pair_sum_completeGraph p.1 p.2)
    change (h.choose, h.choose_spec.choose) = p
    have heq := h.choose_spec.choose_spec
    have ha : Sum.inl p.1 ∈ ({.inl p.1, .inr p.2} : Set (α ⊕ β)) := by simp
    have hb : Sum.inr p.2 ∈ ({.inl p.1, .inr p.2} : Set (α ⊕ β)) := by simp
    rw [heq, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with ha' | ha'
    · rcases hb with hb' | hb'
      · cases hb'
      · exact Prod.ext (Sum.inl.inj ha').symm (Sum.inr.inj hb').symm
    · cases ha'
  map_rel_iff' {X Y} := by
    let p₁ := (exists_pair_of_isIRSet_sum_completeGraph X.2).choose
    let q₁ := (exists_pair_of_isIRSet_sum_completeGraph X.2).choose_spec.choose
    let p₂ := (exists_pair_of_isIRSet_sum_completeGraph Y.2).choose
    let q₂ := (exists_pair_of_isIRSet_sum_completeGraph Y.2).choose_spec.choose
    have hX' : X.1 = {.inl p₁, .inr q₁} :=
      (exists_pair_of_isIRSet_sum_completeGraph X.2).choose_spec.choose_spec
    have hY' : Y.1 = {.inl p₂, .inr q₂} :=
      (exists_pair_of_isIRSet_sum_completeGraph Y.2).choose_spec.choose_spec
    change ((⊤ : SimpleGraph α) □ (⊤ : SimpleGraph β)).Adj (p₁, q₁) (p₂, q₂) ↔
      (irGraph ((⊤ : SimpleGraph α) ⊕g (⊤ : SimpleGraph β))).Adj X Y
    rw [irGraph_adj_iff_sdiff, boxProd_adj]
    simp only [top_adj]
    refine ⟨?_, ?_⟩
    · rintro (⟨hp, hq⟩ | ⟨hq, hp⟩)
      · refine ⟨.inl p₁, .inl p₂, ?_, ?_, sum_adj_inl.mpr hp⟩
        · ext z
          rw [hX', hY', ← hq]
          simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          refine ⟨?_, ?_⟩
          · rintro ⟨rfl | rfl, hnot⟩
            · rfl
            · exact False.elim (hnot.2 rfl)
          · rintro rfl
            exact ⟨Or.inl rfl, fun h ↦ hp (Sum.inl.inj h), fun h ↦ Sum.inl_ne_inr h⟩
        · ext z
          rw [hX', hY', ← hq]
          simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          refine ⟨?_, ?_⟩
          · rintro ⟨rfl | rfl, hnot⟩
            · rfl
            · exact False.elim (hnot.2 rfl)
          · rintro rfl
            exact ⟨Or.inl rfl, fun h ↦ hp.symm (Sum.inl.inj h), fun h ↦ Sum.inl_ne_inr h⟩
      · refine ⟨.inr q₁, .inr q₂, ?_, ?_, sum_adj_inr.mpr hq⟩
        · ext z
          rw [hX', hY', ← hp]
          simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          refine ⟨?_, ?_⟩
          · rintro ⟨rfl | rfl, hnot⟩
            · exact False.elim (hnot.1 rfl)
            · rfl
          · rintro rfl
            exact ⟨Or.inr rfl, fun h ↦ Sum.inr_ne_inl h, fun h ↦ hq (Sum.inr.inj h)⟩
        · ext z
          rw [hX', hY', ← hp]
          simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          refine ⟨?_, ?_⟩
          · rintro ⟨rfl | rfl, hnot⟩
            · exact False.elim (hnot.1 rfl)
            · rfl
          · rintro rfl
            exact ⟨Or.inr rfl, fun h ↦ Sum.inr_ne_inl h, fun h ↦ hq.symm (Sum.inr.inj h)⟩
    · rintro ⟨u, v, hXY, hYX, huv⟩
      have huX : u ∈ X.1 := (hXY.symm.subset rfl).1
      have huY : u ∉ Y.1 := (hXY.symm.subset rfl).2
      have hvY : v ∈ Y.1 := (hYX.symm.subset rfl).1
      have hvX : v ∉ X.1 := (hYX.symm.subset rfl).2
      rw [hX', Set.mem_insert_iff, Set.mem_singleton_iff] at huX hvX
      rw [hY', Set.mem_insert_iff, Set.mem_singleton_iff] at huY hvY
      rcases u with a | b <;> rcases v with a' | b'
      · have hp1 : a = p₁ := by
          rcases huX with h | h
          · exact Sum.inl.inj h
          · cases h
        have hp2 : a' = p₂ := by
          rcases hvY with h | h
          · exact Sum.inl.inj h
          · cases h
        have hq : q₁ = q₂ := by
          have hmem : Sum.inr q₁ ∈ Y.1 := by
            by_contra hnot
            have : Sum.inr q₁ ∈ X.1 \ Y.1 := ⟨by rw [hX']; exact Or.inr rfl, hnot⟩
            rw [hXY] at this
            cases this
          rw [hY', Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          rcases hmem with h | h
          · cases h
          · exact Sum.inr.inj h
        subst hp1; subst hp2
        exact Or.inl ⟨(sum_adj_inl.mp huv), hq⟩
      · cases huv
      · cases huv
      · have hq1 : b = q₁ := by
          rcases huX with h | h
          · cases h
          · exact Sum.inr.inj h
        have hq2 : b' = q₂ := by
          rcases hvY with h | h
          · cases h
          · exact Sum.inr.inj h
        have hp : p₁ = p₂ := by
          have hmem : Sum.inl p₁ ∈ Y.1 := by
            by_contra hnot
            have : Sum.inl p₁ ∈ X.1 \ Y.1 := ⟨by rw [hX']; exact Or.inl rfl, hnot⟩
            rw [hXY] at this
            cases this
          rw [hY', Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          rcases hmem with h | h
          · exact Sum.inl.inj h
          · cases h
        subst hq1; subst hq2
        exact Or.inr ⟨(sum_adj_inr.mp huv), hp⟩

/-- Every `IR`-set `X` of `K_α ⊕g K_β` equals the cross-summand pair determined by
`sumCompleteGraphIrGraphIso α β X`. -/
lemma sumCompleteGraphIrGraphIso_spec (α β : Type*) [Finite α] [Finite β]
    [Nonempty α] [Nonempty β]
    (X : {D : Set (α ⊕ β) // IsIRSet ((⊤ : SimpleGraph α) ⊕g (⊤ : SimpleGraph β)) D}) :
    X.1 = {.inl (sumCompleteGraphIrGraphIso α β X).1,
      .inr (sumCompleteGraphIrGraphIso α β X).2} := by
  exact (exists_pair_of_isIRSet_sum_completeGraph X.2).choose_spec.choose_spec

/-- `sumCompleteGraphIrGraphIso α β X = (a, b)` iff `X` has underlying set `{.inl a, .inr b}`. -/
lemma sumCompleteGraphIrGraphIso_apply_eq_iff (α β : Type*) [Finite α] [Finite β]
    [Nonempty α] [Nonempty β]
    (X : {D : Set (α ⊕ β) // IsIRSet ((⊤ : SimpleGraph α) ⊕g (⊤ : SimpleGraph β)) D})
    (a : α) (b : β) :
    sumCompleteGraphIrGraphIso α β X = (a, b) ↔ X.1 = {.inl a, .inr b} :=
  ⟨fun h ↦ by rw [sumCompleteGraphIrGraphIso_spec α β X, h],
    fun h ↦ (congrArg (sumCompleteGraphIrGraphIso α β) (Subtype.ext h)).trans
      ((sumCompleteGraphIrGraphIso α β).apply_symm_apply (a, b))⟩

@[simp]
lemma sumCompleteGraphIrGraphIso_symm_apply (α β : Type*) [Finite α] [Finite β]
    [Nonempty α] [Nonempty β] (p : α × β) :
    (sumCompleteGraphIrGraphIso α β).symm p =
      ⟨{.inl p.1, .inr p.2}, isIRSet_pair_sum_completeGraph p.1 p.2⟩ := by rfl

/-- The underlying vertex set of `(sumCompleteGraphIrGraphIso α β).symm p` is
`{.inl p.1, .inr p.2}`. -/
lemma sumCompleteGraphIrGraphIso_symm_apply_coe (α β : Type*) [Finite α] [Finite β]
    [Nonempty α] [Nonempty β] (p : α × β) :
    ((sumCompleteGraphIrGraphIso α β).symm p : Set (α ⊕ β)) = {.inl p.1, .inr p.2} := by rfl

@[simp]
lemma sumCompleteGraphIrGraphIso_apply_pair (α β : Type*) [Finite α] [Finite β]
    [Nonempty α] [Nonempty β] (a : α) (b : β)
    (hab : IsIRSet ((⊤ : SimpleGraph α) ⊕g (⊤ : SimpleGraph β)) {.inl a, .inr b}) :
    sumCompleteGraphIrGraphIso α β ⟨{.inl a, .inr b}, hab⟩ = (a, b) :=
  (sumCompleteGraphIrGraphIso_apply_eq_iff α β ⟨{.inl a, .inr b}, hab⟩ a b).mpr rfl

/-- Every Cartesian box product `K_α □ K_β` of nonempty finite complete graphs is an `IR`-graph. -/
theorem isIRGraph_boxProd_completeGraph (α β : Type*) [Finite α] [Finite β]
    [Nonempty α] [Nonempty β] :
    IsIRGraph ((⊤ : SimpleGraph α) □ (⊤ : SimpleGraph β)) :=
  (isIRGraph_iff _).mpr ⟨α ⊕ β, inferInstance, (⊤ : SimpleGraph α) ⊕g (⊤ : SimpleGraph β),
    ⟨sumCompleteGraphIrGraphIso α β⟩⟩

/-- `pathGraph 1` (`K_1`) is an `IR`-graph. -/
theorem isIRGraph_pathGraph_one : IsIRGraph (pathGraph 1) := by
  have heq : pathGraph 1 = (⊤ : SimpleGraph (Fin 1)) := Subsingleton.elim _ _
  rw [heq]
  exact isIRGraph_completeGraph (Fin 1)

/-- `pathGraph 2` (`K_2`) is an `IR`-graph. -/
theorem isIRGraph_pathGraph_two : IsIRGraph (pathGraph 2) := by
  rw [pathGraph_two_eq_top]
  exact isIRGraph_completeGraph (Fin 2)

/-- `cycleGraph 3` (`K_3`) is an `IR`-graph. -/
theorem isIRGraph_cycleGraph_three : IsIRGraph (cycleGraph 3) := by
  rw [cycleGraph_three_eq_top]
  exact isIRGraph_completeGraph (Fin 3)

/-- Explicit graph isomorphism
`cycleGraph 4 ≃g (⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2))`. -/
def cycleGraphFourIsoBoxProdFinTwo :
    cycleGraph 4 ≃g ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2))) where
  toFun | 0 => (0, 0) | 1 => (1, 0) | 2 => (1, 1) | 3 => (0, 1)
  invFun | (0, 0) => 0 | (1, 0) => 1 | (1, 1) => 2 | (0, 1) => 3
  left_inv | 0 | 1 | 2 | 3 => rfl
  right_inv | (0, 0) | (1, 0) | (1, 1) | (0, 1) => rfl
  map_rel_iff' {i j} := by
    rw [boxProd_adj, cycleGraph_adj]
    fin_cases i <;> fin_cases j <;> decide

@[simp]
lemma cycleGraphFourIsoBoxProdFinTwo_zero :
    cycleGraphFourIsoBoxProdFinTwo 0 = (0, 0) := by rfl

@[simp]
lemma cycleGraphFourIsoBoxProdFinTwo_one :
    cycleGraphFourIsoBoxProdFinTwo 1 = (1, 0) := by rfl

@[simp]
lemma cycleGraphFourIsoBoxProdFinTwo_two :
    cycleGraphFourIsoBoxProdFinTwo 2 = (1, 1) := by rfl

@[simp]
lemma cycleGraphFourIsoBoxProdFinTwo_three :
    cycleGraphFourIsoBoxProdFinTwo 3 = (0, 1) := by rfl

@[simp]
lemma cycleGraphFourIsoBoxProdFinTwo_symm_zero_zero :
    cycleGraphFourIsoBoxProdFinTwo.symm (0, 0) = 0 := by rfl

@[simp]
lemma cycleGraphFourIsoBoxProdFinTwo_symm_one_zero :
    cycleGraphFourIsoBoxProdFinTwo.symm (1, 0) = 1 := by rfl

@[simp]
lemma cycleGraphFourIsoBoxProdFinTwo_symm_one_one :
    cycleGraphFourIsoBoxProdFinTwo.symm (1, 1) = 2 := by rfl

@[simp]
lemma cycleGraphFourIsoBoxProdFinTwo_symm_zero_one :
    cycleGraphFourIsoBoxProdFinTwo.symm (0, 1) = 3 := by rfl

/-- `cycleGraph 4` is an `IR`-graph. -/
theorem isIRGraph_cycleGraph_four : IsIRGraph (cycleGraph 4) :=
  (Iso.isIRGraph_iff cycleGraphFourIsoBoxProdFinTwo).mpr
    (isIRGraph_boxProd_completeGraph (Fin 2) (Fin 2))

/-- No tree of extended diameter at most `2` with at least `3` vertices is an `IR`-graph. -/
theorem not_isIRGraph_of_isTree_of_ediam_le_two_of_three_le_card
    {T : SimpleGraph V} (htree : T.IsTree) (hdiam : T.ediam ≤ 2) (hcard : 3 ≤ Nat.card V) :
    ¬ IsIRGraph T := by
  rw [isIRGraph_def]
  rintro ⟨n, G, ⟨e⟩⟩
  have hIRtree : (irGraph G).IsTree := e.isTree_iff.mpr htree
  have hIRdiam : (irGraph G).ediam ≤ 2 := (ediam_iso_eq e).symm ▸ hdiam
  have hIRcard : 3 ≤ Nat.card {D : Set (Fin n) // IsIRSet G D} := by
    rw [Nat.card_congr e.toEquiv]
    exact hcard
  have hex : ∃ X : {D : Set (Fin n) // IsIRSet G D}, ¬ G.IsIndepSet X.1 := by
    by_contra hall
    push Not at hall
    have hall' : ∀ D : Set (Fin n), IsIRSet G D → G.IsIndepSet D := fun D hD ↦ hall ⟨D, hD⟩
    rcases hasInducedCycle_three_or_four_of_forall_isIndepSet hall' hIRtree.connected hIRcard with
      h3 | h4
    · exact HasInducedCycle.not_isTree (by decide) h3 hIRtree
    · exact HasInducedCycle.not_isTree (by decide) h4 hIRtree
  obtain ⟨X, hnotind⟩ := hex
  have hnotind' : ∃ u ∈ X.1, ∃ v ∈ X.1, u ≠ v ∧ G.Adj u v := by
    by_contra h
    push Not at h
    exact hnotind fun u hu v hv huv ↦ h u hu v hv huv
  obtain ⟨u, hu, v, hv, huv, hadj⟩ := hnotind'
  let S : Set (Fin n) := {x ∈ X.1 | ∃ y ∈ X.1, G.Adj x y}
  have hSsub : S ⊆ X.1 := fun _ hx ↦ hx.1
  have hSle : S.ncard ≤ 2 := by
    have hle := (le_ediam_irGraph_of_ncard_pos_degree_or_epn hSsub fun x hx ↦
      Or.inl hx.2).trans hIRdiam
    exact Nat.cast_le.mp hle
  have huniq : ∀ a ∈ X.1, ∀ b ∈ X.1, G.Adj a b → (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
    intro a ha b hb hab
    have hmem : ∀ x ∈ X.1, (∃ y ∈ X.1, G.Adj x y) → x = u ∨ x = v := by
      intro x hx hxy
      by_contra hnot
      push Not at hnot
      have hsub3 : ({u, v, x} : Set (Fin n)) ⊆ S := by
        rintro z (rfl | rfl | rfl)
        · exact ⟨hu, v, hv, hadj⟩
        · exact ⟨hv, u, hu, hadj.symm⟩
        · exact ⟨hx, hxy⟩
      have hu_not : u ∉ ({v, x} : Set (Fin n)) := fun h ↦ by
        rw [Set.mem_insert_iff, Set.mem_singleton_iff] at h
        exact h.elim huv hnot.1.symm
      have hc3 : ({u, v, x} : Set (Fin n)).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem hu_not (Set.toFinite _), Set.ncard_pair hnot.2.symm]
      have hle3 : 3 ≤ S.ncard := hc3 ▸ Set.ncard_le_ncard hsub3 (Set.toFinite S)
      omega
    rcases hmem a ha ⟨b, hb, hab⟩ with rfl | rfl <;>
      rcases hmem b hb ⟨a, ha, hab.symm⟩ with rfl | rfl
    · exact absurd rfl hab.ne
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hab.ne
  exact HasInducedCycle.not_isTree (by decide)
    (hasInducedCycle_four_irGraph_of_induce_unique_edge hu hv hadj huniq) hIRtree

/-- No star graph on at least `3` vertices is an `IR`-graph. -/
theorem not_isIRGraph_starGraph {r : V} (hcard : 3 ≤ Nat.card V) :
    ¬ IsIRGraph (starGraph r) := by
  have hdiam : (starGraph r).ediam ≤ 2 := by
    refine ediam_le_of_edist_le fun x y ↦ ?_
    by_cases hxy : x = y
    · subst hxy; simp
    · by_cases hx : x = r
      · subst hx
        exact (edist_le_one_of_adj (starGraph_center_adj hxy)).trans (by simp)
      · by_cases hy : y = r
        · subst hy
          exact (edist_le_one_of_adj (starGraph_center_adj' (Ne.symm hx))).trans (by simp)
        · calc (starGraph r).edist x y
            _ ≤ (starGraph r).edist x r + (starGraph r).edist r y :=
                _root_.SimpleGraph.edist_triangle
            _ ≤ 1 + 1 := add_le_add
                (edist_le_one_of_adj (starGraph_center_adj' (Ne.symm hx)))
                (edist_le_one_of_adj (starGraph_center_adj (Ne.symm hy)))
            _ = 2 := by rw [one_add_one_eq_two]
  exact not_isIRGraph_of_isTree_of_ediam_le_two_of_three_le_card
    (isTree_starGraph r) hdiam hcard

/-- The `3`-vertex path `P_3` is not an `IR`-graph. -/
theorem not_isIRGraph_pathGraph_three : ¬ IsIRGraph (pathGraph 3) :=
  not_isIRGraph_of_isTree_of_ediam_le_two_of_three_le_card
    (isTree_pathGraph.mpr (by decide)) (by rw [ediam_pathGraph]; decide) (by simp)

/-- The empty path `P_0` is not an `IR`-graph (every `IR`-graph has at least one vertex). -/
theorem not_isIRGraph_pathGraph_zero : ¬ IsIRGraph (pathGraph 0) := by
  rw [isIRGraph_def]
  rintro ⟨_, G, ⟨e⟩⟩
  exact Fin.elim0 (e (Classical.arbitrary _))

/-- The empty cycle `C_0` is not an `IR`-graph (every `IR`-graph has at least one vertex). -/
theorem not_isIRGraph_cycleGraph_zero : ¬ IsIRGraph (cycleGraph 0) := by
  rw [isIRGraph_def]
  rintro ⟨_, G, ⟨e⟩⟩
  exact Fin.elim0 (e (Classical.arbitrary _))

/-- **Path non-realizability conjecture** (Mynhardt–Roux): for every `n ≥ 3`, the path graph `P_n`
is not an `IR`-graph. -/
def PathNotIRGraphConjecture : Prop := ∀ n : ℕ, 3 ≤ n → ¬ IsIRGraph (pathGraph n)

/-- Definitional expansion of `PaperLib.SimpleGraph.PathNotIRGraphConjecture`. -/
lemma pathNotIRGraphConjecture_def :
    PathNotIRGraphConjecture = ∀ n : ℕ, 3 ≤ n → ¬ IsIRGraph (pathGraph n) := by rfl

/-- Logical characterization of `PaperLib.SimpleGraph.PathNotIRGraphConjecture`. -/
@[grind =]
lemma pathNotIRGraphConjecture_iff :
    PathNotIRGraphConjecture ↔ ∀ n : ℕ, 3 ≤ n → ¬ IsIRGraph (pathGraph n) := Iff.rfl

/-- Conditional instantiation of `PaperLib.SimpleGraph.PathNotIRGraphConjecture`. -/
theorem PathNotIRGraphConjecture.not_isIRGraph (h : PathNotIRGraphConjecture) {n : ℕ}
    (hn : 3 ≤ n) : ¬ IsIRGraph (pathGraph n) := by
  exact h n hn

/-- **Cycle non-realizability conjecture** (Mynhardt–Roux): for every `n ≥ 5`, the cycle graph
`C_n` is not an `IR`-graph. -/
def CycleNotIRGraphConjecture : Prop := ∀ n : ℕ, 5 ≤ n → ¬ IsIRGraph (cycleGraph n)

/-- Definitional expansion of `PaperLib.SimpleGraph.CycleNotIRGraphConjecture`. -/
lemma cycleNotIRGraphConjecture_def :
    CycleNotIRGraphConjecture = ∀ n : ℕ, 5 ≤ n → ¬ IsIRGraph (cycleGraph n) := by rfl

/-- Logical characterization of `PaperLib.SimpleGraph.CycleNotIRGraphConjecture`. -/
@[grind =]
lemma cycleNotIRGraphConjecture_iff :
    CycleNotIRGraphConjecture ↔ ∀ n : ℕ, 5 ≤ n → ¬ IsIRGraph (cycleGraph n) := Iff.rfl

/-- Conditional instantiation of `PaperLib.SimpleGraph.CycleNotIRGraphConjecture`. -/
theorem CycleNotIRGraphConjecture.not_isIRGraph (h : CycleNotIRGraphConjecture) {n : ℕ}
    (hn : 5 ≤ n) : ¬ IsIRGraph (cycleGraph n) := by
  exact h n hn

end ExamplesAndConjectures

end PaperLib.SimpleGraph
