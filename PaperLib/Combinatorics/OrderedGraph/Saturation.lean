module

public import PaperLib.Combinatorics.OrderedGraph.Basic
public import Mathlib.Analysis.Asymptotics.Theta
public import TauCeti.Combinatorics.SimpleGraph.Sum

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import Mathlib.Data.Finset.Sort

/-!
# Ordered Graph Saturation and the Bošković–Keszegh Dichotomy

Ordered saturation and semisaturation theory for vertex-ordered simple graphs (Bošković–Keszegh):
1. **Predicates, extension, and extremal functions**: `OrderedCreatesNewCopy`,
   `IsOrderedSemisaturated`, `IsOrderedSaturated`, `exists_isOrderedSaturated_ge`, `orderedSatSet`,
   `orderedSsatSet`, `orderedSat`, `orderedSsat`, domain criteria, attainment, $\binom{n}{2}$
   bounds, and pattern order-isomorphism / `reverseOrderedGraph` invariance.
2. **Consecutive isolated-interval duplication**: pushing an ordered `G`-saturated host on `Fin n₀`
   with `L ≥ max |U| 2` consecutive isolated vertices along `Fin.succAboveEmb` preserves edge count
   and ordered `G`-saturation; a gap pigeonhole injection yields `n ≤ 2 * L * #H.edgeFinset + L - 1`
   when `L` consecutive isolated vertices are absent, characterizing `orderedSat · G = O(1)`.
3. **Bošković–Keszegh linear bound and dichotomy**: prefix-graph threshold extraction and
   right-degree summation yield `orderedSat n G ≤ 3 * |U| * n` (`G ≠ ⊥`, `n ≥ 2 * |U|`), giving
   `orderedSat · G = O(n)` and the unconditional dichotomy `O(1)` vs `Θ(n)`.
4. **Benchmarks**: `orderedSat n (pathGraph 2) = 0`, `orderedSsat n (pathGraph 2) = 0`, and
   `orderedSat n orderedArchGraph = n - 1` (`Θ(n)`), with `orderedArchGraph ≃g K₂ ⊕g K₁`.

## Main declarations

- `SimpleGraph.OrderedCreatesNewCopy`, `SimpleGraph.IsOrderedSemisaturated`,
  `SimpleGraph.IsOrderedSaturated`, `SimpleGraph.exists_isOrderedSaturated_ge`,
  `SimpleGraph.orderedSatSet`, `SimpleGraph.orderedSsatSet`, `SimpleGraph.orderedSat`,
  `SimpleGraph.orderedSsat`, `SimpleGraph.orderedSatSet_nonempty_iff`,
  `SimpleGraph.orderedSat_eq_zero_of_eq_bot`, `SimpleGraph.orderedSat_reverseOrderedGraph`
- `SimpleGraph.isOrderedSaturated_map_succAboveEmb_of_consecutive_isolated`,
  `SimpleGraph.le_two_mul_card_edgeFinset_of_not_consecutive_isolated`,
  `SimpleGraph.isBigO_one_orderedSat_iff_exists_consecutive_isolated`
- `SimpleGraph.orderedSat_le_three_mul_card_mul`, `SimpleGraph.isBigO_id_orderedSat`,
  `SimpleGraph.boskovic_keszegh_ordered_dichotomy`,
  `SimpleGraph.boskovic_keszegh_ordered_dichotomy_of_ne_bot`
- `SimpleGraph.orderedSat_pathGraph_two`, `SimpleGraph.orderedSsat_pathGraph_two`,
  `SimpleGraph.orderedArchGraph`, `SimpleGraph.orderedSat_orderedArchGraph`,
  `SimpleGraph.isTheta_id_orderedSat_orderedArchGraph`, `SimpleGraph.orderedArchGraphIsoTopSumBot`

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Filter Finset Function

namespace SimpleGraph

/-! ### 1. Ordered saturation, semisaturation, greedy extension, and extremal functions -/

section Predicates
variable {U U' V : Type*} [Preorder U] [Preorder U'] [Preorder V]

/-- Inserting `s(u, v)` into `H` creates a new ordered copy of `G` if some
`f : OrderedCopy G (H ⊔ edge u v)` maps an edge of `G` onto `s(u, v)`. -/
def OrderedCreatesNewCopy (G : SimpleGraph U) (H : SimpleGraph V) (u v : V) : Prop :=
  ∃ f : OrderedCopy G (H ⊔ edge u v), ∃ x y : U, G.Adj x y ∧ s(f x, f y) = s(u, v)

theorem orderedCreatesNewCopy_def (G : SimpleGraph U) (H : SimpleGraph V) (u v : V) :
    G.OrderedCreatesNewCopy H u v =
      (∃ f : OrderedCopy G (H ⊔ edge u v), ∃ x y : U, G.Adj x y ∧ s(f x, f y) = s(u, v)) := rfl

@[simp, grind =] theorem orderedCreatesNewCopy_iff {G : SimpleGraph U} {H : SimpleGraph V}
    {u v : V} : G.OrderedCreatesNewCopy H u v ↔
      ∃ f : OrderedCopy G (H ⊔ edge u v), ∃ x y : U, G.Adj x y ∧ s(f x, f y) = s(u, v) := Iff.rfl

/-- Equivalent oriented-endpoint characterization of `OrderedCreatesNewCopy`. -/
theorem orderedCreatesNewCopy_iff_exists_adj_eq {G : SimpleGraph U} {H : SimpleGraph V} {u v : V} :
    G.OrderedCreatesNewCopy H u v ↔
      ∃ f : OrderedCopy G (H ⊔ edge u v), ∃ x y : U, G.Adj x y ∧ f x = u ∧ f y = v := by
  rw [orderedCreatesNewCopy_def]
  refine ⟨fun ⟨f, x, y, hxy, heq⟩ ↦ (Sym2.eq_iff.mp heq).elim
      (fun ⟨hx, hy⟩ ↦ ⟨f, x, y, hxy, hx, hy⟩) fun ⟨hx, hy⟩ ↦ ⟨f, y, x, hxy.symm, hy, hx⟩,
    fun ⟨f, x, y, hxy, hx, hy⟩ ↦ ⟨f, x, y, hxy, by rw [hx, hy]⟩⟩

/-- If inserting `s(u, v)` creates a new ordered copy of `G`, then `u ≠ v`. -/
theorem OrderedCreatesNewCopy.ne {G : SimpleGraph U} {H : SimpleGraph V} {u v : V}
    (h : G.OrderedCreatesNewCopy H u v) : u ≠ v :=
  let ⟨f, _, _, hxy, hx, hy⟩ := orderedCreatesNewCopy_iff_exists_adj_eq.mp h
  fun huv ↦ G.ne_of_adj hxy (f.injective (hx.trans (huv.trans hy.symm)))

/-- Symmetry of `OrderedCreatesNewCopy` in the inserted edge endpoints. -/
theorem OrderedCreatesNewCopy.symm {G : SimpleGraph U} {H : SimpleGraph V} {u v : V}
    (h : G.OrderedCreatesNewCopy H u v) : G.OrderedCreatesNewCopy H v u :=
  let ⟨f, x, y, hxy, heq⟩ := h
  ⟨(OrderedCopy.ofLE _ _ (by rw [edge_comm])).comp f, x, y, hxy, heq.trans Sym2.eq_swap⟩

/-- Symmetry equivalence for `OrderedCreatesNewCopy`. -/
theorem orderedCreatesNewCopy_comm {G : SimpleGraph U} {H : SimpleGraph V} {u v : V} :
    G.OrderedCreatesNewCopy H u v ↔ G.OrderedCreatesNewCopy H v u := ⟨.symm, .symm⟩

/-- Creating a new ordered copy of `G` in `H ⊔ edge u v` implies `G ⊑ₒ H ⊔ edge u v`. -/
theorem OrderedCreatesNewCopy.isOrderedContained {G : SimpleGraph U} {H : SimpleGraph V} {u v : V}
    (h : G.OrderedCreatesNewCopy H u v) : G ⊑ₒ H ⊔ edge u v := let ⟨f, _⟩ := h; ⟨f⟩

/-- When `H` is ordered `G`-free, `G.OrderedCreatesNewCopy H u v ↔ G ⊑ₒ H ⊔ edge u v`. -/
theorem OrderedFree.orderedCreatesNewCopy_iff {G : SimpleGraph U} {H : SimpleGraph V}
    (hfree : G.OrderedFree H) {u v : V} :
    G.OrderedCreatesNewCopy H u v ↔ G ⊑ₒ H ⊔ edge u v := by
  refine ⟨OrderedCreatesNewCopy.isOrderedContained, fun h ↦ by_contra fun hnot ↦ ?_⟩
  obtain ⟨f⟩ := isOrderedContained_iff.mp h
  refine orderedFree_iff.mp hfree (isOrderedContained_iff.mpr
    ⟨OrderedCopy.mk' f f.strictMono (fun {x y} hxy ↦ ?_) f.injective⟩)
  exact ((sup_adj ..).mp (f.map_adj hxy)).resolve_right fun hedge ↦
    hnot ⟨f, x, y, hxy, ((adj_edge u v).mp hedge).1.symm⟩

/-- `H` is ordered `G`-semisaturated if inserting any missing edge creates a new ordered copy. -/
def IsOrderedSemisaturated (G : SimpleGraph U) (H : SimpleGraph V) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → ¬ H.Adj u v → G.OrderedCreatesNewCopy H u v

theorem isOrderedSemisaturated_def (G : SimpleGraph U) (H : SimpleGraph V) :
    G.IsOrderedSemisaturated H =
      (∀ ⦃u v : V⦄, u ≠ v → ¬ H.Adj u v → G.OrderedCreatesNewCopy H u v) := rfl

@[simp, grind =] theorem isOrderedSemisaturated_iff {G : SimpleGraph U} {H : SimpleGraph V} :
    G.IsOrderedSemisaturated H ↔
      ∀ ⦃u v : V⦄, u ≠ v → ¬ H.Adj u v → G.OrderedCreatesNewCopy H u v := Iff.rfl

/-- The complete graph `⊤` on any preordered vertex type is ordered `G`-semisaturated. -/
theorem isOrderedSemisaturated_top (G : SimpleGraph U) :
    G.IsOrderedSemisaturated (⊤ : SimpleGraph V) := fun _ _ hne hnadj ↦ (hnadj hne).elim

/-- `H` is ordered `G`-saturated if `H` is ordered `G`-free and any missing edge creates a copy. -/
def IsOrderedSaturated (G : SimpleGraph U) (H : SimpleGraph V) : Prop :=
  G.OrderedFree H ∧ ∀ ⦃u v : V⦄, u ≠ v → ¬ H.Adj u v → G ⊑ₒ H ⊔ edge u v

theorem isOrderedSaturated_def (G : SimpleGraph U) (H : SimpleGraph V) :
    G.IsOrderedSaturated H =
      (G.OrderedFree H ∧ ∀ ⦃u v : V⦄, u ≠ v → ¬ H.Adj u v → G ⊑ₒ H ⊔ edge u v) := rfl

@[simp, grind =] theorem isOrderedSaturated_iff {G : SimpleGraph U} {H : SimpleGraph V} :
    G.IsOrderedSaturated H ↔
      G.OrderedFree H ∧ ∀ ⦃u v : V⦄, u ≠ v → ¬ H.Adj u v → G ⊑ₒ H ⊔ edge u v := Iff.rfl

/-- Every ordered `G`-saturated graph is ordered `G`-free. -/
theorem IsOrderedSaturated.orderedFree {G : SimpleGraph U} {H : SimpleGraph V}
    (h : G.IsOrderedSaturated H) : G.OrderedFree H := h.1

/-- Every ordered `G`-saturated graph is ordered `G`-semisaturated. -/
theorem IsOrderedSaturated.isOrderedSemisaturated {G : SimpleGraph U} {H : SimpleGraph V}
    (h : G.IsOrderedSaturated H) : G.IsOrderedSemisaturated H :=
  fun _ _ hne hnadj ↦ (h.1.orderedCreatesNewCopy_iff).mpr (h.2 hne hnadj)

/-- `H` is ordered `G`-saturated iff `H` is ordered `G`-free and ordered `G`-semisaturated. -/
theorem isOrderedSaturated_iff_orderedFree_and_isOrderedSemisaturated
    {G : SimpleGraph U} {H : SimpleGraph V} :
    G.IsOrderedSaturated H ↔ G.OrderedFree H ∧ G.IsOrderedSemisaturated H :=
  ⟨fun h ↦ ⟨h.1, h.isOrderedSemisaturated⟩,
    fun ⟨hfree, hsemi⟩ ↦ ⟨hfree, fun _ _ hne hnadj ↦ (hsemi hne hnadj).isOrderedContained⟩⟩

/-- Pushing the pattern graph forward along an order isomorphism preserves ordered containment. -/
theorem map_orderIso_isOrderedContained_iff (e : U ≃o U') {G : SimpleGraph U} {H : SimpleGraph V} :
    G.map e.toEquiv ⊑ₒ H ↔ G ⊑ₒ H :=
  ⟨fun h ↦ (isOrderedContained_iff.mpr ⟨OrderedCopy.mapOrderIso G e⟩).trans h,
    fun h ↦ (isOrderedContained_iff.mpr ⟨OrderedCopy.mapOrderIsoSymm G e⟩).trans h⟩

/-- Pushing the pattern graph forward along an order isomorphism preserves ordered avoidance. -/
theorem map_orderIso_orderedFree_iff (e : U ≃o U') {G : SimpleGraph U} {H : SimpleGraph V} :
    (G.map e.toEquiv).OrderedFree H ↔ G.OrderedFree H := by
  rw [orderedFree_def, orderedFree_def, map_orderIso_isOrderedContained_iff]

/-- Pattern order-isomorphism invariance of `OrderedCreatesNewCopy`. -/
theorem orderedCreatesNewCopy_map_orderIso_left_iff (e : U ≃o U') {G : SimpleGraph U}
    {H : SimpleGraph V} {u v : V} :
    (G.map e.toEquiv).OrderedCreatesNewCopy H u v ↔ G.OrderedCreatesNewCopy H u v := by
  simp only [orderedCreatesNewCopy_iff_exists_adj_eq]; refine ⟨?_, ?_⟩
  · rintro ⟨f, _, _, ⟨_, x, y, hxy, rfl, rfl⟩, hx, hy⟩
    exact ⟨f.comp (OrderedCopy.mapOrderIso G e), x, y, hxy, hx, hy⟩
  · rintro ⟨f, x, y, hxy, hx, hy⟩
    exact ⟨f.comp (OrderedCopy.mapOrderIsoSymm G e), e x, e y,
      ⟨e.injective.ne (G.ne_of_adj hxy), x, y, hxy, rfl, rfl⟩,
      by change f (e.symm (e x)) = u; rw [e.symm_apply_apply, hx],
      by change f (e.symm (e y)) = v; rw [e.symm_apply_apply, hy]⟩

/-- Pattern order-isomorphism invariance of `IsOrderedSemisaturated`. -/
theorem isOrderedSemisaturated_map_orderIso_left_iff (e : U ≃o U') {G : SimpleGraph U}
    {H : SimpleGraph V} :
    (G.map e.toEquiv).IsOrderedSemisaturated H ↔ G.IsOrderedSemisaturated H :=
  forall₄_congr fun _ _ _ _ ↦ orderedCreatesNewCopy_map_orderIso_left_iff e

/-- Pattern order-isomorphism invariance of `IsOrderedSaturated`. -/
theorem isOrderedSaturated_map_orderIso_left_iff (e : U ≃o U') {G : SimpleGraph U}
    {H : SimpleGraph V} : (G.map e.toEquiv).IsOrderedSaturated H ↔ G.IsOrderedSaturated H := by
  rw [isOrderedSaturated_iff_orderedFree_and_isOrderedSemisaturated,
    isOrderedSaturated_iff_orderedFree_and_isOrderedSemisaturated,
    map_orderIso_orderedFree_iff, isOrderedSemisaturated_map_orderIso_left_iff]
end Predicates

section ReverseInvariance
/-- Order reversal distributes over adjoining a single edge on `Fin n`. -/
theorem reverseOrderedGraph_sup_edge {n : ℕ} (H : SimpleGraph (Fin n)) (u v : Fin n) :
    reverseOrderedGraph (H ⊔ edge u v) = reverseOrderedGraph H ⊔ edge u.rev v.rev := by
  ext a b; simp only [reverseOrderedGraph_adj, sup_adj, edge_adj, ne_eq, Fin.rev_inj]
  have hrev : ∀ x y : Fin n, x.rev = y ↔ x = y.rev :=
    fun _ _ ↦ ⟨fun h ↦ by rw [← h, Fin.rev_rev], fun h ↦ by rw [h, Fin.rev_rev]⟩
  simp only [hrev]

/-- Simultaneous vertex-order reversal preserves `OrderedCreatesNewCopy` on `Fin`. -/
theorem orderedCreatesNewCopy_reverseOrderedGraph_iff {k n : ℕ} {G : SimpleGraph (Fin k)}
    {H : SimpleGraph (Fin n)} {u v : Fin n} :
    (reverseOrderedGraph G).OrderedCreatesNewCopy (reverseOrderedGraph H) u.rev v.rev ↔
      G.OrderedCreatesNewCopy H u v := by
  have aux : ∀ {k' n' : ℕ} {G' : SimpleGraph (Fin k')} {H' : SimpleGraph (Fin n')} {a b : Fin n'},
      G'.OrderedCreatesNewCopy H' a b →
        (reverseOrderedGraph G').OrderedCreatesNewCopy (reverseOrderedGraph H') a.rev b.rev := by
    intro _ _ _ H' a b h
    obtain ⟨f, x, y, hxy, hx, hy⟩ := orderedCreatesNewCopy_iff_exists_adj_eq.mp h
    exact orderedCreatesNewCopy_iff_exists_adj_eq.mpr
      ⟨(OrderedCopy.ofLE _ _ (reverseOrderedGraph_sup_edge H' a b).le).comp f.reverse,
        x.rev, y.rev, by simpa using hxy, by simp [hx], by simp [hy]⟩
  exact ⟨fun h ↦ by simpa only [reverseOrderedGraph_reverseOrderedGraph, Fin.rev_rev] using aux h,
    aux⟩

/-- Simultaneous vertex-order reversal preserves `IsOrderedSemisaturated` on `Fin`. -/
theorem isOrderedSemisaturated_reverseOrderedGraph_iff {k n : ℕ} {G : SimpleGraph (Fin k)}
    {H : SimpleGraph (Fin n)} :
    (reverseOrderedGraph G).IsOrderedSemisaturated (reverseOrderedGraph H) ↔
      G.IsOrderedSemisaturated H := by
  rw [isOrderedSemisaturated_def, isOrderedSemisaturated_def]
  refine ⟨fun h u v hne hnadj ↦ orderedCreatesNewCopy_reverseOrderedGraph_iff.mp
      (h (mt Fin.rev_inj.mp hne) (by simpa using hnadj)), fun h u v hne hnadj ↦ ?_⟩
  simpa only [Fin.rev_rev] using orderedCreatesNewCopy_reverseOrderedGraph_iff.mpr
    (h (mt Fin.rev_inj.mp hne) (by simpa using hnadj))

/-- Simultaneous vertex-order reversal preserves `IsOrderedSaturated` on `Fin`. -/
theorem isOrderedSaturated_reverseOrderedGraph_iff {k n : ℕ} {G : SimpleGraph (Fin k)}
    {H : SimpleGraph (Fin n)} :
    (reverseOrderedGraph G).IsOrderedSaturated (reverseOrderedGraph H) ↔
      G.IsOrderedSaturated H := by
  rw [isOrderedSaturated_iff_orderedFree_and_isOrderedSemisaturated,
    isOrderedSaturated_iff_orderedFree_and_isOrderedSemisaturated,
    orderedFree_reverseOrderedGraph_iff, isOrderedSemisaturated_reverseOrderedGraph_iff]
end ReverseInvariance

section GreedyExtension
variable {U V : Type*} [Preorder U] [Finite V] [Preorder V]
/-- Every ordered `G`-free graph `H₀` on a finite preordered `V` extends to an ordered
`G`-saturated supergraph `H ≥ H₀`. -/
theorem exists_isOrderedSaturated_ge {G : SimpleGraph U} {H₀ : SimpleGraph V}
    (hfree : G.OrderedFree H₀) : ∃ H : SimpleGraph V, H₀ ≤ H ∧ G.IsOrderedSaturated H := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let p : SimpleGraph V → Prop := fun H ↦ H₀ ≤ H ∧ G.OrderedFree H
  obtain ⟨H, _, hExt⟩ := (exists_isExtremal_iff_exists p).mpr ⟨H₀, le_rfl, hfree⟩
  refine ⟨H, hExt.prop.1, hExt.prop.2, fun u v hne hnadj ↦ by_contra fun hnot ↦ ?_⟩
  exact not_lt_of_ge (hExt.2 ⟨hExt.prop.1.trans le_sup_left, orderedFree_iff.mpr hnot⟩)
    (by convert Finset.card_lt_card (edgeFinset_strict_mono (H.lt_sup_edge u v hne hnadj)))
end GreedyExtension

section ExtremalFunctions
variable {U U' : Type*} [Preorder U] [Preorder U']

/-- The set of edge counts of ordered `G`-saturated simple graphs on `Fin n`. -/
def orderedSatSet (n : ℕ) (G : SimpleGraph U) : Set ℕ :=
  {m : ℕ | ∃ (H : SimpleGraph (Fin n)) (_ : Fintype H.edgeSet),
    G.IsOrderedSaturated H ∧ #H.edgeFinset = m}

theorem orderedSatSet_def (n : ℕ) (G : SimpleGraph U) :
    orderedSatSet n G = {m : ℕ | ∃ (H : SimpleGraph (Fin n)) (_ : Fintype H.edgeSet),
      G.IsOrderedSaturated H ∧ #H.edgeFinset = m} := rfl

@[simp, grind =] theorem mem_orderedSatSet_iff {n : ℕ} {G : SimpleGraph U} {m : ℕ} :
    m ∈ orderedSatSet n G ↔ ∃ (H : SimpleGraph (Fin n)) (_ : Fintype H.edgeSet),
      G.IsOrderedSaturated H ∧ #H.edgeFinset = m := Iff.rfl

/-- The set of edge counts of ordered `G`-semisaturated simple graphs on `Fin n`. -/
def orderedSsatSet (n : ℕ) (G : SimpleGraph U) : Set ℕ :=
  {m : ℕ | ∃ (H : SimpleGraph (Fin n)) (_ : Fintype H.edgeSet),
    G.IsOrderedSemisaturated H ∧ #H.edgeFinset = m}

theorem orderedSsatSet_def (n : ℕ) (G : SimpleGraph U) :
    orderedSsatSet n G = {m : ℕ | ∃ (H : SimpleGraph (Fin n)) (_ : Fintype H.edgeSet),
      G.IsOrderedSemisaturated H ∧ #H.edgeFinset = m} := rfl

@[simp, grind =] theorem mem_orderedSsatSet_iff {n : ℕ} {G : SimpleGraph U} {m : ℕ} :
    m ∈ orderedSsatSet n G ↔ ∃ (H : SimpleGraph (Fin n)) (_ : Fintype H.edgeSet),
      G.IsOrderedSemisaturated H ∧ #H.edgeFinset = m := Iff.rfl

/-- Ordered saturation number $\mathrm{sat}_<(n, G) := \inf \mathcal{S}_<(n, G)$ (`0` if empty). -/
noncomputable def orderedSat (n : ℕ) (G : SimpleGraph U) : ℕ := sInf (orderedSatSet n G)

theorem orderedSat_def (n : ℕ) (G : SimpleGraph U) :
    orderedSat n G = sInf (orderedSatSet n G) := rfl

/-- Ordered semisaturation number $\mathrm{ssat}_<(n, G) := \inf \mathcal{SS}_<(n, G)$. -/
noncomputable def orderedSsat (n : ℕ) (G : SimpleGraph U) : ℕ := sInf (orderedSsatSet n G)

theorem orderedSsat_def (n : ℕ) (G : SimpleGraph U) :
    orderedSsat n G = sInf (orderedSsatSet n G) := rfl

/-- `orderedSatSet n G` is nonempty iff the edgeless graph on `Fin n` is ordered `G`-free. -/
theorem orderedSatSet_nonempty_iff {n : ℕ} {G : SimpleGraph U} :
    (orderedSatSet n G).Nonempty ↔ G.OrderedFree (⊥ : SimpleGraph (Fin n)) := by
  refine ⟨fun ⟨_, _, _, hSat, _⟩ ↦ hSat.1.mono bot_le, fun hfree ↦ ?_⟩; classical
  obtain ⟨H, -, hSat⟩ := exists_isOrderedSaturated_ge hfree
  exact ⟨#H.edgeFinset, H, inferInstance, hSat, rfl⟩

/-- Whenever `G ≠ ⊥`, `orderedSatSet n G` is nonempty for all `n : ℕ`. -/
theorem orderedSatSet_nonempty_of_ne_bot {n : ℕ} {G : SimpleGraph U} (hG : G ≠ ⊥) :
    (orderedSatSet n G).Nonempty := orderedSatSet_nonempty_iff.mpr (orderedFree_bot hG)

/-- `orderedSsatSet n G` is nonempty for all `n : ℕ`, witnessed by `⊤ : SimpleGraph (Fin n)`. -/
theorem orderedSsatSet_nonempty (n : ℕ) (G : SimpleGraph U) : (orderedSsatSet n G).Nonempty := by
  classical
  exact ⟨#(⊤ : SimpleGraph (Fin n)).edgeFinset, ⊤, inferInstance, isOrderedSemisaturated_top G, rfl⟩

/-- When `orderedSatSet n G` is nonempty, `orderedSat n G` is attained on `Fin n`. -/
theorem exists_isOrderedSaturated_card_edgeFinset_eq {n : ℕ} {G : SimpleGraph U}
    (hne : (orderedSatSet n G).Nonempty) :
    ∃ (H : SimpleGraph (Fin n)) (_ : Fintype H.edgeSet),
      G.IsOrderedSaturated H ∧ #H.edgeFinset = orderedSat n G := Nat.sInf_mem hne

/-- For every `n` and `G`, `orderedSsat n G` is attained on `Fin n`. -/
theorem exists_isOrderedSemisaturated_card_edgeFinset_eq (n : ℕ) (G : SimpleGraph U) :
    ∃ (H : SimpleGraph (Fin n)) (_ : Fintype H.edgeSet),
      G.IsOrderedSemisaturated H ∧ #H.edgeFinset = orderedSsat n G :=
  Nat.sInf_mem (orderedSsatSet_nonempty n G)

/-- Every ordered `G`-saturated graph on `Fin n` has at least `orderedSat n G` edges. -/
theorem orderedSat_le_of_isOrderedSaturated {n : ℕ} {G : SimpleGraph U}
    {H : SimpleGraph (Fin n)} [Fintype H.edgeSet] (h : G.IsOrderedSaturated H) :
    orderedSat n G ≤ #H.edgeFinset := Nat.sInf_le ⟨H, inferInstance, h, rfl⟩

/-- Every ordered `G`-semisaturated graph on `Fin n` has at least `orderedSsat n G` edges. -/
theorem orderedSsat_le_of_isOrderedSemisaturated {n : ℕ} {G : SimpleGraph U}
    {H : SimpleGraph (Fin n)} [Fintype H.edgeSet] (h : G.IsOrderedSemisaturated H) :
    orderedSsat n G ≤ #H.edgeFinset := Nat.sInf_le ⟨H, inferInstance, h, rfl⟩

/-- Universal upper bound `orderedSat n G ≤ n.choose 2`. -/
theorem orderedSat_le_choose_two (n : ℕ) (G : SimpleGraph U) : orderedSat n G ≤ n.choose 2 := by
  by_cases hne : (orderedSatSet n G).Nonempty
  · obtain ⟨H, _, _, hcard⟩ := exists_isOrderedSaturated_card_edgeFinset_eq hne
    simpa [hcard, Fintype.card_fin] using H.card_edgeFinset_le_card_choose_two
  · rw [orderedSat_def, Set.not_nonempty_iff_eq_empty.mp hne, Nat.sInf_empty]; exact Nat.zero_le _

/-- Universal upper bound `orderedSsat n G ≤ n.choose 2`. -/
theorem orderedSsat_le_choose_two (n : ℕ) (G : SimpleGraph U) : orderedSsat n G ≤ n.choose 2 := by
  obtain ⟨H, _, _, hcard⟩ := exists_isOrderedSemisaturated_card_edgeFinset_eq n G
  simpa [hcard, Fintype.card_fin] using H.card_edgeFinset_le_card_choose_two

/-- Whenever `orderedSatSet n G` is nonempty, `orderedSsat n G ≤ orderedSat n G`. -/
theorem orderedSsat_le_orderedSat {n : ℕ} {G : SimpleGraph U}
    (hne : (orderedSatSet n G).Nonempty) : orderedSsat n G ≤ orderedSat n G :=
  let ⟨_, _, hSat, hcard⟩ := exists_isOrderedSaturated_card_edgeFinset_eq hne
  hcard ▸ orderedSsat_le_of_isOrderedSemisaturated hSat.isOrderedSemisaturated

/-- Whenever `G ≠ ⊥`, `orderedSsat n G ≤ orderedSat n G` for all `n : ℕ`. -/
theorem orderedSsat_le_orderedSat_of_ne_bot {n : ℕ} {G : SimpleGraph U} (hG : G ≠ ⊥) :
    orderedSsat n G ≤ orderedSat n G :=
  orderedSsat_le_orderedSat (orderedSatSet_nonempty_of_ne_bot hG)

/-- Pattern order-isomorphism invariance of `orderedSatSet`. -/
theorem orderedSatSet_map_orderIso (n : ℕ) (G : SimpleGraph U) (e : U ≃o U') :
    orderedSatSet n (G.map e.toEquiv) = orderedSatSet n G := by
  ext m; simp only [mem_orderedSatSet_iff, isOrderedSaturated_map_orderIso_left_iff]

/-- Pattern order-isomorphism invariance of `orderedSsatSet`. -/
theorem orderedSsatSet_map_orderIso (n : ℕ) (G : SimpleGraph U) (e : U ≃o U') :
    orderedSsatSet n (G.map e.toEquiv) = orderedSsatSet n G := by
  ext m; simp only [mem_orderedSsatSet_iff, isOrderedSemisaturated_map_orderIso_left_iff]

/-- Pattern order-isomorphism invariance of `orderedSat`. -/
theorem orderedSat_map_orderIso (n : ℕ) (G : SimpleGraph U) (e : U ≃o U') :
    orderedSat n (G.map e.toEquiv) = orderedSat n G := by
  rw [orderedSat_def, orderedSat_def, orderedSatSet_map_orderIso]

/-- Pattern order-isomorphism invariance of `orderedSsat`. -/
theorem orderedSsat_map_orderIso (n : ℕ) (G : SimpleGraph U) (e : U ≃o U') :
    orderedSsat n (G.map e.toEquiv) = orderedSsat n G := by
  rw [orderedSsat_def, orderedSsat_def, orderedSsatSet_map_orderIso]
end ExtremalFunctions

section BotEmpty
variable {U : Type*} [Fintype U] [LinearOrder U]
/-- When `U` is a finite linear order and `G = ⊥`, `orderedSatSet n G = ∅` for `n ≥ |U|`. -/
theorem orderedSatSet_eq_empty_of_eq_bot {G : SimpleGraph U} (hG : G = ⊥) {n : ℕ}
    (hn : Fintype.card U ≤ n) : orderedSatSet n G = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty, orderedSatSet_nonempty_iff, not_orderedFree]
  let e : U ≃o Fin (Fintype.card U) := (Fintype.orderIsoFinOfCardEq U rfl).symm
  exact isOrderedContained_iff.mpr ⟨OrderedCopy.ofStrictMono (fun u ↦ Fin.castLE hn (e u))
    ((Fin.strictMono_castLE hn).comp e.strictMono) (fun huv ↦ by rw [hG] at huv; exact huv.elim)⟩

/-- When `U` is a finite linear order and `G = ⊥`, `orderedSat n G = 0` for `n ≥ |U|`. -/
theorem orderedSat_eq_zero_of_eq_bot {G : SimpleGraph U} (hG : G = ⊥) {n : ℕ}
    (hn : Fintype.card U ≤ n) : orderedSat n G = 0 := by
  rw [orderedSat_def, orderedSatSet_eq_empty_of_eq_bot hG hn, Nat.sInf_empty]
end BotEmpty

section ReverseExtremal
/-- Reversing the vertex order of `G` on `Fin k` preserves `orderedSatSet n`. -/
theorem orderedSatSet_reverseOrderedGraph {k : ℕ} (n : ℕ) (G : SimpleGraph (Fin k)) :
    orderedSatSet n (reverseOrderedGraph G) = orderedSatSet n G := by
  have sub : ∀ {k' : ℕ} (G' : SimpleGraph (Fin k')),
      orderedSatSet n G' ⊆ orderedSatSet n (reverseOrderedGraph G') := fun G' _ ⟨H, _, hS, hm⟩ ↦ by
    classical exact ⟨reverseOrderedGraph H, inferInstance,
      isOrderedSaturated_reverseOrderedGraph_iff.mpr hS,
      (card_edgeFinset_reverseOrderedGraph H).trans hm⟩
  refine Set.Subset.antisymm ?_ (sub G)
  simpa only [reverseOrderedGraph_reverseOrderedGraph] using sub (reverseOrderedGraph G)

/-- Reversing the vertex order of `G` on `Fin k` preserves `orderedSsatSet n`. -/
theorem orderedSsatSet_reverseOrderedGraph {k : ℕ} (n : ℕ) (G : SimpleGraph (Fin k)) :
    orderedSsatSet n (reverseOrderedGraph G) = orderedSsatSet n G := by
  have sub : ∀ {k' : ℕ} (G' : SimpleGraph (Fin k')),
      orderedSsatSet n G' ⊆ orderedSsatSet n (reverseOrderedGraph G') :=
    fun G' _ ⟨H, _, hS, hm⟩ ↦ by
      classical exact ⟨reverseOrderedGraph H, inferInstance,
        isOrderedSemisaturated_reverseOrderedGraph_iff.mpr hS,
        (card_edgeFinset_reverseOrderedGraph H).trans hm⟩
  refine Set.Subset.antisymm ?_ (sub G)
  simpa only [reverseOrderedGraph_reverseOrderedGraph] using sub (reverseOrderedGraph G)

/-- Order-reversal invariance of `orderedSat` on `Fin k`. -/
@[simp] theorem orderedSat_reverseOrderedGraph {k : ℕ} (n : ℕ) (G : SimpleGraph (Fin k)) :
    orderedSat n (reverseOrderedGraph G) = orderedSat n G := by
  rw [orderedSat_def, orderedSat_def, orderedSatSet_reverseOrderedGraph]

/-- Order-reversal invariance of `orderedSsat` on `Fin k`. -/
@[simp] theorem orderedSsat_reverseOrderedGraph {k : ℕ} (n : ℕ) (G : SimpleGraph (Fin k)) :
    orderedSsat n (reverseOrderedGraph G) = orderedSsat n G := by
  rw [orderedSsat_def, orderedSsat_def, orderedSsatSet_reverseOrderedGraph]
end ReverseExtremal

/-! ### 2. Consecutive isolated-interval duplication and bounded ordered saturation -/

section IntervalDuplication

private lemma val_succAbove_eq {n₀ : ℕ} (z : Fin (n₀ + 1)) (x : Fin n₀) :
    (z.succAbove x : ℕ) = if (x : ℕ) < (z : ℕ) then (x : ℕ) else (x : ℕ) + 1 := by
  split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt z x (Fin.lt_def.mpr (by simpa using h)), Fin.val_castSucc]
  · rw [Fin.succAbove_of_le_castSucc z x (Fin.le_def.mpr (by simp; omega)), Fin.val_succ]

/-- Pushing a graph on `Fin n₀` forward along `Fin.succAboveEmb z` preserves `#edgeFinset`. -/
theorem card_edgeFinset_map_succAboveEmb {n₀ : ℕ} (z : Fin (n₀ + 1)) (H : SimpleGraph (Fin n₀))
    [Fintype H.edgeSet] [Fintype (H.map (Fin.succAboveEmb z)).edgeSet] :
    #(H.map (Fin.succAboveEmb z)).edgeFinset = #H.edgeFinset := by
  classical
  convert card_edgeFinset_map (Fin.succAboveEmb z) H

/-- If `{a, …, a + L - 1}` are isolated in `H : SimpleGraph (Fin n₀)` (`a + L ≤ n₀`), then
`{a, …, a + L}` are isolated in `H.map (Fin.succAboveEmb ⟨a, _⟩)`. -/
theorem isIsolated_map_succAboveEmb_of_consecutive_isolated {n₀ a L : ℕ} (haL : a + L ≤ n₀)
    {H : SimpleGraph (Fin n₀)}
    (hiso : ∀ v : Fin n₀, a ≤ (v : ℕ) → (v : ℕ) < a + L → H.IsIsolated v)
    {w : Fin (n₀ + 1)} (haw : a ≤ (w : ℕ)) (hwL : (w : ℕ) ≤ a + L) :
    (H.map (Fin.succAboveEmb ⟨a, by omega⟩)).IsIsolated w := by
  intro u hadj
  obtain ⟨x, y, hxy, hx, _⟩ := (map_adj (Fin.succAboveEmb ⟨a, by omega⟩) H _ _).mp hadj
  have hxval : (w : ℕ) = if (x : ℕ) < a then (x : ℕ) else (x : ℕ) + 1 := by
    rw [← hx]; exact val_succAbove_eq ⟨a, by omega⟩ x
  rw [hxval] at haw hwL; split_ifs at haw hwL <;> [omega; exact hiso x (by omega) (by omega) y hxy]

/-- If `{a, …, a + L - 1}` are isolated in `H : SimpleGraph (Fin n₀)` (`a + L ≤ n₀`), then for
every `z ∈ [a, a + L]`, `(H.map (Fin.succAboveEmb ⟨a, _⟩)).comap z.succAbove = H`. -/
theorem comap_succAbove_map_succAboveEmb_eq {n₀ a L : ℕ} (haL : a + L ≤ n₀)
    {H : SimpleGraph (Fin n₀)}
    (hiso : ∀ v : Fin n₀, a ≤ (v : ℕ) → (v : ℕ) < a + L → H.IsIsolated v)
    {z : Fin (n₀ + 1)} (haz : a ≤ (z : ℕ)) (hzL : (z : ℕ) ≤ a + L) :
    (H.map (Fin.succAboveEmb ⟨a, by omega⟩)).comap z.succAbove = H := by
  let z₀ : Fin (n₀ + 1) := ⟨a, by omega⟩
  ext x y; rw [comap_adj]
  have hbound : ∀ w : Fin n₀, a ≤ (w : ℕ) → (w : ℕ) < a + L →
      a ≤ (z.succAbove w : ℕ) ∧ (z.succAbove w : ℕ) ≤ a + L := fun w _ _ ↦ by
    rw [val_succAbove_eq]; split_ifs <;> omega
  by_cases hx : a ≤ (x : ℕ) ∧ (x : ℕ) < a + L
  · exact iff_of_false (isIsolated_map_succAboveEmb_of_consecutive_isolated haL hiso
      (hbound x hx.1 hx.2).1 (hbound x hx.1 hx.2).2 _) (hiso x hx.1 hx.2 y)
  · by_cases hy : a ≤ (y : ℕ) ∧ (y : ℕ) < a + L
    · exact iff_of_false (fun h ↦ isIsolated_map_succAboveEmb_of_consecutive_isolated haL hiso
        (hbound y hy.1 hy.2).1 (hbound y hy.1 hy.2).2 _ h.symm) (fun h ↦ hiso y hy.1 hy.2 x h.symm)
    · have hout : ∀ w : Fin n₀, ¬ (a ≤ (w : ℕ) ∧ (w : ℕ) < a + L) →
          z.succAbove w = z₀.succAbove w := fun w _ ↦ Fin.ext (by
        rw [val_succAbove_eq, val_succAbove_eq]; change _ = if (w : ℕ) < a then _ else _
        split_ifs <;> omega)
      rw [hout x hx, hout y hy]; exact map_adj_apply (f := Fin.succAboveEmb z₀)

/-- Consecutive isolated-interval duplication: if `H` is ordered `G`-saturated on `Fin n₀` with
`L ≥ max |U| 2` consecutive isolated vertices, `H.map (Fin.succAboveEmb ⟨a, _⟩)` is ordered
`G`-saturated on `Fin (n₀ + 1)`. -/
theorem isOrderedSaturated_map_succAboveEmb_of_consecutive_isolated {U : Type*} [Fintype U]
    [LinearOrder U] {G : SimpleGraph U} {n₀ a L : ℕ} (haL : a + L ≤ n₀)
    (hL : max (Fintype.card U) 2 ≤ L) {H : SimpleGraph (Fin n₀)} (hSat : G.IsOrderedSaturated H)
    (hiso : ∀ v : Fin n₀, a ≤ (v : ℕ) → (v : ℕ) < a + L → H.IsIsolated v) :
    G.IsOrderedSaturated (H.map (Fin.succAboveEmb ⟨a, by omega⟩)) := by
  classical
  let emb : Fin (L + 1) ↪ Fin (n₀ + 1) :=
    ⟨fun k ↦ ⟨a + (k : ℕ), by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using Fin.mk.inj h)⟩
  let J : Finset (Fin (n₀ + 1)) := Finset.univ.map emb
  have hJ_card : #J = L + 1 := by simp [J]
  have hJ_bounds : ∀ z ∈ J, a ≤ (z : ℕ) ∧ (z : ℕ) ≤ a + L := fun z hz ↦ by
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hz
    change a ≤ a + (k : ℕ) ∧ a + (k : ℕ) ≤ a + L; have := k.isLt; omega
  refine ⟨orderedFree_iff.mpr fun hcopy ↦ ?_, fun u v hne hnadj ↦ ?_⟩
  · obtain ⟨f⟩ := isOrderedContained_iff.mp hcopy
    have hlt : #(Finset.univ.image f) < #J :=
      Finset.card_image_le.trans_lt (by rw [Finset.card_univ, hJ_card]; omega)
    obtain ⟨z, hzJ, hznot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hzne : ∀ x : U, f x ≠ z := fun x hx ↦ hznot (Finset.mem_image.mpr ⟨x, mem_univ x, hx⟩)
    let g : U → Fin n₀ := fun x ↦ (Fin.exists_succAbove_eq (hzne x)).choose
    have hg : ∀ x : U, z.succAbove (g x) = f x := fun x ↦
      (Fin.exists_succAbove_eq (hzne x)).choose_spec
    have hcomap := comap_succAbove_map_succAboveEmb_eq haL hiso (hJ_bounds z hzJ).1
      (hJ_bounds z hzJ).2
    refine orderedFree_iff.mp hSat.1 (isOrderedContained_iff.mpr ⟨OrderedCopy.ofStrictMono g
      (fun x y hxy ↦ (Fin.strictMono_succAbove z).lt_iff_lt.mp (by rw [hg, hg]; exact f.map_lt hxy))
      fun hxy ↦ by rw [← hcomap, comap_adj, hg, hg]; exact f.map_adj hxy⟩)
  · have hlt : #({u, v} : Finset (Fin (n₀ + 1))) < #J :=
      Finset.card_le_two.trans_lt (by rw [hJ_card]; omega)
    obtain ⟨z, hzJ, hznot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hznot
    obtain ⟨u₀, hu₀⟩ := Fin.exists_succAbove_eq (Ne.symm hznot.1)
    obtain ⟨v₀, hv₀⟩ := Fin.exists_succAbove_eq (Ne.symm hznot.2)
    have hcomap := comap_succAbove_map_succAboveEmb_eq haL hiso (hJ_bounds z hzJ).1
      (hJ_bounds z hzJ).2
    obtain ⟨φ⟩ := isOrderedContained_iff.mp (hSat.2
      (fun h : u₀ = v₀ ↦ hne (by rw [← hu₀, ← hv₀, h]))
      fun h ↦ hnadj (by rw [← hu₀, ← hv₀, ← comap_adj, hcomap]; exact h))
    refine isOrderedContained_iff.mpr ⟨OrderedCopy.ofStrictMono (fun x ↦ z.succAbove (φ x))
      ((Fin.strictMono_succAbove z).comp φ.strictMono) fun hxy ↦ ?_⟩
    rcases (sup_adj ..).mp (φ.map_adj hxy) with hH | hedge
    · exact (sup_adj ..).mpr (.inl (by rw [← comap_adj, hcomap]; exact hH))
    · refine (sup_adj ..).mpr (.inr ?_)
      rcases (edge_adj ..).mp hedge with ⟨⟨h₁, h₂⟩ | ⟨h₁, h₂⟩, hne'⟩
      · exact (edge_adj ..).mpr ⟨.inl ⟨by rw [h₁, hu₀], by rw [h₂, hv₀]⟩,
          (Fin.strictMono_succAbove z).injective.ne hne'⟩
      · exact (edge_adj ..).mpr ⟨.inr ⟨by rw [h₁, hv₀], by rw [h₂, hu₀]⟩,
          (Fin.strictMono_succAbove z).injective.ne hne'⟩

/-- Iterating consecutive isolated-interval duplication produces ordered `G`-saturated hosts of
edge count `#H.edgeFinset` on `Fin n` for every `n ≥ n₀`. -/
theorem exists_isOrderedSaturated_card_edgeFinset_eq_of_consecutive_isolated {U : Type*} [Fintype U]
    [LinearOrder U] {G : SimpleGraph U} {n₀ a L : ℕ} (haL : a + L ≤ n₀)
    (hL : max (Fintype.card U) 2 ≤ L) {H : SimpleGraph (Fin n₀)} [Fintype H.edgeSet]
    (hSat : G.IsOrderedSaturated H)
    (hiso : ∀ v : Fin n₀, a ≤ (v : ℕ) → (v : ℕ) < a + L → H.IsIsolated v)
    {n : ℕ} (hn : n₀ ≤ n) :
    ∃ (H' : SimpleGraph (Fin n)) (_ : Fintype H'.edgeSet),
      G.IsOrderedSaturated H' ∧ #H'.edgeFinset = #H.edgeFinset := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn; clear hn
  suffices ∃ (H' : SimpleGraph (Fin (n₀ + d))) (_ : Fintype H'.edgeSet),
      G.IsOrderedSaturated H' ∧ #H'.edgeFinset = #H.edgeFinset ∧
        ∀ v : Fin (n₀ + d), a ≤ (v : ℕ) → (v : ℕ) < a + (L + d) → H'.IsIsolated v by
    obtain ⟨H', _, hSat', hcard', -⟩ := this; exact ⟨H', inferInstance, hSat', hcard'⟩
  induction d with
  | zero => exact ⟨H, inferInstance, hSat, rfl, hiso⟩
  | succ d ih =>
    obtain ⟨Hd, _, hSatd, hcardd, hisod⟩ := ih
    have haLd : a + (L + d) ≤ n₀ + d := by omega
    have hLd : max (Fintype.card U) 2 ≤ L + d := by omega
    have ha_lt : a < n₀ + d + 1 := by omega
    exact ⟨Hd.map (Fin.succAboveEmb ⟨a, ha_lt⟩), inferInstance,
      isOrderedSaturated_map_succAboveEmb_of_consecutive_isolated haLd hLd hSatd hisod,
      (card_edgeFinset_map_succAboveEmb _ Hd).trans hcardd, fun v hav hvL ↦
        isIsolated_map_succAboveEmb_of_consecutive_isolated haLd hisod hav (by omega)⟩

/-- If an ordered `G`-saturated graph `H` on `Fin n₀` has `L ≥ max |U| 2` consecutive isolated
vertices, then `orderedSat n G ≤ #H.edgeFinset` for all `n ≥ n₀`. -/
theorem orderedSat_le_card_edgeFinset_of_consecutive_isolated {U : Type*} [Fintype U]
    [LinearOrder U] {G : SimpleGraph U} {n₀ a L : ℕ} (haL : a + L ≤ n₀)
    (hL : max (Fintype.card U) 2 ≤ L) {H : SimpleGraph (Fin n₀)} [Fintype H.edgeSet]
    (hSat : G.IsOrderedSaturated H)
    (hiso : ∀ v : Fin n₀, a ≤ (v : ℕ) → (v : ℕ) < a + L → H.IsIsolated v)
    {n : ℕ} (hn : n₀ ≤ n) : orderedSat n G ≤ #H.edgeFinset :=
  let ⟨_, _, hSat', hcard'⟩ :=
    exists_isOrderedSaturated_card_edgeFinset_eq_of_consecutive_isolated haL hL hSat hiso hn
  hcard' ▸ orderedSat_le_of_isOrderedSaturated hSat'

/-- Gap pigeonhole bound: if `H : SimpleGraph (Fin n)` has no `L` consecutive isolated vertices
(`1 ≤ L`), then `n ≤ 2 * L * #H.edgeFinset + L - 1`. -/
theorem le_two_mul_card_edgeFinset_of_not_consecutive_isolated {n L : ℕ} (hL : 1 ≤ L)
    {H : SimpleGraph (Fin n)} [Fintype H.edgeSet]
    (hno : ¬ ∃ a : ℕ, a + L ≤ n ∧ ∀ v : Fin n, a ≤ (v : ℕ) → (v : ℕ) < a + L → H.IsIsolated v) :
    n ≤ 2 * L * #H.edgeFinset + L - 1 := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ ¬ H.IsIsolated v
  have hS_le : #S ≤ 2 * #H.edgeFinset := by
    have hdeg : ∀ v ∈ S, 1 ≤ H.degree v := fun v hv ↦ by
      have hni := (Finset.mem_filter.mp hv).2; rw [IsIsolated, not_forall] at hni
      obtain ⟨w, hw⟩ := hni
      exact Finset.card_pos.mpr ⟨w, (H.mem_neighborFinset v w).mpr (not_not.mp hw)⟩
    calc #S = ∑ _ ∈ S, 1 := ((Finset.sum_const_nat fun _ _ ↦ rfl).trans (mul_one #S)).symm
      _ ≤ ∑ v : Fin n, H.degree v := (Finset.sum_le_sum hdeg).trans
            (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
      _ = 2 * #H.edgeFinset := by convert H.sum_degrees_eq_twice_card_edges
  let Sle : Fin n → Finset (Fin n) := fun v ↦ S.filter (· ≤ v)
  have hprefix : ∀ v : Fin n, ¬ (Sle v).Nonempty → (v : ℕ) + 1 < L := fun v hemp ↦ by
    by_contra hge
    refine hno ⟨0, by have := v.isLt; omega, fun u _ _ ↦ by_contra fun hni ↦ hemp ⟨u, ?_⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_univ u, hni⟩, Fin.le_def.mpr (by omega)⟩
  have hgap : ∀ (v : Fin n) (hne : (Sle v).Nonempty),
      (v : ℕ) - ((Sle v).max' hne : ℕ) < L := fun v hne ↦ by
    let s := (Sle v).max' hne
    have hsv : (s : ℕ) ≤ (v : ℕ) := (Finset.mem_filter.mp ((Sle v).max'_mem hne)).2
    by_contra hge
    refine hno ⟨(s : ℕ) + 1, by have := v.isLt; omega, fun u _ _ ↦ by_contra fun hni ↦ ?_⟩
    have : (u : ℕ) ≤ (s : ℕ) := (Sle v).le_max' u (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨mem_univ u, hni⟩, Fin.le_def.mpr (by omega)⟩)
    omega
  let φ : Fin n → Option {s // s ∈ S} × Fin L := fun v ↦
    if hne : (Sle v).Nonempty then
      (some ⟨(Sle v).max' hne, (Finset.mem_filter.mp ((Sle v).max'_mem hne)).1⟩,
        ⟨(v : ℕ) - ((Sle v).max' hne : ℕ), hgap v hne⟩)
    else (none, ⟨(v : ℕ), by have := hprefix v hne; omega⟩)
  have hφ_inj : Injective φ := fun v₁ v₂ heq ↦ by
    dsimp only [φ] at heq; split_ifs at heq with h₁ h₂
    · simp only [Prod.mk.injEq, Option.some.injEq, Subtype.mk.injEq, Fin.mk.injEq] at heq
      have := (Finset.mem_filter.mp ((Sle v₁).max'_mem h₁)).2
      have := (Finset.mem_filter.mp ((Sle v₂).max'_mem h₂)).2
      have : ((Sle v₁).max' h₁ : ℕ) = ((Sle v₂).max' h₂ : ℕ) := congrArg Fin.val heq.1
      exact Fin.ext (by omega)
    · simp at heq
    · simp at heq
    · simp only [Prod.mk.injEq, Fin.mk.injEq, true_and] at heq; exact Fin.ext heq
  let bad : Option {s // s ∈ S} × Fin L := (none, ⟨L - 1, by omega⟩)
  have hsub : Finset.univ.image φ ⊆ Finset.univ.erase bad := fun _ hx ↦ by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_erase.mpr ⟨fun hbad ↦ ?_, mem_univ _⟩
    dsimp only [φ, bad] at hbad; split_ifs at hbad with hne
    · simp at hbad
    · simp only [Prod.mk.injEq, Fin.mk.injEq, true_and] at hbad; have := hprefix v hne; omega
  have hle₁ : n ≤ (#S + 1) * L - 1 := by
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_erase_of_mem (mem_univ bad),
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_option, Fintype.card_coe, Fintype.card_fin] at hc
    exact hc
  have hle₂ : (#S + 1) * L ≤ 2 * L * #H.edgeFinset + L :=
    calc (#S + 1) * L = #S * L + L := by ring
      _ ≤ (2 * #H.edgeFinset) * L + L := Nat.add_le_add_right (Nat.mul_le_mul_right L hS_le) L
      _ = 2 * L * #H.edgeFinset + L := by ring
  omega

/-- If no ordered `G`-saturated graph has `L` consecutive isolated vertices (`G ≠ ⊥`, `1 ≤ L`),
then `n ≤ 2 * L * orderedSat n G + L - 1` for every `n : ℕ`. -/
theorem le_two_mul_orderedSat_of_forall_not_consecutive_isolated {U : Type*} [Preorder U]
    {G : SimpleGraph U} (hG : G ≠ ⊥) {L : ℕ} (hL : 1 ≤ L)
    (hno : ∀ (n₀ a : ℕ) (H : SimpleGraph (Fin n₀)), G.IsOrderedSaturated H → a + L ≤ n₀ →
      ¬ ∀ v : Fin n₀, a ≤ (v : ℕ) → (v : ℕ) < a + L → H.IsIsolated v)
    (n : ℕ) : n ≤ 2 * L * orderedSat n G + L - 1 := by
  obtain ⟨H, _, hSat, hcard⟩ :=
    exists_isOrderedSaturated_card_edgeFinset_eq (orderedSatSet_nonempty_of_ne_bot (n := n) hG)
  exact hcard ▸ le_two_mul_card_edgeFinset_of_not_consecutive_isolated hL
    fun ⟨a, haL, hiso⟩ ↦ hno n a H hSat haL hiso

private lemma isBigO_const_one_nat_iff {f : ℕ → ℕ} :
    (fun n : ℕ ↦ (f n : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ↔
      ∃ C : ℕ, ∀ᶠ n in atTop, f n ≤ C := by
  refine ⟨fun h ↦ ?_, fun ⟨C, hC⟩ ↦ isBigO_iff.mpr ⟨(C : ℝ), hC.mono fun n hn ↦ ?_⟩⟩
  · obtain ⟨c, hc⟩ := isBigO_iff.mp h; refine ⟨Nat.ceil c, hc.mono fun n hn ↦ ?_⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg zero_le_one, mul_one] at hn
    exact_mod_cast hn.trans (Nat.le_ceil c)
  · rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg zero_le_one, mul_one]
    exact_mod_cast hn

/-- For a finite linearly ordered `G ≠ ⊥`, `orderedSat · G = O(1)` iff some ordered `G`-saturated
graph on `Fin n₀` contains `max (Nat.card U) 2` consecutive isolated vertices. -/
theorem isBigO_one_orderedSat_iff_exists_consecutive_isolated {U : Type*} [Finite U] [LinearOrder U]
    {G : SimpleGraph U} (hG : G ≠ ⊥) :
    (fun n : ℕ ↦ (orderedSat n G : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ↔
      ∃ (n₀ a : ℕ) (H : SimpleGraph (Fin n₀)),
        G.IsOrderedSaturated H ∧ a + max (Nat.card U) 2 ≤ n₀ ∧
          ∀ v : Fin n₀, a ≤ (v : ℕ) → (v : ℕ) < a + max (Nat.card U) 2 → H.IsIsolated v := by
  classical
  have : Fintype U := Fintype.ofFinite U
  set L := max (Nat.card U) 2
  have hL_eq : L = max (Fintype.card U) 2 := by simp [L, Nat.card_eq_fintype_card]
  rw [isBigO_const_one_nat_iff]
  refine ⟨fun ⟨C, hC⟩ ↦ ?_, fun ⟨n₀, a, H, hSat, haL, hiso⟩ ↦
    ⟨#H.edgeFinset, eventually_atTop.mpr ⟨n₀, fun _ hn ↦
      orderedSat_le_card_edgeFinset_of_consecutive_isolated haL (by omega) hSat hiso hn⟩⟩⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hC
  let n₀ := max N₀ (2 * L * C + L)
  obtain ⟨H, _, hSat, hcard⟩ :=
    exists_isOrderedSaturated_card_edgeFinset_eq (orderedSatSet_nonempty_of_ne_bot (n := n₀) hG)
  have hm : #H.edgeFinset ≤ C := hcard.symm ▸ hN₀ n₀ (le_max_left _ _)
  by_contra hno
  have hbound := le_two_mul_card_edgeFinset_of_not_consecutive_isolated (L := L) (by omega)
    (H := H) (fun ⟨a, haL, hiso⟩ ↦ hno ⟨n₀, a, H, hSat, haL, hiso⟩)
  have := Nat.mul_le_mul_left (2 * L) hm; have : 2 * L * C + L ≤ n₀ := le_max_right _ _; omega

end IntervalDuplication

/-! ### 3. Bošković–Keszegh linear upper bound and ordered saturation dichotomy -/

section BoskovicKeszeghDichotomy

private lemma ext_of_lt {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    (h : ∀ {u v : Fin n}, u < v → (G₁.Adj u v ↔ G₂.Adj u v)) : G₁ = G₂ := by
  ext u v; rcases lt_trichotomy u v with huv | rfl | hvu
  · exact h huv
  · simp
  · rw [G₁.adj_comm, G₂.adj_comm]; exact h hvu

private def prefixGraph (n x y : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    ((u : ℕ) < (v : ℕ) ∧ ((u : ℕ) < x ∨ ((u : ℕ) = x ∧ (v : ℕ) < y))) ∨
    ((v : ℕ) < (u : ℕ) ∧ ((v : ℕ) < x ∨ ((v : ℕ) = x ∧ (u : ℕ) < y)))
  symm.symm _ _ h := h.symm
  loopless.irrefl _ h := by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

private lemma prefixGraph_adj_of_lt {n x y : ℕ} {u v : Fin n} (huv : u < v) :
    (prefixGraph n x y).Adj u v ↔ (u : ℕ) < x ∨ ((u : ℕ) = x ∧ (v : ℕ) < y) := by
  change (((u : ℕ) < (v : ℕ) ∧ _) ∨ ((v : ℕ) < (u : ℕ) ∧ _)) ↔ _
  have hlt : (u : ℕ) < (v : ℕ) := huv
  exact ⟨fun h ↦ h.elim (fun h ↦ h.2) (fun h ↦ by omega), fun h ↦ .inl ⟨hlt, h⟩⟩

private lemma prefixGraph_zero_zero (n : ℕ) : prefixGraph n 0 0 = ⊥ :=
  ext_of_lt fun huv ↦ by rw [prefixGraph_adj_of_lt huv, bot_adj]; simp

private lemma prefixGraph_eq_of_le_succ (n x : ℕ) {y : ℕ} (hy : y ≤ x + 1) :
    prefixGraph n x y = prefixGraph n x 0 :=
  ext_of_lt fun {u v} huv ↦ by
    rw [prefixGraph_adj_of_lt huv, prefixGraph_adj_of_lt huv]
    have : (u : ℕ) < (v : ℕ) := huv; constructor <;> rintro (h | ⟨h₁, h₂⟩) <;> omega

private lemma prefixGraph_last_eq_succ (n x : ℕ) : prefixGraph n x n = prefixGraph n (x + 1) 0 :=
  ext_of_lt fun {_ v} huv ↦ by
    rw [prefixGraph_adj_of_lt huv, prefixGraph_adj_of_lt huv]
    have := v.isLt; constructor <;> rintro (h | ⟨h₁, h₂⟩) <;> omega

private lemma prefixGraph_succ_eq_sup_edge {n x y : ℕ} (hxy : x < y) (hy : y < n) :
    prefixGraph n x (y + 1) = prefixGraph n x y ⊔ edge ⟨x, by omega⟩ ⟨y, hy⟩ :=
  ext_of_lt fun {a b} hab ↦ by
    rw [prefixGraph_adj_of_lt hab, sup_adj, prefixGraph_adj_of_lt hab, edge_adj]
    have : (a : ℕ) < (b : ℕ) := hab; simp only [Fin.ext_iff, ne_eq]
    refine ⟨?_, fun h ↦ by rcases h with (h | ⟨h₁, h₂⟩) | ⟨⟨h₁, h₂⟩ | ⟨h₁, h₂⟩, -⟩ <;> omega⟩
    rintro (h | ⟨h₁, h₂⟩)
    · exact .inl (.inl h)
    · exact (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h₂)).elim (.inl ∘ .inr ∘ And.intro h₁)
        fun heq ↦ .inr ⟨.inl ⟨h₁, heq⟩, by omega⟩

private lemma exists_prefixGraph_threshold {k n : ℕ} {G : SimpleGraph (Fin k)} (hG : G ≠ ⊥)
    (hn : 2 * k ≤ n) :
    ∃ (x y : ℕ) (hx : x < n) (hy : y < n),
      x < k ∧ x < y ∧ G.OrderedFree (prefixGraph n x y) ∧
        G ⊑ₒ prefixGraph n x y ⊔ edge ⟨x, hx⟩ ⟨y, hy⟩ := by
  classical
  have hk_le_n : k ≤ n := by omega
  have htop : G ⊑ₒ prefixGraph n k 0 := isOrderedContained_iff.mpr
    ⟨OrderedCopy.ofStrictMono (Fin.castLE hk_le_n) (Fin.strictMono_castLE hk_le_n) fun {u v} huv ↦
      (lt_or_gt_of_ne (G.ne_of_adj huv)).elim
        (fun hlt ↦ (prefixGraph_adj_of_lt ((Fin.strictMono_castLE hk_le_n) hlt)).mpr (.inl u.isLt))
        fun hgt ↦ ((prefixGraph_adj_of_lt ((Fin.strictMono_castLE hk_le_n) hgt)).mpr
          (.inl v.isLt)).symm⟩
  have hex₁ : ∃ m : ℕ, G ⊑ₒ prefixGraph n m 0 := ⟨k, htop⟩
  have hm₀_spec : G ⊑ₒ prefixGraph n (Nat.find hex₁) 0 := Nat.find_spec hex₁
  have hm₀_le : Nat.find hex₁ ≤ k := Nat.find_min' hex₁ htop
  have hm₀_pos : 1 ≤ Nat.find hex₁ := by
    by_contra h; rw [show Nat.find hex₁ = 0 by omega, prefixGraph_zero_zero] at hm₀_spec
    exact orderedFree_iff.mp (orderedFree_bot hG) hm₀_spec
  obtain ⟨x, hx_eq⟩ : ∃ x : ℕ, x + 1 = Nat.find hex₁ := ⟨Nat.find hex₁ - 1, by omega⟩
  have hx_not : ¬ (G ⊑ₒ prefixGraph n x 0) := Nat.find_min hex₁ (by omega)
  have hex₂ : ∃ z : ℕ, G ⊑ₒ prefixGraph n x z :=
    ⟨n, by rw [prefixGraph_last_eq_succ, hx_eq]; exact hm₀_spec⟩
  have hy₀_spec : G ⊑ₒ prefixGraph n x (Nat.find hex₂) := Nat.find_spec hex₂
  have hy₀_le : Nat.find hex₂ ≤ n :=
    Nat.find_min' hex₂ (by rw [prefixGraph_last_eq_succ, hx_eq]; exact hm₀_spec)
  have hy₀_gt : x + 1 < Nat.find hex₂ := by
    by_contra h; rw [prefixGraph_eq_of_le_succ n x (not_lt.mp h)] at hy₀_spec; exact hx_not hy₀_spec
  obtain ⟨y, hy_eq⟩ : ∃ y : ℕ, y + 1 = Nat.find hex₂ := ⟨Nat.find hex₂ - 1, by omega⟩
  have hxy : x < y := by omega
  have hy_lt_n : y < n := by omega
  refine ⟨x, y, by omega, hy_lt_n, by omega, hxy,
    orderedFree_iff.mpr (Nat.find_min hex₂ (by omega)), ?_⟩
  rw [← prefixGraph_succ_eq_sup_edge hxy hy_lt_n, hy_eq]; exact hy₀_spec

private lemma strictMono_fin_of_lt_succ {k : ℕ} {α : Type*} [Preorder α] {g : Fin k → α}
    (hstep : ∀ (i : ℕ) (hi : i + 1 < k), g ⟨i, by omega⟩ < g ⟨i + 1, hi⟩) : StrictMono g := by
  intro u v huv; have : (u : ℕ) < (v : ℕ) := huv
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (v : ℕ) = (u : ℕ) + (d + 1) := ⟨(v : ℕ) - (u : ℕ) - 1, by omega⟩
  suffices ∀ d : ℕ, ∀ hlt' : (u : ℕ) + (d + 1) < k, g u < g ⟨(u : ℕ) + (d + 1), hlt'⟩ by
    rw [show v = ⟨(u : ℕ) + (d + 1), by omega⟩ from Fin.ext hd]; exact this d (by omega)
  intro d; induction d with
  | zero => exact fun hlt' ↦ hstep (u : ℕ) hlt'
  | succ d ih => exact fun hlt' ↦ (ih (by omega)).trans (hstep ((u : ℕ) + (d + 1)) hlt')

private lemma card_le_of_injOn_lt {α : Type*} {S : Finset α} {m : ℕ} (f : α → ℕ)
    (hinj : Set.InjOn f S) (hlt : ∀ x ∈ S, f x < m) : #S ≤ m := by
  classical
  rw [← Finset.card_image_of_injOn hinj]
  refine (Finset.card_le_card fun y hy ↦ ?_).trans_eq (Finset.card_range m)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact Finset.mem_range.mpr (hlt x hx)

private lemma orderedSat_fin_le_three_mul {k n : ℕ} {G : SimpleGraph (Fin k)} (hG : G ≠ ⊥)
    (hn : 2 * k ≤ n) : orderedSat n G ≤ 3 * k * n := by
  classical
  obtain ⟨x, y, hx_lt_n, hy_lt_n, hx_lt_k, hxy, hfree₀, hcopy⟩ :=
    exists_prefixGraph_threshold hG hn
  set H₀ := prefixGraph n x y
  obtain ⟨f, a, b, -, hfa, hfb⟩ :=
    orderedCreatesNewCopy_iff_exists_adj_eq.mp ((hfree₀.orderedCreatesNewCopy_iff).mpr hcopy)
  have hfa_val : (f a : ℕ) = x := congrArg Fin.val hfa
  have hfb_val : (f b : ℕ) = y := congrArg Fin.val hfb
  have hab_lt : a < b := f.strictMono.lt_iff_lt.mp (Fin.lt_def.mpr (by omega))
  have hedge_structure : ∀ {u v : Fin k}, u < v → G.Adj u v → u < a ∨ (u = a ∧ v ≤ b) := by
    intro u v huv hadj
    have hf_adj : (prefixGraph n x (y + 1)).Adj (f u) (f v) := by
      rw [prefixGraph_succ_eq_sup_edge hxy hy_lt_n]; exact f.map_adj hadj
    rcases (prefixGraph_adj_of_lt (f.strictMono huv)).mp hf_adj with hlt | ⟨heq, hlt⟩
    · exact .inl (f.strictMono.lt_iff_lt.mp (Fin.lt_def.mpr (by omega)))
    · refine .inr ⟨f.injective (Fin.ext (by omega)), by_contra fun hgt ↦ ?_⟩
      push Not at hgt; have : (f b : ℕ) < (f v : ℕ) := f.strictMono hgt; omega
  obtain ⟨H, hle, hSat⟩ := exists_isOrderedSaturated_ge hfree₀
  obtain ⟨r, hr_pos, hr_eq⟩ : ∃ r : ℕ, 1 ≤ r ∧ (a : ℕ) + r = (b : ℕ) :=
    ⟨(b : ℕ) - (a : ℕ), by have : (a : ℕ) < (b : ℕ) := hab_lt; omega,
      by have : (a : ℕ) < (b : ℕ) := hab_lt; omega⟩
  have hmid_bound : ∀ i' : Fin n, x ≤ (i' : ℕ) → (i' : ℕ) ≤ n - k →
      #((H.rightNeighborFinset i').filter fun w : Fin n ↦ (w : ℕ) ≤ n - k) < r := by
    intro i' hxi' hi'nk; by_contra hge; push Not at hge
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hge
    let c : Fin r ↪o Fin n := S.orderEmbOfFin hS_card
    have hc_mem : ∀ j : Fin r, H.Adj i' (c j) ∧ i' < c j ∧ (c j : ℕ) ≤ n - k := fun j ↦ by
      have hm := Finset.mem_filter.mp (hS_sub (S.orderEmbOfFin_mem hS_card j))
      exact ⟨(H.mem_rightNeighborFinset.mp hm.1).1, (H.mem_rightNeighborFinset.mp hm.1).2, hm.2⟩
    let last_idx : Fin r := ⟨r - 1, by omega⟩
    have hclast_le : (c last_idx : ℕ) ≤ n - k := (hc_mem last_idx).2.2
    let g : Fin k → Fin n := fun u ↦
      if h1 : u < a then f u
      else if h2 : u = a then i'
      else if h3 : u ≤ b then c ⟨(u : ℕ) - (a : ℕ) - 1, by
        have := not_lt.mp h1; have := Fin.val_injective.ne h2; have : (u : ℕ) ≤ b := h3; omega⟩
      else ⟨(c last_idx : ℕ) + ((u : ℕ) - (b : ℕ)), by have := u.isLt; omega⟩
    have hg_lt : ∀ {u : Fin k}, u < a → g u = f u := fun h ↦ by simp only [g, h, ↓reduceDIte]
    have hg_eq : g a = i' := by simp only [g, lt_irrefl, ↓reduceDIte]
    have hg_mid : ∀ {u : Fin k} (h1 : a < u) (h2 : u ≤ b),
        g u = c ⟨(u : ℕ) - (a : ℕ) - 1, by
          have : (a : ℕ) < u := h1; have : (u : ℕ) ≤ b := h2; omega⟩ := fun h1 h2 ↦ by
      simp only [g, not_lt.mpr h1.le, ne_of_gt h1, h2, ↓reduceDIte]
    have hg_gt : ∀ {u : Fin k}, b < u → (g u : ℕ) = (c last_idx : ℕ) + ((u : ℕ) - (b : ℕ)) :=
      fun {u} h ↦ by
        have ha : a < u := hab_lt.trans h
        simp only [g, not_lt.mpr ha.le, ne_of_gt ha, not_le.mpr h, ↓reduceDIte]
    have hg_mono : StrictMono g := strictMono_fin_of_lt_succ fun idx hidx ↦ by
      let u₁ : Fin k := ⟨idx, by omega⟩; let u₂ : Fin k := ⟨idx + 1, hidx⟩
      change g u₁ < g u₂
      rcases lt_trichotomy u₁ a with h1lt | h1eq | h1gt
      · have h1lt' : idx < (a : ℕ) := h1lt
        by_cases h2lt : u₂ < a
        · rw [hg_lt h1lt, hg_lt h2lt]
          exact f.strictMono (Fin.lt_def.mpr (by dsimp [u₁, u₂]; omega))
        · have h2eq : u₂ = a := Fin.ext (by
            have : (a : ℕ) ≤ idx + 1 := not_lt.mp h2lt; dsimp [u₂]; omega)
          rw [hg_lt h1lt, h2eq, hg_eq]
          have : (f u₁ : ℕ) < (f a : ℕ) := f.strictMono h1lt; exact Fin.lt_def.mpr (by omega)
      · have h1val : idx = (a : ℕ) := congrArg Fin.val h1eq
        have h2gt : a < u₂ := Fin.lt_def.mpr (by dsimp [u₂]; omega)
        rw [h1eq, hg_eq, hg_mid h2gt (Fin.le_def.mpr (by dsimp [u₂]; omega))]
        convert (hc_mem ⟨0, by omega⟩).2.1 using 2; exact Fin.ext (by dsimp [u₂]; omega)
      · have h1gt' : (a : ℕ) < idx := h1gt
        have h2gt : a < u₂ := Fin.lt_def.mpr (by dsimp [u₂]; omega)
        rcases lt_trichotomy u₁ b with h1blt | h1beq | h1bgt
        · have h1blt' : idx < (b : ℕ) := h1blt
          rw [hg_mid h1gt h1blt.le, hg_mid h2gt (Fin.le_def.mpr (by dsimp [u₂]; omega))]
          exact c.strictMono (Fin.lt_def.mpr (by dsimp [u₁, u₂]; omega))
        · have h1bval : idx = (b : ℕ) := congrArg Fin.val h1beq
          have hgu₁ : g u₁ = c last_idx := by
            rw [hg_mid h1gt h1beq.le]; congr 1; exact Fin.ext (by dsimp [u₁, last_idx]; omega)
          have hgu₂ : (g u₂ : ℕ) = (c last_idx : ℕ) + ((idx + 1) - (b : ℕ)) :=
            hg_gt (u := u₂) (Fin.lt_def.mpr (by dsimp [u₂]; omega))
          rw [hgu₁]; exact Fin.lt_def.mpr (by omega)
        · have h1bgt' : (b : ℕ) < idx := h1bgt
          have hgu₁ : (g u₁ : ℕ) = (c last_idx : ℕ) + (idx - (b : ℕ)) := hg_gt h1bgt
          have hgu₂ : (g u₂ : ℕ) = (c last_idx : ℕ) + ((idx + 1) - (b : ℕ)) :=
            hg_gt (u := u₂) (Fin.lt_def.mpr (by dsimp [u₂]; omega))
          exact Fin.lt_def.mpr (by omega)
    have hg_adj : ∀ {u v : Fin k}, G.Adj u v → H.Adj (g u) (g v) := by
      suffices ∀ {u v : Fin k}, u < v → G.Adj u v → H.Adj (g u) (g v) from fun {u v} huv ↦
        (lt_or_gt_of_ne (G.ne_of_adj huv)).elim (fun h ↦ this h huv)
          (fun h ↦ (this h huv.symm).symm)
      intro u v huv hadj
      rcases hedge_structure huv hadj with hua | ⟨rfl, hvb⟩
      · have hfu_lt : (f u : ℕ) < (f a : ℕ) := f.strictMono hua
        exact hle ((prefixGraph_adj_of_lt (hg_mono huv)).mpr (.inl (by rw [hg_lt hua]; omega)))
      · rw [hg_eq, hg_mid huv hvb]; exact (hc_mem _).1
    exact orderedFree_iff.mp hSat.1
      (isOrderedContained_iff.mpr ⟨OrderedCopy.ofStrictMono g hg_mono hg_adj⟩)
  let tail : Finset (Fin n) := Finset.univ.filter fun w : Fin n ↦ n - k < (w : ℕ)
  have htail_card : #tail ≤ k := card_le_of_injOn_lt (fun w : Fin n ↦ (w : ℕ) - (n - k + 1))
    (fun w₁ hw₁ w₂ hw₂ heq ↦ by
      have := (Finset.mem_filter.mp hw₁).2; have := (Finset.mem_filter.mp hw₂).2
      dsimp at heq; exact Fin.ext (by omega))
    (fun w hw ↦ by have := (Finset.mem_filter.mp hw).2; have := w.isLt; omega)
  have hright_ge_x : ∀ i' : Fin n, ¬ (i' : ℕ) < x → H.rightDegree i' ≤ 2 * k := fun i' hxi' ↦ by
    have := b.isLt; rw [rightDegree_def,
      ← Finset.card_filter_add_card_filter_not (fun w : Fin n ↦ (w : ℕ) ≤ n - k)]
    have h₂ : #((H.rightNeighborFinset i').filter fun w : Fin n ↦ ¬ (w : ℕ) ≤ n - k) ≤ k :=
      (Finset.card_le_card fun w hw ↦ Finset.mem_filter.mpr
        ⟨mem_univ w, by have := (Finset.mem_filter.mp hw).2; omega⟩).trans htail_card
    have h₁ : #((H.rightNeighborFinset i').filter fun w : Fin n ↦ (w : ℕ) ≤ n - k) ≤ k := by
      by_cases hi'nk : (i' : ℕ) ≤ n - k
      · have := hmid_bound i' (by omega) hi'nk; omega
      · rw [Finset.filter_eq_empty_iff.mpr fun w hw _ ↦ ?_, Finset.card_empty]
        · exact Nat.zero_le k
        · have : (i' : ℕ) < (w : ℕ) := (H.mem_rightNeighborFinset.mp hw).2; omega
    omega
  let pref : Finset (Fin n) := Finset.univ.filter fun i' : Fin n ↦ (i' : ℕ) < x
  have hpref_card : #pref ≤ k := card_le_of_injOn_lt (fun i' : Fin n ↦ (i' : ℕ))
    (fun _ _ _ _ h ↦ Fin.ext h) (fun i' hi' ↦ by have := (Finset.mem_filter.mp hi').2; omega)
  have hsum_pref : ∑ i' ∈ pref, H.rightDegree i' ≤ k * n :=
    (Finset.sum_le_sum fun _ _ ↦ by
      rw [rightDegree_def]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)).trans
      ((Finset.sum_const_nat fun _ _ ↦ rfl).trans_le (Nat.mul_le_mul_right n hpref_card))
  have hsum_rest : ∑ i' ∈ Finset.univ.filter (fun i' : Fin n ↦ ¬ (i' : ℕ) < x),
      H.rightDegree i' ≤ 2 * k * n :=
    ((Finset.sum_le_sum fun i' hi' ↦ hright_ge_x i' (Finset.mem_filter.mp hi').2).trans
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring)
  refine (orderedSat_le_of_isOrderedSaturated hSat).trans ?_
  rw [← H.sum_rightDegree_eq_card_edgeFinset,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i' : Fin n ↦ (i' : ℕ) < x)]
  exact (Nat.add_le_add hsum_pref hsum_rest).trans_eq (by ring)

/-- **Bošković–Keszegh linear upper bound**: for any ordered simple graph `G ≠ ⊥` on a finite
linear order `U` and all `n ≥ 2 * Fintype.card U`, `orderedSat n G ≤ 3 * Fintype.card U * n`. -/
theorem orderedSat_le_three_mul_card_mul {U : Type*} [Fintype U] [LinearOrder U]
    {G : SimpleGraph U} (hG : G ≠ ⊥) {n : ℕ} (hn : 2 * Fintype.card U ≤ n) :
    orderedSat n G ≤ 3 * Fintype.card U * n := by
  let e : U ≃o Fin (Fintype.card U) := (Fintype.orderIsoFinOfCardEq U rfl).symm
  have hG' : G.map e.toEquiv ≠ ⊥ := fun hbot ↦ hG (by
    ext u v; simp only [bot_adj, iff_false]; intro huv
    have : (G.map e.toEquiv).Adj (e u) (e v) :=
      (map_adj_apply (f := e.toEquiv.toEmbedding)).mpr huv
    rw [hbot] at this; exact this)
  rw [← orderedSat_map_orderIso n G e]
  exact orderedSat_fin_le_three_mul hG' hn

/-- For every ordered simple graph `G` on a finite linear order `U`, `orderedSat · G = O(n)`. -/
theorem isBigO_id_orderedSat {U : Type*} [Finite U] [LinearOrder U] (G : SimpleGraph U) :
    (fun n : ℕ ↦ (orderedSat n G : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  classical
  have : Fintype U := Fintype.ofFinite U
  by_cases hG : G = ⊥
  · refine isBigO_iff.mpr ⟨0, eventually_atTop.mpr ⟨Fintype.card U, fun n hn ↦ ?_⟩⟩
    simp [orderedSat_eq_zero_of_eq_bot hG hn]
  · refine isBigO_iff.mpr ⟨(3 * Fintype.card U : ℕ), eventually_atTop.mpr
      ⟨2 * Fintype.card U, fun n hn ↦ ?_⟩⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast orderedSat_le_three_mul_card_mul hG hn

/-- **Bošković–Keszegh ordered saturation dichotomy**: for every ordered simple graph `G` on a
finite linear order `U`, `orderedSat · G` is asymptotically either `O(1)` or `Θ(n)`. -/
theorem boskovic_keszegh_ordered_dichotomy {U : Type*} [Finite U] [LinearOrder U]
    (G : SimpleGraph U) :
    ((fun n : ℕ ↦ (orderedSat n G : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) ∨
      ((fun n : ℕ ↦ (orderedSat n G : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ))) := by
  classical
  have : Fintype U := Fintype.ofFinite U
  by_cases hG : G = ⊥
  · exact .inl (isBigO_const_one_nat_iff.mpr ⟨0, eventually_atTop.mpr ⟨Fintype.card U,
      fun n hn ↦ by simp [orderedSat_eq_zero_of_eq_bot hG hn]⟩⟩)
  · set L := max (Nat.card U) 2
    by_cases hex : ∃ (n₀ a : ℕ) (H : SimpleGraph (Fin n₀)),
        G.IsOrderedSaturated H ∧ a + L ≤ n₀ ∧
          ∀ v : Fin n₀, a ≤ (v : ℕ) → (v : ℕ) < a + L → H.IsIsolated v
    · exact .inl ((isBigO_one_orderedSat_iff_exists_consecutive_isolated hG).mpr hex)
    · right
      refine ⟨isBigO_id_orderedSat G, isBigO_iff.mpr ⟨(4 * L : ℕ), eventually_atTop.mpr
        ⟨2 * L, fun n hn ↦ ?_⟩⟩⟩
      have hbound := le_two_mul_orderedSat_of_forall_not_consecutive_isolated hG (L := L)
        (by omega) (fun n₀ a H hSat haL hiso ↦ hex ⟨n₀, a, H, hSat, haL, hiso⟩) n
      have hbound' : n ≤ 2 * L * orderedSat n G + L := by omega
      have hle : n ≤ (4 * L) * orderedSat n G := Nat.le_of_add_le_add_right <|
        calc n + 2 * L ≤ n + n := Nat.add_le_add_left hn n
          _ ≤ (2 * L * orderedSat n G + L) + (2 * L * orderedSat n G + L) :=
            Nat.add_le_add hbound' hbound'
          _ = (4 * L) * orderedSat n G + 2 * L := by ring
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast hle

/-- Non-empty-domain formulation of the Bošković–Keszegh ordered saturation dichotomy (`G ≠ ⊥`). -/
theorem boskovic_keszegh_ordered_dichotomy_of_ne_bot {U : Type*} [Finite U] [LinearOrder U]
    {G : SimpleGraph U} (hG : G ≠ ⊥) :
    (∀ n : ℕ, (orderedSatSet n G).Nonempty) ∧
      (((fun n : ℕ ↦ (orderedSat n G : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) ∨
        ((fun n : ℕ ↦ (orderedSat n G : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ)))) :=
  ⟨fun _ ↦ orderedSatSet_nonempty_of_ne_bot hG, boskovic_keszegh_ordered_dichotomy G⟩

end BoskovicKeszeghDichotomy

/-! ### 4. Ordered saturation benchmarks and order sensitivity -/

section Benchmarks

private lemma pathGraph_two_ne_bot : pathGraph 2 ≠ ⊥ := fun h ↦ by
  have hadj : (pathGraph 2).Adj 0 1 := pathGraph_adj_succ 0 (by omega)
  rw [h] at hadj; exact hadj

/-- The edgeless graph `⊥` on `Fin n` is ordered `(pathGraph 2)`-saturated for every `n : ℕ`. -/
theorem isOrderedSaturated_pathGraph_two_bot (n : ℕ) :
    (pathGraph 2).IsOrderedSaturated (⊥ : SimpleGraph (Fin n)) := by
  refine ⟨orderedFree_bot pathGraph_two_ne_bot, fun u v hne _ ↦ ?_⟩
  have hcopy_lt : ∀ {a b : Fin n}, a < b → pathGraph 2 ⊑ₒ (⊥ : SimpleGraph (Fin n)) ⊔ edge a b :=
    fun {a b} hab ↦ isOrderedContained_pathGraph_iff.mpr ⟨fun i ↦ if (i : ℕ) = 0 then a else b,
      fun i j hij ↦ by
        have := i.isLt; have := j.isLt
        simp [show (i : ℕ) = 0 by omega, show (j : ℕ) = 1 by omega, hab],
      fun i hi ↦ by have hi0 : i = 0 := by omega
                    subst hi0; simp [edge_adj, ne_of_lt hab]⟩
  exact (lt_or_gt_of_ne hne).elim hcopy_lt fun hvu ↦ edge_comm u v ▸ hcopy_lt hvu

/-- For the 2-vertex monotone edge `pathGraph 2`, `orderedSat n (pathGraph 2) = 0` for all `n`. -/
@[simp] theorem orderedSat_pathGraph_two (n : ℕ) : orderedSat n (pathGraph 2) = 0 := by
  classical
  exact Nat.eq_zero_of_le_zero ((orderedSat_le_of_isOrderedSaturated
    (isOrderedSaturated_pathGraph_two_bot n)).trans (by simp))

/-- For the 2-vertex monotone edge `pathGraph 2`, `orderedSsat n (pathGraph 2) = 0` for all `n`. -/
@[simp] theorem orderedSsat_pathGraph_two (n : ℕ) : orderedSsat n (pathGraph 2) = 0 :=
  Nat.eq_zero_of_le_zero ((orderedSsat_le_orderedSat_of_ne_bot pathGraph_two_ne_bot).trans_eq
    (orderedSat_pathGraph_two n))

/-- The 3-vertex ordered arch graph on `Fin 3` with sole edge `{0, 2}` and isolated vertex `1`. -/
def orderedArchGraph : SimpleGraph (Fin 3) := edge 0 2

theorem orderedArchGraph_def : orderedArchGraph = edge 0 2 := rfl

@[simp, grind =] theorem orderedArchGraph_adj {u v : Fin 3} :
    orderedArchGraph.Adj u v ↔ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := by
  rw [orderedArchGraph_def, edge_adj]; refine ⟨fun h ↦ h.1, ?_⟩
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [exact ⟨.inl ⟨rfl, rfl⟩, by omega⟩;
    exact ⟨.inr ⟨rfl, rfl⟩, by omega⟩]

/-- `orderedArchGraph` has an edge `{0, 2}` and is therefore nonempty. -/
theorem orderedArchGraph_ne_bot : orderedArchGraph ≠ ⊥ := fun h ↦ by
  have hadj : orderedArchGraph.Adj 0 2 := orderedArchGraph_adj.mpr (.inl ⟨rfl, rfl⟩)
  rw [h] at hadj; exact hadj

/-- A graph `H` on `Fin n` is ordered `orderedArchGraph`-free iff `H ≤ pathGraph n`. -/
theorem orderedArchGraph_orderedFree_iff_le_pathGraph {n : ℕ} {H : SimpleGraph (Fin n)} :
    orderedArchGraph.OrderedFree H ↔ H ≤ pathGraph n := by
  refine ⟨fun hfree u v huv ↦ ?_, fun hle ↦ orderedFree_iff.mpr fun hcopy ↦ ?_⟩
  · suffices ∀ {a b : Fin n}, a < b → H.Adj a b → (b : ℕ) = (a : ℕ) + 1 from
      pathGraph_adj.mpr ((lt_or_gt_of_ne (H.ne_of_adj huv)).elim
        (fun hlt ↦ .inl (this hlt huv).symm) (fun hgt ↦ .inr (this hgt huv.symm).symm))
    intro a b hab hadj; by_contra hne
    have hab' : (a : ℕ) + 1 < (b : ℕ) := by have : (a : ℕ) < (b : ℕ) := hab; omega
    let m : Fin n := ⟨(a : ℕ) + 1, by have := b.isLt; omega⟩
    let f : Fin 3 → Fin n := fun i ↦ if (i : ℕ) = 0 then a else if (i : ℕ) = 1 then m else b
    have hf_mono : StrictMono f := strictMono_fin_of_lt_succ fun i hi ↦ by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · simpa [f] using Fin.lt_def.mpr (show (a : ℕ) < (m : ℕ) by dsimp [m]; omega)
      · simpa [f] using Fin.lt_def.mpr hab'
    refine orderedFree_iff.mp hfree (isOrderedContained_iff.mpr
      ⟨OrderedCopy.ofStrictMono f hf_mono fun hxy ↦ ?_⟩)
    rcases orderedArchGraph_adj.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [f] using hadj
    · simpa [f] using hadj.symm
  · obtain ⟨f⟩ := isOrderedContained_iff.mp hcopy
    have hadj : (pathGraph n).Adj (f 0) (f 2) :=
      hle (f.map_adj (orderedArchGraph_adj.mpr (.inl ⟨rfl, rfl⟩)))
    have : (f 0 : ℕ) < (f 1 : ℕ) := f.strictMono (by decide : (0 : Fin 3) < 1)
    have : (f 1 : ℕ) < (f 2 : ℕ) := f.strictMono (by decide : (1 : Fin 3) < 2)
    rw [pathGraph_adj] at hadj; omega

/-- `H` on `Fin n` is ordered `orderedArchGraph`-saturated iff `H = pathGraph n`. -/
theorem isOrderedSaturated_orderedArchGraph_iff {n : ℕ} {H : SimpleGraph (Fin n)} :
    orderedArchGraph.IsOrderedSaturated H ↔ H = pathGraph n := by
  rw [isOrderedSaturated_iff, orderedArchGraph_orderedFree_iff_le_pathGraph]
  refine ⟨fun ⟨hle, hsat⟩ ↦ le_antisymm hle fun u v huv ↦ by_contra fun hnadj ↦ ?_, ?_⟩
  · have hsup_le : H ⊔ edge u v ≤ pathGraph n :=
      sup_le hle (((pathGraph n).edge_le_iff).mpr (.inr huv))
    exact orderedFree_iff.mp (orderedArchGraph_orderedFree_iff_le_pathGraph.mpr hsup_le)
      (hsat ((pathGraph n).ne_of_adj huv) hnadj)
  · rintro rfl; refine ⟨le_rfl, fun u v hne hnadj ↦ by_contra fun hnot ↦ ?_⟩
    exact not_lt_of_ge (orderedArchGraph_orderedFree_iff_le_pathGraph.mp (orderedFree_iff.mpr hnot))
      ((pathGraph n).lt_sup_edge u v hne hnadj)

/-- Every monotone path `pathGraph n` is ordered `orderedArchGraph`-saturated. -/
theorem isOrderedSaturated_orderedArchGraph_pathGraph (n : ℕ) :
    orderedArchGraph.IsOrderedSaturated (pathGraph n) :=
  isOrderedSaturated_orderedArchGraph_iff.mpr rfl

/-- For `n ≥ 1`, `orderedSat n orderedArchGraph = n - 1` (uniquely realized by `pathGraph n`). -/
theorem orderedSat_orderedArchGraph {n : ℕ} (hn : 1 ≤ n) :
    orderedSat n orderedArchGraph = n - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  obtain ⟨H, _, hSat, hcard⟩ := exists_isOrderedSaturated_card_edgeFinset_eq
    (orderedSatSet_nonempty_of_ne_bot (n := m + 1) orderedArchGraph_ne_bot)
  have hEq : H = pathGraph (m + 1) := isOrderedSaturated_orderedArchGraph_iff.mp hSat
  subst hEq; rw [← hcard]; convert card_edgeFinset_pathGraph (m + 1)

/-- The ordered saturation number of `orderedArchGraph` grows linearly: `Θ(n)`. -/
theorem isTheta_id_orderedSat_orderedArchGraph :
    (fun n : ℕ ↦ (orderedSat n orderedArchGraph : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  refine ⟨isBigO_id_orderedSat orderedArchGraph,
    isBigO_iff.mpr ⟨2, eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _),
    orderedSat_orderedArchGraph (by omega)]
  exact_mod_cast (show n ≤ 2 * (n - 1) by omega)

/-- The underlying unordered graph of `orderedArchGraph` is isomorphic to `K₂ + K₁`. -/
def orderedArchGraphIsoTopSumBot :
    orderedArchGraph ≃g (⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph Unit) where
  toFun i := if i = 0 then .inl 0 else if i = 1 then .inr () else .inl 1
  invFun := fun | .inl i => if i = 0 then 0 else 2 | .inr () => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with i | ⟨⟩ <;> (try fin_cases i) <;> rfl
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> simp

/-- Unordered contrast: the edgeless graph `⊥` avoids unordered copies of `orderedArchGraph`. -/
theorem orderedArchGraph_free_bot (n : ℕ) : orderedArchGraph.Free (⊥ : SimpleGraph (Fin n)) :=
  free_bot orderedArchGraph_ne_bot

/-- Unordered contrast: for `n ≥ 3`, adjoining any edge `{u, v}` (`u ≠ v`) to `⊥` on `Fin n`
creates an unordered copy of `orderedArchGraph`. -/
theorem orderedArchGraph_isContained_bot_sup_edge_of_three_le {n : ℕ} (hn : 3 ≤ n)
    {u v : Fin n} (hne : u ≠ v) :
    orderedArchGraph ⊑ (⊥ : SimpleGraph (Fin n)) ⊔ edge u v := by
  have hlt : #({u, v} : Finset (Fin n)) < #(Finset.univ : Finset (Fin n)) :=
    Finset.card_le_two.trans_lt (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  obtain ⟨w, -, hwnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwnot
  let f : Fin 3 → Fin n := fun i ↦ if i = 0 then u else if i = 1 then w else v
  refine ⟨⟨⟨f, fun hxy ↦ ?_⟩, fun x y hxy ↦ ?_⟩⟩
  · rcases orderedArchGraph_adj.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sup_adj ..).mpr (.inr ((edge_adj ..).mpr ⟨.inl ⟨rfl, rfl⟩, hne⟩))
    · exact (sup_adj ..).mpr (.inr ((edge_adj ..).mpr ⟨.inr ⟨rfl, rfl⟩, hne.symm⟩))
  · fin_cases x <;> fin_cases y <;> simp_all [f, hne.symm]

end Benchmarks

end SimpleGraph
