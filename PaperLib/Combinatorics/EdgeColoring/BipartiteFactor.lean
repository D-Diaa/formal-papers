module

public import PaperLib.Combinatorics.EdgeColoring.Factorization
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import PaperLib.Combinatorics.EdgeColoring.KernelListColoring

/-!
# Bipartite 1-Factorizations

This module proves Kőnig's $1$-factorization theorem for finite regular bipartite simple graphs,
deduces the $1$-factorization of balanced complete bipartite graphs $K_{V, W}$, and characterizes
$1$-factorability for finite bipartite graphs and complete bipartite graphs.

## Main declarations

- `SimpleGraph.IsRegularOfDegree.exists_isKFactorization_of_colorable_lineGraph`: any locally
  finite $k$-regular simple graph whose line graph is $k$-colorable admits a $1$-factorization
  with $k$ factors.
- `SimpleGraph.IsBipartite.exists_isKFactorization_of_isRegularOfDegree`,
  `SimpleGraph.IsBipartite.isKFactorable_one_of_isRegularOfDegree`,
  `SimpleGraph.IsBipartite.isOneFactorable_of_isRegularOfDegree`: Kőnig's $1$-factorization
  theorem for finite $k$-regular bipartite simple graphs.
- `SimpleGraph.IsBipartite.isKFactorable_one_iff_isRegularOfDegree`,
  `SimpleGraph.IsBipartite.isOneFactorable_iff_exists_isRegularOfDegree`: exact characterization
  of $(1, k)$-factorability and $1$-factorability for finite bipartite simple graphs by regularity.
- `SimpleGraph.exists_isKFactorization_completeBipartite`,
  `SimpleGraph.isKFactorable_completeBipartite`,
  `SimpleGraph.isOneFactorable_completeBipartite`,
  `SimpleGraph.exists_isKFactorization_completeBipartite_self`,
  `SimpleGraph.isKFactorable_completeBipartite_self`,
  `SimpleGraph.isOneFactorable_completeBipartite_self`,
  `SimpleGraph.isOneFactorable_completeBipartite_iff`,
  `SimpleGraph.isOneFactorable_completeBipartite_iff_eq_or_isEmpty`: $1$-factorization of
  balanced complete bipartite graphs $K_{V, W}$ and exact characterization of $1$-factorability of
  $K_{V, W}$.
-/

public section

namespace SimpleGraph

section KonigFactorization

variable {V : Type*}

/-- Any locally finite `k`-regular simple graph `G` whose line graph `G.lineGraph` is
`k`-colorable admits a `1`-factorization indexed by `Fin k`, obtained by taking the color classes
of a proper `k`-edge-coloring. -/
theorem IsRegularOfDegree.exists_isKFactorization_of_colorable_lineGraph
    {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hcol : G.lineGraph.Colorable k) :
    ∃ H : Fin k → SimpleGraph V, G.IsKFactorization 1 H := by
  classical
  obtain ⟨c⟩ := hcol
  let C : G.EdgeLabeling (Fin k) := fun e ↦ c e
  refine ⟨fun i ↦ C.labelGraph i, fun i ↦ ⟨C.labelGraph_le, fun v ↦ ?_⟩,
    C.pairwise_disjoint_labelGraph, C.iSup_labelGraph⟩
  let f : G.neighborSet v → Fin k := fun w ↦ C ⟨s(v, w.1), w.2⟩
  have hfinj : Function.Injective f := by
    intro w₁ w₂ heq
    by_contra hne
    have hw_ne : w₁.1 ≠ w₂.1 := fun h ↦ hne (Subtype.ext h)
    have hedge_ne : (⟨s(v, w₁.1), w₁.2⟩ : G.edgeSet) ≠ ⟨s(v, w₂.1), w₂.2⟩ := by
      intro hedge
      have hsym : s(v, w₁.1) = s(v, w₂.1) := congrArg Subtype.val hedge
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, h⟩ | ⟨_, h⟩
      · exact hw_ne h
      · exact (G.ne_of_adj w₁.2).symm h
    have hadj : G.lineGraph.Adj ⟨s(v, w₁.1), w₁.2⟩ ⟨s(v, w₂.1), w₂.2⟩ :=
      lineGraph_adj_iff_exists.mpr
        ⟨hedge_ne, v, Sym2.mem_mk_left v w₁.1, Sym2.mem_mk_left v w₂.1⟩
    exact c.valid hadj heq
  have hfbij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, ?_⟩
    rw [G.card_neighborSet_eq_degree v, hreg v, Fintype.card_fin]
  obtain ⟨w, hw⟩ := hfbij.2 i
  have hns : (C.labelGraph i).neighborSet v = {w.1} := by
    ext u
    rw [mem_neighborSet, EdgeLabeling.labelGraph_adj, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hu, hcu⟩
      have hu' : f ⟨u, hu⟩ = f w := hcu.trans hw.symm
      exact congrArg Subtype.val (hfinj hu')
    · rintro rfl
      exact ⟨w.2, hw⟩
  rw [hns, Set.encard_singleton, Nat.cast_one]

/-- **Kőnig's 1-factorization theorem**: every finite `k`-regular bipartite simple graph admits a
`1`-factorization into `k` edge-disjoint `1`-factors. -/
theorem IsBipartite.exists_isKFactorization_of_isRegularOfDegree [Finite V]
    {G : SimpleGraph V} [G.LocallyFinite] (hbip : G.IsBipartite) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    ∃ H : Fin k → SimpleGraph V, G.IsKFactorization 1 H := by
  classical
  have : Fintype V := Fintype.ofFinite V
  cases isEmpty_or_nonempty V with
  | inl _ =>
    refine ⟨fun _ ↦ ⊥, fun _ ↦ ⟨bot_le, fun v ↦ isEmptyElim v⟩,
      fun _ _ _ ↦ disjoint_bot_left, ?_⟩
    ext v
    exact isEmptyElim v
  | inr _ =>
    have hmax : G.maxDegree = k := by
      refine le_antisymm (G.maxDegree_le_of_forall_degree_le k fun v ↦ ?_) ?_
      · convert (hreg v).le
      · obtain ⟨v⟩ := ‹Nonempty V›
        exact le_trans (by convert (hreg v).symm.le) (G.degree_le_maxDegree v)
    have hcol : G.lineGraph.Colorable k := by
      rw [← hmax]
      exact hbip.colorable_lineGraph_maxDegree
    exact hreg.exists_isKFactorization_of_colorable_lineGraph hcol

/-- Every finite `k`-regular bipartite simple graph is `(1, k)`-factorable. -/
theorem IsBipartite.isKFactorable_one_of_isRegularOfDegree [Finite V]
    {G : SimpleGraph V} [G.LocallyFinite] (hbip : G.IsBipartite) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) : G.IsKFactorable 1 k :=
  hbip.exists_isKFactorization_of_isRegularOfDegree hreg

/-- Every finite regular bipartite simple graph is `1`-factorable. -/
theorem IsBipartite.isOneFactorable_of_isRegularOfDegree [Finite V]
    {G : SimpleGraph V} [G.LocallyFinite] (hbip : G.IsBipartite) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) : G.IsOneFactorable :=
  ⟨k, hbip.isKFactorable_one_of_isRegularOfDegree hreg⟩

/-- A finite bipartite simple graph is `(1, k)`-factorable if and only if it is `k`-regular. -/
theorem IsBipartite.isKFactorable_one_iff_isRegularOfDegree [Finite V]
    {G : SimpleGraph V} [G.LocallyFinite] (hbip : G.IsBipartite) (k : ℕ) :
    G.IsKFactorable 1 k ↔ G.IsRegularOfDegree k :=
  ⟨fun h ↦ by simpa using h.isRegularOfDegree, hbip.isKFactorable_one_of_isRegularOfDegree⟩

/-- A finite bipartite simple graph is `1`-factorable if and only if it is regular of some degree
`k : ℕ`. -/
theorem IsBipartite.isOneFactorable_iff_exists_isRegularOfDegree [Finite V]
    {G : SimpleGraph V} [G.LocallyFinite] (hbip : G.IsBipartite) :
    G.IsOneFactorable ↔ ∃ k : ℕ, G.IsRegularOfDegree k :=
  ⟨IsOneFactorable.exists_isRegularOfDegree,
    fun ⟨_, hk⟩ ↦ hbip.isOneFactorable_of_isRegularOfDegree hk⟩

end KonigFactorization

section CompleteBipartite

variable {V W : Type*}

private lemma degree_completeBipartiteGraph_inl [Fintype V] [Fintype W]
    [DecidableRel (completeBipartiteGraph V W).Adj] (x : V) :
    (completeBipartiteGraph V W).degree (Sum.inl x) = Fintype.card W := by
  rw [← card_neighborSet_eq_degree]
  refine Fintype.card_congr
    { toFun := fun u ↦ match u with
        | ⟨Sum.inr y, _⟩ => y
        | ⟨Sum.inl _, hu⟩ => absurd hu (by simp)
      invFun := fun y ↦ ⟨Sum.inr y, by simp⟩
      left_inv := fun ⟨u, hu⟩ ↦ by cases u with | inl _ => simp at hu | inr y => rfl
      right_inv := fun _ ↦ rfl }

private lemma degree_completeBipartiteGraph_inr [Fintype V] [Fintype W]
    [DecidableRel (completeBipartiteGraph V W).Adj] (y : W) :
    (completeBipartiteGraph V W).degree (Sum.inr y) = Fintype.card V := by
  rw [← card_neighborSet_eq_degree]
  refine Fintype.card_congr
    { toFun := fun u ↦ match u with
        | ⟨Sum.inl x, _⟩ => x
        | ⟨Sum.inr _, hu⟩ => absurd hu (by simp)
      invFun := fun x ↦ ⟨Sum.inl x, by simp⟩
      left_inv := fun ⟨u, hu⟩ ↦ by cases u with | inl x => rfl | inr _ => simp at hu
      right_inv := fun _ ↦ rfl }

private lemma completeBipartiteGraph_eq_bot_of_isEmpty_left [IsEmpty V] :
    completeBipartiteGraph V W = ⊥ := by
  ext u v
  rcases u with x | _ <;> rcases v with x' | _
  · exact isEmptyElim x
  · exact isEmptyElim x
  · exact isEmptyElim x'
  · simp

private lemma completeBipartiteGraph_eq_bot_of_isEmpty_right [IsEmpty W] :
    completeBipartiteGraph V W = ⊥ := by
  ext u v
  rcases u with _ | y <;> rcases v with _ | y'
  · simp
  · exact isEmptyElim y'
  · exact isEmptyElim y
  · exact isEmptyElim y

/-- Every balanced complete bipartite graph `completeBipartiteGraph V W` (with finite parts of
equal cardinality `Fintype.card V = Fintype.card W`) admits a `1`-factorization into
`Fintype.card V` edge-disjoint `1`-factors. -/
theorem exists_isKFactorization_completeBipartite [Fintype V] [Fintype W]
    (hcard : Fintype.card V = Fintype.card W) :
    ∃ H : Fin (Fintype.card V) → SimpleGraph (V ⊕ W),
      (completeBipartiteGraph V W).IsKFactorization 1 H := by
  classical
  have hreg : (completeBipartiteGraph V W).IsRegularOfDegree (Fintype.card V) := by
    intro v
    cases v with
    | inl x => exact (degree_completeBipartiteGraph_inl x).trans hcard.symm
    | inr y => exact degree_completeBipartiteGraph_inr y
  exact (IsBipartite.completeBipartiteGraph V W).exists_isKFactorization_of_isRegularOfDegree hreg

/-- Every balanced complete bipartite graph `completeBipartiteGraph V W` with
`Fintype.card V = Fintype.card W` is `(1, Fintype.card V)`-factorable. -/
theorem isKFactorable_completeBipartite [Fintype V] [Fintype W]
    (hcard : Fintype.card V = Fintype.card W) :
    (completeBipartiteGraph V W).IsKFactorable 1 (Fintype.card V) :=
  exists_isKFactorization_completeBipartite hcard

/-- Every balanced complete bipartite graph `completeBipartiteGraph V W` with
`Fintype.card V = Fintype.card W` is `1`-factorable. -/
theorem isOneFactorable_completeBipartite [Fintype V] [Fintype W]
    (hcard : Fintype.card V = Fintype.card W) :
    (completeBipartiteGraph V W).IsOneFactorable :=
  ⟨Fintype.card V, isKFactorable_completeBipartite hcard⟩

/-- The symmetric complete bipartite graph `completeBipartiteGraph V V` admits a `1`-factorization
indexed by `Fin (Fintype.card V)`. -/
theorem exists_isKFactorization_completeBipartite_self (V : Type*) [Fintype V] :
    ∃ H : Fin (Fintype.card V) → SimpleGraph (V ⊕ V),
      (completeBipartiteGraph V V).IsKFactorization 1 H :=
  exists_isKFactorization_completeBipartite (V := V) (W := V) rfl

/-- The symmetric complete bipartite graph `completeBipartiteGraph V V` is
`(1, Fintype.card V)`-factorable. -/
theorem isKFactorable_completeBipartite_self (V : Type*) [Fintype V] :
    (completeBipartiteGraph V V).IsKFactorable 1 (Fintype.card V) :=
  exists_isKFactorization_completeBipartite_self V

/-- The symmetric complete bipartite graph `completeBipartiteGraph V V` is `1`-factorable. -/
theorem isOneFactorable_completeBipartite_self (V : Type*) [Finite V] :
    (completeBipartiteGraph V V).IsOneFactorable := by
  have : Fintype V := Fintype.ofFinite V
  exact isOneFactorable_completeBipartite (V := V) (W := V) rfl

/-- When both parts `V` and `W` are finite and nonempty, `completeBipartiteGraph V W` is
`1`-factorable if and only if `Fintype.card V = Fintype.card W`. -/
theorem isOneFactorable_completeBipartite_iff [Fintype V] [Fintype W] [Nonempty V] [Nonempty W] :
    (completeBipartiteGraph V W).IsOneFactorable ↔ Fintype.card V = Fintype.card W := by
  refine ⟨fun h ↦ ?_, isOneFactorable_completeBipartite⟩
  classical
  obtain ⟨m, hm⟩ := h.exists_isRegularOfDegree
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨w⟩ := ‹Nonempty W›
  have hv := (degree_completeBipartiteGraph_inl (W := W) v).symm.trans (hm (Sum.inl v))
  have hw := (degree_completeBipartiteGraph_inr (V := V) w).symm.trans (hm (Sum.inr w))
  exact hw.trans hv.symm

/-- Unconditional characterization of `1`-factorability of `completeBipartiteGraph V W` on finite
vertex types `V` and `W`: `completeBipartiteGraph V W` is `1`-factorable if and only if
`Fintype.card V = Fintype.card W` or at least one part is empty (in which case the graph is `⊥`
and vacuously admits a `0`-term `1`-factorization). -/
theorem isOneFactorable_completeBipartite_iff_eq_or_isEmpty [Fintype V] [Fintype W] :
    (completeBipartiteGraph V W).IsOneFactorable ↔
      Fintype.card V = Fintype.card W ∨ IsEmpty V ∨ IsEmpty W := by
  constructor
  · intro h
    by_cases hV : IsEmpty V
    · exact Or.inr (Or.inl hV)
    · by_cases hW : IsEmpty W
      · exact Or.inr (Or.inr hW)
      · have : Nonempty V := not_isEmpty_iff.mp hV
        have : Nonempty W := not_isEmpty_iff.mp hW
        exact Or.inl (isOneFactorable_completeBipartite_iff.mp h)
  · rintro (hcard | hV | hW)
    · exact isOneFactorable_completeBipartite hcard
    · rw [completeBipartiteGraph_eq_bot_of_isEmpty_left]
      exact isOneFactorable_bot _
    · rw [completeBipartiteGraph_eq_bot_of_isEmpty_right]
      exact isOneFactorable_bot _

end CompleteBipartite

end SimpleGraph
