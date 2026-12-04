/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.PlanarExtremal.Outerplanar
public import PaperLib.Combinatorics.SimpleGraph.DegreeSpread.Basic

/-!
# Maximal Outerplanar Graphs and Extremal Degree Spread

Foundational API (under standard Lean axioms) for edge-maximal outerplanar simple graphs and their
minimum $k$-degree spread number $\mathrm{MOP}(n, k)$:

1. **Maximal outerplanar graphs**: `SimpleGraph.IsMaximalOuterplanar`, definitional and pointwise
   characterizations, heredity of outerplanar structural properties (topological planarity,
   $K_4$-freeness, clique number at most $3$, acyclic open neighborhoods), isomorphism invariance,
   and finite extension of any outerplanar graph to a maximal outerplanar spanning supergraph.
2. **Euler edge-count criterion and degree bounds**: Euler's upper bound $|E(G)| + 3 \le 2|V|$
   for $|V| \ge 2$, the handshaking bound $\sum_v \deg(v) + 6 \le 4|V|$, minimum degree bound
   $\delta(G) \le 3$, and the sufficient edge-count maximality criterion
   $|E(G)| + 3 = 2|V| \implies G$ is maximal outerplanar.
3. **Extremal degree spread over maximal outerplanar graphs**: `SimpleGraph.maxOuterplanarSpreadSet`
   and `SimpleGraph.minMaxOuterplanarSpread` ($\mathrm{MOP}(n, k)$), with graph-transport
   membership, unconditional nonemptiness for all orders $n$, `sInf` upper and lower bounds,
   attainment, monotonicity in $k$, order upper bound $\mathrm{MOP}(n, k) \le n$, and repetition
   lower bound $2 \le \mathrm{MOP}(n, k)$ for $n \ge 2$.
4. **Small-order classification and concrete witnesses**: complete classification on at most $3$
   vertices ($G$ is maximal outerplanar iff $G = \top$), exact evaluation
   $\mathrm{MOP}(n, k) = n$ for $n \le 3$ (in particular $\mathrm{MOP}(3, k) = 3$ via $K_3$), and
   negative witnesses ($K_4$ fails outerplanarity; $P_3$ is outerplanar but not edge-maximal).
-/

public section

namespace SimpleGraph

/-! ### 1. Maximal Outerplanar Graphs -/

section MaximalOuterplanar

variable {V W : Type*}

/-- A simple graph `G` on `V` is **maximal outerplanar** (`SimpleGraph.IsMaximalOuterplanar`) if
it is outerplanar and no strictly larger simple graph on `V` is outerplanar. -/
def IsMaximalOuterplanar (G : SimpleGraph V) : Prop :=
  G.IsOuterplanar ∧ ∀ H : SimpleGraph V, G < H → ¬ H.IsOuterplanar

/-- Definitional unfolding of `SimpleGraph.IsMaximalOuterplanar`. -/
theorem isMaximalOuterplanar_def (G : SimpleGraph V) :
    G.IsMaximalOuterplanar =
      (G.IsOuterplanar ∧ ∀ H : SimpleGraph V, G < H → ¬ H.IsOuterplanar) := by rfl

/-- Characterization of `SimpleGraph.IsMaximalOuterplanar`. -/
theorem isMaximalOuterplanar_iff {G : SimpleGraph V} :
    G.IsMaximalOuterplanar ↔
      G.IsOuterplanar ∧ ∀ H : SimpleGraph V, G < H → ¬ H.IsOuterplanar := by rfl

/-- Every maximal outerplanar graph is outerplanar. -/
theorem IsMaximalOuterplanar.isOuterplanar {G : SimpleGraph V} (h : G.IsMaximalOuterplanar) :
    G.IsOuterplanar :=
  h.1

/-- No strictly larger supergraph of a maximal outerplanar graph is outerplanar. -/
theorem IsMaximalOuterplanar.not_isOuterplanar_of_lt {G H : SimpleGraph V}
    (hG : G.IsMaximalOuterplanar) (hlt : G < H) : ¬ H.IsOuterplanar :=
  hG.2 H hlt

/-- Any outerplanar spanning supergraph of a maximal outerplanar graph coincides with it. -/
theorem IsMaximalOuterplanar.eq_of_le {G H : SimpleGraph V} (hG : G.IsMaximalOuterplanar)
    (hle : G ≤ H) (hH : H.IsOuterplanar) : G = H := by
  by_contra hne
  exact hG.2 H (lt_of_le_of_ne hle hne) hH

/-- Every maximal outerplanar graph is topologically planar. -/
theorem IsMaximalOuterplanar.isTopologicallyPlanar {G : SimpleGraph V}
    (h : G.IsMaximalOuterplanar) : G.IsTopologicallyPlanar :=
  h.1.isTopologicallyPlanar

/-- Every maximal outerplanar graph is $K_4$-free. -/
theorem IsMaximalOuterplanar.cliqueFree_four {G : SimpleGraph V} (h : G.IsMaximalOuterplanar) :
    G.CliqueFree 4 :=
  h.1.cliqueFree_four

/-- Every maximal outerplanar graph has clique number at most $3$. -/
theorem IsMaximalOuterplanar.cliqueNum_le_three {G : SimpleGraph V} (h : G.IsMaximalOuterplanar) :
    G.cliqueNum ≤ 3 :=
  h.1.cliqueNum_le_three

/-- Every open neighborhood induced subgraph of a maximal outerplanar graph is acyclic. -/
theorem IsMaximalOuterplanar.isAcyclic_induce_neighborSet {G : SimpleGraph V}
    (h : G.IsMaximalOuterplanar) (v : V) :
    (G.induce (G.neighborSet v)).IsAcyclic :=
  h.1.isAcyclic_induce_neighborSet v

private theorem isMaximalOuterplanar_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hG : G.IsMaximalOuterplanar) : H.IsMaximalOuterplanar := by
  refine ⟨e.isOuterplanar_iff.mp hG.1, fun H' hlt hH' ↦ ?_⟩
  let G' : SimpleGraph V := SimpleGraph.comap e.toEquiv H'
  let iso' : G' ≃g H' := { toEquiv := e.toEquiv, map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  have hle : G ≤ G' := fun u v huv ↦ hlt.le (e.map_rel_iff.mpr huv)
  have hne : G ≠ G' := by
    intro heq
    apply hlt.ne
    ext x y
    have h1 : G.Adj (e.symm x) (e.symm y) ↔ G'.Adj (e.symm x) (e.symm y) :=
      iff_of_eq (congrArg (fun K : SimpleGraph V ↦ K.Adj (e.symm x) (e.symm y)) heq)
    have h2 : H.Adj x y ↔ G.Adj (e.symm x) (e.symm y) := by
      have hm := e.map_rel_iff (a := e.symm x) (b := e.symm y)
      simp only [RelIso.apply_symm_apply] at hm
      exact hm
    have h3 : G'.Adj (e.symm x) (e.symm y) ↔ H'.Adj x y := by simp [G']
    exact h2.trans (h1.trans h3)
  exact hG.2 G' (lt_of_le_of_ne hle hne) (iso'.isOuterplanar_iff.mpr hH')

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsMaximalOuterplanar`. -/
theorem Iso.isMaximalOuterplanar_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsMaximalOuterplanar ↔ H.IsMaximalOuterplanar :=
  ⟨isMaximalOuterplanar_of_iso e, isMaximalOuterplanar_of_iso e.symm⟩

/-- Every outerplanar graph on a finite vertex type extends to a maximal outerplanar spanning
supergraph. -/
theorem IsOuterplanar.exists_le_isMaximalOuterplanar [Finite V] {G : SimpleGraph V}
    (hG : G.IsOuterplanar) :
    ∃ H : SimpleGraph V, G ≤ H ∧ H.IsMaximalOuterplanar := by
  classical
  let _ := Fintype.ofFinite V
  let S : Finset (SimpleGraph V) := Finset.univ.filter fun H ↦ G ≤ H ∧ H.IsOuterplanar
  have hne : S.Nonempty := ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ G, le_rfl, hG⟩⟩
  obtain ⟨H, hHS, hmax⟩ := Finset.exists_max_image S (fun H ↦ H.edgeFinset.card) hne
  obtain ⟨hGH, hHout⟩ := (Finset.mem_filter.mp hHS).2
  refine ⟨H, hGH, hHout, fun H' hlt hH'out ↦ ?_⟩
  have hH'S : H' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ H', hGH.trans hlt.le, hH'out⟩
  have hle_card : H'.edgeFinset.card ≤ H.edgeFinset.card := hmax H' hH'S
  have hsub : H.edgeFinset ⊆ H'.edgeFinset := by
    intro e he
    rw [mem_edgeFinset] at he ⊢
    exact edgeSet_mono hlt.le he
  have hne_edges : H.edgeFinset ≠ H'.edgeFinset := by
    intro heq
    apply hlt.ne
    apply SimpleGraph.edgeSet_inj.mp
    rw [← H.coe_edgeFinset, ← H'.coe_edgeFinset, heq]
  have hlt_card : H.edgeFinset.card < H'.edgeFinset.card :=
    Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub, hne_edges⟩)
  omega

/-- Every finite vertex type admits at least one maximal outerplanar simple graph. -/
theorem exists_isMaximalOuterplanar (V : Type*) [Finite V] :
    ∃ G : SimpleGraph V, G.IsMaximalOuterplanar := by
  obtain ⟨G, _, hG⟩ := (isOuterplanar_bot (V := V)).exists_le_isMaximalOuterplanar
  exact ⟨G, hG⟩

end MaximalOuterplanar

/-! ### 2. Euler Edge-Count Criterion and Degree Bounds -/

section EdgeCountAndDegreeBounds

variable {V : Type*}

/-- Euler edge bound (`ncard` form) for finite maximal outerplanar graphs:
`|E(G)| + 3 ≤ 2 |V|` whenever `2 ≤ Nat.card V`. -/
theorem IsMaximalOuterplanar.ncard_edgeSet_add_three_le [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalOuterplanar) (hV : 2 ≤ Nat.card V) :
    G.edgeSet.ncard + 3 ≤ 2 * Nat.card V :=
  hG.1.ncard_edgeSet_add_three_le hV

/-- Euler edge bound (`edgeFinset` form) for finite maximal outerplanar graphs:
`G.edgeFinset.card + 3 ≤ 2 * Fintype.card V` whenever `2 ≤ Fintype.card V`. -/
theorem IsMaximalOuterplanar.card_edgeFinset_add_three_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsMaximalOuterplanar) (hV : 2 ≤ Fintype.card V) :
    G.edgeFinset.card + 3 ≤ 2 * Fintype.card V :=
  hG.1.card_edgeFinset_add_three_le hV

/-- Subtraction form of Euler's edge bound for finite maximal outerplanar graphs:
`G.edgeFinset.card ≤ 2 * Fintype.card V - 3` whenever `2 ≤ Fintype.card V`. -/
theorem IsMaximalOuterplanar.card_edgeFinset_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsMaximalOuterplanar) (hV : 2 ≤ Fintype.card V) :
    G.edgeFinset.card ≤ 2 * Fintype.card V - 3 := by
  have h := hG.card_edgeFinset_add_three_le hV
  omega

/-- Handshaking degree-sum bound for finite maximal outerplanar graphs:
`∑ v : V, G.degree v + 6 ≤ 4 * Fintype.card V` whenever `2 ≤ Fintype.card V`. -/
theorem IsMaximalOuterplanar.sum_degrees_add_six_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsMaximalOuterplanar) (hV : 2 ≤ Fintype.card V) :
    ∑ v : V, G.degree v + 6 ≤ 4 * Fintype.card V := by
  have hdeg := G.sum_degrees_eq_twice_card_edges
  have hedge := hG.card_edgeFinset_add_three_le hV
  omega

/-- Every finite maximal outerplanar graph on at least $2$ vertices has minimum degree at most
$3$. -/
theorem IsMaximalOuterplanar.minDegree_le_three [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsMaximalOuterplanar) (hV : 2 ≤ Fintype.card V) :
    G.minDegree ≤ 3 := by
  by_contra h
  push Not at h
  have hle : ∑ _v : V, (4 : ℕ) ≤ ∑ v : V, G.degree v :=
    Finset.sum_le_sum fun v _ ↦ by
      have hv := G.minDegree_le_degree v
      omega
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
  have hsum := hG.sum_degrees_add_six_le hV
  omega

/-- Sufficient Euler edge-count criterion (`edgeFinset` form): any finite outerplanar graph on
at least $2$ vertices attaining `G.edgeFinset.card + 3 = 2 * Fintype.card V` is maximal
outerplanar. -/
theorem IsOuterplanar.isMaximalOuterplanar_of_card_edgeFinset [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsOuterplanar) (hV : 2 ≤ Fintype.card V)
    (hedge : G.edgeFinset.card + 3 = 2 * Fintype.card V) :
    G.IsMaximalOuterplanar := by
  refine ⟨hG, fun H hlt hH ↦ ?_⟩
  classical
  have hsub : G.edgeFinset ⊆ H.edgeFinset := by
    intro e he
    rw [mem_edgeFinset] at he ⊢
    exact edgeSet_mono hlt.le he
  have hne : G.edgeFinset ≠ H.edgeFinset := by
    intro heq
    apply hlt.ne
    apply SimpleGraph.edgeSet_inj.mp
    rw [← G.coe_edgeFinset, ← H.coe_edgeFinset, heq]
  have hlt_card : G.edgeFinset.card < H.edgeFinset.card :=
    Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  have hHbound := hH.card_edgeFinset_add_three_le hV
  omega

/-- Sufficient Euler edge-count criterion (`ncard` form): any finite outerplanar graph on at least
$2$ vertices attaining `G.edgeSet.ncard + 3 = 2 * Nat.card V` is maximal outerplanar. -/
theorem IsOuterplanar.isMaximalOuterplanar_of_ncard_edgeSet [Finite V] {G : SimpleGraph V}
    (hG : G.IsOuterplanar) (hV : 2 ≤ Nat.card V)
    (hedge : G.edgeSet.ncard + 3 = 2 * Nat.card V) :
    G.IsMaximalOuterplanar := by
  classical
  let _ := Fintype.ofFinite V
  refine hG.isMaximalOuterplanar_of_card_edgeFinset ?_ ?_
  · rwa [← Nat.card_eq_fintype_card]
  · rwa [← Set.ncard_coe_finset, G.coe_edgeFinset, ← Nat.card_eq_fintype_card]

end EdgeCountAndDegreeBounds

/-! ### 3. Extremal Degree Spread over Maximal Outerplanar Graphs -/

section MinMaxOuterplanarSpread

/-- Set of $k$-spread numbers realized by maximal outerplanar graphs on `Fin n`. -/
def maxOuterplanarSpreadSet (n k : ℕ) : Set ℕ :=
  {s : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
    G.IsMaximalOuterplanar ∧ G.degreeSpreadNum k = s}

/-- Definitional unfolding of `SimpleGraph.maxOuterplanarSpreadSet`. -/
theorem maxOuterplanarSpreadSet_def (n k : ℕ) :
    maxOuterplanarSpreadSet n k =
      {s : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.IsMaximalOuterplanar ∧ G.degreeSpreadNum k = s} := by rfl

/-- Membership characterization for `SimpleGraph.maxOuterplanarSpreadSet`. -/
theorem mem_maxOuterplanarSpreadSet_iff {n k s : ℕ} :
    s ∈ maxOuterplanarSpreadSet n k ↔
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.IsMaximalOuterplanar ∧ G.degreeSpreadNum k = s := by rfl

/-- Any maximal outerplanar graph on a finite vertex type of cardinality $n$ witnesses membership
of its $k$-spread number in `SimpleGraph.maxOuterplanarSpreadSet`. -/
theorem mem_maxOuterplanarSpreadSet_of_card_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k : ℕ} (hcard : Fintype.card V = n)
    (hmax : G.IsMaximalOuterplanar) :
    G.degreeSpreadNum k ∈ maxOuterplanarSpreadSet n k := by
  classical
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let H : SimpleGraph (Fin n) := SimpleGraph.comap e.symm G
  let iso : G ≃g H :=
    { toEquiv := e
      map_rel_iff' := fun {u v} ↦ by
        change G.Adj (e.symm (e u)) (e.symm (e v)) ↔ G.Adj u v
        simp }
  exact ⟨H, inferInstance, iso.isMaximalOuterplanar_iff.mp hmax, (iso.degreeSpreadNum_eq k).symm⟩

/-- `SimpleGraph.maxOuterplanarSpreadSet n k` is nonempty for all $n, k \in \mathbb{N}$. -/
theorem maxOuterplanarSpreadSet_nonempty (n k : ℕ) :
    (maxOuterplanarSpreadSet n k).Nonempty := by
  classical
  obtain ⟨G, hG⟩ := exists_isMaximalOuterplanar (Fin n)
  exact ⟨G.degreeSpreadNum k, G, inferInstance, hG, rfl⟩

/-- Minimum $k$-spread number $\mathrm{MOP}(n, k)$ over all maximal outerplanar graphs on $n$
vertices. -/
noncomputable def minMaxOuterplanarSpread (n k : ℕ) : ℕ :=
  sInf (maxOuterplanarSpreadSet n k)

/-- Definitional unfolding of `SimpleGraph.minMaxOuterplanarSpread`. -/
theorem minMaxOuterplanarSpread_def (n k : ℕ) :
    minMaxOuterplanarSpread n k = sInf (maxOuterplanarSpreadSet n k) := by rfl

/-- Upper bound: `SimpleGraph.minMaxOuterplanarSpread` is at most the $k$-spread number of any
maximal outerplanar graph of order $n$. -/
theorem minMaxOuterplanarSpread_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k : ℕ} (hcard : Fintype.card V = n)
    (hmax : G.IsMaximalOuterplanar) :
    minMaxOuterplanarSpread n k ≤ G.degreeSpreadNum k :=
  Nat.sInf_le (mem_maxOuterplanarSpreadSet_of_card_eq hcard hmax)

/-- Lower bound: if every maximal outerplanar graph on `Fin n` has $k$-spread number at least $c$,
then $c \le \mathrm{MOP}(n, k)$. -/
theorem le_minMaxOuterplanarSpread {n k c : ℕ}
    (hc : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.IsMaximalOuterplanar → c ≤ G.degreeSpreadNum k) :
    c ≤ minMaxOuterplanarSpread n k := by
  rw [minMaxOuterplanarSpread_def]
  refine le_csInf (maxOuterplanarSpreadSet_nonempty n k) ?_
  rintro s ⟨G, _, hmax, rfl⟩
  exact hc G hmax

/-- Attainment of `SimpleGraph.minMaxOuterplanarSpread` by a maximal outerplanar graph on
`Fin n`. -/
theorem exists_isMaximalOuterplanar_eq_minMaxOuterplanarSpread (n k : ℕ) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.IsMaximalOuterplanar ∧ G.degreeSpreadNum k = minMaxOuterplanarSpread n k :=
  Nat.sInf_mem (maxOuterplanarSpreadSet_nonempty n k)

/-- Monotonicity of `SimpleGraph.minMaxOuterplanarSpread` in the spread width $k$. -/
theorem minMaxOuterplanarSpread_mono {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    minMaxOuterplanarSpread n k₁ ≤ minMaxOuterplanarSpread n k₂ := by
  obtain ⟨G, _, hmax, hsp⟩ := exists_isMaximalOuterplanar_eq_minMaxOuterplanarSpread n k₂
  calc minMaxOuterplanarSpread n k₁
      ≤ G.degreeSpreadNum k₁ := minMaxOuterplanarSpread_le (Fintype.card_fin n) hmax
    _ ≤ G.degreeSpreadNum k₂ := G.degreeSpreadNum_mono hk
    _ = minMaxOuterplanarSpread n k₂ := hsp

/-- Order upper bound: $\mathrm{MOP}(n, k) \le n$. -/
theorem minMaxOuterplanarSpread_le_order (n k : ℕ) : minMaxOuterplanarSpread n k ≤ n := by
  obtain ⟨G, _, _, hsp⟩ := exists_isMaximalOuterplanar_eq_minMaxOuterplanarSpread n k
  rw [← hsp]
  simpa using G.degreeSpreadNum_le_card k

/-- Repetition lower bound: for $n \ge 2$ and every $k \in \mathbb{N}$,
$2 \le \mathrm{MOP}(n, k)$. -/
theorem two_le_minMaxOuterplanarSpread {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    2 ≤ minMaxOuterplanarSpread n k := by
  refine le_minMaxOuterplanarSpread fun G _ _ ↦ ?_
  calc 2 ≤ G.repetitionNumber := G.two_le_repetitionNumber (by simpa using hn)
    _ = G.degreeSpreadNum 0 := G.repetitionNumber_eq_degreeSpreadNum_zero
    _ ≤ G.degreeSpreadNum k := G.degreeSpreadNum_mono (Nat.zero_le k)

end MinMaxOuterplanarSpread

/-! ### 4. Small-Order Classification and Concrete Witnesses -/

section ConcreteWitnesses

/-- Every complete graph `⊤` on a finite vertex type of cardinality at most $3$ is maximal
outerplanar. -/
theorem isMaximalOuterplanar_of_card_le_three {V : Type*} [Fintype V]
    (hcard : Fintype.card V ≤ 3) :
    (⊤ : SimpleGraph V).IsMaximalOuterplanar := by
  refine ⟨isOuterplanar_of_card_le_three (⊤ : SimpleGraph V) ?_, fun _ hlt _ ↦ not_top_lt hlt⟩
  rwa [Nat.card_eq_fintype_card]

/-- On a finite vertex type of cardinality at most $3$, a simple graph is maximal outerplanar if
and only if it is the complete graph `⊤`. -/
theorem isMaximalOuterplanar_iff_eq_top_of_card_le_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hcard : Fintype.card V ≤ 3) :
    G.IsMaximalOuterplanar ↔ G = ⊤ := by
  refine ⟨fun hG ↦ hG.eq_of_le le_top (isOuterplanar_of_card_le_three ⊤ ?_), ?_⟩
  · rwa [Nat.card_eq_fintype_card]
  · rintro rfl
    exact isMaximalOuterplanar_of_card_le_three hcard

/-- The triangle $K_3$ (`completeGraph (Fin 3)`) is maximal outerplanar. -/
theorem isMaximalOuterplanar_completeGraph_fin_three :
    (completeGraph (Fin 3)).IsMaximalOuterplanar :=
  isMaximalOuterplanar_of_card_le_three (by decide)

/-- Complete graphs on `Fin n` with $n \le 3$ explicitly witness nonemptiness of
`SimpleGraph.maxOuterplanarSpreadSet n k`. -/
theorem maxOuterplanarSpreadSet_nonempty_of_le_three {n k : ℕ} (hn : n ≤ 3) :
    (maxOuterplanarSpreadSet n k).Nonempty :=
  ⟨(⊤ : SimpleGraph (Fin n)).degreeSpreadNum k,
    mem_maxOuterplanarSpreadSet_of_card_eq (Fintype.card_fin n)
      (isMaximalOuterplanar_of_card_le_three (by simpa using hn))⟩

/-- Exact small-order evaluation: $\mathrm{MOP}(n, k) = n$ whenever $n \le 3$. -/
theorem minMaxOuterplanarSpread_of_le_three {n : ℕ} (hn : n ≤ 3) (k : ℕ) :
    minMaxOuterplanarSpread n k = n := by
  refine le_antisymm (minMaxOuterplanarSpread_le_order n k) ?_
  refine le_minMaxOuterplanarSpread fun G _ hmax ↦ ?_
  have htop : G = ⊤ :=
    (isMaximalOuterplanar_iff_eq_top_of_card_le_three (by simpa using hn)).mp hmax
  subst htop
  convert (degreeSpreadNum_top (V := Fin n) k).ge
  simp

/-- Exact evaluation $\mathrm{MOP}(3, k) = 3$ for every $k \in \mathbb{N}$. -/
@[simp]
theorem minMaxOuterplanarSpread_three (k : ℕ) : minMaxOuterplanarSpread 3 k = 3 :=
  minMaxOuterplanarSpread_of_le_three le_rfl k

/-- Negative witness: $K_4$ (`completeGraph (Fin 4)`) is not maximal outerplanar (it is not
outerplanar). -/
theorem not_isMaximalOuterplanar_completeGraph_fin4 :
    ¬ (completeGraph (Fin 4)).IsMaximalOuterplanar :=
  fun h ↦ not_isOuterplanar_completeGraph_fin4 h.1

/-- Negative witness: the $3$-vertex path $P_3$ (`pathGraph 3`) is outerplanar but not maximal
outerplanar, as it is strictly contained in $K_3$. -/
theorem not_isMaximalOuterplanar_pathGraph_three :
    ¬ (pathGraph 3).IsMaximalOuterplanar := by
  intro h
  have htop : pathGraph 3 = ⊤ :=
    (isMaximalOuterplanar_iff_eq_top_of_card_le_three (by decide)).mp h
  have hadj : (pathGraph 3).Adj (0 : Fin 3) 2 := by
    rw [htop]
    decide
  rw [pathGraph_adj] at hadj
  omega

end ConcreteWitnesses

end SimpleGraph
