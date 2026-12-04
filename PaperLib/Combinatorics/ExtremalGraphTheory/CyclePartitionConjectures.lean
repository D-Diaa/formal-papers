module

public import PaperLib.Combinatorics.GraphFactor.TwoMatching
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Multiset.Sort

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Monochromatic Cycle Partition Conjectures under Pósa and Ore Conditions

This module formalizes 2-edge-colourings of simple graphs, monochromatic generalized cycles,
non-decreasing degree sequences, the parametrized Pósa-type and Ore-type degree conditions, and
the two-cycle Pósa and three-cycle Ore monochromatic cycle partition conjectures, together with
their approximate consequences and universe/isomorphism invariance, all proved under standard Lean
axioms.

## Main definitions

* `PaperLib.ExtremalGraphTheory.TwoEdgeColoring`: a 2-edge-colouring `G.edgeSet → Fin 2` of a
  simple graph `G`.
* `PaperLib.ExtremalGraphTheory.colorGraph`: the spanning colour subgraph of `G` retaining only
  the edges of colour `i : Fin 2`.
* `PaperLib.ExtremalGraphTheory.swapColoring`: swapping the two colours `0` and `1` in a
  2-edge-colouring.
* `PaperLib.ExtremalGraphTheory.IsMonoCycle`: monochromatic generalized cycle of colour `i` in
  `(G, c)` (empty set, singleton, single edge, or simple cycle).
* `PaperLib.ExtremalGraphTheory.degreeSeq`: the non-decreasing degree sequence
  $d_1 \le \dots \le d_n$ of a finite simple graph `G`.
* `PaperLib.ExtremalGraphTheory.IsPosa`: the `(n, γ)`-Pósa degree-sequence condition
  $d_j > j + (1/2 + \gamma) n$ for all $1 \le j < n/4$.
* `PaperLib.ExtremalGraphTheory.IsOre`: the `(n, γ)`-Ore degree-sum condition
  $\deg_G(u) + \deg_G(v) \ge (4/3 + \gamma) n$ for all distinct non-adjacent vertices `u ≠ v`.
* `PaperLib.ExtremalGraphTheory.PosaTwoCycleConjecture`: the exact two-cycle Pósa conjecture
  (Arras 2023) asserting a partition into two distinctly coloured monochromatic cycles when
  `IsPosa G 0` holds on sufficiently large graphs.
* `PaperLib.ExtremalGraphTheory.OreThreeCycleConjecture`: the exact three-cycle Ore conjecture
  (Arras 2023) asserting a partition into three monochromatic cycles when `IsOre G 0` holds on
  sufficiently large graphs.

## Main results

* `PaperLib.ExtremalGraphTheory.exists_equiv_degreeSeq` and order-statistic bounds
  (`PaperLib.ExtremalGraphTheory.exists_finset_card_eq_and_degree_le`,
  `PaperLib.ExtremalGraphTheory.exists_finset_card_eq_and_degree_ge`,
  `PaperLib.ExtremalGraphTheory.le_degreeSeq_of_card_ge`,
  `PaperLib.ExtremalGraphTheory.degreeSeq_le_of_card_ge`,
  `PaperLib.ExtremalGraphTheory.degreeSeq_zero_eq_minDegree`).
* `PaperLib.ExtremalGraphTheory.isMonoCycle_map_equiv`,
  `PaperLib.ExtremalGraphTheory.isPosa_of_equiv`, `PaperLib.ExtremalGraphTheory.isOre_of_equiv`:
  invariance under graph isomorphisms.
* `PaperLib.ExtremalGraphTheory.posaTwoCycleConjecture_of_zero`,
  `PaperLib.ExtremalGraphTheory.oreThreeCycleConjecture_of_zero`: transfer of the conjectures from
  `Type` (`Type 0`) to any universe `Type u`.
* `PaperLib.ExtremalGraphTheory.posaTwoCycleConjecture_implies_approx`,
  `PaperLib.ExtremalGraphTheory.oreThreeCycleConjecture_implies_approx`: approximate partition
  consequences of the exact conjectures for every `β > 0`.

## References

* P. Arras, *Ore- and Pósa-type conditions for partitioning 2-edge-coloured graphs into
  monochromatic cycles*, Electron. J. Combin. 30 (2023), no. 2, Paper 18, DOI 10.37236/11052.
* L. Pósa, *A theorem concerning Hamilton lines*, Magyar Tud. Akad. Mat. Kutató Int. Közl. 7
  (1962), 225–226.
* O. Ore, *Note on Hamilton circuits*, Amer. Math. Monthly 67 (1960), 55.
* J. Barát and G. N. Sárközy, *Partitioning 2-edge-colored Ore-type graphs by monochromatic
  cycles*, J. Graph Theory 81 (2016), 317–328.
* A. Pokrovskiy, *Partitioning a graph into a cycle and a sparse graph*, Discrete Math. 346
  (2023), Paper No. 113161, 21 pp.
-/

public section

namespace PaperLib.ExtremalGraphTheory

open Finset SimpleGraph

section Coloring

variable {V : Type*}

/-- A 2-edge-colouring of a simple graph `G` is a map `G.edgeSet → Fin 2` assigning each edge to
colour `0` or colour `1`. -/
abbrev TwoEdgeColoring (G : SimpleGraph V) : Type _ := G.edgeSet → Fin 2

/-- The spanning subgraph of `G` retaining only the edges of colour `i : Fin 2`. -/
def colorGraph (G : SimpleGraph V) (c : TwoEdgeColoring G) (i : Fin 2) : SimpleGraph V where
  Adj u v := ∃ h : G.Adj u v, c ⟨s(u, v), G.mem_edgeSet.mpr h⟩ = i
  symm := ⟨fun _ _ ⟨h, hc⟩ ↦
    ⟨h.symm, by convert hc using 2; exact Subtype.ext Sym2.eq_swap⟩⟩
  loopless := ⟨fun v ⟨h, _⟩ ↦ G.loopless.irrefl v h⟩

/-- Characterization of adjacency in `colorGraph G c i`. -/
@[simp, grind =]
theorem colorGraph_adj {G : SimpleGraph V} {c : TwoEdgeColoring G} {i : Fin 2} {u v : V} :
    (colorGraph G c i).Adj u v ↔ ∃ h : G.Adj u v, c ⟨s(u, v), G.mem_edgeSet.mpr h⟩ = i :=
  Iff.rfl

/-- Every colour subgraph `colorGraph G c i` is a spanning subgraph of `G`. -/
theorem colorGraph_le (G : SimpleGraph V) (c : TwoEdgeColoring G) (i : Fin 2) :
    colorGraph G c i ≤ G :=
  fun _ _ h ↦ (colorGraph_adj.mp h).1

/-- The colour-`0` and colour-`1` subgraphs are edge-disjoint. -/
theorem disjoint_colorGraph (G : SimpleGraph V) (c : TwoEdgeColoring G) :
    Disjoint (colorGraph G c 0) (colorGraph G c 1) := by
  rw [disjoint_iff_inf_le]
  intro u v ⟨h0, h1⟩
  obtain ⟨_, hc0⟩ := colorGraph_adj.mp h0
  obtain ⟨_, hc1⟩ := colorGraph_adj.mp h1
  exact absurd (hc0.symm.trans hc1) (by decide)

/-- The join of the colour-`0` and colour-`1` subgraphs equals `G`. -/
@[simp]
theorem colorGraph_sup (G : SimpleGraph V) (c : TwoEdgeColoring G) :
    colorGraph G c 0 ⊔ colorGraph G c 1 = G := by
  ext u v
  simp only [SimpleGraph.sup_adj, colorGraph_adj]
  refine ⟨fun h ↦ h.elim (fun ⟨h', _⟩ ↦ h') (fun ⟨h', _⟩ ↦ h'), fun h ↦ ?_⟩
  generalize hc : c ⟨s(u, v), G.mem_edgeSet.mpr h⟩ = val
  fin_cases val
  · exact Or.inl ⟨h, hc⟩
  · exact Or.inr ⟨h, hc⟩

/-- Every edge of `G` belongs to either colour `0` or colour `1`. -/
theorem adj_iff_colorGraph_or {G : SimpleGraph V} {c : TwoEdgeColoring G} {u v : V} :
    G.Adj u v ↔ (colorGraph G c 0).Adj u v ∨ (colorGraph G c 1).Adj u v := by
  rw [← SimpleGraph.sup_adj, colorGraph_sup]

/-- No edge belongs simultaneously to colour `0` and colour `1`. -/
theorem not_colorGraph_adj_both {G : SimpleGraph V} {c : TwoEdgeColoring G} {u v : V} :
    ¬ ((colorGraph G c 0).Adj u v ∧ (colorGraph G c 1).Adj u v) := by
  rintro ⟨h0, h1⟩
  obtain ⟨_, hc0⟩ := colorGraph_adj.mp h0
  obtain ⟨_, hc1⟩ := colorGraph_adj.mp h1
  exact absurd (hc0.symm.trans hc1) (by decide)

/-- Swapping colours `0` and `1` in a 2-edge-colouring. -/
def swapColoring {G : SimpleGraph V} (c : TwoEdgeColoring G) : TwoEdgeColoring G :=
  fun e ↦ 1 - c e

/-- Evaluation of `swapColoring` at an edge `e`. -/
@[simp]
theorem swapColoring_apply {G : SimpleGraph V} (c : TwoEdgeColoring G) (e : G.edgeSet) :
    swapColoring c e = 1 - c e := by
  rfl

/-- Applying `swapColoring` twice recovers the original colouring. -/
@[simp]
theorem swapColoring_swapColoring {G : SimpleGraph V} (c : TwoEdgeColoring G) :
    swapColoring (swapColoring c) = c := by
  funext e
  simp only [swapColoring_apply]
  generalize c e = x
  fin_cases x <;> rfl

/-- The colour-`i` subgraph of `swapColoring c` is the colour-`(1 - i)` subgraph of `c`. -/
@[simp]
theorem colorGraph_swapColoring {G : SimpleGraph V} (c : TwoEdgeColoring G) (i : Fin 2) :
    colorGraph G (swapColoring c) i = colorGraph G c (1 - i) := by
  ext u v
  simp only [colorGraph_adj, swapColoring_apply]
  refine exists_congr fun _ ↦ ?_
  generalize c _ = x
  fin_cases x <;> fin_cases i <;> decide

/-- A vertex finset `C` is a monochromatic cycle of colour `i` in `(G, c)` if `C` is a generalized
cycle (empty set, singleton, single edge, or simple cycle) in `colorGraph G c i`. -/
def IsMonoCycle (G : SimpleGraph V) (c : TwoEdgeColoring G) (i : Fin 2) (C : Finset V) : Prop :=
  (colorGraph G c i).IsGeneralizedCycle C

/-- Characterization of `IsMonoCycle` as a generalized cycle in the colour subgraph. -/
@[simp, grind =]
theorem isMonoCycle_iff {G : SimpleGraph V} {c : TwoEdgeColoring G} {i : Fin 2} {C : Finset V} :
    IsMonoCycle G c i C ↔ (colorGraph G c i).IsGeneralizedCycle C :=
  Iff.rfl

/-- Swapping colours in `(G, c)` switches `IsMonoCycle` between colour `i` and `1 - i`. -/
theorem isMonoCycle_swapColoring {G : SimpleGraph V} {c : TwoEdgeColoring G} {i : Fin 2}
    {C : Finset V} :
    IsMonoCycle G (swapColoring c) i C ↔ IsMonoCycle G c (1 - i) C := by
  simp [isMonoCycle_iff]

end Coloring

section DegreeSequence

variable {V : Type*}

/-- The non-decreasing degree sequence $d_1 \le \dots \le d_n$ of a finite simple graph `G` as a
sorted list of length `Fintype.card V`. -/
def degreeSeq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : List ℕ :=
  ((Finset.univ : Finset V).val.map fun v ↦ G.degree v).sort (· ≤ ·)

/-- The length of `degreeSeq G` equals `Fintype.card V`. -/
@[simp]
theorem degreeSeq_length [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (degreeSeq G).length = Fintype.card V := by
  simp [degreeSeq]

/-- The entries of `degreeSeq G` are ordered non-decreasingly. -/
theorem degreeSeq_pairwise_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (degreeSeq G).Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort _ _

/-- Index-bound helper: if `1 ≤ j` and `j ≤ Fintype.card V`, then `j - 1 < (degreeSeq G).length`. -/
theorem sub_one_lt_degreeSeq_length [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ Fintype.card V) :
    j - 1 < (degreeSeq G).length := by
  rw [degreeSeq_length]
  omega

/-- Monotonicity of `degreeSeq G`: if `a ≤ b` and `hb : b < (degreeSeq G).length`, then
`(degreeSeq G)[a] ≤ (degreeSeq G)[b]`. -/
theorem degreeSeq_mono [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : ℕ} (hab : a ≤ b) (hb : b < (degreeSeq G).length) :
    (degreeSeq G)[a]'(lt_of_le_of_lt hab hb) ≤ (degreeSeq G)[b]'hb := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp (degreeSeq_pairwise_le G) a b (lt_of_lt_of_le hlt hb.le)
      hb hlt

private lemma list_eq_of_perm_of_pairwise :
    ∀ {l₁ l₂ : List ℕ}, l₁.Perm l₂ → l₁.Pairwise (· ≤ ·) → l₂.Pairwise (· ≤ ·) → l₁ = l₂
  | [], l₂, hp, _, _ => (List.perm_nil.mp hp.symm).symm
  | a :: t₁, [], hp, _, _ => absurd hp (by simp)
  | a :: t₁, b :: t₂, hp, hs₁, hs₂ => by
    rw [List.pairwise_cons] at hs₁ hs₂
    have hab : a = b := by
      have ha_mem : a ∈ b :: t₂ := hp.subset List.mem_cons_self
      have hb_mem : b ∈ a :: t₁ := hp.symm.subset List.mem_cons_self
      have hab1 : b ≤ a := by
        rcases List.mem_cons.mp ha_mem with rfl | hmem
        · exact le_rfl
        · exact hs₂.1 a hmem
      have hab2 : a ≤ b := by
        rcases List.mem_cons.mp hb_mem with rfl | hmem
        · exact le_rfl
        · exact hs₁.1 b hmem
      exact le_antisymm hab2 hab1
    subst hab
    exact congrArg (List.cons a)
      (list_eq_of_perm_of_pairwise (List.Perm.cons_inv hp) hs₁.2 hs₂.2)

/-- Every finite graph admits an enumeration `σ : Fin (Fintype.card V) ≃ V` in non-decreasing
order of degree realizing `degreeSeq G`. -/
theorem exists_equiv_degreeSeq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ σ : Fin (Fintype.card V) ≃ V,
      Monotone (fun i ↦ G.degree (σ i)) ∧
      ∀ (i : Fin (Fintype.card V)),
        (degreeSeq G)[i.val]'(by rw [degreeSeq_length]; exact i.isLt) = G.degree (σ i) := by
  let e₀ : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let π : Equiv.Perm (Fin (Fintype.card V)) := Tuple.sort (fun i ↦ G.degree (e₀ i))
  let σ : Fin (Fintype.card V) ≃ V := π.trans e₀
  have hmono : Monotone (fun i ↦ G.degree (σ i)) := Tuple.monotone_sort (fun i ↦ G.degree (e₀ i))
  have hperm : (List.ofFn (fun i ↦ G.degree (σ i))).Perm (degreeSeq G) := by
    rw [← Multiset.coe_eq_coe]
    have h1 : (List.ofFn (fun i ↦ G.degree (σ i)) : Multiset ℕ) =
        (Finset.univ : Finset (Fin (Fintype.card V))).val.map (fun i ↦ G.degree (σ i)) := by
      rw [← Fin.univ_val_map]
    have h2 : (degreeSeq G : Multiset ℕ) =
        ((Finset.univ : Finset V).val.map fun v ↦ G.degree v) :=
      Multiset.sort_eq _ _
    rw [h1, h2]
    have huniv : (Finset.univ : Finset V).val =
        (Finset.univ : Finset (Fin (Fintype.card V))).val.map σ :=
      congrArg Finset.val (Finset.map_univ_equiv σ).symm
    rw [huniv, Multiset.map_map]
    rfl
  have hpair_fn : (List.ofFn (fun i ↦ G.degree (σ i))).Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_ofFn, List.getElem_ofFn] at hi hj ⊢
    exact hmono (Fin.mk_le_mk.mpr hij.le)
  have hl_eq : List.ofFn (fun i ↦ G.degree (σ i)) = degreeSeq G :=
    list_eq_of_perm_of_pairwise hperm hpair_fn (degreeSeq_pairwise_le G)
  refine ⟨σ, hmono, fun i ↦ ?_⟩
  have hget : (List.ofFn (fun k ↦ G.degree (σ k)))[i.val]'(by simp) = G.degree (σ i) := by simp
  simpa [hl_eq] using hget

/-- For `1 ≤ j ≤ Fintype.card V`, there exists a vertex subset `U` of size `j` whose vertices all
have degree at most `d_j`. -/
theorem exists_finset_card_eq_and_degree_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ Fintype.card V) :
    ∃ U : Finset V, #U = j ∧
      ∀ u ∈ U, G.degree u ≤ (degreeSeq G)[j - 1]'(sub_one_lt_degreeSeq_length G hj1 hjn) := by
  obtain ⟨σ, hmono, hseq⟩ := exists_equiv_degreeSeq G
  let idxSet : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun i ↦ i.val < j
  let U : Finset V := idxSet.map σ.toEmbedding
  have hcard : #U = j := by
    rw [card_map]
    have hbij : idxSet = (Finset.range j).attach.map
        ⟨fun x ↦ ⟨x.1, lt_of_lt_of_le (mem_range.mp x.2) hjn⟩,
          fun a b h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
      ext i
      simp only [idxSet, mem_filter, mem_univ, true_and, mem_map, mem_attach, Subtype.exists,
        mem_range]
      exact ⟨fun hi ↦ ⟨i.val, hi, rfl⟩, fun ⟨a, ha, hia⟩ ↦ hia ▸ ha⟩
    rw [hbij, card_map, card_attach, card_range]
  refine ⟨U, hcard, fun u hu ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := mem_map.mp hu
  have hilt : i.val < j := (mem_filter.mp hi).2
  have hle : i ≤ ⟨j - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
  rw [hseq ⟨j - 1, by omega⟩]
  exact hmono hle

/-- For `1 ≤ j ≤ Fintype.card V`, there exists a vertex subset `W` of size `Fintype.card V + 1 - j`
whose vertices all have degree at least `d_j`. -/
theorem exists_finset_card_eq_and_degree_ge [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ Fintype.card V) :
    ∃ W : Finset V, #W = Fintype.card V + 1 - j ∧
      ∀ w ∈ W, (degreeSeq G)[j - 1]'(sub_one_lt_degreeSeq_length G hj1 hjn) ≤ G.degree w := by
  obtain ⟨σ, hmono, hseq⟩ := exists_equiv_degreeSeq G
  let idxSet : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun i ↦ j - 1 ≤ i.val
  let W : Finset V := idxSet.map σ.toEmbedding
  have hcomp : idxSet = Finset.univ \ (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
      i.val < j - 1) := by
    ext i; simp [idxSet, not_lt]
  have hcard_lt : #(Finset.univ.filter fun i : Fin (Fintype.card V) ↦ i.val < j - 1) = j - 1 := by
    have hbij : (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ i.val < j - 1) =
        (Finset.range (j - 1)).attach.map
          ⟨fun x ↦ ⟨x.1, lt_of_lt_of_le (mem_range.mp x.2) (by omega)⟩,
            fun a b h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_map, mem_attach, Subtype.exists, mem_range]
      exact ⟨fun hi ↦ ⟨i.val, hi, rfl⟩, fun ⟨a, ha, hia⟩ ↦ hia ▸ ha⟩
    rw [hbij, card_map, card_attach, card_range]
  have hcard : #W = Fintype.card V + 1 - j := by
    rw [card_map, hcomp, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      hcard_lt]
    omega
  refine ⟨W, hcard, fun w hw ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := mem_map.mp hw
  have hige : j - 1 ≤ i.val := (mem_filter.mp hi).2
  have hle : (⟨j - 1, by omega⟩ : Fin (Fintype.card V)) ≤ i := Fin.mk_le_mk.mpr hige
  rw [hseq ⟨j - 1, by omega⟩]
  exact hmono hle

/-- If `u ∈ U` maximizes `G.degree` on a nonempty finset `U`, then `d_{|U|} ≤ G.degree u`. -/
theorem degreeSeq_card_le_of_max_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} {u : V} (hu : u ∈ U) (hmax : ∀ x ∈ U, G.degree x ≤ G.degree u) :
    (degreeSeq G)[#U - 1]'(sub_one_lt_degreeSeq_length G (card_pos.mpr ⟨u, hu⟩) (card_le_univ U)) ≤
      G.degree u := by
  classical
  have hj1 : 1 ≤ #U := card_pos.mpr ⟨u, hu⟩
  have hjn : #U ≤ Fintype.card V := card_le_univ U
  obtain ⟨W, hW_card, hW_ge⟩ := exists_finset_card_eq_and_degree_ge G hj1 hjn
  have hnot_disj : ¬ Disjoint U W := by
    intro hdisj
    have hle : #(U ∪ W) ≤ Fintype.card V := card_le_univ _
    rw [card_union_of_disjoint hdisj, hW_card] at hle
    omega
  obtain ⟨x, hxU, hxW⟩ := not_disjoint_iff.mp hnot_disj
  exact (hW_ge x hxW).trans (hmax x hxU)

/-- Every finset `U` of size `#U ≥ j ≥ 1` contains a vertex `u ∈ U` with `d_j ≤ G.degree u`. -/
theorem exists_mem_degree_ge_degreeSeq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} {j : ℕ} (hj1 : 1 ≤ j) (hjU : j ≤ #U) :
    ∃ u ∈ U, (degreeSeq G)[j - 1]'(sub_one_lt_degreeSeq_length G hj1
      (hjU.trans (card_le_univ U))) ≤ G.degree u := by
  have hUne : U.Nonempty := card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one (hj1.trans hjU))
  obtain ⟨u, hu, hmax⟩ := exists_max_image U (fun x ↦ G.degree x) hUne
  refine ⟨u, hu, (degreeSeq_mono G (by omega)
    (sub_one_lt_degreeSeq_length G (card_pos.mpr hUne) (card_le_univ U))).trans ?_⟩
  exact degreeSeq_card_le_of_max_degree G hu hmax

/-- Lower-bounding `d_j`: if `W : Finset V` has `#W ≥ Fintype.card V + 1 - j` and every `w ∈ W`
satisfies `t ≤ G.degree w`, then `t ≤ d_j`. -/
theorem le_degreeSeq_of_card_ge [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W : Finset V} {j t : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ Fintype.card V)
    (hW : Fintype.card V + 1 - j ≤ #W) (ht : ∀ w ∈ W, t ≤ G.degree w) :
    t ≤ (degreeSeq G)[j - 1]'(sub_one_lt_degreeSeq_length G hj1 hjn) := by
  classical
  obtain ⟨U, hU_card, hU_le⟩ := exists_finset_card_eq_and_degree_le G hj1 hjn
  have hnot_disj : ¬ Disjoint U W := by
    intro hdisj
    have hle : #(U ∪ W) ≤ Fintype.card V := card_le_univ _
    rw [card_union_of_disjoint hdisj, hU_card] at hle
    omega
  obtain ⟨x, hxU, hxW⟩ := not_disjoint_iff.mp hnot_disj
  exact (ht x hxW).trans (hU_le x hxU)

/-- Strict real lower-bounding of `d_j`: if `W : Finset V` has `#W ≥ Fintype.card V + 1 - j` and
every `w ∈ W` satisfies `t < (G.degree w : ℝ)`, then `t < (d_j : ℝ)`. -/
theorem lt_degreeSeq_of_card_ge_real [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W : Finset V} {j : ℕ} {t : ℝ} (hj1 : 1 ≤ j) (hjn : j ≤ Fintype.card V)
    (hW : Fintype.card V + 1 - j ≤ #W) (ht : ∀ w ∈ W, t < (G.degree w : ℝ)) :
    t < ((degreeSeq G)[j - 1]'(sub_one_lt_degreeSeq_length G hj1 hjn) : ℝ) := by
  classical
  obtain ⟨U, hU_card, hU_le⟩ := exists_finset_card_eq_and_degree_le G hj1 hjn
  have hnot_disj : ¬ Disjoint U W := by
    intro hdisj
    have hle : #(U ∪ W) ≤ Fintype.card V := card_le_univ _
    rw [card_union_of_disjoint hdisj, hU_card] at hle
    omega
  obtain ⟨x, hxU, hxW⟩ := not_disjoint_iff.mp hnot_disj
  exact (ht x hxW).trans_le (by exact_mod_cast hU_le x hxU)

/-- Upper-bounding `d_j`: if `U : Finset V` has `j ≤ #U` and every `u ∈ U` satisfies
`G.degree u ≤ t`, then `d_j ≤ t`. -/
theorem degreeSeq_le_of_card_ge [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} {j t : ℕ} (hj1 : 1 ≤ j) (hjU : j ≤ #U)
    (ht : ∀ u ∈ U, G.degree u ≤ t) :
    (degreeSeq G)[j - 1]'(sub_one_lt_degreeSeq_length G hj1 (hjU.trans (card_le_univ U))) ≤ t := by
  obtain ⟨u, hu, hge⟩ := exists_mem_degree_ge_degreeSeq G hj1 hjU
  exact hge.trans (ht u hu)

/-- The first entry `d_1` of `degreeSeq G` equals `G.minDegree` on any nonempty graph. -/
theorem degreeSeq_zero_eq_minDegree [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (degreeSeq G)[0]'(by rw [degreeSeq_length]; exact Fintype.card_pos) = G.minDegree := by
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  apply le_antisymm
  · obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    obtain ⟨w, hw⟩ := exists_mem_degree_ge_degreeSeq G (U := {v}) le_rfl (by simp)
    rw [mem_singleton] at hw
    rcases hw with ⟨rfl, hwge⟩
    exact hwge.trans hv.symm.le
  · obtain ⟨U, hU_card, hU_le⟩ := exists_finset_card_eq_and_degree_le G le_rfl hpos
    obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < #U)
    exact (G.minDegree_le_degree u).trans (hU_le u hu)

end DegreeSequence

section Conditions

variable {V : Type*}

/-- Index-bound helper: if `(j : ℝ) < n / 4`, then `j ≤ n`. -/
theorem le_of_lt_div_four {n j : ℕ} (hj4 : (j : ℝ) < (n : ℝ) / 4) : j ≤ n := by
  have h1 : (j : ℝ) < (n : ℝ) := by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  exact le_of_lt (by exact_mod_cast h1)

/-- A graph `G` on `n = Fintype.card V` vertices satisfies the `(n, γ)`-Pósa condition if its
degree sequence $d_1 \le \dots \le d_n$ satisfies $d_j > j + (1/2 + \gamma) n$ for all
$1 \le j < n / 4$. -/
def IsPosa [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ) : Prop :=
  ∀ (j : ℕ) (hj1 : 1 ≤ j) (hj4 : (j : ℝ) < (Fintype.card V : ℝ) / 4),
    (j : ℝ) + (1 / 2 + γ) * (Fintype.card V : ℝ) <
      ((degreeSeq G)[j - 1]'(sub_one_lt_degreeSeq_length G hj1 (le_of_lt_div_four hj4)) : ℝ)

/-- Unfolded characterization of `IsPosa G γ`. -/
theorem isPosa_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {γ : ℝ} :
    IsPosa G γ ↔
      ∀ (j : ℕ) (hj1 : 1 ≤ j) (hj4 : (j : ℝ) < (Fintype.card V : ℝ) / 4),
        (j : ℝ) + (1 / 2 + γ) * (Fintype.card V : ℝ) <
          ((degreeSeq G)[j - 1]'(sub_one_lt_degreeSeq_length G hj1
            (le_of_lt_div_four hj4)) : ℝ) :=
  Iff.rfl

/-- Downward monotonicity of `IsPosa G γ` in the parameter `γ`. -/
theorem IsPosa.mono [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {γ γ' : ℝ}
    (h : IsPosa G γ) (hle : γ' ≤ γ) : IsPosa G γ' := by
  intro j hj1 hj4
  have h1 := h j hj1 hj4
  have hn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- A graph `G` on `n = Fintype.card V` vertices satisfies the `(n, γ)`-Ore condition if
`G.degree u + G.degree v ≥ (4/3 + γ) * n` holds for all distinct non-adjacent `u, v : V`. -/
def IsOre [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ) : Prop :=
  ∀ u v : V, u ≠ v → ¬ G.Adj u v →
    (4 / 3 + γ) * (Fintype.card V : ℝ) ≤ (G.degree u : ℝ) + (G.degree v : ℝ)

/-- Unfolded characterization of `IsOre G γ`. -/
theorem isOre_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {γ : ℝ} :
    IsOre G γ ↔
      ∀ u v : V, u ≠ v → ¬ G.Adj u v →
        (4 / 3 + γ) * (Fintype.card V : ℝ) ≤ (G.degree u : ℝ) + (G.degree v : ℝ) :=
  Iff.rfl

/-- Downward monotonicity of `IsOre G γ` in the parameter `γ`. -/
theorem IsOre.mono [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {γ γ' : ℝ}
    (h : IsOre G γ) (hle : γ' ≤ γ) : IsOre G γ' := by
  intro u v hne hadj
  have h1 := h u v hne hadj
  have hn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- The exact two-cycle Pósa conjecture (Arras 2023): there exists `n₀` such that every
2-edge-coloured graph `G` on `n ≥ n₀` vertices with `IsPosa G 0` ($d_j > j + n/2$ for all
$1 \le j < n/4$) can be partitioned into two distinctly coloured monochromatic cycles. -/
def PosaTwoCycleConjecture.{u} : Prop :=
  ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (c : TwoEdgeColoring G),
      IsPosa G 0 →
      ∃ C₀ C₁ : Finset V,
        IsMonoCycle G c 0 C₀ ∧ IsMonoCycle G c 1 C₁ ∧ Disjoint C₀ C₁ ∧ C₀ ∪ C₁ = Finset.univ

/-- Unfolded characterization of `PosaTwoCycleConjecture`. -/
theorem posaTwoCycleConjecture_iff.{u} :
    PosaTwoCycleConjecture.{u} ↔
      ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
        ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (c : TwoEdgeColoring G),
          IsPosa G 0 →
          ∃ C₀ C₁ : Finset V,
            IsMonoCycle G c 0 C₀ ∧ IsMonoCycle G c 1 C₁ ∧
              Disjoint C₀ C₁ ∧ C₀ ∪ C₁ = Finset.univ :=
  Iff.rfl

/-- The exact three-cycle Ore conjecture (Arras 2023): there exists `n₀` such that every
2-edge-coloured graph `G` on `n ≥ n₀` vertices with `IsOre G 0`
($\deg_G(u) + \deg_G(v) \ge 4n/3$ for all $uv \notin E(G)$) can be partitioned into three
monochromatic cycles. -/
def OreThreeCycleConjecture.{u} : Prop :=
  ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (c : TwoEdgeColoring G),
      IsOre G 0 →
      ∃ (col : Fin 3 → Fin 2) (C : Fin 3 → Finset V),
        (∀ k, IsMonoCycle G c (col k) (C k)) ∧
        Pairwise (fun k₁ k₂ ↦ Disjoint (C k₁) (C k₂)) ∧
        Finset.univ.biUnion C = Finset.univ

/-- Unfolded characterization of `OreThreeCycleConjecture`. -/
theorem oreThreeCycleConjecture_iff.{u} :
    OreThreeCycleConjecture.{u} ↔
      ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
        ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (c : TwoEdgeColoring G),
          IsOre G 0 →
          ∃ (col : Fin 3 → Fin 2) (C : Fin 3 → Finset V),
            (∀ k, IsMonoCycle G c (col k) (C k)) ∧
            Pairwise (fun k₁ k₂ ↦ Disjoint (C k₁) (C k₂)) ∧
            Finset.univ.biUnion C = Finset.univ :=
  Iff.rfl

end Conditions

section TransferAndConsequences

private def colorGraphIso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G ≃g G') {c : TwoEdgeColoring G} {c' : TwoEdgeColoring G'}
    (hc : ∀ e : G.edgeSet, c' (f.mapEdgeSet e) = c e) (i : Fin 2) :
    colorGraph G c i ≃g colorGraph G' c' i where
  toEquiv := f.toEquiv
  map_rel_iff' := by
    intro u v
    simp only [colorGraph_adj]
    constructor
    · rintro ⟨h', hc'⟩
      have h : G.Adj u v := f.map_adj_iff.mp h'
      refine ⟨h, ?_⟩
      rw [← hc ⟨s(u, v), G.mem_edgeSet.mpr h⟩]
      convert hc' using 2
      exact Subtype.ext rfl
    · rintro ⟨h, hci⟩
      have h' : G'.Adj (f u) (f v) := f.map_adj_iff.mpr h
      refine ⟨h', ?_⟩
      rw [← hc ⟨s(u, v), G.mem_edgeSet.mpr h⟩] at hci
      convert hci using 2
      exact Subtype.ext rfl

private theorem isGeneralizedCycle_map_iso_fwd {V W : Type*} {H : SimpleGraph V}
    {H' : SimpleGraph W} (φ : H ≃g H') {C : Finset V} (hC : H.IsGeneralizedCycle C) :
    H'.IsGeneralizedCycle (C.map φ.toEquiv.toEmbedding) := by
  rcases hC with rfl | ⟨v, rfl⟩ | ⟨u, v, hadj, hS⟩ | ⟨u, w, hw, hS⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨φ v, Finset.map_singleton _ v⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨φ u, φ v, φ.map_rel_iff.mpr hadj, ?_⟩))
    rw [Finset.coe_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv, hS]
    ext x
    simp
  · refine Or.inr (Or.inr (Or.inr ⟨φ u, w.map φ.toHom, ?_, ?_⟩))
    · exact (SimpleGraph.Walk.isCycle_map_iff_of_injective φ.injective).mpr hw
    · rw [Finset.coe_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv, hS]
      ext x
      simp [SimpleGraph.Walk.support_map]

/-- Monochromatic generalized cycles are invariant under colour-preserving graph isomorphisms. -/
theorem isMonoCycle_map_equiv {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G ≃g G') {c : TwoEdgeColoring G} {c' : TwoEdgeColoring G'}
    (hc : ∀ e : G.edgeSet, c' (f.mapEdgeSet e) = c e) {i : Fin 2} {C : Finset V} :
    IsMonoCycle G' c' i (C.map f.toEquiv.toEmbedding) ↔ IsMonoCycle G c i C := by
  let φ : colorGraph G c i ≃g colorGraph G' c' i := colorGraphIso f hc i
  refine ⟨fun hC' ↦ ?_, fun hC ↦ isGeneralizedCycle_map_iso_fwd φ hC⟩
  have hmap : (C.map f.toEquiv.toEmbedding).map φ.symm.toEquiv.toEmbedding = C := by
    have hsymm : φ.symm.toEquiv = f.symm.toEquiv := rfl
    rw [hsymm, Finset.map_map]
    ext x
    simp
  rw [← hmap]
  exact isGeneralizedCycle_map_iso_fwd φ.symm hC'

private theorem degree_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (f : G ≃g G') (v : V) :
    G'.degree (f v) = G.degree v := by
  rw [← G.card_neighborSet_eq_degree, ← G'.card_neighborSet_eq_degree]
  exact Fintype.card_congr (f.mapNeighborSet v).symm

private theorem degreeSeq_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (f : G ≃g G') :
    degreeSeq G' = degreeSeq G := by
  unfold degreeSeq
  congr 1
  have huniv : (Finset.univ : Finset W).val = (Finset.univ : Finset V).val.map f.toEquiv :=
    congrArg Finset.val (Finset.map_univ_equiv f.toEquiv).symm
  rw [huniv, Multiset.map_map]
  refine Multiset.map_congr rfl fun v _ ↦ ?_
  exact degree_eq_of_iso f v

/-- The `(n, γ)`-Pósa condition is invariant under graph isomorphism. -/
theorem isPosa_of_equiv {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (f : G ≃g G') {γ : ℝ} (h : IsPosa G γ) : IsPosa G' γ := by
  rw [isPosa_iff] at h ⊢
  intro j hj1 hj4
  have hcard : Fintype.card W = Fintype.card V := f.card_eq.symm
  have hj4' : (j : ℝ) < (Fintype.card V : ℝ) / 4 := by
    simpa [hcard] using hj4
  have hseq := h j hj1 hj4'
  have hdeg : degreeSeq G' = degreeSeq G := degreeSeq_eq_of_iso f
  simpa [hcard, hdeg] using hseq

/-- The `(n, γ)`-Ore condition is invariant under graph isomorphism. -/
theorem isOre_of_equiv {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (f : G ≃g G') {γ : ℝ} (h : IsOre G γ) : IsOre G' γ := by
  rw [isOre_iff] at h ⊢
  intro u v hne hnadj
  have hcard : Fintype.card W = Fintype.card V := f.card_eq.symm
  have hne' : f.symm u ≠ f.symm v := fun heq ↦ hne (f.symm.injective heq)
  have hnadj' : ¬ G.Adj (f.symm u) (f.symm v) := fun hadj ↦
    hnadj (by simpa [RelIso.apply_symm_apply] using f.map_rel_iff.mpr hadj)
  have hsum := h (f.symm u) (f.symm v) hne' hnadj'
  have hdu : G'.degree u = G.degree (f.symm u) := by
    rw [← degree_eq_of_iso f (f.symm u), RelIso.apply_symm_apply]
  have hdv : G'.degree v = G.degree (f.symm v) := by
    rw [← degree_eq_of_iso f (f.symm v), RelIso.apply_symm_apply]
  rw [hcard, hdu, hdv]
  exact hsum

/-- `PosaTwoCycleConjecture` transfers from `Type` (`Type 0`) to any universe `Type u`. -/
theorem posaTwoCycleConjecture_of_zero.{u} (h : PosaTwoCycleConjecture.{0}) :
    PosaTwoCycleConjecture.{u} := by
  obtain ⟨n₀, hn₀⟩ := posaTwoCycleConjecture_iff.mp h
  refine posaTwoCycleConjecture_iff.mpr ⟨n₀, fun V _ _ hn G _ c hPosa ↦ ?_⟩
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e
  let φ : G' ≃g G := SimpleGraph.Iso.comap e G
  let c' : TwoEdgeColoring G' := fun edge ↦ c (φ.mapEdgeSet edge)
  have hPosa' : IsPosa G' 0 := isPosa_of_equiv φ.symm hPosa
  obtain ⟨C₀', C₁', hC₀', hC₁', hdisj', hcov'⟩ :=
    hn₀ (Fin (Fintype.card V)) (by simpa using hn) G' c' hPosa'
  refine ⟨C₀'.map φ.toEquiv.toEmbedding, C₁'.map φ.toEquiv.toEmbedding, ?_, ?_, ?_, ?_⟩
  · exact (isMonoCycle_map_equiv φ (fun _ ↦ rfl)).mpr hC₀'
  · exact (isMonoCycle_map_equiv φ (fun _ ↦ rfl)).mpr hC₁'
  · rw [Finset.disjoint_left]
    rintro _ h1 h2
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp h1
    obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp h2
    rw [Equiv.coe_toEmbedding] at hyx
    have hxy : y = x := φ.toEquiv.injective hyx
    subst hxy
    exact Finset.disjoint_left.mp hdisj' hx hy
  · rw [← Finset.map_union, hcov', Finset.map_univ_equiv]

/-- `OreThreeCycleConjecture` transfers from `Type` (`Type 0`) to any universe `Type u`. -/
theorem oreThreeCycleConjecture_of_zero.{u} (h : OreThreeCycleConjecture.{0}) :
    OreThreeCycleConjecture.{u} := by
  obtain ⟨n₀, hn₀⟩ := oreThreeCycleConjecture_iff.mp h
  refine oreThreeCycleConjecture_iff.mpr ⟨n₀, fun V _ _ hn G _ c hOre ↦ ?_⟩
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e
  let φ : G' ≃g G := SimpleGraph.Iso.comap e G
  let c' : TwoEdgeColoring G' := fun edge ↦ c (φ.mapEdgeSet edge)
  have hOre' : IsOre G' 0 := isOre_of_equiv φ.symm hOre
  obtain ⟨col, C', hC', hdisj', hcov'⟩ :=
    hn₀ (Fin (Fintype.card V)) (by simpa using hn) G' c' hOre'
  refine ⟨col, fun k ↦ (C' k).map φ.toEquiv.toEmbedding, ?_, ?_, ?_⟩
  · intro k
    exact (isMonoCycle_map_equiv φ (fun _ ↦ rfl)).mpr (hC' k)
  · intro k₁ k₂ hne
    rw [Finset.disjoint_left]
    rintro _ h1 h2
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp h1
    obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp h2
    rw [Equiv.coe_toEmbedding] at hyx
    have hxy : y = x := φ.toEquiv.injective hyx
    subst hxy
    exact Finset.disjoint_left.mp (hdisj' hne) hx hy
  · ext w
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding, iff_true]
    have hmem : φ.symm w ∈ Finset.univ.biUnion C' := by
      rw [hcov']
      exact Finset.mem_univ _
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hmem
    exact ⟨k, φ.symm w, hk, φ.apply_symm_apply w⟩

/-- The exact two-cycle Pósa conjecture implies its approximate version: for every `β > 0`,
every sufficiently large 2-edge-coloured graph satisfying `IsPosa G β` admits two disjoint
monochromatic cycles of colours `0` and `1` covering at least `(1 - β) * n` vertices. -/
theorem posaTwoCycleConjecture_implies_approx.{u} (h : PosaTwoCycleConjecture.{u}) :
    ∀ {β : ℝ}, 0 < β → ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V],
      n₀ ≤ Fintype.card V → ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (c : TwoEdgeColoring G),
        IsPosa G β →
        ∃ C₀ C₁ : Finset V,
          IsMonoCycle G c 0 C₀ ∧ IsMonoCycle G c 1 C₁ ∧ Disjoint C₀ C₁ ∧
            (1 - β) * (Fintype.card V : ℝ) ≤ ((#C₀ + #C₁ : ℕ) : ℝ) := by
  intro β hβ
  obtain ⟨n₀, hn₀⟩ := posaTwoCycleConjecture_iff.mp h
  refine ⟨n₀, fun V _ _ hn G _ c hPosa ↦ ?_⟩
  obtain ⟨C₀, C₁, hC₀, hC₁, hdisj, hcov⟩ := hn₀ V hn G c (hPosa.mono (le_of_lt hβ))
  refine ⟨C₀, C₁, hC₀, hC₁, hdisj, ?_⟩
  have hsum : #C₀ + #C₁ = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hcov, Finset.card_univ]
  have hn_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := by positivity
  rw [hsum]
  nlinarith

/-- The exact three-cycle Ore conjecture implies its approximate version: for every `β > 0`,
every sufficiently large 2-edge-coloured graph satisfying `IsOre G β` admits three pairwise
vertex-disjoint monochromatic cycles covering at least `(1 - β) * n` vertices. -/
theorem oreThreeCycleConjecture_implies_approx.{u} (h : OreThreeCycleConjecture.{u}) :
    ∀ {β : ℝ}, 0 < β → ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V],
      n₀ ≤ Fintype.card V → ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (c : TwoEdgeColoring G),
        IsOre G β →
        ∃ (col : Fin 3 → Fin 2) (C : Fin 3 → Finset V),
          (∀ k, IsMonoCycle G c (col k) (C k)) ∧
          Pairwise (fun k₁ k₂ ↦ Disjoint (C k₁) (C k₂)) ∧
          (1 - β) * (Fintype.card V : ℝ) ≤ ((∑ k : Fin 3, #(C k) : ℕ) : ℝ) := by
  intro β hβ
  obtain ⟨n₀, hn₀⟩ := oreThreeCycleConjecture_iff.mp h
  refine ⟨n₀, fun V _ _ hn G _ c hOre ↦ ?_⟩
  obtain ⟨col, C, hC, hdisj, hcov⟩ := hn₀ V hn G c (hOre.mono (le_of_lt hβ))
  refine ⟨col, C, hC, hdisj, ?_⟩
  have hsum : ∑ k : Fin 3, #(C k) = Fintype.card V := by
    rw [← Finset.card_biUnion (fun k₁ _ k₂ _ hne ↦ hdisj hne), hcov, Finset.card_univ]
  have hn_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := by positivity
  rw [hsum]
  nlinarith

end TransferAndConsequences

section Witnesses

private def k7MinusEdge : SimpleGraph (Fin 7) where
  Adj u v := u ≠ v ∧ ¬ (u = 0 ∧ v = 1) ∧ ¬ (u = 1 ∧ v = 0)
  symm := ⟨fun _ _ ⟨hne, h01, h10⟩ ↦
    ⟨hne.symm, fun ⟨h1, h0⟩ ↦ h10 ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ h01 ⟨h1, h0⟩⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private instance instDecidableRelK7MinusEdge : DecidableRel k7MinusEdge.Adj :=
  fun u v ↦ inferInstanceAs <| Decidable (u ≠ v ∧ ¬ (u = 0 ∧ v = 1) ∧ ¬ (u = 1 ∧ v = 0))

private def k7MinusEdgeColoring : TwoEdgeColoring k7MinusEdge :=
  fun e ↦ if e.1 = s(2, 3) ∨ e.1 = s(3, 4) ∨ e.1 = s(4, 2) then 0 else 1

private theorem k7MinusEdge_neighborFinset_zero :
    k7MinusEdge.neighborFinset 0 = (Finset.univ : Finset (Fin 7)) \ {0, 1} := by
  ext w
  rw [SimpleGraph.mem_neighborFinset]
  fin_cases w <;> simp [k7MinusEdge]

private theorem k7MinusEdge_neighborFinset_one :
    k7MinusEdge.neighborFinset 1 = (Finset.univ : Finset (Fin 7)) \ {0, 1} := by
  ext w
  rw [SimpleGraph.mem_neighborFinset]
  fin_cases w <;> simp [k7MinusEdge]

private theorem k7MinusEdge_degree_zero : k7MinusEdge.degree 0 = 5 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, k7MinusEdge_neighborFinset_zero]
  decide

private theorem k7MinusEdge_degree_one : k7MinusEdge.degree 1 = 5 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, k7MinusEdge_neighborFinset_one]
  decide

private theorem k7MinusEdge_five_le_degree (v : Fin 7) : 5 ≤ k7MinusEdge.degree v := by
  by_cases hv0 : v = 0
  · subst hv0; rw [k7MinusEdge_degree_zero]
  by_cases hv1 : v = 1
  · subst hv1; rw [k7MinusEdge_degree_one]
  have hsub : (Finset.univ : Finset (Fin 7)).erase v ⊆ k7MinusEdge.neighborFinset v := by
    intro w hw
    rw [Finset.mem_erase] at hw
    rw [SimpleGraph.mem_neighborFinset]
    refine ⟨hw.1.symm, fun h01 ↦ hv0 h01.1, fun h10 ↦ hv1 h10.1⟩
  have h5 : 5 ≤ #((Finset.univ : Finset (Fin 7)).erase v) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact h5.trans (Finset.card_le_card hsub)

example :
    IsPosa k7MinusEdge (1 / 20) ∧
    IsOre k7MinusEdge (1 / 12) ∧
    ¬ IsOre k7MinusEdge 1 ∧
    IsMonoCycle k7MinusEdge k7MinusEdgeColoring 0 {2, 3, 4} ∧
    IsMonoCycle k7MinusEdge k7MinusEdgeColoring 1 {0, 5, 6} ∧
    ¬ IsMonoCycle k7MinusEdge k7MinusEdgeColoring 1 {2, 3, 4} := by
  have hposa : IsPosa k7MinusEdge (1 / 20) := by
    rw [isPosa_iff]
    intro j hj1 hj4
    have hcard7 : Fintype.card (Fin 7) = 7 := Fintype.card_fin 7
    have hj_lt : j < 2 := by
      have : (j : ℝ) < 2 := by
        rw [hcard7] at hj4
        linarith
      exact_mod_cast this
    have hj_eq : j = 1 := by omega
    have hseq_ge : 5 ≤ (degreeSeq k7MinusEdge)[j - 1]'(sub_one_lt_degreeSeq_length k7MinusEdge
        hj1 (le_of_lt_div_four hj4)) :=
      le_degreeSeq_of_card_ge k7MinusEdge hj1 (le_of_lt_div_four hj4)
        (by rw [Finset.card_univ, hcard7]; omega) (fun w _ ↦ k7MinusEdge_five_le_degree w)
    have hseq_real : (5 : ℝ) ≤
        ((degreeSeq k7MinusEdge)[j - 1]'(sub_one_lt_degreeSeq_length k7MinusEdge
          hj1 (le_of_lt_div_four hj4)) : ℝ) := by
      exact_mod_cast hseq_ge
    calc
      (j : ℝ) + (1 / 2 + 1 / 20) * (Fintype.card (Fin 7) : ℝ)
          = (1 : ℝ) + (1 / 2 + 1 / 20) * 7 := by rw [hj_eq, hcard7]; norm_num
      _ < 5 := by norm_num
      _ ≤ _ := hseq_real
  have hore : IsOre k7MinusEdge (1 / 12) := by
    rw [isOre_iff]
    intro u v hne hnadj
    have huv : (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
      fin_cases u <;> fin_cases v <;> simp_all [k7MinusEdge]
    have hdu : k7MinusEdge.degree u = 5 := by
      rcases huv with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact k7MinusEdge_degree_zero
      · exact k7MinusEdge_degree_one
    have hdv : k7MinusEdge.degree v = 5 := by
      rcases huv with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact k7MinusEdge_degree_one
      · exact k7MinusEdge_degree_zero
    rw [Fintype.card_fin, hdu, hdv]
    norm_num
  have hnot_ore : ¬ IsOre k7MinusEdge 1 := by
    rw [isOre_iff]
    intro h
    have hnadj : ¬ k7MinusEdge.Adj 0 1 := by decide
    have hsum := h 0 1 (by decide) hnadj
    rw [Fintype.card_fin, k7MinusEdge_degree_zero, k7MinusEdge_degree_one] at hsum
    norm_num at hsum
  have hcyc0 : IsMonoCycle k7MinusEdge k7MinusEdgeColoring 0 {2, 3, 4} := by
    rw [isMonoCycle_iff, SimpleGraph.isGeneralizedCycle_iff]
    refine Or.inr (Or.inr (Or.inr ?_))
    have h23 : (colorGraph k7MinusEdge k7MinusEdgeColoring 0).Adj 2 3 :=
      colorGraph_adj.mpr ⟨by decide, by simp [k7MinusEdgeColoring]⟩
    have h34 : (colorGraph k7MinusEdge k7MinusEdgeColoring 0).Adj 3 4 :=
      colorGraph_adj.mpr ⟨by decide, by simp [k7MinusEdgeColoring]⟩
    have h42 : (colorGraph k7MinusEdge k7MinusEdgeColoring 0).Adj 4 2 :=
      colorGraph_adj.mpr ⟨by decide, by simp [k7MinusEdgeColoring]⟩
    let w : (colorGraph k7MinusEdge k7MinusEdgeColoring 0).Walk 2 2 :=
      Walk.cons h23 (Walk.cons h34 (Walk.cons h42 Walk.nil))
    refine ⟨2, w, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isCycle_def]
      refine ⟨⟨by simp [w]⟩, by simp [w], by simp [w]⟩
    · ext x
      simp [w]
      tauto
  have hcyc1 : IsMonoCycle k7MinusEdge k7MinusEdgeColoring 1 {0, 5, 6} := by
    rw [isMonoCycle_iff, SimpleGraph.isGeneralizedCycle_iff]
    refine Or.inr (Or.inr (Or.inr ?_))
    have h05 : (colorGraph k7MinusEdge k7MinusEdgeColoring 1).Adj 0 5 :=
      colorGraph_adj.mpr ⟨by decide, by simp [k7MinusEdgeColoring]⟩
    have h56 : (colorGraph k7MinusEdge k7MinusEdgeColoring 1).Adj 5 6 :=
      colorGraph_adj.mpr ⟨by decide, by simp [k7MinusEdgeColoring]⟩
    have h60 : (colorGraph k7MinusEdge k7MinusEdgeColoring 1).Adj 6 0 :=
      colorGraph_adj.mpr ⟨by decide, by simp [k7MinusEdgeColoring]⟩
    let w : (colorGraph k7MinusEdge k7MinusEdgeColoring 1).Walk 0 0 :=
      Walk.cons h05 (Walk.cons h56 (Walk.cons h60 Walk.nil))
    refine ⟨0, w, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isCycle_def]
      refine ⟨⟨by simp [w]⟩, by simp [w], by simp [w]⟩
    · ext x
      simp [w]
      tauto
  have hnot_cyc1 : ¬ IsMonoCycle k7MinusEdge k7MinusEdgeColoring 1 {2, 3, 4} := by
    intro h
    rw [isMonoCycle_iff] at h
    have hindep :
        (colorGraph k7MinusEdge k7MinusEdgeColoring 1).IsIndepSet
          (({2, 3, 4} : Finset (Fin 7)) : Set (Fin 7)) := by
      intro a ha b hb hab hadj
      obtain ⟨_, hc⟩ := colorGraph_adj.mp hadj
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first | exact absurd rfl hab | simp [k7MinusEdgeColoring] at hc
    have hle := h.card_inter_indepSet_le_of_two_le_card hindep (by decide)
    simp at hle
  exact ⟨hposa, hore, hnot_ore, hcyc0, hcyc1, hnot_cyc1⟩

end Witnesses

end PaperLib.ExtremalGraphTheory
