module

public import PaperLib.Combinatorics.Grid.RectGrid
public import PaperLib.Optimization.Combinatorial.SpanningTree

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimum Manhattan Spanning Trees and Planar Degree Bounds

This module formalizes the Manhattan ($\ell_1$) distance metric on $\mathbb{Z} \times \mathbb{Z}$
and finite planar vertex sets (`manhattanDist`, `manhattanEdgeWeight`), minimum Manhattan spanning
trees (`IsMinManhattanSpanningTree`), and the sheared $\ell_\infty$ coordinate proof that every
finite injective planar point set admits a minimum Manhattan spanning tree of maximum degree at
most $4$ (`exists_minManhattanSpanningTree_degree_le_four`).

## Main definitions

- `PaperLib.Combinatorics.Grid.manhattanDist`: Manhattan ($\ell_1$) distance on
  $\mathbb{Z} \times \mathbb{Z}$.
- `PaperLib.Combinatorics.Grid.manhattanEdgeWeight`: induced symmetric Manhattan edge weights on
  `Sym2 V`.
- `PaperLib.Combinatorics.Grid.IsMinManhattanSpanningTree`: minimum Manhattan spanning tree
  predicate on the complete graph.

## Main results

- `PaperLib.Combinatorics.Grid.manhattanDist_self`,
  `PaperLib.Combinatorics.Grid.manhattanDist_eq_zero`,
  `PaperLib.Combinatorics.Grid.manhattanDist_comm`,
  `PaperLib.Combinatorics.Grid.manhattanDist_triangle`: metric axioms for `manhattanDist`.
- `PaperLib.Combinatorics.Grid.manhattanDist_fin_eq_rectGridDist`: exact agreement between
  `manhattanDist` and `Combinatorics.Grid.rectGridDist` on finite rectangular grids.
- `PaperLib.Combinatorics.Grid.manhattanEdgeWeight_mk`,
  `PaperLib.Combinatorics.Grid.isMinManhattanSpanningTree_iff`: evaluation and characterization
  lemmas.
- `PaperLib.Combinatorics.Grid.card_neighborFilter_eq_degree`: vertex degree formula for spanning
  subgraphs of the complete graph.
- `PaperLib.Combinatorics.Grid.exists_minManhattanSpanningTree_degree_le_four`: existence of a
  minimum Manhattan spanning tree with every vertex having degree at most $4$ for any injective
  planar embedding `pos : V → ℤ × ℤ`.

## References

* F. K. Hwang, *An $O(n \log n)$ algorithm for rectilinear minimal spanning trees*,
  J. Assoc. Comput. Mach. **26** (1979), no. 2, 177–182, doi:10.1145/322123.322124.
* G. Robins and J. S. Salowe, *Low-degree minimum spanning trees*,
  Discrete Comput. Geom. **14** (1995), no. 2, 151–165, doi:10.1007/bf02570700.
* B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*, 5th ed.,
  Algorithms and Combinatorics **21**, Springer, 2012, doi:10.1007/978-3-642-24488-9.
-/

public section

open scoped BigOperators

namespace PaperLib.Combinatorics.Grid

open _root_.Combinatorics.Grid

section ManhattanMetric

/-- The Manhattan ($\ell_1$) distance $|p_1 - q_1| + |p_2 - q_2|$ between two integer grid
points $p, q \in \mathbb{Z} \times \mathbb{Z}$. -/
@[expose] def manhattanDist (p q : ℤ × ℤ) : ℕ :=
  (p.1 - q.1).natAbs + (p.2 - q.2).natAbs

/-- Reflexivity of `PaperLib.Combinatorics.Grid.manhattanDist`. -/
@[simp, grind =]
lemma manhattanDist_self (p : ℤ × ℤ) : manhattanDist p p = 0 := by
  simp [manhattanDist]

/-- Two points in $\mathbb{Z} \times \mathbb{Z}$ have Manhattan distance $0$ iff they coincide. -/
@[simp, grind =]
lemma manhattanDist_eq_zero {p q : ℤ × ℤ} : manhattanDist p q = 0 ↔ p = q := by
  dsimp only [manhattanDist]
  rw [Prod.ext_iff]
  omega

/-- Symmetry of Manhattan distance on $\mathbb{Z} \times \mathbb{Z}$. -/
lemma manhattanDist_comm (p q : ℤ × ℤ) : manhattanDist p q = manhattanDist q p := by
  dsimp only [manhattanDist]
  omega

/-- Triangle inequality for Manhattan distance on $\mathbb{Z} \times \mathbb{Z}$. -/
lemma manhattanDist_triangle (p q r : ℤ × ℤ) :
    manhattanDist p r ≤ manhattanDist p q + manhattanDist q r := by
  dsimp only [manhattanDist]
  omega

/-- Exact agreement between `manhattanDist` and `rectGridDist` on `Fin m × Fin n`. -/
lemma manhattanDist_fin_eq_rectGridDist {m n : ℕ} (u v : Fin m × Fin n) :
    manhattanDist (u.1, u.2) (v.1, v.2) = rectGridDist u v := by
  dsimp only [manhattanDist]
  rw [rectGridDist_def]

/-- Symmetric Manhattan edge weight induced by a planar coordinate embedding `pos : V → ℤ × ℤ`. -/
def manhattanEdgeWeight {V : Type*} (pos : V → ℤ × ℤ) (e : Sym2 V) : ℕ :=
  Sym2.lift ⟨fun u v ↦ manhattanDist (pos u) (pos v),
    fun u v ↦ manhattanDist_comm (pos u) (pos v)⟩ e

/-- Evaluation of `manhattanEdgeWeight` on an unordered pair `s(u, v)`. -/
@[simp, grind =]
lemma manhattanEdgeWeight_mk {V : Type*} (pos : V → ℤ × ℤ) (u v : V) :
    manhattanEdgeWeight pos s(u, v) = manhattanDist (pos u) (pos v) := by
  rfl

/-- `T` is a minimum Manhattan spanning tree for coordinate assignment `pos : V → ℤ × ℤ` if it is
a spanning tree of the complete graph minimizing total Manhattan edge weight. -/
def IsMinManhattanSpanningTree {V : Type*}
    (pos : V → ℤ × ℤ) (T : Finset (Sym2 V)) : Prop :=
  (⊤ : SimpleGraph V).IsSpanningTree T ∧
    ∀ T' : Finset (Sym2 V), (⊤ : SimpleGraph V).IsSpanningTree T' →
      ∑ e ∈ T, manhattanEdgeWeight pos e ≤ ∑ e ∈ T', manhattanEdgeWeight pos e

/-- Characterization of `IsMinManhattanSpanningTree`. -/
@[grind =]
lemma isMinManhattanSpanningTree_iff {V : Type*}
    (pos : V → ℤ × ℤ) (T : Finset (Sym2 V)) :
    IsMinManhattanSpanningTree pos T ↔
      (⊤ : SimpleGraph V).IsSpanningTree T ∧
        ∀ T' : Finset (Sym2 V), (⊤ : SimpleGraph V).IsSpanningTree T' →
          ∑ e ∈ T, manhattanEdgeWeight pos e ≤ ∑ e ∈ T', manhattanEdgeWeight pos e :=
  Iff.rfl

/-- Number of incident edges in `T` at vertex `v` equals the graph degree in
`SimpleGraph.fromEdgeSet T` when `T` contains no self-loops. -/
lemma card_neighborFilter_eq_degree {V : Type*} [Fintype V] [DecidableEq V]
    {T : Finset (Sym2 V)} (hT : (T : Set (Sym2 V)) ⊆ (⊤ : SimpleGraph V).edgeSet)
    (v : V) [Fintype ((SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).neighborSet v)] :
    (Finset.univ.filter fun u ↦ s(v, u) ∈ T).card =
      (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext u
  rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset, SimpleGraph.fromEdgeSet_adj]
  refine ⟨fun ⟨_, huv⟩ ↦ ⟨huv, fun heq ↦ ?_⟩, fun ⟨huv, _⟩ ↦ ⟨Finset.mem_univ u, huv⟩⟩
  subst heq
  exact (⊤ : SimpleGraph V).loopless.irrefl v (hT huv)

end ManhattanMetric

section ShearedCoordinates

private def shearU (M : ℤ) (p : ℤ × ℤ) : ℤ :=
  (2 * M + 1) * p.1 + (2 * M - 1) * p.2

private def shearV (M : ℤ) (p : ℤ × ℤ) : ℤ :=
  (2 * M + 1) * p.1 - (2 * M - 1) * p.2

private def shearCost (M : ℤ) (p q : ℤ × ℤ) : ℤ :=
  max |shearU M p - shearU M q| |shearV M p - shearV M q|

private lemma shearCost_comm (M : ℤ) (p q : ℤ × ℤ) :
    shearCost M p q = shearCost M q p := by
  simp only [shearCost, abs_sub_comm]

private def shearEdgeCost {V : Type*} (M : ℤ) (pos : V → ℤ × ℤ) (e : Sym2 V) : ℤ :=
  Sym2.lift ⟨fun u v ↦ shearCost M (pos u) (pos v),
    fun u v ↦ shearCost_comm M (pos u) (pos v)⟩ e

private def symmDiffXY {V : Type*} (pos : V → ℤ × ℤ) (e : Sym2 V) : ℤ :=
  Sym2.lift ⟨fun u v ↦ |(pos u).1 - (pos v).1| - |(pos u).2 - (pos v).2|,
    fun u v ↦ by dsimp only; rw [abs_sub_comm (pos u).1, abs_sub_comm (pos u).2]⟩ e

private lemma shearCost_eq {M : ℤ} (hM : 1 ≤ M) (p q : ℤ × ℤ) :
    shearCost M p q =
      2 * M * (manhattanDist p q : ℤ) + (|p.1 - q.1| - |p.2 - q.2|) := by
  set dx : ℤ := p.1 - q.1
  set dy : ℤ := p.2 - q.2
  have hU : shearU M p - shearU M q = (2 * M + 1) * dx + (2 * M - 1) * dy := by
    simp only [shearU, dx, dy]; ring
  have hV : shearV M p - shearV M q = (2 * M + 1) * dx - (2 * M - 1) * dy := by
    simp only [shearV, dx, dy]; ring
  have hmax : max |(2 * M + 1) * dx + (2 * M - 1) * dy|
      |(2 * M + 1) * dx - (2 * M - 1) * dy| =
      |(2 * M + 1) * dx| + |(2 * M - 1) * dy| := by
    simp only [abs_eq_max_neg]
    omega
  have ha : |(2 * M + 1) * dx| = (2 * M + 1) * |dx| := by
    rw [abs_mul, abs_of_nonneg (by omega)]
  have hb : |(2 * M - 1) * dy| = (2 * M - 1) * |dy| := by
    rw [abs_mul, abs_of_nonneg (by omega)]
  have hdist : (manhattanDist p q : ℤ) = |dx| + |dy| := by
    dsimp only [manhattanDist]
    rw [Nat.cast_add, Int.natCast_natAbs, Int.natCast_natAbs]
  rw [shearCost, hU, hV, hmax, ha, hb, hdist]
  ring

private lemma symmDiffXY_bounds {V : Type*} (pos : V → ℤ × ℤ) {D : ℕ}
    (hD : ∀ u v : V, (manhattanDist (pos u) (pos v) : ℤ) ≤ D) (e : Sym2 V) :
    -(D : ℤ) ≤ symmDiffXY pos e ∧ symmDiffXY pos e ≤ (D : ℤ) := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    have huv := hD u v
    dsimp only [manhattanDist] at huv
    rw [Nat.cast_add, Int.natCast_natAbs, Int.natCast_natAbs] at huv
    simp only [symmDiffXY, Sym2.lift_mk, abs_eq_max_neg] at huv ⊢
    omega

private lemma shear_ne_zero_of_ne {M : ℤ} {D : ℕ} (hMD : (D : ℤ) + 1 ≤ M)
    {p q : ℤ × ℤ} (hpq : p ≠ q) (hD : (manhattanDist p q : ℤ) ≤ D) :
    shearU M q - shearU M p ≠ 0 ∧ shearV M q - shearV M p ≠ 0 := by
  set dx : ℤ := q.1 - p.1
  set dy : ℤ := q.2 - p.2
  have hne : dx ≠ 0 ∨ dy ≠ 0 := by
    rw [ne_eq, Prod.ext_iff] at hpq
    omega
  have hle : |dx| + |dy| ≤ D := by
    rw [manhattanDist_comm] at hD
    dsimp only [manhattanDist] at hD
    rw [Nat.cast_add, Int.natCast_natAbs, Int.natCast_natAbs] at hD
    exact hD
  have habs : -(D : ℤ) ≤ dx - dy ∧ dx - dy ≤ D ∧ -(D : ℤ) ≤ dx + dy ∧ dx + dy ≤ D := by
    simp only [abs_eq_max_neg] at hle
    omega
  have hU : shearU M q - shearU M p = 2 * M * (dx + dy) + (dx - dy) := by
    simp only [shearU, dx, dy]; ring
  have hV : shearV M q - shearV M p = 2 * M * (dx - dy) + (dx + dy) := by
    simp only [shearV, dx, dy]; ring
  refine ⟨?_, ?_⟩
  · rw [hU]
    rcases lt_trichotomy (dx + dy) 0 with hneg | hzero | hpos
    · have hmul : 2 * M * (dx + dy) ≤ -2 * ((D : ℤ) + 1) := by nlinarith
      omega
    · rw [hzero]; omega
    · have hmul : 2 * ((D : ℤ) + 1) ≤ 2 * M * (dx + dy) := by nlinarith
      omega
  · rw [hV]
    rcases lt_trichotomy (dx - dy) 0 with hneg | hzero | hpos
    · have hmul : 2 * M * (dx - dy) ≤ -2 * ((D : ℤ) + 1) := by nlinarith
      omega
    · rw [hzero]; omega
    · have hmul : 2 * ((D : ℤ) + 1) ≤ 2 * M * (dx - dy) := by nlinarith
      omega

private def shearQuadrant (M : ℤ) (p q : ℤ × ℤ) : Fin 4 :=
  if shearU M p < shearU M q then
    (if shearV M p < shearV M q then 0 else 1)
  else
    (if shearV M p < shearV M q then 2 else 3)

private lemma shearCost_lt_max_of_same_quadrant (M : ℤ) (p q r : ℤ × ℤ)
    (hqU : shearU M q - shearU M p ≠ 0) (hqV : shearV M q - shearV M p ≠ 0)
    (hrU : shearU M r - shearU M p ≠ 0) (hrV : shearV M r - shearV M p ≠ 0)
    (hquad : shearQuadrant M p q = shearQuadrant M p r) :
    shearCost M q r < max (shearCost M p q) (shearCost M p r) := by
  by_cases h1 : shearU M p < shearU M q <;>
    by_cases h2 : shearV M p < shearV M q <;>
    by_cases h3 : shearU M p < shearU M r <;>
    by_cases h4 : shearV M p < shearV M r
  all_goals
    simp only [shearQuadrant, h1, h2, h3, h4, ↓reduceIte] at hquad
    try exact absurd hquad (by decide)
  all_goals
    simp only [shearCost, abs_eq_max_neg]
    omega

private lemma isMinManhattanSpanningTree_of_min_shear
    {V : Type*} [Fintype V] {pos : V → ℤ × ℤ} {D : ℕ}
    (hD : ∀ u v : V, (manhattanDist (pos u) (pos v) : ℤ) ≤ D)
    {M : ℤ} (hMD : (Fintype.card V : ℤ) * ((D : ℤ) + 1) + 2 ≤ M)
    {T : Finset (Sym2 V)} (hT : (⊤ : SimpleGraph V).IsSpanningTree T)
    (hmin : ∀ T' : Finset (Sym2 V), (⊤ : SimpleGraph V).IsSpanningTree T' →
      ∑ e ∈ T, shearEdgeCost M pos e ≤ ∑ e ∈ T', shearEdgeCost M pos e) :
    IsMinManhattanSpanningTree pos T := by
  refine ⟨hT, fun T' hT' ↦ ?_⟩
  have hM1 : 1 ≤ M := by
    have h0 : (0 : ℤ) ≤ (Fintype.card V : ℤ) * ((D : ℤ) + 1) := by positivity
    omega
  have hsum_eq : ∀ S : Finset (Sym2 V),
      ∑ e ∈ S, shearEdgeCost M pos e =
        2 * M * (∑ e ∈ S, (manhattanEdgeWeight pos e : ℤ)) + ∑ e ∈ S, symmDiffXY pos e := by
    intro S
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.inductionOn with
    | _ u v =>
      simp only [shearEdgeCost, manhattanEdgeWeight, symmDiffXY, Sym2.lift_mk]
      exact shearCost_eq hM1 (pos u) (pos v)
  have hbound : ∀ S : Finset (Sym2 V),
      -(S.card : ℤ) * D ≤ ∑ e ∈ S, symmDiffXY pos e ∧
        ∑ e ∈ S, symmDiffXY pos e ≤ (S.card : ℤ) * D := by
    intro S
    have hlo : ∑ _e ∈ S, -(D : ℤ) ≤ ∑ e ∈ S, symmDiffXY pos e :=
      Finset.sum_le_sum fun e _ ↦ (symmDiffXY_bounds pos hD e).1
    have hhi : ∑ e ∈ S, symmDiffXY pos e ≤ ∑ _e ∈ S, (D : ℤ) :=
      Finset.sum_le_sum fun e _ ↦ (symmDiffXY_bounds pos hD e).2
    simp only [Finset.sum_const, nsmul_eq_mul] at hlo hhi
    exact ⟨by linarith, by linarith⟩
  have hcard : T'.card = T.card := by
    have h1 := hT.card_add_one
    have h2 := hT'.card_add_one
    omega
  have hcard_le : T.card ≤ Fintype.card V := by
    have h1 := hT.card_add_one
    omega
  have hle_shear := hmin T' hT'
  rw [hsum_eq T, hsum_eq T'] at hle_shear
  obtain ⟨hloT, _⟩ := hbound T
  obtain ⟨_, hhiT'⟩ := hbound T'
  rw [hcard] at hhiT'
  set sT : ℤ := ∑ e ∈ T, (manhattanEdgeWeight pos e : ℤ)
  set sT' : ℤ := ∑ e ∈ T', (manhattanEdgeWeight pos e : ℤ)
  have hdiff_lt : (T.card : ℤ) * D < M := by
    have h1 : (T.card : ℤ) * D ≤ (Fintype.card V : ℤ) * D :=
      mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hcard_le) (Int.natCast_nonneg D)
    have h2 : (Fintype.card V : ℤ) * D ≤ (Fintype.card V : ℤ) * ((D : ℤ) + 1) :=
      mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg (Fintype.card V))
    omega
  have hmul_lt : 2 * M * sT < 2 * M * (sT' + 1) := by
    have : 2 * M * (sT' + 1) = 2 * M * sT' + 2 * M := by ring
    linarith
  have hlt_int : sT < sT' + 1 := lt_of_mul_lt_mul_left hmul_lt (by omega)
  have hle_int : sT ≤ sT' := by omega
  exact Int.ofNat_le.mp (by simpa [sT, sT'] using hle_int)

/-- **Planar Manhattan MST Degree-4 Theorem**: every finite nonempty set of vertices embedded
injectively in $\mathbb{Z} \times \mathbb{Z}$ admits a minimum Manhattan spanning tree in which
every vertex has degree at most $4$. -/
theorem exists_minManhattanSpanningTree_degree_le_four
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {pos : V → ℤ × ℤ} (hpos : Function.Injective pos) :
    ∃ T : Finset (Sym2 V), IsMinManhattanSpanningTree pos T ∧
      ∀ v : V, (Finset.univ.filter fun u ↦ s(v, u) ∈ T).card ≤ 4 := by
  classical
  let wPair : V × V → ℕ := fun uv ↦ manhattanDist (pos uv.1) (pos uv.2)
  let D : ℕ := (Finset.univ ×ˢ Finset.univ).sup wPair
  have hD : ∀ u v : V, (manhattanDist (pos u) (pos v) : ℤ) ≤ D := fun u v ↦
    Int.ofNat_le.mpr
      (Finset.le_sup (f := wPair) (b := (u, v))
        (Finset.mem_product.mpr ⟨Finset.mem_univ u, Finset.mem_univ v⟩))
  let M : ℤ := (Fintype.card V : ℤ) * ((D : ℤ) + 1) + 2
  have hMD : (D : ℤ) + 1 ≤ M := by
    have _ : (1 : ℤ) ≤ Fintype.card V := Int.ofNat_le.mpr Fintype.card_pos
    have : 0 ≤ (D : ℤ) + 1 := by omega
    nlinarith
  obtain ⟨τ, hτ⟩ := exists_equiv_monotone
    (fun e : ↥(⊤ : SimpleGraph V).edgeFinset ↦ shearEdgeCost M pos e.1)
  let T : Finset (Sym2 V) := (⊤ : SimpleGraph V).kruskalFinset τ
  obtain ⟨hT, _, _, hT_min⟩ :=
    (SimpleGraph.connected_top (V := V)).kruskal_minimum_spanning_tree hτ
  refine ⟨T, isMinManhattanSpanningTree_of_min_shear hD le_rfl hT hT_min, fun p ↦ ?_⟩
  by_contra hdeg
  have hlt : Fintype.card (Fin 4) < (Finset.univ.filter fun u ↦ s(p, u) ∈ T).card := by
    simp only [Fintype.card_fin]
    omega
  obtain ⟨q, hq_mem, r, hr_mem, hqr_ne, hquad⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
      (fun u _ ↦ Finset.mem_univ (shearQuadrant M (pos p) (pos u)))
  have hpqT : s(p, q) ∈ T := (Finset.mem_filter.mp hq_mem).2
  have hprT : s(p, r) ∈ T := (Finset.mem_filter.mp hr_mem).2
  have hpq_top : s(p, q) ∈ (⊤ : SimpleGraph V).edgeSet := hT.1 hpqT
  have hpr_top : s(p, r) ∈ (⊤ : SimpleGraph V).edgeSet := hT.1 hprT
  have hpq_ne : p ≠ q := (⊤ : SimpleGraph V).mem_edgeSet.mp hpq_top
  have hpr_ne : p ≠ r := (⊤ : SimpleGraph V).mem_edgeSet.mp hpr_top
  let H := SimpleGraph.fromEdgeSet (T : Set (Sym2 V))
  have hpqH : H.Adj p q := by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hpqT, hpq_ne⟩
  have hprH : H.Adj p r := by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hprT, hpr_ne⟩
  have hqr_notT : s(q, r) ∉ T := by
    intro hqrT
    have hqrH : H.Adj q r := by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hqrT, hqr_ne⟩
    let cyc : H.Walk q q :=
      SimpleGraph.Walk.cons hpqH.symm
        (SimpleGraph.Walk.cons hprH (SimpleGraph.Walk.cons hqrH.symm SimpleGraph.Walk.nil))
    have hcyc : cyc.IsCycle := by
      rw [SimpleGraph.Walk.isCycle_def]
      refine ⟨?_, by simp [cyc], ?_⟩
      · simp [cyc, SimpleGraph.Walk.isTrail_def, hpq_ne, hpr_ne, hqr_ne]
      · simp [cyc, hpq_ne, hpr_ne, hqr_ne.symm]
    exact hT.2.isAcyclic cyc hcyc
  have hqr_sdiff : s(q, r) ∈ (⊤ : SimpleGraph V).edgeSet \ (T : Set (Sym2 V)) :=
    ⟨(⊤ : SimpleGraph V).mem_edgeSet.mpr hqr_ne, hqr_notT⟩
  let path : H.Walk q r :=
    SimpleGraph.Walk.cons hpqH.symm (SimpleGraph.Walk.cons hprH SimpleGraph.Walk.nil)
  have hpath : path.IsPath := by
    simp [path, SimpleGraph.Walk.isPath_def, hqr_ne, hpq_ne.symm, hpr_ne]
  have hcyc_opt :=
    (SimpleGraph.spanning_tree_min_cost_iff_cycle_optimality
      (shearEdgeCost M pos) hT.1 hT.2).mp hT_min hqr_sdiff path hpath
  have hpq_le : shearEdgeCost M pos s(p, q) ≤ shearEdgeCost M pos s(q, r) := by
    rw [Sym2.eq_swap]
    exact hcyc_opt s(q, p) (by simp [path])
  have hpr_le : shearEdgeCost M pos s(p, r) ≤ shearEdgeCost M pos s(q, r) :=
    hcyc_opt s(p, r) (by simp [path])
  obtain ⟨hqU, hqV⟩ := shear_ne_zero_of_ne hMD (hpos.ne hpq_ne) (hD p q)
  obtain ⟨hrU, hrV⟩ := shear_ne_zero_of_ne hMD (hpos.ne hpr_ne) (hD p r)
  have hlt_shear := shearCost_lt_max_of_same_quadrant M (pos p) (pos q) (pos r)
    hqU hqV hrU hrV hquad
  simp only [shearEdgeCost, Sym2.lift_mk] at hpq_le hpr_le
  omega

end ShearedCoordinates

end PaperLib.Combinatorics.Grid
