/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.LeakyForcing.Basic
public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Leaky Zero Forcing and Leaky Forts on Subgraphs of Grid Graphs

This module develops degree bounds, exposed-neighbor lemmas for leaky forts, and $\ell$-leaky
forcing number bounds and exact formulas for arbitrary subgraphs of $d$-dimensional finite grid
graphs $P_{n_1} \square \cdots \square P_{n_d}$.

## Main definitions

- `PaperLib.Combinatorics.Grid.pathBoxGraph`: the $d$-dimensional finite grid graph
  $P_{n_1} \square \cdots \square P_{n_d}$ on `∀ i : Fin d, Fin (n i)`.

## Main results

- `PaperLib.Combinatorics.Grid.pathBoxGraph_adj`,
  `PaperLib.Combinatorics.Grid.degree_pathGraph_le_two`,
  `PaperLib.Combinatorics.Grid.degree_pathGraph_eq_two_iff`,
  `PaperLib.Combinatorics.Grid.degree_piBoxProd_eq_sum`,
  `PaperLib.Combinatorics.Grid.degree_pathBoxGraph_le_two_mul`,
  `PaperLib.Combinatorics.Grid.degree_pathBoxGraph_eq_two_mul_iff`,
  `PaperLib.Combinatorics.Grid.degree_subgraph_le_two_mul`,
  `PaperLib.Combinatorics.Grid.degree_subgraph_eq_two_mul_iff`: degree bounds and full-degree
  characterizations for path graphs, finite box products, grid graphs, and their subgraphs.
- `PaperLib.Combinatorics.Grid.exists_two_mul_distinct_unique_neighbor_of_subset_degree_eq`,
  `PaperLib.Combinatorics.Grid.two_mul_le_ncard_leakyFortBoundary_of_forall_degree_eq`: every
  nonempty subset of degree-$2d$ vertices in a subgraph $H$ of $P_{n_1} \square \cdots \square
  P_{n_d}$ has at least $2d$ distinct exterior neighbors in $H$, each with a unique neighbor in
  the subset.
- `PaperLib.Combinatorics.Grid.exists_mem_degree_le_of_isLeakyFort_gridSubgraph`,
  `PaperLib.Combinatorics.Grid.isLeakyForcingSet_boundary_gridSubgraph`: for $d \ge 1$ and
  $\ell \le 2d - 1$, every $\ell$-leaky fort of $H$ contains a vertex of degree at most $2d - 1$.
- `PaperLib.Combinatorics.Grid.ncard_degree_le_le_leakyForcingNumber_gridSubgraph`,
  `PaperLib.Combinatorics.Grid.leakyForcingNumber_le_ncard_boundary_gridSubgraph`,
  `PaperLib.Combinatorics.Grid.leakyForcingNumber_two_mul_sub_one_gridSubgraph`,
  `PaperLib.Combinatorics.Grid.leakyForcingNumber_eq_ncard_degree_le_gridSubgraph`: general
  lower and upper bounds on $Z_{(\ell)}(H)$, exact evaluation at $\ell = 2d - 1$, and exact
  classification when every vertex of $H$ has degree at most $\ell$ or equal to $2d$.

## References

* J. Alameda, S. Dillman, and F. Kenter, *Leaky Forcing: a new variation of zero forcing*,
  Australas. J. Combin. **88** (2024), 308–326.
* J. Alameda, J. Kritschgau, N. Warnberg, and M. Young, *On Leaky forcing and Resilience*,
  Discrete Appl. Math. **306** (2022), 32–45.
-/

public section

namespace PaperLib.Combinatorics.Grid

open _root_.SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Finite Grid Graphs and Path / Box-Product Degree Bounds -/

section DegreeBounds

/-- The $d$-dimensional finite grid graph $P_{n_1} \square \cdots \square P_{n_d}$, defined as
the indexed Cartesian box product of path graphs `SimpleGraph.pathGraph (n i)`. -/
abbrev pathBoxGraph {d : ℕ} (n : Fin d → ℕ) : SimpleGraph (∀ i : Fin d, Fin (n i)) :=
  SimpleGraph.piBoxProd fun i ↦ SimpleGraph.pathGraph (n i)

/-- Adjacency characterization in the finite grid graph `pathBoxGraph n`. -/
theorem pathBoxGraph_adj {d : ℕ} {n : Fin d → ℕ} {x y : ∀ i : Fin d, Fin (n i)} :
    (pathBoxGraph n).Adj x y ↔
      ∃ i : Fin d, ((x i).val + 1 = (y i).val ∨ (y i).val + 1 = (x i).val) ∧
        ∀ j : Fin d, j ≠ i → x j = y j := by
  simp only [piBoxProd_adj, pathGraph_adj]

/-- Every vertex of a path graph `pathGraph n` has degree at most `2`. -/
theorem degree_pathGraph_le_two {n : ℕ} (v : Fin n) : (pathGraph n).degree v ≤ 2 := by
  rw [← ncard_neighborSet]
  have hsub : (pathGraph n).neighborSet v ⊆
      {w : Fin n | w.val = v.val + 1} ∪ {w : Fin n | w.val + 1 = v.val} := by
    intro w hw
    rcases (pathGraph_adj).mp hw with h | h
    · exact Or.inl h.symm
    · exact Or.inr h
  have hsub1 : Set.Subsingleton {w : Fin n | w.val = v.val + 1} := by
    intro a ha b hb
    have ha' : a.val = v.val + 1 := ha
    have hb' : b.val = v.val + 1 := hb
    exact Fin.ext (ha'.trans hb'.symm)
  have hsub2 : Set.Subsingleton {w : Fin n | w.val + 1 = v.val} := by
    intro a ha b hb
    have ha' : a.val + 1 = v.val := ha
    have hb' : b.val + 1 = v.val := hb
    exact Fin.ext (by omega)
  calc
    ((pathGraph n).neighborSet v).ncard ≤
        ({w : Fin n | w.val = v.val + 1} ∪ {w : Fin n | w.val + 1 = v.val}).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ ({w : Fin n | w.val = v.val + 1} : Set (Fin n)).ncard +
        ({w : Fin n | w.val + 1 = v.val} : Set (Fin n)).ncard :=
      Set.ncard_union_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add (Set.ncard_le_one_iff_subsingleton.mpr hsub1)
      (Set.ncard_le_one_iff_subsingleton.mpr hsub2)

/-- A vertex `v : Fin n` has degree `2` in `pathGraph n` if and only if it is an interior vertex
`0 < v.val ∧ v.val + 1 < n`. -/
theorem degree_pathGraph_eq_two_iff {n : ℕ} (v : Fin n) :
    (pathGraph n).degree v = 2 ↔ 0 < v.val ∧ v.val + 1 < n := by
  constructor
  · intro hdeg
    by_contra hnot
    have hnot' : v.val = 0 ∨ n ≤ v.val + 1 := by omega
    have hss : Set.Subsingleton ((pathGraph n).neighborSet v) := by
      intro a ha b hb
      have ha_lt := a.isLt
      have hb_lt := b.isLt
      rcases (pathGraph_adj).mp ha with ha' | ha' <;>
        rcases (pathGraph_adj).mp hb with hb' | hb' <;>
        rcases hnot' with h0 | hn <;>
        exact Fin.ext (by omega)
    have hle : (pathGraph n).degree v ≤ 1 := by
      rw [← ncard_neighborSet]
      exact Set.ncard_le_one_iff_subsingleton.mpr hss
    omega
  · rintro ⟨hpos, hlt⟩
    let vMinus : Fin n := ⟨v.val - 1, by omega⟩
    let vPlus : Fin n := ⟨v.val + 1, hlt⟩
    have hne : vMinus ≠ vPlus := by
      intro h
      have hval := congrArg Fin.val h
      simp only [vMinus, vPlus] at hval
      omega
    have heq : (pathGraph n).neighborSet v = {vMinus, vPlus} := by
      ext w
      simp only [mem_neighborSet, pathGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
        Fin.ext_iff, vMinus, vPlus]
      omega
    rw [← ncard_neighborSet, heq, Set.ncard_pair hne]

/-- The degree of a vertex in a finite indexed Cartesian box product equals the sum of the
coordinate degrees. -/
theorem degree_piBoxProd_eq_sum {ι : Type*} [Fintype ι] {V : ι → Type*}
    (G : ∀ i, SimpleGraph (V i)) (x : ∀ i, V i)
    [∀ i, Fintype ((G i).neighborSet (x i))] [Fintype ((piBoxProd G).neighborSet x)] :
    (piBoxProd G).degree x = ∑ i : ι, (G i).degree (x i) := by
  classical
  let e : (Σ i : ι, (G i).neighborSet (x i)) ≃ (piBoxProd G).neighborSet x :=
    { toFun := fun ⟨i, w, hw⟩ ↦
        ⟨Function.update x i w, ⟨i, by simpa using hw, fun j hj ↦ by simp [hj]⟩⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨hy.choose, ⟨y hy.choose, hy.choose_spec.1⟩⟩
      left_inv := fun ⟨i, w, hw⟩ ↦ by
        have h : ∃ k, (G k).Adj (x k) (Function.update x i w k) ∧
            ∀ j, j ≠ k → x j = Function.update x i w j :=
          ⟨i, by simpa using hw, fun j hj ↦ by simp [hj]⟩
        have hk : h.choose = i := by
          by_contra hne
          have hadj := h.choose_spec.1
          rw [Function.update_of_ne hne] at hadj
          exact (G h.choose).loopless.irrefl _ hadj
        have hmk : ∀ {k : ι} (hk' : k = i) (y : (G k).neighborSet (x k)),
            (y : V k) = hk' ▸ (w : V i) →
              (⟨k, y⟩ : Σ m, (G m).neighborSet (x m)) = ⟨i, ⟨w, hw⟩⟩ := by
          rintro k rfl y hy
          congr 1
          exact Subtype.ext hy
        have hupd : ∀ {k : ι} (hk' : k = i), Function.update x i w k = hk' ▸ (w : V i) := by
          rintro k rfl
          exact Function.update_self k w x
        exact hmk hk ⟨Function.update x i w h.choose, h.choose_spec.1⟩ (hupd hk)
      right_inv := fun ⟨y, hy⟩ ↦ by
        refine Subtype.ext (funext fun j ↦ ?_)
        dsimp only
        by_cases hj : j = hy.choose
        · subst hj; simp
        · rw [Function.update_of_ne hj, ← hy.choose_spec.2 j hj] }
  rw [← card_neighborSet_eq_degree, ← Fintype.card_congr e, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact card_neighborSet_eq_degree (G i) (x i)

/-- Every vertex of the $d$-dimensional finite grid graph `pathBoxGraph n` has degree at most
`2 * d`. -/
theorem degree_pathBoxGraph_le_two_mul {d : ℕ} {n : Fin d → ℕ}
    (x : ∀ i : Fin d, Fin (n i)) : (pathBoxGraph n).degree x ≤ 2 * d := by
  rw [degree_piBoxProd_eq_sum]
  calc
    ∑ i : Fin d, (pathGraph (n i)).degree (x i) ≤ ∑ _i : Fin d, 2 :=
      Finset.sum_le_sum fun i _ ↦ degree_pathGraph_le_two (x i)
    _ = 2 * d := by simp [Nat.mul_comm]

/-- A vertex `x` of `pathBoxGraph n` has degree `2 * d` if and only if every coordinate `x i` is
an interior vertex `0 < (x i).val ∧ (x i).val + 1 < n i`. -/
theorem degree_pathBoxGraph_eq_two_mul_iff {d : ℕ} {n : Fin d → ℕ}
    (x : ∀ i : Fin d, Fin (n i)) :
    (pathBoxGraph n).degree x = 2 * d ↔
      ∀ i : Fin d, 0 < (x i).val ∧ (x i).val + 1 < n i := by
  rw [degree_piBoxProd_eq_sum]
  have hsum : (∑ _i : Fin d, 2) = 2 * d := by simp [Nat.mul_comm]
  rw [← hsum, Finset.sum_eq_sum_iff_of_le (fun i _ ↦ degree_pathGraph_le_two (x i))]
  simp only [Finset.mem_univ, true_implies]
  exact forall_congr' fun i ↦ degree_pathGraph_eq_two_iff (x i)

/-- Every vertex of a subgraph `H` of `pathBoxGraph n` has degree at most `2 * d`. -/
theorem degree_subgraph_le_two_mul {d : ℕ} {n : Fin d → ℕ} {H : (pathBoxGraph n).Subgraph}
    [∀ v : H.verts, Fintype (H.coe.neighborSet v)] (v : H.verts) : H.coe.degree v ≤ 2 * d := by
  have hsub : Subtype.val '' H.coe.neighborSet v ⊆ (pathBoxGraph n).neighborSet v.1 := by
    rintro _ ⟨w, hw, rfl⟩
    exact H.adj_sub hw
  calc
    H.coe.degree v = (H.coe.neighborSet v).ncard := (ncard_neighborSet _ _).symm
    _ = (Subtype.val '' H.coe.neighborSet v).ncard :=
      (Set.ncard_image_of_injective _ Subtype.val_injective).symm
    _ ≤ ((pathBoxGraph n).neighborSet v.1).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = (pathBoxGraph n).degree v.1 := ncard_neighborSet _ _
    _ ≤ 2 * d := degree_pathBoxGraph_le_two_mul v.1

/-- A vertex `v` of a subgraph `H` of `pathBoxGraph n` has degree `2 * d` if and only if every
coordinate of `v.1` is interior and `H` preserves all `pathBoxGraph n`-edges incident to `v.1`. -/
theorem degree_subgraph_eq_two_mul_iff {d : ℕ} {n : Fin d → ℕ} {H : (pathBoxGraph n).Subgraph}
    [∀ v : H.verts, Fintype (H.coe.neighborSet v)] (v : H.verts) :
    H.coe.degree v = 2 * d ↔
      (∀ i : Fin d, 0 < (v.1 i).val ∧ (v.1 i).val + 1 < n i) ∧
        ∀ w, (pathBoxGraph n).Adj v.1 w → H.Adj v.1 w := by
  have hsub : Subtype.val '' H.coe.neighborSet v ⊆ (pathBoxGraph n).neighborSet v.1 := by
    rintro _ ⟨w, hw, rfl⟩
    exact H.adj_sub hw
  have hcard : H.coe.degree v = (Subtype.val '' H.coe.neighborSet v).ncard := by
    rw [← ncard_neighborSet, Set.ncard_image_of_injective _ Subtype.val_injective]
  constructor
  · intro hdeg
    have hge : 2 * d ≤ (pathBoxGraph n).degree v.1 := by
      calc
        2 * d = (Subtype.val '' H.coe.neighborSet v).ncard := hdeg.symm.trans hcard
        _ ≤ ((pathBoxGraph n).neighborSet v.1).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ = (pathBoxGraph n).degree v.1 := ncard_neighborSet _ _
    have hgrid : (pathBoxGraph n).degree v.1 = 2 * d :=
      le_antisymm (degree_pathBoxGraph_le_two_mul v.1) hge
    have heq : Subtype.val '' H.coe.neighborSet v = (pathBoxGraph n).neighborSet v.1 :=
      Set.eq_of_subset_of_ncard_le hsub
        (by rw [← hcard, hdeg, ncard_neighborSet, hgrid]) (Set.toFinite _)
    refine ⟨(degree_pathBoxGraph_eq_two_mul_iff v.1).mp hgrid, fun w hadj ↦ ?_⟩
    have hw : w ∈ Subtype.val '' H.coe.neighborSet v := heq ▸ hadj
    obtain ⟨u, hu, rfl⟩ := hw
    exact hu
  · rintro ⟨hint, hadj⟩
    have hgrid : (pathBoxGraph n).degree v.1 = 2 * d :=
      (degree_pathBoxGraph_eq_two_mul_iff v.1).mpr hint
    have heq : Subtype.val '' H.coe.neighborSet v = (pathBoxGraph n).neighborSet v.1 := by
      refine Set.Subset.antisymm hsub fun w hw ↦ ?_
      have hHw : H.Adj v.1 w := hadj w hw
      exact ⟨⟨w, hHw.snd_mem⟩, hHw, rfl⟩
    rw [hcard, heq, ncard_neighborSet, hgrid]

end DegreeBounds

/-! ### 2. Exposed Neighbors and Leaky Forts in Subgraphs of Grid Graphs -/

section GridLeakyForts

/-- For any nonempty subset `R'` of vertices of degree `2 * d` in a subgraph `H` of
`pathBoxGraph n`, there exist `2 * d` distinct vertices outside `R'` (two for each coordinate
direction) each having a unique neighbor in `R'`. -/
theorem exists_two_mul_distinct_unique_neighbor_of_subset_degree_eq
    {d : ℕ} {n : Fin d → ℕ} {H : (pathBoxGraph n).Subgraph}
    [∀ v : H.verts, Fintype (H.coe.neighborSet v)]
    {R' : Set H.verts} (hR'ne : R'.Nonempty) (hR'deg : ∀ v ∈ R', H.coe.degree v = 2 * d) :
    ∃ yPos yNeg : Fin d → H.verts,
      Function.Injective (Sum.elim yPos yNeg) ∧
      (∀ i, yPos i ∉ R' ∧ yNeg i ∉ R') ∧
      (∀ i, (H.coe.neighborSet (yPos i) ∩ R').ncard = 1 ∧
        (H.coe.neighborSet (yNeg i) ∩ R').ncard = 1) := by
  classical
  let R'Fin : Finset H.verts := R'.toFinite.toFinset
  have hR'Fin_mem : ∀ v : H.verts, v ∈ R'Fin ↔ v ∈ R' := fun v ↦ by simp [R'Fin]
  have hR'Fin_ne : R'Fin.Nonempty := by
    obtain ⟨v, hv⟩ := hR'ne
    exact ⟨v, (hR'Fin_mem v).mpr hv⟩
  let xPos : Fin d → H.verts := fun i ↦
    (Finset.exists_max_image R'Fin (fun v : H.verts ↦ (v.1 i).val) hR'Fin_ne).choose
  let xNeg : Fin d → H.verts := fun i ↦
    (Finset.exists_min_image R'Fin (fun v : H.verts ↦ (v.1 i).val) hR'Fin_ne).choose
  have hxPos_mem : ∀ i, xPos i ∈ R' := fun i ↦
    (hR'Fin_mem _).mp
      (Finset.exists_max_image R'Fin (fun v : H.verts ↦ (v.1 i).val) hR'Fin_ne).choose_spec.1
  have hxPos_max : ∀ i (w : H.verts), w ∈ R' → (w.1 i).val ≤ ((xPos i).1 i).val :=
    fun i w hw ↦
      (Finset.exists_max_image R'Fin (fun v : H.verts ↦ (v.1 i).val) hR'Fin_ne).choose_spec.2
        w ((hR'Fin_mem w).mpr hw)
  have hxNeg_mem : ∀ i, xNeg i ∈ R' := fun i ↦
    (hR'Fin_mem _).mp
      (Finset.exists_min_image R'Fin (fun v : H.verts ↦ (v.1 i).val) hR'Fin_ne).choose_spec.1
  have hxNeg_min : ∀ i (w : H.verts), w ∈ R' → ((xNeg i).1 i).val ≤ (w.1 i).val :=
    fun i w hw ↦
      (Finset.exists_min_image R'Fin (fun v : H.verts ↦ (v.1 i).val) hR'Fin_ne).choose_spec.2
        w ((hR'Fin_mem w).mpr hw)
  have hxPos_spec : ∀ i,
      (∀ k : Fin d, 0 < ((xPos i).1 k).val ∧ ((xPos i).1 k).val + 1 < n k) ∧
        ∀ w, (pathBoxGraph n).Adj (xPos i).1 w → H.Adj (xPos i).1 w :=
    fun i ↦ (degree_subgraph_eq_two_mul_iff (xPos i)).mp (hR'deg _ (hxPos_mem i))
  have hxNeg_spec : ∀ i,
      (∀ k : Fin d, 0 < ((xNeg i).1 k).val ∧ ((xNeg i).1 k).val + 1 < n k) ∧
        ∀ w, (pathBoxGraph n).Adj (xNeg i).1 w → H.Adj (xNeg i).1 w :=
    fun i ↦ (degree_subgraph_eq_two_mul_iff (xNeg i)).mp (hR'deg _ (hxNeg_mem i))
  let yPosVal : ∀ i : Fin d, ∀ k : Fin d, Fin (n k) := fun i ↦
    Function.update (xPos i).1 i ⟨((xPos i).1 i).val + 1, (hxPos_spec i).1 i |>.2⟩
  let yNegVal : ∀ i : Fin d, ∀ k : Fin d, Fin (n k) := fun i ↦
    Function.update (xNeg i).1 i ⟨((xNeg i).1 i).val - 1,
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) ((xNeg i).1 i).isLt⟩
  have hyPos_adj : ∀ i, H.Adj (xPos i).1 (yPosVal i) := fun i ↦
    (hxPos_spec i).2 (yPosVal i) (pathBoxGraph_adj.mpr ⟨i, Or.inl (by simp [yPosVal]),
      fun j hj ↦ by simp [yPosVal, hj]⟩)
  have hyNeg_adj : ∀ i, H.Adj (xNeg i).1 (yNegVal i) := fun i ↦ by
    have hpos : 0 < ((xNeg i).1 i).val := (hxNeg_spec i).1 i |>.1
    refine (hxNeg_spec i).2 (yNegVal i) (pathBoxGraph_adj.mpr ⟨i, Or.inr ?_, ?_⟩)
    · simp only [yNegVal, Function.update_self]
      omega
    · intro j hj
      simp [yNegVal, hj]
  let yPos : Fin d → H.verts := fun i ↦ ⟨yPosVal i, (hyPos_adj i).snd_mem⟩
  let yNeg : Fin d → H.verts := fun i ↦ ⟨yNegVal i, (hyNeg_adj i).snd_mem⟩
  have hyPos_coord : ∀ i, ((yPos i).1 i).val = ((xPos i).1 i).val + 1 := fun i ↦ by
    simp [yPos, yPosVal]
  have hyNeg_coord : ∀ i, ((yNeg i).1 i).val = ((xNeg i).1 i).val - 1 := fun i ↦ by
    simp [yNeg, yNegVal]
  have hyPos_coord_ne : ∀ {i k}, k ≠ i → (yPos i).1 k = (xPos i).1 k := fun {i k} hki ↦ by
    simp [yPos, yPosVal, hki]
  have hyNeg_coord_ne : ∀ {i k}, k ≠ i → (yNeg i).1 k = (xNeg i).1 k := fun {i k} hki ↦ by
    simp [yNeg, yNegVal, hki]
  have hyPos_notMem : ∀ i, yPos i ∉ R' := fun i hmem ↦ by
    have hle := hxPos_max i (yPos i) hmem
    rw [hyPos_coord] at hle
    omega
  have hyNeg_notMem : ∀ i, yNeg i ∉ R' := fun i hmem ↦ by
    have hle := hxNeg_min i (yNeg i) hmem
    have hpos := (hxNeg_spec i).1 i |>.1
    rw [hyNeg_coord] at hle
    omega
  have hyPos_uniq : ∀ i, H.coe.neighborSet (yPos i) ∩ R' = {xPos i} := by
    intro i
    ext w
    simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_singleton_iff]
    refine ⟨fun ⟨hadj, hwR⟩ ↦ ?_, fun hw ↦ ?_⟩
    · rcases pathBoxGraph_adj.mp (H.coe_adj_sub _ _ hadj) with ⟨j, hjstep, hjeq⟩
      by_cases hji : j = i
      · subst hji
        have hwmax := hxPos_max j w hwR
        have hyc := hyPos_coord j
        have hwi : w.1 j = (xPos j).1 j := Fin.ext (by omega)
        refine Subtype.ext (funext fun k ↦ ?_)
        by_cases hkj : k = j
        · exact hkj ▸ hwi
        · rw [← hjeq k hkj, hyPos_coord_ne hkj]
      · have hwi : (w.1 i).val = ((yPos i).1 i).val := congrArg Fin.val (hjeq i (Ne.symm hji)).symm
        have hwmax := hxPos_max i w hwR
        have hyc := hyPos_coord i
        omega
    · subst hw
      exact ⟨(hyPos_adj i).symm, hxPos_mem i⟩
  have hyNeg_uniq : ∀ i, H.coe.neighborSet (yNeg i) ∩ R' = {xNeg i} := by
    intro i
    ext w
    simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_singleton_iff]
    refine ⟨fun ⟨hadj, hwR⟩ ↦ ?_, fun hw ↦ ?_⟩
    · rcases pathBoxGraph_adj.mp (H.coe_adj_sub _ _ hadj) with ⟨j, hjstep, hjeq⟩
      have hpos := (hxNeg_spec i).1 i |>.1
      by_cases hji : j = i
      · subst hji
        have hwmin := hxNeg_min j w hwR
        have hyc := hyNeg_coord j
        have hwi : w.1 j = (xNeg j).1 j := Fin.ext (by omega)
        refine Subtype.ext (funext fun k ↦ ?_)
        by_cases hkj : k = j
        · exact hkj ▸ hwi
        · rw [← hjeq k hkj, hyNeg_coord_ne hkj]
      · have hwi : (w.1 i).val = ((yNeg i).1 i).val := congrArg Fin.val (hjeq i (Ne.symm hji)).symm
        have hwmin := hxNeg_min i w hwR
        have hyc := hyNeg_coord i
        omega
    · subst hw
      exact ⟨(hyNeg_adj i).symm, hxNeg_mem i⟩
  have hy_inj : Function.Injective (Sum.elim yPos yNeg) := by
    intro a b hab
    rcases a with i | i <;> rcases b with j | j
    · congr 1
      by_contra hne
      have heq := congrArg (fun v : H.verts ↦ (v.1 i).val) hab
      simp only [Sum.elim_inl] at heq
      rw [hyPos_coord, congrArg Fin.val (hyPos_coord_ne hne)] at heq
      have hle := hxPos_max i (xPos j) (hxPos_mem j)
      omega
    · exfalso
      have heq := congrArg (fun v : H.verts ↦ (v.1 i).val) hab
      simp only [Sum.elim_inl, Sum.elim_inr] at heq
      by_cases hij : i = j
      · subst hij
        rw [hyPos_coord, hyNeg_coord] at heq
        have hpos := (hxNeg_spec i).1 i |>.1
        have hle := hxPos_max i (xNeg i) (hxNeg_mem i)
        omega
      · rw [hyPos_coord, congrArg Fin.val (hyNeg_coord_ne hij)] at heq
        have hle := hxPos_max i (xNeg j) (hxNeg_mem j)
        omega
    · exfalso
      have heq := congrArg (fun v : H.verts ↦ (v.1 i).val) hab
      simp only [Sum.elim_inr, Sum.elim_inl] at heq
      have hpos := (hxNeg_spec i).1 i |>.1
      by_cases hij : i = j
      · subst hij
        rw [hyNeg_coord, hyPos_coord] at heq
        have hle := hxPos_max i (xNeg i) (hxNeg_mem i)
        omega
      · rw [hyNeg_coord, congrArg Fin.val (hyPos_coord_ne hij)] at heq
        have hle := hxNeg_min i (xPos j) (hxPos_mem j)
        omega
    · congr 1
      by_contra hne
      have heq := congrArg (fun v : H.verts ↦ (v.1 i).val) hab
      simp only [Sum.elim_inr] at heq
      have hpos := (hxNeg_spec i).1 i |>.1
      rw [hyNeg_coord, congrArg Fin.val (hyNeg_coord_ne hne)] at heq
      have hle := hxNeg_min i (xNeg j) (hxNeg_mem j)
      omega
  exact ⟨yPos, yNeg, hy_inj, fun i ↦ ⟨hyPos_notMem i, hyNeg_notMem i⟩,
    fun i ↦ ⟨by rw [hyPos_uniq i, Set.ncard_singleton], by rw [hyNeg_uniq i, Set.ncard_singleton]⟩⟩

/-- Any nonempty subset `R'` of vertices of degree `2 * d` in a subgraph `H` of `pathBoxGraph n`
has leaky fort boundary of cardinality at least `2 * d`. -/
theorem two_mul_le_ncard_leakyFortBoundary_of_forall_degree_eq
    {d : ℕ} {n : Fin d → ℕ} {H : (pathBoxGraph n).Subgraph}
    [∀ v : H.verts, Fintype (H.coe.neighborSet v)]
    {R' : Set H.verts} (hR'ne : R'.Nonempty) (hR'deg : ∀ v ∈ R', H.coe.degree v = 2 * d) :
    2 * d ≤ (leakyFortBoundary H.coe R').ncard := by
  obtain ⟨yPos, yNeg, hinj, hnot, huniq⟩ :=
    exists_two_mul_distinct_unique_neighbor_of_subset_degree_eq hR'ne hR'deg
  have hsub : Set.range (Sum.elim yPos yNeg) ⊆ leakyFortBoundary H.coe R' := by
    rintro z ⟨a | a, rfl⟩
    · exact mem_leakyFortBoundary_iff_ncard.mpr ⟨(hnot a).1, (huniq a).1⟩
    · exact mem_leakyFortBoundary_iff_ncard.mpr ⟨(hnot a).2, (huniq a).2⟩
  have hcard : (Set.range (Sum.elim yPos yNeg)).ncard = 2 * d := by
    rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_sum,
      Fintype.card_fin, two_mul]
  calc
    2 * d = (Set.range (Sum.elim yPos yNeg)).ncard := hcard.symm
    _ ≤ (leakyFortBoundary H.coe R').ncard := Set.ncard_le_ncard hsub (Set.toFinite _)

/-- If `1 ≤ d` and `ℓ ≤ 2 * d - 1`, then every `ℓ`-leaky fort `F` of a subgraph `H` of
`pathBoxGraph n` contains at least one vertex of degree at most `2 * d - 1`. -/
theorem exists_mem_degree_le_of_isLeakyFort_gridSubgraph
    {d : ℕ} {n : Fin d → ℕ} {H : (pathBoxGraph n).Subgraph}
    [∀ v : H.verts, Fintype (H.coe.neighborSet v)]
    {ℓ : ℕ} (hd : 1 ≤ d) (hℓ : ℓ ≤ 2 * d - 1) {F : Set H.verts}
    (hF : IsLeakyFort H.coe ℓ F) :
    ∃ v ∈ F, H.coe.degree v ≤ 2 * d - 1 := by
  by_contra hno
  push Not at hno
  have hdeg : ∀ v ∈ F, H.coe.degree v = 2 * d := fun v hv ↦ by
    have hlt := hno v hv
    have hle := degree_subgraph_le_two_mul v
    omega
  have hbnd := two_mul_le_ncard_leakyFortBoundary_of_forall_degree_eq hF.1 hdeg
  have hle : (leakyFortBoundary H.coe F).ncard ≤ ℓ := hF.2.2
  omega

/-- If `1 ≤ d` and `ℓ ≤ 2 * d - 1`, the set of vertices of degree at most `2 * d - 1` in a
subgraph `H` of `pathBoxGraph n` is an `ℓ`-leaky forcing set of `H.coe`. -/
theorem isLeakyForcingSet_boundary_gridSubgraph
    {d : ℕ} {n : Fin d → ℕ} (H : (pathBoxGraph n).Subgraph)
    [∀ v : H.verts, Fintype (H.coe.neighborSet v)]
    {ℓ : ℕ} (hd : 1 ≤ d) (hℓ : ℓ ≤ 2 * d - 1) :
    IsLeakyForcingSet H.coe ℓ {v : H.verts | H.coe.degree v ≤ 2 * d - 1} := by
  refine isLeakyForcingSet_iff_inter_isLeakyFort.mpr fun F hF ↦ ?_
  obtain ⟨v, hvF, hvdeg⟩ := exists_mem_degree_le_of_isLeakyFort_gridSubgraph hd hℓ hF
  exact ⟨v, hvdeg, hvF⟩

/-- For any subgraph `H` of `pathBoxGraph n` and any `ℓ : ℕ`, the number of vertices of degree at
most `ℓ` bounds `leakyForcingNumber H.coe ℓ` from below. -/
theorem ncard_degree_le_le_leakyForcingNumber_gridSubgraph
    {d : ℕ} {n : Fin d → ℕ} (H : (pathBoxGraph n).Subgraph)
    [∀ v : H.verts, Fintype (H.coe.neighborSet v)] (ℓ : ℕ) :
    {v : H.verts | H.coe.degree v ≤ ℓ}.ncard ≤ leakyForcingNumber H.coe ℓ := by
  refine le_leakyForcingNumber_iff.mpr fun B hB ↦ ?_
  refine Set.ncard_le_ncard (fun v hv ↦ ?_) (Set.toFinite B)
  refine hB.mem_of_ncard_neighborSet_le (Set.toFinite _) ?_
  rwa [ncard_neighborSet]

/-- If `1 ≤ d` and `ℓ ≤ 2 * d - 1`, then `leakyForcingNumber H.coe ℓ` is at most the number of
vertices of `H` of degree at most `2 * d - 1`. -/
theorem leakyForcingNumber_le_ncard_boundary_gridSubgraph
    {d : ℕ} {n : Fin d → ℕ} (hd : 1 ≤ d) (H : (pathBoxGraph n).Subgraph)
    [∀ v : H.verts, Fintype (H.coe.neighborSet v)] {ℓ : ℕ} (hℓ : ℓ ≤ 2 * d - 1) :
    leakyForcingNumber H.coe ℓ ≤ {v : H.verts | H.coe.degree v ≤ 2 * d - 1}.ncard :=
  leakyForcingNumber_le_of_isLeakyForcingSet
    (isLeakyForcingSet_boundary_gridSubgraph H hd hℓ)

/-- If `1 ≤ d`, the `(2 * d - 1)`-leaky forcing number of a subgraph `H` of `pathBoxGraph n`
equals the number of vertices of `H` of degree at most `2 * d - 1`. -/
theorem leakyForcingNumber_two_mul_sub_one_gridSubgraph
    {d : ℕ} {n : Fin d → ℕ} (hd : 1 ≤ d) (H : (pathBoxGraph n).Subgraph)
    [∀ v : H.verts, Fintype (H.coe.neighborSet v)] :
    leakyForcingNumber H.coe (2 * d - 1) =
      {v : H.verts | H.coe.degree v ≤ 2 * d - 1}.ncard :=
  le_antisymm (leakyForcingNumber_le_ncard_boundary_gridSubgraph hd H le_rfl)
    (ncard_degree_le_le_leakyForcingNumber_gridSubgraph H (2 * d - 1))

/-- If `1 ≤ d`, `ℓ ≤ 2 * d - 1`, and every vertex of a subgraph `H` of `pathBoxGraph n` has
degree at most `ℓ` or equal to `2 * d`, then `leakyForcingNumber H.coe ℓ` equals the number of
vertices of `H` of degree at most `ℓ`. -/
theorem leakyForcingNumber_eq_ncard_degree_le_gridSubgraph
    {d : ℕ} {n : Fin d → ℕ} {H : (pathBoxGraph n).Subgraph}
    [∀ v : H.verts, Fintype (H.coe.neighborSet v)]
    {ℓ : ℕ} (hd : 1 ≤ d) (hℓ : ℓ ≤ 2 * d - 1)
    (hdeg : ∀ v : H.verts, H.coe.degree v ≤ ℓ ∨ H.coe.degree v = 2 * d) :
    leakyForcingNumber H.coe ℓ = {v : H.verts | H.coe.degree v ≤ ℓ}.ncard := by
  have heq : {v : H.verts | H.coe.degree v ≤ 2 * d - 1} = {v : H.verts | H.coe.degree v ≤ ℓ} := by
    ext v
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun hv ↦ ?_, fun hv ↦ hv.trans hℓ⟩
    rcases hdeg v with h1 | h2
    · exact h1
    · omega
  refine le_antisymm ?_ (ncard_degree_le_le_leakyForcingNumber_gridSubgraph H ℓ)
  rw [← heq]
  exact leakyForcingNumber_le_ncard_boundary_gridSubgraph hd H hℓ

end GridLeakyForts

/-! ### 3. Non-Vacuity and Sharpness Checks -/

section Examples

-- Non-vacuity: the 12-vertex induced subgraph of `P_4 □ P_4` obtained by removing the 4 corners
-- has 8 boundary vertices of degree 2 and 4 interior vertices of degree 4, so `Z_{(2)} = 8`.
example :
    let S : Set (∀ _ : Fin 2, Fin 4) :=
      {x | ¬(((x 0).val = 0 ∨ (x 0).val = 3) ∧ ((x 1).val = 0 ∨ (x 1).val = 3))}
    let H : (pathBoxGraph (fun _ : Fin 2 ↦ 4)).Subgraph :=
      (⊤ : (pathBoxGraph (fun _ : Fin 2 ↦ 4)).Subgraph).induce S
    ∀ [∀ v : H.verts, Fintype (H.coe.neighborSet v)],
      leakyForcingNumber H.coe 2 = {v : H.verts | H.coe.degree v ≤ 2}.ncard ∧
        {v : H.verts | H.coe.degree v ≤ 2}.ncard = 8 := by
  classical
  intro S H _
  have fin2 : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  have hdeg4_of : ∀ (v : H.verts),
      (1 ≤ (v.1 0).val ∧ (v.1 0).val ≤ 2) → (1 ≤ (v.1 1).val ∧ (v.1 1).val ≤ 2) →
      H.coe.degree v = 2 * 2 := by
    intro v h0 h1
    refine (degree_subgraph_eq_two_mul_iff v).mpr ⟨fun i ↦ ?_, fun w hadj ↦ ?_⟩
    · rcases fin2 i with rfl | rfl <;> omega
    · refine ⟨v.2, ?_, hadj⟩
      rcases pathBoxGraph_adj.mp hadj with ⟨i, _, hjeq⟩
      rcases fin2 i with rfl | rfl
      · have hw1v := congrArg Fin.val (hjeq 1 (by decide)).symm
        intro hw
        omega
      · have hw0v := congrArg Fin.val (hjeq 0 (by decide)).symm
        intro hw
        omega
  have hdeg : ∀ v : H.verts, H.coe.degree v ≤ 2 ∨ H.coe.degree v = 2 * 2 := by
    intro v
    by_cases hint : (1 ≤ (v.1 0).val ∧ (v.1 0).val ≤ 2) ∧ (1 ≤ (v.1 1).val ∧ (v.1 1).val ≤ 2)
    · exact Or.inr (hdeg4_of v hint.1 hint.2)
    · left
      have hvS : ¬(((v.1 0).val = 0 ∨ (v.1 0).val = 3) ∧
          ((v.1 1).val = 0 ∨ (v.1 1).val = 3)) := v.2
      have hv0lt : (v.1 0).val < 4 := (v.1 0).isLt
      have hv1lt : (v.1 1).val < 4 := (v.1 1).isLt
      have hsub : H.coe.neighborSet v ⊆
          {w : H.verts | w.1 1 = v.1 1} ∪ {w : H.verts | w.1 0 = v.1 0} := by
        intro w hw
        rcases pathBoxGraph_adj.mp (H.coe_adj_sub _ _ hw) with ⟨i, _, hjeq⟩
        rcases fin2 i with rfl | rfl
        · exact Or.inl (hjeq 1 (by decide)).symm
        · exact Or.inr (hjeq 0 (by decide)).symm
      have hss1 : Set.Subsingleton (H.coe.neighborSet v ∩ {w : H.verts | w.1 1 = v.1 1}) := by
        rintro a ⟨ha, ha1⟩ b ⟨hb, hb1⟩
        have ha' := pathBoxGraph_adj.mp (H.coe_adj_sub _ _ ha)
        have hb' := pathBoxGraph_adj.mp (H.coe_adj_sub _ _ hb)
        have haS : ¬(((a.1 0).val = 0 ∨ (a.1 0).val = 3) ∧
            ((a.1 1).val = 0 ∨ (a.1 1).val = 3)) := a.2
        have hbS : ¬(((b.1 0).val = 0 ∨ (b.1 0).val = 3) ∧
            ((b.1 1).val = 0 ∨ (b.1 1).val = 3)) := b.2
        have ha0lt : (a.1 0).val < 4 := (a.1 0).isLt
        have hb0lt : (b.1 0).val < 4 := (b.1 0).isLt
        have ha1v : (a.1 1).val = (v.1 1).val := congrArg Fin.val ha1
        have hb1v : (b.1 1).val = (v.1 1).val := congrArg Fin.val hb1
        rcases ha' with ⟨ia, hia, _⟩; rcases hb' with ⟨ib, hib, _⟩
        rcases fin2 ia with rfl | rfl <;> rcases fin2 ib with rfl | rfl
        · refine Subtype.ext (funext fun k ↦ ?_)
          rcases fin2 k with rfl | rfl
          · exact Fin.ext (by omega)
          · exact ha1.trans hb1.symm
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
      have hss2 : Set.Subsingleton (H.coe.neighborSet v ∩ {w : H.verts | w.1 0 = v.1 0}) := by
        rintro a ⟨ha, ha0⟩ b ⟨hb, hb0⟩
        have ha' := pathBoxGraph_adj.mp (H.coe_adj_sub _ _ ha)
        have hb' := pathBoxGraph_adj.mp (H.coe_adj_sub _ _ hb)
        have haS : ¬(((a.1 0).val = 0 ∨ (a.1 0).val = 3) ∧
            ((a.1 1).val = 0 ∨ (a.1 1).val = 3)) := a.2
        have hbS : ¬(((b.1 0).val = 0 ∨ (b.1 0).val = 3) ∧
            ((b.1 1).val = 0 ∨ (b.1 1).val = 3)) := b.2
        have ha1lt : (a.1 1).val < 4 := (a.1 1).isLt
        have hb1lt : (b.1 1).val < 4 := (b.1 1).isLt
        have ha0v : (a.1 0).val = (v.1 0).val := congrArg Fin.val ha0
        have hb0v : (b.1 0).val = (v.1 0).val := congrArg Fin.val hb0
        rcases ha' with ⟨ia, hia, _⟩; rcases hb' with ⟨ib, hib, _⟩
        rcases fin2 ia with rfl | rfl <;> rcases fin2 ib with rfl | rfl
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · refine Subtype.ext (funext fun k ↦ ?_)
          rcases fin2 k with rfl | rfl
          · exact ha0.trans hb0.symm
          · exact Fin.ext (by omega)
      have hunion : H.coe.neighborSet v =
          (H.coe.neighborSet v ∩ {w : H.verts | w.1 1 = v.1 1}) ∪
            (H.coe.neighborSet v ∩ {w : H.verts | w.1 0 = v.1 0}) := by
        ext w; simp only [Set.mem_union, Set.mem_inter_iff]
        exact ⟨fun hw ↦ (hsub hw).imp (fun h1 ↦ ⟨hw, h1⟩) (fun h0 ↦ ⟨hw, h0⟩),
          fun h ↦ h.elim And.left And.left⟩
      rw [← ncard_neighborSet, hunion]
      exact (Set.ncard_union_le _ _).trans
        (Nat.add_le_add (Set.ncard_le_one_iff_subsingleton.mpr hss1)
          (Set.ncard_le_one_iff_subsingleton.mpr hss2))
  refine ⟨leakyForcingNumber_eq_ncard_degree_le_gridSubgraph (by decide) (by decide) hdeg, ?_⟩
  have hbound : Subtype.val '' {v : H.verts | H.coe.degree v ≤ 2} =
      {x : ∀ _ : Fin 2, Fin 4 |
        ¬(((x 0).val = 0 ∨ (x 0).val = 3) ∧ ((x 1).val = 0 ∨ (x 1).val = 3)) ∧
          ¬((1 ≤ (x 0).val ∧ (x 0).val ≤ 2) ∧ (1 ≤ (x 1).val ∧ (x 1).val ≤ 2))} := by
    ext x
    have hx0lt : (x 0).val < 4 := (x 0).isLt
    have hx1lt : (x 1).val < 4 := (x 1).isLt
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
    constructor
    · rintro ⟨x, hxS, hxdeg, rfl⟩
      refine ⟨hxS, fun hint ↦ ?_⟩
      have h4 := hdeg4_of ⟨x, hxS⟩ hint.1 hint.2
      omega
    · rintro ⟨hxS, hxnot⟩
      refine ⟨x, hxS, ?_, rfl⟩
      rcases hdeg ⟨x, hxS⟩ with hle | heq4
      · exact hle
      · exfalso
        have hint := ((degree_subgraph_eq_two_mul_iff ⟨x, hxS⟩).mp heq4).1
        have h0 := hint 0
        have h1 := hint 1
        dsimp only at h0 h1
        exact hxnot ⟨by omega, by omega⟩
  let e : Bool × Bool × Bool ≃
      {x : ∀ _ : Fin 2, Fin 4 |
        ¬(((x 0).val = 0 ∨ (x 0).val = 3) ∧ ((x 1).val = 0 ∨ (x 1).val = 3)) ∧
          ¬((1 ≤ (x 0).val ∧ (x 0).val ≤ 2) ∧ (1 ≤ (x 1).val ∧ (x 1).val ≤ 2))} :=
    { toFun := fun ⟨b, c, d⟩ ↦
        ⟨fun i ↦
          if i = 0 then
            if b then if d then 1 else 2 else if c then 0 else 3
          else
            if b then if c then 0 else 3 else if d then 1 else 2,
          by cases b <;> cases c <;> cases d <;> decide⟩
      invFun := fun x ↦
        (decide ¬((x.1 0).val = 0 ∨ (x.1 0).val = 3),
         decide ((x.1 0).val = 0 ∨ (x.1 1).val = 0),
         decide ((x.1 0).val = 1 ∨ (x.1 1).val = 1))
      left_inv := fun ⟨b, c, d⟩ ↦ by cases b <;> cases c <;> cases d <;> rfl
      right_inv := fun ⟨x, hx⟩ ↦ by
        have hx0lt : (x 0).val < 4 := (x 0).isLt
        have hx1lt : (x 1).val < 4 := (x 1).isLt
        dsimp only [Set.mem_ofPred_eq] at hx
        refine Subtype.ext (funext fun k ↦ ?_)
        rcases fin2 k with rfl | rfl <;>
          simp only [Fin.isValue, Fin.ext_iff] <;>
          split_ifs <;>
          simp only [decide_eq_true_eq] at * <;> omega }
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, hbound, ← Nat.card_coe_set_eq,
    Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_bool]

-- Sharpness: the hypothesis `ℓ ≤ 2 * d - 1` cannot be relaxed to `ℓ = 2 * d`, as witnessed by the
-- interior singleton `{1}` in `P_3`, which is a `2`-leaky fort containing no vertex of degree ≤ 1.
example :
    let H : (pathBoxGraph (fun _ : Fin 1 ↦ 3)).Subgraph := ⊤
    let v : H.verts := ⟨fun _ ↦ 1, trivial⟩
    ∀ [Fintype H.verts] [DecidableRel H.coe.Adj],
      IsLeakyFort H.coe (2 * 1) {v} ∧
        ¬ (∃ u ∈ ({v} : Set H.verts), H.coe.degree u ≤ 2 * 1 - 1) := by
  intro H v _ _
  have hv : H.coe.degree v = 2 * 1 := by
    refine (degree_subgraph_eq_two_mul_iff v).mpr ⟨fun i ↦ ?_, fun _ hadj ↦ hadj⟩
    rw [Fin.eq_zero i]
    decide
  refine ⟨isLeakyFort_singleton_of_degree_le (by omega), ?_⟩
  rintro ⟨u, hu, hle⟩
  rw [Set.mem_singleton_iff] at hu
  subst hu
  omega

end Examples

end PaperLib.Combinatorics.Grid
