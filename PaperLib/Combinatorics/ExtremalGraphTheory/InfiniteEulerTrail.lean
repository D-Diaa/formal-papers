module

public import PaperLib.Combinatorics.Grid.IntLattice
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

import Mathlib.Algebra.BigOperators.Fin

/-!
# Two-Way Infinite Euler Trails and Walk Splicing

We define two-way infinite Euler trails (`SimpleGraph.IsTwoWayInfiniteEulerTrail`), establish the
base cases `n = 0` and `n = 1` on the canonical integer lattice graph
`SimpleGraph.intLatticeGraph n` (`PaperLib.Combinatorics.Grid.IntLattice`), and build the
general infrastructure for constructing two-way infinite Euler trails by splicing closed trails
along a two-way infinite backbone path.

## Main declarations

- `SimpleGraph.IsTwoWayInfiniteEulerTrail`: a map `w : ℤ → V` traversing consecutive edges of `G`
  such that every edge of `G` appears at a unique integer step `k : ℤ`.
- `SimpleGraph.isTwoWayInfiniteEulerTrail_def` / `SimpleGraph.isTwoWayInfiniteEulerTrail_iff`:
  definitional unfolding and characterization.
- `SimpleGraph.not_isTwoWayInfiniteEulerTrail_of_finite`: no graph on a finite vertex type admits
  a two-way infinite Euler trail.
- `SimpleGraph.not_exists_isTwoWayInfiniteEulerTrail_intLatticeGraph_zero`: the `0`-dimensional
  integer lattice graph admits no two-way infinite Euler trail.
- `SimpleGraph.intLatticeGraph_one_exists_isTwoWayInfiniteEulerTrail`: the `1`-dimensional
  integer lattice graph `ℤ` admits a two-way infinite Euler trail.
- `SimpleGraph.Walk.splice` / `SimpleGraph.Walk.splice_def`: splicing a closed walk `WK` at a
  vertex on a closed walk `W`, with edge-permutation and trail-preservation API
  (`Walk.edges_splice_perm`, `Walk.IsTrail.splice`, `Walk.mem_edges_splice_iff`).
- `SimpleGraph.infinite_reachable_of_unique_odd_degree`: in a locally finite graph, a vertex of
  odd degree whose other reachable vertices all have even degree lies in an infinite connected
  component.
- `SimpleGraph.exists_isTwoWayInfiniteEulerTrail_of_backbone_walks`: general backbone-splicing
  theorem turning an edge-disjoint covering family of closed trails attached to the nonnegative
  vertices of an injective two-way infinite path into a two-way infinite Euler trail of `G`.
-/

public section

namespace SimpleGraph

/-! ### Two-way infinite Euler trails -/

/-- A map `w : ℤ → V` is a two-way infinite Euler trail in `G` if consecutive vertices are
adjacent in `G` and every edge of `G` is traversed at a unique integer index `k : ℤ`. -/
def IsTwoWayInfiniteEulerTrail {V : Type*} (G : SimpleGraph V) (w : ℤ → V) : Prop :=
  (∀ k : ℤ, G.Adj (w k) (w (k + 1))) ∧
    ∀ e ∈ G.edgeSet, ∃! k : ℤ, s(w k, w (k + 1)) = e

/-- Definitional unfolding of `SimpleGraph.IsTwoWayInfiniteEulerTrail`. -/
theorem isTwoWayInfiniteEulerTrail_def {V : Type*} (G : SimpleGraph V) (w : ℤ → V) :
    IsTwoWayInfiniteEulerTrail G w ↔
      (∀ k : ℤ, G.Adj (w k) (w (k + 1))) ∧
        ∀ e ∈ G.edgeSet, ∃! k : ℤ, s(w k, w (k + 1)) = e :=
  Iff.rfl

/-- Characterization of `SimpleGraph.IsTwoWayInfiniteEulerTrail`. -/
theorem isTwoWayInfiniteEulerTrail_iff {V : Type*} (G : SimpleGraph V) (w : ℤ → V) :
    IsTwoWayInfiniteEulerTrail G w ↔
      (∀ k : ℤ, G.Adj (w k) (w (k + 1))) ∧
        ∀ e ∈ G.edgeSet, ∃! k : ℤ, s(w k, w (k + 1)) = e :=
  Iff.rfl

/-- Consecutive vertices along a two-way infinite Euler trail are adjacent in `G`. -/
theorem IsTwoWayInfiniteEulerTrail.adj {V : Type*} {G : SimpleGraph V} {w : ℤ → V}
    (h : IsTwoWayInfiniteEulerTrail G w) (k : ℤ) : G.Adj (w k) (w (k + 1)) :=
  h.1 k

/-- Every edge of `G` is traversed at a unique integer step along a two-way infinite Euler trail. -/
theorem IsTwoWayInfiniteEulerTrail.existsUnique_edge {V : Type*} {G : SimpleGraph V} {w : ℤ → V}
    (h : IsTwoWayInfiniteEulerTrail G w) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃! k : ℤ, s(w k, w (k + 1)) = e :=
  h.2 e he

/-- No graph on a finite vertex type admits a two-way infinite Euler trail, since the step map
injects `ℤ` into the finite edge set. -/
theorem not_isTwoWayInfiniteEulerTrail_of_finite {V : Type*} [Finite V]
    (G : SimpleGraph V) (w : ℤ → V) : ¬IsTwoWayInfiniteEulerTrail G w := by
  intro h
  let step : ℤ → Sym2 V := fun k ↦ s(w k, w (k + 1))
  have hinj : Function.Injective step := by
    intro k₁ k₂ hEq
    have hmem : step k₂ ∈ G.edgeSet := h.adj k₂
    obtain ⟨k₀, -, huniq⟩ := h.existsUnique_edge hmem
    exact (huniq k₁ hEq).trans (huniq k₂ rfl).symm
  exact Set.infinite_range_of_injective hinj (Set.toFinite (Set.range step))

/-- The empty graph on any vertex type admits no two-way infinite Euler trail. -/
theorem not_isTwoWayInfiniteEulerTrail_bot {V : Type*} (w : ℤ → V) :
    ¬IsTwoWayInfiniteEulerTrail (⊥ : SimpleGraph V) w :=
  fun h ↦ h.adj 0

/-! ### Base cases on the integer lattice graph -/

/-- The `0`-dimensional integer lattice graph admits no two-way infinite Euler trail. -/
theorem not_exists_isTwoWayInfiniteEulerTrail_intLatticeGraph_zero :
    ¬∃ w : ℤ → (Fin 0 → ℤ), IsTwoWayInfiniteEulerTrail (intLatticeGraph 0) w :=
  fun ⟨w, hw⟩ ↦ not_isTwoWayInfiniteEulerTrail_of_finite (intLatticeGraph 0) w hw

/-- The `1`-dimensional integer lattice graph admits a two-way infinite Euler trail. -/
theorem intLatticeGraph_one_exists_isTwoWayInfiniteEulerTrail :
    ∃ w : ℤ → (Fin 1 → ℤ), IsTwoWayInfiniteEulerTrail (intLatticeGraph 1) w := by
  let w : ℤ → (Fin 1 → ℤ) := fun k _ ↦ k
  refine ⟨w, ?_, ?_⟩
  · intro k
    rw [intLatticeGraph_adj]
    simp [w]
  · intro e he
    refine Sym2.ind (fun u v huv ↦ ?_) e he
    have hadj : |u 0 - v 0| = 1 := by
      have h' : (intLatticeGraph 1).Adj u v := huv
      rw [intLatticeGraph_adj, Fin.sum_univ_one] at h'
      exact h'
    have hu_eq : w (u 0) = u := by
      ext i; rw [Fin.eq_zero i]
    have hv_eq : w (v 0) = v := by
      ext i; rw [Fin.eq_zero i]
    have w_inj : Function.Injective w := fun _ _ h ↦ congrFun h 0
    have hdiff : v 0 = u 0 + 1 ∨ u 0 = v 0 + 1 := by
      rcases abs_cases (u 0 - v 0) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    rcases hdiff with hv | hu
    · refine ⟨u 0, ?_, ?_⟩
      · dsimp only
        rw [hu_eq, ← hv, hv_eq]
      · intro k hk
        rw [← hu_eq, ← hv_eq, hv, Sym2.eq_iff] at hk
        rcases hk with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact w_inj h1
        · have c1 := w_inj h1
          have c2 := w_inj h2
          omega
    · refine ⟨v 0, ?_, ?_⟩
      · dsimp only
        rw [hv_eq, ← hu, hu_eq, Sym2.eq_swap]
      · intro k hk
        rw [← hu_eq, ← hv_eq, hu, Sym2.eq_iff] at hk
        rcases hk with ⟨h1, h2⟩ | ⟨h1, _⟩
        · have c1 := w_inj h1
          have c2 := w_inj h2
          omega
        · exact w_inj h1

/-! ### Walk splicing and locally finite odd-degree components -/

/-- Splice a closed walk `WK` based at `w` into a closed walk `W` containing `w` in its support. -/
def Walk.splice {V : Type*} {G : SimpleGraph V} [DecidableEq V] {v w : V}
    (W : G.Walk v v) (h : w ∈ W.support) (WK : G.Walk w w) : G.Walk v v :=
  ((W.takeUntil w h).append WK).append (W.dropUntil w h)

/-- Definitional equation for `SimpleGraph.Walk.splice`. -/
theorem Walk.splice_def {V : Type*} {G : SimpleGraph V} [DecidableEq V] {v w : V}
    (W : G.Walk v v) (h : w ∈ W.support) (WK : G.Walk w w) :
    W.splice h WK = ((W.takeUntil w h).append WK).append (W.dropUntil w h) := by
  rfl

/-- The edge list of `Walk.splice W h WK` is a permutation of `W.edges ++ WK.edges`. -/
theorem Walk.edges_splice_perm {V : Type*} {G : SimpleGraph V} [DecidableEq V] {v w : V}
    (W : G.Walk v v) (h : w ∈ W.support) (WK : G.Walk w w) :
    (W.splice h WK).edges.Perm (W.edges ++ WK.edges) := by
  rw [Walk.splice_def]
  have hspec : (W.takeUntil w h).append (W.dropUntil w h) = W := W.take_spec h
  have h1 : (((W.takeUntil w h).append WK).append (W.dropUntil w h)).edges =
      (W.takeUntil w h).edges ++ WK.edges ++ (W.dropUntil w h).edges := by
    simp only [Walk.edges_append, List.append_assoc]
  rw [h1]
  have h2 : W.edges = (W.takeUntil w h).edges ++ (W.dropUntil w h).edges := by
    nth_rw 1 [← hspec]
    rw [Walk.edges_append]
  rw [h2, List.append_assoc, List.append_assoc]
  exact List.Perm.append_left _ List.perm_append_comm

/-- Splicing two edge-disjoint closed trails yields a closed trail. -/
theorem Walk.IsTrail.splice {V : Type*} {G : SimpleGraph V} [DecidableEq V] {v w : V}
    {W : G.Walk v v} (h : w ∈ W.support) {WK : G.Walk w w}
    (hW : W.IsTrail) (hWK : WK.IsTrail) (hdisj : ∀ e ∈ W.edges, e ∉ WK.edges) :
    (W.splice h WK).IsTrail := by
  rw [Walk.isTrail_def]
  refine (W.edges_splice_perm h WK).nodup_iff.mpr
    (List.nodup_append.mpr ⟨hW.edges_nodup, hWK.edges_nodup, ?_⟩)
  intro a ha b hb hab
  subst hab
  exact hdisj a ha hb

/-- Membership of an edge in a spliced walk. -/
theorem Walk.mem_edges_splice_iff {V : Type*} {G : SimpleGraph V} [DecidableEq V] {v w : V}
    (W : G.Walk v v) (h : w ∈ W.support) (WK : G.Walk w w) (e : Sym2 V) :
    e ∈ (W.splice h WK).edges ↔ e ∈ W.edges ∨ e ∈ WK.edges := by
  rw [(W.edges_splice_perm h WK).mem_iff, List.mem_append]

/-- In a locally finite graph, if `u` has odd degree and every other vertex reachable from `u`
has even degree, then the connected component of `u` is infinite. -/
theorem infinite_reachable_of_unique_odd_degree {V : Type*} (G : SimpleGraph V)
    [∀ z : V, Fintype (G.neighborSet z)] (u : V) (hu_odd : ¬Even (G.degree u))
    (hz_even : ∀ z : V, G.Reachable u z → z ≠ u → Even (G.degree z)) :
    Set.Infinite {z : V | G.Reachable u z} := by
  classical
  intro hfin
  let K : Finset V := hfin.toFinset
  have hmem_K : ∀ z : V, z ∈ K ↔ G.Reachable u z := fun _ ↦ hfin.mem_toFinset
  let G_K : SimpleGraph K := G.induce (K : Set V)
  have hdeg_eq : ∀ x : K, G_K.degree x = G.degree x.val := by
    intro x
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun (y : K) _ ↦ y.val) ?_ ?_ ?_
    · intro y hy
      rw [mem_neighborFinset] at hy ⊢
      exact hy
    · intro _ _ _ _ h
      exact Subtype.ext h
    · intro w hw
      rw [mem_neighborFinset] at hw
      have hwK : w ∈ K := (hmem_K w).mpr (((hmem_K x.val).mp x.2).trans hw.reachable)
      exact ⟨⟨w, hwK⟩, (mem_neighborFinset G_K x ⟨w, hwK⟩).mpr hw, rfl⟩
  let uK : K := ⟨u, (hmem_K u).mpr Reachable.rfl⟩
  have hset : Finset.univ.filter (fun x : K ↦ Odd (G_K.degree x)) = {uK} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hdeg_eq,
      ← Nat.not_even_iff_odd]
    constructor
    · intro hne
      by_contra hxu
      exact hne (hz_even x.val ((hmem_K x.val).mp x.2) fun h ↦ hxu (Subtype.ext h))
    · rintro rfl
      exact hu_odd
  have heven := G_K.even_card_odd_degree_vertices
  change Even (Finset.univ.filter (fun x : K ↦ Odd (G_K.degree x))).card at heven
  rw [hset, Finset.card_singleton] at heven
  exact absurd heven (by decide)

/-! ### Backbone splicing into a two-way infinite Euler trail -/

private lemma walk_edges_get {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (j : ℕ) (hj : j < p.length) :
    p.edges[j]'(by rw [p.length_edges]; exact hj) = s(p.getVert j, p.getVert (j + 1)) := by
  induction p generalizing j with
  | nil => simp only [Walk.length_nil, not_lt_zero] at hj
  | cons _ p' ih =>
    cases j with
    | zero =>
      simp only [Walk.edges_cons, List.getElem_cons_zero, Walk.getVert_zero, zero_add,
        Walk.getVert_cons_succ]
    | succ k =>
      simp only [Walk.edges_cons, List.getElem_cons_succ, ih k (Nat.lt_of_succ_lt_succ hj),
        Walk.getVert_cons_succ]

private lemma walk_trail_mem_edges_iff_existsUnique {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.IsTrail) (e : Sym2 V) :
    e ∈ p.edges ↔ ∃! j : ℕ, j < p.length ∧ s(p.getVert j, p.getVert (j + 1)) = e := by
  constructor
  · intro he
    rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
    have hj' : j < p.length := by rwa [← p.length_edges]
    refine ⟨j, ⟨hj', (walk_edges_get p j hj').symm⟩, ?_⟩
    rintro k ⟨hk', hkeq⟩
    have hk : k < p.edges.length := by rwa [p.length_edges]
    have heq_elem : p.edges[k]'hk = p.edges[j]'hj := by
      rw [walk_edges_get p k hk']
      exact hkeq
    exact (List.Nodup.getElem_inj_iff hp.edges_nodup).mp heq_elem
  · rintro ⟨j, ⟨hj, rfl⟩, _⟩
    rw [← walk_edges_get p j hj]
    exact List.getElem_mem _

private def cumTime {V : Type*} {H : SimpleGraph V} {b : ℤ → V}
    (W : ∀ m : ℕ, H.Walk (b m) (b m)) : ℕ → ℕ
  | 0 => 0
  | m + 1 => cumTime W m + (W m).length + 1

private lemma cumTime_strictMono {V : Type*} {H : SimpleGraph V} {b : ℤ → V}
    (W : ∀ m : ℕ, H.Walk (b m) (b m)) : StrictMono (cumTime W) :=
  strictMono_nat_of_lt_succ fun _ ↦ by
    simp only [cumTime, Order.lt_add_one_iff, le_add_iff_nonneg_right, zero_le]

private def findBlock {V : Type*} {H : SimpleGraph V} {b : ℤ → V}
    (W : ∀ m : ℕ, H.Walk (b m) (b m)) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let m := findBlock W k
    if k + 1 < cumTime W (m + 1) then m else m + 1

private lemma findBlock_spec {V : Type*} {H : SimpleGraph V} {b : ℤ → V}
    (W : ∀ m : ℕ, H.Walk (b m) (b m)) (k : ℕ) :
    cumTime W (findBlock W k) ≤ k ∧ k < cumTime W (findBlock W k + 1) := by
  induction k with
  | zero =>
    simp only [findBlock, cumTime, Std.le_refl, zero_add, lt_add_iff_pos_left,
      Order.lt_add_one_iff, zero_le, and_self]
  | succ k ih =>
    simp only [findBlock]
    split_ifs with hlt
    · exact ⟨by omega, hlt⟩
    · have heq : k + 1 = cumTime W (findBlock W k + 1) := by omega
      rw [heq]
      exact ⟨le_rfl, cumTime_strictMono W (lt_add_one _)⟩

private lemma findBlock_unique {V : Type*} {H : SimpleGraph V} {b : ℤ → V}
    (W : ∀ m : ℕ, H.Walk (b m) (b m)) (k m : ℕ)
    (h1 : cumTime W m ≤ k) (h2 : k < cumTime W (m + 1)) :
    findBlock W k = m := by
  have hspec := findBlock_spec W k
  by_contra hne
  rcases lt_trichotomy (findBlock W k) m with hlt | heq | hgt
  · have : cumTime W (findBlock W k + 1) ≤ cumTime W m :=
      (cumTime_strictMono W).monotone (Nat.succ_le_of_lt hlt)
    omega
  · exact hne heq
  · have : cumTime W (m + 1) ≤ cumTime W (findBlock W k) :=
      (cumTime_strictMono W).monotone (Nat.succ_le_of_lt hgt)
    omega

private lemma findBlock_at_cumTime_add {V : Type*} {H : SimpleGraph V} {b : ℤ → V}
    (W : ∀ m : ℕ, H.Walk (b m) (b m)) (m j : ℕ) (hj : j ≤ (W m).length) :
    findBlock W (cumTime W m + j) = m := by
  refine findBlock_unique W (cumTime W m + j) m (Nat.le_add_right _ _) ?_
  simp only [cumTime]
  omega

private def backboneWalk {V : Type*} {H : SimpleGraph V} (b : ℤ → V)
    (W : ∀ m : ℕ, H.Walk (b m) (b m)) (k : ℤ) : V :=
  if k < 0 then
    b k
  else
    let kn := k.toNat
    let m := findBlock W kn
    (W m).getVert (kn - cumTime W m)

private lemma backboneWalk_neg {V : Type*} {H : SimpleGraph V} (b : ℤ → V)
    (W : ∀ m : ℕ, H.Walk (b m) (b m)) {k : ℤ} (hk : k < 0) :
    backboneWalk b W k = b k := by
  simp only [backboneWalk, hk, ↓reduceIte]

private lemma backboneWalk_zero {V : Type*} {H : SimpleGraph V} (b : ℤ → V)
    (W : ∀ m : ℕ, H.Walk (b m) (b m)) :
    backboneWalk b W 0 = b 0 := by
  simp only [backboneWalk, lt_self_iff_false, ↓reduceIte, Int.toNat_zero, findBlock,
    Int.cast_ofNat_Int, cumTime, tsub_self, Walk.getVert_zero]

private lemma backboneWalk_of_nat {V : Type*} {H : SimpleGraph V} (b : ℤ → V)
    (W : ∀ m : ℕ, H.Walk (b m) (b m)) (k : ℕ) :
    backboneWalk b W k = (W (findBlock W k)).getVert (k - cumTime W (findBlock W k)) := by
  simp only [backboneWalk, Int.toNat_natCast, ite_eq_right_iff, isEmpty_Prop, not_lt,
    Nat.cast_nonneg, IsEmpty.forall_iff]

private lemma backboneWalk_neg_step_edge {V : Type*} {H : SimpleGraph V} (b : ℤ → V)
    (W : ∀ m : ℕ, H.Walk (b m) (b m)) {k : ℤ} (hk_neg : k < 0) :
    s(backboneWalk b W k, backboneWalk b W (k + 1)) = s(b k, b (k + 1)) := by
  rcases lt_or_eq_of_le (Int.le_sub_one_of_lt hk_neg) with hlt_m1 | rfl
  · rw [backboneWalk_neg b W hk_neg, backboneWalk_neg b W (by omega : k + 1 < 0)]
  · change s(backboneWalk b W (-1), backboneWalk b W 0) = s(b (-1), b (-1 + 1))
    rw [backboneWalk_neg b W (by omega : (-1 : ℤ) < 0), backboneWalk_zero b W, neg_add_cancel]

private lemma backboneWalk_step_nat {V : Type*} {H : SimpleGraph V} (b : ℤ → V)
    (W : ∀ m : ℕ, H.Walk (b m) (b m)) (k : ℕ) :
    let m := findBlock W k
    let j := k - cumTime W m
    (j < (W m).length ∧ backboneWalk b W k = (W m).getVert j ∧
      backboneWalk b W (k + 1) = (W m).getVert (j + 1)) ∨
    (j = (W m).length ∧ backboneWalk b W k = b m ∧
      backboneWalk b W (k + 1) = b (m + 1)) := by
  let m := findBlock W k
  let j := k - cumTime W m
  have hspec := findBlock_spec W k
  change cumTime W m ≤ k ∧ k < cumTime W (m + 1) at hspec
  have hj_le : j ≤ (W m).length := by
    simp only [cumTime] at hspec
    omega
  rcases lt_or_eq_of_le hj_le with hj_lt | hj_eq
  · left
    refine ⟨hj_lt, backboneWalk_of_nat b W k, ?_⟩
    have hcast : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast, backboneWalk_of_nat b W (k + 1)]
    have hfb : findBlock W (k + 1) = m := by
      have : k + 1 = cumTime W m + (j + 1) := by omega
      rw [this]
      exact findBlock_at_cumTime_add W m (j + 1) (by omega)
    have hsub : (k + 1) - cumTime W m = j + 1 := by omega
    rw [hfb, hsub]
  · right
    refine ⟨hj_eq, ?_, ?_⟩
    · rw [backboneWalk_of_nat b W k]
      change (W m).getVert j = b m
      rw [hj_eq, Walk.getVert_length]
    · have hcast : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; rfl
      rw [hcast, backboneWalk_of_nat b W (k + 1)]
      have hk1 : k + 1 = cumTime W (m + 1) + 0 := by
        simp only [cumTime]
        omega
      have hfb : findBlock W (k + 1) = m + 1 := by
        rw [hk1]
        exact findBlock_at_cumTime_add W (m + 1) 0 (Nat.zero_le _)
      rw [hfb]
      have hsub : (k + 1) - cumTime W (m + 1) = 0 := by omega
      rw [hsub, Walk.getVert_zero]
      push_cast
      rfl

/-- **Backbone-splicing theorem for two-way infinite Euler trails**: given an injective two-way
infinite path `b : ℤ → V` in `G` and pairwise edge-disjoint closed trails `W m` based at `b m`
(`m : ℕ`) in the residual graph obtained by deleting the backbone edges, if the trails `W m` cover
every residual edge then `G` admits a two-way infinite Euler trail. -/
theorem exists_isTwoWayInfiniteEulerTrail_of_backbone_walks {V : Type*} (G : SimpleGraph V)
    (b : ℤ → V) (hb_inj : Function.Injective b) (hb_adj : ∀ m : ℤ, G.Adj (b m) (b (m + 1)))
    (W : ∀ m : ℕ, (G.deleteEdges (Set.range fun k : ℤ ↦ s(b k, b (k + 1)))).Walk (b m) (b m))
    (hTrail : ∀ m, (W m).IsTrail)
    (hDisj : ∀ m₁ m₂, m₁ ≠ m₂ → ∀ e ∈ (W m₁).edges, e ∉ (W m₂).edges)
    (hCover : ∀ e ∈ (G.deleteEdges (Set.range fun k : ℤ ↦ s(b k, b (k + 1)))).edgeSet,
      ∃ m, e ∈ (W m).edges) :
    ∃ w : ℤ → V, IsTwoWayInfiniteEulerTrail G w := by
  let bEdge : ℤ → Sym2 V := fun k ↦ s(b k, b (k + 1))
  have hbEdge_inj : Function.Injective bEdge := by
    intro k₁ k₂ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hb_inj h1
    · have c1 := hb_inj h1
      have c2 := hb_inj h2
      omega
  refine ⟨backboneWalk b W, ?_, ?_⟩
  · intro k
    by_cases hk_neg : k < 0
    · rcases lt_or_eq_of_le (Int.le_sub_one_of_lt hk_neg) with hlt_m1 | rfl
      · rw [backboneWalk_neg b W hk_neg, backboneWalk_neg b W (by omega : k + 1 < 0)]
        exact hb_adj k
      · change G.Adj (backboneWalk b W (-1)) (backboneWalk b W 0)
        rw [backboneWalk_neg b W (by omega : (-1 : ℤ) < 0), backboneWalk_zero b W]
        simpa using hb_adj (-1)
    · lift k to ℕ using not_lt.mp hk_neg with kn
      rcases backboneWalk_step_nat b W kn with ⟨hj_lt, h1, h2⟩ | ⟨_, h1, h2⟩
      · rw [h1, h2]
        exact (deleteEdges_adj.mp ((W (findBlock W kn)).adj_getVert_succ hj_lt)).1
      · rw [h1, h2]
        exact hb_adj (findBlock W kn)
  · intro e he
    by_cases heb : e ∈ Set.range bEdge
    · rcases heb with ⟨m, rfl⟩
      by_cases hm_neg : m < 0
      · refine ⟨m, backboneWalk_neg_step_edge b W hm_neg, ?_⟩
        intro k hk
        by_cases hk_neg : k < 0
        · rw [backboneWalk_neg_step_edge b W hk_neg] at hk
          exact hbEdge_inj hk
        · lift k to ℕ using not_lt.mp hk_neg with kn
          rcases backboneWalk_step_nat b W kn with ⟨hj_lt, h1, h2⟩ | ⟨_, h1, h2⟩
          · rw [h1, h2] at hk
            have hadj_res := (W (findBlock W kn)).adj_getVert_succ hj_lt
            rw [deleteEdges_adj] at hadj_res
            exact absurd (hk ▸ Set.mem_range_self m) hadj_res.2
          · rw [h1, h2] at hk
            have : (findBlock W kn : ℤ) = m := hbEdge_inj hk
            omega
      · lift m to ℕ using not_lt.mp hm_neg with mn
        let k0 : ℕ := cumTime W mn + (W mn).length
        refine ⟨(k0 : ℤ), ?_, ?_⟩
        · dsimp only
          have hfb0 : findBlock W k0 = mn := findBlock_at_cumTime_add W mn (W mn).length le_rfl
          have hj0 : k0 - cumTime W mn = (W mn).length := by omega
          rcases backboneWalk_step_nat b W k0 with ⟨hj_lt, _, _⟩ | ⟨_, h1, h2⟩
          · rw [hfb0, hj0] at hj_lt; omega
          · rw [h1, h2, hfb0]
        · intro k hk
          by_cases hk_neg : k < 0
          · rw [backboneWalk_neg_step_edge b W hk_neg] at hk
            have : k = (mn : ℤ) := hbEdge_inj hk
            omega
          · lift k to ℕ using not_lt.mp hk_neg with kn
            rcases backboneWalk_step_nat b W kn with ⟨hj_lt, h1, h2⟩ | ⟨hj_eq, h1, h2⟩
            · rw [h1, h2] at hk
              have hadj_res := (W (findBlock W kn)).adj_getVert_succ hj_lt
              rw [deleteEdges_adj] at hadj_res
              exact absurd (hk ▸ Set.mem_range_self (mn : ℤ)) hadj_res.2
            · rw [h1, h2] at hk
              have hmn : findBlock W kn = mn := by
                have := hbEdge_inj hk
                omega
              have hspec := findBlock_spec W kn
              rw [hmn] at hspec hj_eq
              have : kn = cumTime W mn + (W mn).length := by omega
              exact congrArg Nat.cast this
    · have he_res : e ∈ (G.deleteEdges (Set.range bEdge)).edgeSet := by
        rw [edgeSet_deleteEdges]
        exact ⟨he, heb⟩
      rcases hCover e he_res with ⟨mn, he_in_Wmn⟩
      rcases (walk_trail_mem_edges_iff_existsUnique (W mn) (hTrail mn) e).mp he_in_Wmn with
        ⟨jn, ⟨hjn_lt, hjn_eq⟩, hjn_uniq⟩
      let k0 : ℕ := cumTime W mn + jn
      refine ⟨(k0 : ℤ), ?_, ?_⟩
      · dsimp only
        have hfb0 : findBlock W k0 = mn :=
          findBlock_at_cumTime_add W mn jn (le_of_lt hjn_lt)
        have hj0 : k0 - cumTime W mn = jn := by omega
        rcases backboneWalk_step_nat b W k0 with ⟨_, h1, h2⟩ | ⟨hj_eq, _, _⟩
        · rw [h1, h2, hfb0, hj0]
          exact hjn_eq
        · rw [hfb0, hj0] at hj_eq
          omega
      · intro k hk
        by_cases hk_neg : k < 0
        · rw [backboneWalk_neg_step_edge b W hk_neg] at hk
          exact absurd (hk.symm ▸ Set.mem_range_self k) heb
        · lift k to ℕ using not_lt.mp hk_neg with kn
          rcases backboneWalk_step_nat b W kn with ⟨hj_lt, h1, h2⟩ | ⟨_, h1, h2⟩
          · rw [h1, h2] at hk
            let mk := findBlock W kn
            let jk := kn - cumTime W mk
            have he_in_mk : e ∈ (W mk).edges := by
              rw [walk_trail_mem_edges_iff_existsUnique (W mk) (hTrail mk) e]
              rcases (walk_trail_mem_edges_iff_existsUnique (W mk) (hTrail mk)
                  s((W mk).getVert jk, (W mk).getVert (jk + 1))).mp
                (by rw [← walk_edges_get (W mk) jk hj_lt]; exact List.getElem_mem _) with
                ⟨j', ⟨hj'_lt, hj'_eq⟩, hj'_uniq⟩
              exact ⟨j', ⟨hj'_lt, hj'_eq.trans hk⟩,
                fun z hz ↦ hj'_uniq z ⟨hz.1, hz.2.trans hk.symm⟩⟩
            have hmk_eq : mk = mn := by
              by_contra hne
              exact hDisj mk mn hne e he_in_mk he_in_Wmn
            have hjk_eq : jk = jn := by
              refine hjn_uniq jk ?_
              have hj_lt' : jk < (W mn).length := hmk_eq ▸ hj_lt
              refine ⟨hj_lt', ?_⟩
              have hh : s((W mk).getVert jk, (W mk).getVert (jk + 1)) =
                  s((W mn).getVert jk, (W mn).getVert (jk + 1)) := by rw [hmk_eq]
              rw [← hh]
              exact hk
            have hspec := findBlock_spec W kn
            change cumTime W mk ≤ kn ∧ kn < cumTime W (mk + 1) at hspec
            have hkn_eq : kn = cumTime W mn + jn := by
              have : kn = cumTime W mk + jk := (Nat.add_sub_cancel' hspec.1).symm
              rw [this, hmk_eq, hjk_eq]
            exact congrArg Nat.cast hkn_eq
          · rw [h1, h2] at hk
            exact absurd (hk.symm ▸ Set.mem_range_self (findBlock W kn : ℤ)) heb

end SimpleGraph
