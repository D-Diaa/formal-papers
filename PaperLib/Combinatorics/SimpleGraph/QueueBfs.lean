module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Discrete FIFO Queue Breadth-First Search on Finite Simple Graphs

This module develops a canonical, terminating discrete FIFO queue breadth-first search (BFS) on
finite simple graphs `G : SimpleGraph V` (`[Fintype V] [DecidableEq V] [DecidableRel G.Adj]`):

1. **FIFO queue BFS loop and edge-check counter (`SimpleGraph.bfsQueueLoop`,
   `SimpleGraph.bfsQueueEdgeChecksLoop`, `SimpleGraph.bfsQueueSearch`,
   `SimpleGraph.bfsQueueEdgeChecks`)**: structurally recursive fuel-bounded BFS over a FIFO vertex
   queue and visited finset, with full equational API (`_zero`, `_nil`, `_cons`, `_def`, and
   zero-hop target lemmas).
2. **Soundness, reachability, completeness, and shortest-hop optimality
   (`SimpleGraph.start_mem_bfsQueueSearch_snd`,
   `SimpleGraph.isTarget_of_bfsQueueSearch_fst_eq_some`,
   `SimpleGraph.mem_visited_of_bfsQueueSearch_fst_eq_some`,
   `SimpleGraph.reachable_of_mem_bfsQueueSearch_snd`,
   `SimpleGraph.reachable_of_bfsQueueSearch_fst_eq_some`,
   `SimpleGraph.mem_bfsQueueSearch_snd_iff_reachable_of_fst_eq_none`,
   `SimpleGraph.bfsQueueSearch_fst_isSome_iff`,
   `SimpleGraph.dist_le_of_bfsQueueSearch_fst_eq_some`)**: complete characterization of search
   success in terms of target reachability, exact visited-component recovery on unsuccessful search,
   and shortest-path optimality via FIFO queue distance monotonicity.
3. **Degree-bounded complexity bounds (`SimpleGraph.bfsQueueEdgeChecks_le_sum_degree`,
   `SimpleGraph.card_ball_le_sum_pow`, `SimpleGraph.card_bfsQueueSearch_snd_le_sum_pow`,
   `SimpleGraph.bfsQueueEdgeChecks_le_mul_sum_pow`)**: linear degree-sum bound on edge inspections,
   geometric-series volume bound on graph metric balls, and degree-bounded bounds on visited
   vertices and neighbor inspections when a target lies at distance at most $K$.
4. **Nontrivial concrete witnesses (`SimpleGraph.bfsQueueSearch_pathGraph_four_nearest`,
   `SimpleGraph.exists_bfsQueueSearch_disconnected_fin_three_none`,
   `SimpleGraph.bfsQueueSearch_pathGraph_three_start_target`)**: verification of nearest-target
   selection on `pathGraph 4`, unreachable-target termination on a disconnected graph on `Fin 3`,
   and zero-hop termination with zero edge checks on `pathGraph 3`.

## Main declarations

- `SimpleGraph.bfsQueueLoop`, `SimpleGraph.bfsQueueEdgeChecksLoop`, `SimpleGraph.bfsQueueSearch`,
  `SimpleGraph.bfsQueueEdgeChecks`
- `SimpleGraph.start_mem_bfsQueueSearch_snd`,
  `SimpleGraph.isTarget_of_bfsQueueSearch_fst_eq_some`,
  `SimpleGraph.mem_visited_of_bfsQueueSearch_fst_eq_some`,
  `SimpleGraph.reachable_of_mem_bfsQueueSearch_snd`,
  `SimpleGraph.reachable_of_bfsQueueSearch_fst_eq_some`,
  `SimpleGraph.mem_bfsQueueSearch_snd_iff_reachable_of_fst_eq_none`,
  `SimpleGraph.bfsQueueSearch_fst_isSome_iff`,
  `SimpleGraph.dist_le_of_bfsQueueSearch_fst_eq_some`
- `SimpleGraph.bfsQueueEdgeChecks_le_sum_degree`, `SimpleGraph.card_ball_le_sum_pow`,
  `SimpleGraph.card_bfsQueueSearch_snd_le_sum_pow`,
  `SimpleGraph.bfsQueueEdgeChecks_le_mul_sum_pow`
- `SimpleGraph.bfsQueueSearch_pathGraph_four_nearest`,
  `SimpleGraph.exists_bfsQueueSearch_disconnected_fin_three_none`,
  `SimpleGraph.bfsQueueSearch_pathGraph_three_start_target`
-/

@[expose] public section

namespace SimpleGraph

/-! ### FIFO Queue BFS Definitions and Equational API -/

section QueueBfsDefs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Fuel-bounded discrete FIFO queue breadth-first search loop on a finite simple graph `G`.
At each step it dequeues the head vertex `u`, terminates with `(some u, visited)` if
`isTarget u = true`, and otherwise appends all unvisited neighbors of `u` to the back of the queue
and inserts `G.neighborFinset u` into `visited`. -/
noncomputable def bfsQueueLoop (isTarget : V → Bool) :
    ℕ → List V → Finset V → Option V × Finset V
  | 0, _, visited => (none, visited)
  | _ + 1, [], visited => (none, visited)
  | fuel + 1, u :: rest, visited =>
      if isTarget u = true then
        (some u, visited)
      else
        let fresh := (G.neighborFinset u).toList.filter (fun w ↦ decide (w ∉ visited))
        bfsQueueLoop isTarget fuel (rest ++ fresh) (visited ∪ G.neighborFinset u)

/-- Fuel-bounded neighbor-inspection counter paired with `SimpleGraph.bfsQueueLoop`. Each expanded
non-target vertex `u` contributes `G.degree u` edge checks. -/
noncomputable def bfsQueueEdgeChecksLoop (isTarget : V → Bool) :
    ℕ → List V → Finset V → ℕ
  | 0, _, _ => 0
  | _ + 1, [], _ => 0
  | fuel + 1, u :: rest, visited =>
      if isTarget u = true then
        0
      else
        let fresh := (G.neighborFinset u).toList.filter (fun w ↦ decide (w ∉ visited))
        G.degree u +
          bfsQueueEdgeChecksLoop isTarget fuel (rest ++ fresh) (visited ∪ G.neighborFinset u)

@[simp, grind =]
theorem bfsQueueLoop_zero (isTarget : V → Bool) (queue : List V) (visited : Finset V) :
    G.bfsQueueLoop isTarget 0 queue visited = (none, visited) := rfl

@[simp, grind =]
theorem bfsQueueLoop_nil (isTarget : V → Bool) (fuel : ℕ) (visited : Finset V) :
    G.bfsQueueLoop isTarget fuel [] visited = (none, visited) := by
  cases fuel <;> rfl

@[simp, grind =]
theorem bfsQueueLoop_cons (isTarget : V → Bool) (fuel : ℕ) (u : V) (rest : List V)
    (visited : Finset V) :
    G.bfsQueueLoop isTarget (fuel + 1) (u :: rest) visited =
      if isTarget u = true then
        (some u, visited)
      else
        let fresh := (G.neighborFinset u).toList.filter (fun w ↦ decide (w ∉ visited))
        G.bfsQueueLoop isTarget fuel (rest ++ fresh) (visited ∪ G.neighborFinset u) := rfl

@[simp, grind =]
theorem bfsQueueEdgeChecksLoop_zero (isTarget : V → Bool) (queue : List V) (visited : Finset V) :
    G.bfsQueueEdgeChecksLoop isTarget 0 queue visited = 0 := rfl

@[simp, grind =]
theorem bfsQueueEdgeChecksLoop_nil (isTarget : V → Bool) (fuel : ℕ) (visited : Finset V) :
    G.bfsQueueEdgeChecksLoop isTarget fuel [] visited = 0 := by
  cases fuel <;> rfl

@[simp, grind =]
theorem bfsQueueEdgeChecksLoop_cons (isTarget : V → Bool) (fuel : ℕ) (u : V) (rest : List V)
    (visited : Finset V) :
    G.bfsQueueEdgeChecksLoop isTarget (fuel + 1) (u :: rest) visited =
      if isTarget u = true then
        0
      else
        let fresh := (G.neighborFinset u).toList.filter (fun w ↦ decide (w ∉ visited))
        G.degree u +
          G.bfsQueueEdgeChecksLoop isTarget fuel (rest ++ fresh) (visited ∪ G.neighborFinset u) :=
  rfl

/-- Terminating discrete FIFO queue breadth-first search on `G` starting from `start` for a vertex
satisfying `isTarget`, returning the discovered target (if any) and the finset of visited vertices.
The fuel `Fintype.card V + 1` is strictly sufficient to exhaust the connected component of
`start`. -/
noncomputable def bfsQueueSearch (start : V) (isTarget : V → Bool) : Option V × Finset V :=
  G.bfsQueueLoop isTarget (Fintype.card V + 1) [start] {start}

theorem bfsQueueSearch_def (start : V) (isTarget : V → Bool) :
    G.bfsQueueSearch start isTarget =
      G.bfsQueueLoop isTarget (Fintype.card V + 1) [start] {start} := rfl

/-- Total number of neighbor inspections performed by `SimpleGraph.bfsQueueSearch` starting from
`start` with target predicate `isTarget`. -/
noncomputable def bfsQueueEdgeChecks (start : V) (isTarget : V → Bool) : ℕ :=
  G.bfsQueueEdgeChecksLoop isTarget (Fintype.card V + 1) [start] {start}

theorem bfsQueueEdgeChecks_def (start : V) (isTarget : V → Bool) :
    G.bfsQueueEdgeChecks start isTarget =
      G.bfsQueueEdgeChecksLoop isTarget (Fintype.card V + 1) [start] {start} := rfl

end QueueBfsDefs

section QueueBfsZeroHop

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

@[simp, grind =]
theorem bfsQueueSearch_of_isTarget_true {start : V} {isTarget : V → Bool}
    (ht : isTarget start = true) :
    G.bfsQueueSearch start isTarget = (some start, {start}) := by
  rw [bfsQueueSearch_def, bfsQueueLoop_cons, ht]
  simp

@[simp, grind =]
theorem bfsQueueEdgeChecks_of_isTarget_true {start : V} {isTarget : V → Bool}
    (ht : isTarget start = true) :
    G.bfsQueueEdgeChecks start isTarget = 0 := by
  rw [bfsQueueEdgeChecks_def, bfsQueueEdgeChecksLoop_cons, ht]
  simp

end QueueBfsZeroHop

/-! ### Internal BFS Loop Invariants -/

section BasicInvariants

variable {V : Type*} {G : SimpleGraph V}

private structure BfsInv (G : SimpleGraph V) (start : V) (isTarget : V → Bool)
    (queue : List V) (visited : Finset V) : Prop where
  start_mem : start ∈ visited
  nodup : queue.Nodup
  queue_sub : ∀ v ∈ queue, v ∈ visited
  reach : ∀ v ∈ visited, G.Reachable start v
  expanded_closed : ∀ v ∈ visited, v ∉ queue → ∀ w, G.Adj v w → w ∈ visited
  expanded_not_target : ∀ v ∈ visited, v ∉ queue → isTarget v = false
  sorted : queue.Pairwise (fun a b ↦ G.dist start a ≤ G.dist start b)
  diam_le_one : ∀ a ∈ queue, ∀ b ∈ queue, G.dist start b ≤ G.dist start a + 1
  closer_expanded : ∀ u ∈ queue.head?, ∀ z,
    G.Reachable start z → G.dist start z < G.dist start u → z ∈ visited ∧ z ∉ queue

private lemma bfsInv_init (G : SimpleGraph V) (start : V) (isTarget : V → Bool) :
    BfsInv G start isTarget [start] {start} where
  start_mem := Finset.mem_singleton_self start
  nodup := List.nodup_singleton start
  queue_sub v hv := by simpa using hv
  reach v hv := by rw [Finset.mem_singleton.mp hv]
  expanded_closed v hv hnv := False.elim (hnv (by simpa using hv))
  expanded_not_target v hv hnv := False.elim (hnv (by simpa using hv))
  sorted := List.pairwise_singleton _ _
  diam_le_one a ha b hb := by
    simp only [List.mem_singleton] at ha hb
    simp [ha, hb]
  closer_expanded u hu z _ hlt := by
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hu
    subst hu
    simp at hlt

private lemma exists_adj_dist_pred {start z : V} {m : ℕ}
    (hr : G.Reachable start z) (hd : G.dist start z = m + 1) :
    ∃ y, G.Reachable start y ∧ G.dist start y = m ∧ G.Adj y z := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  have hrev_len : p.reverse.length = m + 1 := by rw [Walk.length_reverse, hp, hd]
  cases hrev : p.reverse with
  | nil => simp [hrev] at hrev_len
  | @cons _ y _ hadj q =>
    have hq_len : q.length = m := by rw [hrev, Walk.length_cons] at hrev_len; omega
    have hry : G.Reachable start y := q.reverse.reachable
    have hdy_le : G.dist start y ≤ m := by
      calc G.dist start y ≤ q.reverse.length := dist_le q.reverse
      _ = m := by rw [Walk.length_reverse, hq_len]
    have hdz_le : G.dist start z ≤ G.dist start y + 1 := by
      calc G.dist start z ≤ G.dist start y + G.dist y z :=
            hadj.symm.reachable.dist_triangle_right start
      _ = G.dist start y + 1 := by rw [dist_eq_one_iff_adj.mpr hadj.symm]
    exact ⟨y, hry, by omega, hadj.symm⟩

private lemma BfsInv.mem_visited_of_dist_le_head {start u z : V} {isTarget : V → Bool}
    {rest : List V} {visited : Finset V}
    (hinv : BfsInv G start isTarget (u :: rest) visited)
    (hrz : G.Reachable start z) (hdz : G.dist start z ≤ G.dist start u) :
    z ∈ visited := by
  cases h : G.dist start z with
  | zero => exact ((hrz.dist_eq_zero_iff.mp h).symm) ▸ hinv.start_mem
  | succ m =>
    obtain ⟨y, hry, hdy, hadj⟩ := exists_adj_dist_pred hrz h
    have ⟨hy_vis, hy_notq⟩ := hinv.closer_expanded u (by simp) y hry (by omega)
    exact hinv.expanded_closed y hy_vis hy_notq z hadj

private lemma BfsInv.dist_fresh_eq {start u w : V} {isTarget : V → Bool}
    {rest : List V} {visited : Finset V}
    (hinv : BfsInv G start isTarget (u :: rest) visited)
    (hadj : G.Adj u w) (hnw : w ∉ visited) :
    G.dist start w = G.dist start u + 1 := by
  have hrw : G.Reachable start w := (hinv.reach u (hinv.queue_sub u (by simp))).trans hadj.reachable
  have hle : G.dist start w ≤ G.dist start u + 1 := by
    calc G.dist start w ≤ G.dist start u + G.dist u w := hadj.reachable.dist_triangle_right start
    _ = G.dist start u + 1 := by rw [dist_eq_one_iff_adj.mpr hadj]
  have hgt : ¬ G.dist start w ≤ G.dist start u := fun h ↦
    hnw (hinv.mem_visited_of_dist_le_head hrw h)
  omega

private lemma mem_of_closed_reachable {start v : V} {visited : Finset V}
    (hstart : start ∈ visited) (hclosed : ∀ a ∈ visited, ∀ b, G.Adj a b → b ∈ visited)
    (hr : G.Reachable start v) : v ∈ visited := by
  obtain ⟨p⟩ := hr
  have hwalk : ∀ {a b : V}, G.Walk a b → a ∈ visited → b ∈ visited := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons x y _ hadj _ ih => exact fun hx ↦ ih (hclosed x hx y hadj)
  exact hwalk p hstart

private lemma dist_head_le_of_target {start u t : V} {isTarget : V → Bool}
    {rest : List V} {visited : Finset V} {K : ℕ}
    (hinv : BfsInv G start isTarget (u :: rest) visited)
    (htt : isTarget t = true) (hrt : G.Reachable start t) (hdist : G.dist start t ≤ K) :
    G.dist start u ≤ K := by
  by_contra hgt
  push Not at hgt
  have ⟨ht_vis, ht_notq⟩ := hinv.closer_expanded u (by simp) t hrt (by omega)
  have hfalse := hinv.expanded_not_target t ht_vis ht_notq
  rw [htt] at hfalse
  cases hfalse

end BasicInvariants

section LoopInvariants

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma mem_fresh_iff {u w : V} {visited : Finset V} :
    w ∈ (G.neighborFinset u).toList.filter (fun x ↦ decide (x ∉ visited)) ↔
      G.Adj u w ∧ w ∉ visited := by
  simp [mem_neighborFinset]

private lemma BfsInv.step {start u : V} {isTarget : V → Bool}
    {rest : List V} {visited : Finset V}
    (hinv : BfsInv G start isTarget (u :: rest) visited) (hu : isTarget u = false) :
    let fresh := (G.neighborFinset u).toList.filter (fun w ↦ decide (w ∉ visited))
    BfsInv G start isTarget (rest ++ fresh) (visited ∪ G.neighborFinset u) := by
  intro fresh
  have hnodup_cons := List.nodup_cons.mp hinv.nodup
  have hfresh_nodup : fresh.Nodup := (Finset.nodup_toList _).filter _
  have hfresh_dist : ∀ w ∈ fresh, G.dist start w = G.dist start u + 1 := fun w hw ↦
    hinv.dist_fresh_eq (mem_fresh_iff.mp hw).1 (mem_fresh_iff.mp hw).2
  have hrest_ge : ∀ v ∈ rest, G.dist start u ≤ G.dist start v :=
    (List.pairwise_cons.mp hinv.sorted).1
  have hrest_le : ∀ v ∈ rest, G.dist start v ≤ G.dist start u + 1 := fun v hv ↦
    hinv.diam_le_one u (by simp) v (by simp [hv])
  have hsorted' : (rest ++ fresh).Pairwise (fun a b ↦ G.dist start a ≤ G.dist start b) :=
    List.pairwise_append.mpr
      ⟨(List.pairwise_cons.mp hinv.sorted).2,
        List.pairwise_iff_getElem.mpr (fun i j hi hj _ ↦ by
          rw [hfresh_dist _ (List.getElem_mem hi), hfresh_dist _ (List.getElem_mem hj)]),
        fun a ha b hb ↦ by rw [hfresh_dist b hb]; exact hrest_le a ha⟩
  have hprev_expanded : ∀ v ∈ visited ∪ G.neighborFinset u, v ∉ rest ++ fresh →
      v = u ∨ (v ∈ visited ∧ v ∉ u :: rest) := by
    intro v hv hnv
    rw [List.mem_append, not_or] at hnv
    by_cases hvu : v = u
    · exact Or.inl hvu
    · right
      have hv_vis : v ∈ visited := by
        rcases Finset.mem_union.mp hv with h | h
        · exact h
        · by_contra hnv_vis
          exact hnv.2 (mem_fresh_iff.mpr ⟨(mem_neighborFinset G u v).mp h, hnv_vis⟩)
      exact ⟨hv_vis, by simp [hvu, hnv.1]⟩
  refine
    { start_mem := Finset.mem_union_left _ hinv.start_mem
      nodup := List.nodup_append.mpr ⟨hnodup_cons.2, hfresh_nodup, fun a ha b hb hab ↦ by
        subst hab; exact (mem_fresh_iff.mp hb).2 (hinv.queue_sub a (by simp [ha]))⟩
      queue_sub := fun v hv ↦ by
        rcases List.mem_append.mp hv with h | h
        · exact Finset.mem_union_left _ (hinv.queue_sub v (by simp [h]))
        · exact Finset.mem_union_right _
            ((mem_neighborFinset G u v).mpr (mem_fresh_iff.mp h).1)
      reach := fun v hv ↦ by
        rcases Finset.mem_union.mp hv with h | h
        · exact hinv.reach v h
        · exact (hinv.reach u (hinv.queue_sub u (by simp))).trans
            ((mem_neighborFinset G u v).mp h).reachable
      expanded_closed := fun v hv hnv w hadj ↦ by
        rcases hprev_expanded v hv hnv with rfl | ⟨hv_vis, hv_notq⟩
        · exact Finset.mem_union_right _ ((mem_neighborFinset G v w).mpr hadj)
        · exact Finset.mem_union_left _ (hinv.expanded_closed v hv_vis hv_notq w hadj)
      expanded_not_target := fun v hv hnv ↦ by
        rcases hprev_expanded v hv hnv with rfl | ⟨hv_vis, hv_notq⟩
        · exact hu
        · exact hinv.expanded_not_target v hv_vis hv_notq
      sorted := hsorted'
      diam_le_one := fun a ha b hb ↦ by
        have ha_ge : G.dist start u ≤ G.dist start a := by
          rcases List.mem_append.mp ha with h | h
          · exact hrest_ge a h
          · rw [hfresh_dist a h]; omega
        have hb_le : G.dist start b ≤ G.dist start u + 1 := by
          rcases List.mem_append.mp hb with h | h
          · exact hrest_le b h
          · rw [hfresh_dist b h]
        omega
      closer_expanded := fun u' hu' z hrz hlt ↦ ?_ }
  have hhead_le_all : ∀ x ∈ rest ++ fresh, G.dist start u' ≤ G.dist start x := by
    cases hq : rest ++ fresh with
    | nil => simp [hq] at hu'
    | cons hd tl =>
      simp only [hq, List.head?_cons, Option.mem_def, Option.some.injEq] at hu'
      rw [hq] at hsorted'
      intro x hx
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · rw [hu']
      · rw [← hu']
        exact (List.pairwise_cons.mp hsorted').1 x hx
  have hu'_le : G.dist start u' ≤ G.dist start u + 1 := by
    rcases List.mem_append.mp (List.mem_of_head? hu') with h | h
    · exact hrest_le u' h
    · rw [hfresh_dist u' h]
  have hz_vis : z ∈ visited := hinv.mem_visited_of_dist_le_head hrz (by omega)
  refine ⟨Finset.mem_union_left _ hz_vis, fun hz_q ↦ ?_⟩
  have := hhead_le_all z hz_q
  omega

private lemma sdiff_toFinset_step {u : V} {rest : List V} {visited : Finset V}
    (hnodup : (u :: rest).Nodup) (hsub : ∀ v ∈ u :: rest, v ∈ visited) :
    let fresh := (G.neighborFinset u).toList.filter (fun w ↦ decide (w ∉ visited))
    (visited ∪ G.neighborFinset u) \ (rest ++ fresh).toFinset =
      insert u (visited \ (u :: rest).toFinset) := by
  intro fresh
  have hu_not_rest : u ∉ rest := (List.nodup_cons.mp hnodup).1
  ext v
  simp only [fresh, Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset, List.mem_append, not_or,
    Finset.mem_insert, List.mem_cons, mem_fresh_iff, mem_neighborFinset]
  constructor
  · rintro ⟨hv, hnv_rest, hnv_fresh⟩
    by_cases hvu : v = u
    · exact Or.inl hvu
    · right
      refine ⟨?_, hvu, hnv_rest⟩
      rcases hv with h | h
      · exact h
      · by_contra hnv_vis
        exact hnv_fresh ⟨h, hnv_vis⟩
  · rintro (rfl | ⟨hv_vis, hvu, hnv_rest⟩)
    · exact ⟨Or.inl (hsub v (by simp)), hu_not_rest, fun h ↦ h.2 (hsub v (by simp))⟩
    · exact ⟨Or.inl hv_vis, hnv_rest, fun h ↦ h.2 hv_vis⟩

private lemma card_sdiff_toFinset_step {u : V} {rest : List V} {visited : Finset V}
    (hnodup : (u :: rest).Nodup) (hsub : ∀ v ∈ u :: rest, v ∈ visited) :
    let fresh := (G.neighborFinset u).toList.filter (fun w ↦ decide (w ∉ visited))
    ((visited ∪ G.neighborFinset u) \ (rest ++ fresh).toFinset).card =
      (visited \ (u :: rest).toFinset).card + 1 := by
  intro fresh
  rw [sdiff_toFinset_step (G := G) hnodup hsub, Finset.card_insert_of_notMem (by simp)]

private lemma sum_sdiff_step_eq {S : Finset V} {u : V} {rest : List V} {visited : Finset V}
    (hnodup : (u :: rest).Nodup) (hsub : ∀ v ∈ u :: rest, v ∈ visited) (hu : u ∈ S)
    (f : V → ℕ) :
    let fresh := (G.neighborFinset u).toList.filter (fun w ↦ decide (w ∉ visited))
    ∑ v ∈ S \ (visited \ (u :: rest).toFinset), f v =
      f u + ∑ v ∈ S \ ((visited ∪ G.neighborFinset u) \ (rest ++ fresh).toFinset), f v := by
  intro fresh
  have hsdiff :
      S \ (visited \ (u :: rest).toFinset) =
        insert u (S \ ((visited ∪ G.neighborFinset u) \ (rest ++ fresh).toFinset)) := by
    rw [sdiff_toFinset_step (G := G) hnodup hsub]
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
    by_cases hvu : v = u
    · subst hvu; simp [hu]
    · simp [hvu]
  have hu_not :
      u ∉ S \ ((visited ∪ G.neighborFinset u) \ (rest ++ fresh).toFinset) := by
    rw [sdiff_toFinset_step (G := G) hnodup hsub]
    simp
  rw [hsdiff, Finset.sum_insert hu_not]

private lemma bfsQueueLoop_subset_snd (isTarget : V → Bool) :
    ∀ (fuel : ℕ) (queue : List V) (visited : Finset V),
      visited ⊆ (G.bfsQueueLoop isTarget fuel queue visited).2
  | 0, _, _ => Finset.Subset.rfl
  | _ + 1, [], _ => Finset.Subset.rfl
  | fuel + 1, u :: rest, visited => by
    rw [bfsQueueLoop_cons]
    split_ifs
    · exact Finset.Subset.rfl
    · exact Finset.subset_union_left.trans (bfsQueueLoop_subset_snd isTarget fuel _ _)

private lemma isTarget_of_bfsQueueLoop_fst_eq_some (isTarget : V → Bool) {t : V} :
    ∀ (fuel : ℕ) (queue : List V) (visited : Finset V),
      (G.bfsQueueLoop isTarget fuel queue visited).1 = some t → isTarget t = true
  | 0, _, _, h => by simp at h
  | _ + 1, [], _, h => by simp at h
  | fuel + 1, u :: rest, visited, h => by
    rw [bfsQueueLoop_cons] at h
    split_ifs at h with hu
    · simp only [Option.some.injEq] at h; exact h ▸ hu
    · exact isTarget_of_bfsQueueLoop_fst_eq_some isTarget fuel _ _ h

private lemma mem_snd_of_bfsQueueLoop_fst_eq_some (isTarget : V → Bool) {t : V} :
    ∀ (fuel : ℕ) (queue : List V) (visited : Finset V),
      (∀ v ∈ queue, v ∈ visited) →
      (G.bfsQueueLoop isTarget fuel queue visited).1 = some t →
      t ∈ (G.bfsQueueLoop isTarget fuel queue visited).2
  | 0, _, _, _, h => by simp at h
  | _ + 1, [], _, _, h => by simp at h
  | fuel + 1, u :: rest, visited, hsub, h => by
    rw [bfsQueueLoop_cons] at h ⊢
    split_ifs at h ⊢
    · simp only [Option.some.injEq] at h; exact h ▸ hsub u (by simp)
    · refine mem_snd_of_bfsQueueLoop_fst_eq_some isTarget fuel _ _ (fun v hv ↦ ?_) h
      rcases List.mem_append.mp hv with hv | hv
      · exact Finset.mem_union_left _ (hsub v (by simp [hv]))
      · exact Finset.mem_union_right _
          ((mem_neighborFinset G u v).mpr (mem_fresh_iff.mp hv).1)

private lemma reachable_of_mem_bfsQueueLoop_snd {start : V} {isTarget : V → Bool} :
    ∀ (fuel : ℕ) (queue : List V) (visited : Finset V),
      BfsInv G start isTarget queue visited →
      ∀ v ∈ (G.bfsQueueLoop isTarget fuel queue visited).2, G.Reachable start v
  | 0, _, _, hinv, v, hv => hinv.reach v hv
  | _ + 1, [], _, hinv, v, hv => hinv.reach v hv
  | fuel + 1, u :: rest, visited, hinv, v, hv => by
    rw [bfsQueueLoop_cons] at hv
    split_ifs at hv with hu
    · exact hinv.reach v hv
    · exact reachable_of_mem_bfsQueueLoop_snd fuel _ _
        (hinv.step (Bool.eq_false_iff.mpr hu)) v hv

private lemma dist_le_of_bfsQueueLoop_fst_eq_some {start t₀ t : V} {isTarget : V → Bool} :
    ∀ (fuel : ℕ) (queue : List V) (visited : Finset V),
      BfsInv G start isTarget queue visited →
      (G.bfsQueueLoop isTarget fuel queue visited).1 = some t₀ →
      G.Reachable start t → isTarget t = true →
      G.dist start t₀ ≤ G.dist start t
  | 0, _, _, _, h, _, _ => by simp at h
  | _ + 1, [], _, _, h, _, _ => by simp at h
  | fuel + 1, u :: rest, visited, hinv, h, hrt, htt => by
    rw [bfsQueueLoop_cons] at h
    split_ifs at h with hu
    · simp only [Option.some.injEq] at h
      subst h
      exact dist_head_le_of_target hinv htt hrt le_rfl
    · exact dist_le_of_bfsQueueLoop_fst_eq_some fuel _ _
        (hinv.step (Bool.eq_false_iff.mpr hu)) h hrt htt

private lemma complete_of_bfsQueueLoop_fst_eq_none {start : V} {isTarget : V → Bool} :
    ∀ (fuel : ℕ) (queue : List V) (visited : Finset V),
      BfsInv G start isTarget queue visited →
      Fintype.card V ≤ (visited \ queue.toFinset).card + fuel →
      (G.bfsQueueLoop isTarget fuel queue visited).1 = none →
      (∀ w, G.Reachable start w → w ∈ (G.bfsQueueLoop isTarget fuel queue visited).2) ∧
        (∀ v ∈ (G.bfsQueueLoop isTarget fuel queue visited).2, isTarget v = false)
  | 0, queue, visited, hinv, hfuel, _ => by
    have hq_nil : queue = [] := by
      cases queue with
      | nil => rfl
      | cons u rest =>
        exfalso
        have hcard := Finset.card_le_card
          (Finset.subset_univ (insert u (visited \ (u :: rest).toFinset)))
        rw [Finset.card_insert_of_notMem (by simp), Finset.card_univ] at hcard
        omega
    subst hq_nil
    simp only [bfsQueueLoop_zero]
    exact ⟨fun w hrw ↦ mem_of_closed_reachable hinv.start_mem
        (fun a ha b hab ↦ hinv.expanded_closed a ha (by simp) b hab) hrw,
      fun v hv ↦ hinv.expanded_not_target v hv (by simp)⟩
  | _ + 1, [], visited, hinv, _, _ => by
    simp only [bfsQueueLoop_nil]
    exact ⟨fun w hrw ↦ mem_of_closed_reachable hinv.start_mem
        (fun a ha b hab ↦ hinv.expanded_closed a ha (by simp) b hab) hrw,
      fun v hv ↦ hinv.expanded_not_target v hv (by simp)⟩
  | fuel + 1, u :: rest, visited, hinv, hfuel, hnone => by
    rw [bfsQueueLoop_cons] at hnone ⊢
    by_cases hu : isTarget u = true
    · simp [hu] at hnone
    · rw [ite_eq_right hu] at hnone ⊢
      have hfuel' :
          Fintype.card V ≤
            ((visited ∪ G.neighborFinset u) \
              (rest ++ (G.neighborFinset u).toList.filter
                (fun w ↦ decide (w ∉ visited))).toFinset).card + fuel := by
        rw [card_sdiff_toFinset_step (G := G) hinv.nodup hinv.queue_sub]
        omega
      exact complete_of_bfsQueueLoop_fst_eq_none fuel _ _
        (hinv.step (Bool.eq_false_iff.mpr hu)) hfuel' hnone

private lemma bfsQueueEdgeChecksLoop_le_sum_degree {start : V} {isTarget : V → Bool} :
    ∀ (fuel : ℕ) (queue : List V) (visited : Finset V),
      BfsInv G start isTarget queue visited →
      G.bfsQueueEdgeChecksLoop isTarget fuel queue visited ≤
        ∑ v ∈ (G.bfsQueueLoop isTarget fuel queue visited).2 \ (visited \ queue.toFinset),
          G.degree v
  | 0, _, _, _ => Nat.zero_le _
  | _ + 1, [], _, _ => Nat.zero_le _
  | fuel + 1, u :: rest, visited, hinv => by
    rw [bfsQueueEdgeChecksLoop_cons, bfsQueueLoop_cons]
    split_ifs with hu
    · exact Nat.zero_le _
    · dsimp only
      set fresh := (G.neighborFinset u).toList.filter (fun w ↦ decide (w ∉ visited))
      have hih := bfsQueueEdgeChecksLoop_le_sum_degree fuel (rest ++ fresh)
        (visited ∪ G.neighborFinset u) (hinv.step (Bool.eq_false_iff.mpr hu))
      have hu_fin : u ∈ (G.bfsQueueLoop isTarget fuel (rest ++ fresh)
          (visited ∪ G.neighborFinset u)).2 :=
        bfsQueueLoop_subset_snd isTarget fuel _ _
          (Finset.mem_union_left _ (hinv.queue_sub u (by simp)))
      rw [sum_sdiff_step_eq (G := G) hinv.nodup hinv.queue_sub hu_fin (fun v ↦ G.degree v)]
      exact Nat.add_le_add_left hih _

private lemma dist_le_succ_of_mem_bfsQueueLoop_snd {start t : V} {isTarget : V → Bool} {K : ℕ}
    (htt : isTarget t = true) (hrt : G.Reachable start t) (hdist : G.dist start t ≤ K) :
    ∀ (fuel : ℕ) (queue : List V) (visited : Finset V),
      BfsInv G start isTarget queue visited →
      (∀ v ∈ visited, G.dist start v ≤ K + 1) →
      ∀ v ∈ (G.bfsQueueLoop isTarget fuel queue visited).2, G.dist start v ≤ K + 1
  | 0, _, _, _, hvis, v, hv => hvis v hv
  | _ + 1, [], _, _, hvis, v, hv => hvis v hv
  | fuel + 1, u :: rest, visited, hinv, hvis, v, hv => by
    rw [bfsQueueLoop_cons] at hv
    split_ifs at hv with hu
    · exact hvis v hv
    · have hdu : G.dist start u ≤ K := dist_head_le_of_target hinv htt hrt hdist
      refine dist_le_succ_of_mem_bfsQueueLoop_snd htt hrt hdist fuel _ _
        (hinv.step (Bool.eq_false_iff.mpr hu)) (fun w hw ↦ ?_) v hv
      rcases Finset.mem_union.mp hw with hw | hw
      · exact hvis w hw
      · have hadj : G.Adj u w := (mem_neighborFinset G u w).mp hw
        calc G.dist start w ≤ G.dist start u + G.dist u w :=
              hadj.reachable.dist_triangle_right start
        _ = G.dist start u + 1 := by rw [dist_eq_one_iff_adj.mpr hadj]
        _ ≤ K + 1 := Nat.add_le_add_right hdu 1

private lemma bfsQueueEdgeChecksLoop_le_sum_degree_ball {start t : V} {isTarget : V → Bool}
    {K : ℕ} (htt : isTarget t = true) (hrt : G.Reachable start t) (hdist : G.dist start t ≤ K) :
    ∀ (fuel : ℕ) (queue : List V) (visited : Finset V),
      BfsInv G start isTarget queue visited →
      G.bfsQueueEdgeChecksLoop isTarget fuel queue visited ≤
        ∑ v ∈ (Finset.univ.filter fun w ↦ G.Reachable start w ∧ G.dist start w ≤ K) \
            (visited \ queue.toFinset),
          G.degree v
  | 0, _, _, _ => Nat.zero_le _
  | _ + 1, [], _, _ => Nat.zero_le _
  | fuel + 1, u :: rest, visited, hinv => by
    rw [bfsQueueEdgeChecksLoop_cons]
    split_ifs with hu
    · exact Nat.zero_le _
    · dsimp only
      set fresh := (G.neighborFinset u).toList.filter (fun w ↦ decide (w ∉ visited))
      have hih := bfsQueueEdgeChecksLoop_le_sum_degree_ball htt hrt hdist fuel (rest ++ fresh)
        (visited ∪ G.neighborFinset u) (hinv.step (Bool.eq_false_iff.mpr hu))
      have hu_B : u ∈ Finset.univ.filter fun w ↦ G.Reachable start w ∧ G.dist start w ≤ K :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, hinv.reach u (hinv.queue_sub u (by simp)),
          dist_head_le_of_target hinv htt hrt hdist⟩
      rw [sum_sdiff_step_eq (G := G) hinv.nodup hinv.queue_sub hu_B (fun v ↦ G.degree v)]
      exact Nat.add_le_add_left hih _

end LoopInvariants

/-! ### Soundness, Reachability, Completeness, and Shortest-Path Optimality -/

section CoreTheorems

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The start vertex always belongs to the visited finset returned by `bfsQueueSearch`. -/
theorem start_mem_bfsQueueSearch_snd (start : V) (isTarget : V → Bool) :
    start ∈ (G.bfsQueueSearch start isTarget).2 := by
  rw [bfsQueueSearch_def]
  exact bfsQueueLoop_subset_snd isTarget (Fintype.card V + 1) [start] {start}
    (Finset.mem_singleton_self start)

/-- **Soundness of `bfsQueueSearch`**: any vertex returned as `some t` satisfies
`isTarget t = true`. -/
theorem isTarget_of_bfsQueueSearch_fst_eq_some {start t : V} {isTarget : V → Bool}
    (hsome : (G.bfsQueueSearch start isTarget).1 = some t) :
    isTarget t = true := by
  rw [bfsQueueSearch_def] at hsome
  exact isTarget_of_bfsQueueLoop_fst_eq_some isTarget (Fintype.card V + 1) [start] {start} hsome

/-- Any vertex returned as `some t` by `bfsQueueSearch` belongs to its visited finset. -/
theorem mem_visited_of_bfsQueueSearch_fst_eq_some {start t : V} {isTarget : V → Bool}
    (hsome : (G.bfsQueueSearch start isTarget).1 = some t) :
    t ∈ (G.bfsQueueSearch start isTarget).2 := by
  rw [bfsQueueSearch_def] at hsome ⊢
  exact mem_snd_of_bfsQueueLoop_fst_eq_some isTarget (Fintype.card V + 1) [start] {start}
    (fun v hv ↦ by simpa using hv) hsome

/-- Every vertex in the visited finset of `bfsQueueSearch` is reachable from `start`. -/
theorem reachable_of_mem_bfsQueueSearch_snd {start v : V} {isTarget : V → Bool}
    (hv : v ∈ (G.bfsQueueSearch start isTarget).2) :
    G.Reachable start v := by
  rw [bfsQueueSearch_def] at hv
  exact reachable_of_mem_bfsQueueLoop_snd (Fintype.card V + 1) [start] {start}
    (bfsInv_init G start isTarget) v hv

/-- Any vertex returned as `some t` by `bfsQueueSearch` is reachable from `start`. -/
theorem reachable_of_bfsQueueSearch_fst_eq_some {start t : V} {isTarget : V → Bool}
    (hsome : (G.bfsQueueSearch start isTarget).1 = some t) :
    G.Reachable start t :=
  reachable_of_mem_bfsQueueSearch_snd (mem_visited_of_bfsQueueSearch_fst_eq_some hsome)

/-- When `bfsQueueSearch` returns `none`, its visited finset is precisely the connected component of
`start`. -/
theorem mem_bfsQueueSearch_snd_iff_reachable_of_fst_eq_none {start v : V} {isTarget : V → Bool}
    (hnone : (G.bfsQueueSearch start isTarget).1 = none) :
    v ∈ (G.bfsQueueSearch start isTarget).2 ↔ G.Reachable start v := by
  refine ⟨reachable_of_mem_bfsQueueSearch_snd, fun hr ↦ ?_⟩
  rw [bfsQueueSearch_def] at hnone ⊢
  have hcomp := complete_of_bfsQueueLoop_fst_eq_none (Fintype.card V + 1) [start] {start}
    (bfsInv_init G start isTarget) (by simp) hnone
  exact hcomp.1 v hr

/-- **Completeness of `bfsQueueSearch`**: the search succeeds (`isSome`) if and only if there exists
a vertex `t` reachable from `start` satisfying `isTarget t = true`. -/
theorem bfsQueueSearch_fst_isSome_iff {start : V} {isTarget : V → Bool} :
    (G.bfsQueueSearch start isTarget).1.isSome ↔ ∃ t, G.Reachable start t ∧ isTarget t = true := by
  constructor
  · intro hsome
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hsome
    exact ⟨t, reachable_of_bfsQueueSearch_fst_eq_some ht,
      isTarget_of_bfsQueueSearch_fst_eq_some ht⟩
  · rintro ⟨t, hrt, htt⟩
    cases hres : (G.bfsQueueSearch start isTarget).1 with
    | some _ => rfl
    | none =>
      exfalso
      rw [bfsQueueSearch_def] at hres
      have hcomp := complete_of_bfsQueueLoop_fst_eq_none (Fintype.card V + 1) [start] {start}
        (bfsInv_init G start isTarget) (by simp) hres
      have hfalse := hcomp.2 t (hcomp.1 t hrt)
      rw [htt] at hfalse
      cases hfalse

/-- **Shortest-hop optimality of `bfsQueueSearch`**: if `bfsQueueSearch` returns `some t₀`, then
`t₀` minimizes graph distance `G.dist start ·` among all reachable vertices satisfying `isTarget`.
-/
theorem dist_le_of_bfsQueueSearch_fst_eq_some {start t₀ t : V} {isTarget : V → Bool}
    (hsome : (G.bfsQueueSearch start isTarget).1 = some t₀)
    (hrt : G.Reachable start t) (htt : isTarget t = true) :
    G.dist start t₀ ≤ G.dist start t := by
  rw [bfsQueueSearch_def] at hsome
  exact dist_le_of_bfsQueueLoop_fst_eq_some (Fintype.card V + 1) [start] {start}
    (bfsInv_init G start isTarget) hsome hrt htt

end CoreTheorems

/-! ### Degree-Bounded Complexity Bounds -/

section ComplexityBounds

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Total neighbor inspections performed by `bfsQueueSearch` are bounded by the sum of degrees of
the visited vertices. -/
theorem bfsQueueEdgeChecks_le_sum_degree (start : V) (isTarget : V → Bool) :
    G.bfsQueueEdgeChecks start isTarget ≤
      ∑ u ∈ (G.bfsQueueSearch start isTarget).2, G.degree u := by
  rw [bfsQueueEdgeChecks_def, bfsQueueSearch_def]
  have h := bfsQueueEdgeChecksLoop_le_sum_degree (Fintype.card V + 1) [start] {start}
    (bfsInv_init G start isTarget)
  simpa using h

/-- **Graph ball volume bound**: if every vertex reachable from `start` at distance strictly less
than `K` has degree at most `Δ`, then the closed `K`-ball around `start` contains at most
`∑ j ∈ Finset.range (K + 1), Δ ^ j` vertices. -/
theorem card_ball_le_sum_pow {start : V} {K Δ : ℕ}
    (hdeg : ∀ u, G.Reachable start u → G.dist start u < K → G.degree u ≤ Δ) :
    (Finset.univ.filter fun v ↦ G.Reachable start v ∧ G.dist start v ≤ K).card ≤
      ∑ j ∈ Finset.range (K + 1), Δ ^ j := by
  let S : ℕ → Finset V := fun j ↦
    Finset.univ.filter fun v ↦ G.Reachable start v ∧ G.dist start v = j
  have hshell : ∀ j ≤ K, (S j).card ≤ Δ ^ j := by
    intro j
    induction j with
    | zero =>
      intro _
      have hS0 : S 0 = {start} := by
        ext v
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨hr, hd⟩ ↦ (hr.dist_eq_zero_iff.mp hd).symm,
          fun hv ↦ by subst hv; exact ⟨Reachable.refl v, G.dist_self⟩⟩
      simp [hS0]
    | succ j ih =>
      intro hjK
      have hsub : S (j + 1) ⊆ (S j).biUnion (fun u ↦ G.neighborFinset u) := by
        intro v hv
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        obtain ⟨u, hru, hdu, hadj⟩ := exists_adj_dist_pred hv.1 hv.2
        exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hru, hdu⟩,
          (mem_neighborFinset G u v).mpr hadj⟩
      calc (S (j + 1)).card
        _ ≤ ((S j).biUnion (fun u ↦ G.neighborFinset u)).card := Finset.card_le_card hsub
        _ ≤ ∑ u ∈ S j, (G.neighborFinset u).card := Finset.card_biUnion_le
        _ = ∑ u ∈ S j, G.degree u := by simp [card_neighborFinset_eq_degree]
        _ ≤ ∑ _u ∈ S j, Δ := Finset.sum_le_sum fun u hu ↦ by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
            exact hdeg u hu.1 (by omega)
        _ = (S j).card * Δ := by simp
        _ ≤ Δ ^ j * Δ := Nat.mul_le_mul_right Δ (ih (by omega))
        _ = Δ ^ (j + 1) := by rw [pow_succ]
  have hball_sub :
      (Finset.univ.filter fun v ↦ G.Reachable start v ∧ G.dist start v ≤ K) ⊆
        (Finset.range (K + 1)).biUnion S := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact Finset.mem_biUnion.mpr ⟨G.dist start v, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv.1, rfl⟩⟩
  calc (Finset.univ.filter fun v ↦ G.Reachable start v ∧ G.dist start v ≤ K).card
    _ ≤ ((Finset.range (K + 1)).biUnion S).card := Finset.card_le_card hball_sub
    _ ≤ ∑ j ∈ Finset.range (K + 1), (S j).card := Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.range (K + 1), Δ ^ j :=
        Finset.sum_le_sum fun j hj ↦ hshell j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

/-- **Visited-vertex bound for `bfsQueueSearch`**: if a target `t` lies within distance `K` of
`start` and all reachable vertices at distance at most `K` have degree at most `Δ`, then
`bfsQueueSearch` visits at most `∑ j ∈ Finset.range (K + 2), Δ ^ j` vertices. -/
theorem card_bfsQueueSearch_snd_le_sum_pow {start t : V} {isTarget : V → Bool} {K Δ : ℕ}
    (htt : isTarget t = true) (hrt : G.Reachable start t) (hdist : G.dist start t ≤ K)
    (hdeg : ∀ u, G.Reachable start u → G.dist start u ≤ K → G.degree u ≤ Δ) :
    (G.bfsQueueSearch start isTarget).2.card ≤ ∑ j ∈ Finset.range (K + 2), Δ ^ j := by
  have hsub :
      (G.bfsQueueSearch start isTarget).2 ⊆
        Finset.univ.filter fun v ↦ G.Reachable start v ∧ G.dist start v ≤ K + 1 := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, reachable_of_mem_bfsQueueSearch_snd hv, ?_⟩
    rw [bfsQueueSearch_def] at hv
    exact dist_le_succ_of_mem_bfsQueueLoop_snd htt hrt hdist (Fintype.card V + 1) [start] {start}
      (bfsInv_init G start isTarget) (fun w hw ↦ by simp [Finset.mem_singleton.mp hw]) v hv
  calc (G.bfsQueueSearch start isTarget).2.card
    _ ≤ (Finset.univ.filter fun v ↦ G.Reachable start v ∧ G.dist start v ≤ K + 1).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range (K + 2), Δ ^ j :=
        card_ball_le_sum_pow (fun u hru hdu ↦ hdeg u hru (Nat.lt_succ_iff.mp hdu))

/-- **Edge-inspection bound for `bfsQueueSearch`**: if a target `t` lies within distance `K` of
`start` and all reachable vertices at distance at most `K` have degree at most `Δ`, then
`bfsQueueEdgeChecks` performs at most `Δ * ∑ j ∈ Finset.range (K + 1), Δ ^ j` neighbor checks. -/
theorem bfsQueueEdgeChecks_le_mul_sum_pow {start t : V} {isTarget : V → Bool} {K Δ : ℕ}
    (htt : isTarget t = true) (hrt : G.Reachable start t) (hdist : G.dist start t ≤ K)
    (hdeg : ∀ u, G.Reachable start u → G.dist start u ≤ K → G.degree u ≤ Δ) :
    G.bfsQueueEdgeChecks start isTarget ≤ Δ * ∑ j ∈ Finset.range (K + 1), Δ ^ j := by
  set B := Finset.univ.filter fun v ↦ G.Reachable start v ∧ G.dist start v ≤ K
  have hchecks : G.bfsQueueEdgeChecks start isTarget ≤ ∑ v ∈ B, G.degree v := by
    rw [bfsQueueEdgeChecks_def]
    have h := bfsQueueEdgeChecksLoop_le_sum_degree_ball htt hrt hdist
      (Fintype.card V + 1) [start] {start} (bfsInv_init G start isTarget)
    simpa [B] using h
  have hsum : ∑ v ∈ B, G.degree v ≤ B.card * Δ := by
    calc ∑ v ∈ B, G.degree v
      _ ≤ ∑ _v ∈ B, Δ := Finset.sum_le_sum fun v hv ↦ by
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          exact hdeg v hv.1 hv.2
      _ = B.card * Δ := by simp
  have hball : B.card ≤ ∑ j ∈ Finset.range (K + 1), Δ ^ j :=
    card_ball_le_sum_pow (fun u hru hdu ↦ hdeg u hru (le_of_lt hdu))
  calc G.bfsQueueEdgeChecks start isTarget
    _ ≤ ∑ v ∈ B, G.degree v := hchecks
    _ ≤ B.card * Δ := hsum
    _ = Δ * B.card := Nat.mul_comm _ _
    _ ≤ Δ * ∑ j ∈ Finset.range (K + 1), Δ ^ j := Nat.mul_le_mul_left Δ hball

end ComplexityBounds

/-! ### Nontrivial Concrete Witnesses -/

section Witnesses

/-- Concrete witness on `pathGraph 4` (`[Nontrivial (Fin 4)]`): starting at vertex `0` with targets
`1` (distance `1`) and `2` (distance `2`), `bfsQueueSearch` returns the nearest target `some 1`. -/
theorem bfsQueueSearch_pathGraph_four_nearest :
    ((pathGraph 4).bfsQueueSearch (0 : Fin 4)
      (fun v : Fin 4 ↦ decide (v = 1 ∨ v = 2))).1 = some 1 := by
  let isTarget : Fin 4 → Bool := fun v ↦ decide (v = 1 ∨ v = 2)
  have h01 : (pathGraph 4).Adj 0 1 := by simp [pathGraph_adj]
  have h12 : (pathGraph 4).Adj 1 2 := by simp [pathGraph_adj]
  have hr1 : (pathGraph 4).Reachable 0 1 := h01.reachable
  have hd1 : (pathGraph 4).dist 0 1 = 1 := dist_eq_one_iff_adj.mpr h01
  have hnot02 : ¬ (pathGraph 4).Adj 0 2 := by simp [pathGraph_adj]
  have hr2 : (pathGraph 4).Reachable 0 2 := hr1.trans h12.reachable
  have hd2_gt : 1 < (pathGraph 4).dist 0 2 :=
    hr2.one_lt_dist_of_ne_of_not_adj (by decide) hnot02
  have hsome : ((pathGraph 4).bfsQueueSearch 0 isTarget).1.isSome :=
    bfsQueueSearch_fst_isSome_iff.mpr ⟨1, hr1, by decide⟩
  obtain ⟨t₀, ht₀⟩ := Option.isSome_iff_exists.mp hsome
  have ht₀_targ : isTarget t₀ = true := isTarget_of_bfsQueueSearch_fst_eq_some ht₀
  have ht₀_dist : (pathGraph 4).dist 0 t₀ ≤ 1 := by
    rw [← hd1]
    exact dist_le_of_bfsQueueSearch_fst_eq_some ht₀ hr1 (by decide)
  have ht₀_eq : t₀ = 1 := by
    simp only [isTarget, decide_eq_true_eq] at ht₀_targ
    rcases ht₀_targ with rfl | rfl
    · rfl
    · omega
  simpa [isTarget, ht₀_eq] using ht₀

/-- Concrete witness on a disconnected graph on `Fin 3` (`[Nontrivial (Fin 3)]`): with a single
edge `0 — 1` and isolated vertex `2`, searching from `0` for target `2` returns `none` and visits
exactly the connected component `{0, 1}`. -/
theorem exists_bfsQueueSearch_disconnected_fin_three_none :
    ∃ (G : SimpleGraph (Fin 3)) (hdec : DecidableRel G.Adj),
      @bfsQueueSearch (Fin 3) _ _ G hdec 0 (fun v ↦ decide (v = 2)) = (none, {0, 1}) := by
  let G : SimpleGraph (Fin 3) :=
    { Adj := fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
      symm := ⟨fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
      loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h⟩ }
  let _ : DecidableRel G.Adj := fun i j ↦ inferInstanceAs
    (Decidable ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)))
  refine ⟨G, inferInstance, ?_⟩
  have hreach_iff : ∀ v : Fin 3, G.Reachable 0 v ↔ v = 0 ∨ v = 1 := by
    intro v
    constructor
    · intro hr
      have hmem : v ∈ ({0, 1} : Finset (Fin 3)) :=
        mem_of_closed_reachable (G := G) (by simp) (by
          intro a _ b hab
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) hr
      simpa using hmem
    · rintro (rfl | rfl)
      · exact Reachable.refl 0
      · exact Adj.reachable (Or.inl ⟨rfl, rfl⟩)
  have hnone : (G.bfsQueueSearch 0 (fun v ↦ decide (v = 2))).1 = none := by
    cases h : (G.bfsQueueSearch 0 (fun v ↦ decide (v = 2))).1 with
    | none => rfl
    | some t =>
      exfalso
      have ht := isTarget_of_bfsQueueSearch_fst_eq_some h
      have hr := reachable_of_bfsQueueSearch_fst_eq_some h
      simp only [decide_eq_true_eq] at ht
      subst ht
      rcases (hreach_iff 2).mp hr with h | h <;> cases h
  have hsnd : (G.bfsQueueSearch 0 (fun v ↦ decide (v = 2))).2 = {0, 1} := by
    ext v
    rw [mem_bfsQueueSearch_snd_iff_reachable_of_fst_eq_none hnone, hreach_iff]
    simp
  exact Prod.ext hnone hsnd

/-- Concrete zero-hop witness on `pathGraph 3` (`[Nontrivial (Fin 3)]`): when
`isTarget start = true`, `bfsQueueSearch` terminates immediately at `(some 0, {0})` with `0` edge
checks. -/
theorem bfsQueueSearch_pathGraph_three_start_target :
    (pathGraph 3).bfsQueueSearch (0 : Fin 3) (fun v : Fin 3 ↦ decide (v = 0)) = (some 0, {0}) ∧
      (pathGraph 3).bfsQueueEdgeChecks (0 : Fin 3) (fun v : Fin 3 ↦ decide (v = 0)) = 0 :=
  ⟨bfsQueueSearch_of_isTarget_true (by decide),
    bfsQueueEdgeChecks_of_isTarget_true (by decide)⟩

end Witnesses

end SimpleGraph
