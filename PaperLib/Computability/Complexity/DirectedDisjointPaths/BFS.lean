/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.DirectedDisjointPaths.Menger

/-!
# Directed Disjoint Paths: Matrix Primitives and Residual Layerwise BFS

This module defines list-based Boolean matrix and parent-table primitives, the residual adjacency
predicate `resAdj`, layerwise BFS (`bfsLayer`, `bfsLayers`), augmenting-path reconstruction
(`reconstructPath`, `bfsPath`), and proves exact correctness (`bfs_correct`) on the
vertex-splitting network `N(I)`.

## Main definitions

- `PaperLib.Computability.DirectedDisjointPaths.matGet`,
  `PaperLib.Computability.DirectedDisjointPaths.matSet`,
  `PaperLib.Computability.DirectedDisjointPaths.zeroMat`,
  `PaperLib.Computability.DirectedDisjointPaths.splitCapMat`,
  `PaperLib.Computability.DirectedDisjointPaths.optSet`: list-matrix and parent-table primitives.
- `PaperLib.Computability.DirectedDisjointPaths.resAdj`,
  `PaperLib.Computability.DirectedDisjointPaths.bfsPairStep`,
  `PaperLib.Computability.DirectedDisjointPaths.bfsExpandVertex`,
  `PaperLib.Computability.DirectedDisjointPaths.bfsLayer`,
  `PaperLib.Computability.DirectedDisjointPaths.initBFS`,
  `PaperLib.Computability.DirectedDisjointPaths.bfsLayers`,
  `PaperLib.Computability.DirectedDisjointPaths.reconstructStep`,
  `PaperLib.Computability.DirectedDisjointPaths.reconstructPath`,
  `PaperLib.Computability.DirectedDisjointPaths.bfsPath`: layerwise residual BFS and path
  reconstruction on `N(I)`.

## Main results

- `PaperLib.Computability.DirectedDisjointPaths.bfs_correct`: layerwise BFS finds a duplicate-free
  residual `s`--`t` path or an `s`--`t` cut with no crossing residual arcs.

## References

- Alexander Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*,
  Springer-Verlag, Berlin, 2003, Section 9.1.
- Thomas H. Cormen, Charles E. Leiserson, Ronald L. Rivest, and Clifford Stein,
  *Introduction to Algorithms*, 3rd ed., MIT Press, 2009.
-/

public section

namespace PaperLib.Computability.DirectedDisjointPaths

/-! ### 1. Matrix, Parent-Table, and BFS Primitives -/

section Primitives

/-- Totalized matrix lookup in `List (List Bool)`. -/
@[expose] def matGet (M : List (List Bool)) (i j : ℕ) : Bool :=
  (M.getD i []).getD j false

/-- Shape-preserving `N × N` single-entry matrix update. -/
@[expose] def matSet (N : ℕ) (M : List (List Bool)) (x y : ℕ) (val : Bool) :
    List (List Bool) :=
  (List.range N).map fun i =>
    (List.range N).map fun j =>
      if decide (i = x) && decide (j = y) then val else matGet M i j

/-- All-false `N × N` Boolean matrix. -/
@[expose] def zeroMat (N : ℕ) : List (List Bool) :=
  List.replicate N (List.replicate N false)

/-- Explicit `splitSize I.n × splitSize I.n` Boolean capacity matrix of `N(I)`. -/
@[expose] def splitCapMat (I : DDPInstance) : List (List Bool) :=
  (List.range (splitSize I.n)).map fun x =>
    (List.range (splitSize I.n)).map fun y => splitCap I x y

/-- Shape-preserving length-`N` single-entry update on a parent table `List (Option ℕ)`. -/
@[expose] def optSet (N : ℕ) (parent : List (Option ℕ)) (v : ℕ) (val : Option ℕ) :
    List (Option ℕ) :=
  (List.range N).map fun x => if decide (x = v) then val else parent.getD x none

/-- Residual adjacency predicate `res(u, v)` on matrices `cap` and `f`. -/
@[expose] def resAdj (cap f : List (List Bool)) (u v : ℕ) : Bool :=
  (matGet cap u v && !matGet f u v) || matGet f v u

/-- Single candidate check `(u, v)` during BFS layer expansion. -/
@[expose] def bfsPairStep (cap f : List (List Bool)) (N : ℕ) (u : ℕ)
    (st : List (Option ℕ) × List ℕ) (v : ℕ) : List (Option ℕ) × List ℕ :=
  if resAdj cap f u v && (st.1.getD v none).isNone then
    (optSet N st.1 v (some u), v :: st.2)
  else
    st

/-- Scan all `v ∈ {0, ..., N - 1}` out of frontier vertex `u`. -/
@[expose] def bfsExpandVertex (cap f : List (List Bool)) (N : ℕ)
    (st : List (Option ℕ) × List ℕ) (u : ℕ) : List (Option ℕ) × List ℕ :=
  (List.range N).foldl (bfsPairStep cap f N u) st

/-- One layer expansion of BFS from `(parent, frontier)`. -/
@[expose] def bfsLayer (cap f : List (List Bool)) (N : ℕ)
    (st : List (Option ℕ) × List ℕ) : List (Option ℕ) × List ℕ :=
  st.2.foldl (bfsExpandVertex cap f N) (st.1, [])

/-- Initial BFS state at layer `0`: `parent[0] = some 0`, `frontier = [0]`. -/
@[expose] def initBFS (N : ℕ) : List (Option ℕ) × List ℕ :=
  (optSet N [] 0 (some 0), [0])

/-- Run `N - 1` layer expansions of BFS from `initBFS N`. -/
@[expose] def bfsLayers (cap f : List (List Bool)) (N : ℕ) : List (Option ℕ) × List ℕ :=
  (bfsLayer cap f N)^[N - 1] (initBFS N)

/-- One reverse-walk step reconstructing a path from `t = 1` back to `s = 0`. -/
@[expose] def reconstructStep (parent : List (Option ℕ))
    (st : Option ℕ × List ℕ) : Option ℕ × List ℕ :=
  match st.1 with
  | none => (none, st.2)
  | some cur =>
    if cur == 0 then (none, 0 :: st.2)
    else (parent.getD cur none, cur :: st.2)

/-- Reconstruct an `s`--`t` path in at most `N` steps from a BFS parent table. -/
@[expose] def reconstructPath (N : ℕ) (parent : List (Option ℕ)) : List ℕ :=
  ((reconstructStep parent)^[N] (some 1, [])).2

/-- Run layerwise BFS on `N(I)` with flow matrix `f` and extract a residual `s`--`t` path if `t = 1`
is reachable. -/
@[expose] def bfsPath (I : DDPInstance) (f : List (List Bool)) : Option (List ℕ) :=
  let N := splitSize I.n
  let parent := (bfsLayers (splitCapMat I) f N).1
  if (parent.getD 1 none).isSome then some (reconstructPath N parent) else none

end Primitives

/-! ### 2. Table and Capacity Matrix Lemmas -/

section TableLemmas

private theorem getD_eq_getElem?_getD {α : Type*} (l : List α) (i : ℕ) (d : α) :
    l.getD i d = l[i]?.getD d := rfl

theorem matGet_matSet {N : ℕ} {M : List (List Bool)} {x y i j : ℕ} {val : Bool} :
    matGet (matSet N M x y val) i j =
      if i < N ∧ j < N then
        if i = x ∧ j = y then val else matGet M i j
      else false := by
  simp only [matGet, matSet, getD_eq_getElem?_getD]
  by_cases hi : i < N
  · rw [List.getElem?_map, List.getElem?_range hi]
    simp only [Option.map_some, Option.getD_some]
    by_cases hj : j < N
    · rw [List.getElem?_map, List.getElem?_range hj]
      simp only [Option.map_some, Option.getD_some, hi, hj, and_self, ↓reduceIte,
        Bool.and_eq_true, decide_eq_true_eq]
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [hi, hj]
  · have hnone : (List.range N)[i]? = none :=
      List.getElem?_eq_none (by rw [List.length_range]; omega)
    rw [List.getElem?_map, hnone]
    simp [hi]

@[simp] theorem matGet_zeroMat (N i j : ℕ) : matGet (zeroMat N) i j = false := by
  simp only [matGet, zeroMat, getD_eq_getElem?_getD]
  by_cases hi : i < N
  · rw [List.getElem?_replicate]
    simp only [hi, ↓reduceIte, Option.getD_some]
    by_cases hj : j < N
    · rw [List.getElem?_replicate]; simp [hj]
    · rw [List.getElem?_replicate]; simp [hj]
  · rw [List.getElem?_replicate]; simp [hi]

theorem matGet_splitCapMat (I : DDPInstance) (x y : ℕ) :
    matGet (splitCapMat I) x y = splitCap I x y := by
  simp only [matGet, splitCapMat, getD_eq_getElem?_getD]
  by_cases hx : x < splitSize I.n
  · rw [List.getElem?_map, List.getElem?_range hx]
    simp only [Option.map_some, Option.getD_some]
    by_cases hy : y < splitSize I.n
    · rw [List.getElem?_map, List.getElem?_range hy]
      simp
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp only [Option.getD_none, Bool.false_eq]
      rw [Bool.eq_false_iff]
      intro hcap
      exact hy (splitCap_lt_of_eq_true hcap).2
  · have hnone : (List.range (splitSize I.n))[x]? = none :=
      List.getElem?_eq_none (by rw [List.length_range]; omega)
    rw [List.getElem?_map, hnone]
    simp only [Option.map_none, Option.getD_none, List.getElem?_nil, Bool.false_eq]
    rw [Bool.eq_false_iff]
    intro hcap
    exact hx (splitCap_lt_of_eq_true hcap).1

@[simp] theorem optSet_length (N : ℕ) (parent : List (Option ℕ)) (v : ℕ) (val : Option ℕ) :
    (optSet N parent v val).length = N := by
  simp [optSet]

theorem getD_optSet (N : ℕ) (parent : List (Option ℕ)) (v : ℕ) (val : Option ℕ)
    {x : ℕ} (hx : x < N) :
    (optSet N parent v val).getD x none = if x = v then val else parent.getD x none := by
  simp only [optSet, getD_eq_getElem?_getD]
  rw [List.getElem?_map, List.getElem?_range hx]
  simp

theorem getD_optSet_of_ne {N : ℕ} {parent : List (Option ℕ)} {v x : ℕ} {val : Option ℕ}
    (hx : x < N) (hne : x ≠ v) :
    (optSet N parent v val).getD x none = parent.getD x none := by
  rw [getD_optSet N parent v val hx]
  simp [hne]

theorem resAdj_iff {cap f : List (List Bool)} {u v : ℕ} :
    resAdj cap f u v = true ↔
      (matGet cap u v = true ∧ matGet f u v = false) ∨ matGet f v u = true := by
  simp [resAdj, Bool.or_eq_true, Bool.and_eq_true]

end TableLemmas

/-! ### 3. Correctness of Layerwise BFS -/

section BFSCorrectness

private def IsResPath (cap f : List (List Bool)) (N : ℕ) (p : List ℕ) : Prop :=
  p ≠ [] ∧ (∀ x ∈ p, x < N) ∧ ∀ i (hi : i + 1 < p.length), resAdj cap f p[i] p[i + 1] = true

private def ReachLe (cap f : List (List Bool)) (N d x : ℕ) : Prop :=
  ∃ p, IsResPath cap f N p ∧ p.head? = some 0 ∧ p.getLast? = some x ∧ p.length ≤ d + 1

private lemma reachLe_mono {cap f : List (List Bool)} {N d₁ d₂ x : ℕ} (hle : d₁ ≤ d₂)
    (h : ReachLe cap f N d₁ x) : ReachLe cap f N d₂ x := by
  rcases h with ⟨p, hp, hhead, hlast, hlen⟩
  exact ⟨p, hp, hhead, hlast, le_trans hlen (by omega)⟩

private lemma reachLe_zero_iff {cap f : List (List Bool)} {N x : ℕ} (hN : 0 < N) :
    ReachLe cap f N 0 x ↔ x = 0 := by
  constructor
  · rintro ⟨p, hp, hhead, hlast, hlen⟩
    rcases p with _ | ⟨a, rest⟩
    · exact absurd rfl hp.1
    · simp only [List.length_cons] at hlen
      have hr : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hr
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      exact hlast.symm.trans hhead
  · rintro rfl
    refine ⟨[0], ⟨by simp, fun z hz => ?_, fun i hi => by simp at hi⟩, rfl, rfl, by simp⟩
    rw [List.mem_singleton] at hz; subst hz; exact hN

private lemma erase_cycles_resPath {cap f : List (List Bool)} {N : ℕ} :
    ∀ k (p : List ℕ), p.length ≤ k → IsResPath cap f N p →
      ∃ q, IsResPath cap f N q ∧ q.Nodup ∧ q.head? = p.head? ∧ q.getLast? = p.getLast? := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro p hlen hp
    by_cases hnd : p.Nodup
    · exact ⟨p, hp, hnd, rfl, rfl⟩
    · have hex_dup : ∃ i, ∃ j, ∃ hi : i < p.length, ∃ hj : j < p.length,
          i < j ∧ p[i] = p[j] := by
        by_contra hnone
        push Not at hnone
        apply hnd
        rw [List.nodup_iff_injective_getElem]
        intro ⟨i, hi⟩ ⟨j, hj⟩ hij
        simp only [Fin.mk.injEq]
        rcases Nat.lt_trichotomy i j with h | h | h
        · exact absurd hij (hnone i j hi hj h)
        · exact h
        · exact absurd hij.symm (hnone j i hj hi h)
      obtain ⟨i, j, hi, hj, hij, heq⟩ := hex_dup
      let q := p.take i ++ p.drop j
      have hq_len : q.length = i + (p.length - j) := by
        simp [q, List.length_take, List.length_drop, Nat.min_eq_left (by omega : i ≤ p.length)]
      have hq_lt : q.length < p.length := by omega
      have hq_ne : q ≠ [] := by
        rw [← List.length_pos_iff_ne_nil, hq_len]; omega
      have hq_mem : ∀ x ∈ q, x < N := by
        intro x hx
        simp only [q, List.mem_append] at hx
        rcases hx with hx1 | hx2
        · exact hp.2.1 x (List.mem_of_mem_take hx1)
        · exact hp.2.1 x (List.mem_of_mem_drop hx2)
      have htake_len : (p.take i).length = i := List.length_take_of_le (by omega)
      have hq_left : ∀ t (ht : t < i), q[t]'(by omega) = p[t]'(by omega) := by
        intro t ht
        dsimp only [q]
        rw [List.getElem_append_left (by omega), List.getElem_take]
      have hq_right : ∀ t (hti : i ≤ t) (ht : t < q.length),
          q[t]'ht = p[j + (t - i)]'(by omega) := by
        intro t hti ht
        dsimp only [q]
        rw [List.getElem_append_right (by omega), List.getElem_drop]
        congr 1; omega
      have hq_chain : ∀ t (ht : t + 1 < q.length), resAdj cap f q[t] q[t + 1] = true := by
        intro t ht
        by_cases hti1 : t + 1 < i
        · rw [hq_left t (by omega), hq_left (t + 1) hti1]
          exact hp.2.2 t (by omega)
        · by_cases hti : t < i
          · rw [hq_left t hti, hq_right (t + 1) (by omega) ht]
            have h1 : j + (t + 1 - i) = j := by omega
            have hi_eq : i = t + 1 := by omega
            simp only [h1]
            rw [← heq]
            simp only [hi_eq]
            exact hp.2.2 t (by omega)
          · rw [hq_right t (by omega) (by omega), hq_right (t + 1) (by omega) ht]
            have h1 : j + (t + 1 - i) = j + (t - i) + 1 := by omega
            simp only [h1]
            exact hp.2.2 (j + (t - i)) (by omega)
      have hq_head : q.head? = p.head? := by
        rw [List.head?_eq_getElem?, List.head?_eq_getElem?]
        have h0p : 0 < p.length := List.length_pos_of_ne_nil hp.1
        have h0q : 0 < q.length := List.length_pos_of_ne_nil hq_ne
        rw [List.getElem?_eq_getElem h0p, List.getElem?_eq_getElem h0q]
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · rw [hq_right 0 (le_refl 0) h0q]
          simp [heq]
        · rw [hq_left 0 hi0]
      have hq_last : q.getLast? = p.getLast? := by
        rw [List.getLast?_eq_getElem?, List.getLast?_eq_getElem?]
        have h0p : 0 < p.length := List.length_pos_of_ne_nil hp.1
        have h0q : 0 < q.length := List.length_pos_of_ne_nil hq_ne
        rw [List.getElem?_eq_getElem (by omega : p.length - 1 < p.length),
          List.getElem?_eq_getElem (by omega : q.length - 1 < q.length),
          hq_right (q.length - 1) (by omega) (by omega)]
        congr 2; omega
      obtain ⟨r, hr, hr_nd, hr_head, hr_last⟩ :=
        ih q.length (lt_of_lt_of_le hq_lt hlen) q le_rfl ⟨hq_ne, hq_mem, hq_chain⟩
      exact ⟨r, hr, hr_nd, hr_head.trans hq_head, hr_last.trans hq_last⟩

private lemma resReach_le_length_minus_one {cap f : List (List Bool)} {N x : ℕ}
    {p : List ℕ} (hp : IsResPath cap f N p) (hhead : p.head? = some 0)
    (hlast : p.getLast? = some x) :
    ReachLe cap f N (N - 1) x := by
  obtain ⟨q, hq, hq_nd, hq_head, hq_last⟩ := erase_cycles_resPath p.length p le_rfl hp
  have hq_len : q.length ≤ N := by
    calc q.length = q.toFinset.card := (List.toFinset_card_of_nodup hq_nd).symm
      _ ≤ (Finset.range N).card := Finset.card_le_card fun z hz =>
          Finset.mem_range.mpr (hq.2.1 z (List.mem_toFinset.mp hz))
      _ = N := Finset.card_range N
  have hq_pos : 0 < q.length := List.length_pos_of_ne_nil hq.1
  exact ⟨q, hq, hq_head.trans hhead, hq_last.trans hlast, by omega⟩

private structure BFSInv (cap f : List (List Bool)) (N d : ℕ)
    (st : List (Option ℕ) × List ℕ) : Prop where
  len : st.1.length = N
  reach_iff : ∀ x < N, (st.1.getD x none).isSome ↔ ReachLe cap f N d x
  parent_spec : ∀ x < N, x ≠ 0 → ∀ u, st.1.getD x none = some u →
    u < N ∧ resAdj cap f u x = true ∧ ∀ k, ReachLe cap f N k x → ∃ k' < k, ReachLe cap f N k' u
  frontier_nodup : st.2.Nodup
  frontier_mem : ∀ u, u ∈ st.2 ↔
    u < N ∧ ReachLe cap f N d u ∧ (d = 0 ∨ ¬ReachLe cap f N (d - 1) u)

private lemma bfsInv_init {cap f : List (List Bool)} {N : ℕ} (hN : 0 < N) :
    BFSInv cap f N 0 (initBFS N) := by
  refine ⟨optSet_length N [] 0 (some 0), ?_, ?_, List.nodup_singleton 0, ?_⟩
  · intro x hx
    rw [initBFS, getD_optSet N [] 0 (some 0) hx]
    simp only [List.getD_nil, reachLe_zero_iff hN]
    split_ifs with h <;> simp [h]
  · intro x hx hx0 u hget
    rw [initBFS, getD_optSet N [] 0 (some 0) hx] at hget
    simp [hx0] at hget
  · intro u
    simp only [initBFS, List.mem_singleton, reachLe_zero_iff hN]
    constructor
    · rintro rfl; exact ⟨hN, rfl, Or.inl trivial⟩
    · rintro ⟨_, rfl, _⟩; rfl

private structure BFSFoldInv (cap f : List (List Bool)) (N d : ℕ)
    (prevParent : List (Option ℕ)) (covered : ℕ → ℕ → Prop)
    (st : List (Option ℕ) × List ℕ) : Prop where
  len : st.1.length = N
  prev_kept : ∀ x < N, (prevParent.getD x none).isSome →
    st.1.getD x none = prevParent.getD x none
  new_reach : ∀ x < N, (st.1.getD x none).isSome → ReachLe cap f N d x ∨ x ∈ st.2
  frontier_nodup : st.2.Nodup
  frontier_spec : ∀ x ∈ st.2, x < N ∧ (prevParent.getD x none).isNone ∧
    (st.1.getD x none).isSome ∧ ReachLe cap f N (d + 1) x
  covered_spec : ∀ u v, covered u v → v < N → resAdj cap f u v = true →
    (st.1.getD v none).isSome
  parent_spec : ∀ x < N, x ≠ 0 → ∀ w, st.1.getD x none = some w →
    w < N ∧ resAdj cap f w x = true ∧ ∀ k, ReachLe cap f N k x → ∃ k' < k, ReachLe cap f N k' w

private lemma bfsPairStep_preserves {cap f : List (List Bool)} {N d u m : ℕ}
    (hu_lt : u < N) (hu_reach : ReachLe cap f N d u)
    {prevParent : List (Option ℕ)}
    (hprev_iff : ∀ x < N, (prevParent.getD x none).isSome ↔ ReachLe cap f N d x)
    {covered : ℕ → ℕ → Prop} (hm : m < N)
    {st : List (Option ℕ) × List ℕ}
    (hinv : BFSFoldInv cap f N d prevParent covered st) :
    BFSFoldInv cap f N d prevParent (fun u' v' => covered u' v' ∨ (u' = u ∧ v' = m))
      (bfsPairStep cap f N u st m) := by
  unfold bfsPairStep
  by_cases hcond : resAdj cap f u m = true ∧ (st.1.getD m none).isNone = true
  · have hcond_b : (resAdj cap f u m && (st.1.getD m none).isNone) = true :=
      Bool.and_eq_true _ _ |>.mpr hcond
    simp only [hcond_b, ↓reduceIte]
    have hm_none : st.1.getD m none = none := by
      cases hget : st.1.getD m none
      · rfl
      · rw [hget] at hcond; simp at hcond
    have hm_not_st2 : m ∉ st.2 := by
      intro hmem
      have hsome := (hinv.frontier_spec m hmem).2.2.1
      rw [hm_none] at hsome
      simp at hsome
    have hm_prev_none : prevParent.getD m none = none := by
      cases hget : prevParent.getD m none
      · rfl
      · have hsome : (prevParent.getD m none).isSome = true := by rw [hget]; rfl
        have hkept := hinv.prev_kept m hm hsome
        rw [hm_none, hget] at hkept
        cases hkept
    have hm_not_prev : (prevParent.getD m none).isNone = true := by rw [hm_prev_none]; rfl
    have hm_reach : ReachLe cap f N (d + 1) m := by
      rcases hu_reach with ⟨p, hp, hhead, hlast, hlen⟩
      refine ⟨p ++ [m], ⟨by simp, fun z hz => ?_, fun i hi => ?_⟩, ?_, ?_, by simp; omega⟩
      · simp only [List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact hp.2.1 z hz
        · exact hm
      · simp only [List.length_append, List.length_singleton] at hi
        by_cases hil : i + 1 < p.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hil]
          exact hp.2.2 i hil
        · have hsub : i + 1 - p.length = 0 := by omega
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          simp only [hsub, List.getElem_singleton]
          rw [List.getLast?_eq_some_iff] at hlast
          obtain ⟨pre, hpre⟩ := hlast
          have hpi : p[i]'(by omega) = u := by
            have hplen : p.length = pre.length + 1 := by simp [hpre]
            simp [hpre, show i = pre.length by omega]
          rw [hpi]
          exact hcond.1
      · rcases p with _ | ⟨a, rest⟩
        · exact absurd rfl hp.1
        · simpa using hhead
      · simp
    refine ⟨optSet_length N st.1 m (some u), ?_, ?_,
        List.nodup_cons.mpr ⟨hm_not_st2, hinv.frontier_nodup⟩, ?_, ?_, ?_⟩
    · intro x hx hsome
      have hxne : x ≠ m := by
        intro hxm
        subst hxm
        rw [hm_prev_none] at hsome
        simp at hsome
      rw [getD_optSet_of_ne hx hxne]
      exact hinv.prev_kept x hx hsome
    · intro x hx hsome
      rw [getD_optSet N st.1 m (some u) hx] at hsome
      by_cases hxm : x = m
      · subst hxm; exact Or.inr List.mem_cons_self
      · simp only [hxm, ↓reduceIte] at hsome
        rcases hinv.new_reach x hx hsome with hr | hmem
        · exact Or.inl hr
        · exact Or.inr (List.mem_cons_of_mem m hmem)
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · refine ⟨hm, hm_not_prev, ?_, hm_reach⟩
        rw [getD_optSet N st.1 x (some u) hm]
        simp
      · have hs := hinv.frontier_spec x hx
        have hne : x ≠ m := fun h => hm_not_st2 (h ▸ hx)
        refine ⟨hs.1, hs.2.1, ?_, hs.2.2.2⟩
        rw [getD_optSet_of_ne hs.1 hne]
        exact hs.2.2.1
    · intro u' v' hcov hv' hadj
      rw [getD_optSet N st.1 m (some u) hv']
      rcases hcov with hcov | ⟨rfl, rfl⟩
      · split_ifs
        · rfl
        · exact hinv.covered_spec u' v' hcov hv' hadj
      · simp
    · intro x hx hx0 w hget
      rw [getD_optSet N st.1 m (some u) hx] at hget
      by_cases hxm : x = m
      · subst hxm
        simp only [↓reduceIte, Option.some.injEq] at hget
        subst hget
        refine ⟨hu_lt, hcond.1, fun k hk => ?_⟩
        have hnot_d : ¬ReachLe cap f N d x := by
          intro hr
          have hsome := (hprev_iff x hm).2 hr
          rw [hm_prev_none] at hsome
          simp at hsome
        have hdk : d < k := Nat.lt_of_not_ge fun hkd => hnot_d (reachLe_mono hkd hk)
        exact ⟨d, hdk, hu_reach⟩
      · simp only [hxm, ↓reduceIte] at hget
        exact hinv.parent_spec x hx hx0 w hget
  · have hcond_f : (resAdj cap f u m && (st.1.getD m none).isNone) = false := by
      rw [Bool.eq_false_iff]
      intro h
      simp only [Bool.and_eq_true] at h
      exact hcond h
    simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hinv.len, hinv.prev_kept, hinv.new_reach, hinv.frontier_nodup, hinv.frontier_spec, ?_,
      hinv.parent_spec⟩
    intro u' v' hcov hv' hadj
    rcases hcov with hcov | ⟨rfl, rfl⟩
    · exact hinv.covered_spec u' v' hcov hv' hadj
    · cases hget : st.1.getD v' none
      · exact absurd ⟨hadj, by rw [hget]; rfl⟩ hcond
      · rfl

private lemma bfsExpandVertex_preserves {cap f : List (List Bool)} {N d u : ℕ}
    (hu_lt : u < N) (hu_reach : ReachLe cap f N d u)
    {prevParent : List (Option ℕ)}
    (hprev_iff : ∀ x < N, (prevParent.getD x none).isSome ↔ ReachLe cap f N d x)
    {covered : ℕ → ℕ → Prop} {st : List (Option ℕ) × List ℕ}
    (hinv : BFSFoldInv cap f N d prevParent covered st) :
    BFSFoldInv cap f N d prevParent (fun u' v' => covered u' v' ∨ u' = u)
      (bfsExpandVertex cap f N st u) := by
  have hprefix : ∀ m ≤ N,
      BFSFoldInv cap f N d prevParent (fun u' v' => covered u' v' ∨ (u' = u ∧ v' < m))
        ((List.range m).foldl (bfsPairStep cap f N u) st) := by
    intro m
    induction m with
    | zero =>
      intro _
      simpa using hinv
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hstep := bfsPairStep_preserves hu_lt hu_reach hprev_iff hm (ih (by omega))
      refine ⟨hstep.len, hstep.prev_kept, hstep.new_reach, hstep.frontier_nodup,
        hstep.frontier_spec, ?_, hstep.parent_spec⟩
      intro u' v' hcov hv' hadj
      apply hstep.covered_spec u' v' _ hv' hadj
      rcases hcov with hcov | ⟨rfl, hvm⟩
      · exact Or.inl (Or.inl hcov)
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hvm) with hlt | rfl
        · exact Or.inl (Or.inr ⟨rfl, hlt⟩)
        · exact Or.inr ⟨rfl, rfl⟩
  have hN := hprefix N le_rfl
  refine ⟨hN.len, hN.prev_kept, hN.new_reach, hN.frontier_nodup, hN.frontier_spec, ?_,
    hN.parent_spec⟩
  intro u' v' hcov hv' hadj
  apply hN.covered_spec u' v' _ hv' hadj
  rcases hcov with hcov | rfl
  · exact Or.inl hcov
  · exact Or.inr ⟨rfl, hv'⟩

private lemma bfsLayer_preserves {cap f : List (List Bool)} {N d : ℕ}
    {st : List (Option ℕ) × List ℕ} (hinv : BFSInv cap f N d st) :
    BFSInv cap f N (d + 1) (bfsLayer cap f N st) := by
  have hfold : ∀ (L : List ℕ),
      (∀ u ∈ L, u < N ∧ ReachLe cap f N d u) →
      BFSFoldInv cap f N d st.1 (fun u' _ => u' ∈ L)
        (L.foldl (bfsExpandVertex cap f N) (st.1, [])) := by
    intro L
    induction L using List.reverseRecOn with
    | nil =>
      intro _
      refine ⟨hinv.len, fun _ _ _ => rfl, fun x hx hsome => Or.inl ((hinv.reach_iff x hx).1 hsome),
        List.nodup_nil, fun x hx => by simp at hx, fun u _ hmem => by simp at hmem,
        hinv.parent_spec⟩
    | append_singleton L u ih =>
      intro hL
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hu := hL u (by simp)
      have hstep := bfsExpandVertex_preserves hu.1 hu.2 hinv.reach_iff
        (ih (fun w hw => hL w (List.mem_append_left [u] hw)))
      refine ⟨hstep.len, hstep.prev_kept, hstep.new_reach, hstep.frontier_nodup,
        hstep.frontier_spec, ?_, hstep.parent_spec⟩
      intro u' v' hmem hv' hadj
      apply hstep.covered_spec u' v' _ hv' hadj
      simp only [List.mem_append, List.mem_singleton] at hmem
      exact hmem
  have hres := hfold st.2 fun u hu =>
    let hm := (hinv.frontier_mem u).1 hu
    ⟨hm.1, hm.2.1⟩
  have hreach_succ : ∀ x < N, ((bfsLayer cap f N st).1.getD x none).isSome ↔
      ReachLe cap f N (d + 1) x := by
    intro x hx
    unfold bfsLayer
    constructor
    · intro hsome
      rcases hres.new_reach x hx hsome with hr | hmem
      · exact reachLe_mono (by omega) hr
      · exact (hres.frontier_spec x hmem).2.2.2
    · intro hr
      by_cases hrd : ReachLe cap f N d x
      · have hsome := (hinv.reach_iff x hx).2 hrd
        rw [hres.prev_kept x hx hsome]
        exact hsome
      · rcases hr with ⟨p, hp, hhead, hlast, hlen⟩
        have hlen2 : 2 ≤ p.length := by
          by_contra hlt
          have : p.length ≤ 1 := by omega
          exact hrd ⟨p, hp, hhead, hlast, by omega⟩
        let u := p[p.length - 2]'(by omega)
        let q := p.dropLast
        have hq_len : q.length = p.length - 1 := List.length_dropLast
        have hq_ne : q ≠ [] := by rw [← List.length_pos_iff_ne_nil, hq_len]; omega
        have hq_get : ∀ i (hi : i < q.length), q[i] = p[i]'(by omega) := fun i hi =>
          List.getElem_dropLast hi
        have hq_res : IsResPath cap f N q := by
          refine ⟨hq_ne, fun z hz => hp.2.1 z (List.dropLast_subset p hz), fun i hi => ?_⟩
          rw [hq_get i (by omega), hq_get (i + 1) hi]
          exact hp.2.2 i (by omega)
        have hq_head : q.head? = some 0 := by
          rw [List.head?_eq_getElem?] at hhead ⊢
          rw [List.getElem?_eq_getElem (List.length_pos_of_ne_nil hq_ne), hq_get 0 _,
            ← List.getElem?_eq_getElem (by omega : 0 < p.length)]
          exact hhead
        have hq_last : q.getLast? = some u := by
          rw [List.getLast?_eq_getElem?,
            List.getElem?_eq_getElem (by omega : q.length - 1 < q.length)]
          rw [hq_get (q.length - 1) (by omega)]
          dsimp only [u]
          congr 2; omega
        have hu_reach : ReachLe cap f N d u := ⟨q, hq_res, hq_head, hq_last, by omega⟩
        have hu_lt : u < N := hp.2.1 u (List.getElem_mem (by omega))
        have hadj_ux : resAdj cap f u x = true := by
          have hlast_eq : p[p.length - 1]'(by omega) = x := by
            rw [List.getLast?_eq_some_iff] at hlast
            obtain ⟨t, ht⟩ := hlast
            simp [ht]
          rw [← hlast_eq]
          have := hp.2.2 (p.length - 2) (by omega)
          simpa [u, show p.length - 2 + 1 = p.length - 1 by omega] using this
        have hu_prev : d = 0 ∨ ¬ReachLe cap f N (d - 1) u := by
          rcases Nat.eq_zero_or_pos d with rfl | hd
          · exact Or.inl rfl
          · right
            intro hprev
            rcases hprev with ⟨r, hr, hr_head, hr_last, hr_len⟩
            have hx_d : ReachLe cap f N d x := by
              refine ⟨r ++ [x], ⟨by simp, fun z hz => ?_, fun i hi => ?_⟩, ?_, by simp,
                by simp; omega⟩
              · simp only [List.mem_append, List.mem_singleton] at hz
                rcases hz with hz | rfl
                · exact hr.2.1 z hz
                · exact hx
              · simp only [List.length_append, List.length_singleton] at hi
                by_cases hil : i + 1 < r.length
                · rw [List.getElem_append_left (by omega), List.getElem_append_left hil]
                  exact hr.2.2 i hil
                · have hsub : i + 1 - r.length = 0 := by omega
                  rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
                  simp only [hsub, List.getElem_singleton]
                  rw [List.getLast?_eq_some_iff] at hr_last
                  obtain ⟨pre, hpre⟩ := hr_last
                  have hri : r[i]'(by omega) = u := by
                    have hlen_r : r.length = pre.length + 1 := by simp [hpre]
                    simp [hpre, show i = pre.length by omega]
                  rw [hri]
                  exact hadj_ux
              · rcases r with _ | ⟨a, rest⟩
                · exact absurd rfl hr.1
                · simpa using hr_head
            exact hrd hx_d
        have hu_front : u ∈ st.2 := (hinv.frontier_mem u).2 ⟨hu_lt, hu_reach, hu_prev⟩
        exact hres.covered_spec u x hu_front hx hadj_ux
  refine ⟨hres.len, hreach_succ, hres.parent_spec, hres.frontier_nodup, ?_⟩
  intro u
  unfold bfsLayer
  constructor
  · intro hu
    have hs := hres.frontier_spec u hu
    refine ⟨hs.1, hs.2.2.2, Or.inr fun hprev => ?_⟩
    have hsome := (hinv.reach_iff u hs.1).2 hprev
    cases hget : st.1.getD u none
    · rw [hget] at hsome; simp at hsome
    · rw [hget] at hs; simp at hs
  · rintro ⟨hu_lt, hu_reach, hprev⟩
    have hnot : ¬ReachLe cap f N d u := by
      rcases hprev with h0 | hnot
      · omega
      · exact hnot
    have hsome := (hreach_succ u hu_lt).2 hu_reach
    rcases hres.new_reach u hu_lt hsome with hrd | hmem
    · exact absurd hrd hnot
    · exact hmem

private lemma bfsLayers_inv {cap f : List (List Bool)} {N : ℕ} (hN : 0 < N) :
    BFSInv cap f N (N - 1) (bfsLayers cap f N) := by
  have hiter : ∀ k, BFSInv cap f N k ((bfsLayer cap f N)^[k] (initBFS N)) := by
    intro k
    induction k with
    | zero => exact bfsInv_init hN
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact bfsLayer_preserves ih
  exact hiter (N - 1)

private lemma reconstruct_from_spec {cap f : List (List Bool)} {N : ℕ}
    {parent : List (Option ℕ)} {frontier : List ℕ}
    (hinv : BFSInv cap f N (N - 1) (parent, frontier)) :
    ∀ (k v K : ℕ) (acc : List ℕ),
      v < N → (parent.getD v none).isSome = true →
      ReachLe cap f N k v → (∀ m < k, ¬ReachLe cap f N m v) → k < K →
      ∃ q, ((reconstructStep parent)^[K] (some v, acc)) = (none, q ++ acc) ∧
        IsResPath cap f N q ∧ q.Nodup ∧ q.head? = some 0 ∧ q.getLast? = some v ∧
        ∀ z ∈ q, ReachLe cap f N k z := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro v K acc hv_lt hvsome hvk hmin hkK
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hv0 : v = 0 := (reachLe_zero_iff (by omega)).1 hvk
      subst hv0
      obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
      rw [Function.iterate_succ_apply]
      have hstep0 : reconstructStep parent (some 0, acc) = (none, 0 :: acc) := by
        simp [reconstructStep]
      have hfix : ∀ n, (reconstructStep parent)^[n] (none, 0 :: acc) = (none, 0 :: acc) := by
        intro n
        induction n with
        | zero => rfl
        | succ n ihn => rw [Function.iterate_succ_apply', ihn]; rfl
      rw [hstep0, hfix]
      refine ⟨[0], rfl, ⟨by simp, fun z hz => ?_, fun i hi => by simp at hi⟩,
          List.nodup_singleton 0, rfl, rfl, fun z hz => ?_⟩
      · rw [List.mem_singleton] at hz; subst hz; exact hv_lt
      · rw [List.mem_singleton] at hz; subst hz; exact hvk
    · have hv0 : v ≠ 0 := by
        intro h0; subst h0
        exact hmin 0 hk_pos ((reachLe_zero_iff (by omega)).2 rfl)
      obtain ⟨u, hu_eq⟩ := Option.isSome_iff_exists.mp hvsome
      obtain ⟨hu_lt, hadj_uv, hpred⟩ := hinv.parent_spec v hv_lt hv0 u hu_eq
      obtain ⟨k', hk'_lt, huk'⟩ := hpred k hvk
      classical
      let k0 := Nat.find (⟨k', hk'_lt, huk'⟩ : ∃ m, m < k ∧ ReachLe cap f N m u)
      have hk0_spec := Nat.find_spec (⟨k', hk'_lt, huk'⟩ : ∃ m, m < k ∧ ReachLe cap f N m u)
      have hk0_lt : k0 < k := hk0_spec.1
      have huk0 : ReachLe cap f N k0 u := hk0_spec.2
      have hk0_min : ∀ m < k0, ¬ReachLe cap f N m u := fun m hm hr =>
        Nat.find_min (⟨k', hk'_lt, huk'⟩ : ∃ m, m < k ∧ ReachLe cap f N m u) hm
          ⟨lt_trans hm hk0_lt, hr⟩
      have hk_le : k ≤ N - 1 := by
        by_contra hgt
        exact hmin (N - 1) (by omega) ((hinv.reach_iff v hv_lt).1 hvsome)
      have husome : (parent.getD u none).isSome = true :=
        (hinv.reach_iff u hu_lt).2 (reachLe_mono (by omega : k0 ≤ N - 1) huk0)
      obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
      obtain ⟨q_u, hrec_u, hres_u, hnd_u, hhead_u, hlast_u, hreach_u⟩ :=
        ih k0 hk0_lt u K' (v :: acc) hu_lt husome huk0 hk0_min (by omega)
      have hstep : reconstructStep parent (some v, acc) = (some u, v :: acc) := by
        change (if v == 0 then (none, 0 :: acc) else (parent.getD v none, v :: acc)) =
          (some u, v :: acc)
        simp only [beq_iff_eq, hv0, ↓reduceIte, hu_eq]
      rw [Function.iterate_succ_apply, hstep, hrec_u]
      refine ⟨q_u ++ [v], by simp, ⟨by simp, fun z hz => ?_, fun i hi => ?_⟩, ?_, ?_, ?_, ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact hres_u.2.1 z hz
        · exact hv_lt
      · simp only [List.length_append, List.length_singleton] at hi
        by_cases hil : i + 1 < q_u.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hil]
          exact hres_u.2.2 i hil
        · have hsub : i + 1 - q_u.length = 0 := by omega
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          simp only [hsub, List.getElem_singleton]
          rw [List.getLast?_eq_some_iff] at hlast_u
          obtain ⟨pre, hpre⟩ := hlast_u
          have hqi : q_u[i]'(by omega) = u := by
            have hlen_q : q_u.length = pre.length + 1 := by simp [hpre]
            simp [hpre, show i = pre.length by omega]
          rw [hqi]
          exact hadj_uv
      · rw [List.nodup_append]
        refine ⟨hnd_u, List.nodup_singleton v, fun z hz w hzw => ?_⟩
        rw [List.mem_singleton] at hzw
        subst hzw
        intro hzv
        subst hzv
        exact hmin k0 hk0_lt (hreach_u z hz)
      · rcases q_u with _ | ⟨a, rest⟩
        · exact absurd rfl hres_u.1
        · simpa using hhead_u
      · simp
      · intro z hz
        simp only [List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact reachLe_mono (le_of_lt hk0_lt) (hreach_u z hz)
        · exact hvk

/-- **Correctness of Layerwise BFS**: on an instance `I` and flow matrix `f`, `bfsPath I f`
returns either `some p` where `p` is a duplicate-free residual `0`--`1` path in `{0, ..., N - 1}`,
or `none` in which case `S = {x < N | parent[x].isSome}` is an `s`--`t` cut with no crossing
residual arcs. -/
theorem bfs_correct (I : DDPInstance) (f : List (List Bool)) :
    let N := splitSize I.n
    let cap := splitCapMat I
    let parent := (bfsLayers cap f N).1
    (∃ p, bfsPath I f = some p ∧ p.Nodup ∧ p.head? = some 0 ∧ p.getLast? = some 1 ∧
        (∀ x ∈ p, x < N) ∧
        ∀ i (hi : i + 1 < p.length), resAdj cap f p[i] p[i + 1] = true) ∨
    (bfsPath I f = none ∧
      (∀ x ∈ (Finset.range N).filter (fun x => (parent.getD x none).isSome), x < N) ∧
      0 ∈ (Finset.range N).filter (fun x => (parent.getD x none).isSome) ∧
      1 ∉ (Finset.range N).filter (fun x => (parent.getD x none).isSome) ∧
      ∀ u ∈ (Finset.range N).filter (fun x => (parent.getD x none).isSome),
        ∀ v ∈ Finset.range N, v ∉ (Finset.range N).filter (fun x => (parent.getD x none).isSome) →
        resAdj cap f u v = false) := by
  intro N cap parent
  have hN : 2 ≤ N := by change 2 ≤ splitSize I.n; rw [splitSize_eq]; omega
  have hinv := bfsLayers_inv (cap := cap) (f := f) (N := N) (by omega)
  change BFSInv cap f N (N - 1) (parent, (bfsLayers cap f N).2) at hinv
  by_cases h1 : (parent.getD 1 none).isSome = true
  · left
    have hreach1 : ReachLe cap f N (N - 1) 1 := (hinv.reach_iff 1 (by omega)).1 h1
    classical
    let k := Nat.find (⟨N - 1, hreach1⟩ : ∃ m, ReachLe cap f N m 1)
    have hvk : ReachLe cap f N k 1 :=
      Nat.find_spec (⟨N - 1, hreach1⟩ : ∃ m, ReachLe cap f N m 1)
    have hk_le : k ≤ N - 1 := Nat.find_min' (⟨N - 1, hreach1⟩ : ∃ m, ReachLe cap f N m 1) hreach1
    have hmin : ∀ m < k, ¬ReachLe cap f N m 1 := fun m hm =>
      Nat.find_min (⟨N - 1, hreach1⟩ : ∃ m, ReachLe cap f N m 1) hm
    obtain ⟨q, hrec, hres, hnd, hhead, hlast, _⟩ :=
      reconstruct_from_spec hinv k 1 N [] (by omega) h1 hvk hmin (by omega)
    refine ⟨q, ?_, hnd, hhead, hlast, hres.2.1, hres.2.2⟩
    change (if (parent.getD 1 none).isSome then some (reconstructPath N parent) else none) = some q
    simp only [h1, ↓reduceIte, Option.some.injEq]
    dsimp only [reconstructPath]
    rw [hrec]
    simp
  · right
    have h1f : (parent.getD 1 none).isSome = false := Bool.eq_false_iff.mpr h1
    have h0t : (parent.getD 0 none).isSome = true :=
      (hinv.reach_iff 0 (by omega)).2 (reachLe_mono (by omega : 0 ≤ N - 1)
        ((reachLe_zero_iff (by omega)).2 rfl))
    refine ⟨?_, fun _ hx => Finset.mem_range.mp (Finset.mem_filter.mp hx).1, ?_, ?_, ?_⟩
    · change (if (parent.getD 1 none).isSome then _ else none) = none
      rw [h1f]
      simp
    · simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, h0t⟩
    · simp only [Finset.mem_filter, h1f]
      rintro ⟨_, h⟩
      cases h
    · intro u hu v hv hv_out
      simp only [Finset.mem_filter, Finset.mem_range] at hu hv hv_out
      rw [Bool.eq_false_iff]
      intro hadj
      obtain ⟨p, hp, hhead, hlast, _⟩ := (hinv.reach_iff u hu.1).1 hu.2
      have hv_reach : ReachLe cap f N (N - 1) v := by
        refine resReach_le_length_minus_one (p := p ++ [v])
          ⟨by simp, fun z hz => ?_, fun i hi => ?_⟩ ?_ (by simp)
        · simp only [List.mem_append, List.mem_singleton] at hz
          rcases hz with hz | rfl
          · exact hp.2.1 z hz
          · exact hv
        · simp only [List.length_append, List.length_singleton] at hi
          by_cases hil : i + 1 < p.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hil]
            exact hp.2.2 i hil
          · have hsub : i + 1 - p.length = 0 := by omega
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            simp only [hsub, List.getElem_singleton]
            rw [List.getLast?_eq_some_iff] at hlast
            obtain ⟨pre, hpre⟩ := hlast
            have hpi : p[i]'(by omega) = u := by
              have hlen_p : p.length = pre.length + 1 := by simp [hpre]
              simp [hpre, show i = pre.length by omega]
            rw [hpi]
            exact hadj
        · rcases p with _ | ⟨a, rest⟩
          · exact absurd rfl hp.1
          · simpa using hhead
      exact hv_out ⟨hv, (hinv.reach_iff v hv).2 hv_reach⟩

end BFSCorrectness

end PaperLib.Computability.DirectedDisjointPaths
