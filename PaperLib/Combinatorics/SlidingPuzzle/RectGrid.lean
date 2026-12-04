module

public import PaperLib.Combinatorics.Grid.FlatRectGrid
public import PaperLib.Combinatorics.SlidingPuzzle.Holonomy

/-!
# Story–Johnson Sliding Puzzles on Finite Rectangular Grid Graphs

Determines the return-blank holonomy subgroup and complete solvability and two-component
classification for sliding-tile puzzles on `Combinatorics.Grid.rectGridGraph m n` and its row-major
flattened counterpart `Combinatorics.Grid.flatRectGridGraph m n` for all `2 ≤ m` and `2 ≤ n`:

1. **Rectangular Grid Return-Blank Holonomy (`thm:sp_rect_grid_holonomy`)**:
   By `2`-row and row-by-row `4`-cycle induction via `Equiv.Perm.ThreeCyclesIn`, for all `2 ≤ m`
   and `2 ≤ n` and every base vertex `v₀`, the return-blank holonomy subgroups of
   `rectGridGraph m n` and `flatRectGridGraph m n` equal the full alternating point stabilizers
   `alternatingGroup _ ⊓ MulAction.stabilizer (Equiv.Perm _) v₀`.
2. **Story–Johnson Rectangular Grid Solvability and Two-Component Classification
   (`thm:sp_rect_grid_solvability`)**:
   Exact checkerboard coloring, bipartite sign-coloring invariant, Manhattan shortest-path distance,
   and `List.TFAE` reachability criteria on both `rectGridGraph m n` and `flatRectGridGraph m n`,
   partition into exactly two reachability classes (`card_quotient_slidingSetoid_* = 2`), and exact
   component cardinality `(m * n)! / 2` for both solvable and odd-swap orbits.

## Main declarations

- `Combinatorics.Grid.mem_returnBlankSubgroup_rectGridGraph_iff`,
  `Combinatorics.Grid.returnBlankSubgroup_rectGridGraph_eq_alternating_inf_stabilizer`,
  `Combinatorics.Grid.mem_returnBlankSubgroup_flatRectGridGraph_iff`,
  `Combinatorics.Grid.returnBlankSubgroup_flatRectGridGraph_eq_alternating_inf_stabilizer`
- `Combinatorics.Grid.slidingReachable_rectGridGraph_iff_coloring`,
  `Combinatorics.Grid.slidingReachable_rectGridGraph_iff_sign_eq_pow_dist`,
  `Combinatorics.Grid.slidingReachable_rectGridGraph_tfae`,
  `Combinatorics.Grid.slidingReachable_rectGridGraph_one_iff_coloring`,
  `Combinatorics.Grid.slidingReachable_rectGridGraph_one_iff_sign_eq_pow_dist`,
  `Combinatorics.Grid.slidingReachable_rectGridGraph_odd_iff_not_one`,
  `Combinatorics.Grid.slidingReachable_rectGridGraph_one_or_odd`,
  `Combinatorics.Grid.card_quotient_slidingSetoid_rectGridGraph`,
  `Combinatorics.Grid.card_slidingReachable_rectGridGraph_one`,
  `Combinatorics.Grid.card_slidingReachable_rectGridGraph_odd`
- `Combinatorics.Grid.slidingReachable_flatRectGridGraph_iff_coloring`,
  `Combinatorics.Grid.slidingReachable_flatRectGridGraph_iff_sign_eq_pow_dist`,
  `Combinatorics.Grid.slidingReachable_flatRectGridGraph_tfae`,
  `Combinatorics.Grid.slidingReachable_flatRectGridGraph_one_iff_coloring`,
  `Combinatorics.Grid.slidingReachable_flatRectGridGraph_one_iff_sign_eq_pow_dist`,
  `Combinatorics.Grid.slidingReachable_flatRectGridGraph_odd_iff_not_one`,
  `Combinatorics.Grid.slidingReachable_flatRectGridGraph_one_or_odd`,
  `Combinatorics.Grid.card_quotient_slidingSetoid_flatRectGridGraph`,
  `Combinatorics.Grid.card_slidingReachable_flatRectGridGraph_one`,
  `Combinatorics.Grid.card_slidingReachable_flatRectGridGraph_odd`
-/

@[expose] public section

namespace Combinatorics.Grid

/-! ### Return-blank holonomy on rectangular grid graphs -/

section ReturnBlankHolonomy

private lemma cell_ne_fst {m n : ℕ} {r₁ r₂ : ℕ} {hr₁ : r₁ < m} {hr₂ : r₂ < m}
    {c₁ c₂ : Fin n} (h : r₁ ≠ r₂) :
    ((⟨r₁, hr₁⟩ : Fin m), c₁) ≠ ((⟨r₂, hr₂⟩ : Fin m), c₂) :=
  fun heq ↦ h (congrArg (fun p : Fin m × Fin n ↦ (p.1 : ℕ)) heq)

private lemma cell_ne_snd {m n : ℕ} {r₁ r₂ : Fin m} {c₁ c₂ : ℕ} {hc₁ : c₁ < n} {hc₂ : c₂ < n}
    (h : c₁ ≠ c₂) :
    (r₁, (⟨c₁, hc₁⟩ : Fin n)) ≠ (r₂, (⟨c₂, hc₂⟩ : Fin n)) :=
  fun heq ↦ h (congrArg (fun p : Fin m × Fin n ↦ (p.2 : ℕ)) heq)

private lemma adj_down {m n : ℕ} {k : ℕ} (hk : k + 1 < m) (c : Fin n) :
    (rectGridGraph m n).Adj (⟨k, by omega⟩, c) (⟨k + 1, hk⟩, c) :=
  IsDownStep.adj ⟨rfl, rfl⟩

private lemma adj_right {m n : ℕ} (r : Fin m) {k : ℕ} (hk : k + 1 < n) :
    (rectGridGraph m n).Adj (r, ⟨k, by omega⟩) (r, ⟨k + 1, hk⟩) :=
  IsRightStep.adj ⟨rfl, rfl⟩

private def downWalk {m n : ℕ} (hm : 0 < m) (c : Fin n) :
    ∀ (k : ℕ) (hk : k < m), (rectGridGraph m n).Walk (⟨0, hm⟩, c) (⟨k, hk⟩, c)
  | 0, _ => .nil
  | k + 1, hk => (downWalk hm c k (by omega)).append (.cons (adj_down hk c) .nil)

private lemma mem_support_downWalk {m n : ℕ} (hm : 0 < m) (c : Fin n) :
    ∀ (k : ℕ) (hk : k < m) {z : Fin m × Fin n},
      z ∈ (downWalk hm c k hk).support → (z.1 : ℕ) ≤ k ∧ z.2 = c
  | 0, _, _, hz => by
    simp only [downWalk, SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz; exact ⟨le_rfl, rfl⟩
  | k + 1, _, _, hz => by
    rw [downWalk, SimpleGraph.Walk.mem_support_append_iff] at hz
    rcases hz with h1 | h2
    · obtain ⟨hle, hc⟩ := mem_support_downWalk hm c k (by omega) h1
      exact ⟨Nat.le_succ_of_le hle, hc⟩
    · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl
      · exact ⟨Nat.le_succ k, rfl⟩
      · exact ⟨le_rfl, rfl⟩

private def rightWalk {m n : ℕ} (hn : 0 < n) (r : Fin m) :
    ∀ (k : ℕ) (hk : k < n), (rectGridGraph m n).Walk (r, ⟨0, hn⟩) (r, ⟨k, hk⟩)
  | 0, _ => .nil
  | k + 1, hk => (rightWalk hn r k (by omega)).append (.cons (adj_right r hk) .nil)

private lemma mem_support_rightWalk {m n : ℕ} (hn : 0 < n) (r : Fin m) :
    ∀ (k : ℕ) (hk : k < n) {z : Fin m × Fin n},
      z ∈ (rightWalk hn r k hk).support → z.1 = r ∧ (z.2 : ℕ) ≤ k
  | 0, _, _, hz => by
    simp only [rightWalk, SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz; exact ⟨rfl, le_rfl⟩
  | k + 1, _, _, hz => by
    rw [rightWalk, SimpleGraph.Walk.mem_support_append_iff] at hz
    rcases hz with h1 | h2
    · obtain ⟨hr, hle⟩ := mem_support_rightWalk hn r k (by omega) h1
      exact ⟨hr, Nat.le_succ_of_le hle⟩
    · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl
      · exact ⟨rfl, Nat.le_succ k⟩
      · exact ⟨rfl, le_rfl⟩

private def downRightWalk {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (r : Fin m) (c : Fin n) :
    (rectGridGraph m n).Walk (⟨0, hm⟩, ⟨0, hn⟩) (r, c) :=
  (downWalk hm ⟨0, hn⟩ r.1 r.2).append (rightWalk hn r c.1 c.2)

private lemma mem_support_downRightWalk {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (r : Fin m) (c : Fin n) {z : Fin m × Fin n}
    (hz : z ∈ (downRightWalk hm hn r c).support) :
    (z.1 : ℕ) ≤ r.1 ∧ (z.2 : ℕ) ≤ c.1 ∧ ((z.2 : ℕ) = 0 ∨ (z.1 : ℕ) = r.1) := by
  rw [downRightWalk, SimpleGraph.Walk.mem_support_append_iff] at hz
  rcases hz with h1 | h2
  · obtain ⟨hr, hc⟩ := mem_support_downWalk hm ⟨0, hn⟩ r.1 r.2 h1
    exact ⟨hr, by simp [hc], Or.inl (congrArg Fin.val hc)⟩
  · obtain ⟨hr, hc⟩ := mem_support_rightWalk hn r c.1 c.2 h2
    exact ⟨by simp [hr], hc, Or.inr (congrArg Fin.val hr)⟩

private def rightDownWalk {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (r : Fin m) (c : Fin n) :
    (rectGridGraph m n).Walk (⟨0, hm⟩, ⟨0, hn⟩) (r, c) :=
  (rightWalk hn ⟨0, hm⟩ c.1 c.2).append (downWalk hm c r.1 r.2)

private lemma mem_support_rightDownWalk {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (r : Fin m) (c : Fin n) {z : Fin m × Fin n}
    (hz : z ∈ (rightDownWalk hm hn r c).support) :
    (z.1 : ℕ) ≤ r.1 ∧ (z.2 : ℕ) ≤ c.1 ∧ ((z.1 : ℕ) = 0 ∨ (z.2 : ℕ) = c.1) := by
  rw [rightDownWalk, SimpleGraph.Walk.mem_support_append_iff] at hz
  rcases hz with h1 | h2
  · obtain ⟨hr, hc⟩ := mem_support_rightWalk hn ⟨0, hm⟩ c.1 c.2 h1
    exact ⟨by simp [hr], hc, Or.inl (congrArg Fin.val hr)⟩
  · obtain ⟨hr, hc⟩ := mem_support_downWalk hm c r.1 r.2 h2
    exact ⟨hr, by simp [hc], Or.inr (congrArg Fin.val hc)⟩

private lemma threeCycle_unitSquare_mem {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {i j : ℕ} (hi : i + 1 < m) (hj : j + 1 < n) :
    Equiv.swap ((⟨i, by omega⟩ : Fin m), (⟨j + 1, hj⟩ : Fin n))
        ((⟨i + 1, hi⟩ : Fin m), (⟨j + 1, hj⟩ : Fin n)) *
      Equiv.swap ((⟨i + 1, hi⟩ : Fin m), (⟨j + 1, hj⟩ : Fin n))
        ((⟨i + 1, hi⟩ : Fin m), (⟨j, by omega⟩ : Fin n)) ∈
      (rectGridGraph m n).returnBlankSubgroup (⟨0, hm⟩, ⟨0, hn⟩) := by
  refine SimpleGraph.swap_mul_swap_mem_returnBlankSubgroup_of_fourCycle
    (a := (⟨i, by omega⟩, ⟨j, by omega⟩))
    (adj_right ⟨i, by omega⟩ hj) (adj_down hi ⟨j + 1, hj⟩)
    (adj_right ⟨i + 1, hi⟩ hj).symm (adj_down hi ⟨j, by omega⟩).symm
    (downRightWalk hm hn ⟨i, by omega⟩ ⟨j, by omega⟩) ?_ ?_ ?_
  · intro h; obtain ⟨_, h2, _⟩ := mem_support_downRightWalk hm hn _ _ h; dsimp at h2; omega
  · intro h; obtain ⟨h1, _, _⟩ := mem_support_downRightWalk hm hn _ _ h; dsimp at h1; omega
  · intro h; obtain ⟨h1, _, _⟩ := mem_support_downRightWalk hm hn _ _ h; dsimp at h1; omega

private lemma threeCycle_topBand_mem {m n : ℕ} (hm : 2 ≤ m) (hn : 0 < n)
    {j : ℕ} (hj1 : 1 ≤ j) (hj : j + 1 < n) :
    Equiv.swap ((⟨0, by omega⟩ : Fin m), (⟨j, by omega⟩ : Fin n))
        ((⟨0, by omega⟩ : Fin m), (⟨j + 1, hj⟩ : Fin n)) *
      Equiv.swap ((⟨0, by omega⟩ : Fin m), (⟨j + 1, hj⟩ : Fin n))
        ((⟨1, by omega⟩ : Fin m), (⟨j + 1, hj⟩ : Fin n)) ∈
      (rectGridGraph m n).returnBlankSubgroup (⟨0, by omega⟩, ⟨0, hn⟩) := by
  refine SimpleGraph.swap_mul_swap_mem_returnBlankSubgroup_of_fourCycle
    (a := (⟨1, by omega⟩, ⟨j, by omega⟩))
    (adj_down (k := 0) (by omega) ⟨j, by omega⟩).symm (adj_right ⟨0, by omega⟩ hj)
    (adj_down (k := 0) (by omega) ⟨j + 1, hj⟩) (adj_right ⟨1, by omega⟩ hj).symm
    (downRightWalk (by omega) hn ⟨1, by omega⟩ ⟨j, by omega⟩) ?_ ?_ ?_
  · intro h; obtain ⟨_, _, h3⟩ := mem_support_downRightWalk (by omega) hn _ _ h; dsimp at h3; omega
  · intro h; obtain ⟨_, h2, _⟩ := mem_support_downRightWalk (by omega) hn _ _ h; dsimp at h2; omega
  · intro h; obtain ⟨_, h2, _⟩ := mem_support_downRightWalk (by omega) hn _ _ h; dsimp at h2; omega

private lemma threeCycle_leftBand_mem {m n : ℕ} (hm : 0 < m) (hn : 2 ≤ n)
    {i : ℕ} (hi1 : 1 ≤ i) (hi : i + 1 < m) :
    Equiv.swap ((⟨i + 1, hi⟩ : Fin m), (⟨1, by omega⟩ : Fin n))
        ((⟨i + 1, hi⟩ : Fin m), (⟨0, by omega⟩ : Fin n)) *
      Equiv.swap ((⟨i + 1, hi⟩ : Fin m), (⟨0, by omega⟩ : Fin n))
        ((⟨i, by omega⟩ : Fin m), (⟨0, by omega⟩ : Fin n)) ∈
      (rectGridGraph m n).returnBlankSubgroup (⟨0, hm⟩, ⟨0, by omega⟩) := by
  refine SimpleGraph.swap_mul_swap_mem_returnBlankSubgroup_of_fourCycle
    (a := (⟨i, by omega⟩, ⟨1, by omega⟩))
    (adj_down hi ⟨1, by omega⟩) (adj_right ⟨i + 1, hi⟩ (k := 0) (by omega)).symm
    (adj_down hi ⟨0, by omega⟩).symm (adj_right ⟨i, by omega⟩ (k := 0) (by omega))
    (rightDownWalk hm (by omega) ⟨i, by omega⟩ ⟨1, by omega⟩) ?_ ?_ ?_
  · intro h; obtain ⟨h1, _, _⟩ := mem_support_rightDownWalk hm (by omega) _ _ h; dsimp at h1; omega
  · intro h; obtain ⟨h1, _, _⟩ := mem_support_rightDownWalk hm (by omega) _ _ h; dsimp at h1; omega
  · intro h; obtain ⟨_, _, h3⟩ := mem_support_rightDownWalk hm (by omega) _ _ h; dsimp at h3; omega

private lemma threeCyclesIn_twoRows {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ∀ k : ℕ, 2 ≤ k → k ≤ n →
      Equiv.Perm.ThreeCyclesIn
        ((rectGridGraph m n).returnBlankSubgroup (⟨0, by omega⟩, ⟨0, by omega⟩))
        {z : Fin m × Fin n | (z.1 : ℕ) < 2 ∧ (z.2 : ℕ) < k ∧
          z ≠ (⟨0, by omega⟩, ⟨0, by omega⟩)} := by
  intro k hk2
  refine Nat.le_induction ?_ ?_ k hk2
  · intro _
    have htriple := Equiv.Perm.ThreeCyclesIn.of_triple
      (cell_ne_fst (by omega)) (cell_ne_snd (by omega)) (cell_ne_fst (by omega))
      (threeCycle_unitSquare_mem (m := m) (n := n) (by omega) (by omega)
        (i := 0) (j := 0) (by omega) (by omega))
    refine htriple.mono fun ⟨⟨r, _⟩, ⟨c, _⟩⟩ ⟨hr2, hc2, hne⟩ ↦ ?_
    dsimp only at hr2 hc2
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;>
      rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
    · exact absurd rfl hne
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  · intro k hk2 ih hk1
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hstep := (ih (by omega)).insert_two_of_mem_threeCycle
      (u := (⟨0, by omega⟩, ⟨j, by omega⟩)) (v := (⟨1, by omega⟩, ⟨j, by omega⟩))
      (x := (⟨0, by omega⟩, ⟨j + 1, by omega⟩)) (y := (⟨1, by omega⟩, ⟨j + 1, by omega⟩))
      ⟨by dsimp; omega, by dsimp; omega, cell_ne_snd (by omega)⟩
      ⟨by dsimp; omega, by dsimp; omega, cell_ne_fst (by omega)⟩ (cell_ne_fst (by omega))
      (threeCycle_unitSquare_mem (by omega) (by omega) (i := 0) (j := j) (by omega) (by omega))
      (threeCycle_topBand_mem hm (by omega) (j := j) (by omega) (by omega))
    refine hstep.mono fun ⟨⟨r, _⟩, ⟨c, _⟩⟩ ⟨hr2, hcj, hne⟩ ↦ ?_
    dsimp only at hr2 hcj
    by_cases hceq : c = j + 1
    · subst hceq
      rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨hr2, by dsimp; omega, hne⟩)

private lemma threeCyclesIn_addRow {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {i : ℕ} (hi1 : 1 ≤ i) (hi : i + 1 < m)
    (hprev : Equiv.Perm.ThreeCyclesIn
      ((rectGridGraph m n).returnBlankSubgroup (⟨0, by omega⟩, ⟨0, by omega⟩))
      {z : Fin m × Fin n | (z.1 : ℕ) < i + 1 ∧ z ≠ (⟨0, by omega⟩, ⟨0, by omega⟩)}) :
    ∀ k : ℕ, 2 ≤ k → k ≤ n →
      Equiv.Perm.ThreeCyclesIn
        ((rectGridGraph m n).returnBlankSubgroup (⟨0, by omega⟩, ⟨0, by omega⟩))
        {z : Fin m × Fin n |
          ((z.1 : ℕ) < i + 1 ∨ ((z.1 : ℕ) = i + 1 ∧ (z.2 : ℕ) < k)) ∧
            z ≠ (⟨0, by omega⟩, ⟨0, by omega⟩)} := by
  intro k hk2
  refine Nat.le_induction ?_ ?_ k hk2
  · intro _
    have hstep := hprev.insert_two_of_mem_threeCycle
      (u := (⟨i, by omega⟩, ⟨1, by omega⟩)) (v := (⟨i, by omega⟩, ⟨0, by omega⟩))
      (x := (⟨i + 1, hi⟩, ⟨1, by omega⟩)) (y := (⟨i + 1, hi⟩, ⟨0, by omega⟩))
      ⟨by dsimp; omega, cell_ne_snd (by omega)⟩
      ⟨by dsimp; omega, cell_ne_fst (by omega)⟩ (cell_ne_snd (by omega))
      (threeCycle_leftBand_mem (by omega) hn hi1 hi)
      (threeCycle_unitSquare_mem (by omega) (by omega) (i := i) (j := 0) hi (by omega))
    refine hstep.mono fun ⟨⟨r, _⟩, ⟨c, _⟩⟩ ⟨hrc, hne⟩ ↦ ?_
    rcases hrc with hlt | ⟨rfl, hc2⟩
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨hlt, hne⟩)
    · dsimp only at hc2
      rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · exact Set.mem_insert _ _
  · intro k hk2 ih hk1
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hstep := (ih (by omega)).insert_of_mem_threeCycle
      (u := (⟨i + 1, hi⟩, ⟨j, by omega⟩))
      (v := (⟨i, by omega⟩, ⟨j + 1, by omega⟩))
      (x := (⟨i + 1, hi⟩, ⟨j + 1, by omega⟩))
      ⟨Or.inr ⟨rfl, by dsimp; omega⟩, cell_ne_fst (by omega)⟩
      ⟨Or.inl (by dsimp; omega), cell_ne_snd (by omega)⟩ (cell_ne_fst (by omega))
      (by
        rw [Equiv.Perm.threeCycle_rot_left
          (cell_ne_fst (by omega)) (cell_ne_fst (by omega)) (cell_ne_snd (by omega))]
        exact threeCycle_unitSquare_mem (by omega) (by omega) hi (by omega))
    refine hstep.mono fun ⟨⟨r, _⟩, ⟨c, _⟩⟩ ⟨hrc, hne⟩ ↦ ?_
    rcases hrc with hlt | ⟨rfl, hcj⟩
    · exact Set.mem_insert_of_mem _ ⟨Or.inl hlt, hne⟩
    · dsimp only at hcj
      by_cases hceq : c = j + 1
      · subst hceq; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨Or.inr ⟨rfl, by dsimp; omega⟩, hne⟩

private lemma threeCyclesIn_rows {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ∀ r : ℕ, 2 ≤ r → r ≤ m →
      Equiv.Perm.ThreeCyclesIn
        ((rectGridGraph m n).returnBlankSubgroup (⟨0, by omega⟩, ⟨0, by omega⟩))
        {z : Fin m × Fin n | (z.1 : ℕ) < r ∧ z ≠ (⟨0, by omega⟩, ⟨0, by omega⟩)} := by
  intro r hr2
  refine Nat.le_induction ?_ ?_ r hr2
  · intro _
    exact (threeCyclesIn_twoRows hm hn n hn le_rfl).mono fun z hz ↦ ⟨hz.1, z.2.2, hz.2⟩
  · intro r hr2 ih hr1
    obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
    refine (threeCyclesIn_addRow hm hn (by omega) (by omega) (ih (by omega)) n hn le_rfl).mono
      fun z ⟨hz1, hzne⟩ ↦ ⟨?_, hzne⟩
    by_cases hlt : (z.1 : ℕ) < i + 1
    · exact Or.inl hlt
    · exact Or.inr ⟨by omega, z.2.2⟩

/-- **Rectangular Grid Return-Blank Holonomy**: for all `2 ≤ m`, `2 ≤ n`, and `v₀ : Fin m × Fin n`,
`(rectGridGraph m n).returnBlankSubgroup v₀` consists precisely of the even permutations fixing
`v₀`. -/
theorem mem_returnBlankSubgroup_rectGridGraph_iff {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (v₀ : Fin m × Fin n) {σ : Equiv.Perm (Fin m × Fin n)} :
    σ ∈ (rectGridGraph m n).returnBlankSubgroup v₀ ↔
      σ ∈ alternatingGroup (Fin m × Fin n) ∧ σ v₀ = v₀ := by
  obtain ⟨w⟩ := reachable_rectGridGraph (⟨0, by omega⟩, ⟨0, by omega⟩) v₀
  have hall : Equiv.Perm.ThreeCyclesIn
      ((rectGridGraph m n).returnBlankSubgroup (⟨0, by omega⟩, ⟨0, by omega⟩))
      {z : Fin m × Fin n | z ≠ (⟨0, by omega⟩, ⟨0, by omega⟩)} :=
    (threeCyclesIn_rows hm hn m hm le_rfl).mono fun z hz ↦ ⟨z.1.2, hz⟩
  exact SimpleGraph.mem_returnBlankSubgroup_iff_of_walk_alt (isBipartite_rectGridGraph m n) w
    (fun _ hσ hfix ↦ hall.mem_of_alternatingGroup_fix hσ hfix)

/-- Subgroup-equality form of `Combinatorics.Grid.mem_returnBlankSubgroup_rectGridGraph_iff`. -/
theorem returnBlankSubgroup_rectGridGraph_eq_alternating_inf_stabilizer {m n : ℕ} (hm : 2 ≤ m)
    (hn : 2 ≤ n) (v₀ : Fin m × Fin n) :
    (rectGridGraph m n).returnBlankSubgroup v₀ =
      alternatingGroup (Fin m × Fin n) ⊓
        MulAction.stabilizer (Equiv.Perm (Fin m × Fin n)) v₀ := by
  ext σ
  rw [mem_returnBlankSubgroup_rectGridGraph_iff hm hn v₀, Subgroup.mem_inf,
    MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def]

/-- **Flattened Rectangular Grid Return-Blank Holonomy**: for all `2 ≤ m`, `2 ≤ n`, and
`v₀ : Fin (m * n)`, `(flatRectGridGraph m n).returnBlankSubgroup v₀` consists precisely of the even
permutations fixing `v₀`. -/
theorem mem_returnBlankSubgroup_flatRectGridGraph_iff {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (v₀ : Fin (m * n)) {σ : Equiv.Perm (Fin (m * n))} :
    σ ∈ (flatRectGridGraph m n).returnBlankSubgroup v₀ ↔
      σ ∈ alternatingGroup (Fin (m * n)) ∧ σ v₀ = v₀ := by
  let e := (rectGridIsoFlat m n).symm
  rw [← SimpleGraph.Iso.permCongr_mem_returnBlankSubgroup_iff e v₀ σ,
    mem_returnBlankSubgroup_rectGridGraph_iff hm hn (e v₀)]
  refine and_congr ?_ ?_
  · rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.mem_alternatingGroup,
      Equiv.Perm.sign_permCongr]
  · simp only [Equiv.permCongr_apply]
    change e (σ (e.symm (e v₀))) = e v₀ ↔ σ v₀ = v₀
    rw [e.symm_apply_apply, e.injective.eq_iff]

/-- Subgroup-equality form of `Combinatorics.Grid.mem_returnBlankSubgroup_flatRectGridGraph_iff`. -/
theorem returnBlankSubgroup_flatRectGridGraph_eq_alternating_inf_stabilizer {m n : ℕ} (hm : 2 ≤ m)
    (hn : 2 ≤ n) (v₀ : Fin (m * n)) :
    (flatRectGridGraph m n).returnBlankSubgroup v₀ =
      alternatingGroup (Fin (m * n)) ⊓
        MulAction.stabilizer (Equiv.Perm (Fin (m * n))) v₀ := by
  ext σ
  rw [mem_returnBlankSubgroup_flatRectGridGraph_iff hm hn v₀, Subgroup.mem_inf,
    MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def]

end ReturnBlankHolonomy

/-! ### Complete solvability classification on rectangular grids -/

section SolvabilityClassification

private lemma mem_returnBlank_rect {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (v₀ : Fin m × Fin n)
    (σ : Equiv.Perm (Fin m × Fin n)) (hσ : σ ∈ alternatingGroup (Fin m × Fin n))
    (hfix : σ v₀ = v₀) : σ ∈ (rectGridGraph m n).returnBlankSubgroup v₀ :=
  (mem_returnBlankSubgroup_rectGridGraph_iff hm hn v₀).mpr ⟨hσ, hfix⟩

private lemma mem_returnBlank_flat {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (v₀ : Fin (m * n))
    (σ : Equiv.Perm (Fin (m * n))) (hσ : σ ∈ alternatingGroup (Fin (m * n)))
    (hfix : σ v₀ = v₀) : σ ∈ (flatRectGridGraph m n).returnBlankSubgroup v₀ :=
  (mem_returnBlankSubgroup_flatRectGridGraph_iff hm hn v₀).mpr ⟨hσ, hfix⟩

/-- Pairwise checkerboard reachability on `rectGridGraph m n` for `2 ≤ m` and `2 ≤ n`. -/
theorem slidingReachable_rectGridGraph_iff_coloring {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (blank : Fin m × Fin n) (C₁ C₂ : Equiv.Perm (Fin m × Fin n)) :
    (rectGridGraph m n).SlidingReachable blank C₁ C₂ ↔
      (Equiv.Perm.sign (C₂ * C₁⁻¹) = 1 ↔
        rectGridColoring m n (C₁.symm blank) = rectGridColoring m n (C₂.symm blank)) :=
  SimpleGraph.slidingReachable_iff_coloring_of_returnBlank
    (preconnected_rectGridGraph m n) (rectGridColoring m n)
    (mem_returnBlank_rect hm hn blank) blank C₁ C₂

/-- Pairwise Manhattan-distance reachability on `rectGridGraph m n` for `2 ≤ m` and `2 ≤ n`. -/
theorem slidingReachable_rectGridGraph_iff_sign_eq_pow_dist {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (blank : Fin m × Fin n) (C₁ C₂ : Equiv.Perm (Fin m × Fin n)) :
    (rectGridGraph m n).SlidingReachable blank C₁ C₂ ↔
      Equiv.Perm.sign (C₂ * C₁⁻¹) = (-1 : ℤˣ) ^ rectGridDist (C₁.symm blank) (C₂.symm blank) := by
  simpa [rectGridGraph_dist] using
    SimpleGraph.slidingReachable_iff_sign_eq_pow_dist_of_returnBlank
      (preconnected_rectGridGraph m n) (rectGridColoring m n)
      (mem_returnBlank_rect hm hn blank) blank C₁ C₂

/-- Five-way equivalence of reachability criteria on `rectGridGraph m n` (`2 ≤ m`, `2 ≤ n`). -/
theorem slidingReachable_rectGridGraph_tfae {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (blank : Fin m × Fin n) (C₁ C₂ : Equiv.Perm (Fin m × Fin n)) :
    List.TFAE
      [ (rectGridGraph m n).SlidingReachable blank C₁ C₂
      , Equiv.Perm.sign (C₂ * C₁⁻¹) = 1 ↔
          rectGridColoring m n (C₁.symm blank) = rectGridColoring m n (C₂.symm blank)
      , Equiv.Perm.sign C₁ = Equiv.Perm.sign C₂ ↔
          rectGridColoring m n (C₁.symm blank) = rectGridColoring m n (C₂.symm blank)
      , (rectGridColoring m n).bipartiteSignInv blank C₁ =
          (rectGridColoring m n).bipartiteSignInv blank C₂
      , Equiv.Perm.sign (C₂ * C₁⁻¹) =
          (-1 : ℤˣ) ^ rectGridDist (C₁.symm blank) (C₂.symm blank) ] := by
  simpa [rectGridGraph_dist] using
    SimpleGraph.slidingReachable_tfae (preconnected_rectGridGraph m n) (rectGridColoring m n)
      (mem_returnBlank_rect hm hn blank) blank C₁ C₂

/-- Checkerboard solvability-to-`1` criterion on `rectGridGraph m n` for `2 ≤ m` and `2 ≤ n`. -/
theorem slidingReachable_rectGridGraph_one_iff_coloring {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (v₀ : Fin m × Fin n) (C : Equiv.Perm (Fin m × Fin n)) :
    (rectGridGraph m n).SlidingReachable v₀ C 1 ↔
      (Equiv.Perm.sign C = 1 ↔ rectGridColoring m n (C.symm v₀) = rectGridColoring m n v₀) :=
  SimpleGraph.slidingReachable_one_iff_coloring_of_returnBlank
    (preconnected_rectGridGraph m n) (rectGridColoring m n) (mem_returnBlank_rect hm hn v₀) v₀ C

/-- Manhattan-distance solvability-to-`1` criterion on `rectGridGraph m n` (`2 ≤ m`, `2 ≤ n`). -/
theorem slidingReachable_rectGridGraph_one_iff_sign_eq_pow_dist {m n : ℕ} (hm : 2 ≤ m)
    (hn : 2 ≤ n) (v₀ : Fin m × Fin n) (C : Equiv.Perm (Fin m × Fin n)) :
    (rectGridGraph m n).SlidingReachable v₀ C 1 ↔
      Equiv.Perm.sign C = (-1 : ℤˣ) ^ rectGridDist (C.symm v₀) v₀ := by
  simpa [rectGridGraph_dist] using
    SimpleGraph.slidingReachable_one_iff_sign_eq_pow_dist_of_returnBlank
      (preconnected_rectGridGraph m n) (rectGridColoring m n) (mem_returnBlank_rect hm hn v₀) v₀ C

/-- For `2 ≤ m`, `2 ≤ n`, and any odd `τ` fixing `v₀`, `C` reaches `τ` iff `C` cannot reach `1`. -/
theorem slidingReachable_rectGridGraph_odd_iff_not_one {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {v₀ : Fin m × Fin n} {τ : Equiv.Perm (Fin m × Fin n)}
    (hτ_sign : Equiv.Perm.sign τ = -1) (hτ_fix : τ v₀ = v₀)
    (C : Equiv.Perm (Fin m × Fin n)) :
    (rectGridGraph m n).SlidingReachable v₀ C τ ↔
      ¬ (rectGridGraph m n).SlidingReachable v₀ C 1 :=
  SimpleGraph.slidingReachable_odd_iff_not_one_of_returnBlank
    (preconnected_rectGridGraph m n) (rectGridColoring m n)
    (mem_returnBlank_rect hm hn v₀) hτ_sign hτ_fix C

/-- For `2 ≤ m`, `2 ≤ n`, and any odd `τ` fixing `v₀`, every `C` reaches either `1` or `τ`. -/
theorem slidingReachable_rectGridGraph_one_or_odd {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {v₀ : Fin m × Fin n} {τ : Equiv.Perm (Fin m × Fin n)}
    (hτ_sign : Equiv.Perm.sign τ = -1) (hτ_fix : τ v₀ = v₀)
    (C : Equiv.Perm (Fin m × Fin n)) :
    (rectGridGraph m n).SlidingReachable v₀ C 1 ∨
      (rectGridGraph m n).SlidingReachable v₀ C τ :=
  SimpleGraph.slidingReachable_one_or_odd_of_returnBlank
    (preconnected_rectGridGraph m n) (rectGridColoring m n)
    (mem_returnBlank_rect hm hn v₀) hτ_sign hτ_fix C

/-- On `rectGridGraph m n` (`2 ≤ m`, `2 ≤ n`), permutations partition into exactly `2` sliding
components. -/
theorem card_quotient_slidingSetoid_rectGridGraph {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (blank : Fin m × Fin n) :
    Nat.card (Quotient ((rectGridGraph m n).slidingSetoid blank)) = 2 := by
  have hcard : Fintype.card (Fin m × Fin n) = m * n := by simp [Fintype.card_prod]
  have h4 : 4 ≤ m * n := Nat.mul_le_mul hm hn
  exact SimpleGraph.card_quotient_slidingSetoid_eq_two (preconnected_rectGridGraph m n)
    (rectGridColoring m n) (mem_returnBlank_rect hm hn blank) (by omega) blank

/-- On `rectGridGraph m n` (`2 ≤ m`, `2 ≤ n`), the solvable component has size `(m * n)! / 2`. -/
theorem card_slidingReachable_rectGridGraph_one {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (v₀ : Fin m × Fin n) :
    Nat.card {C : Equiv.Perm (Fin m × Fin n) // (rectGridGraph m n).SlidingReachable v₀ C 1} =
      (m * n).factorial / 2 := by
  have hcard : Fintype.card (Fin m × Fin n) = m * n := by simp [Fintype.card_prod]
  have h4 : 4 ≤ m * n := Nat.mul_le_mul hm hn
  simpa [hcard] using SimpleGraph.natCard_slidingReachable_one_of_returnBlank
    (preconnected_rectGridGraph m n) (rectGridColoring m n)
    (mem_returnBlank_rect hm hn v₀) (by omega) v₀

/-- On `rectGridGraph m n` (`2 ≤ m`, `2 ≤ n`), any odd `v₀`-fixing `τ` has component size
`(m * n)! / 2`. -/
theorem card_slidingReachable_rectGridGraph_odd {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {v₀ : Fin m × Fin n} {τ : Equiv.Perm (Fin m × Fin n)}
    (hτ_sign : Equiv.Perm.sign τ = -1) (hτ_fix : τ v₀ = v₀) :
    Nat.card {C : Equiv.Perm (Fin m × Fin n) // (rectGridGraph m n).SlidingReachable v₀ C τ} =
      (m * n).factorial / 2 := by
  simpa [Fintype.card_prod] using SimpleGraph.natCard_slidingReachable_odd_of_returnBlank
    (preconnected_rectGridGraph m n) (rectGridColoring m n)
    (mem_returnBlank_rect hm hn v₀) hτ_sign hτ_fix

/-- Pairwise checkerboard reachability on `flatRectGridGraph m n` for `2 ≤ m` and `2 ≤ n`. -/
theorem slidingReachable_flatRectGridGraph_iff_coloring {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (blank : Fin (m * n)) (C₁ C₂ : Equiv.Perm (Fin (m * n))) :
    (flatRectGridGraph m n).SlidingReachable blank C₁ C₂ ↔
      (Equiv.Perm.sign (C₂ * C₁⁻¹) = 1 ↔
        flatRectGridColoring m n (C₁.symm blank) = flatRectGridColoring m n (C₂.symm blank)) :=
  SimpleGraph.slidingReachable_iff_coloring_of_returnBlank
    (preconnected_flatRectGridGraph m n) (flatRectGridColoring m n)
    (mem_returnBlank_flat hm hn blank) blank C₁ C₂

/-- Pairwise distance reachability on `flatRectGridGraph m n` for `2 ≤ m` and `2 ≤ n`. -/
theorem slidingReachable_flatRectGridGraph_iff_sign_eq_pow_dist {m n : ℕ} (hm : 2 ≤ m)
    (hn : 2 ≤ n) (blank : Fin (m * n)) (C₁ C₂ : Equiv.Perm (Fin (m * n))) :
    (flatRectGridGraph m n).SlidingReachable blank C₁ C₂ ↔
      Equiv.Perm.sign (C₂ * C₁⁻¹) =
        (-1 : ℤˣ) ^ (flatRectGridGraph m n).dist (C₁.symm blank) (C₂.symm blank) :=
  SimpleGraph.slidingReachable_iff_sign_eq_pow_dist_of_returnBlank
    (preconnected_flatRectGridGraph m n) (flatRectGridColoring m n)
    (mem_returnBlank_flat hm hn blank) blank C₁ C₂

/-- Five-way equivalence of reachability criteria on `flatRectGridGraph m n` (`2 ≤ m`, `2 ≤ n`). -/
theorem slidingReachable_flatRectGridGraph_tfae {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (blank : Fin (m * n)) (C₁ C₂ : Equiv.Perm (Fin (m * n))) :
    List.TFAE
      [ (flatRectGridGraph m n).SlidingReachable blank C₁ C₂
      , Equiv.Perm.sign (C₂ * C₁⁻¹) = 1 ↔
          flatRectGridColoring m n (C₁.symm blank) = flatRectGridColoring m n (C₂.symm blank)
      , Equiv.Perm.sign C₁ = Equiv.Perm.sign C₂ ↔
          flatRectGridColoring m n (C₁.symm blank) = flatRectGridColoring m n (C₂.symm blank)
      , (flatRectGridColoring m n).bipartiteSignInv blank C₁ =
          (flatRectGridColoring m n).bipartiteSignInv blank C₂
      , Equiv.Perm.sign (C₂ * C₁⁻¹) =
          (-1 : ℤˣ) ^ (flatRectGridGraph m n).dist (C₁.symm blank) (C₂.symm blank) ] :=
  SimpleGraph.slidingReachable_tfae (preconnected_flatRectGridGraph m n) (flatRectGridColoring m n)
    (mem_returnBlank_flat hm hn blank) blank C₁ C₂

/-- Checkerboard solvability-to-`1` criterion on `flatRectGridGraph m n` (`2 ≤ m`, `2 ≤ n`). -/
theorem slidingReachable_flatRectGridGraph_one_iff_coloring {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (v₀ : Fin (m * n)) (C : Equiv.Perm (Fin (m * n))) :
    (flatRectGridGraph m n).SlidingReachable v₀ C 1 ↔
      (Equiv.Perm.sign C = 1 ↔
        flatRectGridColoring m n (C.symm v₀) = flatRectGridColoring m n v₀) :=
  SimpleGraph.slidingReachable_one_iff_coloring_of_returnBlank
    (preconnected_flatRectGridGraph m n) (flatRectGridColoring m n)
    (mem_returnBlank_flat hm hn v₀) v₀ C

/-- Distance solvability-to-`1` criterion on `flatRectGridGraph m n` for `2 ≤ m` and `2 ≤ n`. -/
theorem slidingReachable_flatRectGridGraph_one_iff_sign_eq_pow_dist {m n : ℕ} (hm : 2 ≤ m)
    (hn : 2 ≤ n) (v₀ : Fin (m * n)) (C : Equiv.Perm (Fin (m * n))) :
    (flatRectGridGraph m n).SlidingReachable v₀ C 1 ↔
      Equiv.Perm.sign C = (-1 : ℤˣ) ^ (flatRectGridGraph m n).dist (C.symm v₀) v₀ :=
  SimpleGraph.slidingReachable_one_iff_sign_eq_pow_dist_of_returnBlank
    (preconnected_flatRectGridGraph m n) (flatRectGridColoring m n)
    (mem_returnBlank_flat hm hn v₀) v₀ C

/-- On `flatRectGridGraph m n` (`2 ≤ m`, `2 ≤ n`), for any odd `v₀`-fixing `τ`, `C` reaches `τ`
iff `C` cannot reach `1`. -/
theorem slidingReachable_flatRectGridGraph_odd_iff_not_one {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {v₀ : Fin (m * n)} {τ : Equiv.Perm (Fin (m * n))}
    (hτ_sign : Equiv.Perm.sign τ = -1) (hτ_fix : τ v₀ = v₀)
    (C : Equiv.Perm (Fin (m * n))) :
    (flatRectGridGraph m n).SlidingReachable v₀ C τ ↔
      ¬ (flatRectGridGraph m n).SlidingReachable v₀ C 1 :=
  SimpleGraph.slidingReachable_odd_iff_not_one_of_returnBlank
    (preconnected_flatRectGridGraph m n) (flatRectGridColoring m n)
    (mem_returnBlank_flat hm hn v₀) hτ_sign hτ_fix C

/-- On `flatRectGridGraph m n` (`2 ≤ m`, `2 ≤ n`), for any odd `v₀`-fixing `τ`, every `C` reaches
either `1` or `τ`. -/
theorem slidingReachable_flatRectGridGraph_one_or_odd {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {v₀ : Fin (m * n)} {τ : Equiv.Perm (Fin (m * n))}
    (hτ_sign : Equiv.Perm.sign τ = -1) (hτ_fix : τ v₀ = v₀)
    (C : Equiv.Perm (Fin (m * n))) :
    (flatRectGridGraph m n).SlidingReachable v₀ C 1 ∨
      (flatRectGridGraph m n).SlidingReachable v₀ C τ :=
  SimpleGraph.slidingReachable_one_or_odd_of_returnBlank
    (preconnected_flatRectGridGraph m n) (flatRectGridColoring m n)
    (mem_returnBlank_flat hm hn v₀) hτ_sign hτ_fix C

/-- On `flatRectGridGraph m n` (`2 ≤ m`, `2 ≤ n`), permutations partition into exactly `2` sliding
components. -/
theorem card_quotient_slidingSetoid_flatRectGridGraph {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (blank : Fin (m * n)) :
    Nat.card (Quotient ((flatRectGridGraph m n).slidingSetoid blank)) = 2 := by
  have hcard : Fintype.card (Fin (m * n)) = m * n := Fintype.card_fin (m * n)
  have h4 : 4 ≤ m * n := Nat.mul_le_mul hm hn
  exact SimpleGraph.card_quotient_slidingSetoid_eq_two (preconnected_flatRectGridGraph m n)
    (flatRectGridColoring m n) (mem_returnBlank_flat hm hn blank) (by omega) blank

/-- For `2 ≤ m`, `2 ≤ n`, the solvable component of `flatRectGridGraph m n` has size `(m*n)!/2`. -/
theorem card_slidingReachable_flatRectGridGraph_one {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (v₀ : Fin (m * n)) :
    Nat.card {C : Equiv.Perm (Fin (m * n)) // (flatRectGridGraph m n).SlidingReachable v₀ C 1} =
      (m * n).factorial / 2 := by
  have hcard : Fintype.card (Fin (m * n)) = m * n := Fintype.card_fin (m * n)
  have h4 : 4 ≤ m * n := Nat.mul_le_mul hm hn
  simpa [hcard] using SimpleGraph.natCard_slidingReachable_one_of_returnBlank
    (preconnected_flatRectGridGraph m n) (flatRectGridColoring m n)
    (mem_returnBlank_flat hm hn v₀) (by omega) v₀

/-- On `flatRectGridGraph m n` (`2 ≤ m`, `2 ≤ n`), any odd `v₀`-fixing `τ` has component size
`(m * n)! / 2`. -/
theorem card_slidingReachable_flatRectGridGraph_odd {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {v₀ : Fin (m * n)} {τ : Equiv.Perm (Fin (m * n))}
    (hτ_sign : Equiv.Perm.sign τ = -1) (hτ_fix : τ v₀ = v₀) :
    Nat.card {C : Equiv.Perm (Fin (m * n)) // (flatRectGridGraph m n).SlidingReachable v₀ C τ} =
      (m * n).factorial / 2 := by
  simpa [Fintype.card_fin] using SimpleGraph.natCard_slidingReachable_odd_of_returnBlank
    (preconnected_flatRectGridGraph m n) (flatRectGridColoring m n)
    (mem_returnBlank_flat hm hn v₀) hτ_sign hτ_fix

end SolvabilityClassification

end Combinatorics.Grid
