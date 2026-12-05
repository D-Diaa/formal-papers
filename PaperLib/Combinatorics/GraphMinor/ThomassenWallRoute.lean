module

public import PaperLib.Combinatorics.GraphMinor.ThomassenBoxCross

/-!
# Wire-Swap Routing Primitives on a Brick Half-Wall

This module provides the core `octGridGraph` wire-routing infrastructure on a `BrickWall`,
including adjacent wire-swap specifications, ray-prefix and ray-tail disjointness lemmas,
octant diagonal staircase walks, box-cycle/interior connectors, and frame-wire routing around
a central cavity.

## Main definitions

* `SimpleGraph.swapFin`: the adjacent transposition swapping `k` and `k + 1` in `Fin m`.
* `SimpleGraph.BrickWall.HasWireSwap`: existence of a clean adjacent wire swap of wires `k`
  and `k + 1` among `m` wires avoiding a set `Used` and future ray tails.
* `SimpleGraph.BrickWall.rayPrefixWalk`: the prefix walk along `W.ray y` up to `W.octVerts`.
* `SimpleGraph.octDiagWalk`, `SimpleGraph.octDiag`: diagonal staircase walks in `octGridGraph`.
* `SimpleGraph.octFrameWalk`: `octGridGraph` walks routing the non-swapped frame wires
  `i ≠ k, k + 1` around a central cavity.

## Main results

* `SimpleGraph.BrickWall.exists_walk_boxCycle_avoid_side`: connectivity of a box cycle with
  one side removed.
* `SimpleGraph.octFrameWalk_disjoint`: pairwise disjointness of distinct frame walks.
* `SimpleGraph.octFrameWalk_disjoint_cavity`: frame walks avoid the central cavity.
* `SimpleGraph.BrickWall.hasWireSwap_of_frame_and_pair`: assembly theorem producing
  `W.HasWireSwap` from the frame wires and a clean pair of walks for wires `k` and `k + 1`.
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.SimpleGraph

universe u

section WireSwapCore

variable {V : Type u} {G : SimpleGraph V}

/-- The adjacent transposition swapping `k` and `k + 1` in `Fin m`. -/
def swapFin (m k : ℕ) (hk : k + 1 < m) : Fin m ≃ Fin m :=
  Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩

@[simp]
lemma swapFin_apply_k (m k : ℕ) (hk : k + 1 < m) :
    swapFin m k hk ⟨k, by omega⟩ = ⟨k + 1, hk⟩ :=
  Equiv.swap_apply_left _ _

@[simp]
lemma swapFin_apply_k1 (m k : ℕ) (hk : k + 1 < m) :
    swapFin m k hk ⟨k + 1, hk⟩ = ⟨k, by omega⟩ :=
  Equiv.swap_apply_right _ _

lemma swapFin_apply_other (m k : ℕ) (hk : k + 1 < m) {i : Fin m}
    (h1 : i.1 ≠ k) (h2 : i.1 ≠ k + 1) :
    swapFin m k hk i = i :=
  Equiv.swap_apply_of_ne_of_ne (fun h ↦ h1 (congrArg Fin.val h))
    (fun h ↦ h2 (congrArg Fin.val h))

/-- A clean adjacent wire swap of wires `k` and `k + 1` among `m` wires on `W`, avoiding `Used`
and staying strictly before the future tails `(W.ray j).1 s` (`s > W.hi X_out j`). -/
def BrickWall.HasWireSwap (W : BrickWall G) (Used : Set V) (m k : ℕ) (hk : k + 1 < m) : Prop :=
  ∃ (X_out : ℕ) (_ : m ≤ X_out)
    (P : ∀ i : Fin m,
      G.Walk ((W.ray i.1).1 0)
        ((W.ray (swapFin m k hk i).1).1 (W.hi X_out (swapFin m k hk i).1))),
    Pairwise (fun i j ↦ (P i).support.Disjoint (P j).support) ∧
    (∀ i, ∀ z ∈ (P i).support, z ∉ Used) ∧
    (∀ i, ∀ z ∈ (P i).support, ∀ j : Fin m, ∀ s,
      W.hi X_out j.1 < s → z ≠ (W.ray j.1).1 s)

lemma BrickWall.ray_mem_octVerts_of_lo_le (W : BrickWall G) {y s : ℕ} (hs : W.lo y y ≤ s) :
    (W.ray y).1 s ∈ W.octVerts :=
  Or.inl (Set.mem_iUnion.mpr ⟨y, s, hs, rfl⟩)

/-- Any vertex outside `W.octVerts` avoids all future ray tails past column `X_out`. -/
lemma BrickWall.not_ray_gt_hi_of_not_octVerts (W : BrickWall G) {X_out j s : ℕ}
    (hj : j ≤ X_out) (hs : W.hi X_out j < s) {z : V} (hz : z ∉ W.octVerts) :
    z ≠ (W.ray j).1 s := by
  intro heq
  apply hz
  rw [heq]
  have h1 := W.lo_le_lo le_rfl hj
  have h2 := W.lo_le_hi X_out j
  exact W.ray_mem_octVerts_of_lo_le (by omega)

/-- Any vertex in an octant walk tube with `x ≤ X_out` avoids ray tails past `X_out`. -/
lemma BrickWall.not_ray_gt_hi_of_mem_octWalkTube (W : BrickWall G) {X_out : ℕ}
    {p q : ℕ × ℕ} (hp : p.2 ≤ p.1) (w : octGridGraph.Walk p q)
    (hle : ∀ a ∈ w.support, a.1 ≤ X_out) {z : V} (hz : z ∈ W.octWalkTube w)
    {j s : ℕ} (hj : j ≤ X_out) (hs : W.hi X_out j < s) :
    z ≠ (W.ray j).1 s := by
  intro heq; subst heq
  rcases hz with hN | hE
  · simp only [Set.mem_iUnion] at hN
    obtain ⟨a, ha, t, ⟨_, ht2⟩, heq⟩ := hN
    by_cases hy : a.2 = j
    · subst hy
      have := (W.ray a.2).injective heq
      have h1 := W.hi_le_hi (octGridGraph_mem_support_le w hp a ha) (hle a ha)
      omega
    · exact Set.disjoint_left.mp (W.ray_disjoint hy) ⟨t, rfl⟩ ⟨s, heq.symm⟩
  · simp only [Set.mem_iUnion] at hE
    obtain ⟨e, he, hze⟩ := hE
    obtain ⟨hs1, hs2⟩ := walk_darts_mem_support w e he
    have hx1 := hle e.fst hs1
    have hx2 := hle e.snd hs2
    have hle1 := octGridGraph_mem_support_le w hp e.fst hs1
    have hle2 := octGridGraph_mem_support_le w hp e.snd hs2
    rcases W.edgeOpen_mem_cases hze with
      ⟨heq1, _, t, ⟨_, ht2⟩, heq⟩ | ⟨heq1, _, t, ⟨_, ht2⟩, heq⟩ |
      ⟨hl, _, _, hv⟩ | ⟨hl, _, _, hv⟩
    · by_cases hy : e.fst.2 = j
      · rw [hy] at heq hle1 ht2
        have := (W.ray j).injective heq
        have h1 := W.lo_le_lo (show j ≤ e.fst.1 + 1 by omega) (by omega : e.fst.1 + 1 ≤ X_out)
        have h2 := W.lo_le_hi X_out j
        omega
      · exact Set.disjoint_left.mp (W.ray_disjoint hy) ⟨t, rfl⟩ ⟨s, heq.symm⟩
    · by_cases hy : e.snd.2 = j
      · rw [hy] at heq hle2 ht2
        have := (W.ray j).injective heq
        have h1 := W.lo_le_lo (show j ≤ e.snd.1 + 1 by omega) (by omega : e.snd.1 + 1 ≤ X_out)
        have h2 := W.lo_le_hi X_out j
        omega
      · exact Set.disjoint_left.mp (W.ray_disjoint hy) ⟨t, rfl⟩ ⟨s, heq.symm⟩
    · exact W.vert_int_disjoint_ray _ _ hl _ hv.1 hv.2.1 hv.2.2 j ⟨s, rfl⟩
    · exact W.vert_int_disjoint_ray _ _ hl _ hv.1 hv.2.1 hv.2.2 j ⟨s, rfl⟩

lemma BrickWall.not_ray_gt_hi_of_mem_boxCycle (W : BrickWall G) {B : BoxSpec} {X_out : ℕ}
    (hX : B.xR ≤ X_out) {z : V} (hz : z ∈ BrickWall.boxCycle W B)
    {j s : ℕ} (hs : W.hi X_out j < s) : z ≠ (W.ray j).1 s := by
  intro heq; subst heq
  have hB1 : B.yB ≤ B.xR := by have := B.hwidth; have := B.hheight; have := B.hoct; omega
  have hB2 : B.yT ≤ B.xR := by have := B.hwidth; have := B.hoct; omega
  have hB3 : B.yT ≤ B.xL := by have := B.hoct; omega
  have hB4 : B.xL ≤ X_out := by have := B.hwidth; omega
  rcases hz with ((hB | hR) | hT) | hL
  · obtain ⟨t, ⟨_, ht2⟩, heq⟩ := hB
    by_cases hy : B.yB = j
    · subst hy
      have := (W.ray B.yB).injective heq
      have h1 := (W.uUp_mem_window B.xR B.yB).2
      have h2 := W.hi_le_hi hB1 hX
      omega
    · exact Set.disjoint_left.mp (W.ray_disjoint hy) ⟨t, rfl⟩ ⟨s, heq.symm⟩
  · rcases hR with (heq | hN) | hV
    · by_cases hy : B.yB = j
      · subst hy
        have := (W.ray B.yB).injective heq.symm
        have h1 := (W.uUp_mem_window B.xR B.yB).2
        have h2 := W.hi_le_hi hB1 hX
        omega
      · exact Set.disjoint_left.mp (W.ray_disjoint hy) ⟨W.uUp B.xR B.yB, rfl⟩ ⟨s, heq⟩
    · simp only [Set.mem_iUnion] at hN
      obtain ⟨y, ⟨_, hy2⟩, t, ⟨_, ht2⟩, heq⟩ := hN
      by_cases hy : y = j
      · subst hy
        have := (W.ray y).injective heq
        have h1 := W.hi_le_hi (by omega : y ≤ B.xR) hX
        omega
      · exact Set.disjoint_left.mp (W.ray_disjoint hy) ⟨t, rfl⟩ ⟨s, heq.symm⟩
    · simp only [Set.mem_iUnion] at hV
      obtain ⟨_, _, hv⟩ := hV
      exact W.vert_int_disjoint_ray _ _ _ _ hv.1 hv.2.1 hv.2.2 j ⟨s, rfl⟩
  · obtain ⟨t, ⟨_, ht2⟩, heq⟩ := hT
    by_cases hy : B.yT = j
    · subst hy
      have := (W.ray B.yT).injective heq
      have h1 := (W.uDown_mem_window B.xR B.yT).2
      have h2 := W.hi_le_hi hB2 hX
      omega
    · exact Set.disjoint_left.mp (W.ray_disjoint hy) ⟨t, rfl⟩ ⟨s, heq.symm⟩
  · rcases hL with (heq | hN) | hV
    · by_cases hy : B.yT = j
      · subst hy
        have := (W.ray B.yT).injective heq.symm
        have h1 := (W.uDown_mem_window B.xL B.yT).2
        have h2 := W.hi_le_hi hB3 hB4
        omega
      · exact Set.disjoint_left.mp (W.ray_disjoint hy)
          ⟨W.uDown B.xL B.yT, rfl⟩ ⟨s, heq⟩
    · simp only [Set.mem_iUnion] at hN
      obtain ⟨y, ⟨_, hy2⟩, t, ⟨_, ht2⟩, heq⟩ := hN
      by_cases hy : y = j
      · subst hy
        have := (W.ray y).injective heq
        have h1 := W.hi_le_hi (by omega : y ≤ B.xL) hB4
        omega
      · exact Set.disjoint_left.mp (W.ray_disjoint hy) ⟨t, rfl⟩ ⟨s, heq.symm⟩
    · simp only [Set.mem_iUnion] at hV
      obtain ⟨_, _, hv⟩ := hV
      exact W.vert_int_disjoint_ray _ _ _ _ hv.1 hv.2.1 hv.2.2 j ⟨s, rfl⟩

lemma BrickWall.not_ray_gt_hi_of_mem_boxInt (W : BrickWall G) {B : BoxSpec} {X_out : ℕ}
    (hX : B.xR ≤ X_out) {z : V} (hz : z ∈ BrickWall.boxInt W B)
    {j s : ℕ} (hs : W.hi X_out j < s) : z ≠ (W.ray j).1 s := by
  intro heq; subst heq
  rcases hz with hH | hV
  · simp only [Set.mem_iUnion] at hH
    obtain ⟨y, ⟨_, hy2⟩, t, ⟨_, ht2⟩, heq⟩ := hH
    by_cases hy : y = j
    · subst hy
      have := (W.ray y).injective heq
      have h1 := W.lo_le_hi B.xR y
      have h2 := W.hi_le_hi (show y ≤ B.xR by have := B.hwidth; have := B.hoct; omega) hX
      omega
    · exact Set.disjoint_left.mp (W.ray_disjoint hy) ⟨t, rfl⟩ ⟨s, heq.symm⟩
  · simp only [Set.mem_iUnion] at hV
    obtain ⟨_, _, _, hv⟩ := hV
    exact W.vert_int_disjoint_ray _ _ _ _ hv.1 hv.2.1 hv.2.2 j ⟨s, rfl⟩

lemma BrickWall.not_ray_gt_hi_of_mem_nearNode (W : BrickWall G) {x' y' X_out : ℕ}
    (hX : x' + 1 ≤ X_out) {z : V} (hz : z ∈ W.nearNode x' y')
    {j s : ℕ} (hs : W.hi X_out j < s) : z ≠ (W.ray j).1 s := by
  intro heq; subst heq
  rcases hz with ((hN | hH) | hV1) | hV2
  · simp only [Set.mem_iUnion] at hN
    obtain ⟨c, ⟨hc0, hc1, _⟩, t, ⟨_, ht2⟩, heq⟩ := hN
    by_cases hy : y' = j
    · subst hy
      have := (W.ray y').injective heq
      have h1 := W.hi_le_hi hc0 (by omega : c ≤ X_out)
      omega
    · exact Set.disjoint_left.mp (W.ray_disjoint hy) ⟨t, rfl⟩ ⟨s, heq.symm⟩
  · simp only [Set.mem_iUnion] at hH
    obtain ⟨c, ⟨hc0, hc1, _⟩, t, ⟨_, ht2⟩, heq⟩ := hH
    by_cases hy : y' = j
    · subst hy
      have := (W.ray y').injective heq
      have h1 := W.lo_le_lo (show y' ≤ c + 1 by omega) (by omega : c + 1 ≤ X_out)
      have h2 := W.lo_le_hi X_out y'
      omega
    · exact Set.disjoint_left.mp (W.ray_disjoint hy) ⟨t, rfl⟩ ⟨s, heq.symm⟩
  · simp only [Set.mem_iUnion] at hV1
    obtain ⟨_, hv⟩ := hV1
    exact W.vert_int_disjoint_ray _ _ _ _ hv.1 hv.2.1 hv.2.2 j ⟨s, rfl⟩
  · simp only [Set.mem_iUnion] at hV2
    obtain ⟨_, hv⟩ := hV2
    exact W.vert_int_disjoint_ray _ _ _ _ hv.1 hv.2.1 hv.2.2 j ⟨s, rfl⟩

/-- Walk from `(W.ray y).1 0` to `(W.ray y).1 (W.lo y y)` along `W.ray y` (prefix before
`W.octVerts`). -/
def BrickWall.rayPrefixWalk (W : BrickWall G) (y : ℕ) :
    G.Walk ((W.ray y).1 0) ((W.ray y).1 (W.lo y y)) :=
  (W.ray y).walkOfLe (Nat.zero_le (W.lo y y))

lemma BrickWall.support_rayPrefixWalk_subset (W : BrickWall G) (y : ℕ) :
    ∀ z ∈ (W.rayPrefixWalk y).support, ∃ t ≤ W.lo y y, (W.ray y).1 t = z := by
  intro z hz
  obtain ⟨t, _, ht2, rfl⟩ := (W.ray y).support_walkOfLe_subset (Nat.zero_le (W.lo y y)) z hz
  exact ⟨t, ht2, rfl⟩

/-- `rayPrefixWalk y` is disjoint from every `octWalkTube w` that stays away from `(y, y)` (or
more simply, has all vertices `a ∈ w.support` satisfying `a.2 ≠ y`). -/
lemma BrickWall.disjoint_rayPrefixWalk_octWalkTube (W : BrickWall G) {y : ℕ}
    {p q : ℕ × ℕ} (w : octGridGraph.Walk p q)
    (hne : ∀ a ∈ w.support, a.2 ≠ y) :
    Disjoint {z | z ∈ (W.rayPrefixWalk y).support} (W.octWalkTube w) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  obtain ⟨t, _, rfl⟩ := W.support_rayPrefixWalk_subset y z hz1
  rcases hz2 with hN | hE
  · simp only [Set.mem_iUnion] at hN
    obtain ⟨a, ha, t', _, heq⟩ := hN
    exact Set.disjoint_left.mp (W.ray_disjoint (hne a ha)) ⟨t', heq⟩ ⟨t, rfl⟩
  · simp only [Set.mem_iUnion] at hE
    obtain ⟨e, he, hze⟩ := hE
    obtain ⟨hs1, hs2⟩ := walk_darts_mem_support w e he
    rcases W.edgeOpen_mem_cases hze with
      ⟨_, _, t', _, heq⟩ | ⟨_, _, t', _, heq⟩ | ⟨hl, _, _, hv⟩ | ⟨hl, _, _, hv⟩
    · exact Set.disjoint_left.mp (W.ray_disjoint (hne e.fst hs1)) ⟨t', heq⟩ ⟨t, rfl⟩
    · exact Set.disjoint_left.mp (W.ray_disjoint (hne e.snd hs2)) ⟨t', heq⟩ ⟨t, rfl⟩
    · exact W.vert_int_disjoint_ray _ _ hl _ hv.1 hv.2.1 hv.2.2 y ⟨t, rfl⟩
    · exact W.vert_int_disjoint_ray _ _ hl _ hv.1 hv.2.1 hv.2.2 y ⟨t, rfl⟩

/-- `rayPrefixWalk y` only hits `W.octVerts` at its final vertex `(W.ray y).1 (W.lo y y)`, so it
is disjoint from any `octWalkTube w` not visiting `(y, y)`. -/
lemma BrickWall.disjoint_rayPrefixWalk_octWalkTube_of_not_mem (W : BrickWall G) {y : ℕ}
    {p q : ℕ × ℕ} (hp : p.2 ≤ p.1) (w : octGridGraph.Walk p q)
    (hnot : (y, y) ∉ w.support) :
    Disjoint {z | z ∈ (W.rayPrefixWalk y).support} (W.octWalkTube w) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  obtain ⟨t, ht, rfl⟩ := W.support_rayPrefixWalk_subset y z hz1
  rcases hz2 with hN | hE
  · simp only [Set.mem_iUnion] at hN
    obtain ⟨a, ha, t', ⟨ht'1, _⟩, heq⟩ := hN
    by_cases hy : a.2 = y
    · subst hy
      have := (W.ray a.2).injective heq; subst this
      have hle := octGridGraph_mem_support_le w hp a ha
      by_cases hax : a.1 = a.2
      · exact hnot ((show a = (a.2, a.2) from Prod.ext hax rfl) ▸ ha)
      · have hlt := W.hi_lt_lo le_rfl (show a.2 < a.1 by omega)
        have hlo := W.lo_le_hi a.2 a.2
        omega
    · exact Set.disjoint_left.mp (W.ray_disjoint hy) ⟨t', heq⟩ ⟨t, rfl⟩
  · simp only [Set.mem_iUnion] at hE
    obtain ⟨e, he, hze⟩ := hE
    obtain ⟨hs1, hs2⟩ := walk_darts_mem_support w e he
    have hle1 := octGridGraph_mem_support_le w hp e.fst hs1
    have hle2 := octGridGraph_mem_support_le w hp e.snd hs2
    rcases W.edgeOpen_mem_cases hze with
      ⟨_, _, t', ⟨ht'1, _⟩, heq⟩ | ⟨_, _, t', ⟨ht'1, _⟩, heq⟩ |
      ⟨hl, _, _, hv⟩ | ⟨hl, _, _, hv⟩
    · by_cases hy : e.fst.2 = y
      · rw [hy] at heq hle1 ht'1
        have := (W.ray y).injective heq; subst this
        have h1 := W.lo_le_lo le_rfl hle1
        have h2 := W.lo_le_hi e.fst.1 y
        omega
      · exact Set.disjoint_left.mp (W.ray_disjoint hy) ⟨t', heq⟩ ⟨t, rfl⟩
    · by_cases hy : e.snd.2 = y
      · rw [hy] at heq hle2 ht'1
        have := (W.ray y).injective heq; subst this
        have h1 := W.lo_le_lo le_rfl hle2
        have h2 := W.lo_le_hi e.snd.1 y
        omega
      · exact Set.disjoint_left.mp (W.ray_disjoint hy) ⟨t', heq⟩ ⟨t, rfl⟩
    · exact W.vert_int_disjoint_ray _ _ hl _ hv.1 hv.2.1 hv.2.2 y ⟨t, rfl⟩
    · exact W.vert_int_disjoint_ray _ _ hl _ hv.1 hv.2.1 hv.2.2 y ⟨t, rfl⟩

lemma BrickWall.disjoint_rayPrefixWalk_boxCycle (W : BrickWall G) (B : BoxSpec) {y : ℕ}
    (hy : y < B.yB) :
    Disjoint {z | z ∈ (W.rayPrefixWalk y).support} (BrickWall.boxCycle W B) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  obtain ⟨t, _, rfl⟩ := W.support_rayPrefixWalk_subset y z hz1
  rcases hz2 with ((hB | hR) | hT) | hL
  · obtain ⟨t', _, heq⟩ := hB
    exact Set.disjoint_left.mp (W.ray_disjoint (by omega : B.yB ≠ y)) ⟨t', heq⟩ ⟨t, rfl⟩
  · rcases hR with (heq | hN) | hV
    · exact Set.disjoint_left.mp (W.ray_disjoint (by omega : B.yB ≠ y))
        ⟨_, heq.symm⟩ ⟨t, rfl⟩
    · simp only [Set.mem_iUnion] at hN
      obtain ⟨y', ⟨hy'1, _⟩, t', _, heq⟩ := hN
      exact Set.disjoint_left.mp (W.ray_disjoint (by omega : y' ≠ y)) ⟨t', heq⟩ ⟨t, rfl⟩
    · simp only [Set.mem_iUnion] at hV
      obtain ⟨_, _, hv⟩ := hV
      exact W.vert_int_disjoint_ray _ _ _ _ hv.1 hv.2.1 hv.2.2 y ⟨t, rfl⟩
  · obtain ⟨t', _, heq⟩ := hT
    exact Set.disjoint_left.mp (W.ray_disjoint (by have := B.hheight; omega : B.yT ≠ y))
      ⟨t', heq⟩ ⟨t, rfl⟩
  · rcases hL with (heq | hN) | hV
    · exact Set.disjoint_left.mp (W.ray_disjoint (by have := B.hheight; omega : B.yT ≠ y))
        ⟨_, heq.symm⟩ ⟨t, rfl⟩
    · simp only [Set.mem_iUnion] at hN
      obtain ⟨y', ⟨hy'1, _⟩, t', _, heq⟩ := hN
      exact Set.disjoint_left.mp (W.ray_disjoint (by omega : y' ≠ y)) ⟨t', heq⟩ ⟨t, rfl⟩
    · simp only [Set.mem_iUnion] at hV
      obtain ⟨_, _, hv⟩ := hV
      exact W.vert_int_disjoint_ray _ _ _ _ hv.1 hv.2.1 hv.2.2 y ⟨t, rfl⟩

lemma BrickWall.disjoint_rayPrefixWalk_boxInt (W : BrickWall G) (B : BoxSpec) {y : ℕ}
    (hy : y < B.yB) :
    Disjoint {z | z ∈ (W.rayPrefixWalk y).support} (BrickWall.boxInt W B) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  obtain ⟨t, _, rfl⟩ := W.support_rayPrefixWalk_subset y z hz1
  rcases hz2 with hH | hV
  · simp only [Set.mem_iUnion] at hH
    obtain ⟨y', ⟨hy'1, _⟩, t', _, heq⟩ := hH
    exact Set.disjoint_left.mp (W.ray_disjoint (by omega : y' ≠ y)) ⟨t', heq⟩ ⟨t, rfl⟩
  · simp only [Set.mem_iUnion] at hV
    obtain ⟨_, _, _, hv⟩ := hV
    exact W.vert_int_disjoint_ray _ _ _ _ hv.1 hv.2.1 hv.2.2 y ⟨t, rfl⟩

lemma BrickWall.disjoint_rayPrefixWalk_nearNode (W : BrickWall G) {x' y' y : ℕ}
    (hy : y ≠ y') : Disjoint {z | z ∈ (W.rayPrefixWalk y).support} (W.nearNode x' y') := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  obtain ⟨t, _, rfl⟩ := W.support_rayPrefixWalk_subset y z hz1
  rcases hz2 with ((hN | hH) | hV1) | hV2
  · simp only [Set.mem_iUnion] at hN
    obtain ⟨_, _, t', _, heq⟩ := hN
    exact Set.disjoint_left.mp (W.ray_disjoint hy.symm) ⟨t', heq⟩ ⟨t, rfl⟩
  · simp only [Set.mem_iUnion] at hH
    obtain ⟨_, _, t', _, heq⟩ := hH
    exact Set.disjoint_left.mp (W.ray_disjoint hy.symm) ⟨t', heq⟩ ⟨t, rfl⟩
  · simp only [Set.mem_iUnion] at hV1
    obtain ⟨_, hv⟩ := hV1
    exact W.vert_int_disjoint_ray _ _ _ _ hv.1 hv.2.1 hv.2.2 y ⟨t, rfl⟩
  · simp only [Set.mem_iUnion] at hV2
    obtain ⟨_, hv⟩ := hV2
    exact W.vert_int_disjoint_ray _ _ _ _ hv.1 hv.2.1 hv.2.2 y ⟨t, rfl⟩

lemma BrickWall.disjoint_rayPrefixWalk_rayPrefixWalk (W : BrickWall G) {y₁ y₂ : ℕ}
    (hne : y₁ ≠ y₂) :
    Disjoint {z | z ∈ (W.rayPrefixWalk y₁).support}
      {z | z ∈ (W.rayPrefixWalk y₂).support} := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  obtain ⟨t₁, _, rfl⟩ := W.support_rayPrefixWalk_subset y₁ z hz1
  obtain ⟨t₂, _, heq⟩ := W.support_rayPrefixWalk_subset y₂ _ hz2
  exact Set.disjoint_left.mp (W.ray_disjoint hne) ⟨t₁, rfl⟩ ⟨t₂, heq⟩

lemma BrickWall.rayPrefixWalk_subset_allVerts (W : BrickWall G) (y : ℕ) :
    {z | z ∈ (W.rayPrefixWalk y).support} ⊆ W.allVerts := by
  intro z hz
  obtain ⟨t, _, rfl⟩ := W.support_rayPrefixWalk_subset y z hz
  exact Or.inl (Set.mem_iUnion.mpr ⟨y, t, rfl⟩)

lemma BrickWall.not_ray_gt_hi_of_mem_rayPrefixWalk (W : BrickWall G) {y X_out j s : ℕ}
    (hy : y ≤ X_out) (hs : W.hi X_out j < s) {z : V} (hz : z ∈ (W.rayPrefixWalk y).support) :
    z ≠ (W.ray j).1 s := by
  intro heq; subst heq
  obtain ⟨t, ht, heq⟩ := W.support_rayPrefixWalk_subset y _ hz
  by_cases h : y = j
  · subst h
    have := (W.ray y).injective heq
    have h1 := W.lo_le_lo le_rfl hy
    have h2 := W.lo_le_hi X_out y
    omega
  · exact Set.disjoint_left.mp (W.ray_disjoint h) ⟨t, heq⟩ ⟨s, rfl⟩

end WireSwapCore

section OctantStaircaseAndBoxConnectors

variable {V : Type u} {G : SimpleGraph V}

/-- Diagonal staircase walk in `octGridGraph` climbing from `(y₁ + d, y₁)` to
`(y₁ + n + d, y₁ + n)` along `x - y ∈ {d, d + 1}`. -/
def octDiagWalk (d y₁ : ℕ) :
    ∀ n : ℕ, octGridGraph.Walk (y₁ + d, y₁) (y₁ + n + d, y₁ + n)
  | 0 => Walk.nil
  | n + 1 =>
    let prev := octDiagWalk d y₁ n
    let stepR : octGridGraph.Adj (y₁ + n + d, y₁ + n) (y₁ + n + d + 1, y₁ + n) :=
      octGridGraph_adj_horiz (y₁ + n) (y₁ + n + d) (by omega)
    let stepU :
        octGridGraph.Adj (y₁ + n + d + 1, y₁ + n) (y₁ + (n + 1) + d, y₁ + (n + 1)) := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        octGridGraph_adj_vert (y₁ + n + d + 1) (y₁ + n) (by omega)
    (prev.concat stepR).concat stepU

lemma mem_support_octDiagWalk (d y₁ n : ℕ) (p : ℕ × ℕ) :
    p ∈ (octDiagWalk d y₁ n).support →
      y₁ ≤ p.2 ∧ p.2 ≤ y₁ + n ∧
        (p.1 = p.2 + d ∨ (p.2 < y₁ + n ∧ p.1 = p.2 + d + 1)) := by
  induction n with
  | zero =>
    intro hp
    change p ∈ [(y₁ + d, y₁)] at hp
    rw [List.mem_singleton] at hp; subst hp
    exact ⟨le_rfl, le_rfl, Or.inl rfl⟩
  | succ n ih =>
    intro hp
    simp only [octDiagWalk, Walk.support_concat, List.mem_append, List.mem_singleton] at hp
    rcases hp with (h1 | rfl) | rfl
    · obtain ⟨ha, hb, hc⟩ := ih h1
      refine ⟨ha, by omega, ?_⟩
      rcases hc with h | ⟨_, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨by omega, h⟩
    · exact ⟨by omega, by omega, Or.inr ⟨by omega, by omega⟩⟩
    · exact ⟨by omega, le_rfl, Or.inl (by omega)⟩

/-- Diagonal staircase from `(y₁ + d, y₁)` to `(y₂ + d, y₂)` for any `y₁ ≤ y₂`. -/
def octDiag (d y₁ y₂ : ℕ) (h : y₁ ≤ y₂) :
    octGridGraph.Walk (y₁ + d, y₁) (y₂ + d, y₂) :=
  (octDiagWalk d y₁ (y₂ - y₁)).copy rfl
    (Prod.ext (by omega) (by omega))

lemma mem_support_octDiag {d y₁ y₂ : ℕ} (h : y₁ ≤ y₂) (p : ℕ × ℕ)
    (hp : p ∈ (octDiag d y₁ y₂ h).support) :
    y₁ ≤ p.2 ∧ p.2 ≤ y₂ ∧ (p.1 = p.2 + d ∨ (p.2 < y₂ ∧ p.1 = p.2 + d + 1)) := by
  rw [octDiag, Walk.support_copy] at hp
  obtain ⟨h1, h2, h3⟩ := mem_support_octDiagWalk d y₁ (y₂ - y₁) p hp
  refine ⟨h1, by omega, ?_⟩
  rcases h3 with hc | ⟨hlt, hc⟩
  · exact Or.inl hc
  · exact Or.inr ⟨by omega, hc⟩

/-- Walk between any two vertices of `BrickWall.boxCycle W B \ BrickWall.boxSide W B s_avoid`
staying inside `BrickWall.boxCycle W B \ BrickWall.boxSide W B s_avoid`. -/
theorem BrickWall.exists_walk_boxCycle_avoid_side (W : BrickWall G) (B : BoxSpec)
    (s_avoid : Fin 4) {u v : V}
    (hu : u ∈ BrickWall.boxCycle W B ∧ u ∉ BrickWall.boxSide W B s_avoid)
    (hv : v ∈ BrickWall.boxCycle W B ∧ v ∉ BrickWall.boxSide W B s_avoid) :
    ∃ p : G.Walk u v,
      ∀ z ∈ p.support, z ∈ BrickWall.boxCycle W B ∧ z ∉ BrickWall.boxSide W B s_avoid := by
  let S : Set V := BrickWall.boxCycle W B \ BrickWall.boxSide W B s_avoid
  have hS_side : ∀ s : Fin 4, s ≠ s_avoid → BrickWall.boxSide W B s ⊆ S := fun s hs z hz ↦
    ⟨BrickWall.boxSide_subset_boxCycle W B s hz, fun ha ↦
      Set.disjoint_left.mp (BrickWall.boxSide_pairwise_disjoint W B hs) hz ha⟩
  have hreach_side : ∀ (s : Fin 4) (hs : s ≠ s_avoid) {a b : V}
      (ha : a ∈ BrickWall.boxSide W B s) (hb : b ∈ BrickWall.boxSide W B s),
      (G.induce S).Reachable ⟨a, hS_side s hs ha⟩ ⟨b, hS_side s hs hb⟩ := by
    intro s hs a b ha hb
    obtain ⟨p⟩ := BrickWall.boxSide_connected W B s ⟨a, ha⟩ ⟨b, hb⟩
    let ι : G.induce (BrickWall.boxSide W B s) →g G.induce S :=
      { toFun := fun x ↦ ⟨x.1, hS_side s hs x.2⟩, map_rel' := id }
    exact ⟨p.map ι⟩
  have hlink : ∀ (s : Fin 4) (hs : s ≠ s_avoid) (hs' : finRotate 4 s ≠ s_avoid)
      {a b : V} (ha : a ∈ BrickWall.boxSide W B s)
      (hb : b ∈ BrickWall.boxSide W B (finRotate 4 s)),
      (G.induce S).Reachable ⟨a, hS_side s hs ha⟩ ⟨b, hS_side _ hs' hb⟩ := by
    intro s hs hs' a b ha hb
    obtain ⟨x, hx, y, hy, hxy⟩ := BrickWall.boxSide_adj_next W B s
    exact ((hreach_side s hs ha hx).trans (Adj.reachable
      (show (G.induce S).Adj ⟨x, hS_side s hs hx⟩ ⟨y, hS_side _ hs' hy⟩ from hxy))).trans
      (hreach_side _ hs' hy hb)
  let s₁ := finRotate 4 s_avoid
  let s₂ := finRotate 4 s₁
  let s₃ := finRotate 4 s₂
  have hs1 : s₁ ≠ s_avoid := by fin_cases s_avoid <;> decide
  have hs2 : s₂ ≠ s_avoid := by fin_cases s_avoid <;> decide
  have hs3 : s₃ ≠ s_avoid := by fin_cases s_avoid <;> decide
  obtain ⟨b₁, hb₁, _, _, _⟩ := BrickWall.boxSide_adj_next W B s₁
  obtain ⟨b₂, hb₂, _, _, _⟩ := BrickWall.boxSide_adj_next W B s₂
  have hto_base : ∀ (w : S), (G.induce S).Reachable ⟨b₁, hS_side s₁ hs1 hb₁⟩ w := by
    intro w
    have hside_w : ∃ s : Fin 4, w.1 ∈ BrickWall.boxSide W B s := by
      rcases w.2.1 with ((h | h) | h) | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
    obtain ⟨s, hs⟩ := hside_w
    have hs_ne : s ≠ s_avoid := fun h ↦ w.2.2 (h ▸ hs)
    have hcases : s = s₁ ∨ s = s₂ ∨ s = s₃ := by
      fin_cases s_avoid <;> fin_cases s <;> simp [s₁, s₂, s₃] at hs_ne ⊢
    rcases hcases with rfl | rfl | rfl
    · exact hreach_side s₁ hs1 hb₁ hs
    · exact hlink s₁ hs1 hs2 hb₁ hs
    · exact (hlink s₁ hs1 hs2 hb₁ hb₂).trans (hlink s₂ hs2 hs3 hb₂ hs)
  obtain ⟨q⟩ := (hto_base ⟨u, hu⟩).symm.trans (hto_base ⟨v, hv⟩)
  refine ⟨q.map (⟨Subtype.val, id⟩ : G.induce S →g G), fun z hz ↦ ?_⟩
  rw [Walk.support_map, List.mem_map] at hz
  obtain ⟨y, _, rfl⟩ := hz
  exact y.2

/-- Single-step entry into `BrickWall.boxInt W B` from `(x, B.yB)` (`B.xL < x < B.xR`),
staying in `W.node x B.yB ∪ BrickWall.boxInt W B`. -/
lemma BrickWall.exists_walk_enter_boxInt_bot (W : BrickWall G) (B : BoxSpec)
    (hBh : B.yB + 2 ≤ B.yT) {x : ℕ} (hx1 : B.xL < x) (hx2 : x < B.xR) {u : V}
    (hu : u ∈ W.node x B.yB) :
    ∃ v ∈ BrickWall.boxInt W B, ∃ p : G.Walk u v,
      ∀ z ∈ p.support, z ∈ W.node x B.yB ∨ z ∈ BrickWall.boxInt W B := by
  have hlt : B.yB + 1 ≤ x := by have := B.hoct; omega
  have hadj : octGridGraph.Adj (x, B.yB) (x, B.yB + 1) := octGridGraph_adj_vert x B.yB hlt
  let v : V := (W.ray (B.yB + 1)).1 (W.lo x (B.yB + 1))
  have hv_node : v ∈ W.node x (B.yB + 1) :=
    ⟨W.lo x (B.yB + 1), ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩
  have hv_int : v ∈ BrickWall.boxInt W B :=
    BrickWall.node_subset_boxInt W B hx1 hx2 (by omega) (by omega) hv_node
  obtain ⟨p, hp⟩ := W.exists_walk_of_octAdj hadj hu hv_node
  refine ⟨v, hv_int, p, fun z hz ↦ ?_⟩
  rcases hp z hz with ha | he | hb
  · exact Or.inl ha
  · right
    rcases W.edgeOpen_mem_cases he with
      ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, _, hV⟩ | ⟨_, _, h, _⟩
    · simp at h
    · simp at h
    · exact Or.inr (Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨B.yB, Set.mem_iUnion.mpr
        ⟨⟨hx1, hx2, le_rfl, by omega⟩, hV⟩⟩⟩)
    · dsimp at h; omega
  · exact Or.inr (BrickWall.node_subset_boxInt W B hx1 hx2 (by omega) (by omega) hb)

/-- Single-step entry into `BrickWall.boxInt W B` from `(x, B.yT)` (`B.xL < x < B.xR`),
staying in `W.node x B.yT ∪ BrickWall.boxInt W B`. -/
lemma BrickWall.exists_walk_enter_boxInt_top (W : BrickWall G) (B : BoxSpec)
    (hBh : B.yB + 2 ≤ B.yT) {x : ℕ} (hx1 : B.xL < x) (hx2 : x < B.xR) {u : V}
    (hu : u ∈ W.node x B.yT) :
    ∃ v ∈ BrickWall.boxInt W B, ∃ p : G.Walk u v,
      ∀ z ∈ p.support, z ∈ W.node x B.yT ∨ z ∈ BrickWall.boxInt W B := by
  have hlt : B.yT - 1 + 1 ≤ x := by have := B.hoct; omega
  have hadj : octGridGraph.Adj (x, B.yT) (x, B.yT - 1) := by
    have h1 := (octGridGraph_adj_vert x (B.yT - 1) hlt).symm
    rwa [show B.yT - 1 + 1 = B.yT by omega] at h1
  let v : V := (W.ray (B.yT - 1)).1 (W.lo x (B.yT - 1))
  have hv_node : v ∈ W.node x (B.yT - 1) :=
    ⟨W.lo x (B.yT - 1), ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩
  have hv_int : v ∈ BrickWall.boxInt W B :=
    BrickWall.node_subset_boxInt W B hx1 hx2 (by omega) (by omega) hv_node
  obtain ⟨p, hp⟩ := W.exists_walk_of_octAdj hadj hu hv_node
  refine ⟨v, hv_int, p, fun z hz ↦ ?_⟩
  rcases hp z hz with ha | he | hb
  · exact Or.inl ha
  · right
    rcases W.edgeOpen_mem_cases he with
      ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, hV⟩
    · simp at h
    · simp at h
    · dsimp at h; omega
    · exact Or.inr (Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨B.yT - 1, Set.mem_iUnion.mpr
        ⟨⟨hx1, hx2, by omega, by omega⟩, hV⟩⟩⟩)
  · exact Or.inr (BrickWall.node_subset_boxInt W B hx1 hx2 (by omega) (by omega) hb)

/-- Connect any two vertices in `BrickWall.boxInt W B` by a walk staying inside
`BrickWall.boxInt W B`. -/
lemma BrickWall.exists_walk_in_boxInt (W : BrickWall G) (B : BoxSpec)
    (hBw : B.xL + 2 ≤ B.xR) (hBh : B.yB + 2 ≤ B.yT) {u v : V}
    (hu : u ∈ BrickWall.boxInt W B) (hv : v ∈ BrickWall.boxInt W B) :
    ∃ p : G.Walk u v, ∀ z ∈ p.support, z ∈ BrickWall.boxInt W B := by
  obtain ⟨q⟩ := BrickWall.boxInt_connected W B hBw hBh ⟨u, hu⟩ ⟨v, hv⟩
  refine ⟨q.map (⟨Subtype.val, id⟩ : G.induce (BrickWall.boxInt W B) →g G), fun z hz ↦ ?_⟩
  rw [Walk.support_map, List.mem_map] at hz
  obtain ⟨y, _, rfl⟩ := hz
  exact y.2

/-- Connect any two vertices in `BrickWall.boxSide W B s` by a walk staying inside
`BrickWall.boxSide W B s`. -/
lemma BrickWall.exists_walk_in_boxSide (W : BrickWall G) (B : BoxSpec) (s : Fin 4) {u v : V}
    (hu : u ∈ BrickWall.boxSide W B s) (hv : v ∈ BrickWall.boxSide W B s) :
    ∃ p : G.Walk u v, ∀ z ∈ p.support, z ∈ BrickWall.boxSide W B s := by
  obtain ⟨q⟩ := BrickWall.boxSide_connected W B s ⟨u, hu⟩ ⟨v, hv⟩
  refine ⟨q.map (⟨Subtype.val, id⟩ : G.induce (BrickWall.boxSide W B s) →g G), fun z hz ↦ ?_⟩
  rw [Walk.support_map, List.mem_map] at hz
  obtain ⟨y, _, rfl⟩ := hz
  exact y.2

lemma BrickWall.node_subset_boxSideB (W : BrickWall G) (B : BoxSpec) {x : ℕ}
    (hx1 : B.xL < x) (hx2 : x < B.xR) : W.node x B.yB ⊆ BrickWall.boxSide W B 0 := by
  rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
  have h1 := W.hi_lt_lo (show B.yB ≤ B.xL by have := B.hheight; have := B.hoct; omega) hx1
  have h2 := W.hi_lt_lo (show B.yB ≤ x by have := B.hheight; have := B.hoct; omega) hx2
  have huL := (W.uUp_mem_window B.xL B.yB).2
  have huR := (W.uUp_mem_window B.xR B.yB).1
  exact ⟨t, ⟨by omega, by omega⟩, rfl⟩

lemma BrickWall.node_subset_boxSideT (W : BrickWall G) (B : BoxSpec) {x : ℕ}
    (hx1 : B.xL < x) (hx2 : x < B.xR) : W.node x B.yT ⊆ BrickWall.boxSide W B 2 := by
  rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
  have h1 := W.hi_lt_lo (show B.yT ≤ B.xL by have := B.hoct; omega) hx1
  have h2 := W.hi_lt_lo (show B.yT ≤ x by have := B.hoct; omega) hx2
  have hdL := (W.uDown_mem_window B.xL B.yT).2
  have hdR := (W.uDown_mem_window B.xR B.yT).1
  exact ⟨t, ⟨by omega, by omega⟩, rfl⟩

lemma BrickWall.node_subset_boxSideL (W : BrickWall G) (B : BoxSpec) {y : ℕ}
    (hy1 : B.yB < y) (hy2 : y < B.yT) : W.node B.xL y ⊆ BrickWall.boxSide W B 3 :=
  fun _ hz ↦ Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨y, ⟨hy1, hy2⟩, hz⟩))

lemma BrickWall.node_subset_boxSideR (W : BrickWall G) (B : BoxSpec) {y : ℕ}
    (hy1 : B.yB < y) (hy2 : y < B.yT) : W.node B.xR y ⊆ BrickWall.boxSide W B 1 :=
  fun _ hz ↦ Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨y, ⟨hy1, hy2⟩, hz⟩))

/-- Any octant walk strictly outside `[B.xL, B.xR] × [B.yB, B.yT]` has its lifted tube inside
`BrickWall.boxExt W B`. -/
lemma BrickWall.octWalkTube_subset_boxExt_of_outside (W : BrickWall G) (B : BoxSpec)
    {p q : ℕ × ℕ} (hp : p.2 ≤ p.1) (w : octGridGraph.Walk p q)
    (hout : ∀ a ∈ w.support, a.1 < B.xL ∨ B.xR < a.1 ∨ a.2 < B.yB ∨ B.yT < a.2) :
    W.octWalkTube w ⊆ BrickWall.boxExt W B :=
  W.octWalkTube_subset_boxExt B hp w hout

end OctantStaircaseAndBoxConnectors

section FrameWireRouting

variable {V : Type u} {G : SimpleGraph V}

/-- Standard `octGridGraph` walk for a non-swapped frame wire `i` (`i ≠ k`, `i ≠ k + 1`):
- If `i < k`: straight along row `i` from `(i, i)` to `(X_out, i)`.
- If `i ≥ k + 2`: goes right on row `i` to `i + diagOff + 2 * (m - 1 - i)`, climbs diagonally to
  row `Y_high + 2 + (i - (k + 2))`, goes right to `X_far + 4 + (i - (k + 2))`, drops down to
  row `i`, and exits right to `(X_out, i)`. -/
def octFrameWalk (m k diagOff Y_high X_far X_out : ℕ) (hk : k + 1 < m)
    (hY : m ≤ Y_high) (hXfar : Y_high + 2 + m + diagOff + 2 * m ≤ X_far)
    (hXout : X_far + 4 + m ≤ X_out) (i : Fin m) :
    octGridGraph.Walk (i.1, i.1) (X_out, i.1) :=
  if hlt : i.1 < k then
    octHoriz i.1 i.1 X_out le_rfl (by omega)
  else
    let d := diagOff + 2 * (m - 1 - i.1)
    let yT := Y_high + 2 + (i.1 - (k + 2))
    let xC := X_far + 4 + (i.1 - (k + 2))
    let w1 := octHoriz i.1 i.1 (i.1 + d) le_rfl (by omega)
    let w2 := octDiag d i.1 yT (by omega)
    let w3 := octHoriz yT (yT + d) xC (by omega) (by omega)
    let w4 := octVert xC yT i.1 (by omega) (by omega)
    let w5 := octHoriz i.1 xC X_out (by omega) (by omega)
    (((w1.append w2).append w3).append w4).append w5

/-- Support characterization for `octFrameWalk` on lower wires `i < k`. -/
lemma mem_support_octFrameWalk_lt {m k diagOff Y_high X_far X_out : ℕ}
    {hk : k + 1 < m} {hY : m ≤ Y_high}
    {hXfar : Y_high + 2 + m + diagOff + 2 * m ≤ X_far}
    {hXout : X_far + 4 + m ≤ X_out} {i : Fin m} (hlt : i.1 < k) (p : ℕ × ℕ) :
    p ∈ (octFrameWalk m k diagOff Y_high X_far X_out hk hY hXfar hXout i).support ↔
      p.2 = i.1 ∧ i.1 ≤ p.1 ∧ p.1 ≤ X_out := by
  unfold octFrameWalk
  simp only [hlt, ↓reduceDIte, mem_support_octHoriz]
  have := i.2; omega

/-- Support region for `octFrameWalk` on upper wires `k + 2 ≤ i < m`. -/
lemma mem_support_octFrameWalk_gt {m k diagOff Y_high X_far X_out : ℕ}
    {hk : k + 1 < m} {hY : m ≤ Y_high}
    {hXfar : Y_high + 2 + m + diagOff + 2 * m ≤ X_far}
    {hXout : X_far + 4 + m ≤ X_out} {i : Fin m} (hgt : k + 2 ≤ i.1) (p : ℕ × ℕ)
    (hp : p ∈ (octFrameWalk m k diagOff Y_high X_far X_out hk hY hXfar hXout i).support) :
    let d := diagOff + 2 * (m - 1 - i.1)
    let yT := Y_high + 2 + (i.1 - (k + 2))
    let xC := X_far + 4 + (i.1 - (k + 2))
    (p.2 = i.1 ∧ i.1 ≤ p.1 ∧ p.1 ≤ i.1 + d) ∨
    (i.1 ≤ p.2 ∧ p.2 ≤ yT ∧ (p.1 = p.2 + d ∨ (p.2 < yT ∧ p.1 = p.2 + d + 1))) ∨
    (p.2 = yT ∧ yT + d ≤ p.1 ∧ p.1 ≤ xC) ∨
    (p.1 = xC ∧ i.1 ≤ p.2 ∧ p.2 ≤ yT) ∨
    (p.2 = i.1 ∧ xC ≤ p.1 ∧ p.1 ≤ X_out) := by
  unfold octFrameWalk at hp
  have hnotlt : ¬ (i.1 < k) := by omega
  simp only [hnotlt, ↓reduceDIte] at hp
  rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff,
    Walk.mem_support_append_iff, Walk.mem_support_append_iff] at hp
  have hi := i.2
  rcases hp with (((h1 | h2) | h3) | h4) | h5
  · rw [mem_support_octHoriz] at h1
    exact Or.inl ⟨h1.1, by omega, by omega⟩
  · exact Or.inr (Or.inl (mem_support_octDiag _ p h2))
  · rw [mem_support_octHoriz] at h3
    exact Or.inr (Or.inr (Or.inl ⟨h3.1, by omega, by omega⟩))
  · rw [mem_support_octVert] at h4
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4.1, by omega, by omega⟩)))
  · rw [mem_support_octHoriz] at h5
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h5.1, by omega, by omega⟩)))

/-- All vertices of `octFrameWalk` satisfy `p.1 ≤ X_out`. -/
lemma octFrameWalk_le_X_out {m k diagOff Y_high X_far X_out : ℕ}
    {hk : k + 1 < m} {hY : m ≤ Y_high}
    {hXfar : Y_high + 2 + m + diagOff + 2 * m ≤ X_far}
    {hXout : X_far + 4 + m ≤ X_out} {i : Fin m} (hi : i.1 < k ∨ k + 2 ≤ i.1) (p : ℕ × ℕ)
    (hp : p ∈ (octFrameWalk m k diagOff Y_high X_far X_out hk hY hXfar hXout i).support) :
    p.1 ≤ X_out := by
  have hi2 := i.2
  rcases hi with hlt | hgt
  · exact ((mem_support_octFrameWalk_lt hlt p).mp hp).2.2
  · rcases mem_support_octFrameWalk_gt hgt p hp with h | h | h | h | h <;> omega

/-- All vertices of `octFrameWalk` satisfy `p.2 ≤ m - 1 ∨ diagOff ≤ p.1 - p.2`. -/
lemma octFrameWalk_avoid_diagStrip {m k diagOff Y_high X_far X_out : ℕ}
    {hk : k + 1 < m} {hY : m ≤ Y_high}
    {hXfar : Y_high + 2 + m + diagOff + 2 * m ≤ X_far}
    {hXout : X_far + 4 + m ≤ X_out} {i : Fin m} (hi : i.1 < k ∨ k + 2 ≤ i.1) (p : ℕ × ℕ)
    (hp : p ∈ (octFrameWalk m k diagOff Y_high X_far X_out hk hY hXfar hXout i).support) :
    p.2 ≤ m - 1 ∨ diagOff ≤ p.1 - p.2 := by
  have hi2 := i.2
  rcases hi with hlt | hgt
  · have := (mem_support_octFrameWalk_lt hlt p).mp hp; omega
  · rcases mem_support_octFrameWalk_gt hgt p hp with h | h | h | h | h <;> omega

/-- Frame wires `i ≠ j` (both outside `{k, k + 1}`) have disjoint `octGridGraph` supports. -/
theorem octFrameWalk_disjoint {m k diagOff Y_high X_far X_out : ℕ}
    {hk : k + 1 < m} {hY : m ≤ Y_high}
    {hXfar : Y_high + 2 + m + diagOff + 2 * m ≤ X_far}
    {hXout : X_far + 4 + m ≤ X_out} {i j : Fin m} (hij : i ≠ j)
    (hi : i.1 < k ∨ k + 2 ≤ i.1) (hj : j.1 < k ∨ k + 2 ≤ j.1) :
    List.Disjoint
      (octFrameWalk m k diagOff Y_high X_far X_out hk hY hXfar hXout i).support
      (octFrameWalk m k diagOff Y_high X_far X_out hk hY hXfar hXout j).support := by
  have haux : ∀ (a b : Fin m), a.1 < b.1 →
      (a.1 < k ∨ k + 2 ≤ a.1) → (b.1 < k ∨ k + 2 ≤ b.1) →
      ∀ p, p ∈ (octFrameWalk m k diagOff Y_high X_far X_out hk hY hXfar hXout a).support →
        p ∈ (octFrameWalk m k diagOff Y_high X_far X_out hk hY hXfar hXout b).support →
        False := by
    intro a b hab ha hb p hpa hpb
    have ha2 := a.2; have hb2 := b.2
    rcases ha with halt | hagt
    · have h1 := (mem_support_octFrameWalk_lt halt p).mp hpa
      rcases hb with hblt | hbgt
      · have h2 := (mem_support_octFrameWalk_lt hblt p).mp hpb; omega
      · rcases mem_support_octFrameWalk_gt hbgt p hpb with h | h | h | h | h <;> omega
    · have hbgt : k + 2 ≤ b.1 := by omega
      rcases mem_support_octFrameWalk_gt hagt p hpa with h1 | h1 | h1 | h1 | h1 <;>
        rcases mem_support_octFrameWalk_gt hbgt p hpb with h2 | h2 | h2 | h2 | h2 <;> omega
  intro p hpi hpj
  rcases lt_or_gt_of_ne (fun h ↦ hij (Fin.ext h)) with hlt | hgt
  · exact haux i j hlt hi hj p hpi hpj
  · exact haux j i hgt hj hi p hpj hpi

/-- Any point `p` in the middle cavity (`k ≤ p.2`, and either `p.2 ≤ k + 1` or
`diagOff + 2 * m ≤ p.1 - p.2 ∧ p.2 ≤ Y_high ∧ p.1 ≤ X_far + 2`) avoids all frame wires. -/
theorem octFrameWalk_disjoint_cavity {m k diagOff Y_high X_far X_out : ℕ}
    {hk : k + 1 < m} {hY : m ≤ Y_high}
    {hXfar : Y_high + 2 + m + diagOff + 2 * m ≤ X_far}
    {hXout : X_far + 4 + m ≤ X_out} {i : Fin m} (hi : i.1 < k ∨ k + 2 ≤ i.1)
    {p : ℕ × ℕ}
    (hp : p ∈ (octFrameWalk m k diagOff Y_high X_far X_out hk hY hXfar hXout i).support)
    (hcav : k ≤ p.2 ∧ (p.2 ≤ k + 1 ∨
      (diagOff + 2 * m ≤ p.1 - p.2 ∧ p.2 ≤ Y_high ∧ p.1 ≤ X_far + 2))) : False := by
  have hi2 := i.2
  rcases hi with hlt | hgt
  · have h1 := (mem_support_octFrameWalk_lt hlt p).mp hp; omega
  · rcases mem_support_octFrameWalk_gt hgt p hp with h | h | h | h | h <;> omega

/-- Any box `B` sitting inside the cavity (`m + 2 ≤ B.yB`, `B.yT + 2 ≤ Y_high`,
`B.xR + 2 ≤ X_far`, `diagOff + 2 * m + 2 ≤ B.xL - B.yT`) avoids all frame wire tubes. -/
lemma BrickWall.disjoint_octFrameWalk_box (W : BrickWall G)
    {m k diagOff Y_high X_far X_out : ℕ} {hk : k + 1 < m} {hY : m ≤ Y_high}
    {hXfar : Y_high + 2 + m + diagOff + 2 * m ≤ X_far}
    {hXout : X_far + 4 + m ≤ X_out} {B : BoxSpec}
    (hB_yB : m + 2 ≤ B.yB) (hB_yT : B.yT + 2 ≤ Y_high)
    (hB_xR : B.xR + 2 ≤ X_far) (hB_diag : diagOff + 2 * m + 2 ≤ B.xL - B.yT)
    {i : Fin m} (hi : i.1 < k ∨ k + 2 ≤ i.1) :
    W.octWalkTube (octFrameWalk m k diagOff Y_high X_far X_out hk hY hXfar hXout i) ⊆
      BrickWall.boxExt W B := by
  refine W.octWalkTube_subset_boxExt_of_outside B le_rfl _ fun a ha ↦ ?_
  by_contra h; push Not at h
  have hcav : k ≤ a.2 ∧ (a.2 ≤ k + 1 ∨
      (diagOff + 2 * m ≤ a.1 - a.2 ∧ a.2 ≤ Y_high ∧ a.1 ≤ X_far + 2)) :=
    ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
  exact octFrameWalk_disjoint_cavity hi ha hcav

/-- Assembly helper: given lifted walks `P_k` and `P_k1` for wires `k` and `k + 1` that are
disjoint from each other, from `Used`, from the lifted frame wires (for `i ≠ k, k + 1`), and from
all future ray tails past `X_out`, produce `W.HasWireSwap Used m k hk`. -/
theorem BrickWall.hasWireSwap_of_frame_and_pair (W : BrickWall G)
    {Used : Set V} (hUsed : Disjoint Used W.allVerts)
    {m k diagOff Y_high X_far X_out : ℕ} (hk : k + 1 < m)
    (hY : m ≤ Y_high) (hXfar : Y_high + 2 + m + diagOff + 2 * m ≤ X_far)
    (hXout : X_far + 4 + m ≤ X_out)
    (P_k : G.Walk ((W.ray k).1 0) ((W.ray (k + 1)).1 (W.hi X_out (k + 1))))
    (P_k1 : G.Walk ((W.ray (k + 1)).1 0) ((W.ray k).1 (W.hi X_out k)))
    (hdisj_pair : List.Disjoint P_k.support P_k1.support)
    (hUsed_k : ∀ z ∈ P_k.support, z ∉ Used)
    (hUsed_k1 : ∀ z ∈ P_k1.support, z ∉ Used)
    (htail_k : ∀ z ∈ P_k.support, ∀ j : Fin m, ∀ s,
      W.hi X_out j.1 < s → z ≠ (W.ray j.1).1 s)
    (htail_k1 : ∀ z ∈ P_k1.support, ∀ j : Fin m, ∀ s,
      W.hi X_out j.1 < s → z ≠ (W.ray j.1).1 s)
    (hframe_k : ∀ i : Fin m, (i.1 < k ∨ k + 2 ≤ i.1) →
      Disjoint {z | z ∈ P_k.support}
        ({z | z ∈ (W.rayPrefixWalk i.1).support} ∪
          W.octWalkTube (octFrameWalk m k diagOff Y_high X_far X_out hk hY hXfar hXout i)))
    (hframe_k1 : ∀ i : Fin m, (i.1 < k ∨ k + 2 ≤ i.1) →
      Disjoint {z | z ∈ P_k1.support}
        ({z | z ∈ (W.rayPrefixWalk i.1).support} ∪
          W.octWalkTube (octFrameWalk m k diagOff Y_high X_far X_out hk hY hXfar hXout i))) :
    W.HasWireSwap Used m k hk := by
  classical
  let fw := octFrameWalk m k diagOff Y_high X_far X_out hk hY hXfar hXout
  have hlift_frame : ∀ i : Fin m,
      ∃ Q : G.Walk ((W.ray i.1).1 0) ((W.ray i.1).1 (W.hi X_out i.1)),
        ∀ z ∈ Q.support,
          z ∈ (W.rayPrefixWalk i.1).support ∨ z ∈ W.octWalkTube (fw i) := by
    intro i
    obtain ⟨Q2, hQ2⟩ := W.exists_liftOctWalk (fw i)
      ⟨W.lo i.1 i.1, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩
      ⟨W.hi X_out i.1, ⟨W.lo_le_hi _ _, le_rfl⟩, rfl⟩
    refine ⟨(W.rayPrefixWalk i.1).append Q2, fun z hz ↦ ?_⟩
    rw [Walk.mem_support_append_iff] at hz
    rcases hz with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (hQ2 z h2)
  choose Q_frame hQ_frame using hlift_frame
  let P : ∀ i : Fin m,
      G.Walk ((W.ray i.1).1 0)
        ((W.ray (swapFin m k hk i).1).1 (W.hi X_out (swapFin m k hk i).1)) := fun i ↦
    if h1 : i.1 = k then
      P_k.copy (by rw [h1]) (by
        have hi : i = ⟨k, by omega⟩ := Fin.ext h1
        rw [hi, swapFin_apply_k])
    else if h2 : i.1 = k + 1 then
      P_k1.copy (by rw [h2]) (by
        have hi : i = ⟨k + 1, hk⟩ := Fin.ext h2
        rw [hi, swapFin_apply_k1])
    else
      (Q_frame i).copy rfl (by rw [swapFin_apply_other m k hk h1 h2])
  have hP_sup : ∀ (i : Fin m) z, z ∈ (P i).support →
      (i.1 = k ∧ z ∈ P_k.support) ∨
      (i.1 = k + 1 ∧ z ∈ P_k1.support) ∨
      ((i.1 < k ∨ k + 2 ≤ i.1) ∧
        (z ∈ (W.rayPrefixWalk i.1).support ∨ z ∈ W.octWalkTube (fw i))) := by
    intro i z hz
    dsimp only [P] at hz
    split_ifs at hz with h1 h2
    · rw [Walk.support_copy] at hz; exact Or.inl ⟨h1, hz⟩
    · rw [Walk.support_copy] at hz; exact Or.inr (Or.inl ⟨h2, hz⟩)
    · rw [Walk.support_copy] at hz; exact Or.inr (Or.inr ⟨by omega, hQ_frame i z hz⟩)
  refine ⟨X_out, by omega, P, ?_, ?_, ?_⟩
  · intro i j hij z hzi hzj
    rcases hP_sup i z hzi with ⟨hi, hzk⟩ | ⟨hi, hzk1⟩ | ⟨hi, hzf⟩ <;>
      rcases hP_sup j z hzj with ⟨hj, hzk'⟩ | ⟨hj, hzk1'⟩ | ⟨hj, hzf'⟩
    · exact hij (Fin.ext (by omega))
    · exact hdisj_pair hzk hzk1'
    · exact Set.disjoint_left.mp (hframe_k j hj) hzk hzf'
    · exact hdisj_pair hzk' hzk1
    · exact hij (Fin.ext (by omega))
    · exact Set.disjoint_left.mp (hframe_k1 j hj) hzk1 hzf'
    · exact Set.disjoint_left.mp (hframe_k i hi) hzk' hzf
    · exact Set.disjoint_left.mp (hframe_k1 i hi) hzk1' hzf
    · rcases hzf with h1 | h1 <;> rcases hzf' with h2 | h2
      · exact Set.disjoint_left.mp (W.disjoint_rayPrefixWalk_rayPrefixWalk
          (fun h ↦ hij (Fin.ext h))) h1 h2
      · have hnot : (i.1, i.1) ∉ (fw j).support := fun hm ↦
          octFrameWalk_disjoint hij hi hj (Walk.start_mem_support _) hm
        exact Set.disjoint_left.mp
          (W.disjoint_rayPrefixWalk_octWalkTube_of_not_mem le_rfl (fw j) hnot) h1 h2
      · have hnot : (j.1, j.1) ∉ (fw i).support := fun hm ↦
          octFrameWalk_disjoint hij hi hj hm (Walk.start_mem_support _)
        exact Set.disjoint_left.mp
          (W.disjoint_rayPrefixWalk_octWalkTube_of_not_mem le_rfl (fw i) hnot) h2 h1
      · exact Set.disjoint_left.mp
          (W.octWalkTube_disjoint le_rfl le_rfl (octFrameWalk_disjoint hij hi hj)) h1 h2
  · intro i z hz
    rcases hP_sup i z hz with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h | h⟩
    · exact hUsed_k z h
    · exact hUsed_k1 z h
    · exact fun hu ↦ Set.disjoint_left.mp hUsed hu (W.rayPrefixWalk_subset_allVerts i.1 h)
    · exact fun hu ↦ Set.disjoint_left.mp hUsed hu
        (W.octVerts_subset_allVerts (W.octWalkTube_subset_octVerts le_rfl (fw i) h))
  · intro i z hz j s hs
    rcases hP_sup i z hz with ⟨_, h⟩ | ⟨_, h⟩ | ⟨hi, h | h⟩
    · exact htail_k z h j s hs
    · exact htail_k1 z h j s hs
    · exact W.not_ray_gt_hi_of_mem_rayPrefixWalk (by have := i.2; omega) hs h
    · exact W.not_ray_gt_hi_of_mem_octWalkTube le_rfl (fw i)
        (octFrameWalk_le_X_out hi) h (by have := j.2; omega) hs

/-- Helper: any octant walk `w` inside the cavity has lifted tube disjoint from every frame wire
`i ≠ k, k + 1`. -/
lemma BrickWall.disjoint_cavity_octWalk_frame (W : BrickWall G)
    {m k diagOff Y_high X_far X_out : ℕ} {hk : k + 1 < m}
    {hY : m ≤ Y_high} {hXfar : Y_high + 2 + m + diagOff + 2 * m ≤ X_far}
    {hXout : X_far + 4 + m ≤ X_out}
    {p q : ℕ × ℕ} (hp : p.2 ≤ p.1) (w : octGridGraph.Walk p q)
    (hcav : ∀ a ∈ w.support, k ≤ a.2 ∧ (a.2 ≤ k + 1 ∨
      (diagOff + 2 * m ≤ a.1 - a.2 ∧ a.2 ≤ Y_high ∧ a.1 ≤ X_far + 2)))
    {i : Fin m} (hi : i.1 < k ∨ k + 2 ≤ i.1) :
    Disjoint (W.octWalkTube w)
      ({z | z ∈ (W.rayPrefixWalk i.1).support} ∪
        W.octWalkTube (octFrameWalk m k diagOff Y_high X_far X_out hk hY hXfar hXout i)) := by
  let fw := octFrameWalk m k diagOff Y_high X_far X_out hk hY hXfar hXout i
  have hdisj_oct : List.Disjoint w.support fw.support :=
    fun a ha1 ha2 ↦ octFrameWalk_disjoint_cavity hi ha2 (hcav a ha1)
  have hnot_ii : (i.1, i.1) ∉ w.support := fun hm ↦
    octFrameWalk_disjoint_cavity hi (Walk.start_mem_support fw) (hcav (i.1, i.1) hm)
  exact Set.disjoint_union_right.mpr
    ⟨(W.disjoint_rayPrefixWalk_octWalkTube_of_not_mem hp w hnot_ii).symm,
      W.octWalkTube_disjoint hp le_rfl hdisj_oct⟩

lemma BrickWall.disjoint_rayPrefix_frame (W : BrickWall G)
    {m k diagOff Y_high X_far X_out : ℕ} {hk : k + 1 < m}
    {hY : m ≤ Y_high} {hXfar : Y_high + 2 + m + diagOff + 2 * m ≤ X_far}
    {hXout : X_far + 4 + m ≤ X_out}
    {y₀ : ℕ} (hy₀ : y₀ = k ∨ y₀ = k + 1)
    {i : Fin m} (hi : i.1 < k ∨ k + 2 ≤ i.1) :
    Disjoint {z | z ∈ (W.rayPrefixWalk y₀).support}
      ({z | z ∈ (W.rayPrefixWalk i.1).support} ∪
        W.octWalkTube (octFrameWalk m k diagOff Y_high X_far X_out hk hY hXfar hXout i)) := by
  have hne : y₀ ≠ i.1 := by omega
  have hnot : (y₀, y₀) ∉
      (octFrameWalk m k diagOff Y_high X_far X_out hk hY hXfar hXout i).support := fun hm ↦
    octFrameWalk_disjoint_cavity hi hm ⟨by omega, Or.inl (by omega)⟩
  exact Set.disjoint_union_right.mpr
    ⟨W.disjoint_rayPrefixWalk_rayPrefixWalk hne,
      W.disjoint_rayPrefixWalk_octWalkTube_of_not_mem le_rfl _ hnot⟩

end FrameWireRouting

end SimpleGraph
