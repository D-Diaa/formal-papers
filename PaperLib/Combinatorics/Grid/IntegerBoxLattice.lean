module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Integer Box Lattice: Manhattan Distance, Grid Connectivity, Balls, and Periodic Colorings

This module develops elementary discrete geometry and graph-theoretic tools on the
$d$-dimensional integer lattice $\mathbb{Z}^d$ (`Fin d → ℤ`) and its centered boxes
$\Lambda = [-L, L]^d$ under standard Lean axioms.

## Main declarations

- `Combinatorics.Grid.gridDist`: the Manhattan ($\ell^1$) distance on $\mathbb{Z}^d$, with
  metric axioms, translation invariance, and coordinate-wise domination.
- `Combinatorics.Grid.nnGridGraph`, `Combinatorics.Grid.IsGridConnected`: the nearest-neighbor
  grid graph on $\mathbb{Z}^d$ and connectedness of finite subsets, including closure under
  non-disjoint union (`Combinatorics.Grid.IsGridConnected.union_of_not_disjoint`).
- `Combinatorics.Grid.boxLattice`: the centered integer box $[-L, L]^d$ with exact cardinality
  $(2L + 1)^d$ and grid connectedness.
- `Combinatorics.Grid.gridBall`, `Combinatorics.Grid.maxBallVolume`: Manhattan balls inside an
  ambient finite set $\Lambda \subseteq \mathbb{Z}^d$, the universal volume bound
  $(2R + 1)^d$, and grid connectedness of balls inside `boxLattice d L`.
- `Combinatorics.Grid.gridDiam`, `Combinatorics.Grid.gridSetDist`: Manhattan diameter and
  set-to-set distance on finite subsets of $\mathbb{Z}^d$.
- `Combinatorics.Grid.overlapGraph`,
  `Combinatorics.Grid.gridDiam_biUnion_le_of_overlapGraph_connected`,
  `Combinatorics.Grid.biUnion_subset_gridBall_of_overlapGraph_connected`: diameter and ball
  containment for unions of finite subsets with a connected overlap graph.
- `Combinatorics.Grid.periodicColoring`,
  `Combinatorics.Grid.le_gridDist_of_periodicColoring_eq`: periodic $L^d$-coloring of
  $\mathbb{Z}^d$ separating distinct vertices of the same color by Manhattan distance at least
  $L$.
-/

public section

namespace Combinatorics.Grid

/-! ### 1. Manhattan ($\ell^1$) distance on $\mathbb{Z}^d$ -/

/-- The Manhattan ($\ell^1$) distance $\sum_{i=0}^{d-1} |x_i - y_i|$ between two points
$x, y \in \mathbb{Z}^d$. -/
def gridDist {d : ℕ} (x y : Fin d → ℤ) : ℕ :=
  ∑ i : Fin d, (x i - y i).natAbs

/-- Definitional unfolding of `Combinatorics.Grid.gridDist`. -/
theorem gridDist_def {d : ℕ} (x y : Fin d → ℤ) :
    gridDist x y = ∑ i : Fin d, (x i - y i).natAbs := by
  rfl

/-- The Manhattan distance from a lattice point to itself is zero. -/
@[simp, grind =]
theorem gridDist_self {d : ℕ} (x : Fin d → ℤ) : gridDist x x = 0 := by
  simp [gridDist_def]

/-- Symmetry of the Manhattan distance on $\mathbb{Z}^d$. -/
theorem gridDist_comm {d : ℕ} (x y : Fin d → ℤ) : gridDist x y = gridDist y x := by
  rw [gridDist_def, gridDist_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Int.natAbs_neg, neg_sub]

/-- The Manhattan distance vanishes if and only if the two lattice points coincide. -/
@[simp, grind =]
theorem gridDist_eq_zero_iff {d : ℕ} {x y : Fin d → ℤ} : gridDist x y = 0 ↔ x = y := by
  rw [gridDist_def, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    funext i
    have hi := h i (Finset.mem_univ i)
    omega
  · intro h i _
    simp [h]

/-- Triangle inequality for the Manhattan distance on $\mathbb{Z}^d$. -/
theorem gridDist_triangle {d : ℕ} (x y z : Fin d → ℤ) :
    gridDist x z ≤ gridDist x y + gridDist y z := by
  rw [gridDist_def, gridDist_def, gridDist_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsub : x i - z i = (x i - y i) + (y i - z i) := by omega
  rw [hsub]
  exact Int.natAbs_add_le (x i - y i) (y i - z i)

/-- Right translation invariance of the Manhattan distance on $\mathbb{Z}^d$. -/
@[simp, grind =]
theorem gridDist_add_right {d : ℕ} (x y z : Fin d → ℤ) :
    gridDist (x + z) (y + z) = gridDist x y := by
  rw [gridDist_def, gridDist_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Pi.add_apply]

/-- Left translation invariance of the Manhattan distance on $\mathbb{Z}^d$. -/
@[simp, grind =]
theorem gridDist_add_left {d : ℕ} (z x y : Fin d → ℤ) :
    gridDist (z + x) (z + y) = gridDist x y := by
  rw [add_comm z x, add_comm z y, gridDist_add_right]

/-- Each coordinate difference is bounded above by the Manhattan distance. -/
theorem coord_natAbs_sub_le_gridDist {d : ℕ} (x y : Fin d → ℤ) (i : Fin d) :
    (x i - y i).natAbs ≤ gridDist x y := by
  rw [gridDist_def]
  exact Finset.single_le_sum (f := fun j : Fin d ↦ (x j - y j).natAbs)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- Updating a single coordinate of `x` changes the Manhattan distance from `x` by the
absolute change in that coordinate. -/
@[simp]
theorem gridDist_update_self {d : ℕ} (x : Fin d → ℤ) (i : Fin d) (a : ℤ) :
    gridDist x (Function.update x i a) = (x i - a).natAbs := by
  rw [gridDist_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Function.update_of_ne hji]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

private theorem gridDist_update_eq {d : ℕ} (z x : Fin d → ℤ) (i : Fin d) (a : ℤ) :
    gridDist (Function.update z i a) x + (z i - x i).natAbs =
      gridDist z x + (a - x i).natAbs := by
  classical
  rw [gridDist_def, gridDist_def,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hrest :
      ∑ j ∈ Finset.univ.erase i, (Function.update z i a j - x j).natAbs =
        ∑ j ∈ Finset.univ.erase i, (z j - x j).natAbs := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest, Function.update_self]
  omega

/-! ### 2. Nearest-neighbor grid graph and connected subsets -/

/-- The nearest-neighbor grid graph on $\mathbb{Z}^d$, in which two lattice points are adjacent
if and only if their Manhattan distance equals $1$. -/
def nnGridGraph (d : ℕ) : SimpleGraph (Fin d → ℤ) where
  Adj x y := gridDist x y = 1
  symm := ⟨fun _ _ h ↦ by rwa [gridDist_comm]⟩
  loopless := ⟨fun x h ↦ by simp at h⟩

/-- Definitional unfolding of the adjacency relation of `Combinatorics.Grid.nnGridGraph`. -/
theorem nnGridGraph_def (d : ℕ) :
    (nnGridGraph d).Adj = fun x y ↦ gridDist x y = 1 := by
  rfl

/-- Two lattice points are adjacent in `Combinatorics.Grid.nnGridGraph d` if and only if their
Manhattan distance is $1$. -/
@[simp, grind =]
theorem nnGridGraph_adj {d : ℕ} {x y : Fin d → ℤ} :
    (nnGridGraph d).Adj x y ↔ gridDist x y = 1 := by
  rfl

/-- A finite subset $X \subseteq \mathbb{Z}^d$ is grid-connected if it is nonempty and its
induced subgraph in `Combinatorics.Grid.nnGridGraph d` is connected. -/
def IsGridConnected {d : ℕ} (X : Finset (Fin d → ℤ)) : Prop :=
  X.Nonempty ∧ ((nnGridGraph d).induce (X : Set (Fin d → ℤ))).Connected

/-- Definitional unfolding of `Combinatorics.Grid.IsGridConnected`. -/
theorem isGridConnected_def {d : ℕ} (X : Finset (Fin d → ℤ)) :
    IsGridConnected X =
      (X.Nonempty ∧ ((nnGridGraph d).induce (X : Set (Fin d → ℤ))).Connected) := by
  rfl

/-- Characterization of `Combinatorics.Grid.IsGridConnected`. -/
@[simp, grind =]
theorem isGridConnected_iff {d : ℕ} {X : Finset (Fin d → ℤ)} :
    IsGridConnected X ↔
      X.Nonempty ∧ ((nnGridGraph d).induce (X : Set (Fin d → ℤ))).Connected := by
  rfl

/-- A grid-connected subset is nonempty. -/
theorem IsGridConnected.nonempty {d : ℕ} {X : Finset (Fin d → ℤ)} (hX : IsGridConnected X) :
    X.Nonempty :=
  hX.1

/-- The induced subgraph of a grid-connected subset is connected. -/
theorem IsGridConnected.connected {d : ℕ} {X : Finset (Fin d → ℤ)} (hX : IsGridConnected X) :
    ((nnGridGraph d).induce (X : Set (Fin d → ℤ))).Connected :=
  hX.2

/-- Every singleton subset of $\mathbb{Z}^d$ is grid-connected. -/
theorem isGridConnected_singleton {d : ℕ} (x : Fin d → ℤ) :
    IsGridConnected ({x} : Finset (Fin d → ℤ)) := by
  refine ⟨Finset.singleton_nonempty x, ?_⟩
  have : Nonempty (({x} : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) := ⟨⟨x, by simp⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  have huv : u = v := by
    ext
    have hu : u.1 = x := by simpa using u.2
    have hv : v.1 = x := by simpa using v.2
    rw [hu, hv]
  subst huv
  exact SimpleGraph.Reachable.refl u

private def induceSubsetHom {d : ℕ} {X Y : Finset (Fin d → ℤ)} (hXY : X ⊆ Y) :
    ((nnGridGraph d).induce (X : Set (Fin d → ℤ))) →g
      ((nnGridGraph d).induce (Y : Set (Fin d → ℤ))) where
  toFun u := ⟨u.1, hXY u.2⟩
  map_rel' h := h

/-- The union of two non-disjoint grid-connected finite subsets of $\mathbb{Z}^d$ is
grid-connected. -/
theorem IsGridConnected.union_of_not_disjoint {d : ℕ} {X Y : Finset (Fin d → ℤ)}
    (hX : IsGridConnected X) (hY : IsGridConnected Y) (hXY : ¬ Disjoint X Y) :
    IsGridConnected (X ∪ Y) := by
  classical
  have hne : (X ∪ Y).Nonempty := hX.nonempty.mono Finset.subset_union_left
  obtain ⟨z, hzX, hzY⟩ := Finset.not_disjoint_iff.mp hXY
  let zU : ((X ∪ Y : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) :=
    ⟨z, Finset.mem_coe.mpr (Finset.mem_union_left Y hzX)⟩
  have : Nonempty ((X ∪ Y : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) := ⟨zU⟩
  have hreach_z :
      ∀ u : ((X ∪ Y : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)),
        ((nnGridGraph d).induce ((X ∪ Y : Finset (Fin d → ℤ)) : Set (Fin d → ℤ))).Reachable
          zU u := by
    intro u
    rcases Finset.mem_union.mp (Finset.mem_coe.mp u.2) with huX | huY
    · have hzu : ((nnGridGraph d).induce (X : Set (Fin d → ℤ))).Reachable
          ⟨z, hzX⟩ ⟨u.1, huX⟩ :=
        hX.connected.preconnected ⟨z, hzX⟩ ⟨u.1, huX⟩
      exact hzu.map (induceSubsetHom (Finset.subset_union_left (s₁ := X) (s₂ := Y)))
    · have hzu : ((nnGridGraph d).induce (Y : Set (Fin d → ℤ))).Reachable
          ⟨z, hzY⟩ ⟨u.1, huY⟩ :=
        hY.connected.preconnected ⟨z, hzY⟩ ⟨u.1, huY⟩
      exact hzu.map (induceSubsetHom (Finset.subset_union_right (s₁ := X) (s₂ := Y)))
  exact ⟨hne, ⟨fun u v ↦ (hreach_z u).symm.trans (hreach_z v)⟩⟩

private theorem isGridConnected_of_step_toward {d : ℕ} {S : Finset (Fin d → ℤ)}
    {x : Fin d → ℤ} (hx : x ∈ S)
    (hstep : ∀ z ∈ S, z ≠ x →
      ∃ z' ∈ S, gridDist z z' = 1 ∧ gridDist z' x < gridDist z x) :
    IsGridConnected S := by
  let xS : (S : Set (Fin d → ℤ)) := ⟨x, hx⟩
  have : Nonempty (S : Set (Fin d → ℤ)) := ⟨xS⟩
  have hreach : ∀ n : ℕ, ∀ z : (S : Set (Fin d → ℤ)), gridDist z.1 x = n →
      ((nnGridGraph d).induce (S : Set (Fin d → ℤ))).Reachable xS z := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro z hzn
      by_cases hzx : z.1 = x
      · have hEq : z = xS := Subtype.ext hzx
        subst hEq
        exact SimpleGraph.Reachable.refl xS
      · obtain ⟨z', hz'S, hstep1, hlt⟩ := hstep z.1 z.2 hzx
        have hlt' : gridDist z' x < n := hzn ▸ hlt
        have hz'reach := ih (gridDist z' x) hlt' ⟨z', hz'S⟩ rfl
        have hadj : ((nnGridGraph d).induce (S : Set (Fin d → ℤ))).Adj ⟨z', hz'S⟩ z := by
          change gridDist z' z.1 = 1
          rwa [gridDist_comm]
        exact hz'reach.trans hadj.reachable
  exact ⟨⟨x, hx⟩, ⟨fun u v ↦ (hreach _ u rfl).symm.trans (hreach _ v rfl)⟩⟩

/-! ### 3. Centered integer box lattice $[-L, L]^d$ -/

/-- The centered integer box lattice $[-L, L]^d \subseteq \mathbb{Z}^d$. -/
def boxLattice (d L : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(L : ℤ)) (L : ℤ))

/-- Definitional unfolding of `Combinatorics.Grid.boxLattice`. -/
theorem boxLattice_def (d L : ℕ) :
    boxLattice d L = Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(L : ℤ)) (L : ℤ)) := by
  rfl

/-- Membership characterization for `Combinatorics.Grid.boxLattice`. -/
@[simp, grind =]
theorem mem_boxLattice_iff {d L : ℕ} {x : Fin d → ℤ} :
    x ∈ boxLattice d L ↔ ∀ i : Fin d, -(L : ℤ) ≤ x i ∧ x i ≤ (L : ℤ) := by
  simp [boxLattice_def]

/-- The cardinality of the centered integer box $[-L, L]^d$ is $(2L + 1)^d$. -/
theorem card_boxLattice (d L : ℕ) : (boxLattice d L).card = (2 * L + 1) ^ d := by
  rw [boxLattice_def, Fintype.card_piFinset]
  have hcard : (Finset.Icc (-(L : ℤ)) (L : ℤ)).card = 2 * L + 1 := by
    rw [Int.card_Icc]
    omega
  simp [hcard]

/-- The origin $0 \in \mathbb{Z}^d$ belongs to every centered box $[-L, L]^d$. -/
theorem zero_mem_boxLattice (d L : ℕ) : (0 : Fin d → ℤ) ∈ boxLattice d L := by
  simp

/-- Every centered box $[-L, L]^d$ is nonempty. -/
theorem boxLattice_nonempty (d L : ℕ) : (boxLattice d L).Nonempty :=
  ⟨0, zero_mem_boxLattice d L⟩

private theorem exists_step_in_box {d L : ℕ} {x z : Fin d → ℤ}
    (hx : x ∈ boxLattice d L) (hz : z ∈ boxLattice d L) (hne : z ≠ x) :
    ∃ z' ∈ boxLattice d L, gridDist z z' = 1 ∧ gridDist z' x + 1 = gridDist z x := by
  have hcoord : ∃ i : Fin d, z i ≠ x i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨i, hi⟩ := hcoord
  let a : ℤ := if z i < x i then z i + 1 else z i - 1
  refine ⟨Function.update z i a, ?_, ?_, ?_⟩
  · rw [mem_boxLattice_iff]
    intro j
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self]
      have hxj := (mem_boxLattice_iff.mp hx) j
      have hzj := (mem_boxLattice_iff.mp hz) j
      dsimp [a]
      split_ifs <;> omega
    · rw [Function.update_of_ne hji]
      exact (mem_boxLattice_iff.mp hz) j
  · rw [gridDist_update_self]
    dsimp [a]
    split_ifs <;> omega
  · have hEq := gridDist_update_eq z x i a
    have hdiff : (a - x i).natAbs + 1 = (z i - x i).natAbs := by
      dsimp [a]
      split_ifs <;> omega
    omega

/-- Every centered integer box $[-L, L]^d$ is grid-connected. -/
theorem isGridConnected_boxLattice (d L : ℕ) : IsGridConnected (boxLattice d L) := by
  refine isGridConnected_of_step_toward (zero_mem_boxLattice d L) ?_
  intro z hz hne
  obtain ⟨z', hz'box, h1, hdec⟩ := exists_step_in_box (zero_mem_boxLattice d L) hz hne
  exact ⟨z', hz'box, h1, by omega⟩

/-! ### 4. Manhattan balls and volume bounds -/

/-- The closed Manhattan ball of radius $R$ centered at $x$ within an ambient finite subset
$\Lambda \subseteq \mathbb{Z}^d$. -/
def gridBall {d : ℕ} (Λ : Finset (Fin d → ℤ)) (R : ℕ) (x : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Λ.filter (fun z ↦ gridDist x z ≤ R)

/-- Definitional unfolding of `Combinatorics.Grid.gridBall`. -/
theorem gridBall_def {d : ℕ} (Λ : Finset (Fin d → ℤ)) (R : ℕ) (x : Fin d → ℤ) :
    gridBall Λ R x = Λ.filter (fun z ↦ gridDist x z ≤ R) := by
  rfl

/-- Membership characterization for `Combinatorics.Grid.gridBall`. -/
@[simp, grind =]
theorem mem_gridBall_iff {d : ℕ} {Λ : Finset (Fin d → ℤ)} {R : ℕ} {x z : Fin d → ℤ} :
    z ∈ gridBall Λ R x ↔ z ∈ Λ ∧ gridDist x z ≤ R := by
  simp [gridBall_def]

/-- Every Manhattan ball in $\Lambda$ is a subset of $\Lambda$. -/
theorem gridBall_subset {d : ℕ} (Λ : Finset (Fin d → ℤ)) (R : ℕ) (x : Fin d → ℤ) :
    gridBall Λ R x ⊆ Λ := by
  intro z hz
  exact (mem_gridBall_iff.mp hz).1

/-- The center $x \in \Lambda$ belongs to every Manhattan ball around $x$ in $\Lambda$. -/
theorem self_mem_gridBall {d : ℕ} {Λ : Finset (Fin d → ℤ)} {R : ℕ} {x : Fin d → ℤ}
    (hx : x ∈ Λ) : x ∈ gridBall Λ R x := by
  simp [hx]

/-- Monotonicity of `Combinatorics.Grid.gridBall` with respect to the radius. -/
theorem gridBall_mono_radius {d : ℕ} {Λ : Finset (Fin d → ℤ)} {R₁ R₂ : ℕ} {x : Fin d → ℤ}
    (hR : R₁ ≤ R₂) : gridBall Λ R₁ x ⊆ gridBall Λ R₂ x := by
  intro z hz
  rw [mem_gridBall_iff] at hz ⊢
  exact ⟨hz.1, le_trans hz.2 hR⟩

/-- Every Manhattan ball of radius $R$ in $\mathbb{Z}^d$ contains at most $(2R + 1)^d$
points. -/
theorem card_gridBall_le {d : ℕ} (Λ : Finset (Fin d → ℤ)) (R : ℕ) (x : Fin d → ℤ) :
    (gridBall Λ R x).card ≤ (2 * R + 1) ^ d := by
  rw [← card_boxLattice d R]
  refine Finset.card_le_card_of_injOn (fun z ↦ z - x) ?_ ?_
  · intro z hz
    have hdist : gridDist x z ≤ R := (mem_gridBall_iff.mp (Finset.mem_coe.mp hz)).2
    refine Finset.mem_coe.mpr (mem_boxLattice_iff.mpr fun i ↦ ?_)
    have hi : (x i - z i).natAbs ≤ R :=
      le_trans (coord_natAbs_sub_le_gridDist x z i) hdist
    simp only [Pi.sub_apply]
    omega
  · intro u _ v _ huv
    exact sub_left_injective huv

/-- The maximum cardinality of a radius-$R$ Manhattan ball centered at a point of $\Lambda$. -/
def maxBallVolume {d : ℕ} (Λ : Finset (Fin d → ℤ)) (R : ℕ) : ℕ :=
  Λ.sup (fun x ↦ (gridBall Λ R x).card)

/-- Definitional unfolding of `Combinatorics.Grid.maxBallVolume`. -/
theorem maxBallVolume_def {d : ℕ} (Λ : Finset (Fin d → ℤ)) (R : ℕ) :
    maxBallVolume Λ R = Λ.sup (fun x ↦ (gridBall Λ R x).card) := by
  rfl

/-- Every radius-$R$ Manhattan ball centered in $\Lambda$ has cardinality at most
`Combinatorics.Grid.maxBallVolume Λ R`. -/
theorem card_gridBall_le_maxBallVolume {d : ℕ} {Λ : Finset (Fin d → ℤ)} {R : ℕ}
    {x : Fin d → ℤ} (hx : x ∈ Λ) :
    (gridBall Λ R x).card ≤ maxBallVolume Λ R := by
  rw [maxBallVolume_def]
  exact Finset.le_sup (f := fun y ↦ (gridBall Λ R y).card) hx

/-- The maximum radius-$R$ Manhattan ball volume in any $\Lambda \subseteq \mathbb{Z}^d$ is
at most $(2R + 1)^d$. -/
theorem maxBallVolume_le {d : ℕ} (Λ : Finset (Fin d → ℤ)) (R : ℕ) :
    maxBallVolume Λ R ≤ (2 * R + 1) ^ d := by
  rw [maxBallVolume_def]
  exact Finset.sup_le fun x _ ↦ card_gridBall_le Λ R x

/-- Every Manhattan ball centered at a point of `boxLattice d L` inside `boxLattice d L` is
grid-connected. -/
theorem isGridConnected_gridBall_boxLattice {d L R : ℕ} {x : Fin d → ℤ}
    (hx : x ∈ boxLattice d L) :
    IsGridConnected (gridBall (boxLattice d L) R x) := by
  refine isGridConnected_of_step_toward (self_mem_gridBall hx) ?_
  intro z hz hne
  have hzbox : z ∈ boxLattice d L := (mem_gridBall_iff.mp hz).1
  have hzdist : gridDist x z ≤ R := (mem_gridBall_iff.mp hz).2
  obtain ⟨z', hz'box, h1, hdec⟩ := exists_step_in_box hx hzbox hne
  have hz'ball : z' ∈ gridBall (boxLattice d L) R x := by
    rw [mem_gridBall_iff]
    refine ⟨hz'box, ?_⟩
    rw [gridDist_comm x z']
    rw [gridDist_comm x z] at hzdist
    omega
  exact ⟨z', hz'ball, h1, by omega⟩

/-! ### 5. Diameter, set distance, overlap-graph diameter, and periodic colorings -/

/-- The Manhattan diameter of a finite subset $X \subseteq \mathbb{Z}^d$, defined as the
maximum Manhattan distance between pairs of points in $X$ (and $0$ when $X = \emptyset$). -/
def gridDiam {d : ℕ} (X : Finset (Fin d → ℤ)) : ℕ :=
  X.sup (fun x ↦ X.sup (fun y ↦ gridDist x y))

/-- Definitional unfolding of `Combinatorics.Grid.gridDiam`. -/
theorem gridDiam_def {d : ℕ} (X : Finset (Fin d → ℤ)) :
    gridDiam X = X.sup (fun x ↦ X.sup (fun y ↦ gridDist x y)) := by
  rfl

/-- The Manhattan diameter of the empty set is $0$. -/
@[simp]
theorem gridDiam_empty (d : ℕ) : gridDiam (∅ : Finset (Fin d → ℤ)) = 0 := by
  simp [gridDiam_def]

/-- The Manhattan distance between any two points of $X$ is at most `gridDiam X`. -/
theorem gridDist_le_gridDiam {d : ℕ} {X : Finset (Fin d → ℤ)} {x y : Fin d → ℤ}
    (hx : x ∈ X) (hy : y ∈ X) : gridDist x y ≤ gridDiam X := by
  rw [gridDiam_def]
  exact le_trans (Finset.le_sup (f := fun z ↦ gridDist x z) hy)
    (Finset.le_sup (f := fun w ↦ X.sup (fun z ↦ gridDist w z)) hx)

/-- Characterization of upper bounds on `Combinatorics.Grid.gridDiam`. -/
theorem gridDiam_le_iff {d : ℕ} {X : Finset (Fin d → ℤ)} {r : ℕ} :
    gridDiam X ≤ r ↔ ∀ x ∈ X, ∀ y ∈ X, gridDist x y ≤ r := by
  rw [gridDiam_def]
  simp only [Finset.sup_le_iff]

/-- Any subset $X \subseteq \Lambda$ of diameter at most $r$ containing $x$ lies in the
Manhattan ball of radius $r$ centered at $x$. -/
theorem subset_gridBall_of_mem_of_diam_le {d : ℕ} {X Λ : Finset (Fin d → ℤ)} {r : ℕ}
    {x : Fin d → ℤ} (hXΛ : X ⊆ Λ) (hx : x ∈ X) (hdiam : gridDiam X ≤ r) :
    X ⊆ gridBall Λ r x := by
  intro y hy
  rw [mem_gridBall_iff]
  exact ⟨hXΛ hy, le_trans (gridDist_le_gridDiam hx hy) hdiam⟩

/-- The Manhattan distance between two finite subsets $X, Y \subseteq \mathbb{Z}^d$, defined
as $\min_{x \in X, y \in Y} d_1(x, y)$ when both sets are nonempty, and $0$ otherwise. -/
def gridSetDist {d : ℕ} (X Y : Finset (Fin d → ℤ)) : ℕ :=
  if h : (X ×ˢ Y).Nonempty then
    (X ×ˢ Y).inf' h (fun p ↦ gridDist p.1 p.2)
  else
    0

/-- Definitional unfolding of `Combinatorics.Grid.gridSetDist`. -/
theorem gridSetDist_def {d : ℕ} (X Y : Finset (Fin d → ℤ)) :
    gridSetDist X Y =
      if h : (X ×ˢ Y).Nonempty then (X ×ˢ Y).inf' h (fun p ↦ gridDist p.1 p.2) else 0 := by
  rfl

/-- The set distance between $X$ and $Y$ is at most the Manhattan distance between any
$x \in X$ and $y \in Y$. -/
theorem gridSetDist_le {d : ℕ} {X Y : Finset (Fin d → ℤ)} {x y : Fin d → ℤ}
    (hx : x ∈ X) (hy : y ∈ Y) : gridSetDist X Y ≤ gridDist x y := by
  have hmem : (x, y) ∈ X ×ˢ Y := Finset.mem_product.mpr ⟨hx, hy⟩
  have hne : (X ×ˢ Y).Nonempty := ⟨(x, y), hmem⟩
  rw [gridSetDist_def]
  simp only [hne, ↓reduceDIte]
  exact Finset.inf'_le (f := fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦ gridDist p.1 p.2) hmem

/-- Lower-bound characterization for `Combinatorics.Grid.gridSetDist` on nonempty sets. -/
theorem le_gridSetDist_iff {d : ℕ} {X Y : Finset (Fin d → ℤ)}
    (hX : X.Nonempty) (hY : Y.Nonempty) {m : ℕ} :
    m ≤ gridSetDist X Y ↔ ∀ x ∈ X, ∀ y ∈ Y, m ≤ gridDist x y := by
  have hne : (X ×ˢ Y).Nonempty := hX.product hY
  rw [gridSetDist_def]
  simp only [hne, ↓reduceDIte, Finset.le_inf'_iff]
  constructor
  · intro h x hx y hy
    exact h (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩)
  · intro h p hp
    rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
    exact h p.1 hx p.2 hy

/-- Symmetry of `Combinatorics.Grid.gridSetDist`. -/
theorem gridSetDist_comm {d : ℕ} (X Y : Finset (Fin d → ℤ)) :
    gridSetDist X Y = gridSetDist Y X := by
  by_cases hX : X.Nonempty
  · by_cases hY : Y.Nonempty
    · refine le_antisymm ?_ ?_
      · rw [le_gridSetDist_iff hY hX]
        intro y hy x hx
        rw [gridDist_comm]
        exact gridSetDist_le hx hy
      · rw [le_gridSetDist_iff hX hY]
        intro x hx y hy
        rw [gridDist_comm]
        exact gridSetDist_le hy hx
    · have hY' : Y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hY
      subst hY'
      simp [gridSetDist_def]
  · have hX' : X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hX
    subst hX'
    simp [gridSetDist_def]

/-- Two non-disjoint finite subsets have set distance $0$. -/
theorem gridSetDist_eq_zero_of_not_disjoint {d : ℕ} {X Y : Finset (Fin d → ℤ)}
    (h : ¬ Disjoint X Y) : gridSetDist X Y = 0 := by
  obtain ⟨x, hxX, hxY⟩ := Finset.not_disjoint_iff.mp h
  have hle : gridSetDist X Y ≤ gridDist x x := gridSetDist_le hxX hxY
  simpa using hle

/-- The overlap (intersection) graph of an indexed family of finite sets `S : ι → Finset α`:
distinct indices `i ≠ j` are adjacent if and only if `(S i ∩ S j).Nonempty`. -/
def overlapGraph {ι α : Type*} [DecidableEq α] (S : ι → Finset α) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ (S i ∩ S j).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of the adjacency relation of `Combinatorics.Grid.overlapGraph`. -/
theorem overlapGraph_def {ι α : Type*} [DecidableEq α] (S : ι → Finset α) :
    (overlapGraph S).Adj = fun i j ↦ i ≠ j ∧ (S i ∩ S j).Nonempty := by
  rfl

/-- Adjacency characterization for `Combinatorics.Grid.overlapGraph`. -/
@[simp, grind =]
theorem overlapGraph_adj {ι α : Type*} [DecidableEq α] {S : ι → Finset α} {i j : ι} :
    (overlapGraph S).Adj i j ↔ i ≠ j ∧ (S i ∩ S j).Nonempty := by
  rfl

private theorem gridDist_le_of_overlapGraph_walk {ι : Type*} {d r₀ : ℕ}
    {S : ι → Finset (Fin d → ℤ)} (hdiam : ∀ i, gridDiam (S i) ≤ r₀)
    {i j : ι} (w : (overlapGraph S).Walk i j) :
    ∀ x ∈ S i, ∀ y ∈ S j, gridDist x y ≤ (w.length + 1) * r₀ := by
  induction w with
  | nil =>
    intro x hx y hy
    simpa using le_trans (gridDist_le_gridDiam hx hy) (hdiam _)
  | @cons u v k hadj w' ih =>
    intro x hx y hy
    obtain ⟨z, hz⟩ := hadj.2
    rcases Finset.mem_inter.mp hz with ⟨hzu, hzv⟩
    have hxz : gridDist x z ≤ r₀ := le_trans (gridDist_le_gridDiam hx hzu) (hdiam u)
    have hzy : gridDist z y ≤ (w'.length + 1) * r₀ := ih z hzv y hy
    have htri := gridDist_triangle x z y
    have hlen : (SimpleGraph.Walk.cons hadj w').length = w'.length + 1 := rfl
    rw [hlen]
    calc
      gridDist x y ≤ gridDist x z + gridDist z y := htri
      _ ≤ r₀ + (w'.length + 1) * r₀ := Nat.add_le_add hxz hzy
      _ = (w'.length + 1 + 1) * r₀ := by rw [Nat.add_comm, ← Nat.succ_mul]

/-- If a finite family `S : ι → Finset (Fin d → ℤ)` of sets of diameter at most $r_0$ has a
connected overlap graph, then any two points in $\bigcup_i S_i$ are at Manhattan distance at
most $|ι| \cdot r_0$. -/
theorem gridDist_le_of_overlapGraph_connected {ι : Type*} [Fintype ι] {d r₀ : ℕ}
    {S : ι → Finset (Fin d → ℤ)}
    (hdiam : ∀ i, gridDiam (S i) ≤ r₀)
    (hconn : (overlapGraph S).Connected)
    {x y : Fin d → ℤ}
    (hx : x ∈ Finset.univ.biUnion S) (hy : y ∈ Finset.univ.biUnion S) :
    gridDist x y ≤ Fintype.card ι * r₀ := by
  rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
  rcases Finset.mem_biUnion.mp hy with ⟨j, _, hyj⟩
  obtain ⟨w, hw⟩ := (hconn.preconnected i j).exists_isPath
  have hwalk := gridDist_le_of_overlapGraph_walk hdiam w x hxi y hyj
  have hlen : w.length + 1 ≤ Fintype.card ι := by
    rw [← w.length_support]
    exact hw.support_nodup.length_le_card
  exact le_trans hwalk (Nat.mul_le_mul_right r₀ hlen)

/-- Connected overlap-graph diameter theorem: for a family `S : Fin p → Finset (Fin d → ℤ)`
of sets of diameter at most $r_0$ whose overlap graph is connected, the union
$\bigcup_{i=0}^{p-1} S_i$ has Manhattan diameter at most $p \cdot r_0$. -/
theorem gridDiam_biUnion_le_of_overlapGraph_connected {p d r₀ : ℕ}
    {S : Fin p → Finset (Fin d → ℤ)}
    (hdiam : ∀ i, gridDiam (S i) ≤ r₀)
    (hconn : (overlapGraph S).Connected) :
    gridDiam (Finset.univ.biUnion S) ≤ p * r₀ := by
  rw [gridDiam_le_iff]
  intro x hx y hy
  simpa using gridDist_le_of_overlapGraph_connected hdiam hconn hx hy

/-- If a family `S : Fin p → Finset (Fin d → ℤ)` of sets of diameter at most $r_0$ has a
connected overlap graph and its union lies in $\Lambda$ and contains $k$, then the entire union
lies in the Manhattan ball of radius $p \cdot r_0$ around $k$. -/
theorem biUnion_subset_gridBall_of_overlapGraph_connected {p d r₀ : ℕ}
    {Λ : Finset (Fin d → ℤ)} {S : Fin p → Finset (Fin d → ℤ)} {k : Fin d → ℤ}
    (hdiam : ∀ i, gridDiam (S i) ≤ r₀)
    (hconn : (overlapGraph S).Connected)
    (hk : k ∈ Finset.univ.biUnion S)
    (hsub : Finset.univ.biUnion S ⊆ Λ) :
    Finset.univ.biUnion S ⊆ gridBall Λ (p * r₀) k :=
  subset_gridBall_of_mem_of_diam_le hsub hk
    (gridDiam_biUnion_le_of_overlapGraph_connected hdiam hconn)

/-- Periodic $L$-coloring of $\mathbb{Z}^d$ taking values in $(\mathrm{Fin}\ L)^d$ by reducing
each coordinate modulo $L$. -/
def periodicColoring (d L : ℕ) (hL : 0 < L) (x : Fin d → ℤ) : Fin d → Fin L :=
  fun i ↦
    ⟨(x i % (L : ℤ)).toNat, by
      have hpos : (0 : ℤ) < L := Int.natCast_pos.mpr hL
      have hlt : x i % (L : ℤ) < L := Int.emod_lt_of_pos (x i) hpos
      omega⟩

/-- Definitional unfolding of `Combinatorics.Grid.periodicColoring`. -/
theorem periodicColoring_def (d L : ℕ) (hL : 0 < L) (x : Fin d → ℤ) :
    periodicColoring d L hL x =
      fun i ↦
        ⟨(x i % (L : ℤ)).toNat, by
          have hpos : (0 : ℤ) < L := Int.natCast_pos.mpr hL
          have hlt : x i % (L : ℤ) < L := Int.emod_lt_of_pos (x i) hpos
          omega⟩ := by
  rfl

/-- Evaluation of `Combinatorics.Grid.periodicColoring` at a coordinate `i : Fin d`. -/
@[simp, grind =]
theorem periodicColoring_apply (d L : ℕ) (hL : 0 < L) (x : Fin d → ℤ) (i : Fin d) :
    (periodicColoring d L hL x i : ℕ) = (x i % (L : ℤ)).toNat := by
  rfl

/-- The periodic coloring codomain $(\mathrm{Fin}\ L)^d$ has cardinality $L^d$. -/
theorem card_periodicColoring_codomain (d L : ℕ) :
    Fintype.card (Fin d → Fin L) = L ^ d := by
  simp

/-- Distinct lattice points receiving the same periodic $L$-color are at Manhattan distance at
least $L$. -/
theorem le_gridDist_of_periodicColoring_eq {d L : ℕ} (hL : 0 < L) {x y : Fin d → ℤ}
    (hne : x ≠ y) (hcol : periodicColoring d L hL x = periodicColoring d L hL y) :
    L ≤ gridDist x y := by
  have hcoord : ∃ i : Fin d, x i ≠ y i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨i, hi⟩ := hcoord
  have hval : (x i % (L : ℤ)).toNat = (y i % (L : ℤ)).toNat := by
    have hci := congrArg (fun f : Fin d → Fin L ↦ (f i : ℕ)) hcol
    simpa [periodicColoring_apply] using hci
  have hpos : (0 : ℤ) < L := Int.natCast_pos.mpr hL
  have hx0 : 0 ≤ x i % (L : ℤ) := Int.emod_nonneg (x i) (by omega)
  have hy0 : 0 ≤ y i % (L : ℤ) := Int.emod_nonneg (y i) (by omega)
  have hmod : x i % (L : ℤ) = y i % (L : ℤ) := by omega
  have hdvd_int : (L : ℤ) ∣ x i - y i :=
    Int.dvd_of_emod_eq_zero ((Int.emod_eq_emod_iff_emod_sub_eq_zero).mp hmod)
  have hdvd_nat : L ∣ (x i - y i).natAbs := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hdvd_int
    simpa using h1
  have hpos_diff : 0 < (x i - y i).natAbs := by omega
  exact le_trans (Nat.le_of_dvd hpos_diff hdvd_nat) (coord_natAbs_sub_le_gridDist x y i)

/-! ### 6. Concrete witnesses on $\mathbb{Z}^2$ -/

/-- Concrete cardinality witness: the centered box $[-1, 1]^2$ in $\mathbb{Z}^2$ has $9$
lattice points. -/
theorem card_boxLattice_two_one : (boxLattice 2 1).card = 9 := by
  simpa using card_boxLattice 2 1

/-- Concrete grid-connectivity witness: the centered box $[-1, 1]^2$ and its unit Manhattan
ball around the origin are both grid-connected. -/
theorem witness_gridConnected_two_one :
    IsGridConnected (boxLattice 2 1) ∧
      IsGridConnected (gridBall (boxLattice 2 1) 1 0) :=
  ⟨isGridConnected_boxLattice 2 1,
    isGridConnected_gridBall_boxLattice (zero_mem_boxLattice 2 1)⟩

/-- Concrete witness for the periodic coloring separation theorem on $\mathbb{Z}^2$ with
period $L = 2$: the points $(0, 0)$ and $(2, 0)$ share the same color and lie at Manhattan
distance $2$. -/
theorem witness_periodicColoring_two_two :
    let x : Fin 2 → ℤ := fun _ ↦ 0
    let y : Fin 2 → ℤ := fun i ↦ if i = 0 then 2 else 0
    periodicColoring 2 2 (by omega) x = periodicColoring 2 2 (by omega) y ∧
      2 ≤ gridDist x y := by
  intro x y
  have hcol : periodicColoring 2 2 (by omega) x = periodicColoring 2 2 (by omega) y := by
    funext i
    apply Fin.ext
    rw [periodicColoring_apply, periodicColoring_apply]
    by_cases hi : i = 0 <;> simp [x, y, hi]
  refine ⟨hcol, le_gridDist_of_periodicColoring_eq (by omega) ?_ hcol⟩
  intro h
  have h0 := congrFun h 0
  simp [x, y] at h0

end Combinatorics.Grid
