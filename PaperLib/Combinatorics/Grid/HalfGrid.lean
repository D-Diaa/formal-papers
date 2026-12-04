module

public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Rays
public import PaperLib.Combinatorics.Grid.Polyomino
public import PaperLib.Combinatorics.Grid.RectGrid

import PaperLib.Combinatorics.GraphMinor.GridForcing.MinorPacking
import PaperLib.Combinatorics.GraphMinor.ThomassenBoxCross

/-!
# The Integer Half-Grid, Wagner Planarity, and Discrete Arch Separation

Combinatorics, planarity, end structure, and discrete Jordan arch separation of the integer
half-grid graph `Combinatorics.Grid.halfGridGraph` on $\mathbb{Z} \times \mathbb{N}$:
1. **Half-grid graph**: unit $\ell_1$ adjacency, `halfGridNeighbors`, `halfGridToZ2Embedding`,
   walk builders, `connected_halfGridGraph`, and `isOneEnded_halfGridGraph`.
2. **Wagner planarity**: bounding-box embeddings into `rectGridGraph` and $K_5$/$K_{3,3}$ exclusion
   for `gridGraphZ2` and `halfGridGraph`.
3. **Discrete $\mathbb{Z}^2$ crossing parity and arch separation**: `walkCross`, component
   invariance, `halfGrid_arch_separates`, `halfGrid_not_exists_ray_disjoint_arches`, and witnesses.

## Main declarations

- `Combinatorics.Grid.halfGridGraph`, `Combinatorics.Grid.halfGridNeighbors`,
  `Combinatorics.Grid.halfGridToZ2Embedding`, `Combinatorics.Grid.halfGridVertWalk`,
  `Combinatorics.Grid.halfGridHorizWalk`, `Combinatorics.Grid.connected_halfGridGraph`,
  `Combinatorics.Grid.halfGridPosRay`, `Combinatorics.Grid.isOneEnded_halfGridGraph`
- `Combinatorics.Grid.gridZ2FinsetToRectGridEmbedding`,
  `Combinatorics.Grid.isWagnerPlanar_gridGraphZ2`,
  `Combinatorics.Grid.isWagnerPlanar_halfGridGraph`,
  `Combinatorics.Grid.not_isMinor_completeGraph_fin5_halfGridGraph`,
  `Combinatorics.Grid.not_isMinor_completeBipartiteGraph_fin3_halfGridGraph`
- `Combinatorics.Grid.stepCross`, `Combinatorics.Grid.walkCross`,
  `Combinatorics.Grid.walkCross_add_one_snd_eq`, `Combinatorics.Grid.walkCross_add_one_fst_eq`,
  `Combinatorics.Grid.walkCross_eq_of_disjoint_walk`,
  `Combinatorics.Grid.walkCross_eq_false_of_outside`, `Combinatorics.Grid.halfGrid_arch_separates`,
  `Combinatorics.Grid.halfGrid_not_exists_ray_disjoint_arches`,
  `Combinatorics.Grid.halfGridHorizRay`, `Combinatorics.Grid.halfGridArchWalk`,
  `Combinatorics.Grid.pairwise_disjoint_halfGridArchWalk`
-/

@[expose] public section

namespace Combinatorics.Grid

section HalfGridGraph

/-- The planar integer half-grid graph on $\mathbb{Z} \times \mathbb{N}$, where two lattice
points $(x_1, y_1)$ and $(x_2, y_2)$ are adjacent if and only if
$|x_1 - x_2| + |y_1 - y_2| = 1$. -/
def halfGridGraph : SimpleGraph (ℤ × ℕ) where
  Adj u v := (u.1 - v.1).natAbs + ((u.2 : ℤ) - (v.2 : ℤ)).natAbs = 1
  symm := ⟨fun _ _ h ↦ by omega⟩
  loopless := ⟨fun _ h ↦ by simp at h⟩

/-- Definitional unfolding of `Combinatorics.Grid.halfGridGraph`. -/
lemma halfGridGraph_def : halfGridGraph =
    { Adj := fun u v ↦ (u.1 - v.1).natAbs + ((u.2 : ℤ) - (v.2 : ℤ)).natAbs = 1
      symm := ⟨fun _ _ h ↦ by omega⟩, loopless := ⟨fun _ h ↦ by simp at h⟩ } := rfl

/-- Adjacency in `Combinatorics.Grid.halfGridGraph` is unit $\ell_1$ distance. -/
@[simp, grind =] lemma halfGridGraph_adj {u v : ℤ × ℕ} :
    halfGridGraph.Adj u v ↔ (u.1 - v.1).natAbs + ((u.2 : ℤ) - (v.2 : ℤ)).natAbs = 1 := Iff.rfl

/-- Coordinate characterization of adjacency in `Combinatorics.Grid.halfGridGraph`: two half-grid
points are adjacent if and only if they share a coordinate and differ by $1$ in the other. -/
lemma halfGridGraph_adj_iff {u v : ℤ × ℕ} :
    halfGridGraph.Adj u v ↔
      (u.1 = v.1 ∧ (u.2 + 1 = v.2 ∨ v.2 + 1 = u.2)) ∨
        (u.2 = v.2 ∧ (u.1 = v.1 + 1 ∨ u.1 = v.1 - 1)) := by
  rw [halfGridGraph_adj]; omega

/-- Adjacency in `Combinatorics.Grid.halfGridGraph` is decidable. -/
instance instDecidableRelHalfGridGraphAdj : DecidableRel halfGridGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u.1 - v.1).natAbs + ((u.2 : ℤ) - (v.2 : ℤ)).natAbs = 1))

/-- The explicit `Finset` of unit-step neighbors of $(x, y) \in \mathbb{Z} \times \mathbb{N}$ in
`Combinatorics.Grid.halfGridGraph`. -/
def halfGridNeighbors (v : ℤ × ℕ) : Finset (ℤ × ℕ) :=
  {(v.1 + 1, v.2), (v.1 - 1, v.2), (v.1, v.2 + 1)} ∪ if 0 < v.2 then {(v.1, v.2 - 1)} else ∅

/-- Definitional unfolding of `Combinatorics.Grid.halfGridNeighbors`. -/
lemma halfGridNeighbors_def (v : ℤ × ℕ) : halfGridNeighbors v =
    {(v.1 + 1, v.2), (v.1 - 1, v.2), (v.1, v.2 + 1)} ∪
      if 0 < v.2 then {(v.1, v.2 - 1)} else ∅ := rfl

/-- A half-grid point $w$ belongs to `Combinatorics.Grid.halfGridNeighbors` $v$ if and only if $v$
and $w$ are adjacent in `Combinatorics.Grid.halfGridGraph`. -/
@[simp, grind =] lemma mem_halfGridNeighbors {v w : ℤ × ℕ} :
    w ∈ halfGridNeighbors v ↔ halfGridGraph.Adj v w := by
  rcases v with ⟨vx, vy⟩; rcases w with ⟨wx, wy⟩
  rw [halfGridNeighbors_def, halfGridGraph_adj_iff]
  by_cases hy : 0 < vy <;> simp [hy, Prod.ext_iff] <;> omega

/-- Every vertex in `Combinatorics.Grid.halfGridGraph` has a finite neighbor set, canonically
enumerated by `Combinatorics.Grid.halfGridNeighbors`. -/
instance instFintypeHalfGridGraphNeighborSet (v : ℤ × ℕ) :
    Fintype (halfGridGraph.neighborSet v) :=
  Fintype.ofFinset (halfGridNeighbors v) fun _ ↦ mem_halfGridNeighbors

/-- The `neighborFinset` of $v$ in `Combinatorics.Grid.halfGridGraph` equals
`Combinatorics.Grid.halfGridNeighbors` $v$. -/
@[simp, grind =] lemma halfGridGraph_neighborFinset (v : ℤ × ℕ) :
    halfGridGraph.neighborFinset v = halfGridNeighbors v := by
  ext w; simp only [SimpleGraph.mem_neighborFinset, mem_halfGridNeighbors]

/-- Canonical induced graph embedding $(x, y) \mapsto (x, (y : \mathbb{Z}))$ of
`Combinatorics.Grid.halfGridGraph` into `Combinatorics.Grid.gridGraphZ2`. -/
def halfGridToZ2Embedding : halfGridGraph ↪g gridGraphZ2 where
  toEmbedding :=
    { toFun := fun v ↦ (v.1, (v.2 : ℤ))
      inj' := fun _ _ h ↦ by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact Prod.ext h1 (Int.ofNat.inj h2) }
  map_rel_iff' := by intro u v; simp only [gridGraphZ2_adj, halfGridGraph_adj]; rfl

/-- Definitional unfolding of `Combinatorics.Grid.halfGridToZ2Embedding`. -/
lemma halfGridToZ2Embedding_def :
    (halfGridToZ2Embedding : ℤ × ℕ → ℤ × ℤ) = fun v ↦ (v.1, (v.2 : ℤ)) := rfl

/-- Evaluation of `Combinatorics.Grid.halfGridToZ2Embedding`. -/
@[simp, grind =] lemma halfGridToZ2Embedding_apply (v : ℤ × ℕ) :
    halfGridToZ2Embedding v = (v.1, (v.2 : ℤ)) := rfl

/-- Upward vertical walk of $d$ steps from $(x, y)$ in `Combinatorics.Grid.halfGridGraph`. -/
def halfGridVertWalkUp (x : ℤ) (y : ℕ) :
    ∀ d : ℕ, halfGridGraph.Walk (x, y) (x, y + d)
  | 0 => .nil
  | d + 1 =>
    ((halfGridVertWalkUp x y d).concat
      ((by rw [halfGridGraph_adj]; omega) :
        halfGridGraph.Adj (x, y + d) (x, y + d + 1))).copy rfl (by rw [Nat.add_assoc])

private lemma mem_support_halfGridVertWalkUp {x : ℤ} {y d : ℕ} {z : ℤ × ℕ}
    (hz : z ∈ (halfGridVertWalkUp x y d).support) : z.1 = x ∧ y ≤ z.2 ∧ z.2 ≤ y + d := by
  induction d with
  | zero =>
    simp only [halfGridVertWalkUp, SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz; exact ⟨rfl, le_rfl, le_rfl⟩
  | succ d ih =>
    simp only [halfGridVertWalkUp, SimpleGraph.Walk.support_copy,
      SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz' | rfl
    · obtain ⟨h1, h2, h3⟩ := ih hz'; exact ⟨h1, h2, by omega⟩
    · exact ⟨rfl, by omega, by omega⟩

/-- Canonical vertical walk in `Combinatorics.Grid.halfGridGraph` from $(x, y_1)$ to $(x, y_2)$
along column $x$. -/
def halfGridVertWalk (x : ℤ) (y₁ y₂ : ℕ) : halfGridGraph.Walk (x, y₁) (x, y₂) :=
  if h : y₁ ≤ y₂ then
    (halfGridVertWalkUp x y₁ (y₂ - y₁)).copy rfl (by rw [Nat.add_sub_of_le h])
  else
    (halfGridVertWalkUp x y₂ (y₁ - y₂)).reverse.copy
      (by rw [Nat.add_sub_of_le (by omega)]) rfl

/-- Every vertex along `Combinatorics.Grid.halfGridVertWalk` $x$ $y_1$ $y_2$ lies in column $x$
between $\min(y_1, y_2)$ and $\max(y_1, y_2)$. -/
lemma mem_support_halfGridVertWalk {x : ℤ} {y₁ y₂ : ℕ} {z : ℤ × ℕ}
    (hz : z ∈ (halfGridVertWalk x y₁ y₂).support) :
    z.1 = x ∧ min y₁ y₂ ≤ z.2 ∧ z.2 ≤ max y₁ y₂ := by
  dsimp only [halfGridVertWalk] at hz
  split_ifs at hz with h
  · rw [SimpleGraph.Walk.support_copy] at hz
    obtain ⟨h1, h2, h3⟩ := mem_support_halfGridVertWalkUp hz; exact ⟨h1, by omega, by omega⟩
  · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
    obtain ⟨h1, h2, h3⟩ := mem_support_halfGridVertWalkUp hz; exact ⟨h1, by omega, by omega⟩

/-- Rightward horizontal walk of $d$ steps from $(x, y)$ in `Combinatorics.Grid.halfGridGraph`. -/
def halfGridHorizWalkRight (x : ℤ) (y : ℕ) :
    ∀ d : ℕ, halfGridGraph.Walk (x, y) (x + (d : ℤ), y)
  | 0 => (.nil : halfGridGraph.Walk (x, y) (x, y)).copy rfl (by simp)
  | d + 1 =>
    ((halfGridHorizWalkRight x y d).concat
      ((by rw [halfGridGraph_adj]; omega) :
        halfGridGraph.Adj (x + (d : ℤ), y) (x + (d : ℤ) + 1, y))).copy rfl
      (by push_cast; ring_nf)

private lemma mem_support_halfGridHorizWalkRight {x : ℤ} {y d : ℕ} {z : ℤ × ℕ}
    (hz : z ∈ (halfGridHorizWalkRight x y d).support) :
    z.2 = y ∧ x ≤ z.1 ∧ z.1 ≤ x + (d : ℤ) := by
  induction d with
  | zero =>
    simp only [halfGridHorizWalkRight, SimpleGraph.Walk.support_copy,
      SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz; exact ⟨rfl, le_rfl, by omega⟩
  | succ d ih =>
    simp only [halfGridHorizWalkRight, SimpleGraph.Walk.support_copy,
      SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz' | rfl
    · obtain ⟨h1, h2, h3⟩ := ih hz'; exact ⟨h1, h2, by push_cast; omega⟩
    · exact ⟨rfl, by omega, by push_cast; omega⟩

/-- Canonical horizontal walk in `Combinatorics.Grid.halfGridGraph` from $(x_1, y)$ to $(x_2, y)$
along row $y$. -/
def halfGridHorizWalk (x₁ x₂ : ℤ) (y : ℕ) : halfGridGraph.Walk (x₁, y) (x₂, y) :=
  if h : x₁ ≤ x₂ then
    (halfGridHorizWalkRight x₁ y (x₂ - x₁).toNat).copy rfl
      (by simp [Int.toNat_of_nonneg (show 0 ≤ x₂ - x₁ by omega)])
  else
    (halfGridHorizWalkRight x₂ y (x₁ - x₂).toNat).reverse.copy
      (by simp [Int.toNat_of_nonneg (show 0 ≤ x₁ - x₂ by omega)]) rfl

/-- Every vertex along `Combinatorics.Grid.halfGridHorizWalk` $x_1$ $x_2$ $y$ lies in row $y$
between $\min(x_1, x_2)$ and $\max(x_1, x_2)$. -/
lemma mem_support_halfGridHorizWalk {x₁ x₂ : ℤ} {y : ℕ} {z : ℤ × ℕ}
    (hz : z ∈ (halfGridHorizWalk x₁ x₂ y).support) :
    z.2 = y ∧ min x₁ x₂ ≤ z.1 ∧ z.1 ≤ max x₁ x₂ := by
  dsimp only [halfGridHorizWalk] at hz
  split_ifs at hz with h
  · rw [SimpleGraph.Walk.support_copy] at hz
    obtain ⟨h1, h2, h3⟩ := mem_support_halfGridHorizWalkRight hz
    rw [Int.toNat_of_nonneg (by omega)] at h3; exact ⟨h1, by omega, by omega⟩
  · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
    obtain ⟨h1, h2, h3⟩ := mem_support_halfGridHorizWalkRight hz
    rw [Int.toNat_of_nonneg (by omega)] at h3; exact ⟨h1, by omega, by omega⟩

/-- The integer half-grid graph `Combinatorics.Grid.halfGridGraph` is connected. -/
theorem connected_halfGridGraph : halfGridGraph.Connected :=
  (SimpleGraph.connected_iff _).mpr ⟨fun u v ↦
    ⟨(halfGridHorizWalk u.1 v.1 u.2).append (halfGridVertWalk v.1 u.2 v.2)⟩, ⟨(0, 0)⟩⟩

/-- The canonical positive horizontal ray $n \mapsto ((n : \mathbb{Z}), 0)$ in
`Combinatorics.Grid.halfGridGraph`. -/
def halfGridPosRay : halfGridGraph.Ray :=
  ⟨fun n ↦ ((n : ℤ), 0), fun _ _ h ↦ Nat.cast_injective (Prod.mk.inj h).1,
    fun n ↦ by rw [halfGridGraph_adj]; push_cast; omega⟩

/-- Evaluation of `Combinatorics.Grid.halfGridPosRay` at index $n$. -/
@[simp, grind =] lemma halfGridPosRay_apply (n : ℕ) : halfGridPosRay.1 n = ((n : ℤ), 0) := rfl

private lemma componentComplMk_eq_of_walk {V : Type*} {G : SimpleGraph V} {K : Set V}
    {u v : V} (w : G.Walk u v) (hw : ∀ z ∈ w.support, z ∉ K) (hu : u ∉ K) (hv : v ∉ K) :
    G.componentComplMk hu = G.componentComplMk hv := by
  induction w with
  | nil => rfl
  | @cons a b _ hadj rest ih =>
    have hb : b ∉ K := hw b (List.mem_cons_of_mem a rest.start_mem_support)
    exact (G.componentComplMk_eq_of_adj hu hb hadj).trans
      (ih (fun z hz ↦ hw z (List.mem_cons_of_mem a hz)) hb hv)

private lemma walk_to_corner_avoiding_box {K : Set (ℤ × ℕ)} {M : ℕ}
    (hK : ∀ z ∈ K, -(M : ℤ) < z.1 ∧ z.1 < (M : ℤ) ∧ z.2 < M)
    {v : ℤ × ℕ} (hv : ¬ (-(M : ℤ) < v.1 ∧ v.1 < (M : ℤ) ∧ v.2 < M)) :
    ∃ w : halfGridGraph.Walk v ((M : ℤ), M), ∀ z ∈ w.support, z ∉ K := by
  rcases v with ⟨x, y⟩
  rcases (by omega : (x ≤ -(M : ℤ) ∨ (M : ℤ) ≤ x) ∨ M ≤ y) with hlr | hy
  · refine ⟨(halfGridVertWalk x y M).append (halfGridHorizWalk x (M : ℤ) M),
      fun z hz hzK ↦ ?_⟩
    have := hK z hzK
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hz with h1 | h2
    · obtain ⟨_, -⟩ := mem_support_halfGridVertWalk h1; omega
    · obtain ⟨_, -⟩ := mem_support_halfGridHorizWalk h2; omega
  · refine ⟨(halfGridHorizWalk x (M : ℤ) y).append (halfGridVertWalk (M : ℤ) y M),
      fun z hz hzK ↦ ?_⟩
    have := hK z hzK
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hz with h1 | h2
    · obtain ⟨_, -⟩ := mem_support_halfGridHorizWalk h1; omega
    · obtain ⟨_, -⟩ := mem_support_halfGridVertWalk h2; omega

/-- Every ray in `Combinatorics.Grid.halfGridGraph` is end-equivalent to
`Combinatorics.Grid.halfGridPosRay`, and hence `Combinatorics.Grid.halfGridGraph` is one-ended. -/
theorem isOneEnded_halfGridGraph : halfGridGraph.IsOneEnded := by
  rw [SimpleGraph.isOneEnded_iff_nonempty_and_subsingleton]
  refine ⟨⟨halfGridPosRay.toEnd⟩, ⟨fun ω₁ ω₂ ↦ ?_⟩⟩
  have hpos : ∀ r : halfGridGraph.Ray, halfGridGraph.RayEquiv r halfGridPosRay := by
    intro r K hK; classical
    let M : ℕ := hK.toFinset.sup (fun v ↦ max v.1.natAbs v.2) + 1
    have hKbox : ∀ z ∈ K, -(M : ℤ) < z.1 ∧ z.1 < (M : ℤ) ∧ z.2 < M := fun z hz ↦ by
      have hM : max z.1.natAbs z.2 < M := by
        have := Finset.le_sup (f := fun v : ℤ × ℕ ↦ max v.1.natAbs v.2)
          (hK.mem_toFinset.mpr hz); omega
      exact ⟨by omega, by omega, lt_of_le_of_lt (le_max_right _ _) hM⟩
    let B : Set (ℤ × ℕ) := {z | -(M : ℤ) < z.1 ∧ z.1 < (M : ℤ) ∧ z.2 < M}
    have hBfin : B.Finite :=
      (Finset.finite_toSet (Finset.Ioo (-(M : ℤ)) (M : ℤ) ×ˢ Finset.range M)).subset
        fun z hz ↦ by
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Ioo, Finset.mem_range]
          exact ⟨⟨hz.1, hz.2.1⟩, hz.2.2⟩
    obtain ⟨N₁, hN₁⟩ := r.eventually_notMem_of_finite hBfin
    obtain ⟨N₂, hN₂⟩ := r.eventually_mem_endComponent hK
    obtain ⟨w₁, hw₁⟩ :=
      walk_to_corner_avoiding_box hKbox (hN₁ (max N₁ N₂) (le_max_left _ _))
    obtain ⟨hrn_notK, hcomp1⟩ := hN₂ (max N₁ N₂) (le_max_right _ _)
    have hMM_notK : ((M : ℤ), M) ∉ K := fun hmem ↦ by have := hKbox _ hmem; omega
    obtain ⟨N₃, hN₃⟩ := halfGridPosRay.eventually_mem_endComponent hK
    have hm_out : halfGridPosRay.1 (max N₃ M) ∉ B := fun hmB ↦ by
      simp only [halfGridPosRay_apply, B, Set.mem_ofPred_eq] at hmB
      have := le_max_right N₃ M; omega
    obtain ⟨w₂, hw₂⟩ := walk_to_corner_avoiding_box hKbox hm_out
    obtain ⟨hpm_notK, hcomp2⟩ := hN₃ (max N₃ M) (le_max_left _ _)
    exact hcomp1.symm.trans ((componentComplMk_eq_of_walk w₁ hw₁ hrn_notK hMM_notK).trans
      ((componentComplMk_eq_of_walk w₂ hw₂ hpm_notK hMM_notK).symm.trans hcomp2))
  induction ω₁ using SimpleGraph.GraphEnd.ind with
  | h r₁ => induction ω₂ using SimpleGraph.GraphEnd.ind with
    | h r₂ => exact SimpleGraph.Ray.toEnd_eq_iff.mpr ((hpos r₁).trans (hpos r₂).symm)

end HalfGridGraph

section WagnerPlanarity

/-- Explicit bounding-box embedding of any nonempty finite induced subgraph of
`Combinatorics.Grid.gridGraphZ2` into a finite rectangular grid
`Combinatorics.Grid.rectGridGraph`. -/
def gridZ2FinsetToRectGridEmbedding (S : Finset (ℤ × ℤ)) (hS : S.Nonempty) :
    gridGraphZ2.induce (S : Set (ℤ × ℤ)) ↪g
      rectGridGraph
        (((S.image Prod.fst).max' (hS.image Prod.fst) -
          (S.image Prod.fst).min' (hS.image Prod.fst)).toNat + 1)
        (((S.image Prod.snd).max' (hS.image Prod.snd) -
          (S.image Prod.snd).min' (hS.image Prod.snd)).toNat + 1) where
  toFun u :=
    (⟨(u.1.1 - (S.image Prod.fst).min' (hS.image Prod.fst)).toNat,
        Nat.lt_succ_of_le (Int.toNat_le_toNat (by
          have := Finset.le_max' (S.image Prod.fst) u.1.1 (Finset.mem_image_of_mem Prod.fst u.2)
          omega))⟩,
      ⟨(u.1.2 - (S.image Prod.snd).min' (hS.image Prod.snd)).toNat,
        Nat.lt_succ_of_le (Int.toNat_le_toNat (by
          have := Finset.le_max' (S.image Prod.snd) u.1.2 (Finset.mem_image_of_mem Prod.snd u.2)
          omega))⟩)
  inj' u v huv := by
    have hu1 := Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst u.2)
    have hv1 := Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst v.2)
    have hu2 := Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.snd u.2)
    have hv2 := Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.snd v.2)
    have h1 := congrArg (fun p ↦ p.1.val) huv
    have h2 := congrArg (fun p ↦ p.2.val) huv
    dsimp only at h1 h2
    have hx : u.1.1 - (S.image Prod.fst).min' (hS.image Prod.fst) =
        v.1.1 - (S.image Prod.fst).min' (hS.image Prod.fst) := by
      rw [← Int.toNat_of_nonneg (sub_nonneg.mpr hu1),
        ← Int.toNat_of_nonneg (sub_nonneg.mpr hv1), h1]
    have hy : u.1.2 - (S.image Prod.snd).min' (hS.image Prod.snd) =
        v.1.2 - (S.image Prod.snd).min' (hS.image Prod.snd) := by
      rw [← Int.toNat_of_nonneg (sub_nonneg.mpr hu2),
        ← Int.toNat_of_nonneg (sub_nonneg.mpr hv2), h2]
    exact Subtype.ext (Prod.ext (by omega) (by omega))
  map_rel_iff' {u v} := by
    have hu1 := Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst u.2)
    have hv1 := Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst v.2)
    have hu2 := Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.snd u.2)
    have hv2 := Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.snd v.2)
    simp only [rectGridGraph_adj, rectGridDist_def, SimpleGraph.induce_adj, gridGraphZ2_adj]
    change (((u.1.1 - (S.image Prod.fst).min' (hS.image Prod.fst)).toNat : ℤ) -
          ((v.1.1 - (S.image Prod.fst).min' (hS.image Prod.fst)).toNat : ℤ)).natAbs +
        (((u.1.2 - (S.image Prod.snd).min' (hS.image Prod.snd)).toNat : ℤ) -
          ((v.1.2 - (S.image Prod.snd).min' (hS.image Prod.snd)).toNat : ℤ)).natAbs = 1 ↔ _
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr hu1), Int.toNat_of_nonneg (sub_nonneg.mpr hv1),
      Int.toNat_of_nonneg (sub_nonneg.mpr hu2), Int.toNat_of_nonneg (sub_nonneg.mpr hv2)]
    rw [show u.1.1 - (S.image Prod.fst).min' (hS.image Prod.fst) -
        (v.1.1 - (S.image Prod.fst).min' (hS.image Prod.fst)) = u.1.1 - v.1.1 by omega,
      show u.1.2 - (S.image Prod.snd).min' (hS.image Prod.snd) -
        (v.1.2 - (S.image Prod.snd).min' (hS.image Prod.snd)) = u.1.2 - v.1.2 by omega]

/-- First coordinate evaluation of `Combinatorics.Grid.gridZ2FinsetToRectGridEmbedding`. -/
@[grind =] lemma gridZ2FinsetToRectGridEmbedding_apply_fst (S : Finset (ℤ × ℤ))
    (hS : S.Nonempty) (u : (S : Set (ℤ × ℤ))) :
    (gridZ2FinsetToRectGridEmbedding S hS u).1.val =
      (u.1.1 - (S.image Prod.fst).min' (hS.image Prod.fst)).toNat := rfl

/-- Second coordinate evaluation of `Combinatorics.Grid.gridZ2FinsetToRectGridEmbedding`. -/
@[grind =] lemma gridZ2FinsetToRectGridEmbedding_apply_snd (S : Finset (ℤ × ℤ))
    (hS : S.Nonempty) (u : (S : Set (ℤ × ℤ))) :
    (gridZ2FinsetToRectGridEmbedding S hS u).2.val =
      (u.1.2 - (S.image Prod.snd).min' (hS.image Prod.snd)).toNat := rfl

/-- The infinite planar grid graph `Combinatorics.Grid.gridGraphZ2` is Wagner-planar (it excludes
both $K_5$ and $K_{3,3}$ as graph minors). -/
theorem isWagnerPlanar_gridGraphZ2 : gridGraphZ2.IsWagnerPlanar := by
  by_contra hnp
  obtain ⟨S, hSfin, hSne, hSnp⟩ := SimpleGraph.exists_finite_not_isWagnerPlanar hnp
  classical
  let F := hSfin.toFinset
  have hFne : F.Nonempty := by obtain ⟨x, hx⟩ := hSne; exact ⟨x, hSfin.mem_toFinset.mpr hx⟩
  let iso : gridGraphZ2.induce S ≃g gridGraphZ2.induce (F : Set (ℤ × ℤ)) :=
    { toFun := fun u ↦ ⟨u.1, hSfin.mem_toFinset.mpr u.2⟩
      invFun := fun u ↦ ⟨u.1, hSfin.mem_toFinset.mp u.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  let emb := (gridZ2FinsetToRectGridEmbedding F hFne).comp iso.toEmbedding
  have hminor : SimpleGraph.IsMinor (gridGraphZ2.induce S) (rectGridGraph _ _) :=
    SimpleGraph.IsMinor.of_injective_of_adj emb.injective fun _ _ h ↦ emb.map_rel_iff.mpr h
  exact hSnp ((SimpleGraph.isWagnerPlanar_rectGridGraph _ _).of_isMinor hminor)

/-- The integer half-grid graph `Combinatorics.Grid.halfGridGraph` is Wagner-planar. -/
theorem isWagnerPlanar_halfGridGraph : halfGridGraph.IsWagnerPlanar :=
  isWagnerPlanar_gridGraphZ2.of_isMinor
    (SimpleGraph.IsMinor.of_injective_of_adj halfGridToZ2Embedding.injective
      fun _ _ h ↦ halfGridToZ2Embedding.map_rel_iff.mpr h)

/-- `Combinatorics.Grid.halfGridGraph` does not contain $K_5$ as a graph minor. -/
theorem not_isMinor_completeGraph_fin5_halfGridGraph :
    ¬ SimpleGraph.IsMinor (SimpleGraph.completeGraph (Fin 5)) halfGridGraph :=
  isWagnerPlanar_halfGridGraph.not_isMinor_completeGraph_fin5

/-- `Combinatorics.Grid.halfGridGraph` does not contain $K_{3,3}$ as a graph minor. -/
theorem not_isMinor_completeBipartiteGraph_fin3_halfGridGraph :
    ¬ SimpleGraph.IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) halfGridGraph :=
  isWagnerPlanar_halfGridGraph.not_isMinor_completeBipartiteGraph_fin3

end WagnerPlanarity

section CrossingParityAndArchSeparation

/-- Indicator testing whether the step from $a$ to $b$ in $\mathbb{Z}^2$ crosses the vertical
half-line $\{p_1 + \tfrac{1}{2}\} \times (p_2, \infty)$. -/
def stepCross (p a b : ℤ × ℤ) : Bool :=
  decide (((a.1 = p.1 ∧ b.1 = p.1 + 1) ∨ (a.1 = p.1 + 1 ∧ b.1 = p.1)) ∧
    a.2 = b.2 ∧ p.2 < a.2)

/-- Definitional unfolding of `Combinatorics.Grid.stepCross`. -/
lemma stepCross_def (p a b : ℤ × ℤ) : stepCross p a b =
    decide (((a.1 = p.1 ∧ b.1 = p.1 + 1) ∨ (a.1 = p.1 + 1 ∧ b.1 = p.1)) ∧
      a.2 = b.2 ∧ p.2 < a.2) := rfl

/-- Symmetry of `Combinatorics.Grid.stepCross` in its step endpoints. -/
lemma stepCross_comm (p a b : ℤ × ℤ) : stepCross p b a = stepCross p a b := by
  simp only [stepCross_def]; congr 1
  exact propext ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨by tauto, h2.symm, h2 ▸ h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨by tauto, h2.symm, h2 ▸ h3⟩⟩

/-- Modulo-$2$ crossing count of a walk $w$ in `Combinatorics.Grid.gridGraphZ2` across the
vertical half-line $\{p_1 + \tfrac{1}{2}\} \times (p_2, \infty)$. -/
def walkCross (p : ℤ × ℤ) : ∀ {u v : ℤ × ℤ}, gridGraphZ2.Walk u v → Bool
  | _, _, .nil => false
  | a, _, .cons (v := b) _ rest => xor (stepCross p a b) (walkCross p rest)

/-- `Combinatorics.Grid.walkCross` vanishes on the trivial walk. -/
@[simp, grind =] lemma walkCross_nil (p u : ℤ × ℤ) :
    walkCross p (.nil : gridGraphZ2.Walk u u) = false := rfl

/-- Step-cons recursion for `Combinatorics.Grid.walkCross`. -/
@[simp, grind =] lemma walkCross_cons (p : ℤ × ℤ) {a b c : ℤ × ℤ}
    (h : gridGraphZ2.Adj a b) (rest : gridGraphZ2.Walk b c) :
    walkCross p (.cons h rest) = xor (stepCross p a b) (walkCross p rest) := rfl

/-- Endpoint-transport invariance of `Combinatorics.Grid.walkCross`. -/
@[simp, grind =] lemma walkCross_copy (p : ℤ × ℤ) {u v u' v' : ℤ × ℤ}
    (w : gridGraphZ2.Walk u v) (hu : u = u') (hv : v = v') :
    walkCross p (w.copy hu hv) = walkCross p w := by subst hu hv; rfl

/-- Additivity (modulo $2$) of `Combinatorics.Grid.walkCross` under walk concatenation. -/
@[simp, grind =] lemma walkCross_append (p : ℤ × ℤ) {u v z : ℤ × ℤ}
    (w₁ : gridGraphZ2.Walk u v) (w₂ : gridGraphZ2.Walk v z) :
    walkCross p (w₁.append w₂) = xor (walkCross p w₁) (walkCross p w₂) := by
  induction w₁ with | nil => simp | cons _ _ ih => simp [ih]

/-- Step-concat recursion for `Combinatorics.Grid.walkCross`. -/
@[simp, grind =] lemma walkCross_concat (p : ℤ × ℤ) {u v w : ℤ × ℤ}
    (p₁ : gridGraphZ2.Walk u v) (h : gridGraphZ2.Adj v w) :
    walkCross p (p₁.concat h) = xor (walkCross p p₁) (stepCross p v w) := by
  rw [SimpleGraph.Walk.concat_eq_append, walkCross_append, walkCross_cons, walkCross_nil,
    Bool.xor_false]

/-- Reversing a walk preserves `Combinatorics.Grid.walkCross`. -/
@[simp, grind =] lemma walkCross_reverse (p : ℤ × ℤ) {u v : ℤ × ℤ}
    (w : gridGraphZ2.Walk u v) : walkCross p w.reverse = walkCross p w := by
  induction w with
  | nil => simp
  | @cons a b _ _ _ ih =>
    simp only [SimpleGraph.Walk.reverse_cons, walkCross_append, ih, walkCross_cons,
      walkCross_nil, Bool.false_xor, stepCross_comm, Bool.xor_comm]

private lemma stepCross_add_one_snd_eq {x y a b a2 b2 : ℤ}
    (ha : (a, a2) ≠ (x, y + 1)) (hb : (b, b2) ≠ (x, y + 1)) :
    stepCross (x, y) (a, a2) (b, b2) = stepCross (x, y + 1) (a, a2) (b, b2) := by
  simp only [stepCross_def]
  by_cases h1 : (a = x ∧ b = x + 1) ∨ (a = x + 1 ∧ b = x)
  · by_cases h2 : a2 = b2
    · subst h2
      have ha2 : a2 ≠ y + 1 := by
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact fun heq ↦ ha (Prod.ext rfl heq)
        · exact fun heq ↦ hb (Prod.ext rfl heq)
      have hlt : decide (y < a2) = decide (y + 1 < a2) :=
        decide_eq_decide.mpr ⟨fun hy ↦ by omega, fun hy ↦ by omega⟩
      simp [h1, hlt]
    · simp [h2]
  · simp [h1]

/-- **Vertical step invariance**: if a walk $w$ in `Combinatorics.Grid.gridGraphZ2` avoids
$(x, y + 1)$, then `Combinatorics.Grid.walkCross` $(x, y)$ $w$ equals
`Combinatorics.Grid.walkCross` $(x, y + 1)$ $w$. -/
theorem walkCross_add_one_snd_eq {x y : ℤ} {u v : ℤ × ℤ} (w : gridGraphZ2.Walk u v)
    (h : (x, y + 1) ∉ w.support) : walkCross (x, y) w = walkCross (x, y + 1) w := by
  induction w with
  | nil => rfl
  | @cons a b c _ rest ih =>
    have ha : a ≠ (x, y + 1) := fun heq ↦ h (heq ▸ SimpleGraph.Walk.start_mem_support _)
    have hb : b ≠ (x, y + 1) := fun heq ↦
      h (List.mem_cons_of_mem a (heq ▸ rest.start_mem_support))
    rw [walkCross_cons, walkCross_cons, ih fun hm ↦ h (List.mem_cons_of_mem a hm),
      stepCross_add_one_snd_eq ha hb]

private lemma walkCross_xor_eq_cut {f : ℤ × ℤ → Bool} {p₁ p₂ : ℤ × ℤ} :
    ∀ {u v : ℤ × ℤ} (w : gridGraphZ2.Walk u v),
      (∀ {a b}, gridGraphZ2.Adj a b → a ∈ w.support → b ∈ w.support →
        xor (stepCross p₁ a b) (stepCross p₂ a b) = xor (f a) (f b)) →
      xor (walkCross p₁ w) (walkCross p₂ w) = xor (f u) (f v)
  | u, _, .nil, _ => by simp
  | a, c, .cons (v := b) hadj rest, h => by
    have hstep := h hadj (SimpleGraph.Walk.start_mem_support _)
      (List.mem_cons_of_mem a rest.start_mem_support)
    have hrest := walkCross_xor_eq_cut rest fun hadj' ha hb ↦
      h hadj' (List.mem_cons_of_mem a ha) (List.mem_cons_of_mem a hb)
    simp only [walkCross_cons]
    have hbool : ∀ s₁ s₂ w₁ w₂ u v w : Bool, xor s₁ s₂ = xor u v →
        xor w₁ w₂ = xor v w → xor (xor s₁ w₁) (xor s₂ w₂) = xor u w := by decide
    exact hbool _ _ _ _ _ _ _ hstep hrest

private lemma stepCross_xor_add_one_fst {x y : ℤ} {a b : ℤ × ℤ} (hadj : gridGraphZ2.Adj a b)
    (ha : a ≠ (x + 1, y)) (hb : b ≠ (x + 1, y)) :
    xor (stepCross (x, y) a b) (stepCross (x + 1, y) a b) =
      xor (decide (a.1 = x + 1 ∧ y < a.2)) (decide (b.1 = x + 1 ∧ y < b.2)) := by
  rcases gridGraphZ2_adj_iff.mp hadj with ⟨h1, _⟩ | ⟨h2, h1⟩
  · have hs1 : stepCross (x, y) a b = false := by
      rw [stepCross_def, decide_eq_false_iff_not]; omega
    have hs2 : stepCross (x + 1, y) a b = false := by
      rw [stepCross_def, decide_eq_false_iff_not]; omega
    have ha' : ¬ (a.1 = x + 1 ∧ a.2 = y) := fun ⟨hax, hay⟩ ↦ ha (Prod.ext hax hay)
    have hb' : ¬ (b.1 = x + 1 ∧ b.2 = y) := fun ⟨hbx, hby⟩ ↦ hb (Prod.ext hbx hby)
    have hfa : decide (a.1 = x + 1 ∧ y < a.2) = decide (b.1 = x + 1 ∧ y < b.2) :=
      decide_eq_decide.mpr ⟨fun h ↦ by omega, fun h ↦ by omega⟩
    rw [hs1, hs2, hfa, Bool.xor_self, Bool.xor_self]
  · by_cases hy : y < b.2
    · by_cases ha1 : a.1 = x + 1 <;> by_cases hb1 : b.1 = x + 1 <;>
        simp [stepCross_def, h2, hy, ha1, hb1] <;> omega
    · simp [stepCross_def, h2, hy]

/-- **Horizontal step invariance**: for any closed walk $C$ in `Combinatorics.Grid.gridGraphZ2`
avoiding $(x + 1, y)$, `Combinatorics.Grid.walkCross` $(x, y)$ $C$ equals
`Combinatorics.Grid.walkCross` $(x + 1, y)$ $C$. -/
theorem walkCross_add_one_fst_eq {x y : ℤ} {u₀ : ℤ × ℤ} (C : gridGraphZ2.Walk u₀ u₀)
    (h : (x + 1, y) ∉ C.support) : walkCross (x, y) C = walkCross (x + 1, y) C := by
  have hxor := walkCross_xor_eq_cut
    (f := fun z ↦ decide (z.1 = x + 1 ∧ y < z.2)) (p₁ := (x, y)) (p₂ := (x + 1, y)) C
    fun hadj ha hb ↦
      stepCross_xor_add_one_fst hadj (fun heq ↦ h (heq ▸ ha)) (fun heq ↦ h (heq ▸ hb))
  cases h1 : walkCross (x, y) C <;> cases h2 : walkCross (x + 1, y) C <;> simp_all

/-- **Component invariance**: if a closed walk $C$ in `Combinatorics.Grid.gridGraphZ2` and a walk
$q$ from $p_1$ to $p_2$ have disjoint vertex supports, then
`Combinatorics.Grid.walkCross` $p_1$ $C =$ `Combinatorics.Grid.walkCross` $p_2$ $C$. -/
theorem walkCross_eq_of_disjoint_walk {u₀ p₁ p₂ : ℤ × ℤ} (C : gridGraphZ2.Walk u₀ u₀)
    (q : gridGraphZ2.Walk p₁ p₂) (hdisj : ∀ z ∈ q.support, z ∉ C.support) :
    walkCross p₁ C = walkCross p₂ C := by
  induction q with
  | nil => rfl
  | @cons a b c hadj rest ih =>
    have ha : a ∉ C.support := hdisj a (SimpleGraph.Walk.start_mem_support _)
    have hb : b ∉ C.support := hdisj b (List.mem_cons_of_mem a rest.start_mem_support)
    have hstep : walkCross a C = walkCross b C := by
      rcases gridGraphZ2_adj_iff.mp hadj with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
      · have hb' : (a.1, a.2 - 1) = b := Prod.ext h1 (by omega)
        have ha' : (a.1, a.2 - 1 + 1) ∉ C.support := by
          rwa [show (a.1, a.2 - 1 + 1) = a from Prod.ext rfl (by omega)]
        rw [show a = (a.1, a.2 - 1 + 1) from Prod.ext rfl (by omega),
          ← walkCross_add_one_snd_eq C ha', hb']
      · have hb' : (a.1, a.2 + 1) = b := Prod.ext h1 (by omega)
        exact (walkCross_add_one_snd_eq C (hb' ▸ hb)).trans (by rw [hb'])
      · have hb' : (a.1 - 1, a.2) = b := Prod.ext (by omega) h2
        have ha' : (a.1 - 1 + 1, a.2) ∉ C.support := by
          rwa [show (a.1 - 1 + 1, a.2) = a from Prod.ext (by omega) rfl]
        rw [show a = (a.1 - 1 + 1, a.2) from Prod.ext (by omega) rfl,
          ← walkCross_add_one_fst_eq C ha', hb']
      · have hb' : (a.1 + 1, a.2) = b := Prod.ext (by omega) h2
        exact (walkCross_add_one_fst_eq C (hb' ▸ hb)).trans (by rw [hb'])
    exact hstep.trans (ih fun z hz ↦ hdisj z (List.mem_cons_of_mem a hz))

/-- **Bounding-box vanishing**: if a walk $w$ in `Combinatorics.Grid.gridGraphZ2` lies strictly
to the left of $p_1$, strictly to the right of $p_1$, or at height at most $p_2$, then
`Combinatorics.Grid.walkCross` $p$ $w =$ `false`. -/
theorem walkCross_eq_false_of_outside {p u v : ℤ × ℤ} (w : gridGraphZ2.Walk u v)
    (hout : (∀ z ∈ w.support, z.1 < p.1) ∨ (∀ z ∈ w.support, p.1 < z.1) ∨
      (∀ z ∈ w.support, z.2 ≤ p.2)) : walkCross p w = false := by
  induction w with
  | nil => rfl
  | @cons a b c hadj rest ih =>
    have ha_mem : a ∈ (SimpleGraph.Walk.cons hadj rest).support :=
      SimpleGraph.Walk.start_mem_support _
    have hb_mem : b ∈ (SimpleGraph.Walk.cons hadj rest).support :=
      List.mem_cons_of_mem a rest.start_mem_support
    have hstep : stepCross p a b = false := by
      rw [stepCross_def, decide_eq_false_iff_not]
      rcases hout with hl | hr | hb
      · have := hl a ha_mem; have := hl b hb_mem; omega
      · have := hr a ha_mem; have := hr b hb_mem; omega
      · have := hb a ha_mem; omega
    have hout_rest : (∀ z ∈ rest.support, z.1 < p.1) ∨ (∀ z ∈ rest.support, p.1 < z.1) ∨
        (∀ z ∈ rest.support, z.2 ≤ p.2) := by
      rcases hout with hl | hr | hb
      · exact Or.inl fun z hz ↦ hl z (List.mem_cons_of_mem a hz)
      · exact Or.inr (Or.inl fun z hz ↦ hr z (List.mem_cons_of_mem a hz))
      · exact Or.inr (Or.inr fun z hz ↦ hb z (List.mem_cons_of_mem a hz))
    rw [walkCross_cons, hstep, ih hout_rest, Bool.false_xor]

private def z2HorizWalkLeft (b y : ℤ) : ∀ d : ℕ, gridGraphZ2.Walk (b, y) (b - (d : ℤ), y)
  | 0 => (.nil : gridGraphZ2.Walk (b, y) (b, y)).copy rfl (by simp)
  | d + 1 =>
    ((z2HorizWalkLeft b y d).concat (gridGraphZ2_adj_sub_one_fst (b - (d : ℤ)) y)).copy rfl
      (by push_cast; ring_nf)

private lemma mem_support_z2HorizWalkLeft {b y : ℤ} {d : ℕ} {z : ℤ × ℤ}
    (hz : z ∈ (z2HorizWalkLeft b y d).support) :
    z.2 = y ∧ b - (d : ℤ) ≤ z.1 ∧ z.1 ≤ b := by
  induction d with
  | zero =>
    simp only [z2HorizWalkLeft, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil,
      List.mem_singleton] at hz
    subst hz; exact ⟨rfl, by omega, le_rfl⟩
  | succ d ih =>
    simp only [z2HorizWalkLeft, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_concat,
      List.mem_append, List.mem_singleton] at hz
    rcases hz with hz' | rfl
    · obtain ⟨h1, _, h3⟩ := ih hz'; exact ⟨h1, by push_cast; omega, h3⟩
    · exact ⟨rfl, by push_cast; omega, by push_cast; omega⟩

private lemma walkCross_z2HorizWalkLeft_neg_two {x b : ℤ} (d : ℕ) :
    walkCross (x, -2) (z2HorizWalkLeft b (-1) d) = decide (b - (d : ℤ) ≤ x ∧ x < b) := by
  induction d with
  | zero =>
    simp only [z2HorizWalkLeft, walkCross_copy, walkCross_nil, Nat.cast_zero, sub_zero]
    symm; rw [decide_eq_false_iff_not]; omega
  | succ d ih =>
    simp only [z2HorizWalkLeft, walkCross_copy, walkCross_concat, ih]
    have hstep : stepCross (x, -2) (b - (d : ℤ), -1) (b - (d : ℤ) - 1, -1) =
        decide (b - (d : ℤ) - 1 = x) :=
      decide_eq_decide.mpr ⟨fun h ↦ by omega, fun h ↦ by omega⟩
    rw [hstep]
    have hP : ∀ P Q R : Prop, [Decidable P] → [Decidable Q] → [Decidable R] →
        (R ↔ ((P ∧ ¬ Q) ∨ (¬ P ∧ Q))) → xor (decide P) (decide Q) = decide R :=
      fun P Q R _ _ _ h ↦ by by_cases p : P <;> by_cases q : Q <;> simp [p, q, h]
    exact hP _ _ _ (by push_cast; omega)

private lemma walkCross_eq_cut_above {x y₀ : ℤ} :
    ∀ {u v : ℤ × ℤ} (w : gridGraphZ2.Walk u v), (∀ z ∈ w.support, y₀ < z.2) →
      walkCross (x, y₀) w = xor (decide (u.1 ≤ x)) (decide (v.1 ≤ x))
  | _, _, .nil, _ => by simp
  | a, c, .cons (v := b) hadj rest, h => by
    have hay := h a (SimpleGraph.Walk.start_mem_support _)
    have hrest := walkCross_eq_cut_above (x := x) rest fun z hz ↦
      h z (List.mem_cons_of_mem a hz)
    have hstep : stepCross (x, y₀) a b = xor (decide (a.1 ≤ x)) (decide (b.1 ≤ x)) := by
      rcases gridGraphZ2_adj_iff.mp hadj with ⟨h1, _⟩ | ⟨h2, h1⟩
      · rw [stepCross_def, decide_eq_false (by omega), h1, Bool.xor_self]
      · by_cases hax : a.1 ≤ x <;> by_cases hbx : b.1 ≤ x <;>
          simp [stepCross_def, h2, hax, hbx] <;> omega
    simp only [walkCross_cons, hstep, hrest]
    cases decide (a.1 ≤ x) <;> cases decide (b.1 ≤ x) <;> cases decide (c.1 ≤ x) <;> rfl

/-- **Arch separation in the integer half-grid**: if $P$ is a walk in
`Combinatorics.Grid.halfGridGraph` from $(a, 0)$ to $(b, 0)$ with $a < b$, and $x \in \mathbb{Z}$
satisfies $a \le x < b$ and $(x, 0) \notin P$, then no walk $q$ in
`Combinatorics.Grid.halfGridGraph` starting at $(x, 0)$ and avoiding $P$ can reach a vertex $w$
strictly to the right of $P$, strictly to the left of $P$, or strictly above $P$. -/
theorem halfGrid_arch_separates {a b x : ℤ} (hab : a < b) (hax : a ≤ x) (hxb : x < b)
    (P : halfGridGraph.Walk (a, 0) (b, 0)) (hxP : (x, 0) ∉ P.support)
    {w : ℤ × ℕ} (q : halfGridGraph.Walk (x, 0) w) (hq : ∀ z ∈ q.support, z ∉ P.support) :
    ¬ ((∀ z ∈ P.support, z.1 < w.1) ∨ (∀ z ∈ P.support, w.1 < z.1) ∨
      (∀ z ∈ P.support, z.2 < w.2)) := by
  let Pz : gridGraphZ2.Walk (a, 0) (b, 0) := (P.map halfGridToZ2Embedding.toHom).copy rfl rfl
  let d := (b - a).toNat
  have hba : b - (d : ℤ) = a := by dsimp only [d]; rw [Int.toNat_of_nonneg (by omega)]; omega
  let hwalk : gridGraphZ2.Walk (b, -1) (a, -1) := (z2HorizWalkLeft b (-1) d).copy rfl (by rw [hba])
  let B : gridGraphZ2.Walk (b, 0) (a, 0) :=
    SimpleGraph.Walk.cons (gridGraphZ2_adj_sub_one_snd b 0)
      (hwalk.concat (by rw [gridGraphZ2_adj]; omega))
  let C : gridGraphZ2.Walk (a, 0) (a, 0) := Pz.append B
  have hB_sup : ∀ z ∈ B.support,
      (z.2 = -1 ∧ a ≤ z.1 ∧ z.1 ≤ b) ∨ z = (b, 0) ∨ z = (a, 0) := by
    intro z hz
    simp only [B, SimpleGraph.Walk.support_cons, List.mem_cons, SimpleGraph.Walk.support_concat,
      List.mem_append, List.not_mem_nil, or_false, hwalk, SimpleGraph.Walk.support_copy] at hz
    rcases hz with rfl | h1 | rfl
    · exact Or.inr (Or.inl rfl)
    · obtain ⟨hz2, _, hz1r⟩ := mem_support_z2HorizWalkLeft h1
      exact Or.inl ⟨hz2, by omega, hz1r⟩
    · exact Or.inr (Or.inr rfl)
  have hPz_mem : ∀ {z}, z ∈ Pz.support →
      ∃ u ∈ P.support, halfGridToZ2Embedding u = z := by
    intro z hz
    have hsup : Pz.support = (P.map halfGridToZ2Embedding.toHom).support :=
      SimpleGraph.Walk.support_copy _ _ _
    rw [hsup, SimpleGraph.Walk.support_map] at hz; exact List.mem_map.mp hz
  have hC_neg2 : walkCross (x, -2) C = false := by
    rw [walkCross_eq_cut_above C fun z hz ↦ ?_, Bool.xor_self]
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hz with hP | hB
    · obtain ⟨u, _, rfl⟩ := hPz_mem hP; simp only [halfGridToZ2Embedding_apply]; omega
    · rcases hB_sup z hB with ⟨hz2, -⟩ | rfl | rfl <;> omega
  have hB_neg2 : walkCross (x, -2) B = true := by
    have hs1 : stepCross (x, -2) (b, 0) (b, 0 - 1) = false := by simp [stepCross_def]
    have hs2 : stepCross (x, -2) (a, -1) (a, 0) = false := by simp [stepCross_def]
    simp only [B, hwalk, walkCross_cons, walkCross_concat, walkCross_copy,
      walkCross_z2HorizWalkLeft_neg_two, hs1, hs2, Bool.false_xor, Bool.xor_false]
    exact decide_eq_true (by omega : b - (d : ℤ) ≤ x ∧ x < b)
  have hB_zero : walkCross (x, 0) B = false :=
    walkCross_eq_false_of_outside B (Or.inr (Or.inr fun z hz ↦ by
      rcases hB_sup z hz with ⟨hz2, -⟩ | rfl | rfl <;> omega))
  have hPz_eq : walkCross (x, -2) Pz = walkCross (x, 0) Pz := by
    have h1 : (x, -1) ∉ Pz.support := fun hm ↦ by
      obtain ⟨u, _, hu⟩ := hPz_mem hm; have := congrArg Prod.snd hu; simp at this
    have h2 : (x, 0) ∉ Pz.support := fun hm ↦ by
      obtain ⟨u, huP, hu⟩ := hPz_mem hm
      exact hxP ((halfGridToZ2Embedding.injective hu : u = (x, 0)) ▸ huP)
    exact (walkCross_add_one_snd_eq Pz (x := x) (y := -2) (by simpa using h1)).trans
      (by simpa using walkCross_add_one_snd_eq Pz (x := x) (y := -1) (by simpa using h2))
  have hPz_true : walkCross (x, 0) Pz = true := by
    have hC_app : walkCross (x, -2) C = xor (walkCross (x, -2) Pz) (walkCross (x, -2) B) :=
      walkCross_append (x, -2) Pz B
    rw [hC_neg2, hPz_eq, hB_neg2] at hC_app
    by_contra h; rw [Bool.eq_false_iff.mpr h] at hC_app; cases hC_app
  have hqz_disj : ∀ z ∈ (q.map halfGridToZ2Embedding.toHom).support, z ∉ C.support := by
    intro z hz hzC
    rw [SimpleGraph.Walk.support_map] at hz; obtain ⟨u, huq, rfl⟩ := List.mem_map.mp hz
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hzC with hP | hB
    · obtain ⟨u', hu'P, heq⟩ := hPz_mem hP
      exact hq u huq ((halfGridToZ2Embedding.injective heq) ▸ hu'P)
    · rcases hB_sup (halfGridToZ2Embedding u) hB with ⟨hz2, -⟩ | heq | heq
      · simp only [halfGridToZ2Embedding_apply] at hz2; omega
      · exact hq u huq ((halfGridToZ2Embedding.injective heq : u = (b, 0)) ▸ P.end_mem_support)
      · exact hq u huq ((halfGridToZ2Embedding.injective heq : u = (a, 0)) ▸ P.start_mem_support)
  have hC_zero : walkCross (x, 0) C = true := by
    rw [show C = Pz.append B from rfl, walkCross_append, hPz_true, hB_zero]; rfl
  have hC_w := (walkCross_eq_of_disjoint_walk C (q.map halfGridToZ2Embedding.toHom)
    hqz_disj).symm.trans hC_zero
  intro hout
  have hC_false : walkCross (w.1, (w.2 : ℤ)) C = false := by
    refine walkCross_eq_false_of_outside C ?_
    rcases hout with hr | hl | ha
    · refine Or.inl fun z hz ↦ ?_
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hz with hP | hB
      · obtain ⟨u, huP, rfl⟩ := hPz_mem hP; exact hr u huP
      · have := hr _ P.start_mem_support; have := hr _ P.end_mem_support
        rcases hB_sup z hB with ⟨-, _, _⟩ | rfl | rfl <;> omega
    · refine Or.inr (Or.inl fun z hz ↦ ?_)
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hz with hP | hB
      · obtain ⟨u, huP, rfl⟩ := hPz_mem hP; exact hl u huP
      · have := hl _ P.start_mem_support; have := hl _ P.end_mem_support
        rcases hB_sup z hB with ⟨-, _, _⟩ | rfl | rfl <;> omega
    · refine Or.inr (Or.inr fun z hz ↦ ?_)
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hz with hP | hB
      · obtain ⟨u, huP, rfl⟩ := hPz_mem hP
        have := ha u huP; simp only [halfGridToZ2Embedding_apply]; omega
      · rcases hB_sup z hB with ⟨hz2, -⟩ | rfl | rfl <;> omega
  change walkCross (w.1, (w.2 : ℤ)) C = true at hC_w
  rw [hC_w] at hC_false; exact Bool.false_ne_true hC_false.symm

private def rayPrefixWalk {V : Type*} {G : SimpleGraph V} (r : G.Ray) :
    ∀ n : ℕ, G.Walk (r.1 0) (r.1 n)
  | 0 => .nil
  | n + 1 => (rayPrefixWalk r n).concat (r.adj n)

private lemma mem_support_rayPrefixWalk {V : Type*} {G : SimpleGraph V} (r : G.Ray)
    {n : ℕ} {z : V} (hz : z ∈ (rayPrefixWalk r n).support) : z ∈ Set.range r.1 := by
  induction n with
  | zero =>
    simp only [rayPrefixWalk, SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    exact ⟨0, hz.symm⟩
  | succ n ih =>
    simp only [rayPrefixWalk, SimpleGraph.Walk.support_concat, List.mem_append,
      List.mem_singleton] at hz
    rcases hz with hz' | rfl
    · exact ih hz'
    · exact ⟨n + 1, rfl⟩

/-- **Infinite disjoint arches block every ray**: given pairwise vertex-disjoint walks
$P_k$ in `Combinatorics.Grid.halfGridGraph` from $(a_k, 0)$ to $(b_k, 0)$ with $a_k < 0 \le b_k$,
no ray in `Combinatorics.Grid.halfGridGraph` can be disjoint from $\bigcup_k V(P_k)$. -/
theorem halfGrid_not_exists_ray_disjoint_arches {a b : ℕ → ℤ}
    (ha : ∀ k, a k < 0) (hb : ∀ k, 0 ≤ b k) (P : ∀ k, halfGridGraph.Walk (a k, 0) (b k, 0))
    (hdisj : Pairwise fun i j ↦ Disjoint {v | v ∈ (P i).support} {v | v ∈ (P j).support}) :
    ¬ ∃ r : halfGridGraph.Ray,
      Disjoint (Set.range r.1) (⋃ k : ℕ, {v | v ∈ (P k).support}) := by
  rintro ⟨r, hr⟩; classical
  have hainj : Function.Injective a := fun i j hij ↦ by
    by_contra hne; exact Set.disjoint_left.mp (hdisj hne) (P i).start_mem_support
      (by rw [hij]; exact (P j).start_mem_support)
  have hbinj : Function.Injective b := fun i j hij ↦ by
    by_contra hne; exact Set.disjoint_left.mp (hdisj hne) (P i).end_mem_support
      (by rw [hij]; exact (P j).end_mem_support)
  let x₀ := (r.1 0).1; let y₀ := (r.1 0).2
  let F : Set (ℤ × ℕ) := {v | v.1 = x₀ ∧ v.2 ≤ y₀}
  have hFfin : F.Finite := (Finset.finite_toSet ({x₀} ×ˢ Finset.range (y₀ + 1))).subset
    fun v hv ↦ by
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_singleton, Finset.mem_range]
      exact ⟨hv.1, Nat.lt_succ_of_le hv.2⟩
  have hSFfin : {k | ∃ v ∈ F, v ∈ (P k).support}.Finite := by
    have : Finite F := hFfin.to_subtype
    refine (Set.finite_iUnion fun v : F ↦
        Set.Subsingleton.finite (s := {k | v.1 ∈ (P k).support}) fun i hi j hj ↦ by
      by_contra hne; exact Set.disjoint_left.mp (hdisj hne) hi hj).subset ?_
    rintro k ⟨v, hvF, hvP⟩; exact Set.mem_iUnion.mpr ⟨⟨v, hvF⟩, hvP⟩
  have hAfin : {k : ℕ | x₀ < a k}.Finite :=
    ((Finset.finite_toSet (Finset.Ioo x₀ 0)).preimage hainj.injOn).subset fun k hk ↦ by
      simpa using ⟨hk, ha k⟩
  have hBfin : {k : ℕ | b k ≤ x₀}.Finite :=
    ((Finset.finite_toSet (Finset.Icc 0 x₀)).preimage hbinj.injOn).subset fun k hk ↦ by
      simpa using ⟨hb k, hk⟩
  obtain ⟨k, hkBad⟩ :=
    (Set.Infinite.sdiff Set.infinite_univ ((hSFfin.union hAfin).union hBfin)).nonempty
  have hax₀ : a k ≤ x₀ := not_lt.mp fun h ↦ hkBad.2 (Or.inl (Or.inr h))
  have hx₀b : x₀ < b k := not_le.mp fun h ↦ hkBad.2 (Or.inr h)
  have hF_avoid : ∀ v ∈ F, v ∉ (P k).support :=
    fun v hvF hvP ↦ hkBad.2 (Or.inl (Or.inl ⟨v, hvF, hvP⟩))
  let M : ℕ := (P k).support.toFinset.sup fun v ↦ max v.1.natAbs v.2
  let Sbox : Set (ℤ × ℕ) := {w | ¬ ((∀ z ∈ (P k).support, z.1 < w.1) ∨
    (∀ z ∈ (P k).support, w.1 < z.1) ∨ (∀ z ∈ (P k).support, z.2 < w.2))}
  have hSbox_fin : Sbox.Finite := by
    refine (Finset.finite_toSet (Finset.Icc (-(M : ℤ)) M ×ˢ Finset.range (M + 1))).subset
      fun w hw ↦ ?_
    simp only [Sbox, Set.mem_ofPred_eq, not_or, not_forall, not_lt] at hw
    rcases hw with ⟨⟨z₁, hz₁, _⟩, ⟨z₂, hz₂, _⟩, ⟨z₃, hz₃, _⟩⟩
    have hbnd : ∀ z ∈ (P k).support, max z.1.natAbs z.2 ≤ M := fun z hz ↦
      Finset.le_sup (f := fun v : ℤ × ℕ ↦ max v.1.natAbs v.2) (List.mem_toFinset.mpr hz)
    have h1 := hbnd z₁ hz₁; have h2 := hbnd z₂ hz₂; have h3 := hbnd z₃ hz₃
    simp only [Finset.coe_product, Finset.coe_Icc, Finset.coe_range, Set.mem_prod, Set.mem_Icc,
      Set.mem_Iio]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  obtain ⟨N, hN⟩ := r.eventually_notMem_of_finite hSbox_fin
  let qN : halfGridGraph.Walk (x₀, 0) (r.1 N) :=
    ((halfGridVertWalk x₀ 0 y₀).copy rfl (Prod.ext rfl rfl)).append (rayPrefixWalk r N)
  have hqN_avoid : ∀ z ∈ qN.support, z ∉ (P k).support := fun z hz ↦ by
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hz with h0 | hR
    · rw [SimpleGraph.Walk.support_copy] at h0
      obtain ⟨hz1, _, hz2⟩ := mem_support_halfGridVertWalk h0
      exact hF_avoid z ⟨hz1, by omega⟩
    · exact fun h ↦ Set.disjoint_left.mp hr (mem_support_rayPrefixWalk r hR)
        (Set.mem_iUnion.mpr ⟨k, h⟩)
  exact hN N le_rfl (halfGrid_arch_separates (by omega) hax₀ hx₀b (P k)
    (hF_avoid (x₀, 0) ⟨rfl, Nat.zero_le y₀⟩) qN hqN_avoid)

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- Horizontal ray at height $k \in \mathbb{N}$ in `Combinatorics.Grid.halfGridGraph`. -/
def halfGridHorizRay (k : ℕ) : halfGridGraph.Ray :=
  ⟨fun n ↦ ((n : ℤ), k), fun _ _ h ↦ Nat.cast_injective (Prod.mk.inj h).1,
    fun n ↦ by rw [halfGridGraph_adj]; push_cast; omega⟩

/-- The family of horizontal rays `Combinatorics.Grid.halfGridHorizRay` is pairwise
vertex-disjoint, witnessing infinitely many disjoint rays in `Combinatorics.Grid.halfGridGraph`. -/
theorem pairwise_disjoint_halfGridHorizRay :
    Pairwise fun i j ↦
      Disjoint (Set.range (halfGridHorizRay i).1) (Set.range (halfGridHorizRay j).1) := by
  intro i j hij; rw [Set.disjoint_left]
  rintro _ ⟨n, rfl⟩ ⟨m, hm⟩; exact hij (congrArg Prod.snd hm.symm)

/-- Explicit concentric arch walk in `Combinatorics.Grid.halfGridGraph` from $(-(k + 1), 0)$ to
$(k, 0)$ passing over height $k + 1$. -/
def halfGridArchWalk (k : ℕ) : halfGridGraph.Walk (-(k + 1 : ℤ), 0) ((k : ℤ), 0) :=
  (halfGridVertWalk (-(k + 1 : ℤ)) 0 (k + 1)).append
    ((halfGridHorizWalk (-(k + 1 : ℤ)) (k : ℤ) (k + 1)).append
      (halfGridVertWalk (k : ℤ) (k + 1) 0))

private def archShell (v : ℤ × ℕ) : ℕ :=
  max (if 0 ≤ v.1 then v.1.natAbs + 1 else v.1.natAbs) v.2

private lemma archShell_halfGridArchWalk {k : ℕ} {v : ℤ × ℕ}
    (hv : v ∈ (halfGridArchWalk k).support) : archShell v = k + 1 := by
  simp only [halfGridArchWalk] at hv
  rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hv with hL | hTR
  · obtain ⟨h1, _, _⟩ := mem_support_halfGridVertWalk hL
    simp only [archShell, h1, show ¬ (0 : ℤ) ≤ -(k + 1 : ℤ) by omega, ↓reduceIte,
      show (-(k + 1 : ℤ)).natAbs = k + 1 by omega]; exact max_eq_left (by omega)
  · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hTR with hT | hR
    · obtain ⟨h2, h1l, h1r⟩ := mem_support_halfGridHorizWalk hT
      rw [min_eq_left (by omega : -(k + 1 : ℤ) ≤ (k : ℤ))] at h1l
      rw [max_eq_right (by omega : -(k + 1 : ℤ) ≤ (k : ℤ))] at h1r
      by_cases hnonneg : 0 ≤ v.1 <;> simp only [archShell, h2, hnonneg, ↓reduceIte] <;>
        exact max_eq_right (by omega)
    · obtain ⟨h1, _, _⟩ := mem_support_halfGridVertWalk hR
      simp only [archShell, h1, Int.natCast_nonneg k, ↓reduceIte, Int.natAbs_natCast]
      exact max_eq_left (by omega)

/-- The concentric arch walks `Combinatorics.Grid.halfGridArchWalk` are pairwise vertex-disjoint. -/
theorem pairwise_disjoint_halfGridArchWalk :
    Pairwise fun i j ↦
      Disjoint {v | v ∈ (halfGridArchWalk i).support}
        {v | v ∈ (halfGridArchWalk j).support} := by
  intro i j hij; rw [Set.disjoint_left]; intro v hvi hvj
  have := archShell_halfGridArchWalk hvi; have := archShell_halfGridArchWalk hvj; omega

/-- Sharpness witness: removing the concentric arches `Combinatorics.Grid.halfGridArchWalk` leaves
`Combinatorics.Grid.halfGridGraph` without any ray. -/
theorem not_exists_ray_disjoint_halfGridArchWalk :
    ¬ ∃ r : halfGridGraph.Ray,
      Disjoint (Set.range r.1) (⋃ k : ℕ, {v | v ∈ (halfGridArchWalk k).support}) :=
  halfGrid_not_exists_ray_disjoint_arches (fun k ↦ by omega) (fun k ↦ Int.natCast_nonneg k)
    halfGridArchWalk pairwise_disjoint_halfGridArchWalk

end CrossingParityAndArchSeparation

end Combinatorics.Grid
