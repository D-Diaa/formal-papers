module

public import PaperLib.Combinatorics.Grid.IntLattice

/-!
# Moore Neighbor Lattice Graph and Finite Exterior Vertex Boundaries

This module defines the $d$-dimensional Moore neighbor integer lattice graph
`SimpleGraph.mooreLatticeGraph` on $\mathbb{Z}^d$ (`Fin d → ℤ`), in which two lattice points are
adjacent if and only if their $\ell_\infty$ distance equals $1$, along with its explicit
$(3^d - 1)$-element neighbor finsets `SimpleGraph.mooreLatticeNeighbors`, degree regularity,
lattice translation and inversion automorphisms, connectedness for $d \ge 1$, comparison with the
nearest-neighbor graph `SimpleGraph.intLatticeGraph`, and the exterior vertex boundary
`SimpleGraph.finsetExteriorBoundary` of a finite vertex subset in a locally finite simple graph.

## Main declarations

- `SimpleGraph.mooreLatticeGraph`, `SimpleGraph.mooreLatticeNeighbors`,
  `SimpleGraph.card_mooreLatticeNeighbors`, `SimpleGraph.mooreLatticeGraph_degree`,
  `SimpleGraph.isRegularOfDegree_mooreLatticeGraph`: the Moore neighbor graph on $\mathbb{Z}^d$,
  its $(3^d - 1)$-element neighbor finset, and its regularity.
- `SimpleGraph.mooreLatticeTranslateIso`, `SimpleGraph.mooreLatticeNegIso`: lattice translation
  and central inversion graph automorphisms of `SimpleGraph.mooreLatticeGraph`.
- `SimpleGraph.connected_mooreLatticeGraph`, `SimpleGraph.intLatticeGraph_le_mooreLatticeGraph`,
  `SimpleGraph.mooreLatticeGraph_one_eq_intLatticeGraph`: connectedness of the Moore lattice graph
  for $d \ge 1$ and comparison with `SimpleGraph.intLatticeGraph`.
- `SimpleGraph.finsetExteriorBoundary`, `SimpleGraph.mem_finsetExteriorBoundary`,
  `SimpleGraph.finsetExteriorBoundary_singleton`: exterior vertex neighborhood of a finite vertex
  set in a simple graph equipped with explicit neighbor finsets.
-/

@[expose] public section

open Combinatorics.Grid

namespace SimpleGraph

section MooreLatticeGraph

/-- The $d$-dimensional Moore neighbor integer lattice graph on $\mathbb{Z}^d$ (`Fin d → ℤ`),
in which two lattice points $x, y$ are adjacent if and only if
`Combinatorics.Grid.intLInfDist` $x\;y = 1$. -/
def mooreLatticeGraph (d : ℕ) : SimpleGraph (Fin d → ℤ) where
  Adj x y := intLInfDist x y = 1
  symm.symm _ _ h := by rw [intLInfDist_comm]; exact h
  loopless.irrefl _ h := by simp at h

/-- Definitional unfolding of `SimpleGraph.mooreLatticeGraph`. -/
lemma mooreLatticeGraph_def (d : ℕ) :
    mooreLatticeGraph d =
      { Adj := fun x y ↦ intLInfDist x y = 1
        symm.symm := fun _ _ h ↦ by rw [intLInfDist_comm]; exact h
        loopless.irrefl := fun _ h ↦ by simp at h } := rfl

/-- Adjacency in `SimpleGraph.mooreLatticeGraph` is unit $\ell_\infty$ distance. -/
@[simp, grind =]
lemma mooreLatticeGraph_adj {d : ℕ} {x y : Fin d → ℤ} :
    (mooreLatticeGraph d).Adj x y ↔ intLInfDist x y = 1 := Iff.rfl

/-- Decidable adjacency relation on `SimpleGraph.mooreLatticeGraph`. -/
instance instDecidableRelMooreLatticeGraphAdj (d : ℕ) :
    DecidableRel (mooreLatticeGraph d).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (intLInfDist x y = 1))

/-- The explicit $(3^d - 1)$-element `Finset` of Moore neighbors
$\{y \in \mathbb{Z}^d \mid \|x - y\|_\infty = 1\}$ of $x \in \mathbb{Z}^d$. -/
def mooreLatticeNeighbors {d : ℕ} (x : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  intLInfSphere x 1

/-- Definitional unfolding of `SimpleGraph.mooreLatticeNeighbors`. -/
lemma mooreLatticeNeighbors_def {d : ℕ} (x : Fin d → ℤ) :
    mooreLatticeNeighbors x = intLInfSphere x 1 := rfl

/-- A lattice point $y$ belongs to `SimpleGraph.mooreLatticeNeighbors` $x$ if and only if $x$ and
$y$ are adjacent in `SimpleGraph.mooreLatticeGraph`. -/
@[simp, grind =]
lemma mem_mooreLatticeNeighbors {d : ℕ} {x y : Fin d → ℤ} :
    y ∈ mooreLatticeNeighbors x ↔ (mooreLatticeGraph d).Adj x y := by
  rw [mooreLatticeNeighbors_def, mem_intLInfSphere, mooreLatticeGraph_adj]

/-- Every lattice point $x \in \mathbb{Z}^d$ has $3^d - 1$ Moore neighbors. -/
@[simp, grind =]
lemma card_mooreLatticeNeighbors {d : ℕ} (x : Fin d → ℤ) :
    (mooreLatticeNeighbors x).card = 3 ^ d - 1 := by
  have hdisj : Disjoint (intLInfSphere x 1) {x} := by
    rw [Finset.disjoint_singleton_right, mem_intLInfSphere, intLInfDist_self]
    exact zero_ne_one
  have hunion : intLInfSphere x 1 ∪ {x} = intLInfBall x 1 := by
    ext y
    simp only [Finset.mem_union, mem_intLInfSphere, Finset.mem_singleton, mem_intLInfBall]
    constructor
    · rintro (h | rfl)
      · exact h.le
      · simp
    · intro h
      rcases Nat.eq_or_lt_of_le h with h1 | h0
      · exact Or.inl h1
      · right
        rw [Nat.lt_one_iff, intLInfDist_eq_zero_iff] at h0
        exact h0.symm
  have hball : (intLInfBall x 1).card = 3 ^ d := by
    rw [intLInfBall_def, Fintype.card_piFinset]
    have hcoord : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        (Finset.Icc (x i - (1 : ℕ)) (x i + (1 : ℕ))).card = 3 := by
      intro i _
      rw [Int.card_Icc]
      omega
    rw [Finset.prod_congr rfl hcoord, Finset.prod_const, Finset.card_fin]
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, hball, Finset.card_singleton] at hsum
  rw [mooreLatticeNeighbors_def]
  omega

/-- Every vertex in `SimpleGraph.mooreLatticeGraph` has a finite neighbor set enumerated by
`SimpleGraph.mooreLatticeNeighbors`. -/
instance instFintypeMooreLatticeGraphNeighborSet (d : ℕ) (x : Fin d → ℤ) :
    Fintype ((mooreLatticeGraph d).neighborSet x) :=
  Fintype.ofFinset (mooreLatticeNeighbors x) fun _ ↦ mem_mooreLatticeNeighbors

/-- The `neighborFinset` of $x$ in `SimpleGraph.mooreLatticeGraph` equals
`SimpleGraph.mooreLatticeNeighbors` $x$. -/
@[simp]
lemma mooreLatticeGraph_neighborFinset {d : ℕ} (x : Fin d → ℤ) :
    (mooreLatticeGraph d).neighborFinset x = mooreLatticeNeighbors x := by
  ext y; simp only [mem_neighborFinset, mem_mooreLatticeNeighbors]

/-- Every lattice point in $\mathbb{Z}^d$ has degree $3^d - 1$ in
`SimpleGraph.mooreLatticeGraph`. -/
@[simp]
theorem mooreLatticeGraph_degree {d : ℕ} (x : Fin d → ℤ) :
    (mooreLatticeGraph d).degree x = 3 ^ d - 1 := by
  rw [← card_neighborFinset_eq_degree, mooreLatticeGraph_neighborFinset,
    card_mooreLatticeNeighbors]

/-- The $d$-dimensional Moore lattice graph `SimpleGraph.mooreLatticeGraph` is regular of degree
$3^d - 1$. -/
theorem isRegularOfDegree_mooreLatticeGraph (d : ℕ) :
    (mooreLatticeGraph d).IsRegularOfDegree (3 ^ d - 1) :=
  fun x ↦ mooreLatticeGraph_degree x

end MooreLatticeGraph

section MooreLatticeIsoAndConnected

/-- Translation by $t \in \mathbb{Z}^d$ is a graph automorphism of
`SimpleGraph.mooreLatticeGraph` $d$. -/
def mooreLatticeTranslateIso {d : ℕ} (t : Fin d → ℤ) :
    mooreLatticeGraph d ≃g mooreLatticeGraph d where
  toEquiv := Equiv.addLeft t
  map_rel_iff' := by simp

/-- Forward application of `SimpleGraph.mooreLatticeTranslateIso`. -/
@[simp, grind =]
lemma mooreLatticeTranslateIso_apply {d : ℕ} (t x : Fin d → ℤ) :
    mooreLatticeTranslateIso t x = t + x := rfl

/-- Inverse application of `SimpleGraph.mooreLatticeTranslateIso`. -/
@[simp, grind =]
lemma mooreLatticeTranslateIso_symm_apply {d : ℕ} (t x : Fin d → ℤ) :
    (mooreLatticeTranslateIso t).symm x = -t + x := rfl

/-- Central inversion $x \mapsto -x$ is a graph automorphism of
`SimpleGraph.mooreLatticeGraph` $d$. -/
def mooreLatticeNegIso (d : ℕ) : mooreLatticeGraph d ≃g mooreLatticeGraph d where
  toEquiv := Equiv.neg (Fin d → ℤ)
  map_rel_iff' := by simp

/-- Forward application of `SimpleGraph.mooreLatticeNegIso`. -/
@[simp, grind =]
lemma mooreLatticeNegIso_apply (d : ℕ) (x : Fin d → ℤ) :
    mooreLatticeNegIso d x = -x := rfl

/-- Inverse application of `SimpleGraph.mooreLatticeNegIso`. -/
@[simp, grind =]
lemma mooreLatticeNegIso_symm_apply (d : ℕ) (x : Fin d → ℤ) :
    (mooreLatticeNegIso d).symm x = -x := rfl

/-- Every nearest-neighbor edge in `SimpleGraph.intLatticeGraph` $d$ is also an edge in
`SimpleGraph.mooreLatticeGraph` $d$. -/
theorem intLatticeGraph_le_mooreLatticeGraph (d : ℕ) :
    intLatticeGraph d ≤ mooreLatticeGraph d := by
  intro x y hadj
  rw [intLatticeGraph_adj_iff_intL1Dist_eq_one] at hadj
  rw [mooreLatticeGraph_adj]
  have hle : intLInfDist x y ≤ 1 := hadj ▸ intLInfDist_le_intL1Dist x y
  have hne : intLInfDist x y ≠ 0 := by
    intro h0
    rw [intLInfDist_eq_zero_iff] at h0
    subst h0
    simp at hadj
  omega

/-- In dimension $d = 1$, `SimpleGraph.mooreLatticeGraph` $1$ coincides with
`SimpleGraph.intLatticeGraph` $1$. -/
theorem mooreLatticeGraph_one_eq_intLatticeGraph :
    mooreLatticeGraph 1 = intLatticeGraph 1 := by
  refine le_antisymm ?_ (intLatticeGraph_le_mooreLatticeGraph 1)
  intro x y hadj
  rw [mooreLatticeGraph_adj] at hadj
  rw [intLatticeGraph_adj_iff_intL1Dist_eq_one]
  have hle : intL1Dist x y ≤ 1 := by
    have := intL1Dist_le_mul_intLInfDist x y
    omega
  have hne : intL1Dist x y ≠ 0 := by
    intro h0
    rw [intL1Dist_eq_zero_iff] at h0
    subst h0
    simp at hadj
  omega

/-- For every dimension $d \ge 1$, `SimpleGraph.mooreLatticeGraph` $d$ is connected. -/
theorem connected_mooreLatticeGraph (d : ℕ) :
    (mooreLatticeGraph d).Connected :=
  (connected_intLatticeGraph d).mono (intLatticeGraph_le_mooreLatticeGraph d)

end MooreLatticeIsoAndConnected

section FinsetExteriorBoundary

/-- The exterior vertex boundary $\mathcal{N}_G(D) = \{y \in V \setminus D \mid \exists x \in D,\;
G.\mathrm{Adj}\;x\;y\}$ of a finite vertex set $D : \mathrm{Finset}\;V$, computed via an explicit
neighbor finset map $N : V \to \mathrm{Finset}\;V$. -/
def finsetExteriorBoundary {V : Type*} [DecidableEq V]
    (N : V → Finset V) (D : Finset V) : Finset V :=
  (D.biUnion N) \ D

/-- Definitional unfolding of `SimpleGraph.finsetExteriorBoundary`. -/
lemma finsetExteriorBoundary_def {V : Type*} [DecidableEq V]
    (N : V → Finset V) (D : Finset V) :
    finsetExteriorBoundary N D = (D.biUnion N) \ D := rfl

/-- Membership characterization for `SimpleGraph.finsetExteriorBoundary`: when $N\;x$ enumerates
the neighbors of $x$ in $G$, $y \in \mathcal{N}_G(D)$ if and only if $y \notin D$ and $y$ is
adjacent in $G$ to some $x \in D$. -/
lemma mem_finsetExteriorBoundary {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {N : V → Finset V} (hN : ∀ x y, y ∈ N x ↔ G.Adj x y)
    {D : Finset V} {y : V} :
    y ∈ finsetExteriorBoundary N D ↔ y ∉ D ∧ ∃ x ∈ D, G.Adj x y := by
  simp only [finsetExteriorBoundary_def, Finset.mem_sdiff, Finset.mem_biUnion, hN]
  tauto

/-- A finite vertex set $D$ and its exterior boundary `SimpleGraph.finsetExteriorBoundary` $N\;D$
are disjoint. -/
lemma disjoint_finsetExteriorBoundary {V : Type*} [DecidableEq V]
    (N : V → Finset V) (D : Finset V) :
    Disjoint D (finsetExteriorBoundary N D) :=
  Finset.disjoint_sdiff

/-- When $G$ is irreflexive and $N\;x$ enumerates the neighbors of $x$ in $G$, the exterior
boundary of a singleton $\{x\}$ is $N\;x$. -/
lemma finsetExteriorBoundary_singleton {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {N : V → Finset V} (hN : ∀ x y, y ∈ N x ↔ G.Adj x y) (x : V) :
    finsetExteriorBoundary N {x} = N x := by
  ext y
  rw [mem_finsetExteriorBoundary hN]
  simp only [Finset.mem_singleton, exists_eq_left]
  exact ⟨fun h ↦ (hN x y).mpr h.2,
    fun hy ↦ ⟨by rintro rfl; exact G.loopless.irrefl _ ((hN _ _).mp hy), (hN x y).mp hy⟩⟩

/-- Graph isomorphisms commute with `SimpleGraph.finsetExteriorBoundary`. -/
lemma finsetExteriorBoundary_map_iso {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {N_G : V → Finset V} {N_H : W → Finset W}
    (hNG : ∀ x y, y ∈ N_G x ↔ G.Adj x y) (hNH : ∀ u v, v ∈ N_H u ↔ H.Adj u v)
    (D : Finset V) :
    finsetExteriorBoundary N_H (D.map φ.toEquiv.toEmbedding) =
      (finsetExteriorBoundary N_G D).map φ.toEquiv.toEmbedding := by
  ext w
  obtain ⟨y, rfl⟩ := φ.surjective w
  rw [mem_finsetExteriorBoundary hNH, Finset.mem_map, Equiv.coe_toEmbedding,
    Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨hyD, u, huD, hadj⟩
    obtain ⟨x, rfl⟩ := φ.surjective u
    refine ⟨y, (mem_finsetExteriorBoundary hNG).mpr ⟨fun hy ↦ hyD ⟨y, hy, rfl⟩, x, ?_, ?_⟩, rfl⟩
    · rcases Finset.mem_map.mp huD with ⟨x', hx', hxx'⟩
      exact φ.injective hxx' ▸ hx'
    · exact φ.map_rel_iff.mp hadj
  · rintro ⟨y', hy', hyy'⟩
    have hy_eq : y' = y := φ.injective hyy'
    subst hy_eq
    obtain ⟨hyD, x, hxD, hadj⟩ := (mem_finsetExteriorBoundary hNG).mp hy'
    refine ⟨?_, φ x, Finset.mem_map.mpr ⟨x, hxD, rfl⟩, φ.map_rel_iff.mpr hadj⟩
    rintro ⟨x', hx', hxx'⟩
    exact hyD (φ.injective hxx' ▸ hx')

end FinsetExteriorBoundary

end SimpleGraph
