/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.Probability.RandomWalk.GraphWalkBridge
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.ENat.Lattice
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orthogonal Decompositions, Nuclei, and Toast Structures on Graphs

This module formalizes graph-theoretic and descriptive set-theoretic foundations for orthogonal
decompositions and toast structures on simple graphs: set path distance and its link to
`SimpleGraph.innerVertexBoundary`, induced connected components, tail unions, strong orthogonal
decompositions on measurable simple graphs, nuclei, weakly orthogonal decompositions with and
without bounded geometry, partial sub-equivalence relations, and unlayered and layered toast
structures (in abstract, Borel, and continuous variants). All results are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.SimpleGraph.innerVertexBoundary_mono_graph`,
  `PaperLib.SimpleGraph.mem_innerVertexBoundary_iff_setEdist_eq_one`:
  graph-monotonicity and set-path-distance characterization of the canonical inner vertex boundary
  `SimpleGraph.innerVertexBoundary`.
- `PaperLib.SimpleGraph.setEdist`, `PaperLib.SimpleGraph.setEdist_le_natCast_iff`,
  `PaperLib.SimpleGraph.setEdist_eq_zero_iff`,
  `PaperLib.SimpleGraph.setEdist_eq_one_iff_of_disjoint`,
  `PaperLib.SimpleGraph.setEdist_iUnion_right`:
  the $\mathbb{N}_\infty$-valued shortest-path distance between two vertex subsets.
- `PaperLib.SimpleGraph.IsInducedComponent`,
  `PaperLib.SimpleGraph.exists_isInducedComponent_mem`,
  `PaperLib.SimpleGraph.IsInducedComponent.eq_or_disjoint`,
  `PaperLib.SimpleGraph.IsInducedComponent.not_adj_of_mem_diff`,
  `PaperLib.SimpleGraph.IsInducedComponent.subset_of_subset_of_nonempty_inter`,
  `PaperLib.SimpleGraph.IsInducedComponent.connected`:
  connected components of induced subgraphs $G[s]$ as vertex subsets of $X$.
- `PaperLib.Descriptive.tailUnion`, `PaperLib.Descriptive.iInter_tailUnion_eq_empty_iff`,
  `PaperLib.Descriptive.IsStrongOrthogonalDecompWith`,
  `PaperLib.Descriptive.IsStrongOrthogonalDecomp`,
  `PaperLib.Descriptive.exists_isStrongOrthogonalDecomp_intLatticeGraph_one`,
  `PaperLib.Descriptive.not_isStrongOrthogonalDecomp_zero`:
  tail unions $\bigcup_{m \ge k} B_m$, strong orthogonal decompositions on measurable simple
  graphs, monotonicity, and existence and sharpness results.
- `PaperLib.SimpleGraph.IsNucleus`, `PaperLib.SimpleGraph.IsWeaklyOrthogonalDecomp`,
  `PaperLib.SimpleGraph.IsBoundedGeometryWeaklyOrthogonalDecomp`,
  `PaperLib.SimpleGraph.setEdist_tailUnion_eq_one_of_forall_setEdist_le_one`,
  `PaperLib.SimpleGraph.exists_isBoundedGeometryWeaklyOrthogonalDecomp_intLatticeGraph_one`:
  $k$-nuclei, weakly orthogonal decompositions, bounded geometry weakly orthogonal decompositions,
  the level-wise criterion, and an existence witness on the $1$-dimensional integer lattice graph.
- `PaperLib.SimpleGraph.PartialSubEquiv`, `PaperLib.SimpleGraph.PartialSubEquiv.classOf`,
  `PaperLib.SimpleGraph.PartialSubEquiv.IsBorel`,
  `PaperLib.SimpleGraph.PartialSubEquiv.IsClopen`,
  `PaperLib.SimpleGraph.IsUnlayeredToast`, `PaperLib.SimpleGraph.IsLayeredToast`,
  `PaperLib.SimpleGraph.IsBorelUnlayeredToast`, `PaperLib.SimpleGraph.IsBorelLayeredToast`,
  `PaperLib.SimpleGraph.IsContinuousUnlayeredToast`,
  `PaperLib.SimpleGraph.IsContinuousLayeredToast`,
  `PaperLib.SimpleGraph.exists_isBorelLayeredToast_intLatticeGraph_one`:
  partial sub-equivalence relations, unlayered/layered toast structures in abstract, Borel, and
  continuous forms, implications between them, and a concrete Borel layered toast witness on the
  $1$-dimensional integer lattice graph.

## References

- S. Gao, S. Jackson, E. Krohne, and B. Seward, *Continuous Combinatorics of Abelian Group
  Actions*, Mem. Amer. Math. Soc. **309** (2025), no. 1573, `doi:10.1090/memo/1573`.
- S. Gao, S. Jackson, E. Krohne, and B. Seward, *Forcing Constructions and Countable Borel
  Equivalence Relations*, J. Symb. Log. **87** (2022), no. 3, 1219–1245,
  `doi:10.1017/jsl.2022.23`.
- C. T. Conley, S. Jackson, A. S. Marks, B. Seward, and R. D. Tucker-Drob, *Borel asymptotic
  dimension and hyperfinite equivalence relations*, Duke Math. J. **172** (2023), no. 16,
  3175–3226, `doi:10.1215/00127094-2022-0100`.
- S. Gao, *Invariant Descriptive Set Theory*, Chapman & Hall/CRC, Boca Raton (2009),
  `doi:10.1201/9781584887942`.
-/

public section

namespace PaperLib

section PrivateIntLatticeHelpers

open _root_.SimpleGraph _root_.Combinatorics.Grid

private lemma intLatticeGraph_one_adj_iff (x y : Fin 1 → ℤ) :
    (intLatticeGraph 1).Adj x y ↔ |x 0 - y 0| = 1 := by
  rw [intLatticeGraph_adj]
  simp

private lemma intLatticeGraph_one_edist_eq (x y : Fin 1 → ℤ) :
    (intLatticeGraph 1).edist x y = ((x 0 - y 0).natAbs : ℕ∞) := by
  have hreach : (intLatticeGraph 1).Reachable x y := (connected_intLatticeGraph 1) x y
  rw [← hreach.coe_dist_eq_edist, intLatticeGraph_dist_eq_intL1Dist,
    intL1Dist_def, intL1Norm_def]
  simp

private lemma intLatticeGraph_one_mem_interval_of_walk {a b : ℤ}
    {s : Set (Fin 1 → ℤ)}
    (ha : ∀ z ∈ s, z 0 ≠ a) (hb : ∀ z ∈ s, z 0 ≠ b)
    {u v : s} (p : ((intLatticeGraph 1).induce s).Walk u v)
    (hu : a < u.1 0 ∧ u.1 0 < b) :
    a < v.1 0 ∧ v.1 0 < b := by
  induction p with
  | nil => exact hu
  | @cons x y z hxy q ih =>
    apply ih
    have hadj : |x.1 0 - y.1 0| = 1 := (intLatticeGraph_one_adj_iff x.1 y.1).mp hxy
    have hya : y.1 0 ≠ a := ha y.1 y.2
    have hyb : y.1 0 ≠ b := hb y.1 y.2
    simp only [← Int.natCast_natAbs] at hadj
    omega

private lemma finite_of_natAbs_le (R : Set (Fin 1 → ℤ)) (N : ℕ)
    (hN : ∀ y ∈ R, (y 0).natAbs ≤ N) : R.Finite :=
  (intLInfBall (0 : Fin 1 → ℤ) N).finite_toSet.subset fun y hy ↦ by
    rw [Finset.mem_coe, mem_intLInfBall, intLInfDist_zero_left, intLInfNorm_le_iff]
    intro i
    rw [Fin.eq_zero i]
    exact hN y hy

end PrivateIntLatticeHelpers

/-! ### Section 1: Graph Inner Vertex Boundary, Set Path Distance, and Induced Components -/

namespace SimpleGraph

open _root_.SimpleGraph

section VertexBoundaryAndSetEdist

variable {X : Type*}

/-- Passing to a supergraph enlarges the inner vertex boundary of any subset. -/
lemma innerVertexBoundary_mono_graph {G₁ G₂ : SimpleGraph X} (h : G₁ ≤ G₂) (s : Set X) :
    G₁.innerVertexBoundary s ⊆ G₂.innerVertexBoundary s := by
  intro x hx
  rw [mem_innerVertexBoundary] at hx ⊢
  obtain ⟨hxs, y, hy, hadj⟩ := hx
  exact ⟨hxs, y, hy, h hadj⟩

/-- The extended shortest-path distance in a simple graph $G$ between two vertex subsets
$A, B \subseteq X$, valued in $\mathbb{N}_\infty$. -/
@[expose]
noncomputable def setEdist (G : SimpleGraph X) (A B : Set X) : ℕ∞ :=
  ⨅ x ∈ A, ⨅ y ∈ B, G.edist x y

/-- Definitional unfolding of `PaperLib.SimpleGraph.setEdist`. -/
lemma setEdist_def (G : SimpleGraph X) (A B : Set X) :
    setEdist G A B = ⨅ x ∈ A, ⨅ y ∈ B, G.edist x y := rfl

/-- The set distance between $A$ and $B$ is bounded above by the distance between any pair of
points $x \in A$ and $y \in B$. -/
lemma setEdist_le_edist {G : SimpleGraph X} {A B : Set X} {x y : X} (hx : x ∈ A) (hy : y ∈ B) :
    setEdist G A B ≤ G.edist x y := by
  rw [setEdist_def]
  exact iInf₂_le_of_le x hx (iInf₂_le y hy)

/-- Lower-bound characterization for `PaperLib.SimpleGraph.setEdist`. -/
lemma le_setEdist_iff {G : SimpleGraph X} {A B : Set X} {r : ℕ∞} :
    r ≤ setEdist G A B ↔ ∀ x ∈ A, ∀ y ∈ B, r ≤ G.edist x y := by
  simp only [setEdist_def, le_iInf_iff]

/-- `PaperLib.SimpleGraph.setEdist` is symmetric in its two subset arguments. -/
lemma setEdist_comm (G : SimpleGraph X) (A B : Set X) :
    setEdist G A B = setEdist G B A := by
  apply le_antisymm
  · rw [le_setEdist_iff]
    intro y hy x hx
    rw [edist_comm]
    exact setEdist_le_edist hx hy
  · rw [le_setEdist_iff]
    intro x hx y hy
    rw [edist_comm]
    exact setEdist_le_edist hy hx

/-- The set distance from the empty set to any set is $\infty$. -/
@[simp]
lemma setEdist_empty_left (G : SimpleGraph X) (B : Set X) :
    setEdist G ∅ B = ⊤ := by
  simp [setEdist_def]

/-- The set distance from any set to the empty set is $\infty$. -/
@[simp]
lemma setEdist_empty_right (G : SimpleGraph X) (A : Set X) :
    setEdist G A ∅ = ⊤ := by
  rw [setEdist_comm, setEdist_empty_left]

/-- Monotonicity of `PaperLib.SimpleGraph.setEdist` (antitone in both set arguments). -/
lemma setEdist_anti {G : SimpleGraph X} {A₁ A₂ B₁ B₂ : Set X}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    setEdist G A₂ B₂ ≤ setEdist G A₁ B₁ := by
  rw [le_setEdist_iff]
  intro x hx y hy
  exact setEdist_le_edist (hA hx) (hB hy)

/-- Because $\mathbb{N}_\infty$ is well-ordered, `setEdist G A B ≤ k` for a finite natural number
$k$ holds if and only if some pair $(x, y) \in A \times B$ attains `G.edist x y ≤ k`. -/
theorem setEdist_le_natCast_iff {G : SimpleGraph X} {A B : Set X} {k : ℕ} :
    setEdist G A B ≤ (k : ℕ∞) ↔ ∃ x ∈ A, ∃ y ∈ B, G.edist x y ≤ (k : ℕ∞) := by
  constructor
  · intro hle
    by_contra! hall
    have hsucc : ∀ x ∈ A, ∀ y ∈ B, ((k + 1 : ℕ) : ℕ∞) ≤ G.edist x y := by
      intro x hx y hy
      simpa only [Nat.cast_add, Nat.cast_one] using Order.add_one_le_of_lt (hall x hx y hy)
    have hge : ((k + 1 : ℕ) : ℕ∞) ≤ setEdist G A B := le_setEdist_iff.mpr hsucc
    have hcontra : ((k + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := hge.trans hle
    exact Nat.not_succ_le_self k (Nat.cast_le.mp hcontra)
  · rintro ⟨x, hx, y, hy, hxy⟩
    exact (setEdist_le_edist hx hy).trans hxy

/-- The set distance between $A$ and $B$ is $0$ if and only if $A$ and $B$ intersect. -/
theorem setEdist_eq_zero_iff {G : SimpleGraph X} {A B : Set X} :
    setEdist G A B = 0 ↔ (A ∩ B).Nonempty := by
  rw [← nonpos_iff_eq_zero]
  change setEdist G A B ≤ ((0 : ℕ) : ℕ∞) ↔ (A ∩ B).Nonempty
  rw [setEdist_le_natCast_iff]
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    have h0 : G.edist x y = 0 := nonpos_iff_eq_zero.mp hxy
    have heq : x = y := edist_eq_zero_iff.mp h0
    subst heq
    exact ⟨x, hx, hy⟩
  · rintro ⟨x, hx, hy⟩
    exact ⟨x, hx, x, hy, by simp⟩

/-- For disjoint sets $A$ and $B$, the set distance equals $1$ if and only if there is an edge
between $A$ and $B$. -/
theorem setEdist_eq_one_iff_of_disjoint {G : SimpleGraph X} {A B : Set X}
    (h : Disjoint A B) :
    setEdist G A B = 1 ↔ ∃ x ∈ A, ∃ y ∈ B, G.Adj x y := by
  have hne0 : setEdist G A B ≠ 0 := by
    rw [ne_eq, setEdist_eq_zero_iff, Set.not_nonempty_iff_eq_empty]
    exact h.inter_eq
  constructor
  · intro h1
    have hle : setEdist G A B ≤ ((1 : ℕ) : ℕ∞) := by simp [h1]
    obtain ⟨x, hx, y, hy, hxy⟩ := setEdist_le_natCast_iff.mp hle
    have hne : x ≠ y := h.ne_of_mem hx hy
    have hadj_or : G.Adj x y ∨ x = y := edist_le_one_iff_adj_or_eq.mp (by simpa using hxy)
    exact ⟨x, hx, y, hy, hadj_or.resolve_right hne⟩
  · rintro ⟨x, hx, y, hy, hadj⟩
    apply le_antisymm
    · exact (setEdist_le_edist hx hy).trans (le_of_eq (edist_eq_one_iff_adj.mpr hadj))
    · exact Order.one_le_iff_ne_zero.mpr hne0

/-- `PaperLib.SimpleGraph.setEdist` distributes over indexed unions in the second argument as an
infimum. -/
theorem setEdist_iUnion_right {ι : Sort*} (G : SimpleGraph X) (A : Set X) (B : ι → Set X) :
    setEdist G A (⋃ i, B i) = ⨅ i, setEdist G A (B i) := by
  apply le_antisymm
  · refine le_iInf fun i ↦ ?_
    exact setEdist_anti subset_rfl (Set.subset_iUnion B i)
  · rw [le_setEdist_iff]
    intro x hx y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
    exact iInf_le_of_le i (setEdist_le_edist hx hi)

/-- A vertex $x$ lies in the inner vertex boundary of $s$ if and only if $x \in s$ and the set
distance from $\{x\}$ to $s^c$ is $1$. -/
theorem mem_innerVertexBoundary_iff_setEdist_eq_one {G : SimpleGraph X} {s : Set X} {x : X} :
    x ∈ G.innerVertexBoundary s ↔ x ∈ s ∧ setEdist G {x} sᶜ = 1 := by
  rw [mem_innerVertexBoundary]
  constructor
  · rintro ⟨hx, y, hy, hadj⟩
    have hdisj : Disjoint ({x} : Set X) sᶜ := by
      rw [Set.disjoint_singleton_left]
      exact not_not.mpr hx
    exact ⟨hx, (setEdist_eq_one_iff_of_disjoint hdisj).mpr ⟨x, rfl, y, hy, hadj⟩⟩
  · rintro ⟨hx, h1⟩
    have hdisj : Disjoint ({x} : Set X) sᶜ := by
      rw [Set.disjoint_singleton_left]
      exact not_not.mpr hx
    obtain ⟨u, hu, y, hy, hadj⟩ := (setEdist_eq_one_iff_of_disjoint hdisj).mp h1
    rw [Set.mem_singleton_iff] at hu
    subst hu
    exact ⟨hx, y, hy, hadj⟩

end VertexBoundaryAndSetEdist

section InducedComponents

variable {X : Type*}

/-- A subset $R \subseteq X$ is an induced connected component of $G$ on $s \subseteq X$ if there
exists $x \in s$ such that $R$ is the set of vertices reachable from $x$ inside the induced
subgraph $G[s]$. -/
@[expose]
def IsInducedComponent (G : SimpleGraph X) (s R : Set X) : Prop :=
  ∃ x, ∃ hx : x ∈ s, R = {y : X | ∃ hy : y ∈ s, (G.induce s).Reachable ⟨x, hx⟩ ⟨y, hy⟩}

/-- Unfolding equivalence for `PaperLib.SimpleGraph.IsInducedComponent`. -/
lemma isInducedComponent_iff {G : SimpleGraph X} {s R : Set X} :
    IsInducedComponent G s R ↔
      ∃ x, ∃ hx : x ∈ s, R = {y : X | ∃ hy : y ∈ s, (G.induce s).Reachable ⟨x, hx⟩ ⟨y, hy⟩} :=
  Iff.rfl

/-- Every induced connected component is nonempty. -/
lemma IsInducedComponent.nonempty {G : SimpleGraph X} {s R : Set X}
    (hR : IsInducedComponent G s R) : R.Nonempty := by
  obtain ⟨x, hx, rfl⟩ := hR
  exact ⟨x, hx, Reachable.refl _⟩

/-- Every induced connected component of $G[s]$ is a subset of $s$. -/
lemma IsInducedComponent.subset {G : SimpleGraph X} {s R : Set X}
    (hR : IsInducedComponent G s R) : R ⊆ s := by
  obtain ⟨_, _, rfl⟩ := hR
  intro y hy
  exact hy.1

/-- Any two induced connected components of the same induced subgraph $G[s]$ are either equal
or disjoint. -/
theorem IsInducedComponent.eq_or_disjoint {G : SimpleGraph X} {s R₁ R₂ : Set X}
    (h₁ : IsInducedComponent G s R₁) (h₂ : IsInducedComponent G s R₂) :
    R₁ = R₂ ∨ Disjoint R₁ R₂ := by
  by_cases hne : (R₁ ∩ R₂).Nonempty
  · left
    obtain ⟨z, hz₁, hz₂⟩ := hne
    obtain ⟨x₁, hx₁, rfl⟩ := h₁
    obtain ⟨x₂, hx₂, rfl⟩ := h₂
    obtain ⟨hz, h1z⟩ := hz₁
    obtain ⟨_, h2z⟩ := hz₂
    have h12 : (G.induce s).Reachable ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ := h1z.trans h2z.symm
    ext y
    exact ⟨fun ⟨hy, h1y⟩ ↦ ⟨hy, h12.symm.trans h1y⟩, fun ⟨hy, h2y⟩ ↦ ⟨hy, h12.trans h2y⟩⟩
  · right
    exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne)

/-- Every vertex $x \in s$ belongs to an induced connected component of $G[s]$. -/
lemma exists_isInducedComponent_mem {G : SimpleGraph X} {s : Set X} {x : X} (hx : x ∈ s) :
    ∃ R : Set X, IsInducedComponent G s R ∧ x ∈ R :=
  ⟨{y : X | ∃ hy : y ∈ s, (G.induce s).Reachable ⟨x, hx⟩ ⟨y, hy⟩},
    ⟨x, hx, rfl⟩, hx, Reachable.refl _⟩

/-- An induced connected component $R$ of $G[s]$ is closed under adjacency inside $s$: if
$x \in R$, $y \in s$, and $G.\mathrm{Adj}\;x\;y$, then $y \in R$. -/
lemma IsInducedComponent.mem_of_adj {G : SimpleGraph X} {s R : Set X}
    (hR : IsInducedComponent G s R) {x y : X} (hx : x ∈ R) (hy : y ∈ s) (hadj : G.Adj x y) :
    y ∈ R := by
  obtain ⟨x₀, hx₀, rfl⟩ := hR
  obtain ⟨hxs, hreach⟩ := hx
  exact ⟨hy, hreach.trans (Adj.reachable (show (G.induce s).Adj ⟨x, hxs⟩ ⟨y, hy⟩ from hadj))⟩

/-- No vertex of an induced connected component $R$ of $G[s]$ is adjacent in $G$ to any vertex of
$s \setminus R$; equivalently, every neighbor of $R$ outside $R$ lies in $s^c$. -/
lemma IsInducedComponent.not_adj_of_mem_diff {G : SimpleGraph X} {s R : Set X}
    (hR : IsInducedComponent G s R) {x y : X} (hx : x ∈ R) (hy : y ∈ s \ R) :
    ¬ G.Adj x y :=
  fun hadj ↦ hy.2 (hR.mem_of_adj hx hy.1 hadj)

/-- Every neighbor of a vertex in an induced component $R$ of $G[s]$ that lies outside $R$ must
lie in $s^c$. -/
lemma IsInducedComponent.notMem_of_adj_of_notMem {G : SimpleGraph X} {s R : Set X}
    (hR : IsInducedComponent G s R) {x y : X} (hx : x ∈ R) (hy : y ∉ R) (hadj : G.Adj x y) :
    y ∉ s :=
  fun hys ↦ hy (hR.mem_of_adj hx hys hadj)

/-- If $s_1 \subseteq s_2$ and an induced component $R_1$ of $G[s_1]$ intersects an induced
component $R_2$ of $G[s_2]$, then $R_1 \subseteq R_2$. -/
theorem IsInducedComponent.subset_of_subset_of_nonempty_inter {G : SimpleGraph X}
    {s₁ s₂ R₁ R₂ : Set X} (hs : s₁ ⊆ s₂) (h₁ : IsInducedComponent G s₁ R₁)
    (h₂ : IsInducedComponent G s₂ R₂) (hne : (R₁ ∩ R₂).Nonempty) :
    R₁ ⊆ R₂ := by
  obtain ⟨z, hz₁, hz₂⟩ := hne
  obtain ⟨x₁, hx₁, rfl⟩ := h₁
  obtain ⟨x₂, hx₂, rfl⟩ := h₂
  obtain ⟨hzs₁, h1z⟩ := hz₁
  obtain ⟨hzs₂, h2z⟩ := hz₂
  let emb : G.induce s₁ →g G.induce s₂ :=
    { toFun := fun v ↦ ⟨v.1, hs v.2⟩
      map_rel' := fun h ↦ h }
  intro y ⟨hys₁, h1y⟩
  have hzy₁ : (G.induce s₁).Reachable ⟨z, hzs₁⟩ ⟨y, hys₁⟩ := h1z.symm.trans h1y
  have hzy₂ : (G.induce s₂).Reachable ⟨z, hzs₂⟩ ⟨y, hs hys₁⟩ :=
    Reachable.map emb hzy₁
  exact ⟨hs hys₁, h2z.trans hzy₂⟩

/-- Every induced connected component $R$ of $G[s]$ is connected in the induced subgraph $G[R]$. -/
theorem IsInducedComponent.connected {G : SimpleGraph X} {s R : Set X}
    (hR : IsInducedComponent G s R) :
    (G.induce R).Connected := by
  obtain ⟨x₀, hx₀, rfl⟩ := hR
  have : Nonempty {y : X | ∃ hy : y ∈ s, (G.induce s).Reachable ⟨x₀, hx₀⟩ ⟨y, hy⟩} :=
    ⟨⟨x₀, hx₀, Reachable.refl _⟩⟩
  refine ⟨fun a b ↦ ?_⟩
  have hwalk_lift :
      ∀ {u v : s} (p : (G.induce s).Walk u v)
        (hu : (G.induce s).Reachable ⟨x₀, hx₀⟩ u),
        (G.induce {y : X | ∃ hy : y ∈ s, (G.induce s).Reachable ⟨x₀, hx₀⟩ ⟨y, hy⟩}).Reachable
          ⟨u.1, u.2, hu⟩ ⟨v.1, v.2, hu.trans ⟨p⟩⟩ := by
    intro u v p
    induction p with
    | nil => intro hu; exact Reachable.refl _
    | @cons a b c hab q ih =>
      intro ha
      have hb : (G.induce s).Reachable ⟨x₀, hx₀⟩ b := ha.trans (Adj.reachable hab)
      have hstep :
          (G.induce {y : X | ∃ hy : y ∈ s, (G.induce s).Reachable ⟨x₀, hx₀⟩ ⟨y, hy⟩}).Adj
            ⟨a.1, a.2, ha⟩ ⟨b.1, b.2, hb⟩ := hab
      exact (Adj.reachable hstep).trans (ih hb)
  obtain ⟨has, ha⟩ := a.2
  obtain ⟨hbs, hb⟩ := b.2
  obtain ⟨pa⟩ := ha
  obtain ⟨pb⟩ := hb
  have h0a := hwalk_lift pa (Reachable.refl _)
  have h0b := hwalk_lift pb (Reachable.refl _)
  exact h0a.symm.trans h0b

/-- Any walk in $G$ from a vertex of an induced component $R$ of $G[s]$ to a vertex outside $R$
contains an edge from $R$ into $s^c$. -/
lemma IsInducedComponent.exists_adj_mem_compl_of_walk {G : SimpleGraph X} {s R : Set X}
    (hR : IsInducedComponent G s R) {u v : X} (p : G.Walk u v) (hu : u ∈ R) (hv : v ∉ R) :
    ∃ a ∈ R, ∃ b ∈ sᶜ, G.Adj a b ∧ a ∈ p.support ∧ b ∈ p.support := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons a b c hab q ih =>
    by_cases hb : b ∈ R
    · obtain ⟨x, hx, y, hy, hxy, hxs, hys⟩ := ih hb hv
      exact ⟨x, hx, y, hy, hxy, List.mem_cons_of_mem a hxs, List.mem_cons_of_mem a hys⟩
    · exact ⟨a, hu, b, hR.notMem_of_adj_of_notMem hu hb hab, hab, Walk.start_mem_support _, by simp⟩

end InducedComponents

end SimpleGraph

/-! ### Section 2: Tail Unions and Strong Orthogonal Decompositions -/

namespace Descriptive

open _root_.SimpleGraph

section TailUnion

variable {α : Type*}

/-- The $k$-th tail union $\bigcup_{m \ge k} B_m$ of a sequence of sets $B : \mathbb{N} \to
\mathrm{Set}\,\alpha$. -/
@[expose]
def tailUnion (B : ℕ → Set α) (k : ℕ) : Set α :=
  ⋃ m ≥ k, B m

/-- Definitional unfolding of `PaperLib.Descriptive.tailUnion`. -/
lemma tailUnion_def (B : ℕ → Set α) (k : ℕ) :
    tailUnion B k = ⋃ m ≥ k, B m := rfl

/-- Membership characterization for `PaperLib.Descriptive.tailUnion`. -/
@[grind =]
lemma mem_tailUnion_iff {B : ℕ → Set α} {k : ℕ} {x : α} :
    x ∈ tailUnion B k ↔ ∃ m ≥ k, x ∈ B m := by
  simp [tailUnion_def]

/-- `PaperLib.Descriptive.tailUnion` is antitone in the starting index $k$. -/
lemma tailUnion_anti (B : ℕ → Set α) : Antitone (tailUnion B) := by
  intro k₁ k₂ hle x hx
  obtain ⟨m, hm, hxm⟩ := mem_tailUnion_iff.mp hx
  exact mem_tailUnion_iff.mpr ⟨m, hle.trans hm, hxm⟩

/-- Every term $B_m$ with $m \ge k$ is contained in `PaperLib.Descriptive.tailUnion` $B\;k$. -/
lemma subset_tailUnion (B : ℕ → Set α) {k m : ℕ} (hkm : k ≤ m) :
    B m ⊆ tailUnion B k :=
  fun _ hx ↦ mem_tailUnion_iff.mpr ⟨m, hkm, hx⟩

/-- If every set $B_m$ is measurable, then every tail union `PaperLib.Descriptive.tailUnion`
$B\;k$ is measurable. -/
@[measurability]
lemma measurableSet_tailUnion [MeasurableSpace α] {B : ℕ → Set α}
    (hB : ∀ m : ℕ, MeasurableSet (B m)) (k : ℕ) :
    MeasurableSet (tailUnion B k) :=
  MeasurableSet.biUnion (Set.to_countable _) fun m _ ↦ hB m

/-- The intersection of all tail unions is empty if and only if every point belongs to at most
finitely many sets $B_m$ (equivalently, eventually avoids $B_m$). -/
theorem iInter_tailUnion_eq_empty_iff {B : ℕ → Set α} :
    (⋂ k : ℕ, tailUnion B k) = ∅ ↔ ∀ x : α, ∃ k : ℕ, ∀ m ≥ k, x ∉ B m := by
  rw [Set.eq_empty_iff_forall_notMem]
  simp only [Set.mem_iInter, mem_tailUnion_iff, not_forall, not_exists, not_and]

end TailUnion

section StrongOrthogonalDecomp

variable {X : Type*}

/-- Witnessed strong orthogonal decomposition of a simple graph $G$ on a measurable space $X$
with $n$ directions, scale sequence $d : \mathbb{N} \to \mathbb{N}$, orthogonality constant
$\varepsilon > 0$, and measurable direction assignment $\delta : X \to \mathbb{N} \to
\mathbb{N} \to \mathrm{Fin}\,n$:
1. $\varepsilon > 0$;
2. each $B_k$ is measurable;
3. each slice $x \mapsto \delta(x, k, \ell)$ is measurable;
4. $\bigcap_k \bigcup_{m \ge k} B_m = \emptyset$;
5. every connected component of $G$ induced on $(\bigcup_{m \ge k} B_m)^c$ is finite;
6. whenever $k < k'$, $\ell \le k$, $x \in B_k$, $x' \in B_{k'}$, and
   $\delta(x, k, \ell) = \delta(x', k', \ell)$, any finite path distance $m$ between $x$ and $x'$
   in $G$ satisfies $\varepsilon \cdot d_\ell < m$. -/
@[expose]
def IsStrongOrthogonalDecompWith [MeasurableSpace X] (G : SimpleGraph X) {n : ℕ}
    (B : ℕ → Set X) (d : ℕ → ℕ) (ε : ℝ) (δ : X → ℕ → ℕ → Fin n) : Prop :=
  0 < ε ∧
  (∀ k : ℕ, MeasurableSet (B k)) ∧
  (∀ k ℓ : ℕ, Measurable (fun x ↦ δ x k ℓ)) ∧
  (⋂ k : ℕ, tailUnion B k) = ∅ ∧
  (∀ k R, PaperLib.SimpleGraph.IsInducedComponent G (tailUnion B k)ᶜ R → R.Finite) ∧
  (∀ ⦃k k' ℓ : ℕ⦄, k < k' → ℓ ≤ k →
    ∀ ⦃x x' : X⦄, x ∈ B k → x' ∈ B k' →
      δ x k ℓ = δ x' k' ℓ →
      ∀ m : ℕ, G.edist x x' = m → ε * (d ℓ : ℝ) < (m : ℝ))

/-- Unfolding equivalence for `PaperLib.Descriptive.IsStrongOrthogonalDecompWith`. -/
lemma isStrongOrthogonalDecompWith_iff [MeasurableSpace X] {G : SimpleGraph X} {n : ℕ}
    {B : ℕ → Set X} {d : ℕ → ℕ} {ε : ℝ} {δ : X → ℕ → ℕ → Fin n} :
    IsStrongOrthogonalDecompWith G B d ε δ ↔
      0 < ε ∧
      (∀ k : ℕ, MeasurableSet (B k)) ∧
      (∀ k ℓ : ℕ, Measurable (fun x ↦ δ x k ℓ)) ∧
      (⋂ k : ℕ, tailUnion B k) = ∅ ∧
      (∀ k R, PaperLib.SimpleGraph.IsInducedComponent G (tailUnion B k)ᶜ R → R.Finite) ∧
      (∀ ⦃k k' ℓ : ℕ⦄, k < k' → ℓ ≤ k →
        ∀ ⦃x x' : X⦄, x ∈ B k → x' ∈ B k' →
          δ x k ℓ = δ x' k' ℓ →
          ∀ m : ℕ, G.edist x x' = m → ε * (d ℓ : ℝ) < (m : ℝ)) :=
  Iff.rfl

/-- A strong orthogonal decomposition of a simple graph $G$ on a measurable space $X$ with $n$
directions, scale sequence $d$, and orthogonality constant $\varepsilon$: there exists a measurable
direction assignment $\delta$ witnessing `PaperLib.Descriptive.IsStrongOrthogonalDecompWith`. -/
@[expose]
def IsStrongOrthogonalDecomp [MeasurableSpace X] (G : SimpleGraph X)
    (B : ℕ → Set X) (n : ℕ) (d : ℕ → ℕ) (ε : ℝ) : Prop :=
  ∃ δ : X → ℕ → ℕ → Fin n, IsStrongOrthogonalDecompWith G B d ε δ

/-- Unfolding equivalence for `PaperLib.Descriptive.IsStrongOrthogonalDecomp`. -/
lemma isStrongOrthogonalDecomp_iff [MeasurableSpace X] {G : SimpleGraph X}
    {B : ℕ → Set X} {n : ℕ} {d : ℕ → ℕ} {ε : ℝ} :
    IsStrongOrthogonalDecomp G B n d ε ↔
      ∃ δ : X → ℕ → ℕ → Fin n, IsStrongOrthogonalDecompWith G B d ε δ :=
  Iff.rfl

/-- Forgetting the witnessing direction assignment converts
`PaperLib.Descriptive.IsStrongOrthogonalDecompWith` to
`PaperLib.Descriptive.IsStrongOrthogonalDecomp`. -/
lemma IsStrongOrthogonalDecompWith.isStrongOrthogonalDecomp [MeasurableSpace X]
    {G : SimpleGraph X} {n : ℕ} {B : ℕ → Set X} {d : ℕ → ℕ} {ε : ℝ}
    {δ : X → ℕ → ℕ → Fin n} (h : IsStrongOrthogonalDecompWith G B d ε δ) :
    IsStrongOrthogonalDecomp G B n d ε :=
  ⟨δ, h⟩

/-- Monotonicity of `PaperLib.Descriptive.IsStrongOrthogonalDecompWith`: decreasing the positive
orthogonality constant preserves a witnessed strong orthogonal decomposition. -/
lemma IsStrongOrthogonalDecompWith.of_le [MeasurableSpace X] {G : SimpleGraph X} {n : ℕ}
    {B : ℕ → Set X} {d : ℕ → ℕ} {ε ε' : ℝ} {δ : X → ℕ → ℕ → Fin n}
    (h : IsStrongOrthogonalDecompWith G B d ε δ) (hε' : 0 < ε') (hle : ε' ≤ ε) :
    IsStrongOrthogonalDecompWith G B d ε' δ := by
  refine ⟨hε', h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun k k' ℓ hk hℓ x x' hx hx' hδ m hm ↦ ?_⟩
  have hlt := h.2.2.2.2.2 hk hℓ hx hx' hδ m hm
  have hmul : ε' * (d ℓ : ℝ) ≤ ε * (d ℓ : ℝ) := mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
  exact hmul.trans_lt hlt

/-- Monotonicity of `PaperLib.Descriptive.IsStrongOrthogonalDecomp`: decreasing the positive
orthogonality constant preserves strong orthogonal decompositions. -/
lemma IsStrongOrthogonalDecomp.of_le [MeasurableSpace X] {G : SimpleGraph X}
    {B : ℕ → Set X} {n : ℕ} {d : ℕ → ℕ} {ε ε' : ℝ}
    (h : IsStrongOrthogonalDecomp G B n d ε) (hε' : 0 < ε') (hle : ε' ≤ ε) :
    IsStrongOrthogonalDecomp G B n d ε' :=
  let ⟨δ, hδ⟩ := h
  ⟨δ, hδ.of_le hε' hle⟩

private noncomputable def strongDecompRadius (d : ℕ → ℕ) (ε : ℝ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    strongDecompRadius d ε k + (Nat.ceil ε + 1) * ((Finset.range (k + 1)).sup d + 1)

private lemma strongDecompRadius_lt_succ (d : ℕ → ℕ) (ε : ℝ) (k : ℕ) :
    strongDecompRadius d ε k < strongDecompRadius d ε (k + 1) := by
  have hpos : 0 < (Nat.ceil ε + 1) * ((Finset.range (k + 1)).sup d + 1) := by positivity
  change strongDecompRadius d ε k <
    strongDecompRadius d ε k + (Nat.ceil ε + 1) * ((Finset.range (k + 1)).sup d + 1)
  omega

private lemma succ_le_strongDecompRadius (d : ℕ → ℕ) (ε : ℝ) (k : ℕ) :
    k + 1 ≤ strongDecompRadius d ε k := by
  induction k with
  | zero => simp [strongDecompRadius]
  | succ k ih =>
    have hlt := strongDecompRadius_lt_succ d ε k
    omega

private lemma strongDecompRadius_succ_le_of_lt (d : ℕ → ℕ) (ε : ℝ) {k k' : ℕ} (hkk' : k < k') :
    strongDecompRadius d ε (k + 1) ≤ strongDecompRadius d ε k' := by
  induction k' with
  | zero => exact (Nat.not_lt_zero _ hkk').elim
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hkk' with hlt | rfl
    · exact (ih hlt).trans (strongDecompRadius_lt_succ d ε m).le
    · exact le_rfl

/-- Non-vacuity witness: for every scale sequence $d : \mathbb{N} \to \mathbb{N}$ and every
constant $\varepsilon > 0$, the $1$-dimensional integer lattice graph
`SimpleGraph.intLatticeGraph 1` (with the discrete measurable structure) admits a $1$-directional
strong orthogonal decomposition with scale $d$ and constant $\varepsilon$. -/
theorem exists_isStrongOrthogonalDecomp_intLatticeGraph_one (d : ℕ → ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ B : ℕ → Set (Fin 1 → ℤ),
      IsStrongOrthogonalDecomp (intLatticeGraph 1) B 1 d ε := by
  let S : ℕ → ℕ := strongDecompRadius d ε
  let B : ℕ → Set (Fin 1 → ℤ) := fun k ↦ {x : Fin 1 → ℤ | (x 0).natAbs = S k}
  let δ : (Fin 1 → ℤ) → ℕ → ℕ → Fin 1 := fun _ _ _ ↦ 0
  refine ⟨B, δ, hε, fun _ ↦ MeasurableSet.of_discrete, fun _ _ ↦ measurable_const, ?_, ?_, ?_⟩
  · rw [iInter_tailUnion_eq_empty_iff]
    intro x
    refine ⟨(x 0).natAbs + 1, fun m hm hxm ↦ ?_⟩
    change (x 0).natAbs = S m at hxm
    have hm1 : m + 1 ≤ S m := succ_le_strongDecompRadius d ε m
    omega
  · intro k R hR
    obtain ⟨x₀, hx₀, rfl⟩ := hR
    have hx₀_not : ∀ m ≥ k, (x₀ 0).natAbs ≠ S m := fun m hm heq ↦
      hx₀ (mem_tailUnion_iff.mpr ⟨m, hm, heq⟩)
    by_cases hsmall : (x₀ 0).natAbs < S k
    · refine finite_of_natAbs_le _ (S k) fun y ⟨_, hreach⟩ ↦ ?_
      obtain ⟨p⟩ := hreach
      have hbd := intLatticeGraph_one_mem_interval_of_walk
        (s := (tailUnion B k)ᶜ) (a := -(S k : ℤ)) (b := (S k : ℤ))
        (ha := fun z hz heq ↦ hz (mem_tailUnion_iff.mpr ⟨k, le_rfl, by
          change (z 0).natAbs = S k
          rw [heq, Int.natAbs_neg, Int.natAbs_natCast]⟩))
        (hb := fun z hz heq ↦ hz (mem_tailUnion_iff.mpr ⟨k, le_rfl, by
          change (z 0).natAbs = S k
          rw [heq, Int.natAbs_natCast]⟩))
        p (by dsimp only; omega)
      dsimp only at hbd
      omega
    · have hex : ∃ j : ℕ, (x₀ 0).natAbs < S j :=
        ⟨(x₀ 0).natAbs + 1, by
          have hbig : (x₀ 0).natAbs + 2 ≤ S ((x₀ 0).natAbs + 1) :=
            succ_le_strongDecompRadius d ε ((x₀ 0).natAbs + 1)
          omega⟩
      let j : ℕ := Nat.find hex
      have hj_gt : (x₀ 0).natAbs < S j := Nat.find_spec hex
      have hSk_le : S k ≤ (x₀ 0).natAbs := Nat.le_of_not_lt hsmall
      have hSk_ge : 1 ≤ S k := by
        have h1 : k + 1 ≤ S k := succ_le_strongDecompRadius d ε k
        omega
      have hj_ne_zero : j ≠ 0 := by
        intro h0
        have hj0 : (x₀ 0).natAbs < S 0 := by simpa [j, h0] using hj_gt
        have hS0 : S 0 = 1 := rfl
        omega
      let m : ℕ := j - 1
      have hm_succ : m + 1 = j := Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hj_ne_zero)
      have hm_lt : m < j := by omega
      have hSm_le : S m ≤ (x₀ 0).natAbs := Nat.le_of_not_lt (Nat.find_min hex hm_lt)
      have hm_ge : k ≤ m := by
        by_contra hmk
        have hlt : m < k := Nat.lt_of_not_ge hmk
        have hinc : S (m + 1) ≤ S k := strongDecompRadius_succ_le_of_lt d ε hlt
        rw [hm_succ] at hinc
        omega
      have hSm_lt : S m < (x₀ 0).natAbs := lt_of_le_of_ne hSm_le (Ne.symm (hx₀_not m hm_ge))
      have hSm1_gt : (x₀ 0).natAbs < S (m + 1) := by rwa [hm_succ]
      refine finite_of_natAbs_le _ (S (m + 1)) fun y ⟨_, hreach⟩ ↦ ?_
      obtain ⟨p⟩ := hreach
      by_cases hpos : 0 ≤ x₀ 0
      · have hbd := intLatticeGraph_one_mem_interval_of_walk
          (s := (tailUnion B k)ᶜ) (a := (S m : ℤ)) (b := (S (m + 1) : ℤ))
          (ha := fun z hz heq ↦ hz (mem_tailUnion_iff.mpr ⟨m, hm_ge, by
            change (z 0).natAbs = S m
            rw [heq, Int.natAbs_natCast]⟩))
          (hb := fun z hz heq ↦ hz (mem_tailUnion_iff.mpr ⟨m + 1, by omega, by
            change (z 0).natAbs = S (m + 1)
            rw [heq, Int.natAbs_natCast]⟩))
          p (by dsimp only; omega)
        dsimp only at hbd
        omega
      · have hbd := intLatticeGraph_one_mem_interval_of_walk
          (s := (tailUnion B k)ᶜ) (a := -(S (m + 1) : ℤ)) (b := -(S m : ℤ))
          (ha := fun z hz heq ↦ hz (mem_tailUnion_iff.mpr ⟨m + 1, by omega, by
            change (z 0).natAbs = S (m + 1)
            rw [heq, Int.natAbs_neg, Int.natAbs_natCast]⟩))
          (hb := fun z hz heq ↦ hz (mem_tailUnion_iff.mpr ⟨m, hm_ge, by
            change (z 0).natAbs = S m
            rw [heq, Int.natAbs_neg, Int.natAbs_natCast]⟩))
          p (by dsimp only; omega)
        dsimp only at hbd
        omega
  · intro k k' ℓ hkk' hℓk x x' hx hx' _ m hm
    rw [intLatticeGraph_one_edist_eq] at hm
    have hm_eq : (x 0 - x' 0).natAbs = m := Nat.cast_injective hm
    have hx_eq : (x 0).natAbs = S k := hx
    have hx'_eq : (x' 0).natAbs = S k' := hx'
    have hgap : S (k + 1) ≤ S k' := strongDecompRadius_succ_le_of_lt d ε hkk'
    have hstep_eq : S (k + 1) =
        S k + (Nat.ceil ε + 1) * ((Finset.range (k + 1)).sup d + 1) := rfl
    have hm_ge : (Nat.ceil ε + 1) * ((Finset.range (k + 1)).sup d + 1) ≤ m := by
      omega
    have hdℓ : d ℓ < (Finset.range (k + 1)).sup d + 1 :=
      Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hℓk)))
    have hε_le : ε ≤ ((Nat.ceil ε + 1 : ℕ) : ℝ) := by
      have hceil := Nat.le_ceil ε
      push_cast
      linarith
    have hmul1 : ε * (d ℓ : ℝ) ≤ ((Nat.ceil ε + 1 : ℕ) : ℝ) * (d ℓ : ℝ) :=
      mul_le_mul_of_nonneg_right hε_le (Nat.cast_nonneg _)
    have hmul2 : ((Nat.ceil ε + 1 : ℕ) : ℝ) * (d ℓ : ℝ) <
        ((Nat.ceil ε + 1 : ℕ) : ℝ) * ((Finset.range (k + 1)).sup d + 1 : ℕ) := by
      exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hdℓ) (by positivity)
    have hmul3 : ((Nat.ceil ε + 1 : ℕ) : ℝ) * ((Finset.range (k + 1)).sup d + 1 : ℕ) ≤ (m : ℝ) := by
      exact_mod_cast hm_ge
    exact (hmul1.trans_lt hmul2).trans_le hmul3

/-- Sharpness check: on any nonempty measurable space $X$, there is no $0$-directional strong
orthogonal decomposition. -/
theorem not_isStrongOrthogonalDecomp_zero [Nonempty X] [MeasurableSpace X]
    (G : SimpleGraph X) (B : ℕ → Set X) (d : ℕ → ℕ) (ε : ℝ) :
    ¬ IsStrongOrthogonalDecomp G B 0 d ε := by
  rintro ⟨δ, _⟩
  exact Fin.elim0 (δ (Classical.arbitrary X) 0 0)

end StrongOrthogonalDecomp

end Descriptive

/-! ### Section 3: Weakly Orthogonal Decompositions and Bounded Geometry -/

namespace SimpleGraph

open _root_.SimpleGraph

section WeaklyOrthogonalDecomp

variable {X : Type*}

/-- A subset $R \subseteq X$ is a $k$-nucleus of a graph $G$ relative to a sequence
$B : \mathbb{N} \to \mathrm{Set}\,X$ if $R$ is an induced connected component of $G$ on the
complement of the $k$-th tail union $\bigcup_{m \ge k} B_m$. -/
@[expose]
def IsNucleus (G : SimpleGraph X) (B : ℕ → Set X) (k : ℕ) (R : Set X) : Prop :=
  IsInducedComponent G (PaperLib.Descriptive.tailUnion B k)ᶜ R

/-- Unfolding equivalence for `PaperLib.SimpleGraph.IsNucleus`. -/
lemma isNucleus_iff {G : SimpleGraph X} {B : ℕ → Set X} {k : ℕ} {R : Set X} :
    IsNucleus G B k R ↔ IsInducedComponent G (PaperLib.Descriptive.tailUnion B k)ᶜ R :=
  Iff.rfl

/-- A weakly orthogonal decomposition of a graph $G$ on a measurable space $X$ with orthogonality
constant $Q \in \mathbb{N}$: a sequence of measurable sets $B : \mathbb{N} \to \mathrm{Set}\,X$
such that every $k$-nucleus is finite, $\bigcap_k \bigcup_{m \ge k} B_m = \emptyset$, and for
every $k$-nucleus $R$ and every $m \ge k$, whenever the path distance from $R$ to the $m$-th tail
union is at most $Q$, it equals $1$. -/
@[expose]
def IsWeaklyOrthogonalDecomp [MeasurableSpace X] (G : SimpleGraph X)
    (B : ℕ → Set X) (Q : ℕ) : Prop :=
  (∀ k : ℕ, MeasurableSet (B k)) ∧
  (∀ k R, IsNucleus G B k R → R.Finite) ∧
  (⋂ k : ℕ, PaperLib.Descriptive.tailUnion B k) = ∅ ∧
  (∀ k R, IsNucleus G B k R → ∀ m ≥ k,
    setEdist G R (PaperLib.Descriptive.tailUnion B m) ≤ (Q : ℕ∞) →
    setEdist G R (PaperLib.Descriptive.tailUnion B m) = 1)

/-- Unfolding equivalence for `PaperLib.SimpleGraph.IsWeaklyOrthogonalDecomp`. -/
lemma isWeaklyOrthogonalDecomp_iff [MeasurableSpace X] {G : SimpleGraph X}
    {B : ℕ → Set X} {Q : ℕ} :
    IsWeaklyOrthogonalDecomp G B Q ↔
      (∀ k : ℕ, MeasurableSet (B k)) ∧
      (∀ k R, IsNucleus G B k R → R.Finite) ∧
      (⋂ k : ℕ, PaperLib.Descriptive.tailUnion B k) = ∅ ∧
      (∀ k R, IsNucleus G B k R → ∀ m ≥ k,
        setEdist G R (PaperLib.Descriptive.tailUnion B m) ≤ (Q : ℕ∞) →
        setEdist G R (PaperLib.Descriptive.tailUnion B m) = 1) :=
  Iff.rfl

/-- A weakly orthogonal decomposition with orthogonality constant $Q$ is also weakly orthogonal
for every smaller constant $Q' \le Q$. -/
lemma IsWeaklyOrthogonalDecomp.of_le [MeasurableSpace X] {G : SimpleGraph X}
    {B : ℕ → Set X} {Q Q' : ℕ} (h : IsWeaklyOrthogonalDecomp G B Q) (hQ : Q' ≤ Q) :
    IsWeaklyOrthogonalDecomp G B Q' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun k R hR m hm hle ↦ ?_⟩
  exact h.2.2.2 k R hR m hm (hle.trans (Nat.cast_le.mpr hQ))

/-- Level-wise criterion for weak orthogonality of a $k$-nucleus $R$: if for every $m \ge n$
satisfying $\rho_G(R, B_m) \le Q$ we have $\rho_G(R, B_m) \le 1$, then whenever
$\rho_G(R, \bigcup_{m \ge n} B_m) \le Q$ (with $k \le n$), we have
$\rho_G(R, \bigcup_{m \ge n} B_m) = 1$. -/
theorem setEdist_tailUnion_eq_one_of_forall_setEdist_le_one {G : SimpleGraph X}
    {B : ℕ → Set X} {k n Q : ℕ} {R : Set X} (hR : IsNucleus G B k R) (hkn : k ≤ n)
    (hstep : ∀ m ≥ n, setEdist G R (B m) ≤ (Q : ℕ∞) → setEdist G R (B m) ≤ 1)
    (hle : setEdist G R (PaperLib.Descriptive.tailUnion B n) ≤ (Q : ℕ∞)) :
    setEdist G R (PaperLib.Descriptive.tailUnion B n) = 1 := by
  have hdisj : Disjoint R (PaperLib.Descriptive.tailUnion B n) := by
    refine Set.disjoint_left.mpr fun x hx hxt ↦ ?_
    exact (hR.subset hx) (PaperLib.Descriptive.tailUnion_anti B hkn hxt)
  have hne0 : setEdist G R (PaperLib.Descriptive.tailUnion B n) ≠ 0 := by
    rw [ne_eq, setEdist_eq_zero_iff, Set.not_nonempty_iff_eq_empty]
    exact hdisj.inter_eq
  obtain ⟨x, hx, y, hy, hxy⟩ := setEdist_le_natCast_iff.mp hle
  obtain ⟨m, hnm, hym⟩ := PaperLib.Descriptive.mem_tailUnion_iff.mp hy
  have hRmQ : setEdist G R (B m) ≤ (Q : ℕ∞) := (setEdist_le_edist hx hym).trans hxy
  have hRm1 : setEdist G R (B m) ≤ 1 := hstep m hnm hRmQ
  have htail1 : setEdist G R (PaperLib.Descriptive.tailUnion B n) ≤ 1 :=
    (setEdist_anti subset_rfl (PaperLib.Descriptive.subset_tailUnion B hnm)).trans hRm1
  exact le_antisymm htail1 (Order.one_le_iff_ne_zero.mpr hne0)

/-- A bounded geometry weakly orthogonal decomposition of a graph $G$ on $X$ with polygonal bound
$P$ and orthogonality constant $Q$: a weakly orthogonal decomposition with constant $Q$ in which
every $k$-nucleus $R$ is at distance $1$ from at most $P$ layers $B_m$ with $m \ge k$. -/
@[expose]
def IsBoundedGeometryWeaklyOrthogonalDecomp [MeasurableSpace X] (G : SimpleGraph X)
    (B : ℕ → Set X) (P Q : ℕ) : Prop :=
  IsWeaklyOrthogonalDecomp G B Q ∧
  ∀ k R, IsNucleus G B k R → {m : ℕ | k ≤ m ∧ setEdist G R (B m) = 1}.encard ≤ (P : ℕ∞)

/-- Unfolding equivalence for `PaperLib.SimpleGraph.IsBoundedGeometryWeaklyOrthogonalDecomp`. -/
lemma isBoundedGeometryWeaklyOrthogonalDecomp_iff [MeasurableSpace X] {G : SimpleGraph X}
    {B : ℕ → Set X} {P Q : ℕ} :
    IsBoundedGeometryWeaklyOrthogonalDecomp G B P Q ↔
      IsWeaklyOrthogonalDecomp G B Q ∧
      ∀ k R, IsNucleus G B k R → {m : ℕ | k ≤ m ∧ setEdist G R (B m) = 1}.encard ≤ (P : ℕ∞) :=
  Iff.rfl

/-- Monotonicity of `PaperLib.SimpleGraph.IsBoundedGeometryWeaklyOrthogonalDecomp`: increasing
$P$ and decreasing $Q$ preserves bounded geometry weak orthogonality. -/
lemma IsBoundedGeometryWeaklyOrthogonalDecomp.of_le [MeasurableSpace X] {G : SimpleGraph X}
    {B : ℕ → Set X} {P P' Q Q' : ℕ}
    (h : IsBoundedGeometryWeaklyOrthogonalDecomp G B P Q) (hP : P ≤ P') (hQ : Q' ≤ Q) :
    IsBoundedGeometryWeaklyOrthogonalDecomp G B P' Q' :=
  ⟨h.1.of_le hQ, fun k R hR ↦ (h.2 k R hR).trans (Nat.cast_le.mpr hP)⟩

end WeaklyOrthogonalDecomp

section WeaklyOrthogonalWitness

/-- Non-vacuity witness: for every $Q \in \mathbb{N}$, the $1$-dimensional integer lattice graph
`SimpleGraph.intLatticeGraph 1` (with the discrete measurable structure) admits a bounded
geometry weakly orthogonal decomposition with polygonal bound $P = 2$ and orthogonality
constant $Q$, given by the symmetric barriers $B_k = \{x : |x_0| = (k + 1)(Q + 2)\}$. -/
theorem exists_isBoundedGeometryWeaklyOrthogonalDecomp_intLatticeGraph_one (Q : ℕ) :
    ∃ B : ℕ → Set (Fin 1 → ℤ),
      IsBoundedGeometryWeaklyOrthogonalDecomp (intLatticeGraph 1) B 2 Q := by
  let S : ℕ := Q + 2
  let B : ℕ → Set (Fin 1 → ℤ) := fun k ↦ {x : Fin 1 → ℤ | (x 0).natAbs = (k + 1) * S}
  have hS_pos : 0 < S := by positivity
  -- Any nucleus R at level k is trapped in an open integer interval with endpoints at
  -- consecutive barrier coordinates.
  have htrap : ∀ (k : ℕ) (R : Set (Fin 1 → ℤ)),
      IsNucleus (intLatticeGraph 1) B k R →
      (∀ y ∈ R, (y 0).natAbs < (k + 1) * S) ∨
      (∃ m ≥ k,
        (∀ y ∈ R, (((m + 1) * S : ℕ) : ℤ) < y 0 ∧ y 0 < (((m + 2) * S : ℕ) : ℤ)) ∨
        (∀ y ∈ R, -(((m + 2) * S : ℕ) : ℤ) < y 0 ∧ y 0 < -(((m + 1) * S : ℕ) : ℤ))) := by
    intro k R hR
    obtain ⟨x₀, hx₀, rfl⟩ := hR
    have hx₀_not : ∀ m ≥ k, (x₀ 0).natAbs ≠ (m + 1) * S := by
      intro m hm heq
      exact hx₀ (PaperLib.Descriptive.mem_tailUnion_iff.mpr ⟨m, hm, heq⟩)
    by_cases hsmall : (x₀ 0).natAbs < (k + 1) * S
    · left
      intro y ⟨hy, hreach⟩
      obtain ⟨p⟩ := hreach
      have hbd := intLatticeGraph_one_mem_interval_of_walk
        (s := (PaperLib.Descriptive.tailUnion B k)ᶜ)
        (a := -(((k + 1) * S : ℕ) : ℤ)) (b := (((k + 1) * S : ℕ) : ℤ))
        (ha := fun z hz heq ↦ hz (PaperLib.Descriptive.mem_tailUnion_iff.mpr ⟨k, le_rfl, by
          change (z 0).natAbs = (k + 1) * S
          rw [heq, Int.natAbs_neg, Int.natAbs_natCast]⟩))
        (hb := fun z hz heq ↦ hz (PaperLib.Descriptive.mem_tailUnion_iff.mpr ⟨k, le_rfl, by
          change (z 0).natAbs = (k + 1) * S
          rw [heq, Int.natAbs_natCast]⟩))
        p (by dsimp only; omega)
      dsimp only at hbd
      omega
    · right
      have hge : (k + 1) * S ≤ (x₀ 0).natAbs := Nat.le_of_not_lt hsmall
      have hq_ge : k + 1 ≤ (x₀ 0).natAbs / S := (Nat.le_div_iff_mul_le hS_pos).mpr hge
      let m : ℕ := (x₀ 0).natAbs / S - 1
      have hm_ge : k ≤ m := by omega
      have hdiv : (x₀ 0).natAbs / S = m + 1 := by omega
      have hlo_le : (m + 1) * S ≤ (x₀ 0).natAbs := by
        rw [← hdiv]; exact Nat.div_mul_le_self _ _
      have hlo_lt : (m + 1) * S < (x₀ 0).natAbs :=
        lt_of_le_of_ne hlo_le (Ne.symm (hx₀_not m hm_ge))
      have hhi_lt : (x₀ 0).natAbs < (m + 2) * S := by
        have hlt := Nat.lt_div_mul_add hS_pos (a := (x₀ 0).natAbs)
        rw [hdiv] at hlt
        linarith
      refine ⟨m, hm_ge, ?_⟩
      by_cases hpos : 0 ≤ x₀ 0
      · left
        intro y ⟨hy, hreach⟩
        obtain ⟨p⟩ := hreach
        exact intLatticeGraph_one_mem_interval_of_walk
          (s := (PaperLib.Descriptive.tailUnion B k)ᶜ)
          (a := (((m + 1) * S : ℕ) : ℤ)) (b := (((m + 2) * S : ℕ) : ℤ))
          (ha := fun z hz heq ↦ hz (PaperLib.Descriptive.mem_tailUnion_iff.mpr ⟨m, hm_ge, by
            change (z 0).natAbs = (m + 1) * S
            rw [heq, Int.natAbs_natCast]⟩))
          (hb := fun z hz heq ↦ hz (PaperLib.Descriptive.mem_tailUnion_iff.mpr ⟨m + 1, by omega, by
            change (z 0).natAbs = (m + 1 + 1) * S
            rw [heq, Int.natAbs_natCast]⟩))
          p (by dsimp only; omega)
      · right
        intro y ⟨hy, hreach⟩
        obtain ⟨p⟩ := hreach
        exact intLatticeGraph_one_mem_interval_of_walk
          (s := (PaperLib.Descriptive.tailUnion B k)ᶜ)
          (a := -(((m + 2) * S : ℕ) : ℤ)) (b := -(((m + 1) * S : ℕ) : ℤ))
          (ha := fun z hz heq ↦ hz (PaperLib.Descriptive.mem_tailUnion_iff.mpr ⟨m + 1, by omega, by
            change (z 0).natAbs = (m + 1 + 1) * S
            rw [heq, Int.natAbs_neg, Int.natAbs_natCast]⟩))
          (hb := fun z hz heq ↦ hz (PaperLib.Descriptive.mem_tailUnion_iff.mpr ⟨m, hm_ge, by
            change (z 0).natAbs = (m + 1) * S
            rw [heq, Int.natAbs_neg, Int.natAbs_natCast]⟩))
          p (by dsimp only; omega)
  refine ⟨B, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro k
    exact MeasurableSet.of_discrete
  · intro k R hR
    rcases htrap k R hR with hcen | ⟨m, _, hpos | hneg⟩
    · exact finite_of_natAbs_le R ((k + 1) * S) fun y hy ↦ (hcen y hy).le
    · exact finite_of_natAbs_le R ((m + 2) * S) fun y hy ↦ by
        have ⟨h1, h2⟩ := hpos y hy; omega
    · exact finite_of_natAbs_le R ((m + 2) * S) fun y hy ↦ by
        have ⟨h1, h2⟩ := hneg y hy; omega
  · rw [PaperLib.Descriptive.iInter_tailUnion_eq_empty_iff]
    intro x
    refine ⟨(x 0).natAbs + 1, fun m hm hxm ↦ ?_⟩
    change (x 0).natAbs = (m + 1) * S at hxm
    have h1 : (m + 1) * 1 ≤ (m + 1) * S := Nat.mul_le_mul_left (m + 1) (by omega)
    omega
  · intro k R hR n hkn hle
    have hreach_open : ∀ (a b : ℤ) (y : Fin 1 → ℤ), y ∈ R → a < y 0 → y 0 < b →
        (∀ v : ℤ, a < v → v < b →
          (fun _ : Fin 1 ↦ v) ∈ (PaperLib.Descriptive.tailUnion B k)ᶜ) →
        ∀ t : ℤ, a < t → t < b → (fun _ : Fin 1 ↦ t) ∈ R := by
      intro a b y hyR ha hb havoid
      have hstep : ∀ u v : ℤ, (fun _ : Fin 1 ↦ u) ∈ R → a < v → v < b → |u - v| = 1 →
          (fun _ : Fin 1 ↦ v) ∈ R := fun u v hu hv1 hv2 huv ↦
        hR.mem_of_adj hu (havoid v hv1 hv2) ((intLatticeGraph_one_adj_iff _ _).mpr huv)
      have hup : ∀ d : ℕ, ∀ u : ℤ, (fun _ : Fin 1 ↦ u) ∈ R → a < u → u + d < b →
          (fun _ : Fin 1 ↦ u + d) ∈ R := by
        intro d
        induction d with
        | zero => intro u hu _ _; simpa using hu
        | succ d ih =>
          intro u hu h1 h2
          have hd := ih u hu h1 (by omega)
          exact hstep (u + d) (u + (d + 1 : ℕ)) hd (by omega) (by omega) (by
            rw [show (u + d) - (u + (d + 1 : ℕ)) = -1 by omega]; norm_num)
      have hdn : ∀ d : ℕ, ∀ u : ℤ, (fun _ : Fin 1 ↦ u) ∈ R → a < u - d → u < b →
          (fun _ : Fin 1 ↦ u - d) ∈ R := by
        intro d
        induction d with
        | zero => intro u hu _ _; simpa using hu
        | succ d ih =>
          intro u hu h1 h2
          have hd := ih u hu (by omega) h2
          exact hstep (u - d) (u - (d + 1 : ℕ)) hd (by omega) (by omega) (by
            rw [show (u - d) - (u - (d + 1 : ℕ)) = 1 by omega]; norm_num)
      intro t ht1 ht2
      have hyR' : (fun _ : Fin 1 ↦ y 0) ∈ R := by
        rwa [show (fun _ : Fin 1 ↦ y 0) = y from funext fun i ↦ by rw [Fin.eq_zero i]]
      by_cases hle' : y 0 ≤ t
      · have hd := hup (t - y 0).toNat (y 0) hyR' (by omega) (by omega)
        rwa [show (fun _ : Fin 1 ↦ y 0 + ((t - y 0).toNat : ℤ)) = (fun _ : Fin 1 ↦ t) from
          funext fun _ ↦ by omega] at hd
      · have hd := hdn (y 0 - t).toNat (y 0) hyR' (by omega) (by omega)
        rwa [show (fun _ : Fin 1 ↦ y 0 - ((y 0 - t).toNat : ℤ)) = (fun _ : Fin 1 ↦ t) from
          funext fun _ ↦ by omega] at hd
    have hed_one : ∀ (j : ℕ) (w b : ℤ), (fun _ : Fin 1 ↦ w) ∈ R →
        b.natAbs = (j + 1) * S → |w - b| = 1 → setEdist (intLatticeGraph 1) R (B j) ≤ 1 := by
      intro j w b hw hb habs
      have hbB : (fun _ : Fin 1 ↦ b) ∈ B j := hb
      have hadj : (intLatticeGraph 1).Adj (fun _ : Fin 1 ↦ w) (fun _ : Fin 1 ↦ b) :=
        (intLatticeGraph_one_adj_iff _ _).mpr habs
      exact (setEdist_le_edist hw hbB).trans (le_of_eq (edist_eq_one_iff_adj.mpr hadj))
    refine setEdist_tailUnion_eq_one_of_forall_setEdist_le_one hR hkn (fun j hnj hjQ ↦ ?_) hle
    have hkj : k ≤ j := hkn.trans hnj
    obtain ⟨y, hyR, z, hzB, hyz⟩ := setEdist_le_natCast_iff.mp hjQ
    rw [intLatticeGraph_one_edist_eq] at hyz
    have hyz_nat : (y 0 - z 0).natAbs ≤ Q := Nat.cast_le.mp hyz
    have hz_eq : (z 0).natAbs = (j + 1) * S := hzB
    rcases htrap k R hR with hcen | ⟨m, hkm, hpos | hneg⟩
    · have hy_lt : (y 0).natAbs < (k + 1) * S := hcen y hyR
      have hjk : j = k := by
        by_contra hne
        have hgt : k + 1 ≤ j := by omega
        have hdiff : (k + 1) * S + S ≤ (j + 1) * S := by nlinarith
        omega
      subst j
      have hreach := hreach_open (-(((k + 1) * S : ℕ) : ℤ)) (((k + 1) * S : ℕ) : ℤ) y hyR
        (by omega) (by omega) fun v hv1 hv2 hmem ↦ by
          obtain ⟨r, hrk, hrv⟩ := PaperLib.Descriptive.mem_tailUnion_iff.mp hmem
          change v.natAbs = (r + 1) * S at hrv
          have : (k + 1) * S ≤ (r + 1) * S := Nat.mul_le_mul_right S (by omega)
          omega
      have hwR := hreach ((((k + 1) * S : ℕ) : ℤ) - 1) (by omega) (by omega)
      exact hed_one k ((((k + 1) * S : ℕ) : ℤ) - 1) (((k + 1) * S : ℕ) : ℤ) hwR
        (Int.natAbs_natCast _) (by norm_num)
    · have ⟨hy1, hy2⟩ := hpos y hyR
      have hj_cases : j = m ∨ j = m + 1 := by
        by_contra hne
        push Not at hne
        rcases lt_or_gt_of_ne hne.1 with hlt | hgt
        · have h1 : (j + 1) * S + S ≤ (m + 1) * S := by nlinarith
          omega
        · have hge : m + 2 ≤ j := by omega
          have h1 : (m + 2) * S + S ≤ (j + 1) * S := by nlinarith
          omega
      have hreach := hreach_open (((m + 1) * S : ℕ) : ℤ) (((m + 2) * S : ℕ) : ℤ) y hyR
        hy1 hy2 fun v hv1 hv2 hmem ↦ by
          obtain ⟨r, _, hrv⟩ := PaperLib.Descriptive.mem_tailUnion_iff.mp hmem
          change v.natAbs = (r + 1) * S at hrv
          have hvn : (m + 1) * S < v.natAbs ∧ v.natAbs < (m + 2) * S := by omega
          have hr1 : m + 1 < r + 1 := by nlinarith
          have hr2 : r + 1 < m + 2 := by nlinarith
          omega
      have hS2 : 2 ≤ S := by omega
      rcases hj_cases with rfl | rfl
      · have hwR := hreach ((((j + 1) * S : ℕ) : ℤ) + 1) (by omega) (by
          have : (j + 1) * S + 1 < (j + 2) * S := by nlinarith
          omega)
        exact hed_one j ((((j + 1) * S : ℕ) : ℤ) + 1) (((j + 1) * S : ℕ) : ℤ) hwR
          (Int.natAbs_natCast _) (by norm_num)
      · have hwR := hreach ((((m + 2) * S : ℕ) : ℤ) - 1) (by
          have : (m + 1) * S + 1 < (m + 2) * S := by nlinarith
          omega) (by omega)
        exact hed_one (m + 1) ((((m + 2) * S : ℕ) : ℤ) - 1) (((m + 2) * S : ℕ) : ℤ) hwR
          (by simpa [Nat.add_assoc] using Int.natAbs_natCast ((m + 2) * S)) (by norm_num)
    · have ⟨hy1, hy2⟩ := hneg y hyR
      have hj_cases : j = m ∨ j = m + 1 := by
        by_contra hne
        push Not at hne
        rcases lt_or_gt_of_ne hne.1 with hlt | hgt
        · have h1 : (j + 1) * S + S ≤ (m + 1) * S := by nlinarith
          omega
        · have hge : m + 2 ≤ j := by omega
          have h1 : (m + 2) * S + S ≤ (j + 1) * S := by nlinarith
          omega
      have hreach := hreach_open (-(((m + 2) * S : ℕ) : ℤ)) (-(((m + 1) * S : ℕ) : ℤ)) y hyR
        hy1 hy2 fun v hv1 hv2 hmem ↦ by
          obtain ⟨r, _, hrv⟩ := PaperLib.Descriptive.mem_tailUnion_iff.mp hmem
          change v.natAbs = (r + 1) * S at hrv
          have hvn : (m + 1) * S < v.natAbs ∧ v.natAbs < (m + 2) * S := by omega
          have hr1 : m + 1 < r + 1 := by nlinarith
          have hr2 : r + 1 < m + 2 := by nlinarith
          omega
      have hS2 : 2 ≤ S := by omega
      rcases hj_cases with rfl | rfl
      · have hwR := hreach (-(((j + 1) * S : ℕ) : ℤ) - 1) (by
          have : (j + 1) * S + 1 < (j + 2) * S := by nlinarith
          omega) (by omega)
        exact hed_one j (-(((j + 1) * S : ℕ) : ℤ) - 1) (-(((j + 1) * S : ℕ) : ℤ)) hwR
          (by rw [Int.natAbs_neg, Int.natAbs_natCast]) (by ring_nf; norm_num)
      · have hwR := hreach (-(((m + 2) * S : ℕ) : ℤ) + 1) (by omega) (by
          have : (m + 1) * S + 1 < (m + 2) * S := by nlinarith
          omega)
        exact hed_one (m + 1) (-(((m + 2) * S : ℕ) : ℤ) + 1) (-(((m + 2) * S : ℕ) : ℤ)) hwR
          (by rw [Int.natAbs_neg, Int.natAbs_natCast]) (by ring_nf; norm_num)
  · intro k R hR
    have hencard_pair : ∀ a b : ℕ, ({a, b} : Set ℕ).encard ≤ (2 : ℕ∞) := fun a b ↦
      calc
        ({a, b} : Set ℕ).encard ≤ ({b} : Set ℕ).encard + 1 := Set.encard_insert_le {b} a
        _ = 2 := by rw [Set.encard_singleton]; norm_num
    rcases htrap k R hR with hcen | ⟨m, _, hpos | hneg⟩
    · have hsub : {j : ℕ | k ≤ j ∧ setEdist (intLatticeGraph 1) R (B j) = 1} ⊆ {k} := by
        intro j ⟨hkj, hj1⟩
        have hle1 : setEdist (intLatticeGraph 1) R (B j) ≤ ((1 : ℕ) : ℕ∞) := by simp [hj1]
        obtain ⟨y, hyR, z, hzB, hyz⟩ := setEdist_le_natCast_iff.mp hle1
        rw [intLatticeGraph_one_edist_eq] at hyz
        have hyz_nat : (y 0 - z 0).natAbs ≤ 1 := Nat.cast_le.mp hyz
        have hy_lt : (y 0).natAbs < (k + 1) * S := hcen y hyR
        have hz_eq : (z 0).natAbs = (j + 1) * S := hzB
        by_contra hne
        simp only [Set.mem_singleton_iff] at hne
        have hgt : k + 1 ≤ j := by omega
        have hdiff : (k + 1) * S + S ≤ (j + 1) * S := by nlinarith
        omega
      calc
        {j : ℕ | k ≤ j ∧ setEdist (intLatticeGraph 1) R (B j) = 1}.encard
            ≤ ({k} : Set ℕ).encard := Set.encard_le_encard hsub
        _ = 1 := Set.encard_singleton k
        _ ≤ (2 : ℕ∞) := by norm_num
    · have hsub : {j : ℕ | k ≤ j ∧ setEdist (intLatticeGraph 1) R (B j) = 1} ⊆ {m, m + 1} := by
        intro j ⟨_, hj1⟩
        have hle1 : setEdist (intLatticeGraph 1) R (B j) ≤ ((1 : ℕ) : ℕ∞) := by simp [hj1]
        obtain ⟨y, hyR, z, hzB, hyz⟩ := setEdist_le_natCast_iff.mp hle1
        rw [intLatticeGraph_one_edist_eq] at hyz
        have hyz_nat : (y 0 - z 0).natAbs ≤ 1 := Nat.cast_le.mp hyz
        have ⟨hy1, hy2⟩ := hpos y hyR
        have hz_eq : (z 0).natAbs = (j + 1) * S := hzB
        by_contra hne
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
        rcases lt_or_gt_of_ne hne.1 with hlt | hgt
        · have h1 : (j + 1) * S + S ≤ (m + 1) * S := by nlinarith
          omega
        · have hge : m + 2 ≤ j := by omega
          have h1 : (m + 2) * S + S ≤ (j + 1) * S := by nlinarith
          omega
      exact (Set.encard_le_encard hsub).trans (hencard_pair m (m + 1))
    · have hsub : {j : ℕ | k ≤ j ∧ setEdist (intLatticeGraph 1) R (B j) = 1} ⊆ {m, m + 1} := by
        intro j ⟨_, hj1⟩
        have hle1 : setEdist (intLatticeGraph 1) R (B j) ≤ ((1 : ℕ) : ℕ∞) := by simp [hj1]
        obtain ⟨y, hyR, z, hzB, hyz⟩ := setEdist_le_natCast_iff.mp hle1
        rw [intLatticeGraph_one_edist_eq] at hyz
        have hyz_nat : (y 0 - z 0).natAbs ≤ 1 := Nat.cast_le.mp hyz
        have ⟨hy1, hy2⟩ := hneg y hyR
        have hz_eq : (z 0).natAbs = (j + 1) * S := hzB
        by_contra hne
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
        rcases lt_or_gt_of_ne hne.1 with hlt | hgt
        · have h1 : (j + 1) * S + S ≤ (m + 1) * S := by nlinarith
          omega
        · have hge : m + 2 ≤ j := by omega
          have h1 : (m + 2) * S + S ≤ (j + 1) * S := by nlinarith
          omega
      exact (Set.encard_le_encard hsub).trans (hencard_pair m (m + 1))

end WeaklyOrthogonalWitness

/-! ### Section 4: Partial Sub-Equivalence Relations and Toast Structures -/

section PartialSubEquivAndToast

variable {X : Type*}

/-- A partial sub-equivalence relation of the connected-component equivalence relation of a
simple graph $G$: an equivalence relation given by its graph `graph ⊆ X × X`, supported on a subset
`dom ⊆ X`, whose related pairs are reachable in $G$. -/
@[ext]
structure PartialSubEquiv (G : SimpleGraph X) where
  /-- The domain of the partial equivalence relation. -/
  dom : Set X
  /-- The graph of the binary equivalence relation on `dom` (contained in `dom ×ˢ dom`). -/
  graph : Set (X × X)
  /-- Every related pair lies in the same connected component of `G`. -/
  sub_reachable : ∀ ⦃x y : X⦄, (x, y) ∈ graph → G.Reachable x y
  /-- Related elements belong to the domain on the left. -/
  mem_dom_left : ∀ ⦃x y : X⦄, (x, y) ∈ graph → x ∈ dom
  /-- Reflexivity on the domain. -/
  refl_on : ∀ ⦃x : X⦄, x ∈ dom → (x, x) ∈ graph
  /-- Symmetry of the relation. -/
  symm' : ∀ ⦃x y : X⦄, (x, y) ∈ graph → (y, x) ∈ graph
  /-- Transitivity of the relation. -/
  trans' : ∀ ⦃x y z : X⦄, (x, y) ∈ graph → (y, z) ∈ graph → (x, z) ∈ graph

namespace PartialSubEquiv

/-- The binary relation underlying a partial sub-equivalence relation `T`. -/
@[expose]
def rel {G : SimpleGraph X} (T : PartialSubEquiv G) (x y : X) : Prop :=
  (x, y) ∈ T.graph

/-- Membership characterization for `PaperLib.SimpleGraph.PartialSubEquiv.rel`. -/
@[grind =]
lemma rel_iff {G : SimpleGraph X} {T : PartialSubEquiv G} {x y : X} :
    T.rel x y ↔ (x, y) ∈ T.graph := Iff.rfl

/-- The equivalence class of a vertex $x \in X$ under a partial sub-equivalence relation $T$. -/
@[expose]
def classOf {G : SimpleGraph X} (T : PartialSubEquiv G) (x : X) : Set X :=
  {y : X | T.rel x y}

/-- Definitional unfolding of `PaperLib.SimpleGraph.PartialSubEquiv.classOf`. -/
lemma classOf_def {G : SimpleGraph X} (T : PartialSubEquiv G) (x : X) :
    T.classOf x = {y : X | T.rel x y} := rfl

/-- Membership characterization for `PaperLib.SimpleGraph.PartialSubEquiv.classOf`. -/
@[simp, grind =]
lemma mem_classOf_iff {G : SimpleGraph X} {T : PartialSubEquiv G} {x y : X} :
    y ∈ T.classOf x ↔ T.rel x y := Iff.rfl

/-- Related elements belong to the domain on the right. -/
lemma mem_dom_right {G : SimpleGraph X} {T : PartialSubEquiv G} {x y : X}
    (h : T.rel x y) : y ∈ T.dom :=
  T.mem_dom_left (T.symm' h)

/-- Every element of `T.dom` belongs to its own equivalence class. -/
lemma mem_classOf_self {G : SimpleGraph X} {T : PartialSubEquiv G} {x : X}
    (hx : x ∈ T.dom) : x ∈ T.classOf x :=
  T.refl_on hx

/-- A vertex belongs to `T.dom` if and only if it is related to itself under `T`. -/
lemma mem_dom_iff_rel_self {G : SimpleGraph X} {T : PartialSubEquiv G} {x : X} :
    x ∈ T.dom ↔ T.rel x x :=
  ⟨fun hx ↦ T.refl_on hx, fun h ↦ T.mem_dom_left h⟩

/-- Related elements have identical equivalence classes. -/
lemma classOf_eq_of_rel {G : SimpleGraph X} {T : PartialSubEquiv G} {x y : X}
    (h : T.rel x y) : T.classOf x = T.classOf y := by
  ext z
  exact ⟨fun hxz ↦ T.trans' (T.symm' h) hxz, fun hyz ↦ T.trans' h hyz⟩

/-- Every equivalence class of $T$ is contained in `T.dom`. -/
lemma classOf_subset_dom {G : SimpleGraph X} (T : PartialSubEquiv G) (x : X) :
    T.classOf x ⊆ T.dom :=
  fun _ hy ↦ T.mem_dom_right hy

/-- Any two equivalence classes of a partial sub-equivalence relation are either equal or
disjoint. -/
lemma classOf_eq_or_disjoint {G : SimpleGraph X} (T : PartialSubEquiv G) (x y : X) :
    T.classOf x = T.classOf y ∨ Disjoint (T.classOf x) (T.classOf y) := by
  by_cases hne : (T.classOf x ∩ T.classOf y).Nonempty
  · left
    obtain ⟨z, hxz, hyz⟩ := hne
    exact T.classOf_eq_of_rel (T.trans' hxz (T.symm' hyz))
  · right
    exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne)

/-- A partial sub-equivalence relation $T$ is Borel if its domain is measurable in $X$ and its
graph $\{(x, y) \mid T.\mathrm{rel}\;x\;y\}$ is measurable in $X \times X$. -/
@[expose]
def IsBorel [MeasurableSpace X] {G : SimpleGraph X} (T : PartialSubEquiv G) : Prop :=
  MeasurableSet T.dom ∧ MeasurableSet {p : X × X | T.rel p.1 p.2}

/-- Unfolding equivalence for `PaperLib.SimpleGraph.PartialSubEquiv.IsBorel`. -/
lemma isBorel_iff [MeasurableSpace X] {G : SimpleGraph X} {T : PartialSubEquiv G} :
    T.IsBorel ↔ MeasurableSet T.dom ∧ MeasurableSet {p : X × X | T.rel p.1 p.2} := Iff.rfl

/-- A partial sub-equivalence relation $T$ is clopen if its domain is clopen in $X$ and its
graph $\{(x, y) \mid T.\mathrm{rel}\;x\;y\}$ is clopen in $X \times X$. -/
@[expose]
def IsClopen [TopologicalSpace X] {G : SimpleGraph X} (T : PartialSubEquiv G) : Prop :=
  _root_.IsClopen T.dom ∧ _root_.IsClopen {p : X × X | T.rel p.1 p.2}

/-- Unfolding equivalence for `PaperLib.SimpleGraph.PartialSubEquiv.IsClopen`. -/
lemma isClopen_iff [TopologicalSpace X] {G : SimpleGraph X} {T : PartialSubEquiv G} :
    T.IsClopen ↔ _root_.IsClopen T.dom ∧ _root_.IsClopen {p : X × X | T.rel p.1 p.2} := Iff.rfl

/-- On a second-countable Borel space, every clopen partial sub-equivalence relation is Borel. -/
lemma IsClopen.isBorel [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] {G : SimpleGraph X} {T : PartialSubEquiv G} (hT : T.IsClopen) :
    T.IsBorel :=
  ⟨hT.1.isOpen.measurableSet, hT.2.isOpen.measurableSet⟩

end PartialSubEquiv

/-- An unlayered toast on a simple graph $G$: a sequence $T : \mathbb{N} \to
\mathrm{PartialSubEquiv}\,G$ such that
1. every class `(T n).classOf x` is finite;
2. $\bigcup_n (T_n).\mathrm{dom} = X$;
3. whenever $n < m$ and a $T_n$-class $C$ meets a $T_m$-class $C'$, we have $C \subseteq C'$;
4. every $T_n$-class $C$ (with $x \in (T_n).\mathrm{dom}$) is contained in $C' \setminus
   \partial_G C'$ for some $m > n$ and some $T_m$-class $C'$. -/
@[expose]
def IsUnlayeredToast (G : SimpleGraph X) (T : ℕ → PartialSubEquiv G) : Prop :=
  (∀ n x, ((T n).classOf x).Finite) ∧
  (⋃ n : ℕ, (T n).dom) = Set.univ ∧
  (∀ ⦃n m : ℕ⦄, n < m → ∀ x ∈ (T n).dom, ∀ y ∈ (T m).dom,
    ((T n).classOf x ∩ (T m).classOf y).Nonempty → (T n).classOf x ⊆ (T m).classOf y) ∧
  (∀ n : ℕ, ∀ x ∈ (T n).dom, ∃ m > n, ∃ y ∈ (T m).dom,
    (T n).classOf x ⊆ (T m).classOf y \ G.innerVertexBoundary ((T m).classOf y))

/-- Unfolding equivalence for `PaperLib.SimpleGraph.IsUnlayeredToast`. -/
lemma isUnlayeredToast_iff {G : SimpleGraph X} {T : ℕ → PartialSubEquiv G} :
    IsUnlayeredToast G T ↔
      (∀ n x, ((T n).classOf x).Finite) ∧
      (⋃ n : ℕ, (T n).dom) = Set.univ ∧
      (∀ ⦃n m : ℕ⦄, n < m → ∀ x ∈ (T n).dom, ∀ y ∈ (T m).dom,
        ((T n).classOf x ∩ (T m).classOf y).Nonempty → (T n).classOf x ⊆ (T m).classOf y) ∧
      (∀ n : ℕ, ∀ x ∈ (T n).dom, ∃ m > n, ∃ y ∈ (T m).dom,
        (T n).classOf x ⊆ (T m).classOf y \ G.innerVertexBoundary ((T m).classOf y)) :=
  Iff.rfl

/-- A layered toast on a simple graph $G$: as in `PaperLib.SimpleGraph.IsUnlayeredToast`, except
that every $T_n$-class $C$ is contained in $C' \setminus \partial_G C'$ at the immediately
following level $n + 1$. -/
@[expose]
def IsLayeredToast (G : SimpleGraph X) (T : ℕ → PartialSubEquiv G) : Prop :=
  (∀ n x, ((T n).classOf x).Finite) ∧
  (⋃ n : ℕ, (T n).dom) = Set.univ ∧
  (∀ ⦃n m : ℕ⦄, n < m → ∀ x ∈ (T n).dom, ∀ y ∈ (T m).dom,
    ((T n).classOf x ∩ (T m).classOf y).Nonempty → (T n).classOf x ⊆ (T m).classOf y) ∧
  (∀ n : ℕ, ∀ x ∈ (T n).dom, ∃ y ∈ (T (n + 1)).dom,
    (T n).classOf x ⊆ (T (n + 1)).classOf y \ G.innerVertexBoundary ((T (n + 1)).classOf y))

/-- Unfolding equivalence for `PaperLib.SimpleGraph.IsLayeredToast`. -/
lemma isLayeredToast_iff {G : SimpleGraph X} {T : ℕ → PartialSubEquiv G} :
    IsLayeredToast G T ↔
      (∀ n x, ((T n).classOf x).Finite) ∧
      (⋃ n : ℕ, (T n).dom) = Set.univ ∧
      (∀ ⦃n m : ℕ⦄, n < m → ∀ x ∈ (T n).dom, ∀ y ∈ (T m).dom,
        ((T n).classOf x ∩ (T m).classOf y).Nonempty → (T n).classOf x ⊆ (T m).classOf y) ∧
      (∀ n : ℕ, ∀ x ∈ (T n).dom, ∃ y ∈ (T (n + 1)).dom,
        (T n).classOf x ⊆ (T (n + 1)).classOf y \ G.innerVertexBoundary ((T (n + 1)).classOf y)) :=
  Iff.rfl

/-- Every layered toast is an unlayered toast. -/
lemma IsLayeredToast.isUnlayeredToast {G : SimpleGraph X} {T : ℕ → PartialSubEquiv G}
    (h : IsLayeredToast G T) : IsUnlayeredToast G T :=
  ⟨h.1, h.2.1, h.2.2.1, fun n x hx ↦
    let ⟨y, hy, hsub⟩ := h.2.2.2 n x hx
    ⟨n + 1, Nat.lt_succ_self n, y, hy, hsub⟩⟩

/-- A Borel unlayered toast on a simple graph $G$: an unlayered toast whose constituent partial
sub-equivalence relations are all Borel. -/
@[expose]
def IsBorelUnlayeredToast [MeasurableSpace X] (G : SimpleGraph X)
    (T : ℕ → PartialSubEquiv G) : Prop :=
  IsUnlayeredToast G T ∧ ∀ n : ℕ, (T n).IsBorel

/-- Unfolding equivalence for `PaperLib.SimpleGraph.IsBorelUnlayeredToast`. -/
lemma isBorelUnlayeredToast_iff [MeasurableSpace X] {G : SimpleGraph X}
    {T : ℕ → PartialSubEquiv G} :
    IsBorelUnlayeredToast G T ↔ IsUnlayeredToast G T ∧ ∀ n : ℕ, (T n).IsBorel := Iff.rfl

/-- A Borel layered toast on a simple graph $G$: a layered toast whose constituent partial
sub-equivalence relations are all Borel. -/
@[expose]
def IsBorelLayeredToast [MeasurableSpace X] (G : SimpleGraph X)
    (T : ℕ → PartialSubEquiv G) : Prop :=
  IsLayeredToast G T ∧ ∀ n : ℕ, (T n).IsBorel

/-- Unfolding equivalence for `PaperLib.SimpleGraph.IsBorelLayeredToast`. -/
lemma isBorelLayeredToast_iff [MeasurableSpace X] {G : SimpleGraph X}
    {T : ℕ → PartialSubEquiv G} :
    IsBorelLayeredToast G T ↔ IsLayeredToast G T ∧ ∀ n : ℕ, (T n).IsBorel := Iff.rfl

/-- Every Borel layered toast is a Borel unlayered toast. -/
lemma IsBorelLayeredToast.isBorelUnlayeredToast [MeasurableSpace X] {G : SimpleGraph X}
    {T : ℕ → PartialSubEquiv G} (h : IsBorelLayeredToast G T) :
    IsBorelUnlayeredToast G T :=
  ⟨h.1.isUnlayeredToast, h.2⟩

/-- A continuous unlayered toast on a simple graph $G$ over a topological space $X$: an unlayered
toast whose constituent partial sub-equivalence relations are all clopen. -/
@[expose]
def IsContinuousUnlayeredToast [TopologicalSpace X] (G : SimpleGraph X)
    (T : ℕ → PartialSubEquiv G) : Prop :=
  IsUnlayeredToast G T ∧ ∀ n : ℕ, (T n).IsClopen

/-- Unfolding equivalence for `PaperLib.SimpleGraph.IsContinuousUnlayeredToast`. -/
lemma isContinuousUnlayeredToast_iff [TopologicalSpace X] {G : SimpleGraph X}
    {T : ℕ → PartialSubEquiv G} :
    IsContinuousUnlayeredToast G T ↔ IsUnlayeredToast G T ∧ ∀ n : ℕ, (T n).IsClopen := Iff.rfl

/-- On a second-countable Borel space, every continuous unlayered toast is a Borel unlayered
toast. -/
lemma IsContinuousUnlayeredToast.isBorelUnlayeredToast [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {G : SimpleGraph X}
    {T : ℕ → PartialSubEquiv G} (h : IsContinuousUnlayeredToast G T) :
    IsBorelUnlayeredToast G T :=
  ⟨h.1, fun n ↦ (h.2 n).isBorel⟩

/-- A continuous layered toast on a simple graph $G$ over a topological space $X$: a layered
toast whose constituent partial sub-equivalence relations are all clopen. -/
@[expose]
def IsContinuousLayeredToast [TopologicalSpace X] (G : SimpleGraph X)
    (T : ℕ → PartialSubEquiv G) : Prop :=
  IsLayeredToast G T ∧ ∀ n : ℕ, (T n).IsClopen

/-- Unfolding equivalence for `PaperLib.SimpleGraph.IsContinuousLayeredToast`. -/
lemma isContinuousLayeredToast_iff [TopologicalSpace X] {G : SimpleGraph X}
    {T : ℕ → PartialSubEquiv G} :
    IsContinuousLayeredToast G T ↔ IsLayeredToast G T ∧ ∀ n : ℕ, (T n).IsClopen := Iff.rfl

/-- Every continuous layered toast is a continuous unlayered toast. -/
lemma IsContinuousLayeredToast.isContinuousUnlayeredToast [TopologicalSpace X]
    {G : SimpleGraph X} {T : ℕ → PartialSubEquiv G} (h : IsContinuousLayeredToast G T) :
    IsContinuousUnlayeredToast G T :=
  ⟨h.1.isUnlayeredToast, h.2⟩

/-- On a second-countable Borel space, every continuous layered toast is a Borel layered
toast. -/
lemma IsContinuousLayeredToast.isBorelLayeredToast [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {G : SimpleGraph X}
    {T : ℕ → PartialSubEquiv G} (h : IsContinuousLayeredToast G T) :
    IsBorelLayeredToast G T :=
  ⟨h.1, fun n ↦ (h.2 n).isBorel⟩

/-- Non-vacuity witness: the $1$-dimensional integer lattice graph `SimpleGraph.intLatticeGraph 1`
admits a Borel layered toast, given by nested centered intervals $[-n, n]$ each forming a single
equivalence class. -/
theorem exists_isBorelLayeredToast_intLatticeGraph_one :
    ∃ T : ℕ → PartialSubEquiv (intLatticeGraph 1),
      IsBorelLayeredToast (intLatticeGraph 1) T := by
  let box : ℕ → Set (Fin 1 → ℤ) := fun n ↦ {x : Fin 1 → ℤ | (x 0).natAbs ≤ n}
  let T : ℕ → PartialSubEquiv (intLatticeGraph 1) := fun n ↦
    { dom := box n
      graph := {p : (Fin 1 → ℤ) × (Fin 1 → ℤ) | p.1 ∈ box n ∧ p.2 ∈ box n}
      sub_reachable := fun x y _ ↦ (connected_intLatticeGraph 1) x y
      mem_dom_left := fun _ _ h ↦ h.1
      refl_on := fun _ hx ↦ ⟨hx, hx⟩
      symm' := fun _ _ h ↦ ⟨h.2, h.1⟩
      trans' := fun _ _ _ h1 h2 ↦ ⟨h1.1, h2.2⟩ }
  have hclass : ∀ n (x : Fin 1 → ℤ), x ∈ box n → (T n).classOf x = box n := by
    intro n x hx
    ext y
    exact ⟨fun hy ↦ hy.2, fun hy ↦ ⟨hx, hy⟩⟩
  refine ⟨T, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro n x
    refine Set.Finite.subset (Finset.finite_toSet (_root_.Combinatorics.Grid.intLInfBall 0 n))
      fun y hy ↦ ?_
    rw [Finset.mem_coe, _root_.Combinatorics.Grid.mem_intLInfBall,
      _root_.Combinatorics.Grid.intLInfDist_zero_left,
      _root_.Combinatorics.Grid.intLInfNorm_le_iff]
    intro i
    rw [Fin.eq_zero i]
    exact hy.2
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨(x 0).natAbs, show (x 0).natAbs ≤ (x 0).natAbs from le_rfl⟩
  · intro n m hnm x hx y hy _
    rw [hclass n x hx, hclass m y hy]
    intro z hz
    exact le_trans hz hnm.le
  · intro n x hx
    have h0 : (0 : Fin 1 → ℤ) ∈ (T (n + 1)).dom := by
      change ((0 : ℤ)).natAbs ≤ n + 1
      simp
    refine ⟨0, h0, ?_⟩
    rw [hclass n x hx, hclass (n + 1) 0 h0]
    intro z hz
    refine ⟨le_trans hz (Nat.le_succ n), ?_⟩
    intro hbd
    obtain ⟨_, w, hw, hadj⟩ := (mem_innerVertexBoundary ..).mp hbd
    have habs : |z 0 - w 0| = 1 := (intLatticeGraph_one_adj_iff z w).mp hadj
    have hzn : (z 0).natAbs ≤ n := hz
    have hwn : ¬ (w 0).natAbs ≤ n + 1 := hw
    simp only [← Int.natCast_natAbs] at habs
    omega
  · intro n
    exact ⟨MeasurableSet.of_discrete, MeasurableSet.of_discrete⟩

end PartialSubEquivAndToast

end SimpleGraph

end PaperLib
