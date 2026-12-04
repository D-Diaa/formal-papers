module

public import PaperLib.Combinatorics.SubmodularHypergraph.MinimaxSpectrum

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong and Weak Nodal Domains and Nodal Energy Inequalities

This file defines strong and weak nodal domains and their induced nodal subspaces `Ξ(x)` and `ξ(x)`
for vectors on a finite submodular hypergraph `G`, establishes `ξ(x) ≤ Ξ(x)` and exact dimension
identities, proves the two-point power inequality with equality characterization, and proves the
submodular nodal energy bound `Q_p(y) ≤ λ ‖y‖_{ℓ_p,μ}^p` across `Ξ(x)` and `ξ(x)` via an internal
`eComp` clique subgradient decomposition.

## Main declarations

* `SubmodularHypergraph.restrictVec`, `SubmodularHypergraph.posSupport`,
  `SubmodularHypergraph.negSupport`, `SubmodularHypergraph.zeroSupport`,
  `SubmodularHypergraph.nonnegSupport`, `SubmodularHypergraph.nonposSupport`.
* `SubmodularHypergraph.IsSubgraphConnected`, `SubmodularHypergraph.IsMaxConnComponent`,
  `SubmodularHypergraph.posStrongNodalDomains`, `SubmodularHypergraph.negStrongNodalDomains`,
  `SubmodularHypergraph.strongNodalDomains`, `SubmodularHypergraph.posWeakNodalDomains`,
  `SubmodularHypergraph.negWeakNodalDomains`, `SubmodularHypergraph.weakNodalDomains`,
  `SubmodularHypergraph.strongNodalSpace`, `SubmodularHypergraph.weakNodalSpace`.
* `SubmodularHypergraph.finrank_strongNodalSpace`, `SubmodularHypergraph.finrank_weakNodalSpace`,
  `SubmodularHypergraph.weakNodalSpace_le_strongNodalSpace`,
  `SubmodularHypergraph.pDirichlet_le_of_mem_strongNodalSpace`,
  `SubmodularHypergraph.pDirichlet_le_of_mem_weakNodalSpace`,
  `SubmodularHypergraph.pDirichlet_one_eq_of_sameSign_strongNodal`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Finset InnerProductSpace Pointwise

namespace SubmodularHypergraph

/-! ### Coordinate restriction and maximal induced connected components -/

section RestrictionAndComponents

/-- Coordinate restriction `(x|_A)_v = x_v` for `v ∈ A` and `0` for `v ∉ A`. -/
def restrictVec {W : Type*} [DecidableEq W] (x : W → ℝ) (A : Finset W) (v : W) : ℝ :=
  if v ∈ A then x v else 0

/-- Definitional formula for `SubmodularHypergraph.restrictVec`. -/
theorem restrictVec_def {W : Type*} [DecidableEq W] (x : W → ℝ) (A : Finset W) (v : W) :
    restrictVec x A v = (if v ∈ A then x v else 0) := rfl

@[simp]
theorem restrictVec_of_mem {W : Type*} [DecidableEq W] (x : W → ℝ) {A : Finset W} {v : W}
    (hv : v ∈ A) : restrictVec x A v = x v := by
  simp [restrictVec_def, hv]

@[simp]
theorem restrictVec_of_notMem {W : Type*} [DecidableEq W] (x : W → ℝ) {A : Finset W} {v : W}
    (hv : v ∉ A) : restrictVec x A v = 0 := by
  simp [restrictVec_def, hv]

/-- Iterated restriction `restrictVec (restrictVec x A) B = restrictVec x (A ∩ B)`. -/
theorem restrictVec_restrictVec {W : Type*} [DecidableEq W] (x : W → ℝ) (A B : Finset W) :
    restrictVec (restrictVec x A) B = restrictVec x (A ∩ B) := by
  ext v
  by_cases hvA : v ∈ A <;> by_cases hvB : v ∈ B <;> simp [hvA, hvB]

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SubmodularHypergraph V)

/-- Subset `A` is internally connected inside the induced subgraph `G.effectiveGraph.induce P`. -/
def IsSubgraphConnected (P A : Finset V) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, ∃ (hu : u ∈ P) (hv : v ∈ P),
    (G.effectiveGraph.induce (P : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩

/-- Definitional formula for `SubmodularHypergraph.IsSubgraphConnected`. -/
theorem isSubgraphConnected_def (P A : Finset V) :
    G.IsSubgraphConnected P A =
      (∀ u ∈ A, ∀ v ∈ A, ∃ (hu : u ∈ P) (hv : v ∈ P),
        (G.effectiveGraph.induce (P : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩) := rfl

/-- `A` is the vertex set of a maximally connected induced subgraph of `G` inside `P`. -/
def IsMaxConnComponent (P A : Finset V) : Prop :=
  A.Nonempty ∧ A ⊆ P ∧ G.IsSubgraphConnected P A ∧
    ∀ B : Finset V, A ⊆ B → B ⊆ P → G.IsSubgraphConnected P B → B = A

/-- Definitional formula for `SubmodularHypergraph.IsMaxConnComponent`. -/
theorem isMaxConnComponent_def (P A : Finset V) :
    G.IsMaxConnComponent P A =
      (A.Nonempty ∧ A ⊆ P ∧ G.IsSubgraphConnected P A ∧
        ∀ B : Finset V, A ⊆ B → B ⊆ P → G.IsSubgraphConnected P B → B = A) := rfl

/-- The connected component of `u ∈ P` in `G.effectiveGraph.induce P`. -/
def connCompOf (P : Finset V) (u : V) (hu : u ∈ P) : Finset V :=
  ({v : V | ∃ hv : v ∈ P,
    (G.effectiveGraph.induce (P : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩} : Set V).toFinite.toFinset

/-- Membership characterization for `G.connCompOf P u hu`. -/
theorem mem_connCompOf_iff {P : Finset V} {u v : V} (hu : u ∈ P) :
    v ∈ G.connCompOf P u hu ↔
      ∃ hv : v ∈ P, (G.effectiveGraph.induce (P : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
  Set.Finite.mem_toFinset _

/-- Every `G.connCompOf P u hu` is a maximal connected component of `P`. -/
theorem isMaxConnComponent_connCompOf {P : Finset V} {u : V} (hu : u ∈ P) :
    G.IsMaxConnComponent P (G.connCompOf P u hu) := by
  have hu_mem : u ∈ G.connCompOf P u hu :=
    (G.mem_connCompOf_iff hu).mpr ⟨hu, SimpleGraph.Reachable.rfl⟩
  refine ⟨⟨u, hu_mem⟩, fun v hv ↦ ((G.mem_connCompOf_iff hu).mp hv).1, ?_, ?_⟩
  · intro a ha b hb
    obtain ⟨haP, hra⟩ := (G.mem_connCompOf_iff hu).mp ha
    obtain ⟨hbP, hrb⟩ := (G.mem_connCompOf_iff hu).mp hb
    exact ⟨haP, hbP, hra.symm.trans hrb⟩
  · intro B hsub hBP hBconn
    apply Finset.Subset.antisymm _ hsub
    intro v hvB
    obtain ⟨_, hvP, hrv⟩ := hBconn u (hsub hu_mem) v hvB
    exact (G.mem_connCompOf_iff hu).mpr ⟨hvP, hrv⟩

/-- Uniqueness: if `G.IsMaxConnComponent P A` and `u ∈ A`, then `A = G.connCompOf P u (hA.2.1 hu)`.
-/
theorem eq_connCompOf_of_isMaxConnComponent {P A : Finset V} (hA : G.IsMaxConnComponent P A)
    {u : V} (hu : u ∈ A) :
    A = G.connCompOf P u (hA.2.1 hu) := by
  let C := G.connCompOf P u (hA.2.1 hu)
  have hC := G.isMaxConnComponent_connCompOf (hA.2.1 hu)
  have hAC : A ⊆ C := fun v hv ↦ by
    obtain ⟨_, hvP, hr⟩ := hA.2.2.1 u hu v hv
    exact (G.mem_connCompOf_iff (hA.2.1 hu)).mpr ⟨hvP, hr⟩
  exact (hA.2.2.2 C hAC hC.2.1 hC.2.2.1).symm

/-- Closure under adjacency inside `P`: if `G.IsMaxConnComponent P A`, `u ∈ A`, `v ∈ P`, and
`G.effectiveGraph.Adj u v`, then `v ∈ A`. -/
theorem mem_of_isMaxConnComponent_of_adj {P A : Finset V} (hA : G.IsMaxConnComponent P A)
    {u v : V} (hu : u ∈ A) (hvP : v ∈ P) (hadj : G.effectiveGraph.Adj u v) :
    v ∈ A := by
  rw [G.eq_connCompOf_of_isMaxConnComponent hA hu, G.mem_connCompOf_iff]
  exact ⟨hvP, SimpleGraph.Adj.reachable hadj⟩

/-- Distinct maximal connected components of the same `P` are disjoint. -/
theorem disjoint_of_isMaxConnComponent {P A B : Finset V}
    (hA : G.IsMaxConnComponent P A) (hB : G.IsMaxConnComponent P B) (hne : A ≠ B) :
    Disjoint A B := by
  rw [Finset.disjoint_left]
  intro u huA huB
  apply hne
  rw [G.eq_connCompOf_of_isMaxConnComponent hA huA, G.eq_connCompOf_of_isMaxConnComponent hB huB]

/-- Monotonicity of components: if `P₁ ⊆ P₂`, `G.IsMaxConnComponent P₁ C`,
`G.IsMaxConnComponent P₂ A`, and `(C ∩ A).Nonempty`, then `C ⊆ A`. -/
theorem subset_of_isMaxConnComponent_mono {P₁ P₂ C A : Finset V} (hP : P₁ ⊆ P₂)
    (hC : G.IsMaxConnComponent P₁ C) (hA : G.IsMaxConnComponent P₂ A)
    (hinter : (C ∩ A).Nonempty) :
    C ⊆ A := by
  obtain ⟨u, hu_inter⟩ := hinter
  obtain ⟨huC, huA⟩ := Finset.mem_inter.mp hu_inter
  intro v hvC
  obtain ⟨huP₁, hvP₁, ⟨walk⟩⟩ := hC.2.2.1 u huC v hvC
  rw [G.eq_connCompOf_of_isMaxConnComponent hA huA, G.mem_connCompOf_iff]
  refine ⟨hP hvP₁, ?_⟩
  let f : G.effectiveGraph.induce (P₁ : Set V) →g G.effectiveGraph.induce (P₂ : Set V) :=
    { toFun := fun z ↦ ⟨z.1, hP z.2⟩
      map_rel' := fun h ↦ h }
  exact ⟨walk.map f⟩

end RestrictionAndComponents

/-! ### Strong and weak nodal domains and nodal subspaces -/

section NodalSpaces

variable {V : Type*} [Fintype V]

/-- Strict positive support `{v : V | 0 < x v}` as a finite set. -/
def posSupport (x : V → ℝ) : Finset V :=
  ({v : V | 0 < x v} : Set V).toFinite.toFinset

/-- Membership characterization for `posSupport`. -/
@[simp]
theorem mem_posSupport_iff (x : V → ℝ) (v : V) : v ∈ posSupport x ↔ 0 < x v :=
  Set.Finite.mem_toFinset _

/-- Strict negative support `{v : V | x v < 0}` as a finite set. -/
def negSupport (x : V → ℝ) : Finset V :=
  ({v : V | x v < 0} : Set V).toFinite.toFinset

/-- Membership characterization for `negSupport`. -/
@[simp]
theorem mem_negSupport_iff (x : V → ℝ) (v : V) : v ∈ negSupport x ↔ x v < 0 :=
  Set.Finite.mem_toFinset _

/-- Zero support `{v : V | x v = 0}` as a finite set. -/
def zeroSupport (x : V → ℝ) : Finset V :=
  ({v : V | x v = 0} : Set V).toFinite.toFinset

/-- Membership characterization for `zeroSupport`. -/
@[simp]
theorem mem_zeroSupport_iff (x : V → ℝ) (v : V) : v ∈ zeroSupport x ↔ x v = 0 :=
  Set.Finite.mem_toFinset _

/-- Nonnegative support `{v : V | 0 ≤ x v}` as a finite set. -/
def nonnegSupport (x : V → ℝ) : Finset V :=
  ({v : V | 0 ≤ x v} : Set V).toFinite.toFinset

/-- Membership characterization for `nonnegSupport`. -/
@[simp]
theorem mem_nonnegSupport_iff (x : V → ℝ) (v : V) : v ∈ nonnegSupport x ↔ 0 ≤ x v :=
  Set.Finite.mem_toFinset _

/-- Nonpositive support `{v : V | x v ≤ 0}` as a finite set. -/
def nonposSupport (x : V → ℝ) : Finset V :=
  ({v : V | x v ≤ 0} : Set V).toFinite.toFinset

/-- Membership characterization for `nonposSupport`. -/
@[simp]
theorem mem_nonposSupport_iff (x : V → ℝ) (v : V) : v ∈ nonposSupport x ↔ x v ≤ 0 :=
  Set.Finite.mem_toFinset _

variable [DecidableEq V] (G : SubmodularHypergraph V)

/-- Positive strong nodal domains: maximal connected components of `{v | 0 < x v}`. -/
def posStrongNodalDomains (x : V → ℝ) : Finset (Finset V) :=
  ({A : Finset V | G.IsMaxConnComponent (posSupport x) A} : Set (Finset V)).toFinite.toFinset

/-- Membership characterization for `SubmodularHypergraph.posStrongNodalDomains`. -/
@[simp]
theorem mem_posStrongNodalDomains_iff (x : V → ℝ) (A : Finset V) :
    A ∈ G.posStrongNodalDomains x ↔ G.IsMaxConnComponent (posSupport x) A :=
  Set.Finite.mem_toFinset _

/-- Negative strong nodal domains: maximal connected components of `{v | x v < 0}`. -/
def negStrongNodalDomains (x : V → ℝ) : Finset (Finset V) :=
  ({A : Finset V | G.IsMaxConnComponent (negSupport x) A} : Set (Finset V)).toFinite.toFinset

/-- Membership characterization for `SubmodularHypergraph.negStrongNodalDomains`. -/
@[simp]
theorem mem_negStrongNodalDomains_iff (x : V → ℝ) (A : Finset V) :
    A ∈ G.negStrongNodalDomains x ↔ G.IsMaxConnComponent (negSupport x) A :=
  Set.Finite.mem_toFinset _

/-- All strong nodal domains of `x`. -/
def strongNodalDomains (x : V → ℝ) : Finset (Finset V) :=
  G.posStrongNodalDomains x ∪ G.negStrongNodalDomains x

/-- Definitional formula for `SubmodularHypergraph.strongNodalDomains`. -/
theorem strongNodalDomains_def (x : V → ℝ) :
    G.strongNodalDomains x = G.posStrongNodalDomains x ∪ G.negStrongNodalDomains x := rfl

/-- Positive weak nodal domains: maximal connected components of `{v | 0 ≤ x v}` containing at
least one vertex with `0 < x v`. -/
def posWeakNodalDomains (x : V → ℝ) : Finset (Finset V) :=
  ({A : Finset V | G.IsMaxConnComponent (nonnegSupport x) A ∧ ∃ v ∈ A, 0 < x v} :
    Set (Finset V)).toFinite.toFinset

/-- Membership characterization for `SubmodularHypergraph.posWeakNodalDomains`. -/
@[simp]
theorem mem_posWeakNodalDomains_iff (x : V → ℝ) (A : Finset V) :
    A ∈ G.posWeakNodalDomains x ↔
      G.IsMaxConnComponent (nonnegSupport x) A ∧ ∃ v ∈ A, 0 < x v :=
  Set.Finite.mem_toFinset _

/-- Negative weak nodal domains: maximal connected components of `{v | x v ≤ 0}` containing at
least one vertex with `x v < 0`. -/
def negWeakNodalDomains (x : V → ℝ) : Finset (Finset V) :=
  ({A : Finset V | G.IsMaxConnComponent (nonposSupport x) A ∧ ∃ v ∈ A, x v < 0} :
    Set (Finset V)).toFinite.toFinset

/-- Membership characterization for `SubmodularHypergraph.negWeakNodalDomains`. -/
@[simp]
theorem mem_negWeakNodalDomains_iff (x : V → ℝ) (A : Finset V) :
    A ∈ G.negWeakNodalDomains x ↔
      G.IsMaxConnComponent (nonposSupport x) A ∧ ∃ v ∈ A, x v < 0 :=
  Set.Finite.mem_toFinset _

/-- All weak nodal domains of `x`. -/
def weakNodalDomains (x : V → ℝ) : Finset (Finset V) :=
  G.posWeakNodalDomains x ∪ G.negWeakNodalDomains x

/-- Definitional formula for `SubmodularHypergraph.weakNodalDomains`. -/
theorem weakNodalDomains_def (x : V → ℝ) :
    G.weakNodalDomains x = G.posWeakNodalDomains x ∪ G.negWeakNodalDomains x := rfl

/-- Strong nodal space `Ξ(x) = span {x|_A | A ∈ strongNodalDomains x}` in `EuclideanSpace ℝ V`. -/
def strongNodalSpace (x : V → ℝ) : Submodule ℝ (EuclideanSpace ℝ V) :=
  Submodule.span ℝ
    ((fun A : Finset V ↦ WithLp.toLp 2 (restrictVec x A)) '' (G.strongNodalDomains x : Set _))

/-- Definitional formula for `SubmodularHypergraph.strongNodalSpace`. -/
theorem strongNodalSpace_def (x : V → ℝ) :
    G.strongNodalSpace x =
      Submodule.span ℝ
        ((fun A : Finset V ↦ WithLp.toLp 2 (restrictVec x A)) ''
          (G.strongNodalDomains x : Set _)) :=
  rfl

/-- Weak nodal space `ξ(x) = span {x|_A | A ∈ weakNodalDomains x}` in `EuclideanSpace ℝ V`. -/
def weakNodalSpace (x : V → ℝ) : Submodule ℝ (EuclideanSpace ℝ V) :=
  Submodule.span ℝ
    ((fun A : Finset V ↦ WithLp.toLp 2 (restrictVec x A)) '' (G.weakNodalDomains x : Set _))

/-- Definitional formula for `SubmodularHypergraph.weakNodalSpace`. -/
theorem weakNodalSpace_def (x : V → ℝ) :
    G.weakNodalSpace x =
      Submodule.span ℝ
        ((fun A : Finset V ↦ WithLp.toLp 2 (restrictVec x A)) '' (G.weakNodalDomains x : Set _)) :=
  rfl

/-- Pairwise disjointness of all strong nodal domains of `x`. -/
theorem pairwiseDisjoint_strongNodalDomains (x : V → ℝ) :
    (G.strongNodalDomains x : Set (Finset V)).PairwiseDisjoint id := by
  intro A hA B hB hne
  change Disjoint A B
  rcases Finset.mem_union.mp hA with hAp | hAn <;> rcases Finset.mem_union.mp hB with hBp | hBn
  · exact G.disjoint_of_isMaxConnComponent ((G.mem_posStrongNodalDomains_iff x A).mp hAp)
      ((G.mem_posStrongNodalDomains_iff x B).mp hBp) hne
  · rw [Finset.disjoint_left]
    intro v hvA hvB
    have h1 := (mem_posSupport_iff x v).mp (((G.mem_posStrongNodalDomains_iff x A).mp hAp).2.1 hvA)
    have h2 := (mem_negSupport_iff x v).mp (((G.mem_negStrongNodalDomains_iff x B).mp hBn).2.1 hvB)
    linarith
  · rw [Finset.disjoint_left]
    intro v hvA hvB
    have h1 := (mem_negSupport_iff x v).mp (((G.mem_negStrongNodalDomains_iff x A).mp hAn).2.1 hvA)
    have h2 := (mem_posSupport_iff x v).mp (((G.mem_posStrongNodalDomains_iff x B).mp hBp).2.1 hvB)
    linarith
  · exact G.disjoint_of_isMaxConnComponent ((G.mem_negStrongNodalDomains_iff x A).mp hAn)
      ((G.mem_negStrongNodalDomains_iff x B).mp hBn) hne

/-- Any vertex in the intersection of two distinct weak nodal domains of `x` has `x v = 0`. -/
theorem apply_eq_zero_of_mem_inter_weakNodalDomains {x : V → ℝ} {A B : Finset V}
    (hA : A ∈ G.weakNodalDomains x) (hB : B ∈ G.weakNodalDomains x) (hne : A ≠ B)
    {v : V} (hvA : v ∈ A) (hvB : v ∈ B) :
    x v = 0 := by
  rcases Finset.mem_union.mp hA with hAp | hAn <;> rcases Finset.mem_union.mp hB with hBp | hBn
  · exfalso
    exact Finset.disjoint_left.mp
      (G.disjoint_of_isMaxConnComponent ((G.mem_posWeakNodalDomains_iff x A).mp hAp).1
        ((G.mem_posWeakNodalDomains_iff x B).mp hBp).1 hne) hvA hvB
  · have h1 := (mem_nonnegSupport_iff x v).mp
      (((G.mem_posWeakNodalDomains_iff x A).mp hAp).1.2.1 hvA)
    have h2 := (mem_nonposSupport_iff x v).mp
      (((G.mem_negWeakNodalDomains_iff x B).mp hBn).1.2.1 hvB)
    linarith
  · have h1 := (mem_nonposSupport_iff x v).mp
      (((G.mem_negWeakNodalDomains_iff x A).mp hAn).1.2.1 hvA)
    have h2 := (mem_nonnegSupport_iff x v).mp
      (((G.mem_posWeakNodalDomains_iff x B).mp hBp).1.2.1 hvB)
    linarith
  · exfalso
    exact Finset.disjoint_left.mp
      (G.disjoint_of_isMaxConnComponent ((G.mem_negWeakNodalDomains_iff x A).mp hAn).1
        ((G.mem_negWeakNodalDomains_iff x B).mp hBn).1 hne) hvA hvB

omit [Fintype V] in
/-- Any vector in `span {x|_A | A ∈ D}` admits coefficients `α : Finset V → ℝ` with
`y = ∑ A ∈ D, α A • x|_A`. -/
theorem exists_coeff_of_mem_span_restrictVec (x : V → ℝ) (D : Finset (Finset V))
    {y : EuclideanSpace ℝ V}
    (hy : y ∈ Submodule.span ℝ
      ((fun A : Finset V ↦ WithLp.toLp 2 (restrictVec x A)) '' (D : Set _))) :
    ∃ α : Finset V → ℝ,
      y = ∑ A ∈ D, α A • WithLp.toLp 2 (restrictVec x A) ∧
      y.ofLp = ∑ A ∈ D, α A • restrictVec x A := by
  classical
  rw [Submodule.mem_span_image_finset_iff_exists_fun] at hy
  obtain ⟨α₀, hα₀⟩ := hy
  let α : Finset V → ℝ := fun A ↦ if h : A ∈ D then α₀ ⟨A, h⟩ else 0
  have hy_lp : y = ∑ A ∈ D, α A • WithLp.toLp 2 (restrictVec x A) := by
    rw [← hα₀, ← Finset.sum_attach D]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    simp [α, A.2]
  refine ⟨α, hy_lp, ?_⟩
  rw [hy_lp]
  ext v
  have hind : ∀ s : Finset (Finset V),
      (∑ A ∈ s, α A • WithLp.toLp 2 (restrictVec x A)).ofLp v =
        (∑ A ∈ s, α A • restrictVec x A) v := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]; simp
  exact hind D

omit [Fintype V] in
private theorem finrank_span_private_witness (x : V → ℝ) (D : Finset (Finset V))
    (hwit : ∀ A ∈ D, ∃ u ∈ A, x u ≠ 0 ∧ ∀ B ∈ D, B ≠ A → u ∉ B) :
    LinearIndependent ℝ (fun A : D ↦ WithLp.toLp 2 (restrictVec x A.1)) ∧
      Module.finrank ℝ
        (Submodule.span ℝ
          ((fun A : Finset V ↦ WithLp.toLp 2 (restrictVec x A)) '' (D : Set _))) = D.card := by
  have hli : LinearIndependent ℝ (fun A : D ↦ WithLp.toLp 2 (restrictVec x A.1)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hsum A
    obtain ⟨u, huA, hxu, hunot⟩ := hwit A.1 A.2
    have hu0 := congrFun (congrArg WithLp.ofLp hsum) u
    have hlhs : (∑ B : D, g B • WithLp.toLp 2 (restrictVec x B.1)).ofLp u = g A * x u := by
      have hfn : (∑ B : D, g B • WithLp.toLp 2 (restrictVec x B.1)).ofLp u =
          ∑ B : D, g B * restrictVec x B.1 u := by
        have h1 : ∀ s : Finset D,
            (∑ B ∈ s, g B • WithLp.toLp 2 (restrictVec x B.1)).ofLp u =
              ∑ B ∈ s, g B * restrictVec x B.1 u := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp
          | cons b s hb ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]; simp
        exact h1 Finset.univ
      rw [hfn, Finset.sum_eq_single A]
      · simp [huA]
      · intro B _ hBA
        have hunB : u ∉ B.1 := hunot B.1 B.2 (fun heq ↦ hBA (Subtype.ext heq))
        simp [hunB]
      · intro hn; exact absurd (Finset.mem_univ A) hn
    rw [hlhs, PiLp.zero_apply] at hu0
    exact (mul_eq_zero.mp hu0).resolve_right hxu
  refine ⟨hli, ?_⟩
  have hrange : ((fun A : Finset V ↦ WithLp.toLp 2 (restrictVec x A)) '' (D : Set _)) =
      Set.range (fun A : D ↦ WithLp.toLp 2 (restrictVec x A.1)) := by
    ext z
    simp
  rw [hrange, finrank_span_eq_card hli, Fintype.card_coe]

/-- Linear independence and exact dimension `dim Ξ(x) = #(strongNodalDomains x)`. -/
theorem finrank_strongNodalSpace (x : V → ℝ) :
    LinearIndependent ℝ
        (fun A : G.strongNodalDomains x ↦ WithLp.toLp 2 (restrictVec x A.1)) ∧
      Module.finrank ℝ (G.strongNodalSpace x) = (G.strongNodalDomains x).card := by
  refine finrank_span_private_witness x (G.strongNodalDomains x) fun A hA ↦ ?_
  have hne : A.Nonempty := by
    rcases Finset.mem_union.mp hA with hAp | hAn
    · exact ((G.mem_posStrongNodalDomains_iff x A).mp hAp).1
    · exact ((G.mem_negStrongNodalDomains_iff x A).mp hAn).1
  obtain ⟨u, huA⟩ := hne
  refine ⟨u, huA, ?_, fun B hB hBA ↦
    Finset.disjoint_left.mp (G.pairwiseDisjoint_strongNodalDomains x hA hB hBA.symm) huA⟩
  rcases Finset.mem_union.mp hA with hAp | hAn
  · exact ((mem_posSupport_iff x u).mp (((G.mem_posStrongNodalDomains_iff x A).mp hAp).2.1 huA)).ne'
  · exact ((mem_negSupport_iff x u).mp (((G.mem_negStrongNodalDomains_iff x A).mp hAn).2.1 huA)).ne

/-- Linear independence and exact dimension `dim ξ(x) = #(weakNodalDomains x)`. -/
theorem finrank_weakNodalSpace (x : V → ℝ) :
    LinearIndependent ℝ
        (fun A : G.weakNodalDomains x ↦ WithLp.toLp 2 (restrictVec x A.1)) ∧
      Module.finrank ℝ (G.weakNodalSpace x) = (G.weakNodalDomains x).card := by
  refine finrank_span_private_witness x (G.weakNodalDomains x) fun A hA ↦ ?_
  rcases Finset.mem_union.mp hA with hAp | hAn
  · obtain ⟨u, huA, hpos⟩ := ((G.mem_posWeakNodalDomains_iff x A).mp hAp).2
    refine ⟨u, huA, hpos.ne', fun B hB hBA huB ↦ ?_⟩
    have h0 := G.apply_eq_zero_of_mem_inter_weakNodalDomains hA hB hBA.symm huA huB
    linarith
  · obtain ⟨u, huA, hneg⟩ := ((G.mem_negWeakNodalDomains_iff x A).mp hAn).2
    refine ⟨u, huA, hneg.ne, fun B hB hBA huB ↦ ?_⟩
    have h0 := G.apply_eq_zero_of_mem_inter_weakNodalDomains hA hB hBA.symm huA huB
    linarith

/-- Decomposition `x = ∑_{A ∈ strongNodalDomains x} x|_A`. -/
theorem sum_restrictVec_strongNodalDomains (x : V → ℝ) :
    (∑ A ∈ G.strongNodalDomains x, restrictVec x A) = x := by
  ext v
  rw [Finset.sum_apply]
  by_cases hpos : 0 < x v
  · have hvP : v ∈ posSupport x := (mem_posSupport_iff x v).mpr hpos
    let C := G.connCompOf _ v hvP
    have hC_mem : C ∈ G.strongNodalDomains x := Finset.mem_union_left _
      ((G.mem_posStrongNodalDomains_iff x C).mpr (G.isMaxConnComponent_connCompOf hvP))
    have hvC : v ∈ C := (G.mem_connCompOf_iff hvP).mpr ⟨hvP, SimpleGraph.Reachable.rfl⟩
    rw [Finset.sum_eq_single C]
    · simp [hvC]
    · intro B hB hBC
      have hnot : v ∉ B :=
        Finset.disjoint_left.mp (G.pairwiseDisjoint_strongNodalDomains x hC_mem hB hBC.symm) hvC
      simp [hnot]
    · intro hn; exact absurd hC_mem hn
  · by_cases hneg : x v < 0
    · have hvN : v ∈ negSupport x := (mem_negSupport_iff x v).mpr hneg
      let C := G.connCompOf _ v hvN
      have hC_mem : C ∈ G.strongNodalDomains x := Finset.mem_union_right _
        ((G.mem_negStrongNodalDomains_iff x C).mpr (G.isMaxConnComponent_connCompOf hvN))
      have hvC : v ∈ C := (G.mem_connCompOf_iff hvN).mpr ⟨hvN, SimpleGraph.Reachable.rfl⟩
      rw [Finset.sum_eq_single C]
      · simp [hvC]
      · intro B hB hBC
        have hnot : v ∉ B :=
          Finset.disjoint_left.mp (G.pairwiseDisjoint_strongNodalDomains x hC_mem hB hBC.symm) hvC
        simp [hnot]
      · intro hn; exact absurd hC_mem hn
    · have hz : x v = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      rw [hz]
      exact Finset.sum_eq_zero fun A _ ↦ by by_cases hvA : v ∈ A <;> simp [hvA, hz]

/-- Decomposition `x = ∑_{A ∈ weakNodalDomains x} x|_A`. -/
theorem sum_restrictVec_weakNodalDomains (x : V → ℝ) :
    (∑ A ∈ G.weakNodalDomains x, restrictVec x A) = x := by
  ext v
  rw [Finset.sum_apply]
  by_cases hpos : 0 < x v
  · have hvP : v ∈ nonnegSupport x := (mem_nonnegSupport_iff x v).mpr hpos.le
    let A := G.connCompOf _ v hvP
    have hvA : v ∈ A := (G.mem_connCompOf_iff hvP).mpr ⟨hvP, SimpleGraph.Reachable.rfl⟩
    have hA_mem : A ∈ G.weakNodalDomains x := Finset.mem_union_left _
      ((G.mem_posWeakNodalDomains_iff x A).mpr
        ⟨G.isMaxConnComponent_connCompOf hvP, v, hvA, hpos⟩)
    rw [Finset.sum_eq_single A]
    · simp [hvA]
    · intro B hB hBA
      by_cases hvB : v ∈ B
      · have h0 := G.apply_eq_zero_of_mem_inter_weakNodalDomains hA_mem hB hBA.symm hvA hvB
        linarith
      · simp [hvB]
    · intro hn; exact absurd hA_mem hn
  · by_cases hneg : x v < 0
    · have hvN : v ∈ nonposSupport x := (mem_nonposSupport_iff x v).mpr hneg.le
      let A := G.connCompOf _ v hvN
      have hvA : v ∈ A := (G.mem_connCompOf_iff hvN).mpr ⟨hvN, SimpleGraph.Reachable.rfl⟩
      have hA_mem : A ∈ G.weakNodalDomains x := Finset.mem_union_right _
        ((G.mem_negWeakNodalDomains_iff x A).mpr
          ⟨G.isMaxConnComponent_connCompOf hvN, v, hvA, hneg⟩)
      rw [Finset.sum_eq_single A]
      · simp [hvA]
      · intro B hB hBA
        by_cases hvB : v ∈ B
        · have h0 := G.apply_eq_zero_of_mem_inter_weakNodalDomains hA_mem hB hBA.symm hvA hvB
          linarith
        · simp [hvB]
      · intro hn; exact absurd hA_mem hn
    · have hz : x v = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      rw [hz]
      exact Finset.sum_eq_zero fun A _ ↦ by by_cases hvA : v ∈ A <;> simp [hvA, hz]

/-- Every weak nodal restriction `x|_A` (`A ∈ G.weakNodalDomains x`) is the sum of the strong nodal
restrictions `x|_C` over `C ∈ G.strongNodalDomains x` with `C ⊆ A`. -/
theorem restrictVec_eq_sum_strongNodalDomains_subset {x : V → ℝ} {A : Finset V}
    (hA : A ∈ G.weakNodalDomains x) :
    restrictVec x A =
      ∑ C ∈ (G.strongNodalDomains x).filter (· ⊆ A), restrictVec x C := by
  ext v
  rw [Finset.sum_apply]
  by_cases hvA : v ∈ A
  · rcases Finset.mem_union.mp hA with hAp | hAn
    · have hA_comp := ((G.mem_posWeakNodalDomains_iff x A).mp hAp).1
      have hxv_nn : 0 ≤ x v := (mem_nonnegSupport_iff x v).mp (hA_comp.2.1 hvA)
      rcases eq_or_lt_of_le hxv_nn with h0 | hpos
      · rw [restrictVec_of_mem x hvA, ← h0]
        exact (Finset.sum_eq_zero fun C _ ↦ by by_cases hvC : v ∈ C <;> simp [hvC, ← h0]).symm
      · have hvP : v ∈ posSupport x := (mem_posSupport_iff x v).mpr hpos
        let C := G.connCompOf _ v hvP
        have hvC : v ∈ C := (G.mem_connCompOf_iff hvP).mpr ⟨hvP, SimpleGraph.Reachable.rfl⟩
        have hC_comp := G.isMaxConnComponent_connCompOf hvP
        have hC_sub_A : C ⊆ A := G.subset_of_isMaxConnComponent_mono
          (fun w hw ↦ (mem_nonnegSupport_iff x w).mpr ((mem_posSupport_iff x w).mp hw).le)
          hC_comp hA_comp ⟨v, Finset.mem_inter.mpr ⟨hvC, hvA⟩⟩
        have hC_mem : C ∈ (G.strongNodalDomains x).filter (· ⊆ A) :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_union_left _ ((G.mem_posStrongNodalDomains_iff x C).mpr hC_comp), hC_sub_A⟩
        rw [Finset.sum_eq_single C]
        · simp [hvA, hvC]
        · intro B hB hBC
          have hnot : v ∉ B := Finset.disjoint_left.mp
            (G.pairwiseDisjoint_strongNodalDomains x (Finset.mem_filter.mp hC_mem).1
              (Finset.mem_filter.mp hB).1 hBC.symm) hvC
          simp [hnot]
        · intro hn; exact absurd hC_mem hn
    · have hA_comp := ((G.mem_negWeakNodalDomains_iff x A).mp hAn).1
      have hxv_np : x v ≤ 0 := (mem_nonposSupport_iff x v).mp (hA_comp.2.1 hvA)
      rcases lt_or_eq_of_le hxv_np with hneg | h0
      · have hvN : v ∈ negSupport x := (mem_negSupport_iff x v).mpr hneg
        let C := G.connCompOf _ v hvN
        have hvC : v ∈ C := (G.mem_connCompOf_iff hvN).mpr ⟨hvN, SimpleGraph.Reachable.rfl⟩
        have hC_comp := G.isMaxConnComponent_connCompOf hvN
        have hC_sub_A : C ⊆ A := G.subset_of_isMaxConnComponent_mono
          (fun w hw ↦ (mem_nonposSupport_iff x w).mpr ((mem_negSupport_iff x w).mp hw).le)
          hC_comp hA_comp ⟨v, Finset.mem_inter.mpr ⟨hvC, hvA⟩⟩
        have hC_mem : C ∈ (G.strongNodalDomains x).filter (· ⊆ A) :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_union_right _ ((G.mem_negStrongNodalDomains_iff x C).mpr hC_comp), hC_sub_A⟩
        rw [Finset.sum_eq_single C]
        · simp [hvA, hvC]
        · intro B hB hBC
          have hnot : v ∉ B := Finset.disjoint_left.mp
            (G.pairwiseDisjoint_strongNodalDomains x (Finset.mem_filter.mp hC_mem).1
              (Finset.mem_filter.mp hB).1 hBC.symm) hvC
          simp [hnot]
        · intro hn; exact absurd hC_mem hn
      · rw [restrictVec_of_mem x hvA, h0]
        exact (Finset.sum_eq_zero fun C _ ↦ by by_cases hvC : v ∈ C <;> simp [hvC, h0]).symm
  · rw [restrictVec_of_notMem x hvA]
    refine (Finset.sum_eq_zero fun C hC ↦ ?_).symm
    have hCA : C ⊆ A := (Finset.mem_filter.mp hC).2
    exact restrictVec_of_notMem x fun hvC ↦ hvA (hCA hvC)

/-- **Weak-inside-strong nodal space inclusion**: `ξ(x) ≤ Ξ(x)` for every vector `x : V → ℝ`. -/
theorem weakNodalSpace_le_strongNodalSpace (x : V → ℝ) :
    G.weakNodalSpace x ≤ G.strongNodalSpace x := by
  rw [weakNodalSpace_def, Submodule.span_le]
  rintro _ ⟨A, hA, rfl⟩
  dsimp only
  have hsum := G.restrictVec_eq_sum_strongNodalDomains_subset hA
  have hlp : WithLp.toLp 2 (restrictVec x A) =
      ∑ C ∈ (G.strongNodalDomains x).filter (· ⊆ A), WithLp.toLp 2 (restrictVec x C) := by
    ext v
    have hind : ∀ s : Finset (Finset V),
        (∑ C ∈ s, WithLp.toLp 2 (restrictVec x C)).ofLp v = ∑ C ∈ s, restrictVec x C v := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons c s hc ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]
    rw [hind]
    simpa [Finset.sum_apply] using congrFun hsum v
  rw [hlp, SetLike.mem_coe]
  exact Submodule.sum_mem _ fun C hC ↦
    Submodule.subset_span ⟨C, (Finset.mem_filter.mp hC).1, rfl⟩

/-- **Weak vs. strong nodal domain count bound**: `#(weakNodalDomains x) ≤ #(strongNodalDomains x)`
for all `x : V → ℝ` (covering both `p = 1` and `p > 1`). -/
theorem card_weakNodalDomains_le_card_strongNodalDomains (x : V → ℝ) :
    (G.weakNodalDomains x).card ≤ (G.strongNodalDomains x).card := by
  rw [← (G.finrank_weakNodalSpace x).2, ← (G.finrank_strongNodalSpace x).2]
  exact Submodule.finrank_mono (G.weakNodalSpace_le_strongNodalSpace x)

end NodalSpaces

/-! ### Two-point power inequality and strict equality characterization -/

section PowerInequality

/-- **Two-point nodal power inequality**: for `1 < p` and `0 ≤ x, y`,
`|a * x + b * y|^p ≤ (|a|^p * x + |b|^p * y) * (x + y)^{p - 1}`. -/
theorem abs_add_rpow_le {p a b x y : ℝ} (hp : 1 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |a * x + b * y| ^ p ≤ (|a| ^ p * x + |b| ^ p * y) * (x + y) ^ (p - 1) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp only [mul_zero, zero_add, abs_mul, abs_of_nonneg hy, Real.mul_rpow (abs_nonneg b) hy]
    rcases eq_or_lt_of_le hy with rfl | hy_pos
    · simp [Real.zero_rpow hp0.ne']
    · apply le_of_eq
      calc |b| ^ p * y ^ p = |b| ^ p * (y ^ (1 : ℝ) * y ^ (p - 1)) := by
            rw [← Real.rpow_add hy_pos, add_sub_cancel]
        _ = |b| ^ p * y * y ^ (p - 1) := by rw [Real.rpow_one]; ring
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp only [mul_zero, add_zero, abs_mul, abs_of_pos hx_pos,
      Real.mul_rpow (abs_nonneg a) hx_pos.le]
    apply le_of_eq
    calc |a| ^ p * x ^ p = |a| ^ p * (x ^ (1 : ℝ) * x ^ (p - 1)) := by
          rw [← Real.rpow_add hx_pos, add_sub_cancel]
      _ = |a| ^ p * x * x ^ (p - 1) := by rw [Real.rpow_one]; ring
  let s := x + y
  have hs : 0 < s := add_pos hx_pos hy_pos
  have htri : |(x / s) * a + (y / s) * b| ≤ (x / s) * |a| + (y / s) * |b| := by
    calc |(x / s) * a + (y / s) * b|
      _ ≤ |(x / s) * a| + |(y / s) * b| := abs_add_le _ _
      _ = (x / s) * |a| + (y / s) * |b| := by
        rw [abs_mul, abs_mul, abs_of_pos (div_pos hx_pos hs), abs_of_pos (div_pos hy_pos hs)]
  have hmono : |(x / s) * a + (y / s) * b| ^ p ≤ ((x / s) * |a| + (y / s) * |b|) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) htri hp0.le
  have hconv := (convexOn_rpow hp.le).2 (Set.mem_Ici.mpr (abs_nonneg a))
    (Set.mem_Ici.mpr (abs_nonneg b)) (div_nonneg hx_pos.le hs.le) (div_nonneg hy_pos.le hs.le)
    (by rw [← add_div, div_self hs.ne'])
  have hcomb := hmono.trans hconv
  have hmul := mul_le_mul_of_nonneg_right hcomb (Real.rpow_nonneg hs.le p)
  have hlhs : |(x / s) * a + (y / s) * b| ^ p * s ^ p = |a * x + b * y| ^ p := by
    have h1 : |(x / s) * a + (y / s) * b| * s = |a * x + b * y| := by
      calc |(x / s) * a + (y / s) * b| * s
        _ = |(x / s) * a + (y / s) * b| * |s| := by rw [abs_of_pos hs]
        _ = |((x / s) * a + (y / s) * b) * s| := (abs_mul _ _).symm
        _ = |a * x + b * y| := by congr 1; field_simp [hs.ne']
    rw [← Real.mul_rpow (abs_nonneg _) hs.le, h1]
  have hrhs : (x / s * |a| ^ p + y / s * |b| ^ p) * s ^ p =
      (|a| ^ p * x + |b| ^ p * y) * s ^ (p - 1) := by
    have hsp : s ^ p = s * s ^ (p - 1) := by
      calc s ^ p = s ^ (1 : ℝ) * s ^ (p - 1) := by rw [← Real.rpow_add hs, add_sub_cancel]
        _ = s * s ^ (p - 1) := by rw [Real.rpow_one]
    rw [hsp]; field_simp [hs.ne']
  dsimp only [smul_eq_mul] at hmul
  rwa [hlhs, hrhs] at hmul

/-- **Strict equality characterization in the nodal power inequality**: for `1 < p` and
`0 ≤ x, y`, `|a * x + b * y|^p = (|a|^p * x + |b|^p * y) * (x + y)^{p - 1}` if and only if
`x * y = 0 ∨ a = b`. -/
theorem abs_add_rpow_eq_iff {p a b x y : ℝ} (hp : 1 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |a * x + b * y| ^ p = (|a| ^ p * x + |b| ^ p * y) * (x + y) ^ (p - 1) ↔
      x * y = 0 ∨ a = b := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  constructor
  · intro heq
    by_cases hxy : x * y = 0
    · exact Or.inl hxy
    right
    rcases mul_ne_zero_iff.mp hxy with ⟨hx0, hy0⟩
    have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hy_pos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
    let s := x + y
    have hs : 0 < s := add_pos hx_pos hy_pos
    have hsp_pos : 0 < s ^ p := Real.rpow_pos_of_pos hs p
    let θ₁ := x / s
    let θ₂ := y / s
    have hθ₁ : 0 < θ₁ := div_pos hx_pos hs
    have hθ₂ : 0 < θ₂ := div_pos hy_pos hs
    have hθ_sum : θ₁ + θ₂ = 1 := by dsimp [θ₁, θ₂]; rw [← add_div, div_self hs.ne']
    have htri : |θ₁ * a + θ₂ * b| ≤ θ₁ * |a| + θ₂ * |b| := by
      calc |θ₁ * a + θ₂ * b| ≤ |θ₁ * a| + |θ₂ * b| := abs_add_le _ _
        _ = θ₁ * |a| + θ₂ * |b| := by rw [abs_mul, abs_mul, abs_of_pos hθ₁, abs_of_pos hθ₂]
    have hmono : |θ₁ * a + θ₂ * b| ^ p ≤ (θ₁ * |a| + θ₂ * |b|) ^ p :=
      Real.rpow_le_rpow (abs_nonneg _) htri hp0.le
    have hconv : (θ₁ * |a| + θ₂ * |b|) ^ p ≤ θ₁ * |a| ^ p + θ₂ * |b| ^ p :=
      (convexOn_rpow hp.le).2 (Set.mem_Ici.mpr (abs_nonneg a))
        (Set.mem_Ici.mpr (abs_nonneg b)) hθ₁.le hθ₂.le hθ_sum
    have htot_eq : |θ₁ * a + θ₂ * b| ^ p = θ₁ * |a| ^ p + θ₂ * |b| ^ p := by
      have hlhs : |θ₁ * a + θ₂ * b| ^ p * s ^ p = |a * x + b * y| ^ p := by
        rw [← Real.mul_rpow (abs_nonneg _) hs.le, ← abs_of_pos hs, ← abs_mul]
        congr 2; dsimp [θ₁, θ₂]; field_simp [hs.ne']
      have hrhs : (θ₁ * |a| ^ p + θ₂ * |b| ^ p) * s ^ p =
          (|a| ^ p * x + |b| ^ p * y) * s ^ (p - 1) := by
        have hsp : s ^ p = s * s ^ (p - 1) := by
          calc s ^ p = s ^ (1 : ℝ) * s ^ (p - 1) := by rw [← Real.rpow_add hs, add_sub_cancel]
            _ = s * s ^ (p - 1) := by rw [Real.rpow_one]
        rw [hsp]; dsimp [θ₁, θ₂]; field_simp [hs.ne']
      exact (mul_left_inj' hsp_pos.ne').mp (by linarith)
    have habs_eq : |a| = |b| := by
      by_contra hne_abs
      have hstrict := (strictConvexOn_rpow hp).2
        (Set.mem_Ici.mpr (abs_nonneg a)) (Set.mem_Ici.mpr (abs_nonneg b)) hne_abs hθ₁ hθ₂ hθ_sum
      dsimp only [smul_eq_mul] at hstrict
      linarith
    have htri_pow_eq : |θ₁ * a + θ₂ * b| ^ p = (θ₁ * |a| + θ₂ * |b|) ^ p := by linarith
    have htri_eq : |θ₁ * a + θ₂ * b| = θ₁ * |a| + θ₂ * |b| := by
      calc |θ₁ * a + θ₂ * b|
        _ = (|θ₁ * a + θ₂ * b| ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
        _ = ((θ₁ * |a| + θ₂ * |b|) ^ p) ^ (1 / p) := by rw [htri_pow_eq]
        _ = θ₁ * |a| + θ₂ * |b| := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]
    by_contra hab_ne
    have hneg_b : b = -a := by
      rcases abs_eq_abs.mp habs_eq.symm with h1 | h2
      · exact absurd h1.symm hab_ne
      · exact h2
    have ha_ne : a ≠ 0 := fun ha0 ↦ hab_ne (by simp [ha0, hneg_b])
    rw [hneg_b, abs_neg] at htri_eq
    have hrhs_a : θ₁ * |a| + θ₂ * |a| = |a| := by rw [← add_mul, hθ_sum, one_mul]
    have hlhs_a : |θ₁ * a + θ₂ * -a| = |θ₁ - θ₂| * |a| := by
      calc |θ₁ * a + θ₂ * -a| = |(θ₁ - θ₂) * a| := by congr 1; ring
        _ = |θ₁ - θ₂| * |a| := abs_mul _ _
    rw [hlhs_a, hrhs_a] at htri_eq
    have hdiff1 : |θ₁ - θ₂| = 1 :=
      (mul_left_inj' (abs_pos.mpr ha_ne).ne').mp (by simpa using htri_eq)
    rcases eq_or_eq_neg_of_abs_eq hdiff1 with h1 | h2 <;> linarith
  · rintro (hxy | rfl)
    · rcases mul_eq_zero.mp hxy with rfl | rfl
      · rcases eq_or_lt_of_le hy with rfl | hy_pos
        · simp [Real.zero_rpow hp0.ne']
        · simp only [mul_zero, zero_add, abs_mul, abs_of_pos hy_pos,
            Real.mul_rpow (abs_nonneg b) hy_pos.le]
          calc |b| ^ p * y ^ p = |b| ^ p * (y ^ (1 : ℝ) * y ^ (p - 1)) := by
                rw [← Real.rpow_add hy_pos, add_sub_cancel]
            _ = |b| ^ p * y * y ^ (p - 1) := by rw [Real.rpow_one]; ring
      · rcases eq_or_lt_of_le hx with rfl | hx_pos
        · simp [Real.zero_rpow hp0.ne']
        · simp only [mul_zero, add_zero, abs_mul, abs_of_pos hx_pos,
            Real.mul_rpow (abs_nonneg a) hx_pos.le]
          calc |a| ^ p * x ^ p = |a| ^ p * (x ^ (1 : ℝ) * x ^ (p - 1)) := by
                rw [← Real.rpow_add hx_pos, add_sub_cancel]
            _ = |a| ^ p * x * x ^ (p - 1) := by rw [Real.rpow_one]; ring
    · rcases eq_or_lt_of_le (add_nonneg hx hy) with hs0 | hs_pos
      · have hx0 : x = 0 := le_antisymm (by linarith) hx
        have hy0 : y = 0 := le_antisymm (by linarith) hy
        subst hx0 hy0
        simp [Real.zero_rpow hp0.ne']
      · rw [← mul_add, abs_mul, abs_of_pos hs_pos, Real.mul_rpow (abs_nonneg a) hs_pos.le,
          ← mul_add]
        calc |a| ^ p * (x + y) ^ p
          _ = |a| ^ p * ((x + y) ^ (1 : ℝ) * (x + y) ^ (p - 1)) := by
            rw [← Real.rpow_add hs_pos, add_sub_cancel]
          _ = |a| ^ p * (x + y) * (x + y) ^ (p - 1) := by rw [Real.rpow_one]; ring

end PowerInequality

/-! ### Clique block subgradients and nodal space energy bounds -/

section NodalEnergyAnalysis

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SubmodularHypergraph V)

/-- Block-restricted cut function `w_{e,C}(S) = w_e(S ∩ C)` for `C ⊆ e`. -/
def blockEdgeCut (e C S : Finset V) : ℝ :=
  G.edgeCut e (S ∩ C)

/-- Definitional formula for `SubmodularHypergraph.blockEdgeCut`. -/
theorem blockEdgeCut_def (e C S : Finset V) :
    G.blockEdgeCut e C S = G.edgeCut e (S ∩ C) := rfl

/-- Empty-set normalization `G.blockEdgeCut e C ∅ = 0`. -/
@[simp]
theorem blockEdgeCut_empty (e C : Finset V) : G.blockEdgeCut e C ∅ = 0 := by
  simp [blockEdgeCut_def, G.edgeCut_empty]

/-- Every block `C ∈ e.image (G.eComp e)` of an active hyperedge `e ∈ G.edges` is a clique in
`G.effectiveGraph`. -/
theorem effectiveGraph_adj_of_mem_eComp {e C : Finset V} (he : e ∈ G.edges)
    (hCe : C ∈ e.image (G.eComp e)) {u v : V} (hu : u ∈ C) (hv : v ∈ C) (huv : u ≠ v) :
    G.effectiveGraph.Adj u v := by
  obtain ⟨w, hwe, rfl⟩ := Finset.mem_image.mp hCe
  exact ⟨huv, e, he, ((G.mem_eComp_iff hwe).mp hu).symm.trans ((G.mem_eComp_iff hwe).mp hv)⟩

/-- For every `C ∈ e.image (G.eComp e)`, `G.blockEdgeCut e C` is symmetric and submodular. -/
theorem isSymmSubmodular_blockEdgeCut (e : Finset V) {C : Finset V}
    (hCe : C ∈ e.image (G.eComp e)) :
    TauCeti.IsSymmSubmodular (G.blockEdgeCut e C) := by
  obtain ⟨u, hue, rfl⟩ := Finset.mem_image.mp hCe
  refine ⟨fun S ↦ ?_, (TauCeti.isSubmodular_def _).mpr fun A B ↦ ?_⟩
  · rw [blockEdgeCut_def, blockEdgeCut_def]
    have h1 := G.edgeCut_eq_add_of_edgeCut_eq_zero (G.edgeCut_eComp_eq_zero hue) (G.eComp e u \ S)
    have ha : (G.eComp e u \ S) ∩ G.eComp e u = Sᶜ ∩ G.eComp e u := by
      ext v; by_cases hvS : v ∈ S <;> by_cases hvC : v ∈ G.eComp e u <;> simp [hvS, hvC]
    have hb : (G.eComp e u \ S) ∩ (e \ G.eComp e u) = ∅ := by
      ext v; by_cases hvC : v ∈ G.eComp e u <;> simp [hvC]
    rw [ha, hb, G.edgeCut_empty, add_zero] at h1
    have h2 := G.edgeCut_eq_add_of_edgeCut_eq_zero (G.edgeCut_eComp_eq_zero hue) (S ∩ G.eComp e u)ᶜ
    have hc : (S ∩ G.eComp e u)ᶜ ∩ G.eComp e u = G.eComp e u \ S := by
      ext v; by_cases hvS : v ∈ S <;> by_cases hvC : v ∈ G.eComp e u <;> simp [hvS, hvC]
    have hd : (S ∩ G.eComp e u)ᶜ ∩ (e \ G.eComp e u) = e \ G.eComp e u := by
      ext v; by_cases hvC : v ∈ G.eComp e u <;> simp [hvC]
    have h0rest : G.edgeCut e (e \ G.eComp e u) = 0 := by
      rw [G.edgeCut_sdiff_self, G.edgeCut_eComp_eq_zero hue]
    rw [G.edgeCut_compl, hc, hd, h0rest, add_zero] at h2
    exact h1.symm.trans h2.symm
  · rw [blockEdgeCut_def, blockEdgeCut_def, blockEdgeCut_def, blockEdgeCut_def]
    have hu : (A ∪ B) ∩ G.eComp e u = (A ∩ G.eComp e u) ∪ (B ∩ G.eComp e u) :=
      Finset.union_inter_distrib_right A B _
    have hi : (A ∩ B) ∩ G.eComp e u = (A ∩ G.eComp e u) ∩ (B ∩ G.eComp e u) := by
      ext v; by_cases ha : v ∈ A <;> by_cases hb : v ∈ B <;> by_cases hc : v ∈ G.eComp e u <;>
        simp [ha, hb, hc]
    rw [hu, hi]
    exact (G.isSubmodular_edgeCut e).apply (A ∩ G.eComp e u) (B ∩ G.eComp e u)

/-- Additive decomposition of `G.edgeLovasz e z` across `e.image (G.eComp e)`. -/
theorem edgeLovasz_eq_sum_eComp (e : Finset V) (z : V → ℝ) :
    G.edgeLovasz e z =
      ∑ C ∈ e.image (G.eComp e), lovaszExtension (G.blockEdgeCut e C) z := by
  obtain ⟨σ, hσ⟩ := exists_equiv_antitone z
  rw [edgeLovasz_def, lovaszExtension_eq_sum_greedyVec _ hσ]
  trans ∑ v : V, ∑ C ∈ e.image (G.eComp e), z v * greedyVec (G.blockEdgeCut e C) σ v
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [← σ.apply_symm_apply v, greedyVec_sigma]
    have h1 := G.edgeCut_eq_sum_eComp e (chainPrefix σ (σ.symm v).succ)
    have h2 := G.edgeCut_eq_sum_eComp e (chainPrefix σ (σ.symm v).castSucc)
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [greedyVec_sigma, blockEdgeCut_def, blockEdgeCut_def]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ ↦ (lovaszExtension_eq_sum_greedyVec _ hσ).symm

/-- Congruence of `lovaszExtension (G.blockEdgeCut e C)` on `C`. -/
theorem lovaszExtension_blockEdgeCut_congr (e C : Finset V) {z z' : V → ℝ}
    (h : ∀ v ∈ C, z v = z' v) :
    lovaszExtension (G.blockEdgeCut e C) z = lovaszExtension (G.blockEdgeCut e C) z' := by
  obtain ⟨σ, hσ⟩ := exists_equiv_antitone z
  obtain ⟨σ', hσ'⟩ := exists_equiv_antitone z'
  have hsupp : ∀ (τ : Fin (Fintype.card V) ≃ V) (v : V),
      v ∉ C → greedyVec (G.blockEdgeCut e C) τ v = 0 := by
    intro τ v hv
    rw [← τ.apply_symm_apply v, greedyVec_sigma, blockEdgeCut_def, blockEdgeCut_def]
    have hset : insert (τ (τ.symm v)) (chainPrefix τ (τ.symm v).castSucc) ∩ C =
        chainPrefix τ (τ.symm v).castSucc ∩ C := by
      ext w
      simp only [Finset.mem_inter, Finset.mem_insert, Equiv.apply_symm_apply]
      exact ⟨fun ⟨h1, hwC⟩ ↦ ⟨h1.resolve_left (fun hwv ↦ hv (hwv ▸ hwC)), hwC⟩,
        fun ⟨h1, hwC⟩ ↦ ⟨Or.inr h1, hwC⟩⟩
    rw [chainPrefix_succ, hset, sub_self]
  have hle1 : lovaszExtension (G.blockEdgeCut e C) z ≤ lovaszExtension (G.blockEdgeCut e C) z' := by
    have hsubBC : TauCeti.IsSubmodular (G.blockEdgeCut e C) :=
      (TauCeti.isSubmodular_def _).mpr fun A₁ A₂ ↦ by
        have h := (G.isSubmodular_edgeCut e).apply (A₁ ∩ C) (A₂ ∩ C)
        rwa [← Finset.union_inter_distrib_right, ← Finset.inter_inter_distrib_right] at h
    have hB : greedyVec (G.blockEdgeCut e C) σ ∈ basePolyhedron (G.blockEdgeCut e C) :=
      greedyVec_mem_basePolyhedron (G.blockEdgeCut_empty e C) hsubBC σ
    have hle := sum_mul_le_lovaszExtension_of_mem_basePolyhedron (G.blockEdgeCut_empty e C) z' hB
    have heq : ∑ v : V, z' v * greedyVec (G.blockEdgeCut e C) σ v =
        ∑ v : V, z v * greedyVec (G.blockEdgeCut e C) σ v := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hvC : v ∈ C
      · rw [h v hvC]
      · simp [hsupp σ v hvC]
    rwa [heq, ← lovaszExtension_eq_sum_greedyVec _ hσ] at hle
  have hle2 : lovaszExtension (G.blockEdgeCut e C) z' ≤ lovaszExtension (G.blockEdgeCut e C) z := by
    have hsubBC : TauCeti.IsSubmodular (G.blockEdgeCut e C) :=
      (TauCeti.isSubmodular_def _).mpr fun A₁ A₂ ↦ by
        have h := (G.isSubmodular_edgeCut e).apply (A₁ ∩ C) (A₂ ∩ C)
        rwa [← Finset.union_inter_distrib_right, ← Finset.inter_inter_distrib_right] at h
    have hB : greedyVec (G.blockEdgeCut e C) σ' ∈ basePolyhedron (G.blockEdgeCut e C) :=
      greedyVec_mem_basePolyhedron (G.blockEdgeCut_empty e C) hsubBC σ'
    have hle := sum_mul_le_lovaszExtension_of_mem_basePolyhedron (G.blockEdgeCut_empty e C) z hB
    have heq : ∑ v : V, z v * greedyVec (G.blockEdgeCut e C) σ' v =
        ∑ v : V, z' v * greedyVec (G.blockEdgeCut e C) σ' v := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hvC : v ∈ C
      · rw [h v hvC]
      · simp [hsupp σ' v hvC]
    rwa [heq, ← lovaszExtension_eq_sum_greedyVec _ hσ'] at hle
  exact le_antisymm hle1 hle2

/-- Blockwise subgradient restriction: if `t_e ∈ G.edgeSubdiff e z` and `C ∈ e.image (G.eComp e)`,
then `restrictVec t_e C ∈ lovaszSubdiff (G.blockEdgeCut e C) z`. -/
theorem restrictVec_mem_lovaszSubdiff_blockEdgeCut {e C : Finset V} {z t_e : V → ℝ}
    (ht : t_e ∈ G.edgeSubdiff e z) (hCe : C ∈ e.image (G.eComp e)) :
    restrictVec t_e C ∈ lovaszSubdiff (G.blockEdgeCut e C) z := by
  have hsub_all : ∀ B ∈ e.image (G.eComp e),
      restrictVec t_e B ∈ basePolyhedron (G.blockEdgeCut e B) := by
    intro B hBe
    obtain ⟨u, hue, rfl⟩ := Finset.mem_image.mp hBe
    have htB : t_e ∈ basePolyhedron (G.edgeCut e) :=
      ((mem_lovaszSubdiff_iff_mem_basePolyhedron (G.edgeCut_empty e)
        (G.isSubmodular_edgeCut e)).mp ht).1
    obtain ⟨htE, htU⟩ := mem_basePolyhedron_iff.mp htB
    refine mem_basePolyhedron_iff.mpr ⟨mem_extendedPolymatroid_iff.mpr fun S ↦ ?_, ?_⟩
    · have hsum : ∑ v ∈ S, restrictVec t_e (G.eComp e u) v = ∑ v ∈ S ∩ G.eComp e u, t_e v := by
        calc ∑ v ∈ S, restrictVec t_e (G.eComp e u) v
          _ = ∑ v ∈ S, if v ∈ G.eComp e u then t_e v else 0 :=
              Finset.sum_congr rfl fun v _ ↦ restrictVec_def _ _ _
          _ = ∑ v ∈ S.filter (· ∈ G.eComp e u), t_e v := (Finset.sum_filter _ _).symm
          _ = ∑ v ∈ S ∩ G.eComp e u, t_e v := by congr 1
      exact (le_of_eq hsum).trans (htE (S ∩ G.eComp e u))
    · have h1 : ∑ v ∈ G.eComp e u, t_e v ≤ 0 := by
        simpa [G.edgeCut_eComp_eq_zero hue] using htE (G.eComp e u)
      have h2 : ∑ v ∈ e \ G.eComp e u, t_e v ≤ 0 := by
        have h0 : G.edgeCut e (e \ G.eComp e u) = 0 := by
          rw [G.edgeCut_sdiff_self, G.edgeCut_eComp_eq_zero hue]
        simpa [h0] using htE (e \ G.eComp e u)
      have htot : ∑ v ∈ G.eComp e u, t_e v + ∑ v ∈ e \ G.eComp e u, t_e v = 0 := by
        have hu_split : G.eComp e u ∪ (e \ G.eComp e u) = e :=
          Finset.union_sdiff_of_subset (G.eComp_subset e u)
        rw [← Finset.sum_union Finset.disjoint_sdiff, hu_split]
        have he_sum : ∑ v ∈ e, t_e v = ∑ v : V, t_e v :=
          Finset.sum_subset (Finset.subset_univ e) fun v _ hve ↦
            G.apply_eq_zero_of_mem_edgeBasePolytope htB hve
        rw [he_sum, htU, G.edgeCut_univ]
      have hC0 : ∑ v ∈ G.eComp e u, t_e v = 0 := by linarith
      have hlhs : ∑ v : V, restrictVec t_e (G.eComp e u) v = ∑ v ∈ G.eComp e u, t_e v := by
        calc ∑ v : V, restrictVec t_e (G.eComp e u) v
          _ = ∑ v : V, if v ∈ G.eComp e u then t_e v else 0 :=
              Finset.sum_congr rfl fun v _ ↦ restrictVec_def _ _ _
          _ = ∑ v ∈ Finset.univ.filter (· ∈ G.eComp e u), t_e v := (Finset.sum_filter _ _).symm
          _ = ∑ v ∈ G.eComp e u, t_e v := by congr 1; ext v; simp
      rw [hlhs, hC0, blockEdgeCut_def, Finset.univ_inter, G.edgeCut_eComp_eq_zero hue]
  have hle_each : ∀ B ∈ e.image (G.eComp e),
      ∑ v : V, z v * restrictVec t_e B v ≤ lovaszExtension (G.blockEdgeCut e B) z := fun B hBe ↦
    sum_mul_le_lovaszExtension_of_mem_basePolyhedron (G.blockEdgeCut_empty e B) z (hsub_all B hBe)
  have hsum_eq : ∑ B ∈ e.image (G.eComp e), ∑ v : V, z v * restrictVec t_e B v =
      ∑ B ∈ e.image (G.eComp e), lovaszExtension (G.blockEdgeCut e B) z := by
    rw [← G.edgeLovasz_eq_sum_eComp e z, edgeLovasz_def,
      ← sum_mul_eq_lovaszExtension_of_mem_lovaszSubdiff (G.edgeSubdiff_def e z ▸ ht),
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.mul_sum]
    by_cases hve : v ∈ e
    · congr 1
      have hmem : G.eComp e v ∈ e.image (G.eComp e) := Finset.mem_image.mpr ⟨v, hve, rfl⟩
      rw [Finset.sum_eq_single (G.eComp e v)]
      · simp [G.self_mem_eComp hve]
      · intro B hBe hne
        obtain ⟨u, hue, rfl⟩ := Finset.mem_image.mp hBe
        have hdisj := (G.eComp_eq_or_disjoint hue hve).resolve_left hne
        have hnot : v ∉ G.eComp e u := Finset.disjoint_right.mp hdisj (G.self_mem_eComp hve)
        simp [hnot]
      · intro hn; exact absurd hmem hn
    · have ht0 := G.apply_eq_zero_of_mem_edgeSubdiff ht hve
      have hsum0 : ∑ B ∈ e.image (G.eComp e), restrictVec t_e B v = 0 :=
        Finset.sum_eq_zero fun B hBe ↦ by
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hBe
          exact restrictVec_of_notMem _ fun hv ↦ hve (G.eComp_subset e u hv)
      rw [hsum0, ht0]
  have heq_C : ∑ v : V, z v * restrictVec t_e C v = lovaszExtension (G.blockEdgeCut e C) z := by
    by_contra hne
    have hlt := lt_of_le_of_ne (hle_each C hCe) hne
    have hsum_lt := Finset.sum_lt_sum hle_each ⟨C, hCe, hlt⟩
    linarith
  exact (mem_lovaszSubdiff_iff_mem_basePolyhedron (G.blockEdgeCut_empty e C)
    (G.isSymmSubmodular_blockEdgeCut e hCe).submodular).mpr ⟨hsub_all C hCe, heq_C⟩

/-- Every nodal domain restriction `x|_{A ∩ C}` (`A ∈ strongNodalDomains x ∪ weakNodalDomains x`) is
strictly coordinate-order compatible with `x|_C` on each clique block `C ∈ e.image (G.eComp e)`. -/
theorem coordStrictCompatible_nodal_on_eComp {e C A : Finset V} (he : e ∈ G.edges)
    (hCe : C ∈ e.image (G.eComp e)) {x : V → ℝ}
    (hA : A ∈ G.strongNodalDomains x ∨ A ∈ G.weakNodalDomains x) :
    CoordStrictCompatible (restrictVec x (A ∩ C)) (restrictVec x C) := by
  have hpos_or_neg :
      (∃ P : Finset V, (∀ w, w ∈ P ↔ (0 < x w)) ∧ G.IsMaxConnComponent P A ∨
        (∀ w, w ∈ P ↔ (0 ≤ x w)) ∧ G.IsMaxConnComponent P A) ∨
      (∃ P : Finset V, (∀ w, w ∈ P ↔ (x w < 0)) ∧ G.IsMaxConnComponent P A ∨
        (∀ w, w ∈ P ↔ (x w ≤ 0)) ∧ G.IsMaxConnComponent P A) := by
    rcases hA with hs | hw
    · rcases Finset.mem_union.mp hs with hp | hn
      · exact Or.inl ⟨_, Or.inl ⟨mem_posSupport_iff x,
          (G.mem_posStrongNodalDomains_iff x A).mp hp⟩⟩
      · exact Or.inr ⟨_, Or.inl ⟨mem_negSupport_iff x,
          (G.mem_negStrongNodalDomains_iff x A).mp hn⟩⟩
    · rcases Finset.mem_union.mp hw with hp | hn
      · exact Or.inl ⟨_, Or.inr ⟨mem_nonnegSupport_iff x,
          ((G.mem_posWeakNodalDomains_iff x A).mp hp).1⟩⟩
      · exact Or.inr ⟨_, Or.inr ⟨mem_nonposSupport_iff x,
          ((G.mem_negWeakNodalDomains_iff x A).mp hn).1⟩⟩
  intro u w hgt
  rcases hpos_or_neg with ⟨P, hP_case⟩ | ⟨P, hP_case⟩
  · have hA_nn : ∀ z ∈ A, 0 ≤ x z := by
      rcases hP_case with ⟨hP, hcomp⟩ | ⟨hP, hcomp⟩
      · exact fun z hz ↦ ((hP z).mp (hcomp.2.1 hz)).le
      · exact fun z hz ↦ (hP z).mp (hcomp.2.1 hz)
    have hw_nn : 0 ≤ restrictVec x (A ∩ C) w := by
      by_cases hwAC : w ∈ A ∩ C
      · simp [hwAC, hA_nn w (Finset.mem_inter.mp hwAC).1]
      · simp [hwAC]
    have hu_pos : 0 < restrictVec x (A ∩ C) u := lt_of_le_of_lt hw_nn hgt
    have huAC : u ∈ A ∩ C := by
      by_contra hn; simp [hn] at hu_pos
    obtain ⟨huA, huC⟩ := Finset.mem_inter.mp huAC
    rw [restrictVec_of_mem x huAC] at hu_pos hgt
    rw [restrictVec_of_mem x huC]
    by_cases hwC : w ∈ C
    · rw [restrictVec_of_mem x hwC]
      by_cases hwA : w ∈ A
      · rw [restrictVec_of_mem x (Finset.mem_inter.mpr ⟨hwA, hwC⟩)] at hgt
        exact hgt
      · have huv : u ≠ w := fun h ↦ hwA (h ▸ huA)
        have hadj := G.effectiveGraph_adj_of_mem_eComp he hCe huC hwC huv
        have hwx_neg : x w ≤ 0 := by
          rcases hP_case with ⟨hP, hcomp⟩ | ⟨hP, hcomp⟩
          · by_contra hge
            push Not at hge
            exact hwA (G.mem_of_isMaxConnComponent_of_adj hcomp huA ((hP w).mpr hge) hadj)
          · by_contra hge
            push Not at hge
            exact hwA (G.mem_of_isMaxConnComponent_of_adj hcomp huA ((hP w).mpr hge.le) hadj)
        linarith
    · rw [restrictVec_of_notMem x hwC]
      exact hu_pos
  · have hA_np : ∀ z ∈ A, x z ≤ 0 := by
      rcases hP_case with ⟨hP, hcomp⟩ | ⟨hP, hcomp⟩
      · exact fun z hz ↦ ((hP z).mp (hcomp.2.1 hz)).le
      · exact fun z hz ↦ (hP z).mp (hcomp.2.1 hz)
    have hu_np : restrictVec x (A ∩ C) u ≤ 0 := by
      by_cases huAC : u ∈ A ∩ C
      · simp [huAC, hA_np u (Finset.mem_inter.mp huAC).1]
      · simp [huAC]
    have hw_neg : restrictVec x (A ∩ C) w < 0 := lt_of_lt_of_le hgt hu_np
    have hwAC : w ∈ A ∩ C := by
      by_contra hn; simp [hn] at hw_neg
    obtain ⟨hwA, hwC⟩ := Finset.mem_inter.mp hwAC
    rw [restrictVec_of_mem x hwAC] at hw_neg hgt
    rw [restrictVec_of_mem x hwC]
    by_cases huC : u ∈ C
    · rw [restrictVec_of_mem x huC]
      by_cases huA : u ∈ A
      · rw [restrictVec_of_mem x (Finset.mem_inter.mpr ⟨huA, huC⟩)] at hgt
        exact hgt
      · have hwu : w ≠ u := fun h ↦ huA (h ▸ hwA)
        have hadj := G.effectiveGraph_adj_of_mem_eComp he hCe hwC huC hwu
        have hux_nn : 0 ≤ x u := by
          rcases hP_case with ⟨hP, hcomp⟩ | ⟨hP, hcomp⟩
          · by_contra hle
            push Not at hle
            exact huA (G.mem_of_isMaxConnComponent_of_adj hcomp hwA ((hP u).mpr hle) hadj)
          · by_contra hle
            push Not at hle
            exact huA (G.mem_of_isMaxConnComponent_of_adj hcomp hwA ((hP u).mpr hle.le) hadj)
        linarith
    · rw [restrictVec_of_notMem x huC]
      exact hw_neg

/-- Exact nodal subgradient pairing: for `e ∈ G.edges`, `t_e ∈ G.edgeSubdiff e x`, and any strong or
weak nodal domain `A`, `∑_v (x|_A)_v (t_e)_v = f_e(x|_A)`. -/
theorem sum_mul_restrictVec_eq_edgeLovasz {e A : Finset V} (he : e ∈ G.edges) {x t_e : V → ℝ}
    (ht : t_e ∈ G.edgeSubdiff e x)
    (hA : A ∈ G.strongNodalDomains x ∨ A ∈ G.weakNodalDomains x) :
    ∑ v : V, restrictVec x A v * t_e v = G.edgeLovasz e (restrictVec x A) := by
  rw [G.edgeLovasz_eq_sum_eComp e (restrictVec x A)]
  have hlhs : ∑ v : V, restrictVec x A v * t_e v =
      ∑ C ∈ e.image (G.eComp e), ∑ v : V, restrictVec x (A ∩ C) v * restrictVec t_e C v := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hve : v ∈ e
    · have hmem : G.eComp e v ∈ e.image (G.eComp e) := Finset.mem_image.mpr ⟨v, hve, rfl⟩
      rw [Finset.sum_eq_single (G.eComp e v)]
      · have hvC : v ∈ G.eComp e v := G.self_mem_eComp hve
        by_cases hvA : v ∈ A <;> simp [hvA, hvC]
      · intro C hCe hne
        obtain ⟨u, hue, rfl⟩ := Finset.mem_image.mp hCe
        have hdisj := (G.eComp_eq_or_disjoint hue hve).resolve_left hne
        have hnot : v ∉ G.eComp e u := Finset.disjoint_right.mp hdisj (G.self_mem_eComp hve)
        simp [hnot]
      · intro hn; exact absurd hmem hn
    · rw [G.apply_eq_zero_of_mem_edgeSubdiff ht hve, mul_zero]
      exact (Finset.sum_eq_zero fun C hCe ↦ by
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hCe
        have hnot : v ∉ G.eComp e u := fun hv ↦ hve (G.eComp_subset e u hv)
        simp [hnot]).symm
  rw [hlhs]
  refine Finset.sum_congr rfl fun C hCe ↦ ?_
  have htC : restrictVec t_e C ∈ lovaszSubdiff (G.blockEdgeCut e C) (restrictVec x C) := by
    have htC0 := G.restrictVec_mem_lovaszSubdiff_blockEdgeCut ht hCe
    rw [mem_lovaszSubdiff_iff_mem_basePolyhedron (G.blockEdgeCut_empty e C)
      (G.isSymmSubmodular_blockEdgeCut e hCe).submodular] at htC0 ⊢
    refine ⟨htC0.1, ?_⟩
    rw [← G.lovaszExtension_blockEdgeCut_congr e C (z := x) (z' := restrictVec x C)
      (fun v hv ↦ (restrictVec_of_mem x hv).symm), ← htC0.2]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hvC : v ∈ C <;> simp [hvC]
  have hcompat := G.coordStrictCompatible_nodal_on_eComp he hCe hA
  have hpair := sum_mul_eq_lovaszExtension_of_coordStrictCompatible (G.blockEdgeCut_empty e C)
    (G.isSymmSubmodular_blockEdgeCut e hCe).submodular hcompat htC
  rw [hpair]
  exact G.lovaszExtension_blockEdgeCut_congr e C fun v hv ↦ by
    by_cases hvA : v ∈ A <;> simp [hvA, hv]

/-- Additive nodal decomposition `f_e(x) = ∑_{A ∈ strongNodalDomains x} f_e(x|_A)` for
`e ∈ G.edges`.
-/
theorem edgeLovasz_eq_sum_strongNodalDomains {e : Finset V} (he : e ∈ G.edges) (x : V → ℝ) :
    G.edgeLovasz e x = ∑ A ∈ G.strongNodalDomains x, G.edgeLovasz e (restrictVec x A) := by
  obtain ⟨t_e, ht⟩ := nonempty_lovaszSubdiff (G.edgeCut_empty e) (G.isSubmodular_edgeCut e) x
  have ht' : t_e ∈ G.edgeSubdiff e x := ht
  conv_lhs => rw [edgeLovasz_def, ← sum_mul_eq_lovaszExtension_of_mem_lovaszSubdiff ht,
    ← G.sum_restrictVec_strongNodalDomains x]
  trans ∑ A ∈ G.strongNodalDomains x, ∑ v : V, restrictVec x A v * t_e v
  · simp only [Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  · exact Finset.sum_congr rfl fun A hA ↦ G.sum_mul_restrictVec_eq_edgeLovasz he ht' (Or.inl hA)

/-- Additive nodal decomposition `f_e(x) = ∑_{A ∈ weakNodalDomains x} f_e(x|_A)` for `e ∈ G.edges`.
-/
theorem edgeLovasz_eq_sum_weakNodalDomains {e : Finset V} (he : e ∈ G.edges) (x : V → ℝ) :
    G.edgeLovasz e x = ∑ A ∈ G.weakNodalDomains x, G.edgeLovasz e (restrictVec x A) := by
  obtain ⟨t_e, ht⟩ := nonempty_lovaszSubdiff (G.edgeCut_empty e) (G.isSubmodular_edgeCut e) x
  have ht' : t_e ∈ G.edgeSubdiff e x := ht
  conv_lhs => rw [edgeLovasz_def, ← sum_mul_eq_lovaszExtension_of_mem_lovaszSubdiff ht,
    ← G.sum_restrictVec_weakNodalDomains x]
  trans ∑ A ∈ G.weakNodalDomains x, ∑ v : V, restrictVec x A v * t_e v
  · simp only [Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  · exact Finset.sum_congr rfl fun A hA ↦ G.sum_mul_restrictVec_eq_edgeLovasz he ht' (Or.inr hA)

private theorem sum_mul_rpow_le_sum_rpow_mul {ι : Type*} (s : Finset ι) {p : ℝ} (hp : 1 ≤ p)
    {α w : ι → ℝ} (hα : ∀ i ∈ s, 0 ≤ α i) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, α i * w i) ^ p ≤
      (∑ i ∈ s, α i ^ p * w i) * (if p = 1 then 1 else (∑ i ∈ s, w i) ^ (p - 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  by_cases hp1 : p = 1
  · subst hp1
    simp only [↓reduceIte, mul_one, Real.rpow_one]
    exact le_rfl
  · simp only [hp1, ↓reduceIte]
    have hp_gt : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
    let W := ∑ i ∈ s, w i
    have hW_nn : 0 ≤ W := Finset.sum_nonneg hw
    rcases eq_or_lt_of_le hW_nn with hW0 | hW_pos
    · have hw0 : ∀ i ∈ s, w i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hw).mp hW0.symm
      have hl0 : ∑ i ∈ s, α i * w i = 0 := Finset.sum_eq_zero fun i hi ↦ by simp [hw0 i hi]
      rw [hl0, Real.zero_rpow hp0.ne']
      exact mul_nonneg (Finset.sum_nonneg fun i hi ↦
        mul_nonneg (Real.rpow_nonneg (hα i hi) p) (hw i hi))
        (Real.rpow_nonneg hW_nn _)
    · have hjensen := (convexOn_rpow hp).map_sum_le
        (t := s) (w := fun i ↦ w i / W) (p := α)
        (fun i hi ↦ div_nonneg (hw i hi) hW_pos.le)
        (by rw [← Finset.sum_div, div_self hW_pos.ne'])
        (fun i hi ↦ Set.mem_Ici.mpr (hα i hi))
      have hmul := mul_le_mul_of_nonneg_right hjensen (Real.rpow_nonneg hW_pos.le p)
      dsimp only [smul_eq_mul] at hmul
      have hlhs : (∑ i ∈ s, w i / W * α i) ^ p * W ^ p = (∑ i ∈ s, α i * w i) ^ p := by
        rw [← Real.mul_rpow (Finset.sum_nonneg fun i hi ↦
          mul_nonneg (div_nonneg (hw i hi) hW_pos.le) (hα i hi)) hW_pos.le]
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        field_simp [hW_pos.ne']
      have hrhs : (∑ i ∈ s, w i / W * α i ^ p) * W ^ p =
          (∑ i ∈ s, α i ^ p * w i) * W ^ (p - 1) := by
        have hWp : W ^ p = W * W ^ (p - 1) := by
          calc W ^ p = W ^ (1 : ℝ) * W ^ (p - 1) := by rw [← Real.rpow_add hW_pos, add_sub_cancel]
            _ = W * W ^ (p - 1) := by rw [Real.rpow_one]
        rw [hWp, ← mul_assoc, Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hW_pos.ne']
      rwa [hlhs, hrhs] at hmul

private theorem edgeLovasz_linear_comb_le (e : Finset V) (D : Finset (Finset V))
    (α : Finset V → ℝ) (x : V → ℝ) :
    G.edgeLovasz e (∑ A ∈ D, α A • restrictVec x A) ≤
      ∑ A ∈ D, |α A| * G.edgeLovasz e (restrictVec x A) := by
  induction D using Finset.cons_induction with
  | empty =>
    have h0 : G.edgeLovasz e 0 = 0 := by simpa using G.edgeLovasz_smul e 0 0
    simp [h0]
  | cons A₀ s hA₀ ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    have hsub := (isSubmodular_iff_lovaszExtension_subadditive (G.edgeCut_empty e)).mp
      (G.isSubmodular_edgeCut e) (α A₀ • restrictVec x A₀) (∑ A ∈ s, α A • restrictVec x A)
    rw [← edgeLovasz_def, ← edgeLovasz_def, ← edgeLovasz_def, G.edgeLovasz_smul] at hsub
    linarith

/-- **Nodal space energy inequality on `Ξ(x)`**: for any `1 ≤ p`, any `△_p`-eigenpair `(lam, x)`,
and any vector `y ∈ G.strongNodalSpace x`, `G.pDirichlet p y.ofLp ≤ lam * G.lpMuNormPow p y.ofLp`.
-/
theorem pDirichlet_le_of_mem_strongNodalSpace {p lam : ℝ} (hp : 1 ≤ p) {x : V → ℝ}
    (heig : G.IsEigenpair p lam x) {y : EuclideanSpace ℝ V} (hy : y ∈ G.strongNodalSpace x) :
    G.pDirichlet p y.ofLp ≤ lam * G.lpMuNormPow p y.ofLp := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [strongNodalSpace_def] at hy
  obtain ⟨α, _, hy_eq⟩ := exists_coeff_of_mem_span_restrictVec x (G.strongNodalDomains x) hy
  obtain ⟨_, z, ⟨t, ht, rfl⟩, u, huS, hzu⟩ := heig
  have hzu' : lam • u = ∑ e ∈ G.edges,
      (if p = 1 then G.edgeScale e else G.edgeScale e * G.edgeLovasz e x ^ (p - 1)) • t e := hzu
  have hA_pair : ∀ A ∈ G.strongNodalDomains x,
      lam * G.lpMuNormPow p (restrictVec x A) =
        ∑ e ∈ G.edges,
          (if p = 1 then G.edgeScale e else G.edgeScale e * G.edgeLovasz e x ^ (p - 1)) *
            G.edgeLovasz e (restrictVec x A) := by
    intro A hA
    have hlhs : lam * G.lpMuNormPow p (restrictVec x A) =
        ∑ v : V, restrictVec x A v * (lam • u) v := by
      obtain ⟨s_u, hs_u, hu_eq⟩ := huS
      rw [lpMuNormPow_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hvA : v ∈ A
      · rw [restrictVec_of_mem x hvA, Pi.smul_apply, smul_eq_mul, hu_eq v]
        by_cases hp1 : p = 1
        · subst hp1
          have hsv : s_u v ∈ realSignSet (x v) := by simpa [powerSignSet_def] using hs_u v
          have hm := (abs_le_one_and_mul_eq_abs_of_mem_realSignSet hsv).2
          rw [Real.rpow_one]
          calc lam * (G.mu v * |x v|) = lam * (G.mu v * (s_u v * x v)) := by rw [hm]
            _ = x v * (lam * (G.mu v * s_u v)) := by ring
        · obtain ⟨η, hη, hsv⟩ := (by simpa [powerSignSet_def, hp1] using hs_u v :
            ∃ η ∈ realSignSet (x v), s_u v = |x v| ^ (p - 1) * η)
          have hm : x v * η = |x v| := by
            linarith [(abs_le_one_and_mul_eq_abs_of_mem_realSignSet hη).2]
          rw [hsv]
          by_cases hxv : x v = 0
          · simp [hxv, Real.zero_rpow hp0.ne']
          · have habs : 0 < |x v| := abs_pos.mpr hxv
            calc lam * (G.mu v * |x v| ^ p)
              _ = lam * (G.mu v * (|x v| ^ (p - 1) * |x v| ^ (1 : ℝ))) := by
                rw [← Real.rpow_add habs, sub_add_cancel]
              _ = lam * (G.mu v * (|x v| ^ (p - 1) * (x v * η))) := by rw [Real.rpow_one, hm]
              _ = x v * (lam * (G.mu v * (|x v| ^ (p - 1) * η))) := by ring
      · simp [hvA, Real.zero_rpow hp0.ne']
    rw [hlhs, hzu']
    trans ∑ v : V, ∑ e ∈ G.edges, restrictVec x A v *
        ((if p = 1 then G.edgeScale e else G.edgeScale e * G.edgeLovasz e x ^ (p - 1)) * t e v)
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ ↦ by simp [Pi.smul_apply, smul_eq_mul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [← G.sum_mul_restrictVec_eq_edgeLovasz he (ht e he) (Or.inl hA), Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
  have hy_norm : G.lpMuNormPow p y.ofLp =
      ∑ A ∈ G.strongNodalDomains x, |α A| ^ p * G.lpMuNormPow p (restrictVec x A) := by
    rw [hy_eq, lpMuNormPow_def]
    trans ∑ v : V, ∑ A ∈ G.strongNodalDomains x,
        G.mu v * (|α A| ^ p * |restrictVec x A v| ^ p)
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_apply]
      by_cases hex : ∃ A ∈ G.strongNodalDomains x, v ∈ A
      · obtain ⟨A₀, hA₀, hvA₀⟩ := hex
        have hsingle1 : ∑ A ∈ G.strongNodalDomains x, (α A • restrictVec x A) v = α A₀ * x v := by
          rw [Finset.sum_eq_single A₀]
          · simp [hvA₀]
          · intro B hB hBA
            have hnot : v ∉ B := Finset.disjoint_left.mp
              (G.pairwiseDisjoint_strongNodalDomains x hA₀ hB hBA.symm) hvA₀
            simp [hnot]
          · intro hn; exact absurd hA₀ hn
        have hsingle2 : ∑ A ∈ G.strongNodalDomains x,
            G.mu v * (|α A| ^ p * |restrictVec x A v| ^ p) =
            G.mu v * (|α A₀| ^ p * |x v| ^ p) := by
          rw [Finset.sum_eq_single A₀]
          · simp [hvA₀]
          · intro B hB hBA
            have hnot : v ∉ B := Finset.disjoint_left.mp
              (G.pairwiseDisjoint_strongNodalDomains x hA₀ hB hBA.symm) hvA₀
            simp [hnot, Real.zero_rpow hp0.ne']
          · intro hn; exact absurd hA₀ hn
        rw [hsingle1, hsingle2, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      · push Not at hex
        have hs1 : ∑ A ∈ G.strongNodalDomains x, (α A • restrictVec x A) v = 0 :=
          Finset.sum_eq_zero fun A hA ↦ by simp [hex A hA]
        have hs2 : ∑ A ∈ G.strongNodalDomains x,
            G.mu v * (|α A| ^ p * |restrictVec x A v| ^ p) = 0 :=
          Finset.sum_eq_zero fun A hA ↦ by simp [hex A hA, Real.zero_rpow hp0.ne']
        rw [hs1, hs2, abs_zero, Real.zero_rpow hp0.ne', mul_zero]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [lpMuNormPow_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hy_norm, Finset.mul_sum]
  have hrhs_eq : ∑ A ∈ G.strongNodalDomains x,
      lam * (|α A| ^ p * G.lpMuNormPow p (restrictVec x A)) =
      ∑ e ∈ G.edges, G.edgeScale e *
        ((∑ A ∈ G.strongNodalDomains x, |α A| ^ p * G.edgeLovasz e (restrictVec x A)) *
          (if p = 1 then 1 else G.edgeLovasz e x ^ (p - 1))) := by
    trans ∑ A ∈ G.strongNodalDomains x, |α A| ^ p * (lam * G.lpMuNormPow p (restrictVec x A))
    · exact Finset.sum_congr rfl fun A _ ↦ by ring
    · trans ∑ A ∈ G.strongNodalDomains x, ∑ e ∈ G.edges,
          |α A| ^ p *
            ((if p = 1 then G.edgeScale e else G.edgeScale e * G.edgeLovasz e x ^ (p - 1)) *
              G.edgeLovasz e (restrictVec x A))
      · refine Finset.sum_congr rfl fun A hA ↦ by rw [hA_pair A hA, Finset.mul_sum]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun A _ ↦ ?_
        by_cases hp1 : p = 1 <;> simp [hp1] <;> ring
  rw [hrhs_eq, hy_eq, pDirichlet_def]
  refine Finset.sum_le_sum fun e he ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (G.edgeScale_nonneg e)
  have hlin_le := G.edgeLovasz_linear_comb_le e (G.strongNodalDomains x) α x
  have hpow_le : G.edgeLovasz e (∑ A ∈ G.strongNodalDomains x, α A • restrictVec x A) ^ p ≤
      (∑ A ∈ G.strongNodalDomains x, |α A| * G.edgeLovasz e (restrictVec x A)) ^ p :=
    Real.rpow_le_rpow (G.edgeLovasz_nonneg e _) hlin_le hp0.le
  have hjen := sum_mul_rpow_le_sum_rpow_mul (G.strongNodalDomains x) hp
    (fun A _ ↦ abs_nonneg (α A)) (fun A _ ↦ G.edgeLovasz_nonneg e (restrictVec x A))
  rw [← G.edgeLovasz_eq_sum_strongNodalDomains he x] at hjen
  exact hpow_le.trans hjen

/-- **Nodal space energy inequality on `ξ(x)`**: for any `1 ≤ p`, any `△_p`-eigenpair `(lam, x)`,
and any vector `y ∈ G.weakNodalSpace x`, `G.pDirichlet p y.ofLp ≤ lam * G.lpMuNormPow p y.ofLp`. -/
theorem pDirichlet_le_of_mem_weakNodalSpace {p lam : ℝ} (hp : 1 ≤ p) {x : V → ℝ}
    (heig : G.IsEigenpair p lam x) {y : EuclideanSpace ℝ V} (hy : y ∈ G.weakNodalSpace x) :
    G.pDirichlet p y.ofLp ≤ lam * G.lpMuNormPow p y.ofLp :=
  G.pDirichlet_le_of_mem_strongNodalSpace hp heig (G.weakNodalSpace_le_strongNodalSpace x hy)

/-- **Exact `p = 1` tightness on same-sign strong nodal combinations**: when `(lam, x)` is a
`△_1`-eigenpair and `α : Finset V → ℝ` is nonnegative on `G.strongNodalDomains x`, the combination
`y = ∑_{A ∈ strongNodalDomains x} α A • x|_A` satisfies exact equality
`G.pDirichlet 1 y = lam * G.lpMuNormPow 1 y`. -/
theorem pDirichlet_one_eq_of_nonneg_strongNodal {lam : ℝ} {x : V → ℝ}
    (heig : G.IsEigenpair 1 lam x) {α : Finset V → ℝ}
    (hα : ∀ A ∈ G.strongNodalDomains x, 0 ≤ α A) :
    G.pDirichlet 1 (∑ A ∈ G.strongNodalDomains x, α A • restrictVec x A) =
      lam * G.lpMuNormPow 1 (∑ A ∈ G.strongNodalDomains x, α A • restrictVec x A) := by
  let y : V → ℝ := ∑ A ∈ G.strongNodalDomains x, α A • restrictVec x A
  have hy_mem : WithLp.toLp 2 y ∈ G.strongNodalSpace x := by
    rw [strongNodalSpace_def]
    have hlp : WithLp.toLp 2 y =
        ∑ A ∈ G.strongNodalDomains x, α A • WithLp.toLp 2 (restrictVec x A) := by
      ext v
      have hind : ∀ s : Finset (Finset V),
          (∑ A ∈ s, α A • WithLp.toLp 2 (restrictVec x A)).ofLp v =
            (∑ A ∈ s, α A • restrictVec x A) v := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]; simp
      exact (hind _).symm
    rw [hlp]
    exact Submodule.sum_mem _ fun A hA ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, hA, rfl⟩)
  apply le_antisymm (G.pDirichlet_le_of_mem_strongNodalSpace le_rfl heig hy_mem)
  -- For the reverse inequality, `CoordStrictCompatible (restrictVec y C) (restrictVec x C)` holds
  -- on every clique block `C` because `α A ≥ 0` preserves signs!
  obtain ⟨_, z, ⟨t, ht, rfl⟩, u, huS, hzu⟩ := heig
  have hzu' : lam • u = ∑ e ∈ G.edges, G.edgeScale e • t e := by simpa using hzu
  have hy_norm : lam * G.lpMuNormPow 1 y = ∑ v : V, y v * (lam • u) v := by
    obtain ⟨s_u, hs_u, hu_eq⟩ := huS
    rw [lpMuNormPow_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hsv : s_u v ∈ realSignSet (x v) := by simpa [powerSignSet_def] using hs_u v
    have hm := (abs_le_one_and_mul_eq_abs_of_mem_realSignSet hsv).2
    rw [Real.rpow_one, Pi.smul_apply, smul_eq_mul, hu_eq v]
    dsimp [y]
    rw [Finset.sum_apply]
    by_cases hex : ∃ A ∈ G.strongNodalDomains x, v ∈ A
    · obtain ⟨A₀, hA₀, hvA₀⟩ := hex
      have hs1 : ∑ A ∈ G.strongNodalDomains x, (α A • restrictVec x A) v = α A₀ * x v := by
        rw [Finset.sum_eq_single A₀]
        · simp [hvA₀]
        · intro B hB hBA
          have hnot : v ∉ B := Finset.disjoint_left.mp
            (G.pairwiseDisjoint_strongNodalDomains x hA₀ hB hBA.symm) hvA₀
          simp [hnot]
        · intro hn; exact absurd hA₀ hn
      rw [hs1, abs_mul, abs_of_nonneg (hα A₀ hA₀), ← hm]
      ring
    · push Not at hex
      have hs1 : ∑ A ∈ G.strongNodalDomains x, (α A • restrictVec x A) v = 0 :=
        Finset.sum_eq_zero fun A hA ↦ by simp [hex A hA]
      rw [hs1, abs_zero, mul_zero, mul_zero, zero_mul]
  rw [hy_norm, hzu']
  have hrhs : ∑ v : V, y v * (∑ e ∈ G.edges, G.edgeScale e • t e) v =
      ∑ e ∈ G.edges, G.edgeScale e * ∑ v : V, y v * t e v := by
    trans ∑ v : V, ∑ e ∈ G.edges, y v * (G.edgeScale e * t e v)
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ ↦ by simp [Pi.smul_apply, smul_eq_mul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hrhs, pDirichlet_def]
  refine Finset.sum_le_sum fun e he ↦ mul_le_mul_of_nonneg_left ?_ (G.edgeScale_nonneg e)
  rw [Real.rpow_one, edgeLovasz_def]
  have htB : t e ∈ basePolyhedron (G.edgeCut e) :=
    ((mem_lovaszSubdiff_iff_mem_basePolyhedron (G.edgeCut_empty e)
      (G.isSubmodular_edgeCut e)).mp (ht e he)).1
  exact sum_mul_le_lovaszExtension_of_mem_basePolyhedron (G.edgeCut_empty e) y htB

/-- **Exact `p = 1` tightness on same-sign strong nodal combinations**: when `(lam, x)` is a
`△_1`-eigenpair and `α : Finset V → ℝ` is either everywhere nonnegative or everywhere nonpositive
on `G.strongNodalDomains x`, `y = ∑_{A ∈ strongNodalDomains x} α A • x|_A` satisfies exact
equality `G.pDirichlet 1 y = lam * G.lpMuNormPow 1 y`. -/
theorem pDirichlet_one_eq_of_sameSign_strongNodal {lam : ℝ} {x : V → ℝ}
    (heig : G.IsEigenpair 1 lam x) {α : Finset V → ℝ}
    (hα : (∀ A ∈ G.strongNodalDomains x, 0 ≤ α A) ∨
      (∀ A ∈ G.strongNodalDomains x, α A ≤ 0)) :
    G.pDirichlet 1 (∑ A ∈ G.strongNodalDomains x, α A • restrictVec x A) =
      lam * G.lpMuNormPow 1 (∑ A ∈ G.strongNodalDomains x, α A • restrictVec x A) := by
  rcases hα with hnn | hnp
  · exact G.pDirichlet_one_eq_of_nonneg_strongNodal heig hnn
  · have hneg_eq : (∑ A ∈ G.strongNodalDomains x, (-α A) • restrictVec x A) =
        -(∑ A ∈ G.strongNodalDomains x, α A • restrictVec x A) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun A _ ↦ neg_smul (α A) (restrictVec x A)
    have h1 := G.pDirichlet_one_eq_of_nonneg_strongNodal heig
      (α := fun A ↦ -α A) (fun A hA ↦ neg_nonneg.mpr (hnp A hA))
    rwa [hneg_eq, G.pDirichlet_neg, G.lpMuNormPow_neg] at h1

end NodalEnergyAnalysis

end SubmodularHypergraph

end
