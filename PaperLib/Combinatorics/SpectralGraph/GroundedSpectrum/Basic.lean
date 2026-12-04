module

public import PaperLib.Combinatorics.MatrixTree.Laplacian
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vertex-Grounded (Dirichlet) Graph Laplacians and Stubborn-Agent Operators

For a finite simple graph $G = (V, E)$ and a subset $S \subseteq V$ of grounded (Dirichlet or
stubborn) vertices, deleting the rows and columns indexed by $S$ from the combinatorial Laplacian
$L(G) = D(G) - A(G)$ yields the vertex-grounded Laplacian $L_g(G, S)$ indexed by the ungrounded
vertex subtype $\{v : V // v \notin S\}$.

This module establishes the structural, variational, and positivity properties of $L_g(G, S)$ and
its associated continuous-time and discrete-time stubborn-agent consensus operators:

1. **Grounded degrees and edge boundaries**: grounded neighbor counts
   `PaperLib.SimpleGraph.groundedDegree G S v` ($\alpha_v = |N_G(v) \cap S|$), directed cut
   cardinalities `PaperLib.SimpleGraph.edgeBoundaryCard G A` ($|\partial_G A| = e_G(A, A^c)$),
   degree decomposition across the induced complement $G[V \setminus S]$, and boundary-sum
   identities $|\partial_G S| = \sum_{v \notin S} \alpha_v \le |S|(|V| - |S|)$.
2. **Principal-submatrix Dirichlet Laplacian and Matrix-Tree bridge**:
   `PaperLib.SimpleGraph.dirichletLapMatrix R G S`, exact additive decomposition
   $L_g(G, S) = L(G[V \setminus S]) + \mathrm{diag}(\alpha)$, exact identification with
   `SimpleGraph.groundedLapMatrix` from `PaperLib.Combinatorics.MatrixTree.Laplacian`, row/column
   sums, quadratic form, and the subset-indicator Rayleigh identity
   $\mathbf{1}_X^\top L_g(G, S) \mathbf{1}_X = |\partial_G X|$ for all $X \subseteq V \setminus S$.
3. **Positive definiteness, nonsingular M-matrix structure, and inverse nonnegativity**:
   positive semidefiniteness, exact kernel and positive-definiteness characterizations via
   connected components of $G[V \setminus S]$ reaching $S$, automatic positive definiteness when
   $G$ is connected and $S \ne \emptyset$, Z-matrix and nonsingular M-matrix membership, and
   entrywise nonnegativity of $(L_g(G, S))^{-1}$.
4. **Stubborn-agent coupling and discrete consensus dynamics**:
   off-diagonal coupling block `PaperLib.SimpleGraph.stubbornCouplingMatrix G R S` ($L_{12}$),
   row-sum conservation $L_g \mathbf{1} + L_{12} \mathbf{1} = 0$, unique constant-opinion
   equilibrium $-(L_g)^{-1} L_{12}(c \mathbf{1}) = c \mathbf{1}$, discrete DeGroot grounded
   operator `PaperLib.SimpleGraph.stubbornConsensusMatrix G S k` ($A_g = I - k^{-1} L_g$),
   entrywise nonnegativity for $k \ge \Delta(G)$, and exact spectral-radius/eigenvalue shift
   $\lambda_{\max}(A_g) = 1 - k^{-1} \lambda_{\min}(L_g)$.

## Main declarations

- `PaperLib.SimpleGraph.groundedDegree`, `PaperLib.SimpleGraph.groundedDegree_def`,
  `PaperLib.SimpleGraph.groundedDegree_empty`, `PaperLib.SimpleGraph.groundedDegree_univ`,
  `PaperLib.SimpleGraph.groundedDegree_le_card`, `PaperLib.SimpleGraph.groundedDegree_le_degree`,
  `PaperLib.SimpleGraph.degree_induce_compl_add_groundedDegree`
- `PaperLib.SimpleGraph.edgeBoundaryCard`, `PaperLib.SimpleGraph.edgeBoundaryCard_def`,
  `PaperLib.SimpleGraph.edgeBoundaryCard_empty`, `PaperLib.SimpleGraph.edgeBoundaryCard_univ`,
  `PaperLib.SimpleGraph.edgeBoundaryCard_compl`,
  `PaperLib.SimpleGraph.edgeBoundaryCard_singleton`,
  `PaperLib.SimpleGraph.edgeBoundaryCard_eq_sum_groundedDegree`,
  `PaperLib.SimpleGraph.edgeBoundaryCard_le_card_mul_card_compl`
- `PaperLib.SimpleGraph.dirichletLapMatrix`, `PaperLib.SimpleGraph.dirichletLapMatrix_def`,
  `PaperLib.SimpleGraph.dirichletLapMatrix_apply`,
  `PaperLib.SimpleGraph.dirichletLapMatrix_apply_same`,
  `PaperLib.SimpleGraph.dirichletLapMatrix_apply_of_ne`,
  `PaperLib.SimpleGraph.isSymm_dirichletLapMatrix`,
  `PaperLib.SimpleGraph.isHermitian_dirichletLapMatrix`,
  `PaperLib.SimpleGraph.dirichletLapMatrix_eq_lapMatrix_induce_add_diagonal`,
  `PaperLib.SimpleGraph.dirichletLapMatrix_eq_groundedLapMatrix`,
  `PaperLib.SimpleGraph.sum_row_dirichletLapMatrix`,
  `PaperLib.SimpleGraph.sum_col_dirichletLapMatrix`,
  `PaperLib.SimpleGraph.ones_dotProduct_dirichletLapMatrix_ones`
- `PaperLib.SimpleGraph.dotProduct_dirichletLapMatrix_mulVec`,
  `PaperLib.SimpleGraph.indicator_dotProduct_dirichletLapMatrix_mulVec`,
  `PaperLib.SimpleGraph.posSemidef_dirichletLapMatrix`,
  `PaperLib.SimpleGraph.dirichletLapMatrix_mulVec_eq_zero_iff`,
  `PaperLib.SimpleGraph.posDef_dirichletLapMatrix_iff`,
  `PaperLib.SimpleGraph.Connected.posDef_dirichletLapMatrix`,
  `PaperLib.SimpleGraph.isZMatrix_dirichletLapMatrix`,
  `PaperLib.SimpleGraph.isNonsingularMMatrix_dirichletLapMatrix`,
  `PaperLib.SimpleGraph.det_dirichletLapMatrix_pos`,
  `PaperLib.SimpleGraph.inv_dirichletLapMatrix_nonneg`
- `PaperLib.SimpleGraph.stubbornCouplingMatrix`,
  `PaperLib.SimpleGraph.stubbornCouplingMatrix_def`,
  `PaperLib.SimpleGraph.stubbornCouplingMatrix_apply`,
  `PaperLib.SimpleGraph.dirichletLapMatrix_mulVec_ones_add_stubbornCouplingMatrix`,
  `PaperLib.SimpleGraph.neg_inv_dirichletLapMatrix_mul_stubbornCouplingMatrix_const`
- `PaperLib.SimpleGraph.stubbornConsensusMatrix`,
  `PaperLib.SimpleGraph.stubbornConsensusMatrix_def`,
  `PaperLib.SimpleGraph.isSymm_stubbornConsensusMatrix`,
  `PaperLib.SimpleGraph.stubbornConsensusMatrix_nonneg_of_maxDegree_le`,
  `PaperLib.SimpleGraph.stubbornConsensusMatrix_diag_pos_of_maxDegree_lt`,
  `PaperLib.SimpleGraph.sum_row_stubbornConsensusMatrix`,
  `PaperLib.SimpleGraph.maxEigenvalue_stubbornConsensusMatrix`

## References

- Andries E. Brouwer and Willem H. Haemers, *Spectra of Graphs*, Springer, 2011.
  DOI: 10.1007/978-1-4614-1939-6.
- Chris Godsil and Gordon Royle, *Algebraic Graph Theory*, Springer, 2001.
  DOI: 10.1007/978-1-4613-0163-9.
- Miroslav Fiedler, *Algebraic connectivity of graphs*, Czechoslovak Mathematical Journal 23
  (1973), 298–305. DOI: 10.21136/cmj.1973.101168.
- Ulla Miekkala, *Graph properties for splitting with grounded Laplacian matrices*, BIT 33 (1993),
  485–495. DOI: 10.1007/bf01990530.
-/

public section

open Finset Matrix _root_.SimpleGraph
open scoped BigOperators Matrix

namespace PaperLib.SimpleGraph

/-! ### 1. Grounded Degrees and Edge Boundaries -/

section GroundedDegreeAndBoundary

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Number $\alpha_v = |N_G(v) \cap S|$ of grounded neighbors in $S$ of a vertex $v \in V$. -/
@[expose] def groundedDegree (S : Finset V) (v : V) : ℕ :=
  #(G.neighborFinset v ∩ S)

/-- Definitional expansion of `PaperLib.SimpleGraph.groundedDegree`. -/
theorem groundedDegree_def (S : Finset V) (v : V) :
    groundedDegree G S v = #(G.neighborFinset v ∩ S) := rfl

/-- With an empty grounded set, every vertex has grounded degree zero. -/
@[simp]
theorem groundedDegree_empty (v : V) : groundedDegree G ∅ v = 0 := by
  simp [groundedDegree_def]

/-- When all vertices are grounded, the grounded degree equals the full graph degree. -/
@[simp]
theorem groundedDegree_univ (v : V) : groundedDegree G Finset.univ v = G.degree v := by
  simp [groundedDegree_def, card_neighborFinset_eq_degree]

/-- The grounded degree of any vertex is bounded above by the number $|S|$ of grounded nodes. -/
theorem groundedDegree_le_card (S : Finset V) (v : V) :
    groundedDegree G S v ≤ S.card :=
  Finset.card_le_card Finset.inter_subset_right

/-- The grounded degree of any vertex is bounded above by its full degree in $G$. -/
theorem groundedDegree_le_degree (S : Finset V) (v : V) :
    groundedDegree G S v ≤ G.degree v := by
  rw [groundedDegree_def, ← card_neighborFinset_eq_degree]
  exact Finset.card_le_card Finset.inter_subset_left

/-- For an ungrounded vertex $v \notin S$, its full degree in $G$ decomposes into its degree in the
induced subgraph $G[V \setminus S]$ plus its grounded degree $\alpha_v$. -/
theorem degree_induce_compl_add_groundedDegree (S : Finset V) (v : {u : V // u ∉ S}) :
    (G.induce {u : V | u ∉ S}).degree v + groundedDegree G S v.1 = G.degree v.1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, groundedDegree_def]
  have hind : ((G.induce {u : V | u ∉ S}).neighborFinset v).card =
      #(G.neighborFinset v.1 \ S) := by
    refine Finset.card_bij (fun u _ ↦ u.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · intro u hu
      exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v.1 u.1).mpr
        ((mem_neighborFinset _ v u).mp hu), u.2⟩
    · intro w hw
      obtain ⟨hwN, hwS⟩ := Finset.mem_sdiff.mp hw
      exact ⟨⟨w, hwS⟩, (mem_neighborFinset _ v ⟨w, hwS⟩).mpr
        ((G.mem_neighborFinset v.1 w).mp hwN), rfl⟩
  rw [hind, Finset.card_sdiff_add_card_inter]

/-- Number $|\partial_G A| = |\{(u, w) \in A \times A^c : u \sim_G w\}|$ of edges of $G$ with one
endpoint in $A$ and the other in $V \setminus A$. -/
@[expose] def edgeBoundaryCard (A : Finset V) : ℕ :=
  #((A ×ˢ Aᶜ).filter fun p : V × V ↦ G.Adj p.1 p.2)

/-- Definitional expansion of `PaperLib.SimpleGraph.edgeBoundaryCard`. -/
theorem edgeBoundaryCard_def (A : Finset V) :
    edgeBoundaryCard G A = #((A ×ˢ Aᶜ).filter fun p : V × V ↦ G.Adj p.1 p.2) := rfl

/-- The empty vertex set has empty edge boundary. -/
@[simp]
theorem edgeBoundaryCard_empty : edgeBoundaryCard G ∅ = 0 := by
  simp [edgeBoundaryCard_def]

/-- The full vertex set has empty edge boundary. -/
@[simp]
theorem edgeBoundaryCard_univ : edgeBoundaryCard G Finset.univ = 0 := by
  simp [edgeBoundaryCard_def]

/-- Edge boundary symmetry under complementation: $|\partial_G A^c| = |\partial_G A|$. -/
@[simp]
theorem edgeBoundaryCard_compl (A : Finset V) :
    edgeBoundaryCard G Aᶜ = edgeBoundaryCard G A := by
  rw [edgeBoundaryCard_def, edgeBoundaryCard_def]
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1) ?_
  · intro ⟨u, w⟩ hp
    obtain ⟨hmem, hadj⟩ := Finset.mem_filter.mp hp
    obtain ⟨hu, hw⟩ := Finset.mem_product.mp hmem
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨by simpa using hw, by simpa using hu⟩, hadj.symm⟩
  · intro ⟨u, w⟩ hp
    obtain ⟨hmem, hadj⟩ := Finset.mem_filter.mp hp
    obtain ⟨hu, hw⟩ := Finset.mem_product.mp hmem
    exact ⟨(w, u), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨by simpa using hw, by simpa using hu⟩, hadj.symm⟩, rfl⟩

/-- The edge boundary of a singleton $\{s\}$ has cardinality equal to the degree $d_G(s)$. -/
@[simp]
theorem edgeBoundaryCard_singleton (s : V) :
    edgeBoundaryCard G {s} = G.degree s := by
  rw [edgeBoundaryCard_def, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
  · intro ⟨u, w⟩ hp
    obtain ⟨hmem, hadj⟩ := Finset.mem_filter.mp hp
    obtain ⟨hu, _⟩ := Finset.mem_product.mp hmem
    rw [Finset.mem_singleton.mp hu] at hadj
    exact (G.mem_neighborFinset s w).mpr hadj
  · intro ⟨u₁, w₁⟩ hp₁ ⟨u₂, w₂⟩ hp₂ h
    have hu₁ := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1
    have hu₂ := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1
    exact Prod.ext (hu₁.trans hu₂.symm) h
  · intro w hw
    have hadj := (G.mem_neighborFinset s w).mp hw
    have hws : w ∈ ({s} : Finset V)ᶜ :=
      Finset.mem_compl.mpr (Finset.notMem_singleton.mpr (G.ne_of_adj hadj).symm)
    exact ⟨(s, w), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_singleton_self s, hws⟩, hadj⟩, rfl⟩

/-- Double-counting identity: $|\partial_G S|$ equals the sum of grounded degrees over
$V \setminus S$. -/
theorem edgeBoundaryCard_eq_sum_groundedDegree (S : Finset V) :
    edgeBoundaryCard G S = ∑ v : {u : V // u ∉ S}, groundedDegree G S v.1 := by
  rw [← edgeBoundaryCard_compl, edgeBoundaryCard_def]
  have hprod : ((Sᶜ ×ˢ Sᶜᶜ).filter fun p : V × V ↦ G.Adj p.1 p.2) =
      Sᶜ.biUnion (fun u ↦ (G.neighborFinset u ∩ S).map
        ⟨fun s ↦ (u, s), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := by
    ext ⟨u, s⟩
    simp only [compl_compl, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
      Finset.mem_map, Finset.mem_inter, mem_neighborFinset]
    constructor
    · rintro ⟨⟨hu, hs⟩, hadj⟩
      exact ⟨u, hu, s, ⟨hadj, hs⟩, rfl⟩
    · rintro ⟨u', hu', s', ⟨hadj, hs'⟩, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨⟨hu', hs'⟩, hadj⟩
  rw [hprod, Finset.card_biUnion]
  · simp only [Finset.card_map, ← groundedDegree_def]
    exact Finset.sum_bij (fun u hu ↦ ⟨u, Finset.mem_compl.mp hu⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun b _ ↦ ⟨b.1, Finset.mem_compl.mpr b.2, rfl⟩)
      (fun _ _ ↦ rfl)
  · intro u₁ _ u₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
    obtain ⟨_, _, hp₁⟩ := Finset.mem_map.mp hp₁
    obtain ⟨_, _, hp₂⟩ := Finset.mem_map.mp hp₂
    exact (congrArg Prod.fst hp₁).trans (congrArg Prod.fst hp₂).symm

/-- Universal cut upper bound $|\partial_G S| \le |S|(|V| - |S|)$. -/
theorem edgeBoundaryCard_le_card_mul_card_compl (S : Finset V) :
    edgeBoundaryCard G S ≤ S.card * (Fintype.card V - S.card) := by
  calc edgeBoundaryCard G S
      ≤ #(S ×ˢ Sᶜ) := Finset.card_filter_le _ _
    _ = S.card * Sᶜ.card := Finset.card_product S Sᶜ
    _ = S.card * (Fintype.card V - S.card) := by rw [Finset.card_compl]

end GroundedDegreeAndBoundary

/-! ### 2. Dirichlet (Vertex-Grounded) Laplacian and Matrix-Tree Bridge -/

section DirichletLaplacian

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **vertex-grounded (Dirichlet) Laplacian** $L_g(G, S)$ obtained by deleting the rows and
columns in $S$ from the combinatorial Laplacian $L(G)$ over $R$. -/
def dirichletLapMatrix (R : Type*) [AddGroupWithOne R] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Matrix {v : V // v ∉ S} {v : V // v ∉ S} R :=
  (G.lapMatrix R).submatrix Subtype.val Subtype.val

/-- Definitional expansion of `PaperLib.SimpleGraph.dirichletLapMatrix`. -/
theorem dirichletLapMatrix_def (R : Type*) [AddGroupWithOne R] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    dirichletLapMatrix R G S = (G.lapMatrix R).submatrix Subtype.val Subtype.val := by
  unfold dirichletLapMatrix; rfl

/-- Entrywise evaluation of `PaperLib.SimpleGraph.dirichletLapMatrix`. -/
@[simp]
theorem dirichletLapMatrix_apply (R : Type*) [AddGroupWithOne R] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (u w : {v : V // v ∉ S}) :
    dirichletLapMatrix R G S u w = G.lapMatrix R u.1 w.1 := by
  unfold dirichletLapMatrix; rfl

/-- Diagonal entry of `dirichletLapMatrix`: $(L_g(G, S))_{u, u} = d_G(u)$. -/
theorem dirichletLapMatrix_apply_same (R : Type*) [AddGroupWithOne R] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (u : {v : V // v ∉ S}) :
    dirichletLapMatrix R G S u u = (G.degree u.1 : R) := by
  simp [lapMatrix, degMatrix]

/-- Off-diagonal entry of `dirichletLapMatrix`: $-1$ if adjacent in $G$, $0$ otherwise. -/
theorem dirichletLapMatrix_apply_of_ne (R : Type*) [AddGroupWithOne R] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) {u w : {v : V // v ∉ S}} (h : u ≠ w) :
    dirichletLapMatrix R G S u w = if G.Adj u.1 w.1 then -1 else 0 := by
  have hval : u.1 ≠ w.1 := fun hv ↦ h (Subtype.ext hv)
  rw [dirichletLapMatrix_apply, lapMatrix, Matrix.sub_apply, degMatrix,
    Matrix.diagonal_apply_ne _ hval, zero_sub, adjMatrix_apply]
  split_ifs <;> simp

/-- `dirichletLapMatrix` is symmetric over any `AddGroupWithOne`. -/
theorem isSymm_dirichletLapMatrix (R : Type*) [AddGroupWithOne R] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    (dirichletLapMatrix R G S).IsSymm :=
  (G.isSymm_lapMatrix R).submatrix Subtype.val

/-- `dirichletLapMatrix` is Hermitian over any `NonAssocRing` with `StarRing`. -/
theorem isHermitian_dirichletLapMatrix (R : Type*) [NonAssocRing R] [StarRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (dirichletLapMatrix R G S).IsHermitian :=
  (G.isHermitian_lapMatrix R).submatrix Subtype.val

/-- Perturbation decomposition $L_g(G, S) = L(G[V \setminus S]) + \mathrm{diag}(\alpha)$, where
$\alpha_u = |N_G(u) \cap S|$ is the grounded degree. -/
theorem dirichletLapMatrix_eq_lapMatrix_induce_add_diagonal (R : Type*) [AddCommGroupWithOne R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    dirichletLapMatrix R G S =
      (G.induce {u : V | u ∉ S}).lapMatrix R +
        Matrix.diagonal (fun u : {v : V // v ∉ S} ↦ (groundedDegree G S u.1 : R)) := by
  ext u w
  by_cases h : u = w
  · subst h
    rw [dirichletLapMatrix_apply_same, Matrix.add_apply, Matrix.diagonal_apply_eq,
      lapMatrix, Matrix.sub_apply, degMatrix, Matrix.diagonal_apply_eq, adjMatrix_apply]
    simp only [_root_.SimpleGraph.irrefl, ↓reduceIte, sub_zero, ← Nat.cast_add,
      degree_induce_compl_add_groundedDegree G S u]
  · rw [dirichletLapMatrix_apply_of_ne R G S h, Matrix.add_apply, Matrix.diagonal_apply_ne _ h,
      add_zero, lapMatrix, Matrix.sub_apply, degMatrix, Matrix.diagonal_apply_ne _ h, zero_sub,
      adjMatrix_apply]
    change (if G.Adj u.1 w.1 then (-1 : R) else 0) = -(if G.Adj u.1 w.1 then 1 else 0)
    split_ifs <;> simp

/-- Exact bridge from the principal-submatrix Dirichlet Laplacian
`PaperLib.SimpleGraph.dirichletLapMatrix` to `SimpleGraph.groundedLapMatrix`
(`PaperLib.Combinatorics.MatrixTree.Laplacian`) with unit edge weights on $G[V \setminus S]$ and
grounding vector $\alpha_u = |N_G(u) \cap S|$. -/
theorem dirichletLapMatrix_eq_groundedLapMatrix (R : Type*) [CommRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    dirichletLapMatrix R G S =
      groundedLapMatrix (G.induce {u : V | u ∉ S}) (fun _ _ ↦ (1 : R))
        (fun u : {v : V // v ∉ S} ↦ (groundedDegree G S u.1 : R)) := by
  rw [dirichletLapMatrix_eq_lapMatrix_induce_add_diagonal, groundedLapMatrix_def]
  congr 1
  ext u w
  by_cases h : u = w
  · subst h
    have h1 : (G.induce {u : V | u ∉ S}).lapMatrix R u u =
        ((G.induce {u : V | u ∉ S}).degree u : R) := by
      simp [lapMatrix, degMatrix]
    have h2 : weightedLapMatrix (G.induce {u : V | u ∉ S}) (fun _ _ ↦ (1 : R)) u u =
        ∑ x : {v : V | v ∉ S}, if G.Adj x.1 u.1 then (1 : R) else 0 := by
      rw [weightedLapMatrix_apply_same]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      exact if_congr Iff.rfl rfl rfl
    refine h1.trans (Eq.trans ?_ h2.symm)
    rw [(G.induce {u : V | u ∉ S}).degree_eq_sum_if_adj (R := R)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change (if G.Adj u.1 x.1 then (1 : R) else 0) = if G.Adj x.1 u.1 then 1 else 0
    by_cases hux : G.Adj u.1 x.1
    · simp [hux, hux.symm]
    · have hxu : ¬G.Adj x.1 u.1 := fun h ↦ hux h.symm
      simp [hux, hxu]
  · rw [lapMatrix, Matrix.sub_apply, degMatrix, Matrix.diagonal_apply_ne _ h, zero_sub,
      adjMatrix_apply, weightedLapMatrix_apply_of_ne _ _ h]
    split_ifs <;> simp

/-- Each row of $L_g(G, S)$ sums to the grounded degree $\alpha_u$. -/
theorem sum_row_dirichletLapMatrix (R : Type*) [CommRing R] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (u : {v : V // v ∉ S}) :
    ∑ w : {v : V // v ∉ S}, dirichletLapMatrix R G S u w = (groundedDegree G S u.1 : R) := by
  have heq := congrArg (fun M ↦ ∑ w, M u w) (dirichletLapMatrix_eq_groundedLapMatrix R G S)
  exact heq.trans (sum_row_groundedLapMatrix_eq (G.induce {v : V | v ∉ S}) (fun _ _ ↦ rfl) _ u)

/-- Each column of $L_g(G, S)$ sums to the grounded degree $\alpha_w$. -/
theorem sum_col_dirichletLapMatrix (R : Type*) [CommRing R] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (w : {v : V // v ∉ S}) :
    ∑ u : {v : V // v ∉ S}, dirichletLapMatrix R G S u w = (groundedDegree G S w.1 : R) := by
  have heq := congrArg (fun M ↦ ∑ u, M u w) (dirichletLapMatrix_eq_groundedLapMatrix R G S)
  exact heq.trans (sum_col_groundedLapMatrix_eq (G.induce {v : V | v ∉ S}) (fun _ _ ↦ (1 : R))
    (fun u ↦ (groundedDegree G S u.1 : R)) w)

/-- All-ones quadratic form identity: $\mathbf{1}^\top L_g(G, S) \mathbf{1} = |\partial_G S|$. -/
theorem ones_dotProduct_dirichletLapMatrix_ones (R : Type*) [CommRing R] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    (1 : {v : V // v ∉ S} → R) ⬝ᵥ (dirichletLapMatrix R G S *ᵥ 1) =
      (edgeBoundaryCard G S : R) := by
  have hmul : ∀ u : {v : V // v ∉ S},
      (dirichletLapMatrix R G S *ᵥ 1) u = (groundedDegree G S u.1 : R) := fun u ↦ by
    simp only [mulVec, dotProduct, Pi.one_apply, mul_one, dirichletLapMatrix_apply]
    exact sum_row_dirichletLapMatrix R G S u
  simp only [dotProduct, Pi.one_apply, one_mul, hmul]
  rw [edgeBoundaryCard_eq_sum_groundedDegree G S, Nat.cast_sum]

end DirichletLaplacian

/-! ### 3. Quadratic Form, Positive Definiteness, M-Matrix Structure, and Nonnegative Inverse -/

section PositivityAndMMatrix

variable {V : Type*} [Fintype V] [DecidableEq V]

section FixedGraph

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Quadratic form decomposition for the real vertex-grounded Laplacian:
$z^\top L_g(G, S) z = z^\top L(G[V \setminus S]) z + \sum_{u \notin S} \alpha_u z_u^2$. -/
theorem dotProduct_dirichletLapMatrix_mulVec (S : Finset V) (z : {v : V // v ∉ S} → ℝ) :
    z ⬝ᵥ (dirichletLapMatrix ℝ G S *ᵥ z) =
      z ⬝ᵥ ((G.induce {u : V | u ∉ S}).lapMatrix ℝ *ᵥ z) +
        ∑ u : {v : V // v ∉ S}, (groundedDegree G S u.1 : ℝ) * (z u) ^ 2 := by
  rw [dirichletLapMatrix_eq_lapMatrix_induce_add_diagonal, add_mulVec, dotProduct_add]
  congr 1
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun u _ ↦ by ring

/-- Exact Rayleigh cut identity for any subset $X \subseteq V \setminus S$: evaluating
$z^\top L_g(G, S) z$ at the indicator $z = \mathbf{1}_X$ gives the full-graph boundary cardinality
$|\partial_G X|$ (counting edges from $X$ to both $(V \setminus S) \setminus X$ and $S$). -/
theorem indicator_dotProduct_dirichletLapMatrix_mulVec (S : Finset V)
    (X : Finset {v : V // v ∉ S}) :
    (fun u ↦ if u ∈ X then (1 : ℝ) else 0) ⬝ᵥ
        (dirichletLapMatrix ℝ G S *ᵥ fun u ↦ if u ∈ X then (1 : ℝ) else 0) =
      (edgeBoundaryCard G (X.map ⟨Subtype.val, Subtype.val_injective⟩) : ℝ) := by
  let X' : Finset V := X.map ⟨Subtype.val, Subtype.val_injective⟩
  let z : {v : V // v ∉ S} → ℝ := fun u ↦ if u ∈ X then 1 else 0
  let zExt : V → ℝ := fun v ↦ if v ∈ X' then 1 else 0
  have hzExt_sub : ∀ u : {v : V // v ∉ S}, zExt u.1 = z u := fun u ↦ by
    have hmem : u.1 ∈ X' ↔ u ∈ X := by
      simp only [X', Finset.mem_map]
      exact ⟨fun ⟨a, ha, heq⟩ ↦ Subtype.ext heq ▸ ha, fun hu ↦ ⟨u, hu, rfl⟩⟩
    simp [zExt, z, hmem]
  have hzExt_S : ∀ v : V, v ∈ S → zExt v = 0 := fun v hvS ↦ by
    simp only [zExt, X', Finset.mem_map, ite_eq_right_iff, one_ne_zero, imp_false]
    rintro ⟨⟨u, huS⟩, _, rfl⟩
    exact huS hvS
  have hsumV : ∀ f : V → ℝ, (∀ v ∈ S, f v = 0) →
      ∑ v : V, f v = ∑ u : {v : V // v ∉ S}, f u.1 := fun f hf ↦ by
    rw [← Finset.sum_compl_add_sum S, Finset.sum_eq_zero (fun v hv ↦ hf v hv), add_zero]
    exact Finset.sum_bij (fun v hv ↦ ⟨v, Finset.mem_compl.mp hv⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun b _ ↦ ⟨b.1, Finset.mem_compl.mpr b.2, rfl⟩)
      (fun _ _ ↦ rfl)
  have hquad_eq : z ⬝ᵥ (dirichletLapMatrix ℝ G S *ᵥ z) = zExt ⬝ᵥ (G.lapMatrix ℝ *ᵥ zExt) := by
    symm
    rw [dotProduct, dotProduct, hsumV _ (fun v hv ↦ by rw [hzExt_S v hv, zero_mul])]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hzExt_sub u]
    congr 1
    simp only [mulVec, dotProduct]
    rw [hsumV (fun w ↦ G.lapMatrix ℝ u.1 w * zExt w) (fun v hv ↦ by rw [hzExt_S v hv, mul_zero])]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [hzExt_sub w, dirichletLapMatrix_apply]
  rw [hquad_eq, ← toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ zExt]
  have hcut : ∑ i : V, ∑ j : V, (if G.Adj i j then (zExt i - zExt j) ^ 2 else 0) =
      2 * (edgeBoundaryCard G X' : ℝ) := by
    rw [← Fintype.sum_prod_type']
    have hsplit : ∀ p : V × V,
        (if G.Adj p.1 p.2 then (zExt p.1 - zExt p.2) ^ 2 else 0) =
          (if p ∈ (X' ×ˢ X'ᶜ).filter (fun q ↦ G.Adj q.1 q.2) then (1 : ℝ) else 0) +
          (if p ∈ (X'ᶜ ×ˢ X').filter (fun q ↦ G.Adj q.1 q.2) then (1 : ℝ) else 0) := by
      rintro ⟨u, w⟩
      by_cases hadj : G.Adj u w <;> by_cases hu : u ∈ X' <;> by_cases hw : w ∈ X' <;>
        simp [zExt, hadj, hu, hw]
    have hcard_swap : #((X'ᶜ ×ˢ X').filter fun q : V × V ↦ G.Adj q.1 q.2) =
        edgeBoundaryCard G X' := by
      have heq_set : (X'ᶜ ×ˢ X') = (X'ᶜ ×ˢ X'ᶜᶜ) := by rw [compl_compl]
      rw [heq_set, ← edgeBoundaryCard_def, edgeBoundaryCard_compl]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    rw [← edgeBoundaryCard_def, hcard_swap]
    ring
  linarith

/-- The real vertex-grounded Laplacian $L_g(G, S)$ is positive semidefinite for any $S$. -/
theorem posSemidef_dirichletLapMatrix (S : Finset V) :
    (dirichletLapMatrix ℝ G S).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_dirichletLapMatrix ℝ G S) fun z ↦ ?_
  rw [star_trivial, dotProduct_dirichletLapMatrix_mulVec G S z]
  refine add_nonneg ?_ (Finset.sum_nonneg fun u _ ↦ by positivity)
  exact (posSemidef_lapMatrix ℝ (G.induce {u : V | u ∉ S})).dotProduct_mulVec_nonneg z

/-- Exact nullspace characterization: $L_g(G, S) z = 0$ if and only if $z$ is constant along every
edge of $G[V \setminus S]$ and vanishes at every vertex with a neighbor in $S$. -/
theorem dirichletLapMatrix_mulVec_eq_zero_iff (S : Finset V) (z : {v : V // v ∉ S} → ℝ) :
    dirichletLapMatrix ℝ G S *ᵥ z = 0 ↔
      (∀ u w : {v : V // v ∉ S}, G.Adj u.1 w.1 → z u = z w) ∧
        (∀ u : {v : V // v ∉ S}, 0 < groundedDegree G S u.1 → z u = 0) := by
  rw [← (posSemidef_dirichletLapMatrix G S).toLinearMap₂'_zero_iff, toLinearMap₂'_apply',
    star_trivial, dotProduct_dirichletLapMatrix_mulVec G S z]
  have hL_nonneg : 0 ≤ z ⬝ᵥ ((G.induce {u : V | u ∉ S}).lapMatrix ℝ *ᵥ z) :=
    (posSemidef_lapMatrix ℝ (G.induce {u : V | u ∉ S})).dotProduct_mulVec_nonneg z
  have hD_nonneg : 0 ≤ ∑ u : {v : V // v ∉ S}, (groundedDegree G S u.1 : ℝ) * (z u) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [add_eq_zero_iff_of_nonneg hL_nonneg hD_nonneg, ← toLinearMap₂'_apply',
    lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_adj,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by positivity)]
  refine and_congr Iff.rfl ⟨fun h u hpos ↦ ?_, fun h u _ ↦ ?_⟩
  · rcases mul_eq_zero.mp (h u (Finset.mem_univ u)) with hdeg | hsq
    · exact absurd (Nat.cast_eq_zero.mp hdeg) (Nat.ne_of_gt hpos)
    · exact sq_eq_zero_iff.mp hsq
  · by_cases hpos : 0 < groundedDegree G S u.1
    · simp [h u hpos]
    · simp [Nat.eq_zero_of_not_pos hpos]

/-- Exact characterization of positive definiteness of $L_g(G, S)$: every connected component of
the ungrounded subgraph $G[V \setminus S]$ contains at least one vertex adjacent to $S$. -/
theorem posDef_dirichletLapMatrix_iff (S : Finset V) :
    (dirichletLapMatrix ℝ G S).PosDef ↔
      ∀ u : {v : V // v ∉ S}, ∃ w : {v : V // v ∉ S},
        (G.induce {v : V | v ∉ S}).Reachable u w ∧ 0 < groundedDegree G S w.1 := by
  have hpsd := posSemidef_dirichletLapMatrix G S
  have hker_iff : (dirichletLapMatrix ℝ G S).PosDef ↔
      ∀ z : {v : V // v ∉ S} → ℝ, dirichletLapMatrix ℝ G S *ᵥ z = 0 → z = 0 := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨fun ⟨_, hpos⟩ z hz ↦ ?_,
      fun hker ↦ ⟨isHermitian_dirichletLapMatrix ℝ G S, fun z hz ↦ ?_⟩⟩
    · by_contra hzne
      have hgt := hpos hzne
      rw [hz, dotProduct_zero] at hgt
      exact lt_irrefl 0 hgt
    · have hge : 0 ≤ star z ⬝ᵥ (dirichletLapMatrix ℝ G S *ᵥ z) := hpsd.dotProduct_mulVec_nonneg z
      refine lt_of_le_of_ne hge fun h0 ↦ hz (hker z ?_)
      rw [← hpsd.toLinearMap₂'_zero_iff, toLinearMap₂'_apply']
      exact h0.symm
  rw [hker_iff]
  simp_rw [dirichletLapMatrix_mulVec_eq_zero_iff G S]
  constructor
  · intro hker u
    by_contra hnone
    push Not at hnone
    let z : {v : V // v ∉ S} → ℝ := fun x ↦
      if (G.induce {v : V | v ∉ S}).Reachable u x then 1 else 0
    have hz_adj : ∀ x y : {v : V // v ∉ S}, G.Adj x.1 y.1 → z x = z y := by
      intro x y hadj
      have hr : (G.induce {v : V | v ∉ S}).Reachable u x ↔
          (G.induce {v : V | v ∉ S}).Reachable u y :=
        ⟨fun hux ↦ hux.trans (Adj.reachable hadj),
          fun huy ↦ huy.trans (Adj.reachable hadj.symm)⟩
      simp [z, hr]
    have hz_grd : ∀ x : {v : V // v ∉ S}, 0 < groundedDegree G S x.1 → z x = 0 := by
      intro x hpos
      have hnr : ¬(G.induce {v : V | v ∉ S}).Reachable u x := fun hr ↦
        Nat.lt_irrefl 0 (lt_of_lt_of_le hpos (hnone x hr))
      simp [z, hnr]
    have hz0 := congrFun (hker z ⟨hz_adj, hz_grd⟩) u
    simp [z] at hz0
  · intro hreach z ⟨hz_adj, hz_grd⟩
    have hz_reach : ∀ x y : {v : V // v ∉ S},
        (G.induce {v : V | v ∉ S}).Reachable x y → z x = z y := by
      intro x y ⟨p⟩
      induction p with
      | nil => rfl
      | cons hadj _ ih => exact (hz_adj _ _ hadj).trans ih
    ext u
    obtain ⟨w, huw, hwpos⟩ := hreach u
    exact (hz_reach u w huw).trans (hz_grd w hwpos)

end FixedGraph

/-- If $G$ is connected and $S$ is nonempty, then the vertex-grounded Laplacian $L_g(G, S)$ is
strictly positive definite. -/
theorem Connected.posDef_dirichletLapMatrix {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {S : Finset V} (hS : S.Nonempty) :
    (dirichletLapMatrix ℝ G S).PosDef := by
  rw [posDef_dirichletLapMatrix_iff G S]
  intro u
  obtain ⟨s, hs⟩ := hS
  obtain ⟨p⟩ := hG u.1 s
  have hwalk : ∀ {a c : V} (q : G.Walk a c) (ha : a ∉ S), c ∈ S →
      ∃ w : {v : V // v ∉ S},
        (G.induce {v : V | v ∉ S}).Reachable ⟨a, ha⟩ w ∧ 0 < groundedDegree G S w.1 := by
    intro a c q
    induction q with
    | nil => intro ha hc; exact absurd hc ha
    | @cons a b c hab _ ih =>
      intro ha hc
      by_cases hb : b ∈ S
      · refine ⟨⟨a, ha⟩, Reachable.rfl, ?_⟩
        rw [groundedDegree_def]
        exact Finset.card_pos.mpr
          ⟨b, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a b).mpr hab, hb⟩⟩
      · obtain ⟨w, hbw, hwpos⟩ := ih hb hc
        have hab_ind : (G.induce {v : V | v ∉ S}).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
        exact ⟨w, hab_ind.reachable.trans hbw, hwpos⟩
  exact hwalk p u.2 hs

section FixedGraphMMatrix

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The vertex-grounded Laplacian $L_g(G, S)$ has nonpositive off-diagonal entries (is a
Z-matrix). -/
theorem isZMatrix_dirichletLapMatrix (S : Finset V) :
    (dirichletLapMatrix ℝ G S).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]
  intro u w huw
  rw [dirichletLapMatrix_apply_of_ne ℝ G S huw]
  split_ifs <;> norm_num

/-- Every positive definite vertex-grounded Laplacian $L_g(G, S)$ is a nonsingular M-matrix. -/
theorem isNonsingularMMatrix_dirichletLapMatrix {S : Finset V}
    (hpos : (dirichletLapMatrix ℝ G S).PosDef) :
    (dirichletLapMatrix ℝ G S).IsNonsingularMMatrix :=
  Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨isZMatrix_dirichletLapMatrix G S, Matrix.isPMatrix_of_posDef hpos⟩

/-- Positive determinant of any positive definite vertex-grounded Laplacian. -/
theorem det_dirichletLapMatrix_pos {S : Finset V}
    (hpos : (dirichletLapMatrix ℝ G S).PosDef) :
    0 < (dirichletLapMatrix ℝ G S).det :=
  hpos.det_pos

/-- Entrywise nonnegativity of the inverse $(L_g(G, S))^{-1}$ when $L_g(G, S)$ is positive
definite: if $L_g y = b \ge 0$, testing against $y_- = \max(-y, 0)$ yields $y_- = 0$. -/
theorem inv_dirichletLapMatrix_nonneg {S : Finset V}
    (hpos : (dirichletLapMatrix ℝ G S).PosDef) (u w : {v : V // v ∉ S}) :
    0 ≤ (dirichletLapMatrix ℝ G S)⁻¹ u w := by
  let L := dirichletLapMatrix ℝ G S
  have hunit : IsUnit L.det := isUnit_iff_ne_zero.mpr (ne_of_gt hpos.det_pos)
  let b : {v : V // v ∉ S} → ℝ := Pi.single w 1
  let y : {v : V // v ∉ S} → ℝ := L⁻¹ *ᵥ b
  have hy_col : y u = L⁻¹ u w := by simp [y, b]
  rw [← hy_col]
  have hLy : L *ᵥ y = b := by
    simp [y, mulVec_mulVec, Matrix.mul_nonsing_inv L hunit]
  let ym : {v : V // v ∉ S} → ℝ := fun i ↦ max (-y i) 0
  have hym_nonneg : ∀ i, 0 ≤ ym i := fun i ↦ le_max_right _ _
  let yp : {v : V // v ∉ S} → ℝ := fun i ↦ max (y i) 0
  have hyp_nonneg : ∀ i, 0 ≤ yp i := fun i ↦ le_max_right _ _
  have hy_decomp : y = yp - ym := by
    ext i
    simp only [Pi.sub_apply, yp, ym]
    rcases le_total 0 (y i) with hi | hi
    · rw [max_eq_left hi, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right hi, max_eq_left (by linarith), zero_sub, neg_neg]
  have horth : ∀ i, ym i * yp i = 0 := fun i ↦ by
    rcases le_total 0 (y i) with hi | hi
    · simp [ym, max_eq_right (by linarith : -y i ≤ 0)]
    · simp [yp, max_eq_right hi]
  have hcross_nonpos : ym ⬝ᵥ (L *ᵥ yp) ≤ 0 := by
    rw [dotProduct]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    simp only [mulVec, dotProduct]
    rw [Finset.mul_sum]
    refine Finset.sum_nonpos fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      have h0 : ym i * (L i i * yp i) = L i i * (ym i * yp i) := by ring
      rw [h0, horth i, mul_zero]
    · have hZ : L i j ≤ 0 :=
        Matrix.isZMatrix_iff.mp (isZMatrix_dirichletLapMatrix G S) hij
      exact mul_nonpos_of_nonneg_of_nonpos (hym_nonneg i)
        (mul_nonpos_of_nonpos_of_nonneg hZ (hyp_nonneg j))
  have hquad_le : ym ⬝ᵥ (L *ᵥ ym) ≤ 0 := by
    have hb_nonneg : 0 ≤ ym ⬝ᵥ b := by
      refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hym_nonneg i) ?_
      by_cases hiw : i = w <;> simp [b, hiw]
    have hid : ym ⬝ᵥ b = ym ⬝ᵥ (L *ᵥ yp) - ym ⬝ᵥ (L *ᵥ ym) := by
      rw [← hLy, hy_decomp, mulVec_sub, dotProduct_sub]
    linarith
  have hym_zero : ym = 0 := by
    by_contra hne
    have hgt : 0 < star ym ⬝ᵥ (L *ᵥ ym) := (posDef_iff_dotProduct_mulVec.mp hpos).2 hne
    rw [star_trivial] at hgt
    linarith
  have hle : -y u ≤ 0 := by
    have h0 : ym u = 0 := congrFun hym_zero u
    have hm : -y u ≤ ym u := le_max_left _ _
    linarith
  linarith

end FixedGraphMMatrix

end PositivityAndMMatrix

/-! ### 4. Stubborn-Agent Coupling and Discrete DeGroot Grounded Dynamics -/

section StubbornConsensus

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Off-diagonal Laplacian coupling block $L_{12}(G, S)$ from grounded vertices $S$ into ungrounded
vertices $V \setminus S$ in stubborn-agent consensus $\dot{Y}_F = -L_g Y_F - L_{12} Y_S$. -/
def stubbornCouplingMatrix (R : Type*) [AddGroupWithOne R] (S : Finset V) :
    Matrix {v : V // v ∉ S} {s : V // s ∈ S} R :=
  (G.lapMatrix R).submatrix Subtype.val Subtype.val

/-- Definitional expansion of `PaperLib.SimpleGraph.stubbornCouplingMatrix`. -/
theorem stubbornCouplingMatrix_def (R : Type*) [AddGroupWithOne R] (S : Finset V) :
    stubbornCouplingMatrix G R S = (G.lapMatrix R).submatrix Subtype.val Subtype.val := by
  unfold stubbornCouplingMatrix; rfl

/-- Entrywise formula for `stubbornCouplingMatrix`: $-1$ if adjacent in $G$, $0$ otherwise. -/
@[simp]
theorem stubbornCouplingMatrix_apply (R : Type*) [AddGroupWithOne R] (S : Finset V)
    (u : {v : V // v ∉ S}) (s : {x : V // x ∈ S}) :
    stubbornCouplingMatrix G R S u s = if G.Adj u.1 s.1 then -1 else 0 := by
  have hne : u.1 ≠ s.1 := fun h ↦ u.2 (h ▸ s.2)
  rw [stubbornCouplingMatrix_def, submatrix_apply, lapMatrix, Matrix.sub_apply, degMatrix,
    Matrix.diagonal_apply_ne _ hne, zero_sub, adjMatrix_apply]
  split_ifs <;> simp

/-- Zero row-sum conservation across the partition $(V \setminus S) \sqcup S$:
$L_g(G, S) \mathbf{1} + L_{12}(G, S) \mathbf{1} = 0$. -/
theorem dirichletLapMatrix_mulVec_ones_add_stubbornCouplingMatrix (R : Type*) [CommRing R]
    (S : Finset V) :
    dirichletLapMatrix R G S *ᵥ 1 + stubbornCouplingMatrix G R S *ᵥ 1 = 0 := by
  ext u
  have h1 : (dirichletLapMatrix R G S *ᵥ 1) u = (groundedDegree G S u.1 : R) := by
    simp only [mulVec, dotProduct, Pi.one_apply, mul_one]
    exact sum_row_dirichletLapMatrix R G S u
  have h2 : (stubbornCouplingMatrix G R S *ᵥ 1) u =
      ∑ s : {x : V // x ∈ S}, if G.Adj u.1 s.1 then (-1 : R) else 0 := by
    simp only [mulVec, dotProduct, Pi.one_apply, mul_one, stubbornCouplingMatrix_apply]
  rw [Pi.add_apply, Pi.zero_apply, h1, h2]
  have hsumS : (∑ s : {x : V // x ∈ S}, if G.Adj u.1 s.1 then (-1 : R) else 0) =
      -(groundedDegree G S u.1 : R) := by
    have hbij : (∑ s : {x : V // x ∈ S}, if G.Adj u.1 s.1 then (-1 : R) else 0) =
        ∑ s ∈ S, if G.Adj u.1 s then (-1 : R) else 0 :=
      Finset.sum_bij (fun s _ ↦ s.1) (fun s _ ↦ s.2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun s hs ↦ ⟨⟨s, hs⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, groundedDegree_def]
    have hfilt : #(G.neighborFinset u.1 ∩ S) = #(S.filter fun s ↦ G.Adj u.1 s) := by
      congr 1
      ext s
      simp [Finset.mem_inter, mem_neighborFinset, and_comm]
    rw [hfilt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hsumS, add_neg_cancel]

/-- Unique equilibrium of stubborn-agent consensus under a common opinion $c \in \mathbb{R}$:
when $L_g(G, S)$ is positive definite,
$-(L_g(G, S))^{-1} L_{12}(G, S) (c \mathbf{1}) = c \mathbf{1}$. -/
theorem neg_inv_dirichletLapMatrix_mul_stubbornCouplingMatrix_const {S : Finset V}
    (hpos : (dirichletLapMatrix ℝ G S).PosDef) (c : ℝ) :
    -((dirichletLapMatrix ℝ G S)⁻¹ *ᵥ
        (stubbornCouplingMatrix G ℝ S *ᵥ fun _ ↦ c)) = fun _ ↦ c := by
  have hunit : IsUnit (dirichletLapMatrix ℝ G S).det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt hpos.det_pos)
  have hconst : (fun _ : {s : V // s ∈ S} ↦ c) = c • 1 := by ext; simp
  have hconstF : (fun _ : {v : V // v ∉ S} ↦ c) = c • 1 := by ext; simp
  have hrel := congrArg (c • ·) (dirichletLapMatrix_mulVec_ones_add_stubbornCouplingMatrix G ℝ S)
  simp only [smul_add, smul_zero, ← mulVec_smul] at hrel
  have heq : -(stubbornCouplingMatrix G ℝ S *ᵥ (c • 1)) =
      dirichletLapMatrix ℝ G S *ᵥ (c • 1) := by
    ext u
    have hu := congrFun hrel u
    simp only [Pi.add_apply, Pi.zero_apply] at hu
    simp only [Pi.neg_apply]
    linarith
  rw [hconst, hconstF, ← mulVec_neg, heq, mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hunit, one_mulVec]

/-- Discrete-time DeGroot stubborn-agent update matrix $A_g(G, S, k) = I - k^{-1} L_g(G, S)$. -/
noncomputable def stubbornConsensusMatrix (S : Finset V) (k : ℝ) :
    Matrix {v : V // v ∉ S} {v : V // v ∉ S} ℝ :=
  1 - k⁻¹ • dirichletLapMatrix ℝ G S

/-- Definitional expansion of `PaperLib.SimpleGraph.stubbornConsensusMatrix`. -/
theorem stubbornConsensusMatrix_def (S : Finset V) (k : ℝ) :
    stubbornConsensusMatrix G S k = 1 - k⁻¹ • dirichletLapMatrix ℝ G S := by
  unfold stubbornConsensusMatrix; rfl

/-- `stubbornConsensusMatrix` is symmetric for every step parameter $k \in \mathbb{R}$. -/
theorem isSymm_stubbornConsensusMatrix (S : Finset V) (k : ℝ) :
    (stubbornConsensusMatrix G S k).IsSymm := by
  rw [stubbornConsensusMatrix_def]
  exact isSymm_one.sub ((isSymm_dirichletLapMatrix ℝ G S).smul k⁻¹)

/-- When $0 < k$ and $\Delta(G) \le k$, the DeGroot update matrix $A_g(G, S, k)$ is entrywise
nonnegative. -/
theorem stubbornConsensusMatrix_nonneg_of_maxDegree_le (S : Finset V) {k : ℝ}
    (hkpos : 0 < k) (hk : (G.maxDegree : ℝ) ≤ k) (u w : {v : V // v ∉ S}) :
    0 ≤ stubbornConsensusMatrix G S k u w := by
  rw [stubbornConsensusMatrix_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : u = w
  · subst h
    rw [Matrix.one_apply_eq, dirichletLapMatrix_apply_same ℝ G S u]
    have hdeg : (G.degree u.1 : ℝ) ≤ k :=
      (Nat.cast_le.mpr (G.degree_le_maxDegree u.1)).trans hk
    have hdiv : k⁻¹ * (G.degree u.1 : ℝ) ≤ 1 := by
      rw [inv_mul_le_iff₀ hkpos, mul_one]
      exact hdeg
    linarith
  · rw [Matrix.one_apply_ne h, dirichletLapMatrix_apply_of_ne ℝ G S h, zero_sub, neg_nonneg]
    refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hkpos.le) ?_
    split_ifs <;> norm_num

/-- When $\Delta(G) < k$, every diagonal entry of $A_g(G, S, k)$ is strictly positive. -/
theorem stubbornConsensusMatrix_diag_pos_of_maxDegree_lt (S : Finset V) {k : ℝ}
    (hk : (G.maxDegree : ℝ) < k) (u : {v : V // v ∉ S}) :
    0 < stubbornConsensusMatrix G S k u u := by
  have hkpos : 0 < k := lt_of_le_of_lt (Nat.cast_nonneg _) hk
  rw [stubbornConsensusMatrix_def, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
    smul_eq_mul, dirichletLapMatrix_apply_same ℝ G S u]
  have hdeg : (G.degree u.1 : ℝ) < k :=
    lt_of_le_of_lt (Nat.cast_le.mpr (G.degree_le_maxDegree u.1)) hk
  have hdiv : k⁻¹ * (G.degree u.1 : ℝ) < 1 := by
    rw [inv_mul_lt_iff₀ hkpos, mul_one]
    exact hdeg
  linarith

/-- Each row of $A_g(G, S, k)$ sums to $1 - k^{-1} \alpha_u$ (strictly substochastic at vertices
adjacent to $S$). -/
theorem sum_row_stubbornConsensusMatrix (S : Finset V) (k : ℝ) (u : {v : V // v ∉ S}) :
    ∑ w : {v : V // v ∉ S}, stubbornConsensusMatrix G S k u w =
      1 - k⁻¹ * (groundedDegree G S u.1 : ℝ) := by
  have hentry : ∀ w : {v : V // v ∉ S}, stubbornConsensusMatrix G S k u w =
      (1 : Matrix {v : V // v ∉ S} {v : V // v ∉ S} ℝ) u w -
        k⁻¹ * dirichletLapMatrix ℝ G S u w := fun w ↦ by
    rw [stubbornConsensusMatrix_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [hentry, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_row_dirichletLapMatrix ℝ G S u]
  have hone : ∑ w : {v : V // v ∉ S},
      (1 : Matrix {v : V // v ∉ S} {v : V // v ∉ S} ℝ) u w = 1 := by
    rw [Finset.sum_eq_single u (fun w _ hwu ↦ Matrix.one_apply_ne hwu.symm)
      (fun h ↦ absurd (Finset.mem_univ u) h), Matrix.one_apply_eq]
  rw [hone]

/-- Exact spectral shift between the discrete DeGroot update matrix $A_g = I - k^{-1} L_g$ and the
grounded Laplacian $L_g$: on a nonempty ungrounded set with $k > 0$,
$\lambda_{\max}(A_g) = 1 - k^{-1} \lambda_{\min}(L_g)$. -/
theorem maxEigenvalue_stubbornConsensusMatrix (S : Finset V)
    [Nonempty {v : V // v ∉ S}] {k : ℝ} (hk : 0 < k) :
    (isSymm_stubbornConsensusMatrix G S k).maxEigenvalue =
      1 - k⁻¹ * (isSymm_dirichletLapMatrix ℝ G S).minEigenvalue := by
  let hA := isSymm_stubbornConsensusMatrix G S k
  let hL := isSymm_dirichletLapMatrix ℝ G S
  have hquad : ∀ z : {v : V // v ∉ S} → ℝ,
      z ⬝ᵥ (stubbornConsensusMatrix G S k *ᵥ z) =
        z ⬝ᵥ z - k⁻¹ * (z ⬝ᵥ (dirichletLapMatrix ℝ G S *ᵥ z)) := fun z ↦ by
    rw [stubbornConsensusMatrix_def, sub_mulVec, one_mulVec, smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
  apply le_antisymm
  · refine hA.maxEigenvalue_le_of_forall_le_dotProduct fun z ↦ ?_
    rw [hquad z]
    have hle := mul_le_mul_of_nonneg_left (hL.minEigenvalue_mul_dotProduct_le z)
      (inv_nonneg.mpr hk.le)
    linarith
  · obtain ⟨u, hu_dot, hu_eig⟩ := hL.exists_unit_eigenvector_minEigenvalue
    have huL : u ⬝ᵥ (dirichletLapMatrix ℝ G S *ᵥ u) = hL.minEigenvalue := by
      rw [hu_eig, dotProduct_smul, smul_eq_mul, hu_dot, mul_one]
    have hle := hA.dotProduct_mulVec_le_maxEigenvalue_mul u
    rw [hquad u, hu_dot, huL, mul_one] at hle
    linarith

end StubbornConsensus

/-! ### 5. Concrete Non-Vacuity Witness -/

section Witness

/-- Concrete `[Nontrivial]` witness on the 3-vertex path graph $P_3$ (`0 — 1 — 2`) with grounded
endpoint $S = \{0\}$: $L_g(P_3, \{0\}) = \begin{pmatrix} 2 & -1 \\ -1 & 1 \end{pmatrix}$ is
positive definite with determinant $1$ and entrywise nonnegative inverse. -/
private theorem witness_dirichletLapMatrix_fin_three_path :
    let P3 : SimpleGraph (Fin 3) :=
      _root_.SimpleGraph.fromRel fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)
    let S : Finset (Fin 3) := {0}
    have _inst : Nontrivial {v : Fin 3 // v ∉ S} :=
      ⟨⟨1, by decide⟩, ⟨2, by decide⟩, fun h ↦ by cases h⟩
    (dirichletLapMatrix ℝ P3 S).PosDef ∧
      edgeBoundaryCard P3 S = 1 ∧
      (dirichletLapMatrix ℝ P3 S).det = 1 ∧
      ∀ i j : {v : Fin 3 // v ∉ S}, 0 ≤ (dirichletLapMatrix ℝ P3 S)⁻¹ i j := by
  intro P3 S _inst
  have hconn : P3.Connected := by
    refine _root_.SimpleGraph.Connected.mk fun i j ↦ ?_
    have h01 : P3.Adj 0 1 := by simp [P3]
    have h12 : P3.Adj 1 2 := by simp [P3]
    fin_cases i <;> fin_cases j
    · exact Reachable.rfl
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.symm.reachable
    · exact Reachable.rfl
    · exact h12.reachable
    · exact h12.symm.reachable.trans h01.symm.reachable
    · exact h12.symm.reachable
    · exact Reachable.rfl
  have hpos : (dirichletLapMatrix ℝ P3 S).PosDef :=
    Connected.posDef_dirichletLapMatrix hconn (Finset.singleton_nonempty 0)
  have hbnd : edgeBoundaryCard P3 S = 1 := by decide
  have hdet : (dirichletLapMatrix ℝ P3 S).det = 1 := by
    let u₁ : {v : Fin 3 // v ∉ S} := ⟨1, by decide⟩
    let u₂ : {v : Fin 3 // v ∉ S} := ⟨2, by decide⟩
    let e : Fin 2 ≃ {v : Fin 3 // v ∉ S} :=
      { toFun := fun i ↦ if i.1 = 0 then u₁ else u₂
        invFun := fun v ↦ if v.1 = 1 then 0 else 1
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun ⟨v, hv⟩ ↦ by
          fin_cases v
          · exact absurd (Finset.mem_singleton_self 0) hv
          · rfl
          · rfl }
    rw [← Matrix.det_reindex_self e.symm (dirichletLapMatrix ℝ P3 S), Matrix.det_fin_two]
    have h11 : dirichletLapMatrix ℝ P3 S u₁ u₁ = 2 := by
      rw [dirichletLapMatrix_apply_same]; exact_mod_cast (by decide : P3.degree 1 = 2)
    have h22 : dirichletLapMatrix ℝ P3 S u₂ u₂ = 1 := by
      rw [dirichletLapMatrix_apply_same]; exact_mod_cast (by decide : P3.degree 2 = 1)
    have h12_adj : P3.Adj 1 2 := by simp [P3]
    have h12 : dirichletLapMatrix ℝ P3 S u₁ u₂ = -1 := by
      rw [dirichletLapMatrix_apply_of_ne ℝ P3 S (by decide)]
      simp [u₁, u₂, h12_adj]
    have h21 : dirichletLapMatrix ℝ P3 S u₂ u₁ = -1 := by
      rw [dirichletLapMatrix_apply_of_ne ℝ P3 S (by decide)]
      simp [u₁, u₂, h12_adj.symm]
    change dirichletLapMatrix ℝ P3 S u₁ u₁ * dirichletLapMatrix ℝ P3 S u₂ u₂ -
      dirichletLapMatrix ℝ P3 S u₁ u₂ * dirichletLapMatrix ℝ P3 S u₂ u₁ = 1
    rw [h11, h22, h12, h21]
    norm_num
  exact ⟨hpos, hbnd, hdet, inv_dirichletLapMatrix_nonneg P3 hpos⟩

end Witness

end PaperLib.SimpleGraph
