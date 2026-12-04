module

public import PaperLib.Combinatorics.BooleanFunction.Sensitivity
public import PaperLib.Combinatorics.SpectralGraph.SignedHypercubeMatrix
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum

/-!
# Signed Sub-Adjacency Matrices and Induced Subgraphs of Hypercubes

This module develops signed sub-adjacency matrices of finite simple graphs, the spectral
maximum-degree dominance $\lambda_1(A) \le \lambda_1(H) \le \Delta(H)$, Gotsman--Linial
parity-twisted vertex sets $S_f$, the $2^{n-1}$-vertex even-parity independent set, and Hao Huang's
$\sqrt{n}$ lower bound on the spectral radius and maximum degree of $(2^{n-1} + 1)$-vertex induced
subgraphs of the hypercube $Q^n$. All results are proved under standard Lean axioms inside
`namespace PaperLib`.

## Main definitions

- `PaperLib.SimpleGraph.IsSignedSubadjMatrix`: signed sub-adjacency matrix predicate.
- `PaperLib.SimpleGraph.parityTwistedSet`, `PaperLib.SimpleGraph.evenCubeVertices`,
  `PaperLib.BooleanFunction.parityIntSign`: parity-twisted vertex subsets, even-parity independent
  set, and integer parity sign.

## Main results

- `PaperLib.SimpleGraph.IsSignedSubadjMatrix.induce`,
  `PaperLib.SimpleGraph.isSignedSubadjMatrix_huangMatrix`: induced submatrices and Huang's signed
  matrix as a signed sub-adjacency matrix of `SimpleGraph.hypercubeGraph n`.
- `PaperLib.SimpleGraph.IsSignedSubadjMatrix.maxEigenvalue_le_maxDegree`,
  `PaperLib.SimpleGraph.IsSignedSubadjMatrix.maxEigenvalue_le_adjSpectralRadius`: spectral dominance
  $\lambda_1(A) \le \lambda_1(H) \le \Delta(H)$.
- `PaperLib.SimpleGraph.degree_induce_parityTwistedSet`,
  `PaperLib.SimpleGraph.degree_induce_compl_parityTwistedSet`,
  `PaperLib.SimpleGraph.card_evenCubeVertices`,
  `PaperLib.SimpleGraph.induce_evenCubeVertices_eq_bot`: induced degrees on parity-twisted sets and
  even-parity independence.
- `PaperLib.SimpleGraph.sqrt_le_maxEigenvalue_huangSubmatrix_of_card_gt`,
  `PaperLib.SimpleGraph.sqrt_le_adjSpectralRadius_induce_hypercubeGraph_of_card_gt`,
  `PaperLib.SimpleGraph.sqrt_le_maxDegree_induce_hypercubeGraph_of_card_gt`,
  `PaperLib.SimpleGraph.sqrt_le_maxDegree_induce_hypercubeGraph`: Huang's induced hypercube subgraph
  bounds $\sqrt{n} \le \lambda_1(A_H) \le \lambda_1(H) \le \Delta(H)$.

## References

- H. Huang, *Induced subgraphs of hypercubes and a proof of the Sensitivity Conjecture*,
  Ann. of Math. (2) 190 (2019), no. 3, 949–955, doi:10.4007/annals.2019.190.3.6.
- C. Gotsman and N. Linial, *The equivalence of two problems on the cube*,
  J. Combin. Theory Ser. A 61 (1992), no. 1, 142–146, doi:10.1016/0097-3165(92)90060-8.
- F. R. K. Chung, Z. Füredi, R. L. Graham, and P. D. Seymour, *On induced subgraphs of the cube*,
  J. Combin. Theory Ser. A 49 (1988), no. 1, 180–187, doi:10.1016/0097-3165(88)90034-9.
- Y. Bilu and N. Linial, *Lifts, discrepancy and nearly optimal spectral gap*, Combinatorica 26
  (2006), no. 5, 495–519, doi:10.1007/s00493-006-0029-7.
- W. H. Haemers, *Interlacing eigenvalues and graphs*, Linear Algebra Appl. 226–228 (1995),
  593–616, doi:10.1016/0024-3795(95)00199-2.
- A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, New York, 2012,
  doi:10.1007/978-1-4614-1939-6.
- R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014,
  doi:10.1017/CBO9781139814782.

## Tags

boolean functions, sensitivity conjecture, hypercube, signed adjacency matrix, spectral graph theory
-/

public section

open scoped Matrix

section SimpleGraphSection

open _root_.SimpleGraph _root_.Matrix

namespace PaperLib

namespace SimpleGraph

/-- A real matrix `A` indexed by `V` is a *signed sub-adjacency matrix* of an undirected simple
graph `H : SimpleGraph V` if `A` is symmetric, every entry of `A` lies in $\{-1, 0, 1\}$, and
`A u v = 0` whenever `u` and `v` are non-adjacent in `H`. -/
@[expose]
def IsSignedSubadjMatrix {V : Type*} (H : _root_.SimpleGraph V)
    (A : _root_.Matrix V V ℝ) : Prop :=
  A.IsSymm ∧ (∀ u v, A u v ∈ ({-1, 0, 1} : Set ℝ)) ∧ ∀ u v, ¬ H.Adj u v → A u v = 0

lemma isSignedSubadjMatrix_def {V : Type*} (H : _root_.SimpleGraph V)
    (A : _root_.Matrix V V ℝ) :
    IsSignedSubadjMatrix H A =
      (A.IsSymm ∧ (∀ u v, A u v ∈ ({-1, 0, 1} : Set ℝ)) ∧ ∀ u v, ¬ H.Adj u v → A u v = 0) :=
  rfl

@[grind =]
lemma isSignedSubadjMatrix_iff {V : Type*} {H : _root_.SimpleGraph V}
    {A : _root_.Matrix V V ℝ} :
    IsSignedSubadjMatrix H A ↔
      A.IsSymm ∧ (∀ u v, A u v ∈ ({-1, 0, 1} : Set ℝ)) ∧ ∀ u v, ¬ H.Adj u v → A u v = 0 :=
  Iff.rfl

namespace IsSignedSubadjMatrix

variable {V : Type*} {H : _root_.SimpleGraph V} {A : _root_.Matrix V V ℝ}

/-- Every signed sub-adjacency matrix is symmetric. -/
theorem isSymm (hA : IsSignedSubadjMatrix H A) : A.IsSymm :=
  hA.1

/-- Every real signed sub-adjacency matrix is Hermitian. -/
theorem isHermitian (hA : IsSignedSubadjMatrix H A) : A.IsHermitian :=
  _root_.Matrix.isHermitian_iff_isSymm.mpr hA.1

/-- Every entry of a signed sub-adjacency matrix lies in $\{-1, 0, 1\}$. -/
theorem apply_mem (hA : IsSignedSubadjMatrix H A) (u v : V) :
    A u v ∈ ({-1, 0, 1} : Set ℝ) :=
  hA.2.1 u v

/-- Entries at non-adjacent vertex pairs vanish. -/
theorem apply_eq_zero_of_not_adj (hA : IsSignedSubadjMatrix H A) {u v : V}
    (h : ¬ H.Adj u v) :
    A u v = 0 :=
  hA.2.2 u v h

/-- Diagonal entries of a signed sub-adjacency matrix vanish since simple graphs are loopless. -/
theorem diag_eq_zero (hA : IsSignedSubadjMatrix H A) (u : V) : A u u = 0 :=
  hA.apply_eq_zero_of_not_adj (H.loopless.irrefl u)

/-- Every entry of a signed sub-adjacency matrix has absolute value at most $1$. -/
theorem abs_apply_le_one (hA : IsSignedSubadjMatrix H A) (u v : V) : |A u v| ≤ 1 := by
  have hmem := hA.apply_mem u v
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h | h <;> simp [h]

/-- Entrywise absolute values are dominated by the real adjacency matrix `H.adjMatrix ℝ`. -/
theorem abs_apply_le_adjMatrix (hA : IsSignedSubadjMatrix H A) [DecidableRel H.Adj]
    (u v : V) :
    |A u v| ≤ H.adjMatrix ℝ u v := by
  rw [_root_.SimpleGraph.adjMatrix_apply]
  split_ifs with hadj
  · exact hA.abs_apply_le_one u v
  · rw [hA.apply_eq_zero_of_not_adj hadj, abs_zero]

/-- Restricting a signed sub-adjacency matrix of `H` to the principal submatrix on a vertex subset
`s : Set V` yields a signed sub-adjacency matrix of the induced subgraph `H.induce s`. -/
theorem induce (hA : IsSignedSubadjMatrix H A) (s : Set V) :
    IsSignedSubadjMatrix (H.induce s) (A.submatrix Subtype.val Subtype.val) :=
  ⟨hA.isSymm.submatrix Subtype.val, fun u v ↦ hA.apply_mem u.val v.val,
    fun _ _ hnot ↦ hA.apply_eq_zero_of_not_adj hnot⟩

end IsSignedSubadjMatrix

/-- `PaperLib.Matrix.huangMatrix n` is a signed sub-adjacency matrix of
`SimpleGraph.hypercubeGraph n`. -/
theorem isSignedSubadjMatrix_huangMatrix (n : ℕ) :
    IsSignedSubadjMatrix (hypercubeGraph n) (PaperLib.Matrix.huangMatrix n) :=
  ⟨PaperLib.Matrix.isSymm_huangMatrix n, PaperLib.Matrix.huangMatrix_apply_mem n,
    fun _ _ ↦ PaperLib.Matrix.huangMatrix_apply_eq_zero_of_not_adj⟩

/-- The real adjacency matrix of any simple graph `H` is a signed sub-adjacency matrix of `H`. -/
theorem isSignedSubadjMatrix_adjMatrix {V : Type*} (H : _root_.SimpleGraph V)
    [DecidableRel H.Adj] :
    IsSignedSubadjMatrix H (H.adjMatrix ℝ) := by
  refine ⟨H.isSymm_adjMatrix (α := ℝ), fun u v ↦ ?_, fun u v hnot ↦ ?_⟩
  · simp only [adjMatrix_apply]
    split_ifs <;> simp
  · simp [adjMatrix_apply, hnot]

/-- Nontrivial positive witness on `Fin 2`: the complete graph on `Fin 2` admits a nonzero signed
sub-adjacency matrix. -/
theorem exists_isSignedSubadjMatrix_fin_two :
    ∃ (H : _root_.SimpleGraph (Fin 2)) (A : _root_.Matrix (Fin 2) (Fin 2) ℝ),
      A ≠ 0 ∧ IsSignedSubadjMatrix H A := by
  refine ⟨⊤, PaperLib.Matrix.huangBlockMatrix 1, ?_, ?_⟩
  · intro h0
    have h01 := PaperLib.Matrix.huangBlockMatrix_one_apply 0 1
    rw [h0] at h01
    norm_num at h01
  · refine ⟨PaperLib.Matrix.isSymm_huangBlockMatrix 1, fun u v ↦ ?_, fun u v hnot ↦ ?_⟩
    · rw [PaperLib.Matrix.huangBlockMatrix_one_apply]
      split_ifs <;> simp
    · rw [PaperLib.Matrix.huangBlockMatrix_one_apply]
      have huv : u = v := by
        by_contra hne
        exact hnot (by simpa [top_adj] using hne)
      simp [huv]

/-- Nontrivial negative witness on `Fin 2`: the identity matrix is not a signed sub-adjacency
matrix of any simple graph on `Fin 2`. -/
theorem exists_not_isSignedSubadjMatrix_fin_two :
    ∃ A : _root_.Matrix (Fin 2) (Fin 2) ℝ,
      ∀ H : _root_.SimpleGraph (Fin 2), ¬ IsSignedSubadjMatrix H A :=
  ⟨1, fun _ hA ↦ zero_ne_one (hA.diag_eq_zero 0).symm⟩

section DegreeBound

variable {V : Type*} [Fintype V] {H : _root_.SimpleGraph V} [DecidableRel H.Adj]
  {A : _root_.Matrix V V ℝ}

/-- Eigenvector coordinate-maximum bound: if `A *ᵥ v = μ • v` for `v ≠ 0`, every entry of `A` has
absolute value at most $1$, and `A` vanishes on non-edges of `H`, then $|\mu| \le \Delta(H)$. -/
theorem abs_le_maxDegree_of_mulVec_eq_smul {μ : ℝ} {v : V → ℝ} (hv : v ≠ 0)
    (hAv : A *ᵥ v = μ • v) (hbound : ∀ u w, |A u w| ≤ 1)
    (hzero : ∀ u w, ¬ H.Adj u w → A u w = 0) :
    |μ| ≤ (H.maxDegree : ℝ) := by
  classical
  obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hv
  have huniv : (Finset.univ : Finset V).Nonempty := ⟨u₀, Finset.mem_univ u₀⟩
  obtain ⟨u, _, hu_max⟩ := Finset.exists_max_image Finset.univ (fun w : V ↦ |v w|) huniv
  have hvu_pos : 0 < |v u| :=
    lt_of_lt_of_le (abs_pos.mpr hu₀) (hu_max u₀ (Finset.mem_univ u₀))
  have hcoord : μ * v u = (A *ᵥ v) u := by
    simpa [Pi.smul_apply, smul_eq_mul] using (congrFun hAv u).symm
  have hmul_le : |μ| * |v u| ≤ (H.maxDegree : ℝ) * |v u| := by
    calc
      |μ| * |v u| = |μ * v u| := (abs_mul μ (v u)).symm
      _ = |∑ w : V, A u w * v w| := by rw [hcoord, _root_.Matrix.mulVec, dotProduct]
      _ = |∑ w ∈ H.neighborFinset u, A u w * v w| := by
        congr 1
        refine (Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_).symm
        rw [hzero u w (by simpa [mem_neighborFinset] using hw), zero_mul]
      _ ≤ ∑ w ∈ H.neighborFinset u, |A u w * v w| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _w ∈ H.neighborFinset u, |v u| := by
        refine Finset.sum_le_sum fun w _ ↦ ?_
        rw [abs_mul]
        calc
          |A u w| * |v w| ≤ 1 * |v u| :=
            mul_le_mul (hbound u w) (hu_max w (Finset.mem_univ w)) (abs_nonneg _) zero_le_one
          _ = |v u| := one_mul _
      _ = (H.degree u : ℝ) * |v u| := by
        rw [Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
      _ ≤ (H.maxDegree : ℝ) * |v u| :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (H.degree_le_maxDegree u)) hvu_pos.le
  exact le_of_mul_le_mul_right hmul_le hvu_pos

/-- Every eigenvalue of a signed sub-adjacency matrix of `H` has absolute value at most
`H.maxDegree`. -/
theorem IsSignedSubadjMatrix.abs_eigenvalues₀_le_maxDegree [DecidableEq V]
    (hA : IsSignedSubadjMatrix H A) (k : Fin (Fintype.card V)) :
    |hA.isHermitian.eigenvalues₀ k| ≤ (H.maxDegree : ℝ) := by
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let i : V := e k
  have hk : hA.isHermitian.eigenvalues i = hA.isHermitian.eigenvalues₀ k := by
    change hA.isHermitian.eigenvalues₀ (e.symm (e k)) = hA.isHermitian.eigenvalues₀ k
    rw [Equiv.symm_apply_apply]
  let v : V → ℝ := ⇑(hA.isHermitian.eigenvectorBasis i)
  have hv_ne : v ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hA.isHermitian.eigenvectorBasis.orthonormal.ne_zero i)
  rw [← hk]
  exact abs_le_maxDegree_of_mulVec_eq_smul hv_ne (hA.isHermitian.mulVec_eigenvectorBasis i)
    hA.abs_apply_le_one (fun _ _ ↦ hA.apply_eq_zero_of_not_adj)

/-- On a nonempty finite graph `H`, the largest sorted eigenvalue $\lambda_1(A)$ of any signed
sub-adjacency matrix `A` of `H` satisfies $\lambda_1(A) \le \Delta(H)$. -/
theorem IsSignedSubadjMatrix.eigenvalues₀_zero_le_maxDegree [DecidableEq V] [Nonempty V]
    (hA : IsSignedSubadjMatrix H A) :
    hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ (H.maxDegree : ℝ) :=
  (le_abs_self _).trans (hA.abs_eigenvalues₀_le_maxDegree ⟨0, Fintype.card_pos⟩)

/-- On a nonempty finite graph `H`, `maxEigenvalue` of any signed sub-adjacency matrix `A` of `H`
is bounded above by `H.maxDegree`. -/
theorem IsSignedSubadjMatrix.maxEigenvalue_le_maxDegree [Nonempty V]
    (hA : IsSignedSubadjMatrix H A) :
    hA.isSymm.maxEigenvalue ≤ (H.maxDegree : ℝ) := by
  classical
  rw [hA.isSymm.maxEigenvalue_eq_eigenvalues₀_zero]
  exact hA.eigenvalues₀_zero_le_maxDegree

/-- Unbundled maximum-degree spectral bound: if `A` is symmetric with entries in $\{-1, 0, 1\}$
and `A u v = 0` whenever `u` and `v` are non-adjacent in a nonempty finite graph `H`, then
$\lambda_1(A) \le \Delta(H)$. -/
theorem maxEigenvalue_le_maxDegree_of_entries_mem [Nonempty V] (hSymm : A.IsSymm)
    (hMem : ∀ u v, A u v ∈ ({-1, 0, 1} : Set ℝ)) (hZero : ∀ u v, ¬ H.Adj u v → A u v = 0) :
    hSymm.maxEigenvalue ≤ (H.maxDegree : ℝ) :=
  IsSignedSubadjMatrix.maxEigenvalue_le_maxDegree ⟨hSymm, hMem, hZero⟩

/-- Unbundled sorted-eigenvalue maximum-degree bound: if `A` is symmetric with entries in
$\{-1, 0, 1\}$ and `A u v = 0` whenever `u` and `v` are non-adjacent in a nonempty finite graph
`H`, then the leading sorted eigenvalue satisfies $\lambda_1(A) \le \Delta(H)$. -/
theorem eigenvalues₀_zero_le_maxDegree_of_entries_mem [DecidableEq V] [Nonempty V]
    (hSymm : A.IsSymm) (hMem : ∀ u v, A u v ∈ ({-1, 0, 1} : Set ℝ))
    (hZero : ∀ u v, ¬ H.Adj u v → A u v = 0) :
    (_root_.Matrix.isHermitian_iff_isSymm.mpr hSymm).eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤
      (H.maxDegree : ℝ) :=
  IsSignedSubadjMatrix.eigenvalues₀_zero_le_maxDegree ⟨hSymm, hMem, hZero⟩

/-- Spectral dominance $\lambda_1(A) \le \lambda_1(H)$: on a nonempty finite graph `H`, the largest
eigenvalue of any signed sub-adjacency matrix `A` of `H` is bounded above by the adjacency spectral
radius `H.adjSpectralRadius` ($\lambda_1(H)$). -/
theorem IsSignedSubadjMatrix.maxEigenvalue_le_adjSpectralRadius [Nonempty V]
    (hA : IsSignedSubadjMatrix H A) :
    hA.isSymm.maxEigenvalue ≤ H.adjSpectralRadius := by
  classical
  let hH := hA.isHermitian
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let i₀ : V := e ⟨0, Fintype.card_pos⟩
  have hi₀ : hH.eigenvalues i₀ = hA.isSymm.maxEigenvalue := by
    rw [hA.isSymm.maxEigenvalue_eq_eigenvalues₀_zero]
    change hH.eigenvalues₀ (e.symm (e ⟨0, Fintype.card_pos⟩)) =
      hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    rw [Equiv.symm_apply_apply]
  let v : V → ℝ := ⇑(hH.eigenvectorBasis i₀)
  let w : V → ℝ := fun u ↦ |v u|
  have hv_ne : v ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero i₀)
  have hw_ne : w ≠ 0 := by
    obtain ⟨u, hu⟩ := Function.ne_iff.mp hv_ne
    exact Function.ne_iff.mpr ⟨u, abs_ne_zero.mpr hu⟩
  have hvw_dot : w ⬝ᵥ w = v ⬝ᵥ v := by
    simp [w, dotProduct]
  have hAv : A *ᵥ v = hA.isSymm.maxEigenvalue • v := by
    rw [← hi₀]
    exact hH.mulVec_eigenvectorBasis i₀
  have hray : hA.isSymm.maxEigenvalue * (w ⬝ᵥ w) ≤ w ⬝ᵥ (H.adjMatrix ℝ *ᵥ w) := by
    calc
      hA.isSymm.maxEigenvalue * (w ⬝ᵥ w) = hA.isSymm.maxEigenvalue * (v ⬝ᵥ v) := by rw [hvw_dot]
      _ = v ⬝ᵥ (hA.isSymm.maxEigenvalue • v) := by rw [dotProduct_smul, smul_eq_mul]
      _ = v ⬝ᵥ (A *ᵥ v) := by rw [hAv]
      _ = ∑ u : V, ∑ z : V, v u * A u z * v z := by
        simp only [dotProduct, _root_.Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring
      _ ≤ ∑ u : V, ∑ z : V, |v u| * H.adjMatrix ℝ u z * |v z| := by
        refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun z _ ↦ ?_
        calc
          v u * A u z * v z ≤ |v u * A u z * v z| := le_abs_self _
          _ = |v u| * |A u z| * |v z| := by rw [abs_mul, abs_mul]
          _ ≤ |v u| * H.adjMatrix ℝ u z * |v z| := by
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            exact mul_le_mul_of_nonneg_left (hA.abs_apply_le_adjMatrix u z) (abs_nonneg _)
      _ = w ⬝ᵥ (H.adjMatrix ℝ *ᵥ w) := by
        simp only [w, dotProduct, _root_.Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring
  exact le_adjSpectralRadius_of_dotProduct_mulVec hw_ne hray

end DegreeBound

/-! ### 1. Parity-Twisted Hypercube Subsets and Even-Vertex Independent Sets -/

/-- Adjacency in `SimpleGraph.hypercubeGraph n` holds iff `y` is obtained from `x` by flipping a
single coordinate via `BooleanFunction.flipCoord`. -/
theorem hypercubeGraph_adj_iff_exists_flipCoord {n : ℕ} {x y : Fin n → Bool} :
    (hypercubeGraph n).Adj x y ↔ ∃ i : Fin n, y = _root_.BooleanFunction.flipCoord i x := by
  have h : (hypercubeGraph n).Adj x y ↔ (indexedHypercubeGraph (Fin n)).Adj x y := by
    rw [hypercubeGraph_eq_hammingGraph, indexedHypercubeGraph_eq_hammingGraph]
  rw [h, indexedHypercubeGraph_adj_iff_exists_update_not]
  simp_rw [← _root_.BooleanFunction.flipCoord_def]

private lemma flipCoord_left_injective {n : ℕ} (x : Fin n → Bool) :
    Function.Injective (fun i : Fin n ↦ _root_.BooleanFunction.flipCoord i x) := by
  intro i j hij
  by_contra hne
  have hval :
      _root_.BooleanFunction.flipCoord i x i = _root_.BooleanFunction.flipCoord j x i :=
    congrFun hij i
  rw [_root_.BooleanFunction.flipCoord_same, _root_.BooleanFunction.flipCoord_of_ne x hne] at hval
  exact Bool.not_ne_self (x i) hval

/-- In any induced subgraph `(hypercubeGraph n).induce (S : Set (Fin n → Bool))`, the degree of a
vertex `u` equals the number of coordinates `i : Fin n` whose flip lands in `S`. -/
theorem degree_induce_hypercubeGraph_eq_card_filter {n : ℕ} (S : Finset (Fin n → Bool))
    (u : (S : Set (Fin n → Bool))) :
    ((hypercubeGraph n).induce (S : Set (Fin n → Bool))).degree u =
      (Finset.univ.filter
        (fun i : Fin n ↦ _root_.BooleanFunction.flipCoord i u.val ∈ S)).card := by
  rw [← card_neighborFinset_eq_degree]
  refine (Finset.card_bij
    (fun i hi ↦ (⟨_root_.BooleanFunction.flipCoord i u.val, (Finset.mem_filter.mp hi).2⟩ :
      (S : Set (Fin n → Bool))))
    (fun i _ ↦ ?_)
    (fun _ _ _ _ h ↦ flipCoord_left_injective u.val (congrArg Subtype.val h))
    (fun v hv ↦ ?_)).symm
  · rw [mem_neighborFinset]
    exact hypercubeGraph_adj_iff_exists_flipCoord.mpr ⟨i, rfl⟩
  · rw [mem_neighborFinset] at hv
    obtain ⟨i, hi⟩ := hypercubeGraph_adj_iff_exists_flipCoord.mp hv
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi ▸ v.prop⟩, Subtype.ext hi.symm⟩

/-- Gotsman--Linial parity-twisted vertex subset $S_f = \{x \in \{0,1\}^n \mid f(x) \ne
\mathrm{parity}(x)\}$ associated with a Boolean function $f : (\mathrm{Fin}\,n \to \mathrm{Bool})
\to \mathrm{Bool}$. -/
@[expose]
def parityTwistedSet {n : ℕ} (f : (Fin n → Bool) → Bool) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun x ↦ f x != _root_.BooleanFunction.parity x)

lemma parityTwistedSet_def {n : ℕ} (f : (Fin n → Bool) → Bool) :
    parityTwistedSet f = Finset.univ.filter (fun x ↦ f x != _root_.BooleanFunction.parity x) :=
  rfl

@[simp, grind =]
lemma mem_parityTwistedSet_iff {n : ℕ} {f : (Fin n → Bool) → Bool} {x : Fin n → Bool} :
    x ∈ parityTwistedSet f ↔ f x ≠ _root_.BooleanFunction.parity x := by
  simp [parityTwistedSet]

/-- Negating `f` complements `PaperLib.SimpleGraph.parityTwistedSet`:
$S_{\neg f} = \{0, 1\}^n \setminus S_f$. -/
lemma parityTwistedSet_not {n : ℕ} (f : (Fin n → Bool) → Bool) :
    parityTwistedSet (fun x ↦ !f x) = (parityTwistedSet f)ᶜ := by
  ext x
  simp only [Finset.mem_compl, mem_parityTwistedSet_iff]
  cases f x <;> cases _root_.BooleanFunction.parity x <;> decide

/-- Every vertex $u \in S_f$ has degree in `(hypercubeGraph n).induce S_f` equal to the pointwise
sensitivity $s(f, u)$ of $f$ at $u$. -/
@[simp, grind =]
theorem degree_induce_parityTwistedSet {n : ℕ} (f : (Fin n → Bool) → Bool)
    (u : (parityTwistedSet f : Set (Fin n → Bool))) :
    ((hypercubeGraph n).induce (parityTwistedSet f : Set (Fin n → Bool))).degree u =
      _root_.BooleanFunction.pointwiseSensitivity f u.val := by
  rw [degree_induce_hypercubeGraph_eq_card_filter,
    _root_.BooleanFunction.pointwiseSensitivity_def]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_parityTwistedSet_iff,
    _root_.BooleanFunction.parity_flipCoord, _root_.BooleanFunction.mem_sensitiveCoords_iff]
  have hu : f u.val ≠ _root_.BooleanFunction.parity u.val :=
    mem_parityTwistedSet_iff.mp u.prop
  revert hu
  cases f u.val <;> cases f (_root_.BooleanFunction.flipCoord i u.val) <;>
    cases _root_.BooleanFunction.parity u.val <;> decide

/-- Every vertex $u \in S_f^c$ in the complement of `parityTwistedSet f` also has degree in
`(hypercubeGraph n).induce S_f^c` equal to the pointwise sensitivity $s(f, u)$ of $f$ at $u$. -/
@[simp, grind =]
theorem degree_induce_compl_parityTwistedSet {n : ℕ} (f : (Fin n → Bool) → Bool)
    (u : (((parityTwistedSet f)ᶜ : Finset (Fin n → Bool)) : Set (Fin n → Bool))) :
    ((hypercubeGraph n).induce
      (((parityTwistedSet f)ᶜ : Finset (Fin n → Bool)) : Set (Fin n → Bool))).degree u =
      _root_.BooleanFunction.pointwiseSensitivity f u.val := by
  rw [degree_induce_hypercubeGraph_eq_card_filter,
    _root_.BooleanFunction.pointwiseSensitivity_def]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
    mem_parityTwistedSet_iff, not_not, _root_.BooleanFunction.parity_flipCoord,
    _root_.BooleanFunction.mem_sensitiveCoords_iff]
  have hu : f u.val = _root_.BooleanFunction.parity u.val := by
    have hnot : u.val ∉ parityTwistedSet f := Finset.mem_compl.mp u.prop
    simpa [mem_parityTwistedSet_iff] using hnot
  revert hu
  cases f u.val <;> cases f (_root_.BooleanFunction.flipCoord i u.val) <;>
    cases _root_.BooleanFunction.parity u.val <;> decide

/-- The maximum degree of `(hypercubeGraph n).induce (parityTwistedSet f)` is bounded above by the
global Boolean sensitivity `BooleanFunction.booleanSensitivity f`. -/
theorem maxDegree_induce_parityTwistedSet_le {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ((hypercubeGraph n).induce (parityTwistedSet f : Set (Fin n → Bool))).maxDegree ≤
      _root_.BooleanFunction.booleanSensitivity f := by
  refine _root_.SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun u ↦ ?_
  rw [degree_induce_parityTwistedSet]
  exact _root_.BooleanFunction.pointwiseSensitivity_le_booleanSensitivity f u.val

/-- The finset of even-parity vertices $\{x \in \{0,1\}^n \mid \mathrm{parity}(x) =
\mathrm{false}\}$ of `SimpleGraph.hypercubeGraph n`. -/
@[expose]
def evenCubeVertices (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun x ↦ _root_.BooleanFunction.parity x = false)

lemma evenCubeVertices_def (n : ℕ) :
    evenCubeVertices n =
      Finset.univ.filter (fun x ↦ _root_.BooleanFunction.parity x = false) :=
  rfl

@[simp, grind =]
lemma mem_evenCubeVertices_iff {n : ℕ} {x : Fin n → Bool} :
    x ∈ evenCubeVertices n ↔ _root_.BooleanFunction.parity x = false := by
  simp [evenCubeVertices]

/-- `PaperLib.SimpleGraph.evenCubeVertices n` coincides with
`PaperLib.SimpleGraph.parityTwistedSet` applied to the constant `true` Boolean function. -/
lemma evenCubeVertices_eq_parityTwistedSet (n : ℕ) :
    evenCubeVertices n = parityTwistedSet (fun _ : Fin n → Bool ↦ true) := by
  ext x
  simp only [mem_evenCubeVertices_iff, mem_parityTwistedSet_iff]
  cases _root_.BooleanFunction.parity x <;> decide

/-- Adjacent vertices in `SimpleGraph.hypercubeGraph n` have opposite Boolean parity. -/
theorem parity_eq_not_of_hypercubeGraph_adj {n : ℕ} {x y : Fin n → Bool}
    (hadj : (hypercubeGraph n).Adj x y) :
    _root_.BooleanFunction.parity y = !_root_.BooleanFunction.parity x := by
  obtain ⟨i, rfl⟩ := hypercubeGraph_adj_iff_exists_flipCoord.mp hadj
  exact _root_.BooleanFunction.parity_flipCoord i x

/-- For every $n \ge 1$, the set of even-parity vertices of $Q^n$ has cardinality $2^{n-1}$. -/
@[simp, grind =]
theorem card_evenCubeVertices {n : ℕ} (hn : 1 ≤ n) :
    (evenCubeVertices n).card = 2 ^ (n - 1) := by
  let i₀ : Fin n := ⟨0, hn⟩
  set oddSet : Finset (Fin n → Bool) :=
    Finset.univ.filter (fun x ↦ ¬ _root_.BooleanFunction.parity x = false)
  have hsum : (evenCubeVertices n).card + oddSet.card = 2 ^ n := by
    have h := Finset.card_filter_add_card_filter_not
      (fun x : Fin n → Bool ↦ _root_.BooleanFunction.parity x = false) (s := Finset.univ)
    simpa only [evenCubeVertices_def, oddSet, Finset.card_univ,
      _root_.BooleanFunction.card_boolCube] using h
  have hbij : (evenCubeVertices n).card = oddSet.card := by
    refine Finset.card_bij (fun x _ ↦ _root_.BooleanFunction.flipCoord i₀ x)
      (fun x hx ↦ ?_)
      (fun _ _ _ _ h ↦ (_root_.BooleanFunction.flipCoordEquiv i₀).injective h)
      (fun y hy ↦ ⟨_root_.BooleanFunction.flipCoord i₀ y, ?_,
        _root_.BooleanFunction.flipCoord_flipCoord i₀ y⟩)
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [_root_.BooleanFunction.parity_flipCoord, mem_evenCubeVertices_iff.mp hx]
      decide
    · rw [mem_evenCubeVertices_iff, _root_.BooleanFunction.parity_flipCoord]
      have hy' := (Finset.mem_filter.mp hy).2
      cases hp : _root_.BooleanFunction.parity y <;> simp_all
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [pow_succ']
  omega

/-- The even-parity vertices of `SimpleGraph.hypercubeGraph n` induce the edgeless graph `⊥`. -/
@[simp]
theorem induce_evenCubeVertices_eq_bot (n : ℕ) :
    (hypercubeGraph n).induce (evenCubeVertices n : Set (Fin n → Bool)) = ⊥ := by
  ext u v
  simp only [comap_adj, Function.Embedding.coe_subtype, bot_adj, iff_false]
  intro hadj
  have hp := parity_eq_not_of_hypercubeGraph_adj hadj
  rw [mem_evenCubeVertices_iff.mp u.prop, mem_evenCubeVertices_iff.mp v.prop] at hp
  exact Bool.false_ne_true hp

/-- The induced subgraph of `SimpleGraph.hypercubeGraph n` on `evenCubeVertices n` has maximum
degree $0$. -/
theorem maxDegree_induce_evenCubeVertices (n : ℕ) :
    ((hypercubeGraph n).induce (evenCubeVertices n : Set (Fin n → Bool))).maxDegree = 0 := by
  rw [evenCubeVertices_eq_parityTwistedSet]
  exact Nat.eq_zero_of_le_zero
    ((maxDegree_induce_parityTwistedSet_le _).trans_eq
      (_root_.BooleanFunction.booleanSensitivity_const _))

/-! ### 2. Main Hypercube Theorem and Spectral Strengthening -/

section MainTheorem

/-- For every $n \ge 1$ and every subset $s \subseteq \{0, 1\}^n$ with $|s| > 2^{n-1}$, the
principal submatrix $A_s$ of `PaperLib.Matrix.huangMatrix n` has largest eigenvalue at least
$\sqrt{n}$. -/
theorem sqrt_le_maxEigenvalue_huangSubmatrix_of_card_gt {n : ℕ} (hn : 1 ≤ n)
    (s : Set (Fin n → Bool)) [Fintype s] (hcard : 2 ^ (n - 1) < Fintype.card s) :
    Real.sqrt n ≤ ((isSignedSubadjMatrix_huangMatrix n).induce s).isSymm.maxEigenvalue := by
  classical
  have hpos : 0 < Fintype.card s := lt_of_le_of_lt (Nat.zero_le _) hcard
  have _ : Nonempty s := Fintype.card_pos_iff.mp hpos
  let hSub := (isSignedSubadjMatrix_huangMatrix n).induce s
  let f : s ↪ (Fin n → Bool) := Function.Embedding.subtype (· ∈ s)
  let hSymm := PaperLib.Matrix.isSymm_huangMatrix n
  let hH := PaperLib.Matrix.isHermitian_huangMatrix n
  have hle_cube : Fintype.card s ≤ Fintype.card (Fin n → Bool) := Fintype.card_le_of_embedding f
  have hcube_card : Fintype.card (Fin n → Bool) = 2 * 2 ^ (n - 1) := by
    rw [_root_.BooleanFunction.card_boolCube]
    cases n with
    | zero => omega
    | succ m => simp [pow_succ']
  let i₀ : Fin (Fintype.card s) := ⟨0, hpos⟩
  let idx : Fin (Fintype.card (Fin n → Bool)) :=
    Fin.cast (Nat.add_sub_of_le hle_cube)
      (i₀.addNat (Fintype.card (Fin n → Bool) - Fintype.card s))
  have hidx_lt : idx.val < 2 ^ (n - 1) := by
    change 0 + (Fintype.card (Fin n → Bool) - Fintype.card s) < 2 ^ (n - 1)
    omega
  have hinterlace := (PaperLib.Matrix.IsSymm.eigenvalues₀_submatrix_interlace hSymm f i₀).1
  have heig : hH.eigenvalues₀ idx = Real.sqrt n := by
    rw [PaperLib.Matrix.eigenvalues₀_huangMatrix hn idx]
    simp only [hidx_lt, ↓reduceIte]
  change Real.sqrt n ≤ hSub.isSymm.maxEigenvalue
  rw [hSub.isSymm.maxEigenvalue_eq_eigenvalues₀_zero]
  exact heig ▸ hinterlace

/-- Spectral strengthening of the hypercube induced-subgraph theorem: for every $n \ge 1$ and every
subset $s \subseteq \{0, 1\}^n$ with $|s| > 2^{n-1}$, the largest adjacency eigenvalue
`adjSpectralRadius` ($\lambda_1(H)$) of `(hypercubeGraph n).induce s` is at least $\sqrt{n}$. -/
theorem sqrt_le_adjSpectralRadius_induce_hypercubeGraph_of_card_gt {n : ℕ} (hn : 1 ≤ n)
    (s : Set (Fin n → Bool)) [Fintype s]
    [DecidableRel ((hypercubeGraph n).induce s).Adj]
    (hcard : 2 ^ (n - 1) < Fintype.card s) :
    Real.sqrt n ≤ ((hypercubeGraph n).induce s).adjSpectralRadius := by
  have _ : Nonempty s := Fintype.card_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) hcard)
  exact (sqrt_le_maxEigenvalue_huangSubmatrix_of_card_gt hn s hcard).trans
    ((isSignedSubadjMatrix_huangMatrix n).induce s).maxEigenvalue_le_adjSpectralRadius

/-- Every induced subgraph of `SimpleGraph.hypercubeGraph n` ($n \ge 1$) on strictly more than
$2^{n-1}$ vertices has maximum degree at least $\sqrt{n}$. -/
theorem sqrt_le_maxDegree_induce_hypercubeGraph_of_card_gt {n : ℕ} (hn : 1 ≤ n)
    (s : Set (Fin n → Bool)) [Fintype s]
    [DecidableRel ((hypercubeGraph n).induce s).Adj]
    (hcard : 2 ^ (n - 1) < Fintype.card s) :
    Real.sqrt n ≤ (((hypercubeGraph n).induce s).maxDegree : ℝ) := by
  have _ : Nonempty s := Fintype.card_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) hcard)
  exact (sqrt_le_adjSpectralRadius_induce_hypercubeGraph_of_card_gt hn s hcard).trans
    (adjSpectralRadius_le_maxDegree ((hypercubeGraph n).induce s))

/-- **Main Hypercube Induced-Subgraph Theorem**: for every integer $n \ge 1$ and every
$(2^{n-1} + 1)$-vertex subset $S \subseteq \{0, 1\}^n$, the induced subgraph of $Q^n$ on $S$ has
maximum degree at least $\sqrt{n}$. -/
theorem sqrt_le_maxDegree_induce_hypercubeGraph {n : ℕ} (hn : 1 ≤ n)
    (S : Finset (Fin n → Bool)) (hS : S.card = 2 ^ (n - 1) + 1) :
    Real.sqrt n ≤ (((hypercubeGraph n).induce (S : Set (Fin n → Bool))).maxDegree : ℝ) := by
  have hcard : 2 ^ (n - 1) < Fintype.card (S : Set (Fin n → Bool)) := by
    change 2 ^ (n - 1) < Fintype.card S
    rw [Fintype.card_coe, hS]
    exact Nat.lt_succ_self _
  exact sqrt_le_maxDegree_induce_hypercubeGraph_of_card_gt hn (S : Set (Fin n → Bool)) hcard

/-- Finset form of the $> 2^{n-1}$ maximum-degree lower bound on $Q^n$. -/
theorem sqrt_le_maxDegree_induce_hypercubeGraph_finset_of_card_gt {n : ℕ} (hn : 1 ≤ n)
    (S : Finset (Fin n → Bool)) (hS : 2 ^ (n - 1) < S.card) :
    Real.sqrt n ≤ (((hypercubeGraph n).induce (S : Set (Fin n → Bool))).maxDegree : ℝ) :=
  sqrt_le_maxDegree_induce_hypercubeGraph_of_card_gt hn (S : Set (Fin n → Bool))
    (by change 2 ^ (n - 1) < Fintype.card S; rwa [Fintype.card_coe])

end MainTheorem

end SimpleGraph

end PaperLib

end SimpleGraphSection

section BooleanFunctionSection

open _root_.BooleanFunction

namespace PaperLib

namespace BooleanFunction

/-- Integer parity sign $(-1)^{\mathrm{wt}(x)} \in \{-1, 1\}$ on `Fin m → Bool`. -/
@[expose]
def parityIntSign {m : ℕ} (x : Fin m → Bool) : ℤ :=
  if parity x then -1 else 1

lemma parityIntSign_def {m : ℕ} (x : Fin m → Bool) :
    parityIntSign x = if parity x then -1 else 1 :=
  rfl

end BooleanFunction

end PaperLib

end BooleanFunctionSection
