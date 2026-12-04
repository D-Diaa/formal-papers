module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import PaperLib.Optimization.Conic.ChordalSemidefinite.Completion

/-!
# Examples and Counterexamples for Chordal Semidefinite Completion

Concrete examples and counterexamples on small finite graphs (`pathGraph 3`, `diamondGraph`,
and `cycleGraph 4`) over `ℝ` and `ℂ`:

1. **Path graph `pathGraph 3`**: a `pathGraph 3`-PSD completable real matrix `path3PartialMat`
   that is itself indefinite (`¬ path3PartialMat.PosSemidef`), showing that the cone of
   `G`-sparse positive semidefinite matrices is strictly contained in the cone of `G`-PSD
   completable matrices (`H_+^V ∩ H_G ⊂ Π_G(H_+^V)`).
2. **Diamond graph `diamondGraph`**: a complex Hermitian `diamondGraph`-sparse positive
   semidefinite matrix `diamondSparsePsd` and a `diamondGraph`-PSD completable matrix
   `diamondPartialMat` whose maximal-clique principal submatrices are positive semidefinite.
3. **4-cycle counterexample `cycleGraph 4`**: a `cycleGraph 4`-sparse matrix `c4Counterexample`
   whose every clique principal submatrix is positive semidefinite yet which fails to be
   `cycleGraph 4`-PSD completable, establishing the sharpness of the chordality hypothesis in
   Grone's theorem (`PaperLib.Matrix.isPsdCompletable_iff_forall_maximalCliques_posSemidef`).

## Main definitions

- `PaperLib.Matrix.path3PartialMat`, `PaperLib.Matrix.diamondSparsePsd`,
  `PaperLib.Matrix.diamondPartialMat`, `PaperLib.Matrix.c4Counterexample`.

## Main results

- `PaperLib.Matrix.hasGraphSparsity_path3PartialMat`,
  `PaperLib.Matrix.isPsdCompletable_path3PartialMat`,
  `PaperLib.Matrix.not_posSemidef_path3PartialMat`.
- `PaperLib.Matrix.posSemidef_diamondSparsePsd`,
  `PaperLib.Matrix.hasGraphSparsity_diamondSparsePsd`,
  `PaperLib.Matrix.diamondSparsePsd_posSemidef_and_hasGraphSparsity`,
  `PaperLib.Matrix.isPsdCompletable_diamondPartialMat`,
  `PaperLib.Matrix.forall_maximalCliques_posSemidef_diamondPartialMat`,
  `PaperLib.Matrix.isPsdCompletable_diamondPartialMat_and_maximalCliques`.
- `PaperLib.Matrix.hasGraphSparsity_c4Counterexample`,
  `PaperLib.Matrix.posSemidef_extractClique_c4Counterexample`,
  `PaperLib.Matrix.forall_maximalCliques_posSemidef_c4Counterexample`,
  `PaperLib.Matrix.not_isPsdCompletable_c4Counterexample`.

## References

- R. Grone, C. R. Johnson, E. M. Sá, and H. Wolkowicz, *Positive definite completions of partial
  Hermitian matrices*, Linear Algebra Appl. 58 (1984), 109–124,
  `doi:10.1016/0024-3795(84)90207-6`.
- J. Agler, J. W. Helton, S. McCullough, and L. Rodman, *Positive semidefinite matrices with a
  given sparsity pattern*, Linear Algebra Appl. 107 (1988), 101–149,
  `doi:10.1016/0024-3795(88)90240-6`.
- L. Vandenberghe and M. S. Andersen, *Chordal Graphs and Semidefinite Optimization*, Foundations
  and Trends in Optimization, Now Publishers (2015), `doi:10.1561/9781680830392`.
-/

public section

open scoped Matrix ComplexOrder

namespace PaperLib.Matrix

open _root_.Matrix

section Path3Witness

/-- Partial symmetric tridiagonal matrix on `Fin 3` with `1` on the diagonal and superdiagonal,
and `0` in the `(0, 2)` and `(2, 0)` corners. -/
@[expose]
def path3PartialMat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 1, 0], ![1, 1, 1], ![0, 1, 1]]

@[simp] theorem path3PartialMat_apply (i j : Fin 3) :
    path3PartialMat i j = Matrix.of ![![(1 : ℝ), 1, 0], ![1, 1, 1], ![0, 1, 1]] i j := rfl

/-- `path3PartialMat` has sparsity pattern `SimpleGraph.pathGraph 3`. -/
theorem hasGraphSparsity_path3PartialMat :
    HasGraphSparsity (SimpleGraph.pathGraph 3) path3PartialMat := by
  intro i j hne hnadj
  fin_cases i <;> fin_cases j <;>
    first | exact (hne rfl).elim | exact (hnadj (by decide)).elim | simp [path3PartialMat]

/-- `path3PartialMat` is `pathGraph 3`-PSD completable (completed by the rank-1 matrix of all
ones). -/
theorem isPsdCompletable_path3PartialMat :
    IsPsdCompletable (SimpleGraph.pathGraph 3) path3PartialMat := by
  refine ⟨vecMulVec (fun _ : Fin 3 ↦ (1 : ℝ)) (star fun _ : Fin 3 ↦ (1 : ℝ)),
    posSemidef_vecMulVec_self_star _, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [projGraph_apply, SimpleGraph.pathGraph_adj, path3PartialMat, vecMulVec_apply]

/-- `path3PartialMat` is not itself positive semidefinite (witnessed by `(1, -2, 1)`), showing
that `IsPsdCompletable` is strictly weaker than `PosSemidef`. -/
theorem not_posSemidef_path3PartialMat : ¬ path3PartialMat.PosSemidef := by
  intro h
  have hq := h.dotProduct_mulVec_nonneg ![1, -2, 1]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, path3PartialMat] at hq
  linarith

end Path3Witness

section DiamondWitness

/-- Complex Hermitian `diamondGraph`-sparse PSD matrix formed from two clique-supported
rank-one outer products on `{0, 1, 2}` and `{1, 2, 3}`. -/
@[expose]
noncomputable def diamondSparsePsd : Matrix (Fin 4) (Fin 4) ℂ :=
  vecMulVec ![1, Complex.I, -1, 0] (star ![1, Complex.I, -1, 0]) +
    vecMulVec ![0, 1, Complex.I, 1] (star ![0, 1, Complex.I, 1])

@[simp] theorem diamondSparsePsd_apply (i j : Fin 4) :
    diamondSparsePsd i j =
      ![(1 : ℂ), Complex.I, -1, 0] i * star (![(1 : ℂ), Complex.I, -1, 0] j) +
        ![(0 : ℂ), 1, Complex.I, 1] i * star (![(0 : ℂ), 1, Complex.I, 1] j) := rfl

/-- `diamondSparsePsd` is positive semidefinite. -/
theorem posSemidef_diamondSparsePsd : diamondSparsePsd.PosSemidef :=
  (posSemidef_vecMulVec_self_star _).add (posSemidef_vecMulVec_self_star _)

/-- `diamondSparsePsd` has sparsity pattern `SimpleGraph.diamondGraph`. -/
theorem hasGraphSparsity_diamondSparsePsd :
    HasGraphSparsity SimpleGraph.diamondGraph diamondSparsePsd := by
  intro i j hne hnadj
  rw [diamondSparsePsd_apply]
  fin_cases i <;> fin_cases j <;>
    first
    | exact (hne rfl).elim
    | exact (hnadj (by decide)).elim
    | simp

/-- `diamondSparsePsd` is positive semidefinite and has sparsity pattern
`SimpleGraph.diamondGraph`. -/
theorem diamondSparsePsd_posSemidef_and_hasGraphSparsity :
    diamondSparsePsd.PosSemidef ∧
      HasGraphSparsity SimpleGraph.diamondGraph diamondSparsePsd :=
  ⟨posSemidef_diamondSparsePsd, hasGraphSparsity_diamondSparsePsd⟩

/-- Complex Hermitian `diamondGraph`-PSD completable witness obtained by projecting a rank-one
complex Hermitian matrix onto `SimpleGraph.diamondGraph`. -/
@[expose]
noncomputable def diamondPartialMat : Matrix (Fin 4) (Fin 4) ℂ :=
  projGraph SimpleGraph.diamondGraph
    (vecMulVec ![1, Complex.I, 1, -Complex.I] (star ![1, Complex.I, 1, -Complex.I]))

@[simp] theorem diamondPartialMat_apply (i j : Fin 4) :
    diamondPartialMat i j =
      projGraph SimpleGraph.diamondGraph
        (vecMulVec ![1, Complex.I, 1, -Complex.I] (star ![1, Complex.I, 1, -Complex.I])) i j := rfl

/-- `diamondPartialMat` is `diamondGraph`-PSD completable. -/
theorem isPsdCompletable_diamondPartialMat :
    IsPsdCompletable SimpleGraph.diamondGraph diamondPartialMat :=
  isPsdCompletable_projGraph (posSemidef_vecMulVec_self_star _)

/-- Every maximal-clique principal submatrix of `diamondPartialMat` is positive semidefinite
(via Grone's theorem on the chordal graph `SimpleGraph.diamondGraph`). -/
theorem forall_maximalCliques_posSemidef_diamondPartialMat :
    ∀ C ∈ SimpleGraph.diamondGraph.maximalCliquesFinset,
      (extractClique C diamondPartialMat).PosSemidef :=
  ((isPsdCompletable_iff_forall_maximalCliques_posSemidef
    SimpleGraph.isChordal_diamondGraph diamondPartialMat).mp
    isPsdCompletable_diamondPartialMat).2

/-- `diamondPartialMat` is `diamondGraph`-PSD completable and every maximal-clique principal
submatrix is positive semidefinite. -/
theorem isPsdCompletable_diamondPartialMat_and_maximalCliques :
    IsPsdCompletable SimpleGraph.diamondGraph diamondPartialMat ∧
      ∀ C ∈ SimpleGraph.diamondGraph.maximalCliquesFinset,
        (extractClique C diamondPartialMat).PosSemidef :=
  ⟨isPsdCompletable_diamondPartialMat, forall_maximalCliques_posSemidef_diamondPartialMat⟩

end DiamondWitness

section Cycle4Counterexample

/-- Classic non-chordal Grone counterexample on `cycleGraph 4`: `Q 0 1 = Q 1 2 = Q 3 0 = 1`,
`Q 2 3 = -1`, `1` on the diagonal, and `0` on the missing diagonals `(0, 2)` and `(1, 3)`. -/
@[expose]
def c4Counterexample : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 1, 0, 1], ![1, 1, 1, 0], ![0, 1, 1, -1], ![1, 0, -1, 1]]

@[simp] theorem c4Counterexample_apply (i j : Fin 4) :
    c4Counterexample i j =
      Matrix.of ![![(1 : ℝ), 1, 0, 1], ![1, 1, 1, 0], ![0, 1, 1, -1], ![1, 0, -1, 1]] i j := rfl

/-- `c4Counterexample` has sparsity pattern `SimpleGraph.cycleGraph 4`. -/
theorem hasGraphSparsity_c4Counterexample :
    HasGraphSparsity (SimpleGraph.cycleGraph 4) c4Counterexample := by
  intro i j hne hnadj
  fin_cases i <;> fin_cases j <;>
    first | exact (hne rfl).elim | exact (hnadj (by decide)).elim | simp [c4Counterexample]

/-- Every clique principal submatrix of `c4Counterexample` on `SimpleGraph.cycleGraph 4` is
positive semidefinite. -/
theorem posSemidef_extractClique_c4Counterexample {C : Finset (Fin 4)}
    (hcl : (SimpleGraph.cycleGraph 4).IsClique (C : Set (Fin 4))) :
    (extractClique C c4Counterexample).PosSemidef := by
  have h02 : ¬ (0 ∈ C ∧ 2 ∈ C) := fun ⟨h0, h2⟩ ↦ by
    have hadj := hcl h0 h2 (by decide)
    exact (by decide : ¬ (SimpleGraph.cycleGraph 4).Adj 0 2) hadj
  have h13 : ¬ (1 ∈ C ∧ 3 ∈ C) := fun ⟨h1, h3⟩ ↦ by
    have hadj := hcl h1 h3 (by decide)
    exact (by decide : ¬ (SimpleGraph.cycleGraph 4).Adj 1 3) hadj
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext ⟨i, hi⟩ ⟨j, hj⟩
    fin_cases i <;> fin_cases j <;> simp [extractClique_apply, c4Counterexample]
  · let y : Fin 4 → ℝ := fun i ↦ if hi : i ∈ C then x ⟨i, hi⟩ else 0
    have hy : star x ⬝ᵥ (extractClique C c4Counterexample) *ᵥ x =
        ∑ i : Fin 4, ∑ j : Fin 4, y i * c4Counterexample i j * y j := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
      have h1 : ∀ i : C, (∑ j : C, x i * extractClique C c4Counterexample i j * x j) =
          ∑ j : Fin 4, y i.1 * c4Counterexample i.1 j * y j := by
        intro i
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ C)]
        have h0 : (∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ C),
            y i.1 * c4Counterexample i.1 j * y j) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by simp [y, (Finset.mem_filter.mp hj).2]
        rw [h0, add_zero]
        refine Finset.sum_bij (fun j _ ↦ j.1) (fun j _ ↦ by simp [j.2])
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
          (fun j _ ↦ by simp [y, i.2, j.2, extractClique_apply, mul_assoc])
      have h2 : (∑ i : C, ∑ j : C, x i * (extractClique C c4Counterexample i j * x j)) =
          ∑ i : C, ∑ j : Fin 4, y i.1 * c4Counterexample i.1 j * y j :=
        Finset.sum_congr rfl fun i _ ↦ by
          simpa only [mul_assoc] using h1 i
      rw [h2, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ C)]
      have h0 : (∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ C),
          ∑ j : Fin 4, y i * c4Counterexample i j * y j) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ by
          simp [y, (Finset.mem_filter.mp hi).2]
      rw [h0, add_zero]
      refine Finset.sum_bij (fun i _ ↦ i.1) (fun i _ ↦ by simp [i.2])
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hy, Fin.sum_univ_four]
    simp only [Fin.sum_univ_four, c4Counterexample, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    by_cases h2 : 2 ∈ C
    · have h0 : 0 ∉ C := fun h0 ↦ h02 ⟨h0, h2⟩
      have hy0 : y 0 = 0 := by simp [y, h0]
      by_cases h3 : 3 ∈ C
      · have h1 : 1 ∉ C := fun h1 ↦ h13 ⟨h1, h3⟩
        have hy1 : y 1 = 0 := by simp [y, h1]
        rw [hy0, hy1]
        nlinarith [sq_nonneg (y 2 - y 3)]
      · have hy3 : y 3 = 0 := by simp [y, h3]
        rw [hy0, hy3]
        nlinarith [sq_nonneg (y 1 + y 2)]
    · have hy2 : y 2 = 0 := by simp [y, h2]
      rw [hy2]
      by_cases h3 : 3 ∈ C
      · have h1 : 1 ∉ C := fun h1 ↦ h13 ⟨h1, h3⟩
        have hy1 : y 1 = 0 := by simp [y, h1]
        rw [hy1]
        nlinarith [sq_nonneg (y 0 + y 3)]
      · have hy3 : y 3 = 0 := by simp [y, h3]
        rw [hy3]
        nlinarith [sq_nonneg (y 0 + y 1)]

/-- Every maximal-clique principal submatrix of `c4Counterexample` on `SimpleGraph.cycleGraph 4`
is positive semidefinite. -/
theorem forall_maximalCliques_posSemidef_c4Counterexample :
    ∀ C ∈ (SimpleGraph.cycleGraph 4).maximalCliquesFinset,
      (extractClique C c4Counterexample).PosSemidef := fun _ hC ↦
  posSemidef_extractClique_c4Counterexample (SimpleGraph.isClique_of_mem_maximalCliquesFinset hC)

/-- `c4Counterexample` is NOT `cycleGraph 4`-PSD completable, witnessing that Grone's theorem
requires the chordality hypothesis `G.IsChordal` (as `¬ (SimpleGraph.cycleGraph 4).IsChordal`). -/
theorem not_isPsdCompletable_c4Counterexample :
    ¬ IsPsdCompletable (SimpleGraph.cycleGraph 4) c4Counterexample := by
  intro ⟨M, hM, hproj⟩
  have hM_entry : ∀ i j : Fin 4, i = j ∨ (SimpleGraph.cycleGraph 4).Adj i j →
      M i j = c4Counterexample i j := fun i j hij ↦ by
    have h := congrFun (congrFun hproj i) j
    simpa [projGraph_apply, hij] using h
  have hM00 : M 0 0 = 1 := hM_entry 0 0 (Or.inl rfl)
  have hM11 : M 1 1 = 1 := hM_entry 1 1 (Or.inl rfl)
  have hM22 : M 2 2 = 1 := hM_entry 2 2 (Or.inl rfl)
  have hM33 : M 3 3 = 1 := hM_entry 3 3 (Or.inl rfl)
  have hM01 : M 0 1 = 1 := hM_entry 0 1 (Or.inr (by decide))
  have hM12 : M 1 2 = 1 := hM_entry 1 2 (Or.inr (by decide))
  have hM23 : M 2 3 = -1 := hM_entry 2 3 (Or.inr (by decide))
  have hM03 : M 0 3 = 1 := hM_entry 0 3 (Or.inr (by decide))
  have hsym : ∀ i j : Fin 4, M j i = M i j := fun i j ↦ by
    have h := congrFun (congrFun hM.isHermitian.eq j) i
    simpa [Matrix.conjTranspose_apply] using h.symm
  have h1 : M 0 2 = 1 := by
    have hq := hM.dotProduct_mulVec_nonneg ![1, -1, -(M 0 2 - 1), 0]
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hM00, hM11, hM22, hM01, hM12, hsym 0 1, hsym 0 2, hsym 1 2] at hq
    nlinarith [sq_nonneg (M 0 2 - 1)]
  have h2 : M 0 2 = -1 := by
    have hq := hM.dotProduct_mulVec_nonneg ![-(M 0 2 + 1), 0, 1, 1]
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hM00, hM22, hM33, hM23, hM03, hsym 0 2, hsym 0 3, hsym 2 3] at hq
    nlinarith [sq_nonneg (M 0 2 + 1)]
  linarith

end Cycle4Counterexample

end PaperLib.Matrix
