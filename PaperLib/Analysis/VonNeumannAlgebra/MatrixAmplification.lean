module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import PaperLib.Topology.LocallyCompactGroupLie.MeasurableBundle
public import TauCeti.Analysis.InnerProductSpace.HilbertSum
public import TauCeti.Analysis.VonNeumannAlgebra.Lattice

/-!
# Arbitrary-Index Matrix Amplifications of Von Neumann Algebras

This module develops arbitrary-index matrix amplifications $A \bar{\otimes} \mathcal{B}(\ell^2(I))$
on $\ell^2(I, K)$ for concrete von Neumann algebras $A \subseteq \mathcal{B}(K)$ over
$\mathbb{C}$, generalizing countable $\ell^2(\mathbb{N}, K)$ matrix amplifications to arbitrary
index universes under standard Lean axioms.

## Main declarations

- `VonNeumannAlgebra.indexedMatrixVNAIncl`, `VonNeumannAlgebra.indexedMatrixVNACoord`,
  `VonNeumannAlgebra.indexedMatrixVNAEntry`, `VonNeumannAlgebra.indexedMatrixVNAUnit`: coordinate
  inclusions, coordinate projections, operator matrix entries, and scalar matrix units on
  $\ell^2(I, K)$.
- `VonNeumannAlgebra.indexedMatrixVNA`, `VonNeumannAlgebra.mem_indexedMatrixVNA_iff`,
  `VonNeumannAlgebra.nontrivial_indexedMatrixVNA`: the matrix amplification von Neumann algebra
  $A \bar{\otimes} \mathcal{B}(\ell^2(I))$ for any index type `I : Type*`.
- `VonNeumannAlgebra.indexedMatrixVNAFinStarAlgEquiv`: canonical unital `⋆`-isomorphism
  `indexedMatrixVNA (Fin n) A ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) A`.
- `VonNeumannAlgebra.isTypeI_indexedMatrixVNA`: preservation of Murray–von Neumann Type I under
  arbitrary-index matrix amplification of commutative von Neumann algebras.
- `VonNeumannAlgebra.exists_mem_and_notMem_indexedMatrixVNA_bot`,
  `VonNeumannAlgebra.not_isMulComm_indexedMatrixVNA_fin_two`: non-vacuity and non-commutativity
  sharpness witnesses on `Fin 2`.

## Source correspondence

- J. Dixmier, *Von Neumann Algebras*, North-Holland, 1981, Part I, Ch. 1–2.
- M. Takesaki, *Theory of Operator Algebras I*, Springer, 1979, Ch. IV.
-/

public section

open scoped ENNReal InnerProductSpace

namespace VonNeumannAlgebra

section IndexedMatrixCoordinates

variable {I : Type*} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The `i`-th isometric coordinate inclusion $K \hookrightarrow \ell^2(I, K)$. -/
@[expose] noncomputable def indexedMatrixVNAIncl (i : I) : K →L[ℂ] lp (fun _ : I ↦ K) 2 :=
  let _ := Classical.decEq I
  lp.singleContinuousLinearMap ℂ (fun _ : I ↦ K) 2 i

theorem indexedMatrixVNAIncl_def (i : I) :
    indexedMatrixVNAIncl (I := I) (K := K) i =
      let _ := Classical.decEq I
      lp.singleContinuousLinearMap ℂ (fun _ : I ↦ K) 2 i := rfl

@[simp] theorem indexedMatrixVNAIncl_apply (i : I) (x : K) :
    indexedMatrixVNAIncl i x =
      let _ := Classical.decEq I
      lp.single 2 i x := rfl

theorem indexedMatrixVNAIncl_apply_self (i : I) (x : K) :
    indexedMatrixVNAIncl i x i = x := by
  classical
  simp [indexedMatrixVNAIncl_apply]

theorem indexedMatrixVNAIncl_apply_ne {i j : I} (hij : j ≠ i) (x : K) :
    indexedMatrixVNAIncl i x j = 0 := by
  classical
  simp [indexedMatrixVNAIncl_apply, Pi.single_eq_of_ne hij]

/-- Each coordinate inclusion `indexedMatrixVNAIncl i` is an isometry. -/
theorem isometry_indexedMatrixVNAIncl (i : I) :
    Isometry (indexedMatrixVNAIncl (I := I) (K := K) i) := by
  classical
  exact lp.isometry_single (E := fun _ : I ↦ K) (p := 2) i

/-- Each coordinate inclusion preserves vector norms. -/
theorem norm_indexedMatrixVNAIncl_apply (i : I) (x : K) : ‖indexedMatrixVNAIncl i x‖ = ‖x‖ := by
  classical
  exact lp.norm_single (E := fun _ : I ↦ K) (p := 2) (by norm_num) i x

/-- Each coordinate inclusion has operator norm at most `1`. -/
theorem norm_indexedMatrixVNAIncl_le (i : I) : ‖indexedMatrixVNAIncl (I := I) (K := K) i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, norm_indexedMatrixVNAIncl_apply]

/-- Inner product of a coordinate-included vector with an arbitrary vector in $\ell^2(I, K)$. -/
theorem inner_indexedMatrixVNAIncl_left (i : I) (x : K) (ξ : lp (fun _ : I ↦ K) 2) :
    ⟪indexedMatrixVNAIncl i x, ξ⟫_ℂ = ⟪x, ξ i⟫_ℂ := by
  classical
  exact lp.inner_single_left (𝕜 := ℂ) i x ξ

/-- Inner product of an arbitrary vector in $\ell^2(I, K)$ with a coordinate-included vector. -/
theorem inner_indexedMatrixVNAIncl_right (i : I) (x : K) (ξ : lp (fun _ : I ↦ K) 2) :
    ⟪ξ, indexedMatrixVNAIncl i x⟫_ℂ = ⟪ξ i, x⟫_ℂ := by
  classical
  exact lp.inner_single_right (𝕜 := ℂ) i x ξ

/-- Every vector in $\ell^2(I, K)$ is the unconditionally convergent sum of its coordinate
embeddings. -/
theorem hasSum_indexedMatrixVNAIncl (ξ : lp (fun _ : I ↦ K) 2) :
    HasSum (fun i : I ↦ indexedMatrixVNAIncl i (ξ i)) ξ := by
  classical
  exact lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ξ

/-- The `i`-th coordinate projection $\ell^2(I, K) \to K$. -/
@[expose] noncomputable def indexedMatrixVNACoord (i : I) : lp (fun _ : I ↦ K) 2 →L[ℂ] K :=
  lp.evalCLM ℂ (fun _ : I ↦ K) 2 i

theorem indexedMatrixVNACoord_def (i : I) :
    indexedMatrixVNACoord (I := I) (K := K) i = lp.evalCLM ℂ (fun _ : I ↦ K) 2 i := rfl

@[simp] theorem indexedMatrixVNACoord_apply (i : I) (ξ : lp (fun _ : I ↦ K) 2) :
    indexedMatrixVNACoord i ξ = ξ i := rfl

/-- Each coordinate projection has operator norm at most `1`. -/
theorem norm_indexedMatrixVNACoord_le (i : I) : ‖indexedMatrixVNACoord (I := I) (K := K) i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by
    simpa only [indexedMatrixVNACoord_apply, one_mul] using
      lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) ξ i

/-- Coordinate evaluation of a coordinate-included vector gives the Kronecker delta. -/
theorem indexedMatrixVNACoord_indexedMatrixVNAIncl_apply [DecidableEq I] (i j : I) (x : K) :
    indexedMatrixVNACoord i (indexedMatrixVNAIncl j x) = if i = j then x else 0 := by
  classical
  by_cases h : i = j
  · subst h; simp [indexedMatrixVNAIncl_apply]
  · simp [indexedMatrixVNAIncl_apply, h]

/-- Composition of a coordinate projection with a coordinate inclusion. -/
theorem indexedMatrixVNACoord_comp_indexedMatrixVNAIncl [DecidableEq I] (i j : I) :
    indexedMatrixVNACoord (I := I) (K := K) i ∘L indexedMatrixVNAIncl j =
      if i = j then 1 else 0 := by ext x; by_cases h : i = j <;> simp [h]

section Complete
variable [CompleteSpace K]

@[simp] theorem adjoint_indexedMatrixVNAIncl (i : I) :
    (indexedMatrixVNAIncl (I := I) (K := K) i).adjoint = indexedMatrixVNACoord i := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro ξ x
  rw [indexedMatrixVNACoord_apply, inner_indexedMatrixVNAIncl_right]

@[simp] theorem adjoint_indexedMatrixVNACoord (i : I) :
    (indexedMatrixVNACoord (I := I) (K := K) i).adjoint = indexedMatrixVNAIncl i := by
  rw [← adjoint_indexedMatrixVNAIncl, ContinuousLinearMap.adjoint_adjoint]

end Complete
end IndexedMatrixCoordinates

section IndexedMatrixEntries

variable {I : Type*} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The `(i, j)` matrix entry $P_i T \iota_j \in \mathcal{B}(K)$ of a bounded operator
`T : lp (fun _ : I ↦ K) 2 →L[ℂ] lp (fun _ : I ↦ K) 2`. -/
@[expose] noncomputable def indexedMatrixVNAEntry
    (T : lp (fun _ : I ↦ K) 2 →L[ℂ] lp (fun _ : I ↦ K) 2) (i j : I) : K →L[ℂ] K :=
  indexedMatrixVNACoord i ∘L T ∘L indexedMatrixVNAIncl j

theorem indexedMatrixVNAEntry_def
    (T : lp (fun _ : I ↦ K) 2 →L[ℂ] lp (fun _ : I ↦ K) 2) (i j : I) :
    indexedMatrixVNAEntry T i j = indexedMatrixVNACoord i ∘L T ∘L indexedMatrixVNAIncl j := rfl

@[simp] theorem indexedMatrixVNAEntry_apply
    (T : lp (fun _ : I ↦ K) 2 →L[ℂ] lp (fun _ : I ↦ K) 2) (i j : I) (x : K) :
    indexedMatrixVNAEntry T i j x = T (indexedMatrixVNAIncl j x) i := rfl

@[simp] theorem indexedMatrixVNAEntry_zero (i j : I) :
    indexedMatrixVNAEntry (0 : lp (fun _ : I ↦ K) 2 →L[ℂ] lp (fun _ : I ↦ K) 2) i j = 0 := by
  ext x; simp

/-- The matrix entries of the identity operator form the Kronecker delta. -/
theorem indexedMatrixVNAEntry_one [DecidableEq I] (i j : I) :
    indexedMatrixVNAEntry (1 : lp (fun _ : I ↦ K) 2 →L[ℂ] lp (fun _ : I ↦ K) 2) i j =
      if i = j then 1 else 0 := by ext x; by_cases h : i = j <;> simp [h]

@[simp] theorem indexedMatrixVNAEntry_add
    (A B : lp (fun _ : I ↦ K) 2 →L[ℂ] lp (fun _ : I ↦ K) 2) (i j : I) :
    indexedMatrixVNAEntry (A + B) i j =
      indexedMatrixVNAEntry A i j + indexedMatrixVNAEntry B i j := by ext x; simp

@[simp] theorem indexedMatrixVNAEntry_sub
    (A B : lp (fun _ : I ↦ K) 2 →L[ℂ] lp (fun _ : I ↦ K) 2) (i j : I) :
    indexedMatrixVNAEntry (A - B) i j =
      indexedMatrixVNAEntry A i j - indexedMatrixVNAEntry B i j := by ext x; simp

@[simp] theorem indexedMatrixVNAEntry_smul (c : ℂ)
    (A : lp (fun _ : I ↦ K) 2 →L[ℂ] lp (fun _ : I ↦ K) 2) (i j : I) :
    indexedMatrixVNAEntry (c • A) i j = c • indexedMatrixVNAEntry A i j := by ext x; simp

/-- Every matrix entry has operator norm bounded by the operator norm of `T`. -/
theorem norm_indexedMatrixVNAEntry_le
    (T : lp (fun _ : I ↦ K) 2 →L[ℂ] lp (fun _ : I ↦ K) 2) (i j : I) :
    ‖indexedMatrixVNAEntry T i j‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x ↦ ?_
  calc ‖indexedMatrixVNAEntry T i j x‖ = ‖T (indexedMatrixVNAIncl j x) i‖ := rfl
    _ ≤ ‖T (indexedMatrixVNAIncl j x)‖ :=
        lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) _ i
    _ ≤ ‖T‖ * ‖indexedMatrixVNAIncl j x‖ := T.le_opNorm _
    _ = ‖T‖ * ‖x‖ := by rw [norm_indexedMatrixVNAIncl_apply]

/-- Two bounded operators on $\ell^2(I, K)$ with identical matrix entries are equal. -/
theorem ext_indexedMatrixVNAEntry {A B : lp (fun _ : I ↦ K) 2 →L[ℂ] lp (fun _ : I ↦ K) 2}
    (h : ∀ i j : I, indexedMatrixVNAEntry A i j = indexedMatrixVNAEntry B i j) : A = B := by
  classical
  refine lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) fun j ↦ ?_
  ext x i; exact DFunLike.congr_fun (h i j) x

/-- The matrix entries of `lp.ampliation I 2 S` are `S` on the diagonal and `0` off the
diagonal. -/
theorem indexedMatrixVNAEntry_ampliation [DecidableEq I] (S : K →L[ℂ] K) (i j : I) :
    indexedMatrixVNAEntry (lp.ampliation I 2 S) i j = if i = j then S else 0 := by
  ext x; by_cases h : i = j
  · subst h; simp [indexedMatrixVNAIncl_apply]
  · simp [indexedMatrixVNAIncl_apply, h]

/-- `T` commutes with `lp.ampliation I 2 B` iff every matrix entry of `T` commutes with `B`. -/
theorem commute_indexedMatrixVNA_ampliation_iff
    (T : lp (fun _ : I ↦ K) 2 →L[ℂ] lp (fun _ : I ↦ K) 2) (B : K →L[ℂ] K) :
    T * lp.ampliation I 2 B = lp.ampliation I 2 B * T ↔
      ∀ i j : I, indexedMatrixVNAEntry T i j * B = B * indexedMatrixVNAEntry T i j := by
  classical
  refine ⟨fun h i j ↦ ?_, fun h ↦ ext_indexedMatrixVNAEntry fun i j ↦ ?_⟩
  · ext x
    have h1 := congrArg (fun A : lp (fun _ : I ↦ K) 2 →L[ℂ] lp (fun _ : I ↦ K) 2 ↦
      indexedMatrixVNAEntry A i j x) h
    have hamp : lp.ampliation I 2 B (indexedMatrixVNAIncl j x) =
        indexedMatrixVNAIncl j (B x) := by ext r; simp [indexedMatrixVNAIncl_apply]
    simpa only [indexedMatrixVNAEntry_apply, mul_apply_eq_comp, hamp,
      lp.ampliation_apply_apply] using h1
  · ext x
    have hamp : lp.ampliation I 2 B (indexedMatrixVNAIncl j x) =
        indexedMatrixVNAIncl j (B x) := by ext r; simp [indexedMatrixVNAIncl_apply]
    simp only [indexedMatrixVNAEntry_apply, mul_apply_eq_comp, hamp, lp.ampliation_apply_apply]
    exact DFunLike.congr_fun (h i j) x

section Complete
variable [CompleteSpace K]

@[simp] theorem indexedMatrixVNAEntry_star
    (T : lp (fun _ : I ↦ K) 2 →L[ℂ] lp (fun _ : I ↦ K) 2) (i j : I) :
    indexedMatrixVNAEntry (star T) i j = star (indexedMatrixVNAEntry T j i) := by
  simp only [indexedMatrixVNAEntry_def, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_comp, adjoint_indexedMatrixVNAIncl, adjoint_indexedMatrixVNACoord,
    ContinuousLinearMap.comp_assoc]

/-- Weak matrix multiplication series for bounded operators on $\ell^2(I, K)$. -/
theorem hasSum_inner_indexedMatrixVNAEntry_mul
    (S T : lp (fun _ : I ↦ K) 2 →L[ℂ] lp (fun _ : I ↦ K) 2) (i j : I) (x y : K) :
    HasSum (fun k : I ↦ ⟪y, (indexedMatrixVNAEntry S i k * indexedMatrixVNAEntry T k j) x⟫_ℂ)
      ⟪y, indexedMatrixVNAEntry (S * T) i j x⟫_ℂ := by
  have hinner := lp.hasSum_inner (𝕜 := ℂ)
    ((star S) (indexedMatrixVNAIncl i y)) (T (indexedMatrixVNAIncl j x))
  have hEq : ⟪(star S) (indexedMatrixVNAIncl i y), T (indexedMatrixVNAIncl j x)⟫_ℂ =
      ⟪y, indexedMatrixVNAEntry (S * T) i j x⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      inner_indexedMatrixVNAIncl_left]; rfl
  rw [hEq] at hinner
  refine hinner.congr_fun fun k ↦ ?_
  symm; change ⟪indexedMatrixVNAEntry (star S) k i y, indexedMatrixVNAEntry T k j x⟫_ℂ = _
  rw [indexedMatrixVNAEntry_star, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]; rfl

/-- Diagonal weak series expansion for `star C * C` in terms of the column entries of `C`. -/
theorem hasSum_inner_indexedMatrixVNAEntry_star_mul_self
    (C : lp (fun _ : I ↦ K) 2 →L[ℂ] lp (fun _ : I ↦ K) 2) (j : I) (x : K) :
    HasSum (fun k : I ↦
        ⟪x, (star (indexedMatrixVNAEntry C k j) * indexedMatrixVNAEntry C k j) x⟫_ℂ)
      ⟪x, indexedMatrixVNAEntry (star C * C) j j x⟫_ℂ := by
  simpa only [indexedMatrixVNAEntry_star] using
    hasSum_inner_indexedMatrixVNAEntry_mul (star C) C j j x x

end Complete
end IndexedMatrixEntries

section IndexedMatrixUnits

variable {I : Type*} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The scalar matrix unit $e_{i,j} = \iota_i \circ P_j$ on $\ell^2(I, K)$. -/
@[expose] noncomputable def indexedMatrixVNAUnit (i j : I) :
    lp (fun _ : I ↦ K) 2 →L[ℂ] lp (fun _ : I ↦ K) 2 :=
  indexedMatrixVNAIncl i ∘L indexedMatrixVNACoord j

theorem indexedMatrixVNAUnit_def (i j : I) :
    indexedMatrixVNAUnit (I := I) (K := K) i j =
      indexedMatrixVNAIncl i ∘L indexedMatrixVNACoord j := rfl

@[simp] theorem indexedMatrixVNAUnit_apply (i j : I) (ξ : lp (fun _ : I ↦ K) 2) :
    indexedMatrixVNAUnit i j ξ = indexedMatrixVNAIncl i (ξ j) := rfl

/-- The `(i, j)` matrix entry of `indexedMatrixVNAUnit p q` is `1` when `(i, j) = (p, q)` and `0`
otherwise. -/
theorem indexedMatrixVNAEntry_indexedMatrixVNAUnit [DecidableEq I] (p q i j : I) :
    indexedMatrixVNAEntry (indexedMatrixVNAUnit (I := I) (K := K) p q) i j =
      if i = p ∧ j = q then 1 else 0 := by
  ext x; by_cases hj : j = q
  · subst hj; by_cases hi : i = p <;> simp [indexedMatrixVNAIncl_apply, hi, Pi.single_eq_of_ne]
  · simp [indexedMatrixVNAIncl_apply, hj, eq_comm]

/-- Multiplication rule for scalar matrix units on $\ell^2(I, K)$. -/
theorem indexedMatrixVNAUnit_mul [DecidableEq I] (i j p q : I) :
    indexedMatrixVNAUnit (I := I) (K := K) i j * indexedMatrixVNAUnit p q =
      if j = p then indexedMatrixVNAUnit i q else 0 := by
  ext ξ r; by_cases hjp : j = p <;> simp [indexedMatrixVNAIncl_apply, hjp, Pi.single_eq_of_ne]

/-- Matrix entries of right multiplication by a scalar matrix unit. -/
theorem indexedMatrixVNAEntry_mul_indexedMatrixVNAUnit [DecidableEq I]
    (T : lp (fun _ : I ↦ K) 2 →L[ℂ] lp (fun _ : I ↦ K) 2) (p q i j : I) :
    indexedMatrixVNAEntry (T * indexedMatrixVNAUnit p q) i j =
      if j = q then indexedMatrixVNAEntry T i p else 0 := by
  ext x; by_cases hj : j = q <;> simp [indexedMatrixVNAIncl_apply, hj]

/-- Matrix entries of left multiplication by a scalar matrix unit. -/
theorem indexedMatrixVNAEntry_indexedMatrixVNAUnit_mul [DecidableEq I] (p q : I)
    (T : lp (fun _ : I ↦ K) 2 →L[ℂ] lp (fun _ : I ↦ K) 2) (i j : I) :
    indexedMatrixVNAEntry (indexedMatrixVNAUnit p q * T) i j =
      if i = p then indexedMatrixVNAEntry T q j else 0 := by
  ext x; by_cases hi : i = p <;> simp [indexedMatrixVNAIncl_apply, hi, Pi.single_eq_of_ne]

section Complete
variable [CompleteSpace K]

@[simp] theorem indexedMatrixVNAUnit_star (i j : I) :
    star (indexedMatrixVNAUnit (I := I) (K := K) i j) = indexedMatrixVNAUnit j i := by
  simp only [indexedMatrixVNAUnit_def, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_comp, adjoint_indexedMatrixVNAIncl, adjoint_indexedMatrixVNACoord]

end Complete
end IndexedMatrixUnits

section IndexedMatrixVNA

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private lemma centralizer_indexedDiag_set (I : Type*) (A : VonNeumannAlgebra K) :
    ({T : lp (fun _ : I ↦ K) 2 →L[ℂ] lp (fun _ : I ↦ K) 2 |
        ∃ a ∈ A, T = lp.ampliation I 2 a}).centralizer =
      {T : lp (fun _ : I ↦ K) 2 →L[ℂ] lp (fun _ : I ↦ K) 2 |
        ∀ i j : I, indexedMatrixVNAEntry T i j ∈ A.commutant} := by
  ext T; simp only [Set.mem_centralizer_iff, Set.mem_ofPred_eq]
  refine ⟨fun h i j ↦ mem_commutant_iff.mpr fun a ha ↦ ?_, ?_⟩
  · exact ((commute_indexedMatrixVNA_ampliation_iff T a).mp
      (h (lp.ampliation I 2 a) ⟨a, ha, rfl⟩).symm i j).symm
  · rintro h _ ⟨a, ha, rfl⟩
    exact ((commute_indexedMatrixVNA_ampliation_iff T a).mpr fun i j ↦
      (mem_commutant_iff.mp (h i j) a ha).symm).symm

private lemma centralizer_indexedMatrix_set (I : Type*) (A : VonNeumannAlgebra K) :
    ({T : lp (fun _ : I ↦ K) 2 →L[ℂ] lp (fun _ : I ↦ K) 2 |
        ∀ i j : I, indexedMatrixVNAEntry T i j ∈ A}).centralizer =
      {T : lp (fun _ : I ↦ K) 2 →L[ℂ] lp (fun _ : I ↦ K) 2 |
        ∃ a ∈ A.commutant, T = lp.ampliation I 2 a} := by
  classical
  ext T; simp only [Set.mem_centralizer_iff, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases isEmpty_or_nonempty I with hI | ⟨⟨i₀⟩⟩
    · refine ⟨0, A.commutant.zero_mem, ext_indexedMatrixVNAEntry fun i ↦ hI.elim i⟩
    · have hE_mem (p q i j : I) :
          indexedMatrixVNAEntry (indexedMatrixVNAUnit (I := I) (K := K) p q) i j ∈ A := by
        rw [indexedMatrixVNAEntry_indexedMatrixVNAUnit]
        split_ifs <;> [exact A.one_mem; exact A.zero_mem]
      have hcommE (p q i j : I) :
          (if i = p then indexedMatrixVNAEntry T q j else 0) =
            if j = q then indexedMatrixVNAEntry T i p else 0 := by
        have h1 := congrArg (fun S ↦ indexedMatrixVNAEntry S i j)
          (h (indexedMatrixVNAUnit p q) (hE_mem p q))
        rw [indexedMatrixVNAEntry_indexedMatrixVNAUnit_mul,
          indexedMatrixVNAEntry_mul_indexedMatrixVNAUnit] at h1
        exact h1
      let a : K →L[ℂ] K := indexedMatrixVNAEntry T i₀ i₀
      have hT_eq : T = lp.ampliation I 2 a := ext_indexedMatrixVNAEntry fun i j ↦ by
        rw [indexedMatrixVNAEntry_ampliation]
        by_cases hij : i = j
        · subst hij; simpa [a] using (hcommE i i₀ i i₀).symm
        · simpa [hij, eq_comm] using hcommE i i i j
      refine ⟨a, mem_commutant_iff.mpr fun b hb ↦ ?_, hT_eq⟩
      have hdiag (i j : I) : indexedMatrixVNAEntry (lp.ampliation I 2 b) i j ∈ A := by
        rw [indexedMatrixVNAEntry_ampliation]; split_ifs <;> [exact hb; exact A.zero_mem]
      have hc := h (lp.ampliation I 2 b) hdiag; rw [hT_eq] at hc
      simpa [indexedMatrixVNAEntry_ampliation] using
        (commute_indexedMatrixVNA_ampliation_iff (lp.ampliation I 2 a) b).mp hc.symm i₀ i₀ |>.symm
  · rintro ⟨a, ha, rfl⟩ S hS
    exact (commute_indexedMatrixVNA_ampliation_iff S a).mpr fun i j ↦
      mem_commutant_iff.mp ha _ (hS i j)

/-- The arbitrary-index matrix amplification von Neumann algebra
$A \bar{\otimes} \mathcal{B}(\ell^2(I))$ on $\ell^2(I, K)$, consisting of bounded operators whose
`I × I` matrix entries all lie in `A`. -/
noncomputable def indexedMatrixVNA (I : Type*) (A : VonNeumannAlgebra K) :
    VonNeumannAlgebra (lp (fun _ : I ↦ K) 2) where
  toStarSubalgebra :=
    { carrier := {T : lp (fun _ : I ↦ K) 2 →L[ℂ] lp (fun _ : I ↦ K) 2 |
        ∀ i j : I, indexedMatrixVNAEntry T i j ∈ A}
      mul_mem' := fun {S T} hS hT i j ↦ by
        rw [← A.commutant_commutant, mem_commutant_iff]
        intro B hB; ext x; apply ext_inner_left ℂ; intro y
        have h1' : HasSum (fun k : I ↦
            ⟪(star B) y, (indexedMatrixVNAEntry S i k * indexedMatrixVNAEntry T k j) x⟫_ℂ)
            ⟪y, (B * indexedMatrixVNAEntry (S * T) i j) x⟫_ℂ := by
          simpa [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
            mul_apply_eq_comp] using
            hasSum_inner_indexedMatrixVNAEntry_mul S T i j x ((star B) y)
        have h2' : HasSum (fun k : I ↦
            ⟪(star B) y, (indexedMatrixVNAEntry S i k * indexedMatrixVNAEntry T k j) x⟫_ℂ)
            ⟪y, (indexedMatrixVNAEntry (S * T) i j * B) x⟫_ℂ := by
          refine (hasSum_inner_indexedMatrixVNAEntry_mul S T i j (B x) y).congr_fun fun k ↦ ?_
          have hcomm := (mem_commutant_iff.mp hB _ (mul_mem (hS i k) (hT k j))).symm
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
          simpa [mul_apply_eq_comp] using congrArg (fun C : K →L[ℂ] K ↦ ⟪y, C x⟫_ℂ) hcomm
        exact h1'.unique h2'
      one_mem' := fun i j ↦ by
        classical
        rw [indexedMatrixVNAEntry_one]; split_ifs <;> [exact A.one_mem; exact A.zero_mem]
      add_mem' := fun {S T} hS hT i j ↦ by
        rw [indexedMatrixVNAEntry_add]; exact add_mem (hS i j) (hT i j)
      zero_mem' := fun i j ↦ by rw [indexedMatrixVNAEntry_zero]; exact A.zero_mem
      algebraMap_mem' := fun c i j ↦ by
        classical
        rw [Algebra.algebraMap_eq_smul_one, indexedMatrixVNAEntry_smul, indexedMatrixVNAEntry_one]
        split_ifs
        · simpa [Algebra.algebraMap_eq_smul_one] using A.algebraMap_mem c
        · simp
      star_mem' := fun {T} hT i j ↦ by rw [indexedMatrixVNAEntry_star]; exact star_mem (hT j i) }
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer
      {T : lp (fun _ : I ↦ K) 2 →L[ℂ] lp (fun _ : I ↦ K) 2 |
        ∀ i j : I, indexedMatrixVNAEntry T i j ∈ A}) = _
    rw [centralizer_indexedMatrix_set I A, centralizer_indexedDiag_set I A.commutant,
      A.commutant_commutant]

@[simp, grind =] theorem mem_indexedMatrixVNA_iff {I : Type*} {A : VonNeumannAlgebra K}
    {T : lp (fun _ : I ↦ K) 2 →L[ℂ] lp (fun _ : I ↦ K) 2} :
    T ∈ indexedMatrixVNA I A ↔ ∀ i j : I, indexedMatrixVNAEntry T i j ∈ A := Iff.rfl

/-- Every scalar matrix unit belongs to `indexedMatrixVNA I A`. -/
theorem indexedMatrixVNAUnit_mem_indexedMatrixVNA {I : Type*}
    (A : VonNeumannAlgebra K) (p q : I) :
    indexedMatrixVNAUnit (I := I) (K := K) p q ∈ indexedMatrixVNA I A := fun i j ↦ by
  classical
  rw [indexedMatrixVNAEntry_indexedMatrixVNAUnit]
  split_ifs <;> [exact A.one_mem; exact A.zero_mem]

/-- Every diagonal ampliation with entry in `A` belongs to `indexedMatrixVNA I A`. -/
theorem ampliation_mem_indexedMatrixVNA {I : Type*} {A : VonNeumannAlgebra K}
    {a : K →L[ℂ] K} (ha : a ∈ A) : lp.ampliation I 2 a ∈ indexedMatrixVNA I A := fun i j ↦ by
  classical
  rw [indexedMatrixVNAEntry_ampliation]
  split_ifs <;> [exact ha; exact A.zero_mem]

/-- When `A` is nontrivial and `I` is nonempty, `indexedMatrixVNA I A` is nontrivial. -/
theorem nontrivial_indexedMatrixVNA (I : Type*) [Nonempty I] (A : VonNeumannAlgebra K)
    [Nontrivial A] : Nontrivial (indexedMatrixVNA I A) := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  refine ⟨⟨0, 1, fun h01 ↦ ?_⟩⟩
  have h1 : indexedMatrixVNAEntry (1 : lp (fun _ : I ↦ K) 2 →L[ℂ] lp (fun _ : I ↦ K) 2) i₀ i₀ =
      1 := by ext x; simp
  have hEntry := congrArg (fun T : indexedMatrixVNA I A ↦ indexedMatrixVNAEntry T.1 i₀ i₀) h01
  change indexedMatrixVNAEntry 0 i₀ i₀ = indexedMatrixVNAEntry 1 i₀ i₀ at hEntry
  rw [indexedMatrixVNAEntry_zero, h1] at hEntry
  exact (zero_ne_one : (0 : A) ≠ 1) (Subtype.ext hEntry)

private noncomputable def finMatrixOp {n : ℕ} (M : Fin n → Fin n → K →L[ℂ] K) :
    lp (fun _ : Fin n ↦ K) 2 →L[ℂ] lp (fun _ : Fin n ↦ K) 2 :=
  ∑ i : Fin n, ∑ j : Fin n, indexedMatrixVNAIncl i ∘L M i j ∘L indexedMatrixVNACoord j

omit [CompleteSpace K] in
private lemma indexedMatrixVNAEntry_finMatrixOp {n : ℕ} (M : Fin n → Fin n → K →L[ℂ] K)
    (p q : Fin n) : indexedMatrixVNAEntry (finMatrixOp M) p q = M p q := by
  ext x
  simp only [finMatrixOp, indexedMatrixVNAEntry_apply, sum_apply,
    ContinuousLinearMap.comp_apply, indexedMatrixVNACoord_indexedMatrixVNAIncl_apply]
  rw [Finset.sum_comm, Finset.sum_eq_single q]
  · simp only [↓reduceIte, lp.coeFn_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single p]
    · exact indexedMatrixVNAIncl_apply_self p _
    · intro i _ hip; exact indexedMatrixVNAIncl_apply_ne (Ne.symm hip) _
    · intro hp; exact (hp (Finset.mem_univ p)).elim
  · intro j _ hjq; simp only [hjq, ↓reduceIte, map_zero, Finset.sum_const_zero]
  · intro hq; exact (hq (Finset.mem_univ q)).elim

omit [CompleteSpace K] in
private lemma finMatrixOp_indexedMatrixVNAEntry {n : ℕ}
    (T : lp (fun _ : Fin n ↦ K) 2 →L[ℂ] lp (fun _ : Fin n ↦ K) 2) :
    finMatrixOp (fun i j ↦ indexedMatrixVNAEntry T i j) = T :=
  ext_indexedMatrixVNAEntry fun p q ↦ indexedMatrixVNAEntry_finMatrixOp _ p q

omit [CompleteSpace K] in
private lemma indexedMatrixVNAEntry_mul_fin {n : ℕ}
    (S T : lp (fun _ : Fin n ↦ K) 2 →L[ℂ] lp (fun _ : Fin n ↦ K) 2) (i j : Fin n) :
    indexedMatrixVNAEntry (S * T) i j =
      ∑ k : Fin n, indexedMatrixVNAEntry S i k * indexedMatrixVNAEntry T k j := by
  ext x
  have hsum : (∑ k : Fin n, indexedMatrixVNAIncl k (T (indexedMatrixVNAIncl j x) k)) =
      T (indexedMatrixVNAIncl j x) :=
    (hasSum_fintype _).unique (hasSum_indexedMatrixVNAIncl (T (indexedMatrixVNAIncl j x)))
  simp only [indexedMatrixVNAEntry_apply, mul_apply_eq_comp, sum_apply]
  conv_lhs => rw [← hsum, map_sum, lp.coeFn_sum, Finset.sum_apply]

/-- Canonical unital `⋆`-algebra isomorphism
`indexedMatrixVNA (Fin n) A ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) A`. -/
noncomputable def indexedMatrixVNAFinStarAlgEquiv (n : ℕ) (A : VonNeumannAlgebra K) :
    indexedMatrixVNA (Fin n) A ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) A where
  toFun T := Matrix.of fun i j ↦
    ⟨indexedMatrixVNAEntry T.1 i j, mem_indexedMatrixVNA_iff.mp T.2 i j⟩
  invFun M := ⟨finMatrixOp fun i j ↦ (M i j : K →L[ℂ] K), fun i j ↦ by
    rw [indexedMatrixVNAEntry_finMatrixOp]; exact (M i j).2⟩
  left_inv T := Subtype.ext (finMatrixOp_indexedMatrixVNAEntry T.1)
  right_inv M := by
    ext i j x
    exact congrArg (fun C : K →L[ℂ] K ↦ C x)
      (indexedMatrixVNAEntry_finMatrixOp (fun r s ↦ (M r s : K →L[ℂ] K)) i j)
  map_mul' S T := by
    ext i j x
    simpa [Matrix.mul_apply] using
      congrArg (fun C : K →L[ℂ] K ↦ C x) (indexedMatrixVNAEntry_mul_fin S.1 T.1 i j)
  map_add' S T := by
    ext i j x; exact congrArg (fun C : K →L[ℂ] K ↦ C x) (indexedMatrixVNAEntry_add S.1 T.1 i j)
  map_smul' c T := by
    ext i j x; exact congrArg (fun C : K →L[ℂ] K ↦ C x) (indexedMatrixVNAEntry_smul c T.1 i j)
  map_star' T := by
    ext i j x; exact congrArg (fun C : K →L[ℂ] K ↦ C x) (indexedMatrixVNAEntry_star T.1 i j)

@[simp] theorem indexedMatrixVNAFinStarAlgEquiv_apply (n : ℕ) (A : VonNeumannAlgebra K)
    (T : indexedMatrixVNA (Fin n) A) (i j : Fin n) :
    indexedMatrixVNAFinStarAlgEquiv n A T i j =
      ⟨indexedMatrixVNAEntry T.1 i j, mem_indexedMatrixVNA_iff.mp T.2 i j⟩ := by
  rfl

@[simp] theorem indexedMatrixVNAFinStarAlgEquiv_symm_apply (n : ℕ) (A : VonNeumannAlgebra K)
    (M : Matrix (Fin n) (Fin n) A) (i j : Fin n) :
    indexedMatrixVNAEntry ((indexedMatrixVNAFinStarAlgEquiv n A).symm M :
      lp (fun _ : Fin n ↦ K) 2 →L[ℂ] lp (fun _ : Fin n ↦ K) 2) i j = (M i j : K →L[ℂ] K) :=
  indexedMatrixVNAEntry_finMatrixOp (fun r s ↦ (M r s : K →L[ℂ] K)) i j

/-- Arbitrary-index matrix amplification of a commutative von Neumann algebra is Murray–von
Neumann Type I. -/
theorem isTypeI_indexedMatrixVNA (I : Type*) {A : VonNeumannAlgebra K}
    (hcomm : ∀ x y : A, x * y = y * x) : (indexedMatrixVNA I A).IsTypeI := by
  classical
  intro z hz hzc
  have hex : ∃ i j : I, indexedMatrixVNAEntry z.1 i j ≠ 0 := by
    by_contra! hall
    exact hz (Subtype.ext (ext_indexedMatrixVNAEntry fun i j ↦ by simp [hall i j]))
  obtain ⟨i₀, j₀, hij₀⟩ := hex
  have hcommE (p q i j : I) :
      (if i = p then indexedMatrixVNAEntry z.1 q j else 0) =
        if j = q then indexedMatrixVNAEntry z.1 i p else 0 := by
    let E : indexedMatrixVNA I A :=
      ⟨indexedMatrixVNAUnit p q, indexedMatrixVNAUnit_mem_indexedMatrixVNA A p q⟩
    have h1 : indexedMatrixVNAEntry (z.1 * E.1) i j = indexedMatrixVNAEntry (E.1 * z.1) i j :=
      congrArg (fun S : indexedMatrixVNA I A ↦ indexedMatrixVNAEntry S.1 i j) (hzc.2 E)
    rw [indexedMatrixVNAEntry_mul_indexedMatrixVNAUnit,
      indexedMatrixVNAEntry_indexedMatrixVNAUnit_mul] at h1
    exact h1.symm
  have hdiag_eq (i : I) : indexedMatrixVNAEntry z.1 i i = indexedMatrixVNAEntry z.1 i₀ i₀ := by
    simpa using (hcommE i i₀ i i₀).symm
  have hoff_zero {i j : I} (hij : i ≠ j) : indexedMatrixVNAEntry z.1 i j = 0 := by
    simpa [hij, eq_comm] using hcommE i i i j
  have hi₀_eq_j₀ : i₀ = j₀ := by by_contra hij; exact hij₀ (hoff_zero hij)
  subst j₀
  let a : A := ⟨indexedMatrixVNAEntry z.1 i₀ i₀, mem_indexedMatrixVNA_iff.mp z.2 i₀ i₀⟩
  have hz_amp : z.1 = lp.ampliation I 2 a.1 := ext_indexedMatrixVNAEntry fun i j ↦ by
    rw [indexedMatrixVNAEntry_ampliation]
    by_cases hij : i = j
    · subst hij; simpa [a] using hdiag_eq i
    · simp [hij, hoff_zero hij]
  have ha_idem : a.1 * a.1 = a.1 := by
    have h1 : indexedMatrixVNAEntry (z.1 * z.1) i₀ i₀ = indexedMatrixVNAEntry z.1 i₀ i₀ :=
      congrArg (fun S ↦ indexedMatrixVNAEntry S i₀ i₀)
        (congrArg Subtype.val hzc.1.isIdempotentElem.eq)
    rw [hz_amp, ← lp.ampliation_mul] at h1
    simp_rw [indexedMatrixVNAEntry_ampliation] at h1
    simpa only [↓reduceIte] using h1
  have ha_sa : star a.1 = a.1 := by
    have h1 : indexedMatrixVNAEntry (star z.1) i₀ i₀ = indexedMatrixVNAEntry z.1 i₀ i₀ :=
      congrArg (fun S ↦ indexedMatrixVNAEntry S i₀ i₀)
        (congrArg Subtype.val (isStarProjection_iff'.mp hzc.1).2)
    rwa [indexedMatrixVNAEntry_star] at h1
  let p₀ : lp (fun _ : I ↦ K) 2 →L[ℂ] lp (fun _ : I ↦ K) 2 :=
    indexedMatrixVNAIncl i₀ ∘L a.1 ∘L indexedMatrixVNACoord i₀
  have hp₀_entry (i j : I) :
      indexedMatrixVNAEntry p₀ i j = if i = i₀ ∧ j = i₀ then a.1 else 0 := by
    ext x; by_cases hj : j = i₀
    · by_cases hi : i = i₀ <;> simp [p₀, indexedMatrixVNAIncl_apply, hi, hj]
    · simp [p₀, indexedMatrixVNAIncl_apply, hj, eq_comm]
  let p : indexedMatrixVNA I A := ⟨p₀, fun i j ↦ by
    rw [hp₀_entry]; split_ifs <;> [exact a.2; exact A.zero_mem]⟩
  have hp_ne : p ≠ 0 := fun hp0 ↦ hij₀ <| by
    have h1 : indexedMatrixVNAEntry p.1 i₀ i₀ = indexedMatrixVNAEntry (0 : _ →L[ℂ] _) i₀ i₀ :=
      congrArg (fun S : indexedMatrixVNA I A ↦ indexedMatrixVNAEntry S.1 i₀ i₀) hp0
    simp only [p, hp₀_entry, ↓reduceIte, and_self, indexedMatrixVNAEntry_zero] at h1
    exact h1
  have hsand (u v : K →L[ℂ] K) :
      (indexedMatrixVNAIncl i₀ ∘L u ∘L indexedMatrixVNACoord i₀) ∘L
        (indexedMatrixVNAIncl i₀ ∘L v ∘L indexedMatrixVNACoord i₀) =
      indexedMatrixVNAIncl i₀ ∘L (u * v) ∘L indexedMatrixVNACoord i₀ := by
    have hassoc : (indexedMatrixVNAIncl i₀ ∘L u ∘L indexedMatrixVNACoord i₀) ∘L
        (indexedMatrixVNAIncl i₀ ∘L v ∘L indexedMatrixVNACoord i₀) =
        indexedMatrixVNAIncl i₀ ∘L (u ∘L (indexedMatrixVNACoord i₀ ∘L indexedMatrixVNAIncl i₀) ∘L
          v) ∘L indexedMatrixVNACoord i₀ := by simp only [ContinuousLinearMap.comp_assoc]
    rw [hassoc, indexedMatrixVNACoord_comp_indexedMatrixVNAIncl]
    simp only [↓reduceIte]; rfl
  have hp_idem : p * p = p := Subtype.ext <| by change p₀ ∘L p₀ = p₀; rw [hsand, ha_idem]
  have hp_sa : star p = p := Subtype.ext <| by
    change star p₀ = p₀
    simp only [p₀, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      adjoint_indexedMatrixVNAIncl, adjoint_indexedMatrixVNACoord, ContinuousLinearMap.comp_assoc]
    change indexedMatrixVNAIncl i₀ ∘L star a.1 ∘L indexedMatrixVNACoord i₀ = _; rw [ha_sa]
  have hp_le : ProjLe p z := Subtype.ext <| by
    change p₀ * z.1 = p₀; rw [hz_amp]; ext ξ r; by_cases hr : r = i₀
    · subst hr
      simp only [p₀, mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
        indexedMatrixVNACoord_apply, lp.ampliation_apply_apply, indexedMatrixVNAIncl_apply,
        lp.coeFn_single, Pi.single_eq_same]
      exact congrArg (fun C : K →L[ℂ] K ↦ C (ξ r)) ha_idem
    · simp only [p₀, mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
        indexedMatrixVNAIncl_apply, lp.coeFn_single, Pi.single_eq_of_ne hr]
  have hp_corner (x : indexedMatrixVNA I A) :
      (p * x * p).1 = indexedMatrixVNAIncl i₀ ∘L
        (a.1 * indexedMatrixVNAEntry x.1 i₀ i₀ * a.1) ∘L indexedMatrixVNACoord i₀ := by
    change (p₀ * x.1) * p₀ = _; simp only [p₀, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_assoc]; rfl
  refine ⟨p, hp_ne, hp_le, isStarProjection_iff'.mpr ⟨hp_idem, hp_sa⟩, fun x y ↦ Subtype.ext ?_⟩
  change (p * x * p).1 * (p * y * p).1 = (p * y * p).1 * (p * x * p).1
  rw [hp_corner x, hp_corner y]
  let bx : A := ⟨a.1 * indexedMatrixVNAEntry x.1 i₀ i₀ * a.1,
    mul_mem (mul_mem a.2 (mem_indexedMatrixVNA_iff.mp x.2 i₀ i₀)) a.2⟩
  let by_ : A := ⟨a.1 * indexedMatrixVNAEntry y.1 i₀ i₀ * a.1,
    mul_mem (mul_mem a.2 (mem_indexedMatrixVNA_iff.mp y.2 i₀ i₀)) a.2⟩
  have hxy : bx.1 * by_.1 = by_.1 * bx.1 := congrArg Subtype.val (hcomm bx by_)
  change (indexedMatrixVNAIncl i₀ ∘L bx.1 ∘L indexedMatrixVNACoord i₀) ∘L
      (indexedMatrixVNAIncl i₀ ∘L by_.1 ∘L indexedMatrixVNACoord i₀) =
    (indexedMatrixVNAIncl i₀ ∘L by_.1 ∘L indexedMatrixVNACoord i₀) ∘L
      (indexedMatrixVNAIncl i₀ ∘L bx.1 ∘L indexedMatrixVNACoord i₀)
  rw [hsand, hsand, hxy]

end IndexedMatrixVNA

section Witnesses

/-- Non-vacuity and non-tautology witness on `Fin 2` over $\mathbb{C}^2$:
`indexedMatrixVNA (Fin 2) ⊥` contains the identity while excluding the diagonal ampliation of a
rank-one coordinate projection. -/
theorem exists_mem_and_notMem_indexedMatrixVNA_bot :
    ∃ T₁ T₂ : lp (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin 2)) 2 →L[ℂ]
        lp (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin 2)) 2,
      T₁ ∈ indexedMatrixVNA (Fin 2) (⊥ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) ∧
        T₂ ∉ indexedMatrixVNA (Fin 2) (⊥ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) := by
  let P₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) ∘L
      PiLp.proj 2 (fun _ : Fin 2 ↦ ℂ) 0
  refine ⟨1, lp.ampliation (Fin 2) 2 P₀,
    (indexedMatrixVNA (Fin 2) (⊥ : VonNeumannAlgebra _)).one_mem, fun hmem ↦ ?_⟩
  have hP₀ : P₀ ∈ (⊥ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) := by
    simpa [indexedMatrixVNAEntry_ampliation] using hmem 0 0
  obtain ⟨c, hc⟩ := VonNeumannAlgebra.mem_bot.mp hP₀
  have hc0 : c = 1 := by
    simpa [P₀, Algebra.algebraMap_eq_smul_one, PiLp.proj_apply, EuclideanSpace.single] using
      congrArg (fun A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
        A (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) 0) hc
  have hc1 : c = 0 := by
    simpa [P₀, Algebra.algebraMap_eq_smul_one, PiLp.proj_apply, EuclideanSpace.single] using
      congrArg (fun A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
        A (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) 1) hc
  exact one_ne_zero (hc0.symm.trans hc1)

/-- Sharpness witness for `isTypeI_indexedMatrixVNA`: while
`indexedMatrixVNA (Fin 2) (⊥ : VonNeumannAlgebra ℂ)` is Type I, it is non-commutative even though
`⊥ : VonNeumannAlgebra ℂ` is commutative. -/
theorem not_isMulComm_indexedMatrixVNA_fin_two :
    ¬ ∀ x y : indexedMatrixVNA (Fin 2) (⊥ : VonNeumannAlgebra ℂ), x * y = y * x := by
  intro hcomm
  let A : VonNeumannAlgebra ℂ := ⊥
  let e₀₁ : indexedMatrixVNA (Fin 2) A :=
    ⟨indexedMatrixVNAUnit 0 1, indexedMatrixVNAUnit_mem_indexedMatrixVNA A 0 1⟩
  let e₁₀ : indexedMatrixVNA (Fin 2) A :=
    ⟨indexedMatrixVNAUnit 1 0, indexedMatrixVNAUnit_mem_indexedMatrixVNA A 1 0⟩
  have h0 := congrArg (fun S : indexedMatrixVNA (Fin 2) A ↦
    indexedMatrixVNAEntry S.1 0 0 (1 : ℂ)) (hcomm e₀₁ e₁₀)
  change indexedMatrixVNAEntry (indexedMatrixVNAUnit 0 1 * indexedMatrixVNAUnit 1 0) 0 0 1 =
    indexedMatrixVNAEntry (indexedMatrixVNAUnit 1 0 * indexedMatrixVNAUnit 0 1) 0 0 1 at h0
  rw [indexedMatrixVNAUnit_mul, indexedMatrixVNAUnit_mul] at h0
  simp [indexedMatrixVNAEntry_indexedMatrixVNAUnit] at h0

end Witnesses

end VonNeumannAlgebra
