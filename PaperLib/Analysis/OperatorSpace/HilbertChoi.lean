module

public import PaperLib.Analysis.CStarAlgebra.Stinespring
public import PaperLib.Analysis.OperatorSpace.Choi
public import PaperLib.Analysis.VonNeumannAlgebra.JordanStarHom
public import PaperLib.LinearAlgebra.TensorProduct.PartialTrace
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Analysis.InnerProductSpace.Trace.Free
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Geometry.Lie.Exponential.Unitary

/-!
# Hilbert-Space Choi–Jamiołkowski Isomorphism, Basis Transpose, and Unitary Conjugation

Paper-independent, universe-polymorphic bridge connecting bounded operators on finite-dimensional
complex Hilbert spaces `H →L[ℂ] H` with `CStarMatrix`, `CStarMatrix.choiMatrix`,
`CStarAlgebra.IsStinespringDilation`, computational-basis transposition, partial trace, and
infinitesimal unitary conjugation.

## Main declarations

* `ContinuousLinearMap.toCStarMatrixOrthonormal`: unital $\star$-algebra equivalence
  `(H →L[ℂ] H) ≃⋆ₐ[ℂ] CStarMatrix ι ι ℂ` induced by an orthonormal basis `b`.
* `OrthonormalBasis.rankOneBasis`, `OrthonormalBasis.isMatrixUnitSystem_rankOne`: rank-one matrix
  units on `H`.
* `LinearMap.basisTranspose`: computational-basis transpose `(H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)` as
  a positivity-preserving, trace-preserving, isometric non-unital $\star$-anti-homomorphism.
* `LinearMap.hilbertChoiOperator`: the Choi–Jamiołkowski operator on `H₁ ⊗[ℂ] H₂`, with trace
  duality, partial trace recovery, Stinespring dilation, and Kraus sum representation.
* `LinearMap.unitaryConj`: the unitary conjugation group `t ↦ exp(tI a) b exp(-tI a)`, its
  derivative `I • [a, b]` at `0`, commutator intertwining, and Jordan splitting theorems.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder ComplexStarModule InnerProductSpace MatrixOrder TensorProduct

universe u v w w'

private lemma eq_of_forall_inner {H : Type u} {ι : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]
    (b : OrthonormalBasis ι ℂ H) {T S : H →L[ℂ] H}
    (h : ∀ i j : ι, ⟪b i, T (b j)⟫_ℂ = ⟪b i, S (b j)⟫_ℂ) : T = S :=
  ContinuousLinearMap.coe_inj.mp (b.toBasis.ext fun j ↦ by
    simp only [ContinuousLinearMap.coe_coe, b.coe_toBasis]
    rw [← b.sum_repr' (T (b j)), ← b.sum_repr' (S (b j))]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [h i j])

/-! ### Orthonormal basis `*`-algebra equivalence and rank-one matrix units -/

namespace ContinuousLinearMap

variable {H : Type u} {ι : Type w}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype ι] [DecidableEq ι]

/-- Unital $\star$-algebra equivalence `(H →L[ℂ] H) ≃⋆ₐ[ℂ] CStarMatrix ι ι ℂ` induced by a
finite orthonormal basis `b`. -/
def toCStarMatrixOrthonormal (b : OrthonormalBasis ι ℂ H) :
    (H →L[ℂ] H) ≃⋆ₐ[ℂ] CStarMatrix ι ι ℂ :=
  have : FiniteDimensional ℂ H := Module.Finite.of_basis b.toBasis
  let mEquiv := LinearMap.toMatrixOrthonormal b
  let e : (H →L[ℂ] H) ≃⋆ₐ[ℂ] Matrix ι ι ℂ :=
    { toFun := fun S ↦ mEquiv (S : H →ₗ[ℂ] H)
      invFun := fun M ↦ (mEquiv.symm M).toContinuousLinearMap
      left_inv := fun S ↦ ContinuousLinearMap.coe_inj.mp (mEquiv.symm_apply_apply _)
      right_inv := fun M ↦ mEquiv.apply_symm_apply M
      map_mul' := fun S T ↦ map_mul mEquiv (S : H →ₗ[ℂ] H) (T : H →ₗ[ℂ] H)
      map_add' := fun S T ↦ map_add mEquiv (S : H →ₗ[ℂ] H) (T : H →ₗ[ℂ] H)
      map_smul' := fun c S ↦ map_smul mEquiv c (S : H →ₗ[ℂ] H)
      map_star' := fun S ↦ by rw [← map_star mEquiv (S : H →ₗ[ℂ] H)]; congr 1 }
  e.trans CStarMatrix.ofMatrixStarAlgEquiv

/-- Explicit matrix formula for `ContinuousLinearMap.toCStarMatrixOrthonormal`. -/
theorem toCStarMatrixOrthonormal_def (b : OrthonormalBasis ι ℂ H) (T : H →L[ℂ] H) :
    toCStarMatrixOrthonormal b T =
      CStarMatrix.ofMatrix (Matrix.of fun i j ↦ ⟪b i, T (b j)⟫_ℂ) := by
  have : FiniteDimensional ℂ H := Module.Finite.of_basis b.toBasis
  ext i j; rw [toCStarMatrixOrthonormal]
  change LinearMap.toMatrixOrthonormal b (T : H →ₗ[ℂ] H) i j = _
  rw [LinearMap.toMatrixOrthonormal_apply_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply]; rfl

/-- Entrywise evaluation of `toCStarMatrixOrthonormal b T` as `⟪b i, T (b j)⟫_ℂ`. -/
@[simp, grind =]
theorem toCStarMatrixOrthonormal_apply (b : OrthonormalBasis ι ℂ H) (T : H →L[ℂ] H) (i j : ι) :
    toCStarMatrixOrthonormal b T i j = ⟪b i, T (b j)⟫_ℂ := by
  rw [toCStarMatrixOrthonormal_def, CStarMatrix.ofMatrix_apply, Matrix.of_apply]

/-- Inner product matrix entry of `(toCStarMatrixOrthonormal b).symm M` in the basis `b`. -/
@[grind =]
theorem inner_toCStarMatrixOrthonormal_symm (b : OrthonormalBasis ι ℂ H)
    (M : CStarMatrix ι ι ℂ) (i j : ι) :
    ⟪b i, (toCStarMatrixOrthonormal b).symm M (b j)⟫_ℂ = M i j := by
  rw [← toCStarMatrixOrthonormal_apply b ((toCStarMatrixOrthonormal b).symm M) i j,
    StarAlgEquiv.apply_symm_apply]

/-- Action of `(toCStarMatrixOrthonormal b).symm M` on a basis vector `b j`. -/
@[simp]
theorem toCStarMatrixOrthonormal_symm_apply_basis (b : OrthonormalBasis ι ℂ H)
    (M : CStarMatrix ι ι ℂ) (j : ι) :
    (toCStarMatrixOrthonormal b).symm M (b j) = ∑ i : ι, M i j • b i := by
  conv_lhs => rw [← b.sum_repr' ((toCStarMatrixOrthonormal b).symm M (b j))]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_toCStarMatrixOrthonormal_symm]

/-- Expansion of `(toCStarMatrixOrthonormal b).symm M` in rank-one basis operators. -/
theorem toCStarMatrixOrthonormal_symm_apply (b : OrthonormalBasis ι ℂ H) (M : CStarMatrix ι ι ℂ) :
    (toCStarMatrixOrthonormal b).symm M =
      ∑ i : ι, ∑ j : ι, M i j • InnerProductSpace.rankOne ℂ (b i) (b j) := by
  refine ContinuousLinearMap.coe_inj.mp (b.toBasis.ext fun k ↦ ?_)
  simp only [ContinuousLinearMap.coe_coe, b.coe_toBasis, sum_apply, smul_apply,
    InnerProductSpace.rankOne_apply, toCStarMatrixOrthonormal_symm_apply_basis]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [b.inner_eq_ite, hj])
    (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
  simp

/-- `toCStarMatrixOrthonormal b` sends `InnerProductSpace.rankOne ℂ (b i) (b j)` to
`CStarMatrix.stdBasis i j`. -/
@[simp]
theorem toCStarMatrixOrthonormal_rankOne (b : OrthonormalBasis ι ℂ H) (i j : ι) :
    toCStarMatrixOrthonormal b (InnerProductSpace.rankOne ℂ (b i) (b j)) =
      CStarMatrix.stdBasis i j := by
  ext k l
  simp only [toCStarMatrixOrthonormal_apply, InnerProductSpace.rankOne_apply, inner_smul_right,
    b.inner_eq_ite, CStarMatrix.stdBasis_apply]
  by_cases hki : i = k <;> by_cases hjl : j = l <;> simp [hki, hjl, eq_comm]

/-- `(toCStarMatrixOrthonormal b).symm` sends `CStarMatrix.stdBasis i j` to
`InnerProductSpace.rankOne ℂ (b i) (b j)`. -/
@[simp]
theorem toCStarMatrixOrthonormal_symm_stdBasis (b : OrthonormalBasis ι ℂ H) (i j : ι) :
    (toCStarMatrixOrthonormal b).symm (CStarMatrix.stdBasis i j) =
      InnerProductSpace.rankOne ℂ (b i) (b j) := by
  rw [← toCStarMatrixOrthonormal_rankOne b i j, StarAlgEquiv.symm_apply_apply]

/-- An operator `T : H →L[ℂ] H` is positive (`T.IsPositive`) if and only if
`0 ≤ toCStarMatrixOrthonormal b T`. -/
theorem isPositive_iff_toCStarMatrixOrthonormal_nonneg (b : OrthonormalBasis ι ℂ H)
    (T : H →L[ℂ] H) : T.IsPositive ↔ 0 ≤ toCStarMatrixOrthonormal b T := by
  have : FiniteDimensional ℂ H := Module.Finite.of_basis b.toBasis
  have hmat : CStarMatrix.ofMatrix.symm (toCStarMatrixOrthonormal b T) =
      (T : H →ₗ[ℂ] H).toMatrix b.toBasis b.toBasis := by
    ext i j
    rw [CStarMatrix.ofMatrix_symm_apply, toCStarMatrixOrthonormal_apply, LinearMap.toMatrix_apply,
      b.coe_toBasis, b.coe_toBasis_repr_apply, b.repr_apply_apply]; rfl
  rw [CStarMatrix.nonneg_iff_posSemidef, hmat, LinearMap.posSemidef_toMatrix_iff b,
    ContinuousLinearMap.isPositive_toLinearMap_iff]

/-- The equivalence `toCStarMatrixOrthonormal b` preserves and reflects Loewner positivity. -/
@[simp]
theorem toCStarMatrixOrthonormal_nonneg_iff (b : OrthonormalBasis ι ℂ H) (T : H →L[ℂ] H) :
    0 ≤ toCStarMatrixOrthonormal b T ↔ 0 ≤ T := by
  rw [← isPositive_iff_toCStarMatrixOrthonormal_nonneg b T,
    ContinuousLinearMap.nonneg_iff_isPositive]

end ContinuousLinearMap

namespace OrthonormalBasis

variable {H : Type u} {ι : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]

/-- The rank-one matrix-unit operator `|b i⟩⟨b j|` on `H` associated to `b`. -/
def rankOneBasis (b : OrthonormalBasis ι ℂ H) (i j : ι) : H →L[ℂ] H :=
  InnerProductSpace.rankOne ℂ (b i) (b j)

/-- Definitional unfolding of `OrthonormalBasis.rankOneBasis`. -/
theorem rankOneBasis_def (b : OrthonormalBasis ι ℂ H) (i j : ι) :
    b.rankOneBasis i j = InnerProductSpace.rankOne ℂ (b i) (b j) := by rw [rankOneBasis]

/-- Pointwise evaluation of `b.rankOneBasis i j` on a vector `x : H`. -/
@[simp, grind =]
theorem rankOneBasis_apply (b : OrthonormalBasis ι ℂ H) (i j : ι) (x : H) :
    b.rankOneBasis i j x = ⟪b j, x⟫_ℂ • b i := by
  rw [rankOneBasis_def, InnerProductSpace.rankOne_apply]

/-- Adjoint identity `(b.rankOneBasis i j)† = b.rankOneBasis j i`. -/
@[simp]
theorem star_rankOneBasis [CompleteSpace H] (b : OrthonormalBasis ι ℂ H) (i j : ι) :
    star (b.rankOneBasis i j) = b.rankOneBasis j i := by
  rw [rankOneBasis_def, rankOneBasis_def, ContinuousLinearMap.star_eq_adjoint,
    InnerProductSpace.adjoint_rankOne]

/-- Multiplication table: `b.rankOneBasis i j * b.rankOneBasis k l = δ_{jk} b.rankOneBasis i l`. -/
@[simp]
theorem rankOneBasis_mul [DecidableEq ι] (b : OrthonormalBasis ι ℂ H) (i j k l : ι) :
    b.rankOneBasis i j * b.rankOneBasis k l = if j = k then b.rankOneBasis i l else 0 := by
  rw [rankOneBasis_def, rankOneBasis_def, rankOneBasis_def, ContinuousLinearMap.mul_def,
    InnerProductSpace.rankOne_comp_rankOne, b.inner_eq_ite]
  split_ifs with h <;> simp

/-- Resolution of the identity `∑ i, b.rankOneBasis i i = 1`. -/
@[simp]
theorem sum_rankOneBasis_diag (b : OrthonormalBasis ι ℂ H) : ∑ i : ι, b.rankOneBasis i i = 1 := by
  simp_rw [rankOneBasis_def]; exact b.sum_rankOne_eq_id

/-- Rank-one basis operators form a `VonNeumannAlgebra.IsMatrixUnitSystem`. -/
theorem isMatrixUnitSystem_rankOne [CompleteSpace H] {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℂ H) :
    VonNeumannAlgebra.IsMatrixUnitSystem
      (fun i j : Fin n ↦ InnerProductSpace.rankOne ℂ (b i) (b j)) :=
  ⟨fun i j ↦ by simpa [rankOneBasis_def] using b.star_rankOneBasis i j,
    fun i j k l ↦ by simpa [rankOneBasis_def] using b.rankOneBasis_mul i j k l, b.sum_rankOne_eq_id⟩

end OrthonormalBasis

/-! ### Computational-basis transpose -/

namespace LinearMap

section BasisTranspose

variable {H : Type u} {ι : Type w}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype ι]

/-- The $\mathbb{C}$-linear computational-basis transpose map on `H →L[ℂ] H` induced by an
orthonormal basis `b`, satisfying `⟪b i, basisTranspose b A (b j)⟫_ℂ = ⟪b j, A (b i)⟫_ℂ`. -/
def basisTranspose (b : OrthonormalBasis ι ℂ H) : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) :=
  let _ : DecidableEq ι := Classical.decEq ι
  (ContinuousLinearMap.toCStarMatrixOrthonormal b).symm.toAlgEquiv.toLinearMap ∘ₗ
    CStarMatrix.transposeLinearMap ι ∘ₗ
    (ContinuousLinearMap.toCStarMatrixOrthonormal b).toAlgEquiv.toLinearMap

/-- Definitional factorization of `LinearMap.basisTranspose`. -/
theorem basisTranspose_def [DecidableEq ι] (b : OrthonormalBasis ι ℂ H) :
    basisTranspose b =
      (ContinuousLinearMap.toCStarMatrixOrthonormal b).symm.toAlgEquiv.toLinearMap ∘ₗ
        CStarMatrix.transposeLinearMap ι ∘ₗ
        (ContinuousLinearMap.toCStarMatrixOrthonormal b).toAlgEquiv.toLinearMap := by
  ext A : 1; refine eq_of_forall_inner b fun i j ↦ ?_; rw [basisTranspose]
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, StarAlgEquiv.coe_toAlgEquiv,
    CStarMatrix.transposeLinearMap_apply, ContinuousLinearMap.inner_toCStarMatrixOrthonormal_symm,
    CStarMatrix.transpose_apply, ContinuousLinearMap.toCStarMatrixOrthonormal_apply]

/-- Evaluation formula for `LinearMap.basisTranspose`. -/
theorem basisTranspose_apply [DecidableEq ι] (b : OrthonormalBasis ι ℂ H) (A : H →L[ℂ] H) :
    basisTranspose b A =
      (ContinuousLinearMap.toCStarMatrixOrthonormal b).symm
        (CStarMatrix.transposeLinearMap ι
          (ContinuousLinearMap.toCStarMatrixOrthonormal b A)) := by
  simpa using DFunLike.congr_fun (basisTranspose_def b) A

/-- Matrix entries of `basisTranspose b A`:
`⟪b i, basisTranspose b A (b j)⟫_ℂ = ⟪b j, A (b i)⟫_ℂ`. -/
@[simp, grind =]
theorem basisTranspose_apply_inner (b : OrthonormalBasis ι ℂ H) (A : H →L[ℂ] H) (i j : ι) :
    ⟪b i, basisTranspose b A (b j)⟫_ℂ = ⟪b j, A (b i)⟫_ℂ := by
  classical
  rw [basisTranspose_apply, ContinuousLinearMap.inner_toCStarMatrixOrthonormal_symm,
    CStarMatrix.transposeLinearMap_apply, CStarMatrix.transpose_apply,
    ContinuousLinearMap.toCStarMatrixOrthonormal_apply]

/-- Passing `basisTranspose b A` to `CStarMatrix` transposes the matrix of `A`. -/
@[simp, grind =]
theorem toCStarMatrixOrthonormal_basisTranspose [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H) (A : H →L[ℂ] H) :
    ContinuousLinearMap.toCStarMatrixOrthonormal b (basisTranspose b A) =
      (ContinuousLinearMap.toCStarMatrixOrthonormal b A).transpose := by
  ext i j
  rw [ContinuousLinearMap.toCStarMatrixOrthonormal_apply, basisTranspose_apply_inner,
    CStarMatrix.transpose_apply, ContinuousLinearMap.toCStarMatrixOrthonormal_apply]

/-- `basisTranspose b` reverses operator multiplication. -/
theorem basisTranspose_mul (b : OrthonormalBasis ι ℂ H) (A B : H →L[ℂ] H) :
    basisTranspose b (A * B) = basisTranspose b B * basisTranspose b A := by
  refine eq_of_forall_inner b fun i j ↦ ?_; rw [basisTranspose_apply_inner]
  have h1 : ⟪b j, (A * B) (b i)⟫_ℂ = ∑ k : ι, ⟪b j, A (b k)⟫_ℂ * ⟪b k, B (b i)⟫_ℂ := by
    conv_lhs => rw [mul_apply_eq_comp, ← b.sum_repr' (B (b i)), map_sum, inner_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, inner_smul_right, mul_comm]
  have h2 : ⟪b i, (basisTranspose b B * basisTranspose b A) (b j)⟫_ℂ =
      ∑ k : ι, ⟪b i, basisTranspose b B (b k)⟫_ℂ * ⟪b k, basisTranspose b A (b j)⟫_ℂ := by
    conv_lhs => rw [mul_apply_eq_comp, ← b.sum_repr' (basisTranspose b A (b j)), map_sum, inner_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, inner_smul_right, mul_comm]
  rw [h1, h2]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [basisTranspose_apply_inner, basisTranspose_apply_inner, mul_comm]

/-- `basisTranspose b` commutes with the Hilbert-space adjoint (`star`). -/
theorem basisTranspose_star (b : OrthonormalBasis ι ℂ H) (A : H →L[ℂ] H) :
    basisTranspose b (star A) = star (basisTranspose b A) := by
  refine eq_of_forall_inner b fun i j ↦ ?_; rw [basisTranspose_apply_inner]
  simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  rw [← inner_conj_symm (basisTranspose b A (b i)) (b j), basisTranspose_apply_inner,
    inner_conj_symm]

/-- `basisTranspose b` fixes the identity operator `1`. -/
@[simp]
theorem basisTranspose_one (b : OrthonormalBasis ι ℂ H) : basisTranspose b 1 = 1 := by
  refine eq_of_forall_inner b fun i j ↦ ?_
  rw [basisTranspose_apply_inner, one_apply_eq_self, one_apply_eq_self]
  classical
  simp [b.inner_eq_ite, eq_comm]

/-- `basisTranspose b` is an involution. -/
@[simp]
theorem basisTranspose_basisTranspose (b : OrthonormalBasis ι ℂ H) (A : H →L[ℂ] H) :
    basisTranspose b (basisTranspose b A) = A :=
  eq_of_forall_inner b fun i j ↦ by rw [basisTranspose_apply_inner, basisTranspose_apply_inner]

/-- `basisTranspose b` preserves and reflects operator positivity (`IsPositive`). -/
@[simp]
theorem basisTranspose_isPositive_iff (b : OrthonormalBasis ι ℂ H) (A : H →L[ℂ] H) :
    (basisTranspose b A).IsPositive ↔ A.IsPositive := by
  classical
  rw [ContinuousLinearMap.isPositive_iff_toCStarMatrixOrthonormal_nonneg b,
    ContinuousLinearMap.isPositive_iff_toCStarMatrixOrthonormal_nonneg b,
    toCStarMatrixOrthonormal_basisTranspose, CStarMatrix.transpose_nonneg_iff]

/-- Action of `basisTranspose b` on rank-one basis operators `|b i⟩⟨b j|`. -/
@[simp]
theorem basisTranspose_rankOne (b : OrthonormalBasis ι ℂ H) (i j : ι) :
    basisTranspose b (InnerProductSpace.rankOne ℂ (b i) (b j)) =
      InnerProductSpace.rankOne ℂ (b j) (b i) := by
  refine eq_of_forall_inner b fun k l ↦ ?_; rw [basisTranspose_apply_inner]
  classical
  simp only [InnerProductSpace.rankOne_apply, inner_smul_right, b.inner_eq_ite]
  split_ifs <;> simp_all

/-- `basisTranspose b` preserves the operator trace. -/
@[simp]
theorem trace_basisTranspose (b : OrthonormalBasis ι ℂ H) (A : H →L[ℂ] H) :
    LinearMap.trace ℂ H (basisTranspose b A : H →ₗ[ℂ] H) =
      LinearMap.trace ℂ H (A : H →ₗ[ℂ] H) := by
  rw [LinearMap.trace_eq_sum_inner _ b, LinearMap.trace_eq_sum_inner _ b]
  exact Finset.sum_congr rfl fun i _ ↦ basisTranspose_apply_inner b A i i

/-- `basisTranspose b` is an isometry for the operator norm on `H →L[ℂ] H`. -/
@[simp]
theorem norm_basisTranspose (b : OrthonormalBasis ι ℂ H) (A : H →L[ℂ] H) :
    ‖basisTranspose b A‖ = ‖A‖ := by
  classical
  rw [← StarAlgEquiv.norm_map (ContinuousLinearMap.toCStarMatrixOrthonormal b) (basisTranspose b A),
    toCStarMatrixOrthonormal_basisTranspose, CStarMatrix.norm_transpose, StarAlgEquiv.norm_map]

/-- `basisTranspose b` is a non-unital $\star$-anti-homomorphism. -/
theorem basisTranspose_isNonUnitalStarAntiHom (b : OrthonormalBasis ι ℂ H) :
    VonNeumannAlgebra.IsNonUnitalStarAntiHom (basisTranspose b) :=
  ⟨basisTranspose_star b, basisTranspose_mul b⟩

end BasisTranspose

/-! ### Hilbert–Choi operator, partial trace duality, Stinespring, and Kraus -/

section HilbertChoiDefs

variable {H₁ : Type u} {H₂ : Type v} {ι : Type w}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [Fintype ι]

/-- The **Hilbert–Choi operator** `∑ i j, |b₁ i⟩⟨b₁ j| ⊗ Φ(|b₁ i⟩⟨b₁ j|)` in
`(H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)` associated to an orthonormal basis `b₁` of `H₁` and a
$\mathbb{C}$-linear map `Φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)`. -/
def hilbertChoiOperator (b₁ : OrthonormalBasis ι ℂ H₁)
    (Φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂) :=
  ∑ i : ι, ∑ j : ι,
    TensorProduct.mapL (InnerProductSpace.rankOne ℂ (b₁ i) (b₁ j))
      (Φ (InnerProductSpace.rankOne ℂ (b₁ i) (b₁ j)))

/-- Definitional sum formula for `LinearMap.hilbertChoiOperator`. -/
theorem hilbertChoiOperator_def (b₁ : OrthonormalBasis ι ℂ H₁)
    (Φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) :
    hilbertChoiOperator b₁ Φ =
      ∑ i : ι, ∑ j : ι,
        TensorProduct.mapL (InnerProductSpace.rankOne ℂ (b₁ i) (b₁ j))
          (Φ (InnerProductSpace.rankOne ℂ (b₁ i) (b₁ j))) := by rw [hilbertChoiOperator]

/-- Underlying algebraic `LinearMap` of `hilbertChoiOperator b₁ Φ`. -/
theorem hilbertChoiOperator_toLinearMap (b₁ : OrthonormalBasis ι ℂ H₁)
    (Φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) :
    (hilbertChoiOperator b₁ Φ : (H₁ ⊗[ℂ] H₂) →ₗ[ℂ] (H₁ ⊗[ℂ] H₂)) =
      ∑ i : ι, ∑ j : ι,
        TensorProduct.map (InnerProductSpace.rankOne ℂ (b₁ i) (b₁ j) : H₁ →ₗ[ℂ] H₁)
          (Φ (InnerProductSpace.rankOne ℂ (b₁ i) (b₁ j)) : H₂ →ₗ[ℂ] H₂) := by
  rw [hilbertChoiOperator_def]
  simp only [ContinuousLinearMap.toLinearMap_sum, TensorProduct.toLinearMap_mapL]

/-- Action of `hilbertChoiOperator b₁ Φ` on an elementary tensor `b₁ j ⊗ₜ[ℂ] v`. -/
@[simp]
theorem hilbertChoiOperator_apply_tmul (b₁ : OrthonormalBasis ι ℂ H₁)
    (Φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) (j : ι) (v : H₂) :
    hilbertChoiOperator b₁ Φ (b₁ j ⊗ₜ[ℂ] v) =
      ∑ i : ι, b₁ i ⊗ₜ[ℂ] Φ (InnerProductSpace.rankOne ℂ (b₁ i) (b₁ j)) v := by
  classical
  rw [hilbertChoiOperator_def]
  simp only [sum_apply, TensorProduct.mapL_tmul, InnerProductSpace.rankOne_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [b₁.inner_eq_ite, hk])
    (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
  simp

/-- Matrix elements of `hilbertChoiOperator b₁ Φ` against elementary tensors `b₁ i ⊗ₜ u` and
`b₁ j ⊗ₜ v`. -/
@[grind =]
theorem inner_hilbertChoiOperator_tmul (b₁ : OrthonormalBasis ι ℂ H₁)
    (Φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) (i j : ι) (u v : H₂) :
    ⟪b₁ i ⊗ₜ[ℂ] u, hilbertChoiOperator b₁ Φ (b₁ j ⊗ₜ[ℂ] v)⟫_ℂ =
      ⟪u, Φ (InnerProductSpace.rankOne ℂ (b₁ i) (b₁ j)) v⟫_ℂ := by
  classical
  rw [hilbertChoiOperator_apply_tmul, inner_sum]
  rw [Finset.sum_eq_single i (fun k _ hk ↦ by
      simp [TensorProduct.inner_tmul, b₁.inner_eq_ite, Ne.symm hk])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
  simp [TensorProduct.inner_tmul]

/-- Additivity of `hilbertChoiOperator b₁` in `Φ`. -/
@[simp]
theorem hilbertChoiOperator_add (b₁ : OrthonormalBasis ι ℂ H₁)
    (Φ Ψ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) :
    hilbertChoiOperator b₁ (Φ + Ψ) = hilbertChoiOperator b₁ Φ + hilbertChoiOperator b₁ Ψ := by
  simp only [hilbertChoiOperator_def, LinearMap.add_apply, TensorProduct.mapL_add_right,
    Finset.sum_add_distrib]

/-- Scalar homogeneity of `hilbertChoiOperator b₁` in `Φ`. -/
@[simp]
theorem hilbertChoiOperator_smul (b₁ : OrthonormalBasis ι ℂ H₁) (c : ℂ)
    (Φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) :
    hilbertChoiOperator b₁ (c • Φ) = c • hilbertChoiOperator b₁ Φ := by
  simp only [hilbertChoiOperator_def, LinearMap.smul_apply, TensorProduct.mapL_smul_right,
    Finset.smul_sum]

/-- Finite-sum linearity of `hilbertChoiOperator b₁`. -/
theorem hilbertChoiOperator_sum {κ : Type*} (s : Finset κ) (b₁ : OrthonormalBasis ι ℂ H₁)
    (Φ : κ → (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) :
    hilbertChoiOperator b₁ (∑ k ∈ s, Φ k) = ∑ k ∈ s, hilbertChoiOperator b₁ (Φ k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hilbertChoiOperator_def]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hilbertChoiOperator_add, ih]

end HilbertChoiDefs

section TraceAndPartialTrace

variable {H₁ : Type u} {H₂ : Type v} {ι : Type w}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [Fintype ι]

omit [CompleteSpace H₁] in
private lemma sum_inner_rankOne_eq_self (b : OrthonormalBasis ι ℂ H₁) (a : H₁ →L[ℂ] H₁) :
    ∑ i : ι, ∑ j : ι, ⟪b j, a (b i)⟫_ℂ • InnerProductSpace.rankOne ℂ (b j) (b i) = a := by
  classical
  refine ContinuousLinearMap.coe_inj.mp (b.toBasis.ext fun k ↦ ?_)
  simp only [ContinuousLinearMap.coe_coe, b.coe_toBasis, sum_apply, smul_apply,
    InnerProductSpace.rankOne_apply]
  rw [Finset.sum_eq_single k (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by
      simp [b.inner_eq_ite, hi])
    (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
  conv_rhs => rw [← b.sum_repr' (a (b k))]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- **Left partial-trace Choi–Jamiołkowski recovery**: composing the transposed Hilbert–Choi
operator with `a ⊗ id` and tracing out `H₁` recovers `Φ a` on `H₂`. -/
theorem partialTraceLeft_hilbertChoiOperator_comp [FiniteDimensional ℂ H₁]
    (b₁ : OrthonormalBasis ι ℂ H₁) (Φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) (a : H₁ →L[ℂ] H₁) :
    PaperLib.LinearMap.partialTraceLeft ℂ H₁ H₂
        ((hilbertChoiOperator b₁ (Φ ∘ₗ basisTranspose b₁) :
          (H₁ ⊗[ℂ] H₂) →ₗ[ℂ] (H₁ ⊗[ℂ] H₂)) ∘ₗ
          TensorProduct.map (a : H₁ →ₗ[ℂ] H₁) LinearMap.id) = (Φ a : H₂ →ₗ[ℂ] H₂) := by
  rw [hilbertChoiOperator_toLinearMap]
  have hcomp_sum :
      ((∑ i : ι, ∑ j : ι,
          TensorProduct.map (InnerProductSpace.rankOne ℂ (b₁ i) (b₁ j) : H₁ →ₗ[ℂ] H₁)
            ((Φ ∘ₗ basisTranspose b₁) (InnerProductSpace.rankOne ℂ (b₁ i) (b₁ j)) :
              H₂ →ₗ[ℂ] H₂)) ∘ₗ
        TensorProduct.map (a : H₁ →ₗ[ℂ] H₁) LinearMap.id) =
      ∑ i : ι, ∑ j : ι,
        TensorProduct.map
          ((InnerProductSpace.rankOne ℂ (b₁ i) (b₁ j) : H₁ →ₗ[ℂ] H₁) ∘ₗ (a : H₁ →ₗ[ℂ] H₁))
          (Φ (InnerProductSpace.rankOne ℂ (b₁ j) (b₁ i)) : H₂ →ₗ[ℂ] H₂) := by
    simp_rw [← Module.End.mul_eq_comp, Finset.sum_mul, Module.End.mul_eq_comp,
      ← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.comp_apply, basisTranspose_rankOne]
  rw [hcomp_sum, map_sum]; simp_rw [map_sum, PaperLib.LinearMap.partialTraceLeft_map]
  have htr (i j : ι) :
      LinearMap.trace ℂ H₁
        ((InnerProductSpace.rankOne ℂ (b₁ i) (b₁ j) : H₁ →ₗ[ℂ] H₁) ∘ₗ (a : H₁ →ₗ[ℂ] H₁)) =
      ⟪b₁ j, a (b₁ i)⟫_ℂ := by
    simpa [Module.End.mul_eq_comp] using InnerProductSpace.trace_rankOne_mul (b₁ i) (b₁ j) a
  simp_rw [htr]
  have hlin :
      (∑ i : ι, ∑ j : ι,
        ⟪b₁ j, a (b₁ i)⟫_ℂ • (Φ (InnerProductSpace.rankOne ℂ (b₁ j) (b₁ i)) : H₂ →ₗ[ℂ] H₂)) =
      (Φ (∑ i : ι, ∑ j : ι,
        ⟪b₁ j, a (b₁ i)⟫_ℂ • InnerProductSpace.rankOne ℂ (b₁ j) (b₁ i)) : H₂ →ₗ[ℂ] H₂) := by
    simp only [map_sum, map_smul, ContinuousLinearMap.toLinearMap_sum,
      ContinuousLinearMap.toLinearMap_smul]
  rw [hlin, sum_inner_rankOne_eq_self b₁ a]

/-- **Choi–Jamiołkowski trace duality**:
`Tr_{H₁ ⊗ H₂}(hilbertChoiOperator b₁ (Φ ∘ₗ basisTranspose b₁) ∘ (a ⊗ b)) = Tr_{H₂}(Φ a ∘ b)`. -/
theorem hilbertChoiOperator_tmul_trace [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂]
    (b₁ : OrthonormalBasis ι ℂ H₁) (Φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂))
    (a : H₁ →L[ℂ] H₁) (b : H₂ →L[ℂ] H₂) :
    LinearMap.trace ℂ (H₁ ⊗[ℂ] H₂)
        ((hilbertChoiOperator b₁ (Φ ∘ₗ basisTranspose b₁) :
          (H₁ ⊗[ℂ] H₂) →ₗ[ℂ] (H₁ ⊗[ℂ] H₂)) ∘ₗ
          TensorProduct.map (a : H₁ →ₗ[ℂ] H₁) (b : H₂ →ₗ[ℂ] H₂)) =
      LinearMap.trace ℂ H₂ ((Φ a : H₂ →ₗ[ℂ] H₂) ∘ₗ (b : H₂ →ₗ[ℂ] H₂)) := by
  have hmap : TensorProduct.map (a : H₁ →ₗ[ℂ] H₁) (b : H₂ →ₗ[ℂ] H₂) =
      TensorProduct.map (a : H₁ →ₗ[ℂ] H₁) LinearMap.id ∘ₗ
        TensorProduct.map LinearMap.id (b : H₂ →ₗ[ℂ] H₂) := by
    rw [← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
  rw [hmap, ← LinearMap.comp_assoc, LinearMap.trace_comp_comm',
    ← PaperLib.LinearMap.trace_comp_partialTraceLeft, partialTraceLeft_hilbertChoiOperator_comp,
    LinearMap.trace_comp_comm']

end TraceAndPartialTrace

section ChoiAndDilations

variable {H₁ : Type u} {H₂ : Type v} {ι : Type w}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Fintype ι]

/-- Matrix representation of `hilbertChoiOperator b₁ Φ` in `b₁.tensorProduct b₂`. -/
theorem toCStarMatrixOrthonormal_hilbertChoiOperator [DecidableEq ι]
    {ι₂ : Type w'} [Fintype ι₂] [DecidableEq ι₂]
    [CompleteSpace (H₁ ⊗[ℂ] H₂)] (b₁ : OrthonormalBasis ι ℂ H₁)
    (b₂ : OrthonormalBasis ι₂ ℂ H₂) (Φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) :
    ContinuousLinearMap.toCStarMatrixOrthonormal (b₁.tensorProduct b₂)
        (hilbertChoiOperator b₁ Φ) =
      CStarMatrix.blockNonUnitalStarAlgEquiv
        (CStarMatrix.choiMatrix
          ((ContinuousLinearMap.toCStarMatrixOrthonormal b₂).toAlgEquiv.toLinearMap ∘ₗ Φ ∘ₗ
            (ContinuousLinearMap.toCStarMatrixOrthonormal b₁).symm.toAlgEquiv.toLinearMap)) := by
  ext ⟨i, α⟩ ⟨j, β⟩
  rw [ContinuousLinearMap.toCStarMatrixOrthonormal_apply, OrthonormalBasis.tensorProduct_apply,
    OrthonormalBasis.tensorProduct_apply, inner_hilbertChoiOperator_tmul,
    CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.choiMatrix_apply]; simp

/-- Positivity of `hilbertChoiOperator b₁ Φ` is equivalent to positivity of
`CStarMatrix.choiMatrix` of the basis-conjugated map. -/
theorem hilbertChoiOperator_isPositive_iff_choiMatrix_nonneg [DecidableEq ι]
    {ι₂ : Type w'} [Fintype ι₂] [DecidableEq ι₂] (b₁ : OrthonormalBasis ι ℂ H₁)
    (b₂ : OrthonormalBasis ι₂ ℂ H₂) (Φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) :
    (hilbertChoiOperator b₁ Φ).IsPositive ↔
      0 ≤ CStarMatrix.choiMatrix
        ((ContinuousLinearMap.toCStarMatrixOrthonormal b₂).toAlgEquiv.toLinearMap ∘ₗ Φ ∘ₗ
          (ContinuousLinearMap.toCStarMatrixOrthonormal b₁).symm.toAlgEquiv.toLinearMap) := by
  have : FiniteDimensional ℂ H₁ := Module.Finite.of_basis b₁.toBasis
  have : FiniteDimensional ℂ H₂ := Module.Finite.of_basis b₂.toBasis
  have : CompleteSpace (H₁ ⊗[ℂ] H₂) := FiniteDimensional.completeSpace ℂ _
  rw [ContinuousLinearMap.isPositive_iff_toCStarMatrixOrthonormal_nonneg (b₁.tensorProduct b₂),
    toCStarMatrixOrthonormal_hilbertChoiOperator, CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff]

/-- Every Stinespring compression `Φ a = V† ∘ π(a) ∘ V` into an arbitrary complex Hilbert space
`K` yields a positive Hilbert–Choi operator `(hilbertChoiOperator b₁ Φ).IsPositive`. -/
theorem isPositive_hilbertChoiOperator_of_isStinespringDilation {K : Type w'}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [FiniteDimensional ℂ H₂]
    (b₁ : OrthonormalBasis ι ℂ H₁) {Φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)}
    {π : (H₁ →L[ℂ] H₁) →⋆ₐ[ℂ] (K →L[ℂ] K)} {V : H₂ →L[ℂ] K}
    (hΦ : CStarAlgebra.IsStinespringDilation Φ π V) :
    (hilbertChoiOperator b₁ Φ).IsPositive := by
  classical
  let b₂ := stdOrthonormalBasis ℂ H₂
  rw [hilbertChoiOperator_isPositive_iff_choiMatrix_nonneg b₁ b₂ Φ]
  let π' : CStarMatrix ι ι ℂ →⋆ₙₐ[ℂ] (K →L[ℂ] K) := π.toNonUnitalStarAlgHom.comp
    (ContinuousLinearMap.toCStarMatrixOrthonormal b₁).symm.toNonUnitalStarAlgHom
  let ψ : CStarMatrix ι ι ℂ →CP (H₂ →L[ℂ] H₂) := CStarAlgebra.compressionCP π' V
  have hmap := map_nonneg (CStarMatrix.mapₙₐ (n := ι)
    (ContinuousLinearMap.toCStarMatrixOrthonormal b₂).toNonUnitalStarAlgHom)
    (CompletelyPositiveMap.choiMatrix_nonneg ψ)
  have heq : CStarMatrix.mapₙₐ (n := ι)
      (ContinuousLinearMap.toCStarMatrixOrthonormal b₂).toNonUnitalStarAlgHom
      (CStarMatrix.choiMatrix ψ.toLinearMap) =
      CStarMatrix.choiMatrix
        ((ContinuousLinearMap.toCStarMatrixOrthonormal b₂).toAlgEquiv.toLinearMap ∘ₗ Φ ∘ₗ
          (ContinuousLinearMap.toCStarMatrixOrthonormal b₁).symm.toAlgEquiv.toLinearMap) := by
    ext i j α β
    simp only [CStarMatrix.mapₙₐ_apply, CStarMatrix.mapₗ_apply, CStarMatrix.map_apply,
      CStarMatrix.choiMatrix_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
      StarAlgEquiv.coe_toAlgEquiv]
    change ContinuousLinearMap.toCStarMatrixOrthonormal b₂ (ψ (CStarMatrix.stdBasis i j)) α β =
      ContinuousLinearMap.toCStarMatrixOrthonormal b₂
        (Φ ((ContinuousLinearMap.toCStarMatrixOrthonormal b₁).symm (CStarMatrix.stdBasis i j))) α β
    rw [show ψ (CStarMatrix.stdBasis i j) =
      Φ ((ContinuousLinearMap.toCStarMatrixOrthonormal b₁).symm (CStarMatrix.stdBasis i j)) from
      hΦ _]
  exact heq ▸ hmap

/-- **Hilbert-Space Stinespring Dilation Theorem**: `(hilbertChoiOperator b₁ Φ).IsPositive` iff
`Φ` admits a finite-dimensional Stinespring dilation on `EuclideanSpace ℂ (Fin m)`. -/
theorem hilbertChoiOperator_nonneg_iff_exists_stinespring [FiniteDimensional ℂ H₂]
    (b₁ : OrthonormalBasis ι ℂ H₁) (Φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) :
    (hilbertChoiOperator b₁ Φ).IsPositive ↔
      ∃ (m : ℕ)
        (π : (H₁ →L[ℂ] H₁) →⋆ₐ[ℂ] (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)))
        (V : H₂ →L[ℂ] EuclideanSpace ℂ (Fin m)), ∀ a, Φ a = V.adjoint ∘L π a ∘L V := by
  classical
  constructor
  · intro hpos; let b₂ := stdOrthonormalBasis ℂ H₂
    have hchoi := (hilbertChoiOperator_isPositive_iff_choiMatrix_nonneg b₁ b₂ Φ).mp hpos
    obtain ⟨W, hW⟩ := (CStarMatrix.choiMatrix_nonneg_iff_exists_stinespringDilation _).mp hchoi
    let ι' := ι × (ι × Fin (Module.finrank ℂ H₂))
    let m := Fintype.card ι'; let e : ι' ≃ Fin m := Fintype.equivFin ι'
    let bFin := EuclideanSpace.basisFun (Fin m) ℂ
    let π : (H₁ →L[ℂ] H₁) →⋆ₐ[ℂ]
        (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)) :=
      ((ContinuousLinearMap.toCStarMatrixOrthonormal bFin).symm.toStarAlgHom.comp
        (CStarMatrix.reindexₐ ℂ ℂ e).toStarAlgHom).comp
        (CStarMatrix.stinespringAmplify.comp
          (ContinuousLinearMap.toCStarMatrixOrthonormal b₁).toStarAlgHom)
    let V0 : EuclideanSpace ℂ (Fin (Module.finrank ℂ H₂)) →ₗ[ℂ] EuclideanSpace ℂ (Fin m) :=
      { toFun v := WithLp.toLp 2 fun p ↦ ∑ q, W (e.symm p) q * v.ofLp q
        map_add' u v := by ext p; simp [mul_add, Finset.sum_add_distrib]
        map_smul' c u := by ext p; simp [mul_left_comm, Finset.mul_sum] }
    let V : H₂ →L[ℂ] EuclideanSpace ℂ (Fin m) :=
      V0.toContinuousLinearMap ∘L b₂.repr.toContinuousLinearEquiv.toContinuousLinearMap
    refine ⟨m, π, V, fun a ↦ eq_of_forall_inner b₂ fun α β ↦ ?_⟩
    have hV (γ : Fin (Module.finrank ℂ H₂)) :
        V (b₂ γ) = WithLp.toLp 2 fun p ↦ W (e.symm p) γ := by
      ext p; change (∑ q, W (e.symm p) q * (b₂.repr (b₂ γ)).ofLp q) = _; simp
    have hrepr (x : EuclideanSpace ℂ (Fin m)) : x = ∑ p : Fin m, (x.ofLp p) • bFin p := by
      conv_lhs => rw [← bFin.sum_repr x]
      exact Finset.sum_congr rfl fun p _ ↦ by simp [bFin]
    have hπ_basis (p q : Fin m) : ⟪bFin p, π a (bFin q)⟫_ℂ =
        CStarMatrix.stinespringAmplify (ContinuousLinearMap.toCStarMatrixOrthonormal b₁ a)
          (e.symm p) (e.symm q) := by
      rw [← ContinuousLinearMap.toCStarMatrixOrthonormal_apply bFin (π a) p q]
      change (ContinuousLinearMap.toCStarMatrixOrthonormal bFin
        ((ContinuousLinearMap.toCStarMatrixOrthonormal bFin).symm
          (CStarMatrix.reindexₐ ℂ ℂ e (CStarMatrix.stinespringAmplify
            (ContinuousLinearMap.toCStarMatrixOrthonormal b₁ a))))) p q = _
      rw [StarAlgEquiv.apply_symm_apply, CStarMatrix.reindexₐ_apply]; rfl
    have hinner : ⟪V (b₂ α), π a (V (b₂ β))⟫_ℂ = ((W.conjTranspose *
        CStarMatrix.stinespringAmplify (ContinuousLinearMap.toCStarMatrixOrthonormal b₁ a) *
        W : CStarMatrix _ _ ℂ) α β) := by
      rw [hV α, hV β]
      calc ⟪WithLp.toLp 2 fun p ↦ W (e.symm p) α,
            π a (WithLp.toLp 2 fun q ↦ W (e.symm q) β)⟫_ℂ
          = ∑ p : Fin m, ∑ q : Fin m,
              star (W (e.symm p) α) * ⟪bFin p, π a (bFin q)⟫_ℂ * W (e.symm q) β := by
            conv_lhs => rw [hrepr (WithLp.toLp 2 fun p ↦ W (e.symm p) α),
              hrepr (WithLp.toLp 2 fun q ↦ W (e.symm q) β), sum_inner]
            refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [map_sum, inner_sum]
            exact Finset.sum_congr rfl fun q _ ↦ by
              simp only [map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply]; ring
        _ = ∑ q : ι', (∑ p : ι', star (W p α) * CStarMatrix.stinespringAmplify
              (ContinuousLinearMap.toCStarMatrixOrthonormal b₁ a) p q) * W q β := by
            simp_rw [hπ_basis]; rw [Finset.sum_comm]
            refine Fintype.sum_equiv e.symm _ _ fun q ↦ ?_; rw [Finset.sum_mul]
            exact Fintype.sum_equiv e.symm _ _ fun p ↦ by ring
        _ = ((W.conjTranspose * CStarMatrix.stinespringAmplify
              (ContinuousLinearMap.toCStarMatrixOrthonormal b₁ a) *
              W : CStarMatrix _ _ ℂ) α β) := by
            simp only [CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply]; rfl
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, hinner,
      ← hW (ContinuousLinearMap.toCStarMatrixOrthonormal b₁ a)]
    change ⟪b₂ α, Φ a (b₂ β)⟫_ℂ = ((ContinuousLinearMap.toCStarMatrixOrthonormal b₂)
      (Φ ((ContinuousLinearMap.toCStarMatrixOrthonormal b₁).symm
        (ContinuousLinearMap.toCStarMatrixOrthonormal b₁ a)))) α β
    rw [StarAlgEquiv.symm_apply_apply, ContinuousLinearMap.toCStarMatrixOrthonormal_apply]
  · rintro ⟨m, π, V, hV⟩
    exact isPositive_hilbertChoiOperator_of_isStinespringDilation b₁ (fun a ↦ (hV a).symm)

/-- **Hilbert-Space Kraus Representation Theorem**: `(hilbertChoiOperator b₁ Φ).IsPositive` iff
`Φ` is a finite Kraus sum `Φ a = ∑ s, (K s)† ∘ a ∘ K s`. -/
theorem hilbertChoiOperator_nonneg_iff_exists_kraus [FiniteDimensional ℂ H₂]
    (b₁ : OrthonormalBasis ι ℂ H₁) (Φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) :
    (hilbertChoiOperator b₁ Φ).IsPositive ↔
      ∃ (m : ℕ) (K : Fin m → H₂ →L[ℂ] H₁),
        ∀ a, Φ a = ∑ s : Fin m, (K s).adjoint ∘L a ∘L K s := by
  classical
  constructor
  · intro hpos; let b₂ := stdOrthonormalBasis ℂ H₂
    have hchoi := (hilbertChoiOperator_isPositive_iff_choiMatrix_nonneg b₁ b₂ Φ).mp hpos
    obtain ⟨Kmat, hKmat⟩ := (CStarMatrix.choiMatrix_nonneg_iff_exists_kraus _).mp hchoi
    let ι' := ι × Fin (Module.finrank ℂ H₂)
    let m := Fintype.card ι'; let e : ι' ≃ Fin m := Fintype.equivFin ι'
    let K : Fin m → H₂ →L[ℂ] H₁ := fun s ↦ LinearMap.toContinuousLinearMap
      (b₂.toBasis.constr ℂ fun β ↦ ∑ i : ι, Kmat (e.symm s) i β • b₁ i)
    refine ⟨m, K, fun a ↦ eq_of_forall_inner b₂ fun α β ↦ ?_⟩
    have hK_apply (s : Fin m) (γ : Fin (Module.finrank ℂ H₂)) :
        K s (b₂ γ) = ∑ i : ι, Kmat (e.symm s) i γ • b₁ i := by
      change (b₂.toBasis.constr ℂ fun δ ↦ ∑ i : ι, Kmat (e.symm s) i δ • b₁ i) (b₂ γ) = _; simp
    have hsum_eq :
        ⟪b₂ α, (∑ s : Fin m, (K s).adjoint ∘L a ∘L K s) (b₂ β)⟫_ℂ =
          (∑ t : ι', ((Kmat t).conjTranspose * ContinuousLinearMap.toCStarMatrixOrthonormal b₁ a *
            Kmat t : CStarMatrix _ _ ℂ)) α β := by
      simp only [sum_apply, ContinuousLinearMap.comp_apply, inner_sum, CStarMatrix.sum_apply]
      refine Fintype.sum_equiv e.symm _ _ fun s ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_right, hK_apply, hK_apply]
      simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        starRingEnd_apply, CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply,
        ContinuousLinearMap.toCStarMatrixOrthonormal_apply]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_eq, ← hKmat (ContinuousLinearMap.toCStarMatrixOrthonormal b₁ a)]
    change ⟪b₂ α, Φ a (b₂ β)⟫_ℂ = ((ContinuousLinearMap.toCStarMatrixOrthonormal b₂)
      (Φ ((ContinuousLinearMap.toCStarMatrixOrthonormal b₁).symm
        (ContinuousLinearMap.toCStarMatrixOrthonormal b₁ a)))) α β
    rw [StarAlgEquiv.symm_apply_apply, ContinuousLinearMap.toCStarMatrixOrthonormal_apply]
  · rintro ⟨m, K, hK⟩
    have hΦ : Φ = ∑ s : Fin m, CStarAlgebra.compressionLinearMap
        (StarAlgHom.id ℂ (H₁ →L[ℂ] H₁)).toNonUnitalStarAlgHom (K s) := by
      ext a x
      simpa [CStarAlgebra.compressionLinearMap_apply] using
        congrArg (fun T : H₂ →L[ℂ] H₂ ↦ T x) (hK a)
    rw [hΦ, hilbertChoiOperator_sum]
    exact ContinuousLinearMap.isPositive_sum Finset.univ fun s _ ↦
      isPositive_hilbertChoiOperator_of_isStinespringDilation b₁
        (π := StarAlgHom.id ℂ (H₁ →L[ℂ] H₁)) (V := K s) fun _ ↦ rfl

end ChoiAndDilations

/-! ### Unitary conjugation one-parameter group and Jordan commutator splitting -/

section UnitaryConjugation

attribute [local instance] TauCeti.normedAlgebraRatOfReal

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- One-parameter unitary conjugation group
`unitaryConj t a b = exp (t • (I • a)) * b * exp (-t • (I • a))` on `H →L[ℂ] H`. -/
def unitaryConj (t : ℝ) (a : H →L[ℂ] H) : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) where
  toFun b := NormedSpace.exp (t • (Complex.I • a)) * b * NormedSpace.exp (-t • (Complex.I • a))
  map_add' _ _ := by simp only [mul_add, add_mul]
  map_smul' _ _ := by simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, RingHom.id_apply]

/-- Definitional formula for `LinearMap.unitaryConj`. -/
theorem unitaryConj_def (t : ℝ) (a : H →L[ℂ] H) :
    ⇑(unitaryConj t a) = fun b ↦
      NormedSpace.exp (t • (Complex.I • a)) * b * NormedSpace.exp (-t • (Complex.I • a)) := by
  rw [unitaryConj]; rfl

/-- Explicit evaluation formula for `LinearMap.unitaryConj`. -/
theorem unitaryConj_apply (t : ℝ) (a b : H →L[ℂ] H) :
    unitaryConj t a b =
      NormedSpace.exp (t • (Complex.I • a)) * b * NormedSpace.exp (-t • (Complex.I • a)) := by
  rw [unitaryConj_def]

/-- At `t = 0`, `unitaryConj 0 a` acts as the identity. -/
@[simp]
theorem unitaryConj_zero (a b : H →L[ℂ] H) : unitaryConj 0 a b = b := by simp [unitaryConj_apply]

/-- `unitaryConj t a` fixes the identity operator `1`. -/
@[simp]
theorem unitaryConj_one (t : ℝ) (a : H →L[ℂ] H) : unitaryConj t a 1 = 1 := by
  rw [unitaryConj_apply, mul_one, ← NormedSpace.exp_add_of_commute
    (((Commute.refl (Complex.I • a)).smul_left t).smul_right (-t)), ← add_smul, add_neg_cancel,
    zero_smul, NormedSpace.exp_zero]

/-- One-parameter group law `unitaryConj (s + t) a b = unitaryConj s a (unitaryConj t a b)`. -/
theorem unitaryConj_add (s t : ℝ) (a b : H →L[ℂ] H) :
    unitaryConj (s + t) a b = unitaryConj s a (unitaryConj t a b) := by
  simp only [unitaryConj_apply]
  have h1 : NormedSpace.exp ((s + t) • (Complex.I • a)) =
      NormedSpace.exp (s • (Complex.I • a)) * NormedSpace.exp (t • (Complex.I • a)) := by
    rw [add_smul]; exact NormedSpace.exp_add_of_commute
      (((Commute.refl (Complex.I • a)).smul_left s).smul_right t)
  have h2 : NormedSpace.exp (-(s + t) • (Complex.I • a)) =
      NormedSpace.exp (-t • (Complex.I • a)) * NormedSpace.exp (-s • (Complex.I • a)) := by
    rw [neg_add, add_comm (-s) (-t), add_smul]; exact NormedSpace.exp_add_of_commute
      (((Commute.refl (Complex.I • a)).smul_left (-t)).smul_right (-s))
  rw [h1, h2]; simp only [mul_assoc]

/-- `unitaryConj t a` is multiplicative on `H →L[ℂ] H`. -/
theorem unitaryConj_mul (t : ℝ) (a b c : H →L[ℂ] H) :
    unitaryConj t a (b * c) = unitaryConj t a b * unitaryConj t a c := by
  simp only [unitaryConj_apply]
  have hmid :
      NormedSpace.exp (-t • (Complex.I • a)) * NormedSpace.exp (t • (Complex.I • a)) = 1 := by
    rw [← NormedSpace.exp_add_of_commute
      (((Commute.refl (Complex.I • a)).smul_left (-t)).smul_right t), ← add_smul, neg_add_cancel,
      zero_smul, NormedSpace.exp_zero]
  calc NormedSpace.exp (t • (Complex.I • a)) * (b * c) * NormedSpace.exp (-t • (Complex.I • a))
      = NormedSpace.exp (t • (Complex.I • a)) * b * (NormedSpace.exp (-t • (Complex.I • a)) *
          NormedSpace.exp (t • (Complex.I • a))) * c * NormedSpace.exp (-t • (Complex.I • a)) := by
        simp only [hmid, mul_one, mul_assoc]
    _ = (NormedSpace.exp (t • (Complex.I • a)) * b * NormedSpace.exp (-t • (Complex.I • a))) *
          (NormedSpace.exp (t • (Complex.I • a)) * c * NormedSpace.exp (-t • (Complex.I • a))) := by
        simp only [mul_assoc]

/-- For self-adjoint `a`, `exp (t • (I • a))` is unitary. -/
theorem exp_smul_I_mem_unitary {a : H →L[ℂ] H} (ha : IsSelfAdjoint a) (t : ℝ) :
    NormedSpace.exp (t • (Complex.I • a)) ∈ unitary (H →L[ℂ] H) := by
  have hskew : Complex.I • a ∈ skewAdjoint (H →L[ℂ] H) := by
    rw [skewAdjoint.mem_iff, star_smul, Complex.star_def, Complex.conj_I, ha.star_eq, neg_smul]
  exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.smul_mem t hskew)

/-- For self-adjoint `a`, `star (exp (t • (I • a))) = exp (-t • (I • a))`. -/
theorem star_exp_smul_I {a : H →L[ℂ] H} (ha : IsSelfAdjoint a) (t : ℝ) :
    star (NormedSpace.exp (t • (Complex.I • a))) = NormedSpace.exp (-t • (Complex.I • a)) := by
  simpa [neg_smul] using
    TauCeti.star_exp_eq_exp_neg_of_exp_mem_unitary (exp_smul_I_mem_unitary ha t)

/-- For self-adjoint `a`, `unitaryConj t a` preserves adjoints (`star`). -/
theorem unitaryConj_star_of_isSelfAdjoint {a : H →L[ℂ] H} (ha : IsSelfAdjoint a)
    (t : ℝ) (b : H →L[ℂ] H) : unitaryConj t a (star b) = star (unitaryConj t a b) := by
  simp only [unitaryConj_apply, star_mul, star_exp_smul_I ha, neg_neg, mul_assoc]

/-- Derivative at `t = 0` of `t ↦ unitaryConj t a b`: `I • (a * b - b * a)`. -/
theorem hasDerivAt_unitaryConj_zero (a b : H →L[ℂ] H) :
    HasDerivAt (fun t : ℝ ↦ unitaryConj t a b) (Complex.I • (a * b - b * a)) 0 := by
  let x : H →L[ℂ] H := Complex.I • a
  have hf : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • x)) x 0 := by
    simpa using hasDerivAt_exp_smul_const x (0 : ℝ)
  have hg : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (-t • x)) (-x) 0 := by
    have h0 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • x)) x (-(0 : ℝ)) := by
      simpa using hasDerivAt_exp_smul_const x (0 : ℝ)
    have hg0 := h0.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ)); rw [neg_one_smul] at hg0; exact hg0
  have hmul := (hf.mul_const b).mul hg
  have hderiv : x * b * NormedSpace.exp (-(0 : ℝ) • x) +
      NormedSpace.exp ((0 : ℝ) • x) * b * (-x) = Complex.I • (a * b - b * a) := by
    simp only [neg_zero, zero_smul, NormedSpace.exp_zero, mul_one, one_mul, mul_neg, x,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    rw [← sub_eq_add_neg, ← smul_sub]
  rw [hderiv] at hmul
  exact hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
    simp [unitaryConj_apply, x])

section Intertwine

variable {H₁ : Type u} {K : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private lemma commutator_eq_of_intertwine_unitaryConj_aux
    {Φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (K →L[ℂ] K)} (hcont : Continuous Φ)
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hinter : ∀ (t : ℝ) (a : H₁ →L[ℂ] H₁), IsSelfAdjoint a →
      Φ ∘ₗ unitaryConj (sgn * t) a = unitaryConj t (Φ a) ∘ₗ Φ)
    (a b : H₁ →L[ℂ] H₁) (ha : IsSelfAdjoint a) :
    Φ (a * b - b * a) = sgn • (Φ a * Φ b - Φ b * Φ a) := by
  let ΦL : (H₁ →L[ℂ] H₁) →L[ℝ] (K →L[ℂ] K) := ⟨Φ.restrictScalars ℝ, hcont⟩
  have hlhs0 : HasDerivAt (fun t : ℝ ↦ unitaryConj (sgn * t) a b)
      (sgn • (Complex.I • (a * b - b * a))) 0 :=
    (hasDerivAt_unitaryConj_zero a b).scomp_of_eq 0
      (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul sgn) (mul_zero sgn).symm
  have hlhs : HasDerivAt (fun t : ℝ ↦ Φ (unitaryConj (sgn * t) a b))
      (Φ (sgn • (Complex.I • (a * b - b * a)))) 0 := ΦL.hasFDerivAt.comp_hasDerivAt 0 hlhs0
  have heq : (fun t : ℝ ↦ Φ (unitaryConj (sgn * t) a b)) =
      (fun t : ℝ ↦ unitaryConj t (Φ a) (Φ b)) := by
    ext1 t; exact DFunLike.congr_fun (hinter t a ha) b
  have hderiv : Φ (sgn • (Complex.I • (a * b - b * a))) = Complex.I • (Φ a * Φ b - Φ b * Φ a) :=
    (heq ▸ hlhs).unique (hasDerivAt_unitaryConj_zero (Φ a) (Φ b))
  have hI : (sgn : ℂ) • (Complex.I • Φ (a * b - b * a)) =
      Complex.I • (Φ a * Φ b - Φ b * Φ a) := by
    simpa [Complex.real_smul, map_smul] using hderiv
  have hI2 (z : K →L[ℂ] K) : -Complex.I • (Complex.I • z) = z := by
    rw [neg_smul, smul_smul, Complex.I_mul_I, neg_smul, one_smul, neg_neg]
  have hsgn_sq : (sgn : ℂ) * (sgn : ℂ) = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hmulI : (sgn : ℂ) • Φ (a * b - b * a) = Φ a * Φ b - Φ b * Φ a := by
    have h0 := congrArg (-Complex.I • ·) hI
    rwa [smul_comm (-Complex.I) (sgn : ℂ), hI2, hI2] at h0
  have hsgn_eq : Φ (a * b - b * a) = (sgn : ℂ) • ((sgn : ℂ) • Φ (a * b - b * a)) := by
    rw [smul_smul, hsgn_sq, one_smul]
  rw [hsgn_eq, hmulI, Complex.coe_smul]

/-- Differentiating unitary-conjugation intertwining at `t = 0` shows that a continuous
$\mathbb{C}$-linear map intertwining `unitaryConj (sgn * t) a` with `unitaryConj t (Φ a)` for
self-adjoint `a` satisfies `Φ (a * b - b * a) = sgn • (Φ a * Φ b - Φ b * Φ a)` for all
`a, b : H₁ →L[ℂ] H₁` (`sgn = 1` or `sgn = -1`). -/
theorem commutator_eq_of_intertwine_unitaryConj_of_continuous
    {Φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (K →L[ℂ] K)} (hcont : Continuous Φ)
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hinter : ∀ (t : ℝ) (a : H₁ →L[ℂ] H₁), IsSelfAdjoint a →
      Φ ∘ₗ unitaryConj (sgn * t) a = unitaryConj t (Φ a) ∘ₗ Φ)
    (a b : H₁ →L[ℂ] H₁) :
    Φ (a * b - b * a) = sgn • (Φ a * Φ b - Φ b * Φ a) := by
  have hdecomp : (ℜ a : H₁ →L[ℂ] H₁) + Complex.I • (ℑ a : H₁ →L[ℂ] H₁) = a :=
    realPart_add_I_smul_imaginaryPart a
  have h1 := commutator_eq_of_intertwine_unitaryConj_aux hcont hsgn hinter (ℜ a) b (ℜ a).prop
  have h2 := commutator_eq_of_intertwine_unitaryConj_aux hcont hsgn hinter (ℑ a) b (ℑ a).prop
  have hlhs : Φ (a * b - b * a) =
      Φ ((ℜ a : H₁ →L[ℂ] H₁) * b - b * (ℜ a : H₁ →L[ℂ] H₁)) +
        Complex.I • Φ ((ℑ a : H₁ →L[ℂ] H₁) * b - b * (ℑ a : H₁ →L[ℂ] H₁)) := by
    conv_lhs => rw [← hdecomp]
    rw [← map_smul, ← map_add]; congr 1
    simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]; abel
  have hrhs : sgn • (Φ a * Φ b - Φ b * Φ a) =
      sgn • (Φ (ℜ a) * Φ b - Φ b * Φ (ℜ a)) +
        Complex.I • (sgn • (Φ (ℑ a) * Φ b - Φ b * Φ (ℑ a))) := by
    conv_lhs => rw [← hdecomp]
    simp only [map_add, map_smul, add_mul, mul_add, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_sub, smul_add, smul_comm sgn Complex.I]; abel
  rw [hlhs, hrhs, h1, h2]

/-- Finite-dimensional unitary-conjugation intertwining yields commutator preservation or
reversal (`sgn = 1` or `sgn = -1`) for all `a, b : H₁ →L[ℂ] H₁`. -/
theorem commutator_eq_of_intertwine_unitaryConj [FiniteDimensional ℂ H₁]
    (Φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (K →L[ℂ] K)) {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hinter : ∀ (t : ℝ) (a : H₁ →L[ℂ] H₁), IsSelfAdjoint a →
      Φ ∘ₗ unitaryConj (sgn * t) a = unitaryConj t (Φ a) ∘ₗ Φ)
    (a b : H₁ →L[ℂ] H₁) : Φ (a * b - b * a) = sgn • (Φ a * Φ b - Φ b * Φ a) := by
  have : FiniteDimensional ℝ (H₁ →L[ℂ] H₁) := Module.Finite.trans ℂ _
  exact commutator_eq_of_intertwine_unitaryConj_of_continuous
    (Φ.restrictScalars ℝ).continuous_of_finiteDimensional hsgn hinter a b

end Intertwine

end UnitaryConjugation

/-! ### Explicit `Fin 2` non-vacuity and sharpness witnesses -/

/-- Non-vacuity positive witness on `Fin 2`: the Hilbert–Choi operator of the identity channel on
`EuclideanSpace ℂ (Fin 2)` is positive. -/
theorem hilbertChoiOperator_id_isPositive_fin_two :
    (hilbertChoiOperator (EuclideanSpace.basisFun (Fin 2) ℂ)
      (LinearMap.id :
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ] _)).IsPositive :=
  isPositive_hilbertChoiOperator_of_isStinespringDilation (EuclideanSpace.basisFun (Fin 2) ℂ)
    (π := StarAlgHom.id ℂ _) (V := ContinuousLinearMap.id ℂ _) fun _ ↦ by
      simp [ContinuousLinearMap.adjoint_id]

/-- Non-vacuity negative witness on `Fin 2`: the Hilbert–Choi operator of computational-basis
transposition on `EuclideanSpace ℂ (Fin 2)` fails positivity. -/
theorem not_hilbertChoiOperator_basisTranspose_isPositive_fin_two :
    ¬ (hilbertChoiOperator (EuclideanSpace.basisFun (Fin 2) ℂ)
        (basisTranspose (EuclideanSpace.basisFun (Fin 2) ℂ))).IsPositive := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  rw [hilbertChoiOperator_isPositive_iff_choiMatrix_nonneg b b]
  have heq :
      ((ContinuousLinearMap.toCStarMatrixOrthonormal b).toAlgEquiv.toLinearMap ∘ₗ
          basisTranspose b ∘ₗ
          (ContinuousLinearMap.toCStarMatrixOrthonormal b).symm.toAlgEquiv.toLinearMap) =
        CStarMatrix.transposeLinearMap (Fin 2) := by
    ext X i j
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, StarAlgEquiv.coe_toAlgEquiv,
      CStarMatrix.transposeLinearMap_apply, CStarMatrix.transpose_apply]
    rw [ContinuousLinearMap.toCStarMatrixOrthonormal_apply, basisTranspose_apply_inner,
      ContinuousLinearMap.inner_toCStarMatrixOrthonormal_symm]
  rw [heq]; exact CStarMatrix.not_choiMatrix_transposeLinearMap_nonneg

end LinearMap

namespace VonNeumannAlgebra

variable {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [Ring B] [StarRing B] [Algebra ℂ B]

/-- A Jordan $\star$-homomorphism preserving commutators is a non-unital $\star$-homomorphism. -/
theorem isNonUnitalStarHom_of_isJordanStarHom_of_commutator {Φ : A →ₗ[ℂ] B}
    (hΦ : IsJordanStarHom Φ) (hcomm : ∀ a b : A, Φ (a * b - b * a) = Φ a * Φ b - Φ b * Φ a) :
    IsNonUnitalStarHom Φ := by
  refine ⟨hΦ.1, fun a b ↦ ?_⟩
  have hsum : Φ ((a * b + b * a) + (a * b - b * a)) = (2 : ℂ) • (Φ a * Φ b) := by
    rw [map_add, hΦ.map_anticommutator a b, hcomm a b, two_smul ℂ]; abel
  have h2 : (2 : ℂ) • (a * b) = (a * b + b * a) + (a * b - b * a) := by rw [two_smul ℂ]; abel
  rw [← h2, map_smul] at hsum; simpa [smul_smul] using congrArg ((2⁻¹ : ℂ) • ·) hsum

/-- A Jordan $\star$-homomorphism reversing commutators is a non-unital
$\star$-anti-homomorphism. -/
theorem isNonUnitalStarAntiHom_of_isJordanStarHom_of_commutator {Φ : A →ₗ[ℂ] B}
    (hΦ : IsJordanStarHom Φ) (hcomm : ∀ a b : A, Φ (a * b - b * a) = -(Φ a * Φ b - Φ b * Φ a)) :
    IsNonUnitalStarAntiHom Φ := by
  refine ⟨hΦ.1, fun a b ↦ ?_⟩
  have hdiff : Φ ((a * b + b * a) - (b * a - a * b)) = (2 : ℂ) • (Φ b * Φ a) := by
    rw [map_sub, hΦ.map_anticommutator a b, hcomm b a, two_smul ℂ]; abel
  have h2 : (2 : ℂ) • (a * b) = (a * b + b * a) - (b * a - a * b) := by rw [two_smul ℂ]; abel
  rw [← h2, map_smul] at hdiff; simpa [smul_smul] using congrArg ((2⁻¹ : ℂ) • ·) hdiff

end VonNeumannAlgebra

end
