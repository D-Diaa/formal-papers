module

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Bipartite Complex and Real Tensors with the Einstein Contraction Product

This module develops bipartite order-`(M + N)` real and complex Euclidean tensors
`BipartiteTensor 𝕜 I J := EuclideanSpace 𝕜 (MultiIdx M I × MultiIdx N J)` (where
`MultiIdx M I := (m : Fin M) → Fin (I m)` and `𝕜` is an `RCLike` field), equipped with:

1. **Order-`(M + N)` isometric reindexing** (`splitMultiIdxEquiv`, `toOrderAddTensor`) and
   canonical matrix and Euclidean linear map unfoldings (`toMatrix`, `ofMatrix`,
   `toEuclideanLin`).
2. **Einstein contraction algebra**: conjugate transpose (`conjTranspose`), bipartite contraction
   product `mul` (`\star_N`), identity tensor (`one`), and rank-one outer products (`rankOne`),
   together with associativity, bilinearity, inner-product contraction laws (`rankOne_mul_rankOne`),
   and completeness of orthonormal rank-one decompositions (`sum_rankOne_orthonormalBasis`).
3. **Operator-theoretic predicates**: Hermitian (`IsHermitian`), positive semidefinite
   (`IsPosSemidef`), positive definite (`IsPosDef`), unitary (`IsUnitary`, inducing a linear
   isometry equivalence `IsUnitary.toLinearIsometryEquiv`), and orthogonal projections (`IsProj`,
   inducing `IsStarProjection P.toEuclideanLin`).
4. **Spectral theory and continuous functional calculus**: decreasingly ordered eigenvalues
   `IsHermitian.eigenvalues₀`, Weyl operator-norm perturbation bounds
   (`IsHermitian.abs_eigenvalues₀_sub_le_opNorm`), continuity and Borel measurability
   (`continuous_eigenvalues₀`, `measurable_eigenvalues₀`), spectral eigen-decomposition
   (`IsHermitian.exists_eigenDecomp`), and the continuous functional calculus `cfcTensor` with
   spectral sum expansion (`cfcTensor_eq_sum_of_eigenDecomp`), continuity on Hermitian tensors
   (`continuousOn_cfcTensor`), and Borel measurability (`measurable_cfcTensor`).
5. **Order-4 witness**: `orderFourHermitianWitness` on `(Fin 2 → Fin 2) × (Fin 2 → Fin 2)`,
   witnessing a non-diagonal complex Hermitian positive-definite order-4 tensor.

## Main declarations

* `BipartiteTensor.MultiIdx`, `BipartiteTensor`, `BipartiteTensor.splitMultiIdxEquiv`,
  `BipartiteTensor.toOrderAddTensor`: multi-index tuples, bipartite tensors, and isometric
  equivalence to order-`(M + N)` Euclidean tensors.
* `BipartiteTensor.toMatrix`, `BipartiteTensor.ofMatrix`, `BipartiteTensor.toEuclideanLin`:
  matrix and Euclidean operator unfoldings.
* `BipartiteTensor.conjTranspose`, `BipartiteTensor.mul`, `BipartiteTensor.one`,
  `BipartiteTensor.rankOne`, `BipartiteTensor.rankOne_mul_rankOne`,
  `BipartiteTensor.sum_rankOne_orthonormalBasis`: Einstein contraction product and rank-one outer
  products.
* `BipartiteTensor.IsHermitian`, `BipartiteTensor.IsPosSemidef`, `BipartiteTensor.IsPosDef`,
  `BipartiteTensor.IsUnitary`, `BipartiteTensor.IsUnitary.toLinearIsometryEquiv`,
  `BipartiteTensor.IsProj`, `BipartiteTensor.IsProj.isStarProjection_toEuclideanLin`:
  bipartite tensor predicates and operator bridges.
* `BipartiteTensor.IsHermitian.eigenvalues₀`, `BipartiteTensor.IsHermitian.eigenvalues₀_antitone`,
  `BipartiteTensor.IsHermitian.abs_eigenvalues₀_sub_le_opNorm`,
  `BipartiteTensor.continuous_eigenvalues₀`, `BipartiteTensor.measurable_eigenvalues₀`,
  `BipartiteTensor.eigenvalues₀_pos_of_isPosDef`, `BipartiteTensor.IsHermitian.exists_eigenDecomp`:
  ordered eigenvalues, perturbation stability, and spectral decomposition.
* `BipartiteTensor.cfcTensor`, `BipartiteTensor.cfcTensor_eq_sum_of_eigenDecomp`,
  `BipartiteTensor.cfcTensor_id`, `BipartiteTensor.cfcTensor_const`,
  `BipartiteTensor.measurable_cfcTensor`, `BipartiteTensor.continuousOn_cfcTensor`:
  continuous functional calculus on bipartite Hermitian tensors.
* `BipartiteTensor.orderFourHermitianWitness`: explicit non-diagonal complex Hermitian
  positive-definite order-4 tensor witness on `Fin 2 × Fin 2`.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013),
  Chapters 2, 4, and 7.
* T. G. Kolda and B. W. Bader, *Tensor Decompositions and Applications*, SIAM Review 51 (2009),
  455–500.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace BipartiteTensor

/-- Multi-index tuple `(m : Fin M) → Fin (I m)` of mode dimensions `I : Fin M → ℕ`. -/
abbrev MultiIdx (M : ℕ) (I : Fin M → ℕ) := (m : Fin M) → Fin (I m)

end BipartiteTensor

/-- Bipartite order-`(M + N)` tensor over `𝕜` with row mode dimensions `I : Fin M → ℕ` and column
mode dimensions `J : Fin N → ℕ`. -/
abbrev BipartiteTensor (𝕜 : Type*) {M N : ℕ} (I : Fin M → ℕ) (J : Fin N → ℕ) :=
  EuclideanSpace 𝕜 (BipartiteTensor.MultiIdx M I × BipartiteTensor.MultiIdx N J)

namespace BipartiteTensor

/-! ### 1. Order-`(M + N)` Index Equivalence and Isometric Reindexing -/

/-- Canonical equivalence splitting a bipartite multi-index pair
`(i, j) : MultiIdx M I × MultiIdx N J` into a single order-`(M + N)` multi-index
`(k : Fin (M + N)) → Fin (Fin.append I J k)`. -/
def splitMultiIdxEquiv {M N : ℕ} (I : Fin M → ℕ) (J : Fin N → ℕ) :
    MultiIdx M I × MultiIdx N J ≃ ((k : Fin (M + N)) → Fin (Fin.append I J k)) where
  toFun p := Fin.addCases (motive := fun k ↦ Fin (Fin.append I J k))
    (fun m ↦ Fin.cast (Fin.append_left I J m).symm (p.1 m))
    (fun n ↦ Fin.cast (Fin.append_right I J n).symm (p.2 n))
  invFun f :=
    (fun m ↦ Fin.cast (Fin.append_left I J m) (f (Fin.castAdd N m)),
     fun n ↦ Fin.cast (Fin.append_right I J n) (f (Fin.natAdd M n)))
  left_inv p := by
    ext m
    · simp [Fin.addCases_left]
    · simp [Fin.addCases_right]
  right_inv f := by
    funext k
    refine Fin.addCases (fun m ↦ ?_) (fun n ↦ ?_) k
    · apply Fin.ext
      simp [Fin.addCases_left]
    · apply Fin.ext
      simp [Fin.addCases_right]

/-- Left-mode coordinate value of `splitMultiIdxEquiv I J`. -/
@[simp]
theorem splitMultiIdxEquiv_apply_castAdd {M N : ℕ} (I : Fin M → ℕ) (J : Fin N → ℕ)
    (p : MultiIdx M I × MultiIdx N J) (m : Fin M) :
    (splitMultiIdxEquiv I J p (Fin.castAdd N m) : ℕ) = p.1 m := by
  simp [splitMultiIdxEquiv, Fin.addCases_left]

/-- Right-mode coordinate value of `splitMultiIdxEquiv I J`. -/
@[simp]
theorem splitMultiIdxEquiv_apply_natAdd {M N : ℕ} (I : Fin M → ℕ) (J : Fin N → ℕ)
    (p : MultiIdx M I × MultiIdx N J) (n : Fin N) :
    (splitMultiIdxEquiv I J p (Fin.natAdd M n) : ℕ) = p.2 n := by
  simp [splitMultiIdxEquiv, Fin.addCases_right]

/-- First component of `(splitMultiIdxEquiv I J).symm f`. -/
@[simp]
theorem splitMultiIdxEquiv_symm_fst {M N : ℕ} (I : Fin M → ℕ) (J : Fin N → ℕ)
    (f : (k : Fin (M + N)) → Fin (Fin.append I J k)) (m : Fin M) :
    ((splitMultiIdxEquiv I J).symm f).1 m =
      Fin.cast (Fin.append_left I J m) (f (Fin.castAdd N m)) :=
  rfl

/-- Second component of `(splitMultiIdxEquiv I J).symm f`. -/
@[simp]
theorem splitMultiIdxEquiv_symm_snd {M N : ℕ} (I : Fin M → ℕ) (J : Fin N → ℕ)
    (f : (k : Fin (M + N)) → Fin (Fin.append I J k)) (n : Fin N) :
    ((splitMultiIdxEquiv I J).symm f).2 n =
      Fin.cast (Fin.append_right I J n) (f (Fin.natAdd M n)) :=
  rfl

/-- Canonical linear isometry equivalence identifying a bipartite tensor `BipartiteTensor 𝕜 I J`
with an order-`(M + N)` Euclidean tensor on `Fin.append I J`. -/
noncomputable def toOrderAddTensor {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    (I : Fin M → ℕ) (J : Fin N → ℕ) :
    BipartiteTensor 𝕜 I J ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 ((k : Fin (M + N)) → Fin (Fin.append I J k)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 (splitMultiIdxEquiv I J)

/-- Coordinate evaluation of `toOrderAddTensor I J X`. -/
@[simp, grind =]
theorem toOrderAddTensor_apply {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ} (I : Fin M → ℕ) (J : Fin N → ℕ)
    (X : BipartiteTensor 𝕜 I J) (idx : (k : Fin (M + N)) → Fin (Fin.append I J k)) :
    toOrderAddTensor (𝕜 := 𝕜) I J X idx = X ((splitMultiIdxEquiv I J).symm idx) :=
  rfl

/-- Coordinate evaluation of `(toOrderAddTensor I J).symm Y`. -/
@[simp, grind =]
theorem toOrderAddTensor_symm_apply {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    (I : Fin M → ℕ) (J : Fin N → ℕ)
    (Y : EuclideanSpace 𝕜 ((k : Fin (M + N)) → Fin (Fin.append I J k)))
    (p : MultiIdx M I × MultiIdx N J) :
    (toOrderAddTensor (𝕜 := 𝕜) I J).symm Y p = Y (splitMultiIdxEquiv I J p) := by
  simp [toOrderAddTensor, LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

/-- `toOrderAddTensor` preserves Euclidean norms. -/
theorem norm_toOrderAddTensor {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ} (I : Fin M → ℕ) (J : Fin N → ℕ)
    (X : BipartiteTensor 𝕜 I J) : ‖toOrderAddTensor (𝕜 := 𝕜) I J X‖ = ‖X‖ :=
  (toOrderAddTensor I J).norm_map X

/-- `toOrderAddTensor` preserves inner products. -/
theorem inner_toOrderAddTensor {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ} (I : Fin M → ℕ) (J : Fin N → ℕ)
    (X Y : BipartiteTensor 𝕜 I J) :
    ⟪toOrderAddTensor (𝕜 := 𝕜) I J X, toOrderAddTensor (𝕜 := 𝕜) I J Y⟫_𝕜 = ⟪X, Y⟫_𝕜 :=
  (toOrderAddTensor I J).inner_map_map X Y

/-! ### 2. Matrix and Euclidean Operator Unfoldings -/

section MatrixUnfolding

variable {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ} {I : Fin M → ℕ} {J : Fin N → ℕ}

/-- Unfolds a bipartite tensor `X : BipartiteTensor 𝕜 I J` into a matrix
`Matrix (MultiIdx M I) (MultiIdx N J) 𝕜`. -/
def toMatrix : BipartiteTensor 𝕜 I J →ₗ[𝕜] Matrix (MultiIdx M I) (MultiIdx N J) 𝕜 where
  toFun X := Matrix.of fun i j ↦ X (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Folds a matrix `A : Matrix (MultiIdx M I) (MultiIdx N J) 𝕜` into a bipartite tensor
`BipartiteTensor 𝕜 I J`. -/
def ofMatrix : Matrix (MultiIdx M I) (MultiIdx N J) 𝕜 →ₗ[𝕜] BipartiteTensor 𝕜 I J where
  toFun A := WithLp.toLp 2 fun p ↦ A p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Entry `(i, j)` of `X.toMatrix` equals `X (i, j)`. -/
@[simp, grind =]
theorem toMatrix_apply (X : BipartiteTensor 𝕜 I J) (i : MultiIdx M I) (j : MultiIdx N J) :
    X.toMatrix i j = X (i, j) :=
  rfl

/-- Entry `p` of `ofMatrix A` equals `A p.1 p.2`. -/
@[simp, grind =]
theorem ofMatrix_apply (A : Matrix (MultiIdx M I) (MultiIdx N J) 𝕜)
    (p : MultiIdx M I × MultiIdx N J) :
    ofMatrix A p = A p.1 p.2 :=
  rfl

/-- `toMatrix` is left inverse to `ofMatrix`. -/
@[simp]
theorem toMatrix_ofMatrix (A : Matrix (MultiIdx M I) (MultiIdx N J) 𝕜) :
    (ofMatrix A).toMatrix = A :=
  rfl

/-- `ofMatrix` is left inverse to `toMatrix`. -/
@[simp]
theorem ofMatrix_toMatrix (X : BipartiteTensor 𝕜 I J) :
    ofMatrix X.toMatrix = X :=
  rfl

/-- `toMatrix` is injective. -/
theorem toMatrix_injective : Function.Injective (toMatrix (𝕜 := 𝕜) (I := I) (J := J)) :=
  fun _ _ h ↦ by simpa using congrArg ofMatrix h

/-- Two bipartite tensors are equal if and only if their matrix unfoldings agree. -/
@[simp]
theorem toMatrix_inj {X Y : BipartiteTensor 𝕜 I J} : X.toMatrix = Y.toMatrix ↔ X = Y :=
  toMatrix_injective.eq_iff

/-- `ofMatrix` is injective. -/
theorem ofMatrix_injective : Function.Injective (ofMatrix (𝕜 := 𝕜) (I := I) (J := J)) :=
  fun _ _ h ↦ by simpa using congrArg toMatrix h

/-- Two matrices fold to the same bipartite tensor if and only if they are equal. -/
@[simp]
theorem ofMatrix_inj {A B : Matrix (MultiIdx M I) (MultiIdx N J) 𝕜} :
    ofMatrix A = ofMatrix B ↔ A = B :=
  ofMatrix_injective.eq_iff

/-- `toMatrix` is continuous. -/
@[continuity, fun_prop]
theorem continuous_toMatrix : Continuous (toMatrix (𝕜 := 𝕜) (I := I) (J := J)) :=
  continuous_matrix fun i j ↦ PiLp.continuous_apply 2 _ (i, j)

/-- `ofMatrix` is continuous. -/
@[continuity, fun_prop]
theorem continuous_ofMatrix : Continuous (ofMatrix (𝕜 := 𝕜) (I := I) (J := J)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p ↦ continuous_id.matrix_elem p.1 p.2)

/-- `toMatrix` is Borel measurable. -/
@[fun_prop]
theorem measurable_toMatrix : Measurable (toMatrix (𝕜 := 𝕜) (I := I) (J := J)) :=
  Matrix.measurable_iff.mpr fun i j ↦ (PiLp.continuous_apply 2 _ (i, j)).measurable

/-- `ofMatrix` is Borel measurable. -/
@[fun_prop]
theorem measurable_ofMatrix : Measurable (ofMatrix (𝕜 := 𝕜) (I := I) (J := J)) :=
  (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply)

/-- Euclidean linear operator induced by a bipartite tensor `X : BipartiteTensor 𝕜 I J`. -/
noncomputable def toEuclideanLin :
    BipartiteTensor 𝕜 I J →ₗ[𝕜]
      (EuclideanSpace 𝕜 (MultiIdx N J) →ₗ[𝕜] EuclideanSpace 𝕜 (MultiIdx M I)) :=
  (Matrix.toEuclideanLin (𝕜 := 𝕜)).toLinearMap.comp toMatrix

/-- Definitional expansion of `X.toEuclideanLin` as `X.toMatrix.toEuclideanLin`. -/
theorem toEuclideanLin_eq (X : BipartiteTensor 𝕜 I J) :
    X.toEuclideanLin = X.toMatrix.toEuclideanLin :=
  rfl

/-- Coordinate evaluation of `X.toEuclideanLin v`. -/
@[simp, grind =]
theorem toEuclideanLin_apply (X : BipartiteTensor 𝕜 I J) (v : EuclideanSpace 𝕜 (MultiIdx N J))
    (i : MultiIdx M I) :
    X.toEuclideanLin v i = ∑ j, X (i, j) * v j := by
  simp [toEuclideanLin_eq, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- `toEuclideanLin` is injective. -/
theorem toEuclideanLin_injective :
    Function.Injective (toEuclideanLin (𝕜 := 𝕜) (I := I) (J := J)) :=
  Matrix.toEuclideanLin.injective.comp toMatrix_injective

/-- Two bipartite tensors are equal if and only if they induce the same Euclidean linear map. -/
@[simp]
theorem toEuclideanLin_inj {X Y : BipartiteTensor 𝕜 I J} :
    X.toEuclideanLin = Y.toEuclideanLin ↔ X = Y :=
  toEuclideanLin_injective.eq_iff

end MatrixUnfolding

/-! ### 3. Einstein Contraction Algebra and Rank-One Outer Products -/

section Algebra

variable {𝕜 : Type*} [RCLike 𝕜] {M N L P : ℕ}
  {I : Fin M → ℕ} {J : Fin N → ℕ} {K : Fin L → ℕ} {Q : Fin P → ℕ}

/-- Conjugate transpose `Xᴴ : BipartiteTensor 𝕜 J I` of a bipartite tensor
`X : BipartiteTensor 𝕜 I J`. -/
def conjTranspose (X : BipartiteTensor 𝕜 I J) : BipartiteTensor 𝕜 J I :=
  ofMatrix X.toMatrixᴴ

/-- Coordinate formula for `X.conjTranspose`. -/
@[simp, grind =]
theorem conjTranspose_apply (X : BipartiteTensor 𝕜 I J) (j : MultiIdx N J) (i : MultiIdx M I) :
    X.conjTranspose (j, i) = star (X (i, j)) :=
  rfl

/-- Matrix unfolding of `X.conjTranspose`. -/
@[simp, grind =]
theorem toMatrix_conjTranspose (X : BipartiteTensor 𝕜 I J) :
    X.conjTranspose.toMatrix = X.toMatrixᴴ :=
  rfl

/-- Conjugate transpose is an involution. -/
@[simp]
theorem conjTranspose_conjTranspose (X : BipartiteTensor 𝕜 I J) :
    X.conjTranspose.conjTranspose = X :=
  toMatrix_inj.mp (Matrix.conjTranspose_conjTranspose X.toMatrix)

/-- Conjugate transpose distributes over addition. -/
@[simp]
theorem conjTranspose_add (X Y : BipartiteTensor 𝕜 I J) :
    (X + Y).conjTranspose = X.conjTranspose + Y.conjTranspose :=
  toMatrix_inj.mp (Matrix.conjTranspose_add X.toMatrix Y.toMatrix)

/-- Conjugate transpose is conjugate-linear under scalar multiplication. -/
@[simp]
theorem conjTranspose_smul (c : 𝕜) (X : BipartiteTensor 𝕜 I J) :
    (c • X).conjTranspose = star c • X.conjTranspose :=
  toMatrix_inj.mp (Matrix.conjTranspose_smul c X.toMatrix)

/-- Conjugate transpose of the zero tensor is zero. -/
@[simp]
theorem conjTranspose_zero : (0 : BipartiteTensor 𝕜 I J).conjTranspose = 0 :=
  toMatrix_inj.mp Matrix.conjTranspose_zero

/-- Conjugate transpose commutes with negation. -/
@[simp]
theorem conjTranspose_neg (X : BipartiteTensor 𝕜 I J) : (-X).conjTranspose = -X.conjTranspose :=
  toMatrix_inj.mp (Matrix.conjTranspose_neg X.toMatrix)

/-- Conjugate transpose distributes over subtraction. -/
@[simp]
theorem conjTranspose_sub (X Y : BipartiteTensor 𝕜 I J) :
    (X - Y).conjTranspose = X.conjTranspose - Y.conjTranspose :=
  toMatrix_inj.mp (Matrix.conjTranspose_sub X.toMatrix Y.toMatrix)

/-- The Euclidean operator of `X.conjTranspose` is the Hilbert-space adjoint of
`X.toEuclideanLin`. -/
theorem toEuclideanLin_conjTranspose (X : BipartiteTensor 𝕜 I J) :
    X.conjTranspose.toEuclideanLin = X.toEuclideanLin.adjoint :=
  Matrix.toEuclideanLin_conjTranspose_eq_adjoint X.toMatrix

/-- Einstein contraction product `X.mul Y : BipartiteTensor 𝕜 I K` of `X : BipartiteTensor 𝕜 I J`
and `Y : BipartiteTensor 𝕜 J K`, contracting over the `N`-mode middle multi-index
`j : MultiIdx N J`. -/
def mul (X : BipartiteTensor 𝕜 I J) (Y : BipartiteTensor 𝕜 J K) : BipartiteTensor 𝕜 I K :=
  ofMatrix (X.toMatrix * Y.toMatrix)

/-- Coordinate sum formula for the Einstein contraction product `X.mul Y`. -/
@[simp, grind =]
theorem mul_apply (X : BipartiteTensor 𝕜 I J) (Y : BipartiteTensor 𝕜 J K)
    (i : MultiIdx M I) (k : MultiIdx L K) :
    (X.mul Y) (i, k) = ∑ j, X (i, j) * Y (j, k) :=
  rfl

/-- Matrix unfolding of `X.mul Y`. -/
@[simp, grind =]
theorem toMatrix_mul (X : BipartiteTensor 𝕜 I J) (Y : BipartiteTensor 𝕜 J K) :
    (X.mul Y).toMatrix = X.toMatrix * Y.toMatrix :=
  rfl

/-- Associativity of the Einstein contraction product. -/
theorem mul_assoc (X : BipartiteTensor 𝕜 I J) (Y : BipartiteTensor 𝕜 J K)
    (Z : BipartiteTensor 𝕜 K Q) :
    (X.mul Y).mul Z = X.mul (Y.mul Z) :=
  toMatrix_inj.mp (Matrix.mul_assoc X.toMatrix Y.toMatrix Z.toMatrix)

/-- Left distributivity of the Einstein contraction product over addition. -/
theorem add_mul (X₁ X₂ : BipartiteTensor 𝕜 I J) (Y : BipartiteTensor 𝕜 J K) :
    (X₁ + X₂).mul Y = X₁.mul Y + X₂.mul Y :=
  toMatrix_inj.mp (Matrix.add_mul X₁.toMatrix X₂.toMatrix Y.toMatrix)

/-- Right distributivity of the Einstein contraction product over addition. -/
theorem mul_add (X : BipartiteTensor 𝕜 I J) (Y₁ Y₂ : BipartiteTensor 𝕜 J K) :
    X.mul (Y₁ + Y₂) = X.mul Y₁ + X.mul Y₂ :=
  toMatrix_inj.mp (Matrix.mul_add X.toMatrix Y₁.toMatrix Y₂.toMatrix)

/-- Left scalar compatibility of the Einstein contraction product. -/
theorem smul_mul (c : 𝕜) (X : BipartiteTensor 𝕜 I J) (Y : BipartiteTensor 𝕜 J K) :
    (c • X).mul Y = c • (X.mul Y) :=
  toMatrix_inj.mp (Matrix.smul_mul c X.toMatrix Y.toMatrix)

/-- Right scalar compatibility of the Einstein contraction product. -/
theorem mul_smul (X : BipartiteTensor 𝕜 I J) (c : 𝕜) (Y : BipartiteTensor 𝕜 J K) :
    X.mul (c • Y) = c • (X.mul Y) :=
  toMatrix_inj.mp (Matrix.mul_smul X.toMatrix c Y.toMatrix)

/-- Left zero absorption for the Einstein contraction product. -/
@[simp]
theorem zero_mul (Y : BipartiteTensor 𝕜 J K) : (0 : BipartiteTensor 𝕜 I J).mul Y = 0 :=
  toMatrix_inj.mp (Matrix.zero_mul Y.toMatrix)

/-- Right zero absorption for the Einstein contraction product. -/
@[simp]
theorem mul_zero (X : BipartiteTensor 𝕜 I J) : X.mul (0 : BipartiteTensor 𝕜 J K) = 0 :=
  toMatrix_inj.mp (Matrix.mul_zero X.toMatrix)

/-- Conjugate transpose reverses the order of the Einstein contraction product. -/
@[simp]
theorem conjTranspose_mul (X : BipartiteTensor 𝕜 I J) (Y : BipartiteTensor 𝕜 J K) :
    (X.mul Y).conjTranspose = Y.conjTranspose.mul X.conjTranspose :=
  toMatrix_inj.mp (Matrix.conjTranspose_mul X.toMatrix Y.toMatrix)

/-- Left distributivity of `mul` over finite sums. -/
theorem sum_mul {ι : Type*} (s : Finset ι) (X : ι → BipartiteTensor 𝕜 I J)
    (Y : BipartiteTensor 𝕜 J K) :
    (∑ i ∈ s, X i).mul Y = ∑ i ∈ s, (X i).mul Y :=
  toMatrix_inj.mp (by simp [Matrix.sum_mul])

/-- Right distributivity of `mul` over finite sums. -/
theorem mul_sum {ι : Type*} (X : BipartiteTensor 𝕜 I J) (s : Finset ι)
    (Y : ι → BipartiteTensor 𝕜 J K) :
    X.mul (∑ i ∈ s, Y i) = ∑ i ∈ s, X.mul (Y i) :=
  toMatrix_inj.mp (by simp [Matrix.mul_sum])

/-- `toEuclideanLin` sends Einstein contraction products to linear map composition. -/
theorem toEuclideanLin_mul (X : BipartiteTensor 𝕜 I J) (Y : BipartiteTensor 𝕜 J K) :
    (X.mul Y).toEuclideanLin = X.toEuclideanLin.comp Y.toEuclideanLin := by
  ext v i
  simp only [toEuclideanLin_apply, mul_apply, LinearMap.comp_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Bipartite identity tensor `one I : BipartiteTensor 𝕜 I I` for `I : Fin N → ℕ`. -/
def one (I : Fin N → ℕ) : BipartiteTensor 𝕜 I I :=
  ofMatrix 1

/-- Coordinate Kronecker-delta formula for `one I`. -/
@[simp, grind =]
theorem one_apply (I : Fin N → ℕ) (i j : MultiIdx N I) :
    (one (𝕜 := 𝕜) I) (i, j) = if i = j then 1 else 0 :=
  rfl

/-- Matrix unfolding of `one I`. -/
@[simp, grind =]
theorem toMatrix_one (I : Fin N → ℕ) : (one (𝕜 := 𝕜) I).toMatrix = 1 :=
  rfl

/-- Left identity law for the Einstein contraction product. -/
@[simp]
theorem one_mul (X : BipartiteTensor 𝕜 I J) : (one I).mul X = X :=
  toMatrix_inj.mp (Matrix.one_mul X.toMatrix)

/-- Right identity law for the Einstein contraction product. -/
@[simp]
theorem mul_one (X : BipartiteTensor 𝕜 I J) : X.mul (one J) = X :=
  toMatrix_inj.mp (Matrix.mul_one X.toMatrix)

/-- The bipartite identity tensor is self-adjoint. -/
@[simp]
theorem conjTranspose_one (I : Fin N → ℕ) : (one (𝕜 := 𝕜) I).conjTranspose = one I :=
  toMatrix_inj.mp Matrix.conjTranspose_one

/-- `one I` induces the identity operator on `EuclideanSpace 𝕜 (MultiIdx N I)`. -/
@[simp]
theorem toEuclideanLin_one (I : Fin N → ℕ) :
    (one (𝕜 := 𝕜) I).toEuclideanLin = LinearMap.id := by
  ext v i
  simp

/-- Rank-one outer product `u ⊗ v*` in `BipartiteTensor 𝕜 I J`. -/
def rankOne (u : EuclideanSpace 𝕜 (MultiIdx M I)) (v : EuclideanSpace 𝕜 (MultiIdx N J)) :
    BipartiteTensor 𝕜 I J :=
  ofMatrix (Matrix.of fun i j ↦ u i * star (v j))

/-- Coordinate formula for `rankOne u v`. -/
@[simp, grind =]
theorem rankOne_apply (u : EuclideanSpace 𝕜 (MultiIdx M I))
    (v : EuclideanSpace 𝕜 (MultiIdx N J)) (i : MultiIdx M I) (j : MultiIdx N J) :
    rankOne u v (i, j) = u i * star (v j) :=
  rfl

/-- Matrix unfolding of `rankOne u v`. -/
@[simp, grind =]
theorem toMatrix_rankOne (u : EuclideanSpace 𝕜 (MultiIdx M I))
    (v : EuclideanSpace 𝕜 (MultiIdx N J)) :
    (rankOne u v).toMatrix = Matrix.of fun i j ↦ u i * star (v j) :=
  rfl

/-- Conjugate transpose swaps the two factors of `rankOne`. -/
@[simp]
theorem rankOne_conjTranspose (u : EuclideanSpace 𝕜 (MultiIdx M I))
    (v : EuclideanSpace 𝕜 (MultiIdx N J)) :
    (rankOne u v).conjTranspose = rankOne v u := by
  ext ⟨j, i⟩
  simp [mul_comm]

/-- Left scalar linearity of `rankOne`. -/
@[simp]
theorem rankOne_smul_left (c : 𝕜) (u : EuclideanSpace 𝕜 (MultiIdx M I))
    (v : EuclideanSpace 𝕜 (MultiIdx N J)) :
    rankOne (c • u) v = c • rankOne u v := by
  ext ⟨i, j⟩
  simp only [rankOne_apply, PiLp.smul_apply, smul_eq_mul]
  exact _root_.mul_assoc _ _ _

/-- Right conjugate-scalar linearity of `rankOne`. -/
@[simp]
theorem rankOne_smul_right (u : EuclideanSpace 𝕜 (MultiIdx M I)) (c : 𝕜)
    (v : EuclideanSpace 𝕜 (MultiIdx N J)) :
    rankOne u (c • v) = star c • rankOne u v := by
  ext ⟨i, j⟩
  simp [mul_left_comm]

/-- Zero in the left argument of `rankOne`. -/
@[simp]
theorem rankOne_zero_left (v : EuclideanSpace 𝕜 (MultiIdx N J)) :
    rankOne (0 : EuclideanSpace 𝕜 (MultiIdx M I)) v = 0 := by
  ext ⟨i, j⟩
  simp

/-- Zero in the right argument of `rankOne`. -/
@[simp]
theorem rankOne_zero_right (u : EuclideanSpace 𝕜 (MultiIdx M I)) :
    rankOne u (0 : EuclideanSpace 𝕜 (MultiIdx N J)) = 0 := by
  ext ⟨i, j⟩
  simp

/-- Left additivity of `rankOne`. -/
theorem rankOne_add_left (u₁ u₂ : EuclideanSpace 𝕜 (MultiIdx M I))
    (v : EuclideanSpace 𝕜 (MultiIdx N J)) :
    rankOne (u₁ + u₂) v = rankOne u₁ v + rankOne u₂ v := by
  ext ⟨i, j⟩
  simp only [rankOne_apply, PiLp.add_apply]
  exact _root_.add_mul _ _ _

/-- Right additivity of `rankOne`. -/
theorem rankOne_add_right (u : EuclideanSpace 𝕜 (MultiIdx M I))
    (v₁ v₂ : EuclideanSpace 𝕜 (MultiIdx N J)) :
    rankOne u (v₁ + v₂) = rankOne u v₁ + rankOne u v₂ := by
  ext ⟨i, j⟩
  simp only [rankOne_apply, PiLp.add_apply, star_add]
  exact _root_.mul_add _ _ _

/-- Contraction of two rank-one tensors:
`(rankOne u v).mul (rankOne w z) = ⟪v, w⟫_𝕜 • rankOne u z`. -/
theorem rankOne_mul_rankOne (u : EuclideanSpace 𝕜 (MultiIdx M I))
    (v w : EuclideanSpace 𝕜 (MultiIdx N J)) (z : EuclideanSpace 𝕜 (MultiIdx L K)) :
    (rankOne u v).mul (rankOne w z) = ⟪v, w⟫_𝕜 • rankOne u z := by
  ext ⟨i, k⟩
  simp only [mul_apply, rankOne_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, starRingEnd_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Action of `rankOne u v` on a vector `w`: `(rankOne u v).toEuclideanLin w = ⟪v, w⟫_𝕜 • u`. -/
@[simp]
theorem toEuclideanLin_rankOne (u : EuclideanSpace 𝕜 (MultiIdx M I))
    (v w : EuclideanSpace 𝕜 (MultiIdx N J)) :
    (rankOne u v).toEuclideanLin w = ⟪v, w⟫_𝕜 • u := by
  ext i
  simp only [toEuclideanLin_apply, rankOne_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, starRingEnd_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Left contraction of a tensor `X` with a rank-one tensor `rankOne u v`. -/
@[simp]
theorem mul_rankOne (X : BipartiteTensor 𝕜 I J) (u : EuclideanSpace 𝕜 (MultiIdx N J))
    (v : EuclideanSpace 𝕜 (MultiIdx L K)) :
    X.mul (rankOne u v) = rankOne (X.toEuclideanLin u) v := by
  ext ⟨i, k⟩
  simp only [mul_apply, rankOne_apply, toEuclideanLin_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ (_root_.mul_assoc _ _ _).symm

/-- Right contraction of a rank-one tensor `rankOne u v` with a tensor `X`. -/
@[simp]
theorem rankOne_mul (u : EuclideanSpace 𝕜 (MultiIdx M I))
    (v : EuclideanSpace 𝕜 (MultiIdx N J)) (X : BipartiteTensor 𝕜 J K) :
    (rankOne u v).mul X = rankOne u (X.conjTranspose.toEuclideanLin v) := by
  ext ⟨i, k⟩
  simp only [mul_apply, rankOne_apply, toEuclideanLin_apply, conjTranspose_apply,
    star_sum, star_mul, star_star, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Completeness relation for any orthonormal basis `b` of `EuclideanSpace 𝕜 (MultiIdx N I)`:
`∑ i, rankOne (b i) (b i) = one I`. -/
theorem sum_rankOne_orthonormalBasis {N : ℕ} {I : Fin N → ℕ} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 (MultiIdx N I))) :
    ∑ i, rankOne (b i) (b i) = one I := by
  ext ⟨j, k⟩
  have hparseval :=
    b.sum_inner_mul_inner (PiLp.single 2 j (1 : 𝕜)) (PiLp.single 2 k (1 : 𝕜))
  have hleft (i : ι) : ⟪(PiLp.single 2 j (1 : 𝕜) : EuclideanSpace 𝕜 (MultiIdx N I)), b i⟫_𝕜 =
      b i j := by
    simp [PiLp.inner_apply, PiLp.single_apply]
  have hright (i : ι) : ⟪b i, (PiLp.single 2 k (1 : 𝕜) : EuclideanSpace 𝕜 (MultiIdx N I))⟫_𝕜 =
      star (b i k) := by
    simp [PiLp.inner_apply, PiLp.single_apply]
  have hsingle :
      ⟪(PiLp.single 2 j (1 : 𝕜) : EuclideanSpace 𝕜 (MultiIdx N I)),
        (PiLp.single 2 k (1 : 𝕜) : EuclideanSpace 𝕜 (MultiIdx N I))⟫_𝕜 =
        if j = k then (1 : 𝕜) else 0 := by
    simp [PiLp.inner_apply, PiLp.single_apply]
  simp_rw [hleft, hright, hsingle] at hparseval
  simpa [one_apply] using hparseval

end Algebra

/-! ### 4. Hermitian, Positive (Semi)definite, Unitary, and Projection Predicates -/

section Predicates

variable {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}

/-- A square bipartite tensor `A : BipartiteTensor 𝕜 I I` is Hermitian if its matrix unfolding is
Hermitian. -/
def IsHermitian (A : BipartiteTensor 𝕜 I I) : Prop :=
  A.toMatrix.IsHermitian

/-- Definitional equivalence for `BipartiteTensor.IsHermitian`. -/
theorem isHermitian_def (A : BipartiteTensor 𝕜 I I) :
    A.IsHermitian ↔ A.toMatrix.IsHermitian :=
  Iff.rfl

/-- A bipartite tensor `A` is Hermitian if and only if `A.conjTranspose = A`. -/
theorem isHermitian_iff_conjTranspose (A : BipartiteTensor 𝕜 I I) :
    A.IsHermitian ↔ A.conjTranspose = A := by
  rw [isHermitian_def, ← toMatrix_inj, toMatrix_conjTranspose]
  rfl

/-- For a Hermitian tensor `A`, `A.conjTranspose = A`. -/
theorem IsHermitian.conjTranspose_eq {A : BipartiteTensor 𝕜 I I} (hA : A.IsHermitian) :
    A.conjTranspose = A :=
  (isHermitian_iff_conjTranspose A).mp hA

/-- For a Hermitian tensor `A`, `A.toMatrix` is self-adjoint. -/
theorem IsHermitian.isSelfAdjoint {A : BipartiteTensor 𝕜 I I} (hA : A.IsHermitian) :
    IsSelfAdjoint A.toMatrix :=
  Matrix.isHermitian_iff_isSelfAdjoint.mp hA

/-- The zero tensor is Hermitian. -/
theorem isHermitian_zero : (0 : BipartiteTensor 𝕜 I I).IsHermitian :=
  Matrix.isHermitian_zero

/-- The bipartite identity tensor `one I` is Hermitian. -/
theorem isHermitian_one (I : Fin N → ℕ) : (one (𝕜 := 𝕜) I).IsHermitian :=
  Matrix.isHermitian_one

/-- Every rank-one tensor `rankOne u u` is Hermitian. -/
theorem isHermitian_rankOne_self (u : EuclideanSpace 𝕜 (MultiIdx N I)) :
    (rankOne u u).IsHermitian :=
  (isHermitian_iff_conjTranspose _).mpr (rankOne_conjTranspose u u)

/-- Sum of two Hermitian tensors is Hermitian. -/
theorem IsHermitian.add {A B : BipartiteTensor 𝕜 I I} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A + B).IsHermitian :=
  Matrix.IsHermitian.add hA hB

/-- Real scalar multiple `(r : 𝕜) • A` of a Hermitian tensor is Hermitian. -/
theorem IsHermitian.smul_real {A : BipartiteTensor 𝕜 I I} (hA : A.IsHermitian) (r : ℝ) :
    ((r : 𝕜) • A).IsHermitian := by
  rw [isHermitian_def, map_smul, ← RCLike.real_smul_eq_coe_smul]
  exact hA.smul (star_trivial r)

/-- Finite sum of Hermitian tensors is Hermitian. -/
theorem IsHermitian.sum {ι : Type*} (s : Finset ι) (A : ι → BipartiteTensor 𝕜 I I)
    (hA : ∀ i ∈ s, (A i).IsHermitian) :
    (∑ i ∈ s, A i).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHermitian_zero
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hA a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))

/-- A square bipartite tensor `A : BipartiteTensor 𝕜 I I` is positive semidefinite if its matrix
unfolding is positive semidefinite. -/
def IsPosSemidef (A : BipartiteTensor 𝕜 I I) : Prop :=
  A.toMatrix.PosSemidef

/-- Definitional equivalence for `BipartiteTensor.IsPosSemidef`. -/
theorem isPosSemidef_def (A : BipartiteTensor 𝕜 I I) :
    A.IsPosSemidef ↔ A.toMatrix.PosSemidef :=
  Iff.rfl

/-- Every positive semidefinite bipartite tensor is Hermitian. -/
theorem IsPosSemidef.isHermitian {A : BipartiteTensor 𝕜 I I} (hA : A.IsPosSemidef) :
    A.IsHermitian :=
  Matrix.PosSemidef.isHermitian hA

/-- The zero tensor is positive semidefinite. -/
theorem isPosSemidef_zero : (0 : BipartiteTensor 𝕜 I I).IsPosSemidef :=
  Matrix.PosSemidef.zero

/-- The bipartite identity tensor `one I` is positive semidefinite. -/
theorem isPosSemidef_one (I : Fin N → ℕ) : (one (𝕜 := 𝕜) I).IsPosSemidef :=
  Matrix.PosSemidef.one

/-- Every rank-one tensor `rankOne u u` is positive semidefinite. -/
theorem isPosSemidef_rankOne_self (u : EuclideanSpace 𝕜 (MultiIdx N I)) :
    (rankOne u u).IsPosSemidef := by
  rw [isPosSemidef_def, toMatrix_rankOne]
  exact Matrix.posSemidef_vecMulVec_self_star ⇑u

/-- For any bipartite tensor `X`, `X.conjTranspose.mul X` is positive semidefinite. -/
theorem isPosSemidef_conjTranspose_mul_self (X : BipartiteTensor 𝕜 I J) :
    (X.conjTranspose.mul X).IsPosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self X.toMatrix

/-- Sum of two positive semidefinite tensors is positive semidefinite. -/
theorem IsPosSemidef.add {A B : BipartiteTensor 𝕜 I I}
    (hA : A.IsPosSemidef) (hB : B.IsPosSemidef) :
    (A + B).IsPosSemidef :=
  Matrix.PosSemidef.add hA hB

/-- A square bipartite tensor `A : BipartiteTensor 𝕜 I I` is positive definite if its matrix
unfolding is positive definite. -/
def IsPosDef (A : BipartiteTensor 𝕜 I I) : Prop :=
  A.toMatrix.PosDef

/-- Definitional equivalence for `BipartiteTensor.IsPosDef`. -/
theorem isPosDef_def (A : BipartiteTensor 𝕜 I I) :
    A.IsPosDef ↔ A.toMatrix.PosDef :=
  Iff.rfl

/-- Every positive definite bipartite tensor is positive semidefinite. -/
theorem IsPosDef.isPosSemidef {A : BipartiteTensor 𝕜 I I} (hA : A.IsPosDef) :
    A.IsPosSemidef :=
  Matrix.PosDef.posSemidef hA

/-- Every positive definite bipartite tensor is Hermitian. -/
theorem IsPosDef.isHermitian {A : BipartiteTensor 𝕜 I I} (hA : A.IsPosDef) :
    A.IsHermitian :=
  Matrix.PosDef.isHermitian hA

/-- The bipartite identity tensor `one I` is positive definite. -/
theorem isPosDef_one (I : Fin N → ℕ) : (one (𝕜 := 𝕜) I).IsPosDef :=
  Matrix.PosDef.one

/-- Sum of a positive definite tensor and a positive semidefinite tensor is positive definite. -/
theorem IsPosDef.add_isPosSemidef {A B : BipartiteTensor 𝕜 I I}
    (hA : A.IsPosDef) (hB : B.IsPosSemidef) :
    (A + B).IsPosDef :=
  Matrix.PosDef.add_posSemidef hA hB

/-- A square bipartite tensor `U : BipartiteTensor 𝕜 I I` is unitary if its matrix unfolding lies
in `Matrix.unitaryGroup (MultiIdx N I) 𝕜`. -/
def IsUnitary (U : BipartiteTensor 𝕜 I I) : Prop :=
  U.toMatrix ∈ Matrix.unitaryGroup (MultiIdx N I) 𝕜

/-- Definitional equivalence for `BipartiteTensor.IsUnitary`. -/
theorem isUnitary_def (U : BipartiteTensor 𝕜 I I) :
    U.IsUnitary ↔ U.toMatrix ∈ Matrix.unitaryGroup (MultiIdx N I) 𝕜 :=
  Iff.rfl

/-- A unitary tensor satisfies `U.mul U.conjTranspose = one I`. -/
theorem IsUnitary.mul_conjTranspose {U : BipartiteTensor 𝕜 I I} (hU : U.IsUnitary) :
    U.mul U.conjTranspose = one I := by
  apply toMatrix_inj.mp
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU

/-- A unitary tensor satisfies `U.conjTranspose.mul U = one I`. -/
theorem IsUnitary.conjTranspose_mul {U : BipartiteTensor 𝕜 I I} (hU : U.IsUnitary) :
    U.conjTranspose.mul U = one I := by
  apply toMatrix_inj.mp
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU

/-- The bipartite identity tensor `one I` is unitary. -/
theorem isUnitary_one (I : Fin N → ℕ) : (one (𝕜 := 𝕜) I).IsUnitary :=
  Submonoid.one_mem _

/-- A unitary tensor `U : BipartiteTensor 𝕜 I I` induces a linear isometry equivalence on
`EuclideanSpace 𝕜 (MultiIdx N I)`. -/
noncomputable def IsUnitary.toLinearIsometryEquiv {U : BipartiteTensor 𝕜 I I} (hU : U.IsUnitary) :
    EuclideanSpace 𝕜 (MultiIdx N I) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (MultiIdx N I) where
  toLinearMap := U.toEuclideanLin
  invFun := U.conjTranspose.toEuclideanLin
  left_inv x := by
    change U.conjTranspose.toEuclideanLin (U.toEuclideanLin x) = x
    rw [← LinearMap.comp_apply, ← toEuclideanLin_mul, hU.conjTranspose_mul, toEuclideanLin_one,
      LinearMap.id_apply]
  right_inv x := by
    change U.toEuclideanLin (U.conjTranspose.toEuclideanLin x) = x
    rw [← LinearMap.comp_apply, ← toEuclideanLin_mul, hU.mul_conjTranspose, toEuclideanLin_one,
      LinearMap.id_apply]
  norm_map' x := by
    change ‖U.toEuclideanLin x‖ = ‖x‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), ← inner_self_eq_norm_sq (𝕜 := 𝕜),
      ← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose, ← LinearMap.comp_apply,
      ← toEuclideanLin_mul, hU.conjTranspose_mul, toEuclideanLin_one, LinearMap.id_apply]

/-- Forward action of `hU.toLinearIsometryEquiv`. -/
@[simp]
theorem IsUnitary.toLinearIsometryEquiv_apply {U : BipartiteTensor 𝕜 I I} (hU : U.IsUnitary)
    (x : EuclideanSpace 𝕜 (MultiIdx N I)) :
    hU.toLinearIsometryEquiv x = U.toEuclideanLin x :=
  rfl

/-- Inverse action of `hU.toLinearIsometryEquiv`. -/
@[simp]
theorem IsUnitary.toLinearIsometryEquiv_symm_apply {U : BipartiteTensor 𝕜 I I} (hU : U.IsUnitary)
    (x : EuclideanSpace 𝕜 (MultiIdx N I)) :
    hU.toLinearIsometryEquiv.symm x = U.conjTranspose.toEuclideanLin x :=
  rfl

/-- A square bipartite tensor `P : BipartiteTensor 𝕜 I I` is an orthogonal projection if it is
Hermitian and idempotent (`P.mul P = P`). -/
def IsProj (P : BipartiteTensor 𝕜 I I) : Prop :=
  P.IsHermitian ∧ P.mul P = P

/-- Definitional equivalence for `BipartiteTensor.IsProj`. -/
theorem isProj_def (P : BipartiteTensor 𝕜 I I) :
    P.IsProj ↔ P.IsHermitian ∧ P.mul P = P :=
  Iff.rfl

/-- An orthogonal projection tensor is Hermitian. -/
theorem IsProj.isHermitian {P : BipartiteTensor 𝕜 I I} (hP : P.IsProj) : P.IsHermitian :=
  hP.1

/-- An orthogonal projection tensor is idempotent under `mul`. -/
theorem IsProj.mul_self {P : BipartiteTensor 𝕜 I I} (hP : P.IsProj) : P.mul P = P :=
  hP.2

/-- A rank-one outer product `rankOne u u` of a unit vector `‖u‖ = 1` is an orthogonal
projection. -/
theorem isProj_rankOne_of_norm_eq_one {u : EuclideanSpace 𝕜 (MultiIdx N I)} (hu : ‖u‖ = 1) :
    (rankOne u u).IsProj := by
  refine ⟨isHermitian_rankOne_self u, ?_⟩
  rw [rankOne_mul_rankOne, inner_self_eq_norm_sq_to_K, hu]
  simp

/-- An orthogonal projection tensor `P` induces a star-projection operator `P.toEuclideanLin`. -/
theorem IsProj.isStarProjection_toEuclideanLin {P : BipartiteTensor 𝕜 I I} (hP : P.IsProj) :
    IsStarProjection P.toEuclideanLin := by
  rw [isStarProjection_iff]
  refine ⟨?_, ?_⟩
  · change P.toEuclideanLin.comp P.toEuclideanLin = P.toEuclideanLin
    rw [← toEuclideanLin_mul, hP.mul_self]
  · change P.toEuclideanLin.adjoint = P.toEuclideanLin
    rw [← toEuclideanLin_conjTranspose, hP.isHermitian.conjTranspose_eq]

end Predicates

/-! ### 5. Ordered Eigenvalues and Spectral Decomposition -/

section Spectral

variable {𝕜 : Type*} [RCLike 𝕜] {N : ℕ} {I : Fin N → ℕ}

/-- Decreasingly ordered eigenvalues of a Hermitian bipartite tensor `A : BipartiteTensor 𝕜 I I`. -/
noncomputable def IsHermitian.eigenvalues₀ {A : BipartiteTensor 𝕜 I I} (hA : A.IsHermitian) :
    Fin (Fintype.card (MultiIdx N I)) → ℝ :=
  Matrix.IsHermitian.eigenvalues₀ hA

/-- The ordered eigenvalues `hA.eigenvalues₀` are antitone (nonincreasing). -/
theorem IsHermitian.eigenvalues₀_antitone {A : BipartiteTensor 𝕜 I I} (hA : A.IsHermitian) :
    Antitone hA.eigenvalues₀ :=
  Matrix.IsHermitian.eigenvalues₀_antitone hA

section L2OpNorm

open scoped Matrix.Norms.L2Operator

private theorem abs_eigenvalues₀_sub_le_l2OpNorm_aux {A B : BipartiteTensor 𝕜 I I}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (k : Fin (Fintype.card (MultiIdx N I))) :
    |hA.eigenvalues₀ k - hB.eigenvalues₀ k| ≤ ‖A.toMatrix - B.toMatrix‖ :=
  Matrix.IsHermitian.abs_eigenvalues₀_sub_le_norm hA hB k

private theorem l2OpNorm_toMatrix_eq_opNorm {M : ℕ} {J : Fin M → ℕ}
    (X : BipartiteTensor 𝕜 J I) :
    ‖X.toMatrix‖ = ‖X.toEuclideanLin.toContinuousLinearMap‖ :=
  Matrix.l2_opNorm_def X.toMatrix

end L2OpNorm

/-- Weyl's perturbation bound for ordered eigenvalues of Hermitian bipartite tensors with respect to
the Euclidean operator norm. -/
theorem IsHermitian.abs_eigenvalues₀_sub_le_opNorm {A B : BipartiteTensor 𝕜 I I}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (k : Fin (Fintype.card (MultiIdx N I))) :
    |hA.eigenvalues₀ k - hB.eigenvalues₀ k| ≤ ‖(A - B).toEuclideanLin.toContinuousLinearMap‖ := by
  rw [← l2OpNorm_toMatrix_eq_opNorm, map_sub]
  exact abs_eigenvalues₀_sub_le_l2OpNorm_aux hA hB k

/-- Ordered Hermitian eigenvalues depend continuously on the tensor. -/
@[fun_prop]
theorem continuous_eigenvalues₀ :
    Continuous (fun A : {A : BipartiteTensor 𝕜 I I // A.IsHermitian} ↦ A.2.eigenvalues₀) := by
  let φ : {A : BipartiteTensor 𝕜 I I // A.IsHermitian} →
      {M : Matrix (MultiIdx N I) (MultiIdx N I) 𝕜 // M.IsHermitian} :=
    fun A ↦ ⟨A.1.toMatrix, A.2⟩
  have hφ : Continuous φ :=
    Continuous.subtype_mk (continuous_toMatrix.comp continuous_subtype_val) fun A ↦ A.2
  exact Matrix.continuous_eigenvalues₀.comp hφ

/-- Ordered Hermitian eigenvalues are Borel measurable on the subtype of Hermitian tensors. -/
@[fun_prop]
theorem measurable_eigenvalues₀ :
    Measurable (fun A : {A : BipartiteTensor 𝕜 I I // A.IsHermitian} ↦ A.2.eigenvalues₀) :=
  continuous_eigenvalues₀.measurable

/-- All ordered eigenvalues of a positive definite bipartite tensor are strictly positive. -/
theorem eigenvalues₀_pos_of_isPosDef {A : BipartiteTensor 𝕜 I I} (hA : A.IsPosDef)
    (k : Fin (Fintype.card (MultiIdx N I))) :
    0 < hA.isHermitian.eigenvalues₀ k := by
  have h := Matrix.PosDef.eigenvalues_pos hA
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (MultiIdx N I))) k)
  simpa only [IsHermitian.eigenvalues₀, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq] using h

/-- Dot-notation alias for `eigenvalues₀_pos_of_isPosDef`. -/
alias IsPosDef.eigenvalues₀_pos := eigenvalues₀_pos_of_isPosDef

/-- All ordered eigenvalues of a positive semidefinite bipartite tensor are nonnegative. -/
theorem eigenvalues₀_nonneg_of_isPosSemidef {A : BipartiteTensor 𝕜 I I} (hA : A.IsPosSemidef)
    (k : Fin (Fintype.card (MultiIdx N I))) :
    0 ≤ hA.isHermitian.eigenvalues₀ k :=
  Matrix.PosSemidef.eigenvalues₀_nonneg hA k

/-- Spectral eigen-decomposition of a Hermitian bipartite tensor `A`: there exists an orthonormal
basis `u` of `EuclideanSpace 𝕜 (MultiIdx N I)` such that
`A = ∑ k, (hA.eigenvalues₀ k : 𝕜) • rankOne (u k) (u k)` and each `u k` is an eigenvector with
eigenvalue `hA.eigenvalues₀ k`. -/
theorem IsHermitian.exists_eigenDecomp {A : BipartiteTensor 𝕜 I I} (hA : A.IsHermitian) :
    ∃ u : OrthonormalBasis (Fin (Fintype.card (MultiIdx N I))) 𝕜
      (EuclideanSpace 𝕜 (MultiIdx N I)),
      A = ∑ k, (hA.eigenvalues₀ k : 𝕜) • rankOne (u k) (u k) ∧
      ∀ k, A.toMatrix *ᵥ ⇑(u k) = (hA.eigenvalues₀ k : 𝕜) • ⇑(u k) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (MultiIdx N I)))
  let u : OrthonormalBasis (Fin (Fintype.card (MultiIdx N I))) 𝕜
      (EuclideanSpace 𝕜 (MultiIdx N I)) :=
    (Matrix.IsHermitian.eigenvectorBasis hA).reindex e.symm
  have heig : ∀ k, A.toMatrix *ᵥ ⇑(u k) = (hA.eigenvalues₀ k : 𝕜) • ⇑(u k) := by
    intro k
    have hk := Matrix.IsHermitian.mulVec_eigenvectorBasis hA (e k)
    have hev : Matrix.IsHermitian.eigenvalues hA (e k) = hA.eigenvalues₀ k := by
      simp [Matrix.IsHermitian.eigenvalues, e, IsHermitian.eigenvalues₀]
    rw [hev, RCLike.real_smul_eq_coe_smul (K := 𝕜)] at hk
    simpa only [u, OrthonormalBasis.reindex_apply, Equiv.symm_symm] using hk
  refine ⟨u, ?_, heig⟩
  calc
    A = A.mul (one I) := (mul_one A).symm
    _ = A.mul (∑ k, rankOne (u k) (u k)) := by rw [sum_rankOne_orthonormalBasis u]
    _ = ∑ k, A.mul (rankOne (u k) (u k)) := mul_sum A Finset.univ _
    _ = ∑ k, rankOne (A.toEuclideanLin (u k)) (u k) := by
          refine Finset.sum_congr rfl fun k _ ↦ mul_rankOne A (u k) (u k)
    _ = ∑ k, (hA.eigenvalues₀ k : 𝕜) • rankOne (u k) (u k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hlin : A.toEuclideanLin (u k) = (hA.eigenvalues₀ k : 𝕜) • u k := by
            ext i
            have hi := congrFun (heig k) i
            simpa only [toEuclideanLin_apply, Matrix.mulVec, dotProduct, toMatrix_apply,
              Pi.smul_apply, PiLp.smul_apply, smul_eq_mul] using hi
          rw [hlin, rankOne_smul_left]

end Spectral

/-! ### 6. Continuous Functional Calculus -/

section FunctionalCalculus

variable {𝕜 : Type*} [RCLike 𝕜] {N : ℕ} {I : Fin N → ℕ}

/-- Continuous functional calculus `cfcTensor f A` on square bipartite tensors. -/
noncomputable def cfcTensor (f : ℝ → ℝ) (A : BipartiteTensor 𝕜 I I) : BipartiteTensor 𝕜 I I :=
  ofMatrix (cfc f A.toMatrix)

/-- Definitional formula for `cfcTensor`. -/
theorem cfcTensor_def (f : ℝ → ℝ) (A : BipartiteTensor 𝕜 I I) :
    cfcTensor f A = ofMatrix (cfc f A.toMatrix) :=
  rfl

/-- Matrix unfolding of `cfcTensor f A`. -/
@[simp, grind =]
theorem toMatrix_cfcTensor (f : ℝ → ℝ) (A : BipartiteTensor 𝕜 I I) :
    (cfcTensor f A).toMatrix = cfc f A.toMatrix :=
  toMatrix_ofMatrix _

/-- `cfcTensor f A` is always Hermitian. -/
theorem isHermitian_cfcTensor (f : ℝ → ℝ) (A : BipartiteTensor 𝕜 I I) :
    (cfcTensor f A).IsHermitian := by
  rw [isHermitian_def, toMatrix_cfcTensor, Matrix.isHermitian_iff_isSelfAdjoint]
  exact cfc_predicate f A.toMatrix

private theorem toEuclideanLin_sum_rankOne_basis {ι : Type*} [Fintype ι]
    (u : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 (MultiIdx N I))) (g : ι → ℝ) (j : ι) :
    (∑ i, (g i : 𝕜) • rankOne (u i) (u i)).toEuclideanLin (u j) = (g j : 𝕜) • u j := by
  classical
  have hterm (i : ι) : (g i : 𝕜) • (rankOne (u i) (u i)).toEuclideanLin (u j) =
      if i = j then (g j : 𝕜) • u j else 0 := by
    rw [toEuclideanLin_rankOne, orthonormal_iff_ite.mp u.orthonormal i j]
    split_ifs with hij
    · subst hij; simp
    · simp
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, hterm,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Spectral sum formula for `cfcTensor f A` in any orthonormal eigen-decomposition
`A = ∑ i, (lam i : 𝕜) • rankOne (u i) (u i)`. -/
theorem cfcTensor_eq_sum_of_eigenDecomp {ι : Type*} [Fintype ι] (f : ℝ → ℝ)
    {A : BipartiteTensor 𝕜 I I} (u : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 (MultiIdx N I)))
    (lam : ι → ℝ) (hA : A = ∑ i, (lam i : 𝕜) • rankOne (u i) (u i)) :
    cfcTensor f A = ∑ i, (f (lam i) : 𝕜) • rankOne (u i) (u i) := by
  have hHerm : A.IsHermitian := by
    rw [hA]
    exact IsHermitian.sum Finset.univ _ fun i _ ↦ (isHermitian_rankOne_self (u i)).smul_real _
  have heig : ∀ j : ι, A.toEuclideanLin (u j) = (lam j : 𝕜) • u j := fun j ↦ by
    rw [hA]
    exact toEuclideanLin_sum_rankOne_basis u lam j
  apply toEuclideanLin_inj.mp
  refine u.toBasis.ext fun j ↦ ?_
  have hcfc : (cfcTensor f A).toEuclideanLin (u j) = (f (lam j) : 𝕜) • u j := by
    simpa [toEuclideanLin_eq, toMatrix_cfcTensor] using
      Matrix.IsHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul hHerm f (heig j)
  exact hcfc.trans (toEuclideanLin_sum_rankOne_basis u (fun i ↦ f (lam i)) j).symm

/-- Functional calculus of the identity function `id` recovers a Hermitian tensor `A`. -/
theorem cfcTensor_id {A : BipartiteTensor 𝕜 I I} (hA : A.IsHermitian) :
    cfcTensor id A = A := by
  change ofMatrix (cfc (fun x : ℝ ↦ x) A.toMatrix) = A
  rw [cfc_id' ℝ A.toMatrix hA.isSelfAdjoint, ofMatrix_toMatrix]

/-- Functional calculus of a constant function `fun _ ↦ c` on a Hermitian tensor yields
`(c : 𝕜) • one I`. -/
theorem cfcTensor_const (c : ℝ) {A : BipartiteTensor 𝕜 I I} (hA : A.IsHermitian) :
    cfcTensor (fun _ ↦ c) A = (c : 𝕜) • one I := by
  rw [cfcTensor_def, cfc_const c A.toMatrix hA.isSelfAdjoint, Algebra.algebraMap_eq_smul_one,
    RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul]
  rfl

/-- For continuous `f : ℝ → ℝ`, `cfcTensor f` is Borel measurable. -/
@[fun_prop]
theorem measurable_cfcTensor {f : ℝ → ℝ} (hf : Continuous f) :
    Measurable (cfcTensor f : BipartiteTensor 𝕜 I I → BipartiteTensor 𝕜 I I) :=
  measurable_ofMatrix.comp ((TauCeti.measurable_matrix_cfc hf).comp measurable_toMatrix)

/-- For continuous `f : ℝ → ℝ`, `cfcTensor f` is continuous on the set of Hermitian tensors. -/
theorem continuousOn_cfcTensor {f : ℝ → ℝ} (hf : Continuous f) :
    ContinuousOn (cfcTensor f : BipartiteTensor 𝕜 I I → BipartiteTensor 𝕜 I I)
      {A | A.IsHermitian} :=
  continuous_ofMatrix.comp_continuousOn
    ((TauCeti.continuousOn_matrix_cfc hf).comp continuous_toMatrix.continuousOn fun _ hA ↦ hA)

/-- Spectral indicator projector `cfcTensor (Ω.indicator 1) A` is an orthogonal projection. -/
theorem isProj_cfcTensor_indicator (A : BipartiteTensor 𝕜 I I) (Ω : Set ℝ) :
    (cfcTensor (Ω.indicator 1) A).IsProj := by
  refine ⟨isHermitian_cfcTensor _ A, ?_⟩
  apply toMatrix_inj.mp
  rw [toMatrix_mul, toMatrix_cfcTensor, ← cfc_mul _ _ _
    (A.toMatrix.finite_real_spectrum.continuousOn _)
    (A.toMatrix.finite_real_spectrum.continuousOn _)]
  exact cfc_congr fun x _ ↦ by by_cases hx : x ∈ Ω <;> simp [hx]

end FunctionalCalculus

/-! ### 7. Concrete Order-4 Hermitian Positive-Definite Witness -/

section Witnesses

/-- Non-parallel vector in `EuclideanSpace ℂ (MultiIdx 2 (fun _ : Fin 2 ↦ 2))` supported at
multi-indices `(0, 0)` and `(1, 1)`. -/
noncomputable def orderFourWitnessVec :
    EuclideanSpace ℂ (MultiIdx 2 (fun _ : Fin 2 ↦ 2)) :=
  PiLp.single 2 (fun _ : Fin 2 ↦ (0 : Fin 2)) (1 : ℂ) +
    PiLp.single 2 (fun _ : Fin 2 ↦ (1 : Fin 2)) (1 + Complex.I : ℂ)

/-- Concrete non-diagonal complex Hermitian positive-definite order-4 tensor on `Fin 2 × Fin 2`
(`I = fun _ : Fin 2 ↦ 2`), defined by `one _ + rankOne orderFourWitnessVec orderFourWitnessVec`. -/
noncomputable def orderFourHermitianWitness :
    BipartiteTensor ℂ (fun _ : Fin 2 ↦ 2) (fun _ : Fin 2 ↦ 2) :=
  one (fun _ : Fin 2 ↦ 2) + rankOne orderFourWitnessVec orderFourWitnessVec

/-- Off-diagonal entry `((0, 0), (1, 1))` of `orderFourHermitianWitness` equals `1 - I`. -/
theorem orderFourHermitianWitness_offDiag :
    orderFourHermitianWitness ((fun _ : Fin 2 ↦ (0 : Fin 2)), (fun _ : Fin 2 ↦ (1 : Fin 2))) =
      1 - Complex.I := by
  have hne : (fun _ : Fin 2 ↦ (0 : Fin 2)) ≠ (fun _ : Fin 2 ↦ (1 : Fin 2)) := by
    intro h
    have h0 := congrFun h 0
    simp at h0
  simp [orderFourHermitianWitness, orderFourWitnessVec, one_apply, rankOne_apply,
    hne, hne.symm, Complex.conj_I, sub_eq_add_neg]

/-- `orderFourHermitianWitness` is genuinely non-diagonal. -/
theorem orderFourHermitianWitness_offDiag_ne_zero :
    orderFourHermitianWitness ((fun _ : Fin 2 ↦ (0 : Fin 2)), (fun _ : Fin 2 ↦ (1 : Fin 2))) ≠
      0 := by
  rw [orderFourHermitianWitness_offDiag]
  intro h
  have him := congrArg Complex.im h
  simp at him

/-- `orderFourHermitianWitness` is Hermitian. -/
theorem orderFourHermitianWitness_isHermitian : orderFourHermitianWitness.IsHermitian :=
  (isHermitian_one _).add (isHermitian_rankOne_self orderFourWitnessVec)

/-- `orderFourHermitianWitness` is positive definite. -/
theorem orderFourHermitianWitness_isPosDef : orderFourHermitianWitness.IsPosDef :=
  (isPosDef_one _).add_isPosSemidef (isPosSemidef_rankOne_self orderFourWitnessVec)

/-- Every ordered eigenvalue of `orderFourHermitianWitness` is strictly positive. -/
theorem orderFourHermitianWitness_eigenvalues₀_pos
    (k : Fin (Fintype.card (MultiIdx 2 (fun _ : Fin 2 ↦ 2)))) :
    0 < orderFourHermitianWitness_isPosDef.isHermitian.eigenvalues₀ k :=
  eigenvalues₀_pos_of_isPosDef orderFourHermitianWitness_isPosDef k

/-- Continuous functional calculus of `id` recovers `orderFourHermitianWitness`. -/
theorem orderFourHermitianWitness_cfcTensor_id :
    cfcTensor id orderFourHermitianWitness = orderFourHermitianWitness :=
  cfcTensor_id orderFourHermitianWitness_isHermitian

end Witnesses

end BipartiteTensor
