module

public import PaperLib.LinearAlgebra.TensorProduct.OuterProduct
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import PaperLib.LinearAlgebra.TensorProduct.Rank
public import PaperLib.LinearAlgebra.TensorProduct.TuckerOperator
public import PaperLib.LinearAlgebra.TensorProduct.Hosvd
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
import Mathlib.Tactic.FinCases

/-!
# Mode-k Matricization, Tucker Mode Products, and Truncated HOSVD Quasi-Optimality

This module develops a unified numerical-multilinear API inside
`namespace PaperLib.NumericalAnalysis.TensorMethod` for finite multiway coordinate arrays
`((i : Fin d) → Fin (n i)) → R`, bridging the matrix-tensor unfolding, contraction, and HOSVD
primitives in `PaperLib.LinearAlgebra.TensorProduct`:

1. **Mode-`k` matricization (`modeMatricization`, `modeMatricizationIsometry`)**: bundles
   `Matrix.modeUnfold k` as an `R`-linear equivalence onto
   `Matrix (Fin (n k)) ((j : {j // j ≠ k}) → Fin (n j)) R`, establishes rank-one outer-product
   factorization, proves `[RCLike 𝕜]` squared Frobenius norm and sesquilinear inner-product
   preservation, and constructs the isometric `WithLp 2` linear equivalence
   `modeMatricizationIsometry` under the Frobenius norm.
2. **Tucker `k`-mode matrix multiplication (`modeProduct`)**: wraps `Matrix.modeProd`, proves
   linearity (`modeProduct_zero`, `modeProduct_add`, `modeProduct_smul`, `modeProduct_outerProd`),
   establishes the same-mode and off-mode matricization formulas (`modeMatricization_modeProduct`,
   `modeMatricization_modeProduct_ne`) and mixed-product associativity
   (`modeProduct_mixed_assoc_same`, `modeProduct_mixed_assoc_comm`), and proves Frobenius and
   `[RCLike 𝕜]` unitary invariance (`modeProduct_frobeniusInner_isometry`,
   `modeProduct_frobenius_isometry`, `unitary_modeProduct_sum_normSq`).
3. **Truncated HOSVD error and quasi-optimality**: establishes modewise singular-value tail
   bounds (`hosvd_tail_error_sq_le`, `hosvd_tail_error_le`), De Lathauwer--De Moor--Vandewalle
   `√d`-quasi-optimality (`hosvd_quasiOptimality_sqrtOrder`, `hosvd_quasiOptimality_tucker`,
   `hosvd_quasiOptimality_bestTucker`), exact low-rank recovery (`hosvd_exact_of_rank_le`), and
   relative-error bounds (`hosvd_relError_le_sqrtOrder`).

## Main definitions

* `PaperLib.NumericalAnalysis.TensorMethod.modeMatricization`: bundled `R`-linear equivalence
  for mode-`k` matricization of an order-`d` tensor.
* `PaperLib.NumericalAnalysis.TensorMethod.modeMatricizationIsometry`: `𝕜`-linear isometric
  equivalence from `WithLp 2` tensors to matrices with the Frobenius norm.
* `PaperLib.NumericalAnalysis.TensorMethod.modeProduct`: Tucker `k`-mode matrix--tensor
  product along mode `k`.
* `PaperLib.NumericalAnalysis.TensorMethod.modeProductLinearMap`: bundled `R`-linear map
  induced by `modeProduct`.

## Main results

* `PaperLib.NumericalAnalysis.TensorMethod.modeMatricization_outerProd`,
  `PaperLib.NumericalAnalysis.TensorMethod.modeMatricization_frobeniusInner`,
  `PaperLib.NumericalAnalysis.TensorMethod.modeMatricization_frobeniusNorm`,
  `PaperLib.NumericalAnalysis.TensorMethod.modeMatricization_sum_normSq`.
* `PaperLib.NumericalAnalysis.TensorMethod.modeProduct_outerProd`,
  `PaperLib.NumericalAnalysis.TensorMethod.modeMatricization_modeProduct`,
  `PaperLib.NumericalAnalysis.TensorMethod.modeMatricization_modeProduct_ne`,
  `PaperLib.NumericalAnalysis.TensorMethod.modeProduct_mixed_assoc_same`,
  `PaperLib.NumericalAnalysis.TensorMethod.modeProduct_mixed_assoc_comm`,
  `PaperLib.NumericalAnalysis.TensorMethod.modeProduct_frobeniusInner_isometry`,
  `PaperLib.NumericalAnalysis.TensorMethod.modeProduct_frobenius_isometry`,
  `PaperLib.NumericalAnalysis.TensorMethod.unitary_modeProduct_sum_normSq`.
* `PaperLib.NumericalAnalysis.TensorMethod.hosvd_tail_error_sq_le`,
  `PaperLib.NumericalAnalysis.TensorMethod.hosvd_tail_error_le`,
  `PaperLib.NumericalAnalysis.TensorMethod.hosvd_quasiOptimality_sqrtOrder`,
  `PaperLib.NumericalAnalysis.TensorMethod.hosvd_quasiOptimality_tucker`,
  `PaperLib.NumericalAnalysis.TensorMethod.hosvd_quasiOptimality_bestTucker`,
  `PaperLib.NumericalAnalysis.TensorMethod.hosvd_exact_of_rank_le`,
  `PaperLib.NumericalAnalysis.TensorMethod.hosvd_relError_le_sqrtOrder`.

## References

* L. De Lathauwer, B. De Moor, and J. Vandewalle, *A Multilinear Singular Value Decomposition*,
  SIAM J. Matrix Anal. Appl. (2000), `doi:10.1137/s0895479896305696`.
* L. R. Tucker, *Some Mathematical Notes on Three-Mode Factor Analysis*,
  Psychometrika 31 (1966), 279--311, `doi:10.1007/bf02289464`.
* T. G. Kolda and B. W. Bader, *Tensor Decompositions and Applications*,
  SIAM Rev. (2009), `doi:10.1137/07070111x`.
* W. Hackbusch, *Tensor Spaces and Numerical Tensor Calculus*,
  Springer (2012), `doi:10.1007/978-3-642-28027-6`.
* G. H. Golub and C. F. Van Loan, *Matrix Computations*,
  Johns Hopkins University Press (2013), `doi:10.56021/9781421407944`.
* L. N. Trefethen and D. Bau III, *Numerical Linear Algebra*,
  SIAM, Philadelphia, PA (1997), `doi:10.1137/1.9780898719574`, `ISBN 978-0-89871-361-9`.
-/

public section

namespace PaperLib.NumericalAnalysis.TensorMethod

open scoped InnerProductSpace Matrix

/-! ### 1. Mode-k Matricization and Isometric Equivalences -/

section ModeMatricization

private def modeIndexEquiv {ι : Type*} [DecidableEq ι] (n : ι → ℕ) (k : ι) :
    ((j : ι) → Fin (n j)) ≃ Fin (n k) × ((j : {j : ι // j ≠ k}) → Fin (n j)) where
  toFun idx := (idx k, fun j ↦ idx j.1)
  invFun p j := if h : j = k then h ▸ p.1 else p.2 ⟨j, h⟩
  left_inv idx := funext fun j ↦ by
    dsimp only
    split_ifs with h
    · subst h; rfl
    · rfl
  right_inv p := by
    rcases p with ⟨i, rest⟩
    refine Prod.ext (by simp) (funext fun j ↦ by simp [j.2])

/-- Mode-`k` matricization (unfolding) of an order-`d` tensor `((i : Fin d) → Fin (n i)) → R` as a
bundled `R`-linear equivalence onto `Matrix (Fin (n k)) ((j : {j : Fin d // j ≠ k}) → Fin (n j)) R`,
bridging `Matrix.modeUnfold k`. -/
@[expose] def modeMatricization (R : Type*) [Semiring R] {d : ℕ} {n : Fin d → ℕ} (k : Fin d) :
    (((i : Fin d) → Fin (n i)) → R) ≃ₗ[R]
      Matrix (Fin (n k)) ((j : {j : Fin d // j ≠ k}) → Fin (n j)) R where
  toFun := Matrix.modeUnfold k
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  invFun M idx := M (idx k) (fun j ↦ idx j.1)
  left_inv A := by
    ext idx
    simp only [Matrix.modeUnfold_apply]
    congr 1; funext j; split_ifs with h
    · subst h; rfl
    · rfl
  right_inv M := by
    ext i rest
    simp only [Matrix.modeUnfold_apply]
    exact congrArg₂ M (by simp) (funext fun ⟨j, hj⟩ ↦ by simp [hj])

/-- Definitional expansion of `modeMatricization`. -/
theorem modeMatricization_def (R : Type*) [Semiring R] {d : ℕ} {n : Fin d → ℕ} (k : Fin d) :
    modeMatricization (n := n) R k =
      { toFun := Matrix.modeUnfold k
        map_add' := fun _ _ ↦ by ext; simp
        map_smul' := fun _ _ ↦ by ext; simp
        invFun := fun M idx ↦ M (idx k) (fun j ↦ idx j.1)
        left_inv := fun A ↦ by
          ext idx
          simp only [Matrix.modeUnfold_apply]
          congr 1; funext j; split_ifs with h
          · subst h; rfl
          · rfl
        right_inv := fun M ↦ by
          ext i rest
          simp only [Matrix.modeUnfold_apply]
          exact congrArg₂ M (by simp) (funext fun ⟨j, hj⟩ ↦ by simp [hj]) } := rfl

/-- Evaluation of `modeMatricization R k` equals `Matrix.modeUnfold k`. -/
@[simp, grind =]
theorem modeMatricization_apply (R : Type*) [Semiring R] {d : ℕ} {n : Fin d → ℕ} (k : Fin d)
    (A : ((i : Fin d) → Fin (n i)) → R) :
    modeMatricization R k A = Matrix.modeUnfold k A := rfl

/-- Coordinate evaluation of the inverse `(modeMatricization R k).symm M` at `idx`. -/
@[simp, grind =]
theorem modeMatricization_symm_apply (R : Type*) [Semiring R] {d : ℕ} {n : Fin d → ℕ}
    (k : Fin d) (M : Matrix (Fin (n k)) ((j : {j : Fin d // j ≠ k}) → Fin (n j)) R)
    (idx : (i : Fin d) → Fin (n i)) :
    (modeMatricization R k).symm M idx = M (idx k) (fun j ↦ idx j.1) := rfl

/-- Functional expansion of `(modeMatricization R k).symm`. -/
theorem modeMatricization_symm_def (R : Type*) [Semiring R] {d : ℕ} {n : Fin d → ℕ} (k : Fin d)
    (M : Matrix (Fin (n k)) ((j : {j : Fin d // j ≠ k}) → Fin (n j)) R) :
    (modeMatricization R k).symm M = fun idx ↦ M (idx k) (fun j ↦ idx j.1) := rfl

/-- Mode-`k` matricization sends a rank-one outer product `Matrix.outerProd u` to the rank-one
matrix `Matrix.vecMulVec (u k) (fun rest ↦ ∏ j, u j.1 (rest j))`. -/
theorem modeMatricization_outerProd {R : Type*} [CommSemiring R] {d : ℕ} {n : Fin d → ℕ}
    (k : Fin d) (u : (j : Fin d) → Fin (n j) → R) :
    modeMatricization R k (Matrix.outerProd u) =
      Matrix.vecMulVec (u k) (fun rest ↦ ∏ j : {j : Fin d // j ≠ k}, u j.1 (rest j)) :=
  Matrix.modeUnfold_outerProd k u

/-- Over `[RCLike 𝕜]`, mode-`k` matricization preserves the sum of entrywise squared norms. -/
theorem modeMatricization_sum_normSq {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {n : Fin d → ℕ}
    (k : Fin d) (A : ((i : Fin d) → Fin (n i)) → 𝕜) :
    ∑ i : Fin (n k), ∑ rest : (j : {j : Fin d // j ≠ k}) → Fin (n j),
        ‖modeMatricization 𝕜 k A i rest‖ ^ 2 =
      ∑ idx : (i : Fin d) → Fin (n i), ‖A idx‖ ^ 2 := by
  refine Eq.symm ((Fintype.sum_equiv (modeIndexEquiv n k) _
    (fun p ↦ ‖modeMatricization 𝕜 k A p.1 p.2‖ ^ 2) fun idx ↦ ?_).trans
    (Fintype.sum_prod_type _))
  simp only [modeMatricization_apply, Matrix.modeUnfold_apply]
  exact congrArg (fun x ↦ ‖A x‖ ^ 2) ((modeIndexEquiv n k).left_inv idx).symm

/-- Over `[RCLike 𝕜]`, mode-`k` matricization preserves the sesquilinear Frobenius pairing. -/
theorem modeMatricization_sesquiInner {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {n : Fin d → ℕ}
    (k : Fin d) (A B : ((i : Fin d) → Fin (n i)) → 𝕜) :
    ∑ i : Fin (n k), ∑ rest : (j : {j : Fin d // j ≠ k}) → Fin (n j),
        star (modeMatricization 𝕜 k A i rest) * modeMatricization 𝕜 k B i rest =
      ∑ idx : (i : Fin d) → Fin (n i), star (A idx) * B idx := by
  refine Eq.symm ((Fintype.sum_equiv (modeIndexEquiv n k) _
    (fun p ↦ star (modeMatricization 𝕜 k A p.1 p.2) * modeMatricization 𝕜 k B p.1 p.2)
    fun idx ↦ ?_).trans (Fintype.sum_prod_type _))
  simp only [modeMatricization_apply, Matrix.modeUnfold_apply]
  have h : (fun j : Fin d ↦
      if h : j = k then h ▸ (modeIndexEquiv n k idx).1
      else (modeIndexEquiv n k idx).2 ⟨j, h⟩) = idx :=
    (modeIndexEquiv n k).left_inv idx
  rw [h]

open scoped Matrix.Norms.Frobenius in
/-- Mode-`k` matricization preserves the real Frobenius inner product, bridging the matrix
inner product on `Matrix.Norms.Frobenius` to `Matrix.frobeniusInner`. -/
theorem modeMatricization_frobeniusInner {d : ℕ} {n : Fin d → ℕ} (k : Fin d)
    (A B : ((i : Fin d) → Fin (n i)) → ℝ) :
    ⟪modeMatricization ℝ k A, modeMatricization ℝ k B⟫_ℝ = Matrix.frobeniusInner A B := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobeniusInner_def]
  simpa only [star_trivial] using modeMatricization_sesquiInner (𝕜 := ℝ) k A B

open scoped Matrix.Norms.Frobenius in
/-- Over `[RCLike 𝕜]`, the squared Frobenius norm of `modeMatricization 𝕜 k A` equals the sum of
squared entry norms of `A`. -/
theorem sq_frobenius_norm_modeMatricization {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {n : Fin d → ℕ}
    (k : Fin d) (A : ((i : Fin d) → Fin (n i)) → 𝕜) :
    ‖modeMatricization 𝕜 k A‖ ^ 2 = ∑ idx : (i : Fin d) → Fin (n i), ‖A idx‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp_rw [Real.rpow_two]
  exact modeMatricization_sum_normSq k A

open scoped Matrix.Norms.Frobenius in
/-- Mode-`k` matricization preserves the real Frobenius norm, bridging the matrix Frobenius norm
on `Matrix.Norms.Frobenius` to `Matrix.frobeniusNorm`. -/
theorem modeMatricization_frobeniusNorm {d : ℕ} {n : Fin d → ℕ} (k : Fin d)
    (A : ((i : Fin d) → Fin (n i)) → ℝ) :
    ‖modeMatricization ℝ k A‖ = Matrix.frobeniusNorm A := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Matrix.frobeniusNorm_nonneg A)).mp ?_
  rw [sq_frobenius_norm_modeMatricization, Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def]
  simp_rw [Real.norm_eq_abs, sq_abs, sq]

open scoped Matrix.Norms.Frobenius in
/-- Mode-`k` matricization as a `𝕜`-linear isometric equivalence from `WithLp 2` tensors to
matrices equipped with the Frobenius norm. -/
@[expose] noncomputable def modeMatricizationIsometry (𝕜 : Type*) [RCLike 𝕜] {d : ℕ}
    {n : Fin d → ℕ} (k : Fin d) :
    WithLp 2 (((i : Fin d) → Fin (n i)) → 𝕜) ≃ₗᵢ[𝕜]
      Matrix (Fin (n k)) ((j : {j : Fin d // j ≠ k}) → Fin (n j)) 𝕜 where
  toLinearEquiv :=
    (WithLp.linearEquiv 2 𝕜 (((i : Fin d) → Fin (n i)) → 𝕜)).trans (modeMatricization 𝕜 k)
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖modeMatricization 𝕜 k x.ofLp‖ ^ 2 = ‖x‖ ^ 2
    rw [sq_frobenius_norm_modeMatricization, PiLp.norm_sq_eq_of_L2]

open scoped Matrix.Norms.Frobenius in
/-- Underlying linear equivalence of `modeMatricizationIsometry`. -/
theorem modeMatricizationIsometry_def (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} {n : Fin d → ℕ}
    (k : Fin d) :
    (modeMatricizationIsometry (n := n) 𝕜 k).toLinearEquiv =
      (WithLp.linearEquiv 2 𝕜 (((i : Fin d) → Fin (n i)) → 𝕜)).trans
        (modeMatricization 𝕜 k) := rfl

open scoped Matrix.Norms.Frobenius in
/-- Forward evaluation of `modeMatricizationIsometry`. -/
@[simp, grind =]
theorem modeMatricizationIsometry_apply (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} {n : Fin d → ℕ}
    (k : Fin d) (x : WithLp 2 (((i : Fin d) → Fin (n i)) → 𝕜)) :
    modeMatricizationIsometry 𝕜 k x = modeMatricization 𝕜 k x.ofLp := rfl

open scoped Matrix.Norms.Frobenius in
/-- Inverse evaluation of `modeMatricizationIsometry`. -/
@[simp, grind =]
theorem modeMatricizationIsometry_symm_apply (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} {n : Fin d → ℕ}
    (k : Fin d) (M : Matrix (Fin (n k)) ((j : {j : Fin d // j ≠ k}) → Fin (n j)) 𝕜) :
    (modeMatricizationIsometry 𝕜 k).symm M =
      WithLp.toLp 2 ((modeMatricization 𝕜 k).symm M) := rfl

open scoped Matrix.Norms.Frobenius in
/-- `modeMatricizationIsometry` preserves norms. -/
theorem modeMatricizationIsometry_norm (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} {n : Fin d → ℕ}
    (k : Fin d) (x : WithLp 2 (((i : Fin d) → Fin (n i)) → 𝕜)) :
    ‖modeMatricizationIsometry 𝕜 k x‖ = ‖x‖ :=
  (modeMatricizationIsometry 𝕜 k).norm_map x

open scoped Matrix.Norms.Frobenius in
/-- `modeMatricizationIsometry` preserves the inner product over `𝕜 ∈ {ℝ, ℂ}`. -/
theorem modeMatricizationIsometry_inner (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} {n : Fin d → ℕ}
    (k : Fin d) (x y : WithLp 2 (((i : Fin d) → Fin (n i)) → 𝕜)) :
    ⟪modeMatricizationIsometry 𝕜 k x, modeMatricizationIsometry 𝕜 k y⟫_𝕜 = ⟪x, y⟫_𝕜 := by
  rw [modeMatricizationIsometry_apply, modeMatricizationIsometry_apply,
    Matrix.frobenius_inner_eq_sum_conj_mul]
  simp_rw [starRingEnd_apply]
  rw [modeMatricization_sesquiInner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [RCLike.inner_apply, starRingEnd_apply, mul_comm]

end ModeMatricization

/-! ### 2. Tucker k-Mode Matrix Multiplication, Mixed-Product Laws, and Unitary Invariance -/

section ModeProduct

section CommSemiring
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommSemiring R]

/-- Tucker `k`-mode matrix multiplication `G ×_k M`, contracting mode `k` of a coordinate
tensor `G : ((d : ι) → Fin (n d)) → R` by `M : Matrix (Fin m) (Fin (n k)) R` and bridging
`Matrix.modeProd`. -/
@[expose] def modeProduct {n : ι → ℕ} (k : ι) {m : ℕ} (M : Matrix (Fin m) (Fin (n k)) R)
    (G : ((d : ι) → Fin (n d)) → R) : ((d : ι) → Fin (Function.update n k m d)) → R :=
  Matrix.modeProd k M G

/-- Definitional expansion of `modeProduct` in terms of `Matrix.modeProd`. -/
theorem modeProduct_def {n : ι → ℕ} (k : ι) {m : ℕ} (M : Matrix (Fin m) (Fin (n k)) R)
    (G : ((d : ι) → Fin (n d)) → R) :
    modeProduct k M G = Matrix.modeProd k M G := rfl

/-- Coordinate evaluation of `modeProduct k M G` along the mode-`k` fiber. -/
@[simp, grind =]
theorem modeProduct_apply {n : ι → ℕ} (k : ι) {m : ℕ} (M : Matrix (Fin m) (Fin (n k)) R)
    (G : ((d : ι) → Fin (n d)) → R) (i : (d : ι) → Fin (Function.update n k m d)) :
    modeProduct k M G i = ∑ j : Fin (n k),
      M (Fin.cast (Function.update_self k m n) (i k)) j *
        G (Matrix.updateModeIndex k i j) :=
  Matrix.modeProd_apply k M G i

/-- `modeProduct k M` maps the zero tensor `0` to `0`. -/
@[simp, grind =]
theorem modeProduct_zero {n : ι → ℕ} (k : ι) {m : ℕ} (M : Matrix (Fin m) (Fin (n k)) R) :
    modeProduct k M (0 : ((d : ι) → Fin (n d)) → R) = 0 :=
  Matrix.modeProd_zero k M

/-- `modeProduct k M` is additive in the tensor argument. -/
theorem modeProduct_add {n : ι → ℕ} (k : ι) {m : ℕ} (M : Matrix (Fin m) (Fin (n k)) R)
    (G₁ G₂ : ((d : ι) → Fin (n d)) → R) :
    modeProduct k M (G₁ + G₂) = modeProduct k M G₁ + modeProduct k M G₂ :=
  Matrix.modeProd_add k M G₁ G₂

/-- `modeProduct k M` commutes with scalar multiplication in the tensor argument. -/
theorem modeProduct_smul {n : ι → ℕ} (k : ι) {m : ℕ} (M : Matrix (Fin m) (Fin (n k)) R)
    (c : R) (G : ((d : ι) → Fin (n d)) → R) :
    modeProduct k M (c • G) = c • modeProduct k M G :=
  Matrix.modeProd_smul k M c G

/-- Bundled `R`-linear map `G ↦ modeProduct k M G` along mode `k`. -/
@[expose] def modeProductLinearMap {n : ι → ℕ} (k : ι) {m : ℕ}
    (M : Matrix (Fin m) (Fin (n k)) R) :
    (((d : ι) → Fin (n d)) → R) →ₗ[R]
      (((d : ι) → Fin (Function.update n k m d)) → R) :=
  Matrix.modeProdLinearMap k M

/-- Definitional expansion of `modeProductLinearMap`. -/
theorem modeProductLinearMap_def {n : ι → ℕ} (k : ι) {m : ℕ} (M : Matrix (Fin m) (Fin (n k)) R) :
    modeProductLinearMap k M = Matrix.modeProdLinearMap k M := rfl

/-- Evaluation of `modeProductLinearMap k M` on `G`. -/
@[simp, grind =]
theorem modeProductLinearMap_apply {n : ι → ℕ} (k : ι) {m : ℕ}
    (M : Matrix (Fin m) (Fin (n k)) R) (G : ((d : ι) → Fin (n d)) → R) :
    modeProductLinearMap k M G = modeProduct k M G := by
  rw [modeProductLinearMap_def, modeProduct_def, Matrix.modeProdLinearMap_apply]

/-- `modeProduct k M` commutes with finite sums in the tensor argument. -/
theorem modeProduct_sum {α : Type*} (s : Finset α) {n : ι → ℕ} (k : ι) {m : ℕ}
    (M : Matrix (Fin m) (Fin (n k)) R) (G : α → ((d : ι) → Fin (n d)) → R) :
    modeProduct k M (∑ a ∈ s, G a) = ∑ a ∈ s, modeProduct k M (G a) := by
  simpa only [modeProductLinearMap_apply] using map_sum (modeProductLinearMap k M) G s

/-- `modeProduct k M` multiplies mode `k` of `Matrix.outerProd u` by `M` while fixing all
other modes. -/
theorem modeProduct_outerProd {n : ι → ℕ} (k : ι) {m : ℕ} (M : Matrix (Fin m) (Fin (n k)) R)
    (u : (d : ι) → Fin (n d) → R) :
    modeProduct k M (Matrix.outerProd u) =
      Matrix.outerProd (Matrix.updateModeFactor u k (M *ᵥ u k)) :=
  Matrix.modeProd_outerProd k M u

/-- Multiplication along mode `k` by the identity matrix recovers `G` up to
`Function.update_eq_self`. -/
theorem modeProduct_one {n : ι → ℕ} (k : ι) (G : ((d : ι) → Fin (n d)) → R) :
    Matrix.castDimTensor (Function.update_eq_self k n)
        (modeProduct k (1 : Matrix (Fin (n k)) (Fin (n k)) R) G) = G := by
  ext i
  rw [Matrix.castDimTensor_apply, modeProduct_apply]
  have hik : Fin.cast (Function.update_self k (n k) n)
      (Fin.cast (congr_arg (fun f ↦ f k) (Function.update_eq_self k n).symm) (i k)) = i k := by
    ext; simp
  rw [hik]
  have hsingle : (∑ j : Fin (n k), (1 : Matrix (Fin (n k)) (Fin (n k)) R) (i k) j *
      G (Matrix.updateModeIndex k
        (fun d ↦ Fin.cast (congr_fun (Function.update_eq_self k n).symm d) (i d)) j)) =
      G (Matrix.updateModeIndex k
        (fun d ↦ Fin.cast (congr_fun (Function.update_eq_self k n).symm d) (i d)) (i k)) := by
    rw [Finset.sum_eq_single (i k)]
    · simp
    · intro j _ hne; rw [Matrix.one_apply_ne hne.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsingle]
  refine congrArg G (funext fun d ↦ ?_)
  by_cases hdk : d = k
  · subst hdk; exact Matrix.updateModeIndex_same d _ _
  · rw [Matrix.updateModeIndex_ne hdk]; ext; simp

/-- Same-mode mixed-product associativity: `(G ×_k M₁) ×_k M₂ = G ×_k (M₂ * M₁)` up to
`Function.update_idem`. -/
theorem modeProduct_mixed_assoc_same {n : ι → ℕ} (k : ι) {m₁ m₂ : ℕ}
    (M₁ : Matrix (Fin m₁) (Fin (n k)) R) (M₂ : Matrix (Fin m₂) (Fin m₁) R)
    (G : ((d : ι) → Fin (n d)) → R) :
    Matrix.castDimTensor (Function.update_idem m₁ m₂ n)
        (modeProduct k (M₂.submatrix id (Fin.cast (Function.update_self k m₁ n)))
          (modeProduct k M₁ G)) =
      modeProduct k (M₂ * M₁) G :=
  Matrix.modeProd_modeProd_same k M₁ M₂ G

/-- Distinct-mode mixed-product commutativity: `(G ×_{k₁} M₁) ×_{k₂} M₂` agrees with
`(G ×_{k₂} M₂) ×_{k₁} M₁` for `k₁ ≠ k₂` up to `Function.update_comm`. -/
theorem modeProduct_mixed_assoc_comm {n : ι → ℕ} {k₁ k₂ : ι} (hk : k₁ ≠ k₂) {m₁ m₂ : ℕ}
    (M₁ : Matrix (Fin m₁) (Fin (n k₁)) R) (M₂ : Matrix (Fin m₂) (Fin (n k₂)) R)
    (G : ((d : ι) → Fin (n d)) → R) :
    Matrix.castDimTensor (Function.update_comm hk m₁ m₂ n)
        (modeProduct k₂ (M₂.submatrix id (Fin.cast (Function.update_of_ne hk.symm m₁ n)))
          (modeProduct k₁ M₁ G)) =
      modeProduct k₁ (M₁.submatrix id (Fin.cast (Function.update_of_ne hk m₂ n)))
        (modeProduct k₂ M₂ G) :=
  Matrix.modeProd_modeProd_comm hk M₁ M₂ G

end CommSemiring

section CommRing
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]

/-- `modeProduct k M` commutes with negation in the tensor argument. -/
@[simp, grind =]
theorem modeProduct_neg {n : ι → ℕ} (k : ι) {m : ℕ} (M : Matrix (Fin m) (Fin (n k)) R)
    (G : ((d : ι) → Fin (n d)) → R) :
    modeProduct k M (-G) = -modeProduct k M G := by
  simpa only [modeProductLinearMap_apply] using map_neg (modeProductLinearMap k M) G

/-- `modeProduct k M` commutes with subtraction in the tensor argument. -/
theorem modeProduct_sub {n : ι → ℕ} (k : ι) {m : ℕ} (M : Matrix (Fin m) (Fin (n k)) R)
    (G₁ G₂ : ((d : ι) → Fin (n d)) → R) :
    modeProduct k M (G₁ - G₂) = modeProduct k M G₁ - modeProduct k M G₂ := by
  simpa only [modeProductLinearMap_apply] using map_sub (modeProductLinearMap k M) G₁ G₂

end CommRing

section MatricizationModeProduct
variable {R : Type*} [CommSemiring R] {d : ℕ} {n : Fin d → ℕ}

/-- Same-mode matricization of a Tucker mode product: `(A ×_k M)_{(k)} = M * A_{(k)}` up to the
coordinate casts induced by `Function.update`. -/
theorem modeMatricization_modeProduct (k : Fin d) {m : ℕ}
    (M : Matrix (Fin m) (Fin (n k)) R) (A : ((j : Fin d) → Fin (n j)) → R) :
    modeMatricization R k (modeProduct k M A) =
      (M * modeMatricization R k A).submatrix
        (Fin.cast (Function.update_self k m n))
        (fun rest j ↦ Fin.cast (Function.update_of_ne j.2 m n) (rest j)) := by
  ext i rest
  simp only [modeMatricization_apply, Matrix.modeUnfold_apply, modeProduct_apply,
    Matrix.submatrix_apply, Matrix.mul_apply, ↓reduceDIte]
  refine Finset.sum_congr rfl fun s _ ↦ congrArg (M _ s * ·) (congrArg A (funext fun j ↦ ?_))
  by_cases hjk : j = k
  · subst hjk; simp [Matrix.updateModeIndex_same]
  · simp [Matrix.updateModeIndex_ne hjk, hjk]

/-- Entrywise evaluation of `modeMatricization R k (modeProduct k M A)`. -/
theorem modeMatricization_modeProduct_apply (k : Fin d) {m : ℕ}
    (M : Matrix (Fin m) (Fin (n k)) R) (A : ((j : Fin d) → Fin (n j)) → R)
    (i : Fin (Function.update n k m k))
    (rest : (j : {j : Fin d // j ≠ k}) → Fin (Function.update n k m j)) :
    modeMatricization R k (modeProduct k M A) i rest =
      (M * modeMatricization R k A) (Fin.cast (Function.update_self k m n) i)
        (fun j ↦ Fin.cast (Function.update_of_ne j.2 m n) (rest j)) := by
  rw [modeMatricization_modeProduct, Matrix.submatrix_apply]

/-- Mode-`k` unfolding rank bound under a mode-`k` matrix product:
`rank (modeMatricization R k (modeProduct k M A)) ≤ min M.rank (modeMatricization R k A).rank`. -/
theorem rank_modeMatricization_modeProduct_le [StrongRankCondition R] (k : Fin d) {m : ℕ}
    (M : Matrix (Fin m) (Fin (n k)) R) (A : ((j : Fin d) → Fin (n j)) → R) :
    (modeMatricization R k (modeProduct k M A)).rank ≤
      min M.rank (modeMatricization R k A).rank := by
  let eRow : Fin (Function.update n k m k) ≃ Fin m := finCongr (Function.update_self k m n)
  let eCol : ((j : {j : Fin d // j ≠ k}) → Fin (Function.update n k m j)) ≃
      ((j : {j : Fin d // j ≠ k}) → Fin (n j)) :=
    Equiv.piCongrRight fun j ↦ finCongr (Function.update_of_ne j.2 m n)
  have hsub : modeMatricization R k (modeProduct k M A) =
      (M * modeMatricization R k A).submatrix eRow eCol := by
    rw [modeMatricization_modeProduct]; rfl
  rw [hsub, Matrix.rank_submatrix]
  exact le_min (Matrix.rank_mul_le_left M _) (Matrix.rank_mul_le_right M _)

/-- Off-mode matricization of a Tucker mode product (`l ≠ k`):
`(A ×_k M)_{(l)} = A_{(l)} * (⊗_{j ≠ l} singleModeMatrix n k M j)ᵀ` up to the row coordinate
cast `Function.update_of_ne hlk m n`. -/
theorem modeMatricization_modeProduct_ne {k l : Fin d} (hlk : l ≠ k) {m : ℕ}
    (M : Matrix (Fin m) (Fin (n k)) R) (A : ((j : Fin d) → Fin (n j)) → R) :
    modeMatricization R l (modeProduct k M A) =
      (modeMatricization R l A *
        (Matrix.modeKronOp (fun j : {j : Fin d // j ≠ l} ↦
          Matrix.singleModeMatrix n k M j.1))ᵀ).submatrix
        (Fin.cast (Function.update_of_ne hlk m n)) id := by
  rw [modeMatricization_apply, modeProduct_def, Matrix.modeProd_def,
    Matrix.modeUnfold_multilinearContract]
  ext i rest
  simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_assoc]
  rw [Matrix.mul_apply]
  have hsingle : ∀ s : Fin (n l),
      Matrix.singleModeMatrix n k M l i s =
        if i.1 = s.1 then (1 : R) else 0 := fun s ↦ by
    rw [Matrix.singleModeMatrix_def, Matrix.of_apply,
      dite_eq_right_iff.mpr fun h ↦ absurd h hlk]
  simp_rw [hsingle]
  rw [Finset.sum_eq_single (Fin.cast (Function.update_of_ne hlk m n) i)]
  · simp [modeMatricization_apply]
  · intro s _ hne
    simp [show i.1 ≠ s.1 from fun heq ↦ hne (Fin.ext heq.symm)]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Entrywise fiber contraction formula for off-mode matricization (`l ≠ k`) of
`modeProduct k M A`. -/
theorem modeMatricization_modeProduct_ne_apply {k l : Fin d} (hlk : l ≠ k) {m : ℕ}
    (M : Matrix (Fin m) (Fin (n k)) R) (A : ((j : Fin d) → Fin (n j)) → R)
    (i : Fin (Function.update n k m l))
    (rest : (j : {j : Fin d // j ≠ l}) → Fin (Function.update n k m j)) :
    modeMatricization R l (modeProduct k M A) i rest =
      ∑ s : Fin (n k),
        M (Fin.cast (Function.update_self k m n) (rest ⟨k, hlk.symm⟩)) s *
          modeMatricization R l A (Fin.cast (Function.update_of_ne hlk m n) i)
            (fun j ↦ if hjk : j.1 = k then Fin.cast (congr_arg n hjk.symm) s
              else Fin.cast (Function.update_of_ne hjk m n) (rest j)) := by
  simp only [modeMatricization_apply, Matrix.modeUnfold_apply, modeProduct_apply,
    eq_false hlk.symm, ↓reduceDIte]
  refine Finset.sum_congr rfl fun s _ ↦ congrArg (M _ s * ·) (congrArg A (funext fun j ↦ ?_))
  by_cases hjl : j = l
  · subst hjl
    rw [Matrix.updateModeIndex_ne hlk]
    simp only [↓reduceDIte]
  · simp only [eq_false hjl, ↓reduceDIte]
    by_cases hjk : j = k
    · subst hjk; simp [Matrix.updateModeIndex_same]
    · simp [Matrix.updateModeIndex_ne hjk, hjl, hjk]

end MatricizationModeProduct

section UnitaryAndFrobeniusInvariance

private lemma dotProduct_star_mulVec_of_isUnitaryCols {m p : ℕ} {𝕜 : Type*}
    [CommSemiring 𝕜] [StarRing 𝕜] {Q : Matrix (Fin m) (Fin p) 𝕜} (hQ : Q.IsUnitaryCols)
    (u v : Fin p → 𝕜) :
    star (Q *ᵥ u) ⬝ᵥ (Q *ᵥ v) = star u ⬝ᵥ v := by
  simp only [dotProduct, Pi.star_apply, Matrix.mulVec, star_sum, star_mul',
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc ∑ l : Fin p, ∑ i : Fin m, ∑ j : Fin p,
        star (Q i j) * star (u j) * (Q i l * v l)
      = ∑ j : Fin p, ∑ l : Fin p,
          star (u j) * (∑ i : Fin m, star (Q i j) * Q i l) * v l := by
        have hswap : ∀ l : Fin p,
            (∑ i : Fin m, ∑ j : Fin p, star (Q i j) * star (u j) * (Q i l * v l)) =
              ∑ j : Fin p, ∑ i : Fin m, star (Q i j) * star (u j) * (Q i l * v l) :=
          fun _ ↦ Finset.sum_comm
        simp_rw [hswap]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    _ = ∑ j : Fin p, ∑ l : Fin p, star (u j) * (Qᴴ * Q) j l * v l := rfl
    _ = ∑ j : Fin p, ∑ l : Fin p, star (u j) * (1 : Matrix (Fin p) (Fin p) 𝕜) j l * v l := by
        rw [Matrix.isUnitaryCols_iff.mp hQ]
    _ = ∑ j : Fin p, star (u j) * v j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single j (fun l _ hne ↦ by simp [Matrix.one_apply_ne hne.symm])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp

private lemma ofReal_sum_normSq_eq_sum_star_mul {α : Type*} [Fintype α] {𝕜 : Type*} [RCLike 𝕜]
    (f : α → 𝕜) :
    ((∑ a : α, ‖f a‖ ^ 2 : ℝ) : 𝕜) = ∑ a : α, star (f a) * f a := by
  rw [RCLike.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← starRingEnd_apply, RCLike.conj_mul]
  norm_cast

/-- Over `[RCLike 𝕜]`, Tucker `k`-mode multiplication by `Q : Matrix (Fin m) (Fin (n k)) 𝕜`
with unitary columns (`Q.IsUnitaryCols`) preserves the sesquilinear tensor inner product. -/
theorem unitary_modeProduct_sesquiInner {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [RCLike 𝕜] {n : ι → ℕ} (k : ι) {m : ℕ}
    {Q : Matrix (Fin m) (Fin (n k)) 𝕜} (hQ : Q.IsUnitaryCols)
    (A B : ((d : ι) → Fin (n d)) → 𝕜) :
    ∑ i : (d : ι) → Fin (Function.update n k m d),
        star (modeProduct k Q A i) * modeProduct k Q B i =
      ∑ idx : (d : ι) → Fin (n d), star (A idx) * B idx := by
  let e₁ := modeIndexEquiv (Function.update n k m) k
  let e₂ := modeIndexEquiv n k
  let eRow : Fin (Function.update n k m k) ≃ Fin m := finCongr (Function.update_self k m n)
  let eRest : ((j : {j : ι // j ≠ k}) → Fin (Function.update n k m j)) ≃
      ((j : {j : ι // j ≠ k}) → Fin (n j)) :=
    Equiv.piCongrRight fun j ↦ finCongr (Function.update_of_ne j.2 m n)
  have hL : (∑ i : (d : ι) → Fin (Function.update n k m d),
      star (modeProduct k Q A i) * modeProduct k Q B i) =
      ∑ rest : (j : {j : ι // j ≠ k}) → Fin (Function.update n k m j),
        ∑ i : Fin (Function.update n k m k),
          star (modeProduct k Q A (e₁.symm (i, rest))) *
            modeProduct k Q B (e₁.symm (i, rest)) :=
    (Fintype.sum_equiv e₁ _ (fun p ↦ star (modeProduct k Q A (e₁.symm p)) *
      modeProduct k Q B (e₁.symm p)) fun i ↦
      congrArg (fun x ↦ star (modeProduct k Q A x) * modeProduct k Q B x)
        (e₁.left_inv i).symm).trans (Fintype.sum_prod_type_right _)
  have hR : (∑ idx : (d : ι) → Fin (n d), star (A idx) * B idx) =
      ∑ rest : (j : {j : ι // j ≠ k}) → Fin (n j),
        ∑ s : Fin (n k), star (A (e₂.symm (s, rest))) * B (e₂.symm (s, rest)) :=
    (Fintype.sum_equiv e₂ _ (fun p ↦ star (A (e₂.symm p)) * B (e₂.symm p))
      fun idx ↦ congrArg (fun x ↦ star (A x) * B x) (e₂.left_inv idx).symm).trans
      (Fintype.sum_prod_type_right _)
  rw [hL, hR]
  refine Fintype.sum_equiv eRest _ _ fun rest ↦ ?_
  have hfiber : ∀ (X : ((d : ι) → Fin (n d)) → 𝕜) (i : Fin (Function.update n k m k)),
      modeProduct k Q X (e₁.symm (i, rest)) =
        (Q *ᵥ fun s : Fin (n k) ↦ X (e₂.symm (s, eRest rest))) (eRow i) := fun X i ↦ by
    rw [modeProduct_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun s _ ↦ congrArg₂ (· * ·)
      (congrArg (fun r ↦ Q r s) (Fin.ext (by simp [e₁, eRow, modeIndexEquiv])))
      (congrArg X (funext fun d ↦ ?_))
    by_cases hdk : d = k
    · subst hdk; simp [e₂, modeIndexEquiv, Matrix.updateModeIndex_same]
    · rw [Matrix.updateModeIndex_ne hdk]
      ext
      simp [e₁, e₂, eRest, modeIndexEquiv, hdk]
  simp_rw [hfiber]
  refine (Fintype.sum_equiv eRow _ (fun r : Fin m ↦
      star ((Q *ᵥ fun s ↦ A (e₂.symm (s, eRest rest))) r) *
        (Q *ᵥ fun s ↦ B (e₂.symm (s, eRest rest))) r) fun _ ↦ rfl).trans ?_
  exact dotProduct_star_mulVec_of_isUnitaryCols hQ _ _

/-- Over `[RCLike 𝕜]`, Tucker `k`-mode multiplication by `Q : Matrix (Fin m) (Fin (n k)) 𝕜`
satisfying `Q.IsUnitaryCols` preserves the squared Frobenius norm. -/
theorem unitary_modeProduct_sum_normSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [RCLike 𝕜] {n : ι → ℕ} (k : ι) {m : ℕ}
    {Q : Matrix (Fin m) (Fin (n k)) 𝕜} (hQ : Q.IsUnitaryCols)
    (A : ((d : ι) → Fin (n d)) → 𝕜) :
    ∑ i : (d : ι) → Fin (Function.update n k m d), ‖modeProduct k Q A i‖ ^ 2 =
      ∑ idx : (d : ι) → Fin (n d), ‖A idx‖ ^ 2 := by
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [ofReal_sum_normSq_eq_sum_star_mul, ofReal_sum_normSq_eq_sum_star_mul]
  exact unitary_modeProduct_sesquiInner k hQ A A

/-- Over `ℝ`, Tucker `k`-mode multiplication by `Q : Matrix (Fin m) (Fin (n k)) ℝ` with
orthonormal columns (`Q.IsOrthonormalCols`) preserves `Matrix.frobeniusInner`. -/
theorem modeProduct_frobeniusInner_isometry {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} (k : ι) {m : ℕ} {Q : Matrix (Fin m) (Fin (n k)) ℝ}
    (hQ : Q.IsOrthonormalCols) (A B : ((d : ι) → Fin (n d)) → ℝ) :
    Matrix.frobeniusInner (modeProduct k Q A) (modeProduct k Q B) = Matrix.frobeniusInner A B := by
  have hQu : Q.IsUnitaryCols := (Matrix.isUnitaryCols_real_iff_isOrthonormalCols Q).mpr hQ
  simpa only [Matrix.frobeniusInner_def, star_trivial] using
    unitary_modeProduct_sesquiInner (𝕜 := ℝ) k hQu A B

/-- Over `ℝ`, Tucker `k`-mode multiplication by `Q : Matrix (Fin m) (Fin (n k)) ℝ` with
orthonormal columns (`Q.IsOrthonormalCols`) preserves `Matrix.frobeniusNorm`. -/
theorem modeProduct_frobenius_isometry {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} (k : ι) {m : ℕ} {Q : Matrix (Fin m) (Fin (n k)) ℝ}
    (hQ : Q.IsOrthonormalCols) (A : ((d : ι) → Fin (n d)) → ℝ) :
    Matrix.frobeniusNorm (modeProduct k Q A) = Matrix.frobeniusNorm A := by
  rw [Matrix.frobeniusNorm_def, Matrix.frobeniusNorm_def,
    modeProduct_frobeniusInner_isometry k hQ A A]

end UnitaryAndFrobeniusInvariance

end ModeProduct

/-! ### 3. Truncated HOSVD Error Bounds, Exact Recovery, and Quasi-Optimality -/

section HosvdQuasiOptimality

variable {d : ℕ} {n : Fin d → ℕ}

/-- **Squared modewise tail bound for truncated HOSVD**:
`frobeniusNorm (A - (hosvd A r).eval) ^ 2 ≤ ∑ k : Fin d, hosvdModeTailSq A r k`. -/
theorem hosvd_tail_error_sq_le (A : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) :
    Matrix.frobeniusNorm (A - (Matrix.hosvd A r).eval) ^ 2 ≤
      ∑ k : Fin d, Matrix.hosvdModeTailSq A r k :=
  Matrix.sq_frobeniusNorm_sub_hosvd_eval_le_sum A r

/-- **Modewise singular-value tail bound for truncated HOSVD**:
`frobeniusNorm (A - (hosvd A r).eval) ≤ √(∑ k : Fin d, hosvdModeTailSq A r k)`. -/
theorem hosvd_tail_error_le (A : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) :
    Matrix.frobeniusNorm (A - (Matrix.hosvd A r).eval) ≤
      Real.sqrt (∑ k : Fin d, Matrix.hosvdModeTailSq A r k) :=
  Matrix.frobeniusNorm_sub_hosvd_eval_le_sqrt_sum A r

/-- If the mode-`k` unfolding rank of `A` is at most `r k`, the mode-`k` squared tail
`Matrix.hosvdModeTailSq A r k` vanishes. -/
theorem hosvdModeTailSq_eq_zero_of_rank_le (A : ((k : Fin d) → Fin (n k)) → ℝ)
    {r : Fin d → ℕ} {k : Fin d} (hk : (Matrix.modeUnfold k A).rank ≤ r k) :
    Matrix.hosvdModeTailSq A r k = 0 := by
  rw [Matrix.hosvdModeTailSq_def]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Matrix.singularValue_eq_zero_of_rank_le (hk.trans (Finset.mem_Ico.mp hj).1),
    zero_pow two_ne_zero]

/-- **Squared `d`-factor quasi-optimality** of truncated HOSVD against any tensor `B` whose
mode-`k` unfolding ranks satisfy `(modeUnfold k B).rank ≤ r k`. -/
theorem hosvd_quasiOptimality_sq_sqrtOrder (A : ((k : Fin d) → Fin (n k)) → ℝ)
    {r : Fin d → ℕ} {B : ((k : Fin d) → Fin (n k)) → ℝ}
    (hB : ∀ k : Fin d, (Matrix.modeUnfold k B).rank ≤ r k) :
    Matrix.frobeniusNorm (A - (Matrix.hosvd A r).eval) ^ 2 ≤
      (d : ℝ) * Matrix.frobeniusNorm (A - B) ^ 2 :=
  Matrix.sq_frobeniusNorm_sub_hosvd_eval_le_mul_of_rank_le A hB

/-- **De Lathauwer--De Moor--Vandewalle `√d`-quasi-optimality** of truncated HOSVD against any
tensor `B` whose mode-`k` unfolding ranks are bounded by `r k`. -/
theorem hosvd_quasiOptimality_sqrtOrder (A : ((k : Fin d) → Fin (n k)) → ℝ)
    {r : Fin d → ℕ} {B : ((k : Fin d) → Fin (n k)) → ℝ}
    (hB : ∀ k : Fin d, (Matrix.modeUnfold k B).rank ≤ r k) :
    Matrix.frobeniusNorm (A - (Matrix.hosvd A r).eval) ≤
      Real.sqrt d * Matrix.frobeniusNorm (A - B) :=
  Matrix.frobeniusNorm_sub_hosvd_eval_le_sqrt_mul_of_rank_le A hB

/-- **Truncated HOSVD `√d`-quasi-optimality over Tucker decompositions**: for any
`T : Matrix.TuckerDecomp d n r ℝ`,
`frobeniusNorm (A - (hosvd A r).eval) ≤ √d * frobeniusNorm (A - T.eval)`. -/
theorem hosvd_quasiOptimality_tucker (A : ((k : Fin d) → Fin (n k)) → ℝ)
    {r : Fin d → ℕ} (T : Matrix.TuckerDecomp d n r ℝ) :
    Matrix.frobeniusNorm (A - (Matrix.hosvd A r).eval) ≤
      Real.sqrt d * Matrix.frobeniusNorm (A - T.eval) :=
  Matrix.frobeniusNorm_sub_hosvd_eval_le_sqrt_mul_of_tucker A T

/-- **Quasi-optimality relative to a global best Tucker approximation**: there exists an
orthogonal Tucker decomposition `T_opt` minimizing `frobeniusNorm (A - T.eval)` over all
`T : TuckerDecomp d n r ℝ`, and `(hosvd A r).eval` lies within `√d` of `T_opt.eval`. -/
theorem hosvd_quasiOptimality_bestTucker (A : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) :
    ∃ T_opt : Matrix.TuckerDecomp d n (fun k ↦ min (r k) (n k)) ℝ,
      T_opt.IsOrthogonal ∧
      (∀ T : Matrix.TuckerDecomp d n r ℝ,
        Matrix.frobeniusNorm (A - T_opt.eval) ≤ Matrix.frobeniusNorm (A - T.eval)) ∧
      Matrix.frobeniusNorm (A - (Matrix.hosvd A r).eval) ≤
        Real.sqrt d * Matrix.frobeniusNorm (A - T_opt.eval) := by
  obtain ⟨T_opt, hOrth, hMin⟩ := Matrix.exists_best_tuckerDecomp A r
  refine ⟨T_opt, hOrth, hMin, ?_⟩
  exact hosvd_quasiOptimality_sqrtOrder A fun k ↦ (T_opt.rank_modeUnfold_eval_le k).trans
    (min_le_left _ _)

/-- **Exact truncated HOSVD recovery**: if every mode-`k` unfolding rank of `A` is at most `r k`,
then `(Matrix.hosvd A r).eval = A`. -/
theorem hosvd_exact_of_rank_le {A : ((k : Fin d) → Fin (n k)) → ℝ} {r : Fin d → ℕ}
    (hA : ∀ k : Fin d, (Matrix.modeUnfold k A).rank ≤ r k) :
    (Matrix.hosvd A r).eval = A := by
  have hle : Matrix.frobeniusNorm (A - (Matrix.hosvd A r).eval) ≤ 0 := by
    have hq := hosvd_quasiOptimality_sqrtOrder A (B := A) hA
    simpa only [sub_self, Matrix.frobeniusNorm_zero, mul_zero] using hq
  have hzero : Matrix.frobeniusNorm (A - (Matrix.hosvd A r).eval) = 0 :=
    le_antisymm hle (Matrix.frobeniusNorm_nonneg _)
  exact (sub_eq_zero.mp ((Matrix.frobeniusNorm_eq_zero _).mp hzero)).symm

/-- **Relative-error `√d`-quasi-optimality**: for any nonzero tensor `A ≠ 0` and any tensor `B`
with `(modeUnfold k B).rank ≤ r k` for all `k`,
`frobeniusNorm (A - (hosvd A r).eval) / frobeniusNorm A ≤
  √d * (frobeniusNorm (A - B) / frobeniusNorm A)`. -/
theorem hosvd_relError_le_sqrtOrder {A : ((k : Fin d) → Fin (n k)) → ℝ} (hA : A ≠ 0)
    {r : Fin d → ℕ} {B : ((k : Fin d) → Fin (n k)) → ℝ}
    (hB : ∀ k : Fin d, (Matrix.modeUnfold k B).rank ≤ r k) :
    Matrix.frobeniusNorm (A - (Matrix.hosvd A r).eval) / Matrix.frobeniusNorm A ≤
      Real.sqrt d * (Matrix.frobeniusNorm (A - B) / Matrix.frobeniusNorm A) := by
  have hnorm_pos : 0 < Matrix.frobeniusNorm A :=
    lt_of_le_of_ne (Matrix.frobeniusNorm_nonneg A)
      (Ne.symm ((Matrix.frobeniusNorm_eq_zero A).not.mpr hA))
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hosvd_quasiOptimality_sqrtOrder A hB) hnorm_pos.le

/-- **Relative-error `√d`-quasi-optimality for Tucker decompositions**: for any nonzero tensor
`A ≠ 0` and any `T : Matrix.TuckerDecomp d n r ℝ`,
`frobeniusNorm (A - (hosvd A r).eval) / frobeniusNorm A ≤
  √d * (frobeniusNorm (A - T.eval) / frobeniusNorm A)`. -/
theorem hosvd_relError_tucker_le_sqrtOrder {A : ((k : Fin d) → Fin (n k)) → ℝ} (hA : A ≠ 0)
    {r : Fin d → ℕ} (T : Matrix.TuckerDecomp d n r ℝ) :
    Matrix.frobeniusNorm (A - (Matrix.hosvd A r).eval) / Matrix.frobeniusNorm A ≤
      Real.sqrt d * (Matrix.frobeniusNorm (A - T.eval) / Matrix.frobeniusNorm A) :=
  hosvd_relError_le_sqrtOrder hA T.rank_modeUnfold_eval_le

end HosvdQuasiOptimality

/-! ### 4. Concrete Examples -/

section Witnesses

/-- Concrete `2 × 2` real example for mode-product Frobenius isometry: the Givens
rotation `Matrix.givensFinTwo` acts nontrivially along mode `0` on the `2 × 2` identity tensor
(producing a nonzero off-diagonal entry `-4/5` where the tensor vanishes) while preserving
`Matrix.frobeniusNorm`. -/
private theorem exists_modeProduct_isometry_witness :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (A : ((k : Fin 2) → Fin 2) → ℝ),
      Q.IsOrthonormalCols ∧ Q 0 1 ≠ 0 ∧ A ≠ 0 ∧
        (∃ i : (k : Fin 2) → Fin (Function.update (fun _ : Fin 2 ↦ 2) 0 2 k),
          A (fun k ↦ ⟨(i k).1, by
            fin_cases k
            · exact (i 0).2
            · exact (i 1).2⟩) = 0 ∧
          modeProduct (n := fun _ : Fin 2 ↦ 2) (0 : Fin 2) Q A i ≠ 0) ∧
        Matrix.frobeniusNorm (modeProduct (n := fun _ : Fin 2 ↦ 2) (0 : Fin 2) Q A) =
          Matrix.frobeniusNorm A := by
  let A : ((k : Fin 2) → Fin 2) → ℝ := fun i ↦ if i 0 = i 1 then 1 else 0
  refine ⟨Matrix.givensFinTwo, A, Matrix.isOrthonormalCols_givensFinTwo,
    Matrix.givensFinTwo_offDiag_ne_zero, ?_, ?_,
    modeProduct_frobenius_isometry (n := fun _ : Fin 2 ↦ 2) (0 : Fin 2)
      Matrix.isOrthonormalCols_givensFinTwo A⟩
  · intro hzero
    have h00 := congrFun hzero (fun _ ↦ 0)
    simp [A] at h00
  · let idx : (k : Fin 2) → Fin (Function.update (fun _ : Fin 2 ↦ 2) 0 2 k) :=
      fun k ↦ ⟨k.1, by fin_cases k <;> decide⟩
    refine ⟨idx, ?_, ?_⟩
    · simp [idx, A]
    · rw [modeProduct_apply, Fin.sum_univ_two]
      have h01 : Matrix.updateModeIndex (n := fun _ : Fin 2 ↦ 2) (0 : Fin 2) idx 0 =
          fun k ↦ k := by
        ext k; fin_cases k
        · exact congrArg Fin.val (Matrix.updateModeIndex_same (0 : Fin 2) idx 0)
        · rw [Matrix.updateModeIndex_ne (by decide)]; rfl
      have h11 : Matrix.updateModeIndex (n := fun _ : Fin 2 ↦ 2) (0 : Fin 2) idx 1 =
          fun _ ↦ 1 := by
        ext k; fin_cases k
        · exact congrArg Fin.val (Matrix.updateModeIndex_same (0 : Fin 2) idx 1)
        · rw [Matrix.updateModeIndex_ne (by decide)]; rfl
      rw [h01, h11]
      simp [idx, Matrix.givensFinTwo_def, A]

/-- Concrete `2 × 2` complex unitary mode-product witness for `unitary_modeProduct_sum_normSq`
with a nontrivial diagonal unitary matrix `diag(i, 1)`. -/
private theorem exists_unitary_modeProduct_complex_witness :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℂ) (A : ((k : Fin 2) → Fin 2) → ℂ),
      Q.IsUnitaryCols ∧ Q ≠ 1 ∧ A ≠ 0 ∧
        ∑ i : (d : Fin 2) → Fin (Function.update (fun _ : Fin 2 ↦ 2) 0 2 d),
            ‖modeProduct (n := fun _ : Fin 2 ↦ 2) (0 : Fin 2) Q A i‖ ^ 2 =
          ∑ idx : (d : Fin 2) → Fin 2, ‖A idx‖ ^ 2 := by
  let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![Complex.I, 1]
  let A : ((k : Fin 2) → Fin 2) → ℂ := fun i ↦ if i 0 = i 1 then 1 else 0
  have hQ : Q.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨Q, A, hQ, ?_, ?_,
    unitary_modeProduct_sum_normSq (n := fun _ : Fin 2 ↦ 2) (0 : Fin 2) hQ A⟩
  · intro h1
    have h00 := congrFun (congrFun h1 0) 0
    simp only [Q, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.one_apply_eq] at h00
    have him := congrArg Complex.im h00
    simp at him
  · intro h0
    have h00 := congrFun h0 (fun _ ↦ 0)
    simp [A] at h00

private def witnessTensor3 : ((k : Fin 3) → Fin 2) → ℝ :=
  fun i ↦ if i 0 = 0 ∧ i 1 = 0 ∧ i 2 = 0 then 2
    else if i 0 = 0 ∧ i 1 = 1 ∧ i 2 = 1 then 1 else 0

private lemma diag_proj_eq_of_hosvd_witness
    {A : ((k : Fin 3) → Fin 2) → ℝ} {k : Fin 3}
    (hnorm_col0 : 2 ≤ (Matrix.modeUnfold k A).singularValue 0)
    (hquad : ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖(Matrix.modeUnfold k A)ᵀ.toEuclideanLin x‖ ^ 2 ≤ 4 * x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) :
    Matrix.hosvdFactor A (fun _ ↦ 1) k * (Matrix.hosvdFactor A (fun _ ↦ 1) k)ᵀ =
      Matrix.diagonal ![1, 0] := by
  let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.hosvdFactor A (fun _ ↦ 1) k
  have hbasis : (Matrix.modeUnfold k A).IsTopLeftSingularBasis 1 U :=
    Matrix.isTopLeftSingularBasis_hosvdFactor A (fun _ ↦ 1) k
  have hU_orth : U.IsOrthonormalCols := Matrix.isOrthonormalCols_hosvdFactor A (fun _ ↦ 1) k
  let x : EuclideanSpace ℝ (Fin 2) := U.toEuclideanLin (EuclideanSpace.single 0 1)
  have hx_norm : ‖x‖ = 1 := by
    dsimp only [x]; rw [hU_orth.norm_toEuclideanLin]
    simp [EuclideanSpace.single, PiLp.norm_single]
  have hx_sq : x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq x
    rw [hx_norm, one_pow, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hlow := ((Matrix.isTopLeftSingularBasis_def _ _ _).mp hbasis).2.2.1 x ⟨_, rfl⟩
  simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, hx_norm, mul_one] at hlow
  have h4 : 4 ≤ 4 * x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
    have hle := (pow_le_pow_left₀ (by positivity) (hnorm_col0.trans hlow) 2).trans (hquad x)
    norm_num at hle; exact hle
  have hx1 : x.ofLp 1 = 0 := by nlinarith
  have hx0 : x.ofLp 0 ^ 2 = 1 := by nlinarith
  have hU0 : U 0 0 = x.ofLp 0 := by
    dsimp only [x]; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hU1 : U 1 0 = x.ofLp 1 := by
    dsimp only [x]; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  ext i j
  change (U * Uᵀ) i j = Matrix.diagonal (![1, 0] : Fin 2 → ℝ) i j
  rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> dsimp
  · rw [hU0, ← sq, hx0]; simp
  · rw [hU1, hx1]; simp
  · rw [hU1, hx1]; simp
  · rw [hU1, hx1]; simp

private lemma modeUnfold_rank_witness_zero :
    (Matrix.modeUnfold (0 : Fin 3) witnessTensor3).rank = 1 := by
  let P : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let Q : Matrix (Fin 1) ((j : {j : Fin 3 // j ≠ 0}) → Fin 2) ℝ :=
    Matrix.of fun _ rest ↦
      if rest ⟨1, by decide⟩ = 0 ∧ rest ⟨2, by decide⟩ = 0 then 2
      else if rest ⟨1, by decide⟩ = 1 ∧ rest ⟨2, by decide⟩ = 1 then 1 else 0
  have hfac : Matrix.modeUnfold (0 : Fin 3) witnessTensor3 = P * Q := by
    ext i rest
    rw [Matrix.modeUnfold_apply, Matrix.mul_apply, Fin.sum_univ_one]
    simp only [P, Q, witnessTensor3, Matrix.of_apply, ↓reduceDIte]
    by_cases hi : i = 0 <;> simp [hi]
  have hle : (Matrix.modeUnfold (0 : Fin 3) witnessTensor3).rank ≤ 1 := by
    rw [hfac]
    exact (Matrix.rank_mul_le_left P Q).trans
      (by simpa only [Fintype.card_fin] using P.rank_le_card_width)
  let E₁ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ i ↦ if i = 0 then 1 else 0
  let E₂ : Matrix ((j : {j : Fin 3 // j ≠ 0}) → Fin 2) (Fin 1) ℝ :=
    Matrix.of fun rest _ ↦
      if rest ⟨1, by decide⟩ = 0 ∧ rest ⟨2, by decide⟩ = 0 then (1 / 2 : ℝ) else 0
  have hmul : E₁ * Matrix.modeUnfold (0 : Fin 3) witnessTensor3 * E₂ =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext a b
    fin_cases a; fin_cases b
    simp only [Matrix.mul_apply, E₁, E₂, Matrix.of_apply, Matrix.modeUnfold_apply, witnessTensor3,
      Fin.sum_univ_two, Matrix.one_apply_eq]
    rw [Finset.sum_eq_single (fun _ ↦ 0)]
    · have h10 : (1 : Fin 3) ≠ 0 := by decide
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      simp [h10, h20]
    · intro rest _ hne
      have hnot : ¬ (rest ⟨1, by decide⟩ = 0 ∧ rest ⟨2, by decide⟩ = 0) := by
        rintro ⟨h1, h2⟩; apply hne; funext ⟨j, hj⟩
        fin_cases j
        · exact absurd rfl hj
        · exact h1
        · exact h2
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hge : 1 ≤ (Matrix.modeUnfold (0 : Fin 3) witnessTensor3).rank := by
    calc 1 = Fintype.card (Fin 1) := (Fintype.card_fin 1).symm
      _ = (1 : Matrix (Fin 1) (Fin 1) ℝ).rank := Matrix.rank_one.symm
      _ = (E₁ * Matrix.modeUnfold (0 : Fin 3) witnessTensor3 * E₂).rank := by rw [hmul]
      _ ≤ (E₁ * Matrix.modeUnfold (0 : Fin 3) witnessTensor3).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (Matrix.modeUnfold (0 : Fin 3) witnessTensor3).rank := Matrix.rank_mul_le_right _ _
  omega

private lemma fin_two_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

open scoped Matrix.Norms.Frobenius in
private lemma hosvdModeTailSq_witness_eq
    (hU : ∀ k : Fin 3, Matrix.hosvdFactor witnessTensor3 (fun _ ↦ 1) k *
        (Matrix.hosvdFactor witnessTensor3 (fun _ ↦ 1) k)ᵀ =
        Matrix.diagonal (![1, 0] : Fin 2 → ℝ))
    (k : Fin 3) :
    Matrix.hosvdModeTailSq witnessTensor3 (fun _ ↦ 1) k =
      ∑ rest : (j : {j : Fin 3 // j ≠ k}) → Fin 2,
        (Matrix.modeUnfold k witnessTensor3 1 rest) ^ 2 := by
  let P : Matrix (Fin 2) ((j : {j : Fin 3 // j ≠ k}) → Fin 2) ℝ :=
    (1 - Matrix.diagonal (![1, 0] : Fin 2 → ℝ)) * Matrix.modeUnfold k witnessTensor3
  have hsq :=
    Matrix.IsTopLeftSingularBasis.frobenius_norm_one_sub_mul_transpose_mul_sq
      (Matrix.isTopLeftSingularBasis_hosvdFactor witnessTensor3 (fun _ ↦ 1) k)
  have hIco : Finset.Ico 1 (min (Fintype.card (Fin 2))
      (Fintype.card ((j : {j : Fin 3 // j ≠ k}) → Fin 2))) = Finset.Ico 1 2 := by
    have hc1 : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
    have hc2 : Fintype.card ((j : {j : Fin 3 // j ≠ k}) → Fin 2) = 4 := by
      fin_cases k <;> decide
    rw [hc1, hc2]; decide
  change ‖(1 - Matrix.hosvdFactor witnessTensor3 (fun _ ↦ 1) k *
      (Matrix.hosvdFactor witnessTensor3 (fun _ ↦ 1) k)ᵀ) *
      Matrix.modeUnfold k witnessTensor3‖ ^ 2 = _ at hsq
  rw [hU k, show min (1 : ℕ) 2 = 1 from rfl, hIco] at hsq
  change ‖P‖ ^ 2 = _ at hsq
  rw [Matrix.hosvdModeTailSq_def, ← hsq]
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp_rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [Fin.sum_univ_two]
  have hrow0 : ∀ rest : (j : {j : Fin 3 // j ≠ k}) → Fin 2, P 0 rest = 0 := fun rest ↦ by
    simp [P, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
  have hrow1 : ∀ rest : (j : {j : Fin 3 // j ≠ k}) → Fin 2,
      P 1 rest = Matrix.modeUnfold k witnessTensor3 1 rest := fun rest ↦ by
    simp [P, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
  simp_rw [hrow0, hrow1, zero_pow two_ne_zero, Finset.sum_const_zero, zero_add]

/-- Concrete `2 × 2 × 2` (`d = 3`) exact-recovery and strict-truncation HOSVD witness:
for the rank-`(1, 2, 2)` tensor `A(0,0,0) = 2`, `A(0,1,1) = 1`, HOSVD at `rExact = ![1, 2, 2]`
compresses mode `0` (`rExact 0 < 2`) with exact recovery `(hosvd A rExact).eval = A`, while
truncating at `rTrunc = fun _ ↦ 1` yields strictly positive Frobenius error `0 < ‖A - Â‖_F`
and strict inequality in both the singular-value tail bound (`‖A - Â‖_F < √(∑ k, tail_k)`)
and the `√3`-quasi-optimality bound (`‖A - Â‖_F < √3 * ‖A - B‖_F`). -/
private theorem exists_hosvd_exact_and_strict_witness :
    ∃ (A : ((k : Fin 3) → Fin 2) → ℝ) (rExact rTrunc : Fin 3 → ℕ),
      (∀ k : Fin 3, (Matrix.modeUnfold k A).rank ≤ rExact k) ∧
      rExact 0 < 2 ∧
      (Matrix.hosvd A rExact).eval = A ∧
      0 < Matrix.frobeniusNorm (A - (Matrix.hosvd A rTrunc).eval) ∧
      Matrix.frobeniusNorm (A - (Matrix.hosvd A rTrunc).eval) <
        Real.sqrt (∑ k : Fin 3, Matrix.hosvdModeTailSq A rTrunc k) ∧
      ∃ B : ((k : Fin 3) → Fin 2) → ℝ,
        (∀ k : Fin 3, (Matrix.modeUnfold k B).rank ≤ rTrunc k) ∧
        Matrix.frobeniusNorm (A - (Matrix.hosvd A rTrunc).eval) <
          Real.sqrt 3 * Matrix.frobeniusNorm (A - B) := by
  let A := witnessTensor3
  let rExact : Fin 3 → ℕ := ![1, 2, 2]
  let rTrunc : Fin 3 → ℕ := fun _ ↦ 1
  have hrankExact : ∀ k : Fin 3, (Matrix.modeUnfold k A).rank ≤ rExact k := fun k ↦ by
    fin_cases k
    · simpa [rExact, A] using modeUnfold_rank_witness_zero.le
    · simpa [rExact] using (Matrix.modeUnfold (1 : Fin 3) A).rank_le_card_height
    · simpa [rExact] using (Matrix.modeUnfold (2 : Fin 3) A).rank_le_card_height
  have hExact : (Matrix.hosvd A rExact).eval = A := hosvd_exact_of_rank_le hrankExact
  have hU0 : Matrix.hosvdFactor A rTrunc 0 * (Matrix.hosvdFactor A rTrunc 0)ᵀ =
      Matrix.diagonal (![1, 0] : Fin 2 → ℝ) := by
    let U0 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.hosvdFactor A (fun _ ↦ 1) 0
    have hbasis : (Matrix.modeUnfold (0 : Fin 3) A).IsTopLeftSingularBasis 1 U0 :=
      Matrix.isTopLeftSingularBasis_hosvdFactor A (fun _ ↦ 1) 0
    have hrank0 : (Matrix.modeUnfold (0 : Fin 3) A).rank = 1 := modeUnfold_rank_witness_zero
    have hproj : U0 * U0ᵀ * Matrix.modeUnfold (0 : Fin 3) A = Matrix.modeUnfold (0 : Fin 3) A :=
      ((Matrix.isTopLeftSingularBasis_iff_of_rank_eq hrank0 _).mp hbasis).2
    let P := U0 * U0ᵀ
    have hPsymm : Pᵀ = P := by
      dsimp only [P]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    have hcol0 := congrFun (congrFun hproj 0) (fun _ ↦ 0)
    have hcol1 := congrFun (congrFun hproj 1) (fun _ ↦ 0)
    rw [Matrix.mul_apply, Fin.sum_univ_two] at hcol0 hcol1
    have hA00 : Matrix.modeUnfold (0 : Fin 3) A 0 (fun _ ↦ 0) = 2 := by
      simp [Matrix.modeUnfold_apply, A, witnessTensor3]
    have hA10 : Matrix.modeUnfold (0 : Fin 3) A 1 (fun _ ↦ 0) = 0 := by
      simp [Matrix.modeUnfold_apply, A, witnessTensor3]
    change P 0 0 * _ + P 0 1 * _ = _ at hcol0
    change P 1 0 * _ + P 1 1 * _ = _ at hcol1
    rw [hA00, hA10, mul_zero, add_zero] at hcol0 hcol1
    have hP00 : P 0 0 = 1 := by linarith
    have hP10 : P 1 0 = 0 := by linarith
    have hP01 : P 0 1 = 0 := by
      simpa only [Matrix.transpose_apply] using (congrFun (congrFun hPsymm 0) 1).symm.trans hP10
    have hU10 : U0 1 0 = 0 := by
      have hsq : U0 0 0 * U0 0 0 = 1 := by
        rw [← hP00]; simp [P, Matrix.mul_apply]
      have h10 : U0 1 0 * U0 0 0 = 0 := by
        rw [← hP10]; simp [P, Matrix.mul_apply]
      have hne0 : U0 0 0 ≠ 0 := fun h ↦ by simp [h] at hsq
      exact (mul_eq_zero.mp h10).resolve_right hne0
    have hP11 : P 1 1 = 0 := by
      simp [P, Matrix.mul_apply, hU10]
    change P = Matrix.diagonal (![1, 0] : Fin 2 → ℝ)
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, hP00, hP01, hP10, hP11]
  have hU1 : Matrix.hosvdFactor A rTrunc 1 * (Matrix.hosvdFactor A rTrunc 1)ᵀ =
      Matrix.diagonal (![1, 0] : Fin 2 → ℝ) := by
    refine diag_proj_eq_of_hosvd_witness ?_ ?_
    · have hsv : ‖(Matrix.modeUnfold (1 : Fin 3) A)ᵀ.toEuclideanLin
          (EuclideanSpace.single (0 : Fin 2) 1)‖ ≤
          (Matrix.modeUnfold (1 : Fin 3) A).singularValue 0 := by
        rw [← Matrix.singularValue_transpose, Matrix.singularValue_zero_eq_spectralNorm]
        simpa [EuclideanSpace.single, PiLp.norm_single] using
          Matrix.norm_toEuclideanLin_le_spectralNorm (Matrix.modeUnfold (1 : Fin 3) A)ᵀ
            (EuclideanSpace.single (0 : Fin 2) 1)
      refine le_trans ?_ hsv
      have h2 : ‖(Matrix.modeUnfold (1 : Fin 3) A)ᵀ.toEuclideanLin
          (EuclideanSpace.single (0 : Fin 2) 1)‖ ^ 2 = 4 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hterm : ∀ rest : (j : {j : Fin 3 // j ≠ 1}) → Fin 2,
            ‖((Matrix.modeUnfold (1 : Fin 3) A)ᵀ.toEuclideanLin
              (EuclideanSpace.single (0 : Fin 2) 1)).ofLp rest‖ ^ 2 =
              if rest ⟨0, by decide⟩ = 0 ∧ rest ⟨2, by decide⟩ = 0 then 4 else 0 := by
          intro rest
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            Matrix.transpose_apply, Matrix.modeUnfold_apply, EuclideanSpace.single,
            PiLp.single_apply, A, witnessTensor3]
          by_cases h0 : rest ⟨0, by decide⟩ = 0 <;>
            by_cases h2 : rest ⟨2, by decide⟩ = 0
          · simp [h0, h2]; norm_num
          · simp [h0, h2]
          · simp [h0, h2]
          · simp [h0, h2]
        simp_rw [hterm]
        let r0 : (j : {j : Fin 3 // j ≠ 1}) → Fin 2 := fun _ ↦ 0
        rw [Finset.sum_eq_single r0]
        · simp [r0]
        · intro rest _ hne
          rw [ite_eq_right_iff]; rintro ⟨h0, h2⟩
          exfalso; apply hne; funext ⟨j, hj⟩
          fin_cases j
          · exact h0
          · exact absurd rfl hj
          · exact h2
        · intro h; exact absurd (Finset.mem_univ _) h
      nlinarith [norm_nonneg ((Matrix.modeUnfold (1 : Fin 3) A)ᵀ.toEuclideanLin
        (EuclideanSpace.single (0 : Fin 2) 1))]
    · intro x
      rw [EuclideanSpace.norm_sq_eq]
      let r00 : (j : {j : Fin 3 // j ≠ 1}) → Fin 2 := fun _ ↦ 0
      let r01 : (j : {j : Fin 3 // j ≠ 1}) → Fin 2 := fun j ↦ if j.1 = 0 then 0 else 1
      have hterm : ∀ rest : (j : {j : Fin 3 // j ≠ 1}) → Fin 2,
          ‖((Matrix.modeUnfold (1 : Fin 3) A)ᵀ.toEuclideanLin x).ofLp rest‖ ^ 2 =
            if rest = r00 then 4 * x.ofLp 0 ^ 2 else if rest = r01 then x.ofLp 1 ^ 2 else 0 := by
        intro rest
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply, Matrix.modeUnfold_apply, Fin.sum_univ_two, A, witnessTensor3]
        have hr00 : rest = r00 ↔ rest ⟨0, by decide⟩ = 0 ∧ rest ⟨2, by decide⟩ = 0 := by
          constructor
          · rintro rfl; simp [r00]
          · rintro ⟨h0, h2⟩; funext ⟨j, hj⟩
            fin_cases j
            · exact h0
            · exact absurd rfl hj
            · exact h2
        have hr01 : rest = r01 ↔ rest ⟨0, by decide⟩ = 0 ∧ rest ⟨2, by decide⟩ = 1 := by
          constructor
          · rintro rfl; simp [r01]
          · rintro ⟨h0, h2⟩; funext ⟨j, hj⟩
            fin_cases j
            · exact h0
            · exact absurd rfl hj
            · exact h2
        by_cases h0 : rest ⟨0, by decide⟩ = 0 <;> by_cases h2 : rest ⟨2, by decide⟩ = 0
        · have heq : rest = r00 := hr00.mpr ⟨h0, h2⟩
          subst heq
          have h4 : (2 * |x.ofLp 0|) ^ 2 = 4 * x.ofLp 0 ^ 2 := by
            rw [mul_pow, sq_abs]; norm_num
          simpa [r00, Real.norm_eq_abs] using h4
        · have h21 : rest ⟨2, by decide⟩ = 1 := by
            rcases fin_two_cases (rest ⟨2, by decide⟩) with h | h
            · exact absurd h h2
            · exact h
          have heq : rest = r01 := hr01.mpr ⟨h0, h21⟩
          have hne : r01 ≠ r00 := fun h ↦ by
            have := congrFun h ⟨2, by decide⟩; simp [r00, r01] at this
          subst heq; simp [r01, hne, Real.norm_eq_abs, sq_abs]
        · have hne0 : rest ≠ r00 := fun h ↦ h0 (hr00.mp h).1
          have hne1 : rest ≠ r01 := fun h ↦ h0 (hr01.mp h).1
          simp [hne0, hne1, h0]
        · have hne0 : rest ≠ r00 := fun h ↦ h0 (hr00.mp h).1
          have hne1 : rest ≠ r01 := fun h ↦ h0 (hr01.mp h).1
          simp [hne0, hne1, h0]
      simp_rw [hterm]
      have hsum2 : (∑ rest ∈ Finset.univ.erase r00,
          (if rest = r01 then x.ofLp 1 ^ 2 else 0)) = x.ofLp 1 ^ 2 := by
        have hne : r01 ≠ r00 := fun h ↦ by
          have := congrFun h ⟨2, by decide⟩; simp [r00, r01] at this
        rw [Finset.sum_eq_single r01]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩) h
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r00)]
      simp only [↓reduceIte]
      have hrest : (∑ rest ∈ Finset.univ.erase r00,
          if rest = r00 then 4 * x.ofLp 0 ^ 2 else if rest = r01 then x.ofLp 1 ^ 2 else 0) =
          ∑ rest ∈ Finset.univ.erase r00, if rest = r01 then x.ofLp 1 ^ 2 else 0 :=
        Finset.sum_congr rfl fun rest hr ↦ by simp only [Finset.ne_of_mem_erase hr, ↓reduceIte]
      rw [hrest, hsum2]
  have hU2 : Matrix.hosvdFactor A rTrunc 2 * (Matrix.hosvdFactor A rTrunc 2)ᵀ =
      Matrix.diagonal (![1, 0] : Fin 2 → ℝ) := by
    refine diag_proj_eq_of_hosvd_witness ?_ ?_
    · have hsv : ‖(Matrix.modeUnfold (2 : Fin 3) A)ᵀ.toEuclideanLin
          (EuclideanSpace.single (0 : Fin 2) 1)‖ ≤
          (Matrix.modeUnfold (2 : Fin 3) A).singularValue 0 := by
        rw [← Matrix.singularValue_transpose, Matrix.singularValue_zero_eq_spectralNorm]
        simpa [EuclideanSpace.single, PiLp.norm_single] using
          Matrix.norm_toEuclideanLin_le_spectralNorm (Matrix.modeUnfold (2 : Fin 3) A)ᵀ
            (EuclideanSpace.single (0 : Fin 2) 1)
      refine le_trans ?_ hsv
      have h2 : ‖(Matrix.modeUnfold (2 : Fin 3) A)ᵀ.toEuclideanLin
          (EuclideanSpace.single (0 : Fin 2) 1)‖ ^ 2 = 4 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hterm : ∀ rest : (j : {j : Fin 3 // j ≠ 2}) → Fin 2,
            ‖((Matrix.modeUnfold (2 : Fin 3) A)ᵀ.toEuclideanLin
              (EuclideanSpace.single (0 : Fin 2) 1)).ofLp rest‖ ^ 2 =
              if rest ⟨0, by decide⟩ = 0 ∧ rest ⟨1, by decide⟩ = 0 then 4 else 0 := by
          intro rest
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            Matrix.transpose_apply, Matrix.modeUnfold_apply, EuclideanSpace.single,
            PiLp.single_apply, A, witnessTensor3]
          by_cases h0 : rest ⟨0, by decide⟩ = 0 <;>
            by_cases h1 : rest ⟨1, by decide⟩ = 0
          · simp [h0, h1]; norm_num
          · simp [h0, h1]
          · simp [h0, h1]
          · simp [h0, h1]
        simp_rw [hterm]
        let r0 : (j : {j : Fin 3 // j ≠ 2}) → Fin 2 := fun _ ↦ 0
        rw [Finset.sum_eq_single r0]
        · simp [r0]
        · intro rest _ hne
          rw [ite_eq_right_iff]; rintro ⟨h0, h1⟩
          exfalso; apply hne; funext ⟨j, hj⟩
          fin_cases j
          · exact h0
          · exact h1
          · exact absurd rfl hj
        · intro h; exact absurd (Finset.mem_univ _) h
      nlinarith [norm_nonneg ((Matrix.modeUnfold (2 : Fin 3) A)ᵀ.toEuclideanLin
        (EuclideanSpace.single (0 : Fin 2) 1))]
    · intro x
      rw [EuclideanSpace.norm_sq_eq]
      let r00 : (j : {j : Fin 3 // j ≠ 2}) → Fin 2 := fun _ ↦ 0
      let r01 : (j : {j : Fin 3 // j ≠ 2}) → Fin 2 := fun j ↦ if j.1 = 0 then 0 else 1
      have hterm : ∀ rest : (j : {j : Fin 3 // j ≠ 2}) → Fin 2,
          ‖((Matrix.modeUnfold (2 : Fin 3) A)ᵀ.toEuclideanLin x).ofLp rest‖ ^ 2 =
            if rest = r00 then 4 * x.ofLp 0 ^ 2 else if rest = r01 then x.ofLp 1 ^ 2 else 0 := by
        intro rest
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply, Matrix.modeUnfold_apply, Fin.sum_univ_two, A, witnessTensor3]
        have hr00 : rest = r00 ↔ rest ⟨0, by decide⟩ = 0 ∧ rest ⟨1, by decide⟩ = 0 := by
          constructor
          · rintro rfl; simp [r00]
          · rintro ⟨h0, h1⟩; funext ⟨j, hj⟩
            fin_cases j
            · exact h0
            · exact h1
            · exact absurd rfl hj
        have hr01 : rest = r01 ↔ rest ⟨0, by decide⟩ = 0 ∧ rest ⟨1, by decide⟩ = 1 := by
          constructor
          · rintro rfl; simp [r01]
          · rintro ⟨h0, h1⟩; funext ⟨j, hj⟩
            fin_cases j
            · exact h0
            · exact h1
            · exact absurd rfl hj
        by_cases h0 : rest ⟨0, by decide⟩ = 0 <;> by_cases h1 : rest ⟨1, by decide⟩ = 0
        · have heq : rest = r00 := hr00.mpr ⟨h0, h1⟩
          subst heq
          have h4 : (2 * |x.ofLp 0|) ^ 2 = 4 * x.ofLp 0 ^ 2 := by
            rw [mul_pow, sq_abs]; norm_num
          simpa [r00, Real.norm_eq_abs] using h4
        · have h11 : rest ⟨1, by decide⟩ = 1 := by
            rcases fin_two_cases (rest ⟨1, by decide⟩) with h | h
            · exact absurd h h1
            · exact h
          have heq : rest = r01 := hr01.mpr ⟨h0, h11⟩
          have hne : r01 ≠ r00 := fun h ↦ by
            have := congrFun h ⟨1, by decide⟩; simp [r00, r01] at this
          subst heq; simp [r01, hne, Real.norm_eq_abs, sq_abs]
        · have hne0 : rest ≠ r00 := fun h ↦ h0 (hr00.mp h).1
          have hne1 : rest ≠ r01 := fun h ↦ h0 (hr01.mp h).1
          simp [hne0, hne1, h0]
        · have hne0 : rest ≠ r00 := fun h ↦ h0 (hr00.mp h).1
          have hne1 : rest ≠ r01 := fun h ↦ h0 (hr01.mp h).1
          simp [hne0, hne1, h0]
      simp_rw [hterm]
      have hsum2 : (∑ rest ∈ Finset.univ.erase r00,
          (if rest = r01 then x.ofLp 1 ^ 2 else 0)) = x.ofLp 1 ^ 2 := by
        have hne : r01 ≠ r00 := fun h ↦ by
          have := congrFun h ⟨1, by decide⟩; simp [r00, r01] at this
        rw [Finset.sum_eq_single r01]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩) h
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r00)]
      simp only [↓reduceIte]
      have hrest : (∑ rest ∈ Finset.univ.erase r00,
          if rest = r00 then 4 * x.ofLp 0 ^ 2 else if rest = r01 then x.ofLp 1 ^ 2 else 0) =
          ∑ rest ∈ Finset.univ.erase r00, if rest = r01 then x.ofLp 1 ^ 2 else 0 :=
        Finset.sum_congr rfl fun rest hr ↦ by simp only [Finset.ne_of_mem_erase hr, ↓reduceIte]
      rw [hrest, hsum2]
  have hU : ∀ k : Fin 3, Matrix.hosvdFactor A rTrunc k * (Matrix.hosvdFactor A rTrunc k)ᵀ =
      Matrix.diagonal (![1, 0] : Fin 2 → ℝ) := fun k ↦ by
    fin_cases k
    · exact hU0
    · exact hU1
    · exact hU2
  let B : ((k : Fin 3) → Fin 2) → ℝ :=
    fun i ↦ if i 0 = 0 ∧ i 1 = 0 ∧ i 2 = 0 then 2 else 0
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  have heval_B : (Matrix.hosvd A rTrunc).eval = B := by
    rw [Matrix.hosvd_eval_eq_multilinearContract]
    have hP : (fun k : Fin 3 ↦
        Matrix.hosvdFactor A rTrunc k * (Matrix.hosvdFactor A rTrunc k)ᵀ) =
        fun _ : Fin 3 ↦ D := funext hU
    rw [hP]
    ext i
    rw [Matrix.multilinearContract_apply, Finset.sum_eq_single (fun _ ↦ 0)]
    · rcases fin_two_cases (i 0) with h0 | h0 <;>
        rcases fin_two_cases (i 1) with h1 | h1 <;>
        rcases fin_two_cases (i 2) with h2 | h2 <;>
        simp [B, A, D, witnessTensor3, Fin.prod_univ_three, h0, h1, h2]
    · intro θ _ hne
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
      have hk1 : θ k = 1 := by
        rcases fin_two_cases (θ k) with h | h
        · exact absurd h hk
        · exact h
      have hzero : (∏ j : Fin 3, D (i j) (θ j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) (by
          dsimp only [D]
          rw [Matrix.diagonal_apply]; split_ifs with h
          · rw [h, hk1]; simp
          · rfl)
      rw [hzero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have herr : Matrix.frobeniusNorm (A - (Matrix.hosvd A rTrunc).eval) = 1 := by
    rw [heval_B, Matrix.frobeniusNorm_def, Matrix.frobeniusInner_def]
    have hsum : (∑ i : (k : Fin 3) → Fin 2, (A - B) i * (A - B) i) = 1 := by
      let i011 : (k : Fin 3) → Fin 2 := ![0, 1, 1]
      rw [Finset.sum_eq_single i011]
      · simp [i011, A, witnessTensor3, B]
      · intro i _ hne
        rcases fin_two_cases (i 0) with h0 | h0 <;>
          rcases fin_two_cases (i 1) with h1 | h1 <;>
          rcases fin_two_cases (i 2) with h2 | h2
        · simp [A, witnessTensor3, B, h0, h1, h2]
        · simp [A, witnessTensor3, B, h0, h1, h2]
        · simp [A, witnessTensor3, B, h0, h1, h2]
        · exfalso; apply hne; funext k; fin_cases k <;> simp [i011, h0, h1, h2]
        · simp [A, witnessTensor3, B, h0, h1, h2]
        · simp [A, witnessTensor3, B, h0, h1, h2]
        · simp [A, witnessTensor3, B, h0, h1, h2]
        · simp [A, witnessTensor3, B, h0, h1, h2]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, Real.sqrt_one]
  have htail_sum : ∑ k : Fin 3, Matrix.hosvdModeTailSq A rTrunc k = 2 := by
    have hnorm_sq : ∀ k : Fin 3, Matrix.hosvdModeTailSq A rTrunc k =
        ∑ rest : (j : {j : Fin 3 // j ≠ k}) → Fin 2,
          (Matrix.modeUnfold k A 1 rest) ^ 2 := hosvdModeTailSq_witness_eq hU
    have ht0 : Matrix.hosvdModeTailSq A rTrunc 0 = 0 := by
      rw [hnorm_sq 0]
      refine Finset.sum_eq_zero fun rest _ ↦ ?_
      simp [Matrix.modeUnfold_apply, A, witnessTensor3]
    have ht1 : Matrix.hosvdModeTailSq A rTrunc 1 = 1 := by
      rw [hnorm_sq 1]
      have hval : ∀ rest : (j : {j : Fin 3 // j ≠ 1}) → Fin 2,
          Matrix.modeUnfold (1 : Fin 3) A 1 rest =
            if rest ⟨0, by decide⟩ = 0 ∧ rest ⟨2, by decide⟩ = 1 then 1 else 0 := fun rest ↦ by
        simp only [Matrix.modeUnfold_apply, A, witnessTensor3]
        have h01 : (0 : Fin 3) ≠ 1 := by decide
        have h21 : (2 : Fin 3) ≠ 1 := by decide
        simp [h01, h21]
      simp_rw [hval]
      let r11 : (j : {j : Fin 3 // j ≠ 1}) → Fin 2 := fun j ↦ if j.1 = 0 then 0 else 1
      rw [Finset.sum_eq_single r11]
      · simp [r11]
      · intro rest _ hne
        have hnot : ¬ (rest ⟨0, by decide⟩ = 0 ∧ rest ⟨2, by decide⟩ = 1) := by
          rintro ⟨h0, h2⟩; apply hne; funext ⟨j, hj⟩
          fin_cases j
          · exact h0
          · exact absurd rfl hj
          · exact h2
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    have ht2 : Matrix.hosvdModeTailSq A rTrunc 2 = 1 := by
      rw [hnorm_sq 2]
      have hval : ∀ rest : (j : {j : Fin 3 // j ≠ 2}) → Fin 2,
          Matrix.modeUnfold (2 : Fin 3) A 1 rest =
            if rest ⟨0, by decide⟩ = 0 ∧ rest ⟨1, by decide⟩ = 1 then 1 else 0 := fun rest ↦ by
        simp only [Matrix.modeUnfold_apply, A, witnessTensor3]
        have h02 : (0 : Fin 3) ≠ 2 := by decide
        have h12 : (1 : Fin 3) ≠ 2 := by decide
        simp [h02, h12]
      simp_rw [hval]
      let r11 : (j : {j : Fin 3 // j ≠ 2}) → Fin 2 := fun j ↦ if j.1 = 0 then 0 else 1
      rw [Finset.sum_eq_single r11]
      · simp [r11]
      · intro rest _ hne
        have hnot : ¬ (rest ⟨0, by decide⟩ = 0 ∧ rest ⟨1, by decide⟩ = 1) := by
          rintro ⟨h0, h1⟩; apply hne; funext ⟨j, hj⟩
          fin_cases j
          · exact h0
          · exact h1
          · exact absurd rfl hj
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Fin.sum_univ_three, ht0, ht1, ht2]
    norm_num
  have hrankB : ∀ k : Fin 3, (Matrix.modeUnfold k B).rank ≤ rTrunc k := fun k ↦ by
    have hBu : B = Matrix.outerProd
        (fun (j : Fin 3) (a : Fin 2) ↦ if a = 0 then if j = 0 then (2 : ℝ) else 1 else 0) := by
      ext i
      rcases fin_two_cases (i 0) with h0 | h0 <;>
        rcases fin_two_cases (i 1) with h1 | h1 <;>
        rcases fin_two_cases (i 2) with h2 | h2 <;>
        simp [B, Matrix.outerProd_apply, Fin.prod_univ_three, h0, h1, h2]
    rw [hBu, Matrix.modeUnfold_outerProd]
    have hrank1 := Matrix.rank_sum_smul_vecMulVec_le (fun _ : Fin 1 ↦ (1 : ℝ))
      (fun _ (a : Fin 2) ↦ if a = 0 then if k = 0 then (2 : ℝ) else 1 else 0)
      (fun _ (rest : (j : {j : Fin 3 // j ≠ k}) → Fin 2) ↦
        ∏ j : {j : Fin 3 // j ≠ k},
          (if rest j = 0 then if j.1 = 0 then (2 : ℝ) else 1 else 0))
    simpa [Fin.sum_univ_one, rTrunc] using hrank1
  have herr_B : Matrix.frobeniusNorm (A - B) = 1 := by
    rw [← heval_B]; exact herr
  refine ⟨A, rExact, rTrunc, hrankExact, by decide, hExact, by linarith, ?_, B, hrankB, ?_⟩
  · rw [herr, htail_sum]
    have h1 : (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    rw [h1]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [herr, herr_B, mul_one]
    have h1 : (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    rw [h1]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end Witnesses

end PaperLib.NumericalAnalysis.TensorMethod
