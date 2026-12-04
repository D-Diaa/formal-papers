module

public import PaperLib.LinearAlgebra.TensorAlgebra.TensorExp
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Discrete Signature Kernels and Positive Semidefiniteness

This module develops discrete signature kernels associated with an arbitrary two-variable kernel
`k : X → X → ℝ` on discrete paths `x : Fin (L + 1) → X` and `y : Fin (L' + 1) → X`:

1. **Rectangular kernel cross-differences (`RoughPath.kernelCrossDiff`)**:
   the two-dimensional discrete difference
   `k (x i.succ) (y j.succ) - k (x i.succ) (y j.castSucc) -`
   `k (x i.castSucc) (y j.succ) + k (x i.castSucc) (y j.castSucc)`,
   symmetry under symmetric `k`, and exact inner-product factorization
   `⟪φ (x i.succ) - φ (x i.castSucc), φ (y j.succ) - φ (y j.castSucc)⟫_ℝ` when
   `k u v = ⟪φ u, φ v⟫_ℝ`.
2. **Order-`p` and order-`1` level-`m` discrete signature kernels
   (`RoughPath.discreteSigKernelLevel`, `RoughPath.discreteSigKernelOrderOneLevel`)**:
   double simplex sums weighted by `ExtendedTensorAlgebra.orderPCoeff ℝ p`, level-`0` unit
   normalization (`= 1`), symmetry, and specialization at `p = 1` to the strict-simplex order-`1`
   discrete signature kernel.
3. **Truncated discrete signature kernels (`RoughPath.discreteSigKernelTrunc`)**:
   partial sums `∑ m ∈ Finset.range (M + 1), discreteSigKernelLevel k p m x y` with base, successor,
   and symmetry identities.
4. **Euclidean feature inner-product factorization and positive semidefiniteness**:
   for `φ : X → EuclideanSpace ℝ ι` (`[Fintype ι]`), expansion of
   `discreteSigKernelLevel (fun u v ↦ ⟪φ u, φ v⟫_ℝ) p m x y` as the finite coordinate inner product
   of degree-`m` coordinates of `ExtendedTensorAlgebra.orderPSignatureProd`, deducing
   `ProbabilityTheory.IsCovarianceKernel` on both variable-length paths `Σ L : ℕ, Fin (L + 1) → X`
   and fixed-length paths `Fin (L + 1) → X` for every level `m` and truncation order `M`, together
   with a nontrivial positive witness at level `m = 2` on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `RoughPath.kernelCrossDiff`, `RoughPath.kernelCrossDiff_def`, `RoughPath.kernelCrossDiff_symm`,
  `RoughPath.kernelCrossDiff_inner`, `RoughPath.kernelCrossDiff_inner_of_eq`.
- `RoughPath.discreteSigKernelLevel`, `RoughPath.discreteSigKernelLevel_def`,
  `RoughPath.discreteSigKernelLevel_zero`, `RoughPath.discreteSigKernelLevel_symm`,
  `RoughPath.discreteSigKernelOrderOneLevel`, `RoughPath.discreteSigKernelOrderOneLevel_def`,
  `RoughPath.discreteSigKernelLevel_one_eq_orderOne`.
- `RoughPath.discreteSigKernelTrunc`, `RoughPath.discreteSigKernelTrunc_def`,
  `RoughPath.discreteSigKernelTrunc_zero`, `RoughPath.discreteSigKernelTrunc_succ`,
  `RoughPath.discreteSigKernelTrunc_symm`.
- `RoughPath.discreteSigKernelLevel_inner_euclidean`,
  `RoughPath.discreteSigKernelLevel_inner_euclidean_of_eq`,
  `RoughPath.isCovarianceKernel_discreteSigKernelLevel_sigma`,
  `RoughPath.isCovarianceKernel_discreteSigKernelLevel`,
  `RoughPath.isCovarianceKernel_discreteSigKernelTrunc_sigma`,
  `RoughPath.isCovarianceKernel_discreteSigKernelTrunc`,
  `RoughPath.exists_nontrivial_discreteSigKernel_witness`.
-/

public section

open scoped InnerProductSpace

namespace RoughPath

/-! ### 1. Rectangular kernel cross-differences -/

section CrossDiff

/-- Rectangular second difference of a two-variable kernel `k : X → X → ℝ` along step `i` of
`x : Fin (L + 1) → X` and step `j` of `y : Fin (L' + 1) → X`. -/
@[expose] def kernelCrossDiff {X : Type*} (k : X → X → ℝ) {L L' : ℕ}
    (x : Fin (L + 1) → X) (y : Fin (L' + 1) → X) (i : Fin L) (j : Fin L') : ℝ :=
  k (x i.succ) (y j.succ) - k (x i.succ) (y j.castSucc) -
    k (x i.castSucc) (y j.succ) + k (x i.castSucc) (y j.castSucc)

/-- Definitional unfolding of `kernelCrossDiff`. -/
theorem kernelCrossDiff_def {X : Type*} (k : X → X → ℝ) {L L' : ℕ}
    (x : Fin (L + 1) → X) (y : Fin (L' + 1) → X) (i : Fin L) (j : Fin L') :
    kernelCrossDiff k x y i j =
      k (x i.succ) (y j.succ) - k (x i.succ) (y j.castSucc) -
        k (x i.castSucc) (y j.succ) + k (x i.castSucc) (y j.castSucc) := rfl

/-- Symmetry of `kernelCrossDiff` when `k` is symmetric. -/
theorem kernelCrossDiff_symm {X : Type*} {k : X → X → ℝ} (hk : ∀ a b, k a b = k b a)
    {L L' : ℕ} (x : Fin (L + 1) → X) (y : Fin (L' + 1) → X) (i : Fin L) (j : Fin L') :
    kernelCrossDiff k x y i j = kernelCrossDiff k y x j i := by
  simp only [kernelCrossDiff_def, hk (x i.succ) (y j.succ), hk (x i.succ) (y j.castSucc),
    hk (x i.castSucc) (y j.succ), hk (x i.castSucc) (y j.castSucc)]
  ring

/-- Inner-product factorization of `kernelCrossDiff` for a feature map `φ : X → E` into a real
inner product space. -/
theorem kernelCrossDiff_inner {X E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : X → E) {L L' : ℕ} (x : Fin (L + 1) → X) (y : Fin (L' + 1) → X)
    (i : Fin L) (j : Fin L') :
    kernelCrossDiff (fun u v ↦ ⟪φ u, φ v⟫_ℝ) x y i j =
      ⟪φ (x i.succ) - φ (x i.castSucc), φ (y j.succ) - φ (y j.castSucc)⟫_ℝ := by
  simp only [kernelCrossDiff_def, inner_sub_left, inner_sub_right]
  ring

/-- Inner-product factorization of `kernelCrossDiff` for any kernel `k` pointwise equal to
`⟪φ ·, φ ·⟫_ℝ`. -/
theorem kernelCrossDiff_inner_of_eq {X E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : X → X → ℝ} {φ : X → E} (hk : ∀ u v, k u v = ⟪φ u, φ v⟫_ℝ) {L L' : ℕ}
    (x : Fin (L + 1) → X) (y : Fin (L' + 1) → X) (i : Fin L) (j : Fin L') :
    kernelCrossDiff k x y i j =
      ⟪φ (x i.succ) - φ (x i.castSucc), φ (y j.succ) - φ (y j.castSucc)⟫_ℝ := by
  have hk' : k = fun u v ↦ ⟪φ u, φ v⟫_ℝ := funext fun u ↦ funext fun v ↦ hk u v
  subst hk'
  exact kernelCrossDiff_inner φ x y i j

end CrossDiff

/-! ### 2. Level-`m` and order-`1` discrete signature kernels -/

section LevelKernel

private lemma weakSimplex_zero (L : ℕ) :
    ExtendedTensorAlgebra.weakSimplex 0 L = {Fin.elim0} := by
  ext i
  simp only [ExtendedTensorAlgebra.mem_weakSimplex_iff, Finset.mem_singleton]
  constructor
  · intro _
    ext r
    exact r.elim0
  · rintro rfl a b _
    exact a.elim0

private lemma orderPCoeff_zero_level (p L : ℕ) (i : Fin 0 → Fin L) :
    ExtendedTensorAlgebra.orderPCoeff ℝ p i = 1 := by
  rw [ExtendedTensorAlgebra.orderPCoeff_def]
  have hcnt : ∀ l : Fin L, ExtendedTensorAlgebra.multiIndexCount i l = 0 := by
    intro l
    rw [ExtendedTensorAlgebra.multiIndexCount_def]
    simp
  have hmax : ExtendedTensorAlgebra.multiIndexMaxMult i = 0 := by
    rw [ExtendedTensorAlgebra.multiIndexMaxMult_def]
    simp [hcnt]
  have hfact : ExtendedTensorAlgebra.multiIndexFactorial i = 1 := by
    rw [ExtendedTensorAlgebra.multiIndexFactorial_def]
    simp [hcnt]
  simp [hmax, hfact]

/-- Order-`p`, level-`m` discrete signature kernel of two discrete paths `x : Fin (L + 1) → X`
and `y : Fin (L' + 1) → X` induced by a base kernel `k : X → X → ℝ`. -/
@[expose] noncomputable def discreteSigKernelLevel {X : Type*} (k : X → X → ℝ) (p m : ℕ) {L L' : ℕ}
    (x : Fin (L + 1) → X) (y : Fin (L' + 1) → X) : ℝ :=
  ∑ i ∈ ExtendedTensorAlgebra.weakSimplex m L,
    ∑ j ∈ ExtendedTensorAlgebra.weakSimplex m L',
      ExtendedTensorAlgebra.orderPCoeff ℝ p i * ExtendedTensorAlgebra.orderPCoeff ℝ p j *
        ∏ r : Fin m, kernelCrossDiff k x y (i r) (j r)

/-- Definitional unfolding of `discreteSigKernelLevel`. -/
theorem discreteSigKernelLevel_def {X : Type*} (k : X → X → ℝ) (p m : ℕ) {L L' : ℕ}
    (x : Fin (L + 1) → X) (y : Fin (L' + 1) → X) :
    discreteSigKernelLevel k p m x y =
      ∑ i ∈ ExtendedTensorAlgebra.weakSimplex m L,
        ∑ j ∈ ExtendedTensorAlgebra.weakSimplex m L',
          ExtendedTensorAlgebra.orderPCoeff ℝ p i * ExtendedTensorAlgebra.orderPCoeff ℝ p j *
            ∏ r : Fin m, kernelCrossDiff k x y (i r) (j r) := rfl

/-- At level `m = 0`, `discreteSigKernelLevel k p 0 x y = 1`. -/
theorem discreteSigKernelLevel_zero {X : Type*} (k : X → X → ℝ) (p : ℕ) {L L' : ℕ}
    (x : Fin (L + 1) → X) (y : Fin (L' + 1) → X) :
    discreteSigKernelLevel k p 0 x y = 1 := by
  simp [discreteSigKernelLevel_def, weakSimplex_zero, orderPCoeff_zero_level]

/-- Symmetry of `discreteSigKernelLevel` when `k` is symmetric. -/
theorem discreteSigKernelLevel_symm {X : Type*} {k : X → X → ℝ} (hk : ∀ a b, k a b = k b a)
    (p m : ℕ) {L L' : ℕ} (x : Fin (L + 1) → X) (y : Fin (L' + 1) → X) :
    discreteSigKernelLevel k p m x y = discreteSigKernelLevel k p m y x := by
  simp only [discreteSigKernelLevel_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hprod :
      ∏ r : Fin m, kernelCrossDiff k x y (i r) (j r) =
        ∏ r : Fin m, kernelCrossDiff k y x (j r) (i r) :=
    Finset.prod_congr rfl fun r _ ↦ kernelCrossDiff_symm hk x y (i r) (j r)
  rw [hprod, mul_comm (ExtendedTensorAlgebra.orderPCoeff ℝ p i)
    (ExtendedTensorAlgebra.orderPCoeff ℝ p j)]

/-- Order-`1` (strict-simplex), level-`m` discrete signature kernel of `x` and `y`. -/
@[expose] noncomputable def discreteSigKernelOrderOneLevel {X : Type*} (k : X → X → ℝ) (m : ℕ)
    {L L' : ℕ} (x : Fin (L + 1) → X) (y : Fin (L' + 1) → X) : ℝ :=
  ∑ i ∈ ExtendedTensorAlgebra.strictSimplex m L,
    ∑ j ∈ ExtendedTensorAlgebra.strictSimplex m L',
      ∏ r : Fin m, kernelCrossDiff k x y (i r) (j r)

/-- Definitional unfolding of `discreteSigKernelOrderOneLevel`. -/
theorem discreteSigKernelOrderOneLevel_def {X : Type*} (k : X → X → ℝ) (m : ℕ) {L L' : ℕ}
    (x : Fin (L + 1) → X) (y : Fin (L' + 1) → X) :
    discreteSigKernelOrderOneLevel k m x y =
      ∑ i ∈ ExtendedTensorAlgebra.strictSimplex m L,
        ∑ j ∈ ExtendedTensorAlgebra.strictSimplex m L',
          ∏ r : Fin m, kernelCrossDiff k x y (i r) (j r) := rfl

/-- At order `p = 1`, `discreteSigKernelLevel k 1 m` coincides with the strict-simplex kernel
`discreteSigKernelOrderOneLevel k m`. -/
theorem discreteSigKernelLevel_one_eq_orderOne {X : Type*} (k : X → X → ℝ) (m : ℕ) {L L' : ℕ}
    (x : Fin (L + 1) → X) (y : Fin (L' + 1) → X) :
    discreteSigKernelLevel k 1 m x y = discreteSigKernelOrderOneLevel k m x y := by
  rw [discreteSigKernelLevel_def, discreteSigKernelOrderOneLevel_def]
  have houter :
      (∑ i ∈ ExtendedTensorAlgebra.weakSimplex m L,
        ∑ j ∈ ExtendedTensorAlgebra.weakSimplex m L',
          ExtendedTensorAlgebra.orderPCoeff ℝ 1 i * ExtendedTensorAlgebra.orderPCoeff ℝ 1 j *
            ∏ r : Fin m, kernelCrossDiff k x y (i r) (j r)) =
      ∑ i ∈ ExtendedTensorAlgebra.strictSimplex m L,
        ∑ j ∈ ExtendedTensorAlgebra.weakSimplex m L',
          ExtendedTensorAlgebra.orderPCoeff ℝ 1 i * ExtendedTensorAlgebra.orderPCoeff ℝ 1 j *
            ∏ r : Fin m, kernelCrossDiff k x y (i r) (j r) := by
    symm
    refine Finset.sum_subset (ExtendedTensorAlgebra.strictSimplex_subset_weakSimplex m L)
      fun i hi hni ↦ ?_
    rw [ExtendedTensorAlgebra.mem_weakSimplex_iff] at hi
    rw [ExtendedTensorAlgebra.mem_strictSimplex_iff] at hni
    simp [ExtendedTensorAlgebra.orderPCoeff_one_eq_zero_of_not_strictMono hi hni]
  rw [houter]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [ExtendedTensorAlgebra.mem_strictSimplex_iff] at hi
  rw [ExtendedTensorAlgebra.orderPCoeff_one_of_strictMono hi]
  have hinner :
      (∑ j ∈ ExtendedTensorAlgebra.weakSimplex m L',
        1 * ExtendedTensorAlgebra.orderPCoeff ℝ 1 j *
          ∏ r : Fin m, kernelCrossDiff k x y (i r) (j r)) =
      ∑ j ∈ ExtendedTensorAlgebra.strictSimplex m L',
        ∏ r : Fin m, kernelCrossDiff k x y (i r) (j r) := by
    refine (Finset.sum_subset (ExtendedTensorAlgebra.strictSimplex_subset_weakSimplex m L')
      ?_).symm.trans ?_
    · intro j hj hnj
      rw [ExtendedTensorAlgebra.mem_weakSimplex_iff] at hj
      rw [ExtendedTensorAlgebra.mem_strictSimplex_iff] at hnj
      simp [ExtendedTensorAlgebra.orderPCoeff_one_eq_zero_of_not_strictMono hj hnj]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ExtendedTensorAlgebra.mem_strictSimplex_iff] at hj
      rw [ExtendedTensorAlgebra.orderPCoeff_one_of_strictMono hj]
      ring
  exact hinner

end LevelKernel

/-! ### 3. Truncated discrete signature kernels -/

section TruncKernel

/-- Order-`p`, truncation-level-`M` discrete signature kernel
`∑ m ∈ Finset.range (M + 1), discreteSigKernelLevel k p m x y`. -/
@[expose] noncomputable def discreteSigKernelTrunc {X : Type*} (k : X → X → ℝ) (p M : ℕ) {L L' : ℕ}
    (x : Fin (L + 1) → X) (y : Fin (L' + 1) → X) : ℝ :=
  ∑ m ∈ Finset.range (M + 1), discreteSigKernelLevel k p m x y

/-- Definitional unfolding of `discreteSigKernelTrunc`. -/
theorem discreteSigKernelTrunc_def {X : Type*} (k : X → X → ℝ) (p M : ℕ) {L L' : ℕ}
    (x : Fin (L + 1) → X) (y : Fin (L' + 1) → X) :
    discreteSigKernelTrunc k p M x y =
      ∑ m ∈ Finset.range (M + 1), discreteSigKernelLevel k p m x y := rfl

/-- At truncation level `M = 0`, `discreteSigKernelTrunc k p 0 x y = 1`. -/
theorem discreteSigKernelTrunc_zero {X : Type*} (k : X → X → ℝ) (p : ℕ) {L L' : ℕ}
    (x : Fin (L + 1) → X) (y : Fin (L' + 1) → X) :
    discreteSigKernelTrunc k p 0 x y = 1 := by
  simp only [discreteSigKernelTrunc_def, zero_add, Finset.range_one, Finset.sum_singleton]
  exact discreteSigKernelLevel_zero k p x y

/-- Recurrence relation for `discreteSigKernelTrunc` at `M + 1`. -/
theorem discreteSigKernelTrunc_succ {X : Type*} (k : X → X → ℝ) (p M : ℕ) {L L' : ℕ}
    (x : Fin (L + 1) → X) (y : Fin (L' + 1) → X) :
    discreteSigKernelTrunc k p (M + 1) x y =
      discreteSigKernelTrunc k p M x y + discreteSigKernelLevel k p (M + 1) x y := by
  simp [discreteSigKernelTrunc_def, Finset.sum_range_succ]

/-- Symmetry of `discreteSigKernelTrunc` when `k` is symmetric. -/
theorem discreteSigKernelTrunc_symm {X : Type*} {k : X → X → ℝ} (hk : ∀ a b, k a b = k b a)
    (p M : ℕ) {L L' : ℕ} (x : Fin (L + 1) → X) (y : Fin (L' + 1) → X) :
    discreteSigKernelTrunc k p M x y = discreteSigKernelTrunc k p M y x := by
  simp only [discreteSigKernelTrunc_def]
  exact Finset.sum_congr rfl fun m _ ↦ discreteSigKernelLevel_symm hk p m x y

end TruncKernel

/-! ### 4. Euclidean feature inner-product factorization and positive semidefiniteness -/

section EuclideanFactorization

private lemma euclideanBasisFun_coord_apply {ι : Type*} [Fintype ι]
    (α : ι) (v : EuclideanSpace ℝ ι) :
    (EuclideanSpace.basisFun ι ℝ).toBasis.coord α v = v α := by
  simp [Module.Basis.coord_apply, EuclideanSpace.basisFun_repr]

private noncomputable def levelTensorFeature {X ι : Type*} [Fintype ι]
    (φ : X → EuclideanSpace ℝ ι) (p m : ℕ) (s : Σ L : ℕ, Fin (L + 1) → X) :
    EuclideanSpace ℝ (Fin m → ι) :=
  WithLp.toLp 2 (fun w : Fin m → ι ↦
    TensorPower.multilinearMapToDual ℝ (EuclideanSpace ℝ ι) m
      (fun r : Fin m ↦ (EuclideanSpace.basisFun ι ℝ).toBasis.coord (w r))
      ((ExtendedTensorAlgebra.orderPSignatureProd ℝ p
        (fun i : Fin s.1 ↦ φ (s.2 i.succ) - φ (s.2 i.castSucc))).coeff m))

/-- For a Euclidean feature map `φ : X → EuclideanSpace ℝ ι`, the level-`m` discrete signature
kernel of `k u v = ⟪φ u, φ v⟫_ℝ` factors as the finite coordinate sum over `w : Fin m → ι` of the
product of degree-`m` coordinates of the order-`p` signature products of increments of `x` and `y`.
-/
theorem discreteSigKernelLevel_inner_euclidean {X ι : Type*} [Fintype ι]
    (φ : X → EuclideanSpace ℝ ι) (p m : ℕ) {L L' : ℕ}
    (x : Fin (L + 1) → X) (y : Fin (L' + 1) → X) :
    discreteSigKernelLevel (fun u v ↦ ⟪φ u, φ v⟫_ℝ) p m x y =
      ∑ w : Fin m → ι,
        TensorPower.multilinearMapToDual ℝ (EuclideanSpace ℝ ι) m
            (fun r : Fin m ↦ (EuclideanSpace.basisFun ι ℝ).toBasis.coord (w r))
            ((ExtendedTensorAlgebra.orderPSignatureProd ℝ p
              (fun i : Fin L ↦ φ (x i.succ) - φ (x i.castSucc))).coeff m) *
          TensorPower.multilinearMapToDual ℝ (EuclideanSpace ℝ ι) m
            (fun r : Fin m ↦ (EuclideanSpace.basisFun ι ℝ).toBasis.coord (w r))
            ((ExtendedTensorAlgebra.orderPSignatureProd ℝ p
              (fun j : Fin L' ↦ φ (y j.succ) - φ (y j.castSucc))).coeff m) := by
  let dx : Fin L → EuclideanSpace ℝ ι := fun i ↦ φ (x i.succ) - φ (x i.castSucc)
  let dy : Fin L' → EuclideanSpace ℝ ι := fun j ↦ φ (y j.succ) - φ (y j.castSucc)
  have hcoord :
      ∀ w : Fin m → ι,
        TensorPower.multilinearMapToDual ℝ (EuclideanSpace ℝ ι) m
            (fun r : Fin m ↦ (EuclideanSpace.basisFun ι ℝ).toBasis.coord (w r))
            ((ExtendedTensorAlgebra.orderPSignatureProd ℝ p dx).coeff m) *
          TensorPower.multilinearMapToDual ℝ (EuclideanSpace ℝ ι) m
            (fun r : Fin m ↦ (EuclideanSpace.basisFun ι ℝ).toBasis.coord (w r))
            ((ExtendedTensorAlgebra.orderPSignatureProd ℝ p dy).coeff m) =
        ∑ i ∈ ExtendedTensorAlgebra.weakSimplex m L,
          ∑ j ∈ ExtendedTensorAlgebra.weakSimplex m L',
            ExtendedTensorAlgebra.orderPCoeff ℝ p i * ExtendedTensorAlgebra.orderPCoeff ℝ p j *
              ∏ r : Fin m, (dx (i r) (w r) * dy (j r) (w r)) := by
    intro w
    rw [ExtendedTensorAlgebra.multilinearMapToDual_coeff_orderPSignatureProd,
      ExtendedTensorAlgebra.multilinearMapToDual_coeff_orderPSignatureProd]
    simp_rw [euclideanBasisFun_coord_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.prod_mul_distrib]
    ring
  have hrhs :
      (∑ w : Fin m → ι,
        TensorPower.multilinearMapToDual ℝ (EuclideanSpace ℝ ι) m
            (fun r : Fin m ↦ (EuclideanSpace.basisFun ι ℝ).toBasis.coord (w r))
            ((ExtendedTensorAlgebra.orderPSignatureProd ℝ p
              (fun i : Fin L ↦ φ (x i.succ) - φ (x i.castSucc))).coeff m) *
          TensorPower.multilinearMapToDual ℝ (EuclideanSpace ℝ ι) m
            (fun r : Fin m ↦ (EuclideanSpace.basisFun ι ℝ).toBasis.coord (w r))
            ((ExtendedTensorAlgebra.orderPSignatureProd ℝ p
              (fun j : Fin L' ↦ φ (y j.succ) - φ (y j.castSucc))).coeff m)) =
      ∑ w : Fin m → ι,
        ∑ i ∈ ExtendedTensorAlgebra.weakSimplex m L,
          ∑ j ∈ ExtendedTensorAlgebra.weakSimplex m L',
            ExtendedTensorAlgebra.orderPCoeff ℝ p i * ExtendedTensorAlgebra.orderPCoeff ℝ p j *
              ∏ r : Fin m, (dx (i r) (w r) * dy (j r) (w r)) :=
    Finset.sum_congr rfl fun w _ ↦ hcoord w
  rw [hrhs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  have hfac :
      ∀ r : Fin m,
        kernelCrossDiff (fun u v ↦ ⟪φ u, φ v⟫_ℝ) x y (i r) (j r) =
          ∑ α : ι, dx (i r) α * dy (j r) α := by
    intro r
    rw [kernelCrossDiff_inner, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [dx, dy, RCLike.inner_apply, conj_trivial]
    ring
  simp_rw [hfac]
  exact Fintype.prod_sum fun r α ↦ dx (i r) α * dy (j r) α

/-- Variant of `discreteSigKernelLevel_inner_euclidean` for any kernel `k` pointwise equal to
`⟪φ ·, φ ·⟫_ℝ`. -/
theorem discreteSigKernelLevel_inner_euclidean_of_eq {X ι : Type*} [Fintype ι]
    {k : X → X → ℝ} {φ : X → EuclideanSpace ℝ ι} (hk : ∀ u v, k u v = ⟪φ u, φ v⟫_ℝ)
    (p m : ℕ) {L L' : ℕ} (x : Fin (L + 1) → X) (y : Fin (L' + 1) → X) :
    discreteSigKernelLevel k p m x y =
      ∑ w : Fin m → ι,
        TensorPower.multilinearMapToDual ℝ (EuclideanSpace ℝ ι) m
            (fun r : Fin m ↦ (EuclideanSpace.basisFun ι ℝ).toBasis.coord (w r))
            ((ExtendedTensorAlgebra.orderPSignatureProd ℝ p
              (fun i : Fin L ↦ φ (x i.succ) - φ (x i.castSucc))).coeff m) *
          TensorPower.multilinearMapToDual ℝ (EuclideanSpace ℝ ι) m
            (fun r : Fin m ↦ (EuclideanSpace.basisFun ι ℝ).toBasis.coord (w r))
            ((ExtendedTensorAlgebra.orderPSignatureProd ℝ p
              (fun j : Fin L' ↦ φ (y j.succ) - φ (y j.castSucc))).coeff m) := by
  have hk' : k = fun u v ↦ ⟪φ u, φ v⟫_ℝ := funext fun u ↦ funext fun v ↦ hk u v
  subst hk'
  exact discreteSigKernelLevel_inner_euclidean φ p m x y

private theorem inner_levelTensorFeature_eq {X ι : Type*} [Fintype ι]
    (φ : X → EuclideanSpace ℝ ι) (p m : ℕ) (s t : Σ L : ℕ, Fin (L + 1) → X) :
    ⟪levelTensorFeature φ p m s, levelTensorFeature φ p m t⟫_ℝ =
      discreteSigKernelLevel (fun u v ↦ ⟪φ u, φ v⟫_ℝ) p m s.2 t.2 := by
  rw [discreteSigKernelLevel_inner_euclidean, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [levelTensorFeature, RCLike.inner_apply, conj_trivial]
  ring

/-- The level-`m` discrete signature kernel of `k u v = ⟪φ u, φ v⟫_ℝ` is a positive-semidefinite
covariance kernel on variable-length discrete paths `Σ L : ℕ, Fin (L + 1) → X`. -/
theorem isCovarianceKernel_discreteSigKernelLevel_sigma {X ι : Type*} [Fintype ι]
    (φ : X → EuclideanSpace ℝ ι) (p m : ℕ) :
    ProbabilityTheory.IsCovarianceKernel
      (fun s t : Σ L : ℕ, Fin (L + 1) → X ↦
        discreteSigKernelLevel (fun u v ↦ ⟪φ u, φ v⟫_ℝ) p m s.2 t.2) := by
  have heq :
      (fun s t : Σ L : ℕ, Fin (L + 1) → X ↦
        discreteSigKernelLevel (fun u v ↦ ⟪φ u, φ v⟫_ℝ) p m s.2 t.2) =
      fun s t ↦ ⟪levelTensorFeature φ p m s, levelTensorFeature φ p m t⟫_ℝ := by
    ext s t
    exact (inner_levelTensorFeature_eq φ p m s t).symm
  rw [heq]
  exact ProbabilityTheory.isCovarianceKernel_inner (levelTensorFeature φ p m)

/-- The level-`m` discrete signature kernel of `k u v = ⟪φ u, φ v⟫_ℝ` is a positive-semidefinite
covariance kernel on fixed-length discrete paths `Fin (L + 1) → X`. -/
theorem isCovarianceKernel_discreteSigKernelLevel {X ι : Type*} [Fintype ι]
    (φ : X → EuclideanSpace ℝ ι) (p m L : ℕ) :
    ProbabilityTheory.IsCovarianceKernel
      (fun x y : Fin (L + 1) → X ↦
        discreteSigKernelLevel (fun u v ↦ ⟪φ u, φ v⟫_ℝ) p m x y) :=
  (isCovarianceKernel_discreteSigKernelLevel_sigma φ p m).comp
    (fun x : Fin (L + 1) → X ↦ ⟨L, x⟩)

/-- The truncated discrete signature kernel of `k u v = ⟪φ u, φ v⟫_ℝ` is a positive-semidefinite
covariance kernel on variable-length discrete paths `Σ L : ℕ, Fin (L + 1) → X`. -/
theorem isCovarianceKernel_discreteSigKernelTrunc_sigma {X ι : Type*} [Fintype ι]
    (φ : X → EuclideanSpace ℝ ι) (p M : ℕ) :
    ProbabilityTheory.IsCovarianceKernel
      (fun s t : Σ L : ℕ, Fin (L + 1) → X ↦
        discreteSigKernelTrunc (fun u v ↦ ⟪φ u, φ v⟫_ℝ) p M s.2 t.2) := by
  induction M with
  | zero =>
    have heq :
        (fun s t : Σ L : ℕ, Fin (L + 1) → X ↦
          discreteSigKernelTrunc (fun u v ↦ ⟪φ u, φ v⟫_ℝ) p 0 s.2 t.2) =
        fun s t ↦ discreteSigKernelLevel (fun u v ↦ ⟪φ u, φ v⟫_ℝ) p 0 s.2 t.2 := by
      ext s t
      rw [discreteSigKernelTrunc_zero, discreteSigKernelLevel_zero]
    rw [heq]
    exact isCovarianceKernel_discreteSigKernelLevel_sigma φ p 0
  | succ M ih =>
    have heq :
        (fun s t : Σ L : ℕ, Fin (L + 1) → X ↦
          discreteSigKernelTrunc (fun u v ↦ ⟪φ u, φ v⟫_ℝ) p (M + 1) s.2 t.2) =
        fun s t ↦
          discreteSigKernelTrunc (fun u v ↦ ⟪φ u, φ v⟫_ℝ) p M s.2 t.2 +
            discreteSigKernelLevel (fun u v ↦ ⟪φ u, φ v⟫_ℝ) p (M + 1) s.2 t.2 := by
      ext s t
      exact discreteSigKernelTrunc_succ _ p M s.2 t.2
    rw [heq]
    exact ih.add (isCovarianceKernel_discreteSigKernelLevel_sigma φ p (M + 1))

/-- The truncated discrete signature kernel of `k u v = ⟪φ u, φ v⟫_ℝ` is a positive-semidefinite
covariance kernel on fixed-length discrete paths `Fin (L + 1) → X`. -/
theorem isCovarianceKernel_discreteSigKernelTrunc {X ι : Type*} [Fintype ι]
    (φ : X → EuclideanSpace ℝ ι) (p M L : ℕ) :
    ProbabilityTheory.IsCovarianceKernel
      (fun x y : Fin (L + 1) → X ↦
        discreteSigKernelTrunc (fun u v ↦ ⟪φ u, φ v⟫_ℝ) p M x y) :=
  (isCovarianceKernel_discreteSigKernelTrunc_sigma φ p M).comp
    (fun x : Fin (L + 1) → X ↦ ⟨L, x⟩)

/-- Variant of `isCovarianceKernel_discreteSigKernelLevel_sigma` for any kernel `k` pointwise
equal to `⟪φ ·, φ ·⟫_ℝ`. -/
theorem isCovarianceKernel_discreteSigKernelLevel_sigma_of_eq {X ι : Type*} [Fintype ι]
    {k : X → X → ℝ} {φ : X → EuclideanSpace ℝ ι} (hk : ∀ u v, k u v = ⟪φ u, φ v⟫_ℝ)
    (p m : ℕ) :
    ProbabilityTheory.IsCovarianceKernel
      (fun s t : Σ L : ℕ, Fin (L + 1) → X ↦ discreteSigKernelLevel k p m s.2 t.2) := by
  have hk' : k = fun u v ↦ ⟪φ u, φ v⟫_ℝ := funext fun u ↦ funext fun v ↦ hk u v
  subst hk'
  exact isCovarianceKernel_discreteSigKernelLevel_sigma φ p m

/-- Variant of `isCovarianceKernel_discreteSigKernelLevel` for any kernel `k` pointwise equal to
`⟪φ ·, φ ·⟫_ℝ`. -/
theorem isCovarianceKernel_discreteSigKernelLevel_of_eq {X ι : Type*} [Fintype ι]
    {k : X → X → ℝ} {φ : X → EuclideanSpace ℝ ι} (hk : ∀ u v, k u v = ⟪φ u, φ v⟫_ℝ)
    (p m L : ℕ) :
    ProbabilityTheory.IsCovarianceKernel
      (fun x y : Fin (L + 1) → X ↦ discreteSigKernelLevel k p m x y) :=
  (isCovarianceKernel_discreteSigKernelLevel_sigma_of_eq hk p m).comp
    (fun x : Fin (L + 1) → X ↦ ⟨L, x⟩)

/-- Variant of `isCovarianceKernel_discreteSigKernelTrunc_sigma` for any kernel `k` pointwise
equal to `⟪φ ·, φ ·⟫_ℝ`. -/
theorem isCovarianceKernel_discreteSigKernelTrunc_sigma_of_eq {X ι : Type*} [Fintype ι]
    {k : X → X → ℝ} {φ : X → EuclideanSpace ℝ ι} (hk : ∀ u v, k u v = ⟪φ u, φ v⟫_ℝ)
    (p M : ℕ) :
    ProbabilityTheory.IsCovarianceKernel
      (fun s t : Σ L : ℕ, Fin (L + 1) → X ↦ discreteSigKernelTrunc k p M s.2 t.2) := by
  have hk' : k = fun u v ↦ ⟪φ u, φ v⟫_ℝ := funext fun u ↦ funext fun v ↦ hk u v
  subst hk'
  exact isCovarianceKernel_discreteSigKernelTrunc_sigma φ p M

/-- Variant of `isCovarianceKernel_discreteSigKernelTrunc` for any kernel `k` pointwise equal to
`⟪φ ·, φ ·⟫_ℝ`. -/
theorem isCovarianceKernel_discreteSigKernelTrunc_of_eq {X ι : Type*} [Fintype ι]
    {k : X → X → ℝ} {φ : X → EuclideanSpace ℝ ι} (hk : ∀ u v, k u v = ⟪φ u, φ v⟫_ℝ)
    (p M L : ℕ) :
    ProbabilityTheory.IsCovarianceKernel
      (fun x y : Fin (L + 1) → X ↦ discreteSigKernelTrunc k p M x y) :=
  (isCovarianceKernel_discreteSigKernelTrunc_sigma_of_eq hk p M).comp
    (fun x : Fin (L + 1) → X ↦ ⟨L, x⟩)

private lemma strictSimplex_two_two :
    ExtendedTensorAlgebra.strictSimplex 2 2 = {id} := by
  ext i
  simp only [ExtendedTensorAlgebra.mem_strictSimplex_iff, Finset.mem_singleton]
  constructor
  · intro hi
    have h01 : i 0 < i 1 := hi (by decide : (0 : Fin 2) < 1)
    generalize ha : i 0 = a at h01
    generalize hb : i 1 = b at h01
    have ha0 : a = 0 := by fin_cases a <;> fin_cases b <;> simp_all
    have hb1 : b = 1 := by fin_cases a <;> fin_cases b <;> simp_all
    funext r
    fin_cases r
    · exact ha.trans ha0
    · exact hb.trans hb1
  · rintro rfl a b hab
    exact hab

/-- Nontrivial positive witness for the level-`2` discrete signature kernel on
`EuclideanSpace ℝ (Fin 2)`: two distinct length-`2` orthogonal-step paths `x ≠ y` satisfy
`discreteSigKernelLevel (fun u v ↦ ⟪u, v⟫_ℝ) 1 2 x x = 1 > 0`,
`discreteSigKernelLevel (fun u v ↦ ⟪u, v⟫_ℝ) 1 2 x y = 0`, and positive semidefiniteness. -/
theorem exists_nontrivial_discreteSigKernel_witness :
    ∃ x y : Fin 3 → EuclideanSpace ℝ (Fin 2),
      x ≠ y ∧
      discreteSigKernelLevel (fun u v ↦ ⟪u, v⟫_ℝ) 1 2 x x = 1 ∧
      discreteSigKernelLevel (fun u v ↦ ⟪u, v⟫_ℝ) 1 2 x y = 0 ∧
      ProbabilityTheory.IsCovarianceKernel
        (fun a b : Fin 3 → EuclideanSpace ℝ (Fin 2) ↦
          discreteSigKernelLevel (fun u v ↦ ⟪u, v⟫_ℝ) 1 2 a b) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let x : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![0, e₀, e₀ + e₁]
  let y : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![0, e₁, e₀ + e₁]
  refine ⟨x, y, ?_, ?_, ?_, isCovarianceKernel_discreteSigKernelLevel id 1 2 2⟩
  · intro hxy
    have h1 : x 1 = y 1 := congrFun hxy 1
    have h0 : (x 1) 0 = (y 1) 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h1
    simp [x, y, e₀, e₁] at h0
  · rw [discreteSigKernelLevel_one_eq_orderOne]
    simp only [discreteSigKernelOrderOneLevel_def, strictSimplex_two_two, Finset.sum_singleton,
      id_eq, Fin.prod_univ_two]
    rw [kernelCrossDiff_inner (fun u : EuclideanSpace ℝ (Fin 2) ↦ u),
      kernelCrossDiff_inner (fun u : EuclideanSpace ℝ (Fin 2) ↦ u)]
    have hdx0 : x (0 : Fin 2).succ - x (0 : Fin 2).castSucc = e₀ := by simp [x]
    have hdx1 : x (1 : Fin 2).succ - x (1 : Fin 2).castSucc = e₁ := by simp [x]
    rw [hdx0, hdx1]
    simp [e₀, e₁]
  · rw [discreteSigKernelLevel_one_eq_orderOne]
    simp only [discreteSigKernelOrderOneLevel_def, strictSimplex_two_two, Finset.sum_singleton,
      id_eq, Fin.prod_univ_two]
    rw [kernelCrossDiff_inner (fun u : EuclideanSpace ℝ (Fin 2) ↦ u),
      kernelCrossDiff_inner (fun u : EuclideanSpace ℝ (Fin 2) ↦ u)]
    have hdx0 : x (0 : Fin 2).succ - x (0 : Fin 2).castSucc = e₀ := by simp [x]
    have hdy0 : y (0 : Fin 2).succ - y (0 : Fin 2).castSucc = e₁ := by simp [y]
    rw [hdx0, hdy0]
    simp [e₀, e₁, EuclideanSpace.inner_single_left]

end EuclideanFactorization

end RoughPath
