module

public import PaperLib.Optimization.Conic.SymmFrobenius
public import PaperLib.Optimization.NonlinearProgramming.CubicPolynomial.Univariate
public import PaperLib.Optimization.HighOrder.Taylor
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Multivariate Cubic Polynomials, Symmetric 3-Tensors, and Differential Calculus

Symmetric third-order tensor representation, operator norm, differential calculus, midpoint Hessian
identity, line restrictions, and third-order Taylor polynomial bridge on finite-dimensional
Euclidean spaces `EuclideanSpace ℝ (Fin n)`.

## Main declarations

* `PaperLib.Optimization.SymmetricThreeTensor`,
  `PaperLib.Optimization.SymmetricThreeTensor.slices`,
  `PaperLib.Optimization.SymmetricThreeTensor.ofSlices`,
  `PaperLib.Optimization.SymmetricThreeTensor.contract`,
  `PaperLib.Optimization.SymmetricThreeTensor.contract_mulVec_comm`,
  `PaperLib.Optimization.SymmetricThreeTensor.toTrilinear`,
  `PaperLib.Optimization.SymmetricThreeTensor.tensorNorm`: totally symmetric $n \times n \times n$
  real tensors, tensor-vector contraction with the Ahmadi--Zhang tensor-switch identity, associated
  continuous trilinear form, and symmetric 3-tensor operator norm.
* `PaperLib.Optimization.CubicPolynomial`, `PaperLib.Optimization.CubicPolynomial.eval`,
  `PaperLib.Optimization.CubicPolynomial.grad`, `PaperLib.Optimization.CubicPolynomial.hessian`,
  `PaperLib.Optimization.CubicPolynomial.IsSecondOrderPoint`: multivariate cubic polynomials
  $(c, b, Q, H)$, gradient and Hessian maps, and second-order stationarity.
* `PaperLib.Optimization.CubicPolynomial.eval_add`,
  `PaperLib.Optimization.CubicPolynomial.hasFDerivAt_eval`,
  `PaperLib.Optimization.CubicPolynomial.hasGradientAt_eval`,
  `PaperLib.Optimization.CubicPolynomial.gradient_eval`,
  `PaperLib.Optimization.CubicPolynomial.hasFDerivAt_grad`,
  `PaperLib.Optimization.CubicPolynomial.fderiv_grad`,
  `PaperLib.Optimization.CubicPolynomial.contDiff_eval`,
  `PaperLib.Optimization.CubicPolynomial.grad_sub_grad_eq_half_add_hessian`,
  `PaperLib.Optimization.CubicPolynomial.eval_add_smul`: full calculus, midpoint Hessian identity,
  and univariate line restriction.
* `PaperLib.Optimization.CubicPolynomial.thirdDerivTensor`,
  `PaperLib.Optimization.CubicPolynomial.hessianSymm`,
  `PaperLib.Optimization.CubicPolynomial.taylor`,
  `PaperLib.Optimization.CubicPolynomial.taylor_eval_sub_eq_highOrderTaylorPoly`: exact third-order
  Taylor polynomial bridge to `Optimization.highOrderTaylorPoly`.

## References

* Jorge Nocedal and Stephen J. Wright, *Numerical Optimization*, Springer, New York, 2006.
  DOI: `10.1007/978-0-387-40065-5`.
* Roger A. Horn and Charles R. Johnson, *Matrix Analysis*, Cambridge University Press, 2012.
  DOI: `10.1017/cbo9781139020411`.
* Yurii E. Nesterov and Boris T. Polyak, *Cubic regularization of Newton method and its global
  performance*, Mathematical Programming (2006). DOI: `10.1007/s10107-006-0706-8`.
* Jean B. Lasserre, *Global Optimization with Polynomials and the Problem of Moments*, SIAM
  Journal on Optimization (2001). DOI: `10.1137/s1052623400366802`.
-/

public section

open Filter Set Topology Optimization
open scoped ContDiff Gradient InnerProductSpace Matrix RealInnerProductSpace

namespace PaperLib.Optimization

/-! ### Symmetric Third-Order Tensors -/

section SymmetricThreeTensor

/-- Submodule of totally symmetric $n \times n \times n$ real tensors represented as families
`(H₁, …, Hₙ)` of $n \times n$ matrices satisfying `(H_i)_{jk} = (H_j)_{ik} = (H_k)_{ij}`. -/
@[expose]
def symmetricThreeTensorSubmodule (n : ℕ) :
    Submodule ℝ (Fin n → Matrix (Fin n) (Fin n) ℝ) where
  carrier := {H | ∀ i j k, H i j k = H j i k ∧ H i j k = H k i j}
  add_mem' {A B} hA hB i j k := by
    simp only [Pi.add_apply, Matrix.add_apply]
    exact ⟨congrArg₂ (· + ·) (hA i j k).1 (hB i j k).1,
      congrArg₂ (· + ·) (hA i j k).2 (hB i j k).2⟩
  zero_mem' i j k := by simp
  smul_mem' r {A} hA i j k := by
    simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    exact ⟨congrArg (r * ·) (hA i j k).1, congrArg (r * ·) (hA i j k).2⟩

/-- A totally symmetric $n \times n \times n$ real third-order tensor `(H₁, …, Hₙ)`. -/
structure SymmetricThreeTensor (n : ℕ) where
  /-- Underlying element of `symmetricThreeTensorSubmodule n`. -/
  toSubmodule : symmetricThreeTensorSubmodule n

namespace SymmetricThreeTensor

variable {n : ℕ}

/-- Injectivity of `toSubmodule`. -/
theorem toSubmodule_injective : Function.Injective (toSubmodule (n := n)) :=
  fun ⟨_⟩ ⟨_⟩ h ↦ congrArg mk h

instance instZero : Zero (SymmetricThreeTensor n) := ⟨⟨0⟩⟩

instance instAdd : Add (SymmetricThreeTensor n) := ⟨fun A B ↦ ⟨A.toSubmodule + B.toSubmodule⟩⟩

instance instNeg : Neg (SymmetricThreeTensor n) := ⟨fun A ↦ ⟨-A.toSubmodule⟩⟩

instance instSub : Sub (SymmetricThreeTensor n) := ⟨fun A B ↦ ⟨A.toSubmodule - B.toSubmodule⟩⟩

instance instSMulNat : SMul ℕ (SymmetricThreeTensor n) := ⟨fun k A ↦ ⟨k • A.toSubmodule⟩⟩

instance instSMulInt : SMul ℤ (SymmetricThreeTensor n) := ⟨fun k A ↦ ⟨k • A.toSubmodule⟩⟩

instance instSMulReal : SMul ℝ (SymmetricThreeTensor n) := ⟨fun r A ↦ ⟨r • A.toSubmodule⟩⟩

instance instAddCommGroup : AddCommGroup (SymmetricThreeTensor n) :=
  Function.Injective.addCommGroup toSubmodule toSubmodule_injective
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleReal : Module ℝ (SymmetricThreeTensor n) :=
  Function.Injective.module ℝ ⟨⟨toSubmodule, rfl⟩, fun _ _ ↦ rfl⟩ toSubmodule_injective
    fun _ _ ↦ rfl

/-- Canonical `ℝ`-linear embedding extracting the matrix family `(H₁, …, Hₙ)`. -/
@[expose]
def slices : SymmetricThreeTensor n →ₗ[ℝ] (Fin n → Matrix (Fin n) (Fin n) ℝ) where
  toFun H := (H.toSubmodule : Fin n → Matrix (Fin n) (Fin n) ℝ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma slices_def (H : SymmetricThreeTensor n) :
    H.slices = (H.toSubmodule : Fin n → Matrix (Fin n) (Fin n) ℝ) := rfl

theorem slices_injective : Function.Injective (slices (n := n)) :=
  fun _ _ h ↦ toSubmodule_injective (Subtype.ext h)

@[ext]
theorem ext {A B : SymmetricThreeTensor n} (h : ∀ i j k, A.slices i j k = B.slices i j k) :
    A = B :=
  slices_injective (funext fun i ↦ Matrix.ext (h i))

@[simp, grind =]
lemma slices_inj {A B : SymmetricThreeTensor n} : A.slices = B.slices ↔ A = B :=
  slices_injective.eq_iff

@[simp, grind =]
lemma slices_eq_zero_iff {H : SymmetricThreeTensor n} : H.slices = 0 ↔ H = 0 :=
  map_eq_zero_iff slices slices_injective

/-- Constructs a `SymmetricThreeTensor n` from a totally symmetric matrix family. -/
@[expose]
def ofSlices (H : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (hH : ∀ i j k, H i j k = H j i k ∧ H i j k = H k i j) : SymmetricThreeTensor n :=
  ⟨⟨H, hH⟩⟩

lemma ofSlices_def (H : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (hH : ∀ i j k, H i j k = H j i k ∧ H i j k = H k i j) :
    ofSlices H hH = ⟨⟨H, hH⟩⟩ := rfl

@[simp, grind =]
lemma slices_ofSlices (H : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (hH : ∀ i j k, H i j k = H j i k ∧ H i j k = H k i j) :
    (ofSlices H hH).slices = H := rfl

@[simp, grind =]
lemma ofSlices_slices (H : SymmetricThreeTensor n) :
    ofSlices H.slices H.toSubmodule.prop = H :=
  slices_injective rfl

theorem slices_symm_fst_snd (H : SymmetricThreeTensor n) (i j k : Fin n) :
    H.slices i j k = H.slices j i k :=
  (H.toSubmodule.prop i j k).1

theorem slices_symm_fst_thd (H : SymmetricThreeTensor n) (i j k : Fin n) :
    H.slices i j k = H.slices k i j :=
  (H.toSubmodule.prop i j k).2

theorem slices_symm_snd_thd (H : SymmetricThreeTensor n) (i j k : Fin n) :
    H.slices i j k = H.slices i k j :=
  (H.slices_symm_fst_thd i j k).trans (H.slices_symm_fst_snd k i j)

theorem isSymm_slices (H : SymmetricThreeTensor n) (i : Fin n) : (H.slices i).IsSymm := by
  ext j k
  rw [Matrix.transpose_apply]
  exact (H.slices_symm_snd_thd i j k).symm

/-- First-mode contraction $\sum_{i=1}^n x_i H_i$ of a symmetric 3-tensor with a vector `x`. -/
@[expose]
def contract (H : SymmetricThreeTensor n) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ i : Fin n, x.ofLp i • H.slices i

lemma contract_def (H : SymmetricThreeTensor n) (x : EuclideanSpace ℝ (Fin n)) :
    H.contract x = ∑ i : Fin n, x.ofLp i • H.slices i := rfl

@[simp, grind =]
lemma contract_zero_left (x : EuclideanSpace ℝ (Fin n)) :
    (0 : SymmetricThreeTensor n).contract x = 0 := by simp [contract_def]

@[simp, grind =]
lemma contract_zero_right (H : SymmetricThreeTensor n) :
    H.contract 0 = 0 := by simp [contract_def]

lemma contract_add_left (A B : SymmetricThreeTensor n) (x : EuclideanSpace ℝ (Fin n)) :
    (A + B).contract x = A.contract x + B.contract x := by
  simp [contract_def, smul_add, Finset.sum_add_distrib]

lemma contract_sub_left (A B : SymmetricThreeTensor n) (x : EuclideanSpace ℝ (Fin n)) :
    (A - B).contract x = A.contract x - B.contract x := by
  simp [contract_def, smul_sub, Finset.sum_sub_distrib]

lemma contract_smul_left (c : ℝ) (H : SymmetricThreeTensor n) (x : EuclideanSpace ℝ (Fin n)) :
    (c • H).contract x = c • H.contract x := by
  simp [contract_def, Finset.smul_sum, smul_comm c]

lemma contract_add_right (H : SymmetricThreeTensor n) (x y : EuclideanSpace ℝ (Fin n)) :
    H.contract (x + y) = H.contract x + H.contract y := by
  simp [contract_def, add_smul, Finset.sum_add_distrib]

lemma contract_sub_right (H : SymmetricThreeTensor n) (x y : EuclideanSpace ℝ (Fin n)) :
    H.contract (x - y) = H.contract x - H.contract y := by
  simp [contract_def, sub_smul, Finset.sum_sub_distrib]

lemma contract_smul_right (H : SymmetricThreeTensor n) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    H.contract (c • x) = c • H.contract x := by
  simp [contract_def, Finset.smul_sum, mul_smul]

theorem isSymm_contract (H : SymmetricThreeTensor n) (x : EuclideanSpace ℝ (Fin n)) :
    (H.contract x).IsSymm := by
  ext j k
  simp [contract_def, Matrix.sum_apply, H.slices_symm_snd_thd _ k j]

/-- **Tensor-switch identity**: $\sum_i x_i H_i y = \sum_i y_i H_i x$. -/
theorem contract_mulVec_comm (H : SymmetricThreeTensor n) (x y : EuclideanSpace ℝ (Fin n)) :
    H.contract x *ᵥ y.ofLp = H.contract y *ᵥ x.ofLp := by
  ext j
  simp only [contract_def, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [H.slices_symm_fst_thd k j i, H.slices_symm_snd_thd i k j]
  ring

/-- Componentwise tensor-switch identity: $(\sum_i x_i H_i y)_j = x^\top H_j y$. -/
theorem contract_mulVec_apply (H : SymmetricThreeTensor n) (x y : EuclideanSpace ℝ (Fin n))
    (j : Fin n) :
    (H.contract x *ᵥ y.ofLp) j = x.ofLp ⬝ᵥ (H.slices j *ᵥ y.ofLp) := by
  simp only [contract_def, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [H.slices_symm_fst_snd i j k]
  ring

theorem toEuclideanLin_contract_comm (H : SymmetricThreeTensor n)
    (x y : EuclideanSpace ℝ (Fin n)) :
    (H.contract x).toEuclideanLin y = (H.contract y).toEuclideanLin x := by
  ext j
  exact congrFun (H.contract_mulVec_comm x y) j

theorem inner_toEuclideanLin_contract_comm₁₂ (H : SymmetricThreeTensor n)
    (u v w : EuclideanSpace ℝ (Fin n)) :
    ⟪u, (H.contract v).toEuclideanLin w⟫_ℝ = ⟪v, (H.contract u).toEuclideanLin w⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply]
  change ∑ j : Fin n, (H.contract v *ᵥ w.ofLp) j * u.ofLp j =
      ∑ j : Fin n, (H.contract u *ᵥ w.ofLp) j * v.ofLp j
  simp_rw [H.contract_mulVec_apply, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [H.slices_symm_fst_snd j i k]
  ring

theorem inner_toEuclideanLin_contract_comm₂₃ (H : SymmetricThreeTensor n)
    (u v w : EuclideanSpace ℝ (Fin n)) :
    ⟪u, (H.contract v).toEuclideanLin w⟫_ℝ = ⟪u, (H.contract w).toEuclideanLin v⟫_ℝ := by
  rw [H.toEuclideanLin_contract_comm v w]

theorem inner_toEuclideanLin_contract_comm₁₃ (H : SymmetricThreeTensor n)
    (u v w : EuclideanSpace ℝ (Fin n)) :
    ⟪u, (H.contract v).toEuclideanLin w⟫_ℝ = ⟪w, (H.contract v).toEuclideanLin u⟫_ℝ := by
  rw [H.inner_toEuclideanLin_contract_comm₁₂, H.inner_toEuclideanLin_contract_comm₂₃,
    H.inner_toEuclideanLin_contract_comm₁₂]

private lemma fin3_ne_01 : (0 : Fin 3) ≠ 1 := fun h ↦ by cases h

private lemma fin3_ne_02 : (0 : Fin 3) ≠ 2 := fun h ↦ by cases h

private lemma fin3_ne_12 : (1 : Fin 3) ≠ 2 := fun h ↦ by cases h

private lemma fin3_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact absurd hk (Nat.not_lt_of_ge (Nat.le_add_left 3 k))

/-- The continuous symmetric trilinear form on `EuclideanSpace ℝ (Fin n)` associated to `H`. -/
@[expose]
noncomputable def toTrilinear (H : SymmetricThreeTensor n) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin n)) ℝ :=
  let M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin n)) ℝ :=
    { toFun := fun m ↦ ⟪m 0, (H.contract (m 1)).toEuclideanLin (m 2)⟫_ℝ
      map_update_add' := fun m i x y ↦ by
        rcases fin3_eq i with rfl | rfl | rfl
        · rw [Function.update_self, Function.update_of_ne fin3_ne_01.symm,
            Function.update_of_ne fin3_ne_02.symm, Function.update_self,
            Function.update_of_ne fin3_ne_01.symm, Function.update_of_ne fin3_ne_02.symm,
            Function.update_self, Function.update_of_ne fin3_ne_01.symm,
            Function.update_of_ne fin3_ne_02.symm, inner_add_left]
        · rw [Function.update_of_ne fin3_ne_01, Function.update_self,
            Function.update_of_ne fin3_ne_12.symm, Function.update_of_ne fin3_ne_01,
            Function.update_self, Function.update_of_ne fin3_ne_12.symm,
            Function.update_of_ne fin3_ne_01, Function.update_self,
            Function.update_of_ne fin3_ne_12.symm, H.contract_add_right, map_add,
            LinearMap.add_apply, inner_add_right]
        · rw [Function.update_of_ne fin3_ne_02, Function.update_of_ne fin3_ne_12,
            Function.update_self, Function.update_of_ne fin3_ne_02,
            Function.update_of_ne fin3_ne_12, Function.update_self,
            Function.update_of_ne fin3_ne_02, Function.update_of_ne fin3_ne_12,
            Function.update_self, map_add, inner_add_right]
      map_update_smul' := fun m i c x ↦ by
        rcases fin3_eq i with rfl | rfl | rfl
        · rw [Function.update_self, Function.update_of_ne fin3_ne_01.symm,
            Function.update_of_ne fin3_ne_02.symm, Function.update_self,
            Function.update_of_ne fin3_ne_01.symm, Function.update_of_ne fin3_ne_02.symm,
            real_inner_smul_left]; rfl
        · rw [Function.update_of_ne fin3_ne_01, Function.update_self,
            Function.update_of_ne fin3_ne_12.symm, Function.update_of_ne fin3_ne_01,
            Function.update_self, Function.update_of_ne fin3_ne_12.symm, H.contract_smul_right,
            map_smul, LinearMap.smul_apply, real_inner_smul_right]; rfl
        · rw [Function.update_of_ne fin3_ne_02, Function.update_of_ne fin3_ne_12,
            Function.update_self, Function.update_of_ne fin3_ne_02,
            Function.update_of_ne fin3_ne_12, Function.update_self, map_smul,
            real_inner_smul_right]; rfl }
  M.mkContinuous (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, |H.slices j i k|) fun m ↦ by
    rw [Real.norm_eq_abs]
    have hsum : M m = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        H.slices j i k * ((m 0).ofLp i * (m 1).ofLp j * (m 2).ofLp k) := by
      simp only [M, MultilinearMap.coe_mk, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, Matrix.toLpLin_apply, contract_def, Matrix.sum_mulVec, Finset.sum_apply,
        Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum]
    calc |∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            H.slices j i k * ((m 0).ofLp i * (m 1).ofLp j * (m 2).ofLp k)|
        ≤ ∑ i : Fin n, |∑ j : Fin n, ∑ k : Fin n,
            H.slices j i k * ((m 0).ofLp i * (m 1).ofLp j * (m 2).ofLp k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |∑ k : Fin n,
            H.slices j i k * ((m 0).ofLp i * (m 1).ofLp j * (m 2).ofLp k)| :=
          Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            |H.slices j i k * ((m 0).ofLp i * (m 1).ofLp j * (m 2).ofLp k)| :=
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, |H.slices j i k| * (∏ r : Fin 3, ‖m r‖) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul, abs_mul, abs_mul, Fin.prod_univ_three]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact mul_le_mul (mul_le_mul (PiLp.norm_apply_le (m 0) i) (PiLp.norm_apply_le (m 1) j)
            (abs_nonneg _) (norm_nonneg _)) (PiLp.norm_apply_le (m 2) k) (abs_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, |H.slices j i k|) * ∏ r : Fin 3, ‖m r‖ := by
          simp only [← Finset.sum_mul]

@[simp, grind =]
theorem toTrilinear_apply (H : SymmetricThreeTensor n)
    (m : Fin 3 → EuclideanSpace ℝ (Fin n)) :
    H.toTrilinear m = ⟪m 0, (H.contract (m 1)).toEuclideanLin (m 2)⟫_ℝ := rfl

@[simp, grind =]
theorem toTrilinear_zero : (0 : SymmetricThreeTensor n).toTrilinear = 0 := by ext m; simp

theorem toTrilinear_add (A B : SymmetricThreeTensor n) :
    (A + B).toTrilinear = A.toTrilinear + B.toTrilinear := by
  ext m; simp [contract_add_left, map_add, inner_add_right]

theorem toTrilinear_smul (c : ℝ) (H : SymmetricThreeTensor n) :
    (c • H).toTrilinear = c • H.toTrilinear := by
  ext m; simp [contract_smul_left, map_smul, real_inner_smul_right]

theorem toTrilinear_sub (A B : SymmetricThreeTensor n) :
    (A - B).toTrilinear = A.toTrilinear - B.toTrilinear := by
  ext m; simp [contract_sub_left, map_sub, inner_sub_right]

theorem toTrilinear_perm (H : SymmetricThreeTensor n) (σ : Equiv.Perm (Fin 3))
    (m : Fin 3 → EuclideanSpace ℝ (Fin n)) :
    H.toTrilinear (m ∘ σ) = H.toTrilinear m := by
  have h12 : ∀ a b c, H.toTrilinear ![a, b, c] = H.toTrilinear ![b, a, c] := fun a b c ↦ by
    simpa using H.inner_toEuclideanLin_contract_comm₁₂ a b c
  have h23 : ∀ a b c, H.toTrilinear ![a, b, c] = H.toTrilinear ![a, c, b] := fun a b c ↦ by
    simpa using H.inner_toEuclideanLin_contract_comm₂₃ a b c
  have h13 : ∀ a b c, H.toTrilinear ![a, b, c] = H.toTrilinear ![c, b, a] := fun a b c ↦ by
    simpa using H.inner_toEuclideanLin_contract_comm₁₃ a b c
  have hrewrite : ∀ f : Fin 3 → EuclideanSpace ℝ (Fin n), f = ![f 0, f 1, f 2] := fun f ↦ by
    ext r; fin_cases r <;> rfl
  have hfin : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := fun i ↦ by fin_cases i <;> simp
  rw [hrewrite (m ∘ σ), hrewrite m]
  simp only [Function.comp_apply]
  have hne01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have hne02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have hne12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  rcases hfin (σ 0) with h0 | h0 | h0 <;> rcases hfin (σ 1) with h1 | h1 | h1 <;>
    rcases hfin (σ 2) with h2 | h2 | h2
  all_goals try exact False.elim (hne01 (h0.trans h1.symm))
  all_goals try exact False.elim (hne02 (h0.trans h2.symm))
  all_goals try exact False.elim (hne12 (h1.trans h2.symm))
  all_goals rw [h0, h1, h2]
  · rfl
  · exact h23 (m 0) (m 2) (m 1)
  · exact h12 (m 1) (m 0) (m 2)
  · exact (h23 (m 1) (m 2) (m 0)).trans (h12 (m 1) (m 0) (m 2))
  · exact (h23 (m 2) (m 0) (m 1)).trans (h13 (m 2) (m 1) (m 0))
  · exact h13 (m 2) (m 1) (m 0)

/-- The symmetric 3-tensor norm $\lVert H \rVert = \sup_{\|x\|,\|y\|,\|z\|\le 1}
|\sum_i y_i x^\top H_i z|$, realized as the trilinear operator norm `‖H.toTrilinear‖`. -/
@[expose]
noncomputable def tensorNorm (H : SymmetricThreeTensor n) : ℝ := ‖H.toTrilinear‖

lemma tensorNorm_def (H : SymmetricThreeTensor n) : H.tensorNorm = ‖H.toTrilinear‖ := rfl

theorem tensorNorm_nonneg (H : SymmetricThreeTensor n) : 0 ≤ H.tensorNorm := norm_nonneg _

@[simp, grind =] theorem tensorNorm_zero : (0 : SymmetricThreeTensor n).tensorNorm = 0 := by
  simp [tensorNorm_def]

theorem tensorNorm_add_le (A B : SymmetricThreeTensor n) :
    (A + B).tensorNorm ≤ A.tensorNorm + B.tensorNorm := by
  rw [tensorNorm_def, toTrilinear_add]; exact norm_add_le _ _

theorem tensorNorm_smul (c : ℝ) (H : SymmetricThreeTensor n) :
    (c • H).tensorNorm = |c| * H.tensorNorm := by
  rw [tensorNorm_def, toTrilinear_smul, norm_smul, Real.norm_eq_abs, tensorNorm_def]

theorem abs_toTrilinear_le_tensorNorm (H : SymmetricThreeTensor n)
    (m : Fin 3 → EuclideanSpace ℝ (Fin n)) :
    |H.toTrilinear m| ≤ H.tensorNorm * ∏ r : Fin 3, ‖m r‖ := by
  simpa [tensorNorm_def, Real.norm_eq_abs] using H.toTrilinear.le_opNorm m

theorem abs_inner_contract_le (H : SymmetricThreeTensor n)
    (u v w : EuclideanSpace ℝ (Fin n)) :
    |⟪u, (H.contract v).toEuclideanLin w⟫_ℝ| ≤ H.tensorNorm * ‖u‖ * ‖v‖ * ‖w‖ := by
  simpa [Fin.prod_univ_three, mul_assoc] using H.abs_toTrilinear_le_tensorNorm ![u, v, w]

theorem norm_toEuclideanLin_contract_apply_le (H : SymmetricThreeTensor n)
    (v w : EuclideanSpace ℝ (Fin n)) :
    ‖(H.contract v).toEuclideanLin w‖ ≤ H.tensorNorm * ‖v‖ * ‖w‖ := by
  set z := (H.contract v).toEuclideanLin w
  by_cases hz : z = 0
  · rw [hz, norm_zero]; positivity [H.tensorNorm_nonneg]
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hin : ‖z‖ * ‖z‖ ≤ (H.tensorNorm * ‖v‖ * ‖w‖) * ‖z‖ := by
      calc ‖z‖ * ‖z‖ = |⟪z, z⟫_ℝ| := by
            rw [real_inner_self_eq_norm_sq, sq, abs_of_nonneg (mul_nonneg hpos.le hpos.le)]
        _ ≤ H.tensorNorm * ‖z‖ * ‖v‖ * ‖w‖ := H.abs_inner_contract_le z v w
        _ = (H.tensorNorm * ‖v‖ * ‖w‖) * ‖z‖ := by ring
    exact le_of_mul_le_mul_right hin hpos

theorem norm_toEuclideanCLM_contract_le (H : SymmetricThreeTensor n)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (H.contract v)‖ ≤ H.tensorNorm * ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg H.tensorNorm_nonneg (norm_nonneg v))
    fun w ↦ ?_
  rw [Matrix.toEuclideanCLM_apply]
  exact H.norm_toEuclideanLin_contract_apply_le v w

/-- Supremum characterization of `SymmetricThreeTensor.tensorNorm` over unit balls in `ℝⁿ`. -/
theorem tensorNorm_eq_sSup (H : SymmetricThreeTensor n) :
    H.tensorNorm = sSup {r : ℝ | ∃ x y z : EuclideanSpace ℝ (Fin n),
      ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ ‖z‖ ≤ 1 ∧ r = |⟪y, (H.contract x).toEuclideanLin z⟫_ℝ|} := by
  let S : Set ℝ := {r : ℝ | ∃ x y z : EuclideanSpace ℝ (Fin n),
    ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ ‖z‖ ≤ 1 ∧ r = |⟪y, (H.contract x).toEuclideanLin z⟫_ℝ|}
  have hS_ne : S.Nonempty := ⟨0, 0, 0, 0, by simp, by simp, by simp, by simp⟩
  have hbound : ∀ r ∈ S, r ≤ H.tensorNorm := by
    rintro r ⟨x, y, z, hx, hy, hz, rfl⟩
    calc |⟪y, (H.contract x).toEuclideanLin z⟫_ℝ|
        ≤ H.tensorNorm * ‖y‖ * ‖x‖ * ‖z‖ := H.abs_inner_contract_le y x z
      _ ≤ H.tensorNorm * 1 * 1 * 1 := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hy H.tensorNorm_nonneg)
            hx (norm_nonneg x) (mul_nonneg H.tensorNorm_nonneg zero_le_one))
            hz (norm_nonneg z) (mul_nonneg (mul_nonneg H.tensorNorm_nonneg zero_le_one) zero_le_one)
      _ = H.tensorNorm := by ring
  have hS_bdd : BddAbove S := ⟨H.tensorNorm, hbound⟩
  have hS_nonneg : 0 ≤ sSup S :=
    le_csSup_of_le hS_bdd (⟨0, 0, 0, by simp, by simp, by simp, by simp⟩ : (0 : ℝ) ∈ S) le_rfl
  refine le_antisymm ?_ (csSup_le hS_ne hbound)
  rw [tensorNorm_def]
  refine ContinuousMultilinearMap.opNorm_le_bound hS_nonneg fun m ↦ ?_
  by_cases hm0 : ∏ r : Fin 3, ‖m r‖ = 0
  · rw [Fin.prod_univ_three, mul_eq_zero, mul_eq_zero] at hm0
    have hzero : H.toTrilinear m = 0 := by
      rcases hm0 with (h | h) | h
      · have h0 : m 0 = 0 := norm_eq_zero.mp h; simp [h0]
      · have h1 : m 1 = 0 := norm_eq_zero.mp h; simp [h1]
      · have h2 : m 2 = 0 := norm_eq_zero.mp h; simp [h2]
    rw [hzero, norm_zero]
    exact mul_nonneg hS_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  · have hpos : ∀ r : Fin 3, m r ≠ 0 := fun r hr ↦ hm0 <| by
      rw [Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])]
    let u : Fin 3 → EuclideanSpace ℝ (Fin n) := fun r ↦ ‖m r‖⁻¹ • m r
    have hu : ∀ r, ‖u r‖ ≤ 1 := fun r ↦ by
      simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hpos r))]
    have hmem : |⟪u 0, (H.contract (u 1)).toEuclideanLin (u 2)⟫_ℝ| ∈ S :=
      ⟨u 1, u 0, u 2, hu 1, hu 0, hu 2, rfl⟩
    have hscale : H.toTrilinear m = (∏ r : Fin 3, ‖m r‖) * H.toTrilinear u := by
      have hm_eq : m = fun r ↦ ‖m r‖ • u r := funext fun r ↦ by
        simp [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hpos r))]
      conv_lhs => rw [hm_eq, H.toTrilinear.map_smul_univ]
      rfl
    rw [hscale, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Finset.prod_nonneg fun r _ ↦ norm_nonneg (m r))]
    exact (mul_le_mul_of_nonneg_left (le_csSup hS_bdd hmem)
      (Finset.prod_nonneg fun r _ ↦ norm_nonneg (m r))).trans_eq (mul_comm _ _)

end SymmetricThreeTensor

end SymmetricThreeTensor

/-! ### Multivariate Cubic Polynomials and Calculus -/

/-- An $n$-variate cubic polynomial $p = (c, b, Q, H)$ on `EuclideanSpace ℝ (Fin n)` with
constant $c \in \mathbb{R}$, linear vector $b \in \mathbb{R}^n$, symmetric Hessian constant
$Q \in \mathbb{S}^n$, and symmetric third-order tensor $H$. -/
@[ext]
structure CubicPolynomial (n : ℕ) where
  /-- Constant term `c`. -/
  const : ℝ
  /-- Linear coefficient vector `b`. -/
  lin : EuclideanSpace ℝ (Fin n)
  /-- Symmetric matrix `Q` for the quadratic part. -/
  quad : Matrix.SymmFrobenius (Fin n)
  /-- Totally symmetric third-order tensor `H`. -/
  cubic : SymmetricThreeTensor n

namespace CubicPolynomial

section Algebraic

variable {n : ℕ}

instance instZero : Zero (CubicPolynomial n) := ⟨⟨0, 0, 0, 0⟩⟩

instance instAdd : Add (CubicPolynomial n) :=
  ⟨fun p q ↦ ⟨p.const + q.const, p.lin + q.lin, p.quad + q.quad, p.cubic + q.cubic⟩⟩

instance instNeg : Neg (CubicPolynomial n) :=
  ⟨fun p ↦ ⟨-p.const, -p.lin, -p.quad, -p.cubic⟩⟩

instance instSub : Sub (CubicPolynomial n) :=
  ⟨fun p q ↦ ⟨p.const - q.const, p.lin - q.lin, p.quad - q.quad, p.cubic - q.cubic⟩⟩

instance instSMulReal : SMul ℝ (CubicPolynomial n) :=
  ⟨fun r p ↦ ⟨r * p.const, r • p.lin, r • p.quad, r • p.cubic⟩⟩

@[simp, grind =] lemma zero_const : (0 : CubicPolynomial n).const = 0 := rfl

@[simp, grind =] lemma zero_lin : (0 : CubicPolynomial n).lin = 0 := rfl

@[simp, grind =] lemma zero_quad : (0 : CubicPolynomial n).quad = 0 := rfl

@[simp, grind =] lemma zero_cubic : (0 : CubicPolynomial n).cubic = 0 := rfl

@[simp, grind =] lemma add_const (p q : CubicPolynomial n) :
    (p + q).const = p.const + q.const := rfl

@[simp, grind =] lemma add_lin (p q : CubicPolynomial n) : (p + q).lin = p.lin + q.lin := rfl

@[simp, grind =] lemma add_quad (p q : CubicPolynomial n) : (p + q).quad = p.quad + q.quad := rfl

@[simp, grind =] lemma add_cubic (p q : CubicPolynomial n) :
    (p + q).cubic = p.cubic + q.cubic := rfl

@[simp, grind =] lemma smul_const (r : ℝ) (p : CubicPolynomial n) :
    (r • p).const = r * p.const := rfl

@[simp, grind =] lemma smul_lin (r : ℝ) (p : CubicPolynomial n) :
    (r • p).lin = r • p.lin := rfl

@[simp, grind =] lemma smul_quad (r : ℝ) (p : CubicPolynomial n) :
    (r • p).quad = r • p.quad := rfl

@[simp, grind =] lemma smul_cubic (r : ℝ) (p : CubicPolynomial n) :
    (r • p).cubic = r • p.cubic := rfl

/-- Evaluation $p(x) = \frac{1}{6} \sum_i x_i (x^\top H_i x) + \frac{1}{2} x^\top Q x +
b^\top x + c$ of a multivariate cubic polynomial at `x : EuclideanSpace ℝ (Fin n)`. -/
@[expose]
noncomputable def eval (p : CubicPolynomial n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 6 : ℝ) * ⟪x, (p.cubic.contract x).toEuclideanLin x⟫_ℝ +
    (1 / 2 : ℝ) * ⟪x, p.quad.toMatrix.toEuclideanLin x⟫_ℝ + ⟪p.lin, x⟫_ℝ + p.const

lemma eval_def (p : CubicPolynomial n) (x : EuclideanSpace ℝ (Fin n)) :
    p.eval x = (1 / 6 : ℝ) * ⟪x, (p.cubic.contract x).toEuclideanLin x⟫_ℝ +
      (1 / 2 : ℝ) * ⟪x, p.quad.toMatrix.toEuclideanLin x⟫_ℝ + ⟪p.lin, x⟫_ℝ + p.const := rfl

@[simp, grind =] lemma eval_zero_left (x : EuclideanSpace ℝ (Fin n)) :
    (0 : CubicPolynomial n).eval x = 0 := by simp [eval_def]

@[simp, grind =] lemma eval_zero_right (p : CubicPolynomial n) :
    p.eval 0 = p.const := by simp [eval_def]

/-- Gradient $\nabla p(x) = \frac{1}{2} \sum_i x_i H_i x + Q x + b$ of `p` at `x`. -/
@[expose]
noncomputable def grad (p : CubicPolynomial n) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (1 / 2 : ℝ) • (p.cubic.contract x).toEuclideanLin x +
    p.quad.toMatrix.toEuclideanLin x + p.lin

lemma grad_def (p : CubicPolynomial n) (x : EuclideanSpace ℝ (Fin n)) :
    p.grad x = (1 / 2 : ℝ) • (p.cubic.contract x).toEuclideanLin x +
      p.quad.toMatrix.toEuclideanLin x + p.lin := rfl

@[simp, grind =] lemma grad_zero_right (p : CubicPolynomial n) : p.grad 0 = p.lin := by
  simp [grad_def]

/-- Hessian matrix $\nabla^2 p(x) = \sum_i x_i H_i + Q$ of `p` at `x`. -/
@[expose]
noncomputable def hessian (p : CubicPolynomial n) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  p.cubic.contract x + p.quad.toMatrix

lemma hessian_def (p : CubicPolynomial n) (x : EuclideanSpace ℝ (Fin n)) :
    p.hessian x = p.cubic.contract x + p.quad.toMatrix := rfl

@[simp, grind =] lemma hessian_zero_right (p : CubicPolynomial n) :
    p.hessian 0 = p.quad.toMatrix := by simp [hessian_def]

theorem isSymm_hessian (p : CubicPolynomial n) (x : EuclideanSpace ℝ (Fin n)) :
    (p.hessian x).IsSymm :=
  (p.cubic.isSymm_contract x).add p.quad.isSymm_toMatrix

theorem isHermitian_hessian (p : CubicPolynomial n) (x : EuclideanSpace ℝ (Fin n)) :
    (p.hessian x).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (p.isSymm_hessian x)

private lemma inner_toEuclideanLin_quad_comm (Q : Matrix.SymmFrobenius (Fin n))
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, Q.toMatrix.toEuclideanLin v⟫_ℝ = ⟪v, Q.toMatrix.toEuclideanLin u⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Q.toMatrix_apply_comm i j]
  ring

theorem inner_toEuclideanLin_hessian_comm (p : CubicPolynomial n)
    (x u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, (p.hessian x).toEuclideanLin v⟫_ℝ = ⟪v, (p.hessian x).toEuclideanLin u⟫_ℝ := by
  simp only [hessian_def, map_add, LinearMap.add_apply, inner_add_right]
  exact congrArg₂ (· + ·) (p.cubic.inner_toEuclideanLin_contract_comm₁₃ u x v)
    (inner_toEuclideanLin_quad_comm p.quad u v)

/-- Second-order stationarity for a multivariate cubic polynomial: $\nabla p(x) = 0$ and
$\nabla^2 p(x) \succeq 0$. -/
@[expose]
def IsSecondOrderPoint (p : CubicPolynomial n) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  p.grad x = 0 ∧ (p.hessian x).PosSemidef

lemma isSecondOrderPoint_def (p : CubicPolynomial n) (x : EuclideanSpace ℝ (Fin n)) :
    p.IsSecondOrderPoint x = (p.grad x = 0 ∧ (p.hessian x).PosSemidef) := rfl

@[simp, grind =] lemma isSecondOrderPoint_iff (p : CubicPolynomial n)
    (x : EuclideanSpace ℝ (Fin n)) :
    p.IsSecondOrderPoint x ↔ p.grad x = 0 ∧ (p.hessian x).PosSemidef := Iff.rfl

end Algebraic

/-! ### Calculus Identities, Line Restriction, and Taylor Model Bridge -/

section Calculus

variable {n : ℕ}

/-- Taylor expansion of `p.eval` around `x`: `p(x + v) = p(x) + ⟨∇p(x), v⟩ +
½ vᵀ ∇²p(x) v + ⅙ H(v, v, v)`. -/
theorem eval_add (p : CubicPolynomial n) (x v : EuclideanSpace ℝ (Fin n)) :
    p.eval (x + v) = p.eval x + ⟪p.grad x, v⟫_ℝ +
      (1 / 2 : ℝ) * ⟪v, (p.hessian x).toEuclideanLin v⟫_ℝ +
      (1 / 6 : ℝ) * p.cubic.toTrilinear (fun _ ↦ v) := by
  have hQ_symm : ⟪v, p.quad.toMatrix.toEuclideanLin x⟫_ℝ =
      ⟪p.quad.toMatrix.toEuclideanLin x, v⟫_ℝ := real_inner_comm _ _
  have hQx_symm : ⟪x, p.quad.toMatrix.toEuclideanLin v⟫_ℝ =
      ⟪p.quad.toMatrix.toEuclideanLin x, v⟫_ℝ :=
    (inner_toEuclideanLin_quad_comm p.quad x v).trans (real_inner_comm _ _)
  have hvcx : ⟪v, (p.cubic.contract x).toEuclideanLin x⟫_ℝ =
      ⟪(p.cubic.contract x).toEuclideanLin x, v⟫_ℝ := real_inner_comm _ _
  have hxxv : ⟪x, (p.cubic.contract x).toEuclideanLin v⟫_ℝ =
      ⟪(p.cubic.contract x).toEuclideanLin x, v⟫_ℝ :=
    (p.cubic.inner_toEuclideanLin_contract_comm₁₃ x x v).trans hvcx
  have hxcv : ⟪x, (p.cubic.contract v).toEuclideanLin x⟫_ℝ =
      ⟪(p.cubic.contract x).toEuclideanLin x, v⟫_ℝ :=
    (p.cubic.inner_toEuclideanLin_contract_comm₁₂ x v x).trans hvcx
  have hvcv : ⟪v, (p.cubic.contract v).toEuclideanLin x⟫_ℝ =
      ⟪v, (p.cubic.contract x).toEuclideanLin v⟫_ℝ :=
    p.cubic.inner_toEuclideanLin_contract_comm₂₃ v v x
  have hxcv2 : ⟪x, (p.cubic.contract v).toEuclideanLin v⟫_ℝ =
      ⟪v, (p.cubic.contract x).toEuclideanLin v⟫_ℝ :=
    p.cubic.inner_toEuclideanLin_contract_comm₁₂ x v v
  simp only [eval_def, grad_def, hessian_def, SymmetricThreeTensor.toTrilinear_apply,
    SymmetricThreeTensor.contract_add_right, map_add, LinearMap.add_apply,
    inner_add_left, inner_add_right, real_inner_smul_left]
  linarith [hQ_symm, hQx_symm, hxxv, hxcv, hvcx, hvcv, hxcv2]

/-- Expansion of `p.grad (x + v)`. -/
theorem grad_add (p : CubicPolynomial n) (x v : EuclideanSpace ℝ (Fin n)) :
    p.grad (x + v) = p.grad x + (p.hessian x).toEuclideanLin v +
      (1 / 2 : ℝ) • (p.cubic.contract v).toEuclideanLin v := by
  simp only [grad_def, hessian_def, SymmetricThreeTensor.contract_add_right,
    map_add, LinearMap.add_apply, smul_add, p.cubic.toEuclideanLin_contract_comm v x]
  module

/-- Shift identity for the Hessian: `∇²p(x + v) = ∇²p(x) + ∑_i v_i H_i`. -/
theorem hessian_add (p : CubicPolynomial n) (x v : EuclideanSpace ℝ (Fin n)) :
    p.hessian (x + v) = p.hessian x + p.cubic.contract v := by
  simp only [hessian_def, SymmetricThreeTensor.contract_add_right]; abel

/-- Midpoint Hessian identity: `∇p(u) - ∇p(v) = ½ (∇²p(u) + ∇²p(v))(u - v)`. -/
theorem grad_sub_grad_eq_half_add_hessian (p : CubicPolynomial n)
    (u v : EuclideanSpace ℝ (Fin n)) :
    p.grad u - p.grad v =
      (1 / 2 : ℝ) • ((p.hessian u + p.hessian v).toEuclideanLin (u - v)) := by
  have h := p.grad_add v (u - v)
  rw [add_sub_cancel] at h
  have hhess : p.hessian u = p.hessian v + p.cubic.contract (u - v) := by
    simpa [add_sub_cancel] using p.hessian_add v (u - v)
  rw [h, hhess]
  simp only [map_add, LinearMap.add_apply, smul_add]
  module

/-- Fréchet derivative of `p.eval` at `x` is `innerSL ℝ (p.grad x)`. -/
theorem hasFDerivAt_eval (p : CubicPolynomial n) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt p.eval (innerSL ℝ (p.grad x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hdiff : (fun h : EuclideanSpace ℝ (Fin n) ↦
      p.eval (x + h) - p.eval x - innerSL ℝ (p.grad x) h) =
      fun h ↦ (1 / 2 : ℝ) * ⟪h, (p.hessian x).toEuclideanLin h⟫_ℝ +
        (1 / 6 : ℝ) * p.cubic.toTrilinear (fun _ ↦ h) := by
    ext h; rw [p.eval_add x h, innerSL_apply_apply]; ring
  rw [hdiff]
  have hsq_o : (fun h : EuclideanSpace ℝ (Fin n) ↦ ‖h‖ ^ 2) =o[𝓝 0] (fun h ↦ h) :=
    Asymptotics.isLittleO_norm_right.mp
      ((Asymptotics.isLittleO_pow_id (by norm_num : 1 < 2)).comp_tendsto
        (by simpa using continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin n))))
  have hcub_o : (fun h : EuclideanSpace ℝ (Fin n) ↦ ‖h‖ ^ 3) =o[𝓝 0] (fun h ↦ h) :=
    Asymptotics.isLittleO_norm_right.mp
      ((Asymptotics.isLittleO_pow_id (by norm_num : 1 < 3)).comp_tendsto
        (by simpa using continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin n))))
  have h2 : (fun h : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * ⟪h, (p.hessian x).toEuclideanLin h⟫_ℝ) =o[𝓝 0] (fun h ↦ h) := by
    have hbig : (fun h : EuclideanSpace ℝ (Fin n) ↦
        (1 / 2 : ℝ) * ⟪h, (p.hessian x).toEuclideanLin h⟫_ℝ) =O[𝓝 0] fun h ↦ ‖h‖ ^ 2 := by
      refine Asymptotics.IsBigO.of_bound
        ((1 / 2 : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (p.hessian x)‖)
        (Filter.Eventually.of_forall fun h ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        Real.norm_of_nonneg (sq_nonneg ‖h‖)]
      have hlin := (Matrix.toEuclideanCLM (𝕜 := ℝ) (p.hessian x)).le_opNorm h
      rw [Matrix.toEuclideanCLM_apply] at hlin
      calc (1 / 2 : ℝ) * |⟪h, (p.hessian x).toEuclideanLin h⟫_ℝ|
          ≤ (1 / 2 : ℝ) * (‖h‖ * ‖(p.hessian x).toEuclideanLin h‖) := by
            gcongr; exact abs_real_inner_le_norm _ _
        _ ≤ (1 / 2 : ℝ) * (‖h‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (p.hessian x)‖ * ‖h‖)) := by
            gcongr
        _ = ((1 / 2 : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (p.hessian x)‖) * ‖h‖ ^ 2 := by ring
    exact hbig.trans_isLittleO hsq_o
  have h3 : (fun h : EuclideanSpace ℝ (Fin n) ↦
      (1 / 6 : ℝ) * p.cubic.toTrilinear (fun _ ↦ h)) =o[𝓝 0] (fun h ↦ h) := by
    have hbig : (fun h : EuclideanSpace ℝ (Fin n) ↦
        (1 / 6 : ℝ) * p.cubic.toTrilinear (fun _ ↦ h)) =O[𝓝 0] fun h ↦ ‖h‖ ^ 3 := by
      refine Asymptotics.IsBigO.of_bound ((1 / 6 : ℝ) * p.cubic.tensorNorm)
        (Filter.Eventually.of_forall fun h ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6),
        Real.norm_of_nonneg (pow_nonneg (norm_nonneg h) 3)]
      have ht := p.cubic.abs_toTrilinear_le_tensorNorm (fun _ ↦ h)
      rw [Fin.prod_univ_three] at ht
      have ht' : |p.cubic.toTrilinear (fun _ ↦ h)| ≤ p.cubic.tensorNorm * ‖h‖ ^ 3 := by
        linarith [show ‖h‖ * ‖h‖ * ‖h‖ = ‖h‖ ^ 3 by ring]
      calc (1 / 6 : ℝ) * |p.cubic.toTrilinear (fun _ ↦ h)|
          ≤ (1 / 6 : ℝ) * (p.cubic.tensorNorm * ‖h‖ ^ 3) := by gcongr
        _ = ((1 / 6 : ℝ) * p.cubic.tensorNorm) * ‖h‖ ^ 3 := by ring
    exact hbig.trans_isLittleO hcub_o
  exact h2.add h3

theorem hasGradientAt_eval (p : CubicPolynomial n) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt p.eval (p.grad x) x :=
  hasGradientAt_iff_hasFDerivAt.mpr (p.hasFDerivAt_eval x)

@[simp, grind =]
theorem gradient_eval (p : CubicPolynomial n) (x : EuclideanSpace ℝ (Fin n)) :
    gradient p.eval x = p.grad x :=
  (p.hasGradientAt_eval x).gradient

/-- Fréchet derivative of `p.grad` at `x` is `Matrix.toEuclideanCLM (𝕜 := ℝ) (p.hessian x)`. -/
theorem hasFDerivAt_grad (p : CubicPolynomial n) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt p.grad (Matrix.toEuclideanCLM (𝕜 := ℝ) (p.hessian x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hdiff : (fun h : EuclideanSpace ℝ (Fin n) ↦
      p.grad (x + h) - p.grad x - Matrix.toEuclideanCLM (𝕜 := ℝ) (p.hessian x) h) =
      fun h ↦ (1 / 2 : ℝ) • (p.cubic.contract h).toEuclideanLin h := by
    ext h i
    rw [p.grad_add x h, Matrix.toEuclideanCLM_apply]
    simp; ring
  rw [hdiff]
  have hbig : (fun h : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) • (p.cubic.contract h).toEuclideanLin h) =O[𝓝 0] fun h ↦ ‖h‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound ((1 / 2 : ℝ) * p.cubic.tensorNorm)
      (Filter.Eventually.of_forall fun h ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Real.norm_of_nonneg (sq_nonneg ‖h‖)]
    calc (1 / 2 : ℝ) * ‖(p.cubic.contract h).toEuclideanLin h‖
        ≤ (1 / 2 : ℝ) * (p.cubic.tensorNorm * ‖h‖ * ‖h‖) := by
          gcongr; exact p.cubic.norm_toEuclideanLin_contract_apply_le h h
      _ = ((1 / 2 : ℝ) * p.cubic.tensorNorm) * ‖h‖ ^ 2 := by ring
  exact hbig.trans_isLittleO <| Asymptotics.isLittleO_norm_right.mp
    ((Asymptotics.isLittleO_pow_id (by norm_num : 1 < 2)).comp_tendsto
      (by simpa using continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin n))))

@[simp, grind =]
theorem fderiv_grad (p : CubicPolynomial n) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ p.grad x = Matrix.toEuclideanCLM (𝕜 := ℝ) (p.hessian x) :=
  (p.hasFDerivAt_grad x).fderiv

/-- Every `CubicPolynomial.eval` is `C^∞` on `EuclideanSpace ℝ (Fin n)`. -/
@[fun_prop]
theorem contDiff_eval (p : CubicPolynomial n) : ContDiff ℝ ⊤ p.eval := by
  let diag : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin 3 → EuclideanSpace ℝ (Fin n)) :=
    ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  have heq : p.eval = fun x ↦
      (1 / 6 : ℝ) * p.cubic.toTrilinear (diag x) +
        (1 / 2 : ℝ) * ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) p.quad.toMatrix x⟫_ℝ +
        ⟪p.lin, x⟫_ℝ + p.const := by
    ext x
    simp [eval_def, Matrix.toEuclideanCLM_apply, diag]
  rw [heq]
  have h1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin n) ↦
      p.cubic.toTrilinear (diag x)) :=
    p.cubic.toTrilinear.contDiff.comp diag.contDiff
  have h2 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin n) ↦
      ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) p.quad.toMatrix x⟫_ℝ) :=
    contDiff_id.inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) p.quad.toMatrix).contDiff
  exact (((contDiff_const.mul h1).add (contDiff_const.mul h2)).add
    (contDiff_const.inner ℝ contDiff_id)).add contDiff_const

/-- Exact univariate line restriction $p(x + \alpha d) = q_{a, \beta, \gamma, p(x)}(\alpha)$. -/
theorem eval_add_smul (p : CubicPolynomial n) (x d : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    p.eval (x + α • d) =
      univariateCubic
        ((1 / 6 : ℝ) * p.cubic.toTrilinear (fun _ ↦ d))
        ((1 / 2 : ℝ) * ⟪d, (p.hessian x).toEuclideanLin d⟫_ℝ)
        ⟪p.grad x, d⟫_ℝ
        (p.eval x)
        α := by
  rw [p.eval_add x (α • d), univariateCubic_def, real_inner_smul_right,
    map_smul, real_inner_smul_left, real_inner_smul_right,
    p.cubic.toTrilinear.map_smul_univ]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-! ### Third-Order Taylor Polynomial Construction -/

/-- Symmetric third-order derivative tensor $\nabla^3 f(z)$ of `f : EuclideanSpace ℝ (Fin n) → ℝ`
at `z`, unconditionally symmetrized over `Equiv.Perm (Fin 3)` and agreeing with
`iteratedFDeriv ℝ 3 f z` whenever `ContDiffAt ℝ 3 f z`. -/
@[expose]
noncomputable def thirdDerivTensor (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : SymmetricThreeTensor n :=
  SymmetricThreeTensor.ofSlices
    (fun i ↦ Matrix.of fun j k ↦
      (1 / 6 : ℝ) * ∑ σ : Equiv.Perm (Fin 3),
        iteratedFDeriv ℝ 3 f z (fun r ↦ EuclideanSpace.single (![i, j, k] (σ r)) 1))
    (fun i j k ↦ by
      have hswap : ∀ (v w : Fin 3 → Fin n) (τ : Equiv.Perm (Fin 3)),
          (∀ r, v (τ r) = w r) →
          ∑ σ : Equiv.Perm (Fin 3),
            iteratedFDeriv ℝ 3 f z (fun r ↦ EuclideanSpace.single (v (σ r)) 1) =
          ∑ σ : Equiv.Perm (Fin 3),
            iteratedFDeriv ℝ 3 f z (fun r ↦ EuclideanSpace.single (w (σ r)) 1) := by
        intro v w τ hvw
        refine (Equiv.sum_comp (Equiv.mulLeft τ)
          (fun σ : Equiv.Perm (Fin 3) ↦
            iteratedFDeriv ℝ 3 f z (fun r ↦ EuclideanSpace.single (v (σ r)) 1))).symm.trans ?_
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        congr 1; ext r
        rw [show v (((Equiv.mulLeft τ) σ) r) = w (σ r) from hvw (σ r)]
      constructor
      · simp only [Matrix.of_apply]; congr 1
        refine hswap ![i, j, k] ![j, i, k] (Equiv.swap 0 1) fun r ↦ ?_
        fin_cases r <;> rfl
      · simp only [Matrix.of_apply]; congr 1
        refine hswap ![i, j, k] ![k, i, j]
          ((Equiv.swap 1 2).trans (Equiv.swap 0 2)) fun r ↦ ?_
        fin_cases r <;> rfl)

theorem thirdDerivTensor_toTrilinear_of_contDiffAt {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 3 f z) :
    (thirdDerivTensor f z).toTrilinear = iteratedFDeriv ℝ 3 f z := by
  ext m
  have hbasis : ∀ v : EuclideanSpace ℝ (Fin n),
      v = ∑ i : Fin n, v.ofLp i • EuclideanSpace.single i (1 : ℝ) := fun v ↦ by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hentry : ∀ i j k : Fin n,
      (thirdDerivTensor f z).slices i j k =
        iteratedFDeriv ℝ 3 f z (fun r ↦ EuclideanSpace.single (![i, j, k] r) 1) := fun i j k ↦ by
    simp only [thirdDerivTensor, SymmetricThreeTensor.slices_ofSlices, Matrix.of_apply]
    have hconst : ∀ σ : Equiv.Perm (Fin 3),
        iteratedFDeriv ℝ 3 f z (fun r ↦ EuclideanSpace.single (![i, j, k] (σ r)) 1) =
          iteratedFDeriv ℝ 3 f z (fun r ↦ EuclideanSpace.single (![i, j, k] r) 1) := fun σ ↦
      iteratedFDeriv_perm_eq hf σ (fun r ↦ EuclideanSpace.single (![i, j, k] r) 1)
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    rw [show ((3 : ℕ).factorial : ℝ) = 6 by norm_num [Nat.factorial]]
    ring
  have hswap01 : ∀ i j k : Fin n,
      iteratedFDeriv ℝ 3 f z (fun r ↦ EuclideanSpace.single (![j, i, k] r) 1) =
        iteratedFDeriv ℝ 3 f z (fun r ↦ EuclideanSpace.single (![i, j, k] r) 1) := fun i j k ↦ by
    have h1 := iteratedFDeriv_perm_eq hf (Equiv.swap (0 : Fin 3) 1)
      (fun r ↦ EuclideanSpace.single (![i, j, k] r) 1)
    convert h1 using 2
    ext r; fin_cases r <;> rfl
  have hlhs : (thirdDerivTensor f z).toTrilinear m =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        iteratedFDeriv ℝ 3 f z (fun r ↦ EuclideanSpace.single (![i, j, k] r) 1) *
          ((m 0).ofLp i * (m 1).ofLp j * (m 2).ofLp k) := by
    simp only [SymmetricThreeTensor.toTrilinear_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Matrix.toLpLin_apply, SymmetricThreeTensor.contract_def, Matrix.sum_mulVec,
      Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Finset.sum_mul, Finset.mul_sum, hentry, hswap01]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  have hrhs : iteratedFDeriv ℝ 3 f z m =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        iteratedFDeriv ℝ 3 f z (fun r ↦ EuclideanSpace.single (![i, j, k] r) 1) *
          ((m 0).ofLp i * (m 1).ofLp j * (m 2).ofLp k) := by
    have hm' : m = fun r : Fin 3 ↦
        ∑ s : Fin n, (m r).ofLp s • EuclideanSpace.single s (1 : ℝ) := funext fun r ↦ hbasis (m r)
    conv_lhs => rw [hm']
    change (iteratedFDeriv ℝ 3 f z).toMultilinearMap _ = _
    rw [(iteratedFDeriv ℝ 3 f z).toMultilinearMap.map_sum_finset, Fintype.piFinset_univ]
    have hcard : ∀ t : Fin 3 → Fin n,
        (iteratedFDeriv ℝ 3 f z).toMultilinearMap
          (fun r ↦ (m r).ofLp (t r) • EuclideanSpace.single (t r) (1 : ℝ)) =
        iteratedFDeriv ℝ 3 f z (fun r ↦ EuclideanSpace.single (t r) 1) *
          ((m 0).ofLp (t 0) * (m 1).ofLp (t 1) * (m 2).ofLp (t 2)) := fun t ↦ by
      rw [(iteratedFDeriv ℝ 3 f z).toMultilinearMap.map_smul_univ, smul_eq_mul,
        Fin.prod_univ_three, mul_comm]
      rfl
    simp_rw [hcard]
    let e : (Fin 3 → Fin n) ≃ Fin n × Fin n × Fin n :=
      ⟨fun t ↦ (t 0, t 1, t 2), fun ⟨i, j, k⟩ ↦ ![i, j, k],
        fun t ↦ by ext r; fin_cases r <;> rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
    refine (Fintype.sum_equiv e _
      (fun p ↦ iteratedFDeriv ℝ 3 f z (fun r ↦ EuclideanSpace.single (![p.1, p.2.1, p.2.2] r) 1) *
        ((m 0).ofLp p.1 * (m 1).ofLp p.2.1 * (m 2).ofLp p.2.2))
      fun t ↦ by
        congr 2; ext r; fin_cases r <;> rfl).trans ?_
    simp only [Fintype.sum_prod_type]
  exact hlhs.trans hrhs.symm

/-- Symmetric Hessian matrix `∇²f(z)` extracted from `fderiv ℝ (gradient f) z`, unconditionally
symmetrized and agreeing with `fderiv ℝ (gradient f) z` whenever `ContDiffAt ℝ 2 f z`. -/
@[expose]
noncomputable def hessianSymm (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : Matrix.SymmFrobenius (Fin n) :=
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
    (fderiv ℝ (gradient f) z (EuclideanSpace.single j (1 : ℝ))).ofLp i
  Matrix.SymmFrobenius.ofIsSymm ((1 / 2 : ℝ) • (M + Mᵀ)) (by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring)

theorem toEuclideanLin_hessianSymm_of_contDiffAt {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f z) :
    (hessianSymm f z).toMatrix.toEuclideanLin = (fderiv ℝ (gradient f) z).toLinearMap := by
  have hdiff : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y :=
    ((hf.of_le (by norm_num)).eventually (by simp)).mono fun y hy ↦
      hy.differentiableAt one_ne_zero
  have hgrad_diff : DifferentiableAt ℝ (gradient f) z :=
    ((hf.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have hsymm : (fderiv ℝ (gradient f) z : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)).IsSymmetric :=
    TauCeti.isSymmetric_of_hasFDerivAt_gradient hdiff hgrad_diff.hasFDerivAt
  ext v k
  have hbasis : v = ∑ j : Fin n, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hM_symm : ∀ i j : Fin n,
      (fderiv ℝ (gradient f) z (EuclideanSpace.single j (1 : ℝ))).ofLp i =
        (fderiv ℝ (gradient f) z (EuclideanSpace.single i (1 : ℝ))).ofLp j := fun i j ↦ by
    have h1 := hsymm (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
    simp only [ContinuousLinearMap.coe_coe] at h1
    simpa [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using h1.symm
  simp only [hessianSymm, Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    Matrix.of_apply, smul_eq_mul]
  calc ∑ j : Fin n,
          (1 / 2 * ((fderiv ℝ (gradient f) z (EuclideanSpace.single j 1)).ofLp k +
            (fderiv ℝ (gradient f) z (EuclideanSpace.single k 1)).ofLp j)) * v.ofLp j
      = ∑ j : Fin n, v.ofLp j *
          (fderiv ℝ (gradient f) z (EuclideanSpace.single j 1)).ofLp k := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hM_symm k j]; ring
    _ = ((fderiv ℝ (gradient f) z) v).ofLp k := by
        conv_rhs => rw [hbasis, map_sum]
        simp only [map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul]

/-- The third-order Taylor polynomial of `f : EuclideanSpace ℝ (Fin n) → ℝ` centered at `z`,
expressed as a `CubicPolynomial n` in the displacement variable `x - z`. -/
@[expose]
noncomputable def taylor (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : CubicPolynomial n where
  const := f z
  lin := gradient f z
  quad := hessianSymm f z
  cubic := thirdDerivTensor f z

@[simp, grind =] lemma taylor_const (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : (taylor f z).const = f z := rfl

@[simp, grind =] lemma taylor_lin (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : (taylor f z).lin = gradient f z := rfl

@[simp, grind =] lemma taylor_quad (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : (taylor f z).quad = hessianSymm f z := rfl

@[simp, grind =] lemma taylor_cubic (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : (taylor f z).cubic = thirdDerivTensor f z := rfl

/-- Exact bridge between `(CubicPolynomial.taylor f z).eval (x - z)` and
`Optimization.highOrderTaylorPoly f 3 z x` for any function `f` that is `C^3` at `z`. -/
theorem taylor_eval_sub_eq_highOrderTaylorPoly {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 3 f z) (x : EuclideanSpace ℝ (Fin n)) :
    (taylor f z).eval (x - z) = highOrderTaylorPoly f 3 z x := by
  have hf2 : ContDiffAt ℝ 2 f z := hf.of_le (by norm_num)
  have h1 : iteratedDirectionalDeriv f 1 z (x - z) = ⟪gradient f z, x - z⟫_ℝ := by
    rw [iteratedDirectionalDeriv_one, ← toDual_gradient (𝕜 := ℝ) (f := f) (x := z)]
    rfl
  have h2 : iteratedDirectionalDeriv f 2 z (x - z) =
      ⟪x - z, (hessianSymm f z).toMatrix.toEuclideanLin (x - z)⟫_ℝ := by
    rw [iteratedDirectionalDeriv_two, toEuclideanLin_hessianSymm_of_contDiffAt hf2,
      ContinuousLinearMap.coe_coe]
    have hgd : fderiv ℝ f = (innerSL ℝ (E := EuclideanSpace ℝ (Fin n))) ∘ (gradient f) := by
      ext y v
      simp only [Function.comp_apply, innerSL_apply_apply]
      rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
    have hgr_diff : DifferentiableAt ℝ (gradient f) z :=
      (hf2.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hcomp : fderiv ℝ (fderiv ℝ f) z =
        (innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).comp (fderiv ℝ (gradient f) z) := by
      rw [hgd]
      exact ((innerSL ℝ).hasFDerivAt.comp z hgr_diff.hasFDerivAt).fderiv
    rw [hcomp, ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm]
  have h3 : iteratedDirectionalDeriv f 3 z (x - z) =
      (thirdDerivTensor f z).toTrilinear (fun _ ↦ x - z) := by
    rw [iteratedDirectionalDeriv_def, thirdDerivTensor_toTrilinear_of_contDiffAt hf]
  rw [eval_def, taylor_const, taylor_lin, taylor_quad, taylor_cubic,
    show highOrderTaylorPoly f 3 z x = f z + iteratedDirectionalDeriv f 1 z (x - z) +
      (1 / 2 : ℝ) * iteratedDirectionalDeriv f 2 z (x - z) +
      (1 / 6 : ℝ) * iteratedDirectionalDeriv f 3 z (x - z) by
      rw [highOrderTaylorPoly_def, show Finset.Icc 1 3 = {1, 2, 3} by decide]
      simp [Nat.factorial]
      ring]
  rw [h1, h2, h3]
  simp only [SymmetricThreeTensor.toTrilinear_apply]
  ring

end Calculus

end CubicPolynomial

end PaperLib.Optimization
