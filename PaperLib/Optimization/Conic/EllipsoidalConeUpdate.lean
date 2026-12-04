module

public import PaperLib.Optimization.Conic.EllipsoidalCone
public import PaperLib.Analysis.Matrix.AscendingWeyl
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Seeger–Vidal-Núñez Ellipsoidal Cone Lift and Cutting-Plane Updates

Projective lift diagonalization and Löwner–John cutting-plane update theory for rotated
ellipsoidal cones in `EuclideanSpace ℝ (Fin (m + 1))`:
1. `coneLiftMatrix`, `coneDualQuadMatrix`, Weyl eigenvalue bounds, `coneEigenMatrix`, and
   `cone_lift_subset_ellipsoidalCone`.
2. `ellipsoidalConeUpdateDir`, `ellipsoidalConeUpdateDepth`, `ellipsoidalConeUpdateCenter`,
   `ellipsoidalConeUpdateMatrix`, `ellipsoidalConeUpdateWeights`, `ellipsoidalConeUpdateBasis`,
   ray-scaled/central containment, product decay, and smallest-weight bounds (including `m = 1`).
3. Concrete `m = 1` (`Fin 2`) and `m = 2` (`Fin 3`) shallow-cut non-vacuity witnesses.
-/

public section

open Matrix
open scoped InnerProductSpace RealInnerProductSpace

namespace Optimization

section UpdateHelpers

private lemma mul_transpose_one {k : ℕ} {U : Matrix (Fin k) (Fin k) ℝ} (hU : Uᵀ * U = 1) :
    U * Uᵀ = 1 := by
  have hd : U.det * U.det = 1 := by
    simpa [Matrix.det_mul, Matrix.det_transpose] using congrArg Matrix.det hU
  rw [← Matrix.inv_eq_left_inv hU]
  exact Matrix.mul_nonsing_inv U (isUnit_iff_exists_inv.mpr ⟨U.det, hd⟩)

private lemma mulVec_mulVec_transpose_one {k : ℕ} {U : Matrix (Fin k) (Fin k) ℝ}
    (hU : Uᵀ * U = 1) (x : Fin k → ℝ) : U *ᵥ (Uᵀ *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, mul_transpose_one hU, Matrix.one_mulVec]

private lemma mulVec_transpose_mulVec_one {k : ℕ} {U : Matrix (Fin k) (Fin k) ℝ}
    (hU : Uᵀ * U = 1) (x : Fin k → ℝ) : Uᵀ *ᵥ (U *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

private lemma dotProduct_transpose_mulVec {k : ℕ} (U : Matrix (Fin k) (Fin k) ℝ)
    (x y : Fin k → ℝ) : (Uᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (U *ᵥ y) := by
  rw [dotProduct_comm, dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

private lemma dotProduct_transpose_mulVec_self {k : ℕ} {U : Matrix (Fin k) (Fin k) ℝ}
    (hU : Uᵀ * U = 1) (x y : Fin k → ℝ) : (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_transpose_mulVec, mulVec_mulVec_transpose_one hU]

private lemma inner_eq_dotProduct {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma norm_toLp_sq {k : ℕ} (x : Fin k → ℝ) : ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by change |x i| ^ 2 = x i * x i; rw [sq_abs, sq]

private lemma inner_toLp_col_zero {m : ℕ} (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (δ : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪δ, WithLp.toLp 2 (U.col 0)⟫_ℝ = (Uᵀ *ᵥ δ.ofLp) 0 := by
  rw [inner_eq_dotProduct,
    show (WithLp.toLp 2 (U.col 0)).ofLp = U *ᵥ Pi.single 0 (1 : ℝ) from
      (Matrix.mulVec_single_one U 0).symm,
    ← dotProduct_transpose_mulVec, dotProduct_single, mul_one]

private lemma inner_eq_zero_add_tail {m : ℕ} {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hU : Uᵀ * U = 1) (δ c : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪δ, c⟫_ℝ = (Uᵀ *ᵥ δ.ofLp) 0 * (Uᵀ *ᵥ c.ofLp) 0 +
      Fin.tail (Uᵀ *ᵥ δ.ofLp) ⬝ᵥ Fin.tail (Uᵀ *ᵥ c.ofLp) := by
  rw [inner_eq_dotProduct, ← dotProduct_transpose_mulVec_self hU, dotProduct, Fin.sum_univ_succ]
  rfl

private lemma diagonal_inv_of_ne_zero {m : ℕ} {w : Fin m → ℝ} (hw : ∀ i, w i ≠ 0) :
    (Matrix.diagonal w)⁻¹ = Matrix.diagonal fun i ↦ (w i)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; exact mul_inv_cancel₀ (hw i)

private lemma dotProduct_diagonal_self {k : ℕ} (d x : Fin k → ℝ) :
    x ⬝ᵥ (Matrix.diagonal d *ᵥ x) = ∑ i : Fin k, d i * (x i) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dotProduct_mulVec_comm_hermitian {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsHermitian) (x y : Fin k → ℝ) : (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (A *ᵥ y) := by
  have hT : Aᵀ = A := by simpa using hA.eq
  rw [dotProduct_mulVec, ← Matrix.vecMul_transpose, hT, dotProduct_comm]

private lemma eigenvaluesInc_pos_of_posDef {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) (i : Fin k) : 0 < hA.isHermitian.eigenvaluesInc ⟨i.1, by simp⟩ := by
  have h := hA.eigenvalues_pos (Fintype.equivOfCardEq (Fintype.card_fin _)
    (⟨i.1, by simp⟩ : Fin (Fintype.card (Fin k))).rev)
  simpa [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues] using h

end UpdateHelpers

/-! ### 1. Seeger–Vidal-Núñez Cone Lift and Spectral Diagonalization -/

section ConeLift

/-- Seeger–Vidal-Núñez symmetric lift matrix `[[1, aᵀ], [a, a aᵀ - N]]`. -/
noncomputable def coneLiftMatrix {m : ℕ} (N : Matrix (Fin m) (Fin m) ℝ) (a : Fin m → ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.cases (Fin.cases (1 : ℝ) (fun j' ↦ a j') j)
    (fun i' ↦ Fin.cases (a i') (fun j' ↦ a i' * a j' - N i' j') j) i

/-- Defining formula for `Optimization.coneLiftMatrix`. -/
theorem coneLiftMatrix_def {m : ℕ} (N : Matrix (Fin m) (Fin m) ℝ) (a : Fin m → ℝ) :
    coneLiftMatrix N a = Matrix.of fun i j ↦ Fin.cases (Fin.cases (1 : ℝ) (fun j' ↦ a j') j)
      (fun i' ↦ Fin.cases (a i') (fun j' ↦ a i' * a j' - N i' j') j) i := by rfl

/-- Dual quadratic form matrix `[[-1 + aᵀ N⁻¹ a, -aᵀ N⁻¹], [-N⁻¹ a, N⁻¹]]`. -/
noncomputable def coneDualQuadMatrix {m : ℕ} (N : Matrix (Fin m) (Fin m) ℝ) (a : Fin m → ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.cases (Fin.cases (-1 + a ⬝ᵥ (N⁻¹ *ᵥ a)) (fun j' ↦ -(a ᵥ* N⁻¹) j') j)
    (fun i' ↦ Fin.cases (-(N⁻¹ *ᵥ a) i') (fun j' ↦ N⁻¹ i' j') j) i

/-- Defining formula for `Optimization.coneDualQuadMatrix`. -/
theorem coneDualQuadMatrix_def {m : ℕ} (N : Matrix (Fin m) (Fin m) ℝ) (a : Fin m → ℝ) :
    coneDualQuadMatrix N a = Matrix.of fun i j ↦
      Fin.cases (Fin.cases (-1 + a ⬝ᵥ (N⁻¹ *ᵥ a)) (fun j' ↦ -(a ᵥ* N⁻¹) j') j)
        (fun i' ↦ Fin.cases (-(N⁻¹ *ᵥ a) i') (fun j' ↦ N⁻¹ i' j') j) i := by rfl

@[simp] private lemma coneLiftMatrix_zero_zero {m : ℕ} (N : Matrix (Fin m) (Fin m) ℝ)
    (a : Fin m → ℝ) : coneLiftMatrix N a 0 0 = 1 := by simp [coneLiftMatrix_def]

@[simp] private lemma coneLiftMatrix_zero_succ {m : ℕ} (N : Matrix (Fin m) (Fin m) ℝ)
    (a : Fin m → ℝ) (j : Fin m) : coneLiftMatrix N a 0 j.succ = a j := by simp [coneLiftMatrix_def]

@[simp] private lemma coneLiftMatrix_succ_zero {m : ℕ} (N : Matrix (Fin m) (Fin m) ℝ)
    (a : Fin m → ℝ) (i : Fin m) : coneLiftMatrix N a i.succ 0 = a i := by simp [coneLiftMatrix_def]

@[simp] private lemma coneLiftMatrix_succ_succ {m : ℕ} (N : Matrix (Fin m) (Fin m) ℝ)
    (a : Fin m → ℝ) (i j : Fin m) :
    coneLiftMatrix N a i.succ j.succ = a i * a j - N i j := by simp [coneLiftMatrix_def]

/-- `coneLiftMatrix N a` is Hermitian whenever `N` is Hermitian. -/
theorem isHermitian_coneLiftMatrix {m : ℕ} {N : Matrix (Fin m) (Fin m) ℝ} (hN : N.IsHermitian)
    (a : Fin m → ℝ) : (coneLiftMatrix N a).IsHermitian := by
  ext i j; refine Fin.cases (fun j ↦ Fin.cases (by simp) (fun _ ↦ by simp) j)
    (fun i' j ↦ Fin.cases (by simp) (fun j' ↦ ?_) j) i j
  simp only [coneLiftMatrix_def, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.cases_succ,
    star_trivial]; rw [mul_comm (a j') (a i'), show N j' i' = N i' j' by simpa using hN.apply i' j']

/-- `coneDualQuadMatrix N a` is Hermitian whenever `N` is positive definite. -/
theorem isHermitian_coneDualQuadMatrix {m : ℕ} {N : Matrix (Fin m) (Fin m) ℝ} (hN : N.PosDef)
    (a : Fin m → ℝ) : (coneDualQuadMatrix N a).IsHermitian := by
  have hinvT : (N⁻¹)ᵀ = N⁻¹ := by simpa using hN.inv.isHermitian.eq
  have hvec : a ᵥ* N⁻¹ = N⁻¹ *ᵥ a := by rw [← Matrix.vecMul_transpose, hinvT]
  ext i j; refine Fin.cases (fun j ↦ Fin.cases (by simp [coneDualQuadMatrix_def])
    (fun _ ↦ by simp [coneDualQuadMatrix_def, hvec]) j)
    (fun i' j ↦ Fin.cases (by simp [coneDualQuadMatrix_def, hvec]) (fun j' ↦ ?_) j) i j
  simp only [coneDualQuadMatrix_def, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.cases_succ,
    star_trivial]; exact congrFun (congrFun hinvT i') j'

private lemma dotProduct_coneLiftMatrix_mulVec {m : ℕ} (N : Matrix (Fin m) (Fin m) ℝ)
    (a : Fin m → ℝ) (y : Fin (m + 1) → ℝ) : y ⬝ᵥ (coneLiftMatrix N a *ᵥ y) =
      (y 0 + a ⬝ᵥ Fin.tail y) ^ 2 - Fin.tail y ⬝ᵥ (N *ᵥ Fin.tail y) := by
  have h0 : (coneLiftMatrix N a *ᵥ y) 0 = y 0 + a ⬝ᵥ Fin.tail y := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; rfl
  have hs : ∀ i : Fin m, (coneLiftMatrix N a *ᵥ y) i.succ =
      (y 0 + a ⬝ᵥ Fin.tail y) * a i - (N *ᵥ Fin.tail y) i := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, coneLiftMatrix_succ_zero,
      coneLiftMatrix_succ_succ, sub_mul, Finset.sum_sub_distrib]
    rw [show (∑ j : Fin m, a i * a j * y j.succ) = a i * (a ⬝ᵥ Fin.tail y) by
      rw [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [Fin.tail]; ring]
    ring_nf; rfl
  rw [dotProduct, Fin.sum_univ_succ, h0]; simp_rw [hs, mul_sub, Finset.sum_sub_distrib]
  have hsum : ∑ i : Fin m, y i.succ * ((y 0 + a ⬝ᵥ Fin.tail y) * a i) =
      (y 0 + a ⬝ᵥ Fin.tail y) * (a ⬝ᵥ Fin.tail y) := by
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [Fin.tail]; ring
  have htail_dot : ∑ i : Fin m, y i.succ * (N *ᵥ Fin.tail y) i =
      Fin.tail y ⬝ᵥ (N *ᵥ Fin.tail y) := rfl
  rw [hsum, htail_dot]; ring

/-- For positive definite `N`, `coneDualQuadMatrix N a * (-coneLiftMatrix N a) = 1`. -/
theorem coneDualQuadMatrix_mul_neg_coneLiftMatrix {m : ℕ} {N : Matrix (Fin m) (Fin m) ℝ}
    (hN : N.PosDef) (a : Fin m → ℝ) : coneDualQuadMatrix N a * (-coneLiftMatrix N a) = 1 := by
  have hdet := (Matrix.isUnit_iff_isUnit_det N).mp hN.isUnit
  have hinv_mul : N⁻¹ * N = 1 := Matrix.nonsing_inv_mul N hdet
  have hvec : a ᵥ* N⁻¹ = N⁻¹ *ᵥ a := by
    rw [← Matrix.vecMul_transpose, show (N⁻¹)ᵀ = N⁻¹ by simpa using hN.inv.isHermitian.eq]
  have hNinv : N *ᵥ (N⁻¹ *ᵥ a) = a := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv N hdet, Matrix.one_mulVec]
  ext i j; simp only [Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_succ, Matrix.one_apply]
  refine Fin.cases (fun j ↦ Fin.cases ?_ ?_ j) (fun i' j ↦ Fin.cases ?_ ?_ j) i j
  · simp only [coneDualQuadMatrix_def, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
      coneLiftMatrix_zero_zero, coneLiftMatrix_succ_zero, hvec]
    rw [show (∑ x : Fin m, -(N⁻¹ *ᵥ a) x * -a x) = a ⬝ᵥ (N⁻¹ *ᵥ a) by
      simp only [neg_mul_neg]; rw [dotProduct_comm]; rfl]; simp
  · intro j'; simp only [coneDualQuadMatrix_def, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
      coneLiftMatrix_zero_succ, coneLiftMatrix_succ_succ, hvec]
    have hrow : (∑ x : Fin m, -(N⁻¹ *ᵥ a) x * -(a x * a j' - N x j')) =
        (a ⬝ᵥ (N⁻¹ *ᵥ a)) * a j' - (N *ᵥ (N⁻¹ *ᵥ a)) j' := by
      simp only [neg_mul_neg, mul_sub, Finset.sum_sub_distrib]; congr 1
      · rw [dotProduct, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · rw [Matrix.mulVec, dotProduct]; exact Finset.sum_congr rfl fun x _ ↦ by
          rw [show N x j' = N j' x by simpa using hN.isHermitian.apply j' x, mul_comm]
    rw [hrow, hNinv]; simp [(Fin.succ_ne_zero j').symm]; ring
  · simp only [coneDualQuadMatrix_def, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero,
      coneLiftMatrix_zero_zero, coneLiftMatrix_succ_zero]
    rw [show (∑ x : Fin m, N⁻¹ i' x * -a x) = -(N⁻¹ *ᵥ a) i' by
      simp [mul_neg, Finset.sum_neg_distrib, Matrix.mulVec, dotProduct]]; simp [Fin.succ_ne_zero i']
  · intro j'; simp only [coneDualQuadMatrix_def, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero,
      coneLiftMatrix_zero_succ, coneLiftMatrix_succ_succ]
    have hsum : (∑ x : Fin m, N⁻¹ i' x * -(a x * a j' - N x j')) =
        -(N⁻¹ *ᵥ a) i' * a j' + (N⁻¹ * N) i' j' := by
      simp only [neg_sub, mul_sub, Finset.sum_sub_distrib, Matrix.mul_apply, Matrix.mulVec,
        dotProduct, neg_mul, Finset.sum_mul]; ring_nf; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [hsum, hinv_mul, Matrix.one_apply, Fin.succ_inj]; ring

/-- For positive definite `N`, `(-coneLiftMatrix N a) * coneDualQuadMatrix N a = 1`. -/
theorem neg_coneLiftMatrix_mul_coneDualQuadMatrix {m : ℕ} {N : Matrix (Fin m) (Fin m) ℝ}
    (hN : N.PosDef) (a : Fin m → ℝ) : (-coneLiftMatrix N a) * coneDualQuadMatrix N a = 1 := by
  have hT := congrArg Matrix.transpose (coneDualQuadMatrix_mul_neg_coneLiftMatrix hN a)
  have hM : (-coneLiftMatrix N a)ᵀ = -coneLiftMatrix N a := by
    rw [Matrix.transpose_neg]; congr 1
    simpa using (isHermitian_coneLiftMatrix hN.isHermitian a).eq
  have hQ : (coneDualQuadMatrix N a)ᵀ = coneDualQuadMatrix N a := by
    simpa using (isHermitian_coneDualQuadMatrix hN a).eq
  rwa [Matrix.transpose_mul, hM, hQ, Matrix.transpose_one] at hT

private lemma bilin_coneDualQuadMatrix {m : ℕ} {N : Matrix (Fin m) (Fin m) ℝ} (hN : N.PosDef)
    (a : Fin m → ℝ) (x y : Fin (m + 1) → ℝ) : x ⬝ᵥ (coneDualQuadMatrix N a *ᵥ y) =
      (Fin.tail x - x 0 • a) ⬝ᵥ (N⁻¹ *ᵥ (Fin.tail y - y 0 • a)) - x 0 * y 0 := by
  have hvec : a ᵥ* N⁻¹ = N⁻¹ *ᵥ a := by
    rw [← Matrix.vecMul_transpose, show (N⁻¹)ᵀ = N⁻¹ by simpa using hN.inv.isHermitian.eq]
  have h0 : (coneDualQuadMatrix N a *ᵥ y) 0 =
      (-1 + a ⬝ᵥ (N⁻¹ *ᵥ a)) * y 0 - (N⁻¹ *ᵥ a) ⬝ᵥ Fin.tail y := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, coneDualQuadMatrix_def,
      Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, hvec, neg_mul, Finset.sum_neg_distrib,
      sub_eq_add_neg]; rfl
  have hs : ∀ i : Fin m, (coneDualQuadMatrix N a *ᵥ y) i.succ =
      -(y 0) * (N⁻¹ *ᵥ a) i + (N⁻¹ *ᵥ Fin.tail y) i := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, coneDualQuadMatrix_def,
      Matrix.of_apply, Fin.cases_succ, Fin.cases_zero]; ring_nf; rfl
  have hcomm : (N⁻¹ *ᵥ a) ⬝ᵥ Fin.tail y = a ⬝ᵥ (N⁻¹ *ᵥ Fin.tail y) :=
    dotProduct_mulVec_comm_hermitian hN.inv.isHermitian a (Fin.tail y)
  have hcomm_x : Fin.tail x ⬝ᵥ (N⁻¹ *ᵥ a) = a ⬝ᵥ (N⁻¹ *ᵥ Fin.tail x) := by
    rw [dotProduct_comm, dotProduct_mulVec_comm_hermitian hN.inv.isHermitian a (Fin.tail x)]
  have hcomm_xy : Fin.tail x ⬝ᵥ (N⁻¹ *ᵥ Fin.tail y) = (N⁻¹ *ᵥ Fin.tail x) ⬝ᵥ Fin.tail y := by
    rw [dotProduct_comm (Fin.tail x),
      dotProduct_mulVec_comm_hermitian hN.inv.isHermitian (Fin.tail y) (Fin.tail x),
      dotProduct_comm]
  have htail : ∑ i : Fin m, x i.succ * (coneDualQuadMatrix N a *ᵥ y) i.succ =
      -(y 0) * (a ⬝ᵥ (N⁻¹ *ᵥ Fin.tail x)) + Fin.tail x ⬝ᵥ (N⁻¹ *ᵥ Fin.tail y) := by
    simp_rw [hs, mul_add, Finset.sum_add_distrib]; congr 1
    rw [← hcomm_x, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [Fin.tail]; ring
  rw [dotProduct, Fin.sum_univ_succ, h0, htail, hcomm]
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hcomm_x, hcomm_xy]; ring

/-- Quadratic form identity for `coneDualQuadMatrix N a` when `N.PosDef`. -/
theorem dotProduct_coneDualQuadMatrix_mulVec {m : ℕ} {N : Matrix (Fin m) (Fin m) ℝ}
    (hN : N.PosDef) (a : Fin m → ℝ) (c : Fin (m + 1) → ℝ) :
    c ⬝ᵥ (coneDualQuadMatrix N a *ᵥ c) =
      (Fin.tail c - c 0 • a) ⬝ᵥ (N⁻¹ *ᵥ (Fin.tail c - c 0 • a)) - (c 0) ^ 2 := by
  simpa [sq] using bilin_coneDualQuadMatrix hN a c c

/-- For `N.PosDef`, every eigenvalue `i` of `coneLiftMatrix N a` with `i.1 < m` is negative. -/
theorem coneLiftMatrix_eigenvaluesInc_lt_zero {m : ℕ} {N : Matrix (Fin m) (Fin m) ℝ}
    (hN : N.PosDef) (a : Fin m → ℝ) {i : Fin (Fintype.card (Fin (m + 1)))} (hi : i.1 < m) :
    (isHermitian_coneLiftMatrix hN.isHermitian a).eigenvaluesInc i < 0 := by
  have hm : 1 ≤ m := by omega
  set M := coneLiftMatrix N a; set hM := isHermitian_coneLiftMatrix hN.isHermitian a
  let e : (Fin m → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
    ⟨⟨fun v ↦ Fin.cons (-(a ⬝ᵥ v)) v, fun _ _ ↦ by
      ext k; exact Fin.cases (by simp [dotProduct_add]; ring) (fun _ ↦ rfl) k⟩,
      fun _ _ ↦ by ext k; exact Fin.cases (by simp [dotProduct_smul]) (fun _ ↦ rfl) k⟩
  let B := LinearMap.range e
  have hB_rank : Module.finrank ℝ B = m := by
    have he_inj : Function.Injective e := fun _ _ h ↦ funext fun j ↦ by
      simpa [e] using congrFun h j.succ
    simpa [B, Module.finrank_pi] using (LinearEquiv.ofInjective e he_inj).finrank_eq.symm
  let lamN := hN.isHermitian.eigenvaluesInc ⟨0, by rw [Fintype.card_fin]; exact hm⟩
  have hlamN_pos : 0 < lamN := eigenvaluesInc_pos_of_posDef hN ⟨0, hm⟩
  have h1aa : 0 < 1 + a ⬝ᵥ a := by
    linarith only [show 0 ≤ a ⬝ᵥ a from Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (a j)]
  let C : ℝ := -lamN / (1 + a ⬝ᵥ a)
  have hC_neg : C < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hlamN_pos) h1aa
  have hray_B : ∀ x ∈ B, x ≠ 0 → Matrix.rayleighQuotient M x ≤ C := by
    rintro _ ⟨v, rfl⟩ hx0; have hv0 : v ≠ 0 := fun h ↦ hx0 (by simp [h])
    have hev_quad : e v ⬝ᵥ (M *ᵥ e v) = -(v ⬝ᵥ (N *ᵥ v)) := by
      rw [dotProduct_coneLiftMatrix_mulVec, show (e v) 0 + a ⬝ᵥ Fin.tail (e v) = 0 by simp [e],
        show Fin.tail (e v) = v by ext j; simp [e]]; ring
    have hev_norm : e v ⬝ᵥ e v ≤ (1 + a ⬝ᵥ a) * (v ⬝ᵥ v) := by
      have hcs : (a ⬝ᵥ v) ^ 2 ≤ (a ⬝ᵥ a) * (v ⬝ᵥ v) := by
        simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a v
      have hdot : e v ⬝ᵥ e v = (a ⬝ᵥ v) ^ 2 + v ⬝ᵥ v := by
        rw [dotProduct, Fin.sum_univ_succ, show (e v) 0 * (e v) 0 = (a ⬝ᵥ v) ^ 2 by
          change -(a ⬝ᵥ v) * -(a ⬝ᵥ v) = (a ⬝ᵥ v) ^ 2; ring]; rfl
      linarith only [hcs, hdot]
    have hlamN_ray : lamN * (v ⬝ᵥ v) ≤ v ⬝ᵥ (N *ᵥ v) := by
      have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      have hray := hN.isHermitian.eigenvaluesInc_zero_le_rayleighQuotient hv0
      rwa [show (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin m))) =
        ⟨0, by rw [Fintype.card_fin]; exact hm⟩ from Fin.ext rfl,
        Matrix.le_rayleighQuotient_iff hv0] at hray
    rw [Matrix.rayleighQuotient_le_iff hx0]
    calc e v ⬝ᵥ (M *ᵥ e v) = -(v ⬝ᵥ (N *ᵥ v)) := hev_quad
      _ ≤ -(lamN * (v ⬝ᵥ v)) := neg_le_neg hlamN_ray
      _ = C * ((1 + a ⬝ᵥ a) * (v ⬝ᵥ v)) := by dsimp [C]; field_simp [h1aa.ne']
      _ ≤ C * (e v ⬝ᵥ e v) := mul_le_mul_of_nonpos_left hev_norm hC_neg.le
  have hsub_le : Matrix.subspaceSupNonZero (Matrix.rayleighQuotient M) B ≤ C := by
    rw [Matrix.subspaceSupNonZero_def]; let u₀ : Fin m → ℝ := Pi.single ⟨0, hm⟩ (1 : ℝ)
    refine csSup_le ⟨_, _, ⟨u₀, rfl⟩, fun h ↦ by
      have h1 := congrFun h (⟨0, hm⟩ : Fin m).succ; change u₀ ⟨0, hm⟩ = 0 at h1
      simp [u₀] at h1, rfl⟩ (fun _ ⟨x, hxB, hx0, h⟩ ↦ h ▸ hray_B x hxB hx0)
  have hlo : BddBelow {r : ℝ | ∃ x : Fin (m + 1) → ℝ, x ≠ 0 ∧ Matrix.rayleighQuotient M x = r} :=
    ⟨hM.eigenvaluesInc ⟨0, by rw [Fintype.card_fin]; omega⟩, fun _ ⟨_, hx0, h⟩ ↦
      h ▸ hM.eigenvaluesInc_zero_le_rayleighQuotient hx0⟩
  have hsub_min : Matrix.minMaxSubspaceFunctional (Matrix.rayleighQuotient M) B m ≤
      Matrix.subspaceSupNonZero (Matrix.rayleighQuotient M) B := by
    rw [Matrix.minMaxSubspaceFunctional_def]
    refine csInf_le ⟨hM.eigenvaluesInc ⟨0, by rw [Fintype.card_fin]; omega⟩, ?_⟩
      ⟨B, le_rfl, hB_rank, rfl⟩
    rintro _ ⟨F, _, hF_rank, rfl⟩
    have : Nontrivial F := Module.nontrivial_of_finrank_pos (hF_rank.symm ▸ hm)
    obtain ⟨x, hx0⟩ := exists_ne (0 : F)
    exact (hM.eigenvaluesInc_zero_le_rayleighQuotient fun h ↦ hx0 (Subtype.ext h)).trans (by
      rw [Matrix.subspaceSupNonZero_def]
      exact le_csSup (hM.bddAbove_rayleighQuotient F)
        ⟨x.1, x.2, fun h ↦ hx0 (Subtype.ext h), rfl⟩)
  have hm_eq := hM.eigenvaluesInc_eq_minMaxFunctional ⟨m - 1, by rw [Fintype.card_fin]; omega⟩
  rw [show (⟨m - 1, by rw [Fintype.card_fin]; omega⟩ :
    Fin (Fintype.card (Fin (m + 1)))).1 + 1 = m by dsimp; omega] at hm_eq
  calc hM.eigenvaluesInc i ≤ hM.eigenvaluesInc ⟨m - 1, by rw [Fintype.card_fin]; omega⟩ :=
        hM.eigenvaluesInc_mono (Fin.le_def.mpr (by dsimp; omega))
    _ = Matrix.minMaxFunctional (Matrix.rayleighQuotient M) m := hm_eq
    _ ≤ Matrix.minMaxSubspaceFunctional (Matrix.rayleighQuotient M) B m :=
        Matrix.minMaxFunctional_le_minMaxSubspaceFunctional B hm hB_rank.ge hlo
    _ ≤ Matrix.subspaceSupNonZero (Matrix.rayleighQuotient M) B := hsub_min
    _ ≤ C := hsub_le
    _ < 0 := hC_neg

/-- The largest eigenvalue of `coneLiftMatrix N a` is at least `1`. -/
theorem one_le_coneLiftMatrix_eigenvaluesInc_last {m : ℕ} {N : Matrix (Fin m) (Fin m) ℝ}
    (hN : N.IsHermitian) (a : Fin m → ℝ) : 1 ≤ (isHermitian_coneLiftMatrix hN a).eigenvaluesInc
      ⟨m, by rw [Fintype.card_fin]; omega⟩ := by
  let x₀ : Fin (m + 1) → ℝ := Pi.single 0 (1 : ℝ)
  have hx0 : x₀ ≠ 0 := fun h ↦ by have h1 := congrFun h 0; simp [x₀] at h1
  have hray := (isHermitian_coneLiftMatrix hN a).rayleighQuotient_le_eigenvaluesInc_last hx0
  rw [show (⟨Fintype.card (Fin (m + 1)) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :
      Fin (Fintype.card (Fin (m + 1)))) = ⟨m, by rw [Fintype.card_fin]; omega⟩ from
      Fin.ext (by simp),
    Matrix.rayleighQuotient_def, show x₀ ⬝ᵥ (coneLiftMatrix N a *ᵥ x₀) = 1 by
      simp [x₀, Matrix.mulVec_single, coneLiftMatrix_zero_zero],
    show x₀ ⬝ᵥ x₀ = 1 by simp [x₀], div_one] at hray
  exact hray

private noncomputable def coneDiagNegMatrix {m : ℕ} (N : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.cases (Fin.cases (0 : ℝ) (fun _ ↦ 0) j)
    (fun i' ↦ Fin.cases (0 : ℝ) (fun j' ↦ -N i' j') j) i

private lemma isHermitian_coneDiagNegMatrix {m : ℕ} {N : Matrix (Fin m) (Fin m) ℝ}
    (hN : N.IsHermitian) : (coneDiagNegMatrix N).IsHermitian := by
  ext i j; refine Fin.cases (fun j ↦ Fin.cases (by simp [coneDiagNegMatrix])
    (fun _ ↦ by simp [coneDiagNegMatrix]) j)
    (fun i' j ↦ Fin.cases (by simp [coneDiagNegMatrix]) (fun j' ↦ ?_) j) i j
  simp only [coneDiagNegMatrix, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.cases_succ,
    star_trivial]; congr 1; simpa using (hN.apply j' i').symm

private lemma coneLiftMatrix_eq_coneDiagNeg_add_rankOne {m : ℕ} (N : Matrix (Fin m) (Fin m) ℝ)
    (a : Fin m → ℝ) : coneLiftMatrix N a =
      coneDiagNegMatrix N + Matrix.vecMulVec (Fin.cons 1 a) (Fin.cons 1 a) := by
  ext i j; refine Fin.cases (fun j ↦ Fin.cases (by simp [coneDiagNegMatrix,
      Matrix.vecMulVec_apply]) (fun _ ↦ by simp [coneDiagNegMatrix, Matrix.vecMulVec_apply]) j)
    (fun i' j ↦ Fin.cases (by simp [coneDiagNegMatrix, Matrix.vecMulVec_apply])
      (fun _ ↦ by simp [coneDiagNegMatrix, Matrix.vecMulVec_apply]; ring) j) i j

private lemma coneDiagNegMatrix_eigenvaluesInc_eq {m : ℕ} {N : Matrix (Fin m) (Fin m) ℝ}
    (hN : N.PosDef) (i : Fin m) :
    (isHermitian_coneDiagNegMatrix hN.isHermitian).eigenvaluesInc
        ⟨m - 1 - i.1, by rw [Fintype.card_fin]; omega⟩ =
      -hN.isHermitian.eigenvaluesInc ⟨i.1, by simp⟩ := by
  set D₀ := coneDiagNegMatrix N; set hD₀ := isHermitian_coneDiagNegMatrix hN.isHermitian
  have hT_N := Matrix.isSymmetric_toEuclideanLin_iff.mpr hN.isHermitian
  set bN := hT_N.eigenvectorBasis (finrank_euclideanSpace :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = Fintype.card (Fin m))
  let wB : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) :=
    Fin.cases (EuclideanSpace.single 0 (1 : ℝ)) fun j ↦
      WithLp.toLp 2 (Fin.cons 0 (bN (⟨j.1, by simp⟩ : Fin (Fintype.card (Fin m))).rev).ofLp)
  have hwB_orth : Orthonormal ℝ wB := orthonormal_iff_ite.mpr fun p q ↦ by
    have horthN := orthonormal_iff_ite.mp bN.orthonormal
    refine Fin.cases (fun q ↦ Fin.cases (by simp [wB]) (fun q' ↦ by
      simp [wB, EuclideanSpace.inner_single_left, (Fin.succ_ne_zero q').symm]) q)
      (fun p' q ↦ Fin.cases (by simp [wB, EuclideanSpace.inner_single_right, Fin.succ_ne_zero p'])
        (fun q' ↦ ?_) q) p q
    have hinner : ⟪wB p'.succ, wB q'.succ⟫_ℝ =
        ⟪bN (⟨p'.1, by simp⟩ : Fin (Fintype.card (Fin m))).rev,
         bN (⟨q'.1, by simp⟩ : Fin (Fintype.card (Fin m))).rev⟫_ℝ := by
      simp [wB, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_succ]
    rw [hinner, horthN]; congr 1
    exact propext ⟨fun h ↦ Fin.succ_inj.mpr (Fin.ext (by
      have h1 := congrArg Fin.val h; simp only [Fin.val_rev, Fintype.card_fin] at h1; omega)),
      fun h ↦ congrArg Fin.rev (Fin.ext (by simp [Fin.succ_inj.mp h]))⟩
  let bD₀ := (basisOfOrthonormalOfCardEqFinrank hwB_orth (by simp)).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact hwB_orth)
  let μ : Fin (m + 1) → ℝ := Fin.cases 0 fun j ↦ -hN.isHermitian.eigenvaluesInc ⟨j.1, by simp⟩
  have hμ_anti : Antitone μ := fun p q hpq ↦ by
    revert q hpq
    refine Fin.cases (motive := fun p ↦ ∀ q, p ≤ q → μ q ≤ μ p) ?_ (fun p' q hpq ↦ ?_) p
    · refine Fin.cases (motive := fun q ↦ 0 ≤ q → μ q ≤ μ 0) (fun _ ↦ le_rfl)
        (fun q' _ ↦ by simpa [μ] using hN.posSemidef.eigenvaluesInc_nonneg _)
    · revert hpq; refine Fin.cases (motive := fun q ↦ p'.succ ≤ q → μ q ≤ μ p'.succ)
        (fun h ↦ absurd h (not_le_of_gt (Fin.succ_pos p'))) (fun q' h ↦ by
          simpa [μ] using hN.isHermitian.eigenvaluesInc_mono
            (Fin.le_def.mpr (Fin.le_def.mp (Fin.succ_le_succ_iff.mp h)))) q
  have heig_D₀ : ∀ p, D₀.toEuclideanLin (bD₀ p) = μ p • bD₀ p := fun p ↦ by
    rw [show bD₀ p = wB p by
      simp [bD₀, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]]
    refine Fin.cases ?_ (fun j ↦ ?_) p
    · ext k; simp only [wB, μ, Fin.cases_zero, zero_smul, PiLp.zero_apply]
      change (D₀ *ᵥ (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)).ofLp) k = 0
      rw [EuclideanSpace.single, PiLp.ofLp_single, Matrix.mulVec_single_one]
      exact Fin.cases rfl (fun _ ↦ rfl) k
    · set r := (⟨j.1, by simp⟩ : Fin (Fintype.card (Fin m))).rev
      have hN_eig : N *ᵥ (bN r).ofLp = hN.isHermitian.eigenvaluesInc ⟨j.1, by simp⟩ •
          (bN r).ofLp := by
        have h1 := congrArg WithLp.ofLp (hT_N.apply_eigenvectorBasis finrank_euclideanSpace r)
        change N *ᵥ (bN r).ofLp = hN.isHermitian.eigenvalues₀ r • (bN r).ofLp at h1
        rwa [Matrix.IsHermitian.eigenvaluesInc_def]
      ext k; change (D₀ *ᵥ (Fin.cons 0 (bN r).ofLp)) k = (μ j.succ • Fin.cons 0 (bN r).ofLp) k
      refine Fin.cases (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, D₀,
        coneDiagNegMatrix, μ]) (fun k' ↦ ?_) k
      rw [show (D₀ *ᵥ Fin.cons 0 (bN r).ofLp) k'.succ = -(N *ᵥ (bN r).ofLp) k' by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, D₀, coneDiagNegMatrix], hN_eig]
      simp [μ, Pi.smul_apply, smul_eq_mul]
  let bD₀' := bD₀.reindex (finCongr (Fintype.card_fin (m + 1))).symm
  let μ' : Fin (Fintype.card (Fin (m + 1))) → ℝ :=
    fun p ↦ μ (finCongr (Fintype.card_fin (m + 1)) p)
  have heq := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hD₀).eigenvalues_eq_of_eigenbasis
    finrank_euclideanSpace bD₀' (μ := μ') (fun _ _ hpq ↦ hμ_anti (Fin.le_def.mp hpq))
    fun p ↦ by simpa [bD₀', μ'] using heig_D₀ _
  have hrev : (⟨m - 1 - i.1, by rw [Fintype.card_fin]; omega⟩ :
      Fin (Fintype.card (Fin (m + 1)))).rev = ⟨i.1 + 1, by rw [Fintype.card_fin]; omega⟩ :=
    Fin.ext (by simp only [Fin.val_rev, Fintype.card_fin]; omega)
  rw [Matrix.IsHermitian.eigenvaluesInc_def, hrev, Matrix.IsHermitian.eigenvalues₀,
    congrFun heq ⟨i.1 + 1, by rw [Fintype.card_fin]; omega⟩]; rfl

/-- **Ratio bound on negative lifted eigenvalues**: for `N.PosDef`, `a : Fin m → ℝ`, and
`i : Fin m`, `-μ_{m - 1 - i} / μ_m ≤ λ_i(N)`. -/
theorem neg_coneLiftMatrix_eigenvaluesInc_div_le {m : ℕ} {N : Matrix (Fin m) (Fin m) ℝ}
    (hN : N.PosDef) (a : Fin m → ℝ) (i : Fin m) :
    -(isHermitian_coneLiftMatrix hN.isHermitian a).eigenvaluesInc
          ⟨m - 1 - i.1, by rw [Fintype.card_fin]; omega⟩ /
        (isHermitian_coneLiftMatrix hN.isHermitian a).eigenvaluesInc
          ⟨m, by rw [Fintype.card_fin]; omega⟩ ≤
      hN.isHermitian.eigenvaluesInc ⟨i.1, by simp⟩ := by
  set M := coneLiftMatrix N a; set hM := isHermitian_coneLiftMatrix hN.isHermitian a
  set D₀ := coneDiagNegMatrix N; set hD₀ := isHermitian_coneDiagNegMatrix hN.isHermitian
  set R := Matrix.vecMulVec (Fin.cons 1 a) (Fin.cons 1 a)
  have hR_psd : R.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by ext p q; simp [R, Matrix.vecMulVec_apply, mul_comm]) fun x ↦ by
    dsimp only [R]; rw [star_trivial, dotProduct_mulVec, Matrix.vecMul_vecMulVec, smul_dotProduct,
      smul_eq_mul, dotProduct_comm x]; exact mul_self_nonneg _
  have hMR : D₀ + R = M := (coneLiftMatrix_eq_coneDiagNeg_add_rankOne N a).symm
  have hM' : (D₀ + R).IsHermitian := hMR ▸ hM
  have hweyl := hD₀.le_eigenvaluesInc_add hR_psd.isHermitian hM'
    ⟨m - 1 - i.1, by rw [Fintype.card_fin]; omega⟩
    ⟨0, by rw [Fintype.card_fin]; omega⟩ (Fin.zero_le _)
  have hR0 := hR_psd.eigenvaluesInc_nonneg ⟨0, by rw [Fintype.card_fin]; omega⟩
  rw [Matrix.IsHermitian.eigenvaluesInc_congr hMR hM' hM] at hweyl
  have hD_le_M : hD₀.eigenvaluesInc ⟨m - 1 - i.1, by rw [Fintype.card_fin]; omega⟩ ≤
      hM.eigenvaluesInc ⟨m - 1 - i.1, by rw [Fintype.card_fin]; omega⟩ := by
    have hD_congr : hD₀.eigenvaluesInc ⟨(⟨m - 1 - i.1, by rw [Fintype.card_fin]; omega⟩ :
        Fin (Fintype.card (Fin (m + 1)))).1 - (⟨0, by rw [Fintype.card_fin]; omega⟩ :
          Fin (Fintype.card (Fin (m + 1)))).1, _⟩ =
        hD₀.eigenvaluesInc ⟨m - 1 - i.1, by rw [Fintype.card_fin]; omega⟩ :=
      congrArg hD₀.eigenvaluesInc (Fin.ext rfl)
    linarith only [hweyl, hR0, hD_congr]
  rw [coneDiagNegMatrix_eigenvaluesInc_eq hN i] at hD_le_M
  have hlast_ge := one_le_coneLiftMatrix_eigenvaluesInc_last hN.isHermitian a
  exact (div_le_iff₀ (by linarith only [hlast_ge])).mpr ((by linarith only [hD_le_M] :
    -hM.eigenvaluesInc ⟨m - 1 - i.1, by rw [Fintype.card_fin]; omega⟩ ≤
      hN.isHermitian.eigenvaluesInc ⟨i.1, by simp⟩).trans
    (le_mul_of_one_le_right (hN.posSemidef.eigenvaluesInc_nonneg _) hlast_ge))

private noncomputable def coneEigenMatrixRaw {m : ℕ} {N : Matrix (Fin m) (Fin m) ℝ}
    (hN : N.IsHermitian) (a : Fin m → ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  let hM := isHermitian_coneLiftMatrix hN a
  let eM : Fin (Fintype.card (Fin (m + 1))) ≃ Fin (m + 1) := Fintype.equivOfCardEq (by simp)
  let v₀ := hM.eigenvectorBasis (eM 0); let s : ℝ := if 0 < v₀.ofLp 0 then 1 else -1
  Matrix.of fun r j ↦ Fin.cases (s * v₀.ofLp r)
    (fun i ↦ (hM.eigenvectorBasis (eM ⟨i.1 + 1, by rw [Fintype.card_fin]; omega⟩)).ofLp r) j

private lemma coneEigenMatrixRaw_orthogonal {m : ℕ} {N : Matrix (Fin m) (Fin m) ℝ}
    (hN : N.IsHermitian) (a : Fin m → ℝ) :
    (coneEigenMatrixRaw hN a)ᵀ * coneEigenMatrixRaw hN a = 1 := by
  set hM := isHermitian_coneLiftMatrix hN a
  set eM : Fin (Fintype.card (Fin (m + 1))) ≃ Fin (m + 1) := Fintype.equivOfCardEq (by simp)
  set v₀ := hM.eigenvectorBasis (eM 0); set s : ℝ := if 0 < v₀.ofLp 0 then 1 else -1
  have hs2 : s * s = 1 := by dsimp [s]; split_ifs <;> norm_num
  have horth := orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal
  ext j₁ j₂; rw [Matrix.mul_apply, show (∑ r, (coneEigenMatrixRaw hN a)ᵀ j₁ r *
    coneEigenMatrixRaw hN a r j₂) = (coneEigenMatrixRaw hN a).col j₁ ⬝ᵥ
      (coneEigenMatrixRaw hN a).col j₂ from rfl]
  have hc0 : (coneEigenMatrixRaw hN a).col 0 = s • v₀.ofLp := rfl
  have hci : ∀ i : Fin m, (coneEigenMatrixRaw hN a).col i.succ =
      (hM.eigenvectorBasis (eM ⟨i.1 + 1, by rw [Fintype.card_fin]; omega⟩)).ofLp := fun _ ↦ rfl
  refine Fin.cases (fun j₂ ↦ Fin.cases ?_ ?_ j₂) (fun i₁ j₂ ↦ Fin.cases ?_ ?_ j₂) j₁ j₂
  · rw [hc0, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← inner_eq_dotProduct,
      horth]; simp [hs2]
  · intro i₂; rw [hc0, hci i₂, smul_dotProduct, smul_eq_mul, ← inner_eq_dotProduct, horth]
    have hne : eM 0 ≠ eM ⟨i₂.1 + 1, by rw [Fintype.card_fin]; omega⟩ :=
      eM.injective.ne (Fin.ne_of_val_ne (by simp))
    simp [hne, (Fin.succ_ne_zero i₂).symm]
  · rw [hci i₁, hc0, dotProduct_smul, smul_eq_mul, ← inner_eq_dotProduct, horth]
    have hne : eM ⟨i₁.1 + 1, by rw [Fintype.card_fin]; omega⟩ ≠ eM 0 :=
      eM.injective.ne (Fin.ne_of_val_ne (by simp))
    simp [hne, Fin.succ_ne_zero i₁]
  · intro i₂; rw [hci i₁, hci i₂, ← inner_eq_dotProduct, horth, Matrix.one_apply]
    congr 1; exact propext ⟨fun h ↦ Fin.succ_inj.mpr (Fin.ext (by
      simpa using congrArg Fin.val (eM.injective h))),
      fun h ↦ by have := Fin.succ_inj.mp h; congr 1; exact Fin.ext (by simp [this])⟩

/-- Sign-adjusted orthogonal eigenbasis matrix `V` of `coneLiftMatrix N a`: column `0` is the
unit positive-eigenvalue eigenvector with `0 < V 0 0`, and columns `1..m` are unit eigenvectors
for the negative eigenvalues `μ_{m - 1 - i}` in descending order. -/
noncomputable def coneEigenMatrix {m : ℕ} {N : Matrix (Fin m) (Fin m) ℝ} (hN : N.PosDef)
    (a : Fin m → ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  coneEigenMatrixRaw hN.isHermitian a

/-- Defining formula for `Optimization.coneEigenMatrix`. -/
theorem coneEigenMatrix_def {m : ℕ} {N : Matrix (Fin m) (Fin m) ℝ} (hN : N.PosDef)
    (a : Fin m → ℝ) : coneEigenMatrix hN a =
      let hM := isHermitian_coneLiftMatrix hN.isHermitian a
      let eM : Fin (Fintype.card (Fin (m + 1))) ≃ Fin (m + 1) :=
        Fintype.equivOfCardEq (Fintype.card_fin _)
      let v₀ := hM.eigenvectorBasis (eM 0); let s : ℝ := if 0 < v₀.ofLp 0 then 1 else -1
      Matrix.of fun r j ↦ Fin.cases (s * v₀.ofLp r) (fun i ↦ (hM.eigenvectorBasis
        (eM ⟨i.1 + 1, by rw [Fintype.card_fin]; omega⟩)).ofLp r) j := by rfl

/-- `coneEigenMatrix hN a` is orthogonal: `Vᵀ * V = 1`. -/
theorem coneEigenMatrix_orthogonal {m : ℕ} {N : Matrix (Fin m) (Fin m) ℝ} (hN : N.PosDef)
    (a : Fin m → ℝ) : (coneEigenMatrix hN a)ᵀ * coneEigenMatrix hN a = 1 :=
  coneEigenMatrixRaw_orthogonal hN.isHermitian a

/-- The top-left entry of `coneEigenMatrix hN a` is strictly positive. -/
theorem coneEigenMatrix_zero_zero_pos {m : ℕ} {N : Matrix (Fin m) (Fin m) ℝ} (hN : N.PosDef)
    (a : Fin m → ℝ) : 0 < coneEigenMatrix hN a 0 0 := by
  set hM := isHermitian_coneLiftMatrix hN.isHermitian a
  set eM : Fin (Fintype.card (Fin (m + 1))) ≃ Fin (m + 1) := Fintype.equivOfCardEq (by simp)
  set v₀ := hM.eigenvectorBasis (eM 0)
  have hnorm : v₀.ofLp ⬝ᵥ v₀.ofLp = 1 := by
    rw [← norm_toLp_sq, show WithLp.toLp 2 v₀.ofLp = v₀ from rfl,
      hM.eigenvectorBasis.norm_eq_one (eM 0), one_pow]
  have heig : hM.eigenvalues (eM 0) =
      hM.eigenvaluesInc ⟨m, by rw [Fintype.card_fin]; omega⟩ := by
    rw [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues,
      eM.symm_apply_apply]; congr 1; exact Fin.ext (by simp [Fin.val_rev])
  have hmul : coneLiftMatrix N a *ᵥ v₀.ofLp =
      hM.eigenvaluesInc ⟨m, by rw [Fintype.card_fin]; omega⟩ • v₀.ofLp := by
    rw [← heig]; exact hM.mulVec_eigenvectorBasis (eM 0)
  have hv0_ne : v₀.ofLp 0 ≠ 0 := fun hv0 ↦ by
    have hrow0 : (coneLiftMatrix N a *ᵥ v₀.ofLp) 0 = v₀.ofLp 0 + a ⬝ᵥ Fin.tail v₀.ofLp := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; rfl
    have hquad0 : v₀.ofLp 0 + a ⬝ᵥ Fin.tail v₀.ofLp = 0 := by
      rw [← hrow0, hmul, Pi.smul_apply, smul_eq_mul, hv0, mul_zero]
    have hdot := dotProduct_coneLiftMatrix_mulVec N a v₀.ofLp
    rw [hmul, dotProduct_smul, smul_eq_mul, hnorm, mul_one, hquad0, zero_pow (by norm_num),
      zero_sub] at hdot
    have hnn : 0 ≤ Fin.tail v₀.ofLp ⬝ᵥ (N *ᵥ Fin.tail v₀.ofLp) := by
      simpa using hN.posSemidef.dotProduct_mulVec_nonneg (Fin.tail v₀.ofLp)
    linarith only [hdot, one_le_coneLiftMatrix_eigenvaluesInc_last hN.isHermitian a, hnn]
  change 0 < (if 0 < v₀.ofLp 0 then (1 : ℝ) else -1) * v₀.ofLp 0
  rcases lt_or_gt_of_ne hv0_ne with hneg | hpos
  · simp [not_lt.mpr hneg.le]; linarith only [hneg]
  · simp [hpos]

private lemma coneLiftMatrix_mulVec_coneEigenMatrix_col {m : ℕ} {N : Matrix (Fin m) (Fin m) ℝ}
    (hN : N.PosDef) (a : Fin m → ℝ) (q : Fin (m + 1)) :
    coneLiftMatrix N a *ᵥ (coneEigenMatrix hN a).col q =
      (Fin.cases (motive := fun _ ↦ ℝ)
        ((isHermitian_coneLiftMatrix hN.isHermitian a).eigenvaluesInc
          ⟨m, by rw [Fintype.card_fin]; omega⟩)
        (fun i ↦ (isHermitian_coneLiftMatrix hN.isHermitian a).eigenvaluesInc
          ⟨m - 1 - i.1, by rw [Fintype.card_fin]; omega⟩) q) •
        (coneEigenMatrix hN a).col q := by
  set hM := isHermitian_coneLiftMatrix hN.isHermitian a
  set eM : Fin (Fintype.card (Fin (m + 1))) ≃ Fin (m + 1) := Fintype.equivOfCardEq (by simp)
  refine Fin.cases ?_ (fun i ↦ ?_) q
  · set v₀ := hM.eigenvectorBasis (eM 0); set s : ℝ := if 0 < v₀.ofLp 0 then 1 else -1
    have heig : hM.eigenvalues (eM 0) =
        hM.eigenvaluesInc ⟨m, by rw [Fintype.card_fin]; omega⟩ := by
      rw [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues,
        eM.symm_apply_apply]; congr 1; exact Fin.ext (by simp [Fin.val_rev])
    rw [show (coneEigenMatrix hN a).col 0 = s • v₀.ofLp from rfl, Matrix.mulVec_smul,
      hM.mulVec_eigenvectorBasis (eM 0), heig, smul_comm]; rfl
  · have heig : hM.eigenvalues (eM ⟨i.1 + 1, by rw [Fintype.card_fin]; omega⟩) =
        hM.eigenvaluesInc ⟨m - 1 - i.1, by rw [Fintype.card_fin]; omega⟩ := by
      rw [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues,
        eM.symm_apply_apply]; congr 1; exact Fin.ext (by simp [Fin.val_rev]; omega)
    rw [show (coneEigenMatrix hN a).col i.succ =
        (hM.eigenvectorBasis (eM ⟨i.1 + 1, by rw [Fintype.card_fin]; omega⟩)).ofLp from rfl,
      hM.mulVec_eigenvectorBasis, heig]; rfl

/-- **Seeger–Vidal-Núñez cone lift diagonalization**: for `N.PosDef` and `a : Fin m → ℝ`,
`{c | 0 ≤ c 0 ∧ (Fin.tail c - c 0 • a)ᵀ N⁻¹ (Fin.tail c - c 0 • a) ≤ (c 0)^2}`
is contained in `ellipsoidalCone (Matrix.diagonal (fun i ↦ λ_i(N))) (coneEigenMatrix hN a)`. -/
theorem cone_lift_subset_ellipsoidalCone {m : ℕ} {N : Matrix (Fin m) (Fin m) ℝ} (hN : N.PosDef)
    (a : Fin m → ℝ) :
    {c : EuclideanSpace ℝ (Fin (m + 1)) |
        0 ≤ c 0 ∧
          (Fin.tail c.ofLp - c 0 • a) ⬝ᵥ (N⁻¹ *ᵥ (Fin.tail c.ofLp - c 0 • a)) ≤ (c 0) ^ 2} ⊆
      ellipsoidalCone (Matrix.diagonal fun i : Fin m ↦
        hN.isHermitian.eigenvaluesInc ⟨i.1, by simp⟩) (coneEigenMatrix hN a) := by
  set M := coneLiftMatrix N a; set hM := isHermitian_coneLiftMatrix hN.isHermitian a
  set Q := coneDualQuadMatrix N a; set V := coneEigenMatrix hN a
  have hV_orth := coneEigenMatrix_orthogonal hN a
  have hQM := coneDualQuadMatrix_mul_neg_coneLiftMatrix hN a
  set μm := hM.eigenvaluesInc ⟨m, by rw [Fintype.card_fin]; omega⟩
  have hμ_pos : 0 < μm := by
    linarith only [one_le_coneLiftMatrix_eigenvaluesInc_last hN.isHermitian a]
  have hμ_neg : ∀ i : Fin m,
      hM.eigenvaluesInc ⟨m - 1 - i.1, by rw [Fintype.card_fin]; omega⟩ < 0 := fun i ↦
    coneLiftMatrix_eigenvaluesInc_lt_zero hN a (by dsimp; omega)
  have hlamN_pos := eigenvaluesInc_pos_of_posDef hN
  let dM : Fin (m + 1) → ℝ := Fin.cases μm
    fun i ↦ hM.eigenvaluesInc ⟨m - 1 - i.1, by rw [Fintype.card_fin]; omega⟩
  let dQ : Fin (m + 1) → ℝ := Fin.cases (-μm⁻¹)
    fun i ↦ -(hM.eigenvaluesInc ⟨m - 1 - i.1, by rw [Fintype.card_fin]; omega⟩)⁻¹
  have hd_ne : ∀ q, dM q ≠ 0 := Fin.cases hμ_pos.ne' fun i ↦ (hμ_neg i).ne
  have hQ_col' : ∀ q, Q *ᵥ V.col q = dQ q • V.col q := fun q ↦ by
    have hdq : dQ q = -(dM q)⁻¹ := Fin.cases rfl (fun _ ↦ rfl) q
    have h1 : (-M) *ᵥ (dQ q • V.col q) = V.col q := by
      rw [hdq, Matrix.mulVec_smul, Matrix.neg_mulVec,
        coneLiftMatrix_mulVec_coneEigenMatrix_col hN a q, smul_neg, neg_smul, neg_neg, smul_smul,
        inv_mul_cancel₀ (hd_ne q), one_smul]
    calc Q *ᵥ V.col q = Q *ᵥ ((-M) *ᵥ (dQ q • V.col q)) := by rw [h1]
      _ = (Q * (-M)) *ᵥ (dQ q • V.col q) := by rw [Matrix.mulVec_mulVec]
      _ = dQ q • V.col q := by rw [hQM, Matrix.one_mulVec]
  have hQ_diag : Vᵀ * Q * V = Matrix.diagonal dQ := by
    have hQV : Q * V = V * Matrix.diagonal dQ := by
      ext r q; change (Q *ᵥ V.col q) r = _
      rw [hQ_col' q, Matrix.mul_diagonal, Pi.smul_apply, smul_eq_mul, mul_comm]; rfl
    rw [Matrix.mul_assoc, hQV, ← Matrix.mul_assoc, hV_orth, Matrix.one_mul]
  have hQ_quad : ∀ x : Fin (m + 1) → ℝ, x ⬝ᵥ (Q *ᵥ x) = -μm⁻¹ * ((Vᵀ *ᵥ x) 0) ^ 2 +
      ∑ i : Fin m, (-(hM.eigenvaluesInc ⟨m - 1 - i.1, by rw [Fintype.card_fin]; omega⟩))⁻¹ *
        ((Vᵀ *ᵥ x) i.succ) ^ 2 := fun x ↦ by
    set y := Vᵀ *ᵥ x
    have h1 : x ⬝ᵥ (Q *ᵥ x) = y ⬝ᵥ ((Vᵀ * Q * V) *ᵥ y) := by
      conv_lhs => rw [(mulVec_mulVec_transpose_one hV_orth x).symm]
      have hT := dotProduct_transpose_mulVec Vᵀ y (Q *ᵥ (V *ᵥ y))
      rw [Matrix.transpose_transpose] at hT; rw [hT, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [h1, hQ_diag, dotProduct, Fin.sum_univ_succ]
    simp only [Matrix.mulVec_diagonal, dQ, Fin.cases_zero, Fin.cases_succ, neg_inv]
    exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have h_in_K1 : ∀ x : Fin (m + 1) → ℝ, 0 ≤ x 0 →
      (Fin.tail x - x 0 • a) ⬝ᵥ (N⁻¹ *ᵥ (Fin.tail x - x 0 • a)) ≤ (x 0) ^ 2 →
      0 ≤ (Vᵀ *ᵥ x) 0 := by
    intro x hx0 hxq; set v0 := V.col 0; set u0 := Fin.tail v0 - v0 0 • a
    set u := Fin.tail x - x 0 • a
    have hv0_Q : v0 ⬝ᵥ (Q *ᵥ v0) ≤ 0 := by
      have hvv : v0 ⬝ᵥ v0 = 1 := by
        simpa [v0, Matrix.mul_apply, dotProduct] using congrFun (congrFun hV_orth 0) 0
      rw [hQ_col' 0, dotProduct_smul, smul_eq_mul, hvv, mul_one]
      exact neg_nonpos.mpr (inv_nonneg.mpr hμ_pos.le)
    have hcs : (u0 ⬝ᵥ (N⁻¹ *ᵥ u)) ^ 2 ≤ (u0 ⬝ᵥ (N⁻¹ *ᵥ u0)) * (u ⬝ᵥ (N⁻¹ *ᵥ u)) := by
      simpa [star_trivial, sq] using hN.inv.star_dotProduct_mulVec_mul_le u0 u
    have hv0_pos : 0 ≤ v0 0 := (coneEigenMatrix_zero_zero_pos hN a).le
    have hcross : u0 ⬝ᵥ (N⁻¹ *ᵥ u) ≤ v0 0 * x 0 := by
      nlinarith [hcs, mul_le_mul (show u0 ⬝ᵥ (N⁻¹ *ᵥ u0) ≤ (v0 0) ^ 2 by
        linarith only [hv0_Q, dotProduct_coneDualQuadMatrix_mulVec hN a v0]) hxq
        (hN.inv.posSemidef.dotProduct_mulVec_nonneg u) (sq_nonneg _), mul_nonneg hv0_pos hx0]
    have hbilin : v0 ⬝ᵥ (Q *ᵥ x) = -μm⁻¹ * (Vᵀ *ᵥ x) 0 := by
      rw [← dotProduct_mulVec_comm_hermitian (isHermitian_coneDualQuadMatrix hN a) v0 x,
        hQ_col' 0, smul_dotProduct, smul_eq_mul]; rfl
    rw [bilin_coneDualQuadMatrix hN a v0 x] at hbilin
    nlinarith [inv_pos.mpr hμ_pos, show -μm⁻¹ * (Vᵀ *ᵥ x) 0 ≤ 0 by linarith only [hbilin, hcross]]
  intro c ⟨hc0, hcq⟩; set y := Vᵀ *ᵥ c.ofLp
  rw [mem_ellipsoidalCone_iff, diagonal_inv_of_ne_zero (fun i ↦ (hlamN_pos i).ne')]
  refine ⟨h_in_K1 c.ofLp hc0 hcq, ?_⟩
  have hc_Q : c.ofLp ⬝ᵥ (Q *ᵥ c.ofLp) ≤ 0 := by
    rw [dotProduct_coneDualQuadMatrix_mulVec hN a c.ofLp]; exact sub_nonpos.mpr hcq
  have hsum_le : ∑ i : Fin m, (μm / (-(hM.eigenvaluesInc
      ⟨m - 1 - i.1, by rw [Fintype.card_fin]; omega⟩))) * (y i.succ) ^ 2 ≤ (y 0) ^ 2 := by
    have hmul : μm * (c.ofLp ⬝ᵥ (Q *ᵥ c.ofLp)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hμ_pos.le hc_Q
    rw [hQ_quad c.ofLp, mul_add, Finset.mul_sum, show μm * (-μm⁻¹ * (y 0) ^ 2) = -(y 0) ^ 2 by
      field_simp [hμ_pos.ne']] at hmul
    have heach : ∑ i : Fin m, μm * ((-(hM.eigenvaluesInc
        ⟨m - 1 - i.1, by rw [Fintype.card_fin]; omega⟩))⁻¹ * (y i.succ) ^ 2) =
        ∑ i : Fin m, (μm / (-(hM.eigenvaluesInc
          ⟨m - 1 - i.1, by rw [Fintype.card_fin]; omega⟩))) * (y i.succ) ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith only [hmul, heach]
  have hbound : ∑ i : Fin m, (hN.isHermitian.eigenvaluesInc ⟨i.1, by simp⟩)⁻¹ * (y i.succ) ^ 2 ≤
      ∑ i : Fin m, (μm / (-(hM.eigenvaluesInc ⟨m - 1 - i.1, by rw [Fintype.card_fin]; omega⟩))) *
        (y i.succ) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← one_div, div_le_div_iff₀ (hlamN_pos i) (neg_pos.mpr (hμ_neg i))]
    have hmul := (div_le_iff₀ hμ_pos).mp (neg_coneLiftMatrix_eigenvaluesInc_div_le hN a i)
    linarith only [hmul]
  rw [dotProduct_diagonal_self]; exact hbound.trans hsum_le

end ConeLift

/-! ### 2. Ellipsoidal Cone Update API -/

section EllipsoidalConeUpdate

/-- Projected half-space normal `Fin.tail (Uᵀ *ᵥ δ.ofLp)` in the rotated cone slice. -/
noncomputable def ellipsoidalConeUpdateDir {m : ℕ} (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (δ : EuclideanSpace ℝ (Fin (m + 1))) : Fin m → ℝ := Fin.tail (Uᵀ *ᵥ δ.ofLp)

/-- Defining formula for `Optimization.ellipsoidalConeUpdateDir`. -/
theorem ellipsoidalConeUpdateDir_def {m : ℕ} (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (δ : EuclideanSpace ℝ (Fin (m + 1))) :
    ellipsoidalConeUpdateDir U δ = Fin.tail (Uᵀ *ᵥ δ.ofLp) := by rfl

/-- Dimensionless slice cut depth `-η / √(uᵀ diag(w) u)` for `u = Fin.tail (Uᵀ *ᵥ δ.ofLp)`. -/
noncomputable def ellipsoidalConeUpdateDepth {m : ℕ} (w : Fin m → ℝ)
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (δ : EuclideanSpace ℝ (Fin (m + 1))) (η : ℝ) : ℝ :=
  -η / Real.sqrt (ellipsoidalConeUpdateDir U δ ⬝ᵥ
    (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ))

/-- Defining formula for `Optimization.ellipsoidalConeUpdateDepth`. -/
theorem ellipsoidalConeUpdateDepth_def {m : ℕ} (w : Fin m → ℝ)
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (δ : EuclideanSpace ℝ (Fin (m + 1))) (η : ℝ) :
    ellipsoidalConeUpdateDepth w U δ η = -η / Real.sqrt (ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ)) := by rfl

/-- Updated slice center `ellipsoidCutCenter m (Matrix.diagonal w) u β`. -/
noncomputable def ellipsoidalConeUpdateCenter (m : ℕ) (w : Fin m → ℝ)
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (δ : EuclideanSpace ℝ (Fin (m + 1)))
    (η : ℝ) : Fin m → ℝ :=
  ellipsoidCutCenter m (Matrix.diagonal w) (ellipsoidalConeUpdateDir U δ)
    (ellipsoidalConeUpdateDepth w U δ η)

/-- Defining formula for `Optimization.ellipsoidalConeUpdateCenter`. -/
theorem ellipsoidalConeUpdateCenter_def (m : ℕ) (w : Fin m → ℝ)
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (δ : EuclideanSpace ℝ (Fin (m + 1))) (η : ℝ) :
    ellipsoidalConeUpdateCenter m w U δ η = ellipsoidCutCenter m (Matrix.diagonal w)
      (ellipsoidalConeUpdateDir U δ) (ellipsoidalConeUpdateDepth w U δ η) := by rfl

/-- Updated slice ellipsoid matrix `ellipsoidCutMatrix m (Matrix.diagonal w) u β`. -/
noncomputable def ellipsoidalConeUpdateMatrix (m : ℕ) (w : Fin m → ℝ)
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (δ : EuclideanSpace ℝ (Fin (m + 1)))
    (η : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  ellipsoidCutMatrix m (Matrix.diagonal w) (ellipsoidalConeUpdateDir U δ)
    (ellipsoidalConeUpdateDepth w U δ η)

/-- Defining formula for `Optimization.ellipsoidalConeUpdateMatrix`. -/
theorem ellipsoidalConeUpdateMatrix_def (m : ℕ) (w : Fin m → ℝ)
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (δ : EuclideanSpace ℝ (Fin (m + 1))) (η : ℝ) :
    ellipsoidalConeUpdateMatrix m w U δ η = ellipsoidCutMatrix m (Matrix.diagonal w)
      (ellipsoidalConeUpdateDir U δ) (ellipsoidalConeUpdateDepth w U δ η) := by rfl

/-- `ellipsoidalConeUpdateMatrix m w U δ η` is Hermitian. -/
theorem isHermitian_ellipsoidalConeUpdateMatrix (m : ℕ) (w : Fin m → ℝ)
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (δ : EuclideanSpace ℝ (Fin (m + 1))) (η : ℝ) :
    (ellipsoidalConeUpdateMatrix m w U δ η).IsHermitian :=
  isHermitian_ellipsoidCutMatrix (Matrix.isHermitian_diagonal w) _ _

private lemma depth_bounds_of_lt {m : ℕ} {w : Fin m → ℝ}
    {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {δ : EuclideanSpace ℝ (Fin (m + 1))} {η : ℝ}
    (hη0 : 0 ≤ η) (hq_pos : 0 < ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ))
    (hη_lt : η < Real.sqrt (ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ)) / m) :
    -(1 : ℝ) / m < ellipsoidalConeUpdateDepth w U δ η ∧
      ellipsoidalConeUpdateDepth w U δ η ≤ 0 ∧ ellipsoidalConeUpdateDepth w U δ η < 1 := by
  set r := Real.sqrt (ellipsoidalConeUpdateDir U δ ⬝ᵥ
    (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ))
  have hr : 0 < r := Real.sqrt_pos.mpr hq_pos
  have hβ_le : ellipsoidalConeUpdateDepth w U δ η ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη0) hr.le
  refine ⟨?_, hβ_le, hβ_le.trans_lt zero_lt_one⟩
  rw [ellipsoidalConeUpdateDepth_def, lt_div_iff₀ hr, show -(1 : ℝ) / m * r = -(r / m) by ring]
  linarith only [hη_lt]

private lemma depth_bounds_of_shallow {m : ℕ} (hm : 1 ≤ m) {w : Fin m → ℝ}
    {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {δ : EuclideanSpace ℝ (Fin (m + 1))} {η : ℝ}
    (hη0 : 0 ≤ η) (hq_pos : 0 < ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ))
    (hη_le : η ≤ Real.sqrt (ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ)) / (2 * m)) :
    -(1 : ℝ) / (2 * m) ≤ ellipsoidalConeUpdateDepth w U δ η ∧
      -(1 : ℝ) / m < ellipsoidalConeUpdateDepth w U δ η ∧
      ellipsoidalConeUpdateDepth w U δ η ≤ 0 := by
  set r := Real.sqrt (ellipsoidalConeUpdateDir U δ ⬝ᵥ
    (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ))
  have hr : 0 < r := Real.sqrt_pos.mpr hq_pos; have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hβ_ge : -(1 : ℝ) / (2 * m) ≤ ellipsoidalConeUpdateDepth w U δ η := by
    rw [ellipsoidalConeUpdateDepth_def, le_div_iff₀ hr,
      show -(1 : ℝ) / (2 * m) * r = -(r / (2 * m)) by ring]; linarith only [hη_le]
  have hlt : -(1 : ℝ) / m < -(1 : ℝ) / (2 * m) := by
    rw [neg_div, neg_div, neg_lt_neg_iff]
    exact div_lt_div_of_pos_left one_pos (by linarith only [hm0]) (by linarith only [hm0])
  exact ⟨hβ_ge, hlt.trans_le hβ_ge, div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη0) hr.le⟩

/-- The dimensionless cut depth lies in `(-1 / m, 1)` whenever `-√q < η < √q / m` for
`q = uᵀ diag(w) u > 0` (covering both deep cuts `η < 0` and shallow cuts `0 ≤ η`). -/
theorem ellipsoidalConeUpdateDepth_bounds {m : ℕ} {w : Fin m → ℝ}
    {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {δ : EuclideanSpace ℝ (Fin (m + 1))} {η : ℝ}
    (hq_pos : 0 < ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ))
    (hη_gt : -Real.sqrt (ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ)) < η)
    (hη_lt : η < Real.sqrt (ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ)) / m) :
    -(1 : ℝ) / m < ellipsoidalConeUpdateDepth w U δ η ∧
      ellipsoidalConeUpdateDepth w U δ η < 1 := by
  set r := Real.sqrt (ellipsoidalConeUpdateDir U δ ⬝ᵥ
    (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ))
  have hr : 0 < r := Real.sqrt_pos.mpr hq_pos
  refine ⟨?_, ?_⟩
  · rw [ellipsoidalConeUpdateDepth_def, lt_div_iff₀ hr,
      show -(1 : ℝ) / m * r = -(r / m) by ring]
    linarith only [hη_lt]
  · rw [ellipsoidalConeUpdateDepth_def, div_lt_iff₀ hr, one_mul]
    linarith only [hη_gt]

/-- When `1 ≤ m`, `w > 0`, `0 < uᵀ diag(w) u`, and `-1 / m < β < 1` for
`β = ellipsoidalConeUpdateDepth w U δ η`, `ellipsoidalConeUpdateMatrix m w U δ η` is positive
definite. -/
theorem posDef_ellipsoidalConeUpdateMatrix_of_depth {m : ℕ} (hm : 1 ≤ m) {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {δ : EuclideanSpace ℝ (Fin (m + 1))} {η : ℝ}
    (hq_pos : 0 < ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ))
    (hβ1 : -(1 : ℝ) / m < ellipsoidalConeUpdateDepth w U δ η)
    (hβ2 : ellipsoidalConeUpdateDepth w U δ η < 1) :
    (ellipsoidalConeUpdateMatrix m w U δ η).PosDef :=
  posDef_ellipsoidCutMatrix hm (Matrix.PosDef.diagonal hw) hq_pos hβ1 hβ2

/-- When `1 ≤ m`, `w > 0`, `0 < uᵀ diag(w) u`, and `-√q < η < √q / m` (covering both deep
cuts `η < 0` and shallow cuts `0 ≤ η`), `ellipsoidalConeUpdateMatrix m w U δ η` is positive
definite. -/
theorem posDef_ellipsoidalConeUpdateMatrix_of_Ioo {m : ℕ} (hm : 1 ≤ m) {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {δ : EuclideanSpace ℝ (Fin (m + 1))} {η : ℝ}
    (hq_pos : 0 < ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ))
    (hη_gt : -Real.sqrt (ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ)) < η)
    (hη_lt : η < Real.sqrt (ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ)) / m) :
    (ellipsoidalConeUpdateMatrix m w U δ η).PosDef :=
  let ⟨hβ1, hβ2⟩ := ellipsoidalConeUpdateDepth_bounds hq_pos hη_gt hη_lt
  posDef_ellipsoidalConeUpdateMatrix_of_depth hm hw hq_pos hβ1 hβ2

/-- When `1 ≤ m`, `w > 0`, `0 < uᵀ diag(w) u`, and `0 ≤ η < √q / m`,
`ellipsoidalConeUpdateMatrix m w U δ η` is positive definite. -/
theorem posDef_ellipsoidalConeUpdateMatrix {m : ℕ} (hm : 1 ≤ m) {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {δ : EuclideanSpace ℝ (Fin (m + 1))} {η : ℝ} (hη0 : 0 ≤ η)
    (hq_pos : 0 < ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ))
    (hη_lt : η < Real.sqrt (ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ)) / m) :
    (ellipsoidalConeUpdateMatrix m w U δ η).PosDef :=
  let ⟨hβ1, _, hβ2⟩ := depth_bounds_of_lt hη0 hq_pos hη_lt
  posDef_ellipsoidalConeUpdateMatrix_of_depth hm hw hq_pos hβ1 hβ2

/-- Ascending eigenvalues of `ellipsoidalConeUpdateMatrix m w U δ η`. -/
noncomputable def ellipsoidalConeUpdateWeights (m : ℕ) (w : Fin m → ℝ)
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (δ : EuclideanSpace ℝ (Fin (m + 1))) (η : ℝ)
    (i : Fin m) : ℝ :=
  (isHermitian_ellipsoidalConeUpdateMatrix m w U δ η).eigenvaluesInc ⟨i.1, by simp⟩

/-- Defining formula for `Optimization.ellipsoidalConeUpdateWeights`. -/
theorem ellipsoidalConeUpdateWeights_def (m : ℕ) (w : Fin m → ℝ)
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (δ : EuclideanSpace ℝ (Fin (m + 1))) (η : ℝ)
    (i : Fin m) : ellipsoidalConeUpdateWeights m w U δ η i =
      (isHermitian_ellipsoidalConeUpdateMatrix m w U δ η).eigenvaluesInc ⟨i.1, by simp⟩ := by rfl

/-- Updated orthonormal basis `U * V` combining `U` with the Seeger–Vidal-Núñez eigenbasis `V`. -/
noncomputable def ellipsoidalConeUpdateBasis (m : ℕ) (w : Fin m → ℝ)
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (δ : EuclideanSpace ℝ (Fin (m + 1)))
    (η : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  U * coneEigenMatrixRaw (isHermitian_ellipsoidalConeUpdateMatrix m w U δ η)
    (ellipsoidalConeUpdateCenter m w U δ η)

/-- Defining formula for `Optimization.ellipsoidalConeUpdateBasis`. -/
theorem ellipsoidalConeUpdateBasis_def (m : ℕ) (w : Fin m → ℝ)
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (δ : EuclideanSpace ℝ (Fin (m + 1))) (η : ℝ) :
    ellipsoidalConeUpdateBasis m w U δ η = U *
      let hM := isHermitian_coneLiftMatrix (isHermitian_ellipsoidalConeUpdateMatrix m w U δ η)
        (ellipsoidalConeUpdateCenter m w U δ η)
      let eM : Fin (Fintype.card (Fin (m + 1))) ≃ Fin (m + 1) :=
        Fintype.equivOfCardEq (Fintype.card_fin _)
      let v₀ := hM.eigenvectorBasis (eM 0); let s : ℝ := if 0 < v₀.ofLp 0 then 1 else -1
      Matrix.of fun r j ↦ Fin.cases (s * v₀.ofLp r) (fun i ↦ (hM.eigenvectorBasis
        (eM ⟨i.1 + 1, by rw [Fintype.card_fin]; omega⟩)).ofLp r) j := by rfl

/-- Factorization `ellipsoidalConeUpdateBasis = U * coneEigenMatrix hN a`. -/
theorem ellipsoidalConeUpdateBasis_eq {m : ℕ} {w : Fin m → ℝ}
    {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {δ : EuclideanSpace ℝ (Fin (m + 1))} {η : ℝ}
    (hN : (ellipsoidalConeUpdateMatrix m w U δ η).PosDef) :
    ellipsoidalConeUpdateBasis m w U δ η =
      U * coneEigenMatrix hN (ellipsoidalConeUpdateCenter m w U δ η) := by rfl

/-- When `Uᵀ * U = 1`, `ellipsoidalConeUpdateBasis m w U δ η` is orthogonal. -/
theorem ellipsoidalConeUpdateBasis_orthogonal (m : ℕ) (w : Fin m → ℝ)
    {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hU : Uᵀ * U = 1)
    (δ : EuclideanSpace ℝ (Fin (m + 1))) (η : ℝ) :
    (ellipsoidalConeUpdateBasis m w U δ η)ᵀ * ellipsoidalConeUpdateBasis m w U δ η = 1 := by
  rw [ellipsoidalConeUpdateBasis, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul, coneEigenMatrixRaw_orthogonal]

/-- All updated cone weights are positive under `1 ≤ m`, `w > 0`, `0 < q`, and `-1 / m < β < 1`
for `β = ellipsoidalConeUpdateDepth w U δ η`. -/
theorem ellipsoidalConeUpdateWeights_pos_of_depth {m : ℕ} (hm : 1 ≤ m) {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {δ : EuclideanSpace ℝ (Fin (m + 1))} {η : ℝ}
    (hq_pos : 0 < ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ))
    (hβ1 : -(1 : ℝ) / m < ellipsoidalConeUpdateDepth w U δ η)
    (hβ2 : ellipsoidalConeUpdateDepth w U δ η < 1) (i : Fin m) :
    0 < ellipsoidalConeUpdateWeights m w U δ η i :=
  eigenvaluesInc_pos_of_posDef
    (posDef_ellipsoidalConeUpdateMatrix_of_depth hm hw hq_pos hβ1 hβ2) i

/-- All updated cone weights are positive under `1 ≤ m`, `w > 0`, `0 < q`, `0 ≤ η < √q / m`. -/
theorem ellipsoidalConeUpdateWeights_pos {m : ℕ} (hm : 1 ≤ m) {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {δ : EuclideanSpace ℝ (Fin (m + 1))} {η : ℝ} (hη0 : 0 ≤ η)
    (hq_pos : 0 < ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ))
    (hη_lt : η < Real.sqrt (ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ)) / m) (i : Fin m) :
    0 < ellipsoidalConeUpdateWeights m w U δ η i :=
  eigenvaluesInc_pos_of_posDef (posDef_ellipsoidalConeUpdateMatrix hm hw hη0 hq_pos hη_lt) i

/-- `ellipsoidalConeUpdateWeights m w U δ η` is monotone nondecreasing in `i : Fin m`. -/
theorem ellipsoidalConeUpdateWeights_mono (m : ℕ) (w : Fin m → ℝ)
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (δ : EuclideanSpace ℝ (Fin (m + 1))) (η : ℝ) :
    Monotone (ellipsoidalConeUpdateWeights m w U δ η) := fun _ _ hij ↦
  (isHermitian_ellipsoidalConeUpdateMatrix m w U δ η).eigenvaluesInc_mono (Fin.le_def.mpr hij)

/-- **Ray-scaled ellipsoidal cone update containment**: for `1 ≤ m`, `w > 0`, orthogonal `U`,
`⟪δ, U.col 0⟫_ℝ ≤ 0`, `0 ≤ η ≤ √(uᵀ diag(w) u) / (2 * m)`, intersecting `ellipsoidalCone`
with `{c | -(η * (Uᵀ *ᵥ c.ofLp) 0) ≤ ⟪δ, c⟫_ℝ}` is contained in the updated ellipsoidal cone. -/
theorem subset_ellipsoidalConeUpdate_of_scaled {m : ℕ} (hm : 1 ≤ m) {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hU : Uᵀ * U = 1)
    {δ : EuclideanSpace ℝ (Fin (m + 1))} (hδ_orth : ⟪δ, WithLp.toLp 2 (U.col 0)⟫_ℝ ≤ 0)
    {η : ℝ} (hη0 : 0 ≤ η) (hq_pos : 0 < ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ))
    (hη_le : η ≤ Real.sqrt (ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ)) / (2 * m)) :
    ellipsoidalCone (Matrix.diagonal w) U ∩ {c | -(η * (Uᵀ *ᵥ c.ofLp) 0) ≤ ⟪δ, c⟫_ℝ} ⊆
      ellipsoidalCone (Matrix.diagonal (ellipsoidalConeUpdateWeights m w U δ η))
        (ellipsoidalConeUpdateBasis m w U δ η) := by
  obtain ⟨_, hβ1, hβ2⟩ := depth_bounds_of_shallow hm hη0 hq_pos hη_le
  have hβ_lt := hβ2.trans_lt zero_lt_one
  set a := ellipsoidalConeUpdateCenter m w U δ η
  set N := ellipsoidalConeUpdateMatrix m w U δ η
  have hN : N.PosDef := posDef_ellipsoidCutMatrix hm (Matrix.PosDef.diagonal hw) hq_pos hβ1 hβ_lt
  intro c ⟨hc, hhalf⟩; set y := Uᵀ *ᵥ c.ofLp
  have hc' : WithLp.toLp 2 y ∈ stdEllipsoidalCone (Matrix.diagonal w) :=
    mem_stdEllipsoidalCone_iff.mpr (mem_ellipsoidalCone_iff.mp hc)
  by_cases hy0 : y 0 = 0
  · have hc_zero : c = 0 := pointed_ellipsoidalCone (Matrix.PosDef.diagonal hw) hU hc (by
      rw [mem_ellipsoidalCone_iff]
      have hneg : Uᵀ *ᵥ (-c).ofLp = -y := by ext i; simp [y, Matrix.mulVec_neg]
      rw [hneg, show (-y) 0 = 0 by simp [hy0], show Fin.tail (-y) = -Fin.tail y from rfl,
        Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
      exact ⟨le_rfl, by simpa [hy0] using (mem_stdEllipsoidalCone_iff.mp hc').2⟩)
    rw [hc_zero]; exact zero_mem_ellipsoidalCone _ _
  · have hy0_pos : 0 < y 0 := lt_of_le_of_ne (mem_stdEllipsoidalCone_iff.mp hc').1 (Ne.symm hy0)
    have htail_ge : -(η * y 0) ≤ ellipsoidalConeUpdateDir U δ ⬝ᵥ Fin.tail y := by
      have hz0 : (Uᵀ *ᵥ δ.ofLp) 0 ≤ 0 := by simpa [← inner_toLp_col_zero U δ] using hδ_orth
      have hinner : ⟪δ, c⟫_ℝ =
          (Uᵀ *ᵥ δ.ofLp) 0 * y 0 + ellipsoidalConeUpdateDir U δ ⬝ᵥ Fin.tail y :=
        inner_eq_zero_add_tail hU δ c
      linarith only [show -(η * y 0) ≤ ⟪δ, c⟫_ℝ from hhalf, hinner,
        mul_nonpos_of_nonpos_of_nonneg hz0 hy0_pos.le]
    have hcut : ellipsoidalConeUpdateDepth w U δ η * Real.sqrt (ellipsoidalConeUpdateDir U δ ⬝ᵥ
          (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ)) ≤
        ellipsoidalConeUpdateDir U δ ⬝ᵥ ((y 0)⁻¹ • Fin.tail y) := by
      rw [ellipsoidalConeUpdateDepth_def, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hq_pos).ne',
        dotProduct_smul, smul_eq_mul]
      have hid : (y 0)⁻¹ * -(η * y 0) = -η := by field_simp [hy0_pos.ne']
      linarith only [mul_le_mul_of_nonneg_left htail_ge (inv_nonneg.mpr hy0_pos.le), hid]
    have hslice : ((y 0)⁻¹ • Fin.tail y - a) ⬝ᵥ (N⁻¹ *ᵥ ((y 0)⁻¹ • Fin.tail y - a)) ≤ 1 :=
      subset_ellipsoidSlice_cut hm (Matrix.PosDef.diagonal hw) hq_pos hβ1 hβ_lt
        (tail_div_mem_ellipsoidSlice_of_mem_stdEllipsoidalCone hc' hy0_pos) hcut
    have hscaled : (Fin.tail y - y 0 • a) ⬝ᵥ (N⁻¹ *ᵥ (Fin.tail y - y 0 • a)) ≤ (y 0) ^ 2 := by
      rw [show Fin.tail y - y 0 • a = y 0 • ((y 0)⁻¹ • Fin.tail y - a) by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hy0_pos.ne', one_smul], Matrix.mulVec_smul,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; nlinarith [sq_nonneg (y 0)]
    let yVec : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 y
    have hmem_lift : yVec ∈ {x : EuclideanSpace ℝ (Fin (m + 1)) |
        0 ≤ x 0 ∧ (Fin.tail x.ofLp - x 0 • a) ⬝ᵥ (N⁻¹ *ᵥ (Fin.tail x.ofLp - x 0 • a)) ≤
          (x 0) ^ 2} := ⟨hy0_pos.le, by simpa [yVec] using hscaled⟩
    have hcone : yVec ∈ ellipsoidalCone (Matrix.diagonal fun i : Fin m ↦
        hN.isHermitian.eigenvaluesInc ⟨i.1, by simp⟩) (coneEigenMatrix hN a) :=
      cone_lift_subset_ellipsoidalCone hN a hmem_lift
    rw [mem_ellipsoidalCone_iff] at hcone ⊢
    have hbasis : (ellipsoidalConeUpdateBasis m w U δ η)ᵀ *ᵥ c.ofLp =
        (coneEigenMatrix hN a)ᵀ *ᵥ y := by
      rw [ellipsoidalConeUpdateBasis_eq hN, Matrix.transpose_mul, Matrix.mulVec_mulVec]
    have hw_eq : ellipsoidalConeUpdateWeights m w U δ η = fun i : Fin m ↦
        hN.isHermitian.eigenvaluesInc ⟨i.1, by simp⟩ := rfl
    rw [hbasis, hw_eq]; exact hcone

/-- **Central-cut ellipsoidal cone update containment** (`η = 0`). -/
theorem subset_ellipsoidalConeUpdate_zero {m : ℕ} (hm : 1 ≤ m) {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hU : Uᵀ * U = 1)
    {δ : EuclideanSpace ℝ (Fin (m + 1))} (hδ_orth : ⟪δ, WithLp.toLp 2 (U.col 0)⟫_ℝ ≤ 0)
    (hq_pos : 0 < ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ)) :
    ellipsoidalCone (Matrix.diagonal w) U ∩ {c | 0 ≤ ⟪δ, c⟫_ℝ} ⊆
      ellipsoidalCone (Matrix.diagonal (ellipsoidalConeUpdateWeights m w U δ 0))
        (ellipsoidalConeUpdateBasis m w U δ 0) := by
  simpa using subset_ellipsoidalConeUpdate_of_scaled hm hw hU hδ_orth le_rfl hq_pos (by positivity)

private lemma prod_eigenvaluesInc_eq_det {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) : ∏ i : Fin m, hA.eigenvaluesInc ⟨i.1, by simp⟩ = A.det := by
  let τ : Fin m ≃ Fin (Fintype.card (Fin m)) := finCongr (Fintype.card_fin m).symm
  let e : Fin (Fintype.card (Fin m)) ≃ Fin m := Fintype.equivOfCardEq (Fintype.card_fin _)
  let σ : Fin m ≃ Fin m := (τ.trans Fin.revPerm).trans e
  have hprod : ∏ i : Fin m, hA.eigenvaluesInc ⟨i.1, by simp⟩ =
      ∏ i : Fin m, hA.eigenvalues (σ i) := Finset.prod_congr rfl fun i _ ↦ by
    rw [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues,
      show e.symm (σ i) = (τ i).rev from e.symm_apply_apply _]; congr 2
  rw [hprod, Equiv.prod_comp σ hA.eigenvalues]
  simpa [RCLike.ofReal_real_eq_id] using hA.det_eq_prod_eigenvalues.symm

/-- **Central-cut cone weight product contraction** (`η = 0`): `∏ w' ≤ exp(-1 / m) * ∏ w`. -/
theorem prod_ellipsoidalConeUpdateWeights_center_le {m : ℕ} (hm : 1 ≤ m) {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (δ : EuclideanSpace ℝ (Fin (m + 1))) (hq_pos : 0 < ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ)) :
    ∏ i : Fin m, ellipsoidalConeUpdateWeights m w U δ 0 i ≤
      Real.exp (-(1 : ℝ) / m) * ∏ i : Fin m, w i := by
  have hd0 : ellipsoidalConeUpdateDepth w U δ 0 = 0 := by simp [ellipsoidalConeUpdateDepth_def]
  rw [show (∏ i : Fin m, ellipsoidalConeUpdateWeights m w U δ 0 i) =
      (ellipsoidalConeUpdateMatrix m w U δ 0).det from
    prod_eigenvaluesInc_eq_det (isHermitian_ellipsoidalConeUpdateMatrix m w U δ 0),
    ellipsoidalConeUpdateMatrix_def, hd0, ← Matrix.det_diagonal]
  exact det_ellipsoidCutMatrix_center_le hm (Matrix.PosDef.diagonal hw) hq_pos

/-- **Shallow-cut cone weight product contraction**: `∏ w' ≤ exp(-1 / (20 * m)) * ∏ w`. -/
theorem prod_ellipsoidalConeUpdateWeights_shallow_le {m : ℕ} (hm : 1 ≤ m) {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (δ : EuclideanSpace ℝ (Fin (m + 1))) {η : ℝ} (hη0 : 0 ≤ η)
    (hq_pos : 0 < ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ))
    (hη_le : η ≤ Real.sqrt (ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ)) / (2 * m)) :
    ∏ i : Fin m, ellipsoidalConeUpdateWeights m w U δ η i ≤
      Real.exp (-(1 : ℝ) / (20 * m)) * ∏ i : Fin m, w i := by
  obtain ⟨hβ1, _, hβ2⟩ := depth_bounds_of_shallow hm hη0 hq_pos hη_le
  rw [show (∏ i : Fin m, ellipsoidalConeUpdateWeights m w U δ η i) =
      (ellipsoidalConeUpdateMatrix m w U δ η).det from
    prod_eigenvaluesInc_eq_det (isHermitian_ellipsoidalConeUpdateMatrix m w U δ η),
    ellipsoidalConeUpdateMatrix_def, ← Matrix.det_diagonal]
  exact det_ellipsoidCutMatrix_shallow_le hm (Matrix.PosDef.diagonal hw) hq_pos hβ1 hβ2

/-- **Worst-case smallest updated cone weight**: `(m / (m + 1)) ^ 2 * λ_min(w) ≤ w_next 0`. -/
theorem ellipsoidalConeUpdateWeights_zero_ge_mul {m : ℕ} (hm : 1 ≤ m) {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (δ : EuclideanSpace ℝ (Fin (m + 1))) {η : ℝ} (hη0 : 0 ≤ η)
    (hq_pos : 0 < ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ))
    (hη_lt : η < Real.sqrt (ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ)) / m) :
    ((m : ℝ) / ((m : ℝ) + 1)) ^ 2 *
        (Matrix.isHermitian_diagonal w).eigenvaluesInc
          ⟨0, by rw [Fintype.card_fin]; exact hm⟩ ≤
      ellipsoidalConeUpdateWeights m w U δ η ⟨0, hm⟩ :=
  let ⟨hβ1, hβ2, _⟩ := depth_bounds_of_lt hη0 hq_pos hη_lt
  eigenvaluesInc_zero_ellipsoidCutMatrix_ge_mul hm (Matrix.PosDef.diagonal hw) hq_pos hβ1 hβ2

/-- **Cohen–Lobel–Paes Leme smallest-weight preservation for cone updates**. -/
theorem ellipsoidalConeUpdateWeights_zero_ge_of_small {m : ℕ} (hm : 2 ≤ m) {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (δ : EuclideanSpace ℝ (Fin (m + 1))) {ε η : ℝ} (hε : 0 < ε)
    (hu : ‖WithLp.toLp 2 (ellipsoidalConeUpdateDir U δ)‖ ≤ 1)
    (hq_gt : ε ^ 2 < ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ)) (hη0 : 0 ≤ η)
    (hη_le : η ≤ Real.sqrt (ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ)) / (2 * m))
    (hmin : (Matrix.isHermitian_diagonal w).eigenvaluesInc
      ⟨0, by rw [Fintype.card_fin]; omega⟩ ≤ (ε / (10 * m)) ^ 2) :
    (Matrix.isHermitian_diagonal w).eigenvaluesInc ⟨0, by rw [Fintype.card_fin]; omega⟩ ≤
      ellipsoidalConeUpdateWeights m w U δ η ⟨0, by omega⟩ :=
  let hq_pos := lt_trans (sq_pos_of_pos hε) hq_gt
  let ⟨hβ1, _, hβ2⟩ := depth_bounds_of_shallow (by omega) hη0 hq_pos hη_le
  eigenvaluesInc_zero_ellipsoidCutMatrix_ge_of_diag_small hm hw hu hε hq_gt hβ1 hβ2 hmin

/-- **1D cone update lower bound (`m = 1`)**: when `‖u‖ ≤ 1`, `ε ^ 2 < uᵀ diag(w) u`, and
`0 ≤ η`, the updated weight satisfies `(ε / (10 * 2)) ^ 2 ≤ ellipsoidalConeUpdateWeights 1 ...`. -/
theorem ellipsoidalConeUpdateWeights_one_ge {w : Fin 1 → ℝ} (hw : ∀ i, 0 < w i)
    (U : Matrix (Fin 2) (Fin 2) ℝ) (δ : EuclideanSpace ℝ (Fin 2)) {ε η : ℝ}
    (hu : ‖WithLp.toLp 2 (ellipsoidalConeUpdateDir U δ)‖ ≤ 1)
    (hq_gt : ε ^ 2 < ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ)) (hη0 : 0 ≤ η) :
    (ε / (10 * (2 : ℝ))) ^ 2 ≤ ellipsoidalConeUpdateWeights 1 w U δ η 0 := by
  set u := ellipsoidalConeUpdateDir U δ
  set hN := isHermitian_ellipsoidalConeUpdateMatrix 1 w U δ η
  have htrace : (ellipsoidalConeUpdateMatrix 1 w U δ η).trace = hN.eigenvalues 0 := by
    simpa [Fin.sum_univ_one] using hN.trace_eq_sum_eigenvalues
  have hu0 : (u 0) ^ 2 ≤ 1 := by
    have hsq : ‖WithLp.toLp 2 u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (WithLp.toLp 2 u)]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [Fin.sum_univ_one, Real.norm_eq_abs, sq] using hsq
  have hw0_gt : ε ^ 2 < w 0 := by
    have hq_eq : u ⬝ᵥ (Matrix.diagonal w *ᵥ u) = w 0 * (u 0) ^ 2 := by
      simp [dotProduct, Matrix.mulVec_diagonal]; ring
    rw [hq_eq] at hq_gt
    exact hq_gt.trans_le ((mul_le_mul_of_nonneg_left hu0 (hw 0).le).trans_eq (mul_one (w 0)))
  have heig0 : hN.eigenvalues 0 = ((1 - ellipsoidalConeUpdateDepth w U δ η) ^ 2 / 4) * w 0 := by
    rw [← htrace, ellipsoidalConeUpdateMatrix_def, ellipsoidCutMatrix_one]; simp [Matrix.trace]
  have hβ0 : ellipsoidalConeUpdateDepth w U δ η ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη0) (Real.sqrt_nonneg _)
  have hfactor : (1 / 4 : ℝ) ≤ (1 - ellipsoidalConeUpdateDepth w U δ η) ^ 2 / 4 := by nlinarith
  have hmin : (ε / (10 * (2 : ℝ))) ^ 2 ≤ hN.eigenvalues 0 := by
    rw [heig0]
    calc (ε / (10 * (2 : ℝ))) ^ 2 ≤ (1 / 4 : ℝ) * ε ^ 2 := by nlinarith [sq_nonneg ε]
      _ ≤ ((1 - ellipsoidalConeUpdateDepth w U δ η) ^ 2 / 4) * w 0 := by
          nlinarith [hw 0, hw0_gt, hfactor]
  rw [ellipsoidalConeUpdateWeights_def, Matrix.IsHermitian.eigenvaluesInc_def]
  have heq : hN.eigenvalues 0 =
      hN.eigenvalues₀ (⟨0, by simp⟩ : Fin (Fintype.card (Fin 1))).rev := by
    simp only [Matrix.IsHermitian.eigenvalues]
    exact congrArg hN.eigenvalues₀ (Fin.ext (by
      have h1 := ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 1)))).symm
        (0 : Fin 1)).isLt
      have h2 := ((⟨0, by simp⟩ : Fin (Fintype.card (Fin 1))).rev).isLt
      simp only [Fintype.card_fin] at h1 h2; omega))
  exact hmin.trans_eq heq

end EllipsoidalConeUpdate

/-! ### 3. Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete `m = 1` (`Fin 2` ambient) rotated ellipsoidal cone witness. -/
theorem exists_fin_two_ellipsoidalCone_witness :
    ∃ (w : Fin 1 → ℝ) (U : Matrix (Fin 2) (Fin 2) ℝ) (δ c : EuclideanSpace ℝ (Fin 2)) (η : ℝ),
      (∀ i, 0 < w i) ∧ Uᵀ * U = 1 ∧ ⟪δ, WithLp.toLp 2 (U.col 0)⟫_ℝ ≤ 0 ∧ 0 ≤ η ∧
      0 < ellipsoidalConeUpdateDir U δ ⬝ᵥ
        (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ) ∧
      η ≤ Real.sqrt (ellipsoidalConeUpdateDir U δ ⬝ᵥ
        (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ)) / (2 * 1) ∧
      InnerProductGeometry.sphericalCircumradius (ellipsoidalCone (Matrix.diagonal w) U) =
        Real.arctan 2 ∧
      c ∈ ellipsoidalCone (Matrix.diagonal w) U ∧ -(η * (Uᵀ *ᵥ c.ofLp) 0) ≤ ⟪δ, c⟫_ℝ ∧
      c ∈ ellipsoidalCone (Matrix.diagonal (ellipsoidalConeUpdateWeights 1 w U δ η))
        (ellipsoidalConeUpdateBasis 1 w U δ η) ∧
      (ellipsoidalConeUpdateBasis 1 w U δ η)ᵀ * ellipsoidalConeUpdateBasis 1 w U δ η = 1 ∧
      (∀ i, 0 < ellipsoidalConeUpdateWeights 1 w U δ η i) ∧
      ∏ i : Fin 1, ellipsoidalConeUpdateWeights 1 w U δ η i ≤
        Real.exp (-(1 : ℝ) / (20 * 1)) * ∏ i : Fin 1, w i := by
  let w : Fin 1 → ℝ := ![4]; let U : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 5, -4 / 5; 4 / 5, 3 / 5]
  let δ : EuclideanSpace ℝ (Fin 2) := !₂[-4 / 5, 3 / 5]
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (U *ᵥ ![1, 1]); let η : ℝ := 1 / 2
  have hw : ∀ i, 0 < w i := fun i ↦ by fin_cases i; norm_num [w]
  have hU : Uᵀ * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  have hδ : ⟪δ, WithLp.toLp 2 (U.col 0)⟫_ℝ ≤ 0 := by
    simp [δ, U, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  have hq : ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ) = 4 := by
    have hd : ellipsoidalConeUpdateDir U δ = ![1] := by
      ext i; fin_cases i
      simp [ellipsoidalConeUpdateDir_def, Fin.tail, U, δ, Matrix.mulVec, dotProduct]; norm_num
    rw [hd]; simp [w, dotProduct, Matrix.mulVec_diagonal]
  have hsq : Real.sqrt (ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ)) = 2 := by
    rw [hq, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hq_pos : 0 < ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ) := by rw [hq]; norm_num
  have hη0 : 0 ≤ η := by norm_num [η]
  have hη_le : η ≤ Real.sqrt (ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ)) / (2 * 1) := by rw [hsq]; norm_num [η]
  have hη_lt : η < Real.sqrt (ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ)) / (1 : ℕ) := by rw [hsq]; norm_num [η]
  have hUc : Uᵀ *ᵥ c.ofLp = ![1, 1] := by simpa [c] using mulVec_transpose_mulVec_one hU ![1, 1]
  have hc : c ∈ ellipsoidalCone (Matrix.diagonal w) U := by
    rw [mem_ellipsoidalCone_iff, hUc, diagonal_inv_of_ne_zero (fun i ↦ (hw i).ne')]
    norm_num [w, dotProduct, Matrix.mulVec_diagonal, Fin.tail]
  have hUδ0 : (Uᵀ *ᵥ δ.ofLp) 0 = 0 := by
    simp only [U, δ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hUδ1 : (Uᵀ *ᵥ δ.ofLp) 1 = 1 := by
    simp only [U, δ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hhalf : -(η * (Uᵀ *ᵥ c.ofLp) 0) ≤ ⟪δ, c⟫_ℝ := by
    rw [inner_eq_dotProduct, ← dotProduct_transpose_mulVec_self hU, hUc, dotProduct,
      Fin.sum_univ_two, hUδ0, hUδ1]
    norm_num [η]
  have hprod := prod_ellipsoidalConeUpdateWeights_shallow_le le_rfl hw U δ hη0 hq_pos
    (by simpa using hη_le)
  refine ⟨w, U, δ, c, η, hw, hU, hδ, hη0, hq_pos, hη_le, ?_, hc, hhalf,
    subset_ellipsoidalConeUpdate_of_scaled le_rfl hw hU hδ hη0 hq_pos
      (by simpa using hη_le) ⟨hc, hhalf⟩, ellipsoidalConeUpdateBasis_orthogonal 1 w hU δ η,
    fun i ↦ ellipsoidalConeUpdateWeights_pos le_rfl hw hη0 hq_pos
      (by simpa using hη_lt) i, by simpa using hprod⟩
  rw [sphericalCircumradius_ellipsoidalCone_eq_sup' le_rfl hw hU,
    show Finset.univ.sup' ⟨⟨0, Nat.zero_lt_one⟩, Finset.mem_univ _⟩ w = 4 from le_antisymm
      (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i; norm_num [w])
      (Finset.le_sup' w (Finset.mem_univ 0)),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Concrete `m = 2` (`Fin 3` ambient) shallow-cut witness. -/
theorem exists_fin_three_ellipsoidalCone_shallow_witness :
    ∃ (w : Fin 2 → ℝ) (U : Matrix (Fin 3) (Fin 3) ℝ)
      (δ c : EuclideanSpace ℝ (Fin 3)) (ε η : ℝ),
      (∀ i, 0 < w i) ∧ Uᵀ * U = 1 ∧ ⟪δ, WithLp.toLp 2 (U.col 0)⟫_ℝ ≤ 0 ∧
      0 < ε ∧ ‖WithLp.toLp 2 (ellipsoidalConeUpdateDir U δ)‖ ≤ 1 ∧
      ε ^ 2 < ellipsoidalConeUpdateDir U δ ⬝ᵥ
        (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ) ∧
      0 ≤ η ∧ η ≤ Real.sqrt (ellipsoidalConeUpdateDir U δ ⬝ᵥ
        (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ)) / (2 * 2) ∧
      (Matrix.isHermitian_diagonal w).eigenvaluesInc ⟨0, by simp⟩ ≤ (ε / (10 * 2)) ^ 2 ∧
      c ∈ ellipsoidalCone (Matrix.diagonal w) U ∧ -(η * (Uᵀ *ᵥ c.ofLp) 0) ≤ ⟪δ, c⟫_ℝ ∧
      c ∈ ellipsoidalCone (Matrix.diagonal (ellipsoidalConeUpdateWeights 2 w U δ η))
        (ellipsoidalConeUpdateBasis 2 w U δ η) ∧
      (Matrix.isHermitian_diagonal w).eigenvaluesInc ⟨0, by simp⟩ ≤
        ellipsoidalConeUpdateWeights 2 w U δ η ⟨0, by simp⟩ ∧
      ∏ i : Fin 2, ellipsoidalConeUpdateWeights 2 w U δ η i ≤
        Real.exp (-(1 : ℝ) / (20 * 2)) * ∏ i : Fin 2, w i := by
  let w : Fin 2 → ℝ := ![1 / 400, 2]; let U : Matrix (Fin 3) (Fin 3) ℝ := 1
  let δ : EuclideanSpace ℝ (Fin 3) := !₂[-1 / 8, 0, 1]
  let c : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, (Real.sqrt 2)⁻¹]; let ε : ℝ := 1; let η : ℝ := 1 / 4
  have hw : ∀ i, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hU : Uᵀ * U = 1 := by simp [U]
  have hδ : ⟪δ, WithLp.toLp 2 (U.col 0)⟫_ℝ ≤ 0 := by
    simp [δ, U, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hdir : ellipsoidalConeUpdateDir U δ = ![0, 1] := by
    ext i; fin_cases i <;> simp [ellipsoidalConeUpdateDir_def, U, δ, Fin.tail]
  have hu : ‖WithLp.toLp 2 (ellipsoidalConeUpdateDir U δ)‖ ≤ 1 := by
    rw [hdir, ← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq]; simp
  have hq : ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ) = 2 := by
    rw [hdir]; simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, w]
  have hq_gt : ε ^ 2 < ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ) := by rw [hq]; norm_num [ε]
  have hq_pos := lt_trans (sq_pos_of_pos (by norm_num [ε])) hq_gt
  have hη0 : 0 ≤ η := by norm_num [η]
  have hη_le : η ≤ Real.sqrt (ellipsoidalConeUpdateDir U δ ⬝ᵥ
      (Matrix.diagonal w *ᵥ ellipsoidalConeUpdateDir U δ)) / (2 * 2) := by
    rw [hq]; linarith only [Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2),
      show η = 1 / 4 by rfl]
  have hmin : (Matrix.isHermitian_diagonal w).eigenvaluesInc ⟨0, by simp⟩ ≤
      (ε / (10 * 2)) ^ 2 := by
    have hne : (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
      have h1 := congrFun h0 0; simp at h1
    exact ((by simpa [Matrix.rayleighQuotient_def, Matrix.diagonal_mulVec_single] using
      (Matrix.isHermitian_diagonal w).eigenvaluesInc_zero_le_rayleighQuotient hne) :
        (Matrix.isHermitian_diagonal w).eigenvaluesInc ⟨0, by simp⟩ ≤ w 0).trans
      (by norm_num [w, ε])
  have hc : c ∈ ellipsoidalCone (Matrix.diagonal w) U := by
    rw [ellipsoidalCone_one, mem_stdEllipsoidalCone_iff,
      diagonal_inv_of_ne_zero (fun i ↦ (hw i).ne'),
      show Fin.tail c.ofLp = ![0, (Real.sqrt 2)⁻¹] from by ext i; fin_cases i <;> rfl,
      show c.ofLp 0 = 1 by rfl]
    refine ⟨by norm_num, ?_⟩
    simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, w, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, zero_add]
    rw [show (√2)⁻¹ * ((2 : ℝ)⁻¹ * (√2)⁻¹) = (√2)⁻¹ ^ 2 * 2⁻¹ by ring,
      inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hhalf : -(η * (Uᵀ *ᵥ c.ofLp) 0) ≤ ⟪δ, c⟫_ℝ := by
    rw [show (Uᵀ *ᵥ c.ofLp) 0 = 1 by simp [U, c], show ⟪δ, c⟫_ℝ = -1 / 8 + (Real.sqrt 2)⁻¹ by
      simp [δ, c, PiLp.inner_apply, Fin.sum_univ_three]]
    linarith only [inv_nonneg.mpr (Real.sqrt_nonneg 2), show η = 1 / 4 by rfl]
  have hprod := prod_ellipsoidalConeUpdateWeights_shallow_le (by norm_num) hw U δ hη0 hq_pos
    (by simpa using hη_le)
  exact ⟨w, U, δ, c, ε, η, hw, hU, hδ, by norm_num [ε], hu, hq_gt, hη0, hη_le, hmin,
    hc, hhalf, subset_ellipsoidalConeUpdate_of_scaled (by norm_num) hw hU hδ hη0
      hq_pos (by simpa using hη_le) ⟨hc, hhalf⟩,
    ellipsoidalConeUpdateWeights_zero_ge_of_small (by norm_num) hw U δ (by norm_num [ε]) hu
      hq_gt hη0 (by simpa using hη_le) hmin, by simpa using hprod⟩

end NonVacuityWitnesses

end Optimization
