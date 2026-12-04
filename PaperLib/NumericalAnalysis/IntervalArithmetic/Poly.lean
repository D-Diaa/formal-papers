module

public import PaperLib.NumericalAnalysis.IntervalArithmetic.Box
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multivariate Polynomial Interval Extensions and Calculus Bridges

This module develops term-by-term interval evaluation, width convergence, and Fréchet derivative /
analyticity bridges for multivariate polynomials over `ℝ` (and ordered commutative rings):

1. **Polynomial interval extensions**: term-by-term natural interval evaluation
   `mvPolyIntervalEval`,
   vector evaluation `mvPolyVecEval` / `mvPolyVecIntervalEval`, algebraic Jacobian matrices
   `mvPolyJacobian` / `mvPolyJacobianIntervalEval`, soundness, inclusion isotonicity,
   linear-in-radius width bounds `mvPolyIntervalEval_length_le`, and width convergence
   (`isConvergentIntervalExt_mvPolyIntervalEval`,
   `isConvergentVectorIntervalExt_mvPolyVecIntervalEval`,
   `isConvergentMatrixIntervalExt_mvPolyJacobianIntervalEval`).
2. **Differential calculus bridge**: exact Fréchet derivative formula `hasFDerivAt_mvPolyEval` for
   `fun x : ι → ℝ ↦ MvPolynomial.eval x p`, identification of the Fréchet derivative with the
   algebraic Jacobian matrix `mvPolyJacobian`, and `ContDiff` / `AnalyticOnNhd` regularity of
   multivariate polynomial maps.
3. **Non-vacuity witnesses**: quadratic polynomial interval evaluation over a concrete rational box.

## Main declarations

- `IntervalArithmetic.mvPolyIntervalEval`, `IntervalArithmetic.mvPoly_eval_mem_mvPolyIntervalEval`,
  `IntervalArithmetic.mvPolyIntervalEval_mono`,
  `IntervalArithmetic.isIsotoneIntervalExt_mvPolyIntervalEval`,
  `IntervalArithmetic.mvPolyIntervalEval_length_le`,
  `IntervalArithmetic.isConvergentIntervalExt_mvPolyIntervalEval`.
- `IntervalArithmetic.mvPolyVecEval`, `IntervalArithmetic.mvPolyVecIntervalEval`,
  `IntervalArithmetic.mvPolyVec_eval_mem_intervalEval`,
  `IntervalArithmetic.isConvergentVectorIntervalExt_mvPolyVecIntervalEval`.
- `IntervalArithmetic.mvPolyJacobian`, `IntervalArithmetic.mvPolyJacobianIntervalEval`,
  `IntervalArithmetic.mvPolyJacobian_mem_intervalEval`,
  `IntervalArithmetic.isConvergentMatrixIntervalExt_mvPolyJacobianIntervalEval`.
- `IntervalArithmetic.hasFDerivAt_mvPolyEval`, `IntervalArithmetic.fderiv_mvPolyEval_eq`,
  `IntervalArithmetic.hasFDerivAt_mvPolyVecEval`, `IntervalArithmetic.mvPolyJacobian_mulVec_eq`,
  `IntervalArithmetic.contDiff_mvPolyEval`, `IntervalArithmetic.contDiff_mvPolyVecEval`.
- `IntervalArithmetic.mvPolyIntervalEval_quadratic_witness`.
-/

@[expose] public section

namespace IntervalArithmetic

open scoped BigOperators ContDiff

/-! ### 1. Multivariate Polynomial Interval Evaluation -/

section PolyIntervalEval

variable {ι κ : Type*}

/-- Term-by-term natural interval evaluation of a multivariate polynomial over a linearly ordered
commutative ring. -/
noncomputable def mvPolyIntervalEval {α : Type*}
    [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    (p : MvPolynomial ι α) (B : ι → NonemptyInterval α) : NonemptyInterval α :=
  ∑ m ∈ p.support, smul (p.coeff m) (finProd m.support fun i ↦ pow (B i) (m i))

lemma mvPolyIntervalEval_def {α : Type*}
    [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    (p : MvPolynomial ι α) (B : ι → NonemptyInterval α) :
    mvPolyIntervalEval p B =
      ∑ m ∈ p.support, smul (p.coeff m) (finProd m.support fun i ↦ pow (B i) (m i)) := rfl

theorem mvPoly_eval_mem_mvPolyIntervalEval {α : Type*}
    [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    (p : MvPolynomial ι α) {x : ι → α} {B : ι → NonemptyInterval α} (hx : boxMem x B) :
    MvPolynomial.eval x p ∈ mvPolyIntervalEval p B := by
  rw [MvPolynomial.eval_eq, mvPolyIntervalEval_def]
  refine sum_mem_sum p.support fun m _ ↦ smul_mem_smul ?_
  exact prod_mem_finProd m.support fun i _ ↦ pow_mem_pow (hx i) (m i)

theorem mvPolyIntervalEval_mono {α : Type*}
    [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    (p : MvPolynomial ι α) {B₁ B₂ : ι → NonemptyInterval α} (hB : B₁ ≤ B₂) :
    mvPolyIntervalEval p B₁ ≤ mvPolyIntervalEval p B₂ := by
  refine sum_mono p.support fun m _ ↦ ?_
  exact smul_mono _ (finProd_mono m.support fun i _ ↦ pow_mono (hB i) (m i))

theorem isIsotoneIntervalExt_mvPolyIntervalEval (p : MvPolynomial ι ℝ) :
    IsIsotoneIntervalExt (fun x ↦ MvPolynomial.eval x p) (mvPolyIntervalEval p) :=
  ⟨fun _ _ hx ↦ mvPoly_eval_mem_mvPolyIntervalEval p hx,
    fun _ _ hB ↦ mvPolyIntervalEval_mono p hB⟩

theorem mvPolyIntervalEval_length_le [Fintype ι] [Nonempty ι]
    (p : MvPolynomial ι ℝ) (z : ι → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ι → NonemptyInterval ℝ,
      boxMem z B → boxMaxRadius B ≤ 1 → (mvPolyIntervalEval p B).length ≤ C * boxMaxRadius B := by
  set zmax := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |z i|)
  set M := max 1 (zmax + 2)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := le_trans zero_le_one hM1
  let dmax : (ι →₀ ℕ) → ℕ := fun m ↦ m.support.sup m
  let termCoeff : (ι →₀ ℕ) → ℝ := fun m ↦
    |p.coeff m| * (2 * (m.support.card * (M ^ dmax m) ^ (m.support.card - 1) *
      (∑ i ∈ m.support, (m i : ℝ) * M ^ (m i - 1))))
  refine ⟨∑ m ∈ p.support, termCoeff m, Finset.sum_nonneg fun m _ ↦ by positivity, ?_⟩
  intro B hz hrad1
  rw [mvPolyIntervalEval, NonemptyInterval.length_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [length_smul]
  have hBnorm : ∀ i, intervalNorm (B i) ≤ M := fun i ↦ by
    rw [intervalNorm_le_iff_forall]
    intro x hx
    have hxz : |x - z i| ≤ 2 * boxMaxRadius B := by
      have hz_mem := hz i
      rw [NonemptyInterval.mem_def] at hx hz_mem
      have hlen : (B i).length ≤ 2 * boxMaxRadius B := by
        rw [← two_mul_radius]
        exact mul_le_mul_of_nonneg_left (radius_le_boxMaxRadius B i) (by norm_num)
      rw [abs_le]
      constructor <;> linarith [show (B i).length = (B i).snd - (B i).fst from rfl]
    have hzi : |z i| ≤ zmax := Finset.le_sup' (fun j ↦ |z j|) (Finset.mem_univ i)
    calc |x| = |(x - z i) + z i| := by ring_nf
      _ ≤ |x - z i| + |z i| := abs_add_le _ _
      _ ≤ 2 * boxMaxRadius B + zmax := add_le_add hxz hzi
      _ ≤ 2 * 1 + zmax := add_le_add (mul_le_mul_of_nonneg_left hrad1 (by norm_num)) le_rfl
      _ ≤ M := by linarith [le_max_right (1 : ℝ) (zmax + 2)]
  set Mm := M ^ dmax m
  have hMm0 : 0 ≤ Mm := pow_nonneg hM0 _
  set δ := (∑ i ∈ m.support, (m i : ℝ) * M ^ (m i - 1)) * (2 * boxMaxRadius B)
  have hpow_norm : ∀ i ∈ m.support, intervalNorm (pow (B i) (m i)) ≤ Mm := fun i hi ↦
    le_trans (intervalNorm_pow_le (B i) (m i)) (le_trans (pow_le_pow_left₀
      (intervalNorm_nonneg _) (hBnorm i) (m i)) (pow_le_pow_right₀ hM1 (Finset.le_sup hi)))
  have hpow_len : ∀ i ∈ m.support, (pow (B i) (m i)).length ≤ δ := fun i hi ↦ by
    have hlenB : (B i).length ≤ 2 * boxMaxRadius B := by
      rw [← two_mul_radius]
      exact mul_le_mul_of_nonneg_left (radius_le_boxMaxRadius B i) (by norm_num)
    have h1 := length_pow_le (B i) (m i)
    have h2 : (m i : ℝ) * intervalNorm (B i) ^ (m i - 1) * (B i).length ≤
        ((m i : ℝ) * M ^ (m i - 1)) * (2 * boxMaxRadius B) :=
      mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (intervalNorm_nonneg _) (hBnorm i) _) (Nat.cast_nonneg _))
        hlenB (NonemptyInterval.length_nonneg _) (by positivity)
    have h3 : (m i : ℝ) * M ^ (m i - 1) ≤ ∑ j ∈ m.support, (m j : ℝ) * M ^ (m j - 1) :=
      Finset.single_le_sum (f := fun j ↦ (m j : ℝ) * M ^ (m j - 1)) (fun j _ ↦ by positivity) hi
    exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_right h3
      (mul_nonneg (by norm_num) (boxMaxRadius_nonneg B))))
  have hprod := length_finProd_le m.support hMm0 hpow_norm hpow_len
  refine le_trans (mul_le_mul_of_nonneg_left hprod (abs_nonneg _)) ?_
  dsimp only [termCoeff, δ]
  exact le_of_eq (by ring)

/-- Multivariate polynomial natural interval evaluation is width-convergent at every point. -/
theorem isConvergentIntervalExt_mvPolyIntervalEval [Fintype ι] [Nonempty ι]
    (p : MvPolynomial ι ℝ) :
    IsConvergentIntervalExt (fun x ↦ MvPolynomial.eval x p) (mvPolyIntervalEval p) := by
  refine ⟨fun _ _ hx ↦ mvPoly_eval_mem_mvPolyIntervalEval p hx, fun z ε hε ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := mvPolyIntervalEval_length_le p z
  refine ⟨min 1 (ε / (C + 1)), lt_min zero_lt_one (div_pos hε (by linarith)), ?_⟩
  intro B hz hrad
  have hrad1 : boxMaxRadius B ≤ 1 := le_trans hrad (min_le_left _ _)
  have hrad_eps : boxMaxRadius B ≤ ε / (C + 1) := le_trans hrad (min_le_right _ _)
  refine le_trans (hC B hz hrad1) ?_
  calc C * boxMaxRadius B ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hrad_eps hC0
    _ = (C / (C + 1)) * ε := by ring
    _ ≤ 1 * ε := mul_le_mul_of_nonneg_right
        ((div_le_one (by linarith : 0 < C + 1)).mpr (by linarith)) hε.le
    _ = ε := _root_.one_mul ε

/-- Evaluation of a polynomial vector `F : κ → MvPolynomial ι α`. -/
def mvPolyVecEval {α : Type*} [CommRing α] (F : κ → MvPolynomial ι α) (x : ι → α) : κ → α :=
  fun i ↦ MvPolynomial.eval x (F i)

lemma mvPolyVecEval_def {α : Type*} [CommRing α] (F : κ → MvPolynomial ι α) (x : ι → α) :
    mvPolyVecEval F x = fun i ↦ MvPolynomial.eval x (F i) := rfl

@[simp, grind =]
lemma mvPolyVecEval_apply {α : Type*} [CommRing α]
    (F : κ → MvPolynomial ι α) (x : ι → α) (i : κ) :
    mvPolyVecEval F x i = MvPolynomial.eval x (F i) := rfl

/-- Interval extension of a polynomial vector `F : κ → MvPolynomial ι α`. -/
noncomputable def mvPolyVecIntervalEval {α : Type*}
    [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    (F : κ → MvPolynomial ι α) (B : ι → NonemptyInterval α) : κ → NonemptyInterval α :=
  fun i ↦ mvPolyIntervalEval (F i) B

lemma mvPolyVecIntervalEval_def {α : Type*}
    [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    (F : κ → MvPolynomial ι α) (B : ι → NonemptyInterval α) :
    mvPolyVecIntervalEval F B = fun i ↦ mvPolyIntervalEval (F i) B := rfl

@[simp, grind =]
lemma mvPolyVecIntervalEval_apply {α : Type*}
    [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    (F : κ → MvPolynomial ι α) (B : ι → NonemptyInterval α) (i : κ) :
    mvPolyVecIntervalEval F B i = mvPolyIntervalEval (F i) B := rfl

theorem mvPolyVec_eval_mem_intervalEval {α : Type*}
    [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    (F : κ → MvPolynomial ι α) {x : ι → α} {B : ι → NonemptyInterval α} (hx : boxMem x B) :
    boxMem (mvPolyVecEval F x) (mvPolyVecIntervalEval F B) := fun i ↦
  mvPoly_eval_mem_mvPolyIntervalEval (F i) hx

theorem mvPolyVecIntervalEval_mono {α : Type*}
    [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    (F : κ → MvPolynomial ι α) {B₁ B₂ : ι → NonemptyInterval α} (hB : B₁ ≤ B₂) :
    mvPolyVecIntervalEval F B₁ ≤ mvPolyVecIntervalEval F B₂ := fun i ↦
  mvPolyIntervalEval_mono (F i) hB

theorem isConvergentVectorIntervalExt_mvPolyVecIntervalEval [Fintype ι] [Nonempty ι]
    (F : κ → MvPolynomial ι ℝ) :
    IsConvergentVectorIntervalExt (mvPolyVecEval F) (mvPolyVecIntervalEval F) := fun i ↦
  isConvergentIntervalExt_mvPolyIntervalEval (F i)

/-- Algebraic Jacobian matrix `[∂(F i)/∂(z j)](x)` of a polynomial system. -/
noncomputable def mvPolyJacobian {α : Type*} [CommRing α]
    (F : κ → MvPolynomial ι α) (x : ι → α) : Matrix κ ι α :=
  Matrix.of fun i j ↦ MvPolynomial.eval x (MvPolynomial.pderiv j (F i))

lemma mvPolyJacobian_def {α : Type*} [CommRing α]
    (F : κ → MvPolynomial ι α) (x : ι → α) :
    mvPolyJacobian F x =
      Matrix.of fun i j ↦ MvPolynomial.eval x (MvPolynomial.pderiv j (F i)) := rfl

@[simp, grind =]
lemma mvPolyJacobian_apply {α : Type*} [CommRing α]
    (F : κ → MvPolynomial ι α) (x : ι → α) (i : κ) (j : ι) :
    mvPolyJacobian F x i j = MvPolynomial.eval x (MvPolynomial.pderiv j (F i)) := rfl

/-- Interval Jacobian matrix `[□(∂(F i)/∂(z j))](B)` of a polynomial system. -/
noncomputable def mvPolyJacobianIntervalEval {α : Type*}
    [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    (F : κ → MvPolynomial ι α) (B : ι → NonemptyInterval α) :
    Matrix κ ι (NonemptyInterval α) :=
  Matrix.of fun i j ↦ mvPolyIntervalEval (MvPolynomial.pderiv j (F i)) B

lemma mvPolyJacobianIntervalEval_def {α : Type*}
    [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    (F : κ → MvPolynomial ι α) (B : ι → NonemptyInterval α) :
    mvPolyJacobianIntervalEval F B =
      Matrix.of fun i j ↦ mvPolyIntervalEval (MvPolynomial.pderiv j (F i)) B := rfl

@[simp, grind =]
lemma mvPolyJacobianIntervalEval_apply {α : Type*}
    [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    (F : κ → MvPolynomial ι α) (B : ι → NonemptyInterval α) (i : κ) (j : ι) :
    mvPolyJacobianIntervalEval F B i j = mvPolyIntervalEval (MvPolynomial.pderiv j (F i)) B := rfl

theorem mvPolyJacobian_mem_intervalEval {α : Type*}
    [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    (F : κ → MvPolynomial ι α) {x : ι → α} {B : ι → NonemptyInterval α} (hx : boxMem x B) :
    intervalMatMem (mvPolyJacobian F x) (mvPolyJacobianIntervalEval F B) := fun i j ↦
  mvPoly_eval_mem_mvPolyIntervalEval (MvPolynomial.pderiv j (F i)) hx

theorem mvPolyJacobianIntervalEval_mono {α : Type*}
    [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    (F : κ → MvPolynomial ι α) {B₁ B₂ : ι → NonemptyInterval α} (hB : B₁ ≤ B₂) :
    ∀ i j, mvPolyJacobianIntervalEval F B₁ i j ≤ mvPolyJacobianIntervalEval F B₂ i j :=
  fun i j ↦ mvPolyIntervalEval_mono (MvPolynomial.pderiv j (F i)) hB

theorem isConvergentMatrixIntervalExt_mvPolyJacobianIntervalEval [Fintype ι] [Nonempty ι]
    (F : κ → MvPolynomial ι ℝ) :
    IsConvergentMatrixIntervalExt (mvPolyJacobian F) (mvPolyJacobianIntervalEval F) :=
  ⟨fun _ _ hx ↦ mvPolyJacobian_mem_intervalEval F hx,
    fun i j ↦ isConvergentIntervalExt_mvPolyIntervalEval (MvPolynomial.pderiv j (F i))⟩

end PolyIntervalEval

/-! ### 2. Differential Calculus Bridge for Multivariate Polynomials -/

section PolyCalculus

variable {ι κ : Type*} [Fintype ι]

/-- Explicit Fréchet derivative of a multivariate polynomial `p : MvPolynomial ι ℝ` at `x`. -/
theorem hasFDerivAt_mvPolyEval (p : MvPolynomial ι ℝ) (x : ι → ℝ) :
    HasFDerivAt (fun z : ι → ℝ ↦ MvPolynomial.eval z p)
      (∑ j : ι, MvPolynomial.eval x (MvPolynomial.pderiv j p) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j)
      x := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hf : (fun z : ι → ℝ ↦ MvPolynomial.eval z (MvPolynomial.C a)) = fun _ ↦ a := by
      funext z; simp
    have hder :
        (∑ j : ι, MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.C a)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) = 0 := by
      simp
    rw [hf, hder]
    exact hasFDerivAt_const a x
  | add p q hp hq =>
    have hf : (fun z : ι → ℝ ↦ MvPolynomial.eval z (p + q)) =
        (fun z ↦ MvPolynomial.eval z p) + fun z ↦ MvPolynomial.eval z q := by
      funext z; simp
    have hder :
        (∑ j : ι, MvPolynomial.eval x (MvPolynomial.pderiv j (p + q)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) =
        (∑ j : ι, MvPolynomial.eval x (MvPolynomial.pderiv j p) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) +
        (∑ j : ι, MvPolynomial.eval x (MvPolynomial.pderiv j q) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) := by
      simp only [map_add, add_smul, Finset.sum_add_distrib]
    rw [hf, hder]
    exact hp.add hq
  | mul_X p i hp =>
    have hf : (fun z : ι → ℝ ↦ MvPolynomial.eval z (p * MvPolynomial.X i)) =
        (fun z ↦ MvPolynomial.eval z p) *
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) := by
      funext z; simp
    have hder :
        (∑ j : ι, MvPolynomial.eval x (MvPolynomial.pderiv j (p * MvPolynomial.X i)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) =
        MvPolynomial.eval x p • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i +
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i x) •
            (∑ j : ι, MvPolynomial.eval x (MvPolynomial.pderiv j p) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) := by
      ext v
      classical
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply,
        apply_ite (MvPolynomial.eval x), map_add, map_mul, map_one, map_zero, MvPolynomial.eval_X,
        add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul]
      simp_rw [add_mul, Finset.sum_add_distrib]
      have hdelta : (∑ j : ι, MvPolynomial.eval x p * (if i = j then 1 else 0) * v j) =
          MvPolynomial.eval x p * v i := by
        simp [mul_ite, ite_mul]
      rw [hdelta, add_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hf, hder]
    exact hp.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt

/-- Fréchet derivative equality for `fun z : ι → ℝ ↦ MvPolynomial.eval z p`. -/
theorem fderiv_mvPolyEval_eq (p : MvPolynomial ι ℝ) (x : ι → ℝ) :
    fderiv ℝ (fun z : ι → ℝ ↦ MvPolynomial.eval z p) x =
      ∑ j : ι, MvPolynomial.eval x (MvPolynomial.pderiv j p) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j :=
  (hasFDerivAt_mvPolyEval p x).fderiv

/-- Evaluating the Fréchet derivative of `mvPolyVecEval F` on `v` equals multiplying `v` by
`mvPolyJacobian F x`. -/
theorem mvPolyJacobian_mulVec_eq (F : κ → MvPolynomial ι ℝ) (x v : ι → ℝ) (i : κ) :
    (mvPolyJacobian F x).mulVec v i = fderiv ℝ (fun z : ι → ℝ ↦ MvPolynomial.eval z (F i)) x v := by
  rw [fderiv_mvPolyEval_eq, Matrix.mulVec, dotProduct]
  simp [mvPolyJacobian_apply]

/-- Componentwise differentiability and Jacobian identification of `mvPolyVecEval F`. -/
theorem hasFDerivAt_mvPolyVecEval
    (F : κ → MvPolynomial ι ℝ) (x : ι → ℝ) :
    HasFDerivAt (mvPolyVecEval F)
      (ContinuousLinearMap.pi fun i ↦
        ∑ j : ι, MvPolynomial.eval x (MvPolynomial.pderiv j (F i)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j)
      x :=
  hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_mvPolyEval (F i) x

/-- Every multivariate polynomial evaluation map on `ι → ℝ` is `C^n` for every `n : ℕ∞ω`. -/
theorem contDiff_mvPolyEval (p : MvPolynomial ι ℝ) (n : ℕ∞ω) :
    ContDiff ℝ n (fun z : ι → ℝ ↦ MvPolynomial.eval z p) :=
  (AnalyticOnNhd.eval_mvPolynomial p).contDiff

/-- Every multivariate polynomial vector map on `ι → ℝ` is `C^n` for every `n : ℕ∞ω`. -/
theorem contDiff_mvPolyVecEval [Fintype κ] (F : κ → MvPolynomial ι ℝ) (n : ℕ∞ω) :
    ContDiff ℝ n (mvPolyVecEval F) :=
  contDiff_pi.mpr fun i ↦ contDiff_mvPolyEval (F i) n

end PolyCalculus

/-! ### 3. Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete multivariate polynomial interval enclosure witness for `X₀^2 + X₁^2 - 1` on
`[0, 1] × [0, 1]`. -/
theorem mvPolyIntervalEval_quadratic_witness :
    let p : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1
    let B : Fin 2 → NonemptyInterval ℝ := fun _ ↦ ⟨⟨0, 1⟩, zero_le_one⟩
    MvPolynomial.eval ![((1 : ℝ) / 2), (1 / 2)] p ∈ mvPolyIntervalEval p B := by
  intro p B
  refine mvPoly_eval_mem_mvPolyIntervalEval p fun i ↦ ?_
  fin_cases i <;> simp [B, NonemptyInterval.mem_def] <;> norm_num

end Witnesses

end IntervalArithmetic
