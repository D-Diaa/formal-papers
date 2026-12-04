/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Control.FiniteHorizonLQR
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Infinite-Horizon Continuous-Time LQR Optimality and Uniqueness

Infinite-horizon continuous-time linear-quadratic regulator (LQR) optimality, stabilizing algebraic
Riccati solutions, detectability-driven asymptotic stability of admissible trajectories, and
concrete low-dimensional and sharpness witnesses over `ℝ` under standard Lean axioms (building on
finite-horizon LQR results in `PaperLib.Optimization.Control.FiniteHorizonLQR`):

1. **Infinite-Horizon LQR, Stabilizing CARE, and Detectability**: existence and uniqueness of the
   stabilizing PSD CARE solution `LQRProblem.stabilizingCARE`, admissible infinite-horizon controls
   `Optimization.IsInfiniteHorizonAdmissible` (assuming only finite-horizon admissibility and
   `L¹([0, ∞))` stage cost, without assuming state convergence), proof of
   `Optimization.tendsto_zero_of_isInfiniteHorizonAdmissible_of_isDetectable` via Hurwitz variation
   of constants and tail-splitting Cauchy–Schwarz, infinite-horizon completion of squares, global
   optimality, and uniqueness (`LQRProblem.infiniteHorizon_lqr_theorem`).
2. **Parametric 1D, 2D Double-Integrator, and Unstabilizable Sharpness Witnesses**: closed-form
   1D parametric CARE/LQR witness (`Optimization.scalarLQR_closedForm_witness`), 2D
   double-integrator witness (`Optimization.doubleIntegratorLQR_witness`), and unstabilizable
   scalar sharpness witness (`Optimization.unstabilizableScalarLQR_sharpness`).

## Main declarations

- `Optimization.LQRProblem.existsUnique_posSemidef_isStabilizingCARE`,
  `Optimization.LQRProblem.stabilizingCARE`,
  `Optimization.LQRProblem.posSemidef_stabilizingCARE`,
  `Optimization.LQRProblem.isSymm_stabilizingCARE`,
  `Optimization.LQRProblem.isStabilizingCARE_stabilizingCARE`,
  `Optimization.LQRProblem.isCARE_stabilizingCARE`,
  `Optimization.LQRProblem.isHurwitzStable_closedLoop_stabilizingCARE`,
  `Optimization.LQRProblem.eq_stabilizingCARE_of_isStabilizingCARE`.
- `Optimization.IsInfiniteHorizonAdmissible`,
  `Optimization.isInfiniteHorizonAdmissible_def`,
  `Optimization.isInfiniteHorizonAdmissible_iff`,
  `Optimization.IsInfiniteHorizonAdmissible.of_hasDerivAt`,
  `Optimization.tendsto_zero_of_isInfiniteHorizonAdmissible_of_isDetectable`.
- `Optimization.LQRProblem.infiniteOptimalState`,
  `Optimization.LQRProblem.infiniteOptimalControl`,
  `Optimization.LQRProblem.isInfiniteHorizonAdmissible_infiniteOptimal`,
  `Optimization.LQRProblem.infiniteHorizonLQRCost_eq_completion_of_squares`,
  `Optimization.LQRProblem.infiniteHorizonLQRCost_infiniteOptimal`,
  `Optimization.LQRProblem.infiniteHorizonLQRCost_infiniteOptimal_le`,
  `Optimization.LQRProblem.infiniteHorizonLQRCost_eq_optimal_iff`,
  `Optimization.LQRProblem.infiniteHorizon_lqr_theorem`.
- `Optimization.scalarLQRProblem`, `Optimization.scalarCareValue`,
  `Optimization.scalarCareSolution`, `Optimization.scalarLQR_closedForm_witness`,
  `Optimization.doubleIntegratorLQRProblem`, `Optimization.doubleIntegratorCARESol`,
  `Optimization.doubleIntegratorLQR_witness`,
  `Optimization.unstabilizableScalarLQRProblem`, `Optimization.unstabilizableScalarLQR_sharpness`.
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Optimization

/-! ### Private Calculus, Quadratic Bound, and Integral Cauchy–Schwarz Helpers -/

section PrivateHelpers

private lemma posSemidef_quad_nonneg {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) (v : n → ℝ) : 0 ≤ v ⬝ᵥ (M *ᵥ v) := by
  simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg v

private lemma posDef_quad_eq_zero_iff {m : Type*} [Fintype m] {R : Matrix m m ℝ}
    (hR : R.PosDef) (v : m → ℝ) : v ⬝ᵥ (R *ᵥ v) = 0 ↔ v = 0 :=
  ⟨fun h ↦ hR.mulVec_injective
    (by simpa using hR.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h)),
    fun h ↦ by simp [h]⟩

private lemma transpose_mulVec_dotProduct {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix n m ℝ) (x : n → ℝ) (y : m → ℝ) : (Mᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]

private lemma continuousOn_matrix_of_hasDerivAt {m n : Type*} [Finite m] [Finite n]
    {P : ℝ → Matrix m n ℝ} {dP : ℝ → Matrix m n ℝ} {s : Set ℝ}
    (hd : ∀ t ∈ s, HasDerivAt P (dP t) t) : ContinuousOn P s := by
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ fun t ht ↦ ?_
  exact ((hasDerivAt_pi.mp (hasDerivAt_pi.mp (hd t ht) i) j).continuousAt).continuousWithinAt

private lemma quadForm_le_sum_abs_mul_norm_sq {n : Type*} [Fintype n]
    (M : Matrix n n ℝ) (v : n → ℝ) :
    v ⬝ᵥ (M *ᵥ v) ≤ (∑ i : n, ∑ j : n, |M i j|) * ‖v‖ ^ 2 := by
  calc v ⬝ᵥ (M *ᵥ v)
      = ∑ i : n, ∑ j : n, M i j * (v i * v j) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ i : n, ∑ j : n, |M i j| * ‖v‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans ?_
          rw [abs_mul, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc |v i| * |v j| ≤ ‖v‖ * ‖v‖ :=
                mul_le_mul (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i)
                  (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v j)
                  (abs_nonneg _) (norm_nonneg _)
            _ = ‖v‖ ^ 2 := (sq ‖v‖).symm
    _ = (∑ i : n, ∑ j : n, |M i j|) * ‖v‖ ^ 2 := by simp only [Finset.sum_mul]

private lemma hasDerivAt_matrix_mulVec {n m : Type*} [Finite n] [Fintype m]
    {A : ℝ → Matrix n m ℝ} {A' : Matrix n m ℝ} {v : ℝ → m → ℝ} {v' : m → ℝ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ A s *ᵥ v s) (A' *ᵥ v t + A t *ᵥ v') t := by
  let _ := Fintype.ofFinite n
  rw [hasDerivAt_pi]; intro i
  simpa only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.mul_apply, Finset.sum_add_distrib] using
    HasDerivAt.fun_sum fun j _ ↦
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hA i) j).mul (hasDerivAt_pi.mp hv j)

private lemma absContinuousOnInterval_entry {n : Type*} [Fintype n]
    {x : ℝ → n → ℝ} {a b : ℝ} (hx : AbsolutelyContinuousOnInterval x a b) (i : n) :
    AbsolutelyContinuousOnInterval (fun t ↦ x t i) a b :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ)
    i).lipschitzWith.comp_absolutelyContinuousOnInterval hx

private lemma absContinuousOnInterval_matrix_of_hasDerivAt {m n : Type*} [Finite m] [Finite n]
    {P : ℝ → Matrix m n ℝ} {dP : ℝ → Matrix m n ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt P (dP t) t)
    (hd_cont : ContinuousOn dP (Icc a b)) (i : m) (j : n) :
    AbsolutelyContinuousOnInterval (fun t ↦ P t i j) a b := by
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  have hP_cont : ContinuousOn (fun t ↦ P t i j) (uIcc a b) := by
    rw [uIcc_of_le hab]
    intro t ht
    exact ((hasDerivAt_pi.mp (hasDerivAt_pi.mp (hd t ht) i) j).continuousAt).continuousWithinAt
  have hd_int : IntervalIntegrable (fun t ↦ dP t i j) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact ((continuousOn_pi.mp (continuousOn_pi.mp hd_cont i) j)).integrableOn_Icc
  refine ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable (s := ∅)
    hP_cont countable_empty ?_ hd_int
  intro t ht
  rw [min_eq_left hab, max_eq_right hab] at ht
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp (hd t (Ioo_subset_Icc_self ht.1)) i) j

private lemma absContinuousOnInterval_sum {ι : Type*} {F : Type*}
    [NormedAddCommGroup F] (s : Finset ι) {f : ι → ℝ → F}
    {a b : ℝ} (hf : ∀ i ∈ s, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∑ i ∈ s, f i t) a b := by
  classical
  induction s using Finset.induction with
  | empty =>
      simpa using (LipschitzWith.const (0 : F)).lipschitzOnWith.absolutelyContinuousOnInterval
  | @insert i s hi ih =>
      have hsum : (fun t ↦ ∑ k ∈ insert i s, f k t) =
          fun t ↦ f i t + ∑ k ∈ s, f k t := by
        ext t; simp [Finset.sum_insert hi]
      rw [hsum]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma absContinuousOnInterval_pi_of_coord {n : Type*} [Fintype n]
    {f : ℝ → n → ℝ} {a b : ℝ} (hf : ∀ i : n, AbsolutelyContinuousOnInterval (fun t ↦ f t i) a b) :
    AbsolutelyContinuousOnInterval f a b := by
  classical
  have hsum : f = fun t ↦ ∑ i : n, (f t i) • (Pi.single i (1 : ℝ) : n → ℝ) := by
    ext t j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum]
  refine absContinuousOnInterval_sum Finset.univ fun i _ ↦ ?_
  exact (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
    (Pi.single i (1 : ℝ) : n → ℝ)).lipschitzWith.comp_absolutelyContinuousOnInterval (hf i)

open scoped Matrix.Norms.L2Operator in
private noncomputable def entryL2CLM {k : Type*} [Fintype k] [DecidableEq k] (i j : k) :
    Matrix k k ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := fun (A : Matrix k k ℝ) ↦ A i j,
       map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } : Matrix k k ℝ →ₗ[ℝ] ℝ) 1
    (fun A ↦ by
      change |A i j| ≤ 1 * ‖A‖
      rw [one_mul, ← Real.norm_eq_abs]
      exact Matrix.norm_apply_le_l2_opNorm A i j)

private lemma hasDerivAt_pi_l2Exp_sub {k : Type*} [Fintype k] [DecidableEq k]
    (M : Matrix k k ℝ) (t s : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ open scoped Matrix.Norms.L2Operator in NormedSpace.exp ((t - τ) • M))
      (-(open scoped Matrix.Norms.L2Operator in NormedSpace.exp ((t - s) • M) * M)) s := by
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  open scoped Matrix.Norms.L2Operator in
  have hexp : HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp ((t - τ) • M))
      (-(NormedSpace.exp ((t - s) • M) * M)) s := by
    let : NormedAlgebra ℚ (Matrix k k ℝ) := .restrictScalars ℚ ℝ _
    refine ((hasDerivAt_exp_smul_const M (t - s)).scomp s
      ((hasDerivAt_const s t).sub (hasDerivAt_id s))).congr_deriv ?_
    simp only [zero_sub, neg_smul, one_smul]
  exact (entryL2CLM i j).hasFDerivAt.comp_hasDerivAt s hexp

private lemma hasDerivAt_pi_l2Exp' {k : Type*} [Fintype k] [DecidableEq k]
    (M : Matrix k k ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ open scoped Matrix.Norms.L2Operator in NormedSpace.exp (s • M))
      (M * (open scoped Matrix.Norms.L2Operator in NormedSpace.exp (t • M))) t := by
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℚ (Matrix k k ℝ) := .restrictScalars ℚ ℝ _
  exact (entryL2CLM i j).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' M t)

private lemma intervalIntegral_mul_sq_le_sq_mul_sq {a b : ℝ} (hab : a ≤ b) {f h : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc a b)))
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Icc a b)))
    (hf2 : IntervalIntegrable (fun s ↦ (f s) ^ 2) volume a b)
    (hh2 : IntervalIntegrable (fun s ↦ (h s) ^ 2) volume a b) :
    (∫ s in a..b, f s * h s) ^ 2 ≤
      (∫ s in a..b, (f s) ^ 2) * (∫ s in a..b, (h s) ^ 2) := by
  have hfh : IntervalIntegrable (fun s ↦ f s * h s) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab] at hf2 hh2 ⊢
    refine (hf2.add hh2).mono' (hf_meas.mul hh_meas) ?_
    filter_upwards with s
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|f s| - |h s|), sq_abs (f s), sq_abs (h s)]
  set A := ∫ s in a..b, (f s) ^ 2
  set B := ∫ s in a..b, f s * h s
  set C := ∫ s in a..b, (h s) ^ 2
  have hC_nn : 0 ≤ C := intervalIntegral.integral_nonneg hab fun s _ ↦ sq_nonneg (h s)
  have hquad : ∀ r : ℝ, 0 ≤ A - 2 * r * B + r ^ 2 * C := fun r ↦ by
    have hnn : 0 ≤ ∫ s in a..b, (f s - r * h s) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun s _ ↦ sq_nonneg _
    have hexp : (fun s ↦ (f s - r * h s) ^ 2) =
        fun s ↦ (f s) ^ 2 - (2 * r) * (f s * h s) + r ^ 2 * (h s) ^ 2 := by
      ext s; ring
    rw [hexp, intervalIntegral.integral_add (hf2.sub (hfh.const_mul (2 * r)))
      (hh2.const_mul (r ^ 2)), intervalIntegral.integral_sub hf2 (hfh.const_mul (2 * r)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    linarith
  rcases eq_or_lt_of_le hC_nn with hC0 | hCpos
  · have hB0 : B = 0 := by
      by_contra hne
      have := hquad ((A + 1) / (2 * B))
      rw [← hC0, mul_zero, add_zero] at this
      have hcancel : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by field_simp
      linarith
    rw [hB0, ← hC0]; norm_num
  · have hspec := hquad (B / C)
    have hid : A - 2 * (B / C) * B + (B / C) ^ 2 * C = A - B ^ 2 / C := by field_simp; ring
    rw [hid] at hspec
    exact (div_le_iff₀ hCpos).mp (sub_nonneg.mp hspec)

private lemma intervalIntegral_exp_neg_two_mul_sub {α t a b : ℝ} (hα : 0 < α) :
    ∫ s in a..b, Real.exp (-(2 * α) * (t - s)) =
      (Real.exp (-(2 * α) * (t - b)) - Real.exp (-(2 * α) * (t - a))) / (2 * α) := by
  have hd : ∀ s ∈ uIcc a b,
      HasDerivAt (fun τ ↦ Real.exp (-(2 * α) * (t - τ)) / (2 * α))
        (Real.exp (-(2 * α) * (t - s))) s := fun s _ ↦ by
    have hinner : HasDerivAt (fun τ ↦ -(2 * α) * (t - τ)) (2 * α) s := by
      refine (((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-(2 * α))).congr_deriv ?_
      ring
    refine ((hinner.exp).div_const (2 * α)).congr_deriv ?_
    have hne : (2 * α) ≠ 0 := by positivity
    field_simp
  have hint : IntervalIntegrable (fun s ↦ Real.exp (-(2 * α) * (t - s))) volume a b :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable a b
  simpa only [sub_div] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint

private lemma mulVec_norm_sq_le {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix n m ℝ) (v : m → ℝ) :
    ‖M *ᵥ v‖ ^ 2 ≤ (∑ i : n, ∑ j : m, M i j ^ 2) * ∑ j : m, v j ^ 2 := by
  set C : ℝ := ∑ i : n, ∑ j : m, M i j ^ 2
  set S : ℝ := ∑ j : m, v j ^ 2
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnorm : ‖M *ᵥ v‖ ≤ Real.sqrt (C * S) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
    have hi_sq : ((M *ᵥ v) i) ^ 2 ≤ C * S := by
      rw [Matrix.mulVec, dotProduct]
      calc (∑ j : m, M i j * v j) ^ 2
          ≤ (∑ j : m, M i j ^ 2) * S := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) v
        _ ≤ C * S := by
            refine mul_le_mul_of_nonneg_right ?_ hS
            exact Finset.single_le_sum (f := fun i' ↦ ∑ j : m, M i' j ^ 2)
              (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hi_sq
  calc ‖M *ᵥ v‖ ^ 2 ≤ (Real.sqrt (C * S)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = C * S := Real.sq_sqrt (mul_nonneg hC hS)

open scoped Matrix.Norms.L2Operator in
private lemma norm_l2_mulVec_le {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (v : n → ℝ) :
    ‖M *ᵥ v‖ ≤ (Fintype.card n : ℝ) * ‖M‖ * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  calc ‖(M *ᵥ v) i‖ = |∑ j : n, M i j * v j| := by rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
    _ ≤ ∑ j : n, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : n, |M i j| * |v j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ _j : n, ‖M‖ * ‖v‖ := Finset.sum_le_sum fun j _ ↦
        mul_le_mul (by simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm M i j)
          (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v j)
          (abs_nonneg _) (norm_nonneg _)
    _ = (Fintype.card n : ℝ) * ‖M‖ * ‖v‖ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma posSemidef_fin_one_of_nonneg {q : ℝ} (hq : 0 ≤ q) :
    (Matrix.of (fun (_ _ : Fin 1) ↦ q)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, fun v ↦ ?_⟩
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_one]
  nlinarith [sq_nonneg (v 0)]

private lemma posDef_fin_one_of_pos {r : ℝ} (hr : 0 < r) :
    (Matrix.of (fun (_ _ : Fin 1) ↦ r)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, fun v hv ↦ ?_⟩
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_one]
  have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (by ext i; fin_cases i; exact h0)
  nlinarith [sq_pos_of_ne_zero hv0]

end PrivateHelpers

/-! ### 1. Infinite-Horizon LQR, Stabilizing CARE, Detectability, and Optimality -/

section InfiniteHorizonLQR

variable {n m : Type*} [Fintype n] [Fintype m]

namespace LQRProblem

section StabilizingCARE

variable [DecidableEq n] [DecidableEq m]

/-- **Existence and uniqueness of the stabilizing PSD CARE solution** for any stabilizable and
detectable LQR problem. -/
theorem existsUnique_posSemidef_isStabilizingCARE (prob : LQRProblem n m)
    (hstab : prob.IsStabilizable) (hdet : prob.IsDetectable) :
    ∃! P : Matrix n n ℝ, P.PosSemidef ∧ prob.IsStabilizingCARE P := by
  open scoped MatrixOrder Matrix.Norms.L2Operator in
  have hsqrt : (CFC.sqrt prob.Q)ᵀ * CFC.sqrt prob.Q = prob.Q := by
    have hsymm := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg prob.Q)).isHermitian.isSymm
    simpa only [hsymm.eq] using prob.hQ.sqrt_mul_transpose_sqrt
  have hdetC := prob.isDetectable_iff_sqrt.mp hdet
  have hex := Matrix.existsUnique_isStabilizingCARE_of_isContinuousStabilizable prob.hR hstab hdetC
  simpa only [hsqrt, isStabilizingCARE_def] using hex

/-- Unique stabilizing PSD CARE solution of a stabilizable and detectable LQR problem. -/
noncomputable def stabilizingCARE (prob : LQRProblem n m)
    (hstab : prob.IsStabilizable) (hdet : prob.IsDetectable) : Matrix n n ℝ :=
  (prob.existsUnique_posSemidef_isStabilizingCARE hstab hdet).exists.choose

theorem posSemidef_stabilizingCARE (prob : LQRProblem n m)
    (hstab : prob.IsStabilizable) (hdet : prob.IsDetectable) :
    (prob.stabilizingCARE hstab hdet).PosSemidef :=
  (prob.existsUnique_posSemidef_isStabilizingCARE hstab hdet).exists.choose_spec.1

theorem isSymm_stabilizingCARE (prob : LQRProblem n m)
    (hstab : prob.IsStabilizable) (hdet : prob.IsDetectable) :
    (prob.stabilizingCARE hstab hdet).IsSymm :=
  (prob.posSemidef_stabilizingCARE hstab hdet).isHermitian.isSymm

theorem isStabilizingCARE_stabilizingCARE (prob : LQRProblem n m)
    (hstab : prob.IsStabilizable) (hdet : prob.IsDetectable) :
    prob.IsStabilizingCARE (prob.stabilizingCARE hstab hdet) :=
  (prob.existsUnique_posSemidef_isStabilizingCARE hstab hdet).exists.choose_spec.2

theorem isCARE_stabilizingCARE (prob : LQRProblem n m)
    (hstab : prob.IsStabilizable) (hdet : prob.IsDetectable) :
    prob.IsCARE (prob.stabilizingCARE hstab hdet) :=
  (prob.isStabilizingCARE_iff _).mp (prob.isStabilizingCARE_stabilizingCARE hstab hdet) |>.1

theorem isHurwitzStable_closedLoop_stabilizingCARE (prob : LQRProblem n m)
    (hstab : prob.IsStabilizable) (hdet : prob.IsDetectable) :
    (prob.closedLoop (prob.stabilizingCARE hstab hdet)).IsHurwitzStable :=
  (prob.isStabilizingCARE_stabilizingCARE hstab hdet).isHurwitzStable_closedLoop

theorem eq_stabilizingCARE_of_isStabilizingCARE (prob : LQRProblem n m)
    (hstab : prob.IsStabilizable) (hdet : prob.IsDetectable) {P : Matrix n n ℝ}
    (hP : prob.IsStabilizingCARE P) :
    P = prob.stabilizingCARE hstab hdet :=
  Matrix.eq_of_isStabilizingCARE prob.isSymm_R hP
    (prob.isStabilizingCARE_stabilizingCARE hstab hdet)

end StabilizingCARE

end LQRProblem

/-- Admissibility predicate for an infinite-horizon controlled trajectory `(x, u)` on `[0, ∞)`:
`(x, u)` is finite-horizon admissible on every `[0, T]` (`T ≥ 0`) and has `L¹([0, ∞))`-integrable
stage cost `lqrStageCost prob (x t) (u t)`. Importantly, `Tendsto x atTop (𝓝 0)` is *not* assumed;
under detectability it is a theorem (`tendsto_zero_of_isInfiniteHorizonAdmissible_of_isDetectable`).
-/
def IsInfiniteHorizonAdmissible (prob : LQRProblem n m) (x₀ : n → ℝ)
    (x : ℝ → n → ℝ) (u : ℝ → m → ℝ) : Prop :=
  (∀ T : ℝ, 0 ≤ T → IsFiniteHorizonAdmissible prob T x₀ x u) ∧
    IntegrableOn (fun t ↦ lqrStageCost prob (x t) (u t)) (Set.Ici 0) volume

/-- Definitional unfolding of `Optimization.IsInfiniteHorizonAdmissible`. -/
theorem isInfiniteHorizonAdmissible_def (prob : LQRProblem n m) (x₀ : n → ℝ)
    (x : ℝ → n → ℝ) (u : ℝ → m → ℝ) :
    IsInfiniteHorizonAdmissible prob x₀ x u =
      ((∀ T : ℝ, 0 ≤ T → IsFiniteHorizonAdmissible prob T x₀ x u) ∧
        IntegrableOn (fun t ↦ lqrStageCost prob (x t) (u t)) (Set.Ici 0) volume) := by
  unfold IsInfiniteHorizonAdmissible; rfl

/-- Characterization of `Optimization.IsInfiniteHorizonAdmissible`. -/
@[simp, grind =]
theorem isInfiniteHorizonAdmissible_iff (prob : LQRProblem n m) (x₀ : n → ℝ)
    (x : ℝ → n → ℝ) (u : ℝ → m → ℝ) :
    IsInfiniteHorizonAdmissible prob x₀ x u ↔
      (∀ T : ℝ, 0 ≤ T → IsFiniteHorizonAdmissible prob T x₀ x u) ∧
        IntegrableOn (fun t ↦ lqrStageCost prob (x t) (u t)) (Set.Ici 0) volume := by
  rw [isInfiniteHorizonAdmissible_def]

/-- Classical constructor for `Optimization.IsInfiniteHorizonAdmissible` from global `HasDerivAt`,
continuous trajectories and controls on `[0, ∞)`, and `L¹([0, ∞))` stage cost. -/
theorem IsInfiniteHorizonAdmissible.of_hasDerivAt {prob : LQRProblem n m} {x₀ : n → ℝ}
    {x : ℝ → n → ℝ} {u : ℝ → m → ℝ} (hx0 : x 0 = x₀)
    (hx_cont : ContinuousOn x (Set.Ici 0)) (hu_cont : ContinuousOn u (Set.Ici 0))
    (hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt x (prob.A *ᵥ x t + prob.B *ᵥ u t) t)
    (hint : IntegrableOn (fun t ↦ lqrStageCost prob (x t) (u t)) (Set.Ici 0) volume) :
    IsInfiniteHorizonAdmissible prob x₀ x u :=
  ⟨fun _ hT ↦ IsFiniteHorizonAdmissible.of_hasDerivAt hT hx0
      (hx_cont.mono Icc_subset_Ici_self) (hu_cont.mono Icc_subset_Ici_self)
      fun t ht ↦ hderiv t ht.1,
    hint⟩

private lemma lqr_residual_g_l2_integrable (prob : LQRProblem n m) {C : Matrix n n ℝ}
    (hC : Cᵀ * C = prob.Q) (L : Matrix n n ℝ) {x₀ : n → ℝ} {x : ℝ → n → ℝ} {u : ℝ → m → ℝ}
    (hadm : IsInfiniteHorizonAdmissible prob x₀ x u) :
    let g := fun t ↦ prob.B *ᵥ u t - L *ᵥ (C *ᵥ x t)
    AEStronglyMeasurable g (volume.restrict (Set.Ici 0)) ∧
      IntegrableOn (fun t ↦ ‖g t‖ ^ 2) (Set.Ici 0) volume ∧
      ∀ T : ℝ, 0 ≤ T → IntegrableOn g (Icc 0 T) volume := by
  classical
  intro g
  obtain ⟨a, _, ha_pos, _, ha_lb⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (fun _ : Unit ↦ prob.R) continuous_const
      (fun _ ↦ prob.hR)
  have hu_sq_le : ∀ t : ℝ, ∑ j : m, (u t j) ^ 2 ≤ a⁻¹ * (u t ⬝ᵥ (prob.R *ᵥ u t)) := fun t ↦ by
    let ξ : EuclideanSpace ℝ m := (EuclideanSpace.equiv m ℝ).symm (u t)
    have hnorm : ‖ξ‖ ^ 2 = ∑ j : m, (u t j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [ξ, EuclideanSpace.equiv, Real.norm_eq_abs, sq_abs]; rfl
    have hq : prob.R.toQuadraticForm' ξ = u t ⬝ᵥ (prob.R *ᵥ u t) := by
      rw [Matrix.toQuadraticForm'_apply]; rfl
    have hbound := (ha_lb () ξ).1
    rw [hnorm, hq] at hbound
    exact (le_inv_mul_iff₀ ha_pos).mpr hbound
  have hCx_sq_eq : ∀ t : ℝ, ∑ k : n, (C *ᵥ x t) k ^ 2 = x t ⬝ᵥ (prob.Q *ᵥ x t) := fun t ↦ by
    have hdot : (C *ᵥ x t) ⬝ᵥ (C *ᵥ x t) = x t ⬝ᵥ ((Cᵀ * C) *ᵥ x t) := by
      rw [← Matrix.mulVec_mulVec, dotProduct_comm (x t), transpose_mulVec_dotProduct]
    simpa only [hC, dotProduct, ← sq] using hdot
  let CB : ℝ := ∑ i : n, ∑ j : m, prob.B i j ^ 2
  let CL : ℝ := ∑ i : n, ∑ k : n, L i k ^ 2
  let Kg : ℝ := 2 * CB * a⁻¹ + 2 * CL
  have hg_sq_le : ∀ t : ℝ, ‖g t‖ ^ 2 ≤ lqrStageCost prob (x t) (u t) * Kg := fun t ↦ by
    have hBu_le : ‖prob.B *ᵥ u t‖ ^ 2 ≤ CB * a⁻¹ * (u t ⬝ᵥ (prob.R *ᵥ u t)) :=
      (mulVec_norm_sq_le prob.B (u t)).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hu_sq_le t)
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hLC_le : ‖L *ᵥ (C *ᵥ x t)‖ ^ 2 ≤ CL * (x t ⬝ᵥ (prob.Q *ᵥ x t)) := by
      rw [← hCx_sq_eq t]; exact mulVec_norm_sq_le L (C *ᵥ x t)
    have hsq : ‖g t‖ ^ 2 ≤ 2 * ‖prob.B *ᵥ u t‖ ^ 2 + 2 * ‖L *ᵥ (C *ᵥ x t)‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
        (by nlinarith [sq_nonneg (‖prob.B *ᵥ u t‖ - ‖L *ᵥ (C *ᵥ x t)‖)])
    have hQx_nn : 0 ≤ x t ⬝ᵥ (prob.Q *ᵥ x t) := posSemidef_quad_nonneg prob.hQ (x t)
    have huRu_nn : 0 ≤ u t ⬝ᵥ (prob.R *ᵥ u t) := posSemidef_quad_nonneg prob.hR.posSemidef (u t)
    have hCB_nn : 0 ≤ CB * a⁻¹ := by positivity
    have hCL_nn : 0 ≤ CL := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [lqrStageCost_apply]; nlinarith
  have hg_meas_icc : ∀ N : ℕ, AEStronglyMeasurable g (volume.restrict (Icc 0 (N : ℝ))) := fun N ↦ by
    have hN := hadm.1 N (Nat.cast_nonneg N)
    have hx_cont : ContinuousOn x (Icc 0 (N : ℝ)) := by
      simpa only [uIcc_of_le (Nat.cast_nonneg N)] using
        hN.absolutelyContinuousOnInterval.continuousOn
    have hBu_cont : Continuous (fun v : m → ℝ ↦ prob.B *ᵥ v) :=
      continuous_const.matrix_mulVec continuous_id
    have hLC_cont : Continuous (fun v : n → ℝ ↦ L *ᵥ (C *ᵥ v)) :=
      continuous_const.matrix_mulVec (continuous_const.matrix_mulVec continuous_id)
    exact (hBu_cont.comp_aestronglyMeasurable hN.aestronglyMeasurable_control).sub
      ((hLC_cont.comp_continuousOn hx_cont).aestronglyMeasurable measurableSet_Icc)
  have hIci_eq : Set.Ici (0 : ℝ) = ⋃ N : ℕ, Icc 0 (N : ℝ) := by
    ext t; simp only [mem_Ici, mem_iUnion, mem_Icc]
    exact ⟨fun ht ↦ let ⟨N, hN⟩ := exists_nat_ge t; ⟨N, ht, hN⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ici 0)) := by
    rw [hIci_eq, aestronglyMeasurable_iUnion_iff]; exact hg_meas_icc
  have hg_sq_int : IntegrableOn (fun t ↦ ‖g t‖ ^ 2) (Set.Ici 0) := by
    refine (hadm.2.mul_const Kg).mono' (hg_meas.norm.pow 2) ?_
    filter_upwards with t; rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hg_sq_le t
  refine ⟨hg_meas, hg_sq_int, fun T hT ↦ ?_⟩
  obtain ⟨N, hTN⟩ := exists_nat_ge T
  have hg_mT : AEStronglyMeasurable g (volume.restrict (Icc 0 T)) :=
    (hg_meas_icc N).mono_measure (Measure.restrict_mono (Icc_subset_Icc_right hTN) le_rfl)
  have hdom : IntegrableOn (fun t ↦ (1 : ℝ) + ‖g t‖ ^ 2) (Icc 0 T) :=
    continuousOn_const.integrableOn_Icc.add (hg_sq_int.mono_set Icc_subset_Ici_self)
  exact hdom.mono' hg_mT (Eventually.of_forall fun t ↦ by
    nlinarith [sq_nonneg (‖g t‖ - 1), norm_nonneg (g t)])

private lemma lqr_observer_variation_of_constants [DecidableEq n] (A_det : Matrix n n ℝ)
    {x₀ : n → ℝ} {x : ℝ → n → ℝ} {g : ℝ → n → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hx0 : x 0 = x₀) (hx_ac : AbsolutelyContinuousOnInterval x 0 t)
    (hx_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 t), HasDerivAt x (A_det *ᵥ x s + g s) s) :
    x t = (open scoped Matrix.Norms.L2Operator in NormedSpace.exp (t • A_det)) *ᵥ x₀ +
      ∫ s in (0 : ℝ)..t,
        (open scoped Matrix.Norms.L2Operator in NormedSpace.exp ((t - s) • A_det)) *ᵥ g s := by
  let Φ : ℝ → Matrix n n ℝ := fun s ↦
    open scoped Matrix.Norms.L2Operator in NormedSpace.exp ((t - s) • A_det)
  have hΦ_deriv : ∀ s : ℝ, HasDerivAt Φ (-(Φ s * A_det)) s :=
    fun s ↦ hasDerivAt_pi_l2Exp_sub A_det t s
  have hΦ_cont : ContinuousOn Φ (Icc 0 t) :=
    continuousOn_matrix_of_hasDerivAt fun s _ ↦ hΦ_deriv s
  have hΦ'_cont : ContinuousOn (fun s ↦ -(Φ s * A_det)) (Icc 0 t) :=
    ((continuous_id.matrix_mul continuous_const).neg).comp_continuousOn hΦ_cont
  have hΦ_entry : ∀ i j : n, AbsolutelyContinuousOnInterval (fun s ↦ Φ s i j) 0 t :=
    absContinuousOnInterval_matrix_of_hasDerivAt ht (fun s _ ↦ hΦ_deriv s) hΦ'_cont
  have hφ_ac : AbsolutelyContinuousOnInterval (fun τ ↦ Φ τ *ᵥ x τ) 0 t :=
    absContinuousOnInterval_pi_of_coord fun i ↦
      absContinuousOnInterval_sum Finset.univ fun j _ ↦
        (hΦ_entry i j).mul (absContinuousOnInterval_entry hx_ac j)
  have hφ_deriv : ∀ᵐ s, s ∈ uIoc 0 t → HasDerivAt (fun τ ↦ Φ τ *ᵥ x τ) (Φ s *ᵥ g s) s := by
    rw [uIoc_of_le ht]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hx_deriv] with s hsx hs
    refine (hasDerivAt_matrix_mulVec (hΦ_deriv s) (hsx (Ioc_subset_Icc_self hs))).congr_deriv ?_
    rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add]; abel
  have hftc := hφ_ac.integral_eq_sub_of_ae_hasDerivAt hφ_deriv
  have hφt : Φ t *ᵥ x t = x t := by open scoped Matrix.Norms.L2Operator in simp [Φ]
  have hφ0 : Φ 0 *ᵥ x 0 =
      (open scoped Matrix.Norms.L2Operator in NormedSpace.exp (t • A_det)) *ᵥ x₀ := by
    simp [Φ, hx0]
  rw [hφt, hφ0] at hftc
  exact eq_add_of_sub_eq' hftc.symm

private lemma lqr_hurwitz_convolution_bound [DecidableEq n] (A_det : Matrix n n ℝ)
    (hHurw : A_det.IsHurwitzStable) (x₀ : n → ℝ) {g : ℝ → n → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ici 0)))
    (hg_sq_int : IntegrableOn (fun s ↦ ‖g s‖ ^ 2) (Set.Ici 0))
    (hg_int_icc : ∀ T : ℝ, 0 ≤ T → IntegrableOn g (Icc 0 T)) :
    ∃ K₁ α : ℝ, 0 ≤ K₁ ∧ 0 < α ∧
      ∀ t : ℝ, 0 ≤ t →
        ‖(open scoped Matrix.Norms.L2Operator in NormedSpace.exp (t • A_det)) *ᵥ x₀ +
          ∫ s in (0 : ℝ)..t,
            (open scoped Matrix.Norms.L2Operator in NormedSpace.exp ((t - s) • A_det)) *ᵥ g s‖ ≤
          K₁ * Real.exp (-α * t) * ‖x₀‖ +
            K₁ * Real.sqrt ((∫ s in Set.Ici (0 : ℝ), ‖g s‖ ^ 2) / (2 * α) * Real.exp (-α * t)) +
            K₁ * Real.sqrt ((1 / (2 * α)) * ∫ s in Set.Ici (t / 2), ‖g s‖ ^ 2) := by
  obtain ⟨K, α, hK, hα, hdecay⟩ := hHurw.exists_l2_opNorm_exp_smul_le
  set K₁ : ℝ := (Fintype.card n : ℝ) * K
  have hK₁ : 0 ≤ K₁ := by positivity
  have hexp_mulVec : ∀ {r : ℝ}, 0 ≤ r → ∀ v : n → ℝ,
      ‖(open scoped Matrix.Norms.L2Operator in NormedSpace.exp (r • A_det)) *ᵥ v‖ ≤
        K₁ * Real.exp (-α * r) * ‖v‖ := fun {r} hr v ↦ by
    calc ‖(open scoped Matrix.Norms.L2Operator in NormedSpace.exp (r • A_det)) *ᵥ v‖
        ≤ (Fintype.card n : ℝ) *
            (open scoped Matrix.Norms.L2Operator in ‖NormedSpace.exp (r • A_det)‖) * ‖v‖ :=
          norm_l2_mulVec_le _ _
      _ ≤ (Fintype.card n : ℝ) * (K * Real.exp (-α * r)) * ‖v‖ := by gcongr; exact hdecay r hr
      _ = K₁ * Real.exp (-α * r) * ‖v‖ := by dsimp [K₁]; ring
  set G_tot : ℝ := ∫ s in Set.Ici (0 : ℝ), ‖g s‖ ^ 2
  have hG_nn : 0 ≤ G_tot := setIntegral_nonneg measurableSet_Ici fun _ _ ↦ sq_nonneg _
  refine ⟨K₁, α, hK₁, hα, fun t ht ↦ ?_⟩
  let Φ : ℝ → Matrix n n ℝ := fun s ↦
    open scoped Matrix.Norms.L2Operator in NormedSpace.exp ((t - s) • A_det)
  have hΦ_entry : ∀ i j : n, Continuous (fun s ↦ Φ s i j) := fun i j ↦
    continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_pi_l2Exp_sub A_det t s) i) j).continuousAt
  have hΦg_int : IntervalIntegrable (fun s ↦ Φ s *ᵥ g s) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    have hg_t := hg_int_icc t ht
    have hmulVec_eq : (fun s ↦ Φ s *ᵥ g s) =
        fun s ↦ ∑ i : n, ∑ j : n, (Φ s i j * g s j) • (Pi.single i (1 : ℝ) : n → ℝ) := by
      ext s i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]
    have hmeas_t : AEStronglyMeasurable (fun s ↦ Φ s *ᵥ g s) (volume.restrict (Icc 0 t)) := by
      classical
      rw [hmulVec_eq]
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
      exact (((hΦ_entry i j).aestronglyMeasurable).mul
        ((continuous_apply j).comp_aestronglyMeasurable hg_t.aestronglyMeasurable)).smul_const _
    refine (hg_t.norm.const_mul K₁).mono' hmeas_t ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hexp_le : Real.exp (-α * (t - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
    calc ‖Φ s *ᵥ g s‖ ≤ K₁ * Real.exp (-α * (t - s)) * ‖g s‖ :=
          hexp_mulVec (sub_nonneg.mpr hs.2) (g s)
      _ ≤ K₁ * 1 * ‖g s‖ := by gcongr
      _ = K₁ * ‖g s‖ := by ring
  have hsplit : (∫ s in (0 : ℝ)..t, Φ s *ᵥ g s) =
      (∫ s in (0 : ℝ)..(t / 2), Φ s *ᵥ g s) + (∫ s in (t / 2)..t, Φ s *ᵥ g s) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hΦg_int.mono_set (by
        rw [uIcc_of_le ht, uIcc_of_le (by linarith)]
        exact Icc_subset_Icc_right (by linarith)))
      (hΦg_int.mono_set (by
        rw [uIcc_of_le ht, uIcc_of_le (by linarith)]
        exact Icc_subset_Icc_left (by linarith)))).symm
  have hce : Continuous (fun s ↦ Real.exp (-α * (t - s))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hJ_int : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t →
      IntervalIntegrable (fun s ↦ Real.exp (-α * (t - s)) * ‖g s‖) volume a b :=
    fun a b ha hab hbt ↦
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        ((hg_int_icc t ht).mono_set (Icc_subset_Icc ha hbt)).norm).continuousOn_mul
        hce.continuousOn
  have hnorm_half : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t →
      ‖∫ s in a..b, Φ s *ᵥ g s‖ ≤ K₁ * ∫ s in a..b, Real.exp (-α * (t - s)) * ‖g s‖ :=
    fun a b ha hab hbt ↦ by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.norm_integral_le_of_norm_le hab ?_
        ((hJ_int a b ha hab hbt).const_mul K₁)
      filter_upwards with s hs
      linarith [hexp_mulVec (sub_nonneg.mpr (hs.2.trans hbt)) (g s)]
  have hnorm1 := hnorm_half 0 (t / 2) le_rfl (by linarith) (by linarith)
  have hnorm2 := hnorm_half (t / 2) t (by linarith) (by linarith) le_rfl
  have hexp_sq : (fun s ↦ (Real.exp (-α * (t - s))) ^ 2) =
      fun s ↦ Real.exp (-(2 * α) * (t - s)) := by
    ext s; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hcs_sq : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      (∫ s in a..b, Real.exp (-α * (t - s)) * ‖g s‖) ^ 2 ≤
        (∫ s in a..b, (Real.exp (-α * (t - s))) ^ 2) * (∫ s in a..b, ‖g s‖ ^ 2) :=
    fun {a b} ha hab ↦ intervalIntegral_mul_sq_le_sq_mul_sq hab
      (hce.continuousOn.aestronglyMeasurable measurableSet_Icc)
      (hg_meas.norm.mono_measure
        (Measure.restrict_mono (fun _ (hs : _ ∈ Icc a b) ↦ ha.trans hs.1) le_rfl))
      ((hce.pow 2).intervalIntegrable a b)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (hg_sq_int.mono_set fun _ hs ↦ le_trans ha hs.1))
  have hcs1 : (∫ s in (0 : ℝ)..(t / 2), Real.exp (-α * (t - s)) * ‖g s‖) ^ 2 ≤
      (G_tot / (2 * α)) * Real.exp (-α * t) := by
    have he_val : ∫ s in (0 : ℝ)..(t / 2), (Real.exp (-α * (t - s))) ^ 2 ≤
        Real.exp (-α * t) / (2 * α) := by
      rw [hexp_sq, intervalIntegral_exp_neg_two_mul_sub hα,
        show -(2 * α) * (t - t / 2) = -α * t by ring]
      exact div_le_div_of_nonneg_right (by linarith [Real.exp_nonneg (-(2 * α) * (t - 0))])
        (by positivity)
    have hg_val : ∫ s in (0 : ℝ)..(t / 2), ‖g s‖ ^ 2 ≤ G_tot := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_mono_set hg_sq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self))
    exact (hcs_sq le_rfl (by linarith)).trans ((mul_le_mul he_val hg_val
      (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _)
      (by positivity)).trans_eq (by ring))
  have hcs2 : (∫ s in (t / 2)..t, Real.exp (-α * (t - s)) * ‖g s‖) ^ 2 ≤
      (1 / (2 * α)) * ∫ s in Set.Ici (t / 2), ‖g s‖ ^ 2 := by
    have he_val : ∫ s in (t / 2)..t, (Real.exp (-α * (t - s))) ^ 2 ≤ 1 / (2 * α) := by
      rw [hexp_sq, intervalIntegral_exp_neg_two_mul_sub hα,
        show -(2 * α) * (t - t) = 0 by ring, Real.exp_zero]
      exact div_le_div_of_nonneg_right
        (by linarith [Real.exp_nonneg (-(2 * α) * (t - t / 2))]) (by positivity)
    have hg_val : ∫ s in (t / 2)..t, ‖g s‖ ^ 2 ≤ ∫ s in Set.Ici (t / 2), ‖g s‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_mono_set (hg_sq_int.mono_set (Ici_subset_Ici.mpr (by linarith)))
        (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall fun _ h ↦ h.1.le)
    exact (hcs_sq (by linarith) (by linarith)).trans (mul_le_mul he_val hg_val
      (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _) (by positivity))
  have hJ_sqrt : ∀ {a b B : ℝ}, a ≤ b →
      (∫ s in a..b, Real.exp (-α * (t - s)) * ‖g s‖) ^ 2 ≤ B →
      ∫ s in a..b, Real.exp (-α * (t - s)) * ‖g s‖ ≤ Real.sqrt B := fun hab hle ↦ by
    rw [← Real.sqrt_sq (intervalIntegral.integral_nonneg hab
      fun _ _ ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))]
    exact Real.sqrt_le_sqrt hle
  have hJ1_le := hJ_sqrt (by linarith : (0 : ℝ) ≤ t / 2) hcs1
  have hJ2_le := hJ_sqrt (by linarith : t / 2 ≤ t) hcs2
  calc ‖(open scoped Matrix.Norms.L2Operator in NormedSpace.exp (t • A_det)) *ᵥ x₀ +
          ∫ s in (0 : ℝ)..t, Φ s *ᵥ g s‖
      ≤ ‖(open scoped Matrix.Norms.L2Operator in NormedSpace.exp (t • A_det)) *ᵥ x₀‖ +
          (‖∫ s in (0 : ℝ)..(t / 2), Φ s *ᵥ g s‖ + ‖∫ s in (t / 2)..t, Φ s *ᵥ g s‖) := by
        rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ K₁ * Real.exp (-α * t) * ‖x₀‖ +
          (K₁ * Real.sqrt (G_tot / (2 * α) * Real.exp (-α * t)) +
            K₁ * Real.sqrt ((1 / (2 * α)) * ∫ s in Set.Ici (t / 2), ‖g s‖ ^ 2)) := by
        gcongr
        · exact hexp_mulVec ht x₀
        · exact hnorm1.trans (mul_le_mul_of_nonneg_left hJ1_le hK₁)
        · exact hnorm2.trans (mul_le_mul_of_nonneg_left hJ2_le hK₁)
    _ = _ := by ring

/-- **Detectability forces asymptotic state convergence of finite-cost trajectories**: if
`(prob.A, prob.Q)` is detectable and `(x, u)` is infinite-horizon admissible (so `J_∞(x, u) < ∞`),
then `Tendsto x atTop (𝓝 0)` via observer shift `A_det = A + L C`, variation of constants, and
`L²` Cauchy–Schwarz tail splitting. -/
theorem tendsto_zero_of_isInfiniteHorizonAdmissible_of_isDetectable [DecidableEq n]
    (prob : LQRProblem n m) (hdet : prob.IsDetectable) {x₀ : n → ℝ} {x : ℝ → n → ℝ}
    {u : ℝ → m → ℝ} (hadm : IsInfiniteHorizonAdmissible prob x₀ x u) :
    Tendsto x atTop (𝓝 0) := by
  obtain ⟨C, hC, L, hHurw⟩ := hdet
  set A_det : Matrix n n ℝ := prob.A + L * C
  let g : ℝ → n → ℝ := fun t ↦ prob.B *ᵥ u t - L *ᵥ (C *ᵥ x t)
  obtain ⟨hg_meas, hg_sq_int, hg_int_icc⟩ := lqr_residual_g_l2_integrable prob hC L hadm
  obtain ⟨K₁, α, _, hα, hconv⟩ :=
    lqr_hurwitz_convolution_bound A_det hHurw x₀ hg_meas hg_sq_int hg_int_icc
  set G_tot : ℝ := ∫ s in Set.Ici (0 : ℝ), ‖g s‖ ^ 2
  have hbound : ∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤
      K₁ * Real.exp (-α * t) * ‖x₀‖ + K₁ * Real.sqrt (G_tot / (2 * α) * Real.exp (-α * t)) +
        K₁ * Real.sqrt ((1 / (2 * α)) * ∫ s in Set.Ici (t / 2), ‖g s‖ ^ 2) := fun t ht ↦ by
    have hadm_t := hadm.1 t ht
    have hderiv : ∀ᵐ s ∂volume.restrict (Icc 0 t), HasDerivAt x (A_det *ᵥ x s + g s) s := by
      filter_upwards [hadm_t.ae_hasDerivAt] with s hs
      have hrhs : prob.A *ᵥ x s + prob.B *ᵥ u s = A_det *ᵥ x s + g s := by
        dsimp [A_det, g]; rw [Matrix.add_mulVec, Matrix.mulVec_mulVec]; abel
      exact hrhs ▸ hs
    rw [lqr_observer_variation_of_constants A_det ht hadm_t.initial
      hadm_t.absolutelyContinuousOnInterval hderiv]
    exact hconv t ht
  refine squeeze_zero_norm' (a := fun t : ℝ ↦
      K₁ * Real.exp (-α * t) * ‖x₀‖ + K₁ * Real.sqrt (G_tot / (2 * α) * Real.exp (-α * t)) +
        K₁ * Real.sqrt ((1 / (2 * α)) * ∫ s in Set.Ici (t / 2), ‖g s‖ ^ 2)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hbound t ht
  · have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
    have h1 : Tendsto (fun t : ℝ ↦ K₁ * Real.exp (-α * t) * ‖x₀‖) atTop (𝓝 0) := by
      simpa using (hexp_lim.const_mul K₁).mul_const ‖x₀‖
    have h2 : Tendsto (fun t : ℝ ↦ K₁ * Real.sqrt (G_tot / (2 * α) * Real.exp (-α * t)))
        atTop (𝓝 0) := by
      simpa using ((hexp_lim.const_mul (G_tot / (2 * α))).sqrt).const_mul K₁
    have htail : Tendsto (fun t : ℝ ↦ ∫ s in Set.Ici (t / 2), ‖g s‖ ^ 2) atTop (𝓝 0) :=
      MeasureTheory.tendsto_integral_Ici_zero
        (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    have h3 : Tendsto
        (fun t : ℝ ↦ K₁ * Real.sqrt ((1 / (2 * α)) * ∫ s in Set.Ici (t / 2), ‖g s‖ ^ 2))
        atTop (𝓝 0) := by
      simpa using ((htail.const_mul (1 / (2 * α))).sqrt).const_mul K₁
    simpa using (h1.add h2).add h3

namespace LQRProblem

section InfiniteOptimalConstruction

variable [DecidableEq n] [DecidableEq m]

/-- Unique infinite-horizon optimal closed-loop state trajectory `exp (t • A_cl) *ᵥ x₀` for a
stabilizable and detectable LQR problem. -/
@[expose] noncomputable def infiniteOptimalState (prob : LQRProblem n m)
    (hstab : prob.IsStabilizable) (hdet : prob.IsDetectable) (x₀ : n → ℝ) (t : ℝ) : n → ℝ :=
  (open scoped Matrix.Norms.L2Operator in
    NormedSpace.exp (t • prob.closedLoop (prob.stabilizingCARE hstab hdet))) *ᵥ x₀

theorem infiniteOptimalState_def (prob : LQRProblem n m)
    (hstab : prob.IsStabilizable) (hdet : prob.IsDetectable) (x₀ : n → ℝ) :
    prob.infiniteOptimalState hstab hdet x₀ = fun t ↦
      (open scoped Matrix.Norms.L2Operator in
        NormedSpace.exp (t • prob.closedLoop (prob.stabilizingCARE hstab hdet))) *ᵥ x₀ := rfl

@[simp, grind =]
theorem infiniteOptimalState_zero (prob : LQRProblem n m)
    (hstab : prob.IsStabilizable) (hdet : prob.IsDetectable) (x₀ : n → ℝ) :
    prob.infiniteOptimalState hstab hdet x₀ 0 = x₀ := by
  open scoped Matrix.Norms.L2Operator in
  simp [infiniteOptimalState_def]

theorem hasDerivAt_infiniteOptimalState (prob : LQRProblem n m)
    (hstab : prob.IsStabilizable) (hdet : prob.IsDetectable) (x₀ : n → ℝ) (t : ℝ) :
    HasDerivAt (prob.infiniteOptimalState hstab hdet x₀)
      (prob.closedLoop (prob.stabilizingCARE hstab hdet) *ᵥ
        prob.infiniteOptimalState hstab hdet x₀ t) t := by
  let A_cl := prob.closedLoop (prob.stabilizingCARE hstab hdet)
  have hd := hasDerivAt_matrix_mulVec (hasDerivAt_pi_l2Exp' A_cl t) (hasDerivAt_const t x₀)
  refine hd.congr_deriv ?_
  rw [Matrix.mulVec_zero, add_zero, ← Matrix.mulVec_mulVec]; rfl

theorem continuous_infiniteOptimalState (prob : LQRProblem n m)
    (hstab : prob.IsStabilizable) (hdet : prob.IsDetectable) (x₀ : n → ℝ) :
    Continuous (prob.infiniteOptimalState hstab hdet x₀) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (prob.hasDerivAt_infiniteOptimalState hstab hdet x₀ t).continuousAt

theorem exists_exp_decay_infiniteOptimalState (prob : LQRProblem n m)
    (hstab : prob.IsStabilizable) (hdet : prob.IsDetectable) (x₀ : n → ℝ) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ t : ℝ, 0 ≤ t → ‖prob.infiniteOptimalState hstab hdet x₀ t‖ ≤ C * Real.exp (-α * t) := by
  obtain ⟨K, α, hK, hα, hdecay⟩ :=
    (prob.isHurwitzStable_closedLoop_stabilizingCARE hstab hdet).exists_l2_opNorm_exp_smul_le
  let C : ℝ := ((Fintype.card n : ℝ) * K * ‖x₀‖) + 1
  refine ⟨C, α, by positivity, hα, fun t ht ↦ ?_⟩
  calc ‖prob.infiniteOptimalState hstab hdet x₀ t‖
      ≤ (Fintype.card n : ℝ) *
          (open scoped Matrix.Norms.L2Operator in
            ‖NormedSpace.exp (t • prob.closedLoop (prob.stabilizingCARE hstab hdet))‖) * ‖x₀‖ :=
        norm_l2_mulVec_le _ _
    _ ≤ (Fintype.card n : ℝ) * (K * Real.exp (-α * t)) * ‖x₀‖ := by gcongr; exact hdecay t ht
    _ = ((Fintype.card n : ℝ) * K * ‖x₀‖) * Real.exp (-α * t) := by ring
    _ ≤ C * Real.exp (-α * t) := by gcongr; linarith

theorem tendsto_zero_infiniteOptimalState (prob : LQRProblem n m)
    (hstab : prob.IsStabilizable) (hdet : prob.IsDetectable) (x₀ : n → ℝ) :
    Tendsto (prob.infiniteOptimalState hstab hdet x₀) atTop (𝓝 0) := by
  obtain ⟨C, α, _, hα, hdecay⟩ := prob.exists_exp_decay_infiniteOptimalState hstab hdet x₀
  refine squeeze_zero_norm' (a := fun t ↦ C * Real.exp (-α * t)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hdecay t ht
  · have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
    simpa using hlim.const_mul C

/-- Optimal infinite-horizon feedback control `-prob.gain P_∞ *ᵥ x*(t)`. -/
@[expose] noncomputable def infiniteOptimalControl (prob : LQRProblem n m)
    (hstab : prob.IsStabilizable) (hdet : prob.IsDetectable) (x₀ : n → ℝ) (t : ℝ) : m → ℝ :=
  -prob.gain (prob.stabilizingCARE hstab hdet) *ᵥ prob.infiniteOptimalState hstab hdet x₀ t

theorem infiniteOptimalControl_def (prob : LQRProblem n m)
    (hstab : prob.IsStabilizable) (hdet : prob.IsDetectable) (x₀ : n → ℝ) :
    prob.infiniteOptimalControl hstab hdet x₀ = fun t ↦
      -prob.gain (prob.stabilizingCARE hstab hdet) *ᵥ
        prob.infiniteOptimalState hstab hdet x₀ t := rfl

@[simp, grind =]
theorem infiniteOptimalControl_apply (prob : LQRProblem n m)
    (hstab : prob.IsStabilizable) (hdet : prob.IsDetectable) (x₀ : n → ℝ) (t : ℝ) :
    prob.infiniteOptimalControl hstab hdet x₀ t =
      -prob.gain (prob.stabilizingCARE hstab hdet) *ᵥ
        prob.infiniteOptimalState hstab hdet x₀ t := rfl

theorem continuous_infiniteOptimalControl (prob : LQRProblem n m)
    (hstab : prob.IsStabilizable) (hdet : prob.IsDetectable) (x₀ : n → ℝ) :
    Continuous (prob.infiniteOptimalControl hstab hdet x₀) := by
  simpa only [infiniteOptimalControl_def] using
    continuous_const.matrix_mulVec (prob.continuous_infiniteOptimalState hstab hdet x₀)

/-- Infinite-horizon admissibility of `(prob.infiniteOptimalState, prob.infiniteOptimalControl)`. -/
theorem isInfiniteHorizonAdmissible_infiniteOptimal (prob : LQRProblem n m)
    (hstab : prob.IsStabilizable) (hdet : prob.IsDetectable) (x₀ : n → ℝ) :
    IsInfiniteHorizonAdmissible prob x₀
      (prob.infiniteOptimalState hstab hdet x₀)
      (prob.infiniteOptimalControl hstab hdet x₀) := by
  let xStar := prob.infiniteOptimalState hstab hdet x₀
  let uStar := prob.infiniteOptimalControl hstab hdet x₀
  let K_inf := prob.gain (prob.stabilizingCARE hstab hdet)
  have hderiv : ∀ t : ℝ, HasDerivAt xStar (prob.A *ᵥ xStar t + prob.B *ᵥ uStar t) t := fun t ↦ by
    have hrhs : prob.A *ᵥ xStar t + prob.B *ᵥ uStar t =
        prob.closedLoop (prob.stabilizingCARE hstab hdet) *ᵥ xStar t := by
      dsimp only [uStar, xStar]
      simp only [infiniteOptimalControl_apply, prob.closedLoop_def, Matrix.careClosedLoop_def,
        prob.gain_def, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
        Matrix.add_mulVec, sub_eq_add_neg]
    exact hrhs ▸ prob.hasDerivAt_infiniteOptimalState hstab hdet x₀ t
  obtain ⟨C, α, hC, hα, hdecay⟩ := prob.exists_exp_decay_infiniteOptimalState hstab hdet x₀
  let M : Matrix n n ℝ := prob.Q + K_infᵀ * prob.R * K_inf
  let CM : ℝ := ∑ i : n, ∑ j : n, |M i j|
  have hCM : 0 ≤ CM := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hstage_eq : ∀ t, lqrStageCost prob (xStar t) (uStar t) = xStar t ⬝ᵥ (M *ᵥ xStar t) :=
    fun t ↦ by
      have hu : uStar t ⬝ᵥ (prob.R *ᵥ uStar t) =
          xStar t ⬝ᵥ ((K_infᵀ * prob.R * K_inf) *ᵥ xStar t) := by
        dsimp only [uStar, K_inf, xStar]
        rw [infiniteOptimalControl_apply, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_dotProduct,
          dotProduct_neg, neg_neg, dotProduct_comm (prob.gain (prob.stabilizingCARE hstab hdet) *ᵥ
            prob.infiniteOptimalState hstab hdet x₀ t),
          ← transpose_mulVec_dotProduct (prob.gain (prob.stabilizingCARE hstab hdet)),
          dotProduct_comm]
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [lqrStageCost_apply, hu, Matrix.add_mulVec, dotProduct_add]
  have hstage_cont : Continuous (fun t ↦ lqrStageCost prob (xStar t) (uStar t)) :=
    ((prob.continuous_infiniteOptimalState hstab hdet x₀).dotProduct
      (continuous_const.matrix_mulVec (prob.continuous_infiniteOptimalState hstab hdet x₀))).add
      ((prob.continuous_infiniteOptimalControl hstab hdet x₀).dotProduct
        (continuous_const.matrix_mulVec (prob.continuous_infiniteOptimalControl hstab hdet x₀)))
  have hdom : IntegrableOn (fun t : ℝ ↦ (CM * C ^ 2) * Real.exp (-(2 * α) * t)) (Set.Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr
      ((integrableOn_exp_mul_Ioi (a := -(2 * α)) (by linarith) 0).const_mul (CM * C ^ 2))
  have hint_stage : IntegrableOn (fun t ↦ lqrStageCost prob (xStar t) (uStar t)) (Set.Ici 0) := by
    refine hdom.mono' hstage_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [Real.norm_of_nonneg (lqrStageCost_nonneg prob (xStar t) (uStar t)), hstage_eq t]
    have hq := quadForm_le_sum_abs_mul_norm_sq M (xStar t)
    have hnorm_sq : ‖xStar t‖ ^ 2 ≤ C ^ 2 * Real.exp (-(2 * α) * t) := by
      calc ‖xStar t‖ ^ 2 ≤ (C * Real.exp (-α * t)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hdecay t ht) 2
        _ = C ^ 2 * Real.exp (-(2 * α) * t) := by
            rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    have h1 : xStar t ⬝ᵥ (M *ᵥ xStar t) ≤ CM * (C ^ 2 * Real.exp (-(2 * α) * t)) :=
      hq.trans (mul_le_mul_of_nonneg_left hnorm_sq hCM)
    linarith
  exact IsInfiniteHorizonAdmissible.of_hasDerivAt (prob.infiniteOptimalState_zero hstab hdet x₀)
    (prob.continuous_infiniteOptimalState hstab hdet x₀).continuousOn
    (prob.continuous_infiniteOptimalControl hstab hdet x₀).continuousOn
    (fun t _ ↦ hderiv t) hint_stage

/-- **Infinite-horizon LQR completion of squares**: for any stabilizable and detectable problem and
any infinite-horizon admissible pair `(x, u)` with `x 0 = x₀`, the feedback residual
`t ↦ (u t + K_∞ *ᵥ x t) ⬝ᵥ (R *ᵥ (u t + K_∞ *ᵥ x t))` is integrable on `[0, ∞)` and
`J_∞(x, u) = x₀ᵀ P_∞ x₀ + ∫_[0, ∞) (u(t) + K_∞ x(t))ᵀ R (u(t) + K_∞ x(t)) dt`. -/
theorem infiniteHorizonLQRCost_eq_completion_of_squares (prob : LQRProblem n m)
    (hstab : prob.IsStabilizable) (hdet : prob.IsDetectable) {x₀ : n → ℝ}
    {x : ℝ → n → ℝ} {u : ℝ → m → ℝ} (hadm : IsInfiniteHorizonAdmissible prob x₀ x u) :
    IntegrableOn (fun t ↦
      (u t + prob.gain (prob.stabilizingCARE hstab hdet) *ᵥ x t) ⬝ᵥ
        (prob.R *ᵥ (u t + prob.gain (prob.stabilizingCARE hstab hdet) *ᵥ x t)))
      (Set.Ici 0) volume ∧
    infiniteHorizonLQRCost prob x u =
      x₀ ⬝ᵥ (prob.stabilizingCARE hstab hdet *ᵥ x₀) +
        ∫ t in Set.Ici (0 : ℝ),
          (u t + prob.gain (prob.stabilizingCARE hstab hdet) *ᵥ x t) ⬝ᵥ
            (prob.R *ᵥ (u t + prob.gain (prob.stabilizingCARE hstab hdet) *ᵥ x t)) := by
  set P_inf := prob.stabilizingCARE hstab hdet
  have hcare := (prob.isCARE_iff P_inf).mp (prob.isCARE_stabilizingCARE hstab hdet)
  have hPsymm : P_inf.IsSymm := hcare.1
  have hP_deriv : ∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ P_inf) (-prob.careResidual P_inf) t := fun t ↦ by
    have h0 : -prob.careResidual P_inf = 0 := by rw [hcare.2, neg_zero]
    rw [h0]
    exact hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ hasDerivAt_const t (P_inf i j)
  let r : ℝ → ℝ := fun t ↦
    (u t + prob.gain P_inf *ᵥ x t) ⬝ᵥ (prob.R *ᵥ (u t + prob.gain P_inf *ᵥ x t))
  have hr_nn : ∀ t, 0 ≤ r t := fun t ↦ posSemidef_quad_nonneg prob.hR.posSemidef _
  have hfin_eq : ∀ T : ℝ, 0 ≤ T →
      (∫ t in (0 : ℝ)..T, lqrStageCost prob (x t) (u t)) =
        x₀ ⬝ᵥ (P_inf *ᵥ x₀) - x T ⬝ᵥ (P_inf *ᵥ x T) + ∫ t in (0 : ℝ)..T, r t := fun T hT ↦
    (hadm.1 T hT).intervalIntegral_lqrStageCost_eq_completion (P := fun _ ↦ P_inf) hT
      (fun _ _ ↦ hPsymm) (fun t _ ↦ hP_deriv t)
  have hx_lim : Tendsto x atTop (𝓝 0) :=
    tendsto_zero_of_isInfiniteHorizonAdmissible_of_isDetectable prob hdet hadm
  have hquad_lim : Tendsto (fun T : ℝ ↦ x T ⬝ᵥ (P_inf *ᵥ x T)) atTop (𝓝 0) := by
    have hq_cont : Continuous (fun v : n → ℝ ↦ v ⬝ᵥ (P_inf *ᵥ v)) :=
      continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    simpa only [Function.comp_def, dotProduct_zero, Matrix.mulVec_zero] using
      (hq_cont.tendsto 0).comp hx_lim
  have hstage_lim : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, lqrStageCost prob (x t) (u t))
      atTop (𝓝 (infiniteHorizonLQRCost prob x u)) := by
    rw [infiniteHorizonLQRCost_def, integral_Ici_eq_integral_Ioi]
    exact intervalIntegral_tendsto_integral_Ioi 0
      ((integrableOn_Ici_iff_integrableOn_Ioi).mp hadm.2) tendsto_id
  have hr_lim : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, r t)
      atTop (𝓝 (infiniteHorizonLQRCost prob x u - x₀ ⬝ᵥ (P_inf *ᵥ x₀))) := by
    have hev : ∀ᶠ T in atTop, ∫ t in (0 : ℝ)..T, r t =
        (∫ t in (0 : ℝ)..T, lqrStageCost prob (x t) (u t)) -
          x₀ ⬝ᵥ (P_inf *ᵥ x₀) + x T ⬝ᵥ (P_inf *ᵥ x T) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      linarith [hfin_eq T hT]
    have hlim := ((hstage_lim.sub (tendsto_const_nhds (x := x₀ ⬝ᵥ (P_inf *ᵥ x₀)))).add hquad_lim)
    rw [add_zero] at hlim
    exact hlim.congr' (hev.mono fun _ h ↦ h.symm)
  have hr_int_Ioi : IntegrableOn r (Ioi 0) := by
    have hfi : ∀ T : ℝ, IntegrableOn r (Ioc 0 T) := fun T ↦ by
      rcases le_total 0 T with hT | hT
      · have hri := ((hadm.1 T hT).intervalIntegrable_lqrStageCost_and_residual hT
          (continuousOn_const : ContinuousOn (fun _ ↦ P_inf) (Icc 0 T))).2
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hri
      · rw [Ioc_eq_empty (not_lt.mpr hT)]; exact integrableOn_empty
    have hnorm_lim : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, ‖r t‖) atTop
        (𝓝 (infiniteHorizonLQRCost prob x u - x₀ ⬝ᵥ (P_inf *ᵥ x₀))) := by
      refine hr_lim.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      exact intervalIntegral.integral_congr fun t _ ↦ (Real.norm_of_nonneg (hr_nn t)).symm
    exact integrableOn_Ioi_of_intervalIntegral_norm_tendsto
      (infiniteHorizonLQRCost prob x u - x₀ ⬝ᵥ (P_inf *ᵥ x₀)) 0 hfi tendsto_id hnorm_lim
  have hr_int_Ici : IntegrableOn r (Set.Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hr_int_Ioi
  have hr_lim2 : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, r t)
      atTop (𝓝 (∫ t in Set.Ici (0 : ℝ), r t)) := by
    rw [integral_Ici_eq_integral_Ioi]
    exact intervalIntegral_tendsto_integral_Ioi 0 hr_int_Ioi tendsto_id
  have heq_val := tendsto_nhds_unique hr_lim hr_lim2
  exact ⟨hr_int_Ici, by linarith⟩

/-- Exact optimal infinite-horizon LQR value: `J_∞(x*, u*) = x₀ᵀ P_∞ x₀`. -/
theorem infiniteHorizonLQRCost_infiniteOptimal (prob : LQRProblem n m)
    (hstab : prob.IsStabilizable) (hdet : prob.IsDetectable) (x₀ : n → ℝ) :
    infiniteHorizonLQRCost prob
        (prob.infiniteOptimalState hstab hdet x₀)
        (prob.infiniteOptimalControl hstab hdet x₀) =
      x₀ ⬝ᵥ (prob.stabilizingCARE hstab hdet *ᵥ x₀) := by
  have heq := (prob.infiniteHorizonLQRCost_eq_completion_of_squares hstab hdet
    (prob.isInfiniteHorizonAdmissible_infiniteOptimal hstab hdet x₀)).2
  have h0 : ∀ t, prob.infiniteOptimalControl hstab hdet x₀ t +
      prob.gain (prob.stabilizingCARE hstab hdet) *ᵥ
        prob.infiniteOptimalState hstab hdet x₀ t = 0 := fun t ↦ by
    simp [infiniteOptimalControl_apply, Matrix.neg_mulVec]
  simpa only [h0, Matrix.mulVec_zero, dotProduct_zero, integral_zero, add_zero] using heq

/-- **Global infinite-horizon LQR optimality**: `(infiniteOptimalState, infiniteOptimalControl)`
minimizes `infiniteHorizonLQRCost` among all `IsInfiniteHorizonAdmissible` pairs starting at `x₀`.
-/
theorem infiniteHorizonLQRCost_infiniteOptimal_le (prob : LQRProblem n m)
    (hstab : prob.IsStabilizable) (hdet : prob.IsDetectable) {x₀ : n → ℝ}
    {x : ℝ → n → ℝ} {u : ℝ → m → ℝ} (hadm : IsInfiniteHorizonAdmissible prob x₀ x u) :
    infiniteHorizonLQRCost prob
        (prob.infiniteOptimalState hstab hdet x₀)
        (prob.infiniteOptimalControl hstab hdet x₀) ≤
      infiniteHorizonLQRCost prob x u := by
  rw [prob.infiniteHorizonLQRCost_infiniteOptimal hstab hdet x₀,
    (prob.infiniteHorizonLQRCost_eq_completion_of_squares hstab hdet hadm).2]
  exact le_add_of_nonneg_right (setIntegral_nonneg measurableSet_Ici fun t _ ↦
    posSemidef_quad_nonneg prob.hR.posSemidef _)

/-- **Infinite-horizon LQR uniqueness**: an infinite-horizon admissible pair `(x, u)` achieves the
optimal cost `x₀ᵀ P_∞ x₀` if and only if `u = u*` almost everywhere on `[0, ∞)` and `x = x*`
everywhere on `[0, ∞)`. -/
theorem infiniteHorizonLQRCost_eq_optimal_iff (prob : LQRProblem n m)
    (hstab : prob.IsStabilizable) (hdet : prob.IsDetectable) {x₀ : n → ℝ}
    {x : ℝ → n → ℝ} {u : ℝ → m → ℝ} (hadm : IsInfiniteHorizonAdmissible prob x₀ x u) :
    infiniteHorizonLQRCost prob x u =
        infiniteHorizonLQRCost prob
          (prob.infiniteOptimalState hstab hdet x₀)
          (prob.infiniteOptimalControl hstab hdet x₀) ↔
      u =ᵐ[volume.restrict (Set.Ici 0)] prob.infiniteOptimalControl hstab hdet x₀ ∧
        Set.EqOn x (prob.infiniteOptimalState hstab hdet x₀) (Set.Ici 0) := by
  let P_inf := prob.stabilizingCARE hstab hdet
  let xStar := prob.infiniteOptimalState hstab hdet x₀
  let uStar := prob.infiniteOptimalControl hstab hdet x₀
  constructor
  · intro heq
    obtain ⟨hr_int, hcomp⟩ := prob.infiniteHorizonLQRCost_eq_completion_of_squares hstab hdet hadm
    rw [prob.infiniteHorizonLQRCost_infiniteOptimal hstab hdet x₀, hcomp] at heq
    have hint0 : ∫ t in Set.Ici (0 : ℝ),
        (u t + prob.gain P_inf *ᵥ x t) ⬝ᵥ (prob.R *ᵥ (u t + prob.gain P_inf *ᵥ x t)) = 0 := by
      linarith
    have hae_zero := (setIntegral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun t ↦ posSemidef_quad_nonneg prob.hR.posSemidef _) hr_int).mp hint0
    have hae_u_eq : ∀ᵐ t ∂volume.restrict (Set.Ici 0), u t = -prob.gain P_inf *ᵥ x t := by
      filter_upwards [hae_zero] with t ht
      have h0 : u t + prob.gain P_inf *ᵥ x t = 0 :=
        (posDef_quad_eq_zero_iff prob.hR _).mp ht
      rw [eq_neg_iff_add_eq_zero.mpr h0, Matrix.neg_mulVec]
    have hEqOn : Set.EqOn x xStar (Set.Ici 0) := by
      intro t ht
      have ht0 : 0 ≤ t := ht
      have hadm_t := hadm.1 t ht0
      let A_cl_CLM : (n → ℝ) →L[ℝ] (n → ℝ) :=
        (prob.closedLoop P_inf).mulVecLin.toContinuousLinearMap
      have hcar : ODE.IsCaratheodoryLipschitzOn (fun _ z ↦ A_cl_CLM z + 0) 0 t
          (fun _ ↦ ‖A_cl_CLM‖) :=
        ODE.isCaratheodoryLipschitzOn_linear ht0 aestronglyMeasurable_const
          continuousOn_const.integrableOn_Icc integrableOn_zero
      have hae_u_T : ∀ᵐ s ∂volume.restrict (Icc 0 t), u s = -prob.gain P_inf *ᵥ x s :=
        hae_u_eq.filter_mono (ae_mono (Measure.restrict_mono Icc_subset_Ici_self le_rfl))
      have hcl_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 t),
          HasDerivAt x (A_cl_CLM (x s) + 0) s := by
        filter_upwards [hadm_t.ae_hasDerivAt, hae_u_T] with s hdx hdu
        have hrhs : prob.A *ᵥ x s + prob.B *ᵥ u s = A_cl_CLM (x s) + 0 := by
          simp only [A_cl_CLM, hdu, add_zero, LinearMap.coe_toContinuousLinearMap',
            Matrix.mulVecLin_apply, prob.closedLoop_def, Matrix.careClosedLoop_def,
            prob.gain_def, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
            Matrix.add_mulVec, sub_eq_add_neg]
        exact hrhs ▸ hdx
      have hx_cont : ContinuousOn x (Icc 0 t) := by
        simpa only [uIcc_of_le ht0] using hadm_t.absolutelyContinuousOnInterval.continuousOn
      have hx_sol :=
        (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
          ht0 (hcar.integrableOn_comp hx_cont)).mp
          ⟨hadm_t.absolutelyContinuousOnInterval, hcl_deriv⟩
      have hxStar_ac : AbsolutelyContinuousOnInterval xStar 0 t :=
        (prob.isInfiniteHorizonAdmissible_infiniteOptimal hstab hdet x₀).1 t ht0
          |>.absolutelyContinuousOnInterval
      have hxStar_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 t),
          HasDerivAt xStar (A_cl_CLM (xStar s) + 0) s := by
        filter_upwards with s
        simpa [A_cl_CLM] using prob.hasDerivAt_infiniteOptimalState hstab hdet x₀ s
      have hxStar_sol :=
        (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
          ht0 (hcar.integrableOn_comp
            (prob.continuous_infiniteOptimalState hstab hdet x₀).continuousOn)).mp
          ⟨hxStar_ac, hxStar_deriv⟩
      have h1 : Set.EqOn x (hcar.forwardSol x₀) (Icc 0 t) :=
        hcar.eqOn_forwardSol_of_eq_add_intervalIntegral hx_cont fun s hs ↦ by
          rw [← hadm_t.initial]; exact hx_sol s hs
      have h2 : Set.EqOn xStar (hcar.forwardSol x₀) (Icc 0 t) :=
        hcar.eqOn_forwardSol_of_eq_add_intervalIntegral
          (prob.continuous_infiniteOptimalState hstab hdet x₀).continuousOn fun s hs ↦ by
          rw [← prob.infiniteOptimalState_zero hstab hdet x₀]; exact hxStar_sol s hs
      exact (h1 (right_mem_Icc.mpr ht0)).trans (h2 (right_mem_Icc.mpr ht0)).symm
    have hae_u_opt : u =ᵐ[volume.restrict (Set.Ici 0)] uStar := by
      filter_upwards [hae_u_eq, ae_restrict_mem measurableSet_Ici] with t hdu ht
      rw [hdu]; dsimp only [uStar]; rw [infiniteOptimalControl_apply, hEqOn ht]
    exact ⟨hae_u_opt, hEqOn⟩
  · rintro ⟨hu_ae, hx_eq⟩
    rw [infiniteHorizonLQRCost_def, infiniteHorizonLQRCost_def]
    refine setIntegral_congr_ae measurableSet_Ici ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ici).mp hu_ae] with t htu ht
    rw [hx_eq ht, htu ht]

/-- **Bundled Infinite-Horizon LQR Theorem**: under `(A, B)` stabilizable and `(A, Q)`
detectable, there exists a unique stabilizing PSD CARE solution `P_∞`, the feedback pair
`(x*, u*)` is infinite-horizon admissible with `x*(t) → 0` exponentially, achieves optimal cost
`x₀ᵀ P_∞ x₀`, minimizes `infiniteHorizonLQRCost` over all `IsInfiniteHorizonAdmissible` pairs
(without a priori requiring `x(t) → 0`), and is the unique minimizer. -/
theorem infiniteHorizon_lqr_theorem (prob : LQRProblem n m)
    (hstab : prob.IsStabilizable) (hdet : prob.IsDetectable) (x₀ : n → ℝ) :
    let P_inf := prob.stabilizingCARE hstab hdet
    let xStar := prob.infiniteOptimalState hstab hdet x₀
    let uStar := prob.infiniteOptimalControl hstab hdet x₀
    P_inf.PosSemidef ∧
      prob.IsStabilizingCARE P_inf ∧
      (∀ P, prob.IsStabilizingCARE P → P = P_inf) ∧
      IsInfiniteHorizonAdmissible prob x₀ xStar uStar ∧
      Tendsto xStar atTop (𝓝 0) ∧
      infiniteHorizonLQRCost prob xStar uStar = x₀ ⬝ᵥ (P_inf *ᵥ x₀) ∧
      (∀ x u, IsInfiniteHorizonAdmissible prob x₀ x u →
        infiniteHorizonLQRCost prob xStar uStar ≤ infiniteHorizonLQRCost prob x u ∧
        (infiniteHorizonLQRCost prob x u = infiniteHorizonLQRCost prob xStar uStar ↔
          u =ᵐ[volume.restrict (Set.Ici 0)] uStar ∧ Set.EqOn x xStar (Set.Ici 0))) :=
  ⟨prob.posSemidef_stabilizingCARE hstab hdet,
    prob.isStabilizingCARE_stabilizingCARE hstab hdet,
    fun _ hP ↦ prob.eq_stabilizingCARE_of_isStabilizingCARE hstab hdet hP,
    prob.isInfiniteHorizonAdmissible_infiniteOptimal hstab hdet x₀,
    prob.tendsto_zero_infiniteOptimalState hstab hdet x₀,
    prob.infiniteHorizonLQRCost_infiniteOptimal hstab hdet x₀,
    fun _ _ hadm ↦ ⟨prob.infiniteHorizonLQRCost_infiniteOptimal_le hstab hdet hadm,
      prob.infiniteHorizonLQRCost_eq_optimal_iff hstab hdet hadm⟩⟩

end InfiniteOptimalConstruction

end LQRProblem

end InfiniteHorizonLQR

/-! ### 2. Non-Degenerate 1D, 2D Double-Integrator, and Unstabilizable Sharpness Witnesses -/

section InfiniteLQRWitnesses

/-- Parametric 1D scalar LQR problem with dynamics `x' = a x + b u` and cost `q x^2 + r u^2`
(`q ≥ 0`, `r > 0`). -/
def scalarLQRProblem (a b q r : ℝ) (hq : 0 ≤ q) (hr : 0 < r) :
    LQRProblem (Fin 1) (Fin 1) where
  A := Matrix.of (fun (_ _ : Fin 1) ↦ a)
  B := Matrix.of (fun (_ _ : Fin 1) ↦ b)
  Q := Matrix.of (fun (_ _ : Fin 1) ↦ q)
  R := Matrix.of (fun (_ _ : Fin 1) ↦ r)
  ST := 0
  hQ := posSemidef_fin_one_of_nonneg hq
  hR := posDef_fin_one_of_pos hr
  hST := Matrix.PosSemidef.zero

/-- Closed-form positive root `(a r + √(a² r² + b² q r)) / b²` of the 1D scalar CARE. -/
noncomputable def scalarCareValue (a b q r : ℝ) : ℝ :=
  (a * r + Real.sqrt (a ^ 2 * r ^ 2 + b ^ 2 * q * r)) / b ^ 2

/-- Closed-form `1 × 1` stabilizing CARE matrix solution for `scalarLQRProblem`. -/
noncomputable def scalarCareSolution (a b q r : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of (fun (_ _ : Fin 1) ↦ scalarCareValue a b q r)

/-- **Parametric 1D infinite-horizon CARE/LQR witness**: whenever `b ≠ 0`, `q ≥ 0`, `r > 0`, and
either `q > 0` or `a < 0`, `scalarLQRProblem a b q r` is stabilizable and detectable, its unique
stabilizing CARE solution is `scalarCareSolution a b q r`, and its optimal infinite-horizon LQR
cost is `scalarCareValue a b q r * (x₀ 0) ^ 2`. -/
theorem scalarLQR_closedForm_witness {a b q r : ℝ} (hb : b ≠ 0) (hq : 0 ≤ q) (hr : 0 < r)
    (hdet_cond : 0 < q ∨ a < 0) (x₀ : Fin 1 → ℝ) :
    let prob := scalarLQRProblem a b q r hq hr
    ∃ (hstab : prob.IsStabilizable) (hdet : prob.IsDetectable),
      prob.stabilizingCARE hstab hdet = scalarCareSolution a b q r ∧
      infiniteHorizonLQRCost prob
          (prob.infiniteOptimalState hstab hdet x₀)
          (prob.infiniteOptimalControl hstab hdet x₀) =
        scalarCareValue a b q r * (x₀ 0) ^ 2 ∧
      ∀ x u, IsInfiniteHorizonAdmissible prob x₀ x u →
        scalarCareValue a b q r * (x₀ 0) ^ 2 ≤ infiniteHorizonLQRCost prob x u := by
  intro prob
  have hstab : prob.IsStabilizable := by
    rw [LQRProblem.isStabilizable_iff, Matrix.isContinuousStabilizable_iff]
    refine ⟨Matrix.of (fun (_ _ : Fin 1) ↦ (-a - 1) / b), ?_⟩
    have hcl : prob.A + prob.B * Matrix.of (fun (_ _ : Fin 1) ↦ (-a - 1) / b) =
        (-1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j
      simp [prob, scalarLQRProblem, Matrix.mul_apply]
      field_simp; ring
    rw [hcl, Matrix.isHurwitzStable_smul_one_iff]
    norm_num
  have hdet : prob.IsDetectable := by
    rcases hdet_cond with hq_pos | ha_neg
    · exact LQRProblem.isDetectable_of_posDef_Q (posDef_fin_one_of_pos hq_pos)
    · let C : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of (fun (_ _ : Fin 1) ↦ Real.sqrt q)
      have hC : Cᵀ * C = prob.Q := by
        ext i j; fin_cases i; fin_cases j
        simp [C, prob, scalarLQRProblem, Matrix.mul_apply, Real.mul_self_sqrt hq]
      have hA_hurw : prob.A.IsHurwitzStable := by
        have hA_eq : prob.A = a • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
          ext i j; fin_cases i; fin_cases j; simp [prob, scalarLQRProblem]
        rw [hA_eq, Matrix.isHurwitzStable_smul_one_iff]
        exact ha_neg
      exact ⟨C, hC, hA_hurw.isContinuousDetectable C⟩
  set p : ℝ := scalarCareValue a b q r
  have hsqrt_sq : Real.sqrt (a ^ 2 * r ^ 2 + b ^ 2 * q * r) ^ 2 =
      a ^ 2 * r ^ 2 + b ^ 2 * q * r := Real.sq_sqrt (by positivity)
  have hb2_ne : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  have hp_alg : b ^ 2 * p ^ 2 - 2 * a * r * p - q * r = 0 := by
    have hmul : b ^ 2 * p - a * r = Real.sqrt (a ^ 2 * r ^ 2 + b ^ 2 * q * r) := by
      dsimp [p, scalarCareValue]; field_simp; ring
    have hsq := congrArg (· ^ 2) hmul
    rw [hsqrt_sq] at hsq
    have hdiff : b ^ 2 * (b ^ 2 * p ^ 2 - 2 * a * r * p - q * r) = 0 := by linarith
    exact (mul_eq_zero.mp hdiff).resolve_left hb2_ne
  have hinv : prob.R⁻¹ 0 0 = r⁻¹ := by
    have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv prob.R
      ((Matrix.isUnit_iff_isUnit_det prob.R).mp prob.isUnit_R)) 0) 0
    simp only [prob, scalarLQRProblem, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.one_apply_eq] at hmul
    exact eq_inv_of_mul_eq_one_right hmul
  have hcare : prob.IsCARE (scalarCareSolution a b q r) := by
    rw [LQRProblem.isCARE_iff]
    refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, ?_⟩
    rw [LQRProblem.careResidual_def, Matrix.careResidual_def]
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_one, Matrix.zero_apply]
    change a * p + p * a - p * b * prob.R⁻¹ 0 0 * b * p + q = 0
    rw [hinv]
    have hmul : r * (a * p + p * a - p * b * r⁻¹ * b * p + q) =
        -(b ^ 2 * p ^ 2 - 2 * a * r * p - q * r) := by
      have hr_ne : r ≠ 0 := hr.ne'; field_simp; ring
    rw [hp_alg, neg_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hr.ne'
  have hcl_hurw : (prob.closedLoop (scalarCareSolution a b q r)).IsHurwitzStable := by
    have hval : a - b * r⁻¹ * b * p = -Real.sqrt (a ^ 2 * r ^ 2 + b ^ 2 * q * r) / r := by
      dsimp [p, scalarCareValue]; have hr_ne : r ≠ 0 := hr.ne'; field_simp; ring
    have hdisc_pos : 0 < a ^ 2 * r ^ 2 + b ^ 2 * q * r := by
      rcases hdet_cond with hq_pos | ha_neg
      · nlinarith [sq_nonneg (a * r), mul_pos (mul_pos (sq_pos_of_ne_zero hb) hq_pos) hr]
      · nlinarith [mul_pos (sq_pos_of_ne_zero ha_neg.ne) (sq_pos_of_ne_zero hr.ne'),
          mul_nonneg (mul_nonneg (sq_nonneg b) hq) hr.le]
    have hcl_eq : prob.closedLoop (scalarCareSolution a b q r) =
        (a - b * r⁻¹ * b * p) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j
      rw [LQRProblem.closedLoop_apply]
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one,
        LQRProblem.gain_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      change a - b * (prob.R⁻¹ 0 0 * b * p) = a - b * r⁻¹ * b * p
      rw [hinv]; ring
    rw [hcl_eq, Matrix.isHurwitzStable_smul_one_iff, hval]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (Real.sqrt_pos.mpr hdisc_pos)) hr
  have hp_stab : prob.stabilizingCARE hstab hdet = scalarCareSolution a b q r :=
    (prob.eq_stabilizingCARE_of_isStabilizingCARE hstab hdet ⟨hcare, hcl_hurw⟩).symm
  have hquad_x0 : x₀ ⬝ᵥ (scalarCareSolution a b q r *ᵥ x₀) =
      scalarCareValue a b q r * (x₀ 0) ^ 2 := by
    simp [scalarCareSolution, dotProduct, Matrix.mulVec]; ring
  refine ⟨hstab, hdet, hp_stab, ?_, ?_⟩
  · rw [prob.infiniteHorizonLQRCost_infiniteOptimal hstab hdet x₀, hp_stab, hquad_x0]
  · intro x u hadm
    have hle := prob.infiniteHorizonLQRCost_infiniteOptimal_le hstab hdet hadm
    rwa [prob.infiniteHorizonLQRCost_infiniteOptimal hstab hdet x₀, hp_stab, hquad_x0] at hle

/-- 2D double-integrator LQR problem: `x₁' = x₂`, `x₂' = u` with unit weights `Q = I₂`, `R = I₁`,
`ST = 0`. -/
def doubleIntegratorLQRProblem : LQRProblem (Fin 2) (Fin 1) where
  A := Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0
  B := Matrix.of fun i (_ : Fin 1) ↦ if i = 1 then 1 else 0
  Q := 1
  R := 1
  ST := 0
  hQ := Matrix.PosSemidef.one
  hR := Matrix.PosDef.one
  hST := Matrix.PosSemidef.zero

/-- Closed-form stabilizing CARE solution `P = [[√3, 1], [1, √3]]` of the 2D double-integrator
LQR problem. -/
noncomputable def doubleIntegratorCARESol : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then Real.sqrt 3 else 1

/-- **2D Double-Integrator CARE and Infinite-Horizon LQR Witness**: `doubleIntegratorLQRProblem` is
stabilizable and detectable, its unique stabilizing CARE solution is `doubleIntegratorCARESol`
(which is positive definite with Hurwitz closed loop `[[0, 1], [-1, -√3]]`), and for every
initial state `x₀ : Fin 2 → ℝ`, the infinite-horizon optimal state decays to `0` and attains the
minimum cost `√3 * x₀ 0 ^ 2 + 2 * x₀ 0 * x₀ 1 + √3 * x₀ 1 ^ 2`. -/
theorem doubleIntegratorLQR_witness (x₀ : Fin 2 → ℝ) :
    let prob := doubleIntegratorLQRProblem
    ∃ (hstab : prob.IsStabilizable) (hdet : prob.IsDetectable),
      prob.stabilizingCARE hstab hdet = doubleIntegratorCARESol ∧
      doubleIntegratorCARESol.PosDef ∧
      (prob.closedLoop doubleIntegratorCARESol).IsHurwitzStable ∧
      Tendsto (prob.infiniteOptimalState hstab hdet x₀) atTop (𝓝 0) ∧
      infiniteHorizonLQRCost prob
          (prob.infiniteOptimalState hstab hdet x₀)
          (prob.infiniteOptimalControl hstab hdet x₀) =
        Real.sqrt 3 * x₀ 0 ^ 2 + 2 * x₀ 0 * x₀ 1 + Real.sqrt 3 * x₀ 1 ^ 2 ∧
      ∀ x u, IsInfiniteHorizonAdmissible prob x₀ x u →
        Real.sqrt 3 * x₀ 0 ^ 2 + 2 * x₀ 0 * x₀ 1 + Real.sqrt 3 * x₀ 1 ^ 2 ≤
          infiniteHorizonLQRCost prob x u := by
  intro prob
  have hstab : prob.IsStabilizable := by
    rw [LQRProblem.isStabilizable_iff, Matrix.isContinuousStabilizable_iff]
    refine ⟨Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (-1 : ℝ), ?_⟩
    rw [Matrix.isHurwitzStable_fin_two_iff]
    have hM : prob.A + prob.B * (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (-1 : ℝ)) =
        Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 1 then 1 else 0) else -1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [prob, doubleIntegratorLQRProblem, Matrix.mul_apply]
    rw [hM, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp
  have hdet : prob.IsDetectable :=
    LQRProblem.isDetectable_of_posDef_Q Matrix.PosDef.one
  have hP_symm : doubleIntegratorCARESol.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [doubleIntegratorCARESol]
  have hsqrt3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hcare : prob.IsCARE doubleIntegratorCARESol := by
    rw [LQRProblem.isCARE_iff]
    refine ⟨hP_symm, ?_⟩
    rw [LQRProblem.careResidual_def, Matrix.careResidual_def]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Fin.sum_univ_one, Matrix.zero_apply]
    fin_cases i <;> fin_cases j <;>
      simp [prob, doubleIntegratorLQRProblem, doubleIntegratorCARESol]; linarith [hsqrt3_sq]
  have hcl_eq : prob.closedLoop doubleIntegratorCARESol =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 1 then 1 else 0) else if j = 0 then -1 else -Real.sqrt 3 := by
    ext i j
    rw [LQRProblem.closedLoop_apply]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Fin.sum_univ_one, LQRProblem.gain_apply]
    fin_cases i <;> fin_cases j <;>
      simp [prob, doubleIntegratorLQRProblem, doubleIntegratorCARESol]
  have hcl_hurw : (prob.closedLoop doubleIntegratorCARESol).IsHurwitzStable := by
    rw [hcl_eq, Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
    constructor <;> simp
  have hP_posDef : doubleIntegratorCARESol.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr hP_symm, fun v hv ↦ ?_⟩
    have hform : star v ⬝ᵥ (doubleIntegratorCARESol *ᵥ v) =
        Real.sqrt 3 * v 0 ^ 2 + 2 * v 0 * v 1 + Real.sqrt 3 * v 1 ^ 2 := by
      simp [doubleIntegratorCARESol, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hform]
    have hs3 : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h01 : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      by_contra hle
      have hsum0 : v 0 ^ 2 + v 1 ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
      have hv0 : v 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v 1)])
      have hv1 : v 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v 0)])
      exact hv (by ext i; fin_cases i <;> simp [hv0, hv1])
    nlinarith [sq_nonneg (v 0 + v 1)]
  have hp_stab : prob.stabilizingCARE hstab hdet = doubleIntegratorCARESol :=
    (prob.eq_stabilizingCARE_of_isStabilizingCARE hstab hdet ⟨hcare, hcl_hurw⟩).symm
  have hquad_x0 : x₀ ⬝ᵥ (doubleIntegratorCARESol *ᵥ x₀) =
      Real.sqrt 3 * x₀ 0 ^ 2 + 2 * x₀ 0 * x₀ 1 + Real.sqrt 3 * x₀ 1 ^ 2 := by
    simp [doubleIntegratorCARESol, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  refine ⟨hstab, hdet, hp_stab, hP_posDef, hcl_hurw,
    prob.tendsto_zero_infiniteOptimalState hstab hdet x₀, ?_, ?_⟩
  · rw [prob.infiniteHorizonLQRCost_infiniteOptimal hstab hdet x₀, hp_stab, hquad_x0]
  · intro x u hadm
    have hle := prob.infiniteHorizonLQRCost_infiniteOptimal_le hstab hdet hadm
    rwa [prob.infiniteHorizonLQRCost_infiniteOptimal hstab hdet x₀, hp_stab, hquad_x0] at hle

/-- Unstabilizable scalar LQR problem `x' = x + 0 · u` with unit weights `Q = 1, R = 1, ST = 0`.
-/
def unstabilizableScalarLQRProblem : LQRProblem (Fin 1) (Fin 1) where
  A := 1
  B := 0
  Q := 1
  R := 1
  ST := 0
  hQ := Matrix.PosSemidef.one
  hR := Matrix.PosDef.one
  hST := Matrix.PosSemidef.zero

/-- **Unstabilizable sharpness witness**: for `unstabilizableScalarLQRProblem` (`a = 1, b = 0`,
`q = 1, r = 1`), `(A, B)` is not stabilizable, no positive semidefinite CARE solution exists, and
no infinite-horizon admissible trajectory exists for any nonzero initial state `x₀ ≠ 0`. -/
theorem unstabilizableScalarLQR_sharpness :
    let prob := unstabilizableScalarLQRProblem
    ¬ prob.IsStabilizable ∧
      (∀ P : Matrix (Fin 1) (Fin 1) ℝ, P.PosSemidef → ¬ prob.IsCARE P) ∧
      (∀ (x₀ : Fin 1 → ℝ) (x : ℝ → Fin 1 → ℝ) (u : ℝ → Fin 1 → ℝ),
        x₀ ≠ 0 → ¬ IsInfiniteHorizonAdmissible prob x₀ x u) := by
  intro prob
  refine ⟨?_, ?_, ?_⟩
  · rw [LQRProblem.isStabilizable_iff, Matrix.isContinuousStabilizable_iff]
    rintro ⟨K, hK⟩
    have hcl : prob.A + prob.B * K = 1 := by simp [prob, unstabilizableScalarLQRProblem]
    rw [hcl] at hK
    exact Matrix.not_isHurwitzStable_one hK
  · intro P hP_psd hcare
    have hres := congrFun (congrFun ((prob.isCARE_iff P).mp hcare).2 0) 0
    simp only [prob, unstabilizableScalarLQRProblem, LQRProblem.careResidual_apply,
      Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
      sub_zero, Matrix.add_apply, Matrix.one_apply_eq, Matrix.zero_apply] at hres
    have hnn : 0 ≤ P 0 0 := by
      have := posSemidef_quad_nonneg hP_psd (fun _ ↦ 1)
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_one] using this
    linarith
  · intro x₀ x u hx₀ hadm
    have hx0_ne : x₀ 0 ≠ 0 := fun h0 ↦ hx₀ (by ext i; fin_cases i; exact h0)
    have hde : ∀ s : ℝ, HasDerivAt (fun τ ↦ Real.exp (-τ)) (-Real.exp (-s)) s := fun s ↦
      ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg).congr_deriv (by ring)
    have hx_exp : ∀ t : ℝ, 0 ≤ t → x t 0 = Real.exp t * x₀ 0 := by
      intro t ht
      have hadm_t := hadm.1 t ht
      let φ : ℝ → ℝ := fun s ↦ Real.exp (-s) * x s 0
      have hre_ac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ Real.exp (-s)) 0 t :=
        ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable (s := ∅)
          (Real.continuous_exp.comp continuous_neg).continuousOn countable_empty
          (fun s _ ↦ hde s) ((Real.continuous_exp.comp continuous_neg).neg.intervalIntegrable 0 t)
      have hφ_ac : AbsolutelyContinuousOnInterval φ 0 t :=
        hre_ac.mul (absContinuousOnInterval_entry hadm_t.absolutelyContinuousOnInterval 0)
      have hφ_deriv : ∀ᵐ s, s ∈ uIoc 0 t → HasDerivAt φ 0 s := by
        rw [uIoc_of_le ht]
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hadm_t.ae_hasDerivAt]
          with s hsx hs
        have hdx0 : HasDerivAt (fun τ ↦ x τ 0) (x s 0) s := by
          simpa [prob, unstabilizableScalarLQRProblem, Matrix.one_mulVec, Matrix.zero_mulVec] using
            hasDerivAt_pi.mp (hsx (Ioc_subset_Icc_self hs)) 0
        exact ((hde s).mul hdx0).congr_deriv (by ring)
      have hftc := hφ_ac.integral_eq_sub_of_ae_hasDerivAt hφ_deriv
      rw [intervalIntegral.integral_zero] at hftc
      have hφ_eq : φ t = φ 0 := sub_eq_zero.mp hftc.symm
      rw [show φ 0 = x₀ 0 by simp [φ, hadm_t.initial]] at hφ_eq
      calc x t 0 = Real.exp t * φ t := by
            dsimp [φ]; rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        _ = Real.exp t * x₀ 0 := by rw [hφ_eq]
    have hcost_lb : ∀ t : ℝ, 0 ≤ t → (x₀ 0) ^ 2 ≤ lqrStageCost prob (x t) (u t) := fun t ht ↦ by
      have h1 : (x₀ 0) ^ 2 ≤ (x t 0) ^ 2 := by
        rw [hx_exp t ht, mul_pow]
        nlinarith [(one_le_pow₀ (Real.one_le_exp ht) : 1 ≤ Real.exp t ^ 2), sq_nonneg (x₀ 0)]
      have h2 : (x t 0) ^ 2 = x t ⬝ᵥ (prob.Q *ᵥ x t) := by
        simp [prob, unstabilizableScalarLQRProblem, dotProduct, Matrix.mulVec, sq]
      have h3 : 0 ≤ u t ⬝ᵥ (prob.R *ᵥ u t) := posSemidef_quad_nonneg prob.hR.posSemidef (u t)
      rw [lqrStageCost_apply, ← h2]; linarith
    set J := infiniteHorizonLQRCost prob x u
    obtain ⟨N, hN⟩ := exists_nat_gt (J / (x₀ 0) ^ 2)
    have hJ_ge : (N : ℝ) * (x₀ 0) ^ 2 ≤ J := by
      have hmono1 : (∫ _t in Icc 0 (N : ℝ), (x₀ 0) ^ 2) ≤
          ∫ t in Icc 0 (N : ℝ), lqrStageCost prob (x t) (u t) :=
        setIntegral_mono_on continuousOn_const.integrableOn_Icc
          (hadm.2.mono_set Icc_subset_Ici_self) measurableSet_Icc fun t ht ↦ hcost_lb t ht.1
      have hmono2 : (∫ t in Icc 0 (N : ℝ), lqrStageCost prob (x t) (u t)) ≤ J := by
        dsimp only [J]; rw [infiniteHorizonLQRCost_def]
        exact setIntegral_mono_set hadm.2
          (Eventually.of_forall fun t ↦ lqrStageCost_nonneg prob (x t) (u t))
          (Eventually.of_forall Icc_subset_Ici_self)
      have hval : ∫ _t in Icc 0 (N : ℝ), (x₀ 0) ^ 2 = (N : ℝ) * (x₀ 0) ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (Nat.cast_nonneg N),
          sub_zero, mul_comm]
      linarith
    have hN_lt : J < (N : ℝ) * (x₀ 0) ^ 2 := (div_lt_iff₀ (sq_pos_of_ne_zero hx0_ne)).mp hN
    linarith

end InfiniteLQRWitnesses

end Optimization
