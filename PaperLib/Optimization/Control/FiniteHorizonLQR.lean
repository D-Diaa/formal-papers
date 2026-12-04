/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Control.LinearQuadraticRiccati
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Finite-Horizon Continuous-Time LQR Optimality and Uniqueness

Finite-horizon continuous-time linear-quadratic regulator (LQR) admissibility, exact completion
of squares along Differential Riccati Equation solutions, closed-loop Carathéodory optimal
state-feedback synthesis, global optimality, and almost-everywhere control / pointwise state
uniqueness over `ℝ` for arbitrary finite index types under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Finite-Horizon LQR Admissibility & Completion of Squares**:
   `Optimization.IsFiniteHorizonAdmissible`, `Optimization.IsFiniteHorizonAdmissible.of_hasDerivAt`,
   general symmetric DRE completion of squares
   `Optimization.IsFiniteHorizonAdmissible.intervalIntegral_lqrStageCost_eq_completion`, and
   finite-horizon DRE completion `Optimization.finiteHorizonLQRCost_eq_completion_of_squares`.
2. **Closed-Loop Optimal Synthesis & Uniqueness**:
   `Optimization.LQRProblem.finiteOptimalState`, `Optimization.LQRProblem.finiteOptimalControl`,
   `Optimization.LQRProblem.isFiniteHorizonAdmissible_finiteOptimal`,
   `Optimization.LQRProblem.finiteHorizonLQRCost_finiteOptimal`,
   `Optimization.LQRProblem.finiteHorizonLQRCost_finiteOptimal_le`, and
   `Optimization.LQRProblem.finiteHorizonLQRCost_eq_optimal_iff`.

## Main declarations

- `Optimization.IsFiniteHorizonAdmissible`, `Optimization.isFiniteHorizonAdmissible_def`,
  `Optimization.isFiniteHorizonAdmissible_iff`,
  `Optimization.IsFiniteHorizonAdmissible.of_hasDerivAt`,
  `Optimization.IsFiniteHorizonAdmissible.intervalIntegrable_lqrStageCost`,
  `Optimization.IsFiniteHorizonAdmissible.intervalIntegrable_lqrStageCost_and_residual`,
  `Optimization.IsFiniteHorizonAdmissible.intervalIntegral_lqrStageCost_eq_completion`.
- `Optimization.finiteHorizonLQRCost_eq_completion_of_squares`,
  `Optimization.finiteHorizonLQRCost_ge_riccati_quad`.
- `Optimization.LQRProblem.finiteOptimalState`, `Optimization.LQRProblem.finiteOptimalControl`,
  `Optimization.LQRProblem.isFiniteHorizonAdmissible_finiteOptimal`,
  `Optimization.LQRProblem.finiteHorizonLQRCost_finiteOptimal`,
  `Optimization.LQRProblem.finiteHorizonLQRCost_finiteOptimal_le`,
  `Optimization.LQRProblem.finiteHorizonLQRCost_eq_optimal_iff`.
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Optimization

/-! ### Private Matrix Calculus and Interval-Integrability Helpers -/

section PrivateHelpers

private lemma posSemidef_quad_nonneg {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) (v : n → ℝ) : 0 ≤ v ⬝ᵥ (M *ᵥ v) := by
  simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg v

private lemma posDef_quad_eq_zero_iff {m : Type*} [Fintype m] {R : Matrix m m ℝ}
    (hR : R.PosDef) (v : m → ℝ) : v ⬝ᵥ (R *ᵥ v) = 0 ↔ v = 0 :=
  ⟨fun h ↦ hR.mulVec_injective
    (by simpa using hR.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h)),
    fun h ↦ by simp [h]⟩

private lemma dotProduct_mulVec_symm {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.IsSymm)
    (x y : n → ℝ) : x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← hM.eq, Matrix.vecMul_transpose, dotProduct_comm, hM.eq]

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

private lemma continuousOn_dotProduct {n : Type*} [Fintype n] {f g : ℝ → n → ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun t ↦ f t ⬝ᵥ g t) s :=
  (continuous_fst.dotProduct continuous_snd).comp_continuousOn (hf.prodMk hg)

private lemma quadForm_add_le_two_mul {m : Type*} [Fintype m] {R : Matrix m m ℝ}
    (hR : R.PosSemidef) (u v : m → ℝ) :
    (u + v) ⬝ᵥ (R *ᵥ (u + v)) ≤ 2 * (u ⬝ᵥ (R *ᵥ u)) + 2 * (v ⬝ᵥ (R *ᵥ v)) := by
  have hsub : 0 ≤ (u - v) ⬝ᵥ (R *ᵥ (u - v)) := posSemidef_quad_nonneg hR (u - v)
  have hsymm := hR.isHermitian.isSymm
  have h1 : (u + v) ⬝ᵥ (R *ᵥ (u + v)) =
      u ⬝ᵥ (R *ᵥ u) + 2 * (u ⬝ᵥ (R *ᵥ v)) + v ⬝ᵥ (R *ᵥ v) := by
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_mulVec_symm hsymm v u]; ring
  have h2 : (u - v) ⬝ᵥ (R *ᵥ (u - v)) =
      u ⬝ᵥ (R *ᵥ u) - 2 * (u ⬝ᵥ (R *ᵥ v)) + v ⬝ᵥ (R *ᵥ v) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      dotProduct_mulVec_symm hsymm v u]; ring
  linarith

private lemma hasDerivAt_dotProduct {n : Type*} [Fintype n] {f g : ℝ → n → ℝ} {df dg : n → ℝ}
    {t : ℝ} (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun τ ↦ f τ ⬝ᵥ g τ) (df ⬝ᵥ g t + f t ⬝ᵥ dg) t := by
  simpa only [dotProduct, Pi.mul_apply, Finset.sum_add_distrib] using
    HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pi.mp hf i).mul (hasDerivAt_pi.mp hg i)

private lemma hasDerivAt_matrix_mulVec {n m : Type*} [Finite n] [Fintype m]
    {A : ℝ → Matrix n m ℝ} {A' : Matrix n m ℝ} {v : ℝ → m → ℝ} {v' : m → ℝ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ A s *ᵥ v s) (A' *ᵥ v t + A t *ᵥ v') t := by
  let _ := Fintype.ofFinite n
  rw [hasDerivAt_pi]; intro i
  simpa only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.mul_apply, Finset.sum_add_distrib] using
    HasDerivAt.fun_sum fun j _ ↦
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hA i) j).mul (hasDerivAt_pi.mp hv j)

private lemma hasDerivAt_quadForm_curve {n : Type*} [Fintype n] {z : ℝ → n → ℝ} {dz : n → ℝ}
    {P : ℝ → Matrix n n ℝ} {dP : Matrix n n ℝ} {t : ℝ} (hPsymm : (P t).IsSymm)
    (hz : HasDerivAt z dz t) (hP : HasDerivAt P dP t) :
    HasDerivAt (fun τ ↦ z τ ⬝ᵥ (P τ *ᵥ z τ))
      (2 * (dz ⬝ᵥ (P t *ᵥ z t)) + z t ⬝ᵥ (dP *ᵥ z t)) t := by
  have hPz : HasDerivAt (fun τ ↦ P τ *ᵥ z τ) (dP *ᵥ z t + P t *ᵥ dz) t :=
    hasDerivAt_matrix_mulVec hP hz
  convert hasDerivAt_dotProduct hz hPz using 1
  rw [dotProduct_add, dotProduct_mulVec_symm hPsymm (z t) dz]; ring

private lemma quadForm_deriv_identity {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (prob : LQRProblem n m) {P : Matrix n n ℝ} (hPsymm : P.IsSymm) (x : n → ℝ) (u : m → ℝ) :
    2 * ((prob.A *ᵥ x + prob.B *ᵥ u) ⬝ᵥ (P *ᵥ x)) +
        x ⬝ᵥ ((-prob.careResidual P) *ᵥ x) =
      (u + prob.gain P *ᵥ x) ⬝ᵥ (prob.R *ᵥ (u + prob.gain P *ᵥ x)) - lqrStageCost prob x u := by
  set k : m → ℝ := prob.gain P *ᵥ x
  have hAtP : x ⬝ᵥ ((prob.Aᵀ * P) *ᵥ x) = (prob.A *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_comm x, transpose_mulVec_dotProduct, dotProduct_comm]
  have hPA : x ⬝ᵥ ((P * prob.A) *ᵥ x) = (prob.A *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_symm hPsymm x (prob.A *ᵥ x)]
  have hRk : prob.R *ᵥ k = prob.Bᵀ *ᵥ (P *ᵥ x) := by
    dsimp only [k]; rw [prob.gain_def, Matrix.careGain_def, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc prob.R, ← Matrix.mul_assoc prob.R,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp prob.isUnit_R),
      Matrix.one_mul, ← Matrix.mulVec_mulVec]
  have hBu : (prob.B *ᵥ u) ⬝ᵥ (P *ᵥ x) = u ⬝ᵥ (prob.R *ᵥ k) := by
    rw [dotProduct_comm, ← transpose_mulVec_dotProduct, ← hRk, dotProduct_comm]
  have hkRk : k ⬝ᵥ (prob.R *ᵥ k) = x ⬝ᵥ ((P * prob.B * prob.R⁻¹ * prob.Bᵀ * P) *ᵥ x) := by
    calc k ⬝ᵥ (prob.R *ᵥ k)
        = (prob.gain P *ᵥ x) ⬝ᵥ (prob.Bᵀ *ᵥ (P *ᵥ x)) := by rw [hRk]
      _ = ((prob.R⁻¹ * prob.Bᵀ * P) *ᵥ x) ⬝ᵥ (prob.Bᵀ *ᵥ (P *ᵥ x)) := by
            rw [prob.gain_def, Matrix.careGain_def]
      _ = (P *ᵥ x) ⬝ᵥ ((prob.B * prob.R⁻¹ * prob.Bᵀ) *ᵥ (P *ᵥ x)) := by
            rw [dotProduct_comm _ (prob.Bᵀ *ᵥ (P *ᵥ x)),
              transpose_mulVec_dotProduct prob.B (P *ᵥ x) _]
            congr 1
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = x ⬝ᵥ ((P * prob.B * prob.R⁻¹ * prob.Bᵀ * P) *ᵥ x) := by
            rw [dotProduct_comm (P *ᵥ x), ← dotProduct_mulVec_symm hPsymm x _]
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hres : x ⬝ᵥ ((-prob.careResidual P) *ᵥ x) =
      -(2 * ((prob.A *ᵥ x) ⬝ᵥ (P *ᵥ x))) + k ⬝ᵥ (prob.R *ᵥ k) - x ⬝ᵥ (prob.Q *ᵥ x) := by
    rw [prob.careResidual_def, Matrix.careResidual_def, Matrix.neg_mulVec, dotProduct_neg,
      Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_sub,
      dotProduct_add, hAtP, hPA, hkRk]
    ring
  have hcomp : (u + k) ⬝ᵥ (prob.R *ᵥ (u + k)) =
      u ⬝ᵥ (prob.R *ᵥ u) + 2 * (u ⬝ᵥ (prob.R *ᵥ k)) + k ⬝ᵥ (prob.R *ᵥ k) := by
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_mulVec_symm prob.isSymm_R k u]
    ring
  rw [add_dotProduct, hres, hBu, hcomp, lqrStageCost_apply]
  ring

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

private lemma absContinuousOnInterval_quadForm {n : Type*} [Fintype n]
    {x : ℝ → n → ℝ} {P : ℝ → Matrix n n ℝ} {a b : ℝ}
    (hx : AbsolutelyContinuousOnInterval x a b)
    (hP_entry : ∀ i j : n, AbsolutelyContinuousOnInterval (fun t ↦ P t i j) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ x t ⬝ᵥ (P t *ᵥ x t)) a b := by
  have heq : (fun t ↦ x t ⬝ᵥ (P t *ᵥ x t)) =
      fun t ↦ ∑ i : n, ∑ j : n, x t i * (P t i j * x t j) := by
    ext t; simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [heq]
  refine absContinuousOnInterval_sum Finset.univ fun i _ ↦ ?_
  refine absContinuousOnInterval_sum Finset.univ fun j _ ↦ ?_
  exact (absContinuousOnInterval_entry hx i).mul
    ((hP_entry i j).mul (absContinuousOnInterval_entry hx j))

end PrivateHelpers

/-! ### 1. Finite-Horizon LQR Admissibility, Completion of Squares, Optimality, and Uniqueness -/

section FiniteHorizonLQR

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Admissibility predicate for a finite-horizon controlled trajectory `(x, u)` on `[0, T]` with
initial state `x₀`: `x 0 = x₀`, `x` is absolutely continuous on `[0, T]`, `u` is a.e. strongly
measurable on `[0, T]` with `uᵀ R u` interval integrable, and `x' = A x + B u` a.e. on `[0, T]`.
-/
def IsFiniteHorizonAdmissible (prob : LQRProblem n m) (T : ℝ) (x₀ : n → ℝ)
    (x : ℝ → n → ℝ) (u : ℝ → m → ℝ) : Prop :=
  x 0 = x₀ ∧
    AbsolutelyContinuousOnInterval x 0 T ∧
    AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
    IntervalIntegrable (fun t ↦ u t ⬝ᵥ (prob.R *ᵥ u t)) volume 0 T ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (prob.A *ᵥ x t + prob.B *ᵥ u t) t

/-- Definitional unfolding of `Optimization.IsFiniteHorizonAdmissible`. -/
theorem isFiniteHorizonAdmissible_def (prob : LQRProblem n m) (T : ℝ) (x₀ : n → ℝ)
    (x : ℝ → n → ℝ) (u : ℝ → m → ℝ) :
    IsFiniteHorizonAdmissible prob T x₀ x u =
      (x 0 = x₀ ∧
        AbsolutelyContinuousOnInterval x 0 T ∧
        AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
        IntervalIntegrable (fun t ↦ u t ⬝ᵥ (prob.R *ᵥ u t)) volume 0 T ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (prob.A *ᵥ x t + prob.B *ᵥ u t) t) := by
  unfold IsFiniteHorizonAdmissible; rfl

/-- Characterization of `Optimization.IsFiniteHorizonAdmissible`. -/
@[simp, grind =]
theorem isFiniteHorizonAdmissible_iff (prob : LQRProblem n m) (T : ℝ) (x₀ : n → ℝ)
    (x : ℝ → n → ℝ) (u : ℝ → m → ℝ) :
    IsFiniteHorizonAdmissible prob T x₀ x u ↔
      x 0 = x₀ ∧
        AbsolutelyContinuousOnInterval x 0 T ∧
        AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
        IntervalIntegrable (fun t ↦ u t ⬝ᵥ (prob.R *ᵥ u t)) volume 0 T ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (prob.A *ᵥ x t + prob.B *ᵥ u t) t := by
  rw [isFiniteHorizonAdmissible_def]

namespace IsFiniteHorizonAdmissible

theorem initial {prob : LQRProblem n m} {T : ℝ} {x₀ : n → ℝ} {x : ℝ → n → ℝ} {u : ℝ → m → ℝ}
    (h : IsFiniteHorizonAdmissible prob T x₀ x u) : x 0 = x₀ :=
  (isFiniteHorizonAdmissible_iff prob T x₀ x u).mp h |>.1

theorem absolutelyContinuousOnInterval {prob : LQRProblem n m} {T : ℝ} {x₀ : n → ℝ}
    {x : ℝ → n → ℝ} {u : ℝ → m → ℝ}
    (h : IsFiniteHorizonAdmissible prob T x₀ x u) : AbsolutelyContinuousOnInterval x 0 T :=
  (isFiniteHorizonAdmissible_iff prob T x₀ x u).mp h |>.2.1

theorem aestronglyMeasurable_control {prob : LQRProblem n m} {T : ℝ} {x₀ : n → ℝ}
    {x : ℝ → n → ℝ} {u : ℝ → m → ℝ}
    (h : IsFiniteHorizonAdmissible prob T x₀ x u) :
    AEStronglyMeasurable u (volume.restrict (Icc 0 T)) :=
  (isFiniteHorizonAdmissible_iff prob T x₀ x u).mp h |>.2.2.1

theorem intervalIntegrable_controlQuad {prob : LQRProblem n m} {T : ℝ} {x₀ : n → ℝ}
    {x : ℝ → n → ℝ} {u : ℝ → m → ℝ}
    (h : IsFiniteHorizonAdmissible prob T x₀ x u) :
    IntervalIntegrable (fun t ↦ u t ⬝ᵥ (prob.R *ᵥ u t)) volume 0 T :=
  (isFiniteHorizonAdmissible_iff prob T x₀ x u).mp h |>.2.2.2.1

theorem ae_hasDerivAt {prob : LQRProblem n m} {T : ℝ} {x₀ : n → ℝ} {x : ℝ → n → ℝ}
    {u : ℝ → m → ℝ} (h : IsFiniteHorizonAdmissible prob T x₀ x u) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (prob.A *ᵥ x t + prob.B *ᵥ u t) t :=
  (isFiniteHorizonAdmissible_iff prob T x₀ x u).mp h |>.2.2.2.2

/-- Classical constructor for `Optimization.IsFiniteHorizonAdmissible` from everywhere
differentiability on `[0, T]` and continuous control on `[0, T]`. -/
theorem of_hasDerivAt {prob : LQRProblem n m} {T : ℝ} (hT : 0 ≤ T) {x₀ : n → ℝ}
    {x : ℝ → n → ℝ} {u : ℝ → m → ℝ} (hx0 : x 0 = x₀)
    (hx_cont : ContinuousOn x (Icc 0 T))
    (hu_cont : ContinuousOn u (Icc 0 T))
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivAt x (prob.A *ᵥ x t + prob.B *ᵥ u t) t) :
    IsFiniteHorizonAdmissible prob T x₀ x u := by
  have hax_cont : ContinuousOn (fun t ↦ prob.A *ᵥ x t + prob.B *ᵥ u t) (Icc 0 T) :=
    ((continuous_const.matrix_mulVec continuous_id).comp_continuousOn hx_cont).add
      ((continuous_const.matrix_mulVec continuous_id).comp_continuousOn hu_cont)
  have hax_int : IntervalIntegrable (fun t ↦ prob.A *ᵥ x t + prob.B *ᵥ u t) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hax_cont.integrableOn_Icc
  have hx_ac : AbsolutelyContinuousOnInterval x 0 T := by
    refine ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable (s := ∅)
      (by rwa [uIcc_of_le hT]) countable_empty ?_ hax_int
    intro t ht
    rw [min_eq_left hT, max_eq_right hT] at ht
    exact hderiv t (Ioo_subset_Icc_self ht.1)
  have hu_int : IntervalIntegrable (fun t ↦ u t ⬝ᵥ (prob.R *ᵥ u t)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (continuousOn_dotProduct hu_cont
        ((continuous_const.matrix_mulVec continuous_id).comp_continuousOn hu_cont)).integrableOn_Icc
  refine (isFiniteHorizonAdmissible_iff prob T x₀ x u).mpr ⟨hx0, hx_ac,
    hu_cont.aestronglyMeasurable measurableSet_Icc, hu_int, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using hderiv t ht

/-- Interval integrability of both the running stage cost and the feedback-residual quadratic
form along any finite-horizon admissible trajectory and continuous matrix curve `P`. -/
theorem intervalIntegrable_lqrStageCost_and_residual [DecidableEq m]
    {prob : LQRProblem n m} {T : ℝ} (hT : 0 ≤ T) {x₀ : n → ℝ} {x : ℝ → n → ℝ} {u : ℝ → m → ℝ}
    {P : ℝ → Matrix n n ℝ} (h : IsFiniteHorizonAdmissible prob T x₀ x u)
    (hP_cont : ContinuousOn P (Icc 0 T)) :
    IntervalIntegrable (fun t ↦ lqrStageCost prob (x t) (u t)) volume 0 T ∧
      IntervalIntegrable
        (fun t ↦ (u t + prob.gain (P t) *ᵥ x t) ⬝ᵥ
          (prob.R *ᵥ (u t + prob.gain (P t) *ᵥ x t))) volume 0 T := by
  have hx_cont : ContinuousOn x (Icc 0 T) := by
    simpa only [uIcc_of_le hT] using h.absolutelyContinuousOnInterval.continuousOn
  have hQ_int : IntervalIntegrable (fun t ↦ x t ⬝ᵥ (prob.Q *ᵥ x t)) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    exact (continuousOn_dotProduct hx_cont
      ((continuous_const.matrix_mulVec continuous_id).comp_continuousOn hx_cont)).integrableOn_Icc
  have hstage : IntervalIntegrable (fun t ↦ lqrStageCost prob (x t) (u t)) volume 0 T := by
    simpa only [lqrStageCost_apply] using hQ_int.add h.intervalIntegrable_controlQuad
  have hK_cont : ContinuousOn (fun t ↦ prob.gain (P t) *ᵥ x t) (Icc 0 T) := by
    have hgain : ContinuousOn (fun t ↦ prob.gain (P t)) (Icc 0 T) := by
      have hmul : Continuous (fun M : Matrix n n ℝ ↦ prob.R⁻¹ * prob.Bᵀ * M) :=
        continuous_const.matrix_mul continuous_id
      have hgain_eq : (fun t ↦ prob.gain (P t)) =
          (fun M : Matrix n n ℝ ↦ prob.R⁻¹ * prob.Bᵀ * M) ∘ P := by
        ext t i j; simp
      rw [hgain_eq]
      exact hmul.comp_continuousOn hP_cont
    exact (continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn (hgain.prodMk hx_cont)
  have hKRK_int : IntegrableOn
      (fun t ↦ (prob.gain (P t) *ᵥ x t) ⬝ᵥ (prob.R *ᵥ (prob.gain (P t) *ᵥ x t))) (Icc 0 T) :=
    (continuousOn_dotProduct hK_cont
      ((continuous_const.matrix_mulVec continuous_id).comp_continuousOn hK_cont)).integrableOn_Icc
  have hu_icc : IntegrableOn (fun t ↦ u t ⬝ᵥ (prob.R *ᵥ u t)) (Icc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp h.intervalIntegrable_controlQuad
  have hres_meas : AEStronglyMeasurable
      (fun t ↦ (u t + prob.gain (P t) *ᵥ x t) ⬝ᵥ
        (prob.R *ᵥ (u t + prob.gain (P t) *ᵥ x t))) (volume.restrict (Icc 0 T)) := by
    have hs : AEStronglyMeasurable (fun t ↦ u t + prob.gain (P t) *ᵥ x t)
        (volume.restrict (Icc 0 T)) :=
      h.aestronglyMeasurable_control.add (hK_cont.aestronglyMeasurable measurableSet_Icc)
    have hquad_cont : Continuous (fun w : m → ℝ ↦ w ⬝ᵥ (prob.R *ᵥ w)) :=
      continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    exact hquad_cont.comp_aestronglyMeasurable hs
  have hres_int : IntervalIntegrable
      (fun t ↦ (u t + prob.gain (P t) *ᵥ x t) ⬝ᵥ
        (prob.R *ᵥ (u t + prob.gain (P t) *ᵥ x t))) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    refine ((hu_icc.const_mul 2).add (hKRK_int.const_mul 2)).mono' hres_meas ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg (posSemidef_quad_nonneg prob.hR.posSemidef _)]
    exact quadForm_add_le_two_mul prob.hR.posSemidef (u t) (prob.gain (P t) *ᵥ x t)
  exact ⟨hstage, hres_int⟩

/-- Interval integrability of the running stage cost along any finite-horizon admissible
trajectory. -/
theorem intervalIntegrable_lqrStageCost {prob : LQRProblem n m} {T : ℝ} (hT : 0 ≤ T)
    {x₀ : n → ℝ} {x : ℝ → n → ℝ} {u : ℝ → m → ℝ}
    (h : IsFiniteHorizonAdmissible prob T x₀ x u) :
    IntervalIntegrable (fun t ↦ lqrStageCost prob (x t) (u t)) volume 0 T := by
  classical
  exact (h.intervalIntegrable_lqrStageCost_and_residual hT
    (continuousOn_const : ContinuousOn (fun _ ↦ (0 : Matrix n n ℝ)) (Icc 0 T))).1

/-- General completion-of-squares identity on `[0, T]` along any symmetric solution `P` of the
Differential Riccati Equation `P'(t) = -prob.careResidual (P t)`. -/
theorem intervalIntegral_lqrStageCost_eq_completion [DecidableEq m]
    {prob : LQRProblem n m} {T : ℝ} (hT : 0 ≤ T) {x₀ : n → ℝ} {x : ℝ → n → ℝ} {u : ℝ → m → ℝ}
    {P : ℝ → Matrix n n ℝ} (h : IsFiniteHorizonAdmissible prob T x₀ x u)
    (hP_symm : ∀ t ∈ Icc 0 T, (P t).IsSymm)
    (hP_deriv : ∀ t ∈ Icc 0 T, HasDerivAt P (-prob.careResidual (P t)) t) :
    (∫ t in (0 : ℝ)..T, lqrStageCost prob (x t) (u t)) =
      x₀ ⬝ᵥ (P 0 *ᵥ x₀) - x T ⬝ᵥ (P T *ᵥ x T) +
        ∫ t in (0 : ℝ)..T,
          (u t + prob.gain (P t) *ᵥ x t) ⬝ᵥ
            (prob.R *ᵥ (u t + prob.gain (P t) *ᵥ x t)) := by
  have hP_cont : ContinuousOn P (Icc 0 T) := continuousOn_matrix_of_hasDerivAt hP_deriv
  have hres_cont : Continuous (fun M : Matrix n n ℝ ↦ -prob.careResidual M) := by
    have : (fun M : Matrix n n ℝ ↦ -prob.careResidual M) =
        fun M ↦ -(prob.Aᵀ * M + M * prob.A - M * prob.B * prob.R⁻¹ * prob.Bᵀ * M + prob.Q) := by
      ext M i j; simp
    rw [this]; fun_prop
  have hP_entry : ∀ i j : n, AbsolutelyContinuousOnInterval (fun t ↦ P t i j) 0 T :=
    absContinuousOnInterval_matrix_of_hasDerivAt hT hP_deriv (hres_cont.comp_continuousOn hP_cont)
  obtain ⟨hstage_int, hres_int⟩ := h.intervalIntegrable_lqrStageCost_and_residual hT hP_cont
  have hV_ac := absContinuousOnInterval_quadForm h.absolutelyContinuousOnInterval hP_entry
  have hV_deriv : ∀ᵐ t, t ∈ uIoc 0 T →
      HasDerivAt (fun τ ↦ x τ ⬝ᵥ (P τ *ᵥ x τ))
        ((u t + prob.gain (P t) *ᵥ x t) ⬝ᵥ (prob.R *ᵥ (u t + prob.gain (P t) *ᵥ x t)) -
          lqrStageCost prob (x t) (u t)) t := by
    rw [uIoc_of_le hT]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp h.ae_hasDerivAt] with t htx ht
    have ht_icc : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
    have hd := hasDerivAt_quadForm_curve (hP_symm t ht_icc) (htx ht_icc) (hP_deriv t ht_icc)
    exact (quadForm_deriv_identity prob (hP_symm t ht_icc) (x t) (u t)) ▸ hd
  have hftc := hV_ac.integral_eq_sub_of_ae_hasDerivAt hV_deriv
  rw [intervalIntegral.integral_sub hres_int hstage_int, h.initial] at hftc
  linarith

end IsFiniteHorizonAdmissible

/-- **Finite-horizon LQR exact completion of squares**: for `T ≥ 0` and any finite-horizon
admissible pair `(x, u)` with `x 0 = x₀`, letting `P := prob.riccatiSol T`,
`J_T(x, u) = x₀ᵀ P(0) x₀ + ∫_0^T (u(t) + K(P(t)) x(t))ᵀ R (u(t) + K(P(t)) x(t)) dt`. -/
theorem finiteHorizonLQRCost_eq_completion_of_squares [DecidableEq n] [DecidableEq m]
    (prob : LQRProblem n m) {T : ℝ} (hT : 0 ≤ T) {x₀ : n → ℝ} {x : ℝ → n → ℝ}
    {u : ℝ → m → ℝ} (hadm : IsFiniteHorizonAdmissible prob T x₀ x u) :
    finiteHorizonLQRCost prob T x u =
      x₀ ⬝ᵥ (prob.riccatiSol T 0 *ᵥ x₀) +
        ∫ t in (0 : ℝ)..T,
          (u t + prob.gain (prob.riccatiSol T t) *ᵥ x t) ⬝ᵥ
            (prob.R *ᵥ (u t + prob.gain (prob.riccatiSol T t) *ᵥ x t)) := by
  have hid := hadm.intervalIntegral_lqrStageCost_eq_completion hT
    (fun t ht ↦ prob.isSymm_riccatiSol_of_le T ht.2)
    (fun t ht ↦ prob.hasDerivAt_riccatiSol_of_le T ht.2)
  rw [finiteHorizonLQRCost_def, hid, prob.riccatiSol_terminal]
  ring

/-- Every finite-horizon admissible pair satisfies `x₀ᵀ P(0) x₀ ≤ J_T(x, u)`. -/
theorem finiteHorizonLQRCost_ge_riccati_quad [DecidableEq n] [DecidableEq m]
    (prob : LQRProblem n m) {T : ℝ} (hT : 0 ≤ T) {x₀ : n → ℝ} {x : ℝ → n → ℝ}
    {u : ℝ → m → ℝ} (hadm : IsFiniteHorizonAdmissible prob T x₀ x u) :
    x₀ ⬝ᵥ (prob.riccatiSol T 0 *ᵥ x₀) ≤ finiteHorizonLQRCost prob T x u := by
  rw [finiteHorizonLQRCost_eq_completion_of_squares prob hT hadm]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hT fun t _ ↦
    posSemidef_quad_nonneg prob.hR.posSemidef _)

section FiniteOptimalConstruction

variable [DecidableEq n] [DecidableEq m]

private noncomputable def closedLoopCLM (prob : LQRProblem n m) (T t : ℝ) :
    (n → ℝ) →L[ℝ] (n → ℝ) :=
  (prob.closedLoop (prob.riccatiSol T t)).mulVecLin.toContinuousLinearMap

private lemma continuous_mulVecCLM {k : Type*} [Fintype k] :
    Continuous (fun M : Matrix k k ℝ ↦ M.mulVecLin.toContinuousLinearMap) := by
  let L : Matrix k k ℝ →ₗ[ℝ] ((k → ℝ) →L[ℝ] (k → ℝ)) :=
    { toFun := fun M ↦ M.mulVecLin.toContinuousLinearMap
      map_add' := fun M N ↦ by ext v i; simp
      map_smul' := fun c M ↦ by ext v i; simp }
  exact L.continuous_of_finiteDimensional

private lemma continuousOn_closedLoopCLM (prob : LQRProblem n m) (T : ℝ) :
    ContinuousOn (closedLoopCLM prob T) (Icc 0 T) := by
  have hP_cont : ContinuousOn (prob.riccatiSol T) (Icc 0 T) :=
    continuousOn_matrix_of_hasDerivAt fun t ht ↦ prob.hasDerivAt_riccatiSol_of_le T ht.2
  have hcl_cont : Continuous (fun M : Matrix n n ℝ ↦ prob.closedLoop M) := by
    have : (fun M : Matrix n n ℝ ↦ prob.closedLoop M) =
        fun M ↦ prob.A - prob.B * (prob.R⁻¹ * prob.Bᵀ * M) := funext fun M ↦ by
      rw [prob.closedLoop_def, Matrix.careClosedLoop_def, Matrix.careGain_def]
    rw [this]; fun_prop
  exact continuous_mulVecCLM.comp_continuousOn (hcl_cont.comp_continuousOn hP_cont)

private lemma isCaratheodoryLipschitzOn_closedLoop (prob : LQRProblem n m) {T : ℝ} (hT : 0 ≤ T) :
    ODE.IsCaratheodoryLipschitzOn (fun t x ↦ closedLoopCLM prob T t x + 0) 0 T
      (fun t ↦ ‖closedLoopCLM prob T t‖) :=
  ODE.isCaratheodoryLipschitzOn_linear hT
    ((continuousOn_closedLoopCLM prob T).aestronglyMeasurable measurableSet_Icc)
    ((continuousOn_closedLoopCLM prob T).norm.integrableOn_Icc)
    (integrableOn_zero)

namespace LQRProblem

/-- Unique finite-horizon optimal closed-loop trajectory starting at `x₀`, solving
`x'(t) = prob.closedLoop (prob.riccatiSol T t) *ᵥ x(t)` on `[0, T]` (`T ≥ 0`) via Carathéodory
existence. -/
noncomputable def finiteOptimalState (prob : LQRProblem n m) (T : ℝ) (x₀ : n → ℝ) (t : ℝ) :
    n → ℝ :=
  if hT : 0 ≤ T then (isCaratheodoryLipschitzOn_closedLoop prob hT).forwardSol x₀ t else x₀

@[simp, grind =]
theorem finiteOptimalState_zero (prob : LQRProblem n m) (T : ℝ) (x₀ : n → ℝ) :
    prob.finiteOptimalState T x₀ 0 = x₀ := by
  dsimp only [finiteOptimalState]; split_ifs with hT
  · exact (isCaratheodoryLipschitzOn_closedLoop prob hT).forwardSol_initial x₀
  · rfl

private lemma finiteOptimalState_eq_forwardSol (prob : LQRProblem n m) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : n → ℝ) :
    prob.finiteOptimalState T x₀ =
      (isCaratheodoryLipschitzOn_closedLoop prob hT).forwardSol x₀ := by
  ext t; dsimp only [finiteOptimalState]; simp [hT]

theorem continuousOn_finiteOptimalState (prob : LQRProblem n m) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : n → ℝ) : ContinuousOn (prob.finiteOptimalState T x₀) (Icc 0 T) := by
  rw [prob.finiteOptimalState_eq_forwardSol hT]
  exact (isCaratheodoryLipschitzOn_closedLoop prob hT).continuousOn_forwardSol x₀

theorem absolutelyContinuousOnInterval_finiteOptimalState (prob : LQRProblem n m) {T : ℝ}
    (hT : 0 ≤ T) (x₀ : n → ℝ) :
    AbsolutelyContinuousOnInterval (prob.finiteOptimalState T x₀) 0 T := by
  rw [prob.finiteOptimalState_eq_forwardSol hT]
  exact (isCaratheodoryLipschitzOn_closedLoop prob hT).absolutelyContinuousOnInterval_forwardSol x₀

theorem finiteOptimalState_eq_add_intervalIntegral (prob : LQRProblem n m) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : n → ℝ) :
    ∀ t ∈ Icc 0 T, prob.finiteOptimalState T x₀ t =
      x₀ + ∫ s in (0 : ℝ)..t, prob.closedLoop (prob.riccatiSol T s) *ᵥ
        prob.finiteOptimalState T x₀ s := by
  intro t ht
  rw [prob.finiteOptimalState_eq_forwardSol hT]
  simpa [closedLoopCLM, add_zero] using
    (isCaratheodoryLipschitzOn_closedLoop prob hT).forwardSol_eq_add_intervalIntegral x₀ t ht

theorem ae_hasDerivAt_finiteOptimalState (prob : LQRProblem n m) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : n → ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (prob.finiteOptimalState T x₀)
        (prob.closedLoop (prob.riccatiSol T t) *ᵥ prob.finiteOptimalState T x₀ t) t := by
  rw [prob.finiteOptimalState_eq_forwardSol hT]
  simpa [closedLoopCLM, add_zero] using
    (isCaratheodoryLipschitzOn_closedLoop prob hT).ae_hasDerivAt_forwardSol x₀

/-- Optimal finite-horizon state-feedback control `-prob.gain (prob.riccatiSol T t) *ᵥ x*(t)`. -/
@[expose] noncomputable def finiteOptimalControl (prob : LQRProblem n m) (T : ℝ) (x₀ : n → ℝ)
    (t : ℝ) : m → ℝ :=
  -prob.gain (prob.riccatiSol T t) *ᵥ prob.finiteOptimalState T x₀ t

theorem finiteOptimalControl_def (prob : LQRProblem n m) (T : ℝ) (x₀ : n → ℝ) :
    prob.finiteOptimalControl T x₀ = fun t ↦
      -prob.gain (prob.riccatiSol T t) *ᵥ prob.finiteOptimalState T x₀ t := rfl

@[simp, grind =]
theorem finiteOptimalControl_apply (prob : LQRProblem n m) (T : ℝ) (x₀ : n → ℝ) (t : ℝ) :
    prob.finiteOptimalControl T x₀ t =
      -prob.gain (prob.riccatiSol T t) *ᵥ prob.finiteOptimalState T x₀ t := rfl

theorem continuousOn_finiteOptimalControl (prob : LQRProblem n m) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : n → ℝ) : ContinuousOn (prob.finiteOptimalControl T x₀) (Icc 0 T) := by
  have hP_cont : ContinuousOn (prob.riccatiSol T) (Icc 0 T) :=
    continuousOn_matrix_of_hasDerivAt fun t ht ↦ prob.hasDerivAt_riccatiSol_of_le T ht.2
  have hgain : ContinuousOn (fun t ↦ -prob.gain (prob.riccatiSol T t)) (Icc 0 T) := by
    have hcont : Continuous (fun M : Matrix n n ℝ ↦ -(prob.R⁻¹ * prob.Bᵀ * M)) := by fun_prop
    have heq : (fun t ↦ -prob.gain (prob.riccatiSol T t)) =
        (fun M : Matrix n n ℝ ↦ -(prob.R⁻¹ * prob.Bᵀ * M)) ∘ prob.riccatiSol T := by
      ext t i j; simp
    rw [heq]
    exact hcont.comp_continuousOn hP_cont
  exact (continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn
    (hgain.prodMk (prob.continuousOn_finiteOptimalState hT x₀))

/-- Admissibility of `(prob.finiteOptimalState T x₀, prob.finiteOptimalControl T x₀)` on `[0, T]`.
-/
theorem isFiniteHorizonAdmissible_finiteOptimal (prob : LQRProblem n m) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : n → ℝ) :
    IsFiniteHorizonAdmissible prob T x₀
      (prob.finiteOptimalState T x₀) (prob.finiteOptimalControl T x₀) := by
  have hu_cont := prob.continuousOn_finiteOptimalControl hT x₀
  have hu_int : IntervalIntegrable
      (fun t ↦ prob.finiteOptimalControl T x₀ t ⬝ᵥ
        (prob.R *ᵥ prob.finiteOptimalControl T x₀ t)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (continuousOn_dotProduct hu_cont
        ((continuous_const.matrix_mulVec continuous_id).comp_continuousOn hu_cont)).integrableOn_Icc
  refine (isFiniteHorizonAdmissible_iff prob T x₀ _ _).mpr ⟨prob.finiteOptimalState_zero T x₀,
    prob.absolutelyContinuousOnInterval_finiteOptimalState hT x₀,
    hu_cont.aestronglyMeasurable measurableSet_Icc, hu_int, ?_⟩
  filter_upwards [prob.ae_hasDerivAt_finiteOptimalState hT x₀] with t ht
  have hrhs : prob.A *ᵥ prob.finiteOptimalState T x₀ t +
      prob.B *ᵥ prob.finiteOptimalControl T x₀ t =
      prob.closedLoop (prob.riccatiSol T t) *ᵥ prob.finiteOptimalState T x₀ t := by
    simp only [finiteOptimalControl_apply, prob.closedLoop_def, Matrix.careClosedLoop_def,
      prob.gain_def, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.add_mulVec, sub_eq_add_neg]
  exact hrhs ▸ ht

/-- Exact optimal finite-horizon LQR value: `J_T(x*, u*) = x₀ᵀ P(0) x₀`. -/
theorem finiteHorizonLQRCost_finiteOptimal (prob : LQRProblem n m) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : n → ℝ) :
    finiteHorizonLQRCost prob T
        (prob.finiteOptimalState T x₀) (prob.finiteOptimalControl T x₀) =
      x₀ ⬝ᵥ (prob.riccatiSol T 0 *ᵥ x₀) := by
  rw [finiteHorizonLQRCost_eq_completion_of_squares prob hT
    (prob.isFiniteHorizonAdmissible_finiteOptimal hT x₀)]
  have h0 : ∀ t, prob.finiteOptimalControl T x₀ t +
      prob.gain (prob.riccatiSol T t) *ᵥ prob.finiteOptimalState T x₀ t = 0 := fun t ↦ by
    simp [finiteOptimalControl_apply, Matrix.neg_mulVec]
  simp_rw [h0, Matrix.mulVec_zero, dotProduct_zero, intervalIntegral.integral_zero, add_zero]

/-- **Global finite-horizon LQR optimality**: `(finiteOptimalState, finiteOptimalControl)`
minimizes `finiteHorizonLQRCost` among all `IsFiniteHorizonAdmissible` pairs on `[0, T]`. -/
theorem finiteHorizonLQRCost_finiteOptimal_le (prob : LQRProblem n m) {T : ℝ} (hT : 0 ≤ T)
    {x₀ : n → ℝ} {x : ℝ → n → ℝ} {u : ℝ → m → ℝ}
    (hadm : IsFiniteHorizonAdmissible prob T x₀ x u) :
    finiteHorizonLQRCost prob T
        (prob.finiteOptimalState T x₀) (prob.finiteOptimalControl T x₀) ≤
      finiteHorizonLQRCost prob T x u := by
  rw [prob.finiteHorizonLQRCost_finiteOptimal hT x₀]
  exact finiteHorizonLQRCost_ge_riccati_quad prob hT hadm

/-- **Finite-horizon LQR uniqueness**: an admissible pair `(x, u)` achieves the optimal cost
`J_T(x*, u*) = x₀ᵀ P(0) x₀` if and only if `u = u*` almost everywhere on `[0, T]` and `x = x*`
everywhere on `[0, T]`. -/
theorem finiteHorizonLQRCost_eq_optimal_iff (prob : LQRProblem n m) {T : ℝ} (hT : 0 ≤ T)
    {x₀ : n → ℝ} {x : ℝ → n → ℝ} {u : ℝ → m → ℝ}
    (hadm : IsFiniteHorizonAdmissible prob T x₀ x u) :
    finiteHorizonLQRCost prob T x u =
        finiteHorizonLQRCost prob T
          (prob.finiteOptimalState T x₀) (prob.finiteOptimalControl T x₀) ↔
      u =ᵐ[volume.restrict (Icc 0 T)] prob.finiteOptimalControl T x₀ ∧
        Set.EqOn x (prob.finiteOptimalState T x₀) (Icc 0 T) := by
  constructor
  · intro heq
    rw [finiteHorizonLQRCost_eq_completion_of_squares prob hT hadm,
      prob.finiteHorizonLQRCost_finiteOptimal hT x₀] at heq
    have hint0 : ∫ t in (0 : ℝ)..T,
        (u t + prob.gain (prob.riccatiSol T t) *ᵥ x t) ⬝ᵥ
          (prob.R *ᵥ (u t + prob.gain (prob.riccatiSol T t) *ᵥ x t)) = 0 := by linarith
    have hP_cont : ContinuousOn (prob.riccatiSol T) (Icc 0 T) :=
      continuousOn_matrix_of_hasDerivAt fun t ht ↦ prob.hasDerivAt_riccatiSol_of_le T ht.2
    have hres_int := (hadm.intervalIntegrable_lqrStageCost_and_residual hT hP_cont).2
    rw [intervalIntegral.integral_of_le hT] at hint0
    have hint_icc : ∫ t in Icc 0 T,
        (u t + prob.gain (prob.riccatiSol T t) *ᵥ x t) ⬝ᵥ
          (prob.R *ᵥ (u t + prob.gain (prob.riccatiSol T t) *ᵥ x t)) = 0 := by
      rwa [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have hres_icc : IntegrableOn
        (fun t ↦ (u t + prob.gain (prob.riccatiSol T t) *ᵥ x t) ⬝ᵥ
          (prob.R *ᵥ (u t + prob.gain (prob.riccatiSol T t) *ᵥ x t))) (Icc 0 T) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hres_int
    have hae_zero := (setIntegral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun t ↦ posSemidef_quad_nonneg prob.hR.posSemidef _) hres_icc).mp
      hint_icc
    have hae_u_eq : ∀ᵐ t ∂volume.restrict (Icc 0 T),
        u t = -prob.gain (prob.riccatiSol T t) *ᵥ x t := by
      filter_upwards [hae_zero] with t ht
      have h0 : u t + prob.gain (prob.riccatiSol T t) *ᵥ x t = 0 :=
        (posDef_quad_eq_zero_iff prob.hR _).mp ht
      rw [eq_neg_iff_add_eq_zero.mpr h0, Matrix.neg_mulVec]
    have hcl_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt x (prob.closedLoop (prob.riccatiSol T t) *ᵥ x t) t := by
      filter_upwards [hadm.ae_hasDerivAt, hae_u_eq] with t hdx hdu
      have hrhs : prob.A *ᵥ x t + prob.B *ᵥ u t =
          prob.closedLoop (prob.riccatiSol T t) *ᵥ x t := by
        rw [hdu, prob.closedLoop_def, Matrix.careClosedLoop_def, prob.gain_def, Matrix.sub_mulVec,
          Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec, sub_eq_add_neg]
      exact hrhs ▸ hdx
    have hx_cont : ContinuousOn x (Icc 0 T) := by
      simpa only [uIcc_of_le hT] using hadm.absolutelyContinuousOnInterval.continuousOn
    have hcl_int : IntegrableOn (fun t ↦ closedLoopCLM prob T t (x t) + 0) (Icc 0 T) :=
      (isCaratheodoryLipschitzOn_closedLoop prob hT).integrableOn_comp hx_cont
    have hx_sol :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hT hcl_int).mp ⟨hadm.absolutelyContinuousOnInterval,
          by simpa [closedLoopCLM, add_zero] using hcl_deriv⟩
    have hEqOn : Set.EqOn x (prob.finiteOptimalState T x₀) (Icc 0 T) := by
      rw [prob.finiteOptimalState_eq_forwardSol hT]
      exact (isCaratheodoryLipschitzOn_closedLoop prob
        hT).eqOn_forwardSol_of_eq_add_intervalIntegral
        hx_cont fun t ht ↦ by rw [← hadm.initial]; exact hx_sol t ht
    have hae_u_opt : u =ᵐ[volume.restrict (Icc 0 T)] prob.finiteOptimalControl T x₀ := by
      filter_upwards [hae_u_eq, ae_restrict_mem measurableSet_Icc] with t hdu ht
      rw [hdu, finiteOptimalControl_apply, hEqOn ht]
    exact ⟨hae_u_opt, hEqOn⟩
  · rintro ⟨hu_ae, hx_eq⟩
    rw [finiteHorizonLQRCost_eq_completion_of_squares prob hT hadm,
      prob.finiteHorizonLQRCost_finiteOptimal hT x₀]
    have hae : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
        (u t + prob.gain (prob.riccatiSol T t) *ᵥ x t) ⬝ᵥ
          (prob.R *ᵥ (u t + prob.gain (prob.riccatiSol T t) *ᵥ x t)) = 0 := by
      rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
      filter_upwards [hu_ae, ae_restrict_mem measurableSet_Icc] with t htu ht
      rw [htu, finiteOptimalControl_apply, hx_eq ht, Matrix.neg_mulVec, neg_add_cancel,
        Matrix.mulVec_zero, dotProduct_zero]
    rw [intervalIntegral.integral_of_le hT, integral_eq_zero_of_ae hae, add_zero]

end LQRProblem

end FiniteOptimalConstruction

end FiniteHorizonLQR

end Optimization
