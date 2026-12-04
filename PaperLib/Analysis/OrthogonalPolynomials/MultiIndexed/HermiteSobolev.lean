module

public import PaperLib.Analysis.OrthogonalPolynomials.MultiIndexed.Hermite
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Algebra.Support
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic

import PaperLib.Analysis.OrthogonalPolynomials.HermiteZeros
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.MemLp
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval

/-!
# Hermite-Sobolev Approximation for Smooth Compactly Supported Functions

Establishes rapid decay of Hermite expansion coefficients for smooth compactly supported
functions `w : ℝ → ℝ` via powers of the harmonic-oscillator operator `-d²/dx² + x²`, and proves
`L²(ℝ)` convergence of Hermite partial sums `Polynomial.hermitePartialSum w N` under arbitrary
words `Polynomial.schwartzWordOp ops` built from position multiplication (`x ↦ x * f x`) and
differentiation (`deriv f`).

## Main declarations

* `Polynomial.hermiteOscillatorEigen_eq_mul_hermiteFunction`: proportionality between
  `Polynomial.hermiteOscillatorEigen k` and `TauCeti.hermiteFunction k`.
* `Polynomial.schwartzWordOp`, `Polynomial.schwartzWordOp_def`,
  `Polynomial.schwartzWordOp_nil`, `Polynomial.schwartzWordOp_cons`,
  `Polynomial.schwartzWordOp_append_singleton`, `Polynomial.schwartzWordOp_contDiff`,
  `Polynomial.schwartzWordOp_hasCompactSupport`, `Polynomial.schwartzWordOp_sub`,
  `Polynomial.schwartzWordOp_add`, `Polynomial.schwartzWordOp_const_mul`: iterated position
  and derivative word operators on `ℝ → ℝ` and their regularity/linearity properties.
* `Polynomial.hermitePartialSum`, `Polynomial.hermitePartialSum_def`,
  `Polynomial.tendsto_integral_mul_schwartzWordOp_hermitePartialSum`: convergence of
  `∫ x, f x * schwartzWordOp ops (hermitePartialSum w N) x` to `∫ x, f x * schwartzWordOp ops w x`
  for every `f ∈ L²(ℝ)`, `w ∈ C_c^∞(ℝ)`, and word `ops : List Bool`.
-/

public section

noncomputable section

open Finset Filter MeasureTheory Set
open scoped ContDiff Nat Topology

namespace Polynomial

/-! ### 1. Harmonic-Oscillator Bridge and Hermite Function `L²` Helpers -/

/-- Exact proportionality relating `Polynomial.hermiteOscillatorEigen k` to the normalized
`TauCeti.hermiteFunction k`. -/
theorem hermiteOscillatorEigen_eq_mul_hermiteFunction (k : ℕ) (x : ℝ) :
    hermiteOscillatorEigen k x =
      (Real.sqrt 2) ^ k * Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi) *
        TauCeti.hermiteFunction k x := by
  rw [hermiteOscillatorEigen_def, TauCeti.hermiteFunction_def,
    eval_physicistsHermiteR_eq_eval_hermiteℝ, TauCeti.eval_hermiteℝ]
  have hnorm : Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi) ≠ 0 :=
    TauCeti.sqrt_factorial_mul_sqrt_pi_ne_zero k
  have hmul : Real.sqrt 2 * x = x * Real.sqrt 2 := mul_comm _ _
  have hexp : -x ^ 2 / 2 = -(x ^ 2 / 2) := by ring
  rw [hmul, hexp]
  field_simp [hnorm]

private lemma memLp_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) 2 volume) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := _root_.funext fun x ↦ Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma lp_coeFn_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Lp ℝ 2 volume) :
    (↑(∑ i ∈ s, f i) : ℝ → ℝ) =ᵐ[volume] fun x ↦ ∑ i ∈ s, (f i : ℝ → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact Lp.coeFn_zero ℝ 2 volume
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hih
    rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]

private lemma memLp_two_of_contDiff_hasCompactSupport {w : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hsupp : HasCompactSupport w) :
    MemLp w 2 volume :=
  (memLp_two_iff_integrable_sq hw.continuous.aestronglyMeasurable).mpr (by
    simp_rw [sq]
    exact (hw.continuous.mul hw.continuous).integrable_of_hasCompactSupport hsupp.mul_right)

private lemma inner_toLp_hermiteFunctionLp {v : ℝ → ℝ} (hv : MemLp v 2 volume) (n : ℕ) :
    inner ℝ (hv.toLp v) (TauCeti.hermiteFunctionLp ℝ n) =
      ∫ x : ℝ, v x * TauCeti.hermiteFunction n x := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hv.coeFn_toLp, TauCeti.coeFn_hermiteFunctionLp_real n] with x h1 h2
  simp [h1, h2, mul_comm]

/-! ### 2. Position-and-Derivative Word Operators -/

private noncomputable def applyOp1 : Bool → (ℝ → ℝ) → (ℝ → ℝ)
  | false, f => fun x ↦ x * f x
  | true, f => deriv f

/-- Applies a word `ops : List Bool` of position multiplications (`false`, `f ↦ (x ↦ x * f x)`)
and differentiations (`true`, `f ↦ deriv f`) from right to left to `f : ℝ → ℝ`. -/
def schwartzWordOp : List Bool → (ℝ → ℝ) → (ℝ → ℝ)
  | [], f => f
  | b :: ops, f => applyOp1 b (schwartzWordOp ops f)

/-- Definitional expansion of `Polynomial.schwartzWordOp`. -/
theorem schwartzWordOp_def (ops : List Bool) (f : ℝ → ℝ) :
    schwartzWordOp ops f = match ops with
      | [] => f
      | b :: rest =>
        if b then deriv (schwartzWordOp rest f) else fun x ↦ x * schwartzWordOp rest f x := by
  cases ops with
  | nil => rfl
  | cons b rest =>
    cases b with
    | false => rfl
    | true => rfl

/-- Evaluation of `Polynomial.schwartzWordOp` on the empty word `[]`. -/
@[simp, grind =]
theorem schwartzWordOp_nil (f : ℝ → ℝ) : schwartzWordOp [] f = f := by
  simp only [schwartzWordOp]

/-- Step equation for `Polynomial.schwartzWordOp (b :: ops)`. -/
theorem schwartzWordOp_cons (b : Bool) (ops : List Bool) (f : ℝ → ℝ) :
    schwartzWordOp (b :: ops) f =
      if b then deriv (schwartzWordOp ops f) else fun x ↦ x * schwartzWordOp ops f x := by
  cases b <;> rfl

/-- Right-append equation for `Polynomial.schwartzWordOp (ops ++ [b])`. -/
theorem schwartzWordOp_append_singleton (ops : List Bool) (b : Bool) (f : ℝ → ℝ) :
    schwartzWordOp (ops ++ [b]) f =
      schwartzWordOp ops (if b then deriv f else fun x ↦ x * f x) := by
  induction ops with
  | nil => cases b <;> rfl
  | cons b' ops ih =>
    simp only [List.cons_append, schwartzWordOp, ih]

private lemma applyOp1_contDiff_infty {b : Bool} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (applyOp1 b f) := by
  cases b with
  | false => exact contDiff_id.mul hf
  | true => exact (contDiff_infty_iff_deriv.mp hf).2

private lemma applyOp1_hasCompactSupport {b : Bool} {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (applyOp1 b f) := by
  cases b with
  | false => exact hf.mul_left
  | true => exact hf.deriv

/-- Smoothness (`C^∞`) preservation under `Polynomial.schwartzWordOp`. -/
theorem schwartzWordOp_contDiff :
    ∀ (ops : List Bool) {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (schwartzWordOp ops f)
  | [], _, hf => hf
  | _ :: ops, _, hf => applyOp1_contDiff_infty (schwartzWordOp_contDiff ops hf)

/-- Compact-support preservation under `Polynomial.schwartzWordOp`. -/
theorem schwartzWordOp_hasCompactSupport :
    ∀ (ops : List Bool) {f : ℝ → ℝ},
      HasCompactSupport f → HasCompactSupport (schwartzWordOp ops f)
  | [], _, hf => hf
  | _ :: ops, _, hf => applyOp1_hasCompactSupport (schwartzWordOp_hasCompactSupport ops hf)

private lemma applyOp1_sub {b : Bool} {f g : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    applyOp1 b (fun x ↦ f x - g x) = fun x ↦ applyOp1 b f x - applyOp1 b g x := by
  ext x
  cases b with
  | false => simp only [applyOp1]; ring
  | true => exact deriv_fun_sub (hf x) (hg x)

private lemma applyOp1_add {b : Bool} {f g : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    applyOp1 b (fun x ↦ f x + g x) = fun x ↦ applyOp1 b f x + applyOp1 b g x := by
  ext x
  cases b with
  | false => simp only [applyOp1]; ring
  | true => exact deriv_fun_add (hf x) (hg x)

private lemma applyOp1_const_mul {b : Bool} (c : ℝ) (f : ℝ → ℝ) :
    applyOp1 b (fun x ↦ c * f x) = fun x ↦ c * applyOp1 b f x := by
  ext x
  cases b with
  | false => simp only [applyOp1]; ring
  | true => exact deriv_const_mul_field c

/-- Subtractivity of `Polynomial.schwartzWordOp` on smooth functions. -/
theorem schwartzWordOp_sub :
    ∀ (ops : List Bool) {f g : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      schwartzWordOp ops (fun x ↦ f x - g x) =
        fun x ↦ schwartzWordOp ops f x - schwartzWordOp ops g x
  | [], _, _, _, _ => rfl
  | _ :: ops, _, _, hf, hg => by
    have h1 := schwartzWordOp_contDiff ops hf
    have h2 := schwartzWordOp_contDiff ops hg
    rw [schwartzWordOp, schwartzWordOp, schwartzWordOp_sub ops hf hg,
      applyOp1_sub (h1.differentiable (by simp)) (h2.differentiable (by simp))]
    rfl

/-- Additivity of `Polynomial.schwartzWordOp` on smooth functions. -/
theorem schwartzWordOp_add :
    ∀ (ops : List Bool) {f g : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      schwartzWordOp ops (fun x ↦ f x + g x) =
        fun x ↦ schwartzWordOp ops f x + schwartzWordOp ops g x
  | [], _, _, _, _ => rfl
  | _ :: ops, _, _, hf, hg => by
    have h1 := schwartzWordOp_contDiff ops hf
    have h2 := schwartzWordOp_contDiff ops hg
    rw [schwartzWordOp, schwartzWordOp, schwartzWordOp_add ops hf hg,
      applyOp1_add (h1.differentiable (by simp)) (h2.differentiable (by simp))]
    rfl

/-- Scalar homogeneity of `Polynomial.schwartzWordOp`. -/
theorem schwartzWordOp_const_mul :
    ∀ (ops : List Bool) (c : ℝ) (f : ℝ → ℝ),
      schwartzWordOp ops (fun x ↦ c * f x) = fun x ↦ c * schwartzWordOp ops f x
  | [], _, _ => rfl
  | _ :: ops, c, f => by
    rw [schwartzWordOp, schwartzWordOp, schwartzWordOp_const_mul ops c f, applyOp1_const_mul]

/-! ### 3. Hermite Partial Sums, Oscillator Coefficient Decay, and Convergence -/

/-- The `N`-th partial sum of the orthonormal Hermite function expansion of `w : ℝ → ℝ`. -/
def hermitePartialSum (w : ℝ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, (∫ t : ℝ, w t * TauCeti.hermiteFunction n t) * TauCeti.hermiteFunction n x

/-- Definitional expansion of `Polynomial.hermitePartialSum`. -/
theorem hermitePartialSum_def (w : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    hermitePartialSum w N x =
      ∑ n ∈ Finset.range N,
        (∫ t : ℝ, w t * TauCeti.hermiteFunction n t) * TauCeti.hermiteFunction n x := by
  rw [hermitePartialSum]

private lemma contDiff_hermitePartialSum (w : ℝ → ℝ) (N : ℕ) :
    ContDiff ℝ ∞ (hermitePartialSum w N) :=
  ContDiff.sum fun n _ ↦ contDiff_const.mul ((TauCeti.contDiff_hermiteFunction n).of_le le_top)

private lemma integral_mul_deriv_compact_eq {u v : ℝ → ℝ}
    (hu : ContDiff ℝ ∞ u) (hu_supp : HasCompactSupport u)
    (hv : ContDiff ℝ ∞ v) :
    ∫ x : ℝ, deriv u x * v x = -∫ x : ℝ, u x * deriv v x := by
  have h1 := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := u) (u' := deriv u) (v := v) (v' := deriv v)
    (fun x _ ↦ (hu.differentiable (by simp) x).hasDerivAt)
    (fun x _ ↦ (hv.differentiable (by simp) x).hasDerivAt)
    ((hu.continuous.mul (hv.continuous_deriv (by simp))).integrable_of_hasCompactSupport
      hu_supp.mul_right)
    (((hu.continuous_deriv (by simp)).mul hv.continuous).integrable_of_hasCompactSupport
      hu_supp.deriv.mul_right)
    ((hu.continuous.mul hv.continuous).integrable_of_hasCompactSupport hu_supp.mul_right)
  linarith

private noncomputable def oscOp (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (deriv v) x + x ^ 2 * v x

private lemma oscOp_contDiff_infty {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (oscOp v) :=
  ((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hv).2).2).neg.add
    ((contDiff_id.pow 2).mul hv)

private lemma oscOp_hasCompactSupport {v : ℝ → ℝ} (hv : HasCompactSupport v) :
    HasCompactSupport (oscOp v) :=
  (hv.deriv.deriv.neg).add hv.mul_left

private lemma oscOp_iter_contDiff_infty :
    ∀ (M : ℕ) {v : ℝ → ℝ}, ContDiff ℝ ∞ v → ContDiff ℝ ∞ (oscOp^[M] v)
  | 0, _, hv => hv
  | M + 1, _, hv => by
    rw [Function.iterate_succ_apply']
    exact oscOp_contDiff_infty (oscOp_iter_contDiff_infty M hv)

private lemma oscOp_iter_hasCompactSupport :
    ∀ (M : ℕ) {v : ℝ → ℝ}, HasCompactSupport v → HasCompactSupport (oscOp^[M] v)
  | 0, _, hv => hv
  | M + 1, _, hv => by
    rw [Function.iterate_succ_apply']
    exact oscOp_hasCompactSupport (oscOp_iter_hasCompactSupport M hv)

private lemma integral_oscOp_mul_hermiteFunction {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (hv_supp : HasCompactSupport v) (n : ℕ) :
    ∫ x : ℝ, oscOp v x * TauCeti.hermiteFunction n x =
      (2 * (n : ℝ) + 1) * ∫ x : ℝ, v x * TauCeti.hermiteFunction n x := by
  let e := TauCeti.hermiteFunction n
  have he : ContDiff ℝ ∞ e := (TauCeti.contDiff_hermiteFunction n).of_le le_top
  have hd_v : ContDiff ℝ ∞ (deriv v) := (contDiff_infty_iff_deriv.mp hv).2
  have hd_e : ContDiff ℝ ∞ (deriv e) := (contDiff_infty_iff_deriv.mp he).2
  have hibp1 := integral_mul_deriv_compact_eq hd_v hv_supp.deriv he
  have hibp2 := integral_mul_deriv_compact_eq hv hv_supp hd_e
  have h1 : Integrable (fun x : ℝ ↦ (-deriv (deriv v) x) * e x) volume :=
    (((hd_v.continuous_deriv (by simp)).neg.mul he.continuous).integrable_of_hasCompactSupport
      hv_supp.deriv.deriv.neg.mul_right)
  have h2 : Integrable (fun x : ℝ ↦ (x ^ 2 * v x) * e x) volume :=
    ((((continuous_pow 2).mul hv.continuous).mul he.continuous).integrable_of_hasCompactSupport
      hv_supp.mul_left.mul_right)
  have hadd : (fun x : ℝ ↦ oscOp v x * e x) =
      (fun x : ℝ ↦ (-deriv (deriv v) x) * e x + (x ^ 2 * v x) * e x) :=
    _root_.funext fun x ↦ by simp only [oscOp]; ring
  rw [hadd, integral_add h1 h2]
  have hleft : ∫ x : ℝ, (-deriv (deriv v) x) * e x =
      ∫ x : ℝ, v x * (-deriv (deriv e) x) := by
    simp_rw [neg_mul, mul_neg, integral_neg]
    rw [hibp1, neg_neg, hibp2]
  have hright : ∫ x : ℝ, (x ^ 2 * v x) * e x = ∫ x : ℝ, v x * (x ^ 2 * e x) :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have h3 : Integrable (fun x : ℝ ↦ v x * (-deriv (deriv e) x)) volume :=
    ((hv.continuous.mul (hd_e.continuous_deriv (by simp)).neg).integrable_of_hasCompactSupport
      hv_supp.mul_right)
  have h4 : Integrable (fun x : ℝ ↦ v x * (x ^ 2 * e x)) volume :=
    ((hv.continuous.mul ((continuous_pow 2).mul he.continuous)).integrable_of_hasCompactSupport
      hv_supp.mul_right)
  rw [hleft, hright, ← integral_add h3 h4]
  have hosc : (fun x : ℝ ↦ v x * (-deriv (deriv e) x) + v x * (x ^ 2 * e x)) =
      fun x ↦ (2 * (n : ℝ) + 1) * (v x * e x) := _root_.funext fun x ↦ by
    have ho := TauCeti.hermiteFunction_oscillator n x
    dsimp only [e] at *
    linear_combination v x * ho
  rw [hosc, integral_const_mul]

private lemma hermiteCoeff_oscOp_iter {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (hv_supp : HasCompactSupport v) (M n : ℕ) :
    ∫ x : ℝ, oscOp^[M] v x * TauCeti.hermiteFunction n x =
      (2 * (n : ℝ) + 1) ^ M * ∫ x : ℝ, v x * TauCeti.hermiteFunction n x := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Function.iterate_succ_apply', integral_oscOp_mul_hermiteFunction
      (oscOp_iter_contDiff_infty M hv) (oscOp_iter_hasCompactSupport M hv_supp), ih]
    ring

private lemma hermiteCoeff_bound_of_contDiff_hasCompactSupport {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (hv_supp : HasCompactSupport v) (M n : ℕ) :
    (2 * (n : ℝ) + 1) ^ M * |∫ x : ℝ, v x * TauCeti.hermiteFunction n x| ≤
      ‖(memLp_two_of_contDiff_hasCompactSupport (oscOp_iter_contDiff_infty M hv)
        (oscOp_iter_hasCompactSupport M hv_supp)).toLp (oscOp^[M] v)‖ := by
  have hpos : (0 : ℝ) ≤ (2 * (n : ℝ) + 1) ^ M := by positivity
  rw [← abs_of_nonneg hpos, ← abs_mul, ← hermiteCoeff_oscOp_iter hv hv_supp M n,
    ← inner_toLp_hermiteFunctionLp
      (memLp_two_of_contDiff_hasCompactSupport (oscOp_iter_contDiff_infty M hv)
        (oscOp_iter_hasCompactSupport M hv_supp)) n]
  simpa [TauCeti.norm_hermiteFunctionLp, mul_one] using
    abs_real_inner_le_norm
      ((memLp_two_of_contDiff_hasCompactSupport (oscOp_iter_contDiff_infty M hv)
        (oscOp_iter_hasCompactSupport M hv_supp)).toLp (oscOp^[M] v))
      (TauCeti.hermiteFunctionLp ℝ n)

private lemma integral_applyOp1_mul_hermiteFunction {w : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hw_supp : HasCompactSupport w) (b : Bool) (n : ℕ) :
    (b = false → ∫ x : ℝ, applyOp1 false w x * TauCeti.hermiteFunction n x =
      Real.sqrt (((n : ℝ) + 1) / 2) * (∫ x : ℝ, w x * TauCeti.hermiteFunction (n + 1) x) +
      Real.sqrt ((n : ℝ) / 2) * (∫ x : ℝ, w x * TauCeti.hermiteFunction (n - 1) x)) ∧
    (b = true → ∫ x : ℝ, applyOp1 true w x * TauCeti.hermiteFunction n x =
      Real.sqrt (((n : ℝ) + 1) / 2) * (∫ x : ℝ, w x * TauCeti.hermiteFunction (n + 1) x) -
      Real.sqrt ((n : ℝ) / 2) * (∫ x : ℝ, w x * TauCeti.hermiteFunction (n - 1) x)) := by
  have hint : ∀ k : ℕ, Integrable (fun x : ℝ ↦ w x * TauCeti.hermiteFunction k x) volume :=
    fun k ↦
      (hw.continuous.mul (TauCeti.continuous_hermiteFunction k)).integrable_of_hasCompactSupport
        hw_supp.mul_right
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have hfn : (fun x : ℝ ↦ applyOp1 false w x * TauCeti.hermiteFunction n x) =
        fun x ↦ Real.sqrt (((n : ℝ) + 1) / 2) * (w x * TauCeti.hermiteFunction (n + 1) x) +
          Real.sqrt ((n : ℝ) / 2) * (w x * TauCeti.hermiteFunction (n - 1) x) :=
      _root_.funext fun x ↦ by
        simp only [applyOp1]
        have hl := TauCeti.mul_hermiteFunction n x
        linear_combination w x * hl
    rw [hfn, integral_add ((hint (n + 1)).const_mul _) ((hint (n - 1)).const_mul _),
      integral_const_mul, integral_const_mul]
  · rw [applyOp1, integral_mul_deriv_compact_eq hw hw_supp
      ((TauCeti.contDiff_hermiteFunction n).of_le le_top)]
    have hfn : (fun x : ℝ ↦ w x * deriv (TauCeti.hermiteFunction n) x) =
        fun x ↦ Real.sqrt ((n : ℝ) / 2) * (w x * TauCeti.hermiteFunction (n - 1) x) -
          Real.sqrt (((n : ℝ) + 1) / 2) * (w x * TauCeti.hermiteFunction (n + 1) x) :=
      _root_.funext fun x ↦ by
        rw [TauCeti.deriv_hermiteFunction]
        ring
    rw [hfn, integral_sub ((hint (n - 1)).const_mul _) ((hint (n + 1)).const_mul _),
      integral_const_mul, integral_const_mul]
    ring

private lemma applyOp1_hermitePartialSum_sub {w : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hw_supp : HasCompactSupport w) (b : Bool) (N : ℕ) (x : ℝ) :
    applyOp1 b (hermitePartialSum w N) x - hermitePartialSum (applyOp1 b w) N x =
      (if b then -1 else 1) * Real.sqrt ((N : ℝ) / 2) *
        ((∫ t : ℝ, w t * TauCeti.hermiteFunction (N - 1) t) * TauCeti.hermiteFunction N x) -
      Real.sqrt ((N : ℝ) / 2) *
        ((∫ t : ℝ, w t * TauCeti.hermiteFunction N t) * TauCeti.hermiteFunction (N - 1) x) := by
  let c : ℕ → ℝ := fun n ↦ ∫ t : ℝ, w t * TauCeti.hermiteFunction n t
  let e : ℕ → ℝ → ℝ := TauCeti.hermiteFunction
  have hsum_op : applyOp1 b (hermitePartialSum w N) x =
      ∑ n ∈ Finset.range N, c n * applyOp1 b (e n) x := by
    cases b with
    | false =>
      simp only [applyOp1, hermitePartialSum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by simp only [c, e]; ring
    | true =>
      have hd : ∀ n ∈ Finset.range N, DifferentiableAt ℝ (fun t ↦ c n * e n t) x :=
        fun n _ ↦ ((TauCeti.contDiff_hermiteFunction n).differentiable (by simp) x).const_mul _
      change deriv (fun t ↦ ∑ n ∈ Finset.range N, c n * e n t) x = _
      rw [deriv_fun_sum hd]
      exact Finset.sum_congr rfl fun n _ ↦ by
        rw [deriv_const_mul_field]; rfl
  rw [hsum_op, hermitePartialSum, ← Finset.sum_sub_distrib]
  cases b with
  | false =>
    let A : ℕ → ℝ := fun n ↦ Real.sqrt ((n : ℝ) / 2) * (c (n - 1) * e n x - c n * e (n - 1) x)
    have hterm : ∀ n : ℕ,
        c n * applyOp1 false (TauCeti.hermiteFunction n) x -
          (∫ t : ℝ, applyOp1 false w t * TauCeti.hermiteFunction n t) *
            TauCeti.hermiteFunction n x = A (n + 1) - A n := fun n ↦ by
      have hc := (integral_applyOp1_mul_hermiteFunction hw hw_supp false n).1 rfl
      have hl : applyOp1 false (TauCeti.hermiteFunction n) x =
          Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 1) x +
            Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) x :=
        TauCeti.mul_hermiteFunction n x
      rw [hc, hl]
      simp only [A, c, e, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring
    rw [Finset.sum_congr rfl fun n _ ↦ hterm n, Finset.sum_range_sub A N]
    simp only [A, c, e, Nat.cast_zero, zero_div, Real.sqrt_zero, zero_mul, sub_zero,
      Bool.false_eq_true, ↓reduceIte, one_mul]
    ring
  | true =>
    let B : ℕ → ℝ := fun n ↦ -Real.sqrt ((n : ℝ) / 2) * (c (n - 1) * e n x + c n * e (n - 1) x)
    have hterm : ∀ n : ℕ,
        c n * applyOp1 true (TauCeti.hermiteFunction n) x -
          (∫ t : ℝ, applyOp1 true w t * TauCeti.hermiteFunction n t) *
            TauCeti.hermiteFunction n x = B (n + 1) - B n := fun n ↦ by
      have hc := (integral_applyOp1_mul_hermiteFunction hw hw_supp true n).2 rfl
      have hl : applyOp1 true (TauCeti.hermiteFunction n) x =
          Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) x -
            Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 1) x :=
        TauCeti.deriv_hermiteFunction n x
      rw [hc, hl]
      simp only [B, c, e, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring
    rw [Finset.sum_congr rfl fun n _ ↦ hterm n, Finset.sum_range_sub B N]
    simp only [B, c, e, Nat.cast_zero, zero_div, Real.sqrt_zero, neg_zero, zero_mul, sub_zero,
      ↓reduceIte]
    ring

private lemma applyOp_hermiteFunction_memLp_and_bound :
    ∀ (ops : List Bool) (k : ℕ), ∃ c : ℕ → ℝ,
      schwartzWordOp ops (TauCeti.hermiteFunction k) =
        (fun x ↦ ∑ m ∈ Finset.range (k + ops.length + 1), c m * TauCeti.hermiteFunction m x) ∧
      ∑ m ∈ Finset.range (k + ops.length + 1), |c m| ≤
        (2 * ((k + ops.length : ℝ) + 1)) ^ ops.length
  | [], k => by
    refine ⟨fun m ↦ if m = k then 1 else 0, _root_.funext fun x ↦ ?_, ?_⟩
    · simp
    · simp [apply_ite abs]
  | b :: ops, k => by
    obtain ⟨c, hfun, hsum⟩ := applyOp_hermiteFunction_memLp_and_bound ops k
    let L := ops.length
    let M := k + L
    let B := M + 1
    let α : ℕ → ℝ := fun m ↦ if b then -Real.sqrt (((m : ℝ) + 1) / 2)
      else Real.sqrt (((m : ℝ) + 1) / 2)
    let β : ℕ → ℝ := fun m ↦ Real.sqrt ((m : ℝ) / 2)
    let c' : ℕ → ℝ := fun m ↦
      (if 0 < m ∧ m - 1 < B then α (m - 1) * c (m - 1) else 0) +
      (if m + 1 < B then β (m + 1) * c (m + 1) else 0)
    have hstep_e : ∀ m, applyOp1 b (TauCeti.hermiteFunction m) =
        fun x ↦ α m * TauCeti.hermiteFunction (m + 1) x + β m * TauCeti.hermiteFunction (m - 1) x :=
      fun m ↦ _root_.funext fun x ↦ by
        cases b with
        | false =>
          simpa only [α, β, applyOp1, Bool.false_eq_true, ↓reduceIte] using
            TauCeti.mul_hermiteFunction m x
        | true =>
          simp only [α, β, ↓reduceIte, applyOp1, TauCeti.deriv_hermiteFunction m x]
          ring
    have hfun' : schwartzWordOp (b :: ops) (TauCeti.hermiteFunction k) =
        fun x ↦ ∑ m ∈ Finset.range (B + 1), c' m * TauCeti.hermiteFunction m x := by
      ext x
      rw [schwartzWordOp, hfun]
      have hlin : applyOp1 b (fun y ↦ ∑ m ∈ Finset.range B, c m * TauCeti.hermiteFunction m y) x =
          ∑ m ∈ Finset.range B, c m * applyOp1 b (TauCeti.hermiteFunction m) x := by
        cases b with
        | false =>
          simp only [applyOp1, Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by ring
        | true =>
          change deriv (fun y ↦ ∑ m ∈ Finset.range B, c m * TauCeti.hermiteFunction m y) x = _
          rw [deriv_fun_sum fun m _ ↦
            ((TauCeti.contDiff_hermiteFunction m).differentiable (by simp) x).const_mul _]
          exact Finset.sum_congr rfl fun m _ ↦ by rw [deriv_const_mul_field]; rfl
      rw [hlin]
      simp_rw [hstep_e, mul_add, Finset.sum_add_distrib]
      have hs1 : ∑ m ∈ Finset.range B, c m * (α m * TauCeti.hermiteFunction (m + 1) x) =
          ∑ j ∈ Finset.range (B + 1),
            (if 0 < j ∧ j - 1 < B then α (j - 1) * c (j - 1) else 0) *
              TauCeti.hermiteFunction j x := by
        have hR : ∑ j ∈ Finset.range (B + 1),
              (if 0 < j ∧ j - 1 < B then α (j - 1) * c (j - 1) else 0) *
                TauCeti.hermiteFunction j x =
            ∑ m ∈ Finset.range B, α m * c m * TauCeti.hermiteFunction (m + 1) x := by
          rw [Finset.sum_range_succ']
          rw [show (if 0 < 0 ∧ 0 - 1 < B then α (0 - 1) * c (0 - 1) else 0) = 0 by simp,
            zero_mul, add_zero]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [Finset.mem_range] at hm
          simp only [Nat.succ_pos m, hm, and_self, ↓reduceIte, Nat.add_sub_cancel]
        rw [hR]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      have hs2 : ∑ m ∈ Finset.range B, c m * (β m * TauCeti.hermiteFunction (m - 1) x) =
          ∑ j ∈ Finset.range (B + 1),
            (if j + 1 < B then β (j + 1) * c (j + 1) else 0) * TauCeti.hermiteFunction j x := by
        have hL : ∑ m ∈ Finset.range (M + 1),
              c m * (β m * TauCeti.hermiteFunction (m - 1) x) =
            ∑ m ∈ Finset.range M,
              c (m + 1) * (β (m + 1) * TauCeti.hermiteFunction m x) := by
          rw [Finset.sum_range_succ']
          simp [β]
        have hR : ∑ j ∈ Finset.range (M + 1 + 1),
              (if j + 1 < M + 1 then β (j + 1) * c (j + 1) else 0) *
                TauCeti.hermiteFunction j x =
            ∑ m ∈ Finset.range M, β (m + 1) * c (m + 1) * TauCeti.hermiteFunction m x := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          simp only [Nat.add_lt_add_iff_right, Nat.lt_irrefl, ↓reduceIte, zero_mul, add_zero,
            show ¬ M + 1 < M from by omega]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [Finset.mem_range] at hm
          simp only [hm, ↓reduceIte]
        rw [show B = M + 1 from rfl, hL, hR]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hs1, hs2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [c']; ring
    have hcoeff_le : ∀ m < B, |α m| ≤ (B : ℝ) + 1 ∧ |β m| ≤ (B : ℝ) + 1 := fun m hm ↦ by
      have h1 : Real.sqrt (((m : ℝ) + 1) / 2) ≤ (B : ℝ) + 1 := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        have hm1 : (m : ℝ) + 1 ≤ (B : ℝ) := by exact_mod_cast hm
        nlinarith
      have h2 : Real.sqrt ((m : ℝ) / 2) ≤ (B : ℝ) + 1 := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        have hm1 : (m : ℝ) ≤ (B : ℝ) := by exact_mod_cast hm.le
        nlinarith
      refine ⟨?_, by rwa [abs_of_nonneg (Real.sqrt_nonneg _)]⟩
      cases b with
      | false =>
        simpa only [α, Bool.false_eq_true, ↓reduceIte, abs_of_nonneg (Real.sqrt_nonneg _)] using h1
      | true =>
        simpa only [α, ↓reduceIte, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)] using h1
    have hsum1 : ∑ j ∈ Finset.range (B + 1),
        |if 0 < j ∧ j - 1 < B then α (j - 1) * c (j - 1) else 0| ≤
        ((B : ℝ) + 1) * ∑ m ∈ Finset.range B, |c m| := by
      rw [Finset.sum_range_succ']
      rw [show (if 0 < 0 ∧ 0 - 1 < B then α (0 - 1) * c (0 - 1) else 0) = 0 by simp,
        abs_zero, add_zero]
      calc ∑ m ∈ Finset.range B, |if 0 < m + 1 ∧ m < B then α m * c m else 0|
          ≤ ∑ m ∈ Finset.range B, ((B : ℝ) + 1) * |c m| := Finset.sum_le_sum fun m hm ↦ by
            rw [Finset.mem_range] at hm
            simp only [Nat.succ_pos m, hm, and_self, ↓reduceIte, abs_mul]
            exact mul_le_mul_of_nonneg_right (hcoeff_le m hm).1 (abs_nonneg _)
        _ = ((B : ℝ) + 1) * ∑ m ∈ Finset.range B, |c m| := (Finset.mul_sum _ _ _).symm
    have hsum2 : ∑ j ∈ Finset.range (B + 1),
        |if j + 1 < B then β (j + 1) * c (j + 1) else 0| ≤
        ((B : ℝ) + 1) * ∑ m ∈ Finset.range B, |c m| := by
      have hL : ∑ j ∈ Finset.range (M + 1 + 1),
            |if j + 1 < M + 1 then β (j + 1) * c (j + 1) else 0| =
          ∑ m ∈ Finset.range M, |β (m + 1) * c (m + 1)| := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [Nat.add_lt_add_iff_right, Nat.lt_irrefl, ↓reduceIte, abs_zero, add_zero,
          show ¬ M + 1 < M from by omega]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.mem_range] at hm
        simp only [hm, ↓reduceIte]
      rw [show B = M + 1 from rfl, hL]
      calc ∑ m ∈ Finset.range M, |β (m + 1) * c (m + 1)|
          ≤ ∑ m ∈ Finset.range M, ((M + 1 : ℝ) + 1) * |c (m + 1)| :=
            Finset.sum_le_sum fun m hm ↦ by
              rw [Finset.mem_range] at hm
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right
                (by simpa [B] using (hcoeff_le (m + 1) (by omega)).2) (abs_nonneg _)
        _ ≤ ((M + 1 : ℝ) + 1) * ∑ m ∈ Finset.range (M + 1), |c m| := by
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [Finset.sum_range_succ']
            exact le_add_of_nonneg_right (abs_nonneg _)
        _ = ((↑(M + 1) : ℝ) + 1) * ∑ m ∈ Finset.range (M + 1), |c m| := by push_cast; rfl
    have hsum' : ∑ m ∈ Finset.range (k + (b :: ops).length + 1), |c' m| ≤
        (2 * ((k + (b :: ops).length : ℝ) + 1)) ^ (b :: ops).length := by
      have hlen : k + (b :: ops).length + 1 = B + 1 := by simp [B, M, L]; omega
      rw [hlen]
      have htri : ∑ m ∈ Finset.range (B + 1), |c' m| ≤
          ∑ m ∈ Finset.range (B + 1),
            |if 0 < m ∧ m - 1 < B then α (m - 1) * c (m - 1) else 0| +
          ∑ m ∈ Finset.range (B + 1),
            |if m + 1 < B then β (m + 1) * c (m + 1) else 0| := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun m _ ↦ abs_add_le _ _
      have hBcast : (2 * ((B : ℝ) + 1)) * (2 * ((k + L : ℝ) + 1)) ^ L ≤
          (2 * ((k + ((b :: ops).length : ℝ)) + 1)) ^ (b :: ops).length := by
        have hBeq : ((B : ℝ) + 1) = (k + ((b :: ops).length : ℝ)) + 1 := by
          simp [B, M, L]; ring
        rw [hBeq, List.length_cons, pow_succ']
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
        simp only [L]
        push_cast
        linarith
      calc ∑ m ∈ Finset.range (B + 1), |c' m|
          ≤ 2 * ((B : ℝ) + 1) * ∑ m ∈ Finset.range B, |c m| := by linarith
        _ ≤ 2 * ((B : ℝ) + 1) * (2 * ((k + L : ℝ) + 1)) ^ L :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ ≤ (2 * ((k + ((b :: ops).length : ℝ)) + 1)) ^ (b :: ops).length := hBcast
    refine ⟨c', ?_, hsum'⟩
    simpa only [show k + (b :: ops).length + 1 = B + 1 by simp [B, M, L]; omega] using hfun'

private lemma memLp_two_applyOp_hermiteFunction (ops : List Bool) (k : ℕ) :
    MemLp (schwartzWordOp ops (TauCeti.hermiteFunction k)) 2 volume := by
  obtain ⟨c, hfun, -⟩ := applyOp_hermiteFunction_memLp_and_bound ops k
  rw [hfun]
  exact memLp_finset_sum _ fun m _ ↦ (TauCeti.memLp_two_hermiteFunction m).const_mul (c m)

private lemma norm_toLp_applyOp_hermiteFunction_le (ops : List Bool) (k : ℕ) :
    ‖(memLp_two_applyOp_hermiteFunction ops k).toLp
        (schwartzWordOp ops (TauCeti.hermiteFunction k))‖ ≤
      (2 * ((k + ops.length : ℝ) + 1)) ^ ops.length := by
  obtain ⟨c, hfun, hsum⟩ := applyOp_hermiteFunction_memLp_and_bound ops k
  have hcoe : ∀ᵐ x ∂volume, ∀ m ∈ Finset.range (k + ops.length + 1),
      ((c m • TauCeti.hermiteFunctionLp ℝ m : Lp ℝ 2 volume) : ℝ → ℝ) x =
        c m * TauCeti.hermiteFunction m x := by
    rw [ae_iff]
    have hfin : ∀ m ∈ Finset.range (k + ops.length + 1),
        ∀ᵐ x ∂volume, ((c m • TauCeti.hermiteFunctionLp ℝ m : Lp ℝ 2 volume) : ℝ → ℝ) x =
          c m * TauCeti.hermiteFunction m x := fun m _ ↦ by
      filter_upwards [Lp.coeFn_smul (c m) (TauCeti.hermiteFunctionLp ℝ m),
        TauCeti.coeFn_hermiteFunctionLp_real m] with x h1 h2
      simp only [h1, Pi.smul_apply, smul_eq_mul, h2]
    have hall := (Filter.eventually_all_finset (Finset.range (k + ops.length + 1))).mpr hfin
    simpa [ae_iff] using hall
  have heq : (memLp_two_applyOp_hermiteFunction ops k).toLp
      (schwartzWordOp ops (TauCeti.hermiteFunction k)) =
      ∑ m ∈ Finset.range (k + ops.length + 1), c m • TauCeti.hermiteFunctionLp ℝ m := by
    refine Lp.ext ?_
    filter_upwards [(memLp_two_applyOp_hermiteFunction ops k).coeFn_toLp,
      lp_coeFn_finset_sum (Finset.range (k + ops.length + 1))
        (fun m ↦ c m • TauCeti.hermiteFunctionLp ℝ m), hcoe] with x h1 h2 h3
    rw [h1, h2, hfun]
    exact Finset.sum_congr rfl fun m hm ↦ (h3 m hm).symm
  rw [heq]
  calc ‖∑ m ∈ Finset.range (k + ops.length + 1), c m • TauCeti.hermiteFunctionLp ℝ m‖
      ≤ ∑ m ∈ Finset.range (k + ops.length + 1), ‖c m • TauCeti.hermiteFunctionLp ℝ m‖ :=
        norm_sum_le _ _
    _ = ∑ m ∈ Finset.range (k + ops.length + 1), |c m| := Finset.sum_congr rfl fun m _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, TauCeti.norm_hermiteFunctionLp, mul_one]
    _ ≤ (2 * ((k + ops.length : ℝ) + 1)) ^ ops.length := hsum

private lemma applyOp_hermitePartialSum (ops : List Bool) (w : ℝ → ℝ) (N : ℕ) :
    schwartzWordOp ops (hermitePartialSum w N) =
      fun x ↦ ∑ n ∈ Finset.range N,
        (∫ t : ℝ, w t * TauCeti.hermiteFunction n t) *
          schwartzWordOp ops (TauCeti.hermiteFunction n) x := by
  induction N with
  | zero =>
    have h0 : hermitePartialSum w 0 = fun _ ↦ 0 := _root_.funext fun x ↦ by simp [hermitePartialSum]
    rw [h0]
    simp only [Finset.range_zero, Finset.sum_empty]
    have hz : schwartzWordOp ops (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
      simpa using schwartzWordOp_const_mul ops 0 (fun _ ↦ (0 : ℝ))
    exact hz
  | succ N ih =>
    have hsplit : hermitePartialSum w (N + 1) =
        fun x ↦ hermitePartialSum w N x +
          (∫ t : ℝ, w t * TauCeti.hermiteFunction N t) * TauCeti.hermiteFunction N x := by
      ext x; simp [hermitePartialSum, Finset.sum_range_succ]
    rw [hsplit, schwartzWordOp_add ops (contDiff_hermitePartialSum w N)
      (contDiff_const.mul ((TauCeti.contDiff_hermiteFunction N).of_le le_top)),
      ih, schwartzWordOp_const_mul]
    ext x
    rw [Finset.sum_range_succ]

private lemma memLp_two_applyOp_hermitePartialSum (ops : List Bool) (w : ℝ → ℝ) (N : ℕ) :
    MemLp (schwartzWordOp ops (hermitePartialSum w N)) 2 volume := by
  rw [applyOp_hermitePartialSum]
  exact memLp_finset_sum _ fun n _ ↦ (memLp_two_applyOp_hermiteFunction ops n).const_mul _

private lemma memLp_two_applyOp_hermitePartialSum_sub (ops : List Bool) {w : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hw_supp : HasCompactSupport w) (N : ℕ) :
    MemLp (schwartzWordOp ops (fun t ↦ w t - hermitePartialSum w N t)) 2 volume := by
  rw [schwartzWordOp_sub ops hw (contDiff_hermitePartialSum w N)]
  exact (memLp_two_of_contDiff_hasCompactSupport (schwartzWordOp_contDiff ops hw)
    (schwartzWordOp_hasCompactSupport ops hw_supp)).sub
      (memLp_two_applyOp_hermitePartialSum ops w N)

private lemma toLp_hermitePartialSum_eq {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hw_supp : HasCompactSupport w) (N : ℕ) :
    (memLp_two_applyOp_hermitePartialSum [] w N).toLp
        (schwartzWordOp [] (hermitePartialSum w N)) =
      ∑ n ∈ Finset.range N,
        inner ℝ (TauCeti.hermiteFunctionLp ℝ n)
          ((memLp_two_of_contDiff_hasCompactSupport hw hw_supp).toLp w) •
            TauCeti.hermiteFunctionLp ℝ n := by
  have hcoe : ∀ᵐ x ∂volume, ∀ n ∈ Finset.range N,
      ((inner ℝ (TauCeti.hermiteFunctionLp ℝ n)
        ((memLp_two_of_contDiff_hasCompactSupport hw hw_supp).toLp w) •
          TauCeti.hermiteFunctionLp ℝ n : Lp ℝ 2 volume) : ℝ → ℝ) x =
        (∫ t : ℝ, w t * TauCeti.hermiteFunction n t) * TauCeti.hermiteFunction n x := by
    rw [ae_iff]
    have hfin : ∀ n ∈ Finset.range N, ∀ᵐ x ∂volume,
        ((inner ℝ (TauCeti.hermiteFunctionLp ℝ n)
          ((memLp_two_of_contDiff_hasCompactSupport hw hw_supp).toLp w) •
            TauCeti.hermiteFunctionLp ℝ n : Lp ℝ 2 volume) : ℝ → ℝ) x =
          (∫ t : ℝ, w t * TauCeti.hermiteFunction n t) * TauCeti.hermiteFunction n x := by
      intro n _
      filter_upwards [Lp.coeFn_smul
        (inner ℝ (TauCeti.hermiteFunctionLp ℝ n)
          ((memLp_two_of_contDiff_hasCompactSupport hw hw_supp).toLp w))
        (TauCeti.hermiteFunctionLp ℝ n), TauCeti.coeFn_hermiteFunctionLp_real n] with x h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, real_inner_comm, inner_toLp_hermiteFunctionLp]
    simpa [ae_iff] using ((Filter.eventually_all_finset (Finset.range N)).mpr hfin)
  refine Lp.ext ?_
  filter_upwards [(memLp_two_applyOp_hermitePartialSum [] w N).coeFn_toLp,
    lp_coeFn_finset_sum (Finset.range N) (fun n ↦ inner ℝ (TauCeti.hermiteFunctionLp ℝ n)
      ((memLp_two_of_contDiff_hasCompactSupport hw hw_supp).toLp w) •
        TauCeti.hermiteFunctionLp ℝ n), hcoe] with x h1 h2 h3
  rw [h1, h2, schwartzWordOp_nil, hermitePartialSum_def]
  exact Finset.sum_congr rfl fun n hn ↦ (h3 n hn).symm

private lemma tendsto_toLp_applyOp_hermitePartialSum_sub :
    ∀ (ops : List Bool) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hw_supp : HasCompactSupport w),
      Tendsto (fun N : ℕ ↦
        ‖(memLp_two_applyOp_hermitePartialSum_sub ops hw hw_supp N).toLp
          (schwartzWordOp ops (fun t ↦ w t - hermitePartialSum w N t))‖) atTop (𝓝 0) := by
  intro ops
  induction ops using List.reverseRecOn with
  | nil =>
    intro w hw hw_supp
    let hwLp := memLp_two_of_contDiff_hasCompactSupport hw hw_supp
    have hhasSum :=
      (TauCeti.hasSum_hermiteFunctionLp_expansion (𝕜 := ℝ) (hwLp.toLp w)).tendsto_sum_nat
    have hnorm0 : Tendsto (fun N : ℕ ↦ ‖hwLp.toLp w -
        ∑ n ∈ Finset.range N, inner ℝ (TauCeti.hermiteFunctionLp ℝ n) (hwLp.toLp w) •
          TauCeti.hermiteFunctionLp ℝ n‖) atTop (𝓝 0) := by
      simpa [norm_sub_rev] using (tendsto_iff_norm_sub_tendsto_zero.mp hhasSum)
    refine hnorm0.congr fun N ↦ ?_
    congr 1
    refine Lp.ext ?_
    have hsub := MemLp.coeFn_toLp (memLp_two_applyOp_hermitePartialSum_sub [] hw hw_supp N)
    have hsub' := Lp.coeFn_sub (hwLp.toLp w)
      ((memLp_two_applyOp_hermitePartialSum [] w N).toLp
        (schwartzWordOp [] (hermitePartialSum w N)))
    filter_upwards [hsub, hsub', hwLp.coeFn_toLp,
      (memLp_two_applyOp_hermitePartialSum [] w N).coeFn_toLp] with x h1 h2 h3 h4
    rw [toLp_hermitePartialSum_eq hw hw_supp N] at h2
    rw [h2, Pi.sub_apply, h3, ← toLp_hermitePartialSum_eq hw hw_supp N, h4,
      schwartzWordOp_nil, h1, schwartzWordOp_nil]
  | append_singleton ops b ih =>
    intro w hw hw_supp
    let b_w := applyOp1 b w
    have hbw : ContDiff ℝ ∞ b_w := applyOp1_contDiff_infty hw
    have hbw_supp : HasCompactSupport b_w := applyOp1_hasCompactSupport hw_supp
    have ih' := ih hbw hbw_supp
    let c : ℕ → ℝ := fun n ↦ ∫ t : ℝ, w t * TauCeti.hermiteFunction n t
    let M := ops.length + 2
    let C₀ := ‖(memLp_two_of_contDiff_hasCompactSupport (oscOp_iter_contDiff_infty M hw)
      (oscOp_iter_hasCompactSupport M hw_supp)).toLp (oscOp^[M] w)‖
    let K : ℝ := (2 * C₀) * (2 * ((ops.length : ℝ) + 2)) ^ ops.length
    have hK_nonneg : 0 ≤ K := by positivity
    have hrem_bound : ∀ N ≥ 1,
        ‖(memLp_two_applyOp_hermitePartialSum_sub (ops ++ [b]) hw hw_supp N).toLp
            (schwartzWordOp (ops ++ [b]) (fun t ↦ w t - hermitePartialSum w N t))‖ ≤
          ‖(memLp_two_applyOp_hermitePartialSum_sub ops hbw hbw_supp N).toLp
            (schwartzWordOp ops (fun t ↦ b_w t - hermitePartialSum b_w N t))‖ + K / (N : ℝ) := by
      intro N hN
      let aN : ℝ := (if b then -1 else 1) * Real.sqrt ((N : ℝ) / 2) * c (N - 1)
      let bN : ℝ := Real.sqrt ((N : ℝ) / 2) * c N
      have hdiff : (memLp_two_applyOp_hermitePartialSum_sub (ops ++ [b]) hw hw_supp N).toLp
            (schwartzWordOp (ops ++ [b]) (fun t ↦ w t - hermitePartialSum w N t)) =
          (memLp_two_applyOp_hermitePartialSum_sub ops hbw hbw_supp N).toLp
            (schwartzWordOp ops (fun t ↦ b_w t - hermitePartialSum b_w N t)) -
          (aN • (memLp_two_applyOp_hermiteFunction ops N).toLp
              (schwartzWordOp ops (TauCeti.hermiteFunction N)) -
            bN • (memLp_two_applyOp_hermiteFunction ops (N - 1)).toLp
              (schwartzWordOp ops (TauCeti.hermiteFunction (N - 1)))) := by
        refine Lp.ext ?_
        have h1 := (memLp_two_applyOp_hermitePartialSum_sub (ops ++ [b]) hw hw_supp N).coeFn_toLp
        have h2 := (memLp_two_applyOp_hermitePartialSum_sub ops hbw hbw_supp N).coeFn_toLp
        have h3 := (memLp_two_applyOp_hermiteFunction ops N).coeFn_toLp
        have h4 := (memLp_two_applyOp_hermiteFunction ops (N - 1)).coeFn_toLp
        have hsub1 := Lp.coeFn_sub
          ((memLp_two_applyOp_hermitePartialSum_sub ops hbw hbw_supp N).toLp
            (schwartzWordOp ops (fun t ↦ b_w t - hermitePartialSum b_w N t)))
          (aN • (memLp_two_applyOp_hermiteFunction ops N).toLp
              (schwartzWordOp ops (TauCeti.hermiteFunction N)) -
            bN • (memLp_two_applyOp_hermiteFunction ops (N - 1)).toLp
              (schwartzWordOp ops (TauCeti.hermiteFunction (N - 1))))
        have hsub2 := Lp.coeFn_sub
          (aN • (memLp_two_applyOp_hermiteFunction ops N).toLp
              (schwartzWordOp ops (TauCeti.hermiteFunction N)))
          (bN • (memLp_two_applyOp_hermiteFunction ops (N - 1)).toLp
              (schwartzWordOp ops (TauCeti.hermiteFunction (N - 1))))
        have hsm1 := Lp.coeFn_smul aN ((memLp_two_applyOp_hermiteFunction ops N).toLp
          (schwartzWordOp ops (TauCeti.hermiteFunction N)))
        have hsm2 := Lp.coeFn_smul bN ((memLp_two_applyOp_hermiteFunction ops (N - 1)).toLp
          (schwartzWordOp ops (TauCeti.hermiteFunction (N - 1))))
        filter_upwards [h1, h2, h3, h4, hsub1, hsub2, hsm1, hsm2]
          with x hx1 hx2 hx3 hx4 hxs1 hxs2 hxm1 hxm2
        rw [hx1, hxs1]
        simp only [Pi.sub_apply, hxs2, hxm1, hxm2, Pi.smul_apply, smul_eq_mul, hx2, hx3, hx4]
        have hrem_fn : (if b then deriv (fun t ↦ w t - hermitePartialSum w N t)
            else fun x ↦ x * (w x - hermitePartialSum w N x)) =
              fun t ↦ (b_w t - hermitePartialSum b_w N t) -
                (aN * TauCeti.hermiteFunction N t - bN * TauCeti.hermiteFunction (N - 1) t) := by
          have hsub_app : (if b then deriv (fun t ↦ w t - hermitePartialSum w N t)
              else fun x ↦ x * (w x - hermitePartialSum w N x)) =
              fun t ↦ applyOp1 b w t - applyOp1 b (hermitePartialSum w N) t := by
            have h := applyOp1_sub (b := b) (hw.differentiable (by simp))
              ((contDiff_hermitePartialSum w N).differentiable (by simp))
            cases b <;> simpa [applyOp1] using h
          rw [hsub_app]
          exact _root_.funext fun t ↦ by
            have hs := applyOp1_hermitePartialSum_sub hw hw_supp b N t
            dsimp only [b_w, aN, bN, c]
            linarith
        have hc1 : ContDiff ℝ ∞ (fun t ↦ b_w t - hermitePartialSum b_w N t) :=
          hbw.sub (contDiff_hermitePartialSum b_w N)
        have hc2 : ContDiff ℝ ∞ (fun t ↦ aN * TauCeti.hermiteFunction N t -
            bN * TauCeti.hermiteFunction (N - 1) t) :=
          (contDiff_const.mul ((TauCeti.contDiff_hermiteFunction N).of_le le_top)).sub
            (contDiff_const.mul ((TauCeti.contDiff_hermiteFunction (N - 1)).of_le le_top))
        rw [schwartzWordOp_append_singleton, hrem_fn, schwartzWordOp_sub ops hc1 hc2,
          schwartzWordOp_sub ops
            (contDiff_const.mul ((TauCeti.contDiff_hermiteFunction N).of_le le_top))
            (contDiff_const.mul ((TauCeti.contDiff_hermiteFunction (N - 1)).of_le le_top)),
          schwartzWordOp_const_mul, schwartzWordOp_const_mul]
      have hterm_bound : ∀ k₁ ∈ ({N, N - 1} : Finset ℕ), ∀ k₂ ∈ ({N, N - 1} : Finset ℕ),
          Real.sqrt ((N : ℝ) / 2) * |c k₁| *
            (2 * ((k₂ + ops.length : ℝ) + 1)) ^ ops.length ≤
            (C₀ * (2 * ((ops.length : ℝ) + 2)) ^ ops.length) / (N : ℝ) := by
        intro k₁ hk₁ k₂ hk₂
        have hk₁_ge : N - 1 ≤ k₁ := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk₁
          rcases hk₁ with rfl | rfl <;> omega
        have hk₂_le : k₂ ≤ N := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk₂
          rcases hk₂ with rfl | rfl <;> omega
        have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
        have hN_le_2k : (N : ℝ) ≤ 2 * (k₁ : ℝ) + 1 := by
          have : N ≤ 2 * k₁ + 1 := by omega
          exact_mod_cast this
        have hsqrt_le : Real.sqrt ((N : ℝ) / 2) ≤ (N : ℝ) := by
          refine Real.sqrt_le_iff.mpr ⟨hN_pos.le, ?_⟩
          have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
          nlinarith
        have hc_bnd := hermiteCoeff_bound_of_contDiff_hasCompactSupport hw hw_supp M k₁
        have hNM : (N : ℝ) ^ M * |c k₁| ≤ C₀ := by
          calc (N : ℝ) ^ M * |c k₁|
              ≤ (2 * (k₁ : ℝ) + 1) ^ M * |c k₁| :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hN_pos.le hN_le_2k M) (abs_nonneg _)
            _ ≤ C₀ := hc_bnd
        have hck_div : |c k₁| ≤ C₀ / (N : ℝ) ^ M :=
          (le_div_iff₀ (pow_pos hN_pos M)).mpr (by simpa only [mul_comm] using hNM)
        have hk_base : 2 * ((k₂ + ops.length : ℝ) + 1) ≤ 2 * ((ops.length : ℝ) + 2) * (N : ℝ) := by
          have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
          have hkR : (k₂ : ℝ) ≤ N := by exact_mod_cast hk₂_le
          nlinarith
        have hpow_le : (2 * ((k₂ + ops.length : ℝ) + 1)) ^ ops.length ≤
            (2 * ((ops.length : ℝ) + 2)) ^ ops.length * (N : ℝ) ^ ops.length := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) hk_base ops.length
        calc Real.sqrt ((N : ℝ) / 2) * |c k₁| * (2 * ((k₂ + ops.length : ℝ) + 1)) ^ ops.length
            ≤ (N : ℝ) * (C₀ / (N : ℝ) ^ M) *
                ((2 * ((ops.length : ℝ) + 2)) ^ ops.length * (N : ℝ) ^ ops.length) := by
              refine mul_le_mul (mul_le_mul hsqrt_le hck_div (abs_nonneg _) hN_pos.le) hpow_le
                (by positivity) (by positivity)
          _ = (C₀ * (2 * ((ops.length : ℝ) + 2)) ^ ops.length) / (N : ℝ) := by
              simp only [M, pow_succ]
              field_simp [hN_pos.ne']
      have haN : ‖aN • (memLp_two_applyOp_hermiteFunction ops N).toLp
          (schwartzWordOp ops (TauCeti.hermiteFunction N))‖ ≤
          (C₀ * (2 * ((ops.length : ℝ) + 2)) ^ ops.length) / (N : ℝ) := by
        rw [norm_smul, Real.norm_eq_abs]
        have haN_abs : |aN| = Real.sqrt ((N : ℝ) / 2) * |c (N - 1)| := by
          simp only [aN, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          cases b <;> simp
        rw [haN_abs]
        calc Real.sqrt ((N : ℝ) / 2) * |c (N - 1)| *
              ‖(memLp_two_applyOp_hermiteFunction ops N).toLp
                (schwartzWordOp ops (TauCeti.hermiteFunction N))‖
            ≤ Real.sqrt ((N : ℝ) / 2) * |c (N - 1)| *
                (2 * ((N + ops.length : ℝ) + 1)) ^ ops.length :=
              mul_le_mul_of_nonneg_left (norm_toLp_applyOp_hermiteFunction_le ops N) (by positivity)
          _ ≤ (C₀ * (2 * ((ops.length : ℝ) + 2)) ^ ops.length) / (N : ℝ) :=
              hterm_bound (N - 1) (by simp) N (by simp)
      have hbN : ‖bN • (memLp_two_applyOp_hermiteFunction ops (N - 1)).toLp
          (schwartzWordOp ops (TauCeti.hermiteFunction (N - 1)))‖ ≤
          (C₀ * (2 * ((ops.length : ℝ) + 2)) ^ ops.length) / (N : ℝ) := by
        rw [norm_smul, Real.norm_eq_abs]
        have hbN_abs : |bN| = Real.sqrt ((N : ℝ) / 2) * |c N| := by
          simp only [bN, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        calc |bN| * ‖(memLp_two_applyOp_hermiteFunction ops (N - 1)).toLp
                (schwartzWordOp ops (TauCeti.hermiteFunction (N - 1)))‖
            = Real.sqrt ((N : ℝ) / 2) * |c N| *
                ‖(memLp_two_applyOp_hermiteFunction ops (N - 1)).toLp
                  (schwartzWordOp ops (TauCeti.hermiteFunction (N - 1)))‖ := by rw [hbN_abs]
          _ ≤ Real.sqrt ((N : ℝ) / 2) * |c N| *
                (2 * (((N - 1 : ℕ) + ops.length : ℝ) + 1)) ^ ops.length := by
              refine mul_le_mul_of_nonneg_left (norm_toLp_applyOp_hermiteFunction_le ops (N - 1))
                (by positivity)
          _ ≤ (C₀ * (2 * ((ops.length : ℝ) + 2)) ^ ops.length) / (N : ℝ) :=
              hterm_bound N (by simp) (N - 1) (by simp)
      rw [hdiff]
      have htri := norm_sub_le
        ((memLp_two_applyOp_hermitePartialSum_sub ops hbw hbw_supp N).toLp
          (schwartzWordOp ops (fun t ↦ b_w t - hermitePartialSum b_w N t)))
        (aN • (memLp_two_applyOp_hermiteFunction ops N).toLp
            (schwartzWordOp ops (TauCeti.hermiteFunction N)) -
          bN • (memLp_two_applyOp_hermiteFunction ops (N - 1)).toLp
            (schwartzWordOp ops (TauCeti.hermiteFunction (N - 1))))
      have htri2 := norm_sub_le
        (aN • (memLp_two_applyOp_hermiteFunction ops N).toLp
          (schwartzWordOp ops (TauCeti.hermiteFunction N)))
        (bN • (memLp_two_applyOp_hermiteFunction ops (N - 1)).toLp
          (schwartzWordOp ops (TauCeti.hermiteFunction (N - 1))))
      have hK_eq : (C₀ * (2 * ((ops.length : ℝ) + 2)) ^ ops.length) / (N : ℝ) +
          (C₀ * (2 * ((ops.length : ℝ) + 2)) ^ ops.length) / (N : ℝ) = K / (N : ℝ) := by
        simp only [K]; ring
      linarith
    have hlim : Tendsto (fun N : ℕ ↦
        ‖(memLp_two_applyOp_hermitePartialSum_sub ops hbw hbw_supp N).toLp
          (schwartzWordOp ops (fun t ↦ b_w t - hermitePartialSum b_w N t))‖ + K / (N : ℝ))
        atTop (𝓝 (0 + 0)) :=
      ih'.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [zero_add] at hlim
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop 1).mono fun N hN ↦ hrem_bound N hN) hlim

/-- For any `f ∈ L²(ℝ)`, smooth compactly supported `w ∈ C_c^∞(ℝ)`, and word `ops : List Bool`,
the pairing `∫ x, f x * schwartzWordOp ops (hermitePartialSum w N) x` converges to
`∫ x, f x * schwartzWordOp ops w x` as `N → ∞`. -/
theorem tendsto_integral_mul_schwartzWordOp_hermitePartialSum {f w : ℝ → ℝ}
    (hf : MemLp f 2 volume) (hw : ContDiff ℝ ∞ w) (hw_supp : HasCompactSupport w)
    (ops : List Bool) :
    Tendsto (fun N : ℕ ↦ ∫ x : ℝ, f x * schwartzWordOp ops (hermitePartialSum w N) x)
      atTop (𝓝 (∫ x : ℝ, f x * schwartzWordOp ops w x)) := by
  have hint_diff : ∀ N : ℕ,
      |(∫ x : ℝ, f x * schwartzWordOp ops w x) -
          (∫ x : ℝ, f x * schwartzWordOp ops (hermitePartialSum w N) x)| ≤
        ‖hf.toLp f‖ * ‖(memLp_two_applyOp_hermitePartialSum_sub ops hw hw_supp N).toLp
          (schwartzWordOp ops (fun t ↦ w t - hermitePartialSum w N t))‖ := by
    intro N
    have hmem_w := memLp_two_of_contDiff_hasCompactSupport (schwartzWordOp_contDiff ops hw)
      (schwartzWordOp_hasCompactSupport ops hw_supp)
    have hmem_s := memLp_two_applyOp_hermitePartialSum ops w N
    have h1 := hf.integrable_mul hmem_w
    have h2 := hf.integrable_mul hmem_s
    have hsub_int : (∫ x : ℝ, f x * schwartzWordOp ops w x) -
        (∫ x : ℝ, f x * schwartzWordOp ops (hermitePartialSum w N) x) =
        ∫ x : ℝ, (f x * schwartzWordOp ops w x -
          f x * schwartzWordOp ops (hermitePartialSum w N) x) :=
      (integral_sub h1 h2).symm
    have hsub_eq : ∫ x : ℝ, (f x * schwartzWordOp ops w x -
          f x * schwartzWordOp ops (hermitePartialSum w N) x) =
        inner ℝ (hf.toLp f) ((memLp_two_applyOp_hermitePartialSum_sub ops hw hw_supp N).toLp
          (schwartzWordOp ops (fun t ↦ w t - hermitePartialSum w N t))) := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp,
        (memLp_two_applyOp_hermitePartialSum_sub ops hw hw_supp N).coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2, schwartzWordOp_sub ops hw (contDiff_hermitePartialSum w N)]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    rw [hsub_int, hsub_eq, ← Real.norm_eq_abs]
    exact abs_real_inner_le_norm _ _
  let L : ℝ := ∫ x : ℝ, f x * schwartzWordOp ops w x
  have hzero : Tendsto (fun N : ℕ ↦ ‖hf.toLp f‖ *
      ‖(memLp_two_applyOp_hermitePartialSum_sub ops hw hw_supp N).toLp
        (schwartzWordOp ops (fun t ↦ w t - hermitePartialSum w N t))‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_toLp_applyOp_hermitePartialSum_sub ops hw hw_supp).const_mul ‖hf.toLp f‖
  have hsub0 : Tendsto (fun N : ℕ ↦
      L - ∫ x : ℝ, f x * schwartzWordOp ops (hermitePartialSum w N) x) atTop (𝓝 0) :=
    squeeze_zero_norm hint_diff hzero
  have hlim : Tendsto (fun N : ℕ ↦
      L - (L - ∫ x : ℝ, f x * schwartzWordOp ops (hermitePartialSum w N) x)) atTop (𝓝 (L - 0)) :=
    tendsto_const_nhds.sub hsub0
  simpa only [sub_sub_cancel, sub_zero] using hlim

end Polynomial

end
