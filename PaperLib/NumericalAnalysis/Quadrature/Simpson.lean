module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam

/-!
# Simpson Quadrature, Peano Derivative Kernel, and Classical Error Bounds

Reusable Layer 3 numerical integration infrastructure for Simpson's rule on $[a, b]$: core
definitions (`simpsonAvg`, `simpsonError`, `simpsonDerivKernel`) and algebraic APIs; degree-$3$
exactness and exact quartic error $(b - a)^4 / 120$; first-order Peano kernel identities under
closed/open-interval `HasDerivAt`, directed-step $a + h$, and `AbsolutelyContinuousOnInterval`;
the classical fourth-derivative Lagrange remainder and sharp $1/2880$ bound; and closed-form
$L^1$, linear-weighted $L^1$, and $L^p$ ($p > -1$) kernel moments.

## Main declarations

- Core & exactness: `simpsonAvg`, `simpsonError`, `simpsonDerivKernel`, `simpsonError_cubic_poly`,
  `mul_simpsonAvg_cubic_poly`, `simpsonError_pow_four`, `mul_simpsonAvg_sub_integral_pow_four`.
- Peano identities: `simpsonError_eq_integral_simpsonDerivKernel_of_hasDerivAt`,
  `simpsonError_eq_split_integral_of_hasDerivAt`,
  `simpsonError_eq_integral_simpsonDerivKernel_of_hasDerivAt_Ioo`,
  `simpsonError_eq_split_integral_of_hasDerivAt_Ioo`,
  `simpsonError_add_eq_integral_simpsonDerivKernel_of_hasDerivAt`,
  `simpsonError_add_eq_integral_simpsonDerivKernel_of_hasDerivAt_Ioo`,
  `simpsonError_eq_integral_simpsonDerivKernel_of_ac`, `simpsonError_eq_split_integral_of_ac`,
  `simpsonError_add_eq_integral_simpsonDerivKernel_of_ac`.
- Fourth-derivative bound: `exists_simpsonError_eq_iteratedDeriv_four`,
  `abs_simpsonError_le_of_iteratedDeriv_four`,
  `abs_mul_simpsonAvg_sub_integral_le_of_iteratedDeriv_four`,
  `abs_simpsonError_le_sSup_iteratedDeriv_four`, `abs_simpsonError_pow_four_eq_bound`.
- Kernel moments: `integral_abs_simpsonDerivKernel`, `integral_abs_sub_one_sixth_zero_half`,
  `integral_abs_sub_five_sixths_half_one`, `integral_mul_abs_sub_one_sixth_zero_half`,
  `integral_one_sub_mul_abs_sub_one_sixth_zero_half`, `integral_mul_abs_sub_five_sixths_half_one`,
  `integral_one_sub_mul_abs_sub_five_sixths_half_one`, `integral_rpow_abs_sub_one_sixth_zero_half`,
  `integral_rpow_abs_sub_five_sixths_half_one`, `integral_rpow_abs_simpsonDerivKernel`.
-/

@[expose] public section
noncomputable section
namespace Quadrature
open MeasureTheory Set

/-! ### Core Definitions and Algebraic API -/

/-- The Simpson quadrature average $\frac{1}{6}(f(a) + 4 f((a + b)/2) + f(b))$. -/
def simpsonAvg (f : ℝ → ℝ) (a b : ℝ) : ℝ := (1 / 6 : ℝ) * (f a + 4 * f ((a + b) / 2) + f b)

/-- The normalized Simpson error $\mathrm{simpsonAvg}(f, a, b) - (b - a)^{-1} \int_a^b f(x)\,dx$. -/
def simpsonError (f : ℝ → ℝ) (a b : ℝ) : ℝ := simpsonAvg f a b - (b - a)⁻¹ * ∫ x in a..b, f x

/-- First-order Simpson Peano kernel: $t - 1/6$ ($t < 1/2$), $t - 5/6$ ($t \ge 1/2$). -/
def simpsonDerivKernel (t : ℝ) : ℝ := if t < (1 / 2 : ℝ) then t - 1 / 6 else t - 5 / 6

/-- Definitional equation for `simpsonAvg`. -/
theorem simpsonAvg_def (f : ℝ → ℝ) (a b : ℝ) :
    simpsonAvg f a b = (1 / 6 : ℝ) * (f a + 4 * f ((a + b) / 2) + f b) := rfl

/-- Definitional equation for `simpsonError`. -/
theorem simpsonError_def (f : ℝ → ℝ) (a b : ℝ) :
    simpsonError f a b = simpsonAvg f a b - (b - a)⁻¹ * ∫ x in a..b, f x := rfl

/-- Definitional equation for `simpsonDerivKernel`. -/
theorem simpsonDerivKernel_def (t : ℝ) :
    simpsonDerivKernel t = if t < (1 / 2 : ℝ) then t - 1 / 6 else t - 5 / 6 := rfl

/-- Left branch of `simpsonDerivKernel` for $t < 1/2$. -/
theorem simpsonDerivKernel_of_lt {t : ℝ} (ht : t < 1 / 2) :
    simpsonDerivKernel t = t - 1 / 6 := ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Right branch of `simpsonDerivKernel` for $1/2 \le t$. -/
theorem simpsonDerivKernel_of_ge {t : ℝ} (ht : 1 / 2 ≤ t) :
    simpsonDerivKernel t = t - 5 / 6 := ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)

/-- The absolute value of `simpsonDerivKernel` is symmetric about $t = 1/2$. -/
theorem abs_simpsonDerivKernel_one_sub (t : ℝ) :
    |simpsonDerivKernel (1 - t)| = |simpsonDerivKernel t| := by
  rcases lt_trichotomy t (1 / 2 : ℝ) with ht | rfl | ht
  · rw [simpsonDerivKernel_of_lt ht, simpsonDerivKernel_of_ge (by linarith),
      show 1 - t - 5 / 6 = -(t - 1 / 6) by ring, abs_neg]
  · rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  · rw [simpsonDerivKernel_of_ge ht.le, simpsonDerivKernel_of_lt (by linarith),
      show 1 - t - 1 / 6 = -(t - 5 / 6) by ring, abs_neg]

/-- The Simpson quadrature average is symmetric in its endpoints. -/
theorem simpsonAvg_comm (f : ℝ → ℝ) (a b : ℝ) : simpsonAvg f b a = simpsonAvg f a b := by
  rw [simpsonAvg_def, simpsonAvg_def, add_comm b a]; ring

@[simp] theorem simpsonAvg_self (f : ℝ → ℝ) (a : ℝ) : simpsonAvg f a a = f a := by
  rw [simpsonAvg_def, show (a + a) / 2 = a by ring]; ring

@[simp] theorem simpsonAvg_const (c a b : ℝ) : simpsonAvg (fun _ ↦ c) a b = c := by
  rw [simpsonAvg_def]; ring

/-- Additivity of the Simpson quadrature average. -/
theorem simpsonAvg_add (f g : ℝ → ℝ) (a b : ℝ) :
    simpsonAvg (fun x ↦ f x + g x) a b = simpsonAvg f a b + simpsonAvg g a b := by
  simp only [simpsonAvg_def]; ring

/-- Subtractivity of the Simpson quadrature average. -/
theorem simpsonAvg_sub (f g : ℝ → ℝ) (a b : ℝ) :
    simpsonAvg (fun x ↦ f x - g x) a b = simpsonAvg f a b - simpsonAvg g a b := by
  simp only [simpsonAvg_def]; ring

/-- Scalar homogeneity of the Simpson quadrature average. -/
theorem simpsonAvg_smul (c : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    simpsonAvg (fun x ↦ c * f x) a b = c * simpsonAvg f a b := by simp only [simpsonAvg_def]; ring

/-- The normalized Simpson quadrature error is symmetric in its endpoints. -/
theorem simpsonError_comm (f : ℝ → ℝ) (a b : ℝ) : simpsonError f b a = simpsonError f a b := by
  rw [simpsonError_def, simpsonError_def, simpsonAvg_comm, intervalIntegral.integral_symm,
    show a - b = -(b - a) by ring, inv_neg, neg_mul_neg]

@[simp] theorem simpsonError_const {a b : ℝ} (hab : a ≠ b) (c : ℝ) :
    simpsonError (fun _ ↦ c) a b = 0 := by
  rw [simpsonError_def, simpsonAvg_const, intervalIntegral.integral_const, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hab.symm), one_mul, sub_self]

/-- Additivity of the normalized Simpson quadrature error for interval-integrable functions. -/
theorem simpsonError_add {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b) :
    simpsonError (fun x ↦ f x + g x) a b = simpsonError f a b + simpsonError g a b := by
  rw [simpsonError_def, simpsonError_def, simpsonError_def, simpsonAvg_add,
    intervalIntegral.integral_add hf hg]; ring

/-- Subtractivity of the normalized Simpson quadrature error for interval-integrable functions. -/
theorem simpsonError_sub {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b) :
    simpsonError (fun x ↦ f x - g x) a b = simpsonError f a b - simpsonError g a b := by
  rw [simpsonError_def, simpsonError_def, simpsonError_def, simpsonAvg_sub,
    intervalIntegral.integral_sub hf hg]; ring

/-- Scalar homogeneity of the normalized Simpson quadrature error. -/
theorem simpsonError_smul (c : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    simpsonError (fun x ↦ c * f x) a b = c * simpsonError f a b := by
  rw [simpsonError_def, simpsonError_def, simpsonAvg_smul,
    intervalIntegral.integral_const_mul]; ring

/-- Multiplying the normalized Simpson error by $b - a$ recovers the unnormalized quadrature
error $(b - a)\,\mathrm{simpsonAvg}(f, a, b) - \int_a^b f(x)\,dx$. -/
theorem mul_simpsonError {a b : ℝ} (hab : a ≠ b) (f : ℝ → ℝ) :
    (b - a) * simpsonError f a b = (b - a) * simpsonAvg f a b - ∫ x in a..b, f x := by
  rw [simpsonError_def, mul_sub, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hab.symm), one_mul]

/-! ### Degree-3 Exactness and Exact Quartic Error -/

/-- Simpson's rule is exact on $x \mapsto x$ for $a \ne b$. -/
theorem simpsonError_linear {a b : ℝ} (hab : a ≠ b) : simpsonError (fun x : ℝ ↦ x) a b = 0 := by
  rw [simpsonError_def, simpsonAvg_def, integral_id]; field_simp [sub_ne_zero.mpr hab.symm]; ring

/-- Simpson's rule is exact on $x \mapsto x^2$ for $a \ne b$. -/
theorem simpsonError_sq {a b : ℝ} (hab : a ≠ b) : simpsonError (fun x : ℝ ↦ x ^ 2) a b = 0 := by
  rw [simpsonError_def, simpsonAvg_def, integral_pow]; field_simp [sub_ne_zero.mpr hab.symm]; ring

/-- Simpson's rule is exact on $x \mapsto x^3$ for $a \ne b$. -/
theorem simpsonError_cube {a b : ℝ} (hab : a ≠ b) : simpsonError (fun x : ℝ ↦ x ^ 3) a b = 0 := by
  rw [simpsonError_def, simpsonAvg_def, integral_pow]; field_simp [sub_ne_zero.mpr hab.symm]; ring

/-- **Degree-$3$ exactness of Simpson's rule**: the normalized Simpson error vanishes on every
cubic polynomial $x \mapsto c_0 + c_1 x + c_2 x^2 + c_3 x^3$ whenever $a \ne b$. -/
theorem simpsonError_cubic_poly {a b : ℝ} (hab : a ≠ b) (c₀ c₁ c₂ c₃ : ℝ) :
    simpsonError (fun x : ℝ ↦ c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3) a b = 0 := by
  have hi : ∀ p : ℝ → ℝ, Continuous p → IntervalIntegrable p volume a b :=
    fun _ hp ↦ hp.intervalIntegrable a b
  rw [simpsonError_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    simpsonError_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    simpsonError_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    simpsonError_const hab, simpsonError_smul, simpsonError_smul, simpsonError_smul,
    simpsonError_linear hab, simpsonError_sq hab, simpsonError_cube hab]; ring

/-- Unnormalized degree-$3$ exactness of Simpson's rule for arbitrary $a, b \in \mathbb{R}$. -/
theorem mul_simpsonAvg_cubic_poly (a b c₀ c₁ c₂ c₃ : ℝ) :
    (b - a) * simpsonAvg (fun x : ℝ ↦ c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3) a b =
      ∫ x in a..b, (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3) := by
  by_cases hab : a = b
  · subst hab; simp
  · have h := congrArg ((b - a) * ·) (simpsonError_cubic_poly hab c₀ c₁ c₂ c₃)
    rw [mul_simpsonError hab, mul_zero] at h; linarith

/-- Exact normalized Simpson error on $x \mapsto x^4$ for $a \ne b$: $(b - a)^4 / 120$. -/
theorem simpsonError_pow_four {a b : ℝ} (hab : a ≠ b) :
    simpsonError (fun x : ℝ ↦ x ^ 4) a b = (b - a) ^ 4 / 120 := by
  rw [simpsonError_def, simpsonAvg_def, integral_pow]; field_simp [sub_ne_zero.mpr hab.symm]; ring

/-- Unnormalized exact Simpson error on $x \mapsto x^4$: $(b - a)^5 / 120$. -/
theorem mul_simpsonAvg_sub_integral_pow_four (a b : ℝ) :
    (b - a) * simpsonAvg (fun x : ℝ ↦ x ^ 4) a b - ∫ x in a..b, x ^ 4 = (b - a) ^ 5 / 120 := by
  by_cases hab : a = b
  · subst hab; simp
  · rw [← mul_simpsonError hab, simpsonError_pow_four hab]; ring

/-! ### First-Order Peano Derivative Kernel Identities -/

private lemma uIcc_zero_half_subset : uIcc (0 : ℝ) (1 / 2) ⊆ uIcc 0 1 := by
  rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right (by norm_num)

private lemma uIcc_half_one_subset : uIcc (1 / 2 : ℝ) 1 ⊆ uIcc 0 1 := by
  rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left (by norm_num)

private lemma ae_simpsonDerivKernel_eq_left :
    ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) (1 / 2) → simpsonDerivKernel t = t - 1 / 6 := by
  filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ t : ℝ ∂volume, t ≠ (1 / 2 : ℝ))] with t hne ht
  rw [uIoc_of_le (by norm_num)] at ht; exact simpsonDerivKernel_of_lt (lt_of_le_of_ne ht.2 hne)

private lemma ae_simpsonDerivKernel_eq_right :
    ∀ᵐ t ∂volume, t ∈ uIoc (1 / 2 : ℝ) 1 → simpsonDerivKernel t = t - 5 / 6 :=
  Filter.Eventually.of_forall fun t ht ↦ by
    rw [uIoc_of_le (by norm_num)] at ht; exact simpsonDerivKernel_of_ge ht.1.le

private lemma intervalIntegrable_comp_simpsonDerivKernel {F : ℝ → ℝ → ℝ}
    (hL : IntervalIntegrable (fun t ↦ F t (t - 1 / 6)) volume 0 (1 / 2))
    (hR : IntervalIntegrable (fun t ↦ F t (t - 5 / 6)) volume (1 / 2) 1) :
    IntervalIntegrable (fun t ↦ F t (simpsonDerivKernel t)) volume 0 1 := by
  refine (hL.congr_ae ?_).trans (hR.congr_ae ?_)
  · rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [ae_simpsonDerivKernel_eq_left] with t ht hmem; rw [ht hmem]
  · rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [ae_simpsonDerivKernel_eq_right] with t ht hmem; rw [ht hmem]

private lemma integral_comp_simpsonDerivKernel {F : ℝ → ℝ → ℝ}
    (hL : IntervalIntegrable (fun t ↦ F t (t - 1 / 6)) volume 0 (1 / 2))
    (hR : IntervalIntegrable (fun t ↦ F t (t - 5 / 6)) volume (1 / 2) 1) :
    ∫ t in (0 : ℝ)..1, F t (simpsonDerivKernel t) =
      (∫ t in (0 : ℝ)..(1 / 2), F t (t - 1 / 6)) + ∫ t in (1 / 2 : ℝ)..1, F t (t - 5 / 6) := by
  have hint := intervalIntegrable_comp_simpsonDerivKernel hL hR
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set uIcc_zero_half_subset) (hint.mono_set uIcc_half_one_subset)]
  exact congrArg₂ (· + ·)
    (intervalIntegral.integral_congr_ae
      (ae_simpsonDerivKernel_eq_left.mono fun t ht hmem ↦ by rw [ht hmem]))
    (intervalIntegral.integral_congr_ae
      (ae_simpsonDerivKernel_eq_right.mono fun t ht hmem ↦ by rw [ht hmem]))

/-- Multiplying an interval-integrable function on $[0, 1]$ by `simpsonDerivKernel` remains
interval-integrable on $[0, 1]$. -/
theorem intervalIntegrable_simpsonDerivKernel_mul {h : ℝ → ℝ}
    (hh : IntervalIntegrable h volume 0 1) :
    IntervalIntegrable (fun t ↦ simpsonDerivKernel t * h t) volume 0 1 :=
  intervalIntegrable_comp_simpsonDerivKernel (F := fun t k ↦ k * h t)
    ((hh.mono_set uIcc_zero_half_subset).continuousOn_mul (by fun_prop))
    ((hh.mono_set uIcc_half_one_subset).continuousOn_mul (by fun_prop))

/-- Splitting `∫ t in 0..1, simpsonDerivKernel t * h t` into $[0, 1/2]$ and $[1/2, 1]$. -/
theorem integral_simpsonDerivKernel_mul_eq_add {h : ℝ → ℝ} (hh : IntervalIntegrable h volume 0 1) :
    ∫ t in (0 : ℝ)..1, simpsonDerivKernel t * h t =
      (∫ t in (0 : ℝ)..(1 / 2), (t - 1 / 6) * h t) + ∫ t in (1 / 2 : ℝ)..1, (t - 5 / 6) * h t :=
  integral_comp_simpsonDerivKernel (F := fun t k ↦ k * h t)
    ((hh.mono_set uIcc_zero_half_subset).continuousOn_mul (by fun_prop))
    ((hh.mono_set uIcc_half_one_subset).continuousOn_mul (by fun_prop))

private lemma simpsonError_of_unit_split {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≠ b)
    (hunit : simpsonAvg (fun t ↦ f (a + t * (b - a))) 0 1 -
        ∫ t in (0 : ℝ)..1, f (a + t * (b - a)) =
      (∫ t in (0 : ℝ)..(1 / 2), (t - 1 / 6) * ((b - a) * f' (a + t * (b - a)))) +
      ∫ t in (1 / 2 : ℝ)..1, (t - 5 / 6) * ((b - a) * f' (a + t * (b - a)))) :
    simpsonError f a b = (b - a) *
      ((∫ t in (0 : ℝ)..(1 / 2), (t - 1 / 6) * f' (a + t * (b - a))) +
       ∫ t in (1 / 2 : ℝ)..1, (t - 5 / 6) * f' (a + t * (b - a))) := by
  have hcomp : ∫ t in (0 : ℝ)..1, f (a + t * (b - a)) = (b - a)⁻¹ * ∫ x in a..b, f x := by
    have h1 := intervalIntegral.integral_comp_mul_add (f := f) (a := (0 : ℝ)) (b := 1)
      (sub_ne_zero.mpr hab.symm) a
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at h1
    rw [← h1]; exact intervalIntegral.integral_congr fun t _ ↦ by congr 1; ring
  have h0 : simpsonError f a b =
      simpsonAvg (fun t ↦ f (a + t * (b - a))) 0 1 - ∫ t in (0 : ℝ)..1, f (a + t * (b - a)) := by
    rw [simpsonError_def, hcomp, simpsonAvg_def, simpsonAvg_def,
      show a + 0 * (b - a) = a by ring, show a + 1 * (b - a) = b by ring,
      show a + ((0 : ℝ) + 1) / 2 * (b - a) = (a + b) / 2 by ring]
  rw [h0, hunit]
  simp_rw [show ∀ c t : ℝ, (t - c) * ((b - a) * f' (a + t * (b - a))) =
      (b - a) * ((t - c) * f' (a + t * (b - a))) by intros; ring,
    intervalIntegral.integral_const_mul, ← mul_add]

private lemma intervalIntegrable_comp_line {h : ℝ → ℝ} {a b : ℝ} (hab : a ≠ b)
    (hh : IntervalIntegrable h volume a b) :
    IntervalIntegrable (fun t ↦ h (a + t * (b - a))) volume 0 1 := by
  have h1 : IntervalIntegrable (fun x ↦ h (x + a)) volume 0 (b - a) := by
    simpa [sub_self] using hh.comp_add_right a
  have h2 : IntervalIntegrable (fun t ↦ h ((b - a) * t + a)) volume 0 1 := by
    simpa [zero_div, div_self (sub_ne_zero.mpr hab.symm)] using h1.comp_mul_left (c := b - a)
  exact h2.congr fun t _ ↦ by congr 1; ring

private lemma simpsonError_eq_split_integral_aux {f f' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≠ b) (hcont : ContinuousOn f (uIcc a b))
    (hf : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume a b) :
    simpsonError f a b = (b - a) *
      ((∫ t in (0 : ℝ)..(1 / 2), (t - 1 / 6) * f' (a + t * (b - a))) +
       ∫ t in (1 / 2 : ℝ)..1, (t - 5 / 6) * f' (a + t * (b - a))) := by
  set g : ℝ → ℝ := fun t ↦ f (a + t * (b - a))
  set g' : ℝ → ℝ := fun t ↦ (b - a) * f' (a + t * (b - a))
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    hcont.comp (by fun_prop) fun t ht ↦ by
      rcases le_total a b with hle | hle
      · rw [uIcc_of_le hle]; exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      · rw [uIcc_of_ge hle]; exact ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
  have hg_int : IntervalIntegrable g volume 0 1 := by
    rw [← uIcc_of_le zero_le_one] at hg_cont; exact hg_cont.intervalIntegrable
  have hg'_int := (intervalIntegrable_comp_line hab hint).const_mul (b - a)
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hm : a + t * (b - a) ∈ Ioo (min a b) (max a b) := by
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le]
        exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      · rw [min_eq_right hlt.le, max_eq_left hlt.le]
        exact ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
    have hl : HasDerivAt (fun s : ℝ ↦ a + s * (b - a)) (b - a) t := by
      convert ((hasDerivAt_id' t).mul_const (b - a)).const_add a using 1; ring
    exact ((hf _ hm).comp t hl).congr_deriv (mul_comm _ _)
  have hFTC : ∀ {u v c : ℝ}, u ≤ v → Icc u v ⊆ Icc 0 1 → Ioo u v ⊆ Ioo 0 1 →
      (∫ t in u..v, g t) + ∫ t in u..v, (t - c) * g' t = (v - c) * g v - (u - c) * g u := by
    intro u v c huv hsub hsubo
    have hu : uIcc u v ⊆ uIcc 0 1 := by rwa [uIcc_of_le huv, uIcc_of_le zero_le_one]
    have hi1 := hg_int.mono_set hu
    have hi2 := (hg'_int.mono_set hu).continuousOn_mul (by fun_prop : ContinuousOn (· - c) _)
    rw [← intervalIntegral.integral_add hi1 hi2]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun t ↦ (t - c) * g t) huv
      ((by fun_prop : ContinuousOn (· - c) _).mul (hg_cont.mono hsub))
      (fun t ht ↦ by
        convert ((hasDerivAt_id' t).sub_const c).mul (hderiv t (hsubo ht)) using 1; ring)
      (hi1.add hi2)
  have hI1 := hFTC (u := 0) (v := 1 / 2) (c := 1 / 6) (by norm_num)
    (Icc_subset_Icc_right (by norm_num)) (Ioo_subset_Ioo_right (by norm_num))
  have hI2 := hFTC (u := 1 / 2) (v := 1) (c := 5 / 6) (by norm_num)
    (Icc_subset_Icc_left (by norm_num)) (Ioo_subset_Ioo_left (by norm_num))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hg_int.mono_set uIcc_zero_half_subset) (hg_int.mono_set uIcc_half_one_subset)
  refine simpsonError_of_unit_split hab ?_
  rw [simpsonAvg_def, show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num]; linarith

/-- **First-order Peano split identity (open-interval differentiability)** for $a < b$, $f$
continuous on $[a, b]$ and differentiable on $(a, b)$ with interval-integrable $f'$. -/
theorem simpsonError_eq_split_integral_of_hasDerivAt_Ioo {f f' : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hcont : ContinuousOn f (Icc a b)) (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume a b) :
    simpsonError f a b = (b - a) *
      ((∫ t in (0 : ℝ)..(1 / 2), (t - 1 / 6) * f' (a + t * (b - a))) +
       ∫ t in (1 / 2 : ℝ)..1, (t - 5 / 6) * f' (a + t * (b - a))) :=
  simpsonError_eq_split_integral_aux hab.ne (uIcc_of_le hab.le ▸ hcont)
    (by rwa [min_eq_left hab.le, max_eq_right hab.le]) hint

/-- **First-order Peano kernel identity (open-interval differentiability)** for $a < b$, $f$
continuous on $[a, b]$ and differentiable on $(a, b)$ with interval-integrable $f'$. -/
theorem simpsonError_eq_integral_simpsonDerivKernel_of_hasDerivAt_Ioo {f f' : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hcont : ContinuousOn f (Icc a b)) (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume a b) :
    simpsonError f a b =
      (b - a) * ∫ t in (0 : ℝ)..1, simpsonDerivKernel t * f' (a + t * (b - a)) := by
  rw [simpsonError_eq_split_integral_of_hasDerivAt_Ioo hab hcont hf hint,
    integral_simpsonDerivKernel_mul_eq_add (intervalIntegrable_comp_line hab.ne hint)]

/-- **First-order Peano split identity (closed-interval differentiability)** for $a \ne b$ and
$f$ differentiable on `uIcc a b` with interval-integrable $f'$. -/
theorem simpsonError_eq_split_integral_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≠ b)
    (hf : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x) (hint : IntervalIntegrable f' volume a b) :
    simpsonError f a b = (b - a) *
      ((∫ t in (0 : ℝ)..(1 / 2), (t - 1 / 6) * f' (a + t * (b - a))) +
       ∫ t in (1 / 2 : ℝ)..1, (t - 5 / 6) * f' (a + t * (b - a))) :=
  simpsonError_eq_split_integral_aux hab (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hf x (Ioo_subset_Icc_self hx)) hint

/-- **First-order Peano kernel identity (closed-interval differentiability)** for $a \ne b$ and
$f$ differentiable on `uIcc a b` with interval-integrable $f'$. -/
theorem simpsonError_eq_integral_simpsonDerivKernel_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≠ b) (hf : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume a b) :
    simpsonError f a b =
      (b - a) * ∫ t in (0 : ℝ)..1, simpsonDerivKernel t * f' (a + t * (b - a)) := by
  rw [simpsonError_eq_split_integral_of_hasDerivAt hab hf hint,
    integral_simpsonDerivKernel_mul_eq_add (intervalIntegrable_comp_line hab hint)]

/-- Directed-step ($b = a + h$, $h \ne 0$) split Peano identity under `HasDerivAt` on `uIcc`. -/
theorem simpsonError_add_eq_split_integral_of_hasDerivAt {f f' : ℝ → ℝ} {a h : ℝ} (hh : h ≠ 0)
    (hf : ∀ x ∈ uIcc a (a + h), HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume a (a + h)) :
    simpsonError f a (a + h) = h * ((∫ t in (0 : ℝ)..(1 / 2), (t - 1 / 6) * f' (a + t * h)) +
      ∫ t in (1 / 2 : ℝ)..1, (t - 5 / 6) * f' (a + t * h)) := by
  simpa [add_sub_cancel_left] using
    simpsonError_eq_split_integral_of_hasDerivAt (fun heq ↦ hh (by linarith)) hf hint

/-- Directed-step ($b = a + h$, $h \ne 0$) Peano kernel identity under `HasDerivAt` on `uIcc`. -/
theorem simpsonError_add_eq_integral_simpsonDerivKernel_of_hasDerivAt {f f' : ℝ → ℝ} {a h : ℝ}
    (hh : h ≠ 0) (hf : ∀ x ∈ uIcc a (a + h), HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume a (a + h)) :
    simpsonError f a (a + h) = h * ∫ t in (0 : ℝ)..1, simpsonDerivKernel t * f' (a + t * h) := by
  simpa [add_sub_cancel_left] using
    simpsonError_eq_integral_simpsonDerivKernel_of_hasDerivAt (fun heq ↦ hh (by linarith)) hf hint

/-- Directed-step ($b = a + h$, $0 < h$) split Peano identity under `HasDerivAt` on `Ioo`. -/
theorem simpsonError_add_eq_split_integral_of_hasDerivAt_Ioo {f f' : ℝ → ℝ} {a h : ℝ} (hh : 0 < h)
    (hcont : ContinuousOn f (Icc a (a + h))) (hf : ∀ x ∈ Ioo a (a + h), HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume a (a + h)) :
    simpsonError f a (a + h) = h * ((∫ t in (0 : ℝ)..(1 / 2), (t - 1 / 6) * f' (a + t * h)) +
      ∫ t in (1 / 2 : ℝ)..1, (t - 5 / 6) * f' (a + t * h)) := by
  simpa [add_sub_cancel_left] using
    simpsonError_eq_split_integral_of_hasDerivAt_Ioo (lt_add_of_pos_right a hh) hcont hf hint

/-- Directed-step ($b = a + h$, $0 < h$) Peano kernel identity under `HasDerivAt` on `Ioo`. -/
theorem simpsonError_add_eq_integral_simpsonDerivKernel_of_hasDerivAt_Ioo {f f' : ℝ → ℝ} {a h : ℝ}
    (hh : 0 < h) (hcont : ContinuousOn f (Icc a (a + h)))
    (hf : ∀ x ∈ Ioo a (a + h), HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume a (a + h)) :
    simpsonError f a (a + h) = h * ∫ t in (0 : ℝ)..1, simpsonDerivKernel t * f' (a + t * h) := by
  simpa [add_sub_cancel_left] using
    simpsonError_eq_integral_simpsonDerivKernel_of_hasDerivAt_Ioo
      (lt_add_of_pos_right a hh) hcont hf hint

private lemma deriv_comp_line (f : ℝ → ℝ) (a c t : ℝ) :
    deriv (fun s ↦ f (a + s * c)) t = c * deriv f (a + t * c) := by
  have h1 := deriv_comp_mul_left (f := fun u ↦ f (a + u)) (c := c) (x := t)
  simp only [smul_eq_mul, deriv_comp_const_add] at h1
  convert h1 using 2 <;> [ext s; skip] <;> ring_nf

/-- **First-order Peano split identity (absolutely continuous functions)** for $a \ne b$ and
$f$ absolutely continuous on `uIcc a b`. -/
theorem simpsonError_eq_split_integral_of_ac {f : ℝ → ℝ} {a b : ℝ} (hab : a ≠ b)
    (hf : AbsolutelyContinuousOnInterval f a b) :
    simpsonError f a b = (b - a) *
      ((∫ t in (0 : ℝ)..(1 / 2), (t - 1 / 6) * deriv f (a + t * (b - a))) +
       ∫ t in (1 / 2 : ℝ)..1, (t - 5 / 6) * deriv f (a + t * (b - a))) := by
  set g : ℝ → ℝ := fun t ↦ f (a + t * (b - a))
  have hg : AbsolutelyContinuousOnInterval g 0 1 := by
    have hline : g = f ∘ AffineMap.lineMap a b := by
      ext t; simp only [g, Function.comp_apply, AffineMap.lineMap_apply, smul_eq_mul,
        vsub_eq_sub, vadd_eq_add]; congr 1; ring
    exact hline ▸ TauCeti.absolutelyContinuousOnInterval_comp_lineMap_iff.mpr hf
  have hIBP : ∀ {u v c : ℝ}, uIcc u v ⊆ uIcc 0 1 →
      ∫ t in u..v, (t - c) * deriv g t = (v - c) * g v - (u - c) * g u - ∫ t in u..v, g t := by
    intro u v c hsub
    have hk := (by fun_prop : ContDiffOn ℝ 1 (· - c) (uIcc u v)).absolutelyContinuousOnInterval
    simpa [show ∀ t : ℝ, deriv (· - c) t = 1 from fun t ↦ ((hasDerivAt_id' t).sub_const c).deriv]
      using hk.integral_mul_deriv_eq_deriv_mul (hg.mono hsub)
  have hI1 := hIBP (u := 0) (v := 1 / 2) (c := 1 / 6) uIcc_zero_half_subset
  have hI2 := hIBP (u := 1 / 2) (v := 1) (c := 5 / 6) uIcc_half_one_subset
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((hg.mono uIcc_zero_half_subset).continuousOn.intervalIntegrable (μ := volume))
    ((hg.mono uIcc_half_one_subset).continuousOn.intervalIntegrable (μ := volume))
  refine simpsonError_of_unit_split hab ?_
  simp_rw [← deriv_comp_line f a (b - a)]
  rw [hI1, hI2, simpsonAvg_def, show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num]; linarith

/-- **First-order Peano kernel identity (absolutely continuous functions)** for $a \ne b$ and
$f$ absolutely continuous on `uIcc a b`. -/
theorem simpsonError_eq_integral_simpsonDerivKernel_of_ac {f : ℝ → ℝ} {a b : ℝ} (hab : a ≠ b)
    (hf : AbsolutelyContinuousOnInterval f a b) :
    simpsonError f a b =
      (b - a) * ∫ t in (0 : ℝ)..1, simpsonDerivKernel t * deriv f (a + t * (b - a)) := by
  rw [simpsonError_eq_split_integral_of_ac hab hf,
    integral_simpsonDerivKernel_mul_eq_add
      (intervalIntegrable_comp_line hab hf.intervalIntegrable_deriv)]

/-- Directed-step ($b = a + h$, $h \ne 0$) split Peano identity for AC functions. -/
theorem simpsonError_add_eq_split_integral_of_ac {f : ℝ → ℝ} {a h : ℝ} (hh : h ≠ 0)
    (hf : AbsolutelyContinuousOnInterval f a (a + h)) :
    simpsonError f a (a + h) = h * ((∫ t in (0 : ℝ)..(1 / 2), (t - 1 / 6) * deriv f (a + t * h)) +
      ∫ t in (1 / 2 : ℝ)..1, (t - 5 / 6) * deriv f (a + t * h)) := by
  simpa [add_sub_cancel_left] using
    simpsonError_eq_split_integral_of_ac (fun heq ↦ hh (by linarith)) hf

/-- Directed-step ($b = a + h$, $h \ne 0$) Peano kernel identity for AC functions. -/
theorem simpsonError_add_eq_integral_simpsonDerivKernel_of_ac {f : ℝ → ℝ} {a h : ℝ} (hh : h ≠ 0)
    (hf : AbsolutelyContinuousOnInterval f a (a + h)) :
    simpsonError f a (a + h) =
      h * ∫ t in (0 : ℝ)..1, simpsonDerivKernel t * deriv f (a + t * h) := by
  simpa [add_sub_cancel_left] using
    simpsonError_eq_integral_simpsonDerivKernel_of_ac (fun heq ↦ hh (by linarith)) hf

/-! ### Classical Fourth-Derivative Simpson Error Bound and Sharpness -/

private lemma hasDerivAt_iteratedDeriv_of_contDiffOn {f : ℝ → ℝ} {a b : ℝ} (n : ℕ)
    (hdiff : ContDiffOn ℝ 4 f (Ioo a b)) (hn : n < 4) {x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f x) x := by
  have hd :=
    hdiff.differentiableOn_iteratedDerivWithin (by exact_mod_cast hn) isOpen_Ioo.uniqueDiffOn
  have heq : iteratedDerivWithin n f (Ioo a b) =ᶠ[nhds x] iteratedDeriv n f :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Ioo a b, isOpen_Ioo.mem_nhds hx, fun y hy ↦ iteratedDerivWithin_of_isOpen isOpen_Ioo hy⟩
  simpa [iteratedDeriv_succ] using
    ((hd.differentiableAt (isOpen_Ioo.mem_nhds hx)).congr_of_eventuallyEq heq.symm).hasDerivAt

private lemma hasDerivAt_iteratedDeriv_add {f : ℝ → ℝ} {a b m t : ℝ} (n : ℕ)
    (hdiff : ContDiffOn ℝ 4 f (Ioo a b)) (hn : n < 4) (hx : m + t ∈ Ioo a b) :
    HasDerivAt (fun s ↦ iteratedDeriv n f (m + s)) (iteratedDeriv (n + 1) f (m + t)) t :=
  mul_one (iteratedDeriv (n + 1) f (m + t)) ▸
    (hasDerivAt_iteratedDeriv_of_contDiffOn n hdiff hn hx).comp t ((hasDerivAt_id' t).const_add m)

private lemma hasDerivAt_iteratedDeriv_sub {f : ℝ → ℝ} {a b m t : ℝ} (n : ℕ)
    (hdiff : ContDiffOn ℝ 4 f (Ioo a b)) (hn : n < 4) (hx : m - t ∈ Ioo a b) :
    HasDerivAt (fun s ↦ iteratedDeriv n f (m - s)) (-iteratedDeriv (n + 1) f (m - t)) t :=
  mul_neg_one (iteratedDeriv (n + 1) f (m - t)) ▸
    (hasDerivAt_iteratedDeriv_of_contDiffOn n hdiff hn hx).comp t ((hasDerivAt_id' t).const_sub m)

private lemma integral_symm_eq_sub {f : ℝ → ℝ} {a b m s : ℝ} (hab : a ≤ b)
    (hint : IntervalIntegrable f volume a b) (hs : 0 ≤ s) (hlo : a ≤ m - s) (hhi : m + s ≤ b) :
    ∫ x in (m - s)..(m + s), f x = (∫ x in m..(m + s), f x) - ∫ x in m..(m - s), f x := by
  have hL : IntervalIntegrable f volume (m - s) m := hint.mono_set (by
    rw [uIcc_of_le (by linarith), uIcc_of_le hab]; exact Icc_subset_Icc hlo (by linarith))
  have hR : IntervalIntegrable f volume m (m + s) := hint.mono_set (by
    rw [uIcc_of_le (by linarith), uIcc_of_le hab]; exact Icc_subset_Icc (by linarith) hhi)
  rw [← intervalIntegral.integral_add_adjacent_intervals hL hR,
    intervalIntegral.integral_symm m (m - s)]; ring

private lemma hasDerivAt_integral_symm {f : ℝ → ℝ} {a b m t : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b))
    (hpt : m + t ∈ Ioo a b) (hmt : m - t ∈ Ioo a b) (ht : 0 < t) :
    HasDerivAt (fun s ↦ ∫ x in (m - s)..(m + s), f x) (f (m + t) + f (m - t)) t := by
  have hint_f : IntervalIntegrable f volume a b := (uIcc_of_le hab.le ▸ hcont).intervalIntegrable
  have hprim_d : ∀ {u : ℝ}, u ∈ Ioo a b →
      HasDerivAt (fun w ↦ ∫ x in m..w, f x) (f u) u := fun {u} hu ↦
    intervalIntegral.integral_hasDerivAt_right (hint_f.mono_set (by
      rw [uIcc_of_le hab.le]
      exact uIcc_subset_Icc ⟨by linarith [hmt.1], by linarith [hpt.2]⟩ (Ioo_subset_Icc_self hu)))
      ((hcont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo _ hu)
      (hcont.continuousAt (Icc_mem_nhds hu.1 hu.2))
  have hd_ip : HasDerivAt (fun s ↦ ∫ x in m..(m + s), f x) (f (m + t)) t :=
    mul_one (f (m + t)) ▸ (hprim_d hpt).comp t ((hasDerivAt_id' t).const_add m)
  have hd_im : HasDerivAt (fun s ↦ ∫ x in m..(m - s), f x) (-f (m - t)) t :=
    mul_neg_one (f (m - t)) ▸ (hprim_d hmt).comp t ((hasDerivAt_id' t).const_sub m)
  have hloc : (fun s ↦ ∫ x in (m - s)..(m + s), f x) =ᶠ[nhds t]
      fun s ↦ (∫ x in m..(m + s), f x) - ∫ x in m..(m - s), f x :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo 0 (min (b - m) (m - a)),
      isOpen_Ioo.mem_nhds ⟨ht, lt_min (by linarith [hpt.2]) (by linarith [hmt.1])⟩, fun s hs ↦
        integral_symm_eq_sub hab.le hint_f hs.1.le
          (by linarith [(lt_min_iff.mp hs.2).2]) (by linarith [(lt_min_iff.mp hs.2).1])⟩
  exact ((hd_ip.sub hd_im).congr_of_eventuallyEq hloc).congr_deriv (by ring)

private lemma cauchy_mvt_pow {F F' : ℝ → ℝ} {u : ℝ} (n : ℕ) (hu : 0 < u) (hn : n ≠ 0)
    (hF0 : F 0 = 0) (hc : ContinuousOn F (Icc 0 u)) (hd : ∀ t ∈ Ioo 0 u, HasDerivAt F (F' t) t) :
    ∃ t ∈ Ioo 0 u, u ^ n * F' t = F u * ((n : ℝ) * t ^ (n - 1)) := by
  obtain ⟨t, ht, hr⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F F' hu hc hd
    (fun s ↦ s ^ n) (fun s ↦ (n : ℝ) * s ^ (n - 1)) (by fun_prop) (fun s _ ↦ hasDerivAt_pow n s)
  rw [hF0, sub_zero, zero_pow hn, sub_zero] at hr; exact ⟨t, ht, hr⟩

/-- **Classical Simpson Lagrange remainder theorem**: if $a < b$, $f$ is continuous on $[a, b]$,
and $f$ is $C^4$ on $(a, b)$, then there exists $\xi \in (a, b)$ such that
$\mathrm{simpsonError}(f, a, b) = \frac{(b - a)^4}{2880} f^{(4)}(\xi)$. -/
theorem exists_simpsonError_eq_iteratedDeriv_four {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hcont : ContinuousOn f (Icc a b)) (hdiff : ContDiffOn ℝ 4 f (Ioo a b)) :
    ∃ ξ ∈ Ioo a b, simpsonError f a b = (b - a) ^ 4 / 2880 * iteratedDeriv 4 f ξ := by
  set m : ℝ := (a + b) / 2 with hm_def
  set h : ℝ := (b - a) / 2 with hh_def
  have hh_pos : 0 < h := by linarith
  have hsub_o : ∀ t, 0 ≤ t → t < h → m + t ∈ Ioo a b ∧ m - t ∈ Ioo a b := fun t ht0 hth ↦
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hsub_c : ∀ t ∈ Icc (0 : ℝ) h, m + t ∈ Icc a b ∧ m - t ∈ Icc a b := fun t ht ↦
    ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
  have hint_f : IntervalIntegrable f volume a b := (uIcc_of_le hab.le ▸ hcont).intervalIntegrable
  let E : ℝ → ℝ := fun t ↦
    (t / 3) * (f (m - t) + 4 * f m + f (m + t)) - ∫ x in (m - t)..(m + t), f x
  let E₁ : ℝ → ℝ := fun t ↦ -(2 / 3 : ℝ) * (f (m + t) + f (m - t)) + (4 / 3 : ℝ) * f m +
    (t / 3) * (iteratedDeriv 1 f (m + t) - iteratedDeriv 1 f (m - t))
  let E₂ : ℝ → ℝ := fun t ↦ -(1 / 3 : ℝ) * (iteratedDeriv 1 f (m + t) - iteratedDeriv 1 f (m - t)) +
    (t / 3) * (iteratedDeriv 2 f (m + t) + iteratedDeriv 2 f (m - t))
  let E₃ : ℝ → ℝ := fun t ↦ (t / 3) * (iteratedDeriv 3 f (m + t) - iteratedDeriv 3 f (m - t))
  have hE_cont : ContinuousOn E (Icc 0 h) := by
    have hprim : ContinuousOn (fun u ↦ ∫ x in m..u, f x) (Icc a b) := by
      rw [← uIcc_of_le hab.le]; exact intervalIntegral.continuousOn_primitive_interval' hint_f
        (by rw [uIcc_of_le hab.le]; exact ⟨by linarith, by linarith⟩)
    refine ContinuousOn.congr (f := fun t ↦ (t / 3) * (f (m - t) + 4 * f m + f (m + t)) -
      ((∫ x in m..(m + t), f x) - ∫ x in m..(m - t), f x)) ?_ fun t ht ↦ by
        simp only [E, integral_symm_eq_sub hab.le hint_f ht.1 (hsub_c t ht).2.1 (hsub_c t ht).1.2]
    exact ((by fun_prop : ContinuousOn (fun t : ℝ ↦ t / 3) (Icc 0 h)).mul
      (((hcont.comp (by fun_prop) fun t ht ↦ (hsub_c t ht).2).add continuousOn_const).add
        (hcont.comp (by fun_prop) fun t ht ↦ (hsub_c t ht).1))).sub
      ((hprim.comp (by fun_prop) fun t ht ↦ (hsub_c t ht).1).sub
        (hprim.comp (by fun_prop) fun t ht ↦ (hsub_c t ht).2))
  have hfp : ∀ t, 0 ≤ t → t < h → HasDerivAt (fun s ↦ f (m + s)) (iteratedDeriv 1 f (m + t)) t :=
    fun t ht0 hth ↦ by simpa [iteratedDeriv_zero] using
      hasDerivAt_iteratedDeriv_add 0 hdiff (by norm_num) (hsub_o t ht0 hth).1
  have hfm : ∀ t, 0 ≤ t → t < h → HasDerivAt (fun s ↦ f (m - s)) (-iteratedDeriv 1 f (m - t)) t :=
    fun t ht0 hth ↦ by simpa [iteratedDeriv_zero] using
      hasDerivAt_iteratedDeriv_sub 0 hdiff (by norm_num) (hsub_o t ht0 hth).2
  have hE_deriv : ∀ t ∈ Ioo (0 : ℝ) h, HasDerivAt E (E₁ t) t := fun t ht ↦ by
    obtain ⟨hpt, hmt⟩ := hsub_o t ht.1.le ht.2
    convert (((hasDerivAt_id' t).div_const 3).mul
      (((hfm t ht.1.le ht.2).add (hasDerivAt_const t (4 * f m))).add (hfp t ht.1.le ht.2))).sub
      (hasDerivAt_integral_symm hab hcont hpt hmt ht.1) using 1; simp only [E₁, Pi.add_apply]; ring
  have hE1_deriv : ∀ t, 0 ≤ t → t < h → HasDerivAt E₁ (E₂ t) t := fun t ht0 hth ↦ by
    obtain ⟨hpt, hmt⟩ := hsub_o t ht0 hth
    convert ((((hfp t ht0 hth).add (hfm t ht0 hth)).const_mul (-(2 / 3 : ℝ))).add
      (hasDerivAt_const t ((4 / 3 : ℝ) * f m))).add (((hasDerivAt_id' t).div_const 3).mul
        ((hasDerivAt_iteratedDeriv_add 1 hdiff (by norm_num) hpt).sub
          (hasDerivAt_iteratedDeriv_sub 1 hdiff (by norm_num) hmt))) using 1
    simp only [E₂, Pi.sub_apply]; ring
  have hE2_deriv : ∀ t, 0 ≤ t → t < h → HasDerivAt E₂ (E₃ t) t := fun t ht0 hth ↦ by
    obtain ⟨hpt, hmt⟩ := hsub_o t ht0 hth
    convert (((hasDerivAt_iteratedDeriv_add 1 hdiff (by norm_num) hpt).sub
        (hasDerivAt_iteratedDeriv_sub 1 hdiff (by norm_num) hmt)).const_mul (-(1 / 3 : ℝ))).add
      (((hasDerivAt_id' t).div_const 3).mul
        ((hasDerivAt_iteratedDeriv_add 2 hdiff (by norm_num) hpt).add
          (hasDerivAt_iteratedDeriv_sub 2 hdiff (by norm_num) hmt))) using 1
    simp only [E₃, Pi.add_apply]; ring
  obtain ⟨t₁, ht₁, hr₁⟩ := cauchy_mvt_pow 5 hh_pos (by norm_num) (by simp [E]) hE_cont hE_deriv
  obtain ⟨t₂, ht₂, hr₂⟩ := cauchy_mvt_pow 4 ht₁.1 (by norm_num) (by simp [E₁]; ring)
    (fun t ht ↦ (hE1_deriv t ht.1 (ht.2.trans_lt ht₁.2)).continuousAt.continuousWithinAt)
    (fun t ht ↦ hE1_deriv t ht.1.le (ht.2.trans ht₁.2))
  obtain ⟨t₃, ht₃, hr₃⟩ := cauchy_mvt_pow 3 ht₂.1 (by norm_num) (by simp [E₂])
    (fun t ht ↦
      (hE2_deriv t ht.1 (ht.2.trans_lt (ht₂.2.trans ht₁.2))).continuousAt.continuousWithinAt)
    (fun t ht ↦ hE2_deriv t ht.1.le (ht.2.trans (ht₂.2.trans ht₁.2)))
  have hsub3 : Icc (m - t₃) (m + t₃) ⊆ Ioo a b := fun x hx ↦
    ⟨by linarith [hx.1, ht₃.2.trans (ht₂.2.trans ht₁.2)],
     by linarith [hx.2, ht₃.2.trans (ht₂.2.trans ht₁.2)]⟩
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (iteratedDeriv 3 f) (iteratedDeriv 4 f)
    (by linarith [ht₃.1])
    (fun x hx ↦ (hasDerivAt_iteratedDeriv_of_contDiffOn 3 hdiff (by norm_num)
      (hsub3 hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ hasDerivAt_iteratedDeriv_of_contDiffOn 3 hdiff (by norm_num)
      (hsub3 (Ioo_subset_Icc_self hx)))
  have hE3 : E₃ t₃ = (2 / 3 : ℝ) * t₃ ^ 2 * iteratedDeriv 4 f ξ := by
    rw [show (m + t₃) - (m - t₃) = 2 * t₃ by ring] at hslope
    have hd3 : iteratedDeriv 3 f (m + t₃) - iteratedDeriv 3 f (m - t₃) =
        iteratedDeriv 4 f ξ * (2 * t₃) := by rw [hslope, div_mul_cancel₀ _ (by linarith [ht₃.1])]
    simp only [E₃, hd3]; ring
  norm_num [hE3] at hr₁ hr₂ hr₃
  have h2 : E₂ t₂ = (2 / 9 : ℝ) * t₂ ^ 3 * iteratedDeriv 4 f ξ :=
    mul_right_cancel₀ (by have := ht₃.1; positivity : (0 : ℝ) < 3 * t₃ ^ 2).ne' (by linarith)
  have h1 : E₁ t₁ = (1 / 18 : ℝ) * t₁ ^ 4 * iteratedDeriv 4 f ξ := mul_right_cancel₀
    (by have := ht₂.1; positivity : (0 : ℝ) < 4 * t₂ ^ 3).ne' (by rw [h2] at hr₂; linarith)
  have hEh : E h = h ^ 5 / 90 * iteratedDeriv 4 f ξ := mul_right_cancel₀
    (by have := ht₁.1; positivity : (0 : ℝ) < 5 * t₁ ^ 4).ne' (by rw [h1] at hr₁; linarith)
  refine ⟨ξ, hsub3 (Ioo_subset_Icc_self hξ), mul_left_cancel₀ (sub_pos.mpr hab).ne' ?_⟩
  rw [show (b - a) * simpsonError f a b = E h by
    rw [mul_simpsonError hab.ne, simpsonAvg_def]
    simp only [E, show m - h = a by linarith, show m + h = b by linarith]; rw [hh_def]; ring,
    hEh, hh_def]; ring

/-- **Classical fourth-derivative Simpson error bound**: for $a < b$, $f$ continuous on $[a, b]$,
$C^4$ on $(a, b)$, and $|f^{(4)}(x)| \le M$ on $(a, b)$,
$|\mathrm{simpsonError}(f, a, b)| \le \frac{(b - a)^4}{2880} M$. -/
theorem abs_simpsonError_le_of_iteratedDeriv_four {f : ℝ → ℝ} {a b M : ℝ}
    (hab : a < b) (hcont : ContinuousOn f (Icc a b)) (hdiff : ContDiffOn ℝ 4 f (Ioo a b))
    (hM : ∀ x ∈ Ioo a b, |iteratedDeriv 4 f x| ≤ M) :
    |simpsonError f a b| ≤ (b - a) ^ 4 / 2880 * M := by
  obtain ⟨ξ, hξ, hEq⟩ := exists_simpsonError_eq_iteratedDeriv_four hab hcont hdiff
  rw [hEq, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hM ξ hξ) (by positivity)

/-- Unnormalized fourth-derivative Simpson error bound with constant $(b - a)^5 / 2880$. -/
theorem abs_mul_simpsonAvg_sub_integral_le_of_iteratedDeriv_four {f : ℝ → ℝ} {a b M : ℝ}
    (hab : a < b) (hcont : ContinuousOn f (Icc a b)) (hdiff : ContDiffOn ℝ 4 f (Ioo a b))
    (hM : ∀ x ∈ Ioo a b, |iteratedDeriv 4 f x| ≤ M) :
    |(b - a) * simpsonAvg f a b - ∫ x in a..b, f x| ≤ (b - a) ^ 5 / 2880 * M := by
  rw [← mul_simpsonError hab.ne, abs_mul, abs_of_pos (sub_pos.mpr hab)]
  linarith [mul_le_mul_of_nonneg_left
    (abs_simpsonError_le_of_iteratedDeriv_four hab hcont hdiff hM) (sub_pos.mpr hab).le]

/-- Supremum form of the classical fourth-derivative Simpson error bound on $(a, b)$. -/
theorem abs_simpsonError_le_sSup_iteratedDeriv_four {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hcont : ContinuousOn f (Icc a b)) (hdiff : ContDiffOn ℝ 4 f (Ioo a b))
    (hbdd : BddAbove ((fun x ↦ |iteratedDeriv 4 f x|) '' Ioo a b)) :
    |simpsonError f a b| ≤
      (b - a) ^ 4 / 2880 * sSup ((fun x ↦ |iteratedDeriv 4 f x|) '' Ioo a b) :=
  abs_simpsonError_le_of_iteratedDeriv_four hab hcont hdiff
    fun x hx ↦ le_csSup hbdd ⟨x, hx, rfl⟩

/-- **Sharpness witness for $1/2880$**: $x \mapsto x^4$ ($f^{(4)} \equiv 24$) attains exact
equality in the fourth-derivative Simpson error bound for every $a < b$. -/
theorem abs_simpsonError_pow_four_eq_bound {a b : ℝ} (hab : a < b) :
    |simpsonError (fun x : ℝ ↦ x ^ 4) a b| = (b - a) ^ 4 / 2880 * 24 := by
  rw [simpsonError_pow_four hab.ne, abs_of_nonneg (by positivity)]; ring

/-! ### Exact Kernel Moments (Closed-Form Integrals) -/

/-- `simpsonDerivKernel` is interval-integrable on $[0, 1]$. -/
theorem intervalIntegrable_simpsonDerivKernel :
    IntervalIntegrable simpsonDerivKernel volume 0 1 := by
  simpa using intervalIntegrable_simpsonDerivKernel_mul (h := fun _ ↦ 1) intervalIntegrable_const

/-- `|simpsonDerivKernel t|` is interval-integrable on $[0, 1]$. -/
theorem intervalIntegrable_abs_simpsonDerivKernel :
    IntervalIntegrable (fun t ↦ |simpsonDerivKernel t|) volume 0 1 :=
  intervalIntegrable_simpsonDerivKernel.abs

private lemma intervalIntegrable_rpow_abs_sub_one_sixth {p : ℝ} (hp : -1 < p) :
    IntervalIntegrable (fun t : ℝ ↦ |t - 1 / 6| ^ p) volume 0 (1 / 2) := by
  refine ((show IntervalIntegrable (fun t : ℝ ↦ (1 / 6 - t) ^ p) volume 0 (1 / 6) by
      convert ((intervalIntegral.intervalIntegrable_rpow' hp (a := (0 : ℝ)) (b := 1 / 6)
        ).comp_sub_left (1 / 6)).symm using 1 <;> norm_num).congr_ae ?_).trans
    ((show IntervalIntegrable (fun t : ℝ ↦ (t - 1 / 6) ^ p) volume (1 / 6) (1 / 2) by
      convert (intervalIntegral.intervalIntegrable_rpow' hp (a := (0 : ℝ)) (b := 1 / 3)
        ).comp_sub_right (1 / 6) using 1 <;> norm_num).congr_ae ?_) <;>
    (rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc];
     exact Filter.Eventually.of_forall fun t ht ↦ by
       rw [uIoc_of_le (by norm_num)] at ht
       first | rw [abs_of_nonpos (by linarith [ht.2]), neg_sub]
             | rw [abs_of_nonneg (by linarith [ht.1])])

private lemma intervalIntegrable_rpow_abs_sub_five_sixths {p : ℝ} (hp : -1 < p) :
    IntervalIntegrable (fun t : ℝ ↦ |t - 5 / 6| ^ p) volume (1 / 2) 1 := by
  have hsub := ((intervalIntegrable_rpow_abs_sub_one_sixth hp).comp_sub_left 1).symm
  rw [show (fun t : ℝ ↦ |1 - t - 1 / 6| ^ p) = fun t ↦ |t - 5 / 6| ^ p by
    ext t; rw [show 1 - t - 1 / 6 = -(t - 5 / 6) by ring, abs_neg]] at hsub
  convert hsub using 1 <;> norm_num

/-- `|simpsonDerivKernel t| ^ p` is interval-integrable on $[0, 1]$ for every $p > -1$. -/
theorem intervalIntegrable_rpow_abs_simpsonDerivKernel {p : ℝ} (hp : -1 < p) :
    IntervalIntegrable (fun t ↦ |simpsonDerivKernel t| ^ p) volume 0 1 :=
  intervalIntegrable_comp_simpsonDerivKernel (F := fun _ k ↦ |k| ^ p)
    (intervalIntegrable_rpow_abs_sub_one_sixth hp) (intervalIntegrable_rpow_abs_sub_five_sixths hp)

/-- Closed-form $L^p$ moment ($p > -1$) on $[0, 1/2]$: $(1 + 2^{p + 1}) / (6^{p + 1} (p + 1))$. -/
theorem integral_rpow_abs_sub_one_sixth_zero_half {p : ℝ} (hp : -1 < p) :
    ∫ t in (0 : ℝ)..(1 / 2), |t - 1 / 6| ^ p = (1 + 2 ^ (p + 1)) / (6 ^ (p + 1) * (p + 1)) := by
  have hp1 : 0 < p + 1 := by linarith
  have hi := intervalIntegrable_rpow_abs_sub_one_sixth hp
  have hmem : (1 / 6 : ℝ) ∈ uIcc 0 (1 / 2) := by rw [uIcc_of_le (by norm_num)]; norm_num
  have h1 : IntervalIntegrable (fun t : ℝ ↦ |t - 1 / 6| ^ p) volume 0 (1 / 6) :=
    hi.mono_set (uIcc_subset_uIcc left_mem_uIcc hmem)
  have h2 : IntervalIntegrable (fun t : ℝ ↦ |t - 1 / 6| ^ p) volume (1 / 6) (1 / 2) :=
    hi.mono_set (uIcc_subset_uIcc hmem right_mem_uIcc)
  have hI1 : ∫ t in (0 : ℝ)..(1 / 6), |t - 1 / 6| ^ p = (1 / 6 : ℝ) ^ (p + 1) / (p + 1) := by
    rw [intervalIntegral.integral_congr (g := fun t : ℝ ↦ (1 / 6 - t) ^ p) fun t ht ↦ by
        rw [uIcc_of_le (by norm_num)] at ht; rw [abs_of_nonpos (by linarith [ht.2]), neg_sub],
      intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ p) (1 / 6)]
    norm_num; rw [integral_rpow (Or.inl hp), Real.zero_rpow hp1.ne', sub_zero]
  have hI2 : ∫ t in (1 / 6 : ℝ)..(1 / 2), |t - 1 / 6| ^ p = (1 / 3 : ℝ) ^ (p + 1) / (p + 1) := by
    rw [intervalIntegral.integral_congr (g := fun t : ℝ ↦ (t - 1 / 6) ^ p) fun t ht ↦ by
        rw [uIcc_of_le (by norm_num)] at ht; rw [abs_of_nonneg (by linarith [ht.1])],
      intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ p) (1 / 6)]
    norm_num; rw [integral_rpow (Or.inl hp), Real.zero_rpow hp1.ne', sub_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, hI1, hI2,
    Real.div_rpow zero_le_one (by norm_num), Real.one_rpow,
    show (1 / 3 : ℝ) = 2 / 6 by norm_num, Real.div_rpow (by norm_num) (by norm_num)]
  have h6 : (6 : ℝ) ^ (p + 1) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  field_simp [h6, hp1.ne']

/-- Closed-form $L^p$ moment ($p > -1$) on $[1/2, 1]$: $(1 + 2^{p + 1}) / (6^{p + 1} (p + 1))$. -/
theorem integral_rpow_abs_sub_five_sixths_half_one {p : ℝ} (hp : -1 < p) :
    ∫ t in (1 / 2 : ℝ)..1, |t - 5 / 6| ^ p = (1 + 2 ^ (p + 1)) / (6 ^ (p + 1) * (p + 1)) := by
  have hsub := intervalIntegral.integral_comp_sub_left (f := fun u : ℝ ↦ |u - 1 / 6| ^ p)
    (a := (1 / 2 : ℝ)) (b := 1) 1
  rw [show (fun t : ℝ ↦ |1 - t - 1 / 6| ^ p) = fun t ↦ |t - 5 / 6| ^ p by
    ext t; rw [show 1 - t - 1 / 6 = -(t - 5 / 6) by ring, abs_neg],
    sub_self, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hsub
  rw [hsub, integral_rpow_abs_sub_one_sixth_zero_half hp]

/-- Closed-form $L^p$ moment ($p > -1$) of `simpsonDerivKernel` on $[0, 1]$:
$\int_0^1 |K(t)|^p\,dt = \frac{1 + 2^{p + 1}}{3 \cdot 6^p (p + 1)}$. -/
theorem integral_rpow_abs_simpsonDerivKernel {p : ℝ} (hp : -1 < p) :
    ∫ t in (0 : ℝ)..1, |simpsonDerivKernel t| ^ p = (1 + 2 ^ (p + 1)) / (3 * 6 ^ p * (p + 1)) := by
  rw [integral_comp_simpsonDerivKernel (F := fun _ k ↦ |k| ^ p)
      (intervalIntegrable_rpow_abs_sub_one_sixth hp)
      (intervalIntegrable_rpow_abs_sub_five_sixths hp),
    integral_rpow_abs_sub_one_sixth_zero_half hp, integral_rpow_abs_sub_five_sixths_half_one hp,
    Real.rpow_add (by norm_num : (0 : ℝ) < 6), Real.rpow_one]
  have h6 : (6 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hp1 : p + 1 ≠ 0 := by linarith
  field_simp [h6, hp1]; ring

/-- Exact $L^1$ integral of $|t - 1/6|$ on $[0, 1/2]$: $5/72$. -/
theorem integral_abs_sub_one_sixth_zero_half : ∫ t in (0 : ℝ)..(1 / 2), |t - 1 / 6| = 5 / 72 := by
  simpa using (integral_rpow_abs_sub_one_sixth_zero_half (p := 1) (by norm_num)).trans (by norm_num)

/-- Exact $L^1$ integral of $|t - 5/6|$ on $[1/2, 1]$: $5/72$. -/
theorem integral_abs_sub_five_sixths_half_one : ∫ t in (1 / 2 : ℝ)..1, |t - 5 / 6| = 5 / 72 := by
  simpa using
    (integral_rpow_abs_sub_five_sixths_half_one (p := 1) (by norm_num)).trans (by norm_num)

/-- Exact $L^1$ norm of `simpsonDerivKernel` on $[0, 1]$: $5/36$. -/
theorem integral_abs_simpsonDerivKernel : ∫ t in (0 : ℝ)..1, |simpsonDerivKernel t| = 5 / 36 := by
  simpa using (integral_rpow_abs_simpsonDerivKernel (p := 1) (by norm_num)).trans (by norm_num)

/-- Exact linear-weighted $L^1$ moment on $[0, 1/2]$: $\int_0^{1/2} t |t - 1/6|\,dt = 29/1296$. -/
theorem integral_mul_abs_sub_one_sixth_zero_half :
    ∫ t in (0 : ℝ)..(1 / 2), t * |t - 1 / 6| = 29 / 1296 := by
  have hc : Continuous (fun t : ℝ ↦ t * |t - 1 / 6|) := by fun_prop
  have hI1 : ∫ t in (0 : ℝ)..(1 / 6), t * |t - 1 / 6| = 1 / 1296 := by
    rw [intervalIntegral.integral_congr (g := fun t : ℝ ↦ t * (1 / 6 - t)) fun t ht ↦ by
        rw [uIcc_of_le (by norm_num)] at ht; rw [abs_of_nonpos (by linarith [ht.2]), neg_sub],
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ s ^ 2 / 12 - s ^ 3 / 3)
        (fun t _ ↦ by convert ((hasDerivAt_pow 2 t).div_const 12).sub
                        ((hasDerivAt_pow 3 t).div_const 3) using 1; ring)
        ((by fun_prop : Continuous fun t : ℝ ↦ t * (1 / 6 - t)).intervalIntegrable _ _)]; norm_num
  have hI2 : ∫ t in (1 / 6 : ℝ)..(1 / 2), t * |t - 1 / 6| = 28 / 1296 := by
    rw [intervalIntegral.integral_congr (g := fun t : ℝ ↦ t * (t - 1 / 6)) fun t ht ↦ by
        rw [uIcc_of_le (by norm_num)] at ht; rw [abs_of_nonneg (by linarith [ht.1])],
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ s ^ 3 / 3 - s ^ 2 / 12)
        (fun t _ ↦ by convert ((hasDerivAt_pow 3 t).div_const 3).sub
                        ((hasDerivAt_pow 2 t).div_const 12) using 1; ring)
        ((by fun_prop : Continuous fun t : ℝ ↦ t * (t - 1 / 6)).intervalIntegrable _ _)]; norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (1 / 6)) (hc.intervalIntegrable (1 / 6) (1 / 2)), hI1, hI2]; norm_num

private lemma integral_one_sub_mul_abs (a b c : ℝ) :
    ∫ t in a..b, (1 - t) * |t - c| = (∫ t in a..b, |t - c|) - ∫ t in a..b, t * |t - c| := by
  rw [show (fun t : ℝ ↦ (1 - t) * |t - c|) = fun t ↦ |t - c| - t * |t - c| by ext t; ring,
    intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable a b)
      ((by fun_prop : Continuous _).intervalIntegrable a b)]

/-- Exact complementary-weighted $L^1$ moment on $[0, 1/2]$: $61/1296$. -/
theorem integral_one_sub_mul_abs_sub_one_sixth_zero_half :
    ∫ t in (0 : ℝ)..(1 / 2), (1 - t) * |t - 1 / 6| = 61 / 1296 := by
  rw [integral_one_sub_mul_abs, integral_abs_sub_one_sixth_zero_half,
    integral_mul_abs_sub_one_sixth_zero_half]; norm_num

/-- Exact linear-weighted $L^1$ moment on $[1/2, 1]$: $\int_{1/2}^1 t |t - 5/6|\,dt = 61/1296$. -/
theorem integral_mul_abs_sub_five_sixths_half_one :
    ∫ t in (1 / 2 : ℝ)..1, t * |t - 5 / 6| = 61 / 1296 := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (f := fun u : ℝ ↦ (1 - u) * |u - 1 / 6|) (a := (1 / 2 : ℝ)) (b := 1) 1
  rw [show (fun t : ℝ ↦ (1 - (1 - t)) * |1 - t - 1 / 6|) = fun t ↦ t * |t - 5 / 6| by
    ext t; rw [sub_sub_cancel, show 1 - t - 1 / 6 = -(t - 5 / 6) by ring, abs_neg],
    sub_self, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hsub
  rw [hsub, integral_one_sub_mul_abs_sub_one_sixth_zero_half]

/-- Exact complementary-weighted $L^1$ moment on $[1/2, 1]$: $29/1296$. -/
theorem integral_one_sub_mul_abs_sub_five_sixths_half_one :
    ∫ t in (1 / 2 : ℝ)..1, (1 - t) * |t - 5 / 6| = 29 / 1296 := by
  rw [integral_one_sub_mul_abs, integral_abs_sub_five_sixths_half_one,
    integral_mul_abs_sub_five_sixths_half_one]; norm_num

end Quadrature
