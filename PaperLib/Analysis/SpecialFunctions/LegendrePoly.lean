module

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import PaperLib.Analysis.Approximation.LegendreProjection
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Analytic Bounds, Energy Inequality, and Critical $\ell^{-4}$ Series for Legendre Polynomials

Builds on the canonical real Legendre polynomials `Polynomial.legendre` ($P_\ell \in \mathbb{R}[X]$)
from `PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre` and the uniform bound
`Polynomial.abs_legendre_eval_le_one` and derivative recurrence
`Polynomial.derivative_legendre_succ_two_sub` from
`PaperLib.Analysis.Approximation.LegendreProjection` to establish pointwise real-variable
calculus identities, the Sturm--Liouville energy bound on $[-1, 1]$, strict interior and
higher-derivative bounds, trigonometric small-angle bounds for $1 - P_\ell(\cos \theta)$, and
two-sided $\Theta(\theta^2 |\ln \theta|)$ asymptotics for critical $\ell^{-4}$ Legendre series.

## Main declarations

* `Polynomial.deriv_legendre_eval_eq`, `Polynomial.deriv_deriv_legendre_eval_eq`,
  `Polynomial.legendre_eval_ode`, `Polynomial.deriv_legendreEnergy`,
  `Polynomial.legendreEnergy_le`: identification of analytic `deriv` with algebraic polynomial
  `derivative`, pointwise Legendre differential equation, and Sturm--Liouville energy inequality on
  $[-1, 1]$.
* `Polynomial.abs_legendre_eval_lt_one`, `Polynomial.abs_deriv_legendre_eval_le`,
  `Polynomial.abs_secondDeriv_legendre_eval_le`: strict interior bound $|P_\ell(t)| < 1$ on
  $(-1, 1)$, first-derivative bound $|P_\ell'(t)| \le \ell(\ell + 1)/2$, and second-derivative
  bound $|P_\ell''(t)| \le \ell^4$ on $[-1, 1]$.
* `Polynomial.one_sub_legendre_cos_nonneg`, `Polynomial.one_sub_legendre_cos_pos`,
  `Polynomial.one_sub_legendre_cos_le`, `Polynomial.one_sub_legendre_cos_ge`: trigonometric
  nonnegativity, strict positivity on $(0, \pi)$, and two-sided quadratic small-angle bounds for
  $1 - P_\ell(\cos \theta)$.
* `Polynomial.summable_legendre_crit_series`, `Polynomial.exists_legendre_crit_series_asymp`,
  `Polynomial.exists_legendre_crit_series_asymp_unit`: summability, critical
  $\Theta(\theta^2 |\ln \theta|)$ asymptotic bounds, and unit-weight non-vacuity witness for
  $\ell^{-4}$ Legendre series.
-/

public section

noncomputable section

open Filter Set Topology

namespace Polynomial

private lemma nat_two_step_induction {P : ℕ → Prop} (h0 : P 0) (h1 : P 1)
    (hstep : ∀ n : ℕ, P n → P (n + 1) → P (n + 2)) : ∀ n : ℕ, P n := by
  have hpair : ∀ n : ℕ, P n ∧ P (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih => exact ⟨ih.2, hstep n ih.1 ih.2⟩
  exact fun n ↦ (hpair n).1

/-! ### Analytic derivatives, Legendre ODE, and Sturm--Liouville energy bound -/

/-- Analytic first derivative of `t ↦ (legendre ℓ).eval t` equals evaluation of the formal
polynomial derivative `derivative (legendre ℓ)`. -/
theorem deriv_legendre_eval_eq (ℓ : ℕ) (t : ℝ) :
    deriv (fun s : ℝ ↦ (legendre ℓ).eval s) t = (derivative (legendre ℓ)).eval t :=
  ((legendre ℓ).hasDerivAt t).deriv

/-- Analytic second derivative of `t ↦ (legendre ℓ).eval t` equals evaluation of
`derivative^[2] (legendre ℓ)`. -/
theorem deriv_deriv_legendre_eval_eq (ℓ : ℕ) (t : ℝ) :
    deriv (deriv (fun s : ℝ ↦ (legendre ℓ).eval s)) t =
      (derivative^[2] (legendre ℓ)).eval t := by
  have hfn : deriv (fun s : ℝ ↦ (legendre ℓ).eval s) =
      fun s : ℝ ↦ (derivative (legendre ℓ)).eval s :=
    _root_.funext (deriv_legendre_eval_eq ℓ)
  rw [hfn, ((derivative (legendre ℓ)).hasDerivAt t).deriv, Function.iterate_succ_apply',
    Function.iterate_one]

private lemma differentiable_deriv_legendre_eval (ℓ : ℕ) :
    Differentiable ℝ (deriv (fun s : ℝ ↦ (legendre ℓ).eval s)) := by
  have hfn : deriv (fun s : ℝ ↦ (legendre ℓ).eval s) =
      fun s : ℝ ↦ (derivative (legendre ℓ)).eval s :=
    _root_.funext (deriv_legendre_eval_eq ℓ)
  rw [hfn]
  exact (derivative (legendre ℓ)).differentiable

/-- Pointwise Legendre differential equation for analytic derivatives of `Polynomial.legendre`:
$(1 - t^2) P_\ell''(t) - 2 t P_\ell'(t) + \ell(\ell + 1) P_\ell(t) = 0$. -/
theorem legendre_eval_ode (ℓ : ℕ) (t : ℝ) :
    (1 - t ^ 2) * deriv (deriv (fun s : ℝ ↦ (legendre ℓ).eval s)) t -
      2 * t * deriv (fun s : ℝ ↦ (legendre ℓ).eval s) t +
      (ℓ : ℝ) * ((ℓ : ℝ) + 1) * (legendre ℓ).eval t = 0 := by
  rw [deriv_deriv_legendre_eval_eq, deriv_legendre_eval_eq]
  have hode := iterate_derivative_legendre_eval_ode ℓ 0 t
  simp only [Nat.cast_zero, zero_add, add_zero, sub_zero, mul_one,
    Function.iterate_zero, Function.iterate_one, id_eq] at hode
  exact hode

/-- Derivative identity for the Legendre energy functional
$E_\ell(t) = (1 - t^2)(P_\ell'(t))^2 + \ell(\ell + 1) P_\ell(t)^2$:
$E_\ell'(t) = 2 t (P_\ell'(t))^2$. -/
theorem deriv_legendreEnergy (ℓ : ℕ) (t : ℝ) :
    deriv (fun s : ℝ ↦ (1 - s ^ 2) * deriv (fun u : ℝ ↦ (legendre ℓ).eval u) s ^ 2 +
      (ℓ : ℝ) * ((ℓ : ℝ) + 1) * (legendre ℓ).eval s ^ 2) t =
      2 * t * deriv (fun u : ℝ ↦ (legendre ℓ).eval u) t ^ 2 := by
  have hdP : HasDerivAt (fun s : ℝ ↦ (legendre ℓ).eval s)
      (deriv (fun u : ℝ ↦ (legendre ℓ).eval u) t) t := by
    rw [deriv_legendre_eval_eq]
    exact (legendre ℓ).hasDerivAt t
  have hdP' : HasDerivAt (deriv (fun u : ℝ ↦ (legendre ℓ).eval u))
      (deriv (deriv (fun u : ℝ ↦ (legendre ℓ).eval u)) t) t :=
    (differentiable_deriv_legendre_eval ℓ t).hasDerivAt
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t := by
    convert (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t) using 1
    ring
  have h2 : HasDerivAt (fun s : ℝ ↦ deriv (fun u : ℝ ↦ (legendre ℓ).eval u) s ^ 2)
      (2 * deriv (fun u : ℝ ↦ (legendre ℓ).eval u) t *
        deriv (deriv (fun u : ℝ ↦ (legendre ℓ).eval u)) t) t := by
    convert hdP'.fun_mul hdP' using 1
    · ext s; ring
    · ring
  have h3 : HasDerivAt
      (fun s : ℝ ↦ (ℓ : ℝ) * ((ℓ : ℝ) + 1) * (legendre ℓ).eval s ^ 2)
      ((ℓ : ℝ) * ((ℓ : ℝ) + 1) *
        (2 * (legendre ℓ).eval t * deriv (fun u : ℝ ↦ (legendre ℓ).eval u) t)) t := by
    have hsq : HasDerivAt (fun s : ℝ ↦ (legendre ℓ).eval s ^ 2)
        (2 * (legendre ℓ).eval t * deriv (fun u : ℝ ↦ (legendre ℓ).eval u) t) t := by
      convert hdP.fun_mul hdP using 1
      · ext s; ring
      · ring
    exact hsq.const_mul ((ℓ : ℝ) * ((ℓ : ℝ) + 1))
  rw [((h1.fun_mul h2).fun_add h3).deriv]
  have hode := legendre_eval_ode ℓ t
  linear_combination 2 * deriv (fun u : ℝ ↦ (legendre ℓ).eval u) t * hode

/-- Energy bound on $[-1, 1]$: for every $\ell \in \mathbb{N}$ and $t \in [-1, 1]$,
$(1 - t^2)(P_\ell'(t))^2 + \ell(\ell + 1) P_\ell(t)^2 \le \ell(\ell + 1)$. -/
theorem legendreEnergy_le {ℓ : ℕ} {t : ℝ} (ht : t ∈ Icc (-1) 1) :
    (1 - t ^ 2) * deriv (fun s : ℝ ↦ (legendre ℓ).eval s) t ^ 2 +
      (ℓ : ℝ) * ((ℓ : ℝ) + 1) * (legendre ℓ).eval t ^ 2 ≤
      (ℓ : ℝ) * ((ℓ : ℝ) + 1) := by
  set E : ℝ → ℝ := fun s : ℝ ↦
    (1 - s ^ 2) * deriv (fun u : ℝ ↦ (legendre ℓ).eval u) s ^ 2 +
      (ℓ : ℝ) * ((ℓ : ℝ) + 1) * (legendre ℓ).eval s ^ 2
  have hEdiff : Differentiable ℝ E := by
    have h1 : Differentiable ℝ (fun s : ℝ ↦ (1 : ℝ) - s ^ 2) :=
      (differentiable_const 1).sub (differentiable_id.pow 2)
    have h2 : Differentiable ℝ (fun s : ℝ ↦ deriv (fun u : ℝ ↦ (legendre ℓ).eval u) s ^ 2) :=
      (differentiable_deriv_legendre_eval ℓ).pow 2
    have h3 : Differentiable ℝ
        (fun s : ℝ ↦ (ℓ : ℝ) * ((ℓ : ℝ) + 1) * (legendre ℓ).eval s ^ 2) :=
      ((legendre ℓ).differentiable.pow 2).const_mul _
    exact (h1.mul h2).add h3
  rcases le_total 0 t with ht0 | ht0
  · have hmono : MonotoneOn E (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hEdiff.continuous.continuousOn
        hEdiff.differentiableOn fun s hs ↦ ?_
      rw [interior_Ici] at hs
      rw [deriv_legendreEnergy]
      exact mul_nonneg (mul_nonneg zero_le_two (mem_Ioi.mp hs).le) (sq_nonneg _)
    have hle := hmono (mem_Ici.mpr ht0) (mem_Ici.mpr zero_le_one) ht.2
    have hE1 : E 1 = (ℓ : ℝ) * ((ℓ : ℝ) + 1) := by
      simp only [E, legendre_eval_one]
      ring
    linarith
  · have hanti : AntitoneOn E (Iic 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic 0) hEdiff.continuous.continuousOn
        hEdiff.differentiableOn fun s hs ↦ ?_
      rw [interior_Iic] at hs
      rw [deriv_legendreEnergy]
      have hs0 : s ≤ 0 := (mem_Iio.mp hs).le
      nlinarith [sq_nonneg (deriv (fun u : ℝ ↦ (legendre ℓ).eval u) s)]
    have hle := hanti (mem_Iic.mpr (by norm_num)) (mem_Iic.mpr ht0) ht.1
    have hEneg1 : E (-1) = (ℓ : ℝ) * ((ℓ : ℝ) + 1) := by
      simp only [E, legendre_eval_neg_one]
      have hsq : ((-1 : ℝ) ^ ℓ) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [hsq]
      ring
    linarith

/-! ### Strict interior and derivative bounds on `[-1, 1]` -/

/-- Strict interior bound $|P_\ell(t)| < 1$ for every $\ell \ge 1$ and $t \in (-1, 1)$. -/
theorem abs_legendre_eval_lt_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {t : ℝ} (ht : t ∈ Ioo (-1) 1) :
    |(legendre ℓ).eval t| < 1 := by
  have hle : |(legendre ℓ).eval t| ≤ 1 := abs_legendre_eval_le_one ℓ ⟨ht.1.le, ht.2.le⟩
  refine lt_of_le_of_ne hle fun habs ↦ ?_
  have hsq_t : (legendre ℓ).eval t ^ 2 = 1 := by
    rw [← sq_abs, habs, one_pow]
  set s : ℝ := |t|
  have hs0 : 0 ≤ s := abs_nonneg t
  have hs1 : s < 1 := abs_lt.mpr ht
  have hsq_s : (legendre ℓ).eval s ^ 2 = 1 := by
    rcases le_total 0 t with ht0 | ht0
    · simp only [s, abs_of_nonneg ht0, hsq_t]
    · simp only [s, abs_of_nonpos ht0, legendre_eval_neg]
      calc ((-1 : ℝ) ^ ℓ * (legendre ℓ).eval t) ^ 2
          = ((-1 : ℝ) ^ ℓ) ^ 2 * (legendre ℓ).eval t ^ 2 := by ring
        _ = 1 := by
          have : ((-1 : ℝ) ^ ℓ) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [this, hsq_t, mul_one]
  set E : ℝ → ℝ := fun u : ℝ ↦
    (1 - u ^ 2) * deriv (fun x : ℝ ↦ (legendre ℓ).eval x) u ^ 2 +
      (ℓ : ℝ) * ((ℓ : ℝ) + 1) * (legendre ℓ).eval u ^ 2
  have hEdiff : Differentiable ℝ E := by
    have h1 : Differentiable ℝ (fun u : ℝ ↦ (1 : ℝ) - u ^ 2) :=
      (differentiable_const 1).sub (differentiable_id.pow 2)
    have h2 : Differentiable ℝ (fun u : ℝ ↦ deriv (fun x : ℝ ↦ (legendre ℓ).eval x) u ^ 2) :=
      (differentiable_deriv_legendre_eval ℓ).pow 2
    have h3 : Differentiable ℝ
        (fun u : ℝ ↦ (ℓ : ℝ) * ((ℓ : ℝ) + 1) * (legendre ℓ).eval u ^ 2) :=
      ((legendre ℓ).differentiable.pow 2).const_mul _
    exact (h1.mul h2).add h3
  have hEmono : MonotoneOn E (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hEdiff.continuous.continuousOn
      hEdiff.differentiableOn fun u hu ↦ ?_
    rw [interior_Ici] at hu
    rw [deriv_legendreEnergy]
    exact mul_nonneg (mul_nonneg zero_le_two (mem_Ioi.mp hu).le) (sq_nonneg _)
  have hEs_ge : (ℓ : ℝ) * ((ℓ : ℝ) + 1) ≤ E s := by
    have h1ms : 0 ≤ 1 - s ^ 2 := by nlinarith
    have hterm1 : 0 ≤ (1 - s ^ 2) * deriv (fun x : ℝ ↦ (legendre ℓ).eval x) s ^ 2 :=
      mul_nonneg h1ms (sq_nonneg _)
    simp only [E, hsq_s, mul_one]
    linarith
  have hE1 : E 1 = (ℓ : ℝ) * ((ℓ : ℝ) + 1) := by
    simp only [E, legendre_eval_one]
    ring
  have hEconst : ∀ u ∈ Icc s 1, E u = (ℓ : ℝ) * ((ℓ : ℝ) + 1) := by
    intro u hu
    have hle1 : E u ≤ E 1 := hEmono (mem_Ici.mpr (hs0.trans hu.1)) (mem_Ici.mpr zero_le_one) hu.2
    have hge1 : E s ≤ E u := hEmono (mem_Ici.mpr hs0) (mem_Ici.mpr (hs0.trans hu.1)) hu.1
    linarith
  have hP'zero : ∀ u ∈ Ioo s 1, deriv (fun x : ℝ ↦ (legendre ℓ).eval x) u = 0 := by
    intro u hu
    have hu_pos : 0 < u := lt_of_le_of_lt hs0 hu.1
    have hcongr : E =ᶠ[𝓝 u] fun _ : ℝ ↦ (ℓ : ℝ) * ((ℓ : ℝ) + 1) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) fun x hx ↦
        hEconst x ⟨hx.1.le, hx.2.le⟩
    have hderiv0 : deriv E u = 0 := by
      rw [hcongr.deriv_eq, deriv_const']
    rw [deriv_legendreEnergy] at hderiv0
    have hsq0 : deriv (fun x : ℝ ↦ (legendre ℓ).eval x) u ^ 2 = 0 :=
      (mul_eq_zero.mp hderiv0).resolve_left (mul_ne_zero two_ne_zero hu_pos.ne')
    exact sq_eq_zero_iff.mp hsq0
  set m : ℝ := (s + 1) / 2
  have hm_mem : m ∈ Ioo s 1 := by
    simp only [m]
    exact ⟨by linarith, by linarith⟩
  have hP''m : deriv (deriv (fun x : ℝ ↦ (legendre ℓ).eval x)) m = 0 := by
    have hcongr : deriv (fun x : ℝ ↦ (legendre ℓ).eval x) =ᶠ[𝓝 m] fun _ : ℝ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hm_mem.1 hm_mem.2) hP'zero
    rw [hcongr.deriv_eq, deriv_const']
  have hc_pos : (0 : ℝ) < (ℓ : ℝ) * ((ℓ : ℝ) + 1) := by
    have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    positivity
  have hPm_sq : (legendre ℓ).eval m ^ 2 = 1 := by
    have hEm := hEconst m ⟨hm_mem.1.le, hm_mem.2.le⟩
    simp only [E, hP'zero m hm_mem, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_add] at hEm
    exact mul_left_cancel₀ hc_pos.ne' (by linarith)
  have hode := legendre_eval_ode ℓ m
  rw [hP''m, hP'zero m hm_mem] at hode
  simp only [mul_zero, sub_self, zero_add] at hode
  have hPm_zero : (legendre ℓ).eval m = 0 := (mul_eq_zero.mp hode).resolve_left hc_pos.ne'
  rw [hPm_zero] at hPm_sq
  norm_num at hPm_sq

/-- First-derivative bound $|P_\ell'(t)| \le \ell(\ell + 1) / 2$ on $[-1, 1]$. -/
theorem abs_deriv_legendre_eval_le {ℓ : ℕ} {t : ℝ} (ht : t ∈ Icc (-1) 1) :
    |deriv (fun s : ℝ ↦ (legendre ℓ).eval s) t| ≤ (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2 := by
  rw [deriv_legendre_eval_eq]
  induction ℓ using nat_two_step_induction with
  | h0 =>
      simp [legendre_zero]
  | h1 =>
      simp [legendre_one]
  | hstep n ihn ihn1 =>
      have hrec := congr_arg (eval t) (derivative_legendre_succ_two_sub n)
      simp only [eval_sub, eval_mul, eval_C] at hrec
      have hP : |(legendre (n + 1)).eval t| ≤ 1 := abs_legendre_eval_le_one (n + 1) ht
      have htri : |(derivative (legendre (n + 2))).eval t| ≤
          |(derivative (legendre n)).eval t| +
            (2 * (n : ℝ) + 3) * |(legendre (n + 1)).eval t| := by
        calc |(derivative (legendre (n + 2))).eval t|
            = |(derivative (legendre n)).eval t +
                (2 * (n : ℝ) + 3) * (legendre (n + 1)).eval t| := by
                congr 1; linarith
          _ ≤ |(derivative (legendre n)).eval t| +
                |(2 * (n : ℝ) + 3) * (legendre (n + 1)).eval t| := abs_add_le _ _
          _ = |(derivative (legendre n)).eval t| +
                (2 * (n : ℝ) + 3) * |(legendre (n + 1)).eval t| := by
                rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 3)]
      have hpos : (0 : ℝ) ≤ 2 * (n : ℝ) + 3 := by positivity
      push_cast
      nlinarith

private lemma abs_secondDeriv_legendre_eval_le_quarter {ℓ : ℕ} {t : ℝ} (ht : t ∈ Icc (-1) 1) :
    |deriv (deriv (fun s : ℝ ↦ (legendre ℓ).eval s)) t| ≤ (ℓ : ℝ) ^ 4 / 4 := by
  rw [deriv_deriv_legendre_eval_eq]
  induction ℓ using nat_two_step_induction with
  | h0 =>
      simp [legendre_zero]
  | h1 =>
      simp [legendre_one]
  | hstep n ihn ihn1 =>
      have hdiff := congr_arg (eval t) (congr_arg derivative (derivative_legendre_succ_two_sub n))
      simp only [derivative_sub, derivative_C_mul, eval_sub, eval_mul, eval_C] at hdiff
      have hrec2 : (derivative^[2] (legendre (n + 2))).eval t -
          (derivative^[2] (legendre n)).eval t =
          (2 * (n : ℝ) + 3) * (derivative (legendre (n + 1))).eval t := by
        rw [Function.iterate_succ_apply' derivative 1, Function.iterate_one]
        exact hdiff
      have hd1 : |(derivative (legendre (n + 1))).eval t| ≤
          ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) / 2 := by
        rw [← deriv_legendre_eval_eq]
        exact abs_deriv_legendre_eval_le ht
      have htri : |(derivative^[2] (legendre (n + 2))).eval t| ≤
          |(derivative^[2] (legendre n)).eval t| +
            (2 * (n : ℝ) + 3) * |(derivative (legendre (n + 1))).eval t| := by
        calc |(derivative^[2] (legendre (n + 2))).eval t|
            = |(derivative^[2] (legendre n)).eval t +
                (2 * (n : ℝ) + 3) * (derivative (legendre (n + 1))).eval t| := by
                congr 1; linarith
          _ ≤ |(derivative^[2] (legendre n)).eval t| +
                |(2 * (n : ℝ) + 3) * (derivative (legendre (n + 1))).eval t| := abs_add_le _ _
          _ = |(derivative^[2] (legendre n)).eval t| +
                (2 * (n : ℝ) + 3) * |(derivative (legendre (n + 1))).eval t| := by
                rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 3)]
      have hpos : (0 : ℝ) ≤ 2 * (n : ℝ) + 3 := by positivity
      have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      push_cast at hd1 ⊢
      nlinarith [sq_nonneg (n : ℝ), sq_nonneg ((n : ℝ) ^ 2)]

/-- Second-derivative bound $|P_\ell''(t)| \le \ell^4$ on $[-1, 1]$. -/
theorem abs_secondDeriv_legendre_eval_le {ℓ : ℕ} {t : ℝ} (ht : t ∈ Icc (-1) 1) :
    |deriv (deriv (fun s : ℝ ↦ (legendre ℓ).eval s)) t| ≤ (ℓ : ℝ) ^ 4 := by
  have hq := abs_secondDeriv_legendre_eval_le_quarter (ℓ := ℓ) ht
  have hnonneg : (0 : ℝ) ≤ (ℓ : ℝ) ^ 4 := by positivity
  linarith

/-! ### Trigonometric and small-angle bounds -/

private lemma sin_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have hdiff : Differentiable ℝ (fun s : ℝ ↦ s - Real.sin s) :=
    differentiable_id.sub Real.differentiable_sin
  have hmono : MonotoneOn (fun s : ℝ ↦ s - Real.sin s) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun s _ ↦ ?_
    have hd : HasDerivAt (fun u : ℝ ↦ u - Real.sin u) (1 - Real.cos s) s :=
      (hasDerivAt_id s).fun_sub (Real.hasDerivAt_sin s)
    rw [hd.deriv]
    linarith [Real.cos_le_one s]
  have hle := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  dsimp only at hle
  rw [Real.sin_zero] at hle
  linarith

private lemma one_sub_half_sq_le_cos_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hdiff : Differentiable ℝ (fun s : ℝ ↦ Real.cos s - (1 - s ^ 2 / 2)) :=
    Real.differentiable_cos.sub
      ((differentiable_const 1).sub ((differentiable_id.pow 2).div_const 2))
  have hmono : MonotoneOn (fun s : ℝ ↦ Real.cos s - (1 - s ^ 2 / 2)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun s hs ↦ ?_
    rw [interior_Ici] at hs
    have hd : HasDerivAt (fun u : ℝ ↦ Real.cos u - (1 - u ^ 2 / 2)) (-Real.sin s + s) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2 / 2) (-s) s := by
        convert (hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 s).div_const 2) using 1
        ring
      convert (Real.hasDerivAt_cos s).fun_sub h1 using 1
      ring
    rw [hd.deriv]
    linarith [sin_le_self_of_nonneg (mem_Ioi.mp hs).le]
  have hle := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  dsimp only at hle
  rw [Real.cos_zero] at hle
  linarith

private lemma one_sub_cos_le_half_sq (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  rcases le_total 0 θ with hθ | hθ
  · linarith [one_sub_half_sq_le_cos_of_nonneg hθ]
  · have h := one_sub_half_sq_le_cos_of_nonneg (neg_nonneg.mpr hθ)
    rw [Real.cos_neg] at h
    linarith

private lemma self_sub_cube_div_six_le_sin_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  have hdiff : Differentiable ℝ (fun s : ℝ ↦ Real.sin s - (s - s ^ 3 / 6)) :=
    Real.differentiable_sin.sub (differentiable_id.sub ((differentiable_id.pow 3).div_const 6))
  have hmono : MonotoneOn (fun s : ℝ ↦ Real.sin s - (s - s ^ 3 / 6)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun s hs ↦ ?_
    rw [interior_Ici] at hs
    have hd : HasDerivAt (fun u : ℝ ↦ Real.sin u - (u - u ^ 3 / 6))
        (Real.cos s - (1 - s ^ 2 / 2)) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ u - u ^ 3 / 6) (1 - s ^ 2 / 2) s := by
        convert (hasDerivAt_id s).fun_sub ((hasDerivAt_pow 3 s).div_const 6) using 1
        · norm_num
        · ring
      exact (Real.hasDerivAt_sin s).fun_sub h1
    rw [hd.deriv]
    linarith [one_sub_half_sq_le_cos_of_nonneg (mem_Ioi.mp hs).le]
  have hle := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  dsimp only at hle
  rw [Real.sin_zero] at hle
  linarith

private lemma cos_le_taylor4_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hdiff : Differentiable ℝ (fun s : ℝ ↦ (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s) :=
    (((differentiable_const 1).sub ((differentiable_id.pow 2).div_const 2)).add
      ((differentiable_id.pow 4).div_const 24)).sub Real.differentiable_cos
  have hmono : MonotoneOn (fun s : ℝ ↦ (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun s hs ↦ ?_
    rw [interior_Ici] at hs
    have hd : HasDerivAt (fun u : ℝ ↦ (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u)
        (Real.sin s - (s - s ^ 3 / 6)) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2 / 2 + u ^ 4 / 24) (-s + s ^ 3 / 6) s := by
        convert ((hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 s).div_const 2)).fun_add
          ((hasDerivAt_pow 4 s).div_const 24) using 1
        norm_num; ring
      convert h1.fun_sub (Real.hasDerivAt_cos s) using 1
      ring
    rw [hd.deriv]
    linarith [self_sub_cube_div_six_le_sin_of_nonneg (mem_Ioi.mp hs).le]
  have hle := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  dsimp only at hle
  rw [Real.cos_zero] at hle
  linarith

private lemma quarter_sq_le_one_sub_cos {θ : ℝ} (hθ : |θ| ≤ 1) :
    θ ^ 2 / 4 ≤ 1 - Real.cos θ := by
  have hcos : Real.cos |θ| ≤ 1 - |θ| ^ 2 / 2 + |θ| ^ 4 / 24 :=
    cos_le_taylor4_of_nonneg (abs_nonneg θ)
  have hcos_abs : Real.cos |θ| = Real.cos θ := by
    rcases le_total 0 θ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.cos_neg]
  have h4 : |θ| ^ 4 / 24 ≤ θ ^ 2 / 24 := by
    have hsq1 : |θ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg θ]
    have hpow4 : |θ| ^ 4 ≤ θ ^ 2 := by
      calc |θ| ^ 4 = |θ| ^ 2 * |θ| ^ 2 := by ring
        _ ≤ |θ| ^ 2 * 1 := mul_le_mul_of_nonneg_left hsq1 (sq_nonneg _)
        _ = θ ^ 2 := by rw [mul_one, sq_abs]
    linarith
  rw [hcos_abs, sq_abs] at hcos
  linarith [sq_nonneg θ]

private lemma deriv_legendre_eval_one (ℓ : ℕ) :
    deriv (fun s : ℝ ↦ (legendre ℓ).eval s) 1 = (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2 := by
  have hode := legendre_eval_ode ℓ 1
  simp only [one_pow, sub_self, zero_mul, zero_sub, mul_one, legendre_eval_one] at hode
  linarith

private lemma one_sub_legendre_eval_le {ℓ : ℕ} {t : ℝ} (ht : t ∈ Icc (-1) 1) :
    1 - (legendre ℓ).eval t ≤ (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2 * (1 - t) := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [legendre_eval_one]
    simp
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ (legendre ℓ).eval s)
      (deriv (fun s : ℝ ↦ (legendre ℓ).eval s)) hlt
      (legendre ℓ).differentiable.continuous.continuousOn
      (fun x _ ↦ by
        rw [deriv_legendre_eval_eq]
        exact (legendre ℓ).hasDerivAt x)
    have hξ_mem : ξ ∈ Icc (-1) 1 := ⟨by linarith [ht.1, hξ.1], hξ.2.le⟩
    have hd : deriv (fun s : ℝ ↦ (legendre ℓ).eval s) ξ ≤ (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2 :=
      le_trans (le_abs_self _) (abs_deriv_legendre_eval_le hξ_mem)
    have h1mt : 0 ≤ 1 - t := by linarith
    have hdiff : 1 - (legendre ℓ).eval t =
        deriv (fun s : ℝ ↦ (legendre ℓ).eval s) ξ * (1 - t) := by
      have hne : (1 - t) ≠ 0 := by linarith
      rw [legendre_eval_one] at hslope
      exact (div_eq_iff hne).mp hslope.symm
    rw [hdiff]
    exact mul_le_mul_of_nonneg_right hd h1mt

private lemma one_sub_legendre_eval_ge {ℓ : ℕ} {t : ℝ} (ht : t ∈ Icc (-1) 1) :
    (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2 * (1 - t) - (ℓ : ℝ) ^ 4 / 8 * (1 - t) ^ 2 ≤
      1 - (legendre ℓ).eval t := by
  set c1 : ℝ := (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2
  set c2 : ℝ := (ℓ : ℝ) ^ 4 / 8
  set g : ℝ → ℝ := fun s : ℝ ↦ 1 - (legendre ℓ).eval s - c1 * (1 - s) + c2 * (1 - s) ^ 2
  have hgdiff : Differentiable ℝ g := by
    have h1 : Differentiable ℝ (fun s : ℝ ↦ 1 - (legendre ℓ).eval s) :=
      (differentiable_const 1).sub (legendre ℓ).differentiable
    have h2 : Differentiable ℝ (fun s : ℝ ↦ c1 * (1 - s)) :=
      ((differentiable_const 1).sub differentiable_id).const_mul c1
    have h3 : Differentiable ℝ (fun s : ℝ ↦ c2 * (1 - s) ^ 2) :=
      (((differentiable_const 1).sub differentiable_id).pow 2).const_mul c2
    exact (h1.sub h2).add h3
  have hg_anti : AntitoneOn g (Icc t 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t 1) hgdiff.continuous.continuousOn
      hgdiff.differentiableOn fun s hs ↦ ?_
    rw [interior_Icc] at hs
    have hd1 : HasDerivAt (fun u : ℝ ↦ 1 - (legendre ℓ).eval u)
        (-deriv (fun u : ℝ ↦ (legendre ℓ).eval u) s) s := by
      have hP : HasDerivAt (fun u : ℝ ↦ (legendre ℓ).eval u)
          (deriv (fun u : ℝ ↦ (legendre ℓ).eval u) s) s := by
        rw [deriv_legendre_eval_eq]
        exact (legendre ℓ).hasDerivAt s
      simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub hP
    have hd2 : HasDerivAt (fun u : ℝ ↦ c1 * (1 - u)) (-c1) s := by
      have : HasDerivAt (fun u : ℝ ↦ (1 : ℝ) - u) (-1) s := by
        simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
      simpa using this.const_mul c1
    have hd3 : HasDerivAt (fun u : ℝ ↦ c2 * (1 - u) ^ 2) (-2 * c2 * (1 - s)) s := by
      have hsq : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ 2) (-2 * (1 - s)) s := by
        have hlin : HasDerivAt (fun u : ℝ ↦ (1 : ℝ) - u) (-1) s := by
          simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
        convert hlin.fun_mul hlin using 1
        · ext u; ring
        · ring
      convert hsq.const_mul c2 using 1
      ring
    have hg_deriv : deriv g s =
        -deriv (fun u : ℝ ↦ (legendre ℓ).eval u) s - (-c1) + -2 * c2 * (1 - s) :=
      ((hd1.fun_sub hd2).fun_add hd3).deriv
    rw [hg_deriv]
    obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope
      (deriv (fun u : ℝ ↦ (legendre ℓ).eval u))
      (deriv (deriv (fun u : ℝ ↦ (legendre ℓ).eval u))) hs.2
      (differentiable_deriv_legendre_eval ℓ).continuous.continuousOn
      (fun x _ ↦ (differentiable_deriv_legendre_eval ℓ x).hasDerivAt)
    have hη_mem : η ∈ Icc (-1) 1 := ⟨by linarith [ht.1, hs.1, hη.1], hη.2.le⟩
    have hd2_le : deriv (deriv (fun u : ℝ ↦ (legendre ℓ).eval u)) η ≤ (ℓ : ℝ) ^ 4 / 4 :=
      le_trans (le_abs_self _) (abs_secondDeriv_legendre_eval_le_quarter hη_mem)
    have h1ms : 0 ≤ 1 - s := by linarith [hs.2]
    have hdiff_P' : c1 - deriv (fun u : ℝ ↦ (legendre ℓ).eval u) s =
        deriv (deriv (fun u : ℝ ↦ (legendre ℓ).eval u)) η * (1 - s) := by
      have hne : (1 - s) ≠ 0 := by linarith [hs.2]
      rw [deriv_legendre_eval_one] at hslope
      exact (div_eq_iff hne).mp hslope.symm
    have hbound : c1 - deriv (fun u : ℝ ↦ (legendre ℓ).eval u) s ≤ (ℓ : ℝ) ^ 4 / 4 * (1 - s) := by
      rw [hdiff_P']
      exact mul_le_mul_of_nonneg_right hd2_le h1ms
    have hterm_c2 : -2 * c2 * (1 - s) = -((ℓ : ℝ) ^ 4 / 4 * (1 - s)) := by
      simp only [c2]; ring
    linarith
  have hle := hg_anti ⟨le_rfl, ht.2⟩ ⟨ht.2, le_rfl⟩ ht.2
  have hg1 : g 1 = 0 := by
    simp only [g, legendre_eval_one]
    ring
  linarith

/-- Nonnegativity $0 \le 1 - P_\ell(\cos \theta)$ for all $\ell \in \mathbb{N}$ and
$\theta \in \mathbb{R}$. -/
theorem one_sub_legendre_cos_nonneg (ℓ : ℕ) (θ : ℝ) :
    0 ≤ 1 - (legendre ℓ).eval (Real.cos θ) := by
  have hle : (legendre ℓ).eval (Real.cos θ) ≤ 1 :=
    le_trans (le_abs_self _)
      (abs_legendre_eval_le_one ℓ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)
  linarith

/-- Strict positivity $0 < 1 - P_\ell(\cos \theta)$ for $\ell \ge 1$ and $\theta \in (0, \pi)$. -/
theorem one_sub_legendre_cos_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {θ : ℝ}
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    0 < 1 - (legendre ℓ).eval (Real.cos θ) := by
  have hcos_gt : -1 < Real.cos θ := by
    rw [← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hθ0.le le_rfl hθpi
  have hcos_lt : Real.cos θ < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθpi.le hθ0
  have hlt := abs_legendre_eval_lt_one hℓ ⟨hcos_gt, hcos_lt⟩
  linarith [(abs_lt.mp hlt).2]

/-- Small-angle upper bound $1 - P_\ell(\cos \theta) \le \ell^2 \theta^2 + \ell^4 \theta^4$ for
all $\ell \in \mathbb{N}$ and $\theta \in \mathbb{R}$. -/
theorem one_sub_legendre_cos_le (ℓ : ℕ) (θ : ℝ) :
    1 - (legendre ℓ).eval (Real.cos θ) ≤ (ℓ : ℝ) ^ 2 * θ ^ 2 + (ℓ : ℝ) ^ 4 * θ ^ 4 := by
  have h1 := one_sub_legendre_eval_le (ℓ := ℓ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  have h2 := one_sub_cos_le_half_sq θ
  have hnonneg : (0 : ℝ) ≤ (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2 := by positivity
  have hstep : 1 - (legendre ℓ).eval (Real.cos θ) ≤
      (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 4 * θ ^ 2 := by
    calc 1 - (legendre ℓ).eval (Real.cos θ)
        ≤ (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2 * (1 - Real.cos θ) := h1
      _ ≤ (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2 * (θ ^ 2 / 2) := mul_le_mul_of_nonneg_left h2 hnonneg
      _ = (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 4 * θ ^ 2 := by ring
  have hcoeff : (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 4 ≤ (ℓ : ℝ) ^ 2 := by
    cases ℓ with
    | zero => simp
    | succ n =>
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        push_cast
        nlinarith
  have h4 : (0 : ℝ) ≤ (ℓ : ℝ) ^ 4 * θ ^ 4 := by positivity
  nlinarith [sq_nonneg θ]

/-- Small-angle lower bound $\frac{1}{16} \ell^2 \theta^2 \le 1 - P_\ell(\cos \theta)$ whenever
$\ell |\theta| \le 1$. -/
theorem one_sub_legendre_cos_ge {ℓ : ℕ} {θ : ℝ} (hℓθ : (ℓ : ℝ) * |θ| ≤ 1) :
    (1 / 16 : ℝ) * (ℓ : ℝ) ^ 2 * θ ^ 2 ≤ 1 - (legendre ℓ).eval (Real.cos θ) := by
  cases ℓ with
  | zero =>
      simp [legendre_zero]
  | succ n =>
      have hk_ge : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have habs_le : |θ| ≤ 1 := by
        nlinarith [abs_nonneg θ]
      have hlo_cos : θ ^ 2 / 4 ≤ 1 - Real.cos θ := quarter_sq_le_one_sub_cos habs_le
      have hhi_cos : 1 - Real.cos θ ≤ θ ^ 2 / 2 := one_sub_cos_le_half_sq θ
      have h1mt_nonneg : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
      have hsq_cos : (1 - Real.cos θ) ^ 2 ≤ θ ^ 4 / 4 := by
        calc (1 - Real.cos θ) ^ 2
            ≤ (θ ^ 2 / 2) ^ 2 := by nlinarith
          _ = θ ^ 4 / 4 := by ring
      have hP := one_sub_legendre_eval_ge (ℓ := n + 1) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
      set k : ℝ := ((n + 1 : ℕ) : ℝ)
      have hlin : k ^ 2 / 8 * θ ^ 2 ≤ k * (k + 1) / 2 * (1 - Real.cos θ) := by
        nlinarith [sq_nonneg θ]
      have hquad : k ^ 4 / 8 * (1 - Real.cos θ) ^ 2 ≤ k ^ 4 * θ ^ 4 / 32 := by
        have hk4 : 0 ≤ k ^ 4 := by positivity
        nlinarith
      have hkt_sq : k ^ 2 * θ ^ 2 ≤ 1 := by
        have hnonneg : 0 ≤ k * |θ| := mul_nonneg (by positivity) (abs_nonneg θ)
        calc k ^ 2 * θ ^ 2 = (k * |θ|) ^ 2 := by rw [mul_pow, sq_abs]
          _ ≤ 1 ^ 2 := by nlinarith
          _ = 1 := one_pow 2
      have hkt4 : k ^ 4 * θ ^ 4 ≤ k ^ 2 * θ ^ 2 := by
        calc k ^ 4 * θ ^ 4 = (k ^ 2 * θ ^ 2) * (k ^ 2 * θ ^ 2) := by ring
          _ ≤ 1 * (k ^ 2 * θ ^ 2) := mul_le_mul_of_nonneg_right hkt_sq (by positivity)
          _ = k ^ 2 * θ ^ 2 := one_mul _
      nlinarith

/-! ### Critical $\ell^{-4}$ Legendre series two-sided asymptotic bound -/

private lemma summable_nat_add_one_rpow_neg_three :
    Summable (fun ℓ : ℕ ↦ ((ℓ + 1 : ℕ) : ℝ) ^ (-3 : ℝ)) := by
  have h1 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (3 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have h2 : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-3 : ℝ)) := by
    refine h1.congr fun n ↦ ?_
    rw [Real.rpow_neg (Nat.cast_nonneg n), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  exact (summable_nat_add_iff 1).mpr h2

private lemma legendre_crit_term_nonneg {C : ℕ → ℝ} {c : ℝ} (hc : 1 ≤ c)
    (hC_lo : ∀ ℓ : ℕ, c⁻¹ * ((ℓ + 1 : ℕ) : ℝ) ^ (-4 : ℝ) ≤ C (ℓ + 1))
    (ℓ : ℕ) (θ : ℝ) :
    0 ≤ C (ℓ + 1) * ((2 * ((ℓ + 1 : ℕ) : ℝ) + 1) / (2 * Real.pi)) *
      (1 - (legendre (ℓ + 1)).eval (Real.cos θ)) := by
  have hc_pos : 0 < c := by linarith
  have hk_pos : (0 : ℝ) < ((ℓ + 1 : ℕ) : ℝ) := by positivity
  have hC_nn : 0 ≤ C (ℓ + 1) :=
    le_trans (mul_nonneg (inv_nonneg.mpr hc_pos.le) (Real.rpow_nonneg hk_pos.le _)) (hC_lo ℓ)
  have hfac_nn : 0 ≤ (2 * ((ℓ + 1 : ℕ) : ℝ) + 1) / (2 * Real.pi) := by positivity
  exact mul_nonneg (mul_nonneg hC_nn hfac_nn) (one_sub_legendre_cos_nonneg (ℓ + 1) θ)

private lemma legendre_crit_term_le_rpow {C : ℕ → ℝ} {c : ℝ} (hc : 1 ≤ c)
    (hC_hi : ∀ ℓ : ℕ, C (ℓ + 1) ≤ c * ((ℓ + 1 : ℕ) : ℝ) ^ (-4 : ℝ))
    (ℓ : ℕ) (θ : ℝ) :
    C (ℓ + 1) * ((2 * ((ℓ + 1 : ℕ) : ℝ) + 1) / (2 * Real.pi)) *
      (1 - (legendre (ℓ + 1)).eval (Real.cos θ)) ≤
      2 * c * ((ℓ + 1 : ℕ) : ℝ) ^ (-3 : ℝ) := by
  have hk_ge : (1 : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos ℓ
  set k : ℝ := ((ℓ + 1 : ℕ) : ℝ)
  have hk_pos : 0 < k := by linarith
  have hc_pos : 0 < c := by linarith
  have hC_nn : 0 ≤ c * k ^ (-4 : ℝ) := mul_nonneg hc_pos.le (Real.rpow_nonneg hk_pos.le _)
  have hfac_le : (2 * k + 1) / (2 * Real.pi) ≤ k := by
    have hpi : 2 ≤ Real.pi := Real.two_le_pi
    have hnum : 2 * k + 1 ≤ 3 * k := by linarith
    have hden : 3 ≤ 2 * Real.pi := by linarith
    calc (2 * k + 1) / (2 * Real.pi)
        ≤ (3 * k) / 3 := div_le_div₀ (by positivity) hnum (by norm_num) hden
      _ = k := by ring
  have hP_le : 1 - (legendre (ℓ + 1)).eval (Real.cos θ) ≤ 2 := by
    have habs := abs_legendre_eval_le_one (ℓ + 1) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
    linarith [neg_abs_le ((legendre (ℓ + 1)).eval (Real.cos θ))]
  have hprod1 : C (ℓ + 1) * ((2 * k + 1) / (2 * Real.pi)) ≤ c * k ^ (-3 : ℝ) := by
    calc C (ℓ + 1) * ((2 * k + 1) / (2 * Real.pi))
        ≤ (c * k ^ (-4 : ℝ)) * k :=
          mul_le_mul (hC_hi ℓ) hfac_le (by positivity) hC_nn
      _ = c * (k ^ (-4 : ℝ) * k ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = c * k ^ (-3 : ℝ) := by rw [← Real.rpow_add hk_pos]; norm_num
  have hprod1_nn : 0 ≤ c * k ^ (-3 : ℝ) := mul_nonneg hc_pos.le (Real.rpow_nonneg hk_pos.le _)
  calc C (ℓ + 1) * ((2 * k + 1) / (2 * Real.pi)) * (1 - (legendre (ℓ + 1)).eval (Real.cos θ))
      ≤ (c * k ^ (-3 : ℝ)) * 2 :=
        mul_le_mul hprod1 hP_le (one_sub_legendre_cos_nonneg (ℓ + 1) θ) hprod1_nn
    _ = 2 * c * k ^ (-3 : ℝ) := by ring

/-- Summability of the critical $\ell^{-4}$ Legendre series
$\sum_{\ell = 1}^\infty C_\ell \frac{2\ell + 1}{2\pi} (1 - P_\ell(\cos \theta))$ for all
$\theta \in \mathbb{R}$. -/
theorem summable_legendre_crit_series {C : ℕ → ℝ} {c : ℝ} (hc : 1 ≤ c)
    (hC_lo : ∀ ℓ : ℕ, c⁻¹ * ((ℓ + 1 : ℕ) : ℝ) ^ (-4 : ℝ) ≤ C (ℓ + 1))
    (hC_hi : ∀ ℓ : ℕ, C (ℓ + 1) ≤ c * ((ℓ + 1 : ℕ) : ℝ) ^ (-4 : ℝ))
    (θ : ℝ) :
    Summable (fun ℓ : ℕ ↦ C (ℓ + 1) * ((2 * ((ℓ + 1 : ℕ) : ℝ) + 1) / (2 * Real.pi)) *
      (1 - (legendre (ℓ + 1)).eval (Real.cos θ))) := by
  refine Summable.of_nonneg_of_le
    (fun ℓ ↦ legendre_crit_term_nonneg hc hC_lo ℓ θ)
    (fun ℓ ↦ legendre_crit_term_le_rpow hc hC_hi ℓ θ)
    (summable_nat_add_one_rpow_neg_three.const_smul (2 * c))

private lemma harmonic_sum_ge_log (N : ℕ) :
    Real.log ((N : ℝ) + 1) ≤ ∑ ℓ ∈ Finset.range N, (((ℓ + 1 : ℕ) : ℝ))⁻¹ := by
  induction N with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hlog : Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1) ≤ (((n + 1 : ℕ) : ℝ))⁻¹ := by
        rw [← Real.log_div hn2.ne' hn1.ne']
        have hstep := Real.log_le_sub_one_of_pos (div_pos hn2 hn1)
        have heq : ((n : ℝ) + 2) / ((n : ℝ) + 1) - 1 = (((n + 1 : ℕ) : ℝ))⁻¹ := by
          push_cast
          field_simp [hn1.ne']
          ring
        linarith
      have hcast : (((n + 1 : ℕ) : ℝ) + 1) = (n : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      linarith

private lemma harmonic_sum_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ ℓ ∈ Finset.range N, (((ℓ + 1 : ℕ) : ℝ))⁻¹ ≤ 1 + Real.log (N : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  induction m with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ]
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hlog : (((k + 1 + 1 : ℕ) : ℝ))⁻¹ ≤
          Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1) := by
        have hstep := Real.log_le_sub_one_of_pos (div_pos hk1 hk2)
        rw [Real.log_div hk1.ne' hk2.ne'] at hstep
        have heq : 1 - ((k : ℝ) + 1) / ((k : ℝ) + 2) = (((k + 1 + 1 : ℕ) : ℝ))⁻¹ := by
          push_cast
          field_simp [hk2.ne']
          ring
        linarith
      have ih' : ∑ ℓ ∈ Finset.range (k + 1), (((ℓ + 1 : ℕ) : ℝ))⁻¹ ≤
          1 + Real.log ((k : ℝ) + 1) := by
        have h0 := ih (Nat.succ_pos k)
        have hcast1 : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by push_cast; ring
        rwa [hcast1] at h0
      have hcast2 : (((k + 1 + 1 : ℕ) : ℝ)) = (k : ℝ) + 2 := by push_cast; ring
      rw [hcast2] at hlog ⊢
      linarith

private lemma tsum_nat_add_rpow_neg_three_le {N : ℕ} (hN : 3 ≤ N) :
    (∑' m : ℕ, ((N + 1 + m : ℕ) : ℝ) ^ (-3 : ℝ)) ≤ (N : ℝ) ^ (-2 : ℝ) := by
  let f : ℕ → ℝ :=
    fun m : ℕ ↦ ((N + m : ℕ) : ℝ) ^ (-2 : ℝ) - ((N + 1 + m : ℕ) : ℝ) ^ (-2 : ℝ)
  have hf_nn : ∀ m : ℕ, 0 ≤ f m := by
    intro m
    simp only [f, sub_nonneg]
    have h1 : (0 : ℝ) < (N + m : ℕ) := by
      have : 1 ≤ N + m := by omega
      exact_mod_cast this
    have hle : ((N + m : ℕ) : ℝ) ≤ ((N + 1 + m : ℕ) : ℝ) := by
      exact_mod_cast (by omega : N + m ≤ N + 1 + m)
    exact Real.rpow_le_rpow_of_nonpos h1 hle (by norm_num)
  have htend :
      Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.range M, f m) atTop (𝓝 ((N : ℝ) ^ (-2 : ℝ))) := by
    have htel : ∀ M : ℕ, ∑ m ∈ Finset.range M, f m =
        (N : ℝ) ^ (-2 : ℝ) - ((N + M : ℕ) : ℝ) ^ (-2 : ℝ) := by
      intro M
      have h := Finset.sum_range_sub' (fun m : ℕ ↦ ((N + m : ℕ) : ℝ) ^ (-2 : ℝ)) M
      simpa [f, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
    simp_rw [htel]
    have hlim : Tendsto (fun M : ℕ ↦ ((N + M : ℕ) : ℝ) ^ (-2 : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun M : ℕ ↦ ((N + M : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
        have hadd : Tendsto (fun M : ℕ ↦ (N : ℝ) + (M : ℝ)) atTop atTop :=
          tendsto_atTop_add_const_left atTop (N : ℝ) tendsto_natCast_atTop_atTop
        have hcomp := tendsto_inv_atTop_zero.comp hadd
        refine hcomp.congr fun M ↦ ?_
        simp [Nat.cast_add]
      have h2 := h1.pow 2
      rw [zero_pow (by norm_num)] at h2
      refine h2.congr fun M ↦ ?_
      rw [Real.rpow_neg (Nat.cast_nonneg _), inv_pow]
      norm_num
    simpa using tendsto_const_nhds.sub hlim
  have hsum_f : HasSum f ((N : ℝ) ^ (-2 : ℝ)) :=
    (hasSum_iff_tendsto_nat_of_nonneg hf_nn _).mpr htend
  have hle_pt : ∀ m : ℕ, ((N + 1 + m : ℕ) : ℝ) ^ (-3 : ℝ) ≤ f m := by
    intro m
    have ha : (3 : ℝ) ≤ ((N + m : ℕ) : ℝ) := by
      have : 3 ≤ N + m := by omega
      exact_mod_cast this
    set a : ℝ := ((N + m : ℕ) : ℝ)
    set b : ℝ := ((N + 1 + m : ℕ) : ℝ)
    have hb : b = a + 1 := by
      simp only [a, b]
      push_cast
      ring
    have ha_pos : 0 < a := by linarith
    have hb_pos : 0 < b := by linarith
    have h1 : b ^ (-3 : ℝ) = (b ^ 3)⁻¹ := by
      rw [Real.rpow_neg hb_pos.le]; norm_num
    have h2 : a ^ (-2 : ℝ) = (a ^ 2)⁻¹ := by
      rw [Real.rpow_neg ha_pos.le]; norm_num
    have h3 : b ^ (-2 : ℝ) = (b ^ 2)⁻¹ := by
      rw [Real.rpow_neg hb_pos.le]; norm_num
    simp only [f]
    rw [h1, h2, h3, hb]
    have hden1 : 0 < a ^ 2 := sq_pos_of_pos ha_pos
    have hden2 : 0 < (a + 1) ^ 2 := by positivity
    have hnum_pos : 0 < (a + 1) ^ 2 - a ^ 2 := by nlinarith
    rw [inv_sub_inv hden1.ne' hden2.ne',
      inv_le_comm₀ (by positivity) (div_pos hnum_pos (mul_pos hden1 hden2)), inv_div,
      div_le_iff₀ hnum_pos]
    nlinarith [sq_nonneg a]
  have hsumm : Summable (fun m : ℕ ↦ ((N + 1 + m : ℕ) : ℝ) ^ (-3 : ℝ)) :=
    ((summable_nat_add_iff N).mpr summable_nat_add_one_rpow_neg_three).congr fun m ↦ by
      congr 2; omega
  calc (∑' m : ℕ, ((N + 1 + m : ℕ) : ℝ) ^ (-3 : ℝ))
      ≤ ∑' m : ℕ, f m := hsumm.tsum_le_tsum hle_pt hsum_f.summable
    _ = (N : ℝ) ^ (-2 : ℝ) := hsum_f.tsum_eq

/-- Two-sided $\Theta(\theta^2 |\ln \theta|)$ asymptotic bound as $\theta \to 0^+$ for critical
$\ell^{-4}$ Legendre series: if $c \ge 1$ and $c^{-1} \ell^{-4} \le C_\ell \le c \ell^{-4}$ for
all $\ell \ge 1$, then there exist $D \ge 1$ and $\theta_0 \in (0, 1)$ such that for all
$\theta \in (0, \theta_0]$,
$D^{-1} \theta^2 |\ln \theta| \le \sum_{\ell = 1}^\infty C_\ell \frac{2\ell + 1}{2\pi}
(1 - P_\ell(\cos \theta)) \le D \theta^2 |\ln \theta|$. -/
theorem exists_legendre_crit_series_asymp {C : ℕ → ℝ} {c : ℝ} (hc : 1 ≤ c)
    (hC_lo : ∀ ℓ : ℕ, c⁻¹ * ((ℓ + 1 : ℕ) : ℝ) ^ (-4 : ℝ) ≤ C (ℓ + 1))
    (hC_hi : ∀ ℓ : ℕ, C (ℓ + 1) ≤ c * ((ℓ + 1 : ℕ) : ℝ) ^ (-4 : ℝ)) :
    ∃ D ≥ 1, ∃ θ₀ ∈ Ioo (0 : ℝ) 1, ∀ θ ∈ Ioc (0 : ℝ) θ₀,
      D⁻¹ * (θ ^ 2 * |Real.log θ|) ≤
        (∑' ℓ : ℕ, C (ℓ + 1) * ((2 * ((ℓ + 1 : ℕ) : ℝ) + 1) / (2 * Real.pi)) *
          (1 - (legendre (ℓ + 1)).eval (Real.cos θ))) ∧
      (∑' ℓ : ℕ, C (ℓ + 1) * ((2 * ((ℓ + 1 : ℕ) : ℝ) + 1) / (2 * Real.pi)) *
          (1 - (legendre (ℓ + 1)).eval (Real.cos θ))) ≤
        D * (θ ^ 2 * |Real.log θ|) := by
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  have hc_pos : 0 < c := by linarith
  refine ⟨16 * Real.pi * c, by nlinarith, Real.exp (-4), ⟨Real.exp_pos (-4), ?_⟩, ?_⟩
  · rw [Real.exp_lt_one_iff]
    norm_num
  · intro θ hθ
    have hθ0 : 0 < θ := hθ.1
    have hθ_le : θ ≤ Real.exp (-4) := hθ.2
    have hlog_le : Real.log θ ≤ -4 := by
      have h := Real.log_le_log hθ0 hθ_le
      rwa [Real.log_exp] at h
    have habs_log : |Real.log θ| = -Real.log θ := abs_of_neg (by linarith)
    have hlog_ge4 : 4 ≤ |Real.log θ| := by linarith
    have hexp4_gt : (16 : ℝ) ≤ Real.exp 4 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) he 4
        _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    have hθ_inv_ge : 16 ≤ θ⁻¹ := by
      have h1 : Real.exp 4 ≤ θ⁻¹ := by
        rw [Real.exp_neg] at hθ_le
        simpa using (inv_le_inv₀ (by positivity) hθ0).mpr hθ_le
      linarith
    set N : ℕ := ⌊θ⁻¹⌋₊
    have hN_le : (N : ℝ) ≤ θ⁻¹ := Nat.floor_le (inv_nonneg.mpr hθ0.le)
    have hlt_N1 : θ⁻¹ < (N : ℝ) + 1 := Nat.lt_floor_add_one θ⁻¹
    have hN_ge16 : 16 ≤ N := Nat.le_floor hθ_inv_ge
    have hN_pos : 1 ≤ N := by omega
    have hN_ge3 : 3 ≤ N := by omega
    have hsumm := summable_legendre_crit_series hc hC_lo hC_hi θ
    set term : ℕ → ℝ := fun ℓ : ℕ ↦ C (ℓ + 1) *
      ((2 * ((ℓ + 1 : ℕ) : ℝ) + 1) / (2 * Real.pi)) *
      (1 - (legendre (ℓ + 1)).eval (Real.cos θ))
    constructor
    · -- Lower bound via partial sum over ℓ < N
      have hpartial_le : ∑ ℓ ∈ Finset.range N, term ℓ ≤ ∑' ℓ : ℕ, term ℓ :=
        hsumm.sum_le_tsum (Finset.range N) fun ℓ _ ↦ legendre_crit_term_nonneg hc hC_lo ℓ θ
      have hterm_ge : ∀ ℓ ∈ Finset.range N,
          (θ ^ 2 / (16 * Real.pi * c)) * (((ℓ + 1 : ℕ) : ℝ))⁻¹ ≤ term ℓ := by
        intro ℓ hℓ
        rw [Finset.mem_range] at hℓ
        have hk_ge : (1 : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos ℓ
        have hk_le_N : ((ℓ + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
          have : ℓ + 1 ≤ N := by omega
          exact_mod_cast this
        set k : ℝ := ((ℓ + 1 : ℕ) : ℝ)
        have hk_pos : 0 < k := by linarith
        have hkθ : k * |θ| ≤ 1 := by
          rw [abs_of_pos hθ0]
          calc k * θ ≤ (N : ℝ) * θ := mul_le_mul_of_nonneg_right hk_le_N hθ0.le
            _ ≤ θ⁻¹ * θ := mul_le_mul_of_nonneg_right hN_le hθ0.le
            _ = 1 := inv_mul_cancel₀ hθ0.ne'
        have hP_ge : (1 / 16 : ℝ) * k ^ 2 * θ ^ 2 ≤
            1 - (legendre (ℓ + 1)).eval (Real.cos θ) :=
          one_sub_legendre_cos_ge hkθ
        have hfac_ge : k / Real.pi ≤ (2 * k + 1) / (2 * Real.pi) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        have hC_ge : c⁻¹ * k ^ (-4 : ℝ) ≤ C (ℓ + 1) := hC_lo ℓ
        have hC_ge_nn : 0 ≤ c⁻¹ * k ^ (-4 : ℝ) :=
          mul_nonneg (inv_nonneg.mpr hc_pos.le) (Real.rpow_nonneg hk_pos.le _)
        have hC_nn : 0 ≤ C (ℓ + 1) := le_trans hC_ge_nn hC_ge
        have hprod1 : (c⁻¹ * k ^ (-4 : ℝ)) * (k / Real.pi) ≤
            C (ℓ + 1) * ((2 * k + 1) / (2 * Real.pi)) :=
          mul_le_mul hC_ge hfac_ge (by positivity) hC_nn
        have hprod2 : ((c⁻¹ * k ^ (-4 : ℝ)) * (k / Real.pi)) * ((1 / 16 : ℝ) * k ^ 2 * θ ^ 2) ≤
            term ℓ :=
          mul_le_mul hprod1 hP_ge (by positivity) (by positivity)
        have hpow_eq : k ^ (-4 : ℝ) * k * k ^ 2 = k⁻¹ := by
          calc k ^ (-4 : ℝ) * k * k ^ 2
              = k ^ (-4 : ℝ) * k ^ (1 : ℝ) * k ^ (2 : ℝ) := by
                rw [Real.rpow_one]
                norm_num
            _ = k ^ ((-4 : ℝ) + 1 + 2) := by rw [Real.rpow_add hk_pos, Real.rpow_add hk_pos]
            _ = k ^ (-1 : ℝ) := by norm_num
            _ = k⁻¹ := Real.rpow_neg_one k
        have halg : (c⁻¹ * k ^ (-4 : ℝ)) * (k / Real.pi) * ((1 / 16 : ℝ) * k ^ 2 * θ ^ 2) =
            (θ ^ 2 / (16 * Real.pi * c)) * k⁻¹ := by
          calc (c⁻¹ * k ^ (-4 : ℝ)) * (k / Real.pi) * ((1 / 16 : ℝ) * k ^ 2 * θ ^ 2)
              = (θ ^ 2 / (16 * Real.pi * c)) * (k ^ (-4 : ℝ) * k * k ^ 2) := by ring
            _ = (θ ^ 2 / (16 * Real.pi * c)) * k⁻¹ := by rw [hpow_eq]
        linarith
      have hsum_ge : (θ ^ 2 / (16 * Real.pi * c)) *
          ∑ ℓ ∈ Finset.range N, (((ℓ + 1 : ℕ) : ℝ))⁻¹ ≤ ∑ ℓ ∈ Finset.range N, term ℓ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hterm_ge
      have hlog_N1 : |Real.log θ| ≤ Real.log ((N : ℝ) + 1) := by
        rw [habs_log, ← Real.log_inv]
        exact Real.log_le_log (inv_pos.mpr hθ0) hlt_N1.le
      have hharm := le_trans hlog_N1 (harmonic_sum_ge_log N)
      have hconst_nn : 0 ≤ θ ^ 2 / (16 * Real.pi * c) := by positivity
      calc (16 * Real.pi * c)⁻¹ * (θ ^ 2 * |Real.log θ|)
          = (θ ^ 2 / (16 * Real.pi * c)) * |Real.log θ| := by ring
        _ ≤ (θ ^ 2 / (16 * Real.pi * c)) *
              ∑ ℓ ∈ Finset.range N, (((ℓ + 1 : ℕ) : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_left hharm hconst_nn
        _ ≤ ∑ ℓ ∈ Finset.range N, term ℓ := hsum_ge
        _ ≤ ∑' ℓ : ℕ, term ℓ := hpartial_le
    · -- Upper bound: split at N into head (ℓ < N) and tail (ℓ ≥ N)
      rw [← hsumm.sum_add_tsum_nat_add N]
      have hhead_term : ∀ ℓ ∈ Finset.range N,
          term ℓ ≤ 2 * c * θ ^ 2 * (((ℓ + 1 : ℕ) : ℝ))⁻¹ := by
        intro ℓ hℓ
        rw [Finset.mem_range] at hℓ
        have hk_ge : (1 : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos ℓ
        have hk_le_N : ((ℓ + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
          have : ℓ + 1 ≤ N := by omega
          exact_mod_cast this
        set k : ℝ := ((ℓ + 1 : ℕ) : ℝ)
        have hk_pos : 0 < k := by linarith
        have hkθ : k * θ ≤ 1 := by
          calc k * θ ≤ (N : ℝ) * θ := mul_le_mul_of_nonneg_right hk_le_N hθ0.le
            _ ≤ θ⁻¹ * θ := mul_le_mul_of_nonneg_right hN_le hθ0.le
            _ = 1 := inv_mul_cancel₀ hθ0.ne'
        have hkθ_sq : k ^ 2 * θ ^ 2 ≤ 1 := by
          calc k ^ 2 * θ ^ 2 = (k * θ) ^ 2 := by ring
            _ ≤ 1 ^ 2 := by nlinarith [mul_nonneg hk_pos.le hθ0.le]
            _ = 1 := one_pow 2
        have hP_le : 1 - (legendre (ℓ + 1)).eval (Real.cos θ) ≤ 2 * k ^ 2 * θ ^ 2 := by
          have h1 : 1 - (legendre (ℓ + 1)).eval (Real.cos θ) ≤
              k ^ 2 * θ ^ 2 + k ^ 4 * θ ^ 4 :=
            one_sub_legendre_cos_le (ℓ + 1) θ
          have h4 : k ^ 4 * θ ^ 4 ≤ k ^ 2 * θ ^ 2 := by
            calc k ^ 4 * θ ^ 4 = (k ^ 2 * θ ^ 2) * (k ^ 2 * θ ^ 2) := by ring
              _ ≤ 1 * (k ^ 2 * θ ^ 2) := mul_le_mul_of_nonneg_right hkθ_sq (by positivity)
              _ = k ^ 2 * θ ^ 2 := one_mul _
          linarith
        have hfac_le : (2 * k + 1) / (2 * Real.pi) ≤ k := by
          have hnum : 2 * k + 1 ≤ 3 * k := by linarith
          have hden : 3 ≤ 2 * Real.pi := by linarith
          calc (2 * k + 1) / (2 * Real.pi)
              ≤ (3 * k) / 3 := div_le_div₀ (by positivity) hnum (by norm_num) hden
            _ = k := by ring
        have hC_nn : 0 ≤ c * k ^ (-4 : ℝ) := mul_nonneg hc_pos.le (Real.rpow_nonneg hk_pos.le _)
        have hprod1 : C (ℓ + 1) * ((2 * k + 1) / (2 * Real.pi)) ≤ c * k ^ (-3 : ℝ) := by
          calc C (ℓ + 1) * ((2 * k + 1) / (2 * Real.pi))
              ≤ (c * k ^ (-4 : ℝ)) * k := mul_le_mul (hC_hi ℓ) hfac_le (by positivity) hC_nn
            _ = c * (k ^ (-4 : ℝ) * k ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
            _ = c * k ^ (-3 : ℝ) := by rw [← Real.rpow_add hk_pos]; norm_num
        have hprod1_nn : 0 ≤ c * k ^ (-3 : ℝ) := mul_nonneg hc_pos.le (Real.rpow_nonneg hk_pos.le _)
        have hpow_eq : k ^ (-3 : ℝ) * k ^ 2 = k⁻¹ := by
          calc k ^ (-3 : ℝ) * k ^ 2
              = k ^ (-3 : ℝ) * k ^ (2 : ℝ) := by norm_num
            _ = k ^ ((-3 : ℝ) + 2) := by rw [Real.rpow_add hk_pos]
            _ = k ^ (-1 : ℝ) := by norm_num
            _ = k⁻¹ := Real.rpow_neg_one k
        calc term ℓ
            ≤ (c * k ^ (-3 : ℝ)) * (2 * k ^ 2 * θ ^ 2) :=
              mul_le_mul hprod1 hP_le (one_sub_legendre_cos_nonneg (ℓ + 1) θ) hprod1_nn
          _ = 2 * c * θ ^ 2 * (k ^ (-3 : ℝ) * k ^ 2) := by ring
          _ = 2 * c * θ ^ 2 * k⁻¹ := by rw [hpow_eq]
      have hhead_le : ∑ ℓ ∈ Finset.range N, term ℓ ≤ 4 * c * (θ ^ 2 * |Real.log θ|) := by
        have hsum1 : ∑ ℓ ∈ Finset.range N, term ℓ ≤
            2 * c * θ ^ 2 * ∑ ℓ ∈ Finset.range N, (((ℓ + 1 : ℕ) : ℝ))⁻¹ := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum hhead_term
        have hlogN : Real.log (N : ℝ) ≤ |Real.log θ| := by
          rw [habs_log, ← Real.log_inv]
          exact Real.log_le_log (by positivity) hN_le
        have hharm := le_trans (harmonic_sum_le_one_add_log hN_pos)
          (by linarith : 1 + Real.log (N : ℝ) ≤ 2 * |Real.log θ|)
        have hconst_nn : 0 ≤ 2 * c * θ ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hharm hconst_nn]
      have htail_summ : Summable (fun m : ℕ ↦ term (m + N)) :=
        (summable_nat_add_iff N).mpr hsumm
      have htail_rhs_summ :
          Summable (fun m : ℕ ↦ 2 * c * ((N + 1 + m : ℕ) : ℝ) ^ (-3 : ℝ)) := by
        have h :=
          ((summable_nat_add_iff N).mpr summable_nat_add_one_rpow_neg_three).const_smul (2 * c)
        refine h.congr fun m ↦ ?_
        simp only [smul_eq_mul]
        have hidx : m + N + 1 = N + 1 + m := by omega
        rw [hidx]
      have htail_le : ∑' m : ℕ, term (m + N) ≤ 8 * c * (θ ^ 2 * |Real.log θ|) := by
        have h1 : ∑' m : ℕ, term (m + N) ≤
            ∑' m : ℕ, 2 * c * ((N + 1 + m : ℕ) : ℝ) ^ (-3 : ℝ) := by
          refine htail_summ.tsum_le_tsum (fun m ↦ ?_) htail_rhs_summ
          have h := legendre_crit_term_le_rpow hc hC_hi (m + N) θ
          have hidx : m + N + 1 = N + 1 + m := by omega
          dsimp only [term]
          simpa only [hidx] using h
        rw [tsum_mul_left] at h1
        have h2 := tsum_nat_add_rpow_neg_three_le hN_ge3
        have hN_inv : (N : ℝ)⁻¹ ≤ 2 * θ := by
          have hN_gt : θ⁻¹ / 2 ≤ (N : ℝ) := by linarith
          rw [inv_le_comm₀ (by positivity) (by positivity)]
          have : (2 * θ)⁻¹ = θ⁻¹ / 2 := by ring
          linarith
        have hN_rpow : (N : ℝ) ^ (-2 : ℝ) ≤ 4 * θ ^ 2 := by
          rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, ← inv_pow]
          nlinarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (N : ℝ))]
        have htail_raw : ∑' m : ℕ, term (m + N) ≤ 8 * c * θ ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * c)]
        have h1_le : 1 ≤ |Real.log θ| := by linarith
        have hlog_mul : θ ^ 2 ≤ θ ^ 2 * |Real.log θ| := by
          nlinarith [sq_nonneg θ]
        nlinarith [sq_nonneg θ]
      have hD_ge : 12 * c ≤ 16 * Real.pi * c := by nlinarith
      have h1_le : 1 ≤ |Real.log θ| := by linarith
      have hlog_mul : θ ^ 2 ≤ θ ^ 2 * |Real.log θ| := by
        nlinarith [sq_nonneg θ]
      nlinarith [sq_nonneg θ]

/-- Non-vacuity witness instantiating `Polynomial.exists_legendre_crit_series_asymp` with the
canonical critical coefficient $C(\ell) = \ell^{-4}$ ($c = 1$). -/
theorem exists_legendre_crit_series_asymp_unit :
    ∃ D ≥ 1, ∃ θ₀ ∈ Ioo (0 : ℝ) 1, ∀ θ ∈ Ioc (0 : ℝ) θ₀,
      D⁻¹ * (θ ^ 2 * |Real.log θ|) ≤
        (∑' ℓ : ℕ, ((ℓ + 1 : ℕ) : ℝ) ^ (-4 : ℝ) *
          ((2 * ((ℓ + 1 : ℕ) : ℝ) + 1) / (2 * Real.pi)) *
          (1 - (legendre (ℓ + 1)).eval (Real.cos θ))) ∧
      (∑' ℓ : ℕ, ((ℓ + 1 : ℕ) : ℝ) ^ (-4 : ℝ) *
          ((2 * ((ℓ + 1 : ℕ) : ℝ) + 1) / (2 * Real.pi)) *
          (1 - (legendre (ℓ + 1)).eval (Real.cos θ))) ≤
        D * (θ ^ 2 * |Real.log θ|) :=
  exists_legendre_crit_series_asymp (C := fun k : ℕ ↦ (k : ℝ) ^ (-4 : ℝ)) (c := 1) le_rfl
    (fun _ ↦ by simp) (fun _ ↦ by simp)

end Polynomial
