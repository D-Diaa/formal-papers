module

public import PaperLib.Probability.SingularSPDE.TorusWhiteNoise
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.PSeries

/-!
# Periodic 1D Heat Kernel: Poisson Summation, Semigroup, and Increment Estimates

Under standard Lean axioms, analytic foundations for the periodic 1D heat kernel
`torusHeatKernel1D` on
$\mathbb{T}^1 = \mathbb{R}/\mathbb{Z}$:

1. **Poisson summation and strict positivity**: exact Gaussian periodization identity
   `torusHeatKernel1D_poisson` via `Complex.tsum_exp_neg_quadratic`, strict positivity
   `torusHeatKernel1D_pos`, nonnegativity, and uniform supremum bound `torusHeatKernel1D_le`.
2. **Fourier diagonalization and semigroup**: action on Fourier characters
   `integral_torusHeatKernel1D_mul_fourier`, Chapman–Kolmogorov semigroup
   `torusHeatKernel1D_semigroup`, and $L^2$ identity `integral_torusHeatKernel1D_sq`.
3. **Quantitative increment estimates**: pointwise spatial Hölder bound `torusHeatKernel1D_sub_le`
   and space-time $L^2$ increment bounds `integral_torusHeatKernel1D_sub_sq_space`,
   `integral_torusHeatKernel1D_sq_tail`, and `integral_torusHeatKernel1D_sub_sq_time`.

## Main declarations

* `ProbabilityTheory.torusHeatKernel1D_poisson`, `ProbabilityTheory.torusHeatKernel1D_pos`,
  `ProbabilityTheory.torusHeatKernel1D_nonneg`, `ProbabilityTheory.torusHeatKernel1D_le`,
  `ProbabilityTheory.integral_torusHeatKernel1D_mul_fourier`,
  `ProbabilityTheory.torusHeatKernel1D_semigroup`,
  `ProbabilityTheory.integral_torusHeatKernel1D_sq`,
  `ProbabilityTheory.torusHeatKernel1D_sub_le`,
  `ProbabilityTheory.integral_torusHeatKernel1D_sub_sq_space`,
  `ProbabilityTheory.integral_torusHeatKernel1D_sq_tail`,
  `ProbabilityTheory.integral_torusHeatKernel1D_sub_sq_time`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology UnitAddTorus
open scoped ContDiff ENNReal NNReal Real

namespace ProbabilityTheory

/-! ### Section 1: Poisson summation, positivity, and upper bounds -/

section PoissonAndBounds

private lemma norm_fourier_apply (k : ℤ) (u : AddCircle (1 : ℝ)) : ‖fourier k u‖ = 1 := by
  rw [fourier_apply]; exact Circle.norm_coe _

/-- Multiplicativity of a 1D Fourier character in the spatial variable. -/
lemma fourier_apply_add (k : ℤ) (u v : AddCircle (1 : ℝ)) :
    fourier k (u + v) = fourier k u * fourier k v := by
  simp_rw [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

/-- Difference identity for a 1D Fourier character. -/
lemma fourier_apply_sub (k : ℤ) (u v : AddCircle (1 : ℝ)) :
    fourier k (u - v) = fourier k u * fourier (-k) v := by
  rw [sub_eq_add_neg, fourier_apply_add, fourier_apply, fourier_apply, smul_neg, ← neg_smul]
  rfl

/-- Sum of an even summable function over $\mathbb{Z}$ splits into
$f(0) + 2 \sum_{n \ge 0} f(n + 1)$. -/
lemma tsum_int_even_eq {f : ℤ → ℝ} (heven : ∀ k : ℤ, f (-k) = f k) (hf : Summable f) :
    ∑' k : ℤ, f k = f 0 + 2 * ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) := by
  have hnat : Summable fun n : ℕ ↦ f (n : ℤ) := hf.comp_injective Int.ofNat_injective
  have hneg : Summable fun n : ℕ ↦ f (-((n + 1 : ℕ) : ℤ)) :=
    hf.comp_injective fun a b h ↦ by omega
  have hsplit := tsum_of_nat_of_neg_add_one hnat hneg
  have h0 : ∑' n : ℕ, f (n : ℤ) = f 0 + ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) := by
    simpa [Nat.cast_add, Nat.cast_one] using hnat.tsum_eq_zero_add
  have hneg_eq : ∑' n : ℕ, f (-((n : ℤ) + 1)) = ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) :=
    tsum_congr fun n ↦ by simpa [Nat.cast_add, Nat.cast_one] using heven ((n + 1 : ℕ) : ℤ)
  rw [hsplit, h0, hneg_eq]; ring

/-- Polynomial-times-Gaussian Fourier weights are summable over $\mathbb{Z}$ for any $t > 0$. -/
lemma summable_exp_heat1D_poly {t : ℝ} (ht : 0 < t) (p : ℕ) :
    Summable fun k : ℤ ↦ |(k : ℝ)| ^ p * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) := by
  have hnat : Summable fun n : ℕ ↦
      ((n : ℝ) ^ p) * Real.exp (-4 * Real.pi ^ 2 * (n : ℝ) ^ 2 * t) := by
    rw [← summable_nat_add_iff 1]
    let m : ℕ := p + 2
    set c : ℝ := 4 * Real.pi ^ 2 * t
    have hc : 0 < c := by positivity
    refine ((Real.summable_nat_pow_inv.mpr one_lt_two).comp_injective (add_left_injective 1)
      |>.mul_left ((m.factorial : ℝ) / c ^ m)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun n ↦ ?_
    set r : ℝ := ((n + 1 : ℕ) : ℝ)
    have hr : 0 < r := by positivity
    have hx : 0 < 4 * Real.pi ^ 2 * r ^ 2 * t := by positivity
    have hexp_ge : (4 * Real.pi ^ 2 * r ^ 2 * t) ^ m / m.factorial ≤
        Real.exp (4 * Real.pi ^ 2 * r ^ 2 * t) :=
      Real.pow_div_factorial_le_exp _ hx.le m
    have hexp_le : Real.exp (-4 * Real.pi ^ 2 * r ^ 2 * t) ≤
        (m.factorial : ℝ) / (4 * Real.pi ^ 2 * r ^ 2 * t) ^ m := by
      rw [show -4 * Real.pi ^ 2 * r ^ 2 * t = -(4 * Real.pi ^ 2 * r ^ 2 * t) by ring,
        Real.exp_neg, div_eq_mul_inv]
      have hpos_lhs : 0 < (4 * Real.pi ^ 2 * r ^ 2 * t) ^ m / m.factorial := by positivity
      have hinv := inv_anti₀ hpos_lhs hexp_ge
      rw [inv_div] at hinv
      simpa [div_eq_mul_inv] using hinv
    have hpow : r ^ p / (r ^ 2) ^ m ≤ (r ^ 2)⁻¹ := by
      have h1 : r ^ (p + 2) ≤ (r ^ 2) ^ m := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ (by simp [r]) (by omega)
      rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
      simpa [pow_add] using mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1)
    have hsplit : (4 * Real.pi ^ 2 * r ^ 2 * t) ^ m = c ^ m * (r ^ 2) ^ m := by
      rw [← mul_pow]; congr 1; simp [c]; ring
    calc r ^ p * Real.exp (-4 * Real.pi ^ 2 * r ^ 2 * t)
        ≤ r ^ p * ((m.factorial : ℝ) / (4 * Real.pi ^ 2 * r ^ 2 * t) ^ m) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = ((m.factorial : ℝ) / c ^ m) * (r ^ p / (r ^ 2) ^ m) := by rw [hsplit]; ring
      _ ≤ ((m.factorial : ℝ) / c ^ m) * (r ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = ((m.factorial : ℝ) / c ^ m) *
            ((fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) ∘ (· + 1)) n := by
          simp [r, Function.comp_apply]
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa using hnat
  · simpa [abs_neg] using hnat

private lemma summable_exp_heat1D' {t : ℝ} (ht : 0 < t) :
    Summable fun k : ℤ ↦ Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) := by
  simpa using summable_exp_heat1D_poly ht 0

/-- Exact Poisson summation identity for `torusHeatKernel1D`: for $t > 0$ and $y \in \mathbb{R}$,
$p_t(y \bmod 1) = (4\pi t)^{-1/2} \sum_{m \in \mathbb{Z}} e^{-(m - y)^2 / (4t)}$. -/
theorem torusHeatKernel1D_poisson {t : ℝ} (ht : 0 < t) (y : ℝ) :
    torusHeatKernel1D t (torusQuotient 1 (fun _ ↦ y)) =
      (Real.sqrt (4 * Real.pi * t))⁻¹ *
        ∑' m : ℤ, Real.exp (-((m : ℝ) - y) ^ 2 / (4 * t)) := by
  have ha_pos : (0 : ℝ) < 4 * Real.pi * t := by positivity
  have ha_re : 0 < ((4 * Real.pi * t : ℝ) : ℂ).re := by simpa using ha_pos
  have hps := Complex.tsum_exp_neg_quadratic ha_re (Complex.I * (y : ℂ))
  have hlhs_summ : Summable fun k : ℤ ↦
      Complex.exp (-Real.pi * ((4 * Real.pi * t : ℝ) : ℂ) * (k : ℂ) ^ 2 +
        2 * Real.pi * (Complex.I * (y : ℂ)) * (k : ℂ)) := by
    refine Summable.of_norm ?_
    refine (summable_exp_heat1D' ht).congr fun k ↦ ?_
    rw [Complex.norm_exp]
    congr 1
    have harg : -Real.pi * ((4 * Real.pi * t : ℝ) : ℂ) * (k : ℂ) ^ 2 +
        2 * Real.pi * (Complex.I * (y : ℂ)) * (k : ℂ) =
        ((-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t : ℝ) : ℂ) +
          ((2 * Real.pi * y * (k : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hre := congrArg Complex.re hps
  rw [Complex.re_tsum hlhs_summ] at hre
  have hlhs_eq : torusHeatKernel1D t (torusQuotient 1 (fun _ ↦ y)) =
      ∑' k : ℤ, (Complex.exp (-Real.pi * ((4 * Real.pi * t : ℝ) : ℂ) * (k : ℂ) ^ 2 +
        2 * Real.pi * (Complex.I * (y : ℂ)) * (k : ℂ))).re := by
    rw [torusHeatKernel1D_of_pos ht]
    refine tsum_congr fun k ↦ ?_
    rw [Complex.exp_add, show (-Real.pi * ((4 * Real.pi * t : ℝ) : ℂ) * (k : ℂ) ^ 2) =
        ((-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.re_ofReal_mul]
    congr 2
    rw [torusQuotient_apply, fourier_coe_apply]
    congr 1; push_cast; ring
  have hrhs_eq : (1 / ((4 * Real.pi * t : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
      ∑' m : ℤ, Complex.exp (-Real.pi / ((4 * Real.pi * t : ℝ) : ℂ) *
        ((m : ℂ) + Complex.I * (Complex.I * (y : ℂ))) ^ 2)).re =
      (Real.sqrt (4 * Real.pi * t))⁻¹ *
        ∑' m : ℤ, Real.exp (-((m : ℝ) - y) ^ 2 / (4 * t)) := by
    have hpow : 1 / ((4 * Real.pi * t : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
        (((Real.sqrt (4 * Real.pi * t))⁻¹ : ℝ) : ℂ) := by
      rw [one_div, Real.sqrt_eq_rpow,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow ha_pos.le]
      push_cast; rfl
    have htsum : ∑' m : ℤ, Complex.exp (-Real.pi / ((4 * Real.pi * t : ℝ) : ℂ) *
        ((m : ℂ) + Complex.I * (Complex.I * (y : ℂ))) ^ 2) =
        ((∑' m : ℤ, Real.exp (-((m : ℝ) - y) ^ 2 / (4 * t)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun m ↦ ?_
      rw [Complex.ofReal_exp]
      congr 1; push_cast
      rw [show Complex.I * (Complex.I * (y : ℂ)) = -(y : ℂ) by
        rw [← mul_assoc, Complex.I_mul_I, neg_one_mul], ← sub_eq_add_neg]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      field_simp [hpi, ht']
    rw [hpow, htsum, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact hlhs_eq.trans (hre.trans hrhs_eq)

/-- Strict positivity of `torusHeatKernel1D t x` for all $t > 0$ and $x \in \mathbb{T}^1$. -/
theorem torusHeatKernel1D_pos {t : ℝ} (ht : 0 < t) (x : UnitAddTorus (Fin 1)) :
    0 < torusHeatKernel1D t x := by
  have hx : x = torusQuotient 1 (fun _ ↦ torusLift x 0) := by
    conv_lhs => rw [← torusQuotient_torusLift x]
    congr 1; ext i; fin_cases i; rfl
  rw [hx, torusHeatKernel1D_poisson ht]
  have hsum : Summable fun m : ℤ ↦ Real.exp (-((m : ℝ) - torusLift x 0) ^ 2 / (4 * t)) := by
    have hbase : Summable fun m : ℤ ↦ Real.exp (-(m : ℝ) ^ 2 / (8 * t)) := by
      have h0 := summable_exp_heat1D' (t := (32 * Real.pi ^ 2 * t)⁻¹) (by positivity)
      refine h0.congr fun m ↦ congrArg Real.exp ?_
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi, ht.ne']; ring
    refine (hbase.mul_left (Real.exp (torusLift x 0 ^ 2 / (4 * t)))).of_nonneg_of_le
      (fun _ ↦ (Real.exp_pos _).le) fun m ↦ ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have hsq : 0 ≤ ((m : ℝ) - 2 * torusLift x 0) ^ 2 / (8 * t) := by positivity
    have hid : -((m : ℝ) - torusLift x 0) ^ 2 / (4 * t) +
        ((m : ℝ) - 2 * torusLift x 0) ^ 2 / (8 * t) =
        torusLift x 0 ^ 2 / (4 * t) + -(m : ℝ) ^ 2 / (8 * t) := by ring
    linarith
  have hterm : 0 < Real.exp (-((0 : ℤ) - torusLift x 0) ^ 2 / (4 * t)) := Real.exp_pos _
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
    (lt_of_lt_of_le hterm (hsum.le_tsum (0 : ℤ) fun _ _ ↦ (Real.exp_pos _).le))

/-- Nonnegativity of `torusHeatKernel1D t x` for all $t \in \mathbb{R}$ and $x \in \mathbb{T}^1$. -/
theorem torusHeatKernel1D_nonneg (t : ℝ) (x : UnitAddTorus (Fin 1)) :
    0 ≤ torusHeatKernel1D t x := by
  by_cases ht : 0 < t
  · exact (torusHeatKernel1D_pos ht x).le
  · rw [torusHeatKernel1D_of_nonpos (not_lt.mp ht)]

/-- Uniform upper bound $p_t(x) \le 1 + (2\sqrt{\pi t})^{-1}$ for all $t > 0$ and
$x \in \mathbb{T}^1$. -/
theorem torusHeatKernel1D_le {t : ℝ} (ht : 0 < t) (x : UnitAddTorus (Fin 1)) :
    torusHeatKernel1D t x ≤ 1 + (2 * Real.sqrt (Real.pi * t))⁻¹ := by
  have hle0 : torusHeatKernel1D t x ≤ torusHeatKernel1D t 0 := by
    rw [torusHeatKernel1D_of_pos ht, torusHeatKernel1D_of_pos ht]
    refine (summable_exp_heat1D' ht |>.of_norm_bounded fun k ↦ ?_).tsum_le_tsum
      (fun k ↦ ?_) (by simpa [fourier_eval_zero] using summable_exp_heat1D' ht)
    · rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (Real.exp_pos _).le
        ((Complex.abs_re_le_norm _).trans_eq (norm_fourier_apply k _))
    · rw [Pi.zero_apply, fourier_eval_zero, Complex.one_re, mul_one]
      exact mul_le_of_le_one_right (Real.exp_pos _).le
        ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans_eq (norm_fourier_apply k _)))
  refine hle0.trans ?_
  have hsum_nat : Summable fun n : ℕ ↦ Real.exp (-4 * Real.pi ^ 2 * (n : ℝ) ^ 2 * t) :=
    (summable_exp_heat1D' ht).comp_injective Int.ofNat_injective
  have hsplit : torusHeatKernel1D t 0 =
      1 + 2 * ∑' n : ℕ, Real.exp (-4 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * t) := by
    rw [torusHeatKernel1D_of_pos ht]
    have hsimp : (fun k : ℤ ↦ Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) *
        (fourier k ((0 : UnitAddTorus (Fin 1)) 0) : ℂ).re) =
        fun k : ℤ ↦ Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) := by
      ext k; simp
    rw [hsimp,
      tsum_int_even_eq (f := fun k : ℤ ↦ Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t))
        (fun k ↦ by simp) (summable_exp_heat1D' ht)]
    simp
  rw [hsplit]
  refine add_le_add le_rfl ?_
  have hgauss : ∫ u in Ioi (0 : ℝ), Real.exp (-(4 * Real.pi ^ 2 * t) * u ^ 2) =
      Real.sqrt (Real.pi / (4 * Real.pi ^ 2 * t)) / 2 :=
    integral_gaussian_Ioi (4 * Real.pi ^ 2 * t)
  have hsum_le_int : ∑' n : ℕ, Real.exp (-4 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * t) ≤
      ∫ u in Ioi (0 : ℝ), Real.exp (-(4 * Real.pi ^ 2 * t) * u ^ 2) := by
    have hanti : AntitoneOn
        (fun u : ℝ ↦ Real.exp (-(4 * Real.pi ^ 2 * t) * u ^ 2)) (Ici 0) := by
      intro a ha b hb hab
      refine Real.exp_le_exp.mpr ?_
      have hsq : a ^ 2 ≤ b ^ 2 := by nlinarith [Set.mem_Ici.mp ha, Set.mem_Ici.mp hb]
      nlinarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos Real.pi_pos)) ht]
    have hsub : ∀ n : ℕ,
        Real.exp (-4 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * t) ≤
          ∫ u in Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ),
            Real.exp (-(4 * Real.pi ^ 2 * t) * u ^ 2) := by
      intro n
      have hle_u : ∀ u ∈ Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ),
          Real.exp (-4 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * t) ≤
            Real.exp (-(4 * Real.pi ^ 2 * t) * u ^ 2) := fun u hu ↦ by
        have h1 := hanti (le_trans (Nat.cast_nonneg n) hu.1.le) (Nat.cast_nonneg (n + 1)) hu.2
        have heq : -4 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * t =
            -(4 * Real.pi ^ 2 * t) * ((n + 1 : ℕ) : ℝ) ^ 2 := by ring
        rw [heq]; exact h1
      have hint : IntegrableOn (fun u : ℝ ↦ Real.exp (-(4 * Real.pi ^ 2 * t) * u ^ 2))
          (Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
        (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
      calc Real.exp (-4 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * t)
          = ∫ _ in Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ),
              Real.exp (-4 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * t) := by
            rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, Nat.cast_add, Nat.cast_one,
              add_sub_cancel_left, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
        _ ≤ ∫ u in Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ),
              Real.exp (-(4 * Real.pi ^ 2 * t) * u ^ 2) :=
            setIntegral_mono_on (integrableOn_const (by simp)) hint measurableSet_Ioc hle_u
    have hint_Ioi : IntegrableOn (fun u : ℝ ↦ Real.exp (-(4 * Real.pi ^ 2 * t) * u ^ 2))
        (Ioi (0 : ℝ)) :=
      (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 4 * Real.pi ^ 2 * t)).integrableOn
    have hpart : ∀ N : ℕ,
        ∑ n ∈ Finset.range N, Real.exp (-4 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * t) ≤
          ∫ u in Ioi (0 : ℝ), Real.exp (-(4 * Real.pi ^ 2 * t) * u ^ 2) := fun N ↦ by
      calc ∑ n ∈ Finset.range N, Real.exp (-4 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * t)
          ≤ ∑ n ∈ Finset.range N,
              ∫ u in Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ),
                Real.exp (-(4 * Real.pi ^ 2 * t) * u ^ 2) :=
            Finset.sum_le_sum fun n _ ↦ hsub n
        _ = ∫ u in Ioc (0 : ℝ) (N : ℝ), Real.exp (-(4 * Real.pi ^ 2 * t) * u ^ 2) := by
            induction N with
            | zero => simp
            | succ k ih =>
              rw [Finset.sum_range_succ, ih]
              have hu : Ioc (0 : ℝ) (k : ℝ) ∪ Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ) =
                  Ioc (0 : ℝ) ((k + 1 : ℕ) : ℝ) := by
                rw [Ioc_union_Ioc_eq_Ioc (Nat.cast_nonneg k) (by exact_mod_cast Nat.le_succ k)]
              rw [← hu, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
                ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self)
                ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self)]
        _ ≤ ∫ u in Ioi (0 : ℝ), Real.exp (-(4 * Real.pi ^ 2 * t) * u ^ 2) :=
            setIntegral_mono_set hint_Ioi (.of_forall fun _ ↦ (Real.exp_pos _).le)
              (Ioc_subset_Ioi_self.eventuallySubset)
    exact (hsum_nat.comp_injective (add_left_injective 1)).tsum_le_of_sum_range_le hpart
  have hval : 2 * (Real.sqrt (Real.pi / (4 * Real.pi ^ 2 * t)) / 2) =
      (2 * Real.sqrt (Real.pi * t))⁻¹ := by
    rw [mul_div_cancel₀ _ two_ne_zero]
    have harg : Real.pi / (4 * Real.pi ^ 2 * t) = (4 * Real.pi * t)⁻¹ := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi, ht.ne']
    rw [harg, Real.sqrt_inv, show (4 * Real.pi * t : ℝ) = 2 ^ 2 * (Real.pi * t) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  calc 2 * ∑' n : ℕ, Real.exp (-4 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * t)
      ≤ 2 * ∫ u in Ioi (0 : ℝ), Real.exp (-(4 * Real.pi ^ 2 * t) * u ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le_int zero_le_two
    _ = (2 * Real.sqrt (Real.pi * t))⁻¹ := by rw [hgauss, hval]

end PoissonAndBounds

/-! ### Section 2: Fourier diagonalization, semigroup, and $L^2$ identities -/

section FourierAndSemigroup

/-- Integration of a 1D Fourier character on $\mathbb{T}^1$. -/
lemma integral_fourier_torus1D (k : ℤ) :
    ∫ x : UnitAddTorus (Fin 1), (fourier k (x 0) : ℂ) = if k = 0 then 1 else 0 := by
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  have hi : ∫ x : UnitAddTorus (Fin 1), (fourier k (x 0) : ℂ)
      ∂Measure.pi (fun _ : Fin 1 ↦ AddCircle.haarAddCircle) =
      ∫ u : AddCircle (1 : ℝ), (fourier k u : ℂ) ∂AddCircle.haarAddCircle :=
    (MeasureTheory.measurePreserving_funUnique
      (AddCircle.haarAddCircle (T := (1 : ℝ))) (Fin 1)).integral_comp'
      (g := fun u : AddCircle (1 : ℝ) ↦ (fourier k u : ℂ))
  rw [hi]
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  simpa [fourierCoeff, smul_eq_mul, Pi.single_apply, eq_comm] using
    congr_fun (fourierCoeff_fourier (T := (1 : ℝ)) k) 0

/-- Complex Fourier series representation of `torusHeatKernel1D`. -/
lemma torusHeatKernel1D_complex_eq {t : ℝ} (ht : 0 < t) (x : UnitAddTorus (Fin 1)) :
    (torusHeatKernel1D t x : ℂ) =
      ∑' k : ℤ,
        (Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) : ℂ) * (fourier k (x 0) : ℂ) := by
  have hsum : Summable fun k : ℤ ↦
      (Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) : ℂ) * (fourier k (x 0) : ℂ) := by
    refine Summable.of_norm ((summable_exp_heat1D' ht).congr fun k ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      norm_fourier_apply, mul_one]
  have hre : (∑' k : ℤ,
      (Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) : ℂ) * (fourier k (x 0) : ℂ)).re =
      torusHeatKernel1D t x := by
    rw [Complex.re_tsum hsum, torusHeatKernel1D_of_pos ht]
    exact tsum_congr fun k ↦ Complex.re_ofReal_mul _ _
  have him : (∑' k : ℤ,
      (Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) : ℂ) *
        (fourier k (x 0) : ℂ)).im = 0 := by
    rw [Complex.im_tsum hsum]
    have heq : (∑' k : ℤ,
        ((Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) : ℂ) * (fourier k (x 0) : ℂ)).im) =
        ∑' k : ℤ, -(((Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) : ℂ) *
          (fourier k (x 0) : ℂ)).im) := by
      rw [← (Equiv.neg ℤ).tsum_eq]
      refine tsum_congr fun k ↦ ?_
      simp only [Equiv.neg_apply, Complex.im_ofReal_mul, Int.cast_neg, neg_sq]
      rw [fourier_neg, Complex.conj_im, mul_neg]
    rw [tsum_neg] at heq; linarith
  exact Complex.ext (by simpa using hre.symm) (by simpa using him.symm)

/-- Fourier diagonalization of the periodic 1D heat kernel: convolution with $p_t$ multiplies the
$k$-th character by $e^{-4\pi^2 k^2 t}$. -/
theorem integral_torusHeatKernel1D_mul_fourier {t : ℝ} (ht : 0 < t) (k : ℤ)
    (x : UnitAddTorus (Fin 1)) :
    ∫ y : UnitAddTorus (Fin 1), (torusHeatKernel1D t (x - y) : ℂ) * (fourier k (y 0) : ℂ) =
      (Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) : ℂ) * (fourier k (x 0) : ℂ) := by
  let F : ℤ → UnitAddTorus (Fin 1) → ℂ := fun m y ↦
    (Real.exp (-4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * t) : ℂ) * (fourier m ((x - y) 0) : ℂ) *
      (fourier k (y 0) : ℂ)
  have hpt : ∀ y : UnitAddTorus (Fin 1),
      (torusHeatKernel1D t (x - y) : ℂ) * (fourier k (y 0) : ℂ) =
        ∑' m : ℤ, F m y := fun y ↦ by
    rw [torusHeatKernel1D_complex_eq ht, ← tsum_mul_right]
  have hint : ∀ m : ℤ, Integrable (F m) volume := fun m ↦
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _))
  have hns : Summable fun m : ℤ ↦ ∫ y : UnitAddTorus (Fin 1), ‖F m y‖ := by
    refine (summable_exp_heat1D' ht).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun m ↦ ?_
    refine (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
      (integrable_const (Real.exp (-4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * t)))
      (.of_forall fun y ↦ ?_)).trans_eq (by simp)
    dsimp only [F]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      norm_fourier_apply, norm_fourier_apply, mul_one, mul_one]
  simp_rw [hpt]
  rw [← integral_tsum_of_summable_integral_norm hint hns]
  have hterm : ∀ m : ℤ, ∫ y : UnitAddTorus (Fin 1), F m y =
      if m = k then (Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) : ℂ) *
        (fourier k (x 0) : ℂ) else 0 := fun m ↦ by
    have hrew : (fun y : UnitAddTorus (Fin 1) ↦ F m y) = fun y ↦
        ((Real.exp (-4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * t) : ℂ) * (fourier m (x 0) : ℂ)) *
          (fourier (k - m) (y 0) : ℂ) := funext fun y ↦ by
      dsimp only [F]
      have h1 : (fourier m ((x - y) 0) : ℂ) * (fourier k (y 0) : ℂ) =
          (fourier m (x 0) : ℂ) * (fourier (k - m) (y 0) : ℂ) := by
        rw [Pi.sub_apply, fourier_apply_sub, mul_assoc, ← fourier_add, neg_add_eq_sub]
      rw [mul_assoc, h1, ← mul_assoc]
    rw [hrew, integral_const_mul, integral_fourier_torus1D]
    by_cases hmk : m = k
    · subst hmk; simp
    · have hne : k - m ≠ 0 := sub_ne_zero.mpr (Ne.symm hmk)
      simp [hmk, hne]
  simp_rw [hterm]
  rw [tsum_eq_single k fun m hm ↦ by simp [hm]]; simp

/-- Chapman–Kolmogorov semigroup identity for `torusHeatKernel1D`:
$\int_{\mathbb{T}^1} p_s(x - y) p_t(y)\,\mathrm{d}y = p_{s+t}(x)$ for $s, t > 0$. -/
theorem torusHeatKernel1D_semigroup {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x : UnitAddTorus (Fin 1)) :
    ∫ y : UnitAddTorus (Fin 1), torusHeatKernel1D s (x - y) * torusHeatKernel1D t y =
      torusHeatKernel1D (s + t) x := by
  have hcomplex : ∫ y : UnitAddTorus (Fin 1),
      (torusHeatKernel1D s (x - y) : ℂ) * (torusHeatKernel1D t y : ℂ) =
      (torusHeatKernel1D (s + t) x : ℂ) := by
    let F : ℤ → UnitAddTorus (Fin 1) → ℂ := fun k y ↦
      (Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) : ℂ) *
        ((torusHeatKernel1D s (x - y) : ℂ) * (fourier k (y 0) : ℂ))
    have hpt : ∀ y : UnitAddTorus (Fin 1),
        (torusHeatKernel1D s (x - y) : ℂ) * (torusHeatKernel1D t y : ℂ) =
          ∑' k : ℤ, F k y := by
      intro y; rw [torusHeatKernel1D_complex_eq ht, ← tsum_mul_left]
      exact tsum_congr fun k ↦ by dsimp only [F]; ring
    have hint : ∀ k : ℤ, Integrable (F k) volume := fun k ↦ by
      have hc : Continuous (F k) := by
        have := continuous_torusHeatKernel1D hs
        fun_prop
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hns : Summable fun k : ℤ ↦ ∫ y : UnitAddTorus (Fin 1), ‖F k y‖ := by
      let C : ℝ := 1 + (2 * Real.sqrt (Real.pi * s))⁻¹
      refine ((summable_exp_heat1D' ht).mul_left C).of_nonneg_of_le
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
      refine (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const (C * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t)))
        (.of_forall fun y ↦ ?_)).trans_eq (by simp)
      dsimp only [F]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (torusHeatKernel1D_nonneg s _), norm_fourier_apply, mul_one, mul_comm]
      exact mul_le_mul_of_nonneg_right (torusHeatKernel1D_le hs _) (Real.exp_pos _).le
    simp_rw [hpt]
    rw [← integral_tsum_of_summable_integral_norm hint hns,
      torusHeatKernel1D_complex_eq (add_pos hs ht)]
    refine tsum_congr fun k ↦ ?_
    dsimp only [F]
    rw [integral_const_mul, integral_torusHeatKernel1D_mul_fourier hs k x, ← mul_assoc,
      ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2; congr 1; ring
  have hre : (∫ y : UnitAddTorus (Fin 1),
      (torusHeatKernel1D s (x - y) : ℂ) * (torusHeatKernel1D t y : ℂ)).re =
      torusHeatKernel1D (s + t) x := by
    rw [hcomplex, Complex.ofReal_re]
  rw [← hre]
  have hint_c : Integrable (fun y : UnitAddTorus (Fin 1) ↦
      (torusHeatKernel1D s (x - y) : ℂ) * (torusHeatKernel1D t y : ℂ)) := by
    have hc : Continuous fun y : UnitAddTorus (Fin 1) ↦
        (torusHeatKernel1D s (x - y) : ℂ) * (torusHeatKernel1D t y : ℂ) := by
      have := continuous_torusHeatKernel1D hs
      have := continuous_torusHeatKernel1D ht
      fun_prop
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [show (∫ y : UnitAddTorus (Fin 1),
      (torusHeatKernel1D s (x - y) : ℂ) * (torusHeatKernel1D t y : ℂ)).re =
      ∫ y : UnitAddTorus (Fin 1),
        ((torusHeatKernel1D s (x - y) : ℂ) * (torusHeatKernel1D t y : ℂ)).re from
    (Complex.reCLM.integral_comp_comm hint_c).symm]
  exact integral_congr_ae (.of_forall fun y ↦ by
    dsimp only; rw [← Complex.ofReal_mul, Complex.ofReal_re])

/-- Exact $L^2$ norm identity: $\int_{\mathbb{T}^1} p_t(y)^2\,\mathrm{d}y = p_{2t}(0)$ for
$t > 0$. -/
theorem integral_torusHeatKernel1D_sq {t : ℝ} (ht : 0 < t) :
    ∫ y : UnitAddTorus (Fin 1), torusHeatKernel1D t y ^ 2 = torusHeatKernel1D (2 * t) 0 := by
  have h := torusHeatKernel1D_semigroup ht ht 0
  rw [show t + t = 2 * t by ring] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [zero_sub, torusHeatKernel1D_neg, sq]

end FourierAndSemigroup

/-! ### Section 3: Quantitative spatial and temporal increment estimates -/

section IncrementEstimates

private lemma abs_one_sub_fourier_le (k : ℤ) (r : ℝ) :
    ‖(1 : ℂ) - (fourier k (r : AddCircle (1 : ℝ)) : ℂ)‖ ≤
      2 * min 1 (Real.pi * |(k : ℝ)| * |r|) := by
  have h1 : ‖(1 : ℂ) - (fourier k (r : AddCircle (1 : ℝ)) : ℂ)‖ ≤ 2 := by
    calc ‖(1 : ℂ) - (fourier k (r : AddCircle (1 : ℝ)) : ℂ)‖
        ≤ ‖(1 : ℂ)‖ + ‖(fourier k (r : AddCircle (1 : ℝ)) : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_one, norm_fourier_apply]; norm_num
  have h2 : ‖(1 : ℂ) - (fourier k (r : AddCircle (1 : ℝ)) : ℂ)‖ ≤
      2 * (Real.pi * |(k : ℝ)| * |r|) := by
    rw [fourier_coe_apply, norm_sub_rev]
    have heq : (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (1 : ℝ)) =
        Complex.I * (((2 * Real.pi * (k : ℝ) * r) : ℝ) : ℂ) := by push_cast; ring
    rw [heq]
    calc ‖Complex.exp (Complex.I * (((2 * Real.pi * (k : ℝ) * r) : ℝ) : ℂ)) - 1‖
        ≤ ‖2 * Real.pi * (k : ℝ) * r‖ :=
          Real.norm_exp_I_mul_ofReal_sub_one_le
      _ = |2 * Real.pi * (k : ℝ) * r| := Real.norm_eq_abs _
      _ = 2 * (Real.pi * |(k : ℝ)| * |r|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]; ring
  exact (le_min h1 h2).trans_eq (by rw [mul_min_of_nonneg _ _ zero_le_two, mul_one])

private lemma rpow_half_mul_exp_neg_le (u : ℝ) (hu : 0 < u) :
    u ^ (1 / 2 : ℝ) * Real.exp (-u) ≤ 1 := by
  have h1 : u ^ (1 / 2 : ℝ) ≤ 1 + u := by
    rcases le_total u 1 with h | h
    · exact (Real.rpow_le_one hu.le h (by norm_num)).trans (by linarith)
    · exact (Real.rpow_le_rpow_of_exponent_le h (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans
        (by rw [Real.rpow_one]; linarith)
  have h2 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  calc u ^ (1 / 2 : ℝ) * Real.exp (-u)
      ≤ Real.exp u * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- Pointwise spatial Hölder estimate on the periodic 1D heat kernel:
$|p_t(x) - p_t(x - r)| \le 4 |r|^{1/2} t^{-3/4}$ for all $t > 0$, $x \in \mathbb{T}^1$, and
$r \in \mathbb{R}$. -/
theorem torusHeatKernel1D_sub_le {t : ℝ} (ht : 0 < t) (x : UnitAddTorus (Fin 1)) (r : ℝ) :
    |torusHeatKernel1D t x - torusHeatKernel1D t (x - torusQuotient 1 (fun _ ↦ r))| ≤
      4 * |r| ^ (1 / 2 : ℝ) * t ^ (-(3 / 4 : ℝ)) := by
  have hcmplx : ((torusHeatKernel1D t x -
      torusHeatKernel1D t (x - torusQuotient 1 (fun _ ↦ r)) : ℝ) : ℂ) =
      ∑' k : ℤ, (Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) : ℂ) *
        (fourier k (x 0) : ℂ) * ((1 : ℂ) - (fourier k (-(r : AddCircle (1 : ℝ))) : ℂ)) := by
    rw [Complex.ofReal_sub, torusHeatKernel1D_complex_eq ht, torusHeatKernel1D_complex_eq ht]
    have hs1 : Summable fun k : ℤ ↦
        (Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) : ℂ) * (fourier k (x 0) : ℂ) :=
      Summable.of_norm ((summable_exp_heat1D' ht).congr fun k ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          norm_fourier_apply, mul_one])
    have hs2 : Summable fun k : ℤ ↦
        (Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) : ℂ) *
          (fourier k ((x - torusQuotient 1 (fun _ ↦ r)) 0) : ℂ) :=
      Summable.of_norm ((summable_exp_heat1D' ht).congr fun k ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          norm_fourier_apply, mul_one])
    rw [← hs1.tsum_sub hs2]
    refine tsum_congr fun k ↦ ?_
    have hmul : (fourier k ((x - torusQuotient 1 (fun _ ↦ r)) 0) : ℂ) =
        (fourier k (x 0) : ℂ) * (fourier k (-(r : AddCircle (1 : ℝ))) : ℂ) := by
      rw [Pi.sub_apply, torusQuotient_apply, sub_eq_add_neg, fourier_apply_add]
    rw [hmul]; ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hcmplx]
  have hbound : ∀ k : ℤ,
      ‖(Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) : ℂ) * (fourier k (x 0) : ℂ) *
        ((1 : ℂ) - (fourier k (-(r : AddCircle (1 : ℝ))) : ℂ))‖ ≤
        2 * Real.pi ^ (1 / 2 : ℝ) * |r| ^ (1 / 2 : ℝ) *
          (|(k : ℝ)| ^ (1 / 2 : ℝ) *
            Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t)) := fun k ↦ by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      norm_fourier_apply, mul_one]
    have hneg : (-(r : AddCircle (1 : ℝ))) = ((-r : ℝ) : AddCircle (1 : ℝ)) := by simp
    rw [hneg]
    have hle := abs_one_sub_fourier_le k (-r)
    rw [abs_neg] at hle
    have hmin : min 1 (Real.pi * |(k : ℝ)| * |r|) ≤
        (Real.pi * |(k : ℝ)| * |r|) ^ (1 / 2 : ℝ) := by
      rcases le_total 1 (Real.pi * |(k : ℝ)| * |r|) with h | h
      · rw [min_eq_left h]
        exact Real.one_le_rpow h (by norm_num)
      · rw [min_eq_right h]
        have hnn : 0 ≤ Real.pi * |(k : ℝ)| * |r| := by positivity
        rcases eq_or_lt_of_le hnn with h0 | hpos
        · rw [← h0, Real.zero_rpow (by norm_num)]
        · simpa using Real.rpow_le_rpow_of_exponent_ge hpos h (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have hsplit : (Real.pi * |(k : ℝ)| * |r|) ^ (1 / 2 : ℝ) =
        Real.pi ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * |r| ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (abs_nonneg r),
        Real.mul_rpow Real.pi_pos.le (abs_nonneg _)]
    calc Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) *
            ‖(1 : ℂ) - (fourier k ((-r : ℝ) : AddCircle (1 : ℝ)) : ℂ)‖
        ≤ Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) *
            (2 * (Real.pi * |(k : ℝ)| * |r|) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hle.trans (mul_le_mul_of_nonneg_left hmin zero_le_two))
            (Real.exp_pos _).le
      _ = 2 * Real.pi ^ (1 / 2 : ℝ) * |r| ^ (1 / 2 : ℝ) *
            (|(k : ℝ)| ^ (1 / 2 : ℝ) * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t)) := by
          rw [hsplit]; ring
  have hsum_k : Summable fun k : ℤ ↦
      |(k : ℝ)| ^ (1 / 2 : ℝ) * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) := by
    refine (summable_exp_heat1D_poly ht 1).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      simpa using Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have htsum_le : ∑' k : ℤ,
      |(k : ℝ)| ^ (1 / 2 : ℝ) * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) ≤
      (2 * Real.pi ^ (1 / 2 : ℝ))⁻¹ * 4 * t ^ (-(3 / 4 : ℝ)) := by
    have hterm_le : ∀ k : ℤ, k ≠ 0 →
        |(k : ℝ)| ^ (1 / 2 : ℝ) * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) ≤
          (2 * Real.pi ^ 2 * t) ^ (-(1 / 4 : ℝ)) *
            Real.exp (-2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) := fun k hk ↦ by
      have hkpos : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
      have hu : 0 < 2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t := by positivity
      have hpow_u : (2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) ^ (1 / 2 : ℝ) =
          (2 * Real.pi ^ 2 * t) ^ (1 / 2 : ℝ) * |(k : ℝ)| := by
        rw [show 2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t =
            (2 * Real.pi ^ 2 * t) * (k : ℝ) ^ 2 by ring,
          Real.mul_rpow (by positivity) (sq_nonneg _),
          show ((k : ℝ) ^ 2) ^ (1 / 2 : ℝ) = Real.sqrt ((k : ℝ) ^ 2) by
            rw [Real.sqrt_eq_rpow],
          Real.sqrt_sq_eq_abs]
      have hpow_q : (2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) ^ (1 / 4 : ℝ) =
          (2 * Real.pi ^ 2 * t) ^ (1 / 4 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) := by
        have h2 : (2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) ^ (1 / 4 : ℝ) =
            ((2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_mul hu.le]; norm_num
        rw [h2, hpow_u, Real.mul_rpow (by positivity) (abs_nonneg _),
          ← Real.rpow_mul (by positivity)]
        norm_num
      have hkey4 : (2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) ^ (1 / 4 : ℝ) *
          Real.exp (-2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) ≤ 1 := by
        have h14 : (2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) ^ (1 / 4 : ℝ) ≤
            1 + 2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t := by
          rcases le_total (2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) 1 with h | h
          · exact (Real.rpow_le_one hu.le h (by norm_num)).trans (by linarith)
          · exact (Real.rpow_le_rpow_of_exponent_le h (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans
              (by rw [Real.rpow_one]; linarith)
        calc (2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) ^ (1 / 4 : ℝ) *
              Real.exp (-2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t)
            ≤ Real.exp (2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) *
                Real.exp (-(2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t)) := by
              rw [show -2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t = -(2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t)
                by ring]
              have hexp_ge := Real.add_one_le_exp (2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t)
              exact mul_le_mul_of_nonneg_right (h14.trans (by linarith)) (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hsplit_exp : Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) =
          Real.exp (-2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) *
            Real.exp (-2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit_exp, ← mul_assoc]
      have hinv : (2 * Real.pi ^ 2 * t) ^ (-(1 / 4 : ℝ)) *
          (2 * Real.pi ^ 2 * t) ^ (1 / 4 : ℝ) = 1 := by
        rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
      have hle_k : |(k : ℝ)| ^ (1 / 2 : ℝ) * Real.exp (-2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) ≤
          (2 * Real.pi ^ 2 * t) ^ (-(1 / 4 : ℝ)) := by
        calc |(k : ℝ)| ^ (1 / 2 : ℝ) * Real.exp (-2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t)
            = (2 * Real.pi ^ 2 * t) ^ (-(1 / 4 : ℝ)) *
                ((2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) ^ (1 / 4 : ℝ) *
                  Real.exp (-2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t)) := by
              rw [hpow_q, ← mul_assoc, ← mul_assoc, hinv, one_mul]
          _ ≤ (2 * Real.pi ^ 2 * t) ^ (-(1 / 4 : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left hkey4 (by positivity)
          _ = (2 * Real.pi ^ 2 * t) ^ (-(1 / 4 : ℝ)) := mul_one _
      exact mul_le_mul_of_nonneg_right hle_k (Real.exp_pos _).le
    have hsum_half : Summable fun k : ℤ ↦ Real.exp (-2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) :=
      (summable_exp_heat1D' (half_pos ht)).congr fun k ↦ congrArg Real.exp (by ring)
    have hnz_sum : ∑' k : ℤ, (if k = 0 then (0 : ℝ) else
        Real.exp (-2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t)) ≤
        (2 * Real.sqrt (Real.pi * (t / 2)))⁻¹ := by
      have hfull := torusHeatKernel1D_le (half_pos ht) 0
      have heq0 : torusHeatKernel1D (t / 2) 0 =
          1 + ∑' k : ℤ, (if k = 0 then (0 : ℝ) else
            Real.exp (-2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t)) := by
        rw [torusHeatKernel1D_of_pos (half_pos ht)]
        have hsimp : (fun k : ℤ ↦ Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (t / 2)) *
            (fourier k ((0 : UnitAddTorus (Fin 1)) 0) : ℂ).re) =
            fun k : ℤ ↦ Real.exp (-2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) := by
          ext k
          rw [Pi.zero_apply, fourier_eval_zero, Complex.one_re, mul_one]
          congr 1; ring
        rw [hsimp, hsum_half.tsum_eq_add_tsum_ite (0 : ℤ)]
        simp
      linarith
    have hle1 : ∑' k : ℤ, |(k : ℝ)| ^ (1 / 2 : ℝ) *
          Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) ≤
        (2 * Real.pi ^ 2 * t) ^ (-(1 / 4 : ℝ)) *
          ∑' k : ℤ, (if k = 0 then (0 : ℝ) else
            Real.exp (-2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t)) := by
      rw [← tsum_mul_left]
      have hsum_ite : Summable fun k : ℤ ↦
          if k = 0 then (0 : ℝ) else Real.exp (-2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) :=
        hsum_half.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
          (fun k ↦ by split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl])
      refine hsum_k.tsum_le_tsum (fun k ↦ ?_) (hsum_ite.mul_left _)
      by_cases hk : k = 0
      · subst hk; simp
      · simp only [hk, ↓reduceIte]; exact hterm_le k hk
    refine hle1.trans ((mul_le_mul_of_nonneg_left hnz_sum (by positivity)).trans ?_)
    have hconst : (2 * Real.pi ^ 2 * t) ^ (-(1 / 4 : ℝ)) *
        (2 * Real.sqrt (Real.pi * (t / 2)))⁻¹ ≤
        ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.pi)⁻¹ * t ^ (-(3 / 4 : ℝ)) := by
      have hlhs1 : (2 * Real.pi ^ 2 * t) ^ (-(1 / 4 : ℝ)) =
          (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.pi ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 4 : ℝ)) := by
        rw [Real.mul_rpow (by positivity) ht.le, Real.mul_rpow zero_le_two (sq_nonneg Real.pi),
          show (Real.pi ^ 2) ^ (-(1 / 4 : ℝ)) = Real.pi ^ (-(1 / 2 : ℝ)) by
            rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]; norm_num]
      have hlhs2 : (2 * Real.sqrt (Real.pi * (t / 2)))⁻¹ =
          (2 : ℝ)⁻¹ * (Real.pi ^ (-(1 / 2 : ℝ)) *
            (t ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (1 / 2 : ℝ))) := by
        rw [Real.sqrt_eq_rpow, Real.mul_rpow Real.pi_pos.le (half_pos ht).le,
          Real.div_rpow ht.le zero_le_two, mul_inv, mul_inv, inv_div,
          ← Real.rpow_neg Real.pi_pos.le,
          div_eq_mul_inv ((2 : ℝ) ^ (1 / 2 : ℝ)), ← Real.rpow_neg ht.le]
        ring
      have h2sim : (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (2 : ℝ)⁻¹ * (2 : ℝ) ^ (1 / 2 : ℝ) =
          (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
        rw [← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        congr 1; norm_num
      have hpi_sim : Real.pi ^ (-(1 / 2 : ℝ)) * Real.pi ^ (-(1 / 2 : ℝ)) = Real.pi⁻¹ := by
        rw [← Real.rpow_add Real.pi_pos, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
          Real.rpow_neg_one]
      have ht_sim : t ^ (-(1 / 4 : ℝ)) * t ^ (-(1 / 2 : ℝ)) = t ^ (-(3 / 4 : ℝ)) := by
        rw [← Real.rpow_add ht]; congr 1; norm_num
      rw [hlhs1, hlhs2]
      calc (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.pi ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 4 : ℝ)) *
              ((2 : ℝ)⁻¹ * (Real.pi ^ (-(1 / 2 : ℝ)) *
                (t ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (1 / 2 : ℝ))))
          = ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * (2 : ℝ)⁻¹ * (2 : ℝ) ^ (1 / 2 : ℝ)) *
              (Real.pi ^ (-(1 / 2 : ℝ)) * Real.pi ^ (-(1 / 2 : ℝ))) *
              (t ^ (-(1 / 4 : ℝ)) * t ^ (-(1 / 2 : ℝ))) := by ring
        _ = (2 : ℝ) ^ (-(3 / 4 : ℝ)) * Real.pi⁻¹ * t ^ (-(3 / 4 : ℝ)) := by
            rw [h2sim, hpi_sim, ht_sim]
        _ ≤ ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.pi)⁻¹ * t ^ (-(3 / 4 : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [mul_inv, ← Real.rpow_neg zero_le_two]
            refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr Real.pi_pos.le)
            exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    have hnum : ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.pi)⁻¹ ≤
        (2 * Real.pi ^ (1 / 2 : ℝ))⁻¹ * 4 := by
      have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
      have hpi2 : (1 : ℝ) ≤ Real.pi ^ (1 / 2 : ℝ) := Real.one_le_rpow hpi1 (by norm_num)
      have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) :=
        Real.one_le_rpow one_le_two (by norm_num)
      have hprod : 2 * Real.pi ^ (1 / 2 : ℝ) ≤ 4 * ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.pi) := by
        have hsqrt_le : Real.pi ^ (1 / 2 : ℝ) ≤ Real.pi := by
          simpa using Real.rpow_le_rpow_of_exponent_le hpi1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
        nlinarith [Real.pi_pos]
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity), inv_mul_eq_div,
        div_le_iff₀ (by positivity)]
      linarith
    exact hconst.trans (mul_le_mul_of_nonneg_right hnum (by positivity))
  calc ‖∑' k : ℤ, (Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) : ℂ) *
          (fourier k (x 0) : ℂ) * ((1 : ℂ) - (fourier k (-(r : AddCircle (1 : ℝ))) : ℂ))‖
      ≤ ∑' k : ℤ, ‖(Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) : ℂ) *
          (fourier k (x 0) : ℂ) *
          ((1 : ℂ) - (fourier k (-(r : AddCircle (1 : ℝ))) : ℂ))‖ :=
        norm_tsum_le_tsum_norm
          ((hsum_k.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound)
    _ ≤ ∑' k : ℤ, 2 * Real.pi ^ (1 / 2 : ℝ) * |r| ^ (1 / 2 : ℝ) *
          (|(k : ℝ)| ^ (1 / 2 : ℝ) * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t)) :=
        ((hsum_k.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound).tsum_le_tsum hbound
          (hsum_k.mul_left _)
    _ = 2 * Real.pi ^ (1 / 2 : ℝ) * |r| ^ (1 / 2 : ℝ) *
          ∑' k : ℤ, |(k : ℝ)| ^ (1 / 2 : ℝ) *
            Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * t) :=
        tsum_mul_left
    _ ≤ 2 * Real.pi ^ (1 / 2 : ℝ) * |r| ^ (1 / 2 : ℝ) *
          ((2 * Real.pi ^ (1 / 2 : ℝ))⁻¹ * 4 * t ^ (-(3 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left htsum_le (by positivity)
    _ = 4 * |r| ^ (1 / 2 : ℝ) * t ^ (-(3 / 4 : ℝ)) := by
        have hne : 2 * Real.pi ^ (1 / 2 : ℝ) ≠ 0 := by positivity
        field_simp [hne]

/-- Exact $L^2$ spatial increment identity for `torusHeatKernel1D`:
$\int_{\mathbb{T}^1} (p_t(y) - p_t(y - h))^2\,\mathrm{d}y = 2 (p_{2t}(0) - p_{2t}(h))$. -/
theorem integral_torusHeatKernel1D_sub_sq {t : ℝ} (ht : 0 < t) (h : UnitAddTorus (Fin 1)) :
    ∫ y : UnitAddTorus (Fin 1), (torusHeatKernel1D t y - torusHeatKernel1D t (y - h)) ^ 2 =
      2 * (torusHeatKernel1D (2 * t) 0 - torusHeatKernel1D (2 * t) h) := by
  have hint1 : Integrable (fun y : UnitAddTorus (Fin 1) ↦ torusHeatKernel1D t y ^ 2) :=
    ((continuous_torusHeatKernel1D ht).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun y : UnitAddTorus (Fin 1) ↦ torusHeatKernel1D t (y - h) ^ 2) :=
    (((continuous_torusHeatKernel1D ht).comp (continuous_id.sub continuous_const)).pow 2
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hint12 : Integrable (fun y : UnitAddTorus (Fin 1) ↦
      torusHeatKernel1D t y * torusHeatKernel1D t (y - h)) :=
    ((continuous_torusHeatKernel1D ht).mul
      ((continuous_torusHeatKernel1D ht).comp (continuous_id.sub continuous_const))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hint1_add : Integrable (fun y : UnitAddTorus (Fin 1) ↦
      torusHeatKernel1D t y ^ 2 + torusHeatKernel1D t (y - h) ^ 2) := hint1.add hint2
  have hexp : (fun y : UnitAddTorus (Fin 1) ↦
      (torusHeatKernel1D t y - torusHeatKernel1D t (y - h)) ^ 2) =
      fun y ↦ (torusHeatKernel1D t y ^ 2 + torusHeatKernel1D t (y - h) ^ 2) -
        2 * (torusHeatKernel1D t y * torusHeatKernel1D t (y - h)) := funext fun y ↦ by ring
  rw [hexp, integral_sub hint1_add (hint12.const_mul 2), integral_add hint1 hint2,
    integral_const_mul, integral_torusHeatKernel1D_sq ht]
  have hshift : ∫ y : UnitAddTorus (Fin 1), torusHeatKernel1D t (y - h) ^ 2 =
      torusHeatKernel1D (2 * t) 0 := by
    rw [show (fun y : UnitAddTorus (Fin 1) ↦ torusHeatKernel1D t (y - h) ^ 2) =
        fun y ↦ torusHeatKernel1D t (y + -h) ^ 2 from funext fun y ↦ by rw [sub_eq_add_neg],
      integral_add_right_eq_self (fun y ↦ torusHeatKernel1D t y ^ 2) (-h),
      integral_torusHeatKernel1D_sq ht]
  have hcross : ∫ y : UnitAddTorus (Fin 1), torusHeatKernel1D t y * torusHeatKernel1D t (y - h) =
      torusHeatKernel1D (2 * t) h := by
    have heq : (fun y : UnitAddTorus (Fin 1) ↦
        torusHeatKernel1D t y * torusHeatKernel1D t (y - h)) =
        fun y ↦ torusHeatKernel1D t (h - y) * torusHeatKernel1D t y := funext fun y ↦ by
      rw [mul_comm, ← torusHeatKernel1D_neg t (y - h), neg_sub]
    rw [heq, torusHeatKernel1D_semigroup ht ht h, show t + t = 2 * t by ring]
  rw [hshift, hcross]; ring

/-- Space-time $L^2$ spatial increment bound for `torusHeatKernel1D`:
$\int_0^T \int_{\mathbb{T}^1} (p_u(y) - p_u(y - r))^2\,\mathrm{d}y\,\mathrm{d}u
\le 32 T^{1/4} |r|^{1/2}$. -/
theorem integral_torusHeatKernel1D_sub_sq_space {T : ℝ} (hT : 0 < T) (r : ℝ) :
    ∫ u in Ioc 0 T, ∫ y : UnitAddTorus (Fin 1),
      (torusHeatKernel1D u y -
        torusHeatKernel1D u (y - torusQuotient 1 (fun _ ↦ r))) ^ 2 ≤
      32 * T ^ (1 / 4 : ℝ) * |r| ^ (1 / 2 : ℝ) := by
  have hbound : ∀ u ∈ Ioc (0 : ℝ) T,
      ∫ y : UnitAddTorus (Fin 1),
        (torusHeatKernel1D u y -
          torusHeatKernel1D u (y - torusQuotient 1 (fun _ ↦ r))) ^ 2 ≤
        8 * |r| ^ (1 / 2 : ℝ) * u ^ (-(3 / 4 : ℝ)) := fun u hu ↦ by
    have hu1 : 0 < u := hu.1
    rw [integral_torusHeatKernel1D_sub_sq hu1]
    have hsub := torusHeatKernel1D_sub_le (t := 2 * u) (by linarith) 0 r
    rw [zero_sub, torusHeatKernel1D_neg] at hsub
    have hle : torusHeatKernel1D (2 * u) 0 -
        torusHeatKernel1D (2 * u) (torusQuotient 1 (fun _ ↦ r)) ≤
        4 * |r| ^ (1 / 2 : ℝ) * (2 * u) ^ (-(3 / 4 : ℝ)) := (le_abs_self _).trans hsub
    have h2 : (2 * u) ^ (-(3 / 4 : ℝ)) ≤ u ^ (-(3 / 4 : ℝ)) := by
      rw [Real.mul_rpow zero_le_two hu1.le]
      exact mul_le_of_le_one_left (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num))
    calc 2 * (torusHeatKernel1D (2 * u) 0 -
            torusHeatKernel1D (2 * u) (torusQuotient 1 (fun _ ↦ r)))
        ≤ 2 * (4 * |r| ^ (1 / 2 : ℝ) * (2 * u) ^ (-(3 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left hle zero_le_two
      _ ≤ 2 * (4 * |r| ^ (1 / 2 : ℝ) * u ^ (-(3 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) zero_le_two
      _ = 8 * |r| ^ (1 / 2 : ℝ) * u ^ (-(3 / 4 : ℝ)) := by ring
  have hint_rhs : IntegrableOn (fun u : ℝ ↦ 8 * |r| ^ (1 / 2 : ℝ) * u ^ (-(3 / 4 : ℝ)))
      (Ioc 0 T) :=
    (intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : -(1 : ℝ) < -(3 / 4 : ℝ))).1.const_mul _
  have hint_lhs : IntegrableOn (fun u : ℝ ↦ ∫ y : UnitAddTorus (Fin 1),
      (torusHeatKernel1D u y -
        torusHeatKernel1D u (y - torusQuotient 1 (fun _ ↦ r))) ^ 2) (Ioc 0 T) := by
    refine hint_rhs.mono' ?_ ?_
    · have hmeas : Measurable fun u : ℝ ↦
          2 * (torusHeatKernel1D (2 * u) 0 -
            torusHeatKernel1D (2 * u) (torusQuotient 1 (fun _ ↦ r))) := by
        have hmk : ∀ x : UnitAddTorus (Fin 1), Measurable fun u : ℝ ↦
            torusHeatKernel1D (2 * u) x := fun x ↦ by
          have heq : (fun u : ℝ ↦ torusHeatKernel1D (2 * u) x) =
              fun u ↦ if 0 < 2 * u then
                ∑' k : ℤ, Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (2 * u)) *
                  (fourier k (x 0) : ℂ).re else 0 :=
            funext fun u ↦ rfl
          rw [heq]
          exact Measurable.ite
            (measurableSet_lt measurable_const (measurable_const.mul measurable_id))
            (Measurable.tsum fun k ↦ by fun_prop) measurable_const
        exact ((hmk 0).sub (hmk _)).const_mul 2
      refine hmeas.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact (integral_torusHeatKernel1D_sub_sq hu.1 _).symm
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact hbound u hu
  calc ∫ u in Ioc 0 T, ∫ y : UnitAddTorus (Fin 1),
          (torusHeatKernel1D u y - torusHeatKernel1D u (y - torusQuotient 1 (fun _ ↦ r))) ^ 2
      ≤ ∫ u in Ioc 0 T, 8 * |r| ^ (1 / 2 : ℝ) * u ^ (-(3 / 4 : ℝ)) :=
        setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc hbound
    _ = 8 * |r| ^ (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..T, u ^ (-(3 / 4 : ℝ)) := by
        rw [integral_const_mul, intervalIntegral.integral_of_le hT.le]
    _ = 8 * |r| ^ (1 / 2 : ℝ) * ((T ^ (-(3 / 4 : ℝ) + 1) - (0 : ℝ) ^ (-(3 / 4 : ℝ) + 1)) /
          (-(3 / 4 : ℝ) + 1)) := by
        rw [integral_rpow (Or.inl (by norm_num))]
    _ = 32 * T ^ (1 / 4 : ℝ) * |r| ^ (1 / 2 : ℝ) := by
        rw [show -(3 / 4 : ℝ) + 1 = 1 / 4 by norm_num, Real.zero_rpow (by norm_num), sub_zero]
        ring

/-- Space-time $L^2$ tail time-increment bound for `torusHeatKernel1D`:
$\int_{t'}^t \int_{\mathbb{T}^1} p_{t-u}(y)^2\,\mathrm{d}y\,\mathrm{d}u \le
(t - t') + (t - t')^{1/2}$. -/
theorem integral_torusHeatKernel1D_sq_tail {t' t : ℝ} (htt : t' ≤ t) :
    ∫ u in Ioc t' t, ∫ y : UnitAddTorus (Fin 1), torusHeatKernel1D (t - u) y ^ 2 ≤
      (t - t') + (t - t') ^ (1 / 2 : ℝ) := by
  rcases eq_or_lt_of_le htt with rfl | hlt
  · simp
  have hbound' : ∀ u ∈ Ioo t' t,
      ∫ y : UnitAddTorus (Fin 1), torusHeatKernel1D (t - u) y ^ 2 ≤
        1 + (1 / 2 : ℝ) * (t - u) ^ (-(1 / 2 : ℝ)) := fun u hu ↦ by
    have hpos : 0 < t - u := sub_pos.mpr hu.2
    rw [integral_torusHeatKernel1D_sq hpos]
    refine (torusHeatKernel1D_le (by linarith) 0).trans (add_le_add le_rfl ?_)
    have hge : 1 ≤ Real.sqrt (2 * Real.pi) :=
      Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
    have hsq_inv : (Real.sqrt (t - u))⁻¹ = (t - u) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le]
    rw [show Real.pi * (2 * (t - u)) = (2 * Real.pi) * (t - u) by ring,
      Real.sqrt_mul (by positivity), mul_inv, mul_inv, hsq_inv]
    calc (2 : ℝ)⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ * (t - u) ^ (-(1 / 2 : ℝ)))
        ≤ (2 : ℝ)⁻¹ * (1 * (t - u) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (inv_le_one_of_one_le₀ hge) (by positivity)) (by positivity)
      _ = (1 / 2 : ℝ) * (t - u) ^ (-(1 / 2 : ℝ)) := by ring
  have hcomp : IntervalIntegrable (fun u : ℝ ↦ (t - u) ^ (-(1 / 2 : ℝ))) volume t' t := by
    have h0 := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - t')
      (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ))
    simpa [sub_self, sub_sub_cancel] using (h0.comp_sub_left t).symm
  have hint_rhs : IntegrableOn (fun u : ℝ ↦ 1 + (1 / 2 : ℝ) * (t - u) ^ (-(1 / 2 : ℝ)))
      (Ioc t' t) :=
    (integrableOn_const (by simp)).add (hcomp.1.const_mul _)
  have hioo : (Ioo t' t : Set ℝ) =ᵐ[volume] Ioc t' t := Ioo_ae_eq_Ioc
  have hint_lhs : IntegrableOn (fun u : ℝ ↦ ∫ y : UnitAddTorus (Fin 1),
      torusHeatKernel1D (t - u) y ^ 2) (Ioc t' t) := by
    refine hint_rhs.mono' ?_ ?_
    · have hmeas : Measurable fun u : ℝ ↦ torusHeatKernel1D (2 * (t - u)) 0 := by
        have heq : (fun u : ℝ ↦ torusHeatKernel1D (2 * (t - u)) 0) =
            fun u ↦ if 0 < 2 * (t - u) then
              ∑' k : ℤ, Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (2 * (t - u))) *
                (fourier k ((0 : UnitAddTorus (Fin 1)) 0) : ℂ).re else 0 := funext fun _ ↦ rfl
        rw [heq]
        exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
          (Measurable.tsum fun k ↦ by fun_prop) measurable_const
      refine hmeas.aestronglyMeasurable.congr ?_
      rw [← Measure.restrict_congr_set hioo]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact (integral_torusHeatKernel1D_sq (sub_pos.mpr hu.2)).symm
    · rw [← Measure.restrict_congr_set hioo]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact hbound' u hu
  rw [← Measure.restrict_congr_set hioo]
  calc ∫ u in Ioo t' t, ∫ y : UnitAddTorus (Fin 1), torusHeatKernel1D (t - u) y ^ 2
      ≤ ∫ u in Ioo t' t, (1 + (1 / 2 : ℝ) * (t - u) ^ (-(1 / 2 : ℝ))) :=
        setIntegral_mono_on (hint_lhs.mono_set Ioo_subset_Ioc_self)
          (hint_rhs.mono_set Ioo_subset_Ioc_self) measurableSet_Ioo hbound'
    _ = ∫ u in Ioc t' t, (1 + (1 / 2 : ℝ) * (t - u) ^ (-(1 / 2 : ℝ))) :=
        Measure.restrict_congr_set hioo ▸ rfl
    _ = ∫ u in t'..t, (1 + (1 / 2 : ℝ) * (t - u) ^ (-(1 / 2 : ℝ))) :=
        (intervalIntegral.integral_of_le htt).symm
    _ = (∫ _ in t'..t, (1 : ℝ)) +
          (1 / 2 : ℝ) * ∫ u in t'..t, (t - u) ^ (-(1 / 2 : ℝ)) := by
        rw [intervalIntegral.integral_add intervalIntegrable_const (hcomp.const_mul _),
          intervalIntegral.integral_const_mul]
    _ = (t - t') + (t - t') ^ (1 / 2 : ℝ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_one,
          intervalIntegral.integral_comp_sub_left (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ))) t,
          sub_self, integral_rpow (Or.inl (by norm_num)),
          show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num), sub_zero]
        ring

/-- Space-time $L^2$ past time-increment bound for `torusHeatKernel1D`:
$\int_0^{t'} \int_{\mathbb{T}^1} (p_{t-u}(y) - p_{t'-u}(y))^2\,\mathrm{d}y\,\mathrm{d}u \le
2 (t - t')^{1/2}$ for $0 \le t' \le t$. -/
theorem integral_torusHeatKernel1D_sub_sq_time {t' t : ℝ} (ht' : 0 ≤ t') (htt : t' ≤ t) :
    ∫ u in Ioc 0 t', ∫ y : UnitAddTorus (Fin 1),
      (torusHeatKernel1D (t - u) y - torusHeatKernel1D (t' - u) y) ^ 2 ≤
      2 * (t - t') ^ (1 / 2 : ℝ) := by
  rcases eq_or_lt_of_le ht' with rfl | ht'pos
  · rw [Ioc_self, Measure.restrict_empty, integral_zero_measure]; positivity
  rcases eq_or_lt_of_le htt with rfl | hlt
  · simp
  have hpoint : ∀ u ∈ Ioo (0 : ℝ) t',
      ∫ y : UnitAddTorus (Fin 1),
        (torusHeatKernel1D (t - u) y - torusHeatKernel1D (t' - u) y) ^ 2 =
        torusHeatKernel1D (2 * (t - u)) 0 - 2 * torusHeatKernel1D ((t - u) + (t' - u)) 0 +
          torusHeatKernel1D (2 * (t' - u)) 0 := fun u hu ↦ by
    have h1 : 0 < t - u := by linarith [hu.2]
    have h2 : 0 < t' - u := sub_pos.mpr hu.2
    have hi1 : Integrable (fun y : UnitAddTorus (Fin 1) ↦ torusHeatKernel1D (t - u) y ^ 2) :=
      ((continuous_torusHeatKernel1D h1).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun y : UnitAddTorus (Fin 1) ↦ torusHeatKernel1D (t' - u) y ^ 2) :=
      ((continuous_torusHeatKernel1D h2).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi12 : Integrable (fun y : UnitAddTorus (Fin 1) ↦
        torusHeatKernel1D (t - u) y * torusHeatKernel1D (t' - u) y) :=
      ((continuous_torusHeatKernel1D h1).mul (continuous_torusHeatKernel1D h2)
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    have hi1_add : Integrable (fun y : UnitAddTorus (Fin 1) ↦
        torusHeatKernel1D (t - u) y ^ 2 + torusHeatKernel1D (t' - u) y ^ 2) := hi1.add hi2
    have hexp : (fun y : UnitAddTorus (Fin 1) ↦
        (torusHeatKernel1D (t - u) y - torusHeatKernel1D (t' - u) y) ^ 2) =
        fun y ↦ (torusHeatKernel1D (t - u) y ^ 2 + torusHeatKernel1D (t' - u) y ^ 2) -
          2 * (torusHeatKernel1D (t - u) y * torusHeatKernel1D (t' - u) y) :=
      funext fun y ↦ by ring
    rw [hexp, integral_sub hi1_add (hi12.const_mul 2), integral_add hi1 hi2,
      integral_const_mul, integral_torusHeatKernel1D_sq h1, integral_torusHeatKernel1D_sq h2]
    have hcross : ∫ y : UnitAddTorus (Fin 1),
        torusHeatKernel1D (t - u) y * torusHeatKernel1D (t' - u) y =
        torusHeatKernel1D ((t - u) + (t' - u)) 0 := by
      have heq : (fun y : UnitAddTorus (Fin 1) ↦
          torusHeatKernel1D (t - u) y * torusHeatKernel1D (t' - u) y) =
          fun y ↦ torusHeatKernel1D (t - u) (0 - y) * torusHeatKernel1D (t' - u) y :=
        funext fun y ↦ by rw [zero_sub, torusHeatKernel1D_neg]
      rw [heq, torusHeatKernel1D_semigroup h1 h2 0]
    rw [hcross]; ring
  let d : ℝ := t - t'
  have hd : 0 < d := sub_pos.mpr hlt
  have hioo : (Ioo (0 : ℝ) t' : Set ℝ) =ᵐ[volume] Ioc 0 t' := Ioo_ae_eq_Ioc
  have hterm_id : ∀ u ∈ Ioo (0 : ℝ) t',
      torusHeatKernel1D (2 * (t - u)) 0 - 2 * torusHeatKernel1D ((t - u) + (t' - u)) 0 +
        torusHeatKernel1D (2 * (t' - u)) 0 =
      ∑' k : ℤ, Real.exp (-8 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (t' - u)) *
        (1 - Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * d)) ^ 2 := fun u hu ↦ by
    have h1 : 0 < t - u := by linarith [hu.2]
    have h2 : 0 < t' - u := sub_pos.mpr hu.2
    rw [torusHeatKernel1D_of_pos (by linarith), torusHeatKernel1D_of_pos (by linarith),
      torusHeatKernel1D_of_pos (by linarith)]
    simp_rw [Pi.zero_apply, fourier_eval_zero, Complex.one_re, mul_one]
    have hs1 := summable_exp_heat1D' (t := 2 * (t - u)) (by linarith)
    have hs2 := (summable_exp_heat1D' (t := (t - u) + (t' - u)) (by linarith)).mul_left 2
    have hs3 := summable_exp_heat1D' (t := 2 * (t' - u)) (by linarith)
    rw [← tsum_mul_left, ← hs1.tsum_sub hs2, ← (hs1.sub hs2).tsum_add hs3]
    refine tsum_congr fun k ↦ ?_
    have he1 : Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (2 * (t - u))) =
        Real.exp (-8 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (t' - u)) *
          Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * d) ^ 2 := by
      rw [sq (Real.exp _), ← Real.exp_add, ← Real.exp_add]; congr 1; simp only [d]; ring
    have he2 : Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * ((t - u) + (t' - u))) =
        Real.exp (-8 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (t' - u)) *
          Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * d) := by
      rw [← Real.exp_add]; congr 1; simp only [d]; ring
    have he3 : Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (2 * (t' - u))) =
        Real.exp (-8 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (t' - u)) := by congr 1; ring
    rw [he1, he2, he3]; ring
  let G : ℤ → ℝ → ℝ := fun k u ↦
    Real.exp (-8 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (t' - u)) *
      (1 - Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * d)) ^ 2
  have hG_int : ∀ k : ℤ, IntegrableOn (G k) (Ioo 0 t') := fun k ↦
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  have hG_eval : ∀ k : ℤ, ∫ u in Ioo 0 t', G k u ≤
      if k = 0 then 0 else
        (8 * Real.pi ^ 2 * (k : ℝ) ^ 2)⁻¹ *
          (1 - Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * d)) ^ 2 := fun k ↦ by
    by_cases hk : k = 0
    · subst hk; simp [G]
    · simp only [hk, ↓reduceIte]
      have hc : 0 < 8 * Real.pi ^ 2 * (k : ℝ) ^ 2 := by
        have : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk; positivity
      rw [show ∫ u in Ioo 0 t', G k u =
          (∫ u in (0 : ℝ)..t', Real.exp (-8 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (t' - u))) *
            (1 - Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * d)) ^ 2 by
        dsimp only [G]; rw [integral_mul_const, Measure.restrict_congr_set hioo,
          intervalIntegral.integral_of_le ht']]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [intervalIntegral.integral_comp_sub_left
          (fun r : ℝ ↦ Real.exp (-8 * Real.pi ^ 2 * (k : ℝ) ^ 2 * r)) t', sub_self, sub_zero]
      have hderiv : ∀ r ∈ uIcc 0 t',
          HasDerivAt (fun x : ℝ ↦ -(8 * Real.pi ^ 2 * (k : ℝ) ^ 2)⁻¹ *
            Real.exp (-(8 * Real.pi ^ 2 * (k : ℝ) ^ 2) * x))
            (Real.exp (-8 * Real.pi ^ 2 * (k : ℝ) ^ 2 * r)) r := fun r _ ↦ by
        have h1 := ((hasDerivAt_id' r).const_mul (-(8 * Real.pi ^ 2 * (k : ℝ) ^ 2))).exp
        have h2 := h1.const_mul (-(8 * Real.pi ^ 2 * (k : ℝ) ^ 2)⁻¹)
        refine h2.congr_deriv ?_
        have hne : 8 * Real.pi ^ 2 * (k : ℝ) ^ 2 ≠ 0 := hc.ne'
        rw [show -(8 * Real.pi ^ 2 * (k : ℝ) ^ 2) * r =
          -8 * Real.pi ^ 2 * (k : ℝ) ^ 2 * r by ring]
        field_simp [hne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun r : ℝ ↦
          Real.exp (-8 * Real.pi ^ 2 * (k : ℝ) ^ 2 * r)).intervalIntegrable _ _)]
      have hexp_pos : 0 < Real.exp (-(8 * Real.pi ^ 2 * (k : ℝ) ^ 2) * t') := Real.exp_pos _
      simp only [mul_zero, Real.exp_zero, mul_one, sub_neg_eq_add]
      nlinarith [inv_pos.mpr hc]
  have hsum_bound : Summable fun k : ℤ ↦
      if k = 0 then (0 : ℝ) else
        (8 * Real.pi ^ 2 * (k : ℝ) ^ 2)⁻¹ *
          (1 - Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * d)) ^ 2 := by
    have hinv_sq : Summable fun k : ℤ ↦ ((k : ℝ) ^ 2)⁻¹ := by
      refine Summable.of_nat_of_neg ?_ ?_
      · exact Real.summable_nat_pow_inv.mpr one_lt_two
      · simpa only [Int.cast_neg, Int.cast_natCast, neg_sq] using
          Real.summable_nat_pow_inv.mpr one_lt_two
    refine (hinv_sq.mul_left (8 * Real.pi ^ 2)⁻¹).of_nonneg_of_le
      (fun k ↦ by split_ifs <;> positivity) fun k ↦ ?_
    split_ifs with hk
    · positivity
    · rw [mul_inv]
      have hsq1 : (1 - Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * d)) ^ 2 ≤ 1 := by
        have h0 : 0 < Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * d) := Real.exp_pos _
        have h1 : Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * d) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by
            have hnn : 0 ≤ 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * d := by positivity
            linarith)
        nlinarith
      exact mul_le_of_le_one_right (by positivity) hsq1
  have hG_ns : Summable fun k : ℤ ↦ ∫ u in Ioo 0 t', ‖G k u‖ := by
    refine hsum_bound.of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have hnn : ∀ u, 0 ≤ G k u := fun u ↦ by dsimp only [G]; positivity
    simpa only [Real.norm_of_nonneg (hnn _)] using hG_eval k
  have hswap : ∫ u in Ioc 0 t', ∫ y : UnitAddTorus (Fin 1),
      (torusHeatKernel1D (t - u) y - torusHeatKernel1D (t' - u) y) ^ 2 =
      ∑' k : ℤ, ∫ u in Ioo 0 t', G k u := by
    rw [← Measure.restrict_congr_set hioo,
      setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ (hpoint u hu).trans (hterm_id u hu),
      ← integral_tsum_of_summable_integral_norm hG_int hG_ns]
  rw [hswap]
  have hle_tsum : ∑' k : ℤ, ∫ u in Ioo 0 t', G k u ≤
      ∑' k : ℤ, (if k = 0 then (0 : ℝ) else
        (8 * Real.pi ^ 2 * (k : ℝ) ^ 2)⁻¹ *
          (1 - Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * d)) ^ 2) :=
    (hG_ns.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ by dsimp only [G]; positivity)
      fun k ↦ by simpa only [Real.norm_of_nonneg (by dsimp only [G]; positivity : 0 ≤ G k _)]
        using le_rfl).tsum_le_tsum hG_eval hsum_bound
  refine hle_tsum.trans ?_
  have heven : ∑' k : ℤ, (if k = 0 then (0 : ℝ) else
      (8 * Real.pi ^ 2 * (k : ℝ) ^ 2)⁻¹ *
        (1 - Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * d)) ^ 2) =
      2 * ∑' n : ℕ, (8 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
        (1 - Real.exp (-4 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * d)) ^ 2 := by
    rw [tsum_int_even_eq
      (f := fun k : ℤ ↦ if k = 0 then (0 : ℝ) else
        (8 * Real.pi ^ 2 * (k : ℝ) ^ 2)⁻¹ *
          (1 - Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * d)) ^ 2)
      (fun k ↦ by by_cases hk : k = 0 <;> simp [hk]) hsum_bound]
    simp only [↓reduceIte, zero_add]
    refine congrArg (2 * ·) (tsum_congr fun n ↦ ?_)
    have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
    simp only [hne, ↓reduceIte, Int.cast_natCast]
  rw [heven]
  -- Bound `(1 - e^{-x})² ≤ 2x / (1 + x)` to dominate each mode by `d / (1 + 4π² (n+1)² d)`.
  have hterm_le : ∀ n : ℕ,
      (8 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
        (1 - Real.exp (-4 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * d)) ^ 2 ≤
        d / (1 + 4 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * d) := fun n ↦ by
    set x : ℝ := 4 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * d
    have hx : 0 < x := by positivity
    have h1 : 0 ≤ 1 - Real.exp (-x) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have h2 : 1 - Real.exp (-x) ≤ 1 := by linarith [Real.exp_pos (-x)]
    have h3 : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
    have h4 : (1 - Real.exp (-x)) ^ 2 ≤ 2 * x / (1 + x) := by
      have hsq : (1 - Real.exp (-x)) ^ 2 ≤ 1 - Real.exp (-x) := by nlinarith
      refine hsq.trans ?_
      rw [le_div_iff₀ (by linarith)]
      rcases le_total x 1 with hle | hge
      · nlinarith
      · nlinarith
    have hrew : (8 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ * (2 * x / (1 + x)) =
        d / (1 + x) := by
      have hne : 8 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
      dsimp only [x]; field_simp [hne]; ring
    rw [show -4 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * d = -x by ring]
    exact (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq hrew
  have hsum_nat : Summable fun n : ℕ ↦
      d / (1 + 4 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * d) := by
    refine ((Real.summable_nat_pow_inv.mpr one_lt_two).comp_injective (add_left_injective 1)
      |>.mul_left (4 * Real.pi ^ 2)⁻¹).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [div_le_iff₀ (by positivity)]
    have hle : (4 * Real.pi ^ 2)⁻¹ * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
        (4 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * d) = d := by
      have h1 : 4 * Real.pi ^ 2 ≠ 0 := by positivity
      have h2 : ((n + 1 : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp [h1, h2]
    have hnn : (0 : ℝ) ≤
        (4 * Real.pi ^ 2)⁻¹ * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by positivity
    nlinarith
  have hsum_orig : Summable fun n : ℕ ↦
      (8 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
        (1 - Real.exp (-4 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * d)) ^ 2 :=
    hsum_nat.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le
  have hcont_den : Continuous fun u : ℝ ↦ d / (1 + 4 * Real.pi ^ 2 * u ^ 2 * d) :=
    continuous_const.div (by fun_prop) fun u ↦ by positivity
  have hsum_le_int : ∑' n : ℕ, d / (1 + 4 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * d) ≤
      d ^ (1 / 2 : ℝ) := by
    have hstep : ∀ n : ℕ,
        d / (1 + 4 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * d) ≤
          ∫ u in Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ),
            d / (1 + 4 * Real.pi ^ 2 * u ^ 2 * d) := fun n ↦ by
      have hint : IntegrableOn (fun u : ℝ ↦ d / (1 + 4 * Real.pi ^ 2 * u ^ 2 * d))
          (Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
        hcont_den.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      calc d / (1 + 4 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * d)
          = ∫ _ in Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ),
              d / (1 + 4 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * d) := by
            rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, Nat.cast_add, Nat.cast_one,
              add_sub_cancel_left, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
        _ ≤ ∫ u in Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ), d / (1 + 4 * Real.pi ^ 2 * u ^ 2 * d) :=
            setIntegral_mono_on (integrableOn_const (by simp)) hint measurableSet_Ioc
              fun u hu ↦ by
              refine div_le_div_of_nonneg_left hd.le (by positivity) ?_
              have hsq : u ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
                nlinarith [hu.1, hu.2, Nat.cast_nonneg (α := ℝ) n]
              nlinarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos Real.pi_pos))
                hd]
    have hpart : ∀ N : ℕ,
        ∑ n ∈ Finset.range N, d / (1 + 4 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * d) ≤
          d ^ (1 / 2 : ℝ) := fun N ↦ by
      calc ∑ n ∈ Finset.range N, d / (1 + 4 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * d)
          ≤ ∑ n ∈ Finset.range N,
              ∫ u in Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ), d / (1 + 4 * Real.pi ^ 2 * u ^ 2 * d) :=
            Finset.sum_le_sum fun n _ ↦ hstep n
        _ = ∫ u in (0 : ℝ)..(N : ℝ), d / (1 + 4 * Real.pi ^ 2 * u ^ 2 * d) := by
            rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
            induction N with
            | zero => simp
            | succ k ih =>
              rw [Finset.sum_range_succ, ih]
              have hu : Ioc (0 : ℝ) (k : ℝ) ∪ Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ) =
                  Ioc (0 : ℝ) ((k + 1 : ℕ) : ℝ) :=
                Ioc_union_Ioc_eq_Ioc (Nat.cast_nonneg k) (by exact_mod_cast Nat.le_succ k)
              rw [← hu, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
                (hcont_den.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
                (hcont_den.integrableOn_Icc.mono_set Ioc_subset_Icc_self)]
        _ = (d ^ (1 / 2 : ℝ) / (2 * Real.pi)) *
              Real.arctan (2 * Real.pi * d ^ (1 / 2 : ℝ) * (N : ℝ)) := by
            set c : ℝ := 2 * Real.pi * d ^ (1 / 2 : ℝ)
            have hc : 0 < c := by positivity
            have hderiv : ∀ u ∈ uIcc (0 : ℝ) (N : ℝ),
                HasDerivAt (fun x : ℝ ↦ (d / c) * Real.arctan (c * x))
                  (d / (1 + 4 * Real.pi ^ 2 * u ^ 2 * d)) u := fun u _ ↦ by
              have h1 := (Real.hasDerivAt_arctan (c * u)).comp u
                ((hasDerivAt_id' u).const_mul c)
              have h2 := h1.const_mul (d / c)
              refine h2.congr_deriv ?_
              have hcsq : (c * u) ^ 2 = 4 * Real.pi ^ 2 * u ^ 2 * d := by
                have hd12 : (d ^ (1 / 2 : ℝ)) ^ 2 = d := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le]; norm_num
                dsimp only [c]; ring_nf; rw [hd12]; ring
              rw [hcsq]; field_simp [hc.ne']
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
              (hcont_den.intervalIntegrable _ _)]
            simp only [mul_zero, Real.arctan_zero, mul_zero, sub_zero]
            have hdc : d / c = d ^ (1 / 2 : ℝ) / (2 * Real.pi) := by
              have hd12 : d ^ (1 / 2 : ℝ) * d ^ (1 / 2 : ℝ) = d := by
                rw [← Real.rpow_add hd]; norm_num
              have hne : d ^ (1 / 2 : ℝ) ≠ 0 := by positivity
              calc d / c = (d ^ (1 / 2 : ℝ) * d ^ (1 / 2 : ℝ)) /
                    (2 * Real.pi * d ^ (1 / 2 : ℝ)) := by rw [hd12]
                _ = d ^ (1 / 2 : ℝ) / (2 * Real.pi) := by field_simp [hne, Real.pi_ne_zero]
            rw [hdc]
        _ ≤ d ^ (1 / 2 : ℝ) := by
            have harc : Real.arctan (2 * Real.pi * d ^ (1 / 2 : ℝ) * (N : ℝ)) ≤ Real.pi / 2 :=
              (Real.arctan_lt_pi_div_two _).le
            have hd_pos : (0 : ℝ) < d ^ (1 / 2 : ℝ) := by positivity
            calc (d ^ (1 / 2 : ℝ) / (2 * Real.pi)) *
                    Real.arctan (2 * Real.pi * d ^ (1 / 2 : ℝ) * (N : ℝ))
                ≤ (d ^ (1 / 2 : ℝ) / (2 * Real.pi)) * (Real.pi / 2) :=
                  mul_le_mul_of_nonneg_left harc (by positivity)
              _ = d ^ (1 / 2 : ℝ) / 4 := by field_simp [Real.pi_ne_zero]; ring
              _ ≤ d ^ (1 / 2 : ℝ) := by linarith
    exact hsum_nat.tsum_le_of_sum_range_le hpart
  exact mul_le_mul_of_nonneg_left
    ((hsum_orig.tsum_le_tsum hterm_le hsum_nat).trans hsum_le_int) zero_le_two

end IncrementEstimates

end ProbabilityTheory
