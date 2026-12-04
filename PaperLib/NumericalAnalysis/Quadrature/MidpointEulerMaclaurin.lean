module

public import PaperLib.Analysis.Asymptotics.EulerMaclaurin
public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import PaperLib.NumericalAnalysis.Quadrature.CompositeMidpoint

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# All-Orders Midpoint Euler–Maclaurin Formula and Sharp Bernoulli Bounds

Reusable Layer 3 higher-order quadrature infrastructure connecting composite midpoint quadrature
(`PaperLib.Quadrature.compositeMidpointSum`), composite trapezoidal quadrature
(`intervalIntegral.compositeTrapezoidal`), and the all-orders Euler–Maclaurin summation formula
(`Asymptotics.trapezoidal_euler_maclaurin_iteratedDeriv`):

1. **Sharp uniform even-order Bernoulli bounds**: via the Fourier cosine expansion of
   `bernoulliFun (2 * r)` and $\zeta(2) = \pi^2 / 6$, the sharp bound
   $|B_{2r}(x) / (2r)!| \le 1 / (12 (2\pi)^{2r - 2})$ on $[0, 1]$, its $\mathbb{Z}$-periodic
   extension for `Asymptotics.periodicBernoulli`, its rational relaxation
   $1 / (12 \cdot 36^{r - 1})$, and the specialization to Bernoulli numbers $B_{2r}$.
2. **Midpoint–trapezoidal doubling identity**:
   $M_L(f; a, b) = 2 T_{2L}(f; a, b) - T_L(f; a, b)$.
3. **Rescaled all-orders trapezoidal Euler–Maclaurin formula**: exact even-order identity and
   explicit remainder bound on arbitrary real intervals $[a, b]$.
4. **All-orders midpoint Euler–Maclaurin formula and remainder bounds**: exact expansion with
   midpoint Bernoulli coefficients `Quadrature.midpointBernoulliCoeff`, explicit remainder bounds
   with both $(2\pi)^{2R - 2}$ and $36^{R - 1}$ decay rates, $[0, 1]$ specializations, and
   matching-endpoint-derivative corollaries.
5. **Exactness and sharpness witnesses**: exact quadratic verification on $[0, 1]$ at
   $L = 1, R = 1$ and exact saturation of the even Bernoulli bound at $r = 1, x = 0$.

## Main declarations

- `Quadrature.abs_bernoulliFun_div_factorial_even_le_pi`,
  `Quadrature.abs_periodicBernoulli_div_factorial_even_le_pi`,
  `Quadrature.abs_periodicBernoulli_div_factorial_even_le`,
  `Quadrature.abs_bernoulli_even_div_factorial_le_pi`,
  `Quadrature.abs_bernoulli_even_div_factorial_le`.
- `Quadrature.compositeMidpointSum_eq_two_mul_compositeTrapezoidal_sub`.
- `Quadrature.compositeTrapezoidal_eulerMaclaurin_even`,
  `Quadrature.abs_compositeTrapezoidal_eulerMaclaurin_sub_le`.
- `Quadrature.midpointBernoulliCoeff`, `Quadrature.midpointBernoulliCoeff_def`,
  `Quadrature.midpointBernoulliCoeff_zero`, `Quadrature.midpointBernoulliCoeff_one`,
  `Quadrature.midpointBernoulliCoeff_eq_bernoulliFun_half`,
  `Quadrature.abs_midpointBernoulliCoeff_le`,
  `Quadrature.abs_midpointBernoulliCoeff_le_pow_36`,
  `Quadrature.compositeMidpointSum_eulerMaclaurin_even`,
  `Quadrature.abs_compositeMidpointSum_eulerMaclaurin_sub_le`,
  `Quadrature.abs_compositeMidpointSum_eulerMaclaurin_sub_le_pow_36`,
  `Quadrature.abs_unit_midpoint_eulerMaclaurin_sub_le`,
  `Quadrature.abs_unit_midpoint_eulerMaclaurin_sub_le_pow_36`,
  `Quadrature.abs_compositeMidpointSum_sub_integral_le_of_eq_deriv`,
  `Quadrature.abs_compositeMidpointSum_sub_integral_le_pow_36_of_eq_deriv`.
- `Quadrature.compositeMidpointSum_eulerMaclaurin_sq_unit`,
  `Quadrature.abs_bernoulliFun_div_factorial_two_zero`.
-/

@[expose] public section

noncomputable section

namespace Quadrature

open scoped BigOperators Nat
open Asymptotics intervalIntegral MeasureTheory Set
open PaperLib.Quadrature
  (compositeMidpointSum compositeMidpointSum_def compositeMidpointSum_one)

/-! ### 1. Sharp Uniform Bounds on Even Bernoulli Polynomials and Kernels -/

private lemma pow_36_le_two_pi_pow_even (r : ℕ) :
    (36 : ℝ) ^ (r - 1) ≤ (2 * Real.pi) ^ (2 * r - 2) := by
  have hpi : (36 : ℝ) ≤ (2 * Real.pi) ^ 2 := by
    nlinarith [Real.pi_gt_three]
  rw [show 2 * r - 2 = 2 * (r - 1) by omega, pow_mul]
  exact pow_le_pow_left₀ (by norm_num) hpi (r - 1)

private lemma one_div_twelve_two_pi_pow_le (r : ℕ) :
    1 / (12 * (2 * Real.pi) ^ (2 * r - 2)) ≤ 1 / (12 * (36 : ℝ) ^ (r - 1)) := by
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact mul_le_mul_of_nonneg_left (pow_36_le_two_pi_pow_even r) (by norm_num)

/-- **Sharp uniform Fourier bound on even Bernoulli polynomials**: for every $r \ge 1$ and
$x \in [0, 1]$, $|B_{2r}(x) / (2r)!| \le 1 / (12 (2\pi)^{2r - 2})$. -/
theorem abs_bernoulliFun_div_factorial_even_le_pi {r : ℕ} (hr : 1 ≤ r) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    |bernoulliFun (2 * r) x / ((2 * r)! : ℝ)| ≤ 1 / (12 * (2 * Real.pi) ^ (2 * r - 2)) := by
  have hr0 : r ≠ 0 := by omega
  have hfourier : HasSum (fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 * r) * Real.cos (2 * Real.pi * n * x))
      ((-1 : ℝ) ^ (r + 1) * (2 * Real.pi) ^ (2 * r) / 2 / ((2 * r)! : ℝ) *
        bernoulliFun (2 * r) x) := hasSum_one_div_nat_pow_mul_cos hr0 hx
  have hterm : ∀ n : ℕ,
      |1 / (n : ℝ) ^ (2 * r) * Real.cos (2 * Real.pi * n * x)| ≤ (1 : ℝ) / (n : ℝ) ^ 2 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [zero_pow (by omega : 2 * r ≠ 0)]
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hpow : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 * r) := pow_le_pow_right₀ hn1 (by omega)
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ) ^ (2 * r))]
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
        (one_div_le_one_div_of_le (by positivity) hpow)
  have hsum_abs : Summable (fun n : ℕ ↦
      |1 / (n : ℝ) ^ (2 * r) * Real.cos (2 * Real.pi * n * x)|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm hasSum_zeta_two.summable
  have hsum_norm : Summable (fun n : ℕ ↦
      ‖1 / (n : ℝ) ^ (2 * r) * Real.cos (2 * Real.pi * n * x)‖) := by
    simpa only [Real.norm_eq_abs] using hsum_abs
  have habs_le : |(-1 : ℝ) ^ (r + 1) * (2 * Real.pi) ^ (2 * r) / 2 / ((2 * r)! : ℝ) *
      bernoulliFun (2 * r) x| ≤ Real.pi ^ 2 / 6 := by
    calc
      |(-1 : ℝ) ^ (r + 1) * (2 * Real.pi) ^ (2 * r) / 2 / ((2 * r)! : ℝ) *
          bernoulliFun (2 * r) x|
        = |∑' n : ℕ, 1 / (n : ℝ) ^ (2 * r) * Real.cos (2 * Real.pi * n * x)| := by
          rw [hfourier.tsum_eq]
      _ ≤ ∑' n : ℕ, |1 / (n : ℝ) ^ (2 * r) * Real.cos (2 * Real.pi * n * x)| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 :=
          hsum_abs.tsum_le_tsum hterm hasSum_zeta_two.summable
      _ = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h2pi_pow : (2 * Real.pi) ^ (2 * r) = 4 * Real.pi ^ 2 * (2 * Real.pi) ^ (2 * r - 2) := by
    have hsplit : 2 * r = 2 + (2 * r - 2) := by omega
    conv_lhs => rw [hsplit, pow_add]
    ring
  have hlhs : |(-1 : ℝ) ^ (r + 1) * (2 * Real.pi) ^ (2 * r) / 2 / ((2 * r)! : ℝ) *
      bernoulliFun (2 * r) x| =
      (2 * Real.pi ^ 2 * (2 * Real.pi) ^ (2 * r - 2)) *
        |bernoulliFun (2 * r) x / ((2 * r)! : ℝ)| := by
    rw [show (-1 : ℝ) ^ (r + 1) * (2 * Real.pi) ^ (2 * r) / 2 / ((2 * r)! : ℝ) *
        bernoulliFun (2 * r) x =
      (-1 : ℝ) ^ (r + 1) * ((2 * Real.pi) ^ (2 * r) / 2) *
        (bernoulliFun (2 * r) x / ((2 * r)! : ℝ)) by ring,
      abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, h2pi_pow,
      abs_of_pos (by positivity)]
    ring
  rw [hlhs] at habs_le
  have hfac_pos : 0 < 2 * Real.pi ^ 2 * (2 * Real.pi) ^ (2 * r - 2) := by positivity
  refine (le_div_iff₀' hfac_pos).mpr habs_le |>.trans_eq ?_
  field_simp [hpi_pos.ne']
  ring

/-- **Sharp uniform bound on even periodic Bernoulli kernels**: for every $r \ge 1$ and
$x \in \mathbb{R}$, $|\tilde{B}_{2r}(x) / (2r)!| \le 1 / (12 (2\pi)^{2r - 2})$. -/
theorem abs_periodicBernoulli_div_factorial_even_le_pi {r : ℕ} (hr : 1 ≤ r) (x : ℝ) :
    |periodicBernoulli (2 * r) x / ((2 * r)! : ℝ)| ≤ 1 / (12 * (2 * Real.pi) ^ (2 * r - 2)) := by
  rw [periodicBernoulli_def]
  exact abs_bernoulliFun_div_factorial_even_le_pi hr ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩

/-- **Rational uniform bound on even periodic Bernoulli kernels**: for every $r \ge 1$ and
$x \in \mathbb{R}$, $|\tilde{B}_{2r}(x) / (2r)!| \le 1 / (12 \cdot 36^{r - 1})$. -/
theorem abs_periodicBernoulli_div_factorial_even_le {r : ℕ} (hr : 1 ≤ r) (x : ℝ) :
    |periodicBernoulli (2 * r) x / ((2 * r)! : ℝ)| ≤ 1 / (12 * (36 : ℝ) ^ (r - 1)) :=
  (abs_periodicBernoulli_div_factorial_even_le_pi hr x).trans (one_div_twelve_two_pi_pow_le r)

/-- **Sharp bound on even Bernoulli numbers**: for every $r \ge 1$,
$|B_{2r} / (2r)!| \le 1 / (12 (2\pi)^{2r - 2})$. -/
theorem abs_bernoulli_even_div_factorial_le_pi {r : ℕ} (hr : 1 ≤ r) :
    |(_root_.bernoulli (2 * r) : ℝ) / ((2 * r)! : ℝ)| ≤
      1 / (12 * (2 * Real.pi) ^ (2 * r - 2)) := by
  simpa only [bernoulliFun_eval_zero] using
    abs_bernoulliFun_div_factorial_even_le_pi hr (left_mem_Icc.mpr zero_le_one)

/-- **Rational bound on even Bernoulli numbers**: for every $r \ge 1$,
$|B_{2r} / (2r)!| \le 1 / (12 \cdot 36^{r - 1})$. -/
theorem abs_bernoulli_even_div_factorial_le {r : ℕ} (hr : 1 ≤ r) :
    |(_root_.bernoulli (2 * r) : ℝ) / ((2 * r)! : ℝ)| ≤ 1 / (12 * (36 : ℝ) ^ (r - 1)) :=
  (abs_bernoulli_even_div_factorial_le_pi hr).trans (one_div_twelve_two_pi_pow_le r)

/-! ### 2. Midpoint–Trapezoidal Doubling Identity -/

private lemma sum_range_two_mul {G : Type*} [AddCommMonoid G] (g : ℕ → G) (L : ℕ) :
    ∑ k ∈ Finset.range (2 * L), g k = ∑ j ∈ Finset.range L, (g (2 * j) + g (2 * j + 1)) := by
  induction L with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

/-- **Midpoint–trapezoidal doubling identity**: for any $f : \mathbb{R} \to \mathbb{R}$,
$a, b \in \mathbb{R}$, and $L \in \mathbb{N}$,
$M_L(f; a, b) = 2 T_{2L}(f; a, b) - T_L(f; a, b)$. -/
theorem compositeMidpointSum_eq_two_mul_compositeTrapezoidal_sub (f : ℝ → ℝ) (a b : ℝ) (L : ℕ) :
    compositeMidpointSum f a b L =
      2 * compositeTrapezoidal f a b (2 * L) - compositeTrapezoidal f a b L := by
  rw [compositeMidpointSum_def, compositeTrapezoidal_def, compositeTrapezoidal_def,
    sum_range_two_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hstep : trapezoidalStep a b (2 * L) = ((b - a) / (L : ℝ)) / 2 := by
    rw [trapezoidalStep_def, Nat.cast_mul, Nat.cast_ofNat, div_mul_eq_div_div, div_right_comm]
  have hstepL : trapezoidalStep a b L = (b - a) / (L : ℝ) := trapezoidalStep_def a b L
  have hnode0 : trapezoidalNode a b (2 * L) (2 * j) = trapezoidalNode a b L j := by
    rw [trapezoidalNode_def, trapezoidalNode_def, hstep, hstepL, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hnode1 : trapezoidalNode a b (2 * L) (2 * j + 1) =
      a + ((j : ℝ) + 1 / 2) * ((b - a) / (L : ℝ)) := by
    rw [trapezoidalNode_def, hstep, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  have hnode2 : trapezoidalNode a b (2 * L) (2 * j + 1 + 1) = trapezoidalNode a b L (j + 1) := by
    rw [trapezoidalNode_def, trapezoidalNode_def, hstep, hstepL]
    push_cast
    ring
  rw [trapezoidalRule_def, trapezoidalRule_def, trapezoidalRule_def,
    trapezoidalNode_succ_sub, trapezoidalNode_succ_sub, trapezoidalNode_succ_sub,
    hstep, hstepL, hnode0, hnode1, hnode2]
  ring

/-! ### 3. Rescaled All-Orders Trapezoidal Euler–Maclaurin Formula -/

private lemma iteratedDeriv_comp_affine {f : ℝ → ℝ} {m j : ℕ} (hjm : j ≤ m)
    (hf : ContDiff ℝ m f) (a h u : ℝ) :
    iteratedDeriv j (fun t ↦ f (a + t * h)) u = h ^ j * iteratedDeriv j f (a + u * h) := by
  have hshift : ContDiff ℝ j (fun y ↦ f (a + y)) :=
    (hf.of_le (by exact_mod_cast hjm)).comp (contDiff_const.add contDiff_id)
  have heq : (fun t : ℝ ↦ f (a + t * h)) = fun t ↦ (fun y ↦ f (a + y)) (h * t) := by
    ext t; ring_nf
  rw [heq, congrFun (iteratedDeriv_comp_const_mul hshift h) u,
    congrFun (iteratedDeriv_comp_const_add j f a) (h * u), mul_comm h u]

private lemma sum_Icc_two_mul_bernoulli (R : ℕ) (F : ℕ → ℝ) :
    ∑ r ∈ Finset.Icc 2 (2 * R), ((-1 : ℝ) ^ r * _root_.bernoulli r / (r ! : ℝ)) * F r =
      ∑ k ∈ Finset.Icc 1 R, ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) * F (2 * k) := by
  have hzero : ∀ r ∈ Finset.Icc 2 (2 * R), ¬ Even r →
      ((-1 : ℝ) ^ r * _root_.bernoulli r / (r ! : ℝ)) * F r = 0 := by
    intro r hr hodd
    have hlt : 1 < r := by rw [Finset.mem_Icc] at hr; omega
    rw [bernoulli_eq_zero_of_odd (Nat.not_even_iff_odd.mp hodd) hlt, Rat.cast_zero, mul_zero,
      zero_div, zero_mul]
  rw [← Finset.sum_filter_of_ne (p := Even) fun r hr hne ↦ by
    by_contra hodd; exact hne (hzero r hr hodd)]
  refine Finset.sum_bij (fun r _ ↦ r / 2) ?_ ?_ ?_ ?_ |>.symm |> fun h ↦ h.symm
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_Icc] at hr
    rw [Finset.mem_Icc]; omega
  · intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_filter] at hr₁ hr₂
    obtain ⟨k₁, rfl⟩ := hr₁.2
    obtain ⟨k₂, rfl⟩ := hr₂.2
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    refine ⟨2 * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, even_two_mul k⟩,
      by omega⟩
  · intro r hr
    rw [Finset.mem_filter] at hr
    obtain ⟨k, rfl⟩ := hr.2
    have h2 : (k + k) / 2 = k := by omega
    rw [h2, show k + k = 2 * k by omega, (even_two_mul k).neg_one_pow, one_mul]

private lemma step_mul_integral_comp_affine (f : ℝ → ℝ) (a b : ℝ) {N : ℕ} (hN : 0 < N) :
    ((b - a) / N) * ∫ u in (0 : ℝ)..(N : ℝ), f (a + u * ((b - a) / N)) = ∫ x in a..b, f x := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set h : ℝ := (b - a) / N
  by_cases hh : h = 0
  · have hab : b = a := by
      have : b - a = 0 := by
        have := (div_eq_zero_iff.mp hh).resolve_right hN0
        exact this
      linarith
    rw [hh, zero_mul, hab, intervalIntegral.integral_same]
  · have hmul := intervalIntegral.integral_comp_mul_right (fun y ↦ f (a + y)) hh
      (a := (0 : ℝ)) (b := (N : ℝ))
    have hadd := intervalIntegral.integral_comp_add_left f a (a := (0 : ℝ)) (b := b - a)
    have hNh : (N : ℝ) * h = b - a := mul_div_cancel₀ _ hN0
    rw [zero_mul, hNh, smul_eq_mul] at hmul
    rw [add_zero, add_sub_cancel] at hadd
    rw [hmul, hadd, ← mul_assoc, mul_inv_cancel₀ hh, one_mul]

/-- **Rescaled all-orders trapezoidal Euler–Maclaurin formula**: for $f \in C^{2R}(\mathbb{R})$
($R \ge 1$), $N \ge 1$, and arbitrary $a, b \in \mathbb{R}$,
$T_N(f; a, b) - \int_a^b f(x)\,dx =
\sum_{k = 1}^R \frac{B_{2k}}{(2k)!} h^{2k} (f^{(2k - 1)}(b) - f^{(2k - 1)}(a)) -
\frac{h^{2R + 1}}{(2R)!} \int_0^N \tilde{B}_{2R}(u) f^{(2R)}(a + u h)\,du$, where $h = (b - a) / N$.
-/
theorem compositeTrapezoidal_eulerMaclaurin_even {f : ℝ → ℝ} {a b : ℝ} {N R : ℕ}
    (hN : 0 < N) (hR : 1 ≤ R) (hf : ContDiff ℝ (2 * R) f) :
    compositeTrapezoidal f a b N - ∫ x in a..b, f x =
      (∑ k ∈ Finset.Icc 1 R,
        ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) * ((b - a) / N) ^ (2 * k) *
          (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a)) -
      (((b - a) / N) ^ (2 * R + 1) / ((2 * R)! : ℝ)) *
        ∫ u in (0 : ℝ)..(N : ℝ),
          periodicBernoulli (2 * R) u * iteratedDeriv (2 * R) f (a + u * ((b - a) / N)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hf_nat : ContDiff ℝ ((2 * R : ℕ) : WithTop ℕ∞) f := by exact_mod_cast hf
  set h : ℝ := (b - a) / N with hh_def
  let g : ℝ → ℝ := fun u ↦ f (a + u * h)
  have hg : ContDiff ℝ ((2 * R : ℕ) : WithTop ℕ∞) g :=
    hf_nat.comp (contDiff_const.add (contDiff_id.mul contDiff_const))
  have hem := Asymptotics.trapezoidal_euler_maclaurin_iteratedDeriv (f := g) (m := 2 * R)
    (by omega) (a := (0 : ℤ)) (b := (N : ℤ)) (by exact_mod_cast hN) hg
  have hga : g 0 = f a := by simp [g]
  have hgb : g N = f b := by
    change f (a + (N : ℝ) * ((b - a) / N)) = f b
    rw [mul_div_cancel₀ _ hN0, add_sub_cancel]
  have hsum_Ioo : ∑ n ∈ Finset.Ioo (0 : ℤ) (N : ℤ), g (n : ℝ) =
      ∑ k ∈ Finset.Ico 1 N, f (trapezoidalNode a b N k) := by
    refine Finset.sum_bij (fun n _ ↦ n.toNat) ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_Ioo] at hn
      rw [Finset.mem_Ico]; omega
    · intro n₁ hn₁ n₂ hn₂ heq
      rw [Finset.mem_Ioo] at hn₁ hn₂; omega
    · intro k hk
      rw [Finset.mem_Ico] at hk
      exact ⟨(k : ℤ), Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, Int.toNat_natCast k⟩
    · intro n hn
      rw [Finset.mem_Ioo] at hn
      have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [trapezoidalNode_def, trapezoidalStep_def, hcast]
  have htrap : h * ((g 0 + g N) / 2 + ∑ n ∈ Finset.Ioo (0 : ℤ) (N : ℤ), g n) =
      compositeTrapezoidal f a b N := by
    rw [compositeTrapezoidal_eq_step_mul_sum_Ico f a b hN.ne', trapezoidalStep_def, hga, hgb,
      hsum_Ioo]
  have hscaled := congrArg (h * ·) hem
  simp only [Int.cast_zero, Int.cast_natCast] at hscaled
  rw [htrap, mul_add, mul_add, step_mul_integral_comp_affine f a b hN] at hscaled
  have hsum_terms : h * (∑ r ∈ Finset.Icc 2 (2 * R),
      ((-1 : ℝ) ^ r * _root_.bernoulli r / (r ! : ℝ)) *
        (iteratedDeriv (r - 1) g N - iteratedDeriv (r - 1) g 0)) =
      ∑ k ∈ Finset.Icc 1 R,
        ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) * h ^ (2 * k) *
          (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a) := by
    rw [Finset.mul_sum]
    have hcongr : ∑ r ∈ Finset.Icc 2 (2 * R),
        h * (((-1 : ℝ) ^ r * _root_.bernoulli r / (r ! : ℝ)) *
          (iteratedDeriv (r - 1) g N - iteratedDeriv (r - 1) g 0)) =
        ∑ r ∈ Finset.Icc 2 (2 * R),
          ((-1 : ℝ) ^ r * _root_.bernoulli r / (r ! : ℝ)) *
            (h ^ r * (iteratedDeriv (r - 1) f b - iteratedDeriv (r - 1) f a)) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Icc] at hr
      have hdN := iteratedDeriv_comp_affine (m := 2 * R) (j := r - 1) (by omega) hf_nat a h N
      have hd0 := iteratedDeriv_comp_affine (m := 2 * R) (j := r - 1) (by omega) hf_nat a h 0
      change h * (((-1 : ℝ) ^ r * _root_.bernoulli r / (r ! : ℝ)) *
          (iteratedDeriv (r - 1) (fun t ↦ f (a + t * h)) N -
            iteratedDeriv (r - 1) (fun t ↦ f (a + t * h)) 0)) = _
      rw [hdN, hd0, mul_div_cancel₀ _ hN0, add_sub_cancel, zero_mul, add_zero]
      have hpow : h * h ^ (r - 1) = h ^ r := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      calc
        h * (((-1 : ℝ) ^ r * _root_.bernoulli r / (r ! : ℝ)) *
            (h ^ (r - 1) * iteratedDeriv (r - 1) f b - h ^ (r - 1) * iteratedDeriv (r - 1) f a))
          = ((-1 : ℝ) ^ r * _root_.bernoulli r / (r ! : ℝ)) *
              ((h * h ^ (r - 1)) * (iteratedDeriv (r - 1) f b - iteratedDeriv (r - 1) f a)) := by
            ring
        _ = ((-1 : ℝ) ^ r * _root_.bernoulli r / (r ! : ℝ)) *
              (h ^ r * (iteratedDeriv (r - 1) f b - iteratedDeriv (r - 1) f a)) := by rw [hpow]
    rw [hcongr, sum_Icc_two_mul_bernoulli R]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hrem_term : h * (((-1 : ℝ) ^ (2 * R + 1) / ((2 * R)! : ℝ)) *
      ∫ u in (0 : ℝ)..(N : ℝ), periodicBernoulli (2 * R) u * iteratedDeriv (2 * R) g u) =
      -(h ^ (2 * R + 1) / ((2 * R)! : ℝ)) *
        ∫ u in (0 : ℝ)..(N : ℝ),
          periodicBernoulli (2 * R) u * iteratedDeriv (2 * R) f (a + u * h) := by
    have hsign : (-1 : ℝ) ^ (2 * R + 1) = -1 := by
      rw [pow_succ, (even_two_mul R).neg_one_pow]; ring
    have hint_eq : ∫ u in (0 : ℝ)..(N : ℝ),
          periodicBernoulli (2 * R) u * iteratedDeriv (2 * R) g u =
        h ^ (2 * R) * ∫ u in (0 : ℝ)..(N : ℝ),
          periodicBernoulli (2 * R) u * iteratedDeriv (2 * R) f (a + u * h) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      change periodicBernoulli (2 * R) u * iteratedDeriv (2 * R) (fun t ↦ f (a + t * h)) u = _
      rw [iteratedDeriv_comp_affine (m := 2 * R) le_rfl hf_nat a h u]; ring
    rw [hsign, hint_eq, pow_succ]; ring
  rw [hsum_terms, hrem_term] at hscaled
  linarith

/-- **Explicit remainder bound for the rescaled trapezoidal Euler–Maclaurin formula**:
if $a \le b$, $N \ge 1$, $R \ge 1$, $f \in C^{2R}(\mathbb{R})$, and $|f^{(2R)}(x)| \le B$ on
$[a, b]$, then the $2R$-th order trapezoidal Euler–Maclaurin remainder is bounded by
$\frac{1}{12 (2\pi)^{2R - 2}} B (b - a)^{2R + 1} / N^{2R}$. -/
theorem abs_compositeTrapezoidal_eulerMaclaurin_sub_le {f : ℝ → ℝ} {a b B : ℝ} {N R : ℕ}
    (hab : a ≤ b) (hN : 0 < N) (hR : 1 ≤ R) (hf : ContDiff ℝ (2 * R) f)
    (hB : ∀ x ∈ Icc a b, |iteratedDeriv (2 * R) f x| ≤ B) :
    |compositeTrapezoidal f a b N - (∫ x in a..b, f x) -
        ∑ k ∈ Finset.Icc 1 R,
          ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) * ((b - a) / N) ^ (2 * k) *
            (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a)| ≤
      (1 / (12 * (2 * Real.pi) ^ (2 * R - 2))) * B * (b - a) ^ (2 * R + 1) / (N : ℝ) ^ (2 * R) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hh_nonneg : 0 ≤ (b - a) / (N : ℝ) := div_nonneg (sub_nonneg.mpr hab) hN_nonneg
  have hdiff : compositeTrapezoidal f a b N - (∫ x in a..b, f x) -
      ∑ k ∈ Finset.Icc 1 R,
        ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) * ((b - a) / N) ^ (2 * k) *
          (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a) =
      -(((b - a) / N) ^ (2 * R + 1) *
        ∫ u in (0 : ℝ)..(N : ℝ),
          (periodicBernoulli (2 * R) u / ((2 * R)! : ℝ)) *
            iteratedDeriv (2 * R) f (a + u * ((b - a) / N))) := by
    have hem := compositeTrapezoidal_eulerMaclaurin_even (a := a) (b := b) hN hR hf
    have hpull : (1 / ((2 * R)! : ℝ)) * ∫ u in (0 : ℝ)..(N : ℝ),
        periodicBernoulli (2 * R) u * iteratedDeriv (2 * R) f (a + u * ((b - a) / N)) =
        ∫ u in (0 : ℝ)..(N : ℝ),
          (periodicBernoulli (2 * R) u / ((2 * R)! : ℝ)) *
            iteratedDeriv (2 * R) f (a + u * ((b - a) / N)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ by ring
    have hrew : (((b - a) / N) ^ (2 * R + 1) / ((2 * R)! : ℝ)) *
        ∫ u in (0 : ℝ)..(N : ℝ),
          periodicBernoulli (2 * R) u * iteratedDeriv (2 * R) f (a + u * ((b - a) / N)) =
        ((b - a) / N) ^ (2 * R + 1) *
          ((1 / ((2 * R)! : ℝ)) * ∫ u in (0 : ℝ)..(N : ℝ),
            periodicBernoulli (2 * R) u * iteratedDeriv (2 * R) f (a + u * ((b - a) / N))) := by
      ring
    rw [hrew, hpull] at hem
    linarith
  rw [hdiff, abs_neg, abs_mul, abs_of_nonneg (pow_nonneg hh_nonneg _)]
  have hcont_ker : Continuous (fun u : ℝ ↦ periodicBernoulli (2 * R) u / ((2 * R)! : ℝ)) :=
    (Asymptotics.continuous_periodicBernoulli (by omega)).div_const _
  have hcont_der : Continuous (fun u : ℝ ↦ iteratedDeriv (2 * R) f (a + u * ((b - a) / N))) :=
    (hf.continuous_iteratedDeriv (2 * R) (by norm_cast)).comp
      (continuous_const.add (continuous_id.mul continuous_const))
  have hcont_abs : Continuous (fun u : ℝ ↦
      |(periodicBernoulli (2 * R) u / ((2 * R)! : ℝ)) *
        iteratedDeriv (2 * R) f (a + u * ((b - a) / N))|) :=
    (hcont_ker.mul hcont_der).abs
  have hint_le : |∫ u in (0 : ℝ)..(N : ℝ),
      (periodicBernoulli (2 * R) u / ((2 * R)! : ℝ)) *
        iteratedDeriv (2 * R) f (a + u * ((b - a) / N))| ≤
      (N : ℝ) * ((1 / (12 * (2 * Real.pi) ^ (2 * R - 2))) * B) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hN_nonneg).trans ?_
    refine (intervalIntegral.integral_mono_on hN_nonneg
      (hcont_abs.intervalIntegrable 0 N) intervalIntegrable_const
      fun u hu ↦ ?_).trans_eq
      (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul])
    have hu_mem : a + u * ((b - a) / N) ∈ Icc a b := by
      refine ⟨by nlinarith [hu.1], ?_⟩
      have hle : u * ((b - a) / N) ≤ (N : ℝ) * ((b - a) / N) :=
        mul_le_mul_of_nonneg_right hu.2 hh_nonneg
      rw [mul_div_cancel₀ _ hN0] at hle
      linarith
    rw [abs_mul]
    exact mul_le_mul (abs_periodicBernoulli_div_factorial_even_le_pi hR u) (hB _ hu_mem)
      (abs_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_left hint_le (pow_nonneg hh_nonneg _)).trans_eq ?_
  rw [div_pow, pow_succ (N : ℝ)]
  field_simp [hN0]

/-! ### 4. All-Orders Midpoint Euler–Maclaurin Formula and Remainder Bounds -/

/-- The $k$-th midpoint Euler–Maclaurin coefficient
$(2 / 2^{2k} - 1) B_{2k} / (2k)! = B_{2k}(1/2) / (2k)!$. -/
def midpointBernoulliCoeff (k : ℕ) : ℝ :=
  (2 / (2 : ℝ) ^ (2 * k) - 1) * ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ))

/-- Definitional unfolding of `Quadrature.midpointBernoulliCoeff`. -/
theorem midpointBernoulliCoeff_def (k : ℕ) :
    midpointBernoulliCoeff k =
      (2 / (2 : ℝ) ^ (2 * k) - 1) * ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) := rfl

@[simp, grind =]
theorem midpointBernoulliCoeff_zero : midpointBernoulliCoeff 0 = 1 := by
  rw [midpointBernoulliCoeff_def]
  norm_num

@[simp]
theorem midpointBernoulliCoeff_one : midpointBernoulliCoeff 1 = -1 / 24 := by
  rw [midpointBernoulliCoeff_def]
  simp only [mul_one, bernoulli_two, Rat.cast_inv, Rat.cast_ofNat]
  norm_num [Nat.factorial]

/-- Identification of `midpointBernoulliCoeff k` with $B_{2k}(1/2) / (2k)!$. -/
theorem midpointBernoulliCoeff_eq_bernoulliFun_half (k : ℕ) :
    midpointBernoulliCoeff k = bernoulliFun (2 * k) (1 / 2) / ((2 * k)! : ℝ) := by
  rw [midpointBernoulliCoeff_def, one_div, bernoulliFun_eval_half (2 * k)]
  ring

/-- Sharp bound on midpoint Euler–Maclaurin coefficients: for every $k \ge 1$,
$|\mathrm{midpointBernoulliCoeff}(k)| \le 1 / (12 (2\pi)^{2k - 2})$. -/
theorem abs_midpointBernoulliCoeff_le {k : ℕ} (hk : 1 ≤ k) :
    |midpointBernoulliCoeff k| ≤ 1 / (12 * (2 * Real.pi) ^ (2 * k - 2)) := by
  rw [midpointBernoulliCoeff_eq_bernoulliFun_half]
  exact abs_bernoulliFun_div_factorial_even_le_pi hk ⟨by norm_num, by norm_num⟩

/-- Rational bound on midpoint Euler–Maclaurin coefficients: for every $k \ge 1$,
$|\mathrm{midpointBernoulliCoeff}(k)| \le 1 / (12 \cdot 36^{k - 1})$. -/
theorem abs_midpointBernoulliCoeff_le_pow_36 {k : ℕ} (hk : 1 ≤ k) :
    |midpointBernoulliCoeff k| ≤ 1 / (12 * (36 : ℝ) ^ (k - 1)) :=
  (abs_midpointBernoulliCoeff_le hk).trans (one_div_twelve_two_pi_pow_le k)

private lemma sum_midpointBernoulliCoeff_eq (f : ℝ → ℝ) (a b : ℝ) (L R : ℕ) :
    2 * (∑ k ∈ Finset.Icc 1 R,
      ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) *
        ((b - a) / ((2 * L : ℕ) : ℝ)) ^ (2 * k) *
        (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a)) -
      (∑ k ∈ Finset.Icc 1 R,
        ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) * ((b - a) / L) ^ (2 * k) *
          (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a)) =
      ∑ k ∈ Finset.Icc 1 R,
        midpointBernoulliCoeff k * ((b - a) / L) ^ (2 * k) *
          (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [midpointBernoulliCoeff_def, Nat.cast_mul, Nat.cast_ofNat, div_mul_eq_div_div,
    div_right_comm, div_pow]
  ring

/-- **All-orders midpoint Euler–Maclaurin formula**: for $f \in C^{2R}(\mathbb{R})$ ($R \ge 1$),
$L \ge 1$, and arbitrary $a, b \in \mathbb{R}$,
$M_L(f; a, b) - \int_a^b f(x)\,dx =
\sum_{k = 1}^R \mathrm{midpointBernoulliCoeff}(k) \left(\frac{b - a}{L}\right)^{2k}
(f^{(2k - 1)}(b) - f^{(2k - 1)}(a)) + R_L - 2 R_{2L}$, where $R_N$ is the $2R$-th order
trapezoidal Euler–Maclaurin remainder. -/
theorem compositeMidpointSum_eulerMaclaurin_even {f : ℝ → ℝ} {a b : ℝ} {L R : ℕ}
    (hL : 0 < L) (hR : 1 ≤ R) (hf : ContDiff ℝ (2 * R) f) :
    compositeMidpointSum f a b L - ∫ x in a..b, f x =
      (∑ k ∈ Finset.Icc 1 R,
        midpointBernoulliCoeff k * ((b - a) / L) ^ (2 * k) *
          (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a)) +
      (((b - a) / L) ^ (2 * R + 1) / ((2 * R)! : ℝ)) *
        (∫ u in (0 : ℝ)..(L : ℝ),
          periodicBernoulli (2 * R) u * iteratedDeriv (2 * R) f (a + u * ((b - a) / L))) -
      2 * (((b - a) / ((2 * L : ℕ) : ℝ)) ^ (2 * R + 1) / ((2 * R)! : ℝ)) *
        (∫ u in (0 : ℝ)..((2 * L : ℕ) : ℝ),
          periodicBernoulli (2 * R) u *
            iteratedDeriv (2 * R) f (a + u * ((b - a) / ((2 * L : ℕ) : ℝ)))) := by
  have h1 := compositeTrapezoidal_eulerMaclaurin_even (a := a) (b := b) hL hR hf
  have h2 := compositeTrapezoidal_eulerMaclaurin_even (a := a) (b := b) (by omega : 0 < 2 * L) hR hf
  have hdouble := compositeMidpointSum_eq_two_mul_compositeTrapezoidal_sub f a b L
  have hsum := sum_midpointBernoulliCoeff_eq f a b L R
  linarith

/-- **Sharp all-orders midpoint Euler–Maclaurin remainder bound**: under $a \le b$, $L \ge 1$,
$R \ge 1$, $f \in C^{2R}(\mathbb{R})$, and $|f^{(2R)}(x)| \le B$ on $[a, b]$,
$\bigl|M_L(f; a, b) - \int_a^b f(x)\,dx - \sum_{k=1}^R c_k ((b-a)/L)^{2k}
(f^{(2k-1)}(b) - f^{(2k-1)}(a))\bigr| \le
(1 + 2 / 2^{2R}) \cdot \frac{1}{12 (2\pi)^{2R - 2}} B (b - a)^{2R + 1} / L^{2R}$. -/
theorem abs_compositeMidpointSum_eulerMaclaurin_sub_le {f : ℝ → ℝ} {a b B : ℝ} {L R : ℕ}
    (hab : a ≤ b) (hL : 0 < L) (hR : 1 ≤ R) (hf : ContDiff ℝ (2 * R) f)
    (hB : ∀ x ∈ Icc a b, |iteratedDeriv (2 * R) f x| ≤ B) :
    |compositeMidpointSum f a b L - (∫ x in a..b, f x) -
        ∑ k ∈ Finset.Icc 1 R,
          midpointBernoulliCoeff k * ((b - a) / L) ^ (2 * k) *
            (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a)| ≤
      (1 + 2 / (2 : ℝ) ^ (2 * R)) * (1 / (12 * (2 * Real.pi) ^ (2 * R - 2))) *
        B * (b - a) ^ (2 * R + 1) / (L : ℝ) ^ (2 * R) := by
  have h1 := abs_compositeTrapezoidal_eulerMaclaurin_sub_le hab hL hR hf hB
  have h2 := abs_compositeTrapezoidal_eulerMaclaurin_sub_le hab (by omega : 0 < 2 * L) hR hf hB
  have hdouble := compositeMidpointSum_eq_two_mul_compositeTrapezoidal_sub f a b L
  have hsum := (sum_midpointBernoulliCoeff_eq f a b L R).symm
  set E₁ : ℝ := compositeTrapezoidal f a b L - (∫ x in a..b, f x) -
    ∑ k ∈ Finset.Icc 1 R,
      ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) * ((b - a) / L) ^ (2 * k) *
        (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a)
  set E₂ : ℝ := compositeTrapezoidal f a b (2 * L) - (∫ x in a..b, f x) -
    ∑ k ∈ Finset.Icc 1 R,
      ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) *
        ((b - a) / ((2 * L : ℕ) : ℝ)) ^ (2 * k) *
        (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a)
  have hrew : compositeMidpointSum f a b L - (∫ x in a..b, f x) -
      ∑ k ∈ Finset.Icc 1 R,
        midpointBernoulliCoeff k * ((b - a) / L) ^ (2 * k) *
          (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a) =
      2 * E₂ - E₁ := by
    rw [hdouble, hsum]; dsimp only [E₁, E₂]; ring
  rw [hrew]
  have htri : |2 * E₂ - E₁| ≤ 2 * |E₂| + |E₁| := by
    have := abs_sub (2 * E₂) E₁
    rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
  have hcomb : 2 * ((1 / (12 * (2 * Real.pi) ^ (2 * R - 2))) * B * (b - a) ^ (2 * R + 1) /
      ((2 * L : ℕ) : ℝ) ^ (2 * R)) +
      (1 / (12 * (2 * Real.pi) ^ (2 * R - 2))) * B * (b - a) ^ (2 * R + 1) / (L : ℝ) ^ (2 * R) =
      (1 + 2 / (2 : ℝ) ^ (2 * R)) * (1 / (12 * (2 * Real.pi) ^ (2 * R - 2))) *
        B * (b - a) ^ (2 * R + 1) / (L : ℝ) ^ (2 * R) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow]
    ring
  linarith

/-- **Rational all-orders midpoint Euler–Maclaurin remainder bound**: under $a \le b$, $L \ge 1$,
$R \ge 1$, $f \in C^{2R}(\mathbb{R})$, and $|f^{(2R)}(x)| \le B$ on $[a, b]$, the remainder is at
most $B (b - a)^{2R + 1} / (8 \cdot 36^{R - 1} L^{2R})$. -/
theorem abs_compositeMidpointSum_eulerMaclaurin_sub_le_pow_36 {f : ℝ → ℝ} {a b B : ℝ} {L R : ℕ}
    (hab : a ≤ b) (hL : 0 < L) (hR : 1 ≤ R) (hf : ContDiff ℝ (2 * R) f)
    (hB : ∀ x ∈ Icc a b, |iteratedDeriv (2 * R) f x| ≤ B) :
    |compositeMidpointSum f a b L - (∫ x in a..b, f x) -
        ∑ k ∈ Finset.Icc 1 R,
          midpointBernoulliCoeff k * ((b - a) / L) ^ (2 * k) *
            (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a)| ≤
      B * (b - a) ^ (2 * R + 1) / (8 * (36 : ℝ) ^ (R - 1) * (L : ℝ) ^ (2 * R)) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB a (left_mem_Icc.mpr hab))
  have hba0 : 0 ≤ b - a := sub_nonneg.mpr hab
  have hL0 : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hpow2 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * R) := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h1 : 1 + 2 / (2 : ℝ) ^ (2 * R) ≤ 3 / 2 := by
    have hdiv : 2 / (2 : ℝ) ^ (2 * R) ≤ 1 / 2 := by
      have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
        (by norm_num : (0 : ℝ) < 4) hpow2
      linarith
    linarith
  have h2 := one_div_twelve_two_pi_pow_le R
  have hconst : (1 + 2 / (2 : ℝ) ^ (2 * R)) * (1 / (12 * (2 * Real.pi) ^ (2 * R - 2))) ≤
      1 / (8 * (36 : ℝ) ^ (R - 1)) := by
    calc
      (1 + 2 / (2 : ℝ) ^ (2 * R)) * (1 / (12 * (2 * Real.pi) ^ (2 * R - 2)))
        ≤ (3 / 2) * (1 / (12 * (36 : ℝ) ^ (R - 1))) :=
          mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ = 1 / (8 * (36 : ℝ) ^ (R - 1)) := by ring
  refine (abs_compositeMidpointSum_eulerMaclaurin_sub_le hab hL hR hf hB).trans ?_
  calc
    (1 + 2 / (2 : ℝ) ^ (2 * R)) * (1 / (12 * (2 * Real.pi) ^ (2 * R - 2))) *
        B * (b - a) ^ (2 * R + 1) / (L : ℝ) ^ (2 * R)
      = ((1 + 2 / (2 : ℝ) ^ (2 * R)) * (1 / (12 * (2 * Real.pi) ^ (2 * R - 2)))) *
          (B * (b - a) ^ (2 * R + 1) / (L : ℝ) ^ (2 * R)) := by ring
    _ ≤ (1 / (8 * (36 : ℝ) ^ (R - 1))) *
          (B * (b - a) ^ (2 * R + 1) / (L : ℝ) ^ (2 * R)) :=
        mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = B * (b - a) ^ (2 * R + 1) / (8 * (36 : ℝ) ^ (R - 1) * (L : ℝ) ^ (2 * R)) := by ring

/-- **Unit-interval midpoint Euler–Maclaurin remainder bound**: specialization of
`abs_compositeMidpointSum_eulerMaclaurin_sub_le` to $[0, 1]$. -/
theorem abs_unit_midpoint_eulerMaclaurin_sub_le {f : ℝ → ℝ} {B : ℝ} {L R : ℕ}
    (hL : 0 < L) (hR : 1 ≤ R) (hf : ContDiff ℝ (2 * R) f)
    (hB : ∀ x ∈ Icc (0 : ℝ) 1, |iteratedDeriv (2 * R) f x| ≤ B) :
    |compositeMidpointSum f 0 1 L - (∫ x in (0 : ℝ)..1, f x) -
        ∑ k ∈ Finset.Icc 1 R,
          midpointBernoulliCoeff k * (1 / (L : ℝ)) ^ (2 * k) *
            (iteratedDeriv (2 * k - 1) f 1 - iteratedDeriv (2 * k - 1) f 0)| ≤
      (1 + 2 / (2 : ℝ) ^ (2 * R)) * (1 / (12 * (2 * Real.pi) ^ (2 * R - 2))) *
        B / (L : ℝ) ^ (2 * R) := by
  simpa only [sub_zero, one_pow, mul_one] using
    abs_compositeMidpointSum_eulerMaclaurin_sub_le (zero_le_one' ℝ) hL hR hf hB

/-- **Rational unit-interval midpoint Euler–Maclaurin remainder bound**: specialization of
`abs_compositeMidpointSum_eulerMaclaurin_sub_le_pow_36` to $[0, 1]$. -/
theorem abs_unit_midpoint_eulerMaclaurin_sub_le_pow_36 {f : ℝ → ℝ} {B : ℝ} {L R : ℕ}
    (hL : 0 < L) (hR : 1 ≤ R) (hf : ContDiff ℝ (2 * R) f)
    (hB : ∀ x ∈ Icc (0 : ℝ) 1, |iteratedDeriv (2 * R) f x| ≤ B) :
    |compositeMidpointSum f 0 1 L - (∫ x in (0 : ℝ)..1, f x) -
        ∑ k ∈ Finset.Icc 1 R,
          midpointBernoulliCoeff k * (1 / (L : ℝ)) ^ (2 * k) *
            (iteratedDeriv (2 * k - 1) f 1 - iteratedDeriv (2 * k - 1) f 0)| ≤
      B / (8 * (36 : ℝ) ^ (R - 1) * (L : ℝ) ^ (2 * R)) := by
  simpa only [sub_zero, one_pow, mul_one] using
    abs_compositeMidpointSum_eulerMaclaurin_sub_le_pow_36 (zero_le_one' ℝ) hL hR hf hB

/-- **High-order midpoint error bound under matching odd endpoint derivatives**: if
$f^{(2k - 1)}(b) = f^{(2k - 1)}(a)$ for all $1 \le k \le R$, all Euler–Maclaurin boundary terms
cancel and the composite midpoint quadrature error is bounded by
$(1 + 2 / 2^{2R}) \cdot \frac{1}{12 (2\pi)^{2R - 2}} B (b - a)^{2R + 1} / L^{2R}$. -/
theorem abs_compositeMidpointSum_sub_integral_le_of_eq_deriv {f : ℝ → ℝ} {a b B : ℝ} {L R : ℕ}
    (hab : a ≤ b) (hL : 0 < L) (hR : 1 ≤ R) (hf : ContDiff ℝ (2 * R) f)
    (hB : ∀ x ∈ Icc a b, |iteratedDeriv (2 * R) f x| ≤ B)
    (heq : ∀ k ∈ Finset.Icc 1 R, iteratedDeriv (2 * k - 1) f b = iteratedDeriv (2 * k - 1) f a) :
    |compositeMidpointSum f a b L - ∫ x in a..b, f x| ≤
      (1 + 2 / (2 : ℝ) ^ (2 * R)) * (1 / (12 * (2 * Real.pi) ^ (2 * R - 2))) *
        B * (b - a) ^ (2 * R + 1) / (L : ℝ) ^ (2 * R) := by
  have hsum0 : ∑ k ∈ Finset.Icc 1 R,
      midpointBernoulliCoeff k * ((b - a) / L) ^ (2 * k) *
        (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by rw [heq k hk, sub_self, mul_zero]
  simpa only [hsum0, sub_zero] using
    abs_compositeMidpointSum_eulerMaclaurin_sub_le hab hL hR hf hB

/-- **Rational high-order midpoint error bound under matching odd endpoint derivatives**: if
$f^{(2k - 1)}(b) = f^{(2k - 1)}(a)$ for all $1 \le k \le R$, then
$|M_L(f; a, b) - \int_a^b f(x)\,dx| \le B (b - a)^{2R + 1} / (8 \cdot 36^{R - 1} L^{2R})$. -/
theorem abs_compositeMidpointSum_sub_integral_le_pow_36_of_eq_deriv {f : ℝ → ℝ} {a b B : ℝ}
    {L R : ℕ} (hab : a ≤ b) (hL : 0 < L) (hR : 1 ≤ R) (hf : ContDiff ℝ (2 * R) f)
    (hB : ∀ x ∈ Icc a b, |iteratedDeriv (2 * R) f x| ≤ B)
    (heq : ∀ k ∈ Finset.Icc 1 R, iteratedDeriv (2 * k - 1) f b = iteratedDeriv (2 * k - 1) f a) :
    |compositeMidpointSum f a b L - ∫ x in a..b, f x| ≤
      B * (b - a) ^ (2 * R + 1) / (8 * (36 : ℝ) ^ (R - 1) * (L : ℝ) ^ (2 * R)) := by
  have hsum0 : ∑ k ∈ Finset.Icc 1 R,
      midpointBernoulliCoeff k * ((b - a) / L) ^ (2 * k) *
        (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by rw [heq k hk, sub_self, mul_zero]
  simpa only [hsum0, sub_zero] using
    abs_compositeMidpointSum_eulerMaclaurin_sub_le_pow_36 hab hL hR hf hB

/-! ### 5. Exactness and Sharpness Witnesses -/

/-- **Quadratic exactness witness**: for $f(x) = x^2$ on $[0, 1]$ at $L = 1, R = 1$, the composite
midpoint error equals $-1 / 12$, matching the $R = 1$ Euler–Maclaurin boundary term with zero
remainder. -/
theorem compositeMidpointSum_eulerMaclaurin_sq_unit :
    compositeMidpointSum (fun x ↦ x ^ 2) 0 1 1 - (∫ x in (0 : ℝ)..1, x ^ 2) = -(1 / 12) ∧
      (∑ k ∈ Finset.Icc 1 1,
        midpointBernoulliCoeff k * ((1 - 0 : ℝ) / (1 : ℕ)) ^ (2 * k) *
          (iteratedDeriv (2 * k - 1) (fun x : ℝ ↦ x ^ 2) 1 -
            iteratedDeriv (2 * k - 1) (fun x : ℝ ↦ x ^ 2) 0)) = -(1 / 12) ∧
      ∫ u in (0 : ℝ)..(1 : ℕ),
        periodicBernoulli 2 u *
          iteratedDeriv 2 (fun x : ℝ ↦ x ^ 2) (0 + u * ((1 - 0 : ℝ) / (1 : ℕ))) = 0 := by
  have hd1 : ∀ x : ℝ, iteratedDeriv 1 (fun t : ℝ ↦ t ^ 2) x = 2 * x := fun x ↦ by
    rw [iteratedDeriv_pow]; norm_num [Nat.descFactorial]
  have hd2 : ∀ x : ℝ, iteratedDeriv 2 (fun t : ℝ ↦ t ^ 2) x = 2 := fun x ↦ by
    rw [iteratedDeriv_pow]; norm_num [Nat.descFactorial]
  refine ⟨?_, ?_, ?_⟩
  · rw [compositeMidpointSum_one, integral_pow]; norm_num
  · rw [Finset.Icc_self, Finset.sum_singleton, midpointBernoulliCoeff_one,
      show 2 * 1 - 1 = 1 by rfl, hd1, hd1]
    norm_num
  · simp_rw [hd2, intervalIntegral.integral_mul_const]
    have h0 := Asymptotics.integral_periodicBernoulli_intCast_succ (n := 2) (by decide) 0
    simp only [Int.cast_zero, zero_add] at h0
    rw [Nat.cast_one, h0, zero_mul]

/-- **Sharpness witness for `abs_bernoulliFun_div_factorial_even_le_pi`**: at $r = 1$ and $x = 0$,
$|B_2(0) / 2!| = 1 / 12 = 1 / (12 (2\pi)^{2 \cdot 1 - 2})$. -/
theorem abs_bernoulliFun_div_factorial_two_zero :
    |bernoulliFun 2 0 / ((2 : ℕ)! : ℝ)| = 1 / 12 ∧
      (1 / 12 : ℝ) = 1 / (12 * (2 * Real.pi) ^ (2 * 1 - 2)) := by
  refine ⟨?_, ?_⟩
  · rw [bernoulliFun_eval_zero, bernoulli_two]
    norm_num [Nat.factorial]
  · norm_num

end Quadrature
