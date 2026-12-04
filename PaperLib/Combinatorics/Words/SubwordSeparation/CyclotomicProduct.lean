module

public import PaperLib.Combinatorics.Words.SubwordSeparation.PeakingPolynomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cyclotomic Product Bounds for Peaking-Polynomial Pullbacks

This module establishes the harmonic zero-mean identity and the cyclotomic Riemann-sum product
estimate for $1 - h_a(e^{2\pi i (\delta_0 + k / m)})^d$, where $h_a = \text{chasePeakingPoly } a$
is Zachary Chase's linear-deviation peaking polynomial:

1. **Harmonic Taylor remainder for $\log \|1 - u\|$**:
   for $0 < a$, $\|u\| \le 1 - a$, and $M \in \mathbb{N}$,
   $|\log \|1 - u\| + \sum_{\ell = 1}^M \mathrm{Re}(u^\ell) / \ell| \le (1 - a)^{M + 1} / a$.
2. **Zero-mean integral on the unit circle**:
   for $a \in (0, 1]$, $1 \le d$, and $\delta_0 \in \mathbb{R}$,
   $\int_0^1 \log \|1 - h_a(e^{2\pi i (\delta_0 + t)})^d\|\, dt = 0$.
3. **Truncated cyclotomic product bound**:
   for $a \in (0, 1 / 16]$, $1 \le d$, $4 \le J_1$, $2 J_1 < m$, $|\delta_0| \le 1 / (2 m)$, and
   $a \le J_1 / (2 m)$,
   $\prod_{k = J_1}^{m - J_1} \|1 - h_a(e^{2\pi i (\delta_0 + k / m)})^d\| \le
   \exp(2 J_1 \log(a^{-1}) + 3145728\, d (\log(a^{-1}))^2 (1 + \log m))$.

## Main declarations

* `PaperLib.Complex.abs_log_norm_one_sub_add_sum_le`:
  quantitative harmonic Taylor remainder bound for $\log \|1 - u\|$ on $\|u\| \le 1 - a$.
* `PaperLib.Polynomial.norm_one_sub_eval_chasePeakingPoly_pow_ge`,
  `PaperLib.Polynomial.integral_log_norm_one_sub_chasePeakingPoly_pow_eq_zero`:
  disk separation from $1$ and Jensen zero-mean integral of
  $t \mapsto \log \|1 - h_a(e^{2\pi i (\delta_0 + t)})^d\|$.
* `PaperLib.Polynomial.prod_norm_one_sub_chasePeakingPoly_pow_le`:
  Riemann-sum comparison bounding the cyclotomic product away from $t \equiv 0 \pmod 1$.

## References

* P. Borwein and T. Erdélyi, *Polynomials and Polynomial Inequalities*, Springer, 1995,
  DOI `10.1007/978-1-4612-0793-1`.
* P. Borwein and T. Erdélyi, *Littlewood-type problems on subarcs of the unit circle*,
  Indiana Univ. Math. J. **46** (1997), DOI `10.1512/iumj.1997.46.1435`.
* P. Borwein and T. Erdélyi, *On the zeros of polynomials with restricted coefficients*,
  Illinois J. Math. **41** (1997), DOI `10.1215/ijm/1256068987`.
* Z. Chase, *Separating words and trace reconstruction*,
  Proceedings of the 53rd Annual ACM SIGACT Symposium on Theory of Computing (STOC 2021),
  ACM, 2021, DOI `10.1145/3406325.3451118`.
-/

public section

open Filter Set
open scoped Polynomial Real Topology

/-! ### Harmonic Taylor Expansion of `log ‖1 - u‖` -/

private lemma one_sub_mul_geom_sum (w : ℂ) (M : ℕ) :
    (1 - w) * ∑ k ∈ Finset.range M, w ^ k = 1 - w ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private lemma norm_one_sub_real_mul_ge {a : ℝ} {u : ℂ} (hu : ‖u‖ ≤ 1 - a) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) : a ≤ ‖1 - (τ : ℂ) * u‖ := by
  have hτu : ‖(τ : ℂ) * u‖ ≤ 1 - a := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτ.1]
    exact (mul_le_of_le_one_left (norm_nonneg u) hτ.2).trans hu
  have htri : (1 : ℝ) ≤ ‖1 - (τ : ℂ) * u‖ + ‖(τ : ℂ) * u‖ := by
    simpa using norm_add_le (1 - (τ : ℂ) * u) ((τ : ℂ) * u)
  linarith

private lemma norm_sq_one_sub_real_mul_eq (u : ℂ) (τ : ℝ) :
    ‖1 - (τ : ℂ) * u‖ ^ 2 = 1 - 2 * τ * u.re + τ ^ 2 * ‖u‖ ^ 2 := by
  have hu_sq : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im, add_zero, zero_sub]
  linear_combination τ ^ 2 * hu_sq

private lemma hasDerivAt_log_one_sub_taylor {a : ℝ} (ha : 0 < a) {u : ℂ} (hu : ‖u‖ ≤ 1 - a)
    (M : ℕ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun s : ℝ ↦
        (1 / 2 : ℝ) * Real.log (1 - 2 * s * u.re + s ^ 2 * ‖u‖ ^ 2) +
          ∑ ℓ ∈ Finset.Icc 1 M, s ^ ℓ / (ℓ : ℝ) * (u ^ ℓ).re)
      ((-(τ ^ M : ℂ) * u ^ (M + 1) / (1 - (τ : ℂ) * u)).re) τ := by
  let Q : ℝ → ℝ := fun s ↦ 1 - 2 * s * u.re + s ^ 2 * ‖u‖ ^ 2
  have h1_ge : a ≤ ‖1 - (τ : ℂ) * u‖ := norm_one_sub_real_mul_ge hu hτ
  have h1_ne : 1 - (τ : ℂ) * u ≠ 0 := by
    intro h0
    have : ‖1 - (τ : ℂ) * u‖ = 0 := by simp [h0]
    linarith
  have hQ_eq : Q τ = ‖1 - (τ : ℂ) * u‖ ^ 2 := (norm_sq_one_sub_real_mul_eq u τ).symm
  have hQ_pos : 0 < Q τ := by
    rw [hQ_eq]
    exact pow_pos (ha.trans_le h1_ge) 2
  have hQ_deriv : HasDerivAt Q (-2 * u.re + 2 * τ * ‖u‖ ^ 2) τ := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - 2 * u.re * s) (0 - 2 * u.re * 1) τ :=
      (hasDerivAt_const τ (1 : ℝ)).sub ((hasDerivAt_id τ).const_mul (2 * u.re))
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * ‖u‖ ^ 2) ((2 * τ ^ 1) * ‖u‖ ^ 2) τ :=
      (hasDerivAt_pow 2 τ).mul_const (‖u‖ ^ 2)
    convert h1.add h2 using 1
    · ext s; dsimp [Q]; ring
    · ring
  have hlog_deriv :
      HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.log (Q s))
        ((-u.re + τ * ‖u‖ ^ 2) / Q τ) τ := by
    convert (((Real.hasDerivAt_log hQ_pos.ne').comp τ hQ_deriv).const_mul (1 / 2 : ℝ)) using 1
    · rfl
    · field_simp [hQ_pos.ne']
  have hsum_deriv :
      HasDerivAt (fun s : ℝ ↦ ∑ ℓ ∈ Finset.Icc 1 M, s ^ ℓ / (ℓ : ℝ) * (u ^ ℓ).re)
        (∑ ℓ ∈ Finset.Icc 1 M, τ ^ (ℓ - 1) * (u ^ ℓ).re) τ := by
    refine HasDerivAt.fun_sum fun ℓ hℓ ↦ ?_
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hℓ).1
    convert ((hasDerivAt_pow ℓ τ).mul_const ((u ^ ℓ).re / (ℓ : ℝ))) using 1
    · ext s; ring
    · field_simp [hℓ_pos.ne']
  convert hlog_deriv.add hsum_deriv using 1
  have hdiv_re : (-u.re + τ * ‖u‖ ^ 2) / Q τ = (-u / (1 - (τ : ℂ) * u)).re := by
    have hu_sq : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have hnsq : Complex.normSq (1 - (τ : ℂ) * u) = Q τ := by
      rw [Complex.normSq_eq_norm_sq, hQ_eq]
    rw [Complex.div_re, hnsq]
    simp only [Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.one_im,
      Complex.mul_im, add_zero, zero_sub]
    field_simp [hQ_pos.ne']
    linear_combination -τ * hu_sq
  have hgeom_re :
      ∑ ℓ ∈ Finset.Icc 1 M, τ ^ (ℓ - 1) * (u ^ ℓ).re =
        ((u - (τ ^ M : ℂ) * u ^ (M + 1)) / (1 - (τ : ℂ) * u)).re := by
    have hbij :
        ∑ ℓ ∈ Finset.Icc 1 M, τ ^ (ℓ - 1) * (u ^ ℓ).re =
          (u * ∑ k ∈ Finset.range M, ((τ : ℂ) * u) ^ k).re := by
      rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_bij (fun ℓ _ ↦ ℓ - 1) ?_ ?_ ?_ ?_
      · intro ℓ hℓ; simp only [Finset.mem_Icc] at hℓ; simp only [Finset.mem_range]; omega
      · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq; simp only [Finset.mem_Icc] at hℓ₁ hℓ₂; omega
      · intro k hk
        simp only [Finset.mem_range] at hk
        exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro ℓ hℓ
        have hℓ1 : ℓ - 1 + 1 = ℓ := by have := (Finset.mem_Icc.mp hℓ).1; omega
        have heq_c :
            u * ((τ : ℂ) * u) ^ (ℓ - 1) = ((τ ^ (ℓ - 1) : ℝ) : ℂ) * u ^ ℓ := by
          rw [mul_pow, ← mul_assoc, mul_comm u ((τ : ℂ) ^ (ℓ - 1)), mul_assoc, ← pow_succ', hℓ1,
            Complex.ofReal_pow]
        rw [heq_c, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hbij]
    have hgeom :
        ∑ k ∈ Finset.range M, ((τ : ℂ) * u) ^ k =
          (1 - ((τ : ℂ) * u) ^ M) / (1 - (τ : ℂ) * u) := by
      rw [eq_div_iff h1_ne, mul_comm, one_sub_mul_geom_sum]
    have hnum : u * (1 - ((τ : ℂ) * u) ^ M) = u - (τ ^ M : ℂ) * u ^ (M + 1) := by
      rw [mul_pow, pow_succ]
      ring
    rw [hgeom, mul_div_assoc', hnum]
  rw [hdiv_re, hgeom_re, ← Complex.add_re]
  congr 1
  field_simp [h1_ne]
  ring

namespace PaperLib.Complex

open _root_.Complex

/-- Taylor remainder bound for `Real.log ‖1 - u‖`: for `0 < a`, `u : ℂ` with `‖u‖ ≤ 1 - a`, and
`M : ℕ`,
`|Real.log ‖1 - u‖ + ∑ ℓ ∈ Finset.Icc 1 M, (u ^ ℓ).re / (ℓ : ℝ)| ≤ (1 - a) ^ (M + 1) / a`. -/
theorem abs_log_norm_one_sub_add_sum_le {a : ℝ} (ha : 0 < a) {u : ℂ}
    (hu : ‖u‖ ≤ 1 - a) (M : ℕ) :
    |Real.log ‖1 - u‖ + ∑ ℓ ∈ Finset.Icc 1 M, (u ^ ℓ).re / (ℓ : ℝ)| ≤
      (1 - a) ^ (M + 1) / a := by
  have ha1 : 0 ≤ 1 - a := (norm_nonneg u).trans hu
  let Φ : ℝ → ℝ := fun s ↦
    (1 / 2 : ℝ) * Real.log (1 - 2 * s * u.re + s ^ 2 * ‖u‖ ^ 2) +
      ∑ ℓ ∈ Finset.Icc 1 M, s ^ ℓ / (ℓ : ℝ) * (u ^ ℓ).re
  let Φ' : ℝ → ℝ := fun s ↦ (-(s ^ M : ℂ) * u ^ (M + 1) / (1 - (s : ℂ) * u)).re
  have hderiv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt Φ (Φ' s) s := fun s hs ↦
    hasDerivAt_log_one_sub_taylor ha hu M hs
  have hcont : ContinuousOn Φ (Icc 0 1) :=
    fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope Φ Φ' zero_lt_one hcont fun s hs ↦ hderiv s (Ioo_subset_Icc_self hs)
  have hΦ0 : Φ 0 = 0 := by
    dsimp [Φ]
    rw [show 1 - 2 * (0 : ℝ) * u.re + (0 : ℝ) ^ 2 * ‖u‖ ^ 2 = 1 by ring, Real.log_one, mul_zero,
      zero_add, Finset.sum_eq_zero]
    intro ℓ hℓ
    have hℓ_ne : ℓ ≠ 0 := by have := (Finset.mem_Icc.mp hℓ).1; omega
    simp [zero_pow hℓ_ne]
  have hΦ1 : Φ 1 = Real.log ‖1 - u‖ + ∑ ℓ ∈ Finset.Icc 1 M, (u ^ ℓ).re / (ℓ : ℝ) := by
    have hsq : 1 - 2 * (1 : ℝ) * u.re + (1 : ℝ) ^ 2 * ‖u‖ ^ 2 = ‖1 - u‖ ^ 2 := by
      simpa using (norm_sq_one_sub_real_mul_eq u 1).symm
    dsimp [Φ]
    rw [hsq, Real.log_pow, show (1 / 2 : ℝ) * ((2 : ℕ) * Real.log ‖1 - u‖) = Real.log ‖1 - u‖ by
      push_cast; ring]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    ring
  have hc_Icc : c ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hc
  have hc_den : a ≤ ‖1 - (c : ℂ) * u‖ := norm_one_sub_real_mul_ge hu hc_Icc
  have hc_pow : |c| ^ M ≤ 1 ^ M :=
    pow_le_pow_left₀ (abs_nonneg c) (by rw [abs_of_nonneg hc_Icc.1]; exact hc_Icc.2) M
  have hΦ'_bound : |Φ' c| ≤ (1 - a) ^ (M + 1) / a := by
    calc
      |Φ' c| ≤ ‖-(c ^ M : ℂ) * u ^ (M + 1) / (1 - (c : ℂ) * u)‖ := Complex.abs_re_le_norm _
      _ = |c| ^ M * ‖u‖ ^ (M + 1) / ‖1 - (c : ℂ) * u‖ := by
          rw [norm_div, norm_mul, norm_neg, ← Complex.ofReal_pow, Complex.norm_real,
            Real.norm_eq_abs, abs_pow, norm_pow]
      _ ≤ 1 ^ M * (1 - a) ^ (M + 1) / ‖1 - (c : ℂ) * u‖ := by
          refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
          exact mul_le_mul hc_pow (pow_le_pow_left₀ (norm_nonneg u) hu (M + 1)) (by positivity)
            (by positivity)
      _ ≤ (1 - a) ^ (M + 1) / a := by
          rw [one_pow, one_mul]
          exact div_le_div_of_nonneg_left (pow_nonneg ha1 (M + 1)) ha hc_den
  have heq : Φ 1 = Φ' c := by
    rw [hΦ0, sub_zero, sub_zero, div_one] at hslope
    exact hslope.symm
  rw [← hΦ1, heq]
  exact hΦ'_bound

end PaperLib.Complex

namespace PaperLib.Polynomial

open _root_.Polynomial

/-! ### Zero-Mean Circle Integral -/

/-- On the closed unit disk `‖z‖ ≤ 1`, for `a ∈ (0, 1]` and `1 ≤ d`,
`a ≤ ‖1 - (chasePeakingPoly a).eval z ^ d‖`. -/
theorem norm_one_sub_eval_chasePeakingPoly_pow_ge {a : ℝ} (ha : a ∈ Ioc 0 1) {d : ℕ}
    (hd : 1 ≤ d) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    a ≤ ‖1 - (chasePeakingPoly a).eval z ^ d‖ := by
  have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha.2
  let wd : ℂ := (chasePeakingPoly a).eval z ^ d
  have hpow : ‖wd‖ ≤ 1 - a := by
    dsimp [wd]
    rw [norm_pow]
    calc
      ‖(chasePeakingPoly a).eval z‖ ^ d ≤ (1 - a) ^ d :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_eval_chasePeakingPoly_le ha hz) d
      _ ≤ 1 - a := pow_le_of_le_one h1a (by linarith [ha.1]) (by omega)
  have htri : (1 : ℝ) ≤ ‖1 - wd‖ + ‖wd‖ := by
    simpa using norm_add_le (1 - wd) wd
  linarith

private lemma integral_re_monomial_exp_eq_zero (c : ℂ) {j : ℕ} (hj : 1 ≤ j) (δ₀ : ℝ) :
    ∫ t in (0 : ℝ)..1,
      (c * Complex.exp (((2 * Real.pi * (δ₀ + t) : ℝ) : ℂ) * Complex.I) ^ j).re = 0 := by
  let ω : ℝ := 2 * Real.pi * (j : ℝ)
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hω_ne : ω ≠ 0 := by positivity
  have hfun :
      (fun t : ℝ ↦ (c * Complex.exp (((2 * Real.pi * (δ₀ + t) : ℝ) : ℂ) * Complex.I) ^ j).re) =
        fun t : ℝ ↦ c.re * Real.cos (ω * (δ₀ + t)) - c.im * Real.sin (ω * (δ₀ + t)) := by
    ext t
    rw [← Complex.exp_nat_mul, show (j : ℂ) * (((2 * Real.pi * (δ₀ + t) : ℝ) : ℂ) * Complex.I) =
      ((ω * (δ₀ + t) : ℝ) : ℂ) * Complex.I by dsimp [ω]; push_cast; ring,
      Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [hfun]
  let G : ℝ → ℝ := fun t ↦
    (c.re * Real.sin (ω * (δ₀ + t)) + c.im * Real.cos (ω * (δ₀ + t))) / ω
  have hG_deriv : ∀ t : ℝ,
      HasDerivAt G (c.re * Real.cos (ω * (δ₀ + t)) - c.im * Real.sin (ω * (δ₀ + t))) t := by
    intro t
    have hlin : HasDerivAt (fun τ : ℝ ↦ ω * (δ₀ + τ)) ω t := by
      simpa using ((hasDerivAt_const t δ₀).add (hasDerivAt_id t)).const_mul ω
    have hsin := ((Real.hasDerivAt_sin _).comp t hlin).const_mul c.re
    have hcos := ((Real.hasDerivAt_cos _).comp t hlin).const_mul c.im
    convert (hsin.add hcos).div_const ω using 1
    · ext x; dsimp [G]
    · field_simp [hω_ne]; ring
  have hcont : Continuous fun t : ℝ ↦
      c.re * Real.cos (ω * (δ₀ + t)) - c.im * Real.sin (ω * (δ₀ + t)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hG_deriv t)
    (hcont.intervalIntegrable 0 1)]
  dsimp [G]
  have harg : ω * (δ₀ + 1) = ω * δ₀ + (j : ℕ) * (2 * Real.pi) := by dsimp [ω]; ring
  rw [add_zero, harg, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi, sub_self]

private lemma integral_re_eval_exp_eq_zero {P : ℂ[X]} (hP0 : P.coeff 0 = 0) (δ₀ : ℝ) :
    ∫ t in (0 : ℝ)..1,
      (P.eval (Complex.exp (((2 * Real.pi * (δ₀ + t) : ℝ) : ℂ) * Complex.I))).re = 0 := by
  have hfun :
      (fun t : ℝ ↦ (P.eval (Complex.exp (((2 * Real.pi * (δ₀ + t) : ℝ) : ℂ) * Complex.I))).re) =
        fun t : ℝ ↦ ∑ j ∈ Finset.range (P.natDegree + 1),
          (P.coeff j * Complex.exp (((2 * Real.pi * (δ₀ + t) : ℝ) : ℂ) * Complex.I) ^ j).re := by
    ext t
    rw [Polynomial.eval_eq_sum_range, Complex.re_sum]
  rw [hfun, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [hP0]
    · exact integral_re_monomial_exp_eq_zero (P.coeff j) hj δ₀
  · intro j _
    refine Continuous.intervalIntegrable ?_ 0 1
    fun_prop

/-- Jensen-type zero-mean integral: for `a ∈ (0, 1]`, `1 ≤ d`, and `δ₀ : ℝ`,
`∫ t in (0 : ℝ)..1, Real.log ‖1 - (chasePeakingPoly a).eval (exp (2 * π * (δ₀ + t) * I)) ^ d‖ = 0`.
-/
theorem integral_log_norm_one_sub_chasePeakingPoly_pow_eq_zero {a : ℝ} (ha : a ∈ Ioc 0 1)
    {d : ℕ} (hd : 1 ≤ d) (δ₀ : ℝ) :
    ∫ t in (0 : ℝ)..1,
      Real.log ‖1 -
        (chasePeakingPoly a).eval
          (Complex.exp (((2 * Real.pi * (δ₀ + t) : ℝ) : ℂ) * Complex.I)) ^ d‖ = 0 := by
  let u : ℝ → ℂ := fun t ↦
    (chasePeakingPoly a).eval
      (Complex.exp (((2 * Real.pi * (δ₀ + t) : ℝ) : ℂ) * Complex.I)) ^ d
  let F : ℝ → ℝ := fun t ↦ Real.log ‖1 - u t‖
  have hu_norm : ∀ t : ℝ, ‖u t‖ ≤ 1 - a := by
    intro t
    have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha.2
    dsimp [u]
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _)
      (norm_eval_chasePeakingPoly_le ha (by rw [Complex.norm_exp_ofReal_mul_I])) d).trans
      (pow_le_of_le_one h1a (by linarith [ha.1]) (by omega))
  have h1u_ne : ∀ t : ℝ, ‖1 - u t‖ ≠ 0 := by
    intro t
    have hge := norm_one_sub_eval_chasePeakingPoly_pow_ge ha hd
      (z := Complex.exp (((2 * Real.pi * (δ₀ + t) : ℝ) : ℂ) * Complex.I))
      (by rw [Complex.norm_exp_ofReal_mul_I])
    linarith [ha.1]
  have hu_cont : Continuous u := by
    have hbase : Continuous fun τ : ℝ ↦
        (chasePeakingPoly a).eval (Complex.exp (((2 * Real.pi * τ : ℝ) : ℂ) * Complex.I)) :=
      Differentiable.continuous fun τ ↦ (hasDerivAt_eval_chasePeakingPoly_exp a τ).differentiableAt
    exact (hbase.comp (continuous_const.add continuous_id)).pow d
  have hF_cont : Continuous F :=
    Real.continuousOn_log.comp_continuous (continuous_norm.comp (continuous_const.sub hu_cont))
      h1u_ne
  have hbound : ∀ M : ℕ, |∫ t in (0 : ℝ)..1, F t| ≤ (1 - a) ^ (M + 1) / a := by
    intro M
    let S : ℝ → ℝ := fun t ↦ ∑ ℓ ∈ Finset.Icc 1 M, (u t ^ ℓ).re / (ℓ : ℝ)
    have hS_cont : Continuous S := by fun_prop
    have hS_int : ∫ t in (0 : ℝ)..1, S t = 0 := by
      dsimp [S]
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
        rw [intervalIntegral.integral_div]
        have hP0 : ((chasePeakingPoly a) ^ (d * ℓ)).coeff 0 = 0 := by
          have hdℓ : d * ℓ ≠ 0 := Nat.mul_ne_zero (by omega)
            (by have := (Finset.mem_Icc.mp hℓ).1; omega)
          rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
            eval_zero_chasePeakingPoly, zero_pow hdℓ]
        have heq_fn :
            (fun t : ℝ ↦ (u t ^ ℓ).re) =
              fun t : ℝ ↦ (((chasePeakingPoly a) ^ (d * ℓ)).eval
                (Complex.exp (((2 * Real.pi * (δ₀ + t) : ℝ) : ℂ) * Complex.I))).re := by
          ext t
          dsimp [u]
          rw [← pow_mul, Polynomial.eval_pow]
        rw [heq_fn, integral_re_eval_exp_eq_zero hP0 δ₀, zero_div]
      · intro ℓ _
        exact ((Complex.continuous_re.comp (hu_cont.pow ℓ)).div_const _).intervalIntegrable 0 1
    have hsum_eq : ∫ t in (0 : ℝ)..1, F t = ∫ t in (0 : ℝ)..1, (F t + S t) := by
      rw [intervalIntegral.integral_add (hF_cont.intervalIntegrable 0 1)
        (hS_cont.intervalIntegrable 0 1), hS_int, add_zero]
    rw [hsum_eq]
    have hpt : ∀ t ∈ uIoc (0 : ℝ) 1, ‖F t + S t‖ ≤ (1 - a) ^ (M + 1) / a := fun t _ ↦ by
      rw [Real.norm_eq_abs]
      exact PaperLib.Complex.abs_log_norm_one_sub_add_sum_le ha.1 (hu_norm t) M
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) hpt
    simpa using hnorm
  have htend : Tendsto (fun M : ℕ ↦ (1 - a) ^ (M + 1) / a) atTop (𝓝 0) := by
    have hpow0 : Tendsto (fun M : ℕ ↦ (1 - a) ^ (M + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr ha.2) (by linarith [ha.1])).comp
        (tendsto_add_atTop_nat 1)
    simpa using hpow0.div_const a
  have hle0 : |∫ t in (0 : ℝ)..1, F t| ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbound
  exact abs_nonpos_iff.mp hle0

/-! ### Riemann-Sum Discretization and Cyclotomic Product Bound -/

private lemma norm_pow_sub_pow_le_of_norm_le_one {w₁ w₂ : ℂ} (hw₁ : ‖w₁‖ ≤ 1) (hw₂ : ‖w₂‖ ≤ 1)
    (d : ℕ) : ‖w₁ ^ d - w₂ ^ d‖ ≤ (d : ℝ) * ‖w₁ - w₂‖ := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hsplit : w₁ ^ (d + 1) - w₂ ^ (d + 1) = w₁ * (w₁ ^ d - w₂ ^ d) + (w₁ - w₂) * w₂ ^ d := by
      simp only [pow_succ]
      ring
    calc
      ‖w₁ ^ (d + 1) - w₂ ^ (d + 1)‖
        ≤ ‖w₁ * (w₁ ^ d - w₂ ^ d)‖ + ‖(w₁ - w₂) * w₂ ^ d‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ = ‖w₁‖ * ‖w₁ ^ d - w₂ ^ d‖ + ‖w₁ - w₂‖ * ‖w₂‖ ^ d := by
          rw [norm_mul, norm_mul, norm_pow]
      _ ≤ 1 * ((d : ℝ) * ‖w₁ - w₂‖) + ‖w₁ - w₂‖ :=
          add_le_add (mul_le_mul hw₁ ih (norm_nonneg _) zero_le_one)
            (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw₂))
      _ = ((d + 1 : ℕ) : ℝ) * ‖w₁ - w₂‖ := by push_cast; ring

private lemma abs_log_sub_log_le_div {B x₁ x₂ : ℝ} (hB : 0 < B) (hx₁ : B ≤ x₁) (hx₂ : B ≤ x₂) :
    |Real.log x₁ - Real.log x₂| ≤ |x₁ - x₂| / B := by
  have hwlog : ∀ {y₁ y₂ : ℝ}, B ≤ y₁ → y₁ ≤ y₂ → Real.log y₂ - Real.log y₁ ≤ (y₂ - y₁) / B := by
    intro y₁ y₂ hy₁ hy
    rcases eq_or_lt_of_le hy with rfl | hlt
    · simp
    · have hy₁_pos : 0 < y₁ := hB.trans_le hy₁
      have hcont : ContinuousOn Real.log (Icc y₁ y₂) :=
        Real.continuousOn_log.mono fun z hz ↦ (hy₁_pos.trans_le hz.1).ne'
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.log (fun z ↦ z⁻¹) hlt hcont
        fun z hz ↦ Real.hasDerivAt_log (hy₁_pos.trans hz.1).ne'
      have hc_ge : B ≤ c := hy₁.trans hc.1.le
      have heq : Real.log y₂ - Real.log y₁ = (y₂ - y₁) / c := by
        rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope
        rw [← hslope, inv_mul_eq_div]
      rw [heq]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hy) hB hc_ge
  rcases le_total x₁ x₂ with hle | hge
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (hB.trans_le hx₁) hle)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hwlog hx₁ hle
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (hB.trans_le hx₂) hge)),
      abs_of_nonneg (sub_nonneg.mpr hge)]
    exact hwlog hx₂ hge

private lemma sum_inv_Icc_le_one_add_log {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 m, 1 / (k : ℝ) ≤ 1 + Real.log (m : ℝ) := by
  have hsplit : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, div_one]
  by_cases hm2 : 2 ≤ m
  · have hterm : ∀ k ∈ Finset.Icc 2 m, 1 / (k : ℝ) ≤ Real.log (k : ℝ) - Real.log ((k : ℝ) - 1) := by
      intro k hk
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
      have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
      have h := Real.one_sub_inv_le_log_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne', inv_div] at h
      have hsub : 1 - ((k : ℝ) - 1) / (k : ℝ) = 1 / (k : ℝ) := by field_simp; ring
      linarith
    have htele :
        ∑ k ∈ Finset.Icc 2 m, (Real.log (k : ℝ) - Real.log ((k : ℝ) - 1)) = Real.log (m : ℝ) := by
      have hbij :
          ∑ k ∈ Finset.Icc 2 m, (Real.log (k : ℝ) - Real.log ((k : ℝ) - 1)) =
            ∑ j ∈ Finset.range (m - 1),
              (Real.log (((j + 1 : ℕ) : ℝ) + 1) - Real.log ((j : ℝ) + 1)) := by
        refine Finset.sum_bij (fun k _ ↦ k - 2) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega
        · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
        · intro j hj
          simp only [Finset.mem_range] at hj
          exact ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          have hk2 : k - 2 + 2 = k := by have := (Finset.mem_Icc.mp hk).1; omega
          have h1 : (((k - 2 + 1 : ℕ) : ℝ) + 1) = (k : ℝ) := by
            have : k - 2 + 1 + 1 = k := by omega
            exact_mod_cast this
          have h2 : ((k - 2 : ℕ) : ℝ) + 1 = (k : ℝ) - 1 := by
            have : ((k - 2 : ℕ) : ℝ) + 2 = (k : ℝ) := by exact_mod_cast hk2
            linarith
          rw [h1, h2]
      rw [hbij]
      have h := Finset.sum_range_sub (fun j : ℕ ↦ Real.log ((j : ℝ) + 1)) (m - 1)
      have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast (by omega : m - 1 + 1 = m)
      simpa [hm1] using h
    linarith [(Finset.sum_le_sum hterm).trans_eq htele]
  · have hempty : Finset.Icc 2 m = ∅ := Finset.Icc_eq_empty (by omega)
    simp only [hempty, Finset.sum_empty, add_zero, le_add_iff_nonneg_right]
    exact Real.log_nonneg (by exact_mod_cast hm)

private lemma cell_norm_one_sub_chasePeakingPoly_pow_ge {a : ℝ} (ha : a ∈ Ioc 0 (1 / 16))
    {d J₁ m k : ℕ} (hd : 1 ≤ d) (hJ₁ : 4 ≤ J₁) (hm : 2 * J₁ < m)
    (hk : k ∈ Finset.Icc J₁ (m - J₁)) {δ₀ τ : ℝ} (hδ₀ : |δ₀| ≤ 1 / (2 * (m : ℝ)))
    (ha_le : a ≤ (J₁ : ℝ) / (2 * (m : ℝ)))
    (hτ : τ ∈ Icc ((k : ℝ) / (m : ℝ)) (((k + 1 : ℕ) : ℝ) / (m : ℝ))) :
    (((min k (m - k) : ℕ) : ℝ) / (8192 * (m : ℝ) * Real.log (a⁻¹) ^ 2)) ≤
      ‖1 - (chasePeakingPoly a).eval
        (Complex.exp (((2 * Real.pi * (δ₀ + τ) : ℝ) : ℂ) * Complex.I)) ^ d‖ := by
  obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Icc.mp hk
  have hmk_ge : J₁ ≤ m - k := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set jk : ℕ := min k (m - k)
  have hjk_ge : J₁ ≤ jk := le_min hk_lo hmk_ge
  have hjk4 : (4 : ℝ) ≤ (jk : ℝ) := by exact_mod_cast hJ₁.trans hjk_ge
  let s : ℝ := if δ₀ + τ ≤ 1 / 2 then δ₀ + τ else δ₀ + τ - 1
  have hexp_eq :
      Complex.exp (((2 * Real.pi * (δ₀ + τ) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) := by
    dsimp [s]
    split_ifs with hle
    · rfl
    · have hadd :
          ((2 * Real.pi * (δ₀ + τ) : ℝ) : ℂ) * Complex.I =
            ((2 * Real.pi * (δ₀ + τ - 1) : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [hadd, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hδ₀_bounds := abs_le.mp hδ₀
  have hs_bounds : (jk : ℝ) / (2 * (m : ℝ)) ≤ |s| ∧ |s| ≤ 1 / 2 := by
    dsimp [s]
    split_ifs with hle
    · have hs_lo : ((k : ℝ) - 1 / 2) / (m : ℝ) ≤ δ₀ + τ := by
        have h1 : -(1 / (2 * (m : ℝ))) + (k : ℝ) / (m : ℝ) = ((k : ℝ) - 1 / 2) / (m : ℝ) := by
          ring
        linarith [hδ₀_bounds.1, hτ.1, h1]
      have hs_pos : 0 ≤ δ₀ + τ := by
        have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hJ₁.trans hk_lo
        exact le_trans (div_nonneg (by linarith) hm_pos.le) hs_lo
      rw [abs_of_nonneg hs_pos]
      refine ⟨?_, hle⟩
      have hjk_le_k : (jk : ℝ) ≤ (k : ℝ) := by exact_mod_cast min_le_left k (m - k)
      calc
        (jk : ℝ) / (2 * (m : ℝ)) = ((jk : ℝ) / 2) / (m : ℝ) := by ring
        _ ≤ ((k : ℝ) - 1 / 2) / (m : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hm_pos.le
        _ ≤ δ₀ + τ := hs_lo
    · push Not at hle
      have hs_hi : δ₀ + τ ≤ ((k : ℝ) + 3 / 2) / (m : ℝ) := by
        have hk1 : (((k + 1 : ℕ) : ℝ) / (m : ℝ)) + 1 / (2 * (m : ℝ)) =
            ((k : ℝ) + 3 / 2) / (m : ℝ) := by push_cast; ring
        linarith [hδ₀_bounds.2, hτ.2]
      have hmk : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) :=
        Nat.cast_sub (hk_hi.trans (Nat.sub_le m J₁))
      have hs_neg : δ₀ + τ - 1 ≤ 0 := by
        have hmk4 : (4 : ℝ) ≤ (m : ℝ) - (k : ℝ) := by
          rw [← hmk]; exact_mod_cast hJ₁.trans hmk_ge
        have : ((k : ℝ) + 3 / 2) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (by linarith)
        linarith
      rw [abs_of_nonpos hs_neg, neg_sub]
      refine ⟨?_, by linarith⟩
      have hjk_le_mk : (jk : ℝ) ≤ (m : ℝ) - (k : ℝ) := by
        rw [← hmk]; exact_mod_cast min_le_right k (m - k)
      calc
        (jk : ℝ) / (2 * (m : ℝ)) = ((jk : ℝ) / 2) / (m : ℝ) := by ring
        _ ≤ ((m : ℝ) - (k : ℝ) - 3 / 2) / (m : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hm_pos.le
        _ = 1 - ((k : ℝ) + 3 / 2) / (m : ℝ) := by field_simp [hm_pos.ne']; ring
        _ ≤ 1 - (δ₀ + τ) := by linarith
  have hs_ge_a : a ≤ |s| :=
    ha_le.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hjk_ge) (by positivity)).trans
      hs_bounds.1)
  have hdrop := norm_eval_chasePeakingPoly_exp_le_sub ha hs_bounds.2 hs_ge_a
  rw [hexp_eq]
  set w : ℂ := (chasePeakingPoly a).eval (Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I))
  have hw1 : ‖w‖ ≤ 1 :=
    (norm_eval_chasePeakingPoly_le ⟨ha.1, ha.2.trans (by norm_num)⟩
      (by rw [Complex.norm_exp_ofReal_mul_I])).trans (by linarith [ha.1])
  have hpow_le : ‖w ^ d‖ ≤ ‖w‖ := by
    rw [norm_pow]
    exact pow_le_of_le_one (norm_nonneg w) hw1 (by omega)
  have htri : 1 - ‖w‖ ≤ ‖1 - w ^ d‖ := by
    have h1 : (1 : ℝ) ≤ ‖1 - w ^ d‖ + ‖w ^ d‖ := by simpa using norm_add_le (1 - w ^ d) (w ^ d)
    linarith
  have ha_inv_ge : (16 : ℝ) ≤ a⁻¹ :=
    (le_inv_comm₀ (by positivity) ha.1).mpr (by simpa only [one_div] using ha.2)
  have hlog_pos : 0 < Real.log (a⁻¹) := Real.log_pos (by linarith)
  calc
    (jk : ℝ) / (8192 * (m : ℝ) * Real.log (a⁻¹) ^ 2)
      = ((jk : ℝ) / (2 * (m : ℝ))) / (4096 * Real.log (a⁻¹) ^ 2) := by ring
    _ ≤ |s| / (4096 * Real.log (a⁻¹) ^ 2) :=
        div_le_div_of_nonneg_right hs_bounds.1 (by positivity)
    _ ≤ 1 - ‖w‖ := by linarith [hdrop]
    _ ≤ ‖1 - w ^ d‖ := htri

private lemma cell_log_sub_integral_le {a : ℝ} (ha : a ∈ Ioc 0 (1 / 16))
    {d J₁ m k : ℕ} (hd : 1 ≤ d) (hJ₁ : 4 ≤ J₁) (hm : 2 * J₁ < m)
    (hk : k ∈ Finset.Icc J₁ (m - J₁)) {δ₀ : ℝ} (hδ₀ : |δ₀| ≤ 1 / (2 * (m : ℝ)))
    (ha_le : a ≤ (J₁ : ℝ) / (2 * (m : ℝ))) :
    Real.log ‖1 - (chasePeakingPoly a).eval
        (Complex.exp (((2 * Real.pi * (δ₀ + (k : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I)) ^ d‖ -
      (m : ℝ) * ∫ τ in ((k : ℝ) / (m : ℝ))..(((k + 1 : ℕ) : ℝ) / (m : ℝ)),
        Real.log ‖1 - (chasePeakingPoly a).eval
          (Complex.exp (((2 * Real.pi * (δ₀ + τ) : ℝ) : ℂ) * Complex.I)) ^ d‖ ≤
      1572864 * (d : ℝ) * Real.log (a⁻¹) ^ 2 / ((min k (m - k) : ℕ) : ℝ) := by
  have ha1 : a ∈ Ioc 0 1 := ⟨ha.1, ha.2.trans (by norm_num)⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set jk : ℕ := min k (m - k)
  have hjk_pos : (0 : ℝ) < (jk : ℝ) := by
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    have : J₁ ≤ jk := le_min hk1 (by omega)
    exact_mod_cast (by omega : 0 < jk)
  have ha_inv_ge : (16 : ℝ) ≤ a⁻¹ :=
    (le_inv_comm₀ (by positivity) ha.1).mpr (by simpa only [one_div] using ha.2)
  have hlog_pos : 0 < Real.log (a⁻¹) := Real.log_pos (by linarith)
  let w : ℝ → ℂ := fun τ ↦
    (chasePeakingPoly a).eval (Complex.exp (((2 * Real.pi * (δ₀ + τ) : ℝ) : ℂ) * Complex.I))
  let F : ℝ → ℝ := fun τ ↦ Real.log ‖1 - w τ ^ d‖
  let t₀ : ℝ := (k : ℝ) / (m : ℝ)
  let t₁ : ℝ := ((k + 1 : ℕ) : ℝ) / (m : ℝ)
  have ht_sub : t₁ - t₀ = 1 / (m : ℝ) := by dsimp [t₀, t₁]; push_cast; field_simp [hm_pos.ne']; ring
  have ht_le : t₀ ≤ t₁ := by linarith [div_pos zero_lt_one hm_pos]
  have hF_cont : Continuous F := by
    have hw_cont : Continuous w :=
      (Differentiable.continuous fun s ↦
        (hasDerivAt_eval_chasePeakingPoly_exp a s).differentiableAt).comp
        (continuous_const.add continuous_id)
    exact Real.continuousOn_log.comp_continuous
      (continuous_norm.comp (continuous_const.sub (hw_cont.pow d))) fun s h0 ↦ by
        rw [Set.mem_singleton_iff] at h0
        have hge := norm_one_sub_eval_chasePeakingPoly_pow_ge ha1 hd
          (z := Complex.exp (((2 * Real.pi * (δ₀ + s) : ℝ) : ℂ) * Complex.I))
          (by rw [Complex.norm_exp_ofReal_mul_I])
        dsimp [w] at h0
        linarith [ha.1]
  let B : ℝ := (jk : ℝ) / (8192 * (m : ℝ) * Real.log (a⁻¹) ^ 2)
  have hB_pos : 0 < B := by positivity
  let C : ℝ := 1572864 * (d : ℝ) * Real.log (a⁻¹) ^ 2 / (jk : ℝ)
  have hpt : ∀ τ ∈ uIoc t₀ t₁, ‖F t₀ - F τ‖ ≤ C := by
    intro τ hτ_u
    rw [Real.norm_eq_abs]
    rw [uIoc_of_le ht_le] at hτ_u
    have hτ_Icc : τ ∈ Icc t₀ t₁ := ⟨hτ_u.1.le, hτ_u.2⟩
    have ht₀_Icc : t₀ ∈ Icc t₀ t₁ := ⟨le_rfl, ht_le⟩
    have hB_t₀ : B ≤ ‖1 - w t₀ ^ d‖ :=
      cell_norm_one_sub_chasePeakingPoly_pow_ge ha hd hJ₁ hm hk hδ₀ ha_le ht₀_Icc
    have hB_τ : B ≤ ‖1 - w τ ^ d‖ :=
      cell_norm_one_sub_chasePeakingPoly_pow_ge ha hd hJ₁ hm hk hδ₀ ha_le hτ_Icc
    have hw_t₀ : ‖w t₀‖ ≤ 1 :=
      (norm_eval_chasePeakingPoly_le ha1 (by rw [Complex.norm_exp_ofReal_mul_I])).trans
        (by linarith [ha.1])
    have hw_τ : ‖w τ‖ ≤ 1 :=
      (norm_eval_chasePeakingPoly_le ha1 (by rw [Complex.norm_exp_ofReal_mul_I])).trans
        (by linarith [ha.1])
    have hw_diff : ‖w t₀ - w τ‖ ≤ 192 / (m : ℝ) := by
      have hlip := norm_eval_chasePeakingPoly_exp_sub_le ha1 (δ₀ + t₀) (δ₀ + τ)
      have habs : |(δ₀ + t₀) - (δ₀ + τ)| ≤ 1 / (m : ℝ) := by
        rw [show (δ₀ + t₀) - (δ₀ + τ) = -(τ - t₀) by ring, abs_neg,
          abs_of_nonneg (sub_nonneg.mpr hτ_Icc.1)]
        linarith [hτ_Icc.2, ht_sub]
      calc
        ‖w t₀ - w τ‖ ≤ 192 * |(δ₀ + t₀) - (δ₀ + τ)| := hlip
        _ ≤ 192 * (1 / (m : ℝ)) := mul_le_mul_of_nonneg_left habs (by positivity)
        _ = 192 / (m : ℝ) := by ring
    have hnorm_diff : |‖1 - w t₀ ^ d‖ - ‖1 - w τ ^ d‖| ≤ 192 * (d : ℝ) / (m : ℝ) := by
      calc
        |‖1 - w t₀ ^ d‖ - ‖1 - w τ ^ d‖|
          ≤ ‖(1 - w t₀ ^ d) - (1 - w τ ^ d)‖ := abs_norm_sub_norm_le _ _
        _ = ‖w τ ^ d - w t₀ ^ d‖ := by congr 1; ring
        _ = ‖w t₀ ^ d - w τ ^ d‖ := norm_sub_rev _ _
        _ ≤ (d : ℝ) * ‖w t₀ - w τ‖ := norm_pow_sub_pow_le_of_norm_le_one hw_t₀ hw_τ d
        _ ≤ (d : ℝ) * (192 / (m : ℝ)) := mul_le_mul_of_nonneg_left hw_diff (by positivity)
        _ = 192 * (d : ℝ) / (m : ℝ) := by ring
    calc
      |F t₀ - F τ| ≤ |‖1 - w t₀ ^ d‖ - ‖1 - w τ ^ d‖| / B :=
        abs_log_sub_log_le_div hB_pos hB_t₀ hB_τ
      _ ≤ (192 * (d : ℝ) / (m : ℝ)) / B := div_le_div_of_nonneg_right hnorm_diff hB_pos.le
      _ = C := by
          dsimp [B, C]
          rw [div_div_eq_mul_div]
          field_simp [hm_pos.ne', hjk_pos.ne']
          ring
  have hint_diff :
      F t₀ - (m : ℝ) * ∫ τ in t₀..t₁, F τ = (m : ℝ) * ∫ τ in t₀..t₁, (F t₀ - F τ) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hF_cont.intervalIntegrable t₀ t₁),
      intervalIntegral.integral_const, smul_eq_mul, ht_sub, mul_sub]
    field_simp [hm_pos.ne']
  rw [hint_diff]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀) (b := t₁) hpt
  have habs_int : ∫ τ in t₀..t₁, (F t₀ - F τ) ≤ C * (1 / (m : ℝ)) := by
    refine (le_abs_self _).trans ?_
    simpa [Real.norm_eq_abs, ht_sub, abs_of_pos (div_pos zero_lt_one hm_pos)] using hnorm
  calc
    (m : ℝ) * ∫ τ in t₀..t₁, (F t₀ - F τ) ≤ (m : ℝ) * (C * (1 / (m : ℝ))) :=
      mul_le_mul_of_nonneg_left habs_int hm_pos.le
    _ = C := by field_simp [hm_pos.ne']

/-- Truncated cyclotomic product upper bound for Chase's peaking polynomial:
for `a ∈ (0, 1 / 16]`, `1 ≤ d`, `4 ≤ J₁`, `2 * J₁ < m`, `|δ₀| ≤ 1 / (2 * m)`, and
`a ≤ J₁ / (2 * m)`,
`∏ k ∈ Finset.Icc J₁ (m - J₁), ‖1 - h_a(exp (2 * π * (δ₀ + k / m) * I)) ^ d‖ ≤
  exp (2 * J₁ * log(a⁻¹) + 3145728 * d * log(a⁻¹) ^ 2 * (1 + log m))`. -/
theorem prod_norm_one_sub_chasePeakingPoly_pow_le {a : ℝ} (ha : a ∈ Ioc 0 (1 / 16))
    {d J₁ m : ℕ} (hd : 1 ≤ d) (hJ₁ : 4 ≤ J₁) (hm : 2 * J₁ < m) {δ₀ : ℝ}
    (hδ₀ : |δ₀| ≤ 1 / (2 * (m : ℝ))) (ha_le : a ≤ (J₁ : ℝ) / (2 * (m : ℝ))) :
    ∏ k ∈ Finset.Icc J₁ (m - J₁),
      ‖1 - (chasePeakingPoly a).eval
        (Complex.exp (((2 * Real.pi * (δ₀ + (k : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I)) ^ d‖ ≤
      Real.exp (2 * (J₁ : ℝ) * Real.log (a⁻¹) +
        3145728 * (d : ℝ) * Real.log (a⁻¹) ^ 2 * (1 + Real.log (m : ℝ))) := by
  have ha1 : a ∈ Ioc 0 1 := ⟨ha.1, ha.2.trans (by norm_num)⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have ha_inv_ge : (16 : ℝ) ≤ a⁻¹ :=
    (le_inv_comm₀ (by positivity) ha.1).mpr (by simpa only [one_div] using ha.2)
  have hlog_pos : 0 < Real.log (a⁻¹) := Real.log_pos (by linarith)
  let F : ℝ → ℝ := fun τ ↦
    Real.log ‖1 - (chasePeakingPoly a).eval
      (Complex.exp (((2 * Real.pi * (δ₀ + τ) : ℝ) : ℂ) * Complex.I)) ^ d‖
  have hF_cont : Continuous F := by
    have hw_cont : Continuous fun τ : ℝ ↦
        (chasePeakingPoly a).eval (Complex.exp (((2 * Real.pi * (δ₀ + τ) : ℝ) : ℂ) * Complex.I)) :=
      (Differentiable.continuous fun s ↦
        (hasDerivAt_eval_chasePeakingPoly_exp a s).differentiableAt).comp
        (continuous_const.add continuous_id)
    exact Real.continuousOn_log.comp_continuous
      (continuous_norm.comp (continuous_const.sub (hw_cont.pow d))) fun s h0 ↦ by
        rw [Set.mem_singleton_iff] at h0
        have hge := norm_one_sub_eval_chasePeakingPoly_pow_ge ha1 hd
          (z := Complex.exp (((2 * Real.pi * (δ₀ + s) : ℝ) : ℂ) * Complex.I))
          (by rw [Complex.norm_exp_ofReal_mul_I])
        linarith [ha.1]
  have hF_abs : ∀ τ : ℝ, ‖F τ‖ ≤ Real.log (a⁻¹) := by
    intro τ
    rw [Real.norm_eq_abs]
    set u : ℂ := (chasePeakingPoly a).eval
      (Complex.exp (((2 * Real.pi * (δ₀ + τ) : ℝ) : ℂ) * Complex.I)) ^ d
    have hge : a ≤ ‖1 - u‖ := norm_one_sub_eval_chasePeakingPoly_pow_ge ha1 hd
      (by rw [Complex.norm_exp_ofReal_mul_I])
    have hle : ‖1 - u‖ ≤ a⁻¹ := by
      have hu1 : ‖u‖ ≤ 1 := by
        dsimp [u]; rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _)
          ((norm_eval_chasePeakingPoly_le ha1 (by rw [Complex.norm_exp_ofReal_mul_I])).trans
            (by linarith [ha.1]))
      have h2 : ‖1 - u‖ ≤ 2 := (norm_sub_le 1 u).trans (by norm_num; linarith)
      linarith
    rw [abs_le]
    exact ⟨by rw [← Real.log_inv, inv_inv]; exact Real.log_le_log ha.1 hge,
      Real.log_le_log (ha.1.trans_le hge) hle⟩
  let a_lo : ℝ := (J₁ : ℝ) / (m : ℝ)
  let a_hi : ℝ := ((m - J₁ + 1 : ℕ) : ℝ) / (m : ℝ)
  have hint_mid_le : (m : ℝ) * ∫ τ in a_lo..a_hi, F τ ≤ 2 * (J₁ : ℝ) * Real.log (a⁻¹) := by
    have h01 : ∫ τ in (0 : ℝ)..1, F τ = 0 :=
      integral_log_norm_one_sub_chasePeakingPoly_pow_eq_zero ha1 hd δ₀
    have hsplit1 :
        (∫ τ in (0 : ℝ)..a_lo, F τ) + (∫ τ in a_lo..a_hi, F τ) = ∫ τ in (0 : ℝ)..a_hi, F τ :=
      intervalIntegral.integral_add_adjacent_intervals
        (hF_cont.intervalIntegrable 0 a_lo) (hF_cont.intervalIntegrable a_lo a_hi)
    have hsplit2 :
        (∫ τ in (0 : ℝ)..a_hi, F τ) + (∫ τ in a_hi..1, F τ) = ∫ τ in (0 : ℝ)..1, F τ :=
      intervalIntegral.integral_add_adjacent_intervals
        (hF_cont.intervalIntegrable 0 a_hi) (hF_cont.intervalIntegrable a_hi 1)
    have hmid_eq :
        ∫ τ in a_lo..a_hi, F τ = -(∫ τ in (0 : ℝ)..a_lo, F τ) - ∫ τ in a_hi..1, F τ := by
      linarith
    have hlo_nonneg : 0 ≤ a_lo := by positivity
    have h1_sub_hi : 0 ≤ 1 - a_hi ∧ 1 - a_hi ≤ (J₁ : ℝ) / (m : ℝ) := by
      have hcast : ((m - J₁ + 1 : ℕ) : ℝ) = (m : ℝ) - (J₁ : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : J₁ ≤ m)]
      dsimp [a_hi]
      rw [hcast]
      constructor
      · rw [sub_nonneg, div_le_one hm_pos]
        linarith [show (4 : ℝ) ≤ (J₁ : ℝ) by exact_mod_cast hJ₁]
      · have : 1 - ((m : ℝ) - (J₁ : ℝ) + 1) / (m : ℝ) = ((J₁ : ℝ) - 1) / (m : ℝ) := by
          field_simp [hm_pos.ne']; ring
        rw [this]
        exact div_le_div_of_nonneg_right (by linarith) hm_pos.le
    have hb1 : |∫ τ in (0 : ℝ)..a_lo, F τ| ≤ Real.log (a⁻¹) * a_lo := by
      simpa [Real.norm_eq_abs, abs_of_nonneg hlo_nonneg] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := a_lo)
          fun τ _ ↦ hF_abs τ
    have hb2 : |∫ τ in a_hi..1, F τ| ≤ Real.log (a⁻¹) * (1 - a_hi) := by
      simpa [Real.norm_eq_abs, abs_of_nonneg h1_sub_hi.1] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := a_hi) (b := 1) fun τ _ ↦ hF_abs τ
    have hmid_bound : ∫ τ in a_lo..a_hi, F τ ≤ 2 * ((J₁ : ℝ) / (m : ℝ)) * Real.log (a⁻¹) := by
      have h1 := neg_le_abs (∫ τ in (0 : ℝ)..a_lo, F τ)
      have h2 := neg_le_abs (∫ τ in a_hi..1, F τ)
      have h2' : Real.log (a⁻¹) * (1 - a_hi) ≤ Real.log (a⁻¹) * ((J₁ : ℝ) / (m : ℝ)) :=
        mul_le_mul_of_nonneg_left h1_sub_hi.2 hlog_pos.le
      dsimp [a_lo] at hb1 hmid_eq ⊢
      linarith
    calc
      (m : ℝ) * ∫ τ in a_lo..a_hi, F τ ≤
          (m : ℝ) * (2 * ((J₁ : ℝ) / (m : ℝ)) * Real.log (a⁻¹)) :=
        mul_le_mul_of_nonneg_left hmid_bound hm_pos.le
      _ = 2 * (J₁ : ℝ) * Real.log (a⁻¹) := by field_simp [hm_pos.ne']
  have hsum_int :
      ∑ k ∈ Finset.Icc J₁ (m - J₁),
          (m : ℝ) * ∫ τ in ((k : ℝ) / (m : ℝ))..(((k + 1 : ℕ) : ℝ) / (m : ℝ)), F τ =
        (m : ℝ) * ∫ τ in a_lo..a_hi, F τ := by
    have hIcc : Finset.Icc J₁ (m - J₁) = Finset.Ico J₁ (m - J₁ + 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [← Finset.mul_sum, hIcc]
    congr 1
    exact intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun k : ℕ ↦ (k : ℝ) / (m : ℝ))
      (by omega : J₁ ≤ m - J₁ + 1) fun k _ ↦ hF_cont.intervalIntegrable _ _
  have hharm_sum :
      ∑ k ∈ Finset.Icc J₁ (m - J₁), 1 / ((min k (m - k) : ℕ) : ℝ) ≤ 2 * (1 + Real.log (m : ℝ)) := by
    have hmin_le : ∀ k ∈ Finset.Icc J₁ (m - J₁),
        1 / ((min k (m - k) : ℕ) : ℝ) ≤ 1 / (k : ℝ) + 1 / ((m - k : ℕ) : ℝ) := by
      intro k _
      rcases le_total k (m - k) with hle | hge
      · rw [min_eq_left hle]; linarith [show 0 ≤ 1 / ((m - k : ℕ) : ℝ) by positivity]
      · rw [min_eq_right hge]; linarith [show 0 ≤ 1 / (k : ℝ) by positivity]
    have hsub1 : ∑ k ∈ Finset.Icc J₁ (m - J₁), 1 / (k : ℝ) ≤ 1 + Real.log (m : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega,
          by have := (Finset.mem_Icc.mp hk).2; omega⟩)
        fun k _ _ ↦ by positivity).trans (sum_inv_Icc_le_one_add_log (by omega))
    have hbij :
        ∑ k ∈ Finset.Icc J₁ (m - J₁), 1 / ((m - k : ℕ) : ℝ) =
          ∑ j ∈ Finset.Icc J₁ (m - J₁), 1 / (j : ℝ) := by
      refine Finset.sum_bij (fun k _ ↦ m - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        exact ⟨m - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    calc
      ∑ k ∈ Finset.Icc J₁ (m - J₁), 1 / ((min k (m - k) : ℕ) : ℝ)
        ≤ ∑ k ∈ Finset.Icc J₁ (m - J₁), (1 / (k : ℝ) + 1 / ((m - k : ℕ) : ℝ)) :=
          Finset.sum_le_sum hmin_le
      _ = (∑ k ∈ Finset.Icc J₁ (m - J₁), 1 / (k : ℝ)) +
            ∑ k ∈ Finset.Icc J₁ (m - J₁), 1 / ((m - k : ℕ) : ℝ) := Finset.sum_add_distrib
      _ ≤ 2 * (1 + Real.log (m : ℝ)) := by rw [hbij]; linarith
  have hsum_F :
      ∑ k ∈ Finset.Icc J₁ (m - J₁), F ((k : ℝ) / (m : ℝ)) ≤
        2 * (J₁ : ℝ) * Real.log (a⁻¹) +
          3145728 * (d : ℝ) * Real.log (a⁻¹) ^ 2 * (1 + Real.log (m : ℝ)) := by
    have hdiff_sum :
        ∑ k ∈ Finset.Icc J₁ (m - J₁), F ((k : ℝ) / (m : ℝ)) -
            (m : ℝ) * ∫ τ in a_lo..a_hi, F τ ≤
          ∑ k ∈ Finset.Icc J₁ (m - J₁),
            (1572864 * (d : ℝ) * Real.log (a⁻¹) ^ 2) * (1 / ((min k (m - k) : ℕ) : ℝ)) := by
      rw [← hsum_int, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hcell := cell_log_sub_integral_le ha hd hJ₁ hm hk hδ₀ ha_le
      dsimp [F]
      linarith [show 1572864 * (d : ℝ) * Real.log (a⁻¹) ^ 2 / ((min k (m - k) : ℕ) : ℝ) =
        (1572864 * (d : ℝ) * Real.log (a⁻¹) ^ 2) * (1 / ((min k (m - k) : ℕ) : ℝ)) by ring]
    rw [← Finset.mul_sum] at hdiff_sum
    have hmul_harm := mul_le_mul_of_nonneg_left hharm_sum
      (by positivity : 0 ≤ 1572864 * (d : ℝ) * Real.log (a⁻¹) ^ 2)
    linarith
  have hprod_eq :
      ∏ k ∈ Finset.Icc J₁ (m - J₁),
          ‖1 - (chasePeakingPoly a).eval
            (Complex.exp (((2 * Real.pi * (δ₀ + (k : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I)) ^ d‖ =
        Real.exp (∑ k ∈ Finset.Icc J₁ (m - J₁), F ((k : ℝ) / (m : ℝ))) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hpos : 0 < ‖1 - (chasePeakingPoly a).eval
        (Complex.exp (((2 * Real.pi * (δ₀ + (k : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I)) ^ d‖ :=
      ha.1.trans_le (norm_one_sub_eval_chasePeakingPoly_pow_ge ha1 hd
        (by rw [Complex.norm_exp_ofReal_mul_I]))
    exact (Real.exp_log hpos).symm
  rw [hprod_eq]
  exact Real.exp_le_exp.mpr hsum_F

end PaperLib.Polynomial
