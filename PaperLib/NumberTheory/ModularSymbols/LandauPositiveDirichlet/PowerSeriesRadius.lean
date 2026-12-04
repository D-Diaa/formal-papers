module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.Positivity
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.Positivity
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import TauCeti.NumberTheory.LSeries.Landau
public import TauCeti.NumberTheory.LSeries.Positivity
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Nonnegative Power Series, Pringsheim's Theorem, and Dirichlet-Taylor Radius

This module develops the classical analytic machinery connecting Taylor series with nonnegative
coefficients, real-boundary singularities, and the abscissa of convergence of positive Dirichlet
series along the real axis:

1. **Majorization and real-ray monotonicity**: for nonnegative coefficients `c : ℕ → ℝ` (`0 ≤ c n`),
   complex partial sums and convergent infinite power series around `x₀` are majorized in norm by
   their real-ray values `∑ c n ‖z - x₀‖ ^ n`, attaining their closed-disk maximum at `x₀ + r`.
   Disk-holomorphic functions with nonnegative iterated derivatives grow monotonically along
   `[x₀, x₀ + r)`, while functions with Dirichlet-type alternating derivatives
   `0 ≤ (-1) ^ n * iteratedDeriv n F x₀` grow monotonically leftward along `(x₀ - r, x₀]`.
2. **Pringsheim's real-singularity theorem**: we define local analytic continuation across a disk
   boundary point (`HasAnalyticContinuationAcross`), construct unconditional analytic continuations
   for entire functions and for the geometric series across non-one boundary points such as `i`,
   and prove that a nonnegative power series of exact finite convergence radius `r > 0` admits no
   analytic continuation across its positive real boundary point `x₀ + r`. The proof patches a
   putative continuation onto a concentric sub-disk centered at `x₀ + r / 2` of radius
   `r / 2 + δ'` and applies Tonelli's theorem in `ℝ≥0∞` to rearrange the binomial re-expansion.
3. **Dirichlet-Taylor Tonelli rearrangement**: for `a : ℕ → ℂ` with `0 ≤ a` (in `ComplexOrder`),
   real center `c > abscissaOfAbsConv a`, and real `x ≤ c`, we prove the exact `ℝ≥0∞` Tonelli
   identity equating the Taylor series of `LSeries a` in powers of `c - x` with the Dirichlet
   series at `x`, deduce the iff characterization of summability and equality of sums, and prove
   that when `abscissaOfAbsConv a = σ`, the Taylor series at `c` has exact real convergence barrier
   at `x = σ` (radius `c - σ`).
4. **Concrete witnesses and sharpness**: we instantiate the theory on the geometric series
   `(1 - z)⁻¹` at `z = 1`, on `LSeries 1` (`riemannZeta`) at `c = 2` with pole barrier `σ = 1`,
   and on the alternating geometric series `∑ (-z) ^ n = (1 + z)⁻¹`, which has radius `1` yet
   continues analytically across `z = 1`, demonstrating that `0 ≤ c n` is indispensable.

## References

* E. Landau, *Über einen Satz von Tschebyschef*, Math. Ann. **61** (1905), 527–550.
* E. C. Titchmarsh, *The Theory of Functions*, 2nd ed., Oxford University Press, 1939, §7.21, §9.2.
* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, Cambridge University
  Press, 1995, Chapter II.1, Theorem 10.
-/

@[expose] public section

namespace ModularSymbols.LandauDirichlet.PowerSeries

open Complex Filter Finset Metric
open scoped ComplexOrder ENNReal NNReal Topology

/-! ### 1. Nonnegative Power Series Majorization and Real-Ray Monotonicity -/

/-- Triangle-inequality majorization for finite partial sums of a power series with nonnegative
real coefficients around an arbitrary complex center `z₀`. -/
theorem norm_sum_range_le_of_nonneg {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) (z₀ z : ℂ) (N : ℕ) :
    ‖∑ n ∈ range N, (c n : ℂ) * (z - z₀) ^ n‖ ≤ ∑ n ∈ range N, c n * ‖z - z₀‖ ^ n := by
  refine (norm_sum_le (range N) _).trans (le_of_eq ?_)
  refine sum_congr rfl fun n _ ↦ ?_
  rw [norm_mul, Complex.norm_of_nonneg (hc n), norm_pow]

/-- Triangle-inequality majorization for finite partial sums of a power series with nonnegative
real coefficients around a real center `x₀`. -/
theorem norm_sum_range_real_center_le {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) (x₀ : ℝ) (z : ℂ) (N : ℕ) :
    ‖∑ n ∈ range N, (c n : ℂ) * (z - (x₀ : ℂ)) ^ n‖ ≤
      ∑ n ∈ range N, c n * ‖z - (x₀ : ℂ)‖ ^ n :=
  norm_sum_range_le_of_nonneg hc (x₀ : ℂ) z N

/-- Comparison summability of the radial majorant `n ↦ c n * ‖z - x₀‖ ^ n` on the closed disk
`‖z - x₀‖ ≤ r` whenever `n ↦ c n * r ^ n` is summable. -/
theorem summable_radial_of_summable_radius {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) {x₀ r : ℝ} {z : ℂ}
    (hsum : Summable (fun n : ℕ ↦ c n * r ^ n)) (hz : ‖z - (x₀ : ℂ)‖ ≤ r) :
    Summable (fun n : ℕ ↦ c n * ‖z - (x₀ : ℂ)‖ ^ n) := by
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hsum
  · exact mul_nonneg (hc n) (pow_nonneg (norm_nonneg _) n)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz n) (hc n)

/-- Absolute summability of the complex power series `n ↦ (c n : ℂ) * (z - x₀) ^ n` on the closed
disk `‖z - x₀‖ ≤ r` whenever `0 ≤ c n` and `n ↦ c n * r ^ n` is summable. -/
theorem summable_powerSeries_of_summable_radius {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) {x₀ r : ℝ}
    {z : ℂ} (hsum : Summable (fun n : ℕ ↦ c n * r ^ n)) (hz : ‖z - (x₀ : ℂ)‖ ≤ r) :
    Summable (fun n : ℕ ↦ (c n : ℂ) * (z - (x₀ : ℂ)) ^ n) := by
  refine Summable.of_norm_bounded (summable_radial_of_summable_radius hc hsum hz) fun n ↦ ?_
  rw [norm_mul, Complex.norm_of_nonneg (hc n), norm_pow]

/-- Infinite `tsum` triangle majorization: for nonnegative `c : ℕ → ℝ`, `‖∑' n, c n (z - x₀)^n‖`
is bounded by `∑' n, c n ‖z - x₀‖^n` throughout the closed disk `‖z - x₀‖ ≤ r`. -/
theorem norm_tsum_le_tsum_norm_of_nonneg {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) {x₀ r : ℝ} {z : ℂ}
    (hsum : Summable (fun n : ℕ ↦ c n * r ^ n)) (hz : ‖z - (x₀ : ℂ)‖ ≤ r) :
    ‖∑' n : ℕ, (c n : ℂ) * (z - (x₀ : ℂ)) ^ n‖ ≤ ∑' n : ℕ, c n * ‖z - (x₀ : ℂ)‖ ^ n := by
  have hrad := summable_radial_of_summable_radius hc hsum hz
  have hcplx := summable_powerSeries_of_summable_radius hc hsum hz
  refine (norm_tsum_le_tsum_norm hcplx.norm).trans (le_of_eq ?_)
  refine tsum_congr fun n ↦ ?_
  rw [norm_mul, Complex.norm_of_nonneg (hc n), norm_pow]

/-- Closed-disk maximum modulus attainment at the positive real boundary point `x₀ + r`: for
`0 ≤ c n` and `‖z - x₀‖ ≤ r`, the power series is bounded in norm by its real value at `x₀ + r`. -/
theorem norm_tsum_le_real_boundary_of_nonneg {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) {x₀ r : ℝ} {z : ℂ}
    (hsum : Summable (fun n : ℕ ↦ c n * r ^ n)) (hz : ‖z - (x₀ : ℂ)‖ ≤ r) :
    ‖∑' n : ℕ, (c n : ℂ) * (z - (x₀ : ℂ)) ^ n‖ ≤
      (∑' n : ℕ, (c n : ℂ) * (((x₀ + r : ℝ) : ℂ) - (x₀ : ℂ)) ^ n).re := by
  have hrad := summable_radial_of_summable_radius hc hsum hz
  have hstep : ∑' n : ℕ, c n * ‖z - (x₀ : ℂ)‖ ^ n ≤ ∑' n : ℕ, c n * r ^ n := by
    refine hrad.tsum_le_tsum (fun n ↦ ?_) hsum
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz n) (hc n)
  have hval : (∑' n : ℕ, (c n : ℂ) * (((x₀ + r : ℝ) : ℂ) - (x₀ : ℂ)) ^ n).re =
      ∑' n : ℕ, c n * r ^ n := by
    have hterm : (fun n : ℕ ↦ (c n : ℂ) * (((x₀ + r : ℝ) : ℂ) - (x₀ : ℂ)) ^ n) =
        fun n : ℕ ↦ ((c n * r ^ n : ℝ) : ℂ) := by
      funext n
      push_cast
      ring
    rw [hterm, ← Complex.ofReal_tsum, Complex.ofReal_re]
  have hmaj := norm_tsum_le_tsum_norm_of_nonneg hc hsum hz
  linarith

/-- Disk-local form of `Differentiable.apply_le_of_iteratedDeriv_nonneg`: if `F` is holomorphic on
`Metric.ball c r` and all positive-order iterated derivatives at `c` are nonnegative in
`ComplexOrder`, then `F c ≤ F z` for every `z ∈ Metric.ball c r` with `c ≤ z`. -/
theorem apply_le_of_iteratedDeriv_nonneg_on_ball {F : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ F (Metric.ball c r))
    (hderiv : ∀ n : ℕ, n ≠ 0 → 0 ≤ iteratedDeriv n F c) {z : ℂ}
    (hcz : c ≤ z) (hz : z ∈ Metric.ball c r) :
    F c ≤ F z := by
  have hsub : DifferentiableOn ℂ (fun w ↦ F w - F c) (Metric.ball c r) :=
    hf.sub (differentiableOn_const (F c))
  have hiter : ∀ n : ℕ, 0 ≤ iteratedDeriv n (fun w ↦ F w - F c) c := by
    intro n
    cases n with
    | zero =>
      simp
    | succ m =>
      have hm : m + 1 ≠ 0 := Nat.succ_ne_zero m
      have h1 := hderiv (m + 1) hm
      rw [iteratedDeriv_succ'] at h1 ⊢
      have hd : deriv (fun w ↦ F w - F c) = deriv F :=
        funext fun x ↦ deriv_sub_const (f := F) (x := x) (F c)
      rwa [hd]
  exact sub_nonneg.mp (hsub.nonneg_of_iteratedDeriv_nonneg hiter hcz hz)

/-- Two-point real-ray monotonicity along `[x₀, x₀ + r)` for functions holomorphic on
`Metric.ball x₀ r` whose positive-order iterated derivatives at `x₀` are nonnegative real. -/
theorem monotoneOn_Ico_of_iteratedDeriv_nonneg {F : ℂ → ℂ} {x₀ r : ℝ}
    (hf : DifferentiableOn ℂ F (Metric.ball (x₀ : ℂ) r))
    (hderiv : ∀ n : ℕ, n ≠ 0 → 0 ≤ iteratedDeriv n F (x₀ : ℂ))
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Set.Ico x₀ (x₀ + r)) (hx₂ : x₂ ∈ Set.Ico x₀ (x₀ + r))
    (hle : x₁ ≤ x₂) :
    F (x₁ : ℂ) ≤ F (x₂ : ℂ) := by
  have hball₁ : (x₁ : ℂ) ∈ Metric.ball (x₀ : ℂ) r := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hx₁.1)]
    linarith [hx₁.2]
  have hball₂ : (x₂ : ℂ) ∈ Metric.ball (x₀ : ℂ) r := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hx₂.1)]
    linarith [hx₂.2]
  have ht₁ := Complex.hasSum_taylorSeries_on_ball hf hball₁
  have ht₂ := Complex.hasSum_taylorSeries_on_ball hf hball₂
  have hdiff := ht₂.sub ht₁
  rw [← sub_nonneg]
  refine hdiff.nonneg fun n ↦ ?_
  cases n with
  | zero =>
    simp
  | succ m =>
    have hm : 0 ≤ iteratedDeriv (m + 1) F (x₀ : ℂ) := hderiv (m + 1) (Nat.succ_ne_zero m)
    set dm : ℝ := (iteratedDeriv (m + 1) F (x₀ : ℂ)).re
    have hm_eq : iteratedDeriv (m + 1) F (x₀ : ℂ) = (dm : ℂ) :=
      Complex.eq_re_of_ofReal_le (Complex.ofReal_zero.symm ▸ hm)
    have hm_re : 0 ≤ dm := by
      simpa [dm] using (Complex.le_def.mp hm).1
    have hpow : (x₁ - x₀) ^ (m + 1) ≤ (x₂ - x₀) ^ (m + 1) :=
      pow_le_pow_left₀ (sub_nonneg.mpr hx₁.1) (by linarith) (m + 1)
    have hterm :
        (((m + 1).factorial : ℂ)⁻¹ • ((x₂ : ℂ) - (x₀ : ℂ)) ^ (m + 1) •
            iteratedDeriv (m + 1) F (x₀ : ℂ)) -
          (((m + 1).factorial : ℂ)⁻¹ • ((x₁ : ℂ) - (x₀ : ℂ)) ^ (m + 1) •
            iteratedDeriv (m + 1) F (x₀ : ℂ)) =
        ((((m + 1).factorial : ℝ)⁻¹ *
          ((x₂ - x₀) ^ (m + 1) - (x₁ - x₀) ^ (m + 1)) * dm : ℝ) : ℂ) := by
      rw [hm_eq, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      push_cast
      ring
    rw [hterm, Complex.zero_le_real]
    exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hpow)) hm_re

/-- Disk-local leftward growth for holomorphic functions with Dirichlet-type alternating iterated
derivatives `0 ≤ (-1) ^ n * iteratedDeriv n F c`: for `z ∈ Metric.ball c r` with `z ≤ c`, we have
`F c ≤ F z`. -/
theorem apply_le_of_iteratedDeriv_alternating_on_ball {F : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ F (Metric.ball c r))
    (hderiv : ∀ n : ℕ, n ≠ 0 → 0 ≤ (-1 : ℂ) ^ n * iteratedDeriv n F c) {z : ℂ}
    (hzc : z ≤ c) (hz : z ∈ Metric.ball c r) :
    F c ≤ F z := by
  have hf_neg : DifferentiableOn ℂ (fun w ↦ F (-w)) (Metric.ball (-c) r) := by
    refine hf.comp differentiable_neg.differentiableOn fun w hw ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
    have hnorm : ‖-w - c‖ = ‖w - -c‖ := by
      rw [← norm_neg]
      congr 1
      ring
    rwa [hnorm]
  have hd_neg : ∀ n : ℕ, n ≠ 0 → 0 ≤ iteratedDeriv n (fun w ↦ F (-w)) (-c) := by
    intro n hn
    simpa [iteratedDeriv_comp_neg, smul_eq_mul] using hderiv n hn
  have hz_neg : -z ∈ Metric.ball (-c) r := by
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    have hnorm : ‖-z - -c‖ = ‖z - c‖ := by
      rw [← norm_neg]
      congr 1
      ring
    rwa [hnorm]
  simpa using apply_le_of_iteratedDeriv_nonneg_on_ball hf_neg hd_neg
    (neg_le_neg_iff.mpr hzc) hz_neg

/-- Leftward real-ray monotonicity along `(x₀ - r, x₀]` for functions holomorphic on
`Metric.ball x₀ r` with Dirichlet-type alternating derivatives
`0 ≤ (-1) ^ n * iteratedDeriv n F x₀`: if `x₀ - r < x₁ ≤ x₂ ≤ x₀`, then `F x₂ ≤ F x₁`. -/
theorem antitoneOn_Ioc_of_iteratedDeriv_alternating {F : ℂ → ℂ} {x₀ r : ℝ}
    (hf : DifferentiableOn ℂ F (Metric.ball (x₀ : ℂ) r))
    (hderiv : ∀ n : ℕ, n ≠ 0 → 0 ≤ (-1 : ℂ) ^ n * iteratedDeriv n F (x₀ : ℂ))
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Set.Ioc (x₀ - r) x₀) (hx₂ : x₂ ∈ Set.Ioc (x₀ - r) x₀)
    (hle : x₁ ≤ x₂) :
    F (x₂ : ℂ) ≤ F (x₁ : ℂ) := by
  have hf_neg : DifferentiableOn ℂ (fun w ↦ F (-w)) (Metric.ball ((-x₀ : ℝ) : ℂ) r) := by
    refine hf.comp differentiable_neg.differentiableOn fun w hw ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
    have hnorm : ‖-w - (x₀ : ℂ)‖ = ‖w - ((-x₀ : ℝ) : ℂ)‖ := by
      push_cast
      rw [← norm_neg]
      congr 1
      ring
    rwa [hnorm]
  have hd_neg : ∀ n : ℕ, n ≠ 0 → 0 ≤ iteratedDeriv n (fun w ↦ F (-w)) ((-x₀ : ℝ) : ℂ) := by
    intro n hn
    simpa [iteratedDeriv_comp_neg, smul_eq_mul] using hderiv n hn
  have hI₁ : -x₂ ∈ Set.Ico (-x₀) (-x₀ + r) := ⟨by linarith [hx₂.2], by linarith [hx₁.1]⟩
  have hI₂ : -x₁ ∈ Set.Ico (-x₀) (-x₀ + r) := ⟨by linarith [hx₁.2], by linarith [hx₁.1]⟩
  simpa using monotoneOn_Ico_of_iteratedDeriv_nonneg hf_neg hd_neg hI₁ hI₂ (by linarith)

/-! ### 2. Termwise Derivatives and Pringsheim's Real-Singularity Theorem -/

private def powerDerivTerm (c : ℕ → ℝ) (x₀ : ℂ) (k n : ℕ) (w : ℂ) : ℂ :=
  (c n : ℂ) * (n.descFactorial k : ℂ) * (w - x₀) ^ (n - k)

private lemma hasDerivAt_powerDerivTerm (c : ℕ → ℝ) (x₀ : ℂ) (k n : ℕ) (w : ℂ) :
    HasDerivAt (powerDerivTerm c x₀ k n) (powerDerivTerm c x₀ (k + 1) n w) w := by
  unfold powerDerivTerm
  rcases le_or_gt n k with hnk | hkn
  · have hsub : n - k = 0 := Nat.sub_eq_zero_of_le hnk
    have hlt : n < k + 1 := Nat.lt_succ_of_le hnk
    have hdesc : n.descFactorial (k + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
    simpa [hsub, hdesc] using hasDerivAt_const w ((c n : ℂ) * (n.descFactorial k : ℂ))
  · have hsub_eq : n - k - 1 = n - (k + 1) := Nat.sub_sub n k 1
    have hpow : HasDerivAt (fun z : ℂ ↦ (z - x₀) ^ (n - k))
        (((n - k : ℕ) : ℂ) * (w - x₀) ^ (n - (k + 1))) w := by
      have hd : HasDerivAt (fun z : ℂ ↦ (z - x₀) ^ (n - k))
          (((n - k : ℕ) : ℂ) * (w - x₀) ^ (n - k - 1) * 1) w :=
        HasDerivAt.pow (hasDerivAt_id w |>.sub_const x₀) (n - k)
      simpa [hsub_eq] using hd
    have hmul := hpow.const_mul ((c n : ℂ) * (n.descFactorial k : ℂ))
    refine hmul.congr_deriv ?_
    rw [Nat.descFactorial_succ, Nat.cast_mul]
    ring

private lemma summable_powerDeriv_majorant {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) {r : ℝ}
    (hconv : ∀ ρ : ℝ, 0 ≤ ρ → ρ < r → Summable (fun n : ℕ ↦ c n * ρ ^ n))
    (k : ℕ) {ρ' : ℝ} (hρ'₀ : 0 < ρ') (hρ'r : ρ' < r) :
    Summable (fun n : ℕ ↦ c n * (n.descFactorial k : ℝ) * ρ' ^ (n - k)) := by
  set ρ : ℝ := (ρ' + r) / 2
  have hρ₀ : 0 ≤ ρ := by
    dsimp [ρ]
    linarith
  have hρ'ρ : ρ' < ρ := by
    dsimp [ρ]
    linarith
  have hρr : ρ < r := by
    dsimp [ρ]
    linarith
  have ho : (fun n : ℕ ↦ (n : ℝ) ^ k * ρ' ^ n) =o[atTop] fun n : ℕ ↦ ρ ^ n := by
    refine isLittleO_pow_const_mul_const_pow_const_pow_of_norm_lt k ?_
    rwa [Real.norm_of_nonneg hρ'₀.le]
  have hev : ∀ᶠ n : ℕ in atTop, c n * ((n : ℝ) ^ k * ρ' ^ n) ≤ c n * ρ ^ n := by
    filter_upwards [ho.def zero_lt_one] with n hn
    rw [one_mul, Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) k)
      (pow_nonneg hρ'₀.le n)), Real.norm_of_nonneg (pow_nonneg hρ₀ n)] at hn
    exact mul_le_mul_of_nonneg_left hn (hc n)
  have hsum_nk : Summable (fun n : ℕ ↦ c n * ((n : ℝ) ^ k * ρ' ^ n)) := by
    refine Summable.of_norm_bounded_eventually_nat (hconv ρ hρ₀ hρr) ?_
    filter_upwards [hev] with n hn
    rw [Real.norm_of_nonneg (mul_nonneg (hc n)
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) k) (pow_nonneg hρ'₀.le n)))]
    exact hn
  have hsum_scaled : Summable (fun n : ℕ ↦ (ρ' ^ k)⁻¹ * (c n * ((n : ℝ) ^ k * ρ' ^ n))) :=
    hsum_nk.mul_left (ρ' ^ k)⁻¹
  refine Summable.of_norm_bounded_eventually_nat hsum_scaled ?_
  filter_upwards [eventually_ge_atTop k] with n hkn
  have hnn : 0 ≤ c n * (n.descFactorial k : ℝ) * ρ' ^ (n - k) :=
    mul_nonneg (mul_nonneg (hc n) (Nat.cast_nonneg _)) (pow_nonneg hρ'₀.le _)
  rw [Real.norm_of_nonneg hnn]
  have hdesc : (n.descFactorial k : ℝ) ≤ (n : ℝ) ^ k := by
    exact_mod_cast Nat.descFactorial_le_pow n k
  have hpow_eq : (ρ' ^ k)⁻¹ * ρ' ^ n = ρ' ^ (n - k) := by
    have hsplit : ρ' ^ (n - k) * ρ' ^ k = ρ' ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hkn]
    rw [← hsplit, mul_comm (ρ' ^ (n - k)), inv_mul_cancel_left₀ (pow_ne_zero k hρ'₀.ne')]
  calc
    c n * (n.descFactorial k : ℝ) * ρ' ^ (n - k)
        ≤ c n * (n : ℝ) ^ k * ρ' ^ (n - k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdesc (hc n)) (pow_nonneg hρ'₀.le _)
    _ = (ρ' ^ k)⁻¹ * (c n * ((n : ℝ) ^ k * ρ' ^ n)) := by
      rw [← hpow_eq]
      ring

private lemma norm_powerDerivTerm_le {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) (x₀ : ℂ) (j n : ℕ)
    {ρ' : ℝ} {w : ℂ} (hw : w ∈ Metric.ball x₀ ρ') :
    ‖powerDerivTerm c x₀ j n w‖ ≤ c n * (n.descFactorial j : ℝ) * ρ' ^ (n - j) := by
  have hw_le : ‖w - x₀‖ ≤ ρ' := le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
  unfold powerDerivTerm
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg (hc n), Complex.norm_natCast, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw_le _)
    (mul_nonneg (hc n) (Nat.cast_nonneg _))

private lemma differentiableOn_and_hasSum_iteratedDeriv_aux {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n)
    {x₀ r : ℝ} (hconv : ∀ ρ : ℝ, 0 ≤ ρ → ρ < r → Summable (fun n : ℕ ↦ c n * ρ ^ n)) :
    ∀ k : ℕ,
      DifferentiableOn ℂ (fun z : ℂ ↦ ∑' n : ℕ, powerDerivTerm c (x₀ : ℂ) k n z)
        (Metric.ball (x₀ : ℂ) r) ∧
      (∀ z ∈ Metric.ball (x₀ : ℂ) r,
        iteratedDeriv k (fun w : ℂ ↦ ∑' n : ℕ, (c n : ℂ) * (w - (x₀ : ℂ)) ^ n) z =
          ∑' n : ℕ, powerDerivTerm c (x₀ : ℂ) k n z) ∧
      (∀ z ∈ Metric.ball (x₀ : ℂ) r,
        Summable (fun n : ℕ ↦ powerDerivTerm c (x₀ : ℂ) k n z)) := by
  have hsubball : ∀ z ∈ Metric.ball (x₀ : ℂ) r,
      ∃ ρ' : ℝ, 0 < ρ' ∧ ρ' < r ∧ z ∈ Metric.ball (x₀ : ℂ) ρ' := by
    intro z hz
    have hzr : ‖z - (x₀ : ℂ)‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hnn : 0 ≤ ‖z - (x₀ : ℂ)‖ := norm_nonneg _
    refine ⟨(‖z - (x₀ : ℂ)‖ + r) / 2, by linarith, by linarith, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    linarith
  have hdiff_ball : ∀ j : ℕ,
      DifferentiableOn ℂ (fun z : ℂ ↦ ∑' n : ℕ, powerDerivTerm c (x₀ : ℂ) j n z)
        (Metric.ball (x₀ : ℂ) r) := by
    intro j z hz
    obtain ⟨ρ', hρ'₀, hρ'r, hzρ'⟩ := hsubball z hz
    have hU : DifferentiableOn ℂ (fun w : ℂ ↦ ∑' n : ℕ, powerDerivTerm c (x₀ : ℂ) j n w)
        (Metric.ball (x₀ : ℂ) ρ') :=
      Complex.differentiableOn_tsum_of_summable_norm
        (summable_powerDeriv_majorant hc hconv j hρ'₀ hρ'r)
        (fun n w _ ↦ (hasDerivAt_powerDerivTerm c (x₀ : ℂ) j n w).differentiableAt
          |>.differentiableWithinAt)
        isOpen_ball (fun n _ hw ↦ norm_powerDerivTerm_le hc (x₀ : ℂ) j n hw)
    exact (hU.differentiableAt (isOpen_ball.mem_nhds hzρ')).differentiableWithinAt
  have hsum_ball : ∀ j : ℕ, ∀ z ∈ Metric.ball (x₀ : ℂ) r,
      Summable (fun n : ℕ ↦ powerDerivTerm c (x₀ : ℂ) j n z) := by
    intro j z hz
    obtain ⟨ρ', hρ'₀, hρ'r, hzρ'⟩ := hsubball z hz
    exact Summable.of_norm_bounded (summable_powerDeriv_majorant hc hconv j hρ'₀ hρ'r)
      fun n ↦ norm_powerDerivTerm_le hc (x₀ : ℂ) j n hzρ'
  intro k
  refine ⟨hdiff_ball k, ?_, hsum_ball k⟩
  induction k with
  | zero =>
    intro z _
    simp [powerDerivTerm]
  | succ m ih =>
    have heqOn : Set.EqOn
        (iteratedDeriv m (fun w : ℂ ↦ ∑' n : ℕ, (c n : ℂ) * (w - (x₀ : ℂ)) ^ n))
        (fun w : ℂ ↦ ∑' n : ℕ, powerDerivTerm c (x₀ : ℂ) m n w)
        (Metric.ball (x₀ : ℂ) r) := fun w hw ↦ ih w hw
    intro z hz
    obtain ⟨ρ', hρ'₀, hρ'r, hzρ'⟩ := hsubball z hz
    have hd_tsum := Complex.hasSum_deriv_of_summable_norm
      (summable_powerDeriv_majorant hc hconv m hρ'₀ hρ'r)
      (F := fun n w ↦ powerDerivTerm c (x₀ : ℂ) m n w)
      (fun n w _ ↦ (hasDerivAt_powerDerivTerm c (x₀ : ℂ) m n w).differentiableAt
        |>.differentiableWithinAt)
      isOpen_ball (fun n _ hw ↦ norm_powerDerivTerm_le hc (x₀ : ℂ) m n hw) hzρ'
    have hd_congr : deriv (fun w : ℂ ↦ ∑' n : ℕ, powerDerivTerm c (x₀ : ℂ) m n w) z =
        ∑' n : ℕ, powerDerivTerm c (x₀ : ℂ) (m + 1) n z := by
      refine (hd_tsum.congr_fun fun n ↦ ?_).tsum_eq.symm
      exact (hasDerivAt_powerDerivTerm c (x₀ : ℂ) m n z).deriv.symm
    have hev : iteratedDeriv m (fun w : ℂ ↦ ∑' n : ℕ, (c n : ℂ) * (w - (x₀ : ℂ)) ^ n)
        =ᶠ[𝓝 z] (fun w : ℂ ↦ ∑' n : ℕ, powerDerivTerm c (x₀ : ℂ) m n w) :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) heqOn
    rw [iteratedDeriv_succ, hev.deriv_eq, hd_congr]

/-- A power series `∑' n, (c n : ℂ) * (z - x₀) ^ n` with nonnegative coefficients `0 ≤ c n` that
converges for all `0 ≤ ρ < r` is complex differentiable on the open disk `Metric.ball x₀ r`. -/
theorem differentiableOn_powerSeries_ball {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) (x₀ : ℝ) {r : ℝ}
    (hconv : ∀ ρ : ℝ, 0 ≤ ρ → ρ < r → Summable (fun n : ℕ ↦ c n * ρ ^ n)) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∑' n : ℕ, (c n : ℂ) * (z - (x₀ : ℂ)) ^ n)
      (Metric.ball (x₀ : ℂ) r) := by
  simpa [powerDerivTerm] using (differentiableOn_and_hasSum_iteratedDeriv_aux hc hconv 0).1

/-- Shifted binomial-coefficient representation of the `k`-th Taylor coefficient of a nonnegative
power series re-expanded at a real point `x₀ + y` (`0 ≤ y < r`): free of `ℕ`-subtraction, indexed
by `m ↦ c (m + k) * Nat.choose (m + k) k * y ^ m`. -/
theorem hasSum_choose_taylorCoeff_on_real_ray {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) (x₀ : ℝ) {r y : ℝ}
    (hconv : ∀ ρ : ℝ, 0 ≤ ρ → ρ < r → Summable (fun n : ℕ ↦ c n * ρ ^ n))
    (hy₀ : 0 ≤ y) (hyr : y < r) (k : ℕ) :
    HasSum (fun m : ℕ ↦ c (m + k) * (Nat.choose (m + k) k : ℝ) * y ^ m)
      ((k.factorial : ℝ)⁻¹ *
        (iteratedDeriv k (fun z : ℂ ↦ ∑' n : ℕ, (c n : ℂ) * (z - (x₀ : ℂ)) ^ n)
          ((x₀ + y : ℝ) : ℂ)).re) := by
  have hyball : ((x₀ + y : ℝ) : ℂ) ∈ Metric.ball (x₀ : ℂ) r := by
    rw [Metric.mem_ball, Complex.dist_eq]
    have hsub : ((x₀ + y : ℝ) : ℂ) - (x₀ : ℂ) = (y : ℂ) := by
      push_cast
      ring
    rw [hsub, Complex.norm_real, Real.norm_of_nonneg hy₀]
    exact hyr
  obtain ⟨_, hiter, hsum⟩ := differentiableOn_and_hasSum_iteratedDeriv_aux hc hconv k
  have hhas : HasSum (fun n : ℕ ↦ powerDerivTerm c (x₀ : ℂ) k n ((x₀ + y : ℝ) : ℂ))
      (iteratedDeriv k (fun z : ℂ ↦ ∑' n : ℕ, (c n : ℂ) * (z - (x₀ : ℂ)) ^ n)
        ((x₀ + y : ℝ) : ℂ)) := by
    rw [hiter _ hyball]
    exact (hsum _ hyball).hasSum
  have hre := (Complex.hasSum_re hhas).mul_left (k.factorial : ℝ)⁻¹
  have hzero_sum : ∑ i ∈ Finset.range k,
      (k.factorial : ℝ)⁻¹ * (powerDerivTerm c (x₀ : ℂ) k i ((x₀ + y : ℝ) : ℂ)).re = 0 := by
    refine sum_eq_zero fun i hi ↦ ?_
    have hik : i < k := Finset.mem_range.mp hi
    have hdesc : i.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hik
    simp [powerDerivTerm, hdesc]
  have hshift := (hasSum_nat_add_iff' k).mpr hre
  rw [hzero_sum, sub_zero] at hshift
  refine hshift.congr_fun fun m ↦ ?_
  unfold powerDerivTerm
  have hsub : ((x₀ + y : ℝ) : ℂ) - (x₀ : ℂ) = (y : ℂ) := by
    push_cast
    ring
  have hcast_term : (c (m + k) : ℂ) * ((m + k).descFactorial k : ℂ) *
      (((x₀ + y : ℝ) : ℂ) - (x₀ : ℂ)) ^ (m + k - k) =
      ((c (m + k) * ((m + k).descFactorial k : ℝ) * y ^ m : ℝ) : ℂ) := by
    rw [hsub, Nat.add_sub_cancel]
    push_cast
    ring
  rw [hcast_term, Complex.ofReal_re, Nat.descFactorial_eq_factorial_mul_choose]
  have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  push_cast
  field_simp [hfac_ne]

/-- All iterated derivatives of a nonnegative power series are nonnegative along `[x₀, x₀ + r)` in
`ComplexOrder`. -/
theorem iteratedDeriv_powerSeries_nonneg_on_real_ray {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) (x₀ : ℝ)
    {r y : ℝ} (hconv : ∀ ρ : ℝ, 0 ≤ ρ → ρ < r → Summable (fun n : ℕ ↦ c n * ρ ^ n))
    (hy₀ : 0 ≤ y) (hyr : y < r) (k : ℕ) :
    0 ≤ iteratedDeriv k (fun z : ℂ ↦ ∑' n : ℕ, (c n : ℂ) * (z - (x₀ : ℂ)) ^ n)
      ((x₀ + y : ℝ) : ℂ) := by
  have hyball : ((x₀ + y : ℝ) : ℂ) ∈ Metric.ball (x₀ : ℂ) r := by
    rw [Metric.mem_ball, Complex.dist_eq]
    have hsub : ((x₀ + y : ℝ) : ℂ) - (x₀ : ℂ) = (y : ℂ) := by
      push_cast
      ring
    rw [hsub, Complex.norm_real, Real.norm_of_nonneg hy₀]
    exact hyr
  obtain ⟨_, hiter, _⟩ := differentiableOn_and_hasSum_iteratedDeriv_aux hc hconv k
  rw [hiter _ hyball]
  refine tsum_nonneg fun n ↦ ?_
  unfold powerDerivTerm
  have hsub : ((x₀ + y : ℝ) : ℂ) - (x₀ : ℂ) = (y : ℂ) := by
    push_cast
    ring
  have hcast : (c n : ℂ) * (n.descFactorial k : ℂ) *
      (((x₀ + y : ℝ) : ℂ) - (x₀ : ℂ)) ^ (n - k) =
      ((c n * (n.descFactorial k : ℝ) * y ^ (n - k) : ℝ) : ℂ) := by
    rw [hsub]
    push_cast
    ring
  rw [hcast, Complex.zero_le_real]
  exact mul_nonneg (mul_nonneg (hc n) (Nat.cast_nonneg _)) (pow_nonneg hy₀ _)

/-- `HasAnalyticContinuationAcross F x₀ r w` asserts that `F` admits a complex-differentiable
germ `G` on an open disk `Metric.ball w δ` (`δ > 0`) around `w` agreeing with `F` on the overlap
`Metric.ball x₀ r ∩ Metric.ball w δ`. -/
def HasAnalyticContinuationAcross (F : ℂ → ℂ) (x₀ : ℂ) (r : ℝ) (w : ℂ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ G : ℂ → ℂ,
    DifferentiableOn ℂ G (Metric.ball w δ) ∧
      Set.EqOn G F (Metric.ball x₀ r ∩ Metric.ball w δ)

/-- Unfolded characterization of `HasAnalyticContinuationAcross`. -/
theorem hasAnalyticContinuationAcross_def (F : ℂ → ℂ) (x₀ : ℂ) (r : ℝ) (w : ℂ) :
    HasAnalyticContinuationAcross F x₀ r w ↔
      ∃ δ : ℝ, 0 < δ ∧ ∃ G : ℂ → ℂ,
        DifferentiableOn ℂ G (Metric.ball w δ) ∧
          Set.EqOn G F (Metric.ball x₀ r ∩ Metric.ball w δ) :=
  Iff.rfl

/-- Congruence of `HasAnalyticContinuationAcross` under equality on `Metric.ball x₀ r`. -/
theorem HasAnalyticContinuationAcross.congr_on_ball {F₁ F₂ : ℂ → ℂ} {x₀ : ℂ} {r : ℝ} {w : ℂ}
    (h : HasAnalyticContinuationAcross F₁ x₀ r w)
    (heq : Set.EqOn F₁ F₂ (Metric.ball x₀ r)) :
    HasAnalyticContinuationAcross F₂ x₀ r w := by
  obtain ⟨δ, hδ, G, hGdiff, hGeq⟩ := h
  refine ⟨δ, hδ, G, hGdiff, fun z hz ↦ ?_⟩
  exact (hGeq hz).trans (heq hz.1)

/-- Every entire function admits an analytic continuation across any point `w` from any disk
`Metric.ball x₀ r`. -/
theorem HasAnalyticContinuationAcross.of_differentiable {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (x₀ : ℂ) (r : ℝ) (w : ℂ) :
    HasAnalyticContinuationAcross F x₀ r w :=
  ⟨1, zero_lt_one, F, hF.differentiableOn, fun _ _ ↦ rfl⟩

/-- Constant functions admit analytic continuation across every boundary point. -/
@[simp]
theorem hasAnalyticContinuationAcross_const (c₀ x₀ : ℂ) (r : ℝ) (w : ℂ) :
    HasAnalyticContinuationAcross (fun _ ↦ c₀) x₀ r w :=
  HasAnalyticContinuationAcross.of_differentiable (differentiable_const c₀) x₀ r w

/-- The complex exponential `Complex.exp` admits analytic continuation across every boundary point
of any disk. -/
@[simp]
theorem hasAnalyticContinuationAcross_exp (x₀ : ℂ) (r : ℝ) (w : ℂ) :
    HasAnalyticContinuationAcross Complex.exp x₀ r w :=
  HasAnalyticContinuationAcross.of_differentiable Complex.differentiable_exp x₀ r w

/-- Every complex polynomial `z ↦ P.eval z` admits analytic continuation across any boundary point
of any disk. -/
theorem hasAnalyticContinuationAcross_polynomial (P : Polynomial ℂ) (x₀ : ℂ) (r : ℝ) (w : ℂ) :
    HasAnalyticContinuationAcross (fun z ↦ P.eval z) x₀ r w :=
  HasAnalyticContinuationAcross.of_differentiable P.differentiable x₀ r w

/-- The geometric series `z ↦ ∑' n : ℕ, z ^ n` on `Metric.ball 0 1` admits analytic continuation
across every complex point `w ≠ 1`, witnessed by `(1 - z)⁻¹` on `Metric.ball w ‖1 - w‖`. -/
theorem hasAnalyticContinuationAcross_geom_of_ne_one {w : ℂ} (hw : w ≠ 1) :
    HasAnalyticContinuationAcross (fun z : ℂ ↦ ∑' n : ℕ, z ^ n) 0 1 w := by
  have hδ : 0 < ‖(1 : ℂ) - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw.symm)
  refine ⟨‖(1 : ℂ) - w‖, hδ, fun z : ℂ ↦ (1 - z)⁻¹, ?_, ?_⟩
  · intro z hz
    have hz1 : 1 - z ≠ 0 := by
      intro h0
      have hzw : z = 1 := (sub_eq_zero.mp h0).symm
      rw [hzw, Metric.mem_ball, dist_eq_norm] at hz
      exact lt_irrefl _ hz
    exact ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).inv hz1
      |>.differentiableWithinAt
  · intro z hz
    have hnorm : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz.1
    exact (tsum_geometric_of_norm_lt_one hnorm).symm

/-- Unconditional concrete witness: the geometric series `z ↦ ∑' n : ℕ, z ^ n` on the unit disk
admits analytic continuation across the imaginary boundary point `Complex.I`. -/
theorem hasAnalyticContinuationAcross_geom_I :
    HasAnalyticContinuationAcross (fun z : ℂ ↦ ∑' n : ℕ, z ^ n) 0 1 Complex.I := by
  refine hasAnalyticContinuationAcross_geom_of_ne_one ?_
  intro h
  have him := congr_arg Complex.im h
  simp at him

/-- Concentric sub-disk patching lemma for Pringsheim's theorem: if `F` is holomorphic on
`Metric.ball x₀ r` (`0 < r`) and continues analytically across `x₀ + r`, then `F` extends to a
holomorphic function `H` on a concentric sub-disk `Metric.ball (x₀ + r / 2) (r / 2 + δ')` of radius
strictly exceeding `r / 2`. -/
theorem exists_concentric_subdisk_patch {F : ℂ → ℂ} {x₀ r : ℝ} (hr : 0 < r)
    (hF : DifferentiableOn ℂ F (Metric.ball (x₀ : ℂ) r))
    (hcont : HasAnalyticContinuationAcross F (x₀ : ℂ) r ((x₀ + r : ℝ) : ℂ)) :
    ∃ δ' : ℝ, 0 < δ' ∧ ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H (Metric.ball ((x₀ + r / 2 : ℝ) : ℂ) (r / 2 + δ')) ∧
        Set.EqOn H F (Metric.ball (x₀ : ℂ) r) := by
  obtain ⟨δ, hδ, G, hG, hGF⟩ := hcont
  set a : ℝ := min (r / 2) (δ ^ 2 / (3 * r))
  have ha_pos : 0 < a := lt_min (by positivity) (by positivity)
  have ha_r : a ≤ r / 2 := min_le_left _ _
  have ha_δ : 3 * r * a ≤ δ ^ 2 := by
    have hle : a ≤ δ ^ 2 / (3 * r) := min_le_right _ _
    have h3r : 0 < 3 * r := by positivity
    linarith [(le_div_iff₀ h3r).mp hle]
  set δ' : ℝ := a / 3
  have hδ'_pos : 0 < δ' := by
    dsimp [δ']
    positivity
  have ha_eq : a = 3 * δ' := by
    dsimp [δ']
    ring
  classical
  set H : ℂ → ℂ := fun z ↦ if z ∈ Metric.ball (x₀ : ℂ) r then F z else G z
  have hHF : Set.EqOn H F (Metric.ball (x₀ : ℂ) r) := fun z hz ↦ by
    simp only [H, hz, ↓reduceIte]
  have hHG : Set.EqOn H G (Metric.ball ((x₀ + r : ℝ) : ℂ) δ) := by
    intro z hz
    by_cases hzr : z ∈ Metric.ball (x₀ : ℂ) r
    · simp only [H, hzr, ↓reduceIte]
      exact (hGF ⟨hzr, hz⟩).symm
    · simp only [H, hzr, ↓reduceIte]
  have hcover : ∀ s ∈ Metric.ball ((x₀ + r / 2 : ℝ) : ℂ) (r / 2 + δ'),
      s ∈ Metric.ball (x₀ : ℂ) r ∨ s ∈ Metric.ball ((x₀ + r : ℝ) : ℂ) δ := by
    intro s hs
    have hrad_pos : 0 < r / 2 + δ' := by positivity
    rw [Metric.mem_ball, Complex.dist_eq_re_im, Real.sqrt_lt' hrad_pos] at hs
    simp only [Complex.ofReal_re, Complex.ofReal_im, sub_zero] at hs
    set u : ℝ := s.re - (x₀ + r / 2)
    have hsu : s.re - x₀ = u + r / 2 := by
      dsimp [u]
      ring
    have hsr : s.re - (x₀ + r) = u - r / 2 := by
      dsimp [u]
      ring
    rcases le_or_gt u (r / 2 - a) with hu | hu
    · left
      rw [Metric.mem_ball, Complex.dist_eq_re_im, Real.sqrt_lt' hr]
      simp only [Complex.ofReal_re, Complex.ofReal_im, sub_zero, hsu]
      nlinarith [sq_nonneg s.im]
    · right
      rw [Metric.mem_ball, Complex.dist_eq_re_im, Real.sqrt_lt' hδ]
      simp only [Complex.ofReal_re, Complex.ofReal_im, sub_zero, hsr]
      nlinarith [sq_nonneg s.im]
  refine ⟨δ', hδ'_pos, H, fun s hs ↦ ?_, hHF⟩
  rcases hcover s hs with hs₁ | hs₂
  · have hev : H =ᶠ[𝓝 s] F := Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hs₁) hHF
    exact (hev.differentiableAt_iff.mpr
      (hF.differentiableAt (isOpen_ball.mem_nhds hs₁))).differentiableWithinAt
  · have hev : H =ᶠ[𝓝 s] G := Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hs₂) hHG
    exact (hev.differentiableAt_iff.mpr
      (hG.differentiableAt (isOpen_ball.mem_nhds hs₂))).differentiableWithinAt

private lemma ennreal_tsum_ofReal_ne_top_iff_summable {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    (∑' n : ℕ, ENNReal.ofReal (f n)) ≠ ∞ ↔ Summable f := by
  have heq : (fun n : ℕ ↦ ENNReal.ofReal (f n)) =
      fun n : ℕ ↦ (((f n).toNNReal : ℝ≥0) : ℝ≥0∞) := rfl
  rw [heq, ENNReal.tsum_coe_ne_top_iff_summable_coe]
  refine summable_congr fun n ↦ ?_
  exact Real.coe_toNNReal (f n) (hf n)

/-- **Pringsheim's Real-Singularity Theorem**: if `c : ℕ → ℝ` has nonnegative terms `0 ≤ c n` and
exact finite radius of convergence `0 < r` (converging for `0 ≤ ρ < r` and diverging at `r + ε`
for every `ε > 0`), then `F(z) = ∑' n, (c n : ℂ) * (z - x₀) ^ n` admits no analytic continuation
across the positive real boundary point `x₀ + r`. -/
theorem pringsheim_real_singularity {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) (x₀ : ℝ) {r : ℝ} (hr : 0 < r)
    (hconv : ∀ ρ : ℝ, 0 ≤ ρ → ρ < r → Summable (fun n : ℕ ↦ c n * ρ ^ n))
    (hdiv : ∀ ε : ℝ, 0 < ε → ¬ Summable (fun n : ℕ ↦ c n * (r + ε) ^ n)) :
    ¬ HasAnalyticContinuationAcross
        (fun z : ℂ ↦ ∑' n : ℕ, (c n : ℂ) * (z - (x₀ : ℂ)) ^ n)
        (x₀ : ℂ) r ((x₀ + r : ℝ) : ℂ) := by
  intro hcont
  set F : ℂ → ℂ := fun z ↦ ∑' n : ℕ, (c n : ℂ) * (z - (x₀ : ℂ)) ^ n
  have hFdiff : DifferentiableOn ℂ F (Metric.ball (x₀ : ℂ) r) :=
    differentiableOn_powerSeries_ball hc x₀ hconv
  obtain ⟨δ', hδ'_pos, H, hHdiff, hHF⟩ := exists_concentric_subdisk_patch hr hFdiff hcont
  set x₁ : ℝ := x₀ + r / 2
  set y₂ : ℝ := r / 2 + δ' / 2
  set x₂ : ℝ := x₁ + y₂
  have hy₂_pos : 0 < y₂ := by positivity
  have hx₁_ball : (x₁ : ℂ) ∈ Metric.ball (x₀ : ℂ) r := by
    rw [Metric.mem_ball, Complex.dist_eq]
    have hsub : (x₁ : ℂ) - (x₀ : ℂ) = ((r / 2 : ℝ) : ℂ) := by
      dsimp [x₁]
      push_cast
      ring
    rw [hsub, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hx₂_ball : (x₂ : ℂ) ∈ Metric.ball (x₁ : ℂ) (r / 2 + δ') := by
    rw [Metric.mem_ball, Complex.dist_eq]
    have hsub : (x₂ : ℂ) - (x₁ : ℂ) = (y₂ : ℂ) := by
      dsimp [x₂]
      push_cast
      ring
    rw [hsub, Complex.norm_real, Real.norm_of_nonneg hy₂_pos.le]
    dsimp [y₂]
    linarith
  have htaylor := Complex.hasSum_taylorSeries_on_ball hHdiff hx₂_ball
  have hiter_eq : ∀ k : ℕ, iteratedDeriv k H (x₁ : ℂ) = iteratedDeriv k F (x₁ : ℂ) :=
    fun k ↦ hHF.iteratedDeriv_of_isOpen isOpen_ball k hx₁_ball
  have hiter_nonneg : ∀ k : ℕ, 0 ≤ iteratedDeriv k F (x₁ : ℂ) :=
    fun k ↦ iteratedDeriv_powerSeries_nonneg_on_real_ray hc x₀ hconv (by positivity) (by linarith) k
  have htaylor_re : Summable (fun k : ℕ ↦
      y₂ ^ k * ((k.factorial : ℝ)⁻¹ * (iteratedDeriv k F (x₁ : ℂ)).re)) := by
    refine Complex.summable_ofReal.mp (htaylor.congr_fun fun k ↦ ?_).summable
    set dk : ℝ := (iteratedDeriv k F (x₁ : ℂ)).re
    have hiter_real : iteratedDeriv k F (x₁ : ℂ) = (dk : ℂ) :=
      Complex.eq_re_of_ofReal_le (Complex.ofReal_zero.symm ▸ hiter_nonneg k)
    have hsub : (x₂ : ℂ) - (x₁ : ℂ) = (y₂ : ℂ) := by
      dsimp [x₂]
      push_cast
      ring
    rw [hiter_eq k, hsub, smul_eq_mul, smul_eq_mul, hiter_real]
    push_cast
    ring
  set A : ℕ → ℕ → ℝ≥0∞ := fun k n ↦
    if k ≤ n then
      ENNReal.ofReal (c n * (n.choose k : ℝ) * (r / 2) ^ (n - k) * y₂ ^ k)
    else 0
  have hrow : ∀ k : ℕ, ∑' n : ℕ, A k n =
      ENNReal.ofReal (y₂ ^ k * ((k.factorial : ℝ)⁻¹ * (iteratedDeriv k F (x₁ : ℂ)).re)) := by
    intro k
    have hch := (hasSum_choose_taylorCoeff_on_real_ray hc x₀ hconv
      (y := r / 2) (by positivity) (by linarith) k).mul_left (y₂ ^ k)
    have hnn : ∀ m : ℕ, 0 ≤ y₂ ^ k * (c (m + k) * ((m + k).choose k : ℝ) * (r / 2) ^ m) :=
      fun m ↦ mul_nonneg (pow_nonneg hy₂_pos.le k)
        (mul_nonneg (mul_nonneg (hc _) (Nat.cast_nonneg _)) (pow_nonneg (by positivity) m))
    have hofReal := ENNReal.ofReal_tsum_of_nonneg hnn hch.summable
    rw [hch.tsum_eq] at hofReal
    dsimp only [F, x₁]
    rw [hofReal]
    have hshift : ∑' n : ℕ, A k n = ∑ i ∈ Finset.range k, A k i + ∑' m : ℕ, A k (m + k) := by
      have hs := (CompleteLattice.summable (f := fun m : ℕ ↦ A k (m + k))).hasSum
      exact hs.sum_range_add.tsum_eq
    have hzero : ∑ i ∈ Finset.range k, A k i = 0 := by
      refine sum_eq_zero fun i hi ↦ ?_
      have hik : ¬ k ≤ i := not_le.mpr (Finset.mem_range.mp hi)
      simp [A, hik]
    rw [hshift, hzero, zero_add]
    refine tsum_congr fun m ↦ ?_
    have hle : k ≤ m + k := Nat.le_add_left k m
    simp only [A, hle, ↓reduceIte, Nat.add_sub_cancel]
    congr 1
    ring
  have hcol : ∀ n : ℕ, ∑' k : ℕ, A k n = ENNReal.ofReal (c n * (r + δ' / 2) ^ n) := by
    intro n
    have hsupp : ∑' k : ℕ, A k n = ∑ k ∈ Finset.range (n + 1), A k n := by
      refine tsum_eq_sum fun k hk ↦ ?_
      have hgt : ¬ k ≤ n := by
        rw [Finset.mem_range, not_lt] at hk
        omega
      simp [A, hgt]
    rw [hsupp]
    have hsum_ofReal : ∑ k ∈ Finset.range (n + 1), A k n =
        ENNReal.ofReal (∑ k ∈ Finset.range (n + 1),
          c n * (n.choose k : ℝ) * (r / 2) ^ (n - k) * y₂ ^ k) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      · refine sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp [A, hkn]
      · intro k _
        exact mul_nonneg (mul_nonneg (mul_nonneg (hc n) (Nat.cast_nonneg _))
          (pow_nonneg (by positivity) _)) (pow_nonneg hy₂_pos.le k)
    rw [hsum_ofReal]
    congr 1
    have hbinom : (y₂ + r / 2) ^ n =
        ∑ k ∈ range (n + 1), y₂ ^ k * (r / 2) ^ (n - k) * (n.choose k : ℝ) :=
      add_pow y₂ (r / 2) n
    have hy₂_add : y₂ + r / 2 = r + δ' / 2 := by
      dsimp [y₂]
      ring
    rw [← hy₂_add, hbinom, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    ring
  have htonelli : ∑' n : ℕ, ENNReal.ofReal (c n * (r + δ' / 2) ^ n) =
      ∑' k : ℕ, ENNReal.ofReal
        (y₂ ^ k * ((k.factorial : ℝ)⁻¹ * (iteratedDeriv k F (x₁ : ℂ)).re)) := by
    calc
      ∑' n : ℕ, ENNReal.ofReal (c n * (r + δ' / 2) ^ n)
          = ∑' n : ℕ, ∑' k : ℕ, A k n := tsum_congr fun n ↦ (hcol n).symm
      _ = ∑' k : ℕ, ∑' n : ℕ, A k n := tsum_comm
      _ = ∑' k : ℕ, ENNReal.ofReal
            (y₂ ^ k * ((k.factorial : ℝ)⁻¹ * (iteratedDeriv k F (x₁ : ℂ)).re)) :=
          tsum_congr hrow
  have hne_top : (∑' n : ℕ, ENNReal.ofReal (c n * (r + δ' / 2) ^ n)) ≠ ∞ := by
    rw [htonelli]
    exact htaylor_re.tsum_ofReal_ne_top
  have hsum_out : Summable (fun n : ℕ ↦ c n * (r + δ' / 2) ^ n) :=
    (ennreal_tsum_ofReal_ne_top_iff_summable fun n ↦
      mul_nonneg (hc n) (pow_nonneg (by positivity) n)).mp hne_top
  exact hdiv (δ' / 2) (by positivity) hsum_out

/-- Origin-centered specialization of Pringsheim's Real-Singularity Theorem (`x₀ = 0`). -/
theorem pringsheim_real_singularity_zero {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) {r : ℝ} (hr : 0 < r)
    (hconv : ∀ ρ : ℝ, 0 ≤ ρ → ρ < r → Summable (fun n : ℕ ↦ c n * ρ ^ n))
    (hdiv : ∀ ε : ℝ, 0 < ε → ¬ Summable (fun n : ℕ ↦ c n * (r + ε) ^ n)) :
    ¬ HasAnalyticContinuationAcross
        (fun z : ℂ ↦ ∑' n : ℕ, (c n : ℂ) * z ^ n) 0 r (r : ℂ) := by
  simpa using pringsheim_real_singularity hc 0 hr hconv hdiv

/-! ### 3. Dirichlet-Taylor Tonelli Rearrangement Along the Real Axis -/

/-- Termwise exponential re-expansion of a single Dirichlet term `(LSeries.term a x n).re` around a
real center `c` in powers of `(c - x) * Real.log n` for `1 ≤ n`. -/
theorem hasSum_taylor_dirichlet_term (a : ℕ → ℂ) (c x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun k : ℕ ↦
      (c - x) ^ k / k.factorial * (Real.log n ^ k * (LSeries.term a (c : ℂ) n).re))
      ((LSeries.term a (x : ℂ) n).re) := by
  have hn_ne : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hexp : HasSum (fun k : ℕ ↦ ((c - x) * Real.log n) ^ k / k.factorial)
      (Real.exp ((c - x) * Real.log n)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ((c - x) * Real.log n)
  have hmul := hexp.mul_right ((LSeries.term a (c : ℂ) n).re)
  have hrpow : Real.exp ((c - x) * Real.log n) = (n : ℝ) ^ (c - x) := by
    rw [Real.rpow_def_of_pos hn_pos, mul_comm]
  have hsplit : (n : ℝ) ^ c = (n : ℝ) ^ x * (n : ℝ) ^ (c - x) := by
    rw [← Real.rpow_add hn_pos]
    ring_nf
  have hval : Real.exp ((c - x) * Real.log n) * (LSeries.term a (c : ℂ) n).re =
      (LSeries.term a (x : ℂ) n).re := by
    rw [TauCeti.LSeries.re_term_of_ne_zero a c hn_ne,
      TauCeti.LSeries.re_term_of_ne_zero a x hn_ne, hrpow, hsplit]
    have hnx : (n : ℝ) ^ x ≠ 0 := (Real.rpow_pos_of_pos hn_pos x).ne'
    have hncx : (n : ℝ) ^ (c - x) ≠ 0 := (Real.rpow_pos_of_pos hn_pos (c - x)).ne'
    field_simp [hnx, hncx]
  rw [← hval]
  refine hmul.congr_fun fun k ↦ ?_
  rw [mul_pow]
  ring

/-- Finite partial-sum Dirichlet-Taylor identity: for every truncation `N : ℕ`, summing the
truncated `log`-weighted partial sums in powers of `c - x` recovers the partial sum of
`(LSeries.term a x n).re` over `1 ≤ n ≤ N`. -/
theorem hasSum_taylor_dirichlet_Icc (a : ℕ → ℂ) (c x : ℝ) (N : ℕ) :
    HasSum (fun k : ℕ ↦ (c - x) ^ k / k.factorial *
        ∑ n ∈ Icc 1 N, Real.log n ^ k * (LSeries.term a (c : ℂ) n).re)
      (∑ n ∈ Icc 1 N, (LSeries.term a (x : ℂ) n).re) := by
  have hsum := hasSum_sum (s := Icc 1 N) fun n hn ↦
    hasSum_taylor_dirichlet_term a c x (mem_Icc.mp hn).1
  refine hsum.congr_fun fun k ↦ ?_
  rw [mul_sum]

private lemma lSeries_re_term_nonneg {a : ℕ → ℂ} (ha : 0 ≤ a) (x : ℝ) (n : ℕ) :
    0 ≤ (LSeries.term a (x : ℂ) n).re := by
  simpa using (Complex.le_def.mp (LSeries.term_nonneg (ha n) x)).1

private lemma lSeries_term_eq_ofReal_re {a : ℕ → ℂ} (ha : 0 ≤ a) (x : ℝ) (n : ℕ) :
    LSeries.term a (x : ℂ) n = ((LSeries.term a (x : ℂ) n).re : ℂ) :=
  Complex.eq_re_of_ofReal_le (by
    rw [Complex.ofReal_zero]
    exact LSeries.term_nonneg (ha n) x)

private lemma lSeries_logPowMul_nonneg {a : ℕ → ℂ} (ha : 0 ≤ a) {c : ℝ}
    (hc : LSeries.abscissaOfAbsConv a < c) (k : ℕ) :
    0 ≤ LSeries (LSeries.logMul^[k] a) (c : ℂ) := by
  have heq : LSeries (LSeries.logMul^[k] a) (c : ℂ) =
      (-1 : ℂ) ^ k * iteratedDeriv k (LSeries a) (c : ℂ) := by
    rw [LSeries_iteratedDeriv k (by simpa using hc), ← mul_assoc, ← pow_add,
      Even.neg_one_pow ⟨k, rfl⟩, one_mul]
  rw [heq]
  exact LSeries.iteratedDeriv_alternating ha hc k

/-- **Dirichlet-Taylor `ℝ≥0∞` Tonelli Identity**: for `a : ℕ → ℂ` with `0 ≤ a`, real center
`c > abscissaOfAbsConv a`, and real `x ≤ c`, the extended nonnegative Taylor series in `c - x`
with coefficients `(LSeries (logMul^[k] a) c).re / k!` equals the extended nonnegative Dirichlet
series at `x`. -/
theorem ennreal_tsum_taylor_dirichlet_eq {a : ℕ → ℂ} (ha : 0 ≤ a) {c x : ℝ}
    (hc : LSeries.abscissaOfAbsConv a < c) (hxc : x ≤ c) :
    ∑' k : ℕ, ENNReal.ofReal
        ((c - x) ^ k / k.factorial * (LSeries (LSeries.logMul^[k] a) (c : ℂ)).re) =
      ∑' n : ℕ, ENNReal.ofReal ((LSeries.term a (x : ℂ) n).re) := by
  have hy : 0 ≤ c - x := sub_nonneg.mpr hxc
  set B : ℕ → ℕ → ℝ≥0∞ := fun k n ↦
    ENNReal.ofReal ((c - x) ^ k / k.factorial * (Real.log n ^ k * (LSeries.term a (c : ℂ) n).re))
  have hrow : ∀ k : ℕ, ∑' n : ℕ, B k n =
      ENNReal.ofReal ((c - x) ^ k / k.factorial *
        (LSeries (LSeries.logMul^[k] a) (c : ℂ)).re) := by
    intro k
    have hhs := (TauCeti.LSeries.hasSum_logPowMul_re_term hc k).mul_left
      ((c - x) ^ k / k.factorial)
    have hnn : ∀ n : ℕ,
        0 ≤ (c - x) ^ k / k.factorial * (Real.log n ^ k * (LSeries.term a (c : ℂ) n).re) :=
      fun n ↦ mul_nonneg (div_nonneg (pow_nonneg hy k) (Nat.cast_nonneg _))
        (mul_nonneg (pow_nonneg (Real.log_natCast_nonneg n) k) (lSeries_re_term_nonneg ha c n))
    have hof := ENNReal.ofReal_tsum_of_nonneg hnn hhs.summable
    rw [hhs.tsum_eq] at hof
    exact hof.symm
  have hcol : ∀ n : ℕ, ∑' k : ℕ, B k n = ENNReal.ofReal ((LSeries.term a (x : ℂ) n).re) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [B]
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hhs := hasSum_taylor_dirichlet_term a c x hn1
      have hnn : ∀ k : ℕ,
          0 ≤ (c - x) ^ k / k.factorial * (Real.log n ^ k * (LSeries.term a (c : ℂ) n).re) :=
        fun k ↦ mul_nonneg (div_nonneg (pow_nonneg hy k) (Nat.cast_nonneg _))
          (mul_nonneg (pow_nonneg (Real.log_natCast_nonneg n) k) (lSeries_re_term_nonneg ha c n))
      have hof := ENNReal.ofReal_tsum_of_nonneg hnn hhs.summable
      rw [hhs.tsum_eq] at hof
      exact hof.symm
  calc
    ∑' k : ℕ, ENNReal.ofReal
        ((c - x) ^ k / k.factorial * (LSeries (LSeries.logMul^[k] a) (c : ℂ)).re)
        = ∑' k : ℕ, ∑' n : ℕ, B k n := tsum_congr fun k ↦ (hrow k).symm
    _ = ∑' n : ℕ, ∑' k : ℕ, B k n := tsum_comm
    _ = ∑' n : ℕ, ENNReal.ofReal ((LSeries.term a (x : ℂ) n).re) := tsum_congr hcol

/-- **Dirichlet-Taylor Summability Equivalence**: for `0 ≤ a`, real `c > abscissaOfAbsConv a`, and
real `x ≤ c`, the real Taylor expansion in `c - x` is summable if and only if `LSeriesSummable a x`
holds. -/
theorem summable_taylor_dirichlet_iff_lSeriesSummable {a : ℕ → ℂ} (ha : 0 ≤ a) {c x : ℝ}
    (hc : LSeries.abscissaOfAbsConv a < c) (hxc : x ≤ c) :
    Summable (fun k : ℕ ↦
      (c - x) ^ k / k.factorial * (LSeries (LSeries.logMul^[k] a) (c : ℂ)).re) ↔
      LSeriesSummable a (x : ℂ) := by
  have hy : 0 ≤ c - x := sub_nonneg.mpr hxc
  have hnn_k : ∀ k : ℕ,
      0 ≤ (c - x) ^ k / k.factorial * (LSeries (LSeries.logMul^[k] a) (c : ℂ)).re := by
    intro k
    have hL := lSeries_logPowMul_nonneg ha hc k
    have hLre : 0 ≤ (LSeries (LSeries.logMul^[k] a) (c : ℂ)).re := by
      simpa using (Complex.le_def.mp hL).1
    exact mul_nonneg (div_nonneg (pow_nonneg hy k) (Nat.cast_nonneg _)) hLre
  have hnn_n : ∀ n : ℕ, 0 ≤ (LSeries.term a (x : ℂ) n).re := lSeries_re_term_nonneg ha x
  have htonelli := ennreal_tsum_taylor_dirichlet_eq ha hc hxc
  have hiff_re : Summable (fun n : ℕ ↦ (LSeries.term a (x : ℂ) n).re) ↔
      LSeriesSummable a (x : ℂ) := by
    constructor
    · intro hs
      exact (Complex.summable_ofReal.mpr hs).congr fun n ↦ (lSeries_term_eq_ofReal_re ha x n).symm
    · intro hs
      exact Complex.summable_ofReal.mp (hs.congr fun n ↦ lSeries_term_eq_ofReal_re ha x n)
  rw [← ennreal_tsum_ofReal_ne_top_iff_summable hnn_k, htonelli,
    ennreal_tsum_ofReal_ne_top_iff_summable hnn_n, hiff_re]

/-- When `LSeriesSummable a x` holds (`0 ≤ a`, `c > abscissaOfAbsConv a`, `x ≤ c`, including at a
convergent boundary point `x = σ`), the real Taylor series in `c - x` sums to `(LSeries a x).re`. -/
theorem tsum_taylor_dirichlet_re {a : ℕ → ℂ} (ha : 0 ≤ a) {c x : ℝ}
    (hc : LSeries.abscissaOfAbsConv a < c) (hxc : x ≤ c) (hx : LSeriesSummable a (x : ℂ)) :
    ∑' k : ℕ, (c - x) ^ k / k.factorial * (LSeries (LSeries.logMul^[k] a) (c : ℂ)).re =
      (LSeries a (x : ℂ)).re := by
  have hy : 0 ≤ c - x := sub_nonneg.mpr hxc
  have hnn_k : ∀ k : ℕ,
      0 ≤ (c - x) ^ k / k.factorial * (LSeries (LSeries.logMul^[k] a) (c : ℂ)).re := by
    intro k
    have hL := lSeries_logPowMul_nonneg ha hc k
    have hLre : 0 ≤ (LSeries (LSeries.logMul^[k] a) (c : ℂ)).re := by
      simpa using (Complex.le_def.mp hL).1
    exact mul_nonneg (div_nonneg (pow_nonneg hy k) (Nat.cast_nonneg _)) hLre
  have hnn_n : ∀ n : ℕ, 0 ≤ (LSeries.term a (x : ℂ) n).re := lSeries_re_term_nonneg ha x
  have hsum_k : Summable (fun k : ℕ ↦
      (c - x) ^ k / k.factorial * (LSeries (LSeries.logMul^[k] a) (c : ℂ)).re) :=
    (summable_taylor_dirichlet_iff_lSeriesSummable ha hc hxc).mpr hx
  have hsum_n : Summable (fun n : ℕ ↦ (LSeries.term a (x : ℂ) n).re) :=
    (Complex.hasSum_re hx.hasSum).summable
  have htonelli := ennreal_tsum_taylor_dirichlet_eq ha hc hxc
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn_k hsum_k,
    ← ENNReal.ofReal_tsum_of_nonneg hnn_n hsum_n] at htonelli
  have hlhs : 0 ≤ ∑' k : ℕ,
      (c - x) ^ k / k.factorial * (LSeries (LSeries.logMul^[k] a) (c : ℂ)).re :=
    tsum_nonneg hnn_k
  have hrhs : 0 ≤ ∑' n : ℕ, (LSeries.term a (x : ℂ) n).re := tsum_nonneg hnn_n
  have heq_tsum : ∑' k : ℕ,
      (c - x) ^ k / k.factorial * (LSeries (LSeries.logMul^[k] a) (c : ℂ)).re =
      ∑' n : ℕ, (LSeries.term a (x : ℂ) n).re := by
    simpa [ENNReal.toReal_ofReal hlhs, ENNReal.toReal_ofReal hrhs] using
      congr_arg ENNReal.toReal htonelli
  rw [heq_tsum, (Complex.hasSum_re hx.hasSum).tsum_eq]
  rfl

/-- `HasSum` version of `tsum_taylor_dirichlet_re`: when `LSeriesSummable a x` holds (`x ≤ c`),
the nonnegative real Taylor series in `c - x` converges to `(LSeries a x).re`. -/
theorem hasSum_taylor_dirichlet_re {a : ℕ → ℂ} (ha : 0 ≤ a) {c x : ℝ}
    (hc : LSeries.abscissaOfAbsConv a < c) (hxc : x ≤ c) (hx : LSeriesSummable a (x : ℂ)) :
    HasSum (fun k : ℕ ↦
      (c - x) ^ k / k.factorial * (LSeries (LSeries.logMul^[k] a) (c : ℂ)).re)
      ((LSeries a (x : ℂ)).re) := by
  rw [← tsum_taylor_dirichlet_re ha hc hxc hx]
  exact ((summable_taylor_dirichlet_iff_lSeriesSummable ha hc hxc).mpr hx).hasSum

private lemma taylor_lSeries_term_real_eq {a : ℕ → ℂ} (ha : 0 ≤ a) {c : ℝ} (x : ℝ)
    (hc : LSeries.abscissaOfAbsConv a < c) (k : ℕ) :
    (k.factorial : ℂ)⁻¹ * iteratedDeriv k (LSeries a) (c : ℂ) * ((x : ℂ) - (c : ℂ)) ^ k =
      (((c - x) ^ k / k.factorial *
        (LSeries (LSeries.logMul^[k] a) (c : ℂ)).re : ℝ) : ℂ) := by
  have hL := lSeries_logPowMul_nonneg ha hc k
  set lk : ℝ := (LSeries (LSeries.logMul^[k] a) (c : ℂ)).re
  have hLreal : LSeries (LSeries.logMul^[k] a) (c : ℂ) = (lk : ℂ) :=
    Complex.eq_re_of_ofReal_le (Complex.ofReal_zero.symm ▸ hL)
  rw [LSeries_iteratedDeriv k (by simpa using hc), hLreal]
  have hpow : (-1 : ℂ) ^ k * ((x : ℂ) - (c : ℂ)) ^ k = (((c - x) ^ k : ℝ) : ℂ) := by
    rw [← mul_pow]
    push_cast
    ring
  calc
    (k.factorial : ℂ)⁻¹ * ((-1 : ℂ) ^ k * (lk : ℂ)) * ((x : ℂ) - (c : ℂ)) ^ k
        = (k.factorial : ℂ)⁻¹ * (lk : ℂ) * ((-1 : ℂ) ^ k * ((x : ℂ) - (c : ℂ)) ^ k) := by ring
    _ = (((c - x) ^ k / k.factorial * lk : ℝ) : ℂ) := by
        rw [hpow]
        push_cast
        ring

/-- Complex `HasSum` Dirichlet-Taylor identity along `x ≤ c`: whenever `LSeriesSummable a x`, the
complex Taylor series of `LSeries a` around `c` evaluated at `x` converges to `LSeries a x`. -/
theorem hasSum_taylor_dirichlet_complex {a : ℕ → ℂ} (ha : 0 ≤ a) {c x : ℝ}
    (hc : LSeries.abscissaOfAbsConv a < c) (hxc : x ≤ c) (hx : LSeriesSummable a (x : ℂ)) :
    HasSum (fun k : ℕ ↦
      (k.factorial : ℂ)⁻¹ * iteratedDeriv k (LSeries a) (c : ℂ) * ((x : ℂ) - (c : ℂ)) ^ k)
      (LSeries a (x : ℂ)) := by
  have hLx_nonneg : 0 ≤ LSeries a (x : ℂ) :=
    tsum_nonneg fun n ↦ LSeries.term_nonneg (ha n) x
  have hLx_real : LSeries a (x : ℂ) = (((LSeries a (x : ℂ)).re : ℝ) : ℂ) :=
    Complex.eq_re_of_ofReal_le (Complex.ofReal_zero.symm ▸ hLx_nonneg)
  rw [hLx_real]
  have hre := Complex.hasSum_ofReal.mpr (hasSum_taylor_dirichlet_re ha hc hxc hx)
  exact hre.congr_fun fun k ↦ taylor_lSeries_term_real_eq ha x hc k

/-- Complex `tsum` Dirichlet-Taylor identity along `x ≤ c` when `LSeriesSummable a x` holds. -/
theorem tsum_taylor_dirichlet_complex {a : ℕ → ℂ} (ha : 0 ≤ a) {c x : ℝ}
    (hc : LSeries.abscissaOfAbsConv a < c) (hxc : x ≤ c) (hx : LSeriesSummable a (x : ℂ)) :
    ∑' k : ℕ, (k.factorial : ℂ)⁻¹ * iteratedDeriv k (LSeries a) (c : ℂ) *
        ((x : ℂ) - (c : ℂ)) ^ k = LSeries a (x : ℂ) :=
  (hasSum_taylor_dirichlet_complex ha hc hxc hx).tsum_eq

/-- **Taylor Radius Lower Bound for `LSeries`**: if `abscissaOfAbsConv a ≤ σ` and `σ < c`, then
`LSeries a` is complex differentiable on `Metric.ball c (c - σ)` and its Taylor series at `c`
converges to `LSeries a z` for every `z ∈ Metric.ball c (c - σ)`. -/
theorem hasSum_taylorSeries_lSeries_on_ball {a : ℕ → ℂ} {σ c : ℝ}
    (habs : LSeries.abscissaOfAbsConv a ≤ (σ : EReal)) {z : ℂ}
    (hz : z ∈ Metric.ball (c : ℂ) (c - σ)) :
    HasSum (fun k : ℕ ↦
      (k.factorial : ℂ)⁻¹ * iteratedDeriv k (LSeries a) (c : ℂ) * (z - (c : ℂ)) ^ k)
      (LSeries a z) := by
  have hdiff : DifferentiableOn ℂ (LSeries a) (Metric.ball (c : ℂ) (c - σ)) := by
    refine (LSeries_differentiableOn a).mono fun w hw ↦ ?_
    have hre : |w.re - c| ≤ ‖w - (c : ℂ)‖ := by
      simpa using Complex.abs_re_le_norm (w - (c : ℂ))
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hlt : σ < w.re := by
      have h1 := (abs_lt.mp (hre.trans_lt hw)).1
      linarith
    exact Set.mem_ofPred.mpr (habs.trans_lt (by exact_mod_cast hlt))
  refine (Complex.hasSum_taylorSeries_on_ball hdiff hz).congr_fun fun k ↦ ?_
  rw [smul_eq_mul, smul_eq_mul]
  ring

/-- Absolute summability of the complex Taylor series of `LSeries a` around `c` throughout
`Metric.ball c (c - σ)` when `abscissaOfAbsConv a ≤ σ`. -/
theorem summable_norm_taylorSeries_lSeries_on_ball {a : ℕ → ℂ} {σ c : ℝ}
    (habs : LSeries.abscissaOfAbsConv a ≤ (σ : EReal)) {z : ℂ}
    (hz : z ∈ Metric.ball (c : ℂ) (c - σ)) :
    Summable (fun k : ℕ ↦
      ‖(k.factorial : ℂ)⁻¹ * iteratedDeriv k (LSeries a) (c : ℂ) * (z - (c : ℂ)) ^ k‖) :=
  (hasSum_taylorSeries_lSeries_on_ball habs hz).summable.norm

/-- **Exact Taylor Radius Upper Bound (Real-Ray Divergence)**: if `0 ≤ a`,
`abscissaOfAbsConv a = (σ : EReal)`, and `σ < c`, then for every real `x < σ` (i.e.
`c - x > c - σ`), the real Taylor series in `c - x` diverges. -/
theorem not_summable_taylor_dirichlet_of_lt_abscissa {a : ℕ → ℂ} (ha : 0 ≤ a) {σ c x : ℝ}
    (habs : LSeries.abscissaOfAbsConv a = (σ : EReal)) (hc : σ < c) (hx : x < σ) :
    ¬ Summable (fun k : ℕ ↦
        (c - x) ^ k / k.factorial * (LSeries (LSeries.logMul^[k] a) (c : ℂ)).re) := by
  have habsc : LSeries.abscissaOfAbsConv a < c := by
    rw [habs]
    exact_mod_cast hc
  intro hsum
  have hLS : LSeriesSummable a (x : ℂ) :=
    (summable_taylor_dirichlet_iff_lSeriesSummable ha habsc (hx.le.trans hc.le)).mp hsum
  have hle := hLS.abscissaOfAbsConv_le
  rw [habs, Complex.ofReal_re] at hle
  have hσx : σ ≤ x := mod_cast hle
  linarith

/-- Complex form of the exact Taylor radius bound: if `0 ≤ a`, `abscissaOfAbsConv a = (σ : EReal)`,
and `σ < c`, then the complex Taylor series of `LSeries a` around `c` diverges at every real point
`x < σ`. -/
theorem not_summable_taylorSeries_lSeries_of_lt_abscissa {a : ℕ → ℂ} (ha : 0 ≤ a) {σ c x : ℝ}
    (habs : LSeries.abscissaOfAbsConv a = (σ : EReal)) (hc : σ < c) (hx : x < σ) :
    ¬ Summable (fun k : ℕ ↦
        (k.factorial : ℂ)⁻¹ * iteratedDeriv k (LSeries a) (c : ℂ) * ((x : ℂ) - (c : ℂ)) ^ k) := by
  have habsc : LSeries.abscissaOfAbsConv a < c := by
    rw [habs]
    exact_mod_cast hc
  intro hsum
  apply not_summable_taylor_dirichlet_of_lt_abscissa ha habs hc hx
  exact Complex.summable_ofReal.mp
    (hsum.congr fun k ↦ taylor_lSeries_term_real_eq ha x habsc k)

/-- Pringsheim deduction for reflected Dirichlet-Taylor series: for `0 ≤ a`,
`abscissaOfAbsConv a = (σ : EReal)`, and `σ < c`, the reflected nonnegative Taylor series
`w ↦ ∑' k, ((LSeries (logMul^[k] a) c).re / k!) * w ^ k` (representing `LSeries a (c - w)` on
`Metric.ball 0 (c - σ)`) has exact radius `c - σ` and admits no analytic continuation across
`w = c - σ`. -/
theorem not_hasAnalyticContinuationAcross_reflected_lSeries {a : ℕ → ℂ} (ha : 0 ≤ a) {σ c : ℝ}
    (habs : LSeries.abscissaOfAbsConv a = (σ : EReal)) (hc : σ < c) :
    ¬ HasAnalyticContinuationAcross
        (fun w : ℂ ↦ ∑' k : ℕ,
          (((k.factorial : ℝ)⁻¹ *
            (LSeries (LSeries.logMul^[k] a) (c : ℂ)).re : ℝ) : ℂ) * w ^ k)
        0 (c - σ) ((c - σ : ℝ) : ℂ) := by
  have habsc : LSeries.abscissaOfAbsConv a < c := by
    rw [habs]
    exact_mod_cast hc
  have hcoeff_nonneg : ∀ k : ℕ,
      0 ≤ (k.factorial : ℝ)⁻¹ * (LSeries (LSeries.logMul^[k] a) (c : ℂ)).re := by
    intro k
    have hL := lSeries_logPowMul_nonneg ha habsc k
    have hLre : 0 ≤ (LSeries (LSeries.logMul^[k] a) (c : ℂ)).re := by
      simpa using (Complex.le_def.mp hL).1
    exact mul_nonneg (by positivity) hLre
  refine pringsheim_real_singularity_zero hcoeff_nonneg (sub_pos.mpr hc) ?_ ?_
  · intro ρ hρ₀ hρ_lt
    have hx_gt : LSeries.abscissaOfAbsConv a < ((c - ρ : ℝ) : ℂ).re := by
      rw [habs, Complex.ofReal_re]
      exact_mod_cast (by linarith : σ < c - ρ)
    have hLS : LSeriesSummable a ((c - ρ : ℝ) : ℂ) :=
      LSeriesSummable_of_abscissaOfAbsConv_lt_re hx_gt
    have hsum := (summable_taylor_dirichlet_iff_lSeriesSummable ha habsc
      (by linarith : c - ρ ≤ c)).mpr hLS
    refine hsum.congr fun k ↦ ?_
    ring
  · intro ε hε hsum
    apply not_summable_taylor_dirichlet_of_lt_abscissa ha habs hc
      (x := σ - ε) (by linarith)
    refine hsum.congr fun k ↦ ?_
    have hsub : c - (σ - ε) = c - σ + ε := by ring
    rw [hsub]
    ring

/-- Monotonicity of a nonnegative Dirichlet series along `(abscissaOfAbsConv a, ∞)`: as `x` moves
leftward toward the abscissa of convergence, `LSeries a x` increases monotonically in
`ComplexOrder`. -/
theorem lSeries_antitone_on_real_ray {a : ℕ → ℂ} (ha : 0 ≤ a) {x₁ x₂ : ℝ}
    (hx₁ : LSeries.abscissaOfAbsConv a < x₁) (hle : x₁ ≤ x₂) :
    LSeries a (x₂ : ℂ) ≤ LSeries a (x₁ : ℂ) := by
  have hx₂ : LSeries.abscissaOfAbsConv a < x₂ := hx₁.trans_le (by exact_mod_cast hle)
  have hsum₁ : LSeriesSummable a (x₁ : ℂ) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hx₁)
  have hsum₂ : LSeriesSummable a (x₂ : ℂ) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hx₂)
  rw [← sub_nonneg]
  refine (hsum₁.hasSum.sub hsum₂.hasSum).nonneg fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := by positivity
    have han0 : (0 : ℂ) ≤ a n := ha n
    set rn : ℝ := (a n).re
    have han_eq : a n = (rn : ℂ) :=
      Complex.eq_re_of_ofReal_le (Complex.ofReal_zero.symm ▸ han0)
    have han_re : 0 ≤ rn := by simpa [rn] using (Complex.le_def.mp han0).1
    have hterm_eq : ∀ y : ℝ, LSeries.term a (y : ℂ) n = ((rn / (n : ℝ) ^ y : ℝ) : ℂ) := by
      intro y
      rw [LSeries.term_of_ne_zero hn, han_eq, ← Complex.ofReal_natCast,
        ← Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_div]
    rw [hterm_eq x₁, hterm_eq x₂, ← Complex.ofReal_sub, Complex.zero_le_real, sub_nonneg]
    have hrpow : (n : ℝ) ^ x₁ ≤ (n : ℝ) ^ x₂ :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) hle
    exact div_le_div_of_nonneg_left han_re (Real.rpow_pos_of_pos hn_pos x₁) hrpow

/-! ### 4. Concrete Witnesses and Sharpness of Nonnegativity -/

/-- **Concrete Positive Witness 1 (Geometric Series at `z = 1`)**: the geometric series
`z ↦ ∑' n : ℕ, z ^ n` has nonnegative coefficients `c n = 1`, exact convergence radius `1`, and
no analytic continuation across `z = 1` (in contrast to `hasAnalyticContinuationAcross_geom_I`
at `z = i`). -/
theorem not_hasAnalyticContinuationAcross_geom_one :
    ¬ HasAnalyticContinuationAcross (fun z : ℂ ↦ ∑' n : ℕ, z ^ n) 0 1 1 := by
  have h := pringsheim_real_singularity_zero (c := fun _ : ℕ ↦ (1 : ℝ))
    (fun _ ↦ zero_le_one) zero_lt_one
    (fun ρ hρ₀ hρ₁ ↦ by simpa using summable_geometric_of_lt_one hρ₀ hρ₁)
    (fun ε hε hsum ↦ by
      have hgeom : Summable (fun n : ℕ ↦ (1 + ε) ^ n) := by simpa using hsum
      have hlt : ‖1 + ε‖ < 1 := summable_geometric_iff_norm_lt_one.mp hgeom
      rw [Real.norm_of_nonneg (by positivity)] at hlt
      linarith)
  simpa using h

/-- **Concrete Positive Witness 2a (Riemann Zeta Tonelli Identity at `c = 2`)**: exact `ℝ≥0∞`
Tonelli rearrangement for `LSeries 1` expanded at `c = 2` and evaluated at any real `x ≤ 2`. -/
theorem ennreal_tsum_taylor_zeta_at_two {x : ℝ} (hx : x ≤ 2) :
    ∑' k : ℕ, ENNReal.ofReal
        ((2 - x) ^ k / k.factorial * (LSeries (LSeries.logMul^[k] 1) (2 : ℂ)).re) =
      ∑' n : ℕ, ENNReal.ofReal ((LSeries.term 1 (x : ℂ) n).re) := by
  have ha : (0 : ℕ → ℂ) ≤ 1 := fun n ↦ by simp
  have hc : LSeries.abscissaOfAbsConv (1 : ℕ → ℂ) < (2 : ℝ) := by
    rw [LSeries.abscissaOfAbsConv_one]
    exact_mod_cast one_lt_two
  simpa using ennreal_tsum_taylor_dirichlet_eq ha hc hx

/-- **Concrete Positive Witness 2b (Riemann Zeta Taylor Convergence on `Metric.ball 2 1`)**: the
Taylor series of `LSeries 1` at `c = 2` converges to `riemannZeta z` throughout the unit disk
`Metric.ball (2 : ℂ) 1` (matching the distance `2 - 1 = 1` to the pole at `s = 1`). -/
theorem hasSum_taylorSeries_zeta_at_two_on_ball {z : ℂ} (hz : z ∈ Metric.ball (2 : ℂ) 1) :
    HasSum (fun k : ℕ ↦
      (k.factorial : ℂ)⁻¹ * iteratedDeriv k (LSeries 1) (2 : ℂ) * (z - (2 : ℂ)) ^ k)
      (riemannZeta z) := by
  have habs : LSeries.abscissaOfAbsConv (1 : ℕ → ℂ) ≤ ((1 : ℝ) : EReal) := by
    rw [LSeries.abscissaOfAbsConv_one]
    rfl
  have hz' : z ∈ Metric.ball ((2 : ℝ) : ℂ) ((2 : ℝ) - 1) := by
    norm_num
    exact hz
  have hre_gt : 1 < z.re := by
    have hre : |z.re - 2| ≤ ‖z - (2 : ℂ)‖ := by
      simpa using Complex.abs_re_le_norm (z - (2 : ℂ))
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h1 := (abs_lt.mp (hre.trans_lt hz)).1
    linarith
  rw [← LSeries_one_eq_riemannZeta hre_gt]
  simpa using hasSum_taylorSeries_lSeries_on_ball habs hz'

/-- **Concrete Positive Witness 2c (Riemann Zeta Taylor Divergence for `x ≤ 1`)**: at every real
point `x ≤ 1` (including the pole `x = 1` itself as well as `x < 1`), the Taylor series of
`LSeries 1` centered at `c = 2` diverges. -/
theorem not_summable_taylorSeries_zeta_at_two_of_le_one {x : ℝ} (hx : x ≤ 1) :
    ¬ Summable (fun k : ℕ ↦
        (k.factorial : ℂ)⁻¹ * iteratedDeriv k (LSeries 1) (2 : ℂ) * ((x : ℂ) - (2 : ℂ)) ^ k) := by
  have ha : (0 : ℕ → ℂ) ≤ 1 := fun n ↦ by simp
  have hc : LSeries.abscissaOfAbsConv (1 : ℕ → ℂ) < (2 : ℝ) := by
    rw [LSeries.abscissaOfAbsConv_one]
    exact_mod_cast one_lt_two
  intro hsum
  have hsum_re : Summable (fun k : ℕ ↦
      ((2 : ℝ) - x) ^ k / k.factorial * (LSeries (LSeries.logMul^[k] 1) ((2 : ℝ) : ℂ)).re) :=
    Complex.summable_ofReal.mp
      (hsum.congr fun k ↦ by simpa using taylor_lSeries_term_real_eq ha x hc k)
  have hLS : LSeriesSummable 1 (x : ℂ) :=
    (summable_taylor_dirichlet_iff_lSeriesSummable ha hc (by linarith : x ≤ (2 : ℝ))).mp hsum_re
  have hgt : 1 < x := by simpa using LSeriesSummable_one_iff.mp hLS
  linarith

/-- On the open unit disk `Metric.ball 0 1`, the alternating geometric series `∑' n, (-z) ^ n`
converges to `(1 + z)⁻¹`. -/
theorem hasSum_alternating_geom_on_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (-z) ^ n) ((1 + z)⁻¹) := by
  have hnorm : ‖-z‖ < 1 := by simpa [Metric.mem_ball] using hz
  have hgeom := hasSum_geometric_of_norm_lt_one hnorm
  simpa [sub_neg_eq_add] using hgeom

/-- Outside the open unit disk (`1 ≤ ‖z‖`), the alternating geometric series `fun n ↦ (-z) ^ n`
diverges, confirming that its radius of convergence around `0` is `1`. -/
theorem not_summable_alternating_geom_of_one_le_norm {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ¬ Summable (fun n : ℕ ↦ (-z) ^ n) := by
  rw [summable_geometric_iff_norm_lt_one, norm_neg, not_lt]
  exact hz

/-- **Sharpness of Nonnegativity in Pringsheim's Theorem**: the alternating geometric power series
`F(z) = ∑' n : ℕ, (-z) ^ n` (real signed coefficients `c n = (-1) ^ n`, radius of convergence `1`)
admits an unconditional analytic continuation across the positive real boundary point `z = 1` via
`G(z) = (1 + z)⁻¹` on `Metric.ball 1 1`. Hence the hypothesis `∀ n, 0 ≤ c n` in
`pringsheim_real_singularity` is strictly indispensable. -/
theorem hasAnalyticContinuationAcross_alternating_geom_one :
    HasAnalyticContinuationAcross (fun z : ℂ ↦ ∑' n : ℕ, (-z) ^ n) 0 1 1 := by
  refine ⟨1, zero_lt_one, fun z : ℂ ↦ (1 + z)⁻¹, ?_, ?_⟩
  · intro z hz
    have hz_ne : 1 + z ≠ 0 := by
      intro h0
      have hzm1 : z = -1 := eq_neg_of_add_eq_zero_right h0
      rw [hzm1, Metric.mem_ball, dist_eq_norm] at hz
      norm_num at hz
    exact ((differentiableAt_const (1 : ℂ)).add differentiableAt_id).inv hz_ne
      |>.differentiableWithinAt
  · intro z hz
    exact (hasSum_alternating_geom_on_ball hz.1).tsum_eq.symm

end ModularSymbols.LandauDirichlet.PowerSeries
