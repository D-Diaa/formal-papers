module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Topology.Order.Compact

/-!
# Continuous-Time Complex Exponential Polynomials and Interval Discretization

This module develops the analytic and arithmetic-discretization foundations for finite complex
exponential polynomials `f(t) = ∑ j : Fin n, b j * Complex.exp (lam j * (t : ℂ))` on compact real
intervals `[a, a + d]`, following H. L. Montgomery (1994), *Ten Lectures on the Interface Between
Analytic Number Theory and Harmonic Analysis*, CBMS Regional Conference Series in Mathematics,
vol. 84, American Mathematical Society, Chapter 5, and P. Turán (1984), *On a New Method of
Analysis and Its Applications*, Wiley-Interscience, Chapters 6–8.

To deduce localized continuous-time oscillation lower bounds on `[a, a + d]` from discrete power
sum inequalities for `∑ j, a_j z_j^ν` over consecutive integer exponents `ν ∈ [m + 1, m + n]`, one
evaluates `f` along an arithmetic progression `t_ν = t₀ + ν h` whose step size `h > 0` and integer
offset `m = ⌊(a - t₀) n / d⌋₊` simultaneously place all `n` sample points inside `[a, a + d]` and
bound the discrete exponent ratio `n / (m + n)` (and `n / (m + 2 n)`) from below by the geometric
interval ratio `d / (a - t₀ + d)` (respectively `d / (a - t₀ + 2 d)`).

## Main declarations

* `TuranSecond.complexExpPoly`, `TuranSecond.expSampleNode`: continuous-time `n`-term complex
  exponential polynomials on `ℝ` and their discrete exponential sampling nodes `exp(λ_j h)`.
* `TuranSecond.complexExpPoly_zero_time`, `TuranSecond.complexExpPoly_add`,
  `TuranSecond.complexExpPoly_sub`, `TuranSecond.complexExpPoly_smul`,
  `TuranSecond.complexExpPoly_perm`, `TuranSecond.exists_perm_antitone_re`: algebraic linearity,
  conjugation, scaling, index-permutation invariance, and real-part frequency ordering.
* `TuranSecond.complexExpPoly_time_shift`, `TuranSecond.complexExpPoly_freq_shift`,
  `TuranSecond.norm_complexExpPoly_real_shift`, `TuranSecond.exists_min_re_freq_shift`:
  time-translation coefficient absorption, complex frequency shifts, real-damping norm scaling,
  and spectral normalization to nonnegative real parts.
* `TuranSecond.continuous_complexExpPoly`, `TuranSecond.hasDerivAt_complexExpPoly`,
  `TuranSecond.iteratedDeriv_complexExpPoly`,
  `TuranSecond.exists_mem_Icc_norm_complexExpPoly_eq_sSup`: continuity, differentiation of all
  orders, and attainment of the supremum norm on compact intervals `[a, a + d]`.
* `TuranSecond.complexExpPoly_nat_mul_step`, `TuranSecond.complexExpPoly_add_nat_mul_step`,
  `TuranSecond.expSampleNode_ne_zero`, `TuranSecond.norm_expSampleNode`,
  `TuranSecond.one_le_norm_expSampleNode_of_nonneg_re`,
  `TuranSecond.antitone_norm_expSampleNode`: exact discretization of `complexExpPoly` along
  arithmetic progressions into power sums of `expSampleNode` and node modulus monotonicity laws.
* `TuranSecond.expSampleOffset`, `TuranSecond.expSampleStep`, `TuranSecond.expSampleStep_pos`,
  `TuranSecond.sample_point_mem_Icc`, `TuranSecond.interval_ratio_le_sample_ratio`,
  `TuranSecond.interval_ratio_two_le_sample_ratio`, `TuranSecond.shifted_sample_point_mem_Icc`,
  `TuranSecond.exists_mem_Icc_of_discrete_power_sum_bound`: the Turán–Montgomery interval sampling
  grid on `[a, a + d]` (both origin-anchored and anchored at `t₀ ≤ a`) and the transfer of
  discrete power-sum lower bounds to continuous compact-interval suprema.
* `TuranSecond.complexExpPoly_cosine`, `TuranSecond.complexExpPoly_dampedMode`,
  `TuranSecond.norm_exp_I_mul_sub_one_le_abs`, `TuranSecond.complexExpPoly_binomialOsc`,
  `TuranSecond.short_interval_order_sharpness`: explicit oscillatory and damped modes together with
  the `n`-term binomial witness `(exp(i t) - 1)^(n - 1)` proving sharpness of the `(d)^((n - 1))`
  short-interval vanishing order as `d → 0⁺`.
-/

@[expose] public section

namespace TuranSecond

/-! ### Continuous-time complex exponential polynomials and algebraic symmetries -/

/-- The `n`-term continuous-time complex exponential polynomial
`t ↦ ∑ j : Fin n, b j * Complex.exp (lam j * (t : ℂ))` with complex frequency exponents
`lam : Fin n → ℂ` and complex coefficients `b : Fin n → ℂ` (`\ref{def:turan-complex-exp-poly}`). -/
noncomputable def complexExpPoly {n : ℕ} (lam b : Fin n → ℂ) (t : ℝ) : ℂ :=
  ∑ j : Fin n, b j * Complex.exp (lam j * (t : ℂ))

/-- Definitional expansion of `TuranSecond.complexExpPoly` (`\ref{def:turan-complex-exp-poly}`). -/
theorem complexExpPoly_def {n : ℕ} (lam b : Fin n → ℂ) (t : ℝ) :
    complexExpPoly lam b t = ∑ j : Fin n, b j * Complex.exp (lam j * (t : ℂ)) :=
  rfl

/-- The `j`-th discrete exponential sampling node `Complex.exp (lam j * (h : ℂ))` associated with
frequency family `lam : Fin n → ℂ` and real step size `h : ℝ`
(`\ref{def:turan-complex-exp-poly}`). -/
noncomputable def expSampleNode {n : ℕ} (lam : Fin n → ℂ) (h : ℝ) (j : Fin n) : ℂ :=
  Complex.exp (lam j * (h : ℂ))

/-- Definitional expansion of `TuranSecond.expSampleNode` (`\ref{def:turan-complex-exp-poly}`). -/
theorem expSampleNode_def {n : ℕ} (lam : Fin n → ℂ) (h : ℝ) (j : Fin n) :
    expSampleNode lam h j = Complex.exp (lam j * (h : ℂ)) :=
  rfl

/-- Pointwise congruence for `TuranSecond.complexExpPoly` under equal frequency and coefficient
families (`\ref{prop:turan-exp-poly-algebra}`). -/
theorem complexExpPoly_congr {n : ℕ} {lam₁ lam₂ b₁ b₂ : Fin n → ℂ}
    (hlam : ∀ j : Fin n, lam₁ j = lam₂ j) (hb : ∀ j : Fin n, b₁ j = b₂ j) (t : ℝ) :
    complexExpPoly lam₁ b₁ t = complexExpPoly lam₂ b₂ t := by
  rw [complexExpPoly_def, complexExpPoly_def]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hlam j, hb j]

/-- Evaluating `TuranSecond.complexExpPoly` at `t = 0` recovers the total coefficient sum
`∑ j : Fin n, b j` (`\ref{prop:turan-exp-poly-algebra}`). -/
@[simp]
theorem complexExpPoly_zero_time {n : ℕ} (lam b : Fin n → ℂ) :
    complexExpPoly lam b 0 = ∑ j : Fin n, b j := by
  rw [complexExpPoly_def]
  simp

/-- The empty (`n = 0`) exponential polynomial vanishes identically on `ℝ`
(`\ref{prop:turan-exp-poly-algebra}`). -/
@[simp]
theorem complexExpPoly_zero_degree (lam b : Fin 0 → ℂ) (t : ℝ) :
    complexExpPoly lam b t = 0 := by
  rw [complexExpPoly_def]
  simp

/-- An exponential polynomial with zero coefficient vector vanishes identically on `ℝ`
(`\ref{prop:turan-exp-poly-algebra}`). -/
@[simp]
theorem complexExpPoly_zero_coeff {n : ℕ} (lam : Fin n → ℂ) (t : ℝ) :
    complexExpPoly lam 0 t = 0 := by
  rw [complexExpPoly_def]
  simp

/-- An exponential polynomial with zero frequency vector is constant and equal to
`∑ j : Fin n, b j` (`\ref{prop:turan-exp-poly-algebra}`). -/
@[simp]
theorem complexExpPoly_zero_freq {n : ℕ} (b : Fin n → ℂ) (t : ℝ) :
    complexExpPoly 0 b t = ∑ j : Fin n, b j := by
  rw [complexExpPoly_def]
  simp

/-- When every frequency equals `μ`, `complexExpPoly` factors as `exp(μ t)` times the total
coefficient sum (`\ref{prop:turan-exp-poly-algebra}`). -/
theorem complexExpPoly_const_freq {n : ℕ} (μ : ℂ) (b : Fin n → ℂ) (t : ℝ) :
    complexExpPoly (fun _ => μ) b t = Complex.exp (μ * (t : ℂ)) * ∑ j : Fin n, b j := by
  rw [complexExpPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Coefficientwise additivity of `TuranSecond.complexExpPoly` at fixed frequencies `lam`
(`\ref{prop:turan-exp-poly-algebra}`). -/
theorem complexExpPoly_add {n : ℕ} (lam b₁ b₂ : Fin n → ℂ) (t : ℝ) :
    complexExpPoly lam (b₁ + b₂) t = complexExpPoly lam b₁ t + complexExpPoly lam b₂ t := by
  rw [complexExpPoly_def, complexExpPoly_def, complexExpPoly_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [add_mul]

/-- Coefficientwise subtraction linearity of `TuranSecond.complexExpPoly` at fixed frequencies
`lam` (`\ref{prop:turan-exp-poly-algebra}`). -/
theorem complexExpPoly_sub {n : ℕ} (lam b₁ b₂ : Fin n → ℂ) (t : ℝ) :
    complexExpPoly lam (b₁ - b₂) t = complexExpPoly lam b₁ t - complexExpPoly lam b₂ t := by
  rw [complexExpPoly_def, complexExpPoly_def, complexExpPoly_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [sub_mul]

/-- Coefficientwise negation of `TuranSecond.complexExpPoly`
(`\ref{prop:turan-exp-poly-algebra}`). -/
theorem complexExpPoly_neg {n : ℕ} (lam b : Fin n → ℂ) (t : ℝ) :
    complexExpPoly lam (-b) t = -complexExpPoly lam b t := by
  rw [complexExpPoly_def, complexExpPoly_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

/-- Complex scalar homogeneity of `TuranSecond.complexExpPoly` under `c • b`
(`\ref{prop:turan-exp-poly-algebra}`). -/
theorem complexExpPoly_smul {n : ℕ} (lam b : Fin n → ℂ) (c : ℂ) (t : ℝ) :
    complexExpPoly lam (c • b) t = c * complexExpPoly lam b t := by
  rw [complexExpPoly_def, complexExpPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mul_assoc]

/-- Pointwise scalar multiplication form of homogeneity for `TuranSecond.complexExpPoly`
(`\ref{prop:turan-exp-poly-algebra}`). -/
theorem complexExpPoly_const_mul {n : ℕ} (lam b : Fin n → ℂ) (c : ℂ) (t : ℝ) :
    complexExpPoly lam (fun j => c * b j) t = c * complexExpPoly lam b t :=
  complexExpPoly_smul lam b c t

/-- Complex conjugation commutes with `TuranSecond.complexExpPoly` by conjugating both frequencies
and coefficients (`\ref{prop:turan-exp-poly-algebra}`). -/
theorem complexExpPoly_conj {n : ℕ} (lam b : Fin n → ℂ) (t : ℝ) :
    starRingEnd ℂ (complexExpPoly lam b t) =
      complexExpPoly (fun j => starRingEnd ℂ (lam j)) (fun j => starRingEnd ℂ (b j)) t := by
  rw [complexExpPoly_def, complexExpPoly_def, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]

/-- Time reversal `t ↦ -t` negates the frequency vector of `TuranSecond.complexExpPoly`
(`\ref{prop:turan-exp-poly-algebra}`). -/
theorem complexExpPoly_time_neg {n : ℕ} (lam b : Fin n → ℂ) (t : ℝ) :
    complexExpPoly lam b (-t) = complexExpPoly (-lam) b t := by
  rw [complexExpPoly_def, complexExpPoly_def]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

/-- Real time dilation `t ↦ c * t` rescales the frequency vector by `(c : ℂ)`
(`\ref{prop:turan-exp-poly-algebra}`). -/
theorem complexExpPoly_time_scale {n : ℕ} (lam b : Fin n → ℂ) (c t : ℝ) :
    complexExpPoly lam b (c * t) = complexExpPoly (fun j => (c : ℂ) * lam j) b t := by
  rw [complexExpPoly_def, complexExpPoly_def]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  push_cast
  ring

/-- Reindexing both frequencies and coefficients by any permutation `σ : Equiv.Perm (Fin n)` leaves
`TuranSecond.complexExpPoly` unchanged (`\ref{prop:turan-exp-poly-algebra}`). -/
theorem complexExpPoly_perm {n : ℕ} (lam b : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (t : ℝ) :
    complexExpPoly (lam ∘ σ) (b ∘ σ) t = complexExpPoly lam b t := by
  rw [complexExpPoly_def, complexExpPoly_def]
  exact Equiv.sum_comp σ fun j => b j * Complex.exp (lam j * (t : ℂ))

/-- Any finite family of complex frequencies admits a permutation `σ : Equiv.Perm (Fin n)` ordering
the real parts `(lam (σ j)).re` in nonincreasing (`Antitone`) order
(`\ref{prop:turan-exp-poly-algebra}`). -/
theorem exists_perm_antitone_re {n : ℕ} (lam : Fin n → ℂ) :
    ∃ σ : Equiv.Perm (Fin n), Antitone (fun j : Fin n => (lam (σ j)).re) := by
  let r : Fin n → ℝ := fun j => (lam j).re
  let σ : Equiv.Perm (Fin n) := Fin.revPerm.trans (Tuple.sort r)
  refine ⟨σ, ?_⟩
  intro i j hij
  have hrev : j.rev ≤ i.rev := Fin.rev_le_rev.mpr hij
  have hmono : Monotone (r ∘ Tuple.sort r) := Tuple.monotone_sort r
  exact hmono hrev

/-! ### Time-translation, frequency-shift, and spectral-envelope laws -/

/-- Translating time by `t₀` in `TuranSecond.complexExpPoly` absorbs the phase/damping factors
`Complex.exp (lam j * (t₀ : ℂ))` into the coefficients (`\ref{prop:turan-exp-poly-shifts}`). -/
theorem complexExpPoly_time_shift {n : ℕ} (lam b : Fin n → ℂ) (t₀ t : ℝ) :
    complexExpPoly lam b (t₀ + t) =
      complexExpPoly lam (fun j => b j * Complex.exp (lam j * (t₀ : ℂ))) t := by
  rw [complexExpPoly_def, complexExpPoly_def]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hexp : lam j * ((t₀ + t : ℝ) : ℂ) = lam j * (t₀ : ℂ) + lam j * (t : ℂ) := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, mul_assoc]

/-- Subtracting an anchor time `t₀` rewrites `complexExpPoly lam b t` at the nonnegative offset
`t - t₀` with anchor-shifted coefficients (`\ref{prop:turan-exp-poly-shifts}`). -/
theorem complexExpPoly_time_sub {n : ℕ} (lam b : Fin n → ℂ) (t₀ t : ℝ) :
    complexExpPoly lam b t =
      complexExpPoly lam (fun j => b j * Complex.exp (lam j * (t₀ : ℂ))) (t - t₀) := by
  have hshift := complexExpPoly_time_shift lam b t₀ (t - t₀)
  rw [add_sub_cancel] at hshift
  exact hshift

/-- Shifting every frequency by a uniform complex constant `μ` factors out the scalar exponential
`Complex.exp (μ * (t : ℂ))` (`\ref{prop:turan-exp-poly-shifts}`). -/
theorem complexExpPoly_freq_shift {n : ℕ} (lam b : Fin n → ℂ) (μ : ℂ) (t : ℝ) :
    complexExpPoly (fun j => lam j + μ) b t =
      Complex.exp (μ * (t : ℂ)) * complexExpPoly lam b t := by
  rw [complexExpPoly_def, complexExpPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_mul, Complex.exp_add]
  ring

/-- Subtracting a uniform complex constant `μ` from every frequency factors out
`Complex.exp (-(μ * (t : ℂ)))` (`\ref{prop:turan-exp-poly-shifts}`). -/
theorem complexExpPoly_freq_sub {n : ℕ} (lam b : Fin n → ℂ) (μ : ℂ) (t : ℝ) :
    complexExpPoly (fun j => lam j - μ) b t =
      Complex.exp (-(μ * (t : ℂ))) * complexExpPoly lam b t := by
  have h := complexExpPoly_freq_shift lam b (-μ) t
  simpa [sub_eq_add_neg, neg_mul] using h

/-- Subtracting a real spectral shift `σ : ℝ` from every frequency scales the norm of
`TuranSecond.complexExpPoly` by `Real.exp (-σ * t)` (`\ref{prop:turan-exp-poly-shifts}`). -/
theorem norm_complexExpPoly_real_shift {n : ℕ} (lam b : Fin n → ℂ) (σ t : ℝ) :
    ‖complexExpPoly (fun j => lam j - (σ : ℂ)) b t‖ =
      Real.exp (-σ * t) * ‖complexExpPoly lam b t‖ := by
  rw [complexExpPoly_freq_sub, norm_mul, Complex.norm_exp]
  congr 2
  simp [neg_mul]

/-- Adding a real spectral shift `σ : ℝ` to every frequency scales the norm of
`TuranSecond.complexExpPoly` by `Real.exp (σ * t)` (`\ref{prop:turan-exp-poly-shifts}`). -/
theorem norm_complexExpPoly_real_add {n : ℕ} (lam b : Fin n → ℂ) (σ t : ℝ) :
    ‖complexExpPoly (fun j => lam j + (σ : ℂ)) b t‖ =
      Real.exp (σ * t) * ‖complexExpPoly lam b t‖ := by
  have h := norm_complexExpPoly_real_shift lam b (-σ) t
  simpa [sub_eq_add_neg] using h

/-- Shifting every frequency by a purely imaginary modulation `Complex.I * (ω : ℂ)` preserves the
pointwise norm of `TuranSecond.complexExpPoly` (`\ref{prop:turan-exp-poly-shifts}`). -/
theorem norm_complexExpPoly_imag_shift {n : ℕ} (lam b : Fin n → ℂ) (ω t : ℝ) :
    ‖complexExpPoly (fun j => lam j + Complex.I * (ω : ℂ)) b t‖ =
      ‖complexExpPoly lam b t‖ := by
  rw [complexExpPoly_freq_shift, norm_mul]
  have hexp : Complex.I * (ω : ℂ) * (t : ℂ) = (((ω * t : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Triangle-inequality spectral envelope for `TuranSecond.complexExpPoly`
(`\ref{prop:turan-exp-poly-shifts}`). -/
theorem norm_complexExpPoly_le_sum {n : ℕ} (lam b : Fin n → ℂ) (t : ℝ) :
    ‖complexExpPoly lam b t‖ ≤ ∑ j : Fin n, ‖b j‖ * Real.exp ((lam j).re * t) := by
  rw [complexExpPoly_def]
  refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, Complex.norm_exp]
  have hre : (lam j * (t : ℂ)).re = (lam j).re * t := by
    simp
  rw [hre]

/-- Uniform upper spectral bound: if `0 ≤ t` and every real part satisfies `(lam j).re ≤ σ`, then
`‖complexExpPoly lam b t‖ ≤ Real.exp (σ * t) * ∑ j : Fin n, ‖b j‖`
(`\ref{prop:turan-exp-poly-shifts}`). -/
theorem norm_complexExpPoly_le_of_re_le {n : ℕ} (lam b : Fin n → ℂ) {σ t : ℝ}
    (ht : 0 ≤ t) (hre : ∀ j : Fin n, (lam j).re ≤ σ) :
    ‖complexExpPoly lam b t‖ ≤ Real.exp (σ * t) * ∑ j : Fin n, ‖b j‖ := by
  refine (norm_complexExpPoly_le_sum lam b t).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_comm (Real.exp (σ * t)) ‖b j‖]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (b j))
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hre j) ht)

/-- For any nonempty frequency family (`0 < n`), subtracting the minimum real part `σ₀` makes every
shifted frequency have nonnegative real part while attaining real part `0` at a witness index `j₀`
(`\ref{prop:turan-exp-poly-shifts}`). -/
theorem exists_min_re_freq_shift {n : ℕ} (hn : 0 < n) (lam : Fin n → ℂ) :
    ∃ σ₀ : ℝ, (∃ j₀ : Fin n, (lam j₀).re = σ₀) ∧
      (∀ j : Fin n, 0 ≤ (lam j - (σ₀ : ℂ)).re) ∧
      ∀ b : Fin n → ℂ, ∀ t : ℝ,
        ‖complexExpPoly (fun j => lam j - (σ₀ : ℂ)) b t‖ =
          Real.exp (-σ₀ * t) * ‖complexExpPoly lam b t‖ := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  let σ₀ : ℝ := Finset.univ.inf' hne (fun j => (lam j).re)
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_inf' hne (fun j => (lam j).re)
  refine ⟨σ₀, ⟨j₀, hj₀.symm⟩, fun j => ?_, fun b t => norm_complexExpPoly_real_shift lam b σ₀ t⟩
  have hle : σ₀ ≤ (lam j).re := Finset.inf'_le (fun k => (lam k).re) (Finset.mem_univ j)
  simp [sub_nonneg, hle]

/-! ### Differentiation and compact-interval supremum attainment -/

private lemma hasDerivAt_single_mode (μ c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => c * Complex.exp (μ * (s : ℂ)))
      ((c * μ) * Complex.exp (μ * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun z : ℂ => μ * z) μ (t : ℂ) := by
    simpa using (hasDerivAt_id (t : ℂ)).const_mul μ
  have hexp_c : HasDerivAt (fun z : ℂ => Complex.exp (μ * z))
      (Complex.exp (μ * (t : ℂ)) * μ) (t : ℂ) :=
    (Complex.hasDerivAt_exp (μ * (t : ℂ))).comp (t : ℂ) hlin
  have hmul_c : HasDerivAt (fun z : ℂ => c * Complex.exp (μ * z))
      (c * (Complex.exp (μ * (t : ℂ)) * μ)) (t : ℂ) :=
    hexp_c.const_mul c
  have hreal : HasDerivAt (fun s : ℝ => c * Complex.exp (μ * (s : ℂ)))
      (c * (Complex.exp (μ * (t : ℂ)) * μ)) t :=
    hmul_c.comp_ofReal
  have hrew : c * (Complex.exp (μ * (t : ℂ)) * μ) = (c * μ) * Complex.exp (μ * (t : ℂ)) := by
    ring
  rwa [hrew] at hreal

/-- Exact real derivative formula for `TuranSecond.complexExpPoly`: differentiating with respect to
`t : ℝ` multiplies the `j`-th coefficient `b j` by its frequency `lam j`
(`\ref{prop:turan-exp-poly-regularity}`). -/
theorem hasDerivAt_complexExpPoly {n : ℕ} (lam b : Fin n → ℂ) (t : ℝ) :
    HasDerivAt (complexExpPoly lam b) (complexExpPoly lam (fun j => b j * lam j) t) t := by
  have hfn : complexExpPoly lam b =
      ∑ j : Fin n, fun s : ℝ => b j * Complex.exp (lam j * (s : ℂ)) := by
    ext s
    rw [complexExpPoly_def, Finset.sum_apply]
  rw [hfn, complexExpPoly_def]
  exact HasDerivAt.sum fun j _ => hasDerivAt_single_mode (lam j) (b j) t

/-- `TuranSecond.complexExpPoly` is differentiable at every point `t : ℝ`
(`\ref{prop:turan-exp-poly-regularity}`). -/
theorem differentiableAt_complexExpPoly {n : ℕ} (lam b : Fin n → ℂ) (t : ℝ) :
    DifferentiableAt ℝ (complexExpPoly lam b) t :=
  (hasDerivAt_complexExpPoly lam b t).differentiableAt

/-- `TuranSecond.complexExpPoly` is differentiable everywhere on `ℝ`
(`\ref{prop:turan-exp-poly-regularity}`). -/
theorem differentiable_complexExpPoly {n : ℕ} (lam b : Fin n → ℂ) :
    Differentiable ℝ (complexExpPoly lam b) :=
  fun t => differentiableAt_complexExpPoly lam b t

/-- Every complex exponential polynomial `t ↦ complexExpPoly lam b t` is continuous on `ℝ`
(`\ref{prop:turan-exp-poly-regularity}`). -/
theorem continuous_complexExpPoly {n : ℕ} (lam b : Fin n → ℂ) :
    Continuous (complexExpPoly lam b) :=
  (differentiable_complexExpPoly lam b).continuous

/-- `TuranSecond.complexExpPoly` is continuous on every subset `s : Set ℝ`
(`\ref{prop:turan-exp-poly-regularity}`). -/
theorem continuousOn_complexExpPoly {n : ℕ} (lam b : Fin n → ℂ) (s : Set ℝ) :
    ContinuousOn (complexExpPoly lam b) s :=
  (continuous_complexExpPoly lam b).continuousOn

/-- The real norm `t ↦ ‖complexExpPoly lam b t‖` is continuous on `ℝ`
(`\ref{prop:turan-exp-poly-regularity}`). -/
theorem continuous_norm_complexExpPoly {n : ℕ} (lam b : Fin n → ℂ) :
    Continuous (fun t : ℝ => ‖complexExpPoly lam b t‖) :=
  (continuous_complexExpPoly lam b).norm

/-- Pointwise `deriv` formula for `TuranSecond.complexExpPoly`
(`\ref{prop:turan-exp-poly-regularity}`). -/
theorem deriv_complexExpPoly {n : ℕ} (lam b : Fin n → ℂ) (t : ℝ) :
    deriv (complexExpPoly lam b) t = complexExpPoly lam (fun j => b j * lam j) t :=
  (hasDerivAt_complexExpPoly lam b t).deriv

/-- Iterated `k`-th derivative formula for `TuranSecond.complexExpPoly`: differentiating `k` times
multiplies each coefficient `b j` by `(lam j) ^ k` (`\ref{prop:turan-exp-poly-regularity}`). -/
theorem iteratedDeriv_complexExpPoly {n : ℕ} (lam b : Fin n → ℂ) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (complexExpPoly lam b) t =
      complexExpPoly lam (fun j => b j * (lam j) ^ k) t := by
  induction k generalizing b t with
  | zero =>
    simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (complexExpPoly lam b) =
        complexExpPoly lam (fun j => b j * (lam j) ^ k) :=
      funext (ih b)
    rw [hfun, deriv_complexExpPoly]
    refine complexExpPoly_congr (fun _ => rfl) (fun j => ?_) t
    rw [pow_succ, mul_assoc]

/-- The image of any compact interval `Set.Icc a (a + d)` under `t ↦ ‖complexExpPoly lam b t‖` is
bounded above in `ℝ` (`\ref{prop:turan-exp-poly-regularity}`). -/
theorem bddAbove_norm_complexExpPoly_image_Icc {n : ℕ} (lam b : Fin n → ℂ) (a d : ℝ) :
    BddAbove ((fun t : ℝ => ‖complexExpPoly lam b t‖) '' Set.Icc a (a + d)) :=
  isCompact_Icc.bddAbove_image (continuous_norm_complexExpPoly lam b).continuousOn

/-- On any nonempty compact interval `Set.Icc a (a + d)` (`0 ≤ d`), the continuous function
`t ↦ ‖complexExpPoly lam b t‖` attains its maximum at a point `tₘ ∈ Set.Icc a (a + d)`
(`\ref{prop:turan-exp-poly-regularity}`). -/
theorem exists_mem_Icc_isGreatest_norm_complexExpPoly {n : ℕ} (lam b : Fin n → ℂ)
    {a d : ℝ} (hd : 0 ≤ d) :
    ∃ tₘ ∈ Set.Icc a (a + d),
      IsGreatest ((fun t : ℝ => ‖complexExpPoly lam b t‖) '' Set.Icc a (a + d))
        ‖complexExpPoly lam b tₘ‖ := by
  have hne : (Set.Icc a (a + d)).Nonempty := Set.nonempty_Icc.mpr (by linarith)
  obtain ⟨tₘ, htₘ, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn hne (continuous_norm_complexExpPoly lam b).continuousOn
  refine ⟨tₘ, htₘ, ⟨⟨tₘ, htₘ, rfl⟩, ?_⟩⟩
  rintro _ ⟨t, ht, rfl⟩
  exact hmax ht

/-- On any nonempty compact interval `Set.Icc a (a + d)` (`0 ≤ d`), the supremum `sSup` of
`t ↦ ‖complexExpPoly lam b t‖` over `Set.Icc a (a + d)` is attained at an interior or boundary
point `tₘ ∈ Set.Icc a (a + d)` (`\ref{prop:turan-exp-poly-regularity}`). -/
theorem exists_mem_Icc_norm_complexExpPoly_eq_sSup {n : ℕ} (lam b : Fin n → ℂ)
    {a d : ℝ} (hd : 0 ≤ d) :
    ∃ tₘ ∈ Set.Icc a (a + d),
      ‖complexExpPoly lam b tₘ‖ =
        sSup ((fun t : ℝ => ‖complexExpPoly lam b t‖) '' Set.Icc a (a + d)) := by
  obtain ⟨tₘ, htₘ, hgreat⟩ := exists_mem_Icc_isGreatest_norm_complexExpPoly lam b hd
  have hne : ((fun t : ℝ => ‖complexExpPoly lam b t‖) '' Set.Icc a (a + d)).Nonempty :=
    ⟨‖complexExpPoly lam b tₘ‖, tₘ, htₘ, rfl⟩
  exact ⟨tₘ, htₘ, (hgreat.isLUB.csSup_eq hne).symm⟩

/-- Every value `‖complexExpPoly lam b t‖` for `t ∈ Set.Icc a (a + d)` is bounded above by the
interval `sSup` (`\ref{prop:turan-exp-poly-regularity}`). -/
theorem norm_complexExpPoly_le_sSup_Icc {n : ℕ} (lam b : Fin n → ℂ)
    {a d t : ℝ} (ht : t ∈ Set.Icc a (a + d)) :
    ‖complexExpPoly lam b t‖ ≤
      sSup ((fun s : ℝ => ‖complexExpPoly lam b s‖) '' Set.Icc a (a + d)) :=
  le_csSup (bddAbove_norm_complexExpPoly_image_Icc lam b a d) ⟨t, ht, rfl⟩

/-- When `0 ≤ d`, the supremum of `t ↦ ‖complexExpPoly lam b t‖` on `Set.Icc a (a + d)` is
nonnegative (`\ref{prop:turan-exp-poly-regularity}`). -/
theorem sSup_norm_complexExpPoly_Icc_nonneg {n : ℕ} (lam b : Fin n → ℂ)
    {a d : ℝ} (hd : 0 ≤ d) :
    0 ≤ sSup ((fun t : ℝ => ‖complexExpPoly lam b t‖) '' Set.Icc a (a + d)) := by
  have ha : a ∈ Set.Icc a (a + d) := ⟨le_rfl, by linarith⟩
  exact (norm_nonneg (complexExpPoly lam b a)).trans (norm_complexExpPoly_le_sSup_Icc lam b ha)

/-- On a nonempty compact interval `Set.Icc a (a + d)` (`0 ≤ d`), the `sSup` of
`‖complexExpPoly lam b ·‖` is at most `M` if and only if every point of `Set.Icc a (a + d)`
satisfies `‖complexExpPoly lam b t‖ ≤ M` (`\ref{prop:turan-exp-poly-regularity}`). -/
theorem sSup_norm_complexExpPoly_Icc_le_iff {n : ℕ} (lam b : Fin n → ℂ)
    {a d M : ℝ} (hd : 0 ≤ d) :
    sSup ((fun t : ℝ => ‖complexExpPoly lam b t‖) '' Set.Icc a (a + d)) ≤ M ↔
      ∀ t ∈ Set.Icc a (a + d), ‖complexExpPoly lam b t‖ ≤ M := by
  have hne : ((fun t : ℝ => ‖complexExpPoly lam b t‖) '' Set.Icc a (a + d)).Nonempty :=
    ⟨‖complexExpPoly lam b a‖, a, ⟨le_rfl, by linarith⟩, rfl⟩
  constructor
  · intro hM t ht
    exact (norm_complexExpPoly_le_sSup_Icc lam b ht).trans hM
  · intro hM
    refine csSup_le hne ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hM t ht

/-- Time-translation invariance of the compact-interval supremum norm: the `sSup` of
`‖complexExpPoly lam b ·‖` on `Set.Icc (t₀ + a) (t₀ + a + d)` equals the `sSup` on
`Set.Icc a (a + d)` after absorbing `Complex.exp (lam j * (t₀ : ℂ))` into the coefficients
(`\ref{prop:turan-exp-poly-regularity}`). -/
theorem sSup_norm_complexExpPoly_time_shift {n : ℕ} (lam b : Fin n → ℂ) (t₀ a d : ℝ) :
    sSup ((fun t : ℝ => ‖complexExpPoly lam b t‖) '' Set.Icc (t₀ + a) (t₀ + a + d)) =
      sSup ((fun s : ℝ =>
        ‖complexExpPoly lam (fun j => b j * Complex.exp (lam j * (t₀ : ℂ))) s‖) ''
          Set.Icc a (a + d)) := by
  congr 1
  ext y
  constructor
  · rintro ⟨t, ⟨ht₁, ht₂⟩, rfl⟩
    refine ⟨t - t₀, ⟨by linarith, by linarith⟩, ?_⟩
    dsimp only
    rw [← complexExpPoly_time_sub]
  · rintro ⟨s, ⟨hs₁, hs₂⟩, rfl⟩
    refine ⟨t₀ + s, ⟨by linarith, by linarith⟩, ?_⟩
    dsimp only
    rw [complexExpPoly_time_shift]

/-! ### Arithmetic-progression discretization and exponential node modulus laws -/

/-- At zero step `h = 0`, every sampling node equals `1`
(`\ref{thm:turan-discretization-bridge}`). -/
@[simp]
theorem expSampleNode_zero_step {n : ℕ} (lam : Fin n → ℂ) (j : Fin n) :
    expSampleNode lam 0 j = 1 := by
  rw [expSampleNode_def]
  simp

/-- For the zero frequency vector, every sampling node equals `1`
(`\ref{thm:turan-discretization-bridge}`). -/
@[simp]
theorem expSampleNode_zero_freq {n : ℕ} (h : ℝ) (j : Fin n) :
    expSampleNode (0 : Fin n → ℂ) h j = 1 := by
  rw [expSampleNode_def]
  simp

/-- Additive step sizes multiply exponential sampling nodes
(`\ref{thm:turan-discretization-bridge}`). -/
theorem expSampleNode_add_step {n : ℕ} (lam : Fin n → ℂ) (h₁ h₂ : ℝ) (j : Fin n) :
    expSampleNode lam (h₁ + h₂) j = expSampleNode lam h₁ j * expSampleNode lam h₂ j := by
  rw [expSampleNode_def, expSampleNode_def, expSampleNode_def, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Raising `expSampleNode lam h j` to a natural exponent `ν : ℕ` evaluates the exponential mode at
`((ν : ℝ) * h)` (`\ref{thm:turan-discretization-bridge}`). -/
theorem expSampleNode_pow {n : ℕ} (lam : Fin n → ℂ) (h : ℝ) (j : Fin n) (ν : ℕ) :
    (expSampleNode lam h j) ^ ν = Complex.exp (lam j * (((ν : ℝ) * h : ℝ) : ℂ)) := by
  rw [expSampleNode_def, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Reindexing frequencies by `σ` permutes `TuranSecond.expSampleNode` accordingly
(`\ref{thm:turan-discretization-bridge}`). -/
theorem expSampleNode_perm {n : ℕ} (lam : Fin n → ℂ) (σ : Equiv.Perm (Fin n))
    (h : ℝ) (j : Fin n) :
    expSampleNode (lam ∘ σ) h j = expSampleNode lam h (σ j) :=
  rfl

/-- Shifting frequencies by `μ` multiplies each `TuranSecond.expSampleNode` by
`Complex.exp (μ * (h : ℂ))` (`\ref{thm:turan-discretization-bridge}`). -/
theorem expSampleNode_freq_shift {n : ℕ} (lam : Fin n → ℂ) (μ : ℂ) (h : ℝ) (j : Fin n) :
    expSampleNode (fun k => lam k + μ) h j =
      Complex.exp (μ * (h : ℂ)) * expSampleNode lam h j := by
  rw [expSampleNode_def, expSampleNode_def, add_mul, Complex.exp_add, mul_comm]

/-- **Arithmetic-Progression Discretization Bridge.**
Evaluating `complexExpPoly lam b` at an integer multiple `(ν : ℝ) * h` of a real step `h` yields
the exact discrete complex power sum `∑ j : Fin n, b j * (expSampleNode lam h j) ^ ν`
(`\ref{thm:turan-discretization-bridge}`). -/
theorem complexExpPoly_nat_mul_step {n : ℕ} (lam b : Fin n → ℂ) (h : ℝ) (ν : ℕ) :
    complexExpPoly lam b ((ν : ℝ) * h) =
      ∑ j : Fin n, b j * (expSampleNode lam h j) ^ ν := by
  rw [complexExpPoly_def]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [expSampleNode_pow]

/-- Anchored arithmetic-progression discretization: evaluating `complexExpPoly lam b` at
`t₀ + (ν : ℝ) * h` yields the discrete power sum with anchor-shifted coefficients
`b j * Complex.exp (lam j * (t₀ : ℂ))` and nodes `expSampleNode lam h j`
(`\ref{thm:turan-discretization-bridge}`). -/
theorem complexExpPoly_add_nat_mul_step {n : ℕ} (lam b : Fin n → ℂ)
    (t₀ h : ℝ) (ν : ℕ) :
    complexExpPoly lam b (t₀ + (ν : ℝ) * h) =
      ∑ j : Fin n,
        (b j * Complex.exp (lam j * (t₀ : ℂ))) * (expSampleNode lam h j) ^ ν := by
  rw [complexExpPoly_time_shift, complexExpPoly_nat_mul_step]

/-- Every exponential sampling node `expSampleNode lam h j` is nonzero in `ℂ`
(`\ref{thm:turan-discretization-bridge}`). -/
theorem expSampleNode_ne_zero {n : ℕ} (lam : Fin n → ℂ) (h : ℝ) (j : Fin n) :
    expSampleNode lam h j ≠ 0 := by
  rw [expSampleNode_def]
  exact Complex.exp_ne_zero (lam j * (h : ℂ))

/-- Exact modulus law for `TuranSecond.expSampleNode`:
`‖expSampleNode lam h j‖ = Real.exp ((lam j).re * h)` (`\ref{thm:turan-discretization-bridge}`). -/
theorem norm_expSampleNode {n : ℕ} (lam : Fin n → ℂ) (h : ℝ) (j : Fin n) :
    ‖expSampleNode lam h j‖ = Real.exp ((lam j).re * h) := by
  rw [expSampleNode_def, Complex.norm_exp]
  congr 1
  simp

/-- If the step size `h` and real part `(lam j).re` are both nonnegative, then the sampling node
`expSampleNode lam h j` has modulus at least `1` (`\ref{thm:turan-discretization-bridge}`). -/
theorem one_le_norm_expSampleNode_of_nonneg_re {n : ℕ} {lam : Fin n → ℂ} {h : ℝ} {j : Fin n}
    (hh : 0 ≤ h) (hre : 0 ≤ (lam j).re) :
    1 ≤ ‖expSampleNode lam h j‖ := by
  rw [norm_expSampleNode]
  exact Real.one_le_exp (mul_nonneg hre hh)

/-- Dual unit-disk modulus bound: if `0 ≤ h` and `(lam j).re ≤ 0`, then
`‖expSampleNode lam h j‖ ≤ 1` (`\ref{thm:turan-discretization-bridge}`). -/
theorem norm_expSampleNode_le_one_of_nonpos_re {n : ℕ} {lam : Fin n → ℂ} {h : ℝ} {j : Fin n}
    (hh : 0 ≤ h) (hre : (lam j).re ≤ 0) :
    ‖expSampleNode lam h j‖ ≤ 1 := by
  rw [norm_expSampleNode]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hre hh)

/-- If `0 ≤ h` and the real parts `(lam j).re` are ordered nonincreasingly (`Antitone`), then the
node moduli `‖expSampleNode lam h j‖` are likewise `Antitone`
(`\ref{thm:turan-discretization-bridge}`). -/
theorem antitone_norm_expSampleNode {n : ℕ} {lam : Fin n → ℂ} {h : ℝ}
    (hh : 0 ≤ h) (hanti : Antitone (fun j : Fin n => (lam j).re)) :
    Antitone (fun j : Fin n => ‖expSampleNode lam h j‖) := by
  intro i j hij
  dsimp only
  rw [norm_expSampleNode, norm_expSampleNode]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hanti hij) hh)

/-- If `0 ≤ h` and the real parts `(lam j).re` are ordered nondecreasingly (`Monotone`), then the
node moduli `‖expSampleNode lam h j‖` are likewise `Monotone`
(`\ref{thm:turan-discretization-bridge}`). -/
theorem monotone_norm_expSampleNode {n : ℕ} {lam : Fin n → ℂ} {h : ℝ}
    (hh : 0 ≤ h) (hmono : Monotone (fun j : Fin n => (lam j).re)) :
    Monotone (fun j : Fin n => ‖expSampleNode lam h j‖) := by
  intro i j hij
  dsimp only
  rw [norm_expSampleNode, norm_expSampleNode]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hmono hij) hh)

/-! ### The Turán–Montgomery interval sampling grid on `[a, a + d]` -/

/-- The Turán–Montgomery integer sampling offset `m = ⌊a * n / d⌋₊` associated with interval start
`a : ℝ`, positive length `d : ℝ`, and term count `n : ℕ` (`\ref{def:turan-sampling-grid}`). -/
noncomputable def expSampleOffset (a d : ℝ) (n : ℕ) : ℕ :=
  Nat.floor (a * (n : ℝ) / d)

/-- Definitional formula for `TuranSecond.expSampleOffset` (`\ref{def:turan-sampling-grid}`). -/
theorem expSampleOffset_def (a d : ℝ) (n : ℕ) :
    expSampleOffset a d n = Nat.floor (a * (n : ℝ) / d) :=
  rfl

/-- The Turán–Montgomery arithmetic-progression step size
`h = (a + d) / (expSampleOffset a d n + n)` placing `ν * h` inside `[a, a + d]` for all
`ν ∈ [m + 1, m + n]` with `m + n` aligned at the right endpoint `a + d`
(`\ref{def:turan-sampling-grid}`). -/
noncomputable def expSampleStep (a d : ℝ) (n : ℕ) : ℝ :=
  (a + d) / ((expSampleOffset a d n + n : ℕ) : ℝ)

/-- Definitional formula for `TuranSecond.expSampleStep` (`\ref{def:turan-sampling-grid}`). -/
theorem expSampleStep_def (a d : ℝ) (n : ℕ) :
    expSampleStep a d n = (a + d) / ((expSampleOffset a d n + n : ℕ) : ℝ) :=
  rfl

/-- At `a = 0`, the sampling offset `expSampleOffset 0 d n` vanishes
(`\ref{thm:turan-sampling-grid-bounds}`). -/
@[simp]
theorem expSampleOffset_zero_left (d : ℝ) (n : ℕ) :
    expSampleOffset 0 d n = 0 := by
  rw [expSampleOffset_def]
  simp

/-- For `n = 0`, the sampling offset `expSampleOffset a d 0` vanishes
(`\ref{thm:turan-sampling-grid-bounds}`). -/
@[simp]
theorem expSampleOffset_zero_right (a d : ℝ) :
    expSampleOffset a d 0 = 0 := by
  rw [expSampleOffset_def]
  simp

/-- At `a = 0`, the step size simplifies to the uniform partition step `d / n`
(`\ref{thm:turan-sampling-grid-bounds}`). -/
theorem expSampleStep_zero_left (d : ℝ) (n : ℕ) :
    expSampleStep 0 d n = d / (n : ℝ) := by
  rw [expSampleStep_def, expSampleOffset_zero_left]
  simp

/-- Floor upper bound `(expSampleOffset a d n : ℝ) ≤ a * n / d` whenever `0 ≤ a` and `0 < d`
(`\ref{thm:turan-sampling-grid-bounds}`). -/
theorem expSampleOffset_le_mul_div {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (n : ℕ) :
    (expSampleOffset a d n : ℝ) ≤ a * (n : ℝ) / d := by
  rw [expSampleOffset_def]
  exact Nat.floor_le (div_nonneg (mul_nonneg ha (Nat.cast_nonneg n)) hd.le)

/-- Strict floor lower bound `a * n / d < (expSampleOffset a d n : ℝ) + 1`
(`\ref{thm:turan-sampling-grid-bounds}`). -/
theorem mul_div_lt_expSampleOffset_add_one (a d : ℝ) (n : ℕ) :
    a * (n : ℝ) / d < (expSampleOffset a d n : ℝ) + 1 := by
  rw [expSampleOffset_def]
  exact Nat.lt_floor_add_one (a * (n : ℝ) / d)

/-- Positivity of the Turán–Montgomery sampling step `expSampleStep a d n` for `0 ≤ a`, `0 < d`,
and `0 < n` (`\ref{thm:turan-sampling-grid-bounds}`). -/
theorem expSampleStep_pos {a d : ℝ} {n : ℕ} (ha : 0 ≤ a) (hd : 0 < d) (hn : 0 < n) :
    0 < expSampleStep a d n := by
  rw [expSampleStep_def]
  have hnum : 0 < a + d := by linarith
  have hden_nat : 0 < expSampleOffset a d n + n := Nat.add_pos_right _ hn
  have hden : 0 < ((expSampleOffset a d n + n : ℕ) : ℝ) := Nat.cast_pos.mpr hden_nat
  exact div_pos hnum hden

/-- The Turán–Montgomery step size is always at least the uniform grid spacing `d / n`
(`\ref{thm:turan-sampling-grid-bounds}`). -/
theorem div_le_expSampleStep {a d : ℝ} {n : ℕ} (ha : 0 ≤ a) (hd : 0 < d) (hn : 0 < n) :
    d / (n : ℝ) ≤ expSampleStep a d n := by
  rw [expSampleStep_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden_pos : 0 < ((expSampleOffset a d n + n : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.add_pos_right _ hn)
  rw [div_le_div_iff₀ hn_pos hden_pos]
  have hm : (expSampleOffset a d n : ℝ) * d ≤ a * (n : ℝ) :=
    (le_div_iff₀ hd).mp (expSampleOffset_le_mul_div ha hd n)
  push_cast
  linarith

/-- The arithmetic-progression sample points `ν ↦ (ν : ℝ) * expSampleStep a d n` are strictly
increasing in `ν : ℕ` (`\ref{thm:turan-sampling-grid-bounds}`). -/
theorem strictMono_sample_point {a d : ℝ} {n : ℕ} (ha : 0 ≤ a) (hd : 0 < d) (hn : 0 < n) :
    StrictMono (fun ν : ℕ => (ν : ℝ) * expSampleStep a d n) := by
  intro ν₁ ν₂ hlt
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt) (expSampleStep_pos ha hd hn)

/-- The Turán exponent window `Finset.Icc (expSampleOffset a d n + 1) (expSampleOffset a d n + n)`
contains exactly `n` consecutive integers (`\ref{thm:turan-sampling-grid-bounds}`). -/
theorem card_sample_index_Icc (a d : ℝ) (n : ℕ) :
    (Finset.Icc (expSampleOffset a d n + 1) (expSampleOffset a d n + n)).card = n := by
  rw [Nat.card_Icc]
  omega

/-- Every sample point `(ν : ℝ) * expSampleStep a d n` for
`ν ∈ Finset.Icc (expSampleOffset a d n + 1) (expSampleOffset a d n + n)` lies strictly above `a`
and at most `a + d`, i.e. in `Set.Ioc a (a + d)` (`\ref{thm:turan-sampling-grid-bounds}`). -/
theorem sample_point_mem_Ioc {a d : ℝ} {n : ℕ} (ha : 0 ≤ a) (hd : 0 < d) (hn : 0 < n) :
    ∀ ν ∈ Finset.Icc (expSampleOffset a d n + 1) (expSampleOffset a d n + n),
      ((ν : ℝ) * expSampleStep a d n) ∈ Set.Ioc a (a + d) := by
  intro ν hν
  rw [Finset.mem_Icc] at hν
  rcases hν with ⟨hlo, hhi⟩
  set m : ℕ := expSampleOffset a d n
  have hden_pos : 0 < ((m + n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.add_pos_right m hn)
  have hstep_pos : 0 < expSampleStep a d n := expSampleStep_pos ha hd hn
  have hfloor : a * (n : ℝ) < ((m : ℝ) + 1) * d :=
    (div_lt_iff₀ hd).mp (mul_div_lt_expSampleOffset_add_one a d n)
  have hfirst_gt : a < ((m + 1 : ℕ) : ℝ) * expSampleStep a d n := by
    rw [expSampleStep_def, mul_div_assoc', lt_div_iff₀ hden_pos]
    push_cast
    have hgap :
        ((m : ℝ) + 1) * (a + d) - a * ((m : ℝ) + (n : ℝ)) =
          a + (((m : ℝ) + 1) * d - a * (n : ℝ)) := by
      ring
    linarith
  have hlo_mul :
      ((m + 1 : ℕ) : ℝ) * expSampleStep a d n ≤ (ν : ℝ) * expSampleStep a d n :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlo) hstep_pos.le
  have hhi_mul :
      (ν : ℝ) * expSampleStep a d n ≤ ((m + n : ℕ) : ℝ) * expSampleStep a d n :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hhi) hstep_pos.le
  have htop_eq : ((m + n : ℕ) : ℝ) * expSampleStep a d n = a + d := by
    rw [expSampleStep_def]
    exact mul_div_cancel₀ (a + d) hden_pos.ne'
  exact ⟨lt_of_lt_of_le hfirst_gt hlo_mul, hhi_mul.trans_eq htop_eq⟩

/-- **Turán–Montgomery Grid Inclusion.**
For all `0 ≤ a`, `0 < d`, and `0 < n`, every sample point `(ν : ℝ) * expSampleStep a d n` with
`ν ∈ Finset.Icc (expSampleOffset a d n + 1) (expSampleOffset a d n + n)` lies in the compact
target interval `Set.Icc a (a + d)` (`\ref{thm:turan-sampling-grid-bounds}`). -/
theorem sample_point_mem_Icc {a d : ℝ} {n : ℕ} (ha : 0 ≤ a) (hd : 0 < d) (hn : 0 < n) :
    ∀ ν ∈ Finset.Icc (expSampleOffset a d n + 1) (expSampleOffset a d n + n),
      ((ν : ℝ) * expSampleStep a d n) ∈ Set.Icc a (a + d) := by
  intro ν hν
  exact Set.Ioc_subset_Icc_self (sample_point_mem_Ioc ha hd hn ν hν)

/-- General `k`-multiple ratio comparison: for `0 ≤ a`, `0 < d`, `0 < n`, and `0 < k`,
`d / (a + k * d) ≤ n / (expSampleOffset a d n + k * n)` (`\ref{thm:turan-sampling-grid-bounds}`). -/
theorem interval_ratio_mul_le_sample_ratio {a d : ℝ} {n k : ℕ}
    (ha : 0 ≤ a) (hd : 0 < d) (hn : 0 < n) (hk : 0 < k) :
    d / (a + (k : ℝ) * d) ≤ (n : ℝ) / ((expSampleOffset a d n + k * n : ℕ) : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have had_pos : 0 < a + (k : ℝ) * d := add_pos_of_nonneg_of_pos ha (mul_pos hk_pos hd)
  have hkn_pos : 0 < k * n := Nat.mul_pos hk hn
  have hden_pos : 0 < ((expSampleOffset a d n + k * n : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.add_pos_right _ hkn_pos)
  rw [div_le_div_iff₀ had_pos hden_pos]
  have hm : (expSampleOffset a d n : ℝ) * d ≤ a * (n : ℝ) :=
    (le_div_iff₀ hd).mp (expSampleOffset_le_mul_div ha hd n)
  calc
    d * ((expSampleOffset a d n + k * n : ℕ) : ℝ)
        = (expSampleOffset a d n : ℝ) * d + (k : ℝ) * (n : ℝ) * d := by
          push_cast
          ring
    _ ≤ a * (n : ℝ) + (k : ℝ) * (n : ℝ) * d := by linarith
    _ = (n : ℝ) * (a + (k : ℝ) * d) := by ring

/-- **Turán First-Theorem Ratio Bound.**
For `0 ≤ a`, `0 < d`, and `0 < n`, the discrete exponent ratio `n / (m + n)` dominates the
geometric interval ratio `d / (a + d)` (`\ref{thm:turan-sampling-grid-bounds}`). -/
theorem interval_ratio_le_sample_ratio {a d : ℝ} {n : ℕ}
    (ha : 0 ≤ a) (hd : 0 < d) (hn : 0 < n) :
    d / (a + d) ≤ (n : ℝ) / ((expSampleOffset a d n + n : ℕ) : ℝ) := by
  simpa using interval_ratio_mul_le_sample_ratio (k := 1) ha hd hn Nat.one_pos

/-- **Turán Second-Theorem Ratio Bound.**
For `0 ≤ a`, `0 < d`, and `0 < n`, the discrete exponent ratio `n / (m + 2 * n)` dominates the
geometric interval ratio `d / (a + 2 * d)` (`\ref{thm:turan-sampling-grid-bounds}`). -/
theorem interval_ratio_two_le_sample_ratio {a d : ℝ} {n : ℕ}
    (ha : 0 ≤ a) (hd : 0 < d) (hn : 0 < n) :
    d / (a + 2 * d) ≤ (n : ℝ) / ((expSampleOffset a d n + 2 * n : ℕ) : ℝ) := by
  simpa using interval_ratio_mul_le_sample_ratio (k := 2) ha hd hn Nat.two_pos

/-! ### General anchored interval sampling relative to `t₀ ≤ a` -/

/-- Positivity of the anchored sampling step `expSampleStep (a - t₀) d n` whenever `t₀ ≤ a`,
`0 < d`, and `0 < n` (`\ref{cor:turan-shifted-sampling-grid}`). -/
theorem expSampleStep_sub_pos {t₀ a d : ℝ} {n : ℕ}
    (ht₀ : t₀ ≤ a) (hd : 0 < d) (hn : 0 < n) :
    0 < expSampleStep (a - t₀) d n :=
  expSampleStep_pos (sub_nonneg.mpr ht₀) hd hn

/-- Relative to any anchor `t₀ ≤ a`, every shifted sample point
`t₀ + (ν : ℝ) * expSampleStep (a - t₀) d n` for
`ν ∈ Finset.Icc (expSampleOffset (a - t₀) d n + 1) (expSampleOffset (a - t₀) d n + n)` lies in
`Set.Icc a (a + d)` (`\ref{cor:turan-shifted-sampling-grid}`). -/
theorem shifted_sample_point_mem_Icc {t₀ a d : ℝ} {n : ℕ}
    (ht₀ : t₀ ≤ a) (hd : 0 < d) (hn : 0 < n) :
    ∀ ν ∈ Finset.Icc (expSampleOffset (a - t₀) d n + 1) (expSampleOffset (a - t₀) d n + n),
      t₀ + (ν : ℝ) * expSampleStep (a - t₀) d n ∈ Set.Icc a (a + d) := by
  intro ν hν
  have hmem := sample_point_mem_Icc (sub_nonneg.mpr ht₀) hd hn ν hν
  rcases hmem with ⟨hlo, hhi⟩
  exact ⟨by linarith, by linarith⟩

/-- Anchored Turán First-Theorem ratio comparison relative to `t₀ ≤ a`:
`d / (a - t₀ + d) ≤ n / (expSampleOffset (a - t₀) d n + n)`
(`\ref{cor:turan-shifted-sampling-grid}`). -/
theorem shifted_interval_ratio_le_sample_ratio {t₀ a d : ℝ} {n : ℕ}
    (ht₀ : t₀ ≤ a) (hd : 0 < d) (hn : 0 < n) :
    d / (a - t₀ + d) ≤ (n : ℝ) / ((expSampleOffset (a - t₀) d n + n : ℕ) : ℝ) :=
  interval_ratio_le_sample_ratio (sub_nonneg.mpr ht₀) hd hn

/-- Anchored Turán Second-Theorem ratio comparison relative to `t₀ ≤ a`:
`d / (a - t₀ + 2 * d) ≤ n / (expSampleOffset (a - t₀) d n + 2 * n)`
(`\ref{cor:turan-shifted-sampling-grid}`). -/
theorem shifted_interval_ratio_two_le_sample_ratio {t₀ a d : ℝ} {n : ℕ}
    (ht₀ : t₀ ≤ a) (hd : 0 < d) (hn : 0 < n) :
    d / (a - t₀ + 2 * d) ≤ (n : ℝ) / ((expSampleOffset (a - t₀) d n + 2 * n : ℕ) : ℝ) :=
  interval_ratio_two_le_sample_ratio (sub_nonneg.mpr ht₀) hd hn

/-- Every discretized power sum on the Turán–Montgomery grid is bounded above by the supremum norm
of `complexExpPoly lam b` on `Set.Icc a (a + d)` (`\ref{cor:turan-shifted-sampling-grid}`). -/
theorem norm_power_sum_le_sSup_Icc {n : ℕ} (lam b : Fin n → ℂ) {a d : ℝ}
    (ha : 0 ≤ a) (hd : 0 < d) (hn : 0 < n) {ν : ℕ}
    (hν : ν ∈ Finset.Icc (expSampleOffset a d n + 1) (expSampleOffset a d n + n)) :
    ‖∑ j : Fin n, b j * (expSampleNode lam (expSampleStep a d n) j) ^ ν‖ ≤
      sSup ((fun t : ℝ => ‖complexExpPoly lam b t‖) '' Set.Icc a (a + d)) := by
  rw [← complexExpPoly_nat_mul_step]
  exact norm_complexExpPoly_le_sSup_Icc lam b (sample_point_mem_Icc ha hd hn ν hν)

/-- Every anchor-shifted discretized power sum on `[a, a + d]` relative to `t₀ ≤ a` is bounded
above by the supremum norm of `complexExpPoly lam b` on `Set.Icc a (a + d)`
(`\ref{cor:turan-shifted-sampling-grid}`). -/
theorem norm_shifted_power_sum_le_sSup_Icc {n : ℕ} (lam b : Fin n → ℂ) {t₀ a d : ℝ}
    (ht₀ : t₀ ≤ a) (hd : 0 < d) (hn : 0 < n) {ν : ℕ}
    (hν : ν ∈ Finset.Icc (expSampleOffset (a - t₀) d n + 1)
      (expSampleOffset (a - t₀) d n + n)) :
    ‖∑ j : Fin n,
        (b j * Complex.exp (lam j * (t₀ : ℂ))) *
          (expSampleNode lam (expSampleStep (a - t₀) d n) j) ^ ν‖ ≤
      sSup ((fun t : ℝ => ‖complexExpPoly lam b t‖) '' Set.Icc a (a + d)) := by
  rw [← complexExpPoly_add_nat_mul_step]
  exact norm_complexExpPoly_le_sSup_Icc lam b (shifted_sample_point_mem_Icc ht₀ hd hn ν hν)

/-- Origin-anchored discrete-to-continuous transfer: any lower bound `B` on the `ν`-th grid power
sum (`ν ∈ [m + 1, m + n]`) produces both a concrete point `t ∈ Set.Icc a (a + d)` with
`B ≤ ‖complexExpPoly lam b t‖` and the interval supremum bound `B ≤ sSup ...`
(`\ref{cor:turan-shifted-sampling-grid}`). -/
theorem exists_mem_Icc_of_origin_power_sum_bound {n : ℕ} (lam b : Fin n → ℂ)
    {a d B : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (hn : 0 < n) {ν : ℕ}
    (hν : ν ∈ Finset.Icc (expSampleOffset a d n + 1) (expSampleOffset a d n + n))
    (hB : B ≤ ‖∑ j : Fin n, b j * (expSampleNode lam (expSampleStep a d n) j) ^ ν‖) :
    (∃ t ∈ Set.Icc a (a + d), B ≤ ‖complexExpPoly lam b t‖) ∧
      B ≤ sSup ((fun t : ℝ => ‖complexExpPoly lam b t‖) '' Set.Icc a (a + d)) := by
  refine ⟨⟨(ν : ℝ) * expSampleStep a d n, sample_point_mem_Icc ha hd hn ν hν, ?_⟩,
    hB.trans (norm_power_sum_le_sSup_Icc lam b ha hd hn hν)⟩
  rwa [complexExpPoly_nat_mul_step]

/-- General `t₀`-anchored discrete-to-continuous transfer: any lower bound `B` on the `ν`-th
anchor-shifted grid power sum (`ν ∈ [m + 1, m + n]`, `t₀ ≤ a`) produces both an explicit witness
`t ∈ Set.Icc a (a + d)` with `B ≤ ‖complexExpPoly lam b t‖` and the interval supremum bound
(`\ref{cor:turan-shifted-sampling-grid}`). -/
theorem exists_mem_Icc_of_discrete_power_sum_bound {n : ℕ} (lam b : Fin n → ℂ)
    {t₀ a d B : ℝ} (ht₀ : t₀ ≤ a) (hd : 0 < d) (hn : 0 < n) {ν : ℕ}
    (hν : ν ∈ Finset.Icc (expSampleOffset (a - t₀) d n + 1)
      (expSampleOffset (a - t₀) d n + n))
    (hB : B ≤ ‖∑ j : Fin n,
      (b j * Complex.exp (lam j * (t₀ : ℂ))) *
        (expSampleNode lam (expSampleStep (a - t₀) d n) j) ^ ν‖) :
    (∃ t ∈ Set.Icc a (a + d), B ≤ ‖complexExpPoly lam b t‖) ∧
      B ≤ sSup ((fun t : ℝ => ‖complexExpPoly lam b t‖) '' Set.Icc a (a + d)) := by
  refine ⟨⟨t₀ + (ν : ℝ) * expSampleStep (a - t₀) d n,
      shifted_sample_point_mem_Icc ht₀ hd hn ν hν, ?_⟩,
    hB.trans (norm_shifted_power_sum_le_sSup_Icc lam b ht₀ hd hn hν)⟩
  rwa [complexExpPoly_add_nat_mul_step]

/-! ### Classical exponential witnesses: pure mode, trigonometric cosine, and damped mode -/

/-- Closed form for a `1`-term exponential polynomial `complexExpPoly ![μ] ![c] t`
(`\ref{ex:turan-classical-exp-witnesses}`). -/
theorem complexExpPoly_fin_one (μ c : ℂ) (t : ℝ) :
    complexExpPoly ![μ] ![c] t = c * Complex.exp (μ * (t : ℂ)) := by
  rw [complexExpPoly_def, Fin.sum_univ_one]
  simp

/-- Exact norm of a `1`-term exponential polynomial:
`‖complexExpPoly ![μ] ![c] t‖ = ‖c‖ * Real.exp (μ.re * t)`
(`\ref{ex:turan-classical-exp-witnesses}`). -/
theorem norm_complexExpPoly_fin_one (μ c : ℂ) (t : ℝ) :
    ‖complexExpPoly ![μ] ![c] t‖ = ‖c‖ * Real.exp (μ.re * t) := by
  rw [complexExpPoly_fin_one, norm_mul, Complex.norm_exp]
  congr 2
  simp

/-- Conjugate purely imaginary frequency pair `![Complex.I, -Complex.I]` for the two-term cosine
exponential polynomial `exp(i t) + exp(-i t) = 2 cos t`
(`\ref{ex:turan-classical-exp-witnesses}`). -/
noncomputable def cosineExpFreq : Fin 2 → ℂ :=
  ![Complex.I, -Complex.I]

/-- Definitional formula for `TuranSecond.cosineExpFreq`
(`\ref{ex:turan-classical-exp-witnesses}`). -/
theorem cosineExpFreq_def : cosineExpFreq = ![Complex.I, -Complex.I] :=
  rfl

/-- Unit-weight coefficient pair `![1, 1]` for the two-term cosine exponential polynomial
(`\ref{ex:turan-classical-exp-witnesses}`). -/
def cosineExpCoeff : Fin 2 → ℂ :=
  ![1, 1]

/-- Definitional formula for `TuranSecond.cosineExpCoeff`
(`\ref{ex:turan-classical-exp-witnesses}`). -/
theorem cosineExpCoeff_def : cosineExpCoeff = ![1, 1] :=
  rfl

/-- Euler identity witness: `complexExpPoly cosineExpFreq cosineExpCoeff t = 2 * Real.cos t`
(`\ref{ex:turan-classical-exp-witnesses}`). -/
theorem complexExpPoly_cosine (t : ℝ) :
    complexExpPoly cosineExpFreq cosineExpCoeff t = (2 : ℂ) * (Real.cos t : ℂ) := by
  rw [complexExpPoly_def, cosineExpFreq_def, cosineExpCoeff_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, neg_mul]
  have h₁ : Complex.I * (t : ℂ) = (t : ℂ) * Complex.I := mul_comm Complex.I (t : ℂ)
  have h₂ : -(Complex.I * (t : ℂ)) = ((-t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h₂, h₁, Complex.exp_mul_I, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

/-- Pointwise modulus of the cosine exponential polynomial:
`‖complexExpPoly cosineExpFreq cosineExpCoeff t‖ = 2 * |Real.cos t|`
(`\ref{ex:turan-classical-exp-witnesses}`). -/
theorem norm_complexExpPoly_cosine (t : ℝ) :
    ‖complexExpPoly cosineExpFreq cosineExpCoeff t‖ = 2 * |Real.cos t| := by
  rw [complexExpPoly_cosine, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs]

/-- At `t = 0`, the cosine exponential polynomial attains its peak value `2`
(`\ref{ex:turan-classical-exp-witnesses}`). -/
theorem complexExpPoly_cosine_zero :
    complexExpPoly cosineExpFreq cosineExpCoeff 0 = 2 := by
  rw [complexExpPoly_cosine]
  simp

/-- At `t = Real.pi / 2`, the cosine exponential polynomial vanishes by phase cancellation despite
unit initial coefficients (`\ref{ex:turan-classical-exp-witnesses}`). -/
theorem complexExpPoly_cosine_pi_div_two :
    complexExpPoly cosineExpFreq cosineExpCoeff (Real.pi / 2) = 0 := by
  rw [complexExpPoly_cosine, Real.cos_pi_div_two]
  simp

/-- At `t = Real.pi`, the cosine exponential polynomial recovers full modulus `2`
(`\ref{ex:turan-classical-exp-witnesses}`). -/
theorem norm_complexExpPoly_cosine_pi :
    ‖complexExpPoly cosineExpFreq cosineExpCoeff Real.pi‖ = 2 := by
  rw [norm_complexExpPoly_cosine, Real.cos_pi]
  norm_num

/-- Damped oscillatory frequency `![-1 + Complex.I]` with negative real part `-1` and unit
oscillation frequency (`\ref{ex:turan-classical-exp-witnesses}`). -/
noncomputable def dampedModeFreq : Fin 1 → ℂ :=
  ![-1 + Complex.I]

/-- Definitional formula for `TuranSecond.dampedModeFreq`
(`\ref{ex:turan-classical-exp-witnesses}`). -/
theorem dampedModeFreq_def : dampedModeFreq = ![-1 + Complex.I] :=
  rfl

/-- Unit coefficient `![1]` for the single damped oscillatory mode
(`\ref{ex:turan-classical-exp-witnesses}`). -/
def dampedModeCoeff : Fin 1 → ℂ :=
  ![1]

/-- Definitional formula for `TuranSecond.dampedModeCoeff`
(`\ref{ex:turan-classical-exp-witnesses}`). -/
theorem dampedModeCoeff_def : dampedModeCoeff = ![1] :=
  rfl

/-- Evaluation of the damped oscillatory mode `exp((-1 + i) t)`
(`\ref{ex:turan-classical-exp-witnesses}`). -/
theorem complexExpPoly_dampedMode (t : ℝ) :
    complexExpPoly dampedModeFreq dampedModeCoeff t =
      Complex.exp ((-1 + Complex.I) * (t : ℂ)) := by
  rw [dampedModeFreq_def, dampedModeCoeff_def, complexExpPoly_fin_one, one_mul]

/-- Exponential decay law `‖exp((-1 + i) t)‖ = Real.exp (-t)` for the damped mode
(`\ref{ex:turan-classical-exp-witnesses}`). -/
theorem norm_complexExpPoly_dampedMode (t : ℝ) :
    ‖complexExpPoly dampedModeFreq dampedModeCoeff t‖ = Real.exp (-t) := by
  rw [dampedModeFreq_def, dampedModeCoeff_def, norm_complexExpPoly_fin_one]
  simp

/-- Spectral normalization witness: subtracting the real part `σ = -1` from `dampedModeFreq`
restores constant unit modulus `1` across all `t : ℝ`
(`\ref{ex:turan-classical-exp-witnesses}`). -/
theorem norm_complexExpPoly_dampedMode_real_shift (t : ℝ) :
    ‖complexExpPoly (fun j => dampedModeFreq j - ((-1 : ℝ) : ℂ)) dampedModeCoeff t‖ = 1 := by
  rw [norm_complexExpPoly_real_shift, norm_complexExpPoly_dampedMode]
  simp [← Real.exp_add]

/-! ### Unit-circle chord-to-arc bound and short-interval vanishing sharpness -/

/-- Exact unit-circle chord formula: for every `t : ℝ`,
`‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ = 2 * |Real.sin (t / 2)|`
(`\ref{lem:turan-unit-circle-chord-bound}`). -/
theorem norm_exp_I_mul_sub_one_eq_two_abs_sin_half (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ = 2 * |Real.sin (t / 2)| := by
  set θ : ℝ := t / 2
  have hfact :
      Complex.exp (Complex.I * (t : ℂ)) - 1 =
        Complex.exp ((θ : ℂ) * Complex.I) *
          (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have hsum₁ : (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = Complex.I * (t : ℂ) := by
      dsimp [θ]
      push_cast
      ring
    have hsum₂ : (θ : ℂ) * Complex.I + ((-θ : ℝ) : ℂ) * Complex.I = 0 := by
      push_cast
      ring
    rw [hsum₁, hsum₂, Complex.exp_zero]
  have hdiff :
      Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) =
        (2 : ℂ) * (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  rw [hfact, hdiff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_two,
    Complex.norm_real, Real.norm_eq_abs]

/-- **Unit-Circle Chord-to-Arc Inequality.**
For every `t : ℝ`, `‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ≤ |t|`
(`\ref{lem:turan-unit-circle-chord-bound}`). -/
theorem norm_exp_I_mul_sub_one_le_abs (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ≤ |t| := by
  rw [norm_exp_I_mul_sub_one_eq_two_abs_sin_half]
  calc
    2 * |Real.sin (t / 2)| ≤ 2 * |t / 2| :=
      mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = |t| := by
      rw [abs_div, abs_two]
      ring

/-- On any interval `Set.Icc 0 d`, the `(n - 1)`-st power
`(Complex.exp (Complex.I * (t : ℂ)) - 1) ^ (n - 1)` has norm at most `d ^ (n - 1)`
(`\ref{lem:turan-unit-circle-chord-bound}`). -/
theorem norm_exp_I_mul_sub_one_pow_le_on_Icc (n : ℕ) {d t : ℝ} (ht : t ∈ Set.Icc 0 d) :
    ‖(Complex.exp (Complex.I * (t : ℂ)) - 1) ^ (n - 1)‖ ≤ d ^ (n - 1) := by
  rw [norm_pow]
  have habs : |t| ≤ d := by
    rw [abs_of_nonneg ht.1]
    exact ht.2
  have hbase : ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ≤ d :=
    (norm_exp_I_mul_sub_one_le_abs t).trans habs
  exact pow_le_pow_left₀ (norm_nonneg _) hbase (n - 1)

/-- At `t = Real.pi`, `(Complex.exp (Complex.I * (Real.pi : ℂ)) - 1) ^ (n - 1)` has norm exactly
`2 ^ (n - 1)` (`\ref{lem:turan-unit-circle-chord-bound}`). -/
theorem norm_exp_I_mul_pi_sub_one_pow (n : ℕ) :
    ‖(Complex.exp (Complex.I * (Real.pi : ℂ)) - 1) ^ (n - 1)‖ = (2 : ℝ) ^ (n - 1) := by
  rw [norm_pow, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
  norm_num

/-- At the anchor `t = -Real.pi`, `(Complex.exp (Complex.I * ((-Real.pi : ℝ) : ℂ)) - 1) ^ (n - 1)`
likewise has norm `2 ^ (n - 1)` (`\ref{lem:turan-unit-circle-chord-bound}`). -/
theorem norm_exp_I_mul_neg_pi_sub_one_pow (n : ℕ) :
    ‖(Complex.exp (Complex.I * ((-Real.pi : ℝ) : ℂ)) - 1) ^ (n - 1)‖ = (2 : ℝ) ^ (n - 1) := by
  rw [norm_pow, norm_exp_I_mul_sub_one_eq_two_abs_sin_half]
  have hsin : Real.sin (-Real.pi / 2) = -1 := by
    rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]
  rw [hsin]
  norm_num

/-- Harmonic purely imaginary frequency progression `j ↦ Complex.I * j` (`j = 0, …, n - 1`) for the
binomial vanishing-order witness `(exp(i t) - 1) ^ (n - 1)`
(`\ref{thm:turan-short-interval-sharpness}`). -/
noncomputable def binomialOscFreq (n : ℕ) : Fin n → ℂ :=
  fun j => Complex.I * (j.1 : ℂ)

/-- Definitional formula for `TuranSecond.binomialOscFreq`
(`\ref{thm:turan-short-interval-sharpness}`). -/
theorem binomialOscFreq_def (n : ℕ) (j : Fin n) :
    binomialOscFreq n j = Complex.I * (j.1 : ℂ) :=
  rfl

/-- Alternating binomial coefficients `j ↦ (-1) ^ ((n - 1) - j) * Nat.choose (n - 1) j` expanding
`(exp(i t) - 1) ^ (n - 1)` into an `n`-term exponential polynomial
(`\ref{thm:turan-short-interval-sharpness}`). -/
def binomialOscCoeff (n : ℕ) : Fin n → ℂ :=
  fun j => (-1 : ℂ) ^ ((n - 1) - j.1) * (Nat.choose (n - 1) j.1 : ℂ)

/-- Definitional formula for `TuranSecond.binomialOscCoeff`
(`\ref{thm:turan-short-interval-sharpness}`). -/
theorem binomialOscCoeff_def (n : ℕ) (j : Fin n) :
    binomialOscCoeff n j = (-1 : ℂ) ^ ((n - 1) - j.1) * (Nat.choose (n - 1) j.1 : ℂ) :=
  rfl

/-- The `n` harmonic frequencies `binomialOscFreq n` are pairwise distinct
(`\ref{thm:turan-short-interval-sharpness}`). -/
theorem injective_binomialOscFreq (n : ℕ) :
    Function.Injective (binomialOscFreq n) := by
  intro i j hij
  rw [binomialOscFreq_def, binomialOscFreq_def] at hij
  have hcast : (i.1 : ℂ) = (j.1 : ℂ) := mul_left_cancel₀ Complex.I_ne_zero hij
  exact Fin.ext (Nat.cast_injective hcast)

/-- Every frequency in `binomialOscFreq n` is purely imaginary (zero real part)
(`\ref{thm:turan-short-interval-sharpness}`). -/
theorem re_binomialOscFreq (n : ℕ) (j : Fin n) :
    (binomialOscFreq n j).re = 0 := by
  rw [binomialOscFreq_def]
  simp [Complex.mul_re]

/-- Binomial expansion identity: for `0 < n`, the `n`-term exponential polynomial with frequencies
`binomialOscFreq n` and coefficients `binomialOscCoeff n` equals
`(Complex.exp (Complex.I * (t : ℂ)) - 1) ^ (n - 1)` (`\ref{thm:turan-short-interval-sharpness}`). -/
theorem complexExpPoly_binomialOsc {n : ℕ} (hn : 0 < n) (t : ℝ) :
    complexExpPoly (binomialOscFreq n) (binomialOscCoeff n) t =
      (Complex.exp (Complex.I * (t : ℂ)) - 1) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  change complexExpPoly (binomialOscFreq (m + 1)) (binomialOscCoeff (m + 1)) t =
    (Complex.exp (Complex.I * (t : ℂ)) - 1) ^ m
  rw [complexExpPoly_def]
  have hsum :
      (∑ j : Fin (m + 1),
          binomialOscCoeff (m + 1) j * Complex.exp (binomialOscFreq (m + 1) j * (t : ℂ))) =
        ∑ k ∈ Finset.range (m + 1),
          (Complex.exp (Complex.I * (t : ℂ))) ^ k * (-1 : ℂ) ^ (m - k) *
            (Nat.choose m k : ℂ) := by
    simp only [binomialOscCoeff, binomialOscFreq, Nat.add_sub_cancel]
    rw [Fin.sum_univ_eq_sum_range
      (fun k => (-1 : ℂ) ^ (m - k) * (Nat.choose m k : ℂ) *
        Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) (m + 1)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hexp :
        Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) =
          (Complex.exp (Complex.I * (t : ℂ))) ^ k := by
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    rw [hexp]
    ring
  rw [hsum, sub_eq_add_neg, add_pow]

/-- At `t = Real.pi`, the `n`-term binomial exponential polynomial attains modulus `2 ^ (n - 1)`
(`\ref{thm:turan-short-interval-sharpness}`). -/
theorem norm_complexExpPoly_binomialOsc_pi {n : ℕ} (hn : 0 < n) :
    ‖complexExpPoly (binomialOscFreq n) (binomialOscCoeff n) Real.pi‖ = (2 : ℝ) ^ (n - 1) := by
  rw [complexExpPoly_binomialOsc hn, norm_exp_I_mul_pi_sub_one_pow]

/-- At the anchor `t = -Real.pi` (`-Real.pi ≤ 0`), the `n`-term binomial exponential polynomial
likewise attains modulus `2 ^ (n - 1)` (`\ref{thm:turan-short-interval-sharpness}`). -/
theorem norm_complexExpPoly_binomialOsc_neg_pi {n : ℕ} (hn : 0 < n) :
    ‖complexExpPoly (binomialOscFreq n) (binomialOscCoeff n) (-Real.pi)‖ = (2 : ℝ) ^ (n - 1) := by
  rw [complexExpPoly_binomialOsc hn, norm_exp_I_mul_neg_pi_sub_one_pow]

/-- Pointwise short-interval vanishing bound: for `0 < n` and `t ∈ Set.Icc 0 d`,
`‖complexExpPoly (binomialOscFreq n) (binomialOscCoeff n) t‖ ≤ d ^ (n - 1)`
(`\ref{thm:turan-short-interval-sharpness}`). -/
theorem norm_complexExpPoly_binomialOsc_le_on_Icc {n : ℕ} (hn : 0 < n) {d t : ℝ}
    (ht : t ∈ Set.Icc 0 d) :
    ‖complexExpPoly (binomialOscFreq n) (binomialOscCoeff n) t‖ ≤ d ^ (n - 1) := by
  rw [complexExpPoly_binomialOsc hn]
  exact norm_exp_I_mul_sub_one_pow_le_on_Icc n ht

/-- Supremum short-interval vanishing bound on `Set.Icc 0 d` (`0 ≤ d`):
`sSup_t∈[0, d] ‖complexExpPoly (binomialOscFreq n) (binomialOscCoeff n) t‖ ≤ d ^ (n - 1)`
(`\ref{thm:turan-short-interval-sharpness}`). -/
theorem sSup_norm_complexExpPoly_binomialOsc_le {n : ℕ} (hn : 0 < n) {d : ℝ} (hd : 0 ≤ d) :
    sSup ((fun t : ℝ =>
      ‖complexExpPoly (binomialOscFreq n) (binomialOscCoeff n) t‖) '' Set.Icc 0 d) ≤
        d ^ (n - 1) := by
  have hIcc : Set.Icc (0 : ℝ) d = Set.Icc 0 (0 + d) := by rw [zero_add]
  rw [hIcc, sSup_norm_complexExpPoly_Icc_le_iff _ _ hd, ← hIcc]
  intro t ht
  exact norm_complexExpPoly_binomialOsc_le_on_Icc hn ht

/-- **Short-Interval Vanishing Order Sharpness.**
For every `0 < n` and `0 < d`, the explicit `n`-term exponential polynomial with pairwise distinct
purely imaginary frequencies `binomialOscFreq n` (`0, i, …, (n - 1) i`) and binomial coefficients
`binomialOscCoeff n` attains modulus `2 ^ (n - 1)` at both `t = -Real.pi` and `t = Real.pi`, while
its supremum over `Set.Icc 0 d` is at most `d ^ (n - 1)`. Consequently, polynomial decay of order
`d ^ (n - 1)` as `d → 0⁺` in Turán's localized oscillation inequalities is unavoidable
(`\ref{thm:turan-short-interval-sharpness}`). -/
theorem short_interval_order_sharpness {n : ℕ} (hn : 0 < n) {d : ℝ} (hd : 0 < d) :
    Function.Injective (binomialOscFreq n) ∧
      ‖complexExpPoly (binomialOscFreq n) (binomialOscCoeff n) (-Real.pi)‖ =
        (2 : ℝ) ^ (n - 1) ∧
      ‖complexExpPoly (binomialOscFreq n) (binomialOscCoeff n) Real.pi‖ =
        (2 : ℝ) ^ (n - 1) ∧
      (∀ t ∈ Set.Icc 0 d,
        ‖complexExpPoly (binomialOscFreq n) (binomialOscCoeff n) t‖ ≤ d ^ (n - 1)) ∧
      sSup ((fun t : ℝ =>
        ‖complexExpPoly (binomialOscFreq n) (binomialOscCoeff n) t‖) '' Set.Icc 0 d) ≤
          d ^ (n - 1) :=
  ⟨injective_binomialOscFreq n,
    norm_complexExpPoly_binomialOsc_neg_pi hn,
    norm_complexExpPoly_binomialOsc_pi hn,
    fun _ ht => norm_complexExpPoly_binomialOsc_le_on_Icc hn ht,
    sSup_norm_complexExpPoly_binomialOsc_le hn hd.le⟩

end TuranSecond
