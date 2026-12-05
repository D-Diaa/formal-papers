module

public import PaperLib.Combinatorics.Analytic.Hayman
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.NumberTheory.FrobeniusNumber
public import TauCeti.RingTheory.PowerSeries.Expand

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Large Powers Saddle-Point Asymptotics, Coefficient Periodicity, and Deflation

For an analytic series $\phi(z) = \sum_{n \ge 0} \phi_n z^n \in \mathbb{R}\llbracket X \rrbracket$
with nonnegative coefficients, $\phi_0 > 0$, and period $q := \gcd\{n \ge 1 \mid \phi_n > 0\}$,
deflation factors $\phi(z) = \hat{\phi}(z^q)$ with $\hat{\phi}$ aperiodic, maps open discs
$R_0 \mapsto R_0^q$, and scales Hayman's cumulants by
$\mathfrak{a}_\phi(t) = q\,\mathfrak{a}_{\hat{\phi}}(t^q)$ and
$\mathfrak{b}_\phi(t) = q^2\,\mathfrak{b}_{\hat{\phi}}(t^q)$. For aperiodic $\phi$, strict circle
dominance $|\phi(r e^{i\theta})| < \phi(r)$ and local quadratic expansion of
$F(\theta) = \frac{\phi(t_0 e^{i\theta})}{\phi(t_0)} e^{-i\,\mathfrak{a}_\phi(t_0)\theta}$ yield
the saddle-point asymptotic for $[z^{j_n}] W(z)\,\phi(z)^n$ when
$(j_n - n\,\mathfrak{a}_\phi(t_0))/\sqrt{n} \to 0$.

## Main declarations

* `PowerSeries.coeffPeriod`, `PowerSeries.deflate`, `PowerSeries.expand_deflate_eq_self`,
  `PowerSeries.expand_deflate_coeffPeriod`, `PowerSeries.OnOpenDisc.deflate`,
  `PowerSeries.evalAt_deflate_pow`, `PowerSeries.tiltedMean_eq_mul_deflate`,
  `PowerSeries.tiltedVar_eq_sq_mul_deflate`.
* `PowerSeries.norm_evalAt_complex_lt_of_coeffPeriod_eq_one`, `PowerSeries.tiltedCharFun`,
  `PowerSeries.tiltedCharFun_sub_quad_isBigO`, `PowerSeries.tendsto_tiltedCharFun_div_sqrt_pow`,
  `PowerSeries.isEquivalent_coeff_mul_pow_of_coeffPeriod_eq_one`,
  `PowerSeries.isEquivalent_choose_two_mul`.
-/

public section

open scoped ENNReal PowerSeries Topology
open Asymptotics Filter MeasureTheory

namespace PowerSeries

/-! ### Support Period and Deflation of Power Series -/

section PeriodDeflate
variable {R : Type*} [Semiring R]

/-- Coefficient period of `f : R⟦X⟧`: gcd of all positive indices with positive coefficient. -/
noncomputable def coeffPeriod [LT R] (f : R⟦X⟧) : ℕ := Nat.setGcd {n : ℕ | 0 < n ∧ 0 < coeff n f}

theorem coeffPeriod_def [LT R] (f : R⟦X⟧) :
    f.coeffPeriod = Nat.setGcd {n : ℕ | 0 < n ∧ 0 < coeff n f} := (rfl)

/-- The coefficient period divides every index whose coefficient is strictly positive. -/
theorem coeffPeriod_dvd_of_coeff_pos [LT R] {f : R⟦X⟧} {n : ℕ} (h : 0 < coeff n f) :
    f.coeffPeriod ∣ n :=
  Nat.eq_zero_or_pos n |>.elim (· ▸ dvd_zero _) fun hn ↦ Nat.setGcd_dvd_of_mem ⟨hn, h⟩

theorem dvd_coeffPeriod_iff [LT R] {f : R⟦X⟧} {d : ℕ} :
    d ∣ f.coeffPeriod ↔ ∀ n : ℕ, 0 < n → 0 < coeff n f → d ∣ n :=
  Nat.dvd_setGcd_iff.trans ⟨fun h n hn hp ↦ h n ⟨hn, hp⟩, fun h n ⟨hn, hp⟩ ↦ h n hn hp⟩

theorem coeffPeriod_eq_zero_iff [LT R] {f : R⟦X⟧} :
    f.coeffPeriod = 0 ↔ ∀ n : ℕ, 0 < n → ¬0 < coeff n f :=
  Nat.setGcd_eq_zero_iff.trans
    ⟨fun h _ hn hp ↦ hn.ne' (h ⟨hn, hp⟩), fun h _ ⟨hn, hp⟩ ↦ absurd hp (h _ hn)⟩

/-- If some positive-degree coefficient is strictly positive, then `0 < f.coeffPeriod`. -/
theorem coeffPeriod_pos_of_exists_pos [LT R] {f : R⟦X⟧} (h : ∃ n : ℕ, 0 < n ∧ 0 < coeff n f) :
    0 < f.coeffPeriod :=
  Nat.pos_of_ne_zero fun h0 ↦ let ⟨n, hn, hp⟩ := h; coeffPeriod_eq_zero_iff.mp h0 n hn hp

/-- If `0 < coeff 1 f`, then `f` is aperiodic (`f.coeffPeriod = 1`). -/
theorem coeffPeriod_eq_one_of_coeff_one_pos [LT R] {f : R⟦X⟧} (h1 : 0 < coeff 1 f) :
    f.coeffPeriod = 1 := Nat.dvd_one.mp (coeffPeriod_dvd_of_coeff_pos h1)

/-- Deflation of `f : R⟦X⟧` by `q : ℕ`: series with `n`-th coefficient `coeff (q * n) f`. -/
noncomputable def deflate (q : ℕ) (f : R⟦X⟧) : R⟦X⟧ := mk fun n ↦ coeff (q * n) f

@[simp, grind =] theorem coeff_deflate (q : ℕ) (f : R⟦X⟧) (n : ℕ) :
    coeff n (f.deflate q) = coeff (q * n) f := coeff_mk n _

@[simp, grind =] theorem constantCoeff_deflate (q : ℕ) (f : R⟦X⟧) :
    constantCoeff (f.deflate q) = constantCoeff f := by simp [← coeff_zero_eq_constantCoeff]

/-- Deflation preserves coefficientwise nonnegativity (`PowerSeries.HasNonnegCoeffs`). -/
theorem hasNonnegCoeffs_deflate [LE R] (q : ℕ) {f : R⟦X⟧} [HasNonnegCoeffs f] :
    HasNonnegCoeffs (f.deflate q) :=
  hasNonnegCoeffs_iff.mpr fun n ↦ by rw [coeff_deflate]; exact coeff_nonneg f (q * n)

/-- Deflating a power series by its own positive coefficient period yields an aperiodic series. -/
theorem coeffPeriod_deflate_coeffPeriod [LT R] {f : R⟦X⟧}
    (hex : ∃ n : ℕ, 0 < n ∧ 0 < coeff n f) : (f.deflate f.coeffPeriod).coeffPeriod = 1 := by
  set q := f.coeffPeriod with hq; have hq0 : 0 < q := coeffPeriod_pos_of_exists_pos hex
  obtain ⟨_, _, hp₀⟩ := hex; obtain ⟨k₀, hk₀⟩ := coeffPeriod_dvd_of_coeff_pos hp₀
  have hd0 : 0 < (f.deflate q).coeffPeriod := coeffPeriod_pos_of_exists_pos
    ⟨k₀, Nat.pos_of_ne_zero fun h ↦ by simp [h] at hk₀; omega, by rwa [coeff_deflate, hq, ← hk₀]⟩
  have hdvd : q * (f.deflate q).coeffPeriod ∣ q := (hq ▸ dvd_coeffPeriod_iff).mpr fun _ _ hp ↦
    let ⟨k, hk⟩ := coeffPeriod_dvd_of_coeff_pos hp; hk ▸ hq ▸ mul_dvd_mul_left q
      (coeffPeriod_dvd_of_coeff_pos (f := f.deflate q) (n := k) (by rwa [coeff_deflate, hq, ← hk]))
  nlinarith [Nat.le_of_dvd hq0 hdvd]

/-- For a nonnegative series, `f.coeffPeriod` divides every index with nonzero coefficient. -/
theorem coeffPeriod_dvd_of_coeff_ne_zero [PartialOrder R] {f : R⟦X⟧} [HasNonnegCoeffs f] {n : ℕ}
    (h : coeff n f ≠ 0) : f.coeffPeriod ∣ n :=
  coeffPeriod_dvd_of_coeff_pos ((coeff_nonneg f n).lt_of_ne' h)

/-- An aperiodic nonnegative series with positive constant term satisfies `HasTwoPosCoeffs`. -/
theorem hasTwoPosCoeffs_of_coeffPeriod_eq_one [PartialOrder R] {f : R⟦X⟧} [HasNonnegCoeffs f]
    (h0 : 0 < constantCoeff f) (hper : f.coeffPeriod = 1) : HasTwoPosCoeffs f := by
  obtain ⟨n, hn, hp⟩ : ∃ n : ℕ, 0 < n ∧ 0 < coeff n f := by
    by_contra h; push Not at h; have := coeffPeriod_eq_zero_iff.mpr h; omega
  exact hasTwoPosCoeffs_iff.mpr
    ⟨inferInstance, 0, n, hn.ne, by rwa [coeff_zero_eq_constantCoeff], hp⟩

/-- Deflating a nonnegative series by its positive period preserves `HasTwoPosCoeffs`. -/
theorem hasTwoPosCoeffs_deflate_coeffPeriod [PartialOrder R] {f : R⟦X⟧} [HasNonnegCoeffs f]
    (h0 : 0 < constantCoeff f) (hex : ∃ n : ℕ, 0 < n ∧ 0 < coeff n f) :
    HasTwoPosCoeffs (f.deflate f.coeffPeriod) :=
  have := hasNonnegCoeffs_deflate f.coeffPeriod (f := f)
  hasTwoPosCoeffs_of_coeffPeriod_eq_one (by rwa [constantCoeff_deflate])
    (coeffPeriod_deflate_coeffPeriod hex)
end PeriodDeflate

section DeflateExpand
variable {R : Type*} [CommRing R]

@[simp, grind =] theorem deflate_expand (q : ℕ) (hq : q ≠ 0) (f : R⟦X⟧) :
    (expand q hq f).deflate q = f := by ext n; rw [coeff_deflate, coeff_expand_mul]

/-- Expanding the `q`-deflation of a series supported on multiples of `q` recovers the series. -/
theorem expand_deflate_eq_self {q : ℕ} (hq : q ≠ 0) {f : R⟦X⟧}
    (hdvd : ∀ n : ℕ, coeff n f ≠ 0 → q ∣ n) : expand q hq (f.deflate q) = f := by
  ext n; rw [coeff_expand]; split_ifs with h
  · rw [coeff_deflate, Nat.mul_div_cancel' h]
  · by_contra hne; exact h (hdvd n (Ne.symm hne))

@[simp, grind =] theorem coeff_X_pow_mul_expand (q : ℕ) (hq : q ≠ 0) (m : ℕ) (f : R⟦X⟧) (n : ℕ) :
    coeff (m + q * n) (X ^ m * expand q hq f) = coeff n f := by
  rw [coeff_X_pow_mul', ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_right m (q * n)) h,
    Nat.add_sub_cancel_left, coeff_expand_mul]

/-- Deflation is multiplicative on pairs of power series supported on multiples of `q`. -/
theorem deflate_mul_of_dvd {q : ℕ} (hq : q ≠ 0) {f g : R⟦X⟧}
    (hf : ∀ n : ℕ, coeff n f ≠ 0 → q ∣ n) (hg : ∀ n : ℕ, coeff n g ≠ 0 → q ∣ n) :
    (f * g).deflate q = f.deflate q * g.deflate q := by
  conv_lhs => rw [← expand_deflate_eq_self hq hf, ← expand_deflate_eq_self hq hg, ← map_mul]
  exact deflate_expand q hq _

/-- Deflation commutes with powers on a series supported on multiples of `q`. -/
theorem deflate_pow_of_dvd {q : ℕ} (hq : q ≠ 0) {f : R⟦X⟧}
    (hf : ∀ n : ℕ, coeff n f ≠ 0 → q ∣ n) (k : ℕ) : (f ^ k).deflate q = f.deflate q ^ k := by
  conv_lhs => rw [← expand_deflate_eq_self hq hf, ← map_pow]; exact deflate_expand q hq _

/-- A nonnegative series with nonzero coefficient period factors via its `coeffPeriod`-deflation. -/
theorem expand_deflate_coeffPeriod [PartialOrder R] {f : R⟦X⟧} [HasNonnegCoeffs f]
    (hq : f.coeffPeriod ≠ 0) : expand f.coeffPeriod hq (f.deflate f.coeffPeriod) = f :=
  expand_deflate_eq_self hq fun _ hne ↦ coeffPeriod_dvd_of_coeff_ne_zero hne
end DeflateExpand

/-! ### Analytic Deflation and Cumulant Scaling -/

/-- If `f` converges on the open disc of radius `R₀ > 0`, `f.deflate q` converges on `R₀ ^ q`. -/
theorem OnOpenDisc.deflate {R : Type*} [NormedRing R] {f : R⟦X⟧} {R₀ : ℝ}
    (hf : f.OnOpenDisc R₀) (hR₀ : 0 < R₀) {q : ℕ} (hq : 0 < q) :
    (f.deflate q).OnOpenDisc (R₀ ^ q) := by
  rw [onOpenDisc_iff]; intro s hs0 hsR
  have hrq : (s ^ ((q : ℝ)⁻¹)) ^ q = s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hq.ne'), Real.rpow_one]
  have hrest := onOpenDisc_iff.mp hf (s ^ ((q : ℝ)⁻¹)) (Real.rpow_pos_of_pos hs0 _)
    (lt_of_pow_lt_pow_left₀ q hR₀.le (hrq.trans_lt hsR))
  rw [isRestricted_iff'] at hrest ⊢
  exact (hrest.comp (tendsto_atTop_atTop.mpr fun b ↦
    ⟨b, fun n hn ↦ hn.trans (Nat.le_mul_of_pos_left n hq)⟩)).congr fun n ↦ by
    dsimp only [Function.comp_apply]; rw [coeff_deflate, pow_mul, hrq]

/-- Evaluating `f.deflate q` at `z ^ q` agrees with `f.evalAt z` over any complete normed algebra
when `f` is supported on multiples of `q`. -/
theorem evalAt_deflate_pow {R A : Type*} [NormedCommRing R] [NormedRing A] [Algebra R A]
    [IsBoundedSMul R A] [CompleteSpace A] {f : R⟦X⟧} {R₀ : ℝ} (hf : f.OnOpenDisc R₀)
    {q : ℕ} (hq : 0 < q) (hdvd : ∀ n : ℕ, coeff n f ≠ 0 → q ∣ n) {z : A} (hz : ‖z‖ < R₀) :
    (f.deflate q).evalAt (z ^ q) = f.evalAt z := by
  have hzero : ∀ m : ℕ, m ∉ Set.range (fun n : ℕ ↦ q * n) → coeff m f • z ^ m = 0 := fun m hm ↦ by
    rw [show coeff m f = 0 by by_contra h; exact hm (let ⟨k, hk⟩ := hdvd m h; ⟨k, hk.symm⟩),
      zero_smul]
  exact ((hf.deflate ((norm_nonneg z).trans_lt hz) hq).hasSum_evalAt
    ((norm_pow_le' z hq).trans_lt (pow_lt_pow_left₀ hz (norm_nonneg z) hq.ne'))).unique
    ((((mul_right_injective₀ hq.ne').hasSum_iff hzero).mpr (hf.hasSum_evalAt hz)).congr_fun
      fun n ↦ by dsimp only [Function.comp_apply]; rw [coeff_deflate, pow_mul])

/-- Chain rule for the formal derivative under `q`-deflation on `|t| < R₀`. -/
theorem evalAt_derivative_eq_mul_deflate {f : ℝ⟦X⟧} {R₀ t : ℝ} (hf : f.OnOpenDisc R₀)
    {q : ℕ} (hq : 0 < q) (hdvd : ∀ n : ℕ, coeff n f ≠ 0 → q ∣ n) (ht : |t| < R₀) :
    (d⁄dX f).evalAt t = (q : ℝ) * t ^ (q - 1) * (d⁄dX (f.deflate q)).evalAt (t ^ q) := by
  have hev : (fun x : ℝ ↦ (f.deflate q).evalAt (x ^ q)) =ᶠ[𝓝 t] f.evalAt :=
    Filter.mem_of_superset (Ioo_mem_nhds (abs_lt.mp ht).1 (abs_lt.mp ht).2) fun x hx ↦
      evalAt_deflate_pow hf hq hdvd (by rw [Real.norm_eq_abs]; exact abs_lt.mpr hx)
  rw [(hf.hasDerivAt_evalAt ht).unique
    ((((hf.deflate ((abs_nonneg t).trans_lt ht) hq).hasDerivAt_evalAt
      (by rw [abs_pow]; exact pow_lt_pow_left₀ ht (abs_nonneg t) hq.ne')).comp t
      (hasDerivAt_pow q t)).congr_of_eventuallyEq hev.symm)]; ring

/-- Hayman's tilted mean scales by `q`: `f.tiltedMean t = q * (f.deflate q).tiltedMean (t ^ q)`. -/
theorem tiltedMean_eq_mul_deflate {f : ℝ⟦X⟧} {R₀ t : ℝ} (hf : f.OnOpenDisc R₀)
    {q : ℕ} (hq : 0 < q) (hdvd : ∀ n : ℕ, coeff n f ≠ 0 → q ∣ n) (ht : |t| < R₀) :
    f.tiltedMean t = (q : ℝ) * (f.deflate q).tiltedMean (t ^ q) := by
  rw [tiltedMean_def, tiltedMean_def, evalAt_derivative_eq_mul_deflate hf hq hdvd ht,
    ← evalAt_deflate_pow hf hq hdvd (by rwa [Real.norm_eq_abs]), mul_div_assoc']
  have hpow : t * t ^ (q - 1) = t ^ q := by conv_rhs => rw [← Nat.sub_add_cancel hq, pow_succ']
  congr 1; rw [← hpow]; ring

/-- Hayman's tilted variance scales by `q ^ 2`:
`f.tiltedVar t = q ^ 2 * (f.deflate q).tiltedVar (t ^ q)`. -/
theorem tiltedVar_eq_sq_mul_deflate {f : ℝ⟦X⟧} {R₀ t : ℝ} (hf : f.OnOpenDisc R₀)
    {q : ℕ} (hq : 0 < q) (hdvd : ∀ n : ℕ, coeff n f ≠ 0 → q ∣ n) (ht0 : 0 < t) (ht : t < R₀) :
    f.tiltedVar t = (q : ℝ) ^ 2 * (f.deflate q).tiltedVar (t ^ q) := by
  have ht_abs : |t| < R₀ := by rwa [abs_of_pos ht0]
  have hval := evalAt_deflate_pow hf hq hdvd (by rwa [Real.norm_eq_abs])
  by_cases hft : f.evalAt t = 0
  · simp [tiltedVar_def, tiltedMean_def, hft, hval.trans hft]
  · have htq0 : 0 < t ^ q := pow_pos ht0 q
    have hd_h := ((hasDerivAt_tiltedMean (hf.deflate (ht0.trans ht) hq) htq0
      (pow_lt_pow_left₀ ht ht0.le hq.ne') (hval.symm ▸ hft)).comp t
      (hasDerivAt_pow q t)).const_mul (q : ℝ)
    have hEq := congrArg (t * ·) ((hasDerivAt_tiltedMean hf ht0 ht hft).unique
      (hd_h.congr_of_eventuallyEq (Filter.mem_of_superset (Ioo_mem_nhds (abs_lt.mp ht_abs).1
        (abs_lt.mp ht_abs).2) fun x hx ↦ tiltedMean_eq_mul_deflate hf hq hdvd (abs_lt.mpr hx))))
    have hpow : t * t ^ (q - 1) = t ^ q := by conv_rhs => rw [← Nat.sub_add_cancel hq, pow_succ']
    rw [mul_div_cancel₀ _ ht0.ne'] at hEq; set v := (f.deflate q).tiltedVar (t ^ q)
    rw [hEq, show t * ((q : ℝ) * (v / t ^ q * ((q : ℝ) * t ^ (q - 1)))) =
      (q : ℝ) ^ 2 * v * (t * t ^ (q - 1)) / t ^ q by ring, hpow, mul_div_cancel_right₀ _ htq0.ne']

/-! ### Strict Modulus Bound on the Circle for Aperiodic Series -/

private lemma norm_mul_cexp_I_ofReal {r : ℝ} (hr0 : 0 ≤ r) (θ : ℝ) :
    ‖(r : ℂ) * Complex.exp (Complex.I * θ)‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, Complex.norm_exp_I_mul_ofReal, mul_one]

/-- **Strict modulus bound off the positive real ray for aperiodic nonnegative series**:
`‖f(r e^{iθ})‖ < f(r)` for `0 < r < R₀` and nonzero `θ ∈ [-π, π]`. -/
theorem norm_evalAt_complex_lt_of_coeffPeriod_eq_one {f : ℝ⟦X⟧} [HasNonnegCoeffs f]
    (hf0 : 0 < constantCoeff f) (hper : f.coeffPeriod = 1) {R₀ r θ : ℝ}
    (hf : f.OnOpenDisc R₀) (hr0 : 0 < r) (hrR : r < R₀)
    (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) (hθ0 : θ ≠ 0) :
    ‖f.evalAt ((r : ℂ) * Complex.exp (Complex.I * θ))‖ < f.evalAt r := by
  set S : Set ℕ := {k : ℕ | 0 < k ∧ 0 < coeff k f}
  have hex : ∃ k ∈ S, Complex.exp (Complex.I * (k : ℂ) * θ) ≠ 1 := by
    by_contra hall; push Not at hall
    let A : Ideal ℤ :=
      { carrier := {a : ℤ | ∃ m : ℤ, (a : ℝ) * θ = (m : ℝ) * (2 * Real.pi)}
        zero_mem' := ⟨0, by simp⟩
        add_mem' := fun ⟨m₁, h₁⟩ ⟨m₂, h₂⟩ ↦ ⟨m₁ + m₂, by push_cast; linarith⟩
        smul_mem' := fun c _ ⟨m, hm⟩ ↦ ⟨c * m, by
          change ((c * _ : ℤ) : ℝ) * θ = ((c * m : ℤ) : ℝ) * (2 * Real.pi)
          push_cast; linear_combination (c : ℝ) * hm⟩ }
    have hsub : Ideal.span (((↑) : ℕ → ℤ) '' S) ≤ A := Ideal.span_le.mpr fun _ ⟨k, hk, h⟩ ↦ by
      subst h; obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (hall k hk)
      have him := congrArg Complex.im hm; simp [Complex.mul_im, Complex.mul_re] at him
      exact ⟨m, by push_cast; linarith⟩
    obtain ⟨m, hm⟩ : (1 : ℤ) ∈ A := hsub <| by
      rw [← Nat.span_singleton_setGcd S, show Nat.setGcd S = 1 from hper]
      exact Ideal.subset_span (Set.mem_singleton (1 : ℤ))
    simp only [Int.cast_one, one_mul] at hm
    rcases eq_or_ne m 0 with rfl | hm0
    · exact hθ0 (by simpa using hm)
    · have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      have : |θ| = |(m : ℝ)| * (2 * Real.pi) := by
        rw [hm, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      nlinarith [abs_le.mpr hθ, Real.pi_pos]
  obtain ⟨k, ⟨_, hk_pos⟩, hk_ne⟩ := hex; set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * θ)
  have hz : ‖z‖ = r := norm_mul_cexp_I_ofReal hr0.le θ
  have hne : z ^ 0 / (‖z‖ : ℂ) ^ 0 ≠ z ^ k / (‖z‖ : ℂ) ^ k := by
    rw [pow_zero, pow_zero, div_one, hz, mul_pow,
      mul_div_cancel_left₀ _ (pow_ne_zero k (Complex.ofReal_ne_zero.mpr hr0.ne')),
      ← Complex.exp_nat_mul]
    exact fun h ↦ hk_ne <| by rwa [show Complex.I * (k : ℂ) * θ = (k : ℂ) * (Complex.I * θ) by
      ring, eq_comm]
  simpa only [hz] using norm_evalAt_complex_lt_of_unit_pow_ne hf (hz.symm ▸ hr0) (hz.symm ▸ hrR)
    (by rwa [coeff_zero_eq_constantCoeff]) hk_pos hne

/-- **Uniform off-arc contraction**: for any `δ ∈ (0, π]` there exists `η ∈ (0, 1)` such that
`‖f(r e^{iθ})‖ ≤ η * f(r)` whenever `δ ≤ |θ| ≤ π`. -/
theorem exists_lt_one_norm_div_evalAt_of_coeffPeriod_eq_one {f : ℝ⟦X⟧} [HasNonnegCoeffs f]
    (hf0 : 0 < constantCoeff f) (hper : f.coeffPeriod = 1) {R₀ r δ : ℝ}
    (hf : f.OnOpenDisc R₀) (hr0 : 0 < r) (hrR : r < R₀) (hδ0 : 0 < δ) (hδpi : δ ≤ Real.pi) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ θ : ℝ, δ ≤ |θ| → |θ| ≤ Real.pi →
      ‖f.evalAt ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ≤ η * f.evalAt r := by
  let K : Set ℝ := Set.Icc (-Real.pi) (-δ) ∪ Set.Icc δ Real.pi
  let g : ℝ → ℝ := fun θ ↦ ‖f.evalAt ((r : ℂ) * Complex.exp (Complex.I * θ))‖
  obtain ⟨θ₀, hθ₀K, hθ₀max⟩ := (isCompact_Icc.union isCompact_Icc : IsCompact K).exists_isMaxOn
    ⟨δ, Or.inr ⟨le_rfl, hδpi⟩⟩ (hf.continuous_evalAt_circle hr0.le hrR).norm.continuousOn
  have hfr : 0 < f.evalAt r := hf0.trans_le
    (by simpa [coeff_zero_eq_constantCoeff] using coeff_mul_pow_le_evalAt hf hr0.le hrR 0)
  have hlt := norm_evalAt_complex_lt_of_coeffPeriod_eq_one hf0 hper hf hr0 hrR
    (hθ₀K.elim (fun h ↦ ⟨h.1, h.2.trans (by linarith)⟩)
      (fun h ↦ ⟨(by linarith : -Real.pi ≤ δ).trans h.1, h.2⟩))
    (by rcases hθ₀K with h | h <;> linarith [h.1, h.2])
  refine ⟨max (1 / 2) (g θ₀ / f.evalAt r), by positivity,
    max_lt (by norm_num) ((div_lt_one hfr).mpr hlt), fun θ hlo hhi ↦ ?_⟩
  have hθK : θ ∈ K := (le_total 0 θ).elim
    (fun h ↦ by rw [abs_of_nonneg h] at hlo hhi; exact Or.inr ⟨hlo, hhi⟩)
    (fun h ↦ by rw [abs_of_nonpos h] at hlo hhi; exact Or.inl ⟨by linarith, by linarith⟩)
  exact (hθ₀max hθK).trans <| (div_mul_cancel₀ (g θ₀) hfr.ne').ge.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hfr.le)

/-! ### Local Quadratic Expansion of the Centered Tilted Characteristic Function -/

/-- Centered tilted characteristic function: `φ(t₀ e^{iθ}) / φ(t₀) * exp(-i · tiltedMean · θ)`. -/
noncomputable def tiltedCharFun (φ : ℝ⟦X⟧) (t₀ θ : ℝ) : ℂ :=
  φ.evalAt ((t₀ : ℂ) * Complex.exp (Complex.I * θ)) / ((φ.evalAt t₀ : ℝ) : ℂ) *
    Complex.exp (-Complex.I * (φ.tiltedMean t₀ : ℂ) * θ)

@[simp, grind =] theorem tiltedCharFun_zero {φ : ℝ⟦X⟧} {t₀ : ℝ} (hφt : φ.evalAt t₀ ≠ 0) :
    φ.tiltedCharFun t₀ 0 = 1 := by
  simp [tiltedCharFun, evalAt_complex_ofReal, Complex.ofReal_ne_zero.mpr hφt]

private lemma analyticOnNhd_evalAt_complex {φ : ℝ⟦X⟧} {R₀ : ℝ} (hφ : φ.OnOpenDisc R₀)
    (hR₀ : 0 < R₀) : AnalyticOnNhd ℂ (fun z : ℂ ↦ φ.evalAt z) (Metric.ball (0 : ℂ) R₀) := by
  let fc : ℂ⟦X⟧ := φ.map (algebraMap ℝ ℂ)
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n fc
  have hp_rad : ENNReal.ofReal R₀ ≤ p.radius := by
    rw [← radius_eq_radius_ofScalars ℂ fc, radius_map _ Complex.norm_real]
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hrest := le_radius_of_isRestricted (hφ.isRestricted (by
      rw [abs_of_nonneg r.coe_nonneg]
      exact (ENNReal.ofReal_lt_ofReal_iff hR₀).mp ((ENNReal.ofReal_coe_nnreal (p := r)).symm ▸ hr)))
    rwa [Real.eNorm_eq_ofReal r.coe_nonneg, ENNReal.ofReal_coe_nnreal] at hrest
  have hsum : (fun z : ℂ ↦ φ.evalAt z) = p.sum :=
    funext fun z ↦ (evalAt_map_algebraMap φ z).symm.trans (evalAt_eq_ofScalarsSum fc z)
  exact Metric.eball_ofReal (x := (0 : ℂ)) (ε := R₀) ▸
    (hsum ▸ (p.hasFPowerSeriesOnBall ((ENNReal.ofReal_pos.mpr hR₀).trans_le hp_rad)).mono
      (ENNReal.ofReal_pos.mpr hR₀) hp_rad).analyticOnNhd

private lemma deriv_evalAt_complex_ofReal {φ : ℝ⟦X⟧} {R₀ x : ℝ} (hφ : φ.OnOpenDisc R₀)
    (hx : |x| < R₀) :
    deriv (fun z : ℂ ↦ φ.evalAt z) (x : ℂ) = (((d⁄dX φ).evalAt x : ℝ) : ℂ) ∧
    deriv (deriv (fun z : ℂ ↦ φ.evalAt z)) (x : ℂ) = (((d⁄dX (d⁄dX φ)).evalAt x : ℝ) : ℂ) := by
  have han := analyticOnNhd_evalAt_complex hφ ((abs_nonneg x).trans_lt hx)
  have hmem : ∀ {y : ℝ}, |y| < R₀ → (y : ℂ) ∈ Metric.ball (0 : ℂ) R₀ := fun hy ↦ by
    rwa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
  have h1 : ∀ {y : ℝ}, |y| < R₀ →
      deriv (fun z : ℂ ↦ φ.evalAt z) (y : ℂ) = (((d⁄dX φ).evalAt y : ℝ) : ℂ) := fun hy ↦
    ((han _ (hmem hy)).differentiableAt.hasDerivAt.comp_ofReal).unique
      (by simpa only [Function.comp_def, evalAt_complex_ofReal] using
        (hφ.hasDerivAt_evalAt hy).ofReal_comp)
  refine ⟨h1 hx, ((han.deriv _ (hmem hx)).differentiableAt.hasDerivAt.comp_ofReal
    |>.congr_of_eventuallyEq (Filter.mem_of_superset
      (Ioo_mem_nhds (abs_lt.mp hx).1 (abs_lt.mp hx).2) fun t ht ↦ (h1 (abs_lt.mpr ht)).symm)).unique
    (hφ.derivative.hasDerivAt_evalAt hx).ofReal_comp⟩

/-- Smoothness (`ContDiff ℝ n`) of `φ.tiltedCharFun t₀` when `φ.OnOpenDisc R₀` and `0 < t₀ < R₀`. -/
theorem contDiff_tiltedCharFun {φ : ℝ⟦X⟧} {R₀ t₀ : ℝ} (hφ : φ.OnOpenDisc R₀)
    (ht0 : 0 < t₀) (htR : t₀ < R₀) (n : ℕ) : ContDiff ℝ n (φ.tiltedCharFun t₀) := by
  have hcexp : ∀ c : ℂ, ContDiff ℝ n (fun θ : ℝ ↦ Complex.exp (c * θ)) := fun c ↦
    ((Complex.contDiff_exp (n := n)).restrict_scalars (𝕜' := ℂ) ℝ).comp
      (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hψ := (((analyticOnNhd_evalAt_complex hφ (ht0.trans htR)).contDiffOn (n := n)
    Metric.isOpen_ball.uniqueDiffOn).restrict_scalars (𝕜' := ℂ) ℝ).comp_contDiff
    (contDiff_const.mul (hcexp Complex.I)) fun θ ↦ by
      rw [Metric.mem_ball, dist_zero_right, norm_mul_cexp_I_ofReal ht0.le θ]; exact htR
  exact (hψ.div_const ((φ.evalAt t₀ : ℝ) : ℂ)).mul (hcexp (-Complex.I * (φ.tiltedMean t₀ : ℂ)))

private lemma deriv_tiltedCharFun_pair {φ : ℝ⟦X⟧} {R₀ t₀ : ℝ} (hφ : φ.OnOpenDisc R₀)
    (ht0 : 0 < t₀) (htR : t₀ < R₀) (hφt : φ.evalAt t₀ ≠ 0) :
    deriv (φ.tiltedCharFun t₀) 0 = 0 ∧
    deriv (deriv (φ.tiltedCharFun t₀)) 0 = -(φ.tiltedVar t₀ : ℂ) := by
  let g : ℂ → ℂ := fun z ↦ φ.evalAt z; let m : ℂ := (φ.tiltedMean t₀ : ℂ)
  let z : ℝ → ℂ := fun θ ↦ (t₀ : ℂ) * Complex.exp (Complex.I * θ)
  let ψ : ℝ → ℂ := fun θ ↦ g (z θ); let e : ℝ → ℂ := fun θ ↦ Complex.exp (-Complex.I * m * θ)
  have han := analyticOnNhd_evalAt_complex hφ (ht0.trans htR)
  have hzC : ∀ w : ℂ, HasDerivAt (fun s : ℂ ↦ (t₀ : ℂ) * Complex.exp (Complex.I * s))
      (Complex.I * ((t₀ : ℂ) * Complex.exp (Complex.I * w))) w := fun w ↦ by
    simpa only [Function.comp_def, mul_one, mul_comm, mul_left_comm, mul_assoc] using
      ((Complex.hasDerivAt_exp (Complex.I * w)).comp w
        ((hasDerivAt_id' w).const_mul Complex.I)).const_mul (t₀ : ℂ)
  have hcomp : ∀ {u : ℂ → ℂ}, AnalyticOnNhd ℂ u (Metric.ball (0 : ℂ) R₀) →
      ∀ θ : ℝ, HasDerivAt (fun s : ℝ ↦ u (z s)) (Complex.I * z θ * deriv u (z θ)) θ :=
    fun {u} hu θ ↦ (by simpa only [Function.comp_def, mul_comm] using
      (hu _ (by rw [Metric.mem_ball, dist_zero_right, norm_mul_cexp_I_ofReal ht0.le θ]; exact htR)
        ).differentiableAt.hasDerivAt.comp (θ : ℂ) (hzC θ) :
      HasDerivAt (fun w : ℂ ↦ u ((t₀ : ℂ) * Complex.exp (Complex.I * w))) _ (θ : ℂ)).comp_ofReal
  have hψ1 := hcomp han
  have hψ2 : ∀ θ, HasDerivAt (deriv ψ)
      (-(z θ * deriv g (z θ)) - z θ ^ 2 * deriv (deriv g) (z θ)) θ := fun θ ↦ by
    rw [show deriv ψ = fun s ↦ Complex.I * z s * deriv g (z s) from funext fun s ↦ (hψ1 s).deriv]
    convert (((hzC θ).comp_ofReal.const_mul Complex.I).mul (hcomp han.deriv θ)) using 1
    linear_combination -(z θ * deriv g (z θ) + z θ ^ 2 * deriv (deriv g) (z θ)) * Complex.I_sq
  have he : ∀ θ : ℝ, HasDerivAt e (-Complex.I * m * e θ) θ := fun θ ↦
    ((Complex.hasDerivAt_exp _).comp θ (by simpa only [Complex.ofReal_one, mul_one] using
      (hasDerivAt_id' θ).ofReal_comp.const_mul (-Complex.I * m))).congr_deriv (mul_comm _ _)
  have hF : ∀ θ, HasDerivAt (φ.tiltedCharFun t₀)
      ((deriv ψ θ - Complex.I * m * ψ θ) / ((φ.evalAt t₀ : ℝ) : ℂ) * e θ) θ := fun θ ↦
    ((((hψ1 θ).congr_deriv (hψ1 θ).deriv.symm).div_const _).mul (he θ)).congr_deriv (by ring)
  have hd := deriv_evalAt_complex_ofReal hφ (by rwa [abs_of_pos ht0])
  have hne : ((φ.evalAt t₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hφt
  constructor
  · rw [(hF 0).deriv, (hψ1 0).deriv]; simp only [ψ, g, z, e, m, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one, hd.1, evalAt_complex_ofReal, tiltedMean_def]
    push_cast; field_simp; ring
  · have hF2 := ((((hψ2 0).congr_deriv (hψ2 0).deriv.symm).fun_sub
      (((hψ1 0).congr_deriv (hψ1 0).deriv.symm).const_mul (Complex.I * m))).div_const
      ((φ.evalAt t₀ : ℝ) : ℂ)).fun_mul (he 0)
    rw [show deriv (φ.tiltedCharFun t₀) = fun θ ↦ (deriv ψ θ - Complex.I * m * ψ θ) /
      ((φ.evalAt t₀ : ℝ) : ℂ) * e θ from funext fun θ ↦ (hF θ).deriv, hF2.deriv,
      (hψ2 0).deriv, (hψ1 0).deriv]
    simp only [g, z, e, m, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, hd.1, hd.2,
      evalAt_complex_ofReal, tiltedVar_def, tiltedMean_def]; push_cast; field_simp
    rw [Complex.I_sq]; ring

/-- The first derivative of `φ.tiltedCharFun t₀` vanishes at `θ = 0`. -/
theorem deriv_tiltedCharFun_zero {φ : ℝ⟦X⟧} {R₀ t₀ : ℝ} (hφ : φ.OnOpenDisc R₀)
    (ht0 : 0 < t₀) (htR : t₀ < R₀) (hφt : φ.evalAt t₀ ≠ 0) :
    deriv (φ.tiltedCharFun t₀) 0 = 0 := (deriv_tiltedCharFun_pair hφ ht0 htR hφt).1

/-- The second derivative of `φ.tiltedCharFun t₀` at `θ = 0` equals `-(φ.tiltedVar t₀ : ℂ)`. -/
theorem deriv_deriv_tiltedCharFun_zero {φ : ℝ⟦X⟧} {R₀ t₀ : ℝ} (hφ : φ.OnOpenDisc R₀)
    (ht0 : 0 < t₀) (htR : t₀ < R₀) (hφt : φ.evalAt t₀ ≠ 0) :
    deriv (deriv (φ.tiltedCharFun t₀)) 0 = -(φ.tiltedVar t₀ : ℂ) :=
  (deriv_tiltedCharFun_pair hφ ht0 htR hφt).2

/-- **Local quadratic expansion**:
`φ.tiltedCharFun t₀ θ = 1 - (φ.tiltedVar t₀ / 2) θ² + O(|θ|³)` as `θ → 0`. -/
theorem tiltedCharFun_sub_quad_isBigO {φ : ℝ⟦X⟧} {R₀ t₀ : ℝ} (hφ : φ.OnOpenDisc R₀)
    (ht0 : 0 < t₀) (htR : t₀ < R₀) (hφt : φ.evalAt t₀ ≠ 0) :
    (fun θ : ℝ ↦ φ.tiltedCharFun t₀ θ - (1 - ((φ.tiltedVar t₀ : ℂ) / 2) * (θ : ℂ) ^ 2))
      =O[𝓝 0] (fun θ : ℝ ↦ |θ| ^ 3) := by
  have htay := (taylor_isLittleO_univ (x₀ := (0 : ℝ)) (contDiff_tiltedCharFun hφ ht0 htR 3)).isBigO
  have hcub : (fun θ : ℝ ↦ ((6 : ℝ)⁻¹ * θ ^ 3) • iteratedDeriv 3 (φ.tiltedCharFun t₀) 0)
      =O[𝓝 0] fun θ : ℝ ↦ (θ - 0) ^ 3 :=
    IsBigO.of_bound (‖iteratedDeriv 3 (φ.tiltedCharFun t₀) 0‖ / 6) <|
      Eventually.of_forall fun θ ↦ by
        rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv,
          abs_of_pos (by norm_num : (0 : ℝ) < 6), Real.norm_eq_abs]; ring_nf; exact le_rfl
  refine ((htay.add hcub).norm_right.congr_left fun θ ↦ ?_).congr_right fun θ ↦ by
    rw [sub_zero, norm_pow, Real.norm_eq_abs]
  simp only [taylorWithinEval_succ, taylor_within_zero_eval, sub_zero, iteratedDerivWithin_univ,
    Nat.factorial, iteratedDeriv_succ, iteratedDeriv_zero, tiltedCharFun_zero hφt,
    deriv_tiltedCharFun_zero hφ ht0 htR hφt, deriv_deriv_tiltedCharFun_zero hφ ht0 htR hφt,
    Complex.real_smul]; push_cast; ring

/-- **Local Gaussian norm envelope**: if `0 < φ.tiltedVar t₀`, there exists `δ ∈ (0, π)` such that
`‖φ.tiltedCharFun t₀ θ‖ ≤ exp(-(φ.tiltedVar t₀ / 4) * θ ^ 2)` for all `|θ| ≤ δ`. -/
theorem exists_norm_tiltedCharFun_le_exp_neg_sq {φ : ℝ⟦X⟧} {R₀ t₀ : ℝ} (hφ : φ.OnOpenDisc R₀)
    (ht0 : 0 < t₀) (htR : t₀ < R₀) (hφt : φ.evalAt t₀ ≠ 0) (hσ : 0 < φ.tiltedVar t₀) :
    ∃ δ : ℝ, 0 < δ ∧ δ < Real.pi ∧ ∀ θ : ℝ, |θ| ≤ δ →
      ‖φ.tiltedCharFun t₀ θ‖ ≤ Real.exp (-(φ.tiltedVar t₀ / 4) * θ ^ 2) := by
  obtain ⟨C, hCev⟩ := (tiltedCharFun_sub_quad_isBigO hφ ht0 htR hφt).bound
  obtain ⟨r, hr0, hr⟩ := Metric.eventually_nhds_iff.mp hCev
  set M : ℝ := max C 0; set σ2 : ℝ := φ.tiltedVar t₀; have hM0 : 0 ≤ M := le_max_right C 0
  set δ : ℝ := min (min (r / 2) (Real.pi / 2)) (min (min 1 (2 / σ2)) (σ2 / (4 * (M + 1))))
  refine ⟨δ, by positivity, ((min_le_left _ _).trans (min_le_right _ _)).trans_lt
    (half_lt_self Real.pi_pos), fun θ hθ ↦ ?_⟩
  have h1 : |θ| < r := (hθ.trans (min_le_of_left_le (min_le_left _ _))).trans_lt (half_lt_self hr0)
  have h2 : |θ| ≤ 1 := hθ.trans (min_le_of_right_le (min_le_of_left_le (min_le_left _ _)))
  have h3 : |θ| ≤ 2 / σ2 := hθ.trans (min_le_of_right_le (min_le_of_left_le (min_le_right _ _)))
  have h4 : |θ| ≤ σ2 / (4 * (M + 1)) := hθ.trans (min_le_of_right_le (min_le_right _ _))
  have hrem : ‖φ.tiltedCharFun t₀ θ - (1 - ((σ2 : ℂ) / 2) * (θ : ℂ) ^ 2)‖ ≤ M * |θ| ^ 3 := by
    have h := hr (by rwa [dist_zero_right, Real.norm_eq_abs])
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg θ) 3)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (abs_nonneg θ) 3))
  have hq : ‖(1 : ℂ) - ((σ2 : ℂ) / 2) * (θ : ℂ) ^ 2‖ = 1 - (σ2 / 2) * θ ^ 2 := by
    have hsq : θ ^ 2 ≤ 2 / σ2 := by
      rw [← sq_abs, sq]; exact (mul_le_mul h2 h3 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hnn : 0 ≤ 1 - (σ2 / 2) * θ ^ 2 := by
      linarith [(mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq
        (by field_simp [hσ.ne'] : (σ2 / 2) * (2 / σ2) = 1)]
    rw [show (1 : ℂ) - ((σ2 : ℂ) / 2) * (θ : ℂ) ^ 2 = ((1 - (σ2 / 2) * θ ^ 2 : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_real, Real.norm_of_nonneg hnn]
  have hcub : M * |θ| ^ 3 ≤ (σ2 / 4) * θ ^ 2 := by
    have hMle : M * |θ| ≤ σ2 / 4 := (mul_le_mul (le_add_of_nonneg_right zero_le_one) h4
      (abs_nonneg θ) (by linarith)).trans_eq (by field_simp [show (M + 1 : ℝ) ≠ 0 by linarith])
    rw [show M * |θ| ^ 3 = (M * |θ|) * θ ^ 2 by rw [pow_succ, sq_abs]; ring]
    exact mul_le_mul_of_nonneg_right hMle (sq_nonneg θ)
  have htri := norm_add_le (φ.tiltedCharFun t₀ θ - (1 - ((σ2 : ℂ) / 2) * (θ : ℂ) ^ 2))
    ((1 : ℂ) - ((σ2 : ℂ) / 2) * (θ : ℂ) ^ 2); rw [sub_add_cancel] at htri
  exact (by linarith : ‖φ.tiltedCharFun t₀ θ‖ ≤ -(σ2 / 4) * θ ^ 2 + 1).trans (Real.add_one_le_exp _)

/-- **Gaussian central limit convergence**:
`(φ.tiltedCharFun t₀ (u / √n)) ^ n → exp(-φ.tiltedVar t₀ * u ^ 2 / 2)` as `n → ∞`. -/
theorem tendsto_tiltedCharFun_div_sqrt_pow {φ : ℝ⟦X⟧} {R₀ t₀ : ℝ} (hφ : φ.OnOpenDisc R₀)
    (ht0 : 0 < t₀) (htR : t₀ < R₀) (hφt : φ.evalAt t₀ ≠ 0) (u : ℝ) :
    Tendsto (fun n : ℕ ↦ (φ.tiltedCharFun t₀ (u / Real.sqrt n)) ^ n)
      atTop (𝓝 (Complex.exp (-((φ.tiltedVar t₀ * u ^ 2 / 2 : ℝ) : ℂ)))) := by
  obtain ⟨C, hCev⟩ := (tiltedCharFun_sub_quad_isBigO hφ ht0 htR hφt).bound
  have hinv : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℂ) * (φ.tiltedCharFun t₀ (u / Real.sqrt n) - 1))
      atTop (𝓝 (-((φ.tiltedVar t₀ * u ^ 2 / 2 : ℝ) : ℂ))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [mul_zero] using hinv.const_mul (C * |u| ^ 3))
    have hθ0 : Tendsto (fun n : ℕ ↦ u / Real.sqrt n) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul u
    filter_upwards [eventually_ge_atTop 1, hθ0.eventually hCev] with n hn hCn
    have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsp : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnr; set θn : ℝ := u / Real.sqrt n
    have hrew : (n : ℂ) * (φ.tiltedCharFun t₀ θn - 1) - (-((φ.tiltedVar t₀ * u ^ 2 / 2 : ℝ) : ℂ)) =
        (n : ℂ) * (φ.tiltedCharFun t₀ θn - (1 - ((φ.tiltedVar t₀ : ℂ) / 2) * (θn : ℂ) ^ 2)) := by
      rw [show (θn : ℂ) ^ 2 = (u : ℂ) ^ 2 / (n : ℂ) by
        rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt hnr.le]; push_cast; rfl]
      push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)]; ring
    rw [hrew, norm_mul, Complex.norm_natCast]
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)] at hCn
    refine (mul_le_mul_of_nonneg_left hCn hnr.le).trans_eq ?_
    rw [abs_div, abs_of_pos hsp, div_pow, show Real.sqrt n ^ 3 = n * Real.sqrt n by
      rw [pow_succ, Real.sq_sqrt hnr.le]]; field_simp [hnr.ne', hsp.ne']
  simpa only [add_sub_cancel] using Complex.tendsto_one_add_pow_exp_of_tendsto hlim

/-! ### Saddle-Point Large Powers Asymptotic Theorem -/

private lemma evalAt_pow_onOpenDisc {f : ℝ⟦X⟧} {R₀ : ℝ} (hf : f.OnOpenDisc R₀)
    {z : ℂ} (hz : ‖z‖ < R₀) : ∀ n : ℕ, (f ^ n).evalAt z = (f.evalAt z) ^ n
  | 0 => by simp
  | n + 1 => by rw [pow_succ, pow_succ, (hf.pow n).evalAt_mul hf hz, evalAt_pow_onOpenDisc hf hz n]

private lemma tendsto_sqrt_mul_pow_zero {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    Tendsto (fun n : ℕ ↦ Real.sqrt n * η ^ n) atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ mul_le_mul_of_nonneg_right
      (by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
          simpa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ n)] using
            Real.sqrt_le_sqrt (show (n : ℝ) ≤ (n : ℝ) ^ 2 by nlinarith)) (pow_nonneg hη0.le n))
    (tendsto_self_mul_const_pow_of_lt_one hη0.le hη1)

private lemma norm_cexp_neg_I_mul_ofReal (a θ : ℝ) :
    ‖Complex.exp (-Complex.I * (a : ℂ) * (θ : ℂ))‖ = 1 := by
  rw [show -Complex.I * (a : ℂ) * (θ : ℂ) = Complex.I * ((-a * θ : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal]

private noncomputable def lpIntegrand (φ W : ℝ⟦X⟧) (t₀ : ℝ) (j : ℕ → ℕ) (n : ℕ) (θ : ℝ) : ℂ :=
  W.evalAt ((t₀ : ℂ) * Complex.exp (Complex.I * θ)) * (φ.tiltedCharFun t₀ θ) ^ n *
    Complex.exp (-Complex.I * (((j n : ℝ) - (n : ℝ) * φ.tiltedMean t₀ : ℝ) : ℂ) * θ)

private lemma continuous_lpIntegrand {φ W : ℝ⟦X⟧} {R₀ t₀ : ℝ} (hφ : φ.OnOpenDisc R₀)
    (hW : W.OnOpenDisc R₀) (ht0 : 0 < t₀) (htR : t₀ < R₀) (j : ℕ → ℕ) (n : ℕ) :
    Continuous (lpIntegrand φ W t₀ j n) :=
  ((hW.continuous_evalAt_circle ht0.le htR).mul
    ((contDiff_tiltedCharFun hφ ht0 htR 0).continuous.pow n)).mul
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))

private lemma tendsto_lpIntegrand_main {φ W : ℝ⟦X⟧} {R₀ t₀ δ M_W : ℝ} {j : ℕ → ℕ}
    (hφ : φ.OnOpenDisc R₀) (hW : W.OnOpenDisc R₀) (ht0 : 0 < t₀) (htR : t₀ < R₀)
    (hφt : φ.evalAt t₀ ≠ 0) (hσ : 0 < φ.tiltedVar t₀) (hδ0 : 0 < δ)
    (hW_bnd : ∀ θ : ℝ, ‖W.evalAt ((t₀ : ℂ) * Complex.exp (Complex.I * θ))‖ ≤ M_W)
    (hloc : ∀ θ : ℝ, |θ| ≤ δ → ‖φ.tiltedCharFun t₀ θ‖ ≤ Real.exp (-(φ.tiltedVar t₀ / 4) * θ ^ 2))
    (hj : Tendsto (fun n : ℕ ↦ ((j n : ℝ) - (n : ℝ) * φ.tiltedMean t₀) / Real.sqrt n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ((Real.sqrt n : ℝ) : ℂ) * ∫ θ in (-δ)..δ, lpIntegrand φ W t₀ j n θ) atTop
      (𝓝 (((W.evalAt t₀ : ℝ) : ℂ) * (Real.sqrt (2 * Real.pi / φ.tiltedVar t₀) : ℂ))) := by
  set σ2 : ℝ := φ.tiltedVar t₀; set m : ℝ := φ.tiltedMean t₀; let G := lpIntegrand φ W t₀ j
  have hM : 0 ≤ M_W := (norm_nonneg _).trans (hW_bnd 0)
  let H : ℕ → ℝ → ℂ := fun n u ↦
    (Set.Ioc (-δ * Real.sqrt n) (δ * Real.sqrt n)).indicator (fun v ↦ G n (v / Real.sqrt n)) u
  let L : ℝ → ℂ := fun u ↦ ((W.evalAt t₀ : ℝ) : ℂ) * Complex.exp (-((σ2 * u ^ 2 / 2 : ℝ) : ℂ))
  have hmain : Tendsto (fun n : ℕ ↦ ∫ u : ℝ, H n u) atTop (𝓝 (∫ u : ℝ, L u)) := by
    refine tendsto_integral_of_dominated_convergence (fun u ↦ M_W * Real.exp (-(σ2 / 4) * u ^ 2))
      (fun n ↦ ((continuous_lpIntegrand hφ hW ht0 htR j n).comp
        (continuous_id.div_const _)).aestronglyMeasurable.indicator measurableSet_Ioc)
      ((integrable_exp_neg_mul_sq (by positivity : 0 < σ2 / 4)).const_mul M_W)
      (fun n ↦ ae_of_all _ fun u ↦ ?_) (ae_of_all _ fun u ↦ ?_)
    · dsimp only [H]; by_cases hu : u ∈ Set.Ioc (-δ * Real.sqrt n) (δ * Real.sqrt n)
      · rw [Set.indicator_of_mem hu]
        have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hu)
        have hsp : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnr
        have habs : |u / Real.sqrt n| ≤ δ := by
          rw [abs_div, abs_of_pos hsp, div_le_iff₀ hsp, abs_le]; exact ⟨by linarith [hu.1], hu.2⟩
        simp only [G, lpIntegrand, norm_mul, norm_pow, norm_cexp_neg_I_mul_ofReal, mul_one]
        exact mul_le_mul (hW_bnd _) ((pow_le_pow_left₀ (norm_nonneg _) (hloc _ habs) n).trans_eq <|
          by rw [← Real.exp_nat_mul]; congr 1; rw [div_pow, Real.sq_sqrt hnr.le]
             field_simp [hnr.ne']) (by positivity) hM
      · rw [Set.indicator_of_notMem hu, norm_zero]; positivity
    · let θn : ℕ → ℝ := fun n ↦ u / Real.sqrt n
      have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      have hW_lim : Tendsto (fun n ↦ W.evalAt ((t₀ : ℂ) * Complex.exp (Complex.I * (θn n : ℂ))))
          atTop (𝓝 ((W.evalAt t₀ : ℝ) : ℂ)) := by
        simpa only [Function.comp_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
          evalAt_complex_ofReal] using ((hW.continuous_evalAt_circle ht0.le htR).tendsto 0).comp
            (by simpa only [Function.comp_apply, θn, div_eq_mul_inv, mul_zero] using
              (tendsto_inv_atTop_zero.comp hsqrt).const_mul u)
      have hphase : Tendsto (fun n ↦ Complex.exp (-Complex.I *
          (((j n : ℝ) - (n : ℝ) * m : ℝ) : ℂ) * (θn n : ℂ))) atTop (𝓝 1) := by
        have harg := ((Complex.continuous_ofReal.tendsto 0).comp
          (by simpa only [zero_mul] using hj.mul_const u)).const_mul (-Complex.I)
        simp only [Function.comp_def, mul_zero, Complex.ofReal_zero] at harg
        simpa only [Function.comp_def, Complex.exp_zero] using (Complex.continuous_exp.tendsto 0
          ).comp (harg.congr fun n ↦ by dsimp [θn]; push_cast; ring)
      have hGlim : Tendsto (fun n ↦ G n (θn n)) atTop (𝓝 (L u)) := by
        simpa only [G, lpIntegrand, L, mul_one] using
          (hW_lim.mul (tendsto_tiltedCharFun_div_sqrt_pow hφ ht0 htR hφt u)).mul hphase
      refine hGlim.congr' <| ((hsqrt.const_mul_atTop hδ0).eventually
        (eventually_gt_atTop (|u|))).mono fun n hn ↦ (Set.indicator_of_mem
          (⟨by linarith [(abs_lt.mp hn).1], by linarith [(abs_lt.mp hn).2]⟩ :
            u ∈ Set.Ioc (-δ * Real.sqrt n) (δ * Real.sqrt n)) _).symm
  have hL : ∫ u : ℝ, L u = ((W.evalAt t₀ : ℝ) : ℂ) * (Real.sqrt (2 * Real.pi / σ2) : ℂ) := by
    have hc : ∀ u : ℝ, Complex.exp (-((σ2 * u ^ 2 / 2 : ℝ) : ℂ)) =
        Complex.ofRealCLM (Real.exp (-(σ2 / 2) * u ^ 2)) := fun u ↦ by
      change _ = ((Real.exp _ : ℝ) : ℂ); rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    simp only [L, hc]; rw [integral_const_mul, Complex.ofRealCLM.integral_comp_comm
      (integrable_exp_neg_mul_sq (by positivity : 0 < σ2 / 2)), integral_gaussian (σ2 / 2),
      Complex.ofRealCLM_apply]; congr 2; field_simp [hσ.ne']
  refine (hL ▸ hmain).congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
  have hsp : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  rw [integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by nlinarith : -δ * Real.sqrt n ≤ δ * Real.sqrt n),
    intervalIntegral.integral_comp_div (f := G n) hsp.ne', neg_mul, neg_div,
    mul_div_cancel_right₀ _ hsp.ne', Complex.real_smul]

/-- **Large powers saddle-point asymptotic**: for analytic `φ W : ℝ⟦X⟧` on the disc of radius `R₀`
with `φ` nonnegative, `0 < constantCoeff φ`, `φ.coeffPeriod = 1`, `0 < t₀ < R₀`, `W.evalAt t₀ ≠ 0`,
and `(j n - n * φ.tiltedMean t₀) / √n → 0`,
`coeff (j n) (W * φ ^ n) ~ W.evalAt t₀ * φ.evalAt t₀ ^ n / (t₀ ^ (j n) * √(2π n · φ.tiltedVar t₀))`.
-/
theorem isEquivalent_coeff_mul_pow_of_coeffPeriod_eq_one {φ W : ℝ⟦X⟧} [HasNonnegCoeffs φ]
    (hφ0 : 0 < constantCoeff φ) (hper : φ.coeffPeriod = 1) {R₀ t₀ : ℝ}
    (hφ : φ.OnOpenDisc R₀) (hW : W.OnOpenDisc R₀) (ht0 : 0 < t₀) (htR : t₀ < R₀)
    (hWt0 : W.evalAt t₀ ≠ 0) {j : ℕ → ℕ}
    (hj : Tendsto (fun n : ℕ ↦ ((j n : ℝ) - (n : ℝ) * φ.tiltedMean t₀) / Real.sqrt n) atTop (𝓝 0)) :
    (fun n : ℕ ↦ coeff (j n) (W * φ ^ n)) ~[atTop] fun n : ℕ ↦
      W.evalAt t₀ * φ.evalAt t₀ ^ n /
        (t₀ ^ (j n) * Real.sqrt (2 * Real.pi * (n : ℝ) * φ.tiltedVar t₀)) := by
  have : HasTwoPosCoeffs φ := hasTwoPosCoeffs_of_coeffPeriod_eq_one hφ0 hper
  set c₀ : ℝ := φ.evalAt t₀; set m : ℝ := φ.tiltedMean t₀; set σ2 : ℝ := φ.tiltedVar t₀
  let G := lpIntegrand φ W t₀ j; let I : ℕ → ℝ := fun n ↦ (∫ θ in (-Real.pi)..Real.pi, G n θ).re
  have hc₀ : 0 < c₀ := evalAt_pos_of_hasTwoPosCoeffs hφ ht0 htR
  have hσ2 : 0 < σ2 := tiltedVar_pos_of_hasTwoPosCoeffs hφ ht0 htR
  obtain ⟨δ, hδ0, hδpi, hloc⟩ := exists_norm_tiltedCharFun_le_exp_neg_sq hφ ht0 htR hc₀.ne' hσ2
  obtain ⟨η, hη0, hη1, htb⟩ :=
    exists_lt_one_norm_div_evalAt_of_coeffPeriod_eq_one hφ0 hper hφ ht0 htR hδ0 hδpi.le
  set M_W : ℝ := ∑' k : ℕ, ‖coeff k W‖ * t₀ ^ k
  have hM : 0 ≤ M_W := tsum_nonneg fun _ ↦ by positivity
  have hW_bnd : ∀ θ : ℝ, ‖W.evalAt ((t₀ : ℂ) * Complex.exp (Complex.I * θ))‖ ≤ M_W := fun θ ↦ by
    have hz : ‖(t₀ : ℂ) * Complex.exp (Complex.I * θ)‖ < R₀ := by
      rwa [norm_mul_cexp_I_ofReal ht0.le]
    rw [evalAt_def]; exact (norm_tsum_le_tsum_norm (hW.summable_norm_smul_pow hz)).trans_eq
      (tsum_congr fun k ↦ by rw [norm_smul, norm_pow, norm_mul_cexp_I_ofReal ht0.le θ])
  have htail : ∀ a b : ℝ, (∀ θ ∈ Set.uIoc a b, δ ≤ |θ| ∧ |θ| ≤ Real.pi) →
      Tendsto (fun n : ℕ ↦ ((Real.sqrt n : ℝ) : ℂ) * ∫ θ in a..b, G n θ) atTop (𝓝 0) :=
    fun a b hab ↦ squeeze_zero_norm (a := fun n : ℕ ↦ M_W * |b - a| * (Real.sqrt n * η ^ n))
      (fun n ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg n)]
        have hint := intervalIntegral.norm_integral_le_of_norm_le_const (C := M_W * η ^ n)
          (f := G n) (a := a) (b := b) fun θ hθ ↦ by
            have hF : ‖φ.tiltedCharFun t₀ θ‖ ≤ η := by
              rw [tiltedCharFun, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hc₀.le,
                norm_cexp_neg_I_mul_ofReal, mul_one]
              exact (div_le_iff₀ hc₀).mpr (htb θ (hab θ hθ).1 (hab θ hθ).2)
            simp only [G, lpIntegrand, norm_mul, norm_pow, norm_cexp_neg_I_mul_ofReal, mul_one]
            exact mul_le_mul (hW_bnd θ) (pow_le_pow_left₀ (norm_nonneg _) hF n) (by positivity) hM
        linarith [mul_le_mul_of_nonneg_left hint (Real.sqrt_nonneg n)])
      (by simpa only [mul_zero] using (tendsto_sqrt_mul_pow_zero hη0 hη1).const_mul (M_W * |b - a|))
  have htl := htail (-Real.pi) (-δ) fun θ hθ ↦ by
    rw [Set.uIoc_of_le (by linarith)] at hθ; rw [abs_of_neg (hθ.2.trans_lt (neg_lt_zero.mpr hδ0))]
    exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have htr := htail δ Real.pi fun θ hθ ↦ by
    rw [Set.uIoc_of_le hδpi.le] at hθ; rw [abs_of_pos (hδ0.trans hθ.1)]; exact ⟨hθ.1.le, hθ.2⟩
  have hfull : Tendsto (fun n : ℕ ↦ ((Real.sqrt n : ℝ) : ℂ) * ∫ θ in (-Real.pi)..Real.pi, G n θ)
      atTop (𝓝 (((W.evalAt t₀ : ℝ) : ℂ) * (Real.sqrt (2 * Real.pi / σ2) : ℂ))) := by
    have hsum := (htl.add (tendsto_lpIntegrand_main hφ hW ht0 htR hc₀.ne' hσ2 hδ0 hW_bnd hloc hj)
      ).add htr; simp only [zero_add, add_zero] at hsum
    exact hsum.congr fun n ↦ by
      have hi := fun x y ↦ (continuous_lpIntegrand hφ hW ht0 htR j n).intervalIntegrable
        (μ := volume) x y
      rw [← mul_add, ← mul_add, intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
        intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
  have hne4 : Real.sqrt (2 * Real.pi / σ2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hre := (Complex.continuous_re.tendsto _).comp hfull
  simp only [Function.comp_def, Complex.re_ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    at hre
  have hdiv : Tendsto (fun n : ℕ ↦ Real.sqrt n * I n / (W.evalAt t₀ * Real.sqrt (2 * Real.pi / σ2)))
      atTop (𝓝 1) := by
    simpa only [I, div_self (mul_ne_zero hWt0 hne4)] using
      hre.div_const (W.evalAt t₀ * Real.sqrt (2 * Real.pi / σ2))
  refine isEquivalent_of_tendsto_one (hdiv.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_))
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hre_coeff : coeff (j n) (W * φ ^ n) = (t₀ ^ (j n))⁻¹ / (2 * Real.pi) * c₀ ^ n * I n := by
    have hc := congrArg Complex.re
      (coeff_eq_polar_integral_complex (hW.mul (hφ.pow n)) ht0 htR (j n))
    have hc₀C : ((φ.evalAt t₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₀.ne'
    have hint_eq : ∀ θ : ℝ, (W * φ ^ n).evalAt ((t₀ : ℂ) * Complex.exp (Complex.I * θ)) *
        Complex.exp (-(j n : ℂ) * Complex.I * θ) = ((c₀ : ℂ) ^ n) * G n θ := fun θ ↦ by
      have hz : ‖(t₀ : ℂ) * Complex.exp (Complex.I * θ)‖ < R₀ := by
        rwa [norm_mul_cexp_I_ofReal ht0.le]
      rw [hW.evalAt_mul (hφ.pow n) hz, evalAt_pow_onOpenDisc hφ hz n]
      simp only [G, lpIntegrand, tiltedCharFun, mul_pow, div_pow, ← Complex.exp_nat_mul]
      rw [← show Complex.exp ((n : ℂ) * (-Complex.I * (m : ℂ) * (θ : ℂ))) *
          Complex.exp (-Complex.I * (((j n : ℝ) - (n : ℝ) * m : ℝ) : ℂ) * (θ : ℂ)) =
          Complex.exp (-(j n : ℂ) * Complex.I * (θ : ℂ)) by
            rw [← Complex.exp_add]; congr 1; push_cast; ring]
      dsimp only [c₀, m]; field_simp [pow_ne_zero n hc₀C]
    simp_rw [hint_eq] at hc
    rwa [intervalIntegral.integral_const_mul, Complex.ofReal_re,
      show ((t₀ : ℂ) ^ j n)⁻¹ / (2 * (Real.pi : ℂ)) * ((c₀ : ℂ) ^ n *
        ∫ θ in (-Real.pi)..Real.pi, G n θ) = (((t₀ ^ j n)⁻¹ / (2 * Real.pi) * c₀ ^ n : ℝ) : ℂ) *
        ∫ θ in (-Real.pi)..Real.pi, G n θ by push_cast; ring, Complex.re_ofReal_mul] at hc
  have hsqrt_id : Real.sqrt (2 * Real.pi * (n : ℝ) * σ2) * Real.sqrt (2 * Real.pi / σ2) =
      2 * Real.pi * Real.sqrt n := by
    rw [← Real.sqrt_mul (by positivity), show 2 * Real.pi * (n : ℝ) * σ2 * (2 * Real.pi / σ2) =
      (2 * Real.pi) ^ 2 * (n : ℝ) by field_simp [hσ2.ne'],
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  simp only [Pi.div_apply, hre_coeff]
  rw [show (t₀ ^ j n)⁻¹ / (2 * Real.pi) * c₀ ^ n * I n /
      (W.evalAt t₀ * c₀ ^ n / (t₀ ^ j n * Real.sqrt (2 * Real.pi * (n : ℝ) * σ2))) =
      I n * Real.sqrt (2 * Real.pi * (n : ℝ) * σ2) / (2 * Real.pi * W.evalAt t₀) by
        field_simp [hWt0, pow_ne_zero n hc₀.ne', pow_ne_zero (j n) ht0.ne',
          (Real.sqrt_pos.mpr (by positivity) : 0 < Real.sqrt (2 * Real.pi * n * σ2)).ne',
          Real.pi_ne_zero],
    div_eq_div_iff (mul_ne_zero hWt0 hne4) (mul_ne_zero (by positivity) hWt0)]
  linear_combination I n * W.evalAt t₀ * hsqrt_id.symm

/-! ### Central Binomial Base-Case Witness -/

/-- **Central binomial asymptotic witness**: `((2 * n).choose n : ℝ) ~ 4 ^ n / √(π n)` as `n → ∞`,
instantiating `isEquivalent_coeff_mul_pow_of_coeffPeriod_eq_one` on `φ = (1 + X) ^ 2`, `W = 1`. -/
theorem isEquivalent_choose_two_mul :
    (fun n : ℕ ↦ ((2 * n).choose n : ℝ)) ~[atTop]
      fun n : ℕ ↦ 4 ^ n / Real.sqrt (Real.pi * (n : ℝ)) := by
  let φ : ℝ⟦X⟧ := (1 + X : ℝ⟦X⟧) ^ 2
  have hφ_exp : φ = 1 + (2 : ℝ) • X + X ^ 2 := by dsimp [φ]; rw [sq, two_smul]; ring
  have hper : φ.coeffPeriod = 1 := coeffPeriod_eq_one_of_coeff_one_pos <| by
    rw [hφ_exp, map_add, map_add, coeff_one, coeff_smul, coeff_X,
      show (X : ℝ⟦X⟧) ^ 2 = monomial 2 1 by rw [X_pow_eq], coeff_monomial]; norm_num
  have hφ_eval : φ.evalAt (1 : ℝ) = 4 := by dsimp [φ]; rw [evalAt_one_add_X_pow]; norm_num
  have hφ_mean : φ.tiltedMean 1 = 1 := by
    dsimp [φ]; rw [tiltedMean_one_add_X_pow 2 (by norm_num : (-1 : ℝ) < 1)]; norm_num
  have hφ_var : φ.tiltedVar 1 = 1 / 2 := by
    have hd1 : d⁄dX φ = (2 : ℝ) • (1 + X : ℝ⟦X⟧) := by rw [hφ_exp]; simp [two_smul]
    have hd2 : d⁄dX (d⁄dX φ) = C (2 : ℝ) := by rw [hd1]; simp [smul_eq_C_mul]
    rw [tiltedVar_def, hφ_mean, hφ_eval, hd2, hd1, (isEntire_one.add isEntire_X).evalAt_smul,
      evalAt_C, isEntire_one.evalAt_add isEntire_X, evalAt_one, evalAt_X]; norm_num
  refine ((isEquivalent_coeff_mul_pow_of_coeffPeriod_eq_one (φ := φ) (W := 1) (by simp [φ]) hper
      (((isEntire_one.add isEntire_X).pow 2).onOpenDisc 2) onOpenDisc_one zero_lt_one one_lt_two
      (by simp : (1 : ℝ⟦X⟧).evalAt (1 : ℝ) ≠ 0) (j := id)
      (tendsto_const_nhds.congr fun n ↦ by simp [hφ_mean])).congr_left
    (Eventually.of_forall fun n ↦ by
      have hp : ((1 + X : ℝ⟦X⟧) ^ (2 * n)) =
          (((Polynomial.X + 1 : Polynomial ℝ) ^ (2 * n) : Polynomial ℝ) : ℝ⟦X⟧) := by
        simp [add_comm]
      simp only [φ, id_eq, one_mul, ← pow_mul, hp, Polynomial.coeff_coe,
        Polynomial.coeff_X_add_one_pow])).trans
    (EventuallyEq.isEquivalent <| Eventually.of_forall fun n ↦ by
      simp only [id_eq, evalAt_one, one_mul, one_pow, hφ_eval, hφ_var]; congr 1; ring_nf)

end PowerSeries
