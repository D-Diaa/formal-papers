module

public import PaperLib.Analysis.Fourier.PaleyWienerSampling
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Normalized Sinc Function, Exponential Type, and Bernstein Spaces

This module develops the real and complex normalized cardinal sine `sincPi`, entire vector- and
scalar-valued functions of exponential type at most `σ`, the Bernstein spaces `B_σ^p(ℝ)` on `ℂ` and
`ℝ`, the vertical Phragmén–Lindelöf strip bound, difference-quotient regularization
`B_σ^∞(ℝ) → B_σ^2(ℝ)`, and the two-way `L²` Paley–Wiener theorem identifying `B_σ^2(ℝ)` (`0 ≤ σ`)
with functions bandlimited to `[-σ / (2π), σ / (2π)]`.

## Main definitions

* `PaperLib.Real.sincPi`, `PaperLib.Complex.sincPi`: real and complex normalized cardinal sine.
* `PaperLib.Complex.HasExponentialTypeLe`: entire functions of exponential type at most `σ`.
* `PaperLib.Complex.MemBernsteinLp`, `PaperLib.MeasureTheory.MemBernsteinLp`,
  `PaperLib.MeasureTheory.MemBernsteinLp.entireExt`: complex and real-line Bernstein classes
  `B_σ^p(ℝ)` and the canonical unique entire extension.

## Main results

* `PaperLib.Real.sincPi_eq_integral_cos`, `PaperLib.Real.contDiff_sincPi`,
  `PaperLib.Real.iteratedDeriv_sincPi_eq_integral`, `PaperLib.Real.iteratedDeriv_sincPi_even_zero`,
  `PaperLib.Real.iteratedDeriv_sincPi_odd_zero`, `PaperLib.Real.abs_iteratedDeriv_sincPi_le`,
  `PaperLib.Real.abs_iteratedDeriv_sincPi_le_div_abs`: real normalized cardinal sine, integral
  representations, `C^∞` regularity, iterated derivatives, and uniform/decay bounds.
* `PaperLib.Complex.differentiable_sincPi`, `PaperLib.Complex.analyticOnNhd_sincPi`,
  `PaperLib.Complex.sincPi_eq_integral_exp`, `PaperLib.Complex.sincPi_eq_integral_cos`,
  `PaperLib.Complex.norm_sincPi_le_exp_pi_mul_abs_im`,
  `PaperLib.Complex.norm_sincPi_le_exp_pi_mul_norm`: entire holomorphy, integral formulas, and
  exponential bounds for `PaperLib.Complex.sincPi`.
* `PaperLib.Complex.hasExponentialTypeLe_sincPi`,
  `PaperLib.Complex.HasExponentialTypeLe.comp_mul_left`,
  `PaperLib.Complex.HasExponentialTypeLe.comp_add_right`,
  `PaperLib.Complex.HasExponentialTypeLe.dslope`,
  `PaperLib.Complex.HasExponentialTypeLe.norm_le_mul_exp_abs_im_of_forall_real`: closure properties
  and the vertical Phragmén–Lindelöf strip bound.
* `PaperLib.Complex.memBernsteinLp_top_iff`,
  `PaperLib.Complex.MemBernsteinLp.norm_le_mul_exp_abs_im_of_top`,
  `PaperLib.Complex.MemBernsteinLp.dslope_zero_mem_two`,
  `PaperLib.Complex.memBernsteinLp_two_iff_exists_paleyWiener`,
  `PaperLib.MeasureTheory.MemBernsteinLp.entireExt_unique`,
  `PaperLib.MeasureTheory.memBernsteinLp_two_iff_isPaleyWiener`: difference-quotient regularization
  and the two-way `L²` Paley–Wiener equivalence.

## References

* R. E. A. C. Paley and N. Wiener, *Fourier Transforms in the Complex Domain*, AMS Colloquium
  Publications 19, 1934, DOI `10.1090/coll/019`.
* B. Ya. Levin, *Lectures on Entire Functions*, AMS Translations of Mathematical Monographs 150,
  1996, DOI `10.1090/mmono/150`.
* S. M. Nikol'skii, *Approximation of Functions of Several Variables and Imbedding Theorems*,
  Springer, 1975, DOI `10.1007/978-3-642-65711-5`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Real Topology

/-! ### Private analytic and measure-theoretic helpers -/

private lemma entire_eq_of_forall_real_eq {F G : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hG : Differentiable ℂ G) (h : ∀ t : ℝ, F t = G t) : F = G := by
  have hAnF : AnalyticOnNhd ℂ F univ := Complex.analyticOnNhd_univ_iff_differentiable.mpr hF
  have hAnG : AnalyticOnNhd ℂ G univ := Complex.analyticOnNhd_univ_iff_differentiable.mpr hG
  refine hAnF.eq_of_frequently_eq hAnG (z₀ := 0) ?_
  let u : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have htend : Tendsto (fun n : ℕ ↦ (u n : ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun n ↦ ?_⟩
    · have hreal : Tendsto u atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hreal
    · exact mem_compl_singleton_iff.mpr
        (Complex.ofReal_ne_zero.mpr (inv_ne_zero (Nat.cast_add_one_pos n).ne'))
  exact htend.frequently (.of_forall fun n ↦ h (u n))

private lemma norm_le_of_ae_le_of_continuous {g : ℝ → ℂ} (hg : Continuous g) {M : ℝ}
    (hae : ∀ᵐ x : ℝ ∂volume, ‖g x‖ ≤ M) (t : ℝ) : ‖g t‖ ≤ M := by
  by_contra! hlt
  have hopen : IsOpen {x : ℝ | M < ‖g x‖} := isOpen_lt continuous_const hg.norm
  have hnull : volume {x : ℝ | M < ‖g x‖} = 0 :=
    measure_mono_null (fun _ (hx : M < ‖g _‖) ↦ not_le_of_gt hx) (ae_iff.mp hae)
  exact (hopen.measure_pos volume ⟨t, hlt⟩).ne' hnull

private lemma le_two_max_mul_inv_one_add_sq {A B x v : ℝ} (hv0 : 0 ≤ v) (h1 : |x| ≤ 1 → v ≤ A)
    (h2 : 1 ≤ |x| → v ≤ B * (x ^ 2)⁻¹) : v ≤ (2 * max A B) * (1 + x ^ 2)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < 1 + x ^ 2)]
  by_cases hx : |x| ≤ 1
  · have hxsq : x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
    nlinarith [(h1 hx).trans (le_max_left A B)]
  · have hx1 : 1 ≤ |x| := le_of_not_ge hx
    have hxsq : 1 ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
    have hvx : v * x ^ 2 ≤ B := by
      have h2' := mul_le_mul_of_nonneg_right (h2 hx1) (sq_nonneg x)
      rwa [mul_assoc, inv_mul_cancel₀ (by positivity), mul_one] at h2'
    linarith [le_mul_of_one_le_right hv0 hxsq, le_max_right A B]
private lemma integrable_of_continuous_of_norm_le_inv_sq {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} (hg : Continuous g) {K : ℝ} (hb : ∀ x : ℝ, 1 ≤ |x| → ‖g x‖ ≤ K * (x ^ 2)⁻¹) :
    Integrable g volume := by
  obtain ⟨M₀, hM₀⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1 : ℝ) 1) hg.continuousOn
  exact (integrable_inv_one_add_sq.const_mul (2 * max M₀ K)).mono' hg.aestronglyMeasurable
    (.of_forall fun x ↦ le_two_max_mul_inv_one_add_sq (norm_nonneg _)
      (fun hx ↦ hM₀ x (abs_le.mp hx)) (hb x))

private lemma memLp_two_of_continuous_of_norm_le_inv_abs {g : ℝ → ℂ} (hg : Continuous g)
    {C : ℝ} (hb : ∀ x : ℝ, 1 ≤ |x| → ‖g x‖ ≤ C * |x|⁻¹) : MemLp g 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr ?_
  refine integrable_of_continuous_of_norm_le_inv_sq (hg.norm.pow 2) (K := C ^ 2) fun x hx ↦ ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (hb x hx) 2).trans_eq (by rw [mul_pow, inv_pow, sq_abs])

private lemma hasDerivAt_sin_pi_div_pi_zero :
    HasDerivAt (fun w : ℂ ↦ Complex.sin (Real.pi * w) / Real.pi) 1 0 := by
  have hlin : HasDerivAt (fun w : ℂ ↦ (Real.pi : ℂ) * w) (Real.pi : ℂ) 0 := by
    simpa using (hasDerivAt_id' (0 : ℂ)).const_mul (Real.pi : ℂ)
  have hsin : HasDerivAt (fun w : ℂ ↦ Complex.sin (Real.pi * w)) (Real.pi : ℂ) 0 := by
    simpa [Function.comp_def] using (Complex.hasDerivAt_sin ((Real.pi : ℂ) * 0)).comp (0 : ℂ) hlin
  convert hsin.div_const (Real.pi : ℂ) using 1
  exact (div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)).symm

private lemma differentiable_dslope_sin_pi :
    Differentiable ℂ (dslope (fun w : ℂ ↦ Complex.sin (Real.pi * w) / Real.pi) 0) := by
  have hd : Differentiable ℂ fun w : ℂ ↦ Complex.sin (Real.pi * w) / Real.pi := by fun_prop
  exact differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope univ_mem).mpr hd.differentiableOn)

/-! ### 1. Real Normalized Sinc Function `PaperLib.Real.sincPi` -/

namespace PaperLib.Real

open _root_.Real

/-- The normalized real cardinal sine `sinc_π(x) = sinc(π x)`, equal to `sin(π x) / (π x)` for
`x ≠ 0` and `1` at `x = 0`. -/
noncomputable def sincPi (x : ℝ) : ℝ := Real.sinc (Real.pi * x)
theorem sincPi_def (x : ℝ) : sincPi x = Real.sinc (Real.pi * x) := by unfold sincPi; rfl
@[simp, grind =] theorem sincPi_zero : sincPi 0 = 1 := by simp [sincPi]
/-- Away from `0`, `Real.sincPi x = sin(π x) / (π x)`. -/
theorem sincPi_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    sincPi x = Real.sin (Real.pi * x) / (Real.pi * x) :=
  Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hx)
@[simp, grind =] theorem sincPi_neg (x : ℝ) : sincPi (-x) = sincPi x := by simp [sincPi, mul_neg]
/-- `Real.sincPi` is continuous on `ℝ`. -/
@[fun_prop] theorem continuous_sincPi : Continuous sincPi := by unfold sincPi; fun_prop
/-- At integer nodes `k : ℤ`, `sincPi k` equals the Kronecker delta `δ_{k, 0}`. -/
theorem sincPi_intCast (k : ℤ) : sincPi (k : ℝ) = if k = 0 then 1 else 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · simp only [hk, ↓reduceIte]
    rw [sincPi_of_ne_zero (Int.cast_ne_zero.mpr hk), mul_comm, Real.sin_int_mul_pi, zero_div]
/-- At every nonzero integer `k ≠ 0`, `sincPi k = 0`. -/
theorem sincPi_intCast_of_ne_zero {k : ℤ} (hk : k ≠ 0) : sincPi (k : ℝ) = 0 := by
  simp [sincPi_intCast, hk]
/-- Uniform bound `|sincPi x| ≤ 1` on `ℝ`. -/
theorem abs_sincPi_le_one (x : ℝ) : |sincPi x| ≤ 1 := Real.abs_sinc_le_one (Real.pi * x)
/-- Decay bound `|sincPi x| ≤ (π |x|)⁻¹` for `x ≠ 0`. -/
theorem abs_sincPi_le_inv_pi_mul_abs {x : ℝ} (hx : x ≠ 0) :
    |sincPi x| ≤ (Real.pi * |x|)⁻¹ := by
  rw [sincPi_of_ne_zero hx, abs_div, abs_mul, abs_of_pos Real.pi_pos, ← one_div]
  exact div_le_div_of_nonneg_right (abs_sin_le_one _) (by positivity)

/-- Cosine integral representation `sincPi x = ∫_0^1 cos(π x ξ) dξ`. -/
theorem sincPi_eq_integral_cos (x : ℝ) :
    sincPi x = ∫ ξ in (0 : ℝ)..1, Real.cos (Real.pi * x * ξ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hne : Real.pi * x ≠ 0 := mul_ne_zero Real.pi_ne_zero hx
    have hd : ∀ ξ ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * x * t) / (Real.pi * x))
          (Real.cos (Real.pi * x * ξ)) ξ := fun ξ _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi * x * t) (Real.pi * x) ξ := by
        simpa using (hasDerivAt_id' ξ).const_mul (Real.pi * x)
      convert hlin.sin.div_const (Real.pi * x) using 1
      field_simp [hne]
    have hint : IntervalIntegrable (fun ξ : ℝ ↦ Real.cos (Real.pi * x * ξ)) volume 0 1 :=
      (by fun_prop : Continuous fun ξ : ℝ ↦ Real.cos (Real.pi * x * ξ)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, sincPi_of_ne_zero hx]; simp

/-- `Real.sincPi` is `C^∞`-smooth on `ℝ`. -/
theorem contDiff_sincPi : ContDiff ℝ (⊤ : ℕ∞) sincPi := by
  have heq : sincPi = fun x : ℝ ↦
      Complex.reCLM (dslope (fun w : ℂ ↦ Complex.sin (Real.pi * w) / Real.pi) 0
        (Complex.ofRealCLM x)) := by
    ext x
    rcases eq_or_ne x 0 with rfl | hx
    · simp [hasDerivAt_sin_pi_div_pi_zero.deriv]
    · have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
      simp only [Complex.ofRealCLM_apply, dslope_of_ne _ hxc, slope_def_field, mul_zero,
        Complex.sin_zero, zero_div, sub_zero, sincPi_of_ne_zero hx]
      rw [div_div, ← Complex.ofReal_mul, ← Complex.ofReal_sin, ← Complex.ofReal_div]; rfl
  rw [heq]
  exact Complex.reCLM.contDiff.comp
    ((differentiable_dslope_sin_pi.contDiff.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff)

/-- Integral representation for the `m`-th derivative of `Real.sincPi`:
`sincPi^{(m)}(x) = ∫_0^1 (π ξ)^m cos(π x ξ + m π / 2) dξ`. -/
theorem iteratedDeriv_sincPi_eq_integral (m : ℕ) (x : ℝ) :
    iteratedDeriv m sincPi x =
      ∫ ξ in (0 : ℝ)..1, (Real.pi * ξ) ^ m * Real.cos (Real.pi * x * ξ + m * Real.pi / 2) := by
  induction m generalizing x with
  | zero => simp [sincPi_eq_integral_cos]
  | succ m ih =>
    rw [iteratedDeriv_succ, funext ih]
    let F : ℝ → ℝ → ℝ := fun y ξ ↦
      (Real.pi * ξ) ^ m * Real.cos (Real.pi * y * ξ + m * Real.pi / 2)
    let F' : ℝ → ℝ → ℝ := fun y ξ ↦
      (Real.pi * ξ) ^ (m + 1) * Real.cos (Real.pi * y * ξ + ↑(m + 1) * Real.pi / 2)
    have h_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) (volume.restrict (uIoc 0 1)) :=
      .of_forall fun y ↦ (by fun_prop : Continuous (F y)).aestronglyMeasurable
    have h_int : IntervalIntegrable (F x) volume 0 1 :=
      (by fun_prop : Continuous (F x)).intervalIntegrable 0 1
    have h_meas' : AEStronglyMeasurable (F' x) (volume.restrict (uIoc 0 1)) :=
      (by fun_prop : Continuous (F' x)).aestronglyMeasurable
    let bound : ℝ → ℝ := fun ξ ↦ |Real.pi * ξ| ^ (m + 1)
    have h_bound : ∀ᵐ ξ ∂volume, ξ ∈ uIoc 0 1 → ∀ y ∈ ball x 1, ‖F' y ξ‖ ≤ bound ξ :=
      .of_forall fun ξ _ y _ ↦ by
        rw [Real.norm_eq_abs]
        change |(Real.pi * ξ) ^ (m + 1) * Real.cos (Real.pi * y * ξ + ↑(m + 1) * Real.pi / 2)| ≤
          |Real.pi * ξ| ^ (m + 1)
        rw [abs_mul, abs_pow]
        exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) (abs_cos_le_one _)
    have h_bound_int : IntervalIntegrable bound volume 0 1 :=
      (by fun_prop : Continuous bound).intervalIntegrable 0 1
    have h_diff : ∀ᵐ ξ ∂volume, ξ ∈ uIoc 0 1 → ∀ y ∈ ball x 1,
        HasDerivAt (F · ξ) (F' y ξ) y := .of_forall fun ξ _ y _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi * t * ξ + m * Real.pi / 2) (Real.pi * ξ) y := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          ((hasDerivAt_id' y).const_mul (Real.pi * ξ)).add_const (m * Real.pi / 2)
      refine ((hlin.cos).const_mul ((Real.pi * ξ) ^ m)).congr_deriv ?_
      have hcos : Real.cos (Real.pi * y * ξ + ↑(m + 1) * Real.pi / 2) =
          -Real.sin (Real.pi * y * ξ + m * Real.pi / 2) := by
        rw [show Real.pi * y * ξ + ↑(m + 1) * Real.pi / 2 =
          (Real.pi * y * ξ + m * Real.pi / 2) + Real.pi / 2 by push_cast; ring,
          Real.cos_add_pi_div_two]
      simp only [F', hcos, pow_succ]; ring
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (ball_mem_nhds x zero_lt_one) h_meas h_int h_meas' h_bound h_bound_int h_diff).2.deriv

/-- Even-order derivatives of `Real.sincPi` at `0`:
`sincPi^{(2j)}(0) = (-1)^j π^{2j} / (2j + 1)`. -/
theorem iteratedDeriv_sincPi_even_zero (j : ℕ) :
    iteratedDeriv (2 * j) sincPi 0 = (-1 : ℝ) ^ j * Real.pi ^ (2 * j) / (2 * j + 1) := by
  rw [iteratedDeriv_sincPi_eq_integral]
  have hcongr : ∀ ξ : ℝ,
      (Real.pi * ξ) ^ (2 * j) * Real.cos (Real.pi * 0 * ξ + ↑(2 * j) * Real.pi / 2) =
        ((-1 : ℝ) ^ j * Real.pi ^ (2 * j)) * ξ ^ (2 * j) := fun ξ ↦ by
    rw [show Real.pi * 0 * ξ + ↑(2 * j) * Real.pi / 2 = j * Real.pi by push_cast; ring,
      Real.cos_nat_mul_pi, mul_pow]; ring
  simp_rw [hcongr, intervalIntegral.integral_const_mul, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]; push_cast; ring

/-- Odd-order derivatives of `Real.sincPi` at `0` vanish: `sincPi^{(2j + 1)}(0) = 0`. -/
theorem iteratedDeriv_sincPi_odd_zero (j : ℕ) :
    iteratedDeriv (2 * j + 1) sincPi 0 = 0 := by
  rw [iteratedDeriv_sincPi_eq_integral]
  have hcongr : ∀ ξ : ℝ,
      (Real.pi * ξ) ^ (2 * j + 1) * Real.cos (Real.pi * 0 * ξ + ↑(2 * j + 1) * Real.pi / 2) = 0 :=
    fun ξ ↦ by
      rw [show Real.pi * 0 * ξ + ↑(2 * j + 1) * Real.pi / 2 = j * Real.pi + Real.pi / 2 by
        push_cast; ring, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero, mul_zero]
  simp_rw [hcongr, intervalIntegral.integral_zero]

/-- Uniform derivative bound `|sincPi^{(m)}(x)| ≤ π^m` for all `m : ℕ` and `x : ℝ`. -/
theorem abs_iteratedDeriv_sincPi_le (m : ℕ) (x : ℝ) :
    |iteratedDeriv m sincPi x| ≤ Real.pi ^ m := by
  rw [iteratedDeriv_sincPi_eq_integral, ← Real.norm_eq_abs]
  have hbd : ∀ ξ ∈ Ioc (0 : ℝ) 1,
      ‖(Real.pi * ξ) ^ m * Real.cos (Real.pi * x * ξ + m * Real.pi / 2)‖ ≤ Real.pi ^ m :=
    fun ξ hξ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (mul_nonneg Real.pi_pos.le hξ.1.le)]
      exact (mul_le_of_le_one_right (pow_nonneg (mul_nonneg Real.pi_pos.le hξ.1.le) m)
        (abs_cos_le_one _)).trans (pow_le_pow_left₀ (mul_nonneg Real.pi_pos.le hξ.1.le)
          (mul_le_of_le_one_right Real.pi_pos.le hξ.2) m)
  simpa using intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (.of_forall fun ξ hξ ↦ hbd ξ hξ) (intervalIntegrable_const (μ := volume))

/-- Quantitative `O(|x|⁻¹)` decay bound for all derivatives of `Real.sincPi`:
`|sincPi^{(m)}(x)| ≤ 2 π^m / (π |x|)` for `x ≠ 0`. -/
theorem abs_iteratedDeriv_sincPi_le_div_abs (m : ℕ) {x : ℝ} (hx : x ≠ 0) :
    |iteratedDeriv m sincPi x| ≤ 2 * Real.pi ^ m / (Real.pi * |x|) := by
  rcases m with _ | n
  · simp only [iteratedDeriv_zero, pow_zero, mul_one]
    exact (abs_sincPi_le_inv_pi_mul_abs hx).trans
      ((one_div _).symm.trans_le
        (div_le_div_of_nonneg_right one_le_two (mul_nonneg Real.pi_pos.le (abs_nonneg x))))
  · rw [iteratedDeriv_sincPi_eq_integral]
    have hne : Real.pi * x ≠ 0 := mul_ne_zero Real.pi_ne_zero hx
    have hden_pos : 0 < Real.pi * |x| := mul_pos Real.pi_pos (abs_pos.mpr hx)
    let θ : ℝ → ℝ := fun ξ ↦ Real.pi * x * ξ + ↑(n + 1) * Real.pi / 2
    let H : ℝ → ℝ := fun ξ ↦ (Real.pi * ξ) ^ (n + 1) * Real.sin (θ ξ) / (Real.pi * x)
    let g : ℝ → ℝ := fun ξ ↦
      ((n + 1 : ℝ) * Real.pi * (Real.pi * ξ) ^ n) * Real.sin (θ ξ) / (Real.pi * x)
    let f : ℝ → ℝ := fun ξ ↦ (Real.pi * ξ) ^ (n + 1) * Real.cos (θ ξ)
    have hd : ∀ ξ ∈ uIcc (0 : ℝ) 1, HasDerivAt H (f ξ + g ξ) ξ := fun ξ _ ↦ by
      have hθ : HasDerivAt θ (Real.pi * x) ξ := by
        simpa [θ, mul_assoc] using
          ((hasDerivAt_id' ξ).const_mul (Real.pi * x)).add_const (↑(n + 1) * Real.pi / 2)
      have hp : HasDerivAt (fun t : ℝ ↦ (Real.pi * t) ^ (n + 1))
          ((n + 1 : ℝ) * Real.pi * (Real.pi * ξ) ^ n) ξ := by
        have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi ξ := by
          simpa using (hasDerivAt_id' ξ).const_mul Real.pi
        convert hlin.pow (n + 1) using 1
        simp only [Nat.add_sub_cancel]; push_cast; ring
      convert (hp.mul hθ.sin).div_const (Real.pi * x) using 1
      dsimp only [f, g]; field_simp [hne]; ring
    have hint_f : IntervalIntegrable f volume 0 1 :=
      (by fun_prop : Continuous f).intervalIntegrable 0 1
    have hint_g : IntervalIntegrable g volume 0 1 :=
      (by fun_prop : Continuous g).intervalIntegrable 0 1
    have hibp : H 1 - H 0 = (∫ ξ in (0 : ℝ)..1, f ξ) + ∫ ξ in (0 : ℝ)..1, g ξ := by
      rw [← intervalIntegral.integral_add hint_f hint_g]
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hint_f.add hint_g)).symm
    have hH0 : H 0 = 0 := by simp [H]
    change |∫ ξ in (0 : ℝ)..1, f ξ| ≤ _
    rw [show ∫ ξ in (0 : ℝ)..1, f ξ = H 1 - ∫ ξ in (0 : ℝ)..1, g ξ by linarith]
    have hH1 : |H 1| ≤ Real.pi ^ (n + 1) / (Real.pi * |x|) := by
      simp only [H, mul_one, abs_div, abs_mul, abs_pow, abs_of_pos Real.pi_pos]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (pow_nonneg Real.pi_pos.le _) (abs_sin_le_one _)) hden_pos.le
    let dom : ℝ → ℝ := fun ξ ↦ (Real.pi ^ (n + 1) / (Real.pi * |x|)) * ((n + 1 : ℝ) * ξ ^ n)
    have hdom_le : ∀ ξ ∈ Ioc (0 : ℝ) 1, ‖g ξ‖ ≤ dom ξ := fun ξ hξ ↦ by
      rw [Real.norm_eq_abs]
      have hnum_nn : 0 ≤ (n + 1 : ℝ) * Real.pi * (Real.pi * ξ) ^ n :=
        mul_nonneg (mul_nonneg (Nat.cast_add_one_pos n).le Real.pi_pos.le)
          (pow_nonneg (mul_nonneg Real.pi_pos.le hξ.1.le) n)
      have h1 : |((n + 1 : ℝ) * Real.pi * (Real.pi * ξ) ^ n) * Real.sin (θ ξ)| ≤
          (n + 1 : ℝ) * Real.pi * (Real.pi * ξ) ^ n := by
        rw [abs_mul, abs_of_nonneg hnum_nn]
        exact mul_le_of_le_one_right hnum_nn (abs_sin_le_one _)
      dsimp only [g, dom]; rw [abs_div, abs_mul Real.pi x, abs_of_pos Real.pi_pos]
      refine (div_le_div_of_nonneg_right h1 hden_pos.le).trans_eq ?_
      rw [mul_pow, pow_succ]; ring
    have hdom_int : ∫ ξ in (0 : ℝ)..1, dom ξ = Real.pi ^ (n + 1) / (Real.pi * |x|) := by
      simp only [dom, intervalIntegral.integral_const_mul, integral_pow, one_pow,
        zero_pow (Nat.succ_ne_zero n), sub_zero]
      have hne_n : (n : ℝ) + 1 ≠ 0 := (Nat.cast_add_one_pos n).ne'
      field_simp [hne_n]
    have hg_bd : |∫ ξ in (0 : ℝ)..1, g ξ| ≤ Real.pi ^ (n + 1) / (Real.pi * |x|) := by
      rw [← Real.norm_eq_abs]
      exact (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (.of_forall fun ξ hξ ↦ hdom_le ξ hξ)
        ((by fun_prop : Continuous dom).intervalIntegrable 0 1)).trans_eq hdom_int
    exact (abs_sub _ _).trans ((add_le_add hH1 hg_bd).trans_eq (by ring))

end PaperLib.Real

/-! ### 2. Complex Normalized Sinc Function `PaperLib.Complex.sincPi` -/

namespace PaperLib.Complex

open _root_.Complex

/-- The complex normalized cardinal sine `sinc_π(z)`, defined as the holomorphic difference quotient
`dslope (fun w ↦ sin(π w) / π) 0 z` (`sin(π z) / (π z)` for `z ≠ 0` and `1` at `z = 0`). -/
noncomputable def sincPi (z : ℂ) : ℂ :=
  dslope (fun w : ℂ ↦ Complex.sin (Real.pi * w) / Real.pi) 0 z
theorem sincPi_def (z : ℂ) :
    sincPi z = dslope (fun w : ℂ ↦ Complex.sin (Real.pi * w) / Real.pi) 0 z := by
  unfold sincPi; rfl
@[simp, grind =] theorem sincPi_zero : sincPi 0 = 1 := by
  rw [sincPi_def, dslope_same, hasDerivAt_sin_pi_div_pi_zero.deriv]
/-- Away from `0`, `PaperLib.Complex.sincPi z = sin(π z) / (π z)`. -/
theorem sincPi_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    sincPi z = Complex.sin (Real.pi * z) / (Real.pi * z) := by
  rw [sincPi_def, dslope_of_ne _ hz, slope_def_field]; simp [div_div, mul_comm]
@[simp, grind =] theorem sincPi_neg (z : ℂ) : sincPi (-z) = sincPi z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [sincPi_of_ne_zero (neg_ne_zero.mpr hz), sincPi_of_ne_zero hz, mul_neg, Complex.sin_neg,
      neg_div_neg_eq]
@[simp, grind =] theorem sincPi_ofReal (x : ℝ) :
    sincPi (x : ℂ) = (PaperLib.Real.sincPi x : ℂ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [sincPi_of_ne_zero (ofReal_ne_zero.mpr hx), PaperLib.Real.sincPi_of_ne_zero hx]
    push_cast; rfl
/-- At integer nodes `k : ℤ`, `PaperLib.Complex.sincPi k` equals the Kronecker delta `δ_{k, 0}`. -/
theorem sincPi_intCast (k : ℤ) : sincPi (k : ℂ) = if k = 0 then 1 else 0 := by
  rw [show (k : ℂ) = ((k : ℝ) : ℂ) by simp, sincPi_ofReal, PaperLib.Real.sincPi_intCast]
  split_ifs <;> simp
/-- `Complex.sincPi` is an entire function on `ℂ`. -/
@[fun_prop] theorem differentiable_sincPi : Differentiable ℂ sincPi := differentiable_dslope_sin_pi
/-- `Complex.sincPi` is continuous on `ℂ`. -/
@[fun_prop] theorem continuous_sincPi : Continuous sincPi := differentiable_sincPi.continuous
/-- `Complex.sincPi` is complex analytic on `Set.univ`. -/
theorem analyticOnNhd_sincPi : AnalyticOnNhd ℂ sincPi Set.univ :=
  analyticOnNhd_univ_iff_differentiable.mpr differentiable_sincPi

/-- Exponential integral representation `sincPi z = 2⁻¹ * ∫_{-1}^1 exp(i π z ξ) dξ`. -/
theorem sincPi_eq_integral_exp (z : ℂ) :
    sincPi z = (2 : ℂ)⁻¹ * ∫ ξ in (-1 : ℝ)..1, Complex.exp (Complex.I * Real.pi * z * ξ) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [show (1 : ℝ) - -1 = 2 by norm_num]
  · let c : ℂ := Complex.I * Real.pi * z
    have hc : c ≠ 0 :=
      mul_ne_zero (mul_ne_zero Complex.I_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) hz
    have hd : ∀ ξ ∈ uIcc (-1 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ Complex.exp (c * t) / c) (Complex.exp (c * ξ)) ξ := fun ξ _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c ξ := by
        simpa using (ofRealCLM.hasDerivAt (x := ξ)).const_mul c
      convert hlin.cexp.div_const c using 1; field_simp [hc]
    have hint : IntervalIntegrable (fun ξ : ℝ ↦ Complex.exp (c * ξ)) volume (-1) 1 :=
      (by fun_prop : Continuous fun ξ : ℝ ↦ Complex.exp (c * ξ)).intervalIntegrable (-1) 1
    rw [show (fun ξ : ℝ ↦ Complex.exp (Complex.I * Real.pi * z * ξ)) =
      (fun ξ : ℝ ↦ Complex.exp (c * ξ)) from rfl,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, sincPi_of_ne_zero hz, Complex.sin]
    simp only [c, ofReal_one, ofReal_neg, mul_one, mul_neg]
    have hpz : (Real.pi : ℂ) * z ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) hz
    rw [show Complex.I * ↑Real.pi * z = ↑Real.pi * z * Complex.I by ring,
      show -(↑Real.pi * z * Complex.I) = -(↑Real.pi * z) * Complex.I by ring]
    field_simp [hpz, Complex.I_ne_zero]; rw [Complex.I_sq]; ring

/-- Cosine integral representation `sincPi z = ∫_0^1 cos(π z ξ) dξ`. -/
theorem sincPi_eq_integral_cos (z : ℂ) :
    sincPi z = ∫ ξ in (0 : ℝ)..1, Complex.cos (Real.pi * z * ξ) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · let c : ℂ := Real.pi * z
    have hc : c ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) hz
    have hd : ∀ ξ ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ Complex.sin (c * t) / c) (Complex.cos (c * ξ)) ξ := fun ξ _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c ξ := by
        simpa using (ofRealCLM.hasDerivAt (x := ξ)).const_mul c
      have hsin : HasDerivAt (fun t : ℝ ↦ Complex.sin (c * (t : ℂ)))
          (Complex.cos (c * ξ) * c) ξ := by
        simpa [Function.comp_def, ContinuousLinearMap.smulRight_apply, mul_comm] using
          ((Complex.hasDerivAt_sin (c * ξ)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt ξ hlin
      convert hsin.div_const c using 1; field_simp [hc]
    have hint : IntervalIntegrable (fun ξ : ℝ ↦ Complex.cos (c * ξ)) volume 0 1 :=
      (by fun_prop : Continuous fun ξ : ℝ ↦ Complex.cos (c * ξ)).intervalIntegrable 0 1
    rw [show (fun ξ : ℝ ↦ Complex.cos (Real.pi * z * ξ)) =
      (fun ξ : ℝ ↦ Complex.cos (c * ξ)) from rfl,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, sincPi_of_ne_zero hz]
    simp [c]

/-- Vertical exponential growth bound `‖sincPi z‖ ≤ exp(π |Im z|)`. -/
theorem norm_sincPi_le_exp_pi_mul_abs_im (z : ℂ) :
    ‖sincPi z‖ ≤ Real.exp (Real.pi * |z.im|) := by
  rw [sincPi_eq_integral_exp, norm_mul, norm_inv, Complex.norm_ofNat]
  have hbd : ∀ ξ ∈ Ioc (-1 : ℝ) 1,
      ‖Complex.exp (Complex.I * Real.pi * z * ξ)‖ ≤ Real.exp (Real.pi * |z.im|) := fun ξ hξ ↦ by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hre : (Complex.I * Real.pi * z * ξ).re = -(Real.pi * z.im * ξ) := by simp [mul_re, mul_im]
    rw [hre]
    have hξabs : |ξ| ≤ 1 := abs_le.mpr ⟨hξ.1.le, hξ.2⟩
    calc -(Real.pi * z.im * ξ) ≤ |-(Real.pi * z.im * ξ)| := le_abs_self _
      _ = Real.pi * |z.im| * |ξ| := by
        rw [abs_neg, _root_.abs_mul, _root_.abs_mul, abs_of_pos Real.pi_pos]
      _ ≤ Real.pi * |z.im| * 1 := by gcongr
      _ = Real.pi * |z.im| := mul_one _
  have hint := intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (-1 : ℝ) ≤ 1)
    (.of_forall fun ξ hξ ↦ hbd ξ hξ) (intervalIntegrable_const (μ := volume))
  simp only [intervalIntegral.integral_const, show (1 : ℝ) - -1 = 2 by norm_num,
    smul_eq_mul] at hint
  linarith

/-- Radial exponential growth bound `‖sincPi z‖ ≤ exp(π ‖z‖)`. -/
theorem norm_sincPi_le_exp_pi_mul_norm (z : ℂ) :
    ‖sincPi z‖ ≤ Real.exp (Real.pi * ‖z‖) :=
  (norm_sincPi_le_exp_pi_mul_abs_im z).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_im_le_norm z) Real.pi_pos.le))

private lemma norm_sincPi_le_exp_div_of_one_le_abs {η x : ℝ} (y : ℝ) (hη : 0 < η)
    (hx : 1 ≤ |x|) :
    ‖sincPi ((η : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))‖ ≤
      Real.exp (Real.pi * η * |y|) / (Real.pi * η * |x|) := by
  let w : ℂ := (η : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)
  have hxne : x ≠ 0 := by rintro rfl; norm_num at hx
  have hwne : w ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hη.ne') fun h0 ↦
    hxne (by simpa using congrArg re h0)
  change ‖sincPi w‖ ≤ _
  rw [sincPi_of_ne_zero hwne, norm_div]
  have hden : Real.pi * η * |x| ≤ ‖(Real.pi : ℂ) * w‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
    rw [norm_mul, norm_real, Real.norm_of_nonneg hη.le]
    exact mul_le_mul_of_nonneg_left (by simpa using abs_re_le_norm ((x : ℂ) + (y : ℂ) * Complex.I))
      hη.le
  have hnum : ‖Complex.sin (Real.pi * w)‖ ≤ Real.exp (Real.pi * η * |y|) := by
    rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    have h1 : ‖Complex.exp (-(Real.pi * w) * Complex.I)‖ ≤ Real.exp (Real.pi * η * |y|) := by
      rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
      have hre : (-(Real.pi * w) * Complex.I).re = Real.pi * η * y := by
        simp [w, mul_re, mul_im, add_re, add_im]; ring
      rw [hre]; exact mul_le_mul_of_nonneg_left (le_abs_self y) (by positivity)
    have h2 : ‖Complex.exp (Real.pi * w * Complex.I)‖ ≤ Real.exp (Real.pi * η * |y|) := by
      rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
      have hre : (Real.pi * w * Complex.I).re = -(Real.pi * η * y) := by
        simp [w, mul_re, mul_im, add_re, add_im]; ring
      rw [hre, show -(Real.pi * η * y) = Real.pi * η * (-y) by ring]
      exact mul_le_mul_of_nonneg_left (neg_le_abs y) (by positivity)
    linarith [(norm_sub_le (Complex.exp (-(Real.pi * w) * Complex.I))
      (Complex.exp (Real.pi * w * Complex.I))).trans (add_le_add h1 h2)]
  exact (div_le_div_of_nonneg_right hnum (norm_nonneg _)).trans
    (div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) hden)

/-! ### 3. Entire Functions of Exponential Type and Phragmén–Lindelöf -/

section ExponentialType

variable {E F₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F₀] [NormedSpace ℂ F₀]

/-- A map `F : ℂ → E` into a complex normed space is an entire function of exponential type at most
`σ` if `F` is complex differentiable on `ℂ` and for every `ε > 0` there exists `C ≥ 0` such that
`‖F z‖ ≤ C * exp((σ + ε) * ‖z‖)` for all `z : ℂ`. -/
def HasExponentialTypeLe (σ : ℝ) (F : ℂ → E) : Prop :=
  Differentiable ℂ F ∧ ∀ ε > 0, ∃ C ≥ 0, ∀ z : ℂ, ‖F z‖ ≤ C * Real.exp ((σ + ε) * ‖z‖)

theorem hasExponentialTypeLe_def (σ : ℝ) (F : ℂ → E) :
    HasExponentialTypeLe σ F =
      (Differentiable ℂ F ∧ ∀ ε > 0, ∃ C ≥ 0, ∀ z : ℂ, ‖F z‖ ≤ C * Real.exp ((σ + ε) * ‖z‖)) := by
  unfold HasExponentialTypeLe; rfl
@[grind =] theorem hasExponentialTypeLe_iff {σ : ℝ} {F : ℂ → E} :
    HasExponentialTypeLe σ F ↔
      Differentiable ℂ F ∧ ∀ ε > 0, ∃ C ≥ 0, ∀ z : ℂ, ‖F z‖ ≤ C * Real.exp ((σ + ε) * ‖z‖) :=
  Iff.rfl
/-- Every map satisfying `HasExponentialTypeLe σ F` is entire on `ℂ`. -/
theorem HasExponentialTypeLe.differentiable {σ : ℝ} {F : ℂ → E} (hF : HasExponentialTypeLe σ F) :
    Differentiable ℂ F := hF.1
/-- `HasExponentialTypeLe` is monotone in the type bound `σ`. -/
theorem HasExponentialTypeLe.mono {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂) {F : ℂ → E}
    (hF : HasExponentialTypeLe σ₁ F) : HasExponentialTypeLe σ₂ F := by
  refine ⟨hF.1, fun ε hε ↦ ?_⟩; obtain ⟨C, hC0, hC⟩ := hF.2 ε hε
  exact ⟨C, hC0, fun z ↦ (hC z).trans (by gcongr)⟩
/-- The zero map has exponential type at most `σ` for every `σ : ℝ`. -/
theorem hasExponentialTypeLe_zero (σ : ℝ) : HasExponentialTypeLe σ (0 : ℂ → E) :=
  ⟨differentiable_const 0, fun _ _ ↦ ⟨0, le_rfl, fun _ ↦ by simp⟩⟩
/-- Every constant map `ℂ → E` has exponential type at most `σ` whenever `0 ≤ σ`. -/
theorem hasExponentialTypeLe_const {σ : ℝ} (hσ : 0 ≤ σ) (v : E) :
    HasExponentialTypeLe σ (fun _ : ℂ ↦ v) :=
  ⟨differentiable_const v, fun _ hε ↦ ⟨‖v‖, norm_nonneg v, fun z ↦
    le_mul_of_one_le_right (norm_nonneg v)
      (Real.one_le_exp (mul_nonneg (by linarith) (norm_nonneg z)))⟩⟩
/-- Entire functions of exponential type at most `σ` are closed under addition. -/
theorem HasExponentialTypeLe.add {σ : ℝ} {F G : ℂ → E} (hF : HasExponentialTypeLe σ F)
    (hG : HasExponentialTypeLe σ G) : HasExponentialTypeLe σ (F + G) := by
  refine ⟨hF.1.add hG.1, fun ε hε ↦ ?_⟩
  obtain ⟨C₁, hC₁0, hC₁⟩ := hF.2 ε hε; obtain ⟨C₂, hC₂0, hC₂⟩ := hG.2 ε hε
  refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun z ↦ ?_⟩
  rw [Pi.add_apply, add_mul]; exact (norm_add_le _ _).trans (add_le_add (hC₁ z) (hC₂ z))
/-- Entire functions of exponential type at most `σ` are closed under negation. -/
theorem HasExponentialTypeLe.neg {σ : ℝ} {F : ℂ → E} (hF : HasExponentialTypeLe σ F) :
    HasExponentialTypeLe σ (-F) := by
  refine ⟨hF.1.neg, fun ε hε ↦ ?_⟩; obtain ⟨C, hC0, hC⟩ := hF.2 ε hε
  exact ⟨C, hC0, fun z ↦ by simpa using hC z⟩
/-- Entire functions of exponential type at most `σ` are closed under subtraction. -/
theorem HasExponentialTypeLe.sub {σ : ℝ} {F G : ℂ → E} (hF : HasExponentialTypeLe σ F)
    (hG : HasExponentialTypeLe σ G) : HasExponentialTypeLe σ (F - G) := by
  rw [sub_eq_add_neg]; exact hF.add hG.neg
/-- Entire functions of exponential type at most `σ` are closed under scalar multiplication. -/
theorem HasExponentialTypeLe.smul {σ : ℝ} (c : ℂ) {F : ℂ → E} (hF : HasExponentialTypeLe σ F) :
    HasExponentialTypeLe σ (c • F) := by
  refine ⟨hF.1.const_smul c, fun ε hε ↦ ?_⟩; obtain ⟨C, hC0, hC⟩ := hF.2 ε hε
  refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC0, fun z ↦ ?_⟩
  rw [Pi.smul_apply, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC z) (norm_nonneg c)
/-- Pointwise multiplication adds exponential types for scalar entire functions. -/
theorem HasExponentialTypeLe.mul {σ₁ σ₂ : ℝ} {F G : ℂ → ℂ} (hF : HasExponentialTypeLe σ₁ F)
    (hG : HasExponentialTypeLe σ₂ G) : HasExponentialTypeLe (σ₁ + σ₂) (fun z ↦ F z * G z) := by
  refine ⟨hF.1.mul hG.1, fun ε hε ↦ ?_⟩
  obtain ⟨C₁, hC₁0, hC₁⟩ := hF.2 (ε / 2) (half_pos hε)
  obtain ⟨C₂, hC₂0, hC₂⟩ := hG.2 (ε / 2) (half_pos hε)
  refine ⟨C₁ * C₂, mul_nonneg hC₁0 hC₂0, fun z ↦ ?_⟩; rw [norm_mul]
  refine (mul_le_mul (hC₁ z) (hC₂ z) (norm_nonneg _)
    (mul_nonneg hC₁0 (Real.exp_nonneg _))).trans_eq ?_
  rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring
/-- Post-composition with a continuous `ℂ`-linear map preserves exponential type at most `σ`. -/
theorem HasExponentialTypeLe.clm_comp {σ : ℝ} {F : ℂ → E} (L : E →L[ℂ] F₀)
    (hF : HasExponentialTypeLe σ F) : HasExponentialTypeLe σ (fun z ↦ L (F z)) := by
  refine ⟨L.differentiable.comp hF.1, fun ε hε ↦ ?_⟩; obtain ⟨C, hC0, hC⟩ := hF.2 ε hε
  refine ⟨‖L‖ * C, mul_nonneg (norm_nonneg L) hC0, fun z ↦ ?_⟩
  rw [mul_assoc]; exact (L.le_opNorm (F z)).trans (mul_le_mul_of_nonneg_left (hC z) (norm_nonneg L))
/-- Any entire map satisfying `‖F z‖ ≤ C * exp(σ * ‖z‖)` has exponential type at most `σ`. -/
theorem hasExponentialTypeLe_of_norm_le_mul_exp {σ C : ℝ} {F : ℂ → E} (hd : Differentiable ℂ F)
    (hb : ∀ z : ℂ, ‖F z‖ ≤ C * Real.exp (σ * ‖z‖)) : HasExponentialTypeLe σ F := by
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg (F 0)).trans (hb 0)
  exact ⟨hd, fun _ hε ↦ ⟨C, hC0, fun z ↦ (hb z).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z))) hC0)⟩⟩

/-- `Complex.sincPi` is an entire function of exponential type at most `π`. -/
theorem hasExponentialTypeLe_sincPi : HasExponentialTypeLe Real.pi sincPi :=
  hasExponentialTypeLe_of_norm_le_mul_exp (C := 1) differentiable_sincPi fun z ↦ by
    simpa using norm_sincPi_le_exp_pi_mul_norm z

/-- Any entire function of strictly negative exponential type `σ < 0` vanishes identically. -/
theorem HasExponentialTypeLe.eq_zero_of_lt_zero {σ : ℝ} (hσ : σ < 0) {F : ℂ → E}
    (hF : HasExponentialTypeLe σ F) : F = 0 := by
  obtain ⟨C, hC0, hC⟩ := hF.2 (-σ / 2) (by linarith)
  have hbd : Bornology.IsBounded (range F) := isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
  · ext z
    rw [Pi.zero_apply, hF.1.apply_eq_apply_of_bounded hbd z 0]
    refine norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' (b := atTop) tendsto_const_nhds
      (g := fun n : ℕ ↦ C * Real.exp ((σ + -σ / 2) * (n : ℝ))) ?_ fun n ↦ ?_)
    · simpa [mul_zero] using (Real.tendsto_exp_atBot.comp
        (tendsto_const_nhds.neg_mul_atTop (by linarith : σ + -σ / 2 < 0)
          tendsto_natCast_atTop_atTop)).const_mul C
    · rw [← hF.1.apply_eq_apply_of_bounded hbd (n : ℂ) 0]; simpa using hC (n : ℂ)
  · rintro _ ⟨w, rfl⟩
    exact (hC w).trans (mul_le_of_le_one_right hC0
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (norm_nonneg w))))

/-- Linear scaling `z ↦ F (a * z)` multiplies the exponential type bound by `‖a‖`. -/
theorem HasExponentialTypeLe.comp_mul_left {σ : ℝ} {F : ℂ → E} (hF : HasExponentialTypeLe σ F)
    (a : ℂ) : HasExponentialTypeLe (‖a‖ * σ) (fun z ↦ F (a * z)) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using hasExponentialTypeLe_const le_rfl (F 0)
  · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    refine ⟨hF.1.comp (differentiable_id.const_mul a), fun ε hε ↦ ?_⟩
    obtain ⟨C, hC0, hC⟩ := hF.2 (ε / ‖a‖) (div_pos hε ha_pos)
    refine ⟨C, hC0, fun z ↦ (hC (a * z)).trans_eq ?_⟩
    congr 2; rw [norm_mul]; field_simp [ha_pos.ne']

/-- Translation `z ↦ F (z + c)` preserves exponential type at most `σ`. -/
theorem HasExponentialTypeLe.comp_add_right {σ : ℝ} {F : ℂ → E} (hF : HasExponentialTypeLe σ F)
    (c : ℂ) : HasExponentialTypeLe σ (fun z ↦ F (z + c)) := by
  rcases lt_or_ge σ 0 with hσ | hσ
  · rw [hF.eq_zero_of_lt_zero hσ]; exact hasExponentialTypeLe_zero σ
  · refine ⟨hF.1.comp (differentiable_id.add_const c), fun ε hε ↦ ?_⟩
    obtain ⟨C, hC0, hC⟩ := hF.2 (ε / 2) (half_pos hε)
    have _hpos : 0 ≤ σ + ε / 2 := by linarith
    refine ⟨C * Real.exp ((σ + ε / 2) * ‖c‖), mul_nonneg hC0 (Real.exp_nonneg _), fun z ↦ ?_⟩
    calc ‖F (z + c)‖ ≤ C * Real.exp ((σ + ε / 2) * ‖z + c‖) := hC (z + c)
      _ ≤ C * Real.exp ((σ + ε / 2) * (‖z‖ + ‖c‖)) := by gcongr; exact norm_add_le z c
      _ ≤ C * Real.exp ((σ + ε / 2) * ‖c‖) * Real.exp ((σ + ε) * ‖z‖) := by
          rw [mul_assoc, ← Real.exp_add]; gcongr
          linarith [mul_nonneg (half_pos hε).le (norm_nonneg z)]

/-- For a Banach-space-valued entire map `F : ℂ → E` of exponential type at most `σ`, the
holomorphic difference quotient `dslope F c` also has exponential type at most `σ`. -/
protected theorem HasExponentialTypeLe.dslope [CompleteSpace E] {σ : ℝ} {F : ℂ → E}
    (hF : HasExponentialTypeLe σ F) (c : ℂ) : HasExponentialTypeLe σ (_root_.dslope F c) := by
  have hd : Differentiable ℂ (_root_.dslope F c) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr hF.1.differentiableOn)
  rcases lt_or_ge σ 0 with hσ | hσ
  · have h0 : F = 0 := hF.eq_zero_of_lt_zero hσ
    have hd0 : _root_.dslope F c = 0 := by
      ext z
      rcases eq_or_ne z c with rfl | hzc
      · simp [h0]
      · simp [dslope_of_ne _ hzc, slope, h0]
    rw [hd0]; exact hasExponentialTypeLe_zero σ
  · refine ⟨hd, fun ε hε ↦ ?_⟩
    obtain ⟨C, hC0, hC⟩ := hF.2 ε hε
    obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall c 1).exists_bound_of_continuousOn
      hd.continuous.continuousOn
    let K : ℝ := max (max M₁ 0 * Real.exp ((σ + ε) * (‖c‖ + 1))) (C + ‖F c‖)
    refine ⟨K, le_trans (add_nonneg hC0 (norm_nonneg _)) (le_max_right _ _), fun z ↦ ?_⟩
    by_cases hz : z ∈ closedBall c 1
    · have h1 : ‖_root_.dslope F c z‖ ≤ max M₁ 0 := (hM₁ z hz).trans (le_max_left _ _)
      have _hpos : 0 ≤ σ + ε := by linarith
      calc ‖_root_.dslope F c z‖ ≤ max M₁ 0 * 1 := by linarith
        _ ≤ max M₁ 0 * (Real.exp ((σ + ε) * (‖c‖ + 1)) * Real.exp ((σ + ε) * ‖z‖)) :=
            mul_le_mul_of_nonneg_left
              (by rw [← Real.exp_add]; exact Real.one_le_exp (by positivity)) (le_max_right _ _)
        _ = (max M₁ 0 * Real.exp ((σ + ε) * (‖c‖ + 1))) * Real.exp ((σ + ε) * ‖z‖) := by ring
        _ ≤ K * Real.exp ((σ + ε) * ‖z‖) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)
    · have hgt : 1 < ‖z - c‖ := by simpa [mem_closedBall, dist_eq_norm] using hz
      have hne : z ≠ c := sub_ne_zero.mp (norm_pos_iff.mp (zero_lt_one.trans hgt))
      rw [dslope_of_ne _ hne, slope_def_module, norm_smul, norm_inv]
      have hexp1 : 1 ≤ Real.exp ((σ + ε) * ‖z‖) :=
        Real.one_le_exp (mul_nonneg (by linarith) (norm_nonneg z))
      calc ‖z - c‖⁻¹ * ‖F z - F c‖
          ≤ 1 * (‖F z‖ + ‖F c‖) :=
            mul_le_mul (inv_le_one_of_one_le₀ hgt.le) (norm_sub_le _ _) (norm_nonneg _) zero_le_one
        _ ≤ (C + ‖F c‖) * Real.exp ((σ + ε) * ‖z‖) := by
            rw [one_mul, add_mul]
            exact add_le_add (hC z) (le_mul_of_one_le_right (norm_nonneg _) hexp1)
        _ ≤ K * Real.exp ((σ + ε) * ‖z‖) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)

private lemma norm_le_mul_exp_im_of_nonneg {σ M : ℝ} {F : ℂ → E} (hF : HasExponentialTypeLe σ F)
    (hbdd : ∀ t : ℝ, ‖F t‖ ≤ M) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖F z‖ ≤ M * Real.exp (σ * z.im) := by
  let w₀ : ℂ := -Complex.I * z
  have hw₀_re : w₀.re = z.im := by simp [w₀, mul_re]
  have hw₀_eq : Complex.I * w₀ = z := by simp [w₀, ← mul_assoc, Complex.I_mul_I]
  suffices hgoal : ‖F (Complex.I * w₀)‖ ≤ M * Real.exp (σ * w₀.re) by
    simpa only [hw₀_eq, hw₀_re] using hgoal
  suffices ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖Complex.exp (-((σ + ε : ℝ) : ℂ) * w₀) • F (Complex.I * w₀)‖ ≤ M by
    have hlim : Tendsto
        (fun ε : ℝ ↦ Real.exp ((σ + ε) * w₀.re) *
          ‖Complex.exp (-((σ + ε : ℝ) : ℂ) * w₀) • F (Complex.I * w₀)‖)
        (𝓝[>] 0) (𝓝 ‖F (Complex.I * w₀)‖) := by
      have heq : (fun ε : ℝ ↦ Real.exp ((σ + ε) * w₀.re) *
          ‖Complex.exp (-((σ + ε : ℝ) : ℂ) * w₀) • F (Complex.I * w₀)‖) =
            fun _ ↦ ‖F (Complex.I * w₀)‖ := by
        ext ε
        rw [norm_smul, Complex.norm_exp,
          show (-((σ + ε : ℝ) : ℂ) * w₀).re = -(σ + ε) * w₀.re by simp [mul_re],
          ← mul_assoc, ← Real.exp_add,
          show (σ + ε) * w₀.re + -(σ + ε) * w₀.re = 0 by ring, Real.exp_zero, one_mul]
      rw [heq]; exact tendsto_const_nhds
    have hlimR : Tendsto (fun ε : ℝ ↦ Real.exp ((σ + ε) * w₀.re) * M) (𝓝[>] 0)
        (𝓝 (M * Real.exp (σ * w₀.re))) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      convert (Continuous.tendsto (by fun_prop :
        Continuous fun ε : ℝ ↦ Real.exp ((σ + ε) * w₀.re) * M) 0) using 2
      simp [mul_comm]
    exact le_of_tendsto_of_tendsto hlim hlimR
      (this.mono fun _ hε ↦ mul_le_mul_of_nonneg_left hε (Real.exp_nonneg _))
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  obtain ⟨C, hC0, hC⟩ := hF.2 (ε / 2) (half_pos hε)
  let g : ℂ → E := fun w ↦ Complex.exp (-((σ + ε : ℝ) : ℂ) * w) • F (Complex.I * w)
  have hgd : Differentiable ℂ g :=
    ((differentiable_id.const_mul _).cexp).smul (hF.1.comp (differentiable_id.const_mul _))
  have hgn : ∀ w : ℂ, ‖g w‖ = Real.exp (-(σ + ε) * w.re) * ‖F (Complex.I * w)‖ := fun w ↦ by
    rw [norm_smul, Complex.norm_exp]; congr 2; simp [mul_re]
  refine PhragmenLindelof.right_half_plane_of_bounded_on_real hgd.diffContOnCl ?_ ?_ ?_
    (hw₀_re.symm ▸ hz)
  · let B : ℝ := |σ + ε| + |σ + ε / 2|
    refine ⟨1, one_lt_two, B, Asymptotics.IsBigO.of_bound C ?_⟩
    filter_upwards with w
    rw [hgn, Real.norm_of_nonneg (Real.exp_nonneg _), Real.rpow_one]
    have hFw : ‖F (Complex.I * w)‖ ≤ C * Real.exp (|σ + ε / 2| * ‖w‖) := by
      refine (hC (Complex.I * w)).trans ?_
      rw [norm_mul, Complex.norm_I, one_mul]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg w))) hC0
    have hexp_w : Real.exp (-(σ + ε) * w.re) ≤ Real.exp (|σ + ε| * ‖w‖) := by
      refine Real.exp_le_exp.mpr ?_
      calc -(σ + ε) * w.re ≤ |-(σ + ε) * w.re| := le_abs_self _
        _ = |σ + ε| * |w.re| := by rw [_root_.abs_mul, abs_neg]
        _ ≤ |σ + ε| * ‖w‖ := mul_le_mul_of_nonneg_left (abs_re_le_norm w) (abs_nonneg _)
    refine (mul_le_mul hexp_w hFw (norm_nonneg _) (Real.exp_nonneg _)).trans_eq ?_
    rw [mul_left_comm, ← Real.exp_add]; congr 2; dsimp only [B]; ring
  · refine ⟨C, eventually_map.mpr ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    rw [hgn, ofReal_re]
    calc Real.exp (-(σ + ε) * y) * ‖F (Complex.I * y)‖
        ≤ Real.exp (-(σ + ε) * y) * (C * Real.exp ((σ + ε / 2) * ‖Complex.I * (y : ℂ)‖)) :=
          mul_le_mul_of_nonneg_left (hC _) (Real.exp_nonneg _)
      _ = C * Real.exp (-(ε / 2) * y) := by
          rw [norm_mul, Complex.norm_I, one_mul, norm_real, Real.norm_of_nonneg hy,
            mul_left_comm, ← Real.exp_add]
          congr 2; ring
      _ ≤ C := mul_le_of_le_one_right hC0
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hy))
  · intro t
    have hIt : Complex.I * ((t : ℂ) * Complex.I) = ((-t : ℝ) : ℂ) := by
      rw [mul_left_comm, Complex.I_mul_I]; push_cast; ring
    rw [hgn, show ((t : ℂ) * Complex.I).re = 0 by simp, mul_zero, Real.exp_zero, one_mul, hIt]
    exact hbdd (-t)

/-- **Phragmén–Lindelöf vertical bound**: if an entire map `F : ℂ → E` of exponential type at most
`σ` is bounded by `M` on `ℝ`, then `‖F z‖ ≤ M * exp(σ * |Im z|)` for all `z : ℂ`. -/
theorem HasExponentialTypeLe.norm_le_mul_exp_abs_im_of_forall_real {σ M : ℝ} {F : ℂ → E}
    (hF : HasExponentialTypeLe σ F) (hbdd : ∀ t : ℝ, ‖F t‖ ≤ M) (z : ℂ) :
    ‖F z‖ ≤ M * Real.exp (σ * |z.im|) := by
  rcases le_or_gt 0 z.im with hz | hz
  · rw [abs_of_nonneg hz]; exact norm_le_mul_exp_im_of_nonneg hF hbdd hz
  · have hnegF : HasExponentialTypeLe σ (fun w ↦ F (-w)) := by simpa using hF.comp_mul_left (-1)
    have hbdd_neg : ∀ t : ℝ, ‖F (-(t : ℂ))‖ ≤ M := fun t ↦ by simpa [← ofReal_neg] using hbdd (-t)
    have him : 0 ≤ (-z).im := by simp [hz.le]
    simpa [abs_of_neg hz] using norm_le_mul_exp_im_of_nonneg hnegF hbdd_neg him

end ExponentialType

/-! ### 4. Complex Bernstein Spaces `Complex.MemBernsteinLp` and Two-Way `L²` Paley–Wiener -/

/-- Complex Bernstein class `B_σ^p(ℝ)`: `F : ℂ → ℂ` is an entire function of exponential type at
most `σ` whose restriction to `ℝ` belongs to `L^p(ℝ, ℂ)`. -/
def MemBernsteinLp (p : ℝ≥0∞) (σ : ℝ) (F : ℂ → ℂ) : Prop :=
  HasExponentialTypeLe σ F ∧ MeasureTheory.MemLp (fun t : ℝ ↦ F t) p MeasureTheory.volume
theorem memBernsteinLp_def (p : ℝ≥0∞) (σ : ℝ) (F : ℂ → ℂ) :
    MemBernsteinLp p σ F =
      (HasExponentialTypeLe σ F ∧
        MeasureTheory.MemLp (fun t : ℝ ↦ F t) p MeasureTheory.volume) := by
  unfold MemBernsteinLp; rfl
@[simp, grind =] theorem memBernsteinLp_iff {p : ℝ≥0∞} {σ : ℝ} {F : ℂ → ℂ} :
    MemBernsteinLp p σ F ↔
      HasExponentialTypeLe σ F ∧
        MeasureTheory.MemLp (fun t : ℝ ↦ F t) p MeasureTheory.volume := Iff.rfl
/-- Every `F ∈ B_σ^p(ℝ)` has exponential type at most `σ`. -/
theorem MemBernsteinLp.hasExponentialTypeLe {p : ℝ≥0∞} {σ : ℝ} {F : ℂ → ℂ}
    (hF : MemBernsteinLp p σ F) : HasExponentialTypeLe σ F := hF.1
/-- Every `F ∈ B_σ^p(ℝ)` is entire on `ℂ`. -/
theorem MemBernsteinLp.differentiable {p : ℝ≥0∞} {σ : ℝ} {F : ℂ → ℂ}
    (hF : MemBernsteinLp p σ F) : Differentiable ℂ F := hF.1.1
/-- The real restriction of `F ∈ B_σ^p(ℝ)` belongs to `L^p(ℝ, ℂ)`. -/
theorem MemBernsteinLp.memLp {p : ℝ≥0∞} {σ : ℝ} {F : ℂ → ℂ} (hF : MemBernsteinLp p σ F) :
    MeasureTheory.MemLp (fun t : ℝ ↦ F t) p MeasureTheory.volume := hF.2
/-- Monotonicity of `MemBernsteinLp p σ` in the type parameter `σ`. -/
theorem MemBernsteinLp.mono_sigma {p : ℝ≥0∞} {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂) {F : ℂ → ℂ}
    (hF : MemBernsteinLp p σ₁ F) : MemBernsteinLp p σ₂ F := ⟨hF.1.mono hσ, hF.2⟩
/-- The zero function belongs to `B_σ^p(ℝ)`. -/
theorem memBernsteinLp_zero (p : ℝ≥0∞) (σ : ℝ) : MemBernsteinLp p σ (0 : ℂ → ℂ) :=
  ⟨hasExponentialTypeLe_zero σ, MeasureTheory.MemLp.zero⟩
/-- `MemBernsteinLp p σ` is closed under addition. -/
theorem MemBernsteinLp.add {p : ℝ≥0∞} {σ : ℝ} {F G : ℂ → ℂ}
    (hF : MemBernsteinLp p σ F) (hG : MemBernsteinLp p σ G) :
    MemBernsteinLp p σ (F + G) := ⟨hF.1.add hG.1, hF.2.add hG.2⟩
/-- `MemBernsteinLp p σ` is closed under negation. -/
theorem MemBernsteinLp.neg {p : ℝ≥0∞} {σ : ℝ} {F : ℂ → ℂ}
    (hF : MemBernsteinLp p σ F) : MemBernsteinLp p σ (-F) := ⟨hF.1.neg, hF.2.neg⟩
/-- `MemBernsteinLp p σ` is closed under subtraction. -/
theorem MemBernsteinLp.sub {p : ℝ≥0∞} {σ : ℝ} {F G : ℂ → ℂ}
    (hF : MemBernsteinLp p σ F) (hG : MemBernsteinLp p σ G) :
    MemBernsteinLp p σ (F - G) := ⟨hF.1.sub hG.1, hF.2.sub hG.2⟩
/-- `MemBernsteinLp p σ` is closed under complex scalar multiplication. -/
theorem MemBernsteinLp.smul {p : ℝ≥0∞} {σ : ℝ} (c : ℂ) {F : ℂ → ℂ}
    (hF : MemBernsteinLp p σ F) : MemBernsteinLp p σ (c • F) :=
  ⟨hF.1.smul c, hF.2.const_smul c⟩

private lemma norm_le_eLpNorm_top_of_memBernsteinLp {σ : ℝ} {F : ℂ → ℂ}
    (hF : MemBernsteinLp ⊤ σ F) (t : ℝ) :
    ‖F t‖ ≤ (eLpNorm (fun s : ℝ ↦ F s) ⊤ volume).toReal := by
  refine norm_le_of_ae_le_of_continuous (hF.1.1.continuous.comp continuous_ofReal) ?_ t
  filter_upwards [ae_le_eLpNormEssSup (f := fun x : ℝ ↦ F x) (μ := volume)] with x hx
  rw [← eLpNorm_exponent_top hF.2.aestronglyMeasurable] at hx
  exact (ENNReal.toReal_le_toReal ENNReal.coe_ne_top hF.2.eLpNorm_lt_top.ne).mpr hx

/-- Pointwise characterization of `B_σ^∞(ℝ)`: `F ∈ B_σ^∞(ℝ)` iff `F` has exponential type at most
`σ` and is bounded everywhere on `ℝ` by some `M ≥ 0`. -/
theorem memBernsteinLp_top_iff {σ : ℝ} {F : ℂ → ℂ} :
    MemBernsteinLp ⊤ σ F ↔ HasExponentialTypeLe σ F ∧ ∃ M ≥ 0, ∀ t : ℝ, ‖F t‖ ≤ M := by
  refine ⟨fun hF ↦ ⟨hF.1, (eLpNorm (fun s : ℝ ↦ F s) ⊤ volume).toReal, ENNReal.toReal_nonneg,
      norm_le_eLpNorm_top_of_memBernsteinLp hF⟩,
    fun ⟨hF, M, _, hM⟩ ↦ ⟨hF, memLp_top_of_bound
      (hF.1.continuous.comp continuous_ofReal).aestronglyMeasurable M (.of_forall hM)⟩⟩

/-- Vertical strip bound for `F ∈ B_σ^∞(ℝ)`: `‖F z‖ ≤ ‖F|_ℝ‖_{L^∞} * exp(σ * |Im z|)`. -/
theorem MemBernsteinLp.norm_le_mul_exp_abs_im_of_top {σ : ℝ} {F : ℂ → ℂ}
    (hF : MemBernsteinLp ⊤ σ F) (z : ℂ) :
    ‖F z‖ ≤ (eLpNorm (fun t : ℝ ↦ F t) ⊤ volume).toReal * Real.exp (σ * |z.im|) :=
  hF.1.norm_le_mul_exp_abs_im_of_forall_real (norm_le_eLpNorm_top_of_memBernsteinLp hF) z

/-- **Difference-quotient regularization**: if `F ∈ B_σ^∞(ℝ)`, then `dslope F 0 ∈ B_σ^2(ℝ)`. -/
theorem MemBernsteinLp.dslope_zero_mem_two {σ : ℝ} {F : ℂ → ℂ}
    (hF : MemBernsteinLp ⊤ σ F) : MemBernsteinLp 2 σ (dslope F 0) := by
  obtain ⟨hExp, M, _, hM⟩ := memBernsteinLp_top_iff.mp hF
  have hd : HasExponentialTypeLe σ (dslope F 0) := hExp.dslope 0
  refine ⟨hd, memLp_two_of_continuous_of_norm_le_inv_abs
    (hd.1.continuous.comp continuous_ofReal) (C := 2 * M) fun x hx ↦ ?_⟩
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by rintro rfl; norm_num at hx)
  rw [dslope_of_ne _ hx0, slope_def_field, sub_zero, norm_div, norm_real, Real.norm_eq_abs,
    div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right
    ((norm_sub_le _ _).trans ((add_le_add (hM x) (hM 0)).trans_eq (two_mul M).symm))
    (inv_nonneg.mpr (abs_nonneg x))

/-! ### Private Paley–Wiener Necessity Engine -/

section PaleyWienerEngine

private lemma isPaleyWiener_of_norm_le_exp_im {σ M : ℝ} (hσ : 0 ≤ σ) (hM : 0 ≤ M) {D : ℂ → ℂ}
    (hD_diff : Differentiable ℂ D) (hD_im : ∀ z : ℂ, ‖D z‖ ≤ M * Real.exp (σ * |z.im|))
    (hD_L2 : MemLp (fun t : ℝ ↦ D t) 2 volume) :
    Lp.IsPaleyWiener (σ / (2 * Real.pi)) (hD_L2.toLp (fun t : ℝ ↦ D t)) := by
  have hD_cont : Continuous D := hD_diff.continuous
  let B : ℝ := σ / (2 * Real.pi)
  let dLp : Lp ℂ 2 volume := hD_L2.toLp (fun t : ℝ ↦ D t)
  have hG_pw : ∀ {η : ℝ}, 0 < η →
      ∃ hG_L2 : MemLp (fun x : ℝ ↦ D x * sincPi ((η : ℂ) * x) ^ 2) 2 volume,
        Lp.IsPaleyWiener (B + η) (hG_L2.toLp _) := by
    intro η hη
    let G : ℂ → ℂ := fun z ↦ D z * sincPi ((η : ℂ) * z) ^ 2
    have hG_diff : Differentiable ℂ G :=
      hD_diff.mul ((differentiable_sincPi.comp (differentiable_id.const_mul (η : ℂ))).pow 2)
    have hG_cont : Continuous G := hG_diff.continuous
    have hG_bd_all : ∀ x y : ℝ,
        ‖G ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M * Real.exp ((σ + 2 * Real.pi * η) * |y|) := by
      intro x y
      let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
      have hzim : z.im = y := by simp [z]
      have hsinc : ‖sincPi ((η : ℂ) * z)‖ ≤ Real.exp (Real.pi * η * |y|) := by
        refine (norm_sincPi_le_exp_pi_mul_abs_im _).trans_eq ?_
        rw [show ((η : ℂ) * z).im = η * y by simp [z, mul_im], _root_.abs_mul,
          abs_of_pos hη, ← mul_assoc]
      dsimp only [G]; rw [norm_mul, norm_pow]
      refine (mul_le_mul (hzim ▸ hD_im z) (pow_le_pow_left₀ (norm_nonneg _) hsinc 2)
        (sq_nonneg _) (mul_nonneg hM (Real.exp_nonneg _))).trans_eq ?_
      rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
    have hG_bd_tail : ∀ x y : ℝ, 1 ≤ |x| →
        ‖G ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          (M * Real.exp ((σ + 2 * Real.pi * η) * |y|) / (Real.pi * η) ^ 2) * (x ^ 2)⁻¹ := by
      intro x y hx
      let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
      have hzim : z.im = y := by simp [z]
      have hsinc := norm_sincPi_le_exp_div_of_one_le_abs y hη hx
      dsimp only [G]; rw [norm_mul, norm_pow]
      refine (mul_le_mul (hzim ▸ hD_im z) (pow_le_pow_left₀ (norm_nonneg _) hsinc 2)
        (sq_nonneg _) (mul_nonneg hM (Real.exp_nonneg _))).trans_eq ?_
      rw [div_pow, mul_pow (Real.pi * η) |x|, sq_abs, ← Real.exp_nat_mul]
      have hexp_eq : Real.exp (σ * |y|) * Real.exp ((2 : ℕ) * (Real.pi * η * |y|)) =
          Real.exp ((σ + 2 * Real.pi * η) * |y|) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [div_eq_mul_inv, mul_inv ((Real.pi * η) ^ 2) (x ^ 2), ← mul_assoc, mul_assoc M, hexp_eq,
        div_eq_mul_inv]; ring
    have hG_int_line : ∀ y ξ : ℝ, Integrable (fun x : ℝ ↦
        Complex.exp (-(2 * Real.pi * Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I) * (ξ : ℂ))) *
          G ((x : ℂ) + (y : ℂ) * Complex.I)) volume := fun y ξ ↦ by
      refine integrable_of_continuous_of_norm_le_inv_sq (by fun_prop)
        (K := Real.exp (2 * Real.pi * y * ξ) *
          (M * Real.exp ((σ + 2 * Real.pi * η) * |y|) / (Real.pi * η) ^ 2)) fun x hx ↦ ?_
      have hre : (-(2 * (Real.pi : ℂ) * Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I) * (ξ : ℂ))).re =
          2 * Real.pi * y * ξ := by simp [mul_re, mul_im, add_re, add_im]
      rw [norm_mul, Complex.norm_exp, hre]
      exact (mul_le_mul_of_nonneg_left (hG_bd_tail x y hx) (Real.exp_nonneg _)).trans_eq (by ring)
    have hG_L1 : Integrable (fun x : ℝ ↦ G x) volume := by simpa using hG_int_line 0 0
    have hG_L2 : MemLp (fun x : ℝ ↦ G x) 2 volume := by
      refine memLp_two_of_continuous_of_norm_le_inv_abs (hG_cont.comp continuous_ofReal)
        (C := M / (Real.pi * η) ^ 2) fun x hx ↦ ?_
      have h0 := hG_bd_tail x 0 hx
      simp only [ofReal_zero, zero_mul, add_zero, abs_zero, mul_zero, Real.exp_zero,
        mul_one] at h0
      refine h0.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← sq_abs, sq, mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (abs_nonneg x)) (inv_le_one_of_one_le₀ hx)
    refine ⟨hG_L2, (isPaleyWiener_iff_lp hG_L2).mp ((isPaleyWiener_iff_fourier hG_L1 hG_L2).mpr ?_)⟩
    refine .of_forall fun ξ (hξ : B + η < |ξ|) ↦ ?_
    have hshift : ∀ y : ℝ, 𝓕 (fun x : ℝ ↦ G x) ξ = ∫ x : ℝ,
        Complex.exp (-(2 * Real.pi * Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I) * (ξ : ℂ))) *
          G ((x : ℂ) + (y : ℂ) * Complex.I) := fun y ↦ by
      let H : ℂ → ℂ := fun z ↦ Complex.exp (-(2 * Real.pi * Complex.I * z * (ξ : ℂ))) * G z
      have hH_diff : Differentiable ℂ H :=
        (((differentiable_id.const_mul (2 * (Real.pi : ℂ) * Complex.I)).mul_const
          (ξ : ℂ)).neg.cexp).mul hG_diff
      have hrect : ∀ T : ℝ,
          (∫ x : ℝ in (-T)..T, H x) - (∫ x : ℝ in (-T)..T, H ((x : ℂ) + (y : ℂ) * Complex.I)) +
            Complex.I * (∫ v : ℝ in (0 : ℝ)..y, H ((T : ℂ) + (v : ℂ) * Complex.I)) -
            Complex.I * (∫ v : ℝ in (0 : ℝ)..y, H ((-T : ℂ) + (v : ℂ) * Complex.I)) = 0 :=
        fun T ↦ by
          simpa [ofReal_neg] using Complex.integral_boundary_rect_eq_zero_of_differentiableOn H
            (-T) ((T : ℂ) + (y : ℂ) * Complex.I) hH_diff.differentiableOn
      have hvert : ∀ s : ℝ, s = 1 ∨ s = -1 →
          Tendsto (fun T : ℝ ↦ ∫ v : ℝ in (0 : ℝ)..y, H (((s * T : ℝ) : ℂ) + (v : ℂ) * Complex.I))
            atTop (𝓝 0) := fun s hs ↦ by
        have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
        let K_y : ℝ := Real.exp (2 * Real.pi * |y| * |ξ|) *
          (M * Real.exp ((σ + 2 * Real.pi * η) * |y|) / (Real.pi * η) ^ 2)
        refine squeeze_zero_norm' (a := fun T : ℝ ↦ K_y * |y| * (T ^ 2)⁻¹) ?_ ?_
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
          have hsT : 1 ≤ |s * T| := by
            rw [_root_.abs_mul, hsabs, one_mul, abs_of_pos (zero_lt_one.trans_le hT)]; exact hT
          have hbd_v : ∀ v ∈ uIoc (0 : ℝ) y,
              ‖H (((s * T : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ ≤ K_y * (T ^ 2)⁻¹ := fun v hv ↦ by
            have hv_le : |v| ≤ |y| := by
              rcases le_total 0 y with hy0 | hy0
              · rw [uIoc_of_le hy0] at hv; rw [abs_of_nonneg hv.1.le, abs_of_nonneg hy0]; exact hv.2
              · rw [uIoc_of_ge hy0] at hv; rw [abs_of_nonpos hv.2, abs_of_nonpos hy0]
                linarith [hv.1]
            dsimp only [H]; rw [norm_mul, Complex.norm_exp]
            have hre : (-(2 * (Real.pi : ℂ) * Complex.I *
                (((s * T : ℝ) : ℂ) + (v : ℂ) * Complex.I) * (ξ : ℂ))).re =
                2 * Real.pi * v * ξ := by simp [mul_re, mul_im, add_re, add_im]
            have hexp_v : Real.exp (2 * Real.pi * v * ξ) ≤ Real.exp (2 * Real.pi * |y| * |ξ|) := by
              refine Real.exp_le_exp.mpr ?_
              calc 2 * Real.pi * v * ξ ≤ |2 * Real.pi * v * ξ| := le_abs_self _
                _ = 2 * Real.pi * |v| * |ξ| := by
                    rw [_root_.abs_mul (2 * Real.pi * v) ξ, _root_.abs_mul (2 * Real.pi) v,
                      abs_of_pos Real.two_pi_pos]
                _ ≤ 2 * Real.pi * |y| * |ξ| := by gcongr
            have hG_v := hG_bd_tail (s * T) v hsT
            have hTsq : ((s * T) ^ 2)⁻¹ = (T ^ 2)⁻¹ := by
              rw [mul_pow, ← sq_abs s, hsabs, one_pow, one_mul]
            rw [hTsq] at hG_v; rw [hre]
            refine (mul_le_mul hexp_v hG_v (norm_nonneg _) (Real.exp_nonneg _)).trans ?_
            dsimp only [K_y]; rw [← mul_assoc]; gcongr
          simpa [sub_zero, mul_assoc, mul_left_comm, mul_comm] using
            intervalIntegral.norm_integral_le_of_norm_le_const hbd_v
        · simpa using (tendsto_inv_atTop_zero.comp
            (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).const_mul (K_y * |y|)
      have hH0_int : Integrable (fun x : ℝ ↦ H x) volume :=
        (hG_int_line 0 ξ).congr (.of_forall fun x ↦ by simp [H])
      have htop_lim : Tendsto (fun T : ℝ ↦ ∫ x : ℝ in (-T)..T, H ((x : ℂ) + (y : ℂ) * Complex.I))
          atTop (𝓝 (∫ x : ℝ, H ((x : ℂ) + (y : ℂ) * Complex.I))) :=
        intervalIntegral_tendsto_integral (hG_int_line y ξ) tendsto_neg_atTop_atBot tendsto_id
      have hbot_lim : Tendsto (fun T : ℝ ↦ ∫ x : ℝ in (-T)..T, H x) atTop (𝓝 (∫ x : ℝ, H x)) :=
        intervalIntegral_tendsto_integral hH0_int tendsto_neg_atTop_atBot tendsto_id
      have hv1 := (hvert 1 (Or.inl rfl)).const_mul Complex.I
      have hv2 := (hvert (-1) (Or.inr rfl)).const_mul Complex.I
      simp only [one_mul, neg_one_mul, ofReal_neg, mul_zero] at hv1 hv2
      have hdiff_lim : Tendsto (fun T : ℝ ↦
          (∫ x : ℝ in (-T)..T, H x) - (∫ x : ℝ in (-T)..T, H ((x : ℂ) + (y : ℂ) * Complex.I)) +
            Complex.I * (∫ v : ℝ in (0 : ℝ)..y, H ((T : ℂ) + (v : ℂ) * Complex.I)) -
            Complex.I * (∫ v : ℝ in (0 : ℝ)..y, H ((-T : ℂ) + (v : ℂ) * Complex.I)))
          atTop (𝓝 ((∫ x : ℝ, H x) - ∫ x : ℝ, H ((x : ℂ) + (y : ℂ) * Complex.I))) := by
        simpa using ((hbot_lim.sub htop_lim).add hv1).sub hv2
      have hzero_eq : (∫ x : ℝ, H x) - (∫ x : ℝ, H ((x : ℂ) + (y : ℂ) * Complex.I)) = 0 :=
        tendsto_nhds_unique hdiff_lim (by simp [hrect])
      have hFour : 𝓕 (fun x : ℝ ↦ G x) ξ = ∫ x : ℝ, H x := by
        rw [Real.fourier_eq']
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp only [H, smul_eq_mul, RCLike.inner_apply, conj_trivial]
        congr 2; push_cast; ring
      exact hFour.trans (sub_eq_zero.mp hzero_eq)
    let C₀ : ℝ := 2 * max M (M / (Real.pi * η) ^ 2)
    let C_η : ℝ := C₀ * ∫ x : ℝ, (1 + x ^ 2)⁻¹
    have hC0_nn : 0 ≤ C₀ := by dsimp only [C₀]; positivity
    have hCη_nn : 0 ≤ C_η := mul_nonneg hC0_nn (integral_nonneg fun _ ↦ by positivity)
    have hFour_bd : ∀ y : ℝ,
        ‖𝓕 (fun x : ℝ ↦ G x) ξ‖ ≤
          C_η * Real.exp (2 * Real.pi * y * ξ + (σ + 2 * Real.pi * η) * |y|) := fun y ↦ by
      rw [hshift y]
      let E_y : ℝ := Real.exp (2 * Real.pi * y * ξ + (σ + 2 * Real.pi * η) * |y|)
      have hpt : ∀ x : ℝ,
          ‖Complex.exp (-(2 * Real.pi * Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I) * (ξ : ℂ))) *
            G ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ E_y * C₀ * (1 + x ^ 2)⁻¹ := fun x ↦ by
        have hre : (-(2 * (Real.pi : ℂ) * Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I) * (ξ : ℂ))).re
            = 2 * Real.pi * y * ξ := by simp [mul_re, mul_im, add_re, add_im]
        rw [norm_mul, Complex.norm_exp, hre]
        have hG_le : ‖G ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
            Real.exp ((σ + 2 * Real.pi * η) * |y|) * C₀ * (1 + x ^ 2)⁻¹ := by
          rw [mul_assoc]
          have hba : ‖G ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
              Real.exp ((σ + 2 * Real.pi * η) * |y|) * M :=
            (hG_bd_all x y).trans_eq (mul_comm _ _)
          refine (le_two_max_mul_inv_one_add_sq (norm_nonneg _)
            (A := Real.exp ((σ + 2 * Real.pi * η) * |y|) * M)
            (B := Real.exp ((σ + 2 * Real.pi * η) * |y|) * (M / (Real.pi * η) ^ 2))
            (fun _ ↦ hba) (fun hx ↦ (hG_bd_tail x y hx).trans_eq (by ring))).trans_eq ?_
          dsimp only [C₀]; rw [← mul_max_of_nonneg _ _ (Real.exp_nonneg _)]; ring
        refine (mul_le_mul_of_nonneg_left hG_le (Real.exp_nonneg _)).trans_eq ?_
        dsimp only [E_y]; rw [Real.exp_add]; ring
      refine ((norm_integral_le_integral_norm _).trans
        (integral_mono (hG_int_line y ξ).norm (integrable_inv_one_add_sq.const_mul (E_y * C₀))
          hpt)).trans_eq ?_
      rw [integral_const_mul]; dsimp only [C_η, E_y]; ring
    have hexp_neg : σ + 2 * Real.pi * η - 2 * Real.pi * |ξ| < 0 := by
      have : σ + 2 * Real.pi * η = 2 * Real.pi * (B + η) := by
        dsimp only [B]; field_simp [Real.pi_ne_zero]
      nlinarith [Real.pi_pos]
    refine norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' (b := atTop) tendsto_const_nhds
      (g := fun R : ℝ ↦ C_η * Real.exp ((σ + 2 * Real.pi * η - 2 * Real.pi * |ξ|) * R)) ?_ ?_)
    · simpa [mul_zero] using (Real.tendsto_exp_atBot.comp
        (tendsto_const_nhds.neg_mul_atTop hexp_neg tendsto_id)).const_mul C_η
    · intro R
      rcases le_or_gt 0 R with hR | hR
      · rcases le_or_gt 0 ξ with hξ0 | hξ0
        · refine (hFour_bd (-R)).trans_eq ?_
          rw [abs_neg, abs_of_nonneg hR, abs_of_nonneg hξ0]; congr 2; ring
        · refine (hFour_bd R).trans_eq ?_
          rw [abs_of_nonneg hR, abs_of_neg hξ0]; congr 2; ring
      · calc ‖𝓕 (fun x : ℝ ↦ G x) ξ‖
            ≤ C_η * Real.exp (2 * Real.pi * 0 * ξ + (σ + 2 * Real.pi * η) * |0|) := hFour_bd 0
          _ = C_η * 1 := by simp
          _ ≤ C_η * Real.exp ((σ + 2 * Real.pi * η - 2 * Real.pi * |ξ|) * R) :=
            mul_le_mul_of_nonneg_left
              (Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos hexp_neg.le hR.le)) hCη_nn
  let η : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hη_pos : ∀ n : ℕ, 0 < η n := fun n ↦ inv_pos.mpr (Nat.cast_add_one_pos n)
  let gLp : ℕ → Lp ℂ 2 volume := fun n ↦ (hG_pw (hη_pos n)).choose.toLp _
  have hg_pw : ∀ n : ℕ, Lp.IsPaleyWiener (B + η n) (gLp n) := fun n ↦
    (hG_pw (hη_pos n)).choose_spec
  have hg_tend : Tendsto gLp atTop (𝓝 dLp) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hsq_tend : Tendsto (fun n : ℕ ↦ ∫ x : ℝ,
        ‖D x * sincPi ((η n : ℂ) * x) ^ 2 - D x‖ ^ 2) atTop (𝓝 0) := by
      have h0_eq : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) := by simp
      rw [h0_eq]
      refine tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ 4 * ‖D (x : ℂ)‖ ^ 2)
        (fun n ↦ (by fun_prop : Continuous fun x : ℝ ↦
          ‖D x * sincPi ((η n : ℂ) * x) ^ 2 - D x‖ ^ 2).aestronglyMeasurable)
        (hD_L2.norm.integrable_sq.const_mul 4) (fun n ↦ .of_forall fun x ↦ ?_)
        (.of_forall fun x ↦ ?_)
      · rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_sub_one (D x) (sincPi _ ^ 2),
          norm_mul, mul_pow]
        have hs1 : ‖sincPi ((η n : ℂ) * (x : ℂ)) ^ 2 - 1‖ ≤ 2 := by
          have hle1 : ‖sincPi ((η n : ℂ) * (x : ℂ))‖ ≤ 1 := by
            rw [← ofReal_mul, sincPi_ofReal, norm_real, Real.norm_eq_abs]
            exact Real.abs_sincPi_le_one _
          calc ‖sincPi ((η n : ℂ) * (x : ℂ)) ^ 2 - 1‖
              ≤ ‖sincPi ((η n : ℂ) * (x : ℂ)) ^ 2‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = ‖sincPi ((η n : ℂ) * (x : ℂ))‖ ^ 2 + 1 := by rw [norm_pow, norm_one]
            _ ≤ 1 ^ 2 + 1 := by gcongr
            _ = 2 := by norm_num
        calc ‖D (x : ℂ)‖ ^ 2 * ‖sincPi ((η n : ℂ) * (x : ℂ)) ^ 2 - 1‖ ^ 2
            ≤ ‖D (x : ℂ)‖ ^ 2 * 2 ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs1 2) (sq_nonneg _)
          _ = 4 * ‖D (x : ℂ)‖ ^ 2 := by ring
      · have hr : Tendsto η atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hη0 : Tendsto (fun n : ℕ ↦ (η n : ℂ) * (x : ℂ)) atTop (𝓝 0) := by
          simpa [Function.comp_def] using ((continuous_ofReal.tendsto 0).comp hr).mul_const (x : ℂ)
        have hc : Tendsto (fun n : ℕ ↦ D x * sincPi ((η n : ℂ) * x) ^ 2 - D x) atTop (𝓝 0) := by
          simpa using
            ((((continuous_sincPi.tendsto 0).comp hη0).pow 2).const_mul (D x)).sub_const (D x)
        simpa using hc.norm.pow 2
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsq_tend) (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hnorm_sq : ‖gLp n - dLp‖ ^ 2 = ∫ x : ℝ,
        ‖D x * sincPi ((η n : ℂ) * x) ^ 2 - D x‖ ^ 2 := by
      rw [show ‖gLp n - dLp‖ ^ 2 = RCLike.re ⟪gLp n - dLp, gLp n - dLp⟫_ℂ from
          (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm,
        L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (gLp n) dLp, (hG_pw (hη_pos n)).choose.coeFn_toLp,
        hD_L2.coeFn_toLp] with x hsub hg hd
      rw [inner_self_eq_norm_sq (𝕜 := ℂ), hsub, Pi.sub_apply, hg, hd]
    have hd0 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
      ← hnorm_sq] at hd0
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hd0
  have hFd_tend : Tendsto (fun n : ℕ ↦ ‖Lp.fourierTransformₗᵢ ℝ ℂ dLp -
      Lp.fourierTransformₗᵢ ℝ ℂ (gLp n)‖) atTop (𝓝 0) := by
    have ht := ((Lp.fourierTransformₗᵢ ℝ ℂ).continuous.tendsto dLp).comp hg_tend
    have hsub : Tendsto (fun n : ℕ ↦ Lp.fourierTransformₗᵢ ℝ ℂ dLp -
        Lp.fourierTransformₗᵢ ℝ ℂ (gLp n)) atTop
        (𝓝 (Lp.fourierTransformₗᵢ ℝ ℂ dLp - Lp.fourierTransformₗᵢ ℝ ℂ dLp)) :=
      tendsto_const_nhds.sub ht
    rw [sub_self] at hsub; simpa using hsub.norm
  have hvan_n : ∀ n : ℕ, ∀ᵐ ξ ∂volume, B + η n < |ξ| →
      (Lp.fourierTransformₗᵢ ℝ ℂ dLp) ξ = 0 := fun n ↦ by
    let S : Set ℝ := {ξ : ℝ | B + η n < |ξ|}
    have hS_meas : MeasurableSet S := measurableSet_lt measurable_const measurable_norm
    let u : Lp ℂ 2 volume := Lp.fourierTransformₗᵢ ℝ ℂ dLp
    have heLp0 : eLpNorm u 2 (volume.restrict S) = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) bot_le
      rw [zero_add]
      rcases eq_top_or_lt_top ε with rfl | hε_top
      · exact le_top
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hFd_tend) ε.toReal
        (ENNReal.toReal_pos hε.ne' hε_top.ne)
      let m : ℕ := max N n
      let v : Lp ℂ 2 volume := Lp.fourierTransformₗᵢ ℝ ℂ (gLp m)
      have hη_le : η m ≤ η n := by
        dsimp only [η]
        refine inv_anti₀ (Nat.cast_add_one_pos n) ?_
        exact_mod_cast Nat.add_le_add_right (le_max_right N n) 1
      have hv_ae0 : (v : ℝ → ℂ) =ᵐ[volume.restrict S] 0 := by
        change ∀ᵐ ξ ∂volume.restrict S, v ξ = 0
        rw [ae_restrict_iff' hS_meas]
        filter_upwards [Lp.isPaleyWiener_iff.mp (hg_pw m)] with ξ hξ (hmem : B + η n < |ξ|)
        exact hξ (by linarith)
      have hsub_ae : (u : ℝ → ℂ) =ᵐ[volume.restrict S] (⇑(u - v) : ℝ → ℂ) + (v : ℝ → ℂ) :=
        ae_restrict_of_ae ((Lp.coeFn_sub u v).mono fun ξ hξ ↦ by
          rw [Pi.add_apply, hξ, Pi.sub_apply, sub_add_cancel])
      calc eLpNorm u 2 (volume.restrict S)
          = eLpNorm ((⇑(u - v) : ℝ → ℂ) + (v : ℝ → ℂ)) 2 (volume.restrict S) :=
            eLpNorm_congr_ae hsub_ae
        _ ≤ eLpNorm (u - v) 2 (volume.restrict S) + eLpNorm v 2 (volume.restrict S) :=
            eLpNorm_add_le one_le_two
        _ = eLpNorm (u - v) 2 (volume.restrict S) := by
            rw [eLpNorm_eq_zero_of_ae_zero hv_ae0, add_zero]
        _ ≤ eLpNorm (u - v) 2 volume := eLpNorm_mono_measure _ Measure.restrict_le_self
        _ = ENNReal.ofReal ‖u - v‖ := by
            rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top (u - v)).ne]
        _ ≤ ENNReal.ofReal ε.toReal := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hm := hN m (le_max_left N n)
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hm
            exact hm.le
        _ = ε := ENNReal.ofReal_toReal hε_top.ne
    have hu_ae : ∀ᵐ ξ ∂volume.restrict S, u ξ = 0 :=
      (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp heLp0
    exact (ae_restrict_iff' hS_meas).mp hu_ae
  rw [Lp.isPaleyWiener_iff, ← ae_all_iff] at *
  filter_upwards [hvan_n] with ξ hξ hlt
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
  refine hξ n ?_
  dsimp only [B, η] at hn ⊢; rw [one_div] at hn; linarith

private lemma isPaleyWiener_of_memBernsteinLp_two {σ : ℝ} (hσ : 0 ≤ σ) {F : ℂ → ℂ}
    (hF : MemBernsteinLp 2 σ F) :
    Lp.IsPaleyWiener (σ / (2 * Real.pi)) (hF.memLp.toLp (fun t : ℝ ↦ F t)) := by
  have hF_cont : Continuous F := hF.differentiable.continuous
  let B : ℝ := σ / (2 * Real.pi)
  let fLp : Lp ℂ 2 volume := hF.memLp.toLp (fun t : ℝ ↦ F t)
  let A : ℂ → ℂ := fun z ↦ ∫ s in (0 : ℝ)..1, F (z - s)
  have hA_deriv : ∀ z₀ : ℂ, HasDerivAt A (F z₀ - F (z₀ - 1)) z₀ := fun z₀ ↦ by
    obtain ⟨K₀, hK₀⟩ := (isCompact_closedBall z₀ 2).exists_bound_of_continuousOn
      hF.differentiable.deriv.continuous.continuousOn
    have h_meas : ∀ᶠ z in 𝓝 z₀,
        AEStronglyMeasurable (fun s : ℝ ↦ F (z - s)) (volume.restrict (uIoc 0 1)) :=
      .of_forall fun z ↦ (by fun_prop : Continuous fun s : ℝ ↦ F (z - s)).aestronglyMeasurable
    have h_int : IntervalIntegrable (fun s : ℝ ↦ F (z₀ - s)) volume 0 1 :=
      (by fun_prop : Continuous fun s : ℝ ↦ F (z₀ - s)).intervalIntegrable 0 1
    have h_meas' : AEStronglyMeasurable (fun s : ℝ ↦ deriv F (z₀ - s))
        (volume.restrict (uIoc 0 1)) :=
      (hF.differentiable.deriv.continuous.comp
        (continuous_const.sub continuous_ofReal)).aestronglyMeasurable
    have h_bound : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) 1 → ∀ z ∈ ball z₀ 1,
        ‖deriv F (z - s)‖ ≤ max K₀ 0 := .of_forall fun s hs z hz ↦ by
      rw [uIoc_of_le zero_le_one] at hs
      have hmem : z - (s : ℂ) ∈ closedBall z₀ 2 := by
        rw [mem_closedBall, dist_eq_norm]
        have hz1 : ‖z - z₀‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hz
        have hs1 : ‖(s : ℂ)‖ ≤ 1 := by rw [norm_real, Real.norm_of_nonneg hs.1.le]; exact hs.2
        calc ‖z - (s : ℂ) - z₀‖ = ‖(z - z₀) - (s : ℂ)‖ := by ring_nf
          _ ≤ ‖z - z₀‖ + ‖(s : ℂ)‖ := norm_sub_le _ _
          _ ≤ 2 := by linarith
      exact (hK₀ _ hmem).trans (le_max_left _ _)
    have h_diff : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) 1 → ∀ z ∈ ball z₀ 1,
        HasDerivAt (fun w : ℂ ↦ F (w - s)) (deriv F (z - s)) z := .of_forall fun s _ z _ ↦ by
      simpa [Function.comp_def] using (hF.differentiable.differentiableAt.hasDerivAt).comp z
        ((hasDerivAt_id' z).sub_const (s : ℂ))
    have hdA := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (ball_mem_nhds z₀ zero_lt_one) h_meas h_int h_meas' h_bound
      (intervalIntegrable_const (μ := volume)) h_diff).2
    have hs_deriv : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ -F (z₀ - t)) (deriv F (z₀ - s)) s := fun s _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ z₀ - (t : ℂ)) (-1 : ℂ) s := by
        simpa [Pi.sub_def] using (hasDerivAt_const s z₀).sub (ofRealCLM.hasDerivAt (x := s))
      have hcomp : HasDerivAt (fun t : ℝ ↦ F (z₀ - t)) (-deriv F (z₀ - s)) s := by
        simpa [Function.comp_def, ContinuousLinearMap.smulRight_apply] using
          ((hF.differentiable.differentiableAt.hasDerivAt).hasFDerivAt.restrictScalars ℝ
            |>.comp_hasDerivAt s hlin)
      simpa [Pi.neg_def] using hcomp.neg
    have hint_d : IntervalIntegrable (fun s : ℝ ↦ deriv F (z₀ - s)) volume 0 1 :=
      (hF.differentiable.deriv.continuous.comp
        (continuous_const.sub continuous_ofReal)).intervalIntegrable 0 1
    have hftc : ∫ s in (0 : ℝ)..1, deriv F (z₀ - s) = F z₀ - F (z₀ - 1) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hs_deriv hint_d]
      simp [sub_eq_add_neg, add_comm]
    exact hftc ▸ hdA
  have hA_diff : Differentiable ℂ A := fun z ↦ (hA_deriv z).differentiableAt
  have hA_exp : HasExponentialTypeLe σ A := by
    refine ⟨hA_diff, fun ε hε ↦ ?_⟩
    obtain ⟨C, hC0, hC⟩ := hF.hasExponentialTypeLe.2 (ε / 2) (half_pos hε)
    let K : ℝ := C * Real.exp (σ + ε / 2)
    refine ⟨K, mul_nonneg hC0 (Real.exp_nonneg _), fun z ↦ ?_⟩
    have hbd : ∀ s ∈ Ioc (0 : ℝ) 1, ‖F (z - s)‖ ≤ K * Real.exp ((σ + ε) * ‖z‖) := fun s hs ↦ by
      have hs1 : ‖(s : ℂ)‖ ≤ 1 := by rw [norm_real, Real.norm_of_nonneg hs.1.le]; exact hs.2
      have _hpos : 0 ≤ σ + ε / 2 := by linarith
      calc ‖F (z - s)‖ ≤ C * Real.exp ((σ + ε / 2) * ‖z - (s : ℂ)‖) := hC _
        _ ≤ C * Real.exp ((σ + ε / 2) * (‖z‖ + 1)) := by
            gcongr; exact (norm_sub_le z (s : ℂ)).trans (add_le_add_right hs1 ‖z‖)
        _ ≤ K * Real.exp ((σ + ε) * ‖z‖) := by
            dsimp only [K]; rw [mul_assoc, ← Real.exp_add]
            gcongr; linarith [mul_nonneg (half_pos hε).le (norm_nonneg z)]
    simpa using intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (.of_forall fun s hs ↦ hbd s hs) (intervalIntegrable_const (μ := volume))
  let M_A : ℝ := (‖fLp‖ ^ 2 + 1) / 2
  have hA_real : ∀ x : ℝ, ‖A x‖ ≤ M_A := fun x ↦ by
    have h1 : ‖A x‖ ≤ ∫ s in (0 : ℝ)..1, (‖F ((x - s : ℝ) : ℂ)‖ ^ 2 + 1) / 2 := by
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (.of_forall fun s _ ↦ ?_) ((by fun_prop : Continuous fun s : ℝ ↦
          (‖F ((x - s : ℝ) : ℂ)‖ ^ 2 + 1) / 2).intervalIntegrable 0 1)
      have hp : (x : ℂ) - (s : ℂ) = ((x - s : ℝ) : ℂ) := by push_cast; rfl
      rw [hp]
      nlinarith [sq_nonneg (‖F ((x - s : ℝ) : ℂ)‖ - 1)]
    have hsq : ∫ s in (0 : ℝ)..1, ‖F ((x - s : ℝ) : ℂ)‖ ^ 2 ≤ ‖fLp‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      refine (setIntegral_le_integral (hF.memLp.norm.integrable_sq.comp_sub_left x)
        (.of_forall fun _ ↦ sq_nonneg _)).trans_eq ?_
      rw [integral_sub_left_eq_self (fun t : ℝ ↦ ‖F (t : ℂ)‖ ^ 2) volume x,
        show ‖fLp‖ ^ 2 = RCLike.re ⟪fLp, fLp⟫_ℂ from (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm,
        L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
      exact integral_congr_ae (hF.memLp.coeFn_toLp.mono fun _ ht ↦ by
        dsimp only; rw [inner_self_eq_norm_sq (𝕜 := ℂ), ht])
    have hint_sq : IntervalIntegrable (fun s : ℝ ↦ ‖F ((x - s : ℝ) : ℂ)‖ ^ 2) volume 0 1 :=
      (by fun_prop : Continuous fun s : ℝ ↦ ‖F ((x - s : ℝ) : ℂ)‖ ^ 2).intervalIntegrable 0 1
    have hsplit : ∫ s in (0 : ℝ)..1, (‖F ((x - s : ℝ) : ℂ)‖ ^ 2 + 1) / 2 =
        ((∫ s in (0 : ℝ)..1, ‖F ((x - s : ℝ) : ℂ)‖ ^ 2) + 1) / 2 := by
      simp_rw [add_div]
      rw [intervalIntegral.integral_add (hint_sq.div_const 2)
        (intervalIntegrable_const (μ := volume)), intervalIntegral.integral_div]
      simp
    rw [hsplit] at h1
    dsimp only [M_A]; linarith
  have hA_im : ∀ w : ℂ, ‖A w‖ ≤ M_A * Real.exp (σ * |w.im|) :=
    hA_exp.norm_le_mul_exp_abs_im_of_forall_real hA_real
  let D : ℂ → ℂ := fun z ↦ F z - F (z - 1)
  have hD_diff : Differentiable ℂ D :=
    hF.differentiable.sub (hF.differentiable.comp (differentiable_id.sub_const 1))
  have hD_im : ∀ z : ℂ, ‖D z‖ ≤ (M_A * Real.exp σ) * Real.exp (σ * |z.im|) := fun z ↦ by
    dsimp only [D]; rw [← (hA_deriv z).deriv]
    refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one
      hA_diff.diffContOnCl fun w hw ↦ ?_).trans_eq (div_one _)
    have him_le : |w.im| ≤ |z.im| + 1 := by
      have hw_im : w.im = z.im + (w - z).im := by simp
      calc |w.im| ≤ |z.im| + |(w - z).im| := hw_im ▸ abs_add_le _ _
        _ ≤ |z.im| + ‖w - z‖ := by gcongr; exact abs_im_le_norm _
        _ = |z.im| + 1 := by rw [mem_sphere_iff_norm.mp hw]
    refine (hA_im w).trans ((mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left him_le hσ))
      (by dsimp only [M_A]; positivity)).trans_eq ?_)
    rw [mul_add, mul_one, Real.exp_add]; ring
  have hF_shift_L2 : MemLp (fun t : ℝ ↦ F ((t : ℂ) - 1)) 2 volume :=
    (hF.memLp.comp_measurePreserving (measurePreserving_sub_right volume (1 : ℝ))).ae_eq
      (.of_forall fun _ ↦ by simp)
  have hD_L2 : MemLp (fun t : ℝ ↦ D t) 2 volume := hF.memLp.sub hF_shift_L2
  have hD_pw : Lp.IsPaleyWiener B (hD_L2.toLp (fun t : ℝ ↦ D t)) :=
    isPaleyWiener_of_norm_le_exp_im hσ (by dsimp only [M_A]; positivity) hD_diff hD_im hD_L2
  have hd_eq : hD_L2.toLp (fun t : ℝ ↦ D t) = fLp - Gabor.translateLp 1 fLp := Lp.ext (by
    filter_upwards [hD_L2.coeFn_toLp, Lp.coeFn_sub fLp (Gabor.translateLp 1 fLp),
      hF.memLp.coeFn_toLp, Gabor.coeFn_translateLp_toLp 1 hF.memLp] with t hd hsub hf ht
    rw [hd, hsub, Pi.sub_apply, hf, ht, Gabor.translateFun_apply]; simp [D])
  have hF_trans : Lp.fourierTransformₗᵢ ℝ ℂ (Gabor.translateLp 1 fLp) =
      Gabor.modulateLp (-1) (Lp.fourierTransformₗᵢ ℝ ℂ fLp) := by
    simpa only [Gabor.timeFreqShiftLp_apply, Gabor.modulateLp_zero, Gabor.translateLp_zero,
      ofReal_zero, mul_zero, Complex.exp_zero, one_smul] using
      Gabor.fourierTransform_timeFreqShiftLp 1 0 fLp
  have hFd_ae : (⇑(Lp.fourierTransformₗᵢ ℝ ℂ (hD_L2.toLp (fun t : ℝ ↦ D t))) : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ (1 - Complex.exp (2 * Real.pi * Complex.I * (-1 : ℝ) * (ξ : ℂ))) *
        (Lp.fourierTransformₗᵢ ℝ ℂ fLp) ξ := by
    rw [hd_eq, map_sub, hF_trans]
    filter_upwards [Lp.coeFn_sub (Lp.fourierTransformₗᵢ ℝ ℂ fLp)
      (Gabor.modulateLp (-1) (Lp.fourierTransformₗᵢ ℝ ℂ fLp)),
      Gabor.coeFn_modulateLp (-1) (Lp.fourierTransformₗᵢ ℝ ℂ fLp)] with ξ hsub hmod
    rw [hsub, Pi.sub_apply, hmod, Gabor.modulateFun_apply]; ring
  have hnot_int : ∀ᵐ ξ : ℝ ∂volume, ξ ∉ Set.range (Int.cast : ℤ → ℝ) :=
    compl_mem_ae_iff.mpr ((Set.countable_range (Int.cast : ℤ → ℝ)).measure_zero volume)
  rw [Lp.isPaleyWiener_iff] at hD_pw ⊢
  filter_upwards [hD_pw, hFd_ae, hnot_int] with ξ hvan hmul hni hlt
  have hprod0 : (1 - Complex.exp (2 * Real.pi * Complex.I * (-1 : ℝ) * (ξ : ℂ))) *
      (Lp.fourierTransformₗᵢ ℝ ℂ fLp) ξ = 0 := hmul.symm.trans (hvan hlt)
  have hne0 : 1 - Complex.exp (2 * Real.pi * Complex.I * (-1 : ℝ) * (ξ : ℂ)) ≠ 0 := fun h0 ↦ by
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp h0).symm
    apply hni ⟨-n, ?_⟩
    have hc : ((-n : ℤ) : ℂ) = (ξ : ℂ) := by
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      apply mul_right_cancel₀ h2piI; push_cast at hn ⊢; linear_combination hn
    exact ofReal_injective (by simpa using hc)
  exact (mul_eq_zero.mp hprod0).resolve_left hne0

end PaleyWienerEngine

/-- **Two-way `L²` Paley–Wiener theorem**: for `0 ≤ σ`, an entire function `F : ℂ → ℂ` belongs to
the Bernstein space `B_σ^2(ℝ)` if and only if it is the canonical Paley–Wiener extension
`Lp.paleyWienerExt (σ / (2π)) f` of an element `f ∈ PW²_{σ / (2π)}`. -/
theorem memBernsteinLp_two_iff_exists_paleyWiener {σ : ℝ} (hσ : 0 ≤ σ) {F : ℂ → ℂ} :
    MemBernsteinLp 2 σ F ↔ ∃ f : MeasureTheory.Lp ℂ 2 MeasureTheory.volume,
      MeasureTheory.Lp.IsPaleyWiener (σ / (2 * Real.pi)) f ∧
        ∀ z : ℂ, F z = MeasureTheory.Lp.paleyWienerExt (σ / (2 * Real.pi)) f z := by
  let B : ℝ := σ / (2 * Real.pi)
  have hB : 0 ≤ B := div_nonneg hσ (by positivity)
  have h2piB : 2 * Real.pi * B = σ := by dsimp only [B]; field_simp [Real.pi_ne_zero]
  refine ⟨fun hF ↦ ?_, fun ⟨f, hf, hFeq⟩ ↦ ?_⟩
  · let f : Lp ℂ 2 volume := hF.memLp.toLp (fun t : ℝ ↦ F t)
    have hf_pw : Lp.IsPaleyWiener B f := isPaleyWiener_of_memBernsteinLp_two hσ hF
    have hae : (fun t : ℝ ↦ F t) =ᵐ[volume] fun t : ℝ ↦ Lp.paleyWienerExt B f t :=
      hF.memLp.coeFn_toLp.symm.trans hf_pw.coeFn_ae_eq_paleyWienerExt
    have hcont1 : Continuous fun t : ℝ ↦ F t := hF.differentiable.continuous.comp continuous_ofReal
    have hcont2 : Continuous fun t : ℝ ↦ Lp.paleyWienerExt B f t :=
      (Lp.differentiable_paleyWienerExt B f).continuous.comp continuous_ofReal
    exact ⟨f, hf_pw, congrFun (entire_eq_of_forall_real_eq hF.differentiable
      (Lp.differentiable_paleyWienerExt B f)
      (congrFun ((hcont1.ae_eq_iff_eq volume hcont2).mp hae)))⟩
  · have hd : Differentiable ℂ F := (funext hFeq) ▸ Lp.differentiable_paleyWienerExt B f
    refine ⟨hasExponentialTypeLe_of_norm_le_mul_exp (C := Real.sqrt (2 * B) * ‖f‖) hd fun z ↦ ?_,
      (Lp.memLp f).ae_eq (hf.coeFn_ae_eq_paleyWienerExt.mono fun t ht ↦ ht.trans (hFeq t).symm)⟩
    rw [hFeq z]; refine (Lp.norm_paleyWienerExt_le hB f z).trans ?_; rw [h2piB]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_im_le_norm z) hσ))
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f))

/-! ### 5. Positive and Negative Witnesses -/

/-- Positive `B_π^2(ℝ)` witness: `Complex.sincPi ∈ B_π^2(ℝ)`. -/
theorem memBernsteinLp_two_sincPi : MemBernsteinLp 2 Real.pi sincPi := by
  refine ⟨hasExponentialTypeLe_sincPi, memLp_two_of_continuous_of_norm_le_inv_abs
    (continuous_sincPi.comp continuous_ofReal) (C := Real.pi⁻¹) fun x hx ↦ ?_⟩
  rw [sincPi_ofReal, norm_real, Real.norm_eq_abs, ← mul_inv]
  exact Real.abs_sincPi_le_inv_pi_mul_abs (by rintro rfl; norm_num at hx)
/-- Positive `B_σ^∞(ℝ)` witness: for `0 ≤ σ`, `z ↦ exp(i σ z)` belongs to `B_σ^∞(ℝ)`. -/
theorem memBernsteinLp_top_exp_I_mul {σ : ℝ} (hσ : 0 ≤ σ) :
    MemBernsteinLp ⊤ σ (fun z : ℂ ↦ Complex.exp (Complex.I * (σ : ℂ) * z)) := by
  refine memBernsteinLp_top_iff.mpr ⟨?_, 1, zero_le_one, fun t ↦ ?_⟩
  · refine hasExponentialTypeLe_of_norm_le_mul_exp (C := 1) (by fun_prop) fun z ↦ ?_
    have hre : (Complex.I * (σ : ℂ) * z).re = -σ * z.im := by simp [mul_re, mul_im]
    rw [one_mul, Complex.norm_exp, hre]; refine Real.exp_le_exp.mpr ?_
    calc -σ * z.im = σ * (-z.im) := by ring
      _ ≤ σ * |z.im| := mul_le_mul_of_nonneg_left (neg_le_abs _) hσ
      _ ≤ σ * ‖z‖ := mul_le_mul_of_nonneg_left (abs_im_le_norm z) hσ
  · have hre : (Complex.I * (σ : ℂ) * (t : ℂ)).re = 0 := by simp [mul_re, mul_im]
    rw [Complex.norm_exp, hre, Real.exp_zero]
/-- Negative exponential-type witness: `z ↦ exp(z²)` does not have exponential type at most `σ` for
any `σ : ℝ`. -/
theorem not_hasExponentialTypeLe_exp_sq (σ : ℝ) :
    ¬ HasExponentialTypeLe σ (fun z : ℂ ↦ Complex.exp (z ^ 2)) := by
  intro h; obtain ⟨C, _, hC⟩ := h.2 1 zero_lt_one
  let x : ℝ := max 0 (σ + 1) + (C + 1) + 1
  have hx_pos : 0 < x := by linarith [le_max_left 0 (σ + 1)]
  have hle := hC (x : ℂ)
  rw [Complex.norm_exp, ← ofReal_pow, ofReal_re, norm_real, Real.norm_of_nonneg hx_pos.le] at hle
  have hC_lt : C < Real.exp (C + 1) := by linarith [Real.add_one_le_exp (C + 1)]
  have hstrict : C * Real.exp ((σ + 1) * x) < Real.exp (x ^ 2) :=
    calc C * Real.exp ((σ + 1) * x)
        < Real.exp (C + 1) * Real.exp ((σ + 1) * x) :=
          mul_lt_mul_of_pos_right hC_lt (Real.exp_pos _)
      _ = Real.exp ((C + 1) + (σ + 1) * x) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (x ^ 2) := Real.exp_le_exp.mpr
          (by nlinarith [le_max_left 0 (σ + 1), le_max_right 0 (σ + 1)])
  exact not_lt_of_ge hle hstrict
/-- Negative `B_σ^2(ℝ)` witness: the complex Gaussian `z ↦ exp(-π z²)` does not belong to
`B_σ^2(ℝ)` for any `σ : ℝ`. -/
theorem not_memBernsteinLp_two_gaussian (σ : ℝ) :
    ¬ MemBernsteinLp 2 σ (fun z : ℂ ↦ Complex.exp (-(Real.pi : ℂ) * z ^ 2)) := by
  intro h; let σ' : ℝ := max σ 0
  obtain ⟨f, hf_pw, hFeq⟩ := (memBernsteinLp_two_iff_exists_paleyWiener (le_max_right σ 0)).mp
    (h.mono_sigma (le_max_left σ 0))
  refine MeasureTheory.not_isPaleyWiener_gaussian (σ' / (2 * Real.pi))
    (hf_pw.isPaleyWiener_coeFn.of_ae_eq ?_)
  filter_upwards [hf_pw.coeFn_ae_eq_paleyWienerExt] with x hx; rw [hx, ← hFeq x]; simp

end PaperLib.Complex

/-! ### 6. Real-Line Bernstein Spaces `PaperLib.MeasureTheory.MemBernsteinLp` -/

namespace PaperLib.MeasureTheory

/-- Real-line Bernstein class `B_σ^p(ℝ)`: `f : ℝ → ℂ` belongs to `L^p(ℝ, ℂ)` and extends to an
entire function `F : ℂ → ℂ` of exponential type at most `σ` satisfying `F t = f t` for all
`t : ℝ`. -/
def MemBernsteinLp (p : ℝ≥0∞) (σ : ℝ) (f : ℝ → ℂ) : Prop :=
  MemLp f p volume ∧ ∃ F : ℂ → ℂ, PaperLib.Complex.HasExponentialTypeLe σ F ∧ ∀ t : ℝ, F t = f t
theorem memBernsteinLp_def (p : ℝ≥0∞) (σ : ℝ) (f : ℝ → ℂ) :
    MemBernsteinLp p σ f =
      (MemLp f p volume ∧ ∃ F : ℂ → ℂ,
        PaperLib.Complex.HasExponentialTypeLe σ F ∧ ∀ t : ℝ, F t = f t) := by
  unfold MemBernsteinLp; rfl
@[grind =] theorem memBernsteinLp_iff {p : ℝ≥0∞} {σ : ℝ} {f : ℝ → ℂ} :
    MemBernsteinLp p σ f ↔
      MemLp f p volume ∧ ∃ F : ℂ → ℂ,
        PaperLib.Complex.HasExponentialTypeLe σ F ∧ ∀ t : ℝ, F t = f t :=
  Iff.rfl
/-- Every `f ∈ B_σ^p(ℝ)` belongs to `L^p(ℝ, ℂ)`. -/
theorem MemBernsteinLp.memLp {p : ℝ≥0∞} {σ : ℝ} {f : ℝ → ℂ} (hf : MemBernsteinLp p σ f) :
    MemLp f p volume := hf.1
/-- The unique canonical entire extension `ℂ → ℂ` of `f ∈ B_σ^p(ℝ)`. -/
noncomputable def MemBernsteinLp.entireExt {p : ℝ≥0∞} {σ : ℝ} {f : ℝ → ℂ}
    (hf : MemBernsteinLp p σ f) : ℂ → ℂ := hf.2.choose
/-- `hf.entireExt` has exponential type at most `σ`. -/
theorem MemBernsteinLp.hasExponentialTypeLe_entireExt {p : ℝ≥0∞} {σ : ℝ} {f : ℝ → ℂ}
    (hf : MemBernsteinLp p σ f) : PaperLib.Complex.HasExponentialTypeLe σ hf.entireExt :=
  hf.2.choose_spec.1
@[simp, grind =] theorem MemBernsteinLp.entireExt_ofReal {p : ℝ≥0∞} {σ : ℝ} {f : ℝ → ℂ}
    (hf : MemBernsteinLp p σ f) (t : ℝ) : hf.entireExt t = f t := hf.2.choose_spec.2 t
/-- Uniqueness of the entire extension of `f ∈ B_σ^p(ℝ)`: any entire function `G : ℂ → ℂ` agreeing
with `f` on `ℝ` coincides with `hf.entireExt` on all of `ℂ`. -/
theorem MemBernsteinLp.entireExt_unique {p : ℝ≥0∞} {σ : ℝ} {f : ℝ → ℂ}
    (hf : MemBernsteinLp p σ f) {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hGt : ∀ t : ℝ, G t = f t) : G = hf.entireExt :=
  entire_eq_of_forall_real_eq hG hf.hasExponentialTypeLe_entireExt.differentiable fun t ↦
    (hGt t).trans (hf.entireExt_ofReal t).symm
/-- Lifting `f ∈ PaperLib.MeasureTheory.MemBernsteinLp p σ` to
`hf.entireExt ∈ PaperLib.Complex.MemBernsteinLp p σ`. -/
theorem MemBernsteinLp.complex_memBernsteinLp {p : ℝ≥0∞} {σ : ℝ} {f : ℝ → ℂ}
    (hf : MemBernsteinLp p σ f) : PaperLib.Complex.MemBernsteinLp p σ hf.entireExt := by
  refine ⟨hf.hasExponentialTypeLe_entireExt, ?_⟩
  simpa only [hf.entireExt_ofReal] using hf.memLp

/-- **Real-line two-way `L²` Paley–Wiener equivalence**: for `0 ≤ σ` and continuous `f : ℝ → ℂ`,
`f` belongs to the real-line Bernstein space `B_σ^2(ℝ)` if and only if `f ∈ PW²_{σ / (2π)}`. -/
theorem memBernsteinLp_two_iff_isPaleyWiener {σ : ℝ} (hσ : 0 ≤ σ) {f : ℝ → ℂ}
    (hf_cont : Continuous f) :
    MemBernsteinLp 2 σ f ↔ IsPaleyWiener (σ / (2 * Real.pi)) f := by
  let B : ℝ := σ / (2 * Real.pi)
  have hB : 0 ≤ B := div_nonneg hσ (by positivity)
  have h2piB : 2 * Real.pi * B = σ := by dsimp only [B]; field_simp [Real.pi_ne_zero]
  refine ⟨fun hf ↦ ?_, fun hpw ↦ ?_⟩
  · obtain ⟨g, hg_pw, hEq⟩ :=
      (PaperLib.Complex.memBernsteinLp_two_iff_exists_paleyWiener hσ).mp hf.complex_memBernsteinLp
    refine hg_pw.isPaleyWiener_coeFn.of_ae_eq ?_
    filter_upwards [hg_pw.coeFn_ae_eq_paleyWienerExt] with t ht
    rw [ht, ← hEq t, hf.entireExt_ofReal t]
  · obtain ⟨F, hF_diff, hF_real, hF_bd⟩ := hpw.exists_entire_extension hB hf_cont
    refine ⟨hpw.memLp_two, F, ?_, hF_real⟩
    refine PaperLib.Complex.hasExponentialTypeLe_of_norm_le_mul_exp
      (C := Real.sqrt (2 * B) * ‖hpw.memLp_two.toLp f‖) hF_diff fun z ↦ ?_
    refine (hF_bd z).trans ?_
    rw [h2piB]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) hσ))
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

end PaperLib.MeasureTheory
