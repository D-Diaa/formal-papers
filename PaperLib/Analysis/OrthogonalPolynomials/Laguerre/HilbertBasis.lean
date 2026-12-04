module

public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Analysis.InnerProductSpace.PolynomialCompleteness

import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.CharFun
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Orthonormal Laguerre Polynomials, Gamma `L²` Hilbert Basis, and Complex Laplace Transform

Constructs the orthonormal Laguerre polynomial family `Polynomial.orthonormalLaguerrePoly r rate n`
for the Gamma distribution `ProbabilityTheory.gammaMeasure r rate` (`0 < r`, `0 < rate`), proves
its exact degree and `L²` orthonormality, assembles the complete Hilbert basis
`Polynomial.laguerreHilbertBasis` of `MeasureTheory.Lp 𝕜 2 (gammaMeasure r rate)` over any
`[RCLike 𝕜]`, and establishes the closed-form complex Laplace–Laguerre transform on the half-plane
`-rate < s.re`.

## Main declarations

* `Polynomial.orthonormalLaguerrePoly`, `Polynomial.orthonormalLaguerrePoly_def`,
  `Polynomial.orthonormalLaguerrePoly_zero`, `Polynomial.degree_orthonormalLaguerrePoly`,
  `Polynomial.natDegree_orthonormalLaguerrePoly`,
  `Polynomial.integral_orthonormalLaguerrePoly_mul_gammaMeasure`.
* `Polynomial.laguerreHilbertBasis`, `Polynomial.coeFn_laguerreHilbertBasis`.
* `Polynomial.integrable_cexp_neg_mul_orthonormalLaguerrePoly`,
  `Polynomial.integral_cexp_neg_mul_orthonormalLaguerrePoly_gammaMeasure`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped Nat

namespace Polynomial

section GammaHilbertBasis

/-- The `n`-th orthonormal Laguerre polynomial for the Gamma law `gammaMeasure r rate`:
`Qₙ(X) = ((-1) ^ n / √(choose (n + r - 1) n)) * Lₙ^{(r - 1)}(rate * X)`. -/
noncomputable def orthonormalLaguerrePoly (r rate : ℝ) (n : ℕ) : ℝ[X] :=
  C ((-1 : ℝ) ^ n / Real.sqrt (Ring.choose ((n : ℝ) + r - 1) n)) *
    (genLaguerre ℝ (r - 1) n).comp (C rate * X)

/-- Definitional expansion of `Polynomial.orthonormalLaguerrePoly`. -/
theorem orthonormalLaguerrePoly_def (r rate : ℝ) (n : ℕ) :
    orthonormalLaguerrePoly r rate n =
      C ((-1 : ℝ) ^ n / Real.sqrt (Ring.choose ((n : ℝ) + r - 1) n)) *
        (genLaguerre ℝ (r - 1) n).comp (C rate * X) :=
  (rfl)

/-- Degree-zero orthonormal Laguerre polynomial is `1`. -/
@[simp]
theorem orthonormalLaguerrePoly_zero (r rate : ℝ) : orthonormalLaguerrePoly r rate 0 = 1 := by
  simp [orthonormalLaguerrePoly_def]

/-- Exact degree of `orthonormalLaguerrePoly r rate n` in `WithBot ℕ` for `0 < r`, `0 < rate`. -/
theorem degree_orthonormalLaguerrePoly {r rate : ℝ} (hr : 0 < r) (hrate : 0 < rate) (n : ℕ) :
    (orthonormalLaguerrePoly r rate n).degree = (n : WithBot ℕ) := by
  have hpos : 0 < Ring.choose ((n : ℝ) + r - 1) n := ring_choose_add_sub_one_pos hr n
  have hc : (-1 : ℝ) ^ n / Real.sqrt (Ring.choose ((n : ℝ) + r - 1) n) ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (Real.sqrt_pos.mpr hpos).ne'
  have hq : (C rate * X).degree = 1 := degree_C_mul_X hrate.ne'
  rw [orthonormalLaguerrePoly_def, degree_C_mul hc,
    degree_comp (by rw [hq]; norm_num), hq, degree_genLaguerre, mul_one]

/-- Exact natural degree of `orthonormalLaguerrePoly r rate n` for `0 < r`, `0 < rate`. -/
theorem natDegree_orthonormalLaguerrePoly {r rate : ℝ} (hr : 0 < r) (hrate : 0 < rate) (n : ℕ) :
    (orthonormalLaguerrePoly r rate n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_orthonormalLaguerrePoly hr hrate n)

/-- **Orthonormality of `orthonormalLaguerrePoly` under `gammaMeasure r rate`**:
`∫ x, Q_k(x) * Q_n(x) ∂(gammaMeasure r rate) = if k = n then 1 else 0`. -/
theorem integral_orthonormalLaguerrePoly_mul_gammaMeasure {r rate : ℝ}
    (hr : 0 < r) (hrate : 0 < rate) (k n : ℕ) :
    ∫ x, (orthonormalLaguerrePoly r rate k).eval x * (orthonormalLaguerrePoly r rate n).eval x
        ∂(gammaMeasure r rate) =
      if k = n then 1 else 0 := by
  set ck := (-1 : ℝ) ^ k / Real.sqrt (Ring.choose ((k : ℝ) + r - 1) k)
  set cn := (-1 : ℝ) ^ n / Real.sqrt (Ring.choose ((n : ℝ) + r - 1) n)
  have hmeas : Measurable fun x : ℝ ↦ rate * x := measurable_const_mul rate
  have hg : AEStronglyMeasurable
      (fun u : ℝ ↦ (genLaguerre ℝ (r - 1) k).eval u * (genLaguerre ℝ (r - 1) n).eval u)
      ((gammaMeasure r rate).map (rate * ·)) :=
    ((genLaguerre ℝ (r - 1) k).continuous.mul (genLaguerre ℝ (r - 1) n).continuous).measurable
      |>.aestronglyMeasurable
  have hmap : (gammaMeasure r rate).map (rate * ·) = gammaMeasure r 1 := by
    rw [TauCeti.Probability.gammaMeasure_map_const_mul hrate, div_self hrate.ne']
  have hpush : ∫ x, (genLaguerre ℝ (r - 1) k).eval (rate * x) *
      (genLaguerre ℝ (r - 1) n).eval (rate * x) ∂(gammaMeasure r rate) =
      ∫ u, (genLaguerre ℝ (r - 1) k).eval u * (genLaguerre ℝ (r - 1) n).eval u
        ∂(gammaMeasure r 1) := by
    rw [← hmap, integral_map hmeas.aemeasurable hg]
  have hpt : ∀ x : ℝ,
      (orthonormalLaguerrePoly r rate k).eval x * (orthonormalLaguerrePoly r rate n).eval x =
      (ck * cn) * ((genLaguerre ℝ (r - 1) k).eval (rate * x) *
        (genLaguerre ℝ (r - 1) n).eval (rate * x)) := fun x ↦ by
    simp only [orthonormalLaguerrePoly_def, ck, cn, eval_mul, eval_C, eval_comp, eval_X]
    ring
  simp_rw [hpt]
  rw [integral_const_mul, hpush,
    TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hr one_pos]
  simp only [smul_eq_mul, Real.one_rpow, one_mul, one_div]
  have hreord : ∫ x in Set.Ioi (0 : ℝ),
      (Real.Gamma r)⁻¹ * x ^ (r - 1) * Real.exp (-x) *
        ((genLaguerre ℝ (r - 1) k).eval x * (genLaguerre ℝ (r - 1) n).eval x) =
      (Real.Gamma r)⁻¹ * ∫ x in Set.Ioi (0 : ℝ),
        (genLaguerre ℝ (r - 1) k).eval x * (genLaguerre ℝ (r - 1) n).eval x *
          (x ^ (r - 1) * Real.exp (-x)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
  rw [hreord, integral_genLaguerre_mul (by linarith : -1 < r - 1) k n]
  by_cases hkn : k = n
  · subst k
    rw [ite_eq_left rfl, ite_eq_left rfl,
      Gamma_add_nat_add_one_div_factorial (by linarith : -1 < r - 1) n]
    have hΓ : Real.Gamma r ≠ 0 := (Real.Gamma_pos_of_pos hr).ne'
    have hch : 0 < Ring.choose ((n : ℝ) + r - 1) n := ring_choose_add_sub_one_pos hr n
    have harg1 : r - 1 + 1 = r := by ring
    have harg2 : r - 1 + (n : ℝ) = (n : ℝ) + r - 1 := by ring
    rw [harg1, harg2]
    dsimp only [ck, cn]
    have hsq2 : Real.sqrt (Ring.choose ((n : ℝ) + r - 1) n) ^ 2 =
        Ring.choose ((n : ℝ) + r - 1) n :=
      Real.sq_sqrt hch.le
    have hrt : Real.sqrt (Ring.choose ((n : ℝ) + r - 1) n) ≠ 0 := (Real.sqrt_pos.mpr hch).ne'
    field_simp [hΓ, hrt]
    rw [← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow, one_mul, hsq2]
  · rw [ite_eq_right hkn, ite_eq_right hkn, mul_zero, mul_zero]

private theorem exp_moment_gammaPDFReal {r rate : ℝ} (hr : 0 < r) (hrate : 0 < rate) :
    ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * |x|))
      (volume.withDensity fun x ↦ ENNReal.ofReal (gammaPDFReal r rate x)) := by
  refine ⟨rate / 2, half_pos hrate, ?_⟩
  rw [← TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal]
  refine (TauCeti.Probability.integrable_exp_mul_id_gammaMeasure hr hrate
    (by linarith : rate / 2 < rate)).congr ?_
  filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure r rate] with x hx
  rw [abs_of_pos hx]

private theorem memLp_orthonormalLaguerrePoly (𝕜 : Type*) [RCLike 𝕜] {r rate : ℝ}
    (hr : 0 < r) (hrate : 0 < rate) (n : ℕ) :
    MemLp (fun x : ℝ ↦ (algebraMap ℝ 𝕜)
        ((orthonormalLaguerrePoly r rate n).eval x / Real.sqrt (1 : ℝ))) 2
      (volume.withDensity fun x ↦ ENNReal.ofReal (gammaPDFReal r rate x)) :=
  TauCeti.memLp_two_bareNormalized (𝕜 := 𝕜) (exp_moment_gammaPDFReal hr hrate)
    (orthonormalLaguerrePoly r rate) (fun _ ↦ (1 : ℝ)) n

private theorem integral_orthonormalLaguerrePoly_mul_gammaPDFReal {r rate : ℝ}
    (hr : 0 < r) (hrate : 0 < rate) (k n : ℕ) :
    (∫ x : ℝ, (orthonormalLaguerrePoly r rate k).eval x *
        (orthonormalLaguerrePoly r rate n).eval x * gammaPDFReal r rate x) =
      if k = n then 1 else 0 := by
  rw [← integral_orthonormalLaguerrePoly_mul_gammaMeasure hr hrate k n,
    TauCeti.Probability.integral_gammaMeasure_eq hr hrate]
  simp only [smul_eq_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)

private noncomputable def laguerreHilbertBasisAux (𝕜 : Type*) [RCLike 𝕜] {r rate : ℝ}
    (hr : 0 < r) (hrate : 0 < rate) :
    HilbertBasis ℕ 𝕜
      (Lp 𝕜 2 (volume.withDensity fun x ↦ ENNReal.ofReal (gammaPDFReal r rate x))) :=
  TauCeti.hilbertBasisOfWeightedMeasure (𝕜 := 𝕜)
    (fun n x ↦ (orthonormalLaguerrePoly r rate n).eval x)
    (fun x ↦ gammaPDFReal r rate x) (fun _ ↦ (1 : ℝ))
    (Filter.Eventually.of_forall fun x ↦ gammaPDFReal_nonneg hr hrate x)
    (measurable_gammaPDFReal r rate).aemeasurable
    (fun _ ↦ one_pos)
    (integral_orthonormalLaguerrePoly_mul_gammaPDFReal hr hrate)
    (memLp_orthonormalLaguerrePoly 𝕜 hr hrate)
    (TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot (𝕜 := 𝕜)
      (orthonormalLaguerrePoly r rate) (fun x ↦ gammaPDFReal r rate x) (fun _ ↦ (1 : ℝ))
      (degree_orthonormalLaguerrePoly hr hrate) (fun _ ↦ one_pos)
      (exp_moment_gammaPDFReal hr hrate) (memLp_orthonormalLaguerrePoly 𝕜 hr hrate))

/-- **The orthonormal Laguerre polynomials form a Hilbert basis of `L²(gammaMeasure r rate)`.**
Orthonormality comes from `Polynomial.integral_orthonormalLaguerrePoly_mul_gammaMeasure` and
completeness from moment determinacy (`TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot`)
using the exponential moment of `gammaMeasure r rate` at `rate / 2`. -/
noncomputable def laguerreHilbertBasis (𝕜 : Type*) [RCLike 𝕜] {r rate : ℝ}
    (hr : 0 < r) (hrate : 0 < rate) :
    HilbertBasis ℕ 𝕜 (Lp 𝕜 2 (gammaMeasure r rate)) :=
  laguerreHilbertBasisAux 𝕜 hr hrate

/-- **Element-level characterization of `laguerreHilbertBasis`**: the `n`-th basis vector is
represented a.e. under `gammaMeasure r rate` by
`x ↦ algebraMap ℝ 𝕜 ((orthonormalLaguerrePoly r rate n).eval x)`. -/
theorem coeFn_laguerreHilbertBasis (𝕜 : Type*) [RCLike 𝕜] {r rate : ℝ}
    (hr : 0 < r) (hrate : 0 < rate) (n : ℕ) :
    ⇑(laguerreHilbertBasis 𝕜 hr hrate n) =ᵐ[gammaMeasure r rate]
      fun x ↦ (algebraMap ℝ 𝕜) ((orthonormalLaguerrePoly r rate n).eval x) := by
  have hcoe : ⇑(laguerreHilbertBasisAux 𝕜 hr hrate) =
      TauCeti.bareNormalizedLp (𝕜 := 𝕜)
        (fun n x ↦ (orthonormalLaguerrePoly r rate n).eval x)
        (fun x ↦ gammaPDFReal r rate x) (fun _ ↦ (1 : ℝ))
        (memLp_orthonormalLaguerrePoly 𝕜 hr hrate) :=
    TauCeti.coe_hilbertBasisOfWeightedMeasure _ _ _ _ _ _ _ _ _
  change ⇑(laguerreHilbertBasisAux 𝕜 hr hrate n) =ᵐ[
      volume.withDensity fun x ↦ ENNReal.ofReal (gammaPDFReal r rate x)]
    fun x ↦ (algebraMap ℝ 𝕜) ((orthonormalLaguerrePoly r rate n).eval x)
  rw [hcoe]
  filter_upwards [TauCeti.coeFn_bareNormalizedLp (𝕜 := 𝕜)
    (fun n x ↦ (orthonormalLaguerrePoly r rate n).eval x)
    (fun x ↦ gammaPDFReal r rate x) (fun _ ↦ (1 : ℝ))
    (memLp_orthonormalLaguerrePoly 𝕜 hr hrate) n] with x hx
  rw [Real.sqrt_one, div_one] at hx
  exact hx

end GammaHilbertBasis

section ComplexLaplaceTransform

private lemma gammaPDFReal_mul_pow {r rate : ℝ} (hr : 0 < r) (hrate : 0 < rate) (i : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    gammaPDFReal r rate x * x ^ i =
      (Real.Gamma (r + i) / (Real.Gamma r * rate ^ i)) * gammaPDFReal (r + i) rate x := by
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx,
    TauCeti.Probability.gammaPDFReal_of_nonneg hx]
  have hΓr : Real.Gamma r ≠ 0 := (Real.Gamma_pos_of_pos hr).ne'
  have hΓri : Real.Gamma (r + i) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) i])).ne'
  have hri : rate ^ i ≠ 0 := pow_ne_zero i hrate.ne'
  rw [Real.rpow_add hrate, Real.rpow_natCast]
  rcases hx.eq_or_lt with rfl | hpos
  · cases i with
    | zero =>
      simp only [Nat.cast_zero, add_zero, pow_zero, mul_one, div_self hΓr, one_mul]
    | succ m =>
      have h0 : (0 : ℝ) ^ (m + 1) = 0 := zero_pow (Nat.succ_ne_zero m)
      have hexp_ne : r + ((m + 1 : ℕ) : ℝ) - 1 ≠ 0 := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
      have hr0 : (0 : ℝ) ^ (r + ((m + 1 : ℕ) : ℝ) - 1) = 0 := Real.zero_rpow hexp_ne
      rw [h0, mul_zero, hr0, mul_zero, zero_mul, mul_zero]
  · have hxpow : x ^ (r + (i : ℝ) - 1) = x ^ (r - 1) * x ^ i := by
      rw [show r + (i : ℝ) - 1 = (r - 1) + (i : ℝ) by ring, Real.rpow_add hpos, Real.rpow_natCast]
    rw [hxpow]
    field_simp [hΓr, hΓri, hri]

private lemma integrable_cexp_neg_mul_pow_gammaMeasure {r rate : ℝ}
    (hr : 0 < r) (hrate : 0 < rate) {s : ℂ} (hs : -rate < s.re) (i : ℕ) :
    Integrable (fun x : ℝ ↦ Complex.exp (-s * (x : ℂ)) * (x : ℂ) ^ i) (gammaMeasure r rate) := by
  have hri : 0 < r + (i : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hexp_real : Integrable (fun x : ℝ ↦ Real.exp (-s.re * x)) (gammaMeasure (r + i) rate) :=
    TauCeti.Probability.integrable_exp_mul_id_gammaMeasure hri hrate (by linarith)
  rw [TauCeti.Probability.integrable_gammaMeasure_iff hri hrate] at hexp_real
  rw [TauCeti.Probability.integrable_gammaMeasure_iff hr hrate]
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ gammaPDFReal r rate x • (Complex.exp (-s * (x : ℂ)) * (x : ℂ) ^ i)) volume := by
    refine ((measurable_gammaPDFReal r rate).aestronglyMeasurable).smul ?_
    exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal) |>.mul
      (Complex.continuous_ofReal.pow i)).aestronglyMeasurable
  refine (hexp_real.const_mul (Real.Gamma (r + i) / (Real.Gamma r * rate ^ i))).mono' hmeas ?_
  filter_upwards with x
  rcases le_or_gt 0 x with hx | hx
  · rw [norm_smul, Real.norm_of_nonneg (gammaPDFReal_nonneg hr hrate x), norm_mul,
      Complex.norm_exp, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx]
    have hre : (-s * (x : ℂ)).re = -s.re * x := by simp
    rw [hre]
    have hfac := gammaPDFReal_mul_pow hr hrate i hx
    simp only [smul_eq_mul]
    exact le_of_eq (by
      calc gammaPDFReal r rate x * (Real.exp (-s.re * x) * x ^ i)
          = (gammaPDFReal r rate x * x ^ i) * Real.exp (-s.re * x) := by ring
        _ = Real.Gamma (r + i) / (Real.Gamma r * rate ^ i) *
            (gammaPDFReal (r + i) rate x * Real.exp (-s.re * x)) := by rw [hfac]; ring)
  · have h0 : gammaPDFReal r rate x = 0 := by rw [gammaPDFReal, ite_eq_right (not_le.mpr hx)]
    have h0' : gammaPDFReal (r + i) rate x = 0 := by
      rw [gammaPDFReal, ite_eq_right (not_le.mpr hx)]
    simp [h0, h0']

private lemma integral_cexp_neg_mul_pow_gammaMeasure {r rate : ℝ}
    (hr : 0 < r) (hrate : 0 < rate) {s : ℂ} (hs : -rate < s.re) (i : ℕ) :
    ∫ x : ℝ, Complex.exp (-s * (x : ℂ)) * (x : ℂ) ^ i ∂(gammaMeasure r rate) =
      ((Real.Gamma (r + i) / (Real.Gamma r * rate ^ i) : ℝ) : ℂ) *
        ((rate : ℂ) / ((rate : ℂ) + s)) ^ i *
        (((rate : ℂ) / ((rate : ℂ) + s)) ^ (r : ℂ)) := by
  have hri : 0 < r + (i : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) i]
  set C₀ : ℝ := Real.Gamma (r + i) / (Real.Gamma r * rate ^ i)
  have htr : ∫ x : ℝ, Complex.exp (-s * (x : ℂ)) * (x : ℂ) ^ i ∂(gammaMeasure r rate) =
      (C₀ : ℂ) * complexMGF id (gammaMeasure (r + i) rate) (-s) := by
    rw [TauCeti.Probability.integral_gammaMeasure_eq hr hrate, complexMGF,
      TauCeti.Probability.integral_gammaMeasure_eq hri hrate, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    rcases le_or_gt 0 x with hx | hx
    · have hfac := gammaPDFReal_mul_pow hr hrate i hx
      simp only [id_eq, Complex.real_smul]
      have hfacC : (gammaPDFReal r rate x : ℂ) * (x : ℂ) ^ i =
          (C₀ : ℂ) * (gammaPDFReal (r + i) rate x : ℂ) := by
        exact_mod_cast hfac
      calc (gammaPDFReal r rate x : ℂ) * (Complex.exp (-s * (x : ℂ)) * (x : ℂ) ^ i)
          = ((gammaPDFReal r rate x : ℂ) * (x : ℂ) ^ i) * Complex.exp (-s * (x : ℂ)) := by ring
        _ = (C₀ : ℂ) * ((gammaPDFReal (r + i) rate x : ℂ) * Complex.exp (-s * (x : ℂ))) := by
          rw [hfacC]; ring
    · have h0 : gammaPDFReal r rate x = 0 := by rw [gammaPDFReal, ite_eq_right (not_le.mpr hx)]
      have h0' : gammaPDFReal (r + i) rate x = 0 := by
        rw [gammaPDFReal, ite_eq_right (not_le.mpr hx)]
      simp [h0, h0']
  have hre_neg : (-s).re < rate := by simp only [Complex.neg_re]; linarith
  rw [htr, TauCeti.Probability.complexMGF_id_gammaMeasure hri hrate hre_neg]
  have hrateC : (rate : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrate.ne'
  set w : ℂ := ((rate : ℂ) + s) / (rate : ℂ)
  have hw_re : 0 < w.re := by
    have hre : w.re = (rate + s.re) / rate := by
      simp only [w, Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re]
    rw [hre]
    exact div_pos (by linarith) hrate
  have hw_ne : w ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hw_re; exact lt_irrefl 0 hw_re
  have hw_arg : w.arg ≠ Real.pi := by
    have hlt := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hw_re)
    linarith [Real.pi_pos]
  have hbase : 1 - (-s) / (rate : ℂ) = w := by
    dsimp only [w]; field_simp [hrateC]; ring
  have hwinv : w⁻¹ = (rate : ℂ) / ((rate : ℂ) + s) := inv_div _ _
  have hpow : w ^ (-((r + (i : ℝ) : ℝ) : ℂ)) =
      ((rate : ℂ) / ((rate : ℂ) + s)) ^ i * (((rate : ℂ) / ((rate : ℂ) + s)) ^ (r : ℂ)) := by
    push_cast
    rw [neg_add, Complex.cpow_add _ _ hw_ne, Complex.cpow_neg, Complex.cpow_neg,
      Complex.cpow_natCast, ← Complex.inv_cpow w (r : ℂ) hw_arg, ← inv_pow, hwinv, mul_comm]
  rw [hbase, hpow]
  ring

/-- Integrability of `x ↦ Complex.exp (-s * x) * Qₙ(x)` under `gammaMeasure r rate` for
`0 < r`, `0 < rate`, and `-rate < s.re`. -/
theorem integrable_cexp_neg_mul_orthonormalLaguerrePoly {r rate : ℝ}
    (hr : 0 < r) (hrate : 0 < rate) {s : ℂ} (hs : -rate < s.re) (n : ℕ) :
    Integrable
      (fun x : ℝ ↦
        Complex.exp (-s * (x : ℂ)) * (((orthonormalLaguerrePoly r rate n).eval x : ℝ) : ℂ))
      (gammaMeasure r rate) := by
  let Q := orthonormalLaguerrePoly r rate n
  have hsum : Integrable (fun x : ℝ ↦ ∑ i ∈ range (Q.natDegree + 1),
      (Q.coeff i : ℂ) * (Complex.exp (-s * (x : ℂ)) * (x : ℂ) ^ i)) (gammaMeasure r rate) :=
    integrable_finsetSum _ fun i _ ↦
      (integrable_cexp_neg_mul_pow_gammaMeasure hr hrate hs i).const_mul _
  refine hsum.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  change (∑ i ∈ range (Q.natDegree + 1),
      (Q.coeff i : ℂ) * (Complex.exp (-s * (x : ℂ)) * (x : ℂ) ^ i)) =
    Complex.exp (-s * (x : ℂ)) * ((Q.eval x : ℝ) : ℂ)
  rw [eval_eq_sum_range, Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  push_cast
  ring

/-- **Complex Laplace–Laguerre transform** under `gammaMeasure r rate` for `0 < r`, `0 < rate`,
and `-rate < s.re`:
`∫ x, exp (-s * x) * Qₙ(x) ∂(gammaMeasure r rate)
  = (-1) ^ n * √(choose (n + r - 1) n) * (s / (rate + s)) ^ n * (rate / (rate + s)) ^ r`. -/
theorem integral_cexp_neg_mul_orthonormalLaguerrePoly_gammaMeasure {r rate : ℝ}
    (hr : 0 < r) (hrate : 0 < rate) {s : ℂ} (hs : -rate < s.re) (n : ℕ) :
    ∫ x : ℝ, Complex.exp (-s * (x : ℂ)) * (((orthonormalLaguerrePoly r rate n).eval x : ℝ) : ℂ)
        ∂(gammaMeasure r rate) =
      (-1 : ℂ) ^ n * (Real.sqrt (Ring.choose ((n : ℝ) + r - 1) n) : ℂ) *
        (s / ((rate : ℂ) + s)) ^ n * (((rate : ℂ) / ((rate : ℂ) + s)) ^ (r : ℂ)) := by
  set c_n : ℝ := (-1 : ℝ) ^ n / Real.sqrt (Ring.choose ((n : ℝ) + r - 1) n)
  set z : ℂ := (rate : ℂ) / ((rate : ℂ) + s)
  have hch_pos : 0 < Ring.choose ((n : ℝ) + r - 1) n := ring_choose_add_sub_one_pos hr n
  have hΓr : Real.Gamma r ≠ 0 := (Real.Gamma_pos_of_pos hr).ne'
  have hrate_ne : rate ≠ 0 := hrate.ne'
  have hterm_int : ∀ i ∈ range (n + 1), Integrable (fun x : ℝ ↦
      ((c_n * ((-1 : ℝ) ^ i * Ring.choose ((r - 1) + n) (n - i) / (i ! : ℝ)) * rate ^ i : ℝ) : ℂ) *
        (Complex.exp (-s * (x : ℂ)) * (x : ℂ) ^ i)) (gammaMeasure r rate) := fun i _ ↦
    (integrable_cexp_neg_mul_pow_gammaMeasure hr hrate hs i).const_mul _
  have hexpand : ∫ x : ℝ,
      Complex.exp (-s * (x : ℂ)) * (((orthonormalLaguerrePoly r rate n).eval x : ℝ) : ℂ)
        ∂(gammaMeasure r rate) =
      ∑ i ∈ range (n + 1),
        ((c_n * ((-1 : ℝ) ^ i * Ring.choose ((r - 1) + n) (n - i) / (i ! : ℝ)) * rate ^ i : ℝ) :
          ℂ) *
          (((Real.Gamma (r + i) / (Real.Gamma r * rate ^ i) : ℝ) : ℂ) * z ^ i *
            (z ^ (r : ℂ))) := by
    calc ∫ x : ℝ,
            Complex.exp (-s * (x : ℂ)) * (((orthonormalLaguerrePoly r rate n).eval x : ℝ) : ℂ)
            ∂(gammaMeasure r rate)
        = ∫ x : ℝ, ∑ i ∈ range (n + 1),
            ((c_n * ((-1 : ℝ) ^ i * Ring.choose ((r - 1) + n) (n - i) / (i ! : ℝ)) *
                rate ^ i : ℝ) : ℂ) *
              (Complex.exp (-s * (x : ℂ)) * (x : ℂ) ^ i) ∂(gammaMeasure r rate) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          simp only [orthonormalLaguerrePoly_def, c_n, eval_mul, eval_C, eval_comp, eval_X,
            genLaguerre_def, eval_finsetSum, eval_pow]
          rw [Complex.ofReal_mul, Complex.ofReal_sum, mul_sum, mul_sum]
          refine sum_congr rfl fun i _ ↦ ?_
          push_cast
          rw [mul_pow]
          ring
      _ = ∑ i ∈ range (n + 1), ∫ x : ℝ,
            ((c_n * ((-1 : ℝ) ^ i * Ring.choose ((r - 1) + n) (n - i) / (i ! : ℝ)) *
                rate ^ i : ℝ) : ℂ) *
              (Complex.exp (-s * (x : ℂ)) * (x : ℂ) ^ i) ∂(gammaMeasure r rate) :=
          integral_finsetSum _ hterm_int
      _ = _ := by
          refine sum_congr rfl fun i _ ↦ ?_
          rw [integral_const_mul, integral_cexp_neg_mul_pow_gammaMeasure hr hrate hs i]
  rw [hexpand]
  have hterm : ∀ i ∈ range (n + 1),
      ((c_n * ((-1 : ℝ) ^ i * Ring.choose ((r - 1) + n) (n - i) / (i ! : ℝ)) * rate ^ i : ℝ) : ℂ) *
        (((Real.Gamma (r + i) / (Real.Gamma r * rate ^ i) : ℝ) : ℂ) * z ^ i * (z ^ (r : ℂ))) =
      ((c_n * Ring.choose ((n : ℝ) + r - 1) n : ℝ) : ℂ) * (z ^ (r : ℂ)) *
        ((-z) ^ i * (n.choose i : ℂ)) := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hif : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hΓ : Real.Gamma (r + i) = (i ! : ℝ) * Ring.choose (r + i - 1) i * Real.Gamma r := by
      have h := Gamma_add_nat_add_one_div_factorial (α := r - 1) (by linarith) i
      rw [show r - 1 + (i : ℝ) + 1 = r + i by ring, show r - 1 + 1 = r by ring,
        show r - 1 + (i : ℝ) = r + i - 1 by ring, div_eq_iff hif] at h
      linarith
    have hchoose : (n.choose i : ℝ) * Ring.choose ((n : ℝ) + r - 1) n =
        Ring.choose ((n : ℝ) + r - 1) (n - i) * Ring.choose (r + (i : ℝ) - 1) i := by
      have h := Ring.choose_smul_choose ((n : ℝ) + r - 1) (Nat.sub_le n i)
      simp only [nsmul_eq_mul] at h
      rw [Nat.choose_symm hin, show n - (n - i) = i by omega,
        show ((n : ℝ) + r - 1) - ((n - i : ℕ) : ℝ) = r + (i : ℝ) - 1 by
          rw [Nat.cast_sub hin]; ring] at h
      exact h
    have hreal : c_n * ((-1 : ℝ) ^ i * Ring.choose ((r - 1) + n) (n - i) / (i ! : ℝ)) * rate ^ i *
        (Real.Gamma (r + i) / (Real.Gamma r * rate ^ i)) =
        (c_n * Ring.choose ((n : ℝ) + r - 1) n) * ((-1 : ℝ) ^ i * (n.choose i : ℝ)) := by
      have harg : (r - 1) + (n : ℝ) = (n : ℝ) + r - 1 := by ring
      have hri_ne : rate ^ i ≠ 0 := pow_ne_zero i hrate_ne
      calc c_n * ((-1 : ℝ) ^ i * Ring.choose ((r - 1) + n) (n - i) / (i ! : ℝ)) * rate ^ i *
            (Real.Gamma (r + i) / (Real.Gamma r * rate ^ i))
          = c_n * (-1 : ℝ) ^ i *
              (Ring.choose ((n : ℝ) + r - 1) (n - i) * Ring.choose (r + (i : ℝ) - 1) i) := by
            rw [harg, hΓ]
            field_simp [hif, hΓr, hri_ne]
        _ = c_n * (-1 : ℝ) ^ i * ((n.choose i : ℝ) * Ring.choose ((n : ℝ) + r - 1) n) := by
            rw [← hchoose]
        _ = (c_n * Ring.choose ((n : ℝ) + r - 1) n) * ((-1 : ℝ) ^ i * (n.choose i : ℝ)) := by
            ring
    have hC : ((c_n * ((-1 : ℝ) ^ i * Ring.choose ((r - 1) + n) (n - i) / (i ! : ℝ)) *
          rate ^ i : ℝ) : ℂ) *
        ((Real.Gamma (r + i) / (Real.Gamma r * rate ^ i) : ℝ) : ℂ) =
        ((c_n * Ring.choose ((n : ℝ) + r - 1) n : ℝ) : ℂ) *
          ((-1 : ℂ) ^ i * (n.choose i : ℂ)) := by
      exact_mod_cast hreal
    calc ((c_n * ((-1 : ℝ) ^ i * Ring.choose ((r - 1) + n) (n - i) / (i ! : ℝ)) *
            rate ^ i : ℝ) : ℂ) *
          (((Real.Gamma (r + i) / (Real.Gamma r * rate ^ i) : ℝ) : ℂ) * z ^ i * (z ^ (r : ℂ)))
        = (((c_n * ((-1 : ℝ) ^ i * Ring.choose ((r - 1) + n) (n - i) / (i ! : ℝ)) *
              rate ^ i : ℝ) : ℂ) *
            ((Real.Gamma (r + i) / (Real.Gamma r * rate ^ i) : ℝ) : ℂ)) *
          (z ^ i * (z ^ (r : ℂ))) := by ring
      _ = ((c_n * Ring.choose ((n : ℝ) + r - 1) n : ℝ) : ℂ) * (z ^ (r : ℂ)) *
          ((-z) ^ i * (n.choose i : ℂ)) := by
        rw [hC, neg_pow]; ring
  rw [sum_congr rfl hterm, ← mul_sum]
  have hbinom : ∑ i ∈ range (n + 1), (-z) ^ i * (n.choose i : ℂ) = (1 - z) ^ n := by
    have h := add_pow (-z) (1 : ℂ) n
    simp only [one_pow, mul_one] at h
    rw [← h]
    congr 1
    ring
  have h1z : 1 - z = s / ((rate : ℂ) + s) := by
    have hden : (rate : ℂ) + s ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h
      simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this
      linarith
    dsimp only [z]
    field_simp [hden]
    ring
  have hcn_simp : c_n * Ring.choose ((n : ℝ) + r - 1) n =
      (-1 : ℝ) ^ n * Real.sqrt (Ring.choose ((n : ℝ) + r - 1) n) := by
    dsimp only [c_n]
    have hrt : Real.sqrt (Ring.choose ((n : ℝ) + r - 1) n) ≠ 0 := (Real.sqrt_pos.mpr hch_pos).ne'
    field_simp [hrt]
    rw [Real.sq_sqrt hch_pos.le]
  rw [hbinom, h1z, hcn_simp]
  push_cast
  ring

end ComplexLaplaceTransform

end Polynomial
