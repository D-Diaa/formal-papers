module

public import PaperLib.NumberTheory.ArithmeticFunction.SquarefreeDensity
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaPartialFraction
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma

/-!
# Vertical-Line Perron--Mellin Formula for Second-Order von Mangoldt Sums

This module establishes the vertical-line Perron--Mellin inversion integrals along
$\mathrm{Re}\,s = 1$, combines the Hadamard partial-fraction representation of
$-\zeta'(w) / \zeta(w)$ with Gauss's digamma series, and integrates term by term along
$\mathrm{Re}\,w = 2$ against the absolutely integrable Perron kernel $y^{w - 1} / (w - 1)^2$ to
obtain the contour-free vertical-line expansion of
$L_2(y) = \sum_{1 \le n \le \lfloor y \rfloor_+} (\Lambda(n) / n) \log(y / n)$. All results hold
unconditionally under standard Lean axioms.

## Main results

- `PaperLib.ArithmeticFunction.perron_inv_sq_eq_posLog`,
  `PaperLib.ArithmeticFunction.perron_inv_cube_eq_half_sq_log`,
  `PaperLib.ArithmeticFunction.perron_inv_sq_sub_eq`: vertical-line Perron--Mellin inversion
  integrals on $\mathrm{Re}\,s = 1$.
- `PaperLib.ArithmeticFunction.neg_logDeriv_riemannZeta_eq_hadamard_gauss`: Hadamard--Gauss
  partial-fraction expansion of $-\zeta'(w) / \zeta(w)$ on $\mathrm{Re}\,w > 0$.
- `PaperLib.ArithmeticFunction.vonMangoldtLogSum_eq_hadamard_series`: unconditional vertical-line
  expansion of $L_2(y)$ for all $y \ge 1$.

## References

- E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., Oxford University Press,
  1986.
- O. Ramaré, *Explicit estimates on several summatory functions involving the Moebius function*,
  Math. Comp. **84** (2015), no. 293, 1359–1387.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped ArithmeticFunction BigOperators Interval

namespace PaperLib.ArithmeticFunction

/-! ### 1. Vertical-Line Perron--Mellin Integrals -/

private lemma norm_one_add_mul_I (t : ℝ) :
    ‖(1 : ℂ) + (t : ℂ) * I‖ = Real.sqrt (1 + t ^ 2) := by
  have hre : ((1 : ℂ) + (t : ℂ) * I).re = 1 := by simp
  have him : ((1 : ℂ) + (t : ℂ) * I).im = t := by simp
  rw [Complex.norm_def, Complex.normSq_apply, hre, him]
  ring_nf

private lemma norm_one_add_mul_I_sq (t : ℝ) :
    ‖((1 : ℂ) + (t : ℂ) * I) ^ 2‖ = 1 + t ^ 2 := by
  rw [norm_pow, norm_one_add_mul_I, Real.sq_sqrt (by positivity)]

private lemma one_add_mul_I_ne_zero (t : ℝ) : (1 : ℂ) + (t : ℂ) * I ≠ 0 := by
  intro h
  have := congr_arg Complex.re h
  simp at this

private lemma tendsto_pow_mul_exp_neg_complex {c : ℂ} (hc : 0 < c.re) (n : ℕ) :
    Tendsto (fun v : ℝ ↦ (v : ℂ) ^ n * Complex.exp (-c * (v : ℂ))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : ∀ v : ℝ, 0 ≤ v →
      ‖(v : ℂ) ^ n * Complex.exp (-c * (v : ℂ))‖ =
        c.re⁻¹ ^ n * ((c.re * v) ^ n * Real.exp (-(c.re * v))) := by
    intro v hv
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hv, Complex.norm_exp]
    have hre : (-c * (v : ℂ)).re = -(c.re * v) := by simp
    rw [hre, mul_pow]
    have hcne : c.re ≠ 0 := hc.ne'
    have hinv : c.re⁻¹ ^ n * c.re ^ n = 1 := by rw [← mul_pow, inv_mul_cancel₀ hcne, one_pow]
    calc
      v ^ n * Real.exp (-(c.re * v))
          = (c.re⁻¹ ^ n * c.re ^ n) * (v ^ n * Real.exp (-(c.re * v))) := by rw [hinv, one_mul]
      _ = c.re⁻¹ ^ n * (c.re ^ n * v ^ n * Real.exp (-(c.re * v))) := by ring
  have hlim : Tendsto (fun v : ℝ ↦ c.re⁻¹ ^ n * ((c.re * v) ^ n * Real.exp (-(c.re * v))))
      atTop (𝓝 (c.re⁻¹ ^ n * 0)) :=
    tendsto_const_nhds.mul
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp (tendsto_id.const_mul_atTop hc))
  rw [mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
  exact (hnorm v hv).symm

private lemma integrableOn_pow_mul_exp_neg_Ioi {c : ℂ} (hc : 0 < c.re) (n : ℕ) :
    IntegrableOn (fun v : ℝ ↦ (v : ℂ) ^ n * Complex.exp (-c * (v : ℂ))) (Ioi 0) volume := by
  have hcont : Continuous (fun v : ℝ ↦ (v : ℂ) ^ n * Complex.exp (-c * (v : ℂ))) := by fun_prop
  set a : ℝ := c.re / 2; have ha : 0 < a := half_pos hc
  refine ((integrableOn_exp_mul_Ioi (by linarith : -a < 0) 0).const_mul
    ((n.factorial : ℝ) / a ^ n)).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hv), Complex.norm_exp,
    show (-c * (v : ℂ)).re = -c.re * v by simp]
  have hpos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hmul : a ^ n * v ^ n ≤ Real.exp (a * v) * (n.factorial : ℝ) := by
    rw [← mul_pow]
    exact (div_le_iff₀ hpos).mp (Real.pow_div_factorial_le_exp (a * v) (mul_nonneg ha.le hv.le) n)
  have han : (0 : ℝ) < a ^ n := pow_pos ha n
  have hv_le : v ^ n ≤ ((n.factorial : ℝ) / a ^ n) * Real.exp (a * v) := by
    calc v ^ n = (a ^ n * v ^ n) / a ^ n := by field_simp [han.ne']
      _ ≤ (Real.exp (a * v) * (n.factorial : ℝ)) / a ^ n := by gcongr
      _ = ((n.factorial : ℝ) / a ^ n) * Real.exp (a * v) := by ring
  calc v ^ n * Real.exp (-c.re * v)
      ≤ (((n.factorial : ℝ) / a ^ n) * Real.exp (a * v)) * Real.exp (-c.re * v) := by gcongr
    _ = ((n.factorial : ℝ) / a ^ n) * Real.exp (-a * v) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; simp only [a]; ring

private lemma integral_Ioi_exp_neg_mul {c : ℂ} (hc : 0 < c.re) :
    ∫ v in Ioi (0 : ℝ), Complex.exp (-c * (v : ℂ)) = c⁻¹ := by
  have hc0 : c ≠ 0 := by intro h; simp [h] at hc
  let F : ℝ → ℂ := fun v ↦ -c⁻¹ * Complex.exp (-c * (v : ℂ))
  have hderiv : ∀ v ∈ Ioi (0 : ℝ), HasDerivAt F (Complex.exp (-c * (v : ℂ))) v := fun v _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -c * (x : ℂ)) (-c) v := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul (-c)
    convert h1.cexp.const_mul (-c⁻¹) using 1; field_simp [hc0]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (Continuous.continuousWithinAt (by fun_prop)) hderiv
    (by simpa using integrableOn_pow_mul_exp_neg_Ioi hc 0)
    (by simpa [F] using (tendsto_pow_mul_exp_neg_complex hc 0).const_mul (-c⁻¹))]
  simp [F]

private lemma integral_Ioi_mul_exp_neg_mul {c : ℂ} (hc : 0 < c.re) :
    ∫ v in Ioi (0 : ℝ), (v : ℂ) * Complex.exp (-c * (v : ℂ)) = 1 / c ^ 2 := by
  have hc0 : c ≠ 0 := by intro h; simp [h] at hc
  let F : ℝ → ℂ := fun v ↦ -((v : ℂ) / c + 1 / c ^ 2) * Complex.exp (-c * (v : ℂ))
  have hderiv : ∀ v ∈ Ioi (0 : ℝ), HasDerivAt F ((v : ℂ) * Complex.exp (-c * (v : ℂ))) v := by
    intro v _
    have hx : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 v := Complex.ofRealCLM.hasDerivAt
    have hlin : HasDerivAt (fun x : ℝ ↦ -((x : ℂ) / c + 1 / c ^ 2)) (-(1 / c)) v :=
      ((hx.div_const c).add_const (1 / c ^ 2)).neg
    have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (-c * (x : ℂ)))
        (Complex.exp (-c * (v : ℂ)) * (-c)) v :=
      (by simpa using hx.const_mul (-c) : HasDerivAt (fun x : ℝ ↦ -c * (x : ℂ)) (-c) v).cexp
    convert hlin.mul hexp using 1
    field_simp [hc0]; ring
  have hint : IntegrableOn (fun v : ℝ ↦ (v : ℂ) * Complex.exp (-c * (v : ℂ))) (Ioi 0) volume := by
    simpa using integrableOn_pow_mul_exp_neg_Ioi hc 1
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h1 := (tendsto_pow_mul_exp_neg_complex hc 1).const_mul (-(1 / c))
    have h0 := (tendsto_pow_mul_exp_neg_complex hc 0).const_mul (-(1 / c ^ 2))
    have hsum : Tendsto (fun v : ℝ ↦ -(1 / c) * ((v : ℂ) ^ 1 * Complex.exp (-c * (v : ℂ))) +
        -(1 / c ^ 2) * ((v : ℂ) ^ 0 * Complex.exp (-c * (v : ℂ)))) atTop (𝓝 0) := by
      simpa using h1.add h0
    refine hsum.congr (fun v ↦ ?_)
    simp only [F, pow_one, pow_zero, one_mul]; ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (Continuous.continuousWithinAt (by fun_prop))
    hderiv hint hlim]
  simp [F]

private lemma integral_Ioi_half_sq_mul_exp_neg_mul {c : ℂ} (hc : 0 < c.re) :
    ∫ v in Ioi (0 : ℝ), ((v : ℂ) ^ 2 / 2) * Complex.exp (-c * (v : ℂ)) = 1 / c ^ 3 := by
  have hc0 : c ≠ 0 := by intro h; simp [h] at hc
  let F : ℝ → ℂ := fun v ↦
    -((v : ℂ) ^ 2 / (2 * c) + (v : ℂ) / c ^ 2 + 1 / c ^ 3) * Complex.exp (-c * (v : ℂ))
  have hderiv : ∀ v ∈ Ioi (0 : ℝ),
      HasDerivAt F (((v : ℂ) ^ 2 / 2) * Complex.exp (-c * (v : ℂ))) v := by
    intro v _
    have hx : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 v := Complex.ofRealCLM.hasDerivAt
    have hx2 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ 2) (2 * (v : ℂ)) v := by
      convert hx.mul hx using 1
      · ext x; change (x : ℂ) ^ 2 = (x : ℂ) * (x : ℂ); ring
      · ring
    have hpoly : HasDerivAt
        (fun x : ℝ ↦ -((x : ℂ) ^ 2 / (2 * c) + (x : ℂ) / c ^ 2 + 1 / c ^ 3))
        (-(2 * (v : ℂ) / (2 * c) + 1 / c ^ 2)) v :=
      (((hx2.div_const (2 * c)).add (hx.div_const (c ^ 2))).add_const (1 / c ^ 3)).neg
    have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (-c * (x : ℂ)))
        (Complex.exp (-c * (v : ℂ)) * (-c)) v :=
      (by simpa using hx.const_mul (-c) : HasDerivAt (fun x : ℝ ↦ -c * (x : ℂ)) (-c) v).cexp
    convert hpoly.mul hexp using 1
    field_simp [hc0]; ring
  have hint : IntegrableOn (fun v : ℝ ↦ ((v : ℂ) ^ 2 / 2) * Complex.exp (-c * (v : ℂ)))
      (Ioi 0) volume := by
    have h : IntegrableOn (fun v : ℝ ↦ (2 : ℂ)⁻¹ * ((v : ℂ) ^ 2 * Complex.exp (-c * (v : ℂ))))
        (Ioi 0) volume := (integrableOn_pow_mul_exp_neg_Ioi hc 2).const_mul ((2 : ℂ)⁻¹)
    exact IntegrableOn.congr_fun h (fun v _ ↦ by ring) measurableSet_Ioi
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h2 := (tendsto_pow_mul_exp_neg_complex hc 2).const_mul (-(1 / (2 * c)))
    have h1 := (tendsto_pow_mul_exp_neg_complex hc 1).const_mul (-(1 / c ^ 2))
    have h0 := (tendsto_pow_mul_exp_neg_complex hc 0).const_mul (-(1 / c ^ 3))
    have hsum : Tendsto (fun v : ℝ ↦
        -(1 / (2 * c)) * ((v : ℂ) ^ 2 * Complex.exp (-c * (v : ℂ))) +
        (-(1 / c ^ 2) * ((v : ℂ) ^ 1 * Complex.exp (-c * (v : ℂ))) +
          -(1 / c ^ 3) * ((v : ℂ) ^ 0 * Complex.exp (-c * (v : ℂ))))) atTop (𝓝 0) := by
      simpa using h2.add (h1.add h0)
    refine hsum.congr (fun v ↦ ?_)
    simp only [F, pow_one, pow_zero, one_mul]; ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (Continuous.continuousWithinAt (by fun_prop))
    hderiv hint hlim]
  simp [F]

private lemma fourier_inversion_halfline {g₀ F : ℝ → ℂ} (hg₀_cont : Continuous g₀)
    (hg₀_zero : g₀ 0 = 0) (hg₀_int : IntegrableOn g₀ (Ioi 0) volume)
    (hF_int : Integrable F volume)
    (hF_eq : ∀ t : ℝ, ∫ v in Ioi (0 : ℝ), Complex.exp (-(t : ℂ) * I * (v : ℂ)) * g₀ v = F t)
    {u : ℝ} (hu : 0 < u) :
    (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, (u : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) * F t =
      if 0 ≤ Real.log u then (u : ℂ) * g₀ (Real.log u) else 0 := by
  let g : ℝ → ℂ := fun v ↦ if 0 ≤ v then g₀ v else 0
  have hg_cont : Continuous g := by
    refine Continuous.if_le hg₀_cont continuous_const continuous_const continuous_id ?_
    intro v hv; rw [← hv, hg₀_zero]
  have hg_zero : ∀ v ≤ 0, g v = 0 := by
    intro v hv
    by_cases hv0 : v = 0
    · simp [g, hv0, hg₀_zero]
    · simp [g, not_le.mpr (lt_of_le_of_ne hv hv0)]
  have hg_int : Integrable g volume := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    exact ⟨IntegrableOn.congr_fun integrableOn_zero (fun v hv ↦ (hg_zero v hv).symm)
        measurableSet_Iic,
      IntegrableOn.congr_fun hg₀_int (fun v hv ↦ by simp [g, le_of_lt hv]) measurableSet_Ioi⟩
  have hfourier : ∀ w : ℝ, FourierTransform.fourier g w = F (2 * Real.pi * w) := by
    intro w
    have hsmul_int : Integrable (fun v : ℝ ↦ Real.fourierChar (-(v * w)) • g v) volume := by
      have hcont_c : Continuous (fun v : ℝ ↦ Real.fourierChar (-(v * w)) • g v) := by fun_prop
      refine hg_int.norm.mono' hcont_c.aestronglyMeasurable (Filter.Eventually.of_forall fun v ↦ ?_)
      rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
    rw [Real.fourier_real_eq, ← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hsmul_int.integrableOn hsmul_int.integrableOn]
    have hzero : ∫ v in Iic (0 : ℝ), Real.fourierChar (-(v * w)) • g v = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero (fun v hv ↦ by simp [hg_zero v hv])
    rw [hzero, zero_add, ← hF_eq (2 * Real.pi * w)]
    refine setIntegral_congr_fun measurableSet_Ioi (fun v hv ↦ ?_)
    have hv0 : 0 ≤ v := le_of_lt hv
    simp only [g, hv0, ↓reduceIte, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
    congr 1; push_cast; ring
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hF_fourier_int : Integrable (FourierTransform.fourier g) volume :=
    (hF_int.comp_mul_left' h2pi_ne).congr (Filter.Eventually.of_forall fun w ↦ (hfourier w).symm)
  have hinv := congr_fun (hg_cont.fourierInv_fourier_eq hg_int hF_fourier_int) (Real.log u)
  rw [Real.fourierInv_eq] at hinv
  have hstep :
      (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, Complex.exp ((t : ℂ) * I * (Real.log u : ℂ)) * F t =
        g (Real.log u) := by
    rw [← hinv]
    have hcomp := MeasureTheory.Measure.integral_comp_mul_left
      (fun t : ℝ ↦ Complex.exp ((t : ℂ) * I * (Real.log u : ℂ)) * F t) (2 * Real.pi)
    rw [abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * Real.pi))] at hcomp
    have hsmul :
        (2 * Real.pi)⁻¹ • ∫ t : ℝ, Complex.exp ((t : ℂ) * I * (Real.log u : ℂ)) * F t =
          (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, Complex.exp ((t : ℂ) * I * (Real.log u : ℂ)) * F t := by
      rw [Complex.real_smul]; push_cast; rfl
    rw [← hsmul, ← hcomp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [hfourier w, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    congr 1; push_cast; ring
  have hcpow : ∀ t : ℝ, (u : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) =
      (u : ℂ) * Complex.exp ((t : ℂ) * I * (Real.log u : ℂ)) := by
    intro t
    have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    rw [Complex.cpow_def_of_ne_zero huC, ← Complex.ofReal_log hu.le, mul_add, mul_one,
      Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hu]
    congr 1; ring
  calc
    (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, (u : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) * F t
        = (2 * (Real.pi : ℂ))⁻¹ *
            ∫ t : ℝ, (u : ℂ) * (Complex.exp ((t : ℂ) * I * (Real.log u : ℂ)) * F t) := by
          congr 1
          refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
          dsimp only; rw [hcpow t, mul_assoc]
    _ = (u : ℂ) * ((2 * (Real.pi : ℂ))⁻¹ *
          ∫ t : ℝ, Complex.exp ((t : ℂ) * I * (Real.log u : ℂ)) * F t) := by
          rw [integral_const_mul]; ring
    _ = (u : ℂ) * g (Real.log u) := by rw [hstep]
    _ = if 0 ≤ Real.log u then (u : ℂ) * g₀ (Real.log u) else 0 := by
          dsimp only [g]; split_ifs <;> ring

/-- Vertical-line Perron--Mellin inversion for $s^{-2}$ along $\mathrm{Re}\,s = 1$:
$(2 \pi)^{-1} \int_{-\infty}^\infty u^{1 + i t} / (1 + i t)^2\,dt = \log^+ u$. -/
theorem perron_inv_sq_eq_posLog {u : ℝ} (hu : 0 < u) :
    (2 * (Real.pi : ℂ))⁻¹ *
      ∫ t : ℝ, (u : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) /
        ((1 : ℂ) + (t : ℂ) * Complex.I) ^ 2 = (Real.posLog u : ℂ) := by
  let g₀ : ℝ → ℂ := fun v ↦ (v : ℂ) * Complex.exp (-(v : ℂ))
  let F : ℝ → ℂ := fun t ↦ 1 / ((1 : ℂ) + (t : ℂ) * I) ^ 2
  have hg₀_int : IntegrableOn g₀ (Ioi 0) volume := by
    simpa [g₀] using integrableOn_pow_mul_exp_neg_Ioi (c := (1 : ℂ)) (by simp) 1
  have hF_int : Integrable F volume := by
    have hcont : Continuous F :=
      continuous_const.div (by fun_prop) (fun t ↦ pow_ne_zero 2 (one_add_mul_I_ne_zero t))
    refine integrable_inv_one_add_sq.mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only [F]; rw [norm_div, norm_one, norm_one_add_mul_I_sq, one_div]
  have hF_eq : ∀ t : ℝ, ∫ v in Ioi (0 : ℝ), Complex.exp (-(t : ℂ) * I * (v : ℂ)) * g₀ v = F t := by
    intro t
    rw [show (∫ v in Ioi (0 : ℝ), Complex.exp (-(t : ℂ) * I * (v : ℂ)) * g₀ v) =
          ∫ v in Ioi (0 : ℝ), (v : ℂ) * Complex.exp (-((1 : ℂ) + (t : ℂ) * I) * (v : ℂ)) from
      setIntegral_congr_fun measurableSet_Ioi (fun v _ ↦ by
        simp only [g₀]; rw [← mul_assoc, mul_comm (Complex.exp _) (v : ℂ), mul_assoc,
          ← Complex.exp_add]; congr 2; ring)]
    exact integral_Ioi_mul_exp_neg_mul (c := (1 : ℂ) + (t : ℂ) * I) (by simp)
  have hmain := fourier_inversion_halfline (by fun_prop) (by simp [g₀]) hg₀_int hF_int hF_eq hu
  rw [show (∫ t : ℝ, (u : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) / ((1 : ℂ) + (t : ℂ) * I) ^ 2) =
      ∫ t : ℝ, (u : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) * F t from
    integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by simp [F, div_eq_mul_inv]), hmain]
  by_cases hu1 : 1 ≤ u
  · have hlog : 0 ≤ Real.log u := Real.log_nonneg hu1
    have hpos : Real.posLog u = Real.log u :=
      Real.posLog_eq_log (by rw [abs_of_pos hu]; exact hu1)
    rw [hpos, ite_eq_left_iff.mpr (fun h ↦ (h hlog).elim)]
    simp only [g₀, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hu]
    have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    push_cast; field_simp [huC]
  · push Not at hu1
    have hpos : Real.posLog u = 0 :=
      (Real.posLog_eq_zero_iff u).mpr (by rw [abs_of_pos hu]; exact hu1.le)
    rw [hpos, ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr (Real.log_neg hu hu1) h).elim)]
    simp

/-- Vertical-line Perron--Mellin inversion for $s^{-3}$ along $\mathrm{Re}\,s = 1$:
$(2 \pi)^{-1} \int_{-\infty}^\infty u^{1 + i t} / (1 + i t)^3\,dt = \frac{1}{2} \log^2 u$
for $u \ge 1$. -/
theorem perron_inv_cube_eq_half_sq_log {u : ℝ} (hu : 1 ≤ u) :
    (2 * (Real.pi : ℂ))⁻¹ *
      ∫ t : ℝ, (u : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) /
        ((1 : ℂ) + (t : ℂ) * Complex.I) ^ 3 = (((Real.log u) ^ 2 / 2 : ℝ) : ℂ) := by
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  let g₀ : ℝ → ℂ := fun v ↦ ((v : ℂ) ^ 2 / 2) * Complex.exp (-(v : ℂ))
  let F : ℝ → ℂ := fun t ↦ 1 / ((1 : ℂ) + (t : ℂ) * I) ^ 3
  have hg₀_int : IntegrableOn g₀ (Ioi 0) volume := by
    have h2 : IntegrableOn
        (fun v : ℝ ↦ (2 : ℂ)⁻¹ * ((v : ℂ) ^ 2 * Complex.exp (-(1 : ℂ) * (v : ℂ))))
        (Ioi 0) volume :=
      (integrableOn_pow_mul_exp_neg_Ioi (c := (1 : ℂ)) (by simp) 2).const_mul ((2 : ℂ)⁻¹)
    exact IntegrableOn.congr_fun h2 (fun v _ ↦ by simp only [g₀, neg_mul, one_mul]; ring)
      measurableSet_Ioi
  have hF_int : Integrable F volume := by
    have hcont : Continuous F :=
      continuous_const.div (by fun_prop) (fun t ↦ pow_ne_zero 3 (one_add_mul_I_ne_zero t))
    refine integrable_inv_one_add_sq.mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only [F]; rw [norm_div, norm_one, norm_pow, norm_one_add_mul_I, one_div]
    have h1 : 1 ≤ Real.sqrt (1 + t ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
    have h2 : 1 + t ^ 2 ≤ Real.sqrt (1 + t ^ 2) ^ 3 := by
      have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
      calc
        1 + t ^ 2 = Real.sqrt (1 + t ^ 2) ^ 2 * 1 := by rw [hsq, mul_one]
        _ ≤ Real.sqrt (1 + t ^ 2) ^ 2 * Real.sqrt (1 + t ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = Real.sqrt (1 + t ^ 2) ^ 3 := by ring
    exact inv_anti₀ (by positivity) h2
  have hF_eq : ∀ t : ℝ, ∫ v in Ioi (0 : ℝ), Complex.exp (-(t : ℂ) * I * (v : ℂ)) * g₀ v = F t := by
    intro t
    rw [show (∫ v in Ioi (0 : ℝ), Complex.exp (-(t : ℂ) * I * (v : ℂ)) * g₀ v) =
          ∫ v in Ioi (0 : ℝ),
            ((v : ℂ) ^ 2 / 2) * Complex.exp (-((1 : ℂ) + (t : ℂ) * I) * (v : ℂ)) from
      setIntegral_congr_fun measurableSet_Ioi (fun v _ ↦ by
        simp only [g₀]; rw [← mul_assoc, mul_comm (Complex.exp _) ((v : ℂ) ^ 2 / 2), mul_assoc,
          ← Complex.exp_add]; congr 2; ring)]
    exact integral_Ioi_half_sq_mul_exp_neg_mul (c := (1 : ℂ) + (t : ℂ) * I) (by simp)
  have hmain := fourier_inversion_halfline (by fun_prop) (by simp [g₀]) hg₀_int hF_int hF_eq hu0
  rw [show (∫ t : ℝ, (u : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) / ((1 : ℂ) + (t : ℂ) * I) ^ 3) =
      ∫ t : ℝ, (u : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) * F t from
    integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by simp [F, div_eq_mul_inv]),
    hmain, ite_eq_left_iff.mpr (fun h ↦ (h (Real.log_nonneg hu)).elim)]
  simp only [g₀, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hu0]
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
  push_cast; field_simp [huC]

/-- Vertical-line Perron--Mellin inversion for $s^{-2}(s - \alpha)^{-1}$ along
$\mathrm{Re}\,s = 1$: for $u \ge 1$ and $\alpha \ne 0$ with $\mathrm{Re}\,\alpha < 1$,
$(2 \pi)^{-1} \int_{-\infty}^\infty u^{1 + i t} / ((1 + i t)^2 (1 + i t - \alpha))\,dt
= (u^\alpha - 1 - \alpha \log u) / \alpha^2$. -/
theorem perron_inv_sq_sub_eq {u : ℝ} (hu : 1 ≤ u) {α : ℂ} (hre : α.re < 1) (hα : α ≠ 0) :
    (2 * (Real.pi : ℂ))⁻¹ *
      ∫ t : ℝ, (u : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) /
        (((1 : ℂ) + (t : ℂ) * Complex.I) ^ 2 * ((1 : ℂ) + (t : ℂ) * Complex.I - α)) =
      ((u : ℂ) ^ α - 1 - α * (Real.log u : ℂ)) / α ^ 2 := by
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have h1α : 0 < (1 - α).re := by simp; linarith
  let g₀ : ℝ → ℂ := fun v ↦
    Complex.exp (-(v : ℂ)) * (Complex.exp (α * (v : ℂ)) - 1 - α * (v : ℂ)) / α ^ 2
  let F : ℝ → ℂ := fun t ↦
    1 / (((1 : ℂ) + (t : ℂ) * I) ^ 2 * ((1 : ℂ) + (t : ℂ) * I - α))
  have hg₀_int : IntegrableOn g₀ (Ioi 0) volume := by
    have ha : IntegrableOn (fun v : ℝ ↦ Complex.exp (-(1 - α) * (v : ℂ))) (Ioi 0) volume := by
      simpa using integrableOn_pow_mul_exp_neg_Ioi h1α 0
    have hb : IntegrableOn (fun v : ℝ ↦ Complex.exp (-(1 : ℂ) * (v : ℂ))) (Ioi 0) volume := by
      simpa using integrableOn_pow_mul_exp_neg_Ioi (c := (1 : ℂ)) (by simp) 0
    have hc : IntegrableOn (fun v : ℝ ↦ α * ((v : ℂ) * Complex.exp (-(1 : ℂ) * (v : ℂ))))
        (Ioi 0) volume :=
      (by simpa using integrableOn_pow_mul_exp_neg_Ioi (c := (1 : ℂ)) (by simp) 1 :
        IntegrableOn (fun v : ℝ ↦ (v : ℂ) * Complex.exp (-(1 : ℂ) * (v : ℂ))) (Ioi 0) volume)
        |>.const_mul α
    have hcomb : IntegrableOn
        (fun v : ℝ ↦
          (Complex.exp (-(1 - α) * (v : ℂ)) - Complex.exp (-(1 : ℂ) * (v : ℂ)) -
            α * ((v : ℂ) * Complex.exp (-(1 : ℂ) * (v : ℂ)))) / α ^ 2)
        (Ioi 0) volume := ((ha.sub hb).sub hc).div_const (α ^ 2)
    refine IntegrableOn.congr_fun hcomb (fun v _ ↦ ?_) measurableSet_Ioi
    simp only [g₀, neg_mul, one_mul]
    have hexp : Complex.exp (-(v : ℂ)) * Complex.exp (α * (v : ℂ)) =
        Complex.exp (-((1 - α) * (v : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [mul_sub, mul_sub, mul_one, hexp]; ring
  have hsub_ne : ∀ t : ℝ, (1 : ℂ) + (t : ℂ) * I - α ≠ 0 := by
    intro t h; have := congr_arg Complex.re h; simp at this; linarith
  have hsub_norm : ∀ t : ℝ, 1 - α.re ≤ ‖(1 : ℂ) + (t : ℂ) * I - α‖ := by
    intro t
    calc 1 - α.re = ((1 : ℂ) + (t : ℂ) * I - α).re := by simp
      _ ≤ ‖(1 : ℂ) + (t : ℂ) * I - α‖ := Complex.re_le_norm _
  have hF_int : Integrable F volume := by
    have hcont : Continuous F :=
      continuous_const.div (by fun_prop)
        (fun t ↦ mul_ne_zero (pow_ne_zero 2 (one_add_mul_I_ne_zero t)) (hsub_ne t))
    refine (integrable_inv_one_add_sq.const_mul (1 - α.re)⁻¹).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only [F]
    rw [norm_div, norm_one, norm_mul, norm_one_add_mul_I_sq, one_div, mul_inv,
      mul_comm ((1 + t ^ 2)⁻¹)]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) (hsub_norm t)) (by positivity)
  have hF_eq : ∀ t : ℝ, ∫ v in Ioi (0 : ℝ), Complex.exp (-(t : ℂ) * I * (v : ℂ)) * g₀ v = F t := by
    intro t
    let s : ℂ := (1 : ℂ) + (t : ℂ) * I
    have hs_re : 0 < s.re := by simp [s]
    have hsα_re : 0 < (s - α).re := by simp [s]; linarith
    have hi1 : IntegrableOn (fun v : ℝ ↦ Complex.exp (-(s - α) * (v : ℂ))) (Ioi 0) volume := by
      simpa using integrableOn_pow_mul_exp_neg_Ioi hsα_re 0
    have hi2 : IntegrableOn (fun v : ℝ ↦ Complex.exp (-s * (v : ℂ))) (Ioi 0) volume := by
      simpa using integrableOn_pow_mul_exp_neg_Ioi hs_re 0
    have hi12 : IntegrableOn (fun v : ℝ ↦ Complex.exp (-(s - α) * (v : ℂ)) -
        Complex.exp (-s * (v : ℂ))) (Ioi 0) volume := hi1.sub hi2
    have hi3 : IntegrableOn (fun v : ℝ ↦ α * ((v : ℂ) * Complex.exp (-s * (v : ℂ))))
        (Ioi 0) volume :=
      (by simpa using integrableOn_pow_mul_exp_neg_Ioi hs_re 1 :
        IntegrableOn (fun v : ℝ ↦ (v : ℂ) * Complex.exp (-s * (v : ℂ))) (Ioi 0) volume)
        |>.const_mul α
    have hcongr :
        ∫ v in Ioi (0 : ℝ), Complex.exp (-(t : ℂ) * I * (v : ℂ)) * g₀ v =
          (∫ v in Ioi (0 : ℝ),
            ((Complex.exp (-(s - α) * (v : ℂ)) - Complex.exp (-s * (v : ℂ))) -
              α * ((v : ℂ) * Complex.exp (-s * (v : ℂ))))) / α ^ 2 := by
      rw [← integral_div]
      refine setIntegral_congr_fun measurableSet_Ioi (fun v _ ↦ ?_)
      simp only [g₀]; rw [mul_div_assoc']; congr 1
      have he1 :
          Complex.exp (-(t : ℂ) * I * (v : ℂ)) *
            (Complex.exp (-(v : ℂ)) * Complex.exp (α * (v : ℂ))) =
            Complex.exp (-(s - α) * (v : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; simp only [s]; ring
      have he2 :
          Complex.exp (-(t : ℂ) * I * (v : ℂ)) * Complex.exp (-(v : ℂ)) =
            Complex.exp (-s * (v : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; simp only [s]; ring
      calc
        Complex.exp (-(t : ℂ) * I * (v : ℂ)) *
            (Complex.exp (-(v : ℂ)) * (Complex.exp (α * (v : ℂ)) - 1 - α * (v : ℂ)))
            = Complex.exp (-(t : ℂ) * I * (v : ℂ)) *
                (Complex.exp (-(v : ℂ)) * Complex.exp (α * (v : ℂ))) -
              Complex.exp (-(t : ℂ) * I * (v : ℂ)) * Complex.exp (-(v : ℂ)) -
              α * ((v : ℂ) * (Complex.exp (-(t : ℂ) * I * (v : ℂ)) * Complex.exp (-(v : ℂ)))) := by
                ring
        _ = (Complex.exp (-(s - α) * (v : ℂ)) - Complex.exp (-s * (v : ℂ))) -
              α * ((v : ℂ) * Complex.exp (-s * (v : ℂ))) := by rw [he1, he2]
    rw [hcongr, integral_sub hi12 hi3, integral_sub hi1 hi2, integral_const_mul,
      integral_Ioi_exp_neg_mul hsα_re, integral_Ioi_exp_neg_mul hs_re,
      integral_Ioi_mul_exp_neg_mul hs_re]
    have hs0 : s ≠ 0 := one_add_mul_I_ne_zero t
    have hsα0 : s - α ≠ 0 := hsub_ne t
    change ((s - α)⁻¹ - s⁻¹ - α * (1 / s ^ 2)) / α ^ 2 = 1 / (s ^ 2 * (s - α))
    field_simp [hα, hs0, hsα0]; ring
  have hmain := fourier_inversion_halfline (by fun_prop) (by simp [g₀]) hg₀_int hF_int hF_eq hu0
  rw [show (∫ t : ℝ, (u : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) /
      (((1 : ℂ) + (t : ℂ) * I) ^ 2 * ((1 : ℂ) + (t : ℂ) * I - α))) =
      ∫ t : ℝ, (u : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) * F t from
    integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by simp [F, div_eq_mul_inv]),
    hmain, ite_eq_left_iff.mpr (fun h ↦ (h (Real.log_nonneg hu)).elim)]
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
  simp only [g₀, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hu0]
  have hpow : Complex.exp (α * (Real.log u : ℂ)) = (u : ℂ) ^ α := by
    rw [Complex.cpow_def_of_ne_zero huC, ← Complex.ofReal_log hu0.le, mul_comm]
  rw [hpow]; push_cast; field_simp [huC, hα]

/-! ### 2. Gauss--Hadamard Partial-Fraction Expansion -/

private lemma digamma_sub_log_tendsto {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun n : ℕ ↦ Complex.digamma (z + (n : ℂ)) - Complex.log (z + (n : ℂ)))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ ↦ (1 + 4 / (1 - Real.cos (Real.pi / 2)) ^ 2) / (n : ℝ))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hre : 0 < (z + (n : ℂ)).re := by simp only [add_re, natCast_re]; positivity
  have harg : |(z + (n : ℂ)).arg| ≤ Real.pi - Real.pi / 2 := by
    linarith [Complex.abs_arg_le_pi_div_two_iff.mpr hre.le]
  have hb := Complex.norm_digamma_sub_log_le_of_abs_arg_le (δ := Real.pi / 2)
    (by positivity) (by linarith [Real.pi_pos]) harg
  have hnorm : (n : ℝ) ≤ ‖z + (n : ℂ)‖ := by
    calc (n : ℝ) ≤ z.re + (n : ℝ) := by linarith
      _ = (z + (n : ℂ)).re := by simp
      _ ≤ ‖z + (n : ℂ)‖ := Complex.re_le_norm _
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  exact hb.trans (div_le_div_of_nonneg_left (by positivity) hnpos hnorm)

private lemma log_add_nat_sub_log_nat_add_one_tendsto {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun n : ℕ ↦ Complex.log (z + (n : ℂ)) - Complex.log ((n : ℂ) + 1)) atTop (𝓝 0) := by
  have hratio : Tendsto (fun n : ℕ ↦ (z + (n : ℂ)) / ((n : ℂ) + 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℂ) + (z - 1) / ((n : ℂ) + 1)) atTop (𝓝 (1 + 0)) := by
      refine tendsto_const_nhds.add ?_
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlim : Tendsto (fun n : ℕ ↦ ‖z - 1‖ / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine hlim.congr (fun n ↦ ?_)
      rw [norm_div]
      congr 1
      have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [add_zero] at h1
    refine h1.congr (fun n ↦ ?_)
    have hn : (n : ℂ) + 1 ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp at this; linarith
    field_simp [hn]; ring
  have hcont_log : ContinuousAt Complex.log 1 :=
    (Complex.hasDerivAt_log (by simp [Complex.mem_slitPlane_iff])).continuousAt
  have hclog : Tendsto (fun n : ℕ ↦ Complex.log ((z + (n : ℂ)) / ((n : ℂ) + 1)))
      atTop (𝓝 (Complex.log 1)) := hcont_log.tendsto.comp hratio
  rw [Complex.log_one] at hclog
  refine hclog.congr (fun n ↦ ?_)
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn_eq : (((n : ℝ) + 1 : ℝ) : ℂ) = (n : ℂ) + 1 := by push_cast; rfl
  have hnC : (n : ℂ) + 1 ≠ 0 := by
    rw [← hn_eq]; exact Complex.ofReal_ne_zero.mpr hn_pos.ne'
  have hzn_ne : z + (n : ℂ) ≠ 0 := by
    intro h; have := congr_arg Complex.re h; simp at this; linarith
  have hdiv_ne : (z + (n : ℂ)) / ((n : ℂ) + 1) ≠ 0 := div_ne_zero hzn_ne hnC
  have hlog_eq := Complex.log_ofReal_mul hn_pos hdiv_ne
  rw [hn_eq, mul_div_cancel₀ _ hnC] at hlog_eq
  have hlog_n : Complex.log ((n : ℂ) + 1) = (Real.log ((n : ℝ) + 1) : ℂ) := by
    rw [← hn_eq, Complex.ofReal_log hn_pos.le]
  rw [hlog_eq, hlog_n]; ring

private lemma summable_digamma_tail (w : ℂ) (hw : 0 < w.re) :
    Summable (fun k : ℕ ↦ ((2 * (k + 1) + 2 : ℂ)⁻¹ - (w + (2 * (k + 1) : ℂ))⁻¹)) := by
  have hp : Summable (fun k : ℕ ↦ ((k : ℝ) ^ (2 : ℕ))⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  have hshift : Summable (fun k : ℕ ↦ ‖w - 2‖ / ((k : ℝ) + 1) ^ 2) := by
    have h1 : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) := (summable_nat_add_iff 1).mpr hp
    simpa [div_eq_mul_inv] using h1.mul_left ‖w - 2‖
  refine Summable.of_norm_bounded hshift (fun k ↦ ?_)
  have h1 : (2 * (k + 1) + 2 : ℂ) ≠ 0 := by
    intro h; have := congr_arg Complex.re h; simp at this; linarith
  have h2 : w + (2 * (k + 1) : ℂ) ≠ 0 := by
    intro h; have := congr_arg Complex.re h; simp at this; linarith
  have heq : (2 * (k + 1) + 2 : ℂ)⁻¹ - (w + (2 * (k + 1) : ℂ))⁻¹ =
      (w - 2) / ((2 * (k + 1) + 2 : ℂ) * (w + (2 * (k + 1) : ℂ))) := by
    rw [inv_sub_inv h1 h2]; ring
  rw [heq, norm_div, norm_mul]
  have hn1 : (k : ℝ) + 1 ≤ ‖(2 * (k + 1) + 2 : ℂ)‖ := by
    calc (k : ℝ) + 1 ≤ 2 * ((k : ℝ) + 1) + 2 := by linarith
      _ = (2 * ((k : ℂ) + 1) + 2).re := by simp
      _ ≤ ‖(2 * (k + 1) + 2 : ℂ)‖ := Complex.re_le_norm _
  have hn2 : (k : ℝ) + 1 ≤ ‖w + (2 * (k + 1) : ℂ)‖ := by
    calc (k : ℝ) + 1 ≤ w.re + 2 * ((k : ℝ) + 1) := by linarith
      _ = (w + (2 * (k + 1) : ℂ)).re := by simp
      _ ≤ ‖w + (2 * (k + 1) : ℂ)‖ := Complex.re_le_norm _
  have hmul : ((k : ℝ) + 1) ^ 2 ≤ ‖(2 * (k + 1) + 2 : ℂ)‖ * ‖w + (2 * (k + 1) : ℂ)‖ := by
    rw [sq]; exact mul_le_mul hn1 hn2 (by positivity) (by positivity)
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hmul

private lemma digamma_eq_neg_gamma_add_tsum {z : ℂ} (hz : 0 < z.re) :
    Complex.digamma z = -(Real.eulerMascheroniConstant : ℂ) +
      ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (z + (m : ℂ))⁻¹) := by
  have hz_ne : ∀ m : ℕ, z ≠ -(m : ℂ) := by
    intro m h; have := congr_arg Complex.re h; simp at this; linarith
  have hpart : ∀ n : ℕ,
      (∑ m ∈ Finset.range n, (((m : ℂ) + 1)⁻¹ - (z + (m : ℂ))⁻¹)) =
        (Complex.digamma z + (Real.eulerMascheroniConstant : ℂ)) -
          (Complex.digamma (z + (n : ℂ)) - Complex.digamma ((n : ℂ) + 1)) := by
    intro n
    have h1 := Complex.digamma_apply_add_nat hz_ne n
    have h2 := Complex.digamma_nat_add_one n
    have hharm : ((harmonic n : ℚ) : ℂ) = ∑ m ∈ Finset.range n, ((m : ℂ) + 1)⁻¹ := by
      simp [harmonic]
    rw [Finset.sum_sub_distrib, ← hharm]
    linear_combination h1 - h2
  have hdiff_lim : Tendsto
      (fun n : ℕ ↦ Complex.digamma (z + (n : ℂ)) - Complex.digamma ((n : ℂ) + 1))
      atTop (𝓝 0) := by
    have hcomb := ((digamma_sub_log_tendsto hz).sub
      (digamma_sub_log_tendsto (z := (1 : ℂ)) (by simp))).add
      (log_add_nat_sub_log_nat_add_one_tendsto hz)
    simp only [sub_zero, add_zero] at hcomb
    refine hcomb.congr (fun n ↦ ?_)
    rw [show (1 : ℂ) + (n : ℂ) = (n : ℂ) + 1 from add_comm _ _]; ring
  have hsum_lim : Tendsto
      (fun n : ℕ ↦ ∑ m ∈ Finset.range n, (((m : ℂ) + 1)⁻¹ - (z + (m : ℂ))⁻¹))
      atTop (𝓝 (Complex.digamma z + (Real.eulerMascheroniConstant : ℂ))) := by
    have h := (tendsto_const_nhds (x := Complex.digamma z + (Real.eulerMascheroniConstant : ℂ))).sub
      hdiff_lim
    rw [sub_zero] at h
    exact h.congr (fun n ↦ (hpart n).symm)
  have hsumm : Summable (fun m : ℕ ↦ ((m : ℂ) + 1)⁻¹ - (z + (m : ℂ))⁻¹) := by
    rw [← summable_nat_add_iff 1]
    have h2z : 0 < (2 * z).re := by simp; linarith
    have hst := (summable_digamma_tail (2 * z) h2z).mul_left (2 : ℂ)
    refine hst.congr (fun k ↦ ?_)
    have h1 : (2 * ((k : ℂ) + 1) + 2) ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp at this; linarith
    have h2 : 2 * z + 2 * ((k : ℂ) + 1) ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp at this; linarith
    have h3 : ((k : ℂ) + 1) + 1 ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp at this; linarith
    have h4 : z + ((k : ℂ) + 1) ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp at this; linarith
    push_cast; field_simp [h1, h2, h3, h4]
  have heq := tendsto_nhds_unique hsumm.hasSum.tendsto_sum_nat hsum_lim
  linear_combination -heq

/-- Hadamard--Gauss partial-fraction expansion of $-\zeta'(w) / \zeta(w)$ on $\mathrm{Re}\,w > 0$
away from $w = 1$ and the zeros of $\zeta$. -/
theorem neg_logDeriv_riemannZeta_eq_hadamard_gauss {w : ℂ} (hw : 0 < w.re) (hw1 : w ≠ 1)
    (hζ : riemannZeta w ≠ 0) :
    -logDeriv riemannZeta w =
      (w - 1)⁻¹ +
        ((1 / 2 : ℂ) - (Real.eulerMascheroniConstant : ℂ) / 2 - (Real.log Real.pi : ℂ) / 2) +
        (∑' k : ℕ, ((2 * (k + 1) + 2 : ℂ)⁻¹ - (w + (2 * (k + 1) : ℂ))⁻¹)) -
        (1 / 2 : ℂ) * ∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
          (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) *
            ((w - (ρ : ℂ))⁻¹ + (w - (1 - (ρ : ℂ)))⁻¹) := by
  have hlogd := Nat.ExplicitPrimeAbundancy.logDeriv_riemannZeta_eq_of_re_pos hw hw1 hζ
  have hdig := digamma_eq_neg_gamma_add_tsum (z := w / 2) (by simp; linarith)
  have hsplit :
      (∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (w / 2 + (m : ℂ))⁻¹)) / 2 =
        1 / 2 - w⁻¹ +
          ∑' k : ℕ, ((2 * (k + 1) + 2 : ℂ)⁻¹ - (w + (2 * (k + 1) : ℂ))⁻¹) := by
    have hterm : ∀ m : ℕ,
        (((m : ℂ) + 1)⁻¹ - (w / 2 + (m : ℂ))⁻¹) / 2 =
          (2 * ((m : ℂ) + 1))⁻¹ - (w + 2 * (m : ℂ))⁻¹ := by
      intro m
      have hm1 : (m : ℂ) + 1 ≠ 0 := by
        intro h; have := congr_arg Complex.re h; simp at this; linarith
      have hwm : w + 2 * (m : ℂ) ≠ 0 := by
        intro h; have := congr_arg Complex.re h; simp at this; linarith
      have hwm2 : w / 2 + (m : ℂ) ≠ 0 := by
        intro h; have := congr_arg Complex.re h; simp at this; linarith
      field_simp [hm1, hwm, hwm2]
    rw [← tsum_div_const]
    simp_rw [hterm]
    have hsum_all : Summable (fun m : ℕ ↦ (2 * ((m : ℂ) + 1))⁻¹ - (w + 2 * (m : ℂ))⁻¹) := by
      rw [← summable_nat_add_iff 1]
      exact (summable_digamma_tail w hw).congr (fun k ↦ by push_cast; ring_nf)
    rw [hsum_all.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_add, mul_one, mul_zero, add_zero, one_div]
    congr 1
    exact tsum_congr (fun k ↦ by push_cast; ring_nf)
  rw [hlogd, hdig, add_div, hsplit]
  ring

/-! ### 3. Summability, Integrability Bounds, and Fubini Integration -/

private lemma summable_inv_odd_sq :
    Summable (fun k : ℕ ↦ (1 : ℂ) / ((2 * (k + 1) + 1 : ℕ) : ℂ) ^ 2) := by
  have hshift : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num))
  refine Summable.of_norm_bounded hshift (fun k ↦ ?_)
  rw [norm_div, norm_one, norm_pow, Complex.norm_natCast, one_div]
  refine inv_anti₀ (by positivity) ?_
  have hk : ((k + 1 : ℕ) : ℝ) ≤ ((2 * (k + 1) + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : k + 1 ≤ 2 * (k + 1) + 1)
  gcongr

private lemma summable_zetaZero_inv_sq :
    Summable (fun ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport ↦
      (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) *
        ((1 : ℂ) / ((ρ : ℂ) - 1) ^ 2 + (1 : ℂ) / (ρ : ℂ) ^ 2)) := by
  have h1 := Nat.ExplicitPrimeAbundancy.summable_zetaZeroMult_div_sub_sq (w := (1 : ℂ))
  have h0 := Nat.ExplicitPrimeAbundancy.summable_zetaZeroMult_div_sub_sq (w := (0 : ℂ))
  refine (h1.add h0).congr (fun ρ ↦ ?_)
  rw [show (1 - (ρ : ℂ)) ^ 2 = ((ρ : ℂ) - 1) ^ 2 by ring,
    show (0 - (ρ : ℂ)) ^ 2 = (ρ : ℂ) ^ 2 by ring]
  ring

private lemma summable_zetaZero_inv_sub :
    Summable (fun ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport ↦
      (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) * (((ρ : ℂ) - 1)⁻¹ - (ρ : ℂ)⁻¹)) := by
  have h1 := (Nat.ExplicitPrimeAbundancy.summable_zetaZeroMult_div_sub_sq (w := (1 : ℂ))).norm
  have h0 := (Nat.ExplicitPrimeAbundancy.summable_zetaZeroMult_div_sub_sq (w := (0 : ℂ))).norm
  refine Summable.of_norm_bounded ((h1.add h0).mul_left (1 / 2 : ℝ)) (fun ρ ↦ ?_)
  have him := Nat.ExplicitPrimeAbundancy.im_ne_zero_of_zetaEntireCompletion_eq_zero
    (Nat.ExplicitPrimeAbundancy.mem_zetaZeroSupport_iff.mp ρ.2)
  have hρ_ne : (ρ : ℂ) ≠ 0 := by intro h; simp [h] at him
  have hρ1_ne : (ρ : ℂ) - 1 ≠ 0 := by
    intro h; have h' := congr_arg Complex.im h
    simp only [sub_im, one_im, zero_im, sub_zero] at h'; exact him h'
  have heq : ((ρ : ℂ) - 1)⁻¹ - (ρ : ℂ)⁻¹ = 1 / (((ρ : ℂ) - 1) * (ρ : ℂ)) := by
    field_simp [hρ_ne, hρ1_ne]; ring
  rw [heq, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_natCast]
  have hab : 1 / (‖(ρ : ℂ) - 1‖ * ‖(ρ : ℂ)‖) ≤
      (1 / 2 : ℝ) * (1 / ‖(ρ : ℂ) - 1‖ ^ 2 + 1 / ‖(ρ : ℂ)‖ ^ 2) := by
    have hsq : 0 ≤ (‖(ρ : ℂ) - 1‖⁻¹ - ‖(ρ : ℂ)‖⁻¹) ^ 2 := sq_nonneg _
    have hmid : ‖(ρ : ℂ) - 1‖⁻¹ * ‖(ρ : ℂ)‖⁻¹ ≤
        (1 / 2 : ℝ) * ((‖(ρ : ℂ) - 1‖⁻¹) ^ 2 + (‖(ρ : ℂ)‖⁻¹) ^ 2) := by linarith
    simpa only [one_div, mul_inv, inv_pow] using hmid
  calc
    (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) * (1 / (‖(ρ : ℂ) - 1‖ * ‖(ρ : ℂ)‖))
        ≤ (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) *
            ((1 / 2 : ℝ) * (1 / ‖(ρ : ℂ) - 1‖ ^ 2 + 1 / ‖(ρ : ℂ)‖ ^ 2)) := by gcongr
    _ = (1 / 2 : ℝ) *
          (‖(Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) / (1 - (ρ : ℂ)) ^ 2‖ +
            ‖(Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) / (0 - (ρ : ℂ)) ^ 2‖) := by
        simp only [norm_div, norm_pow, Complex.norm_natCast,
          show 1 - (ρ : ℂ) = -((ρ : ℂ) - 1) by ring, norm_neg, zero_sub]
        ring

private lemma summable_zetaZero_y_div_sq {y : ℝ} (hy : 1 ≤ y) :
    Summable (fun ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport ↦
      (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) *
        ((y : ℂ) ^ ((ρ : ℂ) - 1) / ((ρ : ℂ) - 1) ^ 2 + (y : ℂ) ^ (-(ρ : ℂ)) / (ρ : ℂ) ^ 2)) := by
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have h1 := (Nat.ExplicitPrimeAbundancy.summable_zetaZeroMult_div_sub_sq (w := (1 : ℂ))).norm
  have h0 := (Nat.ExplicitPrimeAbundancy.summable_zetaZeroMult_div_sub_sq (w := (0 : ℂ))).norm
  refine Summable.of_norm_bounded (h1.add h0) (fun ρ ↦ ?_)
  have hre := Nat.ExplicitPrimeAbundancy.re_pos_and_lt_one_of_zetaEntireCompletion_eq_zero
    (Nat.ExplicitPrimeAbundancy.mem_zetaZeroSupport_iff.mp ρ.2)
  have hle1 : ‖(y : ℂ) ^ ((ρ : ℂ) - 1)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hy (by simp; linarith)
  have hle2 : ‖(y : ℂ) ^ (-(ρ : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hy (by simp; linarith)
  rw [mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_div, norm_div, show (1 - (ρ : ℂ)) ^ 2 = ((ρ : ℂ) - 1) ^ 2 by ring,
      ← mul_div_assoc]
    calc
      ‖(Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ)‖ * ‖(y : ℂ) ^ ((ρ : ℂ) - 1)‖ /
          ‖((ρ : ℂ) - 1) ^ 2‖
          ≤ ‖(Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ)‖ * 1 / ‖((ρ : ℂ) - 1) ^ 2‖ := by
            gcongr
      _ = ‖(Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ)‖ / ‖((ρ : ℂ) - 1) ^ 2‖ := by
            rw [mul_one]
  · rw [norm_mul, norm_div, norm_div, show (0 - (ρ : ℂ)) ^ 2 = (ρ : ℂ) ^ 2 by ring,
      ← mul_div_assoc]
    calc
      ‖(Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ)‖ * ‖(y : ℂ) ^ (-(ρ : ℂ))‖ / ‖(ρ : ℂ) ^ 2‖
          ≤ ‖(Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ)‖ * 1 / ‖(ρ : ℂ) ^ 2‖ := by gcongr
      _ = ‖(Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ)‖ / ‖(ρ : ℂ) ^ 2‖ := by rw [mul_one]

private lemma summable_vonMangoldt_div_sq :
    Summable (fun n : ℕ ↦ Λ n / (n : ℝ) ^ 2) := by
  have hls := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (2 : ℂ)) (by simp)).norm
  refine hls.congr (fun n ↦ ?_)
  by_cases hn : n = 0
  · subst hn; simp
  · rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    simp

private lemma integrable_one_add_sq_rpow_neg_three_fourths :
    Integrable (fun t : ℝ ↦ (1 + t ^ 2) ^ (-(3 / 4 : ℝ))) volume := by
  have hcont : Continuous (fun t : ℝ ↦ (1 + t ^ 2) ^ (-(3 / 4 : ℝ))) :=
    Continuous.rpow_const (by fun_prop) (fun _ ↦ Or.inl (by positivity))
  have hIoi : IntegrableOn (fun t : ℝ ↦ (1 + t ^ 2) ^ (-(3 / 4 : ℝ))) (Ioi 1) volume := by
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    have h2 : (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) ≤ (t ^ 2) ^ (-(3 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    refine h2.trans_eq ?_
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le]; norm_num
  have hIio : IntegrableOn (fun t : ℝ ↦ (1 + t ^ 2) ^ (-(3 / 4 : ℝ))) (Iio (-1)) volume := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : (fun t : ℝ ↦ -t) ⁻¹' Ioi (1 : ℝ) = Iio (-1 : ℝ) := by ext t; simp
    have hcomp : IntegrableOn (fun t : ℝ ↦ (1 + (-t) ^ 2) ^ (-(3 / 4 : ℝ)))
        ((fun t : ℝ ↦ -t) ⁻¹' Ioi (1 : ℝ)) volume :=
      (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hIoi
    rw [hpre] at hcomp
    exact IntegrableOn.congr_fun hcomp (fun t _ ↦ by simp) measurableSet_Iio
  have huniv : (univ : Set ℝ) = (Iio (-1) ∪ Icc (-1) 1) ∪ Ioi 1 := by
    ext t
    simp only [mem_univ, mem_union, mem_Iio, mem_Icc, mem_Ioi, true_iff]
    rcases lt_or_ge t (-1) with h | h
    · exact Or.inl (Or.inl h)
    · rcases le_or_gt t 1 with h2 | h2
      · exact Or.inl (Or.inr ⟨h, h2⟩)
      · exact Or.inr h2
  rw [← integrableOn_univ, huniv]
  exact (hIio.union hcont.integrableOn_Icc).union hIoi

private lemma integrable_perron_kernel {y : ℝ} (hy : 0 < y) :
    Integrable (fun t : ℝ ↦ (y : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) / ((1 : ℂ) + (t : ℂ) * I) ^ 2)
      volume := by
  have hcont : Continuous
      (fun t : ℝ ↦ (y : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) / ((1 : ℂ) + (t : ℂ) * I) ^ 2) :=
    Continuous.div
      (Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne')))
      (by fun_prop) (fun t ↦ pow_ne_zero 2 (one_add_mul_I_ne_zero t))
  refine (integrable_inv_one_add_sq.const_mul y).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy, norm_one_add_mul_I_sq, div_eq_mul_inv]
  simp

private lemma integrable_inv_sub_mul_kernel {y : ℝ} (hy : 0 < y) {α : ℂ} (hα : α.re < 2) :
    Integrable (fun t : ℝ ↦ ((2 : ℂ) + (t : ℂ) * I - α)⁻¹ *
      ((y : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) / ((1 : ℂ) + (t : ℂ) * I) ^ 2)) volume := by
  have hne : ∀ t : ℝ, (2 : ℂ) + (t : ℂ) * I - α ≠ 0 := by
    intro t h; have := congr_arg Complex.re h; simp at this; linarith
  have hcont : Continuous (fun t : ℝ ↦ ((2 : ℂ) + (t : ℂ) * I - α)⁻¹ *
      ((y : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) / ((1 : ℂ) + (t : ℂ) * I) ^ 2)) :=
    (Continuous.inv₀ (by fun_prop) hne).mul
      (Continuous.div
        (Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne')))
        (by fun_prop) (fun t ↦ pow_ne_zero 2 (one_add_mul_I_ne_zero t)))
  refine (integrable_inv_one_add_sq.const_mul ((2 - α.re)⁻¹ * y)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, norm_inv, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy,
    norm_one_add_mul_I_sq, show ((1 : ℂ) + (t : ℂ) * I).re = 1 by simp, Real.rpow_one,
    div_eq_mul_inv, mul_assoc]
  have hnorm : 2 - α.re ≤ ‖(2 : ℂ) + (t : ℂ) * I - α‖ := by
    calc 2 - α.re = ((2 : ℂ) + (t : ℂ) * I - α).re := by simp
      _ ≤ ‖(2 : ℂ) + (t : ℂ) * I - α‖ := Complex.re_le_norm _
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) hnorm) (by positivity)

private lemma inv_sqrt_triple_le {a b c D : ℝ} (ha : 0 < a) (hD : 0 < D) (hab : a ≤ b)
    (hac : a ≤ c) (hbD : D ≤ b) (hcD : D ≤ c) :
    (Real.sqrt a * Real.sqrt b * Real.sqrt c)⁻¹ ≤ D ^ (-(3 / 4 : ℝ)) * a ^ (-(3 / 4 : ℝ)) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hc : 0 < c := lt_of_lt_of_le ha hac
  have hprod : D ^ (3 / 4 : ℝ) * a ^ (3 / 4 : ℝ) ≤ Real.sqrt a * Real.sqrt b * Real.sqrt c := by
    rw [show a ^ (3 / 4 : ℝ) = a ^ (1 / 2 : ℝ) * a ^ (1 / 8 : ℝ) * a ^ (1 / 8 : ℝ) by
        rw [← Real.rpow_add ha, ← Real.rpow_add ha]; norm_num,
      show D ^ (3 / 4 : ℝ) = D ^ (3 / 8 : ℝ) * D ^ (3 / 8 : ℝ) by rw [← Real.rpow_add hD]; norm_num,
      Real.sqrt_eq_rpow a,
      show Real.sqrt b = b ^ (1 / 8 : ℝ) * b ^ (3 / 8 : ℝ) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hb]; norm_num,
      show Real.sqrt c = c ^ (1 / 8 : ℝ) * c ^ (3 / 8 : ℝ) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hc]; norm_num]
    have h1 := Real.rpow_le_rpow ha.le hab (by norm_num : (0 : ℝ) ≤ 1 / 8)
    have h2 := Real.rpow_le_rpow ha.le hac (by norm_num : (0 : ℝ) ≤ 1 / 8)
    have h3 := Real.rpow_le_rpow hD.le hbD (by norm_num : (0 : ℝ) ≤ 3 / 8)
    have h4 := Real.rpow_le_rpow hD.le hcD (by norm_num : (0 : ℝ) ≤ 3 / 8)
    calc
      D ^ (3 / 8 : ℝ) * D ^ (3 / 8 : ℝ) * (a ^ (1 / 2 : ℝ) * a ^ (1 / 8 : ℝ) * a ^ (1 / 8 : ℝ))
          = a ^ (1 / 2 : ℝ) * (a ^ (1 / 8 : ℝ) * D ^ (3 / 8 : ℝ)) *
              (a ^ (1 / 8 : ℝ) * D ^ (3 / 8 : ℝ)) := by ring
      _ ≤ a ^ (1 / 2 : ℝ) * (b ^ (1 / 8 : ℝ) * b ^ (3 / 8 : ℝ)) *
              (c ^ (1 / 8 : ℝ) * c ^ (3 / 8 : ℝ)) := by gcongr
  rw [Real.rpow_neg hD.le, Real.rpow_neg ha.le, ← mul_inv]
  exact inv_anti₀ (by positivity) hprod

private lemma inv_sqrt_three_shifts_le (t γ : ℝ) :
    (Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + (t - γ) ^ 2) * Real.sqrt (1 + (t + γ) ^ 2))⁻¹ ≤
      (1 + γ ^ 2 / 4) ^ (-(3 / 4 : ℝ)) *
        ((1 + t ^ 2) ^ (-(3 / 4 : ℝ)) + (1 + (t - γ) ^ 2) ^ (-(3 / 4 : ℝ)) +
          (1 + (t + γ) ^ 2) ^ (-(3 / 4 : ℝ))) := by
  set a := 1 + t ^ 2; set b := 1 + (t - γ) ^ 2; set c := 1 + (t + γ) ^ 2; set D := 1 + γ ^ 2 / 4
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hc : 0 < c := by positivity
  have hD : 0 < D := by positivity
  have hnn : ∀ x : ℝ, 0 < x → 0 ≤ x ^ (-(3 / 4 : ℝ)) := fun x hx ↦ Real.rpow_nonneg hx.le _
  have hsep : ∀ u v : ℝ, |u| ≤ |v| → |γ| ≤ |v - u| → D ≤ 1 + v ^ 2 := by
    intro u v huv hdiff
    have h1 : |γ| ≤ 2 * |v| := by linarith [abs_sub v u]
    have hsq : |γ| ^ 2 ≤ (2 * |v|) ^ 2 := by gcongr
    rw [sq_abs, mul_pow, sq_abs] at hsq; simp only [D]; linarith
  have hle_sq : ∀ u v : ℝ, |u| ≤ |v| → 1 + u ^ 2 ≤ 1 + v ^ 2 := by
    intro u v h; have hsq : |u| ^ 2 ≤ |v| ^ 2 := by gcongr
    rw [sq_abs, sq_abs] at hsq; linarith
  by_cases h1 : |t| ≤ |t - γ| ∧ |t| ≤ |t + γ|
  · exact (inv_sqrt_triple_le ha hD (hle_sq _ _ h1.1) (hle_sq _ _ h1.2)
      (hsep t (t - γ) h1.1 (by simp)) (hsep t (t + γ) h1.2 (by simp))).trans
      (by gcongr; linarith [hnn b hb, hnn c hc])
  · by_cases h2 : |t - γ| ≤ |t| ∧ |t - γ| ≤ |t + γ|
    · have hcD : D ≤ c := hsep (t - γ) (t + γ) h2.2 (by
        rw [show t + γ - (t - γ) = 2 * γ by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [abs_nonneg γ])
      rw [show Real.sqrt a * Real.sqrt b * Real.sqrt c =
          Real.sqrt b * Real.sqrt a * Real.sqrt c by ring]
      exact (inv_sqrt_triple_le hb hD (hle_sq _ _ h2.1) (hle_sq _ _ h2.2)
        (hsep (t - γ) t h2.1 (by simp)) hcD).trans (by gcongr; linarith [hnn a ha, hnn c hc])
    · have h3a : |t + γ| ≤ |t| := by
        by_contra hlt; push Not at hlt
        by_cases htb : |t| ≤ |t - γ|
        · exact h1 ⟨htb, hlt.le⟩
        · push Not at htb; exact h2 ⟨htb.le, le_trans htb.le hlt.le⟩
      have h3b : |t + γ| ≤ |t - γ| := by
        by_contra hlt; push Not at hlt
        by_cases htb : |t - γ| ≤ |t|
        · exact h2 ⟨htb, hlt.le⟩
        · push Not at htb; exact h1 ⟨htb.le, le_trans htb.le hlt.le⟩
      have hbD : D ≤ b := hsep (t + γ) (t - γ) h3b (by
        rw [show t - γ - (t + γ) = -(2 * γ) by ring, abs_neg, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [abs_nonneg γ])
      rw [show Real.sqrt a * Real.sqrt b * Real.sqrt c =
          Real.sqrt c * Real.sqrt a * Real.sqrt b by ring]
      exact (inv_sqrt_triple_le hc hD (hle_sq _ _ h3a) (hle_sq _ _ h3b)
        (hsep (t + γ) t h3a (by simp)) hbD).trans (by gcongr; linarith [hnn a ha, hnn b hb])

private lemma norm_paired_zero_integrand_le {y : ℝ} (hy : 1 ≤ y)
    (ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport) (t : ℝ) :
    ‖((Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) *
        ((((2 : ℂ) + (t : ℂ) * I - (ρ : ℂ))⁻¹ + ((2 : ℂ) + (t : ℂ) * I - (1 - (ρ : ℂ)))⁻¹)) *
        ((y : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) / ((1 : ℂ) + (t : ℂ) * I) ^ 2))‖ ≤
      (4 * y * (4 : ℝ) ^ (3 / 4 : ℝ)) *
        ((Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-(3 / 2 : ℝ))) *
        ((1 + t ^ 2) ^ (-(3 / 4 : ℝ)) + (1 + (t - (ρ : ℂ).im) ^ 2) ^ (-(3 / 4 : ℝ)) +
          (1 + (t + (ρ : ℂ).im) ^ 2) ^ (-(3 / 4 : ℝ))) := by
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have hre := Nat.ExplicitPrimeAbundancy.re_pos_and_lt_one_of_zetaEntireCompletion_eq_zero
    (Nat.ExplicitPrimeAbundancy.mem_zetaZeroSupport_iff.mp ρ.2)
  have hρ_ne : (ρ : ℂ) ≠ 0 := by intro h; simp [h] at hre
  let w : ℂ := (2 : ℂ) + (t : ℂ) * I
  have hwρ_ne : w - (ρ : ℂ) ≠ 0 := by
    intro h; have := congr_arg Complex.re h; simp [w] at this; linarith
  have hw1ρ_ne : w - (1 - (ρ : ℂ)) ≠ 0 := by
    intro h; have := congr_arg Complex.re h; simp [w] at this; linarith
  have hsum : (w - (ρ : ℂ))⁻¹ + (w - (1 - (ρ : ℂ)))⁻¹ =
      (2 * w - 1) / ((w - (ρ : ℂ)) * (w - (1 - (ρ : ℂ)))) := by
    field_simp [hwρ_ne, hw1ρ_ne]; ring
  rw [show (2 : ℂ) + (t : ℂ) * I = w from rfl, hsum, norm_mul, norm_mul, norm_div, norm_mul,
    norm_div, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hy0,
    norm_one_add_mul_I_sq, show ((1 : ℂ) + (t : ℂ) * I).re = 1 by simp, Real.rpow_one]
  have hnum : ‖2 * w - 1‖ ≤ 4 * Real.sqrt (1 + t ^ 2) := by
    have hre2 : (2 * w - 1).re = 3 := by simp [w]; norm_num
    have him2 : (2 * w - 1).im = 2 * t := by simp [w]
    rw [Complex.norm_def, Complex.normSq_apply, hre2, him2]
    have hsq16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc Real.sqrt (3 * 3 + 2 * t * (2 * t)) ≤ Real.sqrt (16 * (1 + t ^ 2)) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = 4 * Real.sqrt (1 + t ^ 2) := by rw [Real.sqrt_mul (by norm_num), hsq16]
  have hden1 : Real.sqrt (1 + (t - (ρ : ℂ).im) ^ 2) ≤ ‖w - (ρ : ℂ)‖ := by
    rw [Complex.norm_def, Complex.normSq_apply]; refine Real.sqrt_le_sqrt ?_
    have hr : 1 ≤ (w - (ρ : ℂ)).re := by simp [w]; linarith
    have hi : (w - (ρ : ℂ)).im = t - (ρ : ℂ).im := by simp [w]
    rw [hi]; nlinarith
  have hden2 : Real.sqrt (1 + (t + (ρ : ℂ).im) ^ 2) ≤ ‖w - (1 - (ρ : ℂ))‖ := by
    rw [Complex.norm_def, Complex.normSq_apply]; refine Real.sqrt_le_sqrt ?_
    have hr : 1 ≤ (w - (1 - (ρ : ℂ))).re := by simp [w]; linarith
    have hi : (w - (1 - (ρ : ℂ))).im = t + (ρ : ℂ).im := by simp [w]
    rw [hi]; nlinarith
  have hnorm_ρ : (1 + (ρ : ℂ).im ^ 2 / 4) ^ (-(3 / 4 : ℝ)) ≤
      (4 : ℝ) ^ (3 / 4 : ℝ) * ‖(ρ : ℂ)‖ ^ (-(3 / 2 : ℝ)) := by
    have hsq : ‖(ρ : ℂ)‖ ^ 2 ≤ 4 * (1 + (ρ : ℂ).im ^ 2 / 4) := by
      rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [hre.1, hre.2]
    have hpos_ρ : 0 < ‖(ρ : ℂ)‖ := norm_pos_iff.mpr hρ_ne
    have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by norm_num : -(3 / 4 : ℝ) ≤ 0)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast ‖(ρ : ℂ)‖ 2,
      ← Real.rpow_mul hpos_ρ.le, show ((2 : ℕ) : ℝ) * (-(3 / 4 : ℝ)) = -(3 / 2 : ℝ) by norm_num]
      at hpow
    have h4 : (4 : ℝ) ^ (3 / 4 : ℝ) * (4 : ℝ) ^ (-(3 / 4 : ℝ)) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    calc
      (1 + (ρ : ℂ).im ^ 2 / 4) ^ (-(3 / 4 : ℝ))
          = (4 : ℝ) ^ (3 / 4 : ℝ) * ((4 : ℝ) ^ (-(3 / 4 : ℝ)) *
              (1 + (ρ : ℂ).im ^ 2 / 4) ^ (-(3 / 4 : ℝ))) := by rw [← mul_assoc, h4, one_mul]
      _ ≤ (4 : ℝ) ^ (3 / 4 : ℝ) * ‖(ρ : ℂ)‖ ^ (-(3 / 2 : ℝ)) := by gcongr
  have hfrac : ‖2 * w - 1‖ / (‖w - (ρ : ℂ)‖ * ‖w - (1 - (ρ : ℂ))‖) * (y / (1 + t ^ 2)) ≤
      4 * y * (Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + (t - (ρ : ℂ).im) ^ 2) *
        Real.sqrt (1 + (t + (ρ : ℂ).im) ^ 2))⁻¹ := by
    have hsq : 1 + t ^ 2 = Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) :=
      (Real.mul_self_sqrt (by positivity)).symm
    have hs0 : Real.sqrt (1 + t ^ 2) ≠ 0 := by positivity
    calc
      ‖2 * w - 1‖ / (‖w - (ρ : ℂ)‖ * ‖w - (1 - (ρ : ℂ))‖) * (y / (1 + t ^ 2))
          ≤ (4 * Real.sqrt (1 + t ^ 2) /
              (Real.sqrt (1 + (t - (ρ : ℂ).im) ^ 2) * Real.sqrt (1 + (t + (ρ : ℂ).im) ^ 2))) *
              (y / (Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2))) := by rw [← hsq]; gcongr
      _ = 4 * y * (Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + (t - (ρ : ℂ).im) ^ 2) *
            Real.sqrt (1 + (t + (ρ : ℂ).im) ^ 2))⁻¹ := by field_simp [hs0]
  have htriple := inv_sqrt_three_shifts_le t (ρ : ℂ).im
  have hstep1 : ‖2 * w - 1‖ / (‖w - (ρ : ℂ)‖ * ‖w - (1 - (ρ : ℂ))‖) * (y / (1 + t ^ 2)) ≤
      4 * y * (((4 : ℝ) ^ (3 / 4 : ℝ) * ‖(ρ : ℂ)‖ ^ (-(3 / 2 : ℝ))) *
        ((1 + t ^ 2) ^ (-(3 / 4 : ℝ)) + (1 + (t - (ρ : ℂ).im) ^ 2) ^ (-(3 / 4 : ℝ)) +
          (1 + (t + (ρ : ℂ).im) ^ 2) ^ (-(3 / 4 : ℝ)))) :=
    hfrac.trans ((mul_le_mul_of_nonneg_left htriple (by positivity)).trans (by gcongr))
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hstep1 (by positivity)).trans_eq (by ring)

private lemma lintegral_enorm_le_of_integrable_bound {f : ℝ → ℂ} {g : ℝ → ℝ}
    (hg : Integrable g volume) (hfg : ∀ t, ‖f t‖ ≤ g t) :
    ∫⁻ t : ℝ, ‖f t‖ₑ ≤ ENNReal.ofReal (∫ t : ℝ, g t) := by
  have hg_nn : ∀ t, 0 ≤ g t := fun t ↦ le_trans (norm_nonneg _) (hfg t)
  calc
    ∫⁻ t : ℝ, ‖f t‖ₑ ≤ ∫⁻ t : ℝ, ENNReal.ofReal (g t) :=
      lintegral_mono (fun t ↦ by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hfg t))
    _ = ENNReal.ofReal (∫ t : ℝ, g t) :=
      (ofReal_integral_eq_lintegral_ofReal hg (Filter.Eventually.of_forall hg_nn)).symm

private lemma tsum_lintegral_ne_top_of_summable {ι : Type*} {f : ι → ℝ → ℂ} {b : ι → ℝ}
    (hb_sum : Summable b) (hb_nn : ∀ i, 0 ≤ b i)
    (hbound : ∀ i, ∫⁻ t : ℝ, ‖f i t‖ₑ ≤ ENNReal.ofReal (b i)) :
    (∑' i : ι, ∫⁻ t : ℝ, ‖f i t‖ₑ) ≠ ⊤ := by
  have hle : (∑' i : ι, ∫⁻ t : ℝ, ‖f i t‖ₑ) ≤ ENNReal.ofReal (∑' i : ι, b i) := by
    calc
      (∑' i : ι, ∫⁻ t : ℝ, ‖f i t‖ₑ) ≤ ∑' i : ι, ENNReal.ofReal (b i) :=
        tsum_le_tsum hbound
      _ = ENNReal.ofReal (∑' i : ι, b i) := (ENNReal.ofReal_tsum_of_nonneg hb_nn hb_sum).symm
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

private lemma integrable_tsum_of_lintegral_ne_top {ι : Type*} [Countable ι] {f : ι → ℝ → ℂ}
    (hmeas : ∀ i, AEStronglyMeasurable (f i) volume)
    (htop : (∑' i : ι, ∫⁻ t : ℝ, ‖f i t‖ₑ) ≠ ⊤) :
    Integrable (fun t : ℝ ↦ ∑' i : ι, f i t) volume := by
  refine ⟨AEStronglyMeasurable.tsum hmeas, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr htop)
  calc
    ∫⁻ t : ℝ, ‖∑' i : ι, f i t‖ₑ ≤ ∫⁻ t : ℝ, ∑' i : ι, ‖f i t‖ₑ :=
      lintegral_mono (fun _ ↦ eNorm_tsum_le_tsum_eNorm)
    _ = ∑' i : ι, ∫⁻ t : ℝ, ‖f i t‖ₑ := lintegral_tsum (fun i ↦ (hmeas i).eNorm)

private lemma norm_lseries_vonMangoldt_mul_kernel {y : ℝ} (hy : 0 < y) (n : ℕ) (t : ℝ) :
    ‖LSeries.term (fun k ↦ (Λ k : ℂ)) ((2 : ℂ) + (t : ℂ) * I) n *
        ((y : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) / ((1 : ℂ) + (t : ℂ) * I) ^ 2)‖ ≤
      ((Λ n / (n : ℝ) ^ 2) * y) * (1 + t ^ 2)⁻¹ := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [LSeries.term_of_ne_zero hn, norm_mul, norm_div, norm_div, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      Complex.norm_cpow_eq_rpow_re_of_pos hy, norm_one_add_mul_I_sq,
      show ((2 : ℂ) + (t : ℂ) * I).re = 2 by simp,
      show ((1 : ℂ) + (t : ℂ) * I).re = 1 by simp, Real.rpow_two, Real.rpow_one]
    rw [div_eq_mul_inv y, mul_assoc]

private lemma integral_lseries_term_vonMangoldt {y : ℝ} (hy : 1 ≤ y) (n : ℕ) :
    (2 * (Real.pi : ℂ))⁻¹ *
      ∫ t : ℝ, LSeries.term (fun k ↦ (Λ k : ℂ)) ((2 : ℂ) + (t : ℂ) * I) n *
        ((y : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) / ((1 : ℂ) + (t : ℂ) * I) ^ 2) =
      if n ∈ Finset.Icc 1 ⌊y⌋₊ then
        ((Λ n / (n : ℝ) * Real.log (y / (n : ℝ)) : ℝ) : ℂ)
      else 0 := by
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hnC : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
    have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'
    have hratio : ∀ t : ℝ,
        LSeries.term (fun k ↦ (Λ k : ℂ)) ((2 : ℂ) + (t : ℂ) * I) n *
          ((y : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) / ((1 : ℂ) + (t : ℂ) * I) ^ 2) =
        ((Λ n : ℂ) / (n : ℂ)) *
          (((y / (n : ℝ) : ℝ) : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) / ((1 : ℂ) + (t : ℂ) * I) ^ 2) := by
      intro t
      rw [LSeries.term_of_ne_zero hn0]
      have hyn : (((y / (n : ℝ) : ℝ) : ℂ)) ^ ((1 : ℂ) + (t : ℂ) * I) =
          (y : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) / (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) := by
        have h1 : (((y / (n : ℝ) : ℝ) : ℂ)) = (y : ℂ) * (n : ℂ)⁻¹ := by
          push_cast; rw [div_eq_mul_inv]
        rw [h1, Complex.cpow_def_of_ne_zero (mul_ne_zero hyC (inv_ne_zero hnC)),
          Complex.cpow_def_of_ne_zero hyC, Complex.cpow_def_of_ne_zero hnC, ← Complex.exp_sub]
        have hlog : Complex.log ((y : ℂ) * (n : ℂ)⁻¹) =
            Complex.log (y : ℂ) - Complex.log (n : ℂ) := by
          have hninv : (n : ℂ)⁻¹ = (((n : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
          rw [hninv, ← Complex.ofReal_mul, ← Complex.ofReal_log (by positivity),
            ← Complex.ofReal_log hy0.le, show Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) by
              rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le],
            Real.log_mul hy0.ne' (inv_ne_zero hn_pos.ne'), Real.log_inv]
          push_cast; ring
        rw [hlog]; congr 1; ring
      have hns : (n : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) =
          (n : ℂ) * (n : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) := by
        rw [show (2 : ℂ) + (t : ℂ) * I = 1 + ((1 : ℂ) + (t : ℂ) * I) by ring,
          Complex.cpow_add _ _ hnC, Complex.cpow_one]
      rw [hyn, hns]
      field_simp [hnC, Complex.cpow_ne_zero_iff.mpr (Or.inl hnC),
        pow_ne_zero 2 (one_add_mul_I_ne_zero t)]
    rw [show (∫ t : ℝ, LSeries.term (fun k ↦ (Λ k : ℂ)) ((2 : ℂ) + (t : ℂ) * I) n *
          ((y : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) / ((1 : ℂ) + (t : ℂ) * I) ^ 2)) =
          ((Λ n : ℂ) / (n : ℂ)) *
            ∫ t : ℝ, ((y / (n : ℝ) : ℝ) : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) /
              ((1 : ℂ) + (t : ℂ) * I) ^ 2 by
        rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall hratio),
      ← mul_assoc, mul_comm (2 * (Real.pi : ℂ))⁻¹ _, mul_assoc,
      perron_inv_sq_eq_posLog (div_pos hy0 hn_pos)]
    by_cases hmem : n ∈ Finset.Icc 1 ⌊y⌋₊
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hmem).elim)]
      have h1 : 1 ≤ y / (n : ℝ) :=
        (one_le_div hn_pos).mpr ((Nat.le_floor_iff hy0.le).mp (Finset.mem_Icc.mp hmem).2)
      have hpos : Real.posLog (y / (n : ℝ)) = Real.log (y / (n : ℝ)) :=
        Real.posLog_eq_log (by rw [abs_of_pos (div_pos hy0 hn_pos)]; exact h1)
      rw [hpos]; push_cast; rfl
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hmem h).elim)]
      have hgt : y < (n : ℝ) := by
        have h2 : ¬ n ≤ ⌊y⌋₊ := fun h ↦
          hmem (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn0, h⟩)
        exact not_le.mp (fun h ↦ h2 ((Nat.le_floor_iff hy0.le).mpr h))
      have hpos : Real.posLog (y / (n : ℝ)) = 0 :=
        (Real.posLog_eq_zero_iff _).mpr
          (by rw [abs_of_pos (div_pos hy0 hn_pos)]; exact ((div_lt_one hn_pos).mpr hgt).le)
      simp [hpos]

private lemma vonMangoldtLogSum_eq_vertical_integral {y : ℝ} (hy : 1 ≤ y) :
    (vonMangoldtLogSum y : ℂ) =
      (2 * (Real.pi : ℂ))⁻¹ *
        ∫ t : ℝ, (-logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)) *
          ((y : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) / ((1 : ℂ) + (t : ℂ) * I) ^ 2) := by
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  let F : ℕ → ℝ → ℂ := fun n t ↦
    LSeries.term (fun k ↦ (Λ k : ℂ)) ((2 : ℂ) + (t : ℂ) * I) n *
      ((y : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) / ((1 : ℂ) + (t : ℂ) * I) ^ 2)
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := fun n ↦ by
    by_cases hn : n = 0
    · simp only [F, hn, LSeries.term_zero, zero_mul]; exact aestronglyMeasurable_const
    · have hfn : F n = fun t : ℝ ↦
          ((Λ n : ℂ) / (n : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I)) *
            ((y : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) / ((1 : ℂ) + (t : ℂ) * I) ^ 2) := by
        ext t; simp [F, LSeries.term_of_ne_zero hn]
      rw [hfn]
      exact ((continuous_const.div
        (Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr hn)))
        (fun _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn)))).mul
        (Continuous.div
          (Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hy0.ne')))
          (by fun_prop) (fun t ↦ pow_ne_zero 2 (one_add_mul_I_ne_zero t)))).aestronglyMeasurable
  set I0 : ℝ := ∫ t : ℝ, (1 + t ^ 2)⁻¹
  have hF_top : (∑' n : ℕ, ∫⁻ t : ℝ, ‖F n t‖ₑ) ≠ ⊤ := by
    refine tsum_lintegral_ne_top_of_summable
      (b := fun n : ℕ ↦ (Λ n / (n : ℝ) ^ 2) * (y * I0))
      (summable_vonMangoldt_div_sq.mul_right (y * I0))
      (fun n ↦ by have := ArithmeticFunction.vonMangoldt_nonneg (n := n); positivity) (fun n ↦ ?_)
    have hle := lintegral_enorm_le_of_integrable_bound (f := F n)
      (integrable_inv_one_add_sq.const_mul ((Λ n / (n : ℝ) ^ 2) * y))
      (norm_lseries_vonMangoldt_mul_kernel hy0 n)
    rw [integral_const_mul, mul_assoc] at hle; exact hle
  have htsum_eq : ∀ t : ℝ,
      (-logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)) *
        ((y : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) / ((1 : ℂ) + (t : ℂ) * I) ^ 2) =
        ∑' n : ℕ, F n t := fun t ↦ by
    have hls := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
      (s := (2 : ℂ) + (t : ℂ) * I) (by simp)
    rw [logDeriv_apply, ← neg_div, ← hls, LSeries, ← tsum_mul_right]
  rw [integral_congr_ae (Filter.Eventually.of_forall htsum_eq),
    MeasureTheory.integral_tsum hF_meas hF_top, ← tsum_mul_left,
    tsum_congr (fun n ↦ integral_lseries_term_vonMangoldt hy n),
    tsum_eq_sum (s := Finset.Icc 1 ⌊y⌋₊) (fun n hn ↦ by simp [hn]), vonMangoldtLogSum_eq_sum]
  push_cast
  exact (Finset.sum_congr rfl (fun n hn ↦ by simp [hn])).symm

private lemma digamma_tail_fubini_eval {y : ℝ} (hy : 1 ≤ y) :
    Integrable (fun t : ℝ ↦ ∑' k : ℕ,
      ((2 * (k + 1) + 2 : ℂ)⁻¹ - (((2 : ℂ) + (t : ℂ) * I) + (2 * (k + 1) : ℂ))⁻¹) *
        ((y : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) / ((1 : ℂ) + (t : ℂ) * I) ^ 2)) volume ∧
    (2 * (Real.pi : ℂ))⁻¹ *
      ∫ t : ℝ, (∑' k : ℕ,
        ((2 * (k + 1) + 2 : ℂ)⁻¹ - (((2 : ℂ) + (t : ℂ) * I) + (2 * (k + 1) : ℂ))⁻¹) *
          ((y : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) / ((1 : ℂ) + (t : ℂ) * I) ^ 2)) =
      (∑' k : ℕ, ((2 * (k + 1) + 2 : ℂ)⁻¹ - (2 * (k + 1) + 1 : ℂ)⁻¹)) * (Real.log y : ℂ) +
        (∑' k : ℕ, (1 : ℂ) / ((2 * (k + 1) + 1 : ℕ) : ℂ) ^ 2) -
        ∑' k : ℕ, (y : ℂ) ^ (-(2 * (k + 1) + 1 : ℤ)) / ((2 * (k + 1) + 1 : ℕ) : ℂ) ^ 2 := by
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  let K : ℝ → ℂ := fun t ↦ (y : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) / ((1 : ℂ) + (t : ℂ) * I) ^ 2
  let w : ℝ → ℂ := fun t ↦ (2 : ℂ) + (t : ℂ) * I
  let D : ℕ → ℝ → ℂ := fun k t ↦ ((2 * (k + 1) + 2 : ℂ)⁻¹ - (w t + (2 * (k + 1) : ℂ))⁻¹) * K t
  have hK_int : Integrable K volume := integrable_perron_kernel hy0
  have hK_norm : ∀ t : ℝ, ‖K t‖ = y / (1 + t ^ 2) := fun t ↦ by
    simp only [K, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy0, norm_one_add_mul_I_sq,
      show ((1 : ℂ) + (t : ℂ) * I).re = 1 by simp, Real.rpow_one]
  have hD_meas : ∀ k : ℕ, AEStronglyMeasurable (D k) volume := fun k ↦ by
    have h1 : Integrable (fun t : ℝ ↦ (2 * (k + 1) + 2 : ℂ)⁻¹ * K t) volume := hK_int.const_mul _
    have h2 : Integrable (fun t : ℝ ↦ (w t - (-(2 * (k + 1) : ℂ)))⁻¹ * K t) volume :=
      integrable_inv_sub_mul_kernel hy0 (by simp; linarith)
    exact (h1.sub h2).aestronglyMeasurable.congr (Filter.Eventually.of_forall fun t ↦ by
      simp only [D, Pi.sub_apply, sub_neg_eq_add]; ring)
  have hI34 := integrable_one_add_sq_rpow_neg_three_fourths
  have hI34_nn : 0 ≤ ∫ t : ℝ, (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) :=
    integral_nonneg (fun _ ↦ Real.rpow_nonneg (by positivity) _)
  have hD_pt : ∀ k : ℕ, ∀ t : ℝ,
      ‖D k t‖ ≤ (y / ((2 * (k + 1) + 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) * (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) := by
    intro k t
    set a : ℝ := ((2 * (k + 1) + 2 : ℕ) : ℝ)
    have ha_pos : 0 < a := by positivity
    have h1 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
    have h2 : (a : ℂ) + (t : ℂ) * I ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp at this; linarith
    have heq : (2 * (k + 1) + 2 : ℂ)⁻¹ - (w t + (2 * (k + 1) : ℂ))⁻¹ =
        ((t : ℂ) * I) / ((a : ℂ) * ((a : ℂ) + (t : ℂ) * I)) := by
      have haC : (a : ℂ) = 2 * ((k : ℂ) + 1) + 2 := by simp [a]
      rw [← haC, show w t + 2 * ((k : ℂ) + 1) = (a : ℂ) + (t : ℂ) * I by simp [w, haC]; ring]
      field_simp [h1, h2]; ring
    simp only [D]
    rw [norm_mul, heq, hK_norm, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_of_nonneg ha_pos.le, Real.norm_eq_abs]
    have hnorm_at : Real.sqrt a * Real.sqrt |t| ≤ ‖(a : ℂ) + (t : ℂ) * I‖ := by
      rw [Complex.norm_def, Complex.normSq_apply, ← Real.sqrt_mul ha_pos.le]
      refine Real.sqrt_le_sqrt ?_
      rw [show ((a : ℂ) + (t : ℂ) * I).re = a by simp, show ((a : ℂ) + (t : ℂ) * I).im = t by simp]
      have : 0 ≤ (a - |t|) ^ 2 := sq_nonneg _
      nlinarith [sq_abs t]
    have hrt : Real.sqrt |t| / (1 + t ^ 2) ≤ (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) := by
      have h1' : Real.sqrt |t| ≤ (1 + t ^ 2) ^ (1 / 4 : ℝ) := by
        have hsq : |t| ≤ Real.sqrt (1 + t ^ 2) := by
          rw [Real.le_sqrt (abs_nonneg _) (by positivity)]; nlinarith [sq_abs t]
        calc
          Real.sqrt |t| ≤ Real.sqrt (Real.sqrt (1 + t ^ 2)) := Real.sqrt_le_sqrt hsq
          _ = (1 + t ^ 2) ^ (1 / 4 : ℝ) := by
            rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; norm_num
      calc
        Real.sqrt |t| / (1 + t ^ 2) ≤ (1 + t ^ 2) ^ (1 / 4 : ℝ) / (1 + t ^ 2) ^ (1 : ℝ) := by
          rw [Real.rpow_one]; gcongr
        _ = (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) := by rw [← Real.rpow_sub (by positivity)]; norm_num
    by_cases ht0 : t = 0
    · simp only [ht0, abs_zero, zero_div, zero_mul]; positivity
    · have ha32 : a * Real.sqrt a = a ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' ha_pos.le (by norm_num)]; norm_num
      have hdiv : |t| / (a * ‖(a : ℂ) + (t : ℂ) * I‖) ≤ Real.sqrt |t| / a ^ (3 / 2 : ℝ) := by
        calc
          |t| / (a * ‖(a : ℂ) + (t : ℂ) * I‖)
              ≤ |t| / (a * (Real.sqrt a * Real.sqrt |t|)) := by gcongr
          _ = (Real.sqrt |t| * Real.sqrt |t|) / (a ^ (3 / 2 : ℝ) * Real.sqrt |t|) := by
                rw [Real.mul_self_sqrt (abs_nonneg _), ← mul_assoc, ha32]
          _ = Real.sqrt |t| / a ^ (3 / 2 : ℝ) := by
                have hs : Real.sqrt |t| ≠ 0 := by positivity
                field_simp [hs]
      calc
        |t| / (a * ‖(a : ℂ) + (t : ℂ) * I‖) * (y / (1 + t ^ 2))
            ≤ (Real.sqrt |t| / a ^ (3 / 2 : ℝ)) * (y / (1 + t ^ 2)) := by gcongr
        _ = (y / a ^ (3 / 2 : ℝ)) * (Real.sqrt |t| / (1 + t ^ 2)) := by ring
        _ ≤ (y / a ^ (3 / 2 : ℝ)) * (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) := by gcongr
  have hsum_a32 : Summable (fun k : ℕ ↦ ((2 * (k + 1) + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by
    have hshift : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (by norm_num))
    refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (by positivity) _) (fun k ↦ ?_) hshift
    rw [Real.rpow_neg (by positivity)]
    have hk : ((k + 1 : ℕ) : ℝ) ≤ ((2 * (k + 1) + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k + 1 ≤ 2 * (k + 1) + 2)
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hk (by norm_num))
  have hD_top : (∑' k : ℕ, ∫⁻ t : ℝ, ‖D k t‖ₑ) ≠ ⊤ := by
    set J0 : ℝ := ∫ t : ℝ, (1 + t ^ 2) ^ (-(3 / 4 : ℝ))
    refine tsum_lintegral_ne_top_of_summable
      (b := fun k : ℕ ↦ (y * ((2 * (k + 1) + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) * J0)
      ((hsum_a32.mul_left y).mul_right J0) (fun _ ↦ by positivity) (fun k ↦ ?_)
    have hle := lintegral_enorm_le_of_integrable_bound
      (hI34.const_mul (y / ((2 * (k + 1) + 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) (hD_pt k)
    rw [integral_const_mul, div_eq_mul_inv, ← Real.rpow_neg (by positivity)] at hle
    simpa [mul_assoc, J0] using hle
  refine ⟨integrable_tsum_of_lintegral_ne_top hD_meas hD_top, ?_⟩
  rw [MeasureTheory.integral_tsum hD_meas hD_top, ← tsum_mul_left]
  have h2_eval : (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, K t = (Real.log y : ℂ) := by
    have hpos : Real.posLog y = Real.log y := Real.posLog_eq_log (by rw [abs_of_pos hy0]; exact hy)
    rw [← hpos]; exact perron_inv_sq_eq_posLog hy0
  have hD_eval : ∀ k : ℕ,
      (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, D k t =
        ((2 * (k + 1) + 2 : ℂ)⁻¹ - (2 * (k + 1) + 1 : ℂ)⁻¹) * (Real.log y : ℂ) +
          (1 : ℂ) / ((2 * (k + 1) + 1 : ℕ) : ℂ) ^ 2 -
          (y : ℂ) ^ (-(2 * (k + 1) + 1 : ℤ)) / ((2 * (k + 1) + 1 : ℕ) : ℂ) ^ 2 := by
    intro k
    set m : ℕ := 2 * (k + 1) + 1
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub_int : Integrable (fun t : ℝ ↦ (w t + (2 * (k + 1) : ℂ))⁻¹ * K t) volume := by
      simpa [sub_neg_eq_add] using integrable_inv_sub_mul_kernel hy0 (α := -(2 * (k + 1) : ℂ))
        (by simp; linarith)
    have hD_split : ∫ t : ℝ, D k t =
        (2 * (k + 1) + 2 : ℂ)⁻¹ * (∫ t : ℝ, K t) -
          ∫ t : ℝ, (w t + (2 * (k + 1) : ℂ))⁻¹ * K t := by
      rw [show D k = fun t : ℝ ↦
          (2 * (k + 1) + 2 : ℂ)⁻¹ * K t - (w t + (2 * (k + 1) : ℂ))⁻¹ * K t from by
        ext t; simp [D, sub_mul], integral_sub (hK_int.const_mul _) hsub_int, integral_const_mul]
    rw [hD_split, mul_sub, ← mul_assoc, mul_comm (2 * (Real.pi : ℂ))⁻¹ _, mul_assoc, h2_eval]
    have hp := perron_inv_sq_sub_eq hy (α := -(m : ℂ)) (by simp; linarith) (neg_ne_zero.mpr hmC)
    have hsub_eq : (fun t : ℝ ↦ (w t + (2 * (k + 1) : ℂ))⁻¹ * K t) =
        fun t : ℝ ↦ (y : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) /
          (((1 : ℂ) + (t : ℂ) * I) ^ 2 * ((1 : ℂ) + (t : ℂ) * I - (-(m : ℂ)))) := by
      ext t
      have hw_eq : w t + (2 * (k + 1) : ℂ) = (1 : ℂ) + (t : ℂ) * I - (-(m : ℂ)) := by
        simp only [w, m]; push_cast; ring
      simp only [K, hw_eq]
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    rw [hsub_eq, hp]
    have hm_pow : (y : ℂ) ^ (-(m : ℂ)) = (y : ℂ) ^ (-(2 * (k + 1) + 1 : ℤ)) := by
      rw [← Complex.cpow_intCast]; congr 1; simp [m]
    have hm_eq : (2 * ((k : ℂ) + 1) + 1) = (m : ℂ) := by simp [m]
    rw [hm_pow, hm_eq]
    field_simp [hmC]; ring
  simp_rw [hD_eval]
  have hsum_k1 : Summable (fun k : ℕ ↦ ((2 * (k + 1) + 2 : ℂ)⁻¹ - (2 * (k + 1) + 1 : ℂ)⁻¹)) :=
    (summable_digamma_tail (1 : ℂ) (by simp)).congr (fun _ ↦ by congr 2; ring)
  have hsum_k3 : Summable
      (fun k : ℕ ↦ (y : ℂ) ^ (-(2 * (k + 1) + 1 : ℤ)) / ((2 * (k + 1) + 1 : ℕ) : ℂ) ^ 2) := by
    refine Summable.of_norm_bounded summable_inv_odd_sq.norm (fun k ↦ ?_)
    rw [norm_div, norm_div, norm_one]
    gcongr
    rw [norm_zpow, Complex.norm_real, Real.norm_of_nonneg hy0.le, zpow_neg]
    exact inv_le_one_of_one_le₀ (one_le_zpow₀ hy (by positivity))
  rw [Summable.tsum_sub ((hsum_k1.mul_right _).add summable_inv_odd_sq) hsum_k3,
    Summable.tsum_add (hsum_k1.mul_right _) summable_inv_odd_sq, tsum_mul_right]

private lemma paired_zeros_fubini_eval {y : ℝ} (hy : 1 ≤ y) :
    Integrable (fun t : ℝ ↦ ∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
      (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) *
        ((((2 : ℂ) + (t : ℂ) * I) - (ρ : ℂ))⁻¹ + (((2 : ℂ) + (t : ℂ) * I) - (1 - (ρ : ℂ)))⁻¹) *
        ((y : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) / ((1 : ℂ) + (t : ℂ) * I) ^ 2)) volume ∧
    (2 * (Real.pi : ℂ))⁻¹ *
      ∫ t : ℝ, (∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
        (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) *
          ((((2 : ℂ) + (t : ℂ) * I) - (ρ : ℂ))⁻¹ +
            (((2 : ℂ) + (t : ℂ) * I) - (1 - (ρ : ℂ)))⁻¹) *
          ((y : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) / ((1 : ℂ) + (t : ℂ) * I) ^ 2)) =
      (∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
          (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) *
            ((y : ℂ) ^ ((ρ : ℂ) - 1) / ((ρ : ℂ) - 1) ^ 2 + (y : ℂ) ^ (-(ρ : ℂ)) / (ρ : ℂ) ^ 2)) -
        (∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
          (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) *
            ((1 : ℂ) / ((ρ : ℂ) - 1) ^ 2 + (1 : ℂ) / (ρ : ℂ) ^ 2)) -
        (∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
          (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) * (((ρ : ℂ) - 1)⁻¹ - (ρ : ℂ)⁻¹)) *
          (Real.log y : ℂ) := by
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  let K : ℝ → ℂ := fun t ↦ (y : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) / ((1 : ℂ) + (t : ℂ) * I) ^ 2
  let w : ℝ → ℂ := fun t ↦ (2 : ℂ) + (t : ℂ) * I
  let Z : Nat.ExplicitPrimeAbundancy.zetaZeroSupport → ℝ → ℂ := fun ρ t ↦
    (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) *
      ((w t - (ρ : ℂ))⁻¹ + (w t - (1 - (ρ : ℂ)))⁻¹) * K t
  have hcount : Countable Nat.ExplicitPrimeAbundancy.zetaZeroSupport :=
    Nat.ExplicitPrimeAbundancy.countable_zetaZeroSupport.to_subtype
  have hZ_meas : ∀ ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
      AEStronglyMeasurable (Z ρ) volume := fun ρ ↦ by
    have hre := Nat.ExplicitPrimeAbundancy.re_pos_and_lt_one_of_zetaEntireCompletion_eq_zero
      (Nat.ExplicitPrimeAbundancy.mem_zetaZeroSupport_iff.mp ρ.2)
    have h1 := integrable_inv_sub_mul_kernel hy0 (α := (ρ : ℂ)) (by linarith)
    have h2 := integrable_inv_sub_mul_kernel hy0 (α := 1 - (ρ : ℂ)) (by simp; linarith)
    have hm := (h1.add h2).const_mul (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ)
    exact hm.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun t ↦ by
      simp only [Z, Pi.add_apply]; ring)
  have hI34 := integrable_one_add_sq_rpow_neg_three_fourths
  have hI34_nn : 0 ≤ ∫ t : ℝ, (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) :=
    integral_nonneg (fun _ ↦ Real.rpow_nonneg (by positivity) _)
  have hZ_top : (∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport, ∫⁻ t : ℝ, ‖Z ρ t‖ₑ) ≠ ⊤ := by
    set C0 : ℝ := 4 * y * (4 : ℝ) ^ (3 / 4 : ℝ); set J0 : ℝ := ∫ t : ℝ, (1 + t ^ 2) ^ (-(3 / 4 : ℝ))
    have hsum_z := Nat.ExplicitPrimeAbundancy.summable_zetaZeroMult_div_norm_rpow
      (p := (3 / 2 : ℝ)) (by norm_num)
    refine tsum_lintegral_ne_top_of_summable
      (b := fun ρ ↦ C0 * ((Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) *
        ‖(ρ : ℂ)‖ ^ (-(3 / 2 : ℝ))) * (3 * J0))
      ((hsum_z.mul_left C0).mul_right (3 * J0)) (fun _ ↦ by positivity) (fun ρ ↦ ?_)
    have hg1 := hI34.comp_sub_right (ρ : ℂ).im; have hg2 := hI34.comp_add_right (ρ : ℂ).im
    have ha12 : Integrable (fun t : ℝ ↦ (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) +
        (1 + (t - (ρ : ℂ).im) ^ 2) ^ (-(3 / 4 : ℝ))) volume := hI34.add hg1
    have hgρ_int : Integrable (fun t : ℝ ↦
        C0 * ((Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-(3 / 2 : ℝ))) *
          ((1 + t ^ 2) ^ (-(3 / 4 : ℝ)) + (1 + (t - (ρ : ℂ).im) ^ 2) ^ (-(3 / 4 : ℝ)) +
            (1 + (t + (ρ : ℂ).im) ^ 2) ^ (-(3 / 4 : ℝ)))) volume := (ha12.add hg2).const_mul _
    have hle := lintegral_enorm_le_of_integrable_bound hgρ_int
      (fun t ↦ norm_paired_zero_integrand_le hy ρ t)
    have hint_gρ : ∫ t : ℝ,
        C0 * ((Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-(3 / 2 : ℝ))) *
          ((1 + t ^ 2) ^ (-(3 / 4 : ℝ)) + (1 + (t - (ρ : ℂ).im) ^ 2) ^ (-(3 / 4 : ℝ)) +
            (1 + (t + (ρ : ℂ).im) ^ 2) ^ (-(3 / 4 : ℝ))) =
        C0 * ((Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-(3 / 2 : ℝ))) *
          (3 * J0) := by
      rw [integral_const_mul, integral_add ha12 hg2, integral_add hI34 hg1,
        integral_sub_right_eq_self (fun t : ℝ ↦ (1 + t ^ 2) ^ (-(3 / 4 : ℝ))) (ρ : ℂ).im,
        integral_add_right_eq_self (fun t : ℝ ↦ (1 + t ^ 2) ^ (-(3 / 4 : ℝ))) (ρ : ℂ).im]; ring
    rwa [hint_gρ] at hle
  refine ⟨integrable_tsum_of_lintegral_ne_top hZ_meas hZ_top, ?_⟩
  rw [MeasureTheory.integral_tsum hZ_meas hZ_top, ← tsum_mul_left]
  have hZ_eval : ∀ ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
      (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, Z ρ t =
        (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) *
            ((y : ℂ) ^ ((ρ : ℂ) - 1) / ((ρ : ℂ) - 1) ^ 2 + (y : ℂ) ^ (-(ρ : ℂ)) / (ρ : ℂ) ^ 2) -
          (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) *
            ((1 : ℂ) / ((ρ : ℂ) - 1) ^ 2 + (1 : ℂ) / (ρ : ℂ) ^ 2) -
          ((Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) *
            (((ρ : ℂ) - 1)⁻¹ - (ρ : ℂ)⁻¹)) * (Real.log y : ℂ) := by
    intro ρ
    have hre := Nat.ExplicitPrimeAbundancy.re_pos_and_lt_one_of_zetaEntireCompletion_eq_zero
      (Nat.ExplicitPrimeAbundancy.mem_zetaZeroSupport_iff.mp ρ.2)
    have him := Nat.ExplicitPrimeAbundancy.im_ne_zero_of_zetaEntireCompletion_eq_zero
      (Nat.ExplicitPrimeAbundancy.mem_zetaZeroSupport_iff.mp ρ.2)
    have hρ_ne : (ρ : ℂ) ≠ 0 := by intro h; simp [h] at him
    have hρ1_ne : (ρ : ℂ) - 1 ≠ 0 := by
      intro h; have h' := congr_arg Complex.im h
      simp only [sub_im, one_im, zero_im, sub_zero] at h'; exact him h'
    have hi1 := integrable_inv_sub_mul_kernel hy0 (α := (ρ : ℂ)) (by linarith)
    have hi2 := integrable_inv_sub_mul_kernel hy0 (α := 1 - (ρ : ℂ)) (by simp; linarith)
    have hZ_split : ∫ t : ℝ, Z ρ t = (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) *
        ((∫ t : ℝ, (w t - (ρ : ℂ))⁻¹ * K t) + (∫ t : ℝ, (w t - (1 - (ρ : ℂ)))⁻¹ * K t)) := by
      rw [show Z ρ = fun t : ℝ ↦ (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) *
          ((w t - (ρ : ℂ))⁻¹ * K t + (w t - (1 - (ρ : ℂ)))⁻¹ * K t) from by ext t; simp [Z]; ring,
        integral_const_mul, integral_add hi1 hi2]
    rw [hZ_split, ← mul_assoc, mul_comm (2 * (Real.pi : ℂ))⁻¹ _, mul_assoc, mul_add]
    have hp1 := perron_inv_sq_sub_eq hy (α := (ρ : ℂ) - 1) (by simp; linarith) hρ1_ne
    have hp2 := perron_inv_sq_sub_eq hy (α := -(ρ : ℂ)) (by simp; linarith) (neg_ne_zero.mpr hρ_ne)
    have h1_eq : (fun t : ℝ ↦ (w t - (ρ : ℂ))⁻¹ * K t) =
        fun t : ℝ ↦ (y : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) /
          (((1 : ℂ) + (t : ℂ) * I) ^ 2 * ((1 : ℂ) + (t : ℂ) * I - ((ρ : ℂ) - 1))) := by
      ext t
      simp only [K, show w t - (ρ : ℂ) = (1 : ℂ) + (t : ℂ) * I - ((ρ : ℂ) - 1) by simp [w]; ring]
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    have h2_eq : (fun t : ℝ ↦ (w t - (1 - (ρ : ℂ)))⁻¹ * K t) =
        fun t : ℝ ↦ (y : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) /
          (((1 : ℂ) + (t : ℂ) * I) ^ 2 * ((1 : ℂ) + (t : ℂ) * I - (-(ρ : ℂ)))) := by
      ext t
      simp only [K, show w t - (1 - (ρ : ℂ)) = (1 : ℂ) + (t : ℂ) * I - (-(ρ : ℂ)) by
        simp [w]; ring]
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    rw [h1_eq, h2_eq, hp1, hp2]; field_simp [hρ_ne, hρ1_ne]; ring
  simp_rw [hZ_eval]
  rw [Summable.tsum_sub ((summable_zetaZero_y_div_sq hy).sub summable_zetaZero_inv_sq)
    (summable_zetaZero_inv_sub.mul_right _),
    Summable.tsum_sub (summable_zetaZero_y_div_sq hy) summable_zetaZero_inv_sq, tsum_mul_right]

/-- Unconditional vertical-line Hadamard--Gauss explicit expansion for $L_2(y)$ for all $y \ge 1$.
Evaluating the coefficient of $\log y$ and the constant term at $w = 1$ yields the final explicit
formula in terms of $\gamma$ and the Stieltjes constant. -/
theorem vonMangoldtLogSum_eq_hadamard_series {y : ℝ} (hy : 1 ≤ y) :
    (vonMangoldtLogSum y : ℂ) =
      (((Real.log y) ^ 2 / 2 : ℝ) : ℂ) +
        (((1 / 2 : ℂ) - (Real.eulerMascheroniConstant : ℂ) / 2 - (Real.log Real.pi : ℂ) / 2) +
          (∑' k : ℕ, ((2 * (k + 1) + 2 : ℂ)⁻¹ - (2 * (k + 1) + 1 : ℂ)⁻¹)) +
          (1 / 2 : ℂ) * ∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
            (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) *
              (((ρ : ℂ) - 1)⁻¹ - (ρ : ℂ)⁻¹)) * (Real.log y : ℂ) +
        ((∑' k : ℕ, (1 : ℂ) / ((2 * (k + 1) + 1 : ℕ) : ℂ) ^ 2) +
          (1 / 2 : ℂ) * ∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
            (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) *
              ((1 : ℂ) / ((ρ : ℂ) - 1) ^ 2 + (1 : ℂ) / (ρ : ℂ) ^ 2)) -
        (∑' k : ℕ, (y : ℂ) ^ (-(2 * (k + 1) + 1 : ℤ)) / ((2 * (k + 1) + 1 : ℕ) : ℂ) ^ 2) -
        (1 / 2 : ℂ) * ∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
          (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) *
            ((y : ℂ) ^ ((ρ : ℂ) - 1) / ((ρ : ℂ) - 1) ^ 2 + (y : ℂ) ^ (-(ρ : ℂ)) / (ρ : ℂ) ^ 2) := by
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  set c0 : ℂ := (1 / 2 : ℂ) - (Real.eulerMascheroniConstant : ℂ) / 2 - (Real.log Real.pi : ℂ) / 2
  let K : ℝ → ℂ := fun t ↦ (y : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) / ((1 : ℂ) + (t : ℂ) * I) ^ 2
  let w : ℝ → ℂ := fun t ↦ (2 : ℂ) + (t : ℂ) * I
  have hK_int : Integrable K volume := integrable_perron_kernel hy0
  have hterm1_int : Integrable (fun t : ℝ ↦ (w t - 1)⁻¹ * K t) volume :=
    integrable_inv_sub_mul_kernel hy0 (α := (1 : ℂ)) (by simp)
  obtain ⟨hD_int, hD_eq⟩ := digamma_tail_fubini_eval hy
  obtain ⟨hZ_int, hZ_eq⟩ := paired_zeros_fubini_eval hy
  rw [vonMangoldtLogSum_eq_vertical_integral hy]
  have hpoint : ∀ t : ℝ, (-logDeriv riemannZeta (w t)) * K t =
      ((w t - 1)⁻¹ * K t + c0 * K t +
        ∑' k : ℕ, ((2 * (k + 1) + 2 : ℂ)⁻¹ - (w t + (2 * (k + 1) : ℂ))⁻¹) * K t) -
        (1 / 2 : ℂ) * (∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
          (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) *
            ((w t - (ρ : ℂ))⁻¹ + (w t - (1 - (ρ : ℂ)))⁻¹) * K t) := fun t ↦ by
    have hw_ne1 : w t ≠ 1 := by intro h; have := congr_arg Complex.re h; simp [w] at this
    rw [neg_logDeriv_riemannZeta_eq_hadamard_gauss (by simp [w]) hw_ne1
      (riemannZeta_ne_zero_of_one_le_re (by simp [w]))]
    simp only [tsum_mul_right]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpoint)]
  have ha1 : Integrable (fun t : ℝ ↦ (w t - 1)⁻¹ * K t + c0 * K t) volume :=
    hterm1_int.add (hK_int.const_mul c0)
  have ha2 : Integrable (fun t : ℝ ↦ (w t - 1)⁻¹ * K t + c0 * K t +
      ∑' k : ℕ, ((2 * (k + 1) + 2 : ℂ)⁻¹ - (w t + (2 * (k + 1) : ℂ))⁻¹) * K t) volume :=
    ha1.add hD_int
  have hZ_int' : Integrable (fun t : ℝ ↦ (1 / 2 : ℂ) *
      ∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
        (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) *
          ((w t - (ρ : ℂ))⁻¹ + (w t - (1 - (ρ : ℂ)))⁻¹) * K t) volume :=
    hZ_int.const_mul (1 / 2 : ℂ)
  rw [integral_sub ha2 hZ_int', integral_add ha1 hD_int,
    integral_add hterm1_int (hK_int.const_mul c0), integral_const_mul, integral_const_mul]
  have h1_eval : (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, (w t - 1)⁻¹ * K t =
      (((Real.log y) ^ 2 / 2 : ℝ) : ℂ) := by
    have heq : (fun t : ℝ ↦ (w t - 1)⁻¹ * K t) =
        fun t : ℝ ↦ (y : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) / ((1 : ℂ) + (t : ℂ) * I) ^ 3 := by
      ext t
      simp only [K, show w t - 1 = (1 : ℂ) + (t : ℂ) * I by simp [w]; ring]
      rw [div_eq_mul_inv, div_eq_mul_inv, show ((1 : ℂ) + (t : ℂ) * I) ^ 3 =
        ((1 : ℂ) + (t : ℂ) * I) ^ 2 * ((1 : ℂ) + (t : ℂ) * I) by ring, mul_inv]; ring
    rw [heq]; exact perron_inv_cube_eq_half_sq_log hy
  have h2_eval : (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, K t = (Real.log y : ℂ) := by
    rw [← Real.posLog_eq_log (by rw [abs_of_pos hy0]; exact hy)]; exact perron_inv_sq_eq_posLog hy0
  rw [mul_sub, mul_add, mul_add, h1_eval, ← mul_assoc, mul_comm (2 * (Real.pi : ℂ))⁻¹ c0,
    mul_assoc, h2_eval, hD_eq, ← mul_assoc, mul_comm (2 * (Real.pi : ℂ))⁻¹ (1 / 2 : ℂ),
    mul_assoc, hZ_eq]
  ring

end PaperLib.ArithmeticFunction
