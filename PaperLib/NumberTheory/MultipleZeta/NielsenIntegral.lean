module

public import PaperLib.Combinatorics.Enumerative.Stirling
public import PaperLib.NumberTheory.MultipleZeta.EulerSum
public import PaperLib.NumberTheory.MultipleZeta.MultiplePolylog

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Nielsen Polylogarithm Integral Representation and Stirling Expansions

This module establishes the Stirling-number bridge between unsigned Stirling numbers of the first
kind and repeated-unit multiple harmonic numbers, derives the Stirling power series expansion of
the Nielsen generalized polylogarithm $S_{m, p}(z) = \mathrm{Li}_{m + 1, \{1\}^{p - 1}}(z)$ on
the closed unit disk $\|z\| \le 1$, proves Bochner integrability and Nielsen's logarithmic integral
representation
$$S_{m, p}(z) = \frac{1}{(m - 1)!\, p!} \int_0^1
  \frac{(-\log t)^{m - 1} (-\log(1 - t z))^p}{t}\, dt,$$
extracts the real-argument specialization for $x \in [-1, 1]$, and records boundary evaluations at
$z = \pm 1$ in terms of multiple zeta values, alternating Euler sums, and $\pi^2$.

## Main declarations

- `Nat.stirlingFirst_eq_factorial_mul_multipleHarmonicUnit`: identity
  $\genfrac{[}{]}{0pt}{}{j}{p} = (j - 1)!\, H_{j - 1}^{[p - 1]}$ for $j, p \ge 1$
- `MultipleZeta.summable_norm_stirlingFirst_mul_pow_div_factorial_mul_pow`,
  `MultipleZeta.hasSum_stirlingFirst_mul_pow_div_factorial_mul_pow`: absolute summability and
  Stirling series representation of $S_{m, p}(z)$ for $m, p \ge 1$ and $\|z\| \le 1$
- `MultipleZeta.integrableOn_nielsenPolylog_integrand`, `MultipleZeta.nielsenPolylog_eq_integral`,
  `MultipleZeta.nielsenPolylog_eq_integral_ofReal`: Bochner integrability and Nielsen's
  logarithmic integral formulas for complex $\|z\| \le 1$ and real $x \in [-1, 1]$
- `MultipleZeta.nielsenPolylog_one_eq_multipleZeta`,
  `MultipleZeta.nielsenPolylog_neg_one_eq_eulerSum`, `MultipleZeta.nielsenPolylog_one_one_one`,
  `MultipleZeta.nielsenPolylog_one_one_neg_one`: boundary evaluations at $\pm 1$ and explicit
  dilogarithm witnesses $S_{1, 1}(1) = \pi^2 / 6$ and $S_{1, 1}(-1) = -\pi^2 / 12$
-/

public section

namespace Nat

/-- Identity relating unsigned Stirling numbers of the first kind and repeated-unit multiple
harmonic numbers: for all $j \ge 1$ and $p \ge 1$,
$\genfrac{[}{]}{0pt}{}{j}{p} = (j - 1)!\, H_{j - 1}^{[p - 1]}$. -/
theorem stirlingFirst_eq_factorial_mul_multipleHarmonicUnit {j p : ℕ}
    (hj : 1 ≤ j) (hp : 1 ≤ p) :
    (Nat.stirlingFirst j p : ℝ) =
      ((j - 1).factorial : ℝ) * MultipleZeta.multipleHarmonicUnit (j - 1) (p - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  clear hj hp
  simp only [Nat.add_one_sub_one]
  induction n generalizing r with
  | zero =>
    cases r with
    | zero =>
      rw [Nat.stirlingFirst_self, MultipleZeta.multipleHarmonicUnit_zero_right]
      norm_num
    | succ r =>
      rw [Nat.stirlingFirst_eq_zero_of_lt (by omega : 1 < r + 2),
        MultipleZeta.multipleHarmonicUnit_zero_left_succ, Nat.cast_zero, mul_zero]
  | succ n ih =>
    cases r with
    | zero =>
      rw [Nat.stirlingFirst_one_right, MultipleZeta.multipleHarmonicUnit_zero_right, mul_one]
    | succ r =>
      rw [Nat.stirlingFirst_succ_succ (n + 1) (r + 1), Nat.cast_add, Nat.cast_mul, ih (r + 1),
        ih r, MultipleZeta.multipleHarmonicUnit_succ_succ, Nat.factorial_succ n]
      push_cast
      have hn : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
      field_simp [hn]

end Nat

namespace MultipleZeta

open MeasureTheory Set
open scoped ENNReal

section NielsenSeries

private lemma stirlingFirst_term_eq_multipleHarmonicUnit_term (m p' j : ℕ) (z : ℂ) :
    (Nat.stirlingFirst (j + (p' + 1)) (p' + 1) : ℂ) * z ^ (j + (p' + 1)) /
        (((j + (p' + 1)).factorial : ℂ) * ((j + (p' + 1) : ℕ) : ℂ) ^ m) =
      (multipleHarmonicUnit (j + p') p' : ℂ) * z ^ (j + p' + 1) /
        (((j + p' : ℕ) + 1 : ℂ) ^ (m + 1)) := by
  have hst : (Nat.stirlingFirst (j + (p' + 1)) (p' + 1) : ℝ) =
      ((j + p').factorial : ℝ) * multipleHarmonicUnit (j + p') p' := by
    simpa [Nat.add_sub_cancel] using Nat.stirlingFirst_eq_factorial_mul_multipleHarmonicUnit
      (by omega : 1 ≤ j + (p' + 1)) (by omega : 1 ≤ p' + 1)
  have hstC : (Nat.stirlingFirst (j + (p' + 1)) (p' + 1) : ℂ) =
      ((j + p').factorial : ℂ) * (multipleHarmonicUnit (j + p') p' : ℂ) := by
    exact_mod_cast hst
  have hfac : ((j + (p' + 1)).factorial : ℂ) =
      ((j + p' : ℕ) + 1 : ℂ) * ((j + p').factorial : ℂ) := by
    rw [show j + (p' + 1) = (j + p') + 1 by omega, Nat.factorial_succ]
    push_cast
    ring
  have hfac_ne : ((j + p').factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + p'))
  have hjp_ne : ((j + p' : ℕ) + 1 : ℂ) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero (j + p')
  have hpow : ((j + (p' + 1) : ℕ) : ℂ) ^ m = ((j + p' : ℕ) + 1 : ℂ) ^ m := by
    push_cast
    ring_nf
  have hexp : z ^ (j + (p' + 1)) = z ^ (j + p' + 1) := by ring_nf
  rw [hstC, hfac, hpow, hexp, pow_succ' ((j + p' : ℕ) + 1 : ℂ) m]
  field_simp [hfac_ne, hjp_ne]

/-- Absolute summability of the Stirling power series representing `MultipleZeta.nielsenPolylog`
for $m \ge 1$, $p \ge 1$, and $\|z\| \le 1$. -/
theorem summable_norm_stirlingFirst_mul_pow_div_factorial_mul_pow
    {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable (fun j : ℕ ↦
      ‖(Nat.stirlingFirst (j + p) p : ℂ) * z ^ (j + p) /
        (((j + p).factorial : ℂ) * ((j + p : ℕ) : ℂ) ^ m)‖) := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  have hsum := (summable_norm_multipleHarmonicUnit_mul_pow_div_pow (k := m + 1)
    (Or.inl ⟨by omega, hz⟩) p').comp_injective (add_left_injective p')
  refine hsum.congr fun j ↦ ?_
  dsimp only [Function.comp_def]
  rw [stirlingFirst_term_eq_multipleHarmonicUnit_term m p' j z]

/-- Stirling power series expansion of the Nielsen polylogarithm: for $m \ge 1$, $p \ge 1$, and
$\|z\| \le 1$,
$$S_{m, p}(z) = \sum_{j=0}^\infty \genfrac{[}{]}{0pt}{}{j + p}{p}
  \frac{z^{j + p}}{(j + p)!\, (j + p)^m}.$$ -/
theorem hasSum_stirlingFirst_mul_pow_div_factorial_mul_pow
    {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun j : ℕ ↦
      (Nat.stirlingFirst (j + p) p : ℂ) * z ^ (j + p) /
        (((j + p).factorial : ℂ) * ((j + p : ℕ) : ℂ) ^ m))
      (nielsenPolylog m p z) := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  have hsum : HasSum (fun n : ℕ ↦
      (multipleHarmonicUnit n p' : ℂ) * z ^ (n + 1) / ((n + 1 : ℂ) ^ (m + 1)))
      (nielsenPolylog m (p' + 1) z) := by
    rw [nielsenPolylog_succ_right, multiplePolylog_cons_replicate_one (Or.inl ⟨by omega, hz⟩) p']
    exact (summable_multipleHarmonicUnit_mul_pow_div_pow (Or.inl ⟨by omega, hz⟩) p').hasSum
  have hshift := (hasSum_nat_add_iff' p').mpr hsum
  have hzero : ∑ i ∈ Finset.range p',
      (multipleHarmonicUnit i p' : ℂ) * z ^ (i + 1) / ((i + 1 : ℂ) ^ (m + 1)) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [multipleHarmonicUnit_eq_zero_of_lt (Finset.mem_range.mp hi), Complex.ofReal_zero, zero_mul,
      zero_div]
  rw [hzero, sub_zero] at hshift
  refine hshift.congr_fun fun j ↦ ?_
  exact stirlingFirst_term_eq_multipleHarmonicUnit_term m p' j z

end NielsenSeries

section NielsenIntegral

private lemma integrable_tsum_of_summable_integral_norm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : ℕ → α → ℂ}
    (hF_int : ∀ n, Integrable (F n) μ)
    (hF_sum : Summable fun n ↦ ∫ a, ‖F n a‖ ∂μ) :
    Integrable (fun a ↦ ∑' n, F n a) μ := by
  have hmeas : AEStronglyMeasurable (fun a ↦ ∑' n, F n a) μ :=
    aestronglyMeasurable_iff_aemeasurable.mpr <|
      AEMeasurable.tsum fun n ↦ (hF_int n).1.aemeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hle : (∫⁻ a, ‖∑' n, F n a‖ₑ ∂μ) ≤ ∑' n, ∫⁻ a, ‖F n a‖ₑ ∂μ := by
    calc
      (∫⁻ a, ‖∑' n, F n a‖ₑ ∂μ) ≤ ∫⁻ a, ∑' n, ‖F n a‖ₑ ∂μ :=
        lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm
      _ = ∑' n, ∫⁻ a, ‖F n a‖ₑ ∂μ :=
        lintegral_tsum fun n ↦ (hF_int n).1.eNorm
  refine lt_of_le_of_lt hle ?_
  have heq : ∀ n : ℕ, ∫⁻ a, ‖F n a‖ₑ ∂μ = ENNReal.ofReal (∫ a, ‖F n a‖ ∂μ) :=
    fun n ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hF_int n)).symm
  simp_rw [heq,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_sum]
  exact ENNReal.ofReal_lt_top

private lemma hasSum_stirlingFirst_mul_pow_div_factorial (p : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun j : ℕ ↦
      (Nat.stirlingFirst (j + p) p : ℂ) * w ^ (j + p) / ((j + p).factorial : ℂ))
      ((-Complex.log (1 - w)) ^ p / (p.factorial : ℂ)) := by
  have hw_neg : ‖-w‖ < 1 := by simpa only [norm_neg] using hw
  have hlog := (Complex.hasSum_signedStirlingFirst_div_factorial p hw_neg).mul_left ((-1 : ℂ) ^ p)
  have hlim : (-1 : ℂ) ^ p * (Complex.log (1 + -w) ^ p / (p.factorial : ℂ)) =
      (-Complex.log (1 - w)) ^ p / (p.factorial : ℂ) := by
    rw [mul_div_assoc', ← mul_pow, neg_one_mul, ← sub_eq_add_neg]
  rw [hlim] at hlog
  have hrew : HasSum (fun n : ℕ ↦ (Nat.stirlingFirst n p : ℂ) * w ^ n / (n.factorial : ℂ))
      ((-Complex.log (1 - w)) ^ p / (p.factorial : ℂ)) := by
    refine hlog.congr_fun fun n ↦ ?_
    by_cases hnp : n < p
    · rw [Nat.signedStirlingFirst_eq_zero_of_lt hnp, Nat.stirlingFirst_eq_zero_of_lt hnp]
      simp
    · have hpn : p ≤ n := Nat.le_of_not_lt hnp
      rw [Nat.signedStirlingFirst_def]
      have hsign : (-1 : ℂ) ^ p * ((-1 : ℂ) ^ (n - p) * (-1 : ℂ) ^ n) = 1 := by
        rw [← pow_add, ← pow_add, show p + (n - p + n) = 2 * n by omega, pow_mul]
        norm_num
      have hneg : (-w) ^ n = (-1 : ℂ) ^ n * w ^ n := by
        rw [← neg_one_mul, mul_pow]
      push_cast
      rw [hneg]
      symm
      calc
        (-1 : ℂ) ^ p * (((-1 : ℂ) ^ (n - p) * (Nat.stirlingFirst n p : ℂ)) *
            ((-1 : ℂ) ^ n * w ^ n) / (n.factorial : ℂ))
            = ((-1 : ℂ) ^ p * ((-1 : ℂ) ^ (n - p) * (-1 : ℂ) ^ n)) *
                ((Nat.stirlingFirst n p : ℂ) * w ^ n / (n.factorial : ℂ)) := by ring
        _ = (Nat.stirlingFirst n p : ℂ) * w ^ n / (n.factorial : ℂ) := by
            rw [hsign, one_mul]
  have hshift := (hasSum_nat_add_iff' p).mpr hrew
  have hzero : ∑ i ∈ Finset.range p,
      (Nat.stirlingFirst i p : ℂ) * w ^ i / (i.factorial : ℂ) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Nat.stirlingFirst_eq_zero_of_lt (Finset.mem_range.mp hi), Nat.cast_zero, zero_mul,
      zero_div]
  rwa [hzero, sub_zero] at hshift

private lemma image_exp_neg_Ioi : (fun u : ℝ ↦ Real.exp (-u)) '' Ioi 0 = Ioo 0 1 := by
  ext t
  simp only [mem_image, mem_Ioi, mem_Ioo]
  exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩,
    fun ⟨h0, h1⟩ ↦ ⟨-Real.log t, neg_pos.mpr (Real.log_neg h0 h1),
      by rw [neg_neg, Real.exp_log h0]⟩⟩

private lemma hasDerivWithinAt_exp_neg_Ioi : ∀ u ∈ Ioi (0 : ℝ),
    HasDerivWithinAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) (Ioi 0) u :=
  fun u _ ↦ (((hasDerivAt_neg u).exp).congr_deriv (by ring)).hasDerivWithinAt

private lemma integrableOn_exp_neg_mul_pow (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ k) (Ioi 0) := by
  simpa only [add_sub_cancel_right, Real.rpow_natCast] using
    Real.GammaIntegral_convergent (s := (k : ℝ) + 1) (by positivity)

private lemma integrableOn_Ioi_pow_mul_exp_neg_mul (k : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun u : ℝ ↦ u ^ k * Real.exp (-(b * u))) (Ioi 0) := by
  have hcomp := (integrableOn_Ioi_comp_mul_left_iff
    (fun x : ℝ ↦ Real.exp (-x) * x ^ k) 0 hb).mpr
    (by simpa only [mul_zero] using integrableOn_exp_neg_mul_pow k)
  refine IntegrableOn.congr_fun (hcomp.const_mul (b ^ k)⁻¹) (fun u _ ↦ ?_) measurableSet_Ioi
  rw [mul_pow, ← mul_assoc, mul_comm ((b ^ k)⁻¹), mul_assoc,
    inv_mul_cancel_left₀ (pow_ne_zero k hb.ne'), mul_comm]

private lemma integral_Ioi_pow_mul_exp_neg_mul (k : ℕ) {b : ℝ} (hb : 0 < b) :
    (∫ u in Ioi (0 : ℝ), u ^ k * Real.exp (-(b * u))) = (Nat.factorial k : ℝ) / b ^ (k + 1) := by
  have hgamma : (∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ k) = (k.factorial : ℝ) := by
    simpa only [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, Real.rpow_natCast] using
      (Real.Gamma_eq_integral (s := (k : ℝ) + 1) (by positivity)).symm
  rw [setIntegral_congr_fun measurableSet_Ioi (fun u _ ↦ by
      dsimp only
      rw [mul_pow, ← mul_assoc, mul_comm ((b ^ k)⁻¹), mul_assoc,
        inv_mul_cancel_left₀ (pow_ne_zero k hb.ne'), mul_comm] :
      EqOn _ (fun u : ℝ ↦ (b ^ k)⁻¹ * (Real.exp (-(b * u)) * (b * u) ^ k)) (Ioi 0)),
    MeasureTheory.integral_const_mul,
    MeasureTheory.integral_comp_mul_left_Ioi (fun x : ℝ ↦ Real.exp (-x) * x ^ k) 0 hb,
    mul_zero, smul_eq_mul, hgamma, pow_succ, div_eq_mul_inv, mul_inv]
  ring

private noncomputable def nielsenExpTerm (m p : ℕ) (z : ℂ) (j : ℕ) (u : ℝ) : ℂ :=
  ((Nat.stirlingFirst (j + p) p : ℂ) * z ^ (j + p) / ((j + p).factorial : ℂ)) *
    ((u ^ (m - 1) * Real.exp (-(((j + p : ℕ) : ℝ) * u)) : ℝ) : ℂ)

private lemma integrableOn_nielsenExpTerm {m p : ℕ} (hp : 1 ≤ p) (z : ℂ) (j : ℕ) :
    IntegrableOn (nielsenExpTerm m p z j) (Ioi 0) :=
  ((integrableOn_Ioi_pow_mul_exp_neg_mul (m - 1)
    (by positivity : (0 : ℝ) < ((j + p : ℕ) : ℝ))).ofReal).const_mul _

private lemma integral_nielsenExpTerm {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (z : ℂ) (j : ℕ) :
    (∫ u in Ioi (0 : ℝ), nielsenExpTerm m p z j u) =
      ((m - 1).factorial : ℂ) * ((Nat.stirlingFirst (j + p) p : ℂ) * z ^ (j + p) /
        (((j + p).factorial : ℂ) * ((j + p : ℕ) : ℂ) ^ m)) := by
  have hb : (0 : ℝ) < ((j + p : ℕ) : ℝ) := by positivity
  dsimp only [nielsenExpTerm]
  rw [MeasureTheory.integral_const_mul, integral_complex_ofReal,
    integral_Ioi_pow_mul_exp_neg_mul (m - 1) hb, Nat.sub_add_cancel hm]
  push_cast
  have hjp : ((j + p : ℕ) : ℂ) ^ m ≠ 0 :=
    pow_ne_zero m (Nat.cast_ne_zero.mpr (by omega))
  have hfac : ((j + p).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hjp, hfac]

private lemma integral_norm_nielsenExpTerm {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (z : ℂ) (j : ℕ) :
    (∫ u in Ioi (0 : ℝ), ‖nielsenExpTerm m p z j u‖) =
      ((m - 1).factorial : ℝ) * ‖(Nat.stirlingFirst (j + p) p : ℂ) * z ^ (j + p) /
        (((j + p).factorial : ℂ) * ((j + p : ℕ) : ℂ) ^ m)‖ := by
  have hb : (0 : ℝ) < ((j + p : ℕ) : ℝ) := by positivity
  have hcongr : EqOn (fun u : ℝ ↦ ‖nielsenExpTerm m p z j u‖)
      (fun u : ℝ ↦ ‖(Nat.stirlingFirst (j + p) p : ℂ) * z ^ (j + p) / ((j + p).factorial : ℂ)‖ *
        (u ^ (m - 1) * Real.exp (-(((j + p : ℕ) : ℝ) * u)))) (Ioi 0) := by
    intro u hu
    dsimp only [nielsenExpTerm]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (pow_nonneg (mem_Ioi.mp hu).le _) (Real.exp_pos _).le)]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, MeasureTheory.integral_const_mul,
    integral_Ioi_pow_mul_exp_neg_mul (m - 1) hb, Nat.sub_add_cancel hm]
  have hnorm_pow : ‖((j + p : ℕ) : ℂ) ^ m‖ = ((j + p : ℕ) : ℝ) ^ m := by
    rw [norm_pow, Complex.norm_natCast]
  simp only [norm_div, norm_mul, hnorm_pow]
  ring

private lemma summable_integral_norm_nielsenExpTerm {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable fun j : ℕ ↦ ∫ u in Ioi (0 : ℝ), ‖nielsenExpTerm m p z j u‖ := by
  simp_rw [integral_norm_nielsenExpTerm hm hp z]
  exact (summable_norm_stirlingFirst_mul_pow_div_factorial_mul_pow hm hp hz).mul_left _

private lemma exp_pullback_nielsenIntegrand_eqOn {m p : ℕ} (z : ℂ) (hz : ‖z‖ ≤ 1) :
    EqOn
      (fun u : ℝ ↦ |-Real.exp (-u)| •
        (((-Real.log (Real.exp (-u)) : ℝ) : ℂ) ^ (m - 1) *
          (-Complex.log (1 - (Real.exp (-u) : ℂ) * z)) ^ p / (Real.exp (-u) : ℂ)))
      (fun u : ℝ ↦ (p.factorial : ℂ) * ∑' j : ℕ, nielsenExpTerm m p z j u) (Ioi 0) := by
  intro u hu
  have hexp_pos : 0 < Real.exp (-u) := Real.exp_pos (-u)
  have hexp_lt : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith [mem_Ioi.mp hu])
  have hnorm_lt : ‖(Real.exp (-u) : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hexp_pos.le]
    exact (mul_le_of_le_one_right hexp_pos.le hz).trans_lt hexp_lt
  have hlog := (hasSum_stirlingFirst_mul_pow_div_factorial p hnorm_lt).tsum_eq
  have hp_ne : (p.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hexp_ne : (Real.exp (-u) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hexp_pos.ne'
  have hlog_mul : (-Complex.log (1 - (Real.exp (-u) : ℂ) * z)) ^ p =
      (p.factorial : ℂ) * ∑' j : ℕ,
        (Nat.stirlingFirst (j + p) p : ℂ) * ((Real.exp (-u) : ℂ) * z) ^ (j + p) /
          ((j + p).factorial : ℂ) := by
    rw [hlog]
    field_simp [hp_ne]
  dsimp only
  rw [abs_neg, abs_of_pos hexp_pos, Real.log_exp, neg_neg, Complex.real_smul,
    ← mul_div_assoc, mul_div_cancel_left₀ _ hexp_ne, hlog_mul, mul_left_comm ((u : ℂ) ^ (m - 1)),
    ← tsum_mul_left]
  congr 1
  refine tsum_congr fun j ↦ ?_
  dsimp only [nielsenExpTerm]
  have hexp_pow : (Real.exp (-u) : ℂ) ^ (j + p) =
      ((Real.exp (-(((j + p : ℕ) : ℝ) * u)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  rw [mul_pow, hexp_pow]
  push_cast
  ring

/-- Bochner integrability on $(0, 1)$ of the Nielsen polylogarithm integrand
$t \mapsto (-\log t)^{m - 1} (-\log(1 - t z))^p / t$ for $m \ge 1$, $p \ge 1$, and $\|z\| \le 1$. -/
theorem integrableOn_nielsenPolylog_integrand
    {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    IntegrableOn (fun t : ℝ ↦
      ((-Real.log t : ℝ) : ℂ) ^ (m - 1) * (-Complex.log (1 - (t : ℂ) * z)) ^ p / (t : ℂ))
      (Set.Ioo (0 : ℝ) 1) := by
  have hint_tsum : IntegrableOn (fun u : ℝ ↦ ∑' j : ℕ, nielsenExpTerm m p z j u) (Ioi 0) :=
    integrable_tsum_of_summable_integral_norm
      (fun j ↦ integrableOn_nielsenExpTerm hp z j)
      (summable_integral_norm_nielsenExpTerm hm hp hz)
  have hint_pull : IntegrableOn
      (fun u : ℝ ↦ |-Real.exp (-u)| •
        (((-Real.log (Real.exp (-u)) : ℝ) : ℂ) ^ (m - 1) *
          (-Complex.log (1 - (Real.exp (-u) : ℂ) * z)) ^ p / (Real.exp (-u) : ℂ)))
      (Ioi 0) :=
    IntegrableOn.congr_fun (hint_tsum.const_mul (p.factorial : ℂ))
      (fun _ hu ↦ (exp_pullback_nielsenIntegrand_eqOn z hz hu).symm) measurableSet_Ioi
  rw [← image_exp_neg_Ioi, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    hasDerivWithinAt_exp_neg_Ioi (fun _ _ _ _ h ↦ neg_injective (Real.exp_injective h))]
  exact hint_pull

/-- Nielsen's logarithmic integral representation: for $m \ge 1$, $p \ge 1$, and $\|z\| \le 1$,
$$S_{m, p}(z) = \frac{1}{(m - 1)!\, p!} \int_0^1
  \frac{(-\log t)^{m - 1} (-\log(1 - t z))^p}{t}\, dt.$$ -/
theorem nielsenPolylog_eq_integral
    {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    nielsenPolylog m p z =
      ((((m - 1).factorial * p.factorial : ℕ) : ℂ)⁻¹) *
        ∫ t in Set.Ioo (0 : ℝ) 1,
          ((-Real.log t : ℝ) : ℂ) ^ (m - 1) * (-Complex.log (1 - (t : ℂ) * z)) ^ p / (t : ℂ) := by
  rw [← image_exp_neg_Ioi,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      hasDerivWithinAt_exp_neg_Ioi (fun _ _ _ _ h ↦ neg_injective (Real.exp_injective h)),
    setIntegral_congr_fun measurableSet_Ioi (exp_pullback_nielsenIntegrand_eqOn z hz),
    MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm
      (fun j ↦ integrableOn_nielsenExpTerm hp z j)
      (summable_integral_norm_nielsenExpTerm hm hp hz)]
  simp_rw [integral_nielsenExpTerm hm hp z, tsum_mul_left]
  rw [(hasSum_stirlingFirst_mul_pow_div_factorial_mul_pow hm hp hz).tsum_eq]
  have hm_ne : ((m - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hp_ne : (p.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast
  field_simp [hm_ne, hp_ne]

/-- Real-argument Nielsen logarithmic integral representation: for $m \ge 1$, $p \ge 1$, and
$x \in [-1, 1]$,
$$\mathrm{Re}\, S_{m, p}(x) = \frac{(-1)^{m + p - 1}}{(m - 1)!\, p!} \int_0^1
  \frac{(\log t)^{m - 1} (\log(1 - x t))^p}{t}\, dt.$$ -/
theorem nielsenPolylog_eq_integral_ofReal
    {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (nielsenPolylog m p (x : ℂ)).re =
      (-1 : ℝ) ^ (m + p - 1) / (((m - 1).factorial * p.factorial : ℕ) : ℝ) *
        ∫ t in Set.Ioo (0 : ℝ) 1, Real.log t ^ (m - 1) * Real.log (1 - x * t) ^ p / t := by
  have hz : ‖(x : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr hx
  have hC := nielsenPolylog_eq_integral hm hp hz
  have hcongr : EqOn
      (fun t : ℝ ↦
        ((-Real.log t : ℝ) : ℂ) ^ (m - 1) * (-Complex.log (1 - (t : ℂ) * (x : ℂ))) ^ p / (t : ℂ))
      (fun t : ℝ ↦ Complex.ofReal ((-1 : ℝ) ^ (m + p - 1) *
        (Real.log t ^ (m - 1) * Real.log (1 - x * t) ^ p / t)))
      (Ioo 0 1) := by
    intro t ht
    have hxt_lt : x * t < 1 := by
      calc
        x * t ≤ 1 * t := mul_le_mul_of_nonneg_right hx.2 ht.1.le
        _ = t := one_mul t
        _ < 1 := ht.2
    have hsub : 1 - (t : ℂ) * (x : ℂ) = ((1 - x * t : ℝ) : ℂ) := by
      push_cast
      ring
    have hlog : Complex.log (1 - (t : ℂ) * (x : ℂ)) = (Real.log (1 - x * t) : ℂ) := by
      rw [hsub, ← Complex.ofReal_log (by linarith)]
    have hexp : m - 1 + p = m + p - 1 := by omega
    dsimp only
    rw [hlog]
    push_cast
    rw [show (-Real.log t : ℂ) = (-1 : ℂ) * (Real.log t : ℂ) by ring,
      show (-((Real.log (1 - x * t) : ℝ) : ℂ)) = (-1 : ℂ) * (Real.log (1 - x * t) : ℂ) by ring,
      mul_pow, mul_pow, ← hexp, pow_add]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_complex_ofReal,
    MeasureTheory.integral_const_mul] at hC
  have hC_real : nielsenPolylog m p (x : ℂ) =
      ((((-1 : ℝ) ^ (m + p - 1) / (((m - 1).factorial * p.factorial : ℕ) : ℝ) *
        ∫ t in Set.Ioo (0 : ℝ) 1,
          Real.log t ^ (m - 1) * Real.log (1 - x * t) ^ p / t : ℝ) : ℂ)) := by
    rw [hC]
    push_cast
    ring
  rw [hC_real, Complex.ofReal_re]

end NielsenIntegral

section SpecialValues

/-- Boundary evaluation at $z = 1$: for $p \ge 1$,
$S_{m, p}(1) = \zeta(m + 1, \{1\}^{p - 1})$. -/
theorem nielsenPolylog_one_eq_multipleZeta {m p : ℕ} (hp : 1 ≤ p) :
    nielsenPolylog m p 1 = (multipleZeta ((m + 1) :: List.replicate (p - 1) 1) : ℂ) := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  rw [Nat.add_one_sub_one, nielsenPolylog_succ_right, multiplePolylog_one]

/-- Boundary evaluation at $z = -1$: for $m \ge 1$ and $p \ge 1$,
$S_{m, p}(-1) = \zeta(\overline{m + 1}, \{1\}^{p - 1})$. -/
theorem nielsenPolylog_neg_one_eq_eulerSum {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) :
    nielsenPolylog m p (-1) =
      (eulerSum (SignedIndex.ofNeg (by omega : 1 ≤ m + 1) ::
        List.replicate (p - 1) (.pos 1)) : ℂ) := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  rw [Nat.add_one_sub_one, nielsenPolylog_succ_right, multiplePolylog_cons]
  let s : List SignedIndex :=
    SignedIndex.ofNeg (by omega : 1 ≤ m + 1) :: List.replicate p' (.pos 1)
  have hhead : ∀ hne : s ≠ [], 2 ≤ (s.head hne).abs := fun _ ↦ by
    dsimp only [s]
    simp only [List.head_cons, SignedIndex.ofNeg_abs]
    omega
  rw [eulerSum_eq_tsum hhead, Complex.ofReal_tsum]
  have hlen1 : ((m + 1) :: List.replicate p' 1).length = p' + 1 := by simp
  have hlen2 : s.length = p' + 1 := by simp [s]
  let e : {n : Fin ((m + 1) :: List.replicate p' 1).length → ℕ // StrictAnti n} ≃
      {k : Fin s.length → ℕ // StrictAnti k} :=
    { toFun := fun n ↦ ⟨fun i ↦ n.1 (i.cast (hlen2.trans hlen1.symm)),
        fun _ _ hij ↦ n.2 hij⟩
      invFun := fun k ↦ ⟨fun i ↦ k.1 (i.cast (hlen1.trans hlen2.symm)),
        fun _ _ hij ↦ k.2 hij⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← e.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [eulerSumTerm_def, Complex.ofReal_prod, ← (finCongr hlen1.symm).prod_comp,
    ← (finCongr hlen2.symm).prod_comp, Fin.prod_univ_succ, Fin.prod_univ_succ]
  have hn0 : n.1 (Fin.cast hlen1.symm 0) = n.1 0 := congrArg n.1 (Fin.ext (by simp))
  have he0 : (e n).1 (Fin.cast hlen2.symm 0) = n.1 0 := congrArg n.1 (Fin.ext (by simp))
  have hhead_term : (-1 : ℂ) ^ (n.1 0 + 1) *
      (1 / ((n.1 ((finCongr hlen1.symm) 0) + 1 : ℂ) ^
        ((m + 1) :: List.replicate p' 1)[(finCongr hlen1.symm) 0])) =
      ((s[(finCongr hlen2.symm) 0].sgn ^
          ((e n).1 ((finCongr hlen2.symm) 0) + 1) /
        (((e n).1 ((finCongr hlen2.symm) 0) + 1 : ℝ) ^
          s[(finCongr hlen2.symm) 0].abs) : ℝ) : ℂ) := by
    simp only [Fin.getElem_fin, finCongr_apply, Fin.val_cast, Fin.val_zero,
      List.getElem_cons_zero, s, SignedIndex.ofNeg_sgn, SignedIndex.ofNeg_abs]
    rw [hn0, he0]
    simp [div_eq_mul_inv]
  rw [← mul_assoc, hhead_term]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hi_val : (e n).1 (Fin.cast hlen2.symm i.succ) = n.1 (Fin.cast hlen1.symm i.succ) := rfl
  simp only [Fin.getElem_fin, finCongr_apply, Fin.val_cast, Fin.val_succ,
    List.getElem_cons_succ, List.getElem_replicate, pow_one, s, SignedIndex.pos_sgn, one_pow,
    SignedIndex.pos_abs, PNat.one_coe, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_add, Complex.ofReal_natCast, hi_val]

/-- Concrete witness at $m = 1, p = 1, z = 1$: $S_{1, 1}(1) = \pi^2 / 6$. -/
theorem nielsenPolylog_one_one_one : nielsenPolylog 1 1 1 = (Real.pi : ℂ) ^ 2 / 6 := by
  rw [nielsenPolylog_one_right, show (1 + 1 : ℕ) = 2 from rfl, ← Complex.ofReal_one,
    multiplePolylog_singleton_ofReal, polylog_two_one]
  push_cast
  rfl

/-- Concrete witness at $m = 1, p = 1, z = -1$: $S_{1, 1}(-1) = -\pi^2 / 12$. -/
theorem nielsenPolylog_one_one_neg_one :
    nielsenPolylog 1 1 (-1) = -((Real.pi : ℂ) ^ 2 / 12) := by
  rw [nielsenPolylog_neg_one_eq_eulerSum le_rfl le_rfl, Nat.sub_self, List.replicate_zero,
    eulerSum_neg_of_two_le (s := 2) le_rfl, Complex.ofReal_mul, ← multiplePolylog_one,
    ← Complex.ofReal_one, multiplePolylog_singleton_ofReal, polylog_two_one]
  norm_num
  ring

end SpecialValues

end MultipleZeta
