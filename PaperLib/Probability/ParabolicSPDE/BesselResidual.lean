module

public import PaperLib.Probability.ParabolicSPDE.BesselCalculus
public import PaperLib.Probability.ParabolicSPDE.BesselHarnack
public import PaperLib.Probability.ParabolicSPDE.BesselKernel
public import PaperLib.Probability.ParabolicSPDE.StochasticHalfKernel
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Residual Kernels, Duality Identities, and Subordination Majorants for Bessel Potentials

For `0 < s < 2`, this module constructs the real Stieltjes residual kernel `P_s`
(`besselResidualKernel`) and the `L¹` duality kernel
`R_s = G_{2 - s}^{(2)} - P_s ⋆ G_{2 - s}^{(2)}` (`besselDualityKernel`), with Fourier symbol
`(1 + 4π²‖ξ‖²)^{s/2} / (2 + 4π²‖ξ‖²)`.

## Main Results

* `real_betaIntegral_eq`, `stieltjes_moment_eq`, `stieltjes_cauchy_integral`: pure-real Stieltjes
  representation of `1 - ((1 + c) / (2 + c))^α` for `α ∈ (0, 1)`.
* `fourier_besselResidualKernel`, `fourier_besselDualityKernel`,
  `besselKernel_conv_besselDualityKernel_ae`: Fourier transforms and resolvent identity
  `G_s ⋆ R_s =ᵐ G_2^{(2)}`.
* `besselDualityKernel_conv_two_sub_laplacian`,
  `besselDualityKernel_conv_heatKernel_two_sub_laplacian`,
  `besselKernel_one_conv_heatKernel_one_sub_laplacian`: exact pointwise duality identities.
-/

@[expose] public section

open MeasureTheory Filter Set Topology TauCeti
open scoped Real FourierTransform Convolution RealInnerProductSpace Laplacian

namespace ProbabilityTheory

section StieltjesIdentity

/-- Integrability of the real Beta integrand `u^(a - 1) * (1 - u)^(b - 1)` on `(0, 1)`. -/
theorem integrableOn_Ioo_beta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ => u ^ (a - 1) * (1 - u) ^ (b - 1)) (Ioo 0 1) volume := by
  have hc : IntervalIntegrable
      (fun u : ℝ => (u : ℂ) ^ ((a : ℂ) - 1) * (1 - (u : ℂ)) ^ ((b : ℂ) - 1)) volume 0 1 :=
    Complex.betaIntegral_convergent (by simpa using ha) (by simpa using hb)
  have hioo : IntegrableOn
      (fun u : ℝ => ((u : ℂ) ^ ((a : ℂ) - 1) * (1 - (u : ℂ)) ^ ((b : ℂ) - 1)).re)
      (Ioo 0 1) volume :=
    (Complex.reCLM.integrable_comp (hc.1.mono_set Ioo_subset_Ioc_self))
  refine hioo.congr_fun (fun u hu => ?_) measurableSet_Ioo
  have h1 : ((u : ℂ) ^ ((a : ℂ) - 1)) = ↑(u ^ (a - 1)) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow hu.1.le]
  have h2 : ((1 - (u : ℂ)) ^ ((b : ℂ) - 1)) = ↑((1 - u) ^ (b - 1)) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
      Complex.ofReal_cpow (sub_nonneg.2 hu.2.le)]
  dsimp only
  rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Real Beta integral identity on `(0, 1)`. -/
theorem real_betaIntegral_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ u in Ioo (0 : ℝ) 1, u ^ (a - 1) * (1 - u) ^ (b - 1) =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  have hc := Complex.betaIntegral_eq_Gamma_mul_div (a : ℂ) (b : ℂ)
    (by simpa using ha) (by simpa using hb)
  have hbeta : Complex.betaIntegral (a : ℂ) (b : ℂ) =
      ((∫ u in Ioo (0 : ℝ) 1, u ^ (a - 1) * (1 - u) ^ (b - 1) : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
      ← Complex.ofReal_sub, ← Complex.ofReal_cpow hu.1.le,
      ← Complex.ofReal_cpow (sub_nonneg.2 hu.2.le), ← Complex.ofReal_mul]
  rw [hbeta, Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_add,
    Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_div] at hc
  exact Complex.ofReal_injective hc

/-- Exact Stieltjes moments for `α ∈ (0, 1)` and `n : ℕ`. -/
theorem stieltjes_moment_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (n : ℕ) :
    (Real.sin (π * α) / π) *
        ∫ u in Ioo (0 : ℝ) 1, u ^ α * (1 - u) ^ ((n : ℝ) - α) =
      (-1 : ℝ) ^ n * Ring.choose α (n + 1) := by
  have hsin : 0 < Real.sin (π * α) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hα0) (by nlinarith [Real.pi_pos])
  have hstep : ∀ k : ℕ,
      ∫ u in Ioo (0 : ℝ) 1, u ^ α * (1 - u) ^ ((k : ℝ) - α) =
        Real.Gamma (α + 1) * Real.Gamma ((k : ℝ) + 1 - α) / Real.Gamma ((k : ℝ) + 2) := by
    intro k
    have h := real_betaIntegral_eq (a := α + 1) (b := (k : ℝ) + 1 - α) (by linarith)
      (by have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith)
    have hsum : α + 1 + ((k : ℝ) + 1 - α) = (k : ℝ) + 2 := by ring
    rw [hsum] at h
    refine (setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_).trans h
    congr 2 <;> ring
  induction n with
  | zero =>
    rw [hstep 0, pow_zero, one_mul, Ring.choose_one_right, Nat.cast_zero, zero_add, zero_add]
    have hG2 : Real.Gamma (2 : ℝ) = 1 := by
      have : (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 := by norm_num
      rw [this, Real.Gamma_nat_eq_factorial]; norm_num
    rw [hG2, div_one, Real.Gamma_add_one hα0.ne', mul_assoc, Real.Gamma_mul_Gamma_one_sub α]
    field_simp [Real.pi_pos.ne', hsin.ne']
  | succ n ih =>
    rw [hstep (n + 1)]
    have hprev := ih
    rw [hstep n] at hprev
    have hn1 : (n : ℝ) + 1 - α ≠ 0 := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith
    have hn2 : (n : ℝ) + 2 ≠ 0 := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; positivity
    have hG2ne : Real.Gamma ((n : ℝ) + 2) ≠ 0 := by
      have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      exact (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hGnum : Real.Gamma (((n + 1 : ℕ) : ℝ) + 1 - α) =
        ((n : ℝ) + 1 - α) * Real.Gamma ((n : ℝ) + 1 - α) := by
      rw [Nat.cast_succ, show (n : ℝ) + 1 + 1 - α = ((n : ℝ) + 1 - α) + 1 by ring,
        Real.Gamma_add_one hn1]
    have hGden : Real.Gamma (((n + 1 : ℕ) : ℝ) + 2) =
        ((n : ℝ) + 2) * Real.Gamma ((n : ℝ) + 2) := by
      rw [Nat.cast_succ, show (n : ℝ) + 1 + 2 = ((n : ℝ) + 2) + 1 by ring,
        Real.Gamma_add_one hn2]
    have hchoose : Ring.choose α (n + 2) =
        ((α - ((n : ℝ) + 1)) / ((n : ℝ) + 2)) * Ring.choose α (n + 1) := by
      rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right,
        Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
        Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_eq_mul, mul_one,
        Nat.factorial_succ, Nat.cast_mul, smul_eq_mul, smul_eq_mul]
      have hf : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      push_cast
      field_simp [hf, hn2]
      ring
    rw [hGnum, hGden, hchoose, pow_succ]
    calc (Real.sin (π * α) / π) * (Real.Gamma (α + 1) *
            (((n : ℝ) + 1 - α) * Real.Gamma ((n : ℝ) + 1 - α)) /
              (((n : ℝ) + 2) * Real.Gamma ((n : ℝ) + 2)))
        = (((n : ℝ) + 1 - α) / ((n : ℝ) + 2)) * ((Real.sin (π * α) / π) *
            (Real.Gamma (α + 1) * Real.Gamma ((n : ℝ) + 1 - α) /
              Real.Gamma ((n : ℝ) + 2))) := by field_simp [hn2, hG2ne]
      _ = (((n : ℝ) + 1 - α) / ((n : ℝ) + 2)) * ((-1 : ℝ) ^ n * Ring.choose α (n + 1)) := by
          rw [hprev]
      _ = (-1 : ℝ) ^ n * -1 * (((α - ((n : ℝ) + 1)) / ((n : ℝ) + 2)) *
            Ring.choose α (n + 1)) := by ring

/-- Pure-real Stieltjes Cauchy integral representation of `1 - ((1 + c) / (2 + c))^α`. -/
theorem stieltjes_cauchy_integral {α c : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 ≤ c) :
    (Real.sin (π * α) / π) *
        ∫ u in Ioo (0 : ℝ) 1, u ^ α * (1 - u) ^ (-α) / (1 + u + c) =
      1 - ((1 + c) / (2 + c)) ^ α := by
  set x : ℝ := (2 + c)⁻¹
  have hx0 : 0 < x := by positivity
  have hx_half : x ≤ 1 / 2 := by
    dsimp only [x]; rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hx1 : x < 1 := hx_half.trans_lt (by norm_num)
  have hbase_int : IntegrableOn (fun u : ℝ => u ^ α * (1 - u) ^ (-α)) (Ioo 0 1) volume := by
    simpa [sub_eq_add_neg] using integrableOn_Ioo_beta (a := α + 1) (b := 1 - α)
      (by linarith) (by linarith)
  set I₀ : ℝ := ∫ u in Ioo (0 : ℝ) 1, u ^ α * (1 - u) ^ (-α)
  have hI₀_nn : 0 ≤ I₀ := setIntegral_nonneg measurableSet_Ioo fun u hu => by
    have hu0 : 0 ≤ u := hu.1.le; have hu1 : 0 ≤ 1 - u := sub_nonneg.2 hu.2.le; positivity
  set F : ℕ → ℝ → ℝ := fun n u => x ^ (n + 1) * (u ^ α * (1 - u) ^ ((n : ℝ) - α))
  have hF_int : ∀ n, IntegrableOn (F n) (Ioo 0 1) volume := fun n => by
    have h := integrableOn_Ioo_beta (a := α + 1) (b := (n : ℝ) + 1 - α) (by linarith)
      (by have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith)
    refine IntegrableOn.congr_fun (h.const_mul (x ^ (n + 1))) (fun u _ => ?_) measurableSet_Ioo
    dsimp only [F]; congr 3 <;> ring
  have hF_norm_le : ∀ n,
      ∫ u in Ioo (0 : ℝ) 1, ‖F n u‖ ≤ (1 / 2 : ℝ) ^ (n + 1) * I₀ := fun n => by
    have hpt : ∀ u ∈ Ioo (0 : ℝ) 1,
        ‖F n u‖ ≤ (1 / 2 : ℝ) ^ (n + 1) * (u ^ α * (1 - u) ^ (-α)) := fun u hu => by
      have hu0 : 0 < u := hu.1
      have hu1 : 0 < 1 - u := sub_pos.2 hu.2
      have h1u_le : 1 - u ≤ 1 := by linarith
      rw [Real.norm_of_nonneg (by dsimp only [F]; positivity)]
      dsimp only [F]
      have hpow : (1 - u) ^ ((n : ℝ) - α) ≤ (1 - u) ^ (-α) := by
        rw [show (n : ℝ) - α = (n : ℝ) + (-α) by ring, Real.rpow_add hu1, Real.rpow_natCast]
        calc (1 - u) ^ n * (1 - u) ^ (-α) ≤ 1 * (1 - u) ^ (-α) :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ hu1.le h1u_le) (by positivity)
          _ = (1 - u) ^ (-α) := one_mul _
      have hxpow : x ^ (n + 1) ≤ (1 / 2 : ℝ) ^ (n + 1) :=
        pow_le_pow_left₀ hx0.le hx_half (n + 1)
      exact mul_le_mul hxpow (mul_le_mul_of_nonneg_left hpow (by positivity))
        (by positivity) (by positivity)
    exact (setIntegral_mono_on (hF_int n).norm (hbase_int.const_mul _) measurableSet_Ioo hpt).trans
      (le_of_eq (integral_const_mul _ _))
  have hF_sum : Summable fun n => ∫ u in Ioo (0 : ℝ) 1, ‖F n u‖ :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hF_norm_le
      ((((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
        (1 / 2 : ℝ)).mul_right I₀).congr fun n => by rw [pow_succ]; ring)
  have hgeom : ∀ u ∈ Ioo (0 : ℝ) 1,
      u ^ α * (1 - u) ^ (-α) / (1 + u + c) = ∑' n : ℕ, F n u := fun u hu => by
    have hu1 : 0 < 1 - u := sub_pos.2 hu.2
    have hu1_lt : 1 - u < 1 := by linarith [hu.1]
    have hr_nn : 0 ≤ (1 - u) * x := mul_nonneg hu1.le hx0.le
    have hr_lt : (1 - u) * x < 1 := by nlinarith
    have hhs := (hasSum_geometric_of_lt_one hr_nn hr_lt).mul_left (x * (u ^ α * (1 - u) ^ (-α)))
    have hval : x * (u ^ α * (1 - u) ^ (-α)) * (1 - (1 - u) * x)⁻¹ =
        u ^ α * (1 - u) ^ (-α) / (1 + u + c) := by
      have hden : 1 - (1 - u) * x = (1 + u + c) * x := by
        dsimp only [x]; field_simp [show (2 : ℝ) + c ≠ 0 by linarith]; ring
      rw [hden, mul_inv, div_eq_mul_inv]
      field_simp [hx0.ne', show (1 : ℝ) + u + c ≠ 0 by linarith [hu.1]]
    rw [← hval, ← hhs.tsum_eq]
    congr 1; ext n; dsimp only [F]
    rw [mul_pow, pow_succ, show (n : ℝ) - α = (n : ℝ) + (-α) by ring,
      Real.rpow_add hu1, Real.rpow_natCast]
    ring
  have hint_tsum : ∫ u in Ioo (0 : ℝ) 1, u ^ α * (1 - u) ^ (-α) / (1 + u + c) =
      ∑' n : ℕ, ∫ u in Ioo (0 : ℝ) 1, F n u := by
    rw [setIntegral_congr_fun measurableSet_Ioo hgeom]
    exact (integral_tsum_of_summable_integral_norm hF_int hF_sum).symm
  rw [hint_tsum, ← tsum_mul_left]
  have hterm : ∀ n : ℕ, (Real.sin (π * α) / π) * ∫ u in Ioo (0 : ℝ) 1, F n u =
      -(Ring.choose α (n + 1) * (-x) ^ (n + 1)) := fun n => by
    have hpull : ∫ u in Ioo (0 : ℝ) 1, F n u =
        x ^ (n + 1) * ∫ u in Ioo (0 : ℝ) 1, u ^ α * (1 - u) ^ ((n : ℝ) - α) :=
      integral_const_mul _ _
    rw [hpull, mul_left_comm, stieltjes_moment_eq hα0 hα1 n]
    have hnegx : (-x) ^ (n + 1) = (-1 : ℝ) ^ (n + 1) * x ^ (n + 1) := by
      rw [← mul_pow]; ring
    rw [hnegx, pow_succ]
    ring
  simp_rw [hterm, tsum_neg]
  have hball : (-x : ℝ) ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_neg, Real.eNorm_eq_ofReal hx0.le]
    exact ENNReal.ofReal_lt_one.2 hx1
  have hbin := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := α)).hasSum hball
  have hbin' : HasSum (fun k : ℕ => Ring.choose α k * (-x) ^ k) ((1 + (-x)) ^ α) := by
    simpa only [zero_add] using hbin.congr_fun fun k => by
      rw [binomialSeries_apply]; simp [smul_eq_mul]
  have hshift : HasSum (fun n : ℕ => Ring.choose α (n + 1) * (-x) ^ (n + 1))
      ((1 + (-x)) ^ α - 1) := by
    have h0 := (hasSum_nat_add_iff' 1 (f := fun k : ℕ => Ring.choose α k * (-x) ^ k)).2 hbin'
    simpa [Finset.sum_range_one, Ring.choose_zero_right] using h0
  have h1x : 1 + (-x) = (1 + c) / (2 + c) := by
    dsimp only [x]; field_simp [show (2 : ℝ) + c ≠ 0 by linarith]; ring
  rw [hshift.tsum_eq, h1x]
  ring

end StieltjesIdentity

section ResidualAndDualityKernels

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Real Stieltjes weight `w_{P_s}(a)` defining the residual kernel `P_s` for `0 < s < 2`. -/
noncomputable def besselResidualWeight (s a : ℝ) : ℝ :=
  (Real.sin (π * (s / 2)) / π) *
    ∫ u in Ioo (0 : ℝ) 1, u ^ (s / 2) * (1 - u) ^ (-(s / 2)) * Real.exp (-(1 + u) * a)

@[simp]
theorem besselResidualWeight_zero {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    besselResidualWeight s 0 = s / 2 := by
  have h := stieltjes_moment_eq (half_pos hs0) (by linarith) 0
  simp only [Nat.cast_zero, zero_sub, pow_zero, one_mul, zero_add,
    Ring.choose_one_right] at h
  simpa [besselResidualWeight] using h

theorem besselResidualWeight_nonneg {s a : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    0 ≤ besselResidualWeight s a := by
  have hsin : 0 < Real.sin (π * (s / 2)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (half_pos hs0))
      (by nlinarith [Real.pi_pos])
  refine mul_nonneg (div_nonneg hsin.le Real.pi_pos.le)
    (setIntegral_nonneg measurableSet_Ioo fun u hu => ?_)
  have hu0 : 0 ≤ u := hu.1.le
  have hu1 : 0 ≤ 1 - u := sub_nonneg.2 hu.2.le
  positivity

theorem integrableOn_besselResidualWeight_inner {s a : ℝ} (hs0 : 0 < s) (hs2 : s < 2)
    (ha : 0 ≤ a) :
    IntegrableOn (fun u : ℝ => u ^ (s / 2) * (1 - u) ^ (-(s / 2)) * Real.exp (-(1 + u) * a))
      (Ioo 0 1) volume := by
  have hbase : IntegrableOn (fun u : ℝ => u ^ (s / 2) * (1 - u) ^ (-(s / 2)))
      (Ioo 0 1) volume := by
    simpa [sub_eq_add_neg] using integrableOn_Ioo_beta (a := s / 2 + 1) (b := 1 - s / 2)
      (by linarith) (by linarith)
  refine hbase.mono'
    ((((measurable_id.pow_const _).mul ((measurable_const.sub measurable_id).pow_const _)).mul
      (Real.continuous_exp.measurable.comp
        ((measurable_const.add measurable_id).neg.mul_const a))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hu0 : 0 ≤ u := hu.1.le
  have hu1 : 0 ≤ 1 - u := sub_nonneg.2 hu.2.le
  rw [Real.norm_of_nonneg (by positivity)]
  have hexp : Real.exp (-(1 + u) * a) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith)
  exact mul_le_of_le_one_right (by positivity) hexp

theorem besselResidualWeight_le_exp {s a : ℝ} (hs0 : 0 < s) (hs2 : s < 2) (ha : 0 ≤ a) :
    besselResidualWeight s a ≤ (s / 2) * Real.exp (-a) := by
  have hsin : 0 < Real.sin (π * (s / 2)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (half_pos hs0))
      (by nlinarith [Real.pi_pos])
  have hbase : IntegrableOn (fun u : ℝ => u ^ (s / 2) * (1 - u) ^ (-(s / 2)))
      (Ioo 0 1) volume := by
    simpa [sub_eq_add_neg] using integrableOn_Ioo_beta (a := s / 2 + 1) (b := 1 - s / 2)
      (by linarith) (by linarith)
  have hle : ∫ u in Ioo (0 : ℝ) 1,
        u ^ (s / 2) * (1 - u) ^ (-(s / 2)) * Real.exp (-(1 + u) * a) ≤
      Real.exp (-a) * ∫ u in Ioo (0 : ℝ) 1, u ^ (s / 2) * (1 - u) ^ (-(s / 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (integrableOn_besselResidualWeight_inner hs0 hs2 ha)
      (hbase.const_mul _) measurableSet_Ioo fun u hu => ?_
    have hu0 : 0 ≤ u := hu.1.le
    have hu1 : 0 ≤ 1 - u := sub_nonneg.2 hu.2.le
    have hexp : Real.exp (-(1 + u) * a) ≤ Real.exp (-a) :=
      Real.exp_le_exp.2 (by nlinarith)
    calc u ^ (s / 2) * (1 - u) ^ (-(s / 2)) * Real.exp (-(1 + u) * a)
        ≤ u ^ (s / 2) * (1 - u) ^ (-(s / 2)) * Real.exp (-a) := by gcongr
      _ = Real.exp (-a) * (u ^ (s / 2) * (1 - u) ^ (-(s / 2))) := by ring
  have hmom := stieltjes_moment_eq (half_pos hs0) (by linarith) 0
  simp only [Nat.cast_zero, zero_sub, pow_zero, one_mul, zero_add,
    Ring.choose_one_right] at hmom
  calc besselResidualWeight s a
      ≤ (Real.sin (π * (s / 2)) / π) *
          (Real.exp (-a) * ∫ u in Ioo (0 : ℝ) 1, u ^ (s / 2) * (1 - u) ^ (-(s / 2))) :=
        mul_le_mul_of_nonneg_left hle (div_nonneg hsin.le Real.pi_pos.le)
    _ = ((Real.sin (π * (s / 2)) / π) *
          ∫ u in Ioo (0 : ℝ) 1, u ^ (s / 2) * (1 - u) ^ (-(s / 2))) * Real.exp (-a) := by ring
    _ = (s / 2) * Real.exp (-a) := by rw [hmom]

/-- Large-`a` algebraic decay of `e^a * w_{P_s}(a)`: `w_{P_s}(a) ≤ C a^{-(1 + s/2)} e^{-a}`. -/
theorem exists_besselResidualWeight_le_rpow_exp {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a →
      besselResidualWeight s a ≤ C * a ^ (-(1 + s / 2)) * Real.exp (-a) := by
  have hsin : 0 < Real.sin (π * (s / 2)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (half_pos hs0))
      (by nlinarith [Real.pi_pos])
  obtain ⟨B, hB, hB_bd⟩ := exists_rpow_mul_exp_neg_le_on_Ici (1 + s / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one
  set C₁ : ℝ := 2 ^ (s / 2) * Real.Gamma (1 + s / 2)
  set C₂ : ℝ := (1 - s / 2)⁻¹ * max B 1
  set C : ℝ := (Real.sin (π * (s / 2)) / π) * (C₁ + C₂)
  have hC1 : 0 < C₁ := mul_pos (by positivity) (Real.Gamma_pos_of_pos (by linarith))
  have hC2 : 0 < C₂ :=
    mul_pos (inv_pos.2 (by linarith)) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hC : 0 < C := mul_pos (div_pos hsin Real.pi_pos) (add_pos hC1 hC2)
  refine ⟨C, hC, fun a ha => ?_⟩
  have hint := integrableOn_besselResidualWeight_inner hs0 hs2 ha.le
  have hsplit : ∫ u in Ioo (0 : ℝ) 1,
        u ^ (s / 2) * (1 - u) ^ (-(s / 2)) * Real.exp (-(1 + u) * a) =
      (∫ u in Ioo (0 : ℝ) (1 / 2),
        u ^ (s / 2) * (1 - u) ^ (-(s / 2)) * Real.exp (-(1 + u) * a)) +
      (∫ u in Ico (1 / 2 : ℝ) 1,
        u ^ (s / 2) * (1 - u) ^ (-(s / 2)) * Real.exp (-(1 + u) * a)) := by
    have hunion : Ioo (0 : ℝ) (1 / 2) ∪ Ico (1 / 2) 1 = Ioo 0 1 :=
      Ioo_union_Ico_eq_Ioo (by norm_num) (by norm_num)
    have hdisj : Disjoint (Ioo (0 : ℝ) (1 / 2)) (Ico (1 / 2) 1) :=
      Set.disjoint_left.2 fun _ h1 h2 => not_lt_of_ge h2.1 h1.2
    rw [← hunion, setIntegral_union hdisj measurableSet_Ico
      (hint.mono_set (Ioo_subset_Ioo_right (by norm_num)))
      (hint.mono_set (Ico_subset_Ioo_left (by norm_num)))]
  have hpart1 : ∫ u in Ioo (0 : ℝ) (1 / 2),
        u ^ (s / 2) * (1 - u) ^ (-(s / 2)) * Real.exp (-(1 + u) * a) ≤
      C₁ * a ^ (-(1 + s / 2)) * Real.exp (-a) := by
    have hdom : IntegrableOn
        (fun x : ℝ => (2 ^ (s / 2) * Real.exp (-a)) *
          (x ^ (1 + s / 2 - 1) * Real.exp (-(a * x)))) (Ioi 0) volume :=
      (integrableOn_Ioi_rpow_mul_exp_neg_mul (α := 1 + s / 2) (c := a)
        (by linarith) ha).const_mul (2 ^ (s / 2) * Real.exp (-a))
    have hpt : ∀ u ∈ Ioo (0 : ℝ) (1 / 2),
        u ^ (s / 2) * (1 - u) ^ (-(s / 2)) * Real.exp (-(1 + u) * a) ≤
          (2 ^ (s / 2) * Real.exp (-a)) * (u ^ (1 + s / 2 - 1) * Real.exp (-(a * u))) := by
      intro u hu
      have h1u : (1 / 2 : ℝ) ≤ 1 - u := by linarith [hu.2]
      have hpow : (1 - u) ^ (-(s / 2)) ≤ 2 ^ (s / 2) := by
        calc (1 - u) ^ (-(s / 2))
            ≤ (1 / 2 : ℝ) ^ (-(s / 2)) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) h1u (by linarith)
          _ = 2 ^ (s / 2) := by
              rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
      have hexp : Real.exp (-(1 + u) * a) = Real.exp (-a) * Real.exp (-(a * u)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp, show (1 + s / 2 - 1 : ℝ) = s / 2 by ring]
      have hu0 : 0 ≤ u := hu.1.le
      calc u ^ (s / 2) * (1 - u) ^ (-(s / 2)) * (Real.exp (-a) * Real.exp (-(a * u)))
          ≤ u ^ (s / 2) * 2 ^ (s / 2) * (Real.exp (-a) * Real.exp (-(a * u))) := by gcongr
        _ = (2 ^ (s / 2) * Real.exp (-a)) * (u ^ (s / 2) * Real.exp (-(a * u))) := by ring
    calc ∫ u in Ioo (0 : ℝ) (1 / 2),
            u ^ (s / 2) * (1 - u) ^ (-(s / 2)) * Real.exp (-(1 + u) * a)
        ≤ ∫ u in Ioo (0 : ℝ) (1 / 2),
            (2 ^ (s / 2) * Real.exp (-a)) * (u ^ (1 + s / 2 - 1) * Real.exp (-(a * u))) :=
          setIntegral_mono_on (hint.mono_set (Ioo_subset_Ioo_right (by norm_num)))
            (hdom.mono_set Ioo_subset_Ioi_self) measurableSet_Ioo hpt
      _ ≤ ∫ u in Ioi (0 : ℝ),
            (2 ^ (s / 2) * Real.exp (-a)) * (u ^ (1 + s / 2 - 1) * Real.exp (-(a * u))) :=
          setIntegral_mono_set hdom
            ((ae_restrict_mem measurableSet_Ioi).mono fun u (hu : 0 < u) => by positivity)
            Ioo_subset_Ioi_self.eventuallySubset
      _ = (2 ^ (s / 2) * Real.exp (-a)) * (a ^ (-(1 + s / 2)) * Real.Gamma (1 + s / 2)) := by
          rw [integral_const_mul, integral_Ioi_rpow_mul_exp_neg_mul (by linarith) ha]
      _ = C₁ * a ^ (-(1 + s / 2)) * Real.exp (-a) := by dsimp only [C₁]; ring
  have hpart2 : ∫ u in Ico (1 / 2 : ℝ) 1,
        u ^ (s / 2) * (1 - u) ^ (-(s / 2)) * Real.exp (-(1 + u) * a) ≤
      C₂ * a ^ (-(1 + s / 2)) * Real.exp (-a) := by
    have hbeta : IntegrableOn (fun u : ℝ => (1 - u) ^ (-(s / 2))) (Ioo 0 1) volume := by
      simpa [sub_eq_add_neg] using integrableOn_Ioo_beta (a := 1) (b := 1 - s / 2)
        zero_lt_one (by linarith)
    have hbeta_val : ∫ u in Ioo (0 : ℝ) 1, (1 - u) ^ (-(s / 2)) = (1 - s / 2)⁻¹ := by
      have h := real_betaIntegral_eq (a := 1) (b := 1 - s / 2) zero_lt_one (by linarith)
      simp only [sub_self, Real.rpow_zero, one_mul, Real.Gamma_one] at h
      have h1 : 1 + (1 - s / 2) = (1 - s / 2) + 1 := by ring
      rw [h1, Real.Gamma_add_one (by linarith)] at h
      have hGne : Real.Gamma (1 - s / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      have hsub : (1 - s / 2) - 1 = -(s / 2) := by ring
      rw [hsub] at h
      rw [h]; field_simp [hGne]
    have hexp_a : Real.exp (-(1 / 2 * a)) ≤ max B 1 * a ^ (-(1 + s / 2)) := by
      rcases le_or_gt 1 a with ha1 | ha1
      · have h1 := hB_bd a ha1
        have hinv : a ^ (1 + s / 2) * a ^ (-(1 + s / 2)) = 1 := by
          rw [← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero]
        calc Real.exp (-(1 / 2 * a))
            = (a ^ (1 + s / 2) * Real.exp (-(1 / 2 * a))) * a ^ (-(1 + s / 2)) := by
              rw [mul_right_comm, hinv, one_mul]
          _ ≤ B * a ^ (-(1 + s / 2)) := by gcongr
          _ ≤ max B 1 * a ^ (-(1 + s / 2)) := by gcongr; exact le_max_left _ _
      · calc Real.exp (-(1 / 2 * a))
            ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
          _ ≤ a ^ (-(1 + s / 2)) := by
              rw [Real.rpow_neg ha.le, one_le_inv_iff₀]
              exact ⟨by positivity, Real.rpow_le_one ha.le ha1.le (by linarith)⟩
          _ = 1 * a ^ (-(1 + s / 2)) := (one_mul _).symm
          _ ≤ max B 1 * a ^ (-(1 + s / 2)) := by gcongr; exact le_max_right _ _
    have hpt : ∀ u ∈ Ico (1 / 2 : ℝ) 1,
        u ^ (s / 2) * (1 - u) ^ (-(s / 2)) * Real.exp (-(1 + u) * a) ≤
          (Real.exp (-a) * Real.exp (-(1 / 2 * a))) * (1 - u) ^ (-(s / 2)) := fun u hu => by
      have hu0 : 0 ≤ u := by linarith [hu.1]
      have hu_le : u ^ (s / 2) ≤ 1 := Real.rpow_le_one hu0 hu.2.le (by linarith)
      have hexp : Real.exp (-(1 + u) * a) ≤ Real.exp (-a) * Real.exp (-(1 / 2 * a)) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_; nlinarith [hu.1]
      have h1u : 0 ≤ (1 - u) ^ (-(s / 2)) := Real.rpow_nonneg (sub_nonneg.2 hu.2.le) _
      calc u ^ (s / 2) * (1 - u) ^ (-(s / 2)) * Real.exp (-(1 + u) * a)
          ≤ 1 * (1 - u) ^ (-(s / 2)) * (Real.exp (-a) * Real.exp (-(1 / 2 * a))) := by gcongr
        _ = (Real.exp (-a) * Real.exp (-(1 / 2 * a))) * (1 - u) ^ (-(s / 2)) := by ring
    have h1s_nn : 0 ≤ (1 - s / 2)⁻¹ := inv_nonneg.2 (by linarith)
    calc ∫ u in Ico (1 / 2 : ℝ) 1,
            u ^ (s / 2) * (1 - u) ^ (-(s / 2)) * Real.exp (-(1 + u) * a)
        ≤ ∫ u in Ico (1 / 2 : ℝ) 1,
            (Real.exp (-a) * Real.exp (-(1 / 2 * a))) * (1 - u) ^ (-(s / 2)) :=
          setIntegral_mono_on (hint.mono_set (Ico_subset_Ioo_left (by norm_num)))
            ((hbeta.mono_set (Ico_subset_Ioo_left (by norm_num))).const_mul _)
            measurableSet_Ico hpt
      _ ≤ ∫ u in Ioo (0 : ℝ) 1,
            (Real.exp (-a) * Real.exp (-(1 / 2 * a))) * (1 - u) ^ (-(s / 2)) :=
          setIntegral_mono_set (hbeta.const_mul _)
            ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => by
              have : 0 ≤ 1 - u := sub_nonneg.2 hu.2.le; positivity)
            (Ico_subset_Ioo_left (by norm_num)).eventuallySubset
      _ = (Real.exp (-a) * Real.exp (-(1 / 2 * a))) * (1 - s / 2)⁻¹ := by
          rw [integral_const_mul, hbeta_val]
      _ ≤ (Real.exp (-a) * (max B 1 * a ^ (-(1 + s / 2)))) * (1 - s / 2)⁻¹ := by gcongr
      _ = C₂ * a ^ (-(1 + s / 2)) * Real.exp (-a) := by dsimp only [C₂]; ring
  rw [besselResidualWeight, hsplit]
  calc (Real.sin (π * (s / 2)) / π) *
        ((∫ u in Ioo (0 : ℝ) (1 / 2),
            u ^ (s / 2) * (1 - u) ^ (-(s / 2)) * Real.exp (-(1 + u) * a)) +
          ∫ u in Ico (1 / 2 : ℝ) 1,
            u ^ (s / 2) * (1 - u) ^ (-(s / 2)) * Real.exp (-(1 + u) * a))
      ≤ (Real.sin (π * (s / 2)) / π) *
          (C₁ * a ^ (-(1 + s / 2)) * Real.exp (-a) +
            C₂ * a ^ (-(1 + s / 2)) * Real.exp (-a)) := by gcongr
    _ = C * a ^ (-(1 + s / 2)) * Real.exp (-a) := by dsimp only [C]; ring

/-- Measurability of `a ↦ besselResidualWeight s a`. -/
theorem stronglyMeasurable_besselResidualWeight (s : ℝ) :
    StronglyMeasurable (besselResidualWeight s) := by
  have hmeas : Measurable (fun p : ℝ × ℝ =>
      p.2 ^ (s / 2) * (1 - p.2) ^ (-(s / 2)) * Real.exp (-(1 + p.2) * p.1)) :=
    ((measurable_snd.pow_const _).mul ((measurable_const.sub measurable_snd).pow_const _)).mul
      (Real.continuous_exp.measurable.comp
        ((measurable_const.add measurable_snd).neg.mul measurable_fst))
  exact (hmeas.stronglyMeasurable.integral_prod_right).const_mul _

/-- The exact integral of `e^a * besselResidualWeight s a` on `(0, ∞)` equals `1`. -/
theorem integral_exp_mul_besselResidualWeight {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∫ a in Ioi (0 : ℝ), Real.exp a * besselResidualWeight s a = 1 := by
  have hsin : 0 < Real.sin (π * (s / 2)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (half_pos hs0))
      (by nlinarith [Real.pi_pos])
  set g : ℝ × ℝ → ℝ := fun p =>
    p.2 ^ (s / 2) * (1 - p.2) ^ (-(s / 2)) * Real.exp (-(p.2 * p.1))
  have hg_meas : Measurable g :=
    ((measurable_snd.pow_const _).mul ((measurable_const.sub measurable_snd).pow_const _)).mul
      (Real.continuous_exp.measurable.comp (measurable_snd.mul measurable_fst).neg)
  have hprod_int : Integrable g
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    rw [integrable_prod_iff' hg_meas.aestronglyMeasurable]
    refine ⟨(ae_restrict_mem measurableSet_Ioo).mono fun u hu => ?_, ?_⟩
    · have h1 := (integrableOn_Ioi_rpow_mul_exp_neg_mul (α := 1) (c := u)
        zero_lt_one hu.1).const_mul (u ^ (s / 2) * (1 - u) ^ (-(s / 2)))
      exact IntegrableOn.congr_fun h1 (fun a _ => by simp [g]) measurableSet_Ioi
    · have hbeta : IntegrableOn (fun u : ℝ => u ^ (s / 2 - 1) * (1 - u) ^ (-(s / 2)))
          (Ioo 0 1) volume := by
        simpa [sub_eq_add_neg] using integrableOn_Ioo_beta (a := s / 2) (b := 1 - s / 2)
          (half_pos hs0) (by linarith)
      refine hbeta.congr_fun (fun u hu => ?_) measurableSet_Ioo
      have hu0 : 0 < u := hu.1
      have hu1 : 0 < 1 - u := sub_pos.2 hu.2
      have hnorm : ∀ a ∈ Ioi (0 : ℝ), ‖g (a, u)‖ =
          (u ^ (s / 2) * (1 - u) ^ (-(s / 2))) * (a ^ ((1 : ℝ) - 1) * Real.exp (-(u * a))) :=
        fun a _ => by
          rw [Real.norm_of_nonneg (by dsimp only [g]; positivity), sub_self, Real.rpow_zero,
            one_mul]
      rw [setIntegral_congr_fun measurableSet_Ioi hnorm, integral_const_mul,
        integral_Ioi_rpow_mul_exp_neg_mul zero_lt_one hu0, Real.Gamma_one, mul_one,
        Real.rpow_neg_one]
      have hpow : u ^ (s / 2) * u⁻¹ = u ^ (s / 2 - 1) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hu0]; ring_nf
      dsimp only
      rw [← hpow]; ring
  have hlhs : ∫ a in Ioi (0 : ℝ), Real.exp a * besselResidualWeight s a =
      (Real.sin (π * (s / 2)) / π) *
        ∫ a in Ioi (0 : ℝ), ∫ u in Ioo (0 : ℝ) 1, g (a, u) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun a _ => ?_
    rw [besselResidualWeight, mul_left_comm, ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
    dsimp only [g]
    rw [mul_left_comm (Real.exp a), ← Real.exp_add]
    congr 2; ring
  rw [hlhs, integral_integral_swap hprod_int]
  have hinner : ∀ u ∈ Ioo (0 : ℝ) 1, ∫ a in Ioi (0 : ℝ), g (a, u) =
      u ^ (s / 2 - 1) * (1 - u) ^ (-(s / 2)) := fun u hu => by
    have hu0 : 0 < u := hu.1
    have hcongr : ∫ a in Ioi (0 : ℝ), g (a, u) =
        (u ^ (s / 2) * (1 - u) ^ (-(s / 2))) *
          ∫ a in Ioi (0 : ℝ), a ^ ((1 : ℝ) - 1) * Real.exp (-(u * a)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun a _ => ?_
      simp [g]
    rw [hcongr, integral_Ioi_rpow_mul_exp_neg_mul zero_lt_one hu0, Real.Gamma_one, mul_one,
      Real.rpow_neg_one]
    have hpow : u ^ (s / 2) * u⁻¹ = u ^ (s / 2 - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hu0]; ring_nf
    rw [← hpow]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hinner]
  have hbeta := real_betaIntegral_eq (a := s / 2) (b := 1 - s / 2) (half_pos hs0) (by linarith)
  have hsum : s / 2 + (1 - s / 2) = 1 := by ring
  have hsub : (1 - s / 2) - 1 = -(s / 2) := by ring
  rw [hsum, hsub, Real.Gamma_one, div_one, Real.Gamma_mul_Gamma_one_sub (s / 2)] at hbeta
  rw [hbeta, div_mul_div_cancel₀ Real.pi_pos.ne', div_self hsin.ne']

/-- The residual kernel `P_s(x) = ∫_0^∞ w_{P_s}(a) K_a(x) da` for `0 < s < 2`. -/
noncomputable def besselResidualKernel (s : ℝ) (x : E) : ℝ :=
  ∫ a in Ioi (0 : ℝ), besselResidualWeight s a * heatKernel a x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem besselResidualKernel_def (s : ℝ) (x : E) :
    besselResidualKernel s x =
      ∫ a in Ioi (0 : ℝ), besselResidualWeight s a * heatKernel a x := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp]
theorem besselResidualKernel_neg (s : ℝ) (x : E) :
    besselResidualKernel s (-x) = besselResidualKernel s x := by
  simp [besselResidualKernel, heatKernel_neg]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem besselResidualKernel_nonneg {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) (x : E) :
    0 ≤ besselResidualKernel s x :=
  setIntegral_nonneg measurableSet_Ioi fun a (ha : 0 < a) =>
    mul_nonneg (besselResidualWeight_nonneg hs0 hs2) (heatKernel_pos ha x).le

/-- Product integrability of `(a, x) ↦ w_{P_s}(a) K_a(x)` on `(0, ∞) × E`. -/
theorem integrable_besselResidualSubordinate_prod {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    Integrable (fun p : ℝ × E => besselResidualWeight s p.1 * heatKernel p.1 p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure E)) := by
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × E => besselResidualWeight s p.1 * heatKernel p.1 p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure E)) := by
    have hm1 : Measurable (fun p : ℝ × E => besselResidualWeight s p.1) :=
      (stronglyMeasurable_besselResidualWeight s).measurable.comp measurable_fst
    have hm2 : Measurable (fun p : ℝ × E => heatKernel p.1 p.2) := by
      have heq : (fun p : ℝ × E => heatKernel p.1 p.2) = fun p : ℝ × E =>
          (4 * π * p.1) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            Real.exp (-‖p.2‖ ^ 2 / (4 * p.1)) := by
        ext p; exact heatKernel_apply p.1 p.2
      rw [heq]
      exact ((measurable_const.mul measurable_fst).pow_const _).mul
        (Real.continuous_exp.measurable.comp
          (((measurable_norm.comp measurable_snd).pow_const 2).neg.div
            (measurable_const.mul measurable_fst)))
    exact (hm1.mul hm2).aestronglyMeasurable
  rw [integrable_prod_iff hmeas]
  refine ⟨(ae_restrict_mem measurableSet_Ioi).mono fun a (ha : 0 < a) => by
      simpa using (integrable_heatKernel ha).const_mul (besselResidualWeight s a), ?_⟩
  have hdom : IntegrableOn (fun a : ℝ => (s / 2) * Real.exp (-a)) (Ioi 0) volume :=
    IntegrableOn.congr_fun
      ((integrableOn_Ioi_rpow_mul_exp_neg_mul (α := 1) (c := 1) zero_lt_one zero_lt_one).const_mul
        (s / 2))
      (fun a _ => by simp) measurableSet_Ioi
  refine hdom.mono' (hmeas.norm.integral_prod_right') ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a (ha : 0 < a)
  have hnn : 0 ≤ besselResidualWeight s a := besselResidualWeight_nonneg hs0 hs2
  have hnorm : ∫ x : E, ‖besselResidualWeight s a * heatKernel a x‖ =
      besselResidualWeight s a := by
    calc ∫ x : E, ‖besselResidualWeight s a * heatKernel a x‖
        = ∫ x : E, besselResidualWeight s a * heatKernel a x :=
          integral_congr_ae (Eventually.of_forall fun x =>
            Real.norm_of_nonneg (mul_nonneg hnn (heatKernel_pos ha x).le))
      _ = besselResidualWeight s a * ∫ x : E, heatKernel a x := integral_const_mul _ _
      _ = besselResidualWeight s a := by rw [integral_heatKernel ha, mul_one]
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), hnorm]
  exact besselResidualWeight_le_exp hs0 hs2 ha.le

theorem integrable_besselResidualKernel {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    Integrable (besselResidualKernel s : E → ℝ) volume :=
  (integrable_besselResidualSubordinate_prod (E := E) hs0 hs2).integral_prod_right

/-- Exact Fourier transform of `P_s`:
`𝓕 P_s(ξ) = 1 - ((1 + 4π²‖ξ‖²) / (2 + 4π²‖ξ‖²))^{s / 2}`. -/
theorem fourier_besselResidualKernel {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) (ξ : E) :
    𝓕 (fun x : E => (besselResidualKernel s x : ℂ)) ξ =
      ((1 - ((1 + 4 * π ^ 2 * ‖ξ‖ ^ 2) /
        (2 + 4 * π ^ 2 * ‖ξ‖ ^ 2)) ^ (s / 2) : ℝ) : ℂ) := by
  have hprod := integrable_besselResidualSubordinate_prod (E := E) hs0 hs2
  have hprod_c : Integrable (fun p : ℝ × E =>
      𝐞 (-⟪p.2, ξ⟫) • ((besselResidualWeight s p.1 * heatKernel p.1 p.2 : ℝ) : ℂ))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure E)) := by
    have hchar : Continuous (fun p : ℝ × E => 𝐞 (-⟪p.2, ξ⟫)) :=
      Real.continuous_fourierChar.comp
        ((continuous_inner.comp (continuous_snd.prodMk continuous_const)).neg)
    refine hprod.norm.mono' (hchar.aestronglyMeasurable.smul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hprod.aestronglyMeasurable))
      (.of_forall fun p => by rw [Circle.norm_smul, Complex.norm_real])
  rw [Real.fourier_eq]
  have hstep1 : ∫ x : E, 𝐞 (-⟪x, ξ⟫) • (besselResidualKernel s x : ℂ) =
      ∫ x : E, ∫ a in Ioi (0 : ℝ),
        𝐞 (-⟪x, ξ⟫) • ((besselResidualWeight s a * heatKernel a x : ℝ) : ℂ) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp_rw [Circle.smul_def, smul_eq_mul]
    rw [besselResidualKernel_def, ← integral_complex_ofReal, ← integral_const_mul]
  rw [hstep1, ← integral_integral_swap (f := fun (a : ℝ) (x : E) =>
      𝐞 (-⟪x, ξ⟫) • ((besselResidualWeight s a * heatKernel a x : ℝ) : ℂ)) hprod_c]
  have hinner : ∀ a ∈ Ioi (0 : ℝ),
      ∫ x : E, 𝐞 (-⟪x, ξ⟫) • ((besselResidualWeight s a * heatKernel a x : ℝ) : ℂ) =
        ((besselResidualWeight s a *
          Real.exp (-(a * (4 * π ^ 2 * ‖ξ‖ ^ 2))) : ℝ) : ℂ) := by
    intro a (ha : 0 < a)
    have hsm : ∀ x : E,
        𝐞 (-⟪x, ξ⟫) • ((besselResidualWeight s a * heatKernel a x : ℝ) : ℂ) =
          (besselResidualWeight s a : ℂ) *
            (𝐞 (-⟪x, ξ⟫) • (heatKernel a x : ℂ)) := fun x => by
      rw [Complex.ofReal_mul, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]; ring
    simp_rw [hsm, integral_const_mul]
    have hf := fourier_heatKernel (E := E) ha ξ
    rw [Real.fourier_eq] at hf
    rw [hf, ← Complex.ofReal_mul]
    congr 3; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_complex_ofReal]
  congr 1
  set c : ℝ := 4 * π ^ 2 * ‖ξ‖ ^ 2
  have hc : 0 ≤ c := by positivity
  set g : ℝ × ℝ → ℝ := fun p =>
    p.2 ^ (s / 2) * (1 - p.2) ^ (-(s / 2)) * Real.exp (-((1 + p.2 + c) * p.1))
  have hg_meas : Measurable g :=
    ((measurable_snd.pow_const _).mul ((measurable_const.sub measurable_snd).pow_const _)).mul
      (Real.continuous_exp.measurable.comp
        (((measurable_const.add measurable_snd).add measurable_const).mul measurable_fst).neg)
  have hg_int : Integrable g
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    rw [integrable_prod_iff' hg_meas.aestronglyMeasurable]
    refine ⟨(ae_restrict_mem measurableSet_Ioo).mono fun u hu => ?_, ?_⟩
    · have hpos : 0 < 1 + u + c := by linarith [hu.1]
      have h1 := (integrableOn_Ioi_rpow_mul_exp_neg_mul (α := 1) (c := 1 + u + c)
        zero_lt_one hpos).const_mul (u ^ (s / 2) * (1 - u) ^ (-(s / 2)))
      exact IntegrableOn.congr_fun h1 (fun a _ => by simp [g]) measurableSet_Ioi
    · have hbase : IntegrableOn (fun u : ℝ => u ^ (s / 2) * (1 - u) ^ (-(s / 2)))
          (Ioo 0 1) volume := by
        simpa [sub_eq_add_neg] using integrableOn_Ioo_beta (a := s / 2 + 1) (b := 1 - s / 2)
          (by linarith) (by linarith)
      refine hbase.mono'
        hg_meas.norm.stronglyMeasurable.integral_prod_left.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hu0 : 0 < u := hu.1
      have hu1 : 0 < 1 - u := sub_pos.2 hu.2
      have hpos : 0 < 1 + u + c := by linarith
      have hval : ∫ a in Ioi (0 : ℝ), ‖g (a, u)‖ =
          u ^ (s / 2) * (1 - u) ^ (-(s / 2)) / (1 + u + c) := by
        have hcongr : ∫ a in Ioi (0 : ℝ), ‖g (a, u)‖ =
            (u ^ (s / 2) * (1 - u) ^ (-(s / 2))) *
              ∫ a in Ioi (0 : ℝ), a ^ ((1 : ℝ) - 1) * Real.exp (-((1 + u + c) * a)) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun a _ => ?_
          rw [Real.norm_of_nonneg (by dsimp only [g]; positivity), sub_self, Real.rpow_zero,
            one_mul]
        rw [hcongr, integral_Ioi_rpow_mul_exp_neg_mul zero_lt_one hpos, Real.Gamma_one, mul_one,
          Real.rpow_neg_one, ← div_eq_mul_inv]
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), hval]
      exact div_le_self (by positivity) (by linarith)
  have hrw : ∫ a in Ioi (0 : ℝ), besselResidualWeight s a * Real.exp (-(a * c)) =
      (Real.sin (π * (s / 2)) / π) *
        ∫ a in Ioi (0 : ℝ), ∫ u in Ioo (0 : ℝ) 1, g (a, u) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun a _ => ?_
    rw [besselResidualWeight, mul_assoc, ← integral_mul_const]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
    dsimp only [g]
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [hrw, integral_integral_swap hg_int]
  have hinner2 : ∀ u ∈ Ioo (0 : ℝ) 1,
      ∫ a in Ioi (0 : ℝ), g (a, u) = u ^ (s / 2) * (1 - u) ^ (-(s / 2)) / (1 + u + c) := by
    intro u hu
    have hpos : 0 < 1 + u + c := by linarith [hu.1]
    have hcongr : ∫ a in Ioi (0 : ℝ), g (a, u) =
        (u ^ (s / 2) * (1 - u) ^ (-(s / 2))) *
          ∫ a in Ioi (0 : ℝ), a ^ ((1 : ℝ) - 1) * Real.exp (-((1 + u + c) * a)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun a _ => ?_
      simp [g]
    rw [hcongr, integral_Ioi_rpow_mul_exp_neg_mul zero_lt_one hpos, Real.Gamma_one, mul_one,
      Real.rpow_neg_one, ← div_eq_mul_inv]
  rw [setIntegral_congr_fun measurableSet_Ioo hinner2]
  exact stieltjes_cauchy_integral (half_pos hs0) (by linarith) hc

/-- The `L¹` duality kernel `R_s = G_{2 - s}^{(2)} - P_s ⋆ G_{2 - s}^{(2)}` for `0 < s < 2`. -/
noncomputable def besselDualityKernel (s : ℝ) (x : E) : ℝ :=
  shiftedBesselKernel 2 (2 - s) x -
    (besselResidualKernel s ⋆ shiftedBesselKernel 2 (2 - s)) x

theorem besselDualityKernel_def (s : ℝ) (x : E) :
    besselDualityKernel s x =
      shiftedBesselKernel 2 (2 - s) x -
        (besselResidualKernel s ⋆ shiftedBesselKernel 2 (2 - s)) x := rfl

@[simp]
theorem besselDualityKernel_neg (s : ℝ) (x : E) :
    besselDualityKernel s (-x) = besselDualityKernel s x := by
  have hconv : (besselResidualKernel s ⋆ shiftedBesselKernel 2 (2 - s)) (-x) =
      (besselResidualKernel s ⋆ shiftedBesselKernel 2 (2 - s)) x := by
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← integral_neg_eq_self]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hev : shiftedBesselKernel 2 (2 - s) (-x - -y) =
        shiftedBesselKernel 2 (2 - s) (x - y) := by
      rw [show -x - -y = -(x - y) by abel, shiftedBesselKernel_def, shiftedBesselKernel_def]
      congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by rw [heatKernel_neg]
    dsimp only
    rw [besselResidualKernel_neg, hev]
  have h1 : shiftedBesselKernel 2 (2 - s) (-x) = shiftedBesselKernel 2 (2 - s) x := by
    rw [shiftedBesselKernel_def, shiftedBesselKernel_def]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by rw [heatKernel_neg]
  rw [besselDualityKernel_def, besselDualityKernel_def, h1, hconv]

theorem integrable_besselDualityKernel {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    Integrable (besselDualityKernel s : E → ℝ) volume := by
  have hG := integrable_shiftedBesselKernel (E := E) zero_lt_two (sub_pos.2 hs2)
  have hP := integrable_besselResidualKernel (E := E) hs0 hs2
  exact hG.sub (integrable_convolution_real hP hG)

/-- Exact Fourier transform of `R_s`:
`𝓕 R_s(ξ) = (1 + 4π²‖ξ‖²)^{s / 2} / (2 + 4π²‖ξ‖²)`. -/
theorem fourier_besselDualityKernel {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) (ξ : E) :
    𝓕 (fun x : E => (besselDualityKernel s x : ℂ)) ξ =
      (((1 + 4 * π ^ 2 * ‖ξ‖ ^ 2) ^ (s / 2) /
        (2 + 4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  have hG := integrable_shiftedBesselKernel (E := E) zero_lt_two (sub_pos.2 hs2)
  have hP := integrable_besselResidualKernel (E := E) hs0 hs2
  have hPG := integrable_convolution_real hP hG
  have hchar : Continuous (fun x : E => 𝐞 (-⟪x, ξ⟫)) :=
    Real.continuous_fourierChar.comp
      ((continuous_inner.comp (continuous_id.prodMk continuous_const)).neg)
  have hi1 : Integrable
      (fun x : E => 𝐞 (-⟪x, ξ⟫) • (shiftedBesselKernel 2 (2 - s) x : ℂ)) volume :=
    hG.norm.mono' (hchar.aestronglyMeasurable.smul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hG.aestronglyMeasurable))
      (.of_forall fun x => by rw [Circle.norm_smul, Complex.norm_real])
  have hi2 : Integrable (fun x : E =>
      𝐞 (-⟪x, ξ⟫) • ((besselResidualKernel s ⋆ shiftedBesselKernel 2 (2 - s)) x : ℂ))
      volume :=
    hPG.norm.mono' (hchar.aestronglyMeasurable.smul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hPG.aestronglyMeasurable))
      (.of_forall fun x => by rw [Circle.norm_smul, Complex.norm_real])
  have hsub : (fun x : E => 𝐞 (-⟪x, ξ⟫) • (besselDualityKernel s x : ℂ)) =
      fun x : E => 𝐞 (-⟪x, ξ⟫) • (shiftedBesselKernel 2 (2 - s) x : ℂ) -
        𝐞 (-⟪x, ξ⟫) •
          ((besselResidualKernel s ⋆ shiftedBesselKernel 2 (2 - s)) x : ℂ) := by
    ext x; simp [besselDualityKernel_def, smul_sub]
  rw [Real.fourier_eq, hsub, integral_sub hi1 hi2, ← Real.fourier_eq, ← Real.fourier_eq,
    fourier_convolution_real hP hG, fourier_shiftedBesselKernel zero_lt_two (sub_pos.2 hs2),
    fourier_besselResidualKernel hs0 hs2, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  congr 1
  set c : ℝ := 4 * π ^ 2 * ‖ξ‖ ^ 2
  have h1c : 0 < 1 + c := by positivity
  have h2c : 0 < 2 + c := by positivity
  rw [Real.div_rpow h1c.le h2c.le]
  have hpow : (2 + c) ^ (-((2 - s) / 2)) / (2 + c) ^ (s / 2) = (2 + c)⁻¹ := by
    rw [← Real.rpow_sub h2c, show -((2 - s) / 2) - s / 2 = -1 by ring, Real.rpow_neg_one]
  calc (2 + c) ^ (-((2 - s) / 2)) -
        (1 - (1 + c) ^ (s / 2) / (2 + c) ^ (s / 2)) * (2 + c) ^ (-((2 - s) / 2))
      = (1 + c) ^ (s / 2) * ((2 + c) ^ (-((2 - s) / 2)) / (2 + c) ^ (s / 2)) := by ring
    _ = (1 + c) ^ (s / 2) * (2 + c)⁻¹ := by rw [hpow]
    _ = (1 + c) ^ (s / 2) / (2 + c) := (div_eq_mul_inv _ _).symm

/-- Resolvent factorization: `G_s ⋆ R_s =ᵐ G_2^{(2)}` for `0 < s < 2`. -/
theorem besselKernel_conv_besselDualityKernel_ae {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    (besselKernel s : E → ℝ) ⋆ besselDualityKernel s =ᵐ[volume]
      (shiftedBesselKernel 2 2 : E → ℝ) := by
  have hG := integrable_besselKernel (E := E) hs0
  have hR := integrable_besselDualityKernel (E := E) hs0 hs2
  refine ae_eq_of_fourier_eq (integrable_convolution_real hG hR)
    (integrable_shiftedBesselKernel (E := E) zero_lt_two zero_lt_two) fun ξ => ?_
  rw [fourier_convolution_real hG hR, fourier_besselKernel hs0, fourier_besselDualityKernel hs0 hs2,
    fourier_shiftedBesselKernel zero_lt_two zero_lt_two, ← Complex.ofReal_mul]
  congr 1
  set c : ℝ := 4 * π ^ 2 * ‖ξ‖ ^ 2
  have h1c : 0 < 1 + c := by positivity
  have h2c : 0 < 2 + c := by positivity
  have hcancel : (1 + c) ^ (-(s / 2)) * (1 + c) ^ (s / 2) = 1 := by
    rw [← Real.rpow_add h1c, show -(s / 2) + s / 2 = 0 by ring, Real.rpow_zero]
  rw [show -((2 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one, ← mul_div_assoc,
    hcancel, one_div]

end ResidualAndDualityKernels

section DualityIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Convolution of an `L¹` kernel with a continuous bounded function is continuous everywhere. -/
theorem continuous_convolution_of_integrable_of_bdd_continuous {k g : E → ℝ}
    (hk : Integrable k volume) (hg : Continuous g) (M : ℝ) (hM : ∀ x : E, |g x| ≤ M) :
    Continuous (k ⋆ g) := by
  have hrew : (k ⋆ g) = fun x => ∫ y : E, k y * g (x - y) := by
    ext x; simp [convolution_def]
  rw [hrew]
  refine MeasureTheory.continuous_of_dominated
    (F := fun x y => k y * g (x - y)) (bound := fun y => M * ‖k y‖) ?_ ?_ ?_ ?_
  · intro x
    exact (hk.aestronglyMeasurable.mul
      (hg.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
  · intro x
    refine Eventually.of_forall fun y => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM (x - y)) (abs_nonneg _)
  · exact hk.norm.const_mul M
  · refine Eventually.of_forall fun y =>
      continuous_const.mul (hg.comp (continuous_id.sub continuous_const))

/-- Uniform pointwise bound on `k ⋆ g` for `k ∈ L¹(E)` and bounded continuous `g`. -/
theorem abs_convolution_le_of_bdd {k g : E → ℝ} (hk : Integrable k volume) (hg : Continuous g)
    {M : ℝ} (hM : ∀ x : E, |g x| ≤ M) (y : E) :
    |(k ⋆ g) y| ≤ M * ∫ z : E, |k z| := by
  rw [convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  calc |∫ z : E, k z * g (y - z)|
      = ‖∫ z : E, k z * g (y - z)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ z : E, ‖k z * g (y - z)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z : E, M * |k z| := by
        refine integral_mono ((hk.norm.const_mul M).mono' ?_ ?_) (hk.norm.const_mul M) ?_
        · exact (hk.aestronglyMeasurable.mul
            (hg.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).norm
        · exact Eventually.of_forall fun z => by
            rw [norm_norm, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm M]
            exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
        · exact fun z => by
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm M]
            exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
    _ = M * ∫ z : E, |k z| := integral_const_mul _ _

/-- Pointwise duality identity for `0 < δ < 1` and `φ ∈ C_c²(E)`:
`R_{1 + δ} ⋆ (2 φ - Δ φ) = G_{1 - δ} ⋆ (φ - Δ φ)`. -/
theorem besselDualityKernel_conv_two_sub_laplacian {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    ∀ x : E,
      (besselDualityKernel (1 + δ) ⋆ (fun y => 2 * φ y - Δ φ y)) x =
        (besselKernel (1 - δ) ⋆ (fun y => φ y - Δ φ y)) x := by
  set ψ₂ : E → ℝ := fun y => 2 * φ y - Δ φ y
  set ψ₁ : E → ℝ := fun y => φ y - Δ φ y
  have hψ₂_cont : Continuous ψ₂ :=
    (continuous_const.mul hφ.continuous).sub hφ.continuous_laplacian
  have hψ₁_cont : Continuous ψ₁ := hφ.continuous.sub hφ.continuous_laplacian
  have hψ₂_cs : HasCompactSupport ψ₂ := (hc.mul_left).sub hc.laplacian
  have hψ₁_cs : HasCompactSupport ψ₁ := hc.sub hc.laplacian
  have hψ₂_int : Integrable ψ₂ volume := hψ₂_cont.integrable_of_hasCompactSupport hψ₂_cs
  have hψ₁_int : Integrable ψ₁ volume := hψ₁_cont.integrable_of_hasCompactSupport hψ₁_cs
  have hφ_int : Integrable φ volume := hφ.continuous.integrable_of_hasCompactSupport hc
  have hR := integrable_besselDualityKernel (E := E) (by linarith : 0 < 1 + δ) (by linarith)
  have hG := integrable_besselKernel (E := E) (sub_pos.2 hδ1)
  have hG2_2 := integrable_shiftedBesselKernel (E := E) zero_lt_two zero_lt_two
  have hG2_1 := integrable_shiftedBesselKernel (E := E) zero_lt_one zero_lt_two
  have hae : (besselDualityKernel (1 + δ) ⋆ ψ₂) =ᵐ[volume]
      (besselKernel (1 - δ) ⋆ ψ₁) := by
    refine ae_eq_of_fourier_eq (integrable_convolution_real hR hψ₂_int)
      (integrable_convolution_real hG hψ₁_int) fun ξ => ?_
    have h2 : shiftedBesselKernel 2 2 ⋆ ψ₂ = φ := by
      ext x
      have h := shiftedBesselKernel_two_conv_sub_laplacian zero_lt_two hφ hc x
      rw [convolution_lsmul_swap]
      simpa [ψ₂] using h
    have h1 : shiftedBesselKernel 1 2 ⋆ ψ₁ = φ := by
      ext x
      have h := shiftedBesselKernel_two_conv_sub_laplacian zero_lt_one hφ hc x
      rw [convolution_lsmul_swap]
      simpa [ψ₁] using h
    have hf2 : 𝓕 (fun x : E => (shiftedBesselKernel 2 2 x : ℂ)) ξ *
        𝓕 (fun x : E => (ψ₂ x : ℂ)) ξ = 𝓕 (fun x : E => (φ x : ℂ)) ξ := by
      rw [← fourier_convolution_real hG2_2 hψ₂_int, h2]
    have hf1 : 𝓕 (fun x : E => (shiftedBesselKernel 1 2 x : ℂ)) ξ *
        𝓕 (fun x : E => (ψ₁ x : ℂ)) ξ = 𝓕 (fun x : E => (φ x : ℂ)) ξ := by
      rw [← fourier_convolution_real hG2_1 hψ₁_int, h1]
    rw [fourier_shiftedBesselKernel zero_lt_two zero_lt_two] at hf2
    rw [fourier_shiftedBesselKernel zero_lt_one zero_lt_two] at hf1
    set c : ℝ := 4 * π ^ 2 * ‖ξ‖ ^ 2
    have h1c : 0 < 1 + c := by positivity
    have h2c : 0 < 2 + c := by positivity
    have h2_val : ((2 + c) ^ (-((2 : ℝ) / 2)) : ℝ) = (2 + c)⁻¹ := by
      rw [show -((2 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
    have h1_val : ((1 + c) ^ (-((2 : ℝ) / 2)) : ℝ) = (1 + c)⁻¹ := by
      rw [show -((2 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
    rw [h2_val] at hf2
    rw [h1_val] at hf1
    have hrel : (((2 + c)⁻¹ : ℝ) : ℂ) * 𝓕 (fun x : E => (ψ₂ x : ℂ)) ξ =
        (((1 + c)⁻¹ : ℝ) : ℂ) * 𝓕 (fun x : E => (ψ₁ x : ℂ)) ξ := hf2.trans hf1.symm
    rw [fourier_convolution_real hR hψ₂_int, fourier_convolution_real hG hψ₁_int,
      fourier_besselDualityKernel (by linarith) (by linarith),
      fourier_besselKernel (sub_pos.2 hδ1)]
    have hsplit : (((1 + c) ^ ((1 + δ) / 2) / (2 + c) : ℝ) : ℂ) =
        (((1 + c) ^ ((1 + δ) / 2) : ℝ) : ℂ) * (((2 + c)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, div_eq_mul_inv]
    rw [hsplit, mul_assoc, hrel, ← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    rw [← Real.rpow_neg_one, ← Real.rpow_add h1c]
    congr 1; ring
  obtain ⟨M₂, hM₂⟩ := hψ₂_cont.bounded_above_of_compact_support hψ₂_cs
  obtain ⟨M₁, hM₁⟩ := hψ₁_cont.bounded_above_of_compact_support hψ₁_cs
  have hM₂' : ∀ x : E, |ψ₂ x| ≤ M₂ := fun x => by simpa [Real.norm_eq_abs] using hM₂ x
  have hM₁' : ∀ x : E, |ψ₁ x| ≤ M₁ := fun x => by simpa [Real.norm_eq_abs] using hM₁ x
  have hcL := continuous_convolution_of_integrable_of_bdd_continuous hR hψ₂_cont M₂ hM₂'
  have hcR := continuous_convolution_of_integrable_of_bdd_continuous hG hψ₁_cont M₁ hM₁'
  exact fun x => congr_fun (hcL.ae_eq_iff_eq volume hcR |>.1 hae) x

/-- Pointwise diffusion duality identity for `0 < δ < 1`, `u > 0`, and `ψ ∈ C_c²(ℝ^d)`:
`R_δ ⋆ (K_u ⋆ (2 ψ - Δ ψ)) = G_{1 - δ} ⋆ (N_u ⋆ ψ)`. -/
theorem besselDualityKernel_conv_heatKernel_two_sub_laplacian {d : ℕ} {δ u : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hu : 0 < u)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hc : HasCompactSupport ψ) :
    ∀ x : EuclideanSpace ℝ (Fin d),
      (besselDualityKernel δ ⋆ (heatKernel u ⋆ fun y => 2 * ψ y - Δ ψ y)) x =
        (besselKernel (1 - δ) ⋆ (stochasticHalfKernel d u ⋆ ψ)) x := by
  set ψ₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun y => 2 * ψ y - Δ ψ y
  have hψ₂_cont : Continuous ψ₂ :=
    (continuous_const.mul hψ.continuous).sub hψ.continuous_laplacian
  have hψ₂_cs : HasCompactSupport ψ₂ := (hc.mul_left).sub hc.laplacian
  have hψ₂_int : Integrable ψ₂ volume := hψ₂_cont.integrable_of_hasCompactSupport hψ₂_cs
  have hψ_int : Integrable ψ volume := hψ.continuous.integrable_of_hasCompactSupport hc
  have hR := integrable_besselDualityKernel (E := EuclideanSpace ℝ (Fin d)) hδ0 (by linarith)
  have hG := integrable_besselKernel (E := EuclideanSpace ℝ (Fin d)) (sub_pos.2 hδ1)
  have hK := integrable_heatKernel (E := EuclideanSpace ℝ (Fin d)) hu
  have hN := integrable_stochasticHalfKernel (d := d) hu
  have hG2_2 := integrable_shiftedBesselKernel (E := EuclideanSpace ℝ (Fin d))
    zero_lt_two zero_lt_two
  have hae : (besselDualityKernel δ ⋆ (heatKernel u ⋆ ψ₂)) =ᵐ[volume]
      (besselKernel (1 - δ) ⋆ (stochasticHalfKernel d u ⋆ ψ)) := by
    refine ae_eq_of_fourier_eq
      (integrable_convolution_real hR (integrable_convolution_real hK hψ₂_int))
      (integrable_convolution_real hG (integrable_convolution_real hN hψ_int)) fun ξ => ?_
    have h2 : shiftedBesselKernel 2 2 ⋆ ψ₂ = ψ := by
      ext x
      have h := shiftedBesselKernel_two_conv_sub_laplacian zero_lt_two hψ hc x
      rw [convolution_lsmul_swap]
      simpa [ψ₂] using h
    have hf2 : 𝓕 (fun x : EuclideanSpace ℝ (Fin d) => (shiftedBesselKernel 2 2 x : ℂ)) ξ *
        𝓕 (fun x => (ψ₂ x : ℂ)) ξ = 𝓕 (fun x => (ψ x : ℂ)) ξ := by
      rw [← fourier_convolution_real hG2_2 hψ₂_int, h2]
    rw [fourier_shiftedBesselKernel zero_lt_two zero_lt_two] at hf2
    set c : ℝ := 4 * π ^ 2 * ‖ξ‖ ^ 2
    have h1c : 0 < 1 + c := by positivity
    rw [show -((2 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one] at hf2
    rw [fourier_convolution_real hR (integrable_convolution_real hK hψ₂_int),
      fourier_convolution_real hK hψ₂_int,
      fourier_convolution_real hG (integrable_convolution_real hN hψ_int),
      fourier_convolution_real hN hψ_int,
      fourier_besselDualityKernel hδ0 (by linarith), fourier_heatKernel hu,
      fourier_besselKernel (sub_pos.2 hδ1), fourier_stochasticHalfKernel hu]
    have hsplit : (((1 + c) ^ (δ / 2) / (2 + c) : ℝ) : ℂ) =
        (((1 + c) ^ (δ / 2) : ℝ) : ℂ) * (((2 + c)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, div_eq_mul_inv]
    rw [hsplit]
    have hpow : (1 + c) ^ (-((1 - δ) / 2)) * (1 + c) ^ (1 / 2 : ℝ) = (1 + c) ^ (δ / 2) := by
      rw [← Real.rpow_add h1c]; congr 1; ring
    calc (((1 + c) ^ (δ / 2) : ℝ) : ℂ) * (((2 + c)⁻¹ : ℝ) : ℂ) *
            (((Real.exp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2)) : ℝ) : ℂ) *
              𝓕 (fun x => (ψ₂ x : ℂ)) ξ)
        = (((1 + c) ^ (δ / 2) * Real.exp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2)) : ℝ) : ℂ) *
            ((((2 + c)⁻¹ : ℝ) : ℂ) * 𝓕 (fun x => (ψ₂ x : ℂ)) ξ) := by
          rw [Complex.ofReal_mul]; ring
      _ = (((1 + c) ^ (δ / 2) * Real.exp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2)) : ℝ) : ℂ) *
            𝓕 (fun x => (ψ x : ℂ)) ξ := by rw [hf2]
      _ = ((((1 + c) ^ (-((1 - δ) / 2)) : ℝ) : ℂ) *
            (((1 + c) ^ (1 / 2 : ℝ) * Real.exp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2)) : ℝ) : ℂ)) *
            𝓕 (fun x => (ψ x : ℂ)) ξ := by
          congr 1; rw [← Complex.ofReal_mul]; congr 1
          rw [← mul_assoc, hpow]
      _ = _ := by ring
  obtain ⟨M₂, hM₂⟩ := hψ₂_cont.bounded_above_of_compact_support hψ₂_cs
  obtain ⟨M₀, hM₀⟩ := hψ.continuous.bounded_above_of_compact_support hc
  have hM₂' : ∀ x, |ψ₂ x| ≤ M₂ := fun x => by simpa [Real.norm_eq_abs] using hM₂ x
  have hM₀' : ∀ x, |ψ x| ≤ M₀ := fun x => by simpa [Real.norm_eq_abs] using hM₀ x
  have hKψ₂_cont :=
    continuous_convolution_of_integrable_of_bdd_continuous hK hψ₂_cont M₂ hM₂'
  have hNψ_cont :=
    continuous_convolution_of_integrable_of_bdd_continuous hN hψ.continuous M₀ hM₀'
  have hcL := continuous_convolution_of_integrable_of_bdd_continuous hR hKψ₂_cont _
    (abs_convolution_le_of_bdd hK hψ₂_cont hM₂')
  have hcR := continuous_convolution_of_integrable_of_bdd_continuous hG hNψ_cont _
    (abs_convolution_le_of_bdd hN hψ.continuous hM₀')
  exact fun x => congr_fun (hcL.ae_eq_iff_eq volume hcR |>.1 hae) x

/-- Pointwise diffusion duality identity at the endpoint `δ = 1`:
`G_1 ⋆ (K_u ⋆ (ψ - Δ ψ)) = N_u ⋆ ψ`. -/
theorem besselKernel_one_conv_heatKernel_one_sub_laplacian {d : ℕ} {u : ℝ} (hu : 0 < u)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hc : HasCompactSupport ψ) :
    ∀ x : EuclideanSpace ℝ (Fin d),
      (besselKernel 1 ⋆ (heatKernel u ⋆ fun y => ψ y - Δ ψ y)) x =
        (stochasticHalfKernel d u ⋆ ψ) x := by
  set ψ₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun y => ψ y - Δ ψ y
  have hψ₁_cont : Continuous ψ₁ := hψ.continuous.sub hψ.continuous_laplacian
  have hψ₁_cs : HasCompactSupport ψ₁ := hc.sub hc.laplacian
  have hψ₁_int : Integrable ψ₁ volume := hψ₁_cont.integrable_of_hasCompactSupport hψ₁_cs
  have hψ_int : Integrable ψ volume := hψ.continuous.integrable_of_hasCompactSupport hc
  have hG1 := integrable_besselKernel (E := EuclideanSpace ℝ (Fin d)) zero_lt_one
  have hK := integrable_heatKernel (E := EuclideanSpace ℝ (Fin d)) hu
  have hN := integrable_stochasticHalfKernel (d := d) hu
  have hG2_1 := integrable_shiftedBesselKernel (E := EuclideanSpace ℝ (Fin d))
    zero_lt_one zero_lt_two
  have hae : (besselKernel 1 ⋆ (heatKernel u ⋆ ψ₁)) =ᵐ[volume]
      (stochasticHalfKernel d u ⋆ ψ) := by
    refine ae_eq_of_fourier_eq
      (integrable_convolution_real hG1 (integrable_convolution_real hK hψ₁_int))
      (integrable_convolution_real hN hψ_int) fun ξ => ?_
    have h1 : shiftedBesselKernel 1 2 ⋆ ψ₁ = ψ := by
      ext x
      have h := shiftedBesselKernel_two_conv_sub_laplacian zero_lt_one hψ hc x
      rw [convolution_lsmul_swap]
      simpa [ψ₁] using h
    have hf1 : 𝓕 (fun x : EuclideanSpace ℝ (Fin d) => (shiftedBesselKernel 1 2 x : ℂ)) ξ *
        𝓕 (fun x => (ψ₁ x : ℂ)) ξ = 𝓕 (fun x => (ψ x : ℂ)) ξ := by
      rw [← fourier_convolution_real hG2_1 hψ₁_int, h1]
    rw [fourier_shiftedBesselKernel zero_lt_one zero_lt_two] at hf1
    set c : ℝ := 4 * π ^ 2 * ‖ξ‖ ^ 2
    have h1c : 0 < 1 + c := by positivity
    rw [show -((2 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one] at hf1
    rw [fourier_convolution_real hG1 (integrable_convolution_real hK hψ₁_int),
      fourier_convolution_real hK hψ₁_int, fourier_convolution_real hN hψ_int,
      fourier_besselKernel zero_lt_one, fourier_heatKernel hu, fourier_stochasticHalfKernel hu]
    have hmul : (((1 + c) ^ (-((1 : ℝ) / 2)) : ℝ) : ℂ) =
        (((1 + c) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (((1 + c)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_neg_one, ← Real.rpow_add h1c]
      congr 2; ring
    rw [hmul]
    calc (((1 + c) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (((1 + c)⁻¹ : ℝ) : ℂ) *
            (((Real.exp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2)) : ℝ) : ℂ) *
              𝓕 (fun x => (ψ₁ x : ℂ)) ξ)
        = (((1 + c) ^ (1 / 2 : ℝ) * Real.exp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2)) : ℝ) : ℂ) *
            ((((1 + c)⁻¹ : ℝ) : ℂ) * 𝓕 (fun x => (ψ₁ x : ℂ)) ξ) := by
          rw [Complex.ofReal_mul]; ring
      _ = (((1 + c) ^ (1 / 2 : ℝ) * Real.exp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2)) : ℝ) : ℂ) *
            𝓕 (fun x => (ψ x : ℂ)) ξ := by rw [hf1]
  obtain ⟨M₁, hM₁⟩ := hψ₁_cont.bounded_above_of_compact_support hψ₁_cs
  obtain ⟨M₀, hM₀⟩ := hψ.continuous.bounded_above_of_compact_support hc
  have hM₁' : ∀ x, |ψ₁ x| ≤ M₁ := fun x => by simpa [Real.norm_eq_abs] using hM₁ x
  have hM₀' : ∀ x, |ψ x| ≤ M₀ := fun x => by simpa [Real.norm_eq_abs] using hM₀ x
  have hKψ₁_cont :=
    continuous_convolution_of_integrable_of_bdd_continuous hK hψ₁_cont M₁ hM₁'
  have hNψ_cont :=
    continuous_convolution_of_integrable_of_bdd_continuous hN hψ.continuous M₀ hM₀'
  have hcL := continuous_convolution_of_integrable_of_bdd_continuous hG1 hKψ₁_cont _
    (abs_convolution_le_of_bdd hK hψ₁_cont hM₁')
  exact fun x => congr_fun (hcL.ae_eq_iff_eq volume hNψ_cont |>.1 hae) x

end DualityIdentities

end ProbabilityTheory
