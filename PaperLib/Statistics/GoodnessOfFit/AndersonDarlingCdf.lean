module

public import PaperLib.Statistics.GoodnessOfFit.AndersonDarlingLaplace
public import PaperLib.Statistics.GoodnessOfFit.AndersonDarlingSeries
public import Mathlib.Probability.CDF

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Marsaglia–Marsaglia Anderson–Darling CDF Continuity and Equivalence

This module evaluates the Laplace transform of the Karhunen–Loève limit distribution
`andersonDarlingLimitMeasure.map andersonDarlingLimitRV` for $s > 1/8$, deduces equality
`cdf (andersonDarlingLimitMeasure.map andersonDarlingLimitRV) x = andersonDarlingAsymptoticCdf x`
(`Statistics.cdf_andersonDarlingLimitMeasure_eq`) for all $x \in \mathbb{R}$ via
Stone–Weierstrass and right-continuity, and establishes continuity of the asymptotic CDF
`Statistics.continuous_andersonDarlingAsymptoticCdf` (all under standard Lean axioms
`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Real Topology unitInterval

namespace Statistics

private lemma prod_wallis_ratio (n : ℕ) :
    Real.Wallis.W n *
        ∏ j ∈ Finset.range n,
          ((2 * (j : ℝ) + 3) ^ 2 / (4 * ((j : ℝ) + 1) * ((j : ℝ) + 2))) =
      (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp [Real.Wallis.W]
  | succ n ih =>
    rw [Real.Wallis.W_succ, Finset.prod_range_succ, mul_mul_mul_comm, ih]
    push_cast
    field_simp [show (2 * (n : ℝ) + 1) ≠ 0 by positivity,
      show (2 * (n : ℝ) + 3) ≠ 0 by positivity,
      show (n : ℝ) + 1 ≠ 0 by positivity, show (n : ℝ) + 2 ≠ 0 by positivity]
    ring

private lemma tendsto_adProd_cosh {s : ℝ} (hs : 1 / 8 < s) :
    Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range n,
        (1 + (2 * s) / (((j : ℝ) + 1) * ((j : ℝ) + 2)))) atTop
      (𝓝 (Real.cosh ((Real.pi / 2) * Real.sqrt (8 * s - 1)) / (2 * Real.pi * s))) := by
  have hs0 : 0 < s := by linarith
  have h8s_gt : 0 < 8 * s - 1 := by linarith
  let z : ℂ := ((1 / 2 : ℝ) * Real.sqrt (8 * s - 1) : ℝ) * Complex.I
  have hz_ne : z ≠ 0 := mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero
  have hz_sq : z ^ 2 = -((2 * s - 1 / 4 : ℝ) : ℂ) := by
    dsimp [z]
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, mul_pow, Real.sq_sqrt h8s_gt.le]
    push_cast; ring
  let eProd (w : ℂ) (n : ℕ) : ℂ :=
    ∏ j ∈ Finset.range n, ((1 : ℂ) - w ^ 2 / ((j : ℂ) + 1) ^ 2)
  have h_eu1 := Complex.tendsto_euler_sin_prod z
  have h_eu2 := Complex.tendsto_euler_sin_prod (2 * z)
  have h_sin_ne : Complex.sin (↑Real.pi * z) ≠ 0 := by
    rw [show (↑Real.pi : ℂ) * z = (((Real.pi / 2) * Real.sqrt (8 * s - 1) : ℝ) : ℂ) * Complex.I by
        dsimp [z]; push_cast; ring, Complex.sin_mul_I, ← Complex.ofReal_sinh]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr
      ((Real.sinh_pos_iff).mpr (by positivity)).ne') Complex.I_ne_zero
  have h_pi_z_ne : (↑Real.pi : ℂ) * z ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne') hz_ne
  have h_2pi_z_ne : (↑Real.pi : ℂ) * (2 * z) ≠ 0 := by
    rw [← mul_assoc]; exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
      two_ne_zero) hz_ne
  have he1 : Tendsto (eProd z) atTop (𝓝 (Complex.sin (↑Real.pi * z) / (↑Real.pi * z))) := by
    refine ((h_eu1.const_mul (↑Real.pi * z)⁻¹).congr' (Eventually.of_forall fun n ↦ ?_)).trans_eq
      (congrArg 𝓝 (inv_mul_eq_div _ _))
    simp only [eProd, ← mul_assoc, inv_mul_cancel₀ h_pi_z_ne, one_mul]
  have he2 : Tendsto (fun n ↦ eProd (2 * z) (2 * n)) atTop
      (𝓝 (Complex.sin (↑Real.pi * (2 * z)) / (↑Real.pi * (2 * z)))) := by
    refine (((h_eu2.comp (tendsto_id.const_mul_atTop' zero_lt_two)).const_mul
      (↑Real.pi * (2 * z))⁻¹).congr' (Eventually.of_forall fun n ↦ ?_)).trans_eq
      (congrArg 𝓝 (inv_mul_eq_div _ _))
    simp only [Function.comp_def, eProd, id_eq]
    rw [← mul_assoc, inv_mul_cancel₀ h_2pi_z_ne, one_mul]
  have hsplit (n : ℕ) :
      eProd (2 * z) (2 * n) =
        eProd z n * ∏ j ∈ Finset.range n, ((1 : ℂ) - z ^ 2 / ((j : ℂ) + 1 / 2) ^ 2) := by
    induction n with
    | zero => simp [eProd]
    | succ n ih =>
      have h2p : eProd (2 * z) (2 * (n + 1)) = eProd (2 * z) (2 * n) *
          ((1 : ℂ) - (2 * z) ^ 2 / ((↑(2 * n) : ℂ) + 1) ^ 2) *
          ((1 : ℂ) - (2 * z) ^ 2 / ((↑(2 * n + 1) : ℂ) + 1) ^ 2) := by
        dsimp [eProd]; rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring,
          Finset.prod_range_succ, Finset.prod_range_succ]
      rw [h2p, ih]; dsimp [eProd]; rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have h_even : (1 : ℂ) - (2 * z) ^ 2 / ((↑(2 * n + 1) : ℂ) + 1) ^ 2 =
          1 - z ^ 2 / ((n : ℂ) + 1) ^ 2 := by
        push_cast
        rw [show (2 * (n : ℂ) + 1 + 1) ^ 2 = 4 * ((n : ℂ) + 1) ^ 2 by ring, mul_pow]
        field_simp [Nat.cast_add_one_ne_zero n]; ring
      have h_odd : (1 : ℂ) - (2 * z) ^ 2 / ((↑(2 * n) : ℂ) + 1) ^ 2 =
          1 - z ^ 2 / ((n : ℂ) + 1 / 2) ^ 2 := by
        push_cast
        have hne : (2 * (n : ℂ) + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * n)
        rw [← show 4 * ((n : ℂ) + 1 / 2) ^ 2 = (2 * (n : ℂ) + 1) ^ 2 by ring, mul_pow]
        field_simp [hne]; ring
      rw [h_even, h_odd]; ring
  have h_e1_ne : Complex.sin (↑Real.pi * z) / (↑Real.pi * z) ≠ 0 :=
    div_ne_zero h_sin_ne h_pi_z_ne
  have h_odd_prod : Tendsto (fun n : ℕ ↦
        ∏ j ∈ Finset.range n, ((1 : ℂ) - z ^ 2 / ((j : ℂ) + 1 / 2) ^ 2)) atTop
      (𝓝 (Complex.cos (↑Real.pi * z))) := by
    have hq : Tendsto (fun n : ℕ ↦
        ∏ j ∈ Finset.range n, ((1 : ℂ) - z ^ 2 / ((j : ℂ) + 1 / 2) ^ 2)) atTop
        (𝓝 ((Complex.sin (↑Real.pi * (2 * z)) / (↑Real.pi * (2 * z))) /
          (Complex.sin (↑Real.pi * z) / (↑Real.pi * z)))) := by
      refine (he2.div he1 h_e1_ne).congr' ?_
      filter_upwards [he1.eventually_ne h_e1_ne] with n hn
      change eProd (2 * z) (2 * n) / eProd z n = _
      rw [hsplit n, mul_div_cancel_left₀ _ hn]
    refine hq.trans_eq ?_
    have h2pi : ↑Real.pi * (2 * z) = 2 * (↑Real.pi * z) := by ring
    rw [h2pi, Complex.sin_two_mul]
    field_simp [h_pi_z_ne, h_sin_ne, two_ne_zero]
  have h_odd_real : Tendsto (fun n : ℕ ↦
        ∏ j ∈ Finset.range n, ((1 : ℝ) + (2 * s - 1 / 4) / ((j : ℝ) + 1 / 2) ^ 2)) atTop
      (𝓝 (Real.cosh ((Real.pi / 2) * Real.sqrt (8 * s - 1)))) := by
    have hre := (Complex.continuous_re.tendsto _).comp h_odd_prod
    convert hre using 1
    · ext n
      simp only [Function.comp_def]
      have hcast : (∏ j ∈ Finset.range n, ((1 : ℂ) - z ^ 2 / ((j : ℂ) + 1 / 2) ^ 2)) =
          ((∏ j ∈ Finset.range n, ((1 : ℝ) + (2 * s - 1 / 4) / ((j : ℝ) +
            1 / 2) ^ 2) : ℝ) : ℂ) := by
        push_cast
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [hz_sq]; push_cast; ring
      rw [hcast, Complex.ofReal_re]
    · rw [show (↑Real.pi : ℂ) * z = (((Real.pi / 2) * Real.sqrt (8 * s - 1) : ℝ) : ℂ) * Complex.I by
          dsimp [z]; push_cast; ring,
        Complex.cos_mul_I, Complex.cosh_ofReal_re]
  have h_wallis_lim : Tendsto (fun n : ℕ ↦
        ∏ j ∈ Finset.range n, ((2 * (j : ℝ) + 3) ^ 2 / (4 * ((j : ℝ) + 1) * ((j : ℝ) + 2))))
      atTop (𝓝 (4 / Real.pi)) := by
    have hratio : Tendsto (fun n : ℕ ↦ ((2 * (n : ℝ) + 1) / ((n : ℝ) + 1)) /
        Real.Wallis.W n) atTop (𝓝 (2 / (Real.pi / 2))) := by
      have hnum : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 2) := by
        have heq : ∀ n : ℕ, (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) =
            2 - ((n : ℝ) + 1)⁻¹ := fun n ↦ by
          field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]; ring
        simp_rw [heq]
        have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub hinv
      exact hnum.div Real.Wallis.tendsto_W_nhds_pi_div_two (by positivity)
    refine hratio.congr' (Eventually.of_forall fun n ↦ ?_) |>.trans_eq ?_
    · rw [← prod_wallis_ratio n, mul_div_cancel_left₀ _ (Real.Wallis.W_pos n).ne']
    · field_simp [Real.pi_pos.ne']; norm_num
  have h_shift_prod : Tendsto (fun n : ℕ ↦
        ∏ j ∈ Finset.range n, ((1 : ℝ) + (2 * s - 1 / 4) / ((j : ℝ) + 3 / 2) ^ 2)) atTop
      (𝓝 (Real.cosh ((Real.pi / 2) * Real.sqrt (8 * s - 1)) / (8 * s))) := by
    have hdiv := (h_odd_real.comp (tendsto_add_atTop_nat 1)).div_const (8 * s)
    refine hdiv.congr (fun n ↦ ?_)
    dsimp [Function.comp_def]
    rw [Finset.prod_range_succ']
    have h0 : (1 : ℝ) + (2 * s - 1 / 4) / ((0 : ℕ) + 1 / 2) ^ 2 = 8 * s := by simp; ring
    rw [h0, mul_div_cancel_right₀ _ (by positivity)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    push_cast; ring_nf
  refine (h_shift_prod.mul h_wallis_lim).congr (fun n ↦ ?_) |>.trans_eq ?_
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    have hj2 : (j : ℝ) + 2 ≠ 0 := by positivity
    have h2j3 : 2 * (j : ℝ) + 3 ≠ 0 := by positivity
    rw [show (j : ℝ) + 3 / 2 = (2 * (j : ℝ) + 3) / 2 by ring]
    field_simp [hj1, hj2, h2j3]; ring
  · have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hsne : s ≠ 0 := hs0.ne'
    field_simp [hpi, hsne]; ring_nf

private lemma hasSum_adWeight_laplace_term {s : ℝ} (hs : 0 < s) (j : ℕ) :
    Integrable (fun z : ℕ → ℝ ↦ Real.exp (-s * (((j : ℝ) + 1) * ((j : ℝ) + 2))⁻¹ * (z j) ^ 2))
        andersonDarlingLimitMeasure ∧
      ∫ z : ℕ → ℝ, Real.exp (-s * (((j : ℝ) + 1) * ((j : ℝ) + 2))⁻¹ * (z j) ^ 2)
          ∂andersonDarlingLimitMeasure =
        (1 + (2 * s) / (((j : ℝ) + 1) * ((j : ℝ) + 2))) ^ (-1 / 2 : ℝ) := by
  let w : ℝ := (((j : ℝ) + 1) * ((j : ℝ) + 2))⁻¹
  have hw : 0 < w := by dsimp [w]; positivity
  let g : ℝ → ℝ := fun x ↦ Real.exp ((-s * w) * x ^ 2)
  have hcont : Continuous g :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))
  have h_mgf := TauCeti.Probability.mgf_sq_gaussianReal_one (0 : ℝ) (t := -s * w)
    (by have : 0 < s * w := mul_pos hs hw; linarith)
  simp only [zero_pow two_ne_zero, zero_mul, zero_div, Real.exp_zero, mul_one] at h_mgf
  have hint_g : Integrable g (gaussianReal 0 1) := by
    refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg x)
  have hint_comp : Integrable (g ∘ fun z : ℕ → ℝ ↦ z j) andersonDarlingLimitMeasure :=
    (integrable_map_measure (μ := andersonDarlingLimitMeasure) (f := fun z : ℕ → ℝ ↦ z j)
      hcont.aestronglyMeasurable (measurable_pi_apply j).aemeasurable).mp
      (by rw [adLimit_map_eval]; exact hint_g)
  refine ⟨hint_comp.congr (Eventually.of_forall fun z ↦ by
    dsimp [g, Function.comp_apply, w]), ?_⟩
  have hmap := integral_map (μ := andersonDarlingLimitMeasure) (φ := fun z : ℕ → ℝ ↦ z j)
    (measurable_pi_apply j).aemeasurable hcont.aestronglyMeasurable
  change ∫ x : ℝ, g x ∂Measure.map (fun z : ℕ → ℝ ↦ z j) andersonDarlingLimitMeasure =
      ∫ z : ℕ → ℝ, g (z j) ∂andersonDarlingLimitMeasure at hmap
  rw [adLimit_map_eval] at hmap
  change ∫ z : ℕ → ℝ, g (z j) ∂andersonDarlingLimitMeasure = _
  rw [← hmap, show ∫ x : ℝ, g x ∂gaussianReal 0 1 =
      mgf (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) (-s * w) from rfl, h_mgf]
  congr 1; dsimp [w]; field_simp; ring

private lemma integral_exp_neg_mul_andersonDarlingLimitRV {s : ℝ} (hs : 1 / 8 < s) :
    ∫ z : ℕ → ℝ, Real.exp (-s * andersonDarlingLimitRV z) ∂andersonDarlingLimitMeasure =
      Real.sqrt (2 * Real.pi * s / Real.cosh ((Real.pi / 2) * Real.sqrt (8 * s - 1))) := by
  have hs0 : 0 < s := by linarith
  let W_fin : ℕ → (ℕ → ℝ) → ℝ := fun n z ↦
    ∏ j ∈ Finset.range n,
      Real.exp (-s * (((j : ℝ) + 1) * ((j : ℝ) + 2))⁻¹ * (z j) ^ 2)
  have hW_exp (n : ℕ) (z : ℕ → ℝ) :
      W_fin n z = Real.exp (-s * ∑ j ∈ Finset.range n,
        (((j : ℝ) + 1) * ((j : ℝ) + 2))⁻¹ * (z j) ^ 2) := by
    dsimp [W_fin]
    rw [← Real.exp_sum, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hW_int (n : ℕ) :
      ∫ z : ℕ → ℝ, W_fin n z ∂andersonDarlingLimitMeasure =
        (∏ j ∈ Finset.range n,
          (1 + (2 * s) / (((j : ℝ) + 1) * ((j : ℝ) + 2)))) ^ (-1 / 2 : ℝ) := by
    let fj : ℕ → ℝ → ℝ := fun j x ↦
      Real.exp (-s * (((j : ℝ) + 1) * ((j : ℝ) + 2))⁻¹ * x ^ 2)
    have hfj_meas (j : ℕ) : Measurable (fj j) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).measurable
    have hindep : iIndepFun (fun j (z : ℕ → ℝ) ↦ fj j (z j)) andersonDarlingLimitMeasure := by
      rw [andersonDarlingLimitMeasure_def]; exact iIndepFun_infinitePi hfj_meas
    have hprod := ProbabilityTheory.iIndepFun.integral_fun_prod_eq_prod_integral
      (hindep.precomp Fin.val_injective)
      (fun j : Fin n ↦ ((hfj_meas j.val).comp (measurable_pi_apply j.val)).aestronglyMeasurable)
    have hfin_eq : (fun z : ℕ → ℝ ↦ W_fin n z) =
        fun z ↦ ∏ j : Fin n, fj j.val (z j.val) := funext fun z ↦ by
      dsimp [W_fin, fj]; exact (Fin.prod_univ_eq_prod_range (fun j ↦ fj j (z j)) n).symm
    rw [hfin_eq, hprod,
      Fin.prod_univ_eq_prod_range (fun j ↦ ∫ z, fj j (z j) ∂andersonDarlingLimitMeasure) n,
      Finset.prod_congr rfl fun j _ ↦ (hasSum_adWeight_laplace_term hs0 j).2]
    clear hfin_eq hprod
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, ih,
        Real.mul_rpow (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)]
  have hW_lim : ∀ᵐ z ∂andersonDarlingLimitMeasure,
      Tendsto (fun n ↦ W_fin n z) atTop (𝓝 (Real.exp (-s * andersonDarlingLimitRV z))) := by
    filter_upwards [adLimitENN_ae_lt_top] with z hfin
    have hs_sum : Summable fun j : ℕ ↦ (((j : ℝ) + 1) * ((j : ℝ) + 2))⁻¹ * (z j) ^ 2 := by
      refine (ENNReal.summable_toReal hfin.ne).congr fun j ↦ ?_
      rw [ENNReal.toReal_ofReal (by positivity)]
    have ht := (hs_sum.hasSum.tendsto_sum_nat).const_mul (-s)
    rw [← andersonDarlingLimitRV_def] at ht
    exact (Real.continuous_exp.tendsto _).comp ht |>.congr fun n ↦ (hW_exp n z).symm
  have hdom : Tendsto (fun n ↦ ∫ z, W_fin n z ∂andersonDarlingLimitMeasure) atTop
      (𝓝 (∫ z, Real.exp (-s * andersonDarlingLimitRV z) ∂andersonDarlingLimitMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_
      (integrable_const 1) ?_ hW_lim
    · intro n
      refine (Finset.measurable_prod _ fun j _ ↦ (Real.continuous_exp.comp
        (continuous_const.mul ((continuous_apply j).pow 2))).measurable).aestronglyMeasurable
    · intro n; filter_upwards with z
      have hnn : 0 ≤ W_fin n z := Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
      rw [Real.norm_of_nonneg hnn, hW_exp, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hrhs : Tendsto (fun n ↦ (∏ j ∈ Finset.range n,
        (1 + (2 * s) / (((j : ℝ) + 1) * ((j : ℝ) + 2)))) ^ (-1 / 2 : ℝ)) atTop
      (𝓝 (Real.sqrt (2 * Real.pi * s / Real.cosh ((Real.pi / 2) * Real.sqrt (8 * s - 1))))) := by
    have hp := tendsto_adProd_cosh hs
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ))
        (Real.cosh ((Real.pi / 2) * Real.sqrt (8 * s - 1)) / (2 * Real.pi * s)) :=
      Real.continuousAt_rpow_const _ _ (Or.inl (by positivity))
    refine (hcont.tendsto.comp hp).trans_eq ?_
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, inv_div]
  simp_rw [hW_int] at hdom
  exact tendsto_nhds_unique hdom hrhs

private lemma integral_cdf_adLimitMeasure_laplace {s : ℝ} (hs : 1 / 8 < s) :
    IntegrableOn (fun x : ℝ ↦
        Real.exp (-s * x) * cdf (andersonDarlingLimitMeasure.map andersonDarlingLimitRV) x)
        (Set.Ioi 0) ∧
      ∫ x in Set.Ioi (0 : ℝ),
          Real.exp (-s * x) * cdf (andersonDarlingLimitMeasure.map andersonDarlingLimitRV) x =
        (1 / s) * Real.sqrt (2 * Real.pi * s / Real.cosh ((Real.pi / 2) * Real.sqrt (8 * s -
          1))) := by
  have hs0 : 0 < s := by linarith
  let ν := andersonDarlingLimitMeasure.map andersonDarlingLimitRV
  have _ : IsProbabilityMeasure ν := ⟨by
    rw [Measure.map_apply_of_aemeasurable aemeasurable_andersonDarlingLimitRV MeasurableSet.univ]
    simp⟩
  have hcdf_int : IntegrableOn (fun x : ℝ ↦ Real.exp (-s * x) * cdf ν x) (Set.Ioi 0) := by
    have hexp : IntegrableOn (fun x : ℝ ↦ Real.exp (-s * x)) (Set.Ioi 0) :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    refine hexp.mono' ?_ ?_
    · exact ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
        (cdf ν).mono.measurable).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (cdf_nonneg ν x))]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (cdf_le_one ν x)
  refine ⟨hcdf_int, ?_⟩
  let Y : (ℕ → ℝ) → ℝ := fun z ↦
    (∑' j : ℕ, ENNReal.ofReal ((((j : ℝ) + 1) * ((j : ℝ) + 2))⁻¹ * (z j) ^ 2)).toReal
  have hY_meas : Measurable Y :=
    ENNReal.measurable_toReal.comp (Measurable.tsum fun j ↦
      ENNReal.measurable_ofReal.comp (measurable_const.mul ((measurable_pi_apply j).pow_const 2)))
  have hY_ae : andersonDarlingLimitRV =ᵐ[andersonDarlingLimitMeasure] Y := adLimitRV_ae_eq_toReal
  have hY_nn : ∀ z : ℕ → ℝ, 0 ≤ Y z := fun _ ↦ ENNReal.toReal_nonneg
  have h_enn : ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s * x) * cdf ν x) =
      ∫⁻ x in Set.Ioi (0 : ℝ), (∫⁻ z : ℕ → ℝ,
        (if Y z ≤ x then ENNReal.ofReal (Real.exp (-s * x)) else 0)
          ∂andersonDarlingLimitMeasure) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ofReal_cdf]
    have hmap : ν (Set.Iic x) =
        andersonDarlingLimitMeasure (andersonDarlingLimitRV ⁻¹' Set.Iic x) :=
      Measure.map_apply_of_aemeasurable aemeasurable_andersonDarlingLimitRV measurableSet_Iic
    have hcongr_ind : andersonDarlingLimitMeasure (andersonDarlingLimitRV ⁻¹' Set.Iic x) =
        andersonDarlingLimitMeasure (Y ⁻¹' Set.Iic x) := by
      refine measure_congr ?_
      filter_upwards [hY_ae] with z hz
      simp [Set.mem_preimage, Set.mem_Iic, hz]
    have hind_eq : (fun z : ℕ → ℝ ↦
        if Y z ≤ x then ENNReal.ofReal (Real.exp (-s * x)) else 0) =
        (Y ⁻¹' Set.Iic x).indicator (fun _ ↦ ENNReal.ofReal (Real.exp (-s * x))) := by
      ext z; by_cases h : Y z ≤ x <;> simp [h]
    rw [hmap, hcongr_ind, hind_eq, lintegral_indicator (hY_meas measurableSet_Iic),
      setLIntegral_const]
  have h_pair_meas : Measurable (fun p : ℝ × (ℕ → ℝ) ↦
      if Y p.2 ≤ p.1 then ENNReal.ofReal (Real.exp (-s * p.1)) else 0) :=
    Measurable.ite (measurableSet_le (hY_meas.comp measurable_snd) measurable_fst)
      (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_fst))) measurable_const
  have h_swap : ∫⁻ x in Set.Ioi (0 : ℝ), (∫⁻ z : ℕ → ℝ,
        (if Y z ≤ x then ENNReal.ofReal (Real.exp (-s * x)) else 0)
          ∂andersonDarlingLimitMeasure) =
      ∫⁻ z : ℕ → ℝ, (∫⁻ x in Set.Ioi (0 : ℝ),
        (if Y z ≤ x then ENNReal.ofReal (Real.exp (-s * x)) else 0))
          ∂andersonDarlingLimitMeasure :=
    lintegral_lintegral_swap h_pair_meas.aemeasurable
  have h_inner (z : ℕ → ℝ) :
      ∫⁻ x in Set.Ioi (0 : ℝ), (if Y z ≤ x then ENNReal.ofReal (Real.exp (-s * x)) else 0) =
        ENNReal.ofReal ((1 / s) * Real.exp (-s * Y z)) := by
    have hsplit : ∫⁻ x in Set.Ioi (0 : ℝ),
          (if Y z ≤ x then ENNReal.ofReal (Real.exp (-s * x)) else 0) =
        ∫⁻ x in Set.Ioi (Y z), ENNReal.ofReal (Real.exp (-s * x)) := by
      by_cases hy0 : Y z = 0
      · rw [hy0]
        refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
        simp [hx.le]
      · have hy_pos : 0 < Y z := lt_of_le_of_ne (hY_nn z) (Ne.symm hy0)
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
        have hae : (fun x : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator
              (fun x ↦ if Y z ≤ x then ENNReal.ofReal (Real.exp (-s * x)) else 0) x) =ᵐ[volume]
            (Set.Ioi (Y z)).indicator (fun x ↦ ENNReal.ofReal (Real.exp (-s * x))) := by
          have hne : volume ({Y z} : Set ℝ) = 0 := measure_singleton (Y z)
          filter_upwards [compl_mem_ae_iff.mpr hne] with x (hx : x ≠ Y z)
          simp only [Set.indicator_apply, Set.mem_Ioi]
          by_cases hgt : Y z < x
          · have hx0 : 0 < x := hy_pos.trans hgt
            simp [hx0, hgt.le, hgt]
          · have hnotle : ¬Y z ≤ x := fun h ↦ hgt (lt_of_le_of_ne h hx.symm)
            simp [hnotle, hgt]
        exact lintegral_congr_ae hae
    rw [hsplit]
    have hint_tail : IntegrableOn (fun x : ℝ ↦ Real.exp (-s * x)) (Set.Ioi (Y z)) :=
      integrableOn_exp_mul_Ioi (by linarith) (Y z)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_tail
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
      integral_exp_mul_Ioi (by linarith) (Y z)]
    congr 1; ring
  have h_enn_rhs : ∫⁻ z : ℕ → ℝ, ENNReal.ofReal ((1 / s) * Real.exp (-s * Y z))
        ∂andersonDarlingLimitMeasure =
      ENNReal.ofReal ((1 / s) *
        Real.sqrt (2 * Real.pi * s / Real.cosh ((Real.pi / 2) * Real.sqrt (8 * s - 1)))) := by
    have hint_rv : Integrable (fun z : ℕ → ℝ ↦ (1 / s) * Real.exp (-s * Y z))
        andersonDarlingLimitMeasure := by
      refine (integrable_const (1 / s)).mono'
        (((Real.continuous_exp.measurable.comp (measurable_const.mul hY_meas)).const_mul
          (1 / s)).aestronglyMeasurable) (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hY_nn z)))
    have hae_rv : (fun z : ℕ → ℝ ↦ (1 / s) * Real.exp (-s * Y z)) =ᵐ[andersonDarlingLimitMeasure]
        fun z ↦ (1 / s) * Real.exp (-s * andersonDarlingLimitRV z) := by
      filter_upwards [hY_ae] with z hz; rw [hz]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_rv (Eventually.of_forall fun z ↦ by positivity),
      integral_congr_ae hae_rv, integral_const_mul, integral_exp_neg_mul_andersonDarlingLimitRV hs]
  have h_lhs_eq : ENNReal.ofReal (∫ x in Set.Ioi (0 : ℝ), Real.exp (-s * x) * cdf ν x) =
      ENNReal.ofReal ((1 / s) *
        Real.sqrt (2 * Real.pi * s / Real.cosh ((Real.pi / 2) * Real.sqrt (8 * s - 1)))) := by
    rw [ofReal_integral_eq_lintegral_ofReal hcdf_int
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x _ ↦
          mul_nonneg (Real.exp_pos _).le (cdf_nonneg ν x))),
      h_enn, h_swap, lintegral_congr h_inner, h_enn_rhs]
  exact (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg measurableSet_Ioi fun x _ ↦
    mul_nonneg (Real.exp_pos _).le (cdf_nonneg ν x)) (by positivity)).mp h_lhs_eq

private lemma continuousOn_Ioi_andersonDarlingTerm (j : ℕ) :
    ContinuousOn (fun x : ℝ ↦ andersonDarlingTerm x j) (Set.Ioi 0) := by
  let b := andersonDarlingScale j
  have hb : 0 < b := by dsimp [b]; rw [andersonDarlingScale_def]; positivity
  have h1 : ContinuousOn (fun x : ℝ ↦
      andersonDarlingCdfCoeff j * (x * b) ^ (-1 / 2 : ℝ) * Real.exp (-b / x)) (Set.Ioi 0) := by
    refine (continuousOn_const.mul ((continuous_id.mul continuous_const).continuousOn.rpow_const
      fun x hx ↦ Or.inl (mul_pos hx hb).ne')).mul ?_
    exact Real.continuous_exp.continuousOn.comp
      (continuousOn_const.div continuousOn_id fun _ hx ↦ hx.ne') (fun _ _ ↦ Set.mem_univ _)
  have h2 : ContinuousOn (fun x : ℝ ↦
      ∫ y in Set.Ioi (0 : ℝ), andersonDarlingIntegrand x b y) (Set.Ioi 0) := by
    intro x₀ hx₀
    let bound : ℝ → ℝ := fun y ↦ Real.exp ((x₀ + 1) / 8) * Real.exp (-y ^ 2)
    have hbd_int : Integrable bound (volume.restrict (Set.Ioi 0)) := by
      have hi : IntegrableOn (fun y : ℝ ↦ Real.exp (-y ^ 2)) (Set.Ioi 0) := by
        simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := 0) (b := 1)
          (by norm_num) two_pos one_pos
      exact hi.const_mul _
    have h_Ioo : ContinuousWithinAt
        (fun x ↦ ∫ y in Set.Ioi (0 : ℝ), andersonDarlingIntegrand x b y)
        (Set.Ioo 0 (x₀ + 1)) x₀ := by
      refine continuousWithinAt_of_dominated (F := fun x y ↦ andersonDarlingIntegrand x b y)
        (s := Set.Ioo 0 (x₀ + 1)) (bound := bound) (x₀ := x₀) ?_ ?_ hbd_int ?_
      · exact eventually_nhdsWithin_of_forall fun x hx ↦
          (andersonDarlingIntegrand_continuous hx.1.le hb).aestronglyMeasurable
      · refine eventually_nhdsWithin_of_forall fun x hx ↦ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
        rw [Real.norm_of_nonneg (by rw [andersonDarlingIntegrand_def]; positivity),
          andersonDarlingIntegrand_def]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
        exact (andersonDarlingIntegrand_exp_le hx.1 hb).trans (div_le_div_of_nonneg_right
          hx.2.le (by norm_num))
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
        refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun x ↦
            Real.exp ((1 / 8 : ℝ) * (x * b) / (y ^ 2 * x + b)) * Real.exp (-y ^ 2)) ?_ ?_ ?_
        · have hden : ContinuousOn (fun x : ℝ ↦ y ^ 2 * x + b) (Set.Ioi 0) :=
            ((continuous_const.mul continuous_id).add continuous_const).continuousOn
          have hcomp : ContinuousOn (fun x : ℝ ↦
              Real.exp ((1 / 8 : ℝ) * (x * b) / (y ^ 2 * x + b)) * Real.exp (-y ^ 2))
              (Set.Ioi 0) :=
            (Real.continuous_exp.continuousOn.comp
              ((continuousOn_const.mul (continuousOn_id.mul continuousOn_const)).div hden
                fun x hx ↦
                  (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg y) hx.le) hb).ne')
              (fun _ _ ↦ Set.mem_univ _)).mul continuousOn_const
          exact (hcomp x₀ hx₀).mono Set.Ioo_subset_Ioi_self
        · filter_upwards [self_mem_nhdsWithin] with x _
          rw [andersonDarlingIntegrand_def]
        · rw [andersonDarlingIntegrand_def]
    exact (h_Ioo.continuousAt (isOpen_Ioo.mem_nhds ⟨hx₀, by linarith⟩)).continuousWithinAt
  have hmul : ContinuousOn (fun x ↦
      (andersonDarlingCdfCoeff j * (x * b) ^ (-1 / 2 : ℝ) * Real.exp (-b / x)) *
      ∫ y in Set.Ioi (0 : ℝ), andersonDarlingIntegrand x b y) (Set.Ioi 0) := h1.mul h2
  exact hmul.congr fun x _ ↦ by dsimp [b]; rw [andersonDarlingTerm_def x j]

private lemma continuousOn_Ioi_andersonDarlingAsymptoticCdf :
    ContinuousOn andersonDarlingAsymptoticCdf (Set.Ioi 0) := by
  have htsum : ContinuousOn (fun x : ℝ ↦ ∑' j : ℕ, andersonDarlingTerm x j) (Set.Ioi 0) := by
    intro x₀ (hx₀ : 0 < x₀)
    let a : ℝ := x₀ / 2
    let c : ℝ := x₀ + 1
    have ha : 0 < a := by dsimp [a]; linarith
    have hc : a < c := by dsimp [a, c]; linarith
    let u : ℕ → ℝ := fun j ↦ (2 / Real.sqrt a) * Real.exp (c / 8) *
      Real.exp (-andersonDarlingScale j / c)
    have hu_sum : Summable u := by
      let r : ℝ := Real.exp (-((1 / 8 : ℝ) * Real.pi ^ 2 / c))
      have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
      refine Summable.of_norm_bounded
        ((summable_geometric_of_lt_one (Real.exp_pos _).le hr₁).mul_left
          ((2 / Real.sqrt a) * Real.exp (c / 8))) fun j ↦ ?_
      rw [Real.norm_of_nonneg (by dsimp [u]; positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have hj : (j : ℝ) ≤ (4 * (j : ℝ) + 1) ^ 2 := by
        nlinarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j]
      have hmul := mul_le_mul_of_nonneg_left hj (show 0 ≤
        (1 / 8 : ℝ) * Real.pi ^ 2 / c by positivity)
      calc -andersonDarlingScale j / c
          = -((1 / 8 : ℝ) * Real.pi ^ 2 / c * (4 * (j : ℝ) + 1) ^ 2) := by
            rw [andersonDarlingScale_def]; ring
        _ ≤ -((1 / 8 : ℝ) * Real.pi ^ 2 / c * (j : ℝ)) := neg_le_neg hmul
        _ = (j : ℝ) * -((1 / 8 : ℝ) * Real.pi ^ 2 / c) := by ring
    have hcont_Ioo : ContinuousOn (fun x : ℝ ↦ ∑' j : ℕ,
      andersonDarlingTerm x j) (Set.Ioo a c) := by
      refine continuousOn_tsum (fun j ↦ (continuousOn_Ioi_andersonDarlingTerm j).mono
        fun _ hx ↦ ha.trans hx.1) hu_sum fun j x hx ↦ ?_
      rw [Real.norm_eq_abs]
      refine (abs_andersonDarlingTerm_le (ha.trans hx.1) j).trans ?_
      have hsqrt_le : 2 / Real.sqrt x ≤ 2 / Real.sqrt a :=
        div_le_div_of_nonneg_left zero_le_two (Real.sqrt_pos.mpr ha) (Real.sqrt_le_sqrt hx.1.le)
      have hexp1 : Real.exp (x / 8) ≤ Real.exp (c / 8) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hx.2.le (by norm_num))
      have hsc_nn : 0 ≤ andersonDarlingScale j := by rw [andersonDarlingScale_def]; positivity
      have hexp2 : Real.exp (-andersonDarlingScale j / x) ≤
          Real.exp (-andersonDarlingScale j / c) := by
        rw [neg_div, neg_div]
        exact Real.exp_le_exp.mpr
          (neg_le_neg (div_le_div_of_nonneg_left hsc_nn (ha.trans hx.1) hx.2.le))
      exact mul_le_mul (mul_le_mul hsqrt_le hexp1 (Real.exp_pos _).le (by positivity))
        hexp2 (Real.exp_pos _).le (by positivity)
    exact (hcont_Ioo.continuousAt (IsOpen.mem_nhds isOpen_Ioo
      ⟨by dsimp [a]; linarith, by dsimp [c]; linarith⟩)).continuousWithinAt
  exact htsum.congr fun _ hx ↦ andersonDarlingAsymptoticCdf_of_pos hx

/-- Continuity of `Statistics.andersonDarlingAsymptoticCdf` on all of $\mathbb{R}$. -/
theorem continuous_andersonDarlingAsymptoticCdf :
    Continuous andersonDarlingAsymptoticCdf := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rcases lt_trichotomy x₀ 0 with hx0 | rfl | hx0
  · exact (continuousOn_const.congr fun _ hx ↦
      andersonDarlingAsymptoticCdf_of_nonpos (le_of_lt hx)).continuousAt
      (IsOpen.mem_nhds isOpen_Iio hx0)
  · rw [Metric.continuousAt_iff]
    intro ε hε
    let b₀ : ℝ := Real.pi ^ 2 / 8
    have hb₀ : 0 < b₀ := by dsimp [b₀]; positivity
    have hb_ge (j : ℕ) : b₀ + (j : ℝ) * b₀ ≤ andersonDarlingScale j := by
      rw [andersonDarlingScale_def]; dsimp [b₀]
      have hj : 1 + (j : ℝ) ≤ (4 * (j : ℝ) + 1) ^ 2 := by
        nlinarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j]
      nlinarith [sq_nonneg Real.pi]
    have hlim_env : Tendsto (fun x : ℝ ↦
        (2 / Real.sqrt x) * Real.exp (x / 8) *
          (Real.exp (-b₀ / x) / (1 - Real.exp (-b₀ / x)))) (𝓝[>] 0) (𝓝 0) := by
      have hinv : Tendsto (fun x : ℝ ↦ x⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
      have hsub1 : Tendsto (fun x : ℝ ↦ (2 / Real.sqrt x) * Real.exp (-b₀ / x)) (𝓝[>] 0) (𝓝 0) := by
        have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2 : ℝ) b₀ hb₀).comp hinv
        have h0 : Tendsto (fun x : ℝ ↦ 2 * ((x⁻¹) ^ (1 / 2 : ℝ) * Real.exp (-b₀ * x⁻¹)))
            (𝓝[>] 0) (𝓝 0) := by
          simpa using ht.const_mul 2
        refine h0.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
        rw [Real.inv_rpow hx.le (1 / 2 : ℝ), ← Real.sqrt_eq_rpow]
        ring_nf
      have hsub2 : Tendsto (fun x : ℝ ↦ Real.exp (x / 8) / (1 - Real.exp (-b₀ / x)))
          (𝓝[>] 0) (𝓝 1) := by
        have hnum : Tendsto (fun x : ℝ ↦ Real.exp (x / 8)) (𝓝[>] 0) (𝓝 1) := by
          have hc : ContinuousAt (fun x : ℝ ↦ Real.exp (x / 8)) 0 :=
            Real.continuous_exp.continuousAt.comp (continuous_id.div_const 8).continuousAt
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        have hexp0 : Tendsto (fun x : ℝ ↦ Real.exp (-b₀ / x)) (𝓝[>] 0) (𝓝 0) := by
          have ht := Real.tendsto_exp_atBot.comp
            (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hb₀) hinv)
          refine ht.congr fun x ↦ ?_
          change Real.exp (-b₀ * x⁻¹) = Real.exp (-b₀ / x)
          congr 1
        have hden : Tendsto (fun x : ℝ ↦ 1 - Real.exp (-b₀ / x)) (𝓝[>] 0) (𝓝 1) := by
          simpa using tendsto_const_nhds.sub hexp0
        have hd := hnum.div hden one_ne_zero
        simpa [Pi.div_def] using hd
      have hmul := hsub1.mul hsub2
      rw [zero_mul] at hmul
      refine hmul.congr fun x ↦ by ring
    have hbd_pos : ∀ x : ℝ, 0 < x →
        |andersonDarlingAsymptoticCdf x| ≤
          (2 / Real.sqrt x) * Real.exp (x / 8) *
            (Real.exp (-b₀ / x) / (1 - Real.exp (-b₀ / x))) := fun x hx ↦ by
      rw [andersonDarlingAsymptoticCdf_of_pos hx]
      let q : ℝ := Real.exp (-b₀ / x)
      have hq_nn : 0 ≤ q := (Real.exp_pos _).le
      have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hb₀) hx)
      have hgeom : Summable fun j : ℕ ↦ ((2 / Real.sqrt x) * Real.exp (x / 8) * q) * q ^ j :=
        (summable_geometric_of_lt_one hq_nn hq_lt).mul_left _
      have hle_j : ∀ j : ℕ, ‖andersonDarlingTerm x j‖ ≤
          ((2 / Real.sqrt x) * Real.exp (x / 8) * q) * q ^ j := fun j ↦ by
        rw [Real.norm_eq_abs]
        refine (abs_andersonDarlingTerm_le hx j).trans ?_
        have hexp_le : Real.exp (-andersonDarlingScale j / x) ≤ q * q ^ j := by
          dsimp [q]; rw [← Real.exp_nat_mul, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hdiv := div_le_div_of_nonneg_right (hb_ge j) hx.le
          calc -andersonDarlingScale j / x
              = -(andersonDarlingScale j / x) := by ring
            _ ≤ -((b₀ + (j : ℝ) * b₀) / x) := neg_le_neg hdiv
            _ = -b₀ / x + (j : ℝ) * (-b₀ / x) := by ring
        calc (2 / Real.sqrt x) * Real.exp (x / 8) * Real.exp (-andersonDarlingScale j / x)
            ≤ (2 / Real.sqrt x) * Real.exp (x / 8) * (q * q ^ j) :=
              mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ = ((2 / Real.sqrt x) * Real.exp (x / 8) * q) * q ^ j := by ring
      calc |∑' j : ℕ, andersonDarlingTerm x j|
          = ‖∑' j : ℕ, andersonDarlingTerm x j‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' j : ℕ, ‖andersonDarlingTerm x j‖ :=
          norm_tsum_le_tsum_norm (summable_andersonDarlingTerm hx).norm
        _ ≤ ∑' j : ℕ, ((2 / Real.sqrt x) * Real.exp (x / 8) * q) * q ^ j :=
            Summable.tsum_le_tsum hle_j (summable_andersonDarlingTerm hx).norm hgeom
        _ = (2 / Real.sqrt x) * Real.exp (x / 8) * (q / (1 - q)) := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nn hq_lt]; ring
    have hev_pos : ∀ᶠ x in 𝓝[>] (0 : ℝ), dist (andersonDarlingAsymptoticCdf x) 0 < ε := by
      have hsmall := (Metric.tendsto_nhds.mp hlim_env) ε hε
      filter_upwards [self_mem_nhdsWithin, hsmall] with x (hx : 0 < x) hlt
      rw [Real.dist_eq, sub_zero] at hlt ⊢
      exact (hbd_pos x hx).trans_lt ((le_abs_self _).trans_lt hlt)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_pos
    rcases hev_pos with ⟨δ, hδ, hball⟩
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    by_cases hx0 : 0 < x
    · have h1 := hball hx hx0
      rwa [andersonDarlingAsymptoticCdf_of_nonpos le_rfl]
    · rw [andersonDarlingAsymptoticCdf_of_nonpos (not_lt.mp hx0),
        andersonDarlingAsymptoticCdf_of_nonpos le_rfl, dist_self]
      exact hε
  · exact continuousOn_Ioi_andersonDarlingAsymptoticCdf.continuousAt
      (IsOpen.mem_nhds isOpen_Ioi hx0)

/-- **Marsaglia–Marsaglia CDF equivalence**: for every real $x$, the CDF of
`andersonDarlingLimitRV` under `andersonDarlingLimitMeasure` equals
`Statistics.andersonDarlingAsymptoticCdf x`. -/
theorem cdf_andersonDarlingLimitMeasure_eq (x : ℝ) :
    cdf (andersonDarlingLimitMeasure.map andersonDarlingLimitRV) x =
      andersonDarlingAsymptoticCdf x := by
  let ν := andersonDarlingLimitMeasure.map andersonDarlingLimitRV
  have _ : IsProbabilityMeasure ν := ⟨by
    rw [Measure.map_apply_of_aemeasurable aemeasurable_andersonDarlingLimitRV MeasurableSet.univ]
    simp⟩
  let F : ℝ → ℝ := cdf ν
  let G : ℝ → ℝ := andersonDarlingAsymptoticCdf
  have hF_nonpos (y : ℝ) (hy : y ≤ 0) : F y = 0 := by
    by_cases hylt : y < 0
    · have h0 : ν (Set.Iio 0) = 0 := by
        rw [Measure.map_apply_of_aemeasurable aemeasurable_andersonDarlingLimitRV measurableSet_Iio]
        have h_empty : andersonDarlingLimitRV ⁻¹' Set.Iio 0 = ∅ := by
          ext z; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false,
            not_lt]
          rw [andersonDarlingLimitRV_def]; exact tsum_nonneg fun _ ↦ by positivity
        rw [h_empty, measure_empty]
      exact Measure.cdf_eq_zero_of_lt_of_measure_Iio_eq_zero ν h0 hylt
    · have hy0 : y = 0 := le_antisymm hy (not_lt.mp hylt)
      subst hy0
      dsimp [F]
      rw [Measure.cdf_map andersonDarlingLimitMeasure andersonDarlingLimitRV
          aemeasurable_andersonDarlingLimitRV 0]
      have hsub : andersonDarlingLimitRV ⁻¹' Set.Iic 0 ⊆
          (fun z : ℕ → ℝ ↦ z 0) ⁻¹' {0} ∪
            {z : ℕ → ℝ | ¬∑' j : ℕ, ENNReal.ofReal ((((j : ℝ) + 1) * ((j : ℝ) + 2))⁻¹ *
              (z j) ^ 2) < ⊤} := by
        intro z hz
        by_cases hfin : ∑' j : ℕ, ENNReal.ofReal ((((j : ℝ) + 1) * ((j : ℝ) + 2))⁻¹ * (z j) ^ 2) < ⊤
        · left
          simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_singleton_iff] at hz ⊢
          have hsumm : Summable fun j : ℕ ↦ (((j : ℝ) + 1) * ((j : ℝ) + 2))⁻¹ * (z j) ^ 2 :=
            (ENNReal.summable_toReal hfin.ne).congr fun j ↦ ENNReal.toReal_ofReal (by positivity)
          have hterm0 : ((((0 : ℕ) : ℝ) + 1) * (((0 : ℕ) : ℝ) + 2))⁻¹ * (z 0) ^ 2 ≤ 0 := by
            refine (hsumm.le_tsum 0 fun _ _ ↦ by positivity).trans ?_
            simpa [andersonDarlingLimitRV_def] using hz
          have hsq0 : (z 0) ^ 2 ≤ 0 := by nlinarith
          exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
        · exact Or.inr hfin
      have hnull1 : andersonDarlingLimitMeasure ((fun z : ℕ → ℝ ↦ z 0) ⁻¹' {0}) = 0 := by
        rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton 0),
          adLimit_map_eval 0, gaussianReal_apply 0 one_ne_zero {0}]
        exact setLIntegral_measure_zero ({0} : Set ℝ) _ (measure_singleton (0 : ℝ))
      have hnull2 : andersonDarlingLimitMeasure
          {z : ℕ → ℝ | ¬∑' j : ℕ, ENNReal.ofReal ((((j : ℝ) + 1) * ((j : ℝ) + 2))⁻¹ *
            (z j) ^ 2) < ⊤} = 0 := ae_iff.mp adLimitENN_ae_lt_top
      have hmeas0 : andersonDarlingLimitMeasure (andersonDarlingLimitRV ⁻¹' Set.Iic 0) = 0 :=
        measure_mono_null hsub (measure_union_null hnull1 hnull2)
      simp [Measure.real, hmeas0]
  have h_ae_Ioi : F =ᵐ[volume.restrict (Set.Ioi 0)] G := by
    let D : ℝ → ℝ := fun x ↦ (F x - G x) * Real.exp (-x / 4)
    let uMap : ℝ → I := fun x ↦ ⟨min (max (Real.exp (-x)) 0) 1,
      le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
    have huMap_eq {x : ℝ} (hx : 0 < x) : (uMap x : ℝ) = Real.exp (-x) := by
      dsimp [uMap]
      rw [max_eq_left (Real.exp_pos _).le, min_eq_left (Real.exp_le_one_iff.mpr (by linarith))]
    have huMap_cont : Continuous uMap :=
      ((Real.continuous_exp.comp continuous_neg).max continuous_const |>.min
        continuous_const).subtype_mk _
    have huMap_inj : Set.InjOn uMap (Set.Ioi 0) := fun x hx y hy hxy ↦ by
      have h1 : Real.exp (-x) = Real.exp (-y) := by
        rw [← huMap_eq hx, ← huMap_eq hy]; exact congrArg Subtype.val hxy
      linarith [Real.exp_injective h1]
    have hF_int : IntegrableOn (fun x ↦ Real.exp (-(1 / 4 : ℝ) * x) * F x) (Set.Ioi 0) :=
      (integral_cdf_adLimitMeasure_laplace (s := 1 / 4) (by norm_num)).1
    have hG_int : IntegrableOn (fun x ↦ Real.exp (-(1 / 4 : ℝ) * x) * G x) (Set.Ioi 0) :=
      (integral_adAsymptoticCdf_laplace (s := 1 / 4) (by norm_num)).1
    have hD_int : Integrable D (volume.restrict (Set.Ioi 0)) := by
      have heq : D = fun x ↦ Real.exp (-(1 / 4 : ℝ) * x) * F x -
          Real.exp (-(1 / 4 : ℝ) * x) * G x := by
        ext x; dsimp [D]; ring_nf
      rw [heq]
      exact (hF_int.congr_fun (fun _ _ ↦ rfl) measurableSet_Ioi).sub
        (hG_int.congr_fun (fun _ _ ↦ rfl) measurableSet_Ioi)
    have h_mom (k : ℕ) :
        ∫ x in Set.Ioi (0 : ℝ), D x * (Real.exp (-x)) ^ k = 0 := by
      let s : ℝ := (k : ℝ) + 1 / 4
      have hs : 1 / 8 < s := by dsimp [s]; linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
      have h1 := integral_cdf_adLimitMeasure_laplace hs
      have h2 := integral_adAsymptoticCdf_laplace hs
      have h_eq_integrand : Set.EqOn (fun x : ℝ ↦ D x * (Real.exp (-x)) ^ k)
          (fun x : ℝ ↦ Real.exp (-s * x) * F x - Real.exp (-s * x) * G x) (Set.Ioi 0) :=
        fun x _ ↦ by
          dsimp [D, s]
          rw [← Real.exp_nat_mul, show -((k : ℝ) + 1 / 4) * x = -x / 4 + (k : ℝ) * (-x) by ring,
            Real.exp_add]
          ring
      rw [setIntegral_congr_fun measurableSet_Ioi h_eq_integrand, integral_sub h1.1 h2.1,
        h1.2, h2.2, sub_self]
    have h_poly (p : Polynomial ℝ) :
        ∫ x in Set.Ioi (0 : ℝ), D x * p.eval (Real.exp (-x)) = 0 := by
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        have hint (r : Polynomial ℝ) :
            IntegrableOn (fun x : ℝ ↦ D x * r.eval (Real.exp (-x))) (Set.Ioi 0) := by
          let B : ℝ := ∑ m ∈ r.support, |r.coeff m|
          have hrm : Measurable fun x : ℝ ↦ r.eval (Real.exp (-x)) :=
            (r.continuous.comp (Real.continuous_exp.comp continuous_neg)).measurable
          refine (hD_int.abs.const_mul B).mono'
            (hD_int.aestronglyMeasurable.mul hrm.aestronglyMeasurable)
            ((ae_restrict_iff' measurableSet_Ioi).mpr ?_)
          filter_upwards with x (hx : 0 < x)
          rw [Real.norm_eq_abs, abs_mul, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [Polynomial.eval_eq_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
          rw [abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_right (abs_nonneg _)
            (pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith)))
        have hsum : Set.EqOn (fun x ↦ D x * (p + q).eval (Real.exp (-x)))
            (fun x ↦ D x * p.eval (Real.exp (-x)) + D x * q.eval (Real.exp (-x))) (Set.Ioi 0) :=
          fun x _ ↦ by dsimp only; rw [Polynomial.eval_add, mul_add]
        rw [setIntegral_congr_fun measurableSet_Ioi hsum, integral_add (hint p) (hint q), hp, hq,
          add_zero]
      | monomial k c =>
        have hmon : Set.EqOn (fun x ↦ D x * (Polynomial.monomial k c).eval (Real.exp (-x)))
            (fun x ↦ c * (D x * (Real.exp (-x)) ^ k)) (Set.Ioi 0) := fun x _ ↦ by
          dsimp only; rw [Polynomial.eval_monomial]; ring
        rw [setIntegral_congr_fun measurableSet_Ioi hmon, integral_const_mul, h_mom k, mul_zero]
    have h_cont_zero (g : C(I, ℝ)) :
        ∫ x in Set.Ioi (0 : ℝ), D x * g (uMap x) = 0 := by
      let idI : C(I, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
      let A : Subalgebra ℝ C(I, ℝ) := Algebra.adjoin ℝ {idI}
      have hA_sep : A.SeparatesPoints := by
        intro u₁ u₂ hne
        refine ⟨idI, ?_, Subtype.coe_ne_coe.mpr hne⟩
        exact ⟨idI, Algebra.subset_adjoin (Set.mem_singleton idI), rfl⟩
      have hint_g (h : C(I, ℝ)) :
          Integrable (fun x ↦ D x * h (uMap x)) (volume.restrict (Set.Ioi 0)) := by
        let B : ℝ := ‖h‖ + 1
        refine (hD_int.abs.const_mul B).mono' ?_ ?_
        · exact (hD_int.aestronglyMeasurable.mul
            (h.continuous.measurable.comp huMap_cont.measurable).aestronglyMeasurable)
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
          rw [Real.norm_eq_abs, abs_mul]
          have hbh : |h (uMap x)| ≤ B := by
            have hnorm : ‖h (uMap x)‖ ≤ ‖h‖ := ContinuousMap.norm_coe_le_norm h (uMap x)
            rw [Real.norm_eq_abs] at hnorm
            linarith
          exact (mul_le_mul_of_nonneg_left hbh (abs_nonneg _)).trans_eq (mul_comm _ _)
      have h_eps : ∀ ε > 0, |∫ x in Set.Ioi (0 : ℝ), D x * g (uMap x)| ≤ ε := by
        intro ε hε
        let N : ℝ := (∫ x in Set.Ioi (0 : ℝ), |D x|) + 1
        have hN : 0 < N := by
          dsimp [N]
          have hnn : (0 : ℝ) ≤ ∫ x in Set.Ioi (0 : ℝ), |D x| :=
            integral_nonneg (μ := volume.restrict (Set.Ioi 0)) fun x : ℝ ↦ abs_nonneg (D x)
          linarith
        obtain ⟨fA, hfA⟩ :=
          ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
          A hA_sep g (ε / N) (div_pos hε hN)
        have hmem_range : (fA : C(I, ℝ)) ∈ (Polynomial.aeval (R := ℝ) idI).range := by
          rw [← Algebra.adjoin_singleton_eq_range_aeval ℝ idI]
          exact fA.property
        obtain ⟨p, hp⟩ := hmem_range
        have hp' : Polynomial.aeval (R := ℝ) idI p = (fA : C(I, ℝ)) := hp
        have h_aeval (q : Polynomial ℝ) (u : I) :
            Polynomial.aeval (R := ℝ) idI q u = q.eval (u : ℝ) := by
          induction q using Polynomial.induction_on' with
          | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
          | monomial k c =>
            simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial]
            rfl
        have hfA_eval (u : I) : (fA : C(I, ℝ)) u = p.eval (u : ℝ) := by
          rw [← hp', h_aeval]
        have hfA_zero : ∫ x in Set.Ioi (0 : ℝ), D x * (fA : C(I, ℝ)) (uMap x) = 0 := by
          have hcongr : Set.EqOn (fun x ↦ D x * (fA : C(I, ℝ)) (uMap x))
              (fun x ↦ D x * p.eval (Real.exp (-x))) (Set.Ioi 0) := fun x hx ↦ by
            dsimp only
            rw [hfA_eval, huMap_eq hx]
          rw [setIntegral_congr_fun measurableSet_Ioi hcongr, h_poly p]
        have hdiff_eq : |∫ x in Set.Ioi (0 : ℝ), D x * g (uMap x)| =
            |∫ x in Set.Ioi (0 : ℝ), D x * (g - (fA : C(I, ℝ))) (uMap x)| := by
          have hsub : ∫ x in Set.Ioi (0 : ℝ), D x * (g - (fA : C(I, ℝ))) (uMap x) =
              ∫ x in Set.Ioi (0 : ℝ), (D x * g (uMap x) - D x * (fA : C(I, ℝ)) (uMap x)) := by
            refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
            simp only [ContinuousMap.coe_sub, Pi.sub_apply]; ring
          rw [hsub, integral_sub (hint_g g) (hint_g (fA : C(I, ℝ))), hfA_zero, sub_zero]
        rw [hdiff_eq]
        have hbd : ∫ x in Set.Ioi (0 : ℝ), |D x * (g - (fA : C(I, ℝ))) (uMap x)| ≤
            (ε / N) * ∫ x in Set.Ioi (0 : ℝ), |D x| := by
          have hpt : ∀ x ∈ Set.Ioi (0 : ℝ),
              |D x * (g - (fA : C(I, ℝ))) (uMap x)| ≤ (ε / N) * |D x| := fun x _ ↦ by
            rw [abs_mul]
            have hle_diff : |(g - (fA : C(I, ℝ))) (uMap x)| ≤ ε / N := by
              have h1 := ContinuousMap.norm_coe_le_norm (g - (fA : C(I, ℝ))) (uMap x)
              rw [norm_sub_rev] at hfA
              simpa [Real.norm_eq_abs] using h1.trans hfA.le
            exact (mul_le_mul_of_nonneg_left hle_diff (abs_nonneg _)).trans_eq (mul_comm _ _)
          refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (hD_int.abs.const_mul (ε / N))
            ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hpt))).trans_eq ?_
          exact integral_const_mul _ _
        have hnorm_le : |∫ x in Set.Ioi (0 : ℝ), D x * (g - (fA : C(I, ℝ))) (uMap x)| ≤
            ∫ x in Set.Ioi (0 : ℝ), |D x * (g - (fA : C(I, ℝ))) (uMap x)| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := volume.restrict (Set.Ioi 0))
              (fun x ↦ D x * (g - (fA : C(I, ℝ))) (uMap x))
        refine (hnorm_le.trans hbd).trans ?_
        have hle_N : (∫ x in Set.Ioi (0 : ℝ), |D x|) ≤ N := by dsimp [N]; linarith
        calc (ε / N) * (∫ x in Set.Ioi (0 : ℝ), |D x|)
            ≤ (ε / N) * N := mul_le_mul_of_nonneg_left hle_N (by positivity)
          _ = ε := div_mul_cancel₀ ε hN.ne'
      by_contra hne
      have hpos : 0 < |∫ x in Set.Ioi (0 : ℝ), D x * g (uMap x)| := abs_pos.mpr hne
      linarith [h_eps (|∫ x in Set.Ioi (0 : ℝ), D x * g (uMap x)| / 2) (by linarith)]
    have hD_zero : D =ᵐ[volume.restrict (Set.Ioi 0)] 0 := by
      refine MeasureTheory.ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero hD_int fun K hK ↦ ?_
      have h_int_sub (C : Set ℝ) (hC_compact : IsCompact C) (hC_sub : C ⊆ Set.Ioi 0) :
          ∫ x in C, D x ∂(volume.restrict (Set.Ioi 0)) = 0 := by
        by_cases hCne : C.Nonempty
        · let S : Set I := uMap '' C
          have hS_ne : S.Nonempty := hCne.image uMap
          have hS_closed : IsClosed S := (hC_compact.image huMap_cont).isClosed
          have h_approx (m : ℕ) : ∃ g : C(I, ℝ), Set.EqOn g 1 S ∧
              Set.EqOn g 0 {u : I | ((m : ℝ) + 1)⁻¹ ≤ Metric.infDist u S} ∧
              ∀ u : I, g u ∈ Set.Icc (0 : ℝ) 1 := by
            let T : Set I := {u : I | ((m : ℝ) + 1)⁻¹ ≤ Metric.infDist u S}
            have hT_closed : IsClosed T :=
              isClosed_le continuous_const (Metric.continuous_infDist_pt S)
            have hST_disj : Disjoint S T := by
              rw [Set.disjoint_left]; intro u hu (hT : ((m : ℝ) + 1)⁻¹ ≤ Metric.infDist u S)
              rw [Metric.infDist_zero_of_mem hu] at hT
              linarith [show (0 : ℝ) < ((m : ℝ) + 1)⁻¹ by positivity]
            obtain ⟨g, hg0, hg1, hgb⟩ :=
              exists_continuous_zero_one_of_isClosed hT_closed hS_closed hST_disj.symm
            exact ⟨g, hg1, hg0, hgb⟩
          choose fn hfn_one hfn_zero hfn_bd using h_approx
          have hlim : ∀ x ∈ Set.Ioi (0 : ℝ),
              Tendsto (fun m ↦ D x * fn m (uMap x)) atTop
                (𝓝 (C.indicator D x)) := fun x hx ↦ by
            by_cases hxC : x ∈ C
            · have h1 : ∀ m, D x * fn m (uMap x) = D x := fun m ↦ by
                rw [hfn_one m (Set.mem_image_of_mem uMap hxC), Pi.one_apply, mul_one]
              simp only [Set.indicator_of_mem hxC, h1]
              exact tendsto_const_nhds
            · have hu_not : uMap x ∉ S := by
                rintro ⟨y, hyC, hy⟩
                exact hxC (huMap_inj (hC_sub hyC) hx hy ▸ hyC)
              have hpos_dist : 0 < Metric.infDist (uMap x) S :=
                (hS_closed.notMem_iff_infDist_pos hS_ne).mp hu_not
              obtain ⟨M, hM⟩ := exists_nat_one_div_lt hpos_dist
              have hev : ∀ᶠ m in atTop, D x * fn m (uMap x) = 0 := by
                rw [eventually_atTop]
                refine ⟨M, fun m hm ↦ ?_⟩
                have hm_le : ((m : ℝ) + 1)⁻¹ ≤ Metric.infDist (uMap x) S := by
                  have hle1 : ((m : ℝ) + 1 : ℝ)⁻¹ ≤ ((M : ℝ) + 1)⁻¹ :=
                    inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hm)
                  exact hle1.trans (by simpa [one_div] using hM.le)
                rw [hfn_zero m hm_le, Pi.zero_apply, mul_zero]
              simpa [Set.indicator_of_notMem hxC] using tendsto_const_nhds.congr'
                (hev.mono fun _ h ↦ h.symm)
          have hdom : Tendsto (fun m ↦ ∫ x in Set.Ioi (0 : ℝ), D x * fn m (uMap x)) atTop
              (𝓝 (∫ x in Set.Ioi (0 : ℝ), C.indicator D x)) := by
            refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖D x‖) ?_ hD_int.norm ?_ ?_
            · intro m
              exact (hD_int.aestronglyMeasurable.mul
                ((fn m).continuous.comp huMap_cont).measurable.aestronglyMeasurable)
            · intro m
              filter_upwards with x
              rw [norm_mul, Real.norm_of_nonneg (hfn_bd m (uMap x)).1]
              exact mul_le_of_le_one_right (norm_nonneg _) (hfn_bd m (uMap x)).2
            · exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hlim)
          have hzero : ∀ m : ℕ, ∫ x in Set.Ioi (0 : ℝ), D x * fn m (uMap x) = 0 :=
            fun m ↦ h_cont_zero (fn m)
          simp_rw [hzero] at hdom
          rw [← integral_indicator hC_compact.measurableSet]
          exact tendsto_nhds_unique hdom tendsto_const_nhds
        · rw [Set.not_nonempty_iff_eq_empty] at hCne
          simp [hCne]
      let Kn : ℕ → Set ℝ := fun n ↦
        K ∩ Set.Icc ((n : ℝ) + 1)⁻¹ ((n : ℝ) + 1)
      have hKn_compact (n : ℕ) : IsCompact (Kn n) := hK.inter_right isClosed_Icc
      have hKn_sub (n : ℕ) : Kn n ⊆ Set.Ioi 0 := fun x hx ↦
        lt_of_lt_of_le (by positivity) hx.2.1
      have hKn_int (n : ℕ) : ∫ x in Kn n, D x ∂(volume.restrict (Set.Ioi 0)) = 0 :=
        h_int_sub (Kn n) (hKn_compact n) (hKn_sub n)
      have hlim_K : Tendsto (fun n ↦ ∫ x in Set.Ioi (0 : ℝ), (Kn n).indicator D x) atTop
          (𝓝 (∫ x in Set.Ioi (0 : ℝ), K.indicator D x)) := by
        refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖D x‖) ?_ hD_int.norm ?_ ?_
        · exact fun n ↦ hD_int.aestronglyMeasurable.indicator (hKn_compact n).measurableSet
        · exact fun n ↦ Eventually.of_forall fun x ↦ norm_indicator_le_norm_self D x
        · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx ↦ ?_)
          by_cases hxK : x ∈ K
          · obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt hx
            obtain ⟨N₂, hN₂⟩ := exists_nat_gt x
            let N : ℕ := max N₁ N₂
            have hev : ∀ᶠ n in atTop, (Kn n).indicator D x = K.indicator D x := by
              rw [eventually_atTop]
              refine ⟨N, fun n hn ↦ ?_⟩
              have hn1 : ((n : ℝ) + 1)⁻¹ ≤ x := by
                have h1 : ((n : ℝ) + 1 : ℝ)⁻¹ ≤ ((N₁ : ℝ) + 1)⁻¹ :=
                  inv_anti₀ (by positivity)
                    (by exact_mod_cast Nat.succ_le_succ ((le_max_left N₁ N₂).trans hn))
                exact h1.trans (by simpa [one_div] using hN₁.le)
              have hn2 : x ≤ (n : ℝ) + 1 :=
                hN₂.le.trans
                  (by exact_mod_cast (le_max_right N₁ N₂).trans (hn.trans (Nat.le_succ n)))
              rw [Set.indicator_of_mem (s := Kn n) ⟨hxK, ⟨hn1, hn2⟩⟩ D,
                Set.indicator_of_mem (s := K) hxK D]
            exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
          · have h1 : ∀ n, (Kn n).indicator D x = 0 := fun n ↦
              Set.indicator_of_notMem (s := Kn n) (fun h ↦ hxK h.1) D
            simp only [Set.indicator_of_notMem (s := K) hxK D, h1]
            exact tendsto_const_nhds
      have hKn_eq : ∀ n : ℕ, ∫ x in Set.Ioi (0 : ℝ), (Kn n).indicator D x = 0 := fun n ↦
        (integral_indicator (hKn_compact n).measurableSet).trans (hKn_int n)
      simp_rw [hKn_eq] at hlim_K
      rw [← integral_indicator hK.measurableSet]
      exact tendsto_nhds_unique hlim_K tendsto_const_nhds
    filter_upwards [hD_zero, ae_restrict_mem measurableSet_Ioi] with x
      (hDx : (F x - G x) * Real.exp (-x / 4) = 0) _
    exact sub_eq_zero.mp ((mul_eq_zero.mp hDx).resolve_right (Real.exp_pos _).ne')
  by_cases hx0 : x ≤ 0
  · exact (hF_nonpos x hx0).trans (andersonDarlingAsymptoticCdf_of_nonpos hx0).symm
  · have hxpos : 0 < x := not_le.mp hx0
    have hF_ra : ContinuousWithinAt F (Set.Ici x) x := (cdf ν).right_continuous x
    have hG_ra : ContinuousWithinAt G (Set.Ici x) x :=
      (continuous_andersonDarlingAsymptoticCdf.continuousAt).continuousWithinAt
    have h_freq : ∃ᶠ y in 𝓝[>] x, F y = G y := by
      rw [Filter.frequently_iff]
      intro s hs
      rw [mem_nhdsWithin] at hs
      rcases hs with ⟨U, hU_open, hxU, hUs⟩
      have hIoo_ne : (U ∩ Set.Ioo x (x + 1)).Nonempty := by
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hU_open x hxU
        refine ⟨x + min δ 1 / 2, hδ_sub ?_, ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
          exact (half_lt_self (lt_min hδ zero_lt_one)).trans_le (min_le_left _ _)
        · exact ⟨by linarith [lt_min hδ zero_lt_one], by linarith [min_le_right δ 1]⟩
      have hpos_vol : 0 < volume (U ∩ Set.Ioo x (x + 1)) :=
        (hU_open.inter isOpen_Ioo).measure_pos volume hIoo_ne
      have hnonempty : ((U ∩ Set.Ioo x (x + 1)) ∩ {y | F y = G y}).Nonempty := by
        by_contra h_emp
        rw [Set.not_nonempty_iff_eq_empty] at h_emp
        have h0 : volume.restrict (Set.Ioi 0) (U ∩ Set.Ioo x (x + 1)) = 0 := by
          have hle : volume.restrict (Set.Ioi 0) (U ∩ Set.Ioo x (x + 1)) ≤
              volume.restrict (Set.Ioi 0) {y | F y ≠ G y} := measure_mono fun y hy ↦ by
            intro heq
            exact Set.eq_empty_iff_forall_notMem.mp h_emp y ⟨hy, heq⟩
          rw [ae_iff.mp h_ae_Ioi] at hle
          exact le_antisymm hle zero_le
        rw [Measure.restrict_apply (hU_open.inter isOpen_Ioo).measurableSet,
          (Set.inter_eq_left (s := U ∩ Set.Ioo x (x + 1)) (t := Set.Ioi 0)).mpr
            fun y hy ↦ hxpos.trans hy.2.1] at h0
        exact hpos_vol.ne' h0
      obtain ⟨y, hyU, hyF⟩ := hnonempty
      exact ⟨y, hUs ⟨hyU.1, hyU.2.1⟩, hyF⟩
    exact tendsto_nhds_unique_of_frequently_eq
      (hF_ra.mono Set.Ioi_subset_Ici_self) (hG_ra.mono Set.Ioi_subset_Ici_self) h_freq

end Statistics
