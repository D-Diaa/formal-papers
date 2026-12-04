module

public import PaperLib.Probability.RandomWalk.LatticeFourier
public import TauCeti.Probability.MarkovChain.Recurrence

import PaperLib.Probability.MarkovChain.StateLazyKernel
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Recurrence and Transience Dichotomy for Finitely Supported Lattice Random Walks

This module establishes the Chung--Fuchs recurrence and transience classification for finitely
supported random walks on `Fin d → ℤ` whose positive-probability support generates `Fin d → ℤ`
as an additive subgroup:

1. **Transience in dimension `3 ≤ d`**: without assuming zero drift, the lazy Fourier modulus
   bound `‖latticeCharFun (lazyStep μ) θ‖ ≤ exp (-c * ∑ i, θ i ^ 2)` on `fourierTorusBox d`
   and product-integral factorization yield `O(n ^ (-3 / 2))` decay of lazy return
   probabilities, establishing `μ.additiveWalk.IsTransient x`.
2. **Recurrence in dimension `d ≤ 2` under zero drift**: using the Abel resolvent (`0 < r < 1`)
   applied to `latticeCharFun (lazyStep μ)` together with the quadratic real-part bounds and the
   cubic zero-drift imaginary-part bound, `∑' n, r ^ n * ((lazyStep μ).convolutionPower n).real
   {0}` diverges as `r → 1⁻`, establishing `μ.additiveWalk.IsRecurrent x`.
3. **Complete dichotomy**: combining the above with `isTransient_additiveWalk_of_drift_ne_zero`
   yields `μ.additiveWalk.IsRecurrent x ↔ d ≤ 2 ∧ ∀ i, ∑ z ∈ S, μ.real {z} * (z i : ℝ) = 0`
   and the complementary transience characterization.
4. **Concrete examples and sharpness**: asymmetric zero-drift recurrent walks in `d = 1` and
   `d = 2`, nearest-neighbor transience in `d = 3`, and non-transience of degenerate walks in
   `d = 3` when subgroup generation fails.

## Main declarations

* `ProbabilityTheory.summable_convolutionPower_real_zero_lazyStep_of_three_le`,
  `ProbabilityTheory.isTransient_additiveWalk_of_three_le`.
* `ProbabilityTheory.isRecurrent_additiveWalk_of_zero_drift_le_two`.
* `ProbabilityTheory.isRecurrent_additiveWalk_iff_le_two_and_drift_zero`,
  `ProbabilityTheory.isTransient_additiveWalk_iff_three_le_or_drift_ne_zero`.
* `ProbabilityTheory.isRecurrent_asymmetric_zero_drift_fin_one`,
  `ProbabilityTheory.isRecurrent_asymmetric_zero_drift_fin_two`,
  `ProbabilityTheory.isTransient_simple_fin_three`,
  `ProbabilityTheory.isRecurrent_dirac_zero_fin_three`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Common Continuity and Translation Helpers -/

section Helpers

private lemma additiveWalk_pow_apply_self_eq {d : ℕ} (ν : Measure (Fin d → ℤ))
    [IsProbabilityMeasure ν] (n : ℕ) (x : Fin d → ℤ) :
    (ν.additiveWalk ^ n) x {x} = ENNReal.ofReal ((ν.convolutionPower n).real {0}) := by
  rw [Measure.additiveWalk_pow ν n, Measure.additiveWalk_apply' _ x (measurableSet_singleton x),
    show (fun b : Fin d → ℤ ↦ x + b) ⁻¹' {x} = {0} by ext b; simp,
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private lemma continuous_latticeCharFun {d : ℕ} (ν : Measure (Fin d → ℤ)) [IsFiniteMeasure ν] :
    Continuous (latticeCharFun ν) := by
  have hfn : latticeCharFun (d := d) ν = fun θ ↦
      ∫ z : Fin d → ℤ, Complex.exp (Complex.I * ∑ i : Fin d, (z i : ℂ) * (θ i : ℂ)) ∂ν :=
    latticeCharFun_def ν
  rw [hfn]
  refine MeasureTheory.continuous_of_dominated
    (fun _ ↦ Measurable.of_discrete.aestronglyMeasurable)
    (fun θ ↦ ae_of_all _ fun z ↦ ?_) (integrable_const (1 : ℝ))
    (ae_of_all _ fun z ↦ by fun_prop)
  rw [show Complex.exp (Complex.I * ∑ i : Fin d, (z i : ℂ) * (θ i : ℂ)) =
      Complex.exp (((∑ i : Fin d, (z i : ℝ) * θ i : ℝ) : ℂ) * Complex.I) by
      congr 1; push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma volume_restrict_fourierTorusBox (d : ℕ) :
    (volume : Measure (Fin d → ℝ)).restrict (fourierTorusBox d) =
      Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Icc (-Real.pi) Real.pi) := by
  rw [fourierTorusBox_def, MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi]

private lemma volume_fourierTorusBox_real (d : ℕ) :
    (volume : Measure (Fin d → ℝ)).real (fourierTorusBox d) = (2 * Real.pi) ^ d := by
  rw [measureReal_def, fourierTorusBox_def, MeasureTheory.volume_pi_pi, Real.volume_Icc]
  simp only [sub_neg_eq_add, two_mul]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity),
    ENNReal.toReal_ofReal (by positivity)]

end Helpers

/-! ### Transience in Dimension Three or Higher -/

section TransienceThreeLe

private lemma setIntegral_Icc_exp_neg_abs_le (b : ℝ) (hb : 0 < b) :
    ∫ t in Set.Icc (-Real.pi) Real.pi, Real.exp (-2 * b * |t|) ≤ b⁻¹ := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi]
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-2 * b * |t|)) volume (-Real.pi) 0 :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-2 * b * |t|)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-2 * b * |t|)) volume 0 Real.pi :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-2 * b * |t|)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hleft : ∫ t in (-Real.pi)..0, Real.exp (-2 * b * |t|) =
      ∫ t in (-Real.pi)..0, Real.exp ((2 * b) * t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
    rw [abs_of_nonpos ht.2]; congr 1; ring
  have hright : ∫ t in 0..Real.pi, Real.exp (-2 * b * |t|) =
      ∫ t in 0..Real.pi, Real.exp (-(2 * b) * t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at ht
    rw [abs_of_nonneg ht.1]; congr 1; ring
  have hval1 : ∫ t in (-Real.pi)..0, Real.exp ((2 * b) * t) =
      (2 * b)⁻¹ * (1 - Real.exp (-2 * b * Real.pi)) := by
    have hd : ∀ t ∈ Set.uIcc (-Real.pi) 0,
        HasDerivAt (fun s : ℝ ↦ (2 * b)⁻¹ * Real.exp ((2 * b) * s))
          (Real.exp ((2 * b) * t)) t := fun t _ ↦ by
      refine ((((hasDerivAt_id t).const_mul (2 * b)).exp).const_mul (2 * b)⁻¹).congr_deriv ?_
      dsimp only [id_def]
      field_simp [hb.ne']
    have hi : IntervalIntegrable (fun t : ℝ ↦ Real.exp ((2 * b) * t)) volume (-Real.pi) 0 :=
      (by fun_prop : Continuous fun t : ℝ ↦ Real.exp ((2 * b) * t)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    simp only [mul_zero, Real.exp_zero, mul_neg]
    ring_nf
  have hval2 : ∫ t in 0..Real.pi, Real.exp (-(2 * b) * t) =
      (2 * b)⁻¹ * (1 - Real.exp (-2 * b * Real.pi)) := by
    have hd : ∀ t ∈ Set.uIcc 0 Real.pi,
        HasDerivAt (fun s : ℝ ↦ -(2 * b)⁻¹ * Real.exp (-(2 * b) * s))
          (Real.exp (-(2 * b) * t)) t := fun t _ ↦ by
      refine ((((hasDerivAt_id t).const_mul (-(2 * b))).exp).const_mul
        (-(2 * b)⁻¹)).congr_deriv ?_
      dsimp only [id_def]
      field_simp [hb.ne']
    have hi : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-(2 * b) * t)) volume 0 Real.pi :=
      (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(2 * b) * t)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    simp only [mul_zero, Real.exp_zero]
    ring_nf
  rw [hleft, hright, hval1, hval2]
  have hle : (2 * b)⁻¹ * (1 - Real.exp (-2 * b * Real.pi)) ≤ (2 * b)⁻¹ := by
    nlinarith [inv_pos.mpr (by positivity : 0 < 2 * b), Real.exp_pos (-2 * b * Real.pi)]
  linarith [show (2 * b)⁻¹ + (2 * b)⁻¹ = b⁻¹ by field_simp [hb.ne']; ring]

private lemma setIntegral_Icc_exp_neg_mul_sq_le {a : ℝ} (ha : 0 < a) :
    ∫ t in Set.Icc (-Real.pi) Real.pi, Real.exp (-a * t ^ 2) ≤
      Real.exp 1 / Real.sqrt a := by
  let b : ℝ := Real.sqrt a
  have hb : 0 < b := Real.sqrt_pos.mpr ha
  have hpt : ∀ t : ℝ, Real.exp (-a * t ^ 2) ≤ Real.exp 1 * Real.exp (-2 * b * |t|) := fun t ↦ by
    have hsq : 0 ≤ (b * |t| - 1) ^ 2 := sq_nonneg _
    have hb2 : b ^ 2 = a := Real.sq_sqrt ha.le
    have hexp : -a * t ^ 2 ≤ 1 + (-2 * b * |t|) := by
      have h1 : b ^ 2 * |t| ^ 2 = a * t ^ 2 := by rw [hb2, sq_abs]
      linarith
    calc Real.exp (-a * t ^ 2) ≤ Real.exp (1 + (-2 * b * |t|)) := Real.exp_le_exp.mpr hexp
      _ = Real.exp 1 * Real.exp (-2 * b * |t|) := Real.exp_add 1 _
  have hint1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t ^ 2)) (Set.Icc (-Real.pi) Real.pi) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-a * t ^ 2)).integrableOn_Icc
  have hint2 : IntegrableOn (fun t : ℝ ↦ Real.exp 1 * Real.exp (-2 * b * |t|))
      (Set.Icc (-Real.pi) Real.pi) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.exp 1 * Real.exp (-2 * b * |t|)).integrableOn_Icc
  calc ∫ t in Set.Icc (-Real.pi) Real.pi, Real.exp (-a * t ^ 2)
      ≤ ∫ t in Set.Icc (-Real.pi) Real.pi, Real.exp 1 * Real.exp (-2 * b * |t|) :=
        setIntegral_mono_on hint1 hint2 measurableSet_Icc fun t _ ↦ hpt t
    _ = Real.exp 1 * ∫ t in Set.Icc (-Real.pi) Real.pi, Real.exp (-2 * b * |t|) :=
        MeasureTheory.integral_const_mul _ _
    _ ≤ Real.exp 1 * b⁻¹ :=
        mul_le_mul_of_nonneg_left (setIntegral_Icc_exp_neg_abs_le b hb) (Real.exp_pos 1).le
    _ = Real.exp 1 / Real.sqrt a := div_eq_mul_inv (Real.exp 1) b

private lemma setIntegral_fourierTorusBox_exp_neg_mul_sum_sq_le (d : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ θ in fourierTorusBox d, Real.exp (-a * ∑ i : Fin d, θ i ^ 2) ≤
      (Real.exp 1 / Real.sqrt a) ^ d := by
  have hprod : (fun θ : Fin d → ℝ ↦ Real.exp (-a * ∑ i : Fin d, θ i ^ 2)) =
      fun θ : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-a * θ i ^ 2) := by
    ext θ; rw [Finset.mul_sum, Real.exp_sum]
  have : ∀ _ : Fin d,
      IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Icc (-Real.pi) Real.pi)) :=
    fun _ ↦ isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  rw [hprod, volume_restrict_fourierTorusBox, MeasureTheory.integral_fintype_prod_eq_prod
    (fun (_ : Fin d) (t : ℝ) ↦ Real.exp (-a * t ^ 2))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine pow_le_pow_left₀ ?_ (setIntegral_Icc_exp_neg_mul_sq_le ha) d
  exact setIntegral_nonneg measurableSet_Icc fun _ _ ↦ (Real.exp_pos _).le

/-- Summability of `n`-step lazy return probabilities `((lazyStep μ).convolutionPower n).real {0}`
in dimensions `3 ≤ d` whenever the positive-probability support generates `Fin d → ℤ`. -/
theorem summable_convolutionPower_real_zero_lazyStep_of_three_le {d : ℕ}
    {μ : Measure (Fin d → ℤ)} [IsProbabilityMeasure μ] {S : Finset (Fin d → ℤ)}
    (hS : μ (S : Set (Fin d → ℤ)) = 1)
    (hgen : AddSubgroup.closure {z ∈ S | 0 < μ {z}} = ⊤) (hd : 3 ≤ d) :
    Summable fun n : ℕ ↦ ((lazyStep μ).convolutionPower n).real {0} := by
  obtain ⟨c, hc, hnorm⟩ := exists_pos_norm_latticeCharFun_lazy_le_exp hS hgen
  let ν := lazyStep μ
  let C : ℝ := ((2 * Real.pi) ^ d)⁻¹ * (Real.exp 1 / Real.sqrt c) ^ d
  have hC : 0 ≤ C := by positivity
  have hbound : ∀ n : ℕ, (ν.convolutionPower (n + 1)).real {0} ≤
      C * (((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := fun n ↦ by
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hcn_pos : 0 < c * ((n + 1 : ℕ) : ℝ) := mul_pos hc hn_pos
    have hint1 : IntegrableOn (fun θ : Fin d → ℝ ↦ ‖latticeCharFun ν θ‖ ^ (n + 1))
        (fourierTorusBox d) :=
      ((continuous_latticeCharFun ν).norm.pow (n + 1)).continuousOn.integrableOn_compact
        (isCompact_fourierTorusBox d)
    have hint2 : IntegrableOn
        (fun θ : Fin d → ℝ ↦ Real.exp (-(c * ((n + 1 : ℕ) : ℝ)) * ∑ i : Fin d, θ i ^ 2))
        (fourierTorusBox d) :=
      (by fun_prop : Continuous fun θ : Fin d → ℝ ↦
        Real.exp (-(c * ((n + 1 : ℕ) : ℝ)) * ∑ i : Fin d, θ i ^ 2)).continuousOn
          |>.integrableOn_compact (isCompact_fourierTorusBox d)
    have hpt : ∀ θ ∈ fourierTorusBox d, ‖latticeCharFun ν θ‖ ^ (n + 1) ≤
        Real.exp (-(c * ((n + 1 : ℕ) : ℝ)) * ∑ i : Fin d, θ i ^ 2) := fun θ hθ ↦ by
      calc ‖latticeCharFun ν θ‖ ^ (n + 1)
          ≤ (Real.exp (-c * ∑ i : Fin d, θ i ^ 2)) ^ (n + 1) :=
            pow_le_pow_left₀ (norm_nonneg _) (hnorm θ hθ) (n + 1)
        _ = Real.exp (((n + 1 : ℕ) : ℝ) * (-c * ∑ i : Fin d, θ i ^ 2)) :=
            (Real.exp_nat_mul _ (n + 1)).symm
        _ = Real.exp (-(c * ((n + 1 : ℕ) : ℝ)) * ∑ i : Fin d, θ i ^ 2) := by
            congr 1; ring
    have hint_le : ∫ θ in fourierTorusBox d, ‖latticeCharFun ν θ‖ ^ (n + 1) ≤
        (Real.exp 1 / Real.sqrt (c * ((n + 1 : ℕ) : ℝ))) ^ d :=
      (setIntegral_mono_on hint1 hint2 (measurableSet_fourierTorusBox d) hpt).trans
        (setIntegral_fourierTorusBox_exp_neg_mul_sum_sq_le d hcn_pos)
    have hpow_le : (Real.exp 1 / Real.sqrt (c * ((n + 1 : ℕ) : ℝ))) ^ d ≤
        (Real.exp 1 / Real.sqrt c) ^ d * (((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
      have hsqrt_ge_one : 1 ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_pos n)
      have hpow3 : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 3 ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) ^ d :=
        pow_le_pow_right₀ hsqrt_ge_one hd
      have hinv : (Real.sqrt ((n + 1 : ℕ) : ℝ) ^ d)⁻¹ ≤
          (Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 3)⁻¹ :=
        inv_anti₀ (by positivity) hpow3
      have hrpow3 : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 3 = ((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
        norm_num
      calc (Real.exp 1 / Real.sqrt (c * ((n + 1 : ℕ) : ℝ))) ^ d
          = (Real.exp 1 / (Real.sqrt c * Real.sqrt ((n + 1 : ℕ) : ℝ))) ^ d := by
            rw [Real.sqrt_mul hc.le]
        _ = (Real.exp 1 / Real.sqrt c) ^ d * (Real.sqrt ((n + 1 : ℕ) : ℝ) ^ d)⁻¹ := by
            rw [div_mul_eq_div_div, div_pow, div_eq_mul_inv]
        _ ≤ (Real.exp 1 / Real.sqrt c) ^ d * (Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 3)⁻¹ :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = (Real.exp 1 / Real.sqrt c) ^ d * (((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
            rw [hrpow3]
    calc (ν.convolutionPower (n + 1)).real {0}
        ≤ ((2 * Real.pi) ^ d)⁻¹ * ∫ θ in fourierTorusBox d, ‖latticeCharFun ν θ‖ ^ (n + 1) :=
          convolutionPower_real_singleton_le ν (n + 1) 0
      _ ≤ ((2 * Real.pi) ^ d)⁻¹ * (Real.exp 1 / Real.sqrt (c * ((n + 1 : ℕ) : ℝ))) ^ d :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ ≤ ((2 * Real.pi) ^ d)⁻¹ *
            ((Real.exp 1 / Real.sqrt c) ^ d * (((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2))⁻¹) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = C * (((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by simp only [C]; ring
  have hp : Summable (fun n : ℕ ↦ ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹) :=
    (Real.summable_nat_rpow_inv (p := (3 : ℝ) / 2)).mpr (by norm_num)
  have hshift : Summable (fun n : ℕ ↦ C * (((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2))⁻¹) :=
    (hp.comp_injective Nat.succ_injective).mul_left C
  have hsum_succ : Summable (fun n : ℕ ↦ (ν.convolutionPower (n + 1)).real {0}) :=
    hshift.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hbound
  exact (summable_nat_add_iff 1).mp hsum_succ

/-- **Higher-dimensional transience**: if `3 ≤ d` and `μ` is a finitely supported probability
measure on `Fin d → ℤ` whose positive-probability support generates `Fin d → ℤ` as an additive
subgroup, then `μ.additiveWalk` is transient at every state `x : Fin d → ℤ`. -/
theorem isTransient_additiveWalk_of_three_le {d : ℕ}
    {μ : Measure (Fin d → ℤ)} [IsProbabilityMeasure μ] {S : Finset (Fin d → ℤ)}
    (hS : μ (S : Set (Fin d → ℤ)) = 1)
    (hgen : AddSubgroup.closure {z ∈ S | 0 < μ {z}} = ⊤) (hd : 3 ≤ d) (x : Fin d → ℤ) :
    μ.additiveWalk.IsTransient x := by
  have hlt_top : ∑' n : ℕ, ((μ.additiveWalk).stdLazyKernel ^ n) x {x} < ⊤ := by
    simp_rw [← additiveWalk_lazyStep μ, additiveWalk_pow_apply_self_eq (lazyStep μ) _ x]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg)
      (summable_convolutionPower_real_zero_lazyStep_of_three_le hS hgen hd)]
    exact ENNReal.ofReal_lt_top
  have htrans_std : (μ.additiveWalk).stdLazyKernel.IsTransient x := by
    rw [Kernel.isTransient_iff, Kernel.isRecurrent_iff_tsum_eq_top]
    exact hlt_top.ne
  exact (Kernel.isTransient_stdLazyKernel_iff μ.additiveWalk x).mp htrans_std

end TransienceThreeLe

/-! ### Recurrence in Dimension at Most Two under Zero Drift -/

section RecurrenceLeTwo

private lemma resolvent_sub_mul_ne_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {w : ℂ}
    (hw : ‖w‖ ≤ 1) : 1 - (r : ℂ) * w ≠ 0 := by
  intro hzero
  have h1 : ‖(r : ℂ) * w‖ = 1 := by rw [← sub_eq_zero.mp hzero, norm_one]
  have h2 : ‖(r : ℂ) * w‖ ≤ r := by
    calc ‖(r : ℂ) * w‖ = ‖(r : ℂ)‖ * ‖w‖ := norm_mul _ _
      _ = r * ‖w‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
      _ ≤ r * 1 := mul_le_mul_of_nonneg_left hw hr0.le
      _ = r := mul_one r
  linarith

private lemma resolvent_inv_re_eq {r : ℝ} (w : ℂ) :
    ((1 - (r : ℂ) * w)⁻¹).re = (1 - r * w.re) / ‖1 - (r : ℂ) * w‖ ^ 2 := by
  rw [Complex.inv_re, Complex.normSq_eq_norm_sq, Complex.sub_re, Complex.one_re,
    Complex.re_ofReal_mul]

private lemma resolvent_inv_re_nonneg {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {w : ℂ}
    (hw : ‖w‖ ≤ 1) : 0 ≤ ((1 - (r : ℂ) * w)⁻¹).re := by
  rw [resolvent_inv_re_eq]
  have hre : w.re ≤ 1 := (Complex.re_le_norm w).trans hw
  exact div_nonneg (by nlinarith) (sq_nonneg _)

private lemma norm_sq_one_sub_mul_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {w : ℂ}
    (hw : ‖w‖ ≤ 1) :
    ‖1 - (r : ℂ) * w‖ ^ 2 ≤ 2 * (1 - r) ^ 2 + 2 * (1 - w.re) ^ 2 + w.im ^ 2 := by
  have hre : w.re ≤ 1 := (Complex.re_le_norm w).trans hw
  have hsq : ‖1 - (r : ℂ) * w‖ ^ 2 = (1 - r * w.re) ^ 2 + (r * w.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul, Complex.sub_im,
      Complex.one_im, Complex.im_ofReal_mul, zero_sub]
    ring
  have h1 : 1 - r * w.re = (1 - r) + r * (1 - w.re) := by ring
  have h2 : (1 - r) + r * (1 - w.re) ≤ (1 - r) + (1 - w.re) := by
    nlinarith [sub_nonneg.mpr hre]
  have h3 : 0 ≤ (1 - r) + r * (1 - w.re) := by
    nlinarith [sub_pos.mpr hr1, sub_nonneg.mpr hre]
  have hsq1 : (1 - r * w.re) ^ 2 ≤ 2 * (1 - r) ^ 2 + 2 * (1 - w.re) ^ 2 := by
    calc (1 - r * w.re) ^ 2 ≤ ((1 - r) + (1 - w.re)) ^ 2 := by
          rw [h1]; exact pow_le_pow_left₀ h3 h2 2
      _ ≤ 2 * (1 - r) ^ 2 + 2 * (1 - w.re) ^ 2 := by
          nlinarith [sq_nonneg ((1 - r) - (1 - w.re))]
  have hsq2 : (r * w.im) ^ 2 ≤ w.im ^ 2 := by
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    calc (r * w.im) ^ 2 = r ^ 2 * w.im ^ 2 := by ring
      _ ≤ 1 * w.im ^ 2 := mul_le_mul_of_nonneg_right hr2 (sq_nonneg _)
      _ = w.im ^ 2 := one_mul _
  linarith

private lemma abel_resolvent_identity {d : ℕ} (μ : Measure (Fin d → ℤ))
    [IsProbabilityMeasure μ] (hsum : Summable fun n : ℕ ↦ (μ.convolutionPower n).real {0})
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∑' n : ℕ, r ^ n * (μ.convolutionPower n).real {0} =
      ((2 * Real.pi) ^ d)⁻¹ * ∫ θ in fourierTorusBox d,
        ((1 - (r : ℂ) * latticeCharFun μ θ)⁻¹).re := by
  let p : ℕ → ℝ := fun n ↦ (μ.convolutionPower n).real {0}
  have hsum_rp : Summable (fun n ↦ r ^ n * p n) :=
    hsum.of_nonneg_of_le (fun n ↦ mul_nonneg (pow_nonneg hr0.le n) measureReal_nonneg)
      fun n ↦ mul_le_of_le_one_left measureReal_nonneg (pow_le_one₀ hr0.le hr1.le)
  let μB : Measure (Fin d → ℝ) := (volume : Measure (Fin d → ℝ)).restrict (fourierTorusBox d)
  have : IsFiniteMeasure μB := isFiniteMeasure_restrict.mpr (volume_fourierTorusBox_lt_top d).ne
  let F : ℕ → (Fin d → ℝ) → ℂ := fun n θ ↦ ((r : ℂ) * latticeCharFun μ θ) ^ n
  have hcont_r : Continuous fun θ : Fin d → ℝ ↦ (r : ℂ) * latticeCharFun μ θ :=
    continuous_const.mul (continuous_latticeCharFun μ)
  have hF_int : ∀ n : ℕ, Integrable (F n) μB := fun n ↦
    (hcont_r.pow n).continuousOn.integrableOn_compact (isCompact_fourierTorusBox d)
  have hF_norm : ∀ n : ℕ, ∫ θ, ‖F n θ‖ ∂μB ≤ (2 * Real.pi) ^ d * r ^ n := fun n ↦ by
    have hle : ∀ θ : Fin d → ℝ, ‖F n θ‖ ≤ r ^ n := fun θ ↦ by
      calc ‖((r : ℂ) * latticeCharFun μ θ) ^ n‖
          = (‖(r : ℂ)‖ * ‖latticeCharFun μ θ‖) ^ n := by rw [norm_pow, norm_mul]
        _ = (r * ‖latticeCharFun μ θ‖) ^ n := by
            rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
        _ ≤ (r * 1) ^ n := pow_le_pow_left₀ (mul_nonneg hr0.le (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (norm_latticeCharFun_le_one μ θ) hr0.le) n
        _ = r ^ n := by rw [mul_one]
    calc ∫ θ, ‖F n θ‖ ∂μB ≤ ∫ _ : Fin d → ℝ, r ^ n ∂μB :=
          integral_mono (hF_int n).norm (integrable_const _) hle
      _ = μB.real Set.univ * r ^ n := by simp [MeasureTheory.integral_const, smul_eq_mul]
      _ = (2 * Real.pi) ^ d * r ^ n := by
          rw [show μB.real Set.univ = (volume : Measure (Fin d → ℝ)).real (fourierTorusBox d) by
            simp [μB, measureReal_def], volume_fourierTorusBox_real]
  have hF_sum : Summable fun n : ℕ ↦ ∫ θ, ‖F n θ‖ ∂μB :=
    ((summable_geometric_of_lt_one hr0.le hr1).mul_left ((2 * Real.pi) ^ d)).of_nonneg_of_le
      (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_norm
  have hterm : ∀ n : ℕ, ((r ^ n * p n : ℝ) : ℂ) =
      ((2 * (Real.pi : ℂ)) ^ d)⁻¹ * ∫ θ, F n θ ∂μB := fun n ↦ by
    have hinv := ofReal_convolutionPower_real_singleton_eq μ n 0
    have hzero : (fun θ : Fin d → ℝ ↦
        Complex.exp (-Complex.I * ∑ i : Fin d, ((0 : Fin d → ℤ) i : ℂ) * (θ i : ℂ)) *
          (latticeCharFun μ θ) ^ n) = fun θ ↦ (latticeCharFun μ θ) ^ n := by
      ext θ; simp
    rw [hzero] at hinv
    calc ((r ^ n * p n : ℝ) : ℂ) = (r : ℂ) ^ n * (p n : ℂ) := by push_cast; rfl
      _ = (r : ℂ) ^ n * (((2 * (Real.pi : ℂ)) ^ d)⁻¹ *
            ∫ θ in fourierTorusBox d, (latticeCharFun μ θ) ^ n) := by rw [hinv]
      _ = ((2 * (Real.pi : ℂ)) ^ d)⁻¹ *
            ((r : ℂ) ^ n * ∫ θ, (latticeCharFun μ θ) ^ n ∂μB) := by ring
      _ = ((2 * (Real.pi : ℂ)) ^ d)⁻¹ * ∫ θ, F n θ ∂μB := by
            rw [← integral_const_mul]
            congr 2; ext θ; simp only [F, mul_pow]
  have htsum_pt : ∀ θ : Fin d → ℝ,
      ∑' n : ℕ, F n θ = (1 - (r : ℂ) * latticeCharFun μ θ)⁻¹ := fun θ ↦ by
    refine tsum_geometric_of_norm_lt_one ?_
    calc ‖(r : ℂ) * latticeCharFun μ θ‖ = ‖(r : ℂ)‖ * ‖latticeCharFun μ θ‖ := norm_mul _ _
      _ = r * ‖latticeCharFun μ θ‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
      _ ≤ r * 1 := mul_le_mul_of_nonneg_left (norm_latticeCharFun_le_one μ θ) hr0.le
      _ < 1 := by linarith
  have hres_int : Integrable (fun θ : Fin d → ℝ ↦ (1 - (r : ℂ) * latticeCharFun μ θ)⁻¹) μB := by
    have hcont : Continuous fun θ : Fin d → ℝ ↦ (1 - (r : ℂ) * latticeCharFun μ θ)⁻¹ :=
      Continuous.inv₀ (continuous_const.sub hcont_r) fun θ ↦
        resolvent_sub_mul_ne_zero hr0 hr1 (norm_latticeCharFun_le_one μ θ)
    exact hcont.continuousOn.integrableOn_compact (isCompact_fourierTorusBox d)
  have hsum_int : Summable (fun n : ℕ ↦ ∫ θ, F n θ ∂μB) :=
    hF_sum.of_norm_bounded fun n ↦ norm_integral_le_integral_norm _
  have hcomplex : ((∑' n : ℕ, r ^ n * p n : ℝ) : ℂ) =
      ((2 * (Real.pi : ℂ)) ^ d)⁻¹ * ∫ θ in fourierTorusBox d,
        (1 - (r : ℂ) * latticeCharFun μ θ)⁻¹ := by
    rw [Complex.ofReal_tsum]
    simp_rw [hterm]
    rw [hsum_int.tsum_mul_left, MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
    simp_rw [htsum_pt]; rfl
  have hre := congrArg Complex.re hcomplex
  rw [Complex.ofReal_re] at hre
  have hcof : ((2 * (Real.pi : ℂ)) ^ d)⁻¹ = ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcof, Complex.re_ofReal_mul] at hre
  exact hre.trans (congrArg _ (integral_re hres_int).symm)

private lemma continuous_resolvent_inv_re {d : ℕ} (μ : Measure (Fin d → ℤ))
    [IsProbabilityMeasure μ] {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Continuous fun θ : Fin d → ℝ ↦ ((1 - (r : ℂ) * latticeCharFun μ θ)⁻¹).re := by
  have hcont_r : Continuous fun θ : Fin d → ℝ ↦ (r : ℂ) * latticeCharFun μ θ :=
    continuous_const.mul (continuous_latticeCharFun μ)
  exact Complex.continuous_re.comp <| Continuous.inv₀ (continuous_const.sub hcont_r)
    fun θ ↦ resolvent_sub_mul_ne_zero hr0 hr1 (norm_latticeCharFun_le_one μ θ)

private lemma setIntegral_resolvent_le_tsum {d : ℕ} (μ : Measure (Fin d → ℤ))
    [IsProbabilityMeasure μ] (hsum : Summable fun n : ℕ ↦ (μ.convolutionPower n).real {0})
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ θ in fourierTorusBox d, ((1 - (r : ℂ) * latticeCharFun μ θ)⁻¹).re ≤
      (2 * Real.pi) ^ d * ∑' n : ℕ, (μ.convolutionPower n).real {0} := by
  have hsum_rp : Summable (fun n : ℕ ↦ r ^ n * (μ.convolutionPower n).real {0}) :=
    hsum.of_nonneg_of_le (fun n ↦ mul_nonneg (pow_nonneg hr0.le n) measureReal_nonneg)
      fun n ↦ mul_le_of_le_one_left measureReal_nonneg (pow_le_one₀ hr0.le hr1.le)
  have htsum_le : ∑' n : ℕ, r ^ n * (μ.convolutionPower n).real {0} ≤
      ∑' n : ℕ, (μ.convolutionPower n).real {0} :=
    hsum_rp.tsum_le_tsum (fun n ↦ mul_le_of_le_one_left measureReal_nonneg
      (pow_le_one₀ hr0.le hr1.le)) hsum
  have hid := abel_resolvent_identity μ hsum hr0 hr1
  have hpos : 0 < (2 * Real.pi) ^ d := by positivity
  calc ∫ θ in fourierTorusBox d, ((1 - (r : ℂ) * latticeCharFun μ θ)⁻¹).re
      = (2 * Real.pi) ^ d * ∑' n : ℕ, r ^ n * (μ.convolutionPower n).real {0} := by
          rw [hid, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    _ ≤ (2 * Real.pi) ^ d * ∑' n : ℕ, (μ.convolutionPower n).real {0} :=
          mul_le_mul_of_nonneg_left htsum_le hpos.le

private lemma not_summable_convolutionPower_real_zero_lazy_one
    {μ : Measure (Fin 1 → ℤ)} [IsProbabilityMeasure μ] {S : Finset (Fin 1 → ℤ)}
    (hS : μ (S : Set (Fin 1 → ℤ)) = 1)
    (hm : ∀ i : Fin 1, ∑ z ∈ S, μ.real {z} * (z i : ℝ) = 0) :
    ¬ Summable fun n : ℕ ↦ ((lazyStep μ).convolutionPower n).real {0} := by
  intro hsum
  let ν := lazyStep μ
  let T : ℝ := ∑' n : ℕ, (ν.convolutionPower n).real {0}
  have hT_nn : 0 ≤ T := tsum_nonneg fun _ ↦ measureReal_nonneg
  let C_re : ℝ := (1 / 4 : ℝ) * ∑ z ∈ S, μ.real {z} * ∑ i : Fin 1, (z i : ℝ) ^ 2
  let C_im : ℝ := (1 / 12 : ℝ) * ∑ z ∈ S, μ.real {z} *
    (∑ i : Fin 1, (z i : ℝ) ^ 2) ^ ((3 : ℝ) / 2)
  have hCre_nn : 0 ≤ C_re := mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun z _ ↦ mul_nonneg measureReal_nonneg
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hCim_nn : 0 ≤ C_im := mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun z _ ↦ mul_nonneg measureReal_nonneg (by positivity))
  let K : ℝ := 2 + 2 * C_re ^ 2 + C_im ^ 2
  have hK_ge : 2 ≤ K := by nlinarith [sq_nonneg C_re, sq_nonneg C_im]
  have hK_pos : 0 < K := by linarith
  let M₀ : ℝ := 2 + K * Real.pi * (T + 1)
  have hM₀_ge : 2 ≤ M₀ := by
    have : 0 ≤ K * Real.pi * (T + 1) := by positivity
    linarith
  have hM₀_pos : 0 < M₀ := by linarith
  let ε : ℝ := (M₀ ^ 2)⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr (sq_pos_of_pos hM₀_pos)
  have hε_le : ε ≤ 1 / 4 := by
    rw [inv_le_comm₀ (sq_pos_of_pos hM₀_pos) (by norm_num)]
    nlinarith
  let r : ℝ := 1 - ε
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  have hsqrt_ε : Real.sqrt ε = M₀⁻¹ := by
    rw [Real.sqrt_inv, Real.sqrt_sq hM₀_pos.le]
  have hsqrt_le_one : Real.sqrt ε ≤ 1 / 2 := by
    rw [hsqrt_ε, inv_le_comm₀ hM₀_pos (by norm_num)]
    linarith
  let B : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (-Real.sqrt ε) (Real.sqrt ε)
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hB_sub : B ⊆ fourierTorusBox 1 := fun θ hθ ↦ by
    rw [mem_fourierTorusBox]
    intro i
    have hi := hθ i (Set.mem_univ i)
    have hpi : (1 / 2 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    exact ⟨by linarith [hi.1, hsqrt_le_one, hpi], by linarith [hi.2, hsqrt_le_one, hpi]⟩
  have hB_vol : (volume : Measure (Fin 1 → ℝ)).real B = 2 * Real.sqrt ε := by
    rw [measureReal_def, MeasureTheory.volume_pi_pi, Real.volume_Icc, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, pow_one,
      ENNReal.toReal_ofReal (by linarith [Real.sqrt_nonneg ε])]
    ring
  have hpt : ∀ θ ∈ B, (K * ε)⁻¹ ≤ ((1 - (r : ℂ) * latticeCharFun ν θ)⁻¹).re := fun θ hθ ↦ by
    let w : ℂ := latticeCharFun ν θ
    have hw : ‖w‖ ≤ 1 := norm_latticeCharFun_le_one ν θ
    let Q : ℝ := ∑ i : Fin 1, θ i ^ 2
    have hθ0 : |θ 0| ≤ Real.sqrt ε := by
      have hmem := hθ 0 (Set.mem_univ 0)
      exact abs_le.mpr ⟨hmem.1, hmem.2⟩
    have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hQ_le_ε : Q ≤ ε := by
      have hsq : θ 0 ^ 2 ≤ ε := by
        calc θ 0 ^ 2 = |θ 0| ^ 2 := (sq_abs _).symm
          _ ≤ (Real.sqrt ε) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hθ0 2
          _ = ε := Real.sq_sqrt hε_pos.le
      simpa [Q] using hsq
    have hQ_le_one : Q ≤ 1 := hQ_le_ε.trans (by linarith)
    have h1re : 1 - w.re ≤ C_re * ε :=
      (one_sub_re_latticeCharFun_lazy_le hS θ).trans
        (mul_le_mul_of_nonneg_left hQ_le_ε hCre_nn)
    have him_sq : w.im ^ 2 ≤ C_im ^ 2 * ε ^ 2 := by
      have habs := abs_im_latticeCharFun_lazy_le hS hm θ
      have hsq : w.im ^ 2 ≤ C_im ^ 2 * (Q ^ ((3 : ℝ) / 2)) ^ 2 := by
        calc w.im ^ 2 = |w.im| ^ 2 := (sq_abs _).symm
          _ ≤ (C_im * Q ^ ((3 : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = C_im ^ 2 * (Q ^ ((3 : ℝ) / 2)) ^ 2 := by ring
      have hq3 : (Q ^ ((3 : ℝ) / 2)) ^ 2 = Q ^ 3 := by
        rw [← Real.rpow_natCast (Q ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hQ_nn]
        norm_num
      have hq32 : Q ^ 3 ≤ Q ^ 2 := by nlinarith [sq_nonneg Q]
      have hq2ε : Q ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ hQ_nn hQ_le_ε 2
      calc w.im ^ 2 ≤ C_im ^ 2 * Q ^ 3 := by simpa [hq3] using hsq
        _ ≤ C_im ^ 2 * ε ^ 2 := mul_le_mul_of_nonneg_left (hq32.trans hq2ε) (sq_nonneg _)
    have hden : ‖1 - (r : ℂ) * w‖ ^ 2 ≤ K * ε ^ 2 := by
      have hns := norm_sq_one_sub_mul_le hr0 hr1 hw
      have h1re_sq : (1 - w.re) ^ 2 ≤ C_re ^ 2 * ε ^ 2 := by
        have hnn : 0 ≤ 1 - w.re := sub_nonneg.mpr ((Complex.re_le_norm w).trans hw)
        calc (1 - w.re) ^ 2 ≤ (C_re * ε) ^ 2 := pow_le_pow_left₀ hnn h1re 2
          _ = C_re ^ 2 * ε ^ 2 := by ring
      have hr1_eq : 1 - r = ε := by simp [r]
      rw [hr1_eq] at hns
      calc ‖1 - (r : ℂ) * w‖ ^ 2 ≤ 2 * ε ^ 2 + 2 * (1 - w.re) ^ 2 + w.im ^ 2 := hns
        _ ≤ 2 * ε ^ 2 + 2 * (C_re ^ 2 * ε ^ 2) + C_im ^ 2 * ε ^ 2 := by linarith
        _ = K * ε ^ 2 := by simp only [K]; ring
    have hden_pos : 0 < ‖1 - (r : ℂ) * w‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (resolvent_sub_mul_ne_zero hr0 hr1 hw))
    have hnum : ε ≤ 1 - r * w.re := by
      have hnn : 0 ≤ 1 - w.re := sub_nonneg.mpr ((Complex.re_le_norm w).trans hw)
      have h1 : 1 - r * w.re = ε + r * (1 - w.re) := by simp [r]; ring
      nlinarith
    rw [resolvent_inv_re_eq]
    calc (K * ε)⁻¹ = ε / (K * ε ^ 2) := by field_simp [hK_pos.ne', hε_pos.ne']
      _ ≤ (1 - r * w.re) / (K * ε ^ 2) :=
          div_le_div_of_nonneg_right hnum (mul_nonneg hK_pos.le (sq_nonneg _))
      _ ≤ (1 - r * w.re) / ‖1 - (r : ℂ) * w‖ ^ 2 :=
          div_le_div_of_nonneg_left (by linarith) hden_pos hden
  have hint_res : IntegrableOn
      (fun θ : Fin 1 → ℝ ↦ ((1 - (r : ℂ) * latticeCharFun ν θ)⁻¹).re) (fourierTorusBox 1) :=
    (continuous_resolvent_inv_re ν hr0 hr1).continuousOn.integrableOn_compact
      (isCompact_fourierTorusBox 1)
  have hint_B : IntegrableOn
      (fun θ : Fin 1 → ℝ ↦ ((1 - (r : ℂ) * latticeCharFun ν θ)⁻¹).re) B :=
    hint_res.mono_set hB_sub
  have hint_const : IntegrableOn (fun _ : Fin 1 → ℝ ↦ (K * ε)⁻¹) B :=
    integrableOn_const ((measure_mono hB_sub).trans_lt (volume_fourierTorusBox_lt_top 1)).ne
  have hlb : 2 * M₀ / K ≤ ∫ θ in B, ((1 - (r : ℂ) * latticeCharFun ν θ)⁻¹).re := by
    have hmono := setIntegral_mono_on hint_const hint_B hB_meas hpt
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, hB_vol] at hmono
    have heq : 2 * Real.sqrt ε * (K * ε)⁻¹ = 2 * M₀ / K := by
      rw [hsqrt_ε, show ε = (M₀ ^ 2)⁻¹ from rfl]
      field_simp [hK_pos.ne', hM₀_pos.ne']
    rwa [heq] at hmono
  have hub : ∫ θ in B, ((1 - (r : ℂ) * latticeCharFun ν θ)⁻¹).re ≤ 2 * Real.pi * T := by
    have hmono := setIntegral_mono_set hint_res
      (ae_of_all _ fun θ ↦ resolvent_inv_re_nonneg hr0 hr1 (norm_latticeCharFun_le_one ν θ))
      (ae_of_all _ fun θ hθ ↦ hB_sub hθ)
    have hle := setIntegral_resolvent_le_tsum ν hsum hr0 hr1
    simpa [pow_one, T] using hmono.trans hle
  have hcontra : 2 * Real.pi * T < 2 * M₀ / K := by
    have h1 : 2 * M₀ / K = 4 / K + 2 * Real.pi * (T + 1) := by
      simp only [M₀]; field_simp [hK_pos.ne']; ring
    linarith [div_pos (by norm_num : (0 : ℝ) < 4) hK_pos, Real.pi_pos]
  linarith

private lemma not_summable_convolutionPower_real_zero_lazy_two
    {μ : Measure (Fin 2 → ℤ)} [IsProbabilityMeasure μ] {S : Finset (Fin 2 → ℤ)}
    (hS : μ (S : Set (Fin 2 → ℤ)) = 1)
    (hgen : AddSubgroup.closure {z ∈ S | 0 < μ {z}} = ⊤)
    (hm : ∀ i : Fin 2, ∑ z ∈ S, μ.real {z} * (z i : ℝ) = 0) :
    ¬ Summable fun n : ℕ ↦ ((lazyStep μ).convolutionPower n).real {0} := by
  intro hsum
  obtain ⟨c, hc, hlow⟩ := exists_pos_one_sub_re_latticeCharFun_lazy_ge hS hgen
  let ν := lazyStep μ
  let T : ℝ := ∑' n : ℕ, (ν.convolutionPower n).real {0}
  have hT_nn : 0 ≤ T := tsum_nonneg fun _ ↦ measureReal_nonneg
  let C_re : ℝ := (1 / 4 : ℝ) * ∑ z ∈ S, μ.real {z} * ∑ i : Fin 2, (z i : ℝ) ^ 2
  let C_im : ℝ := (1 / 12 : ℝ) * ∑ z ∈ S, μ.real {z} *
    (∑ i : Fin 2, (z i : ℝ) ^ 2) ^ ((3 : ℝ) / 2)
  have hCre_nn : 0 ≤ C_re := mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun z _ ↦ mul_nonneg measureReal_nonneg
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hCim_nn : 0 ≤ C_im := mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun z _ ↦ mul_nonneg measureReal_nonneg (by positivity))
  let K : ℝ := 2 + 2 * C_re ^ 2 + C_im ^ 2
  have hK_pos : 0 < K := by nlinarith [sq_nonneg C_re, sq_nonneg C_im]
  let c₀ : ℝ := c / (16 * K)
  have hc₀_pos : 0 < c₀ := by positivity
  obtain ⟨M, hM⟩ := exists_nat_gt ((2 * Real.pi) ^ 2 * T / c₀)
  let a : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
  have ha_pos : ∀ k : ℕ, 0 < a k := fun k ↦ by positivity
  have ha_succ : ∀ k : ℕ, a (k + 1) = (1 / 2 : ℝ) * a k := fun k ↦ by
    simp only [a, pow_succ']
  have ha_anti : Antitone a := fun j k hjk ↦
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right hjk 1)
  let B : ℕ → Set (Fin 2 → ℝ) := fun k ↦
    Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioc (a (k + 1)) (a k)
  have hB_meas : ∀ k : ℕ, MeasurableSet (B k) := fun _ ↦
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hB_sub : ∀ k : ℕ, B k ⊆ fourierTorusBox 2 := fun k θ hθ ↦ by
    rw [mem_fourierTorusBox]
    intro i
    have hi := hθ i (Set.mem_univ i)
    have ha0 : a k ≤ 1 / 2 := ha_anti (Nat.zero_le k) |>.trans_eq (by simp [a])
    have hpi : (1 / 2 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    exact ⟨by linarith [hi.1, ha_pos (k + 1), Real.pi_pos], by linarith [hi.2, ha0, hpi]⟩
  have hB_disj : Pairwise (Function.onFun Disjoint B) := by
    intro j k hjk
    rw [Function.onFun, Set.disjoint_left]
    intro θ hθj hθk
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hj1 := (hθj 0 (Set.mem_univ 0)).1
      have hk2 := (hθk 0 (Set.mem_univ 0)).2
      have hle : a k ≤ a (j + 1) := ha_anti hlt
      linarith
    · have hk1 := (hθk 0 (Set.mem_univ 0)).1
      have hj2 := (hθj 0 (Set.mem_univ 0)).2
      have hle : a j ≤ a (k + 1) := ha_anti hgt
      linarith
  have hB_vol : ∀ k : ℕ, (volume : Measure (Fin 2 → ℝ)).real (B k) =
      (1 / 4 : ℝ) * (a k) ^ 2 := fun k ↦ by
    rw [measureReal_def, MeasureTheory.volume_pi_pi, Real.volume_Ioc, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    have hdiff : a k - a (k + 1) = (1 / 2 : ℝ) * a k := by rw [ha_succ]; ring
    rw [hdiff, ← ENNReal.ofReal_pow (by positivity), ENNReal.toReal_ofReal (by positivity)]
    ring
  let ε : ℝ := (a (M + 1)) ^ 2
  have hε_pos : 0 < ε := sq_pos_of_pos (ha_pos (M + 1))
  have hε_le : ε ≤ 1 / 16 := by
    have h1 : a (M + 1) ≤ 1 / 4 := (ha_anti (by omega : 1 ≤ M + 1)).trans_eq (by norm_num [a])
    have h2 : (a (M + 1)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (ha_pos (M + 1)).le h1 2
    linarith
  let r : ℝ := 1 - ε
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  have hr_half : 1 / 2 ≤ r := by linarith
  have hbox_lb : ∀ k ∈ Finset.range (M + 1),
      c₀ ≤ ∫ θ in B k, ((1 - (r : ℂ) * latticeCharFun ν θ)⁻¹).re := fun k hk ↦ by
    have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpt : ∀ θ ∈ B k, c / (4 * K * (a k) ^ 2) ≤
        ((1 - (r : ℂ) * latticeCharFun ν θ)⁻¹).re := fun θ hθ ↦ by
      let w : ℂ := latticeCharFun ν θ
      have hw : ‖w‖ ≤ 1 := norm_latticeCharFun_le_one ν θ
      let Q : ℝ := ∑ i : Fin 2, θ i ^ 2
      have hθ0 := hθ 0 (Set.mem_univ 0)
      have hθ1 := hθ 1 (Set.mem_univ 1)
      have hQ_eq : Q = θ 0 ^ 2 + θ 1 ^ 2 := by simp [Q, Fin.sum_univ_two]
      have hQ_lb_k : 2 * (a (k + 1)) ^ 2 ≤ Q := by
        rw [hQ_eq]
        have s0 : (a (k + 1)) ^ 2 ≤ θ 0 ^ 2 :=
          pow_le_pow_left₀ (ha_pos (k + 1)).le hθ0.1.le 2
        have s1 : (a (k + 1)) ^ 2 ≤ θ 1 ^ 2 :=
          pow_le_pow_left₀ (ha_pos (k + 1)).le hθ1.1.le 2
        linarith
      have hQ_pos : 0 < Q := lt_of_lt_of_le (by positivity) hQ_lb_k
      have hQ_ub_k : Q ≤ 2 * (a k) ^ 2 := by
        rw [hQ_eq]
        have s0 : θ 0 ^ 2 ≤ (a k) ^ 2 :=
          pow_le_pow_left₀ (by linarith [hθ0.1, ha_pos (k + 1)]) hθ0.2 2
        have s1 : θ 1 ^ 2 ≤ (a k) ^ 2 :=
          pow_le_pow_left₀ (by linarith [hθ1.1, ha_pos (k + 1)]) hθ1.2 2
        linarith
      have hQ_le_one : Q ≤ 1 := by
        have ha0 : a k ≤ 1 / 2 := (ha_anti (Nat.zero_le k)).trans_eq (by simp [a])
        have : (a k) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (ha_pos k).le ha0 2
        linarith
      have hε_le_Q : ε ≤ Q := by
        have haM : a (M + 1) ≤ a (k + 1) := ha_anti (Nat.add_le_add_right hkM 1)
        have : ε ≤ (a (k + 1)) ^ 2 :=
          pow_le_pow_left₀ (ha_pos (M + 1)).le haM 2
        linarith
      have h1re : 1 - w.re ≤ C_re * Q := one_sub_re_latticeCharFun_lazy_le hS θ
      have him_sq : w.im ^ 2 ≤ C_im ^ 2 * Q ^ 2 := by
        have habs := abs_im_latticeCharFun_lazy_le hS hm θ
        have hsq : w.im ^ 2 ≤ C_im ^ 2 * (Q ^ ((3 : ℝ) / 2)) ^ 2 := by
          calc w.im ^ 2 = |w.im| ^ 2 := (sq_abs _).symm
            _ ≤ (C_im * Q ^ ((3 : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
            _ = C_im ^ 2 * (Q ^ ((3 : ℝ) / 2)) ^ 2 := by ring
        have hq3 : (Q ^ ((3 : ℝ) / 2)) ^ 2 = Q ^ 3 := by
          rw [← Real.rpow_natCast (Q ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hQ_pos.le]
          norm_num
        have hq32 : Q ^ 3 ≤ Q ^ 2 := by nlinarith [sq_nonneg Q]
        calc w.im ^ 2 ≤ C_im ^ 2 * Q ^ 3 := by simpa [hq3] using hsq
          _ ≤ C_im ^ 2 * Q ^ 2 := mul_le_mul_of_nonneg_left hq32 (sq_nonneg _)
      have hden : ‖1 - (r : ℂ) * w‖ ^ 2 ≤ K * Q ^ 2 := by
        have hns := norm_sq_one_sub_mul_le hr0 hr1 hw
        have hr1_eq : 1 - r = ε := by simp [r]
        have hε2 : ε ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ hε_pos.le hε_le_Q 2
        have h1re2 : (1 - w.re) ^ 2 ≤ C_re ^ 2 * Q ^ 2 := by
          have hnn : 0 ≤ 1 - w.re := sub_nonneg.mpr ((Complex.re_le_norm w).trans hw)
          calc (1 - w.re) ^ 2 ≤ (C_re * Q) ^ 2 := pow_le_pow_left₀ hnn h1re 2
            _ = C_re ^ 2 * Q ^ 2 := by ring
        rw [hr1_eq] at hns
        calc ‖1 - (r : ℂ) * w‖ ^ 2 ≤ 2 * ε ^ 2 + 2 * (1 - w.re) ^ 2 + w.im ^ 2 := hns
          _ ≤ 2 * Q ^ 2 + 2 * (C_re ^ 2 * Q ^ 2) + C_im ^ 2 * Q ^ 2 := by linarith
          _ = K * Q ^ 2 := by simp only [K]; ring
      have hden_pos : 0 < ‖1 - (r : ℂ) * w‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (resolvent_sub_mul_ne_zero hr0 hr1 hw))
      have hnum : (1 / 2 : ℝ) * (c * Q) ≤ 1 - r * w.re := by
        have hlowθ : c * Q ≤ 1 - w.re := hlow θ (hB_sub k hθ)
        have h1 : 1 - r * w.re = ε + r * (1 - w.re) := by simp [r]; ring
        have h2 : (1 / 2 : ℝ) * (1 - w.re) ≤ r * (1 - w.re) :=
          mul_le_mul_of_nonneg_right hr_half (sub_nonneg.mpr ((Complex.re_le_norm w).trans hw))
        linarith
      rw [resolvent_inv_re_eq]
      calc c / (4 * K * (a k) ^ 2) ≤ c / (2 * K * Q) := by
            refine div_le_div_of_nonneg_left hc.le (by positivity) ?_
            nlinarith
        _ = ((1 / 2 : ℝ) * (c * Q)) / (K * Q ^ 2) := by
            field_simp [hK_pos.ne', hQ_pos.ne']
        _ ≤ (1 - r * w.re) / (K * Q ^ 2) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (1 - r * w.re) / ‖1 - (r : ℂ) * w‖ ^ 2 :=
            div_le_div_of_nonneg_left (le_trans (by positivity) hnum) hden_pos hden
    have hint_res : IntegrableOn
        (fun θ : Fin 2 → ℝ ↦ ((1 - (r : ℂ) * latticeCharFun ν θ)⁻¹).re) (fourierTorusBox 2) :=
      (continuous_resolvent_inv_re ν hr0 hr1).continuousOn.integrableOn_compact
        (isCompact_fourierTorusBox 2)
    have hint_Bk : IntegrableOn
        (fun θ : Fin 2 → ℝ ↦ ((1 - (r : ℂ) * latticeCharFun ν θ)⁻¹).re) (B k) :=
      hint_res.mono_set (hB_sub k)
    have hint_const : IntegrableOn (fun _ : Fin 2 → ℝ ↦ c / (4 * K * (a k) ^ 2)) (B k) :=
      integrableOn_const
        ((measure_mono (hB_sub k)).trans_lt (volume_fourierTorusBox_lt_top 2)).ne
    have hmono := setIntegral_mono_on hint_const hint_Bk (hB_meas k) hpt
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, hB_vol k] at hmono
    have heq : (1 / 4 : ℝ) * (a k) ^ 2 * (c / (4 * K * (a k) ^ 2)) = c₀ := by
      simp only [c₀]
      field_simp [hK_pos.ne', (ha_pos k).ne']
      norm_num
    rwa [heq] at hmono
  have hint_res : IntegrableOn
      (fun θ : Fin 2 → ℝ ↦ ((1 - (r : ℂ) * latticeCharFun ν θ)⁻¹).re) (fourierTorusBox 2) :=
    (continuous_resolvent_inv_re ν hr0 hr1).continuousOn.integrableOn_compact
      (isCompact_fourierTorusBox 2)
  have hsum_lb : ((M + 1 : ℕ) : ℝ) * c₀ ≤
      ∑ k ∈ Finset.range (M + 1), ∫ θ in B k, ((1 - (r : ℂ) * latticeCharFun ν θ)⁻¹).re := by
    calc ((M + 1 : ℕ) : ℝ) * c₀
        = ∑ _k ∈ Finset.range (M + 1), c₀ := by simp
      _ ≤ ∑ k ∈ Finset.range (M + 1), ∫ θ in B k, ((1 - (r : ℂ) * latticeCharFun ν θ)⁻¹).re :=
          Finset.sum_le_sum hbox_lb
  have hbi : ∑ k ∈ Finset.range (M + 1), ∫ θ in B k, ((1 - (r : ℂ) * latticeCharFun ν θ)⁻¹).re =
      ∫ θ in ⋃ k ∈ Finset.range (M + 1), B k, ((1 - (r : ℂ) * latticeCharFun ν θ)⁻¹).re := by
    symm
    refine MeasureTheory.integral_biUnion_finset (Finset.range (M + 1))
      (fun k _ ↦ hB_meas k) (fun j _ k _ hjk ↦ hB_disj hjk)
      (fun k _ ↦ hint_res.mono_set (hB_sub k))
  have hunion_sub : (⋃ k ∈ Finset.range (M + 1), B k) ⊆ fourierTorusBox 2 :=
    Set.iUnion₂_subset fun k _ ↦ hB_sub k
  have hub : ∫ θ in ⋃ k ∈ Finset.range (M + 1), B k,
        ((1 - (r : ℂ) * latticeCharFun ν θ)⁻¹).re ≤ (2 * Real.pi) ^ 2 * T := by
    have hmono := setIntegral_mono_set hint_res
      (ae_of_all _ fun θ ↦ resolvent_inv_re_nonneg hr0 hr1 (norm_latticeCharFun_le_one ν θ))
      (ae_of_all _ fun θ hθ ↦ hunion_sub hθ)
    exact hmono.trans (setIntegral_resolvent_le_tsum ν hsum hr0 hr1)
  have hcontra : (2 * Real.pi) ^ 2 * T < ((M + 1 : ℕ) : ℝ) * c₀ := by
    have hlt1 : (2 * Real.pi) ^ 2 * T < (M : ℝ) * c₀ := (div_lt_iff₀ hc₀_pos).mp hM
    have hlt2 : (M : ℝ) * c₀ < ((M + 1 : ℕ) : ℝ) * c₀ := by
      push_cast; nlinarith [hc₀_pos]
    linarith
  linarith

/-- **Low-dimensional zero-drift recurrence**: if `d ≤ 2` and `μ` is a finitely supported
zero-drift probability measure on `Fin d → ℤ` whose positive-probability support generates
`Fin d → ℤ` as an additive subgroup, then `μ.additiveWalk` is recurrent at every state
`x : Fin d → ℤ`. -/
theorem isRecurrent_additiveWalk_of_zero_drift_le_two {d : ℕ}
    {μ : Measure (Fin d → ℤ)} [IsProbabilityMeasure μ] {S : Finset (Fin d → ℤ)}
    (hS : μ (S : Set (Fin d → ℤ)) = 1)
    (hgen : AddSubgroup.closure {z ∈ S | 0 < μ {z}} = ⊤) (hd : d ≤ 2)
    (hm : ∀ i : Fin d, ∑ z ∈ S, μ.real {z} * (z i : ℝ) = 0) (x : Fin d → ℤ) :
    μ.additiveWalk.IsRecurrent x := by
  rw [← Kernel.isRecurrent_stdLazyKernel_iff μ.additiveWalk x, Kernel.isRecurrent_iff_tsum_eq_top]
  simp_rw [← additiveWalk_lazyStep μ]
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl
  · have hstep : ∀ n : ℕ, ((lazyStep μ).additiveWalk ^ n) x {x} = 1 := fun n ↦ by
      rw [show ({x} : Set (Fin 0 → ℤ)) = Set.univ by
        ext y; simp [Subsingleton.elim y x]]
      exact IsProbabilityMeasure.measure_univ
    simp_rw [hstep]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  · by_contra hne_top
    have hsum_enn :
        ∑' n : ℕ, ENNReal.ofReal (((lazyStep μ).convolutionPower n).real {0}) ≠ ⊤ := by
      simpa [additiveWalk_pow_apply_self_eq (lazyStep μ) _ x] using hne_top
    have hsum : Summable fun n : ℕ ↦ ((lazyStep μ).convolutionPower n).real {0} :=
      (ENNReal.summable_toReal hsum_enn).congr fun n ↦ by
        rw [ENNReal.toReal_ofReal measureReal_nonneg]
    exact not_summable_convolutionPower_real_zero_lazy_one hS hm hsum
  · by_contra hne_top
    have hsum_enn :
        ∑' n : ℕ, ENNReal.ofReal (((lazyStep μ).convolutionPower n).real {0}) ≠ ⊤ := by
      simpa [additiveWalk_pow_apply_self_eq (lazyStep μ) _ x] using hne_top
    have hsum : Summable fun n : ℕ ↦ ((lazyStep μ).convolutionPower n).real {0} :=
      (ENNReal.summable_toReal hsum_enn).congr fun n ↦ by
        rw [ENNReal.toReal_ofReal measureReal_nonneg]
    exact not_summable_convolutionPower_real_zero_lazy_two hS hgen hm hsum

end RecurrenceLeTwo

/-! ### Full Chung--Fuchs Recurrence and Transience Dichotomy -/

section Dichotomy

/-- **Chung--Fuchs recurrence characterization for finitely supported lattice random walks**:
if `μ` is a finitely supported probability measure on `Fin d → ℤ` whose positive-probability
support generates `Fin d → ℤ` as an additive subgroup, then `μ.additiveWalk` is recurrent at `x`
if and only if `d ≤ 2` and `μ` has zero mean drift. -/
theorem isRecurrent_additiveWalk_iff_le_two_and_drift_zero {d : ℕ}
    {μ : Measure (Fin d → ℤ)} [IsProbabilityMeasure μ] {S : Finset (Fin d → ℤ)}
    (hS : μ (S : Set (Fin d → ℤ)) = 1)
    (hgen : AddSubgroup.closure {z ∈ S | 0 < μ {z}} = ⊤) (x : Fin d → ℤ) :
    μ.additiveWalk.IsRecurrent x ↔
      d ≤ 2 ∧ ∀ i : Fin d, ∑ z ∈ S, μ.real {z} * (z i : ℝ) = 0 := by
  refine ⟨fun hrec ↦ ⟨?_, fun i ↦ ?_⟩,
    fun ⟨hd, hm⟩ ↦ isRecurrent_additiveWalk_of_zero_drift_le_two hS hgen hd hm x⟩
  · by_contra hgt
    have htrans := isTransient_additiveWalk_of_three_le hS hgen (by omega) x
    exact (Kernel.isTransient_iff.mp htrans) hrec
  · by_contra hne
    have hdrift : (fun j : Fin d ↦ ∑ z ∈ S, μ.real {z} * (z j : ℝ)) ≠ 0 :=
      Function.ne_iff.mpr ⟨i, hne⟩
    have htrans := isTransient_additiveWalk_of_drift_ne_zero hS hdrift x
    exact (Kernel.isTransient_iff.mp htrans) hrec

/-- **Chung--Fuchs transience characterization for finitely supported lattice random walks**:
if `μ` is a finitely supported probability measure on `Fin d → ℤ` whose positive-probability
support generates `Fin d → ℤ` as an additive subgroup, then `μ.additiveWalk` is transient at `x`
if and only if `3 ≤ d` or `μ` has non-zero mean drift. -/
theorem isTransient_additiveWalk_iff_three_le_or_drift_ne_zero {d : ℕ}
    {μ : Measure (Fin d → ℤ)} [IsProbabilityMeasure μ] {S : Finset (Fin d → ℤ)}
    (hS : μ (S : Set (Fin d → ℤ)) = 1)
    (hgen : AddSubgroup.closure {z ∈ S | 0 < μ {z}} = ⊤) (x : Fin d → ℤ) :
    μ.additiveWalk.IsTransient x ↔
      3 ≤ d ∨ (fun i : Fin d ↦ ∑ z ∈ S, μ.real {z} * (z i : ℝ)) ≠ 0 := by
  rw [Kernel.isTransient_iff, isRecurrent_additiveWalk_iff_le_two_and_drift_zero hS hgen x,
    not_and_or, not_le, Function.ne_iff]
  push Not
  rfl

end Dichotomy

/-! ### Concrete Examples -/

section Witnesses

/-- Example of a 1D asymmetric zero-drift recurrent walk on `Fin 1 → ℤ`: the `(3/5, 2/5)` walk
taking steps `-2` and `3` generates `ℤ`, has zero drift, and is recurrent at every state. -/
theorem isRecurrent_asymmetric_zero_drift_fin_one (x : Fin 1 → ℤ) :
    ∃ (_ : IsProbabilityMeasure
        ((3 / 5 : ℝ≥0∞) • Measure.dirac (fun _ : Fin 1 ↦ (-2 : ℤ)) +
          (2 / 5 : ℝ≥0∞) • Measure.dirac (fun _ : Fin 1 ↦ (3 : ℤ)))),
      Kernel.IsRecurrent
        ((3 / 5 : ℝ≥0∞) • Measure.dirac (fun _ : Fin 1 ↦ (-2 : ℤ)) +
          (2 / 5 : ℝ≥0∞) • Measure.dirac (fun _ : Fin 1 ↦ (3 : ℤ))).additiveWalk x := by
  let vm2 : Fin 1 → ℤ := fun _ ↦ -2
  let v3 : Fin 1 → ℤ := fun _ ↦ 3
  let μ : Measure (Fin 1 → ℤ) :=
    (3 / 5 : ℝ≥0∞) • Measure.dirac vm2 + (2 / 5 : ℝ≥0∞) • Measure.dirac v3
  have hsum_enn : (3 / 5 : ℝ≥0∞) + 2 / 5 = 1 := by
    calc (3 / 5 : ℝ≥0∞) + 2 / 5 = (3 + 2 : ℝ≥0∞) / 5 := (ENNReal.add_div).symm
      _ = 5 / 5 := by norm_num
      _ = 1 := ENNReal.div_self (by norm_num) (by norm_num)
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, add_apply, smul_apply, hsum_enn]⟩
  refine ⟨hprob, ?_⟩
  let S : Finset (Fin 1 → ℤ) := {vm2, v3}
  have hne : vm2 ≠ v3 := fun h ↦ by have h0 := congrFun h 0; dsimp only [vm2, v3] at h0; omega
  have hS : μ (S : Set (Fin 1 → ℤ)) = 1 := by
    simp [μ, S, add_apply, smul_apply, hsum_enn]
  have hgen : AddSubgroup.closure {z ∈ S | 0 < μ {z}} = ⊤ := top_unique fun z _ ↦ by
    have hm2 : vm2 ∈ AddSubgroup.closure {w ∈ S | 0 < μ {w}} :=
      AddSubgroup.subset_closure ⟨by simp [S, vm2], by
        simp only [μ, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton vm2),
          smul_eq_mul, mul_one]
        exact lt_of_lt_of_le (by norm_num) le_self_add⟩
    have h3 : v3 ∈ AddSubgroup.closure {w ∈ S | 0 < μ {w}} :=
      AddSubgroup.subset_closure ⟨by simp [S, v3], by
        simp only [μ, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton v3),
          smul_eq_mul, mul_one]
        exact lt_of_lt_of_le (by norm_num) le_add_self⟩
    have h1 : (fun _ : Fin 1 ↦ (1 : ℤ)) ∈ AddSubgroup.closure {w ∈ S | 0 < μ {w}} := by
      have heq : (fun _ : Fin 1 ↦ (1 : ℤ)) = vm2 + v3 := by
        ext i; rw [Fin.fin_one_eq_zero i]; simp [vm2, v3]
      rw [heq]
      exact AddSubgroup.add_mem _ hm2 h3
    rw [show z = (z 0) • (fun _ : Fin 1 ↦ (1 : ℤ)) by
      ext i; rw [Fin.fin_one_eq_zero i]; simp]
    exact AddSubgroup.zsmul_mem _ h1 (z 0)
  have hm : ∀ i : Fin 1, ∑ z ∈ S, μ.real {z} * (z i : ℝ) = 0 := fun i ↦ by
    rw [Fin.fin_one_eq_zero i, Finset.sum_pair hne]
    have hp : μ.real {vm2} = 3 / 5 := by
      simp [measureReal_def, μ, add_apply, smul_apply, hne, ENNReal.toReal_div]
    have hq : μ.real {v3} = 2 / 5 := by
      simp [measureReal_def, μ, add_apply, smul_apply, hne.symm, ENNReal.toReal_div]
    rw [hp, hq]; simp only [vm2, v3, Int.cast_neg, Int.cast_ofNat]; norm_num
  exact isRecurrent_additiveWalk_of_zero_drift_le_two hS hgen (by norm_num) hm x

/-- Example of a 2D asymmetric zero-drift recurrent walk on `Fin 2 → ℤ`: the 3-step walk
`(1/2) δ_{(1,0)} + (1/4) δ_{(-1,-1)} + (1/4) δ_{(-1,1)}` generates `ℤ²`, has zero drift, and
is recurrent at every state. -/
theorem isRecurrent_asymmetric_zero_drift_fin_two (x : Fin 2 → ℤ) :
    ∃ (_ : IsProbabilityMeasure
        ((1 / 2 : ℝ≥0∞) • Measure.dirac ![1, 0] +
          (1 / 4 : ℝ≥0∞) • Measure.dirac ![-1, -1] +
          (1 / 4 : ℝ≥0∞) • Measure.dirac ![-1, 1])),
      Kernel.IsRecurrent
        ((1 / 2 : ℝ≥0∞) • Measure.dirac ![1, 0] +
          (1 / 4 : ℝ≥0∞) • Measure.dirac ![-1, -1] +
          (1 / 4 : ℝ≥0∞) • Measure.dirac ![-1, 1]).additiveWalk x := by
  let v0 : Fin 2 → ℤ := ![1, 0]
  let v1 : Fin 2 → ℤ := ![-1, -1]
  let v2 : Fin 2 → ℤ := ![-1, 1]
  let μ : Measure (Fin 2 → ℤ) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac v0 + (1 / 4 : ℝ≥0∞) • Measure.dirac v1 +
      (1 / 4 : ℝ≥0∞) • Measure.dirac v2
  have h14 : (1 / 4 : ℝ≥0∞) + 1 / 4 = 1 / 2 := by
    calc (1 / 4 : ℝ≥0∞) + 1 / 4 = (1 + 1 : ℝ≥0∞) / 4 := (ENNReal.add_div).symm
      _ = (2 * 1 : ℝ≥0∞) / (2 * 2) := by norm_num
      _ = 1 / 2 := ENNReal.mul_div_mul_left 1 2 (by norm_num) (by norm_num)
  have hsum_enn : (1 / 2 : ℝ≥0∞) + 1 / 4 + 1 / 4 = 1 := by
    rw [add_assoc, h14, one_div, ENNReal.inv_two_add_inv_two]
  have hsum_inv : (2⁻¹ : ℝ≥0∞) + 4⁻¹ + 4⁻¹ = 1 := by simpa [one_div] using hsum_enn
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, add_apply, smul_apply, hsum_inv]⟩
  refine ⟨hprob, ?_⟩
  let S : Finset (Fin 2 → ℤ) := {v0, v1, v2}
  have h01 : v0 ≠ v1 := fun h ↦ by have := congrFun h 0; simp [v0, v1] at this
  have h02 : v0 ≠ v2 := fun h ↦ by have := congrFun h 0; simp [v0, v2] at this
  have h12 : v1 ≠ v2 := fun h ↦ by have := congrFun h 1; simp [v1, v2] at this
  have hS : μ (S : Set (Fin 2 → ℤ)) = 1 := by
    simp [μ, S, add_apply, smul_apply, hsum_inv]
  have hgen : AddSubgroup.closure {z ∈ S | 0 < μ {z}} = ⊤ := top_unique fun z _ ↦ by
    have hv0 : v0 ∈ AddSubgroup.closure {w ∈ S | 0 < μ {w}} :=
      AddSubgroup.subset_closure ⟨by simp [S, v0], by
        simp only [μ, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton v0),
          smul_eq_mul, mul_one]
        exact lt_of_lt_of_le (by norm_num) (le_trans le_self_add le_self_add)⟩
    have hv1 : v1 ∈ AddSubgroup.closure {w ∈ S | 0 < μ {w}} :=
      AddSubgroup.subset_closure ⟨by simp [S, v1], by
        simp only [μ, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton v1),
          smul_eq_mul, mul_one]
        exact lt_of_lt_of_le (by norm_num) (le_trans le_add_self le_self_add)⟩
    have he1 : ![(0 : ℤ), -1] ∈ AddSubgroup.closure {w ∈ S | 0 < μ {w}} := by
      have heq : ![(0 : ℤ), -1] = v0 + v1 := by
        ext i; fin_cases i <;> simp [v0, v1]
      rw [heq]; exact AddSubgroup.add_mem _ hv0 hv1
    rw [show z = (z 0) • v0 + (-z 1) • ![(0 : ℤ), -1] by
      ext i; fin_cases i <;> simp [v0]]
    exact AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ hv0 _) (AddSubgroup.zsmul_mem _ he1 _)
  have hm : ∀ i : Fin 2, ∑ z ∈ S, μ.real {z} * (z i : ℝ) = 0 := fun i ↦ by
    have hp0 : μ.real {v0} = 1 / 2 := by
      simp [measureReal_def, μ, add_apply, smul_apply, h01, h02]
    have hp1 : μ.real {v1} = 1 / 4 := by
      simp [measureReal_def, μ, add_apply, smul_apply, h01.symm, h12]
    have hp2 : μ.real {v2} = 1 / 4 := by
      simp [measureReal_def, μ, add_apply, smul_apply, h02.symm, h12.symm]
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12, hp0, hp1, hp2]
    fin_cases i
    · simp [v0, v1, v2]; norm_num
    · simp [v0, v1, v2]
  exact isRecurrent_additiveWalk_of_zero_drift_le_two hS hgen le_rfl hm x

/-- Concrete 3D transience witness on `Fin 3 → ℤ`: the uniform symmetric nearest-neighbor walk
on `{±e₀, ±e₁, ±e₂}` is transient at every state. -/
theorem isTransient_simple_fin_three (x : Fin 3 → ℤ) :
    ∃ (_ : IsProbabilityMeasure
        ((1 / 6 : ℝ≥0∞) • Measure.dirac (Pi.single (0 : Fin 3) (1 : ℤ) : Fin 3 → ℤ) +
          (1 / 6 : ℝ≥0∞) • Measure.dirac (-(Pi.single (0 : Fin 3) (1 : ℤ) : Fin 3 → ℤ)) +
          (1 / 6 : ℝ≥0∞) • Measure.dirac (Pi.single (1 : Fin 3) (1 : ℤ) : Fin 3 → ℤ) +
          (1 / 6 : ℝ≥0∞) • Measure.dirac (-(Pi.single (1 : Fin 3) (1 : ℤ) : Fin 3 → ℤ)) +
          (1 / 6 : ℝ≥0∞) • Measure.dirac (Pi.single (2 : Fin 3) (1 : ℤ) : Fin 3 → ℤ) +
          (1 / 6 : ℝ≥0∞) • Measure.dirac (-(Pi.single (2 : Fin 3) (1 : ℤ) : Fin 3 → ℤ)))),
      Kernel.IsTransient
        ((1 / 6 : ℝ≥0∞) • Measure.dirac (Pi.single (0 : Fin 3) (1 : ℤ) : Fin 3 → ℤ) +
          (1 / 6 : ℝ≥0∞) • Measure.dirac (-(Pi.single (0 : Fin 3) (1 : ℤ) : Fin 3 → ℤ)) +
          (1 / 6 : ℝ≥0∞) • Measure.dirac (Pi.single (1 : Fin 3) (1 : ℤ) : Fin 3 → ℤ) +
          (1 / 6 : ℝ≥0∞) • Measure.dirac (-(Pi.single (1 : Fin 3) (1 : ℤ) : Fin 3 → ℤ)) +
          (1 / 6 : ℝ≥0∞) • Measure.dirac (Pi.single (2 : Fin 3) (1 : ℤ) : Fin 3 → ℤ) +
          (1 / 6 : ℝ≥0∞) •
            Measure.dirac (-(Pi.single (2 : Fin 3) (1 : ℤ) : Fin 3 → ℤ))).additiveWalk x := by
  let e0 : Fin 3 → ℤ := Pi.single 0 1
  let e1 : Fin 3 → ℤ := Pi.single 1 1
  let e2 : Fin 3 → ℤ := Pi.single 2 1
  let μ : Measure (Fin 3 → ℤ) :=
    (1 / 6 : ℝ≥0∞) • Measure.dirac e0 + (1 / 6 : ℝ≥0∞) • Measure.dirac (-e0) +
      (1 / 6 : ℝ≥0∞) • Measure.dirac e1 + (1 / 6 : ℝ≥0∞) • Measure.dirac (-e1) +
      (1 / 6 : ℝ≥0∞) • Measure.dirac e2 + (1 / 6 : ℝ≥0∞) • Measure.dirac (-e2)
  have hsum_enn : (1 / 6 : ℝ≥0∞) + 1 / 6 + 1 / 6 + 1 / 6 + 1 / 6 + 1 / 6 = 1 := by
    calc (1 / 6 : ℝ≥0∞) + 1 / 6 + 1 / 6 + 1 / 6 + 1 / 6 + 1 / 6
        = (1 + 1 + 1 + 1 + 1 + 1 : ℝ≥0∞) / 6 := by simp only [← ENNReal.add_div]
      _ = 6 / 6 := by norm_num
      _ = 1 := ENNReal.div_self (by norm_num) (by norm_num)
  have hsum_inv : (6⁻¹ : ℝ≥0∞) + 6⁻¹ + 6⁻¹ + 6⁻¹ + 6⁻¹ + 6⁻¹ = 1 := by
    simpa [one_div] using hsum_enn
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, add_apply, smul_apply, hsum_inv]⟩
  refine ⟨hprob, ?_⟩
  let S : Finset (Fin 3 → ℤ) := {e0, -e0, e1, -e1, e2, -e2}
  have hS : μ (S : Set (Fin 3 → ℤ)) = 1 := by
    simp [μ, S, add_apply, smul_apply, hsum_inv]
  have hgen : AddSubgroup.closure {z ∈ S | 0 < μ {z}} = ⊤ := top_unique fun z _ ↦ by
    have he0 : e0 ∈ AddSubgroup.closure {w ∈ S | 0 < μ {w}} :=
      AddSubgroup.subset_closure ⟨by simp [S, e0], by
        simp only [μ, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton e0),
          smul_eq_mul, mul_one]
        exact lt_of_lt_of_le (by norm_num)
          (le_trans le_self_add (le_trans le_self_add
            (le_trans le_self_add (le_trans le_self_add le_self_add))))⟩
    have he1 : e1 ∈ AddSubgroup.closure {w ∈ S | 0 < μ {w}} :=
      AddSubgroup.subset_closure ⟨by simp [S, e1], by
        simp only [μ, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton e1),
          smul_eq_mul, mul_one]
        exact lt_of_lt_of_le (by norm_num)
          (le_trans le_add_self (le_trans le_self_add (le_trans le_self_add le_self_add)))⟩
    have he2 : e2 ∈ AddSubgroup.closure {w ∈ S | 0 < μ {w}} :=
      AddSubgroup.subset_closure ⟨by simp [S, e2], by
        simp only [μ, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton e2),
          smul_eq_mul, mul_one]
        exact lt_of_lt_of_le (by norm_num) (le_trans le_add_self le_self_add)⟩
    rw [show z = (z 0) • e0 + (z 1) • e1 + (z 2) • e2 by
      ext i; fin_cases i <;> simp [e0, e1, e2]]
    exact AddSubgroup.add_mem _
      (AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ he0 _) (AddSubgroup.zsmul_mem _ he1 _))
      (AddSubgroup.zsmul_mem _ he2 _)
  exact isTransient_additiveWalk_of_three_le hS hgen le_rfl x

/-- Sharpness witness showing that subgroup generation cannot be dropped in
`isTransient_additiveWalk_of_three_le`: the degenerate zero-drift walk `Measure.dirac 0` on
`Fin 3 → ℤ` is recurrent (not transient) at every state. -/
theorem isRecurrent_dirac_zero_fin_three (x : Fin 3 → ℤ) :
    (Measure.dirac (0 : Fin 3 → ℤ)).additiveWalk.IsRecurrent x := by
  rw [Kernel.isRecurrent_iff_tsum_eq_top]
  have hid : ∀ n : ℕ, (Kernel.id : Kernel (Fin 3 → ℤ) (Fin 3 → ℤ)) ^ n = Kernel.id := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, ih]; exact Kernel.comp_id _
  have hstep : ∀ n : ℕ, ((Measure.dirac (0 : Fin 3 → ℤ)).additiveWalk ^ n) x {x} = 1 :=
    fun n ↦ by
      rw [Measure.additiveWalk_dirac_zero, hid n, Kernel.id_apply]
      simp
  simp_rw [hstep]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

end Witnesses

end ProbabilityTheory
