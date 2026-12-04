module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.InformationTheory.Entropy.Euclidean
public import PaperLib.MeasureTheory.Integral.SharpYoung.OneDim
public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.Analysis.Fourier.SharpHausdorffYoung.Multidim
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Multidimensional Hirschman--Beckner Entropic Uncertainty Principle

This module establishes the sharp multidimensional Hirschman--Beckner--Białynicki-Birula--Mycielski
entropic uncertainty inequality unconditionally under standard Lean axioms, by differentiating the
multidimensional Babenko--Beckner sharp Hausdorff--Young inequality at the Plancherel exponent
`p = 2`.

## Main declarations

- `MeasureTheory.hasDerivAt_log_becknerYoungConst_two`: the logarithmic derivative of the
  Babenko--Beckner constant at `p = 2` is `(1 / 4) * Real.log (Real.exp 1 / 2)`.
- `InformationTheory.hirschman_beckner_fourier`: for any normalized `f ∈ L¹(E) ∩ L²(E)` on a
  finite-dimensional real inner product space `E` with integrable entropy densities for `|f|²` and
  `|𝓕 f|²`, `(Module.finrank ℝ E : ℝ) * Real.log (Real.exp 1 / 2) ≤ h(|f|²) + h(|𝓕 f|²)`.
- `InformationTheory.hirschman_beckner_bochnerFourier`: the corresponding sharp bound
  `(Module.finrank ℝ E : ℝ) * Real.log (Real.pi * Real.exp 1) ≤ h(|f|²) + h(|bochnerFourier f|²)`
  for the unitary Bochner Fourier transform.
- `InformationTheory.hirschman_beckner_bochnerFourier_euclidean` and
  `InformationTheory.hirschman_beckner_bochnerFourier_real`: specializations to
  `EuclideanSpace ℝ (Fin d)` and `ℝ`.
- `InformationTheory.hirschman_beckner_bochnerFourier_gaussian_eq_real`: sharpness witness showing
  that the normalized real Gaussian `x ↦ π ^ (-1/4) * exp (-x² / 2)` achieves exact equality.

## References

- I. I. Hirschman, Jr., *A note on entropy*, Amer. J. Math. 79 (1957), 152--156.
- W. Beckner, *Inequalities in Fourier analysis*, Ann. of Math. 102 (1975), 159--182.
- I. Białynicki-Birula and J. Mycielski, *Uncertainty relations for information entropy in wave
  mechanics*, Commun. Math. Phys. 44 (1975), 129--132.
-/

noncomputable section

open Filter Set Topology
open scoped ENNReal FourierTransform Real

namespace MeasureTheory

public section

/-- The logarithmic derivative of the Babenko--Beckner sharp Hausdorff--Young constant at `p = 2`
equals `(1 / 4) * Real.log (Real.exp 1 / 2)`. -/
theorem hasDerivAt_log_becknerYoungConst_two :
    HasDerivAt (fun p : ℝ ↦ Real.log (becknerYoungConst p))
      ((1 / 4 : ℝ) * Real.log (Real.exp 1 / 2)) 2 := by
  let g : ℝ → ℝ := fun p ↦
    (1 / 2 : ℝ) * ((2 / p - 1) * Real.log p + (1 - 1 / p) * Real.log (p - 1))
  have hEq : (fun p : ℝ ↦ Real.log (becknerYoungConst p)) =ᶠ[𝓝 (2 : ℝ)] g := by
    filter_upwards [Ioi_mem_nhds (show (1 : ℝ) < 2 by norm_num)] with p hp
    have hp_gt1 : 1 < p := hp
    have hp0 : 0 < p := by linarith
    have hp1 : 0 < p - 1 := by linarith
    have hq0 : 0 < p / (p - 1) := div_pos hp0 hp1
    have hnum_pos : 0 < p ^ (1 / p) := Real.rpow_pos_of_pos hp0 _
    have hden_pos : 0 < (p / (p - 1)) ^ (1 - 1 / p) := Real.rpow_pos_of_pos hq0 _
    rw [becknerYoungConst_def, Real.log_sqrt (div_nonneg hnum_pos.le hden_pos.le),
      Real.log_div hnum_pos.ne' hden_pos.ne', Real.log_rpow hp0, Real.log_rpow hq0,
      Real.log_div hp0.ne' hp1.ne']
    simp only [g]
    ring
  have h_inv : HasDerivAt (fun p : ℝ ↦ p⁻¹) (-(2 ^ 2)⁻¹) 2 :=
    hasDerivAt_inv (by norm_num : (2 : ℝ) ≠ 0)
  have h1 : HasDerivAt (fun p : ℝ ↦ 2 / p - 1) (2 * -(2 ^ 2)⁻¹) 2 := by
    have h := (h_inv.const_mul 2).sub_const 1
    simpa [div_eq_mul_inv] using h
  have hlog : HasDerivAt Real.log (2 : ℝ)⁻¹ 2 := Real.hasDerivAt_log (by norm_num)
  have hterm1 : HasDerivAt (fun p : ℝ ↦ (2 / p - 1) * Real.log p)
      ((2 * -(2 ^ 2)⁻¹) * Real.log 2 + (2 / (2 : ℝ) - 1) * (2 : ℝ)⁻¹) 2 :=
    h1.mul hlog
  have h2 : HasDerivAt (fun p : ℝ ↦ 1 - 1 / p) (-(-(2 ^ 2)⁻¹)) 2 := by
    have h : HasDerivAt (fun p : ℝ ↦ 1 + -p⁻¹) (-(-(2 ^ 2)⁻¹)) 2 :=
      (h_inv.neg).const_add 1
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ by simp [sub_eq_add_neg])
  have hlog_sub : HasDerivAt (fun p : ℝ ↦ Real.log (p - 1)) (1 / (2 - 1 : ℝ)) 2 := by
    have hsub : HasDerivAt (fun p : ℝ ↦ p - 1) 1 2 := (hasDerivAt_id 2).sub_const 1
    simpa using hsub.log (by norm_num : (2 : ℝ) - 1 ≠ 0)
  have hterm2 : HasDerivAt (fun p : ℝ ↦ (1 - 1 / p) * Real.log (p - 1))
      ((-(-(2 ^ 2)⁻¹)) * Real.log (2 - 1) + (1 - 1 / (2 : ℝ)) * (1 / (2 - 1 : ℝ))) 2 :=
    h2.mul hlog_sub
  have hg : HasDerivAt g
      ((1 / 2 : ℝ) * (((2 * -(2 ^ 2)⁻¹) * Real.log 2 + (2 / (2 : ℝ) - 1) * (2 : ℝ)⁻¹) +
        ((-(-(2 ^ 2)⁻¹)) * Real.log (2 - 1) + (1 - 1 / (2 : ℝ)) * (1 / (2 - 1 : ℝ))))) 2 :=
    (hterm1.add hterm2).const_mul (1 / 2 : ℝ)
  have hval :
      (1 / 2 : ℝ) * (((2 * -(2 ^ 2)⁻¹) * Real.log 2 + (2 / (2 : ℝ) - 1) * (2 : ℝ)⁻¹) +
        ((-(-(2 ^ 2)⁻¹)) * Real.log (2 - 1) + (1 - 1 / (2 : ℝ)) * (1 / (2 - 1 : ℝ)))) =
      (1 / 4 : ℝ) * Real.log (Real.exp 1 / 2) := by
    rw [Real.log_div (Real.exp_pos 1).ne' (by norm_num), Real.log_exp]
    have : (2 : ℝ) - 1 = 1 := by norm_num
    rw [this, Real.log_one]
    ring
  rw [hval] at hg
  exact hg.congr_of_eventuallyEq hEq

end

end MeasureTheory

namespace InformationTheory

open MeasureTheory

public section

private lemma rpow_le_add_sq {a p : ℝ} (ha : 0 ≤ a) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    a ^ p ≤ a + a ^ 2 := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · rw [Real.zero_rpow (by linarith)]
    positivity
  · by_cases ha1 : a ≤ 1
    · calc
        a ^ p ≤ a ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hpos ha1 hp1
        _ = a := Real.rpow_one a
        _ ≤ a + a ^ 2 := le_add_of_nonneg_right (sq_nonneg a)
    · push Not at ha1
      calc
        a ^ p ≤ a ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le ha1.le hp2
        _ = a ^ 2 := Real.rpow_two a
        _ ≤ a + a ^ 2 := le_add_of_nonneg_left ha

private lemma mul_neg_log_le_inv_exp {u : ℝ} (hu : 0 < u) :
    u * (-Real.log u) ≤ (Real.exp 1)⁻¹ := by
  have hpos : 0 < (Real.exp 1 * u)⁻¹ := inv_pos.mpr (mul_pos (Real.exp_pos 1) hu)
  have h := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_inv, Real.log_mul (Real.exp_pos 1).ne' hu.ne', Real.log_exp] at h
  have h1 : -Real.log u ≤ (Real.exp 1 * u)⁻¹ := by linarith
  calc
    u * (-Real.log u) ≤ u * (Real.exp 1 * u)⁻¹ := mul_le_mul_of_nonneg_left h1 hu.le
    _ = (Real.exp 1)⁻¹ := by field_simp [hu.ne', (Real.exp_pos 1).ne']

private lemma abs_rpow_slope_left_le {a p : ℝ} (ha : 0 ≤ a)
    (hp1 : (3 / 2 : ℝ) ≤ p) (hp2 : p < 2) :
    |(a ^ p - a ^ 2) / (p - 2)| ≤
      (2 / Real.exp 1) * a + (1 / 2 : ℝ) * |a ^ 2 * Real.log (a ^ 2)| := by
  have hterm1_nn : 0 ≤ (2 / Real.exp 1) * a := by positivity
  have hterm2_nn : 0 ≤ (1 / 2 : ℝ) * |a ^ 2 * Real.log (a ^ 2)| := by positivity
  rcases eq_or_lt_of_le ha with rfl | hpos
  · rw [Real.zero_rpow (by linarith)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_self, zero_div,
      abs_zero, mul_zero, zero_add]
    positivity
  · have hcont : ContinuousOn (fun t : ℝ ↦ a ^ t) (Icc p 2) :=
      fun t _ ↦ (Real.continuousAt_const_rpow hpos.ne').continuousWithinAt
    have hderiv : ∀ t ∈ Ioo p 2, HasDerivAt (fun t : ℝ ↦ a ^ t) (a ^ t * Real.log a) t :=
      fun t _ ↦ ((hasDerivAt_id t).const_rpow hpos).congr_deriv (by simp [mul_comm])
    obtain ⟨ξ, ⟨hξp, hξ2⟩, hξ⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ a ^ t) _ hp2 hcont hderiv
    have hslope : (a ^ p - a ^ 2) / (p - 2) = a ^ ξ * Real.log a := by
      have hsub : (a ^ p - a ^ 2) / (p - 2) = (a ^ (2 : ℝ) - a ^ p) / (2 - p) := by
        rw [Real.rpow_two]
        have : p - 2 ≠ 0 := sub_ne_zero.mpr hp2.ne
        have : 2 - p ≠ 0 := sub_ne_zero.mpr hp2.ne'
        field_simp
        ring
      rw [hsub, ← hξ]
    rw [hslope]
    by_cases ha1 : a ≤ 1
    · have hlog_le : Real.log a ≤ 0 := Real.log_nonpos ha ha1
      rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg ha ξ) hlog_le),
        ← mul_neg]
      have hξ_ge : (3 / 2 : ℝ) ≤ ξ := le_trans hp1 hξp.le
      have hpow : a ^ ξ ≤ a ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hpos ha1 hξ_ge
      have hhalf_pos : 0 < a ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hpos _
      have hsplit : a ^ (3 / 2 : ℝ) = a * a ^ (1 / 2 : ℝ) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one]
      have hlog_half : -Real.log a = 2 * (-Real.log (a ^ (1 / 2 : ℝ))) := by
        rw [Real.log_rpow hpos]
        ring
      have hbound : a ^ (3 / 2 : ℝ) * (-Real.log a) ≤ (2 / Real.exp 1) * a := by
        rw [hsplit, hlog_half]
        have hu := mul_neg_log_le_inv_exp hhalf_pos
        calc
          a * a ^ (1 / 2 : ℝ) * (2 * -Real.log (a ^ (1 / 2 : ℝ)))
              = 2 * a * (a ^ (1 / 2 : ℝ) * (-Real.log (a ^ (1 / 2 : ℝ)))) := by ring
          _ ≤ 2 * a * (Real.exp 1)⁻¹ :=
              mul_le_mul_of_nonneg_left hu (by positivity)
          _ = (2 / Real.exp 1) * a := by ring
      calc
        a ^ ξ * (-Real.log a) ≤ a ^ (3 / 2 : ℝ) * (-Real.log a) :=
          mul_le_mul_of_nonneg_right hpow (neg_nonneg.mpr hlog_le)
        _ ≤ (2 / Real.exp 1) * a := hbound
        _ ≤ (2 / Real.exp 1) * a + (1 / 2 : ℝ) * |a ^ 2 * Real.log (a ^ 2)| :=
          le_add_of_nonneg_right hterm2_nn
    · push Not at ha1
      have hlog_pos : 0 < Real.log a := Real.log_pos ha1
      rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ha ξ) hlog_pos.le)]
      have hpow : a ^ ξ ≤ a ^ 2 := by
        simpa [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le ha1.le hξ2.le
      have hlog_sq : (1 / 2 : ℝ) * |a ^ 2 * Real.log (a ^ 2)| = a ^ 2 * Real.log a := by
        rw [Real.log_pow, Nat.cast_ofNat]
        rw [abs_of_nonneg (by positivity)]
        ring
      calc
        a ^ ξ * Real.log a ≤ a ^ 2 * Real.log a :=
          mul_le_mul_of_nonneg_right hpow hlog_pos.le
        _ = (1 / 2 : ℝ) * |a ^ 2 * Real.log (a ^ 2)| := hlog_sq.symm
        _ ≤ (2 / Real.exp 1) * a + (1 / 2 : ℝ) * |a ^ 2 * Real.log (a ^ 2)| :=
          le_add_of_nonneg_left hterm1_nn

private lemma rpow_le_max_mul_sq {b M q : ℝ} (hb : 0 ≤ b) (hbM : b ≤ M)
    (hq1 : 2 ≤ q) (hq2 : q ≤ 3) :
    b ^ q ≤ max 1 M * b ^ 2 := by
  rcases eq_or_lt_of_le hb with rfl | hpos
  · rw [Real.zero_rpow (by linarith)]
    positivity
  · by_cases hb1 : b ≤ 1
    · calc
        b ^ q ≤ b ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hpos hb1 hq1
        _ = 1 * b ^ 2 := by rw [Real.rpow_two, one_mul]
        _ ≤ max 1 M * b ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left 1 M) (sq_nonneg b)
    · push Not at hb1
      calc
        b ^ q ≤ b ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1.le hq2
        _ = b * b ^ 2 := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          ring
        _ ≤ M * b ^ 2 := mul_le_mul_of_nonneg_right hbM (sq_nonneg b)
        _ ≤ max 1 M * b ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right 1 M) (sq_nonneg b)

private lemma abs_rpow_slope_right_le {b M q : ℝ} (hb : 0 ≤ b) (hbM : b ≤ M)
    (hq1 : 2 < q) (hq2 : q ≤ 3) :
    |(b ^ q - b ^ 2) / (q - 2)| ≤
      (1 / 2 : ℝ) * |b ^ 2 * Real.log (b ^ 2)| + (M * max (Real.log M) 0) * b ^ 2 := by
  have hM : 0 ≤ M := le_trans hb hbM
  have hterm1_nn : 0 ≤ (1 / 2 : ℝ) * |b ^ 2 * Real.log (b ^ 2)| := by positivity
  have hterm2_nn : 0 ≤ (M * max (Real.log M) 0) * b ^ 2 := by positivity
  rcases eq_or_lt_of_le hb with rfl | hpos
  · rw [Real.zero_rpow (by linarith)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_self, zero_div,
      abs_zero, mul_zero, add_zero]
    positivity
  · have hcont : ContinuousOn (fun t : ℝ ↦ b ^ t) (Icc 2 q) :=
      fun t _ ↦ (Real.continuousAt_const_rpow hpos.ne').continuousWithinAt
    have hderiv : ∀ t ∈ Ioo 2 q, HasDerivAt (fun t : ℝ ↦ b ^ t) (b ^ t * Real.log b) t :=
      fun t _ ↦ ((hasDerivAt_id t).const_rpow hpos).congr_deriv (by simp [mul_comm])
    obtain ⟨η, ⟨hη2, hηq⟩, hη⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ b ^ t) _ hq1 hcont hderiv
    have hslope : (b ^ q - b ^ 2) / (q - 2) = b ^ η * Real.log b := by
      simpa [Real.rpow_two] using hη.symm
    rw [hslope]
    by_cases hb1 : b ≤ 1
    · have hlog_le : Real.log b ≤ 0 := Real.log_nonpos hb hb1
      rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hb η) hlog_le),
        ← mul_neg]
      have hpow : b ^ η ≤ b ^ 2 := by
        simpa [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_ge hpos hb1 hη2.le
      have hlog_sq : (1 / 2 : ℝ) * |b ^ 2 * Real.log (b ^ 2)| = b ^ 2 * (-Real.log b) := by
        rw [Real.log_pow, Nat.cast_ofNat]
        have hnp : b ^ 2 * (2 * Real.log b) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) (by linarith)
        rw [abs_of_nonpos hnp]
        ring
      calc
        b ^ η * (-Real.log b) ≤ b ^ 2 * (-Real.log b) :=
          mul_le_mul_of_nonneg_right hpow (neg_nonneg.mpr hlog_le)
        _ = (1 / 2 : ℝ) * |b ^ 2 * Real.log (b ^ 2)| := hlog_sq.symm
        _ ≤ (1 / 2 : ℝ) * |b ^ 2 * Real.log (b ^ 2)| + (M * max (Real.log M) 0) * b ^ 2 :=
          le_add_of_nonneg_right hterm2_nn
    · push Not at hb1
      have hlog_pos : 0 < Real.log b := Real.log_pos hb1
      rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hb η) hlog_pos.le)]
      have hpow : b ^ η ≤ M * b ^ 2 := by
        calc
          b ^ η ≤ b ^ (3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hb1.le (le_trans hηq.le hq2)
          _ = b * b ^ 2 := by
            rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            ring
          _ ≤ M * b ^ 2 := mul_le_mul_of_nonneg_right hbM (sq_nonneg b)
      have hlog_le : Real.log b ≤ max (Real.log M) 0 :=
        le_trans (Real.log_le_log hpos hbM) (le_max_left _ _)
      calc
        b ^ η * Real.log b ≤ (M * b ^ 2) * max (Real.log M) 0 :=
          mul_le_mul hpow hlog_le hlog_pos.le (by positivity)
        _ = (M * max (Real.log M) 0) * b ^ 2 := by ring
        _ ≤ (1 / 2 : ℝ) * |b ^ 2 * Real.log (b ^ 2)| + (M * max (Real.log M) 0) * b ^ 2 :=
          le_add_of_nonneg_left hterm1_nn

private lemma tendsto_rpow_slope_two {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun p : ℝ ↦ (a ^ p - a ^ 2) / (p - 2)) (𝓝[≠] (2 : ℝ))
      (𝓝 ((1 / 2 : ℝ) * (a ^ 2 * Real.log (a ^ 2)))) := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · have hEq : (fun p : ℝ ↦ ((0 : ℝ) ^ p - (0 : ℝ) ^ 2) / (p - 2)) =ᶠ[𝓝[≠] (2 : ℝ)]
        (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show (0 : ℝ) < 2 by norm_num))] with p hp
      rw [Real.zero_rpow (ne_of_gt hp)]
      simp
    have hval : (1 / 2 : ℝ) * ((0 : ℝ) ^ 2 * Real.log ((0 : ℝ) ^ 2)) = 0 := by simp
    rw [hval]
    exact tendsto_const_nhds.congr' hEq.symm
  · have hd : HasDerivAt (fun p : ℝ ↦ a ^ p) (a ^ (2 : ℝ) * Real.log a) 2 :=
      ((hasDerivAt_id (2 : ℝ)).const_rpow hpos).congr_deriv (by simp [mul_comm])
    have ht := hasDerivAt_iff_tendsto_slope.mp hd
    have hval : a ^ (2 : ℝ) * Real.log a = (1 / 2 : ℝ) * (a ^ 2 * Real.log (a ^ 2)) := by
      rw [Real.rpow_two, Real.log_pow, Nat.cast_ofNat]
      ring
    rw [hval] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p _
    simp [slope, div_eq_inv_mul]

private lemma integrable_norm_rpow_of_one_le_le_two {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {f : E → ℂ} (hf₁ : Integrable f μ)
    (hf₂ : MemLp f 2 μ) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    Integrable (fun x : E ↦ ‖f x‖ ^ p) μ := by
  have hsq : Integrable (fun x : E ↦ ‖f x‖ ^ 2) μ := by
    simpa [Real.rpow_two] using hf₂.integrable_norm_rpow (by norm_num) (by norm_num)
  have hmeas : AEStronglyMeasurable (fun x : E ↦ ‖f x‖ ^ p) μ :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).comp_aestronglyMeasurable
      hf₁.aestronglyMeasurable.norm
  refine (hf₁.norm.add hsq).mono' hmeas ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
  exact rpow_le_add_sq (norm_nonneg _) hp1 hp2

private lemma hasDerivWithinAt_integral_norm_rpow_left {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℂ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hf_ent : Integrable (fun x : E ↦ ‖f x‖ ^ 2 * Real.log (‖f x‖ ^ 2)) volume) :
    HasDerivWithinAt (fun p : ℝ ↦ ∫ x : E, ‖f x‖ ^ p)
      (-(1 / 2 : ℝ) * shannonDiffEntropy (fun x : E ↦ ‖f x‖ ^ 2)) (Iic 2) 2 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hdiff : Iic (2 : ℝ) \ {2} = Iio 2 := Iic_sdiff_right
  rw [hdiff]
  have hsq : Integrable (fun x : E ↦ ‖f x‖ ^ 2) volume := by
    simpa [Real.rpow_two] using hf₂.integrable_norm_rpow (by norm_num) (by norm_num)
  let F : ℝ → E → ℝ := fun p x ↦ (‖f x‖ ^ p - ‖f x‖ ^ 2) / (p - 2)
  let bound : E → ℝ := fun x ↦
    (2 / Real.exp 1) * ‖f x‖ + (1 / 2 : ℝ) * ‖‖f x‖ ^ 2 * Real.log (‖f x‖ ^ 2)‖
  have hF_meas : ∀ᶠ p in 𝓝[<] (2 : ℝ), AEStronglyMeasurable (F p) volume := by
    filter_upwards [Ico_mem_nhdsLT (show (3 / 2 : ℝ) < 2 by norm_num)] with p ⟨hp1, _⟩
    have hp_meas : AEStronglyMeasurable (fun x : E ↦ ‖f x‖ ^ p) volume :=
      (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).comp_aestronglyMeasurable
        hf₁.aestronglyMeasurable.norm
    exact (continuous_id.div_const (p - 2)).comp_aestronglyMeasurable
      (hp_meas.sub (hf₁.aestronglyMeasurable.norm.pow 2))
  have hbound_int : Integrable bound volume :=
    (hf₁.norm.const_mul (2 / Real.exp 1)).add (hf_ent.norm.const_mul (1 / 2 : ℝ))
  have hF_bound : ∀ᶠ p in 𝓝[<] (2 : ℝ), ∀ᵐ x ∂volume, ‖F p x‖ ≤ bound x := by
    have hmem : Ico (3 / 2 : ℝ) 2 ∈ 𝓝[<] (2 : ℝ) :=
      Ico_mem_nhdsLT (show (3 / 2 : ℝ) < 2 by norm_num)
    filter_upwards [hmem] with p ⟨hp1, hp2⟩
    filter_upwards with x
    simpa only [F, bound, Real.norm_eq_abs] using
      abs_rpow_slope_left_le (norm_nonneg (f x)) hp1 hp2
  have hF_lim : ∀ᵐ x ∂volume, Tendsto (fun p ↦ F p x) (𝓝[<] (2 : ℝ))
      (𝓝 ((1 / 2 : ℝ) * (‖f x‖ ^ 2 * Real.log (‖f x‖ ^ 2)))) := by
    filter_upwards with x
    exact (tendsto_rpow_slope_two (norm_nonneg (f x))).mono_left
      (nhdsWithin_mono 2 fun _ hx ↦ ne_of_lt hx)
  have htend := MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
    hF_meas hF_bound hbound_int hF_lim
  have hlim_eq :
      ∫ x : E, (1 / 2 : ℝ) * (‖f x‖ ^ 2 * Real.log (‖f x‖ ^ 2)) =
      -(1 / 2 : ℝ) * shannonDiffEntropy (fun x : E ↦ ‖f x‖ ^ 2) := by
    rw [integral_const_mul, shannonDiffEntropy_def]
    ring
  rw [hlim_eq] at htend
  refine htend.congr' ?_
  filter_upwards [Ico_mem_nhdsLT (show (3 / 2 : ℝ) < 2 by norm_num)] with p ⟨hp1, hp2⟩
  have hp_int : Integrable (fun x : E ↦ ‖f x‖ ^ p) volume :=
    integrable_norm_rpow_of_one_le_le_two hf₁ hf₂ (by linarith) hp2.le
  simp only [F, slope, vsub_eq_sub, smul_eq_mul, Real.rpow_two]
  rw [integral_div, integral_sub hp_int hsq, div_eq_inv_mul]

private lemma norm_sq_bochnerFourier_eq_dilateDensity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : E → ℂ) (ξ : E) :
    ‖MeasureTheory.bochnerFourier f ξ‖ ^ 2 =
      dilateDensity (2 * Real.pi)⁻¹ (fun u : E ↦ ‖𝓕 f u‖ ^ 2) ξ := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [MeasureTheory.bochnerFourier_eq_smul_fourier, dilateDensity_of_pos (inv_pos.mpr h2pi)]
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg h2pi.le _), mul_pow]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul h2pi.le]
  have hexp : -(Module.finrank ℝ E : ℝ) / 2 * ((2 : ℕ) : ℝ) = -(Module.finrank ℝ E : ℝ) := by
    push_cast
    ring
  rw [hexp, Real.rpow_neg h2pi.le, Real.rpow_natCast, inv_pow]

private lemma norm_sq_fourier_eq_dilateDensity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : E → ℂ) (u : E) :
    ‖𝓕 f u‖ ^ 2 =
      dilateDensity (2 * Real.pi) (fun ξ : E ↦ ‖MeasureTheory.bochnerFourier f ξ‖ ^ 2) u := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [dilateDensity_of_pos h2pi, norm_sq_bochnerFourier_eq_dilateDensity,
    dilateDensity_of_pos (inv_pos.mpr h2pi)]
  rw [smul_smul, inv_mul_cancel₀ h2pi.ne', one_smul, ← mul_assoc, inv_pow,
    mul_inv_cancel₀ (pow_ne_zero _ h2pi.ne'), one_mul]

private lemma isProbabilityDensity_norm_sq_fourier {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℂ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hf_norm : ∫ x : E, ‖f x‖ ^ 2 = 1) :
    IsProbabilityDensity (fun u : E ↦ ‖𝓕 f u‖ ^ 2) := by
  have hboch_mem : MemLp (MeasureTheory.bochnerFourier f) 2 volume :=
    hf₁.memLp_bochnerFourier_two hf₂
  have hboch_int : Integrable (fun ξ : E ↦ ‖MeasureTheory.bochnerFourier f ξ‖ ^ 2) volume := by
    simpa [Real.rpow_two] using hboch_mem.integrable_norm_rpow (by norm_num) (by norm_num)
  have hboch_prob : IsProbabilityDensity (fun ξ : E ↦ ‖MeasureTheory.bochnerFourier f ξ‖ ^ 2) := by
    rw [isProbabilityDensity_iff]
    refine ⟨fun _ ↦ sq_nonneg _, hboch_int, ?_⟩
    rw [hf₁.integral_norm_sq_bochnerFourier_eq hf₂, hf_norm]
  have hdil := isProbabilityDensity_dilateDensity (by positivity : (2 * Real.pi) ≠ 0) hboch_prob
  have heq : dilateDensity (2 * Real.pi) (fun ξ : E ↦ ‖MeasureTheory.bochnerFourier f ξ‖ ^ 2) =
      fun u : E ↦ ‖𝓕 f u‖ ^ 2 :=
    funext fun u ↦ (norm_sq_fourier_eq_dilateDensity f u).symm
  rwa [heq] at hdil

private lemma norm_fourier_le_integral_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℂ} (ξ : E) :
    ‖𝓕 f ξ‖ ≤ ∫ x : E, ‖f x‖ :=
  VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume (innerₗ E) f ξ

private lemma continuous_fourier_of_integrable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℂ} (hf₁ : Integrable f volume) :
    Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf₁

private lemma integrable_norm_rpow_fourier_of_two_le_le_three {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℂ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hf_norm : ∫ x : E, ‖f x‖ ^ 2 = 1) {q : ℝ} (hq1 : 2 ≤ q) (hq2 : q ≤ 3) :
    Integrable (fun ξ : E ↦ ‖𝓕 f ξ‖ ^ q) volume := by
  have hprob := isProbabilityDensity_norm_sq_fourier hf₁ hf₂ hf_norm
  have hcont : Continuous (𝓕 f) := continuous_fourier_of_integrable hf₁
  let M : ℝ := ∫ x : E, ‖f x‖
  have hmeas : AEStronglyMeasurable (fun ξ : E ↦ ‖𝓕 f ξ‖ ^ q) volume :=
    (hcont.norm.rpow_const fun _ ↦ Or.inr (by linarith)).aestronglyMeasurable
  refine (hprob.integrable.const_mul (max 1 M)).mono' hmeas ?_
  filter_upwards with ξ
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
  exact rpow_le_max_mul_sq (norm_nonneg _) (norm_fourier_le_integral_norm ξ) hq1 hq2

private lemma hasDerivWithinAt_integral_norm_rpow_fourier_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℂ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hf_norm : ∫ x : E, ‖f x‖ ^ 2 = 1)
    (hfhat_ent : Integrable (fun ξ : E ↦ ‖𝓕 f ξ‖ ^ 2 * Real.log (‖𝓕 f ξ‖ ^ 2)) volume) :
    HasDerivWithinAt (fun q : ℝ ↦ ∫ ξ : E, ‖𝓕 f ξ‖ ^ q)
      (-(1 / 2 : ℝ) * shannonDiffEntropy (fun ξ : E ↦ ‖𝓕 f ξ‖ ^ 2)) (Ici 2) 2 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hdiff : Ici (2 : ℝ) \ {2} = Ioi 2 := by
    ext x
    simp [lt_iff_le_and_ne, eq_comm]
  rw [hdiff]
  have hprob := isProbabilityDensity_norm_sq_fourier hf₁ hf₂ hf_norm
  have hcont : Continuous (𝓕 f) := continuous_fourier_of_integrable hf₁
  let M : ℝ := ∫ x : E, ‖f x‖
  let G : ℝ → E → ℝ := fun q ξ ↦ (‖𝓕 f ξ‖ ^ q - ‖𝓕 f ξ‖ ^ 2) / (q - 2)
  let bound : E → ℝ := fun ξ ↦
    (1 / 2 : ℝ) * ‖‖𝓕 f ξ‖ ^ 2 * Real.log (‖𝓕 f ξ‖ ^ 2)‖ +
      (M * max (Real.log M) 0) * ‖𝓕 f ξ‖ ^ 2
  have hG_meas : ∀ᶠ q in 𝓝[>] (2 : ℝ), AEStronglyMeasurable (G q) volume := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hq_meas : AEStronglyMeasurable (fun ξ : E ↦ ‖𝓕 f ξ‖ ^ q) volume :=
      (hcont.norm.rpow_const fun _ ↦ Or.inr (by linarith [Set.mem_Ioi.mp hq])).aestronglyMeasurable
    exact (continuous_id.div_const (q - 2)).comp_aestronglyMeasurable
      (hq_meas.sub (hcont.aestronglyMeasurable.norm.pow 2))
  have hbound_int : Integrable bound volume :=
    (hfhat_ent.norm.const_mul (1 / 2 : ℝ)).add
      (hprob.integrable.const_mul (M * max (Real.log M) 0))
  have hG_bound : ∀ᶠ q in 𝓝[>] (2 : ℝ), ∀ᵐ ξ ∂volume, ‖G q ξ‖ ≤ bound ξ := by
    have hmem : Ioc (2 : ℝ) 3 ∈ 𝓝[>] (2 : ℝ) :=
      Ioc_mem_nhdsGT (show (2 : ℝ) < 3 by norm_num)
    filter_upwards [hmem] with q ⟨hq1, hq2⟩
    filter_upwards with ξ
    simpa only [G, bound, Real.norm_eq_abs] using
      abs_rpow_slope_right_le (norm_nonneg (𝓕 f ξ)) (norm_fourier_le_integral_norm ξ) hq1 hq2
  have hG_lim : ∀ᵐ ξ ∂volume, Tendsto (fun q ↦ G q ξ) (𝓝[>] (2 : ℝ))
      (𝓝 ((1 / 2 : ℝ) * (‖𝓕 f ξ‖ ^ 2 * Real.log (‖𝓕 f ξ‖ ^ 2)))) := by
    filter_upwards with ξ
    exact (tendsto_rpow_slope_two (norm_nonneg (𝓕 f ξ))).mono_left
      (nhdsWithin_mono 2 fun _ hq ↦ ne_of_gt hq)
  have htend := MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
    hG_meas hG_bound hbound_int hG_lim
  have hlim_eq :
      ∫ ξ : E, (1 / 2 : ℝ) * (‖𝓕 f ξ‖ ^ 2 * Real.log (‖𝓕 f ξ‖ ^ 2)) =
      -(1 / 2 : ℝ) * shannonDiffEntropy (fun ξ : E ↦ ‖𝓕 f ξ‖ ^ 2) := by
    rw [integral_const_mul, shannonDiffEntropy_def]
    ring
  rw [hlim_eq] at htend
  refine htend.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (show (2 : ℝ) < 3 by norm_num)] with q ⟨hq1, hq2⟩
  have hq_int : Integrable (fun ξ : E ↦ ‖𝓕 f ξ‖ ^ q) volume :=
    integrable_norm_rpow_fourier_of_two_le_le_three hf₁ hf₂ hf_norm hq1.le hq2
  simp only [G, slope, vsub_eq_sub, smul_eq_mul, Real.rpow_two]
  rw [integral_div, integral_sub hq_int hprob.integrable, div_eq_inv_mul]

private lemma eLpNorm_ofReal_eq_ofReal_integral_rpow {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {h : E → ℂ} {r : ℝ} (hr : 0 < r)
    (hmeas : AEStronglyMeasurable h μ)
    (hint : Integrable (fun x : E ↦ ‖h x‖ ^ r) μ) :
    eLpNorm h (ENNReal.ofReal r) μ =
      ENNReal.ofReal ((∫ x : E, ‖h x‖ ^ r ∂μ) ^ (1 / r)) := by
  have hr_ne0 : ENNReal.ofReal r ≠ 0 := by simp [hr]
  have hr_top : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_eLpNorm' hr_ne0 hr_top hmeas, eLpNorm'_eq_lintegral_eNorm,
    ENNReal.toReal_ofReal hr.le]
  have hlint : ∫⁻ x : E, ‖h x‖ₑ ^ r ∂μ = ENNReal.ofReal (∫ x : E, ‖h x‖ ^ r ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) r)]
    refine lintegral_congr fun x ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (h x)) hr.le, ofReal_norm]
  rw [hlint, ENNReal.ofReal_rpow_of_nonneg
    (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) r) (by positivity)]

private lemma conjExponent_ofReal_eq {p : ℝ} (hp : 1 < p) :
    (ENNReal.ofReal p).conjExponent = ENNReal.ofReal (p / (p - 1)) := by
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.holderConjugate_iff.mpr ⟨hp, by
    have hsub : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
    have hp0 : p ≠ 0 := by linarith
    field_simp
    ring⟩
  have : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal (p / (p - 1))) := hpq.ennrealOfReal
  exact ENNReal.HolderConjugate.conjExponent_eq (p := ENNReal.ofReal p)
    (q := ENNReal.ofReal (p / (p - 1)))

/-- **Multidimensional Hirschman--Beckner--Białynicki-Birula--Mycielski entropic uncertainty
inequality** for the unitary Fourier transform `𝓕 f (ξ) = ∫ x, exp (-2π i ⟪x, ξ⟫) f(x) dx` on a
finite-dimensional real inner product space `E`. -/
theorem hirschman_beckner_fourier {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℂ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hf_norm : ∫ x : E, ‖f x‖ ^ 2 = 1)
    (hf_ent : Integrable (fun x : E ↦ ‖f x‖ ^ 2 * Real.log (‖f x‖ ^ 2)) volume)
    (hfhat_ent : Integrable (fun ξ : E ↦ ‖𝓕 f ξ‖ ^ 2 * Real.log (‖𝓕 f ξ‖ ^ 2)) volume) :
    (Module.finrank ℝ E : ℝ) * Real.log (Real.exp 1 / 2) ≤
      shannonDiffEntropy (fun x : E ↦ ‖f x‖ ^ 2) +
        shannonDiffEntropy (fun ξ : E ↦ ‖𝓕 f ξ‖ ^ 2) := by
  let d : ℕ := Module.finrank ℝ E
  let If : ℝ → ℝ := fun p ↦ ∫ x : E, ‖f x‖ ^ p
  let Ig : ℝ → ℝ := fun q ↦ ∫ ξ : E, ‖𝓕 f ξ‖ ^ q
  let qf : ℝ → ℝ := fun p ↦ p / (p - 1)
  let Hf : ℝ := shannonDiffEntropy (fun x : E ↦ ‖f x‖ ^ 2)
  let Hg : ℝ := shannonDiffEntropy (fun ξ : E ↦ ‖𝓕 f ξ‖ ^ 2)
  let Φ : ℝ → ℝ := fun p ↦
    (d : ℝ) * Real.log (becknerYoungConst p) +
      (1 / p) * Real.log (If p) - ((p - 1) / p) * Real.log (Ig (qf p))
  have hprob_g := isProbabilityDensity_norm_sq_fourier hf₁ hf₂ hf_norm
  have hIf2 : If 2 = 1 := by simpa [If, Real.rpow_two] using hf_norm
  have hIg2 : Ig 2 = 1 := by simpa [Ig, Real.rpow_two] using hprob_g.integral_eq_one
  have hqf2 : qf 2 = 2 := by norm_num [qf]
  have hΦ2 : Φ 2 = 0 := by
    simp [Φ, becknerYoungConst_two, hIf2, hqf2, hIg2]
  have hIf_deriv : HasDerivWithinAt If (-(1 / 2 : ℝ) * Hf) (Iic 2) 2 :=
    hasDerivWithinAt_integral_norm_rpow_left hf₁ hf₂ hf_ent
  have hIg_deriv : HasDerivWithinAt Ig (-(1 / 2 : ℝ) * Hg) (Ici 2) 2 :=
    hasDerivWithinAt_integral_norm_rpow_fourier_right hf₁ hf₂ hf_norm hfhat_ent
  let s : Set ℝ := Icc (3 / 2 : ℝ) 2
  have hs_sub : s ⊆ Iic 2 := fun _ hx ↦ hx.2
  have hmaps : MapsTo qf s (Ici 2) := by
    intro p ⟨hp1, hp2⟩
    change 2 ≤ p / (p - 1)
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hqf_deriv : HasDerivAt qf (-1) 2 := by
    have hnum : HasDerivAt (fun p : ℝ ↦ p) 1 2 := hasDerivAt_id 2
    have hden : HasDerivAt (fun p : ℝ ↦ p - 1) 1 2 := (hasDerivAt_id 2).sub_const 1
    exact (hnum.div hden (by norm_num : (2 : ℝ) - 1 ≠ 0)).congr_deriv (by norm_num)
  have hIg_comp : HasDerivWithinAt (fun p ↦ Ig (qf p)) ((1 / 2 : ℝ) * Hg) s 2 := by
    have hcomp := HasDerivWithinAt.comp (s' := Ici 2) 2 (by simpa [hqf2] using hIg_deriv)
      hqf_deriv.hasDerivWithinAt hmaps
    simpa [Function.comp_def, mul_neg, neg_mul, neg_neg] using hcomp
  have hlogIf : HasDerivWithinAt (fun p ↦ Real.log (If p)) (-(1 / 2 : ℝ) * Hf) s 2 := by
    have h := (hIf_deriv.mono hs_sub).log (by rw [hIf2]; norm_num)
    simpa [hIf2] using h
  have hlogIg : HasDerivWithinAt (fun p ↦ Real.log (Ig (qf p))) ((1 / 2 : ℝ) * Hg) s 2 := by
    have h := hIg_comp.log (by rw [hqf2, hIg2]; norm_num)
    simpa [hqf2, hIg2] using h
  have hterm1 : HasDerivWithinAt (fun p ↦ (d : ℝ) * Real.log (becknerYoungConst p))
      ((d : ℝ) * ((1 / 4 : ℝ) * Real.log (Real.exp 1 / 2))) s 2 :=
    (hasDerivAt_log_becknerYoungConst_two.const_mul (d : ℝ)).hasDerivWithinAt
  have hterm2 : HasDerivWithinAt (fun p ↦ (1 / p) * Real.log (If p))
      (-(1 / 4 : ℝ) * Hf) s 2 := by
    have hinv : HasDerivAt (fun p : ℝ ↦ 1 / p) (-(2 ^ 2)⁻¹) 2 := by
      simpa [one_div] using hasDerivAt_inv (by norm_num : (2 : ℝ) ≠ 0)
    have hmul := hinv.hasDerivWithinAt.mul hlogIf
    refine hmul.congr_deriv ?_
    rw [hIf2, Real.log_one]
    ring
  have hterm3 : HasDerivWithinAt (fun p ↦ ((p - 1) / p) * Real.log (Ig (qf p)))
      ((1 / 4 : ℝ) * Hg) s 2 := by
    have hcoef : HasDerivAt (fun p : ℝ ↦ (p - 1) / p) (1 / 4 : ℝ) 2 := by
      have hnum : HasDerivAt (fun p : ℝ ↦ p - 1) 1 2 := (hasDerivAt_id 2).sub_const 1
      have hden : HasDerivAt (fun p : ℝ ↦ p) 1 2 := hasDerivAt_id 2
      have hdiv := hnum.div hden (by norm_num : (2 : ℝ) ≠ 0)
      exact hdiv.congr_deriv (by norm_num)
    have hmul := hcoef.hasDerivWithinAt.mul hlogIg
    refine hmul.congr_deriv ?_
    rw [hqf2, hIg2, Real.log_one]
    ring
  have hΦ_deriv : HasDerivWithinAt Φ
      ((d : ℝ) * ((1 / 4 : ℝ) * Real.log (Real.exp 1 / 2)) -
        (1 / 4 : ℝ) * Hf - (1 / 4 : ℝ) * Hg) s 2 := by
    have h := (hterm1.add hterm2).sub hterm3
    exact h.congr_deriv (by ring)
  have hIf_pos : ∀ᶠ p in 𝓝[<] (2 : ℝ), 0 < If p := by
    have hcont : ContinuousWithinAt If s 2 := (hIf_deriv.mono hs_sub).continuousWithinAt
    have htend : Tendsto If (𝓝[<] (2 : ℝ)) (𝓝 1) := by
      rw [← hIf2]
      refine hcont.tendsto.mono_left ?_
      rw [nhdsWithin_le_iff]
      exact Ico_mem_nhdsLT (show (3 / 2 : ℝ) < 2 by norm_num) |>
        Filter.mem_of_superset <| fun _ hx ↦ ⟨hx.1, hx.2.le⟩
    exact htend.eventually (lt_mem_nhds one_pos)
  have hIg_pos : ∀ᶠ p in 𝓝[<] (2 : ℝ), 0 < Ig (qf p) := by
    have hcont : ContinuousWithinAt (fun p ↦ Ig (qf p)) s 2 := hIg_comp.continuousWithinAt
    have hIgq2 : Ig (qf 2) = 1 := by rw [hqf2, hIg2]
    have htend : Tendsto (fun p ↦ Ig (qf p)) (𝓝[<] (2 : ℝ)) (𝓝 1) := by
      rw [← hIgq2]
      refine hcont.tendsto.mono_left ?_
      rw [nhdsWithin_le_iff]
      exact Ico_mem_nhdsLT (show (3 / 2 : ℝ) < 2 by norm_num) |>
        Filter.mem_of_superset <| fun _ hx ↦ ⟨hx.1, hx.2.le⟩
    exact htend.eventually (lt_mem_nhds one_pos)
  have hΦ_nonneg : ∀ᶠ p in 𝓝[<] (2 : ℝ), 0 ≤ Φ p := by
    filter_upwards [Ico_mem_nhdsLT (show (3 / 2 : ℝ) < 2 by norm_num), hIf_pos, hIg_pos] with
      p ⟨hp1, hp2⟩ hIfp hIgp
    have hp_gt1 : 1 < p := by linarith
    have hp_pos : 0 < p := by linarith
    have hq_ge2 : 2 ≤ qf p := hmaps ⟨hp1, hp2.le⟩
    have hq_le3 : qf p ≤ 3 := by
      change p / (p - 1) ≤ 3
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hq_pos : 0 < qf p := by linarith
    have hp_int : Integrable (fun x : E ↦ ‖f x‖ ^ p) volume :=
      integrable_norm_rpow_of_one_le_le_two hf₁ hf₂ hp_gt1.le hp2.le
    have hq_int : Integrable (fun ξ : E ↦ ‖𝓕 f ξ‖ ^ qf p) volume :=
      integrable_norm_rpow_fourier_of_two_le_le_three hf₁ hf₂ hf_norm hq_ge2 hq_le3
    have hhy := hf₁.eLpNorm_fourier_le_becknerYoungConst (p := ENNReal.ofReal p)
      (ENNReal.one_le_ofReal.mpr hp_gt1.le)
      (by simpa [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp2.le)
    rw [ENNReal.toReal_ofReal hp_pos.le, conjExponent_ofReal_eq hp_gt1,
      eLpNorm_ofReal_eq_ofReal_integral_rpow hq_pos
        (continuous_fourier_of_integrable hf₁).aestronglyMeasurable hq_int,
      eLpNorm_ofReal_eq_ofReal_integral_rpow hp_pos hf₁.aestronglyMeasurable hp_int] at hhy
    have hC_pos : 0 < becknerYoungConst p := becknerYoungConst_pos hp_gt1
    have hrhs_nn : 0 ≤ becknerYoungConst p ^ d * If p ^ (1 / p) := by positivity
    rw [← ENNReal.ofReal_mul (pow_nonneg hC_pos.le d),
      ENNReal.ofReal_le_ofReal_iff hrhs_nn] at hhy
    have hlog_le := Real.log_le_log (Real.rpow_pos_of_pos hIgp _) hhy
    rw [Real.log_rpow hIgp, Real.log_mul (pow_ne_zero d hC_pos.ne')
      (Real.rpow_pos_of_pos hIfp _).ne', Real.log_pow, Real.log_rpow hIfp] at hlog_le
    have hinv_q : 1 / qf p = (p - 1) / p := by
      simp only [qf]
      field_simp [hp_pos.ne', (show p - 1 ≠ 0 by linarith)]
    rw [hinv_q] at hlog_le
    dsimp only [Φ]
    linarith
  have hslope_tend : Tendsto (slope Φ 2) (𝓝[<] (2 : ℝ))
      (𝓝 ((d : ℝ) * ((1 / 4 : ℝ) * Real.log (Real.exp 1 / 2)) -
        (1 / 4 : ℝ) * Hf - (1 / 4 : ℝ) * Hg)) := by
    have ht := hasDerivWithinAt_iff_tendsto_slope.mp hΦ_deriv
    have hs_diff : s \ {2} = Ico (3 / 2 : ℝ) 2 := by
      ext x
      simp [s, lt_iff_le_and_ne]
    rw [hs_diff, nhdsWithin_Ico_eq_nhdsLT (show (3 / 2 : ℝ) < 2 by norm_num)] at ht
    exact ht
  have hslope_nonpos : ∀ᶠ p in 𝓝[<] (2 : ℝ), slope Φ 2 p ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin, hΦ_nonneg] with p hp hΦp
    rw [slope_def_field, hΦ2, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos hΦp (sub_nonpos.mpr (le_of_lt hp))
  have hderiv_le : (d : ℝ) * ((1 / 4 : ℝ) * Real.log (Real.exp 1 / 2)) -
      (1 / 4 : ℝ) * Hf - (1 / 4 : ℝ) * Hg ≤ 0 :=
    le_of_tendsto hslope_tend hslope_nonpos
  linarith

private lemma integrable_dilateDensity_mul_log {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {a : ℝ} (ha : 0 < a) {ρ : E → ℝ} (hρ_nn : ∀ x, 0 ≤ ρ x)
    (hρ_int : Integrable ρ volume)
    (hρ_log : Integrable (fun x : E ↦ ρ x * Real.log (ρ x)) volume) :
    Integrable (fun x : E ↦ dilateDensity a ρ x * Real.log (dilateDensity a ρ x)) volume := by
  let d : ℕ := Module.finrank ℝ E
  have hcomb : Integrable (fun y : E ↦ (d : ℝ) * Real.log a * ρ y + ρ y * Real.log (ρ y))
      volume := (hρ_int.const_mul ((d : ℝ) * Real.log a)).add hρ_log
  have hcomp : Integrable
      (fun x : E ↦ a ^ d * ((d : ℝ) * Real.log a * ρ (a • x) + ρ (a • x) * Real.log (ρ (a • x))))
      volume := (hcomb.comp_smul ha.ne').const_mul (a ^ d)
  refine hcomp.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [dilateDensity_of_pos ha]
  rcases eq_or_lt_of_le (hρ_nn (a • x)) with h0 | hpos
  · simp [← h0]
  · rw [Real.log_mul (pow_ne_zero d ha.ne') hpos.ne', Real.log_pow]
    ring

/-- **Multidimensional Hirschman--Beckner--Białynicki-Birula--Mycielski entropic uncertainty
inequality** for the unitary Bochner Fourier transform
`bochnerFourier f (ξ) = (2π)^{-d/2} ∫ x, exp (-i ⟪x, ξ⟫) f(x) dx` on a finite-dimensional real
inner product space `E`. -/
theorem hirschman_beckner_bochnerFourier {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℂ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hf_norm : ∫ x : E, ‖f x‖ ^ 2 = 1)
    (hf_ent : Integrable (fun x : E ↦ ‖f x‖ ^ 2 * Real.log (‖f x‖ ^ 2)) volume)
    (hfhat_ent : Integrable
      (fun ξ : E ↦ ‖MeasureTheory.bochnerFourier f ξ‖ ^ 2 *
        Real.log (‖MeasureTheory.bochnerFourier f ξ‖ ^ 2)) volume) :
    (Module.finrank ℝ E : ℝ) * Real.log (Real.pi * Real.exp 1) ≤
      shannonDiffEntropy (fun x : E ↦ ‖f x‖ ^ 2) +
        shannonDiffEntropy (fun ξ : E ↦ ‖MeasureTheory.bochnerFourier f ξ‖ ^ 2) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hboch_mem : MemLp (MeasureTheory.bochnerFourier f) 2 volume :=
    hf₁.memLp_bochnerFourier_two hf₂
  have hboch_int : Integrable (fun ξ : E ↦ ‖MeasureTheory.bochnerFourier f ξ‖ ^ 2) volume := by
    simpa [Real.rpow_two] using hboch_mem.integrable_norm_rpow (by norm_num) (by norm_num)
  have hfhat_fourier_ent :
      Integrable (fun u : E ↦ ‖𝓕 f u‖ ^ 2 * Real.log (‖𝓕 f u‖ ^ 2)) volume := by
    have hdil := integrable_dilateDensity_mul_log h2pi (fun _ ↦ sq_nonneg _) hboch_int hfhat_ent
    refine hdil.congr (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [← norm_sq_fourier_eq_dilateDensity f u]
  have hbase := hirschman_beckner_fourier hf₁ hf₂ hf_norm hf_ent hfhat_fourier_ent
  have hprob_fhat := isProbabilityDensity_norm_sq_fourier hf₁ hf₂ hf_norm
  have hboch_eq : (fun ξ : E ↦ ‖MeasureTheory.bochnerFourier f ξ‖ ^ 2) =
      dilateDensity (2 * Real.pi)⁻¹ (fun u : E ↦ ‖𝓕 f u‖ ^ 2) :=
    funext fun ξ ↦ norm_sq_bochnerFourier_eq_dilateDensity f ξ
  rw [hboch_eq, shannonDiffEntropy_dilateDensity (inv_pos.mpr h2pi) hprob_fhat hfhat_fourier_ent,
    Real.log_inv]
  have hlog : Real.log (Real.pi * Real.exp 1) =
      Real.log (Real.exp 1 / 2) + Real.log (2 * Real.pi) := by
    rw [← Real.log_mul (by positivity) h2pi.ne']
    congr 1
    ring
  rw [hlog, mul_add]
  linarith

/-- Specialization of `hirschman_beckner_bochnerFourier` to `EuclideanSpace ℝ (Fin d)`. -/
theorem hirschman_beckner_bochnerFourier_euclidean {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hf_norm : ∫ x : EuclideanSpace ℝ (Fin d), ‖f x‖ ^ 2 = 1)
    (hf_ent : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖f x‖ ^ 2 * Real.log (‖f x‖ ^ 2)) volume)
    (hfhat_ent : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ‖MeasureTheory.bochnerFourier f ξ‖ ^ 2 *
        Real.log (‖MeasureTheory.bochnerFourier f ξ‖ ^ 2)) volume) :
    (d : ℝ) * Real.log (Real.pi * Real.exp 1) ≤
      shannonDiffEntropy (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖f x‖ ^ 2) +
        shannonDiffEntropy (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          ‖MeasureTheory.bochnerFourier f ξ‖ ^ 2) := by
  simpa [finrank_euclideanSpace_fin] using
    hirschman_beckner_bochnerFourier hf₁ hf₂ hf_norm hf_ent hfhat_ent

/-- Specialization of `hirschman_beckner_bochnerFourier` to the real line `ℝ`. -/
theorem hirschman_beckner_bochnerFourier_real
    {f : ℝ → ℂ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hf_norm : ∫ x : ℝ, ‖f x‖ ^ 2 = 1)
    (hf_ent : Integrable (fun x : ℝ ↦ ‖f x‖ ^ 2 * Real.log (‖f x‖ ^ 2)) volume)
    (hfhat_ent : Integrable (fun ξ : ℝ ↦
      ‖MeasureTheory.bochnerFourier f ξ‖ ^ 2 *
        Real.log (‖MeasureTheory.bochnerFourier f ξ‖ ^ 2)) volume) :
    Real.log (Real.pi * Real.exp 1) ≤
      shannonDiffEntropy (fun x : ℝ ↦ ‖f x‖ ^ 2) +
        shannonDiffEntropy (fun ξ : ℝ ↦ ‖MeasureTheory.bochnerFourier f ξ‖ ^ 2) := by
  simpa [Module.finrank_self] using
    hirschman_beckner_bochnerFourier hf₁ hf₂ hf_norm hf_ent hfhat_ent

/-- Sharpness witness for `hirschman_beckner_bochnerFourier_real`: the normalized Gaussian
`g(x) = π ^ (-1/4) * exp (-x² / 2)` belongs to `L¹(ℝ) ∩ L²(ℝ)` with unit `L²` norm and integrable
entropy density, is fixed by `MeasureTheory.bochnerFourier`, and attains exact equality
`h(|g|²) + h(|bochnerFourier g|²) = Real.log (Real.pi * Real.exp 1)`. -/
theorem hirschman_beckner_bochnerFourier_gaussian_eq_real :
    let g : ℝ → ℂ := fun x ↦ ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
      Complex.exp (-(x ^ 2 / 2 : ℝ))
    Integrable g volume ∧ MemLp g 2 volume ∧
      (∫ x : ℝ, ‖g x‖ ^ 2 = 1) ∧
      Integrable (fun x : ℝ ↦ ‖g x‖ ^ 2 * Real.log (‖g x‖ ^ 2)) volume ∧
      MeasureTheory.bochnerFourier g = g ∧
      shannonDiffEntropy (fun x : ℝ ↦ ‖g x‖ ^ 2) +
        shannonDiffEntropy (fun ξ : ℝ ↦ ‖MeasureTheory.bochnerFourier g ξ‖ ^ 2) =
          Real.log (Real.pi * Real.exp 1) := by
  intro g
  have hpi : 0 < Real.pi := Real.pi_pos
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hc_nn : 0 ≤ Real.pi ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hpi.le _
  have hnorm_g : ∀ x : ℝ, ‖g x‖ = Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-(x ^ 2 / 2)) := by
    intro x
    simp only [g, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_nn]
    congr 1
    rw [show (-(x ^ 2 / 2 : ℝ) : ℂ) = ((-(x ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_ofReal]
  have hnorm_sq : (fun x : ℝ ↦ ‖g x‖ ^ 2) = isotropicGaussianPDF (1 / 2 : ℝ) := by
    ext x
    rw [hnorm_g x, isotropicGaussianPDF_apply hhalf x, Module.finrank_self, Nat.cast_one,
      mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hpi.le, ← Real.exp_nat_mul]
    simp only [Nat.cast_ofNat, Real.norm_eq_abs, sq_abs]
    congr 1
    · congr 1 <;> ring
    · congr 1
      ring
  have hg_cont : Continuous g := by
    unfold g
    fun_prop
  have hg_int : Integrable g volume := by
    have hgauss : Integrable (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by norm_num)
    refine (hgauss.const_mul (Real.pi ^ (-(1 / 4 : ℝ)))).mono' hg_cont.aestronglyMeasurable ?_
    filter_upwards with x
    rw [hnorm_g x]
    have : -(x ^ 2 / 2) = -(1 / 2 : ℝ) * x ^ 2 := by ring
    rw [this]
  have hg_memLp : MemLp g 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hg_cont.aestronglyMeasurable).mpr ?_
    rw [hnorm_sq]
    exact integrable_isotropicGaussianPDF (1 / 2 : ℝ)
  have hg_norm : ∫ x : ℝ, ‖g x‖ ^ 2 = 1 := by
    rw [hnorm_sq]
    exact integral_isotropicGaussianPDF hhalf
  have hg_ent : Integrable (fun x : ℝ ↦ ‖g x‖ ^ 2 * Real.log (‖g x‖ ^ 2)) volume := by
    have h1 := (integrable_isotropicGaussianPDF (E := ℝ) (1 / 2 : ℝ)).const_mul
      (-(1 / 2 : ℝ) * Real.log Real.pi)
    have h2 := integrable_norm_sq_mul_isotropicGaussianPDF (E := ℝ) (1 / 2 : ℝ)
    refine (h1.sub h2).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    have hgx : ‖g x‖ ^ 2 = isotropicGaussianPDF (1 / 2 : ℝ) x := congr_fun hnorm_sq x
    simp only [Pi.sub_apply]
    rw [hgx, isotropicGaussianPDF_apply hhalf x, Module.finrank_self, Nat.cast_one]
    have hcoeff : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
    have hexp_arg : -‖x‖ ^ 2 / (2 * (1 / 2 : ℝ)) = -(‖x‖ ^ 2) := by ring
    rw [hcoeff, hexp_arg, Real.log_mul (Real.rpow_pos_of_pos hpi _).ne' (Real.exp_pos _).ne',
      Real.log_rpow hpi, Real.log_exp]
    ring
  have hg_fixed : MeasureTheory.bochnerFourier g = g := by
    ext ξ
    have hfun : g = fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2) •
        ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) := by
      ext x
      simp only [g, Complex.real_smul]
      rw [show (-(x ^ 2 / 2 : ℝ) : ℂ) = ((-(x ^ 2) / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_exp]
      ring
    rw [hfun]
    exact MeasureTheory.bochnerFourier_gaussian_real ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) ξ
  have hg_shannon : shannonDiffEntropy (fun x : ℝ ↦ ‖g x‖ ^ 2) =
      (1 / 2 : ℝ) * Real.log (Real.pi * Real.exp 1) := by
    rw [hnorm_sq, shannonDiffEntropy_isotropicGaussianPDF hhalf, Module.finrank_self, Nat.cast_one]
    congr 2
    ring
  refine ⟨hg_int, hg_memLp, hg_norm, hg_ent, hg_fixed, ?_⟩
  rw [hg_fixed, hg_shannon]
  ring

end

end InformationTheory
