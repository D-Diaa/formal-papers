module

public import PaperLib.Analysis.MellinTransform.BandLimited

import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Multidimensional Exponential Sampling and Cardinal Truncation Bounds

This module develops multidimensional exponential sampling on `MeasureTheory.mellinPosOrthant n`,
Parseval sampling identities, quantitative sinc-series tail and truncation error bounds, and
non-vacuity and strict-bandwidth witnesses:

1. **Normalized sinc Parseval identities and tail bounds**:
   `MeasureTheory.hasSum_sq_sinc_pi_sub`, `MeasureTheory.hasSum_sq_mellinSincPi_sub`,
   `MeasureTheory.tsum_sq_sinc_pi_sub_tail_nat_le`, `MeasureTheory.tsum_sq_sinc_pi_sub_tail_le`,
   `MeasureTheory.tsum_sq_mellinSincPi_sub_tail_nat_le`, and
   `MeasureTheory.tsum_sq_mellinSincPi_sub_tail_le`.
2. **Mellin membership and `L²`-orthogonality of shifted `lin` kernels**:
   `MeasureTheory.memLp_two_mellinMeasurePi_mellinLinShift`,
   `MeasureTheory.isMellinBandLimitedPi_mellinLinShift`,
   `MeasureTheory.isMellinBandLimitedPi_mellinLinShift_div_pi`,
   `MeasureTheory.inner_mellinLinShift`, and `MeasureTheory.xWeightedNormPi_mellinLinShift`.
3. **Exponential sampling expansion, Parseval frame identity, and truncation bounds**:
   `MeasureTheory.Lp.hasSum_sampling_norm_sq`,
   `MeasureTheory.IsMellinBandLimitedPi.hasSum_sampling_norm_sq`,
   `MeasureTheory.Lp.hasSum_mellinBandLimitedRep_sampling`,
   `MeasureTheory.IsMellinBandLimitedPi.hasSum_sampling`,
   `MeasureTheory.IsMellinBandLimitedPi.norm_sub_sampling_sum_nat_le`,
   `MeasureTheory.IsMellinBandLimitedPi.norm_sub_sampling_sum_le`, along with Nyquist (`W / π`)
   and oversampled (`W ≤ π * T`) specializations for `IsMellinBandLimitedPi c W`.
4. **Non-vacuity and strict-bandwidth witnesses**:
   `MeasureTheory.exists_nontrivial_mellin_sampling_witness` and
   `MeasureTheory.not_isMellinBandLimitedPi_mellinLinShift_strict`.

## Main declarations

- `MeasureTheory.hasSum_sq_sinc_pi_sub`, `MeasureTheory.hasSum_sq_mellinSincPi_sub`,
  `MeasureTheory.tsum_sq_sinc_pi_sub_tail_nat_le`, `MeasureTheory.tsum_sq_sinc_pi_sub_tail_le`,
  `MeasureTheory.tsum_sq_mellinSincPi_sub_tail_nat_le`,
  `MeasureTheory.tsum_sq_mellinSincPi_sub_tail_le`
- `MeasureTheory.memLp_two_mellinMeasurePi_mellinLinShift`,
  `MeasureTheory.isMellinBandLimitedPi_mellinLinShift`,
  `MeasureTheory.isMellinBandLimitedPi_mellinLinShift_div_pi`,
  `MeasureTheory.inner_mellinLinShift`, `MeasureTheory.xWeightedNormPi_mellinLinShift`
- `MeasureTheory.Lp.hasSum_sampling_norm_sq`,
  `MeasureTheory.IsMellinBandLimitedPi.hasSum_sampling_norm_sq`,
  `MeasureTheory.Lp.hasSum_mellinBandLimitedRep_sampling`,
  `MeasureTheory.IsMellinBandLimitedPi.hasSum_sampling`,
  `MeasureTheory.IsMellinBandLimitedPi.norm_sub_sampling_sum_nat_le`,
  `MeasureTheory.IsMellinBandLimitedPi.norm_sub_sampling_sum_le`,
  `MeasureTheory.IsMellinBandLimitedPi.hasSum_sampling_nyquist`,
  `MeasureTheory.IsMellinBandLimitedPi.hasSum_sampling_norm_sq_nyquist`,
  `MeasureTheory.IsMellinBandLimitedPi.norm_sub_sampling_sum_nyquist_nat_le`,
  `MeasureTheory.IsMellinBandLimitedPi.hasSum_sampling_oversampled`,
  `MeasureTheory.IsMellinBandLimitedPi.hasSum_sampling_norm_sq_oversampled`
- `MeasureTheory.exists_nontrivial_mellin_sampling_witness`,
  `MeasureTheory.not_isMellinBandLimitedPi_mellinLinShift_strict`

All results in this module hold under the standard Lean axioms.
-/

public section
noncomputable section

open Filter Set Real Complex MeasureTheory
open scoped Topology ENNReal InnerProductSpace ComplexConjugate

namespace MeasureTheory

/-! ### Normalized sinc Parseval identities and tail bounds -/

section SincTails

private lemma summable_and_tsum_inv_sq_add_le {A : ℝ} (hA : 1 ≤ A) :
    Summable (fun j : ℕ ↦ 1 / (A + (j : ℝ)) ^ 2) ∧
      ∑' j : ℕ, 1 / (A + (j : ℝ)) ^ 2 ≤ 2 / A := by
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have htele : ∀ j : ℕ, 1 / (A + (j : ℝ) + 1) ^ 2 ≤
      1 / (A + (j : ℝ)) - 1 / (A + (j : ℝ) + 1) := fun j ↦ by
    have h1 : 0 < A + (j : ℝ) := by positivity
    have h2 : 0 < A + (j : ℝ) + 1 := by positivity
    rw [show 1 / (A + (j : ℝ)) - 1 / (A + (j : ℝ) + 1) =
      1 / ((A + (j : ℝ)) * (A + (j : ℝ) + 1)) by field_simp [h1.ne', h2.ne']; ring]
    exact one_div_le_one_div_of_le (mul_pos h1 h2) (by nlinarith)
  have hsum_le : ∀ N : ℕ, ∑ j ∈ Finset.range N, 1 / (A + (j : ℝ) + 1) ^ 2 ≤ 1 / A := fun N ↦ by
    have h := Finset.sum_range_sub' (fun k : ℕ ↦ 1 / (A + (k : ℝ))) N
    calc ∑ j ∈ Finset.range N, 1 / (A + (j : ℝ) + 1) ^ 2
        ≤ ∑ j ∈ Finset.range N, (1 / (A + (j : ℝ)) - 1 / (A + (j : ℝ) + 1)) :=
          Finset.sum_le_sum fun j _ ↦ htele j
      _ = 1 / A - 1 / (A + (N : ℝ)) := by simpa [Nat.cast_add, add_assoc] using h
      _ ≤ 1 / A := sub_le_self _ (by positivity)
  have hsumm1 : Summable (fun j : ℕ ↦ 1 / (A + (j : ℝ) + 1) ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ by positivity) hsum_le
  have hsumm : Summable (fun j : ℕ ↦ 1 / (A + (j : ℝ)) ^ 2) :=
    (summable_nat_add_iff 1).1 <| by simpa [Nat.cast_add, add_assoc] using hsumm1
  refine ⟨hsumm, ?_⟩
  rw [hsumm.tsum_eq_zero_add, Nat.cast_zero, add_zero,
    show (∑' j : ℕ, 1 / (A + ((j + 1 : ℕ) : ℝ)) ^ 2) =
      ∑' j : ℕ, 1 / (A + (j : ℝ) + 1) ^ 2 from
      tsum_congr fun j ↦ by simp [Nat.cast_add, add_assoc],
    show 2 / A = 1 / A + 1 / A by ring]
  exact add_le_add (one_div_le_one_div_of_le hApos (by nlinarith))
    (hsumm1.tsum_le_of_sum_range_le hsum_le)

private lemma integral_cexp_two_pi_mul_Ioc (v : ℝ) :
    ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      Complex.exp (2 * Real.pi * Complex.I * (v : ℂ) * (x : ℂ)) =
      (Real.sinc (Real.pi * v) : ℂ) := by
  by_cases hv : v = 0
  · subst hv; norm_num [Real.sinc_zero]
  · have hcoeff : 2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, hv]
    have hderiv : ∀ x ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ),
        HasDerivAt
          (fun y : ℝ ↦
            Complex.exp (2 * Real.pi * Complex.I * (v : ℂ) * (y : ℂ)) /
              (2 * Real.pi * Complex.I * (v : ℂ)))
          (Complex.exp (2 * Real.pi * Complex.I * (v : ℂ) * (x : ℂ))) x := fun x _ ↦ by
      have hlin : HasDerivAt
          (fun y : ℝ ↦ 2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (y : ℂ))
          (2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul
          (2 * (Real.pi : ℂ) * Complex.I * (v : ℂ))
      simpa [Function.comp_def, mul_div_cancel_right₀ _ hcoeff] using
        ((Complex.hasDerivAt_exp _).comp x hlin).div_const
          (2 * (Real.pi : ℂ) * Complex.I * (v : ℂ))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Complex.continuous_exp.comp (by fun_prop)).intervalIntegrable _ _)]
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * ((1 / 2 : ℝ) : ℂ) =
        ((Real.pi * v : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : 2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * ((-1 / 2 : ℝ) : ℂ) =
        (-(Real.pi * v : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [← sub_div, h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.cos_neg, Complex.sin_neg]
    rw [show (Complex.cos ((Real.pi * v : ℝ) : ℂ) +
          Complex.sin ((Real.pi * v : ℝ) : ℂ) * Complex.I) -
          (Complex.cos ((Real.pi * v : ℝ) : ℂ) +
            -Complex.sin ((Real.pi * v : ℝ) : ℂ) * Complex.I) =
        2 * Complex.I * Complex.sin ((Real.pi * v : ℝ) : ℂ) by ring,
      Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hv)]
    push_cast; field_simp [Complex.I_ne_zero, Real.pi_ne_zero, hv]

/-- **1D Parseval identity for shifted normalized sinc**: for every `u : ℝ`,
`∑_{m ∈ ℤ} sinc(π (u - m))^2 = 1`. -/
theorem hasSum_sq_sinc_pi_sub (u : ℝ) :
    HasSum (fun m : ℤ ↦ Real.sinc (Real.pi * (u - m)) ^ 2) 1 := by
  let φ : ℝ → ℂ := fun x ↦ Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (x : ℂ))
  have hhab : (-1 / 2 : ℝ) < (1 / 2 : ℝ) := by norm_num
  have hL2 : MemLp φ 2 (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ))) := by
    have _ : IsFiniteMeasure (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ))) :=
      isFiniteMeasure_restrict.2 (by simp [Real.volume_Ioc])
    refine MemLp.of_bound
      (by fun_prop : Continuous φ).aestronglyMeasurable 1 (.of_forall fun x ↦ ?_)
    dsimp [φ]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) * (x : ℂ) =
      ((2 * Real.pi * u * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hparseval := hasSum_sq_fourierCoeffOn hhab hL2
  have hrhs : ((1 / 2 - (-1 / 2 : ℝ))⁻¹ • ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖φ x‖ ^ 2) = 1 := by
    have hnorm : ∀ x : ℝ, ‖φ x‖ ^ 2 = 1 := fun x ↦ by
      dsimp [φ]
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) * (x : ℂ) =
        ((2 * Real.pi * u * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_pow]
    simp_rw [hnorm]; norm_num
  have hcoeff : ∀ m : ℤ, ‖fourierCoeffOn hhab φ m‖ ^ 2 = Real.sinc (Real.pi * (u - m)) ^ 2 :=
    fun m ↦ by
      rw [fourierCoeffOn_eq_integral]
      have hsub : (1 / 2 - (-1 / 2 : ℝ)) = 1 := by norm_num
      have harg : (fun x : ℝ ↦
          fourier (T := 1 / 2 - (-1 / 2 : ℝ)) (-m) (x : AddCircle (1 / 2 - (-1 / 2 : ℝ))) •
            φ x) =
          fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ((u - m : ℝ) : ℂ) * (x : ℂ)) :=
        funext fun x ↦ by
          rw [smul_eq_mul, fourier_coe_apply, hsub, ← Complex.exp_add]
          congr 1; push_cast; ring
      rw [harg, hsub, one_div_one, one_smul, integral_cexp_two_pi_mul_Ioc, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
  rw [hrhs] at hparseval
  exact hparseval.congr_fun fun m ↦ (hcoeff m).symm

/-- **Multidimensional Parseval identity for shifted normalized sinc**: for every `n : ℕ` and
`u : Fin n → ℝ`, `∑_{k ∈ ℤⁿ} mellinSincPi (u - k)^2 = 1`. -/
theorem hasSum_sq_mellinSincPi_sub {n : ℕ} (u : Fin n → ℝ) :
    HasSum (fun k : Fin n → ℤ ↦ mellinSincPi (fun i ↦ u i - k i) ^ 2) 1 := by
  induction n with
  | zero =>
    rw [show (fun k : Fin 0 → ℤ ↦ mellinSincPi (fun i ↦ u i - k i) ^ 2) = fun _ ↦ 1 from
      funext fun _ ↦ by simp [mellinSincPi_apply]]
    simp
  | succ n ih =>
    have hhead := hasSum_sq_sinc_pi_sub (u 0)
    have htail := ih (fun i ↦ u i.succ)
    have hprod := hhead.mul htail (hhead.summable.mul_of_nonneg htail.summable
      (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _))
    rw [mul_one] at hprod
    refine (Fin.consEquiv (fun _ ↦ ℤ)).hasSum_iff.1 (hprod.congr_fun fun ⟨m, k'⟩ ↦ ?_)
    simp [Fin.consEquiv, mellinSincPi_apply, Fin.prod_univ_succ, mul_pow]

private lemma sinc_pi_sub_sq_le_of_le {u : ℝ} {m : ℤ} {B : ℝ} (hpos : 0 < B)
    (hm : B ≤ |u - (m : ℝ)|) :
    Real.sinc (Real.pi * (u - m)) ^ 2 ≤ 1 / (Real.pi ^ 2 * B ^ 2) := by
  have hpi : 0 < Real.pi * |u - (m : ℝ)| := mul_pos Real.pi_pos (lt_of_lt_of_le hpos hm)
  have hne : Real.pi * (u - m) ≠ 0 := fun hz ↦ by
    have h := congrArg abs hz
    rw [abs_mul, abs_of_pos Real.pi_pos, abs_zero] at h
    exact hpi.ne' h
  rw [Real.sinc_of_ne_zero hne, div_pow, ← sq_abs (Real.pi * (u - m)), abs_mul,
    abs_of_pos Real.pi_pos, mul_pow]
  refine div_le_div₀ (by positivity) (Real.sin_sq_le_one _)
    (mul_pos (pow_pos Real.pi_pos 2) (pow_pos hpos 2)) (by gcongr)

private lemma summable_sinc_pi_sub_if (u : ℝ) (P : ℤ → Prop) [DecidablePred P] :
    Summable (fun m : ℤ ↦ if P m then Real.sinc (Real.pi * (u - m)) ^ 2 else 0) :=
  (hasSum_sq_sinc_pi_sub u).summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
    (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])

private lemma tsum_sinc_pi_sub_shift_le (u : ℝ) (a : ℤ) {A : ℝ} (hA : 1 ≤ A)
    (ha : A ≤ (a : ℝ) - u) :
    ∑' j : ℕ, Real.sinc (Real.pi * (u - ((a + j : ℤ) : ℝ))) ^ 2 ≤ 2 / (Real.pi ^ 2 * A) := by
  obtain ⟨hsummA, htsumA⟩ := summable_and_tsum_inv_sq_add_le hA
  have hApos : 0 < A := by positivity
  have hsumm : Summable (fun j : ℕ ↦ Real.sinc (Real.pi * (u - ((a + j : ℤ) : ℝ))) ^ 2) :=
    (hasSum_sq_sinc_pi_sub u).summable.comp_injective fun _ _ h ↦ by omega
  have hbd : ∀ j : ℕ, Real.sinc (Real.pi * (u - ((a + j : ℤ) : ℝ))) ^ 2 ≤
      Real.pi ^ (-2 : ℤ) * (1 / (A + j) ^ 2) := fun j ↦ by
    have hAj : A + (j : ℝ) ≤ |u - ((a + j : ℤ) : ℝ)| :=
      (show A + (j : ℝ) ≤ ((a + j : ℤ) : ℝ) - u by push_cast; linarith).trans
        (by rw [abs_sub_comm]; exact le_abs_self _)
    refine (sinc_pi_sub_sq_le_of_le (by positivity) hAj).trans_eq ?_
    rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, one_div, one_div, mul_inv]
  have hinv_piA : Real.pi ^ (-2 : ℤ) * (2 / A) = 2 / (Real.pi ^ 2 * A) := by
    rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
    field_simp [Real.pi_ne_zero, hApos.ne']
  exact (hsumm.tsum_le_tsum hbd (hsummA.mul_left _)).trans
    (tsum_mul_left.trans_le ((mul_le_mul_of_nonneg_left htsumA (by positivity)).trans_eq hinv_piA))

private lemma tsum_sinc_pi_tail_nat_split (u : ℝ) (K : ℕ) :
    ∑' m : ℤ, (if (K : ℝ) < |(m : ℝ)| then Real.sinc (Real.pi * (u - m)) ^ 2 else 0) ≤
      (∑' j : ℕ, Real.sinc (Real.pi * (u - (((K : ℤ) + 1 + j : ℤ) : ℝ))) ^ 2) +
        ∑' j : ℕ, Real.sinc (Real.pi * ((-u) - (((K : ℤ) + 1 + j : ℤ) : ℝ))) ^ 2 := by
  let f : ℤ → ℝ := fun m ↦ if (K : ℝ) < |(m : ℝ)| then Real.sinc (Real.pi * (u - m)) ^ 2 else 0
  let fPos : ℤ → ℝ := fun m ↦ if (K : ℝ) < (m : ℝ) then Real.sinc (Real.pi * (u - m)) ^ 2 else 0
  let fNeg : ℤ → ℝ := fun m ↦ if (m : ℝ) < -(K : ℝ) then Real.sinc (Real.pi * (u - m)) ^ 2 else 0
  have hsumm_f := summable_sinc_pi_sub_if u fun m ↦ (K : ℝ) < |(m : ℝ)|
  have hsumm_pos := summable_sinc_pi_sub_if u fun m ↦ (K : ℝ) < (m : ℝ)
  have hsumm_neg := summable_sinc_pi_sub_if u fun m ↦ (m : ℝ) < -(K : ℝ)
  have hle_add : ∀ m : ℤ, f m ≤ fPos m + fNeg m := fun m ↦ by
    dsimp [f, fPos, fNeg]; split_ifs <;> try positivity
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_right le_rfl
    · exact le_add_of_nonneg_left le_rfl
    · exfalso; rcases abs_cases (m : ℝ) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  have hpos_inj : Function.Injective (fun j : ℕ ↦ ((K : ℤ) + 1 + j : ℤ)) :=
    fun _ _ h ↦ Nat.cast_inj.1 (add_left_cancel h)
  have hneg_inj : Function.Injective (fun j : ℕ ↦ (-((K : ℤ) + 1 + j) : ℤ)) :=
    fun _ _ h ↦ Nat.cast_inj.1 (add_left_cancel (neg_inj.1 h))
  have hpos_eq : ∑' m : ℤ, fPos m =
      ∑' j : ℕ, Real.sinc (Real.pi * (u - (((K : ℤ) + 1 + j : ℤ) : ℝ))) ^ 2 := by
    rw [← hpos_inj.tsum_eq fun m hm ↦ by
      by_cases hgt : (K : ℝ) < (m : ℝ)
      · have hmZ : (K : ℤ) < m := by exact_mod_cast hgt
        obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m - ((K : ℤ) + 1) by omega)
        exact ⟨j, by dsimp; omega⟩
      · exact absurd (ite_eq_right_iff.mpr fun h ↦ absurd h hgt) hm]
    refine tsum_congr fun j ↦ ?_
    exact ite_eq_left_iff.2 fun h ↦ absurd (by push_cast; linarith : (K : ℝ) < _) h
  have hneg_eq : ∑' m : ℤ, fNeg m =
      ∑' j : ℕ, Real.sinc (Real.pi * ((-u) - (((K : ℤ) + 1 + j : ℤ) : ℝ))) ^ 2 := by
    rw [← hneg_inj.tsum_eq fun m hm ↦ by
      by_cases hlt : (m : ℝ) < -(K : ℝ)
      · have hmZ : m < -(K : ℤ) := by exact_mod_cast hlt
        obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m - ((K : ℤ) + 1) by omega)
        exact ⟨j, by dsimp; omega⟩
      · exact absurd (ite_eq_right_iff.mpr fun h ↦ absurd h hlt) hm]
    refine tsum_congr fun j ↦ ?_
    have hmlt : ((-((K : ℤ) + 1 + j) : ℤ) : ℝ) < -(K : ℝ) := by push_cast; linarith
    dsimp [fNeg]
    rw [ite_eq_left_iff.2 fun h ↦ absurd hmlt h,
      show Real.pi * (u - ((-((K : ℤ) + 1 + j) : ℤ) : ℝ)) =
        -(Real.pi * ((-u) - (((K : ℤ) + 1 + j : ℤ) : ℝ))) by push_cast; ring, Real.sinc_neg]
  exact ((hsumm_f.tsum_le_tsum hle_add (hsumm_pos.add hsumm_neg)).trans_eq
    (hsumm_pos.tsum_add hsumm_neg)).trans_eq (congrArg₂ (· + ·) hpos_eq hneg_eq)

/-- **1D sinc tail bound (integer box)**: for `|u| ≤ B` and `B ≤ (K : ℝ)`,
`∑_{|m| > K} sinc(π (u - m))^2 ≤ 4 / (π^2 * (K + 1 - B))`. -/
theorem tsum_sq_sinc_pi_sub_tail_nat_le {u B : ℝ} {K : ℕ} (hu : |u| ≤ B) (hBK : B ≤ (K : ℝ)) :
    ∑' m : ℤ, (if (K : ℝ) < |(m : ℝ)| then Real.sinc (Real.pi * (u - m)) ^ 2 else 0) ≤
      4 / (Real.pi ^ 2 * ((K : ℝ) + 1 - B)) := by
  let A : ℝ := (K : ℝ) + 1 - B
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have hpos := tsum_sinc_pi_sub_shift_le u ((K : ℤ) + 1) hA
    (by push_cast; linarith [(abs_le.1 hu).2])
  have hneg := tsum_sinc_pi_sub_shift_le (-u) ((K : ℤ) + 1) hA
    (by push_cast; linarith [(abs_le.1 hu).1])
  exact (tsum_sinc_pi_tail_nat_split u K).trans ((add_le_add hpos hneg).trans_eq (by ring))

private lemma tsum_sq_sinc_pi_sub_tail_le_of_nonneg {u M : ℝ} (hu : 0 ≤ u) (huM : u < M) :
    ∑' m : ℤ, (if M < |(m : ℝ)| then Real.sinc (Real.pi * (u - m)) ^ 2 else 0) ≤
      4 / (Real.pi ^ 2 * (M - u)) := by
  let K : ℕ := Nat.floor M
  have hK_le_M : (K : ℝ) ≤ M := Nat.floor_le (hu.trans huM.le)
  have hK_lt : M < (K : ℝ) + 1 := Nat.lt_floor_add_one M
  have hsumm_all := (hasSum_sq_sinc_pi_sub u).summable
  have hsummM := summable_sinc_pi_sub_if u fun m ↦ M < |(m : ℝ)|
  have hsummK := summable_sinc_pi_sub_if u fun m ↦ (K : ℝ) < |(m : ℝ)|
  have hle_K : ∑' m : ℤ, (if M < |(m : ℝ)| then Real.sinc (Real.pi * (u - m)) ^ 2 else 0) ≤
      ∑' m : ℤ, (if (K : ℝ) < |(m : ℝ)| then Real.sinc (Real.pi * (u - m)) ^ 2 else 0) :=
    hsummM.tsum_le_tsum (fun m ↦ by
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (lt_of_le_of_lt hK_le_M h1) h2
      · positivity
      · exact le_rfl) hsummK
  by_cases huK : u ≤ (K : ℝ)
  · refine hle_K.trans
      ((tsum_sq_sinc_pi_sub_tail_nat_le (B := u) (abs_of_nonneg hu).le huK).trans ?_)
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos (pow_pos Real.pi_pos 2) (sub_pos.2 huM))
      (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg Real.pi_pos.le 2))
  · push Not at huK
    let s : ℝ := (K : ℝ) + 1 - u
    have hs_pos : 0 < s := by dsimp [s]; linarith
    have hs_lt_one : s < 1 := by dsimp [s]; linarith
    suffices h : ∑' m : ℤ,
        (if M < |(m : ℝ)| then Real.sinc (Real.pi * (u - m)) ^ 2 else 0) ≤
        4 / (Real.pi ^ 2 * s) from
      h.trans (div_le_div_of_nonneg_left (by norm_num)
        (mul_pos (pow_pos Real.pi_pos 2) (sub_pos.2 huM))
        (mul_le_mul_of_nonneg_left (by dsimp [s]; linarith) (pow_nonneg Real.pi_pos.le 2)))
    by_cases hs_small : s ≤ 4 / Real.pi ^ 2
    · have hle_one : ∑' m : ℤ,
          (if M < |(m : ℝ)| then Real.sinc (Real.pi * (u - m)) ^ 2 else 0) ≤ 1 :=
        (hsummM.tsum_le_tsum (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
          hsumm_all).trans_eq (hasSum_sq_sinc_pi_sub u).tsum_eq
      refine hle_one.trans ((le_div_iff₀ (mul_pos (pow_pos Real.pi_pos 2) hs_pos)).2 ?_)
      rw [one_mul, ← le_div_iff₀' (pow_pos Real.pi_pos 2)]; exact hs_small
    · push Not at hs_small
      have hpi2 : Real.pi ^ 2 < 12 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
      have hs_third : 1 / 3 < s := by
        have h1 : 1 / 3 < 4 / Real.pi ^ 2 := by
          rw [div_lt_div_iff₀ (by norm_num) (pow_pos Real.pi_pos 2)]; linarith
        linarith
      have hsumm_shift :
          Summable (fun j : ℕ ↦ Real.sinc (Real.pi * (u - (((K : ℤ) + 1 + j : ℤ) : ℝ))) ^ 2) :=
        hsumm_all.comp_injective fun _ _ h ↦ by omega
      have hpos_split :
          (∑' j : ℕ, Real.sinc (Real.pi * (u - (((K : ℤ) + 1 + j : ℤ) : ℝ))) ^ 2) ≤
            1 / (Real.pi ^ 2 * s ^ 2) + 2 / (Real.pi ^ 2 * (s + 1)) := by
        rw [hsumm_shift.tsum_eq_zero_add]
        have h0 : Real.sinc (Real.pi * (u - (((K : ℤ) + 1 + (0 : ℕ) : ℤ) : ℝ))) ^ 2 ≤
            1 / (Real.pi ^ 2 * s ^ 2) :=
          sinc_pi_sub_sq_le_of_le hs_pos <| by
            rw [abs_sub_comm, abs_of_pos (by push_cast; linarith)]
            push_cast; dsimp [s]; ring_nf; exact le_rfl
        have htail :
            (∑' j : ℕ, Real.sinc (Real.pi * (u - (((K : ℤ) + 1 + (j + 1 : ℕ) : ℤ) : ℝ))) ^ 2) ≤
              2 / (Real.pi ^ 2 * (s + 1)) := by
          rw [show (fun j : ℕ ↦
              Real.sinc (Real.pi * (u - (((K : ℤ) + 1 + (j + 1 : ℕ) : ℤ) : ℝ))) ^ 2) =
              fun j : ℕ ↦ Real.sinc (Real.pi * (u - (((K : ℤ) + 2 + j : ℤ) : ℝ))) ^ 2 from
              funext fun j ↦ by congr 3; push_cast; ring]
          exact tsum_sinc_pi_sub_shift_le u ((K : ℤ) + 2) (by linarith)
            (by push_cast; dsimp [s]; linarith)
        exact add_le_add h0 htail
      have hneg_bd :
          (∑' j : ℕ, Real.sinc (Real.pi * ((-u) - (((K : ℤ) + 1 + j : ℤ) : ℝ))) ^ 2) ≤
            2 / (Real.pi ^ 2 * (2 - s)) :=
        tsum_sinc_pi_sub_shift_le (-u) ((K : ℤ) + 1) (by linarith)
          (by push_cast; dsimp [s]; linarith [show (0 : ℝ) ≤ (K : ℝ) by positivity])
      have hcomb : 1 / (Real.pi ^ 2 * s ^ 2) + 2 / (Real.pi ^ 2 * (s + 1)) +
          2 / (Real.pi ^ 2 * (2 - s)) ≤ 4 / (Real.pi ^ 2 * s) := by
        have hpi2_pos : 0 < Real.pi ^ 2 := pow_pos Real.pi_pos 2
        have h2s : 0 < 2 - s := by linarith
        rw [← sub_nonneg, show 4 / (Real.pi ^ 2 * s) - (1 / (Real.pi ^ 2 * s ^ 2) +
            2 / (Real.pi ^ 2 * (s + 1)) + 2 / (Real.pi ^ 2 * (2 - s))) =
            (1 - s) * (4 * s ^ 2 + 5 * s - 2) / (Real.pi ^ 2 * s ^ 2 * (s + 1) * (2 - s)) by
          field_simp [hpi2_pos.ne', hs_pos.ne', (show s + 1 ≠ 0 by linarith), h2s.ne']; ring]
        exact div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by positivity)
      exact hle_K.trans ((tsum_sinc_pi_tail_nat_split u K).trans
        ((add_le_add hpos_split hneg_bd).trans hcomb))

/-- **1D sinc tail bound (real threshold)**: for `|u| ≤ B` and `B < M`,
`∑_{|m| > M} sinc(π (u - m))^2 ≤ 4 / (π^2 * (M - B))`. -/
theorem tsum_sq_sinc_pi_sub_tail_le {u B M : ℝ} (hu : |u| ≤ B) (hM : B < M) :
    ∑' m : ℤ, (if M < |(m : ℝ)| then Real.sinc (Real.pi * (u - m)) ^ 2 else 0) ≤
      4 / (Real.pi ^ 2 * (M - B)) := by
  have hle_abs : ∑' m : ℤ, (if M < |(m : ℝ)| then Real.sinc (Real.pi * (u - m)) ^ 2 else 0) ≤
      4 / (Real.pi ^ 2 * (M - |u|)) := by
    rcases le_total 0 u with hu_nn | hu_np
    · simpa [abs_of_nonneg hu_nn] using
        tsum_sq_sinc_pi_sub_tail_le_of_nonneg hu_nn ((abs_of_nonneg hu_nn ▸ hu).trans_lt hM)
    · have heq : (∑' m : ℤ, (if M < |(m : ℝ)| then Real.sinc (Real.pi * (u - m)) ^ 2 else 0)) =
          ∑' m : ℤ, (if M < |(m : ℝ)| then Real.sinc (Real.pi * (-u - m)) ^ 2 else 0) := by
        rw [← (Equiv.neg ℤ).tsum_eq]
        refine tsum_congr fun m ↦ ?_
        simp only [Equiv.neg_apply, Int.cast_neg, abs_neg]
        rw [show Real.pi * (u - -(m : ℝ)) = -(Real.pi * (-u - m)) by ring, Real.sinc_neg]
      rw [heq, abs_of_nonpos hu_np]
      exact tsum_sq_sinc_pi_sub_tail_le_of_nonneg (neg_nonneg.2 hu_np)
        ((abs_of_nonpos hu_np ▸ hu).trans_lt hM)
  exact hle_abs.trans (div_le_div_of_nonneg_left (by norm_num)
    (mul_pos (pow_pos Real.pi_pos 2) (sub_pos.2 hM))
    (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg Real.pi_pos.le 2)))

private lemma tsum_sq_mellinSincPi_coord_tail {n : ℕ} (u : Fin n → ℝ) (M : ℝ) (i : Fin n) :
    (∑' k : Fin n → ℤ,
      if M < |(k i : ℝ)| then mellinSincPi (fun j ↦ u j - k j) ^ 2 else 0) =
    ∑' m : ℤ, (if M < |(m : ℝ)| then Real.sinc (Real.pi * (u i - m)) ^ 2 else 0) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    let e : ℤ × (Fin m → ℤ) ≃ (Fin (m + 1) → ℤ) :=
      Fin.insertNthEquiv (fun _ : Fin (m + 1) ↦ ℤ) i
    have hsum_sub : HasSum
        (fun k' : Fin m → ℤ ↦ mellinSincPi (fun j ↦ u (i.succAbove j) - k' j) ^ 2) 1 :=
      hasSum_sq_mellinSincPi_sub (fun j ↦ u (i.succAbove j))
    have hsumm_all : Summable (fun z : ℤ ↦ Real.sinc (Real.pi * (u i - z)) ^ 2) :=
      (hasSum_sq_sinc_pi_sub (u i)).summable
    have hsummM : Summable
        (fun z : ℤ ↦ if M < |(z : ℝ)| then Real.sinc (Real.pi * (u i - z)) ^ 2 else 0) :=
      hsumm_all.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
    have hprod_sum : HasSum (fun p : ℤ × (Fin m → ℤ) ↦
        (if M < |(p.1 : ℝ)| then Real.sinc (Real.pi * (u i - p.1)) ^ 2 else 0) *
          mellinSincPi (fun j ↦ u (i.succAbove j) - p.2 j) ^ 2)
        ((∑' z : ℤ, if M < |(z : ℝ)| then Real.sinc (Real.pi * (u i - z)) ^ 2 else 0) * 1) :=
      hsummM.hasSum.mul hsum_sub (hsummM.mul_of_nonneg hsum_sub.summable
        (fun _ ↦ by dsimp only; split_ifs <;> positivity) (fun _ ↦ sq_nonneg _))
    rw [mul_one] at hprod_sum
    have hcongr : ∀ p : ℤ × (Fin m → ℤ),
        (if M < |(e p i : ℝ)| then mellinSincPi (fun j ↦ u j - e p j) ^ 2 else 0) =
          (if M < |(p.1 : ℝ)| then Real.sinc (Real.pi * (u i - p.1)) ^ 2 else 0) *
            mellinSincPi (fun j ↦ u (i.succAbove j) - p.2 j) ^ 2 := fun p ↦ by
      have hei : e p i = p.1 := by
        dsimp only [e]
        rw [Fin.insertNthEquiv_apply]
        exact Fin.insertNth_apply_same (α := fun _ ↦ ℤ) i p.1 p.2
      have hesucc : ∀ r : Fin m, e p (i.succAbove r) = p.2 r := fun r ↦ by
        dsimp only [e]
        rw [Fin.insertNthEquiv_apply]
        exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℤ) i p.1 p.2 r
      have hprod : mellinSincPi (fun j ↦ u j - e p j) ^ 2 =
          Real.sinc (Real.pi * (u i - p.1)) ^ 2 *
            mellinSincPi (fun j ↦ u (i.succAbove j) - p.2 j) ^ 2 := by
        rw [mellinSincPi_apply, mellinSincPi_apply, Fin.prod_univ_succAbove _ i, mul_pow, hei]
        simp_rw [hesucc]
      rw [hei]
      split_ifs <;> simp [hprod]
    rw [← e.tsum_eq]
    exact (hprod_sum.congr_fun hcongr).tsum_eq

private lemma tsum_sq_mellinSincPi_sub_tail_aux {n : ℕ} (u : Fin n → ℝ) (M : ℝ) :
    (∑' k : Fin n → ℤ,
      if ∃ i : Fin n, M < |(k i : ℝ)| then mellinSincPi (fun i ↦ u i - k i) ^ 2 else 0) ≤
    ∑ i : Fin n,
      ∑' m : ℤ, (if M < |(m : ℝ)| then Real.sinc (Real.pi * (u i - m)) ^ 2 else 0) := by
  have hsumm_all : Summable (fun k : Fin n → ℤ ↦ mellinSincPi (fun i ↦ u i - k i) ^ 2) :=
    (hasSum_sq_mellinSincPi_sub u).summable
  have hsumm_ex : Summable
      (fun k : Fin n → ℤ ↦
        if ∃ i : Fin n, M < |(k i : ℝ)| then mellinSincPi (fun i ↦ u i - k i) ^ 2 else 0) :=
    hsumm_all.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
  have hsumm_i : ∀ i : Fin n, Summable
      (fun k : Fin n → ℤ ↦
        if M < |(k i : ℝ)| then mellinSincPi (fun j ↦ u j - k j) ^ 2 else 0) := fun i ↦
    hsumm_all.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
  have hpt : ∀ k : Fin n → ℤ,
      (if ∃ i : Fin n, M < |(k i : ℝ)| then mellinSincPi (fun i ↦ u i - k i) ^ 2 else 0) ≤
      ∑ i : Fin n, (if M < |(k i : ℝ)| then mellinSincPi (fun j ↦ u j - k j) ^ 2 else 0) :=
    fun k ↦ by
      by_cases hex : ∃ i : Fin n, M < |(k i : ℝ)|
      · obtain ⟨i₀, hi₀⟩ := hex
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨i₀, hi₀⟩ h)]
        calc mellinSincPi (fun j ↦ u j - k j) ^ 2
            = if M < |(k i₀ : ℝ)| then mellinSincPi (fun j ↦ u j - k j) ^ 2 else 0 :=
              (ite_eq_left_iff.mpr (fun h ↦ absurd hi₀ h)).symm
          _ ≤ ∑ i : Fin n,
                (if M < |(k i : ℝ)| then mellinSincPi (fun j ↦ u j - k j) ^ 2 else 0) :=
              Finset.single_le_sum (f := fun i : Fin n ↦
                if M < |(k i : ℝ)| then mellinSincPi (fun j ↦ u j - k j) ^ 2 else 0)
                (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ i₀)
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hex)]
        exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  calc ∑' k : Fin n → ℤ,
        (if ∃ i : Fin n, M < |(k i : ℝ)| then mellinSincPi (fun i ↦ u i - k i) ^ 2 else 0)
      ≤ ∑' k : Fin n → ℤ, ∑ i : Fin n,
          (if M < |(k i : ℝ)| then mellinSincPi (fun j ↦ u j - k j) ^ 2 else 0) :=
        hsumm_ex.tsum_le_tsum hpt (summable_sum fun i _ ↦ hsumm_i i)
    _ = ∑ i : Fin n, ∑' k : Fin n → ℤ,
          (if M < |(k i : ℝ)| then mellinSincPi (fun j ↦ u j - k j) ^ 2 else 0) :=
        (hasSum_sum (s := Finset.univ) fun i _ ↦ (hsumm_i i).hasSum).tsum_eq
    _ = ∑ i : Fin n, ∑' m : ℤ,
          (if M < |(m : ℝ)| then Real.sinc (Real.pi * (u i - m)) ^ 2 else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ tsum_sq_mellinSincPi_coord_tail u M i

/-- **Multidimensional sinc tail bound (integer box)**: for `∀ i, |u i| ≤ B` and `B ≤ (K : ℝ)`,
`∑_{∃ i, K < |k i|} mellinSincPi (u - k)^2 ≤ 4 * n / (π^2 * (K + 1 - B))`. -/
theorem tsum_sq_mellinSincPi_sub_tail_nat_le {n : ℕ} {u : Fin n → ℝ} {B : ℝ} {K : ℕ}
    (hu : ∀ i : Fin n, |u i| ≤ B) (hBK : B ≤ (K : ℝ)) :
    (∑' k : Fin n → ℤ,
      if ∃ i : Fin n, (K : ℝ) < |(k i : ℝ)| then
        mellinSincPi (fun i ↦ u i - k i) ^ 2
      else 0) ≤
    4 * (n : ℝ) / (Real.pi ^ 2 * ((K : ℝ) + 1 - B)) := by
  refine (tsum_sq_mellinSincPi_sub_tail_aux u (K : ℝ)).trans ?_
  calc ∑ i : Fin n,
        ∑' m : ℤ, (if (K : ℝ) < |(m : ℝ)| then Real.sinc (Real.pi * (u i - m)) ^ 2 else 0)
      ≤ ∑ _i : Fin n, 4 / (Real.pi ^ 2 * ((K : ℝ) + 1 - B)) :=
        Finset.sum_le_sum fun i _ ↦ tsum_sq_sinc_pi_sub_tail_nat_le (hu i) hBK
    _ = 4 * (n : ℝ) / (Real.pi ^ 2 * ((K : ℝ) + 1 - B)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Multidimensional sinc tail bound (real threshold)**: for `∀ i, |u i| ≤ B` and `B < M`,
`∑_{∃ i, M < |k i|} mellinSincPi (u - k)^2 ≤ 4 * n / (π^2 * (M - B))`. -/
theorem tsum_sq_mellinSincPi_sub_tail_le {n : ℕ} {u : Fin n → ℝ} {B M : ℝ}
    (hu : ∀ i : Fin n, |u i| ≤ B) (hM : B < M) :
    (∑' k : Fin n → ℤ,
      if ∃ i : Fin n, M < |(k i : ℝ)| then mellinSincPi (fun i ↦ u i - k i) ^ 2 else 0) ≤
    4 * (n : ℝ) / (Real.pi ^ 2 * (M - B)) := by
  refine (tsum_sq_mellinSincPi_sub_tail_aux u M).trans ?_
  calc ∑ i : Fin n,
        ∑' m : ℤ, (if M < |(m : ℝ)| then Real.sinc (Real.pi * (u i - m)) ^ 2 else 0)
      ≤ ∑ _i : Fin n, 4 / (Real.pi ^ 2 * (M - B)) :=
        Finset.sum_le_sum fun i _ ↦ tsum_sq_sinc_pi_sub_tail_le (hu i) hM
    _ = 4 * (n : ℝ) / (Real.pi ^ 2 * (M - B)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end SincTails

/-! ### Mellin band-limited membership and orthogonality of shifted `lin` kernels -/

section ShiftedLinKernels

private def expGridPt {n : ℕ} (T : ℝ) (k : Fin n → ℤ) : mellinPosOrthant n :=
  ⟨fun i ↦ Real.exp ((k i : ℝ) / T), mem_mellinPosOrthant.2 fun _ ↦ Real.exp_pos _⟩

private lemma prod_expGridPt_neg {n : ℕ} (c : Fin n → ℝ) (T : ℝ) (k : Fin n → ℤ) :
    (∏ i : Fin n, ((expGridPt T k : Fin n → ℝ) i) ^ (-c i)) =
      Real.exp (-∑ i : Fin n, c i * (k i : ℝ) / T) := by
  have hfac : ∀ i : Fin n, (Real.exp ((k i : ℝ) / T)) ^ (-c i) =
      Real.exp (-(c i * (k i : ℝ) / T)) := fun i ↦ by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; ring_nf
  simp only [expGridPt, hfac, ← Real.exp_sum, Finset.sum_neg_distrib]

private lemma kerFun_expGridPt_eq_mellinLinShift {n : ℕ} (c : Fin n → ℝ) {T : ℝ} (hT : 0 < T)
    (k : Fin n → ℤ) :
    let ker := RKHS.kerFun (Lp.mellinBandLimitedSubspace c (Real.pi * T)) (expGridPt T k) 1
    let α : ℝ := T ^ (-((n : ℝ))) * Real.exp (2 * ∑ i : Fin n, c i * (k i : ℝ) / T)
    ∀ x ∈ mellinPosOrthant n,
      ((α : ℂ) * Lp.mellinBandLimitedRep c (Real.pi * T) ker.1 x) =
        (mellinLinShift c T k x : ℂ) := by
  intro ker α x hx
  have hker := kernel_mellinBandLimitedSubspace c (mul_pos Real.pi_pos hT).le
    ⟨x, hx⟩ (expGridPt T k)
  rw [← RKHS.kerFun_apply] at hker
  change ker ⟨x, hx⟩ = _ at hker
  rw [mellinBandLimitedSubspace_coe_apply] at hker
  change Lp.mellinBandLimitedRep c (Real.pi * T) ker.1 x = _ at hker
  rw [hker, mellinLinShift_eq_of_mem_mellinPosOrthant c hT.ne' k hx]
  have hpiT : Real.pi * T / Real.pi = T := by field_simp [Real.pi_ne_zero]
  have hprod_y := prod_expGridPt_neg c T k
  have harg : (fun i : Fin n ↦
      Real.pi * T / Real.pi * Real.log (x i / (expGridPt T k : Fin n → ℝ) i)) =
      fun i ↦ T * Real.log (x i) - k i := funext fun i ↦ by
    dsimp only [expGridPt]
    rw [hpiT, Real.log_div (mem_mellinPosOrthant.1 hx i).ne' (Real.exp_pos _).ne', Real.log_exp]
    field_simp [hT.ne']
  rw [hprod_y, harg, hpiT]
  have hpow_α : T ^ (-(n : ℝ)) = (T ^ n)⁻¹ := by
    rw [← Real.rpow_natCast T n, Real.rpow_neg hT.le]
  have hexp_mul : Real.exp (2 * ∑ i : Fin n, c i * (k i : ℝ) / T) *
      Real.exp (-∑ i : Fin n, c i * (k i : ℝ) / T) =
      Real.exp (∑ i : Fin n, c i * (k i : ℝ) / T) := by
    rw [← Real.exp_add]; congr 1; ring
  have hTpow_c : ((T ^ n : ℝ) : ℂ) = (T : ℂ) ^ n := by push_cast; rfl
  dsimp [α]
  rw [hpow_α, ← hTpow_c, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  calc (T ^ n)⁻¹ * Real.exp (2 * ∑ i, c i * (k i : ℝ) / T) *
        (T ^ n * ((∏ i, x i ^ (-c i)) * Real.exp (-∑ i, c i * (k i : ℝ) / T) *
          mellinSincPi (fun i ↦ T * Real.log (x i) - k i)))
      = ((T ^ n)⁻¹ * T ^ n) * (∏ i, x i ^ (-c i)) *
          (Real.exp (2 * ∑ i, c i * (k i : ℝ) / T) *
            Real.exp (-∑ i, c i * (k i : ℝ) / T)) *
          mellinSincPi (fun i ↦ T * Real.log (x i) - k i) := by ring
    _ = (∏ i, x i ^ (-c i)) * Real.exp (∑ i, c i * (k i : ℝ) / T) *
          mellinSincPi (fun i ↦ T * Real.log (x i) - k i) := by
        rw [inv_mul_cancel₀ (pow_ne_zero n hT.ne'), one_mul, hexp_mul]

private lemma memLp_mellinLinShift_toLp_eq {n : ℕ} (c : Fin n → ℝ) {T : ℝ} (hT : 0 < T)
    (k : Fin n → ℤ)
    (hmem : MemLp (fun x ↦ (mellinLinShift c T k x : ℂ)) 2 (mellinMeasurePi c)) :
    let ker := RKHS.kerFun (Lp.mellinBandLimitedSubspace c (Real.pi * T)) (expGridPt T k) 1
    let α : ℝ := T ^ (-((n : ℝ))) * Real.exp (2 * ∑ i : Fin n, c i * (k i : ℝ) / T)
    hmem.toLp _ = (α : ℂ) • ker.1 := by
  intro ker α
  have hker_bl := Lp.mem_mellinBandLimitedSubspace.1 ker.2
  refine Lp.ext (hmem.coeFn_toLp.trans ?_)
  filter_upwards [Lp.coeFn_smul (α : ℂ) ker.1, hker_bl.coeFn_ae_eq_mellinBandLimitedRep,
    ae_mellinMeasurePi_iff.2 (ae_restrict_mem (measurableSet_mellinPosOrthant n))] with
    x hx1 hx2 hx3
  rw [hx1, Pi.smul_apply, smul_eq_mul, hx2, kerFun_expGridPt_eq_mellinLinShift c hT k x hx3]

/-- The shifted cardinal kernel `mellinLinShift c T k` belongs to `MemLp · 2 (mellinMeasurePi c)`
whenever `0 < T`. -/
theorem memLp_two_mellinMeasurePi_mellinLinShift {n : ℕ} (c : Fin n → ℝ) {T : ℝ} (hT : 0 < T)
    (k : Fin n → ℤ) :
    MemLp (fun x ↦ (mellinLinShift c T k x : ℂ)) 2 (mellinMeasurePi c) := by
  let ker := RKHS.kerFun (Lp.mellinBandLimitedSubspace c (Real.pi * T)) (expGridPt T k) 1
  let α : ℝ := T ^ (-((n : ℝ))) * Real.exp (2 * ∑ i : Fin n, c i * (k i : ℝ) / T)
  have hker_bl := Lp.mem_mellinBandLimitedSubspace.1 ker.2
  have hv_ae :
      (((α : ℂ) • ker.1 : Lp ℂ 2 (mellinMeasurePi c)) : (Fin n → ℝ) → ℂ) =ᵐ[mellinMeasurePi c]
      fun x ↦ (mellinLinShift c T k x : ℂ) := by
    filter_upwards [Lp.coeFn_smul (α : ℂ) ker.1, hker_bl.coeFn_ae_eq_mellinBandLimitedRep,
      ae_mellinMeasurePi_iff.2 (ae_restrict_mem (measurableSet_mellinPosOrthant n))] with
      x hx1 hx2 hx3
    rw [hx1, Pi.smul_apply, smul_eq_mul, hx2, kerFun_expGridPt_eq_mellinLinShift c hT k x hx3]
  exact (Lp.memLp ((α : ℂ) • ker.1)).ae_eq hv_ae

/-- For `0 < T`, the shifted cardinal kernel `mellinLinShift c T k` is `(π * T)`-Mellin
band-limited at weight `c`. -/
theorem isMellinBandLimitedPi_mellinLinShift {n : ℕ} (c : Fin n → ℝ) {T : ℝ} (hT : 0 < T)
    (k : Fin n → ℤ) :
    IsMellinBandLimitedPi c (Real.pi * T) (fun x ↦ (mellinLinShift c T k x : ℂ)) := by
  have hmem := memLp_two_mellinMeasurePi_mellinLinShift c hT k
  rw [isMellinBandLimitedPi_iff_lp hmem, memLp_mellinLinShift_toLp_eq c hT k hmem]
  exact (Lp.mem_mellinBandLimitedSubspace.1
    (RKHS.kerFun (Lp.mellinBandLimitedSubspace c (Real.pi * T)) (expGridPt T k) 1).2).smul _

/-- For `0 < W`, the Nyquist-rescaled kernel `mellinLinShift c (W / π) k` is `W`-Mellin
band-limited at weight `c`. -/
theorem isMellinBandLimitedPi_mellinLinShift_div_pi {n : ℕ} (c : Fin n → ℝ) {W : ℝ} (hW : 0 < W)
    (k : Fin n → ℤ) :
    IsMellinBandLimitedPi c W (fun x ↦ (mellinLinShift c (W / Real.pi) k x : ℂ)) := by
  simpa only [mul_div_cancel₀ _ Real.pi_ne_zero] using
    isMellinBandLimitedPi_mellinLinShift c (div_pos hW Real.pi_pos) k

/-- **`L²`-orthogonality of shifted `lin` kernels**: for `0 < T` and `j, k : Fin n → ℤ`,
`⟪[lin_{c/T}(e^{-k} x^T)], [lin_{c/T}(e^{-j} x^T)]⟫ = T^(-n) exp(2 ⟨c, k⟩ / T) δ_{j,k}`. -/
theorem inner_mellinLinShift {n : ℕ} (c : Fin n → ℝ) {T : ℝ} (hT : 0 < T) (k j : Fin n → ℤ) :
    ⟪(memLp_two_mellinMeasurePi_mellinLinShift c hT k).toLp _,
      (memLp_two_mellinMeasurePi_mellinLinShift c hT j).toLp _⟫_ℂ =
      if j = k then
        ((T ^ (-((n : ℝ))) * Real.exp (2 * ∑ i : Fin n, c i * (k i : ℝ) / T) : ℝ) : ℂ)
      else 0 := by
  let ker_k := RKHS.kerFun (Lp.mellinBandLimitedSubspace c (Real.pi * T)) (expGridPt T k) 1
  let ker_j := RKHS.kerFun (Lp.mellinBandLimitedSubspace c (Real.pi * T)) (expGridPt T j) 1
  let αk : ℝ := T ^ (-((n : ℝ))) * Real.exp (2 * ∑ i : Fin n, c i * (k i : ℝ) / T)
  let αj : ℝ := T ^ (-((n : ℝ))) * Real.exp (2 * ∑ i : Fin n, c i * (j i : ℝ) / T)
  rw [memLp_mellinLinShift_toLp_eq c hT k _, memLp_mellinLinShift_toLp_eq c hT j _,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have hinner_ker : ⟪ker_k.1, ker_j.1⟫_ℂ =
      star (Lp.mellinBandLimitedRep c (Real.pi * T) ker_k.1 (expGridPt T j).1) := by
    change ⟪ker_k, ker_j⟫_ℂ = _
    rw [RKHS.inner_kerFun, RCLike.inner_apply, one_mul, starRingEnd_apply,
      mellinBandLimitedSubspace_coe_apply]
  have heval : (αk : ℂ) * star (Lp.mellinBandLimitedRep c (Real.pi * T) ker_k.1
      (expGridPt T j).1) = (mellinLinShift c T k (expGridPt T j).1 : ℂ) := by
    calc (αk : ℂ) * star (Lp.mellinBandLimitedRep c (Real.pi * T) ker_k.1 (expGridPt T j).1)
        = star ((αk : ℂ) * Lp.mellinBandLimitedRep c (Real.pi * T) ker_k.1 (expGridPt T j).1) := by
          rw [star_mul, mul_comm, Complex.star_def, Complex.conj_ofReal]
      _ = star (mellinLinShift c T k (expGridPt T j).1 : ℂ) := by
          rw [kerFun_expGridPt_eq_mellinLinShift c hT k (expGridPt T j).1 (expGridPt T j).2]
      _ = (mellinLinShift c T k (expGridPt T j).1 : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal]
  rw [hinner_ker, mul_left_comm (αk : ℂ) (αj : ℂ), heval]
  dsimp only [expGridPt]
  rw [mellinLinShift_exp c hT.ne' j k]
  split_ifs with hjk
  · subst hjk; simp [αj]
  · simp

/-- Exact `X_c^2` norm of the shifted cardinal kernel `mellinLinShift c T k`. -/
theorem xWeightedNormPi_mellinLinShift {n : ℕ} (c : Fin n → ℝ) {T : ℝ} (hT : 0 < T)
    (k : Fin n → ℤ) :
    xWeightedNormPi c 2 (fun x ↦ (mellinLinShift c T k x : ℂ)) =
      T ^ (-(n : ℝ) / 2) * Real.exp (∑ i : Fin n, c i * (k i : ℝ) / T) := by
  have hmem := memLp_two_mellinMeasurePi_mellinLinShift c hT k
  have hsq : xWeightedNormPi c 2 (fun x ↦ (mellinLinShift c T k x : ℂ)) ^ 2 =
      (T ^ (-(n : ℝ) / 2) * Real.exp (∑ i : Fin n, c i * (k i : ℝ) / T)) ^ 2 := by
    rw [xWeightedNormPi_two_toLp_eq hmem]
    have hin : ((‖hmem.toLp (fun x ↦ (mellinLinShift c T k x : ℂ))‖ ^ 2 : ℝ) : ℂ) =
        ⟪hmem.toLp _, hmem.toLp _⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have hin' := inner_mellinLinShift c hT k k
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hin'
    have hre : ‖hmem.toLp (fun x ↦ (mellinLinShift c T k x : ℂ))‖ ^ 2 =
        T ^ (-(n : ℝ)) * Real.exp (2 * ∑ i : Fin n, c i * (k i : ℝ) / T) :=
      Complex.ofReal_injective (hin.trans hin')
    rw [hre, mul_pow, ← Real.rpow_natCast (T ^ (-(n : ℝ) / 2)) 2, ← Real.rpow_mul hT.le,
      ← Real.exp_nat_mul]
    congr 2; ring
  have hnonneg : 0 ≤ T ^ (-(n : ℝ) / 2) * Real.exp (∑ i : Fin n, c i * (k i : ℝ) / T) := by
    positivity
  nlinarith [xWeightedNormPi_nonneg c 2 (fun x ↦ (mellinLinShift c T k x : ℂ))]

end ShiftedLinKernels

/-! ### Torus Fourier bridge, cardinal sampling series, and truncation bounds -/

section ExponentialSampling

/-- Haar probability measure instance on `UnitAddCircle` for torus Fourier expansions. -/
local instance instMeasureSpaceUnitAddCircleSampling : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

private def unitTorusBox (n : ℕ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun _ : Fin n ↦ Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)

private def bandIocBox (n : ℕ) (W : ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun _ : Fin n ↦ Set.Ioc (-W) W

private lemma measurableSet_unitTorusBox (n : ℕ) : MeasurableSet (unitTorusBox n) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc

private lemma measurableSet_bandIocBox (n : ℕ) (W : ℝ) : MeasurableSet (bandIocBox n W) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc

private lemma unitTorusBox_eq_setOf (n : ℕ) :
    {η : Fin n → ℝ | ∀ i, η i ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)} = unitTorusBox n := by
  ext η
  simp [unitTorusBox, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]

private lemma bandIocBox_ae_eq_bandIcc (n : ℕ) (W : ℝ) :
    bandIocBox n W =ᵐ[volume] Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (-W) W) := by
  let S_ioc := bandIocBox n W
  let S_icc : Set (Fin n → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-W) W
  have hsub : S_ioc ⊆ S_icc := Set.pi_mono fun _ _ ↦ Set.Ioc_subset_Icc_self
  have hdiff : volume (S_icc \ S_ioc) = 0 := by
    rw [measure_sdiff hsub (measurableSet_bandIocBox n W).nullMeasurableSet
      (ne_top_of_le_ne_top (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top.ne
        (measure_mono hsub)),
      show volume S_ioc = volume S_icc by
        simp only [S_ioc, S_icc, bandIocBox, volume_pi_pi, Real.volume_Ioc, Real.volume_Icc],
      tsub_self]
  change ∀ᵐ t ∂volume, t ∈ S_ioc ↔ t ∈ S_icc
  rw [ae_iff]; refine measure_mono_null (fun t ht ↦ ?_) hdiff
  by_cases h1 : t ∈ S_ioc <;> by_cases h2 : t ∈ S_icc
  · simp [h1, h2] at ht
  · exact absurd (hsub h1) h2
  · exact ⟨h2, h1⟩
  · simp [h1, h2] at ht

private lemma measure_pi_const_smul_volume (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    Measure.pi (fun _ : Fin n ↦ ENNReal.ofReal a • (volume : Measure ℝ)) =
      ENNReal.ofReal (a ^ n) • (volume : Measure (Fin n → ℝ)) := by
  rw [show (fun _ : Fin n ↦ ENNReal.ofReal a • (volume : Measure ℝ)) =
      fun _ ↦ (volume : Measure ℝ).withDensity (fun _ ↦ ENNReal.ofReal a) from
      funext fun _ ↦ by rw [withDensity_const],
    TauCeti.pi_withDensity _ (fun _ ↦ measurable_const), ← volume_pi]
  simp_rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow ha]
  rw [withDensity_const]

private lemma measurePreserving_scale_mellinVertical (n : ℕ) {T : ℝ} (hT : 0 < T) :
    MeasurePreserving (fun η : Fin n → ℝ ↦ fun i ↦ 2 * Real.pi * T * η i)
      (ENNReal.ofReal (T ^ n) • volume) (mellinVerticalPiMeasure n) := by
  have h1d : MeasurePreserving (fun y : ℝ ↦ 2 * Real.pi * T * y)
      (ENNReal.ofReal T • volume) mellinVerticalMeasure := by
    have hmul : 0 < 2 * Real.pi * T := by positivity
    refine ⟨(continuous_const_mul _).measurable, ?_⟩
    rw [Measure.map_smul _ (continuous_const_mul _).aemeasurable,
      Real.map_volume_mul_left hmul.ne', abs_inv, abs_of_pos hmul, smul_smul,
      ← ENNReal.ofReal_mul hT.le, mellinVerticalMeasure_def]
    congr 2; field_simp [Real.pi_ne_zero, hT.ne']
  simpa only [measure_pi_const_smul_volume n hT.le, mellinVerticalPiMeasure_def] using
    MeasureTheory.measurePreserving_pi (fun _ : Fin n ↦ ENNReal.ofReal T • volume)
      (fun _ : Fin n ↦ mellinVerticalMeasure) (fun _ ↦ h1d)

private lemma measurableEmbedding_scale (n : ℕ) {T : ℝ} (hT : 0 < T) :
    MeasurableEmbedding (fun η : Fin n → ℝ ↦ fun i ↦ 2 * Real.pi * T * η i) :=
  (Homeomorph.piCongrRight fun _ : Fin n ↦
    Homeomorph.mulLeft₀ (2 * Real.pi * T) (by positivity)).measurableEmbedding

private lemma integral_bandBox_eq_scale_unitTorusBox {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} {T : ℝ} (hT : 0 < T) (g : (Fin n → ℝ) → E) :
    ∫ t in Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (-(Real.pi * T)) (Real.pi * T)), g t
        ∂(mellinVerticalPiMeasure n) =
      T ^ n • ∫ η in unitTorusBox n, g (fun i ↦ 2 * Real.pi * T * η i) := by
  rw [MeasureTheory.setIntegral_congr_set
      (ae_mellinVerticalPiMeasure_iff.2 (bandIocBox_ae_eq_bandIcc n (Real.pi * T)).symm),
    ← integral_indicator (measurableSet_bandIocBox n (Real.pi * T)),
    ← (measurePreserving_scale_mellinVertical n hT).integral_comp
      (measurableEmbedding_scale n hT) _,
    integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hT.le n)]
  congr 1; rw [← integral_indicator (measurableSet_unitTorusBox n)]
  refine integral_congr_ae (.of_forall fun η ↦ ?_); dsimp only
  have hpiT : 0 < Real.pi * T := mul_pos Real.pi_pos hT
  by_cases hη : η ∈ unitTorusBox n
  · have hmem : (fun i ↦ 2 * Real.pi * T * η i) ∈ bandIocBox n (Real.pi * T) := fun i _ ↦ by
      obtain ⟨_, _⟩ := hη i (Set.mem_univ i); exact ⟨by nlinarith, by nlinarith⟩
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hη]
  · have hnmem : (fun i ↦ 2 * Real.pi * T * η i) ∉ bandIocBox n (Real.pi * T) :=
        fun h ↦ hη fun i _ ↦ by
      obtain ⟨_, _⟩ := h i (Set.mem_univ i); exact ⟨by nlinarith, by nlinarith⟩
    rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hη]

private noncomputable def torusPullback {n : ℕ} (T : ℝ) (Φ : (Fin n → ℝ) → ℂ)
    (θ : UnitAddTorus (Fin n)) : ℂ :=
  Φ (fun i ↦
    2 * Real.pi * T *
      (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n ↦ (-1 / 2 : ℝ)) θ).1 i)

private lemma torusPullback_coe_Ioc {n : ℕ} (T : ℝ) (Φ : (Fin n → ℝ) → ℂ)
    {η : Fin n → ℝ} (hη : η ∈ unitTorusBox n) :
    torusPullback T Φ (fun i ↦ (η i : UnitAddCircle)) = Φ (fun i ↦ 2 * Real.pi * T * η i) := by
  let e := UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n ↦ (-1 / 2 : ℝ))
  have hη' : ∀ i, η i ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) := by
    simpa [← unitTorusBox_eq_setOf n] using hη
  dsimp only [torusPullback]
  change Φ (fun i ↦ 2 * Real.pi * T * (e (e.symm ⟨η, hη'⟩)).1 i) = _
  rw [e.apply_symm_apply]

private lemma integral_torusPullback {n : ℕ} (T : ℝ) (Φ : (Fin n → ℝ) → ℂ) :
    ∫ θ : UnitAddTorus (Fin n), torusPullback T Φ θ =
      ∫ η in unitTorusBox n, Φ (fun i ↦ 2 * Real.pi * T * η i) := by
  rw [UnitAddTorus.integral_preimage (torusPullback T Φ) (fun _ : Fin n ↦ (-1 / 2 : ℝ)),
    unitTorusBox_eq_setOf n]
  exact setIntegral_congr_fun (measurableSet_unitTorusBox n) fun η hη ↦
    torusPullback_coe_Ioc T Φ hη

private lemma memLp_two_torusPullback {n : ℕ} {T : ℝ} (hT : 0 < T) {Φ : (Fin n → ℝ) → ℂ}
    (hΦ : MemLp Φ 2 (mellinVerticalPiMeasure n)) :
    MemLp (torusPullback T Φ) 2 (volume : Measure (UnitAddTorus (Fin n))) := by
  let a : Fin n → ℝ := fun _ ↦ (-1 / 2 : ℝ)
  have hΦ_vol := (memLp_two_mellinVerticalPiMeasure_iff (g := Φ)).1 hΦ
  have h2piT : 0 < 2 * Real.pi * T := by positivity
  have hsm : MeasurePreserving (fun η : Fin n → ℝ ↦ fun i ↦ 2 * Real.pi * T * η i)
      (ENNReal.ofReal ((2 * Real.pi * T) ^ n) • volume) volume := by
    have h1d : MeasurePreserving (fun y : ℝ ↦ 2 * Real.pi * T * y)
        (ENNReal.ofReal (2 * Real.pi * T) • volume) volume := by
      refine ⟨(continuous_const_mul _).measurable, ?_⟩
      rw [Measure.map_smul _ (continuous_const_mul _).aemeasurable,
        Real.map_volume_mul_left h2piT.ne', abs_inv, abs_of_pos h2piT,
        smul_smul, ← ENNReal.ofReal_mul h2piT.le, mul_inv_cancel₀ h2piT.ne',
        ENNReal.ofReal_one, one_smul]
    simpa only [measure_pi_const_smul_volume n h2piT.le, volume_pi] using
      MeasureTheory.measurePreserving_pi
        (fun _ : Fin n ↦ ENNReal.ofReal (2 * Real.pi * T) • (volume : Measure ℝ))
        (fun _ : Fin n ↦ (volume : Measure ℝ)) (fun _ ↦ h1d)
  have hcomp_vol : MemLp (fun η : Fin n → ℝ ↦ Φ (fun i ↦ 2 * Real.pi * T * η i)) 2 volume := by
    have hpos_c : ENNReal.ofReal ((2 * Real.pi * T) ^ n) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (pow_pos h2piT n)).ne'
    have hsm_mem := (hΦ_vol.comp_measurePreserving hsm).smul_measure (ENNReal.inv_ne_top.2 hpos_c)
    rwa [smul_smul, ENNReal.inv_mul_cancel hpos_c ENNReal.ofReal_ne_top, one_smul] at hsm_mem
  have hm_set : MeasurableSet {η : Fin n → ℝ | ∀ i, η i ∈ Set.Ioc (a i) (a i + 1)} := by
    change MeasurableSet {η : Fin n → ℝ | ∀ i, η i ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)}
    rw [unitTorusBox_eq_setOf n]; exact measurableSet_unitTorusBox n
  have hmp_sub : MeasurePreserving
      (Subtype.val : {η : Fin n → ℝ // ∀ i, η i ∈ Set.Ioc (a i) (a i + 1)} → Fin n → ℝ)
      (Measure.comap Subtype.val volume) (volume.restrict (unitTorusBox n)) := by
    refine ⟨measurable_subtype_coe, ?_⟩
    have hmc : Measure.map
        (Subtype.val : {η : Fin n → ℝ // ∀ i, η i ∈ Set.Ioc (a i) (a i + 1)} → Fin n → ℝ)
        (Measure.comap Subtype.val volume) =
        volume.restrict {η : Fin n → ℝ | ∀ i, η i ∈ Set.Ioc (a i) (a i + 1)} := by
      convert map_comap_subtype_coe hm_set (volume : Measure (Fin n → ℝ))
    rw [hmc, unitTorusBox_eq_setOf n]
  exact (hcomp_vol.restrict _).comp_measurePreserving
    (hmp_sub.comp (UnitAddTorus.measurePreserving_equivPiIoc a))

private lemma cpow_expGridPt_scale {n : ℕ} (c : Fin n → ℝ) {T : ℝ} (hT : 0 < T)
    (k : Fin n → ℤ) (η : Fin n → ℝ) :
    (∏ i : Fin n,
      (Real.exp ((k i : ℝ) / T) : ℂ) ^
        (-((c i : ℂ) + ((2 * Real.pi * T * η i : ℝ) : ℂ) * Complex.I))) =
      (Real.exp (-∑ i : Fin n, c i * (k i : ℝ) / T) : ℂ) *
        UnitAddTorus.mFourier (-k) (fun i ↦ (η i : UnitAddCircle)) := by
  have hfac : ∀ i : Fin n,
      (Real.exp ((k i : ℝ) / T) : ℂ) ^
        (-((c i : ℂ) + ((2 * Real.pi * T * η i : ℝ) : ℂ) * Complex.I)) =
      (Real.exp (-(c i * (k i : ℝ) / T)) : ℂ) *
        fourier (T := (1 : ℝ)) (-k i) (η i : UnitAddCircle) := fun i ↦ by
    have hpos : 0 < Real.exp ((k i : ℝ) / T) := Real.exp_pos _
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
      ← Complex.ofReal_log hpos.le, Real.log_exp, Complex.ofReal_exp, fourier_coe_apply,
      ← Complex.exp_add]
    congr 1; push_cast; field_simp [hT.ne']; ring
  simp_rw [hfac, Finset.prod_mul_distrib]
  congr 1
  rw [← Complex.ofReal_prod, ← Real.exp_sum, Finset.sum_neg_distrib]

private lemma setIntegral_box_mellinVerticalPiMeasure {n : ℕ} (W : ℝ) (F : (Fin n → ℝ) → ℂ) :
    ∫ t in Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (-W) W), F t ∂(mellinVerticalPiMeasure n) =
      ((2 * Real.pi : ℂ)⁻¹ ^ n) •
        ∫ t in Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (-W) W), F t := by
  rw [mellinVerticalPiMeasure_eq_smul, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.2 Real.two_pi_pos.le) n), Complex.real_smul]
  push_cast; rfl

private lemma mellinBandLimitedRep_expGridPt_eq_mFourierCoeff {n : ℕ} (c : Fin n → ℝ)
    {T : ℝ} (hT : 0 < T) (f : Lp ℂ 2 (mellinMeasurePi c)) (k : Fin n → ℤ) :
    Lp.mellinBandLimitedRep c (Real.pi * T) f (fun i ↦ Real.exp ((k i : ℝ) / T)) =
      ((T ^ n * Real.exp (-∑ i : Fin n, c i * (k i : ℝ) / T) : ℝ) : ℂ) *
        UnitAddTorus.mFourierCoeff
          (torusPullback T (mellinPlancherelPiₗᵢ c f : (Fin n → ℝ) → ℂ)) k := by
  let Φ : (Fin n → ℝ) → ℂ := (mellinPlancherelPiₗᵢ c f : (Fin n → ℝ) → ℂ)
  have hsmul : Lp.mellinBandLimitedRep c (Real.pi * T) f (fun i ↦ Real.exp ((k i : ℝ) / T)) =
      ∫ t in Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (-(Real.pi * T)) (Real.pi * T)),
        (∏ i, (Real.exp ((k i : ℝ) / T) : ℂ) ^ (-((c i : ℂ) + (t i : ℂ) * Complex.I))) * Φ t
        ∂(mellinVerticalPiMeasure n) := by
    rw [Lp.mellinBandLimitedRep_def, ← setIntegral_box_mellinVerticalPiMeasure (Real.pi * T)]
  rw [hsmul, integral_bandBox_eq_scale_unitTorusBox hT,
    UnitAddTorus.mFourierCoeff_eq_integral _ k (fun _ : Fin n ↦ (-1 / 2 : ℝ)),
    unitTorusBox_eq_setOf n]
  have hcongr :
      ∫ η in unitTorusBox n,
        (∏ i, (Real.exp ((k i : ℝ) / T) : ℂ) ^
          (-((c i : ℂ) + ((2 * Real.pi * T * η i : ℝ) : ℂ) * Complex.I))) *
          Φ (fun i ↦ 2 * Real.pi * T * η i) =
      (Real.exp (-∑ i : Fin n, c i * (k i : ℝ) / T) : ℂ) *
        ∫ η in unitTorusBox n,
          UnitAddTorus.mFourier (-k) (fun i ↦ (η i : UnitAddCircle)) •
            torusPullback T Φ (fun i ↦ (η i : UnitAddCircle)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_unitTorusBox n) fun η hη ↦ ?_
    rw [cpow_expGridPt_scale c hT k η, torusPullback_coe_Ioc T Φ hη, smul_eq_mul, mul_assoc]
  rw [hcongr, Complex.real_smul]; push_cast; ring

private lemma integral_norm_sq_torusPullback_eq {n : ℕ} {c : Fin n → ℝ} {T : ℝ} (hT : 0 < T)
    {f : Lp ℂ 2 (mellinMeasurePi c)} (hf : Lp.IsMellinBandLimitedPi c (Real.pi * T) f) :
    ∫ θ : UnitAddTorus (Fin n),
      ‖torusPullback T (mellinPlancherelPiₗᵢ c f : (Fin n → ℝ) → ℂ) θ‖ ^ 2 =
      (T ^ n)⁻¹ * ‖f‖ ^ 2 := by
  let fHat := mellinPlancherelPiₗᵢ c f
  let Φ : (Fin n → ℝ) → ℂ := (fHat : (Fin n → ℝ) → ℂ)
  let box : Set (Fin n → ℝ) :=
    Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-(Real.pi * T)) (Real.pi * T)
  have hpre : ∫ θ : UnitAddTorus (Fin n), ‖torusPullback T Φ θ‖ ^ 2 =
      ∫ η in unitTorusBox n, ‖Φ (fun i ↦ 2 * Real.pi * T * η i)‖ ^ 2 := by
    rw [UnitAddTorus.integral_preimage (fun θ ↦ ‖torusPullback T Φ θ‖ ^ 2)
      (fun _ : Fin n ↦ (-1 / 2 : ℝ)), unitTorusBox_eq_setOf n]
    exact setIntegral_congr_fun (measurableSet_unitTorusBox n) fun η hη ↦ by
      rw [torusPullback_coe_Ioc T Φ hη]
  have hscale := integral_bandBox_eq_scale_unitTorusBox hT (fun t : Fin n → ℝ ↦ ‖Φ t‖ ^ 2)
  rw [smul_eq_mul] at hscale
  have hfull : ∫ t in box, ‖Φ t‖ ^ 2 ∂(mellinVerticalPiMeasure n) =
      ∫ t, ‖Φ t‖ ^ 2 ∂(mellinVerticalPiMeasure n) := by
    rw [← integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.isMellinBandLimitedPi_iff.1 hf] with t ht
    by_cases hm : t ∈ box
    · exact Set.indicator_of_mem hm _
    · rw [Set.indicator_of_notMem hm]
      have hex : ∃ i : Fin n, Real.pi * T < |t i| := by
        simp only [box, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Icc, ← abs_le] at hm
        push Not at hm; exact hm
      have h0 : Φ t = 0 := ht hex
      simp [h0]
  have hnorm_sq : ∫ t, ‖Φ t‖ ^ 2 ∂(mellinVerticalPiMeasure n) = ‖f‖ ^ 2 := by
    rw [← LinearIsometryEquiv.norm_map (mellinPlancherelPiₗᵢ c) f]
    change _ = ‖fHat‖ ^ 2
    rw [(inner_self_eq_norm_sq (𝕜 := ℂ) fHat).symm, L2.inner_def,
      ← integral_re (L2.integrable_inner fHat fHat)]
    exact integral_congr_ae (.of_forall fun t ↦ (inner_self_eq_norm_sq (𝕜 := ℂ) (fHat t)).symm)
  rw [hpre, ← inv_mul_cancel_left₀ (pow_ne_zero n hT.ne') (∫ η in unitTorusBox n, _), ← hscale,
    hfull, hnorm_sq]

/-- **Parseval sampling identity in `L²`**: for `0 < T` and
`hf : Lp.IsMellinBandLimitedPi c (Real.pi * T) f`, the weighted squared samples of
`Lp.mellinBandLimitedRep c (Real.pi * T) f` along `i ↦ exp(k_i / T)` sum to `T ^ n * ‖f‖ ^ 2`. -/
theorem Lp.hasSum_sampling_norm_sq {n : ℕ} {c : Fin n → ℝ} {T : ℝ} (hT : 0 < T)
    {f : Lp ℂ 2 (mellinMeasurePi c)} (hf : Lp.IsMellinBandLimitedPi c (Real.pi * T) f) :
    HasSum (fun k : Fin n → ℤ ↦
      ‖Lp.mellinBandLimitedRep c (Real.pi * T) f (fun i ↦ Real.exp ((k i : ℝ) / T))‖ ^ 2 *
        Real.exp (2 * ∑ i : Fin n, c i * (k i : ℝ) / T)) (T ^ n * ‖f‖ ^ 2) := by
  let Φ : (Fin n → ℝ) → ℂ := (mellinPlancherelPiₗᵢ c f : (Fin n → ℝ) → ℂ)
  have hmem := memLp_two_torusPullback hT (Lp.memLp (mellinPlancherelPiₗᵢ c f))
  let ψ : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) := hmem.toLp (torusPullback T Φ)
  have hcoeff_ae : ∀ k : Fin n → ℤ,
      UnitAddTorus.mFourierCoeff ψ k = UnitAddTorus.mFourierCoeff (torusPullback T Φ) k :=
    fun k ↦ integral_congr_ae <| hmem.coeFn_toLp.mono fun θ hθ ↦ by dsimp only [ψ]; rw [hθ]
  have hint_eq : (∫ θ : UnitAddTorus (Fin n), ‖ψ θ‖ ^ 2) = (T ^ n)⁻¹ * ‖f‖ ^ 2 :=
    (integral_congr_ae <| hmem.coeFn_toLp.mono fun θ hθ ↦ by dsimp only [ψ]; rw [hθ]).trans
      (integral_norm_sq_torusPullback_eq hT hf)
  have hmul := (hint_eq ▸ UnitAddTorus.hasSum_sq_mFourierCoeff ψ).mul_left ((T ^ n) ^ 2)
  rw [show (T ^ n) ^ 2 * ((T ^ n)⁻¹ * ‖f‖ ^ 2) = T ^ n * ‖f‖ ^ 2 by
    field_simp [pow_ne_zero n hT.ne']] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  rw [hcoeff_ae k]
  let S : ℝ := ∑ i : Fin n, c i * (k i : ℝ) / T
  have hrep : Lp.mellinBandLimitedRep c (Real.pi * T) f (fun i ↦ Real.exp ((k i : ℝ) / T)) =
      ((T ^ n * Real.exp (-S) : ℝ) : ℂ) * UnitAddTorus.mFourierCoeff (torusPullback T Φ) k :=
    mellinBandLimitedRep_expGridPt_eq_mFourierCoeff c hT f k
  have hnorm : ‖Lp.mellinBandLimitedRep c (Real.pi * T) f (fun i ↦ Real.exp ((k i : ℝ) / T))‖ ^ 2 =
      (T ^ n) ^ 2 * Real.exp (-2 * S) * ‖UnitAddTorus.mFourierCoeff (torusPullback T Φ) k‖ ^ 2 := by
    rw [hrep, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg hT.le n) (Real.exp_nonneg _)), mul_pow,
      mul_pow, ← Real.exp_nat_mul]
    congr 3; push_cast; ring
  change ‖Lp.mellinBandLimitedRep c (Real.pi * T) f (fun i ↦ Real.exp ((k i : ℝ) / T))‖ ^ 2 *
      Real.exp (2 * S) = _
  rw [hnorm, mul_right_comm _ (‖_‖ ^ 2) (Real.exp (2 * S)), mul_assoc ((T ^ n) ^ 2),
    ← Real.exp_add, show -2 * S + 2 * S = 0 by ring, Real.exp_zero, mul_one]

/-- **Parseval sampling identity**: for `0 < T` and continuous
`hf : IsMellinBandLimitedPi c (Real.pi * T) f` on `mellinPosOrthant n`, the weighted squared
samples along `i ↦ exp(k_i / T)` sum to `T ^ n * xWeightedNormPi c 2 f ^ 2`. -/
theorem IsMellinBandLimitedPi.hasSum_sampling_norm_sq {n : ℕ} {c : Fin n → ℝ} {T : ℝ}
    (hT : 0 < T) {f : (Fin n → ℝ) → ℂ} (hf : IsMellinBandLimitedPi c (Real.pi * T) f)
    (hf_cont : ContinuousOn f (mellinPosOrthant n)) :
    HasSum (fun k : Fin n → ℤ ↦
      ‖f (fun i ↦ Real.exp ((k i : ℝ) / T))‖ ^ 2 *
        Real.exp (2 * ∑ i : Fin n, c i * (k i : ℝ) / T))
      (T ^ n * xWeightedNormPi c 2 f ^ 2) := by
  rw [xWeightedNormPi_two_toLp_eq hf.memLp_two]
  have hlp := (isMellinBandLimitedPi_iff_lp hf.memLp_two).1 hf
  refine (Lp.hasSum_sampling_norm_sq hT hlp).congr_fun fun k ↦ ?_
  rw [hf.eq_mellinBandLimitedRep_of_continuousOn hf_cont _
    (mem_mellinPosOrthant.2 fun _ ↦ Real.exp_pos _)]

private lemma rpow_exp_mul_inv {T S : ℝ} (hT : 0 < T) (n : ℕ) :
    (T ^ (-(n : ℝ) / 2) * Real.exp S) * (T ^ ((n : ℝ) / 2) * Real.exp (-S)) = 1 := by
  rw [mul_mul_mul_comm, ← Real.rpow_add hT, show -(n : ℝ) / 2 + (n : ℝ) / 2 = 0 by ring,
    Real.rpow_zero, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma rpow_exp_mul_sq {T S : ℝ} (hT : 0 < T) (n : ℕ) :
    (T ^ ((n : ℝ) / 2) * Real.exp (-S)) * (T ^ (-(n : ℝ)) * Real.exp (2 * S)) =
      T ^ (-(n : ℝ) / 2) * Real.exp S := by
  rw [mul_mul_mul_comm, ← Real.rpow_add hT, ← Real.exp_add]; congr 2 <;> ring

private noncomputable def mellinSamplingAtom {n : ℕ} (c : Fin n → ℝ) {T : ℝ} (hT : 0 < T)
    (k : Fin n → ℤ) : Lp.mellinBandLimitedSubspace c (Real.pi * T) :=
  ⟨((T ^ ((n : ℝ) / 2) * Real.exp (-∑ i : Fin n, c i * (k i : ℝ) / T) : ℝ) : ℂ) •
      (memLp_two_mellinMeasurePi_mellinLinShift c hT k).toLp _,
    Lp.mem_mellinBandLimitedSubspace.2 <|
      ((isMellinBandLimitedPi_iff_lp (memLp_two_mellinMeasurePi_mellinLinShift c hT k)).1
        (isMellinBandLimitedPi_mellinLinShift c hT k)).smul _⟩

private lemma mellinSamplingAtom_eq_kerFun {n : ℕ} (c : Fin n → ℝ) {T : ℝ} (hT : 0 < T)
    (k : Fin n → ℤ) :
    mellinSamplingAtom c hT k =
      ((T ^ (-(n : ℝ) / 2) * Real.exp (∑ i : Fin n, c i * (k i : ℝ) / T) : ℝ) : ℂ) •
        RKHS.kerFun (Lp.mellinBandLimitedSubspace c (Real.pi * T)) (expGridPt T k) 1 := by
  apply Subtype.ext
  change (_ : ℂ) • (memLp_two_mellinMeasurePi_mellinLinShift c hT k).toLp _ = _
  rw [memLp_mellinLinShift_toLp_eq c hT k _, smul_smul, ← Complex.ofReal_mul]
  exact congrArg (fun r : ℝ ↦ (r : ℂ) • _) (rpow_exp_mul_sq hT n)

private lemma inner_mellinSamplingAtom_apply {n : ℕ} (c : Fin n → ℝ) {T : ℝ} (hT : 0 < T)
    (k : Fin n → ℤ) (g : Lp.mellinBandLimitedSubspace c (Real.pi * T)) :
    ⟪mellinSamplingAtom c hT k, g⟫_ℂ =
      ((T ^ (-(n : ℝ) / 2) * Real.exp (∑ i : Fin n, c i * (k i : ℝ) / T) : ℝ) : ℂ) *
        Lp.mellinBandLimitedRep c (Real.pi * T) g.1 (fun i ↦ Real.exp ((k i : ℝ) / T)) := by
  rw [mellinSamplingAtom_eq_kerFun c hT k, inner_smul_left, Complex.conj_ofReal,
    RKHS.kerFun_inner, RCLike.inner_apply, map_one, mul_one, mellinBandLimitedSubspace_coe_apply]
  rfl

private lemma orthonormal_mellinSamplingAtom {n : ℕ} (c : Fin n → ℝ) {T : ℝ} (hT : 0 < T) :
    Orthonormal ℂ (mellinSamplingAtom c hT) := by
  classical
  rw [orthonormal_iff_ite]; intro k j
  change ⟪(mellinSamplingAtom c hT k).1, (mellinSamplingAtom c hT j).1⟫_ℂ = _
  dsimp only [mellinSamplingAtom]
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_mellinLinShift c hT k j]
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte, ← Complex.ofReal_mul]
    exact_mod_cast (congrArg _ (rpow_exp_mul_sq hT n)).trans
      ((mul_comm _ _).trans (rpow_exp_mul_inv hT n))
  · simp [hjk, Ne.symm hjk]

private noncomputable def mellinSamplingHilbertBasis {n : ℕ} (c : Fin n → ℝ) {T : ℝ} (hT : 0 < T) :
    HilbertBasis (Fin n → ℤ) ℂ (Lp.mellinBandLimitedSubspace c (Real.pi * T)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_mellinSamplingAtom c hT) <| by
    rw [eq_bot_iff]; intro g hg; rw [Submodule.mem_bot]
    have hzero : ∀ k : Fin n → ℤ,
        Lp.mellinBandLimitedRep c (Real.pi * T) g.1 (fun i ↦ Real.exp ((k i : ℝ) / T)) = 0 :=
      fun k ↦ by
        have horth := (Submodule.mem_orthogonal _ g).1 hg _ (Submodule.subset_span ⟨k, rfl⟩)
        rw [inner_mellinSamplingAtom_apply c hT k g] at horth
        exact (mul_eq_zero.1 horth).resolve_left (Complex.ofReal_ne_zero.mpr (by positivity))
    have hsum0 : HasSum (fun _ : Fin n → ℤ ↦ (0 : ℝ)) (T ^ n * ‖g.1‖ ^ 2) :=
      (Lp.hasSum_sampling_norm_sq hT (Lp.mem_mellinBandLimitedSubspace.1 g.2)).congr_fun
        fun k ↦ by simp [hzero k]
    have hsq0 := (mul_eq_zero.1 (hsum0.unique hasSum_zero)).resolve_left (pow_ne_zero n hT.ne')
    exact Subtype.ext (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0))

/-- **Multidimensional exponential cardinal sampling in `L²` (pointwise representative)**: for
`0 < T`, `hf : Lp.IsMellinBandLimitedPi c (Real.pi * T) f`, and `x ∈ mellinPosOrthant n`, the
cardinal series of `Lp.mellinBandLimitedRep c (Real.pi * T) f` along `i ↦ exp(k_i / T)` against
`mellinLinShift c T k x` sums to `Lp.mellinBandLimitedRep c (Real.pi * T) f x`. -/
theorem Lp.hasSum_mellinBandLimitedRep_sampling {n : ℕ} {c : Fin n → ℝ} {T : ℝ} (hT : 0 < T)
    {f : Lp ℂ 2 (mellinMeasurePi c)} (hf : Lp.IsMellinBandLimitedPi c (Real.pi * T) f)
    {x : Fin n → ℝ} (hx : x ∈ mellinPosOrthant n) :
    HasSum (fun k : Fin n → ℤ ↦
      Lp.mellinBandLimitedRep c (Real.pi * T) f (fun i ↦ Real.exp ((k i : ℝ) / T)) *
        (mellinLinShift c T k x : ℂ)) (Lp.mellinBandLimitedRep c (Real.pi * T) f x) := by
  let b := mellinSamplingHilbertBasis c hT
  let F : Lp.mellinBandLimitedSubspace c (Real.pi * T) := ⟨f, Lp.mem_mellinBandLimitedSubspace.2 hf⟩
  have hb_coe : ⇑b = mellinSamplingAtom c hT := HilbertBasis.coe_mkOfOrthogonalEqBot _ _
  let ev := RKHS.eval (Lp.mellinBandLimitedSubspace c (Real.pi * T)) ⟨x, hx⟩
  have hrepr := ev.hasSum (b.hasSum_repr F)
  rw [show ev F = Lp.mellinBandLimitedRep c (Real.pi * T) f x by
    dsimp [ev, F]; rw [RKHS.eval_apply, mellinBandLimitedSubspace_coe_apply]] at hrepr
  refine hrepr.congr_fun fun k ↦ ?_
  rw [ContinuousLinearMap.map_smul, smul_eq_mul, b.repr_apply_apply, hb_coe,
    inner_mellinSamplingAtom_apply c hT k F]
  let S : ℝ := ∑ i : Fin n, c i * (k i : ℝ) / T
  have heval_atom : ev (mellinSamplingAtom c hT k) =
      ((T ^ ((n : ℝ) / 2) * Real.exp (-S) : ℝ) : ℂ) * (mellinLinShift c T k x : ℂ) := by
    dsimp [ev]
    rw [RKHS.eval_apply, mellinSamplingAtom_eq_kerFun c hT k, RKHS.coe_smul, Pi.smul_apply,
      smul_eq_mul, mellinBandLimitedSubspace_coe_apply,
      show ((T ^ (-(n : ℝ) / 2) * Real.exp S : ℝ) : ℂ) =
        ((T ^ ((n : ℝ) / 2) * Real.exp (-S) : ℝ) : ℂ) *
          ((T ^ (-(n : ℝ)) * Real.exp (2 * S) : ℝ) : ℂ) by
        rw [← Complex.ofReal_mul]; exact congrArg Complex.ofReal (rpow_exp_mul_sq hT n).symm,
      mul_assoc]
    exact congrArg _ (kerFun_expGridPt_eq_mellinLinShift c hT k x hx)
  have hcancel : ((T ^ (-(n : ℝ) / 2) * Real.exp S : ℝ) : ℂ) *
      ((T ^ ((n : ℝ) / 2) * Real.exp (-S) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, rpow_exp_mul_inv hT n, Complex.ofReal_one]
  rw [heval_atom]; change _ = ((_ : ℂ) * _) * (_ * _)
  rw [show ((T ^ (-(n : ℝ) / 2) * Real.exp S : ℝ) : ℂ) *
      Lp.mellinBandLimitedRep c (Real.pi * T) f (fun i ↦ Real.exp ((k i : ℝ) / T)) *
      (((T ^ ((n : ℝ) / 2) * Real.exp (-S) : ℝ) : ℂ) * (mellinLinShift c T k x : ℂ)) =
      (((T ^ (-(n : ℝ) / 2) * Real.exp S : ℝ) : ℂ) *
        ((T ^ ((n : ℝ) / 2) * Real.exp (-S) : ℝ) : ℂ)) *
      Lp.mellinBandLimitedRep c (Real.pi * T) f (fun i ↦ Real.exp ((k i : ℝ) / T)) *
      (mellinLinShift c T k x : ℂ) by ring, hcancel, one_mul]

/-- **Multidimensional exponential cardinal sampling theorem**: for `0 < T`, continuous
`hf : IsMellinBandLimitedPi c (Real.pi * T) f` on `mellinPosOrthant n`, and
`x ∈ mellinPosOrthant n`, `f x` is reconstructed unconditionally from its exponential samples
`f (i ↦ exp(k_i / T))` against `mellinLinShift c T k x`. -/
theorem IsMellinBandLimitedPi.hasSum_sampling {n : ℕ} {c : Fin n → ℝ} {T : ℝ} (hT : 0 < T)
    {f : (Fin n → ℝ) → ℂ} (hf : IsMellinBandLimitedPi c (Real.pi * T) f)
    (hf_cont : ContinuousOn f (mellinPosOrthant n)) {x : Fin n → ℝ}
    (hx : x ∈ mellinPosOrthant n) :
    HasSum (fun k : Fin n → ℤ ↦
      f (fun i ↦ Real.exp ((k i : ℝ) / T)) * (mellinLinShift c T k x : ℂ)) (f x) := by
  rw [hf.eq_mellinBandLimitedRep_of_continuousOn hf_cont x hx]
  refine (Lp.hasSum_mellinBandLimitedRep_sampling hT
    ((isMellinBandLimitedPi_iff_lp hf.memLp_two).1 hf) hx).congr_fun fun k ↦ ?_
  rw [hf.eq_mellinBandLimitedRep_of_continuousOn hf_cont _
    (mem_mellinPosOrthant.2 fun _ ↦ Real.exp_pos _)]

private lemma summable_and_tsum_mul_le_sqrt_mul_sqrt {ι : Type*} {a b : ι → ℝ}
    (ha0 : ∀ k, 0 ≤ a k) (hb0 : ∀ k, 0 ≤ b k)
    (ha : Summable (fun k ↦ a k ^ 2)) (hb : Summable (fun k ↦ b k ^ 2)) :
    Summable (fun k ↦ a k * b k) ∧
      ∑' k, a k * b k ≤ Real.sqrt (∑' k, a k ^ 2) * Real.sqrt (∑' k, b k ^ 2) := by
  have hab : Summable (fun k ↦ a k * b k) :=
    ((ha.add hb).div_const 2).of_nonneg_of_le (fun k ↦ mul_nonneg (ha0 k) (hb0 k))
      fun k ↦ by nlinarith [sq_nonneg (a k - b k)]
  refine ⟨hab, hab.tsum_le_of_sum_le fun s ↦ ?_⟩
  have htsum_a : 0 ≤ ∑' k, a k ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
  rw [← Real.sqrt_mul htsum_a]
  exact Real.le_sqrt_of_sq_le <| (Finset.sum_mul_sq_le_sq_mul_sq s a b).trans <|
    mul_le_mul (ha.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
      (hb.sum_le_tsum s fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) htsum_a

private lemma norm_sub_sampling_sum_finset_le {n : ℕ} {c : Fin n → ℝ} {T : ℝ} (hT : 0 < T)
    {f : (Fin n → ℝ) → ℂ} (hf : IsMellinBandLimitedPi c (Real.pi * T) f)
    (hf_cont : ContinuousOn f (mellinPosOrthant n)) {x : Fin n → ℝ}
    (hx : x ∈ mellinPosOrthant n) (S : Finset (Fin n → ℤ)) {C : ℝ}
    (htail : (∑' k : Fin n → ℤ,
      if k ∉ S then mellinSincPi (fun i ↦ T * Real.log (x i) - k i) ^ 2 else 0) ≤ C) :
    (∏ i : Fin n, x i ^ c i) *
      ‖f x - ∑ k ∈ S, f (fun i ↦ Real.exp ((k i : ℝ) / T)) * (mellinLinShift c T k x : ℂ)‖ ≤
      T ^ ((n : ℝ) / 2) * Real.sqrt C * xWeightedNormPi c 2 f := by
  classical
  let term : (Fin n → ℤ) → ℂ := fun k ↦
    f (fun i ↦ Real.exp ((k i : ℝ) / T)) * (mellinLinShift c T k x : ℂ)
  have hfin : HasSum (fun k ↦ if k ∈ S then term k else 0) (∑ k ∈ S, term k) := by
    have h0 := hasSum_sum_of_ne_finset_zero (L := .unconditional _)
      (f := fun k ↦ if k ∈ S then term k else 0) (s := S)
      (fun _ hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk)
    rwa [Finset.sum_congr rfl fun _ hk ↦ ite_eq_left_iff.mpr fun h ↦ absurd hk h] at h0
  have hrem_sum : HasSum (fun k ↦ if k ∉ S then term k else 0) (f x - ∑ k ∈ S, term k) :=
    ((hf.hasSum_sampling hT hf_cont hx).sub hfin).congr_fun fun k ↦ by
      change (if k ∉ S then term k else 0) = term k - if k ∈ S then term k else 0
      by_cases hk : k ∈ S <;>
        simp only [hk, not_true_eq_false, not_false_eq_true, ↓reduceIte, sub_self, sub_zero]
  let a : (Fin n → ℤ) → ℝ := fun k ↦
    ‖f (fun i ↦ Real.exp ((k i : ℝ) / T))‖ * Real.exp (∑ i : Fin n, c i * (k i : ℝ) / T)
  let b : (Fin n → ℤ) → ℝ := fun k ↦
    if k ∉ S then |mellinSincPi (fun i ↦ T * Real.log (x i) - k i)| else 0
  have ha_sum : HasSum (fun k ↦ a k ^ 2) (T ^ n * xWeightedNormPi c 2 f ^ 2) :=
    (hf.hasSum_sampling_norm_sq hT hf_cont).congr_fun fun k ↦ by
      dsimp only [a]; rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]
  have hb_sq : (fun k ↦ b k ^ 2) = fun k ↦
      if k ∉ S then mellinSincPi (fun i ↦ T * Real.log (x i) - k i) ^ 2 else 0 :=
    funext fun k ↦ by dsimp only [b]; split_ifs <;> simp [sq_abs]
  have hb_summ : Summable (fun k ↦ b k ^ 2) := hb_sq ▸
    (hasSum_sq_mellinSincPi_sub (fun i ↦ T * Real.log (x i))).summable.of_nonneg_of_le
      (fun _ ↦ by split_ifs <;> positivity) (fun _ ↦ by split_ifs <;> [positivity; exact le_rfl])
  obtain ⟨hab_summ, hab_le⟩ := summable_and_tsum_mul_le_sqrt_mul_sqrt
    (fun _ ↦ by dsimp only [a]; positivity)
    (fun _ ↦ by dsimp only [b]; split_ifs <;> positivity) ha_sum.summable hb_summ
  have hprod_pos : 0 < ∏ i : Fin n, x i ^ c i :=
    Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (mem_mellinPosOrthant.1 hx i) _
  have hprod_neg_pos : 0 < ∏ i : Fin n, x i ^ (-c i) :=
    Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (mem_mellinPosOrthant.1 hx i) _
  have hprod_cancel : (∏ i : Fin n, x i ^ c i) * (∏ i : Fin n, x i ^ (-c i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ by
      rw [← Real.rpow_add (mem_mellinPosOrthant.1 hx i), add_neg_cancel, Real.rpow_zero]
  have hnorm_term : (fun k ↦ ‖if k ∉ S then term k else 0‖) =
      fun k ↦ (∏ i : Fin n, x i ^ (-c i)) * (a k * b k) := funext fun k ↦ by
    by_cases hk : k ∈ S
    · simp [b, hk]
    · simp only [hk, not_false_eq_true, ↓reduceIte, b, a, term, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mellinLinShift_eq_of_mem_mellinPosOrthant c hT.ne' k hx]
      rw [abs_of_pos hprod_neg_pos, abs_of_pos (Real.exp_pos _)]; ring
  have hsqrt_a : Real.sqrt (∑' k, a k ^ 2) = T ^ ((n : ℝ) / 2) * xWeightedNormPi c 2 f := by
    rw [ha_sum.tsum_eq, Real.sqrt_mul (pow_nonneg hT.le n),
      Real.sqrt_sq (xWeightedNormPi_nonneg c 2 f), Real.sqrt_eq_rpow,
      ← Real.rpow_natCast T n, ← Real.rpow_mul hT.le, mul_one_div]
  rw [← hrem_sum.tsum_eq]
  calc (∏ i : Fin n, x i ^ c i) * ‖∑' k, if k ∉ S then term k else 0‖
      ≤ (∏ i : Fin n, x i ^ c i) * ∑' k, ‖if k ∉ S then term k else 0‖ :=
        mul_le_mul_of_nonneg_left
          (norm_tsum_le_tsum_norm (hnorm_term ▸ hab_summ.mul_left _)) hprod_pos.le
    _ = ∑' k, a k * b k := by rw [hnorm_term, tsum_mul_left, ← mul_assoc, hprod_cancel, one_mul]
    _ ≤ Real.sqrt (∑' k, a k ^ 2) * Real.sqrt (∑' k, b k ^ 2) := hab_le
    _ ≤ T ^ ((n : ℝ) / 2) * Real.sqrt C * xWeightedNormPi c 2 f := by
        rw [hsqrt_a, hb_sq, mul_right_comm]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htail) (Real.rpow_nonneg hT.le _))
          (xWeightedNormPi_nonneg c 2 f)

/-- **Cardinal sampling truncation error bound (integer box)**: for `0 < T`, continuous
`hf : IsMellinBandLimitedPi c (Real.pi * T) f` on `mellinPosOrthant n`, `x ∈ mellinPosOrthant n`,
`∀ i, |T * log (x i)| ≤ B`, and `B ≤ (K : ℝ)`, truncating the exponential sampling series to
`[-K, K]^n` incurs `x^c`-weighted pointwise error at most
`T^(n/2) * √(4 * n / (π^2 * (K + 1 - B))) * xWeightedNormPi c 2 f`. -/
theorem IsMellinBandLimitedPi.norm_sub_sampling_sum_nat_le {n : ℕ} {c : Fin n → ℝ} {T B : ℝ}
    {K : ℕ} (hT : 0 < T) {f : (Fin n → ℝ) → ℂ} (hf : IsMellinBandLimitedPi c (Real.pi * T) f)
    (hf_cont : ContinuousOn f (mellinPosOrthant n)) {x : Fin n → ℝ}
    (hx : x ∈ mellinPosOrthant n) (hu : ∀ i : Fin n, |T * Real.log (x i)| ≤ B)
    (hBK : B ≤ (K : ℝ)) :
    (∏ i : Fin n, x i ^ c i) *
      ‖f x - ∑ k ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (-(K : ℤ)) (K : ℤ)),
          f (fun i ↦ Real.exp ((k i : ℝ) / T)) * (mellinLinShift c T k x : ℂ)‖ ≤
      T ^ ((n : ℝ) / 2) * Real.sqrt (4 * (n : ℝ) / (Real.pi ^ 2 * ((K : ℝ) + 1 - B))) *
        xWeightedNormPi c 2 f := by
  let S : Finset (Fin n → ℤ) := Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (-(K : ℤ)) (K : ℤ))
  refine norm_sub_sampling_sum_finset_le hT hf hf_cont hx S ?_
  have hiff : ∀ k : Fin n → ℤ, k ∉ S ↔ ∃ i : Fin n, (K : ℝ) < |(k i : ℝ)| := fun k ↦ by
    have hmem : k ∈ S ↔ ∀ i : Fin n, |(k i : ℝ)| ≤ (K : ℝ) := by
      simp only [S, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
      exact forall_congr' fun _ ↦
        ⟨fun ⟨h1, h2⟩ ↦ ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩,
         fun ⟨h1, h2⟩ ↦ ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩⟩
    rw [hmem]; push Not; rfl
  simpa only [hiff] using tsum_sq_mellinSincPi_sub_tail_nat_le hu hBK

/-- **Cardinal sampling truncation error bound (real threshold)**: for `0 < T`, continuous
`hf : IsMellinBandLimitedPi c (Real.pi * T) f` on `mellinPosOrthant n`, `x ∈ mellinPosOrthant n`,
`∀ i, |T * log (x i)| ≤ B`, and `B < M`, truncating the exponential sampling series to
`[-⌊M⌋, ⌊M⌋]^n` incurs `x^c`-weighted pointwise error at most
`T^(n/2) * √(4 * n / (π^2 * (M - B))) * xWeightedNormPi c 2 f`. -/
theorem IsMellinBandLimitedPi.norm_sub_sampling_sum_le {n : ℕ} {c : Fin n → ℝ} {T B M : ℝ}
    (hT : 0 < T) {f : (Fin n → ℝ) → ℂ} (hf : IsMellinBandLimitedPi c (Real.pi * T) f)
    (hf_cont : ContinuousOn f (mellinPosOrthant n)) {x : Fin n → ℝ}
    (hx : x ∈ mellinPosOrthant n) (hu : ∀ i : Fin n, |T * Real.log (x i)| ≤ B)
    (hM : B < M) :
    (∏ i : Fin n, x i ^ c i) *
      ‖f x - ∑ k ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (-⌊M⌋) ⌊M⌋),
          f (fun i ↦ Real.exp ((k i : ℝ) / T)) * (mellinLinShift c T k x : ℂ)‖ ≤
      T ^ ((n : ℝ) / 2) * Real.sqrt (4 * (n : ℝ) / (Real.pi ^ 2 * (M - B))) *
        xWeightedNormPi c 2 f := by
  let S : Finset (Fin n → ℤ) := Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (-⌊M⌋) ⌊M⌋)
  refine norm_sub_sampling_sum_finset_le hT hf hf_cont hx S ?_
  have hiff : ∀ k : Fin n → ℤ, k ∉ S ↔ ∃ i : Fin n, M < |(k i : ℝ)| := fun k ↦ by
    have hmem : k ∈ S ↔ ∀ i : Fin n, |(k i : ℝ)| ≤ M := by
      simp only [S, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
      exact forall_congr' fun _ ↦ by
        rw [neg_le (a := ⌊M⌋), Int.le_floor, Int.le_floor, Int.cast_neg, neg_le]
    rw [hmem]; push Not; rfl
  simpa only [hiff] using tsum_sq_mellinSincPi_sub_tail_le hu hM

private lemma exp_div_div_pi {n : ℕ} (W : ℝ) (k : Fin n → ℤ) :
    (fun i : Fin n ↦ Real.exp ((k i : ℝ) / (W / Real.pi))) =
      fun i ↦ Real.exp (Real.pi * (k i : ℝ) / W) :=
  funext fun _ ↦ by congr 1; field_simp [Real.pi_ne_zero]

/-- **Nyquist exponential sampling expansion**: for `0 < W` and continuous
`hf : IsMellinBandLimitedPi c W f` on `mellinPosOrthant n`, `f` is reconstructed at rate
`T = W / π` from samples `f (i ↦ exp(π * k_i / W))` against `mellinLinShift c (W / π) k`. -/
theorem IsMellinBandLimitedPi.hasSum_sampling_nyquist {n : ℕ} {c : Fin n → ℝ} {W : ℝ}
    (hW : 0 < W) {f : (Fin n → ℝ) → ℂ} (hf : IsMellinBandLimitedPi c W f)
    (hf_cont : ContinuousOn f (mellinPosOrthant n)) {x : Fin n → ℝ}
    (hx : x ∈ mellinPosOrthant n) :
    HasSum (fun k : Fin n → ℤ ↦
      f (fun i ↦ Real.exp (Real.pi * (k i : ℝ) / W)) *
        (mellinLinShift c (W / Real.pi) k x : ℂ)) (f x) := by
  have hf' : IsMellinBandLimitedPi c (Real.pi * (W / Real.pi)) f := by
    rwa [mul_div_cancel₀ _ Real.pi_ne_zero]
  simpa only [exp_div_div_pi] using hf'.hasSum_sampling (div_pos hW Real.pi_pos) hf_cont hx

/-- **Nyquist Parseval sampling identity**: for `0 < W` and continuous
`hf : IsMellinBandLimitedPi c W f` on `mellinPosOrthant n`, the weighted squared Nyquist samples
along `i ↦ exp(π * k_i / W)` sum to `(W / π)^n * xWeightedNormPi c 2 f ^ 2`. -/
theorem IsMellinBandLimitedPi.hasSum_sampling_norm_sq_nyquist {n : ℕ} {c : Fin n → ℝ} {W : ℝ}
    (hW : 0 < W) {f : (Fin n → ℝ) → ℂ} (hf : IsMellinBandLimitedPi c W f)
    (hf_cont : ContinuousOn f (mellinPosOrthant n)) :
    HasSum (fun k : Fin n → ℤ ↦
      ‖f (fun i ↦ Real.exp (Real.pi * (k i : ℝ) / W))‖ ^ 2 *
        Real.exp (2 * ∑ i : Fin n, Real.pi * c i * (k i : ℝ) / W))
      ((W / Real.pi) ^ n * xWeightedNormPi c 2 f ^ 2) := by
  have hf' : IsMellinBandLimitedPi c (Real.pi * (W / Real.pi)) f := by
    rwa [mul_div_cancel₀ _ Real.pi_ne_zero]
  refine (hf'.hasSum_sampling_norm_sq (div_pos hW Real.pi_pos) hf_cont).congr_fun fun k ↦ ?_
  have hexp : (∑ i : Fin n, c i * (k i : ℝ) / (W / Real.pi)) =
      ∑ i : Fin n, Real.pi * c i * (k i : ℝ) / W :=
    Finset.sum_congr rfl fun _ _ ↦ by field_simp [Real.pi_ne_zero]
  rw [exp_div_div_pi, hexp]

/-- **Nyquist sampling truncation error bound (integer box)**: specialization of
`IsMellinBandLimitedPi.norm_sub_sampling_sum_nat_le` to bandwidth `W > 0` at rate `T = W / π`. -/
theorem IsMellinBandLimitedPi.norm_sub_sampling_sum_nyquist_nat_le {n : ℕ} {c : Fin n → ℝ}
    {W B : ℝ} {K : ℕ} (hW : 0 < W) {f : (Fin n → ℝ) → ℂ} (hf : IsMellinBandLimitedPi c W f)
    (hf_cont : ContinuousOn f (mellinPosOrthant n)) {x : Fin n → ℝ}
    (hx : x ∈ mellinPosOrthant n) (hu : ∀ i : Fin n, |W / Real.pi * Real.log (x i)| ≤ B)
    (hBK : B ≤ (K : ℝ)) :
    (∏ i : Fin n, x i ^ c i) *
      ‖f x - ∑ k ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (-(K : ℤ)) (K : ℤ)),
          f (fun i ↦ Real.exp (Real.pi * (k i : ℝ) / W)) *
            (mellinLinShift c (W / Real.pi) k x : ℂ)‖ ≤
      (W / Real.pi) ^ ((n : ℝ) / 2) *
        Real.sqrt (4 * (n : ℝ) / (Real.pi ^ 2 * ((K : ℝ) + 1 - B))) *
        xWeightedNormPi c 2 f := by
  have hf' : IsMellinBandLimitedPi c (Real.pi * (W / Real.pi)) f := by
    rwa [mul_div_cancel₀ _ Real.pi_ne_zero]
  simpa only [exp_div_div_pi] using
    hf'.norm_sub_sampling_sum_nat_le (div_pos hW Real.pi_pos) hf_cont hx hu hBK

/-- **Oversampled exponential sampling expansion**: for `0 < T`, `W ≤ π * T`, and continuous
`hf : IsMellinBandLimitedPi c W f` on `mellinPosOrthant n`, `f` is reconstructed at rate `T`. -/
theorem IsMellinBandLimitedPi.hasSum_sampling_oversampled {n : ℕ} {c : Fin n → ℝ} {W T : ℝ}
    (hT : 0 < T) (hWT : W ≤ Real.pi * T) {f : (Fin n → ℝ) → ℂ}
    (hf : IsMellinBandLimitedPi c W f) (hf_cont : ContinuousOn f (mellinPosOrthant n))
    {x : Fin n → ℝ} (hx : x ∈ mellinPosOrthant n) :
    HasSum (fun k : Fin n → ℤ ↦
      f (fun i ↦ Real.exp ((k i : ℝ) / T)) * (mellinLinShift c T k x : ℂ)) (f x) :=
  (hf.mono hWT).hasSum_sampling hT hf_cont hx

/-- **Oversampled Parseval frame identity**: for `0 < T`, `W ≤ π * T`, and continuous
`hf : IsMellinBandLimitedPi c W f` on `mellinPosOrthant n`, the weighted squared samples at rate
`T` sum to `T ^ n * xWeightedNormPi c 2 f ^ 2`. -/
theorem IsMellinBandLimitedPi.hasSum_sampling_norm_sq_oversampled {n : ℕ} {c : Fin n → ℝ}
    {W T : ℝ} (hT : 0 < T) (hWT : W ≤ Real.pi * T) {f : (Fin n → ℝ) → ℂ}
    (hf : IsMellinBandLimitedPi c W f) (hf_cont : ContinuousOn f (mellinPosOrthant n)) :
    HasSum (fun k : Fin n → ℤ ↦
      ‖f (fun i ↦ Real.exp ((k i : ℝ) / T))‖ ^ 2 *
        Real.exp (2 * ∑ i : Fin n, c i * (k i : ℝ) / T))
      (T ^ n * xWeightedNormPi c 2 f ^ 2) :=
  (hf.mono hWT).hasSum_sampling_norm_sq hT hf_cont

end ExponentialSampling

/-! ### Non-vacuity and strict-bandwidth witnesses -/

section Witnesses

/-- **Non-vacuity witness for Mellin exponential sampling**: for every `n : ℕ`, `c : Fin n → ℝ`,
and `0 < T`, the oversampled cardinal kernel `f x = mellinLinShift c (T / 2) 0 x` is continuous on
`mellinPosOrthant n`, belongs to `IsMellinBandLimitedPi c (Real.pi * T)`, has strictly positive
`X_c^2` norm, satisfies `f (1, ..., 1) = 1` and `f (e^(1/T), ..., e^(1/T)) ≠ 0`, and satisfies both
the cardinal sampling series and Parseval identity at rate `T`. -/
theorem exists_nontrivial_mellin_sampling_witness {n : ℕ} (c : Fin n → ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ f : (Fin n → ℝ) → ℂ,
      ContinuousOn f (mellinPosOrthant n) ∧
      IsMellinBandLimitedPi c (Real.pi * T) f ∧
      0 < xWeightedNormPi c 2 f ∧
      f (fun _ ↦ 1) = 1 ∧
      f (fun _ ↦ Real.exp (1 / T)) ≠ 0 ∧
      (∀ x ∈ mellinPosOrthant n, HasSum (fun k : Fin n → ℤ ↦
        f (fun i ↦ Real.exp ((k i : ℝ) / T)) * (mellinLinShift c T k x : ℂ)) (f x)) ∧
      HasSum (fun k : Fin n → ℤ ↦
        ‖f (fun i ↦ Real.exp ((k i : ℝ) / T))‖ ^ 2 *
          Real.exp (2 * ∑ i : Fin n, c i * (k i : ℝ) / T))
        (T ^ n * xWeightedNormPi c 2 f ^ 2) := by
  have hT2 : 0 < T / 2 := half_pos hT
  let f : (Fin n → ℝ) → ℂ := fun x ↦ (mellinLinShift c (T / 2) 0 x : ℂ)
  have hf_cont : ContinuousOn f (mellinPosOrthant n) :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_mellinLinShift c (T / 2) 0)
  have hf_bl : IsMellinBandLimitedPi c (Real.pi * T) f :=
    (isMellinBandLimitedPi_mellinLinShift c hT2 0).mono <|
      mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
  have hnorm_pos : 0 < xWeightedNormPi c 2 f := by
    rw [xWeightedNormPi_mellinLinShift c hT2 0]; positivity
  have hf_one : f (fun _ ↦ 1) = 1 := by
    have h1 := mellinLinShift_exp c hT2.ne' (0 : Fin n → ℤ) (0 : Fin n → ℤ)
    simp only [Pi.zero_apply, Int.cast_zero, zero_div, Real.exp_zero, ↓reduceIte] at h1
    exact Complex.ofReal_eq_one.mpr h1
  have hf_exp : f (fun _ ↦ Real.exp (1 / T)) ≠ 0 := by
    refine Complex.ofReal_ne_zero.mpr (ne_of_gt ?_)
    have hx_mem : (fun _ : Fin n ↦ Real.exp (1 / T)) ∈ mellinPosOrthant n :=
      mem_mellinPosOrthant.2 fun _ ↦ Real.exp_pos _
    rw [mellinLinShift_eq_of_mem_mellinPosOrthant c hT2.ne' 0 hx_mem]
    have hprod_pos : 0 < ∏ i : Fin n, (Real.exp (1 / T)) ^ (-c i) :=
      Finset.prod_pos fun _ _ ↦ Real.rpow_pos_of_pos (Real.exp_pos _) _
    have hsinc_pos :
        0 < mellinSincPi (fun _ : Fin n ↦ T / 2 * Real.log (Real.exp (1 / T)) - ((0 : ℤ) : ℝ)) := by
      rw [mellinSincPi_apply]
      refine Finset.prod_pos fun _ _ ↦ ?_
      have harg : Real.pi * (T / 2 * Real.log (Real.exp (1 / T)) - ((0 : ℤ) : ℝ)) =
          Real.pi / 2 := by rw [Real.log_exp, Int.cast_zero, sub_zero]; field_simp [hT.ne']
      rw [harg, Real.sinc_of_ne_zero (by positivity), Real.sin_pi_div_two]; positivity
    exact mul_pos (mul_pos hprod_pos (Real.exp_pos _)) hsinc_pos
  exact ⟨f, hf_cont, hf_bl, hnorm_pos, hf_one, hf_exp,
    fun x hx ↦ hf_bl.hasSum_sampling hT hf_cont hx, hf_bl.hasSum_sampling_norm_sq hT hf_cont⟩

/-- **Sharpness of the `(π * T)` bandwidth for shifted cardinal kernels**: in dimension `n ≥ 1`,
for every `c : Fin n → ℝ`, `0 < T`, `W < π * T`, and `k : Fin n → ℤ`, the cardinal sampling kernel
`mellinLinShift c T k` is **not** `W`-Mellin band-limited. -/
theorem not_isMellinBandLimitedPi_mellinLinShift_strict {n : ℕ} [NeZero n] (c : Fin n → ℝ)
    {T W : ℝ} (hT : 0 < T) (hWT : W < Real.pi * T) (k : Fin n → ℤ) :
    ¬ IsMellinBandLimitedPi c W (fun x ↦ (mellinLinShift c T k x : ℂ)) := by
  let f : (Fin n → ℝ) → ℂ := fun x ↦ (mellinLinShift c T k x : ℂ)
  intro hW
  have hnorm_pos : 0 < xWeightedNormPi c 2 f := by
    rw [xWeightedNormPi_mellinLinShift c hT k]; positivity
  rcases lt_or_ge W 0 with hW_neg | hW_nonneg
  · have hae := ae_mellinMeasurePi_iff.1 (hW.ae_eq_zero_of_lt_zero hW_neg)
    rw [xWeightedNormPi_congr_ae 2 hae, xWeightedNormPi_zero] at hnorm_pos
    exact lt_irrefl 0 hnorm_pos
  · have hf_cont := Complex.continuous_ofReal.comp_continuousOn (continuousOn_mellinLinShift c T k)
    have hbd := hW.norm_apply_le hW_nonneg hf_cont (expGridPt T k).2
    have hlhs : ‖f (expGridPt T k).1‖ = 1 := by
      dsimp only [f, expGridPt]; rw [mellinLinShift_exp c hT.ne' k k]; simp
    rw [hlhs, prod_expGridPt_neg c T k, xWeightedNormPi_mellinLinShift c hT k] at hbd
    let S : ℝ := ∑ i : Fin n, c i * (k i : ℝ) / T
    have hrhs_eq :
        (W / Real.pi) ^ ((n : ℝ) / 2) * Real.exp (-S) * (T ^ (-(n : ℝ) / 2) * Real.exp S) =
          (W / (Real.pi * T)) ^ ((n : ℝ) / 2) := by
      rw [mul_mul_mul_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, neg_div,
        Real.rpow_neg hT.le, ← Real.inv_rpow hT.le,
        ← Real.mul_rpow (div_nonneg hW_nonneg Real.pi_pos.le) (inv_nonneg.2 hT.le)]
      congr 1; ring
    change (1 : ℝ) ≤
      (W / Real.pi) ^ ((n : ℝ) / 2) * Real.exp (-S) * (T ^ (-(n : ℝ) / 2) * Real.exp S) at hbd
    rw [hrhs_eq] at hbd
    have hn : 0 < n := NeZero.pos n
    linarith [Real.rpow_lt_one (div_nonneg hW_nonneg (mul_pos Real.pi_pos hT).le)
      ((div_lt_one (mul_pos Real.pi_pos hT)).2 hWT) (show 0 < (n : ℝ) / 2 by positivity)]

end Witnesses

end MeasureTheory
