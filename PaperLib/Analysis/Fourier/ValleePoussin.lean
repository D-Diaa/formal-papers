module

public import PaperLib.Analysis.Fourier.Summability.Convergence
public import PaperLib.Analysis.Holder.Periodic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.MetricSpace.Holder

/-!
# De la Vallée Poussin Kernels, Fejér–Jackson Estimates, and Double Abel Summation

This module develops the harmonic-analysis kernel machinery underlying discrete operator-valued
Fourier multipliers on `2π`-periodic Banach-valued Hölder spaces
`TauCeti.PeriodicHolderSpace (2 * Real.pi) β E`:

1. **De la Vallée Poussin kernel and dyadic partition of unity**:
   `AddCircle.valleePoussinKernel N = 2 K_{2N} - K_N`, its trapezoidal Fourier symbol
   `AddCircle.valleePoussinWeight`, the piecewise-linear dyadic weights `AddCircle.dyadicWeight`,
   the unit Haar `L¹` norm of the Fejér kernel, and the uniform `L¹` bound `≤ 3` for `V_N`.
2. **Fejér–Jackson approximation estimate**:
   exact `β`-moment bound `TauCeti.fejer_rpow_moment_le` and quantitative `O(N^{-β})` Cesàro–Fejér
   approximation `TauCeti.norm_sub_circleCesaroMean_le` on `PeriodicHolderSpace (2 * Real.pi) β E`
   for `β < 1`.
3. **Double Abel summation and uniform `L¹` operator-kernel bounds**:
   unnormalized Fejér sums `AddCircle.circleFejerSum`, centered second differences
   `AddCircle.centeredDiff2`, double summation by parts with modulated de la Vallée Poussin
   projection `AddCircle.integral_norm_oneSided_trigPoly_le`, and uniform `L¹` bounds
   `AddCircle.integral_norm_dyadicKernel_le` and `AddCircle.integral_norm_dyadicDerivKernel_le`
   under discrete Mikhlin conditions.

## Main declarations

* `AddCircle.valleePoussinKernel`, `AddCircle.valleePoussinWeight`, `AddCircle.dyadicWeight`:
  the de la Vallée Poussin kernel `V_N = 2 K_{2N} - K_N`, its trapezoidal Fourier symbol, and the
  piecewise-linear dyadic partition of unity `φ_j` on `ℤ`.
* `AddCircle.integral_norm_circleFejerKernel`, `AddCircle.integral_norm_valleePoussinKernel_le`:
  unit `L¹` norm of the Fejér kernel and uniform `L¹` bound `≤ 3` for `V_N`.
* `TauCeti.fejer_rpow_moment_le`, `TauCeti.norm_sub_circleCesaroMean_le`:
  exact `β`-moment bound and quantitative Fejér–Jackson estimate `O(N^{-β})` on
  `PeriodicHolderSpace (2 * Real.pi) β E` (`β < 1`).
* `AddCircle.circleFejerSum`, `AddCircle.centeredDiff2`,
  `AddCircle.sum_even_fourier_eq_sum_fejerSum`, `AddCircle.integral_norm_oneSided_trigPoly_le`,
  `AddCircle.integral_norm_dyadicKernel_local_le`, `AddCircle.integral_norm_dyadicKernel_le`,
  `AddCircle.integral_norm_dyadicDerivKernel_le`: double Abel summation and uniform `L¹`
  dyadic kernel bounds.
* `AddCircle.dyadicWeight_witness_nonzero`, `AddCircle.dyadicWeight_witness_zero`: concrete
  positive and negative witnesses for the dyadic partition weights.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal ENNReal Finset

/-! ### 1. De la Vallée Poussin Kernel and Dyadic Partition of Unity -/

namespace AddCircle

section ValleePoussin
variable {T : ℝ}

/-- The **de la Vallée Poussin kernel** `V_N^T = 2 K_{2N}^T - K_N^T` (`0` at `N = 0`). -/
def valleePoussinKernel (N : ℕ) (x : AddCircle T) : ℂ :=
  2 * circleFejerKernel (2 * N) x - circleFejerKernel N x

theorem valleePoussinKernel_def (N : ℕ) :
    valleePoussinKernel (T := T) N =
      fun x ↦ 2 * circleFejerKernel (2 * N) x - circleFejerKernel N x := by rfl

@[simp, grind =] theorem valleePoussinKernel_apply (N : ℕ) (x : AddCircle T) :
    valleePoussinKernel N x = 2 * circleFejerKernel (2 * N) x - circleFejerKernel N x := by rfl

theorem valleePoussinKernel_zero_left (x : AddCircle T) :
    valleePoussinKernel 0 x = 0 := by simp [valleePoussinKernel]

@[fun_prop] theorem continuous_valleePoussinKernel (N : ℕ) :
    Continuous (valleePoussinKernel (T := T) N) := by rw [valleePoussinKernel_def]; fun_prop

/-- Exact real Fourier symbol `v_N(k)` of the de la Vallée Poussin kernel `V_N^T`. -/
def valleePoussinWeight (N : ℕ) (k : ℤ) : ℝ :=
  if N = 0 then 0
  else 2 * max 0 (1 - |(k : ℝ)| / (2 * (N : ℝ))) - max 0 (1 - |(k : ℝ)| / (N : ℝ))

theorem valleePoussinWeight_def (N : ℕ) (k : ℤ) :
    valleePoussinWeight N k = if N = 0 then 0
      else 2 * max 0 (1 - |(k : ℝ)| / (2 * (N : ℝ))) - max 0 (1 - |(k : ℝ)| / (N : ℝ)) := by rfl

@[simp, grind =] theorem valleePoussinWeight_zero (k : ℤ) : valleePoussinWeight 0 k = 0 := by
  simp [valleePoussinWeight]

@[simp, grind =] theorem valleePoussinWeight_neg (N : ℕ) (k : ℤ) :
    valleePoussinWeight N (-k) = valleePoussinWeight N k := by simp [valleePoussinWeight, abs_neg]

theorem valleePoussinWeight_of_abs_le {N : ℕ} (hN : 0 < N) {k : ℤ} (hk : |(k : ℝ)| ≤ N) :
    valleePoussinWeight N k = 1 := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 : |(k : ℝ)| / (2 * (N : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have h2 : |(k : ℝ)| / (N : ℝ) ≤ 1 := (div_le_one hNp).mpr hk
  simp only [valleePoussinWeight, hN.ne', ↓reduceIte,
    max_eq_right (sub_nonneg.mpr h1), max_eq_right (sub_nonneg.mpr h2)]
  field_simp [hNp.ne']; ring

theorem valleePoussinWeight_of_le_abs_le {N : ℕ} (hN : 0 < N) {k : ℤ}
    (hk1 : (N : ℝ) ≤ |(k : ℝ)|) (hk2 : |(k : ℝ)| ≤ 2 * N) :
    valleePoussinWeight N k = 2 - |(k : ℝ)| / N := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 : |(k : ℝ)| / (2 * (N : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr hk2
  have h2 : 1 ≤ |(k : ℝ)| / (N : ℝ) := (one_le_div hNp).mpr hk1
  simp only [valleePoussinWeight, hN.ne', ↓reduceIte,
    max_eq_right (sub_nonneg.mpr h1), max_eq_left (sub_nonpos.mpr h2), sub_zero]
  field_simp [hNp.ne']

theorem valleePoussinWeight_of_two_mul_le_abs (N : ℕ) {k : ℤ} (hk : 2 * (N : ℝ) ≤ |(k : ℝ)|) :
    valleePoussinWeight N k = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 : 1 ≤ |(k : ℝ)| / (2 * (N : ℝ)) := (one_le_div (by positivity)).mpr hk
  have h2 : 1 ≤ |(k : ℝ)| / (N : ℝ) := (one_le_div hNp).mpr (by linarith)
  simp only [valleePoussinWeight, hN.ne', ↓reduceIte,
    max_eq_left (sub_nonpos.mpr h1), max_eq_left (sub_nonpos.mpr h2), mul_zero, sub_self]

theorem valleePoussinWeight_mem_Icc (N : ℕ) (k : ℤ) :
    0 ≤ valleePoussinWeight N k ∧ valleePoussinWeight N k ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rcases le_total |(k : ℝ)| N with h1 | h1
  · rw [valleePoussinWeight_of_abs_le hN h1]; norm_num
  · rcases le_total |(k : ℝ)| (2 * N) with h2 | h2
    · rw [valleePoussinWeight_of_le_abs_le hN h1 h2]
      exact ⟨by linarith [(div_le_iff₀ hNp).mpr (by linarith : |(k : ℝ)| ≤ 2 * N)],
        by linarith [(one_le_div hNp).mpr h1]⟩
    · rw [valleePoussinWeight_of_two_mul_le_abs N h2]; norm_num

variable [hT : Fact (0 < T)]

/-- Unit Haar `L¹` norm of `AddCircle.circleFejerKernel N` for `0 < N`. -/
theorem integral_norm_circleFejerKernel {N : ℕ} (hN : 0 < N) :
    ∫ x : AddCircle T, ‖circleFejerKernel N x‖ ∂haarAddCircle = 1 := by
  have hnorm (x : AddCircle T) : ‖circleFejerKernel N x‖ = (circleFejerKernel N x).re := by
    conv_lhs => rw [← ofReal_re_circleFejerKernel (T := T) N x]
    rw [Complex.norm_real, Real.norm_of_nonneg (circleFejerKernel_re_nonneg N x)]
  simp_rw [hnorm]
  have hint : Integrable (circleFejerKernel (T := T) N) haarAddCircle :=
    (continuous_circleFejerKernel N).integrable_of_hasCompactSupport (.of_compactSpace _)
  simpa using (Complex.reCLM.integral_comp_comm hint).trans
    (by rw [integral_circleFejerKernel hN, Complex.reCLM_apply, Complex.one_re])

/-- Exact Fourier coefficients of `AddCircle.valleePoussinKernel N`. -/
theorem fourierCoeff_valleePoussinKernel (N : ℕ) (k : ℤ) :
    fourierCoeff (valleePoussinKernel (T := T) N) k = (valleePoussinWeight N k : ℂ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [fourierCoeff]
  have h1 : Integrable (fun x : AddCircle T ↦
      fourier (-k) x • ((2 : ℂ) * circleFejerKernel (2 * N) x)) haarAddCircle :=
    ((fourier (-k)).continuous.smul (continuous_const.mul
      (continuous_circleFejerKernel _))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h2 : Integrable (fun x : AddCircle T ↦
      fourier (-k) x • circleFejerKernel N x) haarAddCircle :=
    ((fourier (-k)).continuous.smul
      (continuous_circleFejerKernel _)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hfc : fourierCoeff (valleePoussinKernel (T := T) N) k =
      (2 : ℂ) * fourierCoeff (circleFejerKernel (T := T) (2 * N)) k -
      fourierCoeff (circleFejerKernel (T := T) N) k := by
    simp only [fourierCoeff, valleePoussinKernel_apply, smul_sub]
    rw [integral_sub h1 h2]; congr 1
    rw [show (fun x : AddCircle T ↦ fourier (-k) x • ((2 : ℂ) * circleFejerKernel (2 * N) x)) =
        fun x ↦ (2 : ℂ) * (fourier (-k) x • circleFejerKernel (2 * N) x) from
      funext fun x ↦ by simp [smul_eq_mul]; ring, integral_const_mul]
  rw [hfc, fourierCoeff_circleFejerKernel (by omega) k, fourierCoeff_circleFejerKernel hN k]
  simp only [valleePoussinWeight, hN.ne', ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]; push_cast; rfl

/-- Uniform `L¹` norm bound `∫ ‖V_N^T‖ ≤ 3` for all `N : ℕ`. -/
theorem integral_norm_valleePoussinKernel_le (N : ℕ) :
    ∫ x : AddCircle T, ‖valleePoussinKernel (T := T) N x‖ ∂haarAddCircle ≤ 3 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [valleePoussinKernel]
  have h1 : Integrable (fun x : AddCircle T ↦ 2 * ‖circleFejerKernel (2 * N) x‖) haarAddCircle :=
    ((continuous_circleFejerKernel (2 * N)).norm.integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul 2
  have h2 : Integrable (fun x : AddCircle T ↦ ‖circleFejerKernel N x‖) haarAddCircle :=
    (continuous_circleFejerKernel N).norm.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) (h1.add h2)
    (Eventually.of_forall fun x ↦ (norm_sub_le _ _).trans (by
      change ‖2 * circleFejerKernel (2 * N) x‖ + ‖circleFejerKernel N x‖ ≤ _
      rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]; rfl))).trans_eq ?_
  change ∫ x : AddCircle T, (2 * ‖circleFejerKernel (2 * N) x‖ +
    ‖circleFejerKernel N x‖) ∂haarAddCircle = 3
  rw [integral_add h1 h2, integral_const_mul, integral_norm_circleFejerKernel (by omega),
    integral_norm_circleFejerKernel hN]; norm_num

end ValleePoussin

section DyadicWeights

/-- Dyadic piecewise-linear partition-of-unity weight `φ_j(k)` on `ℤ`:
`φ_0 = v_1`, and `φ_j = v_{2^j} - v_{2^{j-1}}` for `j ≥ 1`. -/
def dyadicWeight (j : ℕ) (k : ℤ) : ℝ :=
  if j = 0 then valleePoussinWeight 1 k
  else valleePoussinWeight (2 ^ j) k - valleePoussinWeight (2 ^ (j - 1)) k

theorem dyadicWeight_def (j : ℕ) (k : ℤ) :
    dyadicWeight j k = if j = 0 then valleePoussinWeight 1 k
      else valleePoussinWeight (2 ^ j) k - valleePoussinWeight (2 ^ (j - 1)) k := by rfl

@[simp, grind =] theorem dyadicWeight_neg (j : ℕ) (k : ℤ) :
    dyadicWeight j (-k) = dyadicWeight j k := by simp [dyadicWeight]

theorem dyadicWeight_zero (k : ℤ) : dyadicWeight 0 k = if |k| ≤ 1 then 1 else 0 := by
  simp only [dyadicWeight, ↓reduceIte]; split_ifs with hk
  · exact valleePoussinWeight_of_abs_le Nat.one_pos (by exact_mod_cast hk)
  · exact valleePoussinWeight_of_two_mul_le_abs 1
      (by simpa using (by exact_mod_cast (by omega : (2 : ℤ) ≤ |k|) : (2 : ℝ) ≤ |(k : ℝ)|))

theorem sum_dyadicWeight (J : ℕ) (k : ℤ) :
    ∑ j ∈ Finset.range (J + 1), dyadicWeight j k = valleePoussinWeight (2 ^ J) k := by
  induction J with
  | zero => simp [dyadicWeight]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [dyadicWeight, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; ring

theorem sum_dyadicWeight_eq_one {J : ℕ} {k : ℤ} (hk : |(k : ℝ)| ≤ (2 ^ J : ℕ)) :
    ∑ j ∈ Finset.range (J + 1), dyadicWeight j k = 1 := by
  rw [sum_dyadicWeight]; exact valleePoussinWeight_of_abs_le (by positivity) hk

theorem dyadicWeight_eq_zero_of_abs_le {j : ℕ} (hj : 1 ≤ j) {k : ℤ}
    (hk : |(k : ℝ)| ≤ (2 ^ (j - 1) : ℕ)) : dyadicWeight j k = 0 := by
  have hj0 : j ≠ 0 := by omega
  have hle : (2 ^ (j - 1) : ℝ) ≤ (2 ^ j : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : j - 1 ≤ j)
  simp [dyadicWeight, hj0,
    valleePoussinWeight_of_abs_le (N := 2 ^ j) (by positivity) (by push_cast at hk ⊢; linarith),
    valleePoussinWeight_of_abs_le (N := 2 ^ (j - 1)) (by positivity) (by simpa using hk)]

theorem dyadicWeight_eq_zero_of_abs_ge {j : ℕ} (hj : 1 ≤ j) {k : ℤ}
    (hk : ((2 ^ (j + 1) : ℕ) : ℝ) ≤ |(k : ℝ)|) : dyadicWeight j k = 0 := by
  have hj0 : j ≠ 0 := by omega
  have h1 : 2 * ((2 ^ j : ℕ) : ℝ) = ((2 ^ (j + 1) : ℕ) : ℝ) := by push_cast; ring
  have h2 : 2 * ((2 ^ (j - 1) : ℕ) : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by
    exact_mod_cast (by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : j - 1 ≤ j)
      calc 2 * 2 ^ (j - 1) ≤ 2 * 2 ^ j := Nat.mul_le_mul_left 2 this
        _ = 2 ^ (j + 1) := by ring)
  simp [dyadicWeight, hj0, valleePoussinWeight_of_two_mul_le_abs (2 ^ j) (by linarith),
    valleePoussinWeight_of_two_mul_le_abs (2 ^ (j - 1)) (by linarith)]

theorem dyadicWeight_succ_rising (r : ℕ) {k : ℤ}
    (hk1 : (2 ^ r : ℝ) ≤ |(k : ℝ)|) (hk2 : |(k : ℝ)| ≤ 2 * (2 ^ r : ℝ)) :
    dyadicWeight (r + 1) k = |(k : ℝ)| / (2 ^ r : ℝ) - 1 := by
  have hpow : ((2 ^ (r + 1) : ℕ) : ℝ) = 2 * (2 ^ r : ℝ) := by push_cast; ring
  have h1 := valleePoussinWeight_of_abs_le (N := 2 ^ (r + 1)) (by positivity) (hpow ▸ hk2)
  have h2 := valleePoussinWeight_of_le_abs_le (N := 2 ^ r) (by positivity)
    (by simpa using hk1) (by simpa using hk2)
  simp only [dyadicWeight, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, h1]
  rw [h2]; push_cast; ring

theorem dyadicWeight_succ_falling (r : ℕ) {k : ℤ}
    (hk1 : 2 * (2 ^ r : ℝ) ≤ |(k : ℝ)|) (hk2 : |(k : ℝ)| ≤ 4 * (2 ^ r : ℝ)) :
    dyadicWeight (r + 1) k = 2 - |(k : ℝ)| / (2 * (2 ^ r : ℝ)) := by
  have hpow : ((2 ^ (r + 1) : ℕ) : ℝ) = 2 * (2 ^ r : ℝ) := by push_cast; ring
  have h1 := valleePoussinWeight_of_le_abs_le (N := 2 ^ (r + 1)) (by positivity) (k := k)
    (by rw [hpow]; exact hk1) (by rw [hpow]; linarith)
  rw [hpow] at h1
  have h2 := valleePoussinWeight_of_two_mul_le_abs (2 ^ r) (by push_cast; exact hk1)
  simp only [dyadicWeight, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, h1, h2, sub_zero]

theorem dyadicWeight_mem_Icc (j : ℕ) (k : ℤ) : 0 ≤ dyadicWeight j k ∧ dyadicWeight j k ≤ 1 := by
  rcases j with _ | r
  · rw [dyadicWeight_zero]; split_ifs <;> norm_num
  refine ⟨?_, by
    simp only [dyadicWeight, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    linarith [(valleePoussinWeight_mem_Icc (2 ^ (r + 1)) k).2,
      (valleePoussinWeight_mem_Icc (2 ^ r) k).1]⟩
  have hN : (0 : ℝ) < (2 ^ r : ℝ) := by positivity
  rcases le_total |(k : ℝ)| (2 ^ r : ℝ) with h1 | h1
  · rw [dyadicWeight_eq_zero_of_abs_le (by omega) (by simpa using h1)]
  · rcases le_total |(k : ℝ)| (2 * (2 ^ r : ℝ)) with h2 | h2
    · rw [dyadicWeight_succ_rising r h1 h2]; linarith [(one_le_div hN).mpr h1]
    · rcases le_total |(k : ℝ)| (4 * (2 ^ r : ℝ)) with h3 | h3
      · rw [dyadicWeight_succ_falling r h2 h3]
        have hdiv : |(k : ℝ)| / (2 * (2 ^ r : ℝ)) ≤ 2 :=
          (div_le_iff₀ (by positivity)).mpr (by linarith)
        linarith
      · rw [dyadicWeight_eq_zero_of_abs_ge (by omega)
          (by push_cast; linarith [show (2 : ℝ) ^ (r + 1 + 1) = 4 * (2 : ℝ) ^ r by ring])]

private theorem dyadicWeight_succ_sub_eq (r n : ℕ) :
    dyadicWeight (r + 1) ((n : ℤ) + 1) - dyadicWeight (r + 1) (n : ℤ) =
      if n < 2 ^ r then 0 else if n < 2 * 2 ^ r then (2 ^ r : ℝ)⁻¹
      else if n < 4 * 2 ^ r then -(2 * (2 ^ r : ℝ))⁻¹ else 0 := by
  have hNp : (0 : ℝ) < (2 ^ r : ℝ) := by positivity
  have habs (u : ℕ) : |((u : ℤ) : ℝ)| = (u : ℝ) := by
    rw [Int.cast_natCast]; exact abs_of_nonneg (Nat.cast_nonneg u)
  have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
  have hpow4 : 2 ^ (r + 1 + 1) = 4 * 2 ^ r := by ring
  split_ifs with h1 h2 h3
  · rw [dyadicWeight_eq_zero_of_abs_le (by omega)
      (by rw [← hcast, habs]; exact_mod_cast (by omega : n + 1 ≤ 2 ^ r)),
      dyadicWeight_eq_zero_of_abs_le (by omega)
      (by rw [habs]; exact_mod_cast (by omega : n ≤ 2 ^ r)), sub_self]
  · rw [← hcast, dyadicWeight_succ_rising r
        (by rw [habs]; exact_mod_cast (by omega : 2 ^ r ≤ n + 1))
        (by rw [habs]; exact_mod_cast (by omega : n + 1 ≤ 2 * 2 ^ r)),
      dyadicWeight_succ_rising r (by rw [habs]; exact_mod_cast (by omega : 2 ^ r ≤ n))
        (by rw [habs]; exact_mod_cast (by omega : n ≤ 2 * 2 ^ r)), habs, habs]
    push_cast; field_simp [hNp.ne']; ring
  · rw [← hcast, dyadicWeight_succ_falling r
        (by rw [habs]; exact_mod_cast (by omega : 2 * 2 ^ r ≤ n + 1))
        (by rw [habs]; exact_mod_cast (by omega : n + 1 ≤ 4 * 2 ^ r)),
      dyadicWeight_succ_falling r (by rw [habs]; exact_mod_cast (by omega : 2 * 2 ^ r ≤ n))
        (by rw [habs]; exact_mod_cast (by omega : n ≤ 4 * 2 ^ r)), habs, habs]
    push_cast; field_simp [hNp.ne']; ring
  · rw [dyadicWeight_eq_zero_of_abs_ge (by omega)
      (by rw [← hcast, habs]; exact_mod_cast (by omega : 2 ^ (r + 1 + 1) ≤ n + 1)),
      dyadicWeight_eq_zero_of_abs_ge (by omega)
      (by rw [habs]; exact_mod_cast (by omega : 2 ^ (r + 1 + 1) ≤ n)), sub_self]

private theorem dyadicWeight_succ_sub_le (r n : ℕ) :
    |dyadicWeight (r + 1) ((n : ℤ) + 1) - dyadicWeight (r + 1) (n : ℤ)| ≤ (2 ^ r : ℝ)⁻¹ := by
  have hNp : (0 : ℝ) < (2 ^ r : ℝ) := by positivity
  rw [dyadicWeight_succ_sub_eq]; split_ifs
  · rw [abs_zero]; positivity
  · rw [abs_of_pos (inv_pos.mpr hNp)]
  · rw [abs_neg, abs_of_pos (by positivity)]; exact inv_anti₀ hNp (by linarith)
  · rw [abs_zero]; positivity

private theorem dyadicWeight_succ_diff2 (r : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    dyadicWeight (r + 1) ((m : ℤ) + 1) - 2 * dyadicWeight (r + 1) (m : ℤ) +
        dyadicWeight (r + 1) ((m : ℤ) - 1) =
      if m = 2 ^ r then (2 ^ r : ℝ)⁻¹ else if m = 2 * 2 ^ r then -(3 / (2 * (2 ^ r : ℝ)))
      else if m = 4 * 2 ^ r then (2 * (2 ^ r : ℝ))⁻¹ else 0 := by
  have hNp : (0 : ℝ) < (2 ^ r : ℝ) := by positivity
  have hN1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have hprev : ((m - 1 : ℕ) : ℤ) + 1 = (m : ℤ) ∧ ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
  rw [show dyadicWeight (r + 1) ((m : ℤ) + 1) - 2 * dyadicWeight (r + 1) (m : ℤ) +
      dyadicWeight (r + 1) ((m : ℤ) - 1) =
      (dyadicWeight (r + 1) ((m : ℤ) + 1) - dyadicWeight (r + 1) (m : ℤ)) -
      (dyadicWeight (r + 1) (((m - 1 : ℕ) : ℤ) + 1) -
        dyadicWeight (r + 1) ((m - 1 : ℕ) : ℤ)) by rw [hprev.1, hprev.2]; ring,
    dyadicWeight_succ_sub_eq r m, dyadicWeight_succ_sub_eq r (m - 1)]
  split_ifs <;> first | omega | (field_simp [hNp.ne']; ring)

end DyadicWeights
end AddCircle

/-! ### 2. Fejér–Jackson Approximation Estimate on `PeriodicHolderSpace` -/

namespace TauCeti

private theorem normedSpace_real_eq_complexToReal' {E : Type*} [NormedAddCommGroup E]
    [instR : NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] :
    instR = NormedSpace.complexToReal := by
  ext r x; change r • x = (r : ℂ) • x
  rw [← smul_one_smul ℂ r x, Complex.real_smul, mul_one]

section FejerJackson
local instance factTwoPiMul : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private theorem circleFejerKernel_re_le_of_pos {N : ℕ} (hN : 0 < N) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ Real.pi) :
    (AddCircle.circleFejerKernel (T := 2 * Real.pi) N (s : AddCircle (2 * Real.pi))).re ≤
      Real.pi ^ 2 / ((N : ℝ) * s ^ 2) := by
  have hsin_ge : s / Real.pi ≤ Real.sin (s / 2) := by
    simpa only [show 2 / Real.pi * (s / 2) = s / Real.pi by field_simp [Real.pi_ne_zero]] using
      Real.mul_le_sin (by linarith : 0 ≤ s / 2) (by linarith : s / 2 ≤ Real.pi / 2)
  have hsin_sq : (s / Real.pi) ^ 2 ≤ Real.sin (Real.pi * s / (2 * Real.pi)) ^ 2 := by
    rw [show Real.pi * s / (2 * Real.pi) = s / 2 by field_simp [Real.pi_ne_zero]]
    exact pow_le_pow_left₀ (by positivity) hsin_ge 2
  have hid := congrArg Complex.re
    (AddCircle.mul_sin_sq_circleFejerKernel_coe (T := 2 * Real.pi) N s)
  rw [← AddCircle.ofReal_re_circleFejerKernel, ← Complex.ofReal_mul,
    Complex.ofReal_re, Complex.ofReal_re] at hid
  have hle : (N : ℝ) * (s / Real.pi) ^ 2 *
      (AddCircle.circleFejerKernel (T := 2 * Real.pi) N (s : AddCircle (2 * Real.pi))).re ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsin_sq (Nat.cast_nonneg N))
      (AddCircle.circleFejerKernel_re_nonneg N _)).trans (hid.trans_le (Real.sin_sq_le_one _))
  rw [le_div_iff₀ (by positivity),
    show (AddCircle.circleFejerKernel (T := 2 * Real.pi) N (s : AddCircle (2 * Real.pi))).re *
      ((N : ℝ) * s ^ 2) = ((N : ℝ) * (s / Real.pi) ^ 2 *
        (AddCircle.circleFejerKernel (T := 2 * Real.pi) N (s : AddCircle (2 * Real.pi))).re) *
        Real.pi ^ 2 by field_simp [Real.pi_ne_zero]]
  exact mul_le_of_le_one_left (sq_nonneg Real.pi) hle

private theorem integral_even_symm {f : ℝ → ℝ} (hf : Continuous f) (heven : ∀ s, f (-s) = f s)
    (a : ℝ) : ∫ s in (-a)..a, f s = 2 * ∫ s in (0 : ℝ)..a, f s := by
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (-a) 0) (hf.intervalIntegrable (μ := volume) 0 a)).symm
  have hneg : ∫ s in (-a)..(0 : ℝ), f s = ∫ s in (0 : ℝ)..a, f s := by
    have hcomp := intervalIntegral.integral_comp_neg f (a := (0 : ℝ)) (b := a)
    rw [neg_zero] at hcomp; simpa [heven] using hcomp.symm
  linarith

private theorem integral_rpow_pos {a b r : ℝ} (ha : 0 < a) (hab : a ≤ b) (hr : r + 1 ≠ 0) :
    ∫ s in a..b, s ^ r = (b ^ (r + 1) - a ^ (r + 1)) / (r + 1) := by
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun s : ℝ ↦ s ^ (r + 1) / (r + 1)) (x ^ r) x := fun x hx ↦ by
    rw [uIcc_of_le hab] at hx
    have h := (Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le ha hx.1).ne')
      (p := r + 1)).div_const (r + 1)
    convert h using 1; rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hr]
  have hint : IntervalIntegrable (fun s : ℝ ↦ s ^ r) volume a b :=
    (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (by
      rw [uIcc_of_le hab] at hx; exact (lt_of_lt_of_le ha hx.1).ne')).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_div]

/-- Exact `β`-moment bound for the Fejér kernel (`β < 1`, `0 < N`):
`(2π)⁻¹ ∫_{-π}^π (K_N(s)).re * |s|^β ≤ (1 + π / (1 - β)) * N^(-β)`. -/
theorem fejer_rpow_moment_le {β : ℝ≥0} (hβ1 : β < 1) {N : ℕ} (hN : 0 < N) :
    (2 * Real.pi)⁻¹ * ∫ s in (-Real.pi)..Real.pi,
      (AddCircle.circleFejerKernel (T := 2 * Real.pi) N (s : AddCircle (2 * Real.pi))).re *
        |s| ^ (β : ℝ) ≤ (1 + Real.pi / (1 - (β : ℝ))) * (N : ℝ) ^ (-(β : ℝ)) := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNinv_pos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr hNp
  have hNinv_le : (N : ℝ)⁻¹ ≤ Real.pi :=
    (inv_le_one_of_one_le₀ (by exact_mod_cast hN)).trans (by linarith [Real.two_le_pi])
  set K : ℝ → ℝ := fun s ↦
    (AddCircle.circleFejerKernel (T := 2 * Real.pi) N (s : AddCircle (2 * Real.pi))).re
  have hK_cont : Continuous K :=
    Complex.continuous_re.comp ((AddCircle.continuous_circleFejerKernel N).comp
      (AddCircle.continuous_mk' _))
  have hK_nn (s : ℝ) : 0 ≤ K s := AddCircle.circleFejerKernel_re_nonneg N _
  have hK_even (s : ℝ) : K (-s) = K s := by
    simp only [K, QuotientAddGroup.mk_neg, AddCircle.circleFejerKernel_neg]
  have hK_int : (2 * Real.pi)⁻¹ * ∫ s in (-Real.pi)..Real.pi, K s = 1 := by
    have h1 := AddCircle.integral_circleFejerKernel (T := 2 * Real.pi) hN
    rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage _ (-Real.pi),
      show -Real.pi + 2 * Real.pi = Real.pi by ring] at h1
    have hre := congrArg Complex.re h1
    simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.one_re] at hre
    have hKc : Continuous (fun s : ℝ ↦
        AddCircle.circleFejerKernel (T := 2 * Real.pi) N (s : AddCircle (2 * Real.pi))) :=
      (AddCircle.continuous_circleFejerKernel N).comp (AddCircle.continuous_mk' _)
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm
      (hKc.intervalIntegrable (μ := volume) (-Real.pi) Real.pi)
    change (2 * Real.pi)⁻¹ * ∫ s in (-Real.pi)..Real.pi, Complex.reCLM _ = 1
    rw [hcomm, Complex.reCLM_apply]; exact hre
  have hcont_f : Continuous (fun s : ℝ ↦ K s * |s| ^ (β : ℝ)) :=
    hK_cont.mul (continuous_abs.rpow_const fun _ ↦ Or.inr β.coe_nonneg)
  have hhalf_K : Real.pi⁻¹ * ∫ s in (0 : ℝ)..Real.pi, K s = 1 := by
    rw [integral_even_symm hK_cont hK_even Real.pi] at hK_int
    field_simp [Real.pi_ne_zero] at hK_int ⊢; linarith
  have hpart1 : Real.pi⁻¹ * ∫ s in (0 : ℝ)..(N : ℝ)⁻¹, K s * |s| ^ (β : ℝ) ≤
      (N : ℝ) ^ (-(β : ℝ)) := by
    have h1 : ∫ s in (0 : ℝ)..(N : ℝ)⁻¹, K s * |s| ^ (β : ℝ) ≤
        ∫ s in (0 : ℝ)..(N : ℝ)⁻¹, K s * (N : ℝ) ^ (-(β : ℝ)) :=
      intervalIntegral.integral_mono_on hNinv_pos.le
        (hcont_f.intervalIntegrable (μ := volume) _ _)
        ((hK_cont.mul continuous_const).intervalIntegrable (μ := volume) _ _) fun s hs ↦
        mul_le_mul_of_nonneg_left (by
          rw [abs_of_nonneg hs.1, Real.rpow_neg hNp.le, ← Real.inv_rpow hNp.le]
          exact Real.rpow_le_rpow hs.1 hs.2 β.coe_nonneg) (hK_nn s)
    have h2 : ∫ s in (0 : ℝ)..(N : ℝ)⁻¹, K s ≤ ∫ s in (0 : ℝ)..Real.pi, K s := by
      have htail : 0 ≤ ∫ s in (N : ℝ)⁻¹..Real.pi, K s :=
        intervalIntegral.integral_nonneg hNinv_le fun s _ ↦ hK_nn s
      linarith [(intervalIntegral.integral_add_adjacent_intervals
        (hK_cont.intervalIntegrable (μ := volume) 0 (N : ℝ)⁻¹)
        (hK_cont.intervalIntegrable (μ := volume) (N : ℝ)⁻¹ Real.pi)).symm]
    calc Real.pi⁻¹ * ∫ s in (0 : ℝ)..(N : ℝ)⁻¹, K s * |s| ^ (β : ℝ)
        ≤ Real.pi⁻¹ * ∫ s in (0 : ℝ)..(N : ℝ)⁻¹, K s * (N : ℝ) ^ (-(β : ℝ)) := by gcongr
      _ = (Real.pi⁻¹ * ∫ s in (0 : ℝ)..(N : ℝ)⁻¹, K s) * (N : ℝ) ^ (-(β : ℝ)) := by
          rw [intervalIntegral.integral_mul_const]; ring
      _ ≤ (Real.pi⁻¹ * ∫ s in (0 : ℝ)..Real.pi, K s) * (N : ℝ) ^ (-(β : ℝ)) := by gcongr
      _ = (N : ℝ) ^ (-(β : ℝ)) := by rw [hhalf_K, one_mul]
  have h1β : (0 : ℝ) < 1 - (β : ℝ) := sub_pos.mpr (by exact_mod_cast hβ1)
  have hpart2 : Real.pi⁻¹ * ∫ s in (N : ℝ)⁻¹..Real.pi, K s * |s| ^ (β : ℝ) ≤
      (Real.pi / (1 - (β : ℝ))) * (N : ℝ) ^ (-(β : ℝ)) := by
    have hdom : IntervalIntegrable (fun s : ℝ ↦ s ^ ((β : ℝ) - 2)) volume (N : ℝ)⁻¹ Real.pi :=
      (ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (by
        rw [uIcc_of_le hNinv_le] at hs
        exact (lt_of_lt_of_le hNinv_pos hs.1).ne')).intervalIntegrable
    have hmono : ∫ s in (N : ℝ)⁻¹..Real.pi, K s * |s| ^ (β : ℝ) ≤
        ∫ s in (N : ℝ)⁻¹..Real.pi, (Real.pi ^ 2 / (N : ℝ)) * s ^ ((β : ℝ) - 2) :=
      intervalIntegral.integral_mono_on hNinv_le (hcont_f.intervalIntegrable (μ := volume) _ _)
        (hdom.const_mul _) fun s hs ↦ by
        have hspos : 0 < s := lt_of_lt_of_le hNinv_pos hs.1
        rw [abs_of_pos hspos]
        calc K s * s ^ (β : ℝ)
            ≤ (Real.pi ^ 2 / ((N : ℝ) * s ^ 2)) * s ^ (β : ℝ) := by
              gcongr; exact circleFejerKernel_re_le_of_pos hN hspos hs.2
          _ = (Real.pi ^ 2 / (N : ℝ)) * (s ^ (β : ℝ) * (s ^ (2 : ℝ))⁻¹) := by
              rw [Real.rpow_two]; ring
          _ = (Real.pi ^ 2 / (N : ℝ)) * s ^ ((β : ℝ) - 2) := by
              rw [← Real.rpow_neg hspos.le, ← Real.rpow_add hspos]; ring_nf
    have hrpow : ∫ s in (N : ℝ)⁻¹..Real.pi, s ^ ((β : ℝ) - 2) ≤
        (N : ℝ) ^ (1 - (β : ℝ)) / (1 - (β : ℝ)) := by
      rw [integral_rpow_pos hNinv_pos hNinv_le (by linarith),
        show ((β : ℝ) - 2) + 1 = -(1 - (β : ℝ)) by ring, div_neg, ← neg_div, neg_sub,
        show -(1 - (β : ℝ)) = (β : ℝ) - 1 by ring,
        show ((N : ℝ)⁻¹) ^ ((β : ℝ) - 1) = (N : ℝ) ^ (1 - (β : ℝ)) by
          rw [Real.inv_rpow hNp.le, ← Real.rpow_neg hNp.le]; congr 1; ring]
      exact div_le_div_of_nonneg_right
        (by linarith [Real.rpow_nonneg Real.pi_pos.le ((β : ℝ) - 1)]) h1β.le
    calc Real.pi⁻¹ * ∫ s in (N : ℝ)⁻¹..Real.pi, K s * |s| ^ (β : ℝ)
        ≤ Real.pi⁻¹ * ∫ s in (N : ℝ)⁻¹..Real.pi, (Real.pi ^ 2 / (N : ℝ)) * s ^ ((β : ℝ) - 2) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = Real.pi⁻¹ * ((Real.pi ^ 2 / (N : ℝ)) * ∫ s in (N : ℝ)⁻¹..Real.pi, s ^ ((β : ℝ) - 2)) := by
          rw [intervalIntegral.integral_const_mul]
      _ ≤ Real.pi⁻¹ * ((Real.pi ^ 2 / (N : ℝ)) * ((N : ℝ) ^ (1 - (β : ℝ)) / (1 - (β : ℝ)))) := by
          gcongr
      _ = (Real.pi / (1 - (β : ℝ))) * ((N : ℝ) ^ (1 - (β : ℝ)) * (N : ℝ)⁻¹) := by
          field_simp [Real.pi_ne_zero, hNp.ne', h1β.ne']
      _ = (Real.pi / (1 - (β : ℝ))) * (N : ℝ) ^ (-(β : ℝ)) := by
          congr 1; rw [← Real.rpow_neg_one, ← Real.rpow_add hNp]; congr 1; ring
  have hsplit : (2 * Real.pi)⁻¹ * ∫ s in (-Real.pi)..Real.pi, K s * |s| ^ (β : ℝ) =
      (Real.pi⁻¹ * ∫ s in (0 : ℝ)..(N : ℝ)⁻¹, K s * |s| ^ (β : ℝ)) +
        (Real.pi⁻¹ * ∫ s in (N : ℝ)⁻¹..Real.pi, K s * |s| ^ (β : ℝ)) := by
    rw [integral_even_symm hcont_f (fun s ↦ by simp [hK_even, abs_neg]) Real.pi,
      show (2 * Real.pi)⁻¹ * (2 * ∫ s in (0 : ℝ)..Real.pi, K s * |s| ^ (β : ℝ)) =
        Real.pi⁻¹ * ∫ s in (0 : ℝ)..Real.pi, K s * |s| ^ (β : ℝ) by field_simp [Real.pi_ne_zero],
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcont_f.intervalIntegrable (μ := volume) 0 (N : ℝ)⁻¹)
        (hcont_f.intervalIntegrable (μ := volume) (N : ℝ)⁻¹ Real.pi), mul_add]
  calc (2 * Real.pi)⁻¹ * ∫ s in (-Real.pi)..Real.pi, K s * |s| ^ (β : ℝ)
      = (Real.pi⁻¹ * ∫ s in (0 : ℝ)..(N : ℝ)⁻¹, K s * |s| ^ (β : ℝ)) +
          (Real.pi⁻¹ * ∫ s in (N : ℝ)⁻¹..Real.pi, K s * |s| ^ (β : ℝ)) := hsplit
    _ ≤ (N : ℝ) ^ (-(β : ℝ)) + (Real.pi / (1 - (β : ℝ))) * (N : ℝ) ^ (-(β : ℝ)) :=
        add_le_add hpart1 hpart2
    _ = (1 + Real.pi / (1 - (β : ℝ))) * (N : ℝ) ^ (-(β : ℝ)) := by ring

private theorem norm_sub_circleCesaroMean_le_aux {β : ℝ≥0} (hβ1 : β < 1) {N : ℕ} (hN : 0 < N)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (instR : NormedSpace ℝ E) (htower : @IsScalarTower ℝ ℂ E _ _ instR.toModule.toSMul)
    (f : @PeriodicHolderSpace (2 * Real.pi) β E _ instR) (t : ℝ) :
    ‖f t - AddCircle.circleCesaroMean (T := 2 * Real.pi) N
        (@PeriodicHolderSpace.toAddCircleContinuousMap _ β E _ instR f :
          AddCircle (2 * Real.pi) → E) (t : AddCircle (2 * Real.pi))‖ ≤
      (1 + Real.pi / (1 - (β : ℝ))) * (nnHolderNorm β (f : ℝ → E) : ℝ) *
        (N : ℝ) ^ (-(β : ℝ)) := by
  have heq : instR = NormedSpace.complexToReal :=
    @normedSpace_real_eq_complexToReal' E _ instR _ htower
  subst heq
  have hint_f : Integrable (f.toAddCircleContinuousMap : AddCircle (2 * Real.pi) → E)
      AddCircle.haarAddCircle :=
    f.toAddCircleContinuousMap.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hconst : AddCircle.circleConv (AddCircle.circleFejerKernel (T := 2 * Real.pi) N)
      (fun _ ↦ f t) (t : AddCircle (2 * Real.pi)) = f t := by
    rw [AddCircle.circleConv_const, AddCircle.integral_circleFejerKernel hN, one_smul]
  have hdiff : f t - AddCircle.circleCesaroMean (T := 2 * Real.pi) N
      (f.toAddCircleContinuousMap : AddCircle (2 * Real.pi) → E) (t : AddCircle (2 * Real.pi)) =
      ∫ y : AddCircle (2 * Real.pi), AddCircle.circleFejerKernel N y •
        (f t - f.toAddCircleContinuousMap ((t : AddCircle (2 * Real.pi)) - y))
        ∂AddCircle.haarAddCircle := by
    rw [AddCircle.circleCesaroMean_eq_circleConv (T := 2 * Real.pi) N hint_f]
    have hsub := congrFun (AddCircle.circleConv_sub_right_of_continuous_left
      (AddCircle.continuous_circleFejerKernel (T := 2 * Real.pi) N)
      (integrable_const (f t)) hint_f) (t : AddCircle (2 * Real.pi))
    simpa only [Pi.sub_apply, hconst, AddCircle.circleConv_apply] using hsub.symm
  rw [hdiff, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage _ (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  have hbd_int : IntervalIntegrable (fun s : ℝ ↦
      (AddCircle.circleFejerKernel (T := 2 * Real.pi) N (s : AddCircle (2 * Real.pi))).re *
        ((nnHolderNorm β (f : ℝ → E) : ℝ) * |s| ^ (β : ℝ))) volume (-Real.pi) Real.pi :=
    ((Complex.continuous_re.comp ((AddCircle.continuous_circleFejerKernel N).comp
      (AddCircle.continuous_mk' _))).mul (continuous_const.mul
        (continuous_abs.rpow_const fun _ ↦ Or.inr β.coe_nonneg))).intervalIntegrable
          (μ := volume) _ _
  have hle : ‖∫ s in (-Real.pi)..Real.pi,
      AddCircle.circleFejerKernel (T := 2 * Real.pi) N (s : AddCircle (2 * Real.pi)) •
        (f t - f.toAddCircleContinuousMap ((t : AddCircle (2 * Real.pi)) - s))‖ ≤
      ∫ s in (-Real.pi)..Real.pi,
        (AddCircle.circleFejerKernel (T := 2 * Real.pi) N (s : AddCircle (2 * Real.pi))).re *
          ((nnHolderNorm β (f : ℝ → E) : ℝ) * |s| ^ (β : ℝ)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith [Real.pi_pos])
      (Eventually.of_forall fun s _ ↦ ?_) hbd_int
    rw [norm_smul]
    have hKn : ‖AddCircle.circleFejerKernel (T := 2 * Real.pi) N (s : AddCircle (2 * Real.pi))‖ =
        (AddCircle.circleFejerKernel (T := 2 * Real.pi) N (s : AddCircle (2 * Real.pi))).re := by
      conv_lhs => rw [← AddCircle.ofReal_re_circleFejerKernel (T := 2 * Real.pi) N
        (s : AddCircle (2 * Real.pi))]
      rw [Complex.norm_real, Real.norm_of_nonneg (AddCircle.circleFejerKernel_re_nonneg N _)]
    rw [hKn]
    refine mul_le_mul_of_nonneg_left ?_ (AddCircle.circleFejerKernel_re_nonneg N _)
    rw [show f.toAddCircleContinuousMap ((t : AddCircle (2 * Real.pi)) - s) = f (t - s) by
      rw [← QuotientAddGroup.mk_sub, PeriodicHolderSpace.toAddCircleContinuousMap_coe],
      ← dist_eq_norm]
    simpa [dist_eq_norm, sub_sub_cancel] using HolderWith.dist_le f.holderWith t (t - s)
  have hpull : ∫ s in (-Real.pi)..Real.pi,
      (AddCircle.circleFejerKernel (T := 2 * Real.pi) N (s : AddCircle (2 * Real.pi))).re *
        ((nnHolderNorm β (f : ℝ → E) : ℝ) * |s| ^ (β : ℝ)) =
      (nnHolderNorm β (f : ℝ → E) : ℝ) * ∫ s in (-Real.pi)..Real.pi,
        (AddCircle.circleFejerKernel (T := 2 * Real.pi) N (s : AddCircle (2 * Real.pi))).re *
          |s| ^ (β : ℝ) := by
    have hfun : (fun s : ℝ ↦
        (AddCircle.circleFejerKernel (T := 2 * Real.pi) N (s : AddCircle (2 * Real.pi))).re *
          ((nnHolderNorm β (f : ℝ → E) : ℝ) * |s| ^ (β : ℝ))) =
        fun s : ℝ ↦ (nnHolderNorm β (f : ℝ → E) : ℝ) *
          ((AddCircle.circleFejerKernel (T := 2 * Real.pi) N (s : AddCircle (2 * Real.pi))).re *
            |s| ^ (β : ℝ)) := funext fun _ ↦ by ring
    rw [hfun, intervalIntegral.integral_const_mul]
  calc (2 * Real.pi)⁻¹ * _ ≤ (2 * Real.pi)⁻¹ * ∫ s in (-Real.pi)..Real.pi,
          (AddCircle.circleFejerKernel (T := 2 * Real.pi) N (s : AddCircle (2 * Real.pi))).re *
            ((nnHolderNorm β (f : ℝ → E) : ℝ) * |s| ^ (β : ℝ)) := by gcongr
    _ = (nnHolderNorm β (f : ℝ → E) : ℝ) * ((2 * Real.pi)⁻¹ * ∫ s in (-Real.pi)..Real.pi,
          (AddCircle.circleFejerKernel (T := 2 * Real.pi) N (s : AddCircle (2 * Real.pi))).re *
            |s| ^ (β : ℝ)) := by rw [hpull]; ring
    _ ≤ (nnHolderNorm β (f : ℝ → E) : ℝ) *
          ((1 + Real.pi / (1 - (β : ℝ))) * (N : ℝ) ^ (-(β : ℝ))) :=
        mul_le_mul_of_nonneg_left (fejer_rpow_moment_le hβ1 hN) (NNReal.coe_nonneg _)
    _ = _ := by ring

/-- **Fejér–Jackson approximation estimate** on `PeriodicHolderSpace (2 * Real.pi) β E`
(`β < 1`, `0 < N`). -/
theorem norm_sub_circleCesaroMean_le {β : ℝ≥0} (hβ1 : β < 1) {N : ℕ} (hN : 0 < N)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [CompleteSpace E]
    (f : PeriodicHolderSpace (2 * Real.pi) β E) (t : ℝ) :
    ‖f t - AddCircle.circleCesaroMean (T := 2 * Real.pi) N
        (f.toAddCircleContinuousMap : AddCircle (2 * Real.pi) → E)
        (t : AddCircle (2 * Real.pi))‖ ≤
      (1 + Real.pi / (1 - (β : ℝ))) * (nnHolderNorm β (f : ℝ → E) : ℝ) *
        (N : ℝ) ^ (-(β : ℝ)) :=
  norm_sub_circleCesaroMean_le_aux hβ1 hN inferInstance inferInstance f t

end FejerJackson
end TauCeti

/-! ### 3. Double Abel Summation and Uniform `L¹` Operator-Kernel Bounds -/

namespace AddCircle

section DoubleAbel
variable {T : ℝ}

/-- Unnormalized Fejér sum `F_m^T(x) = m * K_m^T(x) = ∑_{j=0}^{m-1} D_j^T(x)`. -/
def circleFejerSum (m : ℕ) (x : AddCircle T) : ℂ := (m : ℂ) * circleFejerKernel m x

theorem circleFejerSum_def (m : ℕ) :
    circleFejerSum (T := T) m = fun x ↦ (m : ℂ) * circleFejerKernel m x := by rfl

@[simp, grind =] theorem circleFejerSum_zero_left (x : AddCircle T) :
    circleFejerSum 0 x = 0 := by simp [circleFejerSum]

theorem circleFejerSum_eq_sum_dirichlet (m : ℕ) (x : AddCircle T) :
    circleFejerSum m x = ∑ j ∈ Finset.range m, circleDirichletKernel j x := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rw [circleFejerSum, circleFejerKernel_eq_cesaro_dirichlet, ← mul_assoc,
    show (m : ℂ) * ((m : ℝ)⁻¹ : ℂ) = 1 by
      push_cast; field_simp [Nat.cast_ne_zero.mpr hm.ne'], one_mul]

theorem circleFejerSum_diff2 {m : ℕ} (hm : 1 ≤ m) (x : AddCircle T) :
    circleFejerSum (m + 1) x - 2 * circleFejerSum m x + circleFejerSum (m - 1) x =
      fourier (m : ℤ) x + fourier (-(m : ℤ)) x := by
  have h1 : circleFejerSum (m + 1) x - circleFejerSum m x = circleDirichletKernel m x := by
    rw [circleFejerSum_eq_sum_dirichlet, circleFejerSum_eq_sum_dirichlet, Finset.sum_range_succ]
    ring
  have h2 : circleFejerSum m x - circleFejerSum (m - 1) x = circleDirichletKernel (m - 1) x := by
    rw [circleFejerSum_eq_sum_dirichlet, circleFejerSum_eq_sum_dirichlet,
      show m = (m - 1) + 1 from (Nat.sub_add_cancel hm).symm, Finset.sum_range_succ,
      Nat.add_sub_cancel]; ring
  rw [show circleFejerSum (m + 1) x - 2 * circleFejerSum m x + circleFejerSum (m - 1) x =
      (circleFejerSum (m + 1) x - circleFejerSum m x) -
      (circleFejerSum m x - circleFejerSum (m - 1) x) by ring, h1, h2]
  have hset : Finset.Icc (-(m : ℤ)) (m : ℤ) =
      insert (-(m : ℤ)) (insert (m : ℤ)
        (Finset.Icc (-((m - 1 : ℕ) : ℤ)) ((m - 1 : ℕ) : ℤ))) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [circleDirichletKernel_def, circleDirichletKernel_def]; dsimp only
  rw [hset, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; ring

/-- Centered second difference `Δ² a (m) = a (m + 1) - 2 • a m + a (m - 1)`. -/
def centeredDiff2 {B : Type*} [AddCommGroup B] (a : ℤ → B) (m : ℤ) : B :=
  a (m + 1) - (2 : ℤ) • a m + a (m - 1)

theorem centeredDiff2_def {B : Type*} [AddCommGroup B] (a : ℤ → B) (m : ℤ) :
    centeredDiff2 a m = a (m + 1) - (2 : ℤ) • a m + a (m - 1) := by rfl

/-- Exact discrete Leibniz rule for `centeredDiff2` of a scalar-vector product `c • g`. -/
theorem centeredDiff2_smul {B : Type*} [AddCommGroup B] [Module ℂ B]
    (c : ℤ → ℂ) (g : ℤ → B) (m : ℤ) :
    centeredDiff2 (fun k ↦ c k • g k) m =
      c m • centeredDiff2 g m + (c (m + 1) - c m) • (g (m + 1) - g m)
        + (c m - c (m - 1)) • (g m - g (m - 1))
        + (c (m + 1) - 2 * c m + c (m - 1)) • g m := by
  simp only [centeredDiff2, sub_smul, add_smul, smul_sub, smul_add, mul_smul, two_smul]; abel

/-- Double Abel summation by parts against `circleFejerSum` with zero boundary terms. -/
theorem sum_even_fourier_eq_sum_fejerSum {B : Type*} [AddCommGroup B] [Module ℂ B]
    (L : ℕ) (a : ℤ → B) (ha0 : a 0 = 0) (haL : a (L : ℤ) = 0) (haL1 : a ((L : ℤ) + 1) = 0)
    (x : AddCircle T) :
    ∑ m ∈ Finset.Icc 1 L, (fourier (m : ℤ) x + fourier (-(m : ℤ)) x) • a m =
      ∑ m ∈ Finset.Icc 1 L, circleFejerSum m x • centeredDiff2 a m := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  have hterm (m : ℕ) (hm : m ∈ Finset.Icc 1 L) :
      (fourier (m : ℤ) x + fourier (-(m : ℤ)) x) • a m =
        circleFejerSum (m + 1) x • a m - (2 : ℂ) • (circleFejerSum m x • a m) +
          circleFejerSum (m - 1) x • a m := by
    rw [← circleFejerSum_diff2 (Finset.mem_Icc.mp hm).1 x, add_smul, sub_smul, mul_smul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hS1 : ∑ m ∈ Finset.Icc 1 L, circleFejerSum (m + 1) x • a m =
      ∑ k ∈ Finset.Icc 1 L, circleFejerSum k x • a ((k : ℤ) - 1) := by
    have hshift : ∑ m ∈ Finset.Icc 1 L, circleFejerSum (m + 1) x • a m =
        ∑ k ∈ Finset.Icc 2 (L + 1), circleFejerSum k x • a ((k : ℤ) - 1) :=
      Finset.sum_nbij (fun m ↦ m + 1) (fun _ hm ↦ Finset.mem_Icc.mpr (by
        have := Finset.mem_Icc.mp hm; omega)) (fun _ _ _ _ h ↦ by dsimp at h; omega)
        (fun k hk ↦ ⟨k - 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by
          have := Finset.mem_Icc.mp (Finset.mem_coe.mp hk); omega)), by
          have := Finset.mem_Icc.mp (Finset.mem_coe.mp hk); dsimp; omega⟩)
        (fun m _ ↦ by congr 2; omega)
    rw [hshift]
    have h1 : ∑ k ∈ Finset.Icc 1 (L + 1), circleFejerSum k x • a ((k : ℤ) - 1) =
        ∑ k ∈ Finset.Icc 2 (L + 1), circleFejerSum k x • a ((k : ℤ) - 1) := by
      rw [show Finset.Icc 1 (L + 1) = insert 1 (Finset.Icc 2 (L + 1)) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp),
        show ((1 : ℕ) : ℤ) - 1 = 0 by omega, ha0, smul_zero, zero_add]
    have h2 : ∑ k ∈ Finset.Icc 1 (L + 1), circleFejerSum k x • a ((k : ℤ) - 1) =
        ∑ k ∈ Finset.Icc 1 L, circleFejerSum k x • a ((k : ℤ) - 1) := by
      rw [show Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp),
        show ((L + 1 : ℕ) : ℤ) - 1 = (L : ℤ) by omega, haL, smul_zero, zero_add]
    exact h1.symm.trans h2
  have hS3 : ∑ m ∈ Finset.Icc 1 L, circleFejerSum (m - 1) x • a m =
      ∑ k ∈ Finset.Icc 1 L, circleFejerSum k x • a ((k : ℤ) + 1) := by
    have hshift : ∑ m ∈ Finset.Icc 1 L, circleFejerSum (m - 1) x • a m =
        ∑ k ∈ Finset.Icc 0 (L - 1), circleFejerSum k x • a ((k : ℤ) + 1) :=
      Finset.sum_nbij (fun m ↦ m - 1) (fun _ hm ↦ Finset.mem_Icc.mpr (by
        have := Finset.mem_Icc.mp hm; omega))
        (fun m₁ hm₁ m₂ hm₂ h ↦ by
          have := Finset.mem_Icc.mp (Finset.mem_coe.mp hm₁)
          have := Finset.mem_Icc.mp (Finset.mem_coe.mp hm₂); dsimp at h; omega)
        (fun k hk ↦ ⟨k + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by
          have := Finset.mem_Icc.mp (Finset.mem_coe.mp hk); omega)), by dsimp⟩)
        (fun m hm ↦ by have := Finset.mem_Icc.mp hm; congr 2; omega)
    rw [hshift]
    have h1 : ∑ k ∈ Finset.Icc 0 L, circleFejerSum k x • a ((k : ℤ) + 1) =
        ∑ k ∈ Finset.Icc 1 L, circleFejerSum k x • a ((k : ℤ) + 1) := by
      rw [show Finset.Icc 0 L = insert 0 (Finset.Icc 1 L) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp),
        circleFejerSum_zero_left, zero_smul, zero_add]
    have h2 : ∑ k ∈ Finset.Icc 0 L, circleFejerSum k x • a ((k : ℤ) + 1) =
        ∑ k ∈ Finset.Icc 0 (L - 1), circleFejerSum k x • a ((k : ℤ) + 1) := by
      have hnotmem : L ∉ Finset.Icc 0 (L - 1) := by simp only [Finset.mem_Icc]; omega
      rw [show Finset.Icc 0 L = insert L (Finset.Icc 0 (L - 1)) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert hnotmem, haL1, smul_zero, zero_add]
    exact h2.symm.trans h1
  rw [hS1, hS3, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [centeredDiff2, smul_add, smul_sub, two_smul]; abel

variable [hT : Fact (0 < T)]

/-- **One-sided `L¹` kernel bound via double Abel summation and modulated de la Vallée Poussin
projection.** -/
theorem integral_norm_oneSided_trigPoly_le {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [CompleteSpace B] {N : ℕ} (hN : 0 < N) (a : ℤ → B)
    (ha_lo : ∀ m : ℕ, m ≤ N → a (m : ℤ) = 0)
    (ha_hi : ∀ m : ℕ, 4 * N ≤ m → a (m : ℤ) = 0) :
    ∫ x : AddCircle T,
        ‖∑ m ∈ Finset.Ioo N (4 * N), fourier (m : ℤ) x • a (m : ℤ)‖ ∂haarAddCircle ≤
      3 * ∑ m ∈ Finset.Icc 1 (4 * N), (m : ℝ) * ‖centeredDiff2 a (m : ℤ)‖ := by
  let P : AddCircle T → ℂ := fun x ↦ fourier (3 * (N : ℤ)) x * valleePoussinKernel (2 * N) x
  have hP_cont : Continuous P :=
    (fourier _).continuous.mul (continuous_valleePoussinKernel (2 * N))
  have hP_int : Integrable P haarAddCircle :=
    hP_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hP_l1 : ∫ x : AddCircle T, ‖P x‖ ∂haarAddCircle ≤ 3 := by
    have hpt (x : AddCircle T) : ‖P x‖ = ‖valleePoussinKernel (2 * N) x‖ := by
      simp [P, fourier_apply, Circle.norm_coe]
    simp_rw [hpt]; exact integral_norm_valleePoussinKernel_le (2 * N)
  have hP_fc (k : ℤ) : fourierCoeff P k = (valleePoussinWeight (2 * N) (k - 3 * N) : ℂ) := by
    rw [show fourierCoeff P k = fourierCoeff (valleePoussinKernel (T := T) (2 * N)) (k - 3 * N) by
      simp only [fourierCoeff, P]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [smul_eq_mul, ← mul_assoc]; congr 1
      rw [show -(k - 3 * (N : ℤ)) = -k + 3 * (N : ℤ) by ring, fourier_add],
      fourierCoeff_valleePoussinKernel]
  let G : AddCircle T → B := fun x ↦
    ∑ m ∈ Finset.Icc 1 (4 * N), (fourier (m : ℤ) x + fourier (-(m : ℤ)) x) • a m
  have hG_int : Integrable G haarAddCircle :=
    (continuous_finsetSum _ fun _ _ ↦
      ((fourier _).continuous.add (fourier _).continuous).smul
        continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hconv_mode (k : ℤ) (v : B) (x : AddCircle T) :
      circleConv P (fun y ↦ fourier k y • v) x = (fourierCoeff P k * fourier k x) • v := by
    rw [circleConv_apply]
    have hpt (y : AddCircle T) :
        P y • (fourier k (x - y) • v) = (fourier k x * (fourier (-k) y * P y)) • v := by
      rw [smul_smul, sub_eq_add_neg, fourier_apply, smul_add, toCircle_add, Circle.coe_mul,
        ← fourier_apply, smul_neg, ← neg_smul, ← fourier_apply]; congr 1; ring
    have hmul : (fun y : AddCircle T ↦ (fourier k x * (fourier (-k) y * P y)) • v) =
        fun y ↦ (fourier k x * (fourier (-k) y • P y)) • v := rfl
    simp_rw [hpt]; rw [hmul, integral_smul_const, integral_const_mul, mul_comm (fourier k x)]
    rfl
  have hPG (x : AddCircle T) :
      circleConv P G x = ∑ m ∈ Finset.Ioo N (4 * N), fourier (m : ℤ) x • a (m : ℤ) := by
    rw [circleConv_apply]
    simp_rw [show ∀ y : AddCircle T, P y • G (x - y) = ∑ m ∈ Finset.Icc 1 (4 * N),
      (P y • (fourier (m : ℤ) (x - y) • a m) + P y • (fourier (-(m : ℤ)) (x - y) • a m)) from
      fun y ↦ by simp only [G, Finset.smul_sum, add_smul, smul_add]]
    have hint_m (k : ℤ) (m : ℕ) :
        Integrable (fun y : AddCircle T ↦ P y • (fourier k (x - y) • a (m : ℤ))) haarAddCircle :=
      (hP_cont.smul (((fourier k).continuous.comp (continuous_const.sub continuous_id)).smul
        continuous_const)).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hint_sum (m : ℕ) (_ : m ∈ Finset.Icc 1 (4 * N)) :
        Integrable (fun y : AddCircle T ↦ P y • (fourier (m : ℤ) (x - y) • a (m : ℤ)) +
          P y • (fourier (-(m : ℤ)) (x - y) • a (m : ℤ))) haarAddCircle :=
      (hint_m (m : ℤ) m).add (hint_m (-(m : ℤ)) m)
    rw [integral_finsetSum (Finset.Icc 1 (4 * N)) hint_sum]
    have hterm (m : ℕ) (_ : m ∈ Finset.Icc 1 (4 * N)) :
        ∫ y : AddCircle T, (P y • (fourier (m : ℤ) (x - y) • a (m : ℤ)) +
            P y • (fourier (-(m : ℤ)) (x - y) • a (m : ℤ))) ∂haarAddCircle =
          if m ∈ Finset.Ioo N (4 * N) then fourier (m : ℤ) x • a (m : ℤ) else 0 := by
      rw [integral_add (hint_m (m : ℤ) m) (hint_m (-(m : ℤ)) m),
        ← circleConv_apply (k := P) (f := fun y ↦ fourier (m : ℤ) y • a m) x,
        ← circleConv_apply (k := P) (f := fun y ↦ fourier (-(m : ℤ)) y • a m) x,
        hconv_mode, hconv_mode, hP_fc, hP_fc]
      by_cases hm_mem : m ∈ Finset.Ioo N (4 * N)
      · simp only [hm_mem, ↓reduceIte]
        rcases Finset.mem_Ioo.mp hm_mem with ⟨hlo, hhi⟩
        have hpos_one : valleePoussinWeight (2 * N) ((m : ℤ) - 3 * N) = 1 :=
          valleePoussinWeight_of_abs_le (by omega) (by
            have : (N : ℝ) < m := by exact_mod_cast hlo
            have : (m : ℝ) < 4 * N := by exact_mod_cast hhi
            push_cast; rw [abs_le]; constructor <;> linarith)
        have hneg_zero : valleePoussinWeight (2 * N) (-(m : ℤ) - 3 * N) = 0 :=
          valleePoussinWeight_of_two_mul_le_abs (2 * N) (by
            have : (N : ℝ) < m := by exact_mod_cast hlo
            push_cast; rw [abs_of_neg (by linarith [show (0 : ℝ) < N by positivity])]; linarith)
        rw [hpos_one, hneg_zero]; simp
      · simp only [hm_mem, ↓reduceIte]
        rw [Finset.mem_Ioo, not_and_or, not_lt, not_lt] at hm_mem
        simp [hm_mem.elim (ha_lo m) (ha_hi m)]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hfilt : (Finset.Icc 1 (4 * N)).filter (· ∈ Finset.Ioo N (4 * N)) =
        Finset.Ioo N (4 * N) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo]; omega
    exact Finset.sum_congr hfilt fun _ _ ↦ rfl
  have hG_abel (x : AddCircle T) :
      G x = ∑ m ∈ Finset.Icc 1 (4 * N), circleFejerSum m x • centeredDiff2 a m :=
    sum_even_fourier_eq_sum_fejerSum (4 * N) a (by simpa using ha_lo 0 (Nat.zero_le N))
      (ha_hi (4 * N) le_rfl)
      (by simpa [Nat.cast_add, Nat.cast_one] using ha_hi (4 * N + 1) (by omega)) x
  have hG_l1 : ∫ x : AddCircle T, ‖G x‖ ∂haarAddCircle ≤
      ∑ m ∈ Finset.Icc 1 (4 * N), (m : ℝ) * ‖centeredDiff2 a (m : ℤ)‖ := by
    have hi (m : ℕ) : Integrable (fun x : AddCircle T ↦
        (m : ℝ) * ‖circleFejerKernel (T := T) m x‖ * ‖centeredDiff2 a (m : ℤ)‖) haarAddCircle :=
      (((continuous_circleFejerKernel m).norm.const_mul (m : ℝ)).mul_const
        _).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hpt (x : AddCircle T) : ‖G x‖ ≤ ∑ m ∈ Finset.Icc 1 (4 * N),
        (m : ℝ) * ‖circleFejerKernel (T := T) m x‖ * ‖centeredDiff2 a (m : ℤ)‖ := by
      rw [hG_abel x]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
      rw [norm_smul, circleFejerSum, norm_mul, Complex.norm_natCast]
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (integrable_finsetSum _ fun m _ ↦ hi m) (Eventually.of_forall hpt)).trans_eq ?_
    rw [integral_finsetSum _ fun m _ ↦ hi m]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [integral_mul_const, integral_const_mul,
      integral_norm_circleFejerKernel (by have := (Finset.mem_Icc.mp hm).1; omega), mul_one]
  calc ∫ x : AddCircle T,
          ‖∑ m ∈ Finset.Ioo N (4 * N), fourier (m : ℤ) x • a (m : ℤ)‖ ∂haarAddCircle
      = ∫ x : AddCircle T, ‖circleConv P G x‖ ∂haarAddCircle := by simp_rw [hPG]
    _ ≤ (∫ y : AddCircle T, ‖P y‖ ∂haarAddCircle) * (∫ y : AddCircle T, ‖G y‖ ∂haarAddCircle) :=
        integral_norm_circleConv_le hP_int hG_int
    _ ≤ 3 * ∑ m ∈ Finset.Icc 1 (4 * N), (m : ℝ) * ‖centeredDiff2 a (m : ℤ)‖ :=
        mul_le_mul hP_l1 hG_l1 (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity)

private lemma sum_mul_norm_centeredDiff2_dyadic_le {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℂ B] (r : ℕ) {M : ℤ → B} {C₀ C₁ C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (h0 : ∀ m : ℕ, 1 ≤ m → m ≤ 4 * 2 ^ r → ‖M (m : ℤ)‖ ≤ C₀)
    (h1 : ∀ m : ℕ, 1 ≤ m → m < 4 * 2 ^ r → (m : ℝ) * ‖M ((m : ℤ) + 1) - M (m : ℤ)‖ ≤ C₁)
    (h2 : ∀ m : ℕ, 1 ≤ m → m < 4 * 2 ^ r → ((m : ℝ) ^ 2) * ‖centeredDiff2 M (m : ℤ)‖ ≤ C₂) :
    ∑ m ∈ Finset.Icc (1 : ℕ) (4 * 2 ^ r),
        (m : ℝ) * ‖centeredDiff2 (fun k ↦ (dyadicWeight (r + 1) k : ℂ) • M k) (m : ℤ)‖ ≤
      6 * C₀ + 9 * C₁ + 3 * C₂ := by
  set N : ℕ := 2 ^ r
  have hN : 0 < N := by positivity
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcs (s : ℝ) (v : B) : ‖(s : ℂ) • v‖ = |s| * ‖v‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hlo (m : ℕ) (hm : m ≤ N) : dyadicWeight (r + 1) (m : ℤ) = 0 :=
    dyadicWeight_eq_zero_of_abs_le (by omega)
      (by rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg m)]; exact_mod_cast hm)
  have hhi (m : ℕ) (hm : 4 * N ≤ m) : dyadicWeight (r + 1) (m : ℤ) = 0 :=
    dyadicWeight_eq_zero_of_abs_ge (by omega) (by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg m)]
      have : 2 ^ (r + 1 + 1) = 4 * N := by simp [N]; ring
      exact_mod_cast (by omega : 2 ^ (r + 1 + 1) ≤ m))
  have hpt (m : ℕ) (_ : m ∈ Finset.Icc (1 : ℕ) (4 * N)) :
      (m : ℝ) * ‖centeredDiff2 (fun k ↦ (dyadicWeight (r + 1) k : ℂ) • M k) (m : ℤ)‖ ≤
        (m : ℝ) * |dyadicWeight (r + 1) (m : ℤ)| * ‖centeredDiff2 M (m : ℤ)‖
          + (m : ℝ) * |dyadicWeight (r + 1) ((m : ℤ) + 1) - dyadicWeight (r + 1) (m : ℤ)| *
              ‖M ((m : ℤ) + 1) - M (m : ℤ)‖
          + (m : ℝ) * |dyadicWeight (r + 1) (m : ℤ) - dyadicWeight (r + 1) ((m : ℤ) - 1)| *
              ‖M (m : ℤ) - M ((m : ℤ) - 1)‖
          + (m : ℝ) * |dyadicWeight (r + 1) ((m : ℤ) + 1) - 2 * dyadicWeight (r + 1) (m : ℤ) +
              dyadicWeight (r + 1) ((m : ℤ) - 1)| * ‖M (m : ℤ)‖ := by
    rw [centeredDiff2_smul (fun k ↦ (dyadicWeight (r + 1) k : ℂ)) M (m : ℤ)]
    let a₁ : B := (dyadicWeight (r + 1) (m : ℤ) : ℂ) • centeredDiff2 M (m : ℤ)
    let a₂ : B := ((dyadicWeight (r + 1) ((m : ℤ) + 1) : ℂ) -
        (dyadicWeight (r + 1) (m : ℤ) : ℂ)) • (M ((m : ℤ) + 1) - M (m : ℤ))
    let a₃ : B := ((dyadicWeight (r + 1) (m : ℤ) : ℂ) -
        (dyadicWeight (r + 1) ((m : ℤ) - 1) : ℂ)) • (M (m : ℤ) - M ((m : ℤ) - 1))
    let a₄ : B := ((dyadicWeight (r + 1) ((m : ℤ) + 1) : ℂ) -
        2 * (dyadicWeight (r + 1) (m : ℤ) : ℂ) +
        (dyadicWeight (r + 1) ((m : ℤ) - 1) : ℂ)) • M (m : ℤ)
    have ha : ‖a₁‖ = |dyadicWeight (r + 1) (m : ℤ)| * ‖centeredDiff2 M (m : ℤ)‖ := hcs _ _
    have hb : ‖a₂‖ = |dyadicWeight (r + 1) ((m : ℤ) + 1) - dyadicWeight (r + 1) (m : ℤ)| *
        ‖M ((m : ℤ) + 1) - M (m : ℤ)‖ := by dsimp only [a₂]; rw [← Complex.ofReal_sub, hcs]
    have hc : ‖a₃‖ = |dyadicWeight (r + 1) (m : ℤ) - dyadicWeight (r + 1) ((m : ℤ) - 1)| *
        ‖M (m : ℤ) - M ((m : ℤ) - 1)‖ := by dsimp only [a₃]; rw [← Complex.ofReal_sub, hcs]
    have hd : ‖a₄‖ = |dyadicWeight (r + 1) ((m : ℤ) + 1) - 2 * dyadicWeight (r + 1) (m : ℤ) +
        dyadicWeight (r + 1) ((m : ℤ) - 1)| * ‖M (m : ℤ)‖ := by
      dsimp only [a₄]
      rw [show (dyadicWeight (r + 1) ((m : ℤ) + 1) : ℂ) - 2 * (dyadicWeight (r + 1) (m : ℤ) : ℂ) +
        (dyadicWeight (r + 1) ((m : ℤ) - 1) : ℂ) =
        ((dyadicWeight (r + 1) ((m : ℤ) + 1) - 2 * dyadicWeight (r + 1) (m : ℤ) +
          dyadicWeight (r + 1) ((m : ℤ) - 1) : ℝ) : ℂ) by push_cast; ring, hcs]
    have hsum_norm : ‖a₁ + a₂ + a₃ + a₄‖ ≤ ‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖ := by
      linarith [norm_add_le (a₁ + a₂ + a₃) a₄, norm_add_le (a₁ + a₂) a₃, norm_add_le a₁ a₂]
    change (m : ℝ) * ‖a₁ + a₂ + a₃ + a₄‖ ≤ _
    rw [ha, hb, hc, hd] at hsum_norm
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  refine (Finset.sum_le_sum hpt).trans ?_
  simp only [Finset.sum_add_distrib]
  have hT1 : ∑ m ∈ Finset.Icc (1 : ℕ) (4 * N),
      (m : ℝ) * |dyadicWeight (r + 1) (m : ℤ)| * ‖centeredDiff2 M (m : ℤ)‖ ≤ 3 * C₂ := by
    have hbd : ∀ m ∈ Finset.Icc (1 : ℕ) (4 * N),
        (m : ℝ) * |dyadicWeight (r + 1) (m : ℤ)| * ‖centeredDiff2 M (m : ℤ)‖ ≤
          if m ∈ Finset.Ioo N (4 * N) then C₂ / (N : ℝ) else 0 := fun m hm ↦ by
      by_cases hmem : m ∈ Finset.Ioo N (4 * N)
      · simp only [hmem, ↓reduceIte]
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmlt : m < 4 * N := (Finset.mem_Ioo.mp hmem).2
        have hmp : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
        have hmN : (N : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Ioo.mp hmem).1.le
        have hφ := dyadicWeight_mem_Icc (r + 1) (m : ℤ)
        have hM2 : (m : ℝ) * ‖centeredDiff2 M (m : ℤ)‖ ≤ C₂ / (m : ℝ) := by
          rw [le_div_iff₀ hmp]; simpa [sq, mul_assoc, mul_comm (m : ℝ)] using h2 m hm1 hmlt
        calc (m : ℝ) * |dyadicWeight (r + 1) (m : ℤ)| * ‖centeredDiff2 M (m : ℤ)‖
            = |dyadicWeight (r + 1) (m : ℤ)| * ((m : ℝ) * ‖centeredDiff2 M (m : ℤ)‖) := by ring
          _ ≤ 1 * (C₂ / (m : ℝ)) := mul_le_mul (by rw [abs_of_nonneg hφ.1]; exact hφ.2) hM2
              (by positivity) zero_le_one
          _ ≤ C₂ / (N : ℝ) := by rw [one_mul]; gcongr
      · simp only [hmem, ↓reduceIte]
        rw [Finset.mem_Ioo, not_and_or, not_lt, not_lt] at hmem
        simp [hmem.elim (hlo m) (hhi m)]
    have hfilt : (Finset.Icc (1 : ℕ) (4 * N)).filter (· ∈ Finset.Ioo N (4 * N)) =
        Finset.Ioo N (4 * N) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo]; omega
    calc _ ≤ ∑ m ∈ Finset.Icc (1 : ℕ) (4 * N),
              if m ∈ Finset.Ioo N (4 * N) then C₂ / (N : ℝ) else 0 := Finset.sum_le_sum hbd
      _ = ((Finset.Ioo N (4 * N)).card : ℝ) * (C₂ / (N : ℝ)) := by
          rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * (N : ℝ)) * (C₂ / (N : ℝ)) := by
          gcongr; exact_mod_cast (by rw [Nat.card_Ioo]; omega : (Finset.Ioo N (4 * N)).card ≤ 3 * N)
      _ = 3 * C₂ := by field_simp [hNp.ne']
  have hT2 : ∑ m ∈ Finset.Icc (1 : ℕ) (4 * N),
      (m : ℝ) * |dyadicWeight (r + 1) ((m : ℤ) + 1) - dyadicWeight (r + 1) (m : ℤ)| *
        ‖M ((m : ℤ) + 1) - M (m : ℤ)‖ ≤ 3 * C₁ := by
    have hbd : ∀ m ∈ Finset.Icc (1 : ℕ) (4 * N),
        (m : ℝ) * |dyadicWeight (r + 1) ((m : ℤ) + 1) - dyadicWeight (r + 1) (m : ℤ)| *
          ‖M ((m : ℤ) + 1) - M (m : ℤ)‖ ≤
          if m ∈ Finset.Ico N (4 * N) then (N : ℝ)⁻¹ * C₁ else 0 := fun m hm ↦ by
      by_cases hmem : m ∈ Finset.Ico N (4 * N)
      · simp only [hmem, ↓reduceIte]
        calc _ = |dyadicWeight (r + 1) ((m : ℤ) + 1) - dyadicWeight (r + 1) (m : ℤ)| *
              ((m : ℝ) * ‖M ((m : ℤ) + 1) - M (m : ℤ)‖) := by ring
          _ ≤ (N : ℝ)⁻¹ * C₁ := mul_le_mul (by simpa [N] using dyadicWeight_succ_sub_le r m)
              (h1 m (Finset.mem_Icc.mp hm).1 (Finset.mem_Ico.mp hmem).2)
              (by positivity) (by positivity)
      · simp only [hmem, ↓reduceIte]
        have hm_or : m + 1 ≤ N ∨ 4 * N ≤ m := by
          rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hmem; omega
        rcases hm_or with hlt | hge
        · simp [show dyadicWeight (r + 1) ((m : ℤ) + 1) = 0 by
            simpa [Nat.cast_add] using hlo (m + 1) hlt, hlo m (by omega)]
        · simp [show dyadicWeight (r + 1) ((m : ℤ) + 1) = 0 by
            simpa [Nat.cast_add] using hhi (m + 1) (by omega), hhi m hge]
    have hfilt : (Finset.Icc (1 : ℕ) (4 * N)).filter (· ∈ Finset.Ico N (4 * N)) =
        Finset.Ico N (4 * N) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; omega
    calc _ ≤ ∑ m ∈ Finset.Icc (1 : ℕ) (4 * N),
              if m ∈ Finset.Ico N (4 * N) then (N : ℝ)⁻¹ * C₁ else 0 := Finset.sum_le_sum hbd
      _ = ((Finset.Ico N (4 * N)).card : ℝ) * ((N : ℝ)⁻¹ * C₁) := by
          rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul]
      _ = 3 * C₁ := by
          rw [Nat.card_Ico, show 4 * N - N = 3 * N by omega]; push_cast; field_simp [hNp.ne']
  have hT3 : ∑ m ∈ Finset.Icc (1 : ℕ) (4 * N),
      (m : ℝ) * |dyadicWeight (r + 1) (m : ℤ) - dyadicWeight (r + 1) ((m : ℤ) - 1)| *
        ‖M (m : ℤ) - M ((m : ℤ) - 1)‖ ≤ 6 * C₁ := by
    have hbd : ∀ m ∈ Finset.Icc (1 : ℕ) (4 * N),
        (m : ℝ) * |dyadicWeight (r + 1) (m : ℤ) - dyadicWeight (r + 1) ((m : ℤ) - 1)| *
          ‖M (m : ℤ) - M ((m : ℤ) - 1)‖ ≤
          if m ∈ Finset.Ioc N (4 * N) then (N : ℝ)⁻¹ * (2 * C₁) else 0 := fun m hm ↦ by
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hcast : ((m - 1 : ℕ) : ℤ) + 1 = (m : ℤ) ∧ ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
      by_cases hmem : m ∈ Finset.Ioc N (4 * N)
      · simp only [hmem, ↓reduceIte]
        have hmN : N < m := (Finset.mem_Ioc.mp hmem).1
        have hmle : m ≤ 4 * N := (Finset.mem_Ioc.mp hmem).2
        have hM1 : (m : ℝ) * ‖M (m : ℤ) - M ((m : ℤ) - 1)‖ ≤ 2 * C₁ := by
          have hle2 : (m : ℝ) ≤ 2 * ((m - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : m ≤ 2 * (m - 1))
          calc (m : ℝ) * ‖M (m : ℤ) - M ((m : ℤ) - 1)‖
              ≤ (2 * ((m - 1 : ℕ) : ℝ)) *
                  ‖M (((m - 1 : ℕ) : ℤ) + 1) - M ((m - 1 : ℕ) : ℤ)‖ := by
                rw [hcast.1, hcast.2]; gcongr
            _ = 2 * (((m - 1 : ℕ) : ℝ) *
                  ‖M (((m - 1 : ℕ) : ℤ) + 1) - M ((m - 1 : ℕ) : ℤ)‖) := by ring
            _ ≤ 2 * C₁ := mul_le_mul_of_nonneg_left (h1 (m - 1) (by omega) (by omega)) (by norm_num)
        calc _ = |dyadicWeight (r + 1) (m : ℤ) - dyadicWeight (r + 1) ((m : ℤ) - 1)| *
              ((m : ℝ) * ‖M (m : ℤ) - M ((m : ℤ) - 1)‖) := by ring
          _ ≤ (N : ℝ)⁻¹ * (2 * C₁) := mul_le_mul (by
                simpa [hcast.1, hcast.2, N] using dyadicWeight_succ_sub_le r (m - 1))
              hM1 (by positivity) (by positivity)
      · simp only [hmem, ↓reduceIte]
        have hm_le : m ≤ N := by
          have := (Finset.mem_Icc.mp hm).2
          rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hmem; omega
        simp [hlo m hm_le, show dyadicWeight (r + 1) ((m : ℤ) - 1) = 0 by
          rw [← hcast.2]; exact hlo (m - 1) (by omega)]
    have hfilt : (Finset.Icc (1 : ℕ) (4 * N)).filter (· ∈ Finset.Ioc N (4 * N)) =
        Finset.Ioc N (4 * N) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; omega
    calc _ ≤ ∑ m ∈ Finset.Icc (1 : ℕ) (4 * N),
              if m ∈ Finset.Ioc N (4 * N) then (N : ℝ)⁻¹ * (2 * C₁) else 0 := Finset.sum_le_sum hbd
      _ = ((Finset.Ioc N (4 * N)).card : ℝ) * ((N : ℝ)⁻¹ * (2 * C₁)) := by
          rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul]
      _ = 6 * C₁ := by
          rw [Nat.card_Ioc, show 4 * N - N = 3 * N by omega]; push_cast; field_simp [hNp.ne']; ring
  have hT4 : ∑ m ∈ Finset.Icc (1 : ℕ) (4 * N),
      (m : ℝ) * |dyadicWeight (r + 1) ((m : ℤ) + 1) - 2 * dyadicWeight (r + 1) (m : ℤ) +
        dyadicWeight (r + 1) ((m : ℤ) - 1)| * ‖M (m : ℤ)‖ ≤ 6 * C₀ := by
    have hsum6 : ∑ m ∈ Finset.Icc (1 : ℕ) (4 * N),
        (m : ℝ) * |dyadicWeight (r + 1) ((m : ℤ) + 1) - 2 * dyadicWeight (r + 1) (m : ℤ) +
          dyadicWeight (r + 1) ((m : ℤ) - 1)| = 6 := by
      have hterm (m : ℕ) (hm : m ∈ Finset.Icc (1 : ℕ) (4 * N)) :
          (m : ℝ) * |dyadicWeight (r + 1) ((m : ℤ) + 1) - 2 * dyadicWeight (r + 1) (m : ℤ) +
            dyadicWeight (r + 1) ((m : ℤ) - 1)| =
            (if m = N then (1 : ℝ) else 0) + (if m = 2 * N then 3 else 0) +
              (if m = 4 * N then 2 else 0) := by
        rw [dyadicWeight_succ_diff2 r (Finset.mem_Icc.mp hm).1]
        have hN2 : N ≠ 2 * N := by omega
        have hN4 : N ≠ 4 * N := by omega
        have h24 : 2 * N ≠ 4 * N := by omega
        by_cases h1 : m = N
        · subst h1
          simp only [N, ↓reduceIte, hN2, hN4, add_zero]
          rw [abs_of_pos (by positivity)]; push_cast; field_simp [hNp.ne']
        · by_cases h2 : m = 2 * N
          · subst h2
            simp only [N, h1, ↓reduceIte, h24, zero_add, add_zero]
            rw [abs_neg, abs_of_pos (by positivity)]; push_cast; field_simp [hNp.ne']
          · by_cases h3 : m = 4 * N
            · subst h3
              simp only [N, h1, h2, ↓reduceIte, zero_add]
              rw [abs_of_pos (by positivity)]; push_cast; field_simp [hNp.ne']; ring
            · simp only [N, h1, h2, h3, ↓reduceIte, abs_zero, mul_zero, add_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_ite_eq' _ N, Finset.sum_ite_eq' _ (2 * N), Finset.sum_ite_eq' _ (4 * N)]
      have hm1 : N ∈ Finset.Icc 1 (4 * N) := Finset.mem_Icc.mpr ⟨hN, by omega⟩
      have hm2 : 2 * N ∈ Finset.Icc 1 (4 * N) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hm3 : 4 * N ∈ Finset.Icc 1 (4 * N) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      simp [hm1, hm2, hm3]; norm_num
    calc _ ≤ ∑ m ∈ Finset.Icc (1 : ℕ) (4 * N),
          (m : ℝ) * |dyadicWeight (r + 1) ((m : ℤ) + 1) - 2 * dyadicWeight (r + 1) (m : ℤ) +
            dyadicWeight (r + 1) ((m : ℤ) - 1)| * C₀ :=
          Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left
            (h0 m (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2) (by positivity)
      _ = 6 * C₀ := by rw [← Finset.sum_mul, hsum6]
  linarith

/-- Uniform `L¹` bound for the dyadic multiplier kernel `K_{r+1}(x) = ∑ φ_{r+1}(k) e_k(x) M(k)`
assuming discrete Mikhlin bounds on `1 ≤ |k| ≤ 4 * 2^r`. -/
theorem integral_norm_dyadicKernel_local_le {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [CompleteSpace B] (r : ℕ) {M : ℤ → B} {C₀ C₁ C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (h0 : ∀ k : ℤ, 1 ≤ |k| → |k| ≤ 4 * (2 ^ r : ℕ) → ‖M k‖ ≤ C₀)
    (h1 : ∀ k : ℤ, 1 ≤ |k| → |k| ≤ 4 * (2 ^ r : ℕ) → |(k : ℝ)| * ‖M (k + 1) - M k‖ ≤ C₁)
    (h2 : ∀ k : ℤ, 1 ≤ |k| → |k| < 4 * (2 ^ r : ℕ) → (k : ℝ) ^ 2 * ‖centeredDiff2 M k‖ ≤ C₂) :
    ∫ x : AddCircle T,
        ‖∑ k ∈ Finset.Ioo (-(4 * (2 ^ r : ℕ) : ℤ)) (4 * (2 ^ r : ℕ)),
          fourier k x • ((dyadicWeight (r + 1) k : ℂ) • M k)‖ ∂haarAddCircle ≤
      6 * (6 * C₀ + 9 * C₁ + 3 * C₂) := by
  set N : ℕ := 2 ^ r
  have hN : 0 < N := by positivity
  have hlo (m : ℕ) (hm : m ≤ N) : dyadicWeight (r + 1) (m : ℤ) = 0 :=
    dyadicWeight_eq_zero_of_abs_le (by omega)
      (by rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg m)]; exact_mod_cast hm)
  have hhi (m : ℕ) (hm : 4 * N ≤ m) : dyadicWeight (r + 1) (m : ℤ) = 0 :=
    dyadicWeight_eq_zero_of_abs_ge (by omega) (by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg m)]
      have : 2 ^ (r + 1 + 1) = 4 * N := by simp [N]; ring
      exact_mod_cast (by omega : 2 ^ (r + 1 + 1) ≤ m))
  let fpos : AddCircle T → B := fun x ↦
    ∑ m ∈ Finset.Ioo N (4 * N), fourier (m : ℤ) x • ((dyadicWeight (r + 1) (m : ℤ) : ℂ) • M m)
  let fneg : AddCircle T → B := fun x ↦
    ∑ m ∈ Finset.Ioo N (4 * N), fourier (-(m : ℤ)) x • ((dyadicWeight (r + 1) (m : ℤ) : ℂ) • M (-m))
  have hsplit (x : AddCircle T) :
      ∑ k ∈ Finset.Ioo (-(4 * (N : ℤ))) (4 * (N : ℤ)),
          fourier k x • ((dyadicWeight (r + 1) k : ℂ) • M k) = fpos x + fneg x := by
    have hsp : fpos x = ∑ k ∈ Finset.Ioo (N : ℤ) (4 * (N : ℤ)),
        fourier k x • ((dyadicWeight (r + 1) k : ℂ) • M k) :=
      Finset.sum_nbij (fun m : ℕ ↦ (m : ℤ)) (fun _ hm ↦ Finset.mem_Ioo.mpr (by
        have := Finset.mem_Ioo.mp hm; omega)) (fun _ _ _ _ h ↦ Int.ofNat.inj h)
        (fun k hk ↦ ⟨k.toNat, Finset.mem_coe.mpr (Finset.mem_Ioo.mpr (by
          have := Finset.mem_Ioo.mp (Finset.mem_coe.mp hk); omega)), by
          have := Finset.mem_Ioo.mp (Finset.mem_coe.mp hk); dsimp; omega⟩) (fun _ _ ↦ rfl)
    have hsn : fneg x = ∑ k ∈ Finset.Ioo (-(4 * (N : ℤ))) (-(N : ℤ)),
        fourier k x • ((dyadicWeight (r + 1) k : ℂ) • M k) :=
      Finset.sum_nbij (fun m : ℕ ↦ -(m : ℤ)) (fun _ hm ↦ Finset.mem_Ioo.mpr (by
        have := Finset.mem_Ioo.mp hm; omega)) (fun _ _ _ _ h ↦ by dsimp at h; omega)
        (fun k hk ↦ ⟨(-k).toNat, Finset.mem_coe.mpr (Finset.mem_Ioo.mpr (by
          have := Finset.mem_Ioo.mp (Finset.mem_coe.mp hk); omega)), by
          have := Finset.mem_Ioo.mp (Finset.mem_coe.mp hk); dsimp; omega⟩)
        (fun m _ ↦ by dsimp; rw [dyadicWeight_neg])
    rw [hsp, hsn, ← Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      rw [Finset.mem_Ioo] at hk1 hk2; omega)]
    have hsub : Finset.Ioo (N : ℤ) (4 * (N : ℤ)) ∪ Finset.Ioo (-(4 * (N : ℤ))) (-(N : ℤ)) ⊆
        Finset.Ioo (-(4 * (N : ℤ))) (4 * (N : ℤ)) :=
      Finset.union_subset
        (fun k hk ↦ Finset.mem_Ioo.mpr (by rw [Finset.mem_Ioo] at hk; omega))
        (fun k hk ↦ Finset.mem_Ioo.mpr (by rw [Finset.mem_Ioo] at hk; omega))
    refine (Finset.sum_subset hsub fun k hk hk' ↦ ?_).symm
    rw [Finset.mem_union, Finset.mem_Ioo, Finset.mem_Ioo] at hk'
    rw [Finset.mem_Ioo] at hk
    have hkle : |(k : ℝ)| ≤ (2 ^ r : ℕ) := by
      have : -(N : ℤ) ≤ k ∧ k ≤ N := by omega
      push_cast; rw [abs_le]; exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
    simp [dyadicWeight_eq_zero_of_abs_le (j := r + 1) (by omega) (by simpa using hkle)]
  have hf_int (g : AddCircle T → B) (hg : Continuous g) :
      Integrable (fun x ↦ ‖g x‖) haarAddCircle :=
    hg.norm.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hcp : Continuous fpos :=
    continuous_finsetSum _ fun _ _ ↦ (fourier _).continuous.smul continuous_const
  have hcn : Continuous fneg :=
    continuous_finsetSum _ fun _ _ ↦ (fourier _).continuous.smul continuous_const
  have htri : ∫ x : AddCircle T,
      ‖∑ k ∈ Finset.Ioo (-(4 * (N : ℤ))) (4 * (N : ℤ)),
        fourier k x • ((dyadicWeight (r + 1) k : ℂ) • M k)‖ ∂haarAddCircle ≤
      (∫ x, ‖fpos x‖ ∂haarAddCircle) + (∫ x, ‖fneg x‖ ∂haarAddCircle) := by
    simp_rw [hsplit]
    exact (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((hf_int fpos hcp).add (hf_int fneg hcn))
      (Eventually.of_forall fun x ↦ norm_add_le (fpos x) (fneg x))).trans_eq
      (integral_add (hf_int fpos hcp) (hf_int fneg hcn))
  have hpos_bd : ∫ x : AddCircle T, ‖fpos x‖ ∂haarAddCircle ≤ 3 * (6 * C₀ + 9 * C₁ + 3 * C₂) := by
    refine (integral_norm_oneSided_trigPoly_le hN (fun k ↦ (dyadicWeight (r + 1) k : ℂ) • M k)
      (fun m hm ↦ by simp [hlo m hm]) (fun m hm ↦ by simp [hhi m hm])).trans ?_
    refine mul_le_mul_of_nonneg_left (sum_mul_norm_centeredDiff2_dyadic_le r hC₂
      (fun m hm1 hm2 ↦ h0 (m : ℤ)
        (by rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ m)]; exact_mod_cast hm1)
        (by rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ m)]; exact_mod_cast hm2))
      (fun m hm1 hm2 ↦ by
        have := h1 (m : ℤ)
          (by rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ m)]; exact_mod_cast hm1)
          (by rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ m)]; exact_mod_cast hm2.le)
        rwa [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)] at this)
      (fun m hm1 hm2 ↦ by
        simpa using h2 (m : ℤ)
          (by rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ m)]; exact_mod_cast hm1)
          (by rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ m)]; exact_mod_cast hm2))) (by norm_num)
  have hneg_bd : ∫ x : AddCircle T, ‖fneg x‖ ∂haarAddCircle ≤ 3 * (6 * C₀ + 9 * C₁ + 3 * C₂) := by
    let M' : ℤ → B := fun k ↦ M (-k)
    have hneg_eq : ∫ x : AddCircle T, ‖fneg x‖ ∂haarAddCircle =
        ∫ x : AddCircle T, ‖∑ m ∈ Finset.Ioo N (4 * N),
          fourier (m : ℤ) x • ((dyadicWeight (r + 1) (m : ℤ) : ℂ) • M' m)‖ ∂haarAddCircle := by
      rw [← (Measure.measurePreserving_neg (haarAddCircle (T := T))).integral_comp
        (MeasurableEquiv.neg (AddCircle T)).measurableEmbedding (fun x ↦ ‖fneg x‖)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [fneg, M']; congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [fourier_apply, smul_neg, neg_smul, neg_neg, ← fourier_apply]
    rw [hneg_eq]
    refine (integral_norm_oneSided_trigPoly_le hN (fun k ↦ (dyadicWeight (r + 1) k : ℂ) • M' k)
      (fun m hm ↦ by simp [hlo m hm]) (fun m hm ↦ by simp [hhi m hm])).trans ?_
    refine mul_le_mul_of_nonneg_left (sum_mul_norm_centeredDiff2_dyadic_le r hC₂
      (fun m hm1 hm2 ↦ h0 (-m)
        (by rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℤ) ≤ m)]; exact_mod_cast hm1)
        (by rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℤ) ≤ m)]; exact_mod_cast hm2))
      (fun m hm1 hm2 ↦ by
        have hrew : M' ((m : ℤ) + 1) - M' (m : ℤ) =
            -(M ((-(m : ℤ) - 1) + 1) - M (-(m : ℤ) - 1)) := by
          simp only [M', neg_add, sub_eq_add_neg, neg_add_cancel_right]
          abel
        rw [hrew, norm_neg]
        have hm1_le : (m : ℤ) + 1 ≤ 4 * (N : ℤ) := by exact_mod_cast (by omega : m + 1 ≤ 4 * N)
        have hk := h1 (-(m : ℤ) - 1)
          (by rw [abs_of_neg (by omega)]; omega)
          (by rw [abs_of_neg (by omega)]; linarith)
        have habs : |((-(m : ℤ) - 1 : ℤ) : ℝ)| = (m : ℝ) + 1 := by
          push_cast; rw [abs_of_neg (by linarith [Nat.cast_nonneg (α := ℝ) m])]; ring
        rw [habs] at hk; nlinarith [norm_nonneg (M ((-(m : ℤ) - 1) + 1) - M (-(m : ℤ) - 1))])
      (fun m hm1 hm2 ↦ by
        have hrew : centeredDiff2 M' (m : ℤ) = centeredDiff2 M (-(m : ℤ)) := by
          simp only [centeredDiff2, M', neg_add, sub_eq_add_neg, neg_neg]; abel
        rw [hrew]; simpa using h2 (-(m : ℤ))
          (by rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℤ) ≤ m)]; exact_mod_cast hm1)
          (by rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℤ) ≤ m)]; exact_mod_cast hm2)))
      (by norm_num)
  linarith

/-- Uniform `L¹` bound for the dyadic multiplier kernel `K_{r+1}(x) = ∑ φ_{r+1}(k) e_k(x) M(k)`. -/
theorem integral_norm_dyadicKernel_le {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [CompleteSpace B] (r : ℕ) {M : ℤ → B} {C₀ C₁ C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (h0 : ∀ k : ℤ, ‖M k‖ ≤ C₀)
    (h1 : ∀ k : ℤ, |(k : ℝ)| * ‖M (k + 1) - M k‖ ≤ C₁)
    (h2 : ∀ k : ℤ, (k : ℝ) ^ 2 * ‖centeredDiff2 M k‖ ≤ C₂) :
    ∫ x : AddCircle T,
        ‖∑ k ∈ Finset.Ioo (-(4 * (2 ^ r : ℕ) : ℤ)) (4 * (2 ^ r : ℕ)),
          fourier k x • ((dyadicWeight (r + 1) k : ℂ) • M k)‖ ∂haarAddCircle ≤
      6 * (6 * C₀ + 9 * C₁ + 3 * C₂) :=
  integral_norm_dyadicKernel_local_le r hC₂
    (fun k _ _ ↦ h0 k) (fun k _ _ ↦ h1 k) (fun k _ _ ↦ h2 k)

/-- Uniform `L¹` bound for the differentiated dyadic multiplier kernel
`K'_{r+1}(x) = ∑ (i k) φ_{r+1}(k) e_k(x) M(k)`. -/
theorem integral_norm_dyadicDerivKernel_le {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [CompleteSpace B] (r : ℕ) {M : ℤ → B} {C₀ C₁ C₂ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (h0 : ∀ k : ℤ, ‖M k‖ ≤ C₀)
    (h1 : ∀ k : ℤ, |(k : ℝ)| * ‖M (k + 1) - M k‖ ≤ C₁)
    (h2 : ∀ k : ℤ, (k : ℝ) ^ 2 * ‖centeredDiff2 M k‖ ≤ C₂) :
    ∫ x : AddCircle T,
        ‖∑ k ∈ Finset.Ioo (-(4 * (2 ^ r : ℕ) : ℤ)) (4 * (2 ^ r : ℕ)),
          fourier k x • (((k : ℂ) * Complex.I * (dyadicWeight (r + 1) k : ℂ)) • M k)‖
        ∂haarAddCircle ≤
      (2 ^ r : ℝ) * (6 * (84 * C₀ + 72 * C₁ + 12 * C₂)) := by
  set N : ℕ := 2 ^ r
  have hN : 0 < N := by positivity
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let M' : ℤ → B := fun k ↦ (((k : ℂ) / (N : ℂ)) • M k)
  have hM'0 : ∀ k : ℤ, 1 ≤ |k| → |k| ≤ 4 * (N : ℤ) → ‖M' k‖ ≤ 4 * C₀ := fun k _ hk2 ↦ by
    have hk : |(k : ℝ)| / (N : ℝ) ≤ 4 := (div_le_iff₀ hNp).mpr (by exact_mod_cast hk2)
    rw [show ‖M' k‖ = (|(k : ℝ)| / (N : ℝ)) * ‖M k‖ by
      simp [M', norm_smul, Complex.norm_intCast]]
    exact mul_le_mul hk (h0 k) (norm_nonneg _) (by norm_num)
  have hM'1 : ∀ k : ℤ, 1 ≤ |k| → |k| ≤ 4 * (N : ℤ) →
      |(k : ℝ)| * ‖M' (k + 1) - M' k‖ ≤ 4 * C₀ + 4 * C₁ :=
    fun k _ hk2 ↦ by
      have hk : |(k : ℝ)| / (N : ℝ) ≤ 4 := (div_le_iff₀ hNp).mpr (by exact_mod_cast hk2)
      have hrew : M' (k + 1) - M' k =
          ((N : ℂ)⁻¹ • M (k + 1)) + (((k : ℂ) / (N : ℂ)) • (M (k + 1) - M k)) := by
        simp only [M', Int.cast_add, Int.cast_one, add_div, add_smul, smul_sub]
        rw [one_div]; abel
      rw [hrew]
      have htri : ‖((N : ℂ)⁻¹ • M (k + 1)) + (((k : ℂ) / (N : ℂ)) • (M (k + 1) - M k))‖ ≤
          (N : ℝ)⁻¹ * ‖M (k + 1)‖ + (|(k : ℝ)| / (N : ℝ)) * ‖M (k + 1) - M k‖ :=
        (norm_add_le _ _).trans (add_le_add
          (by rw [norm_smul, norm_inv, Complex.norm_natCast])
          (by rw [norm_smul, norm_div, Complex.norm_intCast, Complex.norm_natCast]))
      have ha : |(k : ℝ)| * ((N : ℝ)⁻¹ * ‖M (k + 1)‖) ≤ 4 * C₀ := by
        rw [show |(k : ℝ)| * ((N : ℝ)⁻¹ * ‖M (k + 1)‖) =
          (|(k : ℝ)| / (N : ℝ)) * ‖M (k + 1)‖ by ring]
        exact mul_le_mul hk (h0 (k + 1)) (norm_nonneg _) (by norm_num)
      have hb : |(k : ℝ)| * ((|(k : ℝ)| / (N : ℝ)) * ‖M (k + 1) - M k‖) ≤ 4 * C₁ := by
        rw [show |(k : ℝ)| * ((|(k : ℝ)| / (N : ℝ)) * ‖M (k + 1) - M k‖) =
          (|(k : ℝ)| / (N : ℝ)) * (|(k : ℝ)| * ‖M (k + 1) - M k‖) by ring]
        exact mul_le_mul hk (h1 k) (by positivity) (by norm_num)
      nlinarith [abs_nonneg (k : ℝ)]
  have hM'2 : ∀ k : ℤ, 1 ≤ |k| → |k| < 4 * (N : ℤ) →
      (k : ℝ) ^ 2 * ‖centeredDiff2 M' k‖ ≤ 4 * C₂ + 12 * C₁ + 8 * C₀ := fun k hk1 hk2 ↦ by
    have hk : |(k : ℝ)| / (N : ℝ) ≤ 4 := (div_le_iff₀ hNp).mpr (by exact_mod_cast hk2.le)
    have hrew : centeredDiff2 M' k =
        ((k : ℂ) / (N : ℂ)) • centeredDiff2 M k + (N : ℂ)⁻¹ • (M (k + 1) - M k) +
          (N : ℂ)⁻¹ • (M k - M (k - 1)) := by
      have hL := centeredDiff2_smul (fun j ↦ (j : ℂ) / (N : ℂ)) M k
      have hd1 : ((k + 1 : ℤ) : ℂ) / (N : ℂ) - (k : ℂ) / (N : ℂ) = (N : ℂ)⁻¹ := by
        push_cast; rw [add_div, add_sub_cancel_left, one_div]
      have hd2 : (k : ℂ) / (N : ℂ) - ((k - 1 : ℤ) : ℂ) / (N : ℂ) = (N : ℂ)⁻¹ := by
        push_cast; rw [sub_div, sub_sub_cancel, one_div]
      have hd3 : ((k + 1 : ℤ) : ℂ) / (N : ℂ) - 2 * ((k : ℂ) / (N : ℂ)) +
          ((k - 1 : ℤ) : ℂ) / (N : ℂ) = 0 := by push_cast; ring
      simpa only [M', hd1, hd2, hd3, zero_smul, add_zero] using hL
    rw [hrew]
    have htri : ‖((k : ℂ) / (N : ℂ)) • centeredDiff2 M k + (N : ℂ)⁻¹ • (M (k + 1) - M k) +
          (N : ℂ)⁻¹ • (M k - M (k - 1))‖ ≤
        (|(k : ℝ)| / (N : ℝ)) * ‖centeredDiff2 M k‖ + (N : ℝ)⁻¹ * ‖M (k + 1) - M k‖ +
          (N : ℝ)⁻¹ * ‖M k - M (k - 1)‖ :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        (by rw [norm_smul, norm_div, Complex.norm_intCast, Complex.norm_natCast])
        (by rw [norm_smul, norm_inv, Complex.norm_natCast])))
        (by rw [norm_smul, norm_inv, Complex.norm_natCast]))
    have hA : (k : ℝ) ^ 2 * ((|(k : ℝ)| / (N : ℝ)) * ‖centeredDiff2 M k‖) ≤ 4 * C₂ := by
      rw [show (k : ℝ) ^ 2 * ((|(k : ℝ)| / (N : ℝ)) * ‖centeredDiff2 M k‖) =
        (|(k : ℝ)| / (N : ℝ)) * ((k : ℝ) ^ 2 * ‖centeredDiff2 M k‖) by ring]
      exact mul_le_mul hk (h2 k) (by positivity) (by norm_num)
    have hsq : (k : ℝ) ^ 2 * (N : ℝ)⁻¹ = (|(k : ℝ)| / (N : ℝ)) * |(k : ℝ)| := by
      rw [← sq_abs (k : ℝ)]; ring
    have hB : (k : ℝ) ^ 2 * ((N : ℝ)⁻¹ * ‖M (k + 1) - M k‖) ≤ 4 * C₁ := by
      rw [← mul_assoc, hsq, mul_assoc]
      exact mul_le_mul hk (h1 k) (by positivity) (by norm_num)
    have hC : (k : ℝ) ^ 2 * ((N : ℝ)⁻¹ * ‖M k - M (k - 1)‖) ≤ 8 * C₁ + 8 * C₀ := by
      have hk1' : |(k : ℝ)| * ‖M k - M (k - 1)‖ ≤ 2 * C₁ + 2 * C₀ := by
        by_cases hk_eq : k = 1
        · subst hk_eq
          have hsub : ‖M 1 - M 0‖ ≤ 2 * C₀ := (norm_sub_le _ _).trans (by linarith [h0 1, h0 0])
          simpa using hsub.trans (by linarith)
        · have hle : |(k : ℝ)| ≤ 2 * |((k - 1 : ℤ) : ℝ)| := by
            have : |k| ≤ 2 * |k - 1| := by
              rcases le_or_gt 0 k with hkp | hkn
              · have hk2' : 2 ≤ k := by
                  rw [abs_of_nonneg hkp] at hk1; omega
                rw [abs_of_nonneg hkp, abs_of_nonneg (by omega)]; omega
              · rw [abs_of_neg hkn, abs_of_neg (by omega)]; omega
            exact_mod_cast this
          have h1p := h1 (k - 1); rw [sub_add_cancel] at h1p
          calc |(k : ℝ)| * ‖M k - M (k - 1)‖
              ≤ (2 * |((k - 1 : ℤ) : ℝ)|) * ‖M k - M (k - 1)‖ := by gcongr
            _ = 2 * (|((k - 1 : ℤ) : ℝ)| * ‖M k - M (k - 1)‖) := by ring
            _ ≤ 2 * C₁ := mul_le_mul_of_nonneg_left h1p (by norm_num)
            _ ≤ 2 * C₁ + 2 * C₀ := by linarith
      rw [← mul_assoc, hsq, mul_assoc]
      calc _ ≤ 4 * (2 * C₁ + 2 * C₀) := mul_le_mul hk hk1' (by positivity) (by norm_num)
        _ = 8 * C₁ + 8 * C₀ := by ring
    nlinarith [sq_nonneg (k : ℝ)]
  have hbd := integral_norm_dyadicKernel_local_le (T := T) r (M := M')
    (C₀ := 4 * C₀) (C₁ := 4 * C₀ + 4 * C₁) (C₂ := 4 * C₂ + 12 * C₁ + 8 * C₀)
    (by positivity) hM'0 hM'1 hM'2
  have hscale (x : AddCircle T) :
      ‖∑ k ∈ Finset.Ioo (-(4 * (2 ^ r : ℕ) : ℤ)) (4 * (2 ^ r : ℕ)),
        fourier k x • (((k : ℂ) * Complex.I * (dyadicWeight (r + 1) k : ℂ)) • M k)‖ =
      (N : ℝ) * ‖∑ k ∈ Finset.Ioo (-(4 * (2 ^ r : ℕ) : ℤ)) (4 * (2 ^ r : ℕ)),
        fourier k x • ((dyadicWeight (r + 1) k : ℂ) • M' k)‖ := by
    have hsum : ∑ k ∈ Finset.Ioo (-(4 * (2 ^ r : ℕ) : ℤ)) (4 * (2 ^ r : ℕ)),
          fourier k x • (((k : ℂ) * Complex.I * (dyadicWeight (r + 1) k : ℂ)) • M k) =
        ((N : ℂ) * Complex.I) • ∑ k ∈ Finset.Ioo (-(4 * (2 ^ r : ℕ) : ℤ)) (4 * (2 ^ r : ℕ)),
          fourier k x • ((dyadicWeight (r + 1) k : ℂ) • M' k) := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [M', smul_smul]; congr 1
      have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      field_simp [hNc]
    rw [hsum, norm_smul, norm_mul, Complex.norm_natCast, Complex.norm_I, mul_one]
  calc ∫ x : AddCircle T,
          ‖∑ k ∈ Finset.Ioo (-(4 * (2 ^ r : ℕ) : ℤ)) (4 * (2 ^ r : ℕ)),
            fourier k x • (((k : ℂ) * Complex.I * (dyadicWeight (r + 1) k : ℂ)) • M k)‖
          ∂haarAddCircle
      = (N : ℝ) * ∫ x : AddCircle T,
          ‖∑ k ∈ Finset.Ioo (-(4 * (2 ^ r : ℕ) : ℤ)) (4 * (2 ^ r : ℕ)),
            fourier k x • ((dyadicWeight (r + 1) k : ℂ) • M' k)‖ ∂haarAddCircle := by
        simp_rw [hscale]; exact integral_const_mul (N : ℝ) _
    _ ≤ (N : ℝ) * (6 * (6 * (4 * C₀) + 9 * (4 * C₀ + 4 * C₁) +
          3 * (4 * C₂ + 12 * C₁ + 8 * C₀))) := by gcongr
    _ = (2 ^ r : ℝ) * (6 * (84 * C₀ + 72 * C₁ + 12 * C₂)) := by push_cast [N]; ring

end DoubleAbel

/-! ### 4. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: `dyadicWeight 1 2 = 1` (interior of the first dyadic annulus). -/
theorem dyadicWeight_witness_nonzero : dyadicWeight 1 2 = 1 := by
  have h := dyadicWeight_succ_rising 0 (k := 2) (by norm_num) (by norm_num)
  norm_num at h; exact h

/-- Negative witness: `dyadicWeight 1 4 = 0` (outside the open support of `φ₁`). -/
theorem dyadicWeight_witness_zero : dyadicWeight 1 4 = 0 :=
  dyadicWeight_eq_zero_of_abs_ge (j := 1) le_rfl (by norm_num)

end Witnesses
end AddCircle

namespace TauCeti

/-- Bridge from forward second differences `Δ²_+ M(k) = M(k+2) - 2 M(k+1) + M(k)` to centered
second differences `centeredDiff2 M k = M(k+1) - 2 M(k) + M(k-1)`. -/
theorem centeredDiff2_bound_of_forwardDiff2 {B : Type*} [NormedAddCommGroup B]
    {M : ℤ → B} {C₀ C₂ : ℝ} (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂) (h0 : ∀ k : ℤ, ‖M k‖ ≤ C₀)
    (h2f : ∀ k : ℤ, (k : ℝ) ^ 2 * ‖M (k + 2) - (2 : ℤ) • M (k + 1) + M k‖ ≤ C₂) :
    ∀ k : ℤ, (k : ℝ) ^ 2 * ‖AddCircle.centeredDiff2 M k‖ ≤ 4 * C₂ + 4 * C₀ := fun k ↦ by
  by_cases hk0 : k = 0
  · subst hk0; simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul]; positivity
  by_cases hk1 : k = 1
  · subst hk1
    rw [show ((1 : ℤ) : ℝ) ^ 2 = 1 by norm_num, one_mul, AddCircle.centeredDiff2_def, two_zsmul,
      show (1 + 1 : ℤ) = 2 from rfl, show (1 - 1 : ℤ) = 0 from rfl]
    linarith [norm_add_le (M 2 - (M 1 + M 1)) (M 0), norm_sub_le (M 2) (M 1 + M 1),
      norm_add_le (M 1) (M 1), h0 2, h0 1, h0 0]
  · have hrew : AddCircle.centeredDiff2 M k =
        M ((k - 1) + 2) - (2 : ℤ) • M ((k - 1) + 1) + M (k - 1) := by
      simp only [AddCircle.centeredDiff2_def, show (k - 1) + 2 = k + 1 by omega,
        show (k - 1) + 1 = k by omega]
    have hle : (k : ℝ) ^ 2 ≤ 4 * ((k - 1 : ℤ) : ℝ) ^ 2 := by
      have habs : |k| ≤ 2 * |k - 1| := by
        rcases le_or_gt 0 k with h | h <;>
          [rw [abs_of_nonneg h, abs_of_nonneg (by omega)];
           rw [abs_of_neg h, abs_of_neg (by omega)]] <;> omega
      have hsq := pow_le_pow_left₀ (abs_nonneg (k : ℝ))
        (by exact_mod_cast habs : |(k : ℝ)| ≤ 2 * |((k - 1 : ℤ) : ℝ)|) 2
      rw [sq_abs, mul_pow, sq_abs] at hsq; linarith
    rw [hrew]
    calc (k : ℝ) ^ 2 * ‖M ((k - 1) + 2) - (2 : ℤ) • M ((k - 1) + 1) + M (k - 1)‖
        ≤ 4 * (((k - 1 : ℤ) : ℝ) ^ 2 *
            ‖M ((k - 1) + 2) - (2 : ℤ) • M ((k - 1) + 1) + M (k - 1)‖) := by
          rw [← mul_assoc]; gcongr
      _ ≤ 4 * C₂ := by gcongr; exact h2f (k - 1)
      _ ≤ 4 * C₂ + 4 * C₀ := by linarith

/-- Uniqueness by Bochner Fourier coefficients on `PeriodicHolderSpace (2 * π) β E`. -/
theorem PeriodicHolderSpace.ext_fourierCoeffL {β : ℝ≥0} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [CompleteSpace E] {u v : PeriodicHolderSpace (2 * Real.pi) β E}
    (h : ∀ k : ℤ, PeriodicHolderSpace.fourierCoeffL k u = PeriodicHolderSpace.fourierCoeffL k v) :
    u = v :=
  sub_eq_zero.mp (PeriodicHolderSpace.eq_zero_of_forall_fourierCoeffL_eq_zero fun k ↦ by
    rw [map_sub, h k, sub_self])

/-- Postcomposing with a continuous `ℂ`-linear map commutes with Bochner Fourier coefficients. -/
theorem PeriodicHolderSpace.fourierCoeffL_compLeftCLM {β : ℝ≥0} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [CompleteSpace F]
    (L : E →L[ℂ] F) (k : ℤ) (u : PeriodicHolderSpace (2 * Real.pi) β E) :
    PeriodicHolderSpace.fourierCoeffL k (PeriodicHolderSpace.compLeftCLM L u) =
      L (PeriodicHolderSpace.fourierCoeffL k u) := by
  rw [PeriodicHolderSpace.fourierCoeffL_def, PeriodicHolderSpace.fourierCoeffL_def,
    show L ((2 * Real.pi)⁻¹ • _) = (2 * Real.pi)⁻¹ • L _ from (L.restrictScalars ℝ).map_smul _ _]
  congr 1
  have hint : IntervalIntegrable (fun t : ℝ ↦
      Complex.exp (-((k : ℂ) * (t : ℂ) * Complex.I)) • u t) volume 0 (2 * Real.pi) :=
    ((by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-((k : ℂ) * (t : ℂ) * Complex.I))).smul u.continuous).intervalIntegrable _ _
  rw [← L.intervalIntegral_comp_comm hint]
  exact intervalIntegral.integral_congr fun t _ ↦ by
    rw [PeriodicHolderSpace.compLeftCLM_apply, map_smul]

end TauCeti
