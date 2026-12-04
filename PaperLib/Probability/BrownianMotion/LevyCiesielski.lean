module

public import PaperLib.Probability.FunctionalLimit.BrownianGluing
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.BrownianMotion.Filtered

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.SubGaussian

/-!
# Wiener Measure and Brownian Motion via the Lévy–Ciesielski Schauder Construction

This module constructs standard Wiener measure on `C(unitInterval, ℝ)` and continuous real
Brownian motion on `[0, ∞)` via the Lévy–Ciesielski Schauder series on
`Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)`:
- Dyadic Schauder tents (`schauderTent`, `schauderLevelSum`) with disjoint open supports.
- Measurable path series (`levyCiesielskiPath`), a.s. convergence (`ae_summable_schauderLevelSum`),
  and dyadic Haar covariance limit (`schauderCovSum`, `tendsto_schauderCovSum`).
- Identification with `IsWienerMeasure 1` (`isWienerMeasure_levyCiesielskiWienerMeasure`),
  non-degeneracy (`levyCiesielskiWienerMeasure_ne_dirac_zero`), and continuous filtered
  Brownian motion (`levyCiesielskiStdMeasure`, `exists_standard_brownian_motion_levyCiesielski`).
-/

public section

open Filter MeasureTheory Set TopologicalSpace WithLp
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Dyadic Schauder tents and level sums -/

section SchauderTent

/-- Piecewise linear dyadic Schauder tent on `unitInterval` at scale `m` and cell `k`, supported
on `[k / 2^m, (k + 1) / 2^m]` with peak `2 ^ (-(m + 2 : ℝ) / 2)` at `(2 * k + 1) / 2^(m + 1)`. -/
noncomputable def schauderTent (m k : ℕ) : C(unitInterval, ℝ) where
  toFun t := √((2 : ℝ) ^ m) *
    (max 0 (min (t : ℝ) ((2 * (k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (m + 1)) -
        (k : ℝ) * (2 : ℝ)⁻¹ ^ m) -
      max 0 (min (t : ℝ) (((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m) -
        (2 * (k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (m + 1)))
  continuous_toFun := by fun_prop

/-- Function-level unfolding of `ProbabilityTheory.schauderTent`. -/
theorem schauderTent_def (m k : ℕ) :
    ⇑(schauderTent m k) = fun t : unitInterval ↦ √((2 : ℝ) ^ m) *
      (max 0 (min (t : ℝ) ((2 * (k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (m + 1)) -
          (k : ℝ) * (2 : ℝ)⁻¹ ^ m) -
        max 0 (min (t : ℝ) (((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m) -
          (2 * (k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (m + 1))) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.schauderTent`. -/
@[grind =]
theorem schauderTent_apply (m k : ℕ) (t : unitInterval) :
    schauderTent m k t = √((2 : ℝ) ^ m) *
      (max 0 (min (t : ℝ) ((2 * (k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (m + 1)) -
          (k : ℝ) * (2 : ℝ)⁻¹ ^ m) -
        max 0 (min (t : ℝ) (((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m) -
          (2 * (k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (m + 1))) := by rfl

private lemma two_mul_inv_two_pow_succ (m : ℕ) :
    2 * (2 : ℝ)⁻¹ ^ (m + 1) = (2 : ℝ)⁻¹ ^ m := by rw [pow_succ]; ring

private lemma min_sub_min_eq_max_zero_sub {a b x : ℝ} (hab : a ≤ b) :
    min x b - min x a = max 0 (min x b - a) := by
  rcases le_total x a with hxa | hax
  · rw [min_eq_left (hxa.trans hab), min_eq_left hxa, sub_self, max_eq_left (sub_nonpos.mpr hxa)]
  · rw [min_eq_right hax, max_eq_right (sub_nonneg.mpr (le_min hax hab))]

private lemma schauderTent_eq_min_sub (m k : ℕ) (t : unitInterval) :
    schauderTent m k t = √((2 : ℝ) ^ m) *
      ((min (t : ℝ) ((2 * (k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (m + 1)) -
          min (t : ℝ) ((k : ℝ) * (2 : ℝ)⁻¹ ^ m)) -
        (min (t : ℝ) (((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m) -
          min (t : ℝ) ((2 * (k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (m + 1)))) := by
  have hpow : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (m + 1) := by positivity
  rw [schauderTent_apply,
    min_sub_min_eq_max_zero_sub (by rw [← two_mul_inv_two_pow_succ m]; linarith),
    min_sub_min_eq_max_zero_sub (by rw [← two_mul_inv_two_pow_succ m]; linarith)]

/-- Below the left endpoint `k * 2⁻ᵐ`, `schauderTent m k t = 0`. -/
theorem schauderTent_eq_zero_of_le_left {m k : ℕ} {t : unitInterval}
    (ht : (t : ℝ) ≤ (k : ℝ) * (2 : ℝ)⁻¹ ^ m) : schauderTent m k t = 0 := by
  have hpow : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (m + 1) := by positivity
  rw [schauderTent_eq_min_sub, min_eq_left ht,
    min_eq_left (ht.trans (by rw [← two_mul_inv_two_pow_succ m]; linarith)),
    min_eq_left (ht.trans (by rw [← two_mul_inv_two_pow_succ m]; linarith))]; ring

/-- Above the right endpoint `(k + 1) * 2⁻ᵐ`, `schauderTent m k t = 0`. -/
theorem schauderTent_eq_zero_of_right_le {m k : ℕ} {t : unitInterval}
    (ht : ((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m ≤ (t : ℝ)) : schauderTent m k t = 0 := by
  have hpow : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (m + 1) := by positivity
  have h1 : (2 * (k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (m + 1) ≤ ((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m := by
    rw [← two_mul_inv_two_pow_succ m]; linarith
  have h2 : (k : ℝ) * (2 : ℝ)⁻¹ ^ m ≤ ((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m := by
    rw [← two_mul_inv_two_pow_succ m]; linarith
  rw [schauderTent_eq_min_sub, min_eq_right ht, min_eq_right (h1.trans ht),
    min_eq_right (h2.trans ht), ← two_mul_inv_two_pow_succ m]; ring

/-- Outside the open dyadic cell `(k * 2⁻ᵐ, (k + 1) * 2⁻ᵐ)`, `schauderTent m k t = 0`. -/
theorem schauderTent_eq_zero_of_notMem_Ioo {m k : ℕ} {t : unitInterval}
    (ht : (t : ℝ) ∉ Set.Ioo ((k : ℝ) * (2 : ℝ)⁻¹ ^ m) (((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m)) :
    schauderTent m k t = 0 := by
  rcases le_or_gt (t : ℝ) ((k : ℝ) * (2 : ℝ)⁻¹ ^ m) with hle | hgt
  · exact schauderTent_eq_zero_of_le_left hle
  · exact schauderTent_eq_zero_of_right_le (le_of_not_gt fun hlt ↦ ht ⟨hgt, hlt⟩)

/-- Every dyadic Schauder tent function is nonnegative on `unitInterval`. -/
theorem schauderTent_nonneg (m k : ℕ) (t : unitInterval) : 0 ≤ schauderTent m k t := by
  have hpow : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (m + 1) := by positivity
  rw [schauderTent_apply, ← two_mul_inv_two_pow_succ m]
  refine mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr (max_le (le_max_left _ _) ?_))
  rcases le_total (t : ℝ) ((2 * (k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (m + 1)) with ht | ht
  · rw [min_eq_left ht, min_eq_left (by linarith)]; exact le_trans (by linarith) (le_max_right _ _)
  · rw [min_eq_right ht]
    exact le_trans (by linarith [min_le_right (t : ℝ) (((k : ℝ) + 1) * (2 * (2 : ℝ)⁻¹ ^ (m + 1)))])
      (le_max_right _ _)

private lemma sqrt_inv_two_pow : ∀ m : ℕ, √((2 : ℝ)⁻¹ ^ m) = (√(2 : ℝ)⁻¹) ^ m
  | 0 => by simp
  | m + 1 => by rw [pow_succ, Real.sqrt_mul (by positivity), sqrt_inv_two_pow m, pow_succ]

private lemma sqrt_two_pow_mul_inv_succ (m : ℕ) :
    √((2 : ℝ) ^ m) * (2 : ℝ)⁻¹ ^ (m + 1) = (2 : ℝ)⁻¹ * (√(2 : ℝ)⁻¹) ^ m := by
  have hmul : (2 : ℝ) ^ m * ((2 : ℝ)⁻¹ ^ m * (2 : ℝ)⁻¹ ^ m) = (2 : ℝ)⁻¹ ^ m := by
    rw [← mul_assoc, inv_pow, mul_inv_cancel₀ (by positivity), one_mul]
  rw [pow_succ', mul_left_comm, ← Real.sqrt_mul_self (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ m),
    ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m), hmul, sqrt_inv_two_pow, mul_comm]

/-- Pointwise upper bound on `schauderTent m k t` by `(2 : ℝ)⁻¹ * (√(2 : ℝ)⁻¹) ^ m`. -/
theorem schauderTent_le (m k : ℕ) (t : unitInterval) :
    schauderTent m k t ≤ (2 : ℝ)⁻¹ * (√(2 : ℝ)⁻¹) ^ m := by
  rw [← sqrt_two_pow_mul_inv_succ m, schauderTent_apply]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have hsub : min (t : ℝ) ((2 * (k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (m + 1)) -
      (k : ℝ) * (2 : ℝ)⁻¹ ^ m ≤ (2 : ℝ)⁻¹ ^ (m + 1) := by
    rw [← two_mul_inv_two_pow_succ m]
    linarith [min_le_right (t : ℝ) ((2 * (k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (m + 1))]
  linarith [max_le (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (m + 1)) hsub,
    le_max_left (0 : ℝ) (min (t : ℝ) (((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m) -
      (2 * (k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (m + 1))]

/-- Uniform supremum norm bound `‖schauderTent m k‖ ≤ (2 : ℝ)⁻¹ * (√(2 : ℝ)⁻¹) ^ m`. -/
theorem norm_schauderTent_le (m k : ℕ) :
    ‖schauderTent m k‖ ≤ (2 : ℝ)⁻¹ * (√(2 : ℝ)⁻¹) ^ m :=
  (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (schauderTent_nonneg m k t)]; exact schauderTent_le m k t

/-- At `t = 0`, every Schauder tent vanishes. -/
@[simp, grind =]
theorem schauderTent_apply_zero (m k : ℕ) : schauderTent m k 0 = 0 :=
  schauderTent_eq_zero_of_le_left (by positivity)

/-- At `t = 1`, every Schauder tent vanishes. -/
@[simp, grind =]
theorem schauderTent_apply_one (m k : ℕ) : schauderTent m k 1 = 0 := by
  have hone : (2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ m = 1 := by rw [inv_pow, mul_inv_cancel₀ (by positivity)]
  rcases le_or_gt (2 ^ m) k with hk | hk
  · exact schauderTent_eq_zero_of_le_left <| hone.symm.trans_le <| mul_le_mul_of_nonneg_right
      (by exact_mod_cast hk) (by positivity)
  · exact schauderTent_eq_zero_of_right_le <| (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.succ_le_of_lt hk) (by positivity)).trans_eq hone

/-- Level-`m` Schauder partial sum `∑ k < 2^m, ω (2^m + k) • schauderTent m k` in
`C(unitInterval, ℝ)`. -/
noncomputable def schauderLevelSum (m : ℕ) (ω : ℕ → ℝ) : C(unitInterval, ℝ) :=
  ∑ k ∈ Finset.range (2 ^ m), ω (2 ^ m + k) • schauderTent m k

/-- Definitional expansion of `ProbabilityTheory.schauderLevelSum`. -/
theorem schauderLevelSum_def (m : ℕ) (ω : ℕ → ℝ) :
    schauderLevelSum m ω = ∑ k ∈ Finset.range (2 ^ m), ω (2 ^ m + k) • schauderTent m k := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.schauderLevelSum m ω` at `t : unitInterval`. -/
@[grind =]
theorem schauderLevelSum_apply (m : ℕ) (ω : ℕ → ℝ) (t : unitInterval) :
    schauderLevelSum m ω t = ∑ k ∈ Finset.range (2 ^ m), ω (2 ^ m + k) * schauderTent m k t := by
  simp [schauderLevelSum, ContinuousMap.coe_sum, smul_eq_mul]

/-- At `t = 0`, `schauderLevelSum m ω 0 = 0`. -/
@[simp, grind =]
theorem schauderLevelSum_apply_zero (m : ℕ) (ω : ℕ → ℝ) : schauderLevelSum m ω 0 = 0 := by
  simp [schauderLevelSum_apply]

/-- At `t = 1`, `schauderLevelSum m ω 1 = 0`. -/
@[simp, grind =]
theorem schauderLevelSum_apply_one (m : ℕ) (ω : ℕ → ℝ) : schauderLevelSum m ω 1 = 0 := by
  simp [schauderLevelSum_apply]

/-- Uniform norm bound on `schauderLevelSum m ω` given `|ω (2^m + k)| ≤ C` for all `k < 2^m`. -/
theorem norm_schauderLevelSum_le_of_forall {m : ℕ} {ω : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hω : ∀ k ∈ Finset.range (2 ^ m), |ω (2 ^ m + k)| ≤ C) :
    ‖schauderLevelSum m ω‖ ≤ C * ((2 : ℝ)⁻¹ * (√(2 : ℝ)⁻¹) ^ m) := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
  rw [schauderLevelSum_apply, Real.norm_eq_abs]
  by_cases hmem : ∃ k₀ ∈ Finset.range (2 ^ m),
      (t : ℝ) ∈ Set.Ioo ((k₀ : ℝ) * (2 : ℝ)⁻¹ ^ m) (((k₀ : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m)
  · obtain ⟨k₀, hk₀, ht₀⟩ := hmem
    rw [Finset.sum_eq_single k₀]
    · rw [abs_mul, abs_of_nonneg (schauderTent_nonneg m k₀ t)]
      exact mul_le_mul (hω k₀ hk₀) (schauderTent_le m k₀ t) (schauderTent_nonneg m k₀ t) hC
    · intro k _ hkne; rw [schauderTent_eq_zero_of_notMem_Ioo fun ht ↦ ?_, mul_zero]
      have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m := by positivity
      have hk1 : k < k₀ + 1 := by exact_mod_cast lt_of_mul_lt_mul_right (ht.1.trans ht₀.2) hpos.le
      have hk2 : k₀ < k + 1 := by exact_mod_cast lt_of_mul_lt_mul_right (ht₀.1.trans ht.2) hpos.le
      exact hkne (by omega)
    · exact fun hk₀_not ↦ absurd hk₀ hk₀_not
  · push Not at hmem
    rw [Finset.sum_eq_zero fun k hk ↦ by
      rw [schauderTent_eq_zero_of_notMem_Ioo (hmem k hk), mul_zero], abs_zero]; positivity

/-- Uniform norm bound on `schauderLevelSum m ω` using the level supremum
`Finset.sup' (Finset.range (2 ^ m)) _ (fun k ↦ |ω (2 ^ m + k)|)`. -/
theorem norm_schauderLevelSum_le (m : ℕ) (ω : ℕ → ℝ) :
    ‖schauderLevelSum m ω‖ ≤
      ((Finset.range (2 ^ m)).sup' (Finset.nonempty_range_iff.mpr (by positivity))
        (fun k ↦ |ω (2 ^ m + k)|)) * ((2 : ℝ)⁻¹ * (√(2 : ℝ)⁻¹) ^ m) :=
  norm_schauderLevelSum_le_of_forall ((abs_nonneg _).trans
    (Finset.le_sup' (fun k ↦ |ω (2 ^ m + k)|) (Finset.mem_range.mpr (by positivity))))
    fun _ hk ↦ Finset.le_sup' (fun k ↦ |ω (2 ^ m + k)|) hk

end SchauderTent

/-! ### Lévy–Ciesielski series, measurability, and almost-sure convergence -/

section LevyCiesielskiPath

/-- Classical Lévy–Ciesielski path map `(ℕ → ℝ) → C(unitInterval, ℝ)` summing `ω 0 • t` and
`∑' m, schauderLevelSum m ω` when norm-summable, and `0` otherwise. -/
noncomputable def levyCiesielskiPath (ω : ℕ → ℝ) : C(unitInterval, ℝ) :=
  let := Classical.dec (Summable fun m ↦ ‖schauderLevelSum m ω‖)
  if Summable (fun m ↦ ‖schauderLevelSum m ω‖) then
    ω 0 • ContinuousMap.mk (fun t : unitInterval ↦ (t : ℝ)) continuous_subtype_val +
      ∑' m : ℕ, schauderLevelSum m ω
  else 0

/-- Definitional expansion of `ProbabilityTheory.levyCiesielskiPath`. -/
theorem levyCiesielskiPath_def (ω : ℕ → ℝ) :
    levyCiesielskiPath ω =
      let := Classical.dec (Summable fun m ↦ ‖schauderLevelSum m ω‖)
      if Summable (fun m ↦ ‖schauderLevelSum m ω‖) then
        ω 0 • ContinuousMap.mk (fun t : unitInterval ↦ (t : ℝ)) continuous_subtype_val +
          ∑' m : ℕ, schauderLevelSum m ω
      else 0 := by rfl

/-- Explicit series expansion of `levyCiesielskiPath ω` under norm summability. -/
theorem levyCiesielskiPath_of_summable {ω : ℕ → ℝ}
    (hω : Summable (fun m ↦ ‖schauderLevelSum m ω‖)) :
    levyCiesielskiPath ω =
      ω 0 • ContinuousMap.mk (fun t : unitInterval ↦ (t : ℝ)) continuous_subtype_val +
        ∑' m : ℕ, schauderLevelSum m ω := by classical simp [levyCiesielskiPath_def, hω]

/-- Pointwise partial-sum limit for `levyCiesielskiPath ω t` under norm summability. -/
theorem tendsto_levyCiesielskiPath_apply_of_summable {ω : ℕ → ℝ}
    (hω : Summable (fun m ↦ ‖schauderLevelSum m ω‖)) (t : unitInterval) :
    Tendsto (fun M : ℕ ↦ ω 0 * (t : ℝ) + ∑ m ∈ Finset.range M, schauderLevelSum m ω t)
      atTop (𝓝 (levyCiesielskiPath ω t)) := by
  have heval : HasSum (fun m ↦ schauderLevelSum m ω t) ((∑' m : ℕ, schauderLevelSum m ω) t) :=
    (Summable.of_norm hω).hasSum.map (ContinuousMap.evalCLM ℝ t)
      (ContinuousMap.evalCLM ℝ t).continuous
  rw [levyCiesielskiPath_of_summable hω]; simpa using tendsto_const_nhds.add heval.tendsto_sum_nat

/-- Every Lévy–Ciesielski path vanishes at `t = 0`. -/
@[simp, grind =]
theorem levyCiesielskiPath_apply_zero (ω : ℕ → ℝ) : levyCiesielskiPath ω 0 = 0 := by
  by_cases hω : Summable (fun m ↦ ‖schauderLevelSum m ω‖)
  · have hlim := tendsto_levyCiesielskiPath_apply_of_summable hω 0
    simp only [show ((0 : unitInterval) : ℝ) = 0 from rfl, mul_zero, schauderLevelSum_apply_zero,
      Finset.sum_const_zero, add_zero] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  · classical simp [levyCiesielskiPath_def, hω]

/-- Each Schauder level sum `ω ↦ schauderLevelSum m ω` is Borel measurable into
`C(unitInterval, ℝ)`. -/
@[fun_prop]
theorem measurable_schauderLevelSum (m : ℕ) : Measurable (schauderLevelSum m) := by
  rw [ContinuousMap.measurable_iff_eval_of_dense dense_univ]; intro t _
  simp only [schauderLevelSum_apply]
  exact Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply (2 ^ m + k)).mul_const _

/-- The convergence event `{ω | Summable (fun m ↦ ‖schauderLevelSum m ω‖)}` is measurable. -/
theorem measurableSet_summable_schauderLevelSum :
    MeasurableSet {ω : ℕ → ℝ | Summable (fun m ↦ ‖schauderLevelSum m ω‖)} := by
  have heq : {ω : ℕ → ℝ | Summable (fun m ↦ ‖schauderLevelSum m ω‖)} =
      ⋃ K : ℕ, ⋂ N : ℕ, {ω : ℕ → ℝ | ∑ m ∈ Finset.range N, ‖schauderLevelSum m ω‖ ≤ (K : ℝ)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    refine ⟨fun h ↦ ?_, fun ⟨K, hK⟩ ↦ summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hK⟩
    obtain ⟨K, hK⟩ := exists_nat_ge (∑' m : ℕ, ‖schauderLevelSum m ω‖)
    exact ⟨K, fun N ↦ (h.sum_le_tsum (Finset.range N) (fun _ _ ↦ norm_nonneg _)).trans hK⟩
  rw [heq]; exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun _ ↦ measurableSet_le
    (Finset.measurable_sum _ fun m _ ↦
      continuous_norm.measurable.comp (measurable_schauderLevelSum m)) measurable_const

/-- `levyCiesielskiPath` is Borel measurable from `ℕ → ℝ` to `C(unitInterval, ℝ)`. -/
@[fun_prop]
theorem measurable_levyCiesielskiPath : Measurable levyCiesielskiPath := by
  classical
  rw [ContinuousMap.measurable_iff_eval_of_dense dense_univ]; intro t _
  let S : Set (ℕ → ℝ) := {ω | Summable (fun m ↦ ‖schauderLevelSum m ω‖)}
  let F (N : ℕ) (ω : ℕ → ℝ) : ℝ :=
    if ω ∈ S then ω 0 * (t : ℝ) + ∑ m ∈ Finset.range N, schauderLevelSum m ω t else 0
  have hF_meas (N : ℕ) : Measurable (F N) := Measurable.ite measurableSet_summable_schauderLevelSum
    (((measurable_pi_apply 0).mul_const _).add (Finset.measurable_sum _ fun m _ ↦
      (ContinuousMap.measurable_eval t).comp (measurable_schauderLevelSum m))) measurable_const
  refine measurable_of_tendsto_metrizable hF_meas (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  by_cases hω : ω ∈ S
  · simpa [F, hω] using tendsto_levyCiesielskiPath_apply_of_summable hω t
  · have hns : ¬Summable (fun m ↦ ‖schauderLevelSum m ω‖) := hω
    simp [F, hω, levyCiesielskiPath_def, hns]

/-- Product measure of i.i.d. standard Gaussian coordinates on `ℕ → ℝ`. -/
noncomputable def levyCiesielskiBaseMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)

/-- Definitional expansion of `ProbabilityTheory.levyCiesielskiBaseMeasure`. -/
theorem levyCiesielskiBaseMeasure_def :
    levyCiesielskiBaseMeasure = Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) := by rfl

/-- `levyCiesielskiBaseMeasure` is a probability measure. -/
instance isProbabilityMeasure_levyCiesielskiBaseMeasure :
    IsProbabilityMeasure levyCiesielskiBaseMeasure := by
  rw [levyCiesielskiBaseMeasure_def]; infer_instance

/-- Pushforward of `levyCiesielskiBaseMeasure` under `levyCiesielskiPath` on
`C(unitInterval, ℝ)`. -/
noncomputable def levyCiesielskiWienerMeasure : Measure C(unitInterval, ℝ) :=
  levyCiesielskiBaseMeasure.map levyCiesielskiPath

/-- Definitional expansion of `ProbabilityTheory.levyCiesielskiWienerMeasure`. -/
theorem levyCiesielskiWienerMeasure_def :
    levyCiesielskiWienerMeasure = levyCiesielskiBaseMeasure.map levyCiesielskiPath := by rfl

/-- `levyCiesielskiWienerMeasure` is a probability measure on `C(unitInterval, ℝ)`. -/
instance isProbabilityMeasure_levyCiesielskiWienerMeasure :
    IsProbabilityMeasure levyCiesielskiWienerMeasure := by
  rw [levyCiesielskiWienerMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_levyCiesielskiPath.aemeasurable).mpr
    inferInstance

private lemma levyCiesielskiBaseMeasure_abs_ge_le (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    levyCiesielskiBaseMeasure {ω : ℕ → ℝ | r ≤ |ω n|} ≤
      ENNReal.ofReal (2 * Real.exp (-r ^ 2 / 2)) := by
  have hG : HasSubgaussianMGF id (1 : ℝ≥0) (gaussianReal 0 1) :=
    ⟨integrable_exp_mul_gaussianReal, fun t ↦ by rw [mgf_id_gaussianReal]; simp⟩
  have hlaw : HasLaw (fun ω : ℕ → ℝ ↦ ω n) (gaussianReal 0 1) levyCiesielskiBaseMeasure :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) n).hasLaw
  have hsub : HasSubgaussianMGF (fun ω : ℕ → ℝ ↦ ω n) (1 : ℝ≥0) levyCiesielskiBaseMeasure :=
    (HasSubgaussianMGF.of_map (X := (id : ℝ → ℝ)) hlaw.aemeasurable
      (hlaw.map_eq.symm ▸ hG)).congr (.of_forall fun _ ↦ rfl)
  have hsub_union : {ω : ℕ → ℝ | r ≤ |ω n|} ⊆
      {ω : ℕ → ℝ | r ≤ ω n} ∪ {ω : ℕ → ℝ | r ≤ -ω n} := fun ω hω ↦ by
    change r ≤ |ω n| at hω; rcases abs_cases (ω n) with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl (by change r ≤ ω n; linarith)
    · exact Or.inr (by change r ≤ -ω n; linarith)
  calc
    levyCiesielskiBaseMeasure {ω : ℕ → ℝ | r ≤ |ω n|}
        ≤ ENNReal.ofReal (levyCiesielskiBaseMeasure.real {ω : ℕ → ℝ | r ≤ ω n}) +
            ENNReal.ofReal (levyCiesielskiBaseMeasure.real {ω : ℕ → ℝ | r ≤ -ω n}) := by
          rw [ofReal_measureReal, ofReal_measureReal]
          exact (measure_mono hsub_union).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (Real.exp (-r ^ 2 / 2)) + ENNReal.ofReal (Real.exp (-r ^ 2 / 2)) := by
          gcongr <;> [simpa using hsub.measure_ge_le hr; simpa using hsub.neg.measure_ge_le hr]
    _ = ENNReal.ofReal (2 * Real.exp (-r ^ 2 / 2)) := by
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

/-- **Almost-sure uniform convergence of the Lévy–Ciesielski Schauder series**: under
`levyCiesielskiBaseMeasure`, `∑' m, ‖schauderLevelSum m ω‖` converges almost surely. -/
theorem ae_summable_schauderLevelSum :
    ∀ᵐ ω ∂levyCiesielskiBaseMeasure, Summable (fun m ↦ ‖schauderLevelSum m ω‖) := by
  let bad (m : ℕ) : Set (ℕ → ℝ) :=
    ⋃ k ∈ Finset.range (2 ^ m), {ω : ℕ → ℝ | 2 * √((m : ℝ) + 2) ≤ |ω (2 ^ m + k)|}
  have hbad_le (m : ℕ) : levyCiesielskiBaseMeasure (bad m) ≤
      ENNReal.ofReal (2 * Real.exp (-4) * ((2 : ℝ) * Real.exp (-2)) ^ m) := by
    let r : ℝ := 2 * √((m : ℝ) + 2)
    have hexp : Real.exp (-r ^ 2 / 2) = Real.exp (-4) * (Real.exp (-2)) ^ m := by
      have hr2 : r ^ 2 = 4 * ((m : ℝ) + 2) := by
        dsimp [r]; rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
      rw [hr2, show -(4 * ((m : ℝ) + 2)) / 2 = (-4 : ℝ) + (m : ℝ) * (-2 : ℝ) by ring,
        Real.exp_add, Real.exp_nat_mul]
    refine ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k _ ↦
      levyCiesielskiBaseMeasure_abs_ge_le (2 ^ m + k) (by positivity))).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast (2 ^ m),
      ← ENNReal.ofReal_mul (by positivity), hexp]; congr 1; push_cast; ring
  have hratio_lt : (2 : ℝ) * Real.exp (-2) < 1 := by
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have h4 : (2 : ℝ) * 2 < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    rw [Real.exp_neg, ← div_eq_mul_inv]; exact (div_lt_one (Real.exp_pos 2)).mpr (by linarith)
  have hsum_bad : ∑' m : ℕ, levyCiesielskiBaseMeasure (bad m) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbad_le)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      ((summable_geometric_of_lt_one (by positivity) hratio_lt).mul_left _)]
    exact ENNReal.ofReal_ne_top
  have hgeom_sqrt : Summable (fun m : ℕ ↦ ((m : ℝ) + 2) * (√(2 : ℝ)⁻¹) ^ m) := by
    have hr : ‖√(2 : ℝ)⁻¹‖ < 1 := by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact (Real.sqrt_lt' one_pos).mpr (by norm_num)
    simpa [add_mul] using (summable_pow_mul_geometric_of_norm_lt_one 1 hr).add
      ((summable_pow_mul_geometric_of_norm_lt_one 0 hr).mul_left 2)
  filter_upwards [ae_eventually_notMem hsum_bad] with ω hω
  refine Summable.of_norm_bounded_eventually_nat hgeom_sqrt ?_
  filter_upwards [hω] with m hm
  have hbound : ∀ k ∈ Finset.range (2 ^ m), |ω (2 ^ m + k)| ≤ 2 * √((m : ℝ) + 2) := fun k hk ↦ by
    by_contra hlt; exact hm (Set.mem_iUnion₂.mpr ⟨k, hk, le_of_not_ge hlt⟩)
  have hsqrt : √((m : ℝ) + 2) ≤ (m : ℝ) + 2 :=
    (Real.sqrt_le_sqrt (by nlinarith : (m : ℝ) + 2 ≤ ((m : ℝ) + 2) ^ 2)).trans_eq
      (Real.sqrt_sq (by linarith))
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  refine (norm_schauderLevelSum_le_of_forall (by positivity) hbound).trans ?_
  rw [show 2 * √((m : ℝ) + 2) * ((2 : ℝ)⁻¹ * (√(2 : ℝ)⁻¹) ^ m) =
    √((m : ℝ) + 2) * (√(2 : ℝ)⁻¹) ^ m by ring]
  exact mul_le_mul_of_nonneg_right hsqrt (by positivity)

end LevyCiesielskiPath

/-! ### Dyadic covariance series and convergence to `min s t` -/

section CovarianceSeries

/-- Truncated Lévy–Ciesielski covariance series
`s * t + ∑ m < M, ∑ k < 2^m, schauderTent m k s * schauderTent m k t`. -/
noncomputable def schauderCovSum (M : ℕ) (s t : unitInterval) : ℝ :=
  (s : ℝ) * (t : ℝ) +
    ∑ m ∈ Finset.range M, ∑ k ∈ Finset.range (2 ^ m), schauderTent m k s * schauderTent m k t

/-- Definitional expansion of `ProbabilityTheory.schauderCovSum`. -/
theorem schauderCovSum_def (M : ℕ) (s t : unitInterval) :
    schauderCovSum M s t = (s : ℝ) * (t : ℝ) +
      ∑ m ∈ Finset.range M, ∑ k ∈ Finset.range (2 ^ m),
        schauderTent m k s * schauderTent m k t := by rfl

private noncomputable def dyadicAvg (M : ℕ) (s : unitInterval) (j : ℕ) : ℝ :=
  (2 : ℝ) ^ M *
    (min (s : ℝ) (((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ M) - min (s : ℝ) ((j : ℝ) * (2 : ℝ)⁻¹ ^ M))

private lemma dyadicAvg_bounds (M : ℕ) (s : unitInterval) (j : ℕ) :
    0 ≤ dyadicAvg M s j ∧ dyadicAvg M s j ≤ 1 := by
  have hpow : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ M := by positivity
  refine ⟨mul_nonneg (by positivity) (sub_nonneg.mpr (min_le_min_left _ (by linarith))), ?_⟩
  have hdiff : min (s : ℝ) (((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ M) -
      min (s : ℝ) ((j : ℝ) * (2 : ℝ)⁻¹ ^ M) ≤ (2 : ℝ)⁻¹ ^ M := by
    rcases le_total (s : ℝ) ((j : ℝ) * (2 : ℝ)⁻¹ ^ M) with hs | hs
    · rw [min_eq_left (hs.trans (by linarith)), min_eq_left hs, sub_self]; exact hpow
    · rw [min_eq_right hs]; linarith [min_le_right (s : ℝ) (((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ M)]
  exact (mul_le_mul_of_nonneg_left hdiff (by positivity)).trans_eq
    (by rw [inv_pow, mul_inv_cancel₀ (by positivity)])

private lemma dyadicAvg_eq_zero_of_le {M j : ℕ} {s : unitInterval}
    (hs : (s : ℝ) ≤ (j : ℝ) * (2 : ℝ)⁻¹ ^ M) : dyadicAvg M s j = 0 := by
  have hpow : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ M := by positivity
  rw [dyadicAvg, min_eq_left (hs.trans (by linarith)), min_eq_left hs, sub_self, mul_zero]

private lemma dyadicAvg_eq_one_of_le {M j : ℕ} {s : unitInterval}
    (hs : ((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ M ≤ (s : ℝ)) : dyadicAvg M s j = 1 := by
  have hpow : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ M := by positivity
  rw [dyadicAvg, min_eq_right hs, min_eq_right (by linarith : (j : ℝ) * (2 : ℝ)⁻¹ ^ M ≤ (s : ℝ)),
    show ((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ M - (j : ℝ) * (2 : ℝ)⁻¹ ^ M = (2 : ℝ)⁻¹ ^ M by ring,
    inv_pow, mul_inv_cancel₀ (by positivity)]

private lemma sum_dyadicAvg_eq (M : ℕ) (s : unitInterval) :
    (2 : ℝ)⁻¹ ^ M * ∑ j ∈ Finset.range (2 ^ M), dyadicAvg M s j = (s : ℝ) := by
  have hcancel (j : ℕ) : (2 : ℝ)⁻¹ ^ M * dyadicAvg M s j =
      min (s : ℝ) (((j + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ M) - min (s : ℝ) ((j : ℝ) * (2 : ℝ)⁻¹ ^ M) := by
    rw [dyadicAvg, ← mul_assoc, inv_pow, inv_mul_cancel₀ (by positivity), one_mul]; push_cast; rfl
  rw [Finset.mul_sum]; simp_rw [hcancel]
  rw [Finset.sum_range_sub (fun j : ℕ ↦ min (s : ℝ) ((j : ℝ) * (2 : ℝ)⁻¹ ^ M)) (2 ^ M),
    show ((2 ^ M : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ M = 1 by
      push_cast; rw [inv_pow, mul_inv_cancel₀ (by positivity)],
    Nat.cast_zero, zero_mul, min_eq_left s.2.2, min_eq_right s.2.1, sub_zero]

private lemma dyadicAvg_succ_add_sub (M j : ℕ) (s : unitInterval) :
    (dyadicAvg (M + 1) s (2 * j) + dyadicAvg (M + 1) s (2 * j + 1)) / 2 = dyadicAvg M s j ∧
      (dyadicAvg (M + 1) s (2 * j) - dyadicAvg (M + 1) s (2 * j + 1)) / 2 =
        √((2 : ℝ) ^ M) * schauderTent M j s := by
  have h0 : 2 * (j : ℝ) * (2 : ℝ)⁻¹ ^ (M + 1) = (j : ℝ) * (2 : ℝ)⁻¹ ^ M := by
    rw [← two_mul_inv_two_pow_succ M]; ring
  have h2 : (2 * (j : ℝ) + 1 + 1) * (2 : ℝ)⁻¹ ^ (M + 1) = ((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ M := by
    rw [← two_mul_inv_two_pow_succ M]; ring
  refine ⟨by dsimp [dyadicAvg]; push_cast; rw [h0, h2, pow_succ']; ring, ?_⟩
  rw [schauderTent_eq_min_sub, ← mul_assoc, Real.mul_self_sqrt (by positivity)]
  dsimp [dyadicAvg]; push_cast; rw [h0, h2, pow_succ']; ring

private lemma sum_range_two_mul {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∀ n : ℕ, ∑ k ∈ Finset.range (2 * n), f k = ∑ j ∈ Finset.range n, (f (2 * j) + f (2 * j + 1))
  | 0 => by simp
  | n + 1 => by
      rw [Nat.mul_succ, Finset.sum_range_add, sum_range_two_mul f n, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ]; simp

private lemma schauderCovSum_eq_dyadicAvg (M : ℕ) (s t : unitInterval) :
    schauderCovSum M s t =
      (2 : ℝ)⁻¹ ^ M * ∑ j ∈ Finset.range (2 ^ M), dyadicAvg M s j * dyadicAvg M t j := by
  induction M with
  | zero =>
    have h0 (u : unitInterval) : dyadicAvg 0 u 0 = (u : ℝ) := by
      dsimp [dyadicAvg]; simp [u.2.1, u.2.2]
    simp [schauderCovSum_def, h0 s, h0 t]
  | succ M ih =>
    rw [schauderCovSum_def, Finset.sum_range_succ, ← add_assoc, ← schauderCovSum_def, ih,
      show 2 ^ (M + 1) = 2 * 2 ^ M from by ring, sum_range_two_mul]
    have hpair (j : ℕ) :
        (2 : ℝ)⁻¹ ^ (M + 1) * (dyadicAvg (M + 1) s (2 * j) * dyadicAvg (M + 1) t (2 * j) +
            dyadicAvg (M + 1) s (2 * j + 1) * dyadicAvg (M + 1) t (2 * j + 1)) =
          (2 : ℝ)⁻¹ ^ M * (dyadicAvg M s j * dyadicAvg M t j) +
            schauderTent M j s * schauderTent M j t := by
      have hid (u v u' v' : ℝ) : (1 / 2 : ℝ) * (u * u' + v * v') =
          ((u + v) / 2) * ((u' + v') / 2) + ((u - v) / 2) * ((u' - v') / 2) := by ring
      rw [show (2 : ℝ)⁻¹ ^ (M + 1) = (2 : ℝ)⁻¹ ^ M * (1 / 2 : ℝ) by rw [pow_succ]; ring,
        mul_assoc, hid, (dyadicAvg_succ_add_sub M j s).1, (dyadicAvg_succ_add_sub M j t).1,
        (dyadicAvg_succ_add_sub M j s).2, (dyadicAvg_succ_add_sub M j t).2, mul_add]
      congr 1; rw [show (2 : ℝ)⁻¹ ^ M * (√((2 : ℝ) ^ M) * schauderTent M j s *
          (√((2 : ℝ) ^ M) * schauderTent M j t)) =
        (2 : ℝ)⁻¹ ^ M * (√((2 : ℝ) ^ M) * √((2 : ℝ) ^ M)) *
          (schauderTent M j s * schauderTent M j t) by ring, Real.mul_self_sqrt (by positivity),
        inv_pow, inv_mul_cancel₀ (by positivity), one_mul]
    exact (by rw [Finset.mul_sum]; simp_rw [hpair]; rw [Finset.sum_add_distrib, ← Finset.mul_sum] :
      (2 : ℝ)⁻¹ ^ (M + 1) * ∑ j ∈ Finset.range (2 ^ M), _ = _).symm

private lemma abs_schauderCovSum_sub_min_le_of_le (M : ℕ) {s t : unitInterval}
    (hst : (s : ℝ) ≤ (t : ℝ)) : |schauderCovSum M s t - (s : ℝ)| ≤ (2 : ℝ)⁻¹ ^ M := by
  rw [schauderCovSum_eq_dyadicAvg, ← sum_dyadicAvg_eq M s, ← mul_sub, ← Finset.sum_sub_distrib,
    abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ M),
    show ∑ j ∈ Finset.range (2 ^ M), (dyadicAvg M s j * dyadicAvg M t j - dyadicAvg M s j) =
      ∑ j ∈ Finset.range (2 ^ M), dyadicAvg M s j * (dyadicAvg M t j - 1) from
      Finset.sum_congr rfl fun _ _ ↦ by ring]
  by_cases hcell : ∃ j₀ ∈ Finset.range (2 ^ M),
      (j₀ : ℝ) * (2 : ℝ)⁻¹ ^ M < (s : ℝ) ∧ (t : ℝ) < ((j₀ : ℝ) + 1) * (2 : ℝ)⁻¹ ^ M
  · obtain ⟨j₀, hj₀, hlo, hhi⟩ := hcell
    rw [Finset.sum_eq_single j₀]
    · have hb₁ := dyadicAvg_bounds M s j₀; have hb₂ := dyadicAvg_bounds M t j₀
      have habs : |dyadicAvg M s j₀ * (dyadicAvg M t j₀ - 1)| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hb₁.1, abs_of_nonpos (sub_nonpos.mpr hb₂.2)]; nlinarith
      exact (mul_le_mul_of_nonneg_left habs (by positivity)).trans_eq (mul_one _)
    · intro j _ hjne; by_contra hnz
      have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ M := by positivity
      have hnot1 : ¬ (s : ℝ) ≤ (j : ℝ) * (2 : ℝ)⁻¹ ^ M := fun h ↦ by
        simp [dyadicAvg_eq_zero_of_le h] at hnz
      have hnot2 : ¬ ((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ M ≤ (t : ℝ) := fun h ↦ by
        simp [dyadicAvg_eq_one_of_le h] at hnz
      have hj1 : j < j₀ + 1 := by
        exact_mod_cast
          lt_of_mul_lt_mul_right ((lt_of_not_ge hnot1).trans (hst.trans_lt hhi)) hpos.le
      have hj2 : j₀ < j + 1 := by
        exact_mod_cast
          lt_of_mul_lt_mul_right (hlo.trans (hst.trans_lt (lt_of_not_ge hnot2))) hpos.le
      exact hjne (by omega)
    · exact fun hj₀_not ↦ absurd hj₀ hj₀_not
  · push Not at hcell
    rw [Finset.sum_eq_zero fun j hj ↦ by
      rcases le_or_gt (s : ℝ) ((j : ℝ) * (2 : ℝ)⁻¹ ^ M) with hs | hs
      · simp [dyadicAvg_eq_zero_of_le hs]
      · simp [dyadicAvg_eq_one_of_le (hcell j hj hs)], abs_zero, mul_zero]; positivity

/-- Explicit convergence rate `|schauderCovSum M s t - min s t| ≤ 2⁻¹ ^ M`. -/
theorem abs_schauderCovSum_sub_min_le (M : ℕ) (s t : unitInterval) :
    |schauderCovSum M s t - min (s : ℝ) (t : ℝ)| ≤ (2 : ℝ)⁻¹ ^ M := by
  rcases le_total (s : ℝ) (t : ℝ) with hst | hts
  · rw [min_eq_left hst]; exact abs_schauderCovSum_sub_min_le_of_le M hst
  · rw [min_eq_right hts, show schauderCovSum M s t = schauderCovSum M t s by
      simp only [schauderCovSum_def, mul_comm]]
    exact abs_schauderCovSum_sub_min_le_of_le M hts

/-- Convergence of the Lévy–Ciesielski covariance series `schauderCovSum M s t` to `min s t`. -/
theorem tendsto_schauderCovSum (s t : unitInterval) :
    Tendsto (fun M ↦ schauderCovSum M s t) atTop (𝓝 (min (s : ℝ) (t : ℝ))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun M ↦ abs_schauderCovSum_sub_min_le M s t)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

end CovarianceSeries

/-! ### Wiener measure identification and continuous Brownian motion -/

section WienerAndBrownian

private noncomputable def schauderPartialEval (J : Finset unitInterval) (M : ℕ)
    (ω : ℕ → ℝ) : EuclideanSpace ℝ J :=
  toLp 2 fun s : J ↦ ω 0 * (s.1 : ℝ) + ∑ m ∈ Finset.range M, schauderLevelSum m ω s.1

private noncomputable def schauderDualCoeff (J : Finset unitInterval) (ξ : EuclideanSpace ℝ J)
    (n : ℕ) : ℝ :=
  if n = 0 then ∑ s : J, ξ.ofLp s * (s.1 : ℝ)
  else let m : ℕ := Nat.log 2 n; ∑ s : J, ξ.ofLp s * schauderTent m (n - 2 ^ m) s.1

private lemma schauderDualCoeff_pow_add {J : Finset unitInterval} (ξ : EuclideanSpace ℝ J)
    {m k : ℕ} (hk : k < 2 ^ m) :
    schauderDualCoeff J ξ (2 ^ m + k) = ∑ s : J, ξ.ofLp s * schauderTent m k s.1 := by
  have hlog : Nat.log 2 (2 ^ m + k) = m :=
    (Nat.log_eq_iff (Or.inr ⟨by norm_num, by positivity⟩)).mpr
      ⟨Nat.le_add_right _ _, by rw [pow_succ']; omega⟩
  simp [schauderDualCoeff, hlog]

private lemma sum_range_two_pow_eq {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∀ M : ℕ, ∑ n ∈ Finset.range (2 ^ M), f n =
      f 0 + ∑ m ∈ Finset.range M, ∑ k ∈ Finset.range (2 ^ m), f (2 ^ m + k)
  | 0 => by simp
  | M + 1 => by
      rw [show 2 ^ (M + 1) = 2 ^ M + 2 ^ M by ring, Finset.sum_range_add,
        sum_range_two_pow_eq f M, Finset.sum_range_succ]; abel

private lemma inner_schauderPartialEval_eq (J : Finset unitInterval) (M : ℕ)
    (ξ : EuclideanSpace ℝ J) (ω : ℕ → ℝ) :
    inner ℝ (schauderPartialEval J M ω) ξ =
      ∑ n ∈ Finset.range (2 ^ M), schauderDualCoeff J ξ n * ω n := by
  simp only [PiLp.inner_apply, schauderPartialEval, RCLike.inner_apply, conj_trivial]
  rw [sum_range_two_pow_eq]
  have htail : ∑ m ∈ Finset.range M, ∑ k ∈ Finset.range (2 ^ m),
      schauderDualCoeff J ξ (2 ^ m + k) * ω (2 ^ m + k) =
      ∑ m ∈ Finset.range M, ∑ s : J, ∑ k ∈ Finset.range (2 ^ m),
        ξ.ofLp s * (ω (2 ^ m + k) * schauderTent m k s.1) :=
    Finset.sum_congr rfl fun m _ ↦ (Finset.sum_comm.symm.trans (Finset.sum_congr rfl fun k hk ↦ by
      rw [schauderDualCoeff_pow_add ξ (Finset.mem_range.mp hk), Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)).symm
  rw [show schauderDualCoeff J ξ 0 = ∑ s : J, ξ.ofLp s * (s.1 : ℝ) by simp [schauderDualCoeff],
    htail, Finset.sum_comm]
  simp_rw [mul_add, Finset.sum_add_distrib, schauderLevelSum_apply, Finset.mul_sum]
  congr 1; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_sq_schauderDualCoeff (J : Finset unitInterval) (M : ℕ)
    (ξ : EuclideanSpace ℝ J) :
    ∑ n ∈ Finset.range (2 ^ M), schauderDualCoeff J ξ n ^ 2 =
      ∑ s : J, ∑ t : J, ξ.ofLp s * ξ.ofLp t * schauderCovSum M s.1 t.1 := by
  rw [sum_range_two_pow_eq,
    show schauderDualCoeff J ξ 0 = ∑ s : J, ξ.ofLp s * (s.1 : ℝ) by simp [schauderDualCoeff]]
  have htail : ∑ m ∈ Finset.range M, ∑ k ∈ Finset.range (2 ^ m),
      schauderDualCoeff J ξ (2 ^ m + k) ^ 2 =
      ∑ m ∈ Finset.range M, ∑ s : J, ∑ t : J, ∑ k ∈ Finset.range (2 ^ m),
        ξ.ofLp s * ξ.ofLp t * (schauderTent m k s.1 * schauderTent m k t.1) :=
    Finset.sum_congr rfl fun m _ ↦ by
      have hk_eq : ∑ k ∈ Finset.range (2 ^ m), schauderDualCoeff J ξ (2 ^ m + k) ^ 2 =
          ∑ k ∈ Finset.range (2 ^ m), ∑ s : J, ∑ t : J,
            ξ.ofLp s * ξ.ofLp t * (schauderTent m k s.1 * schauderTent m k t.1) :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [schauderDualCoeff_pow_add ξ (Finset.mem_range.mp hk)]
          simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hk_eq, Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [htail, Finset.sum_comm, show (∑ x : J, ∑ m ∈ Finset.range M, ∑ t : J,
      ∑ k ∈ Finset.range (2 ^ m),
        ξ.ofLp x * ξ.ofLp t * (schauderTent m k x.1 * schauderTent m k t.1)) =
      ∑ x : J, ∑ t : J, ∑ m ∈ Finset.range M, ∑ k ∈ Finset.range (2 ^ m),
        ξ.ofLp x * ξ.ofLp t * (schauderTent m k x.1 * schauderTent m k t.1) from
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
  simp_rw [schauderCovSum_def, mul_add, Finset.sum_add_distrib, Finset.mul_sum, sq,
    Finset.sum_mul, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma integral_char_schauderPartialEval (J : Finset unitInterval) (M : ℕ)
    (ξ : EuclideanSpace ℝ J) :
    ∫ ω, Complex.exp ((inner ℝ (schauderPartialEval J M ω) ξ : ℂ) * Complex.I)
        ∂levyCiesielskiBaseMeasure =
      Complex.exp (-((∑ s : J, ∑ t : J,
        ξ.ofLp s * ξ.ofLp t * schauderCovSum M s.1 t.1 : ℝ) : ℂ) / 2) := by
  have hrew (ω : ℕ → ℝ) :
      Complex.exp ((inner ℝ (schauderPartialEval J M ω) ξ : ℂ) * Complex.I) =
        ∏ n : Finset.range (2 ^ M),
          Complex.exp (((schauderDualCoeff J ξ n.1 * ω n.1 : ℝ) : ℂ) * Complex.I) := by
    rw [inner_schauderPartialEval_eq]; push_cast
    rw [Finset.sum_mul, Complex.exp_sum, ← Finset.prod_attach (Finset.range (2 ^ M))
        (fun n ↦ Complex.exp (↑(schauderDualCoeff J ξ n) * ↑(ω n) * Complex.I))]; rfl
  simp_rw [hrew]
  have hindep : iIndepFun (fun (n : Finset.range (2 ^ M)) (ω : ℕ → ℝ) ↦ ω n.1)
      levyCiesielskiBaseMeasure :=
    (iIndepFun_infinitePi fun _ ↦ measurable_id).precomp Subtype.val_injective
  rw [hindep.integral_fun_prod_comp
    (f := fun (n : Finset.range (2 ^ M)) (x : ℝ) ↦
      Complex.exp (((schauderDualCoeff J ξ n.1 * x : ℝ) : ℂ) * Complex.I))
    (fun n ↦ (measurable_pi_apply n.1).aemeasurable) (fun _ ↦ by fun_prop)]
  have hfactor (n : Finset.range (2 ^ M)) :
      ∫ ω, Complex.exp (((schauderDualCoeff J ξ n.1 * ω n.1 : ℝ) : ℂ) * Complex.I)
          ∂levyCiesielskiBaseMeasure = Complex.exp (-(schauderDualCoeff J ξ n.1 : ℂ) ^ 2 / 2) := by
    have hmap := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) n.1).map_eq
    have him := integral_map (μ := levyCiesielskiBaseMeasure)
      (measurable_pi_apply n.1).aemeasurable (by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp ((schauderDualCoeff J ξ n.1 : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable
    rw [show levyCiesielskiBaseMeasure.map (Function.eval n.1) = gaussianReal 0 1 from hmap,
      ← charFun_apply_real, charFun_gaussianReal] at him
    simpa [neg_div] using him.symm
  simp_rw [hfactor]
  have hprod : (∏ n : Finset.range (2 ^ M),
        Complex.exp (-(schauderDualCoeff J ξ n.1 : ℂ) ^ 2 / 2)) =
      ∏ n ∈ Finset.range (2 ^ M), Complex.exp (-(schauderDualCoeff J ξ n : ℂ) ^ 2 / 2) :=
    Finset.prod_attach (Finset.range (2 ^ M))
      (fun n ↦ Complex.exp (-(schauderDualCoeff J ξ n : ℂ) ^ 2 / 2))
  rw [hprod, ← Complex.exp_sum]
  congr 1; rw [← Finset.sum_div, Finset.sum_neg_distrib, ← sum_sq_schauderDualCoeff J M ξ]
  push_cast; rfl

/-- **Standard Wiener measure via the Lévy–Ciesielski construction**: `levyCiesielskiWienerMeasure`
satisfies `IsWienerMeasure 1` on `C(unitInterval, ℝ)`. -/
theorem isWienerMeasure_levyCiesielskiWienerMeasure :
    IsWienerMeasure 1 levyCiesielskiWienerMeasure := by
  rw [isWienerMeasure_iff]; intro J
  have heval : Measurable (ContinuousMap.evalFinset J : C(unitInterval, ℝ) → (J → ℝ)) :=
    ContinuousMap.measurable_evalFinset J
  have htoLp : Measurable (WithLp.toLp 2 : (J → ℝ) → EuclideanSpace ℝ J) :=
    (PiLp.continuous_toLp 2 (fun _ : J ↦ ℝ)).measurable
  have hmap : ((levyCiesielskiWienerMeasure.map (ContinuousMap.evalFinset J)).map
      (WithLp.toLp 2 : (J → ℝ) → EuclideanSpace ℝ J)) =
      (wienerFDD 1 J).map (WithLp.toLp 2 : (J → ℝ) → EuclideanSpace ℝ J) := by
    refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
    have hcont : Continuous fun r : ℝ ↦ Complex.exp ((r : ℂ) * Complex.I) := by fun_prop
    have hleft_eq : charFun ((levyCiesielskiWienerMeasure.map (ContinuousMap.evalFinset J)).map
        (WithLp.toLp 2 : (J → ℝ) → EuclideanSpace ℝ J)) ξ =
        ∫ ω, Complex.exp ((inner ℝ (toLp 2 (ContinuousMap.evalFinset J (levyCiesielskiPath ω)))
          ξ : ℂ) * Complex.I) ∂levyCiesielskiBaseMeasure := by
      rw [levyCiesielskiWienerMeasure_def, Measure.map_map heval measurable_levyCiesielskiPath,
        Measure.map_map htoLp (heval.comp measurable_levyCiesielskiPath), charFun_apply]
      exact integral_map (htoLp.comp (heval.comp measurable_levyCiesielskiPath)).aemeasurable
        (hcont.comp (continuous_id.inner continuous_const)).aestronglyMeasurable
    have hF_meas (M : ℕ) : AEStronglyMeasurable
        (fun ω ↦ Complex.exp ((inner ℝ (schauderPartialEval J M ω) ξ : ℂ) * Complex.I))
        levyCiesielskiBaseMeasure := by
      simp_rw [inner_schauderPartialEval_eq]
      exact (hcont.measurable.comp (Finset.measurable_sum _ fun n _ ↦
        (measurable_pi_apply n).const_mul _)).aestronglyMeasurable
    have hlim : ∀ᵐ ω ∂levyCiesielskiBaseMeasure, Tendsto
        (fun M ↦ Complex.exp ((inner ℝ (schauderPartialEval J M ω) ξ : ℂ) * Complex.I)) atTop
        (𝓝 (Complex.exp ((inner ℝ (toLp 2 (ContinuousMap.evalFinset J (levyCiesielskiPath ω)))
          ξ : ℂ) * Complex.I))) := by
      have hcs : Continuous fun g : J → ℝ ↦
          Complex.exp (((∑ s : J, ξ.ofLp s * g s : ℝ) : ℂ) * Complex.I) := by fun_prop
      filter_upwards [ae_summable_schauderLevelSum] with ω hω
      simp only [PiLp.inner_apply, schauderPartialEval, ContinuousMap.evalFinset_apply,
        RCLike.inner_apply, conj_trivial]
      exact (hcs.tendsto _).comp (tendsto_pi_nhds.mpr fun s ↦
        tendsto_levyCiesielskiPath_apply_of_summable hω s.1)
    have hdct := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hF_meas
      (integrable_const (1 : ℝ)) (fun _ ↦ .of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
      hlim
    have hcov : Tendsto
        (fun M ↦ Complex.exp (-((∑ s : J, ∑ t : J,
          ξ.ofLp s * ξ.ofLp t * schauderCovSum M s.1 t.1 : ℝ) : ℂ) / 2)) atTop
        (𝓝 (Complex.exp (-((∑ s : J, ∑ t : J,
          ξ.ofLp s * ξ.ofLp t * min (s.1 : ℝ) (t.1 : ℝ) : ℝ) : ℂ) / 2))) :=
      ((by fun_prop : Continuous fun a : J → J → ℝ ↦ Complex.exp
        (-((∑ s : J, ∑ t : J, ξ.ofLp s * ξ.ofLp t * a s t : ℝ) : ℂ) / 2)).tendsto _).comp
        (tendsto_pi_nhds.mpr fun s ↦ tendsto_pi_nhds.mpr fun t ↦ tendsto_schauderCovSum s.1 t.1)
    simp_rw [integral_char_schauderPartialEval] at hdct
    rw [hleft_eq, charFun_map_toLp_wienerFDD]; simpa using tendsto_nhds_unique hdct hcov
  have hofLp : Measurable (WithLp.ofLp : EuclideanSpace ℝ J → (J → ℝ)) :=
    (PiLp.continuous_ofLp 2 (fun _ : J ↦ ℝ)).measurable
  have hl := congrArg (Measure.map WithLp.ofLp) hmap
  rwa [Measure.map_map hofLp htoLp, Measure.map_map hofLp htoLp,
    show (WithLp.ofLp : EuclideanSpace ℝ J → (J → ℝ)) ∘ WithLp.toLp 2 = id from rfl,
    Measure.map_id, Measure.map_id] at hl

/-- Countable product of copies of `levyCiesielskiWienerMeasure` on `ℕ → C(unitInterval, ℝ)`. -/
noncomputable def levyCiesielskiStdMeasure : Measure (ℕ → C(unitInterval, ℝ)) :=
  Measure.infinitePi (fun _ : ℕ ↦ levyCiesielskiWienerMeasure)

/-- Definitional expansion of `ProbabilityTheory.levyCiesielskiStdMeasure`. -/
theorem levyCiesielskiStdMeasure_def :
    levyCiesielskiStdMeasure = Measure.infinitePi (fun _ : ℕ ↦ levyCiesielskiWienerMeasure) := by
  rfl

/-- `levyCiesielskiStdMeasure` is a probability measure on `ℕ → C(unitInterval, ℝ)`. -/
theorem isProbabilityMeasure_levyCiesielskiStdMeasure :
    IsProbabilityMeasure levyCiesielskiStdMeasure := by
  rw [levyCiesielskiStdMeasure_def]; infer_instance

/-- `gluedWienerProcess` is a pre-Brownian motion on `ℝ≥0` under `levyCiesielskiStdMeasure`. -/
theorem isPreBrownianReal_gluedWienerProcess_levyCiesielski :
    IsPreBrownianReal gluedWienerProcess levyCiesielskiStdMeasure :=
  isWienerMeasure_levyCiesielskiWienerMeasure.isPreBrownianReal_gluedWienerProcess

/-- `gluedWienerProcess` is a continuous real Brownian motion on `ℝ≥0` under
`levyCiesielskiStdMeasure`. -/
theorem isBrownianReal_gluedWienerProcess_levyCiesielski :
    IsBrownianReal gluedWienerProcess levyCiesielskiStdMeasure :=
  isWienerMeasure_levyCiesielskiWienerMeasure.isBrownianReal_gluedWienerProcess

/-- Non-degeneracy witness: `levyCiesielskiWienerMeasure` is not the Dirac mass at `0`. -/
theorem levyCiesielskiWienerMeasure_ne_dirac_zero :
    levyCiesielskiWienerMeasure ≠ Measure.dirac 0 := fun h ↦
  not_isWienerMeasure_one_dirac_zero (h ▸ isWienerMeasure_levyCiesielskiWienerMeasure)

/-- **Existence of continuous filtered Brownian motion via Lévy–Ciesielski**: there exists a
probability space, filtration, and everywhere-continuous filtered pre-Brownian motion with unit
variance at `t = 1`. -/
theorem exists_standard_brownian_motion_levyCiesielski :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (B : ℝ≥0 → Ω → ℝ), IsProbabilityMeasure P ∧
        TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P ∧
        (∀ ω, Continuous (fun t ↦ B t ω)) ∧ Var[B 1; P] = 1 := by
  have hpre := isPreBrownianReal_gluedWienerProcess_levyCiesielski
  have hmeas (t : ℝ≥0) := (measurable_gluedWienerProcess t).stronglyMeasurable
  refine ⟨ℕ → C(unitInterval, ℝ), inferInstance, levyCiesielskiStdMeasure,
    Filtration.natural gluedWienerProcess hmeas, gluedWienerProcess,
    isProbabilityMeasure_levyCiesielskiStdMeasure, hpre.isFilteredPreBrownianReal_natural hmeas,
    continuous_gluedWienerProcess, ?_⟩
  rw [(hpre.hasLaw_eval 1).variance_eq, variance_id_gaussianReal]; simp

end WienerAndBrownian

end ProbabilityTheory
