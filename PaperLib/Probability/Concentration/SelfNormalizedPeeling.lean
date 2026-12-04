module

public import PaperLib.Probability.Concentration.HeavyOnLeft

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Abstract Geometric Peeling for Self-Normalized Concentration Inequalities

This module develops reusable, domain-agnostic geometric peeling (slicing) machinery for
self-normalized concentration inequalities of Liptser–Spokoiny (2000) and Fan–Grama–Liu (2020)
type on general finite measure spaces, complementing the sub-Gaussian random-sum peeling in
`PaperLib.Probability.Concentration.SubgaussianPeeling`:

1. **Geometric slice covering and slice-count bounds**:
   - `ProbabilityTheory.geometricSliceCount`: `⌊Real.log M / Real.log a⌋₊ + 1` covering
     `[b, b * M]` by geometric slices `[b * a ^ k, b * a ^ (k + 1)]` for any `b > 0`, `M ≥ 1`, and
     ratio `a > 1`.
   - Sharp logarithmic lower bound `t / 2 ≤ Real.log (1 + t)` for `t ∈ [0, 1]`, specialized to
     `1 / (2 * (1 + x)) ≤ Real.log (1 + 1 / (1 + x))` for `x ≥ 0`, and slice-count bound
     `geometricSliceCount (1 + 1 / (1 + x)) M ≤ 1 + 2 * (1 + x) * Real.log M`.
2. **Abstract geometric-peeling union bounds**:
   - `ProbabilityTheory.measureReal_peeling_Icc_le`: given an event predicate `E : Ω → Prop`,
     observable `W : Ω → ℝ`, interval `[b, b * M]` (`b > 0`, `M ≥ 1`), ratio `a > 1`, and uniform
     per-slice bound `B` on `{ω | E ω ∧ b * a ^ k ≤ W ω ∧ W ω ≤ b * a ^ (k + 1)}`, bounds
     `μ.real {ω | E ω ∧ b ≤ W ω ∧ W ω ≤ b * M} ≤ (geometricSliceCount a M : ℝ) * B`.
   - Monotone-exponent power-scaled variant `ProbabilityTheory.measureReal_peeling_rpow_Icc_le`
     covering `[b ^ γ, (b * M) ^ γ]` for any `γ > 0`.
3. **Quadratic and Bernstein/Dzhaparidze–van Zanten self-normalized peeling**:
   - `ProbabilityTheory.measureReal_div_sqrt_ge_and_sqrt_mem_Icc_le_of_bernstein_mgf`:
     under the one-sided Bernstein-type self-normalized exponential assumption
     `∫ exp (t * S - t ^ 2 / (2 * (1 - t * y / 3)) * V) ∂μ ≤ 1` for `0 ≤ t` with `t * y < 3`,
     proves for all `b > 0`, `M ≥ 1`, `x ≥ 0`, `y ≥ 0`:
     `μ.real {ω | x ≤ S ω / √(V ω) ∧ b ≤ √(V ω) ∧ √(V ω) ≤ b * M}` is at most
     `√(exp 1) * (1 + 2 * (1 + x) * log M) * exp (-x ^ 2 / (2 * (1 + x * y / (3 * b))))`.
   - `HasOneSidedCanonicalSelfNormalizedMGF.measureReal_div_sqrt_ge_and_sqrt_mem_Icc_le`:
     the Gaussian/heavy-on-left specialization (`y = 0`), with bound
     `√(exp 1) * (1 + 2 * (1 + x) * log M) * exp (-(x ^ 2 / 2))`, plus immediate corollaries for
     `IsCondHeavyOnLeft` martingale sums and independent heavy-on-left families.
4. **Fractional `β`-power self-normalized peeling (`1 < β`)**:
   - `ProbabilityTheory.measureReal_div_rpow_inv_slice_le_of_rpow_mgf` and
     `ProbabilityTheory.measureReal_div_rpow_inv_ge_and_mem_Icc_le_of_rpow_mgf`:
     under `0 ≤ᵐ[μ] V` and `∫ exp (t * S - t ^ β * V) ∂μ ≤ 1` for all `t > 0`, proves exact
     single-slice and geometric-peeling tail bounds on `S / V ^ (1 / β) ≥ x` over
     `b ^ (1 / (β - 1)) ≤ V ^ (1 / β) ≤ (b * M) ^ (1 / (β - 1))` for arbitrary peeling ratio
     `a > 1`.

## Main declarations

* `ProbabilityTheory.geometricSliceCount`, `ProbabilityTheory.geometricSliceCount_def`,
  `ProbabilityTheory.geometricSliceCount_pos`,
  `ProbabilityTheory.exists_geometric_slice_of_mem_Icc`,
  `ProbabilityTheory.half_le_log_one_add`,
  `ProbabilityTheory.one_div_two_mul_le_log_one_add_inv`,
  `ProbabilityTheory.geometricSliceCount_le_one_add_two_mul`
* `ProbabilityTheory.measureReal_peeling_Icc_le`,
  `ProbabilityTheory.measureReal_peeling_rpow_Icc_le`
* `ProbabilityTheory.measureReal_div_sqrt_slice_le_of_bernstein_mgf`,
  `ProbabilityTheory.measureReal_div_sqrt_ge_and_sqrt_mem_Icc_le_of_bernstein_mgf`,
  `HasOneSidedCanonicalSelfNormalizedMGF.measureReal_div_sqrt_ge_and_sqrt_mem_Icc_le`,
  `IsCondHeavyOnLeft.measureReal_div_sqrt_quadraticVariation_ge_and_mem_Icc_le`,
  `ProbabilityTheory.measureReal_sum_div_sqrt_sum_sq_ge_of_iIndepFun_isHeavyOnLeft`
* `ProbabilityTheory.measureReal_div_rpow_inv_slice_le_of_rpow_mgf`,
  `ProbabilityTheory.measureReal_div_rpow_inv_ge_and_mem_Icc_le_of_rpow_mgf`
-/

open Finset MeasureTheory Set
open scoped NNReal ENNReal MeasureTheory

namespace ProbabilityTheory

/-! ### 1. Geometric slice covering and slice-count bounds -/

section GeometricSlicing

/-- Number of geometric slices `[b * a ^ k, b * a ^ (k + 1)]` (`0 ≤ k < geometricSliceCount a M`)
required to cover `[b, b * M]` for ratio `a > 1` and span `M ≥ 1`:
`geometricSliceCount a M = ⌊Real.log M / Real.log a⌋₊ + 1`. -/
@[expose] public noncomputable def geometricSliceCount (a M : ℝ) : ℕ :=
  Nat.floor (Real.log M / Real.log a) + 1

/-- Definitional unfolding of `ProbabilityTheory.geometricSliceCount`. -/
public theorem geometricSliceCount_def (a M : ℝ) :
    geometricSliceCount a M = Nat.floor (Real.log M / Real.log a) + 1 := rfl

@[simp, grind =]
public theorem geometricSliceCount_one_right (a : ℝ) : geometricSliceCount a 1 = 1 := by
  simp [geometricSliceCount_def]

public theorem geometricSliceCount_pos (a M : ℝ) : 0 < geometricSliceCount a M :=
  Nat.succ_pos _

public theorem geometricSliceCount_cast_le {a M : ℝ} (ha : 1 < a) (hM : 1 ≤ M) :
    (geometricSliceCount a M : ℝ) ≤ 1 + Real.log M / Real.log a := by
  rw [geometricSliceCount_def, Nat.cast_add, Nat.cast_one]
  have hq : 0 ≤ Real.log M / Real.log a := div_nonneg (Real.log_nonneg hM) (Real.log_pos ha).le
  linarith [Nat.floor_le hq]

/-- Every `w ∈ [b, b * M]` (`b > 0`, `M ≥ 1`) lies in some geometric slice
`[b * a ^ k, b * a ^ (k + 1)]` with `k < geometricSliceCount a M` for any ratio `a > 1`. -/
public theorem exists_geometric_slice_of_mem_Icc {b a M w : ℝ}
    (hb : 0 < b) (ha : 1 < a) (hw_lo : b ≤ w) (hw_hi : w ≤ b * M) :
    ∃ k < geometricSliceCount a M, b * a ^ k ≤ w ∧ w ≤ b * a ^ (k + 1) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hloga : 0 < Real.log a := Real.log_pos ha
  have hr_ge1 : 1 ≤ w / b := (one_le_div hb).mpr hw_lo
  have hr_leM : w / b ≤ M := (div_le_iff₀ hb).mpr (by linarith)
  have hr_pos : 0 < w / b := zero_lt_one.trans_le hr_ge1
  set q : ℝ := Real.log (w / b) / Real.log a
  have hq_nn : 0 ≤ q := div_nonneg (Real.log_nonneg hr_ge1) hloga.le
  have hq_le : q ≤ Real.log M / Real.log a :=
    div_le_div_of_nonneg_right (Real.log_le_log hr_pos hr_leM) hloga.le
  refine ⟨Nat.floor q, ?_, ?_, ?_⟩
  · rw [geometricSliceCount_def]
    exact Nat.lt_succ_of_le (Nat.floor_mono hq_le)
  · have h1 : ((Nat.floor q : ℕ) : ℝ) * Real.log a ≤ Real.log (w / b) :=
      (le_div_iff₀ hloga).mp (Nat.floor_le hq_nn)
    have hpow : a ^ Nat.floor q ≤ w / b := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos ha0, mul_comm]
      exact (Real.exp_le_exp.mpr h1).trans_eq (Real.exp_log hr_pos)
    exact (le_div_iff₀' hb).mp hpow
  · have h2 : Real.log (w / b) ≤ ((Nat.floor q + 1 : ℕ) : ℝ) * Real.log a := by
      have hlt : q < (Nat.floor q : ℝ) + 1 := Nat.lt_floor_add_one q
      have hle : q ≤ ((Nat.floor q + 1 : ℕ) : ℝ) := by push_cast; exact hlt.le
      exact (div_le_iff₀ hloga).mp hle
    have hpow : w / b ≤ a ^ (Nat.floor q + 1) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos ha0, mul_comm]
      exact (Real.exp_log hr_pos).symm.trans_le (Real.exp_le_exp.mpr h2)
    exact (div_le_iff₀' hb).mp hpow

/-- Elementary logarithmic lower bound: for every `t ∈ [0, 1]`, `t / 2 ≤ Real.log (1 + t)`. -/
public theorem half_le_log_one_add {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t / 2 ≤ Real.log (1 + t) := by
  have h1 : 0 < 1 + t := by linarith
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [Real.log_inv] at hinv
  have hfrac : t / (1 + t) ≤ Real.log (1 + t) := by
    have heq : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp [h1.ne']; ring
    linarith
  have h2 : t / 2 ≤ t / (1 + t) := div_le_div_of_nonneg_left ht0 h1 (by linarith)
  exact h2.trans hfrac

/-- Specialization of `half_le_log_one_add` to the Liptser–Spokoiny ratio `a = 1 + 1 / (1 + x)`:
for every `x ≥ 0`, `1 / (2 * (1 + x)) ≤ Real.log (1 + 1 / (1 + x))`. -/
public theorem one_div_two_mul_le_log_one_add_inv {x : ℝ} (hx : 0 ≤ x) :
    1 / (2 * (1 + x)) ≤ Real.log (1 + 1 / (1 + x)) := by
  have ht0 : 0 ≤ 1 / (1 + x) := by positivity
  have ht1 : 1 / (1 + x) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have h := half_le_log_one_add ht0 ht1
  refine (le_of_eq ?_).trans h
  field_simp [(by linarith : (1 : ℝ) + x ≠ 0)]

/-- Slice-count upper bound for the Liptser–Spokoiny ratio `a = 1 + 1 / (1 + x)`:
for `x ≥ 0` and `M ≥ 1`,
`(geometricSliceCount (1 + 1 / (1 + x)) M : ℝ) ≤ 1 + 2 * (1 + x) * Real.log M`. -/
public theorem geometricSliceCount_le_one_add_two_mul {x M : ℝ} (hx : 0 ≤ x) (hM : 1 ≤ M) :
    (geometricSliceCount (1 + 1 / (1 + x)) M : ℝ) ≤ 1 + 2 * (1 + x) * Real.log M := by
  have hinv : 0 < 1 / (1 + x) := by positivity
  have ha : 1 < 1 + 1 / (1 + x) := by linarith
  have hlog_lb := one_div_two_mul_le_log_one_add_inv hx
  have hdiv_le : Real.log M / Real.log (1 + 1 / (1 + x)) ≤ 2 * (1 + x) * Real.log M := by
    have h1 := div_le_div_of_nonneg_left (Real.log_nonneg hM)
      (by positivity : 0 < 1 / (2 * (1 + x))) hlog_lb
    refine h1.trans_eq ?_
    field_simp [(by linarith : (1 : ℝ) + x ≠ 0)]
  exact (geometricSliceCount_cast_le ha hM).trans (by linarith)

/-- **Abstract geometric-peeling union bound**: if `E` holds on `[b, b * M]` (`b > 0`, `M ≥ 1`)
and on each geometric slice `b * a ^ k ≤ W ω ≤ b * a ^ (k + 1)` (`k < geometricSliceCount a M`)
the slice probability is bounded by `B`, then
`μ.real {ω | E ω ∧ b ≤ W ω ∧ W ω ≤ b * M} ≤ (geometricSliceCount a M : ℝ) * B`. -/
public theorem measureReal_peeling_Icc_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {W : Ω → ℝ} {E : Ω → Prop} {b a M B : ℝ}
    (hb : 0 < b) (ha : 1 < a)
    (hslice : ∀ k < geometricSliceCount a M,
      μ.real {ω | E ω ∧ b * a ^ k ≤ W ω ∧ W ω ≤ b * a ^ (k + 1)} ≤ B) :
    μ.real {ω | E ω ∧ b ≤ W ω ∧ W ω ≤ b * M} ≤
      (geometricSliceCount a M : ℝ) * B := by
  have hsub :
      {ω | E ω ∧ b ≤ W ω ∧ W ω ≤ b * M} ⊆
        ⋃ k ∈ Finset.range (geometricSliceCount a M),
          {ω | E ω ∧ b * a ^ k ≤ W ω ∧ W ω ≤ b * a ^ (k + 1)} := by
    intro ω ⟨hE, hlo, hhi⟩
    obtain ⟨k, hk, h1, h2⟩ := exists_geometric_slice_of_mem_Icc hb ha hlo hhi
    exact Set.mem_biUnion (Finset.mem_range.mpr hk) ⟨hE, h1, h2⟩
  calc μ.real {ω | E ω ∧ b ≤ W ω ∧ W ω ≤ b * M}
      ≤ μ.real (⋃ k ∈ Finset.range (geometricSliceCount a M),
          {ω | E ω ∧ b * a ^ k ≤ W ω ∧ W ω ≤ b * a ^ (k + 1)}) :=
        measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ k ∈ Finset.range (geometricSliceCount a M),
          μ.real {ω | E ω ∧ b * a ^ k ≤ W ω ∧ W ω ≤ b * a ^ (k + 1)} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Finset.range (geometricSliceCount a M), B :=
        Finset.sum_le_sum fun k hk ↦ hslice k (Finset.mem_range.mp hk)
    _ = (geometricSliceCount a M : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]

/-- **Power-scaled geometric-peeling union bound**: for any exponent `γ > 0`, `b > 0`, `a > 1`,
and `M ≥ 1`, covers `b ^ γ ≤ W ω ≤ (b * M) ^ γ` by the slices
`(b * a ^ k) ^ γ ≤ W ω ≤ (b * a ^ (k + 1)) ^ γ` (`k < geometricSliceCount a M`). -/
public theorem measureReal_peeling_rpow_Icc_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {W : Ω → ℝ} {E : Ω → Prop} {b a M γ B : ℝ}
    (hb : 0 < b) (ha : 1 < a) (hM : 1 ≤ M) (hγ : 0 < γ)
    (hslice : ∀ k < geometricSliceCount a M,
      μ.real {ω | E ω ∧ (b * a ^ k) ^ γ ≤ W ω ∧ W ω ≤ (b * a ^ (k + 1)) ^ γ} ≤ B) :
    μ.real {ω | E ω ∧ b ^ γ ≤ W ω ∧ W ω ≤ (b * M) ^ γ} ≤
      (geometricSliceCount a M : ℝ) * B := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hsub :
      {ω | E ω ∧ b ^ γ ≤ W ω ∧ W ω ≤ (b * M) ^ γ} ⊆
        ⋃ k ∈ Finset.range (geometricSliceCount a M),
          {ω | E ω ∧ (b * a ^ k) ^ γ ≤ W ω ∧ W ω ≤ (b * a ^ (k + 1)) ^ γ} := by
    intro ω ⟨hE, hlo, hhi⟩
    have hW_pos : 0 < W ω := lt_of_lt_of_le (Real.rpow_pos_of_pos hb γ) hlo
    set u : ℝ := (W ω) ^ γ⁻¹
    have hu_lo : b ≤ u := by
      have h1 := Real.rpow_le_rpow (Real.rpow_pos_of_pos hb γ).le hlo (inv_nonneg.mpr hγ.le)
      rwa [← Real.rpow_mul hb.le, mul_inv_cancel₀ hγ.ne', Real.rpow_one] at h1
    have hu_hi : u ≤ b * M := by
      have h1 := Real.rpow_le_rpow hW_pos.le hhi (inv_nonneg.mpr hγ.le)
      rwa [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hγ.ne', Real.rpow_one] at h1
    obtain ⟨k, hk, h1, h2⟩ := exists_geometric_slice_of_mem_Icc hb ha hu_lo hu_hi
    have hu_pow : u ^ γ = W ω := by
      dsimp [u]; rw [← Real.rpow_mul hW_pos.le, inv_mul_cancel₀ hγ.ne', Real.rpow_one]
    refine Set.mem_biUnion (Finset.mem_range.mpr hk) ⟨hE, ?_, ?_⟩
    · rw [← hu_pow]; exact Real.rpow_le_rpow (by positivity) h1 hγ.le
    · rw [← hu_pow]; exact Real.rpow_le_rpow (by positivity) h2 hγ.le
  calc μ.real {ω | E ω ∧ b ^ γ ≤ W ω ∧ W ω ≤ (b * M) ^ γ}
      ≤ μ.real (⋃ k ∈ Finset.range (geometricSliceCount a M),
          {ω | E ω ∧ (b * a ^ k) ^ γ ≤ W ω ∧ W ω ≤ (b * a ^ (k + 1)) ^ γ}) :=
        measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ k ∈ Finset.range (geometricSliceCount a M),
          μ.real {ω | E ω ∧ (b * a ^ k) ^ γ ≤ W ω ∧ W ω ≤ (b * a ^ (k + 1)) ^ γ} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Finset.range (geometricSliceCount a M), B :=
        Finset.sum_le_sum fun k hk ↦ hslice k (Finset.mem_range.mp hk)
    _ = (geometricSliceCount a M : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]

end GeometricSlicing

/-! ### 2. Quadratic and Bernstein-type self-normalized peeling -/

section QuadraticPeeling

private lemma quad_slice_lower_bound {b a c : ℝ} (hb : 0 < b) (ha : 1 < a)
    (hlo : b ≤ c) (hhi : c ≤ b * a) :
    a - a ^ 2 / 2 ≤ c / b - c ^ 2 / (2 * b ^ 2) := by
  set r : ℝ := c / b
  have hr_lo : 1 ≤ r := (one_le_div hb).mpr hlo
  have hr_hi : r ≤ a := (div_le_iff₀ hb).mpr (by linarith)
  have hrew : c / b - c ^ 2 / (2 * b ^ 2) = r - r ^ 2 / 2 := by
    dsimp [r]; field_simp [hb.ne']
  rw [hrew]
  have hdiff : (r - r ^ 2 / 2) - (a - a ^ 2 / 2) = (a - r) * ((a + r) / 2 - 1) := by ring
  nlinarith

private lemma half_sq_sub_one_le_quad {x : ℝ} (hx : 0 ≤ x) :
    (x ^ 2 - 1) / 2 ≤
      x ^ 2 * ((1 + 1 / (1 + x)) - (1 + 1 / (1 + x)) ^ 2 / 2) := by
  have h1x : 0 < 1 + x := by linarith
  have heq :
      x ^ 2 * ((1 + 1 / (1 + x)) - (1 + 1 / (1 + x)) ^ 2 / 2) - (x ^ 2 - 1) / 2 =
        (2 * x + 1) / (2 * (1 + x) ^ 2) := by
    field_simp [h1x.ne']; ring
  have hnn : 0 ≤ (2 * x + 1) / (2 * (1 + x) ^ 2) := by positivity
  linarith

/-- **Single-slice Bernstein self-normalized tail bound**: under the one-sided Bernstein-type
self-normalized exponential assumption
`∫ ω, exp (t * S ω - t ^ 2 / (2 * (1 - t * y / 3)) * V ω) ∂μ ≤ 1` for all `t ≥ 0` with
`t * y < 3`, for any `b > 0`, `a > 1`, `x ≥ 0`, `y ≥ 0`, and `k : ℕ`,
`μ.real {ω | x ≤ S ω / √(V ω) ∧ b * a ^ k ≤ √(V ω) ∧ √(V ω) ≤ b * a ^ (k + 1)}` is at most
`exp (-(x ^ 2 / (1 + x * y / (3 * b)) * (a - a ^ 2 / 2)))`. -/
public theorem measureReal_div_sqrt_slice_le_of_bernstein_mgf {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {S V : Ω → ℝ} {y : ℝ} (hy : 0 ≤ y)
    (hint : ∀ t : ℝ, 0 ≤ t → t * y < 3 →
      Integrable (fun ω ↦ Real.exp (t * S ω - t ^ 2 / (2 * (1 - t * y / 3)) * V ω)) μ)
    (hmgf : ∀ t : ℝ, 0 ≤ t → t * y < 3 →
      ∫ ω, Real.exp (t * S ω - t ^ 2 / (2 * (1 - t * y / 3)) * V ω) ∂μ ≤ 1)
    {b a x : ℝ} (hb : 0 < b) (ha : 1 < a) (hx : 0 ≤ x) (k : ℕ) :
    μ.real {ω | x ≤ S ω / Real.sqrt (V ω) ∧
        b * a ^ k ≤ Real.sqrt (V ω) ∧ Real.sqrt (V ω) ≤ b * a ^ (k + 1)} ≤
      Real.exp (-(x ^ 2 / (1 + x * y / (3 * b)) * (a - a ^ 2 / 2))) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  set bk : ℝ := b * a ^ k
  have hbk_pos : 0 < bk := mul_pos hb (pow_pos ha0 k)
  have hb_le_bk : b ≤ bk := by
    dsimp [bk]; exact le_mul_of_one_le_right hb.le (one_le_pow₀ ha.le)
  set t : ℝ := x / (bk + x * y / 3)
  have hden_pos : 0 < bk + x * y / 3 := by positivity
  have ht_nn : 0 ≤ t := div_nonneg hx hden_pos.le
  have hty_lt : t * y < 3 := by
    dsimp [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]; linarith
  have h1_sub : 1 - t * y / 3 = bk / (bk + x * y / 3) := by
    dsimp [t]; field_simp [hden_pos.ne']; ring
  have hcoef : t ^ 2 / (2 * (1 - t * y / 3)) = x ^ 2 / (2 * bk * (bk + x * y / 3)) := by
    rw [h1_sub]; dsimp [t]; field_simp [hden_pos.ne', hbk_pos.ne']
  set θ : ℝ := x ^ 2 / (1 + x * y / (3 * bk)) * (a - a ^ 2 / 2)
  set θ₀ : ℝ := x ^ 2 / (1 + x * y / (3 * b)) * (a - a ^ 2 / 2)
  rcases le_or_gt (a - a ^ 2 / 2) 0 with hneg | hpos
  · have hμ1 : μ.real Set.univ ≤ 1 := by
      have h0 := hmgf 0 le_rfl (by norm_num)
      simpa only [zero_mul, sq, zero_div, sub_zero, Real.exp_zero, integral_const, smul_eq_mul,
        mul_one] using h0
    have hexp_ge1 : 1 ≤ Real.exp (-θ₀) := by
      rw [Real.one_le_exp_iff]
      dsimp [θ₀]
      have hfrac_nn : 0 ≤ x ^ 2 / (1 + x * y / (3 * b)) := by positivity
      linarith [mul_nonpos_of_nonneg_of_nonpos hfrac_nn hneg]
    exact (measureReal_mono (Set.subset_univ _)).trans (hμ1.trans hexp_ge1)
  · have hθ_le : θ₀ ≤ θ := by
      dsimp [θ₀, θ]
      refine mul_le_mul_of_nonneg_right ?_ hpos.le
      refine div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) ?_
      have hxy : x * y / (3 * bk) ≤ x * y / (3 * b) :=
        div_le_div_of_nonneg_left (mul_nonneg hx hy) (by positivity) (by linarith)
      linarith
    set c : ℝ := Real.exp θ
    have hc_pos : 0 < c := Real.exp_pos _
    have hsub :
        {ω | x ≤ S ω / Real.sqrt (V ω) ∧
          b * a ^ k ≤ Real.sqrt (V ω) ∧ Real.sqrt (V ω) ≤ b * a ^ (k + 1)} ⊆
        {ω | c ≤ Real.exp (t * S ω - t ^ 2 / (2 * (1 - t * y / 3)) * V ω)} := by
      intro ω ⟨hdiv, hlo, hhi⟩
      have hsqrt_pos : 0 < Real.sqrt (V ω) := lt_of_lt_of_le hbk_pos hlo
      have hV_nn : 0 ≤ V ω := by
        by_contra hV
        push Not at hV
        rw [Real.sqrt_eq_zero_of_nonpos hV.le] at hsqrt_pos
        exact lt_irrefl 0 hsqrt_pos
      have hS_ge : x * Real.sqrt (V ω) ≤ S ω := (le_div_iff₀ hsqrt_pos).mp hdiv
      have hV_eq : V ω = (Real.sqrt (V ω)) ^ 2 := (Real.sq_sqrt hV_nn).symm
      refine Real.exp_le_exp.mpr ?_
      rw [hcoef, hV_eq]
      have hlin : t * (x * Real.sqrt (V ω)) ≤ t * S ω := mul_le_mul_of_nonneg_left hS_ge ht_nn
      have hquad := quad_slice_lower_bound hbk_pos ha hlo (by
        have : b * a ^ (k + 1) = bk * a := by dsimp [bk]; ring
        rwa [← this])
      have hval :
          t * (x * Real.sqrt (V ω)) -
              x ^ 2 / (2 * bk * (bk + x * y / 3)) * (Real.sqrt (V ω)) ^ 2 =
            x ^ 2 / (1 + x * y / (3 * bk)) *
              (Real.sqrt (V ω) / bk - (Real.sqrt (V ω)) ^ 2 / (2 * bk ^ 2)) := by
        dsimp [t]
        have h1pos : (1 : ℝ) + x * y / (3 * bk) ≠ 0 :=
          (by positivity : (0 : ℝ) < 1 + x * y / (3 * bk)).ne'
        field_simp [hden_pos.ne', hbk_pos.ne', h1pos]
      have hge_θ : θ ≤ t * (x * Real.sqrt (V ω)) -
          x ^ 2 / (2 * bk * (bk + x * y / 3)) * (Real.sqrt (V ω)) ^ 2 := by
        rw [hval]
        exact mul_le_mul_of_nonneg_left hquad (by positivity)
      linarith
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (.of_forall fun _ ↦ (Real.exp_pos _).le) (hint t ht_nn hty_lt) c
    have h1 : c * μ.real {ω | x ≤ S ω / Real.sqrt (V ω) ∧
        b * a ^ k ≤ Real.sqrt (V ω) ∧ Real.sqrt (V ω) ≤ b * a ^ (k + 1)} ≤ 1 :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hc_pos.le).trans
        (hmarkov.trans (hmgf t ht_nn hty_lt))
    have hdiv : μ.real {ω | x ≤ S ω / Real.sqrt (V ω) ∧
        b * a ^ k ≤ Real.sqrt (V ω) ∧ Real.sqrt (V ω) ≤ b * a ^ (k + 1)} ≤ 1 / c :=
      (le_div_iff₀' hc_pos).mpr h1
    refine hdiv.trans ?_
    dsimp [c]; rw [one_div, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (neg_le_neg hθ_le)

/-- **Liptser–Spokoiny / Fan–Grama–Liu Bernstein self-normalized peeling inequality**:
under the one-sided Bernstein self-normalized exponential assumption
`∫ ω, exp (t * S ω - t ^ 2 / (2 * (1 - t * y / 3)) * V ω) ∂μ ≤ 1` for all `t ≥ 0` with
`t * y < 3`, for all `b > 0`, `M ≥ 1`, `x ≥ 0`, and `y ≥ 0`,
`μ.real {ω | x ≤ S ω / √(V ω) ∧ b ≤ √(V ω) ∧ √(V ω) ≤ b * M}` is at most
`√(exp 1) * (1 + 2 * (1 + x) * Real.log M) * exp (-x ^ 2 / (2 * (1 + x * y / (3 * b))))`. -/
public theorem measureReal_div_sqrt_ge_and_sqrt_mem_Icc_le_of_bernstein_mgf {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {S V : Ω → ℝ} {y : ℝ} (hy : 0 ≤ y)
    (hint : ∀ t : ℝ, 0 ≤ t → t * y < 3 →
      Integrable (fun ω ↦ Real.exp (t * S ω - t ^ 2 / (2 * (1 - t * y / 3)) * V ω)) μ)
    (hmgf : ∀ t : ℝ, 0 ≤ t → t * y < 3 →
      ∫ ω, Real.exp (t * S ω - t ^ 2 / (2 * (1 - t * y / 3)) * V ω) ∂μ ≤ 1)
    {b M x : ℝ} (hb : 0 < b) (hM : 1 ≤ M) (hx : 0 ≤ x) :
    μ.real {ω | x ≤ S ω / Real.sqrt (V ω) ∧
        b ≤ Real.sqrt (V ω) ∧ Real.sqrt (V ω) ≤ b * M} ≤
      Real.sqrt (Real.exp 1) * (1 + 2 * (1 + x) * Real.log M) *
        Real.exp (-(x ^ 2 / (2 * (1 + x * y / (3 * b))))) := by
  set a : ℝ := 1 + 1 / (1 + x)
  have ha : 1 < a := by
    have hinv : 0 < 1 / (1 + x) := by positivity
    dsimp [a]; linarith
  have hpeel := measureReal_peeling_Icc_le (W := fun ω ↦ Real.sqrt (V ω))
    (E := fun ω ↦ x ≤ S ω / Real.sqrt (V ω)) (M := M) hb ha
    (fun k _ ↦ measureReal_div_sqrt_slice_le_of_bernstein_mgf hy hint hmgf hb ha hx k)
  have hcount : (geometricSliceCount a M : ℝ) ≤ 1 + 2 * (1 + x) * Real.log M :=
    geometricSliceCount_le_one_add_two_mul hx hM
  have hexp_le :
      Real.exp (-(x ^ 2 / (1 + x * y / (3 * b)) * (a - a ^ 2 / 2))) ≤
        Real.sqrt (Real.exp 1) * Real.exp (-(x ^ 2 / (2 * (1 + x * y / (3 * b))))) := by
    have hsqrt_e : Real.sqrt (Real.exp 1) = Real.exp (1 / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul, one_mul]
    rw [hsqrt_e, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hq := half_sq_sub_one_le_quad hx
    have hxy_nn : 0 ≤ x * y / (3 * b) := by positivity
    have hden_ge1 : 1 ≤ 1 + x * y / (3 * b) := by linarith
    have hden_pos : 0 < 1 + x * y / (3 * b) := zero_lt_one.trans_le hden_ge1
    have h1 : (x ^ 2 - 1) / (2 * (1 + x * y / (3 * b))) ≤
        x ^ 2 / (1 + x * y / (3 * b)) * (a - a ^ 2 / 2) := by
      have hmul := div_le_div_of_nonneg_right hq hden_pos.le
      refine (le_of_eq ?_).trans (hmul.trans_eq ?_)
      · field_simp [hden_pos.ne']
      · dsimp [a]; field_simp [hden_pos.ne']
    have h2 : 1 / (2 * (1 + x * y / (3 * b))) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith)
    have h3 : x ^ 2 / (2 * (1 + x * y / (3 * b))) - 1 / 2 ≤
        (x ^ 2 - 1) / (2 * (1 + x * y / (3 * b))) := by
      have : (x ^ 2 - 1) / (2 * (1 + x * y / (3 * b))) =
          x ^ 2 / (2 * (1 + x * y / (3 * b))) - 1 / (2 * (1 + x * y / (3 * b))) := by ring
      linarith
    linarith
  calc μ.real {ω | x ≤ S ω / Real.sqrt (V ω) ∧
          b ≤ Real.sqrt (V ω) ∧ Real.sqrt (V ω) ≤ b * M}
      ≤ (geometricSliceCount a M : ℝ) *
          Real.exp (-(x ^ 2 / (1 + x * y / (3 * b)) * (a - a ^ 2 / 2))) := hpeel
    _ ≤ (1 + 2 * (1 + x) * Real.log M) *
          (Real.sqrt (Real.exp 1) * Real.exp (-(x ^ 2 / (2 * (1 + x * y / (3 * b)))))) :=
        mul_le_mul hcount hexp_le (Real.exp_pos _).le (by
          have : 0 ≤ Real.log M := Real.log_nonneg hM; positivity)
    _ = Real.sqrt (Real.exp 1) * (1 + 2 * (1 + x) * Real.log M) *
          Real.exp (-(x ^ 2 / (2 * (1 + x * y / (3 * b))))) := by ring

/-- **Gaussian / heavy-on-left self-normalized peeling inequality**: for any pair `(A, V)`
satisfying `HasOneSidedCanonicalSelfNormalizedMGF A V μ` and all `b > 0`, `M ≥ 1`, `x ≥ 0`,
`μ.real {ω | x ≤ A ω / √(V ω) ∧ b ≤ √(V ω) ∧ √(V ω) ≤ b * M}` is at most
`√(exp 1) * (1 + 2 * (1 + x) * Real.log M) * exp (-(x ^ 2 / 2))`. -/
public theorem HasOneSidedCanonicalSelfNormalizedMGF.measureReal_div_sqrt_ge_and_sqrt_mem_Icc_le
    {Ω : Type*} [MeasurableSpace Ω] {A V : Ω → ℝ} {μ : Measure Ω}
    (h : HasOneSidedCanonicalSelfNormalizedMGF A V μ)
    {b M x : ℝ} (hb : 0 < b) (hM : 1 ≤ M) (hx : 0 ≤ x) :
    μ.real {ω | x ≤ A ω / Real.sqrt (V ω) ∧
        b ≤ Real.sqrt (V ω) ∧ Real.sqrt (V ω) ≤ b * M} ≤
      Real.sqrt (Real.exp 1) * (1 + 2 * (1 + x) * Real.log M) * Real.exp (-(x ^ 2 / 2)) := by
  let _ := h.isFiniteMeasure
  have h1 := measureReal_div_sqrt_ge_and_sqrt_mem_Icc_le_of_bernstein_mgf (S := A) (V := V)
    (y := 0) le_rfl
    (fun t ht _ ↦ by
      simpa only [mul_zero, zero_div, sub_zero, mul_one] using h.integrable_exp t ht)
    (fun t ht _ ↦ by
      simpa only [mul_zero, zero_div, sub_zero, mul_one] using h.integral_exp_le_one t ht)
    hb hM hx
  simpa only [mul_zero, zero_div, add_zero, mul_one] using h1

/-- **Heavy-on-left martingale self-normalized peeling inequality**: for a conditionally
heavy-on-left martingale difference sequence `ξ`, for all `n : ℕ`, `b > 0`, `M ≥ 1`, `x ≥ 0`,
`μ.real {ω | x ≤ M_n ω / √([M]_n ω) ∧ b ≤ √([M]_n ω) ∧ √([M]_n ω) ≤ b * M}` is at most
`√(exp 1) * (1 + 2 * (1 + x) * Real.log M) * exp (-(x ^ 2 / 2))`. -/
public theorem IsCondHeavyOnLeft.measureReal_div_sqrt_quadraticVariation_ge_and_mem_Icc_le
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {ℱ : Filtration ℕ m₀} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ}
    (h : IsCondHeavyOnLeft ξ ℱ μ) (n : ℕ) {b M x : ℝ}
    (hb : 0 < b) (hM : 1 ≤ M) (hx : 0 ≤ x) :
    μ.real {ω |
        x ≤ martingaleSum ξ n ω / Real.sqrt (quadraticVariation (martingaleSum ξ) n ω) ∧
        b ≤ Real.sqrt (quadraticVariation (martingaleSum ξ) n ω) ∧
        Real.sqrt (quadraticVariation (martingaleSum ξ) n ω) ≤ b * M} ≤
      Real.sqrt (Real.exp 1) * (1 + 2 * (1 + x) * Real.log M) * Real.exp (-(x ^ 2 / 2)) :=
  (h.hasOneSidedCanonicalSelfNormalizedMGF n).measureReal_div_sqrt_ge_and_sqrt_mem_Icc_le hb hM hx

/-- **Independent heavy-on-left self-normalized peeling inequality**: for a finite mutually
independent family `(X i)` of heavy-on-left random variables on a probability space, for all
`b > 0`, `M ≥ 1`, `x ≥ 0`,
`μ.real {ω | x ≤ (∑ i, X i ω) / √(∑ i, (X i ω) ^ 2) ∧ b ≤ √(∑ i, (X i ω) ^ 2) ≤ b * M}` is at most
`√(exp 1) * (1 + 2 * (1 + x) * Real.log M) * exp (-(x ^ 2 / 2))`. -/
public theorem measureReal_sum_div_sqrt_sum_sq_ge_of_iIndepFun_isHeavyOnLeft
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) (h_hol : ∀ i, IsHeavyOnLeft (X i) μ)
    {b M x : ℝ} (hb : 0 < b) (hM : 1 ≤ M) (hx : 0 ≤ x) :
    μ.real {ω | x ≤ (∑ i : ι, X i ω) / Real.sqrt (∑ i : ι, (X i ω) ^ 2) ∧
        b ≤ Real.sqrt (∑ i : ι, (X i ω) ^ 2) ∧
        Real.sqrt (∑ i : ι, (X i ω) ^ 2) ≤ b * M} ≤
      Real.sqrt (Real.exp 1) * (1 + 2 * (1 + x) * Real.log M) * Real.exp (-(x ^ 2 / 2)) :=
  (hasOneSidedCanonicalSelfNormalizedMGF_of_iIndepFun_isHeavyOnLeft h_indep
    h_hol).measureReal_div_sqrt_ge_and_sqrt_mem_Icc_le hb hM hx

end QuadraticPeeling

/-! ### 3. Fractional `β`-power self-normalized peeling (`1 < β`) -/

section FractionalPeeling

private lemma rpow_slice_lower_bound {β a r : ℝ} (hβ : 1 < β) (hr1 : 1 ≤ r) (hra : r ≤ a) :
    β * a ^ (1 / (β - 1)) - a ^ (β / (β - 1)) ≤
      β * r ^ (1 / (β - 1)) - r ^ (β / (β - 1)) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have ha_pos : 0 < a := hr_pos.trans_le hra
  -- Set `u = r ^ (1 / (β - 1))` and `v = a ^ (1 / (β - 1))`, so `1 ≤ u ≤ v` and
  -- `r ^ (β / (β - 1)) = u ^ β`, `a ^ (β / (β - 1)) = v ^ β`.
  set u : ℝ := r ^ (1 / (β - 1))
  set v : ℝ := a ^ (1 / (β - 1))
  have hu1 : 1 ≤ u := Real.one_le_rpow hr1 (by positivity)
  have huv : u ≤ v := Real.rpow_le_rpow hr_pos.le hra (by positivity)
  have hu_pos : 0 < u := zero_lt_one.trans_le hu1
  have hv_pos : 0 < v := hu_pos.trans_le huv
  have hr_pow : r ^ (β / (β - 1)) = u ^ β := by
    dsimp [u]; rw [← Real.rpow_mul hr_pos.le, one_div_mul_eq_div]
  have ha_pow : a ^ (β / (β - 1)) = v ^ β := by
    dsimp [v]; rw [← Real.rpow_mul ha_pos.le, one_div_mul_eq_div]
  rw [hr_pow, ha_pow]
  set w : ℝ := v / u
  have hw1 : 1 ≤ w := (one_le_div hu_pos).mpr huv
  have hw_pos : 0 < w := zero_lt_one.trans_le hw1
  have hyoung : w ≤ w ^ β / β + (1 - 1 / β) := by
    have hconj : β.HolderConjugate (β / (β - 1)) := Real.holderConjugate_iff.mpr ⟨hβ, by
      field_simp [hβ0.ne', hβ1.ne']; ring⟩
    have hy := Real.young_inequality_of_nonneg (a := w) (b := 1) hw_pos.le zero_le_one hconj
    rw [mul_one, Real.one_rpow] at hy
    refine hy.trans_eq ?_
    congr 1; field_simp [hβ0.ne', hβ1.ne']
  have hw_ineq : β * (w - 1) ≤ w ^ β - 1 := by
    have h1 := mul_le_mul_of_nonneg_left hyoung hβ0.le
    rw [mul_add, mul_div_cancel₀ _ hβ0.ne', mul_sub, mul_one, mul_one_div_cancel hβ0.ne'] at h1
    linarith
  have hscale : β * (v - u) ≤ u * (w ^ β - 1) := by
    have h1 := mul_le_mul_of_nonneg_left hw_ineq hu_pos.le
    have hlhs : u * (β * (w - 1)) = β * (v - u) := by
      dsimp [w]; field_simp [hu_pos.ne']
    linarith
  have hu_le_upow : u ≤ u ^ β := by
    calc u = u ^ (1 : ℝ) := (Real.rpow_one u).symm
      _ ≤ u ^ β := Real.rpow_le_rpow_of_exponent_le hu1 hβ.le
  have hwnn : 0 ≤ w ^ β - 1 := sub_nonneg.mpr (Real.one_le_rpow hw1 hβ0.le)
  have hfinal : u * (w ^ β - 1) ≤ v ^ β - u ^ β := by
    calc u * (w ^ β - 1) ≤ u ^ β * (w ^ β - 1) := mul_le_mul_of_nonneg_right hu_le_upow hwnn
      _ = v ^ β - u ^ β := by
        rw [mul_sub, mul_one, ← Real.mul_rpow hu_pos.le hw_pos.le]
        dsimp [w]; rw [mul_div_cancel₀ _ hu_pos.ne']
  linarith

/-- **Single-slice fractional `β`-power self-normalized tail bound**:
if `1 < β`, `0 ≤ᵐ[μ] V`, and `∫ ω, exp (t * S ω - t ^ β * V ω) ∂μ ≤ 1` (integrably) for `t > 0`,
then for all `b > 0`, `a > 1`, `x > 0`, and `k : ℕ`, the slice probability on
`{ω | x ≤ S ω / (V ω) ^ (1 / β)}` with
`(b * a ^ k) ^ (1 / (β - 1)) ≤ (V ω) ^ (1 / β) ≤ (b * a ^ (k + 1)) ^ (1 / (β - 1))` is at most
`exp (-((x / β) ^ (β / (β - 1)) * (β * a ^ (1 / (β - 1)) - a ^ (β / (β - 1)))))`. -/
public theorem measureReal_div_rpow_inv_slice_le_of_rpow_mgf {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {S V : Ω → ℝ} {β : ℝ} (hβ : 1 < β) (hV_nn : 0 ≤ᵐ[μ] V)
    (hint : ∀ t : ℝ, 0 < t → Integrable (fun ω ↦ Real.exp (t * S ω - t ^ β * V ω)) μ)
    (hmgf : ∀ t : ℝ, 0 < t → ∫ ω, Real.exp (t * S ω - t ^ β * V ω) ∂μ ≤ 1)
    {b a x : ℝ} (hb : 0 < b) (ha : 1 < a) (hx : 0 < x) (k : ℕ) :
    μ.real {ω | x ≤ S ω / (V ω) ^ (1 / β) ∧
        (b * a ^ k) ^ (1 / (β - 1)) ≤ (V ω) ^ (1 / β) ∧
        (V ω) ^ (1 / β) ≤ (b * a ^ (k + 1)) ^ (1 / (β - 1))} ≤
      Real.exp (-((x / β) ^ (β / (β - 1)) *
        (β * a ^ (1 / (β - 1)) - a ^ (β / (β - 1))))) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  have ha0 : 0 < a := zero_lt_one.trans ha
  set bk : ℝ := b * a ^ k
  have hbk_pos : 0 < bk := mul_pos hb (pow_pos ha0 k)
  set t : ℝ := (x / (β * bk)) ^ (1 / (β - 1))
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  set θ : ℝ := (x / β) ^ (β / (β - 1)) * (β * a ^ (1 / (β - 1)) - a ^ (β / (β - 1)))
  set c : ℝ := Real.exp θ
  have hc_pos : 0 < c := Real.exp_pos _
  have hae_sub :
      ({ω | x ≤ S ω / (V ω) ^ (1 / β) ∧
        (b * a ^ k) ^ (1 / (β - 1)) ≤ (V ω) ^ (1 / β) ∧
        (V ω) ^ (1 / β) ≤ (b * a ^ (k + 1)) ^ (1 / (β - 1))} : Set Ω) ≤ᵐ[μ]
      {ω | c ≤ Real.exp (t * S ω - t ^ β * V ω)} := by
    filter_upwards [hV_nn] with ω hV0 ⟨hdiv, hlo, hhi⟩
    have hV0' : 0 ≤ V ω := hV0
    set w : ℝ := (V ω) ^ (1 / β)
    have hw_pos : 0 < w := lt_of_lt_of_le (Real.rpow_pos_of_pos hbk_pos _) hlo
    have hS_ge : x * w ≤ S ω := (le_div_iff₀ hw_pos).mp hdiv
    have hV_eq : V ω = w ^ β := by
      dsimp [w]
      rw [← Real.rpow_mul hV0', one_div_mul_cancel hβ0.ne', Real.rpow_one]
    -- Define `r = w ^ (β - 1) / bk ∈ [1, a]` so `w = (bk * r) ^ (1 / (β - 1))`.
    set r : ℝ := w ^ (β - 1) / bk
    have hr1 : 1 ≤ r := by
      dsimp [r]; rw [one_le_div hbk_pos]
      have h1 := Real.rpow_le_rpow (Real.rpow_pos_of_pos hbk_pos _).le hlo hβ1.le
      rwa [← Real.rpow_mul hbk_pos.le, one_div_mul_cancel hβ1.ne', Real.rpow_one] at h1
    have hra : r ≤ a := by
      dsimp [r]; rw [div_le_iff₀ hbk_pos]
      have h1 : w ^ (β - 1) ≤ ((b * a ^ (k + 1)) ^ (1 / (β - 1))) ^ (β - 1) :=
        Real.rpow_le_rpow hw_pos.le hhi hβ1.le
      have hbk1 : b * a ^ (k + 1) = a * bk := by dsimp [bk]; ring
      have hrhs : ((b * a ^ (k + 1)) ^ (1 / (β - 1))) ^ (β - 1) = a * bk := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ1.ne', Real.rpow_one, hbk1]
      exact h1.trans_eq hrhs
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    have hw_eq : w = bk ^ (1 / (β - 1)) * r ^ (1 / (β - 1)) := by
      rw [← Real.mul_rpow hbk_pos.le hr_pos.le]
      have hmul : bk * r = w ^ (β - 1) := by dsimp [r]; exact mul_div_cancel₀ _ hbk_pos.ne'
      rw [hmul, ← Real.rpow_mul hw_pos.le, mul_one_div_cancel hβ1.ne', Real.rpow_one]
    have hV_r : V ω = bk ^ (β / (β - 1)) * r ^ (β / (β - 1)) := by
      rw [hV_eq, hw_eq, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hbk_pos.le, ← Real.rpow_mul hr_pos.le, one_div_mul_eq_div]
    have ht_split : t = (x / β) ^ (1 / (β - 1)) / bk ^ (1 / (β - 1)) := by
      dsimp [t]
      rw [show x / (β * bk) = (x / β) / bk by ring, Real.div_rpow (by positivity) hbk_pos.le]
    have ht_pow : t ^ β = (x / β) ^ (β / (β - 1)) / bk ^ (β / (β - 1)) := by
      rw [ht_split, Real.div_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul hbk_pos.le, one_div_mul_eq_div]
    have hterm1 : t * (x * w) = (x / β) ^ (β / (β - 1)) * (β * r ^ (1 / (β - 1))) := by
      rw [ht_split, hw_eq]
      have hbk_ne : bk ^ (1 / (β - 1)) ≠ 0 := (Real.rpow_pos_of_pos hbk_pos _).ne'
      have hxβ : (x / β) ^ (1 / (β - 1)) * (x / β) = (x / β) ^ (β / (β - 1)) := by
        rw [← Real.rpow_add_one (by positivity : x / β ≠ 0)]
        congr 1; field_simp [hβ1.ne']; ring
      calc (x / β) ^ (1 / (β - 1)) / bk ^ (1 / (β - 1)) *
            (x * (bk ^ (1 / (β - 1)) * r ^ (1 / (β - 1))))
          = ((x / β) ^ (1 / (β - 1)) * (x / β)) * (β * r ^ (1 / (β - 1))) := by
            field_simp [hbk_ne, hβ0.ne']
        _ = (x / β) ^ (β / (β - 1)) * (β * r ^ (1 / (β - 1))) := by rw [hxβ]
    have hterm2 : t ^ β * V ω = (x / β) ^ (β / (β - 1)) * r ^ (β / (β - 1)) := by
      rw [ht_pow, hV_r]
      have hbk_ne : bk ^ (β / (β - 1)) ≠ 0 := (Real.rpow_pos_of_pos hbk_pos _).ne'
      field_simp [hbk_ne]
    refine Real.exp_le_exp.mpr ?_
    have hlin : t * (x * w) ≤ t * S ω := mul_le_mul_of_nonneg_left hS_ge ht_pos.le
    have hquad := rpow_slice_lower_bound hβ hr1 hra
    have hge : θ ≤ t * (x * w) - t ^ β * V ω := by
      rw [hterm1, hterm2, ← mul_sub]
      exact mul_le_mul_of_nonneg_left hquad (by positivity)
    linarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun _ ↦ (Real.exp_pos _).le) (hint t ht_pos) c
  have hmono : μ.real {ω | x ≤ S ω / (V ω) ^ (1 / β) ∧
      (b * a ^ k) ^ (1 / (β - 1)) ≤ (V ω) ^ (1 / β) ∧
      (V ω) ^ (1 / β) ≤ (b * a ^ (k + 1)) ^ (1 / (β - 1))} ≤
      μ.real {ω | c ≤ Real.exp (t * S ω - t ^ β * V ω)} :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hae_sub)
  have h1 : c * μ.real {ω | x ≤ S ω / (V ω) ^ (1 / β) ∧
      (b * a ^ k) ^ (1 / (β - 1)) ≤ (V ω) ^ (1 / β) ∧
      (V ω) ^ (1 / β) ≤ (b * a ^ (k + 1)) ^ (1 / (β - 1))} ≤ 1 :=
    (mul_le_mul_of_nonneg_left hmono hc_pos.le).trans (hmarkov.trans (hmgf t ht_pos))
  have hdiv : μ.real {ω | x ≤ S ω / (V ω) ^ (1 / β) ∧
      (b * a ^ k) ^ (1 / (β - 1)) ≤ (V ω) ^ (1 / β) ∧
      (V ω) ^ (1 / β) ≤ (b * a ^ (k + 1)) ^ (1 / (β - 1))} ≤ 1 / c :=
    (le_div_iff₀' hc_pos).mpr h1
  refine hdiv.trans_eq ?_
  rw [one_div, Real.exp_neg]

/-- **Fractional `β`-power self-normalized geometric peeling inequality**:
if `1 < β`, `0 ≤ᵐ[μ] V`, and `∫ ω, exp (t * S ω - t ^ β * V ω) ∂μ ≤ 1` (integrably) for `t > 0`,
then for every peeling ratio `a > 1`, `b > 0`, `M ≥ 1`, and `x > 0`, the tail probability on
`{ω | x ≤ S ω / (V ω) ^ (1 / β)}` with
`b ^ (1 / (β - 1)) ≤ (V ω) ^ (1 / β) ≤ (b * M) ^ (1 / (β - 1))` is at most
`(1 + Real.log M / Real.log a)` times
`exp (-((x / β) ^ (β / (β - 1)) * (β * a ^ (1 / (β - 1)) - a ^ (β / (β - 1)))))`. -/
public theorem measureReal_div_rpow_inv_ge_and_mem_Icc_le_of_rpow_mgf {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {S V : Ω → ℝ} {β : ℝ} (hβ : 1 < β) (hV_nn : 0 ≤ᵐ[μ] V)
    (hint : ∀ t : ℝ, 0 < t → Integrable (fun ω ↦ Real.exp (t * S ω - t ^ β * V ω)) μ)
    (hmgf : ∀ t : ℝ, 0 < t → ∫ ω, Real.exp (t * S ω - t ^ β * V ω) ∂μ ≤ 1)
    {b a M x : ℝ} (hb : 0 < b) (ha : 1 < a) (hM : 1 ≤ M) (hx : 0 < x) :
    μ.real {ω | x ≤ S ω / (V ω) ^ (1 / β) ∧
        b ^ (1 / (β - 1)) ≤ (V ω) ^ (1 / β) ∧
        (V ω) ^ (1 / β) ≤ (b * M) ^ (1 / (β - 1))} ≤
      (1 + Real.log M / Real.log a) *
        Real.exp (-((x / β) ^ (β / (β - 1)) *
          (β * a ^ (1 / (β - 1)) - a ^ (β / (β - 1))))) := by
  have hγ : 0 < 1 / (β - 1) := div_pos zero_lt_one (sub_pos.mpr hβ)
  have hpeel := measureReal_peeling_rpow_Icc_le (W := fun ω ↦ (V ω) ^ (1 / β))
    (E := fun ω ↦ x ≤ S ω / (V ω) ^ (1 / β)) hb ha hM hγ
    (fun k _ ↦ measureReal_div_rpow_inv_slice_le_of_rpow_mgf hβ hV_nn hint hmgf hb ha hx k)
  exact hpeel.trans (mul_le_mul_of_nonneg_right (geometricSliceCount_cast_le ha hM)
    (Real.exp_pos _).le)

end FractionalPeeling

end ProbabilityTheory
