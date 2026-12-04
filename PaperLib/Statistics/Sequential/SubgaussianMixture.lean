module

public import PaperLib.Statistics.Sequential.ConfidenceSequence
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.GaussianTail.MillsRatio
import PaperLib.Probability.GaussianTail.TaylorBounds
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Stitched Iterated-Logarithm and One-Sided Normal-Mixture Sub-Gaussian Boundaries

Building on `PaperLib.Statistics.Sequential.ConfidenceSequence`, this module develops two
anytime-valid sub-Gaussian boundary-crossing inequalities due to Robbins (1970) and Howard, Ramdas,
McAuliffe, and Sekhon (2021):

- **Geometric-epoch stitching and finite law of the iterated logarithm (LIL)**: dyadic geometric
  epochs `k ∈ [2 ^ m, 2 ^ (m + 1))` with rational linear tangent approximations `(1, 7 / 10)` on
  `[1, 2]` and midpoint convexity of `(m + 1) ^ (-7 / 5)` yield the universal stitched boundary
  `howardLILBoundary c α k = 1.7 * √(c * k * (log (log (2 * k)) + 0.72 * log (5.2 / α)))` with
  infinite-horizon crossing probability at most `α` for all `α ∈ (0, 1)`, together with its finite
  prefix specialization and calibrated anytime-valid p-value `howardLILPValue`.
- **One-sided half-normal mixture e-process and normal-mixture boundary**: integrating the
  exponential tilting family `subgaussianExpProcess X c lam` against the half-normal prior density
  `√(2 * c * ρ / π) * exp (-c * ρ * lam ^ 2 / 2)` on `(0, ∞)` produces the closed-form test
  supermartingale and e-process
  `halfNormalMixtureProcess X c ρ n ω =
    2 * √(ρ / (n + ρ)) * exp ((∑_{k < n} X_k)^2 / (2 * c * (n + ρ))) * Φ((∑_{k < n} X_k) /
      √(c * (n + ρ)))`,
  yielding the one-sided normal-mixture uniform boundary `normalMixtureBoundary` with log factor
  `log (1 + √((k + ρ) / (4 * ρ)) / α) = log (1 + √((k + ρ) / ρ) / (2 * α))` and calibrated
  p-value `normalMixturePValue`.
- **Rademacher example**: explicit verification of the hypotheses on `Bool` under fair Bernoulli
  laws.

## Main declarations

- `ProbabilityTheory.howardLILBoundary`, `ProbabilityTheory.howardLILBoundary_def`,
  `ProbabilityTheory.measureReal_exists_pos_sum_ge_howardLILBoundary_le`,
  `ProbabilityTheory.measureReal_exists_Icc_sum_ge_howardLILBoundary_le`,
  `ProbabilityTheory.howardLILPValue`, `ProbabilityTheory.measureReal_howardLILPValue_le`.
- `ProbabilityTheory.halfNormalMixtureProcess`,
  `ProbabilityTheory.halfNormalMixtureProcess_eq_integral`,
  `ProbabilityTheory.isTestSupermartingale_halfNormalMixtureProcess`,
  `ProbabilityTheory.isEProcess_halfNormalMixtureProcess`,
  `ProbabilityTheory.normalMixtureBoundary`,
  `ProbabilityTheory.measureReal_exists_pos_sum_ge_normalMixtureBoundary_le`,
  `ProbabilityTheory.measureReal_exists_Icc_sum_ge_normalMixtureBoundary_le`,
  `ProbabilityTheory.normalMixturePValue`,
  `ProbabilityTheory.measureReal_normalMixturePValue_le`.
- `ProbabilityTheory.exists_nontrivial_subgaussian_mixture_witness`.
-/

@[expose] public section

open Filter Function Set Topology MeasureTheory Real
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-! ### Part 1: Geometric-epoch stitching and Howard's finite-LIL boundary -/

section StitchedLIL

/-- Howard–Ramdas–McAuliffe–Sekhon stitched iterated-logarithm boundary for conditionally
`c`-sub-Gaussian partial sums at level `α ∈ (0, 1)` and positive step `k ≥ 1`:
`u_{c, α}(k) = (17 / 10) * √(c * k * (log (log (2 * k)) + (18 / 25) * log (26 / (5 * α))))`. -/
noncomputable def howardLILBoundary (c α : ℝ) (k : ℕ) : ℝ :=
  (17 / 10 : ℝ) *
    Real.sqrt (c * k *
      (Real.log (Real.log (2 * (k : ℝ))) + (18 / 25 : ℝ) * Real.log (26 / (5 * α))))

/-- Definitional formula for `howardLILBoundary` with decimal constants `1.7`, `0.72`, `5.2`. -/
lemma howardLILBoundary_def (c α : ℝ) (k : ℕ) :
    howardLILBoundary c α k =
      (1.7 : ℝ) * Real.sqrt
        (c * k * (Real.log (Real.log (2 * (k : ℝ))) + (0.72 : ℝ) * Real.log (5.2 / α))) := by
  unfold howardLILBoundary
  have h1 : (17 / 10 : ℝ) = 1.7 := by norm_num
  have h2 : (18 / 25 : ℝ) = 0.72 := by norm_num
  have h3 : 26 / (5 * α) = (5.2 : ℝ) / α := by ring
  rw [h1, h2, h3]

/-- Nonnegativity of `howardLILBoundary`. -/
lemma howardLILBoundary_nonneg (c α : ℝ) (k : ℕ) : 0 ≤ howardLILBoundary c α k :=
  mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

/-- Certified rational lower bound `693 / 1000 < log 2`. -/
private lemma log_two_gt_693_div_1000 : (693 / 1000 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt two_pos]
  have h1 : (1 / 2 : ℝ) < Real.expNegTaylorPoly 8 (693 / 1000) := by
    rw [Real.expNegTaylorPoly_def]
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have h2 := h1.trans_le (Real.expNegTaylorPoly_even_le_exp_neg 4 (t := 693 / 1000) (by norm_num))
  have hmul := mul_lt_mul_of_pos_left h2 (mul_pos two_pos (Real.exp_pos (693 / 1000 : ℝ)))
  have hexp : 2 * Real.exp (693 / 1000 : ℝ) * Real.exp (-(693 / 1000 : ℝ)) = 2 := by
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  linarith

/-- Certified rational lower bound `8 / 5 < log (26 / 5)`. -/
private lemma log_26_div_5_gt_8_div_5 : (8 / 5 : ℝ) < Real.log (26 / 5) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have ht : (5 / 26 : ℝ) < Real.expNegTaylorPoly 8 (8 / 5) := by
    rw [Real.expNegTaylorPoly_def]
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have hexp := ht.trans_le (Real.expNegTaylorPoly_even_le_exp_neg 4 (t := 8 / 5) (by norm_num))
  have hm := mul_lt_mul_of_pos_left hexp
    (mul_pos (by norm_num : (0 : ℝ) < 26 / 5) (Real.exp_pos (8 / 5 : ℝ)))
  have heq : (26 / 5 : ℝ) * Real.exp (8 / 5 : ℝ) * Real.exp (-(8 / 5 : ℝ)) = 26 / 5 := by
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  linarith

/-- Certified rational lower bound `-1 < log (693 / 1000)`. -/
private lemma log_693_div_1000_gt_neg_one : (-1 : ℝ) < Real.log (693 / 1000) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have ht := Real.exp_neg_lt_expNegTaylorPoly_odd 1 (t := 1) one_pos
  rw [Real.expNegTaylorPoly_def] at ht
  simp [Finset.sum_range_succ, Nat.factorial] at ht
  linarith

/-- Rational linear approximation on `[1, 2]`: `(1 + (7 / 10) * u) ^ 2 ≤ (289 / 100) * u` for all
`u ∈ [1, 2]`. -/
private lemma sq_one_add_seven_tenths_le {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) :
    (1 + (7 / 10 : ℝ) * u) ^ 2 ≤ (289 / 100 : ℝ) * u := by
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu1) (sub_nonpos.mpr hu2)]

/-- Midpoint convexity telescoping inequality for `x ^ (-7 / 5)` at `x ≥ 1`:
`x ^ (-7 / 5) ≤ (5 / 2) * ((x - 1 / 2) ^ (-2 / 5) - (x + 1 / 2) ^ (-2 / 5))`. -/
private lemma rpow_neg_seven_fifths_le_midpoint_diff {x : ℝ} (hx : 1 ≤ x) :
    x ^ (-7 / 5 : ℝ) ≤
      (5 / 2 : ℝ) * ((x - 1 / 2) ^ (-2 / 5 : ℝ) - (x + 1 / 2) ^ (-2 / 5 : ℝ)) := by
  let ψ : ℝ → ℝ := fun u ↦ (x + u) ^ (-7 / 5 : ℝ) + (x - u) ^ (-7 / 5 : ℝ) - 2 * x ^ (-7 / 5 : ℝ)
  have hψ_deriv : ∀ u ∈ Icc (0 : ℝ) (1 / 2),
      HasDerivAt ψ ((-7 / 5 : ℝ) * (x + u) ^ (-12 / 5 : ℝ) -
        (-7 / 5 : ℝ) * (x - u) ^ (-12 / 5 : ℝ)) u := fun u hu ↦ by
    have hxp : 0 < x + u := by linarith [hu.1]
    have hxm : 0 < x - u := by linarith [hu.2]
    have d1 : HasDerivAt (fun v ↦ (x + v) ^ (-7 / 5 : ℝ))
        ((-7 / 5 : ℝ) * (x + u) ^ (-12 / 5 : ℝ)) u := by
      exact (((hasDerivAt_id u).const_add x).rpow_const (p := (-7 / 5 : ℝ))
        (Or.inl hxp.ne')).congr_deriv (by simp; norm_num)
    have d2 : HasDerivAt (fun v ↦ (x - v) ^ (-7 / 5 : ℝ))
        (-((-7 / 5 : ℝ) * (x - u) ^ (-12 / 5 : ℝ))) u := by
      exact (((hasDerivAt_id u).const_sub x).rpow_const (p := (-7 / 5 : ℝ))
        (Or.inl hxm.ne')).congr_deriv (by simp; norm_num)
    exact ((d1.add d2).sub_const (2 * x ^ (-7 / 5 : ℝ))).congr_deriv (by ring)
  have hψ_mono : MonotoneOn ψ (Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun u hu ↦ (hψ_deriv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hψ_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      fun u hu ↦ ?_
    have hu' := interior_subset hu
    rw [(hψ_deriv u hu').deriv]
    have hle : (x + u) ^ (-12 / 5 : ℝ) ≤ (x - u) ^ (-12 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [hu'.2]) (by linarith [hu'.1]) (by norm_num)
    linarith
  have hψ_nonneg : ∀ u ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ ψ u := fun u hu ↦ by
    have h0 : ψ 0 = 0 := by simp [ψ]; ring
    exact h0 ▸ hψ_mono ⟨le_rfl, by norm_num⟩ hu hu.1
  let φ : ℝ → ℝ := fun u ↦
    (5 / 2 : ℝ) * ((x - u) ^ (-2 / 5 : ℝ) - (x + u) ^ (-2 / 5 : ℝ)) - 2 * u * x ^ (-7 / 5 : ℝ)
  have hφ_deriv : ∀ u ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt φ (ψ u) u := fun u hu ↦ by
    have hxp : 0 < x + u := by linarith [hu.1]
    have hxm : 0 < x - u := by linarith [hu.2]
    have d1 : HasDerivAt (fun v ↦ (x - v) ^ (-2 / 5 : ℝ))
        ((2 / 5 : ℝ) * (x - u) ^ (-7 / 5 : ℝ)) u := by
      exact (((hasDerivAt_id u).const_sub x).rpow_const (p := (-2 / 5 : ℝ))
        (Or.inl hxm.ne')).congr_deriv (by simp; norm_num)
    have d2 : HasDerivAt (fun v ↦ (x + v) ^ (-2 / 5 : ℝ))
        ((-2 / 5 : ℝ) * (x + u) ^ (-7 / 5 : ℝ)) u := by
      exact (((hasDerivAt_id u).const_add x).rpow_const (p := (-2 / 5 : ℝ))
        (Or.inl hxp.ne')).congr_deriv (by simp; norm_num)
    have d3 : HasDerivAt (fun v ↦ 2 * v * x ^ (-7 / 5 : ℝ)) (2 * x ^ (-7 / 5 : ℝ)) u := by
      simpa using ((hasDerivAt_id u).const_mul 2).mul_const (x ^ (-7 / 5 : ℝ))
    exact (((d1.sub d2).const_mul (5 / 2 : ℝ)).sub d3).congr_deriv (by dsimp [ψ]; ring)
  have hφ_mono : MonotoneOn φ (Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun u hu ↦ (hφ_deriv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hφ_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      fun u hu ↦ by
        rw [(hφ_deriv u (interior_subset hu)).deriv]
        exact hψ_nonneg u (interior_subset hu)
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hhalf := hφ0 ▸ hφ_mono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  dsimp [φ] at hhalf
  linarith

/-- Partial-sum bound `∑_{m < N} (m + 1) ^ (-7 / 5) ≤ (26 / 5) * (log 2) ^ (7 / 5)` for every
`N : ℕ`. -/
private lemma sum_rpow_neg_seven_fifths_le (N : ℕ) :
    ∑ m ∈ Finset.range N, ((m : ℝ) + 1) ^ (-7 / 5 : ℝ) ≤
      (26 / 5 : ℝ) * (Real.log 2) ^ (7 / 5 : ℝ) := by
  have hrpow_le_of_pow5 {a b : ℝ} (hb : 0 ≤ b) (h5 : a ^ 5 ≤ b ^ 5) : a ≤ b := by
    by_contra hlt; push Not at hlt
    exact (pow_lt_pow_left₀ hlt hb (by norm_num : 5 ≠ 0)).not_ge h5
  have hterm1 : (2 : ℝ) ^ (-7 / 5 : ℝ) ≤ 379 / 1000 := by
    refine hrpow_le_of_pow5 (by norm_num) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
    norm_num
  have hterm2 : (3 : ℝ) ^ (-7 / 5 : ℝ) ≤ 43 / 200 := by
    refine hrpow_le_of_pow5 (by norm_num) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have htail_val : (5 / 2 : ℝ) * (7 / 2 : ℝ) ^ (-2 / 5 : ℝ) ≤ 303 / 200 := by
    refine hrpow_le_of_pow5 (by norm_num) ?_
    rw [mul_pow, ← Real.rpow_natCast ((7 / 2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
    norm_num
  have htele_gen : ∀ K : ℕ, ∑ x ∈ Finset.range K, (((3 + x : ℕ) : ℝ) + 1) ^ (-7 / 5 : ℝ) ≤
      (5 / 2 : ℝ) * (7 / 2 : ℝ) ^ (-2 / 5 : ℝ) := fun K ↦ by
    calc ∑ x ∈ Finset.range K, (((3 + x : ℕ) : ℝ) + 1) ^ (-7 / 5 : ℝ)
        ≤ ∑ x ∈ Finset.range K, (5 / 2 : ℝ) *
            (((((3 + x : ℕ) : ℝ) + 1) - 1 / 2) ^ (-2 / 5 : ℝ) -
              ((((3 + x : ℕ) : ℝ) + 1) + 1 / 2) ^ (-2 / 5 : ℝ)) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          have h0 : (0 : ℝ) ≤ ((3 + x : ℕ) : ℝ) := Nat.cast_nonneg (3 + x)
          exact rpow_neg_seven_fifths_le_midpoint_diff (by linarith)
      _ = (5 / 2 : ℝ) * ((7 / 2 : ℝ) ^ (-2 / 5 : ℝ) -
            ((K : ℝ) + 7 / 2) ^ (-2 / 5 : ℝ)) := by
          induction K with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, ih]
            push_cast
            have h1 : (3 : ℝ) + (k : ℝ) + 1 - 1 / 2 = (k : ℝ) + 7 / 2 := by ring
            have h2 : (3 : ℝ) + (k : ℝ) + 1 + 1 / 2 = (k : ℝ) + 1 + 7 / 2 := by ring
            rw [h1, h2]
            ring
      _ ≤ (5 / 2 : ℝ) * (7 / 2 : ℝ) ^ (-2 / 5 : ℝ) := by
          have hnn : 0 ≤ ((K : ℝ) + 7 / 2) ^ (-2 / 5 : ℝ) := by positivity
          linarith
  have h3_le : ∑ m ∈ Finset.range (max N 3), ((m : ℝ) + 1) ^ (-7 / 5 : ℝ) ≤ 3109 / 1000 := by
    obtain ⟨K, hK⟩ : ∃ K, max N 3 = 3 + K :=
      ⟨max N 3 - 3, (Nat.add_sub_of_le (le_max_right N 3)).symm⟩
    rw [hK, Finset.sum_range_add]
    have hinit : ∑ x ∈ Finset.range 3, ((x : ℝ) + 1) ^ (-7 / 5 : ℝ) ≤
        1 + 379 / 1000 + 43 / 200 := by
      simp [Finset.sum_range_succ]
      linarith
    linarith [htele_gen K]
  have hlog_pow : (3109 / 1000 : ℝ) ≤ (26 / 5 : ℝ) * (Real.log 2) ^ (7 / 5 : ℝ) := by
    have h693 : (3109 / 1000 : ℝ) ≤ (26 / 5 : ℝ) * (693 / 1000 : ℝ) ^ (7 / 5 : ℝ) := by
      refine hrpow_le_of_pow5 (by positivity) ?_
      rw [mul_pow, ← Real.rpow_natCast ((693 / 1000 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
      norm_num
    exact h693.trans <| mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by norm_num) log_two_gt_693_div_1000.le (by norm_num)) (by norm_num)
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left N 3))
    fun _ _ _ ↦ by positivity).trans (h3_le.trans hlog_pow)

/-- **Howard–Ramdas–McAuliffe–Sekhon stitched iterated-logarithm inequality**: under a probability
measure `P`, if `(X n)` are `ℱ (n + 1)`-measurable observations satisfying the one-sided
conditional `c`-sub-Gaussian MGF bound (`c > 0`) for nonnegative tilts `lam ≥ 0`, then for every
`α ∈ (0, 1)`,
`P.real {ω | ∃ k ≥ 1, howardLILBoundary c α k ≤ ∑ j ∈ range k, X j ω} ≤ α`. -/
theorem measureReal_exists_pos_sum_ge_howardLILBoundary_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {c α : ℝ} (hc : 0 < c)
    (hα0 : 0 < α) (hα1 : α < 1)
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_int : ∀ (lam : ℝ), 0 ≤ lam → ∀ n, Integrable (fun ω ↦ Real.exp (lam * X n ω)) P)
    (hmgf : ∀ (lam : ℝ), 0 ≤ lam → ∀ n, P[fun ω ↦ Real.exp (lam * X n ω) | ℱ n] ≤ᵐ[P]
      fun _ ↦ Real.exp (c * lam ^ 2 / 2)) :
    P.real {ω | ∃ k : ℕ, 1 ≤ k ∧ howardLILBoundary c α k ≤ ∑ j ∈ Finset.range k, X j ω} ≤ α := by
  let A : ℕ → ℝ := fun m ↦
    Real.log (((m : ℝ) + 1) * Real.log 2) + (18 / 25 : ℝ) * Real.log (26 / (5 * α))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h26_gt : 1 < 26 / (5 * α) := (one_lt_div (by positivity)).mpr (by linarith)
  have hA_pos : ∀ m : ℕ, 0 < A m := fun m ↦ by
    dsimp [A]
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith
    have h1 : (693 / 1000 : ℝ) < ((m : ℝ) + 1) * Real.log 2 :=
      log_two_gt_693_div_1000.trans_le (le_mul_of_one_le_left hlog2_pos.le hm1)
    have h2 : (26 / 5 : ℝ) < 26 / (5 * α) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have hl1 : Real.log (693 / 1000) < Real.log (((m : ℝ) + 1) * Real.log 2) :=
      Real.log_lt_log (by norm_num) h1
    have hl2 : (8 / 5 : ℝ) < Real.log (26 / (5 * α)) :=
      log_26_div_5_gt_8_div_5.trans (Real.log_lt_log (by norm_num) h2)
    linarith [log_693_div_1000_gt_neg_one]
  let E_epoch : ℕ → Set Ω := fun m ↦
    {ω | ∃ k : ℕ, 2 ^ m ≤ k ∧ k < 2 ^ (m + 1) ∧
      howardLILBoundary c α k ≤ ∑ j ∈ Finset.range k, X j ω}
  have hE_prob : ∀ m : ℕ,
      P.real (E_epoch m) ≤ (5 * α / 26) * (((m : ℝ) + 1) * Real.log 2) ^ (-7 / 5 : ℝ) := fun m ↦ by
    let s2m : ℝ := Real.sqrt ((2 : ℝ) ^ m)
    let a : ℝ := Real.sqrt c * s2m * Real.sqrt (A m)
    let b : ℝ := (7 / 10 : ℝ) * Real.sqrt c / s2m * Real.sqrt (A m)
    have hs2m_pos : 0 < s2m := Real.sqrt_pos.mpr (by positivity)
    have hAm_pos : 0 < A m := hA_pos m
    have hb_pos : 0 < b := by dsimp [b]; positivity
    have hlam_nn : 0 ≤ 2 * b / c := by positivity
    have hsub : E_epoch m ⊆ {ω | ∃ k : ℕ, a + b * k ≤ ∑ j ∈ Finset.range k, X j ω} := by
      rintro ω ⟨k, hk_lo, hk_hi, hk_sum⟩
      refine ⟨k, le_trans ?_ hk_sum⟩
      let u : ℝ := (k : ℝ) / (2 : ℝ) ^ m
      have hu1 : 1 ≤ u := (one_le_div (by positivity)).mpr (by exact_mod_cast hk_lo)
      have hu2 : u ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by
        have hk' : (k : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast hk_hi.le
        simpa [pow_succ, mul_comm] using hk')
      have hk_eq : (k : ℝ) = (2 : ℝ) ^ m * u := by dsimp [u]; field_simp
      have hA_le : A m ≤
          Real.log (Real.log (2 * (k : ℝ))) + (18 / 25 : ℝ) * Real.log (26 / (5 * α)) := by
        dsimp [A]
        gcongr
        have h2k : (2 : ℝ) ^ (m + 1) ≤ 2 * (k : ℝ) := by
          rw [pow_succ']; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk_lo) zero_le_two
        have hlog_eq : Real.log ((2 : ℝ) ^ (m + 1)) = ((m : ℝ) + 1) * Real.log 2 := by
          rw [Real.log_pow]; push_cast; rfl
        exact hlog_eq ▸ Real.log_le_log (by positivity) h2k
      have hlin_eq : a + b * k =
          Real.sqrt c * s2m * Real.sqrt (A m) * (1 + (7 / 10 : ℝ) * u) := by
        have hb_eq : b * k = Real.sqrt c * s2m * Real.sqrt (A m) * ((7 / 10 : ℝ) * u) := by
          dsimp [b]
          have hs_sq : s2m ^ 2 = (2 : ℝ) ^ m := Real.sq_sqrt (by positivity)
          rw [hk_eq, ← hs_sq]
          field_simp [hs2m_pos.ne']
        dsimp [a]
        rw [hb_eq]
        ring
      rw [hlin_eq, howardLILBoundary]
      have hsq : (Real.sqrt c * s2m * Real.sqrt (A m) * (1 + (7 / 10 : ℝ) * u)) ^ 2 ≤
          ((17 / 10 : ℝ) * Real.sqrt (c * k *
            (Real.log (Real.log (2 * (k : ℝ))) +
              (18 / 25 : ℝ) * Real.log (26 / (5 * α))))) ^ 2 := by
        have hlhs : (Real.sqrt c * s2m * Real.sqrt (A m) * (1 + (7 / 10 : ℝ) * u)) ^ 2 =
            c * (2 : ℝ) ^ m * A m * (1 + (7 / 10 : ℝ) * u) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hc.le, Real.sq_sqrt (by positivity),
            Real.sq_sqrt hAm_pos.le]
        have hrhs : ((17 / 10 : ℝ) * Real.sqrt (c * k *
            (Real.log (Real.log (2 * (k : ℝ))) + (18 / 25 : ℝ) * Real.log (26 / (5 * α))))) ^ 2 =
            (289 / 100 : ℝ) * (c * ((2 : ℝ) ^ m * u) *
              (Real.log (Real.log (2 * (k : ℝ))) + (18 / 25 : ℝ) * Real.log (26 / (5 * α)))) := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg hc.le (Nat.cast_nonneg k))
            (hAm_pos.le.trans hA_le)), hk_eq]
          norm_num
        rw [hlhs, hrhs]
        calc c * (2 : ℝ) ^ m * A m * (1 + (7 / 10 : ℝ) * u) ^ 2
            ≤ c * (2 : ℝ) ^ m * A m * ((289 / 100 : ℝ) * u) :=
              mul_le_mul_of_nonneg_left (sq_one_add_seven_tenths_le hu1 hu2)
                (mul_nonneg (mul_nonneg hc.le (by positivity)) hAm_pos.le)
          _ ≤ c * (2 : ℝ) ^ m *
              (Real.log (Real.log (2 * (k : ℝ))) + (18 / 25 : ℝ) * Real.log (26 / (5 * α))) *
                ((289 / 100 : ℝ) * u) := by
              gcongr
          _ = _ := by ring
      exact le_of_sq_le_sq hsq (howardLILBoundary_nonneg c α k)
    have hcross := (measureReal_mono hsub (measure_ne_top P _)).trans
      (measureReal_exists_sum_ge_le_of_condExp_exp_le_at hc hb_pos.le hX_meas
        (hX_int _ hlam_nn) (hmgf _ hlam_nn))
    have hab : -2 * a * b / c = -(7 / 5 : ℝ) * A m := by
      dsimp [a, b]
      field_simp [hc.ne', hs2m_pos.ne']
      rw [Real.sq_sqrt hc.le, Real.sq_sqrt hAm_pos.le]
      ring
    refine hcross.trans ?_
    rw [hab]
    have hexp_le : -(7 / 5 : ℝ) * A m ≤
        (-7 / 5 : ℝ) * Real.log (((m : ℝ) + 1) * Real.log 2) - Real.log (26 / (5 * α)) := by
      dsimp [A]
      have hlg : 0 ≤ Real.log (26 / (5 * α)) := Real.log_nonneg h26_gt.le
      linarith
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hpos_m : 0 < ((m : ℝ) + 1) * Real.log 2 := mul_pos hm1 hlog2_pos
    calc Real.exp (-(7 / 5 : ℝ) * A m)
        ≤ Real.exp ((-7 / 5 : ℝ) * Real.log (((m : ℝ) + 1) * Real.log 2) -
            Real.log (26 / (5 * α))) := Real.exp_le_exp.mpr hexp_le
      _ = Real.exp ((-7 / 5 : ℝ) * Real.log (((m : ℝ) + 1) * Real.log 2)) /
            Real.exp (Real.log (26 / (5 * α))) := Real.exp_sub _ _
      _ = (5 * α / 26) * (((m : ℝ) + 1) * Real.log 2) ^ (-7 / 5 : ℝ) := by
          rw [Real.exp_log (by positivity), mul_comm (-7 / 5 : ℝ),
            ← Real.rpow_def_of_pos hpos_m]
          field_simp [hα0.ne']
  have hcover : {ω | ∃ k : ℕ, 1 ≤ k ∧ howardLILBoundary c α k ≤ ∑ j ∈ Finset.range k, X j ω} ⊆
      ⋃ m : ℕ, E_epoch m := by
    rintro ω ⟨k, hk1, hk_sum⟩
    refine Set.mem_iUnion.mpr ⟨Nat.log 2 k, k, Nat.pow_log_le_self 2 (by omega),
      Nat.lt_pow_succ_log_self one_lt_two k, hk_sum⟩
  let g : ℕ → ℝ := fun m ↦ (5 * α / 26) * (((m : ℝ) + 1) * Real.log 2) ^ (-7 / 5 : ℝ)
  have hg_nn : ∀ m : ℕ, 0 ≤ g m := fun m ↦ by
    dsimp [g]
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hm1 : (0 : ℝ) ≤ (m : ℝ) + 1 := by linarith
    have hmul_nn : 0 ≤ ((m : ℝ) + 1) * Real.log 2 := mul_nonneg hm1 hlog2_pos.le
    positivity
  have hfin_sum : ∀ N : ℕ, ∑ m ∈ Finset.range N, ENNReal.ofReal (g m) ≤ ENNReal.ofReal α :=
      fun N ↦ by
    rw [← ENNReal.ofReal_sum_of_nonneg fun m _ ↦ hg_nn m]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∑ m ∈ Finset.range N, g m
        = (5 * α / 26) * (Real.log 2) ^ (-7 / 5 : ℝ) *
            ∑ m ∈ Finset.range N, ((m : ℝ) + 1) ^ (-7 / 5 : ℝ) := by
          dsimp [g]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          have hm1 : (0 : ℝ) ≤ (m : ℝ) + 1 := by linarith
          rw [Real.mul_rpow hm1 hlog2_pos.le]
          ring
      _ ≤ (5 * α / 26) * (Real.log 2) ^ (-7 / 5 : ℝ) *
            ((26 / 5 : ℝ) * (Real.log 2) ^ (7 / 5 : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_rpow_neg_seven_fifths_le N) (by positivity)
      _ = α := by
          have hrp : (Real.log 2) ^ (-7 / 5 : ℝ) * (Real.log 2) ^ (7 / 5 : ℝ) = 1 := by
            rw [← Real.rpow_add hlog2_pos]; norm_num
          linear_combination α * hrp
  have hunion : P (⋃ m : ℕ, E_epoch m) ≤ ENNReal.ofReal α := by
    refine (measure_iUnion_le E_epoch).trans ?_
    have hterm : ∀ m : ℕ, P (E_epoch m) ≤ ENNReal.ofReal (g m) := fun m ↦ by
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (hE_prob m)
    exact ENNReal.tsum_le_of_sum_range_le fun N ↦
      (Finset.sum_le_sum fun m _ ↦ hterm m).trans (hfin_sum N)
  have hle_top := (measure_mono hcover).trans hunion
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_top
  rwa [ENNReal.toReal_ofReal hα0.le, ← measureReal_def] at hreal

/-- Finite-horizon specialization of `measureReal_exists_pos_sum_ge_howardLILBoundary_le`: for any
horizon `N : ℕ` and `α ∈ (0, 1)`,
`P.real {ω | ∃ k ∈ Icc 1 N, howardLILBoundary c α k ≤ ∑ j ∈ range k, X j ω} ≤ α`. -/
theorem measureReal_exists_Icc_sum_ge_howardLILBoundary_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {c α : ℝ} (hc : 0 < c)
    (hα0 : 0 < α) (hα1 : α < 1) (N : ℕ)
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_int : ∀ (lam : ℝ), 0 ≤ lam → ∀ n, Integrable (fun ω ↦ Real.exp (lam * X n ω)) P)
    (hmgf : ∀ (lam : ℝ), 0 ≤ lam → ∀ n, P[fun ω ↦ Real.exp (lam * X n ω) | ℱ n] ≤ᵐ[P]
      fun _ ↦ Real.exp (c * lam ^ 2 / 2)) :
    P.real {ω | ∃ k ∈ Finset.Icc 1 N, howardLILBoundary c α k ≤ ∑ j ∈ Finset.range k, X j ω} ≤
      α := by
  have hsub : {ω | ∃ k ∈ Finset.Icc 1 N, howardLILBoundary c α k ≤ ∑ j ∈ Finset.range k, X j ω} ⊆
      {ω | ∃ k : ℕ, 1 ≤ k ∧ howardLILBoundary c α k ≤ ∑ j ∈ Finset.range k, X j ω} := by
    rintro ω ⟨k, hk, hsum⟩
    exact ⟨k, (Finset.mem_Icc.mp hk).1, hsum⟩
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    (measureReal_exists_pos_sum_ge_howardLILBoundary_le hc hα0 hα1 hX_meas hX_int hmgf)

/-- Closed-form anytime-valid stitched iterated-logarithm p-value over a horizon `N : ℕ`: returns
`1` if `N = 0` or every positive partial sum `S_k` (`1 ≤ k ≤ N`) is nonpositive, and otherwise the
minimum over `1 ≤ k ≤ N` of
`min 1 (5.2 * exp (-(max (S_k, 0)^2 / (2.0808 * c * k) - log (log (2 * k)) / 0.72)))`. -/
noncomputable def howardLILPValue {Ω : Type*} (X : ℕ → Ω → ℝ) (c : ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  Finset.inf' (insert 0 (Finset.Icc 1 N)) (Finset.insert_nonempty 0 _) fun k ↦
    if k = 0 then 1
    else min 1 ((26 / 5 : ℝ) * Real.exp
      (-(max (∑ j ∈ Finset.range k, X j ω) 0 ^ 2 / ((5202 / 2500 : ℝ) * c * k) -
          Real.log (Real.log (2 * (k : ℝ))) / (18 / 25 : ℝ))))

/-- `howardLILPValue` takes values in `(0, 1]`. -/
theorem howardLILPValue_mem_Ioc {Ω : Type*} (X : ℕ → Ω → ℝ) (c : ℝ) (N : ℕ) (ω : Ω) :
    howardLILPValue X c N ω ∈ Ioc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [howardLILPValue, Finset.lt_inf'_iff]
    intro k _
    split_ifs with hk0
    · exact one_pos
    · exact lt_min one_pos (by positivity)
  · rw [howardLILPValue]
    exact (Finset.inf'_le _ (Finset.mem_insert_self 0 _)).trans_eq (by simp)

/-- **Super-uniformity of `howardLILPValue`**: for any `c > 0`, `N : ℕ`, and `α ∈ (0, 1]`, under
one-sided conditional `c`-sub-Gaussian increments,
`P.real {ω | howardLILPValue X c N ω ≤ α} ≤ α`. -/
theorem measureReal_howardLILPValue_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {c α : ℝ} (hc : 0 < c)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (N : ℕ)
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_int : ∀ (lam : ℝ), 0 ≤ lam → ∀ n, Integrable (fun ω ↦ Real.exp (lam * X n ω)) P)
    (hmgf : ∀ (lam : ℝ), 0 ≤ lam → ∀ n, P[fun ω ↦ Real.exp (lam * X n ω) | ℱ n] ≤ᵐ[P]
      fun _ ↦ Real.exp (c * lam ^ 2 / 2)) :
    P.real {ω | howardLILPValue X c N ω ≤ α} ≤ α := by
  rcases hα1.eq_or_lt with rfl | hα_lt1
  · exact (measureReal_mono (Set.subset_univ _) (measure_ne_top P _)).trans_eq probReal_univ
  have hsub : {ω | howardLILPValue X c N ω ≤ α} ⊆
      {ω | ∃ k ∈ Finset.Icc 1 N, howardLILBoundary c α k ≤ ∑ j ∈ Finset.range k, X j ω} := by
    intro ω hω
    rw [mem_ofPred_eq, howardLILPValue, Finset.inf'_le_iff] at hω
    obtain ⟨k, hk_mem, hk_le⟩ := hω
    rcases Finset.mem_insert.mp hk_mem with rfl | hk_icc
    · simp only [↓reduceIte] at hk_le; linarith
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_icc).1
    have hk0 : k ≠ 0 := by omega
    simp only [hk0, ↓reduceIte, min_le_iff] at hk_le
    have hexp_le : (26 / 5 : ℝ) * Real.exp
        (-(max (∑ j ∈ Finset.range k, X j ω) 0 ^ 2 / ((5202 / 2500 : ℝ) * c * k) -
          Real.log (Real.log (2 * (k : ℝ))) / (18 / 25 : ℝ))) ≤ α :=
      hk_le.resolve_left hα_lt1.not_ge
    refine ⟨k, hk_icc, ?_⟩
    have hdiv_le : Real.exp
        (-(max (∑ j ∈ Finset.range k, X j ω) 0 ^ 2 / ((5202 / 2500 : ℝ) * c * k) -
          Real.log (Real.log (2 * (k : ℝ))) / (18 / 25 : ℝ))) ≤ 5 * α / 26 := by linarith
    have hlog_le := (Real.log_le_log (Real.exp_pos _) hdiv_le).trans_eq
      (show Real.log (5 * α / 26) = -Real.log (26 / (5 * α)) by
        rw [← Real.log_inv, inv_div])
    rw [Real.log_exp] at hlog_le
    have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hck_pos : 0 < (5202 / 2500 : ℝ) * c * k := by positivity
    have hsq_ge : (289 / 100 : ℝ) * (c * k *
        (Real.log (Real.log (2 * (k : ℝ))) + (18 / 25 : ℝ) * Real.log (26 / (5 * α)))) ≤
        max (∑ j ∈ Finset.range k, X j ω) 0 ^ 2 := by
      have h1 : Real.log (Real.log (2 * (k : ℝ))) / (18 / 25 : ℝ) + Real.log (26 / (5 * α)) ≤
          max (∑ j ∈ Finset.range k, X j ω) 0 ^ 2 / ((5202 / 2500 : ℝ) * c * k) := by linarith
      have h2 := (le_div_iff₀ hck_pos).mp h1
      linarith
    have hpos_u : 0 < howardLILBoundary c α k := by
      unfold howardLILBoundary
      refine mul_pos (by norm_num) (Real.sqrt_pos.mpr ?_)
      have h2k : (2 : ℝ) ≤ 2 * (k : ℝ) := by linarith
      have hl1 : Real.log (693 / 1000) < Real.log (Real.log (2 * (k : ℝ))) :=
        Real.log_lt_log (by norm_num)
          (log_two_gt_693_div_1000.trans_le (Real.log_le_log two_pos h2k))
      have h2 : (26 / 5 : ℝ) < 26 / (5 * α) := by
        rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
      have hl2 := log_26_div_5_gt_8_div_5.trans (Real.log_lt_log (by norm_num) h2)
      exact mul_pos (mul_pos hc (by linarith)) (by linarith [log_693_div_1000_gt_neg_one])
    have hu_sq : howardLILBoundary c α k ^ 2 ≤ max (∑ j ∈ Finset.range k, X j ω) 0 ^ 2 := by
      unfold howardLILBoundary
      have hrad_nn : 0 ≤ c * k *
          (Real.log (Real.log (2 * (k : ℝ))) + (18 / 25 : ℝ) * Real.log (26 / (5 * α))) := by
        by_contra hneg; push Not at hneg
        have : howardLILBoundary c α k = 0 := by
          unfold howardLILBoundary; rw [Real.sqrt_eq_zero_of_nonpos hneg.le, mul_zero]
        linarith
      rw [mul_pow, Real.sq_sqrt hrad_nn]
      linarith
    have hmax_ge : howardLILBoundary c α k ≤ max (∑ j ∈ Finset.range k, X j ω) 0 :=
      le_of_sq_le_sq hu_sq (le_max_right _ _)
    rcases le_total 0 (∑ j ∈ Finset.range k, X j ω) with hnn | hneg
    · rwa [max_eq_left hnn] at hmax_ge
    · rw [max_eq_right hneg] at hmax_ge; linarith
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    (measureReal_exists_Icc_sum_ge_howardLILBoundary_le hc hα0 hα_lt1 N hX_meas hX_int hmgf)

end StitchedLIL

/-! ### Part 2: Robbins–Howard one-sided half-normal mixture e-process and boundary -/

section HalfNormalMixture

/-- Closed-form Robbins–Howard one-sided half-normal mixture process for partial sums of `X` with
sub-Gaussian scale `c > 0` and prior precision `ρ > 0`:
`M n ω = 2 * √(ρ / (n + ρ)) * exp ((∑_{k < n} X_k ω)^2 / (2 * c * (n + ρ))) *
  cdf (gaussianReal 0 1) ((∑_{k < n} X_k ω) / √(c * (n + ρ)))`. -/
noncomputable def halfNormalMixtureProcess {Ω : Type*} (X : ℕ → Ω → ℝ) (c ρ : ℝ) (n : ℕ)
    (ω : Ω) : ℝ :=
  2 * Real.sqrt (ρ / ((n : ℝ) + ρ)) *
    Real.exp ((∑ k ∈ Finset.range n, X k ω) ^ 2 / (2 * c * ((n : ℝ) + ρ))) *
    cdf (gaussianReal 0 1) ((∑ k ∈ Finset.range n, X k ω) / Real.sqrt (c * ((n : ℝ) + ρ)))

/-- Definitional formula for `halfNormalMixtureProcess`. -/
lemma halfNormalMixtureProcess_def {Ω : Type*} (X : ℕ → Ω → ℝ) (c ρ : ℝ) (n : ℕ) (ω : Ω) :
    halfNormalMixtureProcess X c ρ n ω =
      2 * Real.sqrt (ρ / ((n : ℝ) + ρ)) *
        Real.exp ((∑ k ∈ Finset.range n, X k ω) ^ 2 / (2 * c * ((n : ℝ) + ρ))) *
        cdf (gaussianReal 0 1) ((∑ k ∈ Finset.range n, X k ω) / Real.sqrt (c * ((n : ℝ) + ρ))) :=
  rfl

/-- At time `0`, `halfNormalMixtureProcess X c ρ 0` equals the constant function `1` for `ρ > 0`. -/
@[simp]
lemma halfNormalMixtureProcess_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (c : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    halfNormalMixtureProcess X c ρ 0 = 1 := by
  ext ω
  simp only [halfNormalMixtureProcess, Pi.one_apply, Nat.cast_zero, zero_add, div_self hρ.ne',
    Real.sqrt_one, mul_one, Finset.range_zero, Finset.sum_empty, zero_pow two_ne_zero, zero_div,
    Real.exp_zero, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  norm_num

/-- Strict positivity of `halfNormalMixtureProcess` for `ρ > 0`. -/
theorem halfNormalMixtureProcess_pos {Ω : Type*} (X : ℕ → Ω → ℝ) (c : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (n : ℕ) (ω : Ω) : 0 < halfNormalMixtureProcess X c ρ n ω := by
  have hnρ : 0 < (n : ℝ) + ρ := by positivity
  exact mul_pos (mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr (div_pos hρ hnρ))) (Real.exp_pos _))
    (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _)

/-- Nonnegativity of `halfNormalMixtureProcess` for `ρ > 0`. -/
lemma halfNormalMixtureProcess_nonneg {Ω : Type*} (X : ℕ → Ω → ℝ) (c : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (n : ℕ) (ω : Ω) : 0 ≤ halfNormalMixtureProcess X c ρ n ω :=
  (halfNormalMixtureProcess_pos X c hρ n ω).le

/-- Exact half-normal Laplace-transform identity on `(0, ∞)`: for `a > 0` and `s : ℝ`,
`∫ lam in Ioi 0, √(2 / π) * exp (lam * s - a * lam ^ 2 / 2) =
  (2 / √a) * exp (s ^ 2 / (2 * a)) * cdf (gaussianReal 0 1) (s / √a)`. -/
private lemma integral_Ioi_halfNormal_tilt {a : ℝ} (ha : 0 < a) (s : ℝ) :
    ∫ lam in Ioi (0 : ℝ), Real.sqrt (2 / Real.pi) * Real.exp (lam * s - a * lam ^ 2 / 2) =
      (2 / Real.sqrt a) * Real.exp (s ^ 2 / (2 * a)) *
        cdf (gaussianReal 0 1) (s / Real.sqrt a) := by
  let v : ℝ≥0 := ⟨a⁻¹, inv_nonneg.mpr ha.le⟩
  have hv : v ≠ 0 := by
    intro h0
    have : (v : ℝ) = 0 := congrArg NNReal.toReal h0
    exact (inv_pos.mpr ha).ne' this
  let μ : ℝ := s / a
  have hpt : ∀ lam : ℝ,
      Real.sqrt (2 / Real.pi) * Real.exp (lam * s - a * lam ^ 2 / 2) =
        ((2 / Real.sqrt a) * Real.exp (s ^ 2 / (2 * a))) * gaussianPDFReal μ v lam := fun lam ↦ by
    rw [gaussianPDFReal]
    have hv_coe : (v : ℝ) = a⁻¹ := rfl
    rw [hv_coe]
    have hcoef : (2 / Real.sqrt a) * (Real.sqrt (2 * Real.pi * a⁻¹))⁻¹ =
        Real.sqrt (2 / Real.pi) := by
      have hpi : 0 < Real.pi := Real.pi_pos
      rw [show 2 * Real.pi * a⁻¹ = (2 * Real.pi) / a by ring,
        Real.sqrt_div (by positivity), inv_div,
        show (2 / Real.sqrt a) * (Real.sqrt a / Real.sqrt (2 * Real.pi)) =
          2 / Real.sqrt (2 * Real.pi) by field_simp [ha.ne'],
        Real.sqrt_mul zero_le_two,
        show (2 : ℝ) / (Real.sqrt 2 * Real.sqrt Real.pi) =
          (Real.sqrt 2 * Real.sqrt 2) / (Real.sqrt 2 * Real.sqrt Real.pi) by
          rw [Real.mul_self_sqrt zero_le_two],
        mul_div_mul_left _ _ (Real.sqrt_pos.mpr two_pos).ne',
        ← Real.sqrt_div zero_le_two]
    have hexp_eq : s ^ 2 / (2 * a) + -(lam - μ) ^ 2 / (2 * a⁻¹) =
        lam * s - a * lam ^ 2 / 2 := by
      dsimp [μ]; field_simp [ha.ne']; ring
    calc Real.sqrt (2 / Real.pi) * Real.exp (lam * s - a * lam ^ 2 / 2)
        = ((2 / Real.sqrt a) * (Real.sqrt (2 * Real.pi * a⁻¹))⁻¹) *
            Real.exp (s ^ 2 / (2 * a) + -(lam - μ) ^ 2 / (2 * a⁻¹)) := by
          rw [hcoef, hexp_eq]
      _ = ((2 / Real.sqrt a) * Real.exp (s ^ 2 / (2 * a))) *
            ((Real.sqrt (2 * Real.pi * a⁻¹))⁻¹ * Real.exp (-(lam - μ) ^ 2 / (2 * a⁻¹))) := by
          rw [Real.exp_add]; ring
  simp_rw [hpt]
  rw [integral_const_mul]
  congr 1
  have htail : ∫ lam in Ioi (0 : ℝ), gaussianPDFReal μ v lam =
      (gaussianReal μ v).real (Ioi 0) := by
    rw [measureReal_def, gaussianReal_apply_eq_integral μ hv (Ioi 0),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ gaussianPDFReal_nonneg _ _ _)]
  rw [htail, TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf μ hv 0]
  have hv_coe : (v : ℝ) = a⁻¹ := rfl
  have harg : (μ - 0) / Real.sqrt (v : ℝ) = s / Real.sqrt a := by
    rw [hv_coe, Real.sqrt_inv, sub_zero, div_inv_eq_mul]
    dsimp [μ]
    have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    field_simp [ha.ne', (Real.sqrt_pos.mpr ha).ne']
    rw [hsq]
  exact congrArg (cdf (gaussianReal 0 1)) harg

/-- **Half-normal mixture representation of `halfNormalMixtureProcess`**: for `c > 0` and `ρ > 0`,
`halfNormalMixtureProcess X c ρ n ω` is the integral over `lam ∈ (0, ∞)` of
`subgaussianExpProcess X c lam n ω` against the half-normal prior density
`√(2 * c * ρ / π) * exp (-c * ρ * lam ^ 2 / 2)`. -/
theorem halfNormalMixtureProcess_eq_integral {Ω : Type*} (X : ℕ → Ω → ℝ) {c ρ : ℝ}
    (hc : 0 < c) (hρ : 0 < ρ) (n : ℕ) (ω : Ω) :
    halfNormalMixtureProcess X c ρ n ω =
      ∫ lam in Ioi (0 : ℝ),
        Real.sqrt (2 * c * ρ / Real.pi) * Real.exp (-c * ρ * lam ^ 2 / 2) *
          subgaussianExpProcess X c lam n ω := by
  set s := ∑ k ∈ Finset.range n, X k ω
  set a := c * ((n : ℝ) + ρ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hfun : ∀ lam : ℝ,
      Real.sqrt (2 * c * ρ / Real.pi) * Real.exp (-c * ρ * lam ^ 2 / 2) *
          subgaussianExpProcess X c lam n ω =
        Real.sqrt (c * ρ) *
          (Real.sqrt (2 / Real.pi) * Real.exp (lam * s - a * lam ^ 2 / 2)) := fun lam ↦ by
    rw [subgaussianExpProcess_def]
    have hrt : Real.sqrt (2 * c * ρ / Real.pi) = Real.sqrt (c * ρ) * Real.sqrt (2 / Real.pi) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; ring
    have hex : -c * ρ * lam ^ 2 / 2 + (lam * s - c * lam ^ 2 * n / 2) =
        lam * s - a * lam ^ 2 / 2 := by dsimp [a]; ring
    rw [hrt, mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add, hex, mul_assoc]
  simp_rw [hfun]
  rw [integral_const_mul, integral_Ioi_halfNormal_tilt ha s, halfNormalMixtureProcess_def]
  have hcoef : Real.sqrt (c * ρ) * (2 / Real.sqrt a) = 2 * Real.sqrt (ρ / ((n : ℝ) + ρ)) := by
    dsimp [a]
    rw [Real.sqrt_mul hc.le, Real.sqrt_mul hc.le, Real.sqrt_div hρ.le]
    field_simp [(Real.sqrt_pos.mpr hc).ne',
      (Real.sqrt_pos.mpr (by positivity : 0 < (n : ℝ) + ρ)).ne']
  have hexp_eq : Real.exp (s ^ 2 / (2 * c * ((n : ℝ) + ρ))) = Real.exp (s ^ 2 / (2 * a)) := by
    congr 1; dsimp [a]; ring
  change 2 * Real.sqrt (ρ / ((n : ℝ) + ρ)) * Real.exp (s ^ 2 / (2 * c * ((n : ℝ) + ρ))) *
      cdf (gaussianReal 0 1) (s / Real.sqrt a) =
    Real.sqrt (c * ρ) * ((2 / Real.sqrt a) * Real.exp (s ^ 2 / (2 * a)) *
      cdf (gaussianReal 0 1) (s / Real.sqrt a))
  rw [hexp_eq, ← hcoef]
  ring

/-- Extended-nonnegative (`lintegral`) half-normal mixture representation of
`halfNormalMixtureProcess`. -/
theorem halfNormalMixtureProcess_eq_lintegral {Ω : Type*} (X : ℕ → Ω → ℝ) {c ρ : ℝ}
    (hc : 0 < c) (hρ : 0 < ρ) (n : ℕ) (ω : Ω) :
    ENNReal.ofReal (halfNormalMixtureProcess X c ρ n ω) =
      ∫⁻ lam in Ioi (0 : ℝ), ENNReal.ofReal
        (Real.sqrt (2 * c * ρ / Real.pi) * Real.exp (-c * ρ * lam ^ 2 / 2) *
          subgaussianExpProcess X c lam n ω) := by
  rw [halfNormalMixtureProcess_eq_integral X hc hρ n ω]
  refine ofReal_integral_eq_lintegral_ofReal ?_ (Eventually.of_forall fun lam ↦ by
    exact mul_nonneg (by positivity) (subgaussianExpProcess_nonneg X c lam n ω))
  set s := ∑ k ∈ Finset.range n, X k ω
  set a := c * ((n : ℝ) + ρ)
  have ha : 0 < a := by dsimp [a]; positivity
  let v : ℝ≥0 := ⟨a⁻¹, inv_nonneg.mpr ha.le⟩
  let μ : ℝ := s / a
  have hpt : ∀ lam : ℝ,
      Real.sqrt (2 * c * ρ / Real.pi) * Real.exp (-c * ρ * lam ^ 2 / 2) *
          subgaussianExpProcess X c lam n ω =
        (Real.sqrt (c * ρ) * ((2 / Real.sqrt a) * Real.exp (s ^ 2 / (2 * a)))) *
          gaussianPDFReal μ v lam := fun lam ↦ by
    rw [subgaussianExpProcess_def, gaussianPDFReal]
    have hv_coe : (v : ℝ) = a⁻¹ := rfl
    rw [hv_coe]
    have hrt : Real.sqrt (2 * c * ρ / Real.pi) =
        Real.sqrt (c * ρ) * ((2 / Real.sqrt a) * (Real.sqrt (2 * Real.pi * a⁻¹))⁻¹) := by
      have hcoef : (2 / Real.sqrt a) * (Real.sqrt (2 * Real.pi * a⁻¹))⁻¹ =
          Real.sqrt (2 / Real.pi) := by
        rw [show 2 * Real.pi * a⁻¹ = (2 * Real.pi) / a by ring,
          Real.sqrt_div (by positivity), inv_div,
          show (2 / Real.sqrt a) * (Real.sqrt a / Real.sqrt (2 * Real.pi)) =
            2 / Real.sqrt (2 * Real.pi) by field_simp [ha.ne'],
          Real.sqrt_mul zero_le_two,
          show (2 : ℝ) / (Real.sqrt 2 * Real.sqrt Real.pi) =
            (Real.sqrt 2 * Real.sqrt 2) / (Real.sqrt 2 * Real.sqrt Real.pi) by
            rw [Real.mul_self_sqrt zero_le_two],
          mul_div_mul_left _ _ (Real.sqrt_pos.mpr two_pos).ne',
          ← Real.sqrt_div zero_le_two]
      rw [hcoef, ← Real.sqrt_mul (by positivity)]
      congr 1; ring
    have hex : -c * ρ * lam ^ 2 / 2 + (lam * s - c * lam ^ 2 * n / 2) =
        s ^ 2 / (2 * a) + -(lam - μ) ^ 2 / (2 * a⁻¹) := by
      dsimp [a, μ]; field_simp [ha.ne']; ring
    rw [hrt, mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add, hex, Real.exp_add]
    ring
  simp_rw [hpt]
  exact ((integrable_gaussianPDFReal μ v).const_mul _).integrableOn

/-- **Robbins–Howard half-normal mixture test supermartingale**: under a probability measure `P`,
if `(X n)` are `ℱ (n + 1)`-measurable observations satisfying the one-sided conditional
`c`-sub-Gaussian MGF bound (`c > 0`) for all `lam ≥ 0`, then for every `ρ > 0`,
`halfNormalMixtureProcess X c ρ` is an `ℱ`-test supermartingale with unit initial value. -/
theorem isTestSupermartingale_halfNormalMixtureProcess
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ)
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_int : ∀ (lam : ℝ), 0 ≤ lam → ∀ n, Integrable (fun ω ↦ Real.exp (lam * X n ω)) P)
    (hmgf : ∀ (lam : ℝ), 0 ≤ lam → ∀ n, P[fun ω ↦ Real.exp (lam * X n ω) | ℱ n] ≤ᵐ[P]
      fun _ ↦ Real.exp (c * lam ^ 2 / 2)) :
    IsTestSupermartingale (halfNormalMixtureProcess X c ρ) ℱ P := by
  let _ : MeasurableSpace Ω := mΩ
  let M := halfNormalMixtureProcess X c ρ
  have hadp : StronglyAdapted ℱ M := fun n ↦ by
    have hsum_m : Measurable[ℱ n] fun ω ↦ ∑ k ∈ Finset.range n, X k ω :=
      Finset.measurable_fun_sum _ fun k hk ↦
        ((hX_meas k).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))).measurable
    have hcdf_cont : Continuous (cdf (gaussianReal 0 1)) :=
      continuous_iff_continuousAt.mpr fun x ↦
        (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
    refine Measurable.stronglyMeasurable ?_
    dsimp [M, halfNormalMixtureProcess]
    exact ((measurable_const.mul
      (Real.continuous_exp.measurable.comp ((hsum_m.pow_const 2).div_const _))).mul
      (hcdf_cont.measurable.comp (hsum_m.div_const _)))
  have hnn : ∀ n, 0 ≤ᵐ[P] M n := fun n ↦
    Eventually.of_forall (halfNormalMixtureProcess_nonneg X c hρ n)
  let w : ℝ → ℝ := fun lam ↦ Real.sqrt (2 * c * ρ / Real.pi) * Real.exp (-c * ρ * lam ^ 2 / 2)
  have hw_nn : ∀ lam : ℝ, 0 ≤ w lam := fun lam ↦ by dsimp [w]; positivity
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hjoint_meas (n : ℕ) (s : Set Ω) (hs : MeasurableSet s) :
      Measurable (Function.uncurry fun (ω : Ω) (lam : ℝ) ↦
        ENNReal.ofReal (w lam * s.indicator (subgaussianExpProcess X c lam n) ω)) := by
    have hS : Measurable fun ω : Ω ↦ ∑ k ∈ Finset.range n, X k ω :=
      Finset.measurable_fun_sum _ fun k _ ↦ ((hX_meas k).mono (ℱ.le (k + 1))).measurable
    have hw_m : Measurable fun p : Ω × ℝ ↦ w p.2 := by dsimp [w]; fun_prop
    have hexp_m : Measurable fun p : Ω × ℝ ↦ subgaussianExpProcess X c p.2 n p.1 := by
      simp only [subgaussianExpProcess_def]
      exact Real.continuous_exp.measurable.comp
        ((measurable_snd.mul (hS.comp measurable_fst)).sub
          (((measurable_const.mul (measurable_snd.pow_const 2)).mul measurable_const).div_const 2))
    have hind_m : Measurable fun p : Ω × ℝ ↦
        s.indicator (subgaussianExpProcess X c p.2 n) p.1 := by
      have heq : (fun p : Ω × ℝ ↦ s.indicator (subgaussianExpProcess X c p.2 n) p.1) =
          (s ×ˢ Set.univ).indicator (fun p : Ω × ℝ ↦ subgaussianExpProcess X c p.2 n p.1) := by
        ext ⟨ω, lam⟩
        by_cases hω : ω ∈ s <;> simp [hω]
      rw [heq]
      exact hexp_m.indicator (hs.prod MeasurableSet.univ)
    exact (hw_m.mul hind_m).ennreal_ofReal
  have hstep_lintegral : ∀ (n : ℕ) (s : Set Ω), MeasurableSet[ℱ n] s →
      ∫⁻ ω, ENNReal.ofReal (s.indicator (M (n + 1)) ω) ∂P ≤
        ∫⁻ ω, ENNReal.ofReal (s.indicator (M n) ω) ∂P := fun n s hs ↦ by
    have hs_m : MeasurableSet s := ℱ.le n s hs
    have hlhs_pt : ∀ (k : ℕ) (ω : Ω),
        ENNReal.ofReal (s.indicator (M k) ω) =
          ∫⁻ lam, ENNReal.ofReal (w lam * s.indicator (subgaussianExpProcess X c lam k) ω) ∂ν :=
        fun k ω ↦ by
      by_cases hω : ω ∈ s
      · simp only [Set.indicator_of_mem hω]
        exact halfNormalMixtureProcess_eq_lintegral X hc hρ k ω
      · simp [hω]
    simp_rw [hlhs_pt (n + 1), hlhs_pt n]
    rw [lintegral_lintegral_swap (hjoint_meas (n + 1) s hs_m).aemeasurable,
      lintegral_lintegral_swap (hjoint_meas n s hs_m).aemeasurable]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
    have hlam_nn : 0 ≤ lam := le_of_lt hlam
    have hsm := (isTestSupermartingale_subgaussianExpProcess hX_meas (hX_int lam hlam_nn)
      (hmgf lam hlam_nn)).supermartingale
    have hset_le : ∫ ω in s, subgaussianExpProcess X c lam (n + 1) ω ∂P ≤
        ∫ ω in s, subgaussianExpProcess X c lam n ω ∂P :=
      hsm.setIntegral_le n.le_succ hs
    have hrw (k : ℕ) : (∫⁻ ω, ENNReal.ofReal
        (w lam * s.indicator (subgaussianExpProcess X c lam k) ω) ∂P) =
        ENNReal.ofReal (w lam) * ENNReal.ofReal
          (∫ ω in s, subgaussianExpProcess X c lam k ω ∂P) := by
      have hmul : ∀ ω, ENNReal.ofReal (w lam * s.indicator (subgaussianExpProcess X c lam k) ω) =
          ENNReal.ofReal (w lam) *
            ENNReal.ofReal (s.indicator (subgaussianExpProcess X c lam k) ω) := fun ω ↦
        ENNReal.ofReal_mul (hw_nn lam)
      have hmeas_ind : Measurable[mΩ] fun ω ↦
          ENNReal.ofReal (s.indicator (subgaussianExpProcess X c lam k) ω) :=
        (((hsm.stronglyAdapted k).mono (ℱ.le k)).indicator hs_m).measurable.ennreal_ofReal
      simp_rw [hmul]
      rw [lintegral_const_mul _ hmeas_ind]
      congr 1
      rw [← ofReal_integral_eq_lintegral_ofReal ((hsm.integrable k).indicator hs_m)
        (Eventually.of_forall fun ω ↦
          Set.indicator_nonneg (fun _ _ ↦ subgaussianExpProcess_nonneg X c lam k _) ω),
        integral_indicator hs_m]
    rw [hrw (n + 1), hrw n]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hset_le) (ENNReal.ofReal (w lam))
  have hint : ∀ n : ℕ, Integrable (M n) P := fun n ↦ by
    induction n with
    | zero =>
      change Integrable (halfNormalMixtureProcess X c ρ 0) P
      rw [halfNormalMixtureProcess_zero X c hρ]
      exact integrable_const 1
    | succ n ih =>
      refine ⟨(hadp (n + 1)).mono (ℱ.le (n + 1)) |>.aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (hnn (n + 1))).mpr ?_⟩
      have hstep := hstep_lintegral n Set.univ MeasurableSet.univ
      simp only [Set.indicator_univ] at hstep
      rw [← ofReal_integral_eq_lintegral_ofReal ih (hnn n)] at hstep
      exact hstep.trans_lt ENNReal.ofReal_lt_top
  refine ⟨supermartingale_of_setIntegral_succ_le hadp hint fun n s hs ↦ ?_, hnn, ?_⟩
  · have hs_m : MeasurableSet[mΩ] s := ℱ.le n s hs
    have hnn_ind (k : ℕ) : 0 ≤ᵐ[P] s.indicator (M k) :=
      Eventually.of_forall fun ω ↦
        Set.indicator_nonneg (fun _ _ ↦ halfNormalMixtureProcess_nonneg X c hρ k _) ω
    have hstep := hstep_lintegral n s hs
    rw [← ofReal_integral_eq_lintegral_ofReal ((hint (n + 1)).indicator hs_m) (hnn_ind (n + 1)),
      ← ofReal_integral_eq_lintegral_ofReal ((hint n).indicator hs_m) (hnn_ind n),
      ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae (hnn_ind n)),
      integral_indicator hs_m, integral_indicator hs_m] at hstep
    exact hstep
  · rw [halfNormalMixtureProcess_zero X c hρ]
    simp

/-- Under the hypotheses of `isTestSupermartingale_halfNormalMixtureProcess`,
`halfNormalMixtureProcess X c ρ` is an e-process. -/
theorem isEProcess_halfNormalMixtureProcess
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ)
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_int : ∀ (lam : ℝ), 0 ≤ lam → ∀ n, Integrable (fun ω ↦ Real.exp (lam * X n ω)) P)
    (hmgf : ∀ (lam : ℝ), 0 ≤ lam → ∀ n, P[fun ω ↦ Real.exp (lam * X n ω) | ℱ n] ≤ᵐ[P]
      fun _ ↦ Real.exp (c * lam ^ 2 / 2)) :
    IsEProcess (halfNormalMixtureProcess X c ρ) ℱ P :=
  (isTestSupermartingale_halfNormalMixtureProcess hc hρ hX_meas hX_int hmgf).isEProcess

/-- Howard–Ramdas–McAuliffe–Sekhon one-sided normal-mixture uniform boundary for conditionally
`c`-sub-Gaussian partial sums with precision `ρ > 0` at level `α > 0`:
`v_{c, ρ, α}(k) = √(2 * c * (k + ρ) * log (1 + √((k + ρ) / (4 * ρ)) / α))`. -/
noncomputable def normalMixtureBoundary (c ρ α : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (2 * c * ((k : ℝ) + ρ) * Real.log (1 + Real.sqrt (((k : ℝ) + ρ) / (4 * ρ)) / α))

/-- Definitional formula for `normalMixtureBoundary`. -/
lemma normalMixtureBoundary_def (c ρ α : ℝ) (k : ℕ) :
    normalMixtureBoundary c ρ α k =
      Real.sqrt (2 * c * ((k : ℝ) + ρ) *
        Real.log (1 + Real.sqrt (((k : ℝ) + ρ) / (4 * ρ)) / α)) :=
  rfl

/-- Nonnegativity of `normalMixtureBoundary`. -/
lemma normalMixtureBoundary_nonneg (c ρ α : ℝ) (k : ℕ) : 0 ≤ normalMixtureBoundary c ρ α k :=
  Real.sqrt_nonneg _

/-- Key Gaussian-tail lower bound on `2 * exp (z ^ 2 / 2) * Φ(z)` for `z ≥ 0`:
`2 * exp (z ^ 2 / 2) - 1 ≤ 2 * exp (z ^ 2 / 2) * cdf (gaussianReal 0 1) z`. -/
private lemma two_mul_exp_sub_one_le_two_mul_exp_mul_cdf {z : ℝ} (hz : 0 ≤ z) :
    2 * Real.exp (z ^ 2 / 2) - 1 ≤ 2 * Real.exp (z ^ 2 / 2) * cdf (gaussianReal 0 1) z := by
  have hQ_le := gaussianQ_le_half_mul_exp_neg_sq_div_two hz
  have hcdf_eq : cdf (gaussianReal 0 1) z = 1 - gaussianQ z := by
    linarith [gaussianQ_eq_one_sub_cdf z]
  have hprod : Real.exp (z ^ 2 / 2) * ((1 / 2 : ℝ) * Real.exp (-z ^ 2 / 2)) = 1 / 2 := by
    calc Real.exp (z ^ 2 / 2) * ((1 / 2 : ℝ) * Real.exp (-z ^ 2 / 2))
        = (1 / 2 : ℝ) * (Real.exp (z ^ 2 / 2) * Real.exp (-z ^ 2 / 2)) := by ring
      _ = 1 / 2 := by
        rw [← Real.exp_add, show z ^ 2 / 2 + -z ^ 2 / 2 = 0 by ring, Real.exp_zero, mul_one]
  have hexp_Q : Real.exp (z ^ 2 / 2) * gaussianQ z ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hQ_le (Real.exp_nonneg _)).trans_eq hprod
  rw [hcdf_eq]
  linarith

/-- **One-sided normal-mixture uniform boundary crossing**: under a probability measure `P`, if
`(X n)` are `ℱ (n + 1)`-measurable observations satisfying the one-sided conditional
`c`-sub-Gaussian MGF bound (`c > 0`) for all `lam ≥ 0`, then for every `ρ > 0` and `α > 0`,
`P.real {ω | ∃ k ≥ 1, normalMixtureBoundary c ρ α k ≤ ∑ j ∈ range k, X j ω} ≤ α`. -/
theorem measureReal_exists_pos_sum_ge_normalMixtureBoundary_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {c ρ α : ℝ} (hc : 0 < c) (hρ : 0 < ρ)
    (hα : 0 < α)
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_int : ∀ (lam : ℝ), 0 ≤ lam → ∀ n, Integrable (fun ω ↦ Real.exp (lam * X n ω)) P)
    (hmgf : ∀ (lam : ℝ), 0 ≤ lam → ∀ n, P[fun ω ↦ Real.exp (lam * X n ω) | ℱ n] ≤ᵐ[P]
      fun _ ↦ Real.exp (c * lam ^ 2 / 2)) :
    P.real {ω | ∃ k : ℕ, 1 ≤ k ∧ normalMixtureBoundary c ρ α k ≤ ∑ j ∈ Finset.range k, X j ω} ≤
      α := by
  have hsub :
      {ω | ∃ k : ℕ, 1 ≤ k ∧ normalMixtureBoundary c ρ α k ≤ ∑ j ∈ Finset.range k, X j ω} ⊆
        {ω | ∃ k : ℕ, 1 / α ≤ halfNormalMixtureProcess X c ρ k ω} := by
    rintro ω ⟨k, _, hk_sum⟩
    refine ⟨k, ?_⟩
    set S := ∑ j ∈ Finset.range k, X j ω
    have hkρ : 0 < (k : ℝ) + ρ := by positivity
    have hckρ : 0 < c * ((k : ℝ) + ρ) := mul_pos hc hkρ
    have hS_nn : 0 ≤ S := (normalMixtureBoundary_nonneg c ρ α k).trans hk_sum
    let z : ℝ := S / Real.sqrt (c * ((k : ℝ) + ρ))
    have hz_nn : 0 ≤ z := div_nonneg hS_nn (Real.sqrt_nonneg _)
    have hz_sq : z ^ 2 / 2 = S ^ 2 / (2 * c * ((k : ℝ) + ρ)) := by
      dsimp [z]
      rw [div_pow, Real.sq_sqrt hckρ.le]
      field_simp [hc.ne', hkρ.ne']
    have harg_gt : 1 < 1 + Real.sqrt (((k : ℝ) + ρ) / (4 * ρ)) / α := by
      have : 0 < Real.sqrt (((k : ℝ) + ρ) / (4 * ρ)) / α :=
        div_pos (Real.sqrt_pos.mpr (div_pos hkρ (by positivity))) hα
      linarith
    have hS_sq : 2 * c * ((k : ℝ) + ρ) *
        Real.log (1 + Real.sqrt (((k : ℝ) + ρ) / (4 * ρ)) / α) ≤ S ^ 2 := by
      have hle_sq := pow_le_pow_left₀ (normalMixtureBoundary_nonneg c ρ α k) hk_sum 2
      rwa [normalMixtureBoundary, Real.sq_sqrt
        (mul_nonneg (by positivity) (Real.log_nonneg harg_gt.le))] at hle_sq
    have hexp_ge : 1 + Real.sqrt (((k : ℝ) + ρ) / (4 * ρ)) / α ≤ Real.exp (z ^ 2 / 2) := by
      rw [hz_sq, ← Real.log_le_iff_le_exp (by linarith)]
      exact (le_div_iff₀ (by positivity : 0 < 2 * c * ((k : ℝ) + ρ))).mpr
        (by simpa [mul_comm] using hS_sq)
    have hcdf_bound := two_mul_exp_sub_one_le_two_mul_exp_mul_cdf hz_nn
    have hprod_sqrt : Real.sqrt (ρ / ((k : ℝ) + ρ)) *
        Real.sqrt (((k : ℝ) + ρ) / (4 * ρ)) = 1 / 2 := by
      rw [← Real.sqrt_mul (by positivity),
        show (ρ / ((k : ℝ) + ρ)) * (((k : ℝ) + ρ) / (4 * ρ)) = (1 / 2 : ℝ) ^ 2 by
          field_simp [hρ.ne', hkρ.ne']; ring,
        Real.sqrt_sq (by norm_num)]
    have h1 : 1 / α ≤ Real.sqrt (ρ / ((k : ℝ) + ρ)) * (2 * Real.exp (z ^ 2 / 2) - 1) := by
      have h2 : 1 + 2 * (Real.sqrt (((k : ℝ) + ρ) / (4 * ρ)) / α) ≤ 2 * Real.exp (z ^ 2 / 2) - 1 :=
        by linarith
      have hmul := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg (ρ / ((k : ℝ) + ρ)))
      have hrhs_simp : Real.sqrt (ρ / ((k : ℝ) + ρ)) *
          (1 + 2 * (Real.sqrt (((k : ℝ) + ρ) / (4 * ρ)) / α)) =
          Real.sqrt (ρ / ((k : ℝ) + ρ)) + 1 / α := by
        calc Real.sqrt (ρ / ((k : ℝ) + ρ)) *
              (1 + 2 * (Real.sqrt (((k : ℝ) + ρ) / (4 * ρ)) / α))
            = Real.sqrt (ρ / ((k : ℝ) + ρ)) +
                2 * (Real.sqrt (ρ / ((k : ℝ) + ρ)) *
                  Real.sqrt (((k : ℝ) + ρ) / (4 * ρ))) / α := by ring
          _ = Real.sqrt (ρ / ((k : ℝ) + ρ)) + 1 / α := by rw [hprod_sqrt]; ring
      linarith [Real.sqrt_nonneg (ρ / ((k : ℝ) + ρ)), hmul, hrhs_simp]
    change 1 / α ≤ 2 * Real.sqrt (ρ / ((k : ℝ) + ρ)) *
      Real.exp (S ^ 2 / (2 * c * ((k : ℝ) + ρ))) * cdf (gaussianReal 0 1) z
    rw [← hz_sq]
    exact h1.trans ((mul_le_mul_of_nonneg_left hcdf_bound (Real.sqrt_nonneg _)).trans_eq (by ring))
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    ((isEProcess_halfNormalMixtureProcess hc hρ hX_meas hX_int hmgf).measureReal_exists_one_div_le
      hα)

/-- Finite-horizon specialization of `measureReal_exists_pos_sum_ge_normalMixtureBoundary_le`: for
any `N : ℕ`, `c > 0`, `ρ > 0`, and `α > 0`,
`P.real {ω | ∃ k ∈ Icc 1 N, normalMixtureBoundary c ρ α k ≤ ∑ j ∈ range k, X j ω} ≤ α`. -/
theorem measureReal_exists_Icc_sum_ge_normalMixtureBoundary_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {c ρ α : ℝ} (hc : 0 < c) (hρ : 0 < ρ)
    (hα : 0 < α) (N : ℕ)
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_int : ∀ (lam : ℝ), 0 ≤ lam → ∀ n, Integrable (fun ω ↦ Real.exp (lam * X n ω)) P)
    (hmgf : ∀ (lam : ℝ), 0 ≤ lam → ∀ n, P[fun ω ↦ Real.exp (lam * X n ω) | ℱ n] ≤ᵐ[P]
      fun _ ↦ Real.exp (c * lam ^ 2 / 2)) :
    P.real {ω | ∃ k ∈ Finset.Icc 1 N, normalMixtureBoundary c ρ α k ≤
      ∑ j ∈ Finset.range k, X j ω} ≤ α := by
  have hsub : {ω | ∃ k ∈ Finset.Icc 1 N, normalMixtureBoundary c ρ α k ≤
        ∑ j ∈ Finset.range k, X j ω} ⊆
      {ω | ∃ k : ℕ, 1 ≤ k ∧ normalMixtureBoundary c ρ α k ≤ ∑ j ∈ Finset.range k, X j ω} := by
    rintro ω ⟨k, hk, hsum⟩
    exact ⟨k, (Finset.mem_Icc.mp hk).1, hsum⟩
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    (measureReal_exists_pos_sum_ge_normalMixtureBoundary_le hc hρ hα hX_meas hX_int hmgf)

/-- Closed-form anytime-valid one-sided normal-mixture p-value over a horizon `N : ℕ`:
takes the minimum over `1 ≤ k ≤ N` of `1` when `S_k ≤ 0` and
`min 1 (√((k + ρ) / (4 * ρ)) / (exp (S_k^2 / (2 * c * (k + ρ))) - 1))` when `S_k > 0`. -/
noncomputable def normalMixturePValue {Ω : Type*} (X : ℕ → Ω → ℝ) (c ρ : ℝ) (N : ℕ) (ω : Ω) :
    ℝ :=
  Finset.inf' (insert 0 (Finset.Icc 1 N)) (Finset.insert_nonempty 0 _) fun k ↦
    if k = 0 then 1
    else if ∑ j ∈ Finset.range k, X j ω ≤ 0 then 1
    else min 1 (Real.sqrt (((k : ℝ) + ρ) / (4 * ρ)) /
      (Real.exp ((∑ j ∈ Finset.range k, X j ω) ^ 2 / (2 * c * ((k : ℝ) + ρ))) - 1))

/-- For `c > 0` and `ρ > 0`, `normalMixturePValue X c ρ N ω ∈ (0, 1]`. -/
theorem normalMixturePValue_mem_Ioc {Ω : Type*} (X : ℕ → Ω → ℝ) {c ρ : ℝ} (hc : 0 < c)
    (hρ : 0 < ρ) (N : ℕ) (ω : Ω) :
    normalMixturePValue X c ρ N ω ∈ Ioc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [normalMixturePValue, Finset.lt_inf'_iff]
    intro k _
    split_ifs with hk0 hS
    · exact one_pos
    · exact one_pos
    · have hS_pos : 0 < ∑ j ∈ Finset.range k, X j ω := not_le.mp hS
      have hkρ : 0 < (k : ℝ) + ρ := by positivity
      have hexp_gt : 1 < Real.exp ((∑ j ∈ Finset.range k, X j ω) ^ 2 / (2 * c * ((k : ℝ) + ρ))) :=
        Real.one_lt_exp_iff.mpr (div_pos (sq_pos_of_pos hS_pos) (by positivity))
      exact lt_min one_pos (div_pos (Real.sqrt_pos.mpr (div_pos hkρ (by positivity)))
        (sub_pos.mpr hexp_gt))
  · rw [normalMixturePValue]
    exact (Finset.inf'_le _ (Finset.mem_insert_self 0 _)).trans_eq (by simp)

/-- **Super-uniformity of `normalMixturePValue`**: for any `c > 0`, `ρ > 0`, `N : ℕ`, and
`α ∈ (0, 1]`, under one-sided conditional `c`-sub-Gaussian increments,
`P.real {ω | normalMixturePValue X c ρ N ω ≤ α} ≤ α`. -/
theorem measureReal_normalMixturePValue_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {c ρ α : ℝ} (hc : 0 < c) (hρ : 0 < ρ)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (N : ℕ)
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_int : ∀ (lam : ℝ), 0 ≤ lam → ∀ n, Integrable (fun ω ↦ Real.exp (lam * X n ω)) P)
    (hmgf : ∀ (lam : ℝ), 0 ≤ lam → ∀ n, P[fun ω ↦ Real.exp (lam * X n ω) | ℱ n] ≤ᵐ[P]
      fun _ ↦ Real.exp (c * lam ^ 2 / 2)) :
    P.real {ω | normalMixturePValue X c ρ N ω ≤ α} ≤ α := by
  rcases hα1.eq_or_lt with rfl | hα_lt1
  · exact (measureReal_mono (Set.subset_univ _) (measure_ne_top P _)).trans_eq probReal_univ
  have hsub : {ω | normalMixturePValue X c ρ N ω ≤ α} ⊆
      {ω | ∃ k ∈ Finset.Icc 1 N, normalMixtureBoundary c ρ α k ≤ ∑ j ∈ Finset.range k, X j ω} := by
    intro ω hω
    rw [mem_ofPred_eq, normalMixturePValue, Finset.inf'_le_iff] at hω
    obtain ⟨k, hk_mem, hk_le⟩ := hω
    rcases Finset.mem_insert.mp hk_mem with rfl | hk_icc
    · simp only [↓reduceIte] at hk_le; linarith
    have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk_icc).1; omega
    simp only [hk0, ↓reduceIte] at hk_le
    split_ifs at hk_le with hS_nonpos
    · linarith
    have hS_pos : 0 < ∑ j ∈ Finset.range k, X j ω := not_le.mp hS_nonpos
    have hkρ : 0 < (k : ℝ) + ρ := by positivity
    have hexp_gt : 1 < Real.exp ((∑ j ∈ Finset.range k, X j ω) ^ 2 / (2 * c * ((k : ℝ) + ρ))) :=
      Real.one_lt_exp_iff.mpr (div_pos (sq_pos_of_pos hS_pos) (by positivity))
    have hratio_le : Real.sqrt (((k : ℝ) + ρ) / (4 * ρ)) /
        (Real.exp ((∑ j ∈ Finset.range k, X j ω) ^ 2 / (2 * c * ((k : ℝ) + ρ))) - 1) ≤ α :=
      (min_le_iff.mp hk_le).resolve_left hα_lt1.not_ge
    have hexp_ge : 1 + Real.sqrt (((k : ℝ) + ρ) / (4 * ρ)) / α ≤
        Real.exp ((∑ j ∈ Finset.range k, X j ω) ^ 2 / (2 * c * ((k : ℝ) + ρ))) := by
      have h1 := (div_le_iff₀ (sub_pos.mpr hexp_gt)).mp hratio_le
      have h2 : Real.sqrt (((k : ℝ) + ρ) / (4 * ρ)) / α ≤
          Real.exp ((∑ j ∈ Finset.range k, X j ω) ^ 2 / (2 * c * ((k : ℝ) + ρ))) - 1 :=
        (div_le_iff₀ hα0).mpr (by linarith)
      linarith
    have hlog_le : Real.log (1 + Real.sqrt (((k : ℝ) + ρ) / (4 * ρ)) / α) ≤
        (∑ j ∈ Finset.range k, X j ω) ^ 2 / (2 * c * ((k : ℝ) + ρ)) := by
      have hpos_arg : 0 < 1 + Real.sqrt (((k : ℝ) + ρ) / (4 * ρ)) / α := by positivity
      exact (Real.log_le_log hpos_arg hexp_ge).trans_eq (Real.log_exp _)
    have hsq_ge : normalMixtureBoundary c ρ α k ^ 2 ≤ (∑ j ∈ Finset.range k, X j ω) ^ 2 := by
      rw [normalMixtureBoundary, Real.sq_sqrt]
      · exact (le_div_iff₀ (by positivity : 0 < 2 * c * ((k : ℝ) + ρ))).mp hlog_le |>.trans_eq'
          (by ring)
      · exact mul_nonneg (by positivity)
          (Real.log_nonneg (by
            have : 0 ≤ Real.sqrt (((k : ℝ) + ρ) / (4 * ρ)) / α := by positivity
            linarith))
    exact ⟨k, hk_icc, le_of_sq_le_sq hsq_ge hS_pos.le⟩
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    (measureReal_exists_Icc_sum_ge_normalMixtureBoundary_le hc hρ hα0 N hX_meas hX_int hmgf)

end HalfNormalMixture

/-! ### Part 3: Nontrivial witnesses on `Bool` -/

section NonVacuity

private lemma cosh_le_exp_sq_div_two (x : ℝ) :
    (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := by
  have hnn : ∀ u ≥ (0 : ℝ), (Real.exp u + Real.exp (-u)) / 2 ≤ Real.exp (u ^ 2 / 2) := by
    intro u hu
    let α_fn : ℝ → ℝ := fun t ↦ (2 * t - 1) * Real.exp (2 * t) + 1
    have hα_d : ∀ t : ℝ, HasDerivAt α_fn (4 * t * Real.exp (2 * t)) t := fun t ↦ by
      have d1 : HasDerivAt (fun v : ℝ ↦ 2 * v - 1) 2 t :=
        ((hasDerivAt_id t).const_mul 2).sub_const 1 |>.congr_deriv (by ring)
      have d2 : HasDerivAt (fun v : ℝ ↦ Real.exp (2 * v)) (2 * Real.exp (2 * t)) t :=
        ((Real.hasDerivAt_exp (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)).congr_deriv (by ring)
      exact ((d1.mul d2).add_const 1).congr_deriv (by ring)
    have hα_mono : MonotoneOn α_fn (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ ↦ (hα_d t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hα_d t).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          have ht0 : 0 ≤ t := interior_subset ht
          rw [(hα_d t).deriv]; positivity
    have hα_nonneg : ∀ t ≥ (0 : ℝ), 0 ≤ α_fn t := fun t ht ↦ by
      have h0 : α_fn 0 = 0 := by simp [α_fn]
      exact h0 ▸ hα_mono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
    let ψ : ℝ → ℝ := fun t ↦ t * (Real.exp (2 * t) + 1) - (Real.exp (2 * t) - 1)
    have hψ_d : ∀ t : ℝ, HasDerivAt ψ (α_fn t) t := fun t ↦ by
      have d2 : HasDerivAt (fun v : ℝ ↦ Real.exp (2 * v)) (2 * Real.exp (2 * t)) t :=
        ((Real.hasDerivAt_exp (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)).congr_deriv (by ring)
      exact (((hasDerivAt_id t).mul (d2.add_const 1)).sub (d2.sub_const 1)).congr_deriv
        (by dsimp [α_fn]; ring)
    have hψ_mono : MonotoneOn ψ (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ ↦ (hψ_d t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hψ_d t).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          rw [(hψ_d t).deriv]; exact hα_nonneg t (interior_subset ht)
    have hψ_nonneg : ∀ t ≥ (0 : ℝ), 0 ≤ ψ t := fun t ht ↦ by
      have h0 : ψ 0 = 0 := by simp [ψ]
      exact h0 ▸ hψ_mono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
    let F : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - Real.log ((Real.exp t + Real.exp (-t)) / 2)
    have hF_d : ∀ t : ℝ, HasDerivAt F
        ((Real.exp (-t) * ψ t) / (Real.exp t + Real.exp (-t))) t := fun t ↦ by
      have hpos : 0 < (Real.exp t + Real.exp (-t)) / 2 := by positivity
      have dc : HasDerivAt (fun v : ℝ ↦ (Real.exp v + Real.exp (-v)) / 2)
          ((Real.exp t - Real.exp (-t)) / 2) t :=
        (((Real.hasDerivAt_exp t).add
          ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg)).div_const 2).congr_deriv
          (by ring)
      refine (((hasDerivAt_pow 2 t).div_const 2).sub (dc.log hpos.ne')).congr_deriv ?_
      have he2 : Real.exp (-t) * Real.exp (2 * t) = Real.exp t := by
        rw [← Real.exp_add]; congr 1; ring
      dsimp [ψ]
      have hden : Real.exp t + Real.exp (-t) ≠ 0 := by positivity
      field_simp [hden]
      linear_combination (t - 1) * he2.symm
    have hF_mono : MonotoneOn F (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ ↦ (hF_d t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hF_d t).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          have ht0 : 0 ≤ t := interior_subset ht
          rw [(hF_d t).deriv]
          exact div_nonneg (mul_nonneg (Real.exp_nonneg _) (hψ_nonneg t ht0)) (by positivity)
    have hF0 : F 0 = 0 := by simp [F]
    have hFu : 0 ≤ F u := hF0 ▸ hF_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hu hu
    have hlog_le : Real.log ((Real.exp u + Real.exp (-u)) / 2) ≤ u ^ 2 / 2 := by
      dsimp [F] at hFu; linarith
    exact (Real.log_le_iff_le_exp (by positivity)).mp hlog_le
  rcases le_total 0 x with hx | hx
  · exact hnn x hx
  · have h := hnn (-x) (neg_nonneg.mpr hx)
    simpa [neg_neg, neg_sq, add_comm] using h

/-- Domain-authentic non-vacuity witness on `Bool` under the fair Bernoulli measure:
a non-constant centered Rademacher sequence satisfies the hypotheses of both
`isTestSupermartingale_halfNormalMixtureProcess` and
`measureReal_exists_pos_sum_ge_howardLILBoundary_le`, with strictly non-constant mixture wealth
at time `1`. -/
theorem exists_nontrivial_subgaussian_mixture_witness :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool)) (X : ℕ → Bool → ℝ),
      X 0 true ≠ X 0 false ∧
      IsTestSupermartingale (halfNormalMixtureProcess X 1 1) ℱ P ∧
      halfNormalMixtureProcess X 1 1 1 true ≠ halfNormalMixtureProcess X 1 1 1 false ∧
      P.real {ω | ∃ k : ℕ, 1 ≤ k ∧ howardLILBoundary 1 (1 / 2) k ≤
        ∑ j ∈ Finset.range k, X j ω} ≤ 1 / 2 := by
  let P : Measure Bool := bernoulliMeasure true false ⟨2⁻¹, by constructor <;> norm_num⟩
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    ⟨fun n ↦ if n = 0 then ⊥ else ⊤,
      fun i j hij ↦ by
        dsimp only
        by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]
        omega,
      fun _ ↦ le_top⟩
  let X : ℕ → Bool → ℝ := fun n ω ↦ if n = 0 then (if ω then 1 else -1) else 0
  have hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n) := fun n ↦ by
    have htop : ℱ (n + 1) = (⊤ : MeasurableSpace Bool) := by simp [ℱ]
    exact Measurable.stronglyMeasurable (mα := ℱ (n + 1)) fun s _ ↦ by
      rw [htop]; trivial
  have hX_int : ∀ (lam : ℝ), 0 ≤ lam → ∀ n, Integrable (fun ω ↦ Real.exp (lam * X n ω)) P :=
    fun _ _ _ ↦ Integrable.of_finite
  have hmgf : ∀ (lam : ℝ), 0 ≤ lam → ∀ n, P[fun ω ↦ Real.exp (lam * X n ω) | ℱ n] ≤ᵐ[P]
      fun _ ↦ Real.exp (1 * lam ^ 2 / 2) := fun lam _ n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · have hbot : ℱ 0 = ⊥ := rfl
      rw [hbot, condExp_bot]
      refine Eventually.of_forall fun _ ↦ ?_
      have hint_val : ∫ x : Bool, Real.exp (lam * X 0 x) ∂P =
          (Real.exp lam + Real.exp (-lam)) / 2 := by
        simp only [P, integral_bernoulliMeasure, X, ↓reduceIte, Bool.false_eq_true, mul_one,
          mul_neg, smul_eq_mul]
        norm_num
        ring
      rw [hint_val, one_mul]
      exact cosh_le_exp_sq_div_two lam
    · have hzero : (fun ω : Bool ↦ Real.exp (lam * X n ω)) = fun _ ↦ 1 := by
        ext ω; simp [X, hn]
      rw [hzero, condExp_const (ℱ.le n) 1]
      exact Eventually.of_forall fun _ ↦ Real.one_le_exp (by positivity)
  refine ⟨P, inferInstance, ℱ, X, by norm_num [X],
    isTestSupermartingale_halfNormalMixtureProcess one_pos one_pos hX_meas hX_int hmgf, ?_,
    measureReal_exists_pos_sum_ge_howardLILBoundary_le one_pos (by norm_num) (by norm_num)
      hX_meas hX_int hmgf⟩
  intro heq
  have heq' : 2 * Real.sqrt (1 / ((1 : ℝ) + 1)) *
      Real.exp (1 ^ 2 / (2 * 1 * ((1 : ℝ) + 1))) *
      cdf (gaussianReal 0 1) (1 / Real.sqrt (1 * ((1 : ℝ) + 1))) =
      2 * Real.sqrt (1 / ((1 : ℝ) + 1)) *
      Real.exp ((-1 : ℝ) ^ 2 / (2 * 1 * ((1 : ℝ) + 1))) *
      cdf (gaussianReal 0 1) ((-1 : ℝ) / Real.sqrt (1 * ((1 : ℝ) + 1))) := by
    simpa [halfNormalMixtureProcess, X] using heq
  rw [neg_sq] at heq'
  have hexp_pos : 0 < 2 * Real.sqrt (1 / ((1 : ℝ) + 1)) *
      Real.exp (1 ^ 2 / (2 * 1 * ((1 : ℝ) + 1))) := by positivity
  have hcdf_eq := mul_left_cancel₀ hexp_pos.ne' heq'
  have hlt := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
    (show (-1 : ℝ) / Real.sqrt (1 * ((1 : ℝ) + 1)) < 1 / Real.sqrt (1 * ((1 : ℝ) + 1)) from
      div_lt_div_of_pos_right (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))
  exact hlt.ne' hcdf_eq

end NonVacuity

end ProbabilityTheory


