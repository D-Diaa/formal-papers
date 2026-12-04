module

public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Self-Normalized Sub-Gaussian Concentration via Geometric Peeling

This module develops geometric peeling (stitching) concentration inequalities for self-normalized
sub-Gaussian random sums `(S, N)` on general measure spaces, generalizing the peeling method of
Garivier–Moulines, Howard–Ramdas–McAuliffe–Sekhon, and Madhushani–Leonard:

1. **Geometric-peeling constants & slice quadratic lower bound**: `ProbabilityTheory.peelingNu`
   (`ν(ζ) = 1 / log ζ`), `ProbabilityTheory.peelingKappa`
   (`κ(σ, ζ) = 1 / (σ ^ 2 * (ζ ^ (1 / 4) + ζ ^ (-1 / 4)) ^ 2)`), and the slice-optimal tilt
   `ProbabilityTheory.peelingSliceLambda`, together with the sharp quadratic lower bound
   `ProbabilityTheory.peelingSliceLambda_quadratic_ge` on `[ζ ^ l, ζ ^ (l + 1)]`.
2. **Self-normalized random-sum sub-Gaussian MGF predicate**:
   `ProbabilityTheory.HasSubgaussianRandomSumMGF`, asserting that `S` and `N` are a.e. strongly
   measurable and `∫ exp (λ (S - μ N) - λ ^ 2 σ ^ 2 N / 2) dP ≤ 1` for every `λ : ℝ`, together
   with finite-measure consequences, negation symmetry, a direct bridge from mutually independent
   sub-Gaussian random variables
   (`ProbabilityTheory.HasSubgaussianRandomSumMGF.of_iIndepFun_weighted` and
   `ProbabilityTheory.HasSubgaussianRandomSumMGF.of_iIndepFun_indicator`) respecting Mathlib's
   variance-proxy convention `Real.toNNReal (σ ^ 2)`, and non-vacuity / non-tautology witnesses on
   nontrivial spaces.
3. **Single-slice, multi-slice, and logarithmic peeling concentration bounds**:
   slice Chernoff bounds on `ζ ^ l ≤ N ω ≤ ζ ^ (l + 1)`, multi-slice union bounds over `D`
   geometric slices `1 ≤ N ω ≤ ζ ^ D`, exact `D`-slice logarithmic peeling bounds with factor
   `peelingNu ζ * Real.log M`, and unconditional `1 ≤ N ω ≤ M` peeling bounds (valid for all
   `1 ≤ M` via `D = ⌈log M / log ζ⌉`).

## Main declarations

* `ProbabilityTheory.peelingNu`, `ProbabilityTheory.peelingKappa`,
  `ProbabilityTheory.peelingSliceLambda`, `ProbabilityTheory.peelingSliceLambda_quadratic_ge`
* `ProbabilityTheory.HasSubgaussianRandomSumMGF`,
  `ProbabilityTheory.HasSubgaussianRandomSumMGF.isFiniteMeasure`,
  `ProbabilityTheory.HasSubgaussianRandomSumMGF.measureReal_univ_le_one`,
  `ProbabilityTheory.HasSubgaussianRandomSumMGF.neg`,
  `ProbabilityTheory.hasSubgaussianRandomSumMGF_neg_iff`,
  `ProbabilityTheory.HasSubgaussianRandomSumMGF.of_iIndepFun_weighted`,
  `ProbabilityTheory.HasSubgaussianRandomSumMGF.of_iIndepFun_indicator`,
  `ProbabilityTheory.exists_nontrivial_hasSubgaussianRandomSumMGF`,
  `ProbabilityTheory.exists_nontrivial_not_hasSubgaussianRandomSumMGF`
* `ProbabilityTheory.HasSubgaussianRandomSumMGF.measureReal_div_sub_ge_sqrt_slice_le`,
  `ProbabilityTheory.HasSubgaussianRandomSumMGF.measureReal_div_sub_gt_sqrt_slice_le`,
  `ProbabilityTheory.HasSubgaussianRandomSumMGF.measureReal_div_sub_le_neg_sqrt_slice_le`,
  `ProbabilityTheory.HasSubgaussianRandomSumMGF.measureReal_div_sub_lt_neg_sqrt_slice_le`
* `ProbabilityTheory.HasSubgaussianRandomSumMGF.measureReal_div_sub_ge_sqrt_le_mul_exp`,
  `ProbabilityTheory.HasSubgaussianRandomSumMGF.measureReal_div_sub_gt_sqrt_le_mul_exp`,
  `ProbabilityTheory.HasSubgaussianRandomSumMGF.measureReal_div_sub_lt_neg_sqrt_le_mul_exp`,
  `ProbabilityTheory.HasSubgaussianRandomSumMGF.measureReal_abs_div_sub_gt_sqrt_le_mul_exp`
* `ProbabilityTheory.HasSubgaussianRandomSumMGF.measureReal_div_sub_ge_sqrt_le_peelingNu`,
  `ProbabilityTheory.HasSubgaussianRandomSumMGF.measureReal_div_sub_gt_sqrt_le_peelingNu`,
  `ProbabilityTheory.HasSubgaussianRandomSumMGF.measureReal_abs_div_sub_gt_sqrt_le_peelingNu`,
  `ProbabilityTheory.HasSubgaussianRandomSumMGF.measureReal_div_sub_ge_sqrt_le_peelingNu_add_one`,
  `ProbabilityTheory.HasSubgaussianRandomSumMGF.measureReal_div_sub_gt_sqrt_le_peelingNu_add_one`,
  `HasSubgaussianRandomSumMGF.measureReal_abs_div_sub_gt_sqrt_le_peelingNu_add_one`
  (in namespace `ProbabilityTheory`)
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace ProbabilityTheory

/-! ### 1. Geometric-peeling constants and quadratic slice lower bound -/

section PeelingConstants

/-- The logarithmic slice-density constant `ν(ζ) = 1 / log ζ` for geometric peeling with ratio
`ζ > 1`. -/
noncomputable def peelingNu (ζ : ℝ) : ℝ := 1 / Real.log ζ

/-- Definitional unfolding of `peelingNu`. -/
lemma peelingNu_def (ζ : ℝ) : peelingNu ζ = 1 / Real.log ζ := rfl

/-- Positivity of `peelingNu ζ` for every peeling ratio `ζ > 1`. -/
lemma peelingNu_pos {ζ : ℝ} (hζ : 1 < ζ) : 0 < peelingNu ζ :=
  one_div_pos.mpr (Real.log_pos hζ)

/-- The geometric-peeling exponent constant
`κ(σ, ζ) = 1 / (σ ^ 2 * (ζ ^ (1 / 4) + ζ ^ (-1 / 4)) ^ 2)`. -/
noncomputable def peelingKappa (σ ζ : ℝ) : ℝ :=
  1 / (σ ^ 2 * (ζ ^ (1 / 4 : ℝ) + ζ ^ (-(1 / 4 : ℝ))) ^ 2)

/-- Definitional unfolding of `peelingKappa`. -/
lemma peelingKappa_def (σ ζ : ℝ) :
    peelingKappa σ ζ = 1 / (σ ^ 2 * (ζ ^ (1 / 4 : ℝ) + ζ ^ (-(1 / 4 : ℝ))) ^ 2) := rfl

/-- Value of `peelingKappa` at `ζ = 1`: `peelingKappa σ 1 = 1 / (4 * σ ^ 2)`. -/
@[simp, grind =]
lemma peelingKappa_one (σ : ℝ) : peelingKappa σ 1 = 1 / (4 * σ ^ 2) := by
  simp only [peelingKappa, Real.one_rpow]
  ring

/-- Nonnegativity of `peelingKappa σ ζ` for all real `σ` and `ζ`. -/
lemma peelingKappa_nonneg (σ ζ : ℝ) : 0 ≤ peelingKappa σ ζ := by
  rw [peelingKappa_def]
  positivity

/-- Strict positivity of `peelingKappa σ ζ` whenever `0 < σ` and `0 < ζ`. -/
lemma peelingKappa_pos {σ ζ : ℝ} (hσ : 0 < σ) (hζ : 0 < ζ) : 0 < peelingKappa σ ζ := by
  rw [peelingKappa_def]
  have h1 : 0 < ζ ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hζ _
  have h2 : 0 < ζ ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hζ _
  positivity

/-- For every `ζ > 1`, `2 < ζ ^ (1 / 4) + ζ ^ (-1 / 4)`. -/
theorem two_lt_rpow_quarter_add_neg_quarter {ζ : ℝ} (hζ : 1 < ζ) :
    2 < ζ ^ (1 / 4 : ℝ) + ζ ^ (-(1 / 4 : ℝ)) := by
  have hζ0 : 0 < ζ := zero_lt_one.trans hζ
  set u : ℝ := ζ ^ (1 / 4 : ℝ)
  have hu_gt : 1 < u := Real.one_lt_rpow hζ (by norm_num)
  have hu_pos : 0 < u := zero_lt_one.trans hu_gt
  have hinv : ζ ^ (-(1 / 4 : ℝ)) = u⁻¹ := by
    dsimp [u]
    exact Real.rpow_neg hζ0.le (1 / 4 : ℝ)
  rw [hinv]
  have hsq : 0 < (u - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hu_gt)
  have hmul : 2 * u < (u + u⁻¹) * u := by
    rw [add_mul, inv_mul_cancel₀ hu_pos.ne']
    nlinarith
  exact lt_of_mul_lt_mul_right hmul hu_pos.le

/-- Strict upper bound `peelingKappa σ ζ < 1 / (4 * σ ^ 2)` for `0 < σ` and `1 < ζ`. -/
theorem peelingKappa_lt_one_div_four_sq {σ ζ : ℝ} (hσ : 0 < σ) (hζ : 1 < ζ) :
    peelingKappa σ ζ < 1 / (4 * σ ^ 2) := by
  rw [peelingKappa_def]
  have hsum : 2 < ζ ^ (1 / 4 : ℝ) + ζ ^ (-(1 / 4 : ℝ)) :=
    two_lt_rpow_quarter_add_neg_quarter hζ
  have hsq : 4 < (ζ ^ (1 / 4 : ℝ) + ζ ^ (-(1 / 4 : ℝ))) ^ 2 := by nlinarith
  have hden : 4 * σ ^ 2 < σ ^ 2 * (ζ ^ (1 / 4 : ℝ) + ζ ^ (-(1 / 4 : ℝ))) ^ 2 := by
    have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
    nlinarith
  exact one_div_lt_one_div_of_lt (by positivity) hden

/-- The slice-optimal exponential tilt parameter for geometric slice `l : ℕ`:
`λ_l = 2 * √ϑ / (σ ^ 2 * (ζ ^ (1 / 4) + ζ ^ (-1 / 4)) * ζ ^ (l / 2 + 1 / 4))`. -/
noncomputable def peelingSliceLambda (σ ζ ϑ : ℝ) (l : ℕ) : ℝ :=
  2 * Real.sqrt ϑ /
    (σ ^ 2 * (ζ ^ (1 / 4 : ℝ) + ζ ^ (-(1 / 4 : ℝ))) * ζ ^ ((l : ℝ) / 2 + 1 / 4))

/-- Definitional unfolding of `peelingSliceLambda`. -/
lemma peelingSliceLambda_def (σ ζ ϑ : ℝ) (l : ℕ) :
    peelingSliceLambda σ ζ ϑ l =
      2 * Real.sqrt ϑ /
        (σ ^ 2 * (ζ ^ (1 / 4 : ℝ) + ζ ^ (-(1 / 4 : ℝ))) * ζ ^ ((l : ℝ) / 2 + 1 / 4)) := rfl

/-- Nonnegativity of `peelingSliceLambda σ ζ ϑ l` whenever `0 < ζ`. -/
lemma peelingSliceLambda_nonneg (σ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) (ϑ : ℝ) (l : ℕ) :
    0 ≤ peelingSliceLambda σ ζ ϑ l := by
  rw [peelingSliceLambda_def]
  have h1 : 0 < ζ ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hζ _
  have h2 : 0 < ζ ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hζ _
  have h3 : 0 < ζ ^ ((l : ℝ) / 2 + 1 / 4) := Real.rpow_pos_of_pos hζ _
  positivity

/-- **Quadratic slice lower bound**: for `0 < σ`, `1 < ζ`, `0 ≤ ϑ`, `l : ℕ`, and any `N` in the
`l`-th geometric slice `ζ ^ l ≤ N ≤ ζ ^ (l + 1)`, the slice tilt `λ = peelingSliceLambda σ ζ ϑ l`
satisfies `2 * peelingKappa σ ζ * ϑ ≤ λ * √(ϑ * N) - (1 / 2) * λ ^ 2 * σ ^ 2 * N`. -/
theorem peelingSliceLambda_quadratic_ge {σ ζ ϑ N : ℝ} {l : ℕ}
    (hσ : 0 < σ) (hζ : 1 < ζ) (hϑ : 0 ≤ ϑ)
    (hN_lo : ζ ^ (l : ℝ) ≤ N) (hN_hi : N ≤ ζ ^ ((l + 1 : ℕ) : ℝ)) :
    2 * peelingKappa σ ζ * ϑ ≤
      peelingSliceLambda σ ζ ϑ l * Real.sqrt (ϑ * N) -
        (1 / 2) * (peelingSliceLambda σ ζ ϑ l) ^ 2 * σ ^ 2 * N := by
  have hζ0 : 0 < ζ := zero_lt_one.trans hζ
  set a : ℝ := ζ ^ (1 / 4 : ℝ)
  set b : ℝ := ζ ^ (-(1 / 4 : ℝ))
  set m : ℝ := ζ ^ ((l : ℝ) / 2 + 1 / 4)
  set r : ℝ := Real.sqrt N / m
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hζ0 _
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hζ0 _
  have hm_pos : 0 < m := Real.rpow_pos_of_pos hζ0 _
  have hab_pos : 0 < a + b := add_pos ha_pos hb_pos
  have hab_prod : a * b = 1 := by
    dsimp [a, b]
    rw [← Real.rpow_add hζ0, show (1 / 4 : ℝ) + -(1 / 4 : ℝ) = 0 by ring, Real.rpow_zero]
  have hN_pos : 0 < N := lt_of_lt_of_le (Real.rpow_pos_of_pos hζ0 _) hN_lo
  have hN_nonneg : 0 ≤ N := hN_pos.le
  have hm_sq : m ^ 2 = ζ ^ ((l : ℝ) + 1 / 2) := by
    dsimp [m]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hζ0.le]
    congr 1; push_cast; ring
  have hr_sq : r ^ 2 = N / m ^ 2 := by
    dsimp [r]
    rw [div_pow, Real.sq_sqrt hN_nonneg]
  have hb_le_r : b ≤ r := by
    have hsq_le : b ^ 2 ≤ r ^ 2 := by
      rw [hr_sq, le_div_iff₀ (sq_pos_of_pos hm_pos), hm_sq]
      dsimp [b]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hζ0.le, ← Real.rpow_add hζ0]
      have hexp : -(1 / 4 : ℝ) * (2 : ℕ) + ((l : ℝ) + 1 / 2) = (l : ℝ) := by push_cast; ring
      rwa [hexp]
    exact le_of_sq_le_sq hsq_le (div_nonneg (Real.sqrt_nonneg _) hm_pos.le)
  have hr_le_a : r ≤ a := by
    have hsq_le : r ^ 2 ≤ a ^ 2 := by
      rw [hr_sq, div_le_iff₀ (sq_pos_of_pos hm_pos), hm_sq]
      dsimp [a]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hζ0.le, ← Real.rpow_add hζ0]
      have hexp : (1 / 4 : ℝ) * (2 : ℕ) + ((l : ℝ) + 1 / 2) = ((l + 1 : ℕ) : ℝ) := by
        push_cast; ring
      rwa [hexp]
    exact le_of_sq_le_sq hsq_le ha_pos.le
  -- Factor `r * (a + b) - r ^ 2 - 1 = (a - r) * (r - b) ≥ 0` using `a * b = 1`.
  have hquad_r : 1 ≤ (a + b) * r - r ^ 2 := by
    have hfact : (a + b) * r - r ^ 2 - 1 = (a - r) * (r - b) := by
      nlinarith [hab_prod]
    have hnonneg : 0 ≤ (a - r) * (r - b) :=
      mul_nonneg (sub_nonneg.mpr hr_le_a) (sub_nonneg.mpr hb_le_r)
    linarith
  have h_eval :
      peelingSliceLambda σ ζ ϑ l * Real.sqrt (ϑ * N) -
        (1 / 2) * (peelingSliceLambda σ ζ ϑ l) ^ 2 * σ ^ 2 * N =
      2 * peelingKappa σ ζ * ϑ * ((a + b) * r - r ^ 2) := by
    rw [peelingSliceLambda_def, peelingKappa_def, Real.sqrt_mul hϑ N]
    have hσ_ne : σ ≠ 0 := hσ.ne'
    have hab_ne : a + b ≠ 0 := hab_pos.ne'
    have hm_ne : m ≠ 0 := hm_pos.ne'
    have hsq_ϑ : Real.sqrt ϑ ^ 2 = ϑ := Real.sq_sqrt hϑ
    have hsq_N : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN_nonneg
    change
      (2 * Real.sqrt ϑ / (σ ^ 2 * (a + b) * m)) * (Real.sqrt ϑ * Real.sqrt N) -
        1 / 2 * (2 * Real.sqrt ϑ / (σ ^ 2 * (a + b) * m)) ^ 2 * σ ^ 2 * N =
      2 * (1 / (σ ^ 2 * (a + b) ^ 2)) * ϑ * ((a + b) * (Real.sqrt N / m) - (Real.sqrt N / m) ^ 2)
    field_simp [hσ_ne, hab_ne, hm_ne]
    rw [hsq_ϑ]
    linear_combination ϑ * hsq_N
  rw [h_eval]
  have hcoef : 0 ≤ 2 * peelingKappa σ ζ * ϑ :=
    mul_nonneg (mul_nonneg zero_le_two (peelingKappa_nonneg σ ζ)) hϑ
  nlinarith

end PeelingConstants

/-! ### 2. Self-normalized random-sum sub-Gaussian MGF predicate -/

section RandomSumMGF

/-- A pair `(S, N)` of real random variables satisfies the self-normalized sub-Gaussian
moment-generating bound with mean `μ` and variance proxy parameter `σ` under a measure `P` if `S`
and `N` are `AEStronglyMeasurable` with respect to `P`, and for every `lam : ℝ`, the exponential
tilted functional `exp (lam * (S ω - μ * N ω) - lam ^ 2 * σ ^ 2 * N ω / 2)` is `P`-integrable
with integral at most `1`.

Note that `σ` is the standard-deviation scale parameter (matching the variance proxy `σ ^ 2` in
Mathlib's `ProbabilityTheory.HasSubgaussianMGF`). -/
structure HasSubgaussianRandomSumMGF {Ω : Type*} [MeasurableSpace Ω]
    (μ σ : ℝ) (S N : Ω → ℝ) (P : Measure Ω) : Prop where
  /-- The random sum `S` is a.e. strongly measurable under `P`. -/
  aestronglyMeasurable_sum : AEStronglyMeasurable S P
  /-- The random sample count / weight `N` is a.e. strongly measurable under `P`. -/
  aestronglyMeasurable_count : AEStronglyMeasurable N P
  /-- Exponential integrability of the self-normalized martingale tilt for every `lam : ℝ`. -/
  integrable_exp :
    ∀ lam : ℝ,
      Integrable (fun ω ↦ Real.exp (lam * (S ω - μ * N ω) - lam ^ 2 * σ ^ 2 * N ω / 2)) P
  /-- Uniform upper bound `≤ 1` on the integral of the self-normalized tilt for every `lam : ℝ`. -/
  integral_exp_le_one :
    ∀ lam : ℝ,
      (∫ ω, Real.exp (lam * (S ω - μ * N ω) - lam ^ 2 * σ ^ 2 * N ω / 2) ∂P) ≤ 1

/-- Unfolding characterization of `HasSubgaussianRandomSumMGF`. -/
@[simp, grind =]
theorem hasSubgaussianRandomSumMGF_iff {Ω : Type*} [MeasurableSpace Ω]
    {μ σ : ℝ} {S N : Ω → ℝ} {P : Measure Ω} :
    HasSubgaussianRandomSumMGF μ σ S N P ↔
      AEStronglyMeasurable S P ∧ AEStronglyMeasurable N P ∧
      (∀ lam : ℝ,
        Integrable (fun ω ↦ Real.exp (lam * (S ω - μ * N ω) - lam ^ 2 * σ ^ 2 * N ω / 2)) P) ∧
      (∀ lam : ℝ,
        (∫ ω, Real.exp (lam * (S ω - μ * N ω) - lam ^ 2 * σ ^ 2 * N ω / 2) ∂P) ≤ 1) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

section BasicAPI

variable {Ω : Type*} [MeasurableSpace Ω] {μ σ : ℝ} {S N : Ω → ℝ} {P : Measure Ω}

/-- Any measure supporting a `HasSubgaussianRandomSumMGF` pair is a finite measure. -/
theorem HasSubgaussianRandomSumMGF.isFiniteMeasure
    (h : HasSubgaussianRandomSumMGF μ σ S N P) : IsFiniteMeasure P := by
  have h0 : Integrable (fun _ : Ω ↦ (1 : ℝ)) P := by
    simpa only [zero_mul, sq, zero_div, sub_zero, Real.exp_zero] using h.integrable_exp 0
  exact (integrable_const_iff_isFiniteMeasure one_ne_zero).mp h0

/-- Any measure supporting a `HasSubgaussianRandomSumMGF` pair has total mass `P.real univ ≤ 1`. -/
theorem HasSubgaussianRandomSumMGF.measureReal_univ_le_one
    (h : HasSubgaussianRandomSumMGF μ σ S N P) : P.real Set.univ ≤ 1 := by
  have h0 := h.integral_exp_le_one 0
  simpa only [zero_mul, sq, zero_div, sub_zero, Real.exp_zero, integral_const, smul_eq_mul,
    mul_one] using h0

/-- Negation symmetry of `HasSubgaussianRandomSumMGF`: negating `S` and `μ` preserves the
self-normalized sub-Gaussian MGF bound. -/
theorem HasSubgaussianRandomSumMGF.neg (h : HasSubgaussianRandomSumMGF μ σ S N P) :
    HasSubgaussianRandomSumMGF (-μ) σ (-S) N P where
  aestronglyMeasurable_sum := h.aestronglyMeasurable_sum.neg
  aestronglyMeasurable_count := h.aestronglyMeasurable_count
  integrable_exp lam := by
    convert h.integrable_exp (-lam) using 1
    ext ω
    simp only [Pi.neg_apply]
    congr 1
    ring
  integral_exp_le_one lam := by
    convert h.integral_exp_le_one (-lam) using 1
    congr 1
    ext ω
    simp only [Pi.neg_apply]
    congr 1
    ring

/-- Equivalence for negation of `(S, μ)` in `HasSubgaussianRandomSumMGF`. -/
theorem hasSubgaussianRandomSumMGF_neg_iff :
    HasSubgaussianRandomSumMGF (-μ) σ (-S) N P ↔ HasSubgaussianRandomSumMGF μ σ S N P :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, fun h ↦ h.neg⟩

/-- Almost-everywhere congruence of `HasSubgaussianRandomSumMGF` in both `S` and `N`. -/
theorem HasSubgaussianRandomSumMGF.congr (h : HasSubgaussianRandomSumMGF μ σ S N P)
    {S' N' : Ω → ℝ} (hS : S =ᵐ[P] S') (hN : N =ᵐ[P] N') :
    HasSubgaussianRandomSumMGF μ σ S' N' P where
  aestronglyMeasurable_sum := h.aestronglyMeasurable_sum.congr hS
  aestronglyMeasurable_count := h.aestronglyMeasurable_count.congr hN
  integrable_exp lam := by
    refine (h.integrable_exp lam).congr ?_
    filter_upwards [hS, hN] with ω hSω hNω
    simp only [hSω, hNω]
  integral_exp_le_one lam := by
    have heq :
        (fun ω ↦ Real.exp (lam * (S ω - μ * N ω) - lam ^ 2 * σ ^ 2 * N ω / 2)) =ᵐ[P]
          (fun ω ↦ Real.exp (lam * (S' ω - μ * N' ω) - lam ^ 2 * σ ^ 2 * N' ω / 2)) := by
      filter_upwards [hS, hN] with ω hSω hNω
      simp only [hSω, hNω]
    rw [← integral_congr_ae heq]
    exact h.integral_exp_le_one lam

/-- **Bridge from mutually independent sub-Gaussian variables with bounded deterministic weights**:
if `(X i)` is mutually independent under a measure `P`, each centered variable `X i - μ` satisfies
Mathlib's `HasSubgaussianMGF (fun ω ↦ X i ω - μ) (Real.toNNReal (σ ^ 2)) P` (variance proxy
`σ ^ 2`), and deterministic weights `w i ∈ [0, 1]`, then the weighted sum
`S ω = ∑ i ∈ s, w i * X i ω` and total weight `N ω = ∑ i ∈ s, w i` satisfy
`HasSubgaussianRandomSumMGF μ σ S N P`. -/
theorem HasSubgaussianRandomSumMGF.of_iIndepFun_weighted
    {ι : Type*} {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) {s : Finset ι}
    (h_subG : ∀ i ∈ s, HasSubgaussianMGF (fun ω ↦ X i ω - μ) (Real.toNNReal (σ ^ 2)) P)
    {w : ι → ℝ} (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∀ i ∈ s, w i ≤ 1) :
    HasSubgaussianRandomSumMGF μ σ
      (fun ω ↦ ∑ i ∈ s, w i * X i ω) (fun _ ↦ ∑ i ∈ s, w i) P := by
  let Y : ι → Ω → ℝ := fun i ω ↦ w i * (X i ω - μ)
  have h_indepY : iIndepFun Y P := by
    have hcomp : iIndepFun (fun i ↦ (fun x : ℝ ↦ w i * (x - μ)) ∘ X i) P :=
      h_indep.comp (fun i x ↦ w i * (x - μ)) (fun i ↦ by fun_prop)
    exact hcomp
  let c : ι → ℝ≥0 := fun i ↦ Real.toNNReal ((w i) ^ 2) * Real.toNNReal (σ ^ 2)
  have hY_subG : ∀ i ∈ s, HasSubgaussianMGF (Y i) (c i) P := by
    intro i hi
    convert (h_subG i hi).const_mul (w i) using 1
    exact congrArg (· * Real.toNNReal (σ ^ 2)) (NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _)))
  have hsum_subG :
      HasSubgaussianMGF (fun ω ↦ ∑ i ∈ s, Y i ω) (∑ i ∈ s, c i) P :=
    HasSubgaussianMGF.sum_of_iIndepFun h_indepY hY_subG
  have hdiff_eq : ∀ ω, (∑ i ∈ s, w i * X i ω) - μ * (∑ i ∈ s, w i) = ∑ i ∈ s, Y i ω := by
    intro ω
    dsimp [Y]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hX_meas : ∀ i ∈ s, AEStronglyMeasurable (X i) P := by
    intro i hi
    have hsub := (h_subG i hi).aestronglyMeasurable
    have hadd := hsub.add (aestronglyMeasurable_const (b := μ))
    have heq : (fun ω ↦ (X i ω - μ) + μ) = X i := funext fun ω ↦ sub_add_cancel _ _
    rwa [← heq]
  refine ⟨?_, aestronglyMeasurable_const, ?_, ?_⟩
  · have hterm : ∀ i ∈ s, AEStronglyMeasurable (fun ω ↦ w i * X i ω) P :=
      fun i hi ↦ (hX_meas i hi).const_mul (w i)
    exact Finset.aestronglyMeasurable_fun_sum s hterm
  · intro lam
    have hrewrite :
        (fun ω ↦ Real.exp (lam * ((∑ i ∈ s, w i * X i ω) - μ * (∑ i ∈ s, w i)) -
          lam ^ 2 * σ ^ 2 * (∑ i ∈ s, w i) / 2)) =
        (fun ω ↦ Real.exp (-(lam ^ 2 * σ ^ 2 * (∑ i ∈ s, w i) / 2)) *
          Real.exp (lam * ∑ i ∈ s, Y i ω)) := by
      ext ω
      rw [hdiff_eq ω, ← Real.exp_add]
      congr 1
      ring
    rw [hrewrite]
    exact (hsum_subG.integrable_exp_mul lam).const_mul _
  · intro lam
    have hrewrite :
        (fun ω ↦ Real.exp (lam * ((∑ i ∈ s, w i * X i ω) - μ * (∑ i ∈ s, w i)) -
          lam ^ 2 * σ ^ 2 * (∑ i ∈ s, w i) / 2)) =
        (fun ω ↦ Real.exp (-(lam ^ 2 * σ ^ 2 * (∑ i ∈ s, w i) / 2)) *
          Real.exp (lam * ∑ i ∈ s, Y i ω)) := by
      ext ω
      rw [hdiff_eq ω, ← Real.exp_add]
      congr 1
      ring
    rw [hrewrite, integral_const_mul]
    have hmgf :
        (∫ ω, Real.exp (lam * ∑ i ∈ s, Y i ω) ∂P) ≤
          Real.exp (((∑ i ∈ s, c i : ℝ≥0) : ℝ) * lam ^ 2 / 2) :=
      hsum_subG.mgf_le lam
    have hcoef_le :
        ((∑ i ∈ s, c i : ℝ≥0) : ℝ) ≤ σ ^ 2 * ∑ i ∈ s, w i := by
      rw [NNReal.coe_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      simp only [c, NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _)]
      have hwsq : (w i) ^ 2 ≤ w i := by nlinarith [hw0 i hi, hw1 i hi]
      nlinarith [sq_nonneg σ]
    have hexp_le :
        Real.exp (-(lam ^ 2 * σ ^ 2 * (∑ i ∈ s, w i) / 2)) *
          (∫ ω, Real.exp (lam * ∑ i ∈ s, Y i ω) ∂P) ≤
        Real.exp (-(lam ^ 2 * σ ^ 2 * (∑ i ∈ s, w i) / 2)) *
          Real.exp ((σ ^ 2 * ∑ i ∈ s, w i) * lam ^ 2 / 2) := by
      refine mul_le_mul_of_nonneg_left (hmgf.trans (Real.exp_le_exp.mpr ?_)) (Real.exp_nonneg _)
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg lam)) zero_le_two
    refine hexp_le.trans_eq ?_
    rw [← Real.exp_add]
    have hzero :
        -(lam ^ 2 * σ ^ 2 * (∑ i ∈ s, w i) / 2) + (σ ^ 2 * ∑ i ∈ s, w i) * lam ^ 2 / 2 = 0 := by
      ring
    rw [hzero, Real.exp_zero]

/-- **Bridge from mutually independent sub-Gaussian variables with `{0, 1}`-valued deterministic
indicators**: specialization of `HasSubgaussianRandomSumMGF.of_iIndepFun_weighted` to
`{0, 1}`-valued weights. -/
theorem HasSubgaussianRandomSumMGF.of_iIndepFun_indicator
    {ι : Type*} {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) {s : Finset ι}
    (h_subG : ∀ i ∈ s, HasSubgaussianMGF (fun ω ↦ X i ω - μ) (Real.toNNReal (σ ^ 2)) P)
    {w : ι → ℝ} (hw : ∀ i ∈ s, w i = 0 ∨ w i = 1) :
    HasSubgaussianRandomSumMGF μ σ
      (fun ω ↦ ∑ i ∈ s, w i * X i ω) (fun _ ↦ ∑ i ∈ s, w i) P :=
  HasSubgaussianRandomSumMGF.of_iIndepFun_weighted h_indep h_subG
    (fun i hi ↦ (hw i hi).elim (fun h ↦ by linarith) (fun h ↦ by linarith))
    (fun i hi ↦ (hw i hi).elim (fun h ↦ by linarith) (fun h ↦ by linarith))

end BasicAPI

section NonVacuity

/-- Non-vacuity witness on the nontrivial measurable space `Bool`: under the uniform probability
measure on `Bool`, the Rademacher variable `S b = if b then 1 else -1` with count `N _ = 1`
satisfies `HasSubgaussianRandomSumMGF 0 1 S N P`. -/
theorem exists_nontrivial_hasSubgaussianRandomSumMGF :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (μ σ : ℝ) (S N : Ω → ℝ),
      IsProbabilityMeasure P ∧ 0 < σ ∧ HasSubgaussianRandomSumMGF μ σ S N P := by
  let P₁ : Measure Bool := (1 / 2 : ENNReal) • Measure.dirac true
  let P₂ : Measure Bool := (1 / 2 : ENNReal) • Measure.dirac false
  have hP₁_fin : IsFiniteMeasure P₁ := by
    refine ⟨?_⟩
    simp only [P₁, FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.div_lt_top ENNReal.one_ne_top (by norm_num)
  have hP₂_fin : IsFiniteMeasure P₂ := by
    refine ⟨?_⟩
    simp only [P₂, FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.div_lt_top ENNReal.one_ne_top (by norm_num)
  let P : Measure Bool := P₁ + P₂
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, P₁, P₂, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.add_halves 1
  let S : Bool → ℝ := fun b ↦ if b then 1 else -1
  let N : Bool → ℝ := fun _ ↦ 1
  refine ⟨Bool, inferInstance, inferInstance, P, 0, 1, S, N, hP_prob, zero_lt_one, ?_⟩
  refine ⟨(measurable_of_countable S).aestronglyMeasurable, aestronglyMeasurable_const, ?_, ?_⟩
  · intro lam
    exact Integrable.of_finite
  · intro lam
    have hint :
        (∫ b, Real.exp (lam * (S b - 0 * N b) - lam ^ 2 * 1 ^ 2 * N b / 2) ∂P) =
          Real.exp (-(lam ^ 2 / 2)) * Real.cosh lam := by
      have h1 :
          (∫ b, Real.exp (lam * (S b - 0 * N b) - lam ^ 2 * 1 ^ 2 * N b / 2) ∂P) =
            (1 / 2 : ℝ) * Real.exp (lam - lam ^ 2 / 2) +
              (1 / 2 : ℝ) * Real.exp (-lam - lam ^ 2 / 2) := by
        dsimp only [P]
        rw [integral_add_measure Integrable.of_finite Integrable.of_finite]
        dsimp only [P₁, P₂]
        rw [integral_smul_measure, integral_smul_measure]
        simp only [S, N, sub_zero, one_pow, mul_one, ENNReal.toReal_div,
          ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul, integral_dirac, ↓reduceIte,
          Bool.false_eq_true, mul_neg]
      rw [h1, Real.cosh_eq, show lam - lam ^ 2 / 2 = -(lam ^ 2 / 2) + lam by ring,
        show -lam - lam ^ 2 / 2 = -(lam ^ 2 / 2) + -lam by ring,
        Real.exp_add, Real.exp_add]
      ring
    rw [hint]
    calc Real.exp (-(lam ^ 2 / 2)) * Real.cosh lam
        ≤ Real.exp (-(lam ^ 2 / 2)) * Real.exp (lam ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq lam) (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Non-tautology witness on the nontrivial measurable space `Bool`: under `Measure.dirac true`,
the biased sum `S _ = 1` with `N _ = 1` fails `HasSubgaussianRandomSumMGF 0 σ S N` for every
`σ : ℝ`. -/
theorem exists_nontrivial_not_hasSubgaussianRandomSumMGF :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω) (S N : Ω → ℝ),
      IsProbabilityMeasure P ∧ Measurable S ∧ Measurable N ∧
        ∀ σ : ℝ, ¬ HasSubgaussianRandomSumMGF 0 σ S N P := by
  refine ⟨Bool, inferInstance, inferInstance, Measure.dirac true, fun _ ↦ 1, fun _ ↦ 1,
    inferInstance, measurable_const, measurable_const, fun σ h ↦ ?_⟩
  set lam : ℝ := 1 / (σ ^ 2 + 1)
  have hle := h.integral_exp_le_one lam
  simp only [sub_zero, mul_one, integral_dirac, Real.exp_le_one_iff] at hle
  have hpos : 0 < lam - lam ^ 2 * σ ^ 2 / 2 := by
    dsimp [lam]
    have hd : 0 < σ ^ 2 + 1 := by positivity
    have heq :
        1 / (σ ^ 2 + 1) - (1 / (σ ^ 2 + 1)) ^ 2 * σ ^ 2 / 2 =
          (σ ^ 2 + 2) / (2 * (σ ^ 2 + 1) ^ 2) := by
      field_simp
      ring
    rw [heq]
    positivity
  linarith

end NonVacuity

end RandomSumMGF

/-! ### 3. Single-slice, multi-slice, and logarithmic geometric-peeling inequalities -/

section PeelingInequalities

variable {Ω : Type*} [MeasurableSpace Ω] {μ σ : ℝ} {S N : Ω → ℝ} {P : Measure Ω}

/-- **Single-slice upper-tail Chernoff bound** (weak threshold): on the `l`-th geometric slice
`ζ ^ l ≤ N ω ≤ ζ ^ (l + 1)`, if `HasSubgaussianRandomSumMGF μ σ S N P`, `0 < σ`, `1 < ζ`, and
`0 ≤ ϑ`, then
`P.real {ω | √(ϑ / N ω) ≤ S ω / N ω - μ ∧ ζ ^ l ≤ N ω ∧ N ω ≤ ζ ^ (l + 1)} ≤ exp (-2 * κ * ϑ)`. -/
theorem HasSubgaussianRandomSumMGF.measureReal_div_sub_ge_sqrt_slice_le
    (h : HasSubgaussianRandomSumMGF μ σ S N P)
    {ζ ϑ : ℝ} (hσ : 0 < σ) (hζ : 1 < ζ) (hϑ : 0 ≤ ϑ) (l : ℕ) :
    P.real {ω | Real.sqrt (ϑ / N ω) ≤ S ω / N ω - μ ∧
      ζ ^ (l : ℝ) ≤ N ω ∧ N ω ≤ ζ ^ ((l + 1 : ℕ) : ℝ)} ≤
      Real.exp (-2 * peelingKappa σ ζ * ϑ) := by
  let _ := h.isFiniteMeasure
  set lam : ℝ := peelingSliceLambda σ ζ ϑ l
  have hζ0 : 0 < ζ := zero_lt_one.trans hζ
  have hlam_nonneg : 0 ≤ lam := peelingSliceLambda_nonneg σ hζ0 ϑ l
  set f : Ω → ℝ := fun ω ↦ Real.exp (lam * (S ω - μ * N ω) - lam ^ 2 * σ ^ 2 * N ω / 2)
  set c : ℝ := Real.exp (2 * peelingKappa σ ζ * ϑ)
  have hc_pos : 0 < c := Real.exp_pos _
  have hsub :
      {ω | Real.sqrt (ϑ / N ω) ≤ S ω / N ω - μ ∧
        ζ ^ (l : ℝ) ≤ N ω ∧ N ω ≤ ζ ^ ((l + 1 : ℕ) : ℝ)} ⊆
      {ω | c ≤ f ω} := by
    intro ω ⟨hdev, hlo, hhi⟩
    have hN_pos : 0 < N ω := lt_of_lt_of_le (Real.rpow_pos_of_pos hζ0 _) hlo
    have hsqrt_mul : Real.sqrt (ϑ * N ω) = Real.sqrt (ϑ / N ω) * N ω := by
      rw [Real.sqrt_div hϑ, Real.sqrt_mul hϑ (N ω), div_mul_eq_mul_div,
        eq_div_iff (Real.sqrt_ne_zero'.mpr hN_pos)]
      rw [mul_assoc, Real.mul_self_sqrt hN_pos.le]
    have hSN : Real.sqrt (ϑ * N ω) ≤ S ω - μ * N ω := by
      rw [hsqrt_mul]
      have hmul := mul_le_mul_of_nonneg_right hdev hN_pos.le
      rwa [sub_mul, div_mul_cancel₀ _ hN_pos.ne'] at hmul
    have hquad := peelingSliceLambda_quadratic_ge hσ hζ hϑ hlo hhi
    have hlin : lam * Real.sqrt (ϑ * N ω) ≤ lam * (S ω - μ * N ω) :=
      mul_le_mul_of_nonneg_left hSN hlam_nonneg
    have hexp :
        2 * peelingKappa σ ζ * ϑ ≤ lam * (S ω - μ * N ω) - lam ^ 2 * σ ^ 2 * N ω / 2 := by
      have hrew : (1 / 2 : ℝ) * lam ^ 2 * σ ^ 2 * N ω = lam ^ 2 * σ ^ 2 * N ω / 2 := by ring
      linarith
    exact Real.exp_le_exp.mpr hexp
  have hmarkov : c * P.real {ω | c ≤ f ω} ≤ ∫ ω, f ω ∂P :=
    mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ (Real.exp_pos _).le)
      (h.integrable_exp lam) c
  have hmono : P.real {ω | Real.sqrt (ϑ / N ω) ≤ S ω / N ω - μ ∧
      ζ ^ (l : ℝ) ≤ N ω ∧ N ω ≤ ζ ^ ((l + 1 : ℕ) : ℝ)} ≤ P.real {ω | c ≤ f ω} :=
    measureReal_mono hsub
  have h1 : c * P.real {ω | Real.sqrt (ϑ / N ω) ≤ S ω / N ω - μ ∧
      ζ ^ (l : ℝ) ≤ N ω ∧ N ω ≤ ζ ^ ((l + 1 : ℕ) : ℝ)} ≤ 1 :=
    (mul_le_mul_of_nonneg_left hmono hc_pos.le).trans (hmarkov.trans (h.integral_exp_le_one lam))
  have hdiv : P.real {ω | Real.sqrt (ϑ / N ω) ≤ S ω / N ω - μ ∧
      ζ ^ (l : ℝ) ≤ N ω ∧ N ω ≤ ζ ^ ((l + 1 : ℕ) : ℝ)} ≤ 1 / c :=
    (le_div_iff₀' hc_pos).mpr h1
  refine hdiv.trans_eq ?_
  dsimp [c]
  rw [one_div, ← Real.exp_neg]
  congr 1
  ring

/-- **Single-slice upper-tail Chernoff bound** (strict threshold). -/
theorem HasSubgaussianRandomSumMGF.measureReal_div_sub_gt_sqrt_slice_le
    (h : HasSubgaussianRandomSumMGF μ σ S N P)
    {ζ ϑ : ℝ} (hσ : 0 < σ) (hζ : 1 < ζ) (hϑ : 0 ≤ ϑ) (l : ℕ) :
    P.real {ω | Real.sqrt (ϑ / N ω) < S ω / N ω - μ ∧
      ζ ^ (l : ℝ) ≤ N ω ∧ N ω ≤ ζ ^ ((l + 1 : ℕ) : ℝ)} ≤
      Real.exp (-2 * peelingKappa σ ζ * ϑ) := by
  let _ := h.isFiniteMeasure
  refine (measureReal_mono ?_).trans (h.measureReal_div_sub_ge_sqrt_slice_le hσ hζ hϑ l)
  exact fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1.le, h2, h3⟩

/-- **Single-slice lower-tail Chernoff bound** (weak threshold). -/
theorem HasSubgaussianRandomSumMGF.measureReal_div_sub_le_neg_sqrt_slice_le
    (h : HasSubgaussianRandomSumMGF μ σ S N P)
    {ζ ϑ : ℝ} (hσ : 0 < σ) (hζ : 1 < ζ) (hϑ : 0 ≤ ϑ) (l : ℕ) :
    P.real {ω | S ω / N ω - μ ≤ -Real.sqrt (ϑ / N ω) ∧
      ζ ^ (l : ℝ) ≤ N ω ∧ N ω ≤ ζ ^ ((l + 1 : ℕ) : ℝ)} ≤
      Real.exp (-2 * peelingKappa σ ζ * ϑ) := by
  have hneg := h.neg.measureReal_div_sub_ge_sqrt_slice_le hσ hζ hϑ l
  refine (le_of_eq ?_).trans hneg
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, Pi.neg_apply, neg_div, sub_neg_eq_add]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, h2, h3⟩

/-- **Single-slice lower-tail Chernoff bound** (strict threshold). -/
theorem HasSubgaussianRandomSumMGF.measureReal_div_sub_lt_neg_sqrt_slice_le
    (h : HasSubgaussianRandomSumMGF μ σ S N P)
    {ζ ϑ : ℝ} (hσ : 0 < σ) (hζ : 1 < ζ) (hϑ : 0 ≤ ϑ) (l : ℕ) :
    P.real {ω | S ω / N ω - μ < -Real.sqrt (ϑ / N ω) ∧
      ζ ^ (l : ℝ) ≤ N ω ∧ N ω ≤ ζ ^ ((l + 1 : ℕ) : ℝ)} ≤
      Real.exp (-2 * peelingKappa σ ζ * ϑ) := by
  let _ := h.isFiniteMeasure
  refine (measureReal_mono ?_).trans (h.measureReal_div_sub_le_neg_sqrt_slice_le hσ hζ hϑ l)
  exact fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1.le, h2, h3⟩

/-- Every real `x` with `1 ≤ x ≤ ζ ^ D` (`ζ > 1`) lies in some geometric slice
`[ζ ^ l, ζ ^ (l + 1)]` with `l < D` (unless `D = 0`). -/
private lemma exists_slice_of_one_le_le_rpow {ζ x : ℝ} {D : ℕ}
    (hζ : 1 < ζ) (hx1 : 1 ≤ x) (hxD : x ≤ ζ ^ (D : ℝ)) :
    D = 0 ∨ ∃ l < D, ζ ^ (l : ℝ) ≤ x ∧ x ≤ ζ ^ ((l + 1 : ℕ) : ℝ) := by
  rcases eq_or_ne D 0 with rfl | hD0
  · exact Or.inl rfl
  right
  have hD_pos : 0 < D := Nat.pos_of_ne_zero hD0
  have hlogζ : 0 < Real.log ζ := Real.log_pos hζ
  have hx_pos : 0 < x := zero_lt_one.trans_le hx1
  set r : ℝ := Real.log x / Real.log ζ
  have hr_nonneg : 0 ≤ r := div_nonneg (Real.log_nonneg hx1) hlogζ.le
  have hr_le : r ≤ (D : ℝ) := by
    dsimp [r]
    rw [div_le_iff₀ hlogζ]
    have hlogx : Real.log x ≤ Real.log (ζ ^ (D : ℝ)) := Real.log_le_log hx_pos hxD
    rwa [Real.log_rpow (zero_lt_one.trans hζ)] at hlogx
  by_cases hlt : Nat.floor r < D
  · refine ⟨Nat.floor r, hlt, ?_, ?_⟩
    · have h1 : ((Nat.floor r : ℕ) : ℝ) * Real.log ζ ≤ Real.log x :=
        (le_div_iff₀ hlogζ).mp (Nat.floor_le hr_nonneg)
      rw [Real.rpow_def_of_pos (zero_lt_one.trans hζ), mul_comm]
      exact (Real.exp_le_exp.mpr h1).trans_eq (Real.exp_log hx_pos)
    · have h2 : Real.log x ≤ ((Nat.floor r + 1 : ℕ) : ℝ) * Real.log ζ := by
        have hfl : r < (Nat.floor r : ℝ) + 1 := Nat.lt_floor_add_one r
        have hfl' : r ≤ ((Nat.floor r + 1 : ℕ) : ℝ) := by push_cast; exact hfl.le
        exact (div_le_iff₀ hlogζ).mp hfl'
      rw [Real.rpow_def_of_pos (zero_lt_one.trans hζ), mul_comm]
      exact (Real.exp_log hx_pos).symm.trans_le (Real.exp_le_exp.mpr h2)
  · have hD_le_fl : D ≤ Nat.floor r := not_lt.mp hlt
    have hfl_le_D : (Nat.floor r : ℝ) ≤ (D : ℝ) := (Nat.floor_le hr_nonneg).trans hr_le
    have hfl_eq : Nat.floor r = D := le_antisymm (by exact_mod_cast hfl_le_D) hD_le_fl
    have hr_eq : r = (D : ℝ) := le_antisymm hr_le (hfl_eq ▸ Nat.floor_le hr_nonneg)
    refine ⟨D - 1, Nat.sub_lt hD_pos zero_lt_one, ?_, ?_⟩
    · have h1 : ((D - 1 : ℕ) : ℝ) ≤ r := by
        rw [hr_eq, Nat.cast_sub (Nat.succ_le_of_lt hD_pos), Nat.cast_one]
        linarith
      have h1' : ((D - 1 : ℕ) : ℝ) * Real.log ζ ≤ Real.log x := (le_div_iff₀ hlogζ).mp h1
      rw [Real.rpow_def_of_pos (zero_lt_one.trans hζ), mul_comm]
      exact (Real.exp_le_exp.mpr h1').trans_eq (Real.exp_log hx_pos)
    · have hsub1 : D - 1 + 1 = D := by omega
      rwa [hsub1]

/-- Helper: union bound over `Finset.range D` for a generic event family `E ω` restricted to
`1 ≤ N ω ≤ ζ ^ D` (when `1 ≤ D`). -/
private lemma measureReal_event_peeling_union {ζ : ℝ} {D : ℕ} (hζ : 1 < ζ) (hD : 1 ≤ D)
    {P : Measure Ω} [IsFiniteMeasure P] {N : Ω → ℝ} {E : Ω → Prop} {B : ℝ}
    (hslice : ∀ l < D, P.real {ω | E ω ∧ ζ ^ (l : ℝ) ≤ N ω ∧ N ω ≤ ζ ^ ((l + 1 : ℕ) : ℝ)} ≤ B) :
    P.real {ω | E ω ∧ 1 ≤ N ω ∧ N ω ≤ ζ ^ (D : ℝ)} ≤ (D : ℝ) * B := by
  have hsub :
      {ω | E ω ∧ 1 ≤ N ω ∧ N ω ≤ ζ ^ (D : ℝ)} ⊆
        ⋃ l ∈ Finset.range D,
          {ω | E ω ∧ ζ ^ (l : ℝ) ≤ N ω ∧ N ω ≤ ζ ^ ((l + 1 : ℕ) : ℝ)} := by
    intro ω ⟨hE, hlo, hhi⟩
    rcases exists_slice_of_one_le_le_rpow hζ hlo hhi with hD0 | ⟨l, hlD, hl1, hl2⟩
    · omega
    · exact mem_biUnion (Finset.mem_range.mpr hlD) ⟨hE, hl1, hl2⟩
  calc P.real {ω | E ω ∧ 1 ≤ N ω ∧ N ω ≤ ζ ^ (D : ℝ)}
      ≤ P.real (⋃ l ∈ Finset.range D,
          {ω | E ω ∧ ζ ^ (l : ℝ) ≤ N ω ∧ N ω ≤ ζ ^ ((l + 1 : ℕ) : ℝ)}) :=
        measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ l ∈ Finset.range D,
          P.real {ω | E ω ∧ ζ ^ (l : ℝ) ≤ N ω ∧ N ω ≤ ζ ^ ((l + 1 : ℕ) : ℝ)} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _l ∈ Finset.range D, B :=
        Finset.sum_le_sum fun l hl ↦ hslice l (Finset.mem_range.mp hl)
    _ = (D : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]

/-- **Multi-slice upper-tail peeling bound** (weak threshold): over `D ≥ 1` geometric slices
covering `1 ≤ N ω ≤ ζ ^ D`,
`P.real {ω | √(ϑ / N ω) ≤ S ω / N ω - μ ∧ 1 ≤ N ω ∧ N ω ≤ ζ ^ D} ≤ D * exp (-2 * κ(σ, ζ) * ϑ)`. -/
theorem HasSubgaussianRandomSumMGF.measureReal_div_sub_ge_sqrt_le_mul_exp
    (h : HasSubgaussianRandomSumMGF μ σ S N P)
    {ζ ϑ : ℝ} {D : ℕ} (hσ : 0 < σ) (hζ : 1 < ζ) (hϑ : 0 ≤ ϑ) (hD : 1 ≤ D) :
    P.real {ω | Real.sqrt (ϑ / N ω) ≤ S ω / N ω - μ ∧ 1 ≤ N ω ∧ N ω ≤ ζ ^ (D : ℝ)} ≤
      (D : ℝ) * Real.exp (-2 * peelingKappa σ ζ * ϑ) := by
  let _ := h.isFiniteMeasure
  exact measureReal_event_peeling_union hζ hD fun l _ ↦
    h.measureReal_div_sub_ge_sqrt_slice_le hσ hζ hϑ l

/-- **Multi-slice upper-tail peeling bound** (strict threshold). -/
theorem HasSubgaussianRandomSumMGF.measureReal_div_sub_gt_sqrt_le_mul_exp
    (h : HasSubgaussianRandomSumMGF μ σ S N P)
    {ζ ϑ : ℝ} {D : ℕ} (hσ : 0 < σ) (hζ : 1 < ζ) (hϑ : 0 ≤ ϑ) (hD : 1 ≤ D) :
    P.real {ω | Real.sqrt (ϑ / N ω) < S ω / N ω - μ ∧ 1 ≤ N ω ∧ N ω ≤ ζ ^ (D : ℝ)} ≤
      (D : ℝ) * Real.exp (-2 * peelingKappa σ ζ * ϑ) := by
  let _ := h.isFiniteMeasure
  exact measureReal_event_peeling_union hζ hD fun l _ ↦
    h.measureReal_div_sub_gt_sqrt_slice_le hσ hζ hϑ l

/-- **Multi-slice lower-tail peeling bound** (strict threshold). -/
theorem HasSubgaussianRandomSumMGF.measureReal_div_sub_lt_neg_sqrt_le_mul_exp
    (h : HasSubgaussianRandomSumMGF μ σ S N P)
    {ζ ϑ : ℝ} {D : ℕ} (hσ : 0 < σ) (hζ : 1 < ζ) (hϑ : 0 ≤ ϑ) (hD : 1 ≤ D) :
    P.real {ω | S ω / N ω - μ < -Real.sqrt (ϑ / N ω) ∧ 1 ≤ N ω ∧ N ω ≤ ζ ^ (D : ℝ)} ≤
      (D : ℝ) * Real.exp (-2 * peelingKappa σ ζ * ϑ) := by
  let _ := h.isFiniteMeasure
  exact measureReal_event_peeling_union hζ hD fun l _ ↦
    h.measureReal_div_sub_lt_neg_sqrt_slice_le hσ hζ hϑ l

/-- **Multi-slice two-sided peeling bound** (strict threshold):
`P.real {ω | √(ϑ / N ω) < |S ω / N ω - μ| ∧ 1 ≤ N ω ≤ ζ ^ D} ≤ 2 * D * exp (-2 * κ(σ, ζ) * ϑ)`. -/
theorem HasSubgaussianRandomSumMGF.measureReal_abs_div_sub_gt_sqrt_le_mul_exp
    (h : HasSubgaussianRandomSumMGF μ σ S N P)
    {ζ ϑ : ℝ} {D : ℕ} (hσ : 0 < σ) (hζ : 1 < ζ) (hϑ : 0 ≤ ϑ) (hD : 1 ≤ D) :
    P.real {ω | Real.sqrt (ϑ / N ω) < |S ω / N ω - μ| ∧ 1 ≤ N ω ∧ N ω ≤ ζ ^ (D : ℝ)} ≤
      2 * (D : ℝ) * Real.exp (-2 * peelingKappa σ ζ * ϑ) := by
  let _ := h.isFiniteMeasure
  have hsub :
      {ω | Real.sqrt (ϑ / N ω) < |S ω / N ω - μ| ∧ 1 ≤ N ω ∧ N ω ≤ ζ ^ (D : ℝ)} ⊆
        {ω | Real.sqrt (ϑ / N ω) < S ω / N ω - μ ∧ 1 ≤ N ω ∧ N ω ≤ ζ ^ (D : ℝ)} ∪
          {ω | S ω / N ω - μ < -Real.sqrt (ϑ / N ω) ∧ 1 ≤ N ω ∧ N ω ≤ ζ ^ (D : ℝ)} := by
    intro ω ⟨habs, hlo, hhi⟩
    rcases lt_abs.mp habs with hpos | hneg
    · exact Or.inl ⟨hpos, hlo, hhi⟩
    · exact Or.inr ⟨by linarith, hlo, hhi⟩
  calc P.real {ω | Real.sqrt (ϑ / N ω) < |S ω / N ω - μ| ∧ 1 ≤ N ω ∧ N ω ≤ ζ ^ (D : ℝ)}
      ≤ P.real ({ω | Real.sqrt (ϑ / N ω) < S ω / N ω - μ ∧ 1 ≤ N ω ∧ N ω ≤ ζ ^ (D : ℝ)} ∪
          {ω | S ω / N ω - μ < -Real.sqrt (ϑ / N ω) ∧ 1 ≤ N ω ∧ N ω ≤ ζ ^ (D : ℝ)}) :=
        measureReal_mono hsub
    _ ≤ P.real {ω | Real.sqrt (ϑ / N ω) < S ω / N ω - μ ∧ 1 ≤ N ω ∧ N ω ≤ ζ ^ (D : ℝ)} +
          P.real {ω | S ω / N ω - μ < -Real.sqrt (ϑ / N ω) ∧ 1 ≤ N ω ∧ N ω ≤ ζ ^ (D : ℝ)} :=
        measureReal_union_le _ _
    _ ≤ (D : ℝ) * Real.exp (-2 * peelingKappa σ ζ * ϑ) +
          (D : ℝ) * Real.exp (-2 * peelingKappa σ ζ * ϑ) :=
        add_le_add (h.measureReal_div_sub_gt_sqrt_le_mul_exp hσ hζ hϑ hD)
          (h.measureReal_div_sub_lt_neg_sqrt_le_mul_exp hσ hζ hϑ hD)
    _ = 2 * (D : ℝ) * Real.exp (-2 * peelingKappa σ ζ * ϑ) := by ring

/-- **Logarithmic `D`-slice upper-tail peeling bound** (weak threshold): when `1 ≤ D` and
`(D : ℝ) ≤ Real.log M / Real.log ζ`, the upper tail on `1 ≤ N ω ≤ ζ ^ D` is bounded by
`peelingNu ζ * Real.log M / Real.exp (2 * peelingKappa σ ζ * ϑ)`. -/
theorem HasSubgaussianRandomSumMGF.measureReal_div_sub_ge_sqrt_le_peelingNu
    (h : HasSubgaussianRandomSumMGF μ σ S N P)
    {ζ ϑ M : ℝ} {D : ℕ} (hσ : 0 < σ) (hζ : 1 < ζ) (hϑ : 0 ≤ ϑ)
    (hD : 1 ≤ D) (hDM : (D : ℝ) ≤ Real.log M / Real.log ζ) :
    P.real {ω | Real.sqrt (ϑ / N ω) ≤ S ω / N ω - μ ∧ 1 ≤ N ω ∧ N ω ≤ ζ ^ (D : ℝ)} ≤
      peelingNu ζ * Real.log M / Real.exp (2 * peelingKappa σ ζ * ϑ) := by
  refine (h.measureReal_div_sub_ge_sqrt_le_mul_exp hσ hζ hϑ hD).trans ?_
  have h1 : (D : ℝ) * Real.exp (-2 * peelingKappa σ ζ * ϑ) ≤
      (Real.log M / Real.log ζ) * Real.exp (-2 * peelingKappa σ ζ * ϑ) :=
    mul_le_mul_of_nonneg_right hDM (Real.exp_nonneg _)
  refine h1.trans_eq ?_
  rw [peelingNu_def, show -2 * peelingKappa σ ζ * ϑ = -(2 * peelingKappa σ ζ * ϑ) by ring,
    Real.exp_neg]
  ring

/-- **Logarithmic `D`-slice upper-tail peeling bound** (strict threshold). -/
theorem HasSubgaussianRandomSumMGF.measureReal_div_sub_gt_sqrt_le_peelingNu
    (h : HasSubgaussianRandomSumMGF μ σ S N P)
    {ζ ϑ M : ℝ} {D : ℕ} (hσ : 0 < σ) (hζ : 1 < ζ) (hϑ : 0 ≤ ϑ)
    (hD : 1 ≤ D) (hDM : (D : ℝ) ≤ Real.log M / Real.log ζ) :
    P.real {ω | Real.sqrt (ϑ / N ω) < S ω / N ω - μ ∧ 1 ≤ N ω ∧ N ω ≤ ζ ^ (D : ℝ)} ≤
      peelingNu ζ * Real.log M / Real.exp (2 * peelingKappa σ ζ * ϑ) := by
  let _ := h.isFiniteMeasure
  refine (measureReal_mono ?_).trans
    (h.measureReal_div_sub_ge_sqrt_le_peelingNu hσ hζ hϑ hD hDM)
  exact fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1.le, h2, h3⟩

/-- **Logarithmic `D`-slice two-sided peeling bound** (strict threshold): when `1 ≤ D` and
`(D : ℝ) ≤ Real.log M / Real.log ζ`, the two-sided tail on `1 ≤ N ω ≤ ζ ^ D` is bounded by
`2 * (peelingNu ζ * Real.log M / Real.exp (2 * peelingKappa σ ζ * ϑ))`. -/
theorem HasSubgaussianRandomSumMGF.measureReal_abs_div_sub_gt_sqrt_le_peelingNu
    (h : HasSubgaussianRandomSumMGF μ σ S N P)
    {ζ ϑ M : ℝ} {D : ℕ} (hσ : 0 < σ) (hζ : 1 < ζ) (hϑ : 0 ≤ ϑ)
    (hD : 1 ≤ D) (hDM : (D : ℝ) ≤ Real.log M / Real.log ζ) :
    P.real {ω | Real.sqrt (ϑ / N ω) < |S ω / N ω - μ| ∧ 1 ≤ N ω ∧ N ω ≤ ζ ^ (D : ℝ)} ≤
      2 * (peelingNu ζ * Real.log M / Real.exp (2 * peelingKappa σ ζ * ϑ)) := by
  refine (h.measureReal_abs_div_sub_gt_sqrt_le_mul_exp hσ hζ hϑ hD).trans ?_
  have h1 : 2 * (D : ℝ) * Real.exp (-2 * peelingKappa σ ζ * ϑ) ≤
      2 * (Real.log M / Real.log ζ) * Real.exp (-2 * peelingKappa σ ζ * ϑ) := by
    have hexp : 0 ≤ Real.exp (-2 * peelingKappa σ ζ * ϑ) := Real.exp_nonneg _
    nlinarith
  refine h1.trans_eq ?_
  rw [peelingNu_def, show -2 * peelingKappa σ ζ * ϑ = -(2 * peelingKappa σ ζ * ϑ) by ring,
    Real.exp_neg]
  ring

/-- Helper choosing `D = max 1 ⌈log M / log ζ⌉` so that `M ≤ ζ ^ D` and
`(D : ℝ) ≤ peelingNu ζ * Real.log M + 1` for every `M ≥ 1` and `ζ > 1`. -/
private lemma exists_peeling_depth_of_one_le {ζ M : ℝ} (hζ : 1 < ζ) (hM : 1 ≤ M) :
    ∃ D : ℕ, 1 ≤ D ∧ M ≤ ζ ^ (D : ℝ) ∧ (D : ℝ) ≤ peelingNu ζ * Real.log M + 1 := by
  have hlogζ : 0 < Real.log ζ := Real.log_pos hζ
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  set q : ℝ := Real.log M / Real.log ζ
  have hq_nonneg : 0 ≤ q := div_nonneg (Real.log_nonneg hM) hlogζ.le
  have hq_eq : q = peelingNu ζ * Real.log M := by
    dsimp [q]
    rw [peelingNu_def]
    ring
  by_cases hq0 : q = 0
  · refine ⟨1, le_rfl, ?_, ?_⟩
    · have hlogM : Real.log M = 0 := by
        have := (div_eq_zero_iff.mp hq0).resolve_right hlogζ.ne'
        exact this
      have hM1 : M = 1 := by
        calc M = Real.exp (Real.log M) := (Real.exp_log hM_pos).symm
          _ = Real.exp 0 := by rw [hlogM]
          _ = 1 := Real.exp_zero
      rw [hM1, Nat.cast_one, Real.rpow_one]
      exact hζ.le
    · rw [Nat.cast_one, ← hq_eq, hq0, zero_add]
  · have hq_pos : 0 < q := lt_of_le_of_ne hq_nonneg (Ne.symm hq0)
    set D : ℕ := Nat.ceil q
    have hD1 : 1 ≤ D := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have : q ≤ 0 := by simpa [D, h0] using Nat.le_ceil q
      linarith)
    refine ⟨D, hD1, ?_, ?_⟩
    · have hlogM_le : Real.log M ≤ (D : ℝ) * Real.log ζ := (div_le_iff₀ hlogζ).mp (Nat.le_ceil q)
      rw [Real.rpow_def_of_pos (zero_lt_one.trans hζ), mul_comm]
      exact (Real.exp_log hM_pos).symm.trans_le (Real.exp_le_exp.mpr hlogM_le)
    · rw [← hq_eq]
      exact (Nat.ceil_lt_add_one hq_nonneg).le

/-- **Unconditional logarithmic upper-tail peeling bound** (weak threshold): valid for every `M ≥ 1`
(including `M = 1`) with no auxiliary depth parameter `D`, bounding the upper tail on
`1 ≤ N ω ≤ M` by `(peelingNu ζ * Real.log M + 1) / Real.exp (2 * peelingKappa σ ζ * ϑ)`. -/
theorem HasSubgaussianRandomSumMGF.measureReal_div_sub_ge_sqrt_le_peelingNu_add_one
    (h : HasSubgaussianRandomSumMGF μ σ S N P)
    {ζ ϑ M : ℝ} (hσ : 0 < σ) (hζ : 1 < ζ) (hϑ : 0 ≤ ϑ) (hM : 1 ≤ M) :
    P.real {ω | Real.sqrt (ϑ / N ω) ≤ S ω / N ω - μ ∧ 1 ≤ N ω ∧ N ω ≤ M} ≤
      (peelingNu ζ * Real.log M + 1) / Real.exp (2 * peelingKappa σ ζ * ϑ) := by
  let _ := h.isFiniteMeasure
  obtain ⟨D, hD1, hMD, hD_le⟩ := exists_peeling_depth_of_one_le hζ hM
  have hsub :
      {ω | Real.sqrt (ϑ / N ω) ≤ S ω / N ω - μ ∧ 1 ≤ N ω ∧ N ω ≤ M} ⊆
        {ω | Real.sqrt (ϑ / N ω) ≤ S ω / N ω - μ ∧ 1 ≤ N ω ∧ N ω ≤ ζ ^ (D : ℝ)} :=
    fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3.trans hMD⟩
  refine (measureReal_mono hsub).trans
    ((h.measureReal_div_sub_ge_sqrt_le_mul_exp hσ hζ hϑ hD1).trans ?_)
  refine (mul_le_mul_of_nonneg_right hD_le (Real.exp_nonneg _)).trans_eq ?_
  rw [show -2 * peelingKappa σ ζ * ϑ = -(2 * peelingKappa σ ζ * ϑ) by ring, Real.exp_neg]
  ring

/-- **Unconditional logarithmic upper-tail peeling bound** (strict threshold): valid for every
`M ≥ 1`. -/
theorem HasSubgaussianRandomSumMGF.measureReal_div_sub_gt_sqrt_le_peelingNu_add_one
    (h : HasSubgaussianRandomSumMGF μ σ S N P)
    {ζ ϑ M : ℝ} (hσ : 0 < σ) (hζ : 1 < ζ) (hϑ : 0 ≤ ϑ) (hM : 1 ≤ M) :
    P.real {ω | Real.sqrt (ϑ / N ω) < S ω / N ω - μ ∧ 1 ≤ N ω ∧ N ω ≤ M} ≤
      (peelingNu ζ * Real.log M + 1) / Real.exp (2 * peelingKappa σ ζ * ϑ) := by
  let _ := h.isFiniteMeasure
  refine (measureReal_mono ?_).trans
    (h.measureReal_div_sub_ge_sqrt_le_peelingNu_add_one hσ hζ hϑ hM)
  exact fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1.le, h2, h3⟩

/-- **Unconditional logarithmic two-sided peeling bound** (strict threshold): valid for every
`M ≥ 1`, bounding the two-sided tail on `1 ≤ N ω ≤ M` by
`2 * ((peelingNu ζ * Real.log M + 1) / Real.exp (2 * peelingKappa σ ζ * ϑ))`. -/
theorem HasSubgaussianRandomSumMGF.measureReal_abs_div_sub_gt_sqrt_le_peelingNu_add_one
    (h : HasSubgaussianRandomSumMGF μ σ S N P)
    {ζ ϑ M : ℝ} (hσ : 0 < σ) (hζ : 1 < ζ) (hϑ : 0 ≤ ϑ) (hM : 1 ≤ M) :
    P.real {ω | Real.sqrt (ϑ / N ω) < |S ω / N ω - μ| ∧ 1 ≤ N ω ∧ N ω ≤ M} ≤
      2 * ((peelingNu ζ * Real.log M + 1) / Real.exp (2 * peelingKappa σ ζ * ϑ)) := by
  let _ := h.isFiniteMeasure
  obtain ⟨D, hD1, hMD, hD_le⟩ := exists_peeling_depth_of_one_le hζ hM
  have hsub :
      {ω | Real.sqrt (ϑ / N ω) < |S ω / N ω - μ| ∧ 1 ≤ N ω ∧ N ω ≤ M} ⊆
        {ω | Real.sqrt (ϑ / N ω) < |S ω / N ω - μ| ∧ 1 ≤ N ω ∧ N ω ≤ ζ ^ (D : ℝ)} :=
    fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3.trans hMD⟩
  refine (measureReal_mono hsub).trans
    ((h.measureReal_abs_div_sub_gt_sqrt_le_mul_exp hσ hζ hϑ hD1).trans ?_)
  have h1 :
      2 * (D : ℝ) * Real.exp (-2 * peelingKappa σ ζ * ϑ) ≤
        2 * (peelingNu ζ * Real.log M + 1) * Real.exp (-2 * peelingKappa σ ζ * ϑ) := by
    have hexp : 0 ≤ Real.exp (-2 * peelingKappa σ ζ * ϑ) := Real.exp_nonneg _
    nlinarith
  refine h1.trans_eq ?_
  rw [show -2 * peelingKappa σ ζ * ϑ = -(2 * peelingKappa σ ζ * ϑ) by ring, Real.exp_neg]
  ring

end PeelingInequalities

end ProbabilityTheory
