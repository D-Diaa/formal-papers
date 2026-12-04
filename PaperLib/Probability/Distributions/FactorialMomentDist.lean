module

public import PaperLib.Analysis.OrthogonalPolynomials.CharlierZeros
public import PaperLib.Probability.Moments.Central
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional
public import TauCeti.Probability.Distributions.Poisson.Basic

import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Factorial-Moment Distances and Corrected Poisson Weights

Factorial-moment inversion and distance inequalities for signed count weight functions with
exponential tail radius strictly greater than `2`, together with monic Poisson–Charlier
polynomials and corrected Poisson weights.

## Main declarations

* Exponential tail radius & class `F₂`: `HasSignedCountExpTail`, `hasSignedCountExpTail_def`,
  `hasSignedCountExpTail_mono`, `hasSignedCountExpTail_add`, `hasSignedCountExpTail_sub`,
  `hasSignedCountExpTail_smul`, `hasSignedCountExpTail_of_bddSupport`,
  `hasSignedCountExpTail_poly_mul_poisson`, `hasSignedCountExpTail_poissonMeasure`,
  `HasSignedCountExpTail.summable_abs`, `HasSignedCountExpTail.summable`,
  `HasSignedCountExpTail.summable_abs_descFactorial_mul`,
  `HasSignedCountExpTail.summable_descFactorial_mul`, `IsSignedCountPMF`, `isSignedCountPMF_def`,
  `isSignedCountPMF_iff`, `isSignedCountPMF_poissonMeasure`,
  `isSignedCountPMF_of_isProbabilityMeasure_bddSupport`.
* Signed factorial moments & inversion: `signedFactorialMoment`, `signedFactorialMoment_def`,
  `signedFactorialMoment_zero_of_isSignedCountPMF`, `signedFactorialMoment_eq_factorialMoment`,
  `signedFactorialMoment_eq_factorialMoment_of_hasSignedCountExpTail`,
  `signedFactorialMoment_poissonWeight`, `signedFactorialMoment_poissonMeasure`,
  `summable_inv_factorial_mul_signedFactorialMoment`, `hasSum_signedFactorialMoment_inversion`,
  `signedCount_eq_tsum_signedFactorialMoment`, `tsum_mul_enorm_sub_le_of_hasSignedCountExpTail`.
* Total variation, `d₂`, `d̃₂`, and `1`-Wasserstein inequalities: `signedTvEDist`, `signedTvDist`,
  `etvDist_eq_two_mul_signedTvEDist`, `tvDist_eq_two_mul_signedTvDist`, `factorialMomentEDist`,
  `factorialMomentDist`, `factorialMomentDist_eq_tsum_of_summable`,
  `factorialMomentEDist_ne_top_of_hasSignedCountExpTail_three`,
  `signedTvEDist_le_factorialMomentEDist`, `signedTvDist_le_factorialMomentDist`,
  `signedTvDist_le_factorialMomentDist_of_hasSignedCountExpTail_three`,
  `exists_isSignedCountPMF_factorialMomentEDist_eq_top`, `wassersteinFactorialMomentEDist`,
  `wassersteinFactorialMomentDist`, `wassersteinFactorialMomentDist_eq_tsum_of_summable`,
  `wassersteinFactorialMomentEDist_ne_top_of_hasSignedCountExpTail_three`,
  `wassersteinEDist_one_map_natCast_le_wassersteinFactorialMomentEDist`,
  `wassersteinDist_one_map_natCast_le_wassersteinFactorialMomentDist`.
* Monic Poisson–Charlier polynomials & corrected Poisson weights: `poissonCharlierPoly`,
  `poissonCharlierPoly_def`, `poissonCharlierPoly_zero`, `poissonCharlierPoly_one`,
  `poissonCharlierPoly_two`, `poissonCharlierPoly_three`, `poissonCharlierPoly_four`,
  `poissonCharlierPoly_eq_charlierPoly`, `poissonFunctional_poissonCharlierPoly_mul`,
  `poissonFunctional_poissonCharlierPoly_mul_poissonCharlierPoly`,
  `poissonFunctional_poissonCharlierPoly_mul_descPochhammer`, `correctedPoissonWeight`,
  `correctedPoissonWeight_def`, `hasSignedCountExpTail_correctedPoissonWeight`,
  `isSignedCountPMF_correctedPoissonWeight`, `signedFactorialMoment_correctedPoissonWeight`.
-/

@[expose] public section

open Filter Finset MeasureTheory Real Set
open scoped BigOperators ENNReal fwdDiff Nat NNReal Polynomial

namespace ProbabilityTheory

/-! ### Section 1: Exponential Tail Radius and Class `F₂` -/

section ExpTail

/-- A real sequence `g : ℕ → ℝ` has exponential tail radius strictly greater than `r` if there
exists `u > r` such that `∑ k, |g k| * u ^ k` converges. -/
def HasSignedCountExpTail (g : ℕ → ℝ) (r : ℝ) : Prop :=
  ∃ u : ℝ, r < u ∧ Summable (fun k : ℕ ↦ |g k| * u ^ k)

/-- Definitional unfolding of `ProbabilityTheory.HasSignedCountExpTail`. -/
theorem hasSignedCountExpTail_def (g : ℕ → ℝ) (r : ℝ) :
    HasSignedCountExpTail g r = (∃ u : ℝ, r < u ∧ Summable (fun k : ℕ ↦ |g k| * u ^ k)) :=
  rfl

/-- Monotonicity of `HasSignedCountExpTail` in the radius threshold `r`. -/
theorem hasSignedCountExpTail_mono {g : ℕ → ℝ} {r₁ r₂ : ℝ} (hg : HasSignedCountExpTail g r₂)
    (h : r₁ ≤ r₂) : HasSignedCountExpTail g r₁ :=
  let ⟨u, hu, hsum⟩ := hg; ⟨u, h.trans_lt hu, hsum⟩

private lemma summable_abs_mul_pow_le {g : ℕ → ℝ} {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v)
    (hv : Summable (fun k : ℕ ↦ |g k| * v ^ k)) : Summable (fun k : ℕ ↦ |g k| * u ^ k) :=
  hv.of_nonneg_of_le (fun _ ↦ by positivity)
    fun k ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0 huv k) (abs_nonneg _)

/-- Closure of `HasSignedCountExpTail` under pointwise addition. -/
theorem hasSignedCountExpTail_add {g₁ g₂ : ℕ → ℝ} {r : ℝ}
    (hg₁ : HasSignedCountExpTail g₁ r) (hg₂ : HasSignedCountExpTail g₂ r) :
    HasSignedCountExpTail (g₁ + g₂) r := by
  by_cases hr : r < 0
  · refine ⟨0, hr, summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_⟩
    simp [zero_pow (show k ≠ 0 by simpa using hk)]
  · push Not at hr
    obtain ⟨u₁, hu₁, hs₁⟩ := hg₁
    obtain ⟨u₂, hu₂, hs₂⟩ := hg₂
    let u := min u₁ u₂
    have hru : r < u := lt_min hu₁ hu₂
    have hu0 : 0 ≤ u := hr.trans hru.le
    refine ⟨u, hru, ((summable_abs_mul_pow_le hu0 (min_le_left _ _) hs₁).add
      (summable_abs_mul_pow_le hu0 (min_le_right _ _) hs₂)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun k ↦ ?_⟩
    calc |(g₁ + g₂) k| * u ^ k ≤ (|g₁ k| + |g₂ k|) * u ^ k :=
          mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hu0 k)
      _ = |g₁ k| * u ^ k + |g₂ k| * u ^ k := add_mul _ _ _

/-- Closure of `HasSignedCountExpTail` under pointwise scalar multiplication. -/
theorem hasSignedCountExpTail_smul (c : ℝ) {g : ℕ → ℝ} {r : ℝ}
    (hg : HasSignedCountExpTail g r) : HasSignedCountExpTail (c • g) r := by
  obtain ⟨u, hu, hsum⟩ := hg
  exact ⟨u, hu, (hsum.mul_left |c|).congr fun k ↦ by simp [abs_mul]; ring⟩

/-- Closure of `HasSignedCountExpTail` under pointwise subtraction. -/
theorem hasSignedCountExpTail_sub {g₁ g₂ : ℕ → ℝ} {r : ℝ}
    (hg₁ : HasSignedCountExpTail g₁ r) (hg₂ : HasSignedCountExpTail g₂ r) :
    HasSignedCountExpTail (g₁ - g₂) r := by
  simpa only [sub_eq_add_neg, ← neg_one_smul ℝ g₂] using
    hasSignedCountExpTail_add hg₁ (hasSignedCountExpTail_smul (-1) hg₂)

/-- Any sequence with bounded support has exponential tail radius exceeding every threshold `r`. -/
theorem hasSignedCountExpTail_of_bddSupport {g : ℕ → ℝ} {N : ℕ}
    (hsupp : ∀ k : ℕ, N ≤ k → g k = 0) (r : ℝ) : HasSignedCountExpTail g r :=
  ⟨r + 1, lt_add_one r, summable_of_ne_finset_zero (s := Finset.range N) fun k hk ↦ by
    simp [hsupp k (by simpa [Finset.mem_range] using hk)]⟩

/-- Any polynomial-weighted Poisson sequence has exponential tail radius exceeding every `r : ℝ`. -/
theorem hasSignedCountExpTail_poly_mul_poisson (P : ℝ[X]) (lam r : ℝ) :
    HasSignedCountExpTail
      (fun k : ℕ ↦ Real.exp (-lam) * lam ^ k / (k ! : ℝ) * P.eval (k : ℝ)) r := by
  let u : ℝ := max r 0 + 1
  have hu_pos : 0 < u := by positivity
  let Q : ℝ[X] := ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.C |P.coeff i| * Polynomial.X ^ i
  have hP_le : ∀ k : ℕ, |P.eval (k : ℝ)| ≤ Q.eval (k : ℝ) := fun k ↦ by
    rw [P.eval_eq_sum_range]
    dsimp only [Q]
    rw [Polynomial.eval_finsetSum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
      simp [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))])
  refine ⟨u, (le_max_left r 0).trans_lt (lt_add_one _),
    ((Polynomial.summable_poisson_eval (|lam| * u) Q).mul_left
      (Real.exp (-lam + |lam| * u))).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_⟩
  have heq : |Real.exp (-lam) * lam ^ k / (k ! : ℝ) * P.eval (k : ℝ)| * u ^ k =
      Real.exp (-lam) * (|lam| * u) ^ k / (k ! : ℝ) * |P.eval (k : ℝ)| := by
    rw [abs_mul, abs_div, abs_mul, abs_of_pos (Real.exp_pos (-lam)), abs_pow,
      abs_of_pos (Nat.cast_pos.mpr k.factorial_pos : (0 : ℝ) < (k ! : ℝ)), mul_pow]
    ring
  rw [heq]
  refine (mul_le_mul_of_nonneg_left (hP_le k) (by positivity)).trans_eq ?_
  have h1 : Real.exp (|lam| * u) * Real.exp (-(|lam| * u)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [Real.exp_add]
  calc Real.exp (-lam) * (|lam| * u) ^ k / (k ! : ℝ) * Q.eval (k : ℝ)
      = (Real.exp (|lam| * u) * Real.exp (-(|lam| * u))) *
          (Real.exp (-lam) * (|lam| * u) ^ k / (k ! : ℝ) * Q.eval (k : ℝ)) := by rw [h1, one_mul]
    _ = Real.exp (-lam) * Real.exp (|lam| * u) *
          (Real.exp (-(|lam| * u)) * (|lam| * u) ^ k / (k ! : ℝ) * Q.eval (k : ℝ)) := by ring

/-- The Poisson singleton PMF has exponential tail radius exceeding every `s`. -/
theorem hasSignedCountExpTail_poissonMeasure (r : ℝ≥0) (s : ℝ) :
    HasSignedCountExpTail (fun k : ℕ ↦ Po(r).real {k}) s := by
  simpa [poissonMeasure_real_singleton] using hasSignedCountExpTail_poly_mul_poisson 1 (r : ℝ) s

private lemma descFactorial_mul_sub_one_pow_le {u : ℝ} (hu : 1 < u) (k m : ℕ) :
    (k.descFactorial m : ℝ) * (u - 1) ^ m ≤ (m ! : ℝ) * u ^ k := by
  by_cases hmk : m ≤ k
  · have hterm := Finset.single_le_sum
      (f := fun j : ℕ ↦ (u - 1) ^ j * (1 : ℝ) ^ (k - j) * (k.choose j : ℝ))
      (fun j _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hmk))
    have hadd := add_pow (u - 1) (1 : ℝ) k
    rw [sub_add_cancel] at hadd
    simp only [one_pow, mul_one] at hterm hadd
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [hterm.trans hadd.ge]) (Nat.cast_nonneg _)
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hmk), Nat.cast_zero, zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hu.le) k)

/-- Under `HasSignedCountExpTail g r` with `1 ≤ r`, `|g|` is summable. -/
theorem HasSignedCountExpTail.summable_abs {g : ℕ → ℝ} {r : ℝ}
    (hg : HasSignedCountExpTail g r) (hr : 1 ≤ r) : Summable (fun k : ℕ ↦ |g k|) := by
  obtain ⟨u, hu, hsum⟩ := hg
  simpa only [one_pow, mul_one] using summable_abs_mul_pow_le zero_le_one (hr.trans hu.le) hsum

/-- Under `HasSignedCountExpTail g r` with `1 ≤ r`, `g` is summable. -/
theorem HasSignedCountExpTail.summable {g : ℕ → ℝ} {r : ℝ}
    (hg : HasSignedCountExpTail g r) (hr : 1 ≤ r) : Summable g :=
  (hg.summable_abs hr).of_abs

/-- Under `HasSignedCountExpTail g r` with `1 ≤ r`, `k ↦ |(k)_m * g k|` is summable. -/
theorem HasSignedCountExpTail.summable_abs_descFactorial_mul {g : ℕ → ℝ} {r : ℝ}
    (hg : HasSignedCountExpTail g r) (hr : 1 ≤ r) (m : ℕ) :
    Summable (fun k : ℕ ↦ |(k.descFactorial m : ℝ) * g k|) := by
  obtain ⟨u, hu, hsum⟩ := hg
  have h1u : 1 < u := hr.trans_lt hu
  have hden : 0 < (u - 1) ^ m := pow_pos (sub_pos.mpr h1u) m
  refine (hsum.mul_left ((m ! : ℝ) / (u - 1) ^ m)).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun k ↦ ?_
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_comm ((m ! : ℝ) / (u - 1) ^ m),
    mul_div_assoc', le_div_iff₀ hden]
  calc (k.descFactorial m : ℝ) * |g k| * (u - 1) ^ m
      = ((k.descFactorial m : ℝ) * (u - 1) ^ m) * |g k| := by ring
    _ ≤ ((m ! : ℝ) * u ^ k) * |g k| :=
        mul_le_mul_of_nonneg_right (descFactorial_mul_sub_one_pow_le h1u k m) (abs_nonneg _)
    _ = |g k| * u ^ k * (m ! : ℝ) := by ring

/-- Under `HasSignedCountExpTail g r` with `1 ≤ r`, `k ↦ (k)_m * g k` is summable. -/
theorem HasSignedCountExpTail.summable_descFactorial_mul {g : ℕ → ℝ} {r : ℝ}
    (hg : HasSignedCountExpTail g r) (hr : 1 ≤ r) (m : ℕ) :
    Summable (fun k : ℕ ↦ (k.descFactorial m : ℝ) * g k) :=
  (hg.summable_abs_descFactorial_mul hr m).of_abs

/-- Class `F₂` of signed count mass functions: real sequences with exponential tail radius strictly
greater than `2` and unit total mass `HasSum g 1`. -/
def IsSignedCountPMF (g : ℕ → ℝ) : Prop := HasSignedCountExpTail g 2 ∧ HasSum g 1

/-- Definitional unfolding of `ProbabilityTheory.IsSignedCountPMF`. -/
theorem isSignedCountPMF_def (g : ℕ → ℝ) :
    IsSignedCountPMF g = (HasSignedCountExpTail g 2 ∧ HasSum g 1) := rfl

/-- Characterization of `ProbabilityTheory.IsSignedCountPMF`. -/
@[simp, grind =]
theorem isSignedCountPMF_iff (g : ℕ → ℝ) :
    IsSignedCountPMF g ↔ HasSignedCountExpTail g 2 ∧ HasSum g 1 := Iff.rfl

/-- Every Poisson measure's singleton PMF belongs to `IsSignedCountPMF`. -/
theorem isSignedCountPMF_poissonMeasure (r : ℝ≥0) :
    IsSignedCountPMF (fun k : ℕ ↦ Po(r).real {k}) :=
  ⟨hasSignedCountExpTail_poissonMeasure r 2,
    by simpa only [poissonMeasure_real_singleton] using hasSum_one_poissonMeasure r⟩

/-- Every probability measure on `ℕ` with bounded support defines a member of `IsSignedCountPMF`. -/
theorem isSignedCountPMF_of_isProbabilityMeasure_bddSupport {μ : Measure ℕ}
    [IsProbabilityMeasure μ] {N : ℕ} (hsupp : ∀ k : ℕ, N ≤ k → μ {k} = 0) :
    IsSignedCountPMF (fun k : ℕ ↦ μ.real {k}) :=
  ⟨hasSignedCountExpTail_of_bddSupport (N := N) (fun k hk ↦ by simp [Measure.real, hsupp k hk]) 2,
    by simpa only [TauCeti.Probability.pgf_one, one_pow, mul_one, probReal_univ] using
      TauCeti.Probability.hasSum_pgf μ (t := 1) (by norm_num)⟩

end ExpTail

/-! ### Section 2: Signed Factorial Moments and Inversion -/

section FactorialMomentInversion

/-- The `m`-th falling-factorial moment of a signed count sequence `g : ℕ → ℝ`. -/
noncomputable def signedFactorialMoment (g : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑' k : ℕ, (k.descFactorial m : ℝ) * g k

/-- Definitional unfolding of `ProbabilityTheory.signedFactorialMoment`. -/
theorem signedFactorialMoment_def (g : ℕ → ℝ) (m : ℕ) :
    signedFactorialMoment g m = ∑' k : ℕ, (k.descFactorial m : ℝ) * g k := rfl

/-- The zeroth signed factorial moment of any `g ∈ F₂` equals `1`. -/
theorem signedFactorialMoment_zero_of_isSignedCountPMF {g : ℕ → ℝ} (hg : IsSignedCountPMF g) :
    signedFactorialMoment g 0 = 1 := by
  simpa [signedFactorialMoment_def] using hg.2.tsum_eq

/-- On a finite measure `μ` on `ℕ`, `signedFactorialMoment` agrees with
`ProbabilityTheory.factorialMoment` whenever the falling-factorial series is summable. -/
theorem signedFactorialMoment_eq_factorialMoment (μ : Measure ℕ) [IsFiniteMeasure μ] {m : ℕ}
    (hsum : Summable (fun k : ℕ ↦ (k.descFactorial m : ℝ) * μ.real {k})) :
    signedFactorialMoment (fun k : ℕ ↦ μ.real {k}) m =
      factorialMoment (Nat.cast : ℕ → ℝ) m μ := by
  have hint : Integrable (fun k : ℕ ↦ (k.descFactorial m : ℝ)) μ := by
    rw [← Measure.sum_smul_dirac μ]
    refine integrable_sum_dirac (fun k ↦ measure_ne_top μ {k}) (hsum.congr fun k ↦ ?_)
    simp only [measureReal_def, Real.norm_of_nonneg (Nat.cast_nonneg _), mul_comm]
  rw [factorialMoment_def]
  simp_rw [descPochhammer_eval_eq_descFactorial]
  rw [integral_countable hint, signedFactorialMoment_def]
  exact tsum_congr fun k ↦ by simp [smul_eq_mul, mul_comm]

/-- On a finite measure `μ` on `ℕ` with `HasSignedCountExpTail (fun k ↦ μ.real {k}) 1`,
`signedFactorialMoment` agrees with `ProbabilityTheory.factorialMoment`. -/
theorem signedFactorialMoment_eq_factorialMoment_of_hasSignedCountExpTail (μ : Measure ℕ)
    [IsFiniteMeasure μ] (hμ : HasSignedCountExpTail (fun k : ℕ ↦ μ.real {k}) 1) (m : ℕ) :
    signedFactorialMoment (fun k : ℕ ↦ μ.real {k}) m =
      factorialMoment (Nat.cast : ℕ → ℝ) m μ :=
  signedFactorialMoment_eq_factorialMoment μ (hμ.summable_descFactorial_mul le_rfl m)

/-- The `m`-th signed factorial moment of `exp (-lam) * lam ^ k / k!` equals `lam ^ m`. -/
theorem signedFactorialMoment_poissonWeight (lam : ℝ) (m : ℕ) :
    signedFactorialMoment (fun k : ℕ ↦ Real.exp (-lam) * lam ^ k / (k ! : ℝ)) m = lam ^ m := by
  rw [signedFactorialMoment_def]
  have heq : (fun k : ℕ ↦ (k.descFactorial m : ℝ) * (Real.exp (-lam) * lam ^ k / (k ! : ℝ))) =
      fun k : ℕ ↦ Real.exp (-lam) * lam ^ k / (k ! : ℝ) * (descPochhammer ℝ m).eval (k : ℝ) := by
    ext k; rw [descPochhammer_eval_eq_descFactorial, mul_comm]
  rw [heq, ← Polynomial.poissonFunctional_eq_tsum lam (descPochhammer ℝ m),
    Polynomial.poissonFunctional_descPochhammer]

/-- The `m`-th signed factorial moment of `Po(r)` equals `(r : ℝ) ^ m`. -/
@[simp]
theorem signedFactorialMoment_poissonMeasure (r : ℝ≥0) (m : ℕ) :
    signedFactorialMoment (fun k : ℕ ↦ Po(r).real {k}) m = (r : ℝ) ^ m := by
  simpa only [poissonMeasure_real_singleton] using signedFactorialMoment_poissonWeight (r : ℝ) m

private lemma descFactorial_div_factorials (j k r : ℕ) :
    (j.descFactorial (k + r) : ℝ) / ((k ! : ℝ) * (r ! : ℝ)) =
      (j.choose k : ℝ) * ((j - k).choose r : ℝ) := by
  have hden : (k ! : ℝ) * (r ! : ℝ) ≠ 0 := by positivity
  rw [div_eq_iff hden]
  norm_cast
  by_cases hkr : k + r ≤ j
  · have hc2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_sub_of_add_le' hkr)
    have hc1 := Nat.choose_mul_factorial_mul_factorial ((Nat.le_add_right k r).trans hkr)
    have h2 : (j - (k + r))! * (j.choose k * (j - k).choose r * (k ! * r !)) =
        (j - (k + r))! * j.descFactorial (k + r) := by
      calc (j - (k + r))! * (j.choose k * (j - k).choose r * (k ! * r !))
          = (j.choose k * k !) * ((j - k).choose r * r ! * (j - k - r)!) := by
            rw [Nat.sub_add_eq]; ring
        _ = (j.choose k * k !) * (j - k)! := by rw [hc2]
        _ = j ! := hc1
        _ = (j - (k + r))! * j.descFactorial (k + r) := (Nat.factorial_mul_descFactorial hkr).symm
    exact (Nat.mul_left_cancel (Nat.factorial_pos _) h2).symm
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hkr)]
    by_cases hk : k ≤ j
    · simp [Nat.choose_eq_zero_of_lt (show j - k < r by omega)]
    · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]

private lemma choose_mul_two_pow_le {u : ℝ} (hu : 2 < u) (j k : ℕ) :
    (j.choose k : ℝ) * (2 : ℝ) ^ (j - k) ≤ (1 / (u - 2) ^ k) * u ^ j := by
  have hu2 : 0 < u - 2 := sub_pos.mpr hu
  by_cases hkj : k ≤ j
  · have hterm := Finset.single_le_sum
      (f := fun i : ℕ ↦ (u - 2) ^ i * (2 : ℝ) ^ (j - i) * (j.choose i : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hkj))
    have hadd := add_pow (u - 2) (2 : ℝ) j
    rw [sub_add_cancel] at hadd
    rw [one_div_mul_eq_div, le_div_iff₀ (pow_pos hu2 k)]
    linarith [hterm.trans hadd.ge]
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkj), Nat.cast_zero, zero_mul]
    exact mul_nonneg (one_div_nonneg.mpr (pow_nonneg hu2.le k))
      (pow_nonneg (zero_le_two.trans hu.le) j)

private lemma summable_double_inversion {g : ℕ → ℝ} (hg : HasSignedCountExpTail g 2) (k : ℕ) :
    Summable (fun p : ℕ × ℕ ↦
      (p.2.descFactorial (k + p.1) : ℝ) / ((k ! : ℝ) * (p.1 ! : ℝ)) * |g p.2|) := by
  obtain ⟨u, hu, hsum⟩ := hg
  have hswap : Summable (fun p : ℕ × ℕ ↦
      (p.1.descFactorial (k + p.2) : ℝ) / ((k ! : ℝ) * (p.2 ! : ℝ)) * |g p.1|) := by
    rw [summable_prod_of_nonneg (fun _ ↦ by positivity)]
    refine ⟨fun j ↦ summable_of_ne_finset_zero (s := Finset.range (j + 1)) fun r hr ↦ ?_, ?_⟩
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr
        (by have := Finset.mem_range.not.mp hr; omega), Nat.cast_zero, zero_div, zero_mul]
    · have htsum : ∀ j : ℕ,
          (∑' r : ℕ, (j.descFactorial (k + r) : ℝ) / ((k ! : ℝ) * (r ! : ℝ)) * |g j|) =
            (j.choose k : ℝ) * (2 : ℝ) ^ (j - k) * |g j| := fun j ↦ by
        simp_rw [descFactorial_div_factorials]
        rw [tsum_eq_sum (s := Finset.range (j - k + 1)) fun r hr ↦ by
          simp [Nat.choose_eq_zero_of_lt (by simpa [Finset.mem_range] using hr : j - k < r)]]
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Nat.cast_sum, Nat.sum_range_choose,
          Nat.cast_pow, Nat.cast_ofNat]
      simp_rw [htsum]
      refine (hsum.mul_left (1 / (u - 2) ^ k)).of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ ?_
      calc (j.choose k : ℝ) * (2 : ℝ) ^ (j - k) * |g j|
          ≤ ((1 / (u - 2) ^ k) * u ^ j) * |g j| :=
            mul_le_mul_of_nonneg_right (choose_mul_two_pow_le hu j k) (abs_nonneg _)
        _ = (1 / (u - 2) ^ k) * (|g j| * u ^ j) := by ring
  exact (Equiv.prodComm ℕ ℕ).summable_iff.mpr hswap

private lemma enorm_signedFactorialMoment_le {g : ℕ → ℝ} (hg : HasSignedCountExpTail g 1)
    (m : ℕ) :
    ‖signedFactorialMoment g m‖ₑ ≤ ∑' k : ℕ, ENNReal.ofReal (k.descFactorial m : ℝ) * ‖g k‖ₑ := by
  have hsm := hg.summable_abs_descFactorial_mul le_rfl m
  have hsum_d : Summable (fun k : ℕ ↦ (k.descFactorial m : ℝ) * |g k|) :=
    hsm.congr fun k ↦ by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have h1 : ‖signedFactorialMoment g m‖ ≤ ∑' k : ℕ, (k.descFactorial m : ℝ) * |g k| := by
    rw [signedFactorialMoment_def]
    exact (norm_tsum_le_tsum_norm hsm).trans_eq (tsum_congr fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)])
  calc ‖signedFactorialMoment g m‖ₑ
      = ENNReal.ofReal ‖signedFactorialMoment g m‖ := by
        rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
    _ ≤ ENNReal.ofReal (∑' k : ℕ, (k.descFactorial m : ℝ) * |g k|) := ENNReal.ofReal_le_ofReal h1
    _ = ∑' k : ℕ, ENNReal.ofReal (k.descFactorial m : ℝ) * ‖g k‖ₑ := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_d]
        exact tsum_congr fun k ↦ by rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),
          Real.eNorm_eq_ofReal_abs]

/-- Under `HasSignedCountExpTail g 2`, the inversion series converges absolutely for every `k`. -/
theorem summable_inv_factorial_mul_signedFactorialMoment {g : ℕ → ℝ}
    (hg : HasSignedCountExpTail g 2) (k : ℕ) :
    Summable (fun r : ℕ ↦ (1 / ((k ! : ℝ) * (r ! : ℝ))) * |signedFactorialMoment g (k + r)|) := by
  have hrow : Summable (fun r : ℕ ↦ ∑' j : ℕ,
      (j.descFactorial (k + r) : ℝ) / ((k ! : ℝ) * (r ! : ℝ)) * |g j|) :=
    ((summable_prod_of_nonneg (fun _ ↦ by positivity)).mp (summable_double_inversion hg k)).2
  refine hrow.of_nonneg_of_le (fun _ ↦ by positivity) fun r ↦ ?_
  have hsm := hg.summable_abs_descFactorial_mul (by norm_num) (k + r)
  have h1 : |signedFactorialMoment g (k + r)| ≤
      ∑' j : ℕ, (j.descFactorial (k + r) : ℝ) * |g j| := by
    rw [signedFactorialMoment_def, ← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hsm).trans_eq (tsum_congr fun j ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)])
  calc (1 / ((k ! : ℝ) * (r ! : ℝ))) * |signedFactorialMoment g (k + r)|
      ≤ (1 / ((k ! : ℝ) * (r ! : ℝ))) * ∑' j : ℕ, (j.descFactorial (k + r) : ℝ) * |g j| :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ∑' j : ℕ, (j.descFactorial (k + r) : ℝ) / ((k ! : ℝ) * (r ! : ℝ)) * |g j| := by
        rw [← tsum_mul_left]; exact tsum_congr fun j ↦ by ring

private noncomputable def invTerm (g : ℕ → ℝ) (k r j : ℕ) : ℝ :=
  (-1 : ℝ) ^ r / ((k ! : ℝ) * (r ! : ℝ)) * ((j.descFactorial (k + r) : ℝ) * g j)

private lemma tsum_comm_prod_real {f : ℕ → ℕ → ℝ}
    (hf : Summable (fun p : ℕ × ℕ ↦ f p.1 p.2)) :
    (∑' r : ℕ, ∑' j : ℕ, f r j) = ∑' j : ℕ, ∑' r : ℕ, f r j :=
  (hf.tsum_comm' (fun _ ↦ hf.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2)
    (fun _ ↦ hf.comp_injective fun _ _ h ↦ (Prod.mk.inj h).1)).symm

private lemma tsum_invTerm_col (g : ℕ → ℝ) (k j : ℕ) :
    (∑' r : ℕ, invTerm g k r j) = if j = k then g k else 0 := by
  have hGe : ∀ r : ℕ,
      invTerm g k r j = (-1 : ℝ) ^ r * ((j - k).choose r : ℝ) * ((j.choose k : ℝ) * g j) :=
    fun r ↦ by
    rw [invTerm, ← mul_assoc ((-1 : ℝ) ^ r / ((k ! : ℝ) * (r ! : ℝ))),
      show (-1 : ℝ) ^ r / ((k ! : ℝ) * (r ! : ℝ)) * (j.descFactorial (k + r) : ℝ) =
        (-1 : ℝ) ^ r * ((j.descFactorial (k + r) : ℝ) / ((k ! : ℝ) * (r ! : ℝ))) by ring,
      descFactorial_div_factorials]
    ring
  simp_rw [hGe]
  rw [tsum_eq_sum (s := Finset.range (j - k + 1)) fun r hr ↦ by
    simp [Nat.choose_eq_zero_of_lt (by simpa [Finset.mem_range] using hr : j - k < r)],
    ← Finset.sum_mul]
  have halt : ∑ r ∈ Finset.range (j - k + 1), (-1 : ℝ) ^ r * ((j - k).choose r : ℝ) =
      if j - k = 0 then 1 else 0 := by
    have hbin := add_pow (-1 : ℝ) (1 : ℝ) (j - k)
    simp only [neg_add_cancel, one_pow, mul_one] at hbin
    rw [← hbin, zero_pow_eq]
  rw [halt]
  by_cases hjk : j = k
  · subst hjk
    simp only [Nat.sub_self, ↓reduceIte, Nat.choose_self, Nat.cast_one, one_mul]
  · by_cases hkj : k ≤ j
    · simp only [show j - k ≠ 0 by omega, ↓reduceIte, zero_mul, hjk]
    · simp only [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkj), Nat.cast_zero, zero_mul,
        mul_zero, hjk, ↓reduceIte]

/-- **Factorial-moment inversion**: for every `g : ℕ → ℝ` with `HasSignedCountExpTail g 2` and
every `k : ℕ`, the alternating series `∑' r, (-1)^r / (k! r!) * μ_{k+r}(g)` converges to `g k`. -/
theorem hasSum_signedFactorialMoment_inversion {g : ℕ → ℝ} (hg : HasSignedCountExpTail g 2)
    (k : ℕ) :
    HasSum (fun r : ℕ ↦ (-1 : ℝ) ^ r / ((k ! : ℝ) * (r ! : ℝ)) * signedFactorialMoment g (k + r))
      (g k) := by
  have hG : Summable (fun p : ℕ × ℕ ↦ invTerm g k p.1 p.2) := by
    refine Summable.of_abs ((summable_double_inversion hg k).congr fun p ↦ ?_)
    simp only [invTerm, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k ! : ℝ) * (p.1 ! : ℝ)),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p.2.descFactorial (k + p.1) : ℝ))]
    ring
  have hsum_r : Summable (fun r : ℕ ↦
      (-1 : ℝ) ^ r / ((k ! : ℝ) * (r ! : ℝ)) * signedFactorialMoment g (k + r)) := by
    refine Summable.of_abs
      ((summable_inv_factorial_mul_signedFactorialMoment hg k).congr fun r ↦ ?_)
    simp only [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k ! : ℝ) * (r ! : ℝ)), one_div]
  have hLHS : (∑' r : ℕ, ∑' j : ℕ, invTerm g k r j) =
      ∑' r : ℕ, (-1 : ℝ) ^ r / ((k ! : ℝ) * (r ! : ℝ)) * signedFactorialMoment g (k + r) :=
    tsum_congr fun r ↦ by simp only [invTerm, tsum_mul_left, signedFactorialMoment_def]
  have hsum_eq : (∑' r : ℕ, (-1 : ℝ) ^ r / ((k ! : ℝ) * (r ! : ℝ)) *
      signedFactorialMoment g (k + r)) = g k := by
    rw [← hLHS, tsum_comm_prod_real hG, tsum_congr (tsum_invTerm_col g k),
      tsum_ite_eq k (fun _ ↦ g k)]
  rw [← hsum_eq]
  exact hsum_r.hasSum

/-- Pointwise `tsum` form of factorial-moment inversion under `HasSignedCountExpTail g 2`. -/
theorem signedCount_eq_tsum_signedFactorialMoment {g : ℕ → ℝ} (hg : HasSignedCountExpTail g 2)
    (k : ℕ) :
    g k = ∑' r : ℕ, (-1 : ℝ) ^ r / ((k ! : ℝ) * (r ! : ℝ)) * signedFactorialMoment g (k + r) :=
  (hasSum_signedFactorialMoment_inversion hg k).tsum_eq.symm

private lemma sigma_fin_eq_of_fst_eq :
    ∀ {m₁ m₂ : ℕ} (_ : m₁ = m₂) (k : ℕ) (hk₁ : k < m₁ + 1) (hk₂ : k < m₂ + 1),
      (⟨m₁, ⟨k, hk₁⟩⟩ : Σ m : ℕ, Fin (m + 1)) = ⟨m₂, ⟨k, hk₂⟩⟩ := by
  rintro _ _ rfl k _ _; rfl

private noncomputable def prodAntidiagEquiv : (Σ m : ℕ, Fin (m + 1)) ≃ ℕ × ℕ where
  toFun p := (p.2.1, p.1 - p.2.1)
  invFun p := ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 p.2)⟩⟩
  left_inv p := by
    rcases p with ⟨m, ⟨k, hk⟩⟩
    exact sigma_fin_eq_of_fst_eq (Nat.add_sub_of_le (Nat.lt_succ_iff.mp hk)) k _ hk
  right_inv p := by rcases p with ⟨k, r⟩; ext <;> simp

private lemma prodAntidiagEquiv_apply (m : ℕ) (k : Fin (m + 1)) :
    prodAntidiagEquiv ⟨m, k⟩ = (k.1, m - k.1) := rfl

/-- **Weighted `ℓ¹` difference bound via factorial moments**: for `g₁, g₂` with
`HasSignedCountExpTail · 2` and any weight `h : ℕ → ℝ≥0∞`,
`∑' k, h k * ‖g₁ k - g₂ k‖ₑ ≤ ∑' m, (∑ k ≤ m, h k / (k! (m - k)!)) * ‖μ_m(g₁) - μ_m(g₂)‖ₑ`. -/
theorem tsum_mul_enorm_sub_le_of_hasSignedCountExpTail {g₁ g₂ : ℕ → ℝ}
    (hg₁ : HasSignedCountExpTail g₁ 2) (hg₂ : HasSignedCountExpTail g₂ 2) (h : ℕ → ℝ≥0∞) :
    ∑' k : ℕ, h k * ‖g₁ k - g₂ k‖ₑ ≤
      ∑' m : ℕ,
        (∑ k ∈ Finset.range (m + 1),
          h k * ENNReal.ofReal (1 / ((k ! : ℝ) * ((m - k)! : ℝ)))) *
          ‖signedFactorialMoment g₁ m - signedFactorialMoment g₂ m‖ₑ := by
  have hpoint : ∀ k : ℕ,
      h k * ‖g₁ k - g₂ k‖ₑ ≤
        ∑' r : ℕ, h k * ENNReal.ofReal (1 / ((k ! : ℝ) * (r ! : ℝ))) *
          ‖signedFactorialMoment g₁ (k + r) - signedFactorialMoment g₂ (k + r)‖ₑ := fun k ↦ by
    have hs : HasSum (fun r : ℕ ↦ (-1 : ℝ) ^ r / ((k ! : ℝ) * (r ! : ℝ)) *
        (signedFactorialMoment g₁ (k + r) - signedFactorialMoment g₂ (k + r))) (g₁ k - g₂ k) := by
      have hsub := (hasSum_signedFactorialMoment_inversion hg₁ k).sub
        (hasSum_signedFactorialMoment_inversion hg₂ k)
      have heq : (fun r : ℕ ↦
          (-1 : ℝ) ^ r / ((k ! : ℝ) * (r ! : ℝ)) * signedFactorialMoment g₁ (k + r) -
          (-1 : ℝ) ^ r / ((k ! : ℝ) * (r ! : ℝ)) * signedFactorialMoment g₂ (k + r)) =
          fun r : ℕ ↦ (-1 : ℝ) ^ r / ((k ! : ℝ) * (r ! : ℝ)) *
            (signedFactorialMoment g₁ (k + r) - signedFactorialMoment g₂ (k + r)) := by
        ext r; ring
      simpa only [← heq] using hsub
    have hsum_abs : Summable (fun r : ℕ ↦
        ‖(-1 : ℝ) ^ r / ((k ! : ℝ) * (r ! : ℝ)) *
          (signedFactorialMoment g₁ (k + r) - signedFactorialMoment g₂ (k + r))‖) := by
      refine ((summable_inv_factorial_mul_signedFactorialMoment hg₁ k).add
        (summable_inv_factorial_mul_signedFactorialMoment hg₂ k)).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun r ↦ ?_
      simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k ! : ℝ) * (r ! : ℝ)), one_div, ← mul_add]
      exact mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
    have hnorm : ‖g₁ k - g₂ k‖ ≤ ∑' r : ℕ,
        ‖(-1 : ℝ) ^ r / ((k ! : ℝ) * (r ! : ℝ)) *
          (signedFactorialMoment g₁ (k + r) - signedFactorialMoment g₂ (k + r))‖ := by
      rw [← hs.tsum_eq]; exact norm_tsum_le_tsum_norm hsum_abs
    have hen : ‖g₁ k - g₂ k‖ₑ ≤ ∑' r : ℕ,
        ENNReal.ofReal (1 / ((k ! : ℝ) * (r ! : ℝ))) *
          ‖signedFactorialMoment g₁ (k + r) - signedFactorialMoment g₂ (k + r)‖ₑ := by
      have hof : ‖g₁ k - g₂ k‖ₑ ≤ ENNReal.ofReal (∑' r : ℕ,
          ‖(-1 : ℝ) ^ r / ((k ! : ℝ) * (r ! : ℝ)) *
            (signedFactorialMoment g₁ (k + r) - signedFactorialMoment g₂ (k + r))‖) := by
        simpa only [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs] using ENNReal.ofReal_le_ofReal hnorm
      refine hof.trans_eq ?_
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum_abs]
      refine tsum_congr fun r ↦ ?_
      simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k ! : ℝ) * (r ! : ℝ)), one_div,
        ENNReal.ofReal_mul (by positivity : 0 ≤ ((k ! : ℝ) * (r ! : ℝ))⁻¹),
        ← Real.eNorm_eq_ofReal_abs]
    calc h k * ‖g₁ k - g₂ k‖ₑ
        ≤ h k * ∑' r : ℕ, ENNReal.ofReal (1 / ((k ! : ℝ) * (r ! : ℝ))) *
            ‖signedFactorialMoment g₁ (k + r) - signedFactorialMoment g₂ (k + r)‖ₑ :=
          mul_le_mul_right hen (h k)
      _ = ∑' r : ℕ, h k * ENNReal.ofReal (1 / ((k ! : ℝ) * (r ! : ℝ))) *
            ‖signedFactorialMoment g₁ (k + r) - signedFactorialMoment g₂ (k + r)‖ₑ := by
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun r ↦ by rw [mul_assoc]
  refine (tsum_le_tsum hpoint).trans_eq ?_
  let F : ℕ × ℕ → ℝ≥0∞ := fun p ↦
    h p.1 * ENNReal.ofReal (1 / ((p.1 ! : ℝ) * (p.2 ! : ℝ))) *
      ‖signedFactorialMoment g₁ (p.1 + p.2) - signedFactorialMoment g₂ (p.1 + p.2)‖ₑ
  calc (∑' k : ℕ, ∑' r : ℕ, F (k, r))
      = ∑' p : ℕ × ℕ, F p := (tsum_prod' (f := F)).symm
    _ = ∑' q : (Σ m : ℕ, Fin (m + 1)), F (prodAntidiagEquiv q) :=
        (prodAntidiagEquiv.tsum_eq F).symm
    _ = ∑' m : ℕ, ∑' k : Fin (m + 1), F (prodAntidiagEquiv ⟨m, k⟩) := tsum_sigma' _
    _ = ∑' m : ℕ, (∑ k ∈ Finset.range (m + 1),
            h k * ENNReal.ofReal (1 / ((k ! : ℝ) * ((m - k)! : ℝ)))) *
          ‖signedFactorialMoment g₁ m - signedFactorialMoment g₂ m‖ₑ := by
        refine tsum_congr fun m ↦ ?_
        simp_rw [prodAntidiagEquiv_apply]
        rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun k ↦ F (k, m - k)), Finset.sum_mul]
        exact Finset.sum_congr rfl fun k hk ↦ by
          simp [F, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

end FactorialMomentInversion

/-! ### Section 3: Total Variation, `d₂`, `d̃₂`, and Wasserstein Inequalities -/

section Distances

/-- Extended signed total variation distance on sequences `ℕ → ℝ`:
`2⁻¹ * ∑' k, ‖g₁ k - g₂ k‖ₑ`. -/
noncomputable def signedTvEDist (g₁ g₂ : ℕ → ℝ) : ℝ≥0∞ := 2⁻¹ * ∑' k : ℕ, ‖g₁ k - g₂ k‖ₑ

/-- Real-valued signed total variation distance on sequences `ℕ → ℝ`. -/
noncomputable def signedTvDist (g₁ g₂ : ℕ → ℝ) : ℝ := (signedTvEDist g₁ g₂).toReal

/-- Definitional unfolding of `ProbabilityTheory.signedTvEDist`. -/
theorem signedTvEDist_def (g₁ g₂ : ℕ → ℝ) :
    signedTvEDist g₁ g₂ = 2⁻¹ * ∑' k : ℕ, ‖g₁ k - g₂ k‖ₑ := rfl

/-- Definitional unfolding of `ProbabilityTheory.signedTvDist`. -/
theorem signedTvDist_def (g₁ g₂ : ℕ → ℝ) :
    signedTvDist g₁ g₂ = (signedTvEDist g₁ g₂).toReal := rfl

/-- Self-distance vanishes for `signedTvEDist`. -/
@[simp, grind =] theorem signedTvEDist_self (g : ℕ → ℝ) :
    signedTvEDist g g = 0 := by simp [signedTvEDist_def]

/-- Self-distance vanishes for `signedTvDist`. -/
@[simp, grind =] theorem signedTvDist_self (g : ℕ → ℝ) :
    signedTvDist g g = 0 := by simp [signedTvDist_def]

/-- Symmetry of `signedTvEDist`. -/
theorem signedTvEDist_symm (g₁ g₂ : ℕ → ℝ) :
    signedTvEDist g₁ g₂ = signedTvEDist g₂ g₁ := by simp only [signedTvEDist_def, eNorm_sub_rev]

/-- Triangle inequality for `signedTvEDist`. -/
theorem signedTvEDist_triangle (g₁ g₂ g₃ : ℕ → ℝ) :
    signedTvEDist g₁ g₃ ≤ signedTvEDist g₁ g₂ + signedTvEDist g₂ g₃ := by
  simp only [signedTvEDist_def, ← mul_add, ← tsum_add]
  refine mul_le_mul_right (tsum_le_tsum fun k ↦ ?_) _
  simpa only [sub_add_sub_cancel] using eNorm_add_le (g₁ k - g₂ k) (g₂ k - g₃ k)

/-- For finite measures `μ, ν` on `ℕ`, Mathlib's `etvDist μ ν` equals `2 * signedTvEDist`. -/
theorem etvDist_eq_two_mul_signedTvEDist (μ ν : Measure ℕ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    etvDist μ ν = 2 * signedTvEDist (fun k : ℕ ↦ μ.real {k}) (fun k : ℕ ↦ ν.real {k}) := by
  rw [etvDist_eq_tsum_enorm_singleton, signedTvEDist_def, ← mul_assoc,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- For finite measures `μ, ν` on `ℕ`, Mathlib's `tvDist μ ν` equals `2 * signedTvDist`. -/
theorem tvDist_eq_two_mul_signedTvDist (μ ν : Measure ℕ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvDist μ ν = 2 * signedTvDist (fun k : ℕ ↦ μ.real {k}) (fun k : ℕ ↦ ν.real {k}) := by
  rw [tvDist, etvDist_eq_two_mul_signedTvEDist, signedTvDist_def, ENNReal.toReal_mul,
    ENNReal.toReal_ofNat]

/-- Extended second-order factorial-moment distance `d₂(g₁, g₂)` in `[0, ∞]`. -/
noncomputable def factorialMomentEDist (g₁ g₂ : ℕ → ℝ) : ℝ≥0∞ :=
  2⁻¹ * ∑' m : ℕ, if m = 0 then 0 else
    ENNReal.ofReal ((2 : ℝ) ^ m / (m ! : ℝ)) *
      ‖signedFactorialMoment g₁ m - signedFactorialMoment g₂ m‖ₑ

/-- Real-valued factorial-moment distance `d₂(g₁, g₂)`. -/
noncomputable def factorialMomentDist (g₁ g₂ : ℕ → ℝ) : ℝ := (factorialMomentEDist g₁ g₂).toReal

/-- Definitional unfolding of `ProbabilityTheory.factorialMomentEDist`. -/
theorem factorialMomentEDist_def (g₁ g₂ : ℕ → ℝ) :
    factorialMomentEDist g₁ g₂ = 2⁻¹ * ∑' m : ℕ, if m = 0 then 0 else
      ENNReal.ofReal ((2 : ℝ) ^ m / (m ! : ℝ)) *
        ‖signedFactorialMoment g₁ m - signedFactorialMoment g₂ m‖ₑ := rfl

/-- Definitional unfolding of `ProbabilityTheory.factorialMomentDist`. -/
theorem factorialMomentDist_def (g₁ g₂ : ℕ → ℝ) :
    factorialMomentDist g₁ g₂ = (factorialMomentEDist g₁ g₂).toReal := rfl

/-- Self-distance vanishes for `factorialMomentEDist`. -/
@[simp, grind =] theorem factorialMomentEDist_self (g : ℕ → ℝ) :
    factorialMomentEDist g g = 0 := by simp [factorialMomentEDist_def]

/-- Self-distance vanishes for `factorialMomentDist`. -/
@[simp, grind =] theorem factorialMomentDist_self (g : ℕ → ℝ) :
    factorialMomentDist g g = 0 := by simp [factorialMomentDist_def]

/-- Symmetry of `factorialMomentEDist`. -/
theorem factorialMomentEDist_symm (g₁ g₂ : ℕ → ℝ) :
    factorialMomentEDist g₁ g₂ = factorialMomentEDist g₂ g₁ := by
  simp only [factorialMomentEDist_def, eNorm_sub_rev]

/-- Triangle inequality for `factorialMomentEDist`. -/
theorem factorialMomentEDist_triangle (g₁ g₂ g₃ : ℕ → ℝ) :
    factorialMomentEDist g₁ g₃ ≤ factorialMomentEDist g₁ g₂ + factorialMomentEDist g₂ g₃ := by
  simp only [factorialMomentEDist_def, ← mul_add, ← tsum_add]
  refine mul_le_mul_right (tsum_le_tsum fun m ↦ ?_) _
  split_ifs
  · simp
  · rw [← mul_add]
    refine mul_le_mul_right ?_ _
    simpa only [sub_add_sub_cancel] using eNorm_add_le
      (signedFactorialMoment g₁ m - signedFactorialMoment g₂ m)
      (signedFactorialMoment g₂ m - signedFactorialMoment g₃ m)

/-- Nonnegativity of `factorialMomentDist`. -/
theorem factorialMomentDist_nonneg (g₁ g₂ : ℕ → ℝ) : 0 ≤ factorialMomentDist g₁ g₂ :=
  ENNReal.toReal_nonneg

private lemma toReal_tsum_ite_ofReal_mul_enorm {c d : ℕ → ℝ} (hc : ∀ m, 0 ≤ c m)
    (hsum : Summable (fun m : ℕ ↦ c m * |d m|)) :
    (∑' m : ℕ, if m = 0 then (0 : ℝ≥0∞) else ENNReal.ofReal (c m) * ‖d m‖ₑ).toReal =
      ∑' m : ℕ, if m = 0 then 0 else c m * |d m| := by
  let f : ℕ → ℝ := fun m ↦ if m = 0 then 0 else c m * |d m|
  have hf_nn : ∀ m, 0 ≤ f m := fun m ↦ by
    dsimp [f]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (hc m) (abs_nonneg _)
  have hf_sum : Summable f := hsum.of_nonneg_of_le hf_nn fun m ↦ by
    dsimp [f]; split_ifs
    · exact mul_nonneg (hc m) (abs_nonneg _)
    · exact le_rfl
  have hof : (∑' m : ℕ, if m = 0 then (0 : ℝ≥0∞) else ENNReal.ofReal (c m) * ‖d m‖ₑ) =
      ENNReal.ofReal (∑' m : ℕ, f m) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hf_nn hf_sum]
    refine tsum_congr fun m ↦ ?_
    dsimp only [f]; split_ifs
    · simp
    · rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_mul (hc m)]
  rw [hof, ENNReal.toReal_ofReal (tsum_nonneg hf_nn)]

/-- Real series representation of `factorialMomentDist` under summability. -/
theorem factorialMomentDist_eq_tsum_of_summable {g₁ g₂ : ℕ → ℝ}
    (hsum : Summable (fun m : ℕ ↦
      (2 : ℝ) ^ m / (m ! : ℝ) * |signedFactorialMoment g₁ m - signedFactorialMoment g₂ m|)) :
    factorialMomentDist g₁ g₂ =
      2⁻¹ * ∑' m : ℕ, if m = 0 then 0 else
        (2 : ℝ) ^ m / (m ! : ℝ) * |signedFactorialMoment g₁ m - signedFactorialMoment g₂ m| := by
  rw [factorialMomentDist_def, factorialMomentEDist_def, ENNReal.toReal_mul,
    show (2⁻¹ : ℝ≥0∞).toReal = 2⁻¹ by norm_num,
    toReal_tsum_ite_ofReal_mul_enorm (fun _ ↦ by positivity) hsum]

private lemma tsum_enorm_two_pow_div_factorial_mul_le_of_expTail_three {g : ℕ → ℝ}
    (hg : HasSignedCountExpTail g 3) :
    (∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ m / (m ! : ℝ)) * ‖signedFactorialMoment g m‖ₑ) ≤
      ENNReal.ofReal (∑' k : ℕ, |g k| * (3 : ℝ) ^ k) := by
  have hg1 : HasSignedCountExpTail g 1 := hasSignedCountExpTail_mono hg (by norm_num)
  obtain ⟨u, hu, hsum_u⟩ := hg
  have hsum3 : Summable (fun k : ℕ ↦ |g k| * (3 : ℝ) ^ k) :=
    summable_abs_mul_pow_le zero_le_three hu.le hsum_u
  have hm_bound : ∀ m : ℕ,
      ENNReal.ofReal ((2 : ℝ) ^ m / (m ! : ℝ)) * ‖signedFactorialMoment g m‖ₑ ≤
        ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ m * (k.choose m : ℝ)) * ‖g k‖ₑ := fun m ↦ by
    calc ENNReal.ofReal ((2 : ℝ) ^ m / (m ! : ℝ)) * ‖signedFactorialMoment g m‖ₑ
        ≤ ENNReal.ofReal ((2 : ℝ) ^ m / (m ! : ℝ)) *
            ∑' k : ℕ, ENNReal.ofReal (k.descFactorial m : ℝ) * ‖g k‖ₑ :=
          mul_le_mul_right (enorm_signedFactorialMoment_le hg1 m) _
      _ = ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ m * (k.choose m : ℝ)) * ‖g k‖ₑ := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun k ↦ ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
          field_simp [Nat.cast_ne_zero.mpr m.factorial_ne_zero]
  calc (∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ m / (m ! : ℝ)) * ‖signedFactorialMoment g m‖ₑ)
      ≤ ∑' m : ℕ, ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ m * (k.choose m : ℝ)) * ‖g k‖ₑ :=
        tsum_le_tsum hm_bound
    _ = ∑' k : ℕ, (∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ m * (k.choose m : ℝ))) * ‖g k‖ₑ := by
        rw [tsum_comm]
        exact tsum_congr fun k ↦ by rw [← ENNReal.tsum_mul_right]
    _ = ∑' k : ℕ, ENNReal.ofReal (|g k| * (3 : ℝ) ^ k) := by
        refine tsum_congr fun k ↦ ?_
        have hfin : (∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ m * (k.choose m : ℝ))) =
            ENNReal.ofReal ((3 : ℝ) ^ k) := by
          rw [tsum_eq_sum (s := Finset.range (k + 1)) fun m hm ↦ by
            simp [Nat.choose_eq_zero_of_lt (by simpa [Finset.mem_range] using hm : k < m)],
            ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
          congr 1
          have hadd := add_pow (2 : ℝ) (1 : ℝ) k
          norm_num at hadd
          simpa [mul_comm] using hadd.symm
        rw [hfin, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity), mul_comm]
    _ = ENNReal.ofReal (∑' k : ℕ, |g k| * (3 : ℝ) ^ k) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum3).symm

/-- Finiteness of `factorialMomentEDist g₁ g₂` when both sequences have exponential tail radius
strictly greater than `3`. -/
theorem factorialMomentEDist_ne_top_of_hasSignedCountExpTail_three {g₁ g₂ : ℕ → ℝ}
    (hg₁ : HasSignedCountExpTail g₁ 3) (hg₂ : HasSignedCountExpTail g₂ 3) :
    factorialMomentEDist g₁ g₂ ≠ ⊤ := by
  have hle : factorialMomentEDist g₁ g₂ ≤
      2⁻¹ * (ENNReal.ofReal (∑' k : ℕ, |g₁ k| * (3 : ℝ) ^ k) +
        ENNReal.ofReal (∑' k : ℕ, |g₂ k| * (3 : ℝ) ^ k)) := by
    rw [factorialMomentEDist_def]
    refine mul_le_mul_right ?_ _
    calc (∑' m : ℕ, if m = 0 then 0 else
            ENNReal.ofReal ((2 : ℝ) ^ m / (m ! : ℝ)) *
              ‖signedFactorialMoment g₁ m - signedFactorialMoment g₂ m‖ₑ)
        ≤ ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ m / (m ! : ℝ)) *
            (‖signedFactorialMoment g₁ m‖ₑ + ‖signedFactorialMoment g₂ m‖ₑ) := by
          refine tsum_le_tsum fun m ↦ ?_
          split_ifs
          · simp
          · exact mul_le_mul_right eNorm_sub_le _
      _ = (∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ m / (m ! : ℝ)) * ‖signedFactorialMoment g₁ m‖ₑ) +
            (∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ m / (m ! : ℝ)) *
              ‖signedFactorialMoment g₂ m‖ₑ) := by
          simp_rw [mul_add]; exact tsum_add
      _ ≤ ENNReal.ofReal (∑' k : ℕ, |g₁ k| * (3 : ℝ) ^ k) +
            ENNReal.ofReal (∑' k : ℕ, |g₂ k| * (3 : ℝ) ^ k) :=
          add_le_add (tsum_enorm_two_pow_div_factorial_mul_le_of_expTail_three hg₁)
            (tsum_enorm_two_pow_div_factorial_mul_le_of_expTail_three hg₂)
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr ⟨by simp, by simp⟩)) hle

/-- **Total variation control via `d₂`**: for all `g₁, g₂ ∈ F₂`,
`signedTvEDist g₁ g₂ ≤ factorialMomentEDist g₁ g₂` in `[0, ∞]`. -/
theorem signedTvEDist_le_factorialMomentEDist {g₁ g₂ : ℕ → ℝ}
    (hg₁ : IsSignedCountPMF g₁) (hg₂ : IsSignedCountPMF g₂) :
    signedTvEDist g₁ g₂ ≤ factorialMomentEDist g₁ g₂ := by
  rw [signedTvEDist_def, factorialMomentEDist_def]
  refine mul_le_mul_right ?_ _
  have hmain := tsum_mul_enorm_sub_le_of_hasSignedCountExpTail hg₁.1 hg₂.1 (fun _ ↦ 1)
  simp only [one_mul] at hmain
  refine hmain.trans (tsum_le_tsum fun m ↦ ?_)
  rcases eq_or_ne m 0 with rfl | hm
  · simp [signedFactorialMoment_zero_of_isSignedCountPMF hg₁,
      signedFactorialMoment_zero_of_isSignedCountPMF hg₂]
  · rw [ite_eq_right hm]
    refine mul_le_mul_left ?_ _
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    have hterm : ∀ k ∈ Finset.range (m + 1),
        1 / ((k ! : ℝ) * ((m - k)! : ℝ)) = (m.choose k : ℝ) / (m ! : ℝ) := fun k hk ↦ by
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hfac : (m.choose k : ℝ) * ((k ! : ℝ) * ((m - k)! : ℝ)) = (m ! : ℝ) := by
        exact_mod_cast (by rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hkm)
      rw [div_eq_div_iff (by positivity) (by positivity)]
      linarith
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Nat.cast_sum, Nat.sum_range_choose,
      Nat.cast_pow, Nat.cast_ofNat]

/-- Real-valued total variation control `signedTvDist ≤ factorialMomentDist` when
`factorialMomentEDist ≠ ⊤`. -/
theorem signedTvDist_le_factorialMomentDist {g₁ g₂ : ℕ → ℝ}
    (hg₁ : IsSignedCountPMF g₁) (hg₂ : IsSignedCountPMF g₂)
    (hfin : factorialMomentEDist g₁ g₂ ≠ ⊤) :
    signedTvDist g₁ g₂ ≤ factorialMomentDist g₁ g₂ :=
  ENNReal.toReal_mono hfin (signedTvEDist_le_factorialMomentEDist hg₁ hg₂)

/-- Real-valued total variation control `signedTvDist ≤ factorialMomentDist` when both sequences
have exponential tail radius strictly greater than `3` and total mass `1`. -/
theorem signedTvDist_le_factorialMomentDist_of_hasSignedCountExpTail_three {g₁ g₂ : ℕ → ℝ}
    (hg₁ : HasSignedCountExpTail g₁ 3) (hg₂ : HasSignedCountExpTail g₂ 3)
    (hsum₁ : HasSum g₁ 1) (hsum₂ : HasSum g₂ 1) :
    signedTvDist g₁ g₂ ≤ factorialMomentDist g₁ g₂ :=
  signedTvDist_le_factorialMomentDist ⟨hasSignedCountExpTail_mono hg₁ (by norm_num), hsum₁⟩
    ⟨hasSignedCountExpTail_mono hg₂ (by norm_num), hsum₂⟩
    (factorialMomentEDist_ne_top_of_hasSignedCountExpTail_three hg₁ hg₂)

/-- Sharpness witness for `factorialMomentEDist` on `F₂`: the geometric PMF
`g₁ k = (7 / 12) * (5 / 12) ^ k` and Dirac PMF `g₂ = Pi.single 0 1` both belong to `F₂`, yet
`factorialMomentEDist g₁ g₂ = ⊤`. -/
theorem exists_isSignedCountPMF_factorialMomentEDist_eq_top :
    ∃ g₁ g₂ : ℕ → ℝ,
      g₁ = (fun k : ℕ ↦ (7 / 12 : ℝ) * (5 / 12 : ℝ) ^ k) ∧
      g₂ = Pi.single 0 (1 : ℝ) ∧
      IsSignedCountPMF g₁ ∧ IsSignedCountPMF g₂ ∧ factorialMomentEDist g₁ g₂ = ⊤ := by
  let g₁ : ℕ → ℝ := fun k ↦ (7 / 12 : ℝ) * (5 / 12 : ℝ) ^ k
  let g₂ : ℕ → ℝ := Pi.single 0 (1 : ℝ)
  have hg₁_tail : HasSignedCountExpTail g₁ 2 := by
    refine ⟨11 / 5, by norm_num, ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 11 / 12)
      (by norm_num)).mul_left (7 / 12 : ℝ)).congr fun k ↦ ?_⟩
    rw [abs_of_nonneg (by positivity), mul_assoc, ← mul_pow]; norm_num
  have hg₁_sum : HasSum g₁ 1 := by
    simpa only [show (7 / 12 : ℝ) * (1 - 5 / 12)⁻¹ = 1 by norm_num] using
      (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 5 / 12) (by norm_num)).mul_left
        (7 / 12 : ℝ)
  have hg₂_pmf : IsSignedCountPMF g₂ :=
    ⟨hasSignedCountExpTail_of_bddSupport (N := 1) (fun k hk ↦ by simp [g₂, show k ≠ 0 by omega]) 2,
      hasSum_pi_single 0 1⟩
  have hmom2 : ∀ m : ℕ, 1 ≤ m → signedFactorialMoment g₂ m = 0 := fun m hm ↦ by
    rw [signedFactorialMoment_def, ← tsum_zero (α := ℝ)]
    refine tsum_congr fun k ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hm, Nat.cast_zero, zero_mul]
    · simp [g₂, hk]
  have hmom1 : ∀ m : ℕ, signedFactorialMoment g₁ m = (m ! : ℝ) * (5 / 7 : ℝ) ^ m := fun m ↦ by
    rw [signedFactorialMoment_def]
    simp_rw [g₁, mul_left_comm _ (7 / 12 : ℝ), tsum_mul_left,
      tsum_descFactorial_mul_geometric_of_norm_lt_one m (by norm_num : ‖(5 / 12 : ℝ)‖ < 1)]
    have hpow : (1 - (5 / 12 : ℝ)) ^ (m + 1) = (7 / 12 : ℝ) * (7 / 12 : ℝ) ^ m := by
      rw [pow_succ']; norm_num
    have hratio : (5 / 12 : ℝ) ^ m * ((7 / 12 : ℝ) ^ m)⁻¹ = (5 / 7 : ℝ) ^ m := by
      rw [← inv_pow, ← mul_pow]; norm_num
    rw [hpow]
    calc (7 / 12 : ℝ) * ((m ! : ℝ) * (5 / 12) ^ m / ((7 / 12 : ℝ) * (7 / 12 : ℝ) ^ m))
        = (m ! : ℝ) * ((5 / 12 : ℝ) ^ m * ((7 / 12 : ℝ) ^ m)⁻¹) := by ring
      _ = (m ! : ℝ) * (5 / 7 : ℝ) ^ m := by rw [hratio]
  have htop : factorialMomentEDist g₁ g₂ = ⊤ := by
    by_contra hne
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hne
    have hterm : ∀ m ∈ Finset.Icc 1 (2 * N), (1 : ℝ≥0∞) ≤
        if m = 0 then 0 else ENNReal.ofReal ((2 : ℝ) ^ m / (m ! : ℝ)) *
          ‖signedFactorialMoment g₁ m - signedFactorialMoment g₂ m‖ₑ := fun m hm ↦ by
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      rw [ite_eq_right (by omega), hmom1 m, hmom2 m hm1, sub_zero, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (1 : ℝ) ≤ (10 / 7 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        _ = (2 : ℝ) ^ m / (m ! : ℝ) * ((m ! : ℝ) * (5 / 7 : ℝ) ^ m) := by
            rw [show (10 / 7 : ℝ) = 2 * (5 / 7) by norm_num, mul_pow]
            field_simp [Nat.cast_ne_zero.mpr m.factorial_ne_zero]
    have hsum_ge : ((2 * N : ℕ) : ℝ≥0∞) ≤ ∑' m : ℕ, if m = 0 then 0 else
        ENNReal.ofReal ((2 : ℝ) ^ m / (m ! : ℝ)) *
          ‖signedFactorialMoment g₁ m - signedFactorialMoment g₂ m‖ₑ := by
      have hcard : ((2 * N : ℕ) : ℝ≥0∞) = ∑ _m ∈ Finset.Icc 1 (2 * N), (1 : ℝ≥0∞) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      rw [hcard]
      exact (Finset.sum_le_sum hterm).trans (sum_le_tsum _)
    have hle : (N : ℝ≥0∞) ≤ factorialMomentEDist g₁ g₂ := by
      rw [factorialMomentEDist_def]
      calc (N : ℝ≥0∞) = 2⁻¹ * ((2 * N : ℕ) : ℝ≥0∞) := by
            rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc,
              ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
        _ ≤ factorialMomentEDist g₁ g₂ := mul_le_mul_right hsum_ge _
    exact (not_le_of_gt hN) hle
  exact ⟨g₁, g₂, rfl, rfl, ⟨hg₁_tail, hg₁_sum⟩, hg₂_pmf, htop⟩

/-- Extended first-order Wasserstein factorial-moment distance `d̃₂(g₁, g₂)` in `[0, ∞]`. -/
noncomputable def wassersteinFactorialMomentEDist (g₁ g₂ : ℕ → ℝ) : ℝ≥0∞ :=
  ∑' m : ℕ, if m = 0 then 0 else
    ENNReal.ofReal ((2 : ℝ) ^ (m - 1) / ((m - 1)! : ℝ)) *
      ‖signedFactorialMoment g₁ m - signedFactorialMoment g₂ m‖ₑ

/-- Real-valued first-order Wasserstein factorial-moment distance `d̃₂(g₁, g₂)`. -/
noncomputable def wassersteinFactorialMomentDist (g₁ g₂ : ℕ → ℝ) : ℝ :=
  (wassersteinFactorialMomentEDist g₁ g₂).toReal

/-- Definitional unfolding of `ProbabilityTheory.wassersteinFactorialMomentEDist`. -/
theorem wassersteinFactorialMomentEDist_def (g₁ g₂ : ℕ → ℝ) :
    wassersteinFactorialMomentEDist g₁ g₂ =
      ∑' m : ℕ, if m = 0 then 0 else
        ENNReal.ofReal ((2 : ℝ) ^ (m - 1) / ((m - 1)! : ℝ)) *
          ‖signedFactorialMoment g₁ m - signedFactorialMoment g₂ m‖ₑ := rfl

/-- Definitional unfolding of `ProbabilityTheory.wassersteinFactorialMomentDist`. -/
theorem wassersteinFactorialMomentDist_def (g₁ g₂ : ℕ → ℝ) :
    wassersteinFactorialMomentDist g₁ g₂ = (wassersteinFactorialMomentEDist g₁ g₂).toReal := rfl

/-- Self-distance vanishes for `wassersteinFactorialMomentEDist`. -/
@[simp, grind =] theorem wassersteinFactorialMomentEDist_self (g : ℕ → ℝ) :
    wassersteinFactorialMomentEDist g g = 0 := by simp [wassersteinFactorialMomentEDist_def]

/-- Self-distance vanishes for `wassersteinFactorialMomentDist`. -/
@[simp, grind =] theorem wassersteinFactorialMomentDist_self (g : ℕ → ℝ) :
    wassersteinFactorialMomentDist g g = 0 := by simp [wassersteinFactorialMomentDist_def]

/-- Real series representation of `wassersteinFactorialMomentDist` under summability. -/
theorem wassersteinFactorialMomentDist_eq_tsum_of_summable {g₁ g₂ : ℕ → ℝ}
    (hsum : Summable (fun m : ℕ ↦
      (2 : ℝ) ^ (m - 1) / ((m - 1)! : ℝ) *
        |signedFactorialMoment g₁ m - signedFactorialMoment g₂ m|)) :
    wassersteinFactorialMomentDist g₁ g₂ =
      ∑' m : ℕ, if m = 0 then 0 else
        (2 : ℝ) ^ (m - 1) / ((m - 1)! : ℝ) *
          |signedFactorialMoment g₁ m - signedFactorialMoment g₂ m| := by
  rw [wassersteinFactorialMomentDist_def, wassersteinFactorialMomentEDist_def,
    toReal_tsum_ite_ofReal_mul_enorm (fun _ ↦ by positivity) hsum]

private lemma tsum_ite_zero_eq_tsum_succ (f : ℕ → ℝ≥0∞) :
    (∑' m : ℕ, if m = 0 then 0 else f m) = ∑' m : ℕ, f (m + 1) := by
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  simp

private lemma tsum_enorm_wasserstein_coeff_mul_le_of_expTail_three {g : ℕ → ℝ}
    (hg : HasSignedCountExpTail g 3) :
    (∑' m : ℕ, if m = 0 then 0 else
      ENNReal.ofReal ((2 : ℝ) ^ (m - 1) / ((m - 1)! : ℝ)) * ‖signedFactorialMoment g m‖ₑ) ≠ ⊤ := by
  have hg1 : HasSignedCountExpTail g 1 := hasSignedCountExpTail_mono hg (by norm_num)
  obtain ⟨u, hu, hsum_u⟩ := hg
  let δ : ℝ := u - 3
  have hδ : 0 < δ := sub_pos.mpr hu
  have hk_bound : ∀ k : ℕ, (k : ℝ) * (3 : ℝ) ^ (k - 1) ≤ δ⁻¹ * u ^ k := fun k ↦ by
    cases k with
    | zero => simp only [Nat.cast_zero, zero_mul, pow_zero, mul_one]; positivity
    | succ k' =>
      have hterm := Finset.single_le_sum
        (f := fun j : ℕ ↦ δ ^ j * (3 : ℝ) ^ (k' + 1 - j) * ((k' + 1).choose j : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by omega : 1 < k' + 2))
      have hadd := add_pow δ (3 : ℝ) (k' + 1)
      simp only [δ, sub_add_cancel] at hadd
      have h1 : ((k' + 1 : ℕ) : ℝ) * δ * (3 : ℝ) ^ k' ≤ u ^ (k' + 1) := by
        simpa [Nat.choose_one_right, pow_one, Nat.add_sub_cancel, mul_comm, mul_left_comm] using
          hterm.trans hadd.ge
      rw [Nat.add_sub_cancel, mul_comm δ⁻¹, ← div_eq_mul_inv, le_div_iff₀ hδ]
      linarith
  have hm_bound : ∀ m' : ℕ,
      ENNReal.ofReal ((2 : ℝ) ^ m' / (m' ! : ℝ)) * ‖signedFactorialMoment g (m' + 1)‖ₑ ≤
        ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ m' * (k : ℝ) * ((k - 1).choose m' : ℝ)) * ‖g k‖ₑ :=
    fun m' ↦ by
    calc ENNReal.ofReal ((2 : ℝ) ^ m' / (m' ! : ℝ)) * ‖signedFactorialMoment g (m' + 1)‖ₑ
        ≤ ENNReal.ofReal ((2 : ℝ) ^ m' / (m' ! : ℝ)) *
            ∑' k : ℕ, ENNReal.ofReal (k.descFactorial (m' + 1) : ℝ) * ‖g k‖ₑ :=
          mul_le_mul_right (enorm_signedFactorialMoment_le hg1 (m' + 1)) _
      _ = ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ m' * (k : ℝ) * ((k - 1).choose m' : ℝ)) * ‖g k‖ₑ := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun k ↦ ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          cases k with
          | zero => simp
          | succ k' =>
            rw [Nat.succ_descFactorial_succ, Nat.descFactorial_eq_factorial_mul_choose,
              Nat.add_sub_cancel]
            push_cast
            field_simp [Nat.cast_ne_zero.mpr m'.factorial_ne_zero]
  have hsum_top :
      (∑' m : ℕ, if m = 0 then (0 : ℝ≥0∞) else
        ENNReal.ofReal ((2 : ℝ) ^ (m - 1) / ((m - 1)! : ℝ)) * ‖signedFactorialMoment g m‖ₑ) ≤
        ENNReal.ofReal (∑' k : ℕ, δ⁻¹ * (|g k| * u ^ k)) := by
    rw [tsum_ite_zero_eq_tsum_succ (fun m ↦
      ENNReal.ofReal ((2 : ℝ) ^ (m - 1) / ((m - 1)! : ℝ)) * ‖signedFactorialMoment g m‖ₑ)]
    simp only [Nat.add_sub_cancel]
    calc (∑' m' : ℕ, ENNReal.ofReal ((2 : ℝ) ^ m' / (m' ! : ℝ)) *
            ‖signedFactorialMoment g (m' + 1)‖ₑ)
        ≤ ∑' m' : ℕ, ∑' k : ℕ,
            ENNReal.ofReal ((2 : ℝ) ^ m' * (k : ℝ) * ((k - 1).choose m' : ℝ)) * ‖g k‖ₑ :=
          tsum_le_tsum hm_bound
      _ = ∑' k : ℕ, (∑' m' : ℕ,
            ENNReal.ofReal ((2 : ℝ) ^ m' * (k : ℝ) * ((k - 1).choose m' : ℝ))) * ‖g k‖ₑ := by
          rw [tsum_comm]
          exact tsum_congr fun k ↦ by rw [← ENNReal.tsum_mul_right]
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (δ⁻¹ * (|g k| * u ^ k)) := by
          refine tsum_le_tsum fun k ↦ ?_
          cases k with
          | zero => simp
          | succ k' =>
            have hfin : (∑' m' : ℕ, ENNReal.ofReal
                ((2 : ℝ) ^ m' * ((k' + 1 : ℕ) : ℝ) * (k'.choose m' : ℝ))) =
                ENNReal.ofReal (((k' + 1 : ℕ) : ℝ) * (3 : ℝ) ^ k') := by
              rw [tsum_eq_sum (s := Finset.range (k' + 1)) fun m' hm' ↦ by
                simp [Nat.choose_eq_zero_of_lt (by simpa [Finset.mem_range] using hm' : k' < m')],
                ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
              congr 1
              have hadd := add_pow (2 : ℝ) (1 : ℝ) k'
              norm_num at hadd
              calc ∑ m' ∈ Finset.range (k' + 1),
                    (2 : ℝ) ^ m' * ((k' + 1 : ℕ) : ℝ) * (k'.choose m' : ℝ)
                  = ((k' + 1 : ℕ) : ℝ) *
                      ∑ m' ∈ Finset.range (k' + 1), (2 : ℝ) ^ m' * (k'.choose m' : ℝ) := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
                _ = ((k' + 1 : ℕ) : ℝ) * (3 : ℝ) ^ k' := by rw [← hadd]
            simp only [Nat.add_sub_cancel]
            rw [hfin, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hkk := hk_bound (k' + 1)
            rw [Nat.add_sub_cancel] at hkk
            calc ((k' + 1 : ℕ) : ℝ) * (3 : ℝ) ^ k' * |g (k' + 1)|
                ≤ (δ⁻¹ * u ^ (k' + 1)) * |g (k' + 1)| :=
                  mul_le_mul_of_nonneg_right hkk (abs_nonneg _)
              _ = δ⁻¹ * (|g (k' + 1)| * u ^ (k' + 1)) := by ring
      _ = ENNReal.ofReal (∑' k : ℕ, δ⁻¹ * (|g k| * u ^ k)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by
            have hu0 : 0 ≤ u := zero_le_three.trans hu.le; positivity)
            (hsum_u.mul_left δ⁻¹)).symm
  exact ne_top_of_le_ne_top (by simp) hsum_top

/-- Finiteness of `wassersteinFactorialMomentEDist g₁ g₂` when both sequences have exponential tail
radius strictly greater than `3`. -/
theorem wassersteinFactorialMomentEDist_ne_top_of_hasSignedCountExpTail_three {g₁ g₂ : ℕ → ℝ}
    (hg₁ : HasSignedCountExpTail g₁ 3) (hg₂ : HasSignedCountExpTail g₂ 3) :
    wassersteinFactorialMomentEDist g₁ g₂ ≠ ⊤ := by
  have hle : wassersteinFactorialMomentEDist g₁ g₂ ≤
      (∑' m : ℕ, if m = 0 then 0 else
        ENNReal.ofReal ((2 : ℝ) ^ (m - 1) / ((m - 1)! : ℝ)) * ‖signedFactorialMoment g₁ m‖ₑ) +
      (∑' m : ℕ, if m = 0 then 0 else
        ENNReal.ofReal ((2 : ℝ) ^ (m - 1) / ((m - 1)! : ℝ)) * ‖signedFactorialMoment g₂ m‖ₑ) := by
    rw [wassersteinFactorialMomentEDist_def, ← tsum_add]
    refine tsum_le_tsum fun m ↦ ?_
    split_ifs
    · simp
    · rw [← mul_add]; exact mul_le_mul_right eNorm_sub_le _
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨tsum_enorm_wasserstein_coeff_mul_le_of_expTail_three hg₁,
      tsum_enorm_wasserstein_coeff_mul_le_of_expTail_three hg₂⟩) hle

private lemma map_natCast_measureReal_Iic (μ : Measure ℕ) (s : ℝ) :
    (μ.map (Nat.cast : ℕ → ℝ)).real (Set.Iic s) = μ.real ((Nat.cast : ℕ → ℝ) ⁻¹' Set.Iic s) := by
  rw [measureReal_def, Measure.map_apply (Measurable.of_discrete) measurableSet_Iic,
    ← measureReal_def]

private lemma cdf_map_natCast_eq_one_sub_measureReal_Ici {μ : Measure ℕ}
    [IsProbabilityMeasure μ] {m : ℕ} {s : ℝ} (hs : s ∈ Set.Ico (m : ℝ) ((m : ℝ) + 1)) :
    cdf (μ.map (Nat.cast : ℕ → ℝ)) s = 1 - μ.real (Set.Ici (m + 1)) := by
  have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' Set.Iic s = Set.Iic m := by
    ext k; simp only [Set.mem_preimage, Set.mem_Iic]
    exact ⟨fun hk ↦ Nat.lt_succ_iff.mp (by exact_mod_cast hk.trans_lt hs.2),
      fun hk ↦ (Nat.cast_le.mpr hk).trans hs.1⟩
  rw [cdf_eq_real, map_natCast_measureReal_Iic, hpre]
  have hdisj : Disjoint (Set.Iic m) (Set.Ici (m + 1)) := by
    rw [Set.disjoint_left]; intro k hk1 hk2; simp only [Set.mem_Iic, Set.mem_Ici] at hk1 hk2; omega
  have huniv : Set.Iic m ∪ Set.Ici (m + 1) = Set.univ := by
    ext k; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_univ, iff_true]; omega
  have hadd := measureReal_union hdisj measurableSet_Ici (measure_ne_top μ _) (measure_ne_top μ _)
  rw [huniv, probReal_univ] at hadd
  linarith

private lemma measureReal_Ici_eq_tsum (μ : Measure ℕ) [IsFiniteMeasure μ] (n : ℕ) :
    μ.real (Set.Ici n) = ∑' k : ℕ, if n ≤ k then μ.real {k} else 0 := by
  have hint : Integrable (Set.indicator (Set.Ici n) (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ici
  rw [← integral_indicator_one measurableSet_Ici, show (1 : ℕ → ℝ) = fun _ ↦ 1 from rfl,
    integral_countable hint]
  exact tsum_congr fun k ↦ by by_cases hk : n ≤ k <;> simp [hk, smul_eq_mul]

/-- **1-Wasserstein control via `d̃₂`**: for probability measures `μ, ν` on `ℕ` whose point-mass
functions have exponential tail radius strictly greater than `2`,
`W₁(μ.map Nat.cast, ν.map Nat.cast) ≤ wassersteinFactorialMomentEDist (μ.real {·}) (ν.real {·})`. -/
theorem wassersteinEDist_one_map_natCast_le_wassersteinFactorialMomentEDist
    {μ ν : Measure ℕ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasSignedCountExpTail (fun k : ℕ ↦ μ.real {k}) 2)
    (hν : HasSignedCountExpTail (fun k : ℕ ↦ ν.real {k}) 2) :
    TauCeti.wassersteinEDist 1 (μ.map (Nat.cast : ℕ → ℝ)) (ν.map (Nat.cast : ℕ → ℝ)) ≤
      wassersteinFactorialMomentEDist (fun k : ℕ ↦ μ.real {k}) (fun k : ℕ ↦ ν.real {k}) := by
  rw [TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub]
  have hzero_neg : ∀ s ∈ Set.Iio (0 : ℝ),
      ‖cdf (μ.map (Nat.cast : ℕ → ℝ)) s - cdf (ν.map (Nat.cast : ℕ → ℝ)) s‖ₑ = 0 := fun s hs ↦ by
    have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' Set.Iic s = ∅ := by
      ext k; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact hs.trans_le (Nat.cast_nonneg k)
    simp [cdf_eq_real, map_natCast_measureReal_Iic, hpre]
  have hdisj : Pairwise fun m n : ℕ ↦
      Disjoint (Set.Ico (m : ℝ) ((m : ℝ) + 1)) (Set.Ico (n : ℝ) ((n : ℝ) + 1)) := by
    intro m n hmn; rw [Set.disjoint_left]; intro x hxm hxn
    have h1 : n < m + 1 := by exact_mod_cast hxn.1.trans_lt hxm.2
    have h2 : m < n + 1 := by exact_mod_cast hxm.1.trans_lt hxn.2
    exact hmn (by omega)
  have hunion : Set.Ici (0 : ℝ) = ⋃ m : ℕ, Set.Ico (m : ℝ) ((m : ℝ) + 1) := by
    ext x; simp only [Set.mem_Ici, Set.mem_iUnion, Set.mem_Ico]
    exact ⟨fun hx ↦ ⟨⌊x⌋₊, Nat.floor_le hx, Nat.lt_floor_add_one x⟩,
      fun ⟨m, hm1, _⟩ ↦ (Nat.cast_nonneg m).trans hm1⟩
  have hsplit_univ :
      (∫⁻ s : ℝ, ‖cdf (μ.map (Nat.cast : ℕ → ℝ)) s - cdf (ν.map (Nat.cast : ℕ → ℝ)) s‖ₑ) =
        ∑' m : ℕ, ‖μ.real (Set.Ici (m + 1)) - ν.real (Set.Ici (m + 1))‖ₑ := by
    have huniv : (Set.univ : Set ℝ) = Set.Iio 0 ∪ Set.Ici 0 := (Set.Iio_union_Ici).symm
    have hdisj0 : Disjoint (Set.Iio (0 : ℝ)) (Set.Ici 0) := by
      rw [Set.disjoint_left]; intro x hx1 hx2; exact (not_le_of_gt hx1) hx2
    rw [← setLIntegral_univ, huniv, lintegral_union measurableSet_Ici hdisj0,
      setLIntegral_congr_fun measurableSet_Iio hzero_neg, lintegral_zero, zero_add, hunion,
      lintegral_iUnion (fun _ ↦ measurableSet_Ico) hdisj]
    refine tsum_congr fun m ↦ ?_
    have hcongr : ∀ s ∈ Set.Ico (m : ℝ) ((m : ℝ) + 1),
        ‖cdf (μ.map (Nat.cast : ℕ → ℝ)) s - cdf (ν.map (Nat.cast : ℕ → ℝ)) s‖ₑ =
          ‖μ.real (Set.Ici (m + 1)) - ν.real (Set.Ici (m + 1))‖ₑ := fun s hs ↦ by
      rw [cdf_map_natCast_eq_one_sub_measureReal_Ici hs,
        cdf_map_natCast_eq_one_sub_measureReal_Ici hs,
        show (1 - μ.real (Set.Ici (m + 1))) - (1 - ν.real (Set.Ici (m + 1))) =
          -(μ.real (Set.Ici (m + 1)) - ν.real (Set.Ici (m + 1))) by ring, eNorm_neg]
    rw [setLIntegral_congr_fun measurableSet_Ico hcongr, setLIntegral_const, Real.volume_Ico,
      show ((m : ℝ) + 1) - (m : ℝ) = 1 by ring, ENNReal.ofReal_one, mul_one]
  have htail_le : ∀ m : ℕ,
      ‖μ.real (Set.Ici (m + 1)) - ν.real (Set.Ici (m + 1))‖ₑ ≤
        ∑' k : ℕ, if m + 1 ≤ k then ‖μ.real {k} - ν.real {k}‖ₑ else 0 := fun m ↦ by
    have hsm1 : Summable (fun k : ℕ ↦ if m + 1 ≤ k then μ.real {k} else 0) :=
      (hμ.summable (by norm_num)).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        fun k ↦ by split_ifs <;> [exact le_rfl; exact measureReal_nonneg]
    have hsm2 : Summable (fun k : ℕ ↦ if m + 1 ≤ k then ν.real {k} else 0) :=
      (hν.summable (by norm_num)).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        fun k ↦ by split_ifs <;> [exact le_rfl; exact measureReal_nonneg]
    have hsm_sub : Summable (fun k : ℕ ↦
        ‖if m + 1 ≤ k then μ.real {k} - ν.real {k} else 0‖) :=
      ((hμ.summable_abs (by norm_num)).add (hν.summable_abs (by norm_num))).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun k ↦ by
        split_ifs
        · rw [Real.norm_eq_abs]; exact abs_sub _ _
        · rw [norm_zero]; positivity
    have heq_sub : μ.real (Set.Ici (m + 1)) - ν.real (Set.Ici (m + 1)) =
        ∑' k : ℕ, if m + 1 ≤ k then μ.real {k} - ν.real {k} else 0 := by
      rw [measureReal_Ici_eq_tsum, measureReal_Ici_eq_tsum, ← hsm1.tsum_sub hsm2]
      exact tsum_congr fun k ↦ by split_ifs <;> simp
    have hnorm : ‖μ.real (Set.Ici (m + 1)) - ν.real (Set.Ici (m + 1))‖ ≤
        ∑' k : ℕ, ‖if m + 1 ≤ k then μ.real {k} - ν.real {k} else 0‖ := by
      rw [heq_sub]; exact norm_tsum_le_tsum_norm hsm_sub
    calc ‖μ.real (Set.Ici (m + 1)) - ν.real (Set.Ici (m + 1))‖ₑ
        = ENNReal.ofReal ‖μ.real (Set.Ici (m + 1)) - ν.real (Set.Ici (m + 1))‖ := by
          rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
      _ ≤ ENNReal.ofReal (∑' k : ℕ, ‖if m + 1 ≤ k then μ.real {k} - ν.real {k} else 0‖) :=
          ENNReal.ofReal_le_ofReal hnorm
      _ = ∑' k : ℕ, if m + 1 ≤ k then ‖μ.real {k} - ν.real {k}‖ₑ else 0 := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsm_sub]
          exact tsum_congr fun k ↦ by split_ifs <;> simp [Real.eNorm_eq_ofReal_abs]
  have hmain : (∑' m : ℕ, ‖μ.real (Set.Ici (m + 1)) - ν.real (Set.Ici (m + 1))‖ₑ) ≤
      ∑' k : ℕ, (k : ℝ≥0∞) * ‖μ.real {k} - ν.real {k}‖ₑ := by
    calc (∑' m : ℕ, ‖μ.real (Set.Ici (m + 1)) - ν.real (Set.Ici (m + 1))‖ₑ)
        ≤ ∑' m : ℕ, ∑' k : ℕ, (if m + 1 ≤ k then (1 : ℝ≥0∞) else 0) * ‖μ.real {k} - ν.real {k}‖ₑ :=
          tsum_le_tsum fun m ↦ (htail_le m).trans_eq (tsum_congr fun k ↦ by split_ifs <;> simp)
      _ = ∑' k : ℕ, (∑' m : ℕ, if m + 1 ≤ k then (1 : ℝ≥0∞) else 0) *
            ‖μ.real {k} - ν.real {k}‖ₑ := by
          rw [tsum_comm]
          exact tsum_congr fun k ↦ by rw [← ENNReal.tsum_mul_right]
      _ = ∑' k : ℕ, (k : ℝ≥0∞) * ‖μ.real {k} - ν.real {k}‖ₑ := by
          refine tsum_congr fun k ↦ ?_
          rw [tsum_eq_sum (s := Finset.range k) fun m hm ↦ by
            simp [show ¬ m + 1 ≤ k by simpa [Finset.mem_range] using hm]]
          rw [Finset.sum_congr rfl fun m hm ↦ by
            rw [ite_eq_left_iff.mpr fun h ↦ absurd (by simpa [Finset.mem_range] using hm) h]]
          simp
  rw [hsplit_univ]
  refine hmain.trans
    ((tsum_mul_enorm_sub_le_of_hasSignedCountExpTail hμ hν (fun k ↦ (k : ℝ≥0∞))).trans
    (tsum_le_tsum fun m ↦ ?_))
  cases m with
  | zero => simp
  | succ m' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    refine mul_le_mul_left (le_of_eq ?_) _
    have hcast : ∀ k : ℕ, (k : ℝ≥0∞) * ENNReal.ofReal (1 / ((k ! : ℝ) * ((m' + 1 - k)! : ℝ))) =
        ENNReal.ofReal ((k : ℝ) / ((k ! : ℝ) * ((m' + 1 - k)! : ℝ))) := fun k ↦ by
      rw [← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul (Nat.cast_nonneg k), mul_one_div]
    rw [Finset.sum_congr rfl (fun k _ ↦ hcast k),
      ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    congr 1
    rw [Finset.sum_range_succ', Nat.cast_zero, zero_div, add_zero]
    have hterm : ∀ j ∈ Finset.range (m' + 1),
        ((j + 1 : ℕ) : ℝ) / (((j + 1)! : ℝ) * ((m' + 1 - (j + 1))! : ℝ)) =
          (m'.choose j : ℝ) / (m' ! : ℝ) := fun j hj ↦ by
      have hjm : j ≤ m' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hfac : (m'.choose j : ℝ) * ((j ! : ℝ) * ((m' - j)! : ℝ)) = (m' ! : ℝ) := by
        exact_mod_cast (by rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hjm)
      rw [Nat.factorial_succ, Nat.succ_sub_succ_eq_sub]
      push_cast
      rw [div_eq_div_iff (by positivity) (by positivity)]
      calc ((j : ℝ) + 1) * (m' ! : ℝ)
          = ((j : ℝ) + 1) * ((m'.choose j : ℝ) * ((j ! : ℝ) * ((m' - j)! : ℝ))) := by rw [hfac]
        _ = (m'.choose j : ℝ) * (((j : ℝ) + 1) * (j ! : ℝ) * ((m' - j)! : ℝ)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Nat.cast_sum, Nat.sum_range_choose,
      Nat.cast_pow, Nat.cast_ofNat]

/-- Real-valued `1`-Wasserstein control via `wassersteinFactorialMomentDist` when `d̃₂ ≠ ⊤`. -/
theorem wassersteinDist_one_map_natCast_le_wassersteinFactorialMomentDist
    {μ ν : Measure ℕ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasSignedCountExpTail (fun k : ℕ ↦ μ.real {k}) 2)
    (hν : HasSignedCountExpTail (fun k : ℕ ↦ ν.real {k}) 2)
    (hfin : wassersteinFactorialMomentEDist (fun k : ℕ ↦ μ.real {k})
      (fun k : ℕ ↦ ν.real {k}) ≠ ⊤) :
    (TauCeti.wassersteinEDist 1 (μ.map (Nat.cast : ℕ → ℝ)) (ν.map (Nat.cast : ℕ → ℝ))).toReal ≤
      wassersteinFactorialMomentDist (fun k : ℕ ↦ μ.real {k}) (fun k : ℕ ↦ ν.real {k}) :=
  ENNReal.toReal_mono hfin
    (wassersteinEDist_one_map_natCast_le_wassersteinFactorialMomentEDist hμ hν)

end Distances

/-! ### Section 4: Monic Poisson–Charlier Polynomials and Corrected Poisson Weights -/

section CorrectedPoisson

/-- The `m`-th monic Poisson–Charlier polynomial `P_m(lam; X) ∈ ℝ[X]`. -/
noncomputable def poissonCharlierPoly (lam : ℝ) (m : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (m + 1),
    Polynomial.C ((-1 : ℝ) ^ (m - j) * (m.choose j : ℝ) * lam ^ (m - j)) *
      descPochhammer ℝ j

/-- Definitional unfolding of `ProbabilityTheory.poissonCharlierPoly`. -/
theorem poissonCharlierPoly_def (lam : ℝ) (m : ℕ) :
    poissonCharlierPoly lam m =
      ∑ j ∈ Finset.range (m + 1),
        Polynomial.C ((-1 : ℝ) ^ (m - j) * (m.choose j : ℝ) * lam ^ (m - j)) *
          descPochhammer ℝ j := rfl

/-- Degree-`0` monic Poisson–Charlier polynomial: `P_0(lam; X) = 1`. -/
@[simp, grind =]
theorem poissonCharlierPoly_zero (lam : ℝ) : poissonCharlierPoly lam 0 = 1 := by
  simp [poissonCharlierPoly_def]

/-- Degree-`1` monic Poisson–Charlier polynomial: `P_1(lam; X) = X - C lam`. -/
theorem poissonCharlierPoly_one (lam : ℝ) :
    poissonCharlierPoly lam 1 = Polynomial.X - Polynomial.C lam := by
  rw [poissonCharlierPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp
  ring

/-- Degree-`2` monic Poisson–Charlier polynomial: `P_2(lam; X) = (X - C lam) ^ 2 - X`. -/
theorem poissonCharlierPoly_two (lam : ℝ) :
    poissonCharlierPoly lam 2 = (Polynomial.X - Polynomial.C lam) ^ 2 - Polynomial.X := by
  rw [poissonCharlierPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [descPochhammer_succ_right, Nat.choose, Polynomial.C_ofNat]
  ring

/-- Degree-`3` monic Poisson–Charlier polynomial. -/
theorem poissonCharlierPoly_three (lam : ℝ) :
    poissonCharlierPoly lam 3 =
      Polynomial.X ^ 3 - Polynomial.C (3 * lam + 3) * Polynomial.X ^ 2 +
        Polynomial.C (3 * lam ^ 2 + 3 * lam + 2) * Polynomial.X - Polynomial.C (lam ^ 3) := by
  rw [poissonCharlierPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [descPochhammer_succ_right, Nat.choose, Polynomial.C_ofNat]
  ring

/-- Degree-`4` monic Poisson–Charlier polynomial. -/
theorem poissonCharlierPoly_four (lam : ℝ) :
    poissonCharlierPoly lam 4 =
      Polynomial.X ^ 4 - Polynomial.C (4 * lam + 6) * Polynomial.X ^ 3 +
        Polynomial.C (6 * lam ^ 2 + 12 * lam + 11) * Polynomial.X ^ 2 -
        Polynomial.C (4 * lam ^ 3 + 6 * lam ^ 2 + 8 * lam + 6) * Polynomial.X +
        Polynomial.C (lam ^ 4) := by
  rw [poissonCharlierPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [descPochhammer_succ_right, Nat.choose, Polynomial.C_ofNat]
  ring

/-- Relation between `poissonCharlierPoly` and `Polynomial.charlierPoly` for `lam ≠ 0`:
`P_m(lam; X) = (-lam)^m * C_m(X; lam)`. -/
theorem poissonCharlierPoly_eq_charlierPoly {lam : ℝ} (hlam : lam ≠ 0) (m : ℕ) :
    poissonCharlierPoly lam m = Polynomial.C ((-lam) ^ m) * Polynomial.charlierPoly ℝ lam m := by
  rw [poissonCharlierPoly_def, Polynomial.charlierPoly_eq_sum_descPochhammer ℝ lam m,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← mul_assoc, ← Polynomial.C_mul]
  congr 2
  have hlam_pow : lam ^ m * lam⁻¹ ^ j = lam ^ (m - j) := by
    nth_rw 1 [← Nat.add_sub_of_le hjm]
    rw [pow_add, mul_right_comm, ← mul_pow, mul_inv_cancel₀ hlam, one_pow, one_mul]
  have hneg_pow : (-1 : ℝ) ^ m * (-1 : ℝ) ^ j = (-1 : ℝ) ^ (m - j) := by
    rw [← pow_add, show m + j = 2 * j + (m - j) by omega, pow_add, pow_mul, neg_one_sq,
      one_pow, one_mul]
  rw [neg_eq_neg_one_mul lam, neg_eq_neg_one_mul lam⁻¹, mul_pow, mul_pow, ← hneg_pow, ← hlam_pow]
  ring

private lemma poissonFunctional_zero_eq_eval_zero (R : ℝ[X]) :
    Polynomial.poissonFunctional ℝ 0 R = R.eval 0 := by
  rw [Polynomial.poissonFunctional_eq_tsum, tsum_eq_single 0]
  · simp
  · intro m hm; simp [zero_pow hm]

private lemma eval_zero_poissonCharlierPoly_zero (n : ℕ) :
    (poissonCharlierPoly 0 n).eval 0 = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [poissonCharlierPoly_def, Polynomial.eval_finsetSum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi0 : i = 0
    · subst hi0; simp [zero_pow (Nat.succ_ne_zero n')]
    · simp [descPochhammer_ne_zero_eval_zero ℝ hi0]

/-- Discrete integration by parts for `poissonCharlierPoly` under `Polynomial.poissonFunctional`
for every `lam : ℝ`. -/
theorem poissonFunctional_poissonCharlierPoly_mul (lam : ℝ) (j : ℕ) (Q : ℝ[X]) :
    Polynomial.poissonFunctional ℝ lam (poissonCharlierPoly lam j * Q) =
      lam ^ j * Polynomial.poissonFunctional ℝ lam
        ((fun R : ℝ[X] ↦ R.comp (Polynomial.X + 1) - R)^[j] Q) := by
  by_cases hlam : lam = 0
  · subst hlam
    cases j with
    | zero => simp
    | succ j' =>
      rw [zero_pow (Nat.succ_ne_zero j'), zero_mul, poissonFunctional_zero_eq_eval_zero,
        Polynomial.eval_mul, eval_zero_poissonCharlierPoly_zero, ite_eq_right (Nat.succ_ne_zero j'),
        zero_mul]
  · rw [poissonCharlierPoly_eq_charlierPoly hlam j, mul_assoc, ← Polynomial.smul_eq_C_mul,
      map_smul, smul_eq_mul, Polynomial.poissonFunctional_charlierPoly_mul ℝ hlam j Q]
    have hpow : (-lam) ^ j * (-1 : ℝ) ^ j = lam ^ j := by
      rw [← mul_pow, neg_mul_neg, mul_one]
    linear_combination (Polynomial.poissonFunctional ℝ lam
      ((fun R : ℝ[X] ↦ R.comp (Polynomial.X + 1) - R)^[j] Q)) * hpow

/-- Orthogonality of monic Poisson–Charlier polynomials under `Polynomial.poissonFunctional` for
every `lam : ℝ`. -/
theorem poissonFunctional_poissonCharlierPoly_mul_poissonCharlierPoly (lam : ℝ) (j m : ℕ) :
    Polynomial.poissonFunctional ℝ lam (poissonCharlierPoly lam j * poissonCharlierPoly lam m) =
      if j = m then (j ! : ℝ) * lam ^ j else 0 := by
  by_cases hlam : lam = 0
  · subst hlam
    rw [poissonFunctional_zero_eq_eval_zero, Polynomial.eval_mul,
      eval_zero_poissonCharlierPoly_zero, eval_zero_poissonCharlierPoly_zero]
    split_ifs with hjm hj0 hm0 <;> simp_all
  · rw [poissonCharlierPoly_eq_charlierPoly hlam j, poissonCharlierPoly_eq_charlierPoly hlam m]
    have hmul : Polynomial.C ((-lam) ^ j) * Polynomial.charlierPoly ℝ lam j *
        (Polynomial.C ((-lam) ^ m) * Polynomial.charlierPoly ℝ lam m) =
        ((-lam) ^ j * (-lam) ^ m) •
          (Polynomial.charlierPoly ℝ lam j * Polynomial.charlierPoly ℝ lam m) := by
      rw [Polynomial.smul_eq_C_mul, map_mul]; ring
    rw [hmul, map_smul, smul_eq_mul,
      Polynomial.poissonFunctional_charlierPoly_mul_charlierPoly ℝ hlam j m]
    split_ifs with hjm
    · subst hjm
      have h1 : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      rw [neg_eq_neg_one_mul lam, mul_pow, inv_pow]
      calc (-1 : ℝ) ^ j * lam ^ j * ((-1 : ℝ) ^ j * lam ^ j) * ((lam ^ j)⁻¹ * (j ! : ℝ))
          = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) * (lam ^ j * (lam ^ j)⁻¹) * (j ! : ℝ) * lam ^ j := by
            ring
        _ = (j ! : ℝ) * lam ^ j := by
            rw [h1, mul_inv_cancel₀ (pow_ne_zero j hlam), one_mul, one_mul]
    · simp

/-- Exact covariance of `poissonCharlierPoly lam j` against `descPochhammer ℝ m` under
`Polynomial.poissonFunctional`: `Λ_lam(P_j(lam; X) * (X)_m) = lam ^ m * (m)_j`. -/
theorem poissonFunctional_poissonCharlierPoly_mul_descPochhammer (lam : ℝ) (j m : ℕ) :
    Polynomial.poissonFunctional ℝ lam (poissonCharlierPoly lam j * descPochhammer ℝ m) =
      lam ^ m * (m.descFactorial j : ℝ) := by
  rw [poissonFunctional_poissonCharlierPoly_mul]
  have hdiff : ((fun R : ℝ[X] ↦ R.comp (Polynomial.X + 1) - R)^[j] (descPochhammer ℝ m)) =
      Polynomial.C (m.descFactorial j : ℝ) * descPochhammer ℝ (m - j) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      (Set.infinite_of_injective_forall_mem (f := (Nat.cast : ℕ → ℝ)) Nat.cast_injective fun k ↦ ?_)
    have hev : ∀ (P : ℝ[X]) (r : ℕ) (x : ℝ),
        ((fun R : ℝ[X] ↦ R.comp (Polynomial.X + 1) - R)^[r] P).eval x = Δ_[1]^[r] P.eval x := by
      intro P r x
      induction r generalizing x with
      | zero => rfl
      | succ r ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Polynomial.eval_sub,
          Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, ih, ih]
        rfl
    simp only [Set.mem_ofPred_eq, hev, TauCeti.fwdDiff_iter_descPochhammer_eval,
      Polynomial.eval_mul, Polynomial.eval_C]
  rw [hdiff, ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul,
    Polynomial.poissonFunctional_descPochhammer]
  by_cases hjm : j ≤ m
  · have hpow : lam ^ j * lam ^ (m - j) = lam ^ m := by rw [← pow_add, Nat.add_sub_of_le hjm]
    calc lam ^ j * ((m.descFactorial j : ℝ) * lam ^ (m - j))
        = (lam ^ j * lam ^ (m - j)) * (m.descFactorial j : ℝ) := by ring
      _ = lam ^ m * (m.descFactorial j : ℝ) := by rw [hpow]
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hjm)]

/-- Corrected Poisson weight function at order `N` with coefficients `c : ℕ → ℝ`:
`exp (-lam) * lam ^ k / k! * (1 - ∑ j ∈ Icc 2 N, c j * P_j(lam; k))`. -/
noncomputable def correctedPoissonWeight (lam : ℝ) (c : ℕ → ℝ) (N k : ℕ) : ℝ :=
  Real.exp (-lam) * lam ^ k / (k ! : ℝ) *
    (1 - ∑ j ∈ Finset.Icc 2 N, c j * (poissonCharlierPoly lam j).eval (k : ℝ))

/-- Definitional unfolding of `ProbabilityTheory.correctedPoissonWeight`. -/
theorem correctedPoissonWeight_def (lam : ℝ) (c : ℕ → ℝ) (N k : ℕ) :
    correctedPoissonWeight lam c N k =
      Real.exp (-lam) * lam ^ k / (k ! : ℝ) *
        (1 - ∑ j ∈ Finset.Icc 2 N, c j * (poissonCharlierPoly lam j).eval (k : ℝ)) := rfl

private noncomputable def correctedPoissonPoly (lam : ℝ) (c : ℕ → ℝ) (N : ℕ) : ℝ[X] :=
  1 - ∑ j ∈ Finset.Icc 2 N, Polynomial.C (c j) * poissonCharlierPoly lam j

private lemma correctedPoissonWeight_eq_poly (lam : ℝ) (c : ℕ → ℝ) (N k : ℕ) :
    correctedPoissonWeight lam c N k =
      Real.exp (-lam) * lam ^ k / (k ! : ℝ) * (correctedPoissonPoly lam c N).eval (k : ℝ) := by
  simp only [correctedPoissonWeight_def, correctedPoissonPoly, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]

/-- `correctedPoissonWeight lam c N` has exponential tail radius exceeding every threshold `r`. -/
theorem hasSignedCountExpTail_correctedPoissonWeight (lam : ℝ) (c : ℕ → ℝ) (N : ℕ) (r : ℝ) :
    HasSignedCountExpTail (correctedPoissonWeight lam c N) r := by
  simpa only [← correctedPoissonWeight_eq_poly] using
    hasSignedCountExpTail_poly_mul_poisson (correctedPoissonPoly lam c N) lam r

/-- Exact falling-factorial moments of `correctedPoissonWeight lam c N`:
`μ_m(φ) = lam ^ m * (1 - ∑ j ∈ Icc 2 N, c j * (m)_j)`. -/
theorem signedFactorialMoment_correctedPoissonWeight (lam : ℝ) (c : ℕ → ℝ) (N m : ℕ) :
    signedFactorialMoment (correctedPoissonWeight lam c N) m =
      lam ^ m * (1 - ∑ j ∈ Finset.Icc 2 N, c j * (m.descFactorial j : ℝ)) := by
  rw [signedFactorialMoment_def]
  have heq : (fun k : ℕ ↦ (k.descFactorial m : ℝ) * correctedPoissonWeight lam c N k) =
      fun k : ℕ ↦ Real.exp (-lam) * lam ^ k / (k ! : ℝ) *
        (correctedPoissonPoly lam c N * descPochhammer ℝ m).eval (k : ℝ) := by
    ext k; rw [correctedPoissonWeight_eq_poly, Polynomial.eval_mul,
      descPochhammer_eval_eq_descFactorial]; ring
  rw [heq, ← Polynomial.poissonFunctional_eq_tsum lam
    (correctedPoissonPoly lam c N * descPochhammer ℝ m)]
  simp only [correctedPoissonPoly, sub_mul, one_mul, Finset.sum_mul, map_sub, map_sum,
    Polynomial.poissonFunctional_descPochhammer]
  have hterm : ∀ j ∈ Finset.Icc 2 N,
      Polynomial.poissonFunctional ℝ lam
          (Polynomial.C (c j) * poissonCharlierPoly lam j * descPochhammer ℝ m) =
        c j * (lam ^ m * (m.descFactorial j : ℝ)) := fun j _ ↦ by
    rw [mul_assoc, ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul,
      poissonFunctional_poissonCharlierPoly_mul_descPochhammer]
  rw [Finset.sum_congr rfl hterm]
  simp_rw [← mul_left_comm (lam ^ m), ← Finset.mul_sum]
  ring

/-- `correctedPoissonWeight lam c N` belongs to `IsSignedCountPMF` (`F₂`). -/
theorem isSignedCountPMF_correctedPoissonWeight (lam : ℝ) (c : ℕ → ℝ) (N : ℕ) :
    IsSignedCountPMF (correctedPoissonWeight lam c N) := by
  refine ⟨hasSignedCountExpTail_correctedPoissonWeight lam c N 2, ?_⟩
  have hsum : Summable (correctedPoissonWeight lam c N) :=
    (hasSignedCountExpTail_correctedPoissonWeight lam c N 2).summable (by norm_num)
  have htsum : ∑' k : ℕ, correctedPoissonWeight lam c N k = 1 := by
    have h0 := signedFactorialMoment_correctedPoissonWeight lam c N 0
    simp only [signedFactorialMoment_def, Nat.descFactorial_zero, Nat.cast_one, one_mul,
      pow_zero] at h0
    rw [h0]
    have hzero : ∑ j ∈ Finset.Icc 2 N, c j * ((0 : ℕ).descFactorial j : ℝ) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hj0 : 0 < j := by have h := (Finset.mem_Icc.mp hj).1; omega
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr hj0, Nat.cast_zero, mul_zero]
    rw [hzero, sub_zero]
  rw [← htsum]
  exact hsum.hasSum

end CorrectedPoisson

end ProbabilityTheory
