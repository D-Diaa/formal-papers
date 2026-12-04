module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Moments of Regularly Varying and Power-Law Tailed Discrete Distributions

This module develops discrete tail-sum (summation-by-parts / Tonelli) moment identities and
finiteness/divergence criteria for nonnegative integer-valued random variables with power-law or
regularly varying tails, together with exponential-tilt moment generating function bounds under
polynomial domination and a concrete discrete Pareto distribution witnessing both finiteness and
sharpness at the critical exponent.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `Real.rpow_add_one_sub_le` and `Real.le_rpow_add_one_sub`: two-sided mean-value bounds for
  unit increments `(k + 2)^r - (k + 1)^r` with `0 < r`.
- `ProbabilityTheory.integrable_one_add_rpow_of_nonpos` and
  `ProbabilityTheory.integral_one_add_rpow_le_one_of_nonpos`: integrability and unit bound for
  nonpositive exponents.
- `ProbabilityTheory.lintegral_one_add_rpow_eq_one_add_tsum`: exact discrete Tonelli tail-sum
  identity for `∫⁻ ω, ENNReal.ofReal ((1 + D ω) ^ r) ∂P` when `0 < r`.
- `ProbabilityTheory.integrable_one_add_rpow_of_tail_le`,
  `ProbabilityTheory.integrable_one_add_rpow_of_tail_asymp`, and
  `ProbabilityTheory.integrable_one_add_rpow_of_isRegularlyVarying`: moment finiteness for `r < γ`
  under upper power-law tail bounds, exact power-law asymptotics, and Karamata regular variation.
- `ProbabilityTheory.not_integrable_one_add_rpow_of_tail_ge`: sharpness (moment divergence) for
  `γ ≤ r` under lower power-law tail bounds.
- `ProbabilityTheory.integrable_exp_mul_of_le_one_add_rpow`: exponential-tilt MGF finiteness,
  strict positivity, and moment domination.
- `ProbabilityTheory.discreteParetoSqPMF` and `ProbabilityTheory.discreteParetoSqMeasure`:
  telescoping discrete Pareto distribution on `ℕ` with exact tail `(k + 1)^(-2)` providing
  unconditional positive (`r = 1`) and sharpness (`r = 2`) witnesses.
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal

namespace Real

private lemma rpow_add_one_sub_bounds {r : ℝ} (hr : 0 < r) (k : ℕ) :
    r * min 1 (2 ^ (r - 1)) * (k + 1 : ℝ) ^ (r - 1) ≤ (k + 2 : ℝ) ^ r - (k + 1 : ℝ) ^ r ∧
      (k + 2 : ℝ) ^ r - (k + 1 : ℝ) ^ r ≤ r * max 1 (2 ^ (r - 1)) * (k + 1 : ℝ) ^ (r - 1) := by
  set a : ℝ := (k + 1 : ℝ)
  set b : ℝ := (k + 2 : ℝ)
  have ha : 0 < a := by positivity
  have hab : a < b := by dsimp [a, b]; linarith
  have hba : b - a = 1 := by dsimp [a, b]; ring
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ r) (Set.Icc a b) := by
    intro x hx
    exact (Real.continuousAt_rpow_const x r
      (Or.inl (lt_of_lt_of_le ha hx.1).ne')).continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo a b,
      HasDerivAt (fun x : ℝ ↦ x ^ r) (r * x ^ (r - 1)) x := fun x hx ↦
    Real.hasDerivAt_rpow_const (Or.inl (ha.trans hx.1).ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ r)
    (fun x ↦ r * x ^ (r - 1)) hab hcont hderiv
  rw [hba, div_one] at hslope
  have hc0 : 0 < c := ha.trans hc.1
  have hcb2 : c ≤ 2 * a := by
    have : b ≤ 2 * a := by dsimp [a, b]; linarith
    exact hc.2.le.trans this
  have h2a : (2 * a) ^ (r - 1) = 2 ^ (r - 1) * a ^ (r - 1) :=
    Real.mul_rpow (by norm_num) ha.le
  rw [← hslope]
  rcases le_or_gt 1 r with hr1 | hr1
  · have hr' : 0 ≤ r - 1 := sub_nonneg.mpr hr1
    have h12 : (1 : ℝ) ≤ 2 ^ (r - 1) := Real.one_le_rpow (by norm_num) hr'
    rw [min_eq_left h12, max_eq_right h12, mul_one]
    constructor
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.le hc.1.le hr') hr.le
    · calc
        r * c ^ (r - 1) ≤ r * (2 * a) ^ (r - 1) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hc0.le hcb2 hr') hr.le
        _ = r * 2 ^ (r - 1) * a ^ (r - 1) := by rw [h2a]; ring
  · have hr' : r - 1 ≤ 0 := sub_nonpos.mpr hr1.le
    have h21 : 2 ^ (r - 1) ≤ (1 : ℝ) := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hr'
    rw [min_eq_right h21, max_eq_left h21, mul_one]
    constructor
    · calc
        r * 2 ^ (r - 1) * a ^ (r - 1) = r * (2 * a) ^ (r - 1) := by rw [h2a]; ring
        _ ≤ r * c ^ (r - 1) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hc0 hcb2 hr') hr.le
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha hc.1.le hr') hr.le

/-- Upper mean-value bound for unit increments of `x ↦ x ^ r` on `[k + 1, k + 2]` when `0 < r`. -/
theorem rpow_add_one_sub_le {r : ℝ} (hr : 0 < r) (k : ℕ) :
    (k + 2 : ℝ) ^ r - (k + 1 : ℝ) ^ r ≤ r * max 1 (2 ^ (r - 1)) * (k + 1 : ℝ) ^ (r - 1) :=
  (rpow_add_one_sub_bounds hr k).2

/-- Lower mean-value bound for unit increments of `x ↦ x ^ r` on `[k + 1, k + 2]` when `0 < r`. -/
theorem le_rpow_add_one_sub {r : ℝ} (hr : 0 < r) (k : ℕ) :
    r * min 1 (2 ^ (r - 1)) * (k + 1 : ℝ) ^ (r - 1) ≤ (k + 2 : ℝ) ^ r - (k + 1 : ℝ) ^ r :=
  (rpow_add_one_sub_bounds hr k).1

end Real

namespace ProbabilityTheory

section TailMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {D : Ω → ℕ}

private lemma measurable_one_add_rpow (hD : Measurable D) (r : ℝ) :
    Measurable (fun ω ↦ (1 + (D ω : ℝ)) ^ r) :=
  (measurable_const.add (measurable_from_top.comp hD)).pow_const r

private lemma one_add_rpow_le_one_of_nonpos {r : ℝ} (hr : r ≤ 0) (n : ℕ) :
    (1 + (n : ℝ)) ^ r ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n]) hr

/-- For any nonpositive exponent `r ≤ 0`, `(1 + D) ^ r` is integrable under any probability
measure. -/
theorem integrable_one_add_rpow_of_nonpos (hD : Measurable D) {r : ℝ} (hr : r ≤ 0) :
    Integrable (fun ω ↦ (1 + (D ω : ℝ)) ^ r) P := by
  refine Integrable.of_bound (measurable_one_add_rpow hD r).aestronglyMeasurable 1 ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) r)]
  exact one_add_rpow_le_one_of_nonpos hr (D ω)

/-- For any nonpositive exponent `r ≤ 0`, the expectation of `(1 + D) ^ r` is at most `1`. -/
theorem integral_one_add_rpow_le_one_of_nonpos (hD : Measurable D) {r : ℝ} (hr : r ≤ 0) :
    ∫ ω, (1 + (D ω : ℝ)) ^ r ∂P ≤ 1 := by
  calc
    ∫ ω, (1 + (D ω : ℝ)) ^ r ∂P ≤ ∫ _ : Ω, (1 : ℝ) ∂P :=
      integral_mono (integrable_one_add_rpow_of_nonpos hD hr) (integrable_const 1) fun ω ↦
        one_add_rpow_le_one_of_nonpos hr (D ω)
    _ = 1 := by simp

private lemma one_add_rpow_eq_one_add_sum (r : ℝ) (n : ℕ) :
    (1 + (n : ℝ)) ^ r = 1 + ∑ k ∈ Finset.range n, ((k + 2 : ℝ) ^ r - (k + 1 : ℝ) ^ r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    push_cast
    ring_nf

private lemma ofReal_one_add_rpow_eq_one_add_tsum {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ENNReal.ofReal ((1 + (n : ℝ)) ^ r) =
      1 + ∑' k : ℕ,
        if k + 1 ≤ n then ENNReal.ofReal ((k + 2 : ℝ) ^ r - (k + 1 : ℝ) ^ r) else 0 := by
  have hnonneg : ∀ k : ℕ, 0 ≤ (k + 2 : ℝ) ^ r - (k + 1 : ℝ) ^ r := fun k ↦
    sub_nonneg.mpr (Real.rpow_le_rpow (by positivity) (by linarith) hr.le)
  rw [one_add_rpow_eq_one_add_sum r n,
    ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun k _ ↦ hnonneg k),
    ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hnonneg k]
  congr 1
  rw [tsum_eq_sum (s := Finset.range n)]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [ite_eq_left_iff.mpr (fun h ↦ (h (Nat.succ_le_of_lt hk)).elim)]
  · intro k hk
    rw [Finset.mem_range, not_lt] at hk
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]

/-- Exact discrete Tonelli (summation-by-parts) tail-sum identity for `(1 + D) ^ r` when
`0 < r`. -/
theorem lintegral_one_add_rpow_eq_one_add_tsum (hD : Measurable D) {r : ℝ} (hr : 0 < r) :
    ∫⁻ ω, ENNReal.ofReal ((1 + (D ω : ℝ)) ^ r) ∂P =
      1 + ∑' k : ℕ, ENNReal.ofReal ((k + 2 : ℝ) ^ r - (k + 1 : ℝ) ^ r) * P {ω | k + 1 ≤ D ω} := by
  have hpoint : ∀ ω, ENNReal.ofReal ((1 + (D ω : ℝ)) ^ r) =
      1 + ∑' k : ℕ, ({ω | k + 1 ≤ D ω}.indicator
        (fun _ ↦ ENNReal.ofReal ((k + 2 : ℝ) ^ r - (k + 1 : ℝ) ^ r)) ω) := by
    intro ω
    rw [ofReal_one_add_rpow_eq_one_add_tsum hr (D ω)]
    congr 1
    refine tsum_congr fun k ↦ ?_
    simp [Set.indicator]
  simp_rw [hpoint]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  congr 1
  have hmeas_set : ∀ k : ℕ, MeasurableSet {ω | k + 1 ≤ D ω} := fun k ↦
    measurableSet_le measurable_const hD
  rw [lintegral_tsum fun k ↦ (measurable_const.indicator (hmeas_set k)).aemeasurable]
  refine tsum_congr fun k ↦ ?_
  rw [lintegral_indicator_const (hmeas_set k)]

/-- Moment finiteness for `r < γ` under an eventual upper power-law tail bound
`P(D ≥ k) ≤ C k ^ (-γ)`. -/
theorem integrable_one_add_rpow_of_tail_le (hD : Measurable D) {γ r C : ℝ} (hγ : 0 < γ)
    (hr : r < γ) (hC : 0 ≤ C) {k₀ : ℕ}
    (htail : ∀ k : ℕ, k₀ ≤ k → P.real {ω | k ≤ D ω} ≤ C * (k : ℝ) ^ (-γ)) :
    Integrable (fun ω ↦ (1 + (D ω : ℝ)) ^ r) P := by
  set r' : ℝ := max r (γ / 2)
  have hr0 : 0 < r' := lt_of_lt_of_le (half_pos hγ) (le_max_right r (γ / 2))
  have hr' : r' < γ := max_lt hr (half_lt_self hγ)
  have hint' : Integrable (fun ω ↦ (1 + (D ω : ℝ)) ^ r') P := by
    refine ⟨(measurable_one_add_rpow hD r').aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω ↦
      Real.rpow_nonneg (by positivity) r')]
    rw [lintegral_one_add_rpow_eq_one_add_tsum hD hr0]
    refine ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ?_⟩
    let u : ℕ → ℝ := fun k ↦ ((k + 2 : ℝ) ^ r' - (k + 1 : ℝ) ^ r') * P.real {ω | k + 1 ≤ D ω}
    have hinc_nonneg : ∀ k : ℕ, 0 ≤ (k + 2 : ℝ) ^ r' - (k + 1 : ℝ) ^ r' := fun k ↦
      sub_nonneg.mpr (Real.rpow_le_rpow (by positivity) (by linarith) hr0.le)
    have hu_nonneg : ∀ k : ℕ, 0 ≤ u k := fun k ↦
      mul_nonneg (hinc_nonneg k) measureReal_nonneg
    have hterm : ∀ k : ℕ,
        ENNReal.ofReal ((k + 2 : ℝ) ^ r' - (k + 1 : ℝ) ^ r') * P {ω | k + 1 ≤ D ω} =
          ENNReal.ofReal (u k) := by
      intro k
      have hP : P {ω | k + 1 ≤ D ω} = ENNReal.ofReal (P.real {ω | k + 1 ≤ D ω}) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
      rw [hP, ← ENNReal.ofReal_mul (hinc_nonneg k)]
    simp_rw [hterm]
    have hsumm : Summable u := by
      rw [← summable_nat_add_iff k₀]
      have hp : 1 < 1 + (γ - r') := by linarith
      have hbase : Summable (fun k : ℕ ↦ (((k + (k₀ + 1) : ℕ) : ℝ) ^ (1 + (γ - r')))⁻¹) :=
        (summable_nat_add_iff (k₀ + 1)).mpr (Real.summable_nat_rpow_inv.mpr hp)
      refine Summable.of_nonneg_of_le (fun k ↦ hu_nonneg (k + k₀)) (fun k ↦ ?_)
        (hbase.mul_left (r' * max 1 (2 ^ (r' - 1)) * C))
      dsimp only [u]
      have hinc : ((k + k₀ : ℕ) + 2 : ℝ) ^ r' - ((k + k₀ : ℕ) + 1 : ℝ) ^ r' ≤
          r' * max 1 (2 ^ (r' - 1)) * ((k + k₀ : ℕ) + 1 : ℝ) ^ (r' - 1) :=
        Real.rpow_add_one_sub_le hr0 (k + k₀)
      have ht : P.real {ω | k + k₀ + 1 ≤ D ω} ≤ C * ((k + k₀ + 1 : ℕ) : ℝ) ^ (-γ) :=
        htail (k + k₀ + 1) (by omega)
      have hC_rhs : 0 ≤ C * ((k + k₀ + 1 : ℕ) : ℝ) ^ (-γ) :=
        mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg _) (-γ))
      have hcast : (((k + k₀ : ℕ) : ℝ) + 1) = ((k + (k₀ + 1) : ℕ) : ℝ) := by push_cast; ring
      have hcast' : ((k + k₀ + 1 : ℕ) : ℝ) = ((k + (k₀ + 1) : ℕ) : ℝ) := by push_cast; ring
      have hpos : (0 : ℝ) < ((k + (k₀ + 1) : ℕ) : ℝ) := by positivity
      calc
        (((k + k₀ : ℕ) + 2 : ℝ) ^ r' - ((k + k₀ : ℕ) + 1 : ℝ) ^ r') *
            P.real {ω | k + k₀ + 1 ≤ D ω}
          ≤ (((k + k₀ : ℕ) + 2 : ℝ) ^ r' - ((k + k₀ : ℕ) + 1 : ℝ) ^ r') *
              (C * ((k + k₀ + 1 : ℕ) : ℝ) ^ (-γ)) :=
            mul_le_mul_of_nonneg_left ht (hinc_nonneg (k + k₀))
        _ ≤ (r' * max 1 (2 ^ (r' - 1)) * ((k + k₀ : ℕ) + 1 : ℝ) ^ (r' - 1)) *
              (C * ((k + k₀ + 1 : ℕ) : ℝ) ^ (-γ)) :=
            mul_le_mul_of_nonneg_right hinc hC_rhs
        _ = r' * max 1 (2 ^ (r' - 1)) * C *
              (((k + (k₀ + 1) : ℕ) : ℝ) ^ (r' - 1) * ((k + (k₀ + 1) : ℕ) : ℝ) ^ (-γ)) := by
            rw [hcast, hcast']; ring
        _ = r' * max 1 (2 ^ (r' - 1)) * C * (((k + (k₀ + 1) : ℕ) : ℝ) ^ (1 + (γ - r')))⁻¹ := by
            rw [← Real.rpow_add hpos, ← Real.rpow_neg hpos.le]
            congr 2
            ring
    rw [← ENNReal.ofReal_tsum_of_nonneg hu_nonneg hsumm]
    exact ENNReal.ofReal_lt_top
  refine Integrable.mono hint' (measurable_one_add_rpow hD r).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) r),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) r')]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) (D ω)])
    (le_max_left r (γ / 2))

/-- Moment finiteness for `r < γ` under an exact power-law tail asymptotic
`P(D ≥ k) / (C₀ k ^ (-γ)) → 1`. -/
theorem integrable_one_add_rpow_of_tail_asymp (hD : Measurable D) {C₀ γ r : ℝ} (hC₀ : 0 < C₀)
    (hγ : 0 < γ) (hr : r < γ)
    (hasymp : Tendsto (fun k : ℕ ↦ P.real {ω | k ≤ D ω} / (C₀ * (k : ℝ) ^ (-γ)))
      atTop (𝓝 1)) :
    Integrable (fun ω ↦ (1 + (D ω : ℝ)) ^ r) P := by
  have hev : ∀ᶠ k : ℕ in atTop, P.real {ω | k ≤ D ω} / (C₀ * (k : ℝ) ^ (-γ)) < 2 :=
    hasymp.eventually (gt_mem_nhds (by norm_num))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨k₁, hk₁⟩ := hev
  refine integrable_one_add_rpow_of_tail_le hD hγ hr (by positivity : (0 : ℝ) ≤ 2 * C₀)
    (k₀ := max k₁ 1) fun k hk ↦ ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : 1 ≤ k := (le_max_right k₁ 1).trans hk
    exact_mod_cast this
  have hden : 0 < C₀ * (k : ℝ) ^ (-γ) := mul_pos hC₀ (Real.rpow_pos_of_pos hk_pos _)
  have hlt := hk₁ k ((le_max_left k₁ 1).trans hk)
  have hle : P.real {ω | k ≤ D ω} ≤ 2 * (C₀ * (k : ℝ) ^ (-γ)) :=
    (div_lt_iff₀ hden).mp hlt |>.le
  linarith

/-- Moment finiteness for `r < γ` when the continuous tail function `t ↦ P(D ≥ t)` is regularly
varying of index `-γ`. -/
theorem integrable_one_add_rpow_of_isRegularlyVarying (hD : Measurable D) {γ r : ℝ} (hγ : 0 < γ)
    (hr : r < γ)
    (hrv : Asymptotics.IsRegularlyVarying (fun t : ℝ ↦ P.real {ω | t ≤ (D ω : ℝ)}) (-γ)) :
    Integrable (fun ω ↦ (1 + (D ω : ℝ)) ^ r) P := by
  let f : ℝ → ℝ := fun t ↦ P.real {ω | t ≤ (D ω : ℝ)}
  have hanti : Antitone f := fun t₁ t₂ ht ↦
    measureReal_mono fun ω (hω : t₂ ≤ (D ω : ℝ)) ↦ ht.trans hω
  have hpotter := hrv.hasPotterBound hanti.measurable
  rw [Asymptotics.hasPotterBound_iff] at hpotter
  set δ : ℝ := min (γ / 2) ((γ - r) / 2)
  have hδ : 0 < δ := lt_min (half_pos hγ) (by linarith)
  have hγδ : 0 < γ - δ := by
    have hle : δ ≤ γ / 2 := min_le_left _ _
    linarith
  have hrγδ : r < γ - δ := by
    have hle : δ ≤ (γ - r) / 2 := min_le_right _ _
    linarith
  obtain ⟨A, hA, T, hT, hfpos, hbound⟩ := hpotter δ hδ
  have hfT : 0 < f T := hfpos T le_rfl
  set C : ℝ := A * f T * T ^ (γ - δ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine integrable_one_add_rpow_of_tail_le hD (γ := γ - δ) hγδ hrγδ hC
    (k₀ := max ⌈T⌉₊ 1) fun k hk ↦ ?_
  have hkT : T ≤ (k : ℝ) :=
    (Nat.le_ceil T).trans (by exact_mod_cast (le_max_left ⌈T⌉₊ 1).trans hk)
  have hkpos : (0 : ℝ) < (k : ℝ) := hT.trans_le hkT
  have h1 : 1 ≤ (k : ℝ) / T := (one_le_div hT).mpr hkT
  have hset : {ω | k ≤ D ω} = {ω | (k : ℝ) ≤ (D ω : ℝ)} := by
    ext ω; exact (Nat.cast_le (α := ℝ)).symm
  have hdiv := hbound T le_rfl (k : ℝ) hkT
  rw [Asymptotics.max_rpow_eq_of_one_le h1 hδ] at hdiv
  have hfk : f (k : ℝ) ≤ A * ((k : ℝ) / T) ^ (-γ) * ((k : ℝ) / T) ^ δ * f T :=
    (div_le_iff₀ hfT).mp hdiv
  have hpow : ((k : ℝ) / T) ^ (-γ) * ((k : ℝ) / T) ^ δ =
      T ^ (γ - δ) * (k : ℝ) ^ (-(γ - δ)) := by
    rw [← Real.rpow_add (div_pos hkpos hT), Real.div_rpow hkpos.le hT.le,
      div_eq_mul_inv, ← Real.rpow_neg hT.le]
    have h1' : -γ + δ = -(γ - δ) := by ring
    rw [h1', neg_neg]
    ring
  rw [hset]
  change f (k : ℝ) ≤ C * (k : ℝ) ^ (-(γ - δ))
  calc
    f (k : ℝ) ≤ A * ((k : ℝ) / T) ^ (-γ) * ((k : ℝ) / T) ^ δ * f T := hfk
    _ = A * (((k : ℝ) / T) ^ (-γ) * ((k : ℝ) / T) ^ δ) * f T := by ring
    _ = A * (T ^ (γ - δ) * (k : ℝ) ^ (-(γ - δ))) * f T := by rw [hpow]
    _ = C * (k : ℝ) ^ (-(γ - δ)) := by dsimp [C]; ring

/-- Sharpness (moment divergence) for `γ ≤ r` under an eventual lower power-law tail bound
`c k ^ (-γ) ≤ P(D ≥ k)`. -/
theorem not_integrable_one_add_rpow_of_tail_ge (hD : Measurable D) {γ r c : ℝ} (hγ : 0 < γ)
    (hr : γ ≤ r) (hc : 0 < c) {k₀ : ℕ}
    (htail : ∀ k : ℕ, k₀ ≤ k → c * (k : ℝ) ^ (-γ) ≤ P.real {ω | k ≤ D ω}) :
    ¬ Integrable (fun ω ↦ (1 + (D ω : ℝ)) ^ r) P := by
  intro hint
  have hr0 : 0 < r := hγ.trans_le hr
  have hfin := hint.2
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω ↦
    Real.rpow_nonneg (by positivity) r)] at hfin
  rw [lintegral_one_add_rpow_eq_one_add_tsum hD hr0] at hfin
  let u : ℕ → ℝ := fun k ↦ ((k + 2 : ℝ) ^ r - (k + 1 : ℝ) ^ r) * P.real {ω | k + 1 ≤ D ω}
  have hu_nonneg : ∀ k : ℕ, 0 ≤ u k := fun k ↦
    mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (by positivity) (by linarith) hr0.le))
      measureReal_nonneg
  have hterm : ∀ k : ℕ,
      ENNReal.ofReal ((k + 2 : ℝ) ^ r - (k + 1 : ℝ) ^ r) * P {ω | k + 1 ≤ D ω} =
        ENNReal.ofReal (u k) := by
    intro k
    have hP : P {ω | k + 1 ≤ D ω} = ENNReal.ofReal (P.real {ω | k + 1 ≤ D ω}) := by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
    rw [hP, ← ENNReal.ofReal_mul (sub_nonneg.mpr (Real.rpow_le_rpow (by positivity) (by linarith)
      hr0.le))]
  simp_rw [hterm] at hfin
  have htsum_ne_top : (∑' k : ℕ, ENNReal.ofReal (u k)) ≠ ⊤ :=
    (ENNReal.add_lt_top.mp hfin).2.ne
  have hsumm_u : Summable u := by
    have htoReal : Summable (fun k : ℕ ↦ (ENNReal.ofReal (u k)).toReal) :=
      ENNReal.summable_toReal htsum_ne_top
    refine htoReal.congr fun k ↦ ENNReal.toReal_ofReal (hu_nonneg k)
  have hshift : Summable (fun k : ℕ ↦ u (k + k₀)) := (summable_nat_add_iff k₀).mpr hsumm_u
  set c' : ℝ := r * min 1 (2 ^ (r - 1)) * c
  have hc' : 0 < c' := by
    dsimp [c']
    have hmin : 0 < min (1 : ℝ) (2 ^ (r - 1)) := lt_min zero_lt_one (by positivity)
    positivity
  have hsumm_harm : Summable (fun k : ℕ ↦ c' * (((k + (k₀ + 1) : ℕ) : ℝ) ^ (1 : ℝ))⁻¹) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hshift
    dsimp only [u]
    have hinc : r * min 1 (2 ^ (r - 1)) * ((k + k₀ : ℕ) + 1 : ℝ) ^ (r - 1) ≤
        ((k + k₀ : ℕ) + 2 : ℝ) ^ r - ((k + k₀ : ℕ) + 1 : ℝ) ^ r :=
      Real.le_rpow_add_one_sub hr0 (k + k₀)
    have ht : c * ((k + k₀ + 1 : ℕ) : ℝ) ^ (-γ) ≤ P.real {ω | k + k₀ + 1 ≤ D ω} :=
      htail (k + k₀ + 1) (by omega)
    have hcast : (((k + k₀ : ℕ) : ℝ) + 1) = ((k + (k₀ + 1) : ℕ) : ℝ) := by push_cast; ring
    have hcast' : ((k + k₀ + 1 : ℕ) : ℝ) = ((k + (k₀ + 1) : ℕ) : ℝ) := by push_cast; ring
    have hge1 : (1 : ℝ) ≤ ((k + (k₀ + 1) : ℕ) : ℝ) := by
      have : 1 ≤ k + (k₀ + 1) := by omega
      exact_mod_cast this
    have hpos : (0 : ℝ) < ((k + (k₀ + 1) : ℕ) : ℝ) := zero_lt_one.trans_le hge1
    have hmin_nonneg : 0 ≤ min (1 : ℝ) (2 ^ (r - 1)) := le_min zero_le_one (by positivity)
    calc
      c' * (((k + (k₀ + 1) : ℕ) : ℝ) ^ (1 : ℝ))⁻¹
        = c' * ((k + (k₀ + 1) : ℕ) : ℝ) ^ (-1 : ℝ) := by
          rw [Real.rpow_neg hpos.le]
      _ ≤ c' * ((k + (k₀ + 1) : ℕ) : ℝ) ^ (r - 1 - γ) := by
          refine mul_le_mul_of_nonneg_left ?_ hc'.le
          exact Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
      _ = (r * min 1 (2 ^ (r - 1)) * ((k + k₀ : ℕ) + 1 : ℝ) ^ (r - 1)) *
            (c * ((k + k₀ + 1 : ℕ) : ℝ) ^ (-γ)) := by
          dsimp [c']
          rw [hcast, hcast']
          have hexp : ((k + (k₀ + 1) : ℕ) : ℝ) ^ (r - 1 - γ) =
              ((k + (k₀ + 1) : ℕ) : ℝ) ^ (r - 1) * ((k + (k₀ + 1) : ℕ) : ℝ) ^ (-γ) := by
            rw [← Real.rpow_add hpos, sub_eq_add_neg]
          rw [hexp]; ring
      _ ≤ (((k + k₀ : ℕ) + 2 : ℝ) ^ r - ((k + k₀ : ℕ) + 1 : ℝ) ^ r) *
            P.real {ω | k + k₀ + 1 ≤ D ω} :=
          mul_le_mul hinc ht (by positivity) (sub_nonneg.mpr (Real.rpow_le_rpow (by positivity)
            (by linarith) hr0.le))
  have hsumm_inv : Summable (fun k : ℕ ↦ (((k + (k₀ + 1) : ℕ) : ℝ) ^ (1 : ℝ))⁻¹) :=
    (summable_mul_left_iff hc'.ne').mp hsumm_harm
  have hsumm_nat : Summable (fun k : ℕ ↦ ((k : ℝ) ^ (1 : ℝ))⁻¹) :=
    (summable_nat_add_iff (k₀ + 1)).mp hsumm_inv
  have hlt : (1 : ℝ) < 1 := Real.summable_nat_rpow_inv.mp hsumm_nat
  exact lt_irrefl 1 hlt

/-- Under polynomial domination `exp(lam * s ω) ≤ C * (1 + D ω) ^ β` with integrable right-hand
side, the exponential tilt `exp(lam * s)` is integrable, has strictly positive expectation, and
satisfies the corresponding moment upper bound. -/
theorem integrable_exp_mul_of_le_one_add_rpow {s : Ω → ℝ} {lam C β : ℝ}
    (hs : AEStronglyMeasurable (fun ω ↦ Real.exp (lam * s ω)) P) (hC : 0 ≤ C)
    (hint : Integrable (fun ω ↦ (1 + (D ω : ℝ)) ^ β) P)
    (hdom : ∀ᵐ ω ∂P, Real.exp (lam * s ω) ≤ C * (1 + (D ω : ℝ)) ^ β) :
    Integrable (fun ω ↦ Real.exp (lam * s ω)) P ∧
      0 < ∫ ω, Real.exp (lam * s ω) ∂P ∧
      ∫ ω, Real.exp (lam * s ω) ∂P ≤ C * ∫ ω, (1 + (D ω : ℝ)) ^ β ∂P := by
  have hint_exp : Integrable (fun ω ↦ Real.exp (lam * s ω)) P := by
    refine Integrable.mono (hint.const_mul C) hs ?_
    filter_upwards [hdom] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (mul_nonneg hC (Real.rpow_nonneg (by positivity) β))]
    exact hω
  have hpos : 0 < ∫ ω, Real.exp (lam * s ω) ∂P := by
    rw [integral_pos_iff_support_of_nonneg (fun ω ↦ (Real.exp_pos _).le) hint_exp]
    have hsupp : Function.support (fun ω ↦ Real.exp (lam * s ω)) = Set.univ := by
      ext ω
      simp [(Real.exp_pos _).ne']
    rw [hsupp, measure_univ]
    exact zero_lt_one
  have hle : ∫ ω, Real.exp (lam * s ω) ∂P ≤ C * ∫ ω, (1 + (D ω : ℝ)) ^ β ∂P := by
    calc
      ∫ ω, Real.exp (lam * s ω) ∂P ≤ ∫ ω, C * (1 + (D ω : ℝ)) ^ β ∂P :=
        integral_mono_ae hint_exp (hint.const_mul C) hdom
      _ = C * ∫ ω, (1 + (D ω : ℝ)) ^ β ∂P := integral_const_mul C _
  exact ⟨hint_exp, hpos, hle⟩

end TailMoments

section DiscreteParetoSq

private lemma discreteParetoSq_weight_nonneg (k : ℕ) :
    0 ≤ (1 : ℝ) / ((k + 1 : ℝ) ^ 2) - 1 / ((k + 2 : ℝ) ^ 2) := by
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h1 : (0 : ℝ) < (k + 1 : ℝ) ^ 2 := by positivity
  have h2 : (k + 1 : ℝ) ^ 2 ≤ (k + 2 : ℝ) ^ 2 := by nlinarith
  exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 h2)

private lemma sum_range_discreteParetoSq_weight (N : ℕ) :
    ∑ k ∈ Finset.range N, ((1 : ℝ) / ((k + 1 : ℝ) ^ 2) - 1 / ((k + 2 : ℝ) ^ 2)) =
      1 - 1 / ((N + 1 : ℝ) ^ 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma hasSum_ofReal_discreteParetoSq_weight :
    HasSum
      (fun k : ℕ ↦ ENNReal.ofReal ((1 : ℝ) / ((k + 1 : ℝ) ^ 2) - 1 / ((k + 2 : ℝ) ^ 2))) 1 := by
  rw [CompleteLattice.summable.hasSum_iff_tendsto_nat]
  have hsum : ∀ N : ℕ,
      (∑ k ∈ Finset.range N,
        ENNReal.ofReal ((1 : ℝ) / ((k + 1 : ℝ) ^ 2) - 1 / ((k + 2 : ℝ) ^ 2))) =
        ENNReal.ofReal (1 - 1 / ((N + 1 : ℝ) ^ 2)) := by
    intro N
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ discreteParetoSq_weight_nonneg k),
      sum_range_discreteParetoSq_weight]
  simp_rw [hsum]
  have hzero : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N + 1 : ℝ) ^ 2)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    have hnat : Tendsto (fun N : ℕ ↦ (N : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hnat
  have hreal : Tendsto (fun N : ℕ ↦ 1 - (1 : ℝ) / ((N + 1 : ℝ) ^ 2)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hzero
  have hcomp := (ENNReal.continuous_ofReal.tendsto 1).comp hreal
  rw [ENNReal.ofReal_one] at hcomp
  exact hcomp

/-- Telescoping discrete Pareto probability mass function on `ℕ` with point masses
`1 / (k + 1)^2 - 1 / (k + 2)^2` and exact tail `P(X ≥ k) = (k + 1)^(-2)`. -/
noncomputable def discreteParetoSqPMF : PMF ℕ :=
  ⟨fun k ↦ ENNReal.ofReal ((1 : ℝ) / ((k + 1 : ℝ) ^ 2) - 1 / ((k + 2 : ℝ) ^ 2)),
    hasSum_ofReal_discreteParetoSq_weight⟩

@[simp]
theorem discreteParetoSqPMF_apply (k : ℕ) :
    discreteParetoSqPMF k =
      ENNReal.ofReal ((1 : ℝ) / ((k + 1 : ℝ) ^ 2) - 1 / ((k + 2 : ℝ) ^ 2)) := by
  rfl

/-- The probability measure on `ℕ` induced by `discreteParetoSqPMF`, having exact tail
`P(X ≥ k) = (k + 1)^(-2)`. -/
noncomputable def discreteParetoSqMeasure : Measure ℕ :=
  discreteParetoSqPMF.toMeasure

theorem discreteParetoSqMeasure_def :
    discreteParetoSqMeasure = discreteParetoSqPMF.toMeasure := by
  rfl

instance instIsProbabilityMeasureDiscreteParetoSqMeasure :
    IsProbabilityMeasure discreteParetoSqMeasure :=
  PMF.toMeasure.isProbabilityMeasure discreteParetoSqPMF

/-- Exact upper-tail formula `P({n | k ≤ n}) = ((k + 1)^2)⁻¹` for `discreteParetoSqMeasure`. -/
theorem discreteParetoSqMeasure_real_Ici (k : ℕ) :
    discreteParetoSqMeasure.real {n : ℕ | k ≤ n} = ((k + 1 : ℝ) ^ 2)⁻¹ := by
  have hcompl : {n : ℕ | k ≤ n} = ((Finset.range k : Set ℕ))ᶜ := by
    ext n
    simp
  have hfin : discreteParetoSqMeasure (Finset.range k : Set ℕ) =
      ENNReal.ofReal (1 - 1 / ((k + 1 : ℝ) ^ 2)) := by
    rw [discreteParetoSqMeasure_def, PMF.toMeasure_apply_finset]
    simp_rw [discreteParetoSqPMF_apply]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ discreteParetoSq_weight_nonneg n),
      sum_range_discreteParetoSq_weight]
  have hlt : discreteParetoSqMeasure (Finset.range k : Set ℕ) ≠ ⊤ := measure_ne_top _ _
  have hmeas : discreteParetoSqMeasure {n : ℕ | k ≤ n} = ENNReal.ofReal (((k + 1 : ℝ) ^ 2)⁻¹) := by
    rw [hcompl, measure_compl (Finset.range k).measurableSet hlt, measure_univ, hfin]
    have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    have hnonneg : 0 ≤ 1 - (1 : ℝ) / ((k + 1 : ℝ) ^ 2) := by
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hsq : (1 : ℝ) ≤ (k + 1 : ℝ) ^ 2 := by nlinarith
      exact sub_nonneg.mpr (div_le_one_of_le₀ hsq (by positivity))
    rw [h1, ← ENNReal.ofReal_sub 1 hnonneg]
    congr 1
    ring
  rw [measureReal_def, hmeas, ENNReal.toReal_ofReal (by positivity)]

/-- Exact power-law tail asymptotic of `discreteParetoSqMeasure` with exponent `-2` and leading
constant `1`. -/
theorem discreteParetoSqMeasure_tail_asymp :
    Tendsto (fun k : ℕ ↦
      discreteParetoSqMeasure.real {n : ℕ | k ≤ n} / (1 * (k : ℝ) ^ (-(2 : ℝ))))
      atTop (𝓝 1) := by
  have heq : (fun k : ℕ ↦
      discreteParetoSqMeasure.real {n : ℕ | k ≤ n} / (1 * (k : ℝ) ^ (-(2 : ℝ)))) =ᶠ[atTop]
      fun k : ℕ ↦ ((1 + (k : ℝ)⁻¹)⁻¹) ^ 2 := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    rw [discreteParetoSqMeasure_real_Ici, one_mul, Real.rpow_neg hkpos.le,
      show (k : ℝ) ^ (2 : ℝ) = (k : ℝ) ^ 2 by norm_cast]
    field_simp
  refine Tendsto.congr' heq.symm ?_
  have hinv : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) + (k : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hinv
  rw [add_zero] at h1
  simpa using (h1.inv₀ one_ne_zero).pow 2

/-- Regular variation of index `-2` for the continuous upper-tail function of
`discreteParetoSqMeasure`. -/
theorem discreteParetoSqMeasure_isRegularlyVarying :
    Asymptotics.IsRegularlyVarying
      (fun t : ℝ ↦ discreteParetoSqMeasure.real {n : ℕ | t ≤ (n : ℝ)}) (-2) := by
  refine (Asymptotics.isRegularlyVarying_rpow (-2)).of_isEquivalent ?_
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have heq : (fun t : ℝ ↦
        discreteParetoSqMeasure.real {n : ℕ | t ≤ (n : ℝ)} / t ^ (-2 : ℝ)) =ᶠ[atTop]
        fun t : ℝ ↦ (t / ((⌈t⌉₊ : ℝ) + 1)) ^ 2 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hset : {n : ℕ | t ≤ (n : ℝ)} = {n : ℕ | ⌈t⌉₊ ≤ n} := by
        ext n; exact (Nat.ceil_le (a := t) (n := n)).symm
      rw [hset, discreteParetoSqMeasure_real_Ici, Real.rpow_neg ht.le,
        show t ^ (2 : ℝ) = t ^ 2 by norm_cast]
      field_simp
    refine Tendsto.congr' heq.symm ?_
    have hratio : Tendsto (fun t : ℝ ↦ t / ((⌈t⌉₊ : ℝ) + 1)) atTop (𝓝 1) := by
      have hlow : Tendsto (fun t : ℝ ↦ t / (t + 2)) atTop (𝓝 1) := by
        have h1 : (fun t : ℝ ↦ t / (t + 2)) =ᶠ[atTop] fun t : ℝ ↦ (1 + 2 * t⁻¹)⁻¹ := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          field_simp
        refine Tendsto.congr' h1.symm ?_
        have h2 : Tendsto (fun t : ℝ ↦ (1 : ℝ) + 2 * t⁻¹) atTop (𝓝 (1 + 2 * 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
        rw [mul_zero, add_zero] at h2
        simpa using h2.inv₀ one_ne_zero
      have hhigh : Tendsto (fun t : ℝ ↦ t / (t + 1)) atTop (𝓝 1) := by
        have h1 : (fun t : ℝ ↦ t / (t + 1)) =ᶠ[atTop] fun t : ℝ ↦ (1 + t⁻¹)⁻¹ := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          field_simp
        refine Tendsto.congr' h1.symm ?_
        have h2 : Tendsto (fun t : ℝ ↦ (1 : ℝ) + t⁻¹) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add tendsto_inv_atTop_zero
        rw [add_zero] at h2
        simpa using h2.inv₀ one_ne_zero
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have hceil : (⌈t⌉₊ : ℝ) < t + 1 := Nat.ceil_lt_add_one ht.le
        exact div_le_div_of_nonneg_left ht.le (by positivity) (by linarith)
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have hceil : t ≤ (⌈t⌉₊ : ℝ) := Nat.le_ceil t
        exact div_le_div_of_nonneg_left ht.le (by positivity) (by linarith)
    simpa using hratio.pow 2
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (Real.rpow_pos_of_pos ht (-2)).ne'

/-- Positive witness: the first moment `1 + n` is integrable under `discreteParetoSqMeasure`. -/
theorem integrable_one_add_rpow_one_discreteParetoSqMeasure :
    Integrable (fun n : ℕ ↦ (1 + (n : ℝ)) ^ (1 : ℝ)) discreteParetoSqMeasure :=
  integrable_one_add_rpow_of_isRegularlyVarying (D := id) measurable_id
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (1 : ℝ) < 2)
    discreteParetoSqMeasure_isRegularlyVarying

/-- Sharpness witness: the second moment `(1 + n)^2` is not integrable under
`discreteParetoSqMeasure`. -/
theorem not_integrable_one_add_rpow_two_discreteParetoSqMeasure :
    ¬ Integrable (fun n : ℕ ↦ (1 + (n : ℝ)) ^ (2 : ℝ)) discreteParetoSqMeasure := by
  refine not_integrable_one_add_rpow_of_tail_ge (D := id) measurable_id
    (by norm_num : (0 : ℝ) < 2) le_rfl (by norm_num : (0 : ℝ) < (1 : ℝ) / 4) (k₀ := 1) ?_
  intro k hk
  change (1 : ℝ) / 4 * (k : ℝ) ^ (-(2 : ℝ)) ≤ discreteParetoSqMeasure.real {n : ℕ | k ≤ n}
  rw [discreteParetoSqMeasure_real_Ici]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := zero_lt_one.trans_le hk1
  rw [Real.rpow_neg hkpos.le, show (k : ℝ) ^ (2 : ℝ) = (k : ℝ) ^ 2 by norm_cast]
  have hsq : (k + 1 : ℝ) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by nlinarith
  have hinv : (4 * (k : ℝ) ^ 2)⁻¹ ≤ ((k + 1 : ℝ) ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) hsq
  calc
    (1 : ℝ) / 4 * ((k : ℝ) ^ 2)⁻¹ = (4 * (k : ℝ) ^ 2)⁻¹ := by ring
    _ ≤ ((k + 1 : ℝ) ^ 2)⁻¹ := hinv

end DiscreteParetoSq

end ProbabilityTheory
