module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Moments.Basic

/-!
# Janson's Exponential Tail Inequalities for Sums of Independent Exponentials

This module establishes Janson's one-sided exponential tail inequalities (Janson 2018,
*Statist. Probab. Lett.* 135, 1–6) for finite sums of independent exponential random variables with
arbitrary positive rates:

- **Concavity and convexity secant bounds**:
  - For `t > 0` and `0 < u ≤ u_*`, `log (1 + t * u) ≥ (u / u_*) * log (1 + t * u_*)` by concavity of
    `x ↦ log (1 + t * x)` on `(-t⁻¹, ∞)` vanishing at `0`.
  - For `t > 0` and `0 < u ≤ u_* < t⁻¹`, `-log (1 - t * u) ≤ (u / u_*) * (-log (1 - t * u_*))` by
    convexity of `x ↦ -log (1 - t * x)` on `(-∞, t⁻¹)` vanishing at `0`.
- **General-rate Janson exponential tail bounds**: for mutually independent random variables
  `(W i)_{i ∈ s}` on `(Ω, P)` indexed by a nonempty finite set `s` with
  `HasLaw (W i) (expMeasure (a i)) P`, minimum rate `a_* = s.inf' hs a > 0`, and mean
  `μ = ∑ i ∈ s, (a i)⁻¹ > 0`:
  - **Lower tail** (`0 < lam ≤ 1`):
    `P.real {ω | ∑ i ∈ s, W i ω ≤ lam * μ} ≤ exp (-a_* * μ * (lam - 1 - log lam))`
    and its `ENNReal` counterpart `P {ω | ∑ i ∈ s, W i ω ≤ lam * μ} ≤ ENNReal.ofReal (...)`.
  - **Upper tail** (`1 ≤ lam`):
    `P.real {ω | lam * μ ≤ ∑ i ∈ s, W i ω} ≤ exp (-a_* * μ * (lam - 1 - log lam))`
    and its `ENNReal` counterpart `P {ω | lam * μ ≤ ∑ i ∈ s, W i ω} ≤ ENNReal.ofReal (...)`.
- **Unit-rate and singleton specializations, and non-vacuity witness**:
  - Unit-rate (`a _ = 1`) specialization recovering the exact Cramér–Chernoff rate
    `s.card * (lam - 1 - log lam)`.
  - Singleton (`s = {i₀}`) base cases where `a_* = a i₀` and `μ = (a i₀)⁻¹`, reducing the exponent
    to `-(lam - 1 - log lam)`.
  - Concrete non-degeneracy witness on `Fin 2 → ℝ` with independent rates `1` and `2`, verifying
    positive tail probabilities and strictly nontrivial Janson bounds on both tails.

## Main declarations

- `ProbabilityTheory.iIndepFun.janson_expSum_lower_tail`,
  `ProbabilityTheory.iIndepFun.janson_expSum_lower_tail_ennreal`: Janson's lower-tail inequality
  for finite sums of independent exponential random variables in `ℝ` and `ℝ≥0∞`.
- `ProbabilityTheory.iIndepFun.janson_expSum_upper_tail`,
  `ProbabilityTheory.iIndepFun.janson_expSum_upper_tail_ennreal`: Janson's upper-tail inequality
  for finite sums of independent exponential random variables in `ℝ` and `ℝ≥0∞`.
- `ProbabilityTheory.iIndepFun.janson_unit_expSum_lower_tail`,
  `ProbabilityTheory.iIndepFun.janson_unit_expSum_upper_tail`: unit-rate specializations
  (`a _ = 1`).
- `ProbabilityTheory.iIndepFun.janson_expSum_lower_tail_singleton`,
  `ProbabilityTheory.iIndepFun.janson_expSum_upper_tail_singleton`: singleton base cases
  (`s = {i₀}`).
- `ProbabilityTheory.exists_nontrivial_janson_expSum_witness`: active `[Nontrivial]` two-variable
  witness on `Fin 2 → ℝ` with distinct rates `1` and `2`.
-/

public section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Private analytic and MGF helpers -/

section AnalyticHelpers

private lemma log_one_add_mul_ge_div_mul {t u uStar : ℝ} (ht : 0 < t) (hu : 0 < u)
    (huu : u ≤ uStar) :
    (u / uStar) * Real.log (1 + t * uStar) ≤ Real.log (1 + t * u) := by
  have huStar : 0 < uStar := hu.trans_le huu
  have hconc : ConcaveOn ℝ (Ioi (0 : ℝ)) Real.log := _root_.strictConcaveOn_log_Ioi.concaveOn
  have h1 : (1 : ℝ) ∈ Ioi (0 : ℝ) := zero_lt_one
  have h2 : 1 + t * u ∈ Ioi (0 : ℝ) := show 0 < 1 + t * u by positivity
  have h3 : 1 + t * uStar ∈ Ioi (0 : ℝ) := show 0 < 1 + t * uStar by positivity
  rcases huu.eq_or_lt with rfl | hlt
  · rw [div_self huStar.ne', one_mul]
  · have hslope := hconc.slope_anti_adjacent (x := 1) (y := 1 + t * u) (z := 1 + t * uStar)
      h1 h3 (by linarith [mul_pos ht hu]) (by linarith [mul_lt_mul_of_pos_left hlt ht])
    simp only [Real.log_one, sub_zero, add_sub_cancel_left] at hslope
    have h12 : (Real.log (1 + t * uStar) - Real.log (1 + t * u)) / (t * (uStar - u)) ≤
        Real.log (1 + t * u) / (t * u) := by
      have : (1 + t * uStar) - (1 + t * u) = t * (uStar - u) := by ring
      rwa [this] at hslope
    have htu_pos : 0 < t * u := mul_pos ht hu
    have hdiff_pos : 0 < t * (uStar - u) := mul_pos ht (sub_pos.mpr hlt)
    have hcross : (Real.log (1 + t * uStar) - Real.log (1 + t * u)) * (t * u) ≤
        Real.log (1 + t * u) * (t * (uStar - u)) :=
      (div_le_div_iff₀ hdiff_pos htu_pos).mp h12
    have hmul : u * Real.log (1 + t * uStar) ≤ uStar * Real.log (1 + t * u) := by
      nlinarith [show (Real.log (1 + t * uStar) - Real.log (1 + t * u)) * (t * u) -
          Real.log (1 + t * u) * (t * (uStar - u)) =
          t * (u * Real.log (1 + t * uStar) - uStar * Real.log (1 + t * u)) by ring]
    rw [div_mul_eq_mul_div, div_le_iff₀ huStar]
    linarith [mul_comm uStar (Real.log (1 + t * u))]

private lemma neg_log_one_sub_mul_le_div_mul {t u uStar : ℝ} (ht : 0 < t) (hu : 0 < u)
    (huu : u ≤ uStar) (huStar_lt : t * uStar < 1) :
    -Real.log (1 - t * u) ≤ (u / uStar) * (-Real.log (1 - t * uStar)) := by
  have huStar : 0 < uStar := hu.trans_le huu
  have h1uStar : 0 < 1 - t * uStar := sub_pos.mpr huStar_lt
  have h1u : 0 < 1 - t * u := by nlinarith
  have hconc : ConcaveOn ℝ (Ioi (0 : ℝ)) Real.log := _root_.strictConcaveOn_log_Ioi.concaveOn
  rcases huu.eq_or_lt with rfl | hlt
  · rw [div_self huStar.ne', one_mul]
  · have hslope := hconc.slope_anti_adjacent (x := 1 - t * uStar) (y := 1 - t * u) (z := 1)
      h1uStar zero_lt_one (by linarith [mul_lt_mul_of_pos_left hlt ht])
      (by linarith [mul_pos ht hu])
    simp only [Real.log_one, zero_sub] at hslope
    have hnum1 : 1 - (1 - t * u) = t * u := by ring
    have hnum2 : (1 - t * u) - (1 - t * uStar) = t * (uStar - u) := by ring
    rw [hnum1, hnum2] at hslope
    have htu_pos : 0 < t * u := mul_pos ht hu
    have hdiff_pos : 0 < t * (uStar - u) := mul_pos ht (sub_pos.mpr hlt)
    have hcross : (-Real.log (1 - t * u)) * (t * (uStar - u)) ≤
        (Real.log (1 - t * u) - Real.log (1 - t * uStar)) * (t * u) :=
      (div_le_div_iff₀ htu_pos hdiff_pos).mp hslope
    have hmul : uStar * (-Real.log (1 - t * u)) ≤ u * (-Real.log (1 - t * uStar)) := by
      nlinarith [show (-Real.log (1 - t * u)) * (t * (uStar - u)) -
          (Real.log (1 - t * u) - Real.log (1 - t * uStar)) * (t * u) =
          t * (uStar * (-Real.log (1 - t * u)) - u * (-Real.log (1 - t * uStar))) by ring]
    rw [div_mul_eq_mul_div, le_div_iff₀ huStar]
    linarith [mul_comm (-Real.log (1 - t * u)) uStar]

private lemma hasLaw_identDistrib_id {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {X : Ω → ℝ} (hX : HasLaw X μ P) :
    IdentDistrib X id P μ :=
  ⟨hX.aemeasurable, measurable_id.aemeasurable, by rw [hX.map_eq, Measure.map_id]⟩

private lemma integrable_and_mgf_sum_expMeasure_of_lt {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ι → Ω → ℝ} {a : ι → ℝ} (hindep : iIndepFun W P) {s : Finset ι}
    (hlaw : ∀ i ∈ s, HasLaw (W i) (expMeasure (a i)) P) {θ : ℝ}
    (hθ : ∀ i ∈ s, θ < a i) :
    Integrable (fun ω ↦ Real.exp (θ * ∑ i ∈ s, W i ω)) P ∧
      mgf (fun ω ↦ ∑ i ∈ s, W i ω) P θ =
        Real.exp (-∑ i ∈ s, Real.log (1 - θ / a i)) := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have ha : ∀ i ∈ s, 0 < a i := fun i hi ↦ TauCeti.Probability.pos_of_hasLaw_expMeasure (hlaw i hi)
  have hmeas : ∀ i ∈ s, AEMeasurable (W i) P := fun i hi ↦ (hlaw i hi).aemeasurable
  have hint_i : ∀ i ∈ s, Integrable (fun ω ↦ Real.exp (θ * W i ω)) P := fun i hi ↦
    ((hasLaw_identDistrib_id (hlaw i hi)).comp (measurable_const_mul θ).exp).integrable_iff.mpr
      ((TauCeti.Probability.integrable_exp_mul_expMeasure_iff (ha i hi)).mpr (hθ i hi))
  have hmgf_i : ∀ i ∈ s, mgf (W i) P θ = Real.exp (-Real.log (1 - θ / a i)) := fun i hi ↦ by
    have hai := ha i hi
    have hsub : 0 < 1 - θ / a i := sub_pos.mpr ((div_lt_one hai).mpr (hθ i hi))
    have hdiv_eq : a i / (a i - θ) = (1 - θ / a i)⁻¹ := by
      have hne : a i - θ ≠ 0 := sub_ne_zero.mpr (hθ i hi).ne'
      field_simp [hai.ne', hne]
    rw [mgf_congr_of_identDistrib (W i) id (hasLaw_identDistrib_id (hlaw i hi)) θ,
      TauCeti.Probability.mgf_id_expMeasure hai (hθ i hi), hdiv_eq,
      ← Real.exp_log (inv_pos.mpr hsub), Real.log_inv]
  refine ⟨?_, ?_⟩
  · simpa only [Finset.sum_apply] using
      hindep.integrable_exp_mul_sum_of_aemeasurable hmeas hint_i
  · rw [hindep.mgf_sum_of_aemeasurable hmeas, Finset.prod_congr rfl hmgf_i,
      ← Real.exp_sum, Finset.sum_neg_distrib]

end AnalyticHelpers

/-! ### Janson's exponential tail inequalities -/

namespace iIndepFun

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ι → Ω → ℝ} {a : ι → ℝ}

/-- **Janson's lower-tail inequality for sums of independent exponential random variables**:
if `(W i)_{i ∈ s}` are mutually independent on `(Ω, P)` indexed by a nonempty finite set `s`, each
`W i` (`i ∈ s`) has law `expMeasure (a i)`, `a_* = s.inf' hs a` is the minimum rate, and
`μ = ∑ i ∈ s, (a i)⁻¹` is the mean of the sum, then for every `lam ∈ (0, 1]`,
`P.real {ω | ∑ i ∈ s, W i ω ≤ lam * μ} ≤ exp (-a_* * μ * (lam - 1 - log lam))`. -/
theorem janson_expSum_lower_tail (hindep : iIndepFun W P) {s : Finset ι} (hs : s.Nonempty)
    (hlaw : ∀ i ∈ s, HasLaw (W i) (expMeasure (a i)) P) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    P.real {ω | ∑ i ∈ s, W i ω ≤ lam * (∑ i ∈ s, (a i)⁻¹)} ≤
      Real.exp (-(s.inf' hs a) * (∑ i ∈ s, (a i)⁻¹) * (lam - 1 - Real.log lam)) := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have ha : ∀ i ∈ s, 0 < a i := fun i hi ↦ TauCeti.Probability.pos_of_hasLaw_expMeasure (hlaw i hi)
  set aStar : ℝ := s.inf' hs a
  set μ : ℝ := ∑ i ∈ s, (a i)⁻¹
  have haStar_pos : 0 < aStar := (Finset.lt_inf'_iff hs).mpr ha
  have hμ_pos : 0 < μ := Finset.sum_pos (fun i hi ↦ inv_pos.mpr (ha i hi)) hs
  rcases hlam1.eq_or_lt with rfl | hlam_lt1
  · simp only [sub_self, Real.log_one, mul_zero, Real.exp_zero]
    exact measureReal_le_one
  · set t : ℝ := aStar * (lam⁻¹ - 1)
    have hlam_inv_gt1 : 1 < lam⁻¹ := (one_lt_inv₀ hlam0).mpr hlam_lt1
    have ht_pos : 0 < t := mul_pos haStar_pos (sub_pos.mpr hlam_inv_gt1)
    obtain ⟨hsum_int, hmgf_sum⟩ := integrable_and_mgf_sum_expMeasure_of_lt hindep hlaw
      (θ := -t) fun i hi ↦ by linarith [ha i hi]
    have hmarkov := measure_le_le_exp_mul_mgf (lam * μ) (neg_nonpos.mpr ht_pos.le) hsum_int
    have hlog_bound : ∀ i ∈ s,
        (aStar / a i) * Real.log (lam⁻¹) ≤ Real.log (1 + t / a i) := fun i hi ↦ by
      have hai := ha i hi
      have haStar_le : aStar ≤ a i := Finset.inf'_le a hi
      have hsec := log_one_add_mul_ge_div_mul ht_pos (inv_pos.mpr hai)
        (inv_anti₀ haStar_pos haStar_le)
      have hdiv_eq : (a i)⁻¹ / aStar⁻¹ = aStar / a i := inv_div_inv (a i) aStar
      have h1_star : 1 + t * aStar⁻¹ = lam⁻¹ := by
        dsimp only [t]
        field_simp [haStar_pos.ne']
        ring
      have h1_i : 1 + t * (a i)⁻¹ = 1 + t / a i := by ring
      rwa [hdiv_eq, h1_star, h1_i] at hsec
    have hsum_log : -aStar * μ * Real.log lam ≤ ∑ i ∈ s, Real.log (1 + t / a i) := by
      have hsum_ge := Finset.sum_le_sum hlog_bound
      have hfactor : ∑ i ∈ s, (aStar / a i) * Real.log (lam⁻¹) =
          aStar * μ * Real.log (lam⁻¹) := by
        simp only [div_eq_mul_inv, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, μ]
      rw [hfactor, Real.log_inv] at hsum_ge
      linarith [show aStar * μ * -Real.log lam = -aStar * μ * Real.log lam by ring]
    have hsum_eq : ∑ i ∈ s, Real.log (1 - -t / a i) = ∑ i ∈ s, Real.log (1 + t / a i) :=
      Finset.sum_congr rfl fun _ _ ↦ by congr 1; ring
    have ht_lam : t * (lam * μ) = aStar * μ * (1 - lam) := by
      dsimp only [t]
      field_simp [hlam0.ne']
    refine hmarkov.trans ?_
    rw [hmgf_sum, hsum_eq, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    simp only [neg_neg, ht_lam]
    linarith

/-- **`ENNReal` form of Janson's lower-tail inequality** for sums of independent exponential random
variables. -/
theorem janson_expSum_lower_tail_ennreal (hindep : iIndepFun W P) {s : Finset ι} (hs : s.Nonempty)
    (hlaw : ∀ i ∈ s, HasLaw (W i) (expMeasure (a i)) P) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    P {ω | ∑ i ∈ s, W i ω ≤ lam * (∑ i ∈ s, (a i)⁻¹)} ≤
      ENNReal.ofReal
        (Real.exp (-(s.inf' hs a) * (∑ i ∈ s, (a i)⁻¹) * (lam - 1 - Real.log lam))) := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
  exact ENNReal.ofReal_le_ofReal (hindep.janson_expSum_lower_tail hs hlaw hlam0 hlam1)

/-- **Janson's upper-tail inequality for sums of independent exponential random variables**:
if `(W i)_{i ∈ s}` are mutually independent on `(Ω, P)` indexed by a nonempty finite set `s`, each
`W i` (`i ∈ s`) has law `expMeasure (a i)`, `a_* = s.inf' hs a` is the minimum rate, and
`μ = ∑ i ∈ s, (a i)⁻¹` is the mean of the sum, then for every `lam ≥ 1`,
`P.real {ω | lam * μ ≤ ∑ i ∈ s, W i ω} ≤ exp (-a_* * μ * (lam - 1 - log lam))`. -/
theorem janson_expSum_upper_tail (hindep : iIndepFun W P) {s : Finset ι} (hs : s.Nonempty)
    (hlaw : ∀ i ∈ s, HasLaw (W i) (expMeasure (a i)) P) {lam : ℝ} (hlam1 : 1 ≤ lam) :
    P.real {ω | lam * (∑ i ∈ s, (a i)⁻¹) ≤ ∑ i ∈ s, W i ω} ≤
      Real.exp (-(s.inf' hs a) * (∑ i ∈ s, (a i)⁻¹) * (lam - 1 - Real.log lam)) := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have ha : ∀ i ∈ s, 0 < a i := fun i hi ↦ TauCeti.Probability.pos_of_hasLaw_expMeasure (hlaw i hi)
  set aStar : ℝ := s.inf' hs a
  set μ : ℝ := ∑ i ∈ s, (a i)⁻¹
  have haStar_pos : 0 < aStar := (Finset.lt_inf'_iff hs).mpr ha
  have hμ_pos : 0 < μ := Finset.sum_pos (fun i hi ↦ inv_pos.mpr (ha i hi)) hs
  rcases hlam1.eq_or_lt with rfl | hlam_gt1
  · simp only [sub_self, Real.log_one, mul_zero, Real.exp_zero]
    exact measureReal_le_one
  · have hlam_pos : 0 < lam := zero_lt_one.trans hlam_gt1
    set t : ℝ := aStar * (1 - lam⁻¹)
    have hlam_inv_lt1 : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam_gt1
    have ht_pos : 0 < t := mul_pos haStar_pos (sub_pos.mpr hlam_inv_lt1)
    have ht_lt_aStar : t < aStar := by
      dsimp only [t]
      nlinarith [inv_pos.mpr hlam_pos]
    have ht_lt : ∀ i ∈ s, t < a i := fun i hi ↦ ht_lt_aStar.trans_le (Finset.inf'_le a hi)
    obtain ⟨hsum_int, hmgf_sum⟩ := integrable_and_mgf_sum_expMeasure_of_lt hindep hlaw ht_lt
    have hmarkov := measure_ge_le_exp_mul_mgf (lam * μ) ht_pos.le hsum_int
    have hlog_bound : ∀ i ∈ s,
        -Real.log (1 - t / a i) ≤ (aStar / a i) * Real.log lam := fun i hi ↦ by
      have hai := ha i hi
      have haStar_le : aStar ≤ a i := Finset.inf'_le a hi
      have htaStar : t * aStar⁻¹ < 1 := by
        rw [← div_eq_mul_inv, div_lt_one haStar_pos]
        exact ht_lt_aStar
      have hsec := neg_log_one_sub_mul_le_div_mul ht_pos (inv_pos.mpr hai)
        (inv_anti₀ haStar_pos haStar_le) htaStar
      have hdiv_eq : (a i)⁻¹ / aStar⁻¹ = aStar / a i := inv_div_inv (a i) aStar
      have h1_star : 1 - t * aStar⁻¹ = lam⁻¹ := by
        dsimp only [t]
        field_simp [haStar_pos.ne']
        ring
      have h1_i : 1 - t * (a i)⁻¹ = 1 - t / a i := by ring
      rwa [hdiv_eq, h1_star, Real.log_inv, neg_neg, h1_i] at hsec
    have hsum_log : -∑ i ∈ s, Real.log (1 - t / a i) ≤ aStar * μ * Real.log lam := by
      have hsum_le := Finset.sum_le_sum hlog_bound
      have hfactor : ∑ i ∈ s, (aStar / a i) * Real.log lam = aStar * μ * Real.log lam := by
        simp only [div_eq_mul_inv, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, μ]
      rw [Finset.sum_neg_distrib, hfactor] at hsum_le
      exact hsum_le
    have ht_lam : -t * (lam * μ) = -aStar * μ * (lam - 1) := by
      dsimp only [t]
      field_simp [hlam_pos.ne']
    refine hmarkov.trans ?_
    rw [hmgf_sum, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [ht_lam]
    linarith

/-- **`ENNReal` form of Janson's upper-tail inequality** for sums of independent exponential random
variables. -/
theorem janson_expSum_upper_tail_ennreal (hindep : iIndepFun W P) {s : Finset ι} (hs : s.Nonempty)
    (hlaw : ∀ i ∈ s, HasLaw (W i) (expMeasure (a i)) P) {lam : ℝ} (hlam1 : 1 ≤ lam) :
    P {ω | lam * (∑ i ∈ s, (a i)⁻¹) ≤ ∑ i ∈ s, W i ω} ≤
      ENNReal.ofReal
        (Real.exp (-(s.inf' hs a) * (∑ i ∈ s, (a i)⁻¹) * (lam - 1 - Real.log lam))) := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
  exact ENNReal.ofReal_le_ofReal (hindep.janson_expSum_upper_tail hs hlaw hlam1)

/-! ### Unit-rate and singleton specializations -/

/-- **Unit-rate lower-tail specialization**: for mutually independent unit-rate exponential
variables `(W i)_{i ∈ s}` (`s` nonempty) and `lam ∈ (0, 1]`,
`P.real {ω | ∑ i ∈ s, W i ω ≤ lam * s.card} ≤ exp (-s.card * (lam - 1 - log lam))`. -/
theorem janson_unit_expSum_lower_tail (hindep : iIndepFun W P) {s : Finset ι} (hs : s.Nonempty)
    (hlaw : ∀ i ∈ s, HasLaw (W i) (expMeasure 1) P) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    P.real {ω | ∑ i ∈ s, W i ω ≤ lam * (s.card : ℝ)} ≤
      Real.exp (-(s.card : ℝ) * (lam - 1 - Real.log lam)) := by
  have h := hindep.janson_expSum_lower_tail (a := fun _ ↦ (1 : ℝ)) hs hlaw hlam0 hlam1
  have hinf : s.inf' hs (fun _ ↦ (1 : ℝ)) = 1 :=
    le_antisymm (Finset.inf'_le (fun _ ↦ (1 : ℝ)) hs.choose_spec)
      ((Finset.le_inf'_iff hs (fun _ ↦ (1 : ℝ))).mpr fun _ _ ↦ le_rfl)
  have hsum : (∑ _i ∈ s, (1 : ℝ)⁻¹) = (s.card : ℝ) := by simp
  rwa [hinf, hsum, neg_one_mul] at h

/-- **Unit-rate upper-tail specialization**: for mutually independent unit-rate exponential
variables `(W i)_{i ∈ s}` (`s` nonempty) and `lam ≥ 1`,
`P.real {ω | lam * s.card ≤ ∑ i ∈ s, W i ω} ≤ exp (-s.card * (lam - 1 - log lam))`. -/
theorem janson_unit_expSum_upper_tail (hindep : iIndepFun W P) {s : Finset ι} (hs : s.Nonempty)
    (hlaw : ∀ i ∈ s, HasLaw (W i) (expMeasure 1) P) {lam : ℝ} (hlam1 : 1 ≤ lam) :
    P.real {ω | lam * (s.card : ℝ) ≤ ∑ i ∈ s, W i ω} ≤
      Real.exp (-(s.card : ℝ) * (lam - 1 - Real.log lam)) := by
  have h := hindep.janson_expSum_upper_tail (a := fun _ ↦ (1 : ℝ)) hs hlaw hlam1
  have hinf : s.inf' hs (fun _ ↦ (1 : ℝ)) = 1 :=
    le_antisymm (Finset.inf'_le (fun _ ↦ (1 : ℝ)) hs.choose_spec)
      ((Finset.le_inf'_iff hs (fun _ ↦ (1 : ℝ))).mpr fun _ _ ↦ le_rfl)
  have hsum : (∑ _i ∈ s, (1 : ℝ)⁻¹) = (s.card : ℝ) := by simp
  rwa [hinf, hsum, neg_one_mul] at h

/-- **Singleton lower-tail base case**: for a single exponential variable `W i₀` of rate `r`,
`P.real {ω | W i₀ ω ≤ lam * r⁻¹} ≤ exp (-(lam - 1 - log lam))` for `0 < lam ≤ 1`. -/
theorem janson_expSum_lower_tail_singleton (hindep : iIndepFun W P) {i₀ : ι} {r : ℝ}
    (hlaw : HasLaw (W i₀) (expMeasure r) P) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    P.real {ω | W i₀ ω ≤ lam * r⁻¹} ≤ Real.exp (-(lam - 1 - Real.log lam)) := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hr : 0 < r := TauCeti.Probability.pos_of_hasLaw_expMeasure hlaw
  have h := hindep.janson_expSum_lower_tail (a := fun _ ↦ r) (Finset.singleton_nonempty i₀)
    (fun i hi ↦ by rw [Finset.mem_singleton.mp hi]; exact hlaw) hlam0 hlam1
  simp only [Finset.sum_singleton, Finset.inf'_singleton] at h
  have hcancel : -r * r⁻¹ = -1 := by field_simp [hr.ne']
  rwa [hcancel, neg_one_mul] at h

/-- **Singleton upper-tail base case**: for a single exponential variable `W i₀` of rate `r`,
`P.real {ω | lam * r⁻¹ ≤ W i₀ ω} ≤ exp (-(lam - 1 - log lam))` for `1 ≤ lam`. -/
theorem janson_expSum_upper_tail_singleton (hindep : iIndepFun W P) {i₀ : ι} {r : ℝ}
    (hlaw : HasLaw (W i₀) (expMeasure r) P) {lam : ℝ} (hlam1 : 1 ≤ lam) :
    P.real {ω | lam * r⁻¹ ≤ W i₀ ω} ≤ Real.exp (-(lam - 1 - Real.log lam)) := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hr : 0 < r := TauCeti.Probability.pos_of_hasLaw_expMeasure hlaw
  have h := hindep.janson_expSum_upper_tail (a := fun _ ↦ r) (Finset.singleton_nonempty i₀)
    (fun i hi ↦ by rw [Finset.mem_singleton.mp hi]; exact hlaw) hlam1
  simp only [Finset.sum_singleton, Finset.inf'_singleton] at h
  have hcancel : -r * r⁻¹ = -1 := by field_simp [hr.ne']
  rwa [hcancel, neg_one_mul] at h

end iIndepFun

/-! ### Non-degeneracy witness with distinct exponential rates -/

/-- **Two-variable non-degeneracy witness on `Fin 2 → ℝ` with distinct rates `1` and `2`**:
under the product measure `P = Measure.pi ![expMeasure 1, expMeasure 2]` with coordinate projections
`W i ω = ω i`, the minimum rate is `a_* = 1`, the mean is `μ = 3 / 2`, both the lower tail at
`lam = 1 / 2` and the upper tail at `lam = 2` have strictly positive probability and obey Janson's
bounds with rates strictly below `1`, and Janson's upper-tail exponent strictly improves upon the
uniform minimum-rate bound `exp (-2 * (lam - 1 - log lam))`. -/
theorem exists_nontrivial_janson_expSum_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (W : Fin 2 → Ω → ℝ) (a : Fin 2 → ℝ),
      iIndepFun W P ∧ (∀ i, HasLaw (W i) (expMeasure (a i)) P) ∧
      a 0 = 1 ∧ a 1 = 2 ∧
      (Finset.univ.inf' Finset.univ_nonempty a) = 1 ∧
      (∑ i : Fin 2, (a i)⁻¹) = 3 / 2 ∧
      0 < P.real {ω | ∑ i : Fin 2, W i ω ≤ (1 / 2 : ℝ) * (3 / 2 : ℝ)} ∧
      P.real {ω | ∑ i : Fin 2, W i ω ≤ (1 / 2 : ℝ) * (3 / 2 : ℝ)} ≤
        Real.exp (-(1 : ℝ) * (3 / 2 : ℝ) * ((1 / 2 : ℝ) - 1 - Real.log (1 / 2 : ℝ))) ∧
      Real.exp (-(1 : ℝ) * (3 / 2 : ℝ) * ((1 / 2 : ℝ) - 1 - Real.log (1 / 2 : ℝ))) < 1 ∧
      0 < P.real {ω | (2 : ℝ) * (3 / 2 : ℝ) ≤ ∑ i : Fin 2, W i ω} ∧
      P.real {ω | (2 : ℝ) * (3 / 2 : ℝ) ≤ ∑ i : Fin 2, W i ω} ≤
        Real.exp (-(1 : ℝ) * (3 / 2 : ℝ) * ((2 : ℝ) - 1 - Real.log (2 : ℝ))) ∧
      Real.exp (-(1 : ℝ) * (3 / 2 : ℝ) * ((2 : ℝ) - 1 - Real.log (2 : ℝ))) < 1 ∧
      Real.exp (-(2 : ℝ) * ((2 : ℝ) - 1 - Real.log (2 : ℝ))) <
        Real.exp (-(1 : ℝ) * (3 / 2 : ℝ) * ((2 : ℝ) - 1 - Real.log (2 : ℝ))) := by
  let a : Fin 2 → ℝ := ![1, 2]
  have ha0 : a 0 = 1 := rfl
  have ha1 : a 1 = 2 := rfl
  have ha_pos : ∀ i : Fin 2, 0 < a i := fun i ↦ by fin_cases i <;> norm_num [a]
  have _ : ∀ i : Fin 2, IsProbabilityMeasure (expMeasure (a i)) := fun i ↦
    isProbabilityMeasure_expMeasure (ha_pos i)
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun i ↦ expMeasure (a i)
  let W : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
  have hindep : iIndepFun W P := iIndepFun_pi (X := fun _ x ↦ x) fun _ ↦ measurable_id.aemeasurable
  have hlaw : ∀ i : Fin 2, HasLaw (W i) (expMeasure (a i)) P := fun i ↦
    (measurePreserving_eval (fun j ↦ expMeasure (a j)) i).hasLaw
  have hinf : (Finset.univ.inf' Finset.univ_nonempty a) = 1 := by
    refine le_antisymm (Finset.inf'_le a (Finset.mem_univ (0 : Fin 2))) ?_
    rw [Finset.le_inf'_iff]
    intro i _
    fin_cases i <;> norm_num [a]
  have hmean : (∑ i : Fin 2, (a i)⁻¹) = 3 / 2 := by
    simp only [Fin.sum_univ_two, ha0, ha1]
    norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt1 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp zero_lt_two]
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
    rw [lt_log_iff_exp_lt zero_lt_two]
    have hsq : Real.exp (1 / 2 : ℝ) ^ (2 : ℕ) < (2 : ℝ) ^ (2 : ℕ) := by
      rw [← Real.exp_nat_mul]
      norm_num
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlow_pos : 0 < P.real {ω | ∑ i : Fin 2, W i ω ≤ (1 / 2 : ℝ) * (3 / 2 : ℝ)} := by
    have hbox : (Set.univ.pi fun _ : Fin 2 ↦ Set.Ioc (0 : ℝ) (3 / 8)) ⊆
        {ω | ∑ i : Fin 2, W i ω ≤ (1 / 2 : ℝ) * (3 / 2 : ℝ)} := fun ω hω ↦ by
      simp only [Set.mem_pi, Set.mem_univ, Set.mem_Ioc, forall_true_left] at hω
      simp only [Set.mem_ofPred_eq, Fin.sum_univ_two, W]
      linarith [(hω 0).2, (hω 1).2]
    have hbox_meas : P.real (Set.univ.pi fun _ : Fin 2 ↦ Set.Ioc (0 : ℝ) (3 / 8)) =
        ∏ i : Fin 2, (expMeasure (a i)).real (Set.Ioc (0 : ℝ) (3 / 8)) := by
      simp only [P, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    have hterm : ∀ i : Fin 2, 0 < (expMeasure (a i)).real (Set.Ioc (0 : ℝ) (3 / 8)) := fun i ↦ by
      have hdiff : Set.Ioc (0 : ℝ) (3 / 8) = Set.Iic (3 / 8) \ Set.Iic 0 := by
        ext x; simp
      rw [hdiff, measureReal_sdiff (Iic_subset_Iic.mpr (by norm_num)) measurableSet_Iic,
        ← cdf_eq_real, ← cdf_eq_real, cdf_expMeasure_eq (ha_pos i), cdf_expMeasure_eq (ha_pos i),
        ite_eq_left (by norm_num : (0 : ℝ) ≤ 3 / 8), ite_eq_left le_rfl]
      simp only [mul_zero, neg_zero, Real.exp_zero, sub_self, sub_zero, sub_pos]
      exact Real.exp_lt_one_iff.mpr (by nlinarith [ha_pos i])
    refine lt_of_lt_of_le ?_ (measureReal_mono hbox)
    rw [hbox_meas]
    exact Finset.prod_pos fun i _ ↦ hterm i
  have hlow_bound : P.real {ω | ∑ i : Fin 2, W i ω ≤ (1 / 2 : ℝ) * (3 / 2 : ℝ)} ≤
      Real.exp (-(1 : ℝ) * (3 / 2 : ℝ) * ((1 / 2 : ℝ) - 1 - Real.log (1 / 2 : ℝ))) := by
    have h := hindep.janson_expSum_lower_tail (s := Finset.univ) (lam := 1 / 2)
      Finset.univ_nonempty (fun i _ ↦ hlaw i) (by norm_num) (by norm_num)
    rwa [hinf, hmean] at h
  have hlow_lt1 :
      Real.exp (-(1 : ℝ) * (3 / 2 : ℝ) * ((1 / 2 : ℝ) - 1 - Real.log (1 / 2 : ℝ))) < 1 := by
    rw [Real.exp_lt_one_iff, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    linarith
  have hup_pos : 0 < P.real {ω | (2 : ℝ) * (3 / 2 : ℝ) ≤ ∑ i : Fin 2, W i ω} := by
    have hbox : (Set.univ.pi fun _ : Fin 2 ↦ Set.Ioi (3 / 2 : ℝ)) ⊆
        {ω | (2 : ℝ) * (3 / 2 : ℝ) ≤ ∑ i : Fin 2, W i ω} := fun ω hω ↦ by
      simp only [Set.mem_pi, Set.mem_univ, Set.mem_Ioi, forall_true_left] at hω
      simp only [Set.mem_ofPred_eq, Fin.sum_univ_two, W]
      linarith [(hω 0).le, (hω 1).le]
    have hbox_meas : P.real (Set.univ.pi fun _ : Fin 2 ↦ Set.Ioi (3 / 2 : ℝ)) =
        ∏ i : Fin 2, (expMeasure (a i)).real (Set.Ioi (3 / 2 : ℝ)) := by
      simp only [P, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    have hterm : ∀ i : Fin 2, 0 < (expMeasure (a i)).real (Set.Ioi (3 / 2 : ℝ)) := fun i ↦ by
      rw [TauCeti.Probability.measureReal_Ioi_expMeasure (ha_pos i),
        ite_eq_left (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.exp_pos _
    refine lt_of_lt_of_le ?_ (measureReal_mono hbox)
    rw [hbox_meas]
    exact Finset.prod_pos fun i _ ↦ hterm i
  have hup_bound : P.real {ω | (2 : ℝ) * (3 / 2 : ℝ) ≤ ∑ i : Fin 2, W i ω} ≤
      Real.exp (-(1 : ℝ) * (3 / 2 : ℝ) * ((2 : ℝ) - 1 - Real.log (2 : ℝ))) := by
    have h := hindep.janson_expSum_upper_tail (s := Finset.univ) (lam := 2)
      Finset.univ_nonempty (fun i _ ↦ hlaw i) (by norm_num)
    rwa [hinf, hmean] at h
  have hup_lt1 :
      Real.exp (-(1 : ℝ) * (3 / 2 : ℝ) * ((2 : ℝ) - 1 - Real.log (2 : ℝ))) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hup_strict :
      Real.exp (-(2 : ℝ) * ((2 : ℝ) - 1 - Real.log (2 : ℝ))) <
        Real.exp (-(1 : ℝ) * (3 / 2 : ℝ) * ((2 : ℝ) - 1 - Real.log (2 : ℝ))) := by
    rw [Real.exp_lt_exp]
    linarith
  exact ⟨Fin 2 → ℝ, inferInstance, inferInstance, P, inferInstance, W, a,
    hindep, hlaw, ha0, ha1, hinf, hmean, hlow_pos, hlow_bound, hlow_lt1,
    hup_pos, hup_bound, hup_lt1, hup_strict⟩

end ProbabilityTheory
