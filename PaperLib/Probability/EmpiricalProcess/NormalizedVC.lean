module

public import PaperLib.Probability.EmpiricalProcess.Generalization
public import PaperLib.Probability.EmpiricalProcess.Shattering

import PaperLib.Probability.Distributions.BinomialMedian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Measure.Continuity
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Normalized Vapnik–Chervonenkis Empirical Concentration

Variance-adaptive relative empirical measure bounds for set families $\mathcal{C} \subseteq
\mathcal{P}(\alpha)$ of bounded Vapnik–Chervonenkis dimension (`HasVCDimLe 𝒞 d`) whose indicator
function class admits a countable pointwise-dense subclass
(`HasCountablePointwiseDense (indicatorClass 𝒞)`). Using the Kaas–Buhrman binomial median bounds
for ghost-sample symmetrization onto a common quadratic empirical discrepancy event, coordinate
Rademacher pair swapping on $\kappa \oplus \kappa$, and the Sauer–Shelah–Perles trace bound, every
$S \in \mathcal{C}$ simultaneously satisfies all four variance-normalized bounds involving
$P(S)$, $\hat{P}_x(S)$, $1 - P(S)$, and $1 - \hat{P}_x(S)$ at scale
`normalizedVCScale d (Fintype.card κ) δ` with probability at least $1 - \delta$.

## Main declarations

- `ProbabilityTheory.normalizedVCScale`: the fast-rate VC scale parameter
  `4 * (d * log (2 * n) + log (32 / δ)) / n`, together with `normalizedVCScale_def`,
  `normalizedVCScale_zero_sample`, `normalizedVCScale_pos`, `normalizedVCScale_nonneg`,
  `normalizedVCScale_mono_dim`, `normalizedVCScale_anti_delta`, and
  `tendsto_normalizedVCScale_atTop`.
- `ProbabilityTheory.ShattersSet.compl`, `ProbabilityTheory.HasVCDimLe.compl`,
  `ProbabilityTheory.hasVCDimLe_compl_iff`,
  `ProbabilityTheory.HasCountablePointwiseDense.indicatorClass_compl`,
  `ProbabilityTheory.hasCountablePointwiseDense_indicatorClass_compl_iff`: complement invariance
  of set shattering, VC dimension, and countable pointwise indicator density.
- `ProbabilityTheory.HasVCDimLe.measureReal_min_normalized_empiricalMeasure_ge`,
  `ProbabilityTheory.HasVCDimLe.measureReal_min_normalized_empiricalMeasure_ge_of_countable`:
  sharp two-branch normalized VC empirical concentration (`1 - δ / 4`) simultaneously controlling
  `empReal x S - P.real S` between `-min (√(τ * P.real S)) (τ + √(τ * empReal x S))` and
  `min (√(τ * empReal x S)) (τ + √(τ * P.real S))`.
- `ProbabilityTheory.HasVCDimLe.measureReal_normalized_empiricalMeasure_ge_one_sub_half`,
  `HasVCDimLe.measureReal_normalized_empiricalMeasure_ge_one_sub_half_of_countable`,
  `ProbabilityTheory.HasVCDimLe.measureReal_normalized_empiricalMeasure_ge`,
  `ProbabilityTheory.HasVCDimLe.measureReal_normalized_empiricalMeasure_ge_of_countable`:
  simultaneous four-inequality normalized VC empirical concentration (`1 - δ / 2` and `1 - δ`) for
  separable and countable measurable VC set classes.
- `ProbabilityTheory.hasCountablePointwiseDense_indicatorClass_closedLeftHalfRays`,
  `ProbabilityTheory.measureReal_normalized_empiricalMeasure_closedLeftHalfRays_ge`,
  `ProbabilityTheory.exists_uncountable_normalized_vc_closedLeftHalfRays_witness`: rational
  pointwise density and variance-adaptive concentration for the uncountable class of closed left
  half-rays on `ℝ`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open TauCeti.Probability (empiricalMeasureOfFintype)
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace ProbabilityTheory

/-! ### 1. Normalized VC Scale Parameter and Complement Invariance -/

section ScaleAndCompl

/-- Normalized Vapnik–Chervonenkis scale parameter
`4 * (d * log (2 * n) + log (32 / δ)) / n` (`0` when `n = 0`). -/
def normalizedVCScale (d n : ℕ) (δ : ℝ) : ℝ :=
  4 * ((d : ℝ) * Real.log (2 * (n : ℝ)) + Real.log (32 / δ)) / (n : ℝ)

/-- Definitional expansion of `normalizedVCScale`. -/
lemma normalizedVCScale_def (d n : ℕ) (δ : ℝ) :
    normalizedVCScale d n δ =
      4 * ((d : ℝ) * Real.log (2 * (n : ℝ)) + Real.log (32 / δ)) / (n : ℝ) := by
  rfl

/-- At zero sample size `n = 0`, `normalizedVCScale d 0 δ = 0`. -/
@[simp, grind =]
theorem normalizedVCScale_zero_sample (d : ℕ) (δ : ℝ) :
    normalizedVCScale d 0 δ = 0 := by
  simp [normalizedVCScale_def]

private lemma twelve_lt_mul_normalizedVCScale {d n : ℕ} {δ : ℝ} (hn : 1 ≤ n)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    12 < (n : ℝ) * normalizedVCScale d n δ := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hdlog : 0 ≤ (d : ℝ) * Real.log (2 * (n : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by linarith))
  have h32_le : (32 : ℝ) ≤ 32 / δ := by rw [le_div_iff₀ hδ0]; linarith
  have hlog32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlog : 3 < Real.log (32 / δ) :=
    (show (3 : ℝ) < Real.log 32 by linarith [Real.log_two_gt_d9]).trans_le
      (Real.log_le_log (by norm_num) h32_le)
  rw [normalizedVCScale_def, mul_div_cancel₀ _ hn_pos.ne']
  linarith

/-- Strict positivity of `normalizedVCScale d n δ` for `1 ≤ n` and `δ ∈ (0, 1]`. -/
theorem normalizedVCScale_pos {d n : ℕ} {δ : ℝ} (hn : 1 ≤ n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 < normalizedVCScale d n δ := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h12 := twelve_lt_mul_normalizedVCScale (d := d) hn hδ0 hδ1
  exact pos_of_mul_pos_right (by linarith) hn_pos.le

/-- Nonnegativity of `normalizedVCScale d n δ` for `1 ≤ n` and `δ ∈ (0, 1]`. -/
theorem normalizedVCScale_nonneg {d n : ℕ} {δ : ℝ} (hn : 1 ≤ n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 ≤ normalizedVCScale d n δ := by
  exact (normalizedVCScale_pos hn hδ0 hδ1).le

/-- Monotonicity of `normalizedVCScale` in the dimension bound `d` for `1 ≤ n`. -/
theorem normalizedVCScale_mono_dim {d₁ d₂ n : ℕ} {δ : ℝ} (hd : d₁ ≤ d₂) (hn : 1 ≤ n) :
    normalizedVCScale d₁ n δ ≤ normalizedVCScale d₂ n δ := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
  have hd' : (d₁ : ℝ) ≤ d₂ := by exact_mod_cast hd
  have hmul := mul_le_mul_of_nonneg_right hd' hlog
  rw [normalizedVCScale_def, normalizedVCScale_def]
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)

/-- Antitone dependence of `normalizedVCScale` on the confidence parameter `0 < δ₁ ≤ δ₂`. -/
theorem normalizedVCScale_anti_delta {d n : ℕ} {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂) :
    normalizedVCScale d n δ₂ ≤ normalizedVCScale d n δ₁ := by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · simp
  · have hδ₂ : 0 < δ₂ := hδ₁.trans_le hδ
    have hlog : Real.log (32 / δ₂) ≤ Real.log (32 / δ₁) :=
      Real.log_le_log (div_pos (by norm_num) hδ₂)
        (div_le_div_of_nonneg_left (by norm_num) hδ₁ hδ)
    rw [normalizedVCScale_def, normalizedVCScale_def]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)

/-- Fast-rate decay `normalizedVCScale d n δ → 0` as `n → ∞` for every `d : ℕ` and `δ : ℝ`. -/
theorem tendsto_normalizedVCScale_atTop (d : ℕ) (δ : ℝ) :
    Tendsto (fun n : ℕ ↦ normalizedVCScale d n δ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))) atTop (𝓝 0) := by
    have hbase := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hmul : Tendsto (fun n : ℕ ↦ (2 : ℝ) * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two
    exact (hbase.comp hmul).congr fun n ↦ by simp
  have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hcomb : Tendsto (fun n : ℕ ↦
      8 * (d : ℝ) * (Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))) +
        4 * Real.log (32 / δ) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (h1.const_mul (8 * (d : ℝ))).add (h2.const_mul (4 * Real.log (32 / δ)))
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [normalizedVCScale_def]
  field_simp [hn0]
  ring

private lemma compl_image_compl {α : Type*} (𝒞 : Set (Set α)) :
    Compl.compl '' (Compl.compl '' 𝒞) = 𝒞 := by
  rw [Set.image_image]
  simp [compl_compl]

/-- Set-family shattering is preserved under passing to complements `compl '' 𝒞`. -/
theorem ShattersSet.compl {α : Type*} {𝒞 : Set (Set α)} {S : Set α}
    (h : ShattersSet 𝒞 S) : ShattersSet (Compl.compl '' 𝒞) S := by
  intro T hT
  obtain ⟨C, hC, hSC⟩ := h (sdiff_subset : S \ T ⊆ S)
  refine ⟨Cᶜ, ⟨C, hC, rfl⟩, Subset.antisymm ?_ ?_⟩
  · rintro x ⟨hxS, hxCc⟩
    by_contra hxT
    have hxDiff : x ∈ S \ T := ⟨hxS, hxT⟩
    rw [← hSC] at hxDiff
    exact hxCc hxDiff.2
  · intro x hxT
    refine ⟨hT hxT, fun hxC ↦ ?_⟩
    have hxInter : x ∈ S ∩ C := ⟨hT hxT, hxC⟩
    rw [hSC] at hxInter
    exact hxInter.2 hxT

private lemma shattersSet_compl_iff {α : Type*} {𝒞 : Set (Set α)} {S : Set α} :
    ShattersSet (Compl.compl '' 𝒞) S ↔ ShattersSet 𝒞 S := by
  exact ⟨fun h ↦ compl_image_compl 𝒞 ▸ h.compl, ShattersSet.compl⟩

/-- Bounded Vapnik–Chervonenkis dimension is preserved under set complementation `compl '' 𝒞`. -/
theorem HasVCDimLe.compl {α : Type*} {𝒞 : Set (Set α)} {d : ℕ}
    (h : HasVCDimLe 𝒞 d) : HasVCDimLe (Compl.compl '' 𝒞) d := by
  exact fun S hS hshat ↦ h S hS (shattersSet_compl_iff.mp hshat)

/-- Complement invariance of `HasVCDimLe`: `compl '' 𝒞` has VC dimension `≤ d` iff `𝒞` does. -/
theorem hasVCDimLe_compl_iff {α : Type*} {𝒞 : Set (Set α)} {d : ℕ} :
    HasVCDimLe (Compl.compl '' 𝒞) d ↔ HasVCDimLe 𝒞 d := by
  exact ⟨fun h ↦ compl_image_compl 𝒞 ▸ h.compl, HasVCDimLe.compl⟩

private lemma indicator_compl_one {α : Type*} (C : Set α) :
    (Cᶜ : Set α).indicator (1 : α → ℝ) = fun z ↦ 1 - C.indicator (1 : α → ℝ) z := by
  ext z; by_cases hz : z ∈ C <;> simp [hz]

/-- Countable pointwise density of `indicatorClass 𝒞` transfers to `indicatorClass (compl '' 𝒞)`. -/
theorem HasCountablePointwiseDense.indicatorClass_compl {α : Type*} {𝒞 : Set (Set α)}
    (h : HasCountablePointwiseDense (indicatorClass 𝒞)) :
    HasCountablePointwiseDense (indicatorClass (Compl.compl '' 𝒞)) := by
  have heq : indicatorClass (Compl.compl '' 𝒞) =
      (fun f : α → ℝ ↦ fun z ↦ 1 - f z) '' indicatorClass 𝒞 := by
    ext g
    simp only [mem_indicatorClass_iff, mem_image, exists_exists_and_eq_and, indicator_compl_one]
  rw [heq]
  obtain ⟨ℱ₀, hℱ₀_sub, hℱ₀_cnt, hℱ₀_lim⟩ := h
  refine ⟨(fun f : α → ℝ ↦ fun z ↦ 1 - f z) '' ℱ₀, image_mono hℱ₀_sub, hℱ₀_cnt.image _, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨u, hu, hlim⟩ := hℱ₀_lim f hf
  exact ⟨fun k z ↦ 1 - u k z, fun k ↦ mem_image_of_mem _ (hu k),
    fun z ↦ tendsto_const_nhds.sub (hlim z)⟩

/-- Complement equivalence for `HasCountablePointwiseDense (indicatorClass _)`. -/
@[simp]
theorem hasCountablePointwiseDense_indicatorClass_compl_iff {α : Type*} {𝒞 : Set (Set α)} :
    HasCountablePointwiseDense (indicatorClass (Compl.compl '' 𝒞)) ↔
      HasCountablePointwiseDense (indicatorClass 𝒞) := by
  exact ⟨fun h ↦ compl_image_compl 𝒞 ▸ h.indicatorClass_compl,
    HasCountablePointwiseDense.indicatorClass_compl⟩

end ScaleAndCompl

/-! ### 2. Symmetrization, Rademacher Pair Swapping, and Normalized VC Concentration -/

section NormalizedConcentration

private abbrev empReal {α κ : Type*} [MeasurableSpace α] [Fintype κ] [Nonempty κ]
    (x : κ → α) (S : Set α) : ℝ :=
  (empiricalMeasureOfFintype x : Measure α).real S

private lemma abs_sub_le_both_of_sub_le {a b τ : ℝ} (hτ : 0 ≤ τ)
    (hab : a - b ≤ τ + √(τ * b)) (hba : b - a ≤ τ + √(τ * a)) :
    |a - b| ≤ τ + √(τ * b) ∧ |a - b| ≤ τ + √(τ * a) := by
  rcases le_total b a with hle | hle
  · have hsqrt : √(τ * b) ≤ √(τ * a) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle hτ)
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact ⟨hab, by linarith⟩
  · have hsqrt : √(τ * a) ≤ √(τ * b) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle hτ)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]; exact ⟨by linarith, hba⟩

private lemma quad_emp_lower {a b τ : ℝ} (ha : 0 ≤ a) (hτ : 0 < τ)
    (hΔ : (11 / 12) * τ + √(τ * a) < b - a) :
    0 < b - a ∧ (1 / 2) * τ * (a + b) ≤ (b - a) ^ 2 := by
  have hs_nn : 0 ≤ √(τ * a) := Real.sqrt_nonneg _
  have hs_sq : √(τ * a) ^ 2 = τ * a := Real.sq_sqrt (mul_nonneg hτ.le ha)
  set u := (b - a) - ((11 / 12) * τ + √(τ * a))
  have hu : 0 < u := sub_pos.mpr hΔ
  have hident : (b - a) ^ 2 - (1 / 2) * τ * (a + b) =
      (55 / 144) * τ ^ 2 + (4 / 3) * τ * √(τ * a) + (4 / 3) * τ * u + 2 * u * √(τ * a) + u ^ 2 := by
    rw [show a + b = 2 * a + (b - a) by ring,
      show b - a = (11 / 12) * τ + √(τ * a) + u by dsimp [u]; ring]
    linear_combination hs_sq
  have hpos : 0 ≤ (55 / 144) * τ ^ 2 + (4 / 3) * τ * √(τ * a) + (4 / 3) * τ * u +
      2 * u * √(τ * a) + u ^ 2 := by positivity
  exact ⟨by linarith, by linarith⟩

private lemma quad_pop_upper {a b p τ : ℝ} (hp : 0 ≤ p) (hτ : 0 < τ)
    (hb : b < p + (1 / 12) * τ) (hΔ : (11 / 12) * τ + √(τ * p) < a - b) :
    0 < a - b ∧ (1 / 2) * τ * (a + b) ≤ (a - b) ^ 2 := by
  have hs_nn : 0 ≤ √(τ * p) := Real.sqrt_nonneg _
  have hs_sq : √(τ * p) ^ 2 = τ * p := Real.sq_sqrt (mul_nonneg hτ.le hp)
  set u := (a - b) - ((11 / 12) * τ + √(τ * p))
  have hu : 0 < u := sub_pos.mpr hΔ
  have hstep1 : (1 / 2) * τ * (a + b) ≤ (1 / 2) * τ * (2 * p + (1 / 6) * τ + (a - b)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hident : (a - b) ^ 2 - (1 / 2) * τ * (2 * p + (1 / 6) * τ + (a - b)) =
      (43 / 144) * τ ^ 2 + (4 / 3) * τ * √(τ * p) + (4 / 3) * τ * u + 2 * u * √(τ * p) + u ^ 2 := by
    rw [show a - b = (11 / 12) * τ + √(τ * p) + u by dsimp [u]; ring]
    linear_combination hs_sq
  have hpos : 0 ≤ (43 / 144) * τ ^ 2 + (4 / 3) * τ * √(τ * p) + (4 / 3) * τ * u +
      2 * u * √(τ * p) + u ^ 2 := by positivity
  exact ⟨by linarith, by linarith⟩

private lemma quad_min_lower {a b p τ : ℝ} (ha : 0 ≤ a) (hτ : 0 < τ)
    (hb : p - (1 / 12) * τ < b) (hfail : ¬ (p - a ≤ min (√(τ * p)) (τ + √(τ * a)))) :
    0 < b - a ∧ (1 / 2) * τ * (a + b) ≤ (b - a) ^ 2 := by
  rw [le_min_iff, not_and_or, not_le, not_le] at hfail
  rcases hfail with hpop | hemp
  · set s := √(τ * p)
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = τ * p := Real.sq_sqrt (mul_nonneg hτ.le (by linarith))
    have hsq_p : τ * p < p ^ 2 := by
      nlinarith [mul_self_lt_mul_self hs_nn (by linarith : s < p), hs_sq]
    have hτ_lt_s : τ < s := by
      have : τ ^ 2 < s ^ 2 := by rw [hs_sq]; nlinarith
      nlinarith
    set d := b - a
    set u := d - (s - (1 / 12) * τ)
    have hu : 0 < u := by dsimp [u, d, s]; linarith
    have hstep1 : (1 / 2) * τ * (a + b) ≤ (1 / 2) * τ * (2 * (p - s) + d) :=
      mul_le_mul_of_nonneg_left (by dsimp [d, s]; linarith) (by positivity)
    have hident : d ^ 2 - (1 / 2) * τ * (2 * (p - s) + d) =
        (7 / 144) * τ ^ 2 + (1 / 3) * τ * s + 2 * u * (s - τ) + (4 / 3) * τ * u + u ^ 2 := by
      rw [show d = s - (1 / 12) * τ + u by dsimp [u]; ring]
      linear_combination hs_sq
    have hs_sub : 0 < s - τ := sub_pos.mpr hτ_lt_s
    have hpos : 0 ≤ (7 / 144) * τ ^ 2 + (1 / 3) * τ * s + 2 * u * (s - τ) +
        (4 / 3) * τ * u + u ^ 2 := by positivity
    exact ⟨by dsimp [u, d, s] at hu; linarith, by dsimp [d] at hstep1 hident; linarith⟩
  · exact quad_emp_lower ha hτ (by linarith)

private lemma quad_min_upper {a b p τ : ℝ} (hp : 0 ≤ p) (hτ : 0 < τ)
    (hb : b < p + (1 / 12) * τ) (hfail : ¬ (a - p ≤ min (√(τ * a)) (τ + √(τ * p)))) :
    0 < a - b ∧ (1 / 2) * τ * (a + b) ≤ (a - b) ^ 2 := by
  rw [le_min_iff, not_and_or, not_le, not_le] at hfail
  rcases hfail with hemp | hpop
  · set s := √(τ * a)
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = τ * a := Real.sq_sqrt (mul_nonneg hτ.le (by linarith))
    have hsq_a : τ * a < a ^ 2 := by
      nlinarith [mul_self_lt_mul_self hs_nn (by linarith : s < a), hs_sq]
    have hτ_lt_s : τ < s := by
      have : τ ^ 2 < s ^ 2 := by rw [hs_sq]; nlinarith
      nlinarith
    set d := a - b
    set u := d - (s - (1 / 12) * τ)
    have hu : 0 < u := by dsimp [u, d, s]; linarith
    have hident : (a - b) ^ 2 - (1 / 2) * τ * (a + b) =
        (43 / 144) * τ ^ 2 + (1 / 3) * τ * (s - τ) + 2 * u * s + (1 / 3) * τ * u + u ^ 2 := by
      rw [show a + b = 2 * a - d by dsimp [d]; ring, show a - b = d from rfl,
        show d = s - (1 / 12) * τ + u by dsimp [u]; ring]
      linear_combination hs_sq
    have hs_sub : 0 < s - τ := sub_pos.mpr hτ_lt_s
    have hpos : 0 ≤ (43 / 144) * τ ^ 2 + (1 / 3) * τ * (s - τ) + 2 * u * s +
        (1 / 3) * τ * u + u ^ 2 := by positivity
    exact ⟨by dsimp [u, d, s] at hu; linarith, by linarith⟩
  · exact quad_pop_upper hp hτ hb (by linarith)

private lemma sum_choose_le_two_mul_pow {m : ℕ} (hm : 2 ≤ m) (d : ℕ) :
    (∑ j ∈ Finset.range (d + 1), m.choose j) ≤ 2 * m ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ]
    have h1 : 2 * m ^ d ≤ m ^ (d + 1) := by rw [pow_succ']; exact Nat.mul_le_mul_right (m ^ d) hm
    have h2 : m.choose (d + 1) ≤ m ^ (d + 1) := Nat.choose_le_pow m (d + 1)
    omega

private lemma empReal_eq_empiricalExpectation {α κ : Type*} [MeasurableSpace α]
    [Fintype κ] [Nonempty κ] (x : κ → α) {S : Set α} (hS : MeasurableSet S) :
    empReal x S = empiricalExpectation x (S.indicator (1 : α → ℝ)) := by
  rw [empReal, ← MeasureTheory.integral_indicator_one hS,
    integral_empiricalMeasureOfFintype_eq_empiricalExpectation
      (measurable_one.indicator hS).stronglyMeasurable]

private lemma empReal_eq_sum_nat {α κ : Type*} [MeasurableSpace α]
    [Fintype κ] [Nonempty κ] (x : κ → α) {S : Set α} (hS : MeasurableSet S) :
    empReal x S =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ((∑ i : κ, S.indicator (1 : α → ℕ) (x i) : ℕ) : ℝ) := by
  rw [empReal_eq_empiricalExpectation x hS, empiricalExpectation_def, Nat.cast_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  by_cases hi : x i ∈ S <;> simp [hi]

private lemma measurable_empReal {α κ : Type*} [MeasurableSpace α]
    [Fintype κ] [Nonempty κ] {S : Set α} (hS : MeasurableSet S) :
    Measurable fun x : κ → α ↦ empReal x S := by
  simp_rw [empReal_eq_empiricalExpectation _ hS]
  exact measurable_empiricalExpectation (measurable_one.indicator hS)

private lemma hasLaw_sum_indicator_pi {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (P : Measure α) [IsProbabilityMeasure P] {S : Set α} (hS : MeasurableSet S) :
    HasLaw (fun x : κ → α ↦ ∑ i : κ, S.indicator (1 : α → ℕ) (x i))
      Bin(Fintype.card κ, ⟨P.real S, by simp⟩) (Measure.pi fun _ : κ ↦ P) := by
  let μ := Measure.pi fun _ : κ ↦ P
  let X : κ → (κ → α) → ℕ := fun i x ↦ S.indicator (1 : α → ℕ) (x i)
  have hindep : iIndepFun X μ :=
    (iIndepFun_pi (μ := fun _ : κ ↦ P) (fun _ ↦ aemeasurable_id)).comp
      (fun _ ↦ S.indicator (1 : α → ℕ)) (fun _ ↦ measurable_one.indicator hS)
  have hlaw : ∀ i : κ, HasLaw (X i) Ber((1 : ℕ), 0, ⟨P.real S, by simp⟩) μ := fun i ↦
    (hasLaw_indicator_one_bernoulliMeasure (M := ℕ) hS.nullMeasurableSet).fun_comp
      (measurePreserving_eval (fun _ : κ ↦ P) i).hasLaw
  exact TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep hlaw

private lemma one_half_le_empReal_ge_floor {α κ : Type*} [MeasurableSpace α]
    [Fintype κ] [Nonempty κ] (P : Measure α) [IsProbabilityMeasure P]
    {S : Set α} (hS : MeasurableSet S) :
    1 / 2 ≤ (Measure.pi fun _ : κ ↦ P).real
      {x : κ → α | (⌊(Fintype.card κ : ℝ) * P.real S⌋₊ : ℝ) / (Fintype.card κ : ℝ) ≤
        empReal x S} := by
  have hn_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  let p : unitInterval := ⟨P.real S, by simp⟩
  have hlaw := hasLaw_sum_indicator_pi (κ := κ) P hS
  have heq : {x : κ → α | (⌊(Fintype.card κ : ℝ) * P.real S⌋₊ : ℝ) / (Fintype.card κ : ℝ) ≤
        empReal x S} =
      {x : κ → α | ⌊(Fintype.card κ : ℝ) * (p : ℝ)⌋₊ ≤
        ∑ i : κ, S.indicator (1 : α → ℕ) (x i)} := by
    ext x
    simp only [Set.mem_ofPred_eq, empReal_eq_sum_nat x hS, div_eq_inv_mul]
    rw [mul_le_mul_iff_right₀ (inv_pos.mpr hn_pos), Nat.cast_le]
  rw [heq, hlaw.measureReal_eq (p := fun k : ℕ ↦ ⌊(Fintype.card κ : ℝ) * (p : ℝ)⌋₊ ≤ k) trivial]
  exact one_half_le_binomial_real_Ici_floor (Fintype.card κ) p

private lemma one_half_le_empReal_le_ceil {α κ : Type*} [MeasurableSpace α]
    [Fintype κ] [Nonempty κ] (P : Measure α) [IsProbabilityMeasure P]
    {S : Set α} (hS : MeasurableSet S) :
    1 / 2 ≤ (Measure.pi fun _ : κ ↦ P).real
      {x : κ → α | empReal x S ≤
        (⌈(Fintype.card κ : ℝ) * P.real S⌉₊ : ℝ) / (Fintype.card κ : ℝ)} := by
  have hn_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  let p : unitInterval := ⟨P.real S, by simp⟩
  have hlaw := hasLaw_sum_indicator_pi (κ := κ) P hS
  have heq : {x : κ → α | empReal x S ≤
        (⌈(Fintype.card κ : ℝ) * P.real S⌉₊ : ℝ) / (Fintype.card κ : ℝ)} =
      {x : κ → α | ∑ i : κ, S.indicator (1 : α → ℕ) (x i) ≤
        ⌈(Fintype.card κ : ℝ) * (p : ℝ)⌉₊} := by
    ext x
    simp only [Set.mem_ofPred_eq, empReal_eq_sum_nat x hS, div_eq_inv_mul]
    rw [mul_le_mul_iff_right₀ (inv_pos.mpr hn_pos), Nat.cast_le]
  rw [heq, hlaw.measureReal_eq (p := fun k : ℕ ↦ k ≤ ⌈(Fintype.card κ : ℝ) * (p : ℝ)⌉₊) trivial]
  exact one_half_le_binomial_real_Iic_ceil (Fintype.card κ) p

private lemma measureReal_iUnion_le_two_mul_prod
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {m : ℕ} {B : Fin m → Set Ω₁} {G : Fin m → Set Ω₂} {Q : Set (Ω₁ × Ω₂)}
    (hB : ∀ j, MeasurableSet (B j)) (hG : ∀ j, MeasurableSet (G j))
    (hG_half : ∀ j, 1 / 2 ≤ μ₂.real (G j)) (hsub : ∀ j, B j ×ˢ G j ⊆ Q) :
    μ₁.real (⋃ j, B j) ≤ 2 * (μ₁.prod μ₂).real Q := by
  let D : Fin m → Set Ω₁ := fun j ↦ B j \ ⋃ k ∈ Finset.Iio j, B k
  have hD_meas : ∀ j, MeasurableSet (D j) := fun j ↦
    (hB j).diff (Finset.measurableSet_biUnion _ fun k _ ↦ hB k)
  have hD_disj : Pairwise fun i j ↦ Disjoint (D i) (D j) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Set.disjoint_left.mpr fun x hxi hxj ↦ hxj.2 (mem_biUnion (Finset.mem_Iio.mpr hlt) hxi.1)
    · exact Set.disjoint_left.mpr fun x hxi hxj ↦ hxi.2 (mem_biUnion (Finset.mem_Iio.mpr hgt) hxj.1)
  have hD_union : (⋃ j, D j) = ⋃ j, B j := by
    refine Subset.antisymm (iUnion_mono fun _ ↦ sdiff_subset) fun x hx ↦ ?_
    classical
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    let J : Finset (Fin m) := Finset.univ.filter fun k ↦ x ∈ B k
    have hJ : J.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let j₀ := J.min' hJ
    have hj₀ : x ∈ B j₀ := (Finset.mem_filter.mp (Finset.min'_mem J hJ)).2
    refine mem_iUnion.mpr ⟨j₀, hj₀, fun hlt_mem ↦ ?_⟩
    obtain ⟨k, hk_lt, hxk⟩ := mem_iUnion₂.mp hlt_mem
    exact not_le_of_gt (Finset.mem_Iio.mp hk_lt)
      (Finset.min'_le J k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hxk⟩))
  have hDG_disj : Pairwise fun i j ↦ Disjoint (D i ×ˢ G i) (D j ×ˢ G j) :=
    fun _ _ hij ↦ (hD_disj hij).set_prod_left _ _
  have hDG_meas : ∀ j, MeasurableSet (D j ×ˢ G j) := fun j ↦ (hD_meas j).prod (hG j)
  have hDG_sub : (⋃ j, D j ×ˢ G j) ⊆ Q :=
    iUnion_subset fun j ↦ (Set.prod_mono sdiff_subset Subset.rfl).trans (hsub j)
  have hprod_real : ∀ j, (μ₁.prod μ₂).real (D j ×ˢ G j) = μ₁.real (D j) * μ₂.real (G j) := fun j ↦
    by rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def]
  have hunion_D : μ₁.real (⋃ j, D j) = ∑ j, μ₁.real (D j) :=
    measureReal_iUnion_fintype hD_disj hD_meas
  have hunion_DG : (μ₁.prod μ₂).real (⋃ j, D j ×ˢ G j) = ∑ j, (μ₁.prod μ₂).real (D j ×ˢ G j) :=
    measureReal_iUnion_fintype hDG_disj hDG_meas
  have hsum_le : (1 / 2) * ∑ j, μ₁.real (D j) ≤ (μ₁.prod μ₂).real Q := by
    calc (1 / 2) * ∑ j, μ₁.real (D j)
        = ∑ j, μ₁.real (D j) * (1 / 2) := by rw [Finset.mul_sum]; ring_nf
      _ ≤ ∑ j, μ₁.real (D j) * μ₂.real (G j) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hG_half j) measureReal_nonneg
      _ = (μ₁.prod μ₂).real (⋃ j, D j ×ˢ G j) := by
          rw [hunion_DG]; exact (Finset.sum_congr rfl fun j _ ↦ hprod_real j).symm
      _ ≤ (μ₁.prod μ₂).real Q := measureReal_mono hDG_sub
  rw [← hD_union, hunion_D]
  linarith

private abbrev PairSample (α κ : Type*) := (κ → α) × (κ → α)

private def pairCoordSwap {α κ : Type*} (ε : κ → ℤˣ) (p : PairSample α κ) : PairSample α κ :=
  (fun i ↦ if ε i = 1 then p.1 i else p.2 i,
   fun i ↦ if ε i = 1 then p.2 i else p.1 i)

private lemma measurePreserving_pairCoordSwap {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (P : Measure α) [IsProbabilityMeasure P] (ε : κ → ℤˣ) :
    MeasurePreserving (pairCoordSwap (α := α) ε)
      ((Measure.pi fun _ : κ ↦ P).prod (Measure.pi fun _ : κ ↦ P))
      ((Measure.pi fun _ : κ ↦ P).prod (Measure.pi fun _ : κ ↦ P)) := by
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow α α κ
  let f (i : κ) : α × α → α × α := if ε i = 1 then id else Prod.swap
  have mp_f : ∀ i : κ, MeasurePreserving (f i) (P.prod P) (P.prod P) := fun i ↦ by
    by_cases h : ε i = 1 <;> simp [f, h, MeasurePreserving.id, Measure.measurePreserving_swap]
  have mp2 := measurePreserving_arrowProdEquivProdArrow α α κ (fun _ ↦ P) (fun _ ↦ P)
  rw [← show (e1 ∘ (fun (z : κ → α × α) i ↦ f i (z i)) ∘ e1.symm) = pairCoordSwap ε by
    ext p i <;> by_cases h : ε i = 1 <;> simp [e1, f, pairCoordSwap, h,
      MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]]
  exact mp2.comp ((measurePreserving_pi _ _ mp_f).comp mp2.symm)

private lemma expect_rademacher_exp_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (w : κ → ℝ) (t : ℝ) :
    ((Fintype.card (κ → ℤˣ) : ℝ)⁻¹ *
      ∑ ε : κ → ℤˣ, Real.exp (t * ∑ i : κ, ((ε i : ℤ) : ℝ) * w i)) ≤
      Real.exp (t ^ 2 * (∑ i : κ, (w i) ^ 2) / 2) := by
  have hexp : ∀ ε : κ → ℤˣ,
      Real.exp (t * ∑ i : κ, ((ε i : ℤ) : ℝ) * w i) =
        ∏ i : κ, Real.exp (t * (((ε i : ℤ) : ℝ) * w i)) :=
    fun _ ↦ by rw [Finset.mul_sum, Real.exp_sum]
  have hne_units : (1 : ℤˣ) ≠ -1 := by
    intro h
    have hval : ((1 : ℤˣ) : ℤ) = ((-1 : ℤˣ) : ℤ) := congrArg Units.val h
    norm_num at hval
  have hcosh : ((Fintype.card (κ → ℤˣ) : ℝ)⁻¹ *
      ∑ ε : κ → ℤˣ, Real.exp (t * ∑ i : κ, ((ε i : ℤ) : ℝ) * w i)) =
      ∏ i : κ, Real.cosh (t * w i) := by
    simp_rw [hexp]
    rw [show (∑ ε : κ → ℤˣ, ∏ i : κ, Real.exp (t * (((ε i : ℤ) : ℝ) * w i))) =
          ∏ i : κ, ∑ u : ℤˣ, Real.exp (t * (((u : ℤ) : ℝ) * w i)) by
        simpa only [Fintype.piFinset_univ] using
          (Finset.prod_univ_sum (t := fun _ : κ ↦ Finset.univ)
            (f := fun i (u : ℤˣ) ↦ Real.exp (t * (((u : ℤ) : ℝ) * w i)))).symm,
      show (Fintype.card (κ → ℤˣ) : ℝ) = ∏ _i : κ, (2 : ℝ) by simp [Fintype.card_units_int],
      inv_mul_eq_div, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl, Finset.sum_pair hne_units,
      Real.cosh_eq]
    simp [neg_mul, mul_neg]
  rw [hcosh]
  calc ∏ i : κ, Real.cosh (t * w i)
      ≤ ∏ i : κ, Real.exp ((t * w i) ^ 2 / 2) := by
        gcongr with i; exact Real.cosh_le_exp_half_sq (t * w i)
    _ = Real.exp (t ^ 2 * (∑ i : κ, (w i) ^ 2) / 2) := by
        rw [← Real.exp_sum]; congr 1
        simp_rw [mul_pow, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]

private def traceBit {β : Type*} (b : β) (t : Finset β) : ℝ :=
  let _ := Classical.propDecidable; if b ∈ t then 1 else 0

private lemma traceBit_eq_zero_or_one {β : Type*} (b : β) (t : Finset β) :
    traceBit b t = 0 ∨ traceBit b t = 1 := by
  dsimp [traceBit]; let _ := Classical.propDecidable; by_cases hb : b ∈ t <;> simp [hb]

private def traceSum {κ : Type*} [Fintype κ] (t : Finset (κ ⊕ κ)) : ℝ :=
  ∑ i : κ, (traceBit (Sum.inl i) t + traceBit (Sum.inr i) t)

private def traceDiff {κ : Type*} (t : Finset (κ ⊕ κ)) (i : κ) : ℝ :=
  traceBit (Sum.inl i) t - traceBit (Sum.inr i) t

private def traceRadEvent {κ : Type*} [Fintype κ]
    (τ : ℝ) (t : Finset (κ ⊕ κ)) (ε : κ → ℤˣ) : Prop :=
  0 < ∑ i : κ, ((ε i : ℤ) : ℝ) * traceDiff t i ∧
    (1 / 2) * (Fintype.card κ : ℝ) * τ * traceSum t ≤
      (∑ i : κ, ((ε i : ℤ) : ℝ) * traceDiff t i) ^ 2

private def traceRadInd {κ : Type*} [Fintype κ]
    (τ : ℝ) (t : Finset (κ ⊕ κ)) (ε : κ → ℤˣ) : ℝ :=
  let _ := Classical.propDecidable; if traceRadEvent τ t ε then 1 else 0

private lemma traceRadInd_nonneg {κ : Type*} [Fintype κ]
    (τ : ℝ) (t : Finset (κ ⊕ κ)) (ε : κ → ℤˣ) : 0 ≤ traceRadInd τ t ε := by
  dsimp [traceRadInd]; let _ := Classical.propDecidable
  by_cases h : traceRadEvent τ t ε <;> simp [h]

private lemma traceRadInd_of_pos {κ : Type*} [Fintype κ]
    {τ : ℝ} {t : Finset (κ ⊕ κ)} {ε : κ → ℤˣ} (h : traceRadEvent τ t ε) :
    traceRadInd τ t ε = 1 := by
  dsimp [traceRadInd]; let _ := Classical.propDecidable; simp [h]

private lemma traceRadInd_of_neg {κ : Type*} [Fintype κ]
    {τ : ℝ} {t : Finset (κ ⊕ κ)} {ε : κ → ℤˣ} (h : ¬ traceRadEvent τ t ε) :
    traceRadInd τ t ε = 0 := by
  dsimp [traceRadInd]; let _ := Classical.propDecidable; simp [h]

private lemma rademacher_trace_tail_le {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {τ : ℝ} (hτ : 0 < τ) (t : Finset (κ ⊕ κ)) :
    ((Fintype.card (κ → ℤˣ) : ℝ)⁻¹ * ∑ ε : κ → ℤˣ, traceRadInd τ t ε) ≤
      Real.exp (-(Fintype.card κ : ℝ) * τ / 4) := by
  have hn_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  let w := traceDiff t
  let V : ℝ := ∑ i : κ, (w i) ^ 2
  have hw_le : ∀ i : κ, (w i) ^ 2 ≤ traceBit (Sum.inl i) t + traceBit (Sum.inr i) t := by
    intro i; dsimp [w, traceDiff]
    rcases traceBit_eq_zero_or_one (Sum.inl i) t with h1 | h1 <;>
      rcases traceBit_eq_zero_or_one (Sum.inr i) t with h2 | h2 <;>
      rw [h1, h2] <;> norm_num
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun i _ ↦ sq_nonneg (w i)
  have hV_le_s : V ≤ traceSum t := Finset.sum_le_sum fun i _ ↦ hw_le i
  rcases eq_or_lt_of_le hV_nn with hV0 | hV_pos
  · have hw0 : ∀ i : κ, w i = 0 := fun i ↦ by
      have hle := Finset.single_le_sum (fun j _ ↦ sq_nonneg (w j)) (Finset.mem_univ i)
      nlinarith [sq_nonneg (w i)]
    have hzero : ∀ ε : κ → ℤˣ, traceRadInd τ t ε = 0 := fun ε ↦
      traceRadInd_of_neg fun ⟨hpos, _⟩ ↦ by
        have h0 : (∑ i : κ, ((ε i : ℤ) : ℝ) * w i) = 0 := by simp [w, hw0]
        linarith
    simp only [hzero, Finset.sum_const_zero, mul_zero]
    positivity
  · set M := √((1 / 2) * (Fintype.card κ : ℝ) * τ * V)
    have hM_pos : 0 < M := Real.sqrt_pos.mpr (by positivity)
    have hM_sq : M ^ 2 = (1 / 2) * (Fintype.card κ : ℝ) * τ * V := Real.sq_sqrt (by positivity)
    set lam := M / V
    have hlam_pos : 0 < lam := div_pos hM_pos hV_pos
    have hterm : ∀ ε : κ → ℤˣ,
        traceRadInd τ t ε ≤
          Real.exp (-lam * M) * Real.exp (lam * ∑ i : κ, ((ε i : ℤ) : ℝ) * w i) := by
      intro ε
      by_cases hε : traceRadEvent τ t ε
      · rw [traceRadInd_of_pos hε, ← Real.exp_add]
        have hY_sq : M ^ 2 ≤ (∑ i : κ, ((ε i : ℤ) : ℝ) * w i) ^ 2 := by
          rw [hM_sq]
          exact (mul_le_mul_of_nonneg_left hV_le_s (by positivity)).trans hε.2
        have hM_le : M ≤ ∑ i : κ, ((ε i : ℤ) : ℝ) * w i := le_of_sq_le_sq hY_sq hε.1.le
        exact Real.one_le_exp (by nlinarith [mul_le_mul_of_nonneg_left hM_le hlam_pos.le])
      · rw [traceRadInd_of_neg hε]; positivity
    calc ((Fintype.card (κ → ℤˣ) : ℝ)⁻¹ * ∑ ε : κ → ℤˣ, traceRadInd τ t ε)
        ≤ (Fintype.card (κ → ℤˣ) : ℝ)⁻¹ *
            ∑ ε : κ → ℤˣ,
              Real.exp (-lam * M) * Real.exp (lam * ∑ i : κ, ((ε i : ℤ) : ℝ) * w i) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦ hterm ε) (by positivity)
      _ = Real.exp (-lam * M) *
            ((Fintype.card (κ → ℤˣ) : ℝ)⁻¹ *
              ∑ ε : κ → ℤˣ, Real.exp (lam * ∑ i : κ, ((ε i : ℤ) : ℝ) * w i)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ Real.exp (-lam * M) * Real.exp (lam ^ 2 * V / 2) :=
          mul_le_mul_of_nonneg_left (expect_rademacher_exp_le w lam) (Real.exp_pos _).le
      _ = Real.exp (-(Fintype.card κ : ℝ) * τ / 4) := by
          rw [← Real.exp_add]; congr 1; dsimp [lam]
          field_simp [hV_pos.ne']; rw [hM_sq]; ring

private def quadEmpEvent {α κ : Type*} [MeasurableSpace α] [Fintype κ] [Nonempty κ]
    (ℱ : Finset (Set α)) (τ : ℝ) : Set (PairSample α κ) :=
  {p | ∃ S ∈ ℱ, 0 < empReal p.1 S - empReal p.2 S ∧
    (1 / 2) * τ * (empReal p.1 S + empReal p.2 S) ≤ (empReal p.1 S - empReal p.2 S) ^ 2}

private lemma measurableSet_quadEmpEvent {α κ : Type*} [MeasurableSpace α]
    [Fintype κ] [Nonempty κ] {ℱ : Finset (Set α)} (hmeas : ∀ S ∈ ℱ, MeasurableSet S)
    (τ : ℝ) : MeasurableSet (quadEmpEvent (κ := κ) ℱ τ) := by
  have heq : quadEmpEvent (κ := κ) ℱ τ =
      ⋃ S ∈ ℱ,
        {p : PairSample α κ | 0 < empReal p.1 S - empReal p.2 S} ∩
        {p : PairSample α κ |
          (1 / 2) * τ * (empReal p.1 S + empReal p.2 S) ≤ (empReal p.1 S - empReal p.2 S) ^ 2} := by
    ext p
    simp only [quadEmpEvent, Set.mem_ofPred_eq, mem_iUnion, mem_inter_iff, exists_prop]
  rw [heq]
  refine Finset.measurableSet_biUnion ℱ fun S hS ↦ ?_
  have hm1 : Measurable fun p : PairSample α κ ↦ empReal p.1 S :=
    (measurable_empReal (κ := κ) (hmeas S hS)).comp measurable_fst
  have hm2 : Measurable fun p : PairSample α κ ↦ empReal p.2 S :=
    (measurable_empReal (κ := κ) (hmeas S hS)).comp measurable_snd
  exact (measurableSet_lt measurable_const (hm1.sub hm2)).inter
    (measurableSet_le (measurable_const.mul (hm1.add hm2)) ((hm1.sub hm2).pow_const 2))

private lemma indicator_pairCoordSwap_quadEmpEvent_le {α κ : Type*} [MeasurableSpace α]
    [Fintype κ] [DecidableEq κ] [Nonempty κ] {ℱ : Finset (Set α)}
    (hmeas : ∀ S ∈ ℱ, MeasurableSet S) {d : ℕ} (hvc : HasVCDimLe (ℱ : Set (Set α)) d)
    {τ : ℝ} (hτ : 0 < τ) (p : PairSample α κ) :
    ((Fintype.card (κ → ℤˣ) : ℝ)⁻¹ *
      ∑ ε : κ → ℤˣ,
        (pairCoordSwap ε ⁻¹' quadEmpEvent (κ := κ) ℱ τ).indicator (1 : PairSample α κ → ℝ) p) ≤
      2 * ((2 * Fintype.card κ : ℕ) : ℝ) ^ d *
        Real.exp (-(Fintype.card κ : ℝ) * τ / 4) := by
  classical
  have hn_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : (Fintype.card κ : ℝ) ≠ 0 := hn_pos.ne'
  let z : κ ⊕ κ → α := Sum.elim p.1 p.2
  let T : Finset (Finset (κ ⊕ κ)) := tupleTrace (ℱ : Set (Set α)) z
  have hpt : ∀ ε : κ → ℤˣ,
      (pairCoordSwap ε ⁻¹' quadEmpEvent (κ := κ) ℱ τ).indicator (1 : PairSample α κ → ℝ) p ≤
        ∑ t ∈ T, traceRadInd τ t ε := by
    intro ε
    by_cases hp : p ∈ pairCoordSwap ε ⁻¹' quadEmpEvent (κ := κ) ℱ τ
    · rw [Set.indicator_of_mem hp, Pi.one_apply]
      obtain ⟨S, hSℱ, hdiff_pos, hquad⟩ := hp
      have hSm : MeasurableSet S := hmeas S hSℱ
      let tS : Finset (κ ⊕ κ) := Finset.univ.filter fun q : κ ⊕ κ ↦ z q ∈ S
      have htS_mem : tS ∈ T := filter_mem_tupleTrace hSℱ z
      have hu_eq : ∀ i : κ, traceBit (Sum.inl i) tS = S.indicator (1 : α → ℝ) (p.1 i) := by
        intro i; dsimp [traceBit]; by_cases hi : p.1 i ∈ S <;> simp [tS, z, hi]
      have hv_eq : ∀ i : κ, traceBit (Sum.inr i) tS = S.indicator (1 : α → ℝ) (p.2 i) := by
        intro i; dsimp [traceBit]; by_cases hi : p.2 i ∈ S <;> simp [tS, z, hi]
      have hswap_sum :
          empReal (pairCoordSwap ε p).1 S + empReal (pairCoordSwap ε p).2 S =
            (Fintype.card κ : ℝ)⁻¹ * traceSum tS := by
        rw [empReal_eq_empiricalExpectation _ hSm, empReal_eq_empiricalExpectation _ hSm,
          empiricalExpectation_def, empiricalExpectation_def, ← mul_add, ← Finset.sum_add_distrib,
          traceSum]
        refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [hu_eq i, hv_eq i]
        rcases Int.units_eq_one_or (ε i) with hεi | hεi <;> simp [pairCoordSwap, hεi, add_comm]
      have hswap_diff :
          empReal (pairCoordSwap ε p).1 S - empReal (pairCoordSwap ε p).2 S =
            (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ((ε i : ℤ) : ℝ) * traceDiff tS i := by
        rw [empReal_eq_empiricalExpectation _ hSm, empReal_eq_empiricalExpectation _ hSm,
          empiricalExpectation_def, empiricalExpectation_def, ← mul_sub, ← Finset.sum_sub_distrib]
        refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
        dsimp [traceDiff]; rw [hu_eq i, hv_eq i]
        rcases Int.units_eq_one_or (ε i) with hεi | hεi <;> simp [pairCoordSwap, hεi]
      rw [hswap_diff] at hdiff_pos hquad
      rw [hswap_sum] at hquad
      have hrad : traceRadEvent τ tS ε := by
        refine ⟨pos_of_mul_pos_right hdiff_pos (inv_nonneg.mpr hn_pos.le), ?_⟩
        have hmul := mul_le_mul_of_nonneg_left hquad (sq_nonneg (Fintype.card κ : ℝ))
        field_simp [hn_ne] at hmul ⊢
        linarith
      exact (traceRadInd_of_pos hrad).symm.trans_le
        (Finset.single_le_sum (fun t _ ↦ traceRadInd_nonneg τ t ε) htS_mem)
    · rw [Set.indicator_of_notMem hp]
      exact Finset.sum_nonneg fun t _ ↦ traceRadInd_nonneg τ t ε
  have hT_card : T.card ≤ 2 * (2 * Fintype.card κ) ^ d := by
    have h1 := hvc.card_tupleTrace_le_sum_choose z
    rw [Fintype.card_sum, ← two_mul] at h1
    exact h1.trans (sum_choose_le_two_mul_pow (by linarith [Fintype.card_pos (α := κ)]) d)
  calc ((Fintype.card (κ → ℤˣ) : ℝ)⁻¹ *
        ∑ ε : κ → ℤˣ,
          (pairCoordSwap ε ⁻¹' quadEmpEvent (κ := κ) ℱ τ).indicator (1 : PairSample α κ → ℝ) p)
      ≤ (Fintype.card (κ → ℤˣ) : ℝ)⁻¹ * ∑ ε : κ → ℤˣ, ∑ t ∈ T, traceRadInd τ t ε :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦ hpt ε) (by positivity)
    _ = ∑ t ∈ T, ((Fintype.card (κ → ℤˣ) : ℝ)⁻¹ * ∑ ε : κ → ℤˣ, traceRadInd τ t ε) := by
        rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ ∑ _t ∈ T, Real.exp (-(Fintype.card κ : ℝ) * τ / 4) :=
        Finset.sum_le_sum fun t _ ↦ rademacher_trace_tail_le hτ t
    _ = (T.card : ℝ) * Real.exp (-(Fintype.card κ : ℝ) * τ / 4) := by simp
    _ ≤ 2 * ((2 * Fintype.card κ : ℕ) : ℝ) ^ d *
          Real.exp (-(Fintype.card κ : ℝ) * τ / 4) := by
        have hcast : (T.card : ℝ) ≤ 2 * ((2 * Fintype.card κ : ℕ) : ℝ) ^ d := by
          exact_mod_cast hT_card
        exact mul_le_mul_of_nonneg_right hcast (Real.exp_pos _).le

private lemma card_inv_lt_normalizedVCScale_div_twelve {κ : Type*} [Fintype κ] [Nonempty κ]
    (d : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 < (Fintype.card κ : ℝ) ∧
      0 < normalizedVCScale d (Fintype.card κ) δ ∧
      (Fintype.card κ : ℝ)⁻¹ < normalizedVCScale d (Fintype.card κ) δ / 12 := by
  have hn1 : 1 ≤ Fintype.card κ := Fintype.card_pos
  have hn_pos : (0 : ℝ) < Fintype.card κ := by exact_mod_cast hn1
  have hτ : 0 < normalizedVCScale d (Fintype.card κ) δ := normalizedVCScale_pos hn1 hδ0 hδ1
  have h12 : 12 < (Fintype.card κ : ℝ) * normalizedVCScale d (Fintype.card κ) δ :=
    twelve_lt_mul_normalizedVCScale hn1 hδ0 hδ1
  refine ⟨hn_pos, hτ, ?_⟩
  rw [inv_eq_one_div, div_lt_div_iff₀ hn_pos (by norm_num)]
  linarith

private lemma measureReal_quadEmpEvent_le {α κ : Type*} [MeasurableSpace α]
    [Fintype κ] [Nonempty κ] (P : Measure α) [IsProbabilityMeasure P]
    {ℱ : Finset (Set α)} (hmeas : ∀ S ∈ ℱ, MeasurableSet S)
    {d : ℕ} (hvc : HasVCDimLe (ℱ : Set (Set α)) d)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ((Measure.pi fun _ : κ ↦ P).prod (Measure.pi fun _ : κ ↦ P)).real
        (quadEmpEvent (κ := κ) ℱ (normalizedVCScale d (Fintype.card κ) δ)) ≤
      δ / 16 := by
  classical
  obtain ⟨hn_pos, hτ, _⟩ := card_inv_lt_normalizedVCScale_div_twelve (κ := κ) d hδ0 hδ1
  set n := Fintype.card κ
  set τ := normalizedVCScale d n δ
  set ν := (Measure.pi fun _ : κ ↦ P).prod (Measure.pi fun _ : κ ↦ P)
  let Q := quadEmpEvent (κ := κ) ℱ τ
  have hQ : MeasurableSet Q := measurableSet_quadEmpEvent hmeas τ
  have hswap_real : ∀ ε : κ → ℤˣ,
      ν.real Q = ∫ p, (pairCoordSwap ε ⁻¹' Q).indicator (1 : PairSample α κ → ℝ) p ∂ν := by
    intro ε
    have hmp := measurePreserving_pairCoordSwap (κ := κ) P ε
    have hm_pre : ν (pairCoordSwap ε ⁻¹' Q) = ν Q :=
      hmp.measure_preimage hQ.nullMeasurableSet
    rw [MeasureTheory.integral_indicator_one (hQ.preimage hmp.measurable),
      measureReal_def, measureReal_def, hm_pre]
  have hint : ∀ ε : κ → ℤˣ,
      Integrable (fun p ↦ (pairCoordSwap ε ⁻¹' Q).indicator (1 : PairSample α κ → ℝ) p) ν :=
    fun ε ↦ (integrable_const (1 : ℝ)).indicator
      (hQ.preimage (measurePreserving_pairCoordSwap P ε).measurable)
  have havg : ν.real Q =
      ∫ p, ((Fintype.card (κ → ℤˣ) : ℝ)⁻¹ *
        ∑ ε : κ → ℤˣ, (pairCoordSwap ε ⁻¹' Q).indicator (1 : PairSample α κ → ℝ) p) ∂ν := by
    rw [integral_const_mul, integral_finsetSum Finset.univ fun ε _ ↦ hint ε]
    simp_rw [← hswap_real]
    simp
  let B := 2 * ((2 * n : ℕ) : ℝ) ^ d * Real.exp (-(n : ℝ) * τ / 4)
  have hle_B : ν.real Q ≤ B := by
    rw [havg]
    calc ∫ p, ((Fintype.card (κ → ℤˣ) : ℝ)⁻¹ *
            ∑ ε : κ → ℤˣ, (pairCoordSwap ε ⁻¹' Q).indicator (1 : PairSample α κ → ℝ) p) ∂ν
        ≤ ∫ _p, B ∂ν :=
          integral_mono ((integrable_finsetSum Finset.univ fun ε _ ↦ hint ε).const_mul _)
            (integrable_const B) (indicator_pairCoordSwap_quadEmpEvent_le hmeas hvc hτ)
      _ = B := by simp
  have hB_eq : B = δ / 16 := by
    have h2n_pos : (0 : ℝ) < (2 * n : ℕ) := by
      exact_mod_cast (by linarith [Fintype.card_pos (α := κ)] : 0 < 2 * n)
    have hexp : -(n : ℝ) * τ / 4 = -(d : ℝ) * Real.log ((2 * n : ℕ) : ℝ) - Real.log (32 / δ) := by
      dsimp [τ]; rw [normalizedVCScale_def, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hn_pos.ne']; ring
    dsimp [B]
    rw [hexp, sub_eq_add_neg, Real.exp_add,
      show -(d : ℝ) * Real.log ((2 * n : ℕ) : ℝ) = -((d : ℝ) * Real.log ((2 * n : ℕ) : ℝ)) by ring,
      Real.exp_neg, Real.exp_nat_mul, Real.exp_log h2n_pos,
      Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδ0)]
    have hpow_ne : (((2 * n : ℕ) : ℝ) ^ d) ≠ 0 := pow_ne_zero d h2n_pos.ne'
    field_simp [hpow_ne, hδ0.ne']; ring
  exact hle_B.trans_eq hB_eq

private lemma finset_exists_le_two_mul_prod {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (P : Measure α) [IsProbabilityMeasure P] {ℱ : Finset (Set α)}
    {B G : Set α → Set (κ → α)} {Q : Set (PairSample α κ)}
    (hB : ∀ S ∈ ℱ, MeasurableSet (B S)) (hG : ∀ S ∈ ℱ, MeasurableSet (G S))
    (hG_half : ∀ S ∈ ℱ, 1 / 2 ≤ (Measure.pi fun _ : κ ↦ P).real (G S))
    (hsub : ∀ S ∈ ℱ, B S ×ˢ G S ⊆ Q) :
    (Measure.pi fun _ : κ ↦ P).real {x : κ → α | ∃ S ∈ ℱ, x ∈ B S} ≤
      2 * ((Measure.pi fun _ : κ ↦ P).prod (Measure.pi fun _ : κ ↦ P)).real Q := by
  classical
  let e : Fin ℱ.card ≃ ℱ := ℱ.equivFin.symm
  have heq : {x : κ → α | ∃ S ∈ ℱ, x ∈ B S} = ⋃ j : Fin ℱ.card, B (e j).1 := by
    ext x; simp only [Set.mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨S, hS, hx⟩ ↦ ⟨e.symm ⟨S, hS⟩, by simpa using hx⟩,
      fun ⟨j, hj⟩ ↦ ⟨(e j).1, (e j).2, hj⟩⟩
  rw [heq]
  exact measureReal_iUnion_le_two_mul_prod (Measure.pi fun _ : κ ↦ P) (Measure.pi fun _ : κ ↦ P)
    (fun j ↦ hB (e j).1 (e j).2) (fun j ↦ hG (e j).1 (e j).2)
    (fun j ↦ hG_half (e j).1 (e j).2) (fun j ↦ hsub (e j).1 (e j).2)

private lemma finset_failure_min_lower_le {α κ : Type*} [MeasurableSpace α]
    [Fintype κ] [Nonempty κ] (P : Measure α) [IsProbabilityMeasure P]
    {ℱ : Finset (Set α)} (hmeas : ∀ S ∈ ℱ, MeasurableSet S)
    {d : ℕ} (hvc : HasVCDimLe (ℱ : Set (Set α)) d) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (Measure.pi fun _ : κ ↦ P).real {x : κ → α | ∃ S ∈ ℱ, ¬ (P.real S - empReal x S ≤
        min (√(normalizedVCScale d (Fintype.card κ) δ * P.real S))
          (normalizedVCScale d (Fintype.card κ) δ +
            √(normalizedVCScale d (Fintype.card κ) δ * empReal x S)))} ≤ δ / 8 := by
  obtain ⟨hn_pos, hτ, hinv_lt⟩ := card_inv_lt_normalizedVCScale_div_twelve (κ := κ) d hδ0 hδ1
  set n := Fintype.card κ
  set τ := normalizedVCScale d n δ
  let Q := quadEmpEvent (κ := κ) ℱ τ
  have hQ : MeasurableSet Q := measurableSet_quadEmpEvent hmeas τ
  have hstep := finset_exists_le_two_mul_prod P (ℱ := ℱ)
    (B := fun S ↦ {x | ¬ (P.real S - empReal x S ≤ min (√(τ * P.real S)) (τ + √(τ * empReal x S)))})
    (G := fun S ↦ {x' | (⌊(n : ℝ) * P.real S⌋₊ : ℝ) / (n : ℝ) ≤ empReal x' S})
    (Q := Prod.swap ⁻¹' Q)
    (fun S hS ↦ by
      have hm := measurable_empReal (κ := κ) (hmeas S hS)
      exact (measurableSet_le (measurable_const.sub hm)
        (measurable_const.min (measurable_const.add ((measurable_const.mul hm).sqrt)))).compl)
    (fun S hS ↦ measurableSet_le measurable_const (measurable_empReal (κ := κ) (hmeas S hS)))
    (fun S hS ↦ one_half_le_empReal_ge_floor P (hmeas S hS))
    (by
      rintro S hS ⟨x, x'⟩ ⟨hx, hx'⟩; simp only [Set.mem_ofPred_eq] at hx hx'
      have hfloor : (n : ℝ) * P.real S - 1 < (⌊(n : ℝ) * P.real S⌋₊ : ℝ) := Nat.sub_one_lt_floor _
      have hdiv : P.real S - (n : ℝ)⁻¹ < (⌊(n : ℝ) * P.real S⌋₊ : ℝ) / (n : ℝ) := by
        rw [inv_eq_one_div, show P.real S - 1 / (n : ℝ) = ((n : ℝ) * P.real S - 1) / (n : ℝ) by
          field_simp [hn_pos.ne'], div_lt_div_iff_of_pos_right hn_pos]; linarith
      obtain ⟨hpos, hquad⟩ :=
        quad_min_lower (b := empReal x' S) measureReal_nonneg hτ (by linarith) hx
      exact ⟨S, hS, hpos, by rwa [add_comm] at hquad⟩)
  have hswap_eq :
      ((Measure.pi fun _ : κ ↦ P).prod (Measure.pi fun _ : κ ↦ P)).real (Prod.swap ⁻¹' Q) =
        ((Measure.pi fun _ : κ ↦ P).prod (Measure.pi fun _ : κ ↦ P)).real Q := by
    rw [measureReal_def, Measure.measurePreserving_swap.measure_preimage hQ.nullMeasurableSet,
      ← measureReal_def]
  rw [hswap_eq] at hstep
  have hQ_le := measureReal_quadEmpEvent_le (κ := κ) P hmeas hvc hδ0 hδ1
  simp only [Set.mem_ofPred_eq] at hstep; linarith

private lemma finset_failure_min_upper_le {α κ : Type*} [MeasurableSpace α]
    [Fintype κ] [Nonempty κ] (P : Measure α) [IsProbabilityMeasure P]
    {ℱ : Finset (Set α)} (hmeas : ∀ S ∈ ℱ, MeasurableSet S)
    {d : ℕ} (hvc : HasVCDimLe (ℱ : Set (Set α)) d) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (Measure.pi fun _ : κ ↦ P).real {x : κ → α | ∃ S ∈ ℱ, ¬ (empReal x S - P.real S ≤
        min (√(normalizedVCScale d (Fintype.card κ) δ * empReal x S))
          (normalizedVCScale d (Fintype.card κ) δ +
            √(normalizedVCScale d (Fintype.card κ) δ * P.real S)))} ≤ δ / 8 := by
  obtain ⟨hn_pos, hτ, hinv_lt⟩ := card_inv_lt_normalizedVCScale_div_twelve (κ := κ) d hδ0 hδ1
  set n := Fintype.card κ
  set τ := normalizedVCScale d n δ
  have hstep := finset_exists_le_two_mul_prod P (ℱ := ℱ)
    (B := fun S ↦ {x | ¬ (empReal x S - P.real S ≤ min (√(τ * empReal x S)) (τ + √(τ * P.real S)))})
    (G := fun S ↦ {x' | empReal x' S ≤ (⌈(n : ℝ) * P.real S⌉₊ : ℝ) / (n : ℝ)})
    (Q := quadEmpEvent (κ := κ) ℱ τ)
    (fun S hS ↦ by
      have hm := measurable_empReal (κ := κ) (hmeas S hS)
      exact (measurableSet_le (hm.sub measurable_const)
        (((measurable_const.mul hm).sqrt).min measurable_const)).compl)
    (fun S hS ↦ measurableSet_le (measurable_empReal (κ := κ) (hmeas S hS)) measurable_const)
    (fun S hS ↦ one_half_le_empReal_le_ceil P (hmeas S hS))
    (by
      rintro S hS ⟨x, x'⟩ ⟨hx, hx'⟩; simp only [Set.mem_ofPred_eq] at hx hx'
      have hceil : (⌈(n : ℝ) * P.real S⌉₊ : ℝ) < (n : ℝ) * P.real S + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg hn_pos.le measureReal_nonneg)
      have hdiv : (⌈(n : ℝ) * P.real S⌉₊ : ℝ) / (n : ℝ) < P.real S + (n : ℝ)⁻¹ := by
        rw [inv_eq_one_div, show P.real S + 1 / (n : ℝ) = ((n : ℝ) * P.real S + 1) / (n : ℝ) by
          field_simp [hn_pos.ne'], div_lt_div_iff_of_pos_right hn_pos]; linarith
      obtain ⟨hpos, hquad⟩ :=
        quad_min_upper (b := empReal x' S) measureReal_nonneg hτ (by linarith) hx
      exact ⟨S, hS, hpos, hquad⟩)
  have hQ_le := measureReal_quadEmpEvent_le (κ := κ) P hmeas hvc hδ0 hδ1
  simp only [Set.mem_ofPred_eq] at hstep; linarith

private lemma exists_countable_set_approx {α : Type*} {𝒞 : Set (Set α)}
    (hsep : HasCountablePointwiseDense (indicatorClass 𝒞)) :
    ∃ 𝒞₀ : Set (Set α), 𝒞₀ ⊆ 𝒞 ∧ 𝒞₀.Countable ∧
      ∀ S ∈ 𝒞, ∃ T : ℕ → Set α, (∀ k, T k ∈ 𝒞₀) ∧
        ∀ z : α, Tendsto (fun k ↦ (T k).indicator (1 : α → ℝ) z) atTop
          (𝓝 (S.indicator (1 : α → ℝ) z)) := by
  obtain ⟨ℱ₀, hℱ₀_sub, hℱ₀_cnt, hℱ₀_lim⟩ := hsep
  have hex : ∀ g : ℱ₀, ∃ C ∈ 𝒞, C.indicator (1 : α → ℝ) = g.1 := fun g ↦
    mem_indicatorClass_iff.mp (hℱ₀_sub g.2)
  choose C_of hC_mem hC_eq using hex
  have _ : Countable ℱ₀ := hℱ₀_cnt.to_subtype
  refine ⟨Set.range C_of, ?_, Set.countable_range C_of, fun S hS ↦ ?_⟩
  · rintro _ ⟨g, rfl⟩; exact hC_mem g
  · obtain ⟨u, hu, hlim⟩ := hℱ₀_lim (S.indicator (1 : α → ℝ)) (indicator_mem_indicatorClass hS)
    refine ⟨fun k ↦ C_of ⟨u k, hu k⟩, fun k ↦ ⟨⟨u k, hu k⟩, rfl⟩, fun z ↦ ?_⟩
    simp_rw [hC_eq]; exact hlim z

private lemma countable_good_event_ge {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (P : Measure α) [IsProbabilityMeasure P] {𝒞 : Set (Set α)}
    {Φ : Set α → (κ → α) → Prop} {η : ℝ} (hη : 0 ≤ η)
    (hmeas_Φ : ∀ S ∈ 𝒞, MeasurableSet {x : κ → α | Φ S x})
    (hfin : ∀ ℱ : Finset (Set α), (ℱ : Set (Set α)) ⊆ 𝒞 →
      (Measure.pi fun _ : κ ↦ P).real {x : κ → α | ∃ S ∈ ℱ, ¬ Φ S x} ≤ η)
    {𝒞₀ : Set (Set α)} (h𝒞₀_sub : 𝒞₀ ⊆ 𝒞) (h𝒞₀_cnt : 𝒞₀.Countable)
    (heq : {x : κ → α | ∀ S ∈ 𝒞, Φ S x} = {x : κ → α | ∀ S ∈ 𝒞₀, Φ S x}) :
    MeasurableSet {x : κ → α | ∀ S ∈ 𝒞, Φ S x} ∧
      (Measure.pi fun _ : κ ↦ P).real {x : κ → α | ∀ S ∈ 𝒞, Φ S x}ᶜ ≤ η := by
  classical
  let μ := Measure.pi fun _ : κ ↦ P
  rw [heq]
  rcases 𝒞₀.eq_empty_or_nonempty with rfl | hne
  · have huniv : {x : κ → α | ∀ S ∈ (∅ : Set (Set α)), Φ S x} = Set.univ := by ext; simp
    rw [huniv, compl_univ, measureReal_empty]; exact ⟨MeasurableSet.univ, hη⟩
  · have _ : Nonempty 𝒞₀ := hne.to_subtype
    have _ : Countable 𝒞₀ := h𝒞₀_cnt.to_subtype
    obtain ⟨f, hf⟩ := exists_surjective_nat 𝒞₀
    let ℱ : ℕ → Finset (Set α) := fun m ↦ (Finset.range (m + 1)).image fun j ↦ (f j).1
    have hℱ_sub : ∀ m, (ℱ m : Set (Set α)) ⊆ 𝒞 := by
      intro m S hS; rw [Finset.mem_coe, Finset.mem_image] at hS
      obtain ⟨j, _, rfl⟩ := hS; exact h𝒞₀_sub (f j).2
    let G : ℕ → Set (κ → α) := fun m ↦ {x : κ → α | ∀ S ∈ ℱ m, Φ S x}
    have hG_meas : ∀ m, MeasurableSet (G m) := fun m ↦ by
      rw [show G m = ⋂ S ∈ ℱ m, {x : κ → α | Φ S x} by ext x; simp [G]]
      exact Finset.measurableSet_biInter (ℱ m) fun S hS ↦
        hmeas_Φ S (hℱ_sub m (Finset.mem_coe.mpr hS))
    have hG_anti : Antitone G := by
      intro m₁ m₂ hm x hx S hS; apply hx S; rw [Finset.mem_image] at hS ⊢
      obtain ⟨j, hj, rfl⟩ := hS
      exact ⟨j, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) (by omega)), rfl⟩
    have hG_iInter : (⋂ m : ℕ, G m) = {x : κ → α | ∀ S ∈ 𝒞₀, Φ S x} := by
      ext x; simp only [mem_iInter, Set.mem_ofPred_eq, G, ℱ, Finset.mem_image, Finset.mem_range]
      exact ⟨fun hx S hS ↦ let ⟨j, hj⟩ := hf ⟨S, hS⟩
          hx j S ⟨j, Nat.lt_succ_self j, congrArg Subtype.val hj⟩,
        fun hx _ _ ⟨j, _, h⟩ ↦ h ▸ hx (f j).1 (f j).2⟩
    have hm_all : MeasurableSet {x : κ → α | ∀ S ∈ 𝒞₀, Φ S x} :=
      hG_iInter ▸ MeasurableSet.iInter hG_meas
    refine ⟨hm_all, ?_⟩
    have hG_ge : ∀ m, 1 - η ≤ μ.real (G m) := fun m ↦ by
      have hfail : (G m)ᶜ = {x : κ → α | ∃ S ∈ ℱ m, ¬ Φ S x} := by ext x; simp [G]
      have hsum := measureReal_add_measureReal_compl (μ := μ) (hG_meas m)
      have hle := hfin (ℱ m) (hℱ_sub m)
      rw [probReal_univ] at hsum; rw [← hfail] at hle; linarith
    have htend_enn : Tendsto (μ ∘ G) atTop (𝓝 (μ (⋂ m, G m))) :=
      MeasureTheory.tendsto_measure_iInter_atTop (fun m ↦ (hG_meas m).nullMeasurableSet)
        hG_anti ⟨0, measure_ne_top μ (G 0)⟩
    have htend_real : Tendsto (fun m ↦ μ.real (G m)) atTop (𝓝 (μ.real (⋂ m, G m))) := by
      simp_rw [measureReal_def]
      exact (ENNReal.tendsto_toReal (measure_ne_top μ (⋂ m, G m))).comp htend_enn
    have hge_lim : 1 - η ≤ μ.real {x : κ → α | ∀ S ∈ 𝒞₀, Φ S x} :=
      hG_iInter ▸ ge_of_tendsto' htend_real hG_ge
    have hsum_all := measureReal_add_measureReal_compl (μ := μ) hm_all
    rw [probReal_univ] at hsum_all; linarith

private lemma min_one_sided_compl_measureReal_le {α κ : Type*} [MeasurableSpace α]
    [Fintype κ] [Nonempty κ] (P : Measure α) [IsProbabilityMeasure P]
    {𝒞 : Set (Set α)} {d : ℕ} (hvc : HasVCDimLe 𝒞 d) (hmeas : ∀ S ∈ 𝒞, MeasurableSet S)
    (hsep : HasCountablePointwiseDense (indicatorClass 𝒞)) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let τ := normalizedVCScale d (Fintype.card κ) δ
    (Measure.pi fun _ : κ ↦ P).real
        {x : κ → α | ∀ S ∈ 𝒞,
          P.real S - empReal x S ≤ min (√(τ * P.real S)) (τ + √(τ * empReal x S))}ᶜ ≤ δ / 8 ∧
    (Measure.pi fun _ : κ ↦ P).real
        {x : κ → α | ∀ S ∈ 𝒞,
          empReal x S - P.real S ≤ min (√(τ * empReal x S)) (τ + √(τ * P.real S))}ᶜ ≤ δ / 8 := by
  intro τ
  obtain ⟨𝒞₀, h𝒞₀_sub, h𝒞₀_cnt, happrox⟩ := exists_countable_set_approx hsep
  have htend_both : ∀ {S : Set α}, S ∈ 𝒞 → ∀ {T : ℕ → Set α}, (∀ k, T k ∈ 𝒞₀) →
      (∀ z : α, Tendsto (fun k ↦ (T k).indicator (1 : α → ℝ) z) atTop
        (𝓝 (S.indicator (1 : α → ℝ) z))) →
      Tendsto (fun k ↦ P.real (T k)) atTop (𝓝 (P.real S)) ∧
      ∀ x : κ → α, Tendsto (fun k ↦ empReal x (T k)) atTop (𝓝 (empReal x S)) := by
    intro S hS T hT hlim
    have hTm : ∀ k, MeasurableSet (T k) := fun k ↦ hmeas (T k) (h𝒞₀_sub (hT k))
    have hSm : MeasurableSet S := hmeas S hS
    refine ⟨?_, fun x ↦ ?_⟩
    · simp_rw [← MeasureTheory.integral_indicator_one (hTm _),
        ← MeasureTheory.integral_indicator_one hSm]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun k ↦ (measurable_one.indicator (hTm k)).aestronglyMeasurable)
        (integrable_const 1) (fun k ↦ ae_of_all P fun z ↦ ?_) (ae_of_all P hlim)
      rw [Real.norm_eq_abs]; by_cases hz : z ∈ T k <;> simp [hz]
    · simp_rw [empReal_eq_empiricalExpectation x (hTm _),
        empReal_eq_empiricalExpectation x hSm, empiricalExpectation_def]
      exact tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦ hlim (x i))
  have heq₁ : {x : κ → α | ∀ S ∈ 𝒞,
        P.real S - empReal x S ≤ min (√(τ * P.real S)) (τ + √(τ * empReal x S))} =
      {x : κ → α | ∀ S ∈ 𝒞₀,
        P.real S - empReal x S ≤ min (√(τ * P.real S)) (τ + √(τ * empReal x S))} := by
    refine Subset.antisymm (fun x hx S hS ↦ hx S (h𝒞₀_sub hS)) fun x hx S hS ↦ ?_
    obtain ⟨T, hT, hlim⟩ := happrox S hS; obtain ⟨htP, htEmp⟩ := htend_both hS hT hlim
    exact le_of_tendsto_of_tendsto' (htP.sub (htEmp x))
      (((htP.const_mul τ).sqrt).min (tendsto_const_nhds.add ((htEmp x).const_mul τ).sqrt))
      fun k ↦ hx (T k) (hT k)
  have heq₂ : {x : κ → α | ∀ S ∈ 𝒞,
        empReal x S - P.real S ≤ min (√(τ * empReal x S)) (τ + √(τ * P.real S))} =
      {x : κ → α | ∀ S ∈ 𝒞₀,
        empReal x S - P.real S ≤ min (√(τ * empReal x S)) (τ + √(τ * P.real S))} := by
    refine Subset.antisymm (fun x hx S hS ↦ hx S (h𝒞₀_sub hS)) fun x hx S hS ↦ ?_
    obtain ⟨T, hT, hlim⟩ := happrox S hS; obtain ⟨htP, htEmp⟩ := htend_both hS hT hlim
    exact le_of_tendsto_of_tendsto' ((htEmp x).sub htP)
      ((((htEmp x).const_mul τ).sqrt).min (tendsto_const_nhds.add (htP.const_mul τ).sqrt))
      fun k ↦ hx (T k) (hT k)
  refine ⟨(countable_good_event_ge P (by positivity) (fun S hS ↦ ?_)
      (fun ℱ hℱ ↦ finset_failure_min_lower_le P (fun S hS ↦ hmeas S (hℱ hS))
        (hvc.mono_left hℱ) hδ0 hδ1) h𝒞₀_sub h𝒞₀_cnt heq₁).2,
    (countable_good_event_ge P (by positivity) (fun S hS ↦ ?_)
      (fun ℱ hℱ ↦ finset_failure_min_upper_le P (fun S hS ↦ hmeas S (hℱ hS))
        (hvc.mono_left hℱ) hδ0 hδ1) h𝒞₀_sub h𝒞₀_cnt heq₂).2⟩
  · have hm := measurable_empReal (κ := κ) (hmeas S hS)
    exact measurableSet_le (measurable_const.sub hm)
      (measurable_const.min (measurable_const.add ((measurable_const.mul hm).sqrt)))
  · have hm := measurable_empReal (κ := κ) (hmeas S hS)
    exact measurableSet_le (hm.sub measurable_const)
      (((measurable_const.mul hm).sqrt).min measurable_const)

/-- **Sharp Two-Branch Normalized Vapnik–Chervonenkis Concentration Theorem**: for any probability
measure `P` on `α`, nonempty finite index type `κ`, measurable set family `𝒞` of VC dimension at
most `d` whose indicator class admits a countable pointwise-dense subclass, and `δ ∈ (0, 1]`, with
probability at least `1 - δ / 4` under `Measure.pi (fun _ : κ ↦ P)`, every `S ∈ 𝒞` simultaneously
satisfies `-min (√(τ * P.real S)) (τ + √(τ * P̂_x(S))) ≤ P̂_x(S) - P.real S ≤
min (√(τ * P̂_x(S))) (τ + √(τ * P.real S))` at `τ = normalizedVCScale d (Fintype.card κ) δ`. -/
theorem HasVCDimLe.measureReal_min_normalized_empiricalMeasure_ge
    {α κ : Type*} [MeasurableSpace α] [Fintype κ] [Nonempty κ]
    (P : Measure α) [IsProbabilityMeasure P] {𝒞 : Set (Set α)} {d : ℕ}
    (hvc : HasVCDimLe 𝒞 d) (hmeas : ∀ S ∈ 𝒞, MeasurableSet S)
    (hsep : HasCountablePointwiseDense (indicatorClass 𝒞))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ / 4 ≤ (Measure.pi fun _ : κ ↦ P).real
      {x : κ → α | ∀ S ∈ 𝒞,
        -min (√(normalizedVCScale d (Fintype.card κ) δ * P.real S))
            (normalizedVCScale d (Fintype.card κ) δ +
              √(normalizedVCScale d (Fintype.card κ) δ *
                (empiricalMeasureOfFintype x : Measure α).real S)) ≤
          (empiricalMeasureOfFintype x : Measure α).real S - P.real S ∧
        (empiricalMeasureOfFintype x : Measure α).real S - P.real S ≤
          min (√(normalizedVCScale d (Fintype.card κ) δ *
              (empiricalMeasureOfFintype x : Measure α).real S))
            (normalizedVCScale d (Fintype.card κ) δ +
              √(normalizedVCScale d (Fintype.card κ) δ * P.real S))} := by
  let μ := Measure.pi fun _ : κ ↦ P
  set τ := normalizedVCScale d (Fintype.card κ) δ
  obtain ⟨hE₁, hE₂⟩ := min_one_sided_compl_measureReal_le (κ := κ) P hvc hmeas hsep hδ0 hδ1
  let A₁ : Set (κ → α) :=
    {x | ∀ S ∈ 𝒞, P.real S - empReal x S ≤ min (√(τ * P.real S)) (τ + √(τ * empReal x S))}
  let A₂ : Set (κ → α) :=
    {x | ∀ S ∈ 𝒞, empReal x S - P.real S ≤ min (√(τ * empReal x S)) (τ + √(τ * P.real S))}
  let Target : Set (κ → α) := {x : κ → α | ∀ S ∈ 𝒞,
    -min (√(τ * P.real S)) (τ + √(τ * empReal x S)) ≤ empReal x S - P.real S ∧
    empReal x S - P.real S ≤ min (√(τ * empReal x S)) (τ + √(τ * P.real S))}
  have hcover : Set.univ ⊆ Target ∪ (A₁ᶜ ∪ A₂ᶜ) := fun x _ ↦ by
    by_cases hx : x ∈ A₁ᶜ ∪ A₂ᶜ
    · exact Or.inr hx
    · simp only [mem_union, mem_compl_iff, not_or, not_not] at hx
      exact Or.inl fun S hS ↦ ⟨by linarith [hx.1 S hS], hx.2 S hS⟩
  have hbad_le : μ.real (A₁ᶜ ∪ A₂ᶜ) ≤ δ / 4 :=
    (measureReal_union_le _ _).trans ((add_le_add hE₁ hE₂).trans_eq (by ring))
  have huniv : 1 ≤ μ.real Target + μ.real (A₁ᶜ ∪ A₂ᶜ) :=
    (probReal_univ (μ := μ)).symm.le.trans
      ((measureReal_mono hcover).trans (measureReal_union_le _ _))
  linarith

/-- Countable-family specialization of
`HasVCDimLe.measureReal_min_normalized_empiricalMeasure_ge`. -/
theorem HasVCDimLe.measureReal_min_normalized_empiricalMeasure_ge_of_countable
    {α κ : Type*} [MeasurableSpace α] [Fintype κ] [Nonempty κ]
    (P : Measure α) [IsProbabilityMeasure P] {𝒞 : Set (Set α)} {d : ℕ}
    (hvc : HasVCDimLe 𝒞 d) (hmeas : ∀ S ∈ 𝒞, MeasurableSet S) (hcnt : 𝒞.Countable)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ / 4 ≤ (Measure.pi fun _ : κ ↦ P).real
      {x : κ → α | ∀ S ∈ 𝒞,
        -min (√(normalizedVCScale d (Fintype.card κ) δ * P.real S))
            (normalizedVCScale d (Fintype.card κ) δ +
              √(normalizedVCScale d (Fintype.card κ) δ *
                (empiricalMeasureOfFintype x : Measure α).real S)) ≤
          (empiricalMeasureOfFintype x : Measure α).real S - P.real S ∧
        (empiricalMeasureOfFintype x : Measure α).real S - P.real S ≤
          min (√(normalizedVCScale d (Fintype.card κ) δ *
              (empiricalMeasureOfFintype x : Measure α).real S))
            (normalizedVCScale d (Fintype.card κ) δ +
              √(normalizedVCScale d (Fintype.card κ) δ * P.real S))} :=
  hvc.measureReal_min_normalized_empiricalMeasure_ge P hmeas
    (HasCountablePointwiseDense.of_countable hcnt.indicatorClass) hδ0 hδ1

/-- **Simultaneous Four-Bound Normalized Vapnik–Chervonenkis Concentration (`1 - δ / 2`)**: for any
probability measure `P` on `α`, nonempty finite index type `κ`, measurable set family `𝒞` of VC
dimension at most `d` whose indicator class admits a countable pointwise-dense subclass, and
`δ ∈ (0, 1]`, with probability at least `1 - δ / 2` under `Measure.pi (fun _ : κ ↦ P)`, every
`S ∈ 𝒞` simultaneously satisfies all four variance-adaptive empirical measure bounds at scale
`normalizedVCScale d (Fintype.card κ) δ`. -/
theorem HasVCDimLe.measureReal_normalized_empiricalMeasure_ge_one_sub_half
    {α κ : Type*} [MeasurableSpace α] [Fintype κ] [Nonempty κ]
    (P : Measure α) [IsProbabilityMeasure P] {𝒞 : Set (Set α)} {d : ℕ}
    (hvc : HasVCDimLe 𝒞 d) (hmeas : ∀ S ∈ 𝒞, MeasurableSet S)
    (hsep : HasCountablePointwiseDense (indicatorClass 𝒞))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ / 2 ≤ (Measure.pi fun _ : κ ↦ P).real
      {x : κ → α | ∀ S ∈ 𝒞,
        (|(empiricalMeasureOfFintype x : Measure α).real S - P.real S| ≤
            normalizedVCScale d (Fintype.card κ) δ +
              √(normalizedVCScale d (Fintype.card κ) δ * P.real S) ∧
          |(empiricalMeasureOfFintype x : Measure α).real S - P.real S| ≤
            normalizedVCScale d (Fintype.card κ) δ +
              √(normalizedVCScale d (Fintype.card κ) δ *
                (empiricalMeasureOfFintype x : Measure α).real S)) ∧
        (|(empiricalMeasureOfFintype x : Measure α).real S - P.real S| ≤
            normalizedVCScale d (Fintype.card κ) δ +
              √(normalizedVCScale d (Fintype.card κ) δ * (1 - P.real S)) ∧
          |(empiricalMeasureOfFintype x : Measure α).real S - P.real S| ≤
            normalizedVCScale d (Fintype.card κ) δ +
              √(normalizedVCScale d (Fintype.card κ) δ *
                (1 - (empiricalMeasureOfFintype x : Measure α).real S)))} := by
  let μ := Measure.pi fun _ : κ ↦ P
  set τ := normalizedVCScale d (Fintype.card κ) δ
  have hτ_nn : 0 ≤ τ := normalizedVCScale_nonneg Fintype.card_pos hδ0 hδ1
  have hmeas_compl : ∀ S' ∈ Compl.compl '' 𝒞, MeasurableSet S' := by
    rintro _ ⟨S, hS, rfl⟩; exact (hmeas S hS).compl
  obtain ⟨hE₁, hE₂⟩ := min_one_sided_compl_measureReal_le (κ := κ) P hvc hmeas hsep hδ0 hδ1
  obtain ⟨hE₃, hE₄⟩ := min_one_sided_compl_measureReal_le (κ := κ) P hvc.compl hmeas_compl
    hsep.indicatorClass_compl hδ0 hδ1
  let A₁ : Set (κ → α) :=
    {x | ∀ S ∈ 𝒞, P.real S - empReal x S ≤ min (√(τ * P.real S)) (τ + √(τ * empReal x S))}
  let A₂ : Set (κ → α) :=
    {x | ∀ S ∈ 𝒞, empReal x S - P.real S ≤ min (√(τ * empReal x S)) (τ + √(τ * P.real S))}
  let A₃ : Set (κ → α) := {x | ∀ S' ∈ Compl.compl '' 𝒞,
    P.real S' - empReal x S' ≤ min (√(τ * P.real S')) (τ + √(τ * empReal x S'))}
  let A₄ : Set (κ → α) := {x | ∀ S' ∈ Compl.compl '' 𝒞,
    empReal x S' - P.real S' ≤ min (√(τ * empReal x S')) (τ + √(τ * P.real S'))}
  let Target : Set (κ → α) := {x : κ → α | ∀ S ∈ 𝒞,
    (|empReal x S - P.real S| ≤ τ + √(τ * P.real S) ∧
      |empReal x S - P.real S| ≤ τ + √(τ * empReal x S)) ∧
    (|empReal x S - P.real S| ≤ τ + √(τ * (1 - P.real S)) ∧
      |empReal x S - P.real S| ≤ τ + √(τ * (1 - empReal x S)))}
  have hcover : Set.univ ⊆ Target ∪ ((A₁ᶜ ∪ A₂ᶜ) ∪ (A₃ᶜ ∪ A₄ᶜ)) := fun x _ ↦ by
    by_cases hx : x ∈ (A₁ᶜ ∪ A₂ᶜ) ∪ (A₃ᶜ ∪ A₄ᶜ)
    · exact Or.inr hx
    · refine Or.inl fun S hS ↦ ?_
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hx
      obtain ⟨⟨hx₁, hx₂⟩, ⟨hx₃, hx₄⟩⟩ := hx
      have hSm : MeasurableSet S := hmeas S hS
      have hp_compl : P.real Sᶜ = 1 - P.real S := by rw [measureReal_compl hSm, probReal_univ]
      have hq_compl : empReal x Sᶜ = 1 - empReal x S := by
        rw [empReal, measureReal_compl hSm, probReal_univ]
      have hpair1 := abs_sub_le_both_of_sub_le hτ_nn
        ((hx₂ S hS).trans (min_le_right _ _)) ((hx₁ S hS).trans (min_le_right _ _))
      have hSc_mem : Sᶜ ∈ Compl.compl '' 𝒞 := ⟨S, hS, rfl⟩
      have hpair2 := abs_sub_le_both_of_sub_le hτ_nn
        ((hx₄ Sᶜ hSc_mem).trans (min_le_right _ _)) ((hx₃ Sᶜ hSc_mem).trans (min_le_right _ _))
      have habs_eq : |empReal x Sᶜ - P.real Sᶜ| = |empReal x S - P.real S| := by
        rw [hp_compl, hq_compl,
          show (1 - empReal x S) - (1 - P.real S) = -(empReal x S - P.real S) by ring, abs_neg]
      rw [habs_eq, hp_compl, hq_compl] at hpair2
      exact ⟨hpair1, hpair2⟩
  have hbad_le : μ.real ((A₁ᶜ ∪ A₂ᶜ) ∪ (A₃ᶜ ∪ A₄ᶜ)) ≤ δ / 2 :=
    (measureReal_union_le _ _).trans
      ((add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)).trans
        ((add_le_add (add_le_add hE₁ hE₂) (add_le_add hE₃ hE₄)).trans_eq (by ring)))
  have huniv : 1 ≤ μ.real Target + μ.real ((A₁ᶜ ∪ A₂ᶜ) ∪ (A₃ᶜ ∪ A₄ᶜ)) :=
    (probReal_univ (μ := μ)).symm.le.trans
      ((measureReal_mono hcover).trans (measureReal_union_le _ _))
  linarith

/-- Countable-family specialization of
`HasVCDimLe.measureReal_normalized_empiricalMeasure_ge_one_sub_half`. -/
theorem HasVCDimLe.measureReal_normalized_empiricalMeasure_ge_one_sub_half_of_countable
    {α κ : Type*} [MeasurableSpace α] [Fintype κ] [Nonempty κ]
    (P : Measure α) [IsProbabilityMeasure P] {𝒞 : Set (Set α)} {d : ℕ}
    (hvc : HasVCDimLe 𝒞 d) (hmeas : ∀ S ∈ 𝒞, MeasurableSet S) (hcnt : 𝒞.Countable)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ / 2 ≤ (Measure.pi fun _ : κ ↦ P).real
      {x : κ → α | ∀ S ∈ 𝒞,
        (|(empiricalMeasureOfFintype x : Measure α).real S - P.real S| ≤
            normalizedVCScale d (Fintype.card κ) δ +
              √(normalizedVCScale d (Fintype.card κ) δ * P.real S) ∧
          |(empiricalMeasureOfFintype x : Measure α).real S - P.real S| ≤
            normalizedVCScale d (Fintype.card κ) δ +
              √(normalizedVCScale d (Fintype.card κ) δ *
                (empiricalMeasureOfFintype x : Measure α).real S)) ∧
        (|(empiricalMeasureOfFintype x : Measure α).real S - P.real S| ≤
            normalizedVCScale d (Fintype.card κ) δ +
              √(normalizedVCScale d (Fintype.card κ) δ * (1 - P.real S)) ∧
          |(empiricalMeasureOfFintype x : Measure α).real S - P.real S| ≤
            normalizedVCScale d (Fintype.card κ) δ +
              √(normalizedVCScale d (Fintype.card κ) δ *
                (1 - (empiricalMeasureOfFintype x : Measure α).real S)))} :=
  hvc.measureReal_normalized_empiricalMeasure_ge_one_sub_half P hmeas
    (HasCountablePointwiseDense.of_countable hcnt.indicatorClass) hδ0 hδ1

/-- **Normalized Vapnik–Chervonenkis Empirical Concentration Theorem**: for any probability
measure `P` on `α`, nonempty finite index type `κ`, measurable set family `𝒞` of VC dimension at
most `d` whose indicator class admits a countable pointwise-dense subclass, and `δ ∈ (0, 1]`, with
probability at least `1 - δ` under `Measure.pi (fun _ : κ ↦ P)`, every `S ∈ 𝒞` simultaneously
satisfies all four variance-adaptive empirical measure bounds at scale
`normalizedVCScale d (Fintype.card κ) δ`. -/
theorem HasVCDimLe.measureReal_normalized_empiricalMeasure_ge
    {α κ : Type*} [MeasurableSpace α] [Fintype κ] [Nonempty κ]
    (P : Measure α) [IsProbabilityMeasure P] {𝒞 : Set (Set α)} {d : ℕ}
    (hvc : HasVCDimLe 𝒞 d) (hmeas : ∀ S ∈ 𝒞, MeasurableSet S)
    (hsep : HasCountablePointwiseDense (indicatorClass 𝒞))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : κ ↦ P).real
      {x : κ → α | ∀ S ∈ 𝒞,
        (|(empiricalMeasureOfFintype x : Measure α).real S - P.real S| ≤
            normalizedVCScale d (Fintype.card κ) δ +
              √(normalizedVCScale d (Fintype.card κ) δ * P.real S) ∧
          |(empiricalMeasureOfFintype x : Measure α).real S - P.real S| ≤
            normalizedVCScale d (Fintype.card κ) δ +
              √(normalizedVCScale d (Fintype.card κ) δ *
                (empiricalMeasureOfFintype x : Measure α).real S)) ∧
        (|(empiricalMeasureOfFintype x : Measure α).real S - P.real S| ≤
            normalizedVCScale d (Fintype.card κ) δ +
              √(normalizedVCScale d (Fintype.card κ) δ * (1 - P.real S)) ∧
          |(empiricalMeasureOfFintype x : Measure α).real S - P.real S| ≤
            normalizedVCScale d (Fintype.card κ) δ +
              √(normalizedVCScale d (Fintype.card κ) δ *
                (1 - (empiricalMeasureOfFintype x : Measure α).real S)))} :=
  (by linarith : 1 - δ ≤ 1 - δ / 2).trans
    (hvc.measureReal_normalized_empiricalMeasure_ge_one_sub_half P hmeas hsep hδ0 hδ1)

/-- Countable-family specialization of
`HasVCDimLe.measureReal_normalized_empiricalMeasure_ge`: every countable measurable VC set class
automatically admits a countable pointwise-dense indicator subclass. -/
theorem HasVCDimLe.measureReal_normalized_empiricalMeasure_ge_of_countable
    {α κ : Type*} [MeasurableSpace α] [Fintype κ] [Nonempty κ]
    (P : Measure α) [IsProbabilityMeasure P] {𝒞 : Set (Set α)} {d : ℕ}
    (hvc : HasVCDimLe 𝒞 d) (hmeas : ∀ S ∈ 𝒞, MeasurableSet S) (hcnt : 𝒞.Countable)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : κ ↦ P).real
      {x : κ → α | ∀ S ∈ 𝒞,
        (|(empiricalMeasureOfFintype x : Measure α).real S - P.real S| ≤
            normalizedVCScale d (Fintype.card κ) δ +
              √(normalizedVCScale d (Fintype.card κ) δ * P.real S) ∧
          |(empiricalMeasureOfFintype x : Measure α).real S - P.real S| ≤
            normalizedVCScale d (Fintype.card κ) δ +
              √(normalizedVCScale d (Fintype.card κ) δ *
                (empiricalMeasureOfFintype x : Measure α).real S)) ∧
        (|(empiricalMeasureOfFintype x : Measure α).real S - P.real S| ≤
            normalizedVCScale d (Fintype.card κ) δ +
              √(normalizedVCScale d (Fintype.card κ) δ * (1 - P.real S)) ∧
          |(empiricalMeasureOfFintype x : Measure α).real S - P.real S| ≤
            normalizedVCScale d (Fintype.card κ) δ +
              √(normalizedVCScale d (Fintype.card κ) δ *
                (1 - (empiricalMeasureOfFintype x : Measure α).real S)))} :=
  hvc.measureReal_normalized_empiricalMeasure_ge P hmeas
    (HasCountablePointwiseDense.of_countable hcnt.indicatorClass) hδ0 hδ1

end NormalizedConcentration

/-! ### 3. Uncountable Closed Left Half-Ray Specialization and Witness -/

section HalfRayWitnesses

/-- The indicator function class of `closedLeftHalfRays` (`{(-∞, t] : t ∈ ℝ}`) admits the countable
rational half-ray indicators `{(-∞, q].indicator 1 : q ∈ ℚ}` as a pointwise-dense subclass. -/
theorem hasCountablePointwiseDense_indicatorClass_closedLeftHalfRays :
    HasCountablePointwiseDense (indicatorClass closedLeftHalfRays) := by
  let ℱ₀ : Set (ℝ → ℝ) := Set.range fun q : ℚ ↦ (Set.Iic (q : ℝ)).indicator (1 : ℝ → ℝ)
  have hsub : ℱ₀ ⊆ indicatorClass closedLeftHalfRays := by
    rintro _ ⟨q, rfl⟩; exact ⟨Set.Iic (q : ℝ), ⟨q, rfl⟩, rfl⟩
  refine ⟨ℱ₀, hsub, Set.countable_range _, ?_⟩
  rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
  dsimp only
  have hrat : ∀ k : ℕ, ∃ q : ℚ, t < (q : ℝ) ∧ (q : ℝ) < t + (k + 1 : ℝ)⁻¹ := fun k ↦
    exists_rat_btwn (lt_add_of_pos_right t (by positivity))
  choose q hqt hq_ub using hrat
  refine ⟨fun k ↦ (Set.Iic (q k : ℝ)).indicator (1 : ℝ → ℝ), fun k ↦ ⟨q k, rfl⟩, fun z ↦ ?_⟩
  dsimp only
  rcases le_or_gt z t with hzt | htz
  · have ht_mem : z ∈ Set.Iic t := Set.mem_Iic.mpr hzt
    have hq_mem : ∀ k, z ∈ Set.Iic (q k : ℝ) := fun k ↦ Set.mem_Iic.mpr (hzt.trans (hqt k).le)
    simp_rw [Set.indicator_of_mem ht_mem, Set.indicator_of_mem (hq_mem _)]
    exact tendsto_const_nhds
  · obtain ⟨K, hK⟩ := exists_nat_one_div_lt (sub_pos.mpr htz)
    have ht_not : z ∉ Set.Iic t := not_le.mpr htz
    rw [Set.indicator_of_notMem ht_not]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop K] with k hk
    have hinv_le : (k + 1 : ℝ)⁻¹ ≤ (K + 1 : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    have hqk_lt : (q k : ℝ) < z := by rw [one_div] at hK; linarith [hq_ub k]
    have hq_not : z ∉ Set.Iic (q k : ℝ) := not_le.mpr hqk_lt
    exact (Set.indicator_of_notMem hq_not (1 : ℝ → ℝ)).symm

/-- Uniform normalized empirical distribution concentration over the uncountable class
`closedLeftHalfRays` on `ℝ` (`d = 1`) for any Borel probability measure `P`. -/
theorem measureReal_normalized_empiricalMeasure_closedLeftHalfRays_ge
    {κ : Type*} [Fintype κ] [Nonempty κ] (P : Measure ℝ) [IsProbabilityMeasure P]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : κ ↦ P).real
      {x : κ → ℝ | ∀ S ∈ closedLeftHalfRays,
        (|(empiricalMeasureOfFintype x : Measure ℝ).real S - P.real S| ≤
            normalizedVCScale 1 (Fintype.card κ) δ +
              √(normalizedVCScale 1 (Fintype.card κ) δ * P.real S) ∧
          |(empiricalMeasureOfFintype x : Measure ℝ).real S - P.real S| ≤
            normalizedVCScale 1 (Fintype.card κ) δ +
              √(normalizedVCScale 1 (Fintype.card κ) δ *
                (empiricalMeasureOfFintype x : Measure ℝ).real S)) ∧
        (|(empiricalMeasureOfFintype x : Measure ℝ).real S - P.real S| ≤
            normalizedVCScale 1 (Fintype.card κ) δ +
              √(normalizedVCScale 1 (Fintype.card κ) δ * (1 - P.real S)) ∧
          |(empiricalMeasureOfFintype x : Measure ℝ).real S - P.real S| ≤
            normalizedVCScale 1 (Fintype.card κ) δ +
              √(normalizedVCScale 1 (Fintype.card κ) δ *
                (1 - (empiricalMeasureOfFintype x : Measure ℝ).real S)))} :=
  hasVCDimLe_closedLeftHalfRays_one.measureReal_normalized_empiricalMeasure_ge P
    (by rintro _ ⟨t, rfl⟩; exact measurableSet_Iic)
    hasCountablePointwiseDense_indicatorClass_closedLeftHalfRays hδ0 hδ1

/-- Intended-domain non-vacuity and fast null-ray witness: `closedLeftHalfRays` on `ℝ` is
uncountable, has exact VC dimension `1`, consists of Borel sets, admits a countable pointwise-dense
indicator subclass, and under `TauCeti.Probability.rademacherMeasure` gives a pure
`normalizedVCScale 1 (Fintype.card κ) δ` bound on every ray `(-∞, t]` with `t < -1`. -/
theorem exists_uncountable_normalized_vc_closedLeftHalfRays_witness
    {κ : Type*} [Fintype κ] [Nonempty κ] :
    ¬ closedLeftHalfRays.Countable ∧
    HasVCDimLe closedLeftHalfRays 1 ∧
    ¬ HasVCDimLe closedLeftHalfRays 0 ∧
    (∀ S ∈ closedLeftHalfRays, MeasurableSet S) ∧
    HasCountablePointwiseDense (indicatorClass closedLeftHalfRays) ∧
    ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      1 - δ ≤
        (Measure.pi fun _ : κ ↦ TauCeti.Probability.rademacherMeasure).real
          {x : κ → ℝ | ∀ t < (-1 : ℝ),
            |(TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).real (Set.Iic t)| ≤
              normalizedVCScale 1 (Fintype.card κ) δ} := by
  have hinj : Function.Injective (Set.Iic : ℝ → Set ℝ) := fun a b hab ↦
    le_antisymm ((Set.ext_iff.mp hab a).mp le_rfl) ((Set.ext_iff.mp hab b).mpr le_rfl)
  have hR_unc : ¬ (Set.univ : Set ℝ).Countable := fun hR ↦ by
    have hs : {f : ℝ → ℝ | ∃ a : ℝ, f = ({a} : Set ℝ).indicator 1} =
        (fun a : ℝ ↦ ({a} : Set ℝ).indicator (1 : ℝ → ℝ)) '' Set.univ := by
      ext f; simp [eq_comm]
    exact not_hasCountablePointwiseDense_singleton_indicators (.of_countable (hs ▸ hR.image _))
  have hunc : ¬ closedLeftHalfRays.Countable := by
    intro hcnt
    have hpre : ((Set.Iic : ℝ → Set ℝ) ⁻¹' closedLeftHalfRays).Countable := hcnt.preimage hinj
    have huniv : (Set.Iic : ℝ → Set ℝ) ⁻¹' closedLeftHalfRays = Set.univ :=
      Set.eq_univ_of_forall fun t ↦ ⟨t, rfl⟩
    exact hR_unc (huniv ▸ hpre)
  refine ⟨hunc, hasVCDimLe_closedLeftHalfRays_one, not_hasVCDimLe_closedLeftHalfRays_zero,
    by rintro _ ⟨t, rfl⟩; exact measurableSet_Iic,
    hasCountablePointwiseDense_indicatorClass_closedLeftHalfRays, ?_⟩
  intro δ hδ0 hδ1
  have hmain := measureReal_normalized_empiricalMeasure_closedLeftHalfRays_ge
    (κ := κ) TauCeti.Probability.rademacherMeasure hδ0 hδ1
  refine hmain.trans (measureReal_mono fun x hx t ht ↦ ?_)
  have hrad_zero : TauCeti.Probability.rademacherMeasure.real (Set.Iic t) = 0 := by
    have h0 : TauCeti.Probability.rademacherMeasure (Set.Iic t) = 0 := by
      rw [TauCeti.Probability.rademacherMeasure_eq]
      have hm1 : (-1 : ℝ) ∉ Set.Iic t := not_le.mpr ht
      have hp1 : (1 : ℝ) ∉ Set.Iic t := not_le.mpr (by linarith)
      simp [Measure.dirac_apply' _ measurableSet_Iic, hm1, hp1]
    simp [measureReal_def, h0]
  have hbound := (hx (Set.Iic t) ⟨t, rfl⟩).1.1
  simpa [hrad_zero] using hbound

end HalfRayWitnesses

end ProbabilityTheory
