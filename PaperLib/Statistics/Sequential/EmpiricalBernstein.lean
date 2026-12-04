module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Process.Filtration

import PaperLib.Statistics.Sequential.ConfidenceSequence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Probability.Independence.Integration

/-!
# Empirical Bernstein Cumulants, Dyadic Stitching, and Conditional Factorization

This module develops the Fan–Grama–Liu exponential cumulant bounds and fixed-range conditional
empirical Bernstein inequality, the dyadic scale index and one-dimensional dyadic-stitched
sub-Gaussian boundary with general peeling and multiplicative supermartingale maximal helpers, and
conditional expectation factorization for finite products of conditionally independent random
variables on standard Borel spaces:

- **Exponential cumulant and one-step conditional bound**: `ebCumulant`,
  `sq_div_two_le_ebCumulant`, `ebCumulant_le`, `exp_sub_ebCumulant_mul_sq_le`, and
  `condExp_exp_eb_le`.
- **Dyadic scale index, peeling helpers, and 1D stitched sub-Gaussian bound**: `dyadicScaleIndex`,
  dyadic sandwich and measurability lemmas, telescoping peeling helpers
  `log_dyadic_weight_nonneg`, `log_dyadic_weight_mono`, `tsum_ofReal_alpha_div_succ_mul_le`,
  `measureReal_ge_one_sub_of_peeling`, and `measure_exists_Icc_prod_ge_le`, the boundary
  `subgaussianStitchedBoundary`, and `measureReal_forall_Icc_sum_le_stitchedSubgaussianBound`.
- **Conditional independence and product conditional expectation**:
  `iCondIndepFun_comp_measurable_fst` and `condExp_prod_eq_prod_condExp_of_iCondIndepFun`.
- **Nontrivial witnesses and sharpness**: `exists_nontrivial_eb_and_stitchedSubgaussian_witness`
  on a non-degenerate Rademacher increment on `Bool`, and
  `exists_nontrivial_condExp_exp_eb_counterexample` showing that `condExp_exp_eb_le` fails when
  the almost-sure range bound `|X| ≤ b` is omitted.

## Main declarations

- `ProbabilityTheory.ebCumulant`, `ProbabilityTheory.sq_div_two_le_ebCumulant`,
  `ProbabilityTheory.ebCumulant_le`, `ProbabilityTheory.exp_sub_ebCumulant_mul_sq_le`,
  `ProbabilityTheory.condExp_exp_eb_le`.
- `ProbabilityTheory.dyadicScaleIndex`, `ProbabilityTheory.tsum_ofReal_alpha_div_succ_mul_le`,
  `ProbabilityTheory.measureReal_ge_one_sub_of_peeling`,
  `ProbabilityTheory.measure_exists_Icc_prod_ge_le`,
  `ProbabilityTheory.subgaussianStitchedBoundary`,
  `ProbabilityTheory.measureReal_forall_Icc_sum_le_stitchedSubgaussianBound`.
- `ProbabilityTheory.iCondIndepFun_comp_measurable_fst`,
  `ProbabilityTheory.condExp_prod_eq_prod_condExp_of_iCondIndepFun`.
- `ProbabilityTheory.exists_nontrivial_eb_and_stitchedSubgaussian_witness`,
  `ProbabilityTheory.exists_nontrivial_condExp_exp_eb_counterexample`.
-/

public section

namespace ProbabilityTheory

open ProbabilityTheory MeasureTheory

/-! ### Exponential cumulant and one-step conditional inequality -/

section ExponentialCumulant

/-- The Fan–Grama–Liu empirical Bernstein exponential cumulant function
`ebCumulant θ = -log (1 - θ) - θ` for `θ < 1`. -/
noncomputable def ebCumulant (θ : ℝ) : ℝ :=
  -Real.log (1 - θ) - θ

/-- Unapplied definitional equality for `ebCumulant`. -/
theorem ebCumulant_def : ebCumulant = fun θ ↦ -Real.log (1 - θ) - θ := by
  rfl

/-- Pointwise evaluation of `ebCumulant`. -/
@[simp, grind =]
theorem ebCumulant_apply (θ : ℝ) : ebCumulant θ = -Real.log (1 - θ) - θ := by
  rfl

/-- At `0`, `ebCumulant 0 = 0`. -/
theorem ebCumulant_zero : ebCumulant 0 = 0 := by
  simp

/-- Quadratic lower bound `θ ^ 2 / 2 ≤ ebCumulant θ` for `θ ∈ [0, 1)`. -/
theorem sq_div_two_le_ebCumulant {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    θ ^ 2 / 2 ≤ ebCumulant θ := by
  let f : ℝ → ℝ := fun t ↦ -Real.log (1 - t) - t - t ^ 2 / 2
  have hderiv : ∀ t ∈ interior (Set.Iio (1 : ℝ)),
      HasDerivWithinAt f (t ^ 2 / (1 - t)) (interior (Set.Iio (1 : ℝ))) t := by
    intro t ht; rw [interior_Iio] at ht
    have hne : 1 - t ≠ 0 := sub_ne_zero.mpr (Set.mem_Iio.mp ht).ne'
    have hd1 : HasDerivAt (fun y : ℝ ↦ -Real.log (1 - y)) (1 / (1 - t)) t := by
      convert (((hasDerivAt_id t).const_sub 1).log hne).neg using 1
      · ext y; simp
      · simp; ring
    have hd2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
    have heq : 1 / (1 - t) - 1 - t = t ^ 2 / (1 - t) := by field_simp; ring
    exact (heq ▸ ((hd1.sub (hasDerivAt_id t)).sub hd2)).hasDerivWithinAt
  have hcont : ContinuousOn f (Set.Iio (1 : ℝ)) := fun t ht ↦ ContinuousAt.continuousWithinAt
    (by fun_prop (disch := exact sub_ne_zero.mpr (Set.mem_Iio.mp ht).ne'))
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iio 1) hcont hderiv fun t ht ↦ by
    rw [interior_Iio] at ht; exact div_nonneg (sq_nonneg t) (sub_pos.mpr ht).le
  have h0 := hmono (Set.mem_Iio.mpr zero_lt_one) (Set.mem_Iio.mpr hθ.2) hθ.1
  simp only [f, sub_zero, Real.log_one, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at h0
  rw [ebCumulant_apply]; linarith

/-- Rational upper bound `ebCumulant θ ≤ θ ^ 2 / (2 * (1 - θ))` for `θ ∈ [0, 1)`. -/
theorem ebCumulant_le {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    ebCumulant θ ≤ θ ^ 2 / (2 * (1 - θ)) := by
  let g : ℝ → ℝ := fun t ↦ t ^ 2 / (2 * (1 - t)) - (-Real.log (1 - t) - t)
  have hderiv : ∀ t ∈ interior (Set.Iio (1 : ℝ)),
      HasDerivWithinAt g (t ^ 2 / (2 * (1 - t) ^ 2)) (interior (Set.Iio (1 : ℝ))) t := by
    intro t ht; rw [interior_Iio] at ht
    have hne : 1 - t ≠ 0 := sub_ne_zero.mpr (Set.mem_Iio.mp ht).ne'
    have hden : HasDerivAt (fun y : ℝ ↦ 2 * (1 - y)) (-2) t := by
      convert ((hasDerivAt_id t).const_sub 1).const_mul 2 using 1
      · ext y; simp
      · norm_num
    have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / (2 * (1 - y)))
        ((2 * t * (2 * (1 - t)) - t ^ 2 * (-2)) / (2 * (1 - t)) ^ 2) t := by
      convert (hasDerivAt_pow 2 t).div hden (mul_ne_zero two_ne_zero hne) using 1; simp
    have hd2 : HasDerivAt (fun y : ℝ ↦ -Real.log (1 - y) - y) (1 / (1 - t) - 1) t := by
      convert (((hasDerivAt_id t).const_sub 1).log hne).neg.sub (hasDerivAt_id t) using 1
      · ext y; simp
      · simp; ring
    have heq : (2 * t * (2 * (1 - t)) - t ^ 2 * (-2)) / (2 * (1 - t)) ^ 2 -
        (1 / (1 - t) - 1) = t ^ 2 / (2 * (1 - t) ^ 2) := by field_simp; ring
    exact (heq ▸ (hd1.sub hd2)).hasDerivWithinAt
  have hcont : ContinuousOn g (Set.Iio (1 : ℝ)) := fun t ht ↦ ContinuousAt.continuousWithinAt
    (by have hne : 1 - t ≠ 0 := sub_ne_zero.mpr (Set.mem_Iio.mp ht).ne'
        fun_prop (disch := first | exact hne | exact mul_ne_zero two_ne_zero hne))
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iio 1) hcont hderiv fun t ht ↦ by
    rw [interior_Iio] at ht; positivity
  have h0 := hmono (Set.mem_Iio.mpr zero_lt_one) (Set.mem_Iio.mpr hθ.2) hθ.1
  simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_one,
    zero_div, Real.log_one, neg_zero, sub_self] at h0
  rw [ebCumulant_apply]; linarith

private lemma sub_sq_div_two_le_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ Real.log (1 + u) := by
  let k : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hderiv : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt k (t ^ 2 / (1 + t)) (interior (Set.Ici (0 : ℝ))) t := by
    intro t ht; rw [interior_Ici] at ht
    have hpos : 0 < 1 + t := by linarith [Set.mem_Ioi.mp ht]
    have hd1 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + t)) t := by
      convert ((hasDerivAt_id t).const_add 1).log hpos.ne' using 1
      · ext y; simp
      · simp
    have hd2 : HasDerivAt (fun y : ℝ ↦ y - y ^ 2 / 2) (1 - t) t := by
      convert (hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2) using 1
      · ext y; simp
      · simp
    have heq : 1 / (1 + t) - (1 - t) = t ^ 2 / (1 + t) := by field_simp; ring
    exact (heq ▸ (hd1.sub hd2)).hasDerivWithinAt
  have hcont : ContinuousOn k (Set.Ici (0 : ℝ)) := fun t ht ↦
    ContinuousAt.continuousWithinAt (by fun_prop (disch := exact by linarith [Set.mem_Ici.mp ht]))
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont hderiv fun t ht ↦ by
    rw [interior_Ici] at ht; exact div_nonneg (sq_nonneg t) (by linarith [Set.mem_Ioi.mp ht])
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  simp only [k, add_zero, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_self] at h0
  linarith

/-- **Fan–Grama–Liu deterministic exponential inequality**: for every `θ ∈ [0, 1)` and `x ≥ -1`,
`Real.exp (θ * x - ebCumulant θ * x ^ 2) ≤ 1 + θ * x`. -/
theorem exp_sub_ebCumulant_mul_sq_le {θ x : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hx : -1 ≤ x) :
    Real.exp (θ * x - ebCumulant θ * x ^ 2) ≤ 1 + θ * x := by
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
  · simp
  have h1θx_pos : 0 < 1 + θ * x := by nlinarith [hθ.2]
  rw [← Real.le_log_iff_exp_le h1θx_pos]
  rcases le_or_gt 0 x with hx_nn | hx_neg
  · have h1 : θ * x - ebCumulant θ * x ^ 2 ≤ θ * x - (θ * x) ^ 2 / 2 := by
      have hsq := mul_le_mul_of_nonneg_right (sq_div_two_le_ebCumulant hθ) (sq_nonneg x)
      linarith [show (θ * x) ^ 2 / 2 = θ ^ 2 / 2 * x ^ 2 by ring]
    exact h1.trans (sub_sq_div_two_le_log_one_add (mul_nonneg hθ_pos.le hx_nn))
  · rcases eq_or_lt_of_le hx with rfl | hx_gt
    · rw [ebCumulant_apply]; ring_nf; exact le_rfl
    · by_contra! hlt
      let h : ℝ → ℝ := fun t ↦ Real.log (1 + θ * t) - θ * t + ebCumulant θ * t ^ 2
      let h' : ℝ → ℝ := fun t ↦ θ / (1 + θ * t) - θ + 2 * ebCumulant θ * t
      have hx_neg_val : h x < 0 := by simp only [h]; linarith
      have h_neg1 : h (-1) = 0 := by simp only [h, ebCumulant_apply]; ring_nf
      have h_zero : h 0 = 0 := by simp [h]
      have h_pos_Icc : ∀ t ∈ Set.Icc (-1 : ℝ) 0, 0 < 1 + θ * t :=
        fun t ht ↦ by nlinarith [ht.1, hθ.2]
      have hcont : ContinuousOn h (Set.Icc (-1 : ℝ) 0) := fun t ht ↦
        ContinuousAt.continuousWithinAt (by fun_prop (disch := exact (h_pos_Icc t ht).ne'))
      have hderiv : ∀ t ∈ Set.Ioo (-1 : ℝ) 0, HasDerivAt h (h' t) t := fun t ht ↦ by
        have hne : 1 + θ * t ≠ 0 := (h_pos_Icc t (Set.Ioo_subset_Icc_self ht)).ne'
        have hd1 : HasDerivAt (fun y ↦ Real.log (1 + θ * y)) (θ / (1 + θ * t)) t := by
          simpa using (((hasDerivAt_id t).const_mul θ).const_add 1).log hne
        have hd2 : HasDerivAt (fun y ↦ θ * y) θ t := by
          simpa using (hasDerivAt_id t).const_mul θ
        have hd3 : HasDerivAt (fun y ↦ ebCumulant θ * y ^ 2) (2 * ebCumulant θ * t) t := by
          convert (hasDerivAt_pow 2 t).const_mul (ebCumulant θ) using 1; ring
        exact (hd1.sub hd2).add hd3
      obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := exists_hasDerivAt_eq_slope h h' hx_gt
        (hcont.mono (Set.Icc_subset_Icc_right hx_neg.le))
        (fun t ht ↦ hderiv t (Set.Ioo_subset_Ioo_right hx_neg.le ht))
      obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := exists_hasDerivAt_eq_slope h h' hx_neg
        (hcont.mono (Set.Icc_subset_Icc_left hx_gt.le))
        (fun t ht ↦ hderiv t (Set.Ioo_subset_Ioo_left hx_gt.le ht))
      have hc₁_lt : h' c₁ < 0 := by
        rw [hc₁_eq, h_neg1, sub_zero]; exact div_neg_of_neg_of_pos hx_neg_val (by linarith)
      have hc₂_gt : 0 < h' c₂ := by
        rw [hc₂_eq, h_zero, zero_sub]; exact div_pos (neg_pos.mpr hx_neg_val) (by linarith)
      have hc₁_Ioo : c₁ ∈ Set.Ioo (-1 : ℝ) 0 := ⟨hc₁_mem.1, hc₁_mem.2.trans hx_neg⟩
      have hc₂_Ioo : c₂ ∈ Set.Ioo (-1 : ℝ) 0 := ⟨hx_gt.trans hc₂_mem.1, hc₂_mem.2⟩
      have hfactor : ∀ t ∈ Set.Ioo (-1 : ℝ) 0,
          h' t = t * (2 * ebCumulant θ - θ ^ 2 / (1 + θ * t)) := fun t ht ↦ by
        have hne : 1 + θ * t ≠ 0 := (h_pos_Icc t (Set.Ioo_subset_Icc_self ht)).ne'
        simp only [h']; field_simp; ring
      have hφ₁ : 0 < 2 * ebCumulant θ - θ ^ 2 / (1 + θ * c₁) :=
        pos_of_mul_neg_right (hfactor c₁ hc₁_Ioo ▸ hc₁_lt) hc₁_Ioo.2.le
      have hφ₂ : 2 * ebCumulant θ - θ ^ 2 / (1 + θ * c₂) < 0 :=
        neg_of_mul_pos_right (hfactor c₂ hc₂_Ioo ▸ hc₂_gt) hc₂_Ioo.2.le
      have hfrac : θ ^ 2 / (1 + θ * c₂) < θ ^ 2 / (1 + θ * c₁) :=
        div_lt_div_of_pos_left (sq_pos_of_pos hθ_pos)
          (h_pos_Icc c₁ (Set.Ioo_subset_Icc_self hc₁_Ioo))
          (by nlinarith [hc₁_mem.2.trans hc₂_mem.1])
      linarith

/-- **One-step conditional empirical Bernstein exponential inequality**: for a `P`-integrable
random variable `X` with `|X| ≤ b` `P`-almost everywhere (`0 < b`) and any `lam ∈ [0, 1 / b)`,
`exp (lam * (X - P[X | 𝒢]) - lam ^ 2 * X ^ 2 / (2 * (1 - lam * b)))` is `P`-integrable and has
`𝒢`-conditional expectation at most `1` `P`-almost everywhere. -/
theorem condExp_exp_eb_le {Ω : Type*} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (h𝒢 : 𝒢 ≤ mΩ) {X : Ω → ℝ}
    (hX_meas : StronglyMeasurable X) (hX_int : Integrable X P) {b : ℝ} (hb : 0 < b)
    (hX_bdd : ∀ᵐ ω ∂P, |X ω| ≤ b) {lam : ℝ} (hlam : lam ∈ Set.Ico (0 : ℝ) (1 / b)) :
    Integrable (fun ω ↦
      Real.exp (lam * (X ω - P[X | 𝒢] ω) - lam ^ 2 * X ω ^ 2 / (2 * (1 - lam * b)))) P ∧
      P[fun ω ↦ Real.exp (lam * (X ω - P[X | 𝒢] ω) -
        lam ^ 2 * X ω ^ 2 / (2 * (1 - lam * b))) | 𝒢] ≤ᵐ[P] 1 := by
  have hθ : lam * b ∈ Set.Ico (0 : ℝ) 1 := ⟨mul_nonneg hlam.1 hb.le, (lt_div_iff₀ hb).mp hlam.2⟩
  have hcond_meas : StronglyMeasurable (P[X | 𝒢]) := (stronglyMeasurable_condExp (m := 𝒢)).mono h𝒢
  let F : Ω → ℝ := fun ω ↦
    Real.exp (lam * (X ω - P[X | 𝒢] ω) - lam ^ 2 * X ω ^ 2 / (2 * (1 - lam * b)))
  let g : Ω → ℝ := fun ω ↦ Real.exp (-lam * P[X | 𝒢] ω)
  let Y : Ω → ℝ := fun ω ↦ 1 + lam * X ω
  have hF_meas : StronglyMeasurable F := by
    refine Real.continuous_exp.comp_stronglyMeasurable
      (((hX_meas.sub hcond_meas).const_mul lam).sub ?_)
    simpa only [div_eq_mul_inv] using
      (((continuous_pow 2).comp_stronglyMeasurable hX_meas).const_mul (lam ^ 2)).mul_const
        (2 * (1 - lam * b))⁻¹
  have hg_meas_𝒢 : StronglyMeasurable[𝒢] g :=
    Real.continuous_exp.comp_stronglyMeasurable (stronglyMeasurable_condExp.const_mul (-lam))
  have hgY_meas : StronglyMeasurable (g * Y) :=
    (hg_meas_𝒢.mono h𝒢).mul (stronglyMeasurable_const.add (hX_meas.const_mul lam))
  have hF_le_gY : F ≤ᵐ[P] g * Y := by
    filter_upwards [hX_bdd] with ω hω
    have hxb : -1 ≤ X ω / b := by rw [le_div_iff₀ hb, neg_one_mul]; exact (abs_le.mp hω).1
    have hdet := exp_sub_ebCumulant_mul_sq_le hθ hxb
    have hcum : ebCumulant (lam * b) * (X ω / b) ^ 2 ≤ lam ^ 2 * X ω ^ 2 / (2 * (1 - lam * b)) :=
      (mul_le_mul_of_nonneg_right (ebCumulant_le hθ) (sq_nonneg (X ω / b))).trans_eq
        (by field_simp)
    have hmul : (lam * b) * (X ω / b) = lam * X ω := by field_simp [hb.ne']
    have hexp_le : Real.exp (lam * X ω - lam ^ 2 * X ω ^ 2 / (2 * (1 - lam * b))) ≤
        1 + lam * X ω := (Real.exp_le_exp.mpr (by linarith)).trans (hmul ▸ hdet)
    have hF_eq : F ω = Real.exp (-lam * P[X | 𝒢] ω) *
        Real.exp (lam * X ω - lam ^ 2 * X ω ^ 2 / (2 * (1 - lam * b))) := by
      simp only [F, ← Real.exp_add]; congr 1; ring
    rw [hF_eq, Pi.mul_apply]; exact mul_le_mul_of_nonneg_left hexp_le (Real.exp_nonneg _)
  have hcond_bdd : ∀ᵐ ω ∂P, |P[X | 𝒢] ω| ≤ b := by
    have h_up := condExp_mono (m := 𝒢) hX_int (integrable_const b)
      (by filter_upwards [hX_bdd] with ω hω using (abs_le.mp hω).2)
    have h_lo := condExp_mono (m := 𝒢) (integrable_const (-b)) hX_int
      (by filter_upwards [hX_bdd] with ω hω using (abs_le.mp hω).1)
    rw [condExp_const (μ := P) h𝒢 b] at h_up; rw [condExp_const (μ := P) h𝒢 (-b)] at h_lo
    filter_upwards [h_lo, h_up] with ω h1 h2; exact abs_le.mpr ⟨h1, h2⟩
  have hgY_int : Integrable (g * Y) P := by
    refine Integrable.of_bound hgY_meas.aestronglyMeasurable
      (Real.exp (lam * b) * (1 + lam * b)) ?_
    filter_upwards [hX_bdd, hcond_bdd] with ω hXω hCω
    have h1 : 0 < g ω := Real.exp_pos _
    have h2 : g ω ≤ Real.exp (lam * b) :=
      Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp hCω).1, hlam.1])
    have h3 : 0 ≤ Y ω := by nlinarith [(abs_le.mp hXω).1, hlam.1, (lt_div_iff₀ hb).mp hlam.2]
    have h4 : Y ω ≤ 1 + lam * b := by nlinarith [(abs_le.mp hXω).2, hlam.1]
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1.le h3)]
    exact mul_le_mul h2 h4 h3 (Real.exp_nonneg _)
  have hF_int : Integrable F P := hgY_int.mono' hF_meas.aestronglyMeasurable
    (by filter_upwards [hF_le_gY] with ω hω
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]; exact hω)
  refine ⟨hF_int, ?_⟩; change P[F | 𝒢] ≤ᵐ[P] 1
  have hY_int : Integrable Y P := (integrable_const 1).add (hX_int.const_mul lam)
  have hce_mono := condExp_mono (m := 𝒢) hF_int hgY_int hF_le_gY
  have hce_pull := condExp_mul_of_stronglyMeasurable_left hg_meas_𝒢 hgY_int hY_int
  have hce_Y : P[Y | 𝒢] =ᵐ[P] fun ω ↦ 1 + lam * P[X | 𝒢] ω := by
    filter_upwards [condExp_add (integrable_const 1) (hX_int.const_mul lam) 𝒢,
      condExp_smul (μ := P) lam X 𝒢] with ω h1 h3
    change P[(fun x ↦ 1) + fun x ↦ lam * X x | 𝒢] ω = 1 + lam * P[X | 𝒢] ω
    rw [h1, Pi.add_apply, condExp_const (μ := P) h𝒢 (1 : ℝ)]; exact congrArg (1 + ·) h3
  filter_upwards [hce_mono, hce_pull, hce_Y] with ω h1 h2 h3
  refine h1.trans (h2.trans_le ?_); simp only [Pi.mul_apply, Pi.one_apply, g, h3]
  calc Real.exp (-lam * P[X | 𝒢] ω) * (1 + lam * P[X | 𝒢] ω)
      ≤ Real.exp (-lam * P[X | 𝒢] ω) * Real.exp (lam * P[X | 𝒢] ω) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (lam * P[X | 𝒢] ω)])
          (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero

end ExponentialCumulant

/-! ### Dyadic scale index, peeling helpers, and 1D stitched sub-Gaussian bound -/

section DyadicStitching

/-- The dyadic scale index `⌈log₂ (max v 1)⌉` used in geometric epoch peeling and stitching. -/
noncomputable def dyadicScaleIndex (v : ℝ) : ℕ :=
  Nat.ceil (Real.logb 2 (max v 1))

/-- Unapplied definitional equality for `dyadicScaleIndex`. -/
theorem dyadicScaleIndex_def : dyadicScaleIndex = fun v ↦ Nat.ceil (Real.logb 2 (max v 1)) := by
  rfl

/-- Pointwise evaluation of `dyadicScaleIndex`. -/
@[simp, grind =]
theorem dyadicScaleIndex_apply (v : ℝ) :
    dyadicScaleIndex v = Nat.ceil (Real.logb 2 (max v 1)) := by
  rfl

/-- For `v ≤ 1`, the dyadic scale index vanishes. -/
theorem dyadicScaleIndex_of_le_one {v : ℝ} (hv : v ≤ 1) : dyadicScaleIndex v = 0 := by
  simp [max_eq_right hv]

/-- At `0`, `dyadicScaleIndex 0 = 0`. -/
theorem dyadicScaleIndex_zero : dyadicScaleIndex 0 = 0 :=
  dyadicScaleIndex_of_le_one zero_le_one

/-- Monotonicity of `dyadicScaleIndex`. -/
theorem dyadicScaleIndex_mono : Monotone dyadicScaleIndex := fun _ _ hv ↦
  Nat.ceil_mono (Real.logb_le_logb_of_le (by norm_num) (by positivity) (max_le_max_right 1 hv))

/-- Borel measurability of `dyadicScaleIndex`. -/
theorem measurable_dyadicScaleIndex : Measurable dyadicScaleIndex :=
  dyadicScaleIndex_mono.measurable

/-- Clamped lower dyadic sandwich bound `max v 1 ≤ 2 ^ dyadicScaleIndex v`. -/
theorem max_le_two_pow_dyadicScaleIndex (v : ℝ) : max v 1 ≤ (2 : ℝ) ^ dyadicScaleIndex v := by
  calc max v 1 = (2 : ℝ) ^ Real.logb 2 (max v 1) :=
        (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
    _ ≤ (2 : ℝ) ^ (dyadicScaleIndex v : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    _ = (2 : ℝ) ^ dyadicScaleIndex v := Real.rpow_natCast 2 (dyadicScaleIndex v)

/-- Unclamped lower dyadic sandwich bound `v ≤ 2 ^ dyadicScaleIndex v`. -/
theorem le_two_pow_dyadicScaleIndex (v : ℝ) : v ≤ (2 : ℝ) ^ dyadicScaleIndex v :=
  (le_max_left v 1).trans (max_le_two_pow_dyadicScaleIndex v)

/-- Strict upper dyadic sandwich bound `2 ^ dyadicScaleIndex v < 2 * max v 1`. -/
theorem two_pow_dyadicScaleIndex_lt (v : ℝ) : (2 : ℝ) ^ dyadicScaleIndex v < 2 * max v 1 := by
  have hlt :=
    Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (le_max_right v 1))
  calc (2 : ℝ) ^ dyadicScaleIndex v = (2 : ℝ) ^ (dyadicScaleIndex v : ℝ) :=
        (Real.rpow_natCast 2 (dyadicScaleIndex v)).symm
    _ < (2 : ℝ) ^ (Real.logb 2 (max v 1) + 1) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlt
    _ = (2 : ℝ) ^ Real.logb 2 (max v 1) * (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _
    _ = 2 * max v 1 := by
        rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_one, mul_comm]

/-- Non-strict upper dyadic sandwich bound `2 ^ dyadicScaleIndex v ≤ 2 * max v 1`. -/
theorem two_pow_dyadicScaleIndex_le (v : ℝ) : (2 : ℝ) ^ dyadicScaleIndex v ≤ 2 * max v 1 :=
  (two_pow_dyadicScaleIndex_lt v).le

/-- Nonnegativity of the logarithmic dyadic epoch penalty `log ((k + 1) * (k + 2))`. -/
theorem log_dyadic_weight_nonneg (k : ℕ) : 0 ≤ Real.log ((k + 1 : ℝ) * (k + 2 : ℝ)) :=
  Real.log_nonneg (by have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k; nlinarith)

/-- Monotonicity of the logarithmic dyadic epoch penalty `k ↦ log ((k + 1) * (k + 2))`. -/
theorem log_dyadic_weight_mono :
    Monotone (fun k : ℕ ↦ Real.log ((k + 1 : ℝ) * (k + 2 : ℝ))) := fun k₁ k₂ hk ↦
  Real.log_le_log (by positivity) (by have hk' : (k₁ : ℝ) ≤ k₂ := Nat.cast_le.mpr hk; nlinarith)

private lemma sum_range_one_div_succ_mul_le (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 1 : ℝ) * (k + 2 : ℝ)) ≤ 1 := by
  have htel : ∀ k : ℕ, (1 : ℝ) / ((k + 1 : ℝ) * (k + 2 : ℝ)) =
      1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ) := fun k ↦ by field_simp; ring
  have hsum : ∑ k ∈ Finset.range N, (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) =
      1 - 1 / (N + 1 : ℝ) := by
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  simp_rw [htel, hsum]; linarith [show (0 : ℝ) ≤ 1 / (N + 1 : ℝ) by positivity]

/-- Telescoping dyadic error-allocation bound
`∑' k : ℕ, ENNReal.ofReal (α / ((k + 1) * (k + 2))) ≤ ENNReal.ofReal α` for `0 ≤ α`. -/
theorem tsum_ofReal_alpha_div_succ_mul_le {α : ℝ} (hα : 0 ≤ α) :
    ∑' k : ℕ, ENNReal.ofReal (α / ((k + 1 : ℝ) * (k + 2 : ℝ))) ≤ ENNReal.ofReal α := by
  have h1 : ∑' k : ℕ, ENNReal.ofReal (1 / ((k + 1 : ℝ) * (k + 2 : ℝ))) ≤ 1 := by
    rw [tsum_eq_iSup_sum]; refine iSup_le fun s ↦ ?_
    have hnn : ∀ k : ℕ, 0 ≤ (1 : ℝ) / ((k + 1 : ℝ) * (k + 2 : ℝ)) := fun k ↦ by positivity
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hnn k)]
    exact ENNReal.ofReal_le_one.mpr ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_range_sup_succ s) (fun k _ _ ↦ hnn k)).trans
      (sum_range_one_div_succ_mul_le _))
  have h_eq : ∀ k : ℕ, ENNReal.ofReal (α / ((k + 1 : ℝ) * (k + 2 : ℝ))) =
      ENNReal.ofReal α * ENNReal.ofReal (1 / ((k + 1 : ℝ) * (k + 2 : ℝ))) := fun k ↦ by
    rw [← ENNReal.ofReal_mul hα, div_eq_mul_one_div]
  simp_rw [h_eq, ENNReal.tsum_mul_left]; simpa using mul_le_mul_of_nonneg_left h1 zero_le

/-- Countable peeling union-bound helper: if `Good` is measurable, `Goodᶜ ⊆ ⋃ i, Bad i`, each
`P (Bad i) ≤ ENNReal.ofReal (αi i)`, and `∑' i, ENNReal.ofReal (αi i) ≤ ENNReal.ofReal α` with
`0 ≤ α`, then `1 - α ≤ P.real Good`. -/
theorem measureReal_ge_one_sub_of_peeling {Ω ι : Type*} [Countable ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {Good : Set Ω} (hGood_meas : MeasurableSet Good) (Bad : ι → Set Ω)
    {α : ℝ} (hα0 : 0 ≤ α) (αi : ι → ℝ) (hBad_le : ∀ i, P (Bad i) ≤ ENNReal.ofReal (αi i))
    (hsub : Goodᶜ ⊆ ⋃ i, Bad i) (hsum : ∑' i, ENNReal.ofReal (αi i) ≤ ENNReal.ofReal α) :
    1 - α ≤ P.real Good := by
  have hP_compl : P Goodᶜ ≤ ENNReal.ofReal α :=
    (measure_mono hsub).trans ((measure_iUnion_le Bad).trans ((tsum_le_tsum hBad_le).trans hsum))
  have hPreal_compl : P.real Goodᶜ ≤ α := by
    rw [measureReal_def, ← ENNReal.toReal_ofReal hα0]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hP_compl
  linarith [(measureReal_add_measureReal_compl hGood_meas).trans (probReal_univ (μ := P))]

/-- Multiplicative supermartingale Ville maximal inequality over `[t₀, t]`: if `(W t)` is
`ℱ`-adapted, almost-everywhere nonnegative, integrable, and satisfies `P[W t | ℱ (t - 1)] ≤ 1`
almost everywhere for `t ≥ t₀` (`1 ≤ t₀`), then for every `δ > 0`,
`P {ω | ∃ t ≥ t₀, 1 / δ ≤ ∏ s ∈ Finset.Icc t₀ t, W s ω} ≤ ENNReal.ofReal δ`. -/
theorem measure_exists_Icc_prod_ge_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) {P : Measure Ω} [IsProbabilityMeasure P] {t₀ : ℕ} (ht₀ : 1 ≤ t₀)
    {W : ℕ → Ω → ℝ} (hW_meas : ∀ t ≥ t₀, StronglyMeasurable[ℱ t] (W t))
    (hW_nn : ∀ t ≥ t₀, 0 ≤ᵐ[P] W t) (hW_int : ∀ t ≥ t₀, Integrable (W t) P)
    (hW_cond : ∀ t ≥ t₀, P[W t | ℱ (t - 1)] ≤ᵐ[P] 1) {δ : ℝ} (hδ : 0 < δ) :
    P {ω | ∃ t ≥ t₀, 1 / δ ≤ ∏ s ∈ Finset.Icc t₀ t, W s ω} ≤ ENNReal.ofReal δ := by
  classical
  let Y : ℕ → Ω → ℝ := fun n ω ↦ if t₀ ≤ n + 1 then W (n + 1) ω else 1
  have hY_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (Y n) := fun n ↦ by
    by_cases h : t₀ ≤ n + 1
    · simp only [Y, h, ↓reduceIte]; exact hW_meas (n + 1) h
    · simp only [Y, h, ↓reduceIte]; exact stronglyMeasurable_const
  have hY_int : ∀ n, Integrable (Y n) P := fun n ↦ by
    by_cases h : t₀ ≤ n + 1
    · simp only [Y, h, ↓reduceIte]; exact hW_int (n + 1) h
    · simp only [Y, h, ↓reduceIte]; exact integrable_const 1
  have hY_nn : ∀ n, 0 ≤ᵐ[P] Y n := fun n ↦ by
    by_cases h : t₀ ≤ n + 1
    · simp only [Y, h, ↓reduceIte]; exact hW_nn (n + 1) h
    · simp only [Y, h, ↓reduceIte]; exact Filter.Eventually.of_forall fun _ ↦ zero_le_one
  have hY_cond : ∀ n, P[Y n | ℱ n] ≤ᵐ[P] fun _ ↦ 1 := fun n ↦ by
    by_cases h : t₀ ≤ n + 1
    · have h_eq : Y n = W (n + 1) := by ext ω; simp [Y, h]
      rw [h_eq]; exact (Nat.add_sub_cancel n 1) ▸ hW_cond (n + 1) h
    · have h_eq : Y n = fun _ ↦ (1 : ℝ) := by ext ω; simp [Y, h]
      rw [h_eq, condExp_const (μ := P) (ℱ.le n) (1 : ℝ)]
  have hE := isEProcess_bettingWealthProcess hY_meas hY_int (fun _ ↦ stronglyMeasurable_const)
    (fun n ↦ by filter_upwards [hY_nn n] with ω hω; simpa using hω)
    (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ zero_le_one) hY_cond
  have hprod_eq : ∀ t ≥ t₀, ∀ ω,
      bettingWealthProcess Y 1 1 t ω = ∏ s ∈ Finset.Icc t₀ t, W s ω := by
    intro t ht ω; rw [bettingWealthProcess_eq_prod]
    have h1 : ∏ k ∈ Finset.range t, (1 + (1 : ℕ → Ω → ℝ) k ω * (Y k ω - 1)) =
        ∏ k ∈ Finset.range t, if t₀ ≤ k + 1 then W (k + 1) ω else 1 :=
      Finset.prod_congr rfl fun k _ ↦ by simp [Y]
    rw [h1, ← Finset.prod_filter]; refine Finset.prod_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_filter, Finset.mem_range] at hk
      exact Finset.mem_Icc.mpr ⟨hk.2, hk.1⟩
    · intro _ _ _ _ h; omega
    · intro s hs; rw [Finset.mem_Icc] at hs
      exact ⟨s - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
    · intro _ _; rfl
  have hsub : {ω | ∃ t ≥ t₀, 1 / δ ≤ ∏ s ∈ Finset.Icc t₀ t, W s ω} ⊆
      {ω | ∃ n : ℕ, 1 / δ ≤ bettingWealthProcess Y 1 1 n ω} := by
    rintro ω ⟨t, ht, hle⟩; exact ⟨t, (hprod_eq t ht ω).symm ▸ hle⟩
  exact (measure_mono hsub).trans (hE.measure_exists_one_div_le hδ)

/-- The one-dimensional dyadic-stitched sub-Gaussian boundary function
`subgaussianStitchedBoundary α v = √(max v 1 * (log (1 / α) + log ((k + 1) * (k + 2))))`
where `k = dyadicScaleIndex v`. -/
noncomputable def subgaussianStitchedBoundary (α v : ℝ) : ℝ :=
  Real.sqrt (max v 1 * (Real.log (1 / α) +
    Real.log ((dyadicScaleIndex v + 1 : ℝ) * (dyadicScaleIndex v + 2 : ℝ))))

/-- Unapplied definitional equality for `subgaussianStitchedBoundary`. -/
theorem subgaussianStitchedBoundary_def :
    subgaussianStitchedBoundary = fun α v ↦ Real.sqrt (max v 1 *
      (Real.log (1 / α) + Real.log ((dyadicScaleIndex v + 1 : ℝ) *
        (dyadicScaleIndex v + 2 : ℝ)))) := by
  rfl

/-- Pointwise evaluation of `subgaussianStitchedBoundary`. -/
@[simp, grind =]
theorem subgaussianStitchedBoundary_apply (α v : ℝ) :
    subgaussianStitchedBoundary α v = Real.sqrt (max v 1 *
      (Real.log (1 / α) + Real.log ((dyadicScaleIndex v + 1 : ℝ) *
        (dyadicScaleIndex v + 2 : ℝ)))) := by
  rfl

/-- Nonnegativity of `subgaussianStitchedBoundary α v`. -/
theorem subgaussianStitchedBoundary_nonneg (α v : ℝ) : 0 ≤ subgaussianStitchedBoundary α v :=
  Real.sqrt_nonneg _

/-- Monotonicity of `v ↦ subgaussianStitchedBoundary α v` for `α ∈ (0, 1]`. -/
theorem subgaussianStitchedBoundary_mono {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Monotone (subgaussianStitchedBoundary α) := fun v₁ v₂ hv ↦
  Real.sqrt_le_sqrt (mul_le_mul (max_le_max_right 1 hv)
    (add_le_add le_rfl (log_dyadic_weight_mono (dyadicScaleIndex_mono hv)))
    (add_nonneg (Real.log_nonneg ((one_le_div hα0).mpr hα1)) (log_dyadic_weight_nonneg _))
    (by positivity))

/-- Borel measurability of `v ↦ subgaussianStitchedBoundary α v`. -/
theorem measurable_subgaussianStitchedBoundary (α : ℝ) :
    Measurable (subgaussianStitchedBoundary α) := by
  have hcast : Measurable (fun v : ℝ ↦ (dyadicScaleIndex v : ℝ)) :=
    measurable_from_nat.comp measurable_dyadicScaleIndex
  exact ((measurable_id.max measurable_const).mul (measurable_const.add
    (Real.measurable_log.comp
      ((hcast.add measurable_const).mul (hcast.add measurable_const))))).sqrt

/-- **1D dyadic-stitched sub-Gaussian bound**: if `(X t)` is `ℱ`-adapted and `(v t)` is
`ℱ (t - 1)`-predictable for `t ≥ t₀` (`1 ≤ t₀`), and for every `lam > 0` and `t ≥ t₀`,
`exp (lam * X t - 2 ^ γ * lam ^ 2 * v t)` is integrable and has `ℱ (t - 1)`-conditional
expectation at most `1`, then with probability at least `1 - α` (`α ∈ (0, 1)`), simultaneously
for all `t ≥ t₀`, `∑ s ∈ Finset.Icc t₀ t, X s ω ≤`
`2 ^ ((γ + 3) / 2) * subgaussianStitchedBoundary α (∑ s ∈ Finset.Icc t₀ t, v s ω)`. -/
theorem measureReal_forall_Icc_sum_le_stitchedSubgaussianBound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {t₀ : ℕ} (ht₀ : 1 ≤ t₀) {X v : ℕ → Ω → ℝ}
    (hX_meas : ∀ t ≥ t₀, StronglyMeasurable[ℱ t] (X t))
    (hv_meas : ∀ t ≥ t₀, StronglyMeasurable[ℱ (t - 1)] (v t))
    {γ : ℝ} (hmgf : ∀ (lam : ℝ), 0 < lam → ∀ t ≥ t₀,
      Integrable (fun ω ↦ Real.exp (lam * X t ω - 2 ^ γ * lam ^ 2 * v t ω)) P ∧
        P[fun ω ↦ Real.exp (lam * X t ω - 2 ^ γ * lam ^ 2 * v t ω) | ℱ (t - 1)] ≤ᵐ[P] 1)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    1 - α ≤ P.real {ω | ∀ t ≥ t₀, ∑ s ∈ Finset.Icc t₀ t, X s ω ≤
        2 ^ ((γ + 3) / 2) * subgaussianStitchedBoundary α (∑ s ∈ Finset.Icc t₀ t, v s ω)} := by
  let Good : Set Ω := {ω | ∀ t ≥ t₀, ∑ s ∈ Finset.Icc t₀ t, X s ω ≤
      2 ^ ((γ + 3) / 2) * subgaussianStitchedBoundary α (∑ s ∈ Finset.Icc t₀ t, v s ω)}
  have hGood_meas : MeasurableSet Good := by
    have heq : Good = ⋂ t ∈ Set.Ici t₀, {ω | ∑ s ∈ Finset.Icc t₀ t, X s ω ≤
        2 ^ ((γ + 3) / 2) * subgaussianStitchedBoundary α (∑ s ∈ Finset.Icc t₀ t, v s ω)} := by
      ext ω; simp [Good]
    rw [heq]; refine MeasurableSet.biInter (Set.to_countable _) fun t _ ↦ measurableSet_le
      (Finset.measurable_fun_sum (Finset.Icc t₀ t) fun s hs ↦
        ((hX_meas s (Finset.mem_Icc.mp hs).1).mono (ℱ.le s)).measurable)
      (measurable_const.mul ((measurable_subgaussianStitchedBoundary α).comp
        (Finset.measurable_fun_sum (Finset.Icc t₀ t) fun s hs ↦
          ((hv_meas s (Finset.mem_Icc.mp hs).1).mono (ℱ.le (s - 1))).measurable)))
  let αk : ℕ → ℝ := fun k ↦ α / ((k + 1 : ℝ) * (k + 2 : ℝ))
  let Lk : ℕ → ℝ := fun k ↦ Real.log (1 / α) + Real.log ((k + 1 : ℝ) * (k + 2 : ℝ))
  let lamk : ℕ → ℝ := fun k ↦ Real.sqrt (Lk k / ((2 : ℝ) ^ γ * (2 : ℝ) ^ k))
  have hαk_pos : ∀ k, 0 < αk k := fun k ↦ by positivity [hα.1]
  have hLk_pos : ∀ k, 0 < Lk k := fun k ↦ by
    linarith [Real.log_pos ((one_lt_div hα.1).mpr hα.2), log_dyadic_weight_nonneg k]
  have hlamk_pos : ∀ k, 0 < lamk k := fun k ↦
    Real.sqrt_pos.mpr (div_pos (hLk_pos k) (mul_pos (Real.rpow_pos_of_pos zero_lt_two γ)
      (pow_pos zero_lt_two k)))
  let Wk : ℕ → ℕ → Ω → ℝ := fun k t ω ↦
    Real.exp (lamk k * X t ω - (2 : ℝ) ^ γ * lamk k ^ 2 * v t ω)
  let Bad : ℕ → Set Ω := fun k ↦ {ω | ∃ t ≥ t₀, 1 / αk k ≤ ∏ s ∈ Finset.Icc t₀ t, Wk k s ω}
  have hBad_le : ∀ k, P (Bad k) ≤ ENNReal.ofReal (αk k) := fun k ↦
    measure_exists_Icc_prod_ge_le ℱ ht₀
      (fun t ht ↦ Real.continuous_exp.comp_stronglyMeasurable
        (((hX_meas t ht).const_mul (lamk k)).sub
          (((hv_meas t ht).mono (ℱ.mono (Nat.sub_le t 1))).const_mul
            ((2 : ℝ) ^ γ * lamk k ^ 2))))
      (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
      (fun t ht ↦ (hmgf (lamk k) (hlamk_pos k) t ht).1)
      (fun t ht ↦ (hmgf (lamk k) (hlamk_pos k) t ht).2) (hαk_pos k)
  have hsub : Goodᶜ ⊆ ⋃ k : ℕ, Bad k := by
    intro ω hω; simp only [Good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨t, ht, hgt⟩ := hω; let V : ℝ := ∑ s ∈ Finset.Icc t₀ t, v s ω
    let k : ℕ := dyadicScaleIndex V; refine Set.mem_iUnion.mpr ⟨k, t, ht, ?_⟩
    have h1div : 1 / αk k = Real.exp (Lk k) := by
      have hpos : 0 < (k + 1 : ℝ) * (k + 2 : ℝ) := by positivity
      rw [← Real.log_injOn_pos.eq_iff (one_div_pos.mpr (hαk_pos k)) (Real.exp_pos _), Real.log_exp]
      simp only [αk, Lk]
      rw [one_div_div, Real.log_div hpos.ne' hα.1.ne', one_div, Real.log_inv]; ring
    have hprod_exp : ∏ s ∈ Finset.Icc t₀ t, Wk k s ω =
        Real.exp (lamk k * (∑ s ∈ Finset.Icc t₀ t, X s ω) - (2 : ℝ) ^ γ * lamk k ^ 2 * V) := by
      simp only [Wk, ← Real.exp_sum]; congr 1
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [h1div, hprod_exp, Real.exp_le_exp]
    have h2g_pos : (0 : ℝ) < (2 : ℝ) ^ γ := Real.rpow_pos_of_pos zero_lt_two γ
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos zero_lt_two k
    have hlam_sq : lamk k ^ 2 = Lk k / ((2 : ℝ) ^ γ * (2 : ℝ) ^ k) :=
      Real.sq_sqrt (div_pos (hLk_pos k) (mul_pos h2g_pos h2k_pos)).le
    have hquad_le : (2 : ℝ) ^ γ * lamk k ^ 2 * V ≤ Lk k := by
      calc (2 : ℝ) ^ γ * lamk k ^ 2 * V ≤ (2 : ℝ) ^ γ * lamk k ^ 2 * (2 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left (le_two_pow_dyadicScaleIndex V) (by positivity)
        _ = Lk k := by rw [hlam_sq]; field_simp
    have hbound_le : 2 ^ ((γ + 3) / 2) * subgaussianStitchedBoundary α V ≥
        (Lk k + (2 : ℝ) ^ γ * lamk k ^ 2 * V) / lamk k := by
      have h1 : (Lk k + (2 : ℝ) ^ γ * lamk k ^ 2 * V) / lamk k ≤ (Lk k + Lk k) / lamk k :=
        div_le_div_of_nonneg_right (add_le_add_right hquad_le (Lk k)) (hlamk_pos k).le
      have h2 : (Lk k + Lk k) / lamk k =
          2 * Real.sqrt ((2 : ℝ) ^ γ * (2 : ℝ) ^ k * Lk k) := by
        have hLk_nn : 0 ≤ Lk k := (hLk_pos k).le
        dsimp only [lamk]; rw [Real.sqrt_div hLk_nn, div_div_eq_mul_div, Real.sqrt_mul h2g_pos.le,
          Real.sqrt_mul (mul_nonneg h2g_pos.le h2k_pos.le)]
        have hsq_eq : Real.sqrt (Lk k) * Real.sqrt (Lk k) = Lk k := Real.mul_self_sqrt hLk_nn
        have hrt_ne : Real.sqrt (Lk k) ≠ 0 := (Real.sqrt_pos.mpr (hLk_pos k)).ne'
        calc (Lk k + Lk k) * (Real.sqrt ((2 : ℝ) ^ γ) * Real.sqrt ((2 : ℝ) ^ k)) /
              Real.sqrt (Lk k)
            = 2 * (Real.sqrt (Lk k) * Real.sqrt (Lk k)) *
                (Real.sqrt ((2 : ℝ) ^ γ) * Real.sqrt ((2 : ℝ) ^ k)) / Real.sqrt (Lk k) := by
              rw [hsq_eq]; ring
          _ = 2 * (Real.sqrt ((2 : ℝ) ^ γ * (2 : ℝ) ^ k) * Real.sqrt (Lk k)) := by
              rw [Real.sqrt_mul h2g_pos.le]; field_simp
      have h3 : 2 * Real.sqrt ((2 : ℝ) ^ γ * (2 : ℝ) ^ k * Lk k) ≤
          2 ^ ((γ + 3) / 2) * subgaussianStitchedBoundary α V := by
        have h_prod_le : (2 : ℝ) ^ γ * (2 : ℝ) ^ k * Lk k ≤
            (2 : ℝ) ^ (γ + 1) * (max V 1 * Lk k) := by
          calc (2 : ℝ) ^ γ * (2 : ℝ) ^ k * Lk k ≤ (2 : ℝ) ^ γ * (2 * max V 1) * Lk k :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (two_pow_dyadicScaleIndex_le V) h2g_pos.le) (hLk_pos k).le
            _ = ((2 : ℝ) ^ γ * (2 : ℝ) ^ (1 : ℝ)) * (max V 1 * Lk k) := by
                rw [Real.rpow_one]; ring
            _ = (2 : ℝ) ^ (γ + 1) * (max V 1 * Lk k) := by rw [← Real.rpow_add zero_lt_two]
        have h_sqrt_le : Real.sqrt ((2 : ℝ) ^ γ * (2 : ℝ) ^ k * Lk k) ≤
            (2 : ℝ) ^ ((γ + 1) / 2) * Real.sqrt (max V 1 * Lk k) := by
          refine (Real.sqrt_le_sqrt h_prod_le).trans_eq ?_
          rw [Real.sqrt_mul (Real.rpow_nonneg zero_le_two _), Real.sqrt_eq_rpow,
            ← Real.rpow_mul zero_le_two]; ring_nf
        have hexp : (2 : ℝ) * (2 : ℝ) ^ ((γ + 1) / 2) = (2 : ℝ) ^ ((γ + 3) / 2) := by
          conv_lhs => arg 1; rw [← Real.rpow_one 2]
          rw [← Real.rpow_add zero_lt_two]; congr 1; ring
        exact (mul_le_mul_of_nonneg_left h_sqrt_le zero_le_two).trans_eq
          (by rw [← mul_assoc, hexp]; rfl)
      exact h1.trans (h2.trans_le h3)
    have hmul_num := (div_lt_iff₀ (hlamk_pos k)).mp (hbound_le.trans_lt hgt); linarith
  exact measureReal_ge_one_sub_of_peeling hGood_meas Bad hα.1.le αk hBad_le hsub
    (tsum_ofReal_alpha_div_succ_mul_le hα.1.le)

end DyadicStitching

/-! ### Conditional independence and product conditional expectation factorization -/

section ConditionalFactorization

private lemma ae_condExpKernel_eq_of_measurable
    {Ω : Type*} {m' : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (hm' : m' ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P]
    {δ : Type*} [MeasurableSpace δ] [MeasurableEq δ] {Z : Ω → δ} (hZ : Measurable[m'] Z) :
    ∀ᵐ a ∂(P.trim hm'), ∀ᵐ ω ∂(condExpKernel P m' a), Z ω = Z a := by
  let D : Set (Ω × Ω) := {p | Z p.2 ≠ Z p.1}
  have hD_meas : MeasurableSet[m'.prod mΩ] D :=
    (((hZ.mono hm' le_rfl).comp measurable_snd).prodMk (hZ.comp measurable_fst))
      (measurableSet_diagonal (α := δ)).compl
  have hdiag_meas : @Measurable Ω (Ω × Ω) mΩ (m'.prod mΩ) Function.diag :=
    (measurable_id.mono le_rfl hm').prodMk measurable_id
  have hcomp_zero : ((P.trim hm') ⊗ₘ condExpKernel P m') D = 0 := by
    rw [compProd_trim_condExpKernel hm', Measure.map_apply hdiag_meas hD_meas]
    have hemp : Function.diag ⁻¹' D = ∅ := by ext ω; simp [D]
    rw [hemp, measure_empty]
  filter_upwards [Measure.ae_ae_of_ae_compProd (ae_iff.mpr (by simpa [D] using hcomp_zero))]
    with a ha
  filter_upwards [ha] with ω hω; simpa [D] using hω

private lemma condExpKernel_inter_pair_eq_prod
    {Ω ι : Type*} [DecidableEq ι] {m' : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (hm' : m' ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {δ : Type*} [MeasurableSpace δ]
    {X : ∀ i, Ω → β i} (hX : iCondIndepFun m' hm' X P) (hX_meas : ∀ i, Measurable (X i))
    (Z : Ω → δ) (S T : Finset ι) (hTS : T ⊆ S) (E : ∀ i, Set (β i × δ))
    (hET : ∀ i ∈ T, MeasurableSet (E i))
    (hER : ∀ i ∈ S \ T, ∃ B D, MeasurableSet B ∧ MeasurableSet D ∧ E i = B ×ˢ D) :
    ∀ᵐ a ∂(P.trim hm'), condExpKernel P m' a (⋂ i ∈ S, {ω | (X i ω, Z a) ∈ E i}) =
        ∏ i ∈ S, condExpKernel P m' a {ω | (X i ω, Z a) ∈ E i} := by
  have hX' : Kernel.iIndepFun X (condExpKernel P m') (P.trim hm') := hX
  rw [Kernel.iIndepFun_iff_measure_inter_preimage_eq_mul] at hX'
  induction T using Finset.induction_on generalizing E with
  | empty =>
    simp only [Finset.sdiff_empty] at hER
    let B : ∀ i, Set (β i) := fun i ↦ if hi : i ∈ S then (hER i hi).choose else Set.univ
    let D : ∀ i, Set δ := fun i ↦
      if hi : i ∈ S then (hER i hi).choose_spec.choose else Set.univ
    have hB : ∀ i ∈ S, MeasurableSet (B i) := fun i hi ↦ by
      simp only [B, dite_eq_left hi]; exact (hER i hi).choose_spec.choose_spec.1
    have hBD : ∀ i ∈ S, E i = B i ×ˢ D i := fun i hi ↦ by
      simp only [B, D, dite_eq_left hi]; exact (hER i hi).choose_spec.choose_spec.2.2
    filter_upwards [hX' S hB] with a ha
    by_cases hZa : ∀ i ∈ S, Z a ∈ D i
    · have hset : ∀ i ∈ S, {ω | (X i ω, Z a) ∈ E i} = X i ⁻¹' B i := fun i hi ↦ by
        ext ω; simp [hBD i hi, hZa i hi]
      rw [Set.iInter₂_congr hset, ha]; exact Finset.prod_congr rfl fun i hi ↦ by rw [hset i hi]
    · push Not at hZa; obtain ⟨i₀, hi₀S, hi₀D⟩ := hZa
      have hemp : {ω | (X i₀ ω, Z a) ∈ E i₀} = ∅ := by ext ω; simp [hBD i₀ hi₀S, hi₀D]
      have hinter : (⋂ i ∈ S, {ω | (X i ω, Z a) ∈ E i}) = ∅ :=
        Set.eq_empty_of_subset_empty (Set.biInter_subset_of_mem hi₀S |>.trans hemp.subset)
      rw [hinter, measure_empty, Finset.prod_eq_zero hi₀S (by rw [hemp, measure_empty])]
  | @insert i₀ T hi₀T ih =>
    have hi₀S : i₀ ∈ S := hTS (Finset.mem_insert_self i₀ T)
    have hTS' : T ⊆ S := (Finset.insert_subset_iff.mp hTS).2
    let Pind : Set (β i₀ × δ) → Prop := fun U ↦ ∀ᵐ a ∂(P.trim hm'),
        condExpKernel P m' a (⋂ i ∈ S, {ω | (X i ω, Z a) ∈ Function.update E i₀ U i}) =
          ∏ i ∈ S, condExpKernel P m' a {ω | (X i ω, Z a) ∈ Function.update E i₀ U i}
    have hrect_case : ∀ B D, MeasurableSet B → MeasurableSet D → Pind (B ×ˢ D) := by
      intro B D hB hD; refine ih hTS' (Function.update E i₀ (B ×ˢ D)) ?_ ?_
      · intro i hi
        rw [Function.update_of_ne (by rintro rfl; exact hi₀T hi)]
        exact hET i (Finset.mem_insert_of_mem hi)
      · intro i hi; rw [Finset.mem_sdiff] at hi
        by_cases h : i = i₀
        · subst h; exact ⟨B, D, hB, hD, Function.update_self _ _ _⟩
        · rw [Function.update_of_ne h]
          exact hER i (Finset.mem_sdiff.mpr ⟨hi.1, fun hmem ↦
            (Finset.mem_insert.mp hmem).elim h hi.2⟩)
    have hUniv : Pind Set.univ := by
      simpa only [Set.univ_prod_univ] using
        hrect_case Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
    let K : Ω → Set Ω := fun a ↦ ⋂ i ∈ S.erase i₀, {ω | (X i ω, Z a) ∈ E i}
    let R : Ω → ENNReal := fun a ↦
      ∏ i ∈ S.erase i₀, condExpKernel P m' a {ω | (X i ω, Z a) ∈ E i}
    have hK_split : ∀ (V : Set (β i₀ × δ)) (a : Ω),
        (⋂ i ∈ S, {ω | (X i ω, Z a) ∈ Function.update E i₀ V i}) =
          {ω | (X i₀ ω, Z a) ∈ V} ∩ K a := by
      intro V a; ext ω
      simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq, K, Finset.mem_erase]
      constructor
      · intro h; refine ⟨by simpa using h i₀ hi₀S, fun i hi ↦ ?_⟩
        have hi' := h i hi.2; rwa [Function.update_of_ne hi.1] at hi'
      · rintro ⟨h0, hK⟩ i hi; by_cases h : i = i₀
        · subst h; simpa using h0
        · rw [Function.update_of_ne h]; exact hK i ⟨h, hi⟩
    have hR_split : ∀ (V : Set (β i₀ × δ)) (a : Ω),
        (∏ i ∈ S, condExpKernel P m' a {ω | (X i ω, Z a) ∈ Function.update E i₀ V i}) =
          condExpKernel P m' a {ω | (X i₀ ω, Z a) ∈ V} * R a := by
      intro V a; rw [← Finset.insert_erase hi₀S, Finset.prod_insert (Finset.notMem_erase i₀ S)]
      simp only [Function.update_self, R]; exact congrArg _ (Finset.prod_congr rfl fun i hi ↦
        by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
    have hK_meas : ∀ a, MeasurableSet (K a) := fun a ↦
      MeasurableSet.biInter (Finset.countable_toSet _) fun i hi ↦ by
        have hiS : i ∈ S := Finset.erase_subset i₀ S hi
        have hEi : MeasurableSet (E i) := by
          by_cases h : i ∈ T
          · exact hET i (Finset.mem_insert_of_mem h)
          · rcases hER i (Finset.mem_sdiff.mpr ⟨hiS, fun hmem ↦
                (Finset.mem_insert.mp hmem).elim (Finset.ne_of_mem_erase hi) h⟩) with
              ⟨B, D, hB, hD, hEq⟩; exact hEq ▸ hB.prod hD
        exact (hX_meas i) (measurable_prodMk_right hEi)
    have hPind_meas : ∀ U, MeasurableSet U → Pind U := by
      intro U hU; rw [← generateFrom_prod] at hU
      induction U, hU using MeasurableSpace.induction_on_inter rfl isPiSystem_prod with
      | empty =>
        refine Filter.Eventually.of_forall fun a ↦ ?_
        have hemp : {ω | (X i₀ ω, Z a) ∈ Function.update E i₀ ∅ i₀} = ∅ := by simp
        have hinter : (⋂ i ∈ S, {ω | (X i ω, Z a) ∈ Function.update E i₀ ∅ i}) = ∅ :=
          Set.eq_empty_of_subset_empty (Set.biInter_subset_of_mem hi₀S |>.trans hemp.subset)
        rw [hinter, measure_empty, Finset.prod_eq_zero hi₀S (by rw [hemp, measure_empty])]
      | basic u hu => rcases hu with ⟨B, hB, D, hD, rfl⟩; exact hrect_case B D hB hD
      | compl U hU ihU =>
        rw [generateFrom_prod] at hU
        filter_upwards [hX.ae_isProbabilityMeasure, hUniv, ihU] with a _ haU haV
        have huniv_set : {ω | (X i₀ ω, Z a) ∈ (Set.univ : Set (β i₀ × δ))} = Set.univ := by
          ext ω; simp
        rw [hK_split Set.univ a, huniv_set, Set.univ_inter,
          hR_split Set.univ a, huniv_set, measure_univ, one_mul] at haU
        rw [hK_split U a, hR_split U a] at haV; rw [hK_split Uᶜ a, hR_split Uᶜ a]
        have hset_diff : {ω | (X i₀ ω, Z a) ∈ Uᶜ} ∩ K a =
            K a \ ({ω | (X i₀ ω, Z a) ∈ U} ∩ K a) := by ext ω; simp [and_comm]
        have hU_meas : MeasurableSet {ω | (X i₀ ω, Z a) ∈ U} :=
          (hX_meas i₀) (measurable_prodMk_right hU)
        have hUK_null : NullMeasurableSet ({ω | (X i₀ ω, Z a) ∈ U} ∩ K a)
            (condExpKernel P m' a) := (hU_meas.inter (hK_meas a)).nullMeasurableSet
        rw [hset_diff, measure_sdiff Set.inter_subset_right hUK_null (measure_ne_top _ _),
          haU, haV]
        have hcompl_prob : condExpKernel P m' a {ω | (X i₀ ω, Z a) ∈ Uᶜ} =
            1 - condExpKernel P m' a {ω | (X i₀ ω, Z a) ∈ U} := by
          have hce : {ω | (X i₀ ω, Z a) ∈ Uᶜ} = {ω | (X i₀ ω, Z a) ∈ U}ᶜ := rfl
          rw [hce, prob_compl_eq_one_sub hU_meas]
        have hR_ne : R a ≠ ⊤ := haU ▸ measure_ne_top (condExpKernel P m' a) (K a)
        rw [hcompl_prob, ENNReal.sub_mul (fun _ _ ↦ hR_ne), one_mul]
      | iUnion f hdisj hf ihf =>
        filter_upwards [ae_all_iff.mpr ihf] with a ha
        have hf' : ∀ n, MeasurableSet (f n) := fun n ↦ by rw [← generateFrom_prod]; exact hf n
        have hf_meas : ∀ n, MeasurableSet {ω | (X i₀ ω, Z a) ∈ f n} :=
          fun n ↦ (hX_meas i₀) (measurable_prodMk_right (hf' n))
        have hdisj1 : Pairwise fun m n ↦
            Disjoint {ω | (X i₀ ω, Z a) ∈ f m} {ω | (X i₀ ω, Z a) ∈ f n} :=
          fun _ _ hmn ↦ (hdisj hmn).preimage _
        have hdisj2 : Pairwise fun m n ↦
            Disjoint ({ω | (X i₀ ω, Z a) ∈ f m} ∩ K a) ({ω | (X i₀ ω, Z a) ∈ f n} ∩ K a) :=
          fun _ _ hmn ↦ (hdisj1 hmn).mono Set.inter_subset_left Set.inter_subset_left
        have hunion1 : {ω | (X i₀ ω, Z a) ∈ ⋃ n, f n} = ⋃ n, {ω | (X i₀ ω, Z a) ∈ f n} := by
          ext ω; simp
        have hunion2 : {ω | (X i₀ ω, Z a) ∈ ⋃ n, f n} ∩ K a =
            ⋃ n, ({ω | (X i₀ ω, Z a) ∈ f n} ∩ K a) := by ext ω; simp
        rw [hK_split (⋃ n, f n) a, hR_split (⋃ n, f n) a, hunion2, hunion1,
          measure_iUnion hdisj2 (fun n ↦ (hf_meas n).inter (hK_meas a)),
          measure_iUnion hdisj1 hf_meas, ← ENNReal.tsum_mul_right]
        refine tsum_congr fun n ↦ ?_
        have han := ha n; rwa [hK_split (f n) a, hR_split (f n) a] at han
    simpa only [Pind, Function.update_eq_self] using
      hPind_meas (E i₀) (hET i₀ (Finset.mem_insert_self i₀ T))

/-- Composing a conditionally independent family `X` given `m'` with an `m'`-measurable random
variable `Z` in the second argument via measurable maps `g i` preserves conditional independence
given `m'`. -/
theorem iCondIndepFun_comp_measurable_fst
    {Ω ι : Type*} {m' : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (hm' : m' ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P]
    {β γ : ι → Type*} [∀ i, MeasurableSpace (β i)] [∀ i, MeasurableSpace (γ i)]
    {δ : Type*} [MeasurableSpace δ] [MeasurableEq δ]
    {X : ∀ i, Ω → β i} (hX : iCondIndepFun m' hm' X P) (hX_meas : ∀ i, Measurable (X i))
    {Z : Ω → δ} (hZ : Measurable[m'] Z) {g : ∀ i, β i × δ → γ i} (hg : ∀ i, Measurable (g i)) :
    iCondIndepFun m' hm' (fun i ω ↦ g i (X i ω, Z ω)) P := by
  classical
  suffices hpair : iCondIndepFun m' hm' (fun i ω ↦ (X i ω, Z ω)) P from
    Kernel.iIndepFun.comp hpair g hg
  change Kernel.iIndepFun (fun i ω ↦ (X i ω, Z ω)) (condExpKernel P m') (P.trim hm')
  rw [Kernel.iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
  have hmain := condExpKernel_inter_pair_eq_prod hm' hX hX_meas Z S S Finset.Subset.rfl sets
    (fun i hi ↦ hsets i hi) (fun i hi ↦ by simp at hi)
  filter_upwards [ae_condExpKernel_eq_of_measurable hm' hZ, hmain] with a haZ haM
  have h_ae_set : ∀ i ∈ S,
      {ω | (X i ω, Z a) ∈ sets i} =ᵐ[condExpKernel P m' a]
        (fun ω ↦ (X i ω, Z ω)) ⁻¹' sets i := fun i _ ↦ by
    filter_upwards [haZ] with ω hω
    simp [hω]
  have hinter_ae : (⋂ i ∈ S, (fun ω ↦ (X i ω, Z ω)) ⁻¹' sets i) =ᵐ[condExpKernel P m' a]
      ⋂ i ∈ S, {ω | (X i ω, Z a) ∈ sets i} := by
    filter_upwards [haZ] with ω hω
    simp [hω]
  rw [measure_congr hinter_ae, haM]
  exact Finset.prod_congr rfl fun i hi ↦ measure_congr (h_ae_set i hi)

/-- Conditional expectation of a finite product of conditionally independent real random variables
equals the product of their conditional expectations `P`-almost everywhere. -/
theorem condExp_prod_eq_prod_condExp_of_iCondIndepFun
    {Ω ι : Type*} [Fintype ι] {m' : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (hm' : m' ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P]
    {X : ι → Ω → ℝ} (hX_ind : iCondIndepFun m' hm' X P)
    (hX_meas : ∀ i, StronglyMeasurable (X i)) (hX_int : ∀ i, Integrable (X i) P)
    (hprod_int : Integrable (∏ i, X i) P) : P[∏ i, X i | m'] =ᵐ[P] ∏ i, P[X i | m'] := by
  classical
  let 𝒞 : Set (Set ℝ) := ⋃ q : ℚ, {Set.Iic (q : ℝ)}
  have h𝒞_pi : IsPiSystem 𝒞 := Real.isPiSystem_Iic_rat
  have h𝒞_gen : borel ℝ = MeasurableSpace.generateFrom 𝒞 := Real.borel_eq_generateFrom_Iic_rat
  have h𝒞_count : 𝒞.Countable := Set.countable_iUnion fun _ ↦ Set.countable_singleton _
  have h𝒞_meas : ∀ s ∈ 𝒞, MeasurableSet s := fun s hs ↦ by
    rcases Set.mem_iUnion.mp hs with ⟨q, rfl⟩; exact measurableSet_Iic
  have : Countable 𝒞 := h𝒞_count.to_subtype
  have hX' : Kernel.iIndepFun X (condExpKernel P m') (P.trim hm') := hX_ind
  rw [Kernel.iIndepFun_iff_measure_inter_preimage_eq_mul] at hX'
  have hcount_all : ∀ᵐ a ∂(P.trim hm'), ∀ (S : Finset ι) (f : S → 𝒞), condExpKernel P m' a
          (⋂ i ∈ S, X i ⁻¹' (if hi : i ∈ S then (f ⟨i, hi⟩ : Set ℝ) else Set.univ)) =
          ∏ i ∈ S, condExpKernel P m' a
            (X i ⁻¹' (if hi : i ∈ S then (f ⟨i, hi⟩ : Set ℝ) else Set.univ)) := by
    rw [ae_all_iff]; intro S; rw [ae_all_iff]; intro f
    refine hX' S fun i hi ↦ ?_; simp only [dite_eq_left hi]; exact h𝒞_meas _ (f ⟨i, hi⟩).2
  have hae_indep : ∀ᵐ a ∂P, iIndepFun X (condExpKernel P m' a) := by
    refine ae_of_ae_trim hm' ?_
    filter_upwards [hX_ind.ae_isProbabilityMeasure, hcount_all] with a _ ha
    let π : ι → Set (Set Ω) := fun i ↦ {X i ⁻¹' s | s ∈ 𝒞}
    have hπ_pi : ∀ i, IsPiSystem (π i) := fun i ↦ h𝒞_pi.comap (X i)
    have hπ_gen : ∀ i, MeasurableSpace.comap (X i) Real.measurableSpace =
        MeasurableSpace.generateFrom (π i) := fun i ↦ by
      rw [BorelSpace.measurable_eq (α := ℝ), h𝒞_gen, MeasurableSpace.comap_generateFrom]; rfl
    have hπ_indep : iIndepSets π (condExpKernel P m' a) := by
      dsimp [iIndepSets, Kernel.iIndepSets]; intro S sets hsets
      rw [ae_dirac_iff MeasurableSet.of_discrete]
      let f : S → 𝒞 := fun i ↦ ⟨(hsets i.1 i.2).choose, (hsets i.1 i.2).choose_spec.1⟩
      have hf_eq : ∀ i ∈ S, sets i =
          X i ⁻¹' (if hi : i ∈ S then (f ⟨i, hi⟩ : Set ℝ) else Set.univ) := fun i hi ↦ by
        simp only [dite_eq_left hi, f]; exact (hsets i hi).choose_spec.2.symm
      rw [Set.iInter₂_congr hf_eq, ha S f]
      exact Finset.prod_congr rfl fun i hi ↦ by rw [hf_eq i hi]
    exact iIndepSets.iIndep (fun i ↦ (hX_meas i).measurable.comap_le) π hπ_pi hπ_gen hπ_indep
  have hce_prod := condExp_ae_eq_integral_condExpKernel hm' hprod_int
  have hce_coord : ∀ᵐ a ∂P, ∀ i, P[X i | m'] a = ∫ ω, X i ω ∂(condExpKernel P m' a) :=
    ae_all_iff.mpr fun i ↦ condExp_ae_eq_integral_condExpKernel hm' (hX_int i)
  filter_upwards [hae_indep, hce_prod, hce_coord] with a ha_indep ha_prod ha_coord
  rw [ha_prod, Finset.prod_apply]
  have ha_prod_eval : (∏ i, X i) = fun ω ↦ ∏ i, X i ω := by
    ext ω; exact Finset.prod_apply ω Finset.univ X
  rw [ha_prod_eval, ha_indep.integral_fun_prod_eq_prod_integral
    (fun i ↦ (hX_meas i).aestronglyMeasurable)]
  exact Finset.prod_congr rfl fun i _ ↦ (ha_coord i).symm

end ConditionalFactorization

/-! ### Nontrivial witnesses and sharpness counterexamples on `Bool` -/

section Witnesses

private noncomputable def boolStepFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq n := if n = 0 then ⊥ else ⊤
  mono' _ _ hmn := by dsimp only; split_ifs <;> simp_all
  le' _ := le_top

private noncomputable def boolFairMeasure : Measure Bool :=
  (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false

private lemma isProbabilityMeasure_boolFairMeasure : IsProbabilityMeasure boolFairMeasure :=
  ⟨by simp [boolFairMeasure, ENNReal.inv_two_add_inv_two]⟩

private lemma boolFairMeasure_real_singleton (b : Bool) : boolFairMeasure.real {b} = 1 / 2 := by
  cases b <;> simp [boolFairMeasure, measureReal_def, ENNReal.toReal_inv]

private lemma stronglyMeasurable_boolStepFiltration (f : ℕ → Bool → ℝ) :
    ∀ t ≥ 1, StronglyMeasurable[boolStepFiltration t] (f t) := fun t ht ↦ by
  have hseq : boolStepFiltration t = ⊤ := by simp [boolStepFiltration, show t ≠ 0 by omega]
  rw [hseq]; exact (show Measurable[⊤] (f t) from fun _ _ ↦ trivial).stronglyMeasurable

private lemma condExp_boolStepFiltration (f : ℕ → Bool → ℝ) (t : ℕ) (ht : 1 ≤ t) :
    boolFairMeasure[f t | boolStepFiltration (t - 1)] =ᵐ[boolFairMeasure]
      fun b ↦ if t = 1 then (1 / 2) * f 1 true + (1 / 2) * f 1 false else f t b := by
  have : IsProbabilityMeasure boolFairMeasure := isProbabilityMeasure_boolFairMeasure
  rcases eq_or_lt_of_le ht with rfl | ht2
  · simp only [Nat.sub_self, boolStepFiltration, ↓reduceIte]
    rw [condExp_bot (f 1)]; refine Filter.Eventually.of_forall fun _ ↦ ?_
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool,
      boolFairMeasure_real_singleton, boolFairMeasure_real_singleton]; simp [smul_eq_mul]
  · have hne : t - 1 ≠ 0 := by omega
    have hseq : boolStepFiltration (t - 1) = ⊤ := by simp [boolStepFiltration, hne]
    rw [hseq, condExp_of_stronglyMeasurable le_rfl
      (show Measurable[⊤] (f t) from fun _ _ ↦ trivial).stronglyMeasurable Integrable.of_finite]
    exact Filter.Eventually.of_forall fun b ↦ by simp [show t ≠ 1 by omega]

/-- **Nontrivial Rademacher witness on `Bool`**: under the fair Bernoulli measure on `Bool`, a
non-constant centered Rademacher martingale difference stream `(X t)` with predictable variance
proxy `(v t)` jointly satisfies all hypotheses and conclusions of both `condExp_exp_eb_le` (with
range `b = 1`) and `measureReal_forall_Icc_sum_le_stitchedSubgaussianBound` (with `γ = -1`). -/
theorem exists_nontrivial_eb_and_stitchedSubgaussian_witness :
    Nontrivial Bool ∧
      ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
        (P : Measure Bool) (X v : ℕ → Bool → ℝ),
        IsProbabilityMeasure P ∧ X 1 true ≠ X 1 false ∧
        (∀ t ≥ 1, StronglyMeasurable[ℱ t] (X t)) ∧
        (∀ t ≥ 1, StronglyMeasurable[ℱ (t - 1)] (v t)) ∧
        (∀ t ≥ 1, Integrable (X t) P) ∧
        (∀ t ≥ 1, P[X t | ℱ (t - 1)] =ᵐ[P] 0) ∧
        (∀ᵐ ω ∂P, |X 1 ω| ≤ 1) ∧
        (∀ lam ∈ Set.Ico (0 : ℝ) 1,
          P[fun ω ↦ Real.exp (lam * (X 1 ω - P[X 1 | ℱ 0] ω) -
            lam ^ 2 * (X 1 ω) ^ 2 / (2 * (1 - lam))) | ℱ 0] ≤ᵐ[P] 1) ∧
        (∀ (lam : ℝ), 0 < lam → ∀ t ≥ 1,
          Integrable (fun ω ↦ Real.exp (lam * X t ω - (2 : ℝ) ^ (-1 : ℝ) * lam ^ 2 * v t ω)) P ∧
            P[fun ω ↦ Real.exp (lam * X t ω -
              (2 : ℝ) ^ (-1 : ℝ) * lam ^ 2 * v t ω) | ℱ (t - 1)] ≤ᵐ[P] 1) ∧
        (∀ α ∈ Set.Ioo (0 : ℝ) 1,
          1 - α ≤ P.real {ω | ∀ t ≥ 1, ∑ s ∈ Finset.Icc 1 t, X s ω ≤
            2 * subgaussianStitchedBoundary α (∑ s ∈ Finset.Icc 1 t, v s ω)}) := by
  have hP : IsProbabilityMeasure boolFairMeasure := isProbabilityMeasure_boolFairMeasure
  let X : ℕ → Bool → ℝ := fun t b ↦ if t = 1 then (if b then 1 else -1) else 0
  let v : ℕ → Bool → ℝ := fun t _ ↦ if t = 1 then 1 else 0
  have hX_meas := stronglyMeasurable_boolStepFiltration X
  have hv_meas : ∀ t ≥ 1, StronglyMeasurable[boolStepFiltration (t - 1)] (v t) := fun _ _ ↦
    stronglyMeasurable_const
  have hX_int : ∀ t ≥ 1, Integrable (X t) boolFairMeasure := fun _ _ ↦ Integrable.of_finite
  have hX_cond : ∀ t ≥ 1,
      boolFairMeasure[X t | boolStepFiltration (t - 1)] =ᵐ[boolFairMeasure] 0 := fun t ht ↦ by
    filter_upwards [condExp_boolStepFiltration X t ht] with b hb
    rw [hb]; split_ifs with ht1 <;> simp [X, ht1]
  have hX1_bdd : ∀ᵐ ω ∂boolFairMeasure, |X 1 ω| ≤ 1 :=
    Filter.Eventually.of_forall fun b ↦ by cases b <;> simp [X]
  have heb : ∀ lam ∈ Set.Ico (0 : ℝ) 1,
      boolFairMeasure[fun ω ↦ Real.exp (lam * (X 1 ω - boolFairMeasure[X 1 |
        boolStepFiltration 0] ω) - lam ^ 2 * (X 1 ω) ^ 2 / (2 * (1 - lam))) |
        boolStepFiltration 0] ≤ᵐ[boolFairMeasure] 1 := fun lam hlam ↦ by
    have hlam' : lam ∈ Set.Ico (0 : ℝ) (1 / 1) := by simpa using hlam
    have h := (condExp_exp_eb_le (boolStepFiltration.le 0)
      ((hX_meas 1 le_rfl).mono (boolStepFiltration.le 1)) (hX_int 1 le_rfl) zero_lt_one
      hX1_bdd hlam').2
    simpa [mul_one] using h
  have hmgf : ∀ (lam : ℝ), 0 < lam → ∀ t ≥ 1,
      Integrable (fun ω ↦ Real.exp (lam * X t ω -
        (2 : ℝ) ^ (-1 : ℝ) * lam ^ 2 * v t ω)) boolFairMeasure ∧
      boolFairMeasure[fun ω ↦ Real.exp (lam * X t ω -
        (2 : ℝ) ^ (-1 : ℝ) * lam ^ 2 * v t ω) |
        boolStepFiltration (t - 1)] ≤ᵐ[boolFairMeasure] 1 := by
    intro lam _ t ht; refine ⟨Integrable.of_finite, ?_⟩
    filter_upwards [condExp_boolStepFiltration
      (fun s ω ↦ Real.exp (lam * X s ω - (2 : ℝ) ^ (-1 : ℝ) * lam ^ 2 * v s ω)) t ht] with b hb
    rw [hb]; dsimp only [Pi.one_apply]
    have h2inv : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by norm_num
    split_ifs with ht1
    · simp only [X, v, Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg, h2inv]
      have hcosh : (Real.exp lam + Real.exp (-lam)) / 2 ≤ Real.exp (lam ^ 2 / 2) := by
        simpa [Real.cosh_eq] using Real.cosh_le_exp_half_sq lam
      have hfactor : (1 / 2) * Real.exp (lam - 1 / 2 * lam ^ 2) +
          (1 / 2) * Real.exp (-lam - 1 / 2 * lam ^ 2) =
          Real.exp (-(lam ^ 2 / 2)) * ((Real.exp lam + Real.exp (-lam)) / 2) := by
        rw [show lam - 1 / 2 * lam ^ 2 = -(lam ^ 2 / 2) + lam by ring,
          show -lam - 1 / 2 * lam ^ 2 = -(lam ^ 2 / 2) + -lam by ring,
          Real.exp_add, Real.exp_add]
        ring
      rw [hfactor]
      calc Real.exp (-(lam ^ 2 / 2)) * ((Real.exp lam + Real.exp (-lam)) / 2)
          ≤ Real.exp (-(lam ^ 2 / 2)) * Real.exp (lam ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hcosh (Real.exp_nonneg _)
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    · simp [X, v, ht1]
  refine ⟨inferInstance, boolStepFiltration, boolFairMeasure, X, v, hP, by norm_num [X], hX_meas,
    hv_meas, hX_int, hX_cond, hX1_bdd, heb, hmgf, fun α hα ↦ ?_⟩
  have hst := measureReal_forall_Icc_sum_le_stitchedSubgaussianBound le_rfl hX_meas hv_meas hmgf hα
  have hexp_eq : (2 : ℝ) ^ (((-1 : ℝ) + 3) / 2) = 2 := by norm_num
  rwa [hexp_eq] at hst

/-- **Sharpness counterexample for range boundedness in `condExp_exp_eb_le`**: on `Bool` under the
fair Bernoulli measure, omitting the almost-sure bound `|X| ≤ b` while retaining strong
measurability, integrability, `b = 1 > 0`, and `lam = 1 / 2 ∈ [0, 1 / b)` violates the conditional
empirical Bernstein supermartingale inequality. -/
theorem exists_nontrivial_condExp_exp_eb_counterexample :
    Nontrivial Bool ∧
      ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
        (P : Measure Bool) (X : Bool → ℝ) (b lam : ℝ),
        IsProbabilityMeasure P ∧ StronglyMeasurable X ∧ Integrable X P ∧
        0 < b ∧ lam ∈ Set.Ico (0 : ℝ) (1 / b) ∧
        ¬ (P[fun ω ↦ Real.exp (lam * (X ω - P[X | ℱ 0] ω) -
          lam ^ 2 * X ω ^ 2 / (2 * (1 - lam * b))) | ℱ 0] ≤ᵐ[P] 1) := by
  have hP : IsProbabilityMeasure boolFairMeasure := isProbabilityMeasure_boolFairMeasure
  let X : Bool → ℝ := fun ω ↦ if ω then 0 else -100
  have hX_meas : StronglyMeasurable X :=
    (show Measurable X from fun _ _ ↦ trivial).stronglyMeasurable
  refine ⟨inferInstance, boolStepFiltration, boolFairMeasure, X, 1, 1 / 2, hP, hX_meas,
    Integrable.of_finite, zero_lt_one, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro hle
  have h0 : boolStepFiltration 0 = ⊥ := rfl
  rw [h0] at hle
  have hceX : boolFairMeasure[X | ⊥] = fun _ ↦ (-50 : ℝ) := by
    rw [condExp_bot X]; ext _
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool,
      boolFairMeasure_real_singleton, boolFairMeasure_real_singleton]
    simp [X, smul_eq_mul]; norm_num
  let F : Bool → ℝ := fun ω ↦
    Real.exp ((1 / 2 : ℝ) * (X ω - boolFairMeasure[X | ⊥] ω) -
      (1 / 2 : ℝ) ^ 2 * X ω ^ 2 / (2 * (1 - (1 / 2 : ℝ) * 1)))
  have hceF : boolFairMeasure[F | ⊥] = fun _ ↦ (1 / 2) * F true + (1 / 2) * F false := by
    rw [condExp_bot F]; ext _
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool,
      boolFairMeasure_real_singleton, boolFairMeasure_real_singleton]
    simp [smul_eq_mul]
  have hF_true : 26 ≤ F true := by
    have hexp_eq : F true = Real.exp 25 := by simp only [F, X, hceX, ↓reduceIte]; norm_num
    rw [hexp_eq]; linarith [Real.add_one_le_exp 25]
  have hF_false : 0 ≤ F false := Real.exp_nonneg _
  have hbot : ∀ᵐ ω ∂boolFairMeasure, False := by
    filter_upwards [hle] with ω hω
    change boolFairMeasure[F | ⊥] ω ≤ 1 at hω
    rw [hceF] at hω; linarith
  have hempty : boolFairMeasure Set.univ = 0 := by
    simpa [ae_iff] using hbot
  have huniv : boolFairMeasure Set.univ = 1 := measure_univ
  rw [huniv] at hempty
  exact one_ne_zero hempty

end Witnesses

end ProbabilityTheory
