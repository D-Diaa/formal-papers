module

public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Chebyshev Integral Correlation and Monotone Cosine-Skewness Inequalities

This module develops two general-purpose one-dimensional and measure-theoretic integral
inequalities:

1. **Chebyshev's finite-measure correlation identity and inequality** (`PaperLib.MeasureTheory`):
   for any finite measure `μ` and integrable functions `p, q : α → ℝ` with integrable product
   `p * q`,
   `μ.real Set.univ * ∫ x, p x * q x ∂μ - (∫ x, p x ∂μ) * (∫ x, q x ∂μ)` equals
   `(1 / 2) * ∫ z, (p z.1 - p z.2) * (q z.1 - q z.2) ∂(μ.prod μ)`. This yields Chebyshev's
   integral inequality under pointwise/almost-everywhere comonotonicity, under `MonotoneOn` or
   `AntitoneOn` hypotheses on a full-measure subset `s`, and for interval integrals against a
   nonnegative integrable weight `w`.

2. **Monotone cosine-skewness inequality** (`PaperLib.Real`):
   if `η : ℝ → ℝ` is antitone and nonnegative on `[0, π]` with `∫ θ in (0 : ℝ)..π, η θ = 1`,
   then `cBar := ∫ θ in (0 : ℝ)..π, Real.cos θ * η θ` satisfies `0 ≤ cBar < 1` and
   `0 ≤ ∫ θ in (0 : ℝ)..π, (cBar - Real.cos θ) ^ 3 * η θ`. The proof uses reflection about `π / 2`
   for `0 ≤ cBar` and the symmetric `cBar = 0` case, and the singularity-free `C¹` change of
   variables `Φ θ = Real.arccos (2 * cBar - Real.cos θ)` mapping `[0, Real.arccos cBar]` onto
   `[Real.arccos cBar, Real.arccos (2 * cBar - 1)]` when `0 < cBar < 1`.

3. **Witnesses and sharpness counterexamples** (`PaperLib.Real`):
   exact computations showing equality (`= 0`) for the uniform density `π⁻¹`, strict positivity
   (`> 0`) for the first-half step density `Set.indicator (Icc 0 (π / 2)) (fun _ ↦ 2 / π)`, and
   failure (`< 0`) when antitonicity is dropped on the second-half step density
   `Set.indicator (Icc (π / 2) π) (fun _ ↦ 2 / π)`.

## Main declarations

* `PaperLib.MeasureTheory.integral_mul_sub_integral_mul_integral_eq_half_prod`: finite-measure
  Chebyshev correlation identity.
* `PaperLib.MeasureTheory.integral_mul_integral_le_measureReal_mul_integral_mul_ae`,
  `PaperLib.MeasureTheory.integral_mul_integral_le_measureReal_mul_integral_mul`,
  `PaperLib.MeasureTheory.integral_mul_integral_le_measureReal_mul_integral_mul_of_monotoneOn`,
  `PaperLib.MeasureTheory.integral_mul_integral_le_measureReal_mul_integral_mul_of_antitoneOn`,
  `PaperLib.MeasureTheory.measureReal_mul_integral_mul_le_of_monotoneOn_antitoneOn`:
  finite-measure Chebyshev correlation inequalities.
* `PaperLib.MeasureTheory.intervalIntegral_mul_intervalIntegral_le_of_monotoneOn`,
  `PaperLib.MeasureTheory.intervalIntegral_mul_intervalIntegral_le_of_antitoneOn`: weighted
  interval Chebyshev inequalities.
* `PaperLib.MeasureTheory.intervalIntegral_id_mul_id_strict`,
  `PaperLib.MeasureTheory.not_intervalIntegral_id_mul_neg_le`: strictness and sharpness witnesses
  for Chebyshev's interval inequality.
* `PaperLib.Real.integral_cos_mul_nonneg_of_antitoneOn`,
  `PaperLib.Real.integral_cos_mul_lt_one_of_antitoneOn`: bounds `0 ≤ cBar < 1` on the cosine
  moment of an antitone density on `[0, π]`, with
  `PaperLib.Real.integral_cos_mul_nonneg_of_antitoneOn` requiring only antitonicity on `[0, π]`.
* `PaperLib.Real.integral_sub_cos_cube_nonneg_of_antitoneOn`: monotone cosine-skewness inequality.
* `PaperLib.Real.integral_sub_cos_cube_inv_pi_eq_zero`,
  `PaperLib.Real.antitoneOn_indicator_zero_half_pi`,
  `PaperLib.Real.integral_indicator_zero_half_pi_eq_one`,
  `PaperLib.Real.integral_sub_cos_cube_indicator_zero_half_pi_pos`,
  `PaperLib.Real.not_antitoneOn_indicator_half_pi_pi`,
  `PaperLib.Real.integral_indicator_half_pi_pi_eq_one`,
  `PaperLib.Real.integral_cos_mul_indicator_half_pi_pi_neg`,
  `PaperLib.Real.integral_sub_cos_cube_indicator_half_pi_pi_neg`: equality, strict positivity, and
  antitonicity-sharpness witnesses.
-/

public section

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

section ChebyshevIntegral

open Set
open scoped ENNReal

/-- **Chebyshev's finite-measure correlation identity**: for any finite measure `μ` and integrable
real-valued functions `p, q` whose product `p * q` is integrable, the product-space integral of
`(p x - p y) * (q x - q y)` equals twice `μ.real Set.univ * ∫ p * q - (∫ p) * (∫ q)`. -/
theorem integral_mul_sub_integral_mul_integral_eq_half_prod
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {p q : α → ℝ} (hp : Integrable p μ) (hq : Integrable q μ)
    (hpq : Integrable (fun x ↦ p x * q x) μ) :
    μ.real Set.univ * ∫ x, p x * q x ∂μ - (∫ x, p x ∂μ) * (∫ x, q x ∂μ) =
      (1 / 2 : ℝ) * ∫ z : α × α, (p z.1 - p z.2) * (q z.1 - q z.2) ∂(μ.prod μ) := by
  have h11 : Integrable (fun z : α × α ↦ p z.1 * q z.1) (μ.prod μ) := hpq.comp_fst μ
  have h12 : Integrable (fun z : α × α ↦ p z.1 * q z.2) (μ.prod μ) := hp.mul_prod hq
  have h21 : Integrable (fun z : α × α ↦ p z.2 * q z.1) (μ.prod μ) :=
    (hq.mul_prod hp).congr (.of_forall fun z ↦ mul_comm _ _)
  have h22 : Integrable (fun z : α × α ↦ p z.2 * q z.2) (μ.prod μ) := hpq.comp_snd μ
  have hsub1 : Integrable (fun z : α × α ↦ p z.1 * q z.1 - p z.1 * q z.2) (μ.prod μ) :=
    h11.sub h12
  have hsub2 : Integrable (fun z : α × α ↦ p z.2 * q z.2 - p z.2 * q z.1) (μ.prod μ) :=
    h22.sub h21
  have hexpand : (fun z : α × α ↦ (p z.1 - p z.2) * (q z.1 - q z.2)) =
      fun z : α × α ↦ (p z.1 * q z.1 - p z.1 * q z.2) + (p z.2 * q z.2 - p z.2 * q z.1) := by
    ext z
    ring
  have h21_eq : ∫ z : α × α, p z.2 * q z.1 ∂(μ.prod μ) = (∫ x, p x ∂μ) * (∫ x, q x ∂μ) := by
    calc
      ∫ z : α × α, p z.2 * q z.1 ∂(μ.prod μ)
        = ∫ z : α × α, q z.1 * p z.2 ∂(μ.prod μ) := by
          congr with z
          ring
      _ = (∫ x, q x ∂μ) * (∫ x, p x ∂μ) := integral_prod_mul q p
      _ = (∫ x, p x ∂μ) * (∫ x, q x ∂μ) := mul_comm _ _
  rw [hexpand, integral_add hsub1 hsub2, integral_sub h11 h12,
    integral_sub h22 h21, integral_fun_fst (fun x ↦ p x * q x),
    integral_fun_snd (fun x ↦ p x * q x), integral_prod_mul p q, h21_eq, smul_eq_mul]
  ring

/-- **Chebyshev's integral correlation inequality** (almost-everywhere product form): if `p, q` and
`p * q` are `μ`-integrable on a finite measure space and `(p z.1 - p z.2) * (q z.1 - q z.2) ≥ 0`
for `(μ.prod μ)`-almost every pair `z`, then `(∫ p) * (∫ q) ≤ μ.real Set.univ * ∫ p * q`. -/
theorem integral_mul_integral_le_measureReal_mul_integral_mul_ae
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {p q : α → ℝ} (hp : Integrable p μ) (hq : Integrable q μ)
    (hpq : Integrable (fun x ↦ p x * q x) μ)
    (hmono : ∀ᵐ z ∂(μ.prod μ), 0 ≤ (p z.1 - p z.2) * (q z.1 - q z.2)) :
    (∫ x, p x ∂μ) * (∫ x, q x ∂μ) ≤ μ.real Set.univ * ∫ x, p x * q x ∂μ := by
  have hprod : 0 ≤ ∫ z : α × α, (p z.1 - p z.2) * (q z.1 - q z.2) ∂(μ.prod μ) :=
    integral_nonneg_of_ae hmono
  have hid := integral_mul_sub_integral_mul_integral_eq_half_prod hp hq hpq
  linarith

/-- **Chebyshev's integral correlation inequality**: if `p, q` and `p * q` are `μ`-integrable on a
finite measure space and `(p x - p y) * (q x - q y) ≥ 0` for all `x, y`, then
`(∫ p) * (∫ q) ≤ μ.real Set.univ * ∫ p * q`. -/
theorem integral_mul_integral_le_measureReal_mul_integral_mul
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {p q : α → ℝ} (hp : Integrable p μ) (hq : Integrable q μ)
    (hpq : Integrable (fun x ↦ p x * q x) μ)
    (hmono : ∀ x y, 0 ≤ (p x - p y) * (q x - q y)) :
    (∫ x, p x ∂μ) * (∫ x, q x ∂μ) ≤ μ.real Set.univ * ∫ x, p x * q x ∂μ :=
  integral_mul_integral_le_measureReal_mul_integral_mul_ae hp hq hpq
    (.of_forall fun z ↦ hmono z.1 z.2)

/-- **Chebyshev's integral inequality for monotone functions**: if `p` and `q` are both
`MonotoneOn` on a full-measure subset `s` of a linearly ordered finite measure space, then
`(∫ p) * (∫ q) ≤ μ.real Set.univ * ∫ p * q`. -/
theorem integral_mul_integral_le_measureReal_mul_integral_mul_of_monotoneOn
    {α : Type*} [LinearOrder α] [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {s : Set α} (hs : μ sᶜ = 0) {p q : α → ℝ} (hp : Integrable p μ) (hq : Integrable q μ)
    (hpq : Integrable (fun x ↦ p x * q x) μ) (hp_mono : MonotoneOn p s)
    (hq_mono : MonotoneOn q s) :
    (∫ x, p x ∂μ) * (∫ x, q x ∂μ) ≤ μ.real Set.univ * ∫ x, p x * q x ∂μ := by
  refine integral_mul_integral_le_measureReal_mul_integral_mul_ae hp hq hpq ?_
  have hs_prod : ∀ᵐ z ∂(μ.prod μ), z ∈ s ×ˢ s :=
    mem_ae_iff.mpr (Measure.measure_prod_compl_eq_zero hs hs)
  filter_upwards [hs_prod] with z hz
  rcases hz with ⟨hz1, hz2⟩
  rcases le_total z.1 z.2 with h12 | h21
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hp_mono hz1 hz2 h12))
      (sub_nonpos.mpr (hq_mono hz1 hz2 h12))
  · exact mul_nonneg (sub_nonneg.mpr (hp_mono hz2 hz1 h21))
      (sub_nonneg.mpr (hq_mono hz2 hz1 h21))

/-- **Chebyshev's integral inequality for antitone functions**: if `p` and `q` are both
`AntitoneOn` on a full-measure subset `s` of a linearly ordered finite measure space, then
`(∫ p) * (∫ q) ≤ μ.real Set.univ * ∫ p * q`. -/
theorem integral_mul_integral_le_measureReal_mul_integral_mul_of_antitoneOn
    {α : Type*} [LinearOrder α] [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {s : Set α} (hs : μ sᶜ = 0) {p q : α → ℝ} (hp : Integrable p μ) (hq : Integrable q μ)
    (hpq : Integrable (fun x ↦ p x * q x) μ) (hp_anti : AntitoneOn p s)
    (hq_anti : AntitoneOn q s) :
    (∫ x, p x ∂μ) * (∫ x, q x ∂μ) ≤ μ.real Set.univ * ∫ x, p x * q x ∂μ := by
  have hp_mono : MonotoneOn (-p) s := fun _ hx _ hy hxy ↦ neg_le_neg (hp_anti hx hy hxy)
  have hq_mono : MonotoneOn (-q) s := fun _ hx _ hy hxy ↦ neg_le_neg (hq_anti hx hy hxy)
  have hpq' : Integrable (fun x ↦ (-p) x * (-q) x) μ := by
    simpa only [Pi.neg_apply, neg_mul_neg] using hpq
  have hineq := integral_mul_integral_le_measureReal_mul_integral_mul_of_monotoneOn hs hp.neg
    hq.neg hpq' hp_mono hq_mono
  simpa only [Pi.neg_apply, integral_neg, neg_mul_neg] using hineq

/-- **Chebyshev's reverse integral inequality for opposing monotonicities**: if `p` is `MonotoneOn`
and `q` is `AntitoneOn` on a full-measure subset `s` of a linearly ordered finite measure space,
then `μ.real Set.univ * ∫ p * q ≤ (∫ p) * (∫ q)`. -/
theorem measureReal_mul_integral_mul_le_of_monotoneOn_antitoneOn
    {α : Type*} [LinearOrder α] [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {s : Set α} (hs : μ sᶜ = 0) {p q : α → ℝ} (hp : Integrable p μ) (hq : Integrable q μ)
    (hpq : Integrable (fun x ↦ p x * q x) μ) (hp_mono : MonotoneOn p s)
    (hq_anti : AntitoneOn q s) :
    μ.real Set.univ * ∫ x, p x * q x ∂μ ≤ (∫ x, p x ∂μ) * (∫ x, q x ∂μ) := by
  have hq_mono : MonotoneOn (-q) s := fun _ hx _ hy hxy ↦ neg_le_neg (hq_anti hx hy hxy)
  have hpq' : Integrable (fun x ↦ p x * (-q) x) μ :=
    hpq.neg.congr (.of_forall fun x ↦ by simp)
  have hineq := integral_mul_integral_le_measureReal_mul_integral_mul_of_monotoneOn hs hp hq.neg
    hpq' hp_mono hq_mono
  simp only [Pi.neg_apply, mul_neg, integral_neg] at hineq
  linarith

private lemma memLp_top_restrict_Ioc_of_monotoneOn {a b : ℝ} (hab : a ≤ b) {p : ℝ → ℝ}
    (hp : MonotoneOn p (Icc a b)) :
    MemLp p ∞ (volume.restrict (Ioc a b)) :=
  (hp.memLp_top (isLeast_Icc hab) (isGreatest_Icc hab) measurableSet_Icc).mono_measure
    (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)

/-- **Weighted Chebyshev inequality on a real interval (monotone case)**: for `a ≤ b`, a
nonnegative interval-integrable weight `w` on `[a, b]`, and functions `p, q` that are both
monotone on `[a, b]`,
`(∫ x in a..b, p x * w x) * (∫ x in a..b, q x * w x) ≤
  (∫ x in a..b, w x) * ∫ x in a..b, p x * q x * w x`. -/
theorem intervalIntegral_mul_intervalIntegral_le_of_monotoneOn
    {a b : ℝ} (hab : a ≤ b) {w p q : ℝ → ℝ} (hw_nn : ∀ x ∈ Icc a b, 0 ≤ w x)
    (hw_int : IntervalIntegrable w volume a b) (hp_mono : MonotoneOn p (Icc a b))
    (hq_mono : MonotoneOn q (Icc a b)) :
    (∫ x in a..b, p x * w x) * (∫ x in a..b, q x * w x) ≤
      (∫ x in a..b, w x) * ∫ x in a..b, p x * q x * w x := by
  let μ₀ : Measure ℝ := volume.restrict (Ioc a b)
  let dens : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (w x)
  let ν : Measure ℝ := μ₀.withDensity dens
  have hw_Ioc : Integrable w μ₀ := hw_int.1
  have hdens_ae : AEMeasurable dens μ₀ := hw_Ioc.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hdens_lt_top : ∀ᵐ x ∂μ₀, dens x < ∞ := .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hfin_lint : ∫⁻ x, dens x ∂μ₀ ≠ ∞ := by
    have hle : ∫⁻ x, dens x ∂μ₀ ≤ ∫⁻ x, ‖w x‖ₑ ∂μ₀ := by
      refine lintegral_mono fun x ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    exact ne_top_of_le_ne_top hw_Ioc.2.ne hle
  have hfin_ν : IsFiniteMeasure ν := isFiniteMeasure_withDensity hfin_lint
  have hν_compl : ν (Icc a b)ᶜ = 0 := by
    refine withDensity_absolutelyContinuous μ₀ dens ?_
    exact measure_mono_null (compl_subset_compl.mpr Ioc_subset_Icc_self)
      (by simp [μ₀])
  have hp_top : MemLp p ∞ μ₀ := memLp_top_restrict_Ioc_of_monotoneOn hab hp_mono
  have hq_top : MemLp q ∞ μ₀ := memLp_top_restrict_Ioc_of_monotoneOn hab hq_mono
  have hpw_Ioc : Integrable (fun x ↦ p x * w x) μ₀ := hw_Ioc.mul_of_top_right hp_top
  have hqw_Ioc : Integrable (fun x ↦ q x * w x) μ₀ := hw_Ioc.mul_of_top_right hq_top
  have hpqw_Ioc : Integrable (fun x ↦ (p x * q x) * w x) μ₀ :=
    ((hw_Ioc.mul_of_top_right hq_top).mul_of_top_right hp_top).congr
      (.of_forall fun x ↦ (mul_assoc _ _ _).symm)
  have hdens_toReal : ∀ᵐ x ∂μ₀, (dens x).toReal = w x := by
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun x hx ↦ ?_)
    exact ENNReal.toReal_ofReal (hw_nn x (Ioc_subset_Icc_self hx))
  have hint_ν (f : ℝ → ℝ) (hf_Ioc : Integrable (fun x ↦ f x * w x) μ₀) :
      Integrable f ν ∧ ∫ x, f x ∂ν = ∫ x in a..b, f x * w x := by
    refine ⟨?_, ?_⟩
    · rw [integrable_withDensity_iff_integrable_smul₀' hdens_ae hdens_lt_top]
      refine hf_Ioc.congr ?_
      filter_upwards [hdens_toReal] with x hx
      simp only [smul_eq_mul, hx, mul_comm]
    · dsimp only [ν]
      rw [intervalIntegral.integral_of_le hab, integral_withDensity_eq_integral_toReal_smul₀
        hdens_ae hdens_lt_top]
      refine integral_congr_ae ?_
      filter_upwards [hdens_toReal] with x hx
      simp only [smul_eq_mul, hx, mul_comm]
  obtain ⟨hp_ν, hint_p⟩ := hint_ν p hpw_Ioc
  obtain ⟨hq_ν, hint_q⟩ := hint_ν q hqw_Ioc
  obtain ⟨hpq_ν, hint_pq⟩ := hint_ν (fun x ↦ p x * q x) hpqw_Ioc
  have hineq := integral_mul_integral_le_measureReal_mul_integral_mul_of_monotoneOn
    hν_compl hp_ν hq_ν hpq_ν hp_mono hq_mono
  have hν_univ : ν.real Set.univ = ∫ x in a..b, w x := by
    dsimp only [ν]
    rw [intervalIntegral.integral_of_le hab, Measure.real, withDensity_apply _ .univ,
      Measure.restrict_univ]
    have hw_nn_ae : 0 ≤ᵐ[μ₀] w :=
      (ae_restrict_iff' measurableSet_Ioc).mpr
        (.of_forall fun x hx ↦ hw_nn x (Ioc_subset_Icc_self hx))
    rw [← ofReal_integral_eq_lintegral_ofReal hw_Ioc hw_nn_ae]
    exact ENNReal.toReal_ofReal (integral_nonneg_of_ae hw_nn_ae)
  rwa [hν_univ, hint_p, hint_q, hint_pq] at hineq

/-- **Weighted Chebyshev inequality on a real interval (antitone case)**: for `a ≤ b`, a
nonnegative interval-integrable weight `w` on `[a, b]`, and functions `p, q` that are both
antitone on `[a, b]`,
`(∫ x in a..b, p x * w x) * (∫ x in a..b, q x * w x) ≤
  (∫ x in a..b, w x) * ∫ x in a..b, p x * q x * w x`. -/
theorem intervalIntegral_mul_intervalIntegral_le_of_antitoneOn
    {a b : ℝ} (hab : a ≤ b) {w p q : ℝ → ℝ} (hw_nn : ∀ x ∈ Icc a b, 0 ≤ w x)
    (hw_int : IntervalIntegrable w volume a b) (hp_anti : AntitoneOn p (Icc a b))
    (hq_anti : AntitoneOn q (Icc a b)) :
    (∫ x in a..b, p x * w x) * (∫ x in a..b, q x * w x) ≤
      (∫ x in a..b, w x) * ∫ x in a..b, p x * q x * w x := by
  have hp_mono : MonotoneOn (-p) (Icc a b) := fun _ hx _ hy hxy ↦ neg_le_neg (hp_anti hx hy hxy)
  have hq_mono : MonotoneOn (-q) (Icc a b) := fun _ hx _ hy hxy ↦ neg_le_neg (hq_anti hx hy hxy)
  have hineq := intervalIntegral_mul_intervalIntegral_le_of_monotoneOn hab hw_nn hw_int hp_mono
    hq_mono
  have h1 : (∫ x in a..b, (-p) x * w x) = -(∫ x in a..b, p x * w x) := by
    simp only [Pi.neg_apply, neg_mul, intervalIntegral.integral_neg]
  have h2 : (∫ x in a..b, (-q) x * w x) = -(∫ x in a..b, q x * w x) := by
    simp only [Pi.neg_apply, neg_mul, intervalIntegral.integral_neg]
  have h3 : (∫ x in a..b, (-p) x * (-q) x * w x) = ∫ x in a..b, p x * q x * w x := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp
  rwa [h1, h2, h3, neg_mul_neg] at hineq

/-- **Strict Chebyshev witness**: on `[0, 1]` with unit weight, the monotone pair `(x, x)` has
strictly smaller integral product `1 / 4` than `1 * ∫ x² = 1 / 3`. -/
theorem intervalIntegral_id_mul_id_strict :
    (∫ x in (0 : ℝ)..1, x * 1) * (∫ x in (0 : ℝ)..1, x * 1) <
      (∫ _ : ℝ in (0 : ℝ)..1, (1 : ℝ)) * ∫ x in (0 : ℝ)..1, x * x * 1 := by
  have h1 : (∫ x in (0 : ℝ)..1, x * (1 : ℝ)) = 1 / 2 := by
    simp only [mul_one, integral_id]
    norm_num
  have h2 : (∫ _ : ℝ in (0 : ℝ)..1, (1 : ℝ)) = 1 := by simp
  have h3 : (∫ x in (0 : ℝ)..1, x * x * (1 : ℝ)) = 1 / 3 := by
    simp only [mul_one, ← sq, integral_pow]
    norm_num
  rw [h1, h2, h3]
  norm_num

/-- **Sharpness counterexample for Chebyshev's inequality**: without comonotonicity, `(x, -x)`
on `[0, 1]` violates `(∫ p) * (∫ q) ≤ (∫ 1) * ∫ p * q` strictly (`-1 / 4 > -1 / 3`). -/
theorem not_intervalIntegral_id_mul_neg_le :
    ¬ ((∫ x in (0 : ℝ)..1, x * 1) * (∫ x in (0 : ℝ)..1, (-x) * 1) ≤
      (∫ _ : ℝ in (0 : ℝ)..1, (1 : ℝ)) * ∫ x in (0 : ℝ)..1, x * (-x) * 1) := by
  have h1 : (∫ x in (0 : ℝ)..1, x * (1 : ℝ)) = 1 / 2 := by
    simp only [mul_one, integral_id]
    norm_num
  have h2 : (∫ x in (0 : ℝ)..1, (-x) * (1 : ℝ)) = -(1 / 2) := by
    simp only [mul_one]
    rw [intervalIntegral.integral_neg, integral_id]
    norm_num
  have h3 : (∫ _ : ℝ in (0 : ℝ)..1, (1 : ℝ)) = 1 := by simp
  have h4 : (∫ x in (0 : ℝ)..1, x * (-x) * (1 : ℝ)) = -(1 / 3) := by
    simp only [mul_neg, mul_one, ← sq]
    rw [intervalIntegral.integral_neg, integral_pow]
    norm_num
  rw [h1, h2, h3, h4]
  norm_num

end ChebyshevIntegral

end PaperLib.MeasureTheory

namespace PaperLib.Real

section CosineSkewness

open _root_.Real _root_.MeasureTheory Set
open scoped ENNReal

private lemma memLp_top_Icc_of_antitoneOn {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π)
    {η : ℝ → ℝ} (hη : AntitoneOn η (Icc 0 π)) :
    MemLp η ∞ (volume.restrict (Icc a b)) := by
  have hη_sub : AntitoneOn η (Icc a b) :=
    hη.mono (Icc_subset_Icc h0 hb)
  exact hη_sub.memLp_top (isLeast_Icc hab) (isGreatest_Icc hab) measurableSet_Icc

private lemma intervalIntegrable_mul_of_antitoneOn {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ π) {f η : ℝ → ℝ} (hf : Continuous f) (hη : AntitoneOn η (Icc 0 π)) :
    IntervalIntegrable (fun θ ↦ f θ * η θ) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hη_top : MemLp η ∞ (volume.restrict (Ioc a b)) :=
    (memLp_top_Icc_of_antitoneOn ha hab hb hη).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  exact (hf.intervalIntegrable a b).1.mul_of_top_left hη_top

private lemma intervalIntegrable_odd_half_reflection {g η : ℝ → ℝ} (hg : Continuous g)
    (hodd : ∀ θ, g (π - θ) = -g θ) (hη_anti : AntitoneOn η (Icc 0 π)) :
    IntervalIntegrable (fun θ ↦ g θ * (η θ - η (π - θ))) volume 0 (π / 2) ∧
      (∫ θ in (0 : ℝ)..π, g θ * η θ) =
        ∫ θ in (0 : ℝ)..(π / 2), g θ * (η θ - η (π - θ)) := by
  have h1 : IntervalIntegrable (fun θ ↦ g θ * η θ) volume 0 (π / 2) :=
    intervalIntegrable_mul_of_antitoneOn le_rfl (by positivity) (by linarith [pi_pos]) hg hη_anti
  have h2 : IntervalIntegrable (fun θ ↦ g θ * η θ) volume (π / 2) π :=
    intervalIntegrable_mul_of_antitoneOn (by positivity) (by linarith [pi_pos]) le_rfl hg hη_anti
  have h2_refl : IntervalIntegrable (fun θ ↦ -(g θ * η (π - θ))) volume 0 (π / 2) := by
    have h : IntervalIntegrable (fun θ ↦ g (π - θ) * η (π - θ)) volume 0 (π / 2) := by
      simpa [sub_self, show π - π / 2 = π / 2 by ring] using (h2.comp_sub_left π).symm
    exact h.congr fun θ _ ↦ by
      rw [hodd]
      ring
  have hrefl : (∫ θ in (π / 2)..π, g θ * η θ) =
      ∫ θ in (0 : ℝ)..(π / 2), -(g θ * η (π - θ)) := by
    have hcomp := intervalIntegral.integral_comp_sub_left (f := fun u ↦ -(g u * η (π - u))) π
      (a := π / 2) (b := π)
    have hcongr : (∫ θ in (π / 2)..π, -(g (π - θ) * η (π - (π - θ)))) =
        ∫ θ in (π / 2)..π, g θ * η θ := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [hodd, sub_sub_cancel]
      ring
    rw [hcongr] at hcomp
    simpa [sub_self, show π - π / 2 = π / 2 by ring] using hcomp
  refine ⟨(h1.add h2_refl).congr fun θ _ ↦ by ring, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, hrefl,
    ← intervalIntegral.integral_add h1 h2_refl]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  ring

/-- **Cosine moment nonnegativity**: if `η : ℝ → ℝ` is antitone on `[0, π]`, then
`0 ≤ ∫ θ in (0 : ℝ)..π, Real.cos θ * η θ`. -/
theorem integral_cos_mul_nonneg_of_antitoneOn {η : ℝ → ℝ} (hη_anti : AntitoneOn η (Icc 0 π)) :
    0 ≤ ∫ θ in (0 : ℝ)..π, cos θ * η θ := by
  rw [(intervalIntegrable_odd_half_reflection continuous_cos cos_pi_sub hη_anti).2]
  refine intervalIntegral.integral_nonneg (by positivity) fun θ hθ ↦ ?_
  have hcos : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, hθ.1], hθ.2⟩
  have hθ_mem : θ ∈ Icc 0 π := ⟨hθ.1, by linarith [pi_pos, hθ.2]⟩
  have hπθ_mem : π - θ ∈ Icc 0 π := ⟨by linarith [pi_pos, hθ.2], by linarith [hθ.1]⟩
  have hdiff : 0 ≤ η θ - η (π - θ) :=
    sub_nonneg.mpr (hη_anti hθ_mem hπθ_mem (by linarith [hθ.2]))
  exact mul_nonneg hcos hdiff

/-- **Strict cosine moment upper bound**: if `η : ℝ → ℝ` is antitone and nonnegative on `[0, π]`
with `∫ θ in (0 : ℝ)..π, η θ = 1`, then `∫ θ in (0 : ℝ)..π, Real.cos θ * η θ < 1`. -/
theorem integral_cos_mul_lt_one_of_antitoneOn {η : ℝ → ℝ} (hη_anti : AntitoneOn η (Icc 0 π))
    (hη_nn : ∀ θ ∈ Icc 0 π, 0 ≤ η θ) (hη_int : ∫ θ in (0 : ℝ)..π, η θ = 1) :
    (∫ θ in (0 : ℝ)..π, cos θ * η θ) < 1 := by
  by_contra hge
  push Not at hge
  have hη_i : IntervalIntegrable η volume 0 π := by
    simpa only [one_mul] using
      intervalIntegrable_mul_of_antitoneOn le_rfl pi_pos.le le_rfl
        (f := fun _ ↦ (1 : ℝ)) continuous_const hη_anti
  have hcη_i : IntervalIntegrable (fun θ ↦ cos θ * η θ) volume 0 π :=
    intervalIntegrable_mul_of_antitoneOn le_rfl pi_pos.le le_rfl continuous_cos hη_anti
  have hsub_i : IntervalIntegrable (fun θ ↦ (1 - cos θ) * η θ) volume 0 π :=
    (hη_i.sub hcη_i).congr fun θ _ ↦ by ring
  have hsub_nn : ∀ θ ∈ Ioc 0 π, 0 ≤ (1 - cos θ) * η θ := fun θ hθ ↦
    mul_nonneg (sub_nonneg.mpr (cos_le_one θ)) (hη_nn θ (Ioc_subset_Icc_self hθ))
  have hsub_int : ∫ θ in (0 : ℝ)..π, (1 - cos θ) * η θ = 0 := by
    have hcalc : (∫ θ in (0 : ℝ)..π, (1 - cos θ) * η θ) =
        (∫ θ in (0 : ℝ)..π, η θ) - ∫ θ in (0 : ℝ)..π, cos θ * η θ := by
      rw [← intervalIntegral.integral_sub hη_i hcη_i]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      ring
    have hnonneg : 0 ≤ ∫ θ in (0 : ℝ)..π, (1 - cos θ) * η θ :=
      intervalIntegral.integral_nonneg pi_pos.le fun θ hθ ↦
        mul_nonneg (sub_nonneg.mpr (cos_le_one θ)) (hη_nn θ hθ)
    linarith
  rw [intervalIntegral.integral_of_le pi_pos.le] at hsub_int
  have hsub_ae : (fun θ ↦ (1 - cos θ) * η θ) =ᵐ[volume.restrict (Ioc 0 π)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall hsub_nn)) hsub_i.1).mp hsub_int
  have hη_zero : η =ᵐ[volume.restrict (Ioc 0 π)] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hsub_ae] with θ hθ hzero
    have hcos_lt : cos θ < 1 := by
      rcases eq_or_lt_of_le hθ.2 with rfl | _
      · norm_num [cos_pi]
      · simpa only [cos_zero] using strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ (Ioc_subset_Icc_self hθ)
          hθ.1
    have hpos : 1 - cos θ ≠ 0 := sub_ne_zero.mpr hcos_lt.ne'
    exact (mul_eq_zero.mp hzero).resolve_left hpos
  have hzero_int : ∫ θ in (0 : ℝ)..π, η θ = 0 := by
    rw [intervalIntegral.integral_of_le pi_pos.le, integral_congr_ae hη_zero]
    simp
  linarith

private lemma integral_sub_cos_cube_zero_mean {η : ℝ → ℝ} (hη_anti : AntitoneOn η (Icc 0 π))
    (hc0 : ∫ θ in (0 : ℝ)..π, cos θ * η θ = 0) :
    ∫ θ in (0 : ℝ)..π, (0 - cos θ) ^ 3 * η θ = 0 := by
  obtain ⟨h1, hrefl_cos⟩ := intervalIntegrable_odd_half_reflection continuous_cos cos_pi_sub hη_anti
  have h1_nn : ∀ θ ∈ Ioc 0 (π / 2), 0 ≤ cos θ * (η θ - η (π - θ)) := fun θ hθ ↦ by
    have hcos : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, hθ.1], hθ.2⟩
    have hθ_mem : θ ∈ Icc 0 π := ⟨hθ.1.le, by linarith [pi_pos, hθ.2]⟩
    have hπθ_mem : π - θ ∈ Icc 0 π := ⟨by linarith [pi_pos, hθ.2], by linarith [hθ.1]⟩
    exact mul_nonneg hcos (sub_nonneg.mpr (hη_anti hθ_mem hπθ_mem (by linarith [hθ.2])))
  have hint0 : ∫ θ in Ioc 0 (π / 2), cos θ * (η θ - η (π - θ)) = 0 := by
    rw [← intervalIntegral.integral_of_le (by positivity), ← hrefl_cos, hc0]
  have hae0 : (fun θ ↦ cos θ * (η θ - η (π - θ))) =ᵐ[volume.restrict (Ioc 0 (π / 2))] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall h1_nn)) h1.1).mp hint0
  have hpi2_null : ({π / 2} : Set ℝ)ᶜ ∈ ae volume :=
    mem_ae_iff.mpr (by rw [compl_compl, measure_singleton])
  have hae_symm :
      (fun θ ↦ (-cos θ) ^ 3 * (η θ - η (π - θ))) =ᵐ[volume.restrict (Ioc 0 (π / 2))] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hpi2_null, hae0] with
      θ hθ hne hzero
    have hcos_pos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hθ.1],
      lt_of_le_of_ne hθ.2 hne⟩
    have hdiff0 : η θ - η (π - θ) = 0 := (mul_eq_zero.mp hzero).resolve_left hcos_pos.ne'
    simp [hdiff0]
  have hodd_c3 : ∀ θ, (-cos (π - θ)) ^ 3 = -((-cos θ) ^ 3) := fun θ ↦ by
    rw [cos_pi_sub]
    ring
  have hrefl_c3 := (intervalIntegrable_odd_half_reflection (g := fun θ ↦ (-cos θ) ^ 3)
    (continuous_cos.neg.pow 3) hodd_c3 hη_anti).2
  have hfinal : (∫ θ in (0 : ℝ)..π, (0 - cos θ) ^ 3 * η θ) =
      ∫ θ in (0 : ℝ)..(π / 2), (-cos θ) ^ 3 * (η θ - η (π - θ)) := by
    simpa only [zero_sub] using hrefl_c3
  rw [hfinal, intervalIntegral.integral_of_le (by positivity), integral_congr_ae hae_symm]
  simp

private lemma arccos_sub_cos_mem_Icc {c θ : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hθ : θ ∈ Icc 0 (arccos c)) :
    2 * c - cos θ ∈ Icc (2 * c - 1) c := by
  have hc_mem : cos (arccos c) = c := cos_arccos (by linarith) hc1.le
  have hθ0_le_pi : arccos c ≤ π := arccos_le_pi c
  have hcos_le : cos θ ≤ 1 := cos_le_one θ
  have hcos_ge : c ≤ cos θ := by
    rw [← hc_mem]
    exact strictAntiOn_cos.antitoneOn ⟨hθ.1, hθ.2.trans hθ0_le_pi⟩ ⟨arccos_nonneg c, hθ0_le_pi⟩
      hθ.2
  exact ⟨by linarith, by linarith⟩

private lemma arccos_sub_cos_mem_Ioo {c θ : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hθ : θ ∈ Icc 0 (arccos c)) :
    2 * c - cos θ ∈ Ioo (-1) 1 := by
  have hmem := arccos_sub_cos_mem_Icc hc0 hc1 hθ
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

private lemma hasDerivAt_arccos_two_mul_sub_cos {c θ : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hθ : θ ∈ Icc 0 (arccos c)) :
    HasDerivAt (fun t ↦ arccos (2 * c - cos t))
      (-(sin θ / sin (arccos (2 * c - cos θ)))) θ := by
  have hmem := arccos_sub_cos_mem_Ioo hc0 hc1 hθ
  have hinner : HasDerivAt (fun t ↦ 2 * c - cos t) (sin θ) θ := by
    simpa using (hasDerivAt_cos θ).const_sub (2 * c)
  have houter : HasDerivAt arccos (-(1 / √(1 - (2 * c - cos θ) ^ 2))) (2 * c - cos θ) :=
    hasDerivAt_arccos hmem.1.ne' hmem.2.ne
  have hcomp := houter.comp θ hinner
  rw [← sin_arccos (2 * c - cos θ)] at hcomp
  refine hcomp.congr_deriv ?_
  ring

private lemma sin_le_sin_arccos_sub_cos {c θ : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hθ : θ ∈ Icc 0 (arccos c)) :
    sin θ ≤ sin (arccos (2 * c - cos θ)) ∧ 0 < sin (arccos (2 * c - cos θ)) := by
  have hmem := arccos_sub_cos_mem_Ioo hc0 hc1 hθ
  have hsin_pos : 0 < sin (arccos (2 * c - cos θ)) := by
    rw [sin_arccos]
    refine sqrt_pos.mpr ?_
    nlinarith [hmem.1, hmem.2]
  have hcos_ge : c ≤ cos θ := by
    have hc_mem : cos (arccos c) = c := cos_arccos (by linarith) hc1.le
    rw [← hc_mem]
    exact strictAntiOn_cos.antitoneOn ⟨hθ.1, hθ.2.trans (arccos_le_pi c)⟩
      ⟨arccos_nonneg c, arccos_le_pi c⟩ hθ.2
  have hsq_le : sin θ ^ 2 ≤ sin (arccos (2 * c - cos θ)) ^ 2 := by
    rw [sin_arccos, sq_sqrt (by nlinarith [hmem.1, hmem.2]), sin_sq]
    nlinarith
  have : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans (arccos_le_pi c))
  refine ⟨?_, hsin_pos⟩
  nlinarith [sq_nonneg (sin (arccos (2 * c - cos θ)) - sin θ)]

private lemma arccos_sub_cos_setup {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ContinuousOn (fun θ ↦ arccos (2 * c - cos θ)) (uIcc 0 (arccos c)) ∧
      (∀ θ ∈ Ioo (min 0 (arccos c)) (max 0 (arccos c)),
        HasDerivAt (fun θ ↦ arccos (2 * c - cos θ))
          (-(sin θ / sin (arccos (2 * c - cos θ)))) θ) ∧
      (∀ θ ∈ Ioo (min 0 (arccos c)) (max 0 (arccos c)),
        -(sin θ / sin (arccos (2 * c - cos θ))) ≤ 0) := by
  have hθ₀_nn : 0 ≤ arccos c := arccos_nonneg c
  refine ⟨(continuous_arccos.comp (continuous_const.sub continuous_cos)).continuousOn, ?_, ?_⟩
  · intro θ hθ
    rw [min_eq_left hθ₀_nn, max_eq_right hθ₀_nn] at hθ
    exact hasDerivAt_arccos_two_mul_sub_cos hc0 hc1 (Ioo_subset_Icc_self hθ)
  · intro θ hθ
    rw [min_eq_left hθ₀_nn, max_eq_right hθ₀_nn] at hθ
    have hmem := Ioo_subset_Icc_self hθ
    have hsin_nn : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hmem.1 (hmem.2.trans (arccos_le_pi c))
    have hsin_pos := (sin_le_sin_arccos_sub_cos hc0 hc1 hmem).2
    exact neg_nonpos.mpr (div_nonneg hsin_nn hsin_pos.le)

private lemma integral_comp_arccos_sub_cos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (g : ℝ → ℝ) :
    (∫ θ in (0 : ℝ)..(arccos c), g (arccos (2 * c - cos θ)) *
      (sin θ / sin (arccos (2 * c - cos θ)))) =
      ∫ u in (arccos c)..(arccos (2 * c - 1)), g u := by
  set θ₀ := arccos c
  set Φ : ℝ → ℝ := fun θ ↦ arccos (2 * c - cos θ)
  set Φ' : ℝ → ℝ := fun θ ↦ -(sin θ / sin (Φ θ))
  obtain ⟨hΦ_cont, hΦ_deriv, hΦ_nonpos⟩ := arccos_sub_cos_setup hc0 hc1
  have hcov := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (f := Φ) (g := g)
    hΦ_cont hΦ_deriv hΦ_nonpos
  simp only [Φ, cos_zero, cos_arccos (by linarith) hc1.le, show 2 * c - c = c by ring,
    intervalIntegral.integral_symm (arccos c) (arccos (2 * c - 1)), Function.comp_def] at hcov
  have hneg : -(∫ θ in (0 : ℝ)..θ₀, g (Φ θ) * Φ' θ) =
      ∫ θ in (0 : ℝ)..θ₀, g (Φ θ) * (sin θ / sin (Φ θ)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp [Φ']
  rw [← hneg, hcov, neg_neg]

private lemma integrable_comp_arccos_sub_cos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume (arccos c) (arccos (2 * c - 1))) :
    IntervalIntegrable (fun θ ↦ g (arccos (2 * c - cos θ)) *
      (sin θ / sin (arccos (2 * c - cos θ)))) volume 0 (arccos c) := by
  set θ₀ := arccos c
  set Φ : ℝ → ℝ := fun θ ↦ arccos (2 * c - cos θ)
  set Φ' : ℝ → ℝ := fun θ ↦ -(sin θ / sin (Φ θ))
  obtain ⟨hΦ_cont, hΦ_deriv, hΦ_nonpos⟩ := arccos_sub_cos_setup hc0 hc1
  have hiff := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonpos (f := Φ) (g := g)
    hΦ_cont hΦ_deriv hΦ_nonpos
  simp only [Φ, cos_zero, cos_arccos (by linarith) hc1.le, show 2 * c - c = c by ring,
    Function.comp_def] at hiff
  have hint := hiff.mpr hg.symm
  exact hint.neg.congr fun θ _ ↦ by simp

/-- **Monotone cosine-skewness inequality**: if `η : ℝ → ℝ` is antitone and nonnegative on `[0, π]`
with `∫ θ in (0 : ℝ)..π, η θ = 1`, and `cBar := ∫ θ in (0 : ℝ)..π, Real.cos θ * η θ`, then
`0 ≤ ∫ θ in (0 : ℝ)..π, (cBar - Real.cos θ) ^ 3 * η θ`. -/
theorem integral_sub_cos_cube_nonneg_of_antitoneOn {η : ℝ → ℝ}
    (hη_anti : AntitoneOn η (Icc 0 π)) (hη_nn : ∀ θ ∈ Icc 0 π, 0 ≤ η θ)
    (hη_int : ∫ θ in (0 : ℝ)..π, η θ = 1) :
    0 ≤ ∫ θ in (0 : ℝ)..π, ((∫ t in (0 : ℝ)..π, cos t * η t) - cos θ) ^ 3 * η θ := by
  set cBar : ℝ := ∫ t in (0 : ℝ)..π, cos t * η t
  have hc0_nn : 0 ≤ cBar := integral_cos_mul_nonneg_of_antitoneOn hη_anti
  have hc1_lt : cBar < 1 := integral_cos_mul_lt_one_of_antitoneOn hη_anti hη_nn hη_int
  rcases eq_or_lt_of_le hc0_nn with hc_zero | hc_pos
  · rw [← hc_zero, integral_sub_cos_cube_zero_mean hη_anti hc_zero.symm]
  set θ₀ := arccos cBar
  set θ₁ := arccos (2 * cBar - 1)
  set Φ : ℝ → ℝ := fun θ ↦ arccos (2 * cBar - cos θ)
  set ηTilde : ℝ → ℝ := fun θ ↦ η θ - η (Φ θ) * (sin θ / sin (Φ θ))
  have hθ₀_pos : 0 < θ₀ := arccos_pos.mpr hc1_lt
  have hθ₀_lt_θ₁ : θ₀ < θ₁ :=
    strictAntiOn_arccos ⟨by linarith, by linarith⟩ ⟨by linarith, hc1_lt.le⟩ (by linarith)
  have hθ₁_lt_pi : θ₁ < π := arccos_lt_pi.mpr (by linarith)
  have hθ₀_le_pi : θ₀ ≤ π := arccos_le_pi cBar
  have hθ₁_nn : 0 ≤ θ₁ := arccos_nonneg _
  have hcos_Φ : ∀ θ ∈ Icc 0 θ₀, cos (Φ θ) = 2 * cBar - cos θ := fun θ hθ ↦ by
    have hmem := arccos_sub_cos_mem_Ioo hc_pos hc1_lt hθ
    exact cos_arccos hmem.1.le hmem.2.le
  have hηTilde_nn : ∀ θ ∈ Icc 0 θ₀, 0 ≤ ηTilde θ := by
    intro θ hθ
    have hmem := arccos_sub_cos_mem_Icc hc_pos hc1_lt hθ
    have hle_θ₁ : Φ θ ≤ θ₁ := antitone_arccos hmem.1
    have hge_θ₀ : θ₀ ≤ Φ θ := antitone_arccos hmem.2
    have hθ_mem : θ ∈ Icc 0 π := ⟨hθ.1, hθ.2.trans hθ₀_le_pi⟩
    have hΦ_mem : Φ θ ∈ Icc 0 π := ⟨hθ₀_pos.le.trans hge_θ₀, hle_θ₁.trans hθ₁_lt_pi.le⟩
    have hη_le : η (Φ θ) ≤ η θ := hη_anti hθ_mem hΦ_mem (hθ.2.trans hge_θ₀)
    have hηΦ_nn : 0 ≤ η (Φ θ) := hη_nn (Φ θ) hΦ_mem
    have hsin := sin_le_sin_arccos_sub_cos hc_pos hc1_lt hθ
    have hsin_div_le : sin θ / sin (Φ θ) ≤ 1 := (div_le_one hsin.2).mpr hsin.1
    have hmul_le : η (Φ θ) * (sin θ / sin (Φ θ)) ≤ η (Φ θ) :=
      mul_le_of_le_one_right hηΦ_nn hsin_div_le
    exact sub_nonneg.mpr (hmul_le.trans hη_le)
  have hlin_int (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π) :
      IntervalIntegrable (fun θ ↦ (cos θ - cBar) * η θ) volume a b :=
    intervalIntegrable_mul_of_antitoneOn ha hab hb (continuous_cos.sub continuous_const) hη_anti
  have hlin_0θ₀ := hlin_int 0 θ₀ le_rfl hθ₀_pos.le hθ₀_le_pi
  have hlin_θ₀θ₁ := hlin_int θ₀ θ₁ hθ₀_pos.le hθ₀_lt_θ₁.le hθ₁_lt_pi.le
  have hlin_θ₁pi := hlin_int θ₁ π hθ₁_nn hθ₁_lt_pi.le le_rfl
  have hlin_comp_0θ₀ : IntervalIntegrable
      (fun θ ↦ ((cos (Φ θ) - cBar) * η (Φ θ)) * (sin θ / sin (Φ θ))) volume 0 θ₀ :=
    integrable_comp_arccos_sub_cos hc_pos hc1_lt hlin_θ₀θ₁
  have hlin_tilde_0θ₀ :
      IntervalIntegrable (fun θ ↦ (cos θ - cBar) * ηTilde θ) volume 0 θ₀ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hθ₀_pos.le]
    refine (hlin_0θ₀.1.add hlin_comp_0θ₀.1).congr
      ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun θ hθ ↦ ?_))
    change (cos θ - cBar) * η θ + ((cos (Φ θ) - cBar) * η (Φ θ)) * (sin θ / sin (Φ θ)) =
      (cos θ - cBar) * ηTilde θ
    rw [hcos_Φ θ (Ioc_subset_Icc_self hθ)]
    dsimp [ηTilde]
    ring
  have hlin_zero : ∫ θ in (0 : ℝ)..π, (cos θ - cBar) * η θ = 0 := by
    have hη_i : IntervalIntegrable η volume 0 π := by
      simpa only [one_mul] using intervalIntegrable_mul_of_antitoneOn le_rfl pi_pos.le le_rfl
        (f := fun _ ↦ (1 : ℝ)) continuous_const hη_anti
    have hcη_i : IntervalIntegrable (fun θ ↦ cos θ * η θ) volume 0 π :=
      intervalIntegrable_mul_of_antitoneOn le_rfl pi_pos.le le_rfl continuous_cos hη_anti
    have hcη_sub : (∫ θ in (0 : ℝ)..π, (cos θ - cBar) * η θ) =
        (∫ θ in (0 : ℝ)..π, cos θ * η θ) - ∫ θ in (0 : ℝ)..π, cBar * η θ := by
      rw [← intervalIntegral.integral_sub hcη_i (hη_i.const_mul cBar)]
      exact intervalIntegral.integral_congr fun θ _ ↦ by ring
    rw [hcη_sub, intervalIntegral.integral_const_mul, hη_int]
    change cBar - cBar * 1 = 0
    ring
  have hlin_balance : (∫ θ in (0 : ℝ)..θ₀, (cos θ - cBar) * ηTilde θ) =
      ∫ θ in θ₁..π, (cBar - cos θ) * η θ := by
    have hsplit : (∫ θ in (0 : ℝ)..π, (cos θ - cBar) * η θ) =
        ((∫ θ in (0 : ℝ)..θ₀, (cos θ - cBar) * η θ) + ∫ θ in θ₀..θ₁, (cos θ - cBar) * η θ) +
          ∫ θ in θ₁..π, (cos θ - cBar) * η θ := by
      rw [intervalIntegral.integral_add_adjacent_intervals hlin_0θ₀ hlin_θ₀θ₁,
        intervalIntegral.integral_add_adjacent_intervals (hlin_0θ₀.trans hlin_θ₀θ₁) hlin_θ₁pi]
    have hlin_cov := (integral_comp_arccos_sub_cos hc_pos hc1_lt
      (fun u ↦ (cos u - cBar) * η u)).symm
    have hcomb : (∫ θ in (0 : ℝ)..θ₀, (cos θ - cBar) * η θ) +
        (∫ θ in (0 : ℝ)..θ₀, ((cos (Φ θ) - cBar) * η (Φ θ)) * (sin θ / sin (Φ θ))) =
        ∫ θ in (0 : ℝ)..θ₀, (cos θ - cBar) * ηTilde θ := by
      rw [← intervalIntegral.integral_add hlin_0θ₀ hlin_comp_0θ₀]
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le hθ₀_pos.le] at hθ
      rw [hcos_Φ θ hθ]
      dsimp [ηTilde]
      ring
    have hneg_tail : -(∫ θ in θ₁..π, (cos θ - cBar) * η θ) =
        ∫ θ in θ₁..π, (cBar - cos θ) * η θ := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun θ _ ↦ by ring
    rw [hlin_zero, hlin_cov, hcomb] at hsplit
    linarith
  have hcub_int (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π) :
      IntervalIntegrable (fun θ ↦ (cBar - cos θ) ^ 3 * η θ) volume a b :=
    intervalIntegrable_mul_of_antitoneOn ha hab hb
      ((continuous_const.sub continuous_cos).pow 3) hη_anti
  have hcub_0θ₀ := hcub_int 0 θ₀ le_rfl hθ₀_pos.le hθ₀_le_pi
  have hcub_θ₀θ₁ := hcub_int θ₀ θ₁ hθ₀_pos.le hθ₀_lt_θ₁.le hθ₁_lt_pi.le
  have hcub_θ₁pi := hcub_int θ₁ π hθ₁_nn hθ₁_lt_pi.le le_rfl
  have hcub_comp_0θ₀ : IntervalIntegrable
      (fun θ ↦ ((cBar - cos (Φ θ)) ^ 3 * η (Φ θ)) * (sin θ / sin (Φ θ))) volume 0 θ₀ :=
    integrable_comp_arccos_sub_cos hc_pos hc1_lt hcub_θ₀θ₁
  have hcub_tilde_0θ₀ :
      IntervalIntegrable (fun θ ↦ (cos θ - cBar) ^ 3 * ηTilde θ) volume 0 θ₀ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hθ₀_pos.le]
    refine (hcub_0θ₀.neg.1.add hcub_comp_0θ₀.neg.1).congr
      ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun θ hθ ↦ ?_))
    change -((cBar - cos θ) ^ 3 * η θ) +
        -(((cBar - cos (Φ θ)) ^ 3 * η (Φ θ)) * (sin θ / sin (Φ θ))) =
      (cos θ - cBar) ^ 3 * ηTilde θ
    rw [hcos_Φ θ (Ioc_subset_Icc_self hθ)]
    dsimp [ηTilde]
    ring
  have hcub_decomp : (∫ θ in (0 : ℝ)..π, (cBar - cos θ) ^ 3 * η θ) =
      (∫ θ in θ₁..π, (cBar - cos θ) ^ 3 * η θ) -
        ∫ θ in (0 : ℝ)..θ₀, (cos θ - cBar) ^ 3 * ηTilde θ := by
    have hsplit : (∫ θ in (0 : ℝ)..π, (cBar - cos θ) ^ 3 * η θ) =
        ((∫ θ in (0 : ℝ)..θ₀, (cBar - cos θ) ^ 3 * η θ) +
          ∫ θ in θ₀..θ₁, (cBar - cos θ) ^ 3 * η θ) + ∫ θ in θ₁..π, (cBar - cos θ) ^ 3 * η θ := by
      rw [intervalIntegral.integral_add_adjacent_intervals hcub_0θ₀ hcub_θ₀θ₁,
        intervalIntegral.integral_add_adjacent_intervals (hcub_0θ₀.trans hcub_θ₀θ₁) hcub_θ₁pi]
    have hcub_cov := (integral_comp_arccos_sub_cos hc_pos hc1_lt
      (fun u ↦ (cBar - cos u) ^ 3 * η u)).symm
    have hcomb : (∫ θ in (0 : ℝ)..θ₀, (cBar - cos θ) ^ 3 * η θ) +
        (∫ θ in (0 : ℝ)..θ₀, ((cBar - cos (Φ θ)) ^ 3 * η (Φ θ)) * (sin θ / sin (Φ θ))) =
        -(∫ θ in (0 : ℝ)..θ₀, (cos θ - cBar) ^ 3 * ηTilde θ) := by
      rw [← intervalIntegral.integral_add hcub_0θ₀ hcub_comp_0θ₀, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le hθ₀_pos.le] at hθ
      rw [hcos_Φ θ hθ]
      dsimp [ηTilde]
      ring
    rw [hsplit, hcub_cov, hcomb]
    ring
  have hleft_le : (∫ θ in (0 : ℝ)..θ₀, (cos θ - cBar) ^ 3 * ηTilde θ) ≤
      (1 - cBar) ^ 2 * ∫ θ in (0 : ℝ)..θ₀, (cos θ - cBar) * ηTilde θ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hθ₀_pos.le hcub_tilde_0θ₀
      (hlin_tilde_0θ₀.const_mul _) fun θ hθ ↦ ?_
    have hcos_ge : cBar ≤ cos θ := by
      rw [← cos_arccos (by linarith) hc1_lt.le]
      exact strictAntiOn_cos.antitoneOn ⟨hθ.1, hθ.2.trans hθ₀_le_pi⟩ ⟨hθ₀_pos.le, hθ₀_le_pi⟩ hθ.2
    have hcos_le : cos θ ≤ 1 := cos_le_one θ
    have hsq : (cos θ - cBar) ^ 2 ≤ (1 - cBar) ^ 2 := by nlinarith
    have hmul : (cos θ - cBar) ^ 2 * (cos θ - cBar) ≤ (1 - cBar) ^ 2 * (cos θ - cBar) :=
      mul_le_mul_of_nonneg_right hsq (sub_nonneg.mpr hcos_ge)
    calc
      (cos θ - cBar) ^ 3 * ηTilde θ = ((cos θ - cBar) ^ 2 * (cos θ - cBar)) * ηTilde θ := by ring
      _ ≤ ((1 - cBar) ^ 2 * (cos θ - cBar)) * ηTilde θ :=
          mul_le_mul_of_nonneg_right hmul (hηTilde_nn θ hθ)
      _ = (1 - cBar) ^ 2 * ((cos θ - cBar) * ηTilde θ) := by ring
  have hright_ge : (1 - cBar) ^ 2 * ∫ θ in θ₁..π, (cBar - cos θ) * η θ ≤
      ∫ θ in θ₁..π, (cBar - cos θ) ^ 3 * η θ := by
    rw [← intervalIntegral.integral_const_mul]
    have hlin_scaled : IntervalIntegrable
        (fun θ ↦ (1 - cBar) ^ 2 * ((cBar - cos θ) * η θ)) volume θ₁ π :=
      (hlin_θ₁pi.neg.const_mul ((1 - cBar) ^ 2)).congr fun θ _ ↦ by
        simp only [Pi.neg_apply]
        ring
    refine intervalIntegral.integral_mono_on hθ₁_lt_pi.le hlin_scaled hcub_θ₁pi fun θ hθ ↦ ?_
    have hcos_le : cos θ ≤ 2 * cBar - 1 := by
      rw [← cos_arccos (by linarith : (-1 : ℝ) ≤ 2 * cBar - 1) (by linarith : 2 * cBar - 1 ≤ 1)]
      exact strictAntiOn_cos.antitoneOn ⟨hθ₁_nn, hθ₁_lt_pi.le⟩ ⟨hθ₁_nn.trans hθ.1, hθ.2⟩ hθ.1
    have hsq : (1 - cBar) ^ 2 ≤ (cBar - cos θ) ^ 2 := by nlinarith
    have hmul : (1 - cBar) ^ 2 * (cBar - cos θ) ≤ (cBar - cos θ) ^ 2 * (cBar - cos θ) :=
      mul_le_mul_of_nonneg_right hsq (by linarith)
    calc
      (1 - cBar) ^ 2 * ((cBar - cos θ) * η θ) = ((1 - cBar) ^ 2 * (cBar - cos θ)) * η θ := by ring
      _ ≤ ((cBar - cos θ) ^ 2 * (cBar - cos θ)) * η θ :=
          mul_le_mul_of_nonneg_right hmul (hη_nn θ ⟨hθ₁_nn.trans hθ.1, hθ.2⟩)
      _ = (cBar - cos θ) ^ 3 * η θ := by ring
  rw [hlin_balance] at hleft_le
  rw [hcub_decomp]
  linarith

end CosineSkewness

section Witnesses

open _root_.Real _root_.MeasureTheory Set

/-- **Equality witness**: the uniform probability density `θ ↦ π⁻¹` on `[0, π]` satisfies all
hypotheses of the monotone cosine-skewness inequality and attains equality (`= 0`). -/
theorem integral_sub_cos_cube_inv_pi_eq_zero :
    (∫ θ in (0 : ℝ)..π,
      ((∫ t in (0 : ℝ)..π, cos t * (π⁻¹ : ℝ)) - cos θ) ^ 3 * (π⁻¹ : ℝ)) = 0 := by
  have hmean : (∫ t in (0 : ℝ)..π, cos t * (π⁻¹ : ℝ)) = 0 := by
    rw [intervalIntegral.integral_mul_const, integral_cos, sin_pi, sin_zero, sub_self, zero_mul]
  rw [hmean]
  have hanti : AntitoneOn (fun _ : ℝ ↦ (π⁻¹ : ℝ)) (Icc 0 π) := fun _ _ _ _ _ ↦ le_rfl
  exact integral_sub_cos_cube_zero_mean hanti hmean

private lemma integral_mul_indicator_zero_half_pi (f : ℝ → ℝ)
    (hf : IntervalIntegrable f volume 0 (π / 2)) :
    (∫ θ in (0 : ℝ)..π, f θ * indicator (Icc 0 (π / 2)) (fun _ ↦ 2 / π) θ) =
      (2 / π) * ∫ θ in (0 : ℝ)..(π / 2), f θ := by
  set η : ℝ → ℝ := indicator (Icc 0 (π / 2)) (fun _ ↦ 2 / π)
  have h1 : IntervalIntegrable (fun θ ↦ f θ * η θ) volume 0 (π / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
    refine (hf.1.mul_const (2 / π)).congr ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun θ hθ ↦ ?_)
    have hmem : θ ∈ Icc 0 (π / 2) := Ioc_subset_Icc_self hθ
    simp [η, indicator_of_mem hmem]
  have h2_ae : (fun θ ↦ f θ * η θ) =ᵐ[volume.restrict (Ioc (π / 2) π)] 0 := by
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun θ hθ ↦ ?_)
    have hnot : θ ∉ Icc 0 (π / 2) := fun h ↦ absurd h.2 (not_le_of_gt hθ.1)
    simp [η, indicator_of_notMem hnot]
  have h2 : IntervalIntegrable (fun θ ↦ f θ * η θ) volume (π / 2) π := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [pi_pos])]
    exact Integrable.congr integrableOn_zero h2_ae.symm
  have hzero2 : ∫ θ in (π / 2)..π, f θ * η θ = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_congr_ae h2_ae]
    simp
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, hzero2, add_zero]
  have heq1 : (∫ θ in (0 : ℝ)..(π / 2), f θ * η θ) =
      ∫ θ in (0 : ℝ)..(π / 2), f θ * (2 / π) := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le (by positivity)] at hθ
    simp [η, indicator_of_mem hθ]
  rw [heq1, intervalIntegral.integral_mul_const, mul_comm]

private lemma integral_mul_indicator_half_pi_pi (f : ℝ → ℝ)
    (hf : IntervalIntegrable f volume (π / 2) π) :
    (∫ θ in (0 : ℝ)..π, f θ * indicator (Icc (π / 2) π) (fun _ ↦ 2 / π) θ) =
      (2 / π) * ∫ θ in (π / 2)..π, f θ := by
  set η : ℝ → ℝ := indicator (Icc (π / 2) π) (fun _ ↦ 2 / π)
  have hpi2_null : ({π / 2} : Set ℝ)ᶜ ∈ ae volume :=
    mem_ae_iff.mpr (by rw [compl_compl, measure_singleton])
  have h1_ae : (fun θ ↦ f θ * η θ) =ᵐ[volume.restrict (Ioc 0 (π / 2))] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hpi2_null] with θ hθ hne
    have hnot : θ ∉ Icc (π / 2) π := fun h ↦ absurd (lt_of_le_of_ne hθ.2 hne) (not_lt_of_ge h.1)
    simp [η, indicator_of_notMem hnot]
  have h1 : IntervalIntegrable (fun θ ↦ f θ * η θ) volume 0 (π / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
    exact Integrable.congr integrableOn_zero h1_ae.symm
  have h2 : IntervalIntegrable (fun θ ↦ f θ * η θ) volume (π / 2) π := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [pi_pos])]
    refine (hf.1.mul_const (2 / π)).congr ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun θ hθ ↦ ?_)
    have hmem : θ ∈ Icc (π / 2) π := Ioc_subset_Icc_self hθ
    simp [η, indicator_of_mem hmem]
  have hzero1 : ∫ θ in (0 : ℝ)..(π / 2), f θ * η θ = 0 := by
    rw [intervalIntegral.integral_of_le (by positivity), integral_congr_ae h1_ae]
    simp
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, hzero1, zero_add]
  have heq2 : (∫ θ in (π / 2)..π, f θ * η θ) =
      ∫ θ in (π / 2)..π, f θ * (2 / π) := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le (by linarith [pi_pos])] at hθ
    simp [η, indicator_of_mem hθ]
  rw [heq2, intervalIntegral.integral_mul_const, mul_comm]

private lemma integral_sub_cos_cube_half_pi (c : ℝ) :
    (∫ θ in (0 : ℝ)..(π / 2), (c - cos θ) ^ 3) =
      c ^ 3 * (π / 2) - 3 * c ^ 2 + 3 * c * (π / 4) - 2 / 3 := by
  have h0 : IntervalIntegrable (fun _ : ℝ ↦ c ^ 3) volume 0 (π / 2) :=
    continuous_const.intervalIntegrable _ _
  have h1 : IntervalIntegrable (fun θ ↦ (3 * c ^ 2) * cos θ) volume 0 (π / 2) :=
    (continuous_const.mul continuous_cos).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun θ ↦ (3 * c) * cos θ ^ 2) volume 0 (π / 2) :=
    (continuous_const.mul (continuous_cos.pow 2)).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun θ ↦ cos θ ^ 3) volume 0 (π / 2) :=
    (continuous_cos.pow 3).intervalIntegrable _ _
  have hexpand : (∫ θ in (0 : ℝ)..(π / 2), (c - cos θ) ^ 3) =
      ∫ θ in (0 : ℝ)..(π / 2),
        ((c ^ 3 - 3 * c ^ 2 * cos θ) + 3 * c * cos θ ^ 2) - cos θ ^ 3 := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    ring
  rw [hexpand, intervalIntegral.integral_sub ((h0.sub h1).add h2) h3,
    intervalIntegral.integral_add (h0.sub h1) h2, intervalIntegral.integral_sub h0 h1]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    intervalIntegral.integral_const_mul, integral_cos, sin_pi_div_two, sin_zero,
    integral_cos_sq, cos_pi_div_two, mul_zero, zero_mul, cos_zero, integral_cos_pow_three]
  ring

/-- The first-half step density `Set.indicator (Icc 0 (π / 2)) (fun _ ↦ 2 / π)` is antitone on
`[0, π]`. -/
theorem antitoneOn_indicator_zero_half_pi :
    AntitoneOn (indicator (Icc 0 (π / 2)) (fun _ ↦ (2 / π : ℝ))) (Icc 0 π) := by
  intro x hx y hy hxy
  by_cases hy_half : y ≤ π / 2
  · have hx_mem : x ∈ Icc 0 (π / 2) := ⟨hx.1, hxy.trans hy_half⟩
    have hy_mem : y ∈ Icc 0 (π / 2) := ⟨hy.1, hy_half⟩
    simp [indicator_of_mem hx_mem, indicator_of_mem hy_mem]
  · have hy_not : y ∉ Icc 0 (π / 2) := fun h ↦ hy_half h.2
    rw [indicator_of_notMem hy_not]
    exact indicator_nonneg (fun _ _ ↦ by positivity) x

/-- The first-half step density `Set.indicator (Icc 0 (π / 2)) (fun _ ↦ 2 / π)` integrates to `1`
on `[0, π]`. -/
theorem integral_indicator_zero_half_pi_eq_one :
    (∫ θ in (0 : ℝ)..π, indicator (Icc 0 (π / 2)) (fun _ ↦ (2 / π : ℝ)) θ) = 1 := by
  have h := integral_mul_indicator_zero_half_pi (fun _ ↦ (1 : ℝ))
    (continuous_const.intervalIntegrable _ _)
  simp only [one_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  rw [h]
  have hpi : π ≠ 0 := pi_ne_zero
  field_simp

/-- **Strict positivity witness**: the antitone probability density
`Set.indicator (Icc 0 (π / 2)) (fun _ ↦ 2 / π)` has cosine mean `2 / π` and strictly positive
cubic cosine skewness `(2 / π) * (5 / 6 - 8 / π ^ 2) > 0`. -/
theorem integral_sub_cos_cube_indicator_zero_half_pi_pos :
    0 < ∫ θ in (0 : ℝ)..π,
      ((∫ t in (0 : ℝ)..π,
        cos t * indicator (Icc 0 (π / 2)) (fun _ ↦ (2 / π : ℝ)) t) - cos θ) ^ 3 *
        indicator (Icc 0 (π / 2)) (fun _ ↦ (2 / π : ℝ)) θ := by
  set η : ℝ → ℝ := indicator (Icc 0 (π / 2)) (fun _ ↦ 2 / π)
  have hcBar : (∫ t in (0 : ℝ)..π, cos t * η t) = 2 / π := by
    rw [integral_mul_indicator_zero_half_pi cos (continuous_cos.intervalIntegrable _ _)]
    simp [integral_cos]
  rw [hcBar, integral_mul_indicator_zero_half_pi (fun θ ↦ (2 / π - cos θ) ^ 3)
    (((continuous_const.sub continuous_cos).pow 3).intervalIntegrable _ _),
    integral_sub_cos_cube_half_pi]
  have hpi_ne : π ≠ 0 := pi_ne_zero
  have hval : (2 / π) * ((2 / π) ^ 3 * (π / 2) - 3 * (2 / π) ^ 2 + 3 * (2 / π) * (π / 4) - 2 / 3) =
      (2 / π) * (5 / 6 - 8 / π ^ 2) := by
    field_simp
    ring
  rw [hval]
  refine mul_pos (div_pos two_pos pi_pos) ?_
  have hpi_gt : (3.14 : ℝ) < π := pi_gt_d2
  have hpi_sq : (9.6 : ℝ) < π ^ 2 := by nlinarith
  have hdiv_lt : 8 / π ^ 2 < 5 / 6 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  linarith

/-- The second-half step density `Set.indicator (Icc (π / 2) π) (fun _ ↦ 2 / π)` is not antitone
on `[0, π]`. -/
theorem not_antitoneOn_indicator_half_pi_pi :
    ¬ AntitoneOn (indicator (Icc (π / 2) π) (fun _ ↦ (2 / π : ℝ))) (Icc 0 π) := by
  intro hanti
  have hle := hanti ⟨le_rfl, pi_pos.le⟩ ⟨pi_pos.le, le_rfl⟩ pi_pos.le
  have h0_not : (0 : ℝ) ∉ Icc (π / 2) π := fun h ↦ by linarith [pi_pos, h.1]
  have hpi_mem : π ∈ Icc (π / 2) π := ⟨by linarith [pi_pos], le_rfl⟩
  rw [indicator_of_notMem h0_not, indicator_of_mem hpi_mem] at hle
  have hpos : (0 : ℝ) < 2 / π := div_pos two_pos pi_pos
  linarith

/-- The second-half step density `Set.indicator (Icc (π / 2) π) (fun _ ↦ 2 / π)` is a
probability density on `[0, π]`. -/
theorem integral_indicator_half_pi_pi_eq_one :
    (∫ θ in (0 : ℝ)..π, indicator (Icc (π / 2) π) (fun _ ↦ (2 / π : ℝ)) θ) = 1 := by
  have h := integral_mul_indicator_half_pi_pi (fun _ ↦ (1 : ℝ))
    (continuous_const.intervalIntegrable _ _)
  simp only [one_mul, intervalIntegral.integral_const, smul_eq_mul] at h
  rw [h]
  have hpi : π ≠ 0 := pi_ne_zero
  field_simp
  ring

/-- Without antitonicity, the second-half step density
`Set.indicator (Icc (π / 2) π) (fun _ ↦ 2 / π)` has strictly negative cosine moment `-2 / π < 0`. -/
theorem integral_cos_mul_indicator_half_pi_pi_neg :
    (∫ θ in (0 : ℝ)..π, cos θ * indicator (Icc (π / 2) π) (fun _ ↦ (2 / π : ℝ)) θ) < 0 := by
  rw [integral_mul_indicator_half_pi_pi cos (continuous_cos.intervalIntegrable _ _)]
  simp only [integral_cos, sin_pi, sin_pi_div_two, zero_sub, mul_neg, mul_one]
  exact neg_lt_zero.mpr (div_pos two_pos pi_pos)

/-- **Sharpness counterexample without antitonicity**: the nonnegativity-preserving unit-mass
step density `Set.indicator (Icc (π / 2) π) (fun _ ↦ 2 / π)` fails antitonicity and yields
strictly negative cubic cosine skewness `< 0`. -/
theorem integral_sub_cos_cube_indicator_half_pi_pi_neg :
    (∫ θ in (0 : ℝ)..π,
      ((∫ t in (0 : ℝ)..π,
        cos t * indicator (Icc (π / 2) π) (fun _ ↦ (2 / π : ℝ)) t) - cos θ) ^ 3 *
        indicator (Icc (π / 2) π) (fun _ ↦ (2 / π : ℝ)) θ) < 0 := by
  set η : ℝ → ℝ := indicator (Icc (π / 2) π) (fun _ ↦ 2 / π)
  have hcBar : (∫ t in (0 : ℝ)..π, cos t * η t) = -(2 / π) := by
    rw [integral_mul_indicator_half_pi_pi cos (continuous_cos.intervalIntegrable _ _)]
    simp [integral_cos]
  rw [hcBar, integral_mul_indicator_half_pi_pi (fun θ ↦ (-(2 / π) - cos θ) ^ 3)
    (((continuous_const.sub continuous_cos).pow 3).intervalIntegrable _ _)]
  have hrefl : (∫ θ in (π / 2)..π, (-(2 / π) - cos θ) ^ 3) =
      -(∫ θ in (0 : ℝ)..(π / 2), (2 / π - cos θ) ^ 3) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (f := fun u ↦ -(2 / π - cos u) ^ 3) π (a := π / 2) (b := π)
    have hcongr : (∫ θ in (π / 2)..π, -(2 / π - cos (π - θ)) ^ 3) =
        ∫ θ in (π / 2)..π, (-(2 / π) - cos θ) ^ 3 := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [cos_pi_sub]
      ring
    rw [hcongr, sub_self, show π - π / 2 = π / 2 by ring, intervalIntegral.integral_neg] at hcomp
    exact hcomp
  rw [hrefl, mul_neg, neg_lt_zero]
  have hpos := integral_sub_cos_cube_indicator_zero_half_pi_pos
  have hcBar_pos : (∫ t in (0 : ℝ)..π,
      cos t * indicator (Icc 0 (π / 2)) (fun _ ↦ (2 / π : ℝ)) t) = 2 / π := by
    rw [integral_mul_indicator_zero_half_pi cos (continuous_cos.intervalIntegrable _ _)]
    simp [integral_cos]
  rw [hcBar_pos, integral_mul_indicator_zero_half_pi (fun θ ↦ (2 / π - cos θ) ^ 3)
    (((continuous_const.sub continuous_cos).pow 3).intervalIntegrable _ _)] at hpos
  exact hpos

end Witnesses

end PaperLib.Real
