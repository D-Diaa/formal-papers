module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.MeasureTheory.Integral.Entropy

import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Functional Entropy Calculus, Variational Duality, and Product Subadditivity

This module develops the functional entropy calculus for `MeasureTheory.Measure.entropy`
(`Ent_μ(g) = ∫ g log g dμ - (∫ g dμ) log (∫ g dμ)`) on general measurable spaces, bridging
`TauCeti.MeasureTheory.Integral.Entropy` with Mathlib's Kullback–Leibler divergence
`InformationTheory.klDiv` and `TauCeti`'s Donsker–Varadhan variational duality and finite product
measure machinery:

1. **Algebraic and measure-preserving calculus**: almost-everywhere congruence, vanishing on
   constants and Dirac point masses, positive scalar homogeneity on arbitrary measures, measure
   rescaling under `ℝ≥0` scalar multiplication, and transport along `AEMeasurable` pushforwards and
   `MeasurePreserving` maps.
2. **Pointwise Bregman defect and Rothaus–Holley–Stroock variational formula**: the scalar entropy
   defect `MeasureTheory.entropyDefect t x = x * log x - x * log t - x + t`, its exact rescaled
   `InformationTheory.klFun` identity, strict convexity, and the infimum characterization
   `μ.entropy g = ⨅ t : Set.Ioi (0 : ℝ), ∫ x, entropyDefect t.1 (g x) ∂μ`, yielding nonnegativity
   and the almost-everywhere constancy characterization of zero entropy.
3. **Kullback–Leibler bridge and Donsker–Varadhan duality**: exact identification of `μ.entropy g`
   with `InformationTheory.klDiv` of the tilted density measure `μ.withDensity (ofReal ∘ g)` (both
   for unit-mean and general positive-mean densities), the dual variational inequality
   `∫ g u dμ - (∫ g dμ) log (∫ exp u dμ) ≤ μ.entropy g`, its unit-partition specialization, and the
   exact supremum representation over bounded measurable test functions.
4. **Binary chain rule, convexity, and finite product tensorization**: slice integrability via
   Jensen's inequality on `x ↦ x * log x`, the exact conditional chain rule `entropy_prod_eq_add` on
   `μ.prod ν`, convexity of functional entropy under marginal averaging `entropy_integral_prod_le`,
   binary subadditivity `entropy_prod_le`, and finite product subadditivity `entropy_pi_le` over
   `Measure.pi μ` for arbitrary finite index types and dependent coordinate spaces.
5. **Nontrivial probability-space witnesses**: explicit probability measures and observables on
   `Bool` witnessing both `0 < μ.entropy g` (`log 2`) and `μ.entropy g = 0` on a `[Nontrivial]`
   carrier.

## Main declarations

* `MeasureTheory.Measure.entropy_congr_ae`, `MeasureTheory.Measure.entropy_const`,
  `MeasureTheory.Measure.entropy_function_const`, `MeasureTheory.Measure.entropy_dirac`,
  `MeasureTheory.Measure.entropy_const_mul`, `MeasureTheory.Measure.entropy_smul_measure`,
  `MeasureTheory.Measure.entropy_map_of_aestronglyMeasurable`,
  `MeasureTheory.MeasurePreserving.entropy_comp`: algebraic and functorial calculus of functional
  entropy.
* `MeasureTheory.entropyDefect`, `MeasureTheory.entropyDefect_def`,
  `MeasureTheory.entropyDefect_apply`, `MeasureTheory.entropyDefect_self`,
  `MeasureTheory.entropyDefect_zero_right`, `MeasureTheory.entropyDefect_eq_mul_klFun`,
  `MeasureTheory.entropyDefect_nonneg`, `MeasureTheory.entropyDefect_eq_zero_iff`,
  `MeasureTheory.continuous_entropyDefect`, `MeasureTheory.strictConvexOn_entropyDefect`,
  `MeasureTheory.convexOn_entropyDefect`: the scalar
  Bregman defect of `x ↦ x * log x` and its convexity and positivity properties.
* `MeasureTheory.Measure.integrable_entropyDefect`,
  `MeasureTheory.Measure.integral_entropyDefect_eq`,
  `MeasureTheory.Measure.entropy_le_integral_entropyDefect`,
  `MeasureTheory.Measure.entropy_eq_integral_entropyDefect`,
  `MeasureTheory.Measure.entropy_eq_integral_mul_klFun_of_pos`,
  `MeasureTheory.Measure.entropy_eq_integral_entropyDefect_of_pos`,
  `MeasureTheory.Measure.entropy_eq_iInf_integral_entropyDefect`,
  `MeasureTheory.Measure.entropy_nonneg`,
  `MeasureTheory.Measure.entropy_eq_zero_iff_ae_eq_integral`: Rothaus–Holley–Stroock variational
  characterization, nonnegativity, and zero-entropy rigidity.
* `MeasureTheory.Measure.klDiv_withDensity_eq_ofReal_entropy`,
  `MeasureTheory.Measure.ofReal_entropy_eq_mul_klDiv_withDensity`,
  `MeasureTheory.Measure.integral_mul_sub_mul_log_integral_exp_le_entropy`,
  `MeasureTheory.Measure.integral_mul_le_entropy_of_integral_exp_le_one`,
  `MeasureTheory.Measure.ofReal_entropy_eq_iSup_bounded_measurable`: Kullback–Leibler density
  identification and Donsker–Varadhan dual variational formula.
* `MeasureTheory.Measure.integrable_mul_log_integral_prod_right`,
  `MeasureTheory.Measure.integrable_entropy_prod_right`,
  `MeasureTheory.Measure.integrable_entropy_prod_left`,
  `MeasureTheory.Measure.entropy_prod_eq_add`,
  `MeasureTheory.Measure.entropy_integral_prod_le`,
  `MeasureTheory.Measure.entropy_prod_le`,
  `MeasureTheory.Measure.integrable_entropy_update_pi`,
  `MeasureTheory.Measure.entropy_pi_le`: binary chain rule, marginal convexity, binary
  subadditivity, and finite product subadditivity (tensorization) on `Measure.pi`.
* `MeasureTheory.Measure.fairCoinBool`, `MeasureTheory.Measure.fairCoinBool_def`,
  `MeasureTheory.Measure.fairCoinBool_apply`, `MeasureTheory.Measure.entropy_fairCoinBool_two_ite`,
  `MeasureTheory.Measure.entropy_fairCoinBool_pos`,
  `MeasureTheory.Measure.exists_entropy_pos_and_eq_zero`: `[Nontrivial]` probability-space
  witnesses for strictly positive and vanishing functional entropy.
-/

public section

open MeasureTheory Real InformationTheory Set
open scoped ENNReal NNReal

/-! ### Algebraic and measure-preserving calculus -/

namespace MeasureTheory

section Calculus

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

/-- Functional entropy respects `μ`-almost-everywhere equality of functions. -/
theorem Measure.entropy_congr_ae {f g : α → ℝ} (h : f =ᵐ[μ] g) :
    μ.entropy f = μ.entropy g := by
  have hlog : (fun x ↦ f x * log (f x)) =ᵐ[μ] fun x ↦ g x * log (g x) :=
    h.mono fun x hx ↦ by dsimp only; rw [hx]
  rw [Measure.entropy_def, Measure.entropy_def, integral_congr_ae hlog, integral_congr_ae h]

/-- Under a probability measure, the functional entropy of any constant function vanishes. -/
@[simp]
theorem Measure.entropy_const [IsProbabilityMeasure μ] (c : ℝ) :
    μ.entropy (fun _ ↦ c) = 0 := by
  rw [Measure.entropy_def]
  simp

/-- Under a probability measure, the functional entropy of `Function.const α c` vanishes. -/
@[simp, grind =]
theorem Measure.entropy_function_const [IsProbabilityMeasure μ] (c : ℝ) :
    μ.entropy (Function.const α c) = 0 :=
  Measure.entropy_const c

/-- With respect to a Dirac point mass on a `MeasurableSingletonClass` space, every real-valued
function has zero functional entropy. -/
@[simp, grind =]
theorem Measure.entropy_dirac [MeasurableSingletonClass α] (x₀ : α) (g : α → ℝ) :
    (Measure.dirac x₀).entropy g = 0 := by
  rw [Measure.entropy_def]
  simp

/-- Positive homogeneity of functional entropy: for any measure `μ`, any nonnegative scalar `0 ≤ c`,
and any `μ`-integrable `g` with `g * log g` integrable, scaling `g` by `c` scales `μ.entropy g` by
`c`. -/
theorem Measure.entropy_const_mul {g : α → ℝ} {c : ℝ} (hc : 0 ≤ c) (hg : Integrable g μ)
    (hglog : Integrable (fun x ↦ g x * log (g x)) μ) :
    μ.entropy (fun x ↦ c * g x) = c * μ.entropy g := by
  rcases hc.eq_or_lt with rfl | hc
  · simp
  · rw [Measure.entropy_def, Measure.entropy_def]
    have hmul : (fun x ↦ c * g x * log (c * g x)) =
        fun x ↦ c * (g x * log (g x)) + (c * log c) * g x := by
      ext x
      rcases eq_or_ne (g x) 0 with hgx | hgx
      · simp [hgx]
      · rw [log_mul hc.ne' hgx]
        ring
    simp_rw [hmul]
    rw [integral_add (hglog.const_mul c) (hg.const_mul (c * log c)),
      integral_const_mul, integral_const_mul, integral_const_mul]
    rcases eq_or_ne (∫ x, g x ∂μ) 0 with hm | hm
    · simp [hm]
    · rw [log_mul hc.ne' hm]
      ring

/-- Rescaling the reference measure `μ` by a nonnegative scalar `c : ℝ≥0` transforms functional
entropy according to `(c • μ).entropy g = c * μ.entropy g - (c * log c) * ∫ x, g x ∂μ`. -/
theorem Measure.entropy_smul_measure (c : ℝ≥0) (g : α → ℝ) :
    (c • μ).entropy g = c * μ.entropy g - (c * log c) * ∫ x, g x ∂μ := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [Measure.entropy_def, Measure.entropy_def, integral_smul_nnreal_measure,
      integral_smul_nnreal_measure]
    simp only [NNReal.smul_def, smul_eq_mul]
    rcases eq_or_ne (∫ x, g x ∂μ) 0 with hm | hm
    · simp [hm]
    · rw [log_mul (NNReal.coe_ne_zero.mpr hc) hm]
      ring

/-- Pushforward identity for functional entropy along an `AEMeasurable` map `φ : α → β` whenever
`g` and `y ↦ g y * log (g y)` are almost everywhere strongly measurable for `μ.map φ`. -/
theorem Measure.entropy_map_of_aestronglyMeasurable {φ : α → β} (hφ : AEMeasurable φ μ)
    {g : β → ℝ} (hg : AEStronglyMeasurable g (μ.map φ))
    (hglog : AEStronglyMeasurable (fun y ↦ g y * log (g y)) (μ.map φ)) :
    (μ.map φ).entropy g = μ.entropy (g ∘ φ) := by
  rw [Measure.entropy_def, Measure.entropy_def, integral_map hφ hglog, integral_map hφ hg]
  rfl

/-- Measure-preserving composition leaves functional entropy invariant whenever `g` and
`y ↦ g y * log (g y)` are almost everywhere strongly measurable with respect to the target measure
`ν`. -/
theorem MeasurePreserving.entropy_comp {φ : α → β} (hφ : MeasurePreserving φ μ ν)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν)
    (hglog : AEStronglyMeasurable (fun y ↦ g y * log (g y)) ν) :
    μ.entropy (g ∘ φ) = ν.entropy g := by
  rw [← hφ.map_eq] at hg hglog ⊢
  exact (Measure.entropy_map_of_aestronglyMeasurable hφ.measurable.aemeasurable hg hglog).symm

end Calculus

/-! ### Pointwise Bregman defect and Rothaus–Holley–Stroock variational formula -/

section EntropyDefect

/-- The scalar Bregman defect `entropyDefect t x = x * log x - x * log t - x + t` associated with
the convex generator `x ↦ x * log x` at reference slope `log t + 1` (with Mathlib's `0 * log 0 = 0`
convention). -/
noncomputable def entropyDefect (t x : ℝ) : ℝ :=
  x * log x - x * log t - x + t

/-- Function-level unfolding of `MeasureTheory.entropyDefect`. -/
theorem entropyDefect_def :
    entropyDefect = fun t x ↦ x * log x - x * log t - x + t := (rfl)

/-- Pointwise evaluation of `MeasureTheory.entropyDefect`. -/
@[grind =]
theorem entropyDefect_apply (t x : ℝ) :
    entropyDefect t x = x * log x - x * log t - x + t := (rfl)

/-- The scalar Bregman defect vanishes on the diagonal `x = t`. -/
@[simp, grind =]
theorem entropyDefect_self (t : ℝ) :
    entropyDefect t t = 0 := by
  simp [entropyDefect_apply]

/-- Evaluating the scalar Bregman defect at `x = 0` yields `t`. -/
@[simp, grind =]
theorem entropyDefect_zero_right (t : ℝ) :
    entropyDefect t 0 = t := by
  simp [entropyDefect_apply]

/-- For `0 < t`, the Bregman defect `entropyDefect t x` equals the perspective rescaling
`t * InformationTheory.klFun (x / t)` of the relative-entropy generator `klFun`. -/
theorem entropyDefect_eq_mul_klFun {t : ℝ} (ht : 0 < t) (x : ℝ) :
    entropyDefect t x = t * klFun (x / t) := by
  rw [entropyDefect_apply, klFun_apply]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [log_div hx ht.ne', mul_sub, mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ _ ht.ne']
    ring

/-- The scalar entropy defect `entropyDefect t x` is nonnegative for `0 < t` and `0 ≤ x`. -/
theorem entropyDefect_nonneg {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    0 ≤ entropyDefect t x := by
  rw [entropyDefect_eq_mul_klFun ht]
  exact mul_nonneg ht.le (klFun_nonneg (div_nonneg hx ht.le))

/-- For `0 < t` and `0 ≤ x`, the scalar entropy defect `entropyDefect t x` vanishes if and only if
`x = t`. -/
theorem entropyDefect_eq_zero_iff {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    entropyDefect t x = 0 ↔ x = t := by
  rw [entropyDefect_eq_mul_klFun ht, mul_eq_zero, or_iff_right ht.ne',
    klFun_eq_zero_iff (div_nonneg hx ht.le), div_eq_one_iff_eq ht.ne']

/-- For every parameter `t : ℝ`, `x ↦ entropyDefect t x` is continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_entropyDefect (t : ℝ) : Continuous (entropyDefect t) := by
  have heq : entropyDefect t = fun x ↦ x * log x - x * log t - x + t := by rfl
  rw [heq]
  fun_prop

/-- For every parameter `t : ℝ`, `entropyDefect t` is strictly convex on `[0, ∞)`. -/
theorem strictConvexOn_entropyDefect (t : ℝ) :
    StrictConvexOn ℝ (Ici 0) (entropyDefect t) := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [entropyDefect_apply, smul_eq_mul]
  have h := strictConvexOn_mul_log.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at h
  have haff : (a * x + b * y) * log t + (a * x + b * y) - t =
      a * (x * log t + x - t) + b * (y * log t + y - t) := by
    calc (a * x + b * y) * log t + (a * x + b * y) - t
        = (a * x + b * y) * log t + (a * x + b * y) - (a + b) * t := by rw [hab, one_mul]
      _ = a * (x * log t + x - t) + b * (y * log t + y - t) := by ring
  linarith

/-- For every parameter `t : ℝ` (in particular for `0 < t`), `entropyDefect t` is convex on
`[0, ∞)`. -/
theorem convexOn_entropyDefect (t : ℝ) :
    ConvexOn ℝ (Ici 0) (entropyDefect t) :=
  (strictConvexOn_entropyDefect t).convexOn

end EntropyDefect

namespace Measure

section RothausHolleyStroock

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {g : α → ℝ}

/-- On a probability space, if `g` and `x ↦ g x * log (g x)` are integrable, then
`x ↦ entropyDefect t (g x)` is integrable for every `t : ℝ`. -/
theorem integrable_entropyDefect (hg : Integrable g μ)
    (hglog : Integrable (fun x ↦ g x * log (g x)) μ) (t : ℝ) :
    Integrable (fun x ↦ entropyDefect t (g x)) μ := by
  simp_rw [entropyDefect_apply]
  exact ((hglog.sub (hg.mul_const (log t))).sub hg).add (integrable_const t)

/-- Closed-form expectation of `x ↦ entropyDefect t (g x)` under a probability measure `μ`. -/
theorem integral_entropyDefect_eq (hg : Integrable g μ)
    (hglog : Integrable (fun x ↦ g x * log (g x)) μ) (t : ℝ) :
    ∫ x, entropyDefect t (g x) ∂μ =
      ∫ x, g x * log (g x) ∂μ - (∫ x, g x ∂μ) * log t - ∫ x, g x ∂μ + t := by
  simp_rw [entropyDefect_apply]
  have h1 := integral_add ((hglog.sub (hg.mul_const (log t))).sub hg) (integrable_const t)
  have h2 := integral_sub (hglog.sub (hg.mul_const (log t))) hg
  have h3 := integral_sub hglog (hg.mul_const (log t))
  dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3
  rw [h1, h2, h3, integral_mul_const, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- For every `0 < t` and every `μ`-almost-everywhere nonnegative integrable `g` with `g * log g`
integrable, the functional entropy `μ.entropy g` is bounded above by the integrated defect
`∫ x, entropyDefect t (g x) ∂μ`. -/
theorem entropy_le_integral_entropyDefect (hg0 : 0 ≤ᵐ[μ] g) (hg : Integrable g μ)
    (hglog : Integrable (fun x ↦ g x * log (g x)) μ) {t : ℝ} (ht : 0 < t) :
    μ.entropy g ≤ ∫ x, entropyDefect t (g x) ∂μ := by
  rw [Measure.entropy_def, integral_entropyDefect_eq hg hglog t]
  have hm0 : 0 ≤ ∫ x, g x ∂μ := integral_nonneg_of_ae hg0
  rcases hm0.eq_or_lt with hm | hm
  · rw [← hm]
    linarith
  · have hlog := log_le_sub_one_of_pos (div_pos ht hm)
    rw [log_div ht.ne' hm.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hm.le
    have hdiv : (∫ x, g x ∂μ) * (t / ∫ x, g x ∂μ - 1) = t - ∫ x, g x ∂μ := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hm.ne']
    linarith

/-- Under a probability measure `μ`, the functional entropy `μ.entropy g` equals the integrated
Bregman defect evaluated at `t = ∫ y, g y ∂μ`. -/
theorem entropy_eq_integral_entropyDefect (hg : Integrable g μ)
    (hglog : Integrable (fun x ↦ g x * log (g x)) μ) :
    μ.entropy g = ∫ x, entropyDefect (∫ y, g y ∂μ) (g x) ∂μ := by
  rw [Measure.entropy_def, integral_entropyDefect_eq hg hglog]
  ring

/-- When `0 < ∫ x, g x ∂μ`, the functional entropy `μ.entropy g` equals the integrated rescaled
relative-entropy generator `∫ x, (∫ y, g y ∂μ) * klFun (g x / ∫ y, g y ∂μ) ∂μ` (attaining
`MeasureTheory.Measure.entropy_le_integral_entropyDefect` at `t = ∫ y, g y ∂μ > 0`). -/
theorem entropy_eq_integral_mul_klFun_of_pos (hg : Integrable g μ)
    (hglog : Integrable (fun x ↦ g x * log (g x)) μ) (hpos : 0 < ∫ x, g x ∂μ) :
    μ.entropy g = ∫ x, (∫ y, g y ∂μ) * klFun (g x / ∫ y, g y ∂μ) ∂μ := by
  rw [entropy_eq_integral_entropyDefect hg hglog]
  exact integral_congr_ae
    (Filter.Eventually.of_forall fun x ↦ entropyDefect_eq_mul_klFun hpos (g x))

/-- When `0 < ∫ x, g x ∂μ`, the positive parameter `t = ∫ y, g y ∂μ` attains equality in
`MeasureTheory.Measure.entropy_le_integral_entropyDefect`. -/
theorem entropy_eq_integral_entropyDefect_of_pos (hg : Integrable g μ)
    (hglog : Integrable (fun x ↦ g x * log (g x)) μ) (hpos : 0 < ∫ x, g x ∂μ) :
    μ.entropy g = ∫ x, entropyDefect (∫ y, g y ∂μ) (g x) ∂μ := by
  rw [entropy_eq_integral_mul_klFun_of_pos hg hglog hpos]
  exact integral_congr_ae
    (Filter.Eventually.of_forall fun x ↦ (entropyDefect_eq_mul_klFun hpos (g x)).symm)

/-- **Rothaus–Holley–Stroock variational formula**: for a `μ`-almost-everywhere nonnegative
integrable function `g` with `g * log g` integrable on a probability space, `μ.entropy g` is the
infimum over `t ∈ (0, ∞)` of `∫ x, entropyDefect t (g x) ∂μ`. -/
theorem entropy_eq_iInf_integral_entropyDefect (hg0 : 0 ≤ᵐ[μ] g) (hg : Integrable g μ)
    (hglog : Integrable (fun x ↦ g x * log (g x)) μ) :
    μ.entropy g = ⨅ t : Ioi (0 : ℝ), ∫ x, entropyDefect t.1 (g x) ∂μ := by
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩
  have hbdd : BddBelow (range fun t : Ioi (0 : ℝ) ↦ ∫ x, entropyDefect t.1 (g x) ∂μ) :=
    ⟨μ.entropy g, by rintro _ ⟨t, rfl⟩; exact entropy_le_integral_entropyDefect hg0 hg hglog t.2⟩
  refine le_antisymm (le_ciInf fun t ↦ entropy_le_integral_entropyDefect hg0 hg hglog t.2) ?_
  have hm0 : 0 ≤ ∫ x, g x ∂μ := integral_nonneg_of_ae hg0
  rcases hm0.eq_or_lt with hm | hm
  · have hg_ae0 : g =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hg0 hg).mp hm.symm
    have hglog0 : ∫ x, g x * log (g x) ∂μ = 0 :=
      integral_eq_zero_of_ae (hg_ae0.mono fun x hx ↦ by simp [hx])
    have hent0 : μ.entropy g = 0 := by
      rw [Measure.entropy_def, hglog0, ← hm]
      simp
    rw [hent0]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    refine (ciInf_le hbdd ⟨ε, hε⟩).trans ?_
    rw [integral_entropyDefect_eq hg hglog ε, hglog0, ← hm]
    linarith
  · exact (ciInf_le hbdd ⟨∫ x, g x ∂μ, hm⟩).trans_eq
      (entropy_eq_integral_entropyDefect hg hglog).symm

/-- **Nonnegativity of functional entropy** (Jensen's inequality for `x ↦ x * log x`): on a
probability space, every `μ`-almost-everywhere nonnegative integrable `g` with `g * log g`
integrable satisfies `0 ≤ μ.entropy g`. -/
theorem entropy_nonneg (hg0 : 0 ≤ᵐ[μ] g) (hg : Integrable g μ)
    (hglog : Integrable (fun x ↦ g x * log (g x)) μ) :
    0 ≤ μ.entropy g := by
  have hm0 : 0 ≤ ∫ x, g x ∂μ := integral_nonneg_of_ae hg0
  rcases hm0.eq_or_lt with hm | hm
  · have hg_ae0 : g =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hg0 hg).mp hm.symm
    have hglog0 : ∫ x, g x * log (g x) ∂μ = 0 :=
      integral_eq_zero_of_ae (hg_ae0.mono fun x hx ↦ by simp [hx])
    rw [Measure.entropy_def, hglog0, ← hm]
    simp
  · rw [entropy_eq_integral_entropyDefect hg hglog]
    exact integral_nonneg_of_ae (hg0.mono fun x hx ↦ entropyDefect_nonneg hm hx)

/-- **Zero-entropy rigidity**: for a `μ`-almost-everywhere nonnegative integrable `g` with
`g * log g` integrable on a probability space, `μ.entropy g = 0` if and only if `g` is `μ`-almost
everywhere equal to its expectation `∫ y, g y ∂μ`. -/
theorem entropy_eq_zero_iff_ae_eq_integral (hg0 : 0 ≤ᵐ[μ] g) (hg : Integrable g μ)
    (hglog : Integrable (fun x ↦ g x * log (g x)) μ) :
    μ.entropy g = 0 ↔ g =ᵐ[μ] fun _ ↦ ∫ y, g y ∂μ := by
  refine ⟨fun h0 ↦ ?_, fun hae ↦ ?_⟩
  · have hm0 : 0 ≤ ∫ y, g y ∂μ := integral_nonneg_of_ae hg0
    rcases hm0.eq_or_lt with hm | hm
    · have hg_ae0 : g =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hg0 hg).mp hm.symm
      exact hg_ae0.trans (Filter.Eventually.of_forall fun _ ↦ hm)
    · rw [entropy_eq_integral_entropyDefect hg hglog] at h0
      have hae_def : (fun x ↦ entropyDefect (∫ y, g y ∂μ) (g x)) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae
          (hg0.mono fun x hx ↦ entropyDefect_nonneg hm hx)
          (integrable_entropyDefect hg hglog (∫ y, g y ∂μ))).mp h0
      filter_upwards [hg0, hae_def] with x hx0 hxdef
      exact (entropyDefect_eq_zero_iff hm hx0).mp hxdef
  · rw [entropy_congr_ae hae, entropy_const]

end RothausHolleyStroock

/-! ### Kullback–Leibler bridge and Donsker–Varadhan variational duality -/

section VariationalDuality

private lemma integrable_div_mul_log_div {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} {m : ℝ} (hm : m ≠ 0) (hg : Integrable g μ)
    (hglog : Integrable (fun x ↦ g x * log (g x)) μ) :
    Integrable (fun x ↦ (g x / m) * log (g x / m)) μ := by
  have heq : (fun x ↦ (g x / m) * log (g x / m)) =
      fun x ↦ (g x * log (g x)) / m - (log m / m) * g x := by
    ext x
    rcases eq_or_ne (g x) 0 with hgx | hgx
    · simp [hgx]
    · rw [log_div hgx hm]
      ring
  rw [heq]
  exact (hglog.div_const m).sub (hg.const_mul _)

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {g u : α → ℝ}

/-- For a unit-mean `μ`-almost-everywhere nonnegative density `g` on a probability space with
`g * log g` integrable, the Kullback–Leibler divergence of `μ.withDensity (ofReal ∘ g)` with
respect to `μ` equals `ENNReal.ofReal (μ.entropy g)`. -/
theorem klDiv_withDensity_eq_ofReal_entropy (hg0 : 0 ≤ᵐ[μ] g) (hg : Integrable g μ)
    (hglog : Integrable (fun x ↦ g x * log (g x)) μ) (h1 : ∫ x, g x ∂μ = 1) :
    klDiv (μ.withDensity fun x ↦ ENNReal.ofReal (g x)) μ = ENNReal.ofReal (μ.entropy g) := by
  let ν : Measure α := μ.withDensity fun x ↦ ENNReal.ofReal (g x)
  have : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg hg0, h1, ENNReal.ofReal_one]⟩
  have hνμ : ν ≪ μ := withDensity_absolutelyContinuous μ _
  have hrn : (fun x ↦ (ν.rnDeriv μ x).toReal) =ᵐ[μ] g := by
    filter_upwards [Measure.rnDeriv_withDensity₀ μ hg.aemeasurable.ennreal_ofReal, hg0]
      with x hx hgx
    rw [hx, ENNReal.toReal_ofReal hgx]
  have hkl_rn : (fun x ↦ klFun (ν.rnDeriv μ x).toReal) =ᵐ[μ] fun x ↦ klFun (g x) :=
    hrn.mono fun _ hx ↦ congrArg klFun hx
  have hklf_int : Integrable (fun x ↦ klFun (g x)) μ :=
    (hglog.add (integrable_const 1)).sub hg
  have hllr_int : Integrable (llr ν μ) ν :=
    (integrable_klFun_rnDeriv_iff hνμ).mp (hklf_int.congr hkl_rn.symm)
  rw [klDiv_eq_integral_klFun, ite_eq_left ⟨hνμ, hllr_int⟩, integral_congr_ae hkl_rn]
  congr 1
  simp_rw [klFun_apply]
  have hsub := integral_sub (hglog.add (integrable_const (1 : ℝ))) hg
  have hadd := integral_add hglog (integrable_const (1 : ℝ))
  dsimp only [Pi.sub_apply, Pi.add_apply] at hsub hadd
  rw [hsub, hadd, integral_const, probReal_univ, smul_eq_mul, one_mul, h1,
    add_sub_cancel_right, Measure.entropy_def, h1, log_one, mul_zero, sub_zero]

/-- Normalized Kullback–Leibler bridge: when `0 < ∫ x, g x ∂μ`, `ENNReal.ofReal (μ.entropy g)` is
`(∫ g dμ)` times the relative entropy of the normalized probability measure
`μ.withDensity (fun x ↦ ENNReal.ofReal (g x / ∫ y, g y ∂μ))` with respect to `μ`. -/
theorem ofReal_entropy_eq_mul_klDiv_withDensity (hg0 : 0 ≤ᵐ[μ] g) (hg : Integrable g μ)
    (hglog : Integrable (fun x ↦ g x * log (g x)) μ) (hpos : 0 < ∫ x, g x ∂μ) :
    ENNReal.ofReal (μ.entropy g) =
      ENNReal.ofReal (∫ x, g x ∂μ) *
        klDiv (μ.withDensity fun x ↦ ENNReal.ofReal (g x / ∫ y, g y ∂μ)) μ := by
  set m := ∫ x, g x ∂μ
  have hgn0 : 0 ≤ᵐ[μ] fun x ↦ g x / m := hg0.mono fun x hx ↦ div_nonneg hx hpos.le
  have hgn : Integrable (fun x ↦ g x / m) μ := hg.div_const m
  have hgn_int : ∫ x, g x / m ∂μ = 1 := by rw [integral_div, div_self hpos.ne']
  have hgnlog : Integrable (fun x ↦ (g x / m) * log (g x / m)) μ :=
    integrable_div_mul_log_div hpos.ne' hg hglog
  have hscale : g = fun x ↦ m * (g x / m) := by
    ext x
    exact (mul_div_cancel₀ (g x) hpos.ne').symm
  have hent_eq : μ.entropy g = m * μ.entropy (fun x ↦ g x / m) := by
    conv_lhs => rw [hscale]
    exact entropy_const_mul hpos.le hgn hgnlog
  rw [hent_eq, ENNReal.ofReal_mul hpos.le,
    klDiv_withDensity_eq_ofReal_entropy hgn0 hgn hgnlog hgn_int]

/-- **Donsker–Varadhan variational lower bound for functional entropy**: for any `μ`-almost
everywhere nonnegative integrable `g` with `g * log g` integrable and any test function `u` with
`g * u` and `exp ∘ u` integrable on a probability space,
`∫ x, g x * u x ∂μ - (∫ x, g x ∂μ) * log (∫ x, exp (u x) ∂μ) ≤ μ.entropy g`. -/
theorem integral_mul_sub_mul_log_integral_exp_le_entropy (hg0 : 0 ≤ᵐ[μ] g) (hg : Integrable g μ)
    (hglog : Integrable (fun x ↦ g x * log (g x)) μ)
    (hgu : Integrable (fun x ↦ g x * u x) μ)
    (huexp : Integrable (fun x ↦ exp (u x)) μ) :
    ∫ x, g x * u x ∂μ - (∫ x, g x ∂μ) * log (∫ x, exp (u x) ∂μ) ≤ μ.entropy g := by
  have hm0 : 0 ≤ ∫ x, g x ∂μ := integral_nonneg_of_ae hg0
  rcases hm0.eq_or_lt with hm | hm
  · have hg_ae0 : g =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hg0 hg).mp hm.symm
    have hgu0 : ∫ x, g x * u x ∂μ = 0 :=
      integral_eq_zero_of_ae (hg_ae0.mono fun x hx ↦ by simp [hx])
    have hglog0 : ∫ x, g x * log (g x) ∂μ = 0 :=
      integral_eq_zero_of_ae (hg_ae0.mono fun x hx ↦ by simp [hx])
    rw [Measure.entropy_def, hgu0, hglog0, ← hm]
    simp
  · set Z := ∫ x, exp (u x) ∂μ
    have hZ : 0 < Z := integral_exp_pos huexp
    set m := ∫ x, g x ∂μ
    set v : α → ℝ := fun x ↦ u x - log Z + log m
    have hv_exp : (fun x ↦ exp (v x)) = fun x ↦ m * (exp (u x) / Z) := by
      ext x
      dsimp only [v]
      rw [exp_add, exp_sub, exp_log hZ, exp_log hm, mul_comm]
    have hexp_int : Integrable (fun x ↦ exp (v x)) μ := by
      rw [hv_exp]
      exact (huexp.div_const Z).const_mul m
    have hgv_eq : (fun x ↦ g x * v x) = fun x ↦ g x * u x + (log m - log Z) * g x := by
      ext x
      dsimp only [v]
      ring
    have hgv_int : Integrable (fun x ↦ g x * v x) μ := by
      rw [hgv_eq]
      exact hgu.add (hg.const_mul _)
    have hlow_int : Integrable (fun x ↦ g x * v x - (exp (v x) - 1)) μ :=
      hgv_int.sub (hexp_int.sub (integrable_const 1))
    have hup_int : Integrable (fun x ↦ klFun (g x)) μ :=
      (hglog.add (integrable_const 1)).sub hg
    have hmono := integral_mono_ae hlow_int hup_int
      (hg0.mono fun x hx ↦ TauCeti.mul_sub_exp_sub_one_le_klFun hx (v x))
    have hl1 := integral_sub hgv_int (hexp_int.sub (integrable_const 1))
    have hl2 := integral_sub hexp_int (integrable_const (1 : ℝ))
    dsimp only [Pi.sub_apply] at hl1 hl2
    rw [hl1, hl2, hv_exp, integral_const_mul, integral_div, div_self hZ.ne', mul_one,
      hgv_eq, integral_add hgu (hg.const_mul _), integral_const_mul] at hmono
    simp_rw [klFun_apply] at hmono
    have hr1 := integral_sub (hglog.add (integrable_const (1 : ℝ))) hg
    have hr2 := integral_add hglog (integrable_const (1 : ℝ))
    dsimp only [Pi.sub_apply, Pi.add_apply] at hr1 hr2
    rw [hr1, hr2] at hmono
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hmono
    rw [Measure.entropy_def]
    linarith

/-- **Entropy inequality under sub-unit exponential moment**: if `∫ x, exp (u x) ∂μ ≤ 1`, then
`∫ x, g x * u x ∂μ ≤ μ.entropy g` for every `μ`-almost-everywhere nonnegative integrable `g` with
`g * log g` and `g * u` integrable. -/
theorem integral_mul_le_entropy_of_integral_exp_le_one (hg0 : 0 ≤ᵐ[μ] g) (hg : Integrable g μ)
    (hglog : Integrable (fun x ↦ g x * log (g x)) μ)
    (hgu : Integrable (fun x ↦ g x * u x) μ)
    (huexp : Integrable (fun x ↦ exp (u x)) μ)
    (hle : ∫ x, exp (u x) ∂μ ≤ 1) :
    ∫ x, g x * u x ∂μ ≤ μ.entropy g := by
  have hdv := integral_mul_sub_mul_log_integral_exp_le_entropy hg0 hg hglog hgu huexp
  have hlog_nonpos : log (∫ x, exp (u x) ∂μ) ≤ 0 :=
    log_nonpos (integral_exp_pos huexp).le hle
  have hm_nonneg : 0 ≤ ∫ x, g x ∂μ := integral_nonneg_of_ae hg0
  have hterm_nonpos : (∫ x, g x ∂μ) * log (∫ x, exp (u x) ∂μ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hm_nonneg hlog_nonpos
  linarith

/-- **Donsker–Varadhan variational formula for functional entropy**: on an arbitrary probability
space, `ENNReal.ofReal (μ.entropy g)` is the supremum of
`ENNReal.ofReal (∫ g u dμ - (∫ g dμ) log (∫ exp u dμ))` over all bounded measurable functions
`u : α → ℝ`. -/
theorem ofReal_entropy_eq_iSup_bounded_measurable (hg0 : 0 ≤ᵐ[μ] g) (hg : Integrable g μ)
    (hglog : Integrable (fun x ↦ g x * log (g x)) μ) :
    ENNReal.ofReal (μ.entropy g) =
      ⨆ (u : α → ℝ) (_ : Measurable u) (_ : ∃ C, ∀ x, |u x| ≤ C),
        ENNReal.ofReal (∫ x, g x * u x ∂μ - (∫ x, g x ∂μ) * log (∫ x, exp (u x) ∂μ)) := by
  have hm0 : 0 ≤ ∫ x, g x ∂μ := integral_nonneg_of_ae hg0
  rcases hm0.eq_or_lt with hm | hm
  · have hg_ae0 : g =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hg0 hg).mp hm.symm
    have hglog0 : ∫ x, g x * log (g x) ∂μ = 0 :=
      integral_eq_zero_of_ae (hg_ae0.mono fun x hx ↦ by simp [hx])
    have hent0 : μ.entropy g = 0 := by
      rw [Measure.entropy_def, hglog0, ← hm]
      simp
    rw [hent0, ENNReal.ofReal_zero]
    refine le_antisymm bot_le (iSup₂_le fun u _ ↦ iSup_le fun _ ↦ ?_)
    have hgu0 : ∫ x, g x * u x ∂μ = 0 :=
      integral_eq_zero_of_ae (hg_ae0.mono fun x hx ↦ by simp [hx])
    rw [hgu0, ← hm, zero_mul, sub_zero, ENNReal.ofReal_zero]
  · set m := ∫ x, g x ∂μ
    have hgn0 : 0 ≤ᵐ[μ] fun x ↦ g x / m := hg0.mono fun x hx ↦ div_nonneg hx hm.le
    have hgn : Integrable (fun x ↦ g x / m) μ := hg.div_const m
    have hgn_int : ∫ x, g x / m ∂μ = 1 := by rw [integral_div, div_self hm.ne']
    let ν : Measure α := μ.withDensity fun x ↦ ENNReal.ofReal (g x / m)
    have : IsProbabilityMeasure ν := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hgn hgn0, hgn_int, ENNReal.ofReal_one]⟩
    rw [ofReal_entropy_eq_mul_klDiv_withDensity hg0 hg hglog hm,
      TauCeti.klDiv_eq_iSup_integral_sub_log_integral_exp (μ := ν) (ν := μ),
      ENNReal.mul_iSup]
    refine iSup_congr fun u ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun _ ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun _ ↦ ?_
    rw [← ENNReal.ofReal_mul hm.le]
    congr 1
    have hint_wd : ∫ x, u x ∂ν = (∫ x, g x * u x ∂μ) / m := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ hgn.aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      have hae : (fun x ↦ (ENNReal.ofReal (g x / m)).toReal • u x) =ᵐ[μ]
          fun x ↦ (g x * u x) / m := by
        filter_upwards [hgn0] with x hx
        rw [ENNReal.toReal_ofReal hx, smul_eq_mul, div_mul_eq_mul_div]
      rw [integral_congr_ae hae, integral_div]
    rw [hint_wd]
    field_simp

end VariationalDuality

/-! ### Binary chain rule, convexity, and finite product subadditivity -/

section ProductSubadditivity

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {g : α × β → ℝ}

/-- If a nonnegative function `g : α × β → ℝ` on a product of probability spaces satisfies
`Integrable g (μ.prod ν)` and `Integrable (g * log g) (μ.prod ν)`, then `x ↦ G x * log (G x)` is
`μ`-integrable for the marginal average `G x = ∫ y, g (x, y) ∂ν`. -/
theorem integrable_mul_log_integral_prod_right (hg_nonneg : ∀ p, 0 ≤ g p)
    (hg : Integrable g (μ.prod ν))
    (hglog : Integrable (fun p ↦ g p * log (g p)) (μ.prod ν)) :
    Integrable (fun x ↦ (∫ y, g (x, y) ∂ν) * log (∫ y, g (x, y) ∂ν)) μ := by
  have hG_int : Integrable (fun x ↦ ∫ y, g (x, y) ∂ν) μ := hg.integral_prod_left
  have hlow : ∀ x, (∫ y, g (x, y) ∂ν) - 1 ≤ (∫ y, g (x, y) ∂ν) * log (∫ y, g (x, y) ∂ν) :=
    fun x ↦ self_sub_one_le_mul_log (integral_nonneg fun y ↦ hg_nonneg (x, y))
  have hup : ∀ᵐ x ∂μ,
      (∫ y, g (x, y) ∂ν) * log (∫ y, g (x, y) ∂ν) ≤ ∫ y, g (x, y) * log (g (x, y)) ∂ν := by
    filter_upwards [hg.prod_right_ae, hglog.prod_right_ae] with x hxg hxglog
    exact convexOn_mul_log.map_integral_le continuous_mul_log.continuousOn isClosed_Ici
      (Filter.Eventually.of_forall fun y ↦ hg_nonneg (x, y)) hxg hxglog
  exact integrable_of_le_of_le
    (continuous_mul_log.comp_aestronglyMeasurable hG_int.aestronglyMeasurable)
    (Filter.Eventually.of_forall hlow) hup (hG_int.sub (integrable_const 1))
    hglog.integral_prod_left

/-- Right-slice entropy `x ↦ ν.entropy (fun y ↦ g (x, y))` is `μ`-integrable for any nonnegative
`g : α × β → ℝ` with `g` and `g * log g` integrable on `μ.prod ν`. -/
theorem integrable_entropy_prod_right (hg_nonneg : ∀ p, 0 ≤ g p)
    (hg : Integrable g (μ.prod ν))
    (hglog : Integrable (fun p ↦ g p * log (g p)) (μ.prod ν)) :
    Integrable (fun x ↦ ν.entropy (fun y ↦ g (x, y))) μ := by
  simp_rw [Measure.entropy_def]
  exact hglog.integral_prod_left.sub (integrable_mul_log_integral_prod_right hg_nonneg hg hglog)

/-- Left-slice entropy `y ↦ μ.entropy (fun x ↦ g (x, y))` is `ν`-integrable for any nonnegative
`g : α × β → ℝ` with `g` and `g * log g` integrable on `μ.prod ν`. -/
theorem integrable_entropy_prod_left (hg_nonneg : ∀ p, 0 ≤ g p)
    (hg : Integrable g (μ.prod ν))
    (hglog : Integrable (fun p ↦ g p * log (g p)) (μ.prod ν)) :
    Integrable (fun y ↦ μ.entropy (fun x ↦ g (x, y))) ν := by
  have hswap := Measure.measurePreserving_swap (μ := ν) (ν := μ)
  exact integrable_entropy_prod_right (fun p ↦ hg_nonneg p.swap)
    (hswap.integrable_comp_of_integrable hg)
    (hswap.integrable_comp_of_integrable hglog)

/-- **Conditional chain rule for functional entropy on a binary product**: the entropy of `g` under
`μ.prod ν` decomposes as the `μ`-expectation of the conditional `ν`-slice entropies plus the
`μ`-entropy of the `ν`-marginal expectation `x ↦ ∫ y, g (x, y) ∂ν`. -/
theorem entropy_prod_eq_add (hg_nonneg : ∀ p, 0 ≤ g p)
    (hg : Integrable g (μ.prod ν))
    (hglog : Integrable (fun p ↦ g p * log (g p)) (μ.prod ν)) :
    (μ.prod ν).entropy g =
      (∫ x, ν.entropy (fun y ↦ g (x, y)) ∂μ) + μ.entropy (fun x ↦ ∫ y, g (x, y) ∂ν) := by
  have h1 : Integrable (fun x ↦ ∫ y, g (x, y) * log (g (x, y)) ∂ν) μ :=
    hglog.integral_prod_left
  have h2 : Integrable (fun x ↦ (∫ y, g (x, y) ∂ν) * log (∫ y, g (x, y) ∂ν)) μ :=
    integrable_mul_log_integral_prod_right hg_nonneg hg hglog
  simp_rw [Measure.entropy_def]
  have hsub : (∫ x, (∫ y, g (x, y) * log (g (x, y)) ∂ν) -
      (∫ y, g (x, y) ∂ν) * log (∫ y, g (x, y) ∂ν) ∂μ) =
      (∫ x, ∫ y, g (x, y) * log (g (x, y)) ∂ν ∂μ) -
      ∫ x, (∫ y, g (x, y) ∂ν) * log (∫ y, g (x, y) ∂ν) ∂μ :=
    integral_sub h1 h2
  rw [hsub, ← integral_prod _ hglog, ← integral_prod _ hg]
  ring

/-- **Convexity of functional entropy under marginal averaging**: on a product of probability
spaces, the `μ`-entropy of `x ↦ ∫ y, g (x, y) ∂ν` is bounded above by the `ν`-average of the
slice entropies `y ↦ μ.entropy (fun x ↦ g (x, y))`. -/
theorem entropy_integral_prod_le (hg_nonneg : ∀ p, 0 ≤ g p)
    (hg : Integrable g (μ.prod ν))
    (hglog : Integrable (fun p ↦ g p * log (g p)) (μ.prod ν)) :
    μ.entropy (fun x ↦ ∫ y, g (x, y) ∂ν) ≤ ∫ y, μ.entropy (fun x ↦ g (x, y)) ∂ν := by
  set G : α → ℝ := fun x ↦ ∫ y, g (x, y) ∂ν
  have hG0 : ∀ x, 0 ≤ G x := fun x ↦ integral_nonneg fun y ↦ hg_nonneg (x, y)
  have hG_int : Integrable G μ := hg.integral_prod_left
  have hGlog_int : Integrable (fun x ↦ G x * log (G x)) μ :=
    integrable_mul_log_integral_prod_right hg_nonneg hg hglog
  have hswap := Measure.measurePreserving_swap (μ := ν) (ν := μ)
  have hg_swap : Integrable (fun p : β × α ↦ g (p.2, p.1)) (ν.prod μ) :=
    hswap.integrable_comp_of_integrable hg
  have hglog_swap : Integrable (fun p : β × α ↦ g (p.2, p.1) * log (g (p.2, p.1))) (ν.prod μ) :=
    hswap.integrable_comp_of_integrable hglog
  have hent_int : Integrable (fun y ↦ μ.entropy (fun x ↦ g (x, y))) ν :=
    integrable_entropy_prod_left hg_nonneg hg hglog
  have hent_rhs_nn : 0 ≤ ∫ y, μ.entropy (fun x ↦ g (x, y)) ∂ν := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hg_swap.prod_right_ae, hglog_swap.prod_right_ae] with y hyg hyglog
    exact entropy_nonneg (Filter.Eventually.of_forall fun x ↦ hg_nonneg (x, y)) hyg hyglog
  rw [← ENNReal.ofReal_le_ofReal_iff hent_rhs_nn,
    ofReal_entropy_eq_iSup_bounded_measurable (Filter.Eventually.of_forall hG0) hG_int hGlog_int]
  refine iSup₂_le fun u hu ↦ iSup_le fun ⟨C, hC⟩ ↦ ENNReal.ofReal_le_ofReal ?_
  have huexp : Integrable (fun x ↦ exp (u x)) μ :=
    (integrable_const (exp C)).mono' hu.exp.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        exact exp_le_exp.mpr (le_of_abs_le (hC x)))
  have hgu_prod : Integrable (fun p : α × β ↦ g p * u p.1) (μ.prod ν) :=
    (hg.const_mul |C|).mono'
      (hg.aestronglyMeasurable.mul (hu.comp measurable_fst).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nonneg p), mul_comm]
        exact mul_le_mul_of_nonneg_right ((hC p.1).trans (le_abs_self C)) (hg_nonneg p))
  have hgu_swap : Integrable (fun p : β × α ↦ g (p.2, p.1) * u p.2) (ν.prod μ) :=
    hswap.integrable_comp_of_integrable hgu_prod
  have hGu_eq : ∫ x, G x * u x ∂μ = ∫ y, ∫ x, g (x, y) * u x ∂μ ∂ν := by
    have h1 : ∫ x, G x * u x ∂μ = ∫ x, ∫ y, g (x, y) * u x ∂ν ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (integral_mul_const _ _).symm)
    rw [h1, ← integral_prod _ hgu_prod, integral_prod_symm _ hgu_prod]
  have hG_mean : ∫ x, G x ∂μ = ∫ y, ∫ x, g (x, y) ∂μ ∂ν := by
    rw [← integral_prod _ hg, integral_prod_symm _ hg]
  rw [hGu_eq, hG_mean]
  have hslice_dv : ∀ᵐ y ∂ν,
      (∫ x, g (x, y) * u x ∂μ) - (∫ x, g (x, y) ∂μ) * log (∫ x, exp (u x) ∂μ) ≤
        μ.entropy (fun x ↦ g (x, y)) := by
    filter_upwards [hg_swap.prod_right_ae, hglog_swap.prod_right_ae, hgu_swap.prod_right_ae]
      with y hyg hyglog hygu
    exact integral_mul_sub_mul_log_integral_exp_le_entropy
      (Filter.Eventually.of_forall fun x ↦ hg_nonneg (x, y)) hyg hyglog hygu huexp
  have hi1 : Integrable (fun y ↦ ∫ x, g (x, y) * u x ∂μ) ν := hgu_swap.integral_prod_left
  have hi2 : Integrable (fun y ↦ ∫ x, g (x, y) ∂μ) ν := hg_swap.integral_prod_left
  have hmono := integral_mono_ae (hi1.sub (hi2.mul_const _)) hent_int hslice_dv
  dsimp only [Pi.sub_apply] at hmono
  rwa [integral_sub hi1 (hi2.mul_const (log (∫ x, exp (u x) ∂μ))), integral_mul_const] at hmono

/-- **Subadditivity of functional entropy on a binary product**: for any nonnegative `g : α × β → ℝ`
with `g` and `g * log g` integrable under `μ.prod ν`,
`(μ.prod ν).entropy g ≤ ∫ x, ν.entropy (g (x, ·)) ∂μ + ∫ y, μ.entropy (g (·, y)) ∂ν`. -/
theorem entropy_prod_le (hg_nonneg : ∀ p, 0 ≤ g p)
    (hg : Integrable g (μ.prod ν))
    (hglog : Integrable (fun p ↦ g p * log (g p)) (μ.prod ν)) :
    (μ.prod ν).entropy g ≤
      (∫ x, ν.entropy (fun y ↦ g (x, y)) ∂μ) + ∫ y, μ.entropy (fun x ↦ g (x, y)) ∂ν := by
  rw [entropy_prod_eq_add hg_nonneg hg hglog]
  gcongr
  exact entropy_integral_prod_le hg_nonneg hg hglog

end ProductSubadditivity

section FiniteProductTensorization

universe u

/-- For any nonnegative function `g` on a finite product of probability spaces with `g` and
`g * log g` integrable under `Measure.pi μ`, the single-coordinate conditional entropy
`x ↦ (μ i).entropy (fun y ↦ g (Function.update x i y))` is integrable under `Measure.pi μ`. -/
theorem integrable_entropy_update_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type u}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {g : (∀ i, α i) → ℝ} (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg : Integrable g (Measure.pi μ))
    (hglog : Integrable (fun x ↦ g x * log (g x)) (Measure.pi μ)) (i : ι) :
    Integrable (fun x ↦ (μ i).entropy (fun y ↦ g (Function.update x i y))) (Measure.pi μ) := by
  have hmp := TauCeti.measurePreserving_update_prod_pi μ i
  exact integrable_entropy_prod_right (fun _ ↦ hg_nonneg _)
    (hmp.integrable_comp_of_integrable hg)
    (hmp.integrable_comp_of_integrable hglog)

private theorem entropy_pi_zero {α : Fin 0 → Type u} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] {g : (∀ i, α i) → ℝ} :
    (Measure.pi μ).entropy g ≤
      ∑ i, ∫ x, (μ i).entropy (fun y ↦ g (Function.update x i y)) ∂Measure.pi μ := by
  have hconst : g = fun _ ↦ g default := funext fun x ↦ congrArg g (Subsingleton.elim x default)
  rw [hconst, entropy_const]
  simp

private theorem entropy_pi_fin :
    ∀ {n : ℕ} {α : Fin n → Type u} [∀ i, MeasurableSpace (α i)]
      (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] {g : (∀ i, α i) → ℝ},
      (∀ x, 0 ≤ g x) → Integrable g (Measure.pi μ) →
      Integrable (fun x ↦ g x * log (g x)) (Measure.pi μ) →
      (Measure.pi μ).entropy g ≤
        ∑ i, ∫ x, (μ i).entropy (fun y ↦ g (Function.update x i y)) ∂Measure.pi μ
  | 0, _, _, μ, _, _, _, _, _ => entropy_pi_zero μ
  | n + 1, α, _, μ, _, g, hg_nonneg, hg, hglog => by
      let e := MeasurableEquiv.piFinSuccAbove α 0
      let μ' : ∀ j : Fin n, Measure (α (Fin.succAbove 0 j)) := fun j ↦ μ (Fin.succAbove 0 j)
      have mp : MeasurePreserving e (Measure.pi μ) ((μ 0).prod (Measure.pi μ')) :=
        measurePreserving_piFinSuccAbove μ 0
      have mps : MeasurePreserving e.symm ((μ 0).prod (Measure.pi μ')) (Measure.pi μ) :=
        mp.symm e
      let F : α 0 × (∀ j : Fin n, α (Fin.succAbove 0 j)) → ℝ := fun p ↦ g (e.symm p)
      have hF0 : ∀ p, 0 ≤ F p := fun p ↦ hg_nonneg (e.symm p)
      have hF_int : Integrable F ((μ 0).prod (Measure.pi μ')) :=
        mps.integrable_comp_of_integrable hg
      have hFlog_int : Integrable (fun p ↦ F p * log (F p)) ((μ 0).prod (Measure.pi μ')) :=
        mps.integrable_comp_of_integrable hglog
      let G : Fin (n + 1) → (∀ i, α i) → ℝ :=
        fun i x ↦ (μ i).entropy (fun y ↦ g (Function.update x i y))
      have hG_int : ∀ i, Integrable (G i) (Measure.pi μ) :=
        fun i ↦ integrable_entropy_update_pi μ hg_nonneg hg hglog i
      have hGp_int : ∀ i, Integrable (fun p ↦ G i (e.symm p)) ((μ 0).prod (Measure.pi μ')) :=
        fun i ↦ mps.integrable_comp_of_integrable (hG_int i)
      have hent_eq : (Measure.pi μ).entropy g = ((μ 0).prod (Measure.pi μ')).entropy F := by
        rw [Measure.entropy_def, Measure.entropy_def,
          ← mps.integral_comp' (f := e.symm) g,
          ← mps.integral_comp' (f := e.symm) (fun x ↦ g x * log (g x))]
      have hG_succ : ∀ (j : Fin n) (a : α 0) (w : ∀ j, α (Fin.succAbove 0 j)),
          (μ' j).entropy (fun y ↦ F (a, Function.update w j y)) =
            G (Fin.succAbove 0 j) (e.symm (a, w)) := by
        intro j a w
        simp only [F, G, μ', e, MeasurableEquiv.piFinSuccAbove_symm_apply,
          Fin.insertNthEquiv_apply, Fin.insertNth_update]
      have hG_zero : ∀ (a : α 0) (w : ∀ j, α (Fin.succAbove 0 j)),
          (μ 0).entropy (fun y ↦ F (y, w)) = G 0 (e.symm (a, w)) := by
        intro a w
        simp only [F, G, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
          Fin.insertNthEquiv_apply, Fin.update_insertNth]
      have h1 : (∫ a, (Measure.pi μ').entropy (fun w ↦ F (a, w)) ∂μ 0) ≤
          ∑ j : Fin n, ∫ x, G (Fin.succAbove 0 j) x ∂Measure.pi μ := by
        have hslice_le : ∀ᵐ a ∂μ 0,
            (Measure.pi μ').entropy (fun w ↦ F (a, w)) ≤
              ∑ j : Fin n, ∫ w, G (Fin.succAbove 0 j) (e.symm (a, w)) ∂Measure.pi μ' := by
          filter_upwards [hF_int.prod_right_ae, hFlog_int.prod_right_ae] with a haF haFlog
          have hih := entropy_pi_fin μ' (fun w ↦ hF0 (a, w)) haF haFlog
          simpa only [hG_succ] using hih
        have hint_lhs : Integrable (fun a ↦ (Measure.pi μ').entropy (fun w ↦ F (a, w))) (μ 0) :=
          integrable_entropy_prod_right hF0 hF_int hFlog_int
        have hint_rhs : Integrable
            (fun a ↦ ∑ j : Fin n, ∫ w, G (Fin.succAbove 0 j) (e.symm (a, w)) ∂Measure.pi μ')
            (μ 0) :=
          integrable_finsetSum _ fun j _ ↦ (hGp_int (Fin.succAbove 0 j)).integral_prod_left
        calc (∫ a, (Measure.pi μ').entropy (fun w ↦ F (a, w)) ∂μ 0)
            ≤ ∫ a, ∑ j : Fin n, ∫ w, G (Fin.succAbove 0 j) (e.symm (a, w)) ∂Measure.pi μ' ∂μ 0 :=
              integral_mono_ae hint_lhs hint_rhs hslice_le
          _ = ∑ j : Fin n, ∫ a, ∫ w, G (Fin.succAbove 0 j) (e.symm (a, w)) ∂Measure.pi μ' ∂μ 0 :=
              integral_finsetSum _ fun j _ ↦ (hGp_int (Fin.succAbove 0 j)).integral_prod_left
          _ = ∑ j : Fin n, ∫ x, G (Fin.succAbove 0 j) x ∂Measure.pi μ := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← integral_prod _ (hGp_int (Fin.succAbove 0 j)),
                mps.integral_comp' (f := e.symm) (G (Fin.succAbove 0 j))]
      have h2 : (∫ w, (μ 0).entropy (fun a ↦ F (a, w)) ∂Measure.pi μ') =
          ∫ x, G 0 x ∂Measure.pi μ := by
        rw [← mps.integral_comp' (f := e.symm) (G 0), integral_prod_symm _ (hGp_int 0)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
        dsimp only
        have hconst : (fun a ↦ G 0 (e.symm (a, w))) =
            fun _ ↦ (μ 0).entropy (fun y ↦ F (y, w)) :=
          funext fun a ↦ (hG_zero a w).symm
        rw [hconst, integral_const, probReal_univ, smul_eq_mul, one_mul]
      calc (Measure.pi μ).entropy g
          = ((μ 0).prod (Measure.pi μ')).entropy F := hent_eq
        _ ≤ (∫ a, (Measure.pi μ').entropy (fun w ↦ F (a, w)) ∂μ 0) +
              ∫ w, (μ 0).entropy (fun a ↦ F (a, w)) ∂Measure.pi μ' :=
            entropy_prod_le hF0 hF_int hFlog_int
        _ ≤ (∑ j : Fin n, ∫ x, G (Fin.succAbove 0 j) x ∂Measure.pi μ) +
              ∫ x, G 0 x ∂Measure.pi μ := add_le_add h1 h2.le
        _ = ∑ i, ∫ x, G i x ∂Measure.pi μ := by rw [Fin.sum_univ_succAbove _ 0, add_comm]

/-- **Tensorization (finite product subadditivity) of functional entropy**: for any finite family
of probability measures `μ : ∀ i, Measure (α i)` and any nonnegative `g : (∀ i, α i) → ℝ` with `g`
and `g * log g` integrable under `Measure.pi μ`, the product entropy `(Measure.pi μ).entropy g` is
at most the sum over coordinates `i` of the expected conditional slice entropies
`∫ x, (μ i).entropy (fun y ↦ g (Function.update x i y)) ∂Measure.pi μ`. -/
theorem entropy_pi_le {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type u}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {g : (∀ i, α i) → ℝ} (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg : Integrable g (Measure.pi μ))
    (hglog : Integrable (fun x ↦ g x * log (g x)) (Measure.pi μ)) :
    (Measure.pi μ).entropy g ≤
      ∑ i, ∫ x, (μ i).entropy (fun y ↦ g (Function.update x i y)) ∂Measure.pi μ := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let Φ := MeasurableEquiv.piCongrLeft α e
  let μ' : ∀ k : Fin (Fintype.card ι), Measure (α (e k)) := fun k ↦ μ (e k)
  have mp : MeasurePreserving Φ (Measure.pi μ') (Measure.pi μ) :=
    measurePreserving_piCongrLeft μ e
  have hupd : ∀ (k : Fin (Fintype.card ι)) (y : ∀ k, α (e k)) (v : α (e k)),
      Φ (Function.update y k v) = Function.update (Φ y) (e k) v := by
    intro k y v
    simpa [Φ, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft] using
      Function.piCongrLeft'_symm_update α e.symm y k v
  have hent_eq : (Measure.pi μ).entropy g = (Measure.pi μ').entropy (fun y ↦ g (Φ y)) := by
    rw [Measure.entropy_def, Measure.entropy_def,
      ← mp.integral_comp' (f := Φ) g,
      ← mp.integral_comp' (f := Φ) (fun x ↦ g x * log (g x))]
  have hterm : ∀ k : Fin (Fintype.card ι),
      ∫ y, (μ (e k)).entropy (fun v ↦ g (Φ (Function.update y k v))) ∂Measure.pi μ' =
        ∫ x, (μ (e k)).entropy (fun v ↦ g (Function.update x (e k) v)) ∂Measure.pi μ := by
    intro k
    simp_rw [hupd]
    exact mp.integral_comp' (f := Φ)
      (fun x ↦ (μ (e k)).entropy (fun v ↦ g (Function.update x (e k) v)))
  calc (Measure.pi μ).entropy g
      = (Measure.pi μ').entropy (fun y ↦ g (Φ y)) := hent_eq
    _ ≤ ∑ k, ∫ y, (μ (e k)).entropy (fun v ↦ g (Φ (Function.update y k v))) ∂Measure.pi μ' :=
        entropy_pi_fin μ' (fun y ↦ hg_nonneg (Φ y))
          (mp.integrable_comp_of_integrable hg)
          (mp.integrable_comp_of_integrable hglog)
    _ = ∑ k, ∫ x, (μ (e k)).entropy (fun v ↦ g (Function.update x (e k) v)) ∂Measure.pi μ :=
        Finset.sum_congr rfl fun k _ ↦ hterm k
    _ = ∑ i, ∫ x, (μ i).entropy (fun y ↦ g (Function.update x i y)) ∂Measure.pi μ :=
        Equiv.sum_comp e fun i ↦
          ∫ x, (μ i).entropy (fun y ↦ g (Function.update x i y)) ∂Measure.pi μ

end FiniteProductTensorization

/-! ### Domain-authentic `[Nontrivial]` probability-space witnesses -/

section Witnesses

/-- The symmetric fair-coin probability measure `(1 / 2) • δ_true + (1 / 2) • δ_false` on `Bool`. -/
noncomputable def fairCoinBool : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

/-- Definitional unfolding of `MeasureTheory.Measure.fairCoinBool`. -/
theorem fairCoinBool_def :
    fairCoinBool =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false := (rfl)

/-- Evaluation of `fairCoinBool` on a set `s : Set Bool`. -/
@[simp, grind =]
theorem fairCoinBool_apply (s : Set Bool) :
    fairCoinBool s =
      (2⁻¹ : ℝ≥0∞) * Measure.dirac true s + (2⁻¹ : ℝ≥0∞) * Measure.dirac false s := by
  simp [fairCoinBool_def]

/-- `MeasureTheory.Measure.fairCoinBool` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureFairCoinBool : IsProbabilityMeasure fairCoinBool := ⟨by
  simp only [Bool.univ_eq, fairCoinBool_apply, MeasurableSpace.measurableSet_top,
    Measure.dirac_apply', mem_insert_iff, Bool.true_eq_false, mem_singleton_iff, or_true,
    indicator_of_mem, Pi.one_apply, mul_one, Bool.false_eq_true, or_false]
  exact ENNReal.inv_two_add_inv_two⟩

/-- Under `fairCoinBool`, the two-point density `b ↦ if b then 2 else 0` has exact functional
entropy `Real.log 2`. -/
@[simp, grind =]
theorem entropy_fairCoinBool_two_ite :
    fairCoinBool.entropy (fun b ↦ if b then (2 : ℝ) else 0) = log 2 := by
  have hint1 : Integrable (fun b : Bool ↦ if b then (2 : ℝ) else 0) fairCoinBool :=
    Integrable.of_finite
  have hint2 : Integrable (fun b : Bool ↦ (if b then (2 : ℝ) else 0) *
      log (if b then (2 : ℝ) else 0)) fairCoinBool := Integrable.of_finite
  rw [Measure.entropy_def, integral_fintype hint2, integral_fintype hint1]
  simp [fairCoinBool_def, measureReal_def]

/-- Under `fairCoinBool`, the two-point density `b ↦ if b then 2 else 0` has strictly positive
functional entropy. -/
theorem entropy_fairCoinBool_pos :
    0 < fairCoinBool.entropy (fun b ↦ if b then (2 : ℝ) else 0) := by
  rw [entropy_fairCoinBool_two_ite]
  exact log_pos one_lt_two

/-- Explicit nontrivial probability-space witness on `Bool` exhibiting nonnegative integrable
functions `gPos` and `gZero` on the same `[Nontrivial]` probability space `(Bool, fairCoinBool)`
with `0 < fairCoinBool.entropy gPos` and `fairCoinBool.entropy gZero = 0` (with positive mean). -/
theorem exists_entropy_pos_and_eq_zero :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (gPos gZero : Ω → ℝ),
      (∀ ω, 0 ≤ gPos ω) ∧ (∀ ω, 0 < gZero ω) ∧
        0 < μ.entropy gPos ∧ μ.entropy gZero = 0 :=
  ⟨Bool, inferInstance, inferInstance, fairCoinBool, inferInstance,
    fun b ↦ if b then 2 else 0, fun _ ↦ 1,
    fun b ↦ by cases b <;> norm_num,
    fun _ ↦ zero_lt_one,
    entropy_fairCoinBool_pos,
    entropy_const 1⟩

end Witnesses

end Measure

end MeasureTheory
