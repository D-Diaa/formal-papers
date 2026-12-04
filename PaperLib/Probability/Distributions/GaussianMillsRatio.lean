module

public import PaperLib.Probability.GaussianTail.LogConcavity
public import PaperLib.Probability.GaussianTail.MillsRatio
public import PaperLib.Probability.GaussianTail.SzarekWerner
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import PaperLib.Probability.Distributions.RectifiedGaussian.Univariate
import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.HasLaw

/-!
# Gaussian Inverse Mills Ratio and Truncated Normal Conditional Expectations

This module builds on the canonical standard Gaussian Mills ratio `ProbabilityTheory.millsRatio`
(`PaperLib.Probability.GaussianTail.MillsRatio`) to define the inverse Mills ratio
`ProbabilityTheory.invMillsRatio` (`λ(z) = φ(z) / (1 - Φ(z))`), establish its reciprocity with
`millsRatio`, derivative ODE `λ'(z) = λ(z)(λ(z) - z)`, strict monotonicity, lower bound
`z < λ(z)`, boundary asymptotics (`M(z) → +∞`, `λ(z) → 0` as `z → -∞`, `λ(z) → +∞` as `z → +∞`),
and closed-form upper-tail conditional expectations of univariate Gaussian laws
(`∫ x ≥ c, x dP = μ + σ * invMillsRatio ((c - μ) / σ)`).

## Main declarations

* `ProbabilityTheory.invMillsRatio`: standard Gaussian inverse Mills ratio `φ(z) / (1 - Φ(z))`.
* `ProbabilityTheory.millsRatio_eq_one_sub_cdf_div`, `ProbabilityTheory.millsRatio_eq_cdf_neg_div`,
  `ProbabilityTheory.invMillsRatio_eq_div_cdf_neg`: CDF-based formulas for `M(z)` and `λ(z)`.
* `ProbabilityTheory.millsRatio_mul_invMillsRatio`,
  `ProbabilityTheory.invMillsRatio_eq_inv_millsRatio`:
  reciprocity between `M(z)` and `λ(z)`.
* `ProbabilityTheory.invMillsRatio_zero`: `λ(0) = √(2 / π)`.
* `ProbabilityTheory.hasDerivAt_invMillsRatio`, `ProbabilityTheory.continuous_invMillsRatio`,
  `ProbabilityTheory.lt_invMillsRatio`, `ProbabilityTheory.strictMono_invMillsRatio`:
  differentiability, lower bound, and global strict monotonicity of `λ`.
* `ProbabilityTheory.tendsto_millsRatio_atBot`, `ProbabilityTheory.tendsto_invMillsRatio_atBot`,
  `ProbabilityTheory.tendsto_invMillsRatio_atTop`: boundary asymptotics.
* `ProbabilityTheory.condIntegral_gaussianReal_Ici`,
  `ProbabilityTheory.condIntegral_id_of_hasLaw_gaussianReal_Ici`,
  `ProbabilityTheory.condIntegral_id_of_hasLaw_gaussianReal_zero_Ici`,
  `ProbabilityTheory.condIntegral_max_zero_of_hasLaw_gaussianReal_Ici`:
  truncated normal upper-tail conditional expectations.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Definition and Elementary Identities -/

section Definitions

/-- The standard Gaussian inverse Mills ratio `λ(z) = φ(z) / (1 - Φ(z))`. -/
def invMillsRatio (z : ℝ) : ℝ :=
  gaussianPDFReal 0 1 z / (1 - cdf (gaussianReal 0 1) z)

/-- Definitional unfolding of `invMillsRatio`. -/
theorem invMillsRatio_def (z : ℝ) :
    invMillsRatio z = gaussianPDFReal 0 1 z / (1 - cdf (gaussianReal 0 1) z) := by
  unfold invMillsRatio
  rfl

/-- `millsRatio z` in terms of `1 - Φ(z)` and `φ(z)`. -/
theorem millsRatio_eq_one_sub_cdf_div (z : ℝ) :
    millsRatio z = (1 - cdf (gaussianReal 0 1) z) / gaussianPDFReal 0 1 z := by
  rw [millsRatio_def, gaussianQ_eq_one_sub_cdf]

/-- `millsRatio z` equals `Φ(-z) / φ(z)`. -/
theorem millsRatio_eq_cdf_neg_div (z : ℝ) :
    millsRatio z = cdf (gaussianReal 0 1) (-z) / gaussianPDFReal 0 1 z := by
  rw [millsRatio_def, gaussianQ_eq_cdf_neg]

/-- `invMillsRatio z` equals `φ(z) / Φ(-z)`. -/
theorem invMillsRatio_eq_div_cdf_neg (z : ℝ) :
    invMillsRatio z = gaussianPDFReal 0 1 z / cdf (gaussianReal 0 1) (-z) := by
  rw [invMillsRatio_def, cdf_gaussianReal_zero_one_neg]

/-- The tail probability `1 - Φ(z)` is strictly positive for all `z : ℝ`. -/
theorem one_sub_cdf_gaussianReal_pos (z : ℝ) :
    0 < 1 - cdf (gaussianReal 0 1) z :=
  sub_pos.mpr (cdf_gaussianReal_lt_one 0 one_ne_zero z)

/-- The inverse Mills ratio is strictly positive for every real `z`. -/
theorem invMillsRatio_pos (z : ℝ) : 0 < invMillsRatio z := by
  rw [invMillsRatio_def]
  exact div_pos (gaussianPDFReal_pos 0 1 z one_ne_zero) (one_sub_cdf_gaussianReal_pos z)

/-- Product of `millsRatio` and `invMillsRatio` equals `1`. -/
@[simp]
theorem millsRatio_mul_invMillsRatio (z : ℝ) :
    millsRatio z * invMillsRatio z = 1 := by
  rw [millsRatio_eq_one_sub_cdf_div, invMillsRatio_def]
  have hpdf : gaussianPDFReal 0 1 z ≠ 0 := (gaussianPDFReal_pos 0 1 z one_ne_zero).ne'
  have htail : 1 - cdf (gaussianReal 0 1) z ≠ 0 := (one_sub_cdf_gaussianReal_pos z).ne'
  field_simp [hpdf, htail]

/-- Product of `invMillsRatio` and `millsRatio` equals `1`. -/
@[simp]
theorem invMillsRatio_mul_millsRatio (z : ℝ) :
    invMillsRatio z * millsRatio z = 1 := by
  rw [mul_comm, millsRatio_mul_invMillsRatio]

/-- `invMillsRatio` is the reciprocal of `millsRatio`. -/
theorem invMillsRatio_eq_inv_millsRatio (z : ℝ) :
    invMillsRatio z = (millsRatio z)⁻¹ :=
  eq_inv_of_mul_eq_one_left (invMillsRatio_mul_millsRatio z)

/-- `millsRatio` is the reciprocal of `invMillsRatio`. -/
theorem millsRatio_eq_inv_invMillsRatio (z : ℝ) :
    millsRatio z = (invMillsRatio z)⁻¹ :=
  eq_inv_of_mul_eq_one_left (millsRatio_mul_invMillsRatio z)

/-- Value of the inverse Mills ratio at `0`: `λ(0) = √(2 / π)`. -/
@[simp]
theorem invMillsRatio_zero : invMillsRatio 0 = √(2 / π) := by
  rw [invMillsRatio_eq_inv_millsRatio, millsRatio_zero, ← Real.sqrt_inv, inv_div]

end Definitions

/-! ### 2. Derivatives, Bounds, and Monotonicity -/

section DerivativesAndMonotonicity

/-- Exact derivative of the inverse Mills ratio: `λ'(z) = λ(z) * (λ(z) - z)`. -/
theorem hasDerivAt_invMillsRatio (z : ℝ) :
    HasDerivAt invMillsRatio (invMillsRatio z * (invMillsRatio z - z)) z := by
  have hinv : HasDerivAt (fun t : ℝ ↦ (millsRatio t)⁻¹)
      (-(z * millsRatio z - 1) / (millsRatio z) ^ 2) z :=
    (hasDerivAt_millsRatio z).inv (millsRatio_pos z).ne'
  have hfun : (fun t : ℝ ↦ (millsRatio t)⁻¹) = invMillsRatio :=
    funext fun t ↦ (invMillsRatio_eq_inv_millsRatio t).symm
  rw [hfun] at hinv
  refine hinv.congr_deriv ?_
  have hm : millsRatio z ≠ 0 := (millsRatio_pos z).ne'
  rw [invMillsRatio_eq_inv_millsRatio]
  field_simp [hm]
  ring

/-- `invMillsRatio` is continuous on `ℝ`. -/
theorem continuous_invMillsRatio : Continuous invMillsRatio :=
  continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_invMillsRatio z).continuousAt

/-- For every `z : ℝ`, `z < λ(z)`. -/
theorem lt_invMillsRatio (z : ℝ) : z < invMillsRatio z := by
  have hm := millsRatio_pos z
  have h := mul_millsRatio_lt_one z
  rw [invMillsRatio_eq_inv_millsRatio, inv_eq_one_div]
  exact (lt_div_iff₀ hm).mpr h

/-- The inverse Mills ratio is strictly increasing on `ℝ`. -/
theorem strictMono_invMillsRatio : StrictMono invMillsRatio := by
  intro a b hab
  rw [invMillsRatio_eq_inv_millsRatio, invMillsRatio_eq_inv_millsRatio]
  exact (inv_lt_inv₀ (millsRatio_pos a) (millsRatio_pos b)).mpr (strictAnti_millsRatio hab)

end DerivativesAndMonotonicity

/-! ### 3. Asymptotics -/

section Limits

/-- `M(z) → +∞` as `z → -∞`. -/
theorem tendsto_millsRatio_atBot : Tendsto millsRatio atBot atTop := by
  have hnum : Tendsto (fun z : ℝ ↦ 1 - cdf (gaussianReal 0 1) z) atBot (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cdf_atBot (gaussianReal 0 1))
  have hden : Tendsto (gaussianPDFReal 0 1) atBot (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_gaussianPDFReal_zero_one_atBot,
      Filter.Eventually.of_forall fun z ↦ gaussianPDFReal_pos 0 1 z one_ne_zero⟩
  have hlim : Tendsto (fun z : ℝ ↦
      (1 - cdf (gaussianReal 0 1) z) * (gaussianPDFReal 0 1 z)⁻¹) atBot atTop :=
    Tendsto.pos_mul_atTop one_pos hnum (tendsto_inv_nhdsGT_zero.comp hden)
  exact hlim.congr fun z ↦ by rw [millsRatio_eq_one_sub_cdf_div, div_eq_mul_inv]

/-- `λ(z) → 0` as `z → -∞`. -/
theorem tendsto_invMillsRatio_atBot : Tendsto invMillsRatio atBot (𝓝 0) := by
  have hfn : invMillsRatio = fun z : ℝ ↦ (millsRatio z)⁻¹ :=
    funext invMillsRatio_eq_inv_millsRatio
  rw [hfn]
  exact tendsto_inv_atTop_zero.comp tendsto_millsRatio_atBot

/-- `λ(z) → +∞` as `z → +∞`. -/
theorem tendsto_invMillsRatio_atTop : Tendsto invMillsRatio atTop atTop := by
  have hge : ∀ᶠ z : ℝ in atTop, z ≤ invMillsRatio z :=
    Filter.Eventually.of_forall fun z ↦ (lt_invMillsRatio z).le
  exact tendsto_atTop_mono' atTop hge tendsto_id

end Limits

/-! ### 4. Truncated Normal Upper-Tail Conditional Expectations -/

section ConditionalExpectations

private lemma gaussianReal_eq_map_affine (μ σ : ℝ) :
    gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩ =
      (gaussianReal 0 1).map (fun z : ℝ ↦ μ + σ * z) := by
  rw [gaussianReal_map_const_add_const_mul, mul_zero, add_zero, mul_one]
  exact congrArg (gaussianReal μ) (Subtype.ext rfl)

private lemma gaussianReal_real_Ici (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Ici c) =
      1 - cdf (gaussianReal 0 1) ((c - μ) / σ) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h
    have : σ ^ 2 = 0 := congrArg NNReal.toReal h
    nlinarith
  have hsqrt : √(v : ℝ) = σ := Real.sqrt_sq hσ.le
  have : NullSingletonClass (gaussianReal μ v) := nullSingletonClass_gaussianReal hv
  have hc_lt : (gaussianReal μ v).real (Set.Ici c) = (gaussianReal μ v).real (Set.Ioi c) := by
    have hunion : Set.Ici c = Set.Ioi c ∪ {c} := by
      ext x
      simp only [Set.mem_Ici, Set.mem_union, Set.mem_Ioi, Set.mem_singleton_iff]
      exact le_iff_lt_or_eq.trans (or_congr_right eq_comm)
    rw [hunion, measureReal_union (Set.disjoint_singleton_right.mpr (by simp))
      (measurableSet_singleton c) (measure_ne_top _ _) (measure_ne_top _ _)]
    simp [measureReal_def, measure_singleton]
  have hneg : -((c - μ) / σ) = (μ - c) / σ := by ring
  rw [show (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) = v from rfl, hc_lt,
    measureReal_Ioi_gaussianReal_eq_cdf μ hv c, hsqrt, ← hneg, cdf_gaussianReal_zero_one_neg]

private lemma setIntegral_Ici_eq_Ioi_gaussianReal_zero_one (z : ℝ) :
    ∫ u in Set.Ici z, u ∂gaussianReal 0 1 = gaussianPDFReal 0 1 z := by
  have : NullSingletonClass (gaussianReal (0 : ℝ) 1) := nullSingletonClass_gaussianReal one_ne_zero
  have h1 : (∫ u in Set.Ici z, u ∂gaussianReal 0 1) =
      ∫ u in Set.Ioi z, u ∂gaussianReal 0 1 := by
    refine setIntegral_congr_set ?_
    have hdiff : Set.Ici z \ Set.Ioi z = {z} := by
      ext u
      simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_Ioi, Set.mem_singleton_iff, not_lt]
      exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩
    have hnull : (gaussianReal 0 1) {z} = 0 := measure_singleton z
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · rw [hdiff]
      exact hnull
    · rw [Set.sdiff_eq_empty.mpr Set.Ioi_subset_Ici_self, measure_empty]
  rw [h1, ← integral_indicator measurableSet_Ioi,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul]
  have hind2 : (fun u : ℝ ↦ gaussianPDFReal 0 1 u * (Set.Ioi z).indicator (fun x : ℝ ↦ x) u) =
      (Set.Ioi z).indicator (fun u : ℝ ↦ u * gaussianPDFReal 0 1 u) := by
    ext u
    by_cases hu : z < u <;> simp [hu, mul_comm]
  rw [hind2, integral_indicator measurableSet_Ioi]
  exact integral_Ioi_mul_gaussianPDFReal_zero_one z

/-- Conditional expectation of a Gaussian random variable `X ~ N(μ, σ²)` given `{c ≤ X}` (`σ > 0`):
`∫ x, x ∂((gaussianReal μ ⟨σ², _⟩)[|Ici c]) = μ + σ * invMillsRatio ((c - μ) / σ)`. -/
theorem condIntegral_gaussianReal_Ici (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    ∫ x, x ∂((gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩)[|Set.Ici c]) =
      μ + σ * invMillsRatio ((c - μ) / σ) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let z : ℝ := (c - μ) / σ
  have hprob : (gaussianReal μ v).real (Set.Ici c) = 1 - cdf (gaussianReal 0 1) z :=
    gaussianReal_real_Ici μ hσ c
  have hcond :
      ∫ x, x ∂((gaussianReal μ v)[|Set.Ici c]) =
        ((gaussianReal μ v).real (Set.Ici c))⁻¹ * ∫ x in Set.Ici c, x ∂gaussianReal μ v := by
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, measureReal_def,
      smul_eq_mul]
  have hsetInt :
      ∫ x in Set.Ici c, x ∂gaussianReal μ v =
        μ * (1 - cdf (gaussianReal 0 1) z) + σ * gaussianPDFReal 0 1 z := by
    have hmap : gaussianReal μ v = (gaussianReal 0 1).map (fun u : ℝ ↦ μ + σ * u) :=
      gaussianReal_eq_map_affine μ σ
    have hint_u : Integrable (fun u : ℝ ↦ u) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).integrable le_rfl
    have hcont : Continuous (fun u : ℝ ↦ μ + σ * u) := by fun_prop
    have hmeas_ind : AEStronglyMeasurable ((Set.Ici c).indicator (fun x : ℝ ↦ x))
        ((gaussianReal 0 1).map (fun u : ℝ ↦ μ + σ * u)) :=
      (measurable_id.indicator measurableSet_Ici).aestronglyMeasurable
    rw [hmap, ← integral_indicator measurableSet_Ici,
      integral_map hcont.aemeasurable hmeas_ind]
    have hind : (fun u : ℝ ↦ (Set.Ici c).indicator (fun x : ℝ ↦ x) (μ + σ * u)) =
        (Set.Ici z).indicator (fun u : ℝ ↦ μ + σ * u) := by
      ext u
      by_cases hu : z ≤ u
      · have hcu : c ≤ μ + σ * u := by
          have := (div_le_iff₀ hσ).mp hu
          linarith
        simp [hu, hcu]
      · have hcu : ¬ c ≤ μ + σ * u := by
          intro h
          apply hu
          rw [div_le_iff₀ hσ]
          linarith
        simp [hu, hcu]
    have h1_eq : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := by ext; norm_num
    have hreal01 : (gaussianReal 0 1).real (Set.Ici z) = 1 - cdf (gaussianReal 0 1) z := by
      have h := gaussianReal_real_Ici 0 one_pos z
      rwa [h1_eq, sub_zero, div_one] at h
    rw [hind, integral_indicator measurableSet_Ici,
      integral_add (integrable_const μ).integrableOn (hint_u.const_mul σ).integrableOn,
      setIntegral_const, smul_eq_mul, integral_const_mul,
      setIntegral_Ici_eq_Ioi_gaussianReal_zero_one z, hreal01]
    ring
  rw [hcond, hsetInt, hprob, invMillsRatio_def]
  have htail : 1 - cdf (gaussianReal 0 1) z ≠ 0 := (one_sub_cdf_gaussianReal_pos z).ne'
  have halg : ∀ t p : ℝ, 1 - t ≠ 0 → (1 - t)⁻¹ * (μ * (1 - t) + σ * p) = μ + σ * (p / (1 - t)) := by
    intro t p ht
    field_simp [ht]
  exact halg (cdf (gaussianReal 0 1) z) (gaussianPDFReal 0 1 z) htail

/-- Conditional expectation `𝔼[X | c ≤ X]` for any random variable `X ~ N(μ, σ²)` (`σ > 0`). -/
theorem condIntegral_id_of_hasLaw_gaussianReal_Ici {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {μ σ : ℝ} (hσ : 0 < σ)
    (hX : HasLaw X (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) (c : ℝ) :
    ∫ ω, X ω ∂(P[|{ω | c ≤ X ω}]) = μ + σ * invMillsRatio ((c - μ) / σ) := by
  have hcond_law : HasLaw X ((gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩)[|Set.Ici c])
      (P[|X ⁻¹' Set.Ici c]) := hX.cond measurableSet_Ici
  have hpre : X ⁻¹' Set.Ici c = {ω | c ≤ X ω} := rfl
  rw [← hpre, hcond_law.integral_eq]
  exact condIntegral_gaussianReal_Ici μ hσ c

/-- Conditional expectation `𝔼[X | c ≤ X] = σ * λ(c / σ)` for centered `X ~ N(0, σ²)`
(`σ > 0`). -/
theorem condIntegral_id_of_hasLaw_gaussianReal_zero_Ici {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hX : HasLaw X (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) (c : ℝ) :
    ∫ ω, X ω ∂(P[|{ω | c ≤ X ω}]) = σ * invMillsRatio (c / σ) := by
  simpa using condIntegral_id_of_hasLaw_gaussianReal_Ici hσ hX c

/-- Upper-tail conditional expectation of the rectified payoff `max (X ω) 0` given `{c ≤ X}`
for `X ~ N(μ, σ²)` (`σ > 0`): equals `μ + σ * λ((c - μ) / σ)` when `0 ≤ c`, and
`(μ * Φ(μ / σ) + σ * φ(μ / σ)) / (1 - Φ((c - μ) / σ))` when `c < 0`. -/
theorem condIntegral_max_zero_of_hasLaw_gaussianReal_Ici {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {μ σ : ℝ} (hσ : 0 < σ)
    (hX : HasLaw X (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) (c : ℝ) :
    ∫ ω, max (X ω) 0 ∂(P[|{ω | c ≤ X ω}]) =
      if 0 ≤ c then μ + σ * invMillsRatio ((c - μ) / σ)
      else (μ * cdf (gaussianReal 0 1) (μ / σ) + σ * gaussianPDFReal 0 1 (μ / σ)) /
        (1 - cdf (gaussianReal 0 1) ((c - μ) / σ)) := by
  let A : Set Ω := {ω | c ≤ X ω}
  have hA_eq : A = X ⁻¹' Set.Ici c := rfl
  have hcond_law : HasLaw X ((gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩)[|Set.Ici c]) (P[|A]) := by
    rw [hA_eq]
    exact hX.cond measurableSet_Ici
  have hcomp : ∫ ω, max (X ω) 0 ∂(P[|A]) =
      ∫ x, max x 0 ∂((gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩)[|Set.Ici c]) :=
    hcond_law.integral_comp (by fun_prop : Continuous fun x : ℝ ↦ max x 0).aestronglyMeasurable
  rw [hcomp]
  split_ifs with hc
  · have hae : (fun x : ℝ ↦ max x 0) =ᵐ[(gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩)[|Set.Ici c]]
        (fun x : ℝ ↦ x) := by
      filter_upwards [ae_cond_mem measurableSet_Ici] with x hx
      exact max_eq_left (hc.trans hx)
    rw [integral_congr_ae hae]
    exact condIntegral_gaussianReal_Ici μ hσ c
  · have hc_neg : c < 0 := lt_of_not_ge hc
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    have hprob : (gaussianReal μ v).real (Set.Ici c) =
        1 - cdf (gaussianReal 0 1) ((c - μ) / σ) := gaussianReal_real_Ici μ hσ c
    have hcond :
        ∫ x, max x 0 ∂((gaussianReal μ v)[|Set.Ici c]) =
          ((gaussianReal μ v).real (Set.Ici c))⁻¹ *
            ∫ x in Set.Ici c, max x 0 ∂gaussianReal μ v := by
      rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, measureReal_def,
        smul_eq_mul]
    have hset : ∫ x in Set.Ici c, max x 0 ∂gaussianReal μ v =
        ∫ x, max x 0 ∂gaussianReal μ v := by
      rw [← integral_indicator measurableSet_Ici]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hx : c ≤ x
      · simp [hx]
      · have hx_neg : x ≤ 0 := (lt_of_not_ge hx).le.trans hc_neg.le
        simp [hx, max_eq_right hx_neg]
    rw [show (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) = v from rfl, hcond, hset, hprob,
      integral_max_zero_gaussianReal μ hσ]
    ring

end ConditionalExpectations

end ProbabilityTheory
