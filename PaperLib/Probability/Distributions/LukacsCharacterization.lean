module

public import PaperLib.Probability.Distributions.GammaConvolution
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.InverseGamma.Basic

import PaperLib.Probability.Distributions.GammaCharacterization
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Beta
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Lukacs' Gamma Characterization Theorem and Inverse Gamma / Inverse Beta Laws

This module formalizes Lukacs' (1955) characterization of the Gamma distribution via independence
of the sum and ratio of two independent positive random variables, its multiplicative Beta--Gamma
product corollary, and the canonical scale-parameterized inverse Gamma and inverse Beta
distributions on `ℝ`, proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.invGammaScaleMeasure`: scale-parameterized inverse Gamma measure
  `(gammaScaleMeasure χ s).map Inv.inv`, with `_def`, `_eq_inverseGammaMeasure`, probability,
  positive support, and reciprocal pushforward APIs.
* `ProbabilityTheory.invBetaMeasure`: inverse Beta measure `(betaMeasure α β).map Inv.inv`
  concentrated on `(1, ∞)`, with `_def`, probability, `(1, ∞)` support, and reciprocal APIs.
* `ProbabilityTheory.gammaScaleMeasure_eq_iff`: parameter identifiability for `gammaScaleMeasure`.
* `ProbabilityTheory.lukacs_gamma_sum_ratio_law`,
  `ProbabilityTheory.lukacs_gamma_indepFun_sum_ratio`, `ProbabilityTheory.lukacs_gamma_sum_law`,
  `ProbabilityTheory.lukacs_gamma_ratio_law`: forward joint, independence, and marginal laws of
  `(X + Y, X / (X + Y))` for independent common-scale Gamma variables.
* `ProbabilityTheory.lukacs_gamma_characterization_prod`,
  `ProbabilityTheory.lukacs_gamma_characterization`: Lukacs' 1955 theorem (product-measure and
  universe-polymorphic random-variable forms).
* `ProbabilityTheory.lukacs_beta_gamma_product_law`,
  `ProbabilityTheory.lukacs_beta_gamma_product_indepFun`,
  `ProbabilityTheory.lukacs_beta_gamma_product_fst_law`,
  `ProbabilityTheory.lukacs_beta_gamma_product_snd_law`,
  `ProbabilityTheory.lukacs_beta_gamma_product_characterization`: multiplicative Beta--Gamma
  product law and its converse characterization under `B ∈ [0, 1]` a.s.
* `ProbabilityTheory.lukacs_gamma_two_five_witness`,
  `ProbabilityTheory.not_indepFun_sum_div_of_distinct_scale`: concrete positive witness and
  distinct-scale sharpness counterexample.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Private Measure-Theoretic and Analytic Helpers -/

private lemma indepFun_comp_iff_of_hasLaw {Ω 𝓧 α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓧] [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {ρ : Measure 𝓧}
    [IsFiniteMeasure P] [IsFiniteMeasure ρ] {Z : Ω → 𝓧} (hZ : HasLaw Z ρ P) {f : 𝓧 → α}
    {g : 𝓧 → β} (hf : Measurable f) (hg : Measurable g) :
    IndepFun (fun ω ↦ f (Z ω)) (fun ω ↦ g (Z ω)) P ↔ IndepFun f g ρ := by
  have hmap : P.map (fun ω ↦ (f (Z ω), g (Z ω))) = ρ.map (fun x ↦ (f x, g x)) := by
    change P.map ((fun x ↦ (f x, g x)) ∘ Z) = _
    rw [← AEMeasurable.map_map_of_aemeasurable (hf.prodMk hg).aemeasurable hZ.aemeasurable,
      hZ.map_eq]
  have hid : IdentDistrib (fun ω ↦ (f (Z ω), g (Z ω))) (fun x ↦ (f x, g x)) P ρ :=
    ⟨(hf.prodMk hg).comp_aemeasurable hZ.aemeasurable, (hf.prodMk hg).aemeasurable, hmap⟩
  exact ⟨fun h ↦ indepFun_of_identDistrib_pair h hid,
    fun h ↦ indepFun_of_identDistrib_pair h hid.symm⟩

private lemma integral_sub_const_sq_eq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {f : α → ℝ} (hf : Integrable f ν)
    (hf2 : Integrable (fun a ↦ f a ^ 2) ν) (c : ℝ) :
    Integrable (fun a ↦ (f a - c) ^ 2) ν ∧
      ∫ a, (f a - c) ^ 2 ∂ν = (∫ a, f a ^ 2 ∂ν) - 2 * c * (∫ a, f a ∂ν) + c ^ 2 := by
  have hfun : (fun a ↦ (f a - c) ^ 2) = fun a ↦ (f a ^ 2 - (2 * c) * f a) + c ^ 2 :=
    funext fun _ ↦ by ring
  have hsub : Integrable (fun a ↦ f a ^ 2 - (2 * c) * f a) ν := hf2.sub (hf.const_mul (2 * c))
  refine ⟨hfun ▸ hsub.add (integrable_const (c ^ 2)), ?_⟩
  rw [hfun, integral_add hsub (integrable_const _), integral_sub hf2 (hf.const_mul (2 * c)),
    integral_const_mul, integral_const, probReal_univ, one_smul]

private lemma integral_pos_of_ae_pos {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {f : α → ℝ} (hf_int : Integrable f ν) (hf_pos : ∀ᵐ a ∂ν, 0 < f a) :
    0 < ∫ a, f a ∂ν := by
  rw [integral_pos_iff_support_of_nonneg_ae (hf_pos.mono fun _ h ↦ h.le) hf_int]
  have hcompl : ν (Function.support f)ᶜ = 0 := ae_iff.mp (hf_pos.mono fun _ ha ↦ ha.ne')
  have hle := measure_univ_le_add_compl (μ := ν) (s := Function.support f)
  rw [measure_univ, hcompl, add_zero] at hle
  exact zero_lt_one.trans_le hle

private lemma eq_on_Ioi_of_hasDerivAt_zero {f : ℝ → ℝ}
    (hf : ∀ t > 0, HasDerivAt f 0 t) {t : ℝ} (ht : 0 < t) : f t = f 1 := by
  refine (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_) ht zero_lt_one
  rw [fderivWithin_of_isOpen isOpen_Ioi hs, (hf s hs).hasFDerivAt.fderiv]
  ext; simp

private lemma mul_exp_neg_le {u t : ℝ} (ht : 0 < t) : u * Real.exp (-t * u) ≤ 1 / t := by
  have h1 : t * u ≤ Real.exp (t * u) := by linarith [Real.add_one_le_exp (t * u)]
  have h2 : (t * u) * Real.exp (-t * u) ≤ 1 :=
    (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)).trans_eq
      (by rw [← Real.exp_add, show t * u + -t * u = 0 by ring, Real.exp_zero])
  rw [le_div_iff₀ ht]; linarith

private lemma sq_mul_exp_neg_le_of_nonneg {u t : ℝ} (hu : 0 ≤ u) (ht : 0 < t) :
    u ^ 2 * Real.exp (-t * u) ≤ 4 / t ^ 2 := by
  have h1 : t * u / 2 ≤ Real.exp (t * u / 2) := by linarith [Real.add_one_le_exp (t * u / 2)]
  have h2 : (t * u / 2) ^ 2 ≤ Real.exp (t * u) :=
    (pow_le_pow_left₀ (div_nonneg (mul_nonneg ht.le hu) zero_le_two) h1 2).trans_eq
      (by rw [sq, ← Real.exp_add]; ring_nf)
  have h3 : (t * u / 2) ^ 2 * Real.exp (-t * u) ≤ 1 :=
    (mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)).trans_eq
      (by rw [← Real.exp_add, show t * u + -t * u = 0 by ring, Real.exp_zero])
  rw [le_div_iff₀ (sq_pos_of_pos ht)]; linarith

private lemma laplace_derivs_of_ae_nonneg {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {g : α → ℝ} (hg : Measurable g) (hnn : ∀ᵐ a ∂ν, 0 ≤ g a)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    Integrable (fun a ↦ Real.exp (-t₀ * g a)) ν ∧
      Integrable (fun a ↦ -g a * Real.exp (-t₀ * g a)) ν ∧
      Integrable (fun a ↦ g a ^ 2 * Real.exp (-t₀ * g a)) ν ∧
      HasDerivAt (fun t ↦ ∫ a, Real.exp (-t * g a) ∂ν)
        (∫ a, -g a * Real.exp (-t₀ * g a) ∂ν) t₀ ∧
      HasDerivAt (fun t ↦ ∫ a, -g a * Real.exp (-t * g a) ∂ν)
        (∫ a, g a ^ 2 * Real.exp (-t₀ * g a) ∂ν) t₀ := by
  have hs : Ioi (t₀ / 2) ∈ 𝓝 t₀ := Ioi_mem_nhds (half_lt_self ht₀)
  have hF0_int : Integrable (fun a ↦ Real.exp (-t₀ * g a)) ν :=
    Integrable.of_bound ((hg.const_mul (-t₀)).exp).aestronglyMeasurable 1
      (hnn.mono fun a ha ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht₀.le) ha)
  have hd1_pt : ∀ (a : α) (t : ℝ),
      HasDerivAt (fun s ↦ Real.exp (-s * g a)) (-g a * Real.exp (-t * g a)) t := fun a t ↦ by
    have hin : HasDerivAt (fun s : ℝ ↦ -s * g a) (-1 * g a) t :=
      (hasDerivAt_id t).neg.mul_const (g a)
    exact hin.exp.congr_deriv (by ring)
  obtain ⟨hF1_int, hd1⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν)
    (F := fun t a ↦ Real.exp (-t * g a)) (F' := fun t a ↦ -g a * Real.exp (-t * g a))
    (bound := fun _ ↦ 2 / t₀) hs
    (Eventually.of_forall fun t ↦ ((hg.const_mul (-t)).exp).aestronglyMeasurable)
    hF0_int (hg.neg.mul ((hg.const_mul (-t₀)).exp)).aestronglyMeasurable
    (hnn.mono fun a ha t (ht : t₀ / 2 < t) ↦ by
      have ht_pos : 0 < t := by linarith
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg ha, abs_of_pos (Real.exp_pos _)]
      exact (mul_exp_neg_le ht_pos).trans ((div_le_div_iff₀ ht_pos ht₀).mpr (by linarith)))
    (integrable_const _) (Eventually.of_forall fun a t _ ↦ hd1_pt a t)
  have hd2_pt : ∀ (a : α) (t : ℝ),
      HasDerivAt (fun s ↦ -g a * Real.exp (-s * g a)) (g a ^ 2 * Real.exp (-t * g a)) t :=
    fun a t ↦ ((hd1_pt a t).const_mul (-g a)).congr_deriv (by ring)
  obtain ⟨hF2_int, hd2⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν)
    (F := fun t a ↦ -g a * Real.exp (-t * g a)) (F' := fun t a ↦ g a ^ 2 * Real.exp (-t * g a))
    (bound := fun _ ↦ 16 / t₀ ^ 2) hs
    (Eventually.of_forall fun t ↦ (hg.neg.mul ((hg.const_mul (-t)).exp)).aestronglyMeasurable)
    hF1_int ((hg.pow_const 2).mul ((hg.const_mul (-t₀)).exp)).aestronglyMeasurable
    (hnn.mono fun a ha t (ht : t₀ / 2 < t) ↦ by
      have ht_pos : 0 < t := by linarith
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
      exact (sq_mul_exp_neg_le_of_nonneg ha ht_pos).trans
        ((div_le_div_iff₀ (sq_pos_of_pos ht_pos) (sq_pos_of_pos ht₀)).mpr (by nlinarith)))
    (integrable_const _) (Eventually.of_forall fun a t _ ↦ hd2_pt a t)
  exact ⟨hF0_int, hF1_int, hF2_int, hd1, hd2⟩

private lemma tendsto_laplace_nhdsGT_zero {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {g : α → ℝ} (hg : Measurable g) (hnn : ∀ᵐ a ∂ν, 0 ≤ g a) :
    Tendsto (fun t : ℝ ↦ ∫ a, Real.exp (-t * g a) ∂ν) (𝓝[>] 0) (𝓝 1) := by
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := ν)
    (F := fun (t : ℝ) a ↦ Real.exp (-t * g a)) (bound := fun _ ↦ (1 : ℝ))
    (f := fun _ ↦ (1 : ℝ)) (l := 𝓝[>] (0 : ℝ))
    (Eventually.of_forall fun t ↦ ((hg.const_mul (-t)).exp).aestronglyMeasurable)
    (eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦ hnn.mono fun a ha ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) ha)
    (integrable_const 1)
    (Eventually.of_forall fun a ↦ by
      have hc : Continuous fun t : ℝ ↦ Real.exp (-t * g a) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)
  simpa using hlim

private lemma eq_gammaScaleMeasure_of_laplace {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iic 0) = 0) {a s : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hlap : ∀ {t : ℝ}, 0 < t → ∫ u, Real.exp (-t * u) ∂μ = (1 + t * s) ^ (-a)) :
    μ = gammaScaleMeasure a s := by
  let ν : Measure ℝ := gammaScaleMeasure a s
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_gammaScaleMeasure ha hs
  have hν : ν (Iic 0) = 0 := gammaScaleMeasure_Iic_zero a s
  have hretract : ∀ {η : Measure ℝ}, η (Iic 0) = 0 →
      (η.map Real.toNNReal).map (fun y : ℝ≥0 ↦ (y : ℝ)) = η := fun {η} hη ↦ by
    have hae : ∀ᵐ u ∂η, ((Real.toNNReal u : ℝ≥0) : ℝ) = u := by
      filter_upwards [ae_iff.mpr (measure_mono_null (fun _ hx ↦ not_lt.mp hx) hη)] with u hu
      exact Real.coe_toNNReal u hu.le
    rw [Measure.map_map NNReal.continuous_coe.measurable continuous_real_toNNReal.measurable]
    exact (Measure.map_congr hae).trans Measure.map_id
  have hpush : ∀ {η : Measure ℝ}, [IsProbabilityMeasure η] → η (Iic 0) = 0 → ∀ m : ℕ,
      ∫ y : ℝ≥0, Real.exp (-(m : ℝ) * (y : ℝ)) ∂(η.map Real.toNNReal) =
        ∫ u : ℝ, Real.exp (-((m : ℝ) * u)) ∂η := fun {η} _ hη m ↦ by
    rw [integral_map continuous_real_toNNReal.measurable.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun y : ℝ≥0 ↦ Real.exp (-(m : ℝ) * (y : ℝ))) _)]
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (measure_mono_null (fun _ hx ↦ not_lt.mp hx) hη)] with u hu
    rw [Real.coe_toNNReal u hu.le, neg_mul]
  have hmap_eq : μ.map Real.toNNReal = ν.map Real.toNNReal :=
    TauCeti.Measure.ext_of_forall_integral_exp_neg_natCast_mul_eq fun m ↦ by
      rw [hpush hμ m, hpush hν m]
      rcases m with _ | m'
      · simp
      · have hm : (0 : ℝ) < (m' + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m')
        have hL : ∫ u, Real.exp (-((m' + 1 : ℕ) * u)) ∂μ = (1 + (m' + 1 : ℕ) * s) ^ (-a) := by
          simpa only [neg_mul] using hlap hm
        rw [hL, laplace_gammaScaleMeasure ha hs (lam := (m' + 1 : ℕ))
          (by linarith [inv_pos.mpr hs])]
  rw [← hretract hμ, hmap_eq, hretract hν]

/-! ### 1. Inverse Gamma (Scale-Parameterized) and Inverse Beta Measures -/

section InverseMeasures

/-- Scale-parameterized inverse Gamma distribution on `ℝ`: the reciprocal pushforward
`(gammaScaleMeasure χ s).map Inv.inv` of the shape--scale Gamma law `gammaScaleMeasure χ s`. -/
def invGammaScaleMeasure (χ s : ℝ) : Measure ℝ :=
  (gammaScaleMeasure χ s).map Inv.inv

/-- Definitional unfolding of `ProbabilityTheory.invGammaScaleMeasure`. -/
theorem invGammaScaleMeasure_def (χ s : ℝ) :
    invGammaScaleMeasure χ s = (gammaScaleMeasure χ s).map Inv.inv := by
  unfold invGammaScaleMeasure; rfl

/-- For `0 < χ` and `0 < s`, `invGammaScaleMeasure χ s` coincides with
`TauCeti.Probability.inverseGammaMeasure χ s⁻¹`. -/
theorem invGammaScaleMeasure_eq_inverseGammaMeasure {χ s : ℝ} (hχ : 0 < χ) (hs : 0 < s) :
    invGammaScaleMeasure χ s = TauCeti.Probability.inverseGammaMeasure χ s⁻¹ := by
  rw [invGammaScaleMeasure_def, gammaScaleMeasure_def,
    TauCeti.Probability.inverseGammaMeasure_of_pos hχ (inv_pos.mpr hs)]

/-- For `0 < χ` and `0 < s`, `invGammaScaleMeasure χ s` is a probability measure. -/
theorem isProbabilityMeasure_invGammaScaleMeasure {χ s : ℝ} (hχ : 0 < χ) (hs : 0 < s) :
    IsProbabilityMeasure (invGammaScaleMeasure χ s) := by
  rw [invGammaScaleMeasure_eq_inverseGammaMeasure hχ hs]
  exact TauCeti.Probability.isProbabilityMeasure_inverseGammaMeasure hχ (inv_pos.mpr hs)

/-- Every `invGammaScaleMeasure χ s` assigns zero mass to `(-∞, 0]`. -/
@[simp, grind =]
theorem invGammaScaleMeasure_Iic_zero (χ s : ℝ) :
    invGammaScaleMeasure χ s (Iic 0) = 0 := by
  rw [invGammaScaleMeasure_def, Measure.map_apply measurable_inv measurableSet_Iic]
  have hpre : Inv.inv ⁻¹' Iic (0 : ℝ) = Iic 0 := by ext x; simp [inv_nonpos]
  rw [hpre, gammaScaleMeasure_Iic_zero]

/-- Almost every point under `invGammaScaleMeasure χ s` is strictly positive. -/
theorem ae_pos_invGammaScaleMeasure (χ s : ℝ) :
    ∀ᵐ x ∂invGammaScaleMeasure χ s, 0 < x :=
  ae_iff.mpr (measure_mono_null (fun _ hx ↦ not_lt.mp hx) (invGammaScaleMeasure_Iic_zero χ s))

/-- The reciprocal pushforward of `invGammaScaleMeasure χ s` recovers `gammaScaleMeasure χ s`. -/
@[simp]
theorem invGammaScaleMeasure_map_inv (χ s : ℝ) :
    (invGammaScaleMeasure χ s).map Inv.inv = gammaScaleMeasure χ s := by
  rw [invGammaScaleMeasure_def, Measure.map_map measurable_inv measurable_inv]
  have hcomp : (Inv.inv ∘ Inv.inv : ℝ → ℝ) = id := funext inv_inv
  rw [hcomp, Measure.map_id]

/-- Inverse Beta distribution on `ℝ`: the reciprocal pushforward `(betaMeasure α β).map Inv.inv`,
concentrated on `(1, ∞)`. -/
def invBetaMeasure (α β : ℝ) : Measure ℝ :=
  (betaMeasure α β).map Inv.inv

/-- Definitional unfolding of `ProbabilityTheory.invBetaMeasure`. -/
theorem invBetaMeasure_def (α β : ℝ) :
    invBetaMeasure α β = (betaMeasure α β).map Inv.inv := by
  unfold invBetaMeasure; rfl

/-- For `0 < α` and `0 < β`, `invBetaMeasure α β` is a probability measure. -/
theorem isProbabilityMeasure_invBetaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsProbabilityMeasure (invBetaMeasure α β) := by
  let _ := isProbabilityMeasureBeta hα hβ
  rw [invBetaMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_inv.aemeasurable).mpr inferInstance

/-- Almost every point under `invBetaMeasure α β` is strictly greater than `1`. -/
theorem ae_gt_one_invBetaMeasure (α β : ℝ) :
    ∀ᵐ x ∂invBetaMeasure α β, 1 < x := by
  rw [invBetaMeasure_def, ae_map_iff measurable_inv.aemeasurable measurableSet_Ioi]
  filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure α β] with x hx
  exact (one_lt_inv₀ hx.1).mpr hx.2

/-- Almost every point under `invBetaMeasure α β` is strictly positive. -/
theorem ae_pos_invBetaMeasure (α β : ℝ) :
    ∀ᵐ x ∂invBetaMeasure α β, 0 < x :=
  (ae_gt_one_invBetaMeasure α β).mono fun _ hx ↦ zero_lt_one.trans hx

/-- The reciprocal pushforward of `invBetaMeasure α β` recovers `betaMeasure α β`. -/
@[simp]
theorem invBetaMeasure_map_inv (α β : ℝ) :
    (invBetaMeasure α β).map Inv.inv = betaMeasure α β := by
  rw [invBetaMeasure_def, Measure.map_map measurable_inv measurable_inv]
  have hcomp : (Inv.inv ∘ Inv.inv : ℝ → ℝ) = id := funext inv_inv
  rw [hcomp, Measure.map_id]

/-- Identifiability of positive shape and scale parameters for `gammaScaleMeasure`. -/
theorem gammaScaleMeasure_eq_iff {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a')
    (hb' : 0 < b') :
    gammaScaleMeasure a b = gammaScaleMeasure a' b' ↔ a = a' ∧ b = b' := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  have hmean : a * b = a' * b' := by
    rw [← integral_id_gammaScaleMeasure ha hb, h, integral_id_gammaScaleMeasure ha' hb']
  have hvar : a * b ^ 2 = a' * b' ^ 2 := by
    have hv1 : variance id (gammaScaleMeasure a b) = a * b ^ 2 := by
      rw [gammaScaleMeasure_def, TauCeti.Probability.variance_id_gammaMeasure ha (inv_pos.mpr hb),
        inv_pow, div_inv_eq_mul]
    have hv2 : variance id (gammaScaleMeasure a' b') = a' * b' ^ 2 := by
      rw [gammaScaleMeasure_def,
        TauCeti.Probability.variance_id_gammaMeasure ha' (inv_pos.mpr hb'), inv_pow, div_inv_eq_mul]
    rw [← hv1, h, hv2]
  have hb_eq : b = b' := mul_left_cancel₀ (mul_pos ha hb).ne' (by nlinarith)
  exact ⟨mul_right_cancel₀ hb'.ne' (hb_eq ▸ hmean), hb_eq⟩

end InverseMeasures

/-! ### 2. Lukacs' 1955 Theorem (Forward Law and Converse Characterization) -/

section LukacsTheorem

/-- **Forward Lukacs joint law**: for independent `X ~ gammaScaleMeasure x s` and
`Y ~ gammaScaleMeasure y s` (`0 < x, y, s`), the pair `(X + Y, X / (X + Y))` has joint law
`(gammaScaleMeasure (x + y) s).prod (betaMeasure x y)`. -/
theorem lukacs_gamma_sum_ratio_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {x y s : ℝ} (hx : 0 < x) (hy : 0 < y) (hs : 0 < s) (hXY : IndepFun X Y P)
    (hX : HasLaw X (gammaScaleMeasure x s) P) (hY : HasLaw Y (gammaScaleMeasure y s) P) :
    HasLaw (fun ω ↦ (X ω + Y ω, X ω / (X ω + Y ω)))
      ((gammaScaleMeasure (x + y) s).prod (betaMeasure x y)) P := by
  let _ := isProbabilityMeasureBeta hx hy
  let _ := isProbabilityMeasure_gammaMeasure (add_pos hx hy) (inv_pos.mpr hs)
  rw [gammaScaleMeasure_def] at hX hY ⊢
  have hjoint := TauCeti.Probability.hasLaw_div_add_prod_gammaMeasure_of_indepFun hx hy
    (inv_pos.mpr hs) hXY hX hY
  have hswap : HasLaw (Prod.swap : ℝ × ℝ → ℝ × ℝ)
      ((gammaMeasure (x + y) s⁻¹).prod (betaMeasure x y))
      ((betaMeasure x y).prod (gammaMeasure (x + y) s⁻¹)) :=
    ⟨measurable_swap.aemeasurable, Measure.prod_swap⟩
  exact hswap.comp hjoint

/-- For independent `X ~ gammaScaleMeasure x s` and `Y ~ gammaScaleMeasure y s` (`0 < x, y, s`),
the sum `X + Y` and ratio `X / (X + Y)` are independent. -/
theorem lukacs_gamma_indepFun_sum_ratio {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {x y s : ℝ} (hx : 0 < x) (hy : 0 < y) (hs : 0 < s) (hXY : IndepFun X Y P)
    (hX : HasLaw X (gammaScaleMeasure x s) P) (hY : HasLaw Y (gammaScaleMeasure y s) P) :
    IndepFun (fun ω ↦ X ω + Y ω) (fun ω ↦ X ω / (X ω + Y ω)) P := by
  rw [gammaScaleMeasure_def] at hX hY
  exact (TauCeti.Probability.indepFun_div_add_of_hasLaw_gammaMeasure hx hy
    (inv_pos.mpr hs) hXY hX hY).symm

/-- For independent `X ~ gammaScaleMeasure x s` and `Y ~ gammaScaleMeasure y s` (`0 < x, y, s`),
the sum `X + Y` has law `gammaScaleMeasure (x + y) s`. -/
theorem lukacs_gamma_sum_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {x y s : ℝ} (hx : 0 < x) (hy : 0 < y) (hs : 0 < s) (hXY : IndepFun X Y P)
    (hX : HasLaw X (gammaScaleMeasure x s) P) (hY : HasLaw Y (gammaScaleMeasure y s) P) :
    HasLaw (fun ω ↦ X ω + Y ω) (gammaScaleMeasure (x + y) s) P := by
  let _ := isProbabilityMeasureBeta hx hy
  let _ := isProbabilityMeasure_gammaScaleMeasure (add_pos hx hy) hs
  exact measurePreserving_fst.hasLaw.comp (lukacs_gamma_sum_ratio_law hx hy hs hXY hX hY)

/-- For independent `X ~ gammaScaleMeasure x s` and `Y ~ gammaScaleMeasure y s` (`0 < x, y, s`),
the ratio `X / (X + Y)` has law `betaMeasure x y`. -/
theorem lukacs_gamma_ratio_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {x y s : ℝ} (hx : 0 < x) (hy : 0 < y) (hs : 0 < s) (hXY : IndepFun X Y P)
    (hX : HasLaw X (gammaScaleMeasure x s) P) (hY : HasLaw Y (gammaScaleMeasure y s) P) :
    HasLaw (fun ω ↦ X ω / (X ω + Y ω)) (betaMeasure x y) P := by
  let _ := isProbabilityMeasureBeta hx hy
  let _ := isProbabilityMeasure_gammaScaleMeasure (add_pos hx hy) hs
  exact measurePreserving_snd.hasLaw.comp (lukacs_gamma_sum_ratio_law hx hy hs hXY hX hY)

/-- **Lukacs' 1955 Gamma Characterization Theorem (product-measure form)**: for non-degenerate
probability measures `μ, ν` on `ℝ` supported on `(0, ∞)`, `p.1 + p.2` and `p.1 / (p.1 + p.2)` are
independent under `μ.prod ν` if and only if `μ = gammaScaleMeasure x s` and
`ν = gammaScaleMeasure y s` for some positive shapes `x, y > 0` and common positive scale `s > 0`
(E. Lukacs, *Ann. Math. Statist.* 26(2), 1955, pp. 319--324). -/
theorem lukacs_gamma_characterization_prod {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ_pos : μ (Iic 0) = 0) (hν_pos : ν (Iic 0) = 0)
    (hμ_nd : ∀ c : ℝ, μ ≠ Measure.dirac c) (hν_nd : ∀ c : ℝ, ν ≠ Measure.dirac c) :
    IndepFun (fun p : ℝ × ℝ ↦ p.1 + p.2) (fun p : ℝ × ℝ ↦ p.1 / (p.1 + p.2)) (μ.prod ν) ↔
      ∃ x > 0, ∃ y > 0, ∃ s > 0, μ = gammaScaleMeasure x s ∧ ν = gammaScaleMeasure y s := by
  constructor
  · intro hind
    set ρ : Measure (ℝ × ℝ) := μ.prod ν
    have hμ_ae : ∀ᵐ u ∂μ, 0 < u := ae_iff.mpr (measure_mono_null (fun _ hx ↦ not_lt.mp hx) hμ_pos)
    have hν_ae : ∀ᵐ v ∂ν, 0 < v := ae_iff.mpr (measure_mono_null (fun _ hx ↦ not_lt.mp hx) hν_pos)
    have hρ_ae : ∀ᵐ p ∂ρ, 0 < p.1 ∧ 0 < p.2 :=
      ((ae_map_iff measurable_fst.aemeasurable measurableSet_Ioi).mp
        (by simpa [ρ] using hμ_ae)).and
      ((ae_map_iff measurable_snd.aemeasurable measurableSet_Ioi).mp (by simpa [ρ] using hν_ae))
    let U : ℝ × ℝ → ℝ := fun p ↦ p.1 + p.2
    let V : ℝ × ℝ → ℝ := fun p ↦ p.1 / (p.1 + p.2)
    have hU_meas : Measurable U := measurable_fst.add measurable_snd
    have hV_meas : Measurable V := measurable_fst.div hU_meas
    have hUV_ae : ∀ᵐ p ∂ρ, 0 < U p ∧ 0 < V p ∧ V p < 1 := by
      filter_upwards [hρ_ae] with p ⟨hp1, hp2⟩
      have hU : 0 < U p := add_pos hp1 hp2
      exact ⟨hU, div_pos hp1 hU, (div_lt_one hU).mpr (by linarith)⟩
    have hV_int : Integrable V ρ :=
      Integrable.of_bound hV_meas.aestronglyMeasurable 1 (hUV_ae.mono fun p hp ↦ by
        rw [Real.norm_of_nonneg hp.2.1.le]; exact hp.2.2.le)
    have hV2_int : Integrable (fun p ↦ V p ^ 2) ρ :=
      Integrable.of_bound (hV_meas.pow_const 2).aestronglyMeasurable 1 (hUV_ae.mono fun p hp ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [hp.2.1, hp.2.2])
    set c₁ : ℝ := ∫ p, V p ∂ρ
    set c₂ : ℝ := ∫ p, V p ^ 2 ∂ρ
    have hc₁_pos : 0 < c₁ := integral_pos_of_ae_pos hV_int (hUV_ae.mono fun _ hp ↦ hp.2.1)
    have hc₁_lt_one : c₁ < 1 := by
      have hpos : 0 < ∫ p, (1 - V p) ∂ρ :=
        integral_pos_of_ae_pos ((integrable_const (1 : ℝ)).sub hV_int)
          (hUV_ae.mono fun _ hp ↦ sub_pos.mpr hp.2.2)
      rw [integral_sub (integrable_const 1) hV_int, integral_const, probReal_univ, one_smul] at hpos
      linarith
    have hc₂_lt_c₁ : c₂ < c₁ := by
      have hpos : 0 < ∫ p, (V p - V p ^ 2) ∂ρ :=
        integral_pos_of_ae_pos (hV_int.sub hV2_int)
          (hUV_ae.mono fun _ hp ↦ by nlinarith [hp.2.1, hp.2.2])
      rw [integral_sub hV_int hV2_int] at hpos
      linarith
    have hc₁_sq_lt_c₂ : c₁ ^ 2 < c₂ := by
      obtain ⟨hsub_int, hint_sq⟩ := integral_sub_const_sq_eq hV_int hV2_int c₁
      have hge : c₁ ^ 2 ≤ c₂ := by
        have hnn : 0 ≤ ∫ p, (V p - c₁) ^ 2 ∂ρ := integral_nonneg fun _ ↦ sq_nonneg _
        linarith
      rcases hge.eq_or_lt with heq | hlt
      · exfalso
        have hae0 := (integral_eq_zero_iff_of_nonneg_ae
          (Eventually.of_forall fun _ ↦ sq_nonneg _) hsub_int).mp (by linarith)
        have hae_rel : ∀ᵐ p ∂ρ, p.1 = (c₁ / (1 - c₁)) * p.2 := by
          filter_upwards [hae0, hρ_ae] with p hp0 ⟨hp1, hp2⟩
          have hVc : p.1 / (p.1 + p.2) = c₁ := sub_eq_zero.mp (sq_eq_zero_iff.mp hp0)
          have hmul : p.1 = c₁ * (p.1 + p.2) := (div_eq_iff (add_pos hp1 hp2).ne').mp hVc
          field_simp [(sub_pos.mpr hc₁_lt_one).ne']; linarith
        obtain ⟨u₀, hu₀⟩ := (Measure.ae_ae_of_ae_prod hae_rel).exists
        have hv_eq : ∀ᵐ v ∂ν, v = ((1 - c₁) / c₁) * u₀ := by
          filter_upwards [hu₀] with v hv
          field_simp [hc₁_pos.ne', (sub_pos.mpr hc₁_lt_one).ne'] at hv ⊢; linarith
        exact hν_nd _ (by simpa using (hasLaw_dirac_of_ae_eq (P := ν) (X := id) hv_eq).map_eq)
      · exact hlt
    let f : ℝ → ℝ := fun t ↦ ∫ u, Real.exp (-t * u) ∂μ
    let f₁ : ℝ → ℝ := fun t ↦ ∫ u, -u * Real.exp (-t * u) ∂μ
    let f₂ : ℝ → ℝ := fun t ↦ ∫ u, u ^ 2 * Real.exp (-t * u) ∂μ
    let g : ℝ → ℝ := fun t ↦ ∫ v, Real.exp (-t * v) ∂ν
    let g₁ : ℝ → ℝ := fun t ↦ ∫ v, -v * Real.exp (-t * v) ∂ν
    let h : ℝ → ℝ := fun t ↦ ∫ p, Real.exp (-t * U p) ∂ρ
    let h₁ : ℝ → ℝ := fun t ↦ ∫ p, -U p * Real.exp (-t * U p) ∂ρ
    let h₂ : ℝ → ℝ := fun t ↦ ∫ p, U p ^ 2 * Real.exp (-t * U p) ∂ρ
    have hf_props : ∀ {t : ℝ}, 0 < t →
        Integrable (fun u ↦ Real.exp (-t * u)) μ ∧ Integrable (fun u ↦ -u * Real.exp (-t * u)) μ ∧
        Integrable (fun u ↦ u ^ 2 * Real.exp (-t * u)) μ ∧
        HasDerivAt f (f₁ t) t ∧ HasDerivAt f₁ (f₂ t) t :=
      fun ht ↦ laplace_derivs_of_ae_nonneg (g := fun u ↦ u) measurable_id
        (hμ_ae.mono fun _ hu ↦ hu.le) ht
    have hg_props : ∀ {t : ℝ}, 0 < t →
        Integrable (fun v ↦ Real.exp (-t * v)) ν ∧ Integrable (fun v ↦ -v * Real.exp (-t * v)) ν ∧
        Integrable (fun v ↦ v ^ 2 * Real.exp (-t * v)) ν ∧
        HasDerivAt g (g₁ t) t ∧ HasDerivAt g₁ (∫ v, v ^ 2 * Real.exp (-t * v) ∂ν) t :=
      fun ht ↦ laplace_derivs_of_ae_nonneg (g := fun v ↦ v) measurable_id
        (hν_ae.mono fun _ hv ↦ hv.le) ht
    have hh_props : ∀ {t : ℝ}, 0 < t →
        Integrable (fun p ↦ Real.exp (-t * U p)) ρ ∧
        Integrable (fun p ↦ -U p * Real.exp (-t * U p)) ρ ∧
        Integrable (fun p ↦ U p ^ 2 * Real.exp (-t * U p)) ρ ∧
        HasDerivAt h (h₁ t) t ∧ HasDerivAt h₁ (h₂ t) t :=
      fun ht ↦ laplace_derivs_of_ae_nonneg hU_meas (hUV_ae.mono fun _ hp ↦ hp.1.le) ht
    have hf_pos : ∀ {t : ℝ}, 0 < t → 0 < f t := fun ht ↦
      integral_pos_of_ae_pos (hf_props ht).1 (Eventually.of_forall fun _ ↦ Real.exp_pos _)
    have hg_pos : ∀ {t : ℝ}, 0 < t → 0 < g t := fun ht ↦
      integral_pos_of_ae_pos (hg_props ht).1 (Eventually.of_forall fun _ ↦ Real.exp_pos _)
    have hf₁_neg : ∀ {t : ℝ}, 0 < t → f₁ t < 0 := fun {t} ht ↦ by
      have hpos_neg : 0 < ∫ u, u * Real.exp (-t * u) ∂μ :=
        integral_pos_of_ae_pos
          (((hf_props ht).2.1.neg).congr
            (Eventually.of_forall fun u ↦ by dsimp only [Pi.neg_apply]; ring))
          (hμ_ae.mono fun u hu ↦ mul_pos hu (Real.exp_pos _))
      have heq : f₁ t = -∫ u, u * Real.exp (-t * u) ∂μ := by
        dsimp only [f₁]; rw [← integral_neg]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
      linarith
    have hh_eq : ∀ t : ℝ, h t = f t * g t := fun t ↦ by
      dsimp only [h, f, g, ρ]
      simp_rw [show ∀ p : ℝ × ℝ, Real.exp (-t * U p) = Real.exp (-t * p.1) * Real.exp (-t * p.2)
        from fun p ↦ by rw [← Real.exp_add]; congr 1; dsimp only [U]; ring]
      exact integral_prod_mul (fun u ↦ Real.exp (-t * u)) (fun v ↦ Real.exp (-t * v))
    have hh₁_eq : ∀ {t : ℝ}, 0 < t → h₁ t = f₁ t * g t + f t * g₁ t := fun {t} ht ↦
      (show HasDerivAt (fun s ↦ f s * g s) (h₁ t) t by
        simpa only [funext hh_eq] using (hh_props ht).2.2.2.1).unique
        ((hf_props ht).2.2.2.1.mul (hg_props ht).2.2.2.1)
    have hrel1 : ∀ {t : ℝ}, 0 < t → (1 - c₁) * f₁ t * g t = c₁ * f t * g₁ t := fun {t} ht ↦ by
      have hL : ∫ p, -p.1 * Real.exp (-t * U p) ∂ρ = f₁ t * g t := by
        have hfun : (fun p : ℝ × ℝ ↦ -p.1 * Real.exp (-t * U p)) =
            fun p ↦ (-p.1 * Real.exp (-t * p.1)) * Real.exp (-t * p.2) := funext fun p ↦ by
          rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp only [U]; ring
        rw [hfun]
        exact integral_prod_mul (fun u ↦ -u * Real.exp (-t * u)) (fun v ↦ Real.exp (-t * v))
      have hR : ∫ p, -p.1 * Real.exp (-t * U p) ∂ρ = c₁ * h₁ t := by
        have hae : (fun p : ℝ × ℝ ↦ -p.1 * Real.exp (-t * U p)) =ᵐ[ρ]
            fun p ↦ V p * (-U p * Real.exp (-t * U p)) := by
          filter_upwards [hUV_ae] with p hp
          dsimp only [V]
          rw [show p.1 / U p * (-U p * Real.exp (-t * U p)) =
              -(p.1 / U p * U p) * Real.exp (-t * U p) by ring,
            div_mul_cancel₀ _ hp.1.ne']
        rw [integral_congr_ae hae]
        have hind1 : IndepFun V (fun p ↦ -U p * Real.exp (-t * U p)) ρ :=
          hind.symm.comp measurable_id (measurable_id.neg.mul ((measurable_id.const_mul (-t)).exp))
        exact hind1.integral_mul_eq_mul_integral hV_int.aestronglyMeasurable
          (hh_props ht).2.1.aestronglyMeasurable
      have heq : f₁ t * g t = c₁ * (f₁ t * g t + f t * g₁ t) :=
        hL.symm.trans (hR.trans (by rw [hh₁_eq ht]))
      linarith
    set r : ℝ := (1 - c₁) / c₁
    have hr_pos : 0 < r := div_pos (sub_pos.mpr hc₁_lt_one) hc₁_pos
    have hg_eq_rpow : ∀ {t : ℝ}, 0 < t → g t = (f t) ^ r := fun {t} ht ↦ by
      let q : ℝ → ℝ := fun s ↦ Real.log (g s) - r * Real.log (f s)
      have hq_d0 : ∀ s > 0, HasDerivAt q 0 s := fun s hs ↦ by
        refine (((hg_props hs).2.2.2.1.log (hg_pos hs).ne').sub
          (((hf_props hs).2.2.2.1.log (hf_pos hs).ne').const_mul r)).congr_deriv ?_
        have hstep := hrel1 hs
        dsimp only [r]
        field_simp [hc₁_pos.ne', (hf_pos hs).ne', (hg_pos hs).ne']
        linarith
      have hq_const : ∀ {s : ℝ}, 0 < s → q s = q 1 :=
        fun hs ↦ eq_on_Ioi_of_hasDerivAt_zero hq_d0 hs
      have hq_lim0 : Tendsto q (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun s ↦ Real.log (g s)) (𝓝[>] 0) (𝓝 (Real.log 1)) :=
          (Real.continuousAt_log one_ne_zero).tendsto.comp
            (tendsto_laplace_nhdsGT_zero (g := fun v ↦ v) measurable_id
              (hν_ae.mono fun _ hv ↦ hv.le))
        have h2 : Tendsto (fun s ↦ r * Real.log (f s)) (𝓝[>] 0) (𝓝 (r * Real.log 1)) :=
          ((Real.continuousAt_log one_ne_zero).tendsto.comp
            (tendsto_laplace_nhdsGT_zero (g := fun u ↦ u) measurable_id
              (hμ_ae.mono fun _ hu ↦ hu.le))).const_mul r
        simpa [q, Real.log_one] using h1.sub h2
      have hq1_zero : q 1 = 0 := tendsto_nhds_unique
        (tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun _ hs ↦
          (hq_const hs).symm)) hq_lim0
      have hlog_eq : Real.log (g t) = r * Real.log (f t) := by
        have hqt := hq_const ht; rw [hq1_zero] at hqt; dsimp only [q] at hqt; linarith
      rw [Real.rpow_def_of_pos (hf_pos ht), mul_comm, ← hlog_eq, Real.exp_log (hg_pos ht)]
    set α : ℝ := 1 / c₁
    have hα_sub : α - 1 = r := by dsimp only [α, r]; field_simp [hc₁_pos.ne']
    have hh_rpow : ∀ {t : ℝ}, 0 < t → h t = (f t) ^ α := fun {t} ht ↦ by
      rw [hh_eq t, hg_eq_rpow ht, ← hα_sub, ← Real.rpow_one_add' (hf_pos ht).le (by linarith)]
      congr 1; ring
    have hh₁_rpow : ∀ {t : ℝ}, 0 < t → h₁ t = α * (f t) ^ (α - 1) * f₁ t := fun {t} ht ↦ by
      have hev : h =ᶠ[𝓝 t] fun s ↦ (f s) ^ α :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht) fun _ hs ↦ hh_rpow hs
      have hd : HasDerivAt (fun s ↦ (f s) ^ α) (f₁ t * α * (f t) ^ (α - 1)) t :=
        (hf_props ht).2.2.2.1.rpow_const (Or.inl (hf_pos ht).ne')
      linarith [(hh_props ht).2.2.2.1.unique (hd.congr_of_eventuallyEq hev)]
    have hh₂_rpow : ∀ {t : ℝ}, 0 < t →
        h₂ t = α * (α - 1) * (f t) ^ (α - 2) * f₁ t ^ 2 +
          α * (f t) ^ (α - 1) * f₂ t := fun {t} ht ↦ by
      have hev : h₁ =ᶠ[𝓝 t] fun s ↦ α * (((fun u ↦ (f u) ^ (α - 1)) * f₁) s) :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ by
          simp only [Pi.mul_apply, hh₁_rpow hs, mul_assoc]
      have hd_rp : HasDerivAt (fun s ↦ (f s) ^ (α - 1))
          (f₁ t * (α - 1) * (f t) ^ (α - 1 - 1)) t :=
        (hf_props ht).2.2.2.1.rpow_const (Or.inl (hf_pos ht).ne')
      have heq := (hh_props ht).2.2.2.2.unique
        (((hd_rp.mul (hf_props ht).2.2.2.2).const_mul α).congr_of_eventuallyEq hev)
      rw [show α - 1 - 1 = α - 2 by ring] at heq
      linarith
    have hode_raw : ∀ {t : ℝ}, 0 < t →
        (1 - c₂ * α) * f t * f₂ t = c₂ * α * (α - 1) * f₁ t ^ 2 := fun {t} ht ↦ by
      have hL : ∫ p, p.1 ^ 2 * Real.exp (-t * U p) ∂ρ = f₂ t * g t := by
        have hfun : (fun p : ℝ × ℝ ↦ p.1 ^ 2 * Real.exp (-t * U p)) =
            fun p ↦ (p.1 ^ 2 * Real.exp (-t * p.1)) * Real.exp (-t * p.2) := funext fun p ↦ by
          rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp only [U]; ring
        rw [hfun]
        exact integral_prod_mul (fun u ↦ u ^ 2 * Real.exp (-t * u)) (fun v ↦ Real.exp (-t * v))
      have hR : ∫ p, p.1 ^ 2 * Real.exp (-t * U p) ∂ρ = c₂ * h₂ t := by
        have hae : (fun p : ℝ × ℝ ↦ p.1 ^ 2 * Real.exp (-t * U p)) =ᵐ[ρ]
            fun p ↦ V p ^ 2 * (U p ^ 2 * Real.exp (-t * U p)) := by
          filter_upwards [hUV_ae] with p hp
          dsimp only [V]
          rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ (sq_pos_of_pos hp.1).ne']
        rw [integral_congr_ae hae]
        have hind2 : IndepFun (fun p ↦ V p ^ 2) (fun p ↦ U p ^ 2 * Real.exp (-t * U p)) ρ :=
          hind.symm.comp (measurable_id.pow_const 2)
            ((measurable_id.pow_const 2).mul ((measurable_id.const_mul (-t)).exp))
        exact hind2.integral_mul_eq_mul_integral hV2_int.aestronglyMeasurable
          (hh_props ht).2.2.1.aestronglyMeasurable
      have hcomb : f₂ t * (f t) ^ (α - 1) =
          c₂ * (α * (α - 1) * (f t) ^ (α - 2) * f₁ t ^ 2 + α * (f t) ^ (α - 1) * f₂ t) := by
        have h1 : f₂ t * g t = c₂ * h₂ t := hL.symm.trans hR
        rw [hg_eq_rpow ht, ← hα_sub, hh₂_rpow ht] at h1
        exact h1
      have hpow_split : (f t) ^ (α - 1) = (f t) ^ (α - 2) * f t := by
        rw [← Real.rpow_add_one (hf_pos ht).ne']; congr 1; ring
      rw [hpow_split] at hcomb
      have hfac : (f t) ^ (α - 2) *
          ((1 - c₂ * α) * f t * f₂ t - c₂ * α * (α - 1) * f₁ t ^ 2) = 0 := by linarith
      linarith [(mul_eq_zero.mp hfac).resolve_left (Real.rpow_pos_of_pos (hf_pos ht) _).ne']
    have hden_pos : 0 < c₂ - c₁ ^ 2 := sub_pos.mpr hc₁_sq_lt_c₂
    set x : ℝ := c₁ * (c₁ - c₂) / (c₂ - c₁ ^ 2)
    have hx_pos : 0 < x := div_pos (mul_pos hc₁_pos (sub_pos.mpr hc₂_lt_c₁)) hden_pos
    have hx_ode : ∀ {t : ℝ}, 0 < t → x * f t * f₂ t = (x + 1) * f₁ t ^ 2 := fun {t} ht ↦ by
      have hraw := hode_raw ht
      rw [show 1 - c₂ * α = (c₁ - c₂) / c₁ by dsimp only [α]; field_simp [hc₁_pos.ne'],
        show c₂ * α * (α - 1) = c₂ * (1 - c₁) / c₁ ^ 2 by dsimp only [α]; field_simp [hc₁_pos.ne']]
        at hraw
      rw [show x + 1 = c₂ * (1 - c₁) / (c₂ - c₁ ^ 2) by
        dsimp only [x]; field_simp [hden_pos.ne']; ring]
      have hscaled : c₁ ^ 2 / (c₂ - c₁ ^ 2) * ((c₁ - c₂) / c₁ * f t * f₂ t) =
          c₁ ^ 2 / (c₂ - c₁ ^ 2) * (c₂ * (1 - c₁) / c₁ ^ 2 * f₁ t ^ 2) :=
        congrArg (fun z ↦ c₁ ^ 2 / (c₂ - c₁ ^ 2) * z) hraw
      have hL : c₁ ^ 2 / (c₂ - c₁ ^ 2) * ((c₁ - c₂) / c₁ * f t * f₂ t) = x * f t * f₂ t := by
        dsimp only [x]; field_simp [hc₁_pos.ne', hden_pos.ne']
      have hR : c₁ ^ 2 / (c₂ - c₁ ^ 2) * (c₂ * (1 - c₁) / c₁ ^ 2 * f₁ t ^ 2) =
          c₂ * (1 - c₁) / (c₂ - c₁ ^ 2) * f₁ t ^ 2 := by
        field_simp [hc₁_pos.ne', hden_pos.ne']
      linarith
    let k : ℝ → ℝ := fun t ↦ (f t) ^ (-1 / x)
    let k₁ : ℝ → ℝ := fun t ↦ -(1 / x) * (f t) ^ (-1 / x - 1) * f₁ t
    have hk_d1 : ∀ {t : ℝ}, 0 < t → HasDerivAt k (k₁ t) t := fun {t} ht ↦
      ((hf_props ht).2.2.2.1.rpow_const (Or.inl (hf_pos ht).ne')).congr_deriv (by dsimp [k₁]; ring)
    have hk₁_d0 : ∀ t > 0, HasDerivAt k₁ 0 t := fun t ht ↦ by
      have hfun : k₁ = fun s ↦ -(1 / x) * (((fun u ↦ (f u) ^ (-1 / x - 1)) * f₁) s) :=
        funext fun _ ↦ mul_assoc _ _ _
      rw [hfun]
      have hdrp : HasDerivAt (fun s ↦ (f s) ^ (-1 / x - 1))
          (f₁ t * (-1 / x - 1) * (f t) ^ (-1 / x - 1 - 1)) t :=
        (hf_props ht).2.2.2.1.rpow_const (Or.inl (hf_pos ht).ne')
      refine ((hdrp.mul (hf_props ht).2.2.2.2).const_mul (-(1 / x))).congr_deriv ?_
      have hrp_split : (f t) ^ (-1 / x - 1) = (f t) ^ (-1 / x - 1 - 1) * f t := by
        rw [← Real.rpow_add_one (hf_pos ht).ne']; congr 1; ring
      rw [hrp_split]
      have hker : (-1 / x - 1) * f₁ t ^ 2 + f t * f₂ t = 0 := by
        have hstep := hx_ode ht; field_simp [hx_pos.ne']; linarith
      calc -(1 / x) * (f₁ t * (-1 / x - 1) * (f t) ^ (-1 / x - 1 - 1) * f₁ t +
              (f t) ^ (-1 / x - 1 - 1) * f t * f₂ t)
          = -(1 / x) * (f t) ^ (-1 / x - 1 - 1) * ((-1 / x - 1) * f₁ t ^ 2 + f t * f₂ t) := by
              ring
        _ = 0 := by rw [hker, mul_zero]
    set s : ℝ := k₁ 1
    have hs_pos : 0 < s := by
      dsimp only [s, k₁]
      have hpos1 : 0 < (1 / x) * (f 1) ^ (-1 / x - 1) * (-f₁ 1) :=
        mul_pos (mul_pos (div_pos zero_lt_one hx_pos)
          (Real.rpow_pos_of_pos (hf_pos zero_lt_one) _)) (neg_pos.mpr (hf₁_neg zero_lt_one))
      linarith
    have hk_lin_d0 : ∀ t > 0, HasDerivAt (fun u ↦ k u - s * u) 0 t := fun t ht ↦ by
      refine ((hk_d1 ht).sub
        ((hasDerivAt_id t).const_mul s |>.congr_deriv (mul_one s))).congr_deriv ?_
      rw [eq_on_Ioi_of_hasDerivAt_zero hk₁_d0 ht, sub_self]
    set d : ℝ := k 1 - s * 1
    have hk_eq_lin : ∀ {t : ℝ}, 0 < t → k t = d + t * s := fun ht ↦ by
      have heq := eq_on_Ioi_of_hasDerivAt_zero hk_lin_d0 ht; dsimp only [d] at *; linarith
    have hd_eq_one : d = 1 := by
      have hk_lim : Tendsto k (𝓝[>] 0) (𝓝 1) := by
        have hcont := (Real.continuousAt_rpow_const 1 (-1 / x) (Or.inl one_ne_zero)).tendsto.comp
          (tendsto_laplace_nhdsGT_zero (g := fun u ↦ u) measurable_id (hμ_ae.mono fun _ hu ↦ hu.le))
        simpa only [Function.comp_def, Real.one_rpow] using hcont
      have hlin_lim : Tendsto k (𝓝[>] 0) (𝓝 d) := by
        have hc : Continuous fun t : ℝ ↦ d + t * s := by fun_prop
        have ht0 : Tendsto (fun t : ℝ ↦ d + t * s) (𝓝[>] 0) (𝓝 d) := by
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        exact ht0.congr' (eventually_of_mem self_mem_nhdsWithin
          fun _ (ht : 0 < _) ↦ (hk_eq_lin ht).symm)
      exact tendsto_nhds_unique hlin_lim hk_lim
    have hf_closed : ∀ {t : ℝ}, 0 < t → f t = (1 + t * s) ^ (-x) := fun {t} ht ↦ by
      have hkt : (f t) ^ (-1 / x) = 1 + t * s := by
        change k t = 1 + t * s; rw [hk_eq_lin ht, hd_eq_one]
      calc f t = (f t) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ = (f t) ^ ((-1 / x) * (-x)) := by congr 1; field_simp [hx_pos.ne']
        _ = ((f t) ^ (-1 / x)) ^ (-x) := Real.rpow_mul (hf_pos ht).le _ _
        _ = (1 + t * s) ^ (-x) := by rw [hkt]
    set y : ℝ := x * r
    have hy_pos : 0 < y := mul_pos hx_pos hr_pos
    have hg_closed : ∀ {t : ℝ}, 0 < t → g t = (1 + t * s) ^ (-y) := fun {t} ht ↦ by
      rw [hg_eq_rpow ht, hf_closed ht, ← Real.rpow_mul (by linarith [mul_pos ht hs_pos])]
      congr 1; dsimp only [y]; ring
    exact ⟨x, hx_pos, y, hy_pos, s, hs_pos,
      eq_gammaScaleMeasure_of_laplace hμ_pos hx_pos hs_pos hf_closed,
      eq_gammaScaleMeasure_of_laplace hν_pos hy_pos hs_pos hg_closed⟩
  · rintro ⟨x, hx, y, hy, s, hs, rfl, rfl⟩
    rw [gammaScaleMeasure_def, gammaScaleMeasure_def]
    exact (TauCeti.Probability.indepFun_div_add_gammaMeasure hx hy (inv_pos.mpr hs)).symm

/-- **Lukacs' 1955 Gamma Characterization Theorem (random-variable form)**: for independent,
almost surely positive, nonconstant random variables `X, Y : Ω → ℝ`, the sum `X + Y` and ratio
`X / (X + Y)` are independent if and only if `X` and `Y` follow Gamma distributions with a common
positive scale parameter `s > 0`. -/
theorem lukacs_gamma_characterization {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX_meas : AEMeasurable X P)
    (hY_meas : AEMeasurable Y P) (hXY : IndepFun X Y P)
    (hX_pos : ∀ᵐ ω ∂P, 0 < X ω) (hY_pos : ∀ᵐ ω ∂P, 0 < Y ω)
    (hX_nd : ∀ c : ℝ, ¬ (X =ᵐ[P] fun _ ↦ c)) (hY_nd : ∀ c : ℝ, ¬ (Y =ᵐ[P] fun _ ↦ c)) :
    IndepFun (fun ω ↦ X ω + Y ω) (fun ω ↦ X ω / (X ω + Y ω)) P ↔
      ∃ x > 0, ∃ y > 0, ∃ s > 0,
        HasLaw X (gammaScaleMeasure x s) P ∧ HasLaw Y (gammaScaleMeasure y s) P := by
  set μ : Measure ℝ := P.map X
  set ν : Measure ℝ := P.map Y
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hX_meas).mpr inferInstance
  let _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hY_meas).mpr inferInstance
  have hZ : HasLaw (fun ω ↦ (X ω, Y ω)) (μ.prod ν) P :=
    (indepFun_iff_hasLaw_prodMk_prod (⟨hX_meas, rfl⟩ : HasLaw X μ P) ⟨hY_meas, rfl⟩).mp hXY
  have hμ_pos : μ (Iic 0) = 0 := by
    rw [Measure.map_apply_of_aemeasurable hX_meas measurableSet_Iic]
    exact measure_mono_null (fun _ hx ↦ not_lt.mpr hx) (ae_iff.mp hX_pos)
  have hν_pos : ν (Iic 0) = 0 := by
    rw [Measure.map_apply_of_aemeasurable hY_meas measurableSet_Iic]
    exact measure_mono_null (fun _ hy ↦ not_lt.mpr hy) (ae_iff.mp hY_pos)
  have hμ_nd : ∀ c : ℝ, μ ≠ Measure.dirac c := fun c hdir ↦
    hX_nd c (HasLaw.ae_eq_of_dirac ⟨hX_meas, hdir⟩)
  have hν_nd : ∀ c : ℝ, ν ≠ Measure.dirac c := fun c hdir ↦
    hY_nd c (HasLaw.ae_eq_of_dirac ⟨hY_meas, hdir⟩)
  have hiff := indepFun_comp_iff_of_hasLaw hZ (f := fun p : ℝ × ℝ ↦ p.1 + p.2)
    (g := fun p : ℝ × ℝ ↦ p.1 / (p.1 + p.2)) (measurable_fst.add measurable_snd)
    (measurable_fst.div (measurable_fst.add measurable_snd))
  rw [hiff, lukacs_gamma_characterization_prod hμ_pos hν_pos hμ_nd hν_nd]
  exact ⟨fun ⟨x, hx, y, hy, s, hs, hμ, hν⟩ ↦ ⟨x, hx, y, hy, s, hs, ⟨hX_meas, hμ⟩, ⟨hY_meas, hν⟩⟩,
    fun ⟨x, hx, y, hy, s, hs, hX', hY'⟩ ↦ ⟨x, hx, y, hy, s, hs, hX'.map_eq, hY'.map_eq⟩⟩

end LukacsTheorem

/-! ### 3. Multiplicative Lukacs Beta--Gamma Product Corollary -/

section MultiplicativeLukacs

private lemma ae_ne_zero_of_indepFun_mul_one_sub_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A B : Ω → ℝ} (hA_meas : AEMeasurable A P)
    (hB_meas : AEMeasurable B P) (hAB : IndepFun A B P)
    (hA_pos : ∀ᵐ ω ∂P, 0 < A ω) (hB_mem : ∀ᵐ ω ∂P, B ω ∈ Icc (0 : ℝ) 1)
    (hB_nd : ∀ c : ℝ, ¬ (B =ᵐ[P] fun _ ↦ c))
    (hind : IndepFun (fun ω ↦ B ω * A ω) (fun ω ↦ (1 - B ω) * A ω) P) :
    ∀ᵐ ω ∂P, B ω ≠ 0 := by
  let φ : ℝ → ℝ := Set.indicator {0} 1
  have hφ_meas : Measurable φ := measurable_const.indicator (measurableSet_singleton 0)
  have hφ_int_B : Integrable (fun ω ↦ φ (B ω)) P :=
    Integrable.of_bound (hφ_meas.comp_aemeasurable hB_meas).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by dsimp only [φ]; by_cases h0 : B ω = 0 <;> simp [h0])
  have hφ_ae_eq : (fun ω ↦ φ (B ω * A ω)) =ᵐ[P] fun ω ↦ φ (B ω) := by
    filter_upwards [hA_pos] with ω hA
    dsimp only [φ]; by_cases hB : B ω = 0 <;> simp [hB, hA.ne']
  have hexp_int_A : Integrable (fun ω ↦ Real.exp (-A ω)) P :=
    Integrable.of_bound
      (Real.continuous_exp.measurable.comp_aemeasurable hA_meas.neg).aestronglyMeasurable 1
      (hA_pos.mono fun ω hA ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]; linarith)
  have hexp_int_1B : Integrable (fun ω ↦ Real.exp (-((1 - B ω) * A ω))) P :=
    Integrable.of_bound
      (Real.continuous_exp.measurable.comp_aemeasurable
        ((aemeasurable_const.sub hB_meas).mul hA_meas).neg).aestronglyMeasurable 1
      ((hA_pos.and hB_mem).mono fun ω ⟨hA, _, hB1⟩ ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]; nlinarith)
  have hI1 : ∫ ω, φ (B ω * A ω) * Real.exp (-((1 - B ω) * A ω)) ∂P =
      (∫ ω, φ (B ω) ∂P) * (∫ ω, Real.exp (-((1 - B ω) * A ω)) ∂P) := by
    have hind1 : IndepFun (fun ω ↦ φ (B ω * A ω)) (fun ω ↦ Real.exp (-((1 - B ω) * A ω))) P :=
      hind.comp hφ_meas (Real.continuous_exp.measurable.comp measurable_neg)
    have hmul : ∫ ω, φ (B ω * A ω) * Real.exp (-((1 - B ω) * A ω)) ∂P =
        (∫ ω, φ (B ω * A ω) ∂P) * (∫ ω, Real.exp (-((1 - B ω) * A ω)) ∂P) := by
      simpa only [Pi.mul_apply] using hind1.integral_mul_eq_mul_integral
        (hφ_meas.comp_aemeasurable (hB_meas.mul hA_meas)).aestronglyMeasurable
        hexp_int_1B.aestronglyMeasurable
    rw [hmul, integral_congr_ae hφ_ae_eq]
  have hI2 : ∫ ω, φ (B ω * A ω) * Real.exp (-((1 - B ω) * A ω)) ∂P =
      (∫ ω, φ (B ω) ∂P) * (∫ ω, Real.exp (-A ω) ∂P) := by
    have hae_prod : (fun ω ↦ φ (B ω * A ω) * Real.exp (-((1 - B ω) * A ω))) =ᵐ[P]
        fun ω ↦ φ (B ω) * Real.exp (-A ω) := by
      filter_upwards [hφ_ae_eq] with ω hω
      rw [hω]; dsimp only [φ]; by_cases hB : B ω = 0 <;> simp [hB]
    rw [integral_congr_ae hae_prod]
    have hind2 : IndepFun (fun ω ↦ φ (B ω)) (fun ω ↦ Real.exp (-A ω)) P :=
      hAB.symm.comp hφ_meas (Real.continuous_exp.measurable.comp measurable_neg)
    simpa only [Pi.mul_apply] using hind2.integral_mul_eq_mul_integral
      hφ_int_B.aestronglyMeasurable hexp_int_A.aestronglyMeasurable
  have hprod0 : (∫ ω, φ (B ω) ∂P) *
      (∫ ω, (Real.exp (-((1 - B ω) * A ω)) - Real.exp (-A ω)) ∂P) = 0 := by
    rw [integral_sub hexp_int_1B hexp_int_A]; linarith
  have hφ_int_zero : ∫ ω, φ (B ω) ∂P = 0 := by
    rcases mul_eq_zero.mp hprod0 with h0 | hdiff0
    · exact h0
    · exfalso
      have hdiff_nn : ∀ᵐ ω ∂P, 0 ≤ Real.exp (-((1 - B ω) * A ω)) - Real.exp (-A ω) := by
        filter_upwards [hA_pos, hB_mem] with ω hA ⟨hB0, _⟩
        exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae hdiff_nn
        (hexp_int_1B.sub hexp_int_A)).mp hdiff0
      refine hB_nd 0 ?_
      filter_upwards [hae0, hA_pos] with ω hω hA
      have hlin : -((1 - B ω) * A ω) = -A ω := Real.exp_injective (sub_eq_zero.mp hω)
      exact (mul_eq_zero.mp (by linarith : B ω * A ω = 0)).resolve_right hA.ne'
  have hφ_ae0 := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun ω ↦ by dsimp only [φ]; by_cases h0 : B ω = 0 <;> simp [h0])
    hφ_int_B).mp hφ_int_zero
  filter_upwards [hφ_ae0] with ω hω hB0
  dsimp only [Pi.zero_apply, φ] at hω
  simp [hB0] at hω

private lemma not_ae_eq_const_mul_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Ω → ℝ} (hA_meas : AEMeasurable A P)
    (hB_meas : AEMeasurable B P) (hAB : IndepFun A B P)
    (hA_pos : ∀ᵐ ω ∂P, 0 < A ω) (hB_mem : ∀ᵐ ω ∂P, B ω ∈ Icc (0 : ℝ) 1)
    (hB_nd : ∀ c : ℝ, ¬ (B =ᵐ[P] fun _ ↦ c)) (c : ℝ) :
    ¬ ((fun ω ↦ B ω * A ω) =ᵐ[P] fun _ ↦ c) := by
  intro hae
  have hB_eq : B =ᵐ[P] fun ω ↦ c / A ω := by
    filter_upwards [hae, hA_pos] with ω hω hA
    exact (eq_div_iff hA.ne').mpr hω
  have hB_int : Integrable B P :=
    Integrable.of_bound hB_meas.aestronglyMeasurable 1 (hB_mem.mono fun ω ⟨h0, h1⟩ ↦ by
      rw [Real.norm_of_nonneg h0]; exact h1)
  have hB2_int : Integrable (fun ω ↦ B ω ^ 2) P :=
    Integrable.of_bound (hB_meas.pow_const 2).aestronglyMeasurable 1
      (hB_mem.mono fun ω ⟨h0, h1⟩ ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith)
  have hind_BcA : IndepFun B (fun ω ↦ c / A ω) P :=
    hAB.symm.comp measurable_id (measurable_const.div measurable_id)
  have hsq : ∫ ω, B ω ^ 2 ∂P = (∫ ω, B ω ∂P) ^ 2 := by
    have hmul_ae : (fun ω ↦ B ω ^ 2) =ᵐ[P] fun ω ↦ B ω * (c / A ω) :=
      hB_eq.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [sq, ← hω]
    have hmul_int : ∫ ω, B ω * (c / A ω) ∂P = (∫ ω, B ω ∂P) * (∫ ω, c / A ω ∂P) := by
      simpa only [Pi.mul_apply] using hind_BcA.integral_mul_eq_mul_integral
        hB_meas.aestronglyMeasurable (aemeasurable_const.div hA_meas).aestronglyMeasurable
    rw [integral_congr_ae hmul_ae, hmul_int, integral_congr_ae hB_eq.symm, sq]
  set m : ℝ := ∫ ω, B ω ∂P
  obtain ⟨hsub_int, hint_sq⟩ := integral_sub_const_sq_eq hB_int hB2_int m
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    hsub_int).mp (by linarith)
  exact hB_nd m (hae0.mono fun ω hω ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hω))

/-- **Forward multiplicative Lukacs joint law**: for independent `A ~ gammaScaleMeasure (x + y) s`
and `B ~ betaMeasure x y` (`0 < x, y, s`), the pair `(B * A, (1 - B) * A)` has joint law
`(gammaScaleMeasure x s).prod (gammaScaleMeasure y s)`. -/
theorem lukacs_beta_gamma_product_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A B : Ω → ℝ} {x y s : ℝ} (hx : 0 < x) (hy : 0 < y) (hs : 0 < s) (hAB : IndepFun A B P)
    (hA : HasLaw A (gammaScaleMeasure (x + y) s) P) (hB : HasLaw B (betaMeasure x y) P) :
    HasLaw (fun ω ↦ (B ω * A ω, (1 - B ω) * A ω))
      ((gammaScaleMeasure x s).prod (gammaScaleMeasure y s)) P := by
  let _ := isProbabilityMeasure_gammaScaleMeasure hx hs
  let _ := isProbabilityMeasure_gammaScaleMeasure hy hs
  let _ := isProbabilityMeasure_gammaScaleMeasure (add_pos hx hy) hs
  let _ := isProbabilityMeasureBeta hx hy
  let _ : IsProbabilityMeasure P := hA.isProbabilityMeasure
  have hAB_law : HasLaw (fun ω ↦ (A ω, B ω))
      ((gammaScaleMeasure (x + y) s).prod (betaMeasure x y)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hA hB).mp hAB
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.2 * p.1, (1 - p.2) * p.1)
  have hΦ_meas : Measurable Φ :=
    (measurable_snd.mul measurable_fst).prodMk
      ((measurable_const.sub measurable_snd).mul measurable_fst)
  have hpush : ((gammaScaleMeasure (x + y) s).prod (betaMeasure x y)).map Φ =
      (gammaScaleMeasure x s).prod (gammaScaleMeasure y s) := by
    let ρ : Measure (ℝ × ℝ) := (gammaScaleMeasure x s).prod (gammaScaleMeasure y s)
    have hdivadd : ρ.map (fun z : ℝ × ℝ ↦ (z.1 + z.2, z.1 / (z.1 + z.2))) =
        (gammaScaleMeasure (x + y) s).prod (betaMeasure x y) := by
      have hraw := TauCeti.Probability.map_div_add_prod_gammaMeasure hx hy (inv_pos.mpr hs)
      have hsw := congrArg (Measure.map Prod.swap) hraw
      rw [Measure.map_map measurable_swap (by fun_prop), Measure.prod_swap] at hsw
      simpa only [ρ, gammaScaleMeasure_def, Function.comp_def, Prod.swap_prod_mk] using hsw
    rw [← hdivadd, Measure.map_map hΦ_meas (by fun_prop)]
    have hae : (Φ ∘ fun z : ℝ × ℝ ↦ (z.1 + z.2, z.1 / (z.1 + z.2))) =ᵐ[ρ] id := by
      have hprod_ae : ∀ᵐ z ∂ρ, z ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
        simpa only [ρ, gammaScaleMeasure_def] using
          TauCeti.Probability.ae_mem_prod_Ioi_gammaMeasure (a := x) (r := s⁻¹) (b := y) (s := s⁻¹)
      filter_upwards [hprod_ae] with z ⟨hz1, hz2⟩
      have hsum : z.1 + z.2 ≠ 0 := (add_pos hz1 hz2).ne'
      simp only [Function.comp_apply, Φ, id_eq]
      ext
      · exact div_mul_cancel₀ z.1 hsum
      · rw [sub_mul, one_mul, div_mul_cancel₀ z.1 hsum]; ring
    exact (Measure.map_congr hae).trans Measure.map_id
  have hΦ_law : HasLaw Φ ((gammaScaleMeasure x s).prod (gammaScaleMeasure y s))
      ((gammaScaleMeasure (x + y) s).prod (betaMeasure x y)) :=
    ⟨hΦ_meas.aemeasurable, hpush⟩
  exact hΦ_law.comp hAB_law

/-- For independent `A ~ gammaScaleMeasure (x + y) s` and `B ~ betaMeasure x y` (`0 < x, y, s`),
the variables `B * A` and `(1 - B) * A` are independent. -/
theorem lukacs_beta_gamma_product_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A B : Ω → ℝ} {x y s : ℝ} (hx : 0 < x) (hy : 0 < y) (hs : 0 < s) (hAB : IndepFun A B P)
    (hA : HasLaw A (gammaScaleMeasure (x + y) s) P) (hB : HasLaw B (betaMeasure x y) P) :
    IndepFun (fun ω ↦ B ω * A ω) (fun ω ↦ (1 - B ω) * A ω) P := by
  let _ := isProbabilityMeasure_gammaScaleMeasure hx hs
  let _ := isProbabilityMeasure_gammaScaleMeasure hy hs
  let _ := isProbabilityMeasure_gammaScaleMeasure (add_pos hx hy) hs
  let _ : IsProbabilityMeasure P := hA.isProbabilityMeasure
  have hjoint := lukacs_beta_gamma_product_law hx hy hs hAB hA hB
  exact (indepFun_iff_hasLaw_prodMk_prod (measurePreserving_fst.hasLaw.comp hjoint)
    (measurePreserving_snd.hasLaw.comp hjoint)).mpr hjoint

/-- For independent `A ~ gammaScaleMeasure (x + y) s` and `B ~ betaMeasure x y` (`0 < x, y, s`),
the product `B * A` has law `gammaScaleMeasure x s`. -/
theorem lukacs_beta_gamma_product_fst_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A B : Ω → ℝ} {x y s : ℝ} (hx : 0 < x) (hy : 0 < y) (hs : 0 < s) (hAB : IndepFun A B P)
    (hA : HasLaw A (gammaScaleMeasure (x + y) s) P) (hB : HasLaw B (betaMeasure x y) P) :
    HasLaw (fun ω ↦ B ω * A ω) (gammaScaleMeasure x s) P := by
  let _ := isProbabilityMeasure_gammaScaleMeasure hx hs
  let _ := isProbabilityMeasure_gammaScaleMeasure hy hs
  exact measurePreserving_fst.hasLaw.comp (lukacs_beta_gamma_product_law hx hy hs hAB hA hB)

/-- For independent `A ~ gammaScaleMeasure (x + y) s` and `B ~ betaMeasure x y` (`0 < x, y, s`),
the complementary product `(1 - B) * A` has law `gammaScaleMeasure y s`. -/
theorem lukacs_beta_gamma_product_snd_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A B : Ω → ℝ} {x y s : ℝ} (hx : 0 < x) (hy : 0 < y) (hs : 0 < s) (hAB : IndepFun A B P)
    (hA : HasLaw A (gammaScaleMeasure (x + y) s) P) (hB : HasLaw B (betaMeasure x y) P) :
    HasLaw (fun ω ↦ (1 - B ω) * A ω) (gammaScaleMeasure y s) P := by
  let _ := isProbabilityMeasure_gammaScaleMeasure hx hs
  let _ := isProbabilityMeasure_gammaScaleMeasure hy hs
  exact measurePreserving_snd.hasLaw.comp (lukacs_beta_gamma_product_law hx hy hs hAB hA hB)

/-- **Multiplicative Lukacs Beta--Gamma Characterization**: for independent random variables
`A, B : Ω → ℝ` with `0 < A` a.s., `B ∈ [0, 1]` a.s., and `B` nonconstant, the products `B * A`
and `(1 - B) * A` are independent if and only if there exist `x, y, s > 0` such that
`A ~ gammaScaleMeasure (x + y) s` and `B ~ betaMeasure x y` (nonconstancy of `A` is automatic
from independence of `B * A` and `(1 - B) * A` when `B` is nonconstant). -/
theorem lukacs_beta_gamma_product_characterization {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Ω → ℝ} (hA_meas : AEMeasurable A P)
    (hB_meas : AEMeasurable B P) (hAB : IndepFun A B P)
    (hA_pos : ∀ᵐ ω ∂P, 0 < A ω) (hB_mem : ∀ᵐ ω ∂P, B ω ∈ Icc (0 : ℝ) 1)
    (hB_nd : ∀ c : ℝ, ¬ (B =ᵐ[P] fun _ ↦ c)) :
    IndepFun (fun ω ↦ B ω * A ω) (fun ω ↦ (1 - B ω) * A ω) P ↔
      ∃ x > 0, ∃ y > 0, ∃ s > 0,
        HasLaw A (gammaScaleMeasure (x + y) s) P ∧ HasLaw B (betaMeasure x y) P := by
  constructor
  · intro hind
    have hB_ne0 : ∀ᵐ ω ∂P, B ω ≠ 0 :=
      ae_ne_zero_of_indepFun_mul_one_sub_mul hA_meas hB_meas hAB hA_pos hB_mem hB_nd hind
    have h1B_meas : AEMeasurable (fun ω ↦ 1 - B ω) P := aemeasurable_const.sub hB_meas
    have hAB' : IndepFun A (fun ω ↦ 1 - B ω) P :=
      hAB.comp measurable_id (measurable_const.sub measurable_id)
    have h1B_mem : ∀ᵐ ω ∂P, 1 - B ω ∈ Icc (0 : ℝ) 1 :=
      hB_mem.mono fun _ ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩
    have h1B_nd : ∀ c : ℝ, ¬ ((fun ω ↦ 1 - B ω) =ᵐ[P] fun _ ↦ c) := fun c hc ↦
      hB_nd (1 - c) (hc.mono fun _ hω ↦ by dsimp only at hω; linarith)
    have hind' : IndepFun (fun ω ↦ (1 - B ω) * A ω) (fun ω ↦ (1 - (1 - B ω)) * A ω) P := by
      simpa only [sub_sub_cancel] using hind.symm
    have h1B_ne0 : ∀ᵐ ω ∂P, 1 - B ω ≠ 0 :=
      ae_ne_zero_of_indepFun_mul_one_sub_mul hA_meas h1B_meas hAB' hA_pos h1B_mem h1B_nd hind'
    have hX_pos : ∀ᵐ ω ∂P, 0 < B ω * A ω := by
      filter_upwards [hA_pos, hB_mem, hB_ne0] with ω hA ⟨hB0, _⟩ hne
      exact mul_pos (lt_of_le_of_ne hB0 hne.symm) hA
    have hY_pos : ∀ᵐ ω ∂P, 0 < (1 - B ω) * A ω := by
      filter_upwards [hA_pos, h1B_mem, h1B_ne0] with ω hA ⟨h0, _⟩ hne
      exact mul_pos (lt_of_le_of_ne h0 hne.symm) hA
    have hX_nd : ∀ c : ℝ, ¬ ((fun ω ↦ B ω * A ω) =ᵐ[P] fun _ ↦ c) :=
      not_ae_eq_const_mul_of_indepFun hA_meas hB_meas hAB hA_pos hB_mem hB_nd
    have hY_nd : ∀ c : ℝ, ¬ ((fun ω ↦ (1 - B ω) * A ω) =ᵐ[P] fun _ ↦ c) :=
      not_ae_eq_const_mul_of_indepFun hA_meas h1B_meas hAB' hA_pos h1B_mem h1B_nd
    have hsum_eq : (fun ω ↦ B ω * A ω + (1 - B ω) * A ω) = A := funext fun ω ↦ by ring
    have hrat_ae : (fun ω ↦ B ω * A ω / (B ω * A ω + (1 - B ω) * A ω)) =ᵐ[P] B := by
      filter_upwards [hA_pos] with ω hA
      rw [show B ω * A ω + (1 - B ω) * A ω = A ω by ring, mul_div_cancel_right₀ _ hA.ne']
    have hind_sr : IndepFun (fun ω ↦ B ω * A ω + (1 - B ω) * A ω)
        (fun ω ↦ B ω * A ω / (B ω * A ω + (1 - B ω) * A ω)) P := by
      rw [hsum_eq]; exact hAB.congr EventuallyEq.rfl hrat_ae.symm
    obtain ⟨x, hx, y, hy, s, hs, hX_law, hY_law⟩ :=
      (lukacs_gamma_characterization (hB_meas.mul hA_meas) (h1B_meas.mul hA_meas) hind
        hX_pos hY_pos hX_nd hY_nd).mp hind_sr
    have hA_law : HasLaw A (gammaScaleMeasure (x + y) s) P := by
      simpa only [hsum_eq] using lukacs_gamma_sum_law hx hy hs hind hX_law hY_law
    have hB_law : HasLaw B (betaMeasure x y) P :=
      (lukacs_gamma_ratio_law hx hy hs hind hX_law hY_law).congr hrat_ae.symm
    exact ⟨x, hx, y, hy, s, hs, hA_law, hB_law⟩
  · rintro ⟨x, hx, y, hy, s, hs, hA_law, hB_law⟩
    exact lukacs_beta_gamma_product_indepFun hx hy hs hAB hA_law hB_law

end MultiplicativeLukacs

/-! ### 4. Concrete Witnesses and Distinct-Scale Sharpness -/

section Witnesses

/-- **Nontrivial positive witness**: `gammaScaleMeasure 2 3` and `gammaScaleMeasure 5 3` satisfy
all standing hypotheses of Lukacs' theorem, with `(p.1 + p.2, p.1 / (p.1 + p.2))` distributed as
`(gammaScaleMeasure 7 3).prod (betaMeasure 2 5)`. -/
theorem lukacs_gamma_two_five_witness :
    let μ := gammaScaleMeasure 2 3
    let ν := gammaScaleMeasure 5 3
    let ρ := μ.prod ν
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ (Iic 0) = 0 ∧ ν (Iic 0) = 0 ∧
      (∀ c : ℝ, μ ≠ Measure.dirac c) ∧ (∀ c : ℝ, ν ≠ Measure.dirac c) ∧
      HasLaw (fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1 / (p.1 + p.2)))
        ((gammaScaleMeasure 7 3).prod (betaMeasure 2 5)) ρ ∧
      IndepFun (fun p : ℝ × ℝ ↦ p.1 + p.2) (fun p : ℝ × ℝ ↦ p.1 / (p.1 + p.2)) ρ := by
  intro μ ν ρ
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h5 : (0 : ℝ) < 5 := by norm_num
  have h3 : (0 : ℝ) < 3 := by norm_num
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_gammaScaleMeasure h2 h3
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_gammaScaleMeasure h5 h3
  have hind_fs : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd ρ := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    simp [ρ]
  have hjoint := lukacs_gamma_sum_ratio_law h2 h5 h3 hind_fs
    measurePreserving_fst.hasLaw measurePreserving_snd.hasLaw
  rw [show (2 : ℝ) + 5 = 7 by norm_num] at hjoint
  exact ⟨inferInstance, inferInstance, gammaScaleMeasure_Iic_zero 2 3,
    gammaScaleMeasure_Iic_zero 5 3, (isGammaLaw_gammaScaleMeasure h2 h3).ne_dirac,
    (isGammaLaw_gammaScaleMeasure h5 h3).ne_dirac, hjoint,
    lukacs_gamma_indepFun_sum_ratio h2 h5 h3 hind_fs
      measurePreserving_fst.hasLaw measurePreserving_snd.hasLaw⟩

/-- **Distinct-scale sharpness**: the product of `gammaScaleMeasure 1 1` and
`gammaScaleMeasure 1 2` (two Gamma laws with distinct scale parameters `1 ≠ 2`) does not have
independent sum and ratio. -/
theorem not_indepFun_sum_div_of_distinct_scale :
    ¬ IndepFun (fun p : ℝ × ℝ ↦ p.1 + p.2) (fun p : ℝ × ℝ ↦ p.1 / (p.1 + p.2))
        ((gammaScaleMeasure 1 1).prod (gammaScaleMeasure 1 2)) := by
  intro hind
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have h2 : (0 : ℝ) < 2 := zero_lt_two
  let _ : IsProbabilityMeasure (gammaScaleMeasure 1 1) :=
    isProbabilityMeasure_gammaScaleMeasure h1 h1
  let _ : IsProbabilityMeasure (gammaScaleMeasure 1 2) :=
    isProbabilityMeasure_gammaScaleMeasure h1 h2
  obtain ⟨x, hx, y, hy, s, hs, hμ, hν⟩ := (lukacs_gamma_characterization_prod
    (gammaScaleMeasure_Iic_zero 1 1) (gammaScaleMeasure_Iic_zero 1 2)
    (isGammaLaw_gammaScaleMeasure h1 h1).ne_dirac
    (isGammaLaw_gammaScaleMeasure h1 h2).ne_dirac).mp hind
  have hs1 : s = 1 := ((gammaScaleMeasure_eq_iff h1 h1 hx hs).mp hμ).2.symm
  have hs2 : s = 2 := ((gammaScaleMeasure_eq_iff h1 h2 hy hs).mp hν).2.symm
  linarith

end Witnesses

end ProbabilityTheory
