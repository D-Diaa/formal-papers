module

public import PaperLib.InformationTheory.FisherInformation.Location
public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import PaperLib.Statistics.Bayesian.SmoothedNegentropy
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.Basic

import PaperLib.InformationTheory.FisherInformation.StamInequality
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Differential Entropy, Gaussian Maximum Entropy, and Stam's Isoperimetric Inequality

Differential entropy `relDiffEntropy m μ = -TauCeti.boltzmannEntropy m μ` and `diffEntropy μ` on
`ℝ`, Gaussian maximum entropy, de Bruijn's identity, and Stam's isoperimetric inequality.

## Main declarations

- `InformationTheory.relDiffEntropy`, `InformationTheory.diffEntropy`,
  `InformationTheory.relDiffEntropy_prod`, `InformationTheory.diffEntropy_map_affine`,
  `InformationTheory.diffEntropy_gaussianReal`, `InformationTheory.diffEntropy_eq_iff_gaussianReal`.
- `InformationTheory.hasDerivAt_toReal_diffEntropy_conv_gaussianReal`,
  `InformationTheory.HasLocationScore.two_pi_exp_one_le_exp_mul_locationFisherInfo`,
  `InformationTheory.HasLocationScore.two_pi_exp_one_eq_exp_mul_locationFisherInfo_iff`.
-/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace InformationTheory

/-- The *differential entropy* `h_m(μ) = -Ent_m(μ) ∈ [-∞, +∞]` of `μ` relative to `m`. -/
noncomputable def relDiffEntropy {X : Type*} [MeasurableSpace X] (m μ : Measure X) : EReal :=
  -TauCeti.boltzmannEntropy m μ

/-- Definitional unfolding of `relDiffEntropy` as `-TauCeti.boltzmannEntropy`. -/
theorem relDiffEntropy_def {X : Type*} [MeasurableSpace X] (m μ : Measure X) : relDiffEntropy m μ =
    -TauCeti.boltzmannEntropy m μ := rfl

/-- Differential entropy of the zero measure relative to `m` vanishes. -/
@[simp, grind =] theorem relDiffEntropy_zero_measure {X : Type*} [MeasurableSpace X] (m : Measure X)
    : relDiffEntropy m 0 = 0 := by simp [relDiffEntropy_def]

/-- Differential entropy of a `σ`-finite reference measure `m` relative to itself vanishes. -/
@[simp, grind =] theorem relDiffEntropy_self {X : Type*} [MeasurableSpace X] (m : Measure X)
    [SigmaFinite m] : relDiffEntropy m m = 0 := by simp [relDiffEntropy_def]

/-- The *Lebesgue differential entropy* `h(μ) = h_volume(μ) ∈ [-∞, +∞]` on `ℝ`. -/
noncomputable def diffEntropy (μ : Measure ℝ) : EReal := relDiffEntropy volume μ

/-- Definitional unfolding of `diffEntropy` as `relDiffEntropy volume μ`. -/
theorem diffEntropy_def (μ : Measure ℝ) : diffEntropy μ = relDiffEntropy volume μ := rfl

/-- Lebesgue differential entropy of the zero measure vanishes. -/
@[simp, grind =] theorem diffEntropy_zero : diffEntropy 0 = 0 := by simp [diffEntropy_def]

/-- Every Dirac point mass on `ℝ` has Lebesgue differential entropy `⊥`. -/
@[simp, grind =] theorem diffEntropy_dirac (x : ℝ) : diffEntropy (Measure.dirac x) = ⊥ := by
  simp [diffEntropy_def, relDiffEntropy_def, TauCeti.boltzmannEntropy_of_not_absolutelyContinuous
    fun h ↦ one_ne_zero ((by simp : Measure.dirac x {x} = 1).symm.trans (h (measure_singleton x)))]

/-- If `μ ≪ m` and `ρ log ρ` is integrable against `m`, `relDiffEntropy m μ = -∫ ρ log ρ dm`. -/
theorem relDiffEntropy_of_integrable {X : Type*} [MeasurableSpace X] {m μ : Measure X} (h : μ ≪ m)
    (hi : Integrable (fun x ↦ (μ.rnDeriv m x).toReal * Real.log (μ.rnDeriv m x).toReal) m) :
    relDiffEntropy m μ = ((-∫ x, (μ.rnDeriv m x).toReal * Real.log (μ.rnDeriv m x).toReal ∂m : ℝ) :
    EReal) := by rw [relDiffEntropy_def, TauCeti.boltzmannEntropy_of_integrable h hi, EReal.coe_neg]

/-- Under `μ ≪ m` for `σ`-finite `m, μ` and integrable `ρ log ρ`, `h_m(μ) = -∫ llr μ m dμ`. -/
theorem relDiffEntropy_eq_neg_integral_llr {X : Type*} [MeasurableSpace X] {m μ : Measure X}
    [SigmaFinite m] [SigmaFinite μ] (h : μ ≪ m) (hi : Integrable (fun x ↦ (μ.rnDeriv m x).toReal *
    Real.log (μ.rnDeriv m x).toReal) m) :
    relDiffEntropy m μ = ((-∫ x, llr μ m x ∂μ : ℝ) : EReal) := by
  rw [relDiffEntropy_of_integrable h hi, show ∫ x, (μ.rnDeriv m x).toReal *
    Real.log (μ.rnDeriv m x).toReal ∂m = ∫ x, llr μ m x ∂μ from integral_rnDeriv_smul h]

/-- If `μ` is not absolutely continuous with respect to `m`, then `relDiffEntropy m μ = ⊥`. -/
theorem relDiffEntropy_of_not_absolutelyContinuous {X : Type*} [MeasurableSpace X] {m μ : Measure X}
    [μ.HaveLebesgueDecomposition m] (h : ¬ μ ≪ m) : relDiffEntropy m μ = ⊥ := by
  rw [relDiffEntropy_def, TauCeti.boltzmannEntropy_of_not_absolutelyContinuous h]; simp

/-- **Finite-reference relative-entropy bridge**: `h_m(μ) = log m(X) - D(μ ‖ m(X)⁻¹ • m)`. -/
theorem relDiffEntropy_eq_log_measureReal_univ_sub_klDiv {X : Type*} [MeasurableSpace X] (m μ :
    Measure X) [IsFiniteMeasure m] [NeZero m] [IsProbabilityMeasure μ] : relDiffEntropy m μ =
    (Real.log (m.real Set.univ) : EReal) - (klDiv μ ((m Set.univ)⁻¹ • m) : EReal) := by
  have htilt := TauCeti.klDiv_tilted_eq_boltzmannEntropy (m := m) (μ := μ) (f := (0 : X → ℝ))
    (by simp) (integrable_zero _ _ _)
  simp only [tilted_zero', Pi.zero_apply, integral_zero, EReal.coe_zero, sub_zero, Real.exp_zero,
    integral_const, smul_eq_mul, mul_one, probReal_univ, one_mul] at htilt
  rw [show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, EReal.add_sub_cancel_right] at htilt
  have hneg := congrArg Neg.neg (EReal.sub_coe_eq_iff_eq_add_coe.mpr htilt)
  rwa [EReal.neg_sub_coe, ← relDiffEntropy_def, eq_comm] at hneg

/-- **Finite-reference differential entropy upper bound**: `h_m(μ) ≤ log (m.real univ)`. -/
theorem relDiffEntropy_le_log_measureReal_univ {X : Type*} [MeasurableSpace X] (m μ : Measure X)
    [IsFiniteMeasure m] [NeZero m] [IsProbabilityMeasure μ] :
    relDiffEntropy m μ ≤ Real.log (m.real Set.univ) :=
  relDiffEntropy_eq_log_measureReal_univ_sub_klDiv m μ ▸ EReal.sub_le_of_le_add
    (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _))

/-- **Equality in the finite-reference upper bound**: `h_m(μ) = log m(X) ↔ μ = m(X)⁻¹ • m`. -/
theorem relDiffEntropy_eq_log_measureReal_univ_iff {X : Type*} [MeasurableSpace X] (m μ : Measure X)
    [IsFiniteMeasure m] [NeZero m] [IsProbabilityMeasure μ] : relDiffEntropy m μ = Real.log (m.real
    Set.univ) ↔ μ = (m Set.univ)⁻¹ • m := by
  let _ : IsProbabilityMeasure ((m Set.univ)⁻¹ • m) := ⟨by
    rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel (NeZero.ne _) (measure_ne_top m _)]⟩
  rw [relDiffEntropy_eq_log_measureReal_univ_sub_klDiv]
  set L := Real.log (m.real Set.univ); set D := klDiv μ ((m Set.univ)⁻¹ • m)
  suffices ((L : EReal) - (D : EReal) = (L : EReal) ↔ D = 0) by rw [this, klDiv_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩; rcases eq_or_ne D ∞ with hD | hD
  · rw [hD, EReal.coe_ennreal_top, EReal.sub_top] at h; exact absurd h (EReal.bot_lt_coe L).ne
  · rw [← EReal.coe_ennreal_toReal hD, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at h
    rw [← ENNReal.ofReal_toReal hD, show D.toReal = 0 by linarith, ENNReal.ofReal_zero]

private lemma boltzmannEntropy_prod_aux {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    {m₁ μ₁ : Measure X₁} {m₂ μ₂ : Measure X₂} [SigmaFinite m₁] [SigmaFinite m₂]
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (h₁ : μ₁ ≪ m₁) (h₂ : μ₂ ≪ m₂) (hi₁ :
    Integrable (fun x ↦ (μ₁.rnDeriv m₁ x).toReal * Real.log (μ₁.rnDeriv m₁ x).toReal) m₁) (hi₂ :
    Integrable (fun x ↦ (μ₂.rnDeriv m₂ x).toReal * Real.log (μ₂.rnDeriv m₂ x).toReal) m₂) :
    Integrable (fun p : X₁ × X₂ ↦ ((μ₁.prod μ₂).rnDeriv (m₁.prod m₂) p).toReal * Real.log ((μ₁.prod
    μ₂).rnDeriv (m₁.prod m₂) p).toReal) (m₁.prod m₂) ∧ TauCeti.boltzmannEntropy (m₁.prod m₂)
    (μ₁.prod μ₂) = TauCeti.boltzmannEntropy m₁ μ₁ + TauCeti.boltzmannEntropy m₂ μ₂ := by
  have hrn : (μ₁.prod μ₂).rnDeriv (m₁.prod m₂) =ᵐ[m₁.prod m₂]
      fun p ↦ μ₁.rnDeriv m₁ p.1 * μ₂.rnDeriv m₂ p.2 := by
    have hwd : μ₁.prod μ₂ =
        (m₁.prod m₂).withDensity (fun p ↦ μ₁.rnDeriv m₁ p.1 * μ₂.rnDeriv m₂ p.2) := by
      conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ₁ m₁ h₁,
        ← Measure.withDensity_rnDeriv_eq μ₂ m₂ h₂]
      exact prod_withDensity (Measure.measurable_rnDeriv μ₁ m₁) (Measure.measurable_rnDeriv μ₂ m₂)
    exact hwd ▸ Measure.rnDeriv_withDensity (m₁.prod m₂) (((Measure.measurable_rnDeriv μ₁ m₁).comp
      measurable_fst).mul ((Measure.measurable_rnDeriv μ₂ m₂).comp measurable_snd))
  have hsplit (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      (a * b) * Real.log (a * b) = (a * Real.log a) * b + a * (b * Real.log b) := by
    rcases ha.eq_or_lt with rfl | ha'; · simp
    rcases hb.eq_or_lt with rfl | hb' <;> [simp; (rw [Real.log_mul ha'.ne' hb'.ne']; ring)]
  have hae : (fun p : X₁ × X₂ ↦ ((μ₁.prod μ₂).rnDeriv (m₁.prod m₂) p).toReal *
      Real.log ((μ₁.prod μ₂).rnDeriv (m₁.prod m₂) p).toReal) =ᵐ[m₁.prod m₂]
      fun p ↦ ((μ₁.rnDeriv m₁ p.1).toReal * Real.log (μ₁.rnDeriv m₁ p.1).toReal) *
        (μ₂.rnDeriv m₂ p.2).toReal + (μ₁.rnDeriv m₁ p.1).toReal *
        ((μ₂.rnDeriv m₂ p.2).toReal * Real.log (μ₂.rnDeriv m₂ p.2).toReal) := hrn.mono fun p hp ↦ by
    change ((μ₁.prod μ₂).rnDeriv (m₁.prod m₂) p).toReal * Real.log ((μ₁.prod μ₂).rnDeriv (m₁.prod
      m₂) p).toReal = _
    change (μ₁.prod μ₂).rnDeriv (m₁.prod m₂) p = μ₁.rnDeriv m₁ p.1 * μ₂.rnDeriv m₂ p.2 at hp
    rw [hp, ENNReal.toReal_mul, hsplit _ _ ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  have h₁_int := hi₁.mul_prod (Measure.integrable_toReal_rnDeriv (μ := μ₂) (ν := m₂))
  have h₂_int := (Measure.integrable_toReal_rnDeriv (μ := μ₁) (ν := m₁)).mul_prod hi₂
  refine ⟨(h₁_int.add h₂_int).congr hae.symm, ?_⟩
  rw [TauCeti.boltzmannEntropy_of_integrable (h₁.prod h₂) ((h₁_int.add h₂_int).congr hae.symm),
    TauCeti.boltzmannEntropy_of_integrable h₁ hi₁, TauCeti.boltzmannEntropy_of_integrable h₂ hi₂,
    integral_congr_ae hae, integral_add h₁_int h₂_int, integral_prod_mul (f := fun x ↦ (μ₁.rnDeriv
    m₁ x).toReal * Real.log (μ₁.rnDeriv m₁ x).toReal) (g := fun y ↦ (μ₂.rnDeriv m₂ y).toReal),
    integral_prod_mul (f := fun x ↦ (μ₁.rnDeriv m₁ x).toReal) (g := fun y ↦ (μ₂.rnDeriv m₂ y).toReal
    * Real.log (μ₂.rnDeriv m₂ y).toReal), Measure.integral_toReal_rnDeriv h₂,
    Measure.integral_toReal_rnDeriv h₁, probReal_univ, probReal_univ, mul_one, one_mul,
    EReal.coe_add]

/-- Integrability of the product Boltzmann integrand for `μ₁.prod μ₂` relative to `m₁.prod m₂`. -/
theorem integrable_rnDeriv_mul_log_prod {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    {m₁ μ₁ : Measure X₁} {m₂ μ₂ : Measure X₂} [SigmaFinite m₁] [SigmaFinite m₂]
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (h₁ : μ₁ ≪ m₁) (h₂ : μ₂ ≪ m₂) (hi₁ :
    Integrable (fun x ↦ (μ₁.rnDeriv m₁ x).toReal * Real.log (μ₁.rnDeriv m₁ x).toReal) m₁) (hi₂ :
    Integrable (fun x ↦ (μ₂.rnDeriv m₂ x).toReal * Real.log (μ₂.rnDeriv m₂ x).toReal) m₂) :
    Integrable (fun p : X₁ × X₂ ↦ ((μ₁.prod μ₂).rnDeriv (m₁.prod m₂) p).toReal * Real.log ((μ₁.prod
    μ₂).rnDeriv (m₁.prod m₂) p).toReal) (m₁.prod m₂) := (boltzmannEntropy_prod_aux h₁ h₂ hi₁ hi₂).1

/-- **Independent product additivity**: `h_{m₁ ⊗ m₂}(μ₁ ⊗ μ₂) = h_{m₁}(μ₁) + h_{m₂}(μ₂)`. -/
theorem relDiffEntropy_prod {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂] {m₁ μ₁ :
    Measure X₁} {m₂ μ₂ : Measure X₂} [SigmaFinite m₁] [SigmaFinite m₂] [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] (h₁ : μ₁ ≪ m₁) (h₂ : μ₂ ≪ m₂) (hi₁ : Integrable (fun x ↦ (μ₁.rnDeriv
    m₁ x).toReal * Real.log (μ₁.rnDeriv m₁ x).toReal) m₁) (hi₂ : Integrable (fun x ↦ (μ₂.rnDeriv m₂
    x).toReal * Real.log (μ₂.rnDeriv m₂ x).toReal) m₂) : relDiffEntropy (m₁.prod m₂) (μ₁.prod μ₂) =
    relDiffEntropy m₁ μ₁ + relDiffEntropy m₂ μ₂ := by
  rw [relDiffEntropy_def, relDiffEntropy_def, relDiffEntropy_def, (boltzmannEntropy_prod_aux h₁ h₂
    hi₁ hi₂).2, TauCeti.boltzmannEntropy_of_integrable h₁ hi₁,
    TauCeti.boltzmannEntropy_of_integrable h₂ hi₂, ← EReal.coe_add, ← EReal.coe_neg, ←
    EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add, neg_add_rev, add_comm]

private lemma boltzmannEntropy_map_measurableEmbedding {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {m μ : Measure X} [SigmaFinite m] [SigmaFinite μ] {f : X → Y} (hf :
    MeasurableEmbedding f) : TauCeti.boltzmannEntropy (m.map f) (μ.map f) = TauCeti.boltzmannEntropy
    m μ := by
  have := hf.sigmaFinite_map (μ := m); have := hf.sigmaFinite_map (μ := μ); by_cases hac : μ ≪ m
  · rw [TauCeti.boltzmannEntropy_of_absolutelyContinuous (hf.absolutelyContinuous_map hac),
      TauCeti.boltzmannEntropy_of_absolutelyContinuous hac,
      TauCeti.potentialEnergy_map (by fun_prop) hf.measurable.aemeasurable]
    exact TauCeti.potentialEnergy_congr_ae ((hf.rnDeriv_map μ m).mono fun x hx ↦ by simp [hx])
  · have hac' : ¬ μ.map f ≪ m.map f := fun h ↦ hac fun s hs ↦ by
      have hμs := h (by rw [hf.map_apply, hf.injective.preimage_image]; exact hs)
      rwa [hf.map_apply, hf.injective.preimage_image] at hμs
    rw [TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac',
      TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac]

private lemma boltzmannEntropy_smul_ref {X : Type*} [MeasurableSpace X] {m μ : Measure X}
    [SigmaFinite m] [IsProbabilityMeasure μ] {c : ℝ≥0} (hc : c ≠ 0) : TauCeti.boltzmannEntropy (c •
    m) μ = TauCeti.boltzmannEntropy m μ - Real.log c := by
  by_cases hac : μ ≪ m
  · have hac' : μ ≪ c • m :=
      Measure.coe_nnreal_smul c m ▸ hac.trans (Measure.absolutelyContinuous_smul (by simpa))
    rw [TauCeti.boltzmannEntropy_eq_potentialEnergy_llr hac',
      TauCeti.boltzmannEntropy_eq_potentialEnergy_llr hac, TauCeti.potentialEnergy_congr_ae
      (llr_smul_nnreal_right hac c hc), show (fun x ↦ llr μ m x - Real.log c) = fun x ↦ llr μ m x +
      (-Real.log c) from funext fun _ ↦ sub_eq_add_neg _ _,
      TauCeti.potentialEnergy_add_of_integrable (measurable_llr μ m).aestronglyMeasurable
      (integrable_const _), integral_const, probReal_univ, smul_eq_mul, one_mul, EReal.coe_neg, ←
      sub_eq_add_neg]
  · have hac' : ¬ μ ≪ c • m := fun h ↦ hac fun s hs ↦ h (by simp [hs])
    rw [TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac',
      TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac, EReal.top_sub_coe]

/-- **Unconditional affine scaling of Lebesgue differential entropy on `ℝ`**: for `a ≠ 0`,
`diffEntropy (μ.map fun x ↦ a * x + b) = diffEntropy μ + Real.log |a|`. -/
theorem diffEntropy_map_affine {μ : Measure ℝ} [IsProbabilityMeasure μ] {a : ℝ} (ha : a ≠ 0) (b : ℝ)
    : diffEntropy (μ.map fun x ↦ a * x + b) = diffEntropy μ + (Real.log |a| : EReal) := by
  let e : ℝ ≃ᵐ ℝ := (MeasurableEquiv.mulLeft₀ a ha).trans (MeasurableEquiv.addRight b)
  have he : (e : ℝ → ℝ) = fun x ↦ a * x + b := funext fun _ ↦ rfl
  have hvol : (volume : Measure ℝ) = |a|.toNNReal • (volume : Measure ℝ).map e := by
    rw [show (e : ℝ → ℝ) = (· + b) ∘ (a * ·) from funext fun _ ↦ rfl, ← Measure.map_map
      (measurable_add_const b) (measurable_const_mul a), Real.map_volume_mul_left ha,
      Measure.map_smul _ (measurable_add_const b).aemeasurable, map_add_right_eq_self, ←
      Measure.coe_nnreal_smul, smul_smul, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _
      (abs_nonneg a), ← ENNReal.ofReal_mul (abs_nonneg a), abs_inv, mul_inv_cancel₀ (abs_ne_zero.mpr
      ha), ENNReal.ofReal_one, one_smul]
  have : SigmaFinite ((volume : Measure ℝ).map e) := e.measurableEmbedding.sigmaFinite_map
  have hboltz : TauCeti.boltzmannEntropy volume (μ.map fun x ↦ a * x + b) =
      TauCeti.boltzmannEntropy volume μ - Real.log |a| := by
    rw [← he]; nth_rw 1 [hvol]; rw [boltzmannEntropy_smul_ref (Real.toNNReal_pos.mpr (abs_pos.mpr
      ha)).ne', boltzmannEntropy_map_measurableEmbedding e.measurableEmbedding, Real.coe_toNNReal _
      (abs_nonneg a)]
  rw [diffEntropy_def, diffEntropy_def, relDiffEntropy_def, relDiffEntropy_def, hboltz,
    EReal.neg_sub_coe, sub_eq_add_neg, add_comm]

/-- Translation invariance: `diffEntropy (μ.map fun x ↦ x + b) = diffEntropy μ`. -/
@[simp] theorem diffEntropy_map_add_const {μ : Measure ℝ} [IsProbabilityMeasure μ] (b : ℝ) :
    diffEntropy (μ.map fun x ↦ x + b) = diffEntropy μ := by
  rw [show (fun x : ℝ ↦ x + b) = fun x : ℝ ↦ 1 * x + b from funext fun _ ↦ by simp,
    diffEntropy_map_affine one_ne_zero b]; simp

/-- Nonzero linear scaling: `diffEntropy (μ.map fun x ↦ a * x) = diffEntropy μ + Real.log |a|`. -/
theorem diffEntropy_map_const_mul {μ : Measure ℝ} [IsProbabilityMeasure μ] {a : ℝ} (ha : a ≠ 0) :
    diffEntropy (μ.map fun x ↦ a * x) = diffEntropy μ + (Real.log |a| : EReal) := by
  rw [show (fun x : ℝ ↦ a * x) = fun x : ℝ ↦ a * x + 0 from funext fun _ ↦ by simp,
    diffEntropy_map_affine ha 0]

/-- Reflection invariance: `diffEntropy (μ.map fun x ↦ -x) = diffEntropy μ`. -/
@[simp, grind =] theorem diffEntropy_map_neg {μ : Measure ℝ} [IsProbabilityMeasure μ] : diffEntropy
    (μ.map fun x ↦ -x) = diffEntropy μ := by
  rw [show (fun x : ℝ ↦ -x) = fun x : ℝ ↦ (-1 : ℝ) * x + 0 from funext fun _ ↦ by ring,
    diffEntropy_map_affine (by norm_num : (-1 : ℝ) ≠ 0) 0]; simp

/-- Degenerate zero-variance Gaussian law `gaussianReal m 0 = δ_m` has differential entropy `⊥`. -/
@[grind =] theorem diffEntropy_gaussianReal_zero (m : ℝ) :
    diffEntropy (gaussianReal m 0) = ⊥ := by rw [gaussianReal_zero_var, diffEntropy_dirac]

private lemma tilted_volume_eq_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) : Integrable (fun x : ℝ ↦
    Real.exp (-(x - m) ^ 2 / (2 * (v : ℝ)))) volume ∧ (∫ x : ℝ, Real.exp (-(x - m) ^ 2 / (2 * (v :
    ℝ))) = Real.sqrt (2 * Real.pi * v)) ∧ (volume : Measure ℝ).tilted (fun x ↦ -(x - m) ^ 2 / (2 *
    (v : ℝ))) = gaussianReal m v := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hpdf (x : ℝ) : gaussianPDFReal m v x = (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x - m) ^
    2 / (2 * (v : ℝ))) := rfl
  have hint_pdf : Integrable (gaussianPDFReal m v) volume := by
    simpa using (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul (μ
      := m) (v := v) hv).mp (integrable_const (1 : ℝ))
  have hexp_eq : (fun x : ℝ ↦ Real.exp (-(x - m) ^ 2 / (2 * (v : ℝ)))) =
      fun x ↦ Real.sqrt (2 * Real.pi * v) * gaussianPDFReal m v x := funext fun x ↦ by
    rw [hpdf x, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul]
  have hZ : ∫ x : ℝ, Real.exp (-(x - m) ^ 2 / (2 * (v : ℝ))) = Real.sqrt (2 * Real.pi * v) := by
    rw [hexp_eq, integral_const_mul, integral_gaussianPDFReal_eq_one m hv, mul_one]
  refine ⟨hexp_eq ▸ hint_pdf.const_mul _, hZ, ?_⟩
  rw [Measure.tilted, hZ, gaussianReal_of_var_ne_zero m hv]; exact withDensity_congr_ae
    (ae_of_all _ fun x ↦ by dsimp only; rw [gaussianPDF, hpdf x, div_eq_inv_mul])

/-- **Tilted Gaussian Boltzmann–KL bridge** for `MemLp id 2 P` and `v ≠ 0`. -/
theorem klDiv_gaussianReal_eq_neg_diffEntropy_add {P : Measure ℝ} [IsProbabilityMeasure P] (h2 :
    MemLp id 2 P) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) : (klDiv P (gaussianReal m v) : EReal) =
    -diffEntropy P + ((((2 * (v : ℝ))⁻¹ * ∫ x, (x - m) ^ 2 ∂P + 2⁻¹ * Real.log (2 * Real.pi * v)) :
    ℝ) : EReal) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv); obtain ⟨hf_exp, hZ,
    htilt⟩ := tilted_volume_eq_gaussianReal m hv
  have hbridge := TauCeti.klDiv_tilted_eq_boltzmannEntropy (m := (volume : Measure ℝ)) (μ := P)
    hf_exp ((integrable_sub_sq_of_memLp_two h2 m).neg.div_const (2 * (v : ℝ)))
  have hint_eq : ∫ x, -(x - m) ^ 2 / (2 * (v : ℝ)) ∂P = -((2 * (v : ℝ))⁻¹ * ∫ x, (x - m) ^ 2 ∂P) :=
    by rw [show (fun x : ℝ ↦ -(x - m) ^ 2 / (2 * (v : ℝ))) = fun x ↦ -((2 * (v : ℝ))⁻¹ *
      (x - m) ^ 2) from funext fun _ ↦ by ring, integral_neg, integral_const_mul]
  rw [htilt, hZ, Real.log_sqrt (by positivity), div_eq_inv_mul, hint_eq, probReal_univ, one_mul,
    show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, EReal.add_sub_cancel_right, sub_eq_add_neg,
    ← EReal.coe_neg, neg_neg, add_assoc, ← EReal.coe_add] at hbridge
  rw [diffEntropy_def, relDiffEntropy_def, neg_neg, hbridge]

/-- Any square-integrable probability measure `P` on `ℝ` satisfies `diffEntropy P ≠ ⊤`. -/
theorem diffEntropy_ne_top_of_memLp_two {P : Measure ℝ} [IsProbabilityMeasure P] (h2 : MemLp id 2 P)
    : diffEntropy P ≠ ⊤ := by
  obtain ⟨hf_exp, _, _⟩ := tilted_volume_eq_gaussianReal 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have hne := TauCeti.boltzmannEntropy_ne_bot_of_integrable_exp hf_exp
    ((integrable_sub_sq_of_memLp_two h2 0).neg.div_const _)
  rw [diffEntropy_def, relDiffEntropy_def]; exact fun htop ↦ hne (EReal.neg_eq_top_iff.mp htop)

private lemma gaussian_log_const {s : ℝ} (hs : 0 < s) : (2 * s)⁻¹ * s + 2⁻¹ * Real.log (2 * Real.pi
    * s) = 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * s) := by
  rw [show 2 * Real.pi * Real.exp 1 * s = (2 * Real.pi * s) * Real.exp 1 by ring,
    Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]; field_simp [hs.ne']; ring

/-- **Closed-form univariate Gaussian differential entropy**: `h(N(m, v)) = 2⁻¹ log(2πev)`. -/
theorem diffEntropy_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) : diffEntropy (gaussianReal m v) =
    ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v) : ℝ) : EReal) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv); have hbridge :=
    klDiv_gaussianReal_eq_neg_diffEntropy_add (P := gaussianReal m v) (memLp_id_gaussianReal 2) m hv
  have hsq : ∫ x, (x - m) ^ 2 ∂gaussianReal m v = (v : ℝ) := by
    simp [integral_sub_sq_eq_variance_add_sq (memLp_id_gaussianReal 2) m]
  rw [klDiv_self, EReal.coe_ennreal_zero, hsq, gaussian_log_const hv_pos] at hbridge
  simpa [EReal.neg_sub_coe] using
    (congrArg Neg.neg (EReal.sub_coe_eq_iff_eq_add_coe.mpr hbridge)).symm

private lemma boltzmannEntropy_pi.{u, v} {ι : Type u} [Fintype ι] {X : ι → Type v}
    [∀ i, MeasurableSpace (X i)] (m μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (m i)]
    [∀ i, IsProbabilityMeasure (μ i)] (hac :
    ∀ i, μ i ≪ m i) (hint : ∀ i, Integrable (fun x ↦ ((μ i).rnDeriv (m i) x).toReal * Real.log (((μ
    i).rnDeriv (m i) x).toReal)) (m i)) : (Measure.pi μ ≪ Measure.pi m) ∧ Integrable (fun x : ∀ i, X
    i ↦ ((Measure.pi μ).rnDeriv (Measure.pi m) x).toReal * Real.log (((Measure.pi μ).rnDeriv
    (Measure.pi m) x).toReal)) (Measure.pi m) ∧ TauCeti.boltzmannEntropy (Measure.pi m) (Measure.pi
    μ) = ∑ i : ι, TauCeti.boltzmannEntropy (m i) (μ i) := by
  classical
  refine Fintype.induction_empty_option (P := fun (α : Type u) [Fintype α] ↦ ∀ {X : α → Type v} [∀
    i, MeasurableSpace (X i)] (m μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (m i)] [∀ i,
    IsProbabilityMeasure (μ i)], (∀ i, μ i ≪ m i) → (∀ i, Integrable (fun x ↦ ((μ i).rnDeriv (m i)
    x).toReal * Real.log (((μ i).rnDeriv (m i) x).toReal)) (m i)) → (Measure.pi μ ≪ Measure.pi m) ∧
    Integrable (fun x : ∀ i, X i ↦ ((Measure.pi μ).rnDeriv (Measure.pi m) x).toReal * Real.log
    (((Measure.pi μ).rnDeriv (Measure.pi m) x).toReal)) (Measure.pi m) ∧ TauCeti.boltzmannEntropy
    (Measure.pi m) (Measure.pi μ) = ∑ i : α, TauCeti.boltzmannEntropy (m i) (μ i)) ?_ ?_ ?_ ι m μ
    hac hint
  · intro α β _ e ih X _ m μ _ _ hac hint; let _ : Fintype α := Fintype.ofEquiv β e.symm
    let e_meas : (∀ j, X (e j)) ≃ᵐ (∀ i, X i) := MeasurableEquiv.piCongrLeft X e
    have hmap_m := (MeasureTheory.measurePreserving_piCongrLeft m e).map_eq
    have hmap_μ := (MeasureTheory.measurePreserving_piCongrLeft μ e).map_eq
    obtain ⟨hac_e, hint_e, hent_e⟩ := ih (fun j ↦ m (e j)) (fun j ↦ μ (e j)) (fun j ↦ hac (e j))
      (fun j ↦ hint (e j))
    have hac_pi := hmap_μ ▸ hmap_m ▸ e_meas.measurableEmbedding.absolutelyContinuous_map hac_e
    have hfin := (TauCeti.integrable_mul_log_iff_boltzmannEntropy_ne_top_and_ne_bot hac_e).mp hint_e
    have hemb := boltzmannEntropy_map_measurableEmbedding (m := Measure.pi fun j ↦ m (e j)) (μ :=
      Measure.pi fun j ↦ μ (e j)) e_meas.measurableEmbedding
    rw [hmap_m, hmap_μ] at hemb
    exact ⟨hac_pi, (TauCeti.integrable_mul_log_iff_boltzmannEntropy_ne_top_and_ne_bot hac_pi).mpr
      (hemb.symm ▸ hfin), hemb.trans (hent_e.trans (e.sum_comp fun i ↦ TauCeti.boltzmannEntropy (m
      i) (μ i)))⟩
  · intro X _ m μ _ _ _ _
    have heq : Measure.pi μ = Measure.pi m := Measure.ext fun s _ ↦ by
      rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩; · simp
      have hs : s = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ hx
      rw [hs, measure_univ]; simp
    rw [heq, Finset.univ_eq_empty, Finset.sum_empty, TauCeti.boltzmannEntropy_self]
    exact ⟨Measure.AbsolutelyContinuous.rfl,
      (TauCeti.integrable_mul_log_iff_boltzmannEntropy_ne_top_and_ne_bot .rfl).mpr (by simp), rfl⟩
  · intro α _ ih X _ m μ _ _ hac hint; let e_meas := (MeasurableEquiv.piOptionEquivProd X).symm
    have hm := Measure.pi_map_piOptionEquivProd m; have hμ := Measure.pi_map_piOptionEquivProd μ
    obtain ⟨hac_s, hint_s, hent_s⟩ := ih (fun i ↦ m (some i)) (fun i ↦ μ (some i)) (fun i ↦ hac
      (some i)) (fun i ↦ hint (some i))
    obtain ⟨hint_pr, hent_pr⟩ := boltzmannEntropy_prod_aux hac_s (hac none) hint_s (hint none)
    have hac_pi := hμ ▸ hm ▸ e_meas.measurableEmbedding.absolutelyContinuous_map
      (hac_s.prod (hac none))
    have hfin := (TauCeti.integrable_mul_log_iff_boltzmannEntropy_ne_top_and_ne_bot
      (hac_s.prod (hac none))).mp hint_pr
    have hemb := boltzmannEntropy_map_measurableEmbedding (m := (Measure.pi fun i ↦ m (some i)).prod
      (m none)) (μ := (Measure.pi fun i ↦ μ (some i)).prod (μ none)) e_meas.measurableEmbedding
    rw [hm, hμ] at hemb
    exact ⟨hac_pi, (TauCeti.integrable_mul_log_iff_boltzmannEntropy_ne_top_and_ne_bot hac_pi).mpr
      (hemb.symm ▸ hfin), by rw [hemb, hent_pr, hent_s, Fintype.sum_option, add_comm]⟩

/-- **Product Gaussian differential entropy** on `[Fintype ι]` when `∀ i, v i ≠ 0`. -/
theorem relDiffEntropy_pi_gaussianReal {ι : Type*} [Fintype ι] (m : ι → ℝ) {v : ι → ℝ≥0} (hv : ∀ i,
    v i ≠ 0) : relDiffEntropy (Measure.pi fun _ : ι ↦ (volume : Measure ℝ)) (Measure.pi fun i ↦
    gaussianReal (m i) (v i)) = ((2⁻¹ * ∑ i : ι, Real.log (2 * Real.pi * Real.exp 1 * v i) : ℝ) :
    EReal) := by
  have hac (i : ι) : gaussianReal (m i) (v i) ≪ (volume : Measure ℝ) :=
    gaussianReal_absolutelyContinuous (m i) (hv i)
  have hboltz (i : ι) : TauCeti.boltzmannEntropy volume (gaussianReal (m i) (v i)) =
      ((-(2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v i)) : ℝ) : EReal) := by
    simpa [diffEntropy_def, relDiffEntropy_def] using congrArg Neg.neg (diffEntropy_gaussianReal (m
      i) (hv i))
  obtain ⟨_, _, hent⟩ := boltzmannEntropy_pi (fun _ : ι ↦ (volume : Measure ℝ)) (fun i ↦
    gaussianReal (m i) (v i)) hac fun i ↦
      (TauCeti.integrable_mul_log_iff_boltzmannEntropy_ne_top_and_ne_bot (hac i)).mpr
        (by rw [hboltz i]; exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩)
  rw [relDiffEntropy_def, hent]; simp_rw [hboltz]
  have hsum (s : Finset ι) (g : ι → ℝ) : (∑ i ∈ s, (g i : EReal)) = ∑ i ∈ s, g i := by
    classical induction s using Finset.induction_on <;> simp_all [EReal.coe_add]
  rw [hsum, Finset.sum_neg_distrib, ← Finset.mul_sum, EReal.coe_neg, neg_neg]

/-- Zero variance rigidity: if `MemLp id 2 P` and `Var[id; P] = 0`, `P = dirac (∫ x, x ∂P)`. -/
theorem eq_dirac_of_variance_id_eq_zero {P : Measure ℝ} [IsProbabilityMeasure P] (h2 : MemLp id 2 P)
    (hvar : Var[id; P] = 0) : P = Measure.dirac (∫ x, x ∂P) := by
  set m := ∫ x, x ∂P; have hint : ∫ x, (x - m) ^ 2 ∂P = 0 := by
    simpa [m, hvar] using (variance_eq_integral h2.aemeasurable).symm
  have hae : ∀ᵐ x ∂P, x = m := ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
    (integrable_sub_sq_of_memLp_two h2 m)).mp hint).mono fun _ hx ↦ sub_eq_zero.mp
    (sq_eq_zero_iff.mp hx)
  simpa using Measure.map_congr hae

/-- Any square-integrable probability measure `P` with `Var[id; P] = 0` has `diffEntropy P = ⊥`. -/
theorem diffEntropy_of_variance_id_eq_zero {P : Measure ℝ} [IsProbabilityMeasure P] (h2 : MemLp id 2
    P) (hvar : Var[id; P] = 0) : diffEntropy P = ⊥ := by
  rw [eq_dirac_of_variance_id_eq_zero h2 hvar, diffEntropy_dirac]

/-- **Gaussian Pythagorean differential-entropy identity** when `0 < Var[id; P]`. -/
theorem diffEntropy_eq_gaussian_sub_klDiv {P : Measure ℝ} [IsProbabilityMeasure P] (h2 : MemLp id 2
    P) (hvar : 0 < Var[id; P]) : diffEntropy P = ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 *
    Var[id; P]) : ℝ) : EReal) - (klDiv P (gaussianReal (∫ x, x ∂P) (Var[id; P]).toNNReal) : EReal)
    := by
  have hbridge := klDiv_gaussianReal_eq_neg_diffEntropy_add h2 (∫ x, x ∂P) (Real.toNNReal_pos.mpr
    hvar).ne'
  rw [show ∫ x, (x - ∫ y, y ∂P) ^ 2 ∂P = Var[id; P] from (variance_eq_integral
    h2.aemeasurable).symm, Real.coe_toNNReal _ hvar.le, gaussian_log_const hvar] at hbridge
  have hneg := congrArg Neg.neg (EReal.sub_coe_eq_iff_eq_add_coe.mpr hbridge)
  rwa [EReal.neg_sub_coe, neg_neg, eq_comm] at hneg

/-- **Gaussian maximum-entropy inequality under a variance bound** (`Var[id; P] ≤ v₀`, `0 < v₀`). -/
theorem diffEntropy_le_of_variance_le {P : Measure ℝ} [IsProbabilityMeasure P] (h2 : MemLp id 2 P)
    {v₀ : ℝ} (hv₀ : 0 < v₀) (hvar_le : Var[id; P] ≤ v₀) : diffEntropy P ≤ ((2⁻¹ * Real.log (2 *
    Real.pi * Real.exp 1 * v₀) : ℝ) : EReal) := by
  rcases (variance_nonneg id P).eq_or_lt with hvar0 | hvar_pos
  · rw [diffEntropy_of_variance_id_eq_zero h2 hvar0.symm]; exact bot_le
  · rw [diffEntropy_eq_gaussian_sub_klDiv h2 hvar_pos]
    refine (EReal.sub_le_of_le_add (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _))).trans ?_
    exact EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left ((Real.log_le_log_iff (by positivity)
      (mul_pos (by positivity) hv₀)).mpr (mul_le_mul_of_nonneg_left hvar_le (by positivity)))
      (by positivity))

/-- **Gaussian maximum-entropy equality characterization** under `Var[id; P] ≤ v₀` (`0 < v₀`). -/
theorem diffEntropy_eq_iff_gaussianReal {P : Measure ℝ} [IsProbabilityMeasure P] (h2 : MemLp id 2 P)
    {v₀ : ℝ} (hv₀ : 0 < v₀) (hvar_le : Var[id; P] ≤ v₀) : diffEntropy P = ((2⁻¹ * Real.log (2 *
    Real.pi * Real.exp 1 * v₀) : ℝ) : EReal) ↔ P = gaussianReal (∫ x, x ∂P) v₀.toNNReal := by
  refine ⟨fun heq ↦ ?_, fun hP ↦ ?_⟩
  · rcases (variance_nonneg id P).eq_or_lt with hvar0 | hvar_pos
    · rw [diffEntropy_of_variance_id_eq_zero h2 hvar0.symm] at heq
      exact absurd heq (EReal.bot_lt_coe _).ne
    · rw [diffEntropy_eq_gaussian_sub_klDiv h2 hvar_pos] at heq
      set c₁ := 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * Var[id; P])
      set c₀ := 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v₀)
      set D := klDiv P (gaussianReal (∫ x, x ∂P) (Var[id; P]).toNNReal)
      have hD_ne : D ≠ ∞ := fun h ↦ by simp [h] at heq
      rw [← EReal.coe_ennreal_toReal hD_ne, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at heq
      have hc_eq : c₁ = c₀ := le_antisymm (mul_le_mul_of_nonneg_left (Real.log_le_log
        (by positivity) (mul_le_mul_of_nonneg_left hvar_le (by positivity))) (by positivity))
        (by linarith [ENNReal.toReal_nonneg (a := D)])
      have hD_zero : D = 0 := by
        rw [← ENNReal.ofReal_toReal hD_ne, show D.toReal = 0 by linarith, ENNReal.ofReal_zero]
      have hmul_eq : 2 * Real.pi * Real.exp 1 * Var[id; P] = 2 * Real.pi * Real.exp 1 * v₀ :=
        Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
        (by dsimp only [c₁, c₀] at hc_eq; linarith)
      exact (mul_left_cancel₀ (by positivity : 2 * Real.pi * Real.exp 1 ≠ 0) hmul_eq) ▸
        klDiv_eq_zero_iff.mp hD_zero
  · rw [hP, diffEntropy_gaussianReal _ (Real.toNNReal_pos.mpr hv₀).ne', Real.coe_toNNReal _ hv₀.le]

private lemma integral_comp_fst {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure
    X} {ν : Measure Y} [IsProbabilityMeasure ν] {g : X → ℝ} (hg : Measurable g) :
    ∫ p : X × Y, g p.1 ∂(μ.prod ν) = ∫ x, g x ∂μ := by
  have hmp : MeasurePreserving Prod.fst (μ.prod ν) μ := measurePreserving_fst
  conv_rhs => rw [← hmp.map_eq]
  exact (integral_map measurable_fst.aemeasurable (hmp.map_eq.symm ▸ hg.aestronglyMeasurable)).symm

private lemma integral_and_variance_conv_gaussianReal {P : Measure ℝ} [IsProbabilityMeasure P] (h2 :
    MemLp id 2 P) (t : ℝ≥0) : ∫ y, y ∂(P ∗ gaussianReal 0 t) = ∫ x, x ∂P ∧ Var[id; P ∗ gaussianReal
    0 t] = Var[id; P] + t := by
  have hg_id : Integrable (fun y : ℝ ↦ y) (gaussianReal 0 t) :=
    (memLp_id_gaussianReal' 2 (by norm_num)).integrable one_le_two
  have hp_id : Integrable (fun x : ℝ ↦ x) P := h2.integrable one_le_two
  have hm_x : Integrable (fun p : ℝ × ℝ ↦ p.1) (P.prod (gaussianReal 0 t)) := by
    simpa [mul_one] using hp_id.mul_prod (integrable_const (1 : ℝ))
  have hm_y : Integrable (fun p : ℝ × ℝ ↦ p.2) (P.prod (gaussianReal 0 t)) := by
    simpa [one_mul] using (integrable_const (1 : ℝ)).mul_prod hg_id
  have hm : ∫ y, y ∂(P ∗ gaussianReal 0 t) = ∫ x, x ∂P := by
    rw [Measure.conv, integral_map measurable_add.aemeasurable (f := fun y : ℝ ↦ y) (by fun_prop),
      integral_add hm_x hm_y, integral_comp_fst (g := fun x : ℝ ↦ x) (by fun_prop),
      show ∫ p : ℝ × ℝ, p.2 ∂P.prod (gaussianReal 0 t) = ∫ p : ℝ × ℝ, (1 : ℝ) * p.2 ∂P.prod
        (gaussianReal 0 t) by simp, integral_prod_mul (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun y ↦ y),
      integral_id_gaussianReal]; simp
  refine ⟨hm, ?_⟩; set m := ∫ x, x ∂P
  have hv_conv := variance_eq_integral (memLp_id_two_conv_gaussianReal h2 t).aemeasurable
  simp only [id_eq] at hv_conv; rw [hv_conv, hm, Measure.conv,
    integral_map measurable_add.aemeasurable (f := fun y : ℝ ↦ (y - m) ^ 2) (by fun_prop)]
  simp_rw [show ∀ x : ℝ × ℝ, (x.1 + x.2 - m) ^ 2 = ((x.1 - m) ^ 2 * 1 + 1 * x.2 ^ 2) +
    2 * ((x.1 - m) * x.2) from fun _ ↦ by ring]
  have h1 : Integrable (fun p : ℝ × ℝ ↦ (p.1 - m) ^ 2 * 1) (P.prod (gaussianReal 0 t)) :=
    (integrable_sub_sq_of_memLp_two h2 m).mul_prod (integrable_const (1 : ℝ))
  have h2_int : Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) * p.2 ^ 2) (P.prod (gaussianReal 0 t)) :=
    (integrable_const (1 : ℝ)).mul_prod ((memLp_id_gaussianReal' (μ := 0) (v := t) 2
      (by norm_num)).integrable_sq)
  have h12 : Integrable (fun p : ℝ × ℝ ↦ (p.1 - m) ^ 2 * 1 + 1 * p.2 ^ 2)
      (P.prod (gaussianReal 0 t)) := h1.add h2_int
  have hcross : Integrable (fun p : ℝ × ℝ ↦ (p.1 - m) * p.2) (P.prod (gaussianReal 0 t)) :=
    (hp_id.sub (integrable_const m)).mul_prod hg_id
  rw [integral_add h12 (hcross.const_mul 2), integral_add h1 h2_int,
    integral_prod_mul (f := fun x : ℝ ↦ (x - m) ^ 2) (g := fun _ : ℝ ↦ (1 : ℝ)),
    integral_prod_mul (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun y : ℝ ↦ y ^ 2), integral_const_mul,
    integral_prod_mul (f := fun x : ℝ ↦ x - m) (g := fun y : ℝ ↦ y), integral_id_gaussianReal,
    TauCeti.Probability.integral_sq_gaussianReal,
    show ∫ x, (x - m) ^ 2 ∂P = Var[id; P] from (variance_eq_integral h2.aemeasurable).symm]; simp

private lemma measurable_gaussianPDFReal_uncurry {t : ℝ} (ht : 0 < t) : Measurable (fun p : ℝ × ℝ ↦
    gaussianPDFReal p.1 t.toNNReal p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ gaussianPDFReal p.1 t.toNNReal p.2) = fun p ↦ (Real.sqrt (2 * Real.pi *
    t))⁻¹ * Real.exp (-(p.2 - p.1) ^ 2 / (2 * t)) from funext fun p ↦
    gaussianPDFReal_toNNReal_of_pos ht p.1 p.2]; fun_prop

/-- For `t > 0`, `P ∗ gaussianReal 0 t.toNNReal` has Lebesgue density `gaussianSmoothedPDF P t`. -/
theorem conv_gaussianReal_eq_withDensity_gaussianSmoothedPDF {P : Measure ℝ} [IsProbabilityMeasure
    P] {t : ℝ} (ht : 0 < t) : P ∗ gaussianReal 0 t.toNNReal = (volume : Measure ℝ).withDensity (fun
    y ↦ ENNReal.ofReal (gaussianSmoothedPDF P t y)) := by
  have ht_ne : t.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
  have hq_cont : Continuous (gaussianSmoothedPDF P t) := continuous_iff_continuousAt.mpr fun y ↦
    (hasDerivAt_gaussianSmoothedPDF P ht y).continuousAt
  refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
  rw [Measure.lintegral_conv hφ, lintegral_withDensity_eq_lintegral_mul₀
    hq_cont.measurable.ennreal_ofReal.aemeasurable hφ.aemeasurable]
  have hinner (x : ℝ) : ∫⁻ z, φ (x + z) ∂gaussianReal 0 t.toNNReal =
      ∫⁻ y, ENNReal.ofReal (gaussianPDFReal x t.toNNReal y) * φ y ∂volume := by
    rw [← lintegral_map hφ (measurable_const_add x),
      show (gaussianReal 0 t.toNNReal).map (x + ·) = gaussianReal x t.toNNReal by
        rw [gaussianReal_map_const_add, zero_add], gaussianReal_of_var_ne_zero x ht_ne,
      lintegral_withDensity_eq_lintegral_mul₀ (measurable_gaussianPDF x t.toNNReal).aemeasurable
        hφ.aemeasurable]; rfl
  have hpdf := measurable_gaussianPDFReal_uncurry ht
  simp_rw [hinner]; rw [lintegral_lintegral_swap ((hpdf.ennreal_ofReal.mul (hφ.comp
    measurable_snd)).aemeasurable)]
  refine lintegral_congr fun y ↦ ?_; dsimp only [Pi.mul_apply]
  have hpdf_y : Measurable (fun x : ℝ ↦ ENNReal.ofReal (gaussianPDFReal x t.toNNReal y)) :=
    (hpdf.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
  rw [lintegral_mul_const _ hpdf_y, ← ofReal_integral_eq_lintegral_ofReal
    (integrable_gaussianPDFReal_left P ht y) (ae_of_all _ fun x ↦ gaussianPDFReal_nonneg x
    t.toNNReal y), ← gaussianSmoothedPDF_def]

/-- **Mutual absolute continuity of `P ∗ N(0, t)` and Lebesgue measure** for `t > 0`. -/
theorem conv_gaussianReal_absolutelyContinuous_and_symm (P : Measure ℝ) [IsProbabilityMeasure P]
    {t : ℝ} (ht : 0 < t) :
    (P ∗ gaussianReal 0 t.toNNReal ≪ (volume : Measure ℝ)) ∧
      ((volume : Measure ℝ) ≪ P ∗ gaussianReal 0 t.toNNReal) := by
  have hcont : Continuous (gaussianSmoothedPDF P t) := continuous_iff_continuousAt.mpr fun y ↦
    (hasDerivAt_gaussianSmoothedPDF P ht y).continuousAt
  rw [conv_gaussianReal_eq_withDensity_gaussianSmoothedPDF (P := P) ht]
  refine ⟨withDensity_absolutelyContinuous _ _, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
  rw [withDensity_apply _ hs, lintegral_eq_zero_iff hcont.measurable.ennreal_ofReal] at h0
  exact compl_mem_ae_iff.mp (((ae_restrict_iff' hs).mp h0).mono fun y hy hys ↦
    (ENNReal.ofReal_pos.mpr (gaussianSmoothedPDF_pos P ht y)).ne' (hy hys))

/-- Bridge between `diffEntropy (P ∗ gaussianReal 0 t.toNNReal)` and smoothed negentropy. -/
theorem diffEntropy_conv_gaussianReal_eq_neg_smoothedNegentropy {P : Measure ℝ}
    [IsProbabilityMeasure P] (h2 : MemLp id 2 P) {t : ℝ} (ht : 0 < t) : diffEntropy (P ∗
    gaussianReal 0 t.toNNReal) = ((-gaussianSmoothedNegentropy P t : ℝ) : EReal) := by
  have hq_cont : Continuous (gaussianSmoothedPDF P t) := continuous_iff_continuousAt.mpr fun y ↦
    (hasDerivAt_gaussianSmoothedPDF P ht y).continuousAt
  let f_nn : ℝ → ℝ≥0 := fun y ↦ (gaussianSmoothedPDF P t y).toNNReal
  have hwd : (volume : Measure ℝ).withDensity (fun y ↦ ENNReal.ofReal (gaussianSmoothedPDF P t y)) =
      (volume : Measure ℝ).withDensity (fun y ↦ (f_nn y : ℝ≥0∞)) :=
    withDensity_congr_ae (ae_of_all _ fun y ↦ by dsimp only [f_nn, ENNReal.ofReal])
  rw [diffEntropy_def, relDiffEntropy_def, conv_gaussianReal_eq_withDensity_gaussianSmoothedPDF ht,
    hwd, TauCeti.boltzmannEntropy_withDensity hq_cont.measurable.real_toNNReal.aemeasurable,
    show (fun y : ℝ ↦ (f_nn y : ℝ) * Real.log (f_nn y)) =
      fun y : ℝ ↦ gaussianSmoothedPDF P t y * Real.log (gaussianSmoothedPDF P t y) from
      funext fun y ↦ by simp [f_nn, (gaussianSmoothedPDF_pos P ht y).le],
    TauCeti.potentialEnergy_of_integrable (integrable_gaussianSmoothedNegentropy P h2 ht),
    ← gaussianSmoothedNegentropy_def, EReal.coe_neg]

/-- Bridge between `locationFisherInfo` of `P ∗ N(0, t)` and `gaussianSmoothedFisherInfo P t`. -/
theorem locationFisherInfo_conv_gaussianReal_eq_smoothedFisherInfo {P : Measure ℝ}
    [IsProbabilityMeasure P] {t : ℝ} (ht : 0 < t) : locationFisherInfo (P ∗ gaussianReal 0
    t.toNNReal) = ENNReal.ofReal (gaussianSmoothedFisherInfo P t) := by
  have hq_diff : Differentiable ℝ (gaussianSmoothedPDF P t) := fun y ↦
    (hasDerivAt_gaussianSmoothedPDF P ht y).differentiableAt
  have hq'_int : Integrable (deriv (gaussianSmoothedPDF P t)) volume := by
    refine (((integrable_gaussianSmoothedPDF P ht).add (integrable_gaussianSmoothedFisherInfo P
      ht)).div_const 2).mono' (continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_deriv_gaussianSmoothedPDF P ht y).continuousAt).aestronglyMeasurable (ae_of_all _
      fun y ↦ ?_)
    have hq_pos := gaussianSmoothedPDF_pos P ht y; rw [Real.norm_eq_abs]
    set q := gaussianSmoothedPDF P t y; set d := deriv (gaussianSmoothedPDF P t) y
    have h3 := (div_le_div_iff_of_pos_right hq_pos).mpr
      (by nlinarith [sq_nonneg (|d| - q), sq_abs d] : 2 * |d| * q ≤ q ^ 2 + d ^ 2)
    rw [mul_div_cancel_right₀ _ hq_pos.ne',
      show (q ^ 2 + d ^ 2) / q = q + d ^ 2 / q by field_simp [hq_pos.ne']] at h3
    dsimp only [Pi.add_apply]; linarith
  rw [conv_gaussianReal_eq_withDensity_gaussianSmoothedPDF ht,
    locationFisherInfo_withDensity_of_differentiable hq_diff (fun y ↦ (gaussianSmoothedPDF_pos P ht
    y).le) (integral_gaussianSmoothedPDF_eq_one P ht) hq'_int (integrable_gaussianSmoothedFisherInfo
    P ht), ← gaussianSmoothedFisherInfo_def]

/-- **Gaussian-channel relative-entropy bound against equal-variance reference** (`t > 0`). -/
theorem klDiv_conv_gaussianReal_le {P : Measure ℝ} [IsProbabilityMeasure P] (h2 : MemLp id 2 P) {t :
    ℝ} (ht : 0 < t) : klDiv (P ∗ gaussianReal 0 t.toNNReal) (gaussianReal (∫ x, x ∂P) t.toNNReal) ≤
    ENNReal.ofReal (Var[id; P] / (2 * t)) := by
  have ht_ne : t.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'; set m := ∫ x, x ∂P
  let κ : Kernel ℝ ℝ := Kernel.mk (fun x ↦ gaussianReal x t.toNNReal)
    (Measure.measurable_of_measurable_coe _ fun s hs ↦ by
      simp_rw [show ∀ x, gaussianReal x t.toNNReal s =
        ∫⁻ y in s, ENNReal.ofReal (gaussianPDFReal x t.toNNReal y) ∂volume from fun x ↦ by
          rw [gaussianReal_of_var_ne_zero x ht_ne, withDensity_apply _ hs]; rfl]
      exact Measurable.lintegral_prod_right' (measurable_gaussianPDFReal_uncurry ht).ennreal_ofReal)
  have _ : IsMarkovKernel κ := ⟨fun x ↦ by dsimp [κ]; infer_instance⟩
  let η : Kernel ℝ ℝ := Kernel.const ℝ (gaussianReal m t.toNNReal)
  have hcomp_P : κ ∘ₘ P = P ∗ gaussianReal 0 t.toNNReal := by
    ext s hs; rw [Measure.bind_apply hs κ.aemeasurable, Measure.conv,
      Measure.map_apply measurable_add hs, Measure.prod_apply (measurable_add hs)]
    refine lintegral_congr fun x ↦ ?_; dsimp [κ]
    rw [show gaussianReal x t.toNNReal = (gaussianReal 0 t.toNNReal).map (x + ·) by
      rw [gaussianReal_map_const_add, zero_add], Measure.map_apply (measurable_const_add x) hs]; rfl
  rw [← hcomp_P, show gaussianReal m t.toNNReal = η ∘ₘ P by simp [η]]
  calc klDiv (κ ∘ₘ P) (η ∘ₘ P) ≤ ∫⁻ x, klDiv (κ x) (η x) ∂P := klDiv_comp_same_le_lintegral
    _ = ∫⁻ x, ENNReal.ofReal ((x - m) ^ 2 / (2 * t)) ∂P := lintegral_congr fun x ↦ by
        dsimp [κ, η]; rw [klDiv_gaussianReal_same_var x m ht_ne, Real.coe_toNNReal _ ht.le]
    _ = ENNReal.ofReal (Var[id; P] / (2 * t)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_sub_sq_of_memLp_two h2 m).div_const
          (2 * t)) (ae_of_all _ fun _ ↦ div_nonneg (sq_nonneg _) (by positivity)), integral_div,
          show ∫ x, (x - m) ^ 2 ∂P = Var[id; P] from (variance_eq_integral h2.aemeasurable).symm]

/-- **Gaussian-channel relative-entropy bound against moment-matched Gaussian** (`t > 0`). -/
theorem klDiv_conv_gaussianReal_add_le {P : Measure ℝ} [IsProbabilityMeasure P] (h2 : MemLp id 2 P)
    {t : ℝ} (ht : 0 < t) : klDiv (P ∗ gaussianReal 0 t.toNNReal) (gaussianReal (∫ x, x ∂P) (Var[id;
    P] + t).toNNReal) ≤ ENNReal.ofReal (Var[id; P] / (2 * t)) := by
  obtain ⟨hm, hvar⟩ := integral_and_variance_conv_gaussianReal h2 t.toNNReal
  have hpyth := klDiv_eq_klDiv_gaussianReal_variance_add
    (memLp_id_two_conv_gaussianReal h2 t.toNNReal)
    (by rw [hvar, Real.coe_toNNReal _ ht.le]; linarith [variance_nonneg id P])
    (∫ x, x ∂P) (Real.toNNReal_pos.mpr ht).ne'
  rw [hm, hvar, Real.coe_toNNReal _ ht.le] at hpyth
  exact (le_self_add.trans_eq hpyth.symm).trans (klDiv_conv_gaussianReal_le h2 ht)

/-- Exact Gaussian-channel differential-entropy decomposition in `EReal` for `t > 0`. -/
theorem diffEntropy_conv_gaussianReal_eq_gaussian_sub_klDiv {P : Measure ℝ} [IsProbabilityMeasure P]
    (h2 : MemLp id 2 P) {t : ℝ} (ht : 0 < t) : diffEntropy (P ∗ gaussianReal 0 t.toNNReal) = ((2⁻¹ *
    Real.log (2 * Real.pi * Real.exp 1 * (Var[id; P] + t)) : ℝ) : EReal) - (klDiv (P ∗ gaussianReal
    0 t.toNNReal) (gaussianReal (∫ x, x ∂P) (Var[id; P] + t).toNNReal) : EReal) := by
  obtain ⟨hm, hvar⟩ := integral_and_variance_conv_gaussianReal h2 t.toNNReal
  have hid := diffEntropy_eq_gaussian_sub_klDiv (memLp_id_two_conv_gaussianReal h2 t.toNNReal)
    (by rw [hvar, Real.coe_toNNReal _ ht.le]; linarith [variance_nonneg id P])
  rwa [hm, hvar, Real.coe_toNNReal _ ht.le] at hid

/-- Real-valued Gaussian-channel differential-entropy decomposition for `t > 0`. -/
theorem toReal_diffEntropy_conv_gaussianReal_eq_sub_klDiv {P : Measure ℝ} [IsProbabilityMeasure P]
    (h2 : MemLp id 2 P) {t : ℝ} (ht : 0 < t) : (diffEntropy (P ∗ gaussianReal 0 t.toNNReal)).toReal
    = 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (Var[id; P] + t)) - (klDiv (P ∗ gaussianReal 0
    t.toNNReal) (gaussianReal (∫ x, x ∂P) (Var[id; P] + t).toNNReal)).toReal := by
  have hkl := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (klDiv_conv_gaussianReal_add_le h2 ht)
  have heq := diffEntropy_conv_gaussianReal_eq_gaussian_sub_klDiv h2 ht
  rw [← EReal.coe_ennreal_toReal hkl, ← EReal.coe_sub] at heq; rw [heq, EReal.toReal_coe]

/-- **De Bruijn's differential-entropy identity**: `(d/ds) h_ℝ(P_s)|_{s=t} = 2⁻¹ J_ℝ(P_t)`. -/
theorem hasDerivAt_toReal_diffEntropy_conv_gaussianReal {P : Measure ℝ} [IsProbabilityMeasure P] (h2
    : MemLp id 2 P) {t : ℝ} (ht : 0 < t) : HasDerivAt (fun s : ℝ ↦ (diffEntropy (P ∗ gaussianReal 0
    s.toNNReal)).toReal) (2⁻¹ * (locationFisherInfo (P ∗ gaussianReal 0 t.toNNReal)).toReal) t := by
  have hev : (fun s : ℝ ↦ -gaussianSmoothedNegentropy P s) =ᶠ[𝓝 t]
      fun s : ℝ ↦ (diffEntropy (P ∗ gaussianReal 0 s.toNNReal)).toReal := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [diffEntropy_conv_gaussianReal_eq_neg_smoothedNegentropy h2 hs, EReal.toReal_coe]
  rw [locationFisherInfo_conv_gaussianReal_eq_smoothedFisherInfo ht, ENNReal.toReal_ofReal
    (gaussianSmoothedFisherInfo_def P t ▸ integral_nonneg fun y ↦ div_nonneg (sq_nonneg _)
    (gaussianSmoothedPDF_pos P ht y).le)]
  exact (hasDerivAt_gaussianSmoothedNegentropy P h2 ht).neg.congr_of_eventuallyEq hev.symm
    |>.congr_deriv (by ring)

/-- Weak convergence `P ∗ gaussianReal 0 ε.toNNReal → P` in `ProbabilityMeasure ℝ` as `ε → 0⁺`. -/
theorem tendsto_conv_gaussianReal_nhdsWithin_zero (P : Measure ℝ) [IsProbabilityMeasure P] : Tendsto
    (fun ε : ℝ ↦ (P ∗ gaussianReal 0 ε.toNNReal).toProbabilityMeasure) (𝓝[>] 0) (𝓝
    P.toProbabilityMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
  change Tendsto (fun ε : ℝ ↦ ∫ y, (f : ℝ → ℝ) y ∂(P ∗ gaussianReal 0 ε.toNNReal)) (𝓝[>] 0) (𝓝 (∫ x,
    (f : ℝ → ℝ) x ∂P))
  have hconv_eq : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∫ y, (f : ℝ → ℝ) y ∂(P ∗ gaussianReal 0 ε.toNNReal) =
      ∫ p : ℝ × ℝ, f (p.1 + Real.sqrt ε * p.2) ∂(P.prod (gaussianReal 0 1)) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hsc : gaussianReal 0 ε.toNNReal =
        (gaussianReal 0 1).map (fun z : ℝ ↦ Real.sqrt ε * z) := by
      rw [gaussianReal_map_const_mul, mul_zero]; congr 1; ext; simp [Real.sq_sqrt hε.le, hε.le]
    have hmap : P ∗ gaussianReal 0 ε.toNNReal =
        (P.prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ ↦ p.1 + Real.sqrt ε * p.2) := by
      rw [Measure.conv, hsc]; nth_rw 1 [← Measure.map_id (μ := P)]
      rw [Measure.map_prod_map P (gaussianReal 0 1) measurable_id (measurable_const_mul (Real.sqrt
        ε)), Measure.map_map measurable_add (measurable_id.prodMap (measurable_const_mul (Real.sqrt
        ε)))]; rfl
    rw [hmap, integral_map (by fun_prop) f.continuous.aestronglyMeasurable]
  have hlim : Tendsto (fun ε : ℝ ↦ ∫ p : ℝ × ℝ, f (p.1 + Real.sqrt ε * p.2) ∂(P.prod (gaussianReal 0
    1))) (𝓝[>] 0) (𝓝 (∫ p : ℝ × ℝ, f (p.1 + Real.sqrt 0 * p.2) ∂(P.prod (gaussianReal 0 1)))) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖) (Eventually.of_forall fun _ ↦
    (f.continuous.comp (by fun_prop)).aestronglyMeasurable) (Eventually.of_forall fun _ ↦ ae_of_all
    _ fun _ ↦ f.norm_coe_le_norm _) (integrable_const ‖f‖) (ae_of_all _ fun p ↦
    (f.continuous.tendsto (p.1 + Real.sqrt 0 * p.2)).comp (tendsto_const_nhds.add
    (((Real.continuous_sqrt.tendsto 0).comp (tendsto_id.mono_left nhdsWithin_le_nhds)).mul_const
    p.2)))
  rw [show ∫ x, (f : ℝ → ℝ) x ∂P = ∫ p : ℝ × ℝ, f (p.1 + Real.sqrt 0 * p.2)
    ∂(P.prod (gaussianReal 0 1)) by simp [integral_comp_fst f.continuous.measurable]]
  exact hlim.congr' (hconv_eq.mono fun _ hε ↦ hε.symm)

/-- Weak convergence `gaussianReal m (v + ε).toNNReal → gaussianReal m v.toNNReal` as `ε → 0⁺`. -/
theorem tendsto_gaussianReal_add_nhdsWithin_zero (m : ℝ) {v : ℝ} (hv : 0 ≤ v) : Tendsto (fun ε : ℝ ↦
    (gaussianReal m (v + ε).toNNReal).toProbabilityMeasure) (𝓝[>] 0) (𝓝 (gaussianReal m
    v.toNNReal).toProbabilityMeasure) := by
  refine (tendsto_conv_gaussianReal_nhdsWithin_zero (gaussianReal m v.toNNReal)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact ProbabilityMeasure.toMeasure_injective (by simp only [Measure.coe_toProbabilityMeasure]; rw
    [gaussianReal_conv_gaussianReal, add_zero, Real.toNNReal_add hv hε.le])

private lemma tendsto_klDiv_conv_gaussianReal {P : Measure ℝ} [IsProbabilityMeasure P] (m : ℝ) {v :
    ℝ} (hv : 0 ≤ v) : Tendsto (fun ε : ℝ ↦ klDiv (P ∗ gaussianReal 0 ε.toNNReal) (gaussianReal m (v
    + ε).toNNReal)) (𝓝[>] 0) (𝓝 (klDiv P (gaussianReal m v.toNNReal))) := by
  have hpair := (tendsto_conv_gaussianReal_nhdsWithin_zero P).prodMk_nhds
    (tendsto_gaussianReal_add_nhdsWithin_zero m hv)
  have hlsc := TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure (α := ℝ)
  have hdp : ∀ᶠ ε : ℝ in 𝓝[>] 0, klDiv (P ∗ gaussianReal 0 ε.toNNReal)
      (gaussianReal m (v + ε).toNNReal) ≤ klDiv P (gaussianReal m v.toNNReal) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [show gaussianReal m (v + ε).toNNReal = gaussianReal m v.toNNReal ∗ gaussianReal 0 ε.toNNReal
      by rw [gaussianReal_conv_gaussianReal, add_zero, Real.toNNReal_add hv hε.le]]
    exact (klDiv_map_le _ _ measurable_add).trans_eq (by rw [← Measure.compProd_const, ←
      Measure.compProd_const, klDiv_compProd_left])
  exact tendsto_order.mpr ⟨fun a ha ↦ hpair.eventually (hlsc.lowerSemicontinuousAt _ a ha), fun b hb
    ↦ hdp.mono fun _ hε ↦ hε.trans_lt hb⟩

private lemma hasDerivAt_stamGap {P : Measure ℝ} {ρ : Lp ℝ 2 P} (hρ : HasLocationScore P ρ) (h2 :
    MemLp id 2 P) {s : ℝ} (hs : 0 < s) : HasDerivAt (fun u : ℝ ↦ 2⁻¹ * Real.log (1 +
    (locationFisherInfo P).toReal * u) - (diffEntropy (P ∗ gaussianReal 0 u.toNNReal)).toReal) (2⁻¹
    * ((locationFisherInfo P).toReal / (1 + (locationFisherInfo P).toReal * s) - (locationFisherInfo
    (P ∗ gaussianReal 0 s.toNNReal)).toReal)) s := by
  let _ := hρ.isProbabilityMeasure; set J := (locationFisherInfo P).toReal
  have h1Js : 0 < 1 + J * s := by linarith [mul_pos hρ.toReal_locationFisherInfo_pos hs]
  have hlin : HasDerivAt (fun u : ℝ ↦ 1 + J * u) J s := by
    simpa using ((hasDerivAt_id s).const_mul J).const_add 1
  exact (((hlin.log h1Js.ne').const_mul 2⁻¹).sub (hasDerivAt_toReal_diffEntropy_conv_gaussianReal h2
    hs)).congr_deriv (by ring)

private lemma monotoneOn_stamGap {P : Measure ℝ} {ρ : Lp ℝ 2 P} (hρ : HasLocationScore P ρ) (h2 :
    MemLp id 2 P) : MonotoneOn (fun u : ℝ ↦ 2⁻¹ * Real.log (1 + (locationFisherInfo P).toReal * u) -
    (diffEntropy (P ∗ gaussianReal 0 u.toNNReal)).toReal) (Set.Ioi 0) := by
  let _ := hρ.isProbabilityMeasure; set J := (locationFisherInfo P).toReal
  have hJ_pos : 0 < J := hρ.toReal_locationFisherInfo_pos
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun s (hs : 0 < s) ↦ (hasDerivAt_stamGap hρ h2 hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hasDerivAt_stamGap hρ h2 (by rwa [interior_Ioi] at hs)).differentiableAt
      |>.differentiableWithinAt) fun s hs ↦ ?_
  have hs_pos : 0 < s := by rwa [interior_Ioi] at hs
  rw [(hasDerivAt_stamGap hρ h2 hs_pos).deriv]
  have hbs := hρ.toReal_locationFisherInfo_conv_le (hasLocationScore_gaussianReal 0
    (Real.toNNReal_pos.mpr hs_pos).ne')
  rw [locationFisherInfo_gaussianReal, ENNReal.toReal_inv, ENNReal.coe_toReal, Real.coe_toNNReal _
    hs_pos.le] at hbs
  have hfrac : (J * s⁻¹) / (J + s⁻¹) = J / (1 + J * s) := by
    rw [div_eq_div_iff (add_pos hJ_pos (inv_pos.mpr hs_pos)).ne' (by positivity)]
    field_simp [hs_pos.ne']; ring
  linarith

private lemma tendsto_stam_asymptotic (J σ2 : ℝ) (hJ : 0 < J) : Tendsto (fun T : ℝ ↦ 2⁻¹ * Real.log
    (2 * Real.pi * Real.exp 1 * ((σ2 + T) / (1 + J * T))) - σ2 / (2 * T)) atTop (𝓝 (2⁻¹ * Real.log
    (2 * Real.pi * Real.exp 1 / J))) ∧ Tendsto (fun T : ℝ ↦ 2⁻¹ * Real.log ((1 + J * T) / (2 *
    Real.pi * Real.exp 1 * (σ2 + T)))) atTop (𝓝 (-(2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 / J))))
    := by
  have h_inv : Tendsto (fun T : ℝ ↦ T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h_rat : Tendsto (fun T : ℝ ↦ (σ2 + T) / (1 + J * T)) atTop (𝓝 J⁻¹) := by
    have hdiv := (by simpa using (h_inv.const_mul σ2).add_const 1 : Tendsto (fun T : ℝ ↦ σ2 * T⁻¹ +
      1) atTop (𝓝 1)).div (by simpa using h_inv.add_const J : Tendsto (fun T : ℝ ↦ T⁻¹ + J) atTop (𝓝
      J)) hJ.ne'
    rw [one_div] at hdiv; refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    change (σ2 * T⁻¹ + 1) / (T⁻¹ + J) = (σ2 + T) / (1 + J * T)
    rw [div_eq_div_iff (by positivity) (by positivity)]; field_simp [hT.ne']
  have h_tail : Tendsto (fun T : ℝ ↦ σ2 / (2 * T)) atTop (𝓝 0) := by
    rw [show (fun T : ℝ ↦ σ2 / (2 * T)) = fun T ↦ (σ2 / 2) * T⁻¹ from funext fun _ ↦ by ring]
    simpa using h_inv.const_mul (σ2 / 2)
  have h2pe : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have h_log := ((Real.continuousAt_log (mul_pos h2pe (inv_pos.mpr hJ)).ne').tendsto.comp
    (h_rat.const_mul (2 * Real.pi * Real.exp 1))).const_mul (2⁻¹ : ℝ)
  rw [← div_eq_mul_inv] at h_log
  refine ⟨by simpa using h_log.sub h_tail, h_log.neg.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T _
  change -(2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * ((σ2 + T) / (1 + J * T)))) = 2⁻¹ * Real.log
    ((1 + J * T) / (2 * Real.pi * Real.exp 1 * (σ2 + T)))
  rw [← mul_div_assoc, ← inv_div (1 + J * T), Real.log_inv]; ring

private lemma smoothed_stam_lower_bound {P : Measure ℝ} {ρ : Lp ℝ 2 P} (hρ : HasLocationScore P ρ)
    (h2 : MemLp id 2 P) {ε : ℝ} (hε : 0 < ε) : 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 /
    (locationFisherInfo P).toReal) + 2⁻¹ * Real.log (1 + (locationFisherInfo P).toReal * ε) ≤
    (diffEntropy (P ∗ gaussianReal 0 ε.toNNReal)).toReal := by
  let _ := hρ.isProbabilityMeasure; set J := (locationFisherInfo P).toReal; set σ2 := Var[id; P]
  have hJ_pos : 0 < J := hρ.toReal_locationFisherInfo_pos; have hσ2_nn := variance_nonneg id P
  have hev : ∀ᶠ T : ℝ in atTop,
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * ((σ2 + T) / (1 + J * T))) - σ2 / (2 * T) ≤
        (diffEntropy (P ∗ gaussianReal 0 ε.toNNReal)).toReal - 2⁻¹ * Real.log (1 + J * ε) := by
    filter_upwards [eventually_ge_atTop ε] with T hT; have hT_pos : 0 < T := hε.trans_le hT
    have hgap := monotoneOn_stamGap hρ h2 hε hT_pos hT
    have hkl_le := ENNReal.toReal_le_of_le_ofReal (by positivity) (klDiv_conv_gaussianReal_add_le h2
      hT_pos)
    have hdecomp := toReal_diffEntropy_conv_gaussianReal_eq_sub_klDiv h2 hT_pos
    have hlog_split : 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * ((σ2 + T) / (1 + J * T))) =
        2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (σ2 + T)) - 2⁻¹ * Real.log (1 + J * T) := by
      rw [← mul_div_assoc, Real.log_div (by positivity) (by positivity)]; ring
    linarith
  linarith [le_of_tendsto (tendsto_stam_asymptotic J σ2 hJ_pos).1 hev]

private lemma tendsto_log_const_add (c b : ℝ) (hc : c ≠ 0) : Tendsto (fun u : ℝ ↦ 2⁻¹ * Real.log (c
    + b * u)) (𝓝[>] 0) (𝓝 (2⁻¹ * Real.log c)) := by
  have hcont : ContinuousAt (fun u : ℝ ↦ 2⁻¹ * Real.log (c + b * u)) 0 := by
    have hne : (c + b * 0 : ℝ) ≠ 0 := by simpa using hc
    fun_prop (disch := exact hne)
  simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Under `HasLocationScore P ρ` and `MemLp id 2 P`, `klDiv P N(m, σ²) ≠ ∞`. -/
theorem HasLocationScore.klDiv_gaussianReal_variance_ne_top {P : Measure ℝ} {ρ : Lp ℝ 2 P} (hρ :
    HasLocationScore P ρ) (h2 : MemLp id 2 P) : klDiv P (gaussianReal (∫ x, x ∂P) (Var[id;
    P]).toNNReal) ≠ ∞ := by
  let _ := hρ.isProbabilityMeasure; set m := ∫ x, x ∂P; set σ2 := Var[id; P]
  set J := (locationFisherInfo P).toReal; have hσ2_pos : 0 < σ2 := hρ.variance_id_pos h2
  have hJ_pos : 0 < J := hρ.toReal_locationFisherInfo_pos
  have hub : ∀ᶠ ε : ℝ in 𝓝[>] 0, klDiv (P ∗ gaussianReal 0 ε.toNNReal)
      (gaussianReal m (σ2 + ε).toNNReal) ≤ ENNReal.ofReal (2⁻¹ * Real.log ((σ2 + 1) * J)) := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ε ⟨hε_pos, hε_lt⟩
    rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (klDiv_conv_gaussianReal_add_le h2 hε_pos))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlow := smoothed_stam_lower_bound hρ h2 hε_pos
    have hdecomp := toReal_diffEntropy_conv_gaussianReal_eq_sub_klDiv h2 hε_pos
    have hlog1 : 0 ≤ 2⁻¹ * Real.log (1 + J * ε) := mul_nonneg (by positivity) (Real.log_nonneg
      (by linarith [mul_pos hJ_pos hε_pos]))
    have hlog_ub : 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (σ2 + ε)) ≤ 2⁻¹ * Real.log (2 *
      Real.pi * Real.exp 1 * (σ2 + 1)) := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith : σ2 + ε ≤ σ2 + 1) (by positivity))) (by positivity)
    have hB_eq : 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (σ2 + 1)) -
        2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 / J) = 2⁻¹ * Real.log ((σ2 + 1) * J) := by
      rw [← mul_sub, ← Real.log_div (by positivity) (by positivity)]
      congr 2; field_simp [hJ_pos.ne', Real.pi_ne_zero, (Real.exp_pos 1).ne']
    linarith
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_of_tendsto (tendsto_klDiv_conv_gaussianReal m
    hσ2_pos.le) hub)

/-- Under `HasLocationScore P ρ` and `MemLp id 2 P`, `diffEntropy P ≠ ⊥`. -/
theorem HasLocationScore.diffEntropy_ne_bot {P : Measure ℝ} {ρ : Lp ℝ 2 P} (hρ : HasLocationScore P
    ρ) (h2 : MemLp id 2 P) : diffEntropy P ≠ ⊥ := by
  let _ := hρ.isProbabilityMeasure; rw [diffEntropy_eq_gaussian_sub_klDiv h2
    (hρ.variance_id_pos h2), ← EReal.coe_ennreal_toReal (hρ.klDiv_gaussianReal_variance_ne_top h2),
    ← EReal.coe_sub]; exact EReal.coe_ne_bot _

/-- Under `HasLocationScore P ρ` and `MemLp id 2 P`, `diffEntropy P ≠ ⊤`. -/
theorem HasLocationScore.diffEntropy_ne_top {P : Measure ℝ} {ρ : Lp ℝ 2 P} (hρ : HasLocationScore P
    ρ) (h2 : MemLp id 2 P) : diffEntropy P ≠ ⊤ := by
  let _ := hρ.isProbabilityMeasure; exact diffEntropy_ne_top_of_memLp_two h2

/-- **Right-continuity of Gaussian-smoothed differential entropy at `0⁺`**. -/
theorem HasLocationScore.tendsto_toReal_diffEntropy_conv_gaussianReal {P : Measure ℝ} {ρ : Lp ℝ 2 P}
    (hρ : HasLocationScore P ρ) (h2 : MemLp id 2 P) : Tendsto (fun ε : ℝ ↦ (diffEntropy (P ∗
    gaussianReal 0 ε.toNNReal)).toReal) (𝓝[>] 0) (𝓝 (diffEntropy P).toReal) := by
  let _ := hρ.isProbabilityMeasure; set m := ∫ x, x ∂P; set σ2 := Var[id; P]
  have hσ2_pos : 0 < σ2 := hρ.variance_id_pos h2
  have hkl_ne := hρ.klDiv_gaussianReal_variance_ne_top h2
  have htend_kl := (ENNReal.continuousAt_toReal hkl_ne).tendsto.comp
    (tendsto_klDiv_conv_gaussianReal m hσ2_pos.le)
  have htend_log : Tendsto (fun ε : ℝ ↦ 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (σ2 + ε)))
      (𝓝[>] 0) (𝓝 (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * σ2))) := by
    simpa [mul_add] using tendsto_log_const_add (2 * Real.pi * Real.exp 1 * σ2) (2 * Real.pi *
      Real.exp 1) (by positivity)
  have hid := diffEntropy_eq_gaussian_sub_klDiv h2 hσ2_pos
  rw [← EReal.coe_ennreal_toReal hkl_ne, ← EReal.coe_sub] at hid; rw [hid, EReal.toReal_coe]
  refine (htend_log.sub htend_kl).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using
    (toReal_diffEntropy_conv_gaussianReal_eq_sub_klDiv h2 hε).symm

/-- **Stam's Fisher-information isoperimetric inequality** (logarithmic form). -/
theorem HasLocationScore.log_div_locationFisherInfo_le_toReal_diffEntropy {P : Measure ℝ} {ρ : Lp ℝ
    2 P} (hρ : HasLocationScore P ρ) (h2 : MemLp id 2 P) : 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1
    / (locationFisherInfo P).toReal) ≤ (diffEntropy P).toReal := by
  have hlim_lhs : Tendsto
      (fun ε : ℝ ↦ 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 / (locationFisherInfo P).toReal) +
        2⁻¹ * Real.log (1 + (locationFisherInfo P).toReal * ε))
      (𝓝[>] 0) (𝓝 (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 / (locationFisherInfo P).toReal))) := by
    simpa using tendsto_const_nhds.add (tendsto_log_const_add 1 _ one_ne_zero)
  refine le_of_tendsto_of_tendsto hlim_lhs (hρ.tendsto_toReal_diffEntropy_conv_gaussianReal h2) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using smoothed_stam_lower_bound hρ h2 hε

/-- **Stam's Fisher-information isoperimetric inequality** (entropy-power product form). -/
theorem HasLocationScore.two_pi_exp_one_le_exp_mul_locationFisherInfo {P : Measure ℝ} {ρ : Lp ℝ 2 P}
    (hρ : HasLocationScore P ρ) (h2 : MemLp id 2 P) : 2 * Real.pi * Real.exp 1 ≤ Real.exp (2 *
    (diffEntropy P).toReal) * (locationFisherInfo P).toReal := by
  have hJ_pos : 0 < (locationFisherInfo P).toReal := hρ.toReal_locationFisherInfo_pos
  have hlog := hρ.log_div_locationFisherInfo_le_toReal_diffEntropy h2
  have hexp := Real.exp_le_exp.mpr (by linarith : Real.log (2 * Real.pi * Real.exp 1 /
    (locationFisherInfo P).toReal) ≤ 2 * (diffEntropy P).toReal)
  rwa [Real.exp_log (div_pos (by positivity) hJ_pos), div_le_iff₀ hJ_pos] at hexp

private lemma eq_gaussianReal_of_blachman_stam_eq_one {P : Measure ℝ} {ρ : Lp ℝ 2 P} (hρ :
    HasLocationScore P ρ) (h2 : MemLp id 2 P) (hJ1 : (locationFisherInfo (P ∗ gaussianReal 0
    1)).toReal = (locationFisherInfo P).toReal / (1 + (locationFisherInfo P).toReal)) : ∃ (m : ℝ) (v
    : ℝ≥0), v ≠ 0 ∧ P = gaussianReal m v := by
  let _ := hρ.isProbabilityMeasure; set J₁ := (locationFisherInfo P).toReal
  have hν := hasLocationScore_gaussianReal 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have hJ₂_eq : (locationFisherInfo (gaussianReal 0 1)).toReal = 1 := by simp
  have hae_prod := (hρ.toReal_locationFisherInfo_conv_eq_iff hν (hρ.conv (gaussianReal 0 1))).mp
    (by rw [hJ1, hJ₂_eq, mul_one, add_comm])
  set w := (1 : ℝ) / (J₁ + 1); set w' := J₁ / (J₁ + 1); have hw_pos : 0 < w := div_pos one_pos
    (add_pos hρ.toReal_locationFisherInfo_pos one_pos)
  have hsnd : MeasurePreserving Prod.snd (P.prod (gaussianReal 0 1)) (gaussianReal 0 1) :=
    measurePreserving_snd
  have hae_lin : ∀ᵐ p ∂(P.prod (gaussianReal 0 1)),
      convLocationScore hρ (gaussianReal 0 1) (p.1 + p.2) = w * ρ p.1 + w' * p.2 := by
    filter_upwards [hae_prod, hsnd.quasiMeasurePreserving.ae_eq_comp (gaussianLocationScore_ae_eq 0
      1)] with p hp hg
    change gaussianLocationScore 0 1 p.2 = (p.2 - 0) / (1 : ℝ≥0) at hg
    rw [hp, hg, hJ₂_eq]; dsimp only [w, w', J₁]; simp
  obtain ⟨x₀, hx₀⟩ := (Measure.ae_ae_of_ae_prod hae_lin).exists; set c₀ : ℝ := w * ρ x₀ - w' * x₀
  have hvol_ae : ∀ᵐ z ∂volume, convLocationScore hρ (gaussianReal 0 1) z = w' * z + c₀ := by
    have hmap : ∀ᵐ z ∂(gaussianReal 0 1).map (x₀ + ·),
        convLocationScore hρ (gaussianReal 0 1) z = w' * z + c₀ :=
      (ae_map_iff (by fun_prop) (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
        (by fun_prop))).mpr (hx₀.mono fun _ hy ↦ by dsimp only [c₀] at hy ⊢; linarith)
    rw [gaussianReal_map_const_add, zero_add, gaussianReal_of_var_ne_zero x₀ one_ne_zero,
      ae_withDensity_iff (measurable_gaussianPDF x₀ 1)] at hmap
    exact hmap.mono fun z hz ↦ hz (ENNReal.ofReal_pos.mpr (gaussianPDFReal_pos x₀ 1 z
      one_ne_zero)).ne'
  have hconv_ac : P ∗ gaussianReal 0 1 ≪ volume := Measure.conv_absolutelyContinuous
    (gaussianReal_of_var_ne_zero 0 one_ne_zero ▸ withDensity_absolutelyContinuous volume _)
  have hae_x_prod : ∀ᵐ p ∂(P.prod (gaussianReal 0 1)), ρ p.1 = (w' / w) * p.1 + c₀ / w := by
    filter_upwards [hae_lin, ae_eq_comp_add_prod (hconv_ac.ae_le hvol_ae)] with p h₁ h₂
    have h3 : w * ρ p.1 = w' * p.1 + c₀ := by linarith
    field_simp [hw_pos.ne'] at h3 ⊢; linarith
  have hae_P : ∀ᵐ x ∂P, ρ x = (w' / w) * x + c₀ / w := (Measure.ae_ae_of_ae_prod hae_x_prod).mono
    fun _ hx ↦ hx.exists.choose_spec
  set m := ∫ x, x ∂P; set v := Var[id; P]; have hv_pos : 0 < v := hρ.variance_id_pos h2
  have hmean : 0 = (w' / w) * m + c₀ / w := by
    rw [← hρ.integral_eq_zero, integral_congr_ae hae_P, integral_add ((show Integrable (fun x : ℝ ↦
      x) P from h2.integrable one_le_two).const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hae_cent : ∀ᵐ x ∂P, ρ x = (w' / w) * (x - m) := hae_P.mono fun _ hx ↦ by linarith
  have hcov : 1 = (w' / w) * v := by
    rw [← hρ.integral_sub_mean_mul_eq_one h2, integral_congr_ae (hae_cent.mono fun x hx ↦
        show (x - m) * ρ x = (w' / w) * (x - m) ^ 2 by rw [hx]; ring), integral_const_mul,
      show ∫ x, (x - m) ^ 2 ∂P = v from (variance_eq_integral h2.aemeasurable).symm]
  have ha_eq : w' / w = v⁻¹ := by field_simp [hv_pos.ne'] at hcov ⊢; linarith
  have hid := hρ.integral_sub_linear_sq_eq h2
  rw [integral_congr_ae (hae_cent.mono fun x hx ↦ show (ρ x - (x - m) / v) ^ 2 = (0 : ℝ) by
      rw [hx, ha_eq, div_eq_inv_mul, sub_self, zero_pow two_ne_zero]), integral_zero] at hid
  have hcr_eq : (locationFisherInfo P).toReal * Var[id; P] = 1 := by
    rw [sub_eq_zero.mp hid.symm, inv_mul_cancel₀ hv_pos.ne']
  obtain ⟨v_nn, hv_nn, hP_eq⟩ := (hρ.locationFisherInfo_mul_variance_eq_one_iff h2).mp hcr_eq
  exact ⟨m, v_nn, hv_nn, hP_eq⟩

/-- **Equality characterization in Stam's isoperimetric inequality** (logarithmic form). -/
theorem HasLocationScore.toReal_diffEntropy_eq_log_div_locationFisherInfo_iff {P : Measure ℝ} {ρ :
    Lp ℝ 2 P} (hρ : HasLocationScore P ρ) (h2 : MemLp id 2 P) : (diffEntropy P).toReal = 2⁻¹ *
    Real.log (2 * Real.pi * Real.exp 1 / (locationFisherInfo P).toReal) ↔ ∃ (m : ℝ) (v : ℝ≥0), v ≠ 0
    ∧ P = gaussianReal m v := by
  let _ := hρ.isProbabilityMeasure; refine ⟨fun heq ↦ ?_, fun ⟨m, v, hv, hP⟩ ↦ ?_⟩
  · set J := (locationFisherInfo P).toReal; set σ2 := Var[id; P]
    have hJ_pos : 0 < J := hρ.toReal_locationFisherInfo_pos; have hσ2_nn := variance_nonneg id P
    let Φ : ℝ → ℝ := fun u ↦ 2⁻¹ * Real.log (1 + J * u) - (diffEntropy (P ∗ gaussianReal 0
      u.toNNReal)).toReal
    set L := -(2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 / J))
    have hΦ_mono : MonotoneOn Φ (Set.Ioi 0) := monotoneOn_stamGap hρ h2
    have hΦ_zero : Tendsto Φ (𝓝[>] 0) (𝓝 L) := by
      simpa [Φ, L, heq] using (tendsto_log_const_add 1 J one_ne_zero).sub
        (hρ.tendsto_toReal_diffEntropy_conv_gaussianReal h2)
    have hΦ_top : Tendsto Φ atTop (𝓝 L) := by
      have hkl_zero : Tendsto (fun T : ℝ ↦ (klDiv (P ∗ gaussianReal 0 T.toNNReal)
          (gaussianReal (∫ x, x ∂P) (σ2 + T).toNNReal)).toReal) atTop (𝓝 0) := by
        refine squeeze_zero' (g := fun T : ℝ ↦ σ2 / (2 * T))
          (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_ ?_
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
          exact ENNReal.toReal_le_of_le_ofReal (div_nonneg hσ2_nn (by positivity))
            (klDiv_conv_gaussianReal_add_le h2 hT)
        · rw [show (fun T : ℝ ↦ σ2 / (2 * T)) = fun T ↦ (σ2 / 2) * T⁻¹ from funext fun _ ↦ by ring]
          simpa using tendsto_inv_atTop_zero.const_mul (σ2 / 2)
      have hlim_sum := (tendsto_stam_asymptotic J σ2 hJ_pos).2.add hkl_zero
      rw [add_zero] at hlim_sum; refine hlim_sum.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT; dsimp only [Φ]
      have hσT_pos : 0 < σ2 + T := add_pos_of_nonneg_of_pos hσ2_nn hT
      rw [toReal_diffEntropy_conv_gaussianReal_eq_sub_klDiv h2 hT, Real.log_div (by positivity)
        (by positivity)]; ring
    have hΦ_ev : Φ =ᶠ[𝓝 1] fun _ ↦ L := by
      filter_upwards [Ioi_mem_nhds one_pos] with t ht
      refine le_antisymm (ge_of_tendsto hΦ_top ?_) (le_of_tendsto hΦ_zero ?_)
      · filter_upwards [eventually_ge_atTop t] with T hT using hΦ_mono ht (ht.trans_le hT) hT
      · filter_upwards [Ioo_mem_nhdsGT ht] with ε hε using hΦ_mono hε.1 ht hε.2.le
    have hd_eq := (hasDerivAt_stamGap hρ h2 one_pos).unique ((hasDerivAt_const (1 : ℝ)
      L).congr_of_eventuallyEq hΦ_ev)
    rw [mul_one, show (1 : ℝ).toNNReal = 1 by simp] at hd_eq
    exact eq_gaussianReal_of_blachman_stam_eq_one hρ h2 (by linarith)
  · rw [congrArg diffEntropy hP, congrArg locationFisherInfo hP, diffEntropy_gaussianReal m hv,
      EReal.toReal_coe, locationFisherInfo_gaussianReal, ENNReal.toReal_inv, ENNReal.coe_toReal,
      div_inv_eq_mul]

/-- **Equality characterization in Stam's inequality** (entropy-power product form). -/
theorem HasLocationScore.two_pi_exp_one_eq_exp_mul_locationFisherInfo_iff {P : Measure ℝ} {ρ : Lp ℝ
    2 P} (hρ : HasLocationScore P ρ) (h2 : MemLp id 2 P) : 2 * Real.pi * Real.exp 1 = Real.exp (2 *
    (diffEntropy P).toReal) * (locationFisherInfo P).toReal ↔ ∃ (m : ℝ) (v : ℝ≥0), v ≠ 0 ∧ P =
    gaussianReal m v := by
  have hJ_pos : 0 < (locationFisherInfo P).toReal := hρ.toReal_locationFisherInfo_pos
  rw [← hρ.toReal_diffEntropy_eq_log_div_locationFisherInfo_iff h2]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hlog := congrArg Real.log ((div_eq_iff hJ_pos.ne').mpr h); rw [Real.log_exp] at hlog
    linarith
  · rw [show 2 * (diffEntropy P).toReal = Real.log (2 * Real.pi * Real.exp 1 /
      (locationFisherInfo P).toReal) by linarith, Real.exp_log (div_pos (by positivity) hJ_pos),
      div_mul_cancel₀ _ hJ_pos.ne']

/-- Standard Gaussian attainment witness in Stam's isoperimetric inequality (`gaussianReal 0 1`). -/
theorem two_pi_exp_one_eq_exp_mul_locationFisherInfo_gaussianReal_zero_one : 2 * Real.pi * Real.exp
    1 = Real.exp (2 * (diffEntropy (gaussianReal 0 1)).toReal) * (locationFisherInfo (gaussianReal 0
    1)).toReal :=
  ((hasLocationScore_gaussianReal 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0))
    |>.two_pi_exp_one_eq_exp_mul_locationFisherInfo_iff
      (memLp_id_gaussianReal' 2 (by norm_num))).mpr ⟨0, 1, one_ne_zero, rfl⟩

/-- Non-Gaussian strict separation witness (`bimodalGaussianMixture`) in Stam's inequality. -/
theorem two_pi_exp_one_lt_exp_mul_locationFisherInfo_bimodalGaussianMixture : 2 * Real.pi * Real.exp
    1 < Real.exp (2 * (diffEntropy bimodalGaussianMixture).toReal) * (locationFisherInfo
    bimodalGaussianMixture).toReal := by
  obtain ⟨ρ, hρ⟩ := exists_hasLocationScore_bimodalGaussianMixture
  refine lt_of_le_of_ne (hρ.two_pi_exp_one_le_exp_mul_locationFisherInfo
    memLp_id_two_bimodalGaussianMixture) fun heq ↦ ?_
  obtain ⟨m, v, hv, hgauss⟩ := (hρ.two_pi_exp_one_eq_exp_mul_locationFisherInfo_iff
    memLp_id_two_bimodalGaussianMixture).mp heq
  have hm : ∫ x, x ∂bimodalGaussianMixture = m := by
    rw [congrArg (fun μ : Measure ℝ ↦ ∫ x, x ∂μ) hgauss, integral_id_gaussianReal]
  exact one_lt_locationFisherInfo_mul_variance_bimodalGaussianMixture.ne'
    ((hρ.locationFisherInfo_mul_variance_eq_one_iff memLp_id_two_bimodalGaussianMixture).mpr
      ⟨v, hv, hm.symm ▸ hgauss⟩)
end InformationTheory
