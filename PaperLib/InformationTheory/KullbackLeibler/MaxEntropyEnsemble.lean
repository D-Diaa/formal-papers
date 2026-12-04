module

public import PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference

/-!
# Macrocanonical and Microcanonical Maximum-Entropy Ensembles

Given a reference probability measure $\mu$ on a measurable space $X$ and a constraint observable
$G : X \to F$, we study the two classical minimum relative-entropy (maximum-entropy) ensembles:

- **Macrocanonical (expectation-constrained) distributions**
  (`InformationTheory.IsMacrocanonicalDist`): probability measures $\pi$ with $\pi$-integrable $G$
  and $\int G\,d\pi = 0$ that minimize $D_{\mathrm{KL}}(\cdot \Vert \mu)$ over all such
  expectation-constrained probability measures.
- **Microcanonical (almost-sure-constrained) distributions**
  (`InformationTheory.IsMicrocanonicalDist`): probability measures $\pi$ satisfying $G = 0$
  $\pi$-almost everywhere that minimize $D_{\mathrm{KL}}(\cdot \Vert \mu)$ over all probability
  measures concentrated on the zero level set $S = G^{-1}(\{0\})$.

For any normed group observable $G$, the almost-sure constraint $G = 0$ is equivalent to the
expectation constraint $\int \Vert G(x)\Vert\,d\pi(x) = 0$
(`InformationTheory.ae_eq_zero_iff_integral_norm_eq_zero`), yielding the exact equivalence between
microcanonical distributions for $G$ and macrocanonical distributions for $\Vert G \Vert$
(`InformationTheory.isMicrocanonicalDist_iff_isMacrocanonicalDist_norm`).

For the microcanonical problem on a measurable zero set $S = G^{-1}(\{0\})$ of positive $\mu$-mass,
the conditioned measure $\pi = \mu(S)^{-1} \mu|_S$ satisfies the Pythagorean identity
$D_{\mathrm{KL}}(\sigma \Vert \mu) = D_{\mathrm{KL}}(\sigma \Vert \pi) + \log(\mu(S)^{-1})$ for
every probability measure $\sigma$ concentrated on $S$
(`InformationTheory.klDiv_eq_klDiv_condRestrict_add`), has divergence
$D_{\mathrm{KL}}(\pi \Vert \mu) = -\log \mu(S)$ (`InformationTheory.klDiv_condRestrict`), and is
the unique microcanonical distribution
(`InformationTheory.isMicrocanonicalDist_iff_eq_condRestrict`).

For the macrocanonical problem with a Hilbert-space-valued observable $G : X \to F$ and a Lagrange
multiplier $\theta \in F$ whose Gibbs measure
$\pi = \mu_{\mu, 1, \langle \theta, G \rangle}$ (`MeasureTheory.gibbsMeasure`) satisfies the
expectation constraint $\int G\,d\pi = 0$, the free-energy Kullback–Leibler gap identity yields the
Pythagorean identity $D_{\mathrm{KL}}(\sigma \Vert \mu) = D_{\mathrm{KL}}(\sigma \Vert \pi) -
\log Z_\mu(1, \langle \theta, G \rangle) = D_{\mathrm{KL}}(\sigma \Vert \pi) +
D_{\mathrm{KL}}(\pi \Vert \mu)$
(`InformationTheory.coe_klDiv_eq_klDiv_gibbsMeasure_sub_logPartition`,
`InformationTheory.klDiv_eq_klDiv_gibbsMeasure_sub_logPartition`,
`InformationTheory.klDiv_eq_klDiv_gibbsMeasure_add`), proving that $\pi$ is the unique
macrocanonical distribution (`InformationTheory.isMacrocanonicalDist_gibbsMeasure`,
`InformationTheory.eq_gibbsMeasure_of_isMacrocanonicalDist`,
`InformationTheory.isMacrocanonicalDist_iff_eq_gibbsMeasure`).

All results are established under standard Lean axioms.

## Main declarations

- `InformationTheory.IsMacrocanonicalDist`, `InformationTheory.IsMicrocanonicalDist`:
  macrocanonical and microcanonical minimum-KL ensemble predicates with unfolding and accessor APIs.
- `InformationTheory.ae_eq_zero_iff_integral_norm_eq_zero`,
  `InformationTheory.isMicrocanonicalDist_iff_isMacrocanonicalDist_norm`: equivalence between
  almost-sure zero constraints and vanishing mean norm.
- `InformationTheory.klDiv_condRestrict`, `InformationTheory.klDiv_eq_klDiv_condRestrict_add`,
  `InformationTheory.isMicrocanonicalDist_condRestrict`,
  `InformationTheory.eq_condRestrict_of_isMicrocanonicalDist`,
  `InformationTheory.isMicrocanonicalDist_iff_eq_condRestrict`: microcanonical conditioning
  optimality, divergence formula, and uniqueness.
- `InformationTheory.coe_klDiv_eq_klDiv_gibbsMeasure_sub_logPartition`,
  `InformationTheory.toReal_klDiv_eq_toReal_klDiv_gibbsMeasure_sub_logPartition`,
  `InformationTheory.klDiv_gibbsMeasure_eq_ofReal_neg_logPartition`,
  `InformationTheory.logPartition_nonpos_of_integral_gibbsMeasure_eq_zero`,
  `InformationTheory.klDiv_eq_klDiv_gibbsMeasure_sub_logPartition`,
  `InformationTheory.klDiv_eq_klDiv_gibbsMeasure_add`,
  `InformationTheory.isMacrocanonicalDist_gibbsMeasure`,
  `InformationTheory.eq_gibbsMeasure_of_isMacrocanonicalDist`,
  `InformationTheory.isMacrocanonicalDist_iff_eq_gibbsMeasure`: macrocanonical Gibbs-measure
  Pythagorean identity, optimality, and uniqueness.
- `InformationTheory.exists_macrocanonicalDist_gibbsMeasure_bool`,
  `InformationTheory.exists_microcanonicalDist_condRestrict_finThree`: non-degenerate concrete
  witnesses for both ensembles.

## Source correspondence

- Section (`\label{maxent:sec}`): overview of macrocanonical and microcanonical ensembles.
- Definition (`\label{maxent:def:macro}`): `InformationTheory.IsMacrocanonicalDist`.
- Definition (`\label{maxent:def:micro}`): `InformationTheory.IsMicrocanonicalDist`.
- Proposition (`\label{maxent:prop:norm-bridge}`):
  `InformationTheory.ae_eq_zero_iff_integral_norm_eq_zero`,
  `InformationTheory.isMicrocanonicalDist_iff_isMacrocanonicalDist_norm`.
- Theorem (`\label{maxent:thm:micro-pythagoras}`):
  `InformationTheory.isProbabilityMeasure_condRestrict`, `InformationTheory.klDiv_condRestrict`,
  `InformationTheory.klDiv_eq_klDiv_condRestrict_add`.
- Theorem (`\label{maxent:thm:micro-unique}`):
  `InformationTheory.isMicrocanonicalDist_condRestrict`,
  `InformationTheory.eq_condRestrict_of_isMicrocanonicalDist`,
  `InformationTheory.isMicrocanonicalDist_iff_eq_condRestrict`.
- Theorem (`\label{maxent:thm:macro-gap}`):
  `InformationTheory.coe_klDiv_eq_klDiv_gibbsMeasure_sub_logPartition`,
  `InformationTheory.toReal_klDiv_eq_toReal_klDiv_gibbsMeasure_sub_logPartition`,
  `InformationTheory.logPartition_nonpos_of_integral_gibbsMeasure_eq_zero`,
  `InformationTheory.klDiv_gibbsMeasure_eq_ofReal_neg_logPartition`,
  `InformationTheory.klDiv_eq_klDiv_gibbsMeasure_sub_logPartition`.
- Theorem (`\label{maxent:thm:macro-unique}`):
  `InformationTheory.klDiv_eq_klDiv_gibbsMeasure_add`,
  `InformationTheory.klDiv_gibbsMeasure_le_of_integral_eq_zero`,
  `InformationTheory.klDiv_gibbsMeasure_eq_iff_of_integral_eq_zero`,
  `InformationTheory.isMacrocanonicalDist_gibbsMeasure`,
  `InformationTheory.eq_gibbsMeasure_of_isMacrocanonicalDist`,
  `InformationTheory.isMacrocanonicalDist_iff_eq_gibbsMeasure`.
- Example (`\label{maxent:ex:witnesses}`):
  `InformationTheory.exists_macrocanonicalDist_gibbsMeasure_bool`,
  `InformationTheory.exists_microcanonicalDist_condRestrict_finThree`.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace InformationTheory

/-! ### Definitions and unfolding API -/

section Definitions

variable {X F : Type*} [MeasurableSpace X]

/-- A measure $\pi$ is a **macrocanonical distribution** for reference measure $\mu$ and observable
$G : X \to F$ if $\pi$ is a probability measure with $\pi$-integrable $G$ and zero mean
$\int G\,d\pi = 0$ that minimizes $D_{\mathrm{KL}}(\cdot \Vert \mu)$ among all such probability
measures. -/
def IsMacrocanonicalDist [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Measure X) (G : X → F)
    (π : Measure X) : Prop :=
  IsProbabilityMeasure π ∧ Integrable G π ∧ (∫ x, G x ∂π = 0) ∧
    ∀ σ : Measure X, IsProbabilityMeasure σ → Integrable G σ → (∫ x, G x ∂σ = 0) →
      klDiv π μ ≤ klDiv σ μ

/-- Defining characterization of `InformationTheory.IsMacrocanonicalDist`. -/
theorem isMacrocanonicalDist_def [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Measure X)
    (G : X → F) (π : Measure X) :
    IsMacrocanonicalDist μ G π ↔
      IsProbabilityMeasure π ∧ Integrable G π ∧ (∫ x, G x ∂π = 0) ∧
        ∀ σ : Measure X, IsProbabilityMeasure σ → Integrable G σ → (∫ x, G x ∂σ = 0) →
          klDiv π μ ≤ klDiv σ μ :=
  Iff.rfl

/-- Simp characterization unfolding `InformationTheory.IsMacrocanonicalDist`. -/
@[simp, grind =]
theorem isMacrocanonicalDist_iff [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X}
    {G : X → F} {π : Measure X} :
    IsMacrocanonicalDist μ G π ↔
      IsProbabilityMeasure π ∧ Integrable G π ∧ (∫ x, G x ∂π = 0) ∧
        ∀ σ : Measure X, IsProbabilityMeasure σ → Integrable G σ → (∫ x, G x ∂σ = 0) →
          klDiv π μ ≤ klDiv σ μ :=
  Iff.rfl

/-- Every macrocanonical distribution is a probability measure. -/
theorem IsMacrocanonicalDist.isProbabilityMeasure [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure X} {G : X → F} {π : Measure X} (h : IsMacrocanonicalDist μ G π) :
    IsProbabilityMeasure π :=
  h.1

/-- The constraint observable $G$ is integrable against any macrocanonical distribution $\pi$. -/
theorem IsMacrocanonicalDist.integrable [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure X} {G : X → F} {π : Measure X} (h : IsMacrocanonicalDist μ G π) :
    Integrable G π :=
  h.2.1

/-- A macrocanonical distribution satisfies the zero-expectation constraint $\int G\,d\pi = 0$. -/
theorem IsMacrocanonicalDist.integral_eq_zero [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure X} {G : X → F} {π : Measure X} (h : IsMacrocanonicalDist μ G π) :
    ∫ x, G x ∂π = 0 :=
  h.2.2.1

/-- A macrocanonical distribution achieves minimal relative entropy
$D_{\mathrm{KL}}(\cdot \Vert \mu)$ among all zero-mean probability measures with integrable $G$. -/
theorem IsMacrocanonicalDist.klDiv_le [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure X} {G : X → F} {π σ : Measure X} (h : IsMacrocanonicalDist μ G π)
    (hσ : IsProbabilityMeasure σ) (hGσ : Integrable G σ) (hzero : ∫ x, G x ∂σ = 0) :
    klDiv π μ ≤ klDiv σ μ :=
  h.2.2.2 σ hσ hGσ hzero

/-- A measure $\pi$ is a **microcanonical distribution** for reference measure $\mu$ and observable
$G : X \to F$ if $\pi$ is a probability measure satisfying $G = 0$ $\pi$-almost everywhere that
minimizes $D_{\mathrm{KL}}(\cdot \Vert \mu)$ among all such probability measures. -/
def IsMicrocanonicalDist [Zero F] (μ : Measure X) (G : X → F) (π : Measure X) : Prop :=
  IsProbabilityMeasure π ∧ (∀ᵐ x ∂π, G x = 0) ∧
    ∀ σ : Measure X, IsProbabilityMeasure σ → (∀ᵐ x ∂σ, G x = 0) →
      klDiv π μ ≤ klDiv σ μ

/-- Defining characterization of `InformationTheory.IsMicrocanonicalDist`. -/
theorem isMicrocanonicalDist_def [Zero F] (μ : Measure X) (G : X → F) (π : Measure X) :
    IsMicrocanonicalDist μ G π ↔
      IsProbabilityMeasure π ∧ (∀ᵐ x ∂π, G x = 0) ∧
        ∀ σ : Measure X, IsProbabilityMeasure σ → (∀ᵐ x ∂σ, G x = 0) →
          klDiv π μ ≤ klDiv σ μ :=
  Iff.rfl

/-- Simp characterization unfolding `InformationTheory.IsMicrocanonicalDist`. -/
@[simp, grind =]
theorem isMicrocanonicalDist_iff [Zero F] {μ : Measure X} {G : X → F} {π : Measure X} :
    IsMicrocanonicalDist μ G π ↔
      IsProbabilityMeasure π ∧ (∀ᵐ x ∂π, G x = 0) ∧
        ∀ σ : Measure X, IsProbabilityMeasure σ → (∀ᵐ x ∂σ, G x = 0) →
          klDiv π μ ≤ klDiv σ μ :=
  Iff.rfl

/-- Every microcanonical distribution is a probability measure. -/
theorem IsMicrocanonicalDist.isProbabilityMeasure [Zero F] {μ : Measure X} {G : X → F}
    {π : Measure X} (h : IsMicrocanonicalDist μ G π) : IsProbabilityMeasure π :=
  h.1

/-- A microcanonical distribution satisfies $G = 0$ almost everywhere. -/
theorem IsMicrocanonicalDist.ae_eq_zero [Zero F] {μ : Measure X} {G : X → F} {π : Measure X}
    (h : IsMicrocanonicalDist μ G π) : ∀ᵐ x ∂π, G x = 0 :=
  h.2.1

/-- A microcanonical distribution achieves minimal relative entropy
$D_{\mathrm{KL}}(\cdot \Vert \mu)$ among all probability measures supported on the zero level set
of $G$. -/
theorem IsMicrocanonicalDist.klDiv_le [Zero F] {μ : Measure X} {G : X → F} {π σ : Measure X}
    (h : IsMicrocanonicalDist μ G π) (hσ : IsProbabilityMeasure σ) (hzero : ∀ᵐ x ∂σ, G x = 0) :
    klDiv π μ ≤ klDiv σ μ :=
  h.2.2 σ hσ hzero

end Definitions

/-! ### Almost-sure zero constraint and vanishing mean norm -/

section NormConstraintBridge

variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]

/-- A normed-group-valued function with integrable norm vanishes almost everywhere if and only if
the integral of its norm vanishes. -/
theorem ae_eq_zero_iff_integral_norm_eq_zero {π : Measure X} {G : X → F}
    (hG : Integrable (fun x ↦ ‖G x‖) π) :
    (∀ᵐ x ∂π, G x = 0) ↔ ∫ x, ‖G x‖ ∂π = 0 := by
  have hnonneg : 0 ≤ᵐ[π] fun x ↦ ‖G x‖ := Filter.Eventually.of_forall fun x ↦ norm_nonneg (G x)
  rw [integral_eq_zero_iff_of_nonneg_ae hnonneg hG]
  constructor <;> intro h <;> filter_upwards [h] with x hx
  · simp [hx]
  · exact norm_eq_zero.mp hx

/-- A measure is a microcanonical distribution for a normed-group observable $G$ if and only if it
is a macrocanonical distribution for the scalar norm observable $x \mapsto \Vert G(x)\Vert$. -/
theorem isMicrocanonicalDist_iff_isMacrocanonicalDist_norm {μ π : Measure X} {G : X → F} :
    IsMicrocanonicalDist μ G π ↔ IsMacrocanonicalDist μ (fun x ↦ ‖G x‖) π := by
  constructor
  · intro h
    have hnorm_ae : (fun x ↦ ‖G x‖) =ᵐ[π] 0 := by
      filter_upwards [h.ae_eq_zero] with x hx
      simp [hx]
    have hnorm_int : Integrable (fun x ↦ ‖G x‖) π :=
      (integrable_zero X ℝ π).congr hnorm_ae.symm
    have hnorm_zero : ∫ x, ‖G x‖ ∂π = 0 :=
      (ae_eq_zero_iff_integral_norm_eq_zero hnorm_int).mp h.ae_eq_zero
    refine ⟨h.isProbabilityMeasure, hnorm_int, hnorm_zero, fun σ hσ hGσ hzero ↦ ?_⟩
    exact h.klDiv_le hσ ((ae_eq_zero_iff_integral_norm_eq_zero hGσ).mpr hzero)
  · intro h
    have hae : ∀ᵐ x ∂π, G x = 0 :=
      (ae_eq_zero_iff_integral_norm_eq_zero h.integrable).mpr h.integral_eq_zero
    refine ⟨h.isProbabilityMeasure, hae, fun σ hσ hzero ↦ ?_⟩
    have hσ_ae : (fun x ↦ ‖G x‖) =ᵐ[σ] 0 := by
      filter_upwards [hzero] with x hx
      simp [hx]
    have hσ_int : Integrable (fun x ↦ ‖G x‖) σ :=
      (integrable_zero X ℝ σ).congr hσ_ae.symm
    have hσ_zero : ∫ x, ‖G x‖ ∂σ = 0 :=
      (ae_eq_zero_iff_integral_norm_eq_zero hσ_int).mp hzero
    exact h.klDiv_le hσ hσ_int hσ_zero

end NormConstraintBridge

/-! ### Microcanonical conditioning theory -/

section Microcanonical

variable {X : Type*} [MeasurableSpace X]

/-- Conditioning a probability measure $\mu$ on a set $S$ of positive measure produces a
probability measure $\mu(S)^{-1} \mu|_S$. -/
theorem isProbabilityMeasure_condRestrict {μ : Measure X} [IsProbabilityMeasure μ] {S : Set X}
    (hpos : 0 < μ S) : IsProbabilityMeasure ((μ S)⁻¹ • μ.restrict S) := by
  constructor
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top μ S)

private theorem condRestrict_eq_withDensity {μ : Measure X} {S : Set X} (hS : MeasurableSet S) :
    (μ S)⁻¹ • μ.restrict S = μ.withDensity (S.indicator fun _ ↦ (μ S)⁻¹) := by
  ext t ht
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply ht,
    withDensity_apply _ ht, lintegral_indicator hS, setLIntegral_const, Measure.restrict_apply hS,
    Set.inter_comm]

private theorem condRestrict_ae_mem {μ : Measure X} {S : Set X} (hS : MeasurableSet S) :
    ∀ᵐ x ∂((μ S)⁻¹ • μ.restrict S), x ∈ S := by
  rw [ae_iff]
  change ((μ S)⁻¹ • μ.restrict S) Sᶜ = 0
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply hS.compl, Set.compl_inter_self,
    measure_empty, mul_zero]

private theorem condRestrict_absolutelyContinuous {μ : Measure X} {S : Set X} :
    (μ S)⁻¹ • μ.restrict S ≪ μ :=
  (Measure.AbsolutelyContinuous.rfl.smul_left _).trans Measure.restrict_le_self.absolutelyContinuous

private theorem absolutelyContinuous_condRestrict_of_ae_mem {μ σ : Measure X}
    [IsProbabilityMeasure μ] {S : Set X} (hσμ : σ ≪ μ)
    (hσS : ∀ᵐ x ∂σ, x ∈ S) : σ ≪ (μ S)⁻¹ • μ.restrict S := by
  refine Measure.AbsolutelyContinuous.mk fun t ht hπt ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply ht] at hπt
  have hinv : (μ S)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top μ S)
  have hμtS : μ (t ∩ S) = 0 := (mul_eq_zero.mp hπt).resolve_left hinv
  have hσtS : σ (t ∩ S) = 0 := hσμ hμtS
  have hσSc : σ Sᶜ = 0 := ae_iff.mp hσS
  have hsub : t ⊆ (t ∩ S) ∪ Sᶜ := fun x hx ↦ by
    by_cases hxS : x ∈ S
    · exact Or.inl ⟨hx, hxS⟩
    · exact Or.inr hxS
  have hle : σ t ≤ σ (t ∩ S) + σ Sᶜ := (measure_mono hsub).trans (measure_union_le _ _)
  rw [hσtS, hσSc, add_zero] at hle
  exact nonpos_iff_eq_zero.mp hle

private theorem llr_condRestrict_ae_of_ae_mem {μ ρ : Measure X} [IsProbabilityMeasure μ]
    {S : Set X} (hS : MeasurableSet S) (hρμ : ρ ≪ μ) (hρS : ∀ᵐ x ∂ρ, x ∈ S) :
    llr ((μ S)⁻¹ • μ.restrict S) μ =ᵐ[ρ] fun _ ↦ -Real.log (μ S).toReal := by
  have hmeas : Measurable (S.indicator fun _ : X ↦ (μ S)⁻¹) :=
    measurable_const.indicator hS
  have hrn : (((μ S)⁻¹ • μ.restrict S).rnDeriv μ) =ᵐ[μ] S.indicator fun _ ↦ (μ S)⁻¹ := by
    rw [condRestrict_eq_withDensity hS]
    exact Measure.rnDeriv_withDensity μ hmeas
  filter_upwards [hρμ.ae_le hrn, hρS] with x hx hxS
  simp only [llr_def, hx, Set.indicator_of_mem hxS, ENNReal.toReal_inv, Real.log_inv]

/-- The relative entropy of the conditioned probability measure $\mu(S)^{-1} \mu|_S$ with respect
to $\mu$ equals $-\log \mu(S)$. -/
theorem klDiv_condRestrict {μ : Measure X} [IsProbabilityMeasure μ] {S : Set X}
    (hS : MeasurableSet S) (hpos : 0 < μ S) :
    klDiv ((μ S)⁻¹ • μ.restrict S) μ = ENNReal.ofReal (-Real.log (μ S).toReal) := by
  let π : Measure X := (μ S)⁻¹ • μ.restrict S
  have hprob : IsProbabilityMeasure π := isProbabilityMeasure_condRestrict hpos
  have hπμ : π ≪ μ := condRestrict_absolutelyContinuous
  have hllr : llr π μ =ᵐ[π] fun _ ↦ -Real.log (μ S).toReal :=
    llr_condRestrict_ae_of_ae_mem hS hπμ (condRestrict_ae_mem hS)
  have hint : Integrable (llr π μ) π := (integrable_const _).congr hllr.symm
  rw [klDiv_of_ac_of_integrable hπμ hint, integral_congr_ae hllr, integral_const, probReal_univ,
    probReal_univ, one_smul, add_sub_cancel_right]

/-- **Microcanonical Pythagorean identity**: for any probability measure $\sigma$ concentrated on a
measurable set $S$ with $\mu(S) > 0$,
$D_{\mathrm{KL}}(\sigma \Vert \mu) =
  D_{\mathrm{KL}}(\sigma \Vert \mu(S)^{-1} \mu|_S) + (-\log \mu(S))$. -/
theorem klDiv_eq_klDiv_condRestrict_add {μ σ : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure σ] {S : Set X} (hS : MeasurableSet S) (hpos : 0 < μ S)
    (hσS : ∀ᵐ x ∂σ, x ∈ S) :
    klDiv σ μ =
      klDiv σ ((μ S)⁻¹ • μ.restrict S) + ENNReal.ofReal (-Real.log (μ S).toReal) := by
  let π : Measure X := (μ S)⁻¹ • μ.restrict S
  have hprob : IsProbabilityMeasure π := isProbabilityMeasure_condRestrict hpos
  have hπμ : π ≪ μ := condRestrict_absolutelyContinuous
  by_cases hσμ : σ ≪ μ
  · have hσπ : σ ≪ π := absolutelyContinuous_condRestrict_of_ae_mem hσμ hσS
    have hllr_σ : llr π μ =ᵐ[σ] fun _ ↦ -Real.log (μ S).toReal :=
      llr_condRestrict_ae_of_ae_mem hS hσμ hσS
    have hllr_π : llr π μ =ᵐ[π] fun _ ↦ -Real.log (μ S).toReal :=
      llr_condRestrict_ae_of_ae_mem hS hπμ (condRestrict_ae_mem hS)
    have hint_σ : Integrable (llr π μ) σ := (integrable_const _).congr hllr_σ.symm
    have hint_π : Integrable (llr π μ) π := (integrable_const _).congr hllr_π.symm
    have heq : ∫ x, llr π μ x ∂σ = ∫ x, llr π μ x ∂π := by
      rw [integral_congr_ae hllr_σ, integral_congr_ae hllr_π, integral_const, integral_const,
        probReal_univ, probReal_univ]
    rw [TauCeti.klDiv_eq_klDiv_add_klDiv hσπ hπμ hint_σ hint_π heq,
      klDiv_condRestrict hS hpos]
  · have hnotπ : ¬ σ ≪ π := fun h ↦ hσμ (h.trans hπμ)
    rw [klDiv_of_not_ac hσμ, klDiv_of_not_ac hnotπ, top_add]

/-- Conditioning a reference probability measure $\mu$ on the zero level set $S = G^{-1}(\{0\})$
of positive $\mu$-measure produces a microcanonical distribution for $G$. -/
theorem isMicrocanonicalDist_condRestrict {F : Type*} [Zero F] {μ : Measure X}
    [IsProbabilityMeasure μ] {G : X → F} (hS : MeasurableSet (G ⁻¹' {0}))
    (hpos : 0 < μ (G ⁻¹' {0})) :
    IsMicrocanonicalDist μ G ((μ (G ⁻¹' {0}))⁻¹ • μ.restrict (G ⁻¹' {0})) := by
  let S : Set X := G ⁻¹' {0}
  refine ⟨isProbabilityMeasure_condRestrict hpos, condRestrict_ae_mem hS, fun σ hσ hzero ↦ ?_⟩
  have hprob_σ : IsProbabilityMeasure σ := hσ
  rw [klDiv_eq_klDiv_condRestrict_add hS hpos hzero, klDiv_condRestrict hS hpos]
  exact le_add_self

/-- **Uniqueness of the microcanonical distribution**: when $S = G^{-1}(\{0\})$ is measurable with
$\mu(S) > 0$, any microcanonical distribution $\sigma$ for $(\mu, G)$ equals
$\mu(S)^{-1} \mu|_S$. -/
theorem eq_condRestrict_of_isMicrocanonicalDist {F : Type*} [Zero F] {μ σ : Measure X}
    [IsProbabilityMeasure μ] {G : X → F} (hS : MeasurableSet (G ⁻¹' {0}))
    (hpos : 0 < μ (G ⁻¹' {0})) (hσ : IsMicrocanonicalDist μ G σ) :
    σ = (μ (G ⁻¹' {0}))⁻¹ • μ.restrict (G ⁻¹' {0}) := by
  let S : Set X := G ⁻¹' {0}
  let π : Measure X := (μ S)⁻¹ • μ.restrict S
  have hprob_σ : IsProbabilityMeasure σ := hσ.isProbabilityMeasure
  have hprob_π : IsProbabilityMeasure π := isProbabilityMeasure_condRestrict hpos
  have hle : klDiv σ μ ≤ klDiv π μ :=
    hσ.klDiv_le hprob_π (condRestrict_ae_mem hS)
  rw [klDiv_eq_klDiv_condRestrict_add hS hpos hσ.ae_eq_zero,
    klDiv_condRestrict hS hpos] at hle
  have hzero_kl : klDiv σ π = 0 := by
    have hle' : klDiv σ π + ENNReal.ofReal (-Real.log (μ S).toReal) ≤
        0 + ENNReal.ofReal (-Real.log (μ S).toReal) := by
      simpa using hle
    exact nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hle')
  exact (klDiv_eq_zero_iff (μ := σ) (ν := π)).mp hzero_kl

/-- **Characterization of the microcanonical distribution**: when $S = G^{-1}(\{0\})$ is measurable
with $\mu(S) > 0$, a measure $\sigma$ is a microcanonical distribution for $(\mu, G)$ if and only
if $\sigma = \mu(S)^{-1} \mu|_S$. -/
theorem isMicrocanonicalDist_iff_eq_condRestrict {F : Type*} [Zero F] {μ σ : Measure X}
    [IsProbabilityMeasure μ] {G : X → F} (hS : MeasurableSet (G ⁻¹' {0}))
    (hpos : 0 < μ (G ⁻¹' {0})) :
    IsMicrocanonicalDist μ G σ ↔ σ = (μ (G ⁻¹' {0}))⁻¹ • μ.restrict (G ⁻¹' {0}) :=
  ⟨eq_condRestrict_of_isMicrocanonicalDist hS hpos,
    fun h ↦ h ▸ isMicrocanonicalDist_condRestrict hS hpos⟩

end Microcanonical

/-! ### Macrocanonical Gibbs ensemble theory -/

section Macrocanonical

variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F]

omit [CompleteSpace F] in
private theorem integrable_exp_one_inner {μ : Measure X} {G : X → F} {θ : F}
    (hZ : Integrable (fun x ↦ Real.exp (-⟪θ, G x⟫_ℝ)) μ) :
    Integrable (fun x ↦ Real.exp (-(1 * ⟪θ, G x⟫_ℝ))) μ := by
  simpa using hZ

private theorem integral_inner_eq_zero {σ : Measure X} {G : X → F} {θ : F}
    (hG : Integrable G σ) (hzero : ∫ x, G x ∂σ = 0) :
    ∫ x, ⟪θ, G x⟫_ℝ ∂σ = 0 := by
  rw [integral_inner hG θ, hzero, inner_zero_right]

/-- **Macrocanonical relative-entropy identity** (`EReal` form): for a reference probability measure
$\mu$, a Lagrange multiplier $\theta \in F$ with $\exp(-\langle\theta, G\rangle) \in L^1(\mu)$, and
any probability measure $\sigma$ with $\sigma$-integrable $G$ and $\int G\,d\sigma = 0$,
$D_{\mathrm{KL}}(\sigma \Vert \mu) =
  D_{\mathrm{KL}}(\sigma \Vert \mu_{\mu, 1, \langle\theta, G\rangle}) -
    \log Z_\mu(1, \langle\theta, G\rangle)$ in `EReal`. -/
theorem coe_klDiv_eq_klDiv_gibbsMeasure_sub_logPartition {μ σ : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure σ] {G : X → F} {θ : F}
    (hZ : Integrable (fun x ↦ Real.exp (-⟪θ, G x⟫_ℝ)) μ) (hG : Integrable G σ)
    (hzero : ∫ x, G x ∂σ = 0) :
    (klDiv σ μ : EReal) =
      (klDiv σ (MeasureTheory.gibbsMeasure μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ)) : EReal) +
        ((-MeasureTheory.logPartition μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ) : ℝ) : EReal) := by
  let H : X → ℝ := fun x ↦ ⟪θ, G x⟫_ℝ
  have hZ1 : Integrable (fun x ↦ Real.exp (-(1 * H x))) μ := integrable_exp_one_inner hZ
  have hH : Integrable H σ := hG.const_inner θ
  have hH0 : ∫ x, H x ∂σ = 0 := integral_inner_eq_zero hG hzero
  have h₁ := MeasureTheory.variationalFreeEnergy_eq_potentialEnergy_add_klDiv
    (ν := μ) (β := 1) (H := H) (μ := σ)
  have h₂ := MeasureTheory.variationalFreeEnergy_eq_helmholtzFreeEnergy_add_klDiv
    (ν := μ) (μ := σ) (β := 1) (H := H) zero_lt_one hZ1 hH
  rw [TauCeti.potentialEnergy_of_integrable hH, hH0, EReal.coe_zero, zero_add, inv_one,
    EReal.coe_one, one_mul] at h₁
  rw [MeasureTheory.helmholtzFreeEnergy_def, div_one, inv_one, EReal.coe_one, one_mul,
    add_comm] at h₂
  exact h₁.symm.trans h₂

/-- **Macrocanonical relative-entropy identity** (`ℝ` form): under the hypotheses of
`InformationTheory.coe_klDiv_eq_klDiv_gibbsMeasure_sub_logPartition` with finite
$D_{\mathrm{KL}}(\sigma \Vert \mu)$,
$D_{\mathrm{KL}}(\sigma \Vert \mu) =
  D_{\mathrm{KL}}(\sigma \Vert \mu_{\mu, 1, \langle\theta, G\rangle}) -
    \log Z_\mu(1, \langle\theta, G\rangle)$. -/
theorem toReal_klDiv_eq_toReal_klDiv_gibbsMeasure_sub_logPartition {μ σ : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure σ] {G : X → F} {θ : F}
    (hZ : Integrable (fun x ↦ Real.exp (-⟪θ, G x⟫_ℝ)) μ) (hG : Integrable G σ)
    (hzero : ∫ x, G x ∂σ = 0) (hkl : klDiv σ μ ≠ ∞) :
    (klDiv σ μ).toReal =
      (klDiv σ (MeasureTheory.gibbsMeasure μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ))).toReal -
        MeasureTheory.logPartition μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ) := by
  let H : X → ℝ := fun x ↦ ⟪θ, G x⟫_ℝ
  have hZ1 : Integrable (fun x ↦ Real.exp (-(1 * H x))) μ := integrable_exp_one_inner hZ
  have hH : Integrable H σ := hG.const_inner θ
  have hH0 : ∫ x, H x ∂σ = 0 := integral_inner_eq_zero hG hzero
  have hgap := MeasureTheory.integral_add_inv_mul_toReal_klDiv_sub_helmholtzFreeEnergy
    (ν := μ) (μ := σ) (β := 1) (H := H) zero_lt_one hZ1 hH hkl
  rw [hH0, zero_add, inv_one, one_mul, one_mul, MeasureTheory.helmholtzFreeEnergy_def,
    div_one] at hgap
  linarith

/-- When the Gibbs measure $\pi = \mu_{\mu, 1, \langle\theta, G\rangle}$ satisfies the zero-mean
constraint $\int G\,d\pi = 0$, the logarithmic partition function is nonpositive. -/
theorem logPartition_nonpos_of_integral_gibbsMeasure_eq_zero {μ : Measure X}
    [IsProbabilityMeasure μ] {G : X → F} {θ : F}
    (hZ : Integrable (fun x ↦ Real.exp (-⟪θ, G x⟫_ℝ)) μ)
    (hG : Integrable G (MeasureTheory.gibbsMeasure μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ)))
    (hzero : ∫ x, G x ∂MeasureTheory.gibbsMeasure μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ) = 0) :
    MeasureTheory.logPartition μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ) ≤ 0 := by
  let π : Measure X := MeasureTheory.gibbsMeasure μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ)
  have hprob : IsProbabilityMeasure π :=
    MeasureTheory.isProbabilityMeasure_gibbsMeasure (integrable_exp_one_inner hZ)
  have hcoe := coe_klDiv_eq_klDiv_gibbsMeasure_sub_logPartition (μ := μ) (σ := π) hZ hG hzero
  rw [klDiv_self, EReal.coe_ennreal_zero, zero_add] at hcoe
  have hnonneg : (0 : EReal) ≤
      ((-MeasureTheory.logPartition μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ) : ℝ) : EReal) := by
    rw [← hcoe]
    exact EReal.coe_ennreal_nonneg _
  have hneg : 0 ≤ -MeasureTheory.logPartition μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ) :=
    EReal.coe_nonneg.mp hnonneg
  linarith

/-- When the Gibbs measure $\pi = \mu_{\mu, 1, \langle\theta, G\rangle}$ satisfies the zero-mean
constraint $\int G\,d\pi = 0$, its relative entropy with respect to $\mu$ equals
$-\log Z_\mu(1, \langle\theta, G\rangle)$. -/
theorem klDiv_gibbsMeasure_eq_ofReal_neg_logPartition {μ : Measure X} [IsProbabilityMeasure μ]
    {G : X → F} {θ : F} (hZ : Integrable (fun x ↦ Real.exp (-⟪θ, G x⟫_ℝ)) μ)
    (hG : Integrable G (MeasureTheory.gibbsMeasure μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ)))
    (hzero : ∫ x, G x ∂MeasureTheory.gibbsMeasure μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ) = 0) :
    klDiv (MeasureTheory.gibbsMeasure μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ)) μ =
      ENNReal.ofReal (-MeasureTheory.logPartition μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ)) := by
  let π : Measure X := MeasureTheory.gibbsMeasure μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ)
  have hprob : IsProbabilityMeasure π :=
    MeasureTheory.isProbabilityMeasure_gibbsMeasure (integrable_exp_one_inner hZ)
  have hcoe := coe_klDiv_eq_klDiv_gibbsMeasure_sub_logPartition (μ := μ) (σ := π) hZ hG hzero
  rw [klDiv_self, EReal.coe_ennreal_zero, zero_add] at hcoe
  have hlog : MeasureTheory.logPartition μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ) ≤ 0 :=
    logPartition_nonpos_of_integral_gibbsMeasure_eq_zero hZ hG hzero
  have hnonneg : 0 ≤ -MeasureTheory.logPartition μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ) := by linarith
  have hne : klDiv π μ ≠ ∞ := by
    intro htop
    rw [htop, EReal.coe_ennreal_top] at hcoe
    exact EReal.top_ne_coe _ hcoe
  rw [← ENNReal.ofReal_toReal hne]
  congr 1
  rw [← EReal.coe_ennreal_toReal hne] at hcoe
  exact EReal.coe_eq_coe_iff.mp hcoe

/-- **Macrocanonical relative-entropy identity** (`ℝ≥0∞` form): when
$\log Z_\mu(1, \langle\theta, G\rangle) \le 0$ and $\sigma$ is a probability measure with
$\sigma$-integrable $G$ and $\int G\,d\sigma = 0$,
$D_{\mathrm{KL}}(\sigma \Vert \mu) =
  D_{\mathrm{KL}}(\sigma \Vert \mu_{\mu, 1, \langle\theta, G\rangle}) +
    \mathrm{ofReal}(-\log Z_\mu(1, \langle\theta, G\rangle))$. -/
theorem klDiv_eq_klDiv_gibbsMeasure_sub_logPartition {μ σ : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure σ] {G : X → F} {θ : F}
    (hZ : Integrable (fun x ↦ Real.exp (-⟪θ, G x⟫_ℝ)) μ) (hG : Integrable G σ)
    (hzero : ∫ x, G x ∂σ = 0)
    (hlog : MeasureTheory.logPartition μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ) ≤ 0) :
    klDiv σ μ =
      klDiv σ (MeasureTheory.gibbsMeasure μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ)) +
        ENNReal.ofReal (-MeasureTheory.logPartition μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ)) := by
  let H : X → ℝ := fun x ↦ ⟪θ, G x⟫_ℝ
  let π : Measure X := MeasureTheory.gibbsMeasure μ 1 H
  have hZ1 : Integrable (fun x ↦ Real.exp (-(1 * H x))) μ := integrable_exp_one_inner hZ
  have hH : Integrable H σ := hG.const_inner θ
  by_cases hkl : klDiv σ μ = ∞
  · have hklπ : klDiv σ π = ∞ := by
      by_contra hne
      exact ((MeasureTheory.klDiv_gibbsMeasure_ne_top_iff hZ1 hH).mp hne) hkl
    rw [hkl, hklπ, top_add]
  · have hklπ : klDiv σ π ≠ ∞ := MeasureTheory.klDiv_gibbsMeasure_ne_top hZ1 hH hkl
    have hreal := toReal_klDiv_eq_toReal_klDiv_gibbsMeasure_sub_logPartition hZ hG hzero hkl
    have hnonneg : 0 ≤ -MeasureTheory.logPartition μ 1 H := by linarith
    rw [← ENNReal.ofReal_toReal hkl, ← ENNReal.ofReal_toReal hklπ,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg hnonneg, hreal, sub_eq_add_neg]

/-- **Macrocanonical Pythagorean identity**: when the Gibbs measure
$\pi = \mu_{\mu, 1, \langle\theta, G\rangle}$ satisfies $\int G\,d\pi = 0$, every probability
measure $\sigma$ with $\sigma$-integrable $G$ and $\int G\,d\sigma = 0$ satisfies
$D_{\mathrm{KL}}(\sigma \Vert \mu) =
  D_{\mathrm{KL}}(\sigma \Vert \pi) + D_{\mathrm{KL}}(\pi \Vert \mu)$. -/
theorem klDiv_eq_klDiv_gibbsMeasure_add {μ σ : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure σ] {G : X → F} {θ : F}
    (hZ : Integrable (fun x ↦ Real.exp (-⟪θ, G x⟫_ℝ)) μ)
    (hGπ : Integrable G (MeasureTheory.gibbsMeasure μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ)))
    (hzeroπ : ∫ x, G x ∂MeasureTheory.gibbsMeasure μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ) = 0)
    (hGσ : Integrable G σ) (hzeroσ : ∫ x, G x ∂σ = 0) :
    klDiv σ μ =
      klDiv σ (MeasureTheory.gibbsMeasure μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ)) +
        klDiv (MeasureTheory.gibbsMeasure μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ)) μ := by
  rw [klDiv_gibbsMeasure_eq_ofReal_neg_logPartition hZ hGπ hzeroπ]
  exact klDiv_eq_klDiv_gibbsMeasure_sub_logPartition hZ hGσ hzeroσ
    (logPartition_nonpos_of_integral_gibbsMeasure_eq_zero hZ hGπ hzeroπ)

/-- **Macrocanonical relative-entropy lower bound**: when the Gibbs measure
$\pi = \mu_{\mu, 1, \langle\theta, G\rangle}$ satisfies $\int G\,d\pi = 0$, it achieves relative
entropy at most $D_{\mathrm{KL}}(\sigma \Vert \mu)$ for every zero-mean probability measure
$\sigma$. -/
theorem klDiv_gibbsMeasure_le_of_integral_eq_zero {μ σ : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure σ] {G : X → F} {θ : F}
    (hZ : Integrable (fun x ↦ Real.exp (-⟪θ, G x⟫_ℝ)) μ)
    (hGπ : Integrable G (MeasureTheory.gibbsMeasure μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ)))
    (hzeroπ : ∫ x, G x ∂MeasureTheory.gibbsMeasure μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ) = 0)
    (hGσ : Integrable G σ) (hzeroσ : ∫ x, G x ∂σ = 0) :
    klDiv (MeasureTheory.gibbsMeasure μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ)) μ ≤ klDiv σ μ := by
  rw [klDiv_eq_klDiv_gibbsMeasure_add hZ hGπ hzeroπ hGσ hzeroσ]
  exact le_add_self

/-- **Macrocanonical equality characterization**: under the hypotheses of
`InformationTheory.klDiv_gibbsMeasure_le_of_integral_eq_zero`, equality
$D_{\mathrm{KL}}(\sigma \Vert \mu) = D_{\mathrm{KL}}(\pi \Vert \mu)$ holds if and only if
$\sigma = \pi$. -/
theorem klDiv_gibbsMeasure_eq_iff_of_integral_eq_zero {μ σ : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure σ] {G : X → F} {θ : F}
    (hZ : Integrable (fun x ↦ Real.exp (-⟪θ, G x⟫_ℝ)) μ)
    (hGπ : Integrable G (MeasureTheory.gibbsMeasure μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ)))
    (hzeroπ : ∫ x, G x ∂MeasureTheory.gibbsMeasure μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ) = 0)
    (hGσ : Integrable G σ) (hzeroσ : ∫ x, G x ∂σ = 0) :
    klDiv σ μ = klDiv (MeasureTheory.gibbsMeasure μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ)) μ ↔
      σ = MeasureTheory.gibbsMeasure μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ) := by
  let π : Measure X := MeasureTheory.gibbsMeasure μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ)
  have hprob : IsProbabilityMeasure π :=
    MeasureTheory.isProbabilityMeasure_gibbsMeasure (integrable_exp_one_inner hZ)
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [klDiv_eq_klDiv_gibbsMeasure_add hZ hGπ hzeroπ hGσ hzeroσ] at heq
  have hne : klDiv π μ ≠ ∞ := by
    rw [klDiv_gibbsMeasure_eq_ofReal_neg_logPartition hZ hGπ hzeroπ]
    exact ENNReal.ofReal_ne_top
  have hzero_kl : klDiv σ π = 0 := by
    have h' : klDiv π μ + klDiv σ π = klDiv π μ + 0 := by simpa [add_comm] using heq
    exact (ENNReal.add_right_inj hne).mp h'
  exact (klDiv_eq_zero_iff (μ := σ) (ν := π)).mp hzero_kl

/-- **Optimality of the macrocanonical Gibbs ensemble**: if the Gibbs measure
$\pi = \mu_{\mu, 1, \langle\theta, G\rangle}$ has $\pi$-integrable $G$ and satisfies
$\int G\,d\pi = 0$, then $\pi$ is a macrocanonical distribution for $(\mu, G)$. -/
theorem isMacrocanonicalDist_gibbsMeasure {μ : Measure X} [IsProbabilityMeasure μ] {G : X → F}
    {θ : F} (hZ : Integrable (fun x ↦ Real.exp (-⟪θ, G x⟫_ℝ)) μ)
    (hGπ : Integrable G (MeasureTheory.gibbsMeasure μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ)))
    (hzeroπ : ∫ x, G x ∂MeasureTheory.gibbsMeasure μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ) = 0) :
    IsMacrocanonicalDist μ G (MeasureTheory.gibbsMeasure μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ)) := by
  refine ⟨MeasureTheory.isProbabilityMeasure_gibbsMeasure (integrable_exp_one_inner hZ),
    hGπ, hzeroπ, fun σ hσ hGσ hzeroσ ↦ ?_⟩
  have hprob_σ : IsProbabilityMeasure σ := hσ
  exact klDiv_gibbsMeasure_le_of_integral_eq_zero hZ hGπ hzeroπ hGσ hzeroσ

/-- **Uniqueness of the macrocanonical distribution**: if the Gibbs measure
$\pi = \mu_{\mu, 1, \langle\theta, G\rangle}$ has $\pi$-integrable $G$ and $\int G\,d\pi = 0$,
then every macrocanonical distribution $\sigma$ for $(\mu, G)$ equals $\pi$. -/
theorem eq_gibbsMeasure_of_isMacrocanonicalDist {μ σ : Measure X} [IsProbabilityMeasure μ]
    {G : X → F} {θ : F} (hZ : Integrable (fun x ↦ Real.exp (-⟪θ, G x⟫_ℝ)) μ)
    (hGπ : Integrable G (MeasureTheory.gibbsMeasure μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ)))
    (hzeroπ : ∫ x, G x ∂MeasureTheory.gibbsMeasure μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ) = 0)
    (hσ : IsMacrocanonicalDist μ G σ) :
    σ = MeasureTheory.gibbsMeasure μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ) := by
  let π : Measure X := MeasureTheory.gibbsMeasure μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ)
  have hprob_σ : IsProbabilityMeasure σ := hσ.isProbabilityMeasure
  have hprob_π : IsProbabilityMeasure π :=
    MeasureTheory.isProbabilityMeasure_gibbsMeasure (integrable_exp_one_inner hZ)
  have hle₁ : klDiv σ μ ≤ klDiv π μ := hσ.klDiv_le hprob_π hGπ hzeroπ
  have hle₂ : klDiv π μ ≤ klDiv σ μ :=
    klDiv_gibbsMeasure_le_of_integral_eq_zero hZ hGπ hzeroπ hσ.integrable hσ.integral_eq_zero
  exact (klDiv_gibbsMeasure_eq_iff_of_integral_eq_zero hZ hGπ hzeroπ hσ.integrable
    hσ.integral_eq_zero).mp (le_antisymm hle₁ hle₂)

/-- **Characterization of the macrocanonical distribution**: when the Gibbs measure
$\pi = \mu_{\mu, 1, \langle\theta, G\rangle}$ has $\pi$-integrable $G$ and $\int G\,d\pi = 0$,
a measure $\sigma$ is a macrocanonical distribution for $(\mu, G)$ if and only if $\sigma = \pi$. -/
theorem isMacrocanonicalDist_iff_eq_gibbsMeasure {μ σ : Measure X} [IsProbabilityMeasure μ]
    {G : X → F} {θ : F} (hZ : Integrable (fun x ↦ Real.exp (-⟪θ, G x⟫_ℝ)) μ)
    (hGπ : Integrable G (MeasureTheory.gibbsMeasure μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ)))
    (hzeroπ : ∫ x, G x ∂MeasureTheory.gibbsMeasure μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ) = 0) :
    IsMacrocanonicalDist μ G σ ↔
      σ = MeasureTheory.gibbsMeasure μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ) :=
  ⟨eq_gibbsMeasure_of_isMacrocanonicalDist hZ hGπ hzeroπ,
    fun h ↦ h ▸ isMacrocanonicalDist_gibbsMeasure hZ hGπ hzeroπ⟩

end Macrocanonical

/-! ### Non-degenerate concrete witnesses -/

section Witnesses

private theorem integral_bool_twoPoint (a b : ℝ≥0∞) (ha : a ≠ ∞) (hb : b ≠ ∞) (f : Bool → ℝ) :
    ∫ x, f x ∂(a • Measure.dirac true + b • Measure.dirac false) =
      a.toReal * f true + b.toReal * f false := by
  have hf_t : Integrable f (a • Measure.dirac true) := by
    have : IsFiniteMeasure (a • Measure.dirac true) := ⟨by simp [ha.lt_top]⟩
    exact Integrable.of_finite
  have hf_f : Integrable f (b • Measure.dirac false) := by
    have : IsFiniteMeasure (b • Measure.dirac false) := ⟨by simp [hb.lt_top]⟩
    exact Integrable.of_finite
  rw [integral_add_measure hf_t hf_f, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]

/-- Non-degenerate macrocanonical Gibbs witness on `Bool` with nonzero multiplier
$\theta = -\log 2 \neq 0$, asymmetric reference distribution $\mu = \frac{1}{5}\delta_{\top} +
\frac{4}{5}\delta_{\bot}$, and centered observable $G(\top) = 1$, $G(\bot) = -1$. The resulting
Gibbs measure $\pi$ is uniform on `Bool`, distinct from $\mu$, and attains relative entropy
$D_{\mathrm{KL}}(\pi \Vert \mu) = \log(5/4) > 0$. -/
theorem exists_macrocanonicalDist_gibbsMeasure_bool :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (G : Bool → ℝ) (θ : ℝ),
      θ ≠ 0 ∧
      IsMacrocanonicalDist μ G (MeasureTheory.gibbsMeasure μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ)) ∧
      MeasureTheory.gibbsMeasure μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ) ≠ μ ∧
      klDiv (MeasureTheory.gibbsMeasure μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ)) μ =
        ENNReal.ofReal (Real.log (5 / 4)) := by
  let a : ℝ≥0∞ := 5⁻¹
  let b : ℝ≥0∞ := 4 * 5⁻¹
  let μ : Measure Bool := a • Measure.dirac true + b • Measure.dirac false
  have ha : a ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num)
  have hb : b ≠ ∞ := ENNReal.mul_ne_top (by norm_num) ha
  have hprob : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, a, b, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← one_add_mul, show (1 + 4 : ℝ≥0∞) = 5 by norm_num]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  let G : Bool → ℝ := fun x ↦ if x then 1 else -1
  let θ : ℝ := -Real.log 2
  have hθ : θ ≠ 0 := neg_ne_zero.mpr (Real.log_pos one_lt_two).ne'
  have hZ : Integrable (fun x ↦ Real.exp (-⟪θ, G x⟫_ℝ)) μ := Integrable.of_finite
  let π : Measure Bool := MeasureTheory.gibbsMeasure μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ)
  have hGπ : Integrable G π := Integrable.of_finite
  have ha_real : a.toReal = (5 : ℝ)⁻¹ := by
    simp [a]
  have hb_real : b.toReal = 4 * (5 : ℝ)⁻¹ := by
    simp [b]
  have hexp_t : Real.exp (-(1 * ⟪θ, G true⟫_ℝ)) = 2 := by
    simp only [G, θ, ↓reduceIte, RCLike.inner_apply, conj_trivial, one_mul, neg_neg]
    exact Real.exp_log (by norm_num)
  have hexp_f : Real.exp (-(1 * ⟪θ, G false⟫_ℝ)) = (2 : ℝ)⁻¹ := by
    simp only [G, θ, Bool.false_eq_true, ↓reduceIte, RCLike.inner_apply, conj_trivial,
      mul_neg, neg_mul, one_mul, neg_neg]
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
  have hpart : MeasureTheory.gibbsPartition μ 1 (fun x ↦ ⟪θ, G x⟫_ℝ) = 4 / 5 := by
    rw [MeasureTheory.gibbsPartition_def, integral_bool_twoPoint a b ha hb, ha_real, hb_real,
      hexp_t, hexp_f]
    ring
  have hzeroπ : ∫ x, G x ∂π = 0 := by
    rw [MeasureTheory.integral_gibbsMeasure, integral_bool_twoPoint a b ha hb, ha_real, hb_real,
      hpart, hexp_t, hexp_f]
    simp only [G, ↓reduceIte, Bool.false_eq_true, smul_eq_mul]
    ring
  have hmacro : IsMacrocanonicalDist μ G π := isMacrocanonicalDist_gibbsMeasure hZ hGπ hzeroπ
  have hne : π ≠ μ := by
    intro heq
    have hval := congrArg (fun m : Measure Bool ↦ m {true}) heq
    rw [MeasureTheory.gibbsMeasure_singleton, hpart, hexp_t] at hval
    have hμt : μ {true} = a := by
      simp [μ, Measure.dirac_apply']
    rw [hμt] at hval
    have hne0 : a ≠ 0 := ENNReal.inv_ne_zero.mpr (by norm_num)
    have hcoef : ENNReal.ofReal (2 / (4 / 5 : ℝ)) = 1 := by
      have h1 : ENNReal.ofReal (2 / (4 / 5 : ℝ)) * a = 1 * a := by simpa using hval
      exact (ENNReal.mul_left_inj hne0 ha).mp h1
    have hnum : (2 / (4 / 5 : ℝ)) = 5 / 2 := by ring
    rw [hnum] at hcoef
    have h2 : (5 / 2 : ℝ) = 1 := by
      have h3 := congrArg ENNReal.toReal hcoef
      rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_one] at h3
      exact h3
    norm_num at h2
  have hkl : klDiv π μ = ENNReal.ofReal (Real.log (5 / 4)) := by
    rw [klDiv_gibbsMeasure_eq_ofReal_neg_logPartition hZ hGπ hzeroπ,
      MeasureTheory.logPartition_def, hpart, ← Real.log_inv]
    norm_num
  exact ⟨μ, hprob, G, θ, hθ, hmacro, hne, hkl⟩

/-- Non-degenerate microcanonical conditioning witness on `Fin 3` with non-uniform reference
measure $\mu = \frac{1}{2}\delta_0 + \frac{1}{3}\delta_1 + \frac{1}{6}\delta_2$ and observable
$G(0) = G(1) = 0$, $G(2) = 1$. Conditioning on $S = G^{-1}(\{0\}) = \{0, 1\}$ yields a
microcanonical distribution $\pi \neq \mu$ with
$D_{\mathrm{KL}}(\pi \Vert \mu) = -\log(5/6) > 0$. -/
theorem exists_microcanonicalDist_condRestrict_finThree :
    ∃ (μ : Measure (Fin 3)) (_ : IsProbabilityMeasure μ) (G : Fin 3 → ℝ),
      let S : Set (Fin 3) := G ⁻¹' {0}
      0 < μ S ∧ μ S < 1 ∧
      IsMicrocanonicalDist μ G ((μ S)⁻¹ • μ.restrict S) ∧
      (μ S)⁻¹ • μ.restrict S ≠ μ ∧
      klDiv ((μ S)⁻¹ • μ.restrict S) μ = ENNReal.ofReal (-Real.log (5 / 6)) := by
  let a : ℝ≥0∞ := 2⁻¹
  let b : ℝ≥0∞ := 3⁻¹
  let c : ℝ≥0∞ := 6⁻¹
  let μ : Measure (Fin 3) :=
    a • Measure.dirac (0 : Fin 3) + b • Measure.dirac (1 : Fin 3) + c • Measure.dirac (2 : Fin 3)
  have hsum_top : a + b + c = 1 := by
    have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have h3 : (3 : ℝ≥0∞) ≠ 0 := by norm_num
    have h6 : (6 : ℝ≥0∞) ≠ 0 := by norm_num
    have ha' : a ≠ ∞ := ENNReal.inv_ne_top.mpr h2
    have hb' : b ≠ ∞ := ENNReal.inv_ne_top.mpr h3
    have hc' : c ≠ ∞ := ENNReal.inv_ne_top.mpr h6
    have hfin : a + b + c ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ha', hb'⟩, hc'⟩
    rw [← ENNReal.ofReal_toReal hfin, ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ha', hb'⟩) hc',
      ENNReal.toReal_add ha' hb']
    simp only [a, b, c, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  have hprob : IsProbabilityMeasure μ := by
    constructor
    simpa [μ, add_apply, smul_apply, smul_eq_mul] using hsum_top
  let G : Fin 3 → ℝ := fun i ↦ if i = 2 then 1 else 0
  let S : Set (Fin 3) := G ⁻¹' {0}
  have hS : MeasurableSet S := trivial
  have h0S : (0 : Fin 3) ∈ S := by simp [S, G]
  have h1S : (1 : Fin 3) ∈ S := by simp [S, G]
  have h2S : (2 : Fin 3) ∉ S := by simp [S, G]
  have hμS : μ S = ENNReal.ofReal (5 / 6) := by
    have ha' : a ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num)
    have hb' : b ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num)
    have hval : μ S = a + b := by
      simp [μ, Measure.dirac_apply' _ hS, h0S, h1S, h2S]
    rw [hval, ← ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨ha', hb'⟩),
      ENNReal.toReal_add ha' hb']
    simp only [a, b, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  have hpos : 0 < μ S := by
    rw [hμS]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hlt1 : μ S < 1 := by
    rw [hμS, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  have hmicro : IsMicrocanonicalDist μ G ((μ S)⁻¹ • μ.restrict S) :=
    isMicrocanonicalDist_condRestrict hS hpos
  have hne : (μ S)⁻¹ • μ.restrict S ≠ μ := by
    intro heq
    have h2 := congrArg (fun m : Measure (Fin 3) ↦ m {2}) heq
    have hleft : ((μ S)⁻¹ • μ.restrict S) {2} = 0 := by
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_singleton _)]
      have hemp : ({(2 : Fin 3)} ∩ S : Set (Fin 3)) = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro hx
        rw [hx]
        exact h2S
      rw [hemp, measure_empty, mul_zero]
    have hright : μ {2} = c := by
      simp [μ, Measure.dirac_apply']
    rw [hleft, hright] at h2
    have hc0 : c ≠ 0 := ENNReal.inv_ne_zero.mpr (by norm_num)
    exact hc0 h2.symm
  have hkl : klDiv ((μ S)⁻¹ • μ.restrict S) μ = ENNReal.ofReal (-Real.log (5 / 6)) := by
    rw [klDiv_condRestrict hS hpos, hμS, ENNReal.toReal_ofReal (by norm_num)]
  exact ⟨μ, hprob, G, hpos, hlt1, hmicro, hne, hkl⟩

end Witnesses

end InformationTheory
