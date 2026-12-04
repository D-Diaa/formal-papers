module

public import PaperLib.MeasureTheory.Integral.ExtendedLogIntegral
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Browder's Abstract Szegő Infimum Theorem for Sup-Norm Algebras

Let `X` be a compact Hausdorff space equipped with its Borel `σ`-algebra, let `𝔄` be a closed
`ℂ`-subalgebra of `C(X, ℂ)`, and let `φ : 𝔄 →ₐ[ℂ] ℂ` be a character admitting a unique regular
Borel representing probability measure `μ` on `X`. For any finite regular Borel measure `ν` on `X`
with Lebesgue decomposition `dν = w dμ + dν_s` (`ν_s ⟂ₘ μ`) and any exponent `0 < p`, Browder's
abstract Szegő theorem (Browder 1969, Theorem 2.4.7; Simon 2005, Theorem 2.5.5) identifies the
extremal `Lᵖ(ν)` prediction error

$$\inf_{P \in \mathfrak{A},\, \varphi(P) = 1} \int_X |P(x)|^p\,d\nu(x)
  = \exp\!\left(\int_X \log w(x)\,d\mu(x)\right)$$

with the Szegő geometric mean `MeasureTheory.szegoGeometricMean μ w` (equal to `0` whenever
`extendedLogIntegral μ w = ⊥`), showing in particular that the singular part `ν_s` contributes
nothing to the infimum.

## Main declarations

- `ContinuousMap.IsSupNormAlgebra`, `ContinuousMap.IsRepresentingMeasure`,
  `ContinuousMap.HasUniqueRepresentingMeasure`
- `ContinuousMap.exp_apply`, `ContinuousMap.exp_mem_of_isClosed`,
  `ContinuousMap.IsRepresentingMeasure.map_exp`
- `ContinuousMap.HasUniqueRepresentingMeasure.sInf_re_ge_eq_integral`,
  `ContinuousMap.HasUniqueRepresentingMeasure.sSup_re_le_eq_integral`
- `ContinuousMap.arens_singer_inequality_add_pos`, `ContinuousMap.arens_singer_inequality`,
  `ContinuousMap.arens_singer_rpow_le_szegoGeometricMean`
- `ContinuousMap.browder_szego_infimum_of_isClosed`, `ContinuousMap.browder_szego_infimum`,
  `ContinuousMap.browder_szego_sInf`, `ContinuousMap.browder_szego_infimum_of_lebesgueDecomposition`
- `ContinuousMap.discSubalgebra`, `ContinuousMap.discOriginEval`,
  `ContinuousMap.hasUniqueRepresentingMeasure_discOriginEval`,
  `ContinuousMap.szego_infimum_discSubalgebra`,
  `ContinuousMap.exists_isSupNormAlgebra_not_hasUniqueRepresentingMeasure_and_szego_ne`
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ContinuousMap

section DefinitionsAndExponential

variable {X : Type*} [TopologicalSpace X]

/-- A `ℂ`-subalgebra `𝔄` of `C(X, ℂ)` is a *sup-norm algebra* (or *uniform algebra*) if it is
topologically closed and separates points of `X` (note `1 ∈ 𝔄` holds for every `Subalgebra`). -/
def IsSupNormAlgebra (𝔄 : Subalgebra ℂ C(X, ℂ)) : Prop :=
  IsClosed (𝔄 : Set C(X, ℂ)) ∧ 𝔄.SeparatesPoints

/-- Definitional expansion of `IsSupNormAlgebra`. -/
lemma isSupNormAlgebra_def (𝔄 : Subalgebra ℂ C(X, ℂ)) :
    IsSupNormAlgebra 𝔄 = (IsClosed (𝔄 : Set C(X, ℂ)) ∧ 𝔄.SeparatesPoints) := by rfl

@[simp, grind =]
theorem isSupNormAlgebra_iff {𝔄 : Subalgebra ℂ C(X, ℂ)} :
    IsSupNormAlgebra 𝔄 ↔ IsClosed (𝔄 : Set C(X, ℂ)) ∧ 𝔄.SeparatesPoints := by rfl

/-- Topologically closed carrier projection of `IsSupNormAlgebra`. -/
theorem IsSupNormAlgebra.isClosed {𝔄 : Subalgebra ℂ C(X, ℂ)} (h : IsSupNormAlgebra 𝔄) :
    IsClosed (𝔄 : Set C(X, ℂ)) := h.1

/-- Point-separation projection of `IsSupNormAlgebra`. -/
theorem IsSupNormAlgebra.separatesPoints {𝔄 : Subalgebra ℂ C(X, ℂ)} (h : IsSupNormAlgebra 𝔄) :
    𝔄.SeparatesPoints := h.2

/-- A Borel measure `μ` on `X` is a *representing measure* for a character `φ : 𝔄 →ₐ[ℂ] ℂ` if `μ`
is a regular probability measure satisfying `φ f = ∫ x, f x ∂μ` for every `f ∈ 𝔄`. -/
def IsRepresentingMeasure [MeasurableSpace X] {𝔄 : Subalgebra ℂ C(X, ℂ)}
    (φ : 𝔄 →ₐ[ℂ] ℂ) (μ : Measure X) : Prop :=
  IsProbabilityMeasure μ ∧ μ.Regular ∧ ∀ f : 𝔄, φ f = ∫ x, (f : C(X, ℂ)) x ∂μ

/-- Definitional expansion of `IsRepresentingMeasure`. -/
lemma isRepresentingMeasure_def [MeasurableSpace X] {𝔄 : Subalgebra ℂ C(X, ℂ)}
    (φ : 𝔄 →ₐ[ℂ] ℂ) (μ : Measure X) :
    IsRepresentingMeasure φ μ =
      (IsProbabilityMeasure μ ∧ μ.Regular ∧ ∀ f : 𝔄, φ f = ∫ x, (f : C(X, ℂ)) x ∂μ) := by rfl

theorem isRepresentingMeasure_iff [MeasurableSpace X] {𝔄 : Subalgebra ℂ C(X, ℂ)}
    {φ : 𝔄 →ₐ[ℂ] ℂ} {μ : Measure X} :
    IsRepresentingMeasure φ μ ↔
      IsProbabilityMeasure μ ∧ μ.Regular ∧ ∀ f : 𝔄, φ f = ∫ x, (f : C(X, ℂ)) x ∂μ := by rfl

/-- Probability-measure component of `IsRepresentingMeasure`. -/
theorem IsRepresentingMeasure.isProbabilityMeasure [MeasurableSpace X] {𝔄 : Subalgebra ℂ C(X, ℂ)}
    {φ : 𝔄 →ₐ[ℂ] ℂ} {μ : Measure X} (h : IsRepresentingMeasure φ μ) : IsProbabilityMeasure μ := h.1

/-- Regularity component of `IsRepresentingMeasure`. -/
theorem IsRepresentingMeasure.regular [MeasurableSpace X] {𝔄 : Subalgebra ℂ C(X, ℂ)}
    {φ : 𝔄 →ₐ[ℂ] ℂ} {μ : Measure X} (h : IsRepresentingMeasure φ μ) : μ.Regular := h.2.1

/-- Integral representation formula for `φ f` under `IsRepresentingMeasure`. -/
theorem IsRepresentingMeasure.apply_eq_integral [MeasurableSpace X] {𝔄 : Subalgebra ℂ C(X, ℂ)}
    {φ : 𝔄 →ₐ[ℂ] ℂ} {μ : Measure X} (h : IsRepresentingMeasure φ μ) (f : 𝔄) :
    φ f = ∫ x, (f : C(X, ℂ)) x ∂μ := h.2.2 f

/-- Real-part integral representation `(φ f).re = ∫ x, (f x).re ∂μ` on a compact space with
measurable open sets. -/
theorem IsRepresentingMeasure.re_apply_eq_integral [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {𝔄 : Subalgebra ℂ C(X, ℂ)} {φ : 𝔄 →ₐ[ℂ] ℂ} {μ : Measure X}
    (h : IsRepresentingMeasure φ μ) (f : 𝔄) : (φ f).re = ∫ x, ((f : C(X, ℂ)) x).re ∂μ := by
  have := h.isProbabilityMeasure; rw [h.apply_eq_integral f]
  exact (Complex.reCLM.integral_comp_comm
    ((f : C(X, ℂ)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))).symm

/-- A character `φ : 𝔄 →ₐ[ℂ] ℂ` has `μ` as its *unique representing measure* if `μ` represents
`φ` and every regular probability measure representing `φ` coincides with `μ`. -/
def HasUniqueRepresentingMeasure [MeasurableSpace X] {𝔄 : Subalgebra ℂ C(X, ℂ)}
    (φ : 𝔄 →ₐ[ℂ] ℂ) (μ : Measure X) : Prop :=
  IsRepresentingMeasure φ μ ∧ ∀ σ : Measure X, IsRepresentingMeasure φ σ → σ = μ

/-- Definitional expansion of `HasUniqueRepresentingMeasure`. -/
lemma hasUniqueRepresentingMeasure_def [MeasurableSpace X] {𝔄 : Subalgebra ℂ C(X, ℂ)}
    (φ : 𝔄 →ₐ[ℂ] ℂ) (μ : Measure X) :
    HasUniqueRepresentingMeasure φ μ =
      (IsRepresentingMeasure φ μ ∧ ∀ σ : Measure X, IsRepresentingMeasure φ σ → σ = μ) := by rfl

theorem hasUniqueRepresentingMeasure_iff [MeasurableSpace X] {𝔄 : Subalgebra ℂ C(X, ℂ)}
    {φ : 𝔄 →ₐ[ℂ] ℂ} {μ : Measure X} :
    HasUniqueRepresentingMeasure φ μ ↔
      IsRepresentingMeasure φ μ ∧ ∀ σ : Measure X, IsRepresentingMeasure φ σ → σ = μ := by rfl

/-- Representing-measure projection of `HasUniqueRepresentingMeasure`. -/
theorem HasUniqueRepresentingMeasure.isRepresentingMeasure [MeasurableSpace X]
    {𝔄 : Subalgebra ℂ C(X, ℂ)} {φ : 𝔄 →ₐ[ℂ] ℂ} {μ : Measure X}
    (h : HasUniqueRepresentingMeasure φ μ) : IsRepresentingMeasure φ μ := h.1

/-- Uniqueness projection of `HasUniqueRepresentingMeasure`. -/
theorem HasUniqueRepresentingMeasure.eq_of_isRepresentingMeasure [MeasurableSpace X]
    {𝔄 : Subalgebra ℂ C(X, ℂ)} {φ : 𝔄 →ₐ[ℂ] ℂ} {μ σ : Measure X}
    (h : HasUniqueRepresentingMeasure φ μ) (hσ : IsRepresentingMeasure φ σ) : σ = μ := h.2 σ hσ

/-- Any character admitting a representing probability measure on a compact space is contractive
with respect to the uniform norm: `‖φ f‖ ≤ ‖f‖`. -/
theorem IsRepresentingMeasure.norm_apply_le [CompactSpace X] [MeasurableSpace X]
    {𝔄 : Subalgebra ℂ C(X, ℂ)} {φ : 𝔄 →ₐ[ℂ] ℂ} {μ : Measure X}
    (hμ : IsRepresentingMeasure φ μ) (f : 𝔄) : ‖φ f‖ ≤ ‖(f : C(X, ℂ))‖ := by
  have := hμ.isProbabilityMeasure; rw [hμ.apply_eq_integral f]
  refine (norm_integral_le_integral_norm _).trans ?_
  by_cases hint : Integrable (fun x ↦ ‖(f : C(X, ℂ)) x‖) μ
  · exact (integral_mono hint (integrable_const _) fun x ↦
      norm_coe_le_norm (f : C(X, ℂ)) x).trans_eq (by simp)
  · rw [integral_undef hint]; exact norm_nonneg _

/-- Any character admitting a representing probability measure on a compact space is `1`-Lipschitz
in the uniform norm. -/
theorem IsRepresentingMeasure.lipschitzWith_one [CompactSpace X] [MeasurableSpace X]
    {𝔄 : Subalgebra ℂ C(X, ℂ)} {φ : 𝔄 →ₐ[ℂ] ℂ} {μ : Measure X}
    (hμ : IsRepresentingMeasure φ μ) : LipschitzWith 1 φ := by
  refine LipschitzWith.of_dist_le_mul fun f g ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
  exact hμ.norm_apply_le (f - g)

/-- Continuity of a character admitting a representing probability measure on a compact space. -/
theorem IsRepresentingMeasure.continuous [CompactSpace X] [MeasurableSpace X]
    {𝔄 : Subalgebra ℂ C(X, ℂ)} {φ : 𝔄 →ₐ[ℂ] ℂ} {μ : Measure X}
    (hμ : IsRepresentingMeasure φ μ) : Continuous φ :=
  hμ.lipschitzWith_one.continuous

/-- Pointwise evaluation of the Banach-algebra exponential `NormedSpace.exp` in `C(X, ℂ)` agrees
with `Complex.exp`. -/
@[simp, grind =]
theorem exp_apply [CompactSpace X] (g : C(X, ℂ)) (x : X) :
    (NormedSpace.exp g) x = Complex.exp (g x) := by
  let evalHom : C(X, ℂ) →+* ℂ := (Pi.evalRingHom (fun _ : X ↦ ℂ) x).comp coeFnRingHom
  change evalHom (NormedSpace.exp g) = Complex.exp (g x)
  rw [NormedSpace.map_exp evalHom (continuous_eval_const x) g, Complex.exp_eq_exp_ℂ]; rfl

/-- A closed `ℂ`-subalgebra `𝔄` of `C(X, ℂ)` on a compact space is closed under
`NormedSpace.exp`. -/
theorem exp_mem_of_isClosed [CompactSpace X] {𝔄 : Subalgebra ℂ C(X, ℂ)}
    (h𝔄 : IsClosed (𝔄 : Set C(X, ℂ))) {f : C(X, ℂ)} (hf : f ∈ 𝔄) : NormedSpace.exp f ∈ 𝔄 := by
  let _ : NormedAlgebra ℚ C(X, ℂ) := NormedAlgebra.restrictScalars ℚ ℂ C(X, ℂ)
  have : IsScalarTower ℚ ℂ C(X, ℂ) := inferInstance
  exact NormedSpace.exp_mem (R := ℂ) h𝔄 hf

/-- On a closed `ℂ`-subalgebra `𝔄 ⊆ C(X, ℂ)`, any character `φ` admitting a representing measure
commutes with the exponential: `φ (exp f) = Complex.exp (φ f)`. -/
theorem IsRepresentingMeasure.map_exp [CompactSpace X] [MeasurableSpace X]
    {𝔄 : Subalgebra ℂ C(X, ℂ)} (h𝔄 : IsClosed (𝔄 : Set C(X, ℂ))) {φ : 𝔄 →ₐ[ℂ] ℂ} {μ : Measure X}
    (hμ : IsRepresentingMeasure φ μ) (f : 𝔄) :
    φ ⟨NormedSpace.exp (f : C(X, ℂ)), exp_mem_of_isClosed h𝔄 f.2⟩ = Complex.exp (φ f) := by
  let _ : NormedAlgebra ℚ C(X, ℂ) := NormedAlgebra.restrictScalars ℚ ℂ C(X, ℂ)
  let _ : NormedAlgebra ℚ 𝔄 := NormedAlgebra.restrictScalars ℚ ℂ 𝔄
  have : CompleteSpace 𝔄 := h𝔄.completeSpace_coe
  have hval : (NormedSpace.exp f : 𝔄).1 = NormedSpace.exp (f : C(X, ℂ)) :=
    NormedSpace.map_exp (𝔄.val : 𝔄 →+* C(X, ℂ)) continuous_subtype_val f
  rw [show (⟨NormedSpace.exp (f : C(X, ℂ)), exp_mem_of_isClosed h𝔄 f.2⟩ : 𝔄) = NormedSpace.exp f
      from Subtype.ext hval.symm,
    NormedSpace.map_exp φ hμ.continuous f, Complex.exp_eq_exp_ℂ]

end DefinitionsAndExponential

section HahnBanachAndArensSinger

private def realPartLinearMap {X : Type*} [TopologicalSpace X]
    (𝔄 : Subalgebra ℂ C(X, ℂ)) : 𝔄 →ₗ[ℝ] C(X, ℝ) where
  toFun f := ⟨fun x ↦ ((f : C(X, ℂ)) x).re, Complex.continuous_re.comp (f : C(X, ℂ)).continuous⟩
  map_add' f g := by ext x; simp
  map_smul' c f := by ext x; simp [Complex.real_smul]

private noncomputable def upperEnvelopeSet {X : Type*} [TopologicalSpace X]
    {𝔄 : Subalgebra ℂ C(X, ℂ)} (φ : 𝔄 →ₐ[ℂ] ℂ) (v : C(X, ℝ)) : Set ℝ :=
  (fun g : 𝔄 ↦ (φ g).re) '' {g : 𝔄 | ∀ x : X, v x ≤ ((g : C(X, ℂ)) x).re}

private noncomputable def upperEnvelope {X : Type*} [TopologicalSpace X]
    {𝔄 : Subalgebra ℂ C(X, ℂ)} (φ : 𝔄 →ₐ[ℂ] ℂ) (v : C(X, ℝ)) : ℝ :=
  sInf (upperEnvelopeSet φ v)

private lemma upperEnvelopeSet_nonempty {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {𝔄 : Subalgebra ℂ C(X, ℂ)} (φ : 𝔄 →ₐ[ℂ] ℂ) (v : C(X, ℝ)) :
    (upperEnvelopeSet φ v).Nonempty := by
  refine ⟨(φ ((‖v‖ : ℂ) • (1 : 𝔄))).re, (‖v‖ : ℂ) • (1 : 𝔄), fun x ↦ ?_, rfl⟩
  calc v x ≤ ‖v x‖ := le_abs_self (v x)
    _ ≤ ‖v‖ := norm_coe_le_norm v x
    _ = ((((‖v‖ : ℂ) • (1 : 𝔄) : 𝔄) : C(X, ℂ)) x).re := by simp

section EnvelopeHelpers

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {𝔄 : Subalgebra ℂ C(X, ℂ)} {φ : 𝔄 →ₐ[ℂ] ℂ}

private lemma integral_mem_lowerBounds_upperEnvelopeSet {σ : Measure X}
    (hσ : IsRepresentingMeasure φ σ) (v : C(X, ℝ)) :
    (∫ x, v x ∂σ) ∈ lowerBounds (upperEnvelopeSet φ v) := by
  have := hσ.isProbabilityMeasure
  rintro _ ⟨g, hg, rfl⟩; dsimp only; rw [hσ.re_apply_eq_integral g]
  exact integral_mono
    (v.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((Complex.continuous_re.comp (g : C(X, ℂ)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) hg

private lemma upperEnvelopeSet_bddBelow {μ : Measure X}
    (hμ : IsRepresentingMeasure φ μ) (v : C(X, ℝ)) : BddBelow (upperEnvelopeSet φ v) :=
  ⟨∫ x, v x ∂μ, integral_mem_lowerBounds_upperEnvelopeSet hμ v⟩

private lemma integral_le_upperEnvelope {σ : Measure X}
    (hσ : IsRepresentingMeasure φ σ) (v : C(X, ℝ)) : ∫ x, v x ∂σ ≤ upperEnvelope φ v :=
  le_csInf (upperEnvelopeSet_nonempty φ v) (integral_mem_lowerBounds_upperEnvelopeSet hσ v)

private lemma upperEnvelope_realPartLinearMap {μ : Measure X}
    (hμ : IsRepresentingMeasure φ μ) (f : 𝔄) :
    upperEnvelope φ (realPartLinearMap 𝔄 f) = (φ f).re := by
  refine le_antisymm (csInf_le (upperEnvelopeSet_bddBelow hμ _) ⟨f, fun _ ↦ le_rfl, rfl⟩) ?_
  have h := integral_le_upperEnvelope hμ (realPartLinearMap 𝔄 f)
  change ∫ x, ((f : C(X, ℂ)) x).re ∂μ ≤ upperEnvelope φ (realPartLinearMap 𝔄 f) at h
  rwa [← hμ.re_apply_eq_integral f] at h

private lemma upperEnvelope_smul_pos {μ : Measure X} (hμ : IsRepresentingMeasure φ μ)
    {c : ℝ} (hc : 0 < c) (v : C(X, ℝ)) : upperEnvelope φ (c • v) = c * upperEnvelope φ v := by
  have hscale : ∀ {a : ℝ}, 0 < a → ∀ w : C(X, ℝ),
      upperEnvelope φ (a • w) ≤ a * upperEnvelope φ w := fun {a} ha w ↦ by
    have hbound : a⁻¹ * upperEnvelope φ (a • w) ≤ upperEnvelope φ w := by
      refine le_csInf (upperEnvelopeSet_nonempty φ w) ?_
      rintro _ ⟨g, hg, rfl⟩; rw [inv_mul_le_iff₀ ha]
      have hmem : (a : ℂ) • g ∈ {h : 𝔄 | ∀ x : X, (a • w) x ≤ ((h : C(X, ℂ)) x).re} := fun x ↦ by
        change a * w x ≤ (((a : ℂ) • (g : C(X, ℂ))) x).re
        simpa [smul_apply, smul_eq_mul, Complex.mul_re] using mul_le_mul_of_nonneg_left (hg x) ha.le
      exact (csInf_le (upperEnvelopeSet_bddBelow hμ (a • w)) ⟨(a : ℂ) • g, hmem, rfl⟩).trans_eq
        (by dsimp only; rw [map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero])
    simpa [← mul_assoc, mul_inv_cancel₀ ha.ne'] using mul_le_mul_of_nonneg_left hbound ha.le
  refine le_antisymm (hscale hc v) ?_
  have hinv := hscale (inv_pos.mpr hc) (c • v)
  rw [inv_smul_smul₀ hc.ne'] at hinv
  simpa [← mul_assoc, mul_inv_cancel₀ hc.ne'] using mul_le_mul_of_nonneg_left hinv hc.le

private lemma upperEnvelope_add_le {μ : Measure X} (hμ : IsRepresentingMeasure φ μ)
    (v₁ v₂ : C(X, ℝ)) : upperEnvelope φ (v₁ + v₂) ≤ upperEnvelope φ v₁ + upperEnvelope φ v₂ := by
  have h1 : upperEnvelope φ (v₁ + v₂) - upperEnvelope φ v₁ ≤ upperEnvelope φ v₂ := by
    refine le_csInf (upperEnvelopeSet_nonempty φ v₂) ?_; rintro _ ⟨g₂, hg₂, rfl⟩
    have h2 : upperEnvelope φ (v₁ + v₂) - (φ g₂).re ≤ upperEnvelope φ v₁ := by
      refine le_csInf (upperEnvelopeSet_nonempty φ v₁) ?_; rintro _ ⟨g₁, hg₁, rfl⟩
      have hmem : g₁ + g₂ ∈ {h : 𝔄 | ∀ x : X, (v₁ + v₂) x ≤ ((h : C(X, ℂ)) x).re} := fun x ↦ by
        change v₁ x + v₂ x ≤ ((g₁ : C(X, ℂ)) x + (g₂ : C(X, ℂ)) x).re
        simpa only [Complex.add_re] using add_le_add (hg₁ x) (hg₂ x)
      have hle := csInf_le (upperEnvelopeSet_bddBelow hμ (v₁ + v₂)) ⟨g₁ + g₂, hmem, rfl⟩
      have hre : (φ (g₁ + g₂)).re = (φ g₁).re + (φ g₂).re := by simp
      dsimp only [upperEnvelope] at hle ⊢; linarith
    linarith
  linarith

private lemma exists_linear_extension_attaining_upperEnvelope {μ : Measure X}
    (hμ : IsRepresentingMeasure φ μ) (u : C(X, ℝ)) :
    ∃ Ψ : C(X, ℝ) →ₗ[ℝ] ℝ, (∀ f : 𝔄, Ψ (realPartLinearMap 𝔄 f) = (φ f).re) ∧
      Ψ u = upperEnvelope φ u ∧ ∀ v : C(X, ℝ), Ψ v ≤ upperEnvelope φ v := by
  let M : Submodule ℝ C(X, ℝ) := LinearMap.range (realPartLinearMap 𝔄)
  let f₀ : M →ₗ[ℝ] ℝ :=
    { toFun m := upperEnvelope φ m
      map_add' m₁ m₂ := by
        rcases m₁.2 with ⟨g₁, hg₁⟩; rcases m₂.2 with ⟨g₂, hg₂⟩
        have hsum : ((m₁ + m₂ : M) : C(X, ℝ)) = realPartLinearMap 𝔄 (g₁ + g₂) := by
          rw [map_add, hg₁, hg₂]; rfl
        rw [hsum, ← hg₁, ← hg₂, upperEnvelope_realPartLinearMap hμ,
          upperEnvelope_realPartLinearMap hμ, upperEnvelope_realPartLinearMap hμ, map_add,
          Complex.add_re]
      map_smul' c m := by
        rcases m.2 with ⟨g, hg⟩
        have hc_eq : (c : ℂ) • g = c • g := Subtype.ext (ext fun _ ↦ by simp [Complex.real_smul])
        have hsmul : ((c • m : M) : C(X, ℝ)) = realPartLinearMap 𝔄 ((c : ℂ) • g) := by
          rw [hc_eq, map_smul, hg]; rfl
        rw [RingHom.id_apply, hsmul, ← hg, upperEnvelope_realPartLinearMap hμ,
          upperEnvelope_realPartLinearMap hμ, map_smul, smul_eq_mul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] }
  have hf₀_apply : ∀ f : 𝔄, f₀ ⟨realPartLinearMap 𝔄 f, ⟨f, rfl⟩⟩ = (φ f).re :=
    fun f ↦ upperEnvelope_realPartLinearMap hμ f
  have hf₀_eq : ∀ m : M, f₀ m = upperEnvelope φ m := fun _ ↦ rfl
  let p₀ : C(X, ℝ) →ₗ.[ℝ] ℝ := ⟨M, f₀⟩
  by_cases hu : u ∈ M
  · obtain ⟨Ψ, hΨ_ext, hΨ_le⟩ := exists_extension_of_le_sublinear p₀ (upperEnvelope φ)
      (fun _ hc x ↦ upperEnvelope_smul_pos hμ hc x) (upperEnvelope_add_le hμ)
      (fun m ↦ (hf₀_eq m).le)
    exact ⟨Ψ, fun f ↦ (hΨ_ext ⟨realPartLinearMap 𝔄 f, ⟨f, rfl⟩⟩).trans (hf₀_apply f),
      (hΨ_ext ⟨u, hu⟩).trans (hf₀_eq ⟨u, hu⟩), hΨ_le⟩
  · let p₁ : C(X, ℝ) →ₗ.[ℝ] ℝ := p₀.supSpanSingleton u (upperEnvelope φ u) hu
    have hp₁_le : ∀ z : p₁.domain, p₁ z ≤ upperEnvelope φ z := by
      rintro ⟨z, hz⟩
      rcases Submodule.mem_sup.mp hz with ⟨m, hm, w, hw, rfl⟩
      rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
      rw [show p₁ ⟨m + c • u, hz⟩ = f₀ ⟨m, hm⟩ + c * upperEnvelope φ u by
        simpa [p₁, p₀] using
          LinearPMap.supSpanSingleton_apply_mk p₀ u (upperEnvelope φ u) hu m hm c]
      rcases lt_trichotomy c 0 with hc | rfl | hc
      · set t : ℝ := -c
        have ht : 0 < t := neg_pos.mpr hc
        have hm' : t⁻¹ • m ∈ M := M.smul_mem t⁻¹ hm
        have hstep : f₀ ⟨t⁻¹ • m, hm'⟩ ≤ upperEnvelope φ u + upperEnvelope φ (t⁻¹ • m - u) :=
          (hf₀_eq ⟨t⁻¹ • m, hm'⟩).trans_le
            ((congrArg (upperEnvelope φ) (add_sub_cancel u (t⁻¹ • m)).symm).trans_le
              (upperEnvelope_add_le hμ u (t⁻¹ • m - u)))
        have hmul := mul_le_mul_of_nonneg_left hstep ht.le
        have hLHS : t * f₀ ⟨t⁻¹ • m, hm'⟩ = f₀ ⟨m, hm⟩ := by
          change t * f₀ (t⁻¹ • ⟨m, hm⟩) = f₀ ⟨m, hm⟩
          rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
        have hRHS : t * (upperEnvelope φ u + upperEnvelope φ (t⁻¹ • m - u)) =
            -c * upperEnvelope φ u + upperEnvelope φ (m + c • u) := by
          rw [mul_add, ← upperEnvelope_smul_pos hμ ht (t⁻¹ • m - u), smul_sub, smul_smul,
            mul_inv_cancel₀ ht.ne', one_smul]; simp [t, sub_eq_add_neg]
        linarith
      · simp [hf₀_eq ⟨m, hm⟩]
      · have hm' : -(c⁻¹ • m) ∈ M := M.neg_mem (M.smul_mem c⁻¹ hm)
        have hstep : upperEnvelope φ u ≤ f₀ ⟨-(c⁻¹ • m), hm'⟩ + upperEnvelope φ (c⁻¹ • m + u) :=
          ((congrArg (upperEnvelope φ) (neg_add_cancel_left (c⁻¹ • m) u).symm).trans_le
            (upperEnvelope_add_le hμ (-(c⁻¹ • m)) (c⁻¹ • m + u))).trans_eq
            (by rw [hf₀_eq ⟨-(c⁻¹ • m), hm'⟩])
        have hmul := mul_le_mul_of_nonneg_left hstep hc.le
        have hneg_val : c * f₀ ⟨-(c⁻¹ • m), hm'⟩ = -f₀ ⟨m, hm⟩ := by
          change c * f₀ (-(c⁻¹ • ⟨m, hm⟩)) = -f₀ ⟨m, hm⟩
          rw [map_neg, map_smul, smul_eq_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
        have hpos_val : c * upperEnvelope φ (c⁻¹ • m + u) = upperEnvelope φ (m + c • u) := by
          rw [← upperEnvelope_smul_pos hμ hc (c⁻¹ • m + u), smul_add, smul_smul,
            mul_inv_cancel₀ hc.ne', one_smul]
        linarith
    obtain ⟨Ψ, hΨ_ext, hΨ_le⟩ := exists_extension_of_le_sublinear p₁ (upperEnvelope φ)
      (fun _ hc x ↦ upperEnvelope_smul_pos hμ hc x) (upperEnvelope_add_le hμ) hp₁_le
    refine ⟨Ψ, fun f ↦ ?_, ?_, hΨ_le⟩
    · have hm : realPartLinearMap 𝔄 f ∈ M := ⟨f, rfl⟩
      have hmem : realPartLinearMap 𝔄 f ∈ p₁.domain := Submodule.mem_sup_left hm
      exact (hΨ_ext ⟨_, hmem⟩).trans ((LinearPMap.supSpanSingleton_apply_of_mem p₀
        (upperEnvelope φ u) hu ⟨_, hmem⟩ hm).trans (hf₀_apply f))
    · have hu_mem : u ∈ p₁.domain := Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)
      exact (hΨ_ext ⟨u, hu_mem⟩).trans
        (LinearPMap.supSpanSingleton_apply_self p₀ (upperEnvelope φ u) hu)

end EnvelopeHelpers

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]

/-- **Hahn–Banach Upper Envelope Equality** (Browder 1969, Theorem 2.4.3): if `μ` is the unique
representing measure for `φ : 𝔄 →ₐ[ℂ] ℂ` on a compact Hausdorff Borel space `X`, then for every
`u : C(X, ℝ)` the infimum of `(φ g).re` over `g ∈ 𝔄` dominating `u` in real part equals
`∫ x, u x ∂μ`. -/
theorem HasUniqueRepresentingMeasure.sInf_re_ge_eq_integral {𝔄 : Subalgebra ℂ C(X, ℂ)}
    {φ : 𝔄 →ₐ[ℂ] ℂ} {μ : Measure X} (hμ : HasUniqueRepresentingMeasure φ μ) (u : C(X, ℝ)) :
    sInf ((fun g : 𝔄 ↦ (φ g).re) '' {g : 𝔄 | ∀ x : X, u x ≤ ((g : C(X, ℂ)) x).re}) =
      ∫ x, u x ∂μ := by
  change upperEnvelope φ u = ∫ x, u x ∂μ
  obtain ⟨Ψ, hΨ_re, hΨ_u, hΨ_le⟩ :=
    exists_linear_extension_attaining_upperEnvelope hμ.isRepresentingMeasure u
  have hΨ_pos : ∀ h : C(X, ℝ), 0 ≤ h → 0 ≤ Ψ h := fun h hh ↦ by
    have h0_mem : (0 : 𝔄) ∈ {g : 𝔄 | ∀ x : X, (-h) x ≤ ((g : C(X, ℂ)) x).re} :=
      fun x ↦ by simpa using neg_nonpos.mpr (hh x)
    have hneg_le : upperEnvelope φ (-h) ≤ 0 :=
      (csInf_le (upperEnvelopeSet_bddBelow hμ.isRepresentingMeasure (-h)) ⟨0, h0_mem, rfl⟩).trans_eq
        (by simp)
    exact neg_nonpos.mp (map_neg Ψ h ▸ (hΨ_le (-h)).trans hneg_le)
  obtain ⟨σ, hσ_reg, hσ_int⟩ := LinearMap.exists_regular_integral_eq Ψ hΨ_pos
  have : IsFiniteMeasure σ := inferInstance
  have h1_eq : realPartLinearMap 𝔄 (1 : 𝔄) = (1 : C(X, ℝ)) := by ext x; simp [realPartLinearMap]
  have hσ_univ_real : σ.real univ = 1 := by
    rw [show σ.real univ = ∫ x, ((1 : C(X, ℝ)) x) ∂σ by simp, hσ_int 1, ← h1_eq, hΨ_re 1]; simp
  have hσ_prob : IsProbabilityMeasure σ := ⟨by
    rw [← ENNReal.ofReal_toReal (measure_ne_top σ univ), ← measureReal_def, hσ_univ_real,
      ENNReal.ofReal_one]⟩
  have hσ_rep : IsRepresentingMeasure φ σ := by
    refine ⟨hσ_prob, hσ_reg, fun f ↦ ?_⟩
    have hf_int : Integrable (fun x ↦ (f : C(X, ℂ)) x) σ :=
      (f : C(X, ℂ)).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    apply Complex.ext
    · rw [← hΨ_re f, ← hσ_int]; exact Complex.reCLM.integral_comp_comm hf_int
    · let g : 𝔄 := (-Complex.I) • f
      have hg_re : ∀ x : X, (realPartLinearMap 𝔄 g) x = ((f : C(X, ℂ)) x).im := fun x ↦ by
        change (((-Complex.I) * (f : C(X, ℂ)) x)).re = ((f : C(X, ℂ)) x).im; simp
      rw [← show (φ g).re = (φ f).im by simp [g, map_smul], ← hΨ_re g, ← hσ_int]
      simp_rw [hg_re]; exact Complex.imCLM.integral_comp_comm hf_int
  rw [← hΨ_u, ← hσ_int u, hμ.eq_of_isRepresentingMeasure hσ_rep]

/-- **Hahn–Banach Upper Envelope Approximation**: for every `u : C(X, ℝ)` and `ε > 0`, there exists
`g ∈ 𝔄` with `u ≤ Re g` pointwise and `(φ g).re ≤ ∫ x, u x ∂μ + ε`. -/
theorem HasUniqueRepresentingMeasure.exists_le_re_and_le_integral_add
    {𝔄 : Subalgebra ℂ C(X, ℂ)} {φ : 𝔄 →ₐ[ℂ] ℂ} {μ : Measure X}
    (hμ : HasUniqueRepresentingMeasure φ μ) (u : C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : 𝔄, (∀ x : X, u x ≤ ((g : C(X, ℂ)) x).re) ∧ (φ g).re ≤ ∫ x, u x ∂μ + ε := by
  have hlt : sInf (upperEnvelopeSet φ u) < ∫ x, u x ∂μ + ε := by
    rw [upperEnvelopeSet, hμ.sInf_re_ge_eq_integral u]; linarith
  obtain ⟨_, ⟨g, hg, rfl⟩, hlt_g⟩ := exists_lt_of_csInf_lt (upperEnvelopeSet_nonempty φ u) hlt
  exact ⟨g, hg, hlt_g.le⟩

/-- **Hahn–Banach Lower Envelope Approximation**: for every `u : C(X, ℝ)` and `ε > 0`, there exists
`f ∈ 𝔄` with `Re f ≤ u` pointwise and `∫ x, u x ∂μ - ε ≤ (φ f).re`. -/
theorem HasUniqueRepresentingMeasure.exists_re_le_and_integral_sub_le
    {𝔄 : Subalgebra ℂ C(X, ℂ)} {φ : 𝔄 →ₐ[ℂ] ℂ} {μ : Measure X}
    (hμ : HasUniqueRepresentingMeasure φ μ) (u : C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : 𝔄, (∀ x : X, ((f : C(X, ℂ)) x).re ≤ u x) ∧ ∫ x, u x ∂μ - ε ≤ (φ f).re := by
  obtain ⟨g, hg, hle⟩ := hμ.exists_le_re_and_le_integral_add (-u) hε
  refine ⟨-g, fun x ↦ by have : -u x ≤ _ := hg x; change -((g : C(X, ℂ)) x).re ≤ u x; linarith, ?_⟩
  have hint : ∫ x, (-u) x ∂μ = -∫ x, u x ∂μ := integral_neg (fun x ↦ u x)
  linarith [show (φ (-g)).re = -(φ g).re by simp]

/-- **Hahn–Banach Lower Envelope Equality**: if `μ` is the unique representing measure for
`φ : 𝔄 →ₐ[ℂ] ℂ`, then for every `u : C(X, ℝ)` the supremum of `(φ f).re` over `f ∈ 𝔄` bounded
above by `u` in real part equals `∫ x, u x ∂μ`. -/
theorem HasUniqueRepresentingMeasure.sSup_re_le_eq_integral {𝔄 : Subalgebra ℂ C(X, ℂ)}
    {φ : 𝔄 →ₐ[ℂ] ℂ} {μ : Measure X} (hμ : HasUniqueRepresentingMeasure φ μ) (u : C(X, ℝ)) :
    sSup ((fun f : 𝔄 ↦ (φ f).re) '' {f : 𝔄 | ∀ x : X, ((f : C(X, ℂ)) x).re ≤ u x}) =
      ∫ x, u x ∂μ := by
  have := hμ.isRepresentingMeasure.isProbabilityMeasure
  let S : Set ℝ := (fun f : 𝔄 ↦ (φ f).re) '' {f : 𝔄 | ∀ x : X, ((f : C(X, ℂ)) x).re ≤ u x}
  obtain ⟨f₀, hf₀, -⟩ := hμ.exists_re_le_and_integral_sub_le u zero_lt_one
  have hup : ∫ x, u x ∂μ ∈ upperBounds S := by
    rintro _ ⟨f, hf, rfl⟩; dsimp only; rw [hμ.isRepresentingMeasure.re_apply_eq_integral f]
    exact integral_mono
      ((Complex.continuous_re.comp (f : C(X, ℂ)).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hf
  refine le_antisymm (csSup_le ⟨(φ f₀).re, f₀, hf₀, rfl⟩ hup)
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨f, hf, hle⟩ := hμ.exists_re_le_and_integral_sub_le u hε
  linarith [le_csSup ⟨∫ x, u x ∂μ, hup⟩ ⟨f, hf, rfl⟩]

/-- **Regularized Arens–Singer Inequality** (Browder 1969, Theorem 2.4.6): if `𝔄` is closed in
`C(X, ℂ)` and `μ` is the unique representing measure for `φ`, then for every `P ∈ 𝔄` and `ε > 0`,
`‖φ P‖ ≤ Real.exp (∫ x, Real.log (‖P x‖ + ε) ∂μ)`. -/
theorem arens_singer_inequality_add_pos {𝔄 : Subalgebra ℂ C(X, ℂ)}
    (h𝔄 : IsClosed (𝔄 : Set C(X, ℂ))) {φ : 𝔄 →ₐ[ℂ] ℂ} {μ : Measure X}
    (hμ : HasUniqueRepresentingMeasure φ μ) (P : 𝔄) {ε : ℝ} (hε : 0 < ε) :
    ‖φ P‖ ≤ Real.exp (∫ x, Real.log (‖(P : C(X, ℂ)) x‖ + ε) ∂μ) := by
  have := hμ.isRepresentingMeasure.isProbabilityMeasure
  let u : C(X, ℝ) := ⟨fun x ↦ -Real.log (‖(P : C(X, ℂ)) x‖ + ε),
    (Real.continuousOn_log.comp_continuous ((P : C(X, ℂ)).continuous.norm.add continuous_const)
      fun x ↦ (add_pos_of_nonneg_of_pos (norm_nonneg _) hε).ne').neg⟩
  have hu_int : ∫ x, u x ∂μ = -∫ x, Real.log (‖(P : C(X, ℂ)) x‖ + ε) ∂μ :=
    integral_neg (fun x ↦ Real.log (‖(P : C(X, ℂ)) x‖ + ε))
  have hbound : ∀ δ > 0, ‖φ P‖ ≤ Real.exp (∫ x, Real.log (‖(P : C(X, ℂ)) x‖ + ε) ∂μ + δ) := by
    intro δ hδ
    obtain ⟨f, hf_le, hf_int⟩ := hμ.exists_re_le_and_integral_sub_le u hδ
    let Q : 𝔄 := ⟨NormedSpace.exp (f : C(X, ℂ)), exp_mem_of_isClosed h𝔄 f.2⟩
    have hφQ : φ Q = Complex.exp (φ f) := hμ.isRepresentingMeasure.map_exp h𝔄 f
    have hPQ_norm : ‖((P * Q : 𝔄) : C(X, ℂ))‖ ≤ 1 := by
      refine (norm_le _ zero_le_one).mpr fun x ↦ ?_
      have hpos : 0 < ‖(P : C(X, ℂ)) x‖ + ε := add_pos_of_nonneg_of_pos (norm_nonneg _) hε
      change ‖(P : C(X, ℂ)) x * (NormedSpace.exp (f : C(X, ℂ))) x‖ ≤ 1
      rw [norm_mul, exp_apply, Complex.norm_exp]
      calc ‖(P : C(X, ℂ)) x‖ * Real.exp (((f : C(X, ℂ)) x).re)
          ≤ (‖(P : C(X, ℂ)) x‖ + ε) * Real.exp (-Real.log (‖(P : C(X, ℂ)) x‖ + ε)) :=
            mul_le_mul (by linarith) (Real.exp_le_exp.mpr (hf_le x)) (Real.exp_nonneg _) hpos.le
        _ = 1 := by rw [Real.exp_neg, Real.exp_log hpos, mul_inv_cancel₀ hpos.ne']
    have hmul : ‖φ P‖ * Real.exp ((φ f).re) ≤ 1 := by
      rw [← Complex.norm_exp, ← norm_mul, ← hφQ, ← map_mul]
      exact (hμ.isRepresentingMeasure.norm_apply_le (P * Q)).trans hPQ_norm
    have hle_exp : ‖φ P‖ ≤ Real.exp (-(φ f).re) := by
      rwa [Real.exp_neg, ← mul_one (Real.exp (φ f).re)⁻¹, le_inv_mul_iff₀' (Real.exp_pos _)]
    exact hle_exp.trans (Real.exp_le_exp.mpr (by rw [hu_int] at hf_int; linarith))
  have hadd : Tendsto (fun δ : ℝ ↦ ∫ x, Real.log (‖(P : C(X, ℂ)) x‖ + ε) ∂μ + δ)
      (𝓝[>] 0) (𝓝 (∫ x, Real.log (‖(P : C(X, ℂ)) x‖ + ε) ∂μ)) := by
    simpa only [add_zero, id_eq] using
      tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ))))
  exact ge_of_tendsto (Real.continuous_exp.continuousAt.tendsto.comp hadd)
    (eventually_mem_nhdsWithin.mono fun δ (hδ : 0 < δ) ↦ hbound δ hδ)

/-- Logarithmic consequence of Arens–Singer for normalized elements `φ P = 1`: for every `ε > 0`,
`0 ≤ ∫ x, Real.log (‖P x‖ + ε) ∂μ`. -/
theorem arens_singer_nonneg_integral_log_add_pos {𝔄 : Subalgebra ℂ C(X, ℂ)}
    (h𝔄 : IsClosed (𝔄 : Set C(X, ℂ))) {φ : 𝔄 →ₐ[ℂ] ℂ} {μ : Measure X}
    (hμ : HasUniqueRepresentingMeasure φ μ) {P : 𝔄} (hP : φ P = 1) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ ∫ x, Real.log (‖(P : C(X, ℂ)) x‖ + ε) ∂μ := by
  have h := arens_singer_inequality_add_pos h𝔄 hμ P hε
  rwa [hP, norm_one, Real.one_le_exp_iff] at h

/-- **Jensen–Arens–Singer Inequality**: if `𝔄` is closed in `C(X, ℂ)` and `μ` is the unique
representing measure for `φ`, then `‖φ P‖ ≤ MeasureTheory.szegoGeometricMean μ (‖P ·‖)` for every
`P ∈ 𝔄`. -/
theorem arens_singer_inequality {𝔄 : Subalgebra ℂ C(X, ℂ)}
    (h𝔄 : IsClosed (𝔄 : Set C(X, ℂ))) {φ : 𝔄 →ₐ[ℂ] ℂ} {μ : Measure X}
    (hμ : HasUniqueRepresentingMeasure φ μ) (P : 𝔄) :
    ‖φ P‖ ≤ szegoGeometricMean μ (fun x ↦ ‖(P : C(X, ℂ)) x‖) := by
  have := hμ.isRepresentingMeasure.isProbabilityMeasure
  have hP_int : Integrable (fun x ↦ ‖(P : C(X, ℂ)) x‖) μ :=
    (P : C(X, ℂ)).continuous.norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ge_of_tendsto (tendsto_szegoGeometricMean_add_pos hP_int
    (Eventually.of_forall fun _ ↦ norm_nonneg _))
    (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ ?_)
  have hlog_int : Integrable (fun x ↦ Real.log (‖(P : C(X, ℂ)) x‖ + ε)) μ :=
    ((Real.continuousOn_log.comp_continuous ((P : C(X, ℂ)).continuous.norm.add continuous_const)
      fun x ↦ (add_pos_of_nonneg_of_pos (norm_nonneg _) hε).ne').integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  rw [szegoGeometricMean_eq_exp_integral
    (Eventually.of_forall fun _ ↦ add_pos_of_nonneg_of_pos (norm_nonneg _) hε) hlog_int]
  exact arens_singer_inequality_add_pos h𝔄 hμ P hε

/-- `Lᵖ` form of the Jensen–Arens–Singer inequality: for `0 < p` and `P ∈ 𝔄`,
`‖φ P‖ ^ p ≤ MeasureTheory.szegoGeometricMean μ (fun x ↦ ‖P x‖ ^ p)`. -/
theorem arens_singer_rpow_le_szegoGeometricMean {𝔄 : Subalgebra ℂ C(X, ℂ)}
    (h𝔄 : IsClosed (𝔄 : Set C(X, ℂ))) {φ : 𝔄 →ₐ[ℂ] ℂ} {μ : Measure X}
    (hμ : HasUniqueRepresentingMeasure φ μ) (P : 𝔄) {p : ℝ} (hp : 0 < p) :
    ‖φ P‖ ^ p ≤ szegoGeometricMean μ (fun x ↦ ‖(P : C(X, ℂ)) x‖ ^ p) := by
  have := hμ.isRepresentingMeasure.isProbabilityMeasure
  by_cases hφ0 : ‖φ P‖ = 0
  · rw [hφ0, Real.zero_rpow hp.ne']; exact szegoGeometricMean_nonneg μ _
  · have hφ_pos : 0 < ‖φ P‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hφ0)
    have hgm_le := arens_singer_inequality h𝔄 hμ P
    have hP_int : Integrable (fun x ↦ ‖(P : C(X, ℂ)) x‖) μ :=
      (P : C(X, ℂ)).continuous.norm.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    obtain ⟨hae_pos, hlog_int⟩ := (szegoGeometricMean_pos_iff_integrable_log hP_int
      (Eventually.of_forall fun _ ↦ norm_nonneg _)).mp (hφ_pos.trans_le hgm_le)
    have hrpow_pos : ∀ᵐ x ∂μ, 0 < ‖(P : C(X, ℂ)) x‖ ^ p :=
      hae_pos.mono fun _ hx ↦ Real.rpow_pos_of_pos hx p
    have hlog_rpow_ae : (fun x ↦ Real.log (‖(P : C(X, ℂ)) x‖ ^ p)) =ᵐ[μ]
        fun x ↦ p * Real.log ‖(P : C(X, ℂ)) x‖ :=
      hae_pos.mono fun _ hx ↦ Real.log_rpow hx p
    rw [szegoGeometricMean_eq_exp_integral hrpow_pos
        ((hlog_int.const_mul p).congr hlog_rpow_ae.symm),
      integral_congr_ae hlog_rpow_ae, integral_const_mul, mul_comm, Real.exp_mul,
      ← szegoGeometricMean_eq_exp_integral hae_pos hlog_int]
    exact Real.rpow_le_rpow (norm_nonneg _) hgm_le hp.le

end HahnBanachAndArensSinger

section BrowderSzego

private lemma abs_exp_sub_exp_le_of_le {a b M : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
    |Real.exp a - Real.exp b| ≤ Real.exp M * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
  have hd : 0 ≤ b - a := sub_nonneg.mpr hab
  have h1 : 1 - (b - a) ≤ Real.exp (-(b - a)) := by linarith [Real.add_one_le_exp (-(b - a))]
  have hmul : Real.exp b - Real.exp a ≤ Real.exp b * (b - a) := by
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg b)
    have hprod : Real.exp b * Real.exp (-(b - a)) = Real.exp a := by
      rw [← Real.exp_add]; congr 1; ring
    rw [mul_sub, mul_one, hprod] at h2; linarith
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hab)), neg_sub,
    abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
  exact hmul.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb) hd)

private lemma abs_clamp_le {M : ℝ} (hM : 0 ≤ M) (z : ℝ) : |max (-M) (min z M)| ≤ M :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

private lemma abs_sub_clamp_le {y z M : ℝ} (hy : |y| ≤ M) :
    |y - max (-M) (min z M)| ≤ |y - z| := by
  obtain ⟨hy1, hy2⟩ := abs_le.mp hy
  rcases lt_trichotomy z (-M) with hz1 | rfl | hz1
  · rw [min_eq_left (hz1.le.trans (by linarith)), max_eq_left hz1.le,
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · rw [min_eq_left (by linarith), max_self]
  · rcases le_or_gt z M with hz2 | hz2
    · rw [min_eq_left hz2, max_eq_right hz1.le]
    · rw [min_eq_right hz2.le, max_eq_right (by linarith),
        abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

private lemma szegoInfimum_bddBelow {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {𝔄 : Subalgebra ℂ C(X, ℂ)} (φ : 𝔄 →ₐ[ℂ] ℂ) (ν : Measure X) (p : ℝ) :
    BddBelow (range fun P : {P : 𝔄 // φ P = 1} ↦ ∫ x, ‖(P.1 : C(X, ℂ)) x‖ ^ p ∂ν) := by
  refine ⟨0, ?_⟩; rintro _ ⟨_, rfl⟩
  exact integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p

private lemma isFiniteMeasure_withDensity_of_integrable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {w : X → ℝ} (hw_nonneg : 0 ≤ᵐ[μ] w) (hw : Integrable w μ) :
    IsFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact (hasFiniteIntegral_iff_ofReal hw_nonneg).mp hw.hasFiniteIntegral⟩

private lemma integrable_of_continuous {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integrable_of_measurable_abs_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f) (M : ℝ) (hbd : ∀ x, |f x| ≤ M) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable M
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hbd x)

private lemma exists_measurable_nonneg_ae_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w : X → ℝ} (hw_nonneg : 0 ≤ᵐ[μ] w) (hw : Integrable w μ) :
    ∃ w₀ : X → ℝ, Measurable w₀ ∧ (∀ x, 0 ≤ w₀ x) ∧ w =ᵐ[μ] w₀ ∧ Integrable w₀ μ ∧
      μ.withDensity (fun x ↦ ENNReal.ofReal (w x)) =
        μ.withDensity (fun x ↦ ENNReal.ofReal (w₀ x)) := by
  let w₀ : X → ℝ := fun x ↦ max (hw.aemeasurable.mk w x) 0
  have hw₀_meas : Measurable w₀ := hw.aemeasurable.measurable_mk.max measurable_const
  have hw_ae : w =ᵐ[μ] w₀ := by
    filter_upwards [hw.aemeasurable.ae_eq_mk, hw_nonneg] with x hmk (hx : 0 ≤ w x)
    exact hmk.trans (max_eq_left (hmk ▸ hx)).symm
  exact ⟨w₀, hw₀_meas, fun _ ↦ le_max_right _ _, hw_ae, hw.congr hw_ae,
    withDensity_congr_ae (hw_ae.mono fun _ hx ↦ congrArg ENNReal.ofReal hx)⟩

private lemma regular_withDensity_of_integrable {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] [μ.Regular]
    {w : X → ℝ} (hw_nonneg : 0 ≤ᵐ[μ] w) (hw : Integrable w μ) :
    (μ.withDensity fun x ↦ ENNReal.ofReal (w x)).Regular := by
  have : IsFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) :=
    isFiniteMeasure_withDensity_of_integrable hw_nonneg hw
  obtain ⟨w₀, hw₀_meas, -, -, -, hwd_eq⟩ := exists_measurable_nonneg_ae_eq hw_nonneg hw
  let f₀ : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (w₀ x)
  have hf₀_meas : Measurable f₀ := ENNReal.measurable_ofReal.comp hw₀_meas
  have hinner : (μ.withDensity fun x ↦ ENNReal.ofReal (w x)).InnerRegular := by
    refine ⟨fun A hA r hr ↦ ?_⟩
    have hr' : r < (μ.withDensity f₀) A := by rwa [← hwd_eq]
    have hsup : (⨆ n : ℕ, ∫⁻ x in A, min (f₀ x) (n : ℝ≥0∞) ∂μ) = (μ.withDensity f₀) A := by
      rw [withDensity_apply _ hA, ← lintegral_iSup (fun _ ↦ hf₀_meas.min measurable_const)
        (fun _ _ hij x ↦ min_le_min_left (f₀ x) (Nat.cast_le.mpr hij))]
      refine lintegral_congr fun x ↦ iSup_eq_of_forall_le_of_forall_lt_exists_gt
        (fun _ ↦ min_le_left _ _) fun b hb ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_gt (w₀ x)
      refine ⟨n, hb.trans_le (min_eq_left ?_).ge⟩
      dsimp [f₀]; rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hn.le
    rw [← hsup, lt_iSup_iff] at hr'; obtain ⟨n, hn⟩ := hr'
    rcases eq_or_ne n 0 with rfl | hn0; · simp at hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    set I : ℝ≥0∞ := ∫⁻ x in A, min (f₀ x) (n : ℝ≥0∞) ∂μ
    have hI_lt : I < ⊤ := by
      calc I ≤ ∫⁻ _ in A, (n : ℝ≥0∞) ∂μ := lintegral_mono fun _ ↦ min_le_right _ _
        _ = (n : ℝ≥0∞) * μ A := setLIntegral_const A _
        _ < ⊤ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) (measure_lt_top μ A)
    have hr_lt : r < ⊤ := hn.trans hI_lt
    have hr_real : r.toReal < I.toReal := (ENNReal.toReal_lt_toReal hr_lt.ne hI_lt.ne).mpr hn
    set δ : ℝ := (I.toReal - r.toReal) / (n : ℝ)
    have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hr_real) hn_pos
    obtain ⟨K, hKA, hK_comp, hμ_diff⟩ := hA.exists_isCompact_sdiff_lt (measure_ne_top μ A)
      (ENNReal.ofReal_pos.mpr hδ_pos).ne'
    have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
    have hsplit : (∫⁻ x in K, min (f₀ x) (n : ℝ≥0∞) ∂μ) +
        (∫⁻ x in A \ K, min (f₀ x) (n : ℝ≥0∞) ∂μ) = I := by
      simpa only [inter_eq_right.mpr hKA] using
        lintegral_inter_add_sdiff (fun x ↦ min (f₀ x) (n : ℝ≥0∞)) A hK_meas
    have hK_le : ∫⁻ x in K, min (f₀ x) (n : ℝ≥0∞) ∂μ ≤ (μ.withDensity f₀) K := by
      rw [withDensity_apply _ hK_meas]; exact lintegral_mono fun _ ↦ min_le_left _ _
    have hwdK_lt : (μ.withDensity f₀) K < ⊤ :=
      (measure_mono hKA).trans_lt (by rw [← hwd_eq]; exact measure_lt_top _ A)
    have hdiff_le : ∫⁻ x in A \ K, min (f₀ x) (n : ℝ≥0∞) ∂μ ≤ (n : ℝ≥0∞) * μ (A \ K) :=
      (lintegral_mono fun _ ↦ min_le_right _ _).trans_eq (setLIntegral_const _ _)
    have hmul_lt : (n : ℝ≥0∞) * μ (A \ K) < ⊤ :=
      ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) (measure_lt_top μ _)
    have hμ_diff_real : (μ (A \ K)).toReal < δ := by
      have hlt := (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr hμ_diff
      rwa [ENNReal.toReal_ofReal hδ_pos.le] at hlt
    have hdiff_real : (∫⁻ x in A \ K, min (f₀ x) (n : ℝ≥0∞) ∂μ).toReal < I.toReal - r.toReal := by
      calc (∫⁻ x in A \ K, min (f₀ x) (n : ℝ≥0∞) ∂μ).toReal
          ≤ ((n : ℝ≥0∞) * μ (A \ K)).toReal := ENNReal.toReal_mono hmul_lt.ne hdiff_le
        _ = (n : ℝ) * (μ (A \ K)).toReal := by rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
        _ < (n : ℝ) * δ := mul_lt_mul_of_pos_left hμ_diff_real hn_pos
        _ = I.toReal - r.toReal := mul_div_cancel₀ _ hn_pos.ne'
    have hsum_real : I.toReal = (∫⁻ x in K, min (f₀ x) (n : ℝ≥0∞) ∂μ).toReal +
        (∫⁻ x in A \ K, min (f₀ x) (n : ℝ≥0∞) ∂μ).toReal := by
      rw [← hsplit, ENNReal.toReal_add (hK_le.trans_lt hwdK_lt).ne (hdiff_le.trans_lt hmul_lt).ne]
    have hK_le_real := ENNReal.toReal_mono hwdK_lt.ne hK_le
    refine ⟨K, hKA, hK_comp, ?_⟩
    rw [hwd_eq, ← ENNReal.toReal_lt_toReal hr_lt.ne hwdK_lt.ne]; linarith
  infer_instance

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]

private lemma browder_szego_lower_bound {𝔄 : Subalgebra ℂ C(X, ℂ)}
    (h𝔄 : IsClosed (𝔄 : Set C(X, ℂ))) {φ : 𝔄 →ₐ[ℂ] ℂ} {μ ν ν_s : Measure X}
    (hμ : HasUniqueRepresentingMeasure φ μ) [IsFiniteMeasure ν] {w : X → ℝ}
    (hw_nonneg : 0 ≤ᵐ[μ] w) (hw : Integrable w μ)
    (hν : ν = μ.withDensity (fun x ↦ ENNReal.ofReal (w x)) + ν_s) {p : ℝ} (hp : 0 < p) :
    szegoGeometricMean μ w ≤ ⨅ (P : {P : 𝔄 // φ P = 1}), ∫ x, ‖(P.1 : C(X, ℂ)) x‖ ^ p ∂ν := by
  have := hμ.isRepresentingMeasure.isProbabilityMeasure
  have : Nonempty {P : 𝔄 // φ P = 1} := ⟨⟨1, map_one φ⟩⟩
  refine le_ciInf fun P ↦ ?_
  obtain ⟨w₀, hw₀_meas, hw₀_nonneg, hw_ae, hw₀_int, hwd_eq⟩ :=
    exists_measurable_nonneg_ae_eq hw_nonneg hw
  let f₀ : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (w₀ x)
  have hf₀_meas : Measurable f₀ := ENNReal.measurable_ofReal.comp hw₀_meas
  have hν_eq : ν = μ.withDensity f₀ + ν_s := hν.trans (congrArg (· + ν_s) hwd_eq)
  let u : X → ℝ := fun x ↦ ‖(P.1 : C(X, ℂ)) x‖ ^ p
  have hu_cont : Continuous u := (P.1 : C(X, ℂ)).continuous.norm.rpow_const fun _ ↦ Or.inr hp.le
  have hu_nonneg : ∀ x, 0 ≤ u x := fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have huw₀_int : Integrable (fun x ↦ u x * w₀ x) μ :=
    hw₀_int.bdd_mul hu_cont.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hu_nonneg x)]
      exact Real.rpow_le_rpow (norm_nonneg _) (norm_coe_le_norm (P.1 : C(X, ℂ)) x) hp.le)
  have hu_one : 1 ≤ szegoGeometricMean μ u := by
    have h := arens_singer_rpow_le_szegoGeometricMean h𝔄 hμ P.1 hp
    rwa [P.2, norm_one, Real.one_rpow] at h
  have hgm_le : szegoGeometricMean μ w ≤ ∫ x, u x * w₀ x ∂μ := by
    rw [szegoGeometricMean_congr_ae hw_ae]
    exact szegoGeometricMean_le_of_mul (Eventually.of_forall hu_nonneg)
      (Eventually.of_forall hw₀_nonneg) (integrable_of_continuous hu_cont) hw₀_int huw₀_int hu_one
  have : IsFiniteMeasure (μ.withDensity f₀) :=
    isFiniteMeasure_of_le ν (hν_eq ▸ Measure.le_add_right le_rfl)
  have : IsFiniteMeasure ν_s := isFiniteMeasure_of_le ν (hν_eq ▸ Measure.le_add_left le_rfl)
  have hwd_int : ∫ x, u x ∂(μ.withDensity f₀) = ∫ x, u x * w₀ x ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul hf₀_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp [f₀]; rw [ENNReal.toReal_ofReal (hw₀_nonneg x), mul_comm])
  refine ((hgm_le.trans_eq hwd_int.symm).trans
    (le_add_of_nonneg_right (integral_nonneg (μ := ν_s) hu_nonneg))).trans_eq ?_
  rw [hν_eq, integral_add_measure (integrable_of_continuous hu_cont)
    (integrable_of_continuous hu_cont)]

private lemma browder_szego_le_continuous_test {𝔄 : Subalgebra ℂ C(X, ℂ)}
    (h𝔄 : IsClosed (𝔄 : Set C(X, ℂ))) {φ : 𝔄 →ₐ[ℂ] ℂ} {μ ν : Measure X}
    (hμ : HasUniqueRepresentingMeasure φ μ) [IsFiniteMeasure ν] {p : ℝ} (hp : 0 < p) (ψ : C(X, ℝ)) :
    (⨅ (P : {P : 𝔄 // φ P = 1}), ∫ x, ‖(P.1 : C(X, ℂ)) x‖ ^ p ∂ν) ≤
      Real.exp (-∫ x, ψ x ∂μ) * ∫ x, Real.exp (ψ x) ∂ν := by
  have := hμ.isRepresentingMeasure.isProbabilityMeasure
  have hbound : ∀ δ > 0, (⨅ (P : {P : 𝔄 // φ P = 1}), ∫ x, ‖(P.1 : C(X, ℂ)) x‖ ^ p ∂ν) ≤
      Real.exp (-∫ x, ψ x ∂μ + δ) * ∫ x, Real.exp (ψ x) ∂ν := by
    intro δ hδ
    obtain ⟨f, hf_le, hf_int⟩ := hμ.exists_re_le_and_integral_sub_le (p⁻¹ • ψ) (div_pos hδ hp)
    let g : 𝔄 := f - algebraMap ℂ 𝔄 (φ f)
    let Q : 𝔄 := ⟨NormedSpace.exp (g : C(X, ℂ)), exp_mem_of_isClosed h𝔄 g.2⟩
    have hφQ : φ Q = 1 := by
      rw [hμ.isRepresentingMeasure.map_exp h𝔄 g, show φ g = 0 by simp [g], Complex.exp_zero]
    dsimp only [coe_smul, Pi.smul_apply, smul_eq_mul] at hf_int
    rw [integral_const_mul p⁻¹ (fun x ↦ ψ x)] at hf_int
    have hpt : ∀ x : X, ‖(Q : C(X, ℂ)) x‖ ^ p ≤
        Real.exp (-∫ y, ψ y ∂μ + δ) * Real.exp (ψ x) := fun x ↦ by
      have hre_g : ((g : C(X, ℂ)) x).re = ((f : C(X, ℂ)) x).re - (φ f).re := by
        simp [g, Algebra.algebraMap_eq_smul_one]
      have h1 := mul_le_mul_of_nonneg_left (hf_le x) hp.le
      have h2 := mul_le_mul_of_nonneg_left hf_int hp.le
      change p * ((f : C(X, ℂ)) x).re ≤ p * (p⁻¹ * ψ x) at h1
      rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul] at h1
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul, mul_div_cancel₀ _ hp.ne'] at h2
      change ‖(NormedSpace.exp (g : C(X, ℂ))) x‖ ^ p ≤ _
      rw [exp_apply, Complex.norm_exp, ← Real.exp_mul, hre_g, mul_comm _ p, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hQ_cont : Continuous fun x ↦ ‖(Q : C(X, ℂ)) x‖ ^ p :=
      (Q : C(X, ℂ)).continuous.norm.rpow_const fun _ ↦ Or.inr hp.le
    exact (ciInf_le (szegoInfimum_bddBelow φ ν p) ⟨Q, hφQ⟩).trans
      ((integral_mono (integrable_of_continuous hQ_cont)
        ((integrable_of_continuous (Real.continuous_exp.comp ψ.continuous)).const_mul _)
        hpt).trans_eq (integral_const_mul _ _))
  have hid : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hadd : Tendsto (fun δ : ℝ ↦ -∫ x, ψ x ∂μ + δ) (𝓝[>] 0) (𝓝 (-∫ x, ψ x ∂μ)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hid
  exact ge_of_tendsto ((Real.continuous_exp.continuousAt.tendsto.comp hadd).mul tendsto_const_nhds)
    (eventually_mem_nhdsWithin.mono fun δ (hδ : 0 < δ) ↦ hbound δ hδ)

private lemma browder_szego_le_bounded_measurable {𝔄 : Subalgebra ℂ C(X, ℂ)}
    (h𝔄 : IsClosed (𝔄 : Set C(X, ℂ))) {φ : 𝔄 →ₐ[ℂ] ℂ} {μ ν : Measure X}
    (hμ : HasUniqueRepresentingMeasure φ μ) [IsFiniteMeasure ν] [ν.Regular] {p : ℝ} (hp : 0 < p)
    {h : X → ℝ} (hh_meas : Measurable h) {M : ℝ} (hM : 0 ≤ M) (hh_bd : ∀ x, |h x| ≤ M) :
    (⨅ (P : {P : 𝔄 // φ P = 1}), ∫ x, ‖(P.1 : C(X, ℂ)) x‖ ^ p ∂ν) ≤
      Real.exp (-∫ x, h x ∂μ) * ∫ x, Real.exp (h x) ∂ν := by
  have := hμ.isRepresentingMeasure.isProbabilityMeasure; have := hμ.isRepresentingMeasure.regular
  have : (μ + ν).InnerRegular := inferInstance; have : (μ + ν).WeaklyRegular := inferInstance
  have hh_int_sum : Integrable h (μ + ν) := integrable_of_measurable_abs_le hh_meas M hh_bd
  have hh_int_μ : Integrable h μ := integrable_of_measurable_abs_le hh_meas M hh_bd
  have hexp_h_int : Integrable (fun x ↦ Real.exp (h x)) ν :=
    integrable_of_measurable_abs_le (Real.continuous_exp.measurable.comp hh_meas) (Real.exp M)
      fun x ↦ (abs_of_pos (Real.exp_pos _)).trans_le
        (Real.exp_le_exp.mpr ((le_abs_self _).trans (hh_bd x)))
  have hbound : ∀ ε > 0, (⨅ (P : {P : 𝔄 // φ P = 1}), ∫ x, ‖(P.1 : C(X, ℂ)) x‖ ^ p ∂ν) ≤
      Real.exp (-∫ x, h x ∂μ + ε) * (∫ x, Real.exp (h x) ∂ν + Real.exp M * ε) := by
    intro ε hε
    obtain ⟨g, hg_err, _⟩ := hh_int_sum.exists_boundedContinuous_integral_sub_le hε
    let ψ : C(X, ℝ) := ⟨fun x ↦ max (-M) (min (g x) M),
      continuous_const.max (g.continuous.min continuous_const)⟩
    have hψ_bd : ∀ x, |ψ x| ≤ M := fun x ↦ abs_clamp_le hM (g x)
    have hdiff_le : ∀ x, ‖h x - ψ x‖ ≤ ‖h x - g x‖ := fun x ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact abs_sub_clamp_le (hh_bd x)
    have hψ_int_μ : Integrable (fun x ↦ ψ x) μ := integrable_of_continuous ψ.continuous
    have hdiff_int_μ : Integrable (fun x ↦ ‖h x - ψ x‖) μ := (hh_int_μ.sub hψ_int_μ).norm
    have hdiff_int_ν : Integrable (fun x ↦ ‖h x - ψ x‖) ν :=
      ((integrable_of_measurable_abs_le (μ := ν) hh_meas M hh_bd).sub
        (integrable_of_continuous ψ.continuous)).norm
    have hsum_err : ∫ x, ‖h x - ψ x‖ ∂(μ + ν) ≤ ε :=
      (integral_mono (hh_int_sum.sub (integrable_of_continuous ψ.continuous)).norm
        (hh_int_sum.sub (integrable_of_continuous g.continuous)).norm hdiff_le).trans hg_err
    have hadd_err := integral_add_measure hdiff_int_μ hdiff_int_ν
    have hnn : 0 ≤ fun x ↦ ‖h x - ψ x‖ := fun x ↦ norm_nonneg (h x - ψ x)
    have hμ_err : ∫ x, ‖h x - ψ x‖ ∂μ ≤ ε := by linarith [integral_nonneg (μ := ν) hnn]
    have hν_err : ∫ x, ‖h x - ψ x‖ ∂ν ≤ ε := by linarith [integral_nonneg (μ := μ) hnn]
    have hexp_μ_le : Real.exp (-∫ x, ψ x ∂μ) ≤ Real.exp (-∫ x, h x ∂μ + ε) := by
      refine Real.exp_le_exp.mpr ?_
      have hsub_eq : -∫ x, ψ x ∂μ = -∫ x, h x ∂μ + ∫ x, (h x - ψ x) ∂μ := by
        rw [integral_sub hh_int_μ hψ_int_μ]; ring
      have hsub_le : ∫ x, (h x - ψ x) ∂μ ≤ ∫ x, ‖h x - ψ x‖ ∂μ :=
        integral_mono (hh_int_μ.sub hψ_int_μ) hdiff_int_μ fun x ↦ by
          rw [Real.norm_eq_abs]; exact le_abs_self _
      linarith
    have hexp_ν_le : ∫ x, Real.exp (ψ x) ∂ν ≤ ∫ x, Real.exp (h x) ∂ν + Real.exp M * ε := by
      have hpt : ∀ x, Real.exp (ψ x) ≤ Real.exp (h x) + Real.exp M * ‖h x - ψ x‖ := fun x ↦ by
        have hlip := abs_exp_sub_exp_le_of_le ((le_abs_self _).trans (hψ_bd x))
          ((le_abs_self _).trans (hh_bd x))
        rw [abs_sub_comm (ψ x) (h x), ← Real.norm_eq_abs (h x - ψ x)] at hlip
        linarith [le_abs_self (Real.exp (ψ x) - Real.exp (h x))]
      exact ((integral_mono (integrable_of_continuous (Real.continuous_exp.comp ψ.continuous))
        (hexp_h_int.add (hdiff_int_ν.const_mul _)) hpt).trans_eq
          ((integral_add hexp_h_int (hdiff_int_ν.const_mul _)).trans
            (by rw [integral_const_mul]))).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hν_err (Real.exp_nonneg M)))
    exact (browder_szego_le_continuous_test h𝔄 hμ hp ψ).trans
      (mul_le_mul hexp_μ_le hexp_ν_le (integral_nonneg fun _ ↦ Real.exp_nonneg _)
        (Real.exp_nonneg _))
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hadd : Tendsto (fun ε : ℝ ↦ -∫ x, h x ∂μ + ε) (𝓝[>] 0) (𝓝 (-∫ x, h x ∂μ)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hid
  have h2 : Tendsto (fun ε : ℝ ↦ ∫ x, Real.exp (h x) ∂ν + Real.exp M * ε)
      (𝓝[>] 0) (𝓝 (∫ x, Real.exp (h x) ∂ν)) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.mul hid)
  exact ge_of_tendsto ((Real.continuous_exp.continuousAt.tendsto.comp hadd).mul h2)
    (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ hbound ε hε)

private lemma browder_szego_upper_bound {𝔄 : Subalgebra ℂ C(X, ℂ)}
    (h𝔄 : IsClosed (𝔄 : Set C(X, ℂ))) {φ : 𝔄 →ₐ[ℂ] ℂ} {μ ν ν_s : Measure X}
    (hμ : HasUniqueRepresentingMeasure φ μ) [IsFiniteMeasure ν] [ν.Regular] {w : X → ℝ}
    (hw_nonneg : 0 ≤ᵐ[μ] w) (hw : Integrable w μ) (hsing : ν_s ⟂ₘ μ)
    (hν : ν = μ.withDensity (fun x ↦ ENNReal.ofReal (w x)) + ν_s) {p : ℝ} (hp : 0 < p) :
    (⨅ (P : {P : 𝔄 // φ P = 1}), ∫ x, ‖(P.1 : C(X, ℂ)) x‖ ^ p ∂ν) ≤ szegoGeometricMean μ w := by
  classical
  have := hμ.isRepresentingMeasure.isProbabilityMeasure
  obtain ⟨w₀, hw₀_meas, hw₀_nonneg, hw_ae, hw₀_int, hwd_eq⟩ :=
    exists_measurable_nonneg_ae_eq hw_nonneg hw
  let f₀ : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (w₀ x)
  have hf₀_meas : Measurable f₀ := ENNReal.measurable_ofReal.comp hw₀_meas
  have hν_eq : ν = μ.withDensity f₀ + ν_s := hν.trans (congrArg (· + ν_s) hwd_eq)
  have : IsFiniteMeasure (μ.withDensity f₀) :=
    isFiniteMeasure_of_le ν (hν_eq ▸ Measure.le_add_right le_rfl)
  have : IsFiniteMeasure ν_s := isFiniteMeasure_of_le ν (hν_eq ▸ Measure.le_add_left le_rfl)
  obtain ⟨S, hS_meas, hνs_S, hμ_Sc⟩ := hsing
  let E : Set X := Sᶜ; have hE_meas : MeasurableSet E := hS_meas.compl
  have hμ_E : μ E = 0 := hμ_Sc; have hνs_Ec : ν_s Eᶜ = 0 := by simpa [E] using hνs_S
  set I_inf : ℝ := ⨅ (P : {P : 𝔄 // φ P = 1}), ∫ x, ‖(P.1 : C(X, ℂ)) x‖ ^ p ∂ν
  have hfor_η : ∀ η > 0, I_inf ≤ szegoGeometricMean μ (fun x ↦ w₀ x + η) := by
    intro η hη
    let u : ℕ → X → ℝ := fun m x ↦ min (w₀ x + η) (η + (m : ℝ))
    have hu_meas : ∀ m, Measurable (u m) := fun _ ↦ (hw₀_meas.add_const η).min measurable_const
    have hu_ge_η : ∀ m x, η ≤ u m x :=
      fun m x ↦ le_min (by linarith [hw₀_nonneg x]) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hu_le_top : ∀ m x, u m x ≤ η + (m : ℝ) := fun _ _ ↦ min_le_right _ _
    have hu_pos : ∀ m x, 0 < u m x := fun m x ↦ hη.trans_le (hu_ge_η m x)
    have hstep_m : ∀ m : ℕ,
        I_inf ≤ Real.exp (∫ x, Real.log (u m x) ∂μ) * ∫ x, w₀ x / u m x ∂μ := by
      intro m
      have hstep_j : ∀ j : ℕ, I_inf ≤ Real.exp (∫ x, Real.log (u m x) ∂μ) *
          ((∫ x, w₀ x / u m x ∂μ) + Real.exp (-(j : ℝ)) * ν_s.real univ) := by
        intro j
        let M : ℝ := max (j : ℝ) (max |Real.log η| |Real.log (η + (m : ℝ))|)
        have hM_nonneg : 0 ≤ M := (Nat.cast_nonneg j).trans (le_max_left _ _)
        let h : X → ℝ := fun x ↦ if x ∈ E then -(j : ℝ) else -Real.log (u m x)
        have hh_meas : Measurable h :=
          Measurable.ite hE_meas measurable_const ((Real.measurable_log.comp (hu_meas m)).neg)
        have hh_bd : ∀ x, |h x| ≤ M := fun x ↦ by
          dsimp [h]; split_ifs
          · rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg j)]; exact le_max_left _ _
          · rw [abs_neg]; refine le_trans (abs_le.mpr ?_) (le_max_right _ _)
            exact ⟨(neg_le_neg (le_max_left |Real.log η| _)).trans
              ((neg_abs_le _).trans (Real.log_le_log hη (hu_ge_η m x))),
              (Real.log_le_log (hu_pos m x) (hu_le_top m x)).trans
                ((le_abs_self _).trans (le_max_right _ _))⟩
        have hh_ae_μ : h =ᵐ[μ] fun x ↦ -Real.log (u m x) := by
          rw [EventuallyEq, ae_iff]
          exact measure_mono_null (fun x hx ↦ by by_contra hxE; exact hx (by simp [h, hxE])) hμ_E
        have hint_h_μ : -∫ x, h x ∂μ = ∫ x, Real.log (u m x) ∂μ := by
          rw [integral_congr_ae hh_ae_μ, integral_neg, neg_neg]
        have hexp_int : ∀ σ : Measure X, [IsFiniteMeasure σ] →
            Integrable (fun x ↦ Real.exp (h x)) σ := fun σ _ ↦
          integrable_of_measurable_abs_le (Real.continuous_exp.measurable.comp hh_meas) (Real.exp M)
            fun x ↦ (abs_of_pos (Real.exp_pos _)).trans_le
              (Real.exp_le_exp.mpr ((le_abs_self _).trans (hh_bd x)))
        have hint_wd : ∫ x, Real.exp (h x) ∂(μ.withDensity f₀) = ∫ x, w₀ x / u m x ∂μ := by
          rw [integral_withDensity_eq_integral_toReal_smul hf₀_meas
            (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
          exact integral_congr_ae (hh_ae_μ.mono fun x hx ↦ by
            dsimp [f₀]; rw [ENNReal.toReal_ofReal (hw₀_nonneg x), hx, Real.exp_neg,
              Real.exp_log (hu_pos m x), div_eq_mul_inv])
        have hh_ae_νs : (fun x ↦ Real.exp (h x)) =ᵐ[ν_s] fun _ ↦ Real.exp (-(j : ℝ)) := by
          rw [EventuallyEq, ae_iff]
          exact measure_mono_null (fun x hx ↦ show x ∈ Eᶜ from fun hxE ↦ hx (by simp [h, hxE]))
            hνs_Ec
        have hint_ν : ∫ x, Real.exp (h x) ∂ν =
            (∫ x, w₀ x / u m x ∂μ) + Real.exp (-(j : ℝ)) * ν_s.real univ := by
          rw [hν_eq, integral_add_measure (hexp_int _) (hexp_int _), hint_wd,
            integral_congr_ae hh_ae_νs, integral_const, smul_eq_mul, mul_comm]
        have hmain := browder_szego_le_bounded_measurable (ν := ν) h𝔄 hμ hp hh_meas hM_nonneg hh_bd
        rwa [hint_h_μ, hint_ν] at hmain
      have hexp_tendsto : Tendsto (fun j : ℕ ↦ Real.exp (-(j : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      have hinner : Tendsto
          (fun j : ℕ ↦ (∫ x, w₀ x / u m x ∂μ) + Real.exp (-(j : ℝ)) * ν_s.real univ)
          atTop (𝓝 (∫ x, w₀ x / u m x ∂μ)) := by
        simpa only [zero_mul, add_zero] using
          tendsto_const_nhds.add (hexp_tendsto.mul tendsto_const_nhds)
      exact ge_of_tendsto' (tendsto_const_nhds.mul hinner) hstep_j
    have hu_ev : ∀ x, ∀ᶠ m : ℕ in atTop, u m x = w₀ x + η := fun x ↦ by
      obtain ⟨N, hN⟩ := exists_nat_ge (w₀ x)
      filter_upwards [Filter.Ici_mem_atTop N] with m hm
      exact min_eq_left (by linarith [Nat.cast_le (α := ℝ).mpr hm])
    have hlog_dom_int : Integrable (fun x ↦ |Real.log η| + (w₀ x + η)) μ :=
      (integrable_const |Real.log η|).add (hw₀_int.add (integrable_const η))
    have hlog_bd : ∀ {y : ℝ} (x : X), η ≤ y → y ≤ w₀ x + η →
        ‖Real.log y‖ ≤ |Real.log η| + (w₀ x + η) := fun {y} x hy hyz ↦ by
      rw [Real.norm_eq_abs, abs_le]
      have h1 := Real.log_le_log hη hy
      have h2 := ((Real.log_le_sub_one_of_pos (hη.trans_le hy)).trans (by linarith)).trans hyz
      constructor <;> linarith [neg_abs_le (Real.log η), abs_nonneg (Real.log η), hw₀_nonneg x]
    have hdiv_bd : ∀ {y : ℝ} (x : X), η ≤ y → ‖w₀ x / y‖ ≤ w₀ x / η := fun {y} x hy ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hw₀_nonneg x) (hη.trans_le hy).le)]
      exact div_le_div_of_nonneg_left (hw₀_nonneg x) hη hy
    have hlog_lim : Tendsto (fun m : ℕ ↦ ∫ x, Real.log (u m x) ∂μ)
        atTop (𝓝 (∫ x, Real.log (w₀ x + η) ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun x ↦ |Real.log η| + (w₀ x + η))
        (fun m ↦ (Real.measurable_log.comp (hu_meas m)).aestronglyMeasurable) hlog_dom_int
        (fun m ↦ Eventually.of_forall fun x ↦ hlog_bd x (hu_ge_η m x) (min_le_left _ _))
        (Eventually.of_forall fun x ↦
          tendsto_nhds_of_eventually_eq ((hu_ev x).mono fun _ hm ↦ congrArg Real.log hm))
    have hdiv_lim : Tendsto (fun m : ℕ ↦ ∫ x, w₀ x / u m x ∂μ)
        atTop (𝓝 (∫ x, w₀ x / (w₀ x + η) ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun x ↦ w₀ x / η)
        (fun m ↦ (hw₀_meas.div (hu_meas m)).aestronglyMeasurable) (hw₀_int.div_const η)
        (fun m ↦ Eventually.of_forall fun x ↦ hdiv_bd x (hu_ge_η m x))
        (Eventually.of_forall fun x ↦
          tendsto_nhds_of_eventually_eq ((hu_ev x).mono fun _ hm ↦ congrArg (w₀ x / ·) hm))
    have hle_prod := ge_of_tendsto'
      ((Real.continuous_exp.continuousAt.tendsto.comp hlog_lim).mul hdiv_lim) hstep_m
    have hlog_w₀η_int : Integrable (fun x ↦ Real.log (w₀ x + η)) μ :=
      hlog_dom_int.mono' (Real.measurable_log.comp (hw₀_meas.add_const η)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ hlog_bd x (by linarith [hw₀_nonneg x]) le_rfl)
    have hgm_eq : Real.exp (∫ x, Real.log (w₀ x + η) ∂μ) =
        szegoGeometricMean μ (fun x ↦ w₀ x + η) :=
      (szegoGeometricMean_eq_exp_integral
        (Eventually.of_forall fun x ↦ by linarith [hw₀_nonneg x]) hlog_w₀η_int).symm
    have hdiv_int : Integrable (fun x ↦ w₀ x / (w₀ x + η)) μ :=
      (hw₀_int.div_const η).mono' (hw₀_meas.div (hw₀_meas.add_const η)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ hdiv_bd x (by linarith [hw₀_nonneg x]))
    have hdiv_le_one : ∫ x, w₀ x / (w₀ x + η) ∂μ ≤ 1 :=
      (integral_mono hdiv_int (integrable_const 1) fun x ↦
        (div_le_one (by linarith [hw₀_nonneg x])).mpr (by linarith)).trans_eq (by simp)
    exact (hle_prod.trans_eq (by rw [hgm_eq])).trans
      ((mul_le_mul_of_nonneg_left hdiv_le_one (szegoGeometricMean_nonneg _ _)).trans_eq (mul_one _))
  rw [szegoGeometricMean_congr_ae hw_ae]
  exact ge_of_tendsto (tendsto_szegoGeometricMean_add_pos hw₀_int (Eventually.of_forall hw₀_nonneg))
    (eventually_mem_nhdsWithin.mono fun η (hη : 0 < η) ↦ hfor_η η hη)

/-- **Browder's Abstract Szegő Theorem (Closed Subalgebra, Explicit Lebesgue Decomposition)**:
for a closed `ℂ`-subalgebra `𝔄 ⊆ C(X, ℂ)`, a character `φ : 𝔄 →ₐ[ℂ] ℂ` with unique representing
measure `μ`, an almost-everywhere nonnegative `μ`-integrable weight `w`, a finite regular Borel
singular measure `ν_s ⟂ₘ μ`, `ν = μ.withDensity (ENNReal.ofReal ∘ w) + ν_s`, and `0 < p`,
`⨅ P : {P : 𝔄 // φ P = 1}, ∫ x, ‖P x‖ ^ p ∂ν = MeasureTheory.szegoGeometricMean μ w`. -/
theorem browder_szego_infimum_of_isClosed_of_lebesgueDecomposition
    {𝔄 : Subalgebra ℂ C(X, ℂ)} (h𝔄 : IsClosed (𝔄 : Set C(X, ℂ)))
    {φ : 𝔄 →ₐ[ℂ] ℂ} {μ ν ν_s : Measure X} (hμ : HasUniqueRepresentingMeasure φ μ) {w : X → ℝ}
    [IsFiniteMeasure ν_s] [ν_s.Regular] (hw_nonneg : 0 ≤ᵐ[μ] w) (hw : Integrable w μ)
    (hsing : ν_s ⟂ₘ μ) (hν : ν = μ.withDensity (fun x ↦ ENNReal.ofReal (w x)) + ν_s)
    {p : ℝ} (hp : 0 < p) :
    (⨅ (P : {P : 𝔄 // φ P = 1}), ∫ x, ‖(P.1 : C(X, ℂ)) x‖ ^ p ∂ν) = szegoGeometricMean μ w := by
  have := hμ.isRepresentingMeasure.isProbabilityMeasure; have := hμ.isRepresentingMeasure.regular
  have : IsFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) :=
    isFiniteMeasure_withDensity_of_integrable hw_nonneg hw
  have : (μ.withDensity fun x ↦ ENNReal.ofReal (w x)).Regular :=
    regular_withDensity_of_integrable hw_nonneg hw
  have : (μ.withDensity (fun x ↦ ENNReal.ofReal (w x)) + ν_s).InnerRegular := inferInstance
  have : IsFiniteMeasure ν := hν ▸ inferInstance; have : ν.Regular := by rw [hν]; infer_instance
  exact le_antisymm (browder_szego_upper_bound h𝔄 hμ hw_nonneg hw hsing hν hp)
    (browder_szego_lower_bound h𝔄 hμ hw_nonneg hw hν hp)

/-- **Browder's Abstract Szegő Theorem (Explicit Lebesgue Decomposition)**:
under `IsSupNormAlgebra 𝔄` and `HasUniqueRepresentingMeasure φ μ`, for any explicit Lebesgue
decomposition `ν = μ.withDensity (ENNReal.ofReal ∘ w) + ν_s` with `ν_s ⟂ₘ μ` finite and regular,
`⨅ P : {P : 𝔄 // φ P = 1}, ∫ x, ‖P x‖ ^ p ∂ν = MeasureTheory.szegoGeometricMean μ w`. -/
theorem browder_szego_infimum_of_lebesgueDecomposition {𝔄 : Subalgebra ℂ C(X, ℂ)}
    (h𝔄 : IsSupNormAlgebra 𝔄) {φ : 𝔄 →ₐ[ℂ] ℂ} {μ ν ν_s : Measure X}
    (hμ : HasUniqueRepresentingMeasure φ μ) {w : X → ℝ} [IsFiniteMeasure ν_s] [ν_s.Regular]
    (hw_nonneg : 0 ≤ᵐ[μ] w) (hw : Integrable w μ) (hsing : ν_s ⟂ₘ μ)
    (hν : ν = μ.withDensity (fun x ↦ ENNReal.ofReal (w x)) + ν_s) {p : ℝ} (hp : 0 < p) :
    (⨅ (P : {P : 𝔄 // φ P = 1}), ∫ x, ‖(P.1 : C(X, ℂ)) x‖ ^ p ∂ν) = szegoGeometricMean μ w :=
  browder_szego_infimum_of_isClosed_of_lebesgueDecomposition h𝔄.isClosed hμ hw_nonneg hw hsing
    hν hp

/-- Set-infimum formulation of `browder_szego_infimum_of_lebesgueDecomposition`. -/
theorem browder_szego_sInf_of_lebesgueDecomposition {𝔄 : Subalgebra ℂ C(X, ℂ)}
    (h𝔄 : IsSupNormAlgebra 𝔄) {φ : 𝔄 →ₐ[ℂ] ℂ} {μ ν ν_s : Measure X}
    (hμ : HasUniqueRepresentingMeasure φ μ) {w : X → ℝ} [IsFiniteMeasure ν_s] [ν_s.Regular]
    (hw_nonneg : 0 ≤ᵐ[μ] w) (hw : Integrable w μ) (hsing : ν_s ⟂ₘ μ)
    (hν : ν = μ.withDensity (fun x ↦ ENNReal.ofReal (w x)) + ν_s) {p : ℝ} (hp : 0 < p) :
    sInf ((fun P : 𝔄 ↦ ∫ x, ‖(P : C(X, ℂ)) x‖ ^ p ∂ν) '' {P : 𝔄 | φ P = 1}) =
      szegoGeometricMean μ w := by
  rw [sInf_image',
    ← browder_szego_infimum_of_lebesgueDecomposition h𝔄 hμ hw_nonneg hw hsing hν hp]; rfl

/-- **Browder's Abstract Szegő Theorem (Closed Subalgebra)** (Browder 1969, Theorem 2.4.7;
Simon 2005, Theorem 2.5.5): for a closed `ℂ`-subalgebra `𝔄 ⊆ C(X, ℂ)`, a character `φ` with unique
representing measure `μ`, any finite regular Borel measure `ν` on `X`, and any `0 < p`,
`⨅ P : {P : 𝔄 // φ P = 1}, ∫ x, ‖P x‖ ^ p ∂ν` equals
`szegoGeometricMean μ (fun x ↦ (ν.rnDeriv μ x).toReal)`. -/
theorem browder_szego_infimum_of_isClosed {𝔄 : Subalgebra ℂ C(X, ℂ)}
    (h𝔄 : IsClosed (𝔄 : Set C(X, ℂ))) {φ : 𝔄 →ₐ[ℂ] ℂ} {μ ν : Measure X}
    (hμ : HasUniqueRepresentingMeasure φ μ) [IsFiniteMeasure ν] [ν.Regular] {p : ℝ} (hp : 0 < p) :
    (⨅ (P : {P : 𝔄 // φ P = 1}), ∫ x, ‖(P.1 : C(X, ℂ)) x‖ ^ p ∂ν) =
      szegoGeometricMean μ (fun x ↦ (ν.rnDeriv μ x).toReal) := by
  have := hμ.isRepresentingMeasure.isProbabilityMeasure
  let w : X → ℝ := fun x ↦ (ν.rnDeriv μ x).toReal
  have hw_nonneg : 0 ≤ᵐ[μ] w := Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg
  have hw_int : Integrable w μ := by
    refine ⟨(ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv ν μ)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hw_nonneg).mpr ?_⟩
    calc ∫⁻ x, ENNReal.ofReal ((ν.rnDeriv μ x).toReal) ∂μ
        ≤ ∫⁻ x, ν.rnDeriv μ x ∂μ := lintegral_mono fun _ ↦ ENNReal.ofReal_toReal_le
      _ = (μ.withDensity (ν.rnDeriv μ)) univ := by
          rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      _ ≤ ν univ := Measure.withDensity_rnDeriv_le ν μ univ
      _ < ⊤ := measure_lt_top ν univ
  have hsing : ν.singularPart μ ⟂ₘ μ := Measure.mutuallySingular_singularPart ν μ
  have hwd : μ.withDensity (fun x ↦ ENNReal.ofReal (w x)) = μ.withDensity (ν.rnDeriv μ) :=
    withDensity_congr_ae ((Measure.rnDeriv_lt_top ν μ).mono fun _ hx ↦ ENNReal.ofReal_toReal hx.ne)
  have hν : ν = μ.withDensity (fun x ↦ ENNReal.ofReal (w x)) + ν.singularPart μ := by
    rw [hwd, Measure.rnDeriv_add_singularPart ν μ]
  exact le_antisymm (browder_szego_upper_bound h𝔄 hμ hw_nonneg hw_int hsing hν hp)
    (browder_szego_lower_bound h𝔄 hμ hw_nonneg hw_int hν hp)

/-- **Browder's Abstract Szegő Theorem** (Browder 1969, Theorem 2.4.7; Simon 2005, Theorem 2.5.5):
for a sup-norm algebra `𝔄 ⊆ C(X, ℂ)`, a character `φ : 𝔄 →ₐ[ℂ] ℂ` with unique representing
probability measure `μ`, any finite regular Borel measure `ν` on `X`, and any `0 < p`,
`⨅ P : {P : 𝔄 // φ P = 1}, ∫ x, ‖P x‖ ^ p ∂ν` equals
`szegoGeometricMean μ (fun x ↦ (ν.rnDeriv μ x).toReal)`. -/
theorem browder_szego_infimum {𝔄 : Subalgebra ℂ C(X, ℂ)} (h𝔄 : IsSupNormAlgebra 𝔄)
    {φ : 𝔄 →ₐ[ℂ] ℂ} {μ ν : Measure X} (hμ : HasUniqueRepresentingMeasure φ μ)
    [IsFiniteMeasure ν] [ν.Regular] {p : ℝ} (hp : 0 < p) :
    (⨅ (P : {P : 𝔄 // φ P = 1}), ∫ x, ‖(P.1 : C(X, ℂ)) x‖ ^ p ∂ν) =
      szegoGeometricMean μ (fun x ↦ (ν.rnDeriv μ x).toReal) :=
  browder_szego_infimum_of_isClosed h𝔄.isClosed hμ hp

/-- Set-infimum formulation of `browder_szego_infimum`. -/
theorem browder_szego_sInf {𝔄 : Subalgebra ℂ C(X, ℂ)} (h𝔄 : IsSupNormAlgebra 𝔄)
    {φ : 𝔄 →ₐ[ℂ] ℂ} {μ ν : Measure X} (hμ : HasUniqueRepresentingMeasure φ μ)
    [IsFiniteMeasure ν] [ν.Regular] {p : ℝ} (hp : 0 < p) :
    sInf ((fun P : 𝔄 ↦ ∫ x, ‖(P : C(X, ℂ)) x‖ ^ p ∂ν) '' {P : 𝔄 | φ P = 1}) =
      szegoGeometricMean μ (fun x ↦ (ν.rnDeriv μ x).toReal) := by
  rw [sInf_image', ← browder_szego_infimum h𝔄 hμ hp]; rfl

end BrowderSzego

section Witnesses

private lemma fourier_one_pow (T : ℝ) (n : ℕ) : (@fourier T 1) ^ n = @fourier T (n : ℤ) := by
  induction n with
  | zero => ext x; simp
  | succ k ih =>
    ext x; rw [pow_succ, mul_apply, ih, Nat.cast_succ, add_comm (k : ℤ) 1, fourier_add, mul_comm]

private lemma integral_fourier_haarAddCircle (T : ℝ) [hT : Fact (0 < T)] (n : ℤ) :
    ∫ x : AddCircle T, @fourier T n x ∂AddCircle.haarAddCircle = if n = 0 then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [hn, ↓reduceIte]
    have hshift := integral_add_right_eq_self (μ := AddCircle.haarAddCircle)
      (fun x : AddCircle T ↦ @fourier T n x) ↑(T / 2 / n)
    have hneg : ∫ x : AddCircle T, @fourier T n (x + ↑(T / 2 / n)) ∂AddCircle.haarAddCircle =
        -∫ x : AddCircle T, @fourier T n x ∂AddCircle.haarAddCircle := by
      simp_rw [fourier_add_half_inv_index hn hT.out]; exact integral_neg _
    have hzero := add_eq_zero_iff_eq_neg.mpr (hshift.symm.trans hneg)
    rw [← two_mul] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left two_ne_zero

private lemma continuous_integral_measure {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (σ : Measure X) [IsFiniteMeasure σ] :
    Continuous (fun f : C(X, ℂ) ↦ ∫ x, f x ∂σ) := by
  refine continuous_iff_continuousAt.mpr fun f ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  have hpos : 0 < σ.real univ + 1 := by positivity
  refine ⟨ε / (σ.real univ + 1), div_pos hε hpos, fun {g} hdist ↦ ?_⟩
  rw [dist_eq_norm, ← integral_sub (integrable_of_continuous g.continuous)
    (integrable_of_continuous f.continuous)]
  calc ‖∫ x, (g x - f x) ∂σ‖
      ≤ ∫ _, ‖g - f‖ ∂σ := (norm_integral_le_integral_norm _).trans
          (integral_mono (integrable_of_continuous (g - f).continuous.norm) (integrable_const _)
            fun x ↦ norm_coe_le_norm (g - f) x)
    _ ≤ (σ.real univ + 1) * ‖g - f‖ := by
        rw [integral_const, smul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < ε := (mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hdist) hpos).trans_eq
        (mul_div_cancel₀ ε hpos.ne')

/-- The *disc subalgebra* `A(𝔻)` realized on the boundary circle `AddCircle T` as the uniform
closure of analytic trigonometric polynomials generated by `fourier 1`. -/
noncomputable def discSubalgebra (T : ℝ) : Subalgebra ℂ C(AddCircle T, ℂ) :=
  (Algebra.adjoin ℂ {@fourier T 1}).topologicalClosure

/-- Definitional expansion of `discSubalgebra`. -/
lemma discSubalgebra_def (T : ℝ) :
    discSubalgebra T = (Algebra.adjoin ℂ {@fourier T 1}).topologicalClosure := by rfl

/-- Nonnegative Fourier modes `fourier (n : ℤ)` belong to `discSubalgebra T`. -/
@[simp]
theorem fourier_natCast_mem_discSubalgebra (T : ℝ) (n : ℕ) :
    @fourier T (n : ℤ) ∈ discSubalgebra T := by
  rw [← fourier_one_pow T n]
  exact pow_mem (Subalgebra.le_topologicalClosure _ (Algebra.self_mem_adjoin_singleton ℂ _)) n

private lemma integral_aeval_fourier_one (T : ℝ) [Fact (0 < T)] (p : Polynomial ℂ) :
    ∫ x : AddCircle T, (Polynomial.aeval (@fourier T 1) p) x ∂AddCircle.haarAddCircle =
      p.eval 0 := by
  refine Polynomial.induction_on' p (fun p q hp hq ↦ ?_) (fun n c ↦ ?_)
  · rw [map_add, Polynomial.eval_add, ← hp, ← hq]
    exact integral_add (integrable_of_continuous (Polynomial.aeval (@fourier T 1) p).continuous)
      (integrable_of_continuous (Polynomial.aeval (@fourier T 1) q).continuous)
  · rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, fourier_one_pow]
    have hfun : (fun x : AddCircle T ↦
        (algebraMap ℂ C(AddCircle T, ℂ) c * @fourier T (n : ℤ)) x) =
        fun x ↦ c * @fourier T (n : ℤ) x := by ext x; simp [Algebra.algebraMap_eq_smul_one]
    rw [hfun, integral_const_mul, integral_fourier_haarAddCircle]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn, zero_pow hn]

private lemma integral_mul_mem_discSubalgebra (T : ℝ) [Fact (0 < T)]
    {f g : C(AddCircle T, ℂ)} (hf : f ∈ discSubalgebra T) (hg : g ∈ discSubalgebra T) :
    ∫ x, (f * g) x ∂AddCircle.haarAddCircle =
      (∫ x, f x ∂AddCircle.haarAddCircle) * ∫ x, g x ∂AddCircle.haarAddCircle := by
  let I : C(AddCircle T, ℂ) → ℂ := fun h ↦ ∫ x, h x ∂AddCircle.haarAddCircle
  have hI_cont : Continuous I := continuous_integral_measure AddCircle.haarAddCircle
  have hadj : ∀ u ∈ Algebra.adjoin ℂ {@fourier T 1}, ∀ v ∈ Algebra.adjoin ℂ {@fourier T 1},
      I (u * v) = I u * I v := by
    intro u hu v hv
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hu hv
    rcases hu with ⟨p, rfl⟩; rcases hv with ⟨q, rfl⟩
    rw [← map_mul]
    exact (integral_aeval_fourier_one T (p * q)).trans
      (Polynomial.eval_mul.trans (congrArg₂ (· * ·)
        (integral_aeval_fourier_one T p).symm (integral_aeval_fourier_one T q).symm))
  have hstep1 : ∀ u ∈ Algebra.adjoin ℂ {@fourier T 1}, ∀ v ∈ discSubalgebra T,
      I (u * v) = I u * I v := fun u hu v hv ↦
    closure_minimal (fun w hw ↦ hadj u hu w hw)
      (isClosed_eq (hI_cont.comp (continuous_const.mul continuous_id))
        (continuous_const.mul hI_cont))
      (by rw [← Subalgebra.topologicalClosure_coe]; exact hv)
  exact closure_minimal (fun u hu ↦ hstep1 u hu g hg)
    (isClosed_eq (hI_cont.comp (continuous_id.mul continuous_const)) (hI_cont.mul continuous_const))
    (by rw [← Subalgebra.topologicalClosure_coe]; exact hf)

/-- Every function in `discSubalgebra T` has vanishing negative Fourier coefficients. -/
theorem integral_mul_fourier_succ_eq_zero_of_mem_discSubalgebra {T : ℝ} [Fact (0 < T)]
    {f : C(AddCircle T, ℂ)} (hf : f ∈ discSubalgebra T) (n : ℕ) :
    ∫ x : AddCircle T, f x * @fourier T (n + 1 : ℤ) x ∂AddCircle.haarAddCircle = 0 := by
  change ∫ x : AddCircle T, (f * @fourier T (n + 1 : ℤ)) x ∂AddCircle.haarAddCircle = 0
  have hm := fourier_natCast_mem_discSubalgebra T (n + 1)
  rw [Nat.cast_succ] at hm
  rw [integral_mul_mem_discSubalgebra T hf hm, integral_fourier_haarAddCircle]
  have hne : (n : ℤ) + 1 ≠ 0 := by omega
  simp [hne]

/-- The disc subalgebra `discSubalgebra T` (`0 < T`) is a sup-norm algebra on `AddCircle T`. -/
theorem isSupNormAlgebra_discSubalgebra (T : ℝ) [hT : Fact (0 < T)] :
    IsSupNormAlgebra (discSubalgebra T) := by
  refine ⟨Subalgebra.isClosed_topologicalClosure _, fun x y hxy ↦ ?_⟩
  refine ⟨@fourier T 1, ⟨@fourier T 1, fourier_natCast_mem_discSubalgebra T 1, rfl⟩, fun heq ↦ ?_⟩
  exact hxy (AddCircle.injective_toCircle hT.out.ne'
    (Circle.ext (by simpa [fourier_one] using heq)))

/-- Origin-evaluation character on `discSubalgebra T` given by Haar integration. -/
noncomputable def discOriginEval (T : ℝ) [Fact (0 < T)] : discSubalgebra T →ₐ[ℂ] ℂ where
  toFun f := ∫ x : AddCircle T, (f : C(AddCircle T, ℂ)) x ∂AddCircle.haarAddCircle
  map_one' := by simp
  map_mul' f g := integral_mul_mem_discSubalgebra T f.2 g.2
  map_zero' := by simp
  map_add' f g := integral_add (integrable_of_continuous f.1.continuous)
    (integrable_of_continuous g.1.continuous)
  commutes' c := by simp [Algebra.algebraMap_eq_smul_one]

/-- Definitional expansion of `discOriginEval`. -/
lemma discOriginEval_def (T : ℝ) [Fact (0 < T)] (f : discSubalgebra T) :
    discOriginEval T f = ∫ x : AddCircle T, (f : C(AddCircle T, ℂ)) x ∂AddCircle.haarAddCircle := by
  rfl

@[simp, grind =]
theorem discOriginEval_apply (T : ℝ) [Fact (0 < T)] (f : discSubalgebra T) :
    discOriginEval T f = ∫ x : AddCircle T, (f : C(AddCircle T, ℂ)) x ∂AddCircle.haarAddCircle := by
  rfl

/-- Normalized Haar measure `AddCircle.haarAddCircle` is the unique representing measure for the
origin character `discOriginEval T` on `discSubalgebra T`. -/
theorem hasUniqueRepresentingMeasure_discOriginEval (T : ℝ) [Fact (0 < T)] :
    HasUniqueRepresentingMeasure (discOriginEval T) AddCircle.haarAddCircle := by
  refine ⟨⟨inferInstance, inferInstance, fun _ ↦ rfl⟩, fun σ hσ ↦ ?_⟩
  have := hσ.isProbabilityMeasure; have := hσ.regular
  have hfourier_nat : ∀ n : ℕ,
      ∫ x, @fourier T (n : ℤ) x ∂σ = ∫ x, @fourier T (n : ℤ) x ∂AddCircle.haarAddCircle :=
    fun n ↦ (hσ.apply_eq_integral ⟨@fourier T (n : ℤ), fourier_natCast_mem_discSubalgebra T n⟩).symm
  have hfourier_int : ∀ k : ℤ,
      ∫ x, @fourier T k x ∂σ = ∫ x, @fourier T k x ∂AddCircle.haarAddCircle := fun k ↦ by
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · exact hfourier_nat n
    · have hconj := congrArg (starRingEnd ℂ) (hfourier_nat n)
      simp_rw [← integral_conj, ← fourier_neg] at hconj; exact hconj
  have hspan : ∀ g ∈ (@fourierSubalgebra T).toSubalgebra,
      ∫ x, g x ∂σ = ∫ x, g x ∂AddCircle.haarAddCircle := by
    intro g hg
    change g ∈ (@fourierSubalgebra T).toSubalgebra.toSubmodule at hg
    rw [fourierSubalgebra_coe] at hg
    refine Submodule.span_induction (fun _ ⟨k, hk⟩ ↦ hk ▸ hfourier_int k) (by simp)
      (fun u v _ _ hu hv ↦ ?_) (fun c u _ hu ↦ ?_) hg
    · rw [coe_add, Pi.add_def, integral_add (integrable_of_continuous u.continuous)
        (integrable_of_continuous v.continuous),
        integral_add (integrable_of_continuous u.continuous)
          (integrable_of_continuous v.continuous), hu, hv]
    · simp only [coe_smul, Pi.smul_apply, smul_eq_mul, integral_const_mul, hu]
  have hall : ∀ g : C(AddCircle T, ℂ),
      ∫ x, g x ∂σ = ∫ x, g x ∂AddCircle.haarAddCircle := fun g ↦ by
    have hcl_top : closure ((@fourierSubalgebra T : Set C(AddCircle T, ℂ))) = univ := by
      rw [← StarSubalgebra.topologicalClosure_coe, fourierSubalgebra_closure_eq_top]; rfl
    exact closure_minimal (s := (@fourierSubalgebra T : Set C(AddCircle T, ℂ)))
      (fun h hh ↦ hspan h hh)
      (isClosed_eq (continuous_integral_measure σ)
        (continuous_integral_measure AddCircle.haarAddCircle))
      (by rw [hcl_top]; trivial)
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  let g : C(AddCircle T, ℂ) := ⟨fun x ↦ (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hre₁ := Complex.reCLM.integral_comp_comm (μ := σ) (integrable_of_continuous g.continuous)
  have hre₂ := Complex.reCLM.integral_comp_comm (μ := AddCircle.haarAddCircle)
    (integrable_of_continuous g.continuous)
  simpa [g] using hre₁.trans ((congrArg Complex.reCLM (hall g)).trans hre₂.symm)

/-- Classical Szegő infimum theorem on `AddCircle T` recovered as an instance of
`browder_szego_infimum` on `discSubalgebra T`. -/
theorem szego_infimum_discSubalgebra (T : ℝ) [Fact (0 < T)] (ν : Measure (AddCircle T))
    [IsFiniteMeasure ν] [ν.Regular] {p : ℝ} (hp : 0 < p) :
    (⨅ (P : {P : discSubalgebra T // discOriginEval T P = 1}),
      ∫ x, ‖(P.1 : C(AddCircle T, ℂ)) x‖ ^ p ∂ν) =
      szegoGeometricMean AddCircle.haarAddCircle
        (fun x ↦ (ν.rnDeriv AddCircle.haarAddCircle x).toReal) :=
  browder_szego_infimum (isSupNormAlgebra_discSubalgebra T)
    (hasUniqueRepresentingMeasure_discOriginEval T) hp

/-- **Non-Uniqueness and Sharpness on the Bidisc Distinguished Boundary**: on the 2-torus
`AddCircle 1 × AddCircle 1`, the bidisc algebra admits a character `φ` with two distinct
representing measures `μ₁ ≠ μ₂` (`μ₂ ⟂ₘ μ₁`), and Browder's Szegő formula fails strictly when
uniqueness of the representing measure is omitted. -/
theorem exists_isSupNormAlgebra_not_hasUniqueRepresentingMeasure_and_szego_ne :
    ∃ (𝔄 : Subalgebra ℂ C(AddCircle (1 : ℝ) × AddCircle (1 : ℝ), ℂ)) (φ : 𝔄 →ₐ[ℂ] ℂ)
      (μ₁ μ₂ : Measure (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))),
      IsSupNormAlgebra 𝔄 ∧ IsRepresentingMeasure φ μ₁ ∧ IsRepresentingMeasure φ μ₂ ∧
        μ₁ ≠ μ₂ ∧ ¬ HasUniqueRepresentingMeasure φ μ₁ ∧
        (⨅ (P : {P : 𝔄 // φ P = 1}),
          ∫ x, ‖(P.1 : C(AddCircle (1 : ℝ) × AddCircle (1 : ℝ), ℂ)) x‖ ^ (2 : ℝ) ∂μ₂) ≠
          szegoGeometricMean μ₁ (fun x ↦ (μ₂.rnDeriv μ₁ x).toReal) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let X₂ := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)
  let z₁ : C(X₂, ℂ) := ⟨fun p ↦ @fourier 1 1 p.1, (@fourier 1 1).continuous.comp continuous_fst⟩
  let z₂ : C(X₂, ℂ) := ⟨fun p ↦ @fourier 1 1 p.2, (@fourier 1 1).continuous.comp continuous_snd⟩
  let 𝔄 : Subalgebra ℂ C(X₂, ℂ) := (Algebra.adjoin ℂ ({z₁, z₂} : Set _)).topologicalClosure
  have hz₁_mem : z₁ ∈ 𝔄 := Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin (by simp))
  have hz₂_mem : z₂ ∈ 𝔄 := Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin (by simp))
  have hsup : IsSupNormAlgebra 𝔄 := by
    refine ⟨Subalgebra.isClosed_topologicalClosure _, fun p q hpq ↦ ?_⟩
    rcases not_and_or.mp (Prod.ext_iff.not.mp hpq) with h1 | h2
    · exact ⟨z₁, ⟨z₁, hz₁_mem, rfl⟩, fun heq ↦ h1 (AddCircle.injective_toCircle one_ne_zero
        (Circle.ext (by simpa [z₁, fourier_one] using heq)))⟩
    · exact ⟨z₂, ⟨z₂, hz₂_mem, rfl⟩, fun heq ↦ h2 (AddCircle.injective_toCircle one_ne_zero
        (Circle.ext (by simpa [z₂, fourier_one] using heq)))⟩
  let c : AddCircle (1 : ℝ) := ↑((1 : ℝ) / 2 / (1 : ℤ))
  have hc_ne : c ≠ 0 := fun hc ↦ by
    have h := fourier_add_half_inv_index (T := 1) one_ne_zero zero_lt_one 0
    change @fourier 1 1 (0 + c) = -@fourier 1 1 0 at h
    rw [hc, add_zero] at h; simp at h; norm_num at h
  let γ₁ : C(AddCircle (1 : ℝ), X₂) := ⟨fun t ↦ (t, t), continuous_id.prodMk continuous_id⟩
  let γ₂ : C(AddCircle (1 : ℝ), X₂) :=
    ⟨fun t ↦ (t, t + c), continuous_id.prodMk (continuous_id.add continuous_const)⟩
  let r₁ := (compStarAlgHom' ℂ ℂ γ₁).toAlgHom; let r₂ := (compStarAlgHom' ℂ ℂ γ₂).toAlgHom
  have hr_cont : ∀ γ : C(AddCircle (1 : ℝ), X₂), Continuous (compStarAlgHom' ℂ ℂ γ) := fun γ ↦
    continuous_iff_continuousAt.mpr fun f ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun {g} hd ↦ by
        rw [dist_eq_norm] at hd ⊢
        exact ((norm_le _ (norm_nonneg (g - f))).mpr fun t ↦
          norm_coe_le_norm (g - f) (γ t)).trans_lt hd⟩
  have hr₁_z : r₁ z₁ = @fourier 1 1 ∧ r₁ z₂ = @fourier 1 1 := ⟨by ext; rfl, by ext; rfl⟩
  have hr₂_z : r₂ z₁ = @fourier 1 1 ∧ r₂ z₂ = -@fourier 1 1 :=
    ⟨by ext; rfl, ext fun t ↦ fourier_add_half_inv_index (T := 1) one_ne_zero zero_lt_one t⟩
  have hcomap : ∀ γ : C(AddCircle (1 : ℝ), X₂),
      (compStarAlgHom' ℂ ℂ γ).toAlgHom z₁ ∈ discSubalgebra 1 →
      (compStarAlgHom' ℂ ℂ γ).toAlgHom z₂ ∈ discSubalgebra 1 →
      𝔄 ≤ (discSubalgebra 1).comap (compStarAlgHom' ℂ ℂ γ).toAlgHom := fun γ hz1 hz2 ↦ by
    refine Subalgebra.topologicalClosure_minimal (Algebra.adjoin_le ?_)
      ((Subalgebra.isClosed_topologicalClosure _).preimage (hr_cont γ))
    rintro _ (rfl | rfl) <;> assumption
  have h𝔄₁ : 𝔄 ≤ (discSubalgebra 1).comap r₁ := hcomap γ₁
    (hr₁_z.1.symm ▸ fourier_natCast_mem_discSubalgebra 1 1)
    (hr₁_z.2.symm ▸ fourier_natCast_mem_discSubalgebra 1 1)
  have h𝔄₂ : 𝔄 ≤ (discSubalgebra 1).comap r₂ := hcomap γ₂
    (hr₂_z.1.symm ▸ fourier_natCast_mem_discSubalgebra 1 1)
    (hr₂_z.2.symm ▸ neg_mem (fourier_natCast_mem_discSubalgebra 1 1))
  let φ : 𝔄 →ₐ[ℂ] ℂ :=
    { toFun f := ∫ t, f.1 (γ₁ t) ∂AddCircle.haarAddCircle
      map_one' := by simp
      map_mul' f g := integral_mul_mem_discSubalgebra 1 (h𝔄₁ f.2) (h𝔄₁ g.2)
      map_zero' := by simp
      map_add' f g := integral_add (integrable_of_continuous (f.1.continuous.comp γ₁.continuous))
        (integrable_of_continuous (g.1.continuous.comp γ₁.continuous))
      commutes' a := by simp [Algebra.algebraMap_eq_smul_one] }
  let I₁ : C(X₂, ℂ) → ℂ := fun f ↦ ∫ t, f (γ₁ t) ∂AddCircle.haarAddCircle
  let I₂ : C(X₂, ℂ) → ℂ := fun f ↦ ∫ t, f (γ₂ t) ∂AddCircle.haarAddCircle
  have hI_eq_adj : (Algebra.adjoin ℂ ({z₁, z₂} : Set _) : Set _) ⊆ {f | I₂ f = I₁ f} := by
    refine fun f hf ↦ Algebra.adjoin_induction ?_ ?_ ?_ ?_ hf
    · rintro _ (rfl | rfl); · rfl
      have h0 := integral_fourier_haarAddCircle 1 1
      have h1 : I₁ z₂ = 0 := by simpa [I₁, z₂, γ₁] using h0
      have h2 : I₂ z₂ = 0 := by
        change ∫ t, (r₂ z₂) t ∂AddCircle.haarAddCircle = 0
        rw [hr₂_z.2]; simp_rw [neg_apply, integral_neg]; simpa using h0
      exact h2.trans h1.symm
    · intro a; simp [I₁, I₂, Algebra.algebraMap_eq_smul_one]
    · intro u v _ _ ihu ihv
      have h₂ : ∫ t, (u (γ₂ t) + v (γ₂ t)) ∂AddCircle.haarAddCircle = I₂ u + I₂ v :=
        integral_add (integrable_of_continuous (u.continuous.comp γ₂.continuous))
          (integrable_of_continuous (v.continuous.comp γ₂.continuous))
      have h₁ : ∫ t, (u (γ₁ t) + v (γ₁ t)) ∂AddCircle.haarAddCircle = I₁ u + I₁ v :=
        integral_add (integrable_of_continuous (u.continuous.comp γ₁.continuous))
          (integrable_of_continuous (v.continuous.comp γ₁.continuous))
      exact h₂.trans ((congrArg₂ (· + ·) ihu ihv).trans h₁.symm)
    · intro u v hu hv ihu ihv
      have hu₁ : u ∈ 𝔄 := Subalgebra.le_topologicalClosure _ hu
      have hv₁ : v ∈ 𝔄 := Subalgebra.le_topologicalClosure _ hv
      exact (integral_mul_mem_discSubalgebra 1 (h𝔄₂ hu₁) (h𝔄₂ hv₁)).trans
        ((congrArg₂ (· * ·) ihu ihv).trans
          (integral_mul_mem_discSubalgebra 1 (h𝔄₁ hu₁) (h𝔄₁ hv₁)).symm)
  have hI_eq : ∀ f ∈ 𝔄, I₂ f = I₁ f := fun f hf ↦
    closure_minimal hI_eq_adj
      (isClosed_eq ((continuous_integral_measure AddCircle.haarAddCircle).comp (hr_cont γ₂))
        ((continuous_integral_measure AddCircle.haarAddCircle).comp (hr_cont γ₁)))
      (by rw [← Subalgebra.topologicalClosure_coe]; exact hf)
  let μ₁ := Measure.map γ₁ AddCircle.haarAddCircle; let μ₂ := Measure.map γ₂ AddCircle.haarAddCircle
  have hprob : ∀ γ : C(AddCircle (1 : ℝ), X₂),
      IsProbabilityMeasure (Measure.map γ AddCircle.haarAddCircle) := fun γ ↦
    ⟨by rw [Measure.map_apply γ.continuous.measurable .univ, preimage_univ, measure_univ]⟩
  have hμ₁_rep : IsRepresentingMeasure φ μ₁ := ⟨hprob γ₁, inferInstance, fun f ↦
    (integral_map γ₁.continuous.aemeasurable f.1.continuous.aestronglyMeasurable).symm⟩
  have hμ₂_rep : IsRepresentingMeasure φ μ₂ := ⟨hprob γ₂, inferInstance, fun f ↦
    (hI_eq f.1 f.2).symm.trans
      (integral_map γ₂.continuous.aemeasurable f.1.continuous.aestronglyMeasurable).symm⟩
  let Δ : Set X₂ := {p | p.1 = p.2}
  have hΔ_meas : MeasurableSet Δ := (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hpre₁ : γ₁ ⁻¹' Δ = univ := eq_univ_of_forall fun _ ↦ rfl
  have hpre₂ : γ₂ ⁻¹' Δ = ∅ := eq_empty_of_forall_notMem fun t (ht : t = t + c) ↦
    hc_ne (by simpa using congrArg (-t + ·) ht.symm)
  have hμ₁_Δ : μ₁ Δ = 1 := by
    rw [Measure.map_apply γ₁.continuous.measurable hΔ_meas, hpre₁, measure_univ]
  have hμ₁_Δc : μ₁ Δᶜ = 0 := by
    rw [Measure.map_apply γ₁.continuous.measurable hΔ_meas.compl, preimage_compl, hpre₁, compl_univ,
      measure_empty]
  have hμ₂_Δ : μ₂ Δ = 0 := by
    rw [Measure.map_apply γ₂.continuous.measurable hΔ_meas, hpre₂, measure_empty]
  have hμ_ne : μ₁ ≠ μ₂ := fun h ↦ zero_ne_one (hμ₂_Δ.symm.trans (h ▸ hμ₁_Δ))
  have hsing : μ₂ ⟂ₘ μ₁ := ⟨Δ, hΔ_meas, hμ₂_Δ, hμ₁_Δc⟩
  have hrn_ae : (fun x ↦ (μ₂.rnDeriv μ₁ x).toReal) =ᵐ[μ₁] (fun _ : X₂ ↦ (0 : ℝ)) :=
    ((Measure.rnDeriv_eq_zero μ₂ μ₁).mpr hsing).mono fun _ hx ↦ by simp [hx]
  have hgm_zero : szegoGeometricMean μ₁ (fun x ↦ (μ₂.rnDeriv μ₁ x).toReal) = 0 := by
    rw [szegoGeometricMean_congr_ae hrn_ae]
    by_contra hne
    obtain ⟨hae, -⟩ := (szegoGeometricMean_pos_iff_integrable_log (integrable_zero X₂ ℝ μ₁)
      (Eventually.of_forall fun _ ↦ le_rfl)).mp
      (lt_of_le_of_ne (szegoGeometricMean_nonneg _ _) (Ne.symm hne))
    rcases hae.exists with ⟨_, hx⟩; exact lt_irrefl (0 : ℝ) hx
  have hinf_ge : (1 : ℝ) ≤
      ⨅ (P : {P : 𝔄 // φ P = 1}), ∫ x, ‖(P.1 : C(X₂, ℂ)) x‖ ^ (2 : ℝ) ∂μ₂ := by
    have : Nonempty {P : 𝔄 // φ P = 1} := ⟨⟨1, map_one φ⟩⟩
    refine le_ciInf fun P ↦ ?_
    have h1 : (1 : ℝ) ≤ ∫ x, ‖(P.1 : C(X₂, ℂ)) x‖ ∂μ₂ := by
      calc (1 : ℝ) = ‖φ P.1‖ := by rw [P.2, norm_one]
        _ = ‖∫ x, (P.1 : C(X₂, ℂ)) x ∂μ₂‖ := by rw [hμ₂_rep.apply_eq_integral P.1]
        _ ≤ ∫ x, ‖(P.1 : C(X₂, ℂ)) x‖ ∂μ₂ := norm_integral_le_integral_norm _
    have hnorm_int := integrable_of_continuous (μ := μ₂) (P.1 : C(X₂, ℂ)).continuous.norm
    have hsq_cont : Continuous fun x ↦ ‖(P.1 : C(X₂, ℂ)) x‖ ^ (2 : ℝ) := by
      rw [show (fun x ↦ ‖(P.1 : C(X₂, ℂ)) x‖ ^ (2 : ℝ)) = fun x ↦ ‖(P.1 : C(X₂, ℂ)) x‖ ^ 2
        from funext fun _ ↦ Real.rpow_two _]
      exact (continuous_pow 2).comp (P.1 : C(X₂, ℂ)).continuous.norm
    have hlin_le : ∫ x, (2 * ‖(P.1 : C(X₂, ℂ)) x‖ - 1) ∂μ₂ ≤
        ∫ x, ‖(P.1 : C(X₂, ℂ)) x‖ ^ (2 : ℝ) ∂μ₂ :=
      integral_mono ((hnorm_int.const_mul 2).sub (integrable_const 1))
        (integrable_of_continuous hsq_cont) fun x ↦ by
          rw [Real.rpow_two]; nlinarith [sq_nonneg (‖(P.1 : C(X₂, ℂ)) x‖ - 1)]
    rw [integral_sub (hnorm_int.const_mul 2) (integrable_const 1), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hlin_le
    linarith
  refine ⟨𝔄, φ, μ₁, μ₂, hsup, hμ₁_rep, hμ₂_rep, hμ_ne,
    fun h ↦ hμ_ne (h.eq_of_isRepresentingMeasure hμ₂_rep).symm, ?_⟩
  rw [hgm_zero]; linarith

end Witnesses

end ContinuousMap
