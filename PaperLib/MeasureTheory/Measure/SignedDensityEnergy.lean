module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
public import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.VectorMeasure.Uniqueness
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Varying-Reference L² Radon–Nikodym Density Energy for Signed Measures

Develops the compactly supported continuous-function pairing `signedMeasureIntegral` and the
squared `L²` Radon–Nikodym density energy `sqSignedDensityEnergy` of a signed measure `μ` with
respect to a positive reference measure `η`, establishes the Legendre–Fenchel variational formula
over `C_c(α, ℝ)`, proves joint vague lower semicontinuity and limit absolute continuity under
varying reference measures (the `p = 2` case of Ambrosio–Fusco–Pallara Theorem 2.34), and gives
concrete positive and negative witnesses on `ℝ`.

## Main declarations

- **Compactly supported pairing**: `MeasureTheory.signedMeasureIntegral`,
  `MeasureTheory.signedMeasureIntegral_def`, `MeasureTheory.signedMeasureIntegral_eq_integral_mul`,
  `MeasureTheory.signedMeasureIntegral_withDensityᵥ`,
  `MeasureTheory.abs_signedMeasureIntegral_le_of_memLp`.
- **Squared `L²` density energy**: `MeasureTheory.sqSignedDensityEnergy`,
  `MeasureTheory.sqSignedDensityEnergy_def`, `MeasureTheory.sqSignedDensityEnergy_eq_lintegral`,
  `MeasureTheory.sqSignedDensityEnergy_of_not_ac`,
  `MeasureTheory.absolutelyContinuous_of_sqSignedDensityEnergy_lt_top`,
  `MeasureTheory.memLp_rnDeriv_of_sqSignedDensityEnergy_lt_top`,
  `MeasureTheory.sqSignedDensityEnergy_eq_ofReal_integral_sq`,
  `MeasureTheory.sqSignedDensityEnergy_withDensityᵥ`.
- **Variational duality & varying-reference vague LSC**:
  `MeasureTheory.ofReal_dual_le_sqSignedDensityEnergy`,
  `MeasureTheory.sqSignedDensityEnergy_eq_iSup_compactlySupported`,
  `MeasureTheory.sqSignedDensityEnergy_le_liminf_of_vague_tendsto`,
  `MeasureTheory.absolutelyContinuous_and_sqSignedDensityEnergy_le_liminf_of_vague_tendsto`,
  `MeasureTheory.absolutelyContinuous_and_sqSignedDensityEnergy_le_liminf_of_liminf_lt_top`,
  `MeasureTheory.absolutelyContinuous_and_sqSignedDensityEnergy_le_liminf_of_iSup_lt_top`,
  `MeasureTheory.absolutelyContinuous_and_integral_sq_rnDeriv_le_liminf`.
- **Witnesses on `ℝ`**: `MeasureTheory.exists_vague_tendsto_signedDensityEnergy_witness`,
  `MeasureTheory.exists_vague_tendsto_not_ac_of_sqSignedDensityEnergy_eq_top`.
-/

@[expose] public section

noncomputable section

open Filter Set TopologicalSpace
open scoped ENNReal NNReal CompactlySupported Topology InnerProductSpace

namespace MeasureTheory

/-! ### 1. Compactly supported continuous pairing against signed measures -/

section SignedMeasureIntegral

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α]

/-- Pairing of a signed measure `μ` with a compactly supported continuous function `f : C_c(α, ℝ)`
defined via the Jordan decomposition `μ = μ⁺ - μ⁻`. -/
def signedMeasureIntegral (μ : SignedMeasure α) (f : C_c(α, ℝ)) : ℝ :=
  ∫ x, f x ∂μ.toJordanDecomposition.posPart - ∫ x, f x ∂μ.toJordanDecomposition.negPart

theorem signedMeasureIntegral_def (μ : SignedMeasure α) (f : C_c(α, ℝ)) :
    signedMeasureIntegral μ f =
      ∫ x, f x ∂μ.toJordanDecomposition.posPart - ∫ x, f x ∂μ.toJordanDecomposition.negPart :=
  rfl

@[simp]
theorem signedMeasureIntegral_zero (f : C_c(α, ℝ)) :
    signedMeasureIntegral (0 : SignedMeasure α) f = 0 := by
  simp [signedMeasureIntegral_def, SignedMeasure.toJordanDecomposition_zero]

@[simp]
theorem signedMeasureIntegral_neg (μ : SignedMeasure α) (f : C_c(α, ℝ)) :
    signedMeasureIntegral (-μ) f = -signedMeasureIntegral μ f := by
  simp [signedMeasureIntegral_def, SignedMeasure.toJordanDecomposition_neg]

@[simp]
theorem signedMeasureIntegral_zero_fun (μ : SignedMeasure α) :
    signedMeasureIntegral μ 0 = 0 := by
  simp [signedMeasureIntegral_def]

@[simp]
theorem signedMeasureIntegral_neg_fun (μ : SignedMeasure α) (f : C_c(α, ℝ)) :
    signedMeasureIntegral μ (-f) = -signedMeasureIntegral μ f := by
  simp only [signedMeasureIntegral_def, CompactlySupportedContinuousMap.coe_neg, Pi.neg_apply,
    integral_neg]
  ring

@[simp]
theorem signedMeasureIntegral_smul_fun (μ : SignedMeasure α) (c : ℝ) (f : C_c(α, ℝ)) :
    signedMeasureIntegral μ (c • f) = c * signedMeasureIntegral μ f := by
  simp only [signedMeasureIntegral_def, CompactlySupportedContinuousMap.coe_smul, Pi.smul_apply,
    smul_eq_mul, integral_const_mul]
  ring

@[simp]
theorem signedMeasureIntegral_toSignedMeasure (ρ : Measure α) [IsFiniteMeasure ρ]
    (f : C_c(α, ℝ)) :
    signedMeasureIntegral ρ.toSignedMeasure f = ∫ x, f x ∂ρ := by
  have hjd : ρ.toSignedMeasure.toJordanDecomposition =
      ⟨ρ, 0, Measure.MutuallySingular.zero_right⟩ :=
    SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
  simp [signedMeasureIntegral_def, hjd]

section OpensMeasurable

variable [OpensMeasurableSpace α]

/-- `signedMeasureIntegral μ f` agrees with the vector-measure integral
`∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℝ; μ]`. -/
theorem signedMeasureIntegral_eq_integral_mul (μ : SignedMeasure α) (f : C_c(α, ℝ)) :
    signedMeasureIntegral μ f = ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℝ; μ] := by
  rw [signedMeasureIntegral_def,
    ← VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart _ f.integrable]

@[simp]
theorem signedMeasureIntegral_add (μ ν : SignedMeasure α) (f : C_c(α, ℝ)) :
    signedMeasureIntegral (μ + ν) f =
      signedMeasureIntegral μ f + signedMeasureIntegral ν f := by
  rw [signedMeasureIntegral_eq_integral_mul,
    VectorMeasure.integral_add_vectorMeasure f.integrable f.integrable,
    ← signedMeasureIntegral_eq_integral_mul, ← signedMeasureIntegral_eq_integral_mul]

@[simp]
theorem signedMeasureIntegral_sub (μ ν : SignedMeasure α) (f : C_c(α, ℝ)) :
    signedMeasureIntegral (μ - ν) f =
      signedMeasureIntegral μ f - signedMeasureIntegral ν f := by
  rw [signedMeasureIntegral_eq_integral_mul,
    VectorMeasure.integral_sub_vectorMeasure f.integrable f.integrable,
    ← signedMeasureIntegral_eq_integral_mul, ← signedMeasureIntegral_eq_integral_mul]

@[simp]
theorem signedMeasureIntegral_smul (c : ℝ) (μ : SignedMeasure α) (f : C_c(α, ℝ)) :
    signedMeasureIntegral (c • μ) f = c * signedMeasureIntegral μ f := by
  rw [signedMeasureIntegral_eq_integral_mul, VectorMeasure.integral_smul_vectorMeasure_mul,
    ← signedMeasureIntegral_eq_integral_mul]

@[simp]
theorem signedMeasureIntegral_add_fun (μ : SignedMeasure α) (f g : C_c(α, ℝ)) :
    signedMeasureIntegral μ (f + g) =
      signedMeasureIntegral μ f + signedMeasureIntegral μ g := by
  simp only [signedMeasureIntegral_def, CompactlySupportedContinuousMap.coe_add, Pi.add_apply]
  rw [integral_add f.integrable g.integrable, integral_add f.integrable g.integrable]
  ring

@[simp]
theorem signedMeasureIntegral_sub_fun (μ : SignedMeasure α) (f g : C_c(α, ℝ)) :
    signedMeasureIntegral μ (f - g) =
      signedMeasureIntegral μ f - signedMeasureIntegral μ g := by
  simp only [signedMeasureIntegral_def, CompactlySupportedContinuousMap.coe_sub, Pi.sub_apply]
  rw [integral_sub f.integrable g.integrable, integral_sub f.integrable g.integrable]
  ring

/-- Integration against `η.withDensityᵥ g` reduces to Bochner integration against `η`. -/
theorem signedMeasureIntegral_measure_withDensityᵥ {η : Measure α} {g : α → ℝ}
    (hg : Integrable g η) (f : C_c(α, ℝ)) :
    signedMeasureIntegral (η.withDensityᵥ g) f = ∫ x, f x * g x ∂η := by
  rw [signedMeasureIntegral_eq_integral_mul, VectorMeasure.integral_mul_withDensityᵥ hg]

/-- If `μ ≪ᵥ η.toENNRealVectorMeasure`, then `signedMeasureIntegral μ f` equals the Bochner
integral `∫ x, f x * μ.rnDeriv η x ∂η`. -/
theorem signedMeasureIntegral_withDensityᵥ {μ : SignedMeasure α} {η : Measure α} [SigmaFinite η]
    (hac : μ ≪ᵥ η.toENNRealVectorMeasure) (f : C_c(α, ℝ)) :
    signedMeasureIntegral μ f = ∫ x, f x * μ.rnDeriv η x ∂η := by
  have heq : η.withDensityᵥ (μ.rnDeriv η) = μ :=
    (SignedMeasure.absolutelyContinuous_iff_withDensityᵥ_rnDeriv_eq μ η).mp hac
  conv_lhs => rw [← heq]
  exact signedMeasureIntegral_measure_withDensityᵥ (SignedMeasure.integrable_rnDeriv μ η) f

/-- Cauchy–Schwarz bound for `signedMeasureIntegral` when `μ ≪ᵥ η.toENNRealVectorMeasure` and
`μ.rnDeriv η ∈ L²(η)`. -/
theorem abs_signedMeasureIntegral_le_of_memLp {μ : SignedMeasure α} {η : Measure α}
    [SigmaFinite η] [IsFiniteMeasureOnCompacts η]
    (hac : μ ≪ᵥ η.toENNRealVectorMeasure) (hmem : MemLp (μ.rnDeriv η) 2 η)
    (f : C_c(α, ℝ)) :
    |signedMeasureIntegral μ f| ≤
      (∫ x, (f x) ^ 2 ∂η) ^ (1 / 2 : ℝ) * (∫ x, (μ.rnDeriv η x) ^ 2 ∂η) ^ (1 / 2 : ℝ) := by
  rw [signedMeasureIntegral_withDensityᵥ hac f]
  have hf_mem : MemLp (f : α → ℝ) (ENNReal.ofReal 2) η := by
    simpa using
      (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport : MemLp (f : α → ℝ) 2 η)
  have hrn_mem : MemLp (μ.rnDeriv η) (ENNReal.ofReal 2) η := by
    simpa using hmem
  have hconj : (2 : ℝ).HolderConjugate 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hholder := integral_mul_norm_le_Lp_mul_Lq hconj hf_mem hrn_mem
  have hnorm_eq :
      ∫ x, ‖f x‖ * ‖μ.rnDeriv η x‖ ∂η = ∫ x, |f x * μ.rnDeriv η x| ∂η := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  have hf_sq : (∫ x, ‖f x‖ ^ (2 : ℝ) ∂η) = ∫ x, (f x) ^ 2 ∂η := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← Nat.cast_two (R := ℝ), Real.rpow_natCast, Real.norm_eq_abs, sq_abs]
  have hrn_sq : (∫ x, ‖μ.rnDeriv η x‖ ^ (2 : ℝ) ∂η) = ∫ x, (μ.rnDeriv η x) ^ 2 ∂η := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← Nat.cast_two (R := ℝ), Real.rpow_natCast, Real.norm_eq_abs, sq_abs]
  rw [hnorm_eq, hf_sq, hrn_sq] at hholder
  exact abs_integral_le_integral_abs.trans hholder

end OpensMeasurable

end SignedMeasureIntegral

/-! ### 2. Squared L² Radon–Nikodym density energy for signed measures -/

section SqSignedDensityEnergy

variable {α : Type*} [MeasurableSpace α]

/-- The squared `L²` Radon–Nikodym density energy `∫⁻ x, ‖μ.rnDeriv η x‖ₑ ^ 2 ∂η` when
`μ ≪ᵥ η.toENNRealVectorMeasure`, and `⊤` otherwise. -/
def sqSignedDensityEnergy (μ : SignedMeasure α) (η : Measure α) : ℝ≥0∞ :=
  @ite _ (μ ≪ᵥ η.toENNRealVectorMeasure) (Classical.propDecidable _)
    (∫⁻ x, ‖μ.rnDeriv η x‖ₑ ^ 2 ∂η) ⊤

theorem sqSignedDensityEnergy_def (μ : SignedMeasure α) (η : Measure α) :
    sqSignedDensityEnergy μ η =
      @ite _ (μ ≪ᵥ η.toENNRealVectorMeasure) (Classical.propDecidable _)
        (∫⁻ x, ‖μ.rnDeriv η x‖ₑ ^ 2 ∂η) ⊤ :=
  rfl

@[simp, grind =]
theorem sqSignedDensityEnergy_eq_lintegral {μ : SignedMeasure α} {η : Measure α}
    (h : μ ≪ᵥ η.toENNRealVectorMeasure) :
    sqSignedDensityEnergy μ η = ∫⁻ x, ‖μ.rnDeriv η x‖ₑ ^ 2 ∂η := by
  simp [sqSignedDensityEnergy, h]

@[simp, grind =]
theorem sqSignedDensityEnergy_of_not_ac {μ : SignedMeasure α} {η : Measure α}
    (h : ¬ μ ≪ᵥ η.toENNRealVectorMeasure) :
    sqSignedDensityEnergy μ η = ⊤ := by
  simp [sqSignedDensityEnergy, h]

@[simp]
theorem sqSignedDensityEnergy_zero (η : Measure α) :
    sqSignedDensityEnergy (0 : SignedMeasure α) η = 0 := by
  rw [sqSignedDensityEnergy_eq_lintegral (VectorMeasure.AbsolutelyContinuous.zero _)]
  have hae : (0 : SignedMeasure α).rnDeriv η =ᵐ[η] 0 :=
    (SignedMeasure.eq_rnDeriv 0 0 (integrable_zero _ _ η)
      VectorMeasure.MutuallySingular.zero_left (by simp)).symm
  calc ∫⁻ x, ‖(0 : SignedMeasure α).rnDeriv η x‖ₑ ^ 2 ∂η
      = ∫⁻ _x, (0 : ℝ≥0∞) ∂η :=
        lintegral_congr_ae (hae.mono fun x hx ↦ by simp [hx])
    _ = 0 := by simp

/-- Finiteness of `sqSignedDensityEnergy μ η` implies `μ ≪ᵥ η.toENNRealVectorMeasure`. -/
theorem absolutelyContinuous_of_sqSignedDensityEnergy_lt_top {μ : SignedMeasure α} {η : Measure α}
    (h : sqSignedDensityEnergy μ η < ⊤) : μ ≪ᵥ η.toENNRealVectorMeasure := by
  by_contra hnot
  rw [sqSignedDensityEnergy_of_not_ac hnot] at h
  exact lt_irrefl _ h

/-- Finiteness of `sqSignedDensityEnergy μ η` implies `μ.rnDeriv η ∈ L²(η)`. -/
theorem memLp_rnDeriv_of_sqSignedDensityEnergy_lt_top {μ : SignedMeasure α} {η : Measure α}
    (h : sqSignedDensityEnergy μ η < ⊤) :
    MemLp (μ.rnDeriv η) 2 η := by
  have hac := absolutelyContinuous_of_sqSignedDensityEnergy_lt_top h
  rw [sqSignedDensityEnergy_eq_lintegral hac] at h
  have hmeas : AEStronglyMeasurable (μ.rnDeriv η) η :=
    (μ.measurable_rnDeriv η).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hmeas).mpr ⟨hmeas.pow 2, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) h
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (μ.rnDeriv η x),
    ENNReal.ofReal_pow (abs_nonneg _), Real.eNorm_eq_ofReal_abs]

/-- When `sqSignedDensityEnergy μ η < ⊤`, the energy equals the Bochner integral
`ENNReal.ofReal (∫ x, (μ.rnDeriv η x) ^ 2 ∂η)`. -/
theorem sqSignedDensityEnergy_eq_ofReal_integral_sq {μ : SignedMeasure α} {η : Measure α}
    (h : sqSignedDensityEnergy μ η < ⊤) :
    sqSignedDensityEnergy μ η = ENNReal.ofReal (∫ x, (μ.rnDeriv η x) ^ 2 ∂η) := by
  have hac := absolutelyContinuous_of_sqSignedDensityEnergy_lt_top h
  have hmem := memLp_rnDeriv_of_sqSignedDensityEnergy_lt_top h
  rw [sqSignedDensityEnergy_eq_lintegral hac,
    ofReal_integral_eq_lintegral_ofReal hmem.integrable_sq
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  refine lintegral_congr fun x ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- Squared `L²` density energy of a measure with density `η.withDensityᵥ g` for `g ∈ L¹ ∩ L²`. -/
theorem sqSignedDensityEnergy_withDensityᵥ {η : Measure α} {g : α → ℝ}
    (hg_int : Integrable g η) (hg_mem : MemLp g 2 η) :
    sqSignedDensityEnergy (η.withDensityᵥ g) η = ENNReal.ofReal (∫ x, (g x) ^ 2 ∂η) := by
  have hac : (η.withDensityᵥ g : SignedMeasure α) ≪ᵥ η.toENNRealVectorMeasure :=
    Measure.withDensityᵥ_absolutelyContinuous η g
  have hrn : SignedMeasure.rnDeriv (η.withDensityᵥ g) η =ᵐ[η] g :=
    (SignedMeasure.eq_rnDeriv 0 g hg_int VectorMeasure.MutuallySingular.zero_left
      (zero_add _).symm).symm
  rw [sqSignedDensityEnergy_eq_lintegral hac,
    ofReal_integral_eq_lintegral_ofReal hg_mem.integrable_sq
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  refine lintegral_congr_ae (hrn.mono fun x hx ↦ ?_)
  dsimp only
  rw [hx, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

end SqSignedDensityEnergy

/-! ### 3. Legendre–Fenchel duality and varying-reference vague LSC -/

section VagueLSC

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α]

/-- Elementary Legendre–Fenchel lower bound over `C_c(α, ℝ)`: for any `φ : C_c(α, ℝ)`,
`ENNReal.ofReal (2 * signedMeasureIntegral μ φ - ∫ x, (φ x) ^ 2 ∂η) ≤ sqSignedDensityEnergy μ η`. -/
theorem ofReal_dual_le_sqSignedDensityEnergy [OpensMeasurableSpace α]
    (μ : SignedMeasure α) (η : Measure α) [SigmaFinite η] [IsFiniteMeasureOnCompacts η]
    (φ : C_c(α, ℝ)) :
    ENNReal.ofReal (2 * signedMeasureIntegral μ φ - ∫ x, (φ x) ^ 2 ∂η) ≤
      sqSignedDensityEnergy μ η := by
  by_cases hlt : sqSignedDensityEnergy μ η < ⊤
  · have hac := absolutelyContinuous_of_sqSignedDensityEnergy_lt_top hlt
    have hmem := memLp_rnDeriv_of_sqSignedDensityEnergy_lt_top hlt
    have hφ_mem : MemLp (φ : α → ℝ) 2 η :=
      φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
    have hmul : Integrable (fun x ↦ φ x * μ.rnDeriv η x) η := hφ_mem.integrable_mul hmem
    have hφsq : Integrable (fun x ↦ (φ x) ^ 2) η := hφ_mem.integrable_sq
    have hrnsq : Integrable (fun x ↦ (μ.rnDeriv η x) ^ 2) η := hmem.integrable_sq
    rw [sqSignedDensityEnergy_eq_ofReal_integral_sq hlt]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [signedMeasureIntegral_withDensityᵥ hac φ, ← integral_const_mul,
      ← integral_sub (hmul.const_mul 2) hφsq]
    refine integral_mono ((hmul.const_mul 2).sub hφsq) hrnsq fun x ↦ ?_
    have hsq : 0 ≤ (μ.rnDeriv η x - φ x) ^ 2 := sq_nonneg _
    linarith
  · rw [not_lt, top_le_iff] at hlt
    rw [hlt]
    exact le_top

/-- Legendre–Fenchel variational characterization of `sqSignedDensityEnergy` over `C_c(α, ℝ)` on
a locally compact, second-countable Hausdorff Borel space with finite Borel measure `η`. -/
theorem sqSignedDensityEnergy_eq_iSup_compactlySupported
    [T2Space α] [LocallyCompactSpace α] [SecondCountableTopology α] [BorelSpace α]
    (μ : SignedMeasure α) (η : Measure α) [IsFiniteMeasure η] :
    sqSignedDensityEnergy μ η =
      ⨆ φ : C_c(α, ℝ),
        ENNReal.ofReal (2 * signedMeasureIntegral μ φ - ∫ x, (φ x) ^ 2 ∂η) := by
  set S : ℝ≥0∞ :=
    ⨆ φ : C_c(α, ℝ), ENNReal.ofReal (2 * signedMeasureIntegral μ φ - ∫ x, (φ x) ^ 2 ∂η)
  refine le_antisymm ?_ (iSup_le (ofReal_dual_le_sqSignedDensityEnergy μ η))
  by_cases hS : S = ⊤
  · rw [hS]
    exact le_top
  · set M : ℝ := S.toReal
    have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
    have hdual_le : ∀ φ : C_c(α, ℝ),
        2 * signedMeasureIntegral μ φ - ∫ x, (φ x) ^ 2 ∂η ≤ M := fun φ ↦ by
      have hle :
          ENNReal.ofReal (2 * signedMeasureIntegral μ φ - ∫ x, (φ x) ^ 2 ∂η) ≤ S :=
        le_iSup
          (fun ψ : C_c(α, ℝ) ↦
            ENNReal.ofReal (2 * signedMeasureIntegral μ ψ - ∫ x, (ψ x) ^ 2 ∂η)) φ
      have hto := ENNReal.toReal_mono hS hle
      by_cases hpos : 0 ≤ 2 * signedMeasureIntegral μ φ - ∫ x, (φ x) ^ 2 ∂η
      · rwa [ENNReal.toReal_ofReal hpos] at hto
      · linarith
    let memLpCc : ∀ ψ : C_c(α, ℝ), MemLp (ψ : α → ℝ) 2 η := fun ψ ↦
      (map_continuous ψ).memLp_of_hasCompactSupport ψ.hasCompactSupport
    let ιL : C_c(α, ℝ) →ₗ[ℝ] Lp ℝ 2 η :=
      { toFun := fun φ ↦ (memLpCc φ).toLp (φ : α → ℝ)
        map_add' := fun φ₁ φ₂ ↦ by
          ext1
          filter_upwards [(memLpCc φ₁).coeFn_toLp, (memLpCc φ₂).coeFn_toLp,
            (memLpCc (φ₁ + φ₂)).coeFn_toLp,
            Lp.coeFn_add ((memLpCc φ₁).toLp (φ₁ : α → ℝ))
              ((memLpCc φ₂).toLp (φ₂ : α → ℝ))] with x h₁ h₂ h₁₂ hadd
          rw [h₁₂, hadd, Pi.add_apply, h₁, h₂]
          rfl
        map_smul' := fun c φ ↦ by
          ext1
          filter_upwards [(memLpCc φ).coeFn_toLp, (memLpCc (c • φ)).coeFn_toLp,
            Lp.coeFn_smul c ((memLpCc φ).toLp (φ : α → ℝ))] with x hφ hcφ hsmul
          rw [RingHom.id_apply, hcφ, hsmul, Pi.smul_apply, hφ]
          rfl }
    have hnorm_sq : ∀ φ : C_c(α, ℝ), ‖ιL φ‖ ^ 2 = ∫ x, (φ x) ^ 2 ∂η := fun φ ↦ by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLpCc φ).coeFn_toLp] with x hx
      have hx' : (ιL φ : α → ℝ) x = φ x := hx
      change (ιL φ : α → ℝ) x * (ιL φ : α → ℝ) x = (φ x) ^ 2
      rw [hx', sq]
    have hbound : ∀ φ : C_c(α, ℝ), |signedMeasureIntegral μ φ| ≤ Real.sqrt M * ‖ιL φ‖ := by
      intro φ
      by_cases h0 : ‖ιL φ‖ = 0
      · have hint_sq : ∫ x, (φ x) ^ 2 ∂η = 0 := by rw [← hnorm_sq φ, h0]; norm_num
        have hI0 : signedMeasureIntegral μ φ = 0 := by
          by_contra hne
          let t : ℝ := (M + 1) / signedMeasureIntegral μ φ
          have hst := hdual_le (t • φ)
          have h1 : signedMeasureIntegral μ (t • φ) = t * signedMeasureIntegral μ φ :=
            signedMeasureIntegral_smul_fun μ t φ
          have h2 : ∫ x, ((t • φ) x) ^ 2 ∂η = t ^ 2 * ∫ x, (φ x) ^ 2 ∂η := by
            have heq : (fun x ↦ ((t • φ) x) ^ 2) = fun x ↦ t ^ 2 * (φ x) ^ 2 := by
              ext x
              simp [CompactlySupportedContinuousMap.smul_apply, mul_pow]
            rw [heq, integral_const_mul]
          rw [h1, h2, hint_sq, mul_zero, sub_zero] at hst
          have ht : t * signedMeasureIntegral μ φ = M + 1 := div_mul_cancel₀ (M + 1) hne
          rw [ht] at hst
          linarith
        rw [hI0, h0, abs_zero, mul_zero]
      · have hpos : 0 < ‖ιL φ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        have hquad : ∀ t : ℝ, 2 * t * signedMeasureIntegral μ φ - t ^ 2 * ‖ιL φ‖ ^ 2 ≤ M := by
          intro t
          have hst := hdual_le (t • φ)
          have h1 : signedMeasureIntegral μ (t • φ) = t * signedMeasureIntegral μ φ :=
            signedMeasureIntegral_smul_fun μ t φ
          have h2 : ∫ x, ((t • φ) x) ^ 2 ∂η = t ^ 2 * ∫ x, (φ x) ^ 2 ∂η := by
            have heq : (fun x ↦ ((t • φ) x) ^ 2) = fun x ↦ t ^ 2 * (φ x) ^ 2 := by
              ext x
              simp [CompactlySupportedContinuousMap.smul_apply, mul_pow]
            rw [heq, integral_const_mul]
          rw [h1, h2, ← hnorm_sq φ] at hst
          linarith
        have hspec := hquad (signedMeasureIntegral μ φ / ‖ιL φ‖ ^ 2)
        have hnsq_pos : 0 < ‖ιL φ‖ ^ 2 := sq_pos_of_pos hpos
        have hsq_le : (signedMeasureIntegral μ φ) ^ 2 ≤ M * ‖ιL φ‖ ^ 2 := by
          have hsimp :
              2 * (signedMeasureIntegral μ φ / ‖ιL φ‖ ^ 2) * signedMeasureIntegral μ φ -
                (signedMeasureIntegral μ φ / ‖ιL φ‖ ^ 2) ^ 2 * ‖ιL φ‖ ^ 2 =
              (signedMeasureIntegral μ φ) ^ 2 / ‖ιL φ‖ ^ 2 := by
            field_simp
            ring
          rw [hsimp] at hspec
          exact (div_le_iff₀ hnsq_pos).mp hspec
        have hsqrt := Real.sqrt_le_sqrt hsq_le
        rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hM_nonneg, Real.sqrt_sq (norm_nonneg _)] at hsqrt
        exact hsqrt
    have hη_reg : η.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure η
    have hdense : DenseRange ιL := by
      refine Metric.denseRange_iff.mpr fun u ε hε ↦ ?_
      let δ : ℝ≥0 := ⟨ε / 2, by positivity⟩
      have hδ_pos : (0 : ℝ≥0) < δ := by change (0 : ℝ) < ε / 2; positivity
      have hδ_ne : (δ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hδ_pos.ne'
      obtain ⟨g0, hg0_supp, hg0_norm, hg0_cont, hg0_mem⟩ :=
        (Lp.memLp u).exists_hasCompactSupport_eLpNorm_sub_le (by simp) hδ_ne
      let φ : C_c(α, ℝ) := ⟨⟨g0, hg0_cont⟩, hg0_supp⟩
      refine ⟨φ, ?_⟩
      rw [dist_eq_norm]
      have hed : eLpNorm ((u - ιL φ : Lp ℝ 2 η) : α → ℝ) 2 η ≤ δ := by
        have hae : ((u - ιL φ : Lp ℝ 2 η) : α → ℝ) =ᵐ[η] (u : α → ℝ) - g0 := by
          filter_upwards [Lp.coeFn_sub u (ιL φ), (memLpCc φ).coeFn_toLp] with x h1 h2
          rw [h1, Pi.sub_apply]
          have h2' : (ιL φ : α → ℝ) x = g0 x := h2
          rw [h2']
          rfl
        rw [eLpNorm_congr_ae hae]
        exact hg0_norm
      calc ‖u - ιL φ‖
          = (eLpNorm ((u - ιL φ : Lp ℝ 2 η) : α → ℝ) 2 η).toReal := Lp.norm_def _
        _ ≤ (δ : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.coe_ne_top hed
        _ = ε / 2 := rfl
        _ < ε := half_lt_self hε
    let Iμ : C_c(α, ℝ) →ₗ[ℝ] ℝ :=
      { toFun := signedMeasureIntegral μ
        map_add' := signedMeasureIntegral_add_fun μ
        map_smul' := fun c φ ↦ signedMeasureIntegral_smul_fun μ c φ }
    have hnorm_I : ∀ φ : C_c(α, ℝ), ‖Iμ φ‖ ≤ Real.sqrt M * ‖ιL φ‖ := fun φ ↦ by
      simpa [Iμ, Real.norm_eq_abs] using hbound φ
    let L : Lp ℝ 2 η →L[ℝ] ℝ := Iμ.extendOfNorm ιL
    have hL_apply : ∀ φ : C_c(α, ℝ), L (ιL φ) = signedMeasureIntegral μ φ := fun φ ↦
      LinearMap.extendOfNorm_eq hdense ⟨Real.sqrt M, hnorm_I⟩ φ
    have hL_norm : ‖L‖ ≤ Real.sqrt M :=
      LinearMap.opNorm_extendOfNorm_le hdense (Real.sqrt_nonneg M) hnorm_I
    let g : Lp ℝ 2 η := (InnerProductSpace.toDual ℝ (Lp ℝ 2 η)).symm L
    have hg_norm : ‖g‖ ≤ Real.sqrt M := by simpa [g] using hL_norm
    have hg_inner : ∀ φ : C_c(α, ℝ),
        signedMeasureIntegral μ φ = ∫ x, φ x * (g : α → ℝ) x ∂η := fun φ ↦ by
      rw [← hL_apply φ]
      have hdual : L (ιL φ) = ⟪g, ιL φ⟫_ℝ := by simp [g]
      rw [hdual, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLpCc φ).coeFn_toLp] with x hx
      have hx' : (ιL φ : α → ℝ) x = φ x := hx
      change (ιL φ : α → ℝ) x * (g : α → ℝ) x = φ x * (g : α → ℝ) x
      rw [hx']
    have hg_int : Integrable (g : α → ℝ) η := (Lp.memLp g).integrable (by norm_num)
    let ν : SignedMeasure α := η.withDensityᵥ (g : α → ℝ)
    have hμ_reg : μ.variation.Regular :=
      Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ.variation
    have hν_reg : ν.variation.Regular :=
      Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν.variation
    have hμ_eq : μ = ν := by
      refine VectorMeasure.ext_of_integral_eq_on_compactlySupported fun φ ↦ ?_
      change ∫ᵛ x, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; μ] =
        ∫ᵛ x, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; ν]
      rw [← signedMeasureIntegral_eq_integral_mul, ← signedMeasureIntegral_eq_integral_mul,
        hg_inner φ, signedMeasureIntegral_measure_withDensityᵥ hg_int]
    have hac : μ ≪ᵥ η.toENNRealVectorMeasure :=
      hμ_eq ▸ Measure.withDensityᵥ_absolutelyContinuous η _
    have hrn_eq : μ.rnDeriv η =ᵐ[η] (g : α → ℝ) := by
      rw [hμ_eq]
      exact (SignedMeasure.eq_rnDeriv 0 (g : α → ℝ) hg_int
        VectorMeasure.MutuallySingular.zero_left (zero_add _).symm).symm
    rw [sqSignedDensityEnergy_eq_lintegral hac]
    calc ∫⁻ x, ‖μ.rnDeriv η x‖ₑ ^ 2 ∂η
        = ∫⁻ x, ‖(g : α → ℝ) x‖ₑ ^ 2 ∂η :=
          lintegral_congr_ae (hrn_eq.mono fun x hx ↦ by dsimp only; rw [hx])
      _ = ENNReal.ofReal (∫ x, ((g : α → ℝ) x) ^ 2 ∂η) := by
          rw [ofReal_integral_eq_lintegral_ofReal (Lp.memLp g).integrable_sq
            (Eventually.of_forall fun _ ↦ sq_nonneg _)]
          refine lintegral_congr fun x ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      _ = ENNReal.ofReal (‖g‖ ^ 2) := by
          congr 1
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae (Eventually.of_forall fun x ↦ by simp [sq])
      _ ≤ ENNReal.ofReal M := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc ‖g‖ ^ 2 ≤ (Real.sqrt M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hg_norm 2
            _ = M := Real.sq_sqrt hM_nonneg
      _ = S := ENNReal.ofReal_toReal hS

section MainTheorems

variable [T2Space α] [LocallyCompactSpace α] [SecondCountableTopology α] [BorelSpace α]

/-- **Varying-reference `L²` density energy vague lower semicontinuity**: if `μ n → μ₀` and
`η n → η₀` vaguely against `C_c(α, ℝ)`, then
`sqSignedDensityEnergy μ₀ η₀ ≤ liminf (fun n ↦ sqSignedDensityEnergy (μ n) (η n)) atTop`. -/
theorem sqSignedDensityEnergy_le_liminf_of_vague_tendsto
    {μ : ℕ → SignedMeasure α} {μ₀ : SignedMeasure α}
    {η : ℕ → Measure α} {η₀ : Measure α}
    [IsFiniteMeasure η₀] [∀ n, IsFiniteMeasure (η n)]
    (hμ : ∀ φ : C_c(α, ℝ),
      Tendsto (fun n ↦ signedMeasureIntegral (μ n) φ) atTop (𝓝 (signedMeasureIntegral μ₀ φ)))
    (hη : ∀ φ : C_c(α, ℝ),
      Tendsto (fun n ↦ ∫ x, φ x ∂(η n)) atTop (𝓝 (∫ x, φ x ∂η₀))) :
    sqSignedDensityEnergy μ₀ η₀ ≤
      liminf (fun n ↦ sqSignedDensityEnergy (μ n) (η n)) atTop := by
  rw [sqSignedDensityEnergy_eq_iSup_compactlySupported μ₀ η₀]
  refine iSup_le fun φ ↦ ?_
  have hη_sq :
      Tendsto (fun n ↦ ∫ x, (φ x) ^ 2 ∂(η n)) atTop (𝓝 (∫ x, (φ x) ^ 2 ∂η₀)) := by
    simpa [CompactlySupportedContinuousMap.mul_apply, sq] using hη (φ * φ)
  have hlim :
      Tendsto
        (fun n ↦ ENNReal.ofReal (2 * signedMeasureIntegral (μ n) φ - ∫ x, (φ x) ^ 2 ∂(η n)))
        atTop
        (𝓝 (ENNReal.ofReal (2 * signedMeasureIntegral μ₀ φ - ∫ x, (φ x) ^ 2 ∂η₀))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (((tendsto_const_nhds.mul (hμ φ)).sub hη_sq))
  rw [← hlim.liminf_eq]
  exact liminf_le_liminf
    (Eventually.of_forall fun n ↦ ofReal_dual_le_sqSignedDensityEnergy (μ n) (η n) φ)

/-- **Varying-reference `L²` density energy vague LSC (uniform real bound)**: if `μ n → μ₀` and
`η n → η₀` vaguely against `C_c(α, ℝ)` with uniformly bounded squared `L²` density energy, then
`μ₀ ≪ᵥ η₀.toENNRealVectorMeasure` and
`sqSignedDensityEnergy μ₀ η₀ ≤ liminf (fun n ↦ sqSignedDensityEnergy (μ n) (η n)) atTop`. -/
theorem absolutelyContinuous_and_sqSignedDensityEnergy_le_liminf_of_vague_tendsto
    {μ : ℕ → SignedMeasure α} {μ₀ : SignedMeasure α}
    {η : ℕ → Measure α} {η₀ : Measure α}
    [IsFiniteMeasure η₀] [∀ n, IsFiniteMeasure (η n)]
    (hbdd : ∃ K : ℝ, 0 ≤ K ∧ ∀ n, sqSignedDensityEnergy (μ n) (η n) ≤ ENNReal.ofReal K)
    (hμ : ∀ φ : C_c(α, ℝ),
      Tendsto (fun n ↦ signedMeasureIntegral (μ n) φ) atTop (𝓝 (signedMeasureIntegral μ₀ φ)))
    (hη : ∀ φ : C_c(α, ℝ),
      Tendsto (fun n ↦ ∫ x, φ x ∂(η n)) atTop (𝓝 (∫ x, φ x ∂η₀))) :
    μ₀ ≪ᵥ η₀.toENNRealVectorMeasure ∧
      sqSignedDensityEnergy μ₀ η₀ ≤
        liminf (fun n ↦ sqSignedDensityEnergy (μ n) (η n)) atTop := by
  have hle := sqSignedDensityEnergy_le_liminf_of_vague_tendsto hμ hη
  obtain ⟨K, _, hK⟩ := hbdd
  have hlim_lt : liminf (fun n ↦ sqSignedDensityEnergy (μ n) (η n)) atTop < ⊤ :=
    lt_of_le_of_lt (liminf_le_of_frequently_le' (Eventually.of_forall hK).frequently)
      ENNReal.ofReal_lt_top
  exact ⟨absolutelyContinuous_of_sqSignedDensityEnergy_lt_top (lt_of_le_of_lt hle hlim_lt), hle⟩

/-- **Varying-reference `L²` density energy vague LSC (finite `liminf`)**: if `μ n → μ₀` and
`η n → η₀` vaguely against `C_c(α, ℝ)` and
`liminf (fun n ↦ sqSignedDensityEnergy (μ n) (η n)) atTop < ⊤`, then
`μ₀ ≪ᵥ η₀.toENNRealVectorMeasure` and
`sqSignedDensityEnergy μ₀ η₀ ≤ liminf (fun n ↦ sqSignedDensityEnergy (μ n) (η n)) atTop`. -/
theorem absolutelyContinuous_and_sqSignedDensityEnergy_le_liminf_of_liminf_lt_top
    {μ : ℕ → SignedMeasure α} {μ₀ : SignedMeasure α}
    {η : ℕ → Measure α} {η₀ : Measure α}
    [IsFiniteMeasure η₀] [∀ n, IsFiniteMeasure (η n)]
    (hlim : liminf (fun n ↦ sqSignedDensityEnergy (μ n) (η n)) atTop < ⊤)
    (hμ : ∀ φ : C_c(α, ℝ),
      Tendsto (fun n ↦ signedMeasureIntegral (μ n) φ) atTop (𝓝 (signedMeasureIntegral μ₀ φ)))
    (hη : ∀ φ : C_c(α, ℝ),
      Tendsto (fun n ↦ ∫ x, φ x ∂(η n)) atTop (𝓝 (∫ x, φ x ∂η₀))) :
    μ₀ ≪ᵥ η₀.toENNRealVectorMeasure ∧
      sqSignedDensityEnergy μ₀ η₀ ≤
        liminf (fun n ↦ sqSignedDensityEnergy (μ n) (η n)) atTop := by
  have hle := sqSignedDensityEnergy_le_liminf_of_vague_tendsto hμ hη
  exact ⟨absolutelyContinuous_of_sqSignedDensityEnergy_lt_top (lt_of_le_of_lt hle hlim), hle⟩

/-- **Varying-reference `L²` density energy vague LSC (finite `iSup`)**: if `μ n → μ₀` and
`η n → η₀` vaguely against `C_c(α, ℝ)` and `⨆ n : ℕ, sqSignedDensityEnergy (μ n) (η n) < ⊤`,
then `μ₀ ≪ᵥ η₀.toENNRealVectorMeasure` and
`sqSignedDensityEnergy μ₀ η₀ ≤ liminf (fun n ↦ sqSignedDensityEnergy (μ n) (η n)) atTop`. -/
theorem absolutelyContinuous_and_sqSignedDensityEnergy_le_liminf_of_iSup_lt_top
    {μ : ℕ → SignedMeasure α} {μ₀ : SignedMeasure α}
    {η : ℕ → Measure α} {η₀ : Measure α}
    [IsFiniteMeasure η₀] [∀ n, IsFiniteMeasure (η n)]
    (hsup : ⨆ n : ℕ, sqSignedDensityEnergy (μ n) (η n) < ⊤)
    (hμ : ∀ φ : C_c(α, ℝ),
      Tendsto (fun n ↦ signedMeasureIntegral (μ n) φ) atTop (𝓝 (signedMeasureIntegral μ₀ φ)))
    (hη : ∀ φ : C_c(α, ℝ),
      Tendsto (fun n ↦ ∫ x, φ x ∂(η n)) atTop (𝓝 (∫ x, φ x ∂η₀))) :
    μ₀ ≪ᵥ η₀.toENNRealVectorMeasure ∧
      sqSignedDensityEnergy μ₀ η₀ ≤
        liminf (fun n ↦ sqSignedDensityEnergy (μ n) (η n)) atTop :=
  absolutelyContinuous_and_sqSignedDensityEnergy_le_liminf_of_liminf_lt_top
    (lt_of_le_of_lt
      (liminf_le_of_frequently_le'
        (Frequently.of_forall fun n ↦ le_iSup (fun k ↦ sqSignedDensityEnergy (μ k) (η k)) n))
      hsup)
    hμ hη

/-- Real-valued Bochner integral version of varying-reference `L²` density energy vague lower
semicontinuity. -/
theorem absolutelyContinuous_and_integral_sq_rnDeriv_le_liminf
    {μ : ℕ → SignedMeasure α} {μ₀ : SignedMeasure α}
    {η : ℕ → Measure α} {η₀ : Measure α}
    [IsFiniteMeasure η₀] [∀ n, IsFiniteMeasure (η n)]
    (hac : ∀ n, μ n ≪ᵥ (η n).toENNRealVectorMeasure)
    (hmem : ∀ n, MemLp ((μ n).rnDeriv (η n)) 2 (η n))
    (hbdd : ∃ K : ℝ, ∀ n, ∫ x, ((μ n).rnDeriv (η n) x) ^ 2 ∂(η n) ≤ K)
    (hμ : ∀ φ : C_c(α, ℝ),
      Tendsto (fun n ↦ signedMeasureIntegral (μ n) φ) atTop (𝓝 (signedMeasureIntegral μ₀ φ)))
    (hη : ∀ φ : C_c(α, ℝ),
      Tendsto (fun n ↦ ∫ x, φ x ∂(η n)) atTop (𝓝 (∫ x, φ x ∂η₀))) :
    μ₀ ≪ᵥ η₀.toENNRealVectorMeasure ∧
      MemLp (μ₀.rnDeriv η₀) 2 η₀ ∧
      ∫ x, (μ₀.rnDeriv η₀ x) ^ 2 ∂η₀ ≤
        liminf (fun n ↦ ∫ x, ((μ n).rnDeriv (η n) x) ^ 2 ∂(η n)) atTop := by
  let u : ℕ → ℝ := fun n ↦ ∫ x, ((μ n).rnDeriv (η n) x) ^ 2 ∂(η n)
  have hu_nn : ∀ n, 0 ≤ u n := fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hen_eq : ∀ n, sqSignedDensityEnergy (μ n) (η n) = ENNReal.ofReal (u n) := by
    intro n
    rw [sqSignedDensityEnergy_eq_lintegral (hac n),
      ofReal_integral_eq_lintegral_ofReal (hmem n).integrable_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  obtain ⟨K, hK⟩ := hbdd
  have hbdd_enn :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ n, sqSignedDensityEnergy (μ n) (η n) ≤ ENNReal.ofReal M := by
    refine ⟨max K 0, le_max_right K 0, fun n ↦ ?_⟩
    rw [hen_eq n]
    exact ENNReal.ofReal_le_ofReal ((hK n).trans (le_max_left K 0))
  obtain ⟨hac₀, hle⟩ :=
    absolutelyContinuous_and_sqSignedDensityEnergy_le_liminf_of_vague_tendsto hbdd_enn hμ hη
  have hlt₀ : sqSignedDensityEnergy μ₀ η₀ < ⊤ := by
    refine lt_of_le_of_lt hle ?_
    exact lt_of_le_of_lt
      (liminf_le_of_frequently_le' (Eventually.of_forall hbdd_enn.choose_spec.2).frequently)
      ENNReal.ofReal_lt_top
  have hmem₀ : MemLp (μ₀.rnDeriv η₀) 2 η₀ := memLp_rnDeriv_of_sqSignedDensityEnergy_lt_top hlt₀
  have hu_ge : IsBoundedUnder (· ≥ ·) atTop u := isBoundedUnder_of ⟨0, hu_nn⟩
  have hu_le : IsBoundedUnder (· ≤ ·) atTop u := isBoundedUnder_of ⟨K, hK⟩
  have hL_nn : 0 ≤ liminf u atTop :=
    le_liminf_of_le hu_le.isCoboundedUnder_ge (Eventually.of_forall hu_nn)
  have hlim_enn :
      liminf (fun n ↦ ENNReal.ofReal (u n)) atTop ≤ ENNReal.ofReal (liminf u atTop) := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hfreq : ∃ᶠ n in atTop, u n < liminf u atTop + (ε : ℝ) :=
      frequently_lt_of_liminf_lt hu_le.isCoboundedUnder_ge
        (lt_add_of_pos_right _ (NNReal.coe_pos.mpr hε))
    have hlim_le : liminf (fun n ↦ ENNReal.ofReal (u n)) atTop ≤
        ENNReal.ofReal (liminf u atTop + (ε : ℝ)) :=
      liminf_le_of_frequently_le' (hfreq.mono fun n hn ↦ ENNReal.ofReal_le_ofReal hn.le)
    refine hlim_le.trans ?_
    rw [ENNReal.ofReal_add hL_nn (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]
  rw [sqSignedDensityEnergy_eq_ofReal_integral_sq hlt₀] at hle
  simp_rw [hen_eq] at hle
  exact ⟨hac₀, hmem₀, (ENNReal.ofReal_le_ofReal_iff hL_nn).mp (hle.trans hlim_enn)⟩

end MainTheorems

end VagueLSC

/-! ### 4. Positive and negative witnesses on `ℝ` -/

section Witnesses

private lemma abs_integral_Icc_sub_le (n : ℕ) {h : ℝ → ℝ} (hm : AEStronglyMeasurable h volume)
    {C : ℝ} (hC : ∀ x, |h x| ≤ C) :
    |(∫ x in Icc (0 : ℝ) (1 + 1 / (n + 1 : ℝ)), h x) - (∫ x in Icc (0 : ℝ) 1, h x)| ≤
      C * (1 / (n + 1 : ℝ)) := by
  let s : Set ℝ := Icc (0 : ℝ) 1
  let t : Set ℝ := Icc (0 : ℝ) (1 + 1 / (n + 1 : ℝ))
  let d : Set ℝ := Ioc (1 : ℝ) (1 + 1 / (n + 1 : ℝ))
  have hs_sub : s ⊆ t := Icc_subset_Icc_right (le_add_of_nonneg_right (by positivity))
  have hd_sub : d ⊆ t := fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
  have hunion : s ∪ d = t := by
    ext x
    simp only [mem_union, mem_Icc, mem_Ioc, s, t, d]
    constructor
    · rintro (⟨h0, h1⟩ | ⟨h1, h2⟩)
      · exact ⟨h0, h1.trans (le_add_of_nonneg_right (by positivity))⟩
      · exact ⟨by linarith, h2⟩
    · rintro ⟨h0, h2⟩
      rcases le_or_gt x 1 with h1 | h1
      · exact Or.inl ⟨h0, h1⟩
      · exact Or.inr ⟨h1, h2⟩
  have hdisj : Disjoint s d :=
    disjoint_left.mpr fun x hx1 hx2 ↦ not_lt.mpr hx1.2 hx2.1
  have hfin_t : IsFiniteMeasure (volume.restrict t) := ⟨by simp [t]⟩
  have hfin_d : IsFiniteMeasure (volume.restrict d) := ⟨by simp [d]⟩
  have hint_t : IntegrableOn h t volume :=
    Integrable.of_bound hm.restrict C (Eventually.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs] using hC x)
  have hsplit : (∫ x in t, h x) - (∫ x in s, h x) = ∫ x in d, h x := by
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioc (hint_t.mono_set hs_sub)
      (hint_t.mono_set hd_sub)]
    ring
  rw [hsplit]
  have hbd : ‖∫ x in d, h x‖ ≤ C * (volume.restrict d).real univ :=
    norm_integral_le_of_norm_le_const (ae_of_all _ fun x ↦ by
      simpa [Real.norm_eq_abs] using hC x)
  have hvol : (volume.restrict d).real univ = 1 / (n + 1 : ℝ) := by
    rw [measureReal_restrict_apply MeasurableSet.univ, univ_inter, Real.volume_real_Ioc,
      add_sub_cancel_left, max_eq_left (by positivity)]
  rw [Real.norm_eq_abs, hvol] at hbd
  exact hbd

/-- Positive witness on `ℝ`: signed measures `μ_n` with density `g = 1_{[0, 1/2]} - 1_{(1/2, ∞)}`
and varying reference measures `η_n = volume.restrict (Icc 0 (1 + 1/(n+1)))` converge vaguely to
`μ₀ = η₀.withDensityᵥ g` and `η₀ = volume.restrict (Icc 0 1)`, with
`sqSignedDensityEnergy μ₀ η₀ = 1 ≤ liminf (sqSignedDensityEnergy (μ n) (η n))`. -/
theorem exists_vague_tendsto_signedDensityEnergy_witness :
    ∃ (μ : ℕ → SignedMeasure ℝ) (μ₀ : SignedMeasure ℝ)
      (η : ℕ → Measure ℝ) (η₀ : Measure ℝ),
      IsFiniteMeasure η₀ ∧ (∀ n, IsFiniteMeasure (η n)) ∧
      (∀ n, μ n ≪ᵥ (η n).toENNRealVectorMeasure) ∧
      (∀ φ : C_c(ℝ, ℝ),
        Tendsto (fun n ↦ signedMeasureIntegral (μ n) φ) atTop
          (𝓝 (signedMeasureIntegral μ₀ φ))) ∧
      (∀ φ : C_c(ℝ, ℝ), Tendsto (fun n ↦ ∫ x, φ x ∂(η n)) atTop (𝓝 (∫ x, φ x ∂η₀))) ∧
      (∀ n, sqSignedDensityEnergy (μ n) (η n) = ENNReal.ofReal (1 + 1 / (n + 1 : ℝ))) ∧
      μ₀ ≪ᵥ η₀.toENNRealVectorMeasure ∧
      sqSignedDensityEnergy μ₀ η₀ = 1 ∧
      sqSignedDensityEnergy μ₀ η₀ ≤
        liminf (fun n ↦ sqSignedDensityEnergy (μ n) (η n)) atTop := by
  let g : ℝ → ℝ := fun x ↦ if x ≤ (1 / 2 : ℝ) then 1 else -1
  let η : ℕ → Measure ℝ := fun n ↦ volume.restrict (Icc (0 : ℝ) (1 + 1 / (n + 1 : ℝ)))
  let η₀ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let μ : ℕ → SignedMeasure ℝ := fun n ↦ (η n).withDensityᵥ g
  let μ₀ : SignedMeasure ℝ := η₀.withDensityᵥ g
  have hg_meas : Measurable g :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hg_bd : ∀ x, |g x| ≤ (1 : ℝ) := fun x ↦ by
    dsimp [g]
    split_ifs <;> norm_num
  have hg_sq : ∀ x, (g x) ^ 2 = (1 : ℝ) := fun x ↦ by
    dsimp [g]
    split_ifs <;> norm_num
  have hη₀_fin : IsFiniteMeasure η₀ := ⟨by simp [η₀]⟩
  have hη_fin : ∀ n, IsFiniteMeasure (η n) := fun n ↦ ⟨by simp [η]⟩
  have hg_int : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ], Integrable g ρ := fun ρ _ ↦
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs] using hg_bd x)
  have hg_mem : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ], MemLp g 2 ρ := fun ρ _ ↦
    MemLp.of_bound hg_meas.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs] using hg_bd x)
  have hη_lim : ∀ φ : C_c(ℝ, ℝ),
      Tendsto (fun n ↦ ∫ x, φ x ∂(η n)) atTop (𝓝 (∫ x, φ x ∂η₀)) := by
    intro φ
    let C : ℝ := ‖φ.toBoundedContinuousFunction‖
    have hC : ∀ x, |φ x| ≤ C := fun x ↦ by
      simpa [C, Real.norm_eq_abs] using
        BoundedContinuousFunction.norm_coe_le_norm φ.toBoundedContinuousFunction x
    have hzero : Tendsto (fun n : ℕ ↦ C * (1 / ((n : ℝ) + 1))) atTop (𝓝 (C * 0)) :=
      tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
    rw [mul_zero] at hzero
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) hzero)
    exact abs_integral_Icc_sub_le n φ.continuous.aestronglyMeasurable hC
  have hμ_lim : ∀ φ : C_c(ℝ, ℝ),
      Tendsto (fun n ↦ signedMeasureIntegral (μ n) φ) atTop
        (𝓝 (signedMeasureIntegral μ₀ φ)) := by
    intro φ
    let C : ℝ := ‖φ.toBoundedContinuousFunction‖
    have hC : ∀ x, |φ x * g x| ≤ C := fun x ↦ by
      rw [abs_mul]
      have hφx : |φ x| ≤ C := by
        simpa [C, Real.norm_eq_abs] using
          BoundedContinuousFunction.norm_coe_le_norm φ.toBoundedContinuousFunction x
      calc |φ x| * |g x| ≤ C * 1 := mul_le_mul hφx (hg_bd x) (abs_nonneg _) (norm_nonneg _)
        _ = C := mul_one C
    have hzero : Tendsto (fun n : ℕ ↦ C * (1 / ((n : ℝ) + 1))) atTop (𝓝 (C * 0)) :=
      tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
    rw [mul_zero] at hzero
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) hzero)
    rw [signedMeasureIntegral_measure_withDensityᵥ (hg_int (η n)),
      signedMeasureIntegral_measure_withDensityᵥ (hg_int η₀)]
    exact abs_integral_Icc_sub_le n
      (φ.continuous.aestronglyMeasurable.mul hg_meas.aestronglyMeasurable) hC
  have hen_n : ∀ n, sqSignedDensityEnergy (μ n) (η n) = ENNReal.ofReal (1 + 1 / (n + 1 : ℝ)) := by
    intro n
    rw [sqSignedDensityEnergy_withDensityᵥ (hg_int (η n)) (hg_mem (η n))]
    congr 1
    simp_rw [hg_sq, integral_const, smul_eq_mul, mul_one]
    rw [Measure.real, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc,
      sub_zero, ENNReal.toReal_ofReal (by positivity)]
  have hen_0 : sqSignedDensityEnergy μ₀ η₀ = 1 := by
    rw [sqSignedDensityEnergy_withDensityᵥ (hg_int η₀) (hg_mem η₀)]
    simp_rw [hg_sq, integral_const, smul_eq_mul, mul_one]
    rw [Measure.real, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc,
      sub_zero, ENNReal.toReal_ofReal zero_le_one, ENNReal.ofReal_one]
  refine ⟨μ, μ₀, η, η₀, hη₀_fin, hη_fin,
    fun n ↦ Measure.withDensityᵥ_absolutelyContinuous (η n) g,
    hμ_lim, hη_lim, hen_n, Measure.withDensityᵥ_absolutelyContinuous η₀ g, hen_0,
    sqSignedDensityEnergy_le_liminf_of_vague_tendsto hμ_lim hη_lim⟩

/-- Negative sharpness witness on `ℝ`: if `⨆ n, sqSignedDensityEnergy (μ n) (η n) = ⊤` with
`η n = volume.restrict (Icc (-1) 1)` and `μ n = (η n).withDensityᵥ ((n+1) • 1_{(0, 1/(n+1))})`,
then `μ n → δ_0` and `η n → η₀` vaguely against `C_c(ℝ, ℝ)`, yet
`¬ ((Measure.dirac (0 : ℝ)).toSignedMeasure ≪ᵥ η₀.toENNRealVectorMeasure)`. -/
theorem exists_vague_tendsto_not_ac_of_sqSignedDensityEnergy_eq_top :
    ∃ (μ : ℕ → SignedMeasure ℝ) (μ₀ : SignedMeasure ℝ)
      (η : ℕ → Measure ℝ) (η₀ : Measure ℝ),
      IsFiniteMeasure η₀ ∧ (∀ n, IsFiniteMeasure (η n)) ∧
      (∀ n, μ n ≪ᵥ (η n).toENNRealVectorMeasure) ∧
      (∀ n, sqSignedDensityEnergy (μ n) (η n) = ENNReal.ofReal (n + 1 : ℝ)) ∧
      ⨆ n : ℕ, sqSignedDensityEnergy (μ n) (η n) = ⊤ ∧
      liminf (fun n ↦ sqSignedDensityEnergy (μ n) (η n)) atTop = ⊤ ∧
      (∀ φ : C_c(ℝ, ℝ),
        Tendsto (fun n ↦ signedMeasureIntegral (μ n) φ) atTop
          (𝓝 (signedMeasureIntegral μ₀ φ))) ∧
      (∀ φ : C_c(ℝ, ℝ), Tendsto (fun n ↦ ∫ x, φ x ∂(η n)) atTop (𝓝 (∫ x, φ x ∂η₀))) ∧
      ¬ (μ₀ ≪ᵥ η₀.toENNRealVectorMeasure) ∧
      sqSignedDensityEnergy μ₀ η₀ = ⊤ := by
  let η₀ : Measure ℝ := volume.restrict (Icc (-1 : ℝ) 1)
  let η : ℕ → Measure ℝ := fun _ ↦ η₀
  let g : ℕ → ℝ → ℝ := fun n ↦ (Ioo (0 : ℝ) (1 / (n + 1 : ℝ))).indicator (fun _ ↦ (n + 1 : ℝ))
  let μ : ℕ → SignedMeasure ℝ := fun n ↦ η₀.withDensityᵥ (g n)
  let μ₀ : SignedMeasure ℝ := (Measure.dirac (0 : ℝ)).toSignedMeasure
  have hη₀_fin : IsFiniteMeasure η₀ := ⟨by simp [η₀]⟩
  have hg_int : ∀ n, Integrable (g n) η₀ := fun n ↦
    (integrable_const (n + 1 : ℝ)).indicator measurableSet_Ioo
  have hg_mem : ∀ n, MemLp (g n) 2 η₀ := fun n ↦
    (memLp_const (n + 1 : ℝ)).indicator measurableSet_Ioo.nullMeasurableSet
  have hsub : ∀ n : ℕ, Ioo (0 : ℝ) (1 / (n + 1 : ℝ)) ⊆ Icc (-1 : ℝ) 1 := fun n x hx ↦ by
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    exact ⟨by linarith [hx.1], hx.2.le.trans h1⟩
  have hres : ∀ n : ℕ,
      η₀.restrict (Ioo (0 : ℝ) (1 / (n + 1 : ℝ))) =
        volume.restrict (Ioo (0 : ℝ) (1 / (n + 1 : ℝ))) := fun n ↦ by
    rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr (hsub n)]
  have hen_n : ∀ n, sqSignedDensityEnergy (μ n) (η n) = ENNReal.ofReal (n + 1 : ℝ) := by
    intro n
    rw [sqSignedDensityEnergy_withDensityᵥ (hg_int n) (hg_mem n)]
    congr 1
    have hgsq : (fun x ↦ (g n x) ^ 2) =
        (Ioo (0 : ℝ) (1 / (n + 1 : ℝ))).indicator (fun _ ↦ (n + 1 : ℝ) ^ 2) := by
      ext x
      simp only [g, indicator_apply]
      split_ifs <;> simp
    rw [hgsq, integral_indicator measurableSet_Ioo, hres n, setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (by positivity)]
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have hsup : ⨆ n : ℕ, sqSignedDensityEnergy (μ n) (η n) = ⊤ := by
    rw [iSup_eq_top]
    intro b hb
    obtain ⟨N, hN⟩ := exists_nat_gt b.toReal
    refine ⟨N, ?_⟩
    rw [hen_n N, ← ENNReal.ofReal_toReal hb.ne]
    exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith)
  have hlim_top : liminf (fun n ↦ sqSignedDensityEnergy (μ n) (η n)) atTop = ⊤ := by
    by_contra hne
    have hlt : liminf (fun n ↦ sqSignedDensityEnergy (μ n) (η n)) atTop < ⊤ :=
      lt_top_iff_ne_top.mpr hne
    set L : ℝ := (liminf (fun n ↦ sqSignedDensityEnergy (μ n) (η n)) atTop).toReal
    obtain ⟨N, hN⟩ := exists_nat_gt L
    have hle : ENNReal.ofReal ((N : ℝ) + 1) ≤
        liminf (fun n ↦ sqSignedDensityEnergy (μ n) (η n)) atTop := by
      refine le_liminf_of_le (by isBoundedDefault) ?_
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      rw [hen_n n]
      exact ENNReal.ofReal_le_ofReal (by linarith [show (N : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hn])
    have hlt' : liminf (fun n ↦ sqSignedDensityEnergy (μ n) (η n)) atTop <
        ENNReal.ofReal ((N : ℝ) + 1) := by
      rw [← ENNReal.ofReal_toReal hlt.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    exact (lt_of_le_of_lt hle hlt').false
  have hμ_lim : ∀ φ : C_c(ℝ, ℝ),
      Tendsto (fun n ↦ signedMeasureIntegral (μ n) φ) atTop
        (𝓝 (signedMeasureIntegral μ₀ φ)) := by
    intro φ
    rw [signedMeasureIntegral_toSignedMeasure, integral_dirac]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousAt_iff.mp (φ.continuous.continuousAt (x := 0)) (ε / 2) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hμn : signedMeasureIntegral (μ n) φ =
        ∫ x in Ioo (0 : ℝ) (1 / (n + 1 : ℝ)), φ x * (n + 1 : ℝ) ∂volume := by
      rw [signedMeasureIntegral_measure_withDensityᵥ (hg_int n)]
      have hmul : (fun x ↦ φ x * g n x) =
          (Ioo (0 : ℝ) (1 / (n + 1 : ℝ))).indicator (fun x ↦ φ x * (n + 1 : ℝ)) := by
        ext x
        simp only [g, indicator_apply]
        split_ifs <;> simp
      rw [hmul, integral_indicator measurableSet_Ioo, hres n]
    have h0 : φ 0 = ∫ x in Ioo (0 : ℝ) (1 / (n + 1 : ℝ)), φ 0 * (n + 1 : ℝ) ∂volume := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal (by positivity)]
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    have hfin_Ioo : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) (1 / (n + 1 : ℝ)))) :=
      ⟨by simp⟩
    have hint1 : Integrable (fun x ↦ φ x * (n + 1 : ℝ))
        (volume.restrict (Ioo (0 : ℝ) (1 / (n + 1 : ℝ)))) :=
      (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).mul_const _
    have hint2 : Integrable (fun _ ↦ φ 0 * (n + 1 : ℝ))
        (volume.restrict (Ioo (0 : ℝ) (1 / (n + 1 : ℝ)))) :=
      integrable_const _
    rw [Real.dist_eq, hμn, h0, ← integral_sub hint1 hint2]
    have hsub_fn :
        (fun x ↦ φ x * (n + 1 : ℝ) - φ 0 * (n + 1 : ℝ)) =
          fun x ↦ (φ x - φ 0) * (n + 1 : ℝ) := by
      ext x; ring
    rw [hsub_fn, ← Real.norm_eq_abs]
    have hbound :
        ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) (1 / (n + 1 : ℝ)))),
          ‖(φ x - φ 0) * (n + 1 : ℝ)‖ ≤ (ε / 2) * (n + 1 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h1_lt : 1 / ((n : ℝ) + 1) < δ := by
        have hN_lt : 1 / δ < (n : ℝ) + 1 := by
          have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        exact (div_lt_comm₀ hδ_pos hn_pos).mp hN_lt
      have hx_dist : dist x 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
        exact hx.2.trans h1_lt
      have hφ_dist : |φ x - φ 0| < ε / 2 := by
        simpa [Real.dist_eq] using hδ hx_dist
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hn_pos]
      exact mul_le_mul_of_nonneg_right hφ_dist.le hn_pos.le
    calc ‖∫ x in Ioo (0 : ℝ) (1 / (n + 1 : ℝ)), (φ x - φ 0) * (n + 1 : ℝ) ∂volume‖
        ≤ ((ε / 2) * (n + 1 : ℝ)) *
            (volume.restrict (Ioo (0 : ℝ) (1 / (n + 1 : ℝ)))).real univ :=
          norm_integral_le_of_norm_le_const hbound
      _ = ε / 2 := by
          rw [measureReal_restrict_apply MeasurableSet.univ, univ_inter, Real.volume_real_Ioo,
            sub_zero, max_eq_left (by positivity)]
          have hne : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp
      _ < ε := half_lt_self hε
  have hnot_ac : ¬ (μ₀ ≪ᵥ η₀.toENNRealVectorMeasure) := by
    intro hac
    have hη0 : η₀.toENNRealVectorMeasure {0} = 0 := by
      rw [Measure.toENNRealVectorMeasure_apply_measurable (measurableSet_singleton 0),
        Measure.restrict_apply (measurableSet_singleton 0)]
      exact measure_mono_null inter_subset_left Real.volume_singleton
    have hμ0 : μ₀ {0} = 0 := hac hη0
    have hdir : μ₀ {0} = 1 := by simp [μ₀, measureReal_def]
    linarith
  refine ⟨μ, μ₀, η, η₀, hη₀_fin, fun _ ↦ hη₀_fin,
    fun n ↦ Measure.withDensityᵥ_absolutelyContinuous η₀ (g n),
    hen_n, hsup, hlim_top, hμ_lim, fun _ ↦ tendsto_const_nhds,
    hnot_ac, sqSignedDensityEnergy_of_not_ac hnot_ac⟩

end Witnesses

end MeasureTheory
