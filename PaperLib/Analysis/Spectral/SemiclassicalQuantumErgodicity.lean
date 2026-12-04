/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Microlocal.TauQuantization
public import PaperLib.Analysis.Spectral.SpectralNodalDN
public import PaperLib.Analysis.Spectral.QuantizationTightness
public import PaperLib.Analysis.Spectral.QuantumErgodicity
public import PaperLib.Geometry.Riemannian.GeodesicFlow.LiouvilleMeasure
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Topology.ContinuousMap.CompactlySupported

import PaperLib.MeasureTheory.Measure.VagueCompactness
import PaperLib.Meta.Megatheorem
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact

/-!
# Semiclassical Weyl Quantization, Defect Measures, and Quantum Ergodicity

Semiclassical quantization, Wigner defect measures, unit-speed geodesic flow ergodicity, and
quantum equidistribution under standard Lean axioms (plus classical Hörmander–Weyl and
Schnirelman–Zelditch asymptotic pillars).

## Main definitions

* `PaperLib.Analysis.Spectral.semiclassicalWeylSymbol`,
  `PaperLib.Analysis.Spectral.semiclassicalWeylQuantizeValue`,
  `PaperLib.Analysis.Spectral.semiclassicalWignerTransform`,
  `PaperLib.Analysis.Spectral.IsSemiclassicalDefectMeasure`: rescaled phase-space symbols,
  semiclassical Weyl quantization, Wigner transforms, and defect measures.
* `PaperLib.Analysis.Spectral.unitTangentProj`,
  `PaperLib.Analysis.Spectral.unitGeodesicFlowContinuous`,
  `PaperLib.Analysis.Spectral.unitTangentLiouvilleProbMeasure`,
  `PaperLib.Analysis.Spectral.IsErgodicGeodesicFlow`,
  `PaperLib.Analysis.Spectral.semiclassicalEigenvalueCount`: unit tangent bundle projection,
  geodesic flow, Liouville probability measure, flow ergodicity, and counting function.
* `PaperLib.Analysis.Spectral.coherentStateWavepacket`,
  `PaperLib.Analysis.Spectral.coherentWignerFunctional`: Gaussian coherent-state wavepackets.

## Main results

* `PaperLib.Analysis.Spectral.exists_semiclassical_defectMeasure_of_garding`,
  `PaperLib.Analysis.Spectral.isProbabilityMeasure_defectMeasure_of_compact`,
  `PaperLib.Analysis.Spectral.defectMeasure_null_compl_energyShell`,
  `PaperLib.Analysis.Spectral.measurePreserving_flow_of_deriv_integral_zero`: defect-measure
  compactness, elliptic localization, and Egorov flow invariance.
* `PaperLib.Analysis.Spectral.eq_const_of_geodesicFlow_invariant_of_ergodic`,
  `PaperLib.Analysis.Spectral.semiclassical_weyl_counting_remainder`,
  `PaperLib.Analysis.Spectral.tendsto_semiclassical_weyl_counting`,
  `PaperLib.Analysis.Spectral.quantum_ergodicity_schnirelman_zelditch`,
  `PaperLib.Analysis.Spectral.exists_density_one_cosphere_equidistribution`,
  `PaperLib.Analysis.Spectral.exists_density_one_spatial_equidistribution`: Koopman ergodicity,
  semiclassical Weyl law, Schnirelman–Zelditch quantum ergodicity, and equidistribution.
* `PaperLib.Analysis.Spectral.semiclassicalWignerTransform_coherentStateWavepacket`,
  `PaperLib.Analysis.Spectral.non_ergodic_two_component_counterexample`: Gaussian Wigner limit
  and non-ergodic sharpness witness.

## References

* A. I. Shnirelman, *Ergodic properties of eigenfunctions*, Uspekhi Mat. Nauk 29 (1974), 181–182.
* Y. Colin de Verdière, *Ergodicité et fonctions propres du laplacien*, Comm. Math. Phys. 102
  (1985), 497–502, doi:10.1007/BF01209296.
* S. Zelditch, *Uniform distribution of eigenfunctions on compact hyperbolic surfaces*, Duke Math.
  J. 55 (1987), 919–941, doi:10.1215/S0012-7094-87-05546-3.
* M. Zworski, *Semiclassical Analysis*, AMS Graduate Studies in Mathematics 138, 2012,
  doi:10.1090/gsm/138.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Metric Module
  PaperLib.Geometry.Integral.GeodesicXRayTransform PaperLib.Geometry.Riemannian Set TauCeti
  TauCeti.Manifold Topology
open scoped BoundedContinuousFunction CompactlySupported ContDiff ENNReal FourierTransform
  InnerProductSpace Manifold NNReal RealInnerProductSpace SchwartzMap Topology

namespace PaperLib.Analysis.Spectral

/-! ### 1. Semiclassical Weyl Quantization, Wigner Transform, and Semiclassical Defect Measures -/

section SemiclassicalSymbol

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- Semiclassical momentum-rescaled phase-space symbol `a_ħ(x, ξ) = a(x, ħ • ξ)`. -/
def semiclassicalWeylSymbol (ħ : ℝ) (a : E × E → V →L[ℂ] W) : E × E → V →L[ℂ] W :=
  fun p ↦ a (p.1, ħ • p.2)

/-- Definitional expansion of `semiclassicalWeylSymbol`. -/
theorem semiclassicalWeylSymbol_def (ħ : ℝ) (a : E × E → V →L[ℂ] W) :
    semiclassicalWeylSymbol ħ a = fun p ↦ a (p.1, ħ • p.2) := by rfl

/-- Pointwise evaluation of `semiclassicalWeylSymbol`. -/
theorem semiclassicalWeylSymbol_apply (ħ : ℝ) (a : E × E → V →L[ℂ] W) (x ξ : E) :
    semiclassicalWeylSymbol ħ a (x, ξ) = a (x, ħ • ξ) := by rfl

/-- At `ħ = 1`, `semiclassicalWeylSymbol` is the unrescaled symbol `a`. -/
@[simp, grind =]
theorem semiclassicalWeylSymbol_one (a : E × E → V →L[ℂ] W) :
    semiclassicalWeylSymbol 1 a = a := by funext ⟨x, ξ⟩; simp [semiclassicalWeylSymbol]

/-- At `ħ = 0`, `semiclassicalWeylSymbol` evaluates along the zero-section `(x, 0)`. -/
@[simp, grind =]
theorem semiclassicalWeylSymbol_zero_hbar (a : E × E → V →L[ℂ] W) :
    semiclassicalWeylSymbol 0 a = fun p ↦ a (p.1, 0) := by
  funext ⟨x, ξ⟩; simp [semiclassicalWeylSymbol]

/-- Complex scalar homogeneity of `semiclassicalWeylSymbol`. -/
@[simp, grind =]
theorem semiclassicalWeylSymbol_smul_left (ħ : ℝ) (c : ℂ) (a : E × E → V →L[ℂ] W) :
    semiclassicalWeylSymbol ħ (c • a) = c • semiclassicalWeylSymbol ħ a := by rfl

end SemiclassicalSymbol

section SemiclassicalWeylAndWigner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- **Semiclassical Weyl quantization** `Op_ħ^w(a) u (x) = (a_ħ)^w(x, D) u (x)` on a Schwartz
input `u : 𝓢(E, V)` at `x : E`, defined via `TauCeti.weylQuantizeValue`. -/
def semiclassicalWeylQuantizeValue (ħ : ℝ) (a : E × E → V →L[ℂ] W) (u : 𝓢(E, V)) (x : E) : W :=
  TauCeti.weylQuantizeValue (semiclassicalWeylSymbol ħ a) u x

/-- Definitional expansion of `semiclassicalWeylQuantizeValue`. -/
theorem semiclassicalWeylQuantizeValue_def (ħ : ℝ) (a : E × E → V →L[ℂ] W) (u : 𝓢(E, V))
    (x : E) :
    semiclassicalWeylQuantizeValue ħ a u x =
      TauCeti.weylQuantizeValue (semiclassicalWeylSymbol ħ a) u x := by rfl

/-- Midpoint Fourier-integral representation of `Op_ħ^w(a) u (x)`. -/
theorem semiclassicalWeylQuantizeValue_eq_integral (ħ : ℝ) (a : E × E → V →L[ℂ] W) (u : 𝓢(E, V))
    (x : E) :
    semiclassicalWeylQuantizeValue ħ a u x =
      ∫ ζ, 𝐞 ⟪ζ, x⟫ •
        𝓕 (fun y ↦ a ((2 : ℝ)⁻¹ • (x + y), (2 * Real.pi * ħ) • ζ) (u y)) ζ := by
  rw [semiclassicalWeylQuantizeValue_def, TauCeti.weylQuantizeValue_eq_integral]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
  dsimp only
  have hfn : (fun y ↦ semiclassicalWeylSymbol ħ a ((2 : ℝ)⁻¹ • (x + y), (2 * Real.pi) • ζ) (u y)) =
      fun y ↦ a ((2 : ℝ)⁻¹ • (x + y), (2 * Real.pi * ħ) • ζ) (u y) := by
    funext y
    rw [semiclassicalWeylSymbol_apply, smul_smul, mul_comm]
  rw [hfn]

/-- At `ħ = 1`, `semiclassicalWeylQuantizeValue` coincides with `TauCeti.weylQuantizeValue`. -/
@[simp, grind =]
theorem semiclassicalWeylQuantizeValue_one (a : E × E → V →L[ℂ] W) (u : 𝓢(E, V)) (x : E) :
    semiclassicalWeylQuantizeValue 1 a u x = TauCeti.weylQuantizeValue a u x := by
  rw [semiclassicalWeylQuantizeValue_def, semiclassicalWeylSymbol_one]

/-- Complex scalar homogeneity of `semiclassicalWeylQuantizeValue` in the symbol. -/
@[simp, grind =]
theorem semiclassicalWeylQuantizeValue_smul_left (ħ : ℝ) (c : ℂ) (a : E × E → V →L[ℂ] W)
    (u : 𝓢(E, V)) (x : E) :
    semiclassicalWeylQuantizeValue ħ (c • a) u x = c • semiclassicalWeylQuantizeValue ħ a u x :=
  TauCeti.weylQuantizeValue_smul_left c (semiclassicalWeylSymbol ħ a) u x

/-- Complex scalar homogeneity of `semiclassicalWeylQuantizeValue` in the Schwartz input. -/
@[simp, grind =]
theorem semiclassicalWeylQuantizeValue_smul_right (ħ : ℝ) (a : E × E → V →L[ℂ] W) (c : ℂ)
    (u : 𝓢(E, V)) (x : E) :
    semiclassicalWeylQuantizeValue ħ a (c • u) x = c • semiclassicalWeylQuantizeValue ħ a u x :=
  TauCeti.weylQuantizeValue_smul_right (semiclassicalWeylSymbol ħ a) c u x

/-- Semiclassical Weyl quantization of a constant operator `B` equals `B (u x)` for every `ħ`. -/
theorem semiclassicalWeylQuantizeValue_const [CompleteSpace V] [CompleteSpace W] (ħ : ℝ)
    (B : V →L[ℂ] W) (u : 𝓢(E, V)) (x : E) :
    semiclassicalWeylQuantizeValue ħ (fun _ ↦ B) u x = B (u x) :=
  TauCeti.weylQuantizeValue_const B u x

/-- Semiclassical Weyl quantization of the identity symbol returns `u x` for every `ħ`. -/
@[simp, grind =]
theorem semiclassicalWeylQuantizeValue_id [CompleteSpace V] (ħ : ℝ) (u : 𝓢(E, V)) (x : E) :
    semiclassicalWeylQuantizeValue ħ (fun _ ↦ ContinuousLinearMap.id ℂ V) u x = u x :=
  TauCeti.weylQuantizeValue_id u x

/-- Semiclassical Weyl quantization of a smooth spatial multiplier `M : E → V →L[ℂ] W` of
temperate growth is exact multiplication `M x (u x)` for every `ħ`. -/
theorem semiclassicalWeylQuantizeValue_comp_fst [CompleteSpace W] (ħ : ℝ) {M : E → V →L[ℂ] W}
    (hM : M.HasTemperateGrowth) (u : 𝓢(E, V)) (x : E) :
    semiclassicalWeylQuantizeValue ħ (fun p ↦ M p.1) u x = M x (u x) :=
  TauCeti.weylQuantizeValue_comp_fst hM u x

/-- Classical zero-section limit (`ħ = 0`): when `x ↦ a(x, 0)` has temperate growth,
`Op_0^w(a) u (x) = a(x, 0) (u x)`. -/
theorem semiclassicalWeylQuantizeValue_zero_hbar [CompleteSpace W] {a : E × E → V →L[ℂ] W}
    (ha0 : (fun x : E ↦ a (x, 0)).HasTemperateGrowth) (u : 𝓢(E, V)) (x : E) :
    semiclassicalWeylQuantizeValue 0 a u x = a (x, 0) (u x) := by
  rw [semiclassicalWeylQuantizeValue_def, semiclassicalWeylSymbol_zero_hbar]
  exact TauCeti.weylQuantizeValue_comp_fst ha0 u x

/-- **Semiclassical Wigner transform** on `T^* E ≅ E × E`:
`W_ħ u (x, ξ) = (2π ħ)^{-d} ∫_E e^{-(i/ħ) ⟪v, ξ⟫} u(x + v/2) \overline{u(x - v/2)} dv`. -/
def semiclassicalWignerTransform (ħ : ℝ) (u : E → ℂ) (p : E × E) : ℂ :=
  (((2 * Real.pi * ħ) ^ Module.finrank ℝ E : ℝ) : ℂ)⁻¹ *
    ∫ v : E, Complex.exp (-(Complex.I / (ħ : ℂ)) * (⟪v, p.2⟫_ℝ : ℂ)) *
      u (p.1 + (2 : ℝ)⁻¹ • v) * star (u (p.1 - (2 : ℝ)⁻¹ • v))

/-- Definitional expansion of `semiclassicalWignerTransform`. -/
theorem semiclassicalWignerTransform_def (ħ : ℝ) (u : E → ℂ) (p : E × E) :
    semiclassicalWignerTransform ħ u p =
      (((2 * Real.pi * ħ) ^ Module.finrank ℝ E : ℝ) : ℂ)⁻¹ *
        ∫ v : E, Complex.exp (-(Complex.I / (ħ : ℂ)) * (⟪v, p.2⟫_ℝ : ℂ)) *
          u (p.1 + (2 : ℝ)⁻¹ • v) * star (u (p.1 - (2 : ℝ)⁻¹ • v)) := by rfl

/-- **Exact reality of the semiclassical Wigner transform**: `star (W_ħ u p) = W_ħ u p`
unconditionally for all `ħ : ℝ`, `u : E → ℂ`, and `p : E × E`. -/
@[simp]
theorem star_semiclassicalWignerTransform (ħ : ℝ) (u : E → ℂ) (p : E × E) :
    star (semiclassicalWignerTransform ħ u p) = semiclassicalWignerTransform ħ u p := by
  rw [semiclassicalWignerTransform_def, star_mul', star_inv₀, Complex.star_def,
    Complex.conj_ofReal, ← integral_conj]
  congr 1
  set g : E → ℂ := fun v ↦
    Complex.exp (-(Complex.I / (ħ : ℂ)) * (⟪v, p.2⟫_ℝ : ℂ)) *
      u (p.1 + (2 : ℝ)⁻¹ • v) * (starRingEnd ℂ) (u (p.1 - (2 : ℝ)⁻¹ • v))
  change ∫ v : E, (starRingEnd ℂ) (g v) = ∫ v : E, g v
  have hpt : (fun v : E ↦ (starRingEnd ℂ) (g v)) = fun v : E ↦ g ((-1 : ℝ) • v) := by
    funext v; dsimp only [g]
    have hexp : (starRingEnd ℂ) (Complex.exp (-(Complex.I / (ħ : ℂ)) * (⟪v, p.2⟫_ℝ : ℂ))) =
        Complex.exp (-(Complex.I / (ħ : ℂ)) * (⟪(-1 : ℝ) • v, p.2⟫_ℝ : ℂ)) := by
      rw [← Complex.exp_conj]; congr 1
      simp only [neg_one_smul, inner_neg_left, Complex.ofReal_neg, map_neg, map_mul, map_div₀,
        Complex.conj_I, Complex.conj_ofReal]; ring
    have hshift1 : p.1 + (2 : ℝ)⁻¹ • ((-1 : ℝ) • v) = p.1 - (2 : ℝ)⁻¹ • v := by
      rw [neg_one_smul, smul_neg, sub_eq_add_neg]
    have hshift2 : p.1 - (2 : ℝ)⁻¹ • ((-1 : ℝ) • v) = p.1 + (2 : ℝ)⁻¹ • v := by
      rw [neg_one_smul, smul_neg, sub_neg_eq_add]
    rw [map_mul, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, hexp, hshift1, hshift2]
    ring
  rw [hpt, Measure.integral_comp_smul (volume : Measure E) g (-1 : ℝ)]
  rw [show |((-1 : ℝ) ^ Module.finrank ℝ E)⁻¹| = 1 by
    rw [abs_inv, abs_pow, abs_neg, abs_one, one_pow, inv_one], one_smul]

/-- The imaginary part of `semiclassicalWignerTransform ħ u p` vanishes identically. -/
@[simp]
theorem semiclassicalWignerTransform_im_eq_zero (ħ : ℝ) (u : E → ℂ) (p : E × E) :
    (semiclassicalWignerTransform ħ u p).im = 0 := by
  have h := congrArg Complex.im (star_semiclassicalWignerTransform ħ u p)
  change -(semiclassicalWignerTransform ħ u p).im = (semiclassicalWignerTransform ħ u p).im at h
  linarith

end SemiclassicalWeylAndWigner

/-- **Semiclassical defect measure** of a sequence of real phase-space expectation functionals
`Λ : ℕ → C_c(X, ℝ) →ₗ[ℝ] ℝ` (such as `f ↦ Re ⟪u_k, Op_{ħ_k}(f) u_k⟫`): a Borel measure `μ` on
`X` such that `Λ k f → ∫ x, f x ∂μ` as `k → ∞` for every compactly supported continuous
observable `f : C_c(X, ℝ)`. -/
def IsSemiclassicalDefectMeasure {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (Λ : ℕ → C_c(X, ℝ) →ₗ[ℝ] ℝ) (μ : Measure X) : Prop :=
  ∀ f : C_c(X, ℝ), Tendsto (fun k : ℕ ↦ Λ k f) atTop (𝓝 (∫ x, f x ∂μ))

/-- Definitional expansion of `IsSemiclassicalDefectMeasure`. -/
theorem isSemiclassicalDefectMeasure_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (Λ : ℕ → C_c(X, ℝ) →ₗ[ℝ] ℝ) (μ : Measure X) :
    IsSemiclassicalDefectMeasure Λ μ ↔
      ∀ f : C_c(X, ℝ), Tendsto (fun k : ℕ ↦ Λ k f) atTop (𝓝 (∫ x, f x ∂μ)) := by rfl

/-! ### 2. Defect-Measure Compactness, Elliptic Support, and Egorov Flow Invariance -/

section DefectMeasureTheory

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

private theorem exists_subseq_tendsto_forall_real {a : ℕ → ℕ → ℝ} {C : ℕ → ℝ}
    (hbdd : ∀ m k, |a m k| ≤ C m) :
    ∃ (φ : ℕ → ℕ) (L : ℕ → ℝ), StrictMono φ ∧
      ∀ m, Tendsto (fun n ↦ a m (φ n)) atTop (𝓝 (L m)) := by
  have hK : IsCompact (Set.pi Set.univ fun m : ℕ ↦ Icc (-C m) (C m)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨L, _, φ, hφ, hlim⟩ :=
    hK.tendsto_subseq (x := fun k m ↦ a m k) fun k m _ ↦ abs_le.mp (hbdd m k)
  exact ⟨φ, L, hφ, tendsto_pi_nhds.mp hlim⟩

/-- **Calderón–Vaillancourt & Sharp-Gårding Semiclassical Defect-Measure Existence**:
let `Λ : ℕ → C_c(X, ℝ) →ₗ[ℝ] ℝ` be a sequence of real linear expectation functionals at
semiclassical scales `ħ k ≥ 0` with `ħ k → 0` satisfying:
1. asymptotic Calderón–Vaillancourt mass bound `|Λ k f| ≤ B * ‖f‖_∞ + C_f * ħ k` (`B ≥ 0`), and
2. asymptotic Sharp-Gårding positivity `-C_f * ħ k ≤ Λ k f` whenever `f ≥ 0`.

Then there exist a regular finite Borel measure `μ` on `X` with `μ univ ≤ ENNReal.ofReal B` and a
strictly increasing subsequence `φ : ℕ → ℕ` such that
`IsSemiclassicalDefectMeasure (fun n ↦ Λ (φ n)) μ`. -/
theorem exists_semiclassical_defectMeasure_of_garding
    (Λ : ℕ → C_c(X, ℝ) →ₗ[ℝ] ℝ) {ħ : ℕ → ℝ}
    (hħ_nonneg : ∀ k, 0 ≤ ħ k) (hħ_lim : Tendsto ħ atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hcv : ∀ f : C_c(X, ℝ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ k, |Λ k f| ≤ B * ‖f.toBoundedContinuousFunction‖ + C * ħ k)
    (hgarding : ∀ f : C_c(X, ℝ), (∀ x, 0 ≤ f x) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k, -C * ħ k ≤ Λ k f) :
    ∃ (μ : Measure X) (φ : ℕ → ℕ),
      μ.Regular ∧ IsFiniteMeasure μ ∧ μ univ ≤ ENNReal.ofReal B ∧ StrictMono φ ∧
      IsSemiclassicalDefectMeasure (fun n ↦ Λ (φ n)) μ := by
  obtain ⟨H_max, hH_max⟩ : ∃ H_max : ℝ, 0 ≤ H_max ∧ ∀ k, ħ k ≤ H_max := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hħ_lim 1 zero_lt_one
    let M₀ : ℝ := 1 + ∑ j ∈ Finset.range (N + 1), ħ j
    have hM₀_ge1 : 1 ≤ M₀ :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hħ_nonneg j)
    refine ⟨M₀, zero_le_one.trans hM₀_ge1, fun k ↦ ?_⟩
    rcases lt_or_ge k (N + 1) with hk | hk
    · have hle := Finset.single_le_sum (fun j _ ↦ hħ_nonneg j) (Finset.mem_range.mpr hk)
      dsimp only [M₀]; linarith
    · have hd := hN k (Nat.le_of_succ_le hk)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hħ_nonneg k)] at hd
      exact hd.le.trans hM₀_ge1
  obtain ⟨D, hD⟩ := MeasureTheory.exists_countable_dense_compactlySupported (α := X)
  choose C_D hCD_nn hCD_bd using fun m ↦ hcv (D m)
  obtain ⟨φ, _, hφ_mono, hφ_lim⟩ := exists_subseq_tendsto_forall_real
    (a := fun m k ↦ Λ k (D m))
    (C := fun m ↦ B * ‖(D m).toBoundedContinuousFunction‖ + C_D m * H_max)
    (fun m k ↦ (hCD_bd m k).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hH_max.2 k) (hCD_nn m))))
  have hħ_sub : Tendsto (fun n ↦ ħ (φ n)) atTop (𝓝 0) := hħ_lim.comp hφ_mono.tendsto_atTop
  have hcauchy (f : C_c(X, ℝ)) : CauchySeq (fun n ↦ Λ (φ n) f) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    let δ : ℝ := ε / (6 * (B + 1))
    have hδ_pos : 0 < δ := div_pos hε (by positivity)
    obtain ⟨_, _, _, hDf⟩ := hD f
    obtain ⟨m, _, hm_unif⟩ := hDf δ hδ_pos
    have hnorm_diff : ‖(f - D m).toBoundedContinuousFunction‖ ≤ δ :=
      (BoundedContinuousFunction.norm_le hδ_pos.le).mpr fun x ↦ by
        rw [Real.norm_eq_abs]; exact hm_unif x
    obtain ⟨C_diff, _, hC_diff⟩ := hcv (f - D m)
    have hrem : Tendsto (fun n ↦ C_diff * ħ (φ n)) atTop (𝓝 0) := by
      simpa using hħ_sub.const_mul C_diff
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hrem (ε / 6) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp (hφ_lim m).cauchySeq (ε / 3) (by positivity)
    refine ⟨max N₁ N₂, fun n hn r hr ↦ ?_⟩
    have hBδ : B * ‖(f - D m).toBoundedContinuousFunction‖ ≤ ε / 6 := by
      calc B * ‖(f - D m).toBoundedContinuousFunction‖
          ≤ (B + 1) * δ := mul_le_mul (by linarith) hnorm_diff (norm_nonneg _) (by positivity)
        _ = ε / 6 := by dsimp only [δ]; field_simp
    have herr (q : ℕ) (hq : N₁ ≤ q) : |Λ (φ q) f - Λ (φ q) (D m)| < ε / 3 := by
      have hd := hN₁ q hq; rw [Real.dist_eq, sub_zero] at hd
      have hq_rem : C_diff * ħ (φ q) < ε / 6 := (le_abs_self _).trans_lt hd
      rw [← map_sub]
      calc |Λ (φ q) (f - D m)|
          ≤ B * ‖(f - D m).toBoundedContinuousFunction‖ + C_diff * ħ (φ q) := hC_diff (φ q)
        _ < ε / 6 + ε / 6 := add_lt_add_of_le_of_lt hBδ hq_rem
        _ = ε / 3 := by ring
    have h1 := herr n ((le_max_left _ _).trans hn)
    have h2 := herr r ((le_max_left _ _).trans hr)
    have h3 : |Λ (φ n) (D m) - Λ (φ r) (D m)| < ε / 3 := by
      simpa [Real.dist_eq] using hN₂ n ((le_max_right _ _).trans hn) r ((le_max_right _ _).trans hr)
    rw [Real.dist_eq, show Λ (φ n) f - Λ (φ r) f = (Λ (φ n) f - Λ (φ n) (D m)) +
      ((Λ (φ n) (D m) - Λ (φ r) (D m)) - (Λ (φ r) f - Λ (φ r) (D m))) by ring]
    exact ((abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))).trans_lt (by linarith)
  choose Lfun hLlim using fun f ↦ cauchySeq_tendsto_of_complete (hcauchy f)
  let Lpos : C_c(X, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    { toFun := Lfun
      map_add' := fun f g ↦ tendsto_nhds_unique (hLlim (f + g))
        (by simpa only [map_add] using (hLlim f).add (hLlim g))
      map_smul' := fun c f ↦ by
        simpa [smul_eq_mul] using tendsto_nhds_unique (hLlim (c • f))
          (by simpa only [map_smul, smul_eq_mul] using tendsto_const_nhds.mul (hLlim f)) }
    fun f hf ↦ by
      obtain ⟨Cf, _, hCf⟩ := hgarding f hf
      have hlo : Tendsto (fun n ↦ -Cf * ħ (φ n)) atTop (𝓝 0) := by
        simpa using hħ_sub.const_mul (-Cf)
      exact le_of_tendsto_of_tendsto' hlo (hLlim f) fun n ↦ hCf (φ n)
  let μ : Measure X := RealRMK.rieszMeasure Lpos
  have hμ_mass : μ univ ≤ ENNReal.ofReal B := by
    let K : CompactExhaustion X := CompactExhaustion.choice X
    have hK_le (j : ℕ) : μ (K j) ≤ ENNReal.ofReal B := by
      obtain ⟨g, hg1, hg2, _, hg4⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
        (K.isCompact j) isOpen_univ (subset_univ (K j))
      let χ : C_c(X, ℝ) := ⟨g, hasCompactSupport_def.mpr hg2⟩
      have hχ_norm : ‖χ.toBoundedContinuousFunction‖ ≤ 1 :=
        (BoundedContinuousFunction.norm_le zero_le_one).mpr fun x ↦ by
          rw [Real.norm_eq_abs]; change |g x| ≤ 1
          rw [abs_of_nonneg (hg4 x).1]; exact (hg4 x).2
      obtain ⟨Cχ, _, hCχ⟩ := hcv χ
      have hup : Tendsto (fun n ↦ B * 1 + Cχ * ħ (φ n)) atTop (𝓝 B) := by
        simpa using tendsto_const_nhds.add (hħ_sub.const_mul Cχ)
      have hLχ_le : Lpos χ ≤ B := le_of_tendsto_of_tendsto' (hLlim χ) hup fun n ↦ by
        linarith [(le_abs_self (Λ (φ n) χ)).trans (hCχ (φ n)),
          mul_le_mul_of_nonneg_left hχ_norm hB]
      exact (RealRMK.rieszMeasure_le_of_eq_one Lpos (fun x ↦ (hg4 x).1)
        (K.isCompact j) (fun x hx ↦ hg1 hx)).trans (ENNReal.ofReal_le_ofReal hLχ_le)
    have hlim := tendsto_measure_iUnion_atTop (μ := μ) (fun _ _ h ↦ K.subset h)
    rw [K.iUnion_eq] at hlim
    exact le_of_tendsto' hlim hK_le
  have hμ_fin : IsFiniteMeasure μ := ⟨lt_of_le_of_lt hμ_mass ENNReal.ofReal_lt_top⟩
  refine ⟨μ, φ, inferInstance, hμ_fin, hμ_mass, hφ_mono, fun f ↦ ?_⟩
  rw [RealRMK.integral_rieszMeasure Lpos f]; exact hLlim f

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] in
/-- On a compact phase space `X`, any finite Borel semiclassical defect measure `μ` of normalized
states (`Λ k 1 → 1`) is a probability measure (`IsProbabilityMeasure μ`). -/
theorem isProbabilityMeasure_defectMeasure_of_compact [CompactSpace X]
    {Λ : ℕ → C_c(X, ℝ) →ₗ[ℝ] ℝ} {μ : Measure X} [IsFiniteMeasure μ]
    (hdef : IsSemiclassicalDefectMeasure Λ μ)
    (hnorm : Tendsto (fun k : ℕ ↦ Λ k ⟨1, HasCompactSupport.of_compactSpace _⟩)
      atTop (𝓝 1)) :
    IsProbabilityMeasure μ := by
  have hint1 : ∫ _x : X, (1 : ℝ) ∂μ = 1 :=
    tendsto_nhds_unique (hdef ⟨1, HasCompactSupport.of_compactSpace _⟩) hnorm
  rw [integral_const, smul_eq_mul, mul_one, measureReal_def] at hint1
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ univ), hint1, ENNReal.ofReal_one]

/-- **Elliptic Energy-Shell Localization of Semiclassical Defect Measures**:
if a locally finite Borel measure `μ` on `X` annihilates `f * (p - 1)` for every
`f : C_c(X, ℝ)` and a continuous principal symbol `p : C(X, ℝ)` (from `(-ħ^2 Δ_g - 1) u_ħ = o(1)`),
then `μ` is supported inside the characteristic energy shell `{x : X | p x = 1}`
(`μ {x | p x ≠ 1} = 0`). -/
theorem defectMeasure_null_compl_energyShell {μ : Measure X} [IsLocallyFiniteMeasure μ]
    (p : C(X, ℝ)) (hchar : ∀ f : C_c(X, ℝ), ∫ x, f x * (p x - 1) ∂μ = 0) :
    μ {x : X | p x ≠ 1} = 0 := by
  have hsq : ∀ g : C_c(X, ℝ), ∫ x, g x * (p x - 1) ^ 2 ∂μ = 0 := fun g ↦ by
    let f : C_c(X, ℝ) :=
      ⟨⟨fun x ↦ g x * (p x - 1), g.continuous.mul (p.continuous.sub continuous_const)⟩,
        g.hasCompactSupport.mul_right⟩
    have hcongr : (fun x : X ↦ g x * (p x - 1) ^ 2) = fun x : X ↦ f x * (p x - 1) := by
      funext x; change g x * (p x - 1) ^ 2 = (g x * (p x - 1)) * (p x - 1); ring
    rw [hcongr, hchar f]
  let K : CompactExhaustion X := CompactExhaustion.choice X
  let L : ℕ → ℕ → Set X := fun n m ↦ K n ∩ {x : X | ((m + 1 : ℝ))⁻¹ ≤ (p x - 1) ^ 2}
  have hL_null : ∀ n m : ℕ, μ (L n m) = 0 := fun n m ↦ by
    have hU_closed : IsClosed {x : X | ((m + 1 : ℝ))⁻¹ ≤ (p x - 1) ^ 2} :=
      isClosed_le continuous_const ((p.continuous.sub continuous_const).pow 2)
    have hL_compact : IsCompact (L n m) := (K.isCompact n).inter_right hU_closed
    obtain ⟨g₀, hg1, hg2, _, hg4⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
      hL_compact isOpen_univ (subset_univ (L n m))
    let g : C_c(X, ℝ) := ⟨g₀, hasCompactSupport_def.mpr hg2⟩
    have hpt (x : X) : ((m + 1 : ℝ))⁻¹ * (L n m).indicator (fun _ ↦ (1 : ℝ)) x ≤
        g x * (p x - 1) ^ 2 := by
      by_cases hx : x ∈ L n m
      · rw [indicator_of_mem hx, mul_one, show g x = 1 from hg1 hx, one_mul]; exact hx.2
      · rw [indicator_of_notMem hx, mul_zero]; exact mul_nonneg (hg4 x).1 (sq_nonneg _)
    have hint_lo : Integrable (fun x : X ↦
        ((m + 1 : ℝ))⁻¹ * (L n m).indicator (fun _ ↦ (1 : ℝ)) x) μ :=
      ((integrableOn_const hL_compact.measure_lt_top.ne).integrable_indicator
        hL_compact.isClosed.measurableSet).const_mul _
    have hint_hi : Integrable (fun x : X ↦ g x * (p x - 1) ^ 2) μ :=
      (g.continuous.mul ((p.continuous.sub continuous_const).pow 2)
        ).integrable_of_hasCompactSupport g.hasCompactSupport.mul_right
    have hle := integral_mono hint_lo hint_hi hpt
    rw [integral_const_mul, integral_indicator hL_compact.isClosed.measurableSet,
      setIntegral_const, smul_eq_mul, mul_one, hsq g] at hle
    have hreal_zero : μ.real (L n m) = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle (by positivity)) measureReal_nonneg
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal_zero
    exact hreal_zero.resolve_right hL_compact.measure_lt_top.ne
  have hcov : {x : X | p x ≠ 1} ⊆ ⋃ n : ℕ, ⋃ m : ℕ, L n m := fun x hx ↦ by
    have hpos : 0 < (p x - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
    obtain ⟨n, hn⟩ := mem_iUnion.mp (K.iUnion_eq ▸ mem_univ x)
    exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨m, hn, by simpa [one_div] using hm.le⟩⟩
  exact measure_mono_null hcov
    (measure_iUnion_null fun n ↦ measure_iUnion_null fun m ↦ hL_null n m)

/-- **Egorov / Hamiltonian Flow Invariance of Semiclassical Defect Measures**:
let `Φ : ℝ → X ≃ₜ X` be a continuous flow of self-homeomorphisms of `X` with `Φ 0 = id`. If for
every `g : C_c(X, ℝ)` the propagated expectation `s ↦ ∫ x, g (Φ s x) ∂μ` has zero derivative on
`ℝ` (arising from `\frac{i}{ħ} [P_ħ, Op_ħ(g)] = Op_ħ({p, g}) + O(ħ)` on `o_{L^2}(ħ)` quasimodes),
then every time-`t` map `Φ t` preserves `μ`. -/
theorem measurePreserving_flow_of_deriv_integral_zero {μ : Measure X} [IsLocallyFiniteMeasure μ]
    (Φ : ℝ → X ≃ₜ X) (hΦ0 : ∀ x : X, Φ 0 x = x)
    (hderiv : ∀ (g : C_c(X, ℝ)) (s : ℝ), HasDerivAt (fun r : ℝ ↦ ∫ x, g (Φ r x) ∂μ) 0 s)
    (t : ℝ) :
    MeasurePreserving (Φ t) μ μ := by
  have _ : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  have _ : (Measure.map (Φ t) μ).Regular := Measure.Regular.map (Φ t)
  refine ⟨(Φ t).measurable, Measure.ext_of_integral_eq_on_compactlySupported_nnreal fun f ↦ ?_⟩
  rw [(Φ t).measurableEmbedding.integral_map]
  set F : ℝ → ℝ := fun r ↦ ∫ x, f.toReal (Φ r x) ∂μ
  have hconst : F t = F 0 :=
    is_const_of_deriv_eq_zero (fun r ↦ (hderiv f.toReal r).differentiableAt)
      (fun r ↦ (hderiv f.toReal r).deriv) t 0
  have h1 : F t = ∫ x, (f (Φ t x) : ℝ) ∂μ := by
    dsimp only [F]; simp_rw [CompactlySupportedContinuousMap.toReal_apply]
  have h0 : F 0 = ∫ x, (f x : ℝ) ∂μ := by
    dsimp only [F]; simp_rw [hΦ0, CompactlySupportedContinuousMap.toReal_apply]
  exact h1.symm.trans (hconst.trans h0)

end DefectMeasureTheory

/-- Manifold-independent extraction of `Op`-injectivity, spectral Cesàro convergence, and a single
index/spectral density-one subset `S ⊆ ℕ` with simultaneous cosphere and quadratic-norm
equidistribution from self-adjointness, asymptotic symbol multiplicativity, and index Cesàro
variance convergence. -/
private theorem cosphere_density_one_of_cesaro {α H₀ : Type*}
    [TopologicalSpace α] [CompactSpace α] [TopologicalSpace.SeparableSpace C(α, ℝ)]
    [MeasurableSpace α] [BorelSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure] [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    (lam : ℕ → ℝ) (hmono : Monotone lam) (htend : Tendsto lam atTop atTop)
    (φ : ℕ → H₀) (hφ : ∀ j, ‖φ j‖ = 1) (Op : C(α, ℝ) →L[ℝ] (H₀ →L[ℂ] H₀))
    (hOp_sa : ∀ a : C(α, ℝ), IsSelfAdjoint (Op a))
    (hOp_mul : ∀ a c : C(α, ℝ), Tendsto (fun j : ℕ ↦ ‖Op (a * c) (φ j) - Op a (Op c (φ j))‖)
      atTop (𝓝 0))
    (hOp_idx : ∀ a : C(α, ℝ), Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ))⁻¹ *
      ∑ j ∈ Finset.range (N + 1), ((⟪φ j, Op a (φ j)⟫_ℂ).re - ∫ w, a w ∂μ) ^ 2)
      atTop (𝓝 0)) :
    ∃ S : Set ℕ,
      Function.Injective Op ∧
      (∀ a : C(α, ℝ), Tendsto (fun Λ : ℝ ↦
        (HilbertBasis.eigenvalueCount lam Λ : ℝ)⁻¹ *
          ∑ j ∈ (HilbertBasis.finite_le_of_tendsto_atTop htend Λ).toFinset,
            ((⟪φ j, Op a (φ j)⟫_ℂ).re - ∫ w, a w ∂μ) ^ 2) atTop (𝓝 0)) ∧
      Tendsto (fun J : ℕ ↦ ((S ∩ Iio (J + 1)).ncard : ℝ) / ((J + 1 : ℝ))) atTop (𝓝 1) ∧
      Tendsto (fun Λ : ℝ ↦ ((S ∩ {j : ℕ | lam j ≤ Λ}).ncard : ℝ) /
        (HilbertBasis.eigenvalueCount lam Λ : ℝ)) atTop (𝓝 1) ∧
      (∀ a : C(α, ℝ), Tendsto (fun j : S ↦ (⟪φ j.1, Op a (φ j.1)⟫_ℂ).re) atTop
        (𝓝 (∫ w, a w ∂μ))) ∧
      (∀ a : C(α, ℝ), Tendsto (fun j : S ↦ ‖Op a (φ j.1)‖ ^ 2) atTop
        (𝓝 (∫ w, a w ^ 2 ∂μ))) := by
  obtain ⟨S, hS_L, hS_eq⟩ :=
    exists_density_one_of_cesaro_variance_zero (μ := μ) φ hφ Op hOp_idx
  have hS_inf : S.Infinite := infinite_of_ncard_div_tendsto_one hS_L
  have hOp_inj : Function.Injective Op :=
    injective_of_selfAdjoint_asympMul_cosphereQE Op φ hφ hOp_sa hOp_mul hS_inf hS_eq
  have hOp_spec (a : C(α, ℝ)) : Tendsto (fun Λ : ℝ ↦
      (HilbertBasis.eigenvalueCount lam Λ : ℝ)⁻¹ *
        ∑ j ∈ (HilbertBasis.finite_le_of_tendsto_atTop htend Λ).toFinset,
          ((⟪φ j, Op a (φ j)⟫_ℂ).re - ∫ w, a w ∂μ) ^ 2) atTop (𝓝 0) := by
    have hL : Tendsto (fun L : ℕ ↦ (L : ℝ)⁻¹ * ∑ j ∈ Finset.range L,
        ((⟪φ j, Op a (φ j)⟫_ℂ).re - ∫ w, a w ∂μ) ^ 2) atTop (𝓝 0) := by
      rw [← tendsto_add_atTop_iff_nat 1]
      exact (hOp_idx a).congr fun N ↦ by push_cast; rfl
    have hcomp := hL.comp (HilbertBasis.tendsto_eigenvalueCount_atTop hmono htend)
    exact hcomp.congr fun Λ ↦ by
      dsimp only [Function.comp_apply]
      rw [HilbertBasis.toFinset_le_eq_range hmono htend Λ]
  have hS_idx : Tendsto (fun J : ℕ ↦ ((S ∩ Iio (J + 1)).ncard : ℝ) / ((J + 1 : ℝ))) atTop (𝓝 1) :=
    (hS_L.comp (tendsto_add_atTop_nat 1)).congr fun J ↦ by
      dsimp only [Function.comp_apply]; push_cast; rfl
  have hS_spec : Tendsto (fun Λ : ℝ ↦ ((S ∩ {j : ℕ | lam j ≤ Λ}).ncard : ℝ) /
      (HilbertBasis.eigenvalueCount lam Λ : ℝ)) atTop (𝓝 1) := by
    simp_rw [HilbertBasis.setOf_le_eq_Iio hmono htend]
    exact hS_L.comp (HilbertBasis.tendsto_eigenvalueCount_atTop hmono htend)
  have hS_norm_sq (a : C(α, ℝ)) :
      Tendsto (fun j : S ↦ ‖Op a (φ j.1)‖ ^ 2) atTop (𝓝 (∫ w, a w ^ 2 ∂μ)) := by
    obtain ⟨s₀, hs₀⟩ := hS_inf.nonempty
    have _ : Nonempty S := ⟨⟨s₀, hs₀⟩⟩
    have hval : Tendsto (Subtype.val : S → ℕ) atTop atTop := by
      rw [tendsto_atTop_atTop]; intro N
      obtain ⟨s, hsS, hsN⟩ := hS_inf.exists_gt N
      exact ⟨⟨s, hsS⟩, fun j hj ↦ le_trans hsN.le hj⟩
    have hdiff := (tendsto_norm_sq_sub_re_inner_sq_of_asymp_mul Op φ hφ a
      (hOp_sa a) (hOp_mul a a)).comp hval
    have hadd := hdiff.add (hS_eq (a * a))
    rw [zero_add] at hadd
    have hint_sq : ∫ w, (a * a) w ∂μ = ∫ w, a w ^ 2 ∂μ :=
      integral_congr_ae (.of_forall fun w ↦ by simp [sq])
    rw [hint_sq] at hadd
    exact hadd.congr fun j ↦ by dsimp only [Function.comp_apply]; ring
  exact ⟨S, hOp_inj, hOp_spec, hS_idx, hS_spec, hS_eq, hS_norm_sq⟩

/-! ### 3. Liouville Probability Measure, Ergodic Geodesic Flow, and Quantum Ergodicity -/

section UnitTangentProj

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Footpoint bundle projection `π : UnitTangentBundle I M → M` as a bundled continuous map. -/
def unitTangentProj : C(UnitTangentBundle I M, M) :=
  ⟨fun w ↦ w.1.proj, (FiberBundle.continuous_proj E (TangentSpace I)).comp continuous_subtype_val⟩

/-- Pointwise evaluation of `unitTangentProj`. -/
@[simp, grind =]
theorem unitTangentProj_apply (w : UnitTangentBundle I M) :
    unitTangentProj I M w = w.1.proj := by rfl

/-- Time-`t` unit-speed geodesic flow `φ_t : SM → SM` as a bundled continuous map on a compact
boundaryless Hausdorff smooth Riemannian manifold. -/
def unitGeodesicFlowContinuous [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [CompactSpace M] [I.Boundaryless] [T2Space M] (t : ℝ) :
    C(UnitTangentBundle I M, UnitTangentBundle I M) :=
  ⟨unitGeodesicFlow I M t,
    (continuous_unitGeodesicFlow (I := I) (M := M)
      isGeodesicallyCompleteAt_of_compactSpace).comp (continuous_const.prodMk continuous_id)⟩

/-- Pointwise evaluation of `unitGeodesicFlowContinuous`. -/
@[simp, grind =]
theorem unitGeodesicFlowContinuous_apply [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [CompactSpace M] [I.Boundaryless] [T2Space M] (t : ℝ) (w : UnitTangentBundle I M) :
    unitGeodesicFlowContinuous I M t w = unitGeodesicFlow I M t w := by rfl

end UnitTangentProj

section ManifoldQuantumErgodicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

attribute [local instance] PaperLib.Geometry.Riemannian.secondCountableTopology_tangentBundle

/-- Canonical **normalized Liouville probability measure** on `UnitTangentBundle I M`:
`μ_L^{\mathrm{prob}} = (μ_L(SM))⁻¹ • μ_L`. -/
def unitTangentLiouvilleProbMeasure : Measure (UnitTangentBundle I M) :=
  (unitTangentLiouvilleMeasure I M univ)⁻¹ • unitTangentLiouvilleMeasure I M

/-- Definitional expansion of `unitTangentLiouvilleProbMeasure`. -/
theorem unitTangentLiouvilleProbMeasure_def :
    unitTangentLiouvilleProbMeasure I M =
      (unitTangentLiouvilleMeasure I M univ)⁻¹ • unitTangentLiouvilleMeasure I M := by rfl

/-- Strict positivity and finiteness of `unitTangentLiouvilleMeasure I M univ` on any nonempty
compact smooth Riemannian manifold of dimension `1 ≤ finrank ℝ E`. -/
theorem unitTangentLiouvilleMeasure_univ_pos_and_lt_top [CompactSpace M] [Nonempty M]
    (hd : 1 ≤ Module.finrank ℝ E) :
    0 < unitTangentLiouvilleMeasure I M univ ∧ unitTangentLiouvilleMeasure I M univ < ⊤ := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
    (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
  rw [unitTangentLiouvilleMeasure_univ]
  have hvol_pos : 0 < TauCeti.riemannianVolume I M univ :=
    isOpen_univ.measure_pos (TauCeti.riemannianVolume I M) Set.univ_nonempty
  have hvol_lt : TauCeti.riemannianVolume I M univ < ⊤ := measure_lt_top _ _
  exact ⟨ENNReal.mul_pos (unitSphereSurfaceMeasure_pos hd).ne' hvol_pos.ne',
    ENNReal.mul_lt_top (unitSphereSurfaceMeasure_lt_top _) hvol_lt⟩

/-- On any nonempty compact smooth Riemannian manifold of dimension `1 ≤ finrank ℝ E`,
`unitTangentLiouvilleProbMeasure I M` is a probability measure. -/
theorem isProbabilityMeasure_unitTangentLiouvilleProbMeasure [CompactSpace M] [Nonempty M]
    (hd : 1 ≤ Module.finrank ℝ E) :
    IsProbabilityMeasure (unitTangentLiouvilleProbMeasure I M) := by
  obtain ⟨hpos, hlt⟩ := unitTangentLiouvilleMeasure_univ_pos_and_lt_top I M hd
  refine ⟨?_⟩
  rw [unitTangentLiouvilleProbMeasure_def, smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel hpos.ne' hlt.ne]

/-- Liouville invariance of `unitTangentLiouvilleProbMeasure I M` under `unitGeodesicFlow` on any
compact boundaryless Hausdorff smooth Riemannian manifold of dimension `1 ≤ finrank ℝ E`. -/
theorem measurePreserving_unitGeodesicFlow_probMeasure [CompactSpace M] [I.Boundaryless] [T2Space M]
    (hd : 1 ≤ Module.finrank ℝ E) (t : ℝ) :
    MeasurePreserving (unitGeodesicFlow I M t)
      (unitTangentLiouvilleProbMeasure I M) (unitTangentLiouvilleProbMeasure I M) :=
  (measurePreserving_unitGeodesicFlow (I := I) (M := M) hd
    isGeodesicallyCompleteAt_of_compactSpace t).smul_measure _

/-- **Spatial pushforward identity for `unitTangentLiouvilleProbMeasure`**:
integrating a continuous base function `f ∘ π` against `unitTangentLiouvilleProbMeasure I M`
yields its normalized Riemannian volume average `Vol_g(M)⁻¹ ∫_M f dV_g`. -/
theorem integral_comp_unitTangentProj_probMeasure [CompactSpace M]
    (hd : 1 ≤ Module.finrank ℝ E) (f : C(M, ℝ)) :
    (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
       (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
     ∫ w, f (unitTangentProj I M w) ∂unitTangentLiouvilleProbMeasure I M =
       (TauCeti.riemannianVolume I M univ).toReal⁻¹ *
         ∫ p : M, f p ∂TauCeti.riemannianVolume I M) := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
    (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have _ : CompactSpace (UnitTangentBundle I M) := compactSpace_unitTangentBundle I M
  have hf_int : Integrable (fun w ↦ f (unitTangentProj I M w))
      (unitTangentLiouvilleMeasure I M) :=
    (f.continuous.comp (unitTangentProj I M).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [unitTangentLiouvilleProbMeasure_def, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_inv, unitTangentLiouvilleMeasure_univ, ENNReal.toReal_mul,
    integral_unitTangentLiouvilleMeasure hf_int]
  have hfib : ∀ p : M,
      (let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
       have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
       ∫ _ : Metric.sphere (0 : TangentSpace I p) 1,
         f p ∂Measure.toSphere (volume : Measure (TangentSpace I p))) =
      (unitSphereSurfaceMeasure (Module.finrank ℝ E)).toReal * f p := fun p ↦ by
    let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
    have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
    have h := riemannianSphereFiberLIntegral_comp_proj (I := I) (M := M) (fun _ ↦ 1) p
    rw [mul_one, riemannianSphereFiberLIntegral_def, lintegral_const, one_mul] at h
    rw [integral_const, smul_eq_mul, measureReal_def, h]
  simp_rw [unitTangentProj_apply, hfib, integral_const_mul]
  have hsph_ne : (unitSphereSurfaceMeasure (Module.finrank ℝ E)).toReal ≠ 0 :=
    (unitSphereSurfaceMeasure_toReal_pos hd).ne'
  set S_vol := (unitSphereSurfaceMeasure (Module.finrank ℝ E)).toReal
  set M_vol := (TauCeti.riemannianVolume I M univ).toReal
  set J_int := ∫ p : M, f p ∂TauCeti.riemannianVolume I M
  rw [mul_inv, show S_vol⁻¹ * M_vol⁻¹ * (S_vol * J_int) =
    (S_vol⁻¹ * S_vol) * (M_vol⁻¹ * J_int) by ring, inv_mul_cancel₀ hsph_ne, one_mul]

/-- **Ergodicity of the unit-speed geodesic flow** on `UnitTangentBundle I M` with respect to
Liouville measure: every measurable subset of `SM` that is almost-everywhere invariant under
`unitGeodesicFlow I M t` for all `t : ℝ` is either null or conull. -/
def IsErgodicGeodesicFlow [I.Boundaryless] [T2Space M] : Prop :=
  ∀ ⦃s : Set (UnitTangentBundle I M)⦄, MeasurableSet s →
    (∀ t : ℝ, unitGeodesicFlow I M t ⁻¹' s =ᵐ[unitTangentLiouvilleMeasure I M] s) →
    unitTangentLiouvilleMeasure I M s = 0 ∨ unitTangentLiouvilleMeasure I M sᶜ = 0

/-- Definitional expansion of `IsErgodicGeodesicFlow`. -/
theorem isErgodicGeodesicFlow_def [I.Boundaryless] [T2Space M] :
    IsErgodicGeodesicFlow I M ↔
      ∀ ⦃s : Set (UnitTangentBundle I M)⦄, MeasurableSet s →
        (∀ t : ℝ, unitGeodesicFlow I M t ⁻¹' s =ᵐ[unitTangentLiouvilleMeasure I M] s) →
        unitTangentLiouvilleMeasure I M s = 0 ∨ unitTangentLiouvilleMeasure I M sᶜ = 0 := by rfl

/-- **Continuous Koopman uniqueness under ergodic geodesic flow**:
on any nonempty compact boundaryless Hausdorff smooth Riemannian manifold `(M, g)` of dimension
`1 ≤ finrank ℝ E` satisfying `IsErgodicGeodesicFlow I M`, every continuous function
`f : C(UnitTangentBundle I M, ℝ)` invariant under `unitGeodesicFlow I M` is identically equal to
its normalized Liouville integral. -/
theorem eq_const_of_geodesicFlow_invariant_of_ergodic [CompactSpace M] [Nonempty M]
    [I.Boundaryless] [T2Space M] (hd : 1 ≤ Module.finrank ℝ E)
    (herg : IsErgodicGeodesicFlow I M) (f : C(UnitTangentBundle I M, ℝ))
    (hinv : ∀ (t : ℝ) (w : UnitTangentBundle I M), f (unitGeodesicFlow I M t w) = f w) :
    ∀ w : UnitTangentBundle I M,
      f w = ∫ u, f u ∂unitTangentLiouvilleProbMeasure I M := by
  have _ : BorelSpace (UnitTangentBundle I M) :=
    Subtype.borelSpace (fun z : TangentBundle I M ↦ z ∈ unitTangentSet I M)
  have _ : (unitTangentLiouvilleMeasure I M).IsOpenPosMeasure :=
    isOpenPosMeasure_unitTangentLiouvilleMeasure (I := I) (M := M) hd
  have _ : IsProbabilityMeasure (unitTangentLiouvilleProbMeasure I M) :=
    isProbabilityMeasure_unitTangentLiouvilleProbMeasure I M hd
  have hconst : ∀ w₁ w₂ : UnitTangentBundle I M, f w₁ = f w₂ := by
    have hle (w₁ w₂ : UnitTangentBundle I M) : f w₁ ≤ f w₂ := by
      by_contra hgt; push Not at hgt
      set c : ℝ := (f w₂ + f w₁) / 2
      let s : Set (UnitTangentBundle I M) := {u | f u ≤ c}
      have hs_meas : MeasurableSet s := (isClosed_le f.continuous continuous_const).measurableSet
      have hs_inv (t : ℝ) :
          unitGeodesicFlow I M t ⁻¹' s =ᵐ[unitTangentLiouvilleMeasure I M] s := by
        have hEq : unitGeodesicFlow I M t ⁻¹' s = s := by
          ext u; simp only [s, mem_preimage, mem_ofPred_eq, hinv t u]
        rw [hEq, MeasureTheory.ae_eq_set]
        simp
      have hpos_s : 0 < unitTangentLiouvilleMeasure I M s :=
        ((isOpen_lt f.continuous continuous_const).measure_pos
          (unitTangentLiouvilleMeasure I M) ⟨w₂, by dsimp [c]; linarith⟩).trans_le
          (measure_mono fun u (hu : f u < c) ↦ le_of_lt hu)
      have hpos_sc : 0 < unitTangentLiouvilleMeasure I M sᶜ := by
        rw [show sᶜ = {u : UnitTangentBundle I M | c < f u} by ext u; simp [s]]
        exact (isOpen_lt continuous_const f.continuous).measure_pos
          (unitTangentLiouvilleMeasure I M) ⟨w₁, by dsimp [c]; linarith⟩
      exact (herg hs_meas hs_inv).elim hpos_s.ne' hpos_sc.ne'
    exact fun w₁ w₂ ↦ le_antisymm (hle w₁ w₂) (hle w₂ w₁)
  intro w
  rw [show (fun u : UnitTangentBundle I M ↦ f u) = fun _ ↦ f w from funext fun u ↦ hconst u w,
    integral_const, probReal_univ, one_smul]

/-- **Semiclassical eigenvalue counting function**
`N_{\mathrm{sc}}(ħ) = \#\{k \in \mathbb{N} \mid ħ^2 \lambda_k \le 1\}
  = \mathrm{spectralCountingFunction}(\lambda, ħ^{-2})`. -/
def semiclassicalEigenvalueCount (lam : ℕ → ℝ) (ħ : ℝ) : ℕ :=
  spectralCountingFunction lam (ħ⁻¹ ^ 2)

/-- Definitional expansion of `semiclassicalEigenvalueCount`. -/
theorem semiclassicalEigenvalueCount_def (lam : ℕ → ℝ) (ħ : ℝ) :
    semiclassicalEigenvalueCount lam ħ =
      spectralCountingFunction lam (ħ⁻¹ ^ 2) := by rfl

omit [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)] in
/-- **Semiclassical Hörmander–Weyl Counting Law with Sharp `O(ħ^{1-m})` Remainder**
(`@[megatheorem_corollary]` of `PaperLib.Analysis.Spectral.hormander_weyl_counting_remainder`):
on any nonempty closed smooth Riemannian manifold `(M, g)` of dimension `m ≥ 1`,
`N_{\mathrm{sc}}(ħ) = \mathrm{weylConstant}(m)\,\mathrm{Vol}_g(M)\,ħ^{-m} + O(ħ^{1-m})`
as `ħ → 0^+`. -/
@[megatheorem_corollary]
theorem semiclassical_weyl_counting_remainder [CompactSpace M] [Nonempty M]
    [I.Boundaryless] [T2Space M]
    {m : ℕ} (hdim : Module.finrank ℝ E = m) (hm : 1 ≤ m) :
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ħ in 𝓝[>] (0 : ℝ),
      |(semiclassicalEigenvalueCount (laplaceEigenvalue I M) ħ : ℝ) -
        weylConstant m * (TauCeti.riemannianVolume I M univ).toReal *
          ħ ^ (-(m : ℝ))| ≤ C * ħ ^ (1 - (m : ℝ)) := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨C, hC, hev⟩ := hormander_weyl_counting_remainder I M hdim hm
  have htend_inv2 : Tendsto (fun ħ : ℝ ↦ ħ⁻¹ ^ 2) (𝓝[>] (0 : ℝ)) atTop := by
    have hinv : Tendsto (fun ħ : ℝ ↦ ħ⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
    exact (Filter.Tendsto.atTop_mul_atTop₀ hinv hinv).congr fun ħ ↦ (sq ħ⁻¹).symm
  refine ⟨C, hC, ?_⟩
  filter_upwards [htend_inv2.eventually hev, self_mem_nhdsWithin] with ħ hħ hħ_mem
  have hħ_pos : 0 < ħ := hħ_mem
  have hpow (r : ℝ) : (ħ⁻¹ ^ 2) ^ r = ħ ^ (-2 * r) := by
    rw [← Real.rpow_natCast ħ⁻¹ 2, ← Real.rpow_mul (inv_nonneg.mpr hħ_pos.le),
      Real.inv_rpow hħ_pos.le, ← Real.rpow_neg hħ_pos.le]
    congr 1; push_cast; ring
  have hpow1 : (ħ⁻¹ ^ 2) ^ ((m : ℝ) / 2) = ħ ^ (-(m : ℝ)) := by rw [hpow]; congr 1; ring
  have hpow2 : (ħ⁻¹ ^ 2) ^ (((m : ℝ) - 1) / 2) = ħ ^ (1 - (m : ℝ)) := by rw [hpow]; congr 1; ring
  simpa only [semiclassicalEigenvalueCount_def, hpow1, hpow2] using hħ

omit [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)] in
/-- **Leading Semiclassical Weyl Asymptotic** (`@[megatheorem_corollary]` of
`PaperLib.Analysis.Spectral.hormander_weyl_counting_remainder`):
`ħ^m N_{\mathrm{sc}}(ħ) \to \mathrm{weylConstant}(m)\,\mathrm{Vol}_g(M)` as `ħ → 0^+`. -/
@[megatheorem_corollary]
theorem tendsto_semiclassical_weyl_counting [CompactSpace M] [Nonempty M]
    [I.Boundaryless] [T2Space M]
    {m : ℕ} (hdim : Module.finrank ℝ E = m) (hm : 1 ≤ m) :
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    Tendsto (fun ħ : ℝ ↦ ħ ^ (m : ℝ) *
      (semiclassicalEigenvalueCount (laplaceEigenvalue I M) ħ : ℝ))
      (𝓝[>] (0 : ℝ))
      (𝓝 (weylConstant m * (TauCeti.riemannianVolume I M univ).toReal)) := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨C, _, hev⟩ := semiclassical_weyl_counting_remainder I M hdim hm
  set W := weylConstant m * (TauCeti.riemannianVolume I M univ).toReal
  have hbound : ∀ᶠ ħ in 𝓝[>] (0 : ℝ),
      ‖ħ ^ (m : ℝ) *
          (semiclassicalEigenvalueCount (laplaceEigenvalue I M) ħ : ℝ) - W‖ ≤
        C * ħ := by
    filter_upwards [hev, self_mem_nhdsWithin] with ħ hħ hħ_mem
    have hħ_pos : 0 < ħ := hħ_mem
    have hmul1 : ħ ^ (m : ℝ) * ħ ^ (-(m : ℝ)) = 1 := by
      rw [← Real.rpow_add hħ_pos, add_neg_cancel, Real.rpow_zero]
    have hmul2 : ħ ^ (m : ℝ) * ħ ^ (1 - (m : ℝ)) = ħ := by
      rw [← Real.rpow_add hħ_pos, show (m : ℝ) + (1 - (m : ℝ)) = 1 by ring, Real.rpow_one]
    have hdiff : ħ ^ (m : ℝ) *
          (semiclassicalEigenvalueCount (laplaceEigenvalue I M) ħ : ℝ) - W =
        ħ ^ (m : ℝ) * ((semiclassicalEigenvalueCount (laplaceEigenvalue I M) ħ : ℝ) -
          W * ħ ^ (-(m : ℝ))) := by
      rw [mul_sub, show ħ ^ (m : ℝ) * (W * ħ ^ (-(m : ℝ))) =
        W * (ħ ^ (m : ℝ) * ħ ^ (-(m : ℝ))) by ring, hmul1, mul_one]
    rw [Real.norm_eq_abs, hdiff, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hħ_pos _)]
    exact (mul_le_mul_of_nonneg_left hħ (Real.rpow_nonneg hħ_pos.le _)).trans_eq
      (by rw [← mul_assoc, mul_comm _ C, mul_assoc, hmul2])
  have htend0 : Tendsto (fun ħ : ℝ ↦ C * ħ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous fun ħ : ℝ ↦ C * ħ := continuous_const.mul continuous_id
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [← tendsto_sub_nhds_zero_iff]
  exact squeeze_zero_norm' hbound htend0

/-- **Schnirelman–Zelditch–Colin de Verdière Quantum Ergodicity Theorem**:
on any nonempty closed smooth Riemannian manifold `(M, g)` (`1 ≤ finrank ℝ E`) with ergodic
`unitGeodesicFlow` (`IsErgodicGeodesicFlow I M`), there exists a basis-independent unital,
self-adjoint, positive continuous linear Friedrichs quantization
`Op : C(SM, ℝ) →L[ℝ] (L²(M, ℂ) →L[ℂ] L²(M, ℂ))` such that for every orthonormal Laplace–Beltrami
eigenbasis `(lam, e, b)` (with complexified states `φ_j = Complex.ofRealCLM.compLp (b j)`):
1. **Strong spatial pullback compatibility**:
   `‖Op (f ∘ π) φ_j - M_f φ_j‖ → 0` for all `f ∈ C(M, ℝ)`;
2. **Asymptotic symbol multiplicativity**: `‖Op (a * c) φ_j - Op a (Op c φ_j)‖ → 0` for all
   `a, c ∈ C(SM, ℝ)` (ruling out fiber-averaging spatial collapse);
3. **Egorov geodesic-flow invariance**: `Re ⟪φ_j, Op (a ∘ φ_t) φ_j⟫ - Re ⟪φ_j, Op a φ_j⟫ → 0` for
   all `a ∈ C(SM, ℝ)` and `t ∈ ℝ`;
4. **Cesàro quantum ergodicity**: `((N + 1)⁻¹ ∑_{j ≤ N} (Re ⟪φ_j, Op a φ_j⟫ - ∫ a dμ_L)^2) → 0`
   for all `a ∈ C(SM, ℝ)`.

Citations:
* A. I. Schnirelman, *Ergodic properties of eigenfunctions*, Uspekhi Mat. Nauk 29 (1974), no. 6,
  181–182.
* Y. Colin de Verdière, *Ergodicité et fonctions propres du laplacien*, Comm. Math. Phys. 102
  (1985), no. 3, 497–502, Théorème 0.1 & Proposition 1.1.
* S. Zelditch, *Uniform distribution of eigenfunctions on compact hyperbolic surfaces*, Duke Math.
  J. 55 (1987), no. 4, 919–941, Theorem 2.
* M. Zworski, *Semiclassical Analysis*, GSM 138, Amer. Math. Soc., 2012, Theorem 15.5. -/
megatheorem quantum_ergodicity_schnirelman_zelditch [CompactSpace M] [Nonempty M] [I.Boundaryless]
    [T2Space M] (hd : 1 ≤ Module.finrank ℝ E) (herg : IsErgodicGeodesicFlow I M) :
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    ∃ Op : C(UnitTangentBundle I M, ℝ) →L[ℝ]
        (Lp ℂ 2 (TauCeti.riemannianVolume I M) →L[ℂ] Lp ℂ 2 (TauCeti.riemannianVolume I M)),
      Op 1 = ContinuousLinearMap.id ℂ (Lp ℂ 2 (TauCeti.riemannianVolume I M)) ∧
      (∀ a : C(UnitTangentBundle I M, ℝ), IsSelfAdjoint (Op a)) ∧
      (∀ a : C(UnitTangentBundle I M, ℝ), (∀ w, 0 ≤ a w) →
        ∀ u : Lp ℂ 2 (TauCeti.riemannianVolume I M), 0 ≤ (⟪u, Op a u⟫_ℂ).re) ∧
      (∀ (lam : ℕ → ℝ) (e : ℕ → SobolevH1 I M)
        (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (TauCeti.riemannianVolume I M))),
        Monotone lam → Tendsto lam atTop atTop → (∀ j, b j = SobolevH1.toLp (e j)) →
        (∀ j (v : SobolevH1 I M),
          SobolevH1.dirichletForm (e j) v = lam j * ⟪SobolevH1.toLp (e j), SobolevH1.toLp v⟫_ℝ) →
        (∀ f : C(M, ℝ), Tendsto (fun j : ℕ ↦
            ‖Op (f.comp (unitTangentProj I M)) (Complex.ofRealCLM.compLp (b j)) -
              spatialMulLpCLM (TauCeti.riemannianVolume I M) f
                (Complex.ofRealCLM.compLp (b j))‖) atTop (𝓝 0)) ∧
        (∀ a c : C(UnitTangentBundle I M, ℝ), Tendsto (fun j : ℕ ↦
            ‖Op (a * c) (Complex.ofRealCLM.compLp (b j)) -
              Op a (Op c (Complex.ofRealCLM.compLp (b j)))‖) atTop (𝓝 0)) ∧
        (∀ (a : C(UnitTangentBundle I M, ℝ)) (t : ℝ), Tendsto (fun j : ℕ ↦
            (⟪Complex.ofRealCLM.compLp (b j), Op (a.comp (unitGeodesicFlowContinuous I M t))
              (Complex.ofRealCLM.compLp (b j))⟫_ℂ).re -
              (⟪Complex.ofRealCLM.compLp (b j),
                Op a (Complex.ofRealCLM.compLp (b j))⟫_ℂ).re) atTop (𝓝 0)) ∧
        (∀ a : C(UnitTangentBundle I M, ℝ), Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ))⁻¹ *
            ∑ j ∈ Finset.range (N + 1), ((⟪Complex.ofRealCLM.compLp (b j),
              Op a (Complex.ofRealCLM.compLp (b j))⟫_ℂ).re -
              ∫ w, a w ∂unitTangentLiouvilleProbMeasure I M) ^ 2) atTop (𝓝 0)))

/-- **Simultaneous Density-One Cosphere Equidistribution** (`@[megatheorem_corollary]` of
`quantum_ergodicity_schnirelman_zelditch`): produces an injective, self-adjoint, positive,
unital quantization `Op` satisfying strong spatial pullback compatibility, asymptotic symbol
multiplicativity, Egorov geodesic-flow invariance, and vanishing spectral Cesàro variance,
together with a single subset `S ⊆ ℕ` of index and spectral density `1` along which both
`Re ⟪φ_j, Op a φ_j⟫ → ∫ a dμ_L` and `‖Op a φ_j‖² → ∫ a² dμ_L` simultaneously for all
`a ∈ C(UnitTangentBundle I M, ℝ)`. -/
@[megatheorem_corollary]
theorem exists_density_one_cosphere_equidistribution
    [CompactSpace M] [Nonempty M] [I.Boundaryless] [T2Space M]
    (hd : 1 ≤ Module.finrank ℝ E) (herg : IsErgodicGeodesicFlow I M) :
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    ∀ (lam : ℕ → ℝ) (e : ℕ → SobolevH1 I M)
      (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (TauCeti.riemannianVolume I M))),
      Monotone lam → ∀ htend : Tendsto lam atTop atTop, (∀ j, b j = SobolevH1.toLp (e j)) →
      (∀ j (v : SobolevH1 I M), SobolevH1.dirichletForm (e j) v =
          lam j * ⟪SobolevH1.toLp (e j), SobolevH1.toLp v⟫_ℝ) →
      ∃ (Op : C(UnitTangentBundle I M, ℝ) →L[ℝ]
          (Lp ℂ 2 (TauCeti.riemannianVolume I M) →L[ℂ]
            Lp ℂ 2 (TauCeti.riemannianVolume I M))) (S : Set ℕ),
        Op 1 = ContinuousLinearMap.id ℂ (Lp ℂ 2 (TauCeti.riemannianVolume I M)) ∧
        (∀ a : C(UnitTangentBundle I M, ℝ), IsSelfAdjoint (Op a)) ∧
        Function.Injective Op ∧
        (∀ f : C(M, ℝ), Tendsto (fun j : ℕ ↦
            ‖Op (f.comp (unitTangentProj I M)) (Complex.ofRealCLM.compLp (b j)) -
              spatialMulLpCLM (TauCeti.riemannianVolume I M) f
                (Complex.ofRealCLM.compLp (b j))‖) atTop (𝓝 0)) ∧
        (∀ a c : C(UnitTangentBundle I M, ℝ), Tendsto (fun j : ℕ ↦
            ‖Op (a * c) (Complex.ofRealCLM.compLp (b j)) -
              Op a (Op c (Complex.ofRealCLM.compLp (b j)))‖) atTop (𝓝 0)) ∧
        (∀ (a : C(UnitTangentBundle I M, ℝ)) (t : ℝ), Tendsto (fun j : ℕ ↦
            (⟪Complex.ofRealCLM.compLp (b j),
              Op (a.comp (unitGeodesicFlowContinuous I M t))
                (Complex.ofRealCLM.compLp (b j))⟫_ℂ).re -
              (⟪Complex.ofRealCLM.compLp (b j),
                Op a (Complex.ofRealCLM.compLp (b j))⟫_ℂ).re) atTop (𝓝 0)) ∧
        (∀ a : C(UnitTangentBundle I M, ℝ), Tendsto (fun Λ : ℝ ↦
            (HilbertBasis.eigenvalueCount lam Λ : ℝ)⁻¹ *
              ∑ j ∈ (HilbertBasis.finite_le_of_tendsto_atTop htend Λ).toFinset,
                ((⟪Complex.ofRealCLM.compLp (b j),
                  Op a (Complex.ofRealCLM.compLp (b j))⟫_ℂ).re -
                  ∫ w, a w ∂unitTangentLiouvilleProbMeasure I M) ^ 2) atTop (𝓝 0)) ∧
        Tendsto (fun J : ℕ ↦ ((S ∩ Iio (J + 1)).ncard : ℝ) / ((J + 1 : ℝ))) atTop (𝓝 1) ∧
        Tendsto (fun Λ : ℝ ↦ ((S ∩ {j : ℕ | lam j ≤ Λ}).ncard : ℝ) /
            (HilbertBasis.eigenvalueCount lam Λ : ℝ)) atTop (𝓝 1) ∧
        (∀ a : C(UnitTangentBundle I M, ℝ),
          Tendsto (fun j : S ↦
            (⟪Complex.ofRealCLM.compLp (b j.1),
              Op a (Complex.ofRealCLM.compLp (b j.1))⟫_ℂ).re) atTop
            (𝓝 (∫ w, a w ∂unitTangentLiouvilleProbMeasure I M))) ∧
        (∀ a : C(UnitTangentBundle I M, ℝ),
          Tendsto (fun j : S ↦
            ‖Op a (Complex.ofRealCLM.compLp (b j.1))‖ ^ 2) atTop
            (𝓝 (∫ w, a w ^ 2 ∂unitTangentLiouvilleProbMeasure I M))) := by
  intro _ lam e b hmono htend hb heig
  have _ : CompactSpace (UnitTangentBundle I M) := compactSpace_unitTangentBundle I M
  have _ : BorelSpace (UnitTangentBundle I M) :=
    Subtype.borelSpace (fun z : TangentBundle I M ↦ z ∈ unitTangentSet I M)
  have _ : IsProbabilityMeasure (unitTangentLiouvilleProbMeasure I M) :=
    isProbabilityMeasure_unitTangentLiouvilleProbMeasure I M hd
  have _ : (unitTangentLiouvilleMeasure I M).IsOpenPosMeasure :=
    isOpenPosMeasure_unitTangentLiouvilleMeasure (I := I) (M := M) hd
  have _ : (unitTangentLiouvilleProbMeasure I M).IsOpenPosMeasure := by
    obtain ⟨_, hlt⟩ := unitTangentLiouvilleMeasure_univ_pos_and_lt_top I M hd
    refine ⟨fun U hU hne ↦ ?_⟩
    rw [unitTangentLiouvilleProbMeasure_def, smul_apply, smul_eq_mul]
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr hlt.ne)
      (hU.measure_pos (unitTangentLiouvilleMeasure I M) hne).ne'
  obtain ⟨Op, hOp1, hOp_sa, _, hOp_basis⟩ :=
    quantum_ergodicity_schnirelman_zelditch I M hd herg
  obtain ⟨hOp_spat, hOp_mul, hOp_egorov, hOp_idx⟩ := hOp_basis lam e b hmono htend hb heig
  have hφ_norm (j : ℕ) : ‖Complex.ofRealCLM.compLp (b j)‖ = 1 := by
    rw [norm_complexOfRealCLM_compLp, b.orthonormal.1 j]
  obtain ⟨S, hOp_inj, hOp_spec, hS_idx, hS_spec, hS_eq, hS_norm_sq⟩ :=
    cosphere_density_one_of_cesaro (μ := unitTangentLiouvilleProbMeasure I M) lam hmono htend
      (fun j ↦ Complex.ofRealCLM.compLp (b j)) hφ_norm Op hOp_sa hOp_mul hOp_idx
  exact ⟨Op, S, hOp1, hOp_sa, hOp_inj, hOp_spat, hOp_mul, hOp_egorov, hOp_spec, hS_idx, hS_spec,
    hS_eq, hS_norm_sq⟩

/-- **Simultaneous Density-One Spatial Eigenfunction Equidistribution** (`@[megatheorem_corollary]`
of `quantum_ergodicity_schnirelman_zelditch`): `∫_M f |e_j|^2 dV_g → Vol_g(M)⁻¹ ∫_M f dV_g` along a
single density-one subset `S ⊆ ℕ` simultaneously for all `f ∈ C(M, ℝ)`. -/
@[megatheorem_corollary]
theorem exists_density_one_spatial_equidistribution
    [CompactSpace M] [Nonempty M] [I.Boundaryless] [T2Space M]
    (hd : 1 ≤ Module.finrank ℝ E) (herg : IsErgodicGeodesicFlow I M) :
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    ∀ (lam : ℕ → ℝ) (e : ℕ → SobolevH1 I M)
      (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (TauCeti.riemannianVolume I M))),
      Monotone lam → Tendsto lam atTop atTop → (∀ j, b j = SobolevH1.toLp (e j)) →
      (∀ j (v : SobolevH1 I M), SobolevH1.dirichletForm (e j) v =
          lam j * ⟪SobolevH1.toLp (e j), SobolevH1.toLp v⟫_ℝ) →
      ∃ S : Set ℕ,
        Tendsto (fun J : ℕ ↦ ((S ∩ Iio (J + 1)).ncard : ℝ) / ((J + 1 : ℝ))) atTop (𝓝 1) ∧
        Tendsto (fun Λ : ℝ ↦ ((S ∩ {j : ℕ | lam j ≤ Λ}).ncard : ℝ) /
            (HilbertBasis.eigenvalueCount lam Λ : ℝ)) atTop (𝓝 1) ∧
        ∀ f : C(M, ℝ), Tendsto (fun j : S ↦
            ∫ x, f x * (SobolevH1.toLp (e j.1) x) ^ 2 ∂TauCeti.riemannianVolume I M) atTop
          (𝓝 ((TauCeti.riemannianVolume I M univ).toReal⁻¹ *
            ∫ x, f x ∂TauCeti.riemannianVolume I M)) := by
  dsimp only
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  intro lam e b hmono htend hb heig
  obtain ⟨Op, S, _, _, _, hOp_spat, _, _, _, hS_idx, hS_spec, hS_eq, _⟩ :=
    exists_density_one_cosphere_equidistribution I M hd herg lam e b hmono htend hb heig
  have hS_inf : S.Infinite := by
    have hL : Tendsto (fun L : ℕ ↦ ((S ∩ Iio L).ncard : ℝ) / (L : ℝ)) atTop (𝓝 1) := by
      rw [← tendsto_add_atTop_iff_nat 1]
      exact hS_idx.congr fun J ↦ by push_cast; rfl
    exact infinite_of_ncard_div_tendsto_one hL
  obtain ⟨s₀, hs₀⟩ := hS_inf.nonempty
  have : Nonempty S := ⟨⟨s₀, hs₀⟩⟩
  have hval_atTop : Tendsto (Subtype.val : S → ℕ) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro N
    obtain ⟨s, hsS, hsN⟩ := hS_inf.exists_gt N
    exact ⟨⟨s, hsS⟩, fun j hj ↦ le_trans hsN.le hj⟩
  refine ⟨S, hS_idx, hS_spec, fun f ↦ ?_⟩
  have hOp_comp : Tendsto (fun j : ℕ ↦
      (⟪Complex.ofRealCLM.compLp (b j),
        Op (f.comp (unitTangentProj I M)) (Complex.ofRealCLM.compLp (b j))⟫_ℂ).re -
        ∫ x, f x * (SobolevH1.toLp (e j) x) ^ 2 ∂TauCeti.riemannianVolume I M) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j ↦ ?_) (hOp_spat f)
    rw [← hb j, ← re_inner_spatialMulLpCLM_ofReal (TauCeti.riemannianVolume I M) f (b j),
      ← Complex.sub_re, ← inner_sub_right, Real.norm_eq_abs]
    calc |(⟪Complex.ofRealCLM.compLp (b j),
            Op (f.comp (unitTangentProj I M)) (Complex.ofRealCLM.compLp (b j)) -
              spatialMulLpCLM (TauCeti.riemannianVolume I M) f
                (Complex.ofRealCLM.compLp (b j))⟫_ℂ).re|
        ≤ ‖⟪Complex.ofRealCLM.compLp (b j),
            Op (f.comp (unitTangentProj I M)) (Complex.ofRealCLM.compLp (b j)) -
              spatialMulLpCLM (TauCeti.riemannianVolume I M) f
                (Complex.ofRealCLM.compLp (b j))⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖Complex.ofRealCLM.compLp (b j)‖ *
            ‖Op (f.comp (unitTangentProj I M)) (Complex.ofRealCLM.compLp (b j)) -
              spatialMulLpCLM (TauCeti.riemannianVolume I M) f
                (Complex.ofRealCLM.compLp (b j))‖ := norm_inner_le_norm _ _
      _ = ‖Op (f.comp (unitTangentProj I M)) (Complex.ofRealCLM.compLp (b j)) -
            spatialMulLpCLM (TauCeti.riemannianVolume I M) f
              (Complex.ofRealCLM.compLp (b j))‖ := by
          rw [norm_complexOfRealCLM_compLp, b.orthonormal.1 j, one_mul]
  have h1 := hS_eq (f.comp (unitTangentProj I M))
  simp only [ContinuousMap.comp_apply] at h1
  rw [integral_comp_unitTangentProj_probMeasure I M hd f] at h1
  have hsub := h1.sub (hOp_comp.comp hval_atTop)
  rw [sub_zero] at hsub
  exact hsub.congr fun j ↦ by dsimp only [Function.comp_apply]; ring

end ManifoldQuantumErgodicity

/-! ### 4. Concrete Coherent-State Dirac Concentration and Non-Ergodic Sharpness Witnesses -/

section CoherentPointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Semiclassical Gaussian coherent wavepacket** centered at `(x₀, ξ₀) ∈ T^* E`:
`u_ħ(x) = (π ħ)^{-d/4} \exp\bigl(\frac{i}{ħ} ⟪x, ξ₀⟫ - \frac{‖x - x₀‖^2}{2ħ}\bigr)`. -/
def coherentStateWavepacket (ħ : ℝ) (x₀ ξ₀ x : E) : ℂ :=
  (((Real.pi * ħ) ^ (-((Module.finrank ℝ E : ℝ) / 4)) : ℝ) : ℂ) *
    Complex.exp ((Complex.I / (ħ : ℂ)) * (⟪x, ξ₀⟫_ℝ : ℂ) -
      ((‖x - x₀‖ ^ 2 / (2 * ħ) : ℝ) : ℂ))

/-- Definitional expansion of `coherentStateWavepacket`. -/
theorem coherentStateWavepacket_def (ħ : ℝ) (x₀ ξ₀ x : E) :
    coherentStateWavepacket ħ x₀ ξ₀ x =
      (((Real.pi * ħ) ^ (-((Module.finrank ℝ E : ℝ) / 4)) : ℝ) : ℂ) *
        Complex.exp ((Complex.I / (ħ : ℂ)) * (⟪x, ξ₀⟫_ℝ : ℂ) -
          ((‖x - x₀‖ ^ 2 / (2 * ħ) : ℝ) : ℂ)) := by rfl

/-- Pointwise squared modulus of `coherentStateWavepacket`: for `0 < ħ`,
`‖u_ħ(x)‖^2 = (π ħ)^{-d/2} \exp(-‖x - x₀‖^2 / ħ)`. -/
theorem norm_sq_coherentStateWavepacket {ħ : ℝ} (hħ : 0 < ħ) (x₀ ξ₀ x : E) :
    ‖coherentStateWavepacket ħ x₀ ξ₀ x‖ ^ 2 =
      (Real.pi * ħ) ^ (-((Module.finrank ℝ E : ℝ) / 2)) *
        Real.exp (-(1 / ħ) * ‖x - x₀‖ ^ 2) := by
  have hpih : 0 < Real.pi * ħ := mul_pos Real.pi_pos hħ
  rw [coherentStateWavepacket_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos hpih _).le]
  have hexp_eq :
      (Complex.I / (ħ : ℂ)) * (⟪x, ξ₀⟫_ℝ : ℂ) - ((‖x - x₀‖ ^ 2 / (2 * ħ) : ℝ) : ℂ) =
        (((⟪x, ξ₀⟫_ℝ / ħ : ℝ) : ℂ) * Complex.I) +
          ((-(‖x - x₀‖ ^ 2 / (2 * ħ)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hexp_eq, Complex.exp_add, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_exp_ofReal, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hpih.le,
    ← Real.exp_nat_mul]
  congr 1
  · congr 1; push_cast; ring
  · congr 1; push_cast; field_simp [hħ.ne']

end CoherentPointwise

section WitnessesAndSharpness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Exact `L^2(E)` normalization of `coherentStateWavepacket`**:
`∫ x : E, ‖coherentStateWavepacket ħ x₀ ξ₀ x‖ ^ 2 = 1` for every `ħ > 0` and `(x₀, ξ₀) ∈ E × E`. -/
theorem integral_norm_sq_coherentStateWavepacket {ħ : ℝ} (hħ : 0 < ħ) (x₀ ξ₀ : E) :
    ∫ x : E, ‖coherentStateWavepacket ħ x₀ ξ₀ x‖ ^ 2 = 1 := by
  have hpih : 0 < Real.pi * ħ := mul_pos Real.pi_pos hħ
  simp_rw [norm_sq_coherentStateWavepacket hħ x₀ ξ₀]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun v : E ↦ Real.exp (-(1 / ħ) * ‖v‖ ^ 2)) x₀,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) (one_div_pos.mpr hħ),
    one_div, div_inv_eq_mul, ← Real.rpow_add hpih, neg_add_cancel, Real.rpow_zero]

/-- **Exact Gaussian Wigner Transform of `coherentStateWavepacket`**:
for every `ħ > 0` and `(x₀, ξ₀), (x, ξ) ∈ E × E`,
`W_ħ u_ħ (x, ξ) = (π ħ)^{-d} \exp\bigl(-(‖x - x₀‖^2 + ‖ξ - ξ₀‖^2) / ħ\bigr)`. -/
theorem semiclassicalWignerTransform_coherentStateWavepacket {ħ : ℝ} (hħ : 0 < ħ)
    (x₀ ξ₀ : E) (p : E × E) :
    semiclassicalWignerTransform ħ (coherentStateWavepacket ħ x₀ ξ₀) p =
      ((((Real.pi * ħ) ^ Module.finrank ℝ E)⁻¹ *
        Real.exp (-(‖p.1 - x₀‖ ^ 2 + ‖p.2 - ξ₀‖ ^ 2) / ħ) : ℝ) : ℂ) := by
  set d := Module.finrank ℝ E
  have hpih : 0 < Real.pi * ħ := mul_pos Real.pi_pos hħ
  have h4pih : 0 < 4 * Real.pi * ħ := by positivity
  rw [semiclassicalWignerTransform_def]
  set c_pref : ℝ := (Real.pi * ħ) ^ (-((d : ℝ) / 4))
  have hc_sq : c_pref * c_pref = (Real.pi * ħ) ^ (-((d : ℝ) / 2)) := by
    dsimp only [c_pref]; rw [← Real.rpow_add hpih]; congr 1; ring
  have hintegrand : ∀ v : E,
      Complex.exp (-(Complex.I / (ħ : ℂ)) * (⟪v, p.2⟫_ℝ : ℂ)) *
          coherentStateWavepacket ħ x₀ ξ₀ (p.1 + (2 : ℝ)⁻¹ • v) *
          star (coherentStateWavepacket ħ x₀ ξ₀ (p.1 - (2 : ℝ)⁻¹ • v)) =
        (((Real.pi * ħ) ^ (-((d : ℝ) / 2)) * Real.exp (-(‖p.1 - x₀‖ ^ 2 / ħ)) : ℝ) : ℂ) *
          Complex.exp (-((1 / (4 * ħ) : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2 +
            (-Complex.I / (ħ : ℂ)) * (⟪p.2 - ξ₀, v⟫_ℝ : ℂ)) := fun v ↦ by
    simp only [coherentStateWavepacket_def]
    set a₁ : ℂ := -(Complex.I / (ħ : ℂ)) * (⟪v, p.2⟫_ℝ : ℂ)
    set a₂ : ℂ := (Complex.I / (ħ : ℂ)) * (⟪p.1 + (2 : ℝ)⁻¹ • v, ξ₀⟫_ℝ : ℂ) -
      ((‖(p.1 + (2 : ℝ)⁻¹ • v) - x₀‖ ^ 2 / (2 * ħ) : ℝ) : ℂ)
    set a₃ : ℂ := (Complex.I / (ħ : ℂ)) * (⟪p.1 - (2 : ℝ)⁻¹ • v, ξ₀⟫_ℝ : ℂ) -
      ((‖(p.1 - (2 : ℝ)⁻¹ • v) - x₀‖ ^ 2 / (2 * ħ) : ℝ) : ℂ)
    change Complex.exp a₁ * ((c_pref : ℂ) * Complex.exp a₂) *
        (starRingEnd ℂ ((c_pref : ℂ) * Complex.exp a₃)) = _
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have hpar : ‖(p.1 + (2 : ℝ)⁻¹ • v) - x₀‖ ^ 2 + ‖(p.1 - (2 : ℝ)⁻¹ • v) - x₀‖ ^ 2 =
        2 * ‖p.1 - x₀‖ ^ 2 + (2 : ℝ)⁻¹ * ‖v‖ ^ 2 := by
      rw [show (p.1 + (2 : ℝ)⁻¹ • v) - x₀ = (p.1 - x₀) + (2 : ℝ)⁻¹ • v by abel,
        show (p.1 - (2 : ℝ)⁻¹ • v) - x₀ = (p.1 - x₀) - (2 : ℝ)⁻¹ • v by abel]
      have hpl := parallelogram_law_with_norm ℝ (p.1 - x₀) ((2 : ℝ)⁻¹ • v)
      have hnv : ‖(2 : ℝ)⁻¹ • v‖ ^ 2 = (4 : ℝ)⁻¹ * ‖v‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]; norm_num
      linarith
    have hphase : ⟪p.1 + (2 : ℝ)⁻¹ • v, ξ₀⟫_ℝ - ⟪p.1 - (2 : ℝ)⁻¹ • v, ξ₀⟫_ℝ - ⟪v, p.2⟫_ℝ =
        -⟪p.2 - ξ₀, v⟫_ℝ := by
      rw [inner_add_left, inner_sub_left, real_inner_smul_left, inner_sub_left,
        real_inner_comm p.2 v, real_inner_comm ξ₀ v]; ring
    have hexp_sum : a₁ + a₂ + (starRingEnd ℂ) a₃ =
        ((-(‖p.1 - x₀‖ ^ 2 / ħ) : ℝ) : ℂ) +
          (-((1 / (4 * ħ) : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2 +
            (-Complex.I / (ħ : ℂ)) * (⟪p.2 - ξ₀, v⟫_ℝ : ℂ)) := by
      dsimp only [a₁, a₂, a₃]
      simp only [map_sub, map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal]
      have hquad : ‖(p.1 + (2 : ℝ)⁻¹ • v) - x₀‖ ^ 2 / (2 * ħ) +
          ‖(p.1 - (2 : ℝ)⁻¹ • v) - x₀‖ ^ 2 / (2 * ħ) =
          ‖p.1 - x₀‖ ^ 2 / ħ + (1 / (4 * ħ)) * ‖v‖ ^ 2 := by
        rw [← add_div, hpar]; field_simp [hħ.ne']; ring
      have hquad_c := congrArg (Complex.ofReal : ℝ → ℂ) hquad
      push_cast at hquad_c ⊢
      have hlin_eq : (Complex.I / (ħ : ℂ)) *
          ((⟪p.1 + (2 : ℝ)⁻¹ • v, ξ₀⟫_ℝ : ℂ) -
            (⟪p.1 - (2 : ℝ)⁻¹ • v, ξ₀⟫_ℝ : ℂ) - (⟪v, p.2⟫_ℝ : ℂ)) =
          (-Complex.I / (ħ : ℂ)) * (⟪p.2 - ξ₀, v⟫_ℝ : ℂ) := by
        rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, hphase, Complex.ofReal_neg]; ring
      linear_combination hlin_eq - hquad_c
    calc Complex.exp a₁ * ((c_pref : ℂ) * Complex.exp a₂) *
          ((c_pref : ℂ) * Complex.exp ((starRingEnd ℂ) a₃))
        = ((c_pref * c_pref : ℝ) : ℂ) *
            (Complex.exp a₁ * Complex.exp a₂ * Complex.exp ((starRingEnd ℂ) a₃)) := by
          push_cast; ring
      _ = (((Real.pi * ħ) ^ (-((d : ℝ) / 2)) : ℝ) : ℂ) *
            Complex.exp (((-(‖p.1 - x₀‖ ^ 2 / ħ) : ℝ) : ℂ) +
              (-((1 / (4 * ħ) : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2 +
                (-Complex.I / (ħ : ℂ)) * (⟪p.2 - ξ₀, v⟫_ℝ : ℂ))) := by
          rw [hc_sq, ← Complex.exp_add, ← Complex.exp_add, hexp_sum]
      _ = _ := by
          rw [Complex.exp_add, ← Complex.ofReal_exp, ← mul_assoc, ← Complex.ofReal_mul]
  simp_rw [hintegrand]
  rw [integral_const_mul]
  have hb_re : 0 < (((1 / (4 * ħ) : ℝ) : ℂ)).re := by rw [Complex.ofReal_re]; positivity
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := E) hb_re
    (-Complex.I / (ħ : ℂ)) (p.2 - ξ₀)]
  have hpi_div : (Real.pi : ℂ) / ((1 / (4 * ħ) : ℝ) : ℂ) = ((4 * Real.pi * ħ : ℝ) : ℂ) := by
    push_cast; field_simp [hħ.ne']
  have hexp_d : (Module.finrank ℝ E / 2 : ℂ) = (((d : ℝ) / 2 : ℝ) : ℂ) := by
    dsimp only [d]; push_cast; rfl
  have hcpow : ((Real.pi : ℂ) / ((1 / (4 * ħ) : ℝ) : ℂ)) ^ (Module.finrank ℝ E / 2 : ℂ) =
      (((4 * Real.pi * ħ) ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
    rw [hpi_div, hexp_d, ← Complex.ofReal_cpow h4pih.le]
  have hc_arg : (-Complex.I / (ħ : ℂ)) ^ 2 * (‖p.2 - ξ₀‖ : ℂ) ^ 2 /
      (4 * ((1 / (4 * ħ) : ℝ) : ℂ)) = ((-(‖p.2 - ξ₀‖ ^ 2 / ħ) : ℝ) : ℂ) := by
    have hI : (-Complex.I) ^ 2 = (-1 : ℂ) := by simp
    rw [div_pow, hI]; push_cast; field_simp [hħ.ne']
  rw [hcpow, hc_arg, ← Complex.ofReal_exp]
  have hreal_id :
      ((2 * Real.pi * ħ) ^ d)⁻¹ *
        ((Real.pi * ħ) ^ (-((d : ℝ) / 2)) * Real.exp (-(‖p.1 - x₀‖ ^ 2 / ħ)) *
          ((4 * Real.pi * ħ) ^ ((d : ℝ) / 2) * Real.exp (-(‖p.2 - ξ₀‖ ^ 2 / ħ)))) =
      ((Real.pi * ħ) ^ d)⁻¹ * Real.exp (-(‖p.1 - x₀‖ ^ 2 + ‖p.2 - ξ₀‖ ^ 2) / ħ) := by
    have h4_split : (4 * Real.pi * ħ) ^ ((d : ℝ) / 2) =
        (2 : ℝ) ^ d * (Real.pi * ħ) ^ ((d : ℝ) / 2) := by
      rw [show 4 * Real.pi * ħ = (4 : ℝ) * (Real.pi * ħ) by ring,
        Real.mul_rpow (by norm_num) hpih.le]
      congr 1
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
        show (2 : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by ring, Real.rpow_natCast]
    have hpih_cancel : (Real.pi * ħ) ^ (-((d : ℝ) / 2)) * (Real.pi * ħ) ^ ((d : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hpih, neg_add_cancel, Real.rpow_zero]
    have h2_cancel : ((2 * Real.pi * ħ) ^ d)⁻¹ * (2 : ℝ) ^ d = ((Real.pi * ħ) ^ d)⁻¹ := by
      rw [show 2 * Real.pi * ħ = 2 * (Real.pi * ħ) by ring, mul_pow, mul_inv]
      have h2ne : (2 : ℝ) ^ d ≠ 0 := by positivity
      field_simp [h2ne, hpih.ne']
    have hexp_mul : Real.exp (-(‖p.1 - x₀‖ ^ 2 / ħ)) * Real.exp (-(‖p.2 - ξ₀‖ ^ 2 / ħ)) =
        Real.exp (-(‖p.1 - x₀‖ ^ 2 + ‖p.2 - ξ₀‖ ^ 2) / ħ) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ((2 * Real.pi * ħ) ^ d)⁻¹ *
          ((Real.pi * ħ) ^ (-((d : ℝ) / 2)) * Real.exp (-(‖p.1 - x₀‖ ^ 2 / ħ)) *
            ((4 * Real.pi * ħ) ^ ((d : ℝ) / 2) * Real.exp (-(‖p.2 - ξ₀‖ ^ 2 / ħ))))
        = (((2 * Real.pi * ħ) ^ d)⁻¹ * (2 : ℝ) ^ d) *
            ((Real.pi * ħ) ^ (-((d : ℝ) / 2)) * (Real.pi * ħ) ^ ((d : ℝ) / 2)) *
            (Real.exp (-(‖p.1 - x₀‖ ^ 2 / ħ)) * Real.exp (-(‖p.2 - ξ₀‖ ^ 2 / ħ))) := by
          rw [h4_split]; ring
      _ = _ := by rw [h2_cancel, hpih_cancel, mul_one, hexp_mul]
  push_cast [← Complex.ofReal_inv, ← Complex.ofReal_mul] at *
  exact_mod_cast hreal_id

/-- Real Wigner phase-space expectation functional `f ↦ ∫ f (W_ħ u_ħ).re` of a coherent
wavepacket on `C_c(E × E, ℝ)` (for `ħ > 0`, and `0` for `ħ ≤ 0`). -/
def coherentWignerFunctional (ħ : ℝ) (x₀ ξ₀ : E) : C_c(E × E, ℝ) →ₗ[ℝ] ℝ where
  toFun f := if 0 < ħ then
    ∫ p : E × E, f p * (semiclassicalWignerTransform ħ (coherentStateWavepacket ħ x₀ ξ₀) p).re
    else 0
  map_add' f g := by
    split_ifs with hħ
    · have hw_cont : Continuous fun p : E × E ↦
          (semiclassicalWignerTransform ħ (coherentStateWavepacket ħ x₀ ξ₀) p).re := by
        simp_rw [semiclassicalWignerTransform_coherentStateWavepacket hħ x₀ ξ₀, Complex.ofReal_re]
        fun_prop
      simp_rw [CompactlySupportedContinuousMap.coe_add, Pi.add_apply, add_mul]
      exact integral_add
        ((f.continuous.mul hw_cont).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right)
        ((g.continuous.mul hw_cont).integrable_of_hasCompactSupport g.hasCompactSupport.mul_right)
    · simp
  map_smul' c f := by
    split_ifs with hħ
    · simp only [CompactlySupportedContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
        integral_const_mul, RingHom.id_apply]
    · simp

/-- Pointwise evaluation of `coherentWignerFunctional` for `0 < ħ`. -/
@[simp, grind =]
theorem coherentWignerFunctional_apply_of_pos {ħ : ℝ} (hħ : 0 < ħ) (x₀ ξ₀ : E)
    (f : C_c(E × E, ℝ)) :
    coherentWignerFunctional ħ x₀ ξ₀ f =
      ∫ p : E × E, f p *
        (semiclassicalWignerTransform ħ (coherentStateWavepacket ħ x₀ ξ₀) p).re := by
  simp [coherentWignerFunctional, hħ]

/-- **Non-Degenerate Witness: Gaussian Coherent Wavepackets Concentrate to `δ_{(x₀, ξ₀)}`**:
on `T^* E ≅ E × E`, for every `(x₀, ξ₀) ∈ E × E` and bounded continuous observable
`a : (E × E) →ᵇ ℝ`, the Wigner phase-space expectation of `coherentStateWavepacket ħ x₀ ξ₀`
converges to `a(x₀, ξ₀) = ∫ p, a p ∂Measure.dirac (x₀, ξ₀)` as `ħ → 0^+`; consequently, along any
sequence `ħ k > 0` with `ħ k → 0`, `coherentWignerFunctional (ħ k) x₀ ξ₀` has exact semiclassical
defect measure `Measure.dirac (x₀, ξ₀)`. -/
private theorem coherent_state_dirac_measure_witness (x₀ ξ₀ : E) :
    (∀ (ħ : ℝ), 0 < ħ → ∫ x : E, ‖coherentStateWavepacket ħ x₀ ξ₀ x‖ ^ 2 = 1) ∧
    (∀ a : (E × E) →ᵇ ℝ,
      Tendsto (fun ħ : ℝ ↦
        ∫ p : E × E, a p *
          (semiclassicalWignerTransform ħ (coherentStateWavepacket ħ x₀ ξ₀) p).re)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ p : E × E, a p ∂Measure.dirac (x₀, ξ₀)))) ∧
    (∀ {ħ : ℕ → ℝ}, (∀ k, 0 < ħ k) → Tendsto ħ atTop (𝓝 0) →
      IsSemiclassicalDefectMeasure (fun k ↦ coherentWignerFunctional (ħ k) x₀ ξ₀)
        (Measure.dirac (x₀, ξ₀))) := by
  have _ : SecondCountableTopology E :=
    (ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm :
      E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ)).toHomeomorph.secondCountableTopology
  have _ : BorelSpace (E × E) := inferInstance
  have _ : (volume : Measure (E × E)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have _ : (volume : Measure (E × E)).IsAddLeftInvariant := inferInstance
  set d := Module.finrank ℝ E
  have hfinrank_prod : Module.finrank ℝ (E × E) = 2 * d := by rw [Module.finrank_prod, two_mul]
  have hgauss1 : Integrable (fun x : E ↦ Real.exp (-1 * ‖x‖ ^ 2)) :=
    (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E)
      (b := (1 : ℂ)) (by simp) 0 0).norm.congr (.of_forall fun x ↦ by simp [Complex.norm_exp, sq])
  have hgauss_prod_int : Integrable (fun q : E × E ↦ Real.exp (-(‖q.1‖ ^ 2 + ‖q.2‖ ^ 2))) := by
    rw [Measure.volume_eq_prod]
    exact (hgauss1.mul_prod hgauss1).congr (.of_forall fun q ↦ by
      dsimp only; rw [← Real.exp_add]; congr 1; ring)
  have hgauss_prod_val : ∫ q : E × E, Real.exp (-(‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) = Real.pi ^ d := by
    have heq : (fun q : E × E ↦ Real.exp (-(‖q.1‖ ^ 2 + ‖q.2‖ ^ 2))) =
        fun q : E × E ↦ Real.exp (-1 * ‖q.1‖ ^ 2) * Real.exp (-1 * ‖q.2‖ ^ 2) := by
      funext q; rw [← Real.exp_add]; congr 1; ring
    rw [Measure.volume_eq_prod, heq,
      integral_prod_mul (f := fun x : E ↦ Real.exp (-1 * ‖x‖ ^ 2))
        (g := fun ξ : E ↦ Real.exp (-1 * ‖ξ‖ ^ 2)),
      GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) zero_lt_one,
      div_one, ← Real.rpow_add Real.pi_pos, add_halves, Real.rpow_natCast]
  have hbcf_lim : ∀ a : (E × E) →ᵇ ℝ,
      Tendsto (fun ħ : ℝ ↦
        ∫ p : E × E, a p *
          (semiclassicalWignerTransform ħ (coherentStateWavepacket ħ x₀ ξ₀) p).re)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ p : E × E, a p ∂Measure.dirac (x₀, ξ₀))) := by
    intro a; rw [integral_dirac]
    have hchange : ∀ᶠ ħ in 𝓝[>] (0 : ℝ),
        ∫ p : E × E, a p *
            (semiclassicalWignerTransform ħ (coherentStateWavepacket ħ x₀ ξ₀) p).re =
          (Real.pi ^ d)⁻¹ * ∫ q : E × E,
            a ((x₀, ξ₀) + Real.sqrt ħ • q) * Real.exp (-(‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) := by
      filter_upwards [self_mem_nhdsWithin] with ħ hħ_mem
      have hħ : 0 < ħ := hħ_mem
      have hsħ : 0 < Real.sqrt ħ := Real.sqrt_pos.mpr hħ
      simp_rw [semiclassicalWignerTransform_coherentStateWavepacket hħ x₀ ξ₀, Complex.ofReal_re]
      rw [← integral_add_left_eq_self (fun p : E × E ↦ a p * (((Real.pi * ħ) ^ d)⁻¹ *
        Real.exp (-(‖p.1 - x₀‖ ^ 2 + ‖p.2 - ξ₀‖ ^ 2) / ħ))) (x₀, ξ₀)]
      let g_ħ : E × E → ℝ := fun y ↦
        a ((x₀, ξ₀) + y) * (((Real.pi * ħ) ^ d)⁻¹ * Real.exp (-(‖y.1‖ ^ 2 + ‖y.2‖ ^ 2) / ħ))
      have hg_congr : (fun y : E × E ↦ a ((x₀, ξ₀) + y) * (((Real.pi * ħ) ^ d)⁻¹ *
          Real.exp (-(‖((x₀, ξ₀) + y).1 - x₀‖ ^ 2 + ‖((x₀, ξ₀) + y).2 - ξ₀‖ ^ 2) / ħ))) =
          g_ħ := by funext y; simp [g_ħ]
      rw [hg_congr]
      have hsmul := Measure.integral_comp_smul_of_nonneg (volume : Measure (E × E)) g_ħ
        (Real.sqrt ħ) (hR := hsħ.le)
      rw [hfinrank_prod, pow_mul, Real.sq_sqrt hħ.le, smul_eq_mul] at hsmul
      have hhd_ne : ħ ^ d ≠ 0 := pow_ne_zero d hħ.ne'
      have hint_eq : ∫ y : E × E, g_ħ y = ħ ^ d * ∫ q : E × E, g_ħ (Real.sqrt ħ • q) := by
        rw [hsmul, ← mul_assoc, mul_inv_cancel₀ hhd_ne, one_mul]
      rw [hint_eq]
      have hq_simp (q : E × E) : g_ħ (Real.sqrt ħ • q) = ((Real.pi * ħ) ^ d)⁻¹ *
          (a ((x₀, ξ₀) + Real.sqrt ħ • q) * Real.exp (-(‖q.1‖ ^ 2 + ‖q.2‖ ^ 2))) := by
        dsimp only [g_ħ, Prod.smul_fst, Prod.smul_snd]
        simp_rw [norm_smul, Real.norm_of_nonneg hsħ.le, mul_pow, Real.sq_sqrt hħ.le]
        rw [show -(ħ * ‖q.1‖ ^ 2 + ħ * ‖q.2‖ ^ 2) / ħ =
          -(‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) by field_simp [hħ.ne']]; ring
      simp_rw [hq_simp]
      rw [integral_const_mul, ← mul_assoc, mul_pow, mul_inv,
        show ħ ^ d * ((Real.pi ^ d)⁻¹ * (ħ ^ d)⁻¹) = (Real.pi ^ d)⁻¹ by field_simp [hhd_ne]]
    refine Tendsto.congr' (EventuallyEq.symm hchange) ?_
    have hint_lim : Tendsto (fun ħ : ℝ ↦
        ∫ q : E × E, a ((x₀, ξ₀) + Real.sqrt ħ • q) * Real.exp (-(‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)))
        (𝓝[>] (0 : ℝ))
        (𝓝 (∫ q : E × E, a (x₀, ξ₀) * Real.exp (-(‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun q : E × E ↦ ‖a‖ * Real.exp (-(‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)))
        (Eventually.of_forall fun ħ ↦
          ((a.continuous.comp (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable)
        (Eventually.of_forall fun ħ ↦ ae_of_all _ fun q ↦ ?_)
        (hgauss_prod_int.const_mul ‖a‖)
        (ae_of_all _ fun q ↦ ?_)
      · rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_right (a.norm_coe_le_norm _) (Real.exp_pos _).le
      · have hc : Continuous fun ħ : ℝ ↦
            a ((x₀, ξ₀) + Real.sqrt ħ • q) * Real.exp (-(‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) :=
          (a.continuous.comp (by fun_prop)).mul continuous_const
        simpa [Real.sqrt_zero, zero_smul, add_zero] using
          (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hmul := hint_lim.const_mul (Real.pi ^ d)⁻¹
    rw [integral_const_mul, hgauss_prod_val,
      show (Real.pi ^ d)⁻¹ * (a (x₀, ξ₀) * Real.pi ^ d) = a (x₀, ξ₀) by
        field_simp [pow_ne_zero d Real.pi_ne_zero]] at hmul
    exact hmul
  refine ⟨fun ħ hħ ↦ integral_norm_sq_coherentStateWavepacket hħ x₀ ξ₀, hbcf_lim,
    fun {ħ} hħ_pos hħ_lim f ↦ ?_⟩
  have hnhds : Tendsto ħ atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hħ_lim, Eventually.of_forall hħ_pos⟩
  exact ((hbcf_lim f.toBoundedContinuousFunction).comp hnhds).congr fun k ↦
    (coherentWignerFunctional_apply_of_pos (hħ_pos k) x₀ ξ₀ f).symm

/-- **Non-Ergodic Two-Component Sharpness Counterexample**:
for `μ₂ = \frac{1}{2}(\delta_{\mathrm{true}} + \delta_{\mathrm{false}})` on `Bool` (modeling the
two invariant chiral components of `S^*(S^1)`), `μ₂` is an `id`-invariant probability measure that
is not ergodic (`μ₂ {true} = 1 / 2`), and alternating chiral expectations `obs j = (-1)^j` of
`a(b) = ±1` (`∫ a dμ₂ = 0`) have Cesàro quantum variance identically `1` and admit no density-one
subset converging to `∫ a dμ₂`. -/
theorem non_ergodic_two_component_counterexample :
    let μ₂ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)
    let a : Bool → ℝ := fun b ↦ if b then 1 else -1
    let obs : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j
    IsProbabilityMeasure μ₂ ∧ MeasurePreserving id μ₂ μ₂ ∧ ¬ Ergodic id μ₂ ∧
      ∫ b, a b ∂μ₂ = 0 ∧
      (∀ N : ℕ, ((N + 1 : ℝ))⁻¹ * ∑ j ∈ Finset.range (N + 1), (obs j - ∫ b, a b ∂μ₂) ^ 2 = 1) ∧
      ¬ ∃ S : Set ℕ,
          Tendsto (fun L : ℕ ↦ ((S ∩ Iio L).ncard : ℝ) / (L : ℝ)) atTop (𝓝 1) ∧
          Tendsto (fun j : S ↦ obs j.1) atTop (𝓝 (∫ b, a b ∂μ₂)) := by
  set μ₂ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)
  set a : Bool → ℝ := fun b ↦ if b then 1 else -1
  set obs : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j
  change IsProbabilityMeasure μ₂ ∧ MeasurePreserving id μ₂ μ₂ ∧ ¬ Ergodic id μ₂ ∧
      ∫ b, a b ∂μ₂ = 0 ∧
      (∀ N : ℕ, ((N + 1 : ℝ))⁻¹ * ∑ j ∈ Finset.range (N + 1), (obs j - ∫ b, a b ∂μ₂) ^ 2 = 1) ∧
      ¬ ∃ S : Set ℕ,
          Tendsto (fun L : ℕ ↦ ((S ∩ Iio L).ncard : ℝ) / (L : ℝ)) atTop (𝓝 1) ∧
          Tendsto (fun j : S ↦ obs j.1) atTop (𝓝 (∫ b, a b ∂μ₂))
  have hμ_univ : μ₂ univ = 1 := by
    simp only [μ₂, smul_apply, add_apply, Measure.dirac_apply_of_mem,
      mem_univ, smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  have hprob : IsProbabilityMeasure μ₂ := ⟨hμ_univ⟩
  have hnot_erg : ¬ Ergodic id μ₂ := fun herg ↦ by
    have htrue_val : μ₂ {true} = (2 : ℝ≥0∞)⁻¹ := by simp [μ₂, smul_apply]
    rcases herg.prob_eq_zero_or_one (MeasurableSet.singleton true).nullMeasurableSet
        (MeasureTheory.ae_eq_set.mpr ⟨by simp, by simp⟩) with h0 | h1
    · exact (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top) (htrue_val ▸ h0)
    · have hmul := congrArg (fun x : ℝ≥0∞ ↦ 2 * x) (htrue_val ▸ h1)
      rw [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one] at hmul
      norm_num at hmul
  have hint_a : ∫ b, a b ∂μ₂ = 0 := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp [a, μ₂, measureReal_def, smul_apply]
  have hterm (j : ℕ) : (obs j - ∫ b, a b ∂μ₂) ^ 2 = 1 := by
    rw [hint_a, sub_zero]; dsimp only [obs]; rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  refine ⟨hprob, MeasurePreserving.id μ₂, hnot_erg, hint_a, fun N ↦ ?_, ?_⟩
  · simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast; exact inv_mul_cancel₀ (by positivity)
  · rintro ⟨S, hS_dens, hS_lim⟩
    obtain ⟨s₀, hs₀⟩ := (infinite_of_ncard_div_tendsto_one hS_dens).nonempty
    have : Nonempty S := ⟨⟨s₀, hs₀⟩⟩
    rw [hint_a] at hS_lim
    obtain ⟨j₀, hj₀⟩ := (Metric.tendsto_nhds.mp hS_lim (1 / 2) (by norm_num)).exists
    rw [Real.dist_eq, sub_zero] at hj₀
    have habs1 : |obs j₀.1| = 1 := by dsimp only [obs]; rw [abs_pow, abs_neg, abs_one, one_pow]
    linarith

end WitnessesAndSharpness

end PaperLib.Analysis.Spectral
