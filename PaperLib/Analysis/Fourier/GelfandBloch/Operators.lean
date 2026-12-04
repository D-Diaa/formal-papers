/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.GelfandBloch.L2
public import PaperLib.Analysis.Fourier.LatticeFourier.HausdorffYoung
public import PaperLib.Analysis.NormaloidOperator.StrongDirectIntegral
public import PaperLib.Analysis.UnboundedOperator.DirectIntegral
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
public import TauCeti.Analysis.Fourier.L2Multiplier

import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Bloch–Floquet Operator Decompositions and Canonical Witnesses

This module develops the operator-level direct-integral theory for the Zak (`zakEquiv`) and
periodic Gelfand–Bloch (`gelfandBlochEquiv`) unitary equivalences on a finite-dimensional real inner
product space `E` with full lattice `L`, fundamental domain `Ω`, dual lattice `L^∨`, and Brillouin
zone `ΩDual`:

* `MeasureTheory.Lp.mulBoundedLpCLM`, `MeasureTheory.Lp.inner_mulBoundedLpCLM`: bounded
  multiplication operators `M_V` on `L²(μ; H)`.
* `MeasureTheory.Lp.zakEquiv_mulBoundedLpCLM`,
  `MeasureTheory.Lp.gelfandBlochEquiv_mulBoundedLpCLM`: conjugation of every bounded `L`-periodic
  potential `M_V` to a constant-fiber decomposable operator
  `∫^⊕ M_{V|_Ω} dμ_{ΩDual}`.
* `MeasureTheory.Lp.translateLpₗᵢ`, `MeasureTheory.Lp.zakEquiv_translate_lattice`,
  `MeasureTheory.Lp.gelfandBlochEquiv_translate_lattice`: conjugation of every lattice translation
  `τ_ℓ` (`ℓ ∈ L`) to multiplication by the character `k ↦ 𝐞(⟪k, ℓ⟫)` across fibers.
* `MeasureTheory.Lp.decomposableGelfandBlochOp`,
  `MeasureTheory.Lp.commute_translateLp_decomposableGelfandBlochOp`,
  `MeasureTheory.Lp.norm_decomposableGelfandBlochOp`,
  `MeasureTheory.Lp.isSelfAdjoint_decomposableGelfandBlochOp_iff`,
  `MeasureTheory.Lp.isStarNormal_decomposableGelfandBlochOp_iff`,
  `MeasureTheory.Lp.numericalRadius_decomposableGelfandBlochOp`: translation invariance, operator
  norm essential-supremum formula, adjoints, self-adjointness, normality, and numerical-radius
  transfer for operators decomposed by `gelfandBlochEquiv`.
* `MeasureTheory.Lp.gelfandBlochEquiv_fourierMultiplierCLM`: conjugation of any full-space
  bounded-symbol Fourier multiplier `T_m` on `L²(E; ℂ)` to the direct integral over `k ∈ ΩDual`
  of the shifted periodic Fourier multipliers `fourierMultiplierFD L hΩ (fun κ ↦ m (k + κ))`.
* Canonical non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 1)` with `stdLattice 1`
  and Gaussian Schwartz functions, periodic cosine potentials, antiperiodic `k = e₀ / 2`
  Bloch–Floquet boundary conditions, and non-periodic multiplication sharpness.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Module ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Pointwise FourierTransform
  SchwartzMap

namespace MeasureTheory

namespace Lp

open PaperLib.MeasureTheory (fundamentalDomainMeasure fundamentalDomainMeasure_def
  isProbabilityMeasure_fundamentalDomainMeasure ae_fundamentalDomainMeasure_iff
  volume_fundamentalDomain_eq_ofReal_covolume volume_fundamentalDomain_lt_top fourierCoeffFD
  fourierCoeffFD_congr_ae fourierCoeffFD_smul latticeFourierBasis latticeFourierBasis_repr_apply
  fourierMultiplierFD fourierCoeffFD_fourierMultiplierFD norm_fourierMultiplierFD_le)

section PeriodicPotential

variable {α H : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup H]
  [NormedSpace ℂ H]

private lemma memLp_mul_bounded (V : α → ℂ) (hV_meas : AEStronglyMeasurable V μ)
    {C : ℝ} (hV_bd : ∀ᵐ x ∂μ, ‖V x‖ ≤ C) (u : Lp H 2 μ) :
    MemLp (fun x ↦ V x • u x) 2 μ :=
  (Lp.memLp u).of_le_mul (c := C) (hV_meas.smul (Lp.aestronglyMeasurable u))
    (hV_bd.mono fun x hx ↦ by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))

/-- Bounded multiplication operator `u ↦ (x ↦ V x • u x)` on `Lp H 2 μ`. -/
def mulBoundedLpCLM (μ : Measure α) (V : α → ℂ) (hV_meas : AEStronglyMeasurable V μ)
    {C : ℝ} (hC0 : 0 ≤ C) (hV_bd : ∀ᵐ x ∂μ, ‖V x‖ ≤ C) :
    Lp H 2 μ →L[ℂ] Lp H 2 μ :=
  let toMul : Lp H 2 μ →ₗ[ℂ] Lp H 2 μ :=
    { toFun := fun u ↦ (memLp_mul_bounded V hV_meas hV_bd u).toLp (fun x ↦ V x • u x)
      map_add' := fun u v ↦ by
        apply Lp.ext
        let hu := memLp_mul_bounded V hV_meas hV_bd u
        let hv := memLp_mul_bounded V hV_meas hV_bd v
        let huv := memLp_mul_bounded V hV_meas hV_bd (u + v)
        filter_upwards [huv.coeFn_toLp, Lp.coeFn_add (hu.toLp _) (hv.toLp _), hu.coeFn_toLp,
          hv.coeFn_toLp, Lp.coeFn_add u v] with x h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5
        rw [h1, h2, h3, h4, h5, smul_add]
      map_smul' := fun c u ↦ by
        apply Lp.ext
        let hu := memLp_mul_bounded V hV_meas hV_bd u
        let hcu := memLp_mul_bounded V hV_meas hV_bd (c • u)
        filter_upwards [hcu.coeFn_toLp, Lp.coeFn_smul c (hu.toLp _), hu.coeFn_toLp,
          Lp.coeFn_smul c u] with x h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply] at h2 h4 ⊢
        rw [h1, h2, h3, h4, smul_comm] }
  toMul.mkContinuous C fun u ↦ by
    change ‖(memLp_mul_bounded V hV_meas hV_bd u).toLp (fun x ↦ V x • u x)‖ ≤ C * ‖u‖
    rw [Lp.norm_toLp]
    have hle : eLpNorm (fun x ↦ V x • u x) 2 μ ≤ eLpNorm (C • (u : α → H)) 2 μ :=
      eLpNorm_mono_ae (hV_meas.smul (Lp.aestronglyMeasurable u))
        (hV_bd.mono fun x hx ↦ by
          change ‖V x • u x‖ ≤ ‖C • u x‖
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hC0]
          exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    have hconst : (eLpNorm (C • (u : α → H)) 2 μ).toReal = C * ‖u‖ := by
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hC0, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hC0, Lp.norm_def]
    rw [← hconst]
    exact ENNReal.toReal_mono (by
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hC0]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u)) hle

@[simp]
theorem coeFn_mulBoundedLpCLM (μ : Measure α) (V : α → ℂ) (hV_meas : AEStronglyMeasurable V μ)
    {C : ℝ} (hC0 : 0 ≤ C) (hV_bd : ∀ᵐ x ∂μ, ‖V x‖ ≤ C) (u : Lp H 2 μ) :
    ⇑(mulBoundedLpCLM μ V hV_meas hC0 hV_bd u) =ᵐ[μ] fun x ↦ V x • u x :=
  (memLp_mul_bounded V hV_meas hV_bd u).coeFn_toLp

theorem norm_mulBoundedLpCLM_le (μ : Measure α) (V : α → ℂ) (hV_meas : AEStronglyMeasurable V μ)
    {C : ℝ} (hC0 : 0 ≤ C) (hV_bd : ∀ᵐ x ∂μ, ‖V x‖ ≤ C) :
    ‖mulBoundedLpCLM (H := H) μ V hV_meas hC0 hV_bd‖ ≤ C := by
  rw [mulBoundedLpCLM]
  exact LinearMap.mkContinuous_norm_le _ hC0 _

end PeriodicPotential

section PeriodicPotentialInner

variable {α H : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

/-- `L²` inner-product formula for `mulBoundedLpCLM`. -/
theorem inner_mulBoundedLpCLM (μ : Measure α) (V : α → ℂ) (hV_meas : AEStronglyMeasurable V μ)
    {C : ℝ} (hC0 : 0 ≤ C) (hV_bd : ∀ᵐ x ∂μ, ‖V x‖ ≤ C) (u v : Lp H 2 μ) :
    ⟪u, mulBoundedLpCLM μ V hV_meas hC0 hV_bd v⟫_ℂ = ∫ x, V x * ⟪u x, v x⟫_ℂ ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulBoundedLpCLM μ V hV_meas hC0 hV_bd v] with x hx
  rw [hx, inner_smul_right]

end PeriodicPotentialInner

section PeriodicMulConjugation

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A constant operator field is strongly measurable. -/
lemma isStronglyMeasurableOpField_const (μ : Measure E) (A : H →L[ℂ] H) :
    IsStronglyMeasurableOpField μ (fun _ : E ↦ A) :=
  ⟨fun _ ↦ aestronglyMeasurable_const, ‖A‖, .of_forall fun _ ↦ le_rfl⟩

variable [CompleteSpace H]

/-- **Zak conjugation of a bounded `L`-periodic multiplication operator**:
for any bounded measurable `L`-periodic potential `V : E → ℂ`, `zakEquiv` conjugates `M_V` to the
constant-fiber decomposable operator `∫^⊕ M_{V|_Ω} dμ_{ΩDual}`. -/
theorem zakEquiv_mulBoundedLpCLM (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (V : E → ℂ) (hV_meas : AEStronglyMeasurable V (volume : Measure E))
    {C : ℝ} (hC0 : 0 ≤ C) (hV_bd : ∀ᵐ x ∂(volume : Measure E), ‖V x‖ ≤ C)
    (hV_per : ∀ γ : L, (fun x ↦ V (x + (γ : E))) =ᵐ[volume] V) :
    (zakEquiv (H := H) L hΩ hΩDual).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        mulBoundedLpCLM (volume : Measure E) V hV_meas hC0 hV_bd =
      strongDecomposableOp (fundamentalDomainMeasure ΩDual)
          (fun _ : E ↦ mulBoundedLpCLM (volume.restrict Ω) V hV_meas.restrict hC0
            (ae_restrict_of_ae hV_bd))
          (isStronglyMeasurableOpField_const _ _) ∘L
        (zakEquiv (H := H) L hΩ hΩDual).toContinuousLinearEquiv.toContinuousLinearMap := by
  let M_V := mulBoundedLpCLM (H := H) (volume : Measure E) V hV_meas hC0 hV_bd
  let M_Ω := mulBoundedLpCLM (H := H) (volume.restrict Ω) V hV_meas.restrict hC0
    (ae_restrict_of_ae hV_bd)
  let D := strongDecomposableOp (fundamentalDomainMeasure ΩDual) (fun _ : E ↦ M_Ω)
    (isStronglyMeasurableOpField_const _ _)
  ext1 f
  change zakEquiv L hΩ hΩDual (M_V f) = D (zakEquiv L hΩ hΩDual f)
  rw [zakEquiv_apply, zakEquiv_apply]
  have htile (γ : L) : latticeTileEquiv L hΩ (M_V f) γ = M_Ω (latticeTileEquiv L hΩ f γ) := by
    apply Lp.ext
    have hV_shift : (fun x ↦ V (x + (γ : E))) =ᵐ[volume.restrict Ω] V :=
      ae_restrict_of_ae (hV_per γ)
    have hqmp : QuasiMeasurePreserving (fun x : E ↦ x + (γ : E)) volume volume :=
      (measurePreserving_add_right (volume : Measure E) (γ : E)).quasiMeasurePreserving
    have hMf_shift : (fun x ↦ M_V f (x + (γ : E))) =ᵐ[volume.restrict Ω]
        fun x ↦ V (x + (γ : E)) • f (x + (γ : E)) :=
      ae_restrict_of_ae (hqmp.ae_eq_comp
        (coeFn_mulBoundedLpCLM (volume : Measure E) V hV_meas hC0 hV_bd f))
    filter_upwards [coeFn_latticeTileEquiv_apply L hΩ (M_V f) γ,
      coeFn_mulBoundedLpCLM (volume.restrict Ω) V hV_meas.restrict hC0 (ae_restrict_of_ae hV_bd)
        (latticeTileEquiv L hΩ f γ),
      coeFn_latticeTileEquiv_apply L hΩ f γ, hV_shift, hMf_shift] with x h1 h2 h3 h4 h5
    rw [h1, h5, h4, h2, h3]
  have hD_embed (γ : L) (u : Lp H 2 (volume.restrict Ω)) :
      D (dualFourierEmbed L hΩDual γ u) = dualFourierEmbed L hΩDual γ (M_Ω u) := by
    apply Lp.ext
    filter_upwards [strongDecomposableOp_apply_ae _ _ (dualFourierEmbed L hΩDual γ u),
      coeFn_dualFourierEmbed L hΩDual γ u,
      coeFn_dualFourierEmbed L hΩDual γ (M_Ω u)] with k h1 h2 h3
    rw [h1, h2, h3, map_smul]
  have hhas1 : HasSum (fun γ : L ↦ dualFourierEmbed L hΩDual γ (latticeTileEquiv L hΩ (M_V f) γ))
      (dualFourierSeriesEquiv L hΩDual (latticeTileEquiv L hΩ (M_V f))) :=
    hasSum_dualFourierSeriesEquiv L hΩDual _
  have hhas2 : HasSum (fun γ : L ↦ D (dualFourierEmbed L hΩDual γ (latticeTileEquiv L hΩ f γ)))
      (D (dualFourierSeriesEquiv L hΩDual (latticeTileEquiv L hΩ f))) :=
    (hasSum_dualFourierSeriesEquiv L hΩDual (latticeTileEquiv L hΩ f)).map D D.continuous
  simp_rw [hD_embed, ← htile] at hhas2
  exact hhas1.unique hhas2

/-- Pointwise Zak conjugation identity on `M_V f` for bounded `L`-periodic `V`. -/
theorem zakEquiv_mulBoundedLpCLM_apply (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (V : E → ℂ) (hV_meas : AEStronglyMeasurable V (volume : Measure E))
    {C : ℝ} (hC0 : 0 ≤ C) (hV_bd : ∀ᵐ x ∂(volume : Measure E), ‖V x‖ ≤ C)
    (hV_per : ∀ γ : L, (fun x ↦ V (x + (γ : E))) =ᵐ[volume] V)
    (f : Lp H 2 (volume : Measure E)) :
    zakEquiv L hΩ hΩDual (mulBoundedLpCLM (volume : Measure E) V hV_meas hC0 hV_bd f) =
      strongDecomposableOp (fundamentalDomainMeasure ΩDual)
        (fun _ : E ↦ mulBoundedLpCLM (volume.restrict Ω) V hV_meas.restrict hC0
          (ae_restrict_of_ae hV_bd))
        (isStronglyMeasurableOpField_const _ _) (zakEquiv L hΩ hΩDual f) :=
  congrArg (fun T : Lp H 2 volume →L[ℂ] _ ↦ T f)
    (zakEquiv_mulBoundedLpCLM (H := H) L hΩ hΩDual V hV_meas hC0 hV_bd hV_per)

/-- Fiberwise almost-everywhere action of `zakEquiv` on `M_V f` for bounded `L`-periodic `V`. -/
theorem zakEquiv_mulBoundedLpCLM_apply_ae (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (V : E → ℂ) (hV_meas : AEStronglyMeasurable V (volume : Measure E))
    {C : ℝ} (hC0 : 0 ≤ C) (hV_bd : ∀ᵐ x ∂(volume : Measure E), ‖V x‖ ≤ C)
    (hV_per : ∀ γ : L, (fun x ↦ V (x + (γ : E))) =ᵐ[volume] V)
    (f : Lp H 2 (volume : Measure E)) :
    ∀ᵐ k ∂(fundamentalDomainMeasure ΩDual),
      zakEquiv L hΩ hΩDual (mulBoundedLpCLM (volume : Measure E) V hV_meas hC0 hV_bd f) k =
        mulBoundedLpCLM (volume.restrict Ω) V hV_meas.restrict hC0 (ae_restrict_of_ae hV_bd)
          (zakEquiv L hΩ hΩDual f k) := by
  have heq := zakEquiv_mulBoundedLpCLM_apply (H := H) L hΩ hΩDual V hV_meas hC0 hV_bd hV_per f
  filter_upwards [strongDecomposableOp_apply_ae _ _ (zakEquiv L hΩ hΩDual f)] with k hk
  rw [heq, hk]

omit [CompleteSpace H] in
private lemma commute_blochGauge_mulBoundedLpCLM {Ω : Set E} (k : E)
    (V : E → ℂ) (hV_meas : AEStronglyMeasurable V (volume.restrict Ω))
    {C : ℝ} (hC0 : 0 ≤ C) (hV_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖V x‖ ≤ C)
    (u : Lp H 2 (volume.restrict Ω)) :
    blochGauge Ω k (mulBoundedLpCLM (volume.restrict Ω) V hV_meas hC0 hV_bd u) =
      mulBoundedLpCLM (volume.restrict Ω) V hV_meas hC0 hV_bd (blochGauge Ω k u) := by
  apply Lp.ext
  filter_upwards [coeFn_blochGauge Ω k (mulBoundedLpCLM (volume.restrict Ω) V hV_meas hC0 hV_bd u),
    coeFn_mulBoundedLpCLM (volume.restrict Ω) V hV_meas hC0 hV_bd u,
    coeFn_mulBoundedLpCLM (volume.restrict Ω) V hV_meas hC0 hV_bd (blochGauge Ω k u),
    coeFn_blochGauge Ω k u] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, smul_comm]

/-- **Periodic Gelfand–Bloch conjugation of a bounded `L`-periodic multiplication operator**:
`gelfandBlochEquiv` conjugates `M_V` to `∫^⊕ M_{V|_Ω} dμ_{ΩDual}`. -/
theorem gelfandBlochEquiv_mulBoundedLpCLM (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (V : E → ℂ) (hV_meas : AEStronglyMeasurable V (volume : Measure E))
    {C : ℝ} (hC0 : 0 ≤ C) (hV_bd : ∀ᵐ x ∂(volume : Measure E), ‖V x‖ ≤ C)
    (hV_per : ∀ γ : L, (fun x ↦ V (x + (γ : E))) =ᵐ[volume] V) :
    (gelfandBlochEquiv (H := H) L hΩ hΩDual).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        mulBoundedLpCLM (volume : Measure E) V hV_meas hC0 hV_bd =
      strongDecomposableOp (fundamentalDomainMeasure ΩDual)
          (fun _ : E ↦ mulBoundedLpCLM (volume.restrict Ω) V hV_meas.restrict hC0
            (ae_restrict_of_ae hV_bd))
          (isStronglyMeasurableOpField_const _ _) ∘L
        (gelfandBlochEquiv (H := H) L hΩ hΩDual).toContinuousLinearEquiv.toContinuousLinearMap := by
  ext1 f
  change gelfandBlochEquiv L hΩ hΩDual
      (mulBoundedLpCLM (volume : Measure E) V hV_meas hC0 hV_bd f) =
    strongDecomposableOp (fundamentalDomainMeasure ΩDual) _ (isStronglyMeasurableOpField_const _ _)
      (gelfandBlochEquiv L hΩ hΩDual f)
  rw [gelfandBlochEquiv_apply, gelfandBlochEquiv_apply]
  apply Lp.ext
  filter_upwards [coeFn_directIntegralGauge Ω ΩDual
      (zakEquiv L hΩ hΩDual (mulBoundedLpCLM (volume : Measure E) V hV_meas hC0 hV_bd f)),
    coeFn_directIntegralGauge Ω ΩDual (zakEquiv L hΩ hΩDual f),
    zakEquiv_mulBoundedLpCLM_apply_ae L hΩ hΩDual V hV_meas hC0 hV_bd hV_per f,
    strongDecomposableOp_apply_ae _ _ (directIntegralGauge Ω ΩDual (zakEquiv L hΩ hΩDual f))]
    with k h1 h2 h3 h4
  rw [h1, h3, h4, h2, commute_blochGauge_mulBoundedLpCLM]

end PeriodicMulConjugation

section LatticeTranslationsAndDirectIntegral

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Unitary `L²` translation operator `(translateLpₗᵢ ℓ f)(x) = f(x + ℓ)`. -/
def translateLpₗᵢ (ℓ : E) : Lp H 2 (volume : Measure E) ≃ₗᵢ[ℂ] Lp H 2 (volume : Measure E) where
  toLinearMap := (Lp.compMeasurePreservingₗᵢ ℂ (fun x : E ↦ x + ℓ)
    (measurePreserving_add_right (volume : Measure E) ℓ)).toLinearMap
  invFun := Lp.compMeasurePreserving (fun x : E ↦ x - ℓ)
    (measurePreserving_sub_right (volume : Measure E) ℓ)
  left_inv f := Lp.ext <| by
    let mpAdd := measurePreserving_add_right (volume : Measure E) ℓ
    let mpSub := measurePreserving_sub_right (volume : Measure E) ℓ
    let T := Lp.compMeasurePreserving (fun x : E ↦ x + ℓ) mpAdd (E := H) (p := 2)
    let Tinv := Lp.compMeasurePreserving (fun x : E ↦ x - ℓ) mpSub (E := H) (p := 2)
    filter_upwards [Lp.coeFn_compMeasurePreserving (T f) mpSub,
      mpSub.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving f mpAdd)]
      with x h1 h2
    change (Tinv (T f)) x = f x
    rw [h1, h2]
    simp
  right_inv f := Lp.ext <| by
    let mpAdd := measurePreserving_add_right (volume : Measure E) ℓ
    let mpSub := measurePreserving_sub_right (volume : Measure E) ℓ
    let T := Lp.compMeasurePreserving (fun x : E ↦ x + ℓ) mpAdd (E := H) (p := 2)
    let Tinv := Lp.compMeasurePreserving (fun x : E ↦ x - ℓ) mpSub (E := H) (p := 2)
    filter_upwards [Lp.coeFn_compMeasurePreserving (Tinv f) mpAdd,
      mpAdd.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving f mpSub)]
      with x h1 h2
    change (T (Tinv f)) x = f x
    rw [h1, h2]
    simp
  norm_map' f := (Lp.compMeasurePreservingₗᵢ ℂ (fun x : E ↦ x + ℓ)
    (measurePreserving_add_right (volume : Measure E) ℓ)).norm_map f

theorem coeFn_translateLpₗᵢ (ℓ : E) (f : Lp H 2 (volume : Measure E)) :
    ⇑(translateLpₗᵢ ℓ f) =ᵐ[volume] fun x ↦ f (x + ℓ) := by
  change ⇑(Lp.compMeasurePreserving (fun x : E ↦ x + ℓ)
    (measurePreserving_add_right (volume : Measure E) ℓ) f) =ᵐ[volume] _
  exact Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right (volume : Measure E) ℓ)

@[simp]
theorem translateLpₗᵢ_zero (f : Lp H 2 (volume : Measure E)) :
    translateLpₗᵢ (0 : E) f = f := by
  apply Lp.ext
  filter_upwards [coeFn_translateLpₗᵢ (0 : E) f] with x hx
  simpa using hx

theorem translateLpₗᵢ_add (ℓ₁ ℓ₂ : E) (f : Lp H 2 (volume : Measure E)) :
    translateLpₗᵢ (ℓ₁ + ℓ₂) f = translateLpₗᵢ ℓ₁ (translateLpₗᵢ ℓ₂ f) := by
  apply Lp.ext
  filter_upwards [coeFn_translateLpₗᵢ (ℓ₁ + ℓ₂) f,
    coeFn_translateLpₗᵢ ℓ₁ (translateLpₗᵢ ℓ₂ f),
    (measurePreserving_add_right (volume : Measure E) ℓ₁).quasiMeasurePreserving.ae_eq_comp
      (coeFn_translateLpₗᵢ ℓ₂ f)] with x h1 h2 h3
  dsimp only [Function.comp_apply] at h3
  rw [h1, h2, h3, add_assoc]

@[simp]
theorem translateLpₗᵢ_symm (ℓ : E) :
    (translateLpₗᵢ (H := H) ℓ).symm = translateLpₗᵢ (-ℓ) := by
  refine LinearIsometryEquiv.ext fun f ↦ ?_
  apply (translateLpₗᵢ (H := H) ℓ).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← translateLpₗᵢ_add, add_neg_cancel,
    translateLpₗᵢ_zero]

theorem norm_translateLpₗᵢ (ℓ : E) (f : Lp H 2 (volume : Measure E)) :
    ‖translateLpₗᵢ ℓ f‖ = ‖f‖ :=
  (translateLpₗᵢ ℓ).norm_map f

theorem inner_translateLpₗᵢ (ℓ : E) (f g : Lp H 2 (volume : Measure E)) :
    ⟪translateLpₗᵢ ℓ f, translateLpₗᵢ ℓ g⟫_ℂ = ⟪f, g⟫_ℂ :=
  (translateLpₗᵢ ℓ).inner_map_map f g

/-- The character-multiplication field `k ↦ 𝐞(⟪k, ℓ⟫) • Id` is strongly measurable. -/
lemma isStronglyMeasurableOpField_latticeChar (Ω : Set E) (ΩDual : Set E)
    {L : Submodule ℤ E} (ℓ : L) :
    IsStronglyMeasurableOpField (fundamentalDomainMeasure ΩDual)
      (fun k : E ↦ (Real.fourierChar ⟪k, (ℓ : E)⟫_ℝ : ℂ) •
        (1 : Lp H 2 (volume.restrict Ω) →L[ℂ] Lp H 2 (volume.restrict Ω))) :=
  ⟨fun u ↦ (by fun_prop : Continuous fun k : E ↦
      (Real.fourierChar ⟪k, (ℓ : E)⟫_ℝ : ℂ) • u).aestronglyMeasurable,
    1, .of_forall fun k ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
      simp [norm_smul, Circle.norm_coe]⟩

variable [CompleteSpace H]

/-- **Zak conjugation of lattice translations**:
for every `ℓ ∈ L`, `zakEquiv` conjugates `translateLpₗᵢ ℓ` to fiberwise multiplication by the
character `k ↦ 𝐞(⟪k, ℓ⟫)`. -/
theorem zakEquiv_translate_lattice (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume) (ℓ : L)
    (f : Lp H 2 (volume : Measure E)) :
    zakEquiv L hΩ hΩDual (translateLpₗᵢ (ℓ : E) f) =
      strongDecomposableOp (fundamentalDomainMeasure ΩDual)
        (fun k : E ↦ (Real.fourierChar ⟪k, (ℓ : E)⟫_ℝ : ℂ) •
          (1 : Lp H 2 (volume.restrict Ω) →L[ℂ] Lp H 2 (volume.restrict Ω)))
        (isStronglyMeasurableOpField_latticeChar Ω ΩDual ℓ)
        (zakEquiv L hΩ hΩDual f) := by
  let D := strongDecomposableOp (fundamentalDomainMeasure ΩDual)
    (fun k : E ↦ (Real.fourierChar ⟪k, (ℓ : E)⟫_ℝ : ℂ) •
      (1 : Lp H 2 (volume.restrict Ω) →L[ℂ] Lp H 2 (volume.restrict Ω)))
    (isStronglyMeasurableOpField_latticeChar Ω ΩDual ℓ)
  have htile (γ : L) :
      latticeTileEquiv L hΩ (translateLpₗᵢ (ℓ : E) f) γ = latticeTileEquiv L hΩ f (γ + ℓ) := by
    apply Lp.ext
    have htr : (fun x ↦ translateLpₗᵢ (ℓ : E) f (x + (γ : E))) =ᵐ[volume.restrict Ω]
        fun x ↦ f (x + (γ : E) + (ℓ : E)) :=
      ae_restrict_of_ae <|
        (measurePreserving_add_right (volume : Measure E) (γ : E)).quasiMeasurePreserving.ae_eq_comp
          (coeFn_translateLpₗᵢ (ℓ : E) f)
    filter_upwards [coeFn_latticeTileEquiv_apply L hΩ (translateLpₗᵢ (ℓ : E) f) γ,
      coeFn_latticeTileEquiv_apply L hΩ f (γ + ℓ), htr] with x h1 h2 h3
    rw [h1, h3, h2]
    simp [add_assoc]
  have hD_embed (γ : L) (u : Lp H 2 (volume.restrict Ω)) :
      D (dualFourierEmbed L hΩDual (γ + ℓ) u) = dualFourierEmbed L hΩDual γ u := by
    apply Lp.ext
    filter_upwards [strongDecomposableOp_apply_ae _ _ (dualFourierEmbed L hΩDual (γ + ℓ) u),
      coeFn_dualFourierEmbed L hΩDual (γ + ℓ) u,
      coeFn_dualFourierEmbed L hΩDual γ u] with k h1 h2 h3
    rw [h1, h2, h3]
    change (Real.fourierChar ⟪k, (ℓ : E)⟫_ℝ : ℂ) •
        ((Real.fourierChar (-⟪k, ((γ + ℓ : L) : E)⟫_ℝ) : ℂ) • u) =
      (Real.fourierChar (-⟪k, (γ : E)⟫_ℝ) : ℂ) • u
    rw [smul_smul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
    congr 3
    rw [Submodule.coe_add, inner_add_right]
    ring
  let e : L ≃ L := Equiv.addRight ℓ
  have hhas1 : HasSum (fun γ : L ↦ dualFourierEmbed L hΩDual γ
        (latticeTileEquiv L hΩ (translateLpₗᵢ (ℓ : E) f) γ))
      (zakEquiv L hΩ hΩDual (translateLpₗᵢ (ℓ : E) f)) :=
    hasSum_dualFourierSeriesEquiv L hΩDual _
  have hhas2 : HasSum (fun γ : L ↦ D (dualFourierEmbed L hΩDual γ (latticeTileEquiv L hΩ f γ)))
      (D (zakEquiv L hΩ hΩDual f)) :=
    (hasSum_dualFourierSeriesEquiv L hΩDual _).map D D.continuous
  have hhas2' : HasSum (fun γ : L ↦
      D (dualFourierEmbed L hΩDual (γ + ℓ) (latticeTileEquiv L hΩ f (γ + ℓ))))
      (D (zakEquiv L hΩ hΩDual f)) :=
    e.hasSum_iff.mpr hhas2
  simp_rw [hD_embed, ← htile] at hhas2'
  exact hhas1.unique hhas2'

/-- Fiberwise character eigenvalue identity for `zakEquiv` under lattice translations. -/
theorem zakEquiv_translate_lattice_apply_ae (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume) (ℓ : L)
    (f : Lp H 2 (volume : Measure E)) :
    ∀ᵐ k ∂(fundamentalDomainMeasure ΩDual),
      zakEquiv L hΩ hΩDual (translateLpₗᵢ (ℓ : E) f) k =
        (Real.fourierChar ⟪k, (ℓ : E)⟫_ℝ : ℂ) • zakEquiv L hΩ hΩDual f k := by
  rw [zakEquiv_translate_lattice L hΩ hΩDual ℓ f]
  filter_upwards [strongDecomposableOp_apply_ae _ _ (zakEquiv L hΩ hΩDual f)] with k hk
  rw [hk]
  rfl

/-- **Periodic Gelfand–Bloch conjugation of lattice translations**:
for every `ℓ ∈ L`, `gelfandBlochEquiv` conjugates `translateLpₗᵢ ℓ` to fiberwise multiplication by
`k ↦ 𝐞(⟪k, ℓ⟫)`. -/
theorem gelfandBlochEquiv_translate_lattice (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume) (ℓ : L)
    (f : Lp H 2 (volume : Measure E)) :
    gelfandBlochEquiv L hΩ hΩDual (translateLpₗᵢ (ℓ : E) f) =
      strongDecomposableOp (fundamentalDomainMeasure ΩDual)
        (fun k : E ↦ (Real.fourierChar ⟪k, (ℓ : E)⟫_ℝ : ℂ) •
          (1 : Lp H 2 (volume.restrict Ω) →L[ℂ] Lp H 2 (volume.restrict Ω)))
        (isStronglyMeasurableOpField_latticeChar Ω ΩDual ℓ)
        (gelfandBlochEquiv L hΩ hΩDual f) := by
  apply Lp.ext
  filter_upwards [coeFn_directIntegralGauge Ω ΩDual
      (zakEquiv L hΩ hΩDual (translateLpₗᵢ (ℓ : E) f)),
    coeFn_directIntegralGauge Ω ΩDual (zakEquiv L hΩ hΩDual f),
    zakEquiv_translate_lattice_apply_ae L hΩ hΩDual ℓ f,
    strongDecomposableOp_apply_ae _ _ (gelfandBlochEquiv L hΩ hΩDual f)] with k h1 h2 h3 h4
  change directIntegralGauge Ω ΩDual (zakEquiv L hΩ hΩDual (translateLpₗᵢ (ℓ : E) f)) k = _
  rw [h1, h3, map_smul, ← h2, h4]
  rfl

/-- Operator pulled back from a strongly measurable fiber field `A : E → End(L²(Ω; H))` across
`gelfandBlochEquiv`. -/
@[expose] def decomposableGelfandBlochOp (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (A : E → (Lp H 2 (volume.restrict Ω) →L[ℂ] Lp H 2 (volume.restrict Ω)))
    (hA : IsStronglyMeasurableOpField (fundamentalDomainMeasure ΩDual) A) :
    Lp H 2 (volume : Measure E) →L[ℂ] Lp H 2 (volume : Measure E) :=
  unitaryConjStrongDecomposableOp (gelfandBlochEquiv (H := H) L hΩ hΩDual) A hA

/-- Definitional unfolding of `decomposableGelfandBlochOp`. -/
theorem decomposableGelfandBlochOp_def (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (A : E → (Lp H 2 (volume.restrict Ω) →L[ℂ] Lp H 2 (volume.restrict Ω)))
    (hA : IsStronglyMeasurableOpField (fundamentalDomainMeasure ΩDual) A) :
    decomposableGelfandBlochOp L hΩ hΩDual A hA =
      (((gelfandBlochEquiv (H := H) L hΩ hΩDual).symm :
          DirectIntegral (fundamentalDomainMeasure ΩDual) (Lp H 2 (volume.restrict Ω)) →L[ℂ]
            Lp H 2 (volume : Measure E)) ∘L
        strongDecomposableOp (fundamentalDomainMeasure ΩDual) A hA ∘L
        (gelfandBlochEquiv (H := H) L hΩ hΩDual :
          Lp H 2 (volume : Measure E) →L[ℂ]
            DirectIntegral (fundamentalDomainMeasure ΩDual) (Lp H 2 (volume.restrict Ω)))) :=
  unitaryConjStrongDecomposableOp_def (gelfandBlochEquiv (H := H) L hΩ hΩDual) A hA

/-- Evaluation formula for `decomposableGelfandBlochOp`. -/
theorem decomposableGelfandBlochOp_apply (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (A : E → (Lp H 2 (volume.restrict Ω) →L[ℂ] Lp H 2 (volume.restrict Ω)))
    (hA : IsStronglyMeasurableOpField (fundamentalDomainMeasure ΩDual) A)
    (f : Lp H 2 (volume : Measure E)) :
    decomposableGelfandBlochOp L hΩ hΩDual A hA f =
      (gelfandBlochEquiv L hΩ hΩDual).symm
        (strongDecomposableOp (fundamentalDomainMeasure ΩDual) A hA
          (gelfandBlochEquiv L hΩ hΩDual f)) :=
  rfl

/-- Fiberwise almost-everywhere action of `decomposableGelfandBlochOp` under
`gelfandBlochEquiv`. -/
theorem gelfandBlochEquiv_decomposableGelfandBlochOp_apply_ae
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (A : E → (Lp H 2 (volume.restrict Ω) →L[ℂ] Lp H 2 (volume.restrict Ω)))
    (hA : IsStronglyMeasurableOpField (fundamentalDomainMeasure ΩDual) A)
    (f : Lp H 2 (volume : Measure E)) :
    ∀ᵐ k ∂(fundamentalDomainMeasure ΩDual),
      gelfandBlochEquiv L hΩ hΩDual (decomposableGelfandBlochOp L hΩ hΩDual A hA f) k =
        A k (gelfandBlochEquiv L hΩ hΩDual f k) :=
  apply_unitaryConjStrongDecomposableOp_ae (gelfandBlochEquiv (H := H) L hΩ hΩDual) A hA f

/-- Every Gelfand–Bloch decomposable operator commutes with all lattice translations `τ_ℓ`
(`ℓ ∈ L`). -/
theorem commute_translateLp_decomposableGelfandBlochOp (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (A : E → (Lp H 2 (volume.restrict Ω) →L[ℂ] Lp H 2 (volume.restrict Ω)))
    (hA : IsStronglyMeasurableOpField (fundamentalDomainMeasure ΩDual) A) (ℓ : L) :
    Commute (translateLpₗᵢ (H := H) (ℓ : E)).toLinearIsometry.toContinuousLinearMap
      (decomposableGelfandBlochOp L hΩ hΩDual A hA) := by
  rw [Commute, SemiconjBy]
  ext1 f
  change translateLpₗᵢ (ℓ : E) (decomposableGelfandBlochOp L hΩ hΩDual A hA f) =
    decomposableGelfandBlochOp L hΩ hΩDual A hA (translateLpₗᵢ (ℓ : E) f)
  apply (gelfandBlochEquiv (H := H) L hΩ hΩDual).injective
  simp only [decomposableGelfandBlochOp_apply, gelfandBlochEquiv_translate_lattice,
    LinearIsometryEquiv.apply_symm_apply]
  have hcomm : strongDecomposableOp (fundamentalDomainMeasure ΩDual)
      (fun k : E ↦ (Real.fourierChar ⟪k, (ℓ : E)⟫_ℝ : ℂ) •
        (1 : Lp H 2 (volume.restrict Ω) →L[ℂ] Lp H 2 (volume.restrict Ω)))
      (isStronglyMeasurableOpField_latticeChar Ω ΩDual ℓ) *
      strongDecomposableOp (fundamentalDomainMeasure ΩDual) A hA =
    strongDecomposableOp (fundamentalDomainMeasure ΩDual) A hA *
      strongDecomposableOp (fundamentalDomainMeasure ΩDual)
        (fun k : E ↦ (Real.fourierChar ⟪k, (ℓ : E)⟫_ℝ : ℂ) •
          (1 : Lp H 2 (volume.restrict Ω) →L[ℂ] Lp H 2 (volume.restrict Ω)))
        (isStronglyMeasurableOpField_latticeChar Ω ΩDual ℓ) :=
    strongDecomposableOp_comm_of_ae (isStronglyMeasurableOpField_latticeChar Ω ΩDual ℓ) hA
      (.of_forall fun k ↦ by
        ext1 u
        change ((Real.fourierChar ⟪k, (ℓ : E)⟫_ℝ : ℂ) •
            (1 : Lp H 2 (volume.restrict Ω) →L[ℂ] _)) (A k u) =
          A k (((Real.fourierChar ⟪k, (ℓ : E)⟫_ℝ : ℂ) •
            (1 : Lp H 2 (volume.restrict Ω) →L[ℂ] _)) u)
        simp)
  exact congrArg (fun T : DirectIntegral (fundamentalDomainMeasure ΩDual)
      (Lp H 2 (volume.restrict Ω)) →L[ℂ] _ ↦ T (gelfandBlochEquiv L hΩ hΩDual f)) hcomm

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- Separability of `L²(Ω, vol|_Ω; H)` for finite-measure fundamental domains. -/
lemma separableSpace_lp_restrict [TopologicalSpace.SeparableSpace H]
    {Ω : Set E} (hΩ_fin : volume Ω < ⊤) :
    TopologicalSpace.SeparableSpace (Lp H 2 (volume.restrict Ω)) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩ_fin⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have : _root_.SecondCountableTopology (Lp H 2 (volume.restrict Ω)) := inferInstance
  infer_instance

/-- Pointwise adjoint of a strongly measurable field of operators on `L²(Ω, vol|_Ω; H)`. -/
lemma isStronglyMeasurableOpField_adjoint_lp [TopologicalSpace.SeparableSpace H]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    {A : E → (Lp H 2 (volume.restrict Ω) →L[ℂ] Lp H 2 (volume.restrict Ω))}
    (hA : IsStronglyMeasurableOpField (fundamentalDomainMeasure ΩDual) A) :
    IsStronglyMeasurableOpField (fundamentalDomainMeasure ΩDual) (fun k ↦ (A k).adjoint) :=
  let _ : TopologicalSpace.SeparableSpace (Lp H 2 (volume.restrict Ω)) :=
    separableSpace_lp_restrict (volume_fundamentalDomain_lt_top hΩ)
  hA.adjoint

/-- **Direct-integral operator norm formula** for `decomposableGelfandBlochOp`: the `L²(E; H)`
operator norm equals the essential supremum of the fiber operator norms `‖A k‖`. -/
theorem norm_decomposableGelfandBlochOp [TopologicalSpace.SeparableSpace H]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (A : E → (Lp H 2 (volume.restrict Ω) →L[ℂ] Lp H 2 (volume.restrict Ω)))
    (hA : IsStronglyMeasurableOpField (fundamentalDomainMeasure ΩDual) A) :
    ‖decomposableGelfandBlochOp L hΩ hΩDual A hA‖ =
      (eLpNorm (fun k ↦ ‖A k‖) ⊤ (fundamentalDomainMeasure ΩDual)).toReal := by
  have : TopologicalSpace.SeparableSpace (Lp H 2 (volume.restrict Ω)) :=
    separableSpace_lp_restrict (volume_fundamentalDomain_lt_top hΩ)
  have : IsProbabilityMeasure (fundamentalDomainMeasure ΩDual) :=
    isProbabilityMeasure_fundamentalDomainMeasure hΩDual
  rw [decomposableGelfandBlochOp, norm_unitaryConjStrongDecomposableOp_eq,
    norm_strongDecomposableOp A hA]

/-- **Direct-integral adjoint formula** for `decomposableGelfandBlochOp`. -/
theorem adjoint_decomposableGelfandBlochOp [TopologicalSpace.SeparableSpace H]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (A : E → (Lp H 2 (volume.restrict Ω) →L[ℂ] Lp H 2 (volume.restrict Ω)))
    (hA : IsStronglyMeasurableOpField (fundamentalDomainMeasure ΩDual) A) :
    (decomposableGelfandBlochOp L hΩ hΩDual A hA).adjoint =
      decomposableGelfandBlochOp L hΩ hΩDual (fun k ↦ (A k).adjoint)
        (isStronglyMeasurableOpField_adjoint_lp L hΩ hA) := by
  have : TopologicalSpace.SeparableSpace (Lp H 2 (volume.restrict Ω)) :=
    separableSpace_lp_restrict (volume_fundamentalDomain_lt_top hΩ)
  exact adjoint_unitaryConjStrongDecomposableOp (gelfandBlochEquiv (H := H) L hΩ hΩDual) A hA

/-- **Fiberwise self-adjointness criterion** for `decomposableGelfandBlochOp`:
`decomposableGelfandBlochOp` is self-adjoint if and only if almost every fiber `A k` is
self-adjoint. -/
theorem isSelfAdjoint_decomposableGelfandBlochOp_iff [TopologicalSpace.SeparableSpace H]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (A : E → (Lp H 2 (volume.restrict Ω) →L[ℂ] Lp H 2 (volume.restrict Ω)))
    (hA : IsStronglyMeasurableOpField (fundamentalDomainMeasure ΩDual) A) :
    IsSelfAdjoint (decomposableGelfandBlochOp L hΩ hΩDual A hA) ↔
      ∀ᵐ k ∂(fundamentalDomainMeasure ΩDual), IsSelfAdjoint (A k) := by
  have : TopologicalSpace.SeparableSpace (Lp H 2 (volume.restrict Ω)) :=
    separableSpace_lp_restrict (volume_fundamentalDomain_lt_top hΩ)
  have : IsProbabilityMeasure (fundamentalDomainMeasure ΩDual) :=
    isProbabilityMeasure_fundamentalDomainMeasure hΩDual
  exact isSelfAdjoint_unitaryConjStrongDecomposableOp_iff
    (gelfandBlochEquiv (H := H) L hΩ hΩDual) A hA

/-- **Fiberwise normality criterion** for `decomposableGelfandBlochOp`:
`decomposableGelfandBlochOp` is normal if and only if almost every fiber `A k` is normal. -/
theorem isStarNormal_decomposableGelfandBlochOp_iff [TopologicalSpace.SeparableSpace H]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (A : E → (Lp H 2 (volume.restrict Ω) →L[ℂ] Lp H 2 (volume.restrict Ω)))
    (hA : IsStronglyMeasurableOpField (fundamentalDomainMeasure ΩDual) A) :
    IsStarNormal (decomposableGelfandBlochOp L hΩ hΩDual A hA) ↔
      ∀ᵐ k ∂(fundamentalDomainMeasure ΩDual), IsStarNormal (A k) := by
  have : TopologicalSpace.SeparableSpace (Lp H 2 (volume.restrict Ω)) :=
    separableSpace_lp_restrict (volume_fundamentalDomain_lt_top hΩ)
  have : IsProbabilityMeasure (fundamentalDomainMeasure ΩDual) :=
    isProbabilityMeasure_fundamentalDomainMeasure hΩDual
  rw [← isStarNormal_strongDecomposableOp_iff hA, isStarNormal_iff, isStarNormal_iff]
  simp only [Commute, SemiconjBy, star_eq_adjoint]
  rw [decomposableGelfandBlochOp, adjoint_unitaryConjStrongDecomposableOp,
    unitaryConjStrongDecomposableOp_mul, unitaryConjStrongDecomposableOp_mul,
    adjoint_strongDecomposableOp hA, strongDecomposableOp_mul, strongDecomposableOp_mul]
  constructor
  · intro h
    ext1 F
    have hF := congrArg (fun M : Lp H 2 volume →L[ℂ] Lp H 2 volume ↦
      gelfandBlochEquiv L hΩ hΩDual (M ((gelfandBlochEquiv L hΩ hΩDual).symm F))) h
    simpa only [unitaryConjStrongDecomposableOp_apply, LinearIsometryEquiv.apply_symm_apply] using
      hF
  · intro h
    ext1 f
    have hf := congrArg (fun M ↦
      (gelfandBlochEquiv L hΩ hΩDual).symm (M (gelfandBlochEquiv L hΩ hΩDual f))) h
    simpa only [unitaryConjStrongDecomposableOp_apply] using hf

/-- **Direct-integral numerical-radius formula** for `decomposableGelfandBlochOp`. -/
theorem numericalRadius_decomposableGelfandBlochOp [TopologicalSpace.SeparableSpace H]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (A : E → (Lp H 2 (volume.restrict Ω) →L[ℂ] Lp H 2 (volume.restrict Ω)))
    (hA : IsStronglyMeasurableOpField (fundamentalDomainMeasure ΩDual) A) :
    (decomposableGelfandBlochOp L hΩ hΩDual A hA).numericalRadius =
      (eLpNorm (fun k ↦ (A k).numericalRadius) ⊤ (fundamentalDomainMeasure ΩDual)).toReal := by
  have : TopologicalSpace.SeparableSpace (Lp H 2 (volume.restrict Ω)) :=
    separableSpace_lp_restrict (volume_fundamentalDomain_lt_top hΩ)
  have : IsProbabilityMeasure (fundamentalDomainMeasure ΩDual) :=
    isProbabilityMeasure_fundamentalDomainMeasure hΩDual
  rw [← numericalRadius_strongDecomposableOp A hA]
  let S := strongDecomposableOp (fundamentalDomainMeasure ΩDual) A hA
  let T := decomposableGelfandBlochOp L hΩ hΩDual A hA
  let U := gelfandBlochEquiv (H := H) L hΩ hΩDual
  change T.numericalRadius = S.numericalRadius
  refine le_antisymm ?_ ?_
  · rw [numericalRadius_le_iff S.numericalRadius_nonneg]
    intro f hf
    have hT : ⟪f, T f⟫_ℂ = ⟪U f, S (U f)⟫_ℂ := by
      rw [← U.inner_map_map f (T f)]
      congr 1
      change U (U.symm (S (U f))) = S (U f)
      exact U.apply_symm_apply (S (U f))
    calc
      ‖⟪f, T f⟫_ℂ‖ = ‖⟪U f, S (U f)⟫_ℂ‖ := by rw [hT]
      _ ≤ S.numericalRadius * ‖U f‖ ^ 2 := S.norm_inner_apply_self_le_numericalRadius (U f)
      _ = S.numericalRadius := by rw [U.norm_map, hf, one_pow, mul_one]
  · rw [numericalRadius_le_iff T.numericalRadius_nonneg]
    intro F hF
    have hS : ⟪F, S F⟫_ℂ = ⟪U.symm F, T (U.symm F)⟫_ℂ := by
      rw [← U.symm.inner_map_map F (S F)]
      congr 1
      change U.symm (S F) = U.symm (S (U (U.symm F)))
      exact congrArg (fun x ↦ U.symm (S x)) (U.apply_symm_apply F).symm
    calc
      ‖⟪F, S F⟫_ℂ‖ = ‖⟪U.symm F, T (U.symm F)⟫_ℂ‖ := by rw [hS]
      _ ≤ T.numericalRadius * ‖U.symm F‖ ^ 2 :=
          T.norm_inner_apply_self_le_numericalRadius (U.symm F)
      _ = T.numericalRadius := by rw [U.symm.norm_map, hF, one_pow, mul_one]

end LatticeTranslationsAndDirectIntegral

section FourierMultipliers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Fiber operator on `L²(Ω, vol|_Ω; ℂ)` corresponding to a constant-coefficient Fourier
multiplier with bounded symbol `m : E → ℂ` at quasimomentum `k : E`: conjugates
`fourierMultiplierFD L hΩ (fun κ ↦ m (k + (κ : E)))` across `fundamentalDomainMeasureL2Equiv`. -/
def shiftedPeriodicMultiplier (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω : Set E} (hΩ : IsAddFundamentalDomain L Ω volume) (m : E → ℂ)
    (hm_bd : ∃ C, ∀ ξ, ‖m ξ‖ ≤ C) (k : E) :
    Lp ℂ 2 (volume.restrict Ω) →L[ℂ] Lp ℂ 2 (volume.restrict Ω) :=
  (fundamentalDomainMeasureL2Equiv L hΩ).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    fourierMultiplierFD L hΩ (fun κ ↦ m (k + (κ : E)))
      ⟨hm_bd.choose, fun _ ↦ hm_bd.choose_spec _⟩ ∘L
    (fundamentalDomainMeasureL2Equiv L hΩ).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem shiftedPeriodicMultiplier_def (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω : Set E} (hΩ : IsAddFundamentalDomain L Ω volume) (m : E → ℂ)
    (hm_bd : ∃ C, ∀ ξ, ‖m ξ‖ ≤ C) (k : E) :
    shiftedPeriodicMultiplier L hΩ m hm_bd k =
      (fundamentalDomainMeasureL2Equiv L hΩ).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        fourierMultiplierFD L hΩ (fun κ ↦ m (k + (κ : E)))
          ⟨hm_bd.choose, fun _ ↦ hm_bd.choose_spec _⟩ ∘L
        (fundamentalDomainMeasureL2Equiv L hΩ).symm.toContinuousLinearEquiv.toContinuousLinearMap :=
  by ext1 u; rfl

theorem shiftedPeriodicMultiplier_apply (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω : Set E} (hΩ : IsAddFundamentalDomain L Ω volume) (m : E → ℂ)
    (hm_bd : ∃ C, ∀ ξ, ‖m ξ‖ ≤ C) (k : E) (u : Lp ℂ 2 (volume.restrict Ω)) :
    shiftedPeriodicMultiplier L hΩ m hm_bd k u =
      fundamentalDomainMeasureL2Equiv L hΩ
        (fourierMultiplierFD L hΩ (fun κ ↦ m (k + (κ : E)))
          ⟨hm_bd.choose, fun _ ↦ hm_bd.choose_spec _⟩
          ((fundamentalDomainMeasureL2Equiv L hΩ).symm u)) := by
  rfl

@[simp]
theorem fourierCoeffFD_shiftedPeriodicMultiplier (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {Ω : Set E} (hΩ : IsAddFundamentalDomain L Ω volume) (m : E → ℂ)
    (hm_bd : ∃ C, ∀ ξ, ‖m ξ‖ ≤ C) (k : E) (u : Lp ℂ 2 (volume.restrict Ω))
    (κ : ZLattice.dual L) :
    fourierCoeffFD L Ω (shiftedPeriodicMultiplier L hΩ m hm_bd k u) κ =
      m (k + (κ : E)) * fourierCoeffFD L Ω u κ := by
  have hcov_pos : 0 < ZLattice.covolume L volume := ZLattice.covolume_pos L volume
  have hsqrt_ne : (Real.sqrt (ZLattice.covolume L volume) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hcov_pos).ne'
  let EΩ := fundamentalDomainMeasureL2Equiv (F := ℂ) L hΩ
  let v : Lp ℂ 2 (fundamentalDomainMeasure Ω) := EΩ.symm u
  let w : Lp ℂ 2 (fundamentalDomainMeasure Ω) :=
    fourierMultiplierFD L hΩ (fun κ' ↦ m (k + (κ' : E)))
      ⟨hm_bd.choose, fun _ ↦ hm_bd.choose_spec _⟩ v
  have hw_ae : (EΩ w : E → ℂ) =ᵐ[fundamentalDomainMeasure Ω]
      (Real.sqrt (ZLattice.covolume L volume)⁻¹ : ℂ) • (w : E → ℂ) :=
    (ae_fundamentalDomainMeasure_iff hΩ).mpr (fundamentalDomainMeasureL2Equiv_coeFn L hΩ w)
  have hv_ae : (v : E → ℂ) =ᵐ[fundamentalDomainMeasure Ω]
      (Real.sqrt (ZLattice.covolume L volume) : ℂ) • (u : E → ℂ) :=
    (ae_fundamentalDomainMeasure_iff hΩ).mpr (fundamentalDomainMeasureL2Equiv_symm_coeFn L hΩ u)
  rw [shiftedPeriodicMultiplier_apply, fourierCoeffFD_congr_ae hw_ae, fourierCoeffFD_smul]
  change (Real.sqrt (ZLattice.covolume L volume)⁻¹ : ℂ) * fourierCoeffFD L Ω w κ = _
  rw [fourierCoeffFD_fourierMultiplierFD L hΩ, fourierCoeffFD_congr_ae hv_ae, fourierCoeffFD_smul,
    Real.sqrt_inv, Complex.ofReal_inv]
  calc
    (Real.sqrt (ZLattice.covolume L volume) : ℂ)⁻¹ *
        (m (k + (κ : E)) * ((Real.sqrt (ZLattice.covolume L volume) : ℂ) *
          fourierCoeffFD L Ω u κ))
      = ((Real.sqrt (ZLattice.covolume L volume) : ℂ)⁻¹ *
          (Real.sqrt (ZLattice.covolume L volume) : ℂ)) *
          (m (k + (κ : E)) * fourierCoeffFD L Ω u κ) := by ring
    _ = m (k + (κ : E)) * fourierCoeffFD L Ω u κ := by
        rw [inv_mul_cancel₀ hsqrt_ne, one_mul]

/-- Operator norm bound for `shiftedPeriodicMultiplier`. -/
theorem norm_shiftedPeriodicMultiplier_le (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω : Set E} (hΩ : IsAddFundamentalDomain L Ω volume) (m : E → ℂ)
    (hm_bd : ∃ C, ∀ ξ, ‖m ξ‖ ≤ C) (k : E) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ ξ, ‖m ξ‖ ≤ C) :
    ‖shiftedPeriodicMultiplier L hΩ m hm_bd k‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun u ↦ ?_
  rw [shiftedPeriodicMultiplier_apply, norm_fundamentalDomainMeasureL2Equiv]
  have hle := (fourierMultiplierFD L hΩ (fun κ ↦ m (k + (κ : E)))
    ⟨hm_bd.choose, fun _ ↦ hm_bd.choose_spec _⟩).le_opNorm
      ((fundamentalDomainMeasureL2Equiv L hΩ).symm u)
  have hnorm : ‖fourierMultiplierFD L hΩ (fun κ ↦ m (k + (κ : E)))
      ⟨hm_bd.choose, fun _ ↦ hm_bd.choose_spec _⟩‖ ≤ C :=
    norm_fourierMultiplierFD_le L hΩ _ _ hC0 fun _ ↦ hC _
  calc
    ‖fourierMultiplierFD L hΩ (fun κ ↦ m (k + (κ : E)))
        ⟨hm_bd.choose, fun _ ↦ hm_bd.choose_spec _⟩
        ((fundamentalDomainMeasureL2Equiv L hΩ).symm u)‖
      ≤ ‖fourierMultiplierFD L hΩ (fun κ ↦ m (k + (κ : E)))
            ⟨hm_bd.choose, fun _ ↦ hm_bd.choose_spec _⟩‖ *
          ‖(fundamentalDomainMeasureL2Equiv L hΩ).symm u‖ := hle
    _ ≤ C * ‖u‖ := by
        simpa [LinearIsometryEquiv.norm_map] using
          mul_le_mul_of_nonneg_right hnorm (norm_nonneg u)

/-- Strong measurability of the shifted periodic multiplier field
`k ↦ shiftedPeriodicMultiplier`. -/
lemma isStronglyMeasurableOpField_shiftedPeriodicMultiplier
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {Ω ΩDual : Set E}
    (hΩ : IsAddFundamentalDomain L Ω volume) (m : E → ℂ) (hm_meas : Measurable m)
    {C : ℝ} (hC0 : 0 ≤ C) (hm_bd : ∀ ξ, ‖m ξ‖ ≤ C) :
    IsStronglyMeasurableOpField (fundamentalDomainMeasure ΩDual)
      (shiftedPeriodicMultiplier L hΩ m ⟨C, hm_bd⟩) := by
  have hmeas_u : ∀ u : Lp ℂ 2 (volume.restrict Ω),
      AEStronglyMeasurable (fun k ↦ shiftedPeriodicMultiplier L hΩ m ⟨C, hm_bd⟩ k u)
        (fundamentalDomainMeasure ΩDual) := by
    classical
    intro u
    let v : Lp ℂ 2 (fundamentalDomainMeasure Ω) := (fundamentalDomainMeasureL2Equiv L hΩ).symm u
    let b := latticeFourierBasis L hΩ
    have : Countable (ZLattice.dual L) :=
      (Module.Free.chooseBasis ℤ (ZLattice.dual L)).repr.toEquiv.countable_iff.mpr inferInstance
    obtain ⟨g, hg⟩ := exists_surjective_nat (ZLattice.dual L)
    let S : ℕ → Finset (ZLattice.dual L) := fun n ↦ (Finset.range n).image g
    have hS_tendsto : Tendsto S atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro s₀
      let N : ℕ := (s₀.image fun κ ↦ (hg κ).choose).sup id + 1
      refine ⟨N, fun n hn κ hκ ↦ Finset.mem_image.mpr ?_⟩
      refine ⟨(hg κ).choose, Finset.mem_range.mpr ?_, (hg κ).choose_spec⟩
      have hle : (hg κ).choose ≤ (s₀.image fun κ ↦ (hg κ).choose).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hκ)
      omega
    have hrepr : Tendsto (fun n ↦ ∑ κ ∈ S n, (b.repr v κ) • b κ) atTop (𝓝 v) :=
      (b.hasSum_repr v).comp hS_tendsto
    have hlim (k : E) : Tendsto (fun n ↦
        (fundamentalDomainMeasureL2Equiv L hΩ)
          (∑ κ ∈ S n, (m (k + (κ : E)) * b.repr v κ) • b κ))
        atTop (𝓝 (shiftedPeriodicMultiplier L hΩ m ⟨C, hm_bd⟩ k u)) := by
      have hmul_cont := (fourierMultiplierFD L hΩ (fun κ ↦ m (k + (κ : E)))
        ⟨C, fun _ ↦ hm_bd _⟩).continuous
      have hcont := (fundamentalDomainMeasureL2Equiv L hΩ).continuous.comp hmul_cont
      have hterm (n : ℕ) : (fundamentalDomainMeasureL2Equiv L hΩ)
          (∑ κ ∈ S n, (m (k + (κ : E)) * b.repr v κ) • b κ) =
          (fundamentalDomainMeasureL2Equiv L hΩ)
            (fourierMultiplierFD L hΩ (fun κ ↦ m (k + (κ : E))) ⟨C, fun _ ↦ hm_bd _⟩
              (∑ κ ∈ S n, (b.repr v κ) • b κ)) := by
        congr 1
        simp only [map_sum, map_smul]
        refine Finset.sum_congr rfl fun κ _ ↦ ?_
        have hbκ : fourierMultiplierFD L hΩ (fun κ' ↦ m (k + (κ' : E))) ⟨C, fun _ ↦ hm_bd _⟩
            (b κ) = m (k + (κ : E)) • b κ := by
          apply b.repr.injective
          ext κ'
          rw [map_smul, latticeFourierBasis_repr_apply L hΩ,
            fourierCoeffFD_fourierMultiplierFD L hΩ, ← latticeFourierBasis_repr_apply L hΩ,
            b.repr_self, lp.coeFn_smul, Pi.smul_apply, lp.single_apply, smul_eq_mul]
          by_cases h : κ' = κ
          · subst h; simp
          · simp [h]
        rw [hbκ, smul_smul, mul_comm]
      simp_rw [hterm]
      exact hcont.continuousAt.tendsto.comp hrepr
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ ?_) (.of_forall hlim)
    have hfin : StronglyMeasurable (∑ κ ∈ S n, fun k : E ↦
        (m (k + (κ : E)) * b.repr v κ) • ((fundamentalDomainMeasureL2Equiv L hΩ) (b κ))) := by
      refine Finset.stronglyMeasurable_sum _ fun κ _ ↦ ?_
      have hmκ : StronglyMeasurable fun k : E ↦ m (k + (κ : E)) * b.repr v κ :=
        ((hm_meas.comp (measurable_id.add measurable_const)).mul_const _).stronglyMeasurable
      exact hmκ.smul_const _
    have heq : (fun k : E ↦ (fundamentalDomainMeasureL2Equiv L hΩ)
        (∑ κ ∈ S n, (m (k + (κ : E)) * b.repr v κ) • b κ)) =
        ∑ κ ∈ S n, fun k : E ↦ (m (k + (κ : E)) * b.repr v κ) •
          ((fundamentalDomainMeasureL2Equiv L hΩ) (b κ)) := by
      ext k
      simp [map_sum, map_smul]
    rw [heq]
    exact hfin.aestronglyMeasurable
  refine ⟨hmeas_u, C, .of_forall fun k ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun u ↦ ?_
  rw [shiftedPeriodicMultiplier]
  simp only [comp_apply, LinearIsometryEquiv.coe_coe'', LinearIsometryEquiv.norm_map]
  have hle := (fourierMultiplierFD L hΩ (fun κ ↦ m (k + (κ : E)))
    ⟨C, fun _ ↦ hm_bd _⟩).le_opNorm ((fundamentalDomainMeasureL2Equiv L hΩ).symm u)
  have hnorm : ‖fourierMultiplierFD L hΩ (fun κ ↦ m (k + (κ : E)))
      ⟨C, fun _ ↦ hm_bd _⟩‖ ≤ C :=
    norm_fourierMultiplierFD_le L hΩ _ _ hC0 fun _ ↦ hm_bd _
  calc
    ‖fourierMultiplierFD L hΩ (fun κ ↦ m (k + (κ : E))) ⟨C, fun _ ↦ hm_bd _⟩
        ((fundamentalDomainMeasureL2Equiv L hΩ).symm u)‖
      ≤ ‖fourierMultiplierFD L hΩ (fun κ ↦ m (k + (κ : E))) ⟨C, fun _ ↦ hm_bd _⟩‖ *
          ‖(fundamentalDomainMeasureL2Equiv L hΩ).symm u‖ := hle
    _ ≤ C * ‖u‖ := by
        simpa [LinearIsometryEquiv.norm_map] using
          mul_le_mul_of_nonneg_right hnorm (norm_nonneg u)

/-- **Periodic Gelfand–Bloch decomposition of constant-coefficient Fourier multipliers**:
for every bounded measurable symbol `m : E → ℂ`, `gelfandBlochEquiv` conjugates
`fourierMultiplierCLM ℂ m` on `L²(E; ℂ)` to the direct integral over `k ∈ ΩDual` of the shifted
periodic Fourier multipliers `shiftedPeriodicMultiplier L hΩ m`. -/
theorem gelfandBlochEquiv_fourierMultiplierCLM (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (m : E → ℂ) (hm_meas : Measurable m) {C : ℝ} (hC0 : 0 ≤ C) (hm_bd : ∀ ξ, ‖m ξ‖ ≤ C) :
    (gelfandBlochEquiv (H := ℂ) L hΩ hΩDual).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        fourierMultiplierCLM ℂ ((memLp_top_of_bound hm_meas.aestronglyMeasurable C
          (.of_forall hm_bd)).toLp m) =
      strongDecomposableOp (fundamentalDomainMeasure ΩDual)
          (shiftedPeriodicMultiplier L hΩ m ⟨C, hm_bd⟩)
          (isStronglyMeasurableOpField_shiftedPeriodicMultiplier L hΩ m hm_meas hC0 hm_bd) ∘L
        (gelfandBlochEquiv (H := ℂ) L hΩ hΩDual).toContinuousLinearEquiv.toContinuousLinearMap := by
  have : Countable (ZLattice.dual L) :=
    (Module.Free.chooseBasis ℤ (ZLattice.dual L)).repr.toEquiv.countable_iff.mpr inferInstance
  have : MeasurableVAdd (ZLattice.dual L) E :=
    (inferInstance : MeasurableVAdd (ZLattice.dual L).toAddSubgroup E)
  have : VAddInvariantMeasure (ZLattice.dual L) E volume :=
    (inferInstance : VAddInvariantMeasure (ZLattice.dual L).toAddSubgroup E volume)
  have : IsProbabilityMeasure (fundamentalDomainMeasure ΩDual) :=
    isProbabilityMeasure_fundamentalDomainMeasure hΩDual
  let mLp : Lp ℂ ∞ (volume : Measure E) :=
    (memLp_top_of_bound hm_meas.aestronglyMeasurable C (.of_forall hm_bd)).toLp m
  let hA := isStronglyMeasurableOpField_shiftedPeriodicMultiplier (ΩDual := ΩDual)
    L hΩ m hm_meas hC0 hm_bd
  let D := strongDecomposableOp (fundamentalDomainMeasure ΩDual)
    (shiftedPeriodicMultiplier L hΩ m ⟨C, hm_bd⟩) hA
  let LHS : Lp ℂ 2 (volume : Measure E) →L[ℂ]
      Lp (Lp ℂ 2 (volume.restrict Ω)) 2 (fundamentalDomainMeasure ΩDual) :=
    (gelfandBlochEquiv L hΩ hΩDual).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      fourierMultiplierCLM ℂ mLp
  let RHS : Lp ℂ 2 (volume : Measure E) →L[ℂ]
      Lp (Lp ℂ 2 (volume.restrict Ω)) 2 (fundamentalDomainMeasure ΩDual) :=
    D ∘L (gelfandBlochEquiv L hΩ hΩDual).toContinuousLinearEquiv.toContinuousLinearMap
  have hschwartz (ψ φ : 𝓢(E, ℂ)) :
      ⟪gelfandBlochEquiv L hΩ hΩDual ((ψ.memLp 2 (volume : Measure E)).toLp ψ),
          LHS ((φ.memLp 2 (volume : Measure E)).toLp φ)⟫_ℂ =
        ⟪gelfandBlochEquiv L hΩ hΩDual ((ψ.memLp 2 (volume : Measure E)).toLp ψ),
          RHS ((φ.memLp 2 (volume : Measure E)).toLp φ)⟫_ℂ := by
    have hcov_pos : 0 < ZLattice.covolume L volume := ZLattice.covolume_pos L volume
    have hLHS : ⟪gelfandBlochEquiv L hΩ hΩDual ((ψ.memLp 2 (volume : Measure E)).toLp ψ),
          LHS ((φ.memLp 2 (volume : Measure E)).toLp φ)⟫_ℂ =
        ∫ ξ : E, m ξ * ⟪(𝓕 ψ) ξ, (𝓕 φ) ξ⟫_ℂ := by
      change ⟪gelfandBlochEquiv L hΩ hΩDual ((ψ.memLp 2 (volume : Measure E)).toLp ψ),
        gelfandBlochEquiv L hΩ hΩDual
          (fourierMultiplierCLM ℂ mLp ((φ.memLp 2 (volume : Measure E)).toLp φ))⟫_ℂ = _
      rw [inner_gelfandBlochEquiv, inner_fourierMultiplierCLM_apply]
      have hFψ : ⇑(𝓕 ((ψ.memLp 2 (volume : Measure E)).toLp (ψ : E → ℂ)) :
          Lp ℂ 2 (volume : Measure E)) =ᵐ[volume] 𝓕 (ψ : E → ℂ) :=
        MeasureTheory.Integrable.coeFn_fourier_toLp (SchwartzMap.integrable ψ) (ψ.memLp 2)
      have hFφ : ⇑(𝓕 ((φ.memLp 2 (volume : Measure E)).toLp (φ : E → ℂ)) :
          Lp ℂ 2 (volume : Measure E)) =ᵐ[volume] 𝓕 (φ : E → ℂ) :=
        MeasureTheory.Integrable.coeFn_fourier_toLp (SchwartzMap.integrable φ) (φ.memLp 2)
      refine integral_congr_ae ?_
      filter_upwards [(memLp_top_of_bound hm_meas.aestronglyMeasurable C
        (.of_forall hm_bd)).coeFn_toLp, hFψ, hFφ] with ξ hmξ h1 h2
      rw [hmξ, h1, h2]
      rfl
    have hRHS : ⟪gelfandBlochEquiv L hΩ hΩDual ((ψ.memLp 2 (volume : Measure E)).toLp ψ),
          RHS ((φ.memLp 2 (volume : Measure E)).toLp φ)⟫_ℂ =
        ∫ ξ : E, m ξ * ⟪(𝓕 ψ) ξ, (𝓕 φ) ξ⟫_ℂ := by
      change ⟪gelfandBlochEquiv L hΩ hΩDual ((ψ.memLp 2 (volume : Measure E)).toLp ψ),
        D (gelfandBlochEquiv L hΩ hΩDual ((φ.memLp 2 (volume : Measure E)).toLp φ))⟫_ℂ = _
      rw [L2.inner_def]
      have hfiber (k : E)
          (hkψ : ⇑(gelfandBlochEquiv L hΩ hΩDual ((ψ.memLp 2 (volume : Measure E)).toLp ψ) k)
            =ᵐ[volume.restrict Ω] gelfandBlochTransform L (ψ : E → ℂ) k)
          (hkφ : ⇑(gelfandBlochEquiv L hΩ hΩDual ((φ.memLp 2 (volume : Measure E)).toLp φ) k)
            =ᵐ[volume.restrict Ω] gelfandBlochTransform L (φ : E → ℂ) k) :
          ⟪gelfandBlochEquiv L hΩ hΩDual ((ψ.memLp 2 (volume : Measure E)).toLp ψ) k,
              shiftedPeriodicMultiplier L hΩ m ⟨C, hm_bd⟩ k
                (gelfandBlochEquiv L hΩ hΩDual ((φ.memLp 2 (volume : Measure E)).toLp φ) k)⟫_ℂ =
            (ZLattice.covolume L volume : ℂ)⁻¹ *
              ∑' κ : ZLattice.dual L,
                m (k + (κ : E)) * ⟪(𝓕 ψ) (k + (κ : E)), (𝓕 φ) (k + (κ : E))⟫_ℂ := by
        let EΩ := fundamentalDomainMeasureL2Equiv (F := ℂ) L hΩ
        let uψ : Lp ℂ 2 (fundamentalDomainMeasure Ω) :=
          EΩ.symm (gelfandBlochEquiv L hΩ hΩDual ((ψ.memLp 2 (volume : Measure E)).toLp ψ) k)
        let uφ : Lp ℂ 2 (fundamentalDomainMeasure Ω) :=
          EΩ.symm (gelfandBlochEquiv L hΩ hΩDual ((φ.memLp 2 (volume : Measure E)).toLp φ) k)
        have hstep1 : ⟪gelfandBlochEquiv L hΩ hΩDual ((ψ.memLp 2 (volume : Measure E)).toLp ψ) k,
              shiftedPeriodicMultiplier L hΩ m ⟨C, hm_bd⟩ k
                (gelfandBlochEquiv L hΩ hΩDual ((φ.memLp 2 (volume : Measure E)).toLp φ) k)⟫_ℂ =
            ⟪uψ, fourierMultiplierFD L hΩ (fun κ ↦ m (k + (κ : E)))
              ⟨C, fun _ ↦ hm_bd _⟩ uφ⟫_ℂ := by
          change ⟪gelfandBlochEquiv L hΩ hΩDual ((ψ.memLp 2 (volume : Measure E)).toLp ψ) k,
            EΩ (fourierMultiplierFD L hΩ (fun κ ↦ m (k + (κ : E))) ⟨C, fun _ ↦ hm_bd _⟩ uφ)⟫_ℂ =
            _
          have := EΩ.symm.inner_map_map
            (gelfandBlochEquiv L hΩ hΩDual ((ψ.memLp 2 (volume : Measure E)).toLp ψ) k)
            (EΩ (fourierMultiplierFD L hΩ (fun κ ↦ m (k + (κ : E))) ⟨C, fun _ ↦ hm_bd _⟩ uφ))
          simpa [uψ] using this.symm
        let b := latticeFourierBasis L hΩ
        have hparseval : ⟪uψ, fourierMultiplierFD L hΩ (fun κ ↦ m (k + (κ : E)))
              ⟨C, fun _ ↦ hm_bd _⟩ uφ⟫_ℂ =
            ∑' κ : ZLattice.dual L,
              (m (k + (κ : E)) * fourierCoeffFD L Ω uφ κ) *
                starRingEnd ℂ (fourierCoeffFD L Ω uψ κ) := by
          have hb := (b.repr.inner_map_map uψ (fourierMultiplierFD L hΩ
            (fun κ ↦ m (k + (κ : E))) ⟨C, fun _ ↦ hm_bd _⟩ uφ)).symm
          rw [hb, lp.inner_eq_tsum]
          refine tsum_congr fun κ ↦ ?_
          rw [latticeFourierBasis_repr_apply L hΩ, latticeFourierBasis_repr_apply L hΩ,
            fourierCoeffFD_fourierMultiplierFD L hΩ, RCLike.inner_apply]
        have hcψ (κ : ZLattice.dual L) : fourierCoeffFD L Ω (uψ : E → ℂ) κ =
            (Real.sqrt (ZLattice.covolume L volume) : ℂ) *
              ((ZLattice.covolume L volume : ℂ)⁻¹ * (𝓕 ψ) (k + (κ : E))) := by
          have hae : (uψ : E → ℂ) =ᵐ[volume.restrict Ω]
              (Real.sqrt (ZLattice.covolume L volume) : ℂ) •
                gelfandBlochTransform L (ψ : E → ℂ) k := by
            filter_upwards [fundamentalDomainMeasureL2Equiv_symm_coeFn (F := ℂ) L hΩ _, hkψ]
              with x h1 h2
            change (uψ : E → ℂ) x = (Real.sqrt (ZLattice.covolume L volume) : ℂ) •
              gelfandBlochTransform L (ψ : E → ℂ) k x
            rw [h1, h2]
          have hae_fd : (uψ : E → ℂ) =ᵐ[fundamentalDomainMeasure Ω]
              (Real.sqrt (ZLattice.covolume L volume) : ℂ) •
                gelfandBlochTransform L (ψ : E → ℂ) k :=
            (ae_fundamentalDomainMeasure_iff hΩ).mpr hae
          rw [fourierCoeffFD_congr_ae hae_fd, fourierCoeffFD_smul,
            fourierCoeffFD_gelfandBlochTransform_schwartz L hΩ ψ k κ]
          rfl
        have hcφ (κ : ZLattice.dual L) : fourierCoeffFD L Ω (uφ : E → ℂ) κ =
            (Real.sqrt (ZLattice.covolume L volume) : ℂ) *
              ((ZLattice.covolume L volume : ℂ)⁻¹ * (𝓕 φ) (k + (κ : E))) := by
          have hae : (uφ : E → ℂ) =ᵐ[volume.restrict Ω]
              (Real.sqrt (ZLattice.covolume L volume) : ℂ) •
                gelfandBlochTransform L (φ : E → ℂ) k := by
            filter_upwards [fundamentalDomainMeasureL2Equiv_symm_coeFn (F := ℂ) L hΩ _, hkφ]
              with x h1 h2
            change (uφ : E → ℂ) x = (Real.sqrt (ZLattice.covolume L volume) : ℂ) •
              gelfandBlochTransform L (φ : E → ℂ) k x
            rw [h1, h2]
          have hae_fd : (uφ : E → ℂ) =ᵐ[fundamentalDomainMeasure Ω]
              (Real.sqrt (ZLattice.covolume L volume) : ℂ) •
                gelfandBlochTransform L (φ : E → ℂ) k :=
            (ae_fundamentalDomainMeasure_iff hΩ).mpr hae
          rw [fourierCoeffFD_congr_ae hae_fd, fourierCoeffFD_smul,
            fourierCoeffFD_gelfandBlochTransform_schwartz L hΩ φ k κ]
          rfl
        rw [hstep1, hparseval, ← tsum_mul_left]
        refine tsum_congr fun κ ↦ ?_
        rw [hcφ κ, hcψ κ]
        have hsqrt_sq : (Real.sqrt (ZLattice.covolume L volume) : ℂ) *
            (Real.sqrt (ZLattice.covolume L volume) : ℂ) =
            (ZLattice.covolume L volume : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt hcov_pos.le]
        have hne : (ZLattice.covolume L volume : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcov_pos.ne'
        rw [map_mul, map_mul, Complex.conj_inv, Complex.conj_ofReal, Complex.conj_ofReal,
          RCLike.inner_apply]
        calc
          (m (k + (κ : E)) * ((Real.sqrt (ZLattice.covolume L volume) : ℂ) *
              ((ZLattice.covolume L volume : ℂ)⁻¹ * (𝓕 φ) (k + (κ : E))))) *
              ((Real.sqrt (ZLattice.covolume L volume) : ℂ) *
                ((ZLattice.covolume L volume : ℂ)⁻¹ * starRingEnd ℂ ((𝓕 ψ) (k + (κ : E)))))
            = (ZLattice.covolume L volume : ℂ) * (ZLattice.covolume L volume : ℂ)⁻¹ *
                (ZLattice.covolume L volume : ℂ)⁻¹ *
                (m (k + (κ : E)) * ((𝓕 φ) (k + (κ : E)) *
                  starRingEnd ℂ ((𝓕 ψ) (k + (κ : E))))) := by
              rw [← hsqrt_sq]; ring
          _ = (ZLattice.covolume L volume : ℂ)⁻¹ *
                (m (k + (κ : E)) * ((𝓕 φ) (k + (κ : E)) *
                  starRingEnd ℂ ((𝓕 ψ) (k + (κ : E))))) := by
              rw [mul_inv_cancel₀ hne, one_mul]
      have hae_int : (fun k ↦ ⟪gelfandBlochEquiv L hΩ hΩDual
                ((ψ.memLp 2 (volume : Measure E)).toLp ψ) k,
              (D (gelfandBlochEquiv L hΩ hΩDual
                ((φ.memLp 2 (volume : Measure E)).toLp φ))) k⟫_ℂ)
            =ᵐ[fundamentalDomainMeasure ΩDual]
          fun k ↦ (ZLattice.covolume L volume : ℂ)⁻¹ *
            ∑' κ : ZLattice.dual L,
              m (k + (κ : E)) * ⟪(𝓕 ψ) (k + (κ : E)), (𝓕 φ) (k + (κ : E))⟫_ℂ := by
        filter_upwards [strongDecomposableOp_apply_ae _ hA
            (gelfandBlochEquiv L hΩ hΩDual ((φ.memLp 2 (volume : Measure E)).toLp φ)),
          gelfandBlochEquiv_coeFn_schwartz L hΩ hΩDual ψ,
          gelfandBlochEquiv_coeFn_schwartz L hΩ hΩDual φ] with k hD hkψ hkφ
        rw [hD]
        exact hfiber k hkψ hkφ
      rw [integral_congr_ae hae_int, fundamentalDomainMeasure_def, integral_smul_measure,
        volume_fundamentalDomain_eq_ofReal_covolume hΩDual, ZLattice.covolume_dual,
        ENNReal.toReal_inv, ENNReal.toReal_ofReal (inv_nonneg.mpr hcov_pos.le), inv_inv,
        integral_const_mul, Complex.real_smul, ← mul_assoc,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hcov_pos.ne'), one_mul]
      have hint_full : Integrable
          (fun ξ : E ↦ m ξ * ⟪(𝓕 ψ) ξ, (𝓕 φ) ξ⟫_ℂ) (volume : Measure E) := by
        have hprod : Integrable (fun ξ : E ↦ ⟪(𝓕 ψ) ξ, (𝓕 φ) ξ⟫_ℂ)
            (volume : Measure E) := by
          refine (((𝓕 ψ).memLp 2 (volume : Measure E)).norm.integrable_mul
            ((𝓕 φ).memLp 2 (volume : Measure E)).norm).mono' ?_ (.of_forall fun ξ ↦ ?_)
          · exact ((𝓕 ψ).continuous.inner (𝓕 φ).continuous).aestronglyMeasurable
          · simpa only [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
              (norm_nonneg _))] using norm_inner_le_norm (𝕜 := ℂ) ((𝓕 ψ) ξ) ((𝓕 φ) ξ)
        refine (hprod.norm.const_mul C).mono' (hm_meas.aestronglyMeasurable.mul
          hprod.aestronglyMeasurable) (.of_forall fun ξ ↦ ?_)
        rw [norm_mul]
        exact mul_le_mul (hm_bd ξ) le_rfl (norm_nonneg _) hC0
      have hmeas_κ : ∀ κ : ZLattice.dual L,
          AEStronglyMeasurable (fun a : E ↦
            m (a + (κ : E)) * ⟪(𝓕 ψ) (a + (κ : E)), (𝓕 φ) (a + (κ : E))⟫_ℂ)
            (volume.restrict ΩDual) := fun κ ↦
        (hint_full.comp_add_right (κ : E)).aestronglyMeasurable.restrict
      have henorm : ∑' κ : ZLattice.dual L, ∫⁻ a in ΩDual,
          ‖m (a + (κ : E)) * ⟪(𝓕 ψ) (a + (κ : E)), (𝓕 φ) (a + (κ : E))⟫_ℂ‖ₑ ∂volume ≠ ∞ := by
        have htot : ∑' κ : ZLattice.dual L, ∫⁻ a in ΩDual,
            ‖m (a + (κ : E)) * ⟪(𝓕 ψ) (a + (κ : E)), (𝓕 φ) (a + (κ : E))⟫_ℂ‖ₑ ∂volume =
            ∫⁻ ξ, ‖m ξ * ⟪(𝓕 ψ) ξ, (𝓕 φ) ξ⟫_ℂ‖ₑ ∂(volume : Measure E) := by
          have hlin := hΩDual.lintegral_eq_tsum''
            (fun ξ ↦ ‖m ξ * ⟪(𝓕 ψ) ξ, (𝓕 φ) ξ⟫_ℂ‖ₑ)
          refine (tsum_congr fun κ ↦ lintegral_congr_ae (.of_forall fun a ↦ ?_)).trans hlin.symm
          simp [Submodule.vadd_def, vadd_eq_add, add_comm]
        rw [htot]
        exact hint_full.2.ne
      have hts := hΩDual.integral_eq_tsum''
        (fun ξ : E ↦ m ξ * ⟪(𝓕 ψ) ξ, (𝓕 φ) ξ⟫_ℂ) hint_full
      calc
        ∫ a in ΩDual, ∑' κ : ZLattice.dual L,
            m (a + (κ : E)) * ⟪(𝓕 ψ) (a + (κ : E)), (𝓕 φ) (a + (κ : E))⟫_ℂ ∂volume
          = ∑' κ : ZLattice.dual L, ∫ a in ΩDual,
              m (a + (κ : E)) * ⟪(𝓕 ψ) (a + (κ : E)), (𝓕 φ) (a + (κ : E))⟫_ℂ ∂volume :=
            integral_tsum hmeas_κ henorm
        _ = ∑' κ : ZLattice.dual L, ∫ a in ΩDual,
              m ((κ : E) +ᵥ a) * ⟪(𝓕 ψ) ((κ : E) +ᵥ a), (𝓕 φ) ((κ : E) +ᵥ a)⟫_ℂ ∂volume := by
            refine tsum_congr fun κ ↦ integral_congr_ae (.of_forall fun a ↦ ?_)
            simp [vadd_eq_add, add_comm]
        _ = ∫ ξ : E, m ξ * ⟪(𝓕 ψ) ξ, (𝓕 φ) ξ⟫_ℂ := hts.symm
    exact hLHS.trans hRHS.symm
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure E)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  ext1 f
  refine hd.induction_on f
    (isClosed_eq LHS.continuous RHS.continuous) fun φ ↦ ?_
  refine ext_inner_left ℂ fun F ↦ ?_
  have hhd : DenseRange fun ψ : 𝓢(E, ℂ) ↦
      gelfandBlochEquiv L hΩ hΩDual ((ψ.memLp 2 (volume : Measure E)).toLp ψ) :=
    (gelfandBlochEquiv L hΩ hΩDual).surjective.denseRange.comp hd
      (gelfandBlochEquiv L hΩ hΩDual).continuous
  refine hhd.induction_on F
    (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const))
    fun ψ ↦ ?_
  change ⟪gelfandBlochEquiv L hΩ hΩDual ((ψ.memLp 2 (volume : Measure E)).toLp ψ),
      LHS ((φ.memLp 2 (volume : Measure E)).toLp φ)⟫_ℂ =
    ⟪gelfandBlochEquiv L hΩ hΩDual ((ψ.memLp 2 (volume : Measure E)).toLp ψ),
      RHS ((φ.memLp 2 (volume : Measure E)).toLp φ)⟫_ℂ
  exact hschwartz ψ φ

/-- Pointwise evaluation of `gelfandBlochEquiv_fourierMultiplierCLM`. -/
theorem gelfandBlochEquiv_fourierMultiplierCLM_apply (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (m : E → ℂ) (hm_meas : Measurable m) {C : ℝ} (hC0 : 0 ≤ C) (hm_bd : ∀ ξ, ‖m ξ‖ ≤ C)
    (f : Lp ℂ 2 (volume : Measure E)) :
    gelfandBlochEquiv L hΩ hΩDual
        (fourierMultiplierCLM ℂ ((memLp_top_of_bound hm_meas.aestronglyMeasurable C
          (.of_forall hm_bd)).toLp m) f) =
      strongDecomposableOp (fundamentalDomainMeasure ΩDual)
        (shiftedPeriodicMultiplier L hΩ m ⟨C, hm_bd⟩)
        (isStronglyMeasurableOpField_shiftedPeriodicMultiplier L hΩ m hm_meas hC0 hm_bd)
        (gelfandBlochEquiv L hΩ hΩDual f) :=
  congrArg (fun T : Lp ℂ 2 volume →L[ℂ] _ ↦ T f)
    (gelfandBlochEquiv_fourierMultiplierCLM L hΩ hΩDual m hm_meas hC0 hm_bd)

/-- Fiberwise almost-everywhere action of `fourierMultiplierCLM` under `gelfandBlochEquiv`. -/
theorem gelfandBlochEquiv_fourierMultiplierCLM_apply_ae (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (m : E → ℂ) (hm_meas : Measurable m) {C : ℝ} (hC0 : 0 ≤ C) (hm_bd : ∀ ξ, ‖m ξ‖ ≤ C)
    (f : Lp ℂ 2 (volume : Measure E)) :
    ∀ᵐ k ∂(fundamentalDomainMeasure ΩDual),
      gelfandBlochEquiv L hΩ hΩDual
          (fourierMultiplierCLM ℂ ((memLp_top_of_bound hm_meas.aestronglyMeasurable C
            (.of_forall hm_bd)).toLp m) f) k =
        shiftedPeriodicMultiplier L hΩ m ⟨C, hm_bd⟩ k (gelfandBlochEquiv L hΩ hΩDual f k) := by
  have heq := gelfandBlochEquiv_fourierMultiplierCLM_apply L hΩ hΩDual m hm_meas hC0 hm_bd f
  filter_upwards [strongDecomposableOp_apply_ae _ _ (gelfandBlochEquiv L hΩ hΩDual f)] with k hk
  rw [heq, hk]

end FourierMultipliers

section CanonicalWitnesses

private lemma gelfandBloch_witness_conj4
    (Ω : Set (EuclideanSpace ℝ (Fin 1)))
    (hΩ : IsAddFundamentalDomain (PaperLib.ZLattice.stdLattice 1) Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual (PaperLib.ZLattice.stdLattice 1)) Ω volume)
    (V : EuclideanSpace ℝ (Fin 1) → ℂ)
    (hV_meas : AEStronglyMeasurable V (volume : Measure (EuclideanSpace ℝ (Fin 1))))
    (hV_bd : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))), ‖V x‖ ≤ 1)
    (hV_per : ∀ γ : PaperLib.ZLattice.stdLattice 1, (fun x ↦ V (x + (γ : _))) =ᵐ[volume] V)
    (fLp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :
    zakEquiv (PaperLib.ZLattice.stdLattice 1) hΩ hΩDual
        (mulBoundedLpCLM (volume : Measure _) V hV_meas zero_le_one hV_bd fLp) =
      strongDecomposableOp (fundamentalDomainMeasure Ω)
        (fun _ ↦ mulBoundedLpCLM (volume.restrict Ω) V hV_meas.restrict zero_le_one
          (ae_restrict_of_ae hV_bd))
        (isStronglyMeasurableOpField_const _ _)
        (zakEquiv (PaperLib.ZLattice.stdLattice 1) hΩ hΩDual fLp) :=
  zakEquiv_mulBoundedLpCLM_apply (E := EuclideanSpace ℝ (Fin 1)) (H := ℂ)
    (PaperLib.ZLattice.stdLattice 1) hΩ hΩDual V hV_meas zero_le_one hV_bd hV_per fLp

private lemma gelfandBloch_witness_conj2
    (Ω : Set (EuclideanSpace ℝ (Fin 1)))
    (hΩ : IsAddFundamentalDomain (PaperLib.ZLattice.stdLattice 1) Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual (PaperLib.ZLattice.stdLattice 1)) Ω volume)
    (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (hf0 : f 0 ≠ 0) :
    ‖gelfandBlochEquiv (PaperLib.ZLattice.stdLattice 1) hΩ hΩDual ((f.memLp 2).toLp f)‖ ≠ 0 := by
  rw [norm_gelfandBlochEquiv]
  intro h0
  have hzero := norm_eq_zero.mp h0
  have hae : (f : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[volume] 0 :=
    (f.memLp 2).coeFn_toLp.symm.trans (hzero ▸ Lp.coeFn_zero _ 2 _)
  have hcont : Continuous (f : EuclideanSpace ℝ (Fin 1) → ℂ) := f.continuous
  exact hf0 (congrFun ((hcont.ae_eq_iff_eq volume continuous_zero).mp hae) 0)

private lemma gelfandBloch_witness_conj5
    (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    let e₀ : PaperLib.ZLattice.stdLattice 1 :=
      ⟨EuclideanSpace.basisFun (Fin 1) ℝ 0, Submodule.subset_span ⟨0, rfl⟩⟩
    let k_anti : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • (e₀ : EuclideanSpace ℝ (Fin 1))
    zakTransform (PaperLib.ZLattice.stdLattice 1) (f : _ → ℂ) k_anti (0 + (e₀ : _)) =
      -(zakTransform (PaperLib.ZLattice.stdLattice 1) (f : _ → ℂ) k_anti 0) := by
  let e₀ : PaperLib.ZLattice.stdLattice 1 :=
    ⟨EuclideanSpace.basisFun (Fin 1) ℝ 0, Submodule.subset_span ⟨0, rfl⟩⟩
  let k_anti : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • (e₀ : EuclideanSpace ℝ (Fin 1))
  change zakTransform (PaperLib.ZLattice.stdLattice 1) (f : _ → ℂ) k_anti (0 + (e₀ : _)) =
    -(zakTransform (PaperLib.ZLattice.stdLattice 1) (f : _ → ℂ) k_anti 0)
  rw [zakTransform_add_lattice (PaperLib.ZLattice.stdLattice 1) (f : _ → ℂ) k_anti e₀ 0]
  have hinner : ⟪k_anti, (e₀ : EuclideanSpace ℝ (Fin 1))⟫_ℝ = 1 / 2 := by
    simp [k_anti, e₀, inner_smul_left]
  rw [hinner]
  have hchar : (Real.fourierChar (1 / 2 : ℝ) : ℂ) = -1 := by
    rw [Real.fourierChar_apply]
    have harg : (↑(2 * Real.pi * (1 / 2 : ℝ)) : ℂ) * Complex.I = Real.pi * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_pi_mul_I]
  rw [hchar, neg_one_smul]

/-- Canonical 1D unit lattice `ℤ · e₀` inside `EuclideanSpace ℝ (Fin 1)` and its standard unit
cube `[0, 1)` fundamental domain: non-vacuity and sharpness witness for Zak and Gelfand–Bloch
transforms, periodic potential decomposition, lattice translations, and boundary conditions. -/
theorem exists_gelfandBloch_nonvacuous_witness :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 1)))
      (hΩ : IsAddFundamentalDomain (PaperLib.ZLattice.stdLattice 1) Ω volume)
      (hΩDual : IsAddFundamentalDomain (ZLattice.dual (PaperLib.ZLattice.stdLattice 1)) Ω volume)
      (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ))
      (V : EuclideanSpace ℝ (Fin 1) → ℂ)
      (hV_meas : AEStronglyMeasurable V (volume : Measure (EuclideanSpace ℝ (Fin 1))))
      (hV_bd : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))), ‖V x‖ ≤ 1),
      (∀ γ : PaperLib.ZLattice.stdLattice 1, (fun x ↦ V (x + (γ : _))) =ᵐ[volume] V) ∧
      f ≠ 0 ∧
      ‖gelfandBlochEquiv (PaperLib.ZLattice.stdLattice 1) hΩ hΩDual ((f.memLp 2).toLp f)‖ ≠ 0 ∧
      (∀ γ : PaperLib.ZLattice.stdLattice 1, ∀ k x,
        gelfandBlochTransform (PaperLib.ZLattice.stdLattice 1) (f : _ → ℂ) k (x + (γ : _)) =
          gelfandBlochTransform (PaperLib.ZLattice.stdLattice 1) (f : _ → ℂ) k x) ∧
      (zakEquiv (PaperLib.ZLattice.stdLattice 1) hΩ hΩDual
        (mulBoundedLpCLM (volume : Measure _) V hV_meas zero_le_one hV_bd ((f.memLp 2).toLp f))
          = strongDecomposableOp (fundamentalDomainMeasure Ω)
              (fun _ ↦ mulBoundedLpCLM (volume.restrict Ω) V hV_meas.restrict zero_le_one
                (ae_restrict_of_ae hV_bd))
              (isStronglyMeasurableOpField_const _ _)
              (zakEquiv (PaperLib.ZLattice.stdLattice 1) hΩ hΩDual ((f.memLp 2).toLp f))) ∧
      (let e₀ : PaperLib.ZLattice.stdLattice 1 :=
          ⟨EuclideanSpace.basisFun (Fin 1) ℝ 0, by
            refine Submodule.subset_span ⟨0, rfl⟩⟩
        let k_anti : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • (e₀ : EuclideanSpace ℝ (Fin 1))
        zakTransform (PaperLib.ZLattice.stdLattice 1) (f : _ → ℂ) k_anti (0 + (e₀ : _)) =
          -(zakTransform (PaperLib.ZLattice.stdLattice 1) (f : _ → ℂ) k_anti 0)) := by
  let b1 := EuclideanSpace.basisFun (Fin 1) ℝ
  let Ω := ZSpan.fundamentalDomain b1.toBasis
  let hb := ZLattice.basisSpanOrthonormalBasis b1
  have hof : hb.ofZLatticeBasis ℝ (PaperLib.ZLattice.stdLattice 1) = b1.toBasis := by
    refine DFunLike.ext _ _ fun i ↦ ?_
    rw [hb.ofZLatticeBasis_apply ℝ (PaperLib.ZLattice.stdLattice 1)]
    exact ZLattice.coe_basisSpanOrthonormalBasis_apply b1 i
  have hΩ : IsAddFundamentalDomain (PaperLib.ZLattice.stdLattice 1) Ω volume := by
    have h : IsAddFundamentalDomain (PaperLib.ZLattice.stdLattice 1)
        (ZSpan.fundamentalDomain (hb.ofZLatticeBasis ℝ (PaperLib.ZLattice.stdLattice 1)))
        volume :=
      ZLattice.isAddFundamentalDomain hb volume
    rwa [hof] at h
  have hΩDual :
      IsAddFundamentalDomain (ZLattice.dual (PaperLib.ZLattice.stdLattice 1)) Ω volume := by
    rw [PaperLib.ZLattice.dual_stdLattice 1]
    exact hΩ
  let f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) := SchwartzMap.gaussian (b := 1) (by norm_num)
  have hf0 : f 0 ≠ 0 := by simp [f, SchwartzMap.gaussian_apply]
  let V : EuclideanSpace ℝ (Fin 1) → ℂ := fun x ↦ Complex.cos (2 * Real.pi * x 0)
  have hV_cont : Continuous V := by fun_prop
  have hV_bd : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))), ‖V x‖ ≤ 1 := by
    refine .of_forall fun x ↦ ?_
    rw [show V x = ((Real.cos (2 * Real.pi * x 0) : ℝ) : ℂ) by
      simp only [V, Complex.ofReal_cos, Complex.ofReal_mul, Complex.ofReal_ofNat]]
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have hV_per : ∀ γ : PaperLib.ZLattice.stdLattice 1, (fun x ↦ V (x + (γ : _))) =ᵐ[volume] V := by
    intro γ
    refine .of_forall fun x ↦ ?_
    have hmem : (γ : EuclideanSpace ℝ (Fin 1)) ∈ Submodule.span ℤ {b1 0} := by
      have hsp : (γ : EuclideanSpace ℝ (Fin 1)) ∈ Submodule.span ℤ (Set.range b1) := γ.2
      have hr : Set.range b1 = {b1 0} := by
        ext y
        simp [Fin.exists_fin_one, eq_comm]
      rwa [hr] at hsp
    obtain ⟨n, hn⟩ := Submodule.mem_span_singleton.mp hmem
    have hγ0 : (γ : EuclideanSpace ℝ (Fin 1)) 0 = n := by
      simpa [b1] using congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hn.symm
    have hadd0 : (x + (γ : EuclideanSpace ℝ (Fin 1))) 0 = x 0 + n := by
      simp [hγ0]
    simp only [V, hadd0, Complex.ofReal_add, Complex.ofReal_intCast]
    have harg : (2 : ℂ) * Real.pi * ((x 0 : ℂ) + (n : ℂ)) =
        ((2 * Real.pi * x 0 : ℝ) : ℂ) + (n : ℤ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [harg, Complex.cos_add_int_mul_two_pi]
    push_cast
    rfl
  exact ⟨Ω, hΩ, hΩDual, f, V, hV_cont.aestronglyMeasurable, hV_bd,
    hV_per, fun h0 ↦ hf0 (by simp [h0]),
    gelfandBloch_witness_conj2 Ω hΩ hΩDual f hf0,
    fun γ k x ↦
      gelfandBlochTransform_add_lattice (PaperLib.ZLattice.stdLattice 1) (f : _ → ℂ) k γ x,
    gelfandBloch_witness_conj4 Ω hΩ hΩDual V hV_cont.aestronglyMeasurable hV_bd hV_per
      ((f.memLp 2).toLp f),
    gelfandBloch_witness_conj5 f⟩

/-- **Sharpness witness**: omitting `L`-periodicity of `V` breaks translation invariance and hence
forbids fiberwise Gelfand–Bloch decomposability. On `EuclideanSpace ℝ (Fin 1)` with `stdLattice 1`,
multiplication by the `2`-periodic character `V x = 𝐞(x₀ / 2)` does NOT commute with unit lattice
translation `τ_{e₀}`, and therefore is not of the form `decomposableGelfandBlochOp`. -/
theorem exists_nonperiodic_mul_not_decomposable :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 1)))
      (hΩ : IsAddFundamentalDomain (PaperLib.ZLattice.stdLattice 1) Ω volume)
      (hΩDual : IsAddFundamentalDomain (ZLattice.dual (PaperLib.ZLattice.stdLattice 1)) Ω volume)
      (V : EuclideanSpace ℝ (Fin 1) → ℂ)
      (hV_meas : AEStronglyMeasurable V (volume : Measure (EuclideanSpace ℝ (Fin 1))))
      (hV_bd : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))), ‖V x‖ ≤ 1),
      ∀ (A : EuclideanSpace ℝ (Fin 1) →
          (Lp ℂ 2 (volume.restrict Ω) →L[ℂ] Lp ℂ 2 (volume.restrict Ω)))
        (hA : IsStronglyMeasurableOpField (fundamentalDomainMeasure Ω) A),
        mulBoundedLpCLM (volume : Measure _) V hV_meas zero_le_one hV_bd ≠
          decomposableGelfandBlochOp (PaperLib.ZLattice.stdLattice 1) hΩ hΩDual A hA := by
  let b1 := EuclideanSpace.basisFun (Fin 1) ℝ
  let Ω := ZSpan.fundamentalDomain b1.toBasis
  let hb := ZLattice.basisSpanOrthonormalBasis b1
  have hof : hb.ofZLatticeBasis ℝ (PaperLib.ZLattice.stdLattice 1) = b1.toBasis := by
    refine DFunLike.ext _ _ fun i ↦ ?_
    rw [hb.ofZLatticeBasis_apply ℝ (PaperLib.ZLattice.stdLattice 1)]
    exact ZLattice.coe_basisSpanOrthonormalBasis_apply b1 i
  have hΩ : IsAddFundamentalDomain (PaperLib.ZLattice.stdLattice 1) Ω volume := by
    have h : IsAddFundamentalDomain (PaperLib.ZLattice.stdLattice 1)
        (ZSpan.fundamentalDomain (hb.ofZLatticeBasis ℝ (PaperLib.ZLattice.stdLattice 1)))
        volume :=
      ZLattice.isAddFundamentalDomain hb volume
    rwa [hof] at h
  have hΩDual :
      IsAddFundamentalDomain (ZLattice.dual (PaperLib.ZLattice.stdLattice 1)) Ω volume := by
    rw [PaperLib.ZLattice.dual_stdLattice 1]
    exact hΩ
  let V : EuclideanSpace ℝ (Fin 1) → ℂ := fun x ↦ (Real.fourierChar ((x 0) / 2) : ℂ)
  have hV_cont : Continuous V := by fun_prop
  have hV_bd : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))), ‖V x‖ ≤ 1 :=
    .of_forall fun x ↦ by simp [V, Circle.norm_coe]
  refine ⟨Ω, hΩ, hΩDual, V, hV_cont.aestronglyMeasurable, hV_bd, fun A hA hEq ↦ ?_⟩
  let e₀ : PaperLib.ZLattice.stdLattice 1 := ⟨b1 0, Submodule.subset_span ⟨0, rfl⟩⟩
  let e₀E : EuclideanSpace ℝ (Fin 1) := (e₀ : EuclideanSpace ℝ (Fin 1))
  let M := mulBoundedLpCLM (H := ℂ) (volume : Measure _) V hV_cont.aestronglyMeasurable
    zero_le_one hV_bd
  have hcomm := commute_translateLp_decomposableGelfandBlochOp (PaperLib.ZLattice.stdLattice 1)
    hΩ hΩDual A hA e₀
  rw [← hEq] at hcomm
  let f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) := SchwartzMap.gaussian (b := 1) (by norm_num)
  let fLp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) := (f.memLp 2).toLp f
  have hf_eq := congrArg (fun T : Lp ℂ 2 (volume : Measure _) →L[ℂ] _ ↦ T fLp) hcomm.eq
  change (translateLpₗᵢ (H := ℂ) e₀E) (M fLp) =
    M ((translateLpₗᵢ (H := ℂ) e₀E) fLp) at hf_eq
  have hae1 : ⇑((translateLpₗᵢ (H := ℂ) e₀E) (M fLp)) =ᵐ[volume]
      fun x ↦ (Real.fourierChar ((x 0 + 1) / 2) : ℂ) * f (x + e₀E) := by
    have htr := (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      e₀E).quasiMeasurePreserving.ae_eq_comp
      (coeFn_mulBoundedLpCLM (H := ℂ) (volume : Measure _) V hV_cont.aestronglyMeasurable
        zero_le_one hV_bd fLp)
    filter_upwards [coeFn_translateLpₗᵢ e₀E (M fLp), htr,
      (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin 1)))
        e₀E).quasiMeasurePreserving.ae_eq_comp
        (f.memLp 2).coeFn_toLp] with x h1 h2 h3
    dsimp only [Function.comp_apply] at h2 h3
    rw [h1, h2, h3]
    have hx0 : (x + e₀E) 0 = x 0 + 1 := by simp [e₀E, e₀, b1]
    simp [V, hx0]
  have hae2 : ⇑(M ((translateLpₗᵢ (H := ℂ) e₀E) fLp)) =ᵐ[volume]
      fun x ↦ (Real.fourierChar (x 0 / 2) : ℂ) * f (x + e₀E) := by
    filter_upwards [coeFn_mulBoundedLpCLM (H := ℂ) (volume : Measure _) V
        hV_cont.aestronglyMeasurable zero_le_one hV_bd ((translateLpₗᵢ (H := ℂ) e₀E) fLp),
      coeFn_translateLpₗᵢ e₀E fLp,
      (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin 1)))
        e₀E).quasiMeasurePreserving.ae_eq_comp
        (f.memLp 2).coeFn_toLp] with x h1 h2 h3
    dsimp only [Function.comp_apply] at h3
    rw [h1, h2, h3]
    simp [V]
  have hae_eq : (fun x ↦ (Real.fourierChar ((x 0 + 1) / 2) : ℂ) * f (x + e₀E)) =ᵐ[volume]
      fun x ↦ (Real.fourierChar (x 0 / 2) : ℂ) * f (x + e₀E) :=
    hae1.symm.trans ((Lp.ext_iff.mp hf_eq).trans hae2)
  have hcont1 : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦
      (Real.fourierChar ((x 0 + 1) / 2) : ℂ) * f (x + e₀E) := by
    have : Continuous (f : EuclideanSpace ℝ (Fin 1) → ℂ) := f.continuous
    fun_prop
  have hcont2 : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦
      (Real.fourierChar (x 0 / 2) : ℂ) * f (x + e₀E) := by
    have : Continuous (f : EuclideanSpace ℝ (Fin 1) → ℂ) := f.continuous
    fun_prop
  have hval := congrFun ((hcont1.ae_eq_iff_eq volume hcont2).mp hae_eq) 0
  have hf_ne : f e₀E ≠ 0 := by
    simp [f, SchwartzMap.gaussian_apply]
  have hchar : (Real.fourierChar (1 / 2 : ℝ) : ℂ) = -1 := by
    rw [Real.fourierChar_apply]
    have harg : (↑(2 * Real.pi * (1 / 2 : ℝ)) : ℂ) * Complex.I = Real.pi * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_pi_mul_I]
  have h00 : (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := rfl
  simp only [h00, zero_add, zero_div] at hval
  have hmul : (Real.fourierChar (1 / 2 : ℝ) : ℂ) = (Real.fourierChar (0 : ℝ) : ℂ) :=
    mul_right_cancel₀ hf_ne hval
  rw [hchar] at hmul
  simp at hmul
  norm_num at hmul

end CanonicalWitnesses

end Lp

end MeasureTheory
