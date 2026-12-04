module

public import PaperLib.Analysis.Fourier.QuantumHarmonic.InverseTransform

import PaperLib.Analysis.GammaRadonifying.SchattenSquareFunction
import PaperLib.Analysis.OperatorIdeal.SchattenHolder
import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.MeasureTheory.Function.AEEqOfIntegralContinuous

/-!
# Twisted Convolution, Quantum Fourier Product Formula, and Plancherel Compatibility

Twisted convolution on the Pontryagin dual $\widehat{G}$ with respect to the dualized Heisenberg
$2$-cocycle $\widetilde{m}(\xi, \eta) = m(\Phi_\sigma^{-1}(\xi), \Phi_\sigma^{-1}(\eta))$ for a
strongly continuous, topologically irreducible, square-integrable unitary projective
representation $U$ of a locally compact abelian group $G$ with Heisenberg multiplier $m$.

## Main declarations

* `QuantumHarmonic.IsContUnitaryProjectiveRep.IsHeisenbergMultiplier.dualCocycle`,
  `QuantumHarmonic.IsContUnitaryProjectiveRep.IsHeisenbergMultiplier.`
  `continuous_uncurry_dualCocycle`,
  `QuantumHarmonic.IsContUnitaryProjectiveRep.IsHeisenbergMultiplier.dualOp_mul_eq`,
  `QuantumHarmonic.IsContUnitaryProjectiveRep.IsHeisenbergMultiplier.star_dualOp_eq_inv`:
  the transferred circle-valued cocycle on $\widehat{G}$ and projective multiplication and adjoint
  laws for `hm.dualOp`.
* `QuantumHarmonic.twistedConvolution`, `QuantumHarmonic.norm_twistedConvolution_le`,
  `QuantumHarmonic.integrable_twistedConvolution`,
  `QuantumHarmonic.integral_norm_twistedConvolution_le`,
  `QuantumHarmonic.twistedConvolution_congr_ae`:
  twisted convolution $f *_{\widetilde{m}} g$ on $\widehat{G}$, Young's $L^1$ bound, and
  almost-everywhere congruence.
* `QuantumHarmonic.integrable_twistedConvolution_dual`,
  `QuantumHarmonic.invQuantumFourier_twistedConvolution`:
  intertwining $\mathcal{F}_U^{-1}(f *_{\widetilde{m}} g) = \mathcal{F}_U^{-1}(f) \circ
  \mathcal{F}_U^{-1}(g)$ for $f, g \in L^1(\widehat{G}, \nu_U)$.
* `QuantumHarmonic.quantumFourierOfCLM_comp_of_mem_traceClass`,
  `QuantumHarmonic.quantumFourierOfTraceClass_comp`:
  **Quantum Fourier Product Formula** (Fulsche and Galke, Cor. 6.24):
  $\mathcal{F}_U(S T) = \mathcal{F}_U(S) *_{\widetilde{m}} \mathcal{F}_U(T)$ for
  $S, T \in S_1(H)$.
* `QuantumHarmonic.isInvInvariant_of_isHaarMeasure_of_regular`,
  `QuantumHarmonic.inner_quantumFourierPlancherel_eq_operatorTrace`,
  `QuantumHarmonic.integrable_adjoint_symbol`, `QuantumHarmonic.adjoint_invQuantumFourier`,
  `QuantumHarmonic.ae_eq_quantumFourierPlancherel_of_invQuantumFourierL1_eq`:
  inversion invariance of regular abelian Haar measures, trace-inner-product identity, adjoint
  symbol formula, and compatibility between $L^1$ inverse Fourier symbols and Plancherel
  $L^2$-symbols on Hilbert--Schmidt operators.
-/

public section
noncomputable section

open Filter InnerProductSpace MeasureTheory Set Topology
open TauCeti (IsSchatten SchattenEnd SchattenSpace)
open scoped BigOperators BoundedContinuousFunction ENNReal InnerProductSpace NNReal Pointwise
  QuantumHarmonic

namespace QuantumHarmonic

/-! ### Dual Heisenberg Cocycle and Projective Identities on $\widehat{G}$ -/

section DualCocycle

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}

namespace IsContUnitaryProjectiveRep.IsHeisenbergMultiplier

/-- The circle-valued $2$-cocycle on $\widehat{G}$ obtained by transferring the Heisenberg
multiplier `m` along the inverse symplectic isomorphism `hm.symplecticEquiv.symm`. -/
def dualCocycle {hU : IsContUnitaryProjectiveRep U m} (hm : hU.IsHeisenbergMultiplier)
    (ξ η : PontryaginDual G) : Circle :=
  m (hm.symplecticEquiv.symm ξ) (hm.symplecticEquiv.symm η)

/-- Definitional unfolding of `dualCocycle`. -/
theorem dualCocycle_def {hU : IsContUnitaryProjectiveRep U m} (hm : hU.IsHeisenbergMultiplier) :
    hm.dualCocycle =
      fun ξ η ↦ m (hm.symplecticEquiv.symm ξ) (hm.symplecticEquiv.symm η) := by rfl

/-- Pointwise evaluation of `dualCocycle`. -/
@[simp, grind =]
theorem dualCocycle_apply {hU : IsContUnitaryProjectiveRep U m} (hm : hU.IsHeisenbergMultiplier)
    (ξ η : PontryaginDual G) :
    hm.dualCocycle ξ η = m (hm.symplecticEquiv.symm ξ) (hm.symplecticEquiv.symm η) := by rfl

/-- Joint continuity of `(ξ, η) ↦ hm.dualCocycle ξ η` on `PontryaginDual G × PontryaginDual G`. -/
theorem continuous_uncurry_dualCocycle {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) : Continuous (Function.uncurry hm.dualCocycle) :=
  hU.continuous_uncurry_multiplier.comp
    (hm.symplecticEquiv.symm.continuous.prodMap hm.symplecticEquiv.symm.continuous)

/-- Left identity normalization of `dualCocycle`: `hm.dualCocycle 1 ξ = 1`. -/
theorem dualCocycle_one_left {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (ξ : PontryaginDual G) : hm.dualCocycle 1 ξ = 1 := by
  rw [hm.dualCocycle_apply, map_one]
  exact hU.m_one_left _

/-- Right identity normalization of `dualCocycle`: `hm.dualCocycle ξ 1 = 1`. -/
theorem dualCocycle_one_right {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (ξ : PontryaginDual G) : hm.dualCocycle ξ 1 = 1 := by
  rw [hm.dualCocycle_apply, map_one]
  exact hU.m_one_right _

/-- Inverse-pair symmetry of `dualCocycle`: `hm.dualCocycle ξ ξ⁻¹ = hm.dualCocycle ξ⁻¹ ξ`. -/
theorem dualCocycle_inv_symm {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (ξ : PontryaginDual G) :
    hm.dualCocycle ξ ξ⁻¹ = hm.dualCocycle ξ⁻¹ ξ := by
  simp only [dualCocycle_apply, map_inv]
  exact hU.m_inv_symm _

/-- Multiplicative $2$-cocycle identity for `dualCocycle` on `PontryaginDual G`. -/
theorem dualCocycle_cocycle {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (ξ η ζ : PontryaginDual G) :
    hm.dualCocycle ξ η * hm.dualCocycle (ξ * η) ζ =
      hm.dualCocycle ξ (η * ζ) * hm.dualCocycle η ζ := by
  simp only [dualCocycle_apply, map_mul]
  exact hU.cocycle _ _ _

/-- Projective multiplication identity on `PontryaginDual G`:
`hm.dualOp ξ * hm.dualOp η = (hm.dualCocycle ξ η : ℂ) • hm.dualOp (ξ * η)`. -/
theorem dualOp_mul_eq {hU : IsContUnitaryProjectiveRep U m} (hm : hU.IsHeisenbergMultiplier)
    (ξ η : PontryaginDual G) :
    hm.dualOp ξ * hm.dualOp η = (hm.dualCocycle ξ η : ℂ) • hm.dualOp (ξ * η) := by
  rw [hm.dualOp_def, hm.dualOp_def, hm.dualOp_def, map_mul, hm.dualCocycle_apply, hU.map_mul_eq]

/-- Pointwise projective multiplication identity on `PontryaginDual G`. -/
theorem dualOp_mul_apply {hU : IsContUnitaryProjectiveRep U m} (hm : hU.IsHeisenbergMultiplier)
    (ξ η : PontryaginDual G) (v : H) :
    hm.dualOp ξ (hm.dualOp η v) = (hm.dualCocycle ξ η : ℂ) • hm.dualOp (ξ * η) v := by
  simpa [mul_apply_eq_comp] using DFunLike.congr_fun (hm.dualOp_mul_eq ξ η) v

/-- Adjoint-inverse identity for `hm.dualOp`:
`star (hm.dualOp ξ) = star (hm.dualCocycle ξ ξ⁻¹ : ℂ) • hm.dualOp ξ⁻¹`. -/
theorem star_dualOp_eq_inv {hU : IsContUnitaryProjectiveRep U m} (hm : hU.IsHeisenbergMultiplier)
    (ξ : PontryaginDual G) :
    star (hm.dualOp ξ) = star (hm.dualCocycle ξ ξ⁻¹ : ℂ) • hm.dualOp ξ⁻¹ := by
  rw [hm.dualOp_def, hm.dualOp_def, map_inv, hm.dualCocycle_apply, map_inv, hU.star_eq_inv]

end IsContUnitaryProjectiveRep.IsHeisenbergMultiplier

end DualCocycle

/-! ### Twisted Convolution on Topological Abelian Groups -/

section TwistedConvolutionDef

/-- The **twisted convolution** of `f g : K → ℂ` with respect to a circle-valued $2$-cocycle
`cocycle : K → K → Circle` and measure `ν`:
`(f *_{cocycle} g)(ξ) = ∫ η, f (ξ * η⁻¹) * g η * (cocycle (ξ * η⁻¹) η : ℂ) ∂ν`. -/
def twistedConvolution {K : Type*} [Mul K] [Inv K] [MeasurableSpace K]
    (ν : Measure K) (cocycle : K → K → Circle) (f g : K → ℂ) (ξ : K) : ℂ :=
  ∫ η, f (ξ * η⁻¹) * g η * (cocycle (ξ * η⁻¹) η : ℂ) ∂ν

/-- Definitional unfolding of `twistedConvolution`. -/
theorem twistedConvolution_def {K : Type*} [Mul K] [Inv K] [MeasurableSpace K]
    (ν : Measure K) (cocycle : K → K → Circle) (f g : K → ℂ) :
    twistedConvolution ν cocycle f g =
      fun ξ ↦ ∫ η, f (ξ * η⁻¹) * g η * (cocycle (ξ * η⁻¹) η : ℂ) ∂ν := by rfl

/-- Pointwise evaluation of `twistedConvolution`. -/
@[grind =]
theorem twistedConvolution_apply {K : Type*} [Mul K] [Inv K] [MeasurableSpace K]
    (ν : Measure K) (cocycle : K → K → Circle) (f g : K → ℂ) (ξ : K) :
    twistedConvolution ν cocycle f g ξ =
      ∫ η, f (ξ * η⁻¹) * g η * (cocycle (ξ * η⁻¹) η : ℂ) ∂ν := by rfl

/-- Pointwise norm bound on twisted convolution:
`‖twistedConvolution ν cocycle f g ξ‖ ≤ ∫ η, ‖f (ξ * η⁻¹)‖ * ‖g η‖ ∂ν`. -/
theorem norm_twistedConvolution_le {K : Type*} [Mul K] [Inv K] [MeasurableSpace K]
    (ν : Measure K) (cocycle : K → K → Circle) (f g : K → ℂ) (ξ : K) :
    ‖twistedConvolution ν cocycle f g ξ‖ ≤ ∫ η, ‖f (ξ * η⁻¹)‖ * ‖g η‖ ∂ν := by
  rw [twistedConvolution_apply]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
  exact Filter.Eventually.of_forall fun η ↦ by
    simp only [norm_mul, Circle.norm_coe, mul_one]

/-- Almost-everywhere congruence of `twistedConvolution` under left-invariant measures on
s-finite measurable groups: if `f₁ =ᵐ[ν] f₂` and `g₁ =ᵐ[ν] g₂`, then
`twistedConvolution ν cocycle f₁ g₁ ξ = twistedConvolution ν cocycle f₂ g₂ ξ` for every `ξ`. -/
theorem twistedConvolution_congr_ae {K : Type*} [Group K] [MeasurableSpace K]
    [MeasurableMul₂ K] [MeasurableInv K] {ν : Measure K} [SFinite ν] [ν.IsMulLeftInvariant]
    (cocycle : K → K → Circle) {f₁ f₂ g₁ g₂ : K → ℂ}
    (hf : f₁ =ᵐ[ν] f₂) (hg : g₁ =ᵐ[ν] g₂) (ξ : K) :
    twistedConvolution ν cocycle f₁ g₁ ξ = twistedConvolution ν cocycle f₂ g₂ ξ := by
  rw [twistedConvolution_apply, twistedConvolution_apply]
  refine integral_congr_ae ?_
  have hf_shift : (fun η : K ↦ f₁ (ξ * η⁻¹)) =ᵐ[ν] fun η : K ↦ f₂ (ξ * η⁻¹) :=
    ((quasiMeasurePreserving_div_left ν ξ).ae hf).mono fun η hη ↦ by
      simpa only [div_eq_mul_inv] using hη
  filter_upwards [hf_shift, hg] with η hηf hηg
  rw [hηf, hηg]

end TwistedConvolutionDef

section TwistedConvolutionL1

variable {K : Type*} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
  [LocallyCompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  {ν : Measure K} [ν.IsHaarMeasure]

private lemma integrable_twistedConvolution_prod {cocycle : K → K → Circle}
    (hc : Continuous (Function.uncurry cocycle)) {f g : K → ℂ}
    (hf : Integrable f ν) (hg : Integrable g ν) :
    Integrable (fun p : K × K ↦ f (p.1 * p.2⁻¹) * g p.2 * (cocycle (p.1 * p.2⁻¹) p.2 : ℂ))
      (ν.prod ν) := by
  have : ν.IsMulRightInvariant := IsMulLeftInvariant.isMulRightInvariant
  have hmp : MeasurePreserving (fun p : K × K ↦ (p.1 / p.2, p.2)) (ν.prod ν) (ν.prod ν) :=
    measurePreserving_div_prod ν ν
  have hp0 : Integrable (fun p : K × K ↦ f (p.1 * p.2⁻¹) * g p.2) (ν.prod ν) := by
    have hprod := hf.mul_prod hg
    have hcomp := (hmp.integrable_comp hprod.aestronglyMeasurable).mpr hprod
    simpa only [Function.comp_def, div_eq_mul_inv] using hcomp
  have hcoc_meas :
      Measurable (fun p : K × K ↦ (cocycle (p.1 * p.2⁻¹) p.2 : ℂ)) := by
    have hcont : Continuous (fun p : K × K ↦ (cocycle (p.1 * p.2⁻¹) p.2 : ℂ)) :=
      continuous_subtype_val.comp
        (hc.comp ((continuous_fst.mul (continuous_snd.inv)).prodMk continuous_snd))
    exact hcont.measurable
  refine hp0.norm.mono' (hp0.aestronglyMeasurable.mul hcoc_meas.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p ↦ ?_)
  simp only [norm_mul, Circle.norm_coe, mul_one, le_rfl]

/-- Integrability of `twistedConvolution ν cocycle f g` on a second-countable locally compact
abelian topological group with Haar measure `ν`, whenever `f, g ∈ L¹(ν)` and `cocycle` is
jointly continuous. -/
theorem integrable_twistedConvolution {cocycle : K → K → Circle}
    (hc : Continuous (Function.uncurry cocycle)) {f g : K → ℂ}
    (hf : Integrable f ν) (hg : Integrable g ν) :
    Integrable (twistedConvolution ν cocycle f g) ν :=
  (integrable_twistedConvolution_prod hc hf hg).integral_prod_left

/-- Young's $L^1$ norm inequality for `twistedConvolution`:
`∫ ξ, ‖twistedConvolution ν cocycle f g ξ‖ ∂ν ≤ (∫ ξ, ‖f ξ‖ ∂ν) * (∫ η, ‖g η‖ ∂ν)`. -/
theorem integral_norm_twistedConvolution_le {cocycle : K → K → Circle}
    (hc : Continuous (Function.uncurry cocycle)) {f g : K → ℂ}
    (hf : Integrable f ν) (hg : Integrable g ν) :
    ∫ ξ, ‖twistedConvolution ν cocycle f g ξ‖ ∂ν ≤
      (∫ ξ, ‖f ξ‖ ∂ν) * (∫ η, ‖g η‖ ∂ν) := by
  have : ν.IsMulRightInvariant := IsMulLeftInvariant.isMulRightInvariant
  have hmp : MeasurePreserving (fun p : K × K ↦ (p.1 / p.2, p.2)) (ν.prod ν) (ν.prod ν) :=
    measurePreserving_div_prod ν ν
  have hp_norm : Integrable (fun p : K × K ↦ ‖f (p.1 * p.2⁻¹)‖ * ‖g p.2‖) (ν.prod ν) := by
    have hprod := hf.norm.mul_prod hg.norm
    have hcomp := (hmp.integrable_comp hprod.aestronglyMeasurable).mpr hprod
    simpa only [Function.comp_def, div_eq_mul_inv] using hcomp
  have hconv_norm : Integrable (fun ξ ↦ ‖twistedConvolution ν cocycle f g ξ‖) ν :=
    (integrable_twistedConvolution hc hf hg).norm
  have hrhs_int : Integrable (fun ξ ↦ ∫ η, ‖f (ξ * η⁻¹)‖ * ‖g η‖ ∂ν) ν :=
    hp_norm.integral_prod_left
  calc
    ∫ ξ, ‖twistedConvolution ν cocycle f g ξ‖ ∂ν
        ≤ ∫ ξ, ∫ η, ‖f (ξ * η⁻¹)‖ * ‖g η‖ ∂ν ∂ν :=
      integral_mono hconv_norm hrhs_int (norm_twistedConvolution_le ν cocycle f g)
    _ = ∫ η, ∫ ξ, ‖f (ξ * η⁻¹)‖ * ‖g η‖ ∂ν ∂ν :=
      integral_integral_swap hp_norm
    _ = ∫ η, (∫ ξ, ‖f (ξ * η⁻¹)‖ ∂ν) * ‖g η‖ ∂ν := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
      dsimp only
      exact integral_mul_const _ _
    _ = ∫ η, (∫ ξ, ‖f ξ‖ ∂ν) * ‖g η‖ ∂ν := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
      dsimp only
      rw [integral_mul_right_eq_self (fun ξ ↦ ‖f ξ‖) η⁻¹]
    _ = (∫ ξ, ‖f ξ‖ ∂ν) * (∫ η, ‖g η‖ ∂ν) := integral_const_mul _ _

end TwistedConvolutionL1

section InvQuantumFourierTwistedConvolution

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace.SeparableSpace H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}

omit [TopologicalSpace.SeparableSpace H] in
/-- Integrability of `twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle f g`
whenever `f, g` are integrable with respect to `hm.plancherelMeasure hirr hsq`. -/
theorem integrable_twistedConvolution_dual {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {f g : PontryaginDual G → ℂ}
    (hf : Integrable f (hm.plancherelMeasure hirr hsq))
    (hg : Integrable g (hm.plancherelMeasure hirr hsq)) :
    Integrable (twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle f g)
      (hm.plancherelMeasure hirr hsq) := by
  have : SecondCountableTopology (PontryaginDual G) :=
    hm.symplecticEquiv.symm.isInducing.secondCountableTopology
  exact integrable_twistedConvolution hm.continuous_uncurry_dualCocycle hf hg

/-- **Inverse Quantum Fourier Intertwining**: for $f, g \in L^1(\widehat{G}, \nu_U)$,
$\mathcal{F}_U^{-1}(f *_{\widetilde{m}} g) = \mathcal{F}_U^{-1}(f) \circ \mathcal{F}_U^{-1}(g)$
in `H →L[ℂ] H`. -/
theorem invQuantumFourier_twistedConvolution {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {f g : PontryaginDual G → ℂ}
    (hf : Integrable f (hm.plancherelMeasure hirr hsq))
    (hg : Integrable g (hm.plancherelMeasure hirr hsq))
    (hconv : Integrable (twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle f g)
      (hm.plancherelMeasure hirr hsq) :=
      integrable_twistedConvolution_dual hm hirr hsq hf hg) :
    invQuantumFourier hm hirr hsq
        (twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle f g) hconv =
      (invQuantumFourier hm hirr hsq f hf).comp (invQuantumFourier hm hirr hsq g hg) := by
  have : SecondCountableTopology (PontryaginDual G) :=
    hm.symplecticEquiv.symm.isInducing.secondCountableTopology
  let ν := hm.plancherelMeasure hirr hsq
  have : ν.IsMulRightInvariant := IsMulLeftInvariant.isMulRightInvariant
  have hprod_conv : Integrable (fun p : PontryaginDual G × PontryaginDual G ↦
      f (p.1 * p.2⁻¹) * g p.2 * (hm.dualCocycle (p.1 * p.2⁻¹) p.2 : ℂ)) (ν.prod ν) :=
    integrable_twistedConvolution_prod hm.continuous_uncurry_dualCocycle hf hg
  ext v
  refine ext_inner_left ℂ fun w ↦ ?_
  have hw_cont : Continuous (fun p : PontryaginDual G × PontryaginDual G ↦
      ⟪w, hm.dualOp p.1 v⟫_ℂ) :=
    continuous_const.inner ((hm.continuous_dualOp_apply v).comp continuous_fst)
  have hprod_big : Integrable (fun p : PontryaginDual G × PontryaginDual G ↦
      (f (p.1 * p.2⁻¹) * g p.2 * (hm.dualCocycle (p.1 * p.2⁻¹) p.2 : ℂ)) *
        ⟪w, hm.dualOp p.1 v⟫_ℂ) (ν.prod ν) := by
    refine (hprod_conv.norm.const_mul (‖w‖ * ‖v‖)).mono'
      (hprod_conv.aestronglyMeasurable.mul hw_cont.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul, mul_comm (‖w‖ * ‖v‖)]
    exact mul_le_mul_of_nonneg_left
      ((norm_inner_le_norm _ _).trans_eq (by rw [hm.norm_dualOp_apply])) (norm_nonneg _)
  have hmp_mul : MeasurePreserving (fun p : PontryaginDual G × PontryaginDual G ↦
      (p.1 * p.2, p.2)) (ν.prod ν) (ν.prod ν) :=
    measurePreserving_mul_prod ν ν
  have hprod_pull : Integrable (fun p : PontryaginDual G × PontryaginDual G ↦
      (f p.1 * g p.2 * (hm.dualCocycle p.1 p.2 : ℂ)) * ⟪w, hm.dualOp (p.1 * p.2) v⟫_ℂ)
      (ν.prod ν) := by
    have hcomp := (hmp_mul.integrable_comp hprod_big.aestronglyMeasurable).mpr hprod_big
    simpa only [Function.comp_def, mul_inv_cancel_right] using hcomp
  have hprod_pull_swap : Integrable (Function.uncurry fun η ζ : PontryaginDual G ↦
      (f ζ * g η * (hm.dualCocycle ζ η : ℂ)) * ⟪w, hm.dualOp (ζ * η) v⟫_ℂ) (ν.prod ν) :=
    hprod_pull.swap
  rw [inner_invQuantumFourier_right hm hirr hsq hconv w v]
  have h1 : ∫ ξ, twistedConvolution ν hm.dualCocycle f g ξ * ⟪w, hm.dualOp ξ v⟫_ℂ ∂ν =
      ∫ ξ, ∫ η, (f (ξ * η⁻¹) * g η * (hm.dualCocycle (ξ * η⁻¹) η : ℂ)) *
        ⟪w, hm.dualOp ξ v⟫_ℂ ∂ν ∂ν := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [twistedConvolution_apply, ← integral_mul_const]
  rw [h1, integral_integral_swap hprod_big]
  have h2 : ∫ η, ∫ ξ, (f (ξ * η⁻¹) * g η * (hm.dualCocycle (ξ * η⁻¹) η : ℂ)) *
        ⟪w, hm.dualOp ξ v⟫_ℂ ∂ν ∂ν =
      ∫ η, ∫ ζ, (f ζ * g η * (hm.dualCocycle ζ η : ℂ)) *
        ⟪w, hm.dualOp (ζ * η) v⟫_ℂ ∂ν ∂ν := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only
    simpa only [mul_inv_cancel_right] using
      (integral_mul_right_eq_self (μ := ν) (fun ξ ↦
        (f (ξ * η⁻¹) * g η * (hm.dualCocycle (ξ * η⁻¹) η : ℂ)) *
          ⟪w, hm.dualOp ξ v⟫_ℂ) η).symm
  rw [h2, integral_integral_swap hprod_pull_swap]
  have hpt : (fun ζ : PontryaginDual G ↦ ∫ η,
        (f ζ * g η * (hm.dualCocycle ζ η : ℂ)) * ⟪w, hm.dualOp (ζ * η) v⟫_ℂ ∂ν) =
      fun ζ ↦ ∫ η, f ζ * (g η * ⟪w, hm.dualOp ζ (hm.dualOp η v)⟫_ℂ) ∂ν := by
    ext ζ
    refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only
    rw [hm.dualOp_mul_apply, inner_smul_right]
    ring
  rw [hpt, ContinuousLinearMap.comp_apply,
    inner_invQuantumFourier_right hm hirr hsq hf w (invQuantumFourier hm hirr hsq g hg v)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
  dsimp only
  rw [integral_const_mul, ← ContinuousLinearMap.adjoint_inner_left (hm.dualOp ζ),
    inner_invQuantumFourier_right hm hirr hsq hg]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
  dsimp only
  rw [ContinuousLinearMap.adjoint_inner_left]

end InvQuantumFourierTwistedConvolution

/-! ### Quantum Fourier Product Formula on Trace-Class Operators -/

section TwistedConvolutionTraceClass

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace.SeparableSpace H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}

private lemma memLp_two_quantumFourierOfTraceClass {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (S : SchattenEnd ℂ H 1 le_rfl) :
    MemLp (quantumFourierOfTraceClass hm S) 2 (hm.plancherelMeasure hirr hsq) :=
  (Lp.memLp (quantumFourierPlancherel hm hirr hsq (S.ofLe one_le_two one_le_two))).ae_eq
    (quantumFourierPlancherel_ofLe_ae_eq hm hirr hsq S)

private lemma memLp_two_shift_inv_quantumFourierOfTraceClass
    {hU : IsContUnitaryProjectiveRep U m} (hm : hU.IsHeisenbergMultiplier)
    (hirr : IsTopIrreducible U) (hsq : IsSquareIntegrableProjRep U μ)
    (S : SchattenEnd ℂ H 1 le_rfl) (ξ : PontryaginDual G) :
    MemLp (fun η ↦ quantumFourierOfTraceClass hm S (ξ * η⁻¹)) 2
      (hm.plancherelMeasure hirr hsq) := by
  let ν := hm.plancherelMeasure hirr hsq
  let f := quantumFourierOfTraceClass hm S
  have hf_cont : Continuous f := continuous_quantumFourierOfTraceClass hm S
  have hf_l2 : MemLp f 2 ν := memLp_two_quantumFourierOfTraceClass hm hirr hsq S
  have hsq_int : Integrable (fun ζ ↦ ‖f ζ‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hf_cont.aestronglyMeasurable).mp hf_l2
  have hshift_cont : Continuous fun η : PontryaginDual G ↦ f (ξ * η) :=
    hf_cont.comp (continuous_const.mul continuous_id)
  have hshift_sq : Integrable (fun η : PontryaginDual G ↦ ‖f (ξ * η)‖ ^ 2) ν :=
    hsq_int.comp_mul_left ξ
  have hfinv_cont : Continuous fun η : PontryaginDual G ↦ f (ξ * η⁻¹) :=
    hf_cont.comp (continuous_const.mul continuous_inv)
  have hlint : (∫⁻ η, ‖‖f (ξ * η⁻¹)‖ ^ 2‖ₑ ∂ν) = ∫⁻ η, ‖‖f (ξ * η)‖ ^ 2‖ₑ ∂ν := by
    simp_rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
    exact lintegral_ofReal_inv_eq_of_continuous ν (hshift_cont.norm.pow 2) fun _ ↦ sq_nonneg _
  rw [memLp_two_iff_integrable_sq_norm hfinv_cont.aestronglyMeasurable]
  refine ⟨(hfinv_cont.norm.pow 2).aestronglyMeasurable, ?_⟩
  have hfin : (∫⁻ η, ‖‖f (ξ * η)‖ ^ 2‖ₑ ∂ν) < ∞ := hshift_sq.2
  rwa [← hlint] at hfin

private lemma eLpNorm_two_quantumFourierOfTraceClass_le {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (S : SchattenEnd ℂ H 1 le_rfl) :
    (∫ ζ, ‖quantumFourierOfTraceClass hm S ζ‖ ^ 2 ∂(hm.plancherelMeasure hirr hsq)) ^
        (1 / 2 : ℝ) ≤ ‖S‖ := by
  let ν := hm.plancherelMeasure hirr hsq
  let S₂ := S.ofLe one_le_two one_le_two
  let P := quantumFourierPlancherel hm hirr hsq S₂
  have hnorm_P : ‖P‖ = ‖S₂‖ := (quantumFourierPlancherel hm hirr hsq).norm_map S₂
  have hsq_P : ‖P‖ ^ 2 = ∫ ζ, ‖(P : PontryaginDual G → ℂ) ζ‖ ^ 2 ∂ν := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ) P, MeasureTheory.L2.inner_def]
    change (RCLike.reCLM (K := ℂ))
      (∫ ζ, ⟪(P : PontryaginDual G → ℂ) ζ, (P : PontryaginDual G → ℂ) ζ⟫_ℂ ∂ν) = _
    rw [← (RCLike.reCLM (K := ℂ)).integral_comp_comm (MeasureTheory.L2.integrable_inner P P)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
    change Complex.re ⟪(P : PontryaginDual G → ℂ) ζ, (P : PontryaginDual G → ℂ) ζ⟫_ℂ =
      ‖(P : PontryaginDual G → ℂ) ζ‖ ^ 2
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have hae : (fun ζ ↦ ‖quantumFourierOfTraceClass hm S ζ‖ ^ 2) =ᵐ[ν]
      fun ζ ↦ ‖(P : PontryaginDual G → ℂ) ζ‖ ^ 2 :=
    (quantumFourierPlancherel_ofLe_ae_eq hm hirr hsq S).mono fun ζ hζ ↦ by dsimp only; rw [← hζ]
  rw [integral_congr_ae hae, ← hsq_P, ← Real.rpow_natCast ‖P‖ 2,
    ← Real.rpow_mul (norm_nonneg P), show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
    Real.rpow_one, hnorm_P]
  exact SchattenSpace.norm_le_of_le one_le_two one_le_two S

private lemma integrable_twistedConvolution_traceClass {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (S T : SchattenEnd ℂ H 1 le_rfl)
    (ξ : PontryaginDual G) :
    Integrable (fun η ↦ quantumFourierOfTraceClass hm S (ξ * η⁻¹) *
        quantumFourierOfTraceClass hm T η * (hm.dualCocycle (ξ * η⁻¹) η : ℂ))
      (hm.plancherelMeasure hirr hsq) := by
  let ν := hm.plancherelMeasure hirr hsq
  have h1 := memLp_two_shift_inv_quantumFourierOfTraceClass hm hirr hsq S ξ
  have h2 := memLp_two_quantumFourierOfTraceClass hm hirr hsq T
  have h12 : Integrable (fun η ↦ quantumFourierOfTraceClass hm S (ξ * η⁻¹) *
      quantumFourierOfTraceClass hm T η) ν := h1.integrable_mul h2
  have hcoc_cont : Continuous (fun η : PontryaginDual G ↦ (hm.dualCocycle (ξ * η⁻¹) η : ℂ)) :=
    continuous_subtype_val.comp (hm.continuous_uncurry_dualCocycle.comp
      ((continuous_const.mul continuous_inv).prodMk continuous_id))
  refine h12.norm.mono' (h12.aestronglyMeasurable.mul hcoc_cont.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun η ↦ ?_)
  simp only [norm_mul, Circle.norm_coe, mul_one, le_rfl]

private lemma norm_twistedConvolution_traceClass_le {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (S T : SchattenEnd ℂ H 1 le_rfl)
    (ξ : PontryaginDual G) :
    ‖twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
        (quantumFourierOfTraceClass hm S) (quantumFourierOfTraceClass hm T) ξ‖ ≤
      ‖S‖ * ‖T‖ := by
  let ν := hm.plancherelMeasure hirr hsq
  have h1 : MemLp (fun η ↦ ‖quantumFourierOfTraceClass hm S (ξ * η⁻¹)‖) (ENNReal.ofReal 2) ν := by
    simpa only [ENNReal.ofReal_ofNat] using
      (memLp_two_shift_inv_quantumFourierOfTraceClass hm hirr hsq S ξ).norm
  have h2 : MemLp (fun η ↦ ‖quantumFourierOfTraceClass hm T η‖) (ENNReal.ofReal 2) ν := by
    simpa only [ENNReal.ofReal_ofNat] using
      (memLp_two_quantumFourierOfTraceClass hm hirr hsq T).norm
  have h_hold := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun η ↦ norm_nonneg (quantumFourierOfTraceClass hm S (ξ * η⁻¹)))
    (Filter.Eventually.of_forall fun η ↦ norm_nonneg (quantumFourierOfTraceClass hm T η)) h1 h2
  have h_shift_eq : ∫ η, ‖quantumFourierOfTraceClass hm S (ξ * η⁻¹)‖ ^ (2 : ℝ) ∂ν =
      ∫ ζ, ‖quantumFourierOfTraceClass hm S ζ‖ ^ 2 ∂ν := by
    have hcontS := continuous_quantumFourierOfTraceClass hm S
    have hshift_cont : Continuous fun η : PontryaginDual G ↦
        ‖quantumFourierOfTraceClass hm S (ξ * η)‖ ^ 2 :=
      (hcontS.comp (continuous_const.mul continuous_id)).norm.pow 2
    calc
      ∫ η, ‖quantumFourierOfTraceClass hm S (ξ * η⁻¹)‖ ^ (2 : ℝ) ∂ν
          = ∫ η, ‖quantumFourierOfTraceClass hm S (ξ * η⁻¹)‖ ^ 2 ∂ν := by
        simp_rw [Real.rpow_two]
      _ = ∫ η, ‖quantumFourierOfTraceClass hm S (ξ * η)‖ ^ 2 ∂ν :=
        integral_inv_eq_of_continuous_nonneg ν hshift_cont fun _ ↦ sq_nonneg _
      _ = ∫ ζ, ‖quantumFourierOfTraceClass hm S ζ‖ ^ 2 ∂ν :=
        integral_mul_left_eq_self (fun ζ ↦ ‖quantumFourierOfTraceClass hm S ζ‖ ^ 2) ξ
  refine (norm_twistedConvolution_le ν hm.dualCocycle _ _ ξ).trans (h_hold.trans ?_)
  rw [h_shift_eq, show ∫ η, ‖quantumFourierOfTraceClass hm T η‖ ^ (2 : ℝ) ∂ν =
      ∫ η, ‖quantumFourierOfTraceClass hm T η‖ ^ 2 ∂ν from by simp_rw [Real.rpow_two]]
  exact mul_le_mul
    (eLpNorm_two_quantumFourierOfTraceClass_le hm hirr hsq S)
    (eLpNorm_two_quantumFourierOfTraceClass_le hm hirr hsq T)
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _) (norm_nonneg S)

omit [Nontrivial H] [TopologicalSpace.SeparableSpace H] in
private lemma comp_schatten_one {S T : SchattenEnd ℂ H 1 le_rfl} :
    S.toContinuousLinearMap.comp T.toContinuousLinearMap ∈
      ((TauCeti.OperatorIdealFamily.schatten ℂ 1 le_rfl).operatorGauge H H).finiteSubmodule := by
  have hS : S.toContinuousLinearMap ∈
      ((TauCeti.OperatorIdealFamily.schatten ℂ 2 one_le_two).operatorGauge
        H H).finiteSubmodule := by
    rw [← SchattenSpace.toContinuousLinearMap_ofLe one_le_two one_le_two S]
    exact (S.ofLe one_le_two one_le_two).mem_finiteSubmodule
  have hT : T.toContinuousLinearMap ∈
      ((TauCeti.OperatorIdealFamily.schatten ℂ 2 one_le_two).operatorGauge
        H H).finiteSubmodule := by
    rw [← SchattenSpace.toContinuousLinearMap_ofLe one_le_two one_le_two T]
    exact (T.ofLe one_le_two one_le_two).mem_finiteSubmodule
  exact TauCeti.OperatorIdealFamily.comp_mem_finiteSubmodule_schatten
    one_le_two one_le_two le_rfl (by norm_num) hS hT

omit [Nontrivial H] [TopologicalSpace.SeparableSpace H] in
private lemma norm_comp_schatten_one_le (S T : SchattenEnd ℂ H 1 le_rfl) :
    ‖(⟨S.toContinuousLinearMap.comp T.toContinuousLinearMap,
        comp_schatten_one (S := S) (T := T)⟩ : SchattenEnd ℂ H 1 le_rfl)‖ ≤ ‖S‖ * ‖T‖ := by
  have h1 := TauCeti.OperatorIdealFamily.norm_schatten_carrier_comp_le
    one_le_two one_le_two le_rfl (by norm_num)
    (S.ofLe one_le_two one_le_two) (T.ofLe one_le_two one_le_two)
  have h_eq : (⟨(S.ofLe one_le_two one_le_two).toContinuousLinearMap ∘SL
      (T.ofLe one_le_two one_le_two).toContinuousLinearMap,
        TauCeti.OperatorIdealFamily.comp_mem_finiteSubmodule_schatten one_le_two one_le_two le_rfl
          (by norm_num) (S.ofLe one_le_two one_le_two).mem_finiteSubmodule
          (T.ofLe one_le_two one_le_two).mem_finiteSubmodule⟩ :
        SchattenEnd ℂ H 1 le_rfl) =
      ⟨S.toContinuousLinearMap.comp T.toContinuousLinearMap,
        comp_schatten_one (S := S) (T := T)⟩ :=
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_injective
      (by simp only [SchattenSpace.toContinuousLinearMap_ofLe])
  rw [h_eq] at h1
  exact h1.trans (mul_le_mul
    (SchattenSpace.norm_le_of_le one_le_two one_le_two S)
    (SchattenSpace.norm_le_of_le one_le_two one_le_two T)
    (norm_nonneg _) (norm_nonneg S))

omit [μ.Regular] [TopologicalSpace.SeparableSpace H] in
private lemma quantumFourierOfCLM_rankOne_comp_rankOne {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (α₁ β₁ α₂ β₂ : H) (ξ : PontryaginDual G) :
    quantumFourierOfCLM hm
        ((SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl α₁ β₁).toContinuousLinearMap.comp
          (SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl α₂ β₂).toContinuousLinearMap) ξ =
      twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
        (quantumFourierOfTraceClass hm (SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl α₁ β₁))
        (quantumFourierOfTraceClass hm (SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl α₂ β₂)) ξ := by
  have hcomp_eq :
      (SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl α₁ β₁).toContinuousLinearMap.comp
          (SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl α₂ β₂).toContinuousLinearMap =
        ⟪α₁, β₂⟫_ℂ • (SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl α₂ β₁).toContinuousLinearMap := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, SchattenSpace.toContinuousLinearMap_rankOne,
      ContinuousLinearMap.smulRight_apply, smul_apply]
    change ⟪α₁, ⟪α₂, v⟫_ℂ • β₂⟫_ℂ • β₁ = ⟪α₁, β₂⟫_ℂ • (⟪α₂, v⟫_ℂ • β₁)
    rw [inner_smul_right, smul_smul, mul_comm]
  have hlhs :
      quantumFourierOfCLM hm
          ((SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl α₁ β₁).toContinuousLinearMap.comp
            (SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl α₂ β₂).toContinuousLinearMap) ξ =
        ⟪α₁, β₂⟫_ℂ * ⟪hm.dualOp ξ α₂, β₁⟫_ℂ := by
    rw [hcomp_eq, quantumFourierOfCLM_def, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.operatorTrace_smul, ← quantumFourierOfTraceClass_def,
      quantumFourierOfTraceClass_rankOne]
  rw [hlhs, twistedConvolution_apply]
  have hpt : (fun η : PontryaginDual G ↦
        quantumFourierOfTraceClass hm (SchattenSpace.rankOne 1 le_rfl α₁ β₁) (ξ * η⁻¹) *
          quantumFourierOfTraceClass hm (SchattenSpace.rankOne 1 le_rfl α₂ β₂) η *
          (hm.dualCocycle (ξ * η⁻¹) η : ℂ)) =
      fun η ↦ star ⟪hm.dualOp η (star (hm.dualOp ξ) β₁), α₁⟫_ℂ * ⟪hm.dualOp η α₂, β₂⟫_ℂ := by
    ext η
    rw [quantumFourierOfTraceClass_rankOne, quantumFourierOfTraceClass_rankOne]
    have hmul : hm.dualOp (ξ * η⁻¹) * hm.dualOp η =
        (hm.dualCocycle (ξ * η⁻¹) η : ℂ) • hm.dualOp ξ := by
      simpa only [inv_mul_cancel_right] using hm.dualOp_mul_eq (ξ * η⁻¹) η
    have hop : hm.dualOp (ξ * η⁻¹) =
        (hm.dualCocycle (ξ * η⁻¹) η : ℂ) • (hm.dualOp ξ * star (hm.dualOp η)) := by
      calc
        hm.dualOp (ξ * η⁻¹) = hm.dualOp (ξ * η⁻¹) * 1 := (mul_one _).symm
        _ = hm.dualOp (ξ * η⁻¹) * (hm.dualOp η * star (hm.dualOp η)) := by
          rw [Unitary.mul_star_self_of_mem (hm.dualOp_mem_unitary η)]
        _ = (hm.dualOp (ξ * η⁻¹) * hm.dualOp η) * star (hm.dualOp η) := (mul_assoc _ _ _).symm
        _ = ((hm.dualCocycle (ξ * η⁻¹) η : ℂ) • hm.dualOp ξ) * star (hm.dualOp η) := by rw [hmul]
        _ = (hm.dualCocycle (ξ * η⁻¹) η : ℂ) • (hm.dualOp ξ * star (hm.dualOp η)) := by
          rw [smul_mul_assoc]
    have h1 : ⟪hm.dualOp (ξ * η⁻¹) α₁, β₁⟫_ℂ =
        star (hm.dualCocycle (ξ * η⁻¹) η : ℂ) *
          star ⟪hm.dualOp η (star (hm.dualOp ξ) β₁), α₁⟫_ℂ := by
      rw [hop, smul_apply, inner_smul_left, mul_apply_eq_comp,
        ← ContinuousLinearMap.adjoint_inner_right (hm.dualOp ξ),
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
        ← inner_conj_symm]
      rfl
    have hc : star (hm.dualCocycle (ξ * η⁻¹) η : ℂ) * (hm.dualCocycle (ξ * η⁻¹) η : ℂ) = 1 := by
      rw [RCLike.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel,
        Circle.coe_one]
    calc
      ⟪hm.dualOp (ξ * η⁻¹) α₁, β₁⟫_ℂ * ⟪hm.dualOp η α₂, β₂⟫_ℂ *
          (hm.dualCocycle (ξ * η⁻¹) η : ℂ)
          = (star (hm.dualCocycle (ξ * η⁻¹) η : ℂ) * (hm.dualCocycle (ξ * η⁻¹) η : ℂ)) *
              star ⟪hm.dualOp η (star (hm.dualOp ξ) β₁), α₁⟫_ℂ * ⟪hm.dualOp η α₂, β₂⟫_ℂ := by
        rw [h1]; ring
      _ = star ⟪hm.dualOp η (star (hm.dualOp ξ) β₁), α₁⟫_ℂ * ⟪hm.dualOp η α₂, β₂⟫_ℂ := by
        rw [hc, one_mul]
  rw [hpt, hm.integral_conj_inner_dualOp_mul hirr hsq (star (hm.dualOp ξ) β₁) α₁ α₂ β₂]
  have hid : ⟪α₂, star (hm.dualOp ξ) β₁⟫_ℂ = ⟪hm.dualOp ξ α₂, β₁⟫_ℂ :=
    ContinuousLinearMap.adjoint_inner_right (hm.dualOp ξ) α₂ β₁
  rw [hid, mul_comm]

private lemma quantumFourierOfCLM_comp_finset_sum_rankOne {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (n₁ n₂ : ℕ) (α₁ β₁ : Fin n₁ → H)
    (α₂ β₂ : Fin n₂ → H) (ξ : PontryaginDual G) :
    quantumFourierOfCLM hm
        ((∑ i : Fin n₁,
            SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₁ i) (β₁ i)).toContinuousLinearMap.comp
          (∑ j : Fin n₂,
            SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₂ j) (β₂ j)).toContinuousLinearMap) ξ =
      twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
        (quantumFourierOfTraceClass hm
          (∑ i : Fin n₁, SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₁ i) (β₁ i)))
        (quantumFourierOfTraceClass hm
          (∑ j : Fin n₂, SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₂ j) (β₂ j))) ξ := by
  let S : SchattenEnd ℂ H 1 le_rfl :=
    ∑ i : Fin n₁, SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₁ i) (β₁ i)
  let T : SchattenEnd ℂ H 1 le_rfl :=
    ∑ j : Fin n₂, SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₂ j) (β₂ j)
  let ST : SchattenEnd ℂ H 1 le_rfl :=
    ∑ i : Fin n₁, ∑ j : Fin n₂,
      (⟨(SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₁ i) (β₁ i)).toContinuousLinearMap.comp
          (SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₂ j) (β₂ j)).toContinuousLinearMap,
        comp_schatten_one⟩ : SchattenEnd ℂ H 1 le_rfl)
  have hsum_clm : ∀ {n : ℕ} (s : Finset (Fin n)) (f : Fin n → SchattenEnd ℂ H 1 le_rfl),
      (∑ i ∈ s, f i).toContinuousLinearMap = ∑ i ∈ s, (f i).toContinuousLinearMap := by
    intro n s f
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add, ih,
        Finset.sum_insert ha]
  have hsum_comp : ∀ {n : ℕ} (s : Finset (Fin n)) (f : Fin n → H →L[ℂ] H) (B : H →L[ℂ] H),
      (∑ i ∈ s, f i).comp B = ∑ i ∈ s, (f i).comp B := by
    intro n s f B
    induction s using Finset.induction_on with
    | empty => simp [ContinuousLinearMap.zero_comp]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, ContinuousLinearMap.add_comp, ih, Finset.sum_insert ha]
  have hcomp_sum : ∀ {n : ℕ} (s : Finset (Fin n)) (A : H →L[ℂ] H) (g : Fin n → H →L[ℂ] H),
      A.comp (∑ j ∈ s, g j) = ∑ j ∈ s, A.comp (g j) := by
    intro n s A g
    induction s using Finset.induction_on with
    | empty => simp [ContinuousLinearMap.comp_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, ContinuousLinearMap.comp_add, ih, Finset.sum_insert ha]
  have hint_sum : ∀ {n : ℕ} (s : Finset (Fin n)) (F : Fin n → PontryaginDual G → ℂ),
      (∀ i ∈ s, Integrable (F i) (hm.plancherelMeasure hirr hsq)) →
      Integrable (fun η ↦ ∑ i ∈ s, F i η) (hm.plancherelMeasure hirr hsq) ∧
        ∫ η, (∑ i ∈ s, F i η) ∂(hm.plancherelMeasure hirr hsq) =
          ∑ i ∈ s, ∫ η, F i η ∂(hm.plancherelMeasure hirr hsq) := by
    intro n s F hF
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have ha_int : Integrable (F a) (hm.plancherelMeasure hirr hsq) :=
        hF a (Finset.mem_insert_self a s)
      have hs_int := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
      have hfun : (fun η ↦ ∑ i ∈ insert a s, F i η) = fun η ↦ F a η + ∑ i ∈ s, F i η := by
        ext η; rw [Finset.sum_insert ha]
      rw [hfun]
      refine ⟨ha_int.add hs_int.1, ?_⟩
      rw [integral_add ha_int hs_int.1, hs_int.2, Finset.sum_insert ha]
  have hS_clm : S.toContinuousLinearMap = ∑ i : Fin n₁,
      (SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₁ i) (β₁ i)).toContinuousLinearMap :=
    hsum_clm Finset.univ _
  have hT_clm : T.toContinuousLinearMap = ∑ j : Fin n₂,
      (SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₂ j) (β₂ j)).toContinuousLinearMap :=
    hsum_clm Finset.univ _
  have hST_clm :
      ST.toContinuousLinearMap = S.toContinuousLinearMap.comp T.toContinuousLinearMap := by
    have h1 : ST.toContinuousLinearMap =
        ∑ i : Fin n₁, ∑ j : Fin n₂,
          (SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₁ i) (β₁ i)).toContinuousLinearMap.comp
            (SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₂ j) (β₂ j)).toContinuousLinearMap := by
      dsimp only [ST]
      rw [hsum_clm Finset.univ (fun i : Fin n₁ ↦ ∑ j : Fin n₂, _)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact hsum_clm Finset.univ _
    rw [h1, hS_clm, hT_clm, hsum_comp Finset.univ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (hcomp_sum Finset.univ _ _).symm
  have hlhs : quantumFourierOfCLM hm (S.toContinuousLinearMap.comp T.toContinuousLinearMap) ξ =
      ∑ i : Fin n₁, ∑ j : Fin n₂,
        quantumFourierOfCLM hm
          ((SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₁ i) (β₁ i)).toContinuousLinearMap.comp
            (SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₂ j) (β₂ j)).toContinuousLinearMap) ξ := by
    rw [← hST_clm, quantumFourierOfCLM_def, ← quantumFourierOfTraceClass_def]
    dsimp only [ST]
    rw [quantumFourierOfTraceClass_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [quantumFourierOfTraceClass_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [quantumFourierOfTraceClass_def, ← quantumFourierOfCLM_def]
  have hrhs : twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
        (quantumFourierOfTraceClass hm S) (quantumFourierOfTraceClass hm T) ξ =
      ∑ i : Fin n₁, ∑ j : Fin n₂,
        twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
          (quantumFourierOfTraceClass hm (SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₁ i) (β₁ i)))
          (quantumFourierOfTraceClass hm (SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₂ j) (β₂ j)))
          ξ := by
    rw [twistedConvolution_apply]
    have hsum_pt : (fun η : PontryaginDual G ↦
          quantumFourierOfTraceClass hm S (ξ * η⁻¹) * quantumFourierOfTraceClass hm T η *
            (hm.dualCocycle (ξ * η⁻¹) η : ℂ)) =
        fun η ↦ ∑ i : Fin n₁, ∑ j : Fin n₂,
          quantumFourierOfTraceClass hm
              (SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₁ i) (β₁ i)) (ξ * η⁻¹) *
            quantumFourierOfTraceClass hm
              (SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₂ j) (β₂ j)) η *
            (hm.dualCocycle (ξ * η⁻¹) η : ℂ) := by
      ext η
      dsimp only [S, T]
      rw [quantumFourierOfTraceClass_sum, quantumFourierOfTraceClass_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
    have h_inner_int : ∀ i : Fin n₁,
        Integrable (fun η ↦ ∑ j : Fin n₂,
          quantumFourierOfTraceClass hm
              (SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₁ i) (β₁ i)) (ξ * η⁻¹) *
            quantumFourierOfTraceClass hm
              (SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₂ j) (β₂ j)) η *
            (hm.dualCocycle (ξ * η⁻¹) η : ℂ)) (hm.plancherelMeasure hirr hsq) ∧
          ∫ η, (∑ j : Fin n₂,
            quantumFourierOfTraceClass hm
                (SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₁ i) (β₁ i)) (ξ * η⁻¹) *
              quantumFourierOfTraceClass hm
                (SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₂ j) (β₂ j)) η *
              (hm.dualCocycle (ξ * η⁻¹) η : ℂ)) ∂(hm.plancherelMeasure hirr hsq) =
            ∑ j : Fin n₂,
              twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
                (quantumFourierOfTraceClass hm
                  (SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₁ i) (β₁ i)))
                (quantumFourierOfTraceClass hm
                  (SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₂ j) (β₂ j))) ξ := fun i ↦ by
      have h := hint_sum Finset.univ
        (fun j η ↦
          quantumFourierOfTraceClass hm
              (SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₁ i) (β₁ i)) (ξ * η⁻¹) *
            quantumFourierOfTraceClass hm
              (SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₂ j) (β₂ j)) η *
            (hm.dualCocycle (ξ * η⁻¹) η : ℂ))
        fun j _ ↦ integrable_twistedConvolution_traceClass hm hirr hsq _ _ ξ
      exact ⟨h.1, by simpa only [twistedConvolution_apply] using h.2⟩
    rw [hsum_pt, (hint_sum Finset.univ _ fun i _ ↦ (h_inner_int i).1).2]
    refine Finset.sum_congr rfl fun i _ ↦ (h_inner_int i).2
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact quantumFourierOfCLM_rankOne_comp_rankOne hm hirr hsq (α₁ i) (β₁ i) (α₂ j) (β₂ j) ξ

/-- **Quantum Fourier Product Formula** (Fulsche and Galke, *J. Fourier Anal. Appl.* **31** (2025),
paper 13, Cor. 6.24): for every pair of trace-class operators `S T : SchattenEnd ℂ H 1 le_rfl` and
every `ξ : PontryaginDual G`,
`quantumFourierOfCLM hm (S.toContinuousLinearMap.comp T.toContinuousLinearMap) ξ =
  twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
    (quantumFourierOfTraceClass hm S) (quantumFourierOfTraceClass hm T) ξ`. -/
theorem quantumFourierOfCLM_comp_of_mem_traceClass {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (S T : SchattenEnd ℂ H 1 le_rfl)
    (ξ : PontryaginDual G) :
    quantumFourierOfCLM hm (S.toContinuousLinearMap.comp T.toContinuousLinearMap) ξ =
      twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
        (quantumFourierOfTraceClass hm S) (quantumFourierOfTraceClass hm T) ξ := by
  let diff (A B : SchattenEnd ℂ H 1 le_rfl) : ℂ :=
    quantumFourierOfCLM hm (A.toContinuousLinearMap.comp B.toContinuousLinearMap) ξ -
      twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
        (quantumFourierOfTraceClass hm A) (quantumFourierOfTraceClass hm B) ξ
  have hdiff_bound : ∀ A B : SchattenEnd ℂ H 1 le_rfl, ‖diff A B‖ ≤ 2 * (‖A‖ * ‖B‖) := by
    intro A B
    dsimp only [diff]
    let AB : SchattenEnd ℂ H 1 le_rfl :=
      ⟨A.toContinuousLinearMap.comp B.toContinuousLinearMap, comp_schatten_one⟩
    have hlhs_le :
        ‖quantumFourierOfCLM hm (A.toContinuousLinearMap.comp B.toContinuousLinearMap) ξ‖ ≤
          ‖A‖ * ‖B‖ := by
      have h1 : quantumFourierOfCLM hm (A.toContinuousLinearMap.comp B.toContinuousLinearMap) ξ =
          quantumFourierOfTraceClass hm AB ξ := by
        rw [quantumFourierOfCLM_def, quantumFourierOfTraceClass_def]
      rw [h1]
      exact (norm_quantumFourierOfTraceClass_le hm AB ξ).trans (norm_comp_schatten_one_le A B)
    have hrhs_le :
        ‖twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
            (quantumFourierOfTraceClass hm A) (quantumFourierOfTraceClass hm B) ξ‖ ≤
          ‖A‖ * ‖B‖ :=
      norm_twistedConvolution_traceClass_le hm hirr hsq A B ξ
    linarith [norm_sub_le
      (quantumFourierOfCLM hm (A.toContinuousLinearMap.comp B.toContinuousLinearMap) ξ)
      (twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
        (quantumFourierOfTraceClass hm A) (quantumFourierOfTraceClass hm B) ξ)]
  have hdiff_split : ∀ (S₁ S₂ T₁ T₂ : SchattenEnd ℂ H 1 le_rfl),
      diff S₁ T₁ - diff S₂ T₂ = diff (S₁ - S₂) T₁ + diff S₂ (T₁ - T₂) := by
    intro S₁ S₂ T₁ T₂
    let P₁₁ : SchattenEnd ℂ H 1 le_rfl := ⟨S₁.toContinuousLinearMap.comp T₁.toContinuousLinearMap,
      comp_schatten_one⟩
    let P₂₂ : SchattenEnd ℂ H 1 le_rfl := ⟨S₂.toContinuousLinearMap.comp T₂.toContinuousLinearMap,
      comp_schatten_one⟩
    let P₁₂ : SchattenEnd ℂ H 1 le_rfl :=
      ⟨(S₁ - S₂).toContinuousLinearMap.comp T₁.toContinuousLinearMap, comp_schatten_one⟩
    let P₂₁ : SchattenEnd ℂ H 1 le_rfl :=
      ⟨S₂.toContinuousLinearMap.comp (T₁ - T₂).toContinuousLinearMap, comp_schatten_one⟩
    have hP_eq : P₁₁ - P₂₂ = P₁₂ + P₂₁ :=
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_injective <| by
        simp [P₁₁, P₂₂, P₁₂, P₂₁, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub,
          TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add]
    have hqf_split :
        quantumFourierOfCLM hm (S₁.toContinuousLinearMap.comp T₁.toContinuousLinearMap) ξ -
            quantumFourierOfCLM hm (S₂.toContinuousLinearMap.comp T₂.toContinuousLinearMap) ξ =
          quantumFourierOfCLM hm ((S₁ - S₂).toContinuousLinearMap.comp T₁.toContinuousLinearMap) ξ +
            quantumFourierOfCLM hm
              (S₂.toContinuousLinearMap.comp (T₁ - T₂).toContinuousLinearMap) ξ := by
      rw [show S₁.toContinuousLinearMap.comp T₁.toContinuousLinearMap = P₁₁.toContinuousLinearMap
            from rfl,
        show S₂.toContinuousLinearMap.comp T₂.toContinuousLinearMap = P₂₂.toContinuousLinearMap
          from rfl,
        show (S₁ - S₂).toContinuousLinearMap.comp T₁.toContinuousLinearMap =
          P₁₂.toContinuousLinearMap from rfl,
        show S₂.toContinuousLinearMap.comp (T₁ - T₂).toContinuousLinearMap =
          P₂₁.toContinuousLinearMap from rfl,
        quantumFourierOfCLM_def, quantumFourierOfCLM_def,
        quantumFourierOfCLM_def, quantumFourierOfCLM_def,
        ← quantumFourierOfTraceClass_def, ← quantumFourierOfTraceClass_def,
        ← quantumFourierOfTraceClass_def, ← quantumFourierOfTraceClass_def,
        ← quantumFourierOfTraceClass_sub, hP_eq, quantumFourierOfTraceClass_add]
    have htc_left : ∀ (A₁ A₂ B : SchattenEnd ℂ H 1 le_rfl),
        twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
            (quantumFourierOfTraceClass hm (A₁ - A₂)) (quantumFourierOfTraceClass hm B) ξ =
          twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
              (quantumFourierOfTraceClass hm A₁) (quantumFourierOfTraceClass hm B) ξ -
            twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
              (quantumFourierOfTraceClass hm A₂) (quantumFourierOfTraceClass hm B) ξ := by
      intro A₁ A₂ B
      simp only [twistedConvolution_apply]
      rw [← integral_sub (integrable_twistedConvolution_traceClass hm hirr hsq A₁ B ξ)
        (integrable_twistedConvolution_traceClass hm hirr hsq A₂ B ξ)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
      dsimp only
      rw [quantumFourierOfTraceClass_sub]
      ring
    have htc_right : ∀ (A B₁ B₂ : SchattenEnd ℂ H 1 le_rfl),
        twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
            (quantumFourierOfTraceClass hm A) (quantumFourierOfTraceClass hm (B₁ - B₂)) ξ =
          twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
              (quantumFourierOfTraceClass hm A) (quantumFourierOfTraceClass hm B₁) ξ -
            twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
              (quantumFourierOfTraceClass hm A) (quantumFourierOfTraceClass hm B₂) ξ := by
      intro A B₁ B₂
      simp only [twistedConvolution_apply]
      rw [← integral_sub (integrable_twistedConvolution_traceClass hm hirr hsq A B₁ ξ)
        (integrable_twistedConvolution_traceClass hm hirr hsq A B₂ ξ)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
      dsimp only
      rw [quantumFourierOfTraceClass_sub]
      ring
    have htc_split :
        twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
            (quantumFourierOfTraceClass hm S₁) (quantumFourierOfTraceClass hm T₁) ξ -
          twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
            (quantumFourierOfTraceClass hm S₂) (quantumFourierOfTraceClass hm T₂) ξ =
          twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
              (quantumFourierOfTraceClass hm (S₁ - S₂)) (quantumFourierOfTraceClass hm T₁) ξ +
            twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
              (quantumFourierOfTraceClass hm S₂) (quantumFourierOfTraceClass hm (T₁ - T₂)) ξ := by
      rw [htc_left, htc_right]
      ring
    dsimp only [diff]
    linear_combination hqf_split - htc_split
  have hnorm_zero : ‖diff S T‖ ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let M₁ : ℝ := 2 * (‖T‖ + 1)
    have hM₁ : 0 < M₁ := by positivity
    obtain ⟨n₁, α₁, β₁, hS_lt⟩ :=
      exists_finset_sum_rankOne_norm_sub_lt S (div_pos (div_pos hε two_pos) hM₁)
    let S' : SchattenEnd ℂ H 1 le_rfl :=
      ∑ i : Fin n₁, SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₁ i) (β₁ i)
    let M₂ : ℝ := 2 * (‖S'‖ + 1)
    have hM₂ : 0 < M₂ := by positivity
    obtain ⟨n₂, α₂, β₂, hT_lt⟩ :=
      exists_finset_sum_rankOne_norm_sub_lt T (div_pos (div_pos hε two_pos) hM₂)
    let T' : SchattenEnd ℂ H 1 le_rfl :=
      ∑ j : Fin n₂, SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₂ j) (β₂ j)
    have hS'T'_zero : diff S' T' = 0 :=
      sub_eq_zero.mpr (quantumFourierOfCLM_comp_finset_sum_rankOne hm hirr hsq n₁ n₂ α₁ β₁ α₂ β₂ ξ)
    have h_eq : diff S T = diff (S - S') T + diff S' (T - T') := by
      simpa [hS'T'_zero] using hdiff_split S S' T T'
    have h1 : ‖diff (S - S') T‖ ≤ ε / 2 := by
      refine (hdiff_bound (S - S') T).trans ?_
      have hS_le : ‖S - S'‖ ≤ ε / 2 / M₁ := hS_lt.le
      have hT_le : ‖T‖ ≤ ‖T‖ + 1 := by linarith
      calc
        2 * (‖S - S'‖ * ‖T‖) ≤ 2 * (ε / 2 / M₁ * (‖T‖ + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hS_le hT_le (norm_nonneg T) (by positivity))
            two_pos.le
        _ = ε / 2 := by dsimp [M₁]; field_simp
    have h2 : ‖diff S' (T - T')‖ ≤ ε / 2 := by
      refine (hdiff_bound S' (T - T')).trans ?_
      have hT_le : ‖T - T'‖ ≤ ε / 2 / M₂ := hT_lt.le
      have hS'_le : ‖S'‖ ≤ ‖S'‖ + 1 := by linarith
      calc
        2 * (‖S'‖ * ‖T - T'‖) ≤ 2 * ((‖S'‖ + 1) * (ε / 2 / M₂)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hS'_le hT_le (norm_nonneg _) (by positivity))
            two_pos.le
        _ = ε / 2 := by dsimp [M₂]; field_simp
    rw [h_eq]
    exact (norm_add_le _ _).trans (by linarith)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hnorm_zero (norm_nonneg _)))

/-- **Quantum Fourier Product Formula** for trace-class operators bundled in `SchattenEnd`: if
`ST.toContinuousLinearMap = S.toContinuousLinearMap.comp T.toContinuousLinearMap`, then
`quantumFourierOfTraceClass hm ST ξ = twistedConvolution (hm.plancherelMeasure hirr hsq)
hm.dualCocycle (quantumFourierOfTraceClass hm S) (quantumFourierOfTraceClass hm T) ξ`. -/
theorem quantumFourierOfTraceClass_comp {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {S T ST : SchattenEnd ℂ H 1 le_rfl}
    (hST : ST.toContinuousLinearMap = S.toContinuousLinearMap.comp T.toContinuousLinearMap)
    (ξ : PontryaginDual G) :
    quantumFourierOfTraceClass hm ST ξ =
      twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
        (quantumFourierOfTraceClass hm S) (quantumFourierOfTraceClass hm T) ξ := by
  rw [quantumFourierOfTraceClass_def, hST, ← quantumFourierOfCLM_def]
  exact quantumFourierOfCLM_comp_of_mem_traceClass hm hirr hsq S T ξ

end TwistedConvolutionTraceClass

/-! ### Haar Inversion Invariance and $L^1$–Plancherel Compatibility -/

section Compatibility

/-- Every regular Haar measure on a locally compact abelian topological group is
inversion-invariant. -/
theorem isInvInvariant_of_isHaarMeasure_of_regular {K : Type*} [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (ν : Measure K) [ν.IsHaarMeasure] [ν.Regular] : ν.IsInvInvariant := by
  refine ⟨?_⟩
  have houter_inv : ν.inv.OuterRegular := Measure.OuterRegular.map (Homeomorph.inv K) ν
  exact Measure.OuterRegular.ext_isOpen (fun U hU ↦ by
    rw [Measure.inv_apply]
    exact measure_inv_eq_of_isOpen ν hU)

section PlancherelCompat

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace.SeparableSpace H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}

/-- Trace-inner-product identity for `quantumFourierPlancherel` on `S_2(H)`:
`⟪quantumFourierPlancherel hm hirr hsq A, quantumFourierPlancherel hm hirr hsq B⟫_ℂ =
  ((ContinuousLinearMap.adjoint A.toContinuousLinearMap).comp
    B.toContinuousLinearMap).operatorTrace`. -/
theorem inner_quantumFourierPlancherel_eq_operatorTrace {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (A B : SchattenEnd ℂ H 2 one_le_two) :
    ⟪quantumFourierPlancherel hm hirr hsq A, quantumFourierPlancherel hm hirr hsq B⟫_ℂ =
      ((ContinuousLinearMap.adjoint A.toContinuousLinearMap).comp
        B.toContinuousLinearMap).operatorTrace := by
  let Q := quantumFourierPlancherel hm hirr hsq
  have hn : ∀ z : Lp ℂ 2 (hm.plancherelMeasure hirr hsq), ((‖z‖ : ℂ) ^ 2) = ⟪z, z⟫_ℂ := fun z ↦ by
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
  have hpolQ : 4 * ⟪Q A, Q B⟫_ℂ = ((‖Q B + Q A‖ : ℂ) ^ 2 - (‖Q B - Q A‖ : ℂ) ^ 2 -
      Complex.I * (‖Q B - Complex.I • Q A‖ : ℂ) ^ 2 +
      Complex.I * (‖Q B + Complex.I • Q A‖ : ℂ) ^ 2) := by
    rw [hn, hn, hn, hn]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, Complex.conj_I]
    linear_combination 2 * (⟪Q A, Q B⟫_ℂ - ⟪Q B, Q A⟫_ℂ) * Complex.I_sq
  have hnorm_hs : ∀ X : SchattenEnd ℂ H 2 one_le_two,
      ‖Q X‖ = X.toContinuousLinearMap.hilbertSchmidtNorm := fun X ↦
    (Q.norm_map X).trans (SchattenSpace.norm_two_eq_hilbertSchmidtNorm X)
  rw [← map_add, ← map_sub, ← map_smul, ← map_sub, ← map_add,
    hnorm_hs, hnorm_hs, hnorm_hs, hnorm_hs,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul] at hpolQ
  rw [ContinuousLinearMap.operatorTrace_adjoint_comp]
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0)
    (hpolQ.trans (ContinuousLinearMap.four_mul_hilbertSchmidtInner
      ((TauCeti.mem_schatten_two_iff_isHilbertSchmidt A.toContinuousLinearMap).mp
        A.mem_finiteSubmodule)
      ((TauCeti.mem_schatten_two_iff_isHilbertSchmidt B.toContinuousLinearMap).mp
        B.mem_finiteSubmodule)).symm)

omit [TopologicalSpace.SeparableSpace H] in
/-- Integrability of the adjoint dual symbol
`ξ ↦ star (φ ξ⁻¹) * star (hm.dualCocycle ξ⁻¹ ξ : ℂ)`. -/
theorem integrable_adjoint_symbol {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {φ : PontryaginDual G → ℂ}
    (hφ : Integrable φ (hm.plancherelMeasure hirr hsq)) :
    Integrable (fun ξ : PontryaginDual G ↦
        star (φ ξ⁻¹) * star (hm.dualCocycle ξ⁻¹ ξ : ℂ))
      (hm.plancherelMeasure hirr hsq) := by
  let ν := hm.plancherelMeasure hirr hsq
  have : ν.Regular := hm.regular_plancherelMeasure hirr hsq
  have : ν.IsInvInvariant := isInvInvariant_of_isHaarMeasure_of_regular ν
  have hinv_star : Integrable (fun ξ : PontryaginDual G ↦ star (φ ξ⁻¹)) ν :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hφ.comp_inv
  have hcoc_cont : Continuous fun ξ : PontryaginDual G ↦ star (hm.dualCocycle ξ⁻¹ ξ : ℂ) :=
    continuous_star.comp (continuous_subtype_val.comp
      (hm.continuous_uncurry_dualCocycle.comp (continuous_inv.prodMk continuous_id)))
  refine hinv_star.norm.mono'
    (hinv_star.aestronglyMeasurable.mul hcoc_cont.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  simp only [norm_mul, norm_star, Circle.norm_coe, mul_one, le_rfl]

/-- Adjoint of `invQuantumFourier` under regular Haar measure:
`(invQuantumFourier hm hirr hsq φ hφ).adjoint = invQuantumFourier hm hirr hsq φ_adj hφ_adj`
where `φ_adj ξ = star (φ ξ⁻¹) * star (hm.dualCocycle ξ⁻¹ ξ : ℂ)`. -/
theorem adjoint_invQuantumFourier {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {φ : PontryaginDual G → ℂ}
    (hφ : Integrable φ (hm.plancherelMeasure hirr hsq))
    (hφ_adj : Integrable (fun ξ : PontryaginDual G ↦
        star (φ ξ⁻¹) * star (hm.dualCocycle ξ⁻¹ ξ : ℂ)) (hm.plancherelMeasure hirr hsq) :=
      integrable_adjoint_symbol hm hirr hsq hφ) :
    ContinuousLinearMap.adjoint (invQuantumFourier hm hirr hsq φ hφ) =
      invQuantumFourier hm hirr hsq
        (fun ξ : PontryaginDual G ↦ star (φ ξ⁻¹) * star (hm.dualCocycle ξ⁻¹ ξ : ℂ)) hφ_adj := by
  let ν := hm.plancherelMeasure hirr hsq
  have : ν.Regular := hm.regular_plancherelMeasure hirr hsq
  have : ν.IsInvInvariant := isInvInvariant_of_isHaarMeasure_of_regular ν
  ext v
  refine ext_inner_left ℂ fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right,
    inner_invQuantumFourier_left hm hirr hsq hφ w v,
    inner_invQuantumFourier_right hm hirr hsq hφ_adj w v]
  have hpt : (fun ξ : PontryaginDual G ↦ star (φ ξ) * ⟪hm.dualOp ξ w, v⟫_ℂ) =
      fun ξ ↦ star (φ ξ) * star (hm.dualCocycle ξ ξ⁻¹ : ℂ) * ⟪w, hm.dualOp ξ⁻¹ v⟫_ℂ := by
    ext ξ
    rw [← ContinuousLinearMap.adjoint_inner_right (hm.dualOp ξ) w v]
    change star (φ ξ) * ⟪w, (star (hm.dualOp ξ)) v⟫_ℂ = _
    rw [hm.star_dualOp_eq_inv ξ, smul_apply, inner_smul_right, mul_assoc]
  rw [hpt, ← integral_inv_eq_self (μ := ν)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  simp only [inv_inv]

end PlancherelCompat

section AEEqPlancherel

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace.SeparableSpace H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
private lemma memLp_two_of_bdd {ν : Measure (PontryaginDual G)} {φ : PontryaginDual G → ℂ}
    (hφ_int : Integrable φ ν) {C : ℝ} (hφ_bd : ∀ ξ, ‖φ ξ‖ ≤ C) : MemLp φ 2 ν := by
  refine (memLp_two_iff_integrable_sq_norm hφ_int.aestronglyMeasurable).mpr <|
    (hφ_int.norm.const_mul C).mono' (hφ_int.aestronglyMeasurable.norm.pow 2)
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hφ_bd ξ) (norm_nonneg _)

omit [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace.SeparableSpace H] in
private lemma integrable_compact_mul_dualCocycle {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) {ν : Measure (PontryaginDual G)}
    [IsFiniteMeasureOnCompacts ν] {φ g : PontryaginDual G → ℂ}
    (hφc : Continuous φ) (hφs : HasCompactSupport φ) (hg : Integrable g ν ∨ MemLp g 2 ν) :
    Integrable (fun η : PontryaginDual G ↦ φ η⁻¹ * g η * (hm.dualCocycle η⁻¹ η : ℂ)) ν := by
  have hφinv_c : Continuous fun η : PontryaginDual G ↦ φ η⁻¹ := hφc.comp continuous_inv
  have hφinv_s : HasCompactSupport fun η : PontryaginDual G ↦ φ η⁻¹ :=
    hφs.comp_homeomorph (Homeomorph.inv (PontryaginDual G))
  obtain ⟨M, hM⟩ := hφinv_c.bounded_above_of_compact_support hφinv_s
  have hcoc_c : Continuous fun η : PontryaginDual G ↦ (hm.dualCocycle η⁻¹ η : ℂ) :=
    continuous_subtype_val.comp
      (hm.continuous_uncurry_dualCocycle.comp (continuous_inv.prodMk continuous_id))
  rcases hg with hg1 | hg2
  · refine (hg1.norm.const_mul (max M 0)).mono'
      ((hφinv_c.aestronglyMeasurable.mul hg1.aestronglyMeasurable).mul
        hcoc_c.aestronglyMeasurable) (Filter.Eventually.of_forall fun η ↦ ?_)
    rw [norm_mul, norm_mul, Circle.norm_coe, mul_one]
    exact mul_le_mul_of_nonneg_right ((hM η).trans (le_max_left _ _)) (norm_nonneg _)
  · have hφm_int : Integrable (fun η : PontryaginDual G ↦ φ η⁻¹ * (hm.dualCocycle η⁻¹ η : ℂ)) ν :=
      (hφinv_c.integrable_of_hasCompactSupport hφinv_s).norm.mono'
        (hφinv_c.aestronglyMeasurable.mul hcoc_c.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun _ ↦ by simp)
    have hφm_2 : MemLp (fun η : PontryaginDual G ↦ φ η⁻¹ * (hm.dualCocycle η⁻¹ η : ℂ)) 2 ν :=
      memLp_two_of_bdd hφm_int fun η ↦ by
        rw [norm_mul, Circle.norm_coe, mul_one]; exact (hM η).trans (le_max_left M 0)
    exact (hφm_2.integrable_mul hg2).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; ring)

/-- **Uniqueness of Fourier symbols across $L^1(\nu_U)$ and $S_2(H)$**: if
`T : SchattenEnd ℂ H 2 one_le_two` and `ψ : Lp ℂ 1 (hm.plancherelMeasure hirr hsq)` satisfy
`invQuantumFourierL1 hm hirr hsq ψ = T.toContinuousLinearMap`, then `(ψ : PontryaginDual G → ℂ)`
agrees `ν_U`-almost everywhere with
`(quantumFourierPlancherel hm hirr hsq T : PontryaginDual G → ℂ)`. -/
theorem ae_eq_quantumFourierPlancherel_of_invQuantumFourierL1_eq
    {hU : IsContUnitaryProjectiveRep U m} (hm : hU.IsHeisenbergMultiplier)
    (hirr : IsTopIrreducible U) (hsq : IsSquareIntegrableProjRep U μ)
    (T : SchattenEnd ℂ H 2 one_le_two) {ψ : Lp ℂ 1 (hm.plancherelMeasure hirr hsq)}
    (hEq : invQuantumFourierL1 hm hirr hsq ψ = T.toContinuousLinearMap) :
    (ψ : PontryaginDual G → ℂ) =ᵐ[hm.plancherelMeasure hirr hsq]
      (quantumFourierPlancherel hm hirr hsq T : PontryaginDual G → ℂ) := by
  have : SecondCountableTopology (PontryaginDual G) :=
    hm.symplecticEquiv.symm.isInducing.secondCountableTopology
  let ν := hm.plancherelMeasure hirr hsq
  have : ν.Regular := hm.regular_plancherelMeasure hirr hsq
  have : ν.IsMulRightInvariant := IsMulLeftInvariant.isMulRightInvariant
  let fLp : Lp ℂ 2 ν := quantumFourierPlancherel hm hirr hsq T
  have h_test : ∀ (φ : PontryaginDual G → ℂ), Continuous φ → HasCompactSupport φ →
      ∫ η : PontryaginDual G, φ η⁻¹ * (ψ : PontryaginDual G → ℂ) η *
          (hm.dualCocycle η⁻¹ η : ℂ) ∂ν =
        ∫ η : PontryaginDual G, φ η⁻¹ * (fLp : PontryaginDual G → ℂ) η *
          (hm.dualCocycle η⁻¹ η : ℂ) ∂ν := fun φ hφc hφs ↦ by
    obtain ⟨C, hC⟩ := hφc.bounded_above_of_compact_support hφs
    have hφ_bd : ∀ ξ, ‖φ ξ‖ ≤ max C 0 := fun ξ ↦ (hC ξ).trans (le_max_left _ _)
    have hφ_int : Integrable φ ν := hφc.integrable_of_hasCompactSupport hφs
    have hφ2 : MemLp φ 2 ν := memLp_two_of_bdd hφ_int hφ_bd
    let S : SchattenEnd ℂ H 2 one_le_two := (quantumFourierPlancherel hm hirr hsq).symm (hφ2.toLp φ)
    have hS_clm : S.toContinuousLinearMap = invQuantumFourier hm hirr hsq φ hφ_int :=
      eq_invQuantumFourier_of_ae_eq hm hirr hsq S hφ_int
        (((quantumFourierPlancherel hm hirr hsq).apply_symm_apply (hφ2.toLp φ)).symm ▸
          hφ2.coeFn_toLp)
    let convψ : PontryaginDual G → ℂ :=
      twistedConvolution ν hm.dualCocycle φ (ψ : PontryaginDual G → ℂ)
    have hconvψ_int : Integrable convψ ν :=
      integrable_twistedConvolution hm.continuous_uncurry_dualCocycle hφ_int
        (L1.integrable_coeFn ψ)
    have hconvψ_2 : MemLp convψ 2 ν := memLp_two_of_bdd hconvψ_int (C := max C 0 * ‖ψ‖) fun ξ ↦ by
      refine (norm_twistedConvolution_le ν hm.dualCocycle φ _ ξ).trans ?_
      rw [L1.norm_eq_integral_norm, ← integral_const_mul]
      exact integral_mono (((L1.integrable_coeFn ψ).norm.const_mul (max C 0)).mono'
        (((hφc.comp (continuous_const.mul continuous_inv)).norm.aestronglyMeasurable).mul
          (Lp.aestronglyMeasurable ψ).norm)
        (Filter.Eventually.of_forall fun η ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_right (hφ_bd (ξ * η⁻¹)) (norm_nonneg _)))
        ((L1.integrable_coeFn ψ).norm.const_mul (max C 0))
        fun η ↦ mul_le_mul_of_nonneg_right (hφ_bd (ξ * η⁻¹)) (norm_nonneg _)
    have hST_mem : S.toContinuousLinearMap.comp T.toContinuousLinearMap ∈
        ((TauCeti.OperatorIdealFamily.schatten ℂ 1 le_rfl).operatorGauge H H).finiteSubmodule :=
      TauCeti.OperatorIdealFamily.comp_mem_finiteSubmodule_schatten
        one_le_two one_le_two le_rfl (by norm_num) S.mem_finiteSubmodule T.mem_finiteSubmodule
    let ST₁ : SchattenEnd ℂ H 1 le_rfl :=
      ⟨S.toContinuousLinearMap.comp T.toContinuousLinearMap, hST_mem⟩
    let ST₂ : SchattenEnd ℂ H 2 one_le_two := ST₁.ofLe one_le_two one_le_two
    have hST₂_eq : ST₂ = (quantumFourierPlancherel hm hirr hsq).symm (hconvψ_2.toLp convψ) := by
      apply TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_injective
      have hR : ((quantumFourierPlancherel hm hirr hsq).symm
          (hconvψ_2.toLp convψ)).toContinuousLinearMap =
          invQuantumFourier hm hirr hsq convψ hconvψ_int :=
        eq_invQuantumFourier_of_ae_eq hm hirr hsq _ hconvψ_int
          (((quantumFourierPlancherel hm hirr hsq).apply_symm_apply (hconvψ_2.toLp convψ)).symm ▸
            hconvψ_2.coeFn_toLp)
      rw [hR, TauCeti.SchattenSpace.toContinuousLinearMap_ofLe]
      change S.toContinuousLinearMap.comp T.toContinuousLinearMap = _
      rw [hS_clm, ← hEq, invQuantumFourierL1_apply,
        ← invQuantumFourier_twistedConvolution hm hirr hsq hφ_int (L1.integrable_coeFn ψ)
          hconvψ_int]
    have hae1 : (quantumFourierPlancherel hm hirr hsq ST₂ : PontryaginDual G → ℂ) =ᵐ[ν] convψ := by
      rw [hST₂_eq, (quantumFourierPlancherel hm hirr hsq).apply_symm_apply]
      exact hconvψ_2.coeFn_toLp
    have hconvψ_cont : Continuous convψ := by
      dsimp only [convψ]
      rw [twistedConvolution_def]
      refine continuous_of_dominated
        (fun ξ ↦ ((hφc.comp (continuous_const.mul continuous_inv)).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable ψ)).mul (continuous_subtype_val.comp
            (hm.continuous_uncurry_dualCocycle.comp
              ((continuous_const.mul continuous_inv).prodMk continuous_id))).aestronglyMeasurable)
        (fun ξ ↦ Filter.Eventually.of_forall fun η ↦ by
          rw [norm_mul, norm_mul, Circle.norm_coe, mul_one]
          exact mul_le_mul_of_nonneg_right (hφ_bd (ξ * η⁻¹)) (norm_nonneg _))
        ((L1.integrable_coeFn ψ).norm.const_mul (max C 0))
        (Filter.Eventually.of_forall fun η ↦ ?_)
      have h1 : Continuous fun ξ : PontryaginDual G ↦ φ (ξ * η⁻¹) * (ψ : PontryaginDual G → ℂ) η :=
        (hφc.comp (continuous_id.mul continuous_const)).mul continuous_const
      have h2 : Continuous fun ξ : PontryaginDual G ↦ (hm.dualCocycle (ξ * η⁻¹) η : ℂ) :=
        continuous_subtype_val.comp (hm.continuous_uncurry_dualCocycle.comp
          ((continuous_id.mul continuous_const).prodMk continuous_const))
      exact h1.mul h2
    have h_ae_cont := hae1.symm.trans (quantumFourierPlancherel_ofLe_ae_eq hm hirr hsq ST₁)
    have h0 := congrFun (Measure.eq_of_ae_eq h_ae_cont hconvψ_cont
      (continuous_quantumFourierOfTraceClass hm ST₁)) 1
    let φ_adj : PontryaginDual G → ℂ :=
      fun ζ ↦ star (φ ζ⁻¹) * star (hm.dualCocycle ζ⁻¹ ζ : ℂ)
    have hφ_adj_int : Integrable φ_adj ν := integrable_adjoint_symbol hm hirr hsq hφ_int
    have hφ_adj_2 : MemLp φ_adj 2 ν := memLp_two_of_bdd hφ_adj_int (C := max C 0) fun ζ ↦ by
      dsimp only [φ_adj]
      rw [norm_mul, norm_star, norm_star, Circle.norm_coe, mul_one]
      exact hφ_bd ζ⁻¹
    let S_adj : SchattenEnd ℂ H 2 one_le_two :=
      (quantumFourierPlancherel hm hirr hsq).symm (hφ_adj_2.toLp φ_adj)
    have hS_adj_clm :
        S_adj.toContinuousLinearMap = ContinuousLinearMap.adjoint S.toContinuousLinearMap := by
      have h1 : S_adj.toContinuousLinearMap = invQuantumFourier hm hirr hsq φ_adj hφ_adj_int :=
        eq_invQuantumFourier_of_ae_eq hm hirr hsq S_adj hφ_adj_int
          (((quantumFourierPlancherel hm hirr hsq).apply_symm_apply (hφ_adj_2.toLp φ_adj)).symm ▸
            hφ_adj_2.coeFn_toLp)
      rw [h1, hS_clm, adjoint_invQuantumFourier hm hirr hsq hφ_int hφ_adj_int]
    have hQ_adj :
        (quantumFourierPlancherel hm hirr hsq S_adj : PontryaginDual G → ℂ) =ᵐ[ν] φ_adj := by
      rw [show quantumFourierPlancherel hm hirr hsq S_adj = hφ_adj_2.toLp φ_adj from
        (quantumFourierPlancherel hm hirr hsq).apply_symm_apply _]
      exact hφ_adj_2.coeFn_toLp
    have htr_rhs : quantumFourierOfTraceClass hm ST₁ 1 =
        ∫ η : PontryaginDual G, φ η⁻¹ * (fLp : PontryaginDual G → ℂ) η *
          (hm.dualCocycle η⁻¹ η : ℂ) ∂ν := by
      rw [quantumFourierOfTraceClass_def, hm.dualOp_one, star_one,
        show ST₁.toContinuousLinearMap.comp (1 : H →L[ℂ] H) = ST₁.toContinuousLinearMap from
          ContinuousLinearMap.ext fun _ ↦ rfl]
      change (S.toContinuousLinearMap.comp T.toContinuousLinearMap).operatorTrace = _
      rw [← ContinuousLinearMap.adjoint_adjoint S.toContinuousLinearMap, ← hS_adj_clm,
        ← inner_quantumFourierPlancherel_eq_operatorTrace hm hirr hsq S_adj T,
        MeasureTheory.L2.inner_def]
      refine integral_congr_ae (hQ_adj.mono fun η hη ↦ ?_)
      dsimp only [fLp]
      rw [RCLike.inner_apply, hη, ← RCLike.star_def]
      have hstar_adj : star (φ_adj η) = φ η⁻¹ * (hm.dualCocycle η⁻¹ η : ℂ) := by
        dsimp only [φ_adj]; rw [star_mul', star_star, star_star, mul_comm]
      rw [hstar_adj]; ring
    rw [htr_rhs] at h0
    simpa only [convψ, twistedConvolution_apply, one_mul] using h0
  obtain ⟨K, hKc, hKu⟩ := SigmaCompactSpace.exists_compact_covering (X := PontryaginDual G)
  have hK_ae : ∀ n : ℕ, ∀ᵐ η ∂ν, η ∈ K n →
      (ψ : PontryaginDual G → ℂ) η = (fLp : PontryaginDual G → ℂ) η := fun n ↦ by
    obtain ⟨χ, hχ1, _, hχs, -⟩ := exists_continuous_one_zero_of_isCompact (hKc n)
      isClosed_empty (Set.disjoint_empty _)
    let χC : PontryaginDual G → ℂ := fun η ↦ (χ η⁻¹ : ℂ)
    have hχCc : Continuous χC := Complex.continuous_ofReal.comp (χ.continuous.comp continuous_inv)
    have hχCs : HasCompactSupport χC :=
      (hχs.comp_homeomorph (Homeomorph.inv (PontryaginDual G))).comp_left Complex.ofReal_zero
    let h_χ : PontryaginDual G → ℂ := fun η ↦ (χ η : ℂ) * (hm.dualCocycle η⁻¹ η : ℂ) *
      ((ψ : PontryaginDual G → ℂ) η - (fLp : PontryaginDual G → ℂ) η)
    have hh_int : Integrable h_χ ν :=
      ((integrable_compact_mul_dualCocycle hm hχCc hχCs (Or.inl (L1.integrable_coeFn ψ))).sub
        (integrable_compact_mul_dualCocycle hm hχCc hχCs (Or.inr (Lp.memLp fLp)))).congr
        (Filter.Eventually.of_forall fun η ↦ by
          dsimp only [h_χ, χC, Pi.sub_apply]; rw [inv_inv]; ring)
    have hh_zero : h_χ =ᵐ[ν] 0 :=
      hh_int.ae_eq_zero_of_forall_integral_hasCompactSupport_smul_eq_zero fun u huc hus ↦ by
        let φ : PontryaginDual G → ℂ := fun ζ ↦ ((u ζ⁻¹ * χ ζ⁻¹ : ℝ) : ℂ)
        have hφc : Continuous φ := Complex.continuous_ofReal.comp
          ((huc.comp continuous_inv).mul (χ.continuous.comp continuous_inv))
        have hφs : HasCompactSupport φ :=
          (hus.mul_right.comp_homeomorph (Homeomorph.inv (PontryaginDual G))).comp_left
            Complex.ofReal_zero
        rw [show (fun η : PontryaginDual G ↦ u η • h_χ η) = fun η : PontryaginDual G ↦
            (φ η⁻¹ * (ψ : PontryaginDual G → ℂ) η * (hm.dualCocycle η⁻¹ η : ℂ)) -
              (φ η⁻¹ * (fLp : PontryaginDual G → ℂ) η * (hm.dualCocycle η⁻¹ η : ℂ)) by
          ext η; dsimp only [φ, h_χ]; rw [inv_inv, Complex.real_smul, Complex.ofReal_mul]; ring,
          integral_sub
            (integrable_compact_mul_dualCocycle hm hφc hφs (Or.inl (L1.integrable_coeFn ψ)))
            (integrable_compact_mul_dualCocycle hm hφc hφs (Or.inr (Lp.memLp fLp))),
          h_test φ hφc hφs, sub_self]
    filter_upwards [hh_zero] with η hη hηK
    dsimp only [h_χ, Pi.zero_apply] at hη
    rw [show χ η = 1 from hχ1 hηK, Complex.ofReal_one, one_mul] at hη
    exact sub_eq_zero.mp ((mul_eq_zero.mp hη).resolve_left (Circle.coe_ne_zero _))
  filter_upwards [ae_all_iff.mpr hK_ae] with η hη
  obtain ⟨n, hηn⟩ := Set.mem_iUnion.mp (hKu ▸ Set.mem_univ η)
  exact hη n hηn

end AEEqPlancherel

end Compatibility

end QuantumHarmonic
