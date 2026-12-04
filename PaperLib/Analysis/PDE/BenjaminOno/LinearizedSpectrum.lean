module

public import PaperLib.Analysis.PDE.BenjaminOno.LinearizedEigenvalues
public import PaperLib.Analysis.PDE.BenjaminOno.LinearizedOp
public import PaperLib.Analysis.Spectral.BirmanSchwinger.Threshold

import PaperLib.Analysis.IntegralEquation.Compact
import PaperLib.Analysis.UnboundedOperator.Fredholm
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Convolution
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication
import TauCeti.Analysis.Sobolev.BesselPotential.Rellich
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Product

/-!
# Complete Spectral Characterization and Coercivity of the Linearized Benjamin–Ono Operator

This module develops the complete spectral theory of the linearized Benjamin–Ono operator
`L_{0,1} = I + D - Q` (`Q(x) = 4 / (1 + x²)`) on `L²(ℝ)` and `H^{1/2}(ℝ)`:

1. **Birman–Schwinger realization and essential spectrum**: constructs the self-adjoint
   unbounded realization `BenjaminOno.freeHalfOpPMap` of `A = I + D`, its bounded inverse
   `BenjaminOno.freeHalfOpInvCLM` with Fourier symbol `(1 + 2π|ξ|)⁻¹`, the bounded potential
   factor `BenjaminOno.sqrtSolitonMulCLM` (`√Q`), Rellich compactness of `√Q (I + D)⁻¹`,
   the Birman–Schwinger pencil `BenjaminOno.linearizedPMap = A - √Q²`, and the exact essential
   spectrum `σ_ess(L_{0,1}) = [1, ∞)`.
2. **Spectral summary and coercivity**: identifies the discrete eigenvalues below `1`, proves
   coercivity of `B_{0,1}` on `{eigfunNeg, eigfunZero}ᗮ` in `H¹(ℝ)`, establishes density of `H¹(ℝ)`
   in `H^{1/2}(ℝ)`, and concludes coercivity `eigvalPos * ‖v‖_{L²}² ≤ B_{0,1}(v, v)` for all
   `v ∈ H^{1/2}(ℝ)` orthogonal to `eigfunNeg` and `eigfunZero`.

## Main declarations

* `BenjaminOno.freeHalfOpPMap`, `BenjaminOno.freeHalfOpInvCLM`, `BenjaminOno.sqrtSolitonMulCLM`,
  `BenjaminOno.linearizedPMap`, `BenjaminOno.isSelfAdjoint_linearizedPMap`,
  `BenjaminOno.pencilEssentialSpectrum_linearizedPMap`
* `BenjaminOno.not_finiteDimensional_lp_real`,
  `BenjaminOno.mem_pencilEigenvaluesBelow_linearizedPMap_one_iff`,
  `BenjaminOno.subScalar_ker_linearizedPMap_eigvalNeg`,
  `BenjaminOno.subScalar_ker_linearizedPMap_eigvalZero`,
  `BenjaminOno.subScalar_ker_linearizedPMap_eigvalPos`,
  `BenjaminOno.subScalar_ker_linearizedPMap_eigvalOne`,
  `BenjaminOno.eigvalPos_mul_norm_sq_le_linearizedForm_of_h1`,
  `BenjaminOno.denseRange_toRealFracSobolev_half`,
  `BenjaminOno.eigvalPos_mul_norm_sq_le_linearizedForm`
-/

public section
noncomputable section

namespace BenjaminOno

open Filter MeasureTheory Metric Set Submodule TauCeti TopologicalSpace WithLp
open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open scoped BesselPotentialSpace ComplexConjugate ContDiff Convolution ENNReal FourierTransform
  InnerProductSpace LinearPMap NNReal Real SchwartzMap Topology

local instance instFactOneLeTwoSpec : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private lemma restrict_top_volume_eq :
    (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ) := by
  rw [Opens.coe_top, Measure.restrict_univ]

private lemma re_compLp_ofReal_compLp (u : Lp ℝ 2 (volume : Measure ℝ)) :
    Complex.reCLM.compLp (Complex.ofRealCLM.compLp u) = u := Lp.ext <| by
  filter_upwards [Complex.reCLM.coeFn_compLp (Complex.ofRealCLM.compLp u),
    Complex.ofRealCLM.coeFn_compLp u] with x h1 h2
  rw [h1, h2, Complex.reCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_re]

private lemma eq_of_ofReal_compLp_eq {f g : Lp ℝ 2 (volume : Measure ℝ)}
    (h : Complex.ofRealCLM.compLp f = Complex.ofRealCLM.compLp g) : f = g := by
  rw [← re_compLp_ofReal_compLp f, ← re_compLp_ofReal_compLp g, h]

private lemma ofReal_compLp_eq_iff_fourier {f g : Lp ℝ 2 (volume : Measure ℝ)} :
    f = g ↔ (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp f) : ℝ → ℂ) =ᵐ[volume]
      Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp g) := by
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  exact eq_of_ofReal_compLp_eq ((Lp.fourierTransformₗᵢ ℝ ℂ).injective (Lp.ext h))

/-! ### 1. Birman–Schwinger Realization and Essential Spectrum of `L_{0,1}` -/

private def freeHalfOpCLM :
    W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  h1ValueL + fracDerivOne1D

/-- Unbounded self-adjoint realization of `A = I + D` on `L²(ℝ)` with domain `H¹(ℝ)`. -/
def freeHalfOpPMap :
    Lp ℝ 2 (volume : Measure ℝ) →ₗ.[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  (LinearMap.range ((h1ValueL.prod (h1ValueL + fracDerivOne1D) :
    W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] _) :
      W1p (volume : Measure ℝ) ⊤ 2 →ₗ[ℝ] _)).toLinearPMap

/-- Definitional formula for `BenjaminOno.freeHalfOpPMap`. -/
theorem freeHalfOpPMap_def :
    freeHalfOpPMap =
      (LinearMap.range ((h1ValueL.prod (h1ValueL + fracDerivOne1D) :
        W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] _) :
          W1p (volume : Measure ℝ) ⊤ 2 →ₗ[ℝ] _)).toLinearPMap := by
  rfl

private theorem graph_freeHalfOpPMap :
    freeHalfOpPMap.graph =
      LinearMap.range ((h1ValueL.prod (h1ValueL + fracDerivOne1D) :
        W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] _) :
          W1p (volume : Measure ℝ) ⊤ 2 →ₗ[ℝ] _) := by
  refine Submodule.toLinearPMap_graph_eq _ fun ⟨x, y⟩ ⟨u, h⟩ hx0 ↦ ?_
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hu : u = 0 := h1ValueL_injective (by rwa [map_zero])
  simp [hu]

private theorem mem_graph_freeHalfOpPMap_iff
    {p : Lp ℝ 2 (volume : Measure ℝ) × Lp ℝ 2 (volume : Measure ℝ)} :
    p ∈ freeHalfOpPMap.graph ↔
      ∃ u : W1p (volume : Measure ℝ) ⊤ 2,
        h1ValueL u = p.1 ∧ h1ValueL u + fracDerivOne1D u = p.2 := by
  rw [graph_freeHalfOpPMap, LinearMap.mem_range]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply,
    add_apply, Prod.ext_iff]

/-- Domain membership characterization for `BenjaminOno.freeHalfOpPMap`. -/
theorem mem_domain_freeHalfOpPMap_iff {f : Lp ℝ 2 (volume : Measure ℝ)} :
    f ∈ freeHalfOpPMap.domain ↔ ∃ u : W1p (volume : Measure ℝ) ⊤ 2, h1ValueL u = f := by
  rw [LinearPMap.mem_domain_iff]
  simp only [mem_graph_freeHalfOpPMap_iff]
  exact ⟨fun ⟨_, u, hu, _⟩ ↦ ⟨u, hu⟩, fun ⟨u, hu⟩ ↦ ⟨_, u, hu, rfl⟩⟩

/-- Domain of `BenjaminOno.freeHalfOpPMap` equals `LinearMap.range h1ValueL.toLinearMap`. -/
@[simp]
theorem freeHalfOpPMap_domain :
    freeHalfOpPMap.domain = LinearMap.range h1ValueL.toLinearMap := by
  ext f; exact mem_domain_freeHalfOpPMap_iff

/-- Every `h1ValueL u` (`u ∈ H¹(ℝ)`) belongs to `freeHalfOpPMap.domain`. -/
theorem h1ValueL_mem_domain_freeHalfOpPMap (u : W1p (volume : Measure ℝ) ⊤ 2) :
    h1ValueL u ∈ freeHalfOpPMap.domain :=
  mem_domain_freeHalfOpPMap_iff.mpr ⟨u, rfl⟩

/-- Application formula `freeHalfOpPMap f = h1ValueL u + fracDerivOne1D u` whenever
`h1ValueL u = f`. -/
theorem freeHalfOpPMap_apply {f : freeHalfOpPMap.domain} {u : W1p (volume : Measure ℝ) ⊤ 2}
    (h : h1ValueL u = f) :
    freeHalfOpPMap f = h1ValueL u + fracDerivOne1D u := by
  obtain ⟨v, hv, hd⟩ := mem_graph_freeHalfOpPMap_iff.mp (LinearPMap.mem_graph _ f)
  rw [← h1ValueL_injective (hv.trans h.symm)]
  exact hd.symm

theorem freeHalfOpPMap_apply_h1ValueL (u : W1p (volume : Measure ℝ) ⊤ 2) :
    freeHalfOpPMap ⟨h1ValueL u, h1ValueL_mem_domain_freeHalfOpPMap u⟩ =
      h1ValueL u + fracDerivOne1D u :=
  freeHalfOpPMap_apply rfl

/-- Uniform spectral gap `‖x‖² ≤ ⟪x, (I + D) x⟫_ℝ` on `freeHalfOpPMap.domain`. -/
theorem freeHalfOpPMap_gap (x : freeHalfOpPMap.domain) :
    1 * ‖(x : Lp ℝ 2 (volume : Measure ℝ))‖ ^ 2 ≤
      inner ℝ (x : Lp ℝ 2 (volume : Measure ℝ)) (freeHalfOpPMap x) := by
  obtain ⟨u, hu⟩ := mem_domain_freeHalfOpPMap_iff.mp x.2
  rw [freeHalfOpPMap_apply hu, ← hu, inner_add_right, real_inner_self_eq_norm_sq, one_mul,
    inner_h1ValueL_fracDerivOne1D_self]
  exact le_add_of_nonneg_right (RealFracSobolev.fracSeminormSq_nonneg _)

/-- Formal symmetry (`IsFormalAdjoint`) of `BenjaminOno.freeHalfOpPMap`. -/
theorem isFormalAdjoint_freeHalfOpPMap :
    freeHalfOpPMap.IsFormalAdjoint freeHalfOpPMap := fun x y ↦ by
  obtain ⟨u, hu⟩ := mem_domain_freeHalfOpPMap_iff.mp x.2
  obtain ⟨v, hv⟩ := mem_domain_freeHalfOpPMap_iff.mp y.2
  rw [freeHalfOpPMap_apply hu, freeHalfOpPMap_apply hv, ← hu, ← hv, inner_add_left,
    inner_add_right, inner_fracDerivOne1D_symm]

private lemma freeHalfInvSymbol_meas :
    AEStronglyMeasurable (fun ξ : ℝ ↦ (((1 + 2 * Real.pi * |ξ|)⁻¹ : ℝ) : ℂ)) volume :=
  (Complex.continuous_ofReal.comp
    ((continuous_const.add (continuous_const.mul continuous_abs)).inv₀
      fun ξ ↦ by
        have h : (0 : ℝ) < 1 + 2 * Real.pi * |ξ| := by positivity
        exact h.ne')).aestronglyMeasurable

private lemma freeHalfInvSymbol_hermitian :
    (fun ξ : ℝ ↦ (((1 + 2 * Real.pi * |-ξ|)⁻¹ : ℝ) : ℂ)) =ᵐ[volume]
      fun ξ : ℝ ↦ star (((1 + 2 * Real.pi * |ξ|)⁻¹ : ℝ) : ℂ) :=
  .of_forall fun ξ ↦ by
    simp only [abs_neg, Complex.star_def, Complex.conj_ofReal]

private lemma freeHalfInvSymbol_bound :
    ∀ᵐ ξ ∂(volume : Measure ℝ),
      ‖(((1 + 2 * Real.pi * |ξ|)⁻¹ : ℝ) : ℂ)‖ ≤
        1 * (1 + (2 * Real.pi * ξ) ^ 2) ^ (((-1 : ℤ) : ℝ) / 2) :=
  .of_forall fun ξ ↦ by
    have hpos : 0 < 1 + (2 * Real.pi * ξ) ^ 2 := by positivity
    have hden : 0 < 1 + 2 * Real.pi * |ξ| := by positivity
    rw [one_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hden.le), Int.cast_neg,
      Int.cast_one, show (-1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hpos.le,
      ← Real.sqrt_eq_rpow]
    refine inv_anti₀ (Real.sqrt_pos.mpr hpos) ?_
    rw [Real.sqrt_le_left hden.le]
    have hsq : (2 * Real.pi * ξ) ^ 2 = (2 * Real.pi * |ξ|) ^ 2 := by
      calc (2 * Real.pi * ξ) ^ 2 = (2 * Real.pi) ^ 2 * ξ ^ 2 := by ring
        _ = (2 * Real.pi) ^ 2 * |ξ| ^ 2 := by rw [sq_abs]
        _ = (2 * Real.pi * |ξ|) ^ 2 := by ring
    nlinarith [abs_nonneg ξ, Real.pi_pos]

/-- Bounded inverse `(I + D)⁻¹ : L²(ℝ) →L[ℝ] L²(ℝ)` of `freeHalfOpPMap`, constructed via the
Hermitian Fourier multiplier `(1 + 2π|ξ|)⁻¹` mapping `L²(ℝ)` into `H¹(ℝ)`. -/
def freeHalfOpInvCLM :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  h1ValueL.comp
    ((wkpFourierMultiplier (k := 0) (k' := 1) (d := -1) (by omega)
      freeHalfInvSymbol_meas freeHalfInvSymbol_hermitian zero_le_one
      freeHalfInvSymbol_bound).comp
      (castLpₗᵢ (𝕜 := ℝ) restrict_top_volume_eq).symm.toLinearIsometry.toContinuousLinearMap)

private noncomputable def freeHalfOpInvH1 :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2 :=
  (wkpFourierMultiplier (k := 0) (k' := 1) (d := -1) (by omega)
    freeHalfInvSymbol_meas freeHalfInvSymbol_hermitian zero_le_one
    freeHalfInvSymbol_bound).comp
    (castLpₗᵢ (𝕜 := ℝ) restrict_top_volume_eq).symm.toLinearIsometry.toContinuousLinearMap

private lemma freeHalfOpInvCLM_eq_h1ValueL :
    ∀ f : Lp ℝ 2 (volume : Measure ℝ), freeHalfOpInvCLM f = h1ValueL (freeHalfOpInvH1 f) :=
  fun _ ↦ rfl

private lemma wkpFourier1D_zero_cast (f : Lp ℝ 2 (volume : Measure ℝ)) :
    wkpFourier1D 0 ((castLpₗᵢ (𝕜 := ℝ) restrict_top_volume_eq).symm f) =
      Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp f) := by
  rw [wkpFourier1D_def, wkpValue1D_def]
  congr 2
  rw [Wkp.value_zero]
  exact (castLpₗᵢ (𝕜 := ℝ) restrict_top_volume_eq).apply_symm_apply f

private lemma wkpFourier1D_one_eq (u : Wkp (volume : Measure ℝ) ⊤ 2 1) :
    wkpFourier1D 1 u =
      Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (h1ValueL u)) := by
  have h : wkpValue1D 1 u = h1ValueL u := (h1ValueL_eq_wkpValue1D_one u).symm
  rw [wkpFourier1D_def, h]

private lemma toRealFracSobolevOne_fourierLp_eq (u : W1p (volume : Measure ℝ) ⊤ 2) :
    (W1p.toRealFracSobolevOne u).fourierLp =
      Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (h1ValueL u)) := by
  rw [RealFracSobolev.fourierLp_def]
  congr 2
  exact Lp.ext (.of_forall fun x ↦
    (W1p.toLp_toRealFracSobolevOne_apply u x).trans (coeFn_h1ValueL u x).symm)

/-- Fourier-side multiplier formula for `(I + D)⁻¹` on `L²(ℝ)`. -/
theorem fourier_freeHalfOpInvCLM_ae (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (freeHalfOpInvCLM f)) : ℝ → ℂ)
      =ᵐ[volume] fun ξ : ℝ ↦
        (((1 + 2 * Real.pi * |ξ|)⁻¹ : ℝ) : ℂ) *
          (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp f)) ξ := by
  rw [freeHalfOpInvCLM_eq_h1ValueL]
  have hmul := wkpFourier1D_wkpFourierMultiplier_ae (k := 0) (k' := 1) (d := -1) (by omega)
    freeHalfInvSymbol_meas freeHalfInvSymbol_hermitian zero_le_one freeHalfInvSymbol_bound
    ((castLpₗᵢ (𝕜 := ℝ) restrict_top_volume_eq).symm f)
  have hwkp : Lp.fourierTransformₗᵢ ℝ ℂ
      (Complex.ofRealCLM.compLp (h1ValueL (freeHalfOpInvH1 f))) =
      wkpFourier1D 1 (freeHalfOpInvH1 f) :=
    (wkpFourier1D_one_eq (freeHalfOpInvH1 f)).symm
  rw [hwkp]
  filter_upwards [hmul] with ξ hξ
  have hcast : ((wkpFourier1D 1 (freeHalfOpInvH1 f) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ =
      (((1 + 2 * Real.pi * |ξ|)⁻¹ : ℝ) : ℂ) *
        ((wkpFourier1D 0 ((castLpₗᵢ (𝕜 := ℝ) restrict_top_volume_eq).symm f) :
          Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ := hξ
  rw [hcast, wkpFourier1D_zero_cast]

/-- `freeHalfOpInvCLM y` lies in `freeHalfOpPMap.domain` for every `y ∈ L²(ℝ)`. -/
theorem freeHalfOpInvCLM_mem_domain (y : Lp ℝ 2 (volume : Measure ℝ)) :
    freeHalfOpInvCLM y ∈ freeHalfOpPMap.domain :=
  h1ValueL_mem_domain_freeHalfOpPMap (freeHalfOpInvH1 y)

/-- Right inverse identity `(I + D) ((I + D)⁻¹ y) = y`. -/
@[simp]
theorem freeHalfOpPMap_freeHalfOpInvCLM (y : Lp ℝ 2 (volume : Measure ℝ)) :
    freeHalfOpPMap ⟨freeHalfOpInvCLM y, freeHalfOpInvCLM_mem_domain y⟩ = y := by
  let u := freeHalfOpInvH1 y
  have hu : h1ValueL u = freeHalfOpInvCLM y := rfl
  rw [freeHalfOpPMap_apply hu, ofReal_compLp_eq_iff_fourier]
  have hadd : Complex.ofRealCLM.compLp (h1ValueL u + fracDerivOne1D u) =
      Complex.ofRealCLM.compLp (h1ValueL u) + Complex.ofRealCLM.compLp (fracDerivOne1D u) :=
    map_add (Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ)) _ _
  rw [hadd, map_add]
  have hfrac' : (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (fracDerivOne1D u)) :
        ℝ → ℂ) =ᵐ[volume] fun ξ : ℝ ↦
      ((2 * Real.pi * |ξ| : ℝ) : ℂ) • (W1p.toRealFracSobolevOne u).fourierLp ξ :=
    fourier_fracDerivOne1D_ae u
  filter_upwards [Lp.coeFn_add
      (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (h1ValueL u)))
      (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (fracDerivOne1D u))),
    hfrac', fourier_freeHalfOpInvCLM_ae y] with ξ hadd_ae hfrac hinv
  rw [hadd_ae, Pi.add_apply, hfrac, toRealFracSobolevOne_fourierLp_eq, hu, hinv, smul_eq_mul,
    ← mul_assoc, ← Complex.ofReal_mul, ← add_mul]
  have hden : 1 + 2 * Real.pi * |ξ| ≠ 0 := by positivity
  rw [← Complex.ofReal_add]
  have hid : (1 + 2 * Real.pi * |ξ|)⁻¹ + 2 * Real.pi * |ξ| * (1 + 2 * Real.pi * |ξ|)⁻¹ = 1 := by
    field_simp [hden]
  rw [hid, Complex.ofReal_one, one_mul]

/-- Left inverse identity `(I + D)⁻¹ ((I + D) x) = x` for every `x ∈ H¹(ℝ)`. -/
@[simp]
theorem freeHalfOpInvCLM_freeHalfOpPMap (x : freeHalfOpPMap.domain) :
    freeHalfOpInvCLM (freeHalfOpPMap x) = (x : Lp ℝ 2 (volume : Measure ℝ)) := by
  obtain ⟨u, hu⟩ := mem_domain_freeHalfOpPMap_iff.mp x.2
  rw [freeHalfOpPMap_apply hu, ← hu, ofReal_compLp_eq_iff_fourier]
  have hadd : Complex.ofRealCLM.compLp (h1ValueL u + fracDerivOne1D u) =
      Complex.ofRealCLM.compLp (h1ValueL u) + Complex.ofRealCLM.compLp (fracDerivOne1D u) :=
    map_add (Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ)) _ _
  have hFadd : (Lp.fourierTransformₗᵢ ℝ ℂ
        (Complex.ofRealCLM.compLp (h1ValueL u + fracDerivOne1D u)) : ℝ → ℂ) =ᵐ[volume]
      ((Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (h1ValueL u)) +
        Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (fracDerivOne1D u)) :
          Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) := by
    rw [hadd, map_add]
  have hfrac' : (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (fracDerivOne1D u)) :
        ℝ → ℂ) =ᵐ[volume] fun ξ : ℝ ↦
      ((2 * Real.pi * |ξ| : ℝ) : ℂ) • (W1p.toRealFracSobolevOne u).fourierLp ξ :=
    fourier_fracDerivOne1D_ae u
  filter_upwards [fourier_freeHalfOpInvCLM_ae (h1ValueL u + fracDerivOne1D u), hFadd,
    Lp.coeFn_add
      (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (h1ValueL u)))
      (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (fracDerivOne1D u))),
    hfrac'] with ξ hinv hFadd_ae hadd_ae hfrac
  rw [hinv, hFadd_ae, hadd_ae, Pi.add_apply, hfrac, toRealFracSobolevOne_fourierLp_eq, smul_eq_mul,
    ← one_add_mul]
  have hden : 1 + 2 * Real.pi * |ξ| ≠ 0 := by positivity
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hden, Complex.ofReal_one, one_mul]

/-- `H¹(ℝ)` is dense in `L²(ℝ)`: `Dense (freeHalfOpPMap.domain : Set (Lp ℝ 2 volume))`. -/
theorem dense_domain_freeHalfOpPMap :
    Dense (freeHalfOpPMap.domain : Set (Lp ℝ 2 (volume : Measure ℝ))) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  rw [← Submodule.orthogonal_eq_bot_iff]
  ext y
  rw [Submodule.mem_orthogonal, Submodule.mem_bot]
  refine ⟨fun hy ↦ ?_, fun h0 x _ ↦ by rw [h0, inner_zero_right]⟩
  have hmem : freeHalfOpInvCLM y ∈ freeHalfOpPMap.domain.topologicalClosure :=
    Submodule.le_topologicalClosure _ (freeHalfOpInvCLM_mem_domain y)
  have h0 : inner ℝ (freeHalfOpInvCLM y) y = 0 := hy _ hmem
  have hgap := freeHalfOpPMap_gap ⟨freeHalfOpInvCLM y, freeHalfOpInvCLM_mem_domain y⟩
  rw [freeHalfOpPMap_freeHalfOpInvCLM, h0, one_mul] at hgap
  have hinv0 : freeHalfOpInvCLM y = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hgap (sq_nonneg _)))
  have hsub : (⟨freeHalfOpInvCLM y, freeHalfOpInvCLM_mem_domain y⟩ : freeHalfOpPMap.domain) = 0 :=
    Subtype.ext hinv0
  rw [← freeHalfOpPMap_freeHalfOpInvCLM y, hsub, freeHalfOpPMap.map_zero]

/-- Self-adjointness of `freeHalfOpPMap = I + D` on `L²(ℝ)`. -/
theorem isSelfAdjoint_freeHalfOpPMap : IsSelfAdjoint freeHalfOpPMap := by
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm ?_ (isFormalAdjoint_freeHalfOpPMap.le_adjoint dense_domain_freeHalfOpPMap)
  refine LinearPMap.le_of_eqLocus_ge fun y hy ↦ ?_
  let yA : freeHalfOpPMap†.domain := ⟨y, hy⟩
  let z : Lp ℝ 2 (volume : Measure ℝ) := freeHalfOpInvCLM (freeHalfOpPMap† yA)
  have hz_mem : z ∈ freeHalfOpPMap.domain := freeHalfOpInvCLM_mem_domain _
  have hz_eq : freeHalfOpPMap ⟨z, hz_mem⟩ = freeHalfOpPMap† yA :=
    freeHalfOpPMap_freeHalfOpInvCLM _
  have hdiff_orth : ∀ w : freeHalfOpPMap.domain,
      inner ℝ (y - z) (freeHalfOpPMap w) = 0 := fun w ↦ by
    rw [inner_sub_left, sub_eq_zero,
      ← LinearPMap.adjoint_isFormalAdjoint dense_domain_freeHalfOpPMap yA w, ← hz_eq]
    exact isFormalAdjoint_freeHalfOpPMap ⟨z, hz_mem⟩ w
  have hyz : y - z = 0 := by
    have h0 := hdiff_orth ⟨freeHalfOpInvCLM (y - z), freeHalfOpInvCLM_mem_domain (y - z)⟩
    rw [freeHalfOpPMap_freeHalfOpInvCLM, real_inner_self_eq_norm_sq] at h0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have heq : y = z := sub_eq_zero.mp hyz
  have hy_mem : y ∈ freeHalfOpPMap.domain := heq ▸ hz_mem
  refine ⟨hy, hy_mem, ?_⟩
  rw [← hz_eq]
  exact congrArg freeHalfOpPMap (Subtype.ext heq.symm)

private lemma memLp_sqrt_solitonProfile_top :
    MemLp (fun x : ℝ ↦ Real.sqrt (solitonProfile x)) ∞ (volume : Measure ℝ) :=
  memLp_top_of_bound contDiff_solitonProfile.continuous.sqrt.aestronglyMeasurable 2
    (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
        show (2 : ℝ) = Real.sqrt 4 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
      exact Real.sqrt_le_sqrt (solitonProfile_le_four x))

private def sqrtSolitonTopLp : Lp ℝ ∞ (volume : Measure ℝ) :=
  memLp_sqrt_solitonProfile_top.toLp (fun x : ℝ ↦ Real.sqrt (solitonProfile x))

/-- Bounded self-adjoint potential factor `M_{√Q} : L²(ℝ) →L[ℝ] L²(ℝ)` multiplying pointwise by
`√(Q(x))`. -/
def sqrtSolitonMulCLM :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  lpInftyMulL2 sqrtSolitonTopLp

/-- Almost-everywhere action `sqrtSolitonMulCLM f =ᵐ fun x ↦ √(Q x) * f x`. -/
theorem coeFn_sqrtSolitonMulCLM (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (sqrtSolitonMulCLM f : ℝ → ℝ) =ᵐ[volume] fun x : ℝ ↦ Real.sqrt (solitonProfile x) * f x := by
  filter_upwards [lpInftyMulL2_ae sqrtSolitonTopLp f,
    memLp_sqrt_solitonProfile_top.coeFn_toLp] with x hmul htop
  rw [sqrtSolitonMulCLM, hmul, sqrtSolitonTopLp, htop]

/-- Self-adjointness of `BenjaminOno.sqrtSolitonMulCLM`. -/
theorem isSelfAdjoint_sqrtSolitonMulCLM : IsSelfAdjoint sqrtSolitonMulCLM := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_sqrtSolitonMulCLM f, coeFn_sqrtSolitonMulCLM g] with x hf hg
  simp only [ContinuousLinearMap.coe_coe, RCLike.inner_apply, conj_trivial]
  rw [hf, hg]
  ring

/-- Squaring identity `sqrtSolitonMulCLM (sqrtSolitonMulCLM f) = Q • f`. -/
@[simp]
theorem sqrtSolitonMulCLM_comp_sqrtSolitonMulCLM (f : Lp ℝ 2 (volume : Measure ℝ)) :
    sqrtSolitonMulCLM (sqrtSolitonMulCLM f) =
      lpInftyMulL2 ((memLp_scaledSoliton_top 0 1).toLp (scaledSoliton 0 1)) f := by
  apply Lp.ext
  filter_upwards [coeFn_sqrtSolitonMulCLM (sqrtSolitonMulCLM f), coeFn_sqrtSolitonMulCLM f,
    lpInftyMulL2_ae ((memLp_scaledSoliton_top 0 1).toLp (scaledSoliton 0 1)) f,
    (memLp_scaledSoliton_top 0 1).coeFn_toLp] with x h1 h2 hmul hQ
  rw [h1, h2, hmul, hQ, scaledSoliton_zero_one, ← mul_assoc,
    Real.mul_self_sqrt (solitonProfile_pos x).le]

private noncomputable def solitonBump (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := (n : ℝ) + 1
  rOut := (n : ℝ) + 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

private noncomputable def solitonBumpSchwartz (n : ℕ) : 𝓢(ℝ, ℂ) :=
  ((solitonBump n).hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (solitonBump n).contDiff)

private noncomputable def toLp0CLM : H^{0}(ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
  (BesselPotentialSpace.toLpₗᵢ ℝ ℂ 0 2).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ

private lemma toLp0CLM_apply (z : H^{0}(ℝ)) :
    toLp0CLM z = BesselPotentialSpace.toLpₗᵢ ℝ ℂ 0 2 z := rfl

private noncomputable def cutoffZeroK (n : ℕ) :
    RealFracSobolev ℝ (1 / 2) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
  toLp0CLM ∘L ((BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 1 / 2) ∘L
    BesselPotentialSpace.smulLeftCLM (1 / 2) (solitonBumpSchwartz n)).restrictScalars ℝ) ∘L
    RealFracSobolev.toBesselCLM

private noncomputable def reLpCLM :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  Complex.reCLM.compLpL 2 (volume : Measure ℝ)

private noncomputable def h1ToHalfCLM :
    W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] RealFracSobolev ℝ (1 / 2) :=
  W1p.toRealFracSobolev (by norm_num) (by norm_num)

private noncomputable def cutoffApproxOp (n : ℕ) :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  sqrtSolitonMulCLM ∘L reLpCLM ∘L cutoffZeroK n ∘L h1ToHalfCLM ∘L freeHalfOpInvH1

private lemma isCompactOperator_cutoffApproxOp (n : ℕ) : IsCompactOperator (cutoffApproxOp n) := by
  have hK : IsCompactOperator (cutoffZeroK n) :=
    ((BesselPotentialSpace.isCompactOperator_inclusion_comp_smulLeftCLM
      (solitonBumpSchwartz n) (by norm_num)).comp_clm RealFracSobolev.toBesselCLM).clm_comp
      toLp0CLM
  exact (((hK.comp_clm h1ToHalfCLM).comp_clm freeHalfOpInvH1).clm_comp reLpCLM).clm_comp
    sqrtSolitonMulCLM

private lemma cutoffZeroK_ae (n : ℕ) (w : RealFracSobolev ℝ (1 / 2)) :
    (cutoffZeroK n w : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ solitonBumpSchwartz n x * (w.toLp x : ℂ) := by
  have hloc : LocallyIntegrable (fun x : ℝ ↦ solitonBumpSchwartz n x * (w.toLp x : ℂ)) volume :=
    ((Complex.ofRealCLM.comp_memLp' (Lp.memLp w.toLp)).locallyIntegrable
      one_le_two).continuous_mul (solitonBumpSchwartz n).continuous
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq (cutoffZeroK n w) hloc fun ψ ↦ ?_
  have hK_dist : ((cutoffZeroK n w : Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) =
      TemperedDistribution.smulLeftCLM ℂ (solitonBumpSchwartz n : ℝ → ℂ)
        (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp w.toLp)) := by
    have h1 := (BesselPotentialSpace.toDistr_toLpₗᵢ_zero_symm_apply (cutoffZeroK n w)).symm
    have h2 : (BesselPotentialSpace.toLpₗᵢ ℝ ℂ 0 2).symm (cutoffZeroK n w) =
        (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 1 / 2) ∘L
          BesselPotentialSpace.smulLeftCLM (1 / 2) (solitonBumpSchwartz n)) w.toBessel := by
      rw [cutoffZeroK, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        toLp0CLM_apply, (BesselPotentialSpace.toLpₗᵢ ℝ ℂ 0 2).symm_apply_apply,
        RealFracSobolev.toBesselCLM_apply]
      rfl
    rw [h1, h2]
    simp [BesselPotentialSpace.toDistr_smulLeftCLM, RealFracSobolev.toDistr_toBessel]
  rw [hK_dist,
    Lp.smulLeftCLM_toTemperedDistribution_apply (solitonBumpSchwartz n).hasTemperateGrowth]
  exact integral_congr_ae ((Complex.ofRealCLM.coeFn_compLp w.toLp).mono fun x hx ↦ by simp [hx])

private lemma opNorm_sub_cutoffApproxOp_le (n : ℕ) :
    ‖sqrtSolitonMulCLM.comp freeHalfOpInvCLM - cutoffApproxOp n‖ ≤
      (2 / ((n : ℝ) + 1)) * ‖freeHalfOpInvCLM‖ := by
  let R : ℝ := (n : ℝ) + 1
  have hR : 0 < R := by dsimp [R]; positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  have hSn_ae : (cutoffApproxOp n f : ℝ → ℝ) =ᵐ[volume] fun x : ℝ ↦
      Real.sqrt (solitonProfile x) * ((solitonBump n x) * freeHalfOpInvCLM f x) := by
    have hre : (reLpCLM (cutoffZeroK n (h1ToHalfCLM (freeHalfOpInvH1 f))) : ℝ → ℝ) =ᵐ[volume]
        fun x : ℝ ↦ solitonBump n x * freeHalfOpInvCLM f x := by
      filter_upwards [Complex.reCLM.coeFn_compLp
          (cutoffZeroK n (h1ToHalfCLM (freeHalfOpInvH1 f))),
        cutoffZeroK_ae n (h1ToHalfCLM (freeHalfOpInvH1 f))] with x h1 h2
      have hw : (h1ToHalfCLM (freeHalfOpInvH1 f)).toLp x = freeHalfOpInvCLM f x := by
        change (W1p.toRealFracSobolev _ _ (freeHalfOpInvH1 f)).toLp x = _
        rw [W1p.toLp_toRealFracSobolev_apply, ← coeFn_h1ValueL, freeHalfOpInvCLM_eq_h1ValueL]
      change (Complex.reCLM.compLp (cutoffZeroK n (h1ToHalfCLM (freeHalfOpInvH1 f)))) x = _
      rw [h1, Complex.reCLM_apply, h2, hw]
      change (((solitonBump n x : ℝ) : ℂ) * ((freeHalfOpInvCLM f x : ℝ) : ℂ)).re = _
      norm_cast
    filter_upwards [coeFn_sqrtSolitonMulCLM
        (reLpCLM (cutoffZeroK n (h1ToHalfCLM (freeHalfOpInvH1 f)))), hre] with x h1 h2
    change (sqrtSolitonMulCLM (reLpCLM (cutoffZeroK n (h1ToHalfCLM (freeHalfOpInvH1 f)))) :
      ℝ → ℝ) x = _
    rw [h1, h2]
  have hae : ((sqrtSolitonMulCLM.comp freeHalfOpInvCLM - cutoffApproxOp n) f : ℝ → ℝ) =ᵐ[volume]
      fun x : ℝ ↦ (Real.sqrt (solitonProfile x) * (1 - solitonBump n x)) *
        freeHalfOpInvCLM f x := by
    filter_upwards [Lp.coeFn_sub (sqrtSolitonMulCLM (freeHalfOpInvCLM f)) (cutoffApproxOp n f),
      coeFn_sqrtSolitonMulCLM (freeHalfOpInvCLM f), hSn_ae] with x hsub h1 h2
    change ((sqrtSolitonMulCLM (freeHalfOpInvCLM f) - cutoffApproxOp n f : Lp ℝ 2 volume) :
      ℝ → ℝ) x = _
    rw [hsub, Pi.sub_apply, h1, h2]; ring
  have hnorm_le : ‖(sqrtSolitonMulCLM.comp freeHalfOpInvCLM - cutoffApproxOp n) f‖ ≤
      (2 / R) * ‖freeHalfOpInvCLM f‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul (hae.mono fun x hx ↦ ?_)
    rw [hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    by_cases hbx : |x| ≤ R
    · have hb1 : solitonBump n x = 1 :=
        (solitonBump n).one_of_mem_closedBall (by
          simpa [mem_closedBall, dist_zero_right, Real.norm_eq_abs, solitonBump] using hbx)
      rw [hb1, sub_self, mul_zero, abs_zero]
      positivity
    · have hxgt : R < |x| := lt_of_not_ge hbx
      have h1b : |1 - solitonBump n x| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr (solitonBump n).le_one)]
        linarith [(solitonBump n).nonneg (x := x)]
      have hsq_le : solitonProfile x ≤ (2 / R) ^ 2 := by
        rw [solitonProfile_apply]
        have h1 : R ^ 2 ≤ x ^ 2 := by
          rw [← sq_abs x]
          exact pow_le_pow_left₀ hR.le hxgt.le 2
        have hden : R ^ 2 ≤ 1 + x ^ 2 := by linarith
        rw [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
        exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hR) hden
      have hsqrt_le : |Real.sqrt (solitonProfile x)| ≤ 2 / R := by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))
      rw [abs_mul]
      exact (mul_le_mul hsqrt_le h1b (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  exact hnorm_le.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (freeHalfOpInvCLM.le_opNorm f) (by positivity))

/-- **Rellich–Birman–Schwinger compactness**: `√Q ∘ (I + D)⁻¹` is a compact operator on `L²(ℝ)`. -/
theorem isCompactOperator_sqrtSolitonMulCLM_comp_freeHalfOpInvCLM :
    IsCompactOperator (sqrtSolitonMulCLM.comp freeHalfOpInvCLM) := by
  have htend : Tendsto cutoffApproxOp atTop (𝓝 (sqrtSolitonMulCLM.comp freeHalfOpInvCLM)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (norm_sub_rev _ _).trans_le (opNorm_sub_cutoffApproxOp_le n)) ?_
    simpa using
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const
        ‖freeHalfOpInvCLM‖
  exact isClosed_setOfPred_isCompactOperator.mem_of_tendsto htend
    (.of_forall isCompactOperator_cutoffApproxOp)

/-- Birman–Schwinger operator-pencil realization `L_{0,1} = (I + D) - Q` of the linearized
Benjamin–Ono operator around `Q_{0,1}`. -/
def linearizedPMap :
    Lp ℝ 2 (volume : Measure ℝ) →ₗ.[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  LinearPMap.birmanSchwingerPencil freeHalfOpPMap sqrtSolitonMulCLM 1

/-- Definitional formula for `BenjaminOno.linearizedPMap`. -/
theorem linearizedPMap_def :
    linearizedPMap = LinearPMap.birmanSchwingerPencil freeHalfOpPMap sqrtSolitonMulCLM 1 := by
  rfl

/-- The domain of `linearizedPMap` coincides with `freeHalfOpPMap.domain = H¹(ℝ)`. -/
@[simp]
theorem linearizedPMap_domain : linearizedPMap.domain = freeHalfOpPMap.domain := by
  rw [linearizedPMap_def, LinearPMap.birmanSchwingerPencil_domain]

/-- Every `h1ValueL u` (`u ∈ H¹(ℝ)`) belongs to `linearizedPMap.domain`. -/
theorem h1ValueL_mem_domain_linearizedPMap (u : W1p (volume : Measure ℝ) ⊤ 2) :
    h1ValueL u ∈ linearizedPMap.domain :=
  linearizedPMap_domain.symm ▸ h1ValueL_mem_domain_freeHalfOpPMap u

/-- On `h1ValueL u` (`u ∈ H¹(ℝ)`), `linearizedPMap` agrees with `linearizedOp 0 1 u`. -/
theorem linearizedPMap_apply_h1ValueL (u : W1p (volume : Measure ℝ) ⊤ 2) :
    linearizedPMap ⟨h1ValueL u, h1ValueL_mem_domain_linearizedPMap u⟩ = linearizedOp 0 1 u := by
  have hbs := LinearPMap.birmanSchwingerPencil_apply freeHalfOpPMap sqrtSolitonMulCLM 1
    ⟨h1ValueL u, (LinearPMap.birmanSchwingerPencil_domain freeHalfOpPMap sqrtSolitonMulCLM 1).symm ▸
      h1ValueL_mem_domain_freeHalfOpPMap u⟩
  have heq : linearizedPMap ⟨h1ValueL u, h1ValueL_mem_domain_linearizedPMap u⟩ =
      freeHalfOpPMap ⟨h1ValueL u, h1ValueL_mem_domain_freeHalfOpPMap u⟩ -
        (1 : ℝ)⁻¹ • sqrtSolitonMulCLM (sqrtSolitonMulCLM (h1ValueL u)) := by
    refine hbs.trans (congrArg₂ (· - ·) ?_ rfl)
    exact congrArg freeHalfOpPMap (Subtype.ext rfl)
  rw [heq, inv_one, one_smul, freeHalfOpPMap_apply_h1ValueL,
    sqrtSolitonMulCLM_comp_sqrtSolitonMulCLM, linearizedOp_apply, one_smul]

/-- Self-adjointness of `BenjaminOno.linearizedPMap` via Kato–Rellich Birman–Schwinger stability. -/
theorem isSelfAdjoint_linearizedPMap : IsSelfAdjoint linearizedPMap :=
  LinearPMap.isSelfAdjoint_birmanSchwingerPencil isSelfAdjoint_freeHalfOpPMap
    isSelfAdjoint_sqrtSolitonMulCLM 1

private noncomputable def complexifyL2EquivLp :
    WithLp 2 (Complexification (Lp ℝ 2 (volume : Measure ℝ))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure ℝ) where
  toFun z := Complex.ofRealCLM.compLp z.ofLp.re +
    Complex.I • Complex.ofRealCLM.compLp z.ofLp.im
  invFun w := WithLp.toLp 2 ⟨Complex.reCLM.compLp w, Complex.imCLM.compLp w⟩
  left_inv z := by
    apply WithLp.ofLp_injective 2
    apply Complexification.ext
    · apply Lp.ext
      filter_upwards [Complex.reCLM.coeFn_compLp
          (Complex.ofRealCLM.compLp z.ofLp.re +
            Complex.I • Complex.ofRealCLM.compLp z.ofLp.im),
        Lp.coeFn_add (Complex.ofRealCLM.compLp z.ofLp.re)
          (Complex.I • Complex.ofRealCLM.compLp z.ofLp.im),
        Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLp z.ofLp.im),
        Complex.ofRealCLM.coeFn_compLp z.ofLp.re,
        Complex.ofRealCLM.coeFn_compLp z.ofLp.im] with x h1 hadd hsmul hr hi
      rw [h1, Complex.reCLM_apply, hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul,
        hr, hi, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply, Complex.add_re,
        Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero, add_zero]
    · apply Lp.ext
      filter_upwards [Complex.imCLM.coeFn_compLp
          (Complex.ofRealCLM.compLp z.ofLp.re +
            Complex.I • Complex.ofRealCLM.compLp z.ofLp.im),
        Lp.coeFn_add (Complex.ofRealCLM.compLp z.ofLp.re)
          (Complex.I • Complex.ofRealCLM.compLp z.ofLp.im),
        Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLp z.ofLp.im),
        Complex.ofRealCLM.coeFn_compLp z.ofLp.re,
        Complex.ofRealCLM.coeFn_compLp z.ofLp.im] with x h2 hadd hsmul hr hi
      rw [h2, Complex.imCLM_apply, hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul,
        hr, hi, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply, Complex.add_im,
        Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re, zero_add]
  right_inv w := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (Complex.ofRealCLM.compLp (Complex.reCLM.compLp w))
        (Complex.I • Complex.ofRealCLM.compLp (Complex.imCLM.compLp w)),
      Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLp (Complex.imCLM.compLp w)),
      Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp w),
      Complex.ofRealCLM.coeFn_compLp (Complex.imCLM.compLp w),
      Complex.reCLM.coeFn_compLp w, Complex.imCLM.coeFn_compLp w]
      with x hadd hsmul h1 h2 hre him
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, h1, h2,
      Complex.ofRealCLM_apply, Complex.ofRealCLM_apply, hre, him,
      Complex.reCLM_apply, Complex.imCLM_apply, mul_comm Complex.I _, Complex.re_add_im]
  map_add' z w := by
    have hre : Complex.ofRealCLM.compLp (z + w).ofLp.re =
        Complex.ofRealCLM.compLp z.ofLp.re + Complex.ofRealCLM.compLp w.ofLp.re :=
      (Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ)).map_add z.ofLp.re w.ofLp.re
    have him : Complex.ofRealCLM.compLp (z + w).ofLp.im =
        Complex.ofRealCLM.compLp z.ofLp.im + Complex.ofRealCLM.compLp w.ofLp.im :=
      (Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ)).map_add z.ofLp.im w.ofLp.im
    rw [hre, him, smul_add]; abel
  map_smul' c z := by
    have hre_def : (c • z).ofLp.re = c.re • z.ofLp.re - c.im • z.ofLp.im :=
      Complexification.smul_re c z.ofLp
    have him_def : (c • z).ofLp.im = c.re • z.ofLp.im + c.im • z.ofLp.re := by
      rw [WithLp.ofLp_smul, Complexification.smul_im, add_comm]
    have h1 : Complex.ofRealCLM.compLp (c • z).ofLp.re =
        (c.re : ℂ) • Complex.ofRealCLM.compLp z.ofLp.re -
          (c.im : ℂ) • Complex.ofRealCLM.compLp z.ofLp.im := Lp.ext <| by
      rw [hre_def]
      filter_upwards [Complex.ofRealCLM.coeFn_compLp (c.re • z.ofLp.re - c.im • z.ofLp.im),
        Lp.coeFn_sub ((c.re : ℂ) • Complex.ofRealCLM.compLp z.ofLp.re)
          ((c.im : ℂ) • Complex.ofRealCLM.compLp z.ofLp.im),
        Lp.coeFn_smul (c.re : ℂ) (Complex.ofRealCLM.compLp z.ofLp.re),
        Lp.coeFn_smul (c.im : ℂ) (Complex.ofRealCLM.compLp z.ofLp.im),
        Complex.ofRealCLM.coeFn_compLp z.ofLp.re, Complex.ofRealCLM.coeFn_compLp z.ofLp.im,
        Lp.coeFn_sub (c.re • z.ofLp.re) (c.im • z.ofLp.im),
        Lp.coeFn_smul c.re z.ofLp.re, Lp.coeFn_smul c.im z.ofLp.im]
        with x hL hsub hsr hsi hr hi hlsub hlsr hlsi
      rw [hL, Complex.ofRealCLM_apply, hlsub, Pi.sub_apply, hlsr, hlsi, Pi.smul_apply,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul, hsub, Pi.sub_apply, hsr, hsi, Pi.smul_apply,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul, hr, hi, Complex.ofRealCLM_apply,
        Complex.ofRealCLM_apply]
      push_cast; ring
    have h2 : Complex.ofRealCLM.compLp (c • z).ofLp.im =
        (c.re : ℂ) • Complex.ofRealCLM.compLp z.ofLp.im +
          (c.im : ℂ) • Complex.ofRealCLM.compLp z.ofLp.re := Lp.ext <| by
      rw [him_def]
      filter_upwards [Complex.ofRealCLM.coeFn_compLp (c.re • z.ofLp.im + c.im • z.ofLp.re),
        Lp.coeFn_add ((c.re : ℂ) • Complex.ofRealCLM.compLp z.ofLp.im)
          ((c.im : ℂ) • Complex.ofRealCLM.compLp z.ofLp.re),
        Lp.coeFn_smul (c.re : ℂ) (Complex.ofRealCLM.compLp z.ofLp.im),
        Lp.coeFn_smul (c.im : ℂ) (Complex.ofRealCLM.compLp z.ofLp.re),
        Complex.ofRealCLM.coeFn_compLp z.ofLp.im, Complex.ofRealCLM.coeFn_compLp z.ofLp.re,
        Lp.coeFn_add (c.re • z.ofLp.im) (c.im • z.ofLp.re),
        Lp.coeFn_smul c.re z.ofLp.im, Lp.coeFn_smul c.im z.ofLp.re]
        with x hL hadd hsr hsi hi hr hladd hlsr hlsi
      rw [hL, Complex.ofRealCLM_apply, hladd, Pi.add_apply, hlsr, hlsi, Pi.smul_apply,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul, hadd, Pi.add_apply, hsr, hsi, Pi.smul_apply,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul, hi, hr, Complex.ofRealCLM_apply,
        Complex.ofRealCLM_apply]
      push_cast; ring
    rw [h1, h2, smul_add, smul_comm Complex.I (c.re : ℂ), smul_comm Complex.I (c.im : ℂ)]
    change _ = c • (Complex.ofRealCLM.compLp z.ofLp.re +
      Complex.I • Complex.ofRealCLM.compLp z.ofLp.im)
    conv_rhs =>
      rw [← Complex.re_add_im c, add_smul, smul_add, smul_add, mul_smul, mul_smul,
        smul_smul Complex.I Complex.I, Complex.I_mul_I, neg_one_smul, smul_neg]
    abel
  norm_map' z := by
    have hsq : ‖Complex.ofRealCLM.compLp z.ofLp.re +
        Complex.I • Complex.ofRealCLM.compLp z.ofLp.im‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [WithLp.complexification_norm_sq_eq, ← Lp.integral_norm_sq_eq_norm_sq,
        ← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq, ← integral_add]
      · refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add (Complex.ofRealCLM.compLp z.ofLp.re)
            (Complex.I • Complex.ofRealCLM.compLp z.ofLp.im),
          Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLp z.ofLp.im),
          Complex.ofRealCLM.coeFn_compLp z.ofLp.re,
          Complex.ofRealCLM.coeFn_compLp z.ofLp.im] with x hadd hsmul hr hi
        rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hr, hi,
          Complex.ofRealCLM_apply, Complex.ofRealCLM_apply, mul_comm Complex.I _,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I, Real.norm_eq_abs,
          Real.norm_eq_abs, sq_abs, sq_abs]
      · exact (Lp.memLp z.ofLp.re).integrable_sq.congr
          (.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
      · exact (Lp.memLp z.ofLp.im).integrable_sq.congr
          (.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
    exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg z))
      (le_of_sq_le_sq hsq.ge (norm_nonneg _))

private lemma complexifyL2EquivLp_apply
    (z : WithLp 2 (Complexification (Lp ℝ 2 (volume : Measure ℝ)))) :
    complexifyL2EquivLp z =
      Complex.ofRealCLM.compLp z.ofLp.re + Complex.I • Complex.ofRealCLM.compLp z.ofLp.im := by
  unfold complexifyL2EquivLp
  rfl

private lemma complexifyL2EquivLp_symm_apply (w : Lp ℂ 2 (volume : Measure ℝ)) :
    complexifyL2EquivLp.symm w =
      WithLp.toLp 2 ⟨Complex.reCLM.compLp w, Complex.imCLM.compLp w⟩ := by
  rw [LinearIsometryEquiv.symm_apply_eq, complexifyL2EquivLp_apply]
  symm
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (Complex.ofRealCLM.compLp (Complex.reCLM.compLp w))
      (Complex.I • Complex.ofRealCLM.compLp (Complex.imCLM.compLp w)),
    Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLp (Complex.imCLM.compLp w)),
    Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp w),
    Complex.ofRealCLM.coeFn_compLp (Complex.imCLM.compLp w),
    Complex.reCLM.coeFn_compLp w, Complex.imCLM.coeFn_compLp w]
    with x hadd hsmul h1 h2 hre him
  rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, h1, h2,
    Complex.ofRealCLM_apply, Complex.ofRealCLM_apply, hre, him,
    Complex.reCLM_apply, Complex.imCLM_apply, mul_comm Complex.I _, Complex.re_add_im]

private lemma realEssentialSpectrum_freeHalfOpInvCLM :
    ContinuousLinearMap.realEssentialSpectrum freeHalfOpInvCLM.complexifyL2 = Set.Icc 0 1 := by
  let U : WithLp 2 (Complexification (Lp ℝ 2 (volume : Measure ℝ))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure ℝ) :=
    complexifyL2EquivLp.trans (Lp.fourierTransformₗᵢ ℝ ℂ)
  let f : ℝ → ℝ := fun ξ : ℝ ↦ (1 + 2 * Real.pi * |ξ|)⁻¹
  let T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    U.conjStarAlgEquiv freeHalfOpInvCLM.complexifyL2
  have hT_ae : ∀ g : Lp ℂ 2 (volume : Measure ℝ),
      (T g : ℝ → ℂ) =ᵐ[volume] fun ξ : ℝ ↦ (f ξ : ℂ) * g ξ := fun g ↦ by
    let w : Lp ℂ 2 (volume : Measure ℝ) := (Lp.fourierTransformₗᵢ ℝ ℂ).symm g
    have hUw : (Lp.fourierTransformₗᵢ ℝ ℂ) (complexifyL2EquivLp
        (WithLp.toLp 2 ⟨Complex.reCLM.compLp w, Complex.imCLM.compLp w⟩)) = g := by
      rw [← complexifyL2EquivLp_symm_apply w, complexifyL2EquivLp.apply_symm_apply,
        LinearIsometryEquiv.apply_symm_apply]
    have hC : freeHalfOpInvCLM.complexifyL2
        (WithLp.toLp 2 ⟨Complex.reCLM.compLp w, Complex.imCLM.compLp w⟩) =
        WithLp.toLp 2 ⟨freeHalfOpInvCLM (Complex.reCLM.compLp w),
          freeHalfOpInvCLM (Complex.imCLM.compLp w)⟩ := by
      apply WithLp.ofLp_injective 2
      rw [ContinuousLinearMap.ofLp_complexifyL2_apply]
      apply Complexification.ext
      · exact ContinuousLinearMap.complexify_apply_re freeHalfOpInvCLM _
      · exact ContinuousLinearMap.complexify_apply_im freeHalfOpInvCLM _
    have hTg : T g = Lp.fourierTransformₗᵢ ℝ ℂ
        (Complex.ofRealCLM.compLp (freeHalfOpInvCLM (Complex.reCLM.compLp w)) +
          Complex.I • Complex.ofRealCLM.compLp (freeHalfOpInvCLM (Complex.imCLM.compLp w))) := by
      change (U.conjStarAlgEquiv freeHalfOpInvCLM.complexifyL2) g = _
      rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
      dsimp only [U]
      rw [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
        LinearIsometryEquiv.trans_apply]
      change (Lp.fourierTransformₗᵢ ℝ ℂ) (complexifyL2EquivLp (freeHalfOpInvCLM.complexifyL2
        (complexifyL2EquivLp.symm w))) = _
      rw [complexifyL2EquivLp_symm_apply, hC, complexifyL2EquivLp_apply]
    rw [hTg, map_add, map_smul]
    have hUw'' := complexifyL2EquivLp_apply
      (WithLp.toLp 2 ⟨Complex.reCLM.compLp w, Complex.imCLM.compLp w⟩)
    have hUw' : (Lp.fourierTransformₗᵢ ℝ ℂ)
        (Complex.ofRealCLM.compLp (Complex.reCLM.compLp w) +
          Complex.I • Complex.ofRealCLM.compLp (Complex.imCLM.compLp w)) = g := by
      simpa only [← hUw''] using hUw
    have hg_eq : g = Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (Complex.reCLM.compLp w)) +
        Complex.I •
          Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (Complex.imCLM.compLp w)) := by
      rw [← map_smul, ← map_add]
      exact hUw'.symm
    filter_upwards [Lp.coeFn_add
        (Lp.fourierTransformₗᵢ ℝ ℂ
          (Complex.ofRealCLM.compLp (freeHalfOpInvCLM (Complex.reCLM.compLp w))))
        (Complex.I • Lp.fourierTransformₗᵢ ℝ ℂ
          (Complex.ofRealCLM.compLp (freeHalfOpInvCLM (Complex.imCLM.compLp w)))),
      Lp.coeFn_smul Complex.I (Lp.fourierTransformₗᵢ ℝ ℂ
        (Complex.ofRealCLM.compLp (freeHalfOpInvCLM (Complex.imCLM.compLp w)))),
      fourier_freeHalfOpInvCLM_ae (Complex.reCLM.compLp w),
      fourier_freeHalfOpInvCLM_ae (Complex.imCLM.compLp w),
      Lp.coeFn_add (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (Complex.reCLM.compLp w)))
        (Complex.I • Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (Complex.imCLM.compLp w))),
      Lp.coeFn_smul Complex.I
        (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (Complex.imCLM.compLp w)))]
      with ξ hadd1 hsmul1 hfre hfim hadd2 hsmul2
    rw [hadd1, Pi.add_apply, hsmul1, Pi.smul_apply, smul_eq_mul, hfre, hfim]
    conv_rhs => rw [hg_eq]
    rw [hadd2, Pi.add_apply, hsmul2, Pi.smul_apply, smul_eq_mul]
    dsimp [f]
    ring
  have hf_cont : Continuous f := by
    dsimp only [f]
    exact (continuous_const.add (continuous_const.mul continuous_abs)).inv₀ fun ξ ↦ by
      have h : (0 : ℝ) < 1 + 2 * Real.pi * |ξ| := by positivity
      exact h.ne'
  have hf_meas : AEMeasurable f (volume : Measure ℝ) := hf_cont.aemeasurable
  have hPMap_eq : (T.toLinearMap.toPMap ⊤) = mulRealLp (volume : Measure ℝ) f := by
    have hdom_top : (mulRealLp (volume : Measure ℝ) f).domain = ⊤ := by
      rw [mulRealLp_domain_eq, eq_top_iff]
      intro g _
      rw [mem_mulRealLpDomain_iff]
      exact (Lp.memLp g).of_le_mul (c := 1)
        ((Complex.continuous_ofReal.aestronglyMeasurable.comp_aemeasurable hf_meas).mul
          (Lp.aestronglyMeasurable g))
        (.of_forall fun ξ ↦ by
          have hden : (1 : ℝ) ≤ 1 + 2 * Real.pi * |ξ| := by
            linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (abs_nonneg ξ)]
          have hle1 : f ξ ≤ 1 := inv_le_one_of_one_le₀ hden
          have hnn : 0 ≤ f ξ := by dsimp [f]; positivity
          rw [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_right hle1 (norm_nonneg _))
    refine LinearPMap.ext hdom_top.symm fun g _ hg ↦ ?_
    apply Lp.ext
    exact (hT_ae g).trans (coeFn_mulRealLp_apply volume f ⟨g, hg⟩).symm
  have hconj := ContinuousLinearMap.realEssentialSpectrum_conj U freeHalfOpInvCLM.complexifyL2
  have h_ess : essentialRange volume f = closure (f '' Set.univ) :=
    essentialRange_eq_closure_image_of_continuousOn volume isOpen_univ (by simp)
      (fun V hV _ hVne ↦ (hV.measure_pos volume hVne).ne') hf_cont.continuousOn
  rw [← hconj]
  ext r
  rw [ContinuousLinearMap.mem_realEssentialSpectrum_iff, ← LinearPMap.essentialSpectrum_toPMap_eq,
    hPMap_eq, mem_essentialSpectrum_mulRealLp_iff_mem_spectrum volume hf_meas (fun s _ ↦ ?_),
    spectrum_mulRealLp_eq_ofReal_essentialRange volume f hf_meas, h_ess, Set.image_univ]
  · refine ⟨fun ⟨s, hs, hrs⟩ ↦ ?_, fun hr ↦ ⟨r, ?_, rfl⟩⟩
    · rw [Complex.ofReal_inj.mp hrs] at hs
      refine (closure_minimal ?_ isClosed_Icc) hs
      rintro _ ⟨ξ, rfl⟩
      have hden : (1 : ℝ) ≤ 1 + 2 * Real.pi * |ξ| := by
        linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (abs_nonneg ξ)]
      exact ⟨by dsimp [f]; positivity, inv_le_one_of_one_le₀ hden⟩
    · have hsub : Set.Ioc (0 : ℝ) 1 ⊆ Set.range f := fun s ⟨hs0, hs1⟩ ↦ by
        refine ⟨(s⁻¹ - 1) / (2 * Real.pi), ?_⟩
        have hnn : 0 ≤ (s⁻¹ - 1) / (2 * Real.pi) :=
          div_nonneg (sub_nonneg.mpr (one_le_inv₀ hs0 |>.mpr hs1)) (by positivity)
        dsimp [f]
        rw [abs_of_nonneg hnn, mul_div_cancel₀ _ (by positivity), add_sub_cancel, inv_inv]
      have hcl : Set.Icc (0 : ℝ) 1 ⊆ closure (Set.range f) := by
        simpa [closure_Ioc zero_lt_one.ne'] using closure_mono hsub
      exact hcl hr
  · by_cases hs : s ≤ 0
    · have hemp : f ⁻¹' {s} = ∅ := by
        ext ξ; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]
        intro hfeq
        have hpos : 0 < f ξ := by dsimp [f]; positivity
        linarith
      rw [hemp, measure_empty]
    · have hs_pos : 0 < s := lt_of_not_ge hs
      let a : ℝ := (s⁻¹ - 1) / (2 * Real.pi)
      have hsub : f ⁻¹' {s} ⊆ {a, -a} := fun ξ hξ ↦ by
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hξ
        have hinv : 1 + 2 * Real.pi * |ξ| = s⁻¹ := by
          dsimp [f] at hξ
          rw [← hξ, inv_inv]
        have habs : |ξ| = a := by
          dsimp [a]
          have : 2 * Real.pi * |ξ| = s⁻¹ - 1 := by linarith
          rw [eq_div_iff (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
          linarith
        rcases abs_eq (by rw [← habs]; exact abs_nonneg ξ : 0 ≤ a) |>.mp habs with h1 | h1
        · exact Or.inl h1
        · exact Or.inr h1
      exact measure_mono_null hsub ((Set.toFinite ({a, -a} : Set ℝ)).measure_zero volume)

/-- Essential spectrum of `freeHalfOpPMap = I + D`: `[1, ∞)`. -/
theorem pencilEssentialSpectrum_freeHalfOpPMap :
    LinearPMap.pencilEssentialSpectrum freeHalfOpPMap = Set.Ici 1 := by
  obtain ⟨hres0, hR0⟩ := LinearPMap.neg_resolvent_zero_eq_inv freeHalfOpInvCLM_mem_domain
    freeHalfOpPMap_freeHalfOpInvCLM freeHalfOpInvCLM_freeHalfOpPMap
  have hres0' : (-0 : ℝ) ∈ freeHalfOpPMap.resolventSet := by simpa using hres0
  have hR0' :
      (-freeHalfOpPMap.resolvent (-0 : ℝ)).complexifyL2 = freeHalfOpInvCLM.complexifyL2 := by
    rw [neg_zero, hR0]
  ext lam
  constructor
  · intro hlam
    have hge : 1 ≤ lam :=
      LinearPMap.le_of_mem_pencilEssentialSpectrum_of_gap isSelfAdjoint_freeHalfOpPMap one_pos
        freeHalfOpPMap_gap hlam
    exact hge
  · intro hlam
    have hpos : (0 : ℝ) < lam := lt_of_lt_of_le one_pos hlam
    rw [LinearPMap.mem_pencilEssentialSpectrum_iff_of_mem_resolventSet hres0' (by linarith),
      hR0', add_zero, realEssentialSpectrum_freeHalfOpInvCLM]
    exact ⟨(inv_pos.mpr hpos).le, inv_le_one_of_one_le₀ hlam⟩

/-- **Weyl essential spectrum of `linearizedPMap`**: `σ_ess(L_{0,1}) = [1, ∞)`. -/
theorem pencilEssentialSpectrum_linearizedPMap :
    LinearPMap.pencilEssentialSpectrum linearizedPMap = Set.Ici 1 := by
  rw [linearizedPMap_def,
    LinearPMap.pencilEssentialSpectrum_birmanSchwingerPencil isSelfAdjoint_freeHalfOpPMap
      freeHalfOpPMap_gap freeHalfOpInvCLM_freeHalfOpPMap isSelfAdjoint_sqrtSolitonMulCLM
      isCompactOperator_sqrtSolitonMulCLM_comp_freeHalfOpInvCLM one_pos,
    pencilEssentialSpectrum_freeHalfOpPMap]

/-! ### 2. Discrete Eigenvalues Below `1` and `H^{1/2}(ℝ)` Coercivity of `B_{0,1}` -/

/-- `L²(ℝ)` over `ℝ` is infinite-dimensional. -/
theorem not_finiteDimensional_lp_real :
    ¬ FiniteDimensional ℝ (Lp ℝ 2 (volume : Measure ℝ)) := by
  have h := L2.not_finiteDimensional_restrict_of_isOpen (𝕜 := ℝ) (volume : Measure ℝ) isOpen_univ
    ⟨0, trivial⟩
  rwa [Measure.restrict_univ] at h

private lemma mem_ker_subScalar_linearizedPMap_iff {lam : ℝ}
    {f : Lp ℝ 2 (volume : Measure ℝ)} :
    f ∈ (linearizedPMap.subScalar lam).ker ↔
      ∃ u : W1p (volume : Measure ℝ) ⊤ 2,
        h1ValueL u = f ∧ linearizedOp 0 1 u = lam • h1ValueL u := by
  rw [LinearPMap.mem_ker_iff]
  constructor
  · rintro ⟨x, rfl, hx⟩
    rw [LinearPMap.subScalar_apply, sub_eq_zero] at hx
    have hdom : (x : Lp ℝ 2 (volume : Measure ℝ)) ∈ freeHalfOpPMap.domain := by
      have h1 : (x : Lp ℝ 2 (volume : Measure ℝ)) ∈ linearizedPMap.domain :=
        (LinearPMap.subScalar_domain linearizedPMap lam) ▸ x.2
      rwa [linearizedPMap_domain] at h1
    obtain ⟨u, hu⟩ := mem_domain_freeHalfOpPMap_iff.mp hdom
    refine ⟨u, hu, ?_⟩
    have hsub : (⟨(x : Lp ℝ 2 (volume : Measure ℝ)),
          (LinearPMap.subScalar_domain linearizedPMap lam) ▸ x.2⟩ : linearizedPMap.domain) =
        ⟨h1ValueL u, h1ValueL_mem_domain_linearizedPMap u⟩ := Subtype.ext hu.symm
    rw [← linearizedPMap_apply_h1ValueL u, ← hsub, hu]
    exact hx
  · rintro ⟨u, rfl, hu⟩
    refine ⟨⟨h1ValueL u, (LinearPMap.subScalar_domain linearizedPMap lam).symm ▸
      h1ValueL_mem_domain_linearizedPMap u⟩, rfl, ?_⟩
    rw [LinearPMap.subScalar_apply, sub_eq_zero]
    exact (linearizedPMap_apply_h1ValueL u).trans hu

private lemma eigvalNeg_lt_eigvalPos : eigvalNeg < eigvalPos :=
  eigvalNeg_lt_zero.trans zero_lt_eigvalPos

private lemma eigvalNeg_le_one : eigvalNeg ≤ 1 :=
  eigvalNeg_lt_eigvalPos.le.trans eigvalPos_lt_one.le

private lemma subScalar_ker_eq_span_of_eig {lam : ℝ}
    {e : W1p (volume : Measure ℝ) ⊤ 2}
    (he : linearizedOp 0 1 e = lam • h1ValueL e)
    (hbranch : ∀ {u : W1p (volume : Measure ℝ) ⊤ 2},
      linearizedOp 0 1 u = lam • h1ValueL u → ∃ c : ℝ, u = c • e) :
    (linearizedPMap.subScalar lam).ker = ℝ ∙ h1ValueL e := by
  ext f
  rw [mem_ker_subScalar_linearizedPMap_iff, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨u, rfl, hu⟩
    obtain ⟨c, rfl⟩ := hbranch hu
    exact ⟨c, by rw [map_smul]⟩
  · rintro ⟨c, rfl⟩
    refine ⟨c • e, map_smul h1ValueL c e, ?_⟩
    rw [map_smul, he, map_smul, smul_comm]

/-- Eigenspace of `linearizedPMap` at `eigvalNeg = -(1 + √5) / 2`. -/
theorem subScalar_ker_linearizedPMap_eigvalNeg :
    (linearizedPMap.subScalar eigvalNeg).ker = ℝ ∙ h1ValueL eigfunNeg := by
  refine subScalar_ker_eq_span_of_eig linearizedOp_eigfunNeg fun {u} hu ↦ ?_
  rcases eq_smul_of_linearizedOp_eq eigvalNeg_le_one hu with
      ⟨_, hc⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | rfl
  · exact hc
  · exfalso; linarith [eigvalNeg_lt_zero, eigvalZero_def]
  · exfalso; linarith [eigvalNeg_lt_eigvalPos]
  · exfalso; linarith [eigvalNeg_lt_eigvalPos, eigvalPos_lt_one, eigvalOne_def]
  · exact ⟨0, (zero_smul ℝ eigfunNeg).symm⟩

/-- Eigenspace of `linearizedPMap` at `eigvalZero = 0`. -/
theorem subScalar_ker_linearizedPMap_eigvalZero :
    (linearizedPMap.subScalar eigvalZero).ker = ℝ ∙ h1ValueL eigfunZero := by
  have hle : eigvalZero ≤ 1 := by rw [eigvalZero_def]; norm_num
  refine subScalar_ker_eq_span_of_eig linearizedOp_eigfunZero fun {u} hu ↦ ?_
  rcases eq_smul_of_linearizedOp_eq hle hu with
      ⟨h, _⟩ | ⟨_, hc⟩ | ⟨h, _⟩ | ⟨h, _⟩ | rfl
  · exfalso; linarith [eigvalNeg_lt_zero, eigvalZero_def]
  · exact hc
  · exfalso; linarith [zero_lt_eigvalPos, eigvalZero_def]
  · exfalso; linarith [eigvalZero_def, eigvalOne_def]
  · exact ⟨0, (zero_smul ℝ eigfunZero).symm⟩

/-- Eigenspace of `linearizedPMap` at `eigvalPos = (-1 + √5) / 2`. -/
theorem subScalar_ker_linearizedPMap_eigvalPos :
    (linearizedPMap.subScalar eigvalPos).ker = ℝ ∙ h1ValueL eigfunPos := by
  refine subScalar_ker_eq_span_of_eig linearizedOp_eigfunPos fun {u} hu ↦ ?_
  rcases eq_smul_of_linearizedOp_eq eigvalPos_lt_one.le hu with
      ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hc⟩ | ⟨h, _⟩ | rfl
  · exfalso; linarith [eigvalNeg_lt_eigvalPos]
  · exfalso; linarith [zero_lt_eigvalPos, eigvalZero_def]
  · exact hc
  · exfalso; linarith [eigvalPos_lt_one, eigvalOne_def]
  · exact ⟨0, (zero_smul ℝ eigfunPos).symm⟩

/-- Eigenspace of `linearizedPMap` at the threshold `eigvalOne = 1`. -/
theorem subScalar_ker_linearizedPMap_eigvalOne :
    (linearizedPMap.subScalar eigvalOne).ker = ℝ ∙ h1ValueL eigfunOne := by
  have hle : eigvalOne ≤ 1 := by rw [eigvalOne_def]
  refine subScalar_ker_eq_span_of_eig linearizedOp_eigfunOne fun {u} hu ↦ ?_
  rcases eq_smul_of_linearizedOp_eq hle hu with
      ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hc⟩ | rfl
  · exfalso; linarith [eigvalNeg_lt_eigvalPos, eigvalPos_lt_one, eigvalOne_def]
  · exfalso; linarith [eigvalZero_def, eigvalOne_def]
  · exfalso; linarith [eigvalPos_lt_one, eigvalOne_def]
  · exact hc
  · exact ⟨0, (zero_smul ℝ eigfunOne).symm⟩

private lemma h1ValueL_ne_zero_of_ne_zero {e : W1p (volume : Measure ℝ) ⊤ 2} (he : e ≠ 0) :
    h1ValueL e ≠ 0 := fun h0 ↦ he (h1ValueL_injective (by rwa [map_zero]))

/-- Discrete eigenvalues of `linearizedPMap` strictly below `1`. -/
theorem mem_pencilEigenvaluesBelow_linearizedPMap_one_iff (lam : ℝ) :
    lam ∈ LinearPMap.pencilEigenvaluesBelow linearizedPMap 1 ↔
      lam = eigvalNeg ∨ lam = eigvalZero ∨ lam = eigvalPos := by
  rw [LinearPMap.mem_pencilEigenvaluesBelow_iff]
  constructor
  · rintro ⟨hlt, hne⟩
    obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨u, rfl, hu⟩ := mem_ker_subScalar_linearizedPMap_iff.mp hf
    rcases eq_smul_of_linearizedOp_eq hlt.le hu with
        ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | rfl
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
    · exfalso; linarith [eigvalOne_def]
    · exact absurd (map_zero h1ValueL) hf0
  · rintro (rfl | rfl | rfl)
    · refine ⟨eigvalNeg_lt_eigvalPos.trans eigvalPos_lt_one, fun hbot ↦ ?_⟩
      rw [subScalar_ker_linearizedPMap_eigvalNeg, Submodule.span_singleton_eq_bot] at hbot
      exact h1ValueL_ne_zero_of_ne_zero eigfunNeg_ne_zero hbot
    · refine ⟨by rw [eigvalZero_def]; norm_num, fun hbot ↦ ?_⟩
      rw [subScalar_ker_linearizedPMap_eigvalZero, Submodule.span_singleton_eq_bot] at hbot
      exact h1ValueL_ne_zero_of_ne_zero eigfunZero_ne_zero hbot
    · refine ⟨eigvalPos_lt_one, fun hbot ↦ ?_⟩
      rw [subScalar_ker_linearizedPMap_eigvalPos, Submodule.span_singleton_eq_bot] at hbot
      exact h1ValueL_ne_zero_of_ne_zero eigfunPos_ne_zero hbot

/-- Quadratic-form coercivity on `H¹(ℝ)`: for every `u ∈ H¹(ℝ)` orthogonal in `L²(ℝ)` to
`eigfunNeg` and `eigfunZero`, `eigvalPos * ‖u‖_{L²}² ≤ B_{0,1}(u, u)`. -/
theorem eigvalPos_mul_norm_sq_le_linearizedForm_of_h1 (u : W1p (volume : Measure ℝ) ⊤ 2)
    (hneg : inner ℝ (h1ValueL u) (h1ValueL eigfunNeg) = 0)
    (hzero : inner ℝ (h1ValueL u) (h1ValueL eigfunZero) = 0) :
    eigvalPos * ‖h1ValueL u‖ ^ 2 ≤
      linearizedForm 0 1 (W1p.toRealFracSobolev (by norm_num) (by norm_num) u)
        (W1p.toRealFracSobolev (by norm_num) (by norm_num) u) := by
  classical
  let H := Lp ℝ 2 (volume : Measure ℝ)
  let S := sqrtSolitonMulCLM
  let P := linearizedPMap
  let c : ℝ := max 0 ((1 : ℝ)⁻¹ * ‖S.comp S‖ - 1) + 1
  have hc_bd : (1 : ℝ)⁻¹ * ‖S.comp S‖ - 1 < c := by
    dsimp [c]; linarith [le_max_right (0 : ℝ) ((1 : ℝ)⁻¹ * ‖S.comp S‖ - 1)]
  have hc_pos : 0 < c := by
    dsimp [c]; linarith [le_max_left (0 : ℝ) ((1 : ℝ)⁻¹ * ‖S.comp S‖ - 1)]
  have hΛc : 0 < eigvalPos + c := add_pos zero_lt_eigvalPos hc_pos
  have hP_sa : IsSelfAdjoint P := isSelfAdjoint_linearizedPMap
  have hδL : 0 < 1 + c - (1 : ℝ)⁻¹ * ‖S.comp S‖ := by linarith
  have hgapL : ∀ x : P.domain,
      (1 + c - (1 : ℝ)⁻¹ * ‖S.comp S‖) * ‖(x : H)‖ ^ 2 ≤
        c * ‖(x : H)‖ ^ 2 + inner ℝ (x : H) (P x) := by
    intro x
    let xv : H := x.1
    have hxA : xv ∈ freeHalfOpPMap.domain := by
      have h : xv ∈ linearizedPMap.domain := x.2
      rwa [linearizedPMap_domain] at h
    let xA : freeHalfOpPMap.domain := ⟨xv, hxA⟩
    have hg := freeHalfOpPMap_gap xA
    have hSS : inner ℝ (x : H) (S (S x)) ≤ ‖S.comp S‖ * ‖(x : H)‖ ^ 2 := by
      calc inner ℝ (x : H) (S (S x)) ≤ ‖(x : H)‖ * ‖(S.comp S) x‖ := real_inner_le_norm _ _
        _ ≤ ‖(x : H)‖ * (‖S.comp S‖ * ‖(x : H)‖) := by gcongr; exact (S.comp S).le_opNorm x
        _ = ‖S.comp S‖ * ‖(x : H)‖ ^ 2 := by ring
    have hmul : (1 : ℝ)⁻¹ * inner ℝ (x : H) (S (S x)) ≤ (1 : ℝ)⁻¹ * (‖S.comp S‖ * ‖(x : H)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hSS (by positivity)
    have hPx : P x = freeHalfOpPMap xA - (1 : ℝ)⁻¹ • S (S x) := by
      change LinearPMap.birmanSchwingerPencil freeHalfOpPMap S 1 x = _
      exact LinearPMap.birmanSchwingerPencil_apply freeHalfOpPMap S 1 x
    rw [hPx, inner_sub_right, real_inner_smul_right]
    linarith
  obtain ⟨hc_res, hW_sa, hW_pos, -⟩ :=
    LinearPMap.mem_resolventSet_neg_of_shifted_gap hP_sa hδL hgapL
  let W : H →L[ℝ] H := -P.resolvent (-c)
  let T := -W.complexifyL2
  have hT : IsSelfAdjoint T := (ContinuousLinearMap.isSelfAdjoint_complexifyL2_iff.mpr hW_sa).neg
  let a : ℝ := -(eigvalPos + c)⁻¹
  have ha_ess : a < ContinuousLinearMap.essentialInf T :=
    LinearPMap.neg_inv_lt_essentialInf_neg_resolvent not_finiteDimensional_lp_real
      isSelfAdjoint_freeHalfOpPMap one_pos freeHalfOpPMap_gap freeHalfOpInvCLM_freeHalfOpPMap
      isSelfAdjoint_sqrtSolitonMulCLM isCompactOperator_sqrtSolitonMulCLM_comp_freeHalfOpInvCLM
      one_pos hc_bd hΛc (Or.inl eigvalPos_lt_one)
  obtain ⟨hfin, hcorr⟩ := LinearPMap.realSpectrum_neg_resolvent_below_correspondence
    not_finiteDimensional_lp_real hP_sa.isFormalAdjoint hc_res hW_sa hW_pos hΛc ha_ess
  obtain ⟨_, _, hsub_eq, hfd_sup, _⟩ := hcorr hfin
  let V_R : Submodule ℝ H := ⨆ lam ∈ hfin.toFinset, (P.subScalar lam).ker
  have hVR_fd : FiniteDimensional ℝ V_R := hfd_sup
  have hVR_dom : ∀ v ∈ V_R, v ∈ P.domain := by
    have hle : V_R ≤ P.domain := iSup₂_le fun lam _ v hv ↦ by
      obtain ⟨xv, rfl, -⟩ := LinearPMap.mem_ker_iff.mp hv
      exact (LinearPMap.subScalar_domain P lam) ▸ xv.2
    exact fun v hv ↦ hle hv
  have hVR_inv : ∀ v (hv : v ∈ V_R), P ⟨v, hVR_dom v hv⟩ ∈ V_R := by
    intro v hv
    have hP0 : P ⟨0, P.domain.zero_mem⟩ ∈ V_R := by
      have h0eq : (⟨0, P.domain.zero_mem⟩ : P.domain) = 0 := rfl
      rw [h0eq, P.map_zero]
      exact V_R.zero_mem
    let Pv_sub : Submodule ℝ H :=
      { carrier := {z : H | ∃ hdom : z ∈ P.domain, P ⟨z, hdom⟩ ∈ V_R}
        zero_mem' := ⟨P.domain.zero_mem, hP0⟩
        add_mem' := fun ⟨hx, hPx⟩ ⟨hy, hPy⟩ ↦ ⟨P.domain.add_mem hx hy, by
          have : P ⟨_, P.domain.add_mem hx hy⟩ = P ⟨_, hx⟩ + P ⟨_, hy⟩ :=
            P.map_add ⟨_, hx⟩ ⟨_, hy⟩
          rw [this]; exact V_R.add_mem hPx hPy⟩
        smul_mem' := fun r x ⟨hx, hPx⟩ ↦ ⟨P.domain.smul_mem r hx, by
          have : P ⟨_, P.domain.smul_mem r hx⟩ = r • P ⟨_, hx⟩ := P.map_smul r ⟨_, hx⟩
          rw [this]; exact V_R.smul_mem r hPx⟩ }
    have hle : V_R ≤ Pv_sub := iSup₂_le fun lam hlam z hz ↦ by
      obtain ⟨xz, rfl, hxz⟩ := LinearPMap.mem_ker_iff.mp hz
      rw [LinearPMap.subScalar_apply, sub_eq_zero] at hxz
      have hdom : (xz : H) ∈ P.domain := (LinearPMap.subScalar_domain P lam) ▸ xz.2
      refine ⟨hdom, ?_⟩
      have hPz : P ⟨xz.1, hdom⟩ = lam • (xz : H) := hxz
      rw [hPz]
      exact V_R.smul_mem lam ((le_iSup₂ (f := fun l (_ : l ∈ hfin.toFinset) ↦
        (P.subScalar l).ker) lam hlam) hz)
    obtain ⟨_, hPv⟩ := hle hv
    exact hPv
  have hres_bd : ∀ y ∈ V_Rᗮ, inner ℝ y (W y) ≤ (eigvalPos + c)⁻¹ * ‖y‖ ^ 2 := by
    intro y hy
    have hyC : toLp 2 (Complexification.ofReal y) ∈
        (ContinuousLinearMap.spectralSubspaceBelow T hT a)ᗮ := by
      rw [show ContinuousLinearMap.spectralSubspaceBelow T hT a = V_R.complexifyL2 from hsub_eq,
        LinearPMap.orthogonal_complexifyL2_eq, Submodule.mem_complexifyL2]
      exact ⟨by simpa using hy, by simp⟩
    have hre := ContinuousLinearMap.le_re_inner_of_mem_orthogonal_spectralSubspaceBelow
      T hT a hyC
    rw [WithLp.complexification_norm_toLp_ofReal] at hre
    have hre_val : (inner ℂ (T (toLp 2 (Complexification.ofReal y)))
        (toLp 2 (Complexification.ofReal y))).re = -inner ℝ y (W y) := by
      change (inner ℂ ((-W.complexifyL2) (toLp 2 (Complexification.ofReal y)))
        (toLp 2 (Complexification.ofReal y))).re = -inner ℝ y (W y)
      rw [_root_.neg_apply, ContinuousLinearMap.complexifyL2_toLp_ofReal, inner_neg_left,
        Complex.neg_re, WithLp.complexification_re_inner]
      simp [real_inner_comm (W y)]
    rw [hre_val] at hre
    dsimp [a] at hre
    linarith
  have hu_orth : h1ValueL u ∈ V_Rᗮ := by
    have hVR_le : V_R ≤ (ℝ ∙ h1ValueL u)ᗮ := iSup₂_le fun lam hlam z hz ↦ by
      obtain ⟨hlt, hker_ne⟩ := hfin.mem_toFinset.mp hlam
      have hmem1 : lam ∈ LinearPMap.pencilEigenvaluesBelow linearizedPMap 1 :=
        ⟨hlt.trans eigvalPos_lt_one, hker_ne⟩
      rcases (mem_pencilEigenvaluesBelow_linearizedPMap_one_iff lam).mp hmem1 with rfl | rfl | rfl
      · rw [subScalar_ker_linearizedPMap_eigvalNeg] at hz
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
        rw [Submodule.mem_orthogonal]
        intro w hw
        obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hw
        rw [real_inner_smul_left, real_inner_smul_right, hneg, mul_zero, mul_zero]
      · rw [subScalar_ker_linearizedPMap_eigvalZero] at hz
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
        rw [Submodule.mem_orthogonal]
        intro w hw
        obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hw
        rw [real_inner_smul_left, real_inner_smul_right, hzero, mul_zero, mul_zero]
      · exfalso; exact lt_irrefl eigvalPos hlt
    rw [Submodule.mem_orthogonal]
    intro v hv
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ v).mp (hVR_le hv) (h1ValueL u)
      (Submodule.mem_span_singleton_self _)
  let x : P.domain := ⟨h1ValueL u, h1ValueL_mem_domain_linearizedPMap u⟩
  have hq := LinearPMap.quad_lower_of_resolvent_bound hP_sa.isFormalAdjoint hc_res hW_sa hW_pos
    hVR_dom hVR_inv (inv_pos.mpr hΛc) hres_bd x hu_orth
  rw [inv_inv, add_sub_cancel_right] at hq
  have hPx : P x = linearizedOp 0 1 u := linearizedPMap_apply_h1ValueL u
  change eigvalPos * ‖h1ValueL u‖ ^ 2 ≤ inner ℝ (h1ValueL u) (P x) at hq
  rw [hPx, real_inner_comm, inner_linearizedOp_eq_linearizedForm] at hq
  exact hq

/-- Density of `H¹(ℝ)` inside `H^{1/2}(ℝ)` via `W1p.toRealFracSobolev`. -/
theorem denseRange_toRealFracSobolev_half :
    DenseRange (W1p.toRealFracSobolev (E := ℝ) (s := 1 / 2) (by norm_num) (by norm_num)) := by
  let L : W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] RealFracSobolev ℝ (1 / 2) :=
    W1p.toRealFracSobolev (by norm_num) (by norm_num)
  have hrg : Set.range L = (LinearMap.range L.toLinearMap : Set (RealFracSobolev ℝ (1 / 2))) := rfl
  change Dense (Set.range L)
  rw [hrg, Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff]
  ext v
  rw [Submodule.mem_orthogonal, Submodule.mem_bot]
  refine ⟨fun hv ↦ ?_, fun h0 w _ ↦ by rw [h0, inner_zero_right]⟩
  let u : W1p (volume : Measure ℝ) ⊤ 2 := freeHalfOpInvH1 v.toLp
  have hmem : L u ∈ (LinearMap.range L.toLinearMap).topologicalClosure :=
    Submodule.le_topologicalClosure _ ⟨u, rfl⟩
  have h0 : inner ℝ (L u) v = 0 := hv _ hmem
  rw [real_inner_comm, RealFracSobolev.inner_def, ← inner_toLp_fracDerivOne1D v u] at h0
  have hLp : (L u).toLp = h1ValueL u :=
    Lp.ext (.of_forall fun x ↦
      (W1p.toLp_toRealFracSobolev_apply (by norm_num) (by norm_num) u x).trans
        (coeFn_h1ValueL u x).symm)
  rw [hLp, ← inner_add_right] at h0
  have hfree : h1ValueL u + fracDerivOne1D u = v.toLp := by
    have h1 : h1ValueL u = freeHalfOpInvCLM v.toLp := rfl
    rw [← freeHalfOpPMap_apply_h1ValueL u]
    have hsub : (⟨h1ValueL u, h1ValueL_mem_domain_freeHalfOpPMap u⟩ : freeHalfOpPMap.domain) =
        ⟨freeHalfOpInvCLM v.toLp, freeHalfOpInvCLM_mem_domain v.toLp⟩ := Subtype.ext h1
    rw [hsub, freeHalfOpPMap_freeHalfOpInvCLM]
  rw [add_comm (fracDerivOne1D u), hfree, real_inner_self_eq_norm_sq] at h0
  have hv0 : v.toLp = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  exact RealFracSobolev.toLp_injective (hv0.trans RealFracSobolev.toLp_zero.symm)

private lemma continuous_toLp_half :
    Continuous (fun w : RealFracSobolev ℝ (1 / 2) ↦ w.toLp) := by
  have heq : (fun w : RealFracSobolev ℝ (1 / 2) ↦ w.toLp) = RealFracSobolev.toLpCLM := by
    ext1 w; exact (RealFracSobolev.toLpCLM_apply w).symm
  rw [heq]
  exact RealFracSobolev.toLpCLM.continuous

private lemma continuous_linearizedForm_diag :
    Continuous (fun w : RealFracSobolev ℝ (1 / 2) ↦ linearizedForm 0 1 w w) := by
  let qLp := (memLp_scaledSoliton_top 0 1).toLp (scaledSoliton 0 1)
  have heq : (fun w : RealFracSobolev ℝ (1 / 2) ↦ linearizedForm 0 1 w w) =
      fun w ↦ ‖w‖ ^ 2 - inner ℝ (lpInftyMulL2 qLp w.toLp) w.toLp := by
    ext w
    rw [linearizedForm_def, one_mul, real_inner_self_eq_norm_sq,
      ← RealFracSobolev.fracSeminormSq_def, RealFracSobolev.norm_sq_eq, add_comm w.fracSeminormSq]
    congr 1
    rw [L2.inner_def]
    refine (integral_congr_ae ?_).symm
    filter_upwards [lpInftyMulL2_ae qLp w.toLp, (memLp_scaledSoliton_top 0 1).coeFn_toLp]
      with x hmul htop
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hmul, htop]; ring
  rw [heq]
  exact (continuous_norm.pow 2).sub
    (Continuous.inner ((lpInftyMulL2 qLp).continuous.comp continuous_toLp_half)
      continuous_toLp_half)

/-- **Spectral coercivity of `B_{0,1}` on `H^{1/2}(ℝ)`**: for every `v ∈ H^{1/2}(ℝ)` orthogonal in
`L²(ℝ)` to `eigfunNeg` and `eigfunZero`, `eigvalPos * ‖v‖_{L²}² ≤ B_{0,1}(v, v)`. -/
theorem eigvalPos_mul_norm_sq_le_linearizedForm (v : RealFracSobolev ℝ (1 / 2))
    (hneg : inner ℝ v.toLp (h1ValueL eigfunNeg) = 0)
    (hzero : inner ℝ v.toLp (h1ValueL eigfunZero) = 0) :
    eigvalPos * ‖v.toLp‖ ^ 2 ≤ linearizedForm 0 1 v v := by
  let L : W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] RealFracSobolev ℝ (1 / 2) :=
    W1p.toRealFracSobolev (by norm_num) (by norm_num)
  let eN := eigfunNeg
  let eZ := eigfunZero
  have heN_ne : ‖h1ValueL eN‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (h1ValueL_ne_zero_of_ne_zero eigfunNeg_ne_zero))
  have heZ_ne : ‖h1ValueL eZ‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (h1ValueL_ne_zero_of_ne_zero eigfunZero_ne_zero))
  have horth_NZ : inner ℝ (h1ValueL eN) (h1ValueL eZ) = 0 := by
    have hmemN : h1ValueL eN ∈ (linearizedPMap.subScalar eigvalNeg).ker := by
      rw [subScalar_ker_linearizedPMap_eigvalNeg]; exact Submodule.mem_span_singleton_self _
    have hmemZ : h1ValueL eZ ∈ (linearizedPMap.subScalar eigvalZero).ker := by
      rw [subScalar_ker_linearizedPMap_eigvalZero]; exact Submodule.mem_span_singleton_self _
    exact LinearPMap.inner_eq_zero_of_subScalar_ker isSelfAdjoint_linearizedPMap.isFormalAdjoint
      (by rw [eigvalZero_def]; exact eigvalNeg_lt_zero.ne) hmemN hmemZ
  have hv_cl : v ∈ closure (Set.range L) := denseRange_toRealFracSobolev_half v
  obtain ⟨w_seq, hw_mem, hw_lim⟩ := mem_closure_iff_seq_limit.mp hv_cl
  choose u hu_eq using hw_mem
  have hu_lim : Tendsto (fun n ↦ L (u n)) atTop (𝓝 v) := by
    simpa only [hu_eq] using hw_lim
  have hu_val : ∀ w : W1p (volume : Measure ℝ) ⊤ 2, (L w).toLp = h1ValueL w := fun w ↦
    Lp.ext (.of_forall fun x ↦
      (W1p.toLp_toRealFracSobolev_apply (by norm_num) (by norm_num) w x).trans
        (coeFn_h1ValueL w x).symm)
  let cN : ℕ → ℝ := fun n ↦ inner ℝ ((L (u n)).toLp) (h1ValueL eN) / ‖h1ValueL eN‖ ^ 2
  let cZ : ℕ → ℝ := fun n ↦ inner ℝ ((L (u n)).toLp) (h1ValueL eZ) / ‖h1ValueL eZ‖ ^ 2
  let u' : ℕ → W1p (volume : Measure ℝ) ⊤ 2 := fun n ↦ u n - cN n • eN - cZ n • eZ
  have hu'_orth : ∀ n : ℕ, inner ℝ (h1ValueL (u' n)) (h1ValueL eN) = 0 ∧
      inner ℝ (h1ValueL (u' n)) (h1ValueL eZ) = 0 := fun n ↦ by
    dsimp [u']
    rw [map_sub, map_sub, map_smul, map_smul]
    refine ⟨?_, ?_⟩
    · rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq,
        show inner ℝ (h1ValueL eZ) (h1ValueL eN) = 0 by rw [real_inner_comm]; exact horth_NZ,
        mul_zero, sub_zero, ← hu_val (u n)]
      dsimp [cN]; rw [div_mul_cancel₀ _ heN_ne, sub_self]
    · rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        horth_NZ, mul_zero, sub_zero, real_inner_self_eq_norm_sq, ← hu_val (u n)]
      dsimp [cZ]; rw [div_mul_cancel₀ _ heZ_ne, sub_self]
  have hu_lp : Tendsto (fun n ↦ (L (u n)).toLp) atTop (𝓝 v.toLp) :=
    (continuous_toLp_half.tendsto v).comp hu_lim
  have hcN_lim : Tendsto cN atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ inner ℝ ((L (u n)).toLp) (h1ValueL eN)) atTop (𝓝 0) := by
      have h2 := Filter.Tendsto.inner (𝕜 := ℝ) hu_lp (tendsto_const_nhds (x := h1ValueL eN))
      rwa [hneg] at h2
    simpa [zero_div] using h1.div_const (‖h1ValueL eN‖ ^ 2)
  have hcZ_lim : Tendsto cZ atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ inner ℝ ((L (u n)).toLp) (h1ValueL eZ)) atTop (𝓝 0) := by
      have h2 := Filter.Tendsto.inner (𝕜 := ℝ) hu_lp (tendsto_const_nhds (x := h1ValueL eZ))
      rwa [hzero] at h2
    simpa [zero_div] using h1.div_const (‖h1ValueL eZ‖ ^ 2)
  have hu'_lim : Tendsto (fun n ↦ L (u' n)) atTop (𝓝 v) := by
    have heq : (fun n ↦ L (u' n)) = fun n ↦ L (u n) - cN n • L eN - cZ n • L eZ := by
      ext n; simp [u']
    rw [heq]
    simpa using (hu_lim.sub (hcN_lim.smul_const (L eN))).sub (hcZ_lim.smul_const (L eZ))
  have hstep : ∀ n : ℕ,
      eigvalPos * ‖(L (u' n)).toLp‖ ^ 2 ≤ linearizedForm 0 1 (L (u' n)) (L (u' n)) := fun n ↦ by
    rw [hu_val (u' n)]
    exact eigvalPos_mul_norm_sq_le_linearizedForm_of_h1 (u' n) (hu'_orth n).1 (hu'_orth n).2
  have hL_cont : Continuous (fun w : RealFracSobolev ℝ (1 / 2) ↦ eigvalPos * ‖w.toLp‖ ^ 2) :=
    continuous_const.mul ((continuous_norm.comp continuous_toLp_half).pow 2)
  exact le_of_tendsto_of_tendsto (hL_cont.tendsto v |>.comp hu'_lim)
    (continuous_linearizedForm_diag.tendsto v |>.comp hu'_lim) (.of_forall hstep)

end BenjaminOno
