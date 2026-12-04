module

public import PaperLib.Geometry.BoundedSymmetricDomain.BergmanKernel
public import Mathlib.MeasureTheory.Measure.Haar.Unique

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Biholomorphic Covariance, Zero Preservation, and Unit-Disk Bergman Kernels

Develops the cross-domain biholomorphic transformation law
`Complex.bergmanKernel_eq_of_isBiholomorphicOn`, continuous linear equivalence invariance
`Complex.bergmanKernel_eq_comp_continuousLinearEquiv`, Haar measure scaling and isometric transfer,
zero-preservation and non-vanishing invariance across biholomorphically equivalent open domains
in finite-dimensional complex inner product spaces, volume coincidence for `PiLp 2` products,
removable isolated point singularities for $L^2$ planar holomorphic functions, explicit unit-disk
and punctured-unit-disk Bergman kernels, and `[Nontrivial]` / sharpness witnesses.

## Main declarations

* `Complex.det_fderiv_ne_zero_of_isBiholomorphicOn`,
  `Complex.PartialBiholomorphism.det_fderiv_ne_zero`,
  `Complex.bergmanKernel_eq_of_isBiholomorphicOn`,
  `Complex.bergmanKernel_of_partialBiholomorphism`,
  `Complex.bergmanKernel_eq_comp_continuousLinearEquiv`: nonvanishing of the complex Jacobian
  determinant for biholomorphic maps, cross-domain biholomorphic covariance, and measure-preserving
  continuous linear equivalence invariance.
* `Complex.bergmanKernel_smul`, `Complex.bergmanKernel_eq_inv_addHaarScalarFactor_mul`,
  `Complex.bergmanKernel_comp_linearIsometryEquiv`, `Complex.piLpMeasure_volume_eq`,
  `Complex.bergmanKernel_volume_piLp`: Haar measure scaling, linear-isometric volume invariance,
  and identification of `Complex.piLpMeasure` with Lebesgue `volume` on `PiLp 2`.
* `Complex.bergmanKernel_eq_zero_iff_of_isBiholomorphicOn`,
  `Complex.bergmanKernel_ne_zero_iff_of_isBiholomorphicOn`,
  `Complex.exists_bergmanKernel_eq_zero_iff_of_isBiholomorphicOn`,
  `Complex.forall_bergmanKernel_ne_zero_iff_of_isBiholomorphicOn`,
  `Complex.exists_bergmanKernel_eq_zero_iff_of_isBiholomorphicEquiv`,
  `Complex.forall_bergmanKernel_ne_zero_iff_of_isBiholomorphicEquiv`: pointwise and global
  preservation of zeros and non-vanishing of the Bergman kernel under biholomorphic maps and
  equivalences across arbitrary additive Haar measures.
* `Complex.exists_differentiableOn_eqOn_of_memLp_diff_singleton`,
  `Complex.bergmanKernel_diff_singleton`, `Complex.bergmanKernel_unitDisk_eq_inv_pi_mul`,
  `Complex.bergmanKernel_unitDisk_ne_zero`, `Complex.bergmanKernel_puncturedUnitDisk`,
  `Complex.bergmanKernel_puncturedUnitDisk_ne_zero`: removable isolated point singularities for
  $L^2$ planar holomorphic functions and explicit non-vanishing Bergman kernels on the unit disk
  and punctured unit disk.
* `Complex.exists_bergmanKernel_of_isBiholomorphicOn_det_ne_one`,
  `Complex.exists_not_bergmanKernel_of_surjOn_det_ne_zero`: `[Nontrivial]` non-vacuity and
  injectivity-sharpness witnesses.
-/

@[expose] public section

open Bornology ComplexConjugate Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Complex

/-! ### Complex Jacobian nonvanishing and biholomorphism covariance -/

section JacobianNonvanishing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The complex Jacobian determinant of a biholomorphic map between open subsets `U, V ⊆ E` is
nonzero at every point of `U`. -/
theorem det_fderiv_ne_zero_of_isBiholomorphicOn {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    {φ : E → E} (hφ : IsBiholomorphicOn φ U V) {z : E} (hz : z ∈ U) :
    LinearMap.det (fderiv ℂ φ z).toLinearMap ≠ 0 := by
  obtain ⟨hφd, hbij, ψ, hψd, hleft, hright⟩ := isBiholomorphicOn_iff.mp hφ
  have hψmaps : MapsTo ψ V U := fun w hw ↦ by
    obtain ⟨x, hx, rfl⟩ := hbij.surjOn hw
    simpa only [hleft hx] using hx
  let L : E ≃L[ℂ] E := fderivEquivOfOpen hU hV hbij.mapsTo hψmaps hleft hright hφd hψd hz
  have hL : (L.toLinearEquiv : E →ₗ[ℂ] E) = (fderiv ℂ φ z).toLinearMap :=
    LinearMap.ext fun v ↦
      fderivEquivOfOpen_apply hU hV hbij.mapsTo hψmaps hleft hright hφd hψd hz v
  simpa only [hL] using L.toLinearEquiv.isUnit_det'.ne_zero

/-- The complex Jacobian determinant of a bundled partial biholomorphism `e` on `E` is nonzero at
every point of `e.source`. -/
theorem PartialBiholomorphism.det_fderiv_ne_zero (e : PartialBiholomorphism E E)
    {z : E} (hz : z ∈ e.source) :
    LinearMap.det (fderiv ℂ e z).toLinearMap ≠ 0 :=
  det_fderiv_ne_zero_of_isBiholomorphicOn e.open_source e.open_target e.toIsBiholomorphicOn hz

end JacobianNonvanishing

private lemma differentiableOn_det_fderiv_bihol {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {φ : E → E} {U : Set E} (hU : IsOpen U)
    (hφ : DifferentiableOn ℂ φ U) :
    DifferentiableOn ℂ (fun x ↦ LinearMap.det (fderiv ℂ φ x).toLinearMap) U := fun x hx ↦ by
  have hc2 : ContDiffAt ℂ 2 φ x := (hφ.contDiffOn_of_finiteDimensional hU).contDiffAt
    (hU.mem_nhds hx)
  exact (((ContinuousLinearMap.contDiff_det (𝕜 := ℂ) (E := E) (r := 1)).differentiable one_ne_zero
    (fderiv ℂ φ x)).comp x ((hc2.fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero)).differentiableWithinAt

private lemma abs_det_fderiv_real_eq_norm_sq_bihol {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {φ : E → E} {x : E} (hd : DifferentiableAt ℂ φ x) :
    |(fderiv ℝ φ x).det| = ‖LinearMap.det (fderiv ℂ φ x).toLinearMap‖ ^ 2 := by
  rw [hd.fderiv_restrictScalars ℝ, ContinuousLinearMap.det, ContinuousLinearMap.coe_restrictScalars,
    LinearMap.det_restrictScalars_eq_normSq, normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]

private lemma measurePreserving_restrict_of_equiv {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {e : α ≃ᵐ β}
    (hmp : MeasurePreserving e μ ν) {s : Set α} {t : Set β} (ht : MeasurableSet t)
    (hst : e ⁻¹' t = s) : MeasurePreserving e (μ.restrict s) (ν.restrict t) :=
  ⟨e.measurable, Measure.ext fun u hu ↦ by
    rw [e.map_apply, Measure.restrict_apply (e.measurable hu), Measure.restrict_apply hu, ← hst,
      ← preimage_inter, hmp.measure_preimage (hu.inter ht).nullMeasurableSet]⟩

section PartialBiholomorphismKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma memLp_pullback_of_bihol {μ : Measure E} [μ.IsAddHaarMeasure] {U V : Set E}
    (hU : IsOpen U) {φ : E → E} (hφ : IsBiholomorphicOn φ U V) {h : E → ℂ}
    (hh : DifferentiableOn ℂ h V) (hm : MemLp h 2 (μ.restrict V)) :
    MemLp (fun x ↦ h (φ x) * LinearMap.det (fderiv ℂ φ x).toLinearMap) 2 (μ.restrict U) := by
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  obtain ⟨hφd, hbij, -, -, -, -⟩ := isBiholomorphicOn_iff.mp hφ
  let P : E → ℂ := fun x ↦ h (φ x) * LinearMap.det (fderiv ℂ φ x).toLinearMap
  have hPm : AEStronglyMeasurable P (μ.restrict U) := ((hh.comp hφd hbij.mapsTo).mul
    (differentiableOn_det_fderiv_bihol hU hφd)).continuousOn.aestronglyMeasurable hU.measurableSet
  rw [memLp_two_iff_integrable_sq_norm hPm]
  have hsq_h : IntegrableOn (fun y ↦ ‖h y‖ ^ 2) (φ '' U) μ := by
    rw [hbij.image_eq]; exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hjac := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hU.measurableSet (fun x
    hx ↦ ((hφd.differentiableAt (hU.mem_nhds hx)).restrictScalars ℝ).hasFDerivAt
      |>.hasFDerivWithinAt) hbij.injOn (fun y ↦ ‖h y‖ ^ 2)).mp hsq_h
  refine hjac.congr_fun (fun x hx ↦ ?_) hU.measurableSet; dsimp only
  rw [abs_det_fderiv_real_eq_norm_sq_bihol (hφd.differentiableAt (hU.mem_nhds hx)), smul_eq_mul]
  simp only [P, norm_mul, mul_pow, mul_comm]

/-- **Bergman kernel transformation law under biholomorphic maps**: for open `U, V ⊆ E` and
`hφ : IsBiholomorphicOn φ U V`, `K_U(z, w) = K_V(φ z, φ w) * (det dφ_z * conj (det dφ_w))`. -/
theorem bergmanKernel_eq_of_isBiholomorphicOn {μ : Measure E} [μ.IsAddHaarMeasure] {U V : Set E}
    (hU : IsOpen U) (hV : IsOpen V) {φ : E → E} (hφ : IsBiholomorphicOn φ U V) {z w : E}
    (hz : z ∈ U) (hw : w ∈ U) :
    bergmanKernel μ U z w = bergmanKernel μ V (φ z) (φ w) * (LinearMap.det (fderiv ℂ φ
      z).toLinearMap * conj (LinearMap.det (fderiv ℂ φ w).toLinearMap)) := by
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  obtain ⟨ψ, hψ_bihol, hleft, hright⟩ := hφ.exists_symm
  obtain ⟨hφd, hbij, -, -, -, -⟩ := isBiholomorphicOn_iff.mp hφ
  obtain ⟨hψd, hψbij, -, -, -, -⟩ := isBiholomorphicOn_iff.mp hψ_bihol
  let J : E → ℂ := fun x ↦ LinearMap.det (fderiv ℂ φ x).toLinearMap
  let Jψ : E → ℂ := fun y ↦ LinearMap.det (fderiv ℂ ψ y).toLinearMap
  have hJ_mul : ∀ x ∈ U, Jψ (φ x) * J x = 1 := fun x hx ↦ by
    let L := fderivEquivOfOpen hU hV hbij.mapsTo hψbij.mapsTo hleft hright hφd hψd hx
    have hcomp : (fderiv ℂ ψ (φ x)).toLinearMap.comp (fderiv ℂ φ x).toLinearMap = LinearMap.id :=
      LinearMap.ext fun v ↦ by
        change fderiv ℂ ψ (φ x) (fderiv ℂ φ x v) = v
        rw [← fderivEquivOfOpen_apply hU hV hbij.mapsTo hψbij.mapsTo hleft hright hφd hψd hx, ←
          fderivEquivOfOpen_symm_apply hU hV hbij.mapsTo hψbij.mapsTo hleft hright hφd hψd hx]
        exact L.symm_apply_apply v
    simpa [J, Jψ, LinearMap.det_comp] using congrArg LinearMap.det hcomp
  have hJ_ne : ∀ x ∈ U, J x ≠ 0 := fun x hx h0 ↦ zero_ne_one ((mul_eq_zero_of_right (Jψ (φ x))
    h0).symm.trans (hJ_mul x hx))
  have hφw : φ w ∈ V := hbij.mapsTo hw; let kφw : E → ℂ := fun y ↦ bergmanKernel μ V y (φ w)
  let g : E → ℂ := fun x ↦ kφw (φ x) * (J x * conj (J w))
  have hg_eq : g = fun x ↦ (kφw (φ x) * J x) * conj (J w) := by ext x; ring
  have hgd : DifferentiableOn ℂ g U := hg_eq ▸ (((differentiableOn_bergmanKernel_left (μ := μ) hV
    hφw).comp hφd hbij.mapsTo |>.mul (differentiableOn_det_fderiv_bihol hU hφd)).mul_const _)
  have hgm : MemLp g 2 (μ.restrict U) := hg_eq ▸ (memLp_pullback_of_bihol hU hφ
    (differentiableOn_bergmanKernel_left (μ := μ) hV hφw)
    (memLp_bergmanKernel_left (μ := μ) hV hφw)).mul_const _
  refine eq_bergmanKernel_of_reproducing hU hw hgd hgm (fun f hfd hfm ↦ ?_) z hz
  let F : E → ℂ := fun y ↦ f (ψ y) * Jψ y
  have hFd : DifferentiableOn ℂ F V := (hfd.comp hψd hψbij.mapsTo).mul
    (differentiableOn_det_fderiv_bihol hV hψd)
  have hrep_F : ∫ y in V, bergmanKernel μ V (φ w) y * F y ∂μ = f w * (J w)⁻¹ := by
    rw [integral_bergmanKernel_mul_eq hV hφw hFd (memLp_pullback_of_bihol hV hψ_bihol hfd hfm)]
    dsimp only [F]; rw [hleft hw, eq_inv_of_mul_eq_one_left (hJ_mul w hw)]
  have hchg : ∫ y in V, bergmanKernel μ V (φ w) y * F y ∂μ =
      ∫ x in U, conj (kφw (φ x) * J x) * f x ∂μ := by
    have himg := integral_image_eq_integral_abs_det_fderiv_smul μ hU.measurableSet (fun x hx ↦
      ((hφd.differentiableAt (hU.mem_nhds hx)).restrictScalars ℝ).hasFDerivAt
        |>.hasFDerivWithinAt) hbij.injOn (fun y ↦ bergmanKernel μ V (φ w) y * F y)
    rw [hbij.image_eq] at himg; rw [himg]; refine setIntegral_congr_fun hU.measurableSet fun x hx ↦
      ?_
    have hnormJ : ((‖LinearMap.det (fderiv ℂ φ x).toLinearMap‖ ^ 2 : ℝ) : ℂ) = conj (J x) * J x :=
      by dsimp only [J]; rw [mul_comm, mul_conj, normSq_eq_norm_sq]
    rw [abs_det_fderiv_real_eq_norm_sq_bihol (hφd.differentiableAt (hU.mem_nhds hx)), real_smul,
      hnormJ, bergmanKernel_conj_symm μ V (φ x) (φ w)]
    dsimp only [F, kφw]; rw [hleft hx, eq_inv_of_mul_eq_one_left (hJ_mul x hx), map_mul]
    calc (conj (J x) * J x) * (conj (bergmanKernel μ V (φ x) (φ w)) * (f x * (J x)⁻¹))
        = (conj (bergmanKernel μ V (φ x) (φ w)) * conj (J x)) * f x * (J x * (J x)⁻¹) := by ring
      _ = (conj (bergmanKernel μ V (φ x) (φ w)) * conj (J x)) * f x := by
            rw [mul_inv_cancel₀ (hJ_ne x hx), mul_one]
  have hgoal : ∀ x ∈ U, conj (g x) * f x = J w * (conj (kφw (φ x) * J x) * f x) := fun x _ ↦ by
    simp only [g, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
  rw [setIntegral_congr_fun hU.measurableSet hgoal, integral_const_mul, ← hchg, hrep_F, mul_comm (f
    w), ← mul_assoc, mul_inv_cancel₀ (hJ_ne w hw), one_mul]

/-- **Bergman kernel transformation law for a bundled partial biholomorphism** `e` on `E`. -/
theorem bergmanKernel_of_partialBiholomorphism {μ : Measure E} [μ.IsAddHaarMeasure]
    (e : PartialBiholomorphism E E) {z w : E} (hz : z ∈ e.source) (hw : w ∈ e.source) :
    bergmanKernel μ e.source z w =
      bergmanKernel μ e.target (e z) (e w) *
        (LinearMap.det (fderiv ℂ e z).toLinearMap *
          conj (LinearMap.det (fderiv ℂ e w).toLinearMap)) :=
  bergmanKernel_eq_of_isBiholomorphicOn e.open_source e.open_target e.toIsBiholomorphicOn hz hw

/-- Invariance of the Bergman kernel under a measure-preserving continuous `ℂ`-linear equivalence
`L : E₁ ≃L[ℂ] E₂`. -/
theorem bergmanKernel_eq_comp_continuousLinearEquiv {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [FiniteDimensional ℂ E₂] [MeasurableSpace E₂]
    [BorelSpace E₂] {μ₁ : Measure E₁} {μ₂ : Measure E₂} [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure]
    (L : E₁ ≃L[ℂ] E₂) (hmp : MeasurePreserving L μ₁ μ₂) {U₁ : Set E₁} {U₂ : Set E₂} (hU₁ : IsOpen
    U₁) (hU₂ : IsOpen U₂) (hmem : ∀ x, x ∈ U₁ ↔ L x ∈ U₂) {z w : E₁} (hz : z ∈ U₁) (hw : w ∈ U₁) :
    bergmanKernel μ₁ U₁ z w = bergmanKernel μ₂ U₂ (L z) (L w) := by
  let e : E₁ ≃ᵐ E₂ := L.toHomeomorph.toMeasurableEquiv
  have hmp_U : MeasurePreserving e (μ₁.restrict U₁) (μ₂.restrict U₂) :=
    measurePreserving_restrict_of_equiv (e := e) hmp hU₂.measurableSet (Set.ext fun x ↦ (hmem
    x).symm)
  have hLw : L w ∈ U₂ := (hmem w).mp hw; let g : E₁ → ℂ := fun x ↦ bergmanKernel μ₂ U₂ (L x) (L w)
  have hgd : DifferentiableOn ℂ g U₁ := (differentiableOn_bergmanKernel_left (μ := μ₂) hU₂
    hLw).comp L.differentiable.differentiableOn fun x hx ↦ (hmem x).mp hx
  have hgm : MemLp g 2 (μ₁.restrict U₁) := (memLp_bergmanKernel_left (μ := μ₂) hU₂
    hLw).comp_measurePreserving hmp_U
  refine eq_bergmanKernel_of_reproducing hU₁ hw hgd hgm (fun f hfd hfm ↦ ?_) z hz
  let f₂ : E₂ → ℂ := fun y ↦ f (L.symm y)
  have hf₂d : DifferentiableOn ℂ f₂ U₂ := hfd.comp L.symm.differentiable.differentiableOn fun y hy
    ↦ (hmem (L.symm y)).mpr (by simpa using hy)
  have hint : ∫ x in U₁, conj (g x) * f x ∂μ₁ = ∫ y in U₂, bergmanKernel μ₂ U₂ (L w) y * f₂ y ∂μ₂ :=
    (integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only [g, f₂, e]; rw [← bergmanKernel_conj_symm μ₂ U₂ (L x) (L w),
        Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph,
        L.symm_apply_apply])).trans
      (hmp_U.integral_comp e.measurableEmbedding (fun y ↦ bergmanKernel μ₂ U₂ (L w) y * f₂ y))
  rw [hint, integral_bergmanKernel_mul_eq hU₂ hLw hf₂d (hfm.comp_measurePreserving hmp_U.symm)]
  simp [f₂]

end PartialBiholomorphismKernel

/-! ### Haar measure scaling, isometric transfer, and `PiLp 2` volume -/

section HaarScalingAndEquiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Scaling an additive Haar measure `μ` by a nonzero nonnegative real `c` scales the Bergman
kernel by `(c : ℂ)⁻¹`. -/
theorem bergmanKernel_smul (μ : Measure E) [μ.IsAddHaarMeasure] {c : ℝ≥0} (hc : c ≠ 0)
    (U : Set E) (z w : E) :
    bergmanKernel (c • μ) U z w = ((c : ℝ) : ℂ)⁻¹ * bergmanKernel μ U z w := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  have hc_pos : 0 < c := pos_iff_ne_zero.mpr hc
  have hsmul_haar : (c • μ).IsAddHaarMeasure := Measure.IsAddHaarMeasure.nnreal_smul μ hc
  by_cases h : IsOpen U ∧ z ∈ U ∧ w ∈ U
  · rcases h with ⟨hU, hz, hw⟩
    let g : E → ℂ := fun x ↦ ((c : ℝ) : ℂ)⁻¹ * bergmanKernel μ U x w
    have hgd : DifferentiableOn ℂ g U :=
      (differentiableOn_bergmanKernel_left (μ := μ) hU hw).const_mul _
    have hgm : MemLp g 2 ((c • μ).restrict U) := by
      rw [Measure.restrict_smul]
      exact ((memLp_bergmanKernel_left (μ := μ) hU hw).const_mul _).smul_measure_nnreal
    refine eq_bergmanKernel_of_reproducing (μ := c • μ) hU hw hgd hgm (fun f hfd hfm ↦ ?_) z hz
    have hfm_μ : MemLp f 2 (μ.restrict U) := by
      have hres : μ.restrict U = c⁻¹ • (c • μ).restrict U := by
        rw [Measure.restrict_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [hres]
      exact hfm.smul_measure_nnreal
    have hgoal : ∀ x ∈ U, conj (g x) * f x =
        ((c : ℝ) : ℂ)⁻¹ * (bergmanKernel μ U w x * f x) := fun x _ ↦ by
      dsimp only [g]
      rw [map_mul, map_inv₀, conj_ofReal, bergmanKernel_conj_symm μ U x w, mul_assoc]
    rw [setIntegral_congr_fun hU.measurableSet hgoal, integral_const_mul,
      Measure.restrict_smul, integral_smul_nnreal_measure, NNReal.smul_def, real_smul,
      integral_bergmanKernel_mul_eq hU hw hfd hfm_μ, ← mul_assoc,
      inv_mul_cancel₀ (ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr hc)), one_mul]
  · have h' : ¬(IsOpen U ∧ z ∈ U ∧ w ∈ U) := h
    by_cases hU : IsOpen U
    · by_cases hz : z ∈ U
      · have hw : w ∉ U := fun hw ↦ h' ⟨hU, hz, hw⟩
        rw [bergmanKernel_of_notMem_right _ z hw, bergmanKernel_of_notMem_right _ z hw, mul_zero]
      · rw [bergmanKernel_of_notMem_left _ hz w, bergmanKernel_of_notMem_left _ hz w, mul_zero]
    · have h1 : ¬(IsOpen U ∧ (c • μ).IsAddHaarMeasure ∧ z ∈ U ∧ w ∈ U) := fun h1 ↦ hU h1.1
      have h2 : ¬(IsOpen U ∧ μ.IsAddHaarMeasure ∧ z ∈ U ∧ w ∈ U) := fun h2 ↦ hU h2.1
      simp only [bergmanKernel_def, h1, h2, ↓reduceDIte, mul_zero]

/-- Any two additive Haar measures `μ₁, μ₂` on `E` have Bergman kernels differing by the
reciprocal of `Measure.addHaarScalarFactor μ₁ μ₂`. -/
theorem bergmanKernel_eq_inv_addHaarScalarFactor_mul (μ₁ μ₂ : Measure E)
    [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure] (U : Set E) (z w : E) :
    bergmanKernel μ₁ U z w =
      ((Measure.addHaarScalarFactor μ₁ μ₂ : ℝ) : ℂ)⁻¹ * bergmanKernel μ₂ U z w := by
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  have hfac_pos : 0 < Measure.addHaarScalarFactor μ₁ μ₂ :=
    Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ₁ μ₂
  conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul μ₁ μ₂]
  exact bergmanKernel_smul μ₂ hfac_pos.ne' U z w

/-- Invariance of the canonical `volume` Bergman kernel under a `ℂ`-linear isometry equivalence
`L : E₁ ≃ₗᵢ[ℂ] E₂`. -/
theorem bergmanKernel_comp_linearIsometryEquiv {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℂ E₁] [InnerProductSpace ℝ E₁]
    [FiniteDimensional ℂ E₁] [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [InnerProductSpace ℝ E₂]
    [FiniteDimensional ℂ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    (L : E₁ ≃ₗᵢ[ℂ] E₂) {U : Set E₁} (hU : IsOpen U) {z w : E₁} (hz : z ∈ U) (hw : w ∈ U) :
    bergmanKernel volume U z w = bergmanKernel volume (L '' U) (L z) (L w) := by
  let Lℝ : E₁ ≃ₗᵢ[ℝ] E₂ := { L.toLinearEquiv.restrictScalars ℝ with norm_map' := L.norm_map }
  have hmp : MeasurePreserving L.toContinuousLinearEquiv volume volume :=
    Lℝ.measurePreserving
  have hU_img : IsOpen (L '' U) := L.toHomeomorph.isOpenMap U hU
  exact bergmanKernel_eq_comp_continuousLinearEquiv L.toContinuousLinearEquiv hmp hU hU_img
    (fun x ↦ L.injective.mem_set_image.symm) hz hw

/-- On a finite `L²` product `PiLp 2 E` of finite-dimensional real inner product spaces, the
product Haar measure `Complex.piLpMeasure (fun i ↦ volume)` coincides with the canonical inner
product `volume`. -/
theorem piLpMeasure_volume_eq {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] :
    piLpMeasure (fun i ↦ (volume : Measure (E i))) = (volume : Measure (PiLp 2 E)) := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (∀ i, E i))
      (Measure.pi fun i ↦ (volume : Measure (E i))) (volume : Measure (PiLp 2 E)) :=
    (PiLp.volume_preserving_symm_measurableEquiv_toLp E).symm
  rw [piLpMeasure_def]
  exact hmp.map_eq

/-- **Multiplicativity of product Bergman kernels for canonical `volume`**: on `PiLp 2 E`, the
`volume` Bergman kernel of a product of open domains factors as the product of the coordinate
`volume` Bergman kernels. -/
theorem bergmanKernel_volume_piLp {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℂ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    {U : ∀ i, Set (E i)} (hU : ∀ i, IsOpen (U i)) {z w : PiLp 2 E}
    (hz : ∀ i, z i ∈ U i) (hw : ∀ i, w i ∈ U i) :
    bergmanKernel volume {x : PiLp 2 E | ∀ i, x i ∈ U i} z w =
      ∏ i, bergmanKernel volume (U i) (z i) (w i) := by
  rw [← piLpMeasure_volume_eq]
  exact bergmanKernel_piLp (fun i ↦ (volume : Measure (E i))) hU hz hw

end HaarScalingAndEquiv

/-! ### Preservation of zeros and non-vanishing under biholomorphisms -/

section ZeroPreservation

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [FiniteDimensional ℂ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂]

/-- **Pointwise zero-preservation under biholomorphisms**: if `φ : E₁ → E₂` is biholomorphic
from open `U ⊆ E₁` onto open `V ⊆ E₂` and `μ₁, μ₂` are additive Haar measures, then
`bergmanKernel μ₁ U z w = 0 ↔ bergmanKernel μ₂ V (φ z) (φ w) = 0` for all `z, w ∈ U`. -/
theorem bergmanKernel_eq_zero_iff_of_isBiholomorphicOn {μ₁ : Measure E₁} {μ₂ : Measure E₂}
    [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure] {U : Set E₁} {V : Set E₂}
    (hU : IsOpen U) (hV : IsOpen V) {φ : E₁ → E₂} (hφ : IsBiholomorphicOn φ U V)
    {z w : E₁} (hz : z ∈ U) (hw : w ∈ U) :
    bergmanKernel μ₁ U z w = 0 ↔ bergmanKernel μ₂ V (φ z) (φ w) = 0 := by
  have : FiniteDimensional ℝ E₁ := Module.Finite.trans ℂ E₁
  have : FiniteDimensional ℝ E₂ := Module.Finite.trans ℂ E₂
  have hdim : Module.finrank ℂ E₁ = Module.finrank ℂ E₂ := hφ.finrank_eq hU hV ⟨z, hz⟩
  let L : E₁ ≃L[ℂ] E₂ :=
    ((stdOrthonormalBasis ℂ E₁).equiv (stdOrthonormalBasis ℂ E₂)
      (finCongr hdim)).toContinuousLinearEquiv
  let ν : Measure E₁ := μ₂.map L.symm
  have hν_haar : ν.IsAddHaarMeasure := L.symm.isAddHaarMeasure_map μ₂
  have hmp : MeasurePreserving L.symm μ₂ ν :=
    L.symm.continuous.measurable.measurePreserving μ₂
  have hL_symm_open : IsOpen (L.symm '' V) := L.symm.toHomeomorph.isOpenMap V hV
  have hLφ : IsBiholomorphicOn (L.symm ∘ φ) U (L.symm '' V) :=
    (L.symm.isBiholomorphicOn V).comp hφ
  have hJ_z : LinearMap.det (fderiv ℂ (L.symm ∘ φ) z).toLinearMap ≠ 0 :=
    det_fderiv_ne_zero_of_isBiholomorphicOn hU hL_symm_open hLφ hz
  have hJ_w : conj (LinearMap.det (fderiv ℂ (L.symm ∘ φ) w).toLinearMap) ≠ 0 :=
    (map_ne_zero (starRingEnd ℂ)).mpr
      (det_fderiv_ne_zero_of_isBiholomorphicOn hU hL_symm_open hLφ hw)
  have hfac : ((Measure.addHaarScalarFactor μ₁ ν : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr
      (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ₁ ν).ne'))
  have hbij := (isBiholomorphicOn_iff.mp hφ).2.1
  have hφz : φ z ∈ V := hbij.mapsTo hz
  have hφw : φ w ∈ V := hbij.mapsTo hw
  rw [bergmanKernel_eq_inv_addHaarScalarFactor_mul μ₁ ν U z w,
    mul_eq_zero, or_iff_right_of_imp (fun h ↦ (hfac h).elim),
    bergmanKernel_eq_comp_continuousLinearEquiv L.symm hmp hV hL_symm_open
      (fun y ↦ L.symm.injective.mem_set_image.symm) hφz hφw,
    bergmanKernel_eq_of_isBiholomorphicOn hU hL_symm_open hLφ hz hw,
    Function.comp_apply, Function.comp_apply, mul_eq_zero, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_right (by tauto), Or.inl⟩

/-- **Pointwise non-vanishing preservation under biholomorphisms**:
`bergmanKernel μ₁ U z w ≠ 0 ↔ bergmanKernel μ₂ V (φ z) (φ w) ≠ 0` for all `z, w ∈ U`. -/
theorem bergmanKernel_ne_zero_iff_of_isBiholomorphicOn {μ₁ : Measure E₁} {μ₂ : Measure E₂}
    [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure] {U : Set E₁} {V : Set E₂}
    (hU : IsOpen U) (hV : IsOpen V) {φ : E₁ → E₂} (hφ : IsBiholomorphicOn φ U V)
    {z w : E₁} (hz : z ∈ U) (hw : w ∈ U) :
    bergmanKernel μ₁ U z w ≠ 0 ↔ bergmanKernel μ₂ V (φ z) (φ w) ≠ 0 :=
  not_congr (bergmanKernel_eq_zero_iff_of_isBiholomorphicOn hU hV hφ hz hw)

/-- **Zero-existence invariance under a biholomorphic map** `φ : E₁ → E₂` from open `U` onto
open `V`: `bergmanKernel μ₁ U` vanishes somewhere in `U × U` iff `bergmanKernel μ₂ V` vanishes
somewhere in `V × V`. -/
theorem exists_bergmanKernel_eq_zero_iff_of_isBiholomorphicOn {μ₁ : Measure E₁} {μ₂ : Measure E₂}
    [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure] {U : Set E₁} {V : Set E₂}
    (hU : IsOpen U) (hV : IsOpen V) {φ : E₁ → E₂} (hφ : IsBiholomorphicOn φ U V) :
    (∃ z ∈ U, ∃ w ∈ U, bergmanKernel μ₁ U z w = 0) ↔
      (∃ z' ∈ V, ∃ w' ∈ V, bergmanKernel μ₂ V z' w' = 0) := by
  have hbij := (isBiholomorphicOn_iff.mp hφ).2.1
  constructor
  · rintro ⟨z, hz, w, hw, h0⟩
    exact ⟨φ z, hbij.mapsTo hz, φ w, hbij.mapsTo hw,
      (bergmanKernel_eq_zero_iff_of_isBiholomorphicOn hU hV hφ hz hw).mp h0⟩
  · rintro ⟨z', hz', w', hw', h0⟩
    obtain ⟨z, hz, rfl⟩ := hbij.surjOn hz'
    obtain ⟨w, hw, rfl⟩ := hbij.surjOn hw'
    exact ⟨z, hz, w, hw,
      (bergmanKernel_eq_zero_iff_of_isBiholomorphicOn hU hV hφ hz hw).mpr h0⟩

/-- **Global non-vanishing invariance under a biholomorphic map**: `bergmanKernel μ₁ U` is
nowhere zero on `U × U` iff `bergmanKernel μ₂ V` is nowhere zero on `V × V`. -/
theorem forall_bergmanKernel_ne_zero_iff_of_isBiholomorphicOn {μ₁ : Measure E₁} {μ₂ : Measure E₂}
    [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure] {U : Set E₁} {V : Set E₂}
    (hU : IsOpen U) (hV : IsOpen V) {φ : E₁ → E₂} (hφ : IsBiholomorphicOn φ U V) :
    (∀ z ∈ U, ∀ w ∈ U, bergmanKernel μ₁ U z w ≠ 0) ↔
      (∀ z' ∈ V, ∀ w' ∈ V, bergmanKernel μ₂ V z' w' ≠ 0) := by
  have h := not_congr (exists_bergmanKernel_eq_zero_iff_of_isBiholomorphicOn
    (μ₁ := μ₁) (μ₂ := μ₂) hU hV hφ)
  push Not at h
  exact h

/-- **Lu Qi-Keng zero-existence invariance under biholomorphic equivalence**: biholomorphically
equivalent open domains have zeros in their Bergman kernels simultaneously. -/
theorem exists_bergmanKernel_eq_zero_iff_of_isBiholomorphicEquiv (μ₁ : Measure E₁)
    (μ₂ : Measure E₂) [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure] {U : Set E₁} {V : Set E₂}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : IsBiholomorphicEquiv U V) :
    (∃ z ∈ U, ∃ w ∈ U, bergmanKernel μ₁ U z w = 0) ↔
      (∃ z' ∈ V, ∃ w' ∈ V, bergmanKernel μ₂ V z' w' = 0) := by
  obtain ⟨φ, hφ⟩ := isBiholomorphicEquiv_iff.mp hUV
  exact exists_bergmanKernel_eq_zero_iff_of_isBiholomorphicOn hU hV hφ

/-- **Lu Qi-Keng non-vanishing invariance under biholomorphic equivalence**: biholomorphically
equivalent open domains are simultaneously Lu Qi-Keng (zero-free Bergman kernel). -/
theorem forall_bergmanKernel_ne_zero_iff_of_isBiholomorphicEquiv (μ₁ : Measure E₁)
    (μ₂ : Measure E₂) [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure] {U : Set E₁} {V : Set E₂}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : IsBiholomorphicEquiv U V) :
    (∀ z ∈ U, ∀ w ∈ U, bergmanKernel μ₁ U z w ≠ 0) ↔
      (∀ z' ∈ V, ∀ w' ∈ V, bergmanKernel μ₂ V z' w' ≠ 0) := by
  obtain ⟨φ, hφ⟩ := isBiholomorphicEquiv_iff.mp hUV
  exact forall_bergmanKernel_ne_zero_iff_of_isBiholomorphicOn hU hV hφ

end ZeroPreservation

/-! ### Removable singularities in $L^2(\mathbb{C})$ and explicit disk Bergman kernels -/

section RemovableSingularityAndUnitDisk

/-- **Removable isolated point singularity in planar $L^2$ Bergman spaces**: if `U ⊆ ℂ` is open,
`a ∈ U`, and `f : ℂ → ℂ` is holomorphic and square-integrable on `U \ {a}`, then `f` extends to
a holomorphic function `g` on all of `U`. -/
theorem exists_differentiableOn_eqOn_of_memLp_diff_singleton {μ : Measure ℂ} [μ.IsAddHaarMeasure]
    {U : Set ℂ} (hU : IsOpen U) {a : ℂ} (ha : a ∈ U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (U \ {a})) (hm : MemLp f 2 (μ.restrict (U \ {a}))) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ EqOn g f (U \ {a}) := by
  obtain ⟨R, hR, hRU⟩ := Metric.nhds_basis_ball.mem_iff.mp (hU.mem_nhds ha)
  let F : ℂ → ℂ := fun z ↦ (z - a) * f z
  have hF_diff : DifferentiableOn ℂ F (U \ {a}) := (differentiableOn_id.sub_const a).mul hf
  let u := hm.toLp f
  let M : ℝ := 2 * (√(μ.real (ball (0 : ℂ) 1)))⁻¹ * ‖u‖
  have hvol0 : 0 < μ.real (ball (0 : ℂ) 1) := Metric.measureReal_ball_pos μ 0 one_pos
  have hF_bdd : ∀ z ∈ ball a (R / 2) \ {a}, ‖F z‖ ≤ M := fun z hz ↦ by
    have hza : z ≠ a := hz.2
    have hza_pos : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hza)
    let r : ℝ := ‖z - a‖ / 2
    have hr : 0 < r := half_pos hza_pos
    have hcb : closedBall z r ⊆ ball a R \ {a} := by
      intro w hw
      have hwz : dist w z ≤ r := mem_closedBall.mp hw
      have hza_lt : dist z a < R / 2 := mem_ball.mp hz.1
      refine ⟨mem_ball.mpr ?_, fun hwa ↦ ?_⟩
      · calc dist w a ≤ dist w z + dist z a := dist_triangle w z a
          _ ≤ r + dist z a := add_le_add_left hwz _
          _ = ‖z - a‖ / 2 + dist z a := rfl
          _ = dist z a / 2 + dist z a := by rw [dist_eq_norm]
          _ < (R / 2) / 2 + R / 2 := by linarith
          _ < R := by linarith
      · subst hwa
        rw [dist_comm, dist_eq_norm] at hwz
        dsimp only [r] at hwz
        linarith
    have hcbU : closedBall z r ⊆ U \ {a} := hcb.trans (sdiff_subset_sdiff_left hRU)
    have hpos_ball : 0 < μ.real (ball z r) := Metric.measureReal_ball_pos μ z hr
    have hl1 : ‖f z‖ ≤ (μ.real (ball z r))⁻¹ * ∫ w in ball z r, ‖f w‖ ∂μ := by
      calc ‖f z‖ = (μ.real (ball z r))⁻¹ * ‖∫ w in ball z r, f w ∂μ‖ := by
            rw [integral_ball_eq_measureReal_smul μ hf hcbU, norm_smul,
              Real.norm_eq_abs, abs_of_pos hpos_ball, ← mul_assoc,
              inv_mul_cancel₀ hpos_ball.ne', one_mul]
        _ ≤ (μ.real (ball z r))⁻¹ * ∫ w in ball z r, ‖f w‖ ∂μ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
              (inv_nonneg.mpr hpos_ball.le)
    have hle : μ.restrict (ball z r) ≤ μ.restrict (U \ {a}) :=
      Measure.restrict_mono_set μ (ball_subset_closedBall.trans hcbU)
    have hfm : AEStronglyMeasurable f (μ.restrict (ball z r)) :=
      ((Lp.aestronglyMeasurable u).mono_measure hle).congr (hm.coeFn_toLp.filter_mono (ae_mono hle))
    have htwo : eLpNorm f 2 (μ.restrict (ball z r)) ≤ eLpNorm u 2 (μ.restrict (U \ {a})) :=
      (eLpNorm_congr_ae (hm.coeFn_toLp.filter_mono (ae_mono hle))).symm.trans_le
        (eLpNorm_mono_measure _ hle)
    have hbound := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two hfm
    have hpow : ((μ.restrict (ball z r)) univ) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) =
        μ (ball z r) ^ (1 / 2 : ℝ) := by simp; norm_num
    rw [hpow] at hbound
    have hone := ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top u)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_ball_lt_top.ne))
      (hbound.trans (mul_le_mul htwo le_rfl (by positivity) (by positivity)))
    rw [ENNReal.toReal_mul, ← Lp.norm_def] at hone
    have hf_le : ‖f z‖ ≤ (μ.real (ball z r))⁻¹ * (μ (ball z r) ^ (1 / 2 : ℝ)).toReal * ‖u‖ := by
      refine hl1.trans ?_
      rw [(integral_norm_eq_lintegral_eNorm hfm).trans (congrArg ENNReal.toReal
        (eLpNorm_one_eq_lintegral_eNorm hfm).symm), mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa [mul_comm] using hone) (by positivity)
    have hsqrt : (μ (ball z r) ^ (1 / 2 : ℝ)).toReal = r * √(μ.real (ball (0 : ℂ) 1)) := by
      rw [← ENNReal.toReal_rpow, ← measureReal_def, ← Real.sqrt_eq_rpow,
        μ.sqrt_addHaar_real_ball z hr, Complex.finrank_real_complex]
      norm_num
    have harea : μ.real (ball z r) = r ^ 2 * μ.real (ball (0 : ℂ) 1) := by
      rw [μ.addHaar_real_ball_of_pos z hr, Complex.finrank_real_complex]
    have hcoeff : (μ.real (ball z r))⁻¹ * (μ (ball z r) ^ (1 / 2 : ℝ)).toReal =
        (r * √(μ.real (ball (0 : ℂ) 1)))⁻¹ := by
      rw [harea, hsqrt]
      have hsq : √(μ.real (ball (0 : ℂ) 1)) ^ 2 = μ.real (ball (0 : ℂ) 1) :=
        Real.sq_sqrt hvol0.le
      field_simp [hr.ne', (Real.sqrt_pos.mpr hvol0).ne']
      rw [hsq]
    rw [hcoeff] at hf_le
    calc ‖F z‖ = ‖z - a‖ * ‖f z‖ := by simp only [F, norm_mul]
      _ ≤ ‖z - a‖ * ((r * √(μ.real (ball (0 : ℂ) 1)))⁻¹ * ‖u‖) :=
          mul_le_mul_of_nonneg_left hf_le (norm_nonneg _)
      _ = M := by
          dsimp only [M, r]
          field_simp [hza_pos.ne', (Real.sqrt_pos.mpr hvol0).ne']
  let G : ℂ → ℂ := update F a (limUnder (𝓝[≠] a) F)
  have hF_ball : DifferentiableOn ℂ F (ball a (R / 2) \ {a}) :=
    hF_diff.mono (sdiff_subset_sdiff_left ((ball_subset_ball (half_le_self hR.le)).trans hRU))
  have hG_diff : DifferentiableOn ℂ G (ball a (R / 2)) :=
    differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds a (half_pos hR)) hF_ball
      ⟨M, by rintro _ ⟨z, hz, rfl⟩; exact hF_bdd z hz⟩
  have hGa0 : G a = 0 := by
    by_contra hGa
    have hGcont : ContinuousAt G a :=
      (hG_diff.differentiableAt (ball_mem_nhds a (half_pos hR))).continuousAt
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
      Metric.continuousAt_iff.mp hGcont (‖G a‖ / 2) (half_pos (norm_pos_iff.mpr hGa))
    let δ : ℝ := min δ₀ (R / 2)
    have hδ_pos : 0 < δ := lt_min hδ₀_pos (half_pos hR)
    have hδ_le_R : δ ≤ R / 2 := min_le_right _ _
    have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
    let c₀ : ℝ := (3 / 4 : ℝ) * (‖G a‖ / 2) ^ 2 * μ.real (ball (0 : ℂ) 1)
    have hc₀_pos : 0 < c₀ := by positivity
    let A : ℕ → Set ℂ := fun k ↦
      closedBall a (δ / 2 ^ (2 * k + 1)) \ ball a (δ / 2 ^ (2 * k + 2))
    have hA_meas (k : ℕ) : MeasurableSet (A k) :=
      measurableSet_closedBall.diff measurableSet_ball
    have hA_sub (k : ℕ) : A k ⊆ ball a (R / 2) \ {a} := fun z hz ↦ by
      have hz1 : dist z a ≤ δ / 2 ^ (2 * k + 1) := mem_closedBall.mp hz.1
      have hz2 : δ / 2 ^ (2 * k + 2) ≤ dist z a := le_of_not_gt (mt mem_ball.mpr hz.2)
      have hpow_ge1 : (1 : ℝ) < 2 ^ (2 * k + 1) :=
        one_lt_pow₀ one_lt_two (by omega)
      refine ⟨mem_ball.mpr (hz1.trans_lt ((div_lt_iff₀ (by positivity)).mpr ?_)),
        fun hza ↦ ?_⟩
      · calc δ < δ * 2 ^ (2 * k + 1) := lt_mul_of_one_lt_right hδ_pos hpow_ge1
          _ ≤ (R / 2) * 2 ^ (2 * k + 1) := mul_le_mul_of_nonneg_right hδ_le_R (by positivity)
      · subst hza
        rw [dist_self] at hz2
        have : 0 < δ / 2 ^ (2 * k + 2) := div_pos hδ_pos (by positivity)
        linarith
    have hA_sub_U (k : ℕ) : A k ⊆ U \ {a} :=
      (hA_sub k).trans (sdiff_subset_sdiff_left ((ball_subset_ball (half_le_self hR.le)).trans hRU))
    have hA_disj : Pairwise (Disjoint on A) := by
      intro k m hkm
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro z hzk hzm
      have hk1 : dist z a ≤ δ / 2 ^ (2 * k + 1) := mem_closedBall.mp hzk.1
      have hk2 : δ / 2 ^ (2 * k + 2) ≤ dist z a := le_of_not_gt (mt mem_ball.mpr hzk.2)
      have hm1 : dist z a ≤ δ / 2 ^ (2 * m + 1) := mem_closedBall.mp hzm.1
      have hm2 : δ / 2 ^ (2 * m + 2) ≤ dist z a := le_of_not_gt (mt mem_ball.mpr hzm.2)
      rcases lt_or_gt_of_ne hkm with hlt | hlt
      · have hpow_lt : (2 : ℝ) ^ (2 * k + 2) < 2 ^ (2 * m + 1) :=
          pow_lt_pow_right₀ one_lt_two (by omega)
        have hdiv_lt : δ / 2 ^ (2 * m + 1) < δ / 2 ^ (2 * k + 2) :=
          div_lt_div_of_pos_left hδ_pos (by positivity) hpow_lt
        linarith
      · have hpow_lt : (2 : ℝ) ^ (2 * m + 2) < 2 ^ (2 * k + 1) :=
          pow_lt_pow_right₀ one_lt_two (by omega)
        have hdiv_lt : δ / 2 ^ (2 * k + 1) < δ / 2 ^ (2 * m + 2) :=
          div_lt_div_of_pos_left hδ_pos (by positivity) hpow_lt
        linarith
    have hsq_int : IntegrableOn (fun z ↦ ‖f z‖ ^ 2) (U \ {a}) μ :=
      (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
    have hA_lower (k : ℕ) : c₀ ≤ ∫ z in A k, ‖f z‖ ^ 2 ∂μ := by
      let r₁ : ℝ := δ / 2 ^ (2 * k + 2)
      let r₂ : ℝ := δ / 2 ^ (2 * k + 1)
      have hr₁ : 0 < r₁ := div_pos hδ_pos (by positivity)
      have hr₂ : r₁ ≤ r₂ := div_le_div_of_nonneg_left hδ_pos.le (by positivity)
        (pow_le_pow_right₀ one_le_two (by omega))
      have hA_vol : μ.real (A k) = (3 / 4 : ℝ) * r₂ ^ 2 * μ.real (ball (0 : ℂ) 1) := by
        rw [show A k = closedBall a r₂ \ ball a r₁ by rfl,
          μ.addHaar_real_closedBall_sdiff_ball a hr₁ hr₂, Complex.finrank_real_complex]
        have hr₁_eq : r₁ = r₂ / 2 := by
          dsimp only [r₁, r₂]
          rw [pow_succ, ← div_div]
        rw [hr₁_eq]
        ring
      have hpt : ∀ z ∈ A k, (‖G a‖ / 2) ^ 2 / r₂ ^ 2 ≤ ‖f z‖ ^ 2 := fun z hz ↦ by
        have hz_sub : z ∈ ball a (R / 2) \ {a} := hA_sub k hz
        have hz_dist : dist z a < δ₀ := (mem_closedBall.mp hz.1).trans_lt <|
          (div_lt_self hδ_pos (one_lt_pow₀ one_lt_two (by omega))).trans_le hδ_le_δ₀
        have hGz : ‖G a‖ / 2 ≤ ‖G z‖ := by
          have hlt := hδ₀ hz_dist
          rw [dist_eq_norm] at hlt
          linarith [norm_sub_norm_le (G a) (G z), norm_sub_rev (G a) (G z)]
        have hG_eq : G z = (z - a) * f z := update_of_ne hz_sub.2 _ _
        have hza_pos : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_sub.2)
        have hza_le : ‖z - a‖ ≤ r₂ := by simpa only [mem_closedBall, dist_eq_norm] using hz.1
        have hf_lb : (‖G a‖ / 2) / r₂ ≤ ‖f z‖ := by
          calc (‖G a‖ / 2) / r₂ ≤ ‖G z‖ / ‖z - a‖ :=
                div_le_div₀ (by positivity) hGz hza_pos hza_le
            _ = ‖f z‖ := by
                rw [hG_eq, norm_mul, mul_div_cancel_left₀ _ hza_pos.ne']
        rw [← div_pow]
        exact pow_le_pow_left₀ (by positivity) hf_lb 2
      have hconst_int : IntegrableOn (fun _ : ℂ ↦ (‖G a‖ / 2) ^ 2 / r₂ ^ 2) (A k) μ :=
        integrableOn_const (hs := ((measure_mono sdiff_subset).trans_lt
          (measure_closedBall_lt_top (x := a) (r := r₂))).ne)
      have hA_int : IntegrableOn (fun z ↦ ‖f z‖ ^ 2) (A k) μ := hsq_int.mono_set (hA_sub_U k)
      calc c₀ = ((‖G a‖ / 2) ^ 2 / r₂ ^ 2) * μ.real (A k) := by
            dsimp only [c₀]
            rw [hA_vol]
            field_simp [(hr₁.trans_le hr₂).ne']
        _ = ∫ _ in A k, (‖G a‖ / 2) ^ 2 / r₂ ^ 2 ∂μ := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ z in A k, ‖f z‖ ^ 2 ∂μ :=
            setIntegral_mono_on hconst_int hA_int (hA_meas k) hpt
    obtain ⟨N, hN⟩ := exists_nat_gt ((∫ z in U \ {a}, ‖f z‖ ^ 2 ∂μ) / c₀)
    have hN_lt : ∫ z in U \ {a}, ‖f z‖ ^ 2 ∂μ < (N : ℝ) * c₀ :=
      (div_lt_iff₀ hc₀_pos).mp hN
    have hsum_le : (N : ℝ) * c₀ ≤ ∫ z in U \ {a}, ‖f z‖ ^ 2 ∂μ := by
      calc (N : ℝ) * c₀ = ∑ k ∈ Finset.range N, c₀ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.range N, ∫ z in A k, ‖f z‖ ^ 2 ∂μ :=
            Finset.sum_le_sum fun k _ ↦ hA_lower k
        _ = ∫ z in ⋃ k ∈ Finset.range N, A k, ‖f z‖ ^ 2 ∂μ := by
            rw [← integral_biUnion_finset (Finset.range N) (fun k _ ↦ hA_meas k)
              (fun i _ j _ hij ↦ hA_disj hij) (fun k _ ↦ hsq_int.mono_set (hA_sub_U k))]
        _ ≤ ∫ z in U \ {a}, ‖f z‖ ^ 2 ∂μ :=
            setIntegral_mono_set hsq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
              (iUnion₂_subset fun k _ ↦ hA_sub_U k).eventuallySubset
    linarith
  let g : ℂ → ℂ := update f a (dslope G a a)
  refine ⟨g, fun z hz ↦ ?_, fun z hz ↦ update_of_ne hz.2 _ _⟩
  rcases eq_or_ne z a with hza | hza
  · rw [hza]
    have hg_eq : EqOn g (dslope G a) (ball a (R / 2)) := fun w hw ↦ by
      rcases eq_or_ne w a with hwa | hwa
      · rw [hwa]
        exact update_self a (dslope G a a) f
      · dsimp only [g]
        rw [update_of_ne hwa, dslope_of_ne _ hwa, slope_def_field, hGa0, sub_zero]
        dsimp only [G, F]
        rw [update_of_ne hwa]
        exact (mul_div_cancel_left₀ _ (sub_ne_zero.mpr hwa)).symm
    have hd_slope : DifferentiableOn ℂ (dslope G a) (ball a (R / 2)) :=
      (differentiableOn_dslope (ball_mem_nhds a (half_pos hR))).mpr hG_diff
    exact ((hd_slope.congr hg_eq).differentiableAt
      (ball_mem_nhds a (half_pos hR))).differentiableWithinAt
  · have hev : g =ᶠ[𝓝 z] f := by
      filter_upwards [eventually_ne_nhds hza] with w hw using update_of_ne hw _ _
    have hf_at : DifferentiableAt ℂ f z :=
      hf.differentiableAt ((hU.sdiff isClosed_singleton).mem_nhds ⟨hz, hza⟩)
    exact (hf_at.congr_of_eventuallyEq hev).differentiableWithinAt

/-- **Invariance of the Bergman kernel under removing an isolated point in `ℂ`**: for open
`U ⊆ ℂ`, `a : ℂ`, and `z, w ∈ U \ {a}`, `bergmanKernel μ (U \ {a}) z w = bergmanKernel μ U z w`. -/
theorem bergmanKernel_diff_singleton {μ : Measure ℂ} [μ.IsAddHaarMeasure] {U : Set ℂ}
    (hU : IsOpen U) (a : ℂ) {z w : ℂ} (hz : z ∈ U \ {a}) (hw : w ∈ U \ {a}) :
    bergmanKernel μ (U \ {a}) z w = bergmanKernel μ U z w := by
  by_cases ha : a ∈ U
  · have hUa : IsOpen (U \ {a}) := hU.sdiff isClosed_singleton
    have ha_null : μ {a} = 0 := by
      have : NullSingletonClass μ := inferInstance
      exact measure_singleton a
    have hres : μ.restrict (U \ {a}) = μ.restrict U := by
      refine Measure.restrict_congr_set ?_
      exact sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right ha_null)
    have hg_diff : DifferentiableOn ℂ (fun x ↦ bergmanKernel μ U x w) (U \ {a}) :=
      (differentiableOn_bergmanKernel_left hU hw.1).mono sdiff_subset
    have hg_mem : MemLp (fun x ↦ bergmanKernel μ U x w) 2 (μ.restrict (U \ {a})) := by
      rw [hres]
      exact memLp_bergmanKernel_left hU hw.1
    refine eq_bergmanKernel_of_reproducing hUa hw hg_diff hg_mem (fun f hfd hfm ↦ ?_) z hz
    obtain ⟨g, hgd, hgf⟩ := exists_differentiableOn_eqOn_of_memLp_diff_singleton hU ha hfd hfm
    have hgm : MemLp g 2 (μ.restrict U) := by
      rw [← hres]
      exact hfm.ae_eq (ae_restrict_of_forall_mem hUa.measurableSet fun x hx ↦ (hgf hx).symm)
    have hint : ∫ x in U \ {a}, conj (bergmanKernel μ U x w) * f x ∂μ =
        ∫ x in U, conj (bergmanKernel μ U x w) * g x ∂μ := by
      calc ∫ x in U \ {a}, conj (bergmanKernel μ U x w) * f x ∂μ
          = ∫ x in U \ {a}, conj (bergmanKernel μ U x w) * g x ∂μ :=
            setIntegral_congr_fun hUa.measurableSet fun x hx ↦ by rw [hgf hx]
        _ = ∫ x in U, conj (bergmanKernel μ U x w) * g x ∂μ := by
            rw [Measure.restrict_congr_set]
            exact sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right ha_null)
    rw [hint]
    have hgoal : ∀ x ∈ U, conj (bergmanKernel μ U x w) * g x =
        bergmanKernel μ U w x * g x := fun x _ ↦ by rw [bergmanKernel_conj_symm, conj_conj]
    rw [setIntegral_congr_fun hU.measurableSet hgoal,
      integral_bergmanKernel_mul_eq hU hw.1 hgd hgm, hgf hw]
  · have hU_eq : U \ {a} = U := sdiff_singleton_eq_self ha
    simp only [hU_eq]

private lemma det_fderiv_complex (f : ℂ → ℂ) (z : ℂ) :
    LinearMap.det (fderiv ℂ f z).toLinearMap = deriv f z := by
  have hlin : (fderiv ℂ f z).toLinearMap = deriv f z • LinearMap.id := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [ContinuousLinearMap.coe_coe, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    calc fderiv ℂ f z x = fderiv ℂ f z (x • (1 : ℂ)) := by rw [smul_eq_mul, mul_one]
      _ = x • fderiv ℂ f z 1 := (fderiv ℂ f z).map_smul x 1
      _ = deriv f z * x := by rw [smul_eq_mul, mul_comm]; rfl
  rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_self, pow_one]

/-- **Explicit Bergman kernel of the open unit disk** `Metric.ball (0 : ℂ) 1` with respect to
Lebesgue `volume`: `K_𝔻(z, w) = (π * (1 - z * conj w) ^ 2)⁻¹`. -/
theorem bergmanKernel_unitDisk_eq_inv_pi_mul {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) :
    bergmanKernel volume (ball (0 : ℂ) 1) z w =
      ((Real.pi : ℂ) * (1 - z * conj w) ^ 2)⁻¹ := by
  let φ : ℂ → ℂ := fun ζ ↦ (ζ - w) / (1 - conj w * ζ)
  have hw_norm : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hnw_norm : ‖-w‖ < 1 := by simpa only [norm_neg] using hw_norm
  have hφ : IsBiholomorphicOn φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    IsBiholomorphicOn.of_inv
      (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hw_norm)
      (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hnw_norm)
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hw_norm)
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hnw_norm)
      (TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hw_norm)
      (by simpa only [neg_neg] using
        TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hnw_norm)
  have hφw : φ w = 0 := by simp [φ]
  have hbal : ∀ ζ ∈ ball (0 : ℂ) 1, ∀ c : ℂ, ‖c‖ ≤ 1 → c • ζ ∈ ball (0 : ℂ) 1 :=
    fun ζ hζ c hc ↦ by
      rw [mem_ball_zero_iff] at hζ ⊢
      exact (norm_smul c ζ).trans_le (mul_le_mul_of_nonneg_right hc (norm_nonneg _)) |>.trans_lt
        (by linarith)
  have hK0 : bergmanKernel volume (ball (0 : ℂ) 1) (φ z) (φ w) = ((Real.pi : ℂ)⁻¹) := by
    rw [hφw, bergmanKernel_zero_right isOpen_ball isBounded_ball (mem_ball_self zero_lt_one)
      hbal ((isBiholomorphicOn_iff.mp hφ).2.1.mapsTo hz)]
    have hvol : (volume : Measure ℂ).real (ball (0 : ℂ) 1) = Real.pi := by
      rw [measureReal_def, Complex.volume_ball]
      simp
    rw [hvol]
  have hden_z : 1 - conj w * z ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_ball_zero_iff.mp hz).le hw_norm
  have hden_w : 1 - conj w * w ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hw_norm.le hw_norm
  have hdz : deriv φ z = (1 - conj w * w) / (1 - conj w * z) ^ 2 :=
    (TauCeti.hasDerivAt_unitDiscMoebiusFormula w z hden_z).deriv
  have hdw : deriv φ w = (1 - conj w * w) / (1 - conj w * w) ^ 2 :=
    (TauCeti.hasDerivAt_unitDiscMoebiusFormula w w hden_w).deriv
  rw [bergmanKernel_eq_of_isBiholomorphicOn isOpen_ball isOpen_ball hφ hz hw, hK0,
    det_fderiv_complex, det_fderiv_complex, hdz, hdw]
  have hcw : conj (1 - conj w * w) = 1 - conj w * w := by
    simp only [map_sub, map_one, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  rw [map_div₀, map_pow, hcw]
  have hzw_eq : 1 - conj w * z = 1 - z * conj w := by ring
  rw [hzw_eq]
  have hden_zw : 1 - z * conj w ≠ 0 := hzw_eq ▸ hden_z
  field_simp [hden_w, hden_zw, Real.pi_ne_zero]

/-- Non-vanishing of the Bergman kernel on `Metric.ball (0 : ℂ) 1`. -/
theorem bergmanKernel_unitDisk_ne_zero {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) :
    bergmanKernel volume (ball (0 : ℂ) 1) z w ≠ 0 := by
  rw [bergmanKernel_unitDisk_eq_inv_pi_mul hz hw]
  have hden : 1 - z * conj w ≠ 0 := by
    have h := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_ball_zero_iff.mp hz).le (mem_ball_zero_iff.mp hw)
    simpa only [mul_comm] using h
  exact inv_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (pow_ne_zero 2 hden))

/-- **Explicit Bergman kernel of the punctured unit disk** `Metric.ball (0 : ℂ) 1 \ {0}` with
respect to Lebesgue `volume`: `K_{𝔻^*}(z, w) = (π * (1 - z * conj w) ^ 2)⁻¹`. -/
theorem bergmanKernel_puncturedUnitDisk {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1 \ {0})
    (hw : w ∈ ball (0 : ℂ) 1 \ {0}) :
    bergmanKernel volume (ball (0 : ℂ) 1 \ {0}) z w =
      ((Real.pi : ℂ) * (1 - z * conj w) ^ 2)⁻¹ := by
  rw [bergmanKernel_diff_singleton isOpen_ball 0 hz hw]
  exact bergmanKernel_unitDisk_eq_inv_pi_mul hz.1 hw.1

/-- Non-vanishing of the Bergman kernel on `Metric.ball (0 : ℂ) 1 \ {0}`. -/
theorem bergmanKernel_puncturedUnitDisk_ne_zero {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1 \ {0})
    (hw : w ∈ ball (0 : ℂ) 1 \ {0}) :
    bergmanKernel volume (ball (0 : ℂ) 1 \ {0}) z w ≠ 0 := by
  rw [bergmanKernel_diff_singleton isOpen_ball 0 hz hw]
  exact bergmanKernel_unitDisk_ne_zero hz.1 hw.1

end RemovableSingularityAndUnitDisk

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity positive witness: on every nontrivial finite-dimensional complex Hilbert space `E`,
dilation `z ↦ (2 : ℂ) • z` is a biholomorphism from `ball (0 : E) 1` onto `ball (0 : E) 2` with
complex Jacobian determinant `≠ 1`, witnessing `Complex.bergmanKernel_eq_of_isBiholomorphicOn`
nontrivially. -/
theorem exists_bergmanKernel_of_isBiholomorphicOn_det_ne_one {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ (φ : E → E) (U V : Set E), IsOpen U ∧ IsOpen V ∧ IsBiholomorphicOn φ U V ∧
      LinearMap.det (fderiv ℂ φ 0).toLinearMap ≠ 1 ∧
      bergmanKernel μ U 0 0 =
        bergmanKernel μ V (φ 0) (φ 0) *
          (LinearMap.det (fderiv ℂ φ 0).toLinearMap *
            conj (LinearMap.det (fderiv ℂ φ 0).toLinearMap)) := by
  let L : E ≃L[ℂ] E :=
    ContinuousLinearEquiv.equivOfInverse
      ((2 : ℂ) • ContinuousLinearMap.id ℂ E)
      ((2⁻¹ : ℂ) • ContinuousLinearMap.id ℂ E)
      (fun x ↦ by simp [smul_smul]) (fun x ↦ by simp [smul_smul])
  have himg : (L '' ball (0 : E) 1) = ball (0 : E) 2 := by
    ext x
    simp only [mem_image, mem_ball_zero_iff, L, ContinuousLinearEquiv.equivOfInverse_apply,
      FunLike.coe_smul, ContinuousLinearMap.coe_id', Pi.smul_apply, id_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [norm_smul, Complex.norm_ofNat]
      linarith
    · intro hx
      refine ⟨(2⁻¹ : ℂ) • x, ?_, by rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]⟩
      rw [norm_smul, norm_inv, Complex.norm_ofNat]
      linarith
  have hbihol : IsBiholomorphicOn L (ball (0 : E) 1) (ball (0 : E) 2) := by
    rw [← himg]
    exact L.isBiholomorphicOn (ball (0 : E) 1)
  have hfderiv : (fderiv ℂ (L : E → E) 0).toLinearMap = (2 : ℂ) • LinearMap.id := by
    rw [L.fderiv]
    refine LinearMap.ext fun x ↦ ?_
    simp [L]
  have hdet : LinearMap.det (fderiv ℂ (L : E → E) 0).toLinearMap =
      (2 : ℂ) ^ Module.finrank ℂ E := by
    rw [hfderiv, LinearMap.det_smul, LinearMap.det_id, mul_one]
  have hne1 : LinearMap.det (fderiv ℂ (L : E → E) 0).toLinearMap ≠ 1 := by
    rw [hdet]
    have hrank : 0 < Module.finrank ℂ E := Module.finrank_pos
    intro h
    have hnorm := congrArg norm h
    rw [norm_pow, Complex.norm_ofNat, norm_one] at hnorm
    have hgt : 1 < (2 : ℝ) ^ Module.finrank ℂ E := one_lt_pow₀ one_lt_two hrank.ne'
    linarith
  exact ⟨L, ball 0 1, ball 0 2, isOpen_ball, isOpen_ball, hbihol, hne1,
    bergmanKernel_eq_of_isBiholomorphicOn isOpen_ball isOpen_ball hbihol
      (mem_ball_self zero_lt_one) (mem_ball_self (by norm_num))⟩

/-- Injectivity sharpness witness: the squaring map `z ↦ z ^ 2` on the punctured unit disk
`U = Metric.ball (0 : ℂ) 1 \ {0}` is holomorphic, maps `U` surjectively onto `U`, and has
nonvanishing complex derivative everywhere on `U`, yet fails injectivity (hence is not
biholomorphic) and violates the Bergman kernel transformation law at `z = w = 1 / 2`. -/
theorem exists_not_bergmanKernel_of_surjOn_det_ne_zero :
    ∃ (φ : ℂ → ℂ) (U : Set ℂ) (z : ℂ), IsOpen U ∧ z ∈ U ∧
      DifferentiableOn ℂ φ U ∧ MapsTo φ U U ∧ SurjOn φ U U ∧
      (∀ x ∈ U, LinearMap.det (fderiv ℂ φ x).toLinearMap ≠ 0) ∧
      ¬ IsBiholomorphicOn φ U U ∧
      bergmanKernel volume U z z ≠
        bergmanKernel volume U (φ z) (φ z) *
          (LinearMap.det (fderiv ℂ φ z).toLinearMap *
            conj (LinearMap.det (fderiv ℂ φ z).toLinearMap)) := by
  let φ : ℂ → ℂ := fun z ↦ z ^ 2
  let U : Set ℂ := ball (0 : ℂ) 1 \ {0}
  have hU : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hmaps : MapsTo φ U U := fun x hx ↦ by
    have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx.1
    refine ⟨mem_ball_zero_iff.mpr ?_, pow_ne_zero 2 hx.2⟩
    simpa [φ, norm_pow] using pow_lt_one₀ (norm_nonneg x) hx1 two_ne_zero
  have hsurj : SurjOn φ U U := fun y hy ↦ by
    obtain ⟨x, hx2⟩ := IsAlgClosed.isSquare y
    have hx0 : x ≠ 0 := fun h ↦ hy.2 (by simpa [h] using hx2)
    have hx_norm_sq : ‖x‖ ^ 2 < 1 := by
      simpa [hx2, norm_mul, sq] using mem_ball_zero_iff.mp hy.1
    have hx1 : ‖x‖ < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le_one (by simpa using hx_norm_sq)
    exact ⟨x, ⟨mem_ball_zero_iff.mpr hx1, hx0⟩, by simpa [φ, sq] using hx2.symm⟩
  have hdiff : DifferentiableOn ℂ φ U := (differentiable_pow 2).differentiableOn
  have hdet_ne : ∀ x ∈ U, LinearMap.det (fderiv ℂ φ x).toLinearMap ≠ 0 := fun x hx ↦ by
    rw [det_fderiv_complex]
    have hd : deriv φ x = 2 * x := by simp [φ]
    rw [hd]
    exact mul_ne_zero two_ne_zero hx.2
  have hnot_bihol : ¬ IsBiholomorphicOn φ U U := fun h ↦ by
    have hhalf : (1 / 2 : ℂ) ∈ U :=
      ⟨mem_ball_zero_iff.mpr (by norm_num), by norm_num⟩
    have hnhalf : (-1 / 2 : ℂ) ∈ U :=
      ⟨mem_ball_zero_iff.mpr (by norm_num), by norm_num⟩
    have heq : (1 / 2 : ℂ) = -1 / 2 :=
      (isBiholomorphicOn_iff.mp h).2.1.injOn hhalf hnhalf (by norm_num [φ])
    norm_num at heq
  have hz : (1 / 2 : ℂ) ∈ U := ⟨mem_ball_zero_iff.mpr (by norm_num), by norm_num⟩
  have hφz : φ (1 / 2) ∈ U := hmaps hz
  have hderiv_half : deriv φ (1 / 2) = 1 := by
    have hd : HasDerivAt φ (2 * (1 / 2 : ℂ)) (1 / 2) := by
      simpa using hasDerivAt_pow 2 (1 / 2 : ℂ)
    rw [hd.deriv]
    norm_num
  have hneq : bergmanKernel volume U (1 / 2) (1 / 2) ≠
      bergmanKernel volume U (φ (1 / 2)) (φ (1 / 2)) *
        (LinearMap.det (fderiv ℂ φ (1 / 2)).toLinearMap *
          conj (LinearMap.det (fderiv ℂ φ (1 / 2)).toLinearMap)) := by
    rw [bergmanKernel_puncturedUnitDisk hz hz, bergmanKernel_puncturedUnitDisk hφz hφz,
      det_fderiv_complex, hderiv_half, map_one, mul_one, mul_one]
    have hLHS : ((Real.pi : ℂ) * (1 - (1 / 2 : ℂ) * conj (1 / 2)) ^ 2)⁻¹ =
        (16 / 9 : ℂ) * (Real.pi : ℂ)⁻¹ := by
      have hconj : conj (1 / 2 : ℂ) = 1 / 2 := by
        simp only [map_div₀, map_one, map_ofNat]
      rw [hconj]
      field_simp [Real.pi_ne_zero]
      ring
    have hRHS : ((Real.pi : ℂ) * (1 - (1 / 2 : ℂ) ^ 2 * conj ((1 / 2 : ℂ) ^ 2)) ^ 2)⁻¹ =
        (256 / 225 : ℂ) * (Real.pi : ℂ)⁻¹ := by
      have hconj : conj ((1 / 2 : ℂ) ^ 2) = 1 / 4 := by
        simp only [map_pow, map_div₀, map_one, map_ofNat]
        norm_num
      rw [hconj]
      field_simp [Real.pi_ne_zero]
      ring
    dsimp only [φ]
    rw [hLHS, hRHS]
    intro heq
    have hpi : (Real.pi : ℂ)⁻¹ ≠ 0 := inv_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hnum := mul_right_cancel₀ hpi heq
    norm_num at hnum
  exact ⟨φ, U, 1 / 2, hU, hz, hdiff, hmaps, hsurj, hdet_ne, hnot_bihol, hneq⟩

end Witnesses

end Complex
