/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.DolbeaultSymbol
public import PaperLib.Geometry.IndexTheory.DolbeaultLaplacian
public import PaperLib.Analysis.Pseudodifferential.SobolevCalculus.Elliptic
public import TauCeti.Analysis.Sobolev.BesselPotential.Duality
public import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Chart
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# Sobolev Bridge and Holomorphic Chart Representation of `(0, q)`-Forms

Connects global `(0, q)`-forms on a complex manifold `M` to Euclidean `(0, q)`-valued fields in
holomorphic chart coordinates and localized Sobolev elliptic pseudodifferential calculus:

1. **Sobolev bridge (`SobolevBridge`)**: `localizedSymbol`, `spatialMatrixSymbol`,
   `spatialMatrixCLM`, quantitative elliptic regularity lift
   `exists_lift_and_norm_le_of_quantizeSobolev_eq`, and `H^0` distributional pairing
   `inner_toDistr_quantizeSobolev_zero_eq` / `inner_toDistr_inclusion_spatialMatrixCLM`.
2. **Chart coordinate forms (`ChartForms`)**: `chartCoordCLE`, `chartDomain`, `chartMap`,
   `chartPt`, `chartTangentMap`, `castZeroAddForm`, `chartPullbackForm`, `chartZeroQ`,
   `chartZeroQ_delBarType`, and `pushChartZeroQ`.
-/

public section

noncomputable section

open Bundle FiberBundle Filter MeasureTheory Riemannian.Tensor Set Topology
open scoped BesselPotentialSpace ComplexConjugate ContDiff InnerProductSpace Manifold
  RealInnerProductSpace SchwartzMap TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

/-! ### Part 1: Sobolev bridge for localized elliptic symbols and smooth matrix multipliers -/

section SobolevBridge

variable {m : ℕ} {d : ℝ} {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- Spatial localization `ψ(x) • a(x, ξ)` of a classical symbol `a` by a scalar Schwartz cutoff
`ψ`. -/
def localizedSymbol (ψ : 𝓢(CoordinateSpace m, ℂ)) (a : ClassicalSymbol m V W d) :
    ClassicalSymbol m V W d :=
  ClassicalSymbol.inclusion 0 (by simp) ((ClassicalSymbol.ofSpatialSchwartz W ψ).comp a)

omit [CompleteSpace V] [CompleteSpace W] in
theorem coefficient_localizedSymbol (ψ : 𝓢(CoordinateSpace m, ℂ))
    (a : ClassicalSymbol m V W d) (z : CoordinateSpace m × CoordinateSpace m) :
    (localizedSymbol ψ a).toSymbol.coefficient z = ψ z.1 • a.toSymbol.coefficient z := by
  simp only [localizedSymbol, ClassicalSymbol.toSymbol_inclusion, Symbol.coefficient_inclusion,
    ClassicalSymbol.toSymbol_comp, Symbol.coefficient_comp,
    ClassicalSymbol.toSymbol_ofSpatialSchwartz, Symbol.coefficient_ofSpatialSchwartz,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp]

omit [CompleteSpace V] [CompleteSpace W] in
theorem hasCompactSpatialSupport_localizedSymbol {ψ : 𝓢(CoordinateSpace m, ℂ)}
    (hψ : HasCompactSupport (ψ : CoordinateSpace m → ℂ)) (a : ClassicalSymbol m V W d) :
    (localizedSymbol ψ a).toSymbol.HasCompactSpatialSupport := by
  rw [localizedSymbol, ClassicalSymbol.toSymbol_inclusion, ClassicalSymbol.toSymbol_comp,
    ClassicalSymbol.toSymbol_ofSpatialSchwartz]
  exact ((Symbol.hasCompactSpatialSupport_ofSpatialSchwartz W hψ).comp_right _).inclusion _

omit [CompleteSpace V] [CompleteSpace W] in
theorem quantizeSchwartzValue_localizedSymbol (ψ : 𝓢(CoordinateSpace m, ℂ))
    (a : ClassicalSymbol m V W d) (u : 𝓢(CoordinateSpace m, V)) (y : CoordinateSpace m) :
    quantizeSchwartzValue (localizedSymbol ψ a).toSymbol.coefficient u y =
      ψ y • quantizeSchwartzValue a.toSymbol.coefficient u y := by
  rw [quantizeSchwartzValue_def, quantizeSchwartzValue_def, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
  dsimp only
  rw [coefficient_localizedSymbol, smul_apply, smul_comm]

omit [CompleteSpace V] [CompleteSpace W] in
theorem localizedSymbol_eventuallyEq_of_eq_one_nhds {ψ χ : 𝓢(CoordinateSpace m, ℂ)}
    (a : ClassicalSymbol m V W d)
    (hψ1 : ∀ x ∈ tsupport (χ : CoordinateSpace m → ℂ), ∀ᶠ y in 𝓝 x, ψ y = 1) :
    ∀ x ∈ tsupport (χ : CoordinateSpace m → ℂ), ∀ᶠ y in 𝓝 x,
      ∀ ξ, (localizedSymbol ψ a).toSymbol.coefficient (y, ξ) =
        a.toSymbol.coefficient (y, ξ) := by
  intro x hx
  filter_upwards [hψ1 x hx] with y hy ξ
  rw [coefficient_localizedSymbol, hy, one_smul]

private theorem inclusion_comp_quantizeSobolev_eq_of_coeff_eq {m₁ m₂ : ℝ}
    {a₁ : Symbol m V W m₁} {a₂ : Symbol m V W m₂}
    (hcoeff : a₁.coefficient = a₂.coefficient)
    (ha₁ : a₁.HasCompactSpatialSupport) (ha₂ : a₂.HasCompactSpatialSupport)
    {s r : ℝ} (hr₁ : r ≤ s - m₁) (hr₂ : r ≤ s - m₂) :
    BesselPotentialSpace.inclusion hr₁ ∘L a₁.quantizeSobolev ha₁ s =
      BesselPotentialSpace.inclusion hr₂ ∘L a₂.quantizeSobolev ha₂ s := by
  refine BesselPotentialSpace.continuousLinearMap_ext (p := 2) ENNReal.ofNat_ne_top fun u ↦
    BesselPotentialSpace.ext ?_
  ext φ
  simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
    Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply, hcoeff]

/-- **Quantitative Sobolev regularity lift.** If `a` is an elliptic classical symbol of order `d`,
`a_loc` has compact spatial support and agrees with `a` near `tsupport χ`, then for all
`s₀ ≤ s₁` there is a constant `C ≥ 0` (independent of `u` and `f`) such that whenever
`Op_{s₀}(a_loc) u = I_{s₁ - d, s₀ - d} f`, the cutoff `χ u` lifts to `v ∈ H^{s₁}` with
`‖v‖ ≤ C (‖f‖ + ‖u‖)`. -/
theorem exists_lift_and_norm_le_of_quantizeSobolev_eq
    {a a_loc : ClassicalSymbol m V W d} (ha_ell : a.IsElliptic)
    (ha_supp : a_loc.toSymbol.HasCompactSpatialSupport)
    {χ : 𝓢(CoordinateSpace m, ℂ)} (hχ : HasCompactSupport (χ : CoordinateSpace m → ℂ))
    (h_eq : ∀ x ∈ tsupport (χ : CoordinateSpace m → ℂ), ∀ᶠ y in 𝓝 x,
      ∀ ξ, a_loc.toSymbol.coefficient (y, ξ) = a.toSymbol.coefficient (y, ξ))
    {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : H^{s₀}(CoordinateSpace m, V))
      (f : H^{s₁ - d}(CoordinateSpace m, W)),
      a_loc.toSymbol.quantizeSobolev ha_supp s₀ u =
        BesselPotentialSpace.inclusion (by linarith : s₀ - d ≤ s₁ - d) f →
      ∃ v : H^{s₁}(CoordinateSpace m, V),
        BesselPotentialSpace.inclusion hs v = BesselPotentialSpace.smulLeftCLM s₀ χ u ∧
        ‖v‖ ≤ C * (‖f‖ + ‖u‖) := by
  obtain ⟨q, hq, r, hr_supp, hr_smooth, hparam⟩ :=
    ClassicalSymbol.exists_localized_left_parametrix ha_ell ha_supp hχ h_eq
  obtain ⟨rΔ, hrΔ_coeff⟩ := Symbol.isSmoothing_iff.1 hr_smooth (s₀ - s₁)
  have hrΔ_supp : rΔ.HasCompactSpatialSupport := hr_supp.of_coefficient_eq hrΔ_coeff
  set Qop := q.toSymbol.quantizeSobolev hq (s₁ - d)
  set Rop := rΔ.quantizeSobolev hrΔ_supp s₀
  set C := max ‖Qop‖ ‖Rop‖
  refine ⟨C, le_trans (norm_nonneg _) (le_max_left _ _), fun u f hu ↦ ?_⟩
  set v : H^{s₁}(CoordinateSpace m, V) :=
    BesselPotentialSpace.inclusion (le_of_eq (by ring) : s₁ ≤ s₁ - d - -d) (Qop f) -
    BesselPotentialSpace.inclusion (le_of_eq (by ring) : s₁ ≤ s₀ - (s₀ - s₁)) (Rop u)
  refine ⟨v, ?_, ?_⟩
  · have hq_comm := DFunLike.congr_fun
      (Symbol.inclusion_comp_quantizeSobolev hq (by linarith : s₀ - d ≤ s₁ - d)) f
    have hr_eq := DFunLike.congr_fun
      (inclusion_comp_quantizeSobolev_eq_of_coeff_eq hrΔ_coeff hrΔ_supp hr_supp
        (by linarith : s₀ ≤ s₀ - (s₀ - s₁))
        ((sub_zero s₀).symm.le : s₀ ≤ s₀ - 0)) u
    have hp := DFunLike.congr_fun (hparam s₀) u
    simp only [ContinuousLinearMap.comp_apply, add_apply] at hq_comm hr_eq hp
    rw [map_sub, BesselPotentialSpace.inclusion_inclusion, BesselPotentialSpace.inclusion_inclusion,
      ← BesselPotentialSpace.inclusion_inclusion
        (by linarith : s₀ - d - -d ≤ s₁ - d - -d)
        (le_of_eq (by ring) : s₀ ≤ s₀ - d - -d),
      hq_comm, ← hu, hr_eq, hp]
    abel
  · calc ‖v‖
        ≤ ‖BesselPotentialSpace.inclusion
            (le_of_eq (by ring) : s₁ ≤ s₁ - d - -d) (Qop f)‖ +
          ‖BesselPotentialSpace.inclusion
            (le_of_eq (by ring) : s₁ ≤ s₀ - (s₀ - s₁)) (Rop u)‖ :=
          norm_sub_le _ _
      _ ≤ ‖Qop f‖ + ‖Rop u‖ :=
          add_le_add (BesselPotentialSpace.norm_inclusion_apply_le _ _)
            (BesselPotentialSpace.norm_inclusion_apply_le _ _)
      _ ≤ ‖Qop‖ * ‖f‖ + ‖Rop‖ * ‖u‖ :=
          add_le_add (Qop.le_opNorm f) (Rop.le_opNorm u)
      _ ≤ C * ‖f‖ + C * ‖u‖ :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      _ = C * (‖f‖ + ‖u‖) := by ring

/-- Smooth compactly supported operator-valued multiplier as an order-`0` symbol. -/
def spatialMatrixSymbol (M : CoordinateSpace m → V →L[ℂ] W) (hM : ContDiff ℝ ∞ M) :
    Symbol m V W 0 :=
  (ClassicalSymbol.ofSpatial M hM).toSymbol

omit [CompleteSpace V] [CompleteSpace W] in
theorem hasCompactSpatialSupport_spatialMatrixSymbol {M : CoordinateSpace m → V →L[ℂ] W}
    (hM : ContDiff ℝ ∞ M) (hM_supp : HasCompactSupport M) :
    (spatialMatrixSymbol M hM).HasCompactSpatialSupport := by
  rw [spatialMatrixSymbol, ClassicalSymbol.toSymbol_ofSpatial]
  exact (Symbol.hasCompactSpatialSupport_ofSpatial_iff hM).2 hM_supp

/-- Pointwise multiplication by a smooth compactly supported operator field `M` as a bounded
operator `H^s(ℝᵐ; V) →L[ℂ] H^s(ℝᵐ; W)`. -/
def spatialMatrixCLM (M : CoordinateSpace m → V →L[ℂ] W) (hM : ContDiff ℝ ∞ M)
    (hM_supp : HasCompactSupport M) (s : ℝ) :
    H^{s}(CoordinateSpace m, V) →L[ℂ] H^{s}(CoordinateSpace m, W) :=
  BesselPotentialSpace.inclusion ((sub_zero s).symm.le : s ≤ s - 0) ∘L
    (spatialMatrixSymbol M hM).quantizeSobolev
      (hasCompactSpatialSupport_spatialMatrixSymbol hM hM_supp) s

theorem inclusion_spatialMatrixCLM {M : CoordinateSpace m → V →L[ℂ] W}
    (hM : ContDiff ℝ ∞ M) (hM_supp : HasCompactSupport M) {t s : ℝ} (hts : t ≤ s)
    (v : H^{s}(CoordinateSpace m, V)) :
    BesselPotentialSpace.inclusion hts (spatialMatrixCLM M hM hM_supp s v) =
      spatialMatrixCLM M hM hM_supp t (BesselPotentialSpace.inclusion hts v) := by
  have hcomm := DFunLike.congr_fun
    (Symbol.inclusion_comp_quantizeSobolev
      (hasCompactSpatialSupport_spatialMatrixSymbol hM hM_supp) hts) v
  simp only [spatialMatrixCLM, ContinuousLinearMap.comp_apply] at hcomm ⊢
  rw [BesselPotentialSpace.inclusion_inclusion,
    ← BesselPotentialSpace.inclusion_inclusion
      (by linarith : t - 0 ≤ s - 0) ((sub_zero t).symm.le : t ≤ t - 0),
    hcomm]

/-- **`H^0` distributional pairing for compactly spatially supported symbols.** If on Schwartz
functions `u` the pairing `∫ ⟪e, φ(y) • Op(a) u(y)⟫` equals `∫ ⟪g(y), u(y)⟫` for a
fixed `g ∈ L²(ℝᵐ; V)`, then the same identity holds for every `u ∈ H^0(ℝᵐ; V)`. -/
theorem inner_toDistr_quantizeSobolev_zero_eq {a : Symbol m V W d}
    (ha_supp : a.HasCompactSpatialSupport) (e : W) (φ : 𝓢(CoordinateSpace m, ℂ))
    {g : CoordinateSpace m → V} (hg : MemLp g 2 volume)
    (hschwartz : ∀ u : 𝓢(CoordinateSpace m, V),
      ∫ y, ⟪e, φ y • quantizeSchwartzValue a.coefficient u y⟫_ℂ =
        ∫ y, ⟪g y, u y⟫_ℂ)
    (u : H^{0}(CoordinateSpace m, V)) :
    ⟪e, (a.quantizeSobolev ha_supp 0 u).toDistr φ⟫_ℂ = ∫ y, ⟪g y, u.toLp y⟫_ℂ := by
  let evalW : H^{0 - d}(CoordinateSpace m, W) →L[ℂ] W :=
    ((ContinuousLinearMap.lsmul ℂ ℂ).flip.besselPotentialPairing (0 - d) 2 2).flip
      (SchwartzMap.toBesselPotentialSpaceCLM (-(0 - d)) 2 φ)
  let T₁ : H^{0}(CoordinateSpace m, V) →L[ℂ] ℂ :=
    (innerSL ℂ e).comp (evalW.comp (a.quantizeSobolev ha_supp 0))
  let toL2 : H^{0}(CoordinateSpace m, V) →L[ℂ] Lp V 2 (volume : Measure (CoordinateSpace m)) :=
    (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace m) V 0 2).toLinearIsometry
      |>.toContinuousLinearMap
  let T₂ : H^{0}(CoordinateSpace m, V) →L[ℂ] ℂ := (innerSL ℂ (hg.toLp g)).comp toL2
  have hT₁_apply (v : H^{0}(CoordinateSpace m, V)) :
      T₁ v = ⟪e, (a.quantizeSobolev ha_supp 0 v).toDistr φ⟫_ℂ := by
    simp only [T₁, evalW, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      ContinuousLinearMap.flip_apply]
    rw [BesselPotentialSpace.toDistr_apply_eq_besselPotentialPairing 2]
  have hT₂_apply (v : H^{0}(CoordinateSpace m, V)) :
      T₂ v = ∫ y, ⟪g y, v.toLp y⟫_ℂ := by
    simp only [T₂, toL2, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      BesselPotentialSpace.toLpₗᵢ_apply, L2.inner_def]
    refine integral_congr_ae (hg.coeFn_toLp.mono fun y hy ↦ ?_)
    dsimp only
    rw [hy]
  have hEq : T₁ = T₂ := by
    refine BesselPotentialSpace.continuousLinearMap_ext
      (p := 2) ENNReal.ofNat_ne_top fun u₀ ↦ ?_
    rw [hT₁_apply, hT₂_apply, Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply]
    have hint : Integrable (fun y ↦ φ y • quantizeSchwartzValue a.coefficient u₀ y) := by
      have hmem1 : MemLp (fun y ↦ φ y) 2 volume := φ.memLp 2 volume
      have hmem2 : MemLp (quantizeSchwartzValue a.coefficient u₀) 2 volume :=
        ha_supp.memLp_quantizeSchwartzValue u₀ 2
      have hprod := hmem1.norm.integrable_mul hmem2.norm
      refine Integrable.mono' hprod
        (φ.continuous.aestronglyMeasurable.smul
          (a.continuous_quantizeSchwartzValue_coefficient u₀).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y ↦ ?_)
      simp only [Pi.mul_apply, norm_smul, le_rfl]
    change (innerSL ℂ e) (∫ y, φ y • quantizeSchwartzValue a.coefficient u₀ y) = _
    rw [← (innerSL ℂ e).integral_comp_comm hint]
    simp only [innerSL_apply_apply]
    rw [hschwartz u₀]
    refine integral_congr_ae ?_
    filter_upwards [SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero (p := 2) u₀ ▸
      u₀.coeFn_toLp 2 volume] with y hy
    rw [hy]
  rw [← hT₁_apply u, ← hT₂_apply u, hEq]

/-- Distributional pairing of `spatialMatrixCLM M hM hM_supp s v` when `0 ≤ s` and
`0 - d ≤ s`: testing against `φ` and `e` integrates
`⟪star (φ y) • e, M y (I_{s,0} v).toLp y⟫`. -/
theorem inner_toDistr_inclusion_spatialMatrixCLM {M : CoordinateSpace m → V →L[ℂ] W}
    (hM : ContDiff ℝ ∞ M) (hM_supp : HasCompactSupport M) {s : ℝ} (hs0 : 0 ≤ s)
    (hsd : 0 - d ≤ s) (v : H^{s}(CoordinateSpace m, V)) (e : W)
    (φ : 𝓢(CoordinateSpace m, ℂ)) :
    ⟪e, (BesselPotentialSpace.inclusion hsd
        (spatialMatrixCLM M hM hM_supp s v)).toDistr φ⟫_ℂ =
      ∫ y, ⟪star (φ y) • e, M y ((BesselPotentialSpace.inclusion hs0 v).toLp y)⟫_ℂ := by
  have hdistr :
      (BesselPotentialSpace.inclusion hsd (spatialMatrixCLM M hM hM_supp s v)).toDistr =
        ((spatialMatrixSymbol M hM).quantizeSobolev
          (hasCompactSpatialSupport_spatialMatrixSymbol hM hM_supp) 0
          (BesselPotentialSpace.inclusion hs0 v)).toDistr := by
    have h1 := inclusion_spatialMatrixCLM hM hM_supp hs0 v
    rw [BesselPotentialSpace.toDistr_inclusion, ← BesselPotentialSpace.toDistr_inclusion hs0, h1,
      spatialMatrixCLM, ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion]
  rw [hdistr]
  let g : CoordinateSpace m → V := fun y ↦ (M y).adjoint (star (φ y) • e)
  have hg_cont : Continuous g := by
    let adjEquiv : (V →L[ℂ] W) ≃ₗᵢ⋆[ℂ] (W →L[ℂ] V) := ContinuousLinearMap.adjoint
    have hadj : Continuous (fun y ↦ (M y).adjoint) :=
      adjEquiv.continuous.comp hM.continuous
    exact hadj.clm_apply ((continuous_star.comp φ.continuous).smul continuous_const)
  have hg_supp : HasCompactSupport g :=
    hM_supp.mono (Function.support_subset_iff'.mpr fun y hy ↦ by
      change (M y).adjoint (star (φ y) • e) = 0
      rw [Function.notMem_support.mp hy, map_zero, zero_apply])
  have hg_mem : MemLp g 2 volume := hg_cont.memLp_of_hasCompactSupport hg_supp
  have hschwartz (u₀ : 𝓢(CoordinateSpace m, V)) :
      ∫ y, ⟪e, φ y •
          quantizeSchwartzValue (spatialMatrixSymbol M hM).coefficient u₀ y⟫_ℂ =
        ∫ y, ⟪g y, u₀ y⟫_ℂ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    have hq : quantizeSchwartzValue (spatialMatrixSymbol M hM).coefficient u₀ y =
        M y (u₀ y) := by
      rw [spatialMatrixSymbol, ClassicalSymbol.toSymbol_ofSpatial]
      have hc : (Symbol.ofSpatial M hM).coefficient = fun p ↦ M p.1 :=
        funext (Symbol.coefficient_ofSpatial M hM)
      rw [hc]
      exact quantizeSchwartzValue_comp_fst M u₀ y
    dsimp only
    rw [hq, ContinuousLinearMap.adjoint_inner_left, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_star]
  rw [inner_toDistr_quantizeSobolev_zero_eq
    (hasCompactSpatialSupport_spatialMatrixSymbol hM hM_supp) e φ hg_mem hschwartz]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  exact ContinuousLinearMap.adjoint_inner_left _ _ _

/-- Two elements of `H^t(ℝᵐ; W)` with the same pointwise inner-product pairings against all
`e : W` and scalar Schwartz functions `φ` are equal. -/
theorem besselPotentialSpace_eq_of_inner_toDistr_eq {t : ℝ}
    {w₁ w₂ : H^{t}(CoordinateSpace m, W)}
    (h : ∀ (e : W) (φ : 𝓢(CoordinateSpace m, ℂ)),
      ⟪e, w₁.toDistr φ⟫_ℂ = ⟪e, w₂.toDistr φ⟫_ℂ) :
    w₁ = w₂ := by
  refine BesselPotentialSpace.ext ?_
  ext φ
  exact ext_inner_left ℂ fun e ↦ h e φ

end SobolevBridge

/-! ### Part 2: Complex chart coordinates and exact formula for `∂bar` -/

section ChartForms

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The real continuous linear equivalence `E ≃L[ℝ] CoordinateSpace (2 * n)` obtained from a
complex isomorphism `eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)` composed with
`complexToRealEuclideanCLE n`. -/
def chartCoordCLE {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) :
    E ≃L[ℝ] CoordinateSpace (2 * n) :=
  ((eE.toLinearEquiv.restrictScalars ℝ).toContinuousLinearEquiv).trans
    (complexToRealEuclideanCLE n)

theorem chartCoordCLE_apply {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (v : E) :
    chartCoordCLE eE v = complexToRealEuclideanCLE n (eE v) := by
  rfl

theorem chartCoordCLE_smul_I {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (v : E) :
    chartCoordCLE eE (Complex.I • v) = stdComplexStruct n (chartCoordCLE eE v) := by
  simp [chartCoordCLE_apply, stdComplexStruct_apply, map_smul]

theorem chartCoordCLE_symm_stdComplexStruct {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n))
    (v : CoordinateSpace (2 * n)) :
    (chartCoordCLE eE).symm (stdComplexStruct n v) = Complex.I • (chartCoordCLE eE).symm v := by
  apply (chartCoordCLE eE).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, chartCoordCLE_smul_I,
    ContinuousLinearEquiv.apply_symm_apply]

theorem flatEuclideanForm_eq_inner_chartCoordCLE {n : ℕ}
    (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (v w : E) :
    flatEuclideanForm eE v w = ⟪chartCoordCLE eE v, chartCoordCLE eE w⟫_ℝ := by
  simp [flatEuclideanForm_apply, chartCoordCLE_apply]

/-- The open coordinate domain in `CoordinateSpace (2 * n)` corresponding to
`(chartAt E x₀).target`. -/
def chartDomain {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) :
    Set (CoordinateSpace (2 * n)) :=
  (chartCoordCLE eE).symm ⁻¹' (extChartAt 𝓘(ℝ, E) x₀).target

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem mem_chartDomain_iff {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M)
    {y : CoordinateSpace (2 * n)} :
    y ∈ chartDomain eE x₀ ↔
      (chartCoordCLE eE).symm y ∈ (extChartAt 𝓘(ℝ, E) x₀).target := by
  exact Iff.rfl

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem isOpen_chartDomain {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) :
    IsOpen (chartDomain eE x₀) := by
  have ht : IsOpen (extChartAt 𝓘(ℝ, E) x₀).target := by
    simpa [extChartAt] using (chartAt E x₀).open_target
  exact ht.preimage (chartCoordCLE eE).symm.continuous

/-- The coordinate map from `M` into `CoordinateSpace (2 * n)` for the chart at `x₀`. -/
def chartMap {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) (x : M) :
    CoordinateSpace (2 * n) :=
  chartCoordCLE eE (extChartAt 𝓘(ℝ, E) x₀ x)

/-- The inverse coordinate map from `CoordinateSpace (2 * n)` to `M` for the chart at `x₀`. -/
def chartPt {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M)
    (y : CoordinateSpace (2 * n)) : M :=
  (extChartAt 𝓘(ℝ, E) x₀).symm ((chartCoordCLE eE).symm y)

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem chartPt_def {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M)
    (y : CoordinateSpace (2 * n)) :
    chartPt eE x₀ y = (extChartAt 𝓘(ℝ, E) x₀).symm ((chartCoordCLE eE).symm y) := by
  rfl

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem chartMap_mem_chartDomain {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M)
    {x : M} (hx : x ∈ (chartAt E x₀).source) :
    chartMap eE x₀ x ∈ chartDomain eE x₀ := by
  simp only [chartDomain, chartMap, mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
  exact (extChartAt 𝓘(ℝ, E) x₀).map_source (by simpa [extChartAt_source] using hx)

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem chartPt_mem_source {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M)
    {y : CoordinateSpace (2 * n)} (hy : y ∈ chartDomain eE x₀) :
    chartPt eE x₀ y ∈ (chartAt E x₀).source := by
  rw [chartPt]
  simpa [extChartAt_source] using (extChartAt 𝓘(ℝ, E) x₀).map_target hy

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem chartPt_chartMap {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M)
    {x : M} (hx : x ∈ (chartAt E x₀).source) :
    chartPt eE x₀ (chartMap eE x₀ x) = x := by
  simp only [chartPt, chartMap, ContinuousLinearEquiv.symm_apply_apply]
  exact (extChartAt 𝓘(ℝ, E) x₀).left_inv (by simpa [extChartAt_source] using hx)

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem chartMap_chartPt {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M)
    {y : CoordinateSpace (2 * n)} (hy : y ∈ chartDomain eE x₀) :
    chartMap eE x₀ (chartPt eE x₀ y) = y := by
  simp only [chartMap, chartPt]
  rw [(extChartAt 𝓘(ℝ, E) x₀).right_inv hy, ContinuousLinearEquiv.apply_symm_apply]

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem continuousOn_chartPt {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) :
    ContinuousOn (chartPt eE x₀) (chartDomain eE x₀) :=
  (continuousOn_extChartAt_symm (I := 𝓘(ℝ, E)) x₀).comp
    (chartCoordCLE eE).symm.continuous.continuousOn (fun _ hy ↦ hy)

theorem contMDiffOn_chartPt {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) :
    ContMDiffOn 𝓘(ℝ, CoordinateSpace (2 * n)) 𝓘(ℝ, E) ∞
      (chartPt eE x₀) (chartDomain eE x₀) :=
  (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) x₀).comp
    (chartCoordCLE eE).symm.contDiff.contMDiff.contMDiffOn (fun _ hy ↦ hy)

/-- The tangent-space coordinate map `CoordinateSpace (2 * n) →L[ℝ] T_{chartPt y} M` induced by
the preferred chart at `x₀`. -/
def chartTangentMap {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M)
    (y : CoordinateSpace (2 * n)) :
    CoordinateSpace (2 * n) →L[ℝ] TangentSpace 𝓘(ℝ, E) (chartPt eE x₀ y) :=
  ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ (chartPt eE x₀ y)).comp
    (chartCoordCLE eE).symm.toContinuousLinearMap

theorem chartTangentMap_apply {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M)
    (y v : CoordinateSpace (2 * n)) :
    chartTangentMap eE x₀ y v =
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ (chartPt eE x₀ y)
        ((chartCoordCLE eE).symm v) := by
  rfl

theorem chartTangentMap_stdComplexStruct {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n))
    (x₀ : M) {y : CoordinateSpace (2 * n)} (hy : y ∈ chartDomain eE x₀)
    (v : CoordinateSpace (2 * n)) :
    (ofComplexManifold E M).toEndomorphism (chartPt eE x₀ y) (chartTangentMap eE x₀ y v) =
      chartTangentMap eE x₀ y (stdComplexStruct n v) := by
  have hp : chartPt eE x₀ y ∈ (chartAt E x₀).source := chartPt_mem_source eE x₀ hy
  set p := chartPt eE x₀ y
  set w : E := (chartCoordCLE eE).symm v
  have hcore :=
    TangentBundle.symmL_trivializationAt_eq_core (I := 𝓘(ℝ, E)) (b₀ := x₀) (b := p) hp
  have h1 : ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ p w : E) =
      tangentCoordChange 𝓘(ℝ, E) x₀ p p w :=
    congrArg (fun f ↦ f w) hcore
  have h2 :
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ p (Complex.I • w) : E) =
      tangentCoordChange 𝓘(ℝ, E) x₀ p p (Complex.I • w) :=
    congrArg (fun f ↦ f (Complex.I • w)) hcore
  have htc : tangentCoordChange 𝓘(ℝ, E) x₀ p p (Complex.I • w) =
      Complex.I • tangentCoordChange 𝓘(ℝ, E) x₀ p p w := by
    rw [tangentCoordChange_restrictScalars ℝ (𝕜' := ℂ) ⟨hp, mem_chart_source E p⟩]
    exact (tangentCoordChange 𝓘(ℂ, E) x₀ p p).map_smul Complex.I w
  change ((ofComplexManifold E M).toEndomorphism p (chartTangentMap eE x₀ y v) : E) =
    (chartTangentMap eE x₀ y (stdComplexStruct n v) : E)
  rw [chartTangentMap_apply, chartTangentMap_apply, chartCoordCLE_symm_stdComplexStruct]
  let vE : E := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ p w
  have h1' : vE = tangentCoordChange 𝓘(ℝ, E) x₀ p p w := h1
  have hJ : ((ofComplexManifold E M).toEndomorphism p
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ p w) : E) =
      Complex.I • vE :=
    ofComplexManifold_apply (E := E) p vE
  rw [hJ, h1', h2, htc]

/-- Reindexing linear isometry equivalence removing the leading `0 +` from `Fin (0 + q)` on
complex alternating forms. -/
def castZeroAddForm {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] (q : ℕ) :
    (A [⋀^Fin (0 + q)]→L[ℝ] ℂ) ≃ₗᵢ[ℂ] (A [⋀^Fin q]→L[ℝ] ℂ) where
  toFun α :=
    { α.toAlternatingMap.domDomCongr (finCongr (Nat.zero_add q)) with
      cont := α.cont.comp (continuous_pi fun i ↦ continuous_apply _) }
  invFun β :=
    { β.toAlternatingMap.domDomCongr (finCongr (Nat.zero_add q)).symm with
      cont := β.cont.comp (continuous_pi fun i ↦ continuous_apply _) }
  map_add' _ _ := by ext v; rfl
  map_smul' _ _ := by ext v; rfl
  left_inv α := by
    ext v
    change α ((v ∘ (finCongr (Nat.zero_add q)).symm) ∘ finCongr (Nat.zero_add q)) = α v
    rfl
  right_inv β := by
    ext v
    change β ((v ∘ finCongr (Nat.zero_add q)) ∘ (finCongr (Nat.zero_add q)).symm) = β v
    rfl
  norm_map' α := by
    apply le_antisymm
    · rw [ContinuousAlternatingMap.opNorm_le_iff (norm_nonneg _)]
      intro v
      change ‖α (v ∘ finCongr (Nat.zero_add q))‖ ≤ ‖α‖ * ∏ i, ‖v i‖
      refine (α.le_opNorm _).trans_eq ?_
      congr 1
      exact Equiv.prod_comp (finCongr (Nat.zero_add q)) (fun j ↦ ‖v j‖)
    · rw [ContinuousAlternatingMap.opNorm_le_iff (norm_nonneg _)]
      intro v
      have hv : v = (v ∘ (finCongr (Nat.zero_add q)).symm) ∘ finCongr (Nat.zero_add q) := by
        funext i; simp
      conv_lhs => rw [hv]
      let α' : A [⋀^Fin q]→L[ℝ] ℂ :=
        { α.toAlternatingMap.domDomCongr (finCongr (Nat.zero_add q)) with
          cont := α.cont.comp (continuous_pi fun i ↦ continuous_apply _) }
      change ‖α' (v ∘ (finCongr (Nat.zero_add q)).symm)‖ ≤ ‖α'‖ * ∏ i, ‖v i‖
      refine (α'.le_opNorm _).trans_eq ?_
      congr 1
      exact Equiv.prod_comp (finCongr (Nat.zero_add q)).symm (fun j ↦ ‖v j‖)

@[simp]
theorem castZeroAddForm_apply {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] (q : ℕ)
    (α : A [⋀^Fin (0 + q)]→L[ℝ] ℂ) (v : Fin q → A) :
    castZeroAddForm q α v = α (v ∘ finCongr (Nat.zero_add q)) := by
  rfl

@[simp]
theorem castZeroAddForm_symm_apply {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] (q : ℕ)
    (β : A [⋀^Fin q]→L[ℝ] ℂ) (v : Fin (0 + q) → A) :
    (castZeroAddForm q).symm β v = β (v ∘ (finCongr (Nat.zero_add q)).symm) := by
  rfl

theorem castZeroAddForm_isOfType {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {J : A →L[ℝ] A} {q : ℕ} {α : A [⋀^Fin (0 + q)]→L[ℝ] ℂ}
    (hα : α.IsOfType J 0 q) :
    (castZeroAddForm q α).IsOfType J 0 q := by
  rw [ContinuousAlternatingMap.isOfType_iff]
  refine ⟨Nat.zero_add q, ?_⟩
  ext v
  have hv := congrArg (fun η ↦ η (v ∘ finCongr (Nat.zero_add q)))
    (ContinuousAlternatingMap.isOfType_iff.mp hα).2
  rw [ContinuousLinearMap.alternatingDerivation_apply,
    ContinuousAlternatingMap.smul_apply] at hv ⊢
  rw [castZeroAddForm_apply, ← hv]
  refine (Equiv.sum_comp (M := ℂ) (finCongr (Nat.zero_add q)) _).symm.trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [castZeroAddForm_apply]
  congr 1
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update, hj]

theorem castZeroAddForm_symm_isOfType {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {J : A →L[ℝ] A} {q : ℕ} {β : A [⋀^Fin q]→L[ℝ] ℂ} (hβ : β.IsOfType J 0 q) :
    ((castZeroAddForm q).symm β).IsOfType J 0 q := by
  rw [ContinuousAlternatingMap.isOfType_iff]
  refine ⟨rfl, ?_⟩
  ext v
  have hv := congrArg (fun η ↦ η (v ∘ (finCongr (Nat.zero_add q)).symm))
    (ContinuousAlternatingMap.isOfType_iff.mp hβ).2
  rw [ContinuousLinearMap.alternatingDerivation_apply,
    ContinuousAlternatingMap.smul_apply] at hv ⊢
  rw [castZeroAddForm_symm_apply, ← hv]
  refine (Equiv.sum_comp (M := ℂ) (finCongr (Nat.zero_add q)).symm _).symm.trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [castZeroAddForm_symm_apply]
  congr 1
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update, hj]

theorem castZeroAddForm_compContinuousLinearMap {A B : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] (q : ℕ)
    (α : B [⋀^Fin (0 + q)]→L[ℝ] ℂ) (L : A →L[ℝ] B) :
    castZeroAddForm q (α.compContinuousLinearMap L) =
      (castZeroAddForm q α).compContinuousLinearMap L := by
  ext v
  simp [castZeroAddForm_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rfl

/-- Raw pullback of a rough `k`-form on `M` into `CoordinateSpace (2 * n)` via the chart at `x₀`.
-/
def chartPullbackForm {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) {k : ℕ}
    (φ : RoughForm 𝓘(ℝ, E) M ℂ k) (y : CoordinateSpace (2 * n)) :
    CoordinateSpace (2 * n) [⋀^Fin k]→L[ℝ] ℂ :=
  (φ.inChartAt x₀ ((chartCoordCLE eE).symm y)).compContinuousLinearMap
    (chartCoordCLE eE).symm.toContinuousLinearMap

theorem chartPullbackForm_eq_comp_chartTangentMap {n : ℕ}
    (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) {k : ℕ}
    (φ : RoughForm 𝓘(ℝ, E) M ℂ k) {y : CoordinateSpace (2 * n)}
    (hy : y ∈ chartDomain eE x₀) :
    chartPullbackForm eE x₀ φ y =
      (φ (chartPt eE x₀ y)).compContinuousLinearMap (chartTangentMap eE x₀ y) := by
  have hp : chartPt eE x₀ y ∈ (chartAt E x₀).source := chartPt_mem_source eE x₀ hy
  have hleft : extChartAt 𝓘(ℝ, E) x₀ (chartPt eE x₀ y) = (chartCoordCLE eE).symm y :=
    (extChartAt 𝓘(ℝ, E) x₀).right_inv hy
  ext v
  rw [chartPullbackForm, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, RoughForm.inChartAt_apply]
  change φ (chartPt eE x₀ y) (fun i ↦ _) = φ (chartPt eE x₀ y) _
  congr 1
  funext i
  simp only [Function.comp_apply, chartTangentMap, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]
  rw [TangentBundle.symmL_trivializationAt (I := 𝓘(ℝ, E)) hp, hleft]
  rfl

/-- Coordinate reading of a smooth `(0, q)`-form in the chart at `x₀`, valued in the Hilbert space
`↥(zeroQSubmodule n q)`. -/
def chartZeroQ {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) {q : ℕ}
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) (y : CoordinateSpace (2 * n)) :
    ↥(zeroQSubmodule n q) :=
  formToZeroQ n q (castZeroAddForm q (chartPullbackForm eE x₀ α.1.1 y))

theorem chartZeroQ_def {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) {q : ℕ}
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) (y : CoordinateSpace (2 * n)) :
    chartZeroQ eE x₀ α y =
      formToZeroQ n q (castZeroAddForm q (chartPullbackForm eE x₀ α.1.1 y)) := by
  rfl

theorem chartZeroQ_add {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) {q : ℕ}
    (α β : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) (y : CoordinateSpace (2 * n)) :
    chartZeroQ eE x₀ (α + β) y = chartZeroQ eE x₀ α y + chartZeroQ eE x₀ β y := by
  have h1 : chartPullbackForm eE x₀ (α + β).1.1 y =
      chartPullbackForm eE x₀ α.1.1 y + chartPullbackForm eE x₀ β.1.1 y := by
    ext v; simp [chartPullbackForm, RoughForm.inChartAt_apply]
  simp only [chartZeroQ, h1, map_add]

theorem chartZeroQ_smul {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) {q : ℕ}
    (c : ℂ) (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q)
    (y : CoordinateSpace (2 * n)) :
    chartZeroQ eE x₀ (c • α) y = c • chartZeroQ eE x₀ α y := by
  have h1 : chartPullbackForm eE x₀ (c • α).1.1 y =
      c • chartPullbackForm eE x₀ α.1.1 y := by
    ext v; simp [chartPullbackForm, RoughForm.inChartAt_apply]
  simp only [chartZeroQ, h1, map_smul]

theorem chartZeroQ_zero {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) {q : ℕ}
    (y : CoordinateSpace (2 * n)) :
    chartZeroQ eE x₀ (0 : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) y = 0 := by
  have h1 : chartPullbackForm eE x₀ (0 : (ofComplexManifold E M).typeForms (F := ℂ) 0 q).1.1 y =
      0 := by
    ext v; simp [chartPullbackForm]
  simp only [chartZeroQ, h1, map_zero]

theorem isOfType_castZeroAddForm_chartPullbackForm {n : ℕ}
    (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) {q : ℕ}
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) {y : CoordinateSpace (2 * n)}
    (hy : y ∈ chartDomain eE x₀) :
    (castZeroAddForm q (chartPullbackForm eE x₀ α.1.1 y)).IsOfType (stdComplexStruct n) 0 q := by
  rw [chartPullbackForm_eq_comp_chartTangentMap eE x₀ α.1.1 hy]
  have hαp : (α.1.1 (chartPt eE x₀ y)).IsOfType
      ((ofComplexManifold E M).toEndomorphism (chartPt eE x₀ y)) 0 q :=
    (SmoothForm.isOfType_iff_forall.mp
      (((ofComplexManifold E M).mem_typeForms 0 q α.1).mp α.2)).2 (chartPt eE x₀ y)
  refine castZeroAddForm_isOfType ?_
  have hproj : ((stdComplexStruct n).typeProjection 0 q
      ((α.1.1 (chartPt eE x₀ y)).compContinuousLinearMap (chartTangentMap eE x₀ y))) =
      (α.1.1 (chartPt eE x₀ y)).compContinuousLinearMap (chartTangentMap eE x₀ y) := by
    rw [ContinuousLinearMap.typeProjection_compContinuousLinearMap
      (chartTangentMap_stdComplexStruct eE x₀ hy), hαp.typeProjection_self]
  rw [← hproj]
  exact (stdComplexStruct n).isOfType_typeProjection (stdComplexStruct_sq n) rfl _

theorem zeroQToForm_chartZeroQ {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M)
    {q : ℕ} (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q)
    {y : CoordinateSpace (2 * n)} (hy : y ∈ chartDomain eE x₀) :
    zeroQToForm n q (chartZeroQ eE x₀ α y) =
      castZeroAddForm q (chartPullbackForm eE x₀ α.1.1 y) := by
  rw [chartZeroQ, zeroQToForm_formToZeroQ]
  exact (isOfType_castZeroAddForm_chartPullbackForm eE x₀ α hy).typeProjection_self

theorem contDiffOn_chartPullbackForm {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n))
    (x₀ : M) {k : ℕ} (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    ContDiffOn ℝ ∞ (chartPullbackForm eE x₀ φ.1) (chartDomain eE x₀) := by
  let _ : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  have ht_open : IsOpen (extChartAt 𝓘(ℝ, E) x₀).target := by
    simpa [extChartAt] using (chartAt E x₀).open_target
  have hin : ContDiffOn ℝ ∞ (RoughForm.inChartAt φ.1 x₀)
      (extChartAt 𝓘(ℝ, E) x₀).target := by
    rw [← ht_open.interior_eq]
    exact φ.isSmoothForm.contDiffOn_inChartAt_interior_target x₀
  have hcomp : ContDiffOn ℝ ∞
      (fun y ↦ RoughForm.inChartAt φ.1 x₀ ((chartCoordCLE eE).symm y))
      (chartDomain eE x₀) :=
    hin.comp (chartCoordCLE eE).symm.contDiff.contDiffOn (fun _ hy ↦ hy)
  let pullLin : (E [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℝ]
      (CoordinateSpace (2 * n) [⋀^Fin k]→L[ℝ] ℂ) :=
    { toFun := fun α ↦ α.compContinuousLinearMap (chartCoordCLE eE).symm.toContinuousLinearMap
      map_add' := fun _ _ ↦ by ext v; rfl
      map_smul' := fun _ _ ↦ by ext v; rfl }
  let pullCLM : (E [⋀^Fin k]→L[ℝ] ℂ) →L[ℝ]
      (CoordinateSpace (2 * n) [⋀^Fin k]→L[ℝ] ℂ) :=
    pullLin.mkContinuous (‖(chartCoordCLE eE).symm.toContinuousLinearMap‖ ^ k) fun α ↦ by
      rw [ContinuousAlternatingMap.opNorm_le_iff (by positivity)]
      intro v
      calc ‖α ((chartCoordCLE eE).symm ∘ v)‖
          ≤ ‖α‖ * ∏ i, ‖(chartCoordCLE eE).symm (v i)‖ := α.le_opNorm _
        _ ≤ ‖α‖ * ∏ i, (‖(chartCoordCLE eE).symm.toContinuousLinearMap‖ * ‖v i‖) :=
            mul_le_mul_of_nonneg_left
              (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
                fun i _ ↦ (chartCoordCLE eE).symm.toContinuousLinearMap.le_opNorm (v i))
              (norm_nonneg _)
        _ = (‖(chartCoordCLE eE).symm.toContinuousLinearMap‖ ^ k * ‖α‖) *
              ∏ i, ‖v i‖ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            ring
  exact pullCLM.contDiff.comp_contDiffOn hcomp

theorem contDiffOn_chartZeroQ {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M)
    {q : ℕ} (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    ContDiffOn ℝ ∞ (chartZeroQ eE x₀ α) (chartDomain eE x₀) := by
  have _ : FiniteDimensional ℂ (CoordinateSpace (2 * n) [⋀^Fin q]→L[ℝ] ℂ) :=
    Module.Finite.equiv (formToEuclidean n q).symm
  have _ : FiniteDimensional ℝ (CoordinateSpace (2 * n) [⋀^Fin q]→L[ℝ] ℂ) :=
    Module.Finite.trans ℂ _
  let projCLM : (CoordinateSpace (2 * n) [⋀^Fin q]→L[ℝ] ℂ) →L[ℝ]
      ↥(zeroQSubmodule n q) :=
    ((formToZeroQ n q).restrictScalars ℝ).toContinuousLinearMap
  have h1 :=
    ((castZeroAddForm q).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).contDiff
      |>.comp_contDiffOn (contDiffOn_chartPullbackForm eE x₀ α.1)
  exact projCLM.contDiff.comp_contDiffOn h1

private theorem extDeriv_eq_sum_wedgeLeftC {n q : ℕ}
    {φ : CoordinateSpace (2 * n) → (CoordinateSpace (2 * n) [⋀^Fin q]→L[ℝ] ℂ)}
    {y : CoordinateSpace (2 * n)} (hφ : DifferentiableAt ℝ φ y) :
    extDeriv φ y =
      ∑ j : Fin (2 * n), wedgeLeftC (EuclideanSpace.single j 1) (coordinateDeriv [j] φ y) := by
  ext v
  rw [extDeriv_apply hφ, ContinuousAlternatingMap.sum_apply]
  have hterm (i : Fin (q + 1)) :
      fderiv ℝ (fun w ↦ φ w (i.removeNth v)) y (v i) =
        ∑ j : Fin (2 * n),
          (⟪EuclideanSpace.single j (1 : ℝ), v i⟫_ℝ : ℂ) *
            coordinateDeriv [j] φ y (i.removeNth v) := by
    have hv : v i = ∑ j : Fin (2 * n),
        ⟪EuclideanSpace.single j (1 : ℝ), v i⟫_ℝ • EuclideanSpace.single j (1 : ℝ) := by
      have hb := (EuclideanSpace.basisFun (Fin (2 * n)) ℝ).sum_repr' (v i)
      conv_lhs => rw [← hb]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [EuclideanSpace.basisFun_apply]
    conv_lhs => rw [hv, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, fderiv_continuousAlternatingMap_apply_const_apply hφ, Complex.real_smul]
    congr 1
    simp only [coordinateDeriv_cons, coordinateDeriv_nil]
  simp_rw [hterm, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [wedgeLeftC_apply]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private theorem extDeriv_chartPullbackForm {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n))
    (x₀ : M) {q : ℕ} (α : SmoothForm 𝓘(ℝ, E) M ℂ (0 + q)) {y : CoordinateSpace (2 * n)}
    (hy : y ∈ chartDomain eE x₀) :
    castZeroAddForm (q + 1) (chartPullbackForm eE x₀ (mextDeriv α.1) y) =
      extDeriv (fun w ↦ castZeroAddForm q (chartPullbackForm eE x₀ α.1 w)) y := by
  let L : CoordinateSpace (2 * n) →L[ℝ] E := (chartCoordCLE eE).symm.toContinuousLinearMap
  have ht_open : IsOpen (extChartAt 𝓘(ℝ, E) x₀).target := by
    simpa [extChartAt] using (chartAt E x₀).open_target
  have hLy : L y ∈ interior (extChartAt 𝓘(ℝ, E) x₀).target := by
    rw [ht_open.interior_eq]; exact hy
  have hα_in : DifferentiableAt ℝ (RoughForm.inChartAt α.1 x₀) (L y) := by
    let _ : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by
      simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
    have hcd := α.isSmoothForm.contDiffOn_inChartAt_interior_target x₀
    exact (hcd.contDiffAt (isOpen_interior.mem_nhds hLy)).differentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hφ_diff :
      DifferentiableAt ℝ (fun w ↦ castZeroAddForm q (chartPullbackForm eE x₀ α.1 w)) y := by
    let castCLM : (CoordinateSpace (2 * n) [⋀^Fin (0 + q)]→L[ℝ] ℂ) →L[ℝ]
        (CoordinateSpace (2 * n) [⋀^Fin q]→L[ℝ] ℂ) :=
      (castZeroAddForm q).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
    exact ((castCLM.contDiff.comp_contDiffOn
      (contDiffOn_chartPullbackForm eE x₀ α)).contDiffAt
        ((isOpen_chartDomain eE x₀).mem_nhds hy)).differentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  ext v
  have hLy' : (chartCoordCLE eE).symm y ∈ interior (extChartAt 𝓘(ℝ, E) x₀).target := hLy
  have hα_in' : DifferentiableAt ℝ (RoughForm.inChartAt α.1 x₀) ((chartCoordCLE eE).symm y) :=
    hα_in
  rw [castZeroAddForm_apply, chartPullbackForm,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    (α.isSmoothForm.of_le (by simp)).inChartAt_mextDeriv_eq_extDeriv x₀ hLy',
    extDeriv_apply hα_in', extDeriv_apply hφ_diff]
  refine (Equiv.sum_comp (M := ℂ) (finCongr (Nat.zero_add (q + 1))).symm _).symm.trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine congrArg₂ (· • ·) (by simp) ?_
  have hrem : ((finCongr (Nat.zero_add (q + 1))).symm i).removeNth
      (L ∘ (v ∘ finCongr (Nat.zero_add (q + 1)))) =
      L ∘ (i.removeNth v ∘ finCongr (Nat.zero_add q)) := by
    ext j
    simp only [Function.comp_apply, Fin.removeNth, Fin.succAbove]
    split_ifs with h1 h2 h2
    · exact congrArg (fun k ↦ L (v k)) (Fin.ext (by simp))
    · exfalso; apply h2; exact Fin.lt_def.2 (by simpa using Fin.lt_def.1 h1)
    · exfalso; apply h1; exact Fin.lt_def.2 (by simpa using Fin.lt_def.1 h2)
    · exact congrArg (fun k ↦ L (v k)) (Fin.ext (by simp))
  have hfun : (fun w ↦ castZeroAddForm q (chartPullbackForm eE x₀ α.1 w) (i.removeNth v)) =
      (fun z ↦ RoughForm.inChartAt α.1 x₀ z
        (((finCongr (Nat.zero_add (q + 1))).symm i).removeNth
          (L ∘ (v ∘ finCongr (Nat.zero_add (q + 1)))))) ∘ L := by
    funext w
    simp only [Function.comp_apply, castZeroAddForm_apply, chartPullbackForm,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, hrem]
    rfl
  have hdiff_at :
      DifferentiableAt ℝ
        (fun z ↦ RoughForm.inChartAt α.1 x₀ z
          (((finCongr (Nat.zero_add (q + 1))).symm i).removeNth
            (L ∘ (v ∘ finCongr (Nat.zero_add (q + 1))))))
        (L y) :=
    (ContinuousAlternatingMap.apply ℝ E ℂ
      (((finCongr (Nat.zero_add (q + 1))).symm i).removeNth
        (L ∘ (v ∘ finCongr (Nat.zero_add (q + 1)))))).differentiableAt.comp (L y) hα_in
  rw [hfun, fderiv_comp y hdiff_at L.differentiableAt, ContinuousLinearMap.comp_apply, L.fderiv]
  simp [L]

/-- **Exact coordinate formula for `∂bar`**: in any holomorphic chart at `x₀`,
`chartZeroQ (∂bar α) y = ∑_j modelWedge e_j (∂_j (chartZeroQ α) y)`. -/
theorem chartZeroQ_delBarType {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M)
    {q : ℕ} (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q)
    {y : CoordinateSpace (2 * n)} (hy : y ∈ chartDomain eE x₀) :
    chartZeroQ eE x₀ ((ofComplexManifold E M).delBarType 0 q α) y =
      ∑ j : Fin (2 * n), modelWedge n q (EuclideanSpace.single j 1)
        (coordinateDeriv [j] (chartZeroQ eE x₀ α) y) := by
  have hα : α.1.IsOfType (ofComplexManifold E M) 0 q :=
    ((ofComplexManifold E M).mem_typeForms 0 q α.1).mp α.2
  have hdelBar : ((ofComplexManifold E M).delBarType 0 q α).1 =
      (ofComplexManifold E M).typeProjection 0 (q + 1)
        (mextDerivₗ 𝓘(ℝ, E) (0 + q) α.1) := by
    rw [SmoothAlmostComplexStructure.coe_delBarType, hα.delBar_eq]
  have hpull_db : castZeroAddForm (q + 1)
      (chartPullbackForm eE x₀ ((ofComplexManifold E M).delBarType 0 q α).1.1 y) =
      (stdComplexStruct n).typeProjection 0 (q + 1)
        (extDeriv (fun w ↦ castZeroAddForm q (chartPullbackForm eE x₀ α.1.1 w)) y) := by
    rw [hdelBar, chartPullbackForm_eq_comp_chartTangentMap eE x₀ _ hy,
      SmoothAlmostComplexStructure.coe_typeProjection]
    dsimp only
    rw [mextDerivₗ_apply,
      ← ContinuousLinearMap.typeProjection_compContinuousLinearMap
        (chartTangentMap_stdComplexStruct eE x₀ hy),
      ← chartPullbackForm_eq_comp_chartTangentMap eE x₀ (mextDeriv α.1.1) hy,
      ← extDeriv_chartPullbackForm eE x₀ α.1 hy]
    have hcomm (β : CoordinateSpace (2 * n) [⋀^Fin (0 + (q + 1))]→L[ℝ] ℂ) :
        castZeroAddForm (q + 1) ((stdComplexStruct n).typeProjection 0 (q + 1) β) =
          (stdComplexStruct n).typeProjection 0 (q + 1) (castZeroAddForm (q + 1) β) := by
      have h1 : (castZeroAddForm (q + 1)
          ((stdComplexStruct n).typeProjection 0 (q + 1) β)).IsOfType
          (stdComplexStruct n) 0 (q + 1) :=
        castZeroAddForm_isOfType ((stdComplexStruct n).isOfType_typeProjection
          (stdComplexStruct_sq n) rfl β)
      have h2 := congrArg (castZeroAddForm (q + 1))
        ((stdComplexStruct n).sum_typeProjection β)
      rw [map_sum] at h2
      conv_rhs => rw [← h2, map_sum]
      rw [Finset.sum_eq_single (0, q + 1)]
      · exact h1.typeProjection_self.symm
      · intro pq hpq hne
        have hpq_is : ((stdComplexStruct n).typeProjection pq.1 pq.2 β).IsOfType
            (stdComplexStruct n) pq.1 pq.2 :=
          (stdComplexStruct n).isOfType_typeProjection (stdComplexStruct_sq n)
            (Finset.mem_antidiagonal.1 hpq) β
        have hpq_cast : (castZeroAddForm (q + 1)
            ((stdComplexStruct n).typeProjection pq.1 pq.2 β)).IsOfType
            (stdComplexStruct n) pq.1 pq.2 := by
          rw [ContinuousAlternatingMap.isOfType_iff]
          refine ⟨by have := (ContinuousAlternatingMap.isOfType_iff.mp hpq_is).1; omega, ?_⟩
          ext v
          have hv := congrArg (fun η ↦ η (v ∘ finCongr (Nat.zero_add (q + 1))))
            (ContinuousAlternatingMap.isOfType_iff.mp hpq_is).2
          rw [ContinuousLinearMap.alternatingDerivation_apply,
            ContinuousAlternatingMap.smul_apply] at hv ⊢
          rw [castZeroAddForm_apply, ← hv]
          refine (Equiv.sum_comp (M := ℂ) (finCongr (Nat.zero_add (q + 1))) _).symm.trans ?_
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [castZeroAddForm_apply]
          congr 1; ext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [Function.update, hj]
        exact hpq_cast.typeProjection_of_ne (Ne.symm hne)
      · intro h; exact (h (Finset.mem_antidiagonal.2 rfl)).elim
    exact hcomm _
  have hφ_diff :
      DifferentiableAt ℝ
        (fun w ↦ castZeroAddForm q (chartPullbackForm eE x₀ α.1.1 w)) y := by
    let castCLM : (CoordinateSpace (2 * n) [⋀^Fin (0 + q)]→L[ℝ] ℂ) →L[ℝ]
        (CoordinateSpace (2 * n) [⋀^Fin q]→L[ℝ] ℂ) :=
      (castZeroAddForm q).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
    exact ((castCLM.contDiff.comp_contDiffOn
      (contDiffOn_chartPullbackForm eE x₀ α.1)).contDiffAt
        ((isOpen_chartDomain eE x₀).mem_nhds hy)).differentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  rw [chartZeroQ, hpull_db]
  have hidem : formToZeroQ n (q + 1) ((stdComplexStruct n).typeProjection 0 (q + 1)
      (extDeriv (fun w ↦ castZeroAddForm q (chartPullbackForm eE x₀ α.1.1 w)) y)) =
      formToZeroQ n (q + 1)
        (extDeriv (fun w ↦ castZeroAddForm q (chartPullbackForm eE x₀ α.1.1 w)) y) := by
    apply Function.LeftInverse.injective (formToZeroQ_zeroQToForm n (q + 1))
    rw [zeroQToForm_formToZeroQ, zeroQToForm_formToZeroQ,
      ((stdComplexStruct n).isOfType_typeProjection (stdComplexStruct_sq n)
        (Nat.zero_add (q + 1)) _).typeProjection_self]
  rw [hidem, extDeriv_eq_sum_wedgeLeftC hφ_diff, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hev : (fun w ↦ castZeroAddForm q (chartPullbackForm eE x₀ α.1.1 w)) =ᶠ[𝓝 y]
      fun w ↦ zeroQToForm n q (chartZeroQ eE x₀ α w) := by
    filter_upwards [(isOpen_chartDomain eE x₀).mem_nhds hy] with w hw
    exact (zeroQToForm_chartZeroQ eE x₀ α hw).symm
  rw [(hev.coordinateDeriv [j]).eq_of_nhds]
  let zCLM : ↥(zeroQSubmodule n q) →L[ℝ] (CoordinateSpace (2 * n) [⋀^Fin q]→L[ℝ] ℂ) :=
    ((zeroQToForm n q).restrictScalars ℝ).toContinuousLinearMap
  have hcd_α : ContDiffAt ℝ 1 (chartZeroQ eE x₀ α) y :=
    ((contDiffOn_chartZeroQ eE x₀ α).contDiffAt ((isOpen_chartDomain eE x₀).mem_nhds hy)).of_le
      (by simp)
  have hlin : coordinateDeriv [j] (fun w ↦ zeroQToForm n q (chartZeroQ eE x₀ α w)) y =
      zeroQToForm n q (coordinateDeriv [j] (chartZeroQ eE x₀ α) y) := by
    change coordinateDeriv [j] (zCLM ∘ chartZeroQ eE x₀ α) y =
      zCLM (coordinateDeriv [j] (chartZeroQ eE x₀ α) y)
    simp only [coordinateDeriv_cons, coordinateDeriv_nil]
    rw [fderiv_comp y zCLM.differentiableAt (hcd_α.differentiableAt one_ne_zero),
      zCLM.fderiv, ContinuousLinearMap.comp_apply]
  rw [hlin]
  apply Function.LeftInverse.injective (formToZeroQ_zeroQToForm n (q + 1))
  rw [zeroQToForm_formToZeroQ, zeroQToForm_modelWedge,
    wedgeZeroOne_eq_typeProjection (stdComplexStruct_sq n) (stdComplexStruct_inner n)
      (zeroQToForm_isOfType n q _)]

/-- Pushforward of a smooth compactly supported `↥(zeroQSubmodule n q)`-valued coordinate field
supported in `chartDomain eE x₀` to a global smooth `(0, q)`-form on `M`. -/
def pushChartZeroQ [T2Space M] {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M)
    {q : ℕ} (g : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n q))
    (hg : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    (hg_sub : tsupport g ⊆ chartDomain eE x₀) :
    (ofComplexManifold E M).typeForms (F := ℂ) 0 q := by
  classical
  let η : E → E [⋀^Fin (0 + q)]→L[ℝ] ℂ := fun z ↦
    ((castZeroAddForm q).symm (zeroQToForm n q (g (chartCoordCLE eE z)))).compContinuousLinearMap
      (chartCoordCLE eE).toContinuousLinearMap
  let ηR : RoughForm 𝓘(ℝ, E) E ℂ (0 + q) := η
  let φ : RoughForm 𝓘(ℝ, E) M ℂ (0 + q) := fun x ↦
    if x ∈ (chartAt E x₀).source then
      mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) ηR x
    else 0
  have hη_smooth : ContDiff ℝ ∞ η := by
    let zCLM : ↥(zeroQSubmodule n q) →L[ℝ]
        (CoordinateSpace (2 * n) [⋀^Fin q]→L[ℝ] ℂ) :=
      ((zeroQToForm n q).restrictScalars ℝ).toContinuousLinearMap
    let pullLin : (CoordinateSpace (2 * n) [⋀^Fin (0 + q)]→L[ℝ] ℂ) →ₗ[ℝ]
        (E [⋀^Fin (0 + q)]→L[ℝ] ℂ) :=
      { toFun := fun α ↦ α.compContinuousLinearMap (chartCoordCLE eE).toContinuousLinearMap
        map_add' := fun _ _ ↦ by ext v; rfl
        map_smul' := fun _ _ ↦ by ext v; rfl }
    let pullCLM : (CoordinateSpace (2 * n) [⋀^Fin (0 + q)]→L[ℝ] ℂ) →L[ℝ]
        (E [⋀^Fin (0 + q)]→L[ℝ] ℂ) :=
      pullLin.mkContinuous (‖(chartCoordCLE eE).toContinuousLinearMap‖ ^ (0 + q)) fun α ↦ by
        rw [ContinuousAlternatingMap.opNorm_le_iff (by positivity)]
        intro v
        calc ‖α (chartCoordCLE eE ∘ v)‖
            ≤ ‖α‖ * ∏ i, ‖chartCoordCLE eE (v i)‖ := α.le_opNorm _
          _ ≤ ‖α‖ * ∏ i, (‖(chartCoordCLE eE).toContinuousLinearMap‖ * ‖v i‖) :=
              mul_le_mul_of_nonneg_left
                (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
                  fun i _ ↦ (chartCoordCLE eE).toContinuousLinearMap.le_opNorm (v i))
                (norm_nonneg _)
          _ = (‖(chartCoordCLE eE).toContinuousLinearMap‖ ^ (0 + q) * ‖α‖) *
                ∏ i, ‖v i‖ := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              ring
    let castSymm : (CoordinateSpace (2 * n) [⋀^Fin q]→L[ℝ] ℂ) →L[ℝ]
        (CoordinateSpace (2 * n) [⋀^Fin (0 + q)]→L[ℝ] ℂ) :=
      (castZeroAddForm (A := CoordinateSpace (2 * n)) q).symm.toLinearIsometry
        |>.toContinuousLinearMap.restrictScalars ℝ
    exact pullCLM.contDiff.comp
      (castSymm.contDiff.comp (zCLM.contDiff.comp (hg.comp (chartCoordCLE eE).contDiff)))
  have hK_compact : IsCompact (chartPt eE x₀ '' tsupport g) :=
    hg_supp.image_of_continuousOn ((continuousOn_chartPt eE x₀).mono hg_sub)
  have hφ_zero : ∀ x, x ∉ chartPt eE x₀ '' tsupport g → φ x = 0 := by
    intro x hx
    by_cases hs : x ∈ (chartAt E x₀).source
    · have hy_not : chartMap eE x₀ x ∉ tsupport g := by
        intro hy
        exact hx ⟨chartMap eE x₀ x, hy, chartPt_chartMap eE x₀ hs⟩
      have hgy : g (chartMap eE x₀ x) = 0 := image_eq_zero_of_notMem_tsupport hy_not
      simp only [φ, hs, ↓reduceIte]
      ext v
      rw [mpullback_apply]
      change ((castZeroAddForm q).symm (zeroQToForm n q (g (chartMap eE x₀ x))))
          (fun i ↦ chartCoordCLE eE
            ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) x) (v i))) = 0
      rw [hgy, map_zero, map_zero]
      rfl
    · simp only [φ, hs, ↓reduceIte]
  have hφ_smooth : IsSmoothForm 𝓘(ℝ, E) ∞ φ := by
    let _ : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by
      simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
    rw [isSmoothForm_def]
    intro x
    by_cases hs : x ∈ (chartAt E x₀).source
    · have hev :
          (fun z ↦ TotalSpace.mk' (E [⋀^Fin (0 + q)]→L[ℝ] ℂ) z (φ z)) =ᶠ[𝓝 x]
          fun z ↦ TotalSpace.mk' (E [⋀^Fin (0 + q)]→L[ℝ] ℂ) z
            (mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) ηR z) := by
        filter_upwards [(chartAt E x₀).open_source.mem_nhds hs] with z hz
        simp only [φ, hz, ↓reduceIte]
      exact (contMDiffAt_mpullback_extChartAt (by simpa [extChartAt_source] using hs)
        hη_smooth.contDiffWithinAt).congr_of_eventuallyEq hev
    · have hxK : x ∉ chartPt eE x₀ '' tsupport g := by
        rintro ⟨y, hy, rfl⟩
        exact hs (chartPt_mem_source eE x₀ (hg_sub hy))
      have hev : (fun z ↦ TotalSpace.mk' (E [⋀^Fin (0 + q)]→L[ℝ] ℂ) z (φ z)) =ᶠ[𝓝 x]
          fun z ↦ TotalSpace.mk' (E [⋀^Fin (0 + q)]→L[ℝ] ℂ) z 0 := by
        filter_upwards [hK_compact.isClosed.isOpen_compl.mem_nhds hxK] with z hz
        simp [hφ_zero z hz]
      exact ((0 : SmoothForm 𝓘(ℝ, E) M ℂ (0 + q)).contMDiff x).congr_of_eventuallyEq hev
  let φS : SmoothForm 𝓘(ℝ, E) M ℂ (0 + q) := ⟨φ, hφ_smooth.mem_smoothBundleForms⟩
  refine ⟨φS, ((ofComplexManifold E M).mem_typeForms 0 q φS).mpr
    (SmoothForm.isOfType_iff_forall.mpr ⟨rfl, fun x ↦ ?_⟩)⟩
  by_cases hs : x ∈ (chartAt E x₀).source
  · set y := chartMap eE x₀ x
    have hy : y ∈ chartDomain eE x₀ := chartMap_mem_chartDomain eE x₀ hs
    have hpx : chartPt eE x₀ y = x := chartPt_chartMap eE x₀ hs
    have hη_type : ((castZeroAddForm q).symm (zeroQToForm n q (g y))).IsOfType
        (stdComplexStruct n) 0 q :=
      castZeroAddForm_symm_isOfType (zeroQToForm_isOfType n q (g y))
    let Tinv : TangentSpace 𝓘(ℝ, E) x →L[ℝ] CoordinateSpace (2 * n) :=
      (chartCoordCLE eE).toContinuousLinearMap.comp
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).continuousLinearMapAt ℝ x)
    have hφx : φS.1 x =
        ((castZeroAddForm q).symm (zeroQToForm n q (g y))).compContinuousLinearMap Tinv := by
      ext v
      simp only [φS, φ, hs, ↓reduceIte]
      rw [mpullback_apply]
      change ((castZeroAddForm q).symm (zeroQToForm n q (g y)))
          (fun i ↦ chartCoordCLE eE
            ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) x) (v i))) =
        ((castZeroAddForm q).symm (zeroQToForm n q (g y))) (fun i ↦ Tinv (v i))
      congr 1
      funext i
      simp only [Tinv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      congr 1
      rw [TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓘(ℝ, E)) hs]
      rfl
    have hTinv_J : ∀ w : TangentSpace 𝓘(ℝ, E) x,
        stdComplexStruct n (Tinv w) = Tinv ((ofComplexManifold E M).toEndomorphism x w) := by
      intro w
      have h1 : Tinv w = chartCoordCLE eE
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).continuousLinearMapAt
            ℝ x w) := rfl
      have h2 : Tinv ((ofComplexManifold E M).toEndomorphism x w) = chartCoordCLE eE
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).continuousLinearMapAt ℝ x
            ((ofComplexManifold E M).toEndomorphism x w)) := rfl
      have htriv : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).continuousLinearMapAt ℝ x
          ((ofComplexManifold E M).toEndomorphism x w) =
          Complex.I • (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).continuousLinearMapAt
            ℝ x w := by
        have hxb : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet := hs
        rw [Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hxb,
          Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hxb]
        let wE : E := w
        have hw : ((ofComplexManifold E M).toEndomorphism x w : E) = Complex.I • wE :=
          ofComplexManifold_apply (E := E) x wE
        change tangentCoordChange 𝓘(ℝ, E) x x₀ x
            ((ofComplexManifold E M).toEndomorphism x w : E) =
          Complex.I • tangentCoordChange 𝓘(ℝ, E) x x₀ x wE
        rw [hw,
          tangentCoordChange_restrictScalars ℝ (𝕜' := ℂ) ⟨mem_chart_source E x, hs⟩]
        exact (tangentCoordChange 𝓘(ℂ, E) x x₀ x).map_smul Complex.I wE
      rw [h1, h2, htriv, chartCoordCLE_smul_I]
    rw [hφx]
    have hproj : ((ofComplexManifold E M).toEndomorphism x).typeProjection 0 q
        (((castZeroAddForm q).symm (zeroQToForm n q (g y))).compContinuousLinearMap Tinv) =
        ((castZeroAddForm q).symm (zeroQToForm n q (g y))).compContinuousLinearMap Tinv := by
      rw [ContinuousLinearMap.typeProjection_compContinuousLinearMap hTinv_J,
        hη_type.typeProjection_self]
    have hJsq : ∀ v : TangentSpace 𝓘(ℝ, E) x,
        (ofComplexManifold E M).toEndomorphism x
          ((ofComplexManifold E M).toEndomorphism x v) = -v := fun v ↦ by
      let vE : E := v
      have h1 : ((ofComplexManifold E M).toEndomorphism x v : E) = Complex.I • vE :=
        ofComplexManifold_apply (E := E) x vE
      have h2 : ((ofComplexManifold E M).toEndomorphism x (Complex.I • vE : E) : E) =
          Complex.I • (Complex.I • vE) :=
        ofComplexManifold_apply (E := E) x (Complex.I • vE)
      change ((ofComplexManifold E M).toEndomorphism x
        ((ofComplexManifold E M).toEndomorphism x v) : E) = -vE
      rw [h1, h2, smul_smul, Complex.I_mul_I, neg_one_smul]
    rw [← hproj]
    exact ((ofComplexManifold E M).toEndomorphism x).isOfType_typeProjection hJsq rfl _
  · change (φ x).IsOfType _ 0 q
    simp only [φ, hs, ↓reduceIte]
    exact ContinuousAlternatingMap.isOfType_zero_iff.2 rfl

theorem pushChartZeroQ_apply_eq_zero [T2Space M] {n : ℕ}
    (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) {q : ℕ}
    {g : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n q)}
    (hg : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    (hg_sub : tsupport g ⊆ chartDomain eE x₀) {x : M}
    (hx : x ∉ chartPt eE x₀ '' tsupport g) :
    (pushChartZeroQ eE x₀ g hg hg_supp hg_sub).1.1 x = 0 := by
  dsimp only [pushChartZeroQ]
  split_ifs with hs
  · have hy_not : chartMap eE x₀ x ∉ tsupport g := fun hy ↦
      hx ⟨chartMap eE x₀ x, hy, chartPt_chartMap eE x₀ hs⟩
    have hgy : g (chartMap eE x₀ x) = 0 := image_eq_zero_of_notMem_tsupport hy_not
    ext v
    have hmp : (mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀)
        (fun z ↦ ((castZeroAddForm q).symm
          (zeroQToForm n q (g (chartCoordCLE eE z)))).compContinuousLinearMap
          (chartCoordCLE eE).toContinuousLinearMap :
            RoughForm 𝓘(ℝ, E) E ℂ (0 + q)) x) v = 0 := by
      rw [mpullback_apply]
      change ((castZeroAddForm q).symm (zeroQToForm n q (g (chartMap eE x₀ x))))
          (fun i ↦ chartCoordCLE eE
            ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) x) (v i))) = 0
      rw [hgy, map_zero, map_zero]
      rfl
    exact hmp
  · rfl

theorem tsupport_pushChartZeroQ_subset [T2Space M] {n : ℕ}
    (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) {q : ℕ}
    {g : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n q)}
    (hg : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    (hg_sub : tsupport g ⊆ chartDomain eE x₀) :
    _root_.tsupport (α := E [⋀^Fin (0 + q)]→L[ℝ] ℂ)
        (pushChartZeroQ eE x₀ g hg hg_supp hg_sub).1.1 ⊆
      chartPt eE x₀ '' tsupport g := by
  have hK : IsCompact (chartPt eE x₀ '' tsupport g) :=
    hg_supp.image_of_continuousOn ((continuousOn_chartPt eE x₀).mono hg_sub)
  refine closure_minimal (fun x hx ↦ ?_) hK.isClosed
  by_contra hnot
  exact hx (pushChartZeroQ_apply_eq_zero eE x₀ hg hg_supp hg_sub hnot)

theorem chartZeroQ_pushChartZeroQ [T2Space M] {n : ℕ}
    (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) {q : ℕ}
    {g : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n q)}
    (hg : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    (hg_sub : tsupport g ⊆ chartDomain eE x₀) {y : CoordinateSpace (2 * n)}
    (hy : y ∈ chartDomain eE x₀) :
    chartZeroQ eE x₀ (pushChartZeroQ eE x₀ g hg hg_supp hg_sub) y = g y := by
  have hp : chartPt eE x₀ y ∈ (chartAt E x₀).source := chartPt_mem_source eE x₀ hy
  have hpull : chartPullbackForm eE x₀ (pushChartZeroQ eE x₀ g hg hg_supp hg_sub).1.1 y =
      (castZeroAddForm q).symm (zeroQToForm n q (g y)) := by
    let η : E → E [⋀^Fin (0 + q)]→L[ℝ] ℂ := fun z ↦
      ((castZeroAddForm q).symm (zeroQToForm n q
        (g (chartCoordCLE eE z)))).compContinuousLinearMap
        (chartCoordCLE eE).toContinuousLinearMap
    let ηR : RoughForm 𝓘(ℝ, E) E ℂ (0 + q) := η
    have hin : RoughForm.inChartAt (pushChartZeroQ eE x₀ g hg hg_supp hg_sub).1.1 x₀
        ((chartCoordCLE eE).symm y) = ηR ((chartCoordCLE eE).symm y) := by
      have hmp := RoughForm.inChartAt_mpullback_extChartAt (I := 𝓘(ℝ, E)) ηR x₀ hy
      rw [← hmp]
      ext v
      simp only [RoughForm.inChartAt_apply]
      have hpt : (extChartAt 𝓘(ℝ, E) x₀).symm ((chartCoordCLE eE).symm y) =
          chartPt eE x₀ y := rfl
      rw [hpt]
      dsimp only [pushChartZeroQ]
      simp only [hp, ↓reduceIte]
      rfl
    ext v
    rw [chartPullbackForm, ContinuousAlternatingMap.compContinuousLinearMap_apply, hin]
    dsimp only [ηR, η]
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
    congr 1
    funext i
    exact (chartCoordCLE eE).apply_symm_apply (v i)
  rw [chartZeroQ, hpull, LinearIsometryEquiv.apply_symm_apply, formToZeroQ_zeroQToForm]

end ChartForms

end TauCeti
