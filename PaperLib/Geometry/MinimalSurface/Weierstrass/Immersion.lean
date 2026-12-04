/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.DifferentialGeometry.BonnetAssociate
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.MeanCurvature
public import PaperLib.Geometry.MinimalSurface.Weierstrass.Curvature

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Weierstrass Minimal Immersions and Canonical Surfaces

Formalization of Weierstrass minimal immersions on open planar domains `Ω ⊆ ℂ`, bridges to
`ParametricSurface` and `TauCeti.IsMinimalAt`, and canonical surface examples, all proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Weierstrass immersions and antiderivative constructor**: `IsWeierstrassImmersionOn`,
   `isWeierstrassImmersionOn_iff`, `weierstrassOfAntideriv`, and
   `isWeierstrassImmersionOn_weierstrassOfAntideriv`.
2. **Bridges to `ParametricSurface` and `TauCeti`**: `ContDiffOn ℝ ∞` smoothness,
   `IsConformalAt`, `firstFundForm`, `normalCross`, `unitNormal`, Cauchy--Riemann `IsHarmonicAt`,
   `TauCeti.IsMinimalAt`, vanishing scalar `meanCurvature`, and exact
   `ParametricSurface.gaussCurvature` bridge.
3. **Canonical Weierstrass minimal surfaces**: Enneper's surface (`enneperImmersion`),
   Bour's index-$3$ surface (`bourThreeImmersion`), and Bour's index-$1$ surface
   (`bourOneImmersion`).

All public declarations live in `namespace PaperLib.WeierstrassMinimalSurface`.

## Main definitions

* `PaperLib.WeierstrassMinimalSurface.IsWeierstrassImmersionOn`: predicate asserting that a
  parametrized surface `r : ℝ² → ℝ³` has coordinate tangents matching `weierstrassTangentU F`
  and `weierstrassTangentV F` on an open set `Ω ⊆ ℂ` for a nonvanishing holomorphic function `F`.
* `PaperLib.WeierstrassMinimalSurface.weierstrassOfAntideriv`: surface parametrization
  `p ↦ Re (G (p₀ + i p₁))` built from a holomorphic primitive `G : ℂ → Fin 3 → ℂ`.
* `PaperLib.WeierstrassMinimalSurface.enneperImmersion`: Enneper's minimal surface (`F = 1`).
* `PaperLib.WeierstrassMinimalSurface.bourThreeImmersion`: Bour's minimal surface of index `m = 3`
  (`F(w) = w` on `ℂ \ {0}`).
* `PaperLib.WeierstrassMinimalSurface.bourOneImmersion`: Bour's minimal surface of index `m = 1`
  (`F(w) = w⁻¹` on `Complex.slitPlane`).

## Main results

* `PaperLib.WeierstrassMinimalSurface.isWeierstrassImmersionOn_weierstrassOfAntideriv`: any
  holomorphic antiderivative `G` of `weierstrassPhi F` on an open set `Ω` with `F ≠ 0` yields a
  Weierstrass minimal immersion (recovering holomorphicity of `F` on `Ω`).
* `PaperLib.WeierstrassMinimalSurface.IsWeierstrassImmersionOn.isConformalAt`,
  `PaperLib.WeierstrassMinimalSurface.IsWeierstrassImmersionOn.firstFundForm_eq`,
  `PaperLib.WeierstrassMinimalSurface.IsWeierstrassImmersionOn.normalCross_eq`,
  `PaperLib.WeierstrassMinimalSurface.IsWeierstrassImmersionOn.normalCross_ne_zero`,
  `PaperLib.WeierstrassMinimalSurface.IsWeierstrassImmersionOn.unitNormal_eq`: conformality,
  isothermal first fundamental form, regularity, and Gauss map bridge.
* `PaperLib.WeierstrassMinimalSurface.IsWeierstrassImmersionOn.contDiffOn`,
  `PaperLib.WeierstrassMinimalSurface.IsWeierstrassImmersionOn.isHarmonicAt`,
  `PaperLib.WeierstrassMinimalSurface.IsWeierstrassImmersionOn.isMinimalAt`,
  `PaperLib.WeierstrassMinimalSurface.IsWeierstrassImmersionOn.meanCurvature_eq_zero`,
  `PaperLib.WeierstrassMinimalSurface.IsWeierstrassImmersionOn.gaussCurvature_eq`: smoothness,
  harmonicity, minimality (`TauCeti.IsMinimalAt`), vanishing mean curvature, and Gaussian
  curvature formula.
* `PaperLib.WeierstrassMinimalSurface.isWeierstrassImmersionOn_enneper`,
  `PaperLib.WeierstrassMinimalSurface.isWeierstrassImmersionOn_bourThree`,
  `PaperLib.WeierstrassMinimalSurface.isWeierstrassImmersionOn_bourOne`: verification of the
  Enneper and Bour canonical surfaces.

## References

* T. H. Colding and W. P. Minicozzi II, *A Course in Minimal Surfaces*, Graduate Studies in
  Mathematics **121**, American Mathematical Society, Providence, RI, 2011,
  doi:10.1090/gsm/121.
* D. A. Hoffman and R. Osserman, *The geometry of the generalized Gauss map*, Mem. Amer. Math.
  Soc. **28** (1980), no. 236, doi:10.1090/memo/0236.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics **218**,
  Springer, New York, 2012, doi:10.1007/978-1-4419-9982-5.
* W. H. Meeks III and H. Rosenberg, *The uniqueness of the helicoid*, Ann. of Math. (2) **161**
  (2005), no. 2, 727–758, doi:10.4007/annals.2005.161.727.

## Tags

minimal surface, Weierstrass representation, Enneper surface, Bour surface, harmonic map
-/

public section

open Function Matrix WeierstrassMinimalSurface WithLp
open scoped ComplexConjugate ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

namespace PaperLib.WeierstrassMinimalSurface

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Weierstrass Immersions and `ParametricSurface` Bridges -/

section WeierstrassImmersions

/-- A parametric surface `r : ℝ² → ℝ³` is a **Weierstrass minimal immersion** on an open subset
`Ω ⊆ ℂ` generated by a holomorphic Weierstrass function `F : ℂ → ℂ` if `F` is holomorphic and
nonvanishing on `Ω` and at every point `w ∈ Ω` (transferred via `complexEquivEuclidean2`) the
coordinate tangents of `r` equal `weierstrassTangentU F w` and `weierstrassTangentV F w` (i.e.,
`r` is locally a real part of a holomorphic primitive of `weierstrassPhi F`). -/
structure IsWeierstrassImmersionOn (r : ℝ² → ℝ³) (F : ℂ → ℂ) (Ω : Set ℂ) : Prop where
  /-- The parameter domain `Ω ⊆ ℂ` is open. -/
  isOpen : IsOpen Ω
  /-- The Weierstrass generating function `F` is complex-differentiable on `Ω`. -/
  holomorphicOn : DifferentiableOn ℂ F Ω
  /-- The generating function `F` has no zeros on `Ω`. -/
  nonvanishing : ∀ w ∈ Ω, F w ≠ 0
  /-- First coordinate tangent equals `weierstrassTangentU F w`. -/
  tangentU_eq : ∀ w ∈ Ω,
    ParametricSurface.paramTangent r (complexEquivEuclidean2 w) 0 = weierstrassTangentU F w
  /-- Second coordinate tangent equals `weierstrassTangentV F w`. -/
  tangentV_eq : ∀ w ∈ Ω,
    ParametricSurface.paramTangent r (complexEquivEuclidean2 w) 1 = weierstrassTangentV F w

/-- Unfolding characterization of `IsWeierstrassImmersionOn`. -/
theorem isWeierstrassImmersionOn_iff {r : ℝ² → ℝ³} {F : ℂ → ℂ} {Ω : Set ℂ} :
    IsWeierstrassImmersionOn r F Ω ↔
      IsOpen Ω ∧ DifferentiableOn ℂ F Ω ∧ (∀ w ∈ Ω, F w ≠ 0) ∧
        (∀ w ∈ Ω, ParametricSurface.paramTangent r (complexEquivEuclidean2 w) 0 =
          weierstrassTangentU F w) ∧
        (∀ w ∈ Ω, ParametricSurface.paramTangent r (complexEquivEuclidean2 w) 1 =
          weierstrassTangentV F w) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Surface parameterization constructed from a holomorphic antiderivative `G : ℂ → Fin 3 → ℂ`
with `G'(w) = weierstrassPhi F w`: `r(p) = (Re (G (p₀ + i p₁)_k))_k`. -/
@[expose]
def weierstrassOfAntideriv (G : ℂ → Fin 3 → ℂ) : ℝ² → ℝ³ :=
  fun p ↦ toLp 2 fun k ↦ (G (complexEquivEuclidean2.symm p) k).re

/-- Defining formula for `weierstrassOfAntideriv`. -/
theorem weierstrassOfAntideriv_def (G : ℂ → Fin 3 → ℂ) (p : ℝ²) :
    weierstrassOfAntideriv G p = toLp 2 fun k ↦ (G (complexEquivEuclidean2.symm p) k).re := rfl

@[simp, grind =]
theorem weierstrassOfAntideriv_apply (G : ℂ → Fin 3 → ℂ) (p : ℝ²) (k : Fin 3) :
    weierstrassOfAntideriv G p k = (G (complexEquivEuclidean2.symm p) k).re := rfl

private lemma differentiableAt_weierstrassPhi {F : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hF : DifferentiableOn ℂ F Ω) {w : ℂ} (hw : w ∈ Ω) (k : Fin 3) :
    DifferentiableAt ℂ (fun z ↦ weierstrassPhi F z k) w := by
  have hFd : DifferentiableAt ℂ F w := (hF w hw).differentiableAt (hΩ.mem_nhds hw)
  have hPsi : Differentiable ℂ (fun z ↦ weierstrassPsi z k) := by
    fin_cases k
    · exact ((differentiable_const _).sub (differentiable_id.pow 2)).const_mul _
    · exact ((differentiable_const _).add (differentiable_id.pow 2)).const_mul _
    · exact differentiable_id
  exact (hPsi w).mul hFd

private lemma hasFDerivAt_toLp_lin_comp_symm (L : ℂ →L[ℝ] ℝ) {H : ℂ → Fin 3 → ℂ}
    {H' : Fin 3 → ℂ} {w : ℂ} (hH : ∀ k : Fin 3, HasDerivAt (fun z ↦ H z k) (H' k) w) :
    HasFDerivAt (fun q : ℝ² ↦ (toLp 2 fun k ↦ L (H (complexEquivEuclidean2.symm q) k) : ℝ³))
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun k ↦
          L.comp (((ContinuousLinearMap.toSpanSingleton ℂ (H' k)).restrictScalars ℝ).comp
            complexEquivEuclidean2.symm.toContinuousLinearMap)))
      (complexEquivEuclidean2 w) := by
  have hcomp (k : Fin 3) :
      HasFDerivAt (fun q : ℝ² ↦ L (H (complexEquivEuclidean2.symm q) k))
        (L.comp (((ContinuousLinearMap.toSpanSingleton ℂ (H' k)).restrictScalars ℝ).comp
          complexEquivEuclidean2.symm.toContinuousLinearMap))
        (complexEquivEuclidean2 w) := by
    have hHk : HasFDerivAt (fun z ↦ H z k)
        ((ContinuousLinearMap.toSpanSingleton ℂ (H' k)).restrictScalars ℝ)
        (complexEquivEuclidean2.symm (complexEquivEuclidean2 w)) := by
      simpa [complexEquivEuclidean2.symm_apply_apply w] using (hH k).hasFDerivAt.restrictScalars ℝ
    exact L.hasFDerivAt.comp (complexEquivEuclidean2 w)
      (hHk.comp (complexEquivEuclidean2 w)
        complexEquivEuclidean2.symm.toContinuousLinearMap.hasFDerivAt)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt
    |>.comp (complexEquivEuclidean2 w) (hasFDerivAt_pi.mpr hcomp)

private lemma differentiableOn_of_hasDerivAt_weierstrassPhi {G : ℂ → Fin 3 → ℂ} {F : ℂ → ℂ}
    {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hG : ∀ w ∈ Ω, ∀ k : Fin 3, HasDerivAt (fun z ↦ G z k) (weierstrassPhi F w k) w) :
    DifferentiableOn ℂ F Ω := by
  have hphi_diff : ∀ k : Fin 3, DifferentiableOn ℂ (fun z ↦ weierstrassPhi F z k) Ω := by
    intro k w hw
    have hG_diff : DifferentiableOn ℂ (fun z ↦ G z k) Ω :=
      fun z hz ↦ (hG z hz k).differentiableAt.differentiableWithinAt
    refine ((hG_diff.deriv hΩ) w hw).congr_of_eventuallyEq ?_ (hG w hw k).deriv.symm
    filter_upwards [nhdsWithin_le_nhds (hΩ.mem_nhds hw)] with z hz
    exact (hG z hz k).deriv.symm
  intro w hw
  by_cases hw0 : w = 0
  · subst hw0
    have hne : (1 - (0 : ℂ) ^ 2) ≠ 0 := by norm_num
    have h0 : DifferentiableWithinAt ℂ
        (fun z : ℂ ↦ (2 : ℂ) * (1 - z ^ 2)⁻¹ * weierstrassPhi F z 0) Ω 0 :=
      ((differentiableWithinAt_const (2 : ℂ)).mul
        (((differentiableWithinAt_const (1 : ℂ)).sub
          ((differentiableWithinAt_id : DifferentiableWithinAt ℂ id Ω 0).pow 2)).inv hne)).mul
        (hphi_diff 0 0 hw)
    have hev : (fun z ↦ (2 : ℂ) * (1 - z ^ 2)⁻¹ * weierstrassPhi F z 0) =ᶠ[𝓝[Ω] 0] F := by
      have hopen : IsOpen {z : ℂ | 1 - z ^ 2 ≠ 0} :=
        isOpen_ne.preimage (continuous_const.sub (continuous_id.pow 2))
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hne)] with z hz
      simp only [weierstrassPhi_apply, weierstrassPsi_zero]
      field_simp [hz]
    exact h0.congr_of_eventuallyEq hev.symm (by simp [weierstrassPhi_apply, weierstrassPsi_zero])
  · have h2 : DifferentiableWithinAt ℂ (fun z : ℂ ↦ z⁻¹ * weierstrassPhi F z 2) Ω w :=
      ((differentiableWithinAt_id : DifferentiableWithinAt ℂ id Ω w).inv hw0).mul
        (hphi_diff 2 w hw)
    have hev : (fun z ↦ z⁻¹ * weierstrassPhi F z 2) =ᶠ[𝓝[Ω] w] F := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hw0)] with z hz
      simp only [weierstrassPhi_apply, weierstrassPsi_two]
      field_simp [hz]
    exact h2.congr_of_eventuallyEq hev.symm
      (by simp [weierstrassPhi_apply, weierstrassPsi_two, inv_mul_cancel_left₀ hw0])

/-- **Holomorphic antiderivative constructor for `IsWeierstrassImmersionOn`.** If `G_k` is a
holomorphic primitive of `(weierstrassPhi F)_k` on an open set `Ω` where `F` never vanishes, then
`weierstrassOfAntideriv G` satisfies `IsWeierstrassImmersionOn (weierstrassOfAntideriv G) F Ω`. -/
theorem isWeierstrassImmersionOn_weierstrassOfAntideriv {G : ℂ → Fin 3 → ℂ} {F : ℂ → ℂ}
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hF : ∀ w ∈ Ω, F w ≠ 0)
    (hG : ∀ w ∈ Ω, ∀ k : Fin 3, HasDerivAt (fun z ↦ G z k) (weierstrassPhi F w k) w) :
    IsWeierstrassImmersionOn (weierstrassOfAntideriv G) F Ω := by
  -- Step 1: Recover holomorphicity of `F` on `Ω` from holomorphicity of `G' = weierstrassPhi F`.
  have hF_diff : DifferentiableOn ℂ F Ω := differentiableOn_of_hasDerivAt_weierstrassPhi hΩ hG
  -- Step 2: Evaluate `fderiv ℝ (weierstrassOfAntideriv G)` on `(1, i)` via the chain rule.
  have hfderiv_apply (w : ℂ) (hw : w ∈ Ω) (v : ℂ) :
      fderiv ℝ (weierstrassOfAntideriv G) (complexEquivEuclidean2 w) (complexEquivEuclidean2 v) =
        toLp 2 fun k ↦ (weierstrassPhi F w k * v).re := by
    have hfull := hasFDerivAt_toLp_lin_comp_symm Complex.reCLM (hG w hw)
    change HasFDerivAt (weierstrassOfAntideriv G) _ (complexEquivEuclidean2 w) at hfull
    rw [hfull.fderiv]
    ext k
    simp [mul_comm]
  refine ⟨hΩ, hF_diff, hF, ?_, ?_⟩
  · intro w hw
    rw [ParametricSurface.paramTangent_def, ← complexEquivEuclidean2_one, hfderiv_apply w hw 1]
    ext k; simp [weierstrassTangentU_apply]
  · intro w hw
    rw [ParametricSurface.paramTangent_def, ← complexEquivEuclidean2_I,
      hfderiv_apply w hw Complex.I]
    ext k; simp [weierstrassTangentV_apply]

/-- First coordinate tangent vector of a Weierstrass immersion equals `weierstrassTangentU F w`. -/
theorem IsWeierstrassImmersionOn.paramTangent_zero {r : ℝ² → ℝ³} {F : ℂ → ℂ} {Ω : Set ℂ}
    (hr : IsWeierstrassImmersionOn r F Ω) {w : ℂ} (hw : w ∈ Ω) :
    ParametricSurface.paramTangent r (complexEquivEuclidean2 w) 0 = weierstrassTangentU F w :=
  hr.tangentU_eq w hw

/-- Second coordinate tangent vector of a Weierstrass immersion equals `weierstrassTangentV F w`. -/
theorem IsWeierstrassImmersionOn.paramTangent_one {r : ℝ² → ℝ³} {F : ℂ → ℂ} {Ω : Set ℂ}
    (hr : IsWeierstrassImmersionOn r F Ω) {w : ℂ} (hw : w ∈ Ω) :
    ParametricSurface.paramTangent r (complexEquivEuclidean2 w) 1 = weierstrassTangentV F w :=
  hr.tangentV_eq w hw

/-- **Conformality of a Weierstrass immersion.** Every Weierstrass immersion is conformal at
`complexEquivEuclidean2 w` for every `w ∈ Ω`. -/
theorem IsWeierstrassImmersionOn.isConformalAt {r : ℝ² → ℝ³} {F : ℂ → ℂ} {Ω : Set ℂ}
    (hr : IsWeierstrassImmersionOn r F Ω) {w : ℂ} (hw : w ∈ Ω) :
    ParametricSurface.IsConformalAt r (complexEquivEuclidean2 w) := by
  rw [ParametricSurface.isConformalAt_iff, hr.paramTangent_zero hw, hr.paramTangent_one hw,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_weierstrassTangentU,
    norm_weierstrassTangentV, inner_weierstrassTangentU_weierstrassTangentV]
  exact ⟨rfl, rfl⟩

/-- **First fundamental form of a Weierstrass immersion.**
`I = (weierstrassMetricFactor F w)² • 1`. -/
theorem IsWeierstrassImmersionOn.firstFundForm_eq {r : ℝ² → ℝ³} {F : ℂ → ℂ} {Ω : Set ℂ}
    (hr : IsWeierstrassImmersionOn r F Ω) {w : ℂ} (hw : w ∈ Ω) :
    ParametricSurface.firstFundForm r (complexEquivEuclidean2 w) =
      weierstrassMetricFactor F w ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [(hr.isConformalAt hw).firstFundForm_eq_smul_one, hr.paramTangent_zero hw,
    real_inner_self_eq_norm_sq, norm_weierstrassTangentU]

/-- **Normal cross product of a Weierstrass immersion.**
`normalCross r (complexEquivEuclidean2 w) = weierstrassMetricFactor F w ^ 2 • weierstrassNormal`. -/
theorem IsWeierstrassImmersionOn.normalCross_eq {r : ℝ² → ℝ³} {F : ℂ → ℂ} {Ω : Set ℂ}
    (hr : IsWeierstrassImmersionOn r F Ω) {w : ℂ} (hw : w ∈ Ω) :
    ParametricSurface.normalCross r (complexEquivEuclidean2 w) =
      weierstrassMetricFactor F w ^ 2 • weierstrassNormal w := by
  rw [ParametricSurface.normalCross_def, hr.paramTangent_zero hw, hr.paramTangent_one hw,
    cross_weierstrassTangentU_weierstrassTangentV]

/-- **Regularity of a Weierstrass immersion.** Since `F w ≠ 0` on `Ω`,
`normalCross r (complexEquivEuclidean2 w) ≠ 0`. -/
theorem IsWeierstrassImmersionOn.normalCross_ne_zero {r : ℝ² → ℝ³} {F : ℂ → ℂ} {Ω : Set ℂ}
    (hr : IsWeierstrassImmersionOn r F Ω) {w : ℂ} (hw : w ∈ Ω) :
    ParametricSurface.normalCross r (complexEquivEuclidean2 w) ≠ 0 := by
  rw [hr.normalCross_eq hw]
  exact smul_ne_zero (pow_ne_zero 2 (weierstrassMetricFactor_ne_zero (hr.nonvanishing w hw)))
    (fun h ↦ by simpa [h] using norm_weierstrassNormal w)

/-- **Gauss normal bridge.** The `ParametricSurface.unitNormal` of a Weierstrass immersion equals
`weierstrassNormal w`. -/
theorem IsWeierstrassImmersionOn.unitNormal_eq {r : ℝ² → ℝ³} {F : ℂ → ℂ} {Ω : Set ℂ}
    (hr : IsWeierstrassImmersionOn r F Ω) {w : ℂ} (hw : w ∈ Ω) :
    ParametricSurface.unitNormal r (complexEquivEuclidean2 w) = weierstrassNormal w := by
  rw [ParametricSurface.unitNormal_def, hr.normalCross_eq hw, norm_smul,
    Real.norm_of_nonneg (sq_nonneg _), norm_weierstrassNormal, mul_one,
    inv_smul_smul₀ (pow_ne_zero 2 (weierstrassMetricFactor_ne_zero (hr.nonvanishing w hw)))]

private def weierstrassFDerivCLM (F : ℂ → ℂ) (w : ℂ) : ℝ² →L[ℝ] ℝ³ :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (weierstrassTangentU F w) +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight (weierstrassTangentV F w)

private lemma hasDerivAt_weierstrassPhi_at {F : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hF : DifferentiableOn ℂ F Ω) {w : ℂ} (hw : w ∈ Ω) (k : Fin 3) :
    HasDerivAt (fun z ↦ weierstrassPhi F z k) (deriv (fun z ↦ weierstrassPhi F z k) w) w :=
  (differentiableAt_weierstrassPhi hΩ hF hw k).hasDerivAt

private lemma IsWeierstrassImmersionOn.differentiableAt {r : ℝ² → ℝ³} {F : ℂ → ℂ} {Ω : Set ℂ}
    (hr : IsWeierstrassImmersionOn r F Ω) {w : ℂ} (hw : w ∈ Ω) :
    DifferentiableAt ℝ r (complexEquivEuclidean2 w) := by
  by_contra hnot
  have h0 : ParametricSurface.paramTangent r (complexEquivEuclidean2 w) 0 = 0 := by
    rw [ParametricSurface.paramTangent_def, fderiv_zero_of_not_differentiableAt hnot, zero_apply]
  rw [hr.paramTangent_zero hw] at h0
  have hn := norm_weierstrassTangentU F w
  rw [h0, norm_zero] at hn
  exact (weierstrassMetricFactor_ne_zero (hr.nonvanishing w hw)) hn.symm

private lemma IsWeierstrassImmersionOn.fderiv_eq {r : ℝ² → ℝ³} {F : ℂ → ℂ} {Ω : Set ℂ}
    (hr : IsWeierstrassImmersionOn r F Ω) {w : ℂ} (hw : w ∈ Ω) :
    fderiv ℝ r (complexEquivEuclidean2 w) = weierstrassFDerivCLM F w := by
  ext v
  rw [ParametricSurface.fderiv_apply_fin_two, hr.paramTangent_zero hw, hr.paramTangent_one hw]
  simp [weierstrassFDerivCLM]

/-- **Smoothness of a Weierstrass immersion.** Every Weierstrass immersion is `C^∞` on the open
set `complexEquivEuclidean2 '' Ω`. -/
theorem IsWeierstrassImmersionOn.contDiffOn {r : ℝ² → ℝ³} {F : ℂ → ℂ} {Ω : Set ℂ}
    (hr : IsWeierstrassImmersionOn r F Ω) :
    ContDiffOn ℝ ∞ r (complexEquivEuclidean2 '' Ω) := by
  have hU : IsOpen (complexEquivEuclidean2 '' Ω) :=
    complexEquivEuclidean2.toHomeomorph.isOpenMap Ω hr.isOpen
  rw [contDiffOn_infty_iff_fderiv_of_isOpen hU]
  -- Step 1: Differentiability on `complexEquivEuclidean2 '' Ω` follows from `F w ≠ 0`.
  refine ⟨fun _ ⟨w, hw, hp⟩ ↦ hp ▸ (hr.differentiableAt hw).differentiableWithinAt, ?_⟩
  -- Step 2: Express `fderiv ℝ r` via holomorphic `weierstrassPhi F` and transfer `C^∞` regularity.
  have hPhi_cdR : ∀ k : Fin 3, ContDiffOn ℝ ∞ (fun z ↦ weierstrassPhi F z k) Ω :=
    fun k ↦ (DifferentiableOn.contDiffOn
      (fun z hz ↦ (differentiableAt_weierstrassPhi hr.isOpen hr.holomorphicOn hz k)
        |>.differentiableWithinAt) hr.isOpen).restrict_scalars ℝ
  have hsym_cd : ContDiffOn ℝ ∞ (fun p : ℝ² ↦ complexEquivEuclidean2.symm p)
      (complexEquivEuclidean2 '' Ω) :=
    complexEquivEuclidean2.symm.contDiff.contDiffOn
  have hmaps : Set.MapsTo complexEquivEuclidean2.symm (complexEquivEuclidean2 '' Ω) Ω := by
    rintro _ ⟨w, hw, rfl⟩
    simpa using hw
  let e3 : (Fin 3 → ℝ) ≃L[ℝ] ℝ³ := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
  have hcoord (L : ℂ →L[ℝ] ℝ) :
      ContDiffOn ℝ ∞
        (fun p : ℝ² ↦ (toLp 2 fun k ↦ L (weierstrassPhi F (complexEquivEuclidean2.symm p) k) : ℝ³))
        (complexEquivEuclidean2 '' Ω) :=
    e3.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun k ↦ L.contDiff.comp_contDiffOn ((hPhi_cdR k).comp hsym_cd hmaps))
  have htu_cd : ContDiffOn ℝ ∞
      (fun p : ℝ² ↦ weierstrassTangentU F (complexEquivEuclidean2.symm p))
      (complexEquivEuclidean2 '' Ω) := by
    simpa [weierstrassTangentU_def] using hcoord Complex.reCLM
  have htv_cd : ContDiffOn ℝ ∞
      (fun p : ℝ² ↦ weierstrassTangentV F (complexEquivEuclidean2.symm p))
      (complexEquivEuclidean2 '' Ω) := by
    simpa [weierstrassTangentV_def] using hcoord (-Complex.imCLM)
  have hclm_cd : ContDiffOn ℝ ∞
      (fun p : ℝ² ↦ weierstrassFDerivCLM F (complexEquivEuclidean2.symm p))
      (complexEquivEuclidean2 '' Ω) :=
    ((contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : ℝ² ↦
      (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ)) _).smulRight htu_cd).add
      ((contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : ℝ² ↦
        (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ)) _).smulRight htv_cd)
  refine hclm_cd.congr ?_
  rintro p ⟨w, hw, rfl⟩
  rw [LinearIsometryEquiv.symm_apply_apply, hr.fderiv_eq hw]

private lemma IsWeierstrassImmersionOn.contDiffAt_two {r : ℝ² → ℝ³} {F : ℂ → ℂ} {Ω : Set ℂ}
    (hr : IsWeierstrassImmersionOn r F Ω) {w : ℂ} (hw : w ∈ Ω) :
    ContDiffAt ℝ 2 r (complexEquivEuclidean2 w) :=
  ((hr.contDiffOn (complexEquivEuclidean2 w) ⟨w, hw, rfl⟩).contDiffAt
    ((complexEquivEuclidean2.toHomeomorph.isOpenMap Ω hr.isOpen).mem_nhds ⟨w, hw, rfl⟩)).of_le
    (by simp)

/-- **Cauchy--Riemann harmonicity of a Weierstrass immersion.** Every Weierstrass immersion is
harmonic at `complexEquivEuclidean2 w` for every `w ∈ Ω`. -/
theorem IsWeierstrassImmersionOn.isHarmonicAt {r : ℝ² → ℝ³} {F : ℂ → ℂ} {Ω : Set ℂ}
    (hr : IsWeierstrassImmersionOn r F Ω) {w : ℂ} (hw : w ∈ Ω) :
    ParametricSurface.IsHarmonicAt r (complexEquivEuclidean2 w) := by
  have hU : IsOpen (complexEquivEuclidean2 '' Ω) :=
    complexEquivEuclidean2.toHomeomorph.isOpenMap Ω hr.isOpen
  -- Step 1: Identify `∂₀ r` and `∂₁ r` on a neighborhood of `complexEquivEuclidean2 w`.
  have htu : (fun q : ℝ² ↦ ParametricSurface.paramTangent r q 0) =ᶠ[𝓝 (complexEquivEuclidean2 w)]
      fun q ↦ weierstrassTangentU F (complexEquivEuclidean2.symm q) := by
    filter_upwards [hU.mem_nhds ⟨w, hw, rfl⟩] with q hq
    rcases hq with ⟨z, hz, rfl⟩
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact hr.paramTangent_zero hz
  have htv : (fun q : ℝ² ↦ ParametricSurface.paramTangent r q 1) =ᶠ[𝓝 (complexEquivEuclidean2 w)]
      fun q ↦ weierstrassTangentV F (complexEquivEuclidean2.symm q) := by
    filter_upwards [hU.mem_nhds ⟨w, hw, rfl⟩] with q hq
    rcases hq with ⟨z, hz, rfl⟩
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact hr.paramTangent_one hz
  -- Step 2: Differentiate `weierstrassTangentU` and `weierstrassTangentV` via complex-linearity of
  -- `weierstrassPhi F` and apply Cauchy--Riemann.
  have hphi_d := hasDerivAt_weierstrassPhi_at hr.isOpen hr.holomorphicOn hw
  have hderU := hasFDerivAt_toLp_lin_comp_symm Complex.reCLM hphi_d
  have hderV := hasFDerivAt_toLp_lin_comp_symm (-Complex.imCLM) hphi_d
  change HasFDerivAt (fun q : ℝ² ↦ weierstrassTangentU F (complexEquivEuclidean2.symm q)) _
    (complexEquivEuclidean2 w) at hderU
  change HasFDerivAt (fun q : ℝ² ↦ weierstrassTangentV F (complexEquivEuclidean2.symm q)) _
    (complexEquivEuclidean2 w) at hderV
  rw [ParametricSurface.isHarmonicAt_iff, ParametricSurface.paramSecondDeriv_def,
    ParametricSurface.paramSecondDeriv_def, htu.fderiv_eq, htv.fderiv_eq, hderU.fderiv,
    hderV.fderiv]
  ext k
  simp [Complex.mul_im]

/-- **Weierstrass minimal surface theorem.** Every Weierstrass immersion is minimal at
`complexEquivEuclidean2 w` in the sense of `TauCeti.IsMinimalAt` for every `w ∈ Ω`. -/
theorem IsWeierstrassImmersionOn.isMinimalAt {r : ℝ² → ℝ³} {F : ℂ → ℂ} {Ω : Set ℂ}
    (hr : IsWeierstrassImmersionOn r F Ω) {w : ℂ} (hw : w ∈ Ω) :
    TauCeti.IsMinimalAt r (complexEquivEuclidean2 w) :=
  ParametricSurface.isMinimalAt_of_isConformalAt_isHarmonicAt
    (hr.contDiffAt_two hw) (hr.normalCross_ne_zero hw) (hr.isConformalAt hw) (hr.isHarmonicAt hw)

/-- **Scalar mean curvature of a Weierstrass immersion vanishes identically.** -/
theorem IsWeierstrassImmersionOn.meanCurvature_eq_zero {r : ℝ² → ℝ³} {F : ℂ → ℂ} {Ω : Set ℂ}
    (hr : IsWeierstrassImmersionOn r F Ω) {w : ℂ} (hw : w ∈ Ω) :
    ParametricSurface.meanCurvature r (complexEquivEuclidean2 w) = 0 := by
  have hmin := hr.isMinimalAt hw
  rw [TauCeti.isMinimalAt_iff] at hmin
  rw [ParametricSurface.meanCurvature_eq_half_inner_meanCurvatureVector (hr.contDiffAt_two hw),
    hmin.2, inner_zero_right, mul_zero]

/-- **Weingarten--Gaussian curvature bridge.** The `ParametricSurface.gaussCurvature` of a
Weierstrass immersion equals `weierstrassGaussCurvature F w`. -/
theorem IsWeierstrassImmersionOn.gaussCurvature_eq {r : ℝ² → ℝ³} {F : ℂ → ℂ} {Ω : Set ℂ}
    (hr : IsWeierstrassImmersionOn r F Ω) {w : ℂ} (hw : w ∈ Ω) :
    ParametricSurface.gaussCurvature r (complexEquivEuclidean2 w) =
      weierstrassGaussCurvature F w := by
  have hU : IsOpen (complexEquivEuclidean2 '' Ω) :=
    complexEquivEuclidean2.toHomeomorph.isOpenMap Ω hr.isOpen
  have hcd : ContDiffAt ℝ 2 r (complexEquivEuclidean2 w) := hr.contDiffAt_two hw
  -- Step 1: Identify `unitNormal r` locally with `weierstrassNormal ∘ symm` to differentiate it.
  have hN_eq : (fun q : ℝ² ↦ ParametricSurface.unitNormal r q) =ᶠ[𝓝 (complexEquivEuclidean2 w)]
      fun q ↦ weierstrassNormal (complexEquivEuclidean2.symm q) := by
    filter_upwards [hU.mem_nhds ⟨w, hw, rfl⟩] with q hq
    rcases hq with ⟨z, hz, rfl⟩
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact hr.unitNormal_eq hz
  have hN_der (i : Fin 2) :
      fderiv ℝ (fun q ↦ ParametricSurface.unitNormal r q) (complexEquivEuclidean2 w)
          (EuclideanSpace.single i 1) =
        fderiv ℝ weierstrassNormal w (complexEquivEuclidean2.symm (EuclideanSpace.single i 1)) := by
    rw [hN_eq.fderiv_eq]
    have hcomp := (differentiable_weierstrassNormal
      (complexEquivEuclidean2.symm (complexEquivEuclidean2 w))).hasFDerivAt.comp
        (complexEquivEuclidean2 w)
        complexEquivEuclidean2.symm.toContinuousLinearMap.hasFDerivAt
    have hfun : (fun q : ℝ² ↦ weierstrassNormal (complexEquivEuclidean2.symm q)) =
        weierstrassNormal ∘ complexEquivEuclidean2.symm := rfl
    rw [hfun, hcomp.fderiv, ContinuousLinearMap.comp_apply, LinearIsometryEquiv.symm_apply_apply]
    rfl
  -- Step 2: Differentiate `⟪∂_j r, N_r⟫ = 0` to match `secondFundFormMat` with
  -- `weierstrassCurvatureMatrix`.
  have hII_eq (i j : Fin 2) :
      ParametricSurface.secondFundFormMat r (complexEquivEuclidean2 w) i j =
        -inner ℝ (ParametricSurface.paramTangent r (complexEquivEuclidean2 w) j)
          (fderiv ℝ (fun q ↦ ParametricSurface.unitNormal r q) (complexEquivEuclidean2 w)
            (EuclideanSpace.single i 1)) := by
    rw [ParametricSurface.secondFundFormMat_apply]
    have horth : (fun q ↦ inner ℝ (ParametricSurface.paramTangent r q j)
        (ParametricSurface.unitNormal r q)) = fun _ ↦ (0 : ℝ) := by
      funext q; exact ParametricSurface.inner_paramTangent_unitNormal r q j
    have hd_tan : HasFDerivAt (fun q ↦ ParametricSurface.paramTangent r q j)
        (fderiv ℝ (fun q ↦ ParametricSurface.paramTangent r q j) (complexEquivEuclidean2 w))
        (complexEquivEuclidean2 w) :=
      (hcd.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)).differentiableAt.hasFDerivAt
    have hd_norm : HasFDerivAt (fun q ↦ ParametricSurface.unitNormal r q)
        (fderiv ℝ (fun q ↦ ParametricSurface.unitNormal r q) (complexEquivEuclidean2 w))
        (complexEquivEuclidean2 w) := by
      have hNdiff : DifferentiableAt ℝ (fun q ↦ weierstrassNormal (complexEquivEuclidean2.symm q))
          (complexEquivEuclidean2 w) :=
        (differentiable_weierstrassNormal _).comp _
          complexEquivEuclidean2.symm.toContinuousLinearMap.differentiableAt
      exact (hNdiff.congr_of_eventuallyEq hN_eq).hasFDerivAt
    have hd_zero := (hd_tan.inner ℝ hd_norm).fderiv
    have hconst : fderiv ℝ (fun q ↦ inner ℝ (ParametricSurface.paramTangent r q j)
        (ParametricSurface.unitNormal r q)) (complexEquivEuclidean2 w) = 0 := by
      rw [horth]; exact fderiv_const_apply (0 : ℝ)
    have h0 := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1))
      (hd_zero.symm.trans hconst)
    simp only [zero_apply] at h0
    have hprod :
        inner ℝ (fderiv ℝ (fun q ↦ ParametricSurface.paramTangent r q j) (complexEquivEuclidean2 w)
            (EuclideanSpace.single i 1))
            (ParametricSurface.unitNormal r (complexEquivEuclidean2 w)) +
          inner ℝ (ParametricSurface.paramTangent r (complexEquivEuclidean2 w) j)
            (fderiv ℝ (fun q ↦ ParametricSurface.unitNormal r q) (complexEquivEuclidean2 w)
              (EuclideanSpace.single i 1)) = 0 := by
      simpa only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
        ContinuousLinearMap.prod_apply, real_inner_comm, add_comm] using h0
    rw [← ParametricSurface.paramSecondDeriv_def] at hprod
    exact eq_neg_of_add_eq_zero_left hprod
  have hFne := hr.nonvanishing w hw
  have hII_mat (i j : Fin 2) :
      ParametricSurface.secondFundFormMat r (complexEquivEuclidean2 w) i j =
        -(ofLp (ParametricSurface.paramTangent r (complexEquivEuclidean2 w) j) ⬝ᵥ
          (weierstrassCurvatureMatrix F w *ᵥ
            ofLp (ParametricSurface.paramTangent r (complexEquivEuclidean2 w) i))) := by
    rw [hII_eq i j, hN_der i]
    have hdot (x y : ℝ³) : inner ℝ x y = ofLp x ⬝ᵥ ofLp y := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    fin_cases i
    · change -inner ℝ (ParametricSurface.paramTangent r (complexEquivEuclidean2 w) j)
          (fderiv ℝ weierstrassNormal w (complexEquivEuclidean2.symm (EuclideanSpace.single 0 1))) =
        -(ofLp (ParametricSurface.paramTangent r (complexEquivEuclidean2 w) j) ⬝ᵥ
          (weierstrassCurvatureMatrix F w *ᵥ
            ofLp (ParametricSurface.paramTangent r (complexEquivEuclidean2 w) 0)))
      rw [complexEquivEuclidean2_symm_single_zero,
        show fderiv ℝ weierstrassNormal w 1 =
          toLp 2 (weierstrassCurvatureMatrix F w *ᵥ ofLp (weierstrassTangentU F w)) from
            by rw [weierstrassCurvatureMatrix_mulVec_tangentU hFne, toLp_ofLp],
        hdot, ofLp_toLp, hr.paramTangent_zero hw]
    · change -inner ℝ (ParametricSurface.paramTangent r (complexEquivEuclidean2 w) j)
          (fderiv ℝ weierstrassNormal w (complexEquivEuclidean2.symm (EuclideanSpace.single 1 1))) =
        -(ofLp (ParametricSurface.paramTangent r (complexEquivEuclidean2 w) j) ⬝ᵥ
          (weierstrassCurvatureMatrix F w *ᵥ
            ofLp (ParametricSurface.paramTangent r (complexEquivEuclidean2 w) 1)))
      rw [complexEquivEuclidean2_symm_single_one,
        show fderiv ℝ weierstrassNormal w Complex.I =
          toLp 2 (weierstrassCurvatureMatrix F w *ᵥ ofLp (weierstrassTangentV F w)) from
            by rw [weierstrassCurvatureMatrix_mulVec_tangentV hFne, toLp_ofLp],
        hdot, ofLp_toLp, hr.paramTangent_one hw]
  -- Step 3: Divide `det II` by `det I = μ_F(w)^4` and invoke the tangential determinant identity.
  rw [ParametricSurface.gaussCurvature_eq_det_div (hr.normalCross_ne_zero hw),
    hr.firstFundForm_eq hw, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one,
    Matrix.det_fin_two]
  have hm := weierstrassMetricFactor_ne_zero hFne
  have hu := hr.paramTangent_zero hw
  have hv := hr.paramTangent_one hw
  simp only [hII_mat, hu, hv, weierstrassTangentU_eq_metricFactor_smul hFne,
    weierstrassTangentV_eq_metricFactor_smul hFne, ofLp_smul, Matrix.mulVec_smul,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  have htan := tangentialDet_weierstrassCurvatureMatrix hFne
  dsimp at htan
  rw [← htan]
  field_simp [hm]

end WeierstrassImmersions

/-! ### Canonical Minimal Surface Examples -/

section CanonicalExamples

/-- Enneper's minimal surface (`F(w) = 1`) as a Weierstrass immersion constructed from
`G(w) = (w/2 - w³/6, i(w/2 + w³/6), w²/2)`. -/
@[expose]
def enneperImmersion : ℝ² → ℝ³ :=
  weierstrassOfAntideriv fun w ↦
    ![(1 / 2 : ℂ) * (w - w ^ 3 / 3), (Complex.I / 2) * (w + w ^ 3 / 3), w ^ 2 / 2]

/-- Defining formula for `enneperImmersion`. -/
theorem enneperImmersion_def (p : ℝ²) :
    enneperImmersion p = weierstrassOfAntideriv (fun w ↦
      ![(1 / 2 : ℂ) * (w - w ^ 3 / 3), (Complex.I / 2) * (w + w ^ 3 / 3), w ^ 2 / 2]) p := rfl

/-- Witness that `enneperImmersion` is a Weierstrass minimal immersion for `F(w) = 1` on
`Set.univ`. -/
theorem isWeierstrassImmersionOn_enneper :
    IsWeierstrassImmersionOn enneperImmersion (fun _ ↦ 1) Set.univ := by
  refine isWeierstrassImmersionOn_weierstrassOfAntideriv isOpen_univ (fun _ _ ↦ one_ne_zero) ?_
  intro w _ k
  fin_cases k
  · refine (((hasDerivAt_id w).sub ((hasDerivAt_pow 3 w).div_const 3)).const_mul
      (1 / 2 : ℂ)).congr_deriv ?_
    simp [weierstrassPhi_apply, weierstrassPsi_zero]
  · refine (((hasDerivAt_id w).add ((hasDerivAt_pow 3 w).div_const 3)).const_mul
      (Complex.I / 2)).congr_deriv ?_
    simp [weierstrassPhi_apply, weierstrassPsi_one]
  · refine ((hasDerivAt_pow 2 w).div_const (2 : ℂ)).congr_deriv ?_
    simp [weierstrassPhi_apply, weierstrassPsi_two]

/-- Bour's minimal surface of index `m = 3` (`F(w) = w`) on `ℂ \ {0}`, constructed from
`G(w) = (w²/4 - w⁴/8, i(w²/4 + w⁴/8), w³/3)`. -/
@[expose]
def bourThreeImmersion : ℝ² → ℝ³ :=
  weierstrassOfAntideriv fun w ↦
    ![(1 / 2 : ℂ) * (w ^ 2 / 2 - w ^ 4 / 4), (Complex.I / 2) * (w ^ 2 / 2 + w ^ 4 / 4), w ^ 3 / 3]

/-- Defining formula for `bourThreeImmersion`. -/
theorem bourThreeImmersion_def (p : ℝ²) :
    bourThreeImmersion p = weierstrassOfAntideriv (fun w ↦
      ![(1 / 2 : ℂ) * (w ^ 2 / 2 - w ^ 4 / 4), (Complex.I / 2) * (w ^ 2 / 2 + w ^ 4 / 4),
        w ^ 3 / 3]) p := rfl

/-- Witness that `bourThreeImmersion` is a Weierstrass minimal immersion for `F(w) = w` on
`{w : ℂ | w ≠ 0}`. -/
theorem isWeierstrassImmersionOn_bourThree :
    IsWeierstrassImmersionOn bourThreeImmersion id {w : ℂ | w ≠ 0} := by
  refine isWeierstrassImmersionOn_weierstrassOfAntideriv isOpen_ne (fun w hw ↦ hw) ?_
  intro w _ k
  fin_cases k
  · refine ((((hasDerivAt_pow 2 w).div_const 2).sub
      ((hasDerivAt_pow 4 w).div_const 4)).const_mul (1 / 2 : ℂ)).congr_deriv ?_
    simp [weierstrassPhi_apply, weierstrassPsi_zero]; ring
  · refine ((((hasDerivAt_pow 2 w).div_const 2).add
      ((hasDerivAt_pow 4 w).div_const 4)).const_mul (Complex.I / 2)).congr_deriv ?_
    simp [weierstrassPhi_apply, weierstrassPsi_one]; ring
  · refine ((hasDerivAt_pow 3 w).div_const (3 : ℂ)).congr_deriv ?_
    simp [weierstrassPhi_apply, weierstrassPsi_two]; ring

/-- Bour's minimal surface of index `m = 1` (`F(w) = 1 / w`) on the slit plane
`Complex.slitPlane`, constructed from
`G(w) = ((log w - w²/2)/2, i(log w + w²/2)/2, w)`. -/
@[expose]
def bourOneImmersion : ℝ² → ℝ³ :=
  weierstrassOfAntideriv fun w ↦
    ![(1 / 2 : ℂ) * (Complex.log w - w ^ 2 / 2),
      (Complex.I / 2) * (Complex.log w + w ^ 2 / 2), w]

/-- Defining formula for `bourOneImmersion`. -/
theorem bourOneImmersion_def (p : ℝ²) :
    bourOneImmersion p = weierstrassOfAntideriv (fun w ↦
      ![(1 / 2 : ℂ) * (Complex.log w - w ^ 2 / 2),
        (Complex.I / 2) * (Complex.log w + w ^ 2 / 2), w]) p := rfl

/-- Witness that `bourOneImmersion` is a Weierstrass minimal immersion for `F(w) = w⁻¹` on
`Complex.slitPlane`. -/
theorem isWeierstrassImmersionOn_bourOne :
    IsWeierstrassImmersionOn bourOneImmersion Inv.inv Complex.slitPlane := by
  refine isWeierstrassImmersionOn_weierstrassOfAntideriv Complex.isOpen_slitPlane
    (fun w hw ↦ inv_ne_zero (Complex.slitPlane_ne_zero hw)) ?_
  intro w hw k
  have hne : w ≠ 0 := Complex.slitPlane_ne_zero hw
  fin_cases k
  · refine (((Complex.hasDerivAt_log hw).sub
      ((hasDerivAt_pow 2 w).div_const 2)).const_mul (1 / 2 : ℂ)).congr_deriv ?_
    simp [weierstrassPhi_apply, weierstrassPsi_zero]; field_simp [hne]
  · refine (((Complex.hasDerivAt_log hw).add
      ((hasDerivAt_pow 2 w).div_const 2)).const_mul (Complex.I / 2)).congr_deriv ?_
    simp [weierstrassPhi_apply, weierstrassPsi_one]; field_simp [hne]
  · refine (hasDerivAt_id w).congr_deriv ?_
    simp [weierstrassPhi_apply, weierstrassPsi_two, mul_inv_cancel₀ hne]

end CanonicalExamples

end PaperLib.WeierstrassMinimalSurface
end
