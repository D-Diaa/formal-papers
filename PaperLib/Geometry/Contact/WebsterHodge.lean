module

public import PaperLib.Geometry.Contact.VolumeDivergence
public import PaperLib.Geometry.Contact.WebsterMetric
public import TauCeti.Geometry.Contact.Volume
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import TauCeti.Geometry.Manifold.IntegralCurve.Basic

import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.IntegralCurve.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Geodesic Reeb Flows and Three-Dimensional Hodge Duality in the Webster Metric

Building on `PaperLib.Geometry.Contact.WebsterMetric`, this module proves geodesic properties
of Reeb vector fields and exact three-dimensional Hodge-star and codifferential identities in the
Webster metric:

1. **Metric-dual Koszul theorem and geodesic Reeb flows**: on any Riemannian manifold where
   `⟪R_α(x), v⟫ = α_x(v)`, the Koszul formula and Cartan's exterior-derivative identity force
   `∇_{R_α} R_α = 0`, so every integral curve of `R_α` (or of `ξ` on a contact metric manifold) is
   a geodesic.
2. **Three-dimensional Hodge star, codifferential, and eigenform identities**: in dimension `3`
   with the canonical contact orientation `α ∧ dα > 0`, `⋆(dα) = α`, `⋆α = dα`, `d(⋆dα) = dα`,
   `d*(dα) = α`, `d*α = 0`, and `Δα = α`.

## Main declarations

- `TauCeti.SmoothForm.IsContactForm.leviCivitaConnection_reebVectorField_self_eq_zero_of_inner_eq`,
  `ContactGeometry.isGeodesicCurveOn_of_leviCivitaConnection_self_eq_zero`,
  `ContactGeometry.isGeodesicCurve_of_leviCivitaConnection_self_eq_zero`,
  `ContactGeometry.leviCivitaConnection_websterReeb_self_eq_zero`,
  `ContactGeometry.isGeodesicCurveOn_of_isMIntegralCurveOn_websterReeb`,
  `ContactGeometry.isGeodesicCurve_of_isMIntegralCurve_websterReeb`,
  and (in `TauCeti.Manifold`)
  `AlmostContactMetricStructure.IsContactMetric.leviCivitaConnection_ξ_self_eq_zero`,
  `AlmostContactMetricStructure.IsContactMetric.isGeodesicCurveOn_of_isMIntegralCurveOn_ξ`,
  `AlmostContactMetricStructure.IsContactMetric.isGeodesicCurve_of_isMIntegralCurve_ξ`.
- `ContactGeometry.websterVolumeOrientation`,
  `ContactGeometry.websterVolumeOrientation_def`,
  `ContactGeometry.exists_websterOrthonormalBasis`,
  `ContactGeometry.hodgeStar_mextDeriv_websterAlpha`,
  `ContactGeometry.hodgeStar_websterAlpha`,
  `ContactGeometry.mextDeriv_hodgeStar_mextDeriv_websterAlpha`,
  `ContactGeometry.mextDeriv_hodgeStar_mextDeriv_websterAlpha_ne_zero`,
  `ContactGeometry.codifferential_mextDeriv_websterAlpha`,
  `ContactGeometry.codifferential_mextDeriv_websterAlpha_ne_zero`,
  `ContactGeometry.codifferential_websterAlpha_eq_zero`,
  `ContactGeometry.hodgeLaplacian_websterAlpha`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Module Set VectorField
open scoped ContDiff Manifold TauCeti.WithMetric Topology

/-! ### Geodesic Reeb Vector Field via Koszul Formula and Integral-Curve Bridge -/

namespace TauCeti.SmoothForm

section KoszulReeb

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- **Metric-dual Reeb geodesic theorem (Koszul vanishing).** On any Hausdorff finite-dimensional
smooth manifold carrying a `C¹` Riemannian bundle metric and a smooth contact form `α`, if
`∀ x v, ⟪R_α(x), v⟫ = α_x(v)`, then `∇_{R_α} R_α = 0` everywhere. -/
theorem IsContactForm.leviCivitaConnection_reebVectorField_self_eq_zero_of_inner_eq
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    (hdual : ∀ x (v : TangentSpace I x), inner ℝ (α.reebVectorField x) v = α.1 x ![v]) (x : M) :
    leviCivitaConnection I M α.reebVectorField x (α.reebVectorField x) = 0 := by
  set R := α.reebVectorField
  have hRd : MDiffAt (T% R) x :=
    hα.contMDiff_reebVectorField.contMDiffAt.mdifferentiableAt (by simp)
  refine ext_inner_right ℝ fun z ↦ ?_
  rw [inner_zero_left]
  obtain ⟨Z, hZ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ z
  have hZd : MDiffAt (T% Z) x := hZ.contMDiffAt.mdifferentiableAt (by simp)
  have hkoszul := two_inner_leviCivitaConnection_eq_koszul hRd hRd hZd
  have hRZ : (fun y ↦ inner ℝ (R y) (Z y)) = fun y ↦ α.1 y ![Z y] := funext fun y ↦ hdual y (Z y)
  have hZR : (fun y ↦ inner ℝ (Z y) (R y)) = fun y ↦ α.1 y ![Z y] :=
    funext fun y ↦ by rw [real_inner_comm, hdual]
  have hRR : (fun y ↦ inner ℝ (R y) (R y)) = fun _ ↦ (1 : ℝ) :=
    funext fun y ↦ by rw [hdual, hα.apply_reebVectorField]
  have hαR : (fun y ↦ α.1 y ![R y]) = fun _ ↦ (1 : ℝ) := funext hα.apply_reebVectorField
  have hbrRR : mlieBracket I R R x = 0 := by
    have hs := mlieBracket_swap_apply (I := I) (V := R) (W := R) (x := x)
    linear_combination (norm := module) (2⁻¹ : ℝ) • hs
  have hbrRZ : inner ℝ (mlieBracket I R Z x) (R x) = α.1 x ![mlieBracket I R Z x] := by
    rw [real_inner_comm, hdual]
  have hdα := SmoothForm.mextDeriv_apply_one (φ := α) hRd hZd
  rw [hα.mextDeriv_reebVectorField_left x (Z x), hαR, mvfderiv_const, zero_apply, sub_zero] at hdα
  rw [Manifold.koszul_apply, hRZ, hZR, hRR, mvfderiv_const, zero_apply, hbrRR, inner_zero_left,
    hbrRZ] at hkoszul
  linarith

end KoszulReeb

end TauCeti.SmoothForm

namespace ContactGeometry

open TauCeti TauCeti.Manifold TauCeti.SmoothForm

section IntegralCurveGeodesic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- **Integral-curve geodesic bridge (within a parameter set).** If `X` is a smooth vector field on
a boundaryless Riemannian manifold with `∇_{X(x)} X = 0` everywhere, every integral curve `γ` of
`X` on a `UniqueDiffOn` set `s ⊆ ℝ` is a geodesic on `s`. -/
theorem isGeodesicCurveOn_of_leviCivitaConnection_self_eq_zero
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X))
    (hXX : ∀ x : M, leviCivitaConnection I M X x (X x) = 0)
    {γ : ℝ → M} {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (hγ : IsMIntegralCurveOn γ X s) :
    IsGeodesicCurveOn I γ s where
  uniqueDiffOn := hs
  contMDiffOn := contMDiffOn_two_of_isMIntegralCurveOn hs hγ
    fun _ _ ↦ (hX.of_le (by simp)).contMDiffAt
  accelerationWithin_eq_zero r hr := by
    have hvel : ∀ t ∈ s, curveVelocityWithin I γ s t = X (γ t) := fun t ht ↦
      curveVelocityWithin_eq_of_hasMFDerivWithinAt (hγ t ht) (hs t ht)
    have hcongr : ∀ᶠ t in 𝓝[s] r, curveVelocityWithin I γ s t = X (γ t) := by
      filter_upwards [self_mem_nhdsWithin] with t ht using hvel t ht
    rw [accelerationWithin_def,
      alongCurveWithin_congr (leviCivitaConnection I M) γ _ hcongr (hvel r hr),
      alongCurveWithin_pullback (leviCivitaConnection I M) γ X (hs r hr) (hγ r hr)
        (hX.contMDiffAt.mdifferentiableAt (by simp)),
      hXX (γ r)]

/-- **Integral-curve geodesic bridge (all-time).** If `X` is a smooth vector field on a
boundaryless Riemannian manifold with `∇_{X(x)} X = 0` everywhere, every all-time integral curve
`γ : ℝ → M` of `X` is an all-time geodesic. -/
theorem isGeodesicCurve_of_leviCivitaConnection_self_eq_zero
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X))
    (hXX : ∀ x : M, leviCivitaConnection I M X x (X x) = 0)
    {γ : ℝ → M} (hγ : IsMIntegralCurve γ X) :
    IsGeodesicCurve I γ :=
  isGeodesicCurveOn_univ.mp <|
    isGeodesicCurveOn_of_leviCivitaConnection_self_eq_zero hX hXX uniqueDiffOn_univ
      (hγ.isMIntegralCurveOn univ)

end IntegralCurveGeodesic

end ContactGeometry

namespace TauCeti.Manifold

open ContactGeometry

section ContactMetricGeodesic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- On any Hausdorff finite-dimensional contact metric manifold `(M, φ, ξ, η, g)`, the Reeb vector
field `ξ` satisfies `∇_ξ ξ = 0` everywhere. -/
theorem AlmostContactMetricStructure.IsContactMetric.leviCivitaConnection_ξ_self_eq_zero
    {S : AlmostContactMetricStructure I M} (hc : S.IsContactMetric) (x : M) :
    leviCivitaConnection I M S.ξ x (S.ξ x) = 0 := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_zero_left]
  obtain ⟨X, hX, hXx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (S.ξ x)
  obtain ⟨Y, hY, hYx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hcm := hc hX hY x
  rw [S.extDerivEta_eq_covDerivEta hX hY x, S.covDerivEta_eq_inner_covDeriv_ξ X hY x,
    S.covDerivEta_eq_inner_covDeriv_ξ Y hX x, AlmostContactMetricStructure.fundamentalForm_def,
    hXx, hYx, S.inner_ξ_right, S.η_covDeriv_ξ, S.inner_ξ_left, S.η_φ] at hcm
  linarith

/-- On a boundaryless Hausdorff finite-dimensional contact metric manifold, every integral curve of
`ξ` on a `UniqueDiffOn` set `s ⊆ ℝ` is a geodesic on `s`. -/
theorem AlmostContactMetricStructure.IsContactMetric.isGeodesicCurveOn_of_isMIntegralCurveOn_ξ
    [BoundarylessManifold I M] {S : AlmostContactMetricStructure I M} (hc : S.IsContactMetric)
    {γ : ℝ → M} {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (hγ : IsMIntegralCurveOn γ S.ξ s) :
    IsGeodesicCurveOn I γ s :=
  isGeodesicCurveOn_of_leviCivitaConnection_self_eq_zero S.contMDiff_ξ
    hc.leviCivitaConnection_ξ_self_eq_zero hs hγ

/-- On a boundaryless Hausdorff finite-dimensional contact metric manifold, every all-time integral
curve of `ξ` is an all-time geodesic. -/
theorem AlmostContactMetricStructure.IsContactMetric.isGeodesicCurve_of_isMIntegralCurve_ξ
    [BoundarylessManifold I M] {S : AlmostContactMetricStructure I M} (hc : S.IsContactMetric)
    {γ : ℝ → M} (hγ : IsMIntegralCurve γ S.ξ) :
    IsGeodesicCurve I γ :=
  isGeodesicCurve_of_leviCivitaConnection_self_eq_zero S.contMDiff_ξ
    hc.leviCivitaConnection_ξ_self_eq_zero hγ

end ContactMetricGeodesic

end TauCeti.Manifold

namespace ContactGeometry

open TauCeti TauCeti.Manifold TauCeti.SmoothForm

section WebsterGeodesic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {α : SmoothForm I M ℝ 1}
  {φ : ContMDiffSection I (E →L[ℝ] E) ∞
    (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)}

/-- On `WebsterManifold hα hφ`, the Reeb vector field `websterReeb hα hφ` satisfies
`∇_{R_α} R_α = 0` everywhere under the Levi-Civita connection of the Webster metric. -/
theorem leviCivitaConnection_websterReeb_self_eq_zero
    (hα : α.IsContactForm) (hφ : IsCompatibleContactEndo α φ) (x : WebsterManifold hα hφ) :
    leviCivitaConnection I (WebsterManifold hα hφ) (websterReeb hα hφ) x
      (websterReeb hα hφ x) = 0 := by
  rw [websterReeb_def]
  exact (isContactForm_websterAlpha hα hφ)
    |>.leviCivitaConnection_reebVectorField_self_eq_zero_of_inner_eq
      (fun y v ↦ by rw [reebVectorField_websterAlpha, inner_websterReeb_left]) x

/-- On a boundaryless Hausdorff contact manifold equipped with a Webster metric, every integral
curve of `websterReeb hα hφ` on a `UniqueDiffOn` set `s ⊆ ℝ` is a geodesic on `s`. -/
theorem isGeodesicCurveOn_of_isMIntegralCurveOn_websterReeb [BoundarylessManifold I M]
    (hα : α.IsContactForm) (hφ : IsCompatibleContactEndo α φ)
    {γ : ℝ → WebsterManifold hα hφ} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hγ : IsMIntegralCurveOn γ (websterReeb hα hφ) s) :
    Manifold.IsGeodesicCurveOn I γ s :=
  isGeodesicCurveOn_of_leviCivitaConnection_self_eq_zero (contMDiff_websterReeb hα hφ)
    (leviCivitaConnection_websterReeb_self_eq_zero hα hφ) hs hγ

/-- On a boundaryless Hausdorff contact manifold equipped with a Webster metric, every all-time
integral curve of `websterReeb hα hφ` is an all-time geodesic. -/
theorem isGeodesicCurve_of_isMIntegralCurve_websterReeb [BoundarylessManifold I M]
    (hα : α.IsContactForm) (hφ : IsCompatibleContactEndo α φ)
    {γ : ℝ → WebsterManifold hα hφ} (hγ : IsMIntegralCurve γ (websterReeb hα hφ)) :
    Manifold.IsGeodesicCurve I γ :=
  isGeodesicCurve_of_leviCivitaConnection_self_eq_zero (contMDiff_websterReeb hα hφ)
    (leviCivitaConnection_websterReeb_self_eq_zero hα hφ) hγ

end WebsterGeodesic

/-! ### 3D Hodge Star, Codifferential, and Eigenform Structure in the Webster Metric -/

section HodgeDimThree

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {α : SmoothForm I M ℝ 1}
  {φ : ContMDiffSection I (E →L[ℝ] E) ∞
    (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)}

/-- Canonical orientation on a `3`-dimensional `WebsterManifold hα hφ` determined by positivity of
`α ∧ dα`. -/
def websterVolumeOrientation (hα : α.IsContactForm) (hφ : IsCompatibleContactEndo α φ)
    (hdim : Module.finrank ℝ E = 3) :
    Manifold.Orientation I (WebsterManifold hα hφ) (Fin 3) :=
  (isContactForm_websterAlpha hα hφ).volumeOrientation (n := 1) (by omega)

/-- Definitional unfolding of `websterVolumeOrientation`. -/
theorem websterVolumeOrientation_def (hα : α.IsContactForm) (hφ : IsCompatibleContactEndo α φ)
    (hdim : Module.finrank ℝ E = 3) :
    websterVolumeOrientation hα hφ hdim =
      (isContactForm_websterAlpha hα hφ).volumeOrientation (n := 1) (by omega) := by
  rw [websterVolumeOrientation]

/-- At every point `x` of a `3`-dimensional `WebsterManifold hα hφ`, there exists a positively
oriented `g`-orthonormal basis `(b 0, b 1, b 2)` with `b 0 = R_α(x)`, `b 1 ∈ ker α_x`,
`b 2 ∈ ker α_x`, and `dα_x(b 1, b 2) = 1`. -/
theorem exists_websterOrthonormalBasis (hα : α.IsContactForm) (hφ : IsCompatibleContactEndo α φ)
    (hdim : Module.finrank ℝ E = 3) (x : WebsterManifold hα hφ) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ (TangentSpace I x),
      b.toBasis.orientation =
          (websterVolumeOrientation hα hφ hdim).orientationAt x ∧
        b 0 = websterReeb hα hφ x ∧
        (websterAlpha hα hφ).1 x ![b 1] = 0 ∧
        (websterAlpha hα hφ).1 x ![b 2] = 0 ∧
        mextDeriv (websterAlpha hα hφ).1 x ![b 1, b 2] = 1 := by
  set αW := websterAlpha hα hφ
  have hαW : αW.IsContactForm := isContactForm_websterAlpha hα hφ
  have hker_dim : finrank ℝ (αW.kerDistribution x) = 2 := by
    have h := hαW.finrank_kerDistribution_add_one x
    omega
  have : Nontrivial (αW.kerDistribution x) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨⟨u, hu⟩, hu0⟩ := exists_ne (0 : αW.kerDistribution x)
  let e₁ : TangentSpace I x := ‖u‖⁻¹ • u
  have he₁_norm : ‖e₁‖ = 1 := norm_smul_inv_norm fun h ↦ hu0 (Subtype.ext h)
  have he₁_ker : e₁ ∈ αW.kerDistribution x := Submodule.smul_mem _ _ hu
  have he₁_α : αW.1 x ![e₁] = 0 := mem_kerDistribution.mp he₁_ker
  let e₂ : TangentSpace I x := websterEndo hα hφ x e₁
  have he₂_α : αW.1 x ![e₂] = 0 := by
    rw [websterAlpha_apply, mfderiv_ofWithMetric_websterEndo, hφ.apply_φ hα]
  have he₂_ker : e₂ ∈ αW.kerDistribution x := mem_kerDistribution.mpr he₂_α
  have he₂_norm : ‖e₂‖ = 1 := by
    have h : ‖e₂‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, WithMetric.inner_def,
        mfderiv_ofWithMetric_websterEndo, websterMetric_φ_φ, ← WithMetric.inner_def,
        ← websterAlpha_apply, he₁_α, mul_zero, sub_zero, real_inner_self_eq_norm_sq,
        he₁_norm, one_pow]
    nlinarith [norm_nonneg e₂]
  have he₁₂_orth : inner ℝ e₁ e₂ = 0 := by
    rw [WithMetric.inner_def, mfderiv_ofWithMetric_websterEndo, websterMetric_φ_right,
      ← mextDeriv_websterAlpha_apply, (mextDeriv αW.1 x).map_eq_zero_of_eq ![e₁, e₁]
        (by simp) (by decide : (0 : Fin 2) ≠ 1), neg_zero]
  have he₂₁_orth : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm, he₁₂_orth]
  have hdα₁₂ : mextDeriv αW.1 x ![e₁, e₂] = 1 := by
    have h := real_inner_self_eq_norm_sq e₁
    rw [he₁_norm, one_pow, WithMetric.inner_def, websterMetric_inner,
      ← mfderiv_ofWithMetric_websterEndo, ← mextDeriv_websterAlpha_apply,
      ← websterAlpha_apply, he₁_α, mul_zero, add_zero] at h
    exact h
  let R := websterReeb hα hφ x
  have hR₁_orth : inner ℝ R e₁ = 0 := inner_websterReeb_of_mem_kerDistribution hα hφ he₁_ker
  have hR₂_orth : inner ℝ R e₂ = 0 := inner_websterReeb_of_mem_kerDistribution hα hφ he₂_ker
  have h₁R_orth : inner ℝ e₁ R = 0 := by rw [real_inner_comm, hR₁_orth]
  have h₂R_orth : inner ℝ e₂ R = 0 := by rw [real_inner_comm, hR₂_orth]
  let v : Fin 3 → TangentSpace I x := ![R, e₁, e₂]
  have horth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [v, R, norm_websterReeb hα hφ x, he₁_norm, he₂_norm,
        hR₁_orth, hR₂_orth, h₁R_orth, h₂R_orth, he₁₂_orth, he₂₁_orth]
  have hfin : finrank ℝ (TangentSpace I x) = 3 := hdim
  let bas : Module.Basis (Fin 3) ℝ (TangentSpace I x) :=
    basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent (by simp [hfin])
  have hbas : (bas : Fin 3 → TangentSpace I x) = v := by ext i; simp [bas]
  let b : OrthonormalBasis (Fin 3) ℝ (TangentSpace I x) :=
    bas.toOrthonormalBasis (hbas.symm ▸ horth)
  have hb_coe : (b : Fin 3 → TangentSpace I x) = v := by ext i; simp [b, hbas]
  have hb_orient : b.toBasis.orientation =
      (websterVolumeOrientation hα hφ hdim).orientationAt x := by
    rw [websterVolumeOrientation_def,
      hαW.orientation_eq_orientationAt_volumeOrientation_iff (n := 1) (by omega),
      ← SmoothForm.contactTopForm_def, OrthonormalBasis.coe_toBasis, hb_coe]
    have hv_eq : v = Matrix.vecCons (αW.reebVectorField x) ![e₁, e₂] ∘
        Fin.cast (Nat.add_comm 1 (2 * 1)) := by
      ext i; fin_cases i <;> simp [v, R, αW]
    rw [hv_eq, hαW.contactTopForm_apply_reebVectorField_vecCons 1 x ![e₁, e₂],
      SmoothForm.wedgePow_succ, SmoothForm.coe_wedge, RoughForm.wedge_def,
      RoughForm.wedgeWith_apply', SmoothForm.wedgePow_apply,
      ContinuousAlternatingMap.pairedWedge_apply_zero_left, ContinuousLinearMap.mul_apply',
      ContinuousAlternatingMap.wedgePow_zero_apply, one_mul, mextDerivₗ_apply]
    have hcast_eq : (![e₁, e₂] ∘ Fin.cast (show 2 * 0 + 2 = 2 * 1 by rfl)) = ![e₁, e₂] := by
      ext i; fin_cases i <;> rfl
    rw [hcast_eq, hdα₁₂]
    exact zero_lt_one
  refine ⟨b, hb_orient, ?_, ?_, ?_, ?_⟩
  · simp [hb_coe, v, R]
  · simpa [hb_coe, v] using he₁_α
  · simpa [hb_coe, v] using he₂_α
  · simpa [hb_coe, v] using hdα₁₂

/-- **Three-dimensional Hodge star of `dα` in the Webster metric**: `⋆(dα) = α`. -/
@[simp, grind =]
theorem hodgeStar_mextDeriv_websterAlpha (hα : α.IsContactForm) (hφ : IsCompatibleContactEndo α φ)
    (hdim : Module.finrank ℝ E = 3) :
    hodgeStar (websterVolumeOrientation hα hφ hdim) (by norm_num : 2 + 1 = 3)
        (mextDerivₗ I 1 (websterAlpha hα hφ)) =
      websterAlpha hα hφ := by
  set o := websterVolumeOrientation hα hφ hdim
  set αW := websterAlpha hα hφ
  have hαW : αW.IsContactForm := isContactForm_websterAlpha hα hφ
  apply Subtype.ext
  funext x
  obtain ⟨b, hb_orient, hb₀, -, -, hdα₁₂⟩ := exists_websterOrthonormalBasis hα hφ hdim x
  let := o.fact_finrank_tangentSpace x
  have hexp : ∀ w : TangentSpace I x,
      w = inner ℝ (b 0) w • b 0 + inner ℝ (b 1) w • b 1 + inner ℝ (b 2) w • b 2 := fun w ↦ by
    have hrepr := (b.sum_repr' w).symm
    rw [Fin.sum_univ_three] at hrepr
    simpa [add_assoc] using hrepr
  have hdα_eq : mextDeriv αW.1 x =
      alternatingFormEquiv (TangentSpace I x) 2 (exteriorPower.ιMulti ℝ 2 ![b 1, b 2]) := by
    ext u
    rw [alternatingFormEquiv_ιMulti_apply, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    let B := (mextDerivₗ I 1 αW).bilinFormAt x
    have hB_eq : ∀ p q : TangentSpace I x, mextDeriv αW.1 x ![p, q] = B p q :=
      mextDeriv_eq_bilinFormAt αW x
    have hu_eq : u = ![u 0, u 1] := by ext i; fin_cases i <;> rfl
    have hB0_l : ∀ w, B (b 0) w = 0 := fun w ↦ by
      rw [← hB_eq, hb₀, ← reebVectorField_websterAlpha]
      exact hαW.mextDeriv_reebVectorField_left x w
    have hB0_r : ∀ w, B w (b 0) = 0 := fun w ↦ by
      rw [← hB_eq, hb₀, ← reebVectorField_websterAlpha]
      exact hαW.mextDeriv_reebVectorField_right x w
    have hB11 : B (b 1) (b 1) = 0 := isAlt_bilinFormAt _ x (b 1)
    have hB22 : B (b 2) (b 2) = 0 := isAlt_bilinFormAt _ x (b 2)
    have hB12 : B (b 1) (b 2) = 1 := (hB_eq (b 1) (b 2)).symm.trans hdα₁₂
    have hB21 : B (b 2) (b 1) = -1 := by
      rw [← (isAlt_bilinFormAt _ x).neg_eq (b 1) (b 2), hB12]
    conv_lhs => rw [hu_eq, hB_eq, hexp (u 0), hexp (u 1)]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hB0_l, hB0_r, hB11, hB22, hB12, hB21]
    ring
  ext w
  rw [coe_hodgeStar, RoughForm.hodgeStar_apply, mextDerivₗ_apply, hdα_eq,
    Orientation.formHodgeStar_alternatingFormEquiv_ιMulti_apply]
  have hw_eq : Fin.append ![b 1, b 2] w ∘
      Fin.cast (((by norm_num : 2 + 1 = 3).trans (o.fact_finrank_tangentSpace x).out.symm).trans
        (o.fact_finrank_tangentSpace x).out).symm = ![b 1, b 2, w 0] := by
    ext i; fin_cases i <;> rfl
  rw [hw_eq]
  let vol := (o.orientationAt x).volumeForm
  have hvol_b : vol b = 1 := by
    have h := riemannianVolumeForm_apply_orthonormal o x b hb_orient
    rwa [riemannianVolumeForm_apply] at h
  have hvol_120 : vol ![b 1, b 2, b 0] = 1 := by
    have hs1 := vol.map_swap ![b 1, b 2, b 0] (by decide : (0 : Fin 3) ≠ 2)
    have hp1 : ![b 1, b 2, b 0] ∘ Equiv.swap (0 : Fin 3) 2 = ![b 0, b 2, b 1] := by
      ext i; fin_cases i <;> rfl
    rw [hp1] at hs1
    have hs2 := vol.map_swap ![b 0, b 2, b 1] (by decide : (1 : Fin 3) ≠ 2)
    have hp2 : ![b 0, b 2, b 1] ∘ Equiv.swap (1 : Fin 3) 2 = b := by
      ext i; fin_cases i <;> rfl
    rw [hp2, hvol_b] at hs2
    linarith
  have hvol_121 : vol ![b 1, b 2, b 1] = 0 :=
    vol.map_eq_zero_of_eq ![b 1, b 2, b 1] (by simp) (by decide : (0 : Fin 3) ≠ 2)
  have hvol_122 : vol ![b 1, b 2, b 2] = 0 :=
    vol.map_eq_zero_of_eq ![b 1, b 2, b 2] (by simp) (by decide : (1 : Fin 3) ≠ 2)
  have hlin : vol ![b 1, b 2, w 0] = inner ℝ (b 0) (w 0) := by
    let f0 : Fin 3 → TangentSpace I x := ![b 1, b 2, 0]
    have hupd : ∀ z : TangentSpace I x, ![b 1, b 2, z] = Function.update f0 2 z := fun z ↦ by
      ext i; fin_cases i <;> rfl
    conv_lhs =>
      rw [hupd (w 0), hexp (w 0), vol.map_update_add, vol.map_update_add,
        vol.map_update_smul, vol.map_update_smul, vol.map_update_smul,
        ← hupd (b 0), ← hupd (b 1), ← hupd (b 2), hvol_120, hvol_121, hvol_122]
    simp
  change vol ![b 1, b 2, w 0] = αW.1 x w
  have hw1 : w = ![w 0] := by ext i; fin_cases i; rfl
  rw [hlin, hb₀, inner_websterReeb_left, ← hw1]

/-- **Three-dimensional Hodge star of `α` in the Webster metric**: `⋆α = dα`. -/
@[simp, grind =]
theorem hodgeStar_websterAlpha (hα : α.IsContactForm) (hφ : IsCompatibleContactEndo α φ)
    (hdim : Module.finrank ℝ E = 3) :
    hodgeStar (websterVolumeOrientation hα hφ hdim) (by norm_num : 1 + 2 = 3)
        (websterAlpha hα hφ) =
      mextDerivₗ I 1 (websterAlpha hα hφ) := by
  conv_lhs => rw [← hodgeStar_mextDeriv_websterAlpha hα hφ hdim]
  rw [hodgeStar_hodgeStar]
  norm_num

/-- **Exterior derivative of `⋆(dα)` in dimension `3`**: `d(⋆dα) = dα`. -/
@[grind =]
theorem mextDeriv_hodgeStar_mextDeriv_websterAlpha
    (hα : α.IsContactForm) (hφ : IsCompatibleContactEndo α φ)
    (hdim : Module.finrank ℝ E = 3) :
    mextDerivₗ I 1
        (hodgeStar (websterVolumeOrientation hα hφ hdim) (by norm_num : 2 + 1 = 3)
          (mextDerivₗ I 1 (websterAlpha hα hφ))) =
      mextDerivₗ I 1 (websterAlpha hα hφ) := by
  rw [hodgeStar_mextDeriv_websterAlpha]

/-- On a nonempty `3`-dimensional contact manifold, `d(⋆dα) ≠ 0` in the Webster metric. -/
theorem mextDeriv_hodgeStar_mextDeriv_websterAlpha_ne_zero [Nonempty M]
    (hα : α.IsContactForm) (hφ : IsCompatibleContactEndo α φ)
    (hdim : Module.finrank ℝ E = 3) :
    mextDerivₗ I 1
        (hodgeStar (websterVolumeOrientation hα hφ hdim) (by norm_num : 2 + 1 = 3)
          (mextDerivₗ I 1 (websterAlpha hα hφ))) ≠ 0 := by
  rw [mextDeriv_hodgeStar_mextDeriv_websterAlpha]
  obtain ⟨m⟩ := ‹Nonempty M›
  let x : WebsterManifold hα hφ := WithMetric.toWithMetric (websterMetric hα hφ) m
  obtain ⟨b, -, -, -, -, hdα₁₂⟩ := exists_websterOrthonormalBasis hα hφ hdim x
  intro hzero
  have hval : (mextDerivₗ I 1 (websterAlpha hα hφ)).1 x ![b 1, b 2] = 0 := by rw [hzero]; rfl
  rw [mextDerivₗ_apply, hdα₁₂] at hval
  exact one_ne_zero hval

/-- **Three-dimensional codifferential of `dα` in the Webster metric**: `d*(dα) = α`. -/
@[simp, grind =]
theorem codifferential_mextDeriv_websterAlpha
    (hα : α.IsContactForm) (hφ : IsCompatibleContactEndo α φ)
    (hdim : Module.finrank ℝ E = 3) :
    codifferential (websterVolumeOrientation hα hφ hdim) (by norm_num : 1 + 1 + 1 = 3)
        (mextDerivₗ I 1 (websterAlpha hα hφ)) =
      websterAlpha hα hφ := by
  rw [codifferential_apply _ (by norm_num : 1 + 1 + 1 = 3) (by norm_num : 1 + 1 + 1 = 3),
    hodgeStar_mextDeriv_websterAlpha, hodgeStar_mextDeriv_websterAlpha]
  norm_num

/-- On a nonempty `3`-dimensional contact manifold, `d*(dα) ≠ 0` in the Webster metric. -/
theorem codifferential_mextDeriv_websterAlpha_ne_zero [Nonempty M]
    (hα : α.IsContactForm) (hφ : IsCompatibleContactEndo α φ)
    (hdim : Module.finrank ℝ E = 3) :
    codifferential (websterVolumeOrientation hα hφ hdim) (by norm_num : 1 + 1 + 1 = 3)
        (mextDerivₗ I 1 (websterAlpha hα hφ)) ≠ 0 := by
  rw [codifferential_mextDeriv_websterAlpha]
  obtain ⟨m⟩ := ‹Nonempty M›
  let x : WebsterManifold hα hφ := WithMetric.toWithMetric (websterMetric hα hφ) m
  intro hzero
  apply (isContactForm_websterAlpha hα hφ).apply_ne_zero x
  rw [hzero]; rfl

/-- **Coclosedness of `α` in dimension `3`**: `d*α = 0` in the Webster metric. -/
@[simp, grind =]
theorem codifferential_websterAlpha_eq_zero
    (hα : α.IsContactForm) (hφ : IsCompatibleContactEndo α φ)
    (hdim : Module.finrank ℝ E = 3) :
    codifferential (websterVolumeOrientation hα hφ hdim) (by norm_num : 0 + 1 + 2 = 3)
        (websterAlpha hα hφ) = 0 := by
  rw [codifferential_apply _ (by norm_num : 0 + 1 + 2 = 3) (by norm_num : 2 + 1 + 0 = 3),
    hodgeStar_websterAlpha, ← LinearMap.comp_apply (mextDerivₗ I 2) (mextDerivₗ I 1),
    mextDerivₗ_comp_mextDerivₗ]
  simp

/-- **Eigenform property of `α` in dimension `3`**: `Δα = α` in the Webster metric. -/
@[simp, grind =]
theorem hodgeLaplacian_websterAlpha
    (hα : α.IsContactForm) (hφ : IsCompatibleContactEndo α φ)
    (hdim : Module.finrank ℝ E = 3) :
    hodgeLaplacian (websterVolumeOrientation hα hφ hdim) (by norm_num : 1 + 2 = 3)
        (websterAlpha hα hφ) =
      websterAlpha hα hφ := by
  rw [hodgeLaplacian_add_one_add_one _ (by norm_num : 0 + 1 + (1 + 1) = 3)
      (by norm_num : 0 + 1 + 1 + 1 = 3),
    codifferential_mextDeriv_websterAlpha, codifferential_websterAlpha_eq_zero, map_zero, add_zero]

end HodgeDimThree

end ContactGeometry
