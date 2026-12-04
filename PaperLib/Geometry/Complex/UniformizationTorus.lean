/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.IsothermalSurface
public import PaperLib.Geometry.EuclideanConeSurface.EllipticResidue
public import PaperLib.Topology.Surface.SphereRecognition

import PaperLib.Topology.Surface.EulerGenus
import PaperLib.Topology.SurfaceMappingClass.CellularComplex
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Surface
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Geometry.Manifold.Orientation.Prod
import TauCeti.Geometry.Manifold.Orientation.Sphere
import TauCeti.Geometry.Manifold.Riemannian.Induced
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Genus-One Conformal Uniformization of Oriented Riemannian Surfaces

Combining the isothermal complex-analytic Riemann surface atlas
(`TauCeti.IsothermalRiemannSurface` in `PaperLib.Geometry.Complex.IsothermalSurface`) with
homological genus-one recognition of the two-torus
(`TopologicalSpace.homeomorph_torus_of_oriented_surfaceGenus_eq_one`) and uniformization of compact
Riemann surfaces with abelian fundamental group
(`Complex.exists_biholomorph_markedComplexTorus_of_homeomorph_torus`), every compact connected
Hausdorff boundaryless oriented smooth Riemannian surface `(S, g, o)` of genus one (or homeomorphic
to `Circle × Circle`) admits a global smooth surjective orientation-preserving conformal covering
map `Φ : ℝ × ℝ → S` modulo a full-rank period lattice `ℤ ω₁ + ℤ ω₂ ⊂ ℝ × ℝ`.

## Main declarations

* `TopologicalSpace.homeomorph_torus_of_oriented_surfaceGenus_eq_one`,
  `TopologicalSpace.nonempty_homeomorph_torus_iff_surfaceGenus_eq_one`: homological genus-one
  recognition characterizing `Circle × Circle` among compact connected Hausdorff homologically
  oriented topological `2`-manifolds.
* `TauCeti.IsothermalRiemannSurface.exists_biholomorph_markedComplexTorus`: marked-torus
  biholomorphism `IsothermalRiemannSurface J hE ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Complex.MarkedComplexTorus τ` in
  the compact connected torus case.
* `TauCeti.realProdComplexCLE`, `TauCeti.realProdStandardOrientation`,
  `TauCeti.exists_conformal_universalCover_of_homeomorph_torus`,
  `TauCeti.exists_conformal_universalCover_of_homeomorph_torus_metric`,
  `TauCeti.homeomorph_torus_of_smooth_surfaceGenus_eq_one`,
  `TauCeti.exists_conformal_universalCover_of_surfaceGenus_eq_one`,
  `TauCeti.exists_conformal_universalCover_of_surfaceGenus_eq_one_metric`:
  global doubly periodic smooth orientation-preserving conformal universal covering `Φ : ℝ × ℝ → S`
  for compact connected oriented genus-one smooth Riemannian surfaces.
* `TauCeti.exists_conformal_universalCover_flatCircleProd`,
  `TauCeti.not_exists_surjective_isCoveringMap_prod_real_sphereTwo`:
  base-case (under standard Lean axioms) witness on `sphere (0 : ℂ) 1 × sphere (0 : ℂ) 1`
  (`surfaceGenus = 1`) and
  genus-zero sharpness counterexample on `sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`
  (`surfaceGenus = 0 ≠ 1`).

## References

* L. V. Ahlfors, *Lectures on Quasiconformal Mappings*, Van Nostrand, 1966, Chapter V.
* H. M. Farkas and I. Kra, *Riemann Surfaces*, 2nd ed., Springer GTM 71, 1992, Chapter IV.
-/

public section

noncomputable section

open Bundle Complex Filter Function Metric Module Set Topology
open scoped ContDiff InnerProductSpace Manifold Topology UpperHalfPlane

/-! ### 1. Homological Genus-One Recognition of the Two-Torus -/

namespace TopologicalSpace

/-- **Orientable genus-one recognition of `Circle × Circle`**: every compact connected Hausdorff
topological `2`-manifold `S` with a homological orientation and `TauCeti.surfaceGenus S = 1` is
homeomorphic to `Circle × Circle`. -/
theorem homeomorph_torus_of_oriented_surfaceGenus_eq_one
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : finrank ℝ E = 2) (hO : Nonempty (TauCeti.HomologicalOrientation S E 2))
    (hg : TauCeti.surfaceGenus S = 1) :
    Nonempty (S ≃ₜ Circle × Circle) := by
  rcases closed_orientable_surface_classification hE hO with hSph | hTor | ⟨g, hg2, ⟨eHyp⟩⟩
  · exfalso
    obtain ⟨eSph⟩ := hSph
    have hgen := eSph.surfaceGenus_eq
    rw [hg, TauCeti.surfaceGenus_sphere_of_two_le (n := 2) le_rfl] at hgen; omega
  · exact hTor
  · exfalso
    let _ : TauCeti.FiniteCWType S := eHyp.finiteCWType
    obtain ⟨o⟩ := hO
    have hχ₁ := eHyp.toHomotopyEquiv.eulerChar_eq
    rw [eulerChar_hyperbolicSurface g hg2] at hχ₁
    have hχ₂ := o.eulerChar_eq_two_sub_finrank_singularHomology_one hE
    rw [TauCeti.surfaceGenus_def] at hg; omega

/-- **Characterization of `Circle × Circle` among homologically oriented closed `2`-manifolds by
genus one**. -/
theorem nonempty_homeomorph_torus_iff_surfaceGenus_eq_one
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : finrank ℝ E = 2) (hO : Nonempty (TauCeti.HomologicalOrientation S E 2)) :
    Nonempty (S ≃ₜ Circle × Circle) ↔ TauCeti.surfaceGenus S = 1 :=
  ⟨fun ⟨e⟩ ↦ e.surfaceGenus_eq.trans TauCeti.surfaceGenus_circle_prod_circle,
    homeomorph_torus_of_oriented_surfaceGenus_eq_one hE hO⟩

end TopologicalSpace

/-! ### 2. Conformal Uniformization of Compact Oriented Genus-One Riemannian Surfaces -/

namespace TauCeti

namespace IsothermalRiemannSurface

/-- **Complex torus biholomorphism of a compact topological-torus isothermal Riemann surface**: if
`M` is compact, connected, Hausdorff, and homeomorphic to `Circle × Circle`, then
`IsothermalRiemannSurface J hE` is biholomorphic to `Complex.MarkedComplexTorus τ` for some
`τ : ℍ`. -/
theorem exists_biholomorph_markedComplexTorus
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
    [CompactSpace M] [ConnectedSpace M] [T2Space M]
    (J : SmoothAlmostComplexStructure I M) (hE : Module.finrank ℝ E = 2)
    (htor : Nonempty (M ≃ₜ Circle × Circle)) :
    ∃ τ : ℍ, Nonempty
      (IsothermalRiemannSurface J hE ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Complex.MarkedComplexTorus τ) := by
  obtain ⟨eM⟩ := htor
  let eS : IsothermalRiemannSurface J hE ≃ₜ Circle × Circle :=
    (toPointHomeomorph J hE).trans eM
  have : SecondCountableTopology (IsothermalRiemannSurface J hE) :=
    eS.isInducing.secondCountableTopology
  exact Complex.exists_biholomorph_markedComplexTorus_of_homeomorph_torus ⟨eS⟩

end IsothermalRiemannSurface

/-- Real continuous linear equivalence `(x₁, x₂) ↦ x₁ + I * x₂` from `ℝ × ℝ` to `ℂ`. -/
def realProdComplexCLE : (ℝ × ℝ) ≃L[ℝ] ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ (x.1 : ℂ) + (x.2 : ℂ) * Complex.I
      invFun := fun z ↦ (z.re, z.im)
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := Complex.re_add_im
      map_add' := fun _ _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ by simp [Complex.real_smul]; ring }

@[simp, grind =]
theorem realProdComplexCLE_apply (x : ℝ × ℝ) :
    realProdComplexCLE x = (x.1 : ℂ) + (x.2 : ℂ) * Complex.I := by rfl

theorem realProdComplexCLE_one_zero : realProdComplexCLE (1, 0) = 1 := by
  simp [realProdComplexCLE_apply]

theorem realProdComplexCLE_zero_one : realProdComplexCLE (0, 1) = Complex.I := by
  simp [realProdComplexCLE_apply]

private lemma realProd_linearIndependent_std :
    LinearIndependent ℝ ![(1, (0 : ℝ)), ((0 : ℝ), 1)] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  exact ⟨by simpa using congrArg Prod.fst hab, by simpa using congrArg Prod.snd hab⟩

/-- Standard ordered basis `![(1, 0), (0, 1)]` of `ℝ × ℝ`. -/
def realProdStandardBasis : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank realProd_linearIndependent_std (by simp)

@[simp, grind =]
theorem realProdStandardBasis_zero : realProdStandardBasis 0 = (1, 0) := by
  simp [realProdStandardBasis]

@[simp, grind =]
theorem realProdStandardBasis_one : realProdStandardBasis 1 = (0, 1) := by
  simp [realProdStandardBasis]

/-- Standard constant manifold orientation of `ℝ × ℝ` induced by `![(1, 0), (0, 1)]`. -/
def realProdStandardOrientation : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (Fin 2) :=
  Manifold.Orientation.model (I := 𝓘(ℝ, ℝ × ℝ)) realProdStandardBasis.orientation (by simp)

@[simp, grind =]
theorem orientationAt_realProdStandardOrientation (x : ℝ × ℝ) :
    realProdStandardOrientation.orientationAt x = realProdStandardBasis.orientation :=
  Manifold.Orientation.orientationAt_model realProdStandardBasis.orientation _ x

private lemma realProdComplex_linearIndependent_periods (τ : ℍ) :
    LinearIndependent ℝ ![(1, (0 : ℝ)), ((τ : ℂ).re, (τ : ℂ).im)] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have h2 : a * 0 + b * (τ : ℂ).im = 0 := by simpa using congrArg Prod.snd hab
  have hb : b = 0 := by
    have hτ : 0 < (τ : ℂ).im := τ.im_pos
    nlinarith
  have h1 : a * 1 + b * (τ : ℂ).re = 0 := by simpa using congrArg Prod.fst hab
  rw [hb, zero_mul, add_zero, mul_one] at h1
  exact ⟨h1, hb⟩

/-- **Conformal uniformization of compact oriented topological-torus Riemannian surfaces**
(universe-polymorphic): every compact connected Hausdorff boundaryless smooth two-dimensional
Riemannian manifold `(S, g, o)` homeomorphic to `Circle × Circle` admits a modulus `τ : ℍ`,
linearly independent period vectors `ω₁ = (1, 0)` and `ω₂ = (Re τ, Im τ)` in `ℝ × ℝ`, and a smooth
surjective covering map and local diffeomorphism `Φ : ℝ × ℝ → S` whose fibers are the cosets of
`ℤ ω₁ + ℤ ω₂` and whose differential is orientation-preserving and conformal everywhere. -/
theorem exists_conformal_universalCover_of_homeomorph_torus
    {E H S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S]
    [CompactSpace S] [ConnectedSpace S] [T2Space S]
    [RiemannianBundle (TangentSpace I : S → Type _)]
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : S → Type _)]
    (o : Manifold.Orientation I S (Fin 2))
    (htor : Nonempty (S ≃ₜ Circle × Circle)) :
    ∃ (τ : ℍ) (ω₁ ω₂ : ℝ × ℝ) (Φ : ℝ × ℝ → S),
      ω₁ = (1, 0) ∧ ω₂ = ((τ : ℂ).re, (τ : ℂ).im) ∧
      LinearIndependent ℝ ![ω₁, ω₂] ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ Φ ∧
      IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) I ∞ Φ ∧
      IsCoveringMap Φ ∧
      Function.Surjective Φ ∧
      (∀ x y : ℝ × ℝ, Φ x = Φ y ↔ ∃ m n : ℤ, x - y = (m : ℝ) • ω₁ + (n : ℝ) • ω₂) ∧
      (∀ x : ℝ × ℝ,
        Manifold.Orientation.IsOrientationPreservingAt realProdStandardOrientation o Φ x) ∧
      (∀ x : ℝ × ℝ,
        mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x (1, 0) ≠ 0 ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x (0, 1) =
          o.almostComplexStructure (Φ x) (mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x (1, 0)) ∧
        inner ℝ (mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x (1, 0)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x (1, 0)) =
          inner ℝ (mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x (0, 1)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x (0, 1)) ∧
        inner ℝ (mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x (1, 0)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x (0, 1)) = 0) := by
  have hE : Module.finrank ℝ E = 2 := by simpa using o.card_eq.symm
  let J : SmoothAlmostComplexStructure I S := o.almostComplexStructure
  obtain ⟨τ, ⟨Ψ⟩⟩ := IsothermalRiemannSurface.exists_biholomorph_markedComplexTorus J hE htor
  let ω₁ : ℝ × ℝ := (1, 0)
  let ω₂ : ℝ × ℝ := ((τ : ℂ).re, (τ : ℂ).im)
  let ι : IsothermalRiemannSurface J hE ≃ₘ^∞⟮𝓘(ℝ, ℂ), I⟯ S :=
    IsothermalRiemannSurface.toPointDiffeomorph J hE
  let Ψinv_real : Complex.MarkedComplexTorus τ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯
      IsothermalRiemannSurface J hE :=
    { toEquiv := Ψ.symm.toEquiv
      contMDiff_toFun := by simpa using (Ψ.symm.contMDiff.restrictScalars ℝ).of_le le_top
      contMDiff_invFun := by simpa using (Ψ.contMDiff.restrictScalars ℝ).of_le le_top }
  let πc : ℂ → Complex.MarkedComplexTorus τ := Complex.markedComplexTorusMk τ
  let κ : (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℂ)⟯ ℂ := realProdComplexCLE.toDiffeomorph
  let Φc : ℂ → S := (Ψinv_real.trans ι) ∘ πc
  let Φ : ℝ × ℝ → S := Φc ∘ realProdComplexCLE
  have hπ_loc_r : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ πc := by
    rw [show πc = Complex.markedComplexTorusMk τ from rfl,
      Complex.markedComplexTorusMk_def, (Complex.periodLattice τ).coe_orbitRelQuotientMkHom]
    exact isLocalDiffeomorph_addQuotientMk (G := Complex.periodLattice τ) (M := ℂ)
      (I := 𝓘(ℝ, ℂ)) (n := ∞)
  have hΦc_loc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ Φc := fun z ↦
    (hπ_loc_r z).comp I S ((Ψinv_real.trans ι).isLocalDiffeomorph (πc z))
  have hΦ_loc : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) I ∞ Φ := fun x ↦
    (κ.isLocalDiffeomorph x).comp I S (hΦc_loc (realProdComplexCLE x))
  have hΦ_smooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ Φ := hΦ_loc.contMDiff
  have hπ_surj : Function.Surjective πc :=
    (Complex.isOpenQuotientMap_markedComplexTorusMk τ).surjective
  have hΦ_surj : Function.Surjective Φ :=
    (Ψinv_real.trans ι).surjective.comp (hπ_surj.comp realProdComplexCLE.surjective)
  have hcov_π : IsCoveringMap πc := Complex.isCoveringMap_markedComplexTorusMk τ
  have hcov_Φ : IsCoveringMap Φ := by
    let eHomeo : Complex.MarkedComplexTorus τ ≃ₜ S := (Ψinv_real.trans ι).toHomeomorph
    exact (hcov_π.homeomorph_comp eHomeo).comp_homeomorph realProdComplexCLE.toHomeomorph
  have hfib : ∀ x y : ℝ × ℝ, Φ x = Φ y ↔ ∃ m n : ℤ, x - y = (m : ℝ) • ω₁ + (n : ℝ) • ω₂ := by
    intro x y
    have hinj_Ψι : Function.Injective ⇑(Ψinv_real.trans ι) := (Ψinv_real.trans ι).injective
    change (Ψinv_real.trans ι) (Complex.markedComplexTorusMk τ (realProdComplexCLE x)) =
      (Ψinv_real.trans ι) (Complex.markedComplexTorusMk τ (realProdComplexCLE y)) ↔ _
    rw [hinj_Ψι.eq_iff, Complex.markedComplexTorusMk_eq_iff,
      ← map_sub realProdComplexCLE, Complex.mem_periodLattice_iff]
    have hω₁ : realProdComplexCLE ω₁ = 1 := realProdComplexCLE_one_zero
    have hω₂ : realProdComplexCLE ω₂ = (τ : ℂ) := Complex.re_add_im τ
    refine ⟨fun ⟨m, n, hmn⟩ ↦ ⟨m, n, realProdComplexCLE.injective ?_⟩,
      fun ⟨m, n, hmn⟩ ↦ ⟨m, n, ?_⟩⟩
    · rw [← hmn, map_add, map_smul, map_smul, hω₁, hω₂]; simp [Complex.real_smul]
    · rw [hmn, map_add, map_smul, map_smul, hω₁, hω₂]; simp [Complex.real_smul]
  have hΨπ_holo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Ψ.symm ∘ πc) :=
    (Ψ.symm.contMDiff.comp (Complex.contMDiff_markedComplexTorusMk τ ω)).mdifferentiable (by simp)
  have hΦc_eq : Φc = ι ∘ (Ψ.symm ∘ πc) := rfl
  have hΦc_ph : IsPseudoholomorphic (riemannSurfaceJ ℂ) J Φc := by
    rw [hΦc_eq]
    exact (IsothermalRiemannSurface.isPseudoholomorphic_toPointDiffeomorph J hE).comp
      (isPseudoholomorphic_riemannSurfaceJ_iff.mpr hΨπ_holo)
  have hJ_comm : ∀ x : ℝ × ℝ,
      mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x (0, 1) =
        o.almostComplexStructure (Φ x) (mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x (1, 0)) := by
    intro x
    let z : ℂ := realProdComplexCLE x
    have hκ_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) realProdComplexCLE x :=
      realProdComplexCLE.contDiff.contMDiff.mdifferentiable one_ne_zero x
    have hκ_deriv : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) realProdComplexCLE x =
        realProdComplexCLE.toContinuousLinearMap :=
      realProdComplexCLE.hasFDerivAt.hasMFDerivAt.mfderiv
    have hΦc_mdiff : MDifferentiableAt 𝓘(ℝ, ℂ) I Φc z :=
      (hΦc_ph.isPseudoholomorphicAt z).mdifferentiableAt
    have hchain (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
        mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x v =
          mfderiv 𝓘(ℝ, ℂ) I Φc z
            (show TangentSpace 𝓘(ℝ, ℂ) z from realProdComplexCLE (v : ℝ × ℝ)) := by
      change mfderiv 𝓘(ℝ, ℝ × ℝ) I (Φc ∘ realProdComplexCLE) x v = _
      rw [mfderiv_comp x hΦc_mdiff hκ_mdiff, ContinuousLinearMap.comp_apply, hκ_deriv]
      rfl
    let v10 : TangentSpace 𝓘(ℝ, ℝ × ℝ) x := (1, 0)
    let v01 : TangentSpace 𝓘(ℝ, ℝ × ℝ) x := (0, 1)
    let one_z : TangentSpace 𝓘(ℝ, ℂ) z := (1 : ℂ)
    let i_z : TangentSpace 𝓘(ℝ, ℂ) z := Complex.I
    rw [show mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x (0, 1) = mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x v01 from rfl,
      show mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x (1, 0) = mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x v10 from rfl,
      hchain v01, hchain v10]
    have hv01 : (show TangentSpace 𝓘(ℝ, ℂ) z from realProdComplexCLE (v01 : ℝ × ℝ)) = i_z :=
      realProdComplexCLE_zero_one
    have hv10 : (show TangentSpace 𝓘(ℝ, ℂ) z from realProdComplexCLE (v10 : ℝ × ℝ)) = one_z :=
      realProdComplexCLE_one_zero
    have hI1 : i_z = riemannSurfaceJ ℂ z one_z := by
      symm
      exact (riemannSurfaceJ_apply z (1 : ℂ)).trans (mul_one Complex.I)
    rw [hv01, hv10, hI1]
    exact (hΦc_ph.isPseudoholomorphicAt z).mfderiv_apply_commute one_z
  have hv1_ne : ∀ x : ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x (1, 0) ≠ 0 := fun x h0 ↦ by
    have hinj := ((hΦ_loc x).mfderivToContinuousLinearEquiv (by simp)).injective
    exact one_ne_zero (congrArg Prod.fst (hinj (h0.trans (map_zero _).symm)))
  have hor : ∀ x : ℝ × ℝ,
      Manifold.Orientation.IsOrientationPreservingAt realProdStandardOrientation o Φ x := by
    intro x
    let df : TangentSpace 𝓘(ℝ, ℝ × ℝ) x ≃L[ℝ] TangentSpace I (Φ x) :=
      (hΦ_loc x).mfderivToContinuousLinearEquiv (by simp)
    refine (Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq
      realProdStandardOrientation o Φ x df rfl).mpr ?_
    let b1 : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) x) := realProdStandardBasis
    change _root_.Orientation.map (Fin 2) df.toLinearEquiv
      (realProdStandardOrientation.orientationAt x) = o.orientationAt (Φ x)
    have hb1_or : realProdStandardOrientation.orientationAt x = b1.orientation :=
      orientationAt_realProdStandardOrientation x
    rw [hb1_or, ← b1.orientation_map df.toLinearEquiv]
    have hTx : Module.finrank ℝ (TangentSpace I (Φ x)) = 2 :=
      (tangentSpaceCastModel I (Φ x)).toLinearEquiv.finrank_eq.trans hE
    let v10 : TangentSpace 𝓘(ℝ, ℝ × ℝ) x := (1, 0)
    have hv10_ne : mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x v10 ≠ 0 := hv1_ne x
    have hbeq : b1.map df.toLinearEquiv =
        (J.almostComplexStructureAt (Φ x)).basisOfNeZero hTx hv10_ne := by
      ext i
      fin_cases i
      · exact (congrArg df realProdStandardBasis_zero).trans
          (AlmostComplexStructure.basisOfNeZero_zero _ hTx hv10_ne).symm
      · exact (congrArg df realProdStandardBasis_one).trans ((hJ_comm x).trans
          ((SmoothAlmostComplexStructure.almostComplexStructureAt_apply _ _ _).symm.trans
            (AlmostComplexStructure.basisOfNeZero_one _ hTx hv10_ne).symm))
    rw [hbeq, (J.almostComplexStructureAt (Φ x)).basisOfNeZero_orientation hTx hv10_ne,
      ← SmoothAlmostComplexStructure.orientationAt_orientation J hE (Φ x),
      o.almostComplexStructure_orientation_eq]
  refine ⟨τ, ω₁, ω₂, Φ, rfl, rfl, realProdComplex_linearIndependent_periods τ,
    hΦ_smooth, hΦ_loc, hcov_Φ, hΦ_surj, hfib, hor, fun x ↦ ⟨hv1_ne x, hJ_comm x, ?_, ?_⟩⟩
  · rw [hJ_comm x, o.almostComplexStructure_inner]
  · rw [hJ_comm x, real_inner_comm, o.almostComplexStructure_inner_self]

/-- Explicit-metric interface for `exists_conformal_universalCover_of_homeomorph_torus` accepting a
`Bundle.ContMDiffRiemannianMetric` directly without pre-installed bundle typeclasses. -/
theorem exists_conformal_universalCover_of_homeomorph_torus_metric
    {E H S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S]
    [CompactSpace S] [ConnectedSpace S] [T2Space S]
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : S → Type _))
    (o : Manifold.Orientation I S (Fin 2))
    (htor : Nonempty (S ≃ₜ Circle × Circle)) :
    ∃ (τ : ℍ) (ω₁ ω₂ : ℝ × ℝ) (Φ : ℝ × ℝ → S),
      ω₁ = (1, 0) ∧ ω₂ = ((τ : ℂ).re, (τ : ℂ).im) ∧ LinearIndependent ℝ ![ω₁, ω₂] ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ Φ ∧ IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) I ∞ Φ ∧
      IsCoveringMap Φ ∧ Function.Surjective Φ ∧
      (∀ x y : ℝ × ℝ, Φ x = Φ y ↔ ∃ m n : ℤ, x - y = (m : ℝ) • ω₁ + (n : ℝ) • ω₂) ∧
      (∀ x : ℝ × ℝ,
        Manifold.Orientation.IsOrientationPreservingAt realProdStandardOrientation o Φ x) ∧
      (∀ x : ℝ × ℝ,
        mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x (1, 0) ≠ 0 ∧
        g.inner (Φ x) (mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x (1, 0)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x (1, 0)) =
          g.inner (Φ x) (mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x (0, 1)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x (0, 1)) ∧
        g.inner (Φ x) (mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x (1, 0)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x (0, 1)) =
          0) := by
  let _ : RiemannianBundle (TangentSpace I : S → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : S → Type _) :=
    Bundle.instIsContMDiffRiemannianBundle g
  obtain ⟨τ, ω₁, ω₂, Φ, h1, h2, hli, hsm, hloc, hcov, hsurj, hfib, hor, hconf⟩ :=
    exists_conformal_universalCover_of_homeomorph_torus o htor
  exact ⟨τ, ω₁, ω₂, Φ, h1, h2, hli, hsm, hloc, hcov, hsurj, hfib, hor,
    fun x ↦ ⟨(hconf x).1, (hconf x).2.2.1, (hconf x).2.2.2⟩⟩

/-- **Smooth genus-one torus recognition**: every compact connected Hausdorff boundaryless smooth
oriented Riemannian `2`-manifold `(S, g, o)` with `TauCeti.surfaceGenus S = 1` is homeomorphic to
`Circle × Circle`. -/
theorem homeomorph_torus_of_smooth_surfaceGenus_eq_one
    {E H S : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S]
    [CompactSpace S] [ConnectedSpace S] [T2Space S]
    [RiemannianBundle (TangentSpace I : S → Type _)]
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : S → Type _)]
    (o : Manifold.Orientation I S (Fin 2)) (hg : TauCeti.surfaceGenus S = 1) :
    Nonempty (S ≃ₜ Circle × Circle) := by
  have hE : Module.finrank ℝ E = 2 := by simpa using o.card_eq.symm
  let J : SmoothAlmostComplexStructure I S := o.almostComplexStructure
  let R := IsothermalRiemannSurface J hE
  let oR : Manifold.Orientation 𝓘(ℝ, ℂ) R (Fin 2) := (riemannSurfaceJ R).orientation (by simp)
  have hOR : Nonempty (HomologicalOrientation R ℂ 2) :=
    ⟨oR.toHomologicalOrientation (n := 1) (by simp)⟩
  have hgR : surfaceGenus R = 1 :=
    (IsothermalRiemannSurface.toPointHomeomorph J hE).surfaceGenus_eq.trans hg
  obtain ⟨eR⟩ := TopologicalSpace.homeomorph_torus_of_oriented_surfaceGenus_eq_one
    (S := R) (E := ℂ) (by simp) hOR hgR
  exact ⟨(IsothermalRiemannSurface.toPointHomeomorph J hE).symm.trans eR⟩

/-- **Conformal uniformization of compact oriented genus-one Riemannian surfaces**: every compact
connected Hausdorff boundaryless smooth two-dimensional Riemannian manifold `(S, g, o)` with
`TauCeti.surfaceGenus S = 1` admits a modulus `τ : ℍ`, linearly independent period vectors
`ω₁ = (1, 0)` and `ω₂ = (Re τ, Im τ)` in `ℝ × ℝ`, and a smooth surjective covering map and local
diffeomorphism `Φ : ℝ × ℝ → S` whose fibers are the cosets of `ℤ ω₁ + ℤ ω₂` and whose differential
is orientation-preserving and conformal everywhere. -/
theorem exists_conformal_universalCover_of_surfaceGenus_eq_one
    {E H S : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S]
    [CompactSpace S] [ConnectedSpace S] [T2Space S]
    [RiemannianBundle (TangentSpace I : S → Type _)]
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : S → Type _)]
    (o : Manifold.Orientation I S (Fin 2)) (hg : TauCeti.surfaceGenus S = 1) :
    ∃ (τ : ℍ) (ω₁ ω₂ : ℝ × ℝ) (Φ : ℝ × ℝ → S),
      ω₁ = (1, 0) ∧ ω₂ = ((τ : ℂ).re, (τ : ℂ).im) ∧ LinearIndependent ℝ ![ω₁, ω₂] ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ Φ ∧ IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) I ∞ Φ ∧
      IsCoveringMap Φ ∧ Function.Surjective Φ ∧
      (∀ x y : ℝ × ℝ, Φ x = Φ y ↔ ∃ m n : ℤ, x - y = (m : ℝ) • ω₁ + (n : ℝ) • ω₂) ∧
      (∀ x : ℝ × ℝ,
        Manifold.Orientation.IsOrientationPreservingAt realProdStandardOrientation o Φ x) ∧
      (∀ x : ℝ × ℝ,
        mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x (1, 0) ≠ 0 ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x (0, 1) =
          o.almostComplexStructure (Φ x) (mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x (1, 0)) ∧
        inner ℝ (mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x (1, 0)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x (1, 0)) =
          inner ℝ (mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x (0, 1)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x (0, 1)) ∧
        inner ℝ (mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x (1, 0)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x (0, 1)) = 0) :=
  exists_conformal_universalCover_of_homeomorph_torus o
    (homeomorph_torus_of_smooth_surfaceGenus_eq_one o hg)

/-- Explicit-metric interface for `exists_conformal_universalCover_of_surfaceGenus_eq_one`
accepting a `Bundle.ContMDiffRiemannianMetric` directly. -/
theorem exists_conformal_universalCover_of_surfaceGenus_eq_one_metric
    {E H S : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S]
    [CompactSpace S] [ConnectedSpace S] [T2Space S]
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : S → Type _))
    (o : Manifold.Orientation I S (Fin 2)) (hg : TauCeti.surfaceGenus S = 1) :
    ∃ (τ : ℍ) (ω₁ ω₂ : ℝ × ℝ) (Φ : ℝ × ℝ → S),
      ω₁ = (1, 0) ∧ ω₂ = ((τ : ℂ).re, (τ : ℂ).im) ∧ LinearIndependent ℝ ![ω₁, ω₂] ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ Φ ∧ IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) I ∞ Φ ∧
      IsCoveringMap Φ ∧ Function.Surjective Φ ∧
      (∀ x y : ℝ × ℝ, Φ x = Φ y ↔ ∃ m n : ℤ, x - y = (m : ℝ) • ω₁ + (n : ℝ) • ω₂) ∧
      (∀ x : ℝ × ℝ,
        Manifold.Orientation.IsOrientationPreservingAt realProdStandardOrientation o Φ x) ∧
      (∀ x : ℝ × ℝ,
        mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x (1, 0) ≠ 0 ∧
        g.inner (Φ x) (mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x (1, 0)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x (1, 0)) =
          g.inner (Φ x) (mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x (0, 1)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x (0, 1)) ∧
        g.inner (Φ x) (mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x (1, 0)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ x (0, 1)) =
          0) := by
  let _ : RiemannianBundle (TangentSpace I : S → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : S → Type _) :=
    Bundle.instIsContMDiffRiemannianBundle g
  exact exists_conformal_universalCover_of_homeomorph_torus_metric g o
    (homeomorph_torus_of_smooth_surfaceGenus_eq_one o hg)

/-! ### 3. Base-Case Witness and Genus-Zero Sharpness Counterexample -/

section Witnesses

attribute [local instance] finrank_real_complex_fact'

private def circleProdLinearEquiv : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q ↦ !₂[q.1.re, q.1.im, q.2.re, q.2.im]
      invFun := fun (v : EuclideanSpace ℝ (Fin 4)) ↦
        (((v.ofLp 0 : ℝ) : ℂ) + ((v.ofLp 1 : ℝ) : ℂ) * Complex.I,
         ((v.ofLp 2 : ℝ) : ℂ) + ((v.ofLp 3 : ℝ) : ℂ) * Complex.I)
      left_inv := fun ⟨z₁, z₂⟩ ↦ by ext <;> simp
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

private def circleProdToEuclidean4 (p : sphere (0 : ℂ) 1 × sphere (0 : ℂ) 1) :
    EuclideanSpace ℝ (Fin 4) :=
  circleProdLinearEquiv ((p.1 : ℂ), (p.2 : ℂ))

private lemma contMDiff_circleProdToEuclidean4 :
    ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (∞ + 1) circleProdToEuclidean4 := by
  have h1 : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ (fun p : sphere (0 : ℂ) 1 × sphere (0 : ℂ) 1 ↦
      (p.1 : ℂ)) := (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞)).comp contMDiff_fst
  have h2 : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ (fun p : sphere (0 : ℂ) 1 × sphere (0 : ℂ) 1 ↦
      (p.2 : ℂ)) := (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞)).comp contMDiff_snd
  rw [show (∞ + 1 : ℕ∞ω) = ∞ from rfl]
  exact circleProdLinearEquiv.toContinuousLinearMap.contDiff.contMDiff.comp (h1.prodMk_space h2)

private lemma injective_mvfderiv_circleProdToEuclidean4
    (p : sphere (0 : ℂ) 1 × sphere (0 : ℂ) 1) :
    Function.Injective (mvfderiv ((𝓡 1).prod (𝓡 1)) circleProdToEuclidean4 p) := by
  let π₁ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).comp circleProdLinearEquiv.symm.toContinuousLinearMap
  let π₂ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).comp circleProdLinearEquiv.symm.toContinuousLinearMap
  have hπ₁ : π₁ ∘ circleProdToEuclidean4 = Subtype.val ∘ Prod.fst := by
    ext q; simp [π₁, circleProdToEuclidean4]
  have hπ₂ : π₂ ∘ circleProdToEuclidean4 = Subtype.val ∘ Prod.snd := by
    ext q; simp [π₂, circleProdToEuclidean4]
  have hfmd : MDifferentiableAt ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      circleProdToEuclidean4 p :=
    (contMDiff_circleProdToEuclidean4 p).mdifferentiableAt (by simp)
  have hmd1 := (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := 1) p.1).mdifferentiableAt one_ne_zero
  have hmd2 := (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := 1) p.2).mdifferentiableAt one_ne_zero
  intro u v huv
  have hc1 : mvfderiv ((𝓡 1).prod (𝓡 1)) (π₁ ∘ circleProdToEuclidean4) p u =
      mvfderiv ((𝓡 1).prod (𝓡 1)) (π₁ ∘ circleProdToEuclidean4) p v := by
    rw [π₁.mvfderiv_comp_apply hfmd, π₁.mvfderiv_comp_apply hfmd, huv]
  have hc2 : mvfderiv ((𝓡 1).prod (𝓡 1)) (π₂ ∘ circleProdToEuclidean4) p u =
      mvfderiv ((𝓡 1).prod (𝓡 1)) (π₂ ∘ circleProdToEuclidean4) p v := by
    rw [π₂.mvfderiv_comp_apply hfmd, π₂.mvfderiv_comp_apply hfmd, huv]
  rw [hπ₁, mvfderiv_comp_apply p hmd1 mdifferentiableAt_fst,
    mvfderiv_comp_apply p hmd1 mdifferentiableAt_fst, mfderiv_fst] at hc1
  rw [hπ₂, mvfderiv_comp_apply p hmd2 mdifferentiableAt_snd,
    mvfderiv_comp_apply p hmd2 mdifferentiableAt_snd, mfderiv_snd] at hc2
  exact Prod.ext (injective_mvfderiv_subtypeVal_sphere (E := ℂ) (n := 1) p.1 hc1)
    (injective_mvfderiv_subtypeVal_sphere (E := ℂ) (n := 1) p.2 hc2)

/-- **Base-case positive witness**: the compact connected oriented flat Riemannian two-torus
`sphere (0 : ℂ) 1 × sphere (0 : ℂ) 1` has `surfaceGenus = 1` and admits a global doubly periodic
smooth orientation-preserving conformal universal covering from `ℝ × ℝ`. -/
theorem exists_conformal_universalCover_flatCircleProd :
    surfaceGenus (sphere (0 : ℂ) 1 × sphere (0 : ℂ) 1) = 1 ∧
    ∃ (g : ContMDiffRiemannianMetric ((𝓡 1).prod (𝓡 1)) ∞
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
        (TangentSpace ((𝓡 1).prod (𝓡 1)) :
          sphere (0 : ℂ) 1 × sphere (0 : ℂ) 1 → Type _))
      (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1))
        (sphere (0 : ℂ) 1 × sphere (0 : ℂ) 1) (Fin 2))
      (ω₁ ω₂ : ℝ × ℝ)
      (Φ : ℝ × ℝ → sphere (0 : ℂ) 1 × sphere (0 : ℂ) 1),
      LinearIndependent ℝ ![ω₁, ω₂] ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) ∞ Φ ∧
      IsCoveringMap Φ ∧
      Function.Surjective Φ ∧
      (∀ x y : ℝ × ℝ, Φ x = Φ y ↔ ∃ m n : ℤ, x - y = (m : ℝ) • ω₁ + (n : ℝ) • ω₂) ∧
      (∀ x : ℝ × ℝ,
        Manifold.Orientation.IsOrientationPreservingAt realProdStandardOrientation o Φ x) ∧
      (∀ x : ℝ × ℝ,
        mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) Φ x (1, 0) ≠ 0 ∧
        g.inner (Φ x) (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) Φ x (1, 0))
            (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) Φ x (1, 0)) =
          g.inner (Φ x) (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) Φ x (0, 1))
            (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) Φ x (0, 1)) ∧
        g.inner (Φ x) (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) Φ x (1, 0))
            (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) Φ x (0, 1)) = 0) := by
  have eCir : sphere (0 : ℂ) 1 ≃ₜ Circle := Homeomorph.refl _
  have hgen : surfaceGenus (sphere (0 : ℂ) 1 × sphere (0 : ℂ) 1) = 1 :=
    (eCir.prodCongr eCir).surfaceGenus_eq.trans surfaceGenus_circle_prod_circle
  have _ : ConnectedSpace (sphere (0 : ℂ) 1) := connectedSpace_sphere (E := ℂ) 1
  let g := inducedRiemannianMetric circleProdToEuclidean4
    contMDiff_circleProdToEuclidean4 injective_mvfderiv_circleProdToEuclidean4
  let o : Manifold.Orientation ((𝓡 1).prod (𝓡 1))
      (sphere (0 : ℂ) 1 × sphere (0 : ℂ) 1) (Fin (1 + 1)) :=
    Complex.orientation.sphereOrientation.prod Complex.orientation.sphereOrientation
  obtain ⟨_, ω₁, ω₂, Φ, -, -, hli, hsm, -, hcov, hsurj, hfib, hor, hconf⟩ :=
    exists_conformal_universalCover_of_surfaceGenus_eq_one_metric g o hgen
  exact ⟨hgen, g, o, ω₁, ω₂, Φ, hli, hsm, hcov, hsurj, hfib, hor, hconf⟩

/-- **Genus-zero sharpness counterexample**: the compact connected Hausdorff oriented Riemannian
two-sphere `sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` has `surfaceGenus = 0 ≠ 1` and admits no
surjective covering map `Φ : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
theorem not_exists_surjective_isCoveringMap_prod_real_sphereTwo :
    surfaceGenus (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = 0 ∧
    ¬ ∃ Φ : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Function.Surjective Φ ∧ IsCoveringMap Φ := by
  refine ⟨surfaceGenus_sphere_of_two_le (n := 2) le_rfl, ?_⟩
  rintro ⟨Φ, -, hcov⟩
  have _ : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    simplyConnectedSpace_sphere
      (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one
  have hsc : TopologicalSpace.IsSimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TopologicalSpace.isSimplyConnectedSpace_of_simplyConnectedSpace _
  have hhom : IsHomeomorph Φ :=
    hsc.2.2 (ℝ × ℝ) inferInstance (pathConnectedSpace_iff_univ.mp inferInstance) Φ hcov
  have hcomp : CompactSpace (ℝ × ℝ) := (hhom.homeomorph Φ).symm.compactSpace
  have hbdd : Bornology.IsBounded (Set.univ : Set (ℝ × ℝ)) := isCompact_univ.isBounded
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℝ × ℝ)
  have hmem : (max R 0 + 1, (0 : ℝ)) ∈ Metric.closedBall (0 : ℝ × ℝ) R := hR (Set.mem_univ _)
  rw [Metric.mem_closedBall, Prod.dist_eq] at hmem
  have h1 : dist (max R 0 + 1) (0 : ℝ) ≤ R := le_trans (le_max_left _ _) hmem
  rw [Real.dist_0_eq_abs, abs_of_pos (by positivity)] at h1
  linarith [le_max_left R 0]

end Witnesses

end TauCeti
