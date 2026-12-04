/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.DeRham.SmoothSmallChains
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.Topology.Homotopy.TopCat.Basic
public import Mathlib.Topology.Homotopy.TopCat.ToSSet
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
import Mathlib.Geometry.Manifold.Algebra.SMul
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.Algebra.Homology.ShortComplex.Colimit
import TauCeti.Algebra.Homology.ShortComplex.Limit
import TauCeti.AlgebraicTopology.Cohomology.Additivity.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj
import TauCeti.AlgebraicTopology.Singular.Additivity
import TauCeti.AlgebraicTopology.TopologicalSimplex
import all TauCeti.Geometry.Manifold.ContMDiff.OnSubset

/-!
# Smooth Singular Homotopy Invariance, Contractibility, and Additivity

This module supplies the homotopy-invariance, relatively-convex acyclicity, and disjoint-union
additivity pillars for smooth singular chains and cochains on `C^∞` manifolds (possibly with
boundary or corners).

## Main declarations

* `Manifold.DeRham.smoothSingularHomotopy`, `Manifold.DeRham.smoothSingularChainHomotopy`,
  `Manifold.DeRham.smoothSingularCochainHomotopy`,
  `Manifold.DeRham.homologyMap_smoothSingularSubcomplexMap_eq_of_homotopy`,
  `Manifold.DeRham.cohomologyMap_smoothSingularSubcomplexMap_eq_of_homotopy`: smooth homotopy
  invariance of smooth singular chains, cochains, homology, and cohomology.
* `Manifold.DeRham.quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_of_smoothContractible`,
  `Manifold.DeRham.quasiIso_cochainComplexMap_smoothSingularSubcomplex_ι_of_smoothContractible`,
  `Manifold.DeRham.quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_of_relativelyConvex`,
  `Manifold.DeRham.quasiIso_cochainComplexMap_smoothSingularSubcomplex_ι_of_relativelyConvex`,
  `Manifold.DeRham.isIso_smoothSingularHomology_of_relativelyConvex`,
  `Manifold.DeRham.isIso_smoothSingularCohomology_of_relativelyConvex`: comparison base case on
  smoothly contractible manifolds and relatively convex model open subsets.
* `Manifold.DeRham.isColimitCofanSmoothSingularSubcomplex`,
  `Manifold.DeRham.isColimitCofanToSSetOpens`,
  `Manifold.DeRham.isColimitCofanSmoothSingularChainComplex`,
  `Manifold.DeRham.isColimitCofanSmoothSingularHomology`,
  `Manifold.DeRham.isLimitFanSmoothSingularCochainComplex`,
  `Manifold.DeRham.isLimitFanSmoothSingularCohomology`,
  `Manifold.DeRham.quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_of_disjointUnion`,
  `Manifold.DeRham.quasiIso_cochainComplexMap_smoothSingularSubcomplex_ι_of_disjointUnion`:
  additivity and quasi-isomorphism preservation under pairwise-disjoint open decompositions.
-/

public section

noncomputable section

open CategoryTheory Limits Convexity Set Function Topology TopologicalSpace Simplicial Opposite
open MonoidalCategory
open scoped Manifold ContDiff

universe w v u

namespace Manifold.DeRham

open TauCeti

/-! ### Smooth homotopy invariance on smooth singular chains and cochains -/

section SmoothHomotopy

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {M N : Type w} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]

/-- The continuous homotopy associated to a `C^∞` homotopy `F : ℝ × M → N`. -/
def smoothTopHomotopy {f₀ f₁ : M → N} (hf₀ : ContMDiff I J ∞ f₀)
    (hf₁ : ContMDiff I J ∞ f₁) (F : ℝ × M → N) (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) J ∞ F)
    (h₀ : ∀ x, F (0, x) = f₀ x) (h₁ : ∀ x, F (1, x) = f₁ x) :
    TopCat.Homotopy (TopCat.ofHom ⟨f₀, hf₀.continuous⟩) (TopCat.ofHom ⟨f₁, hf₁.continuous⟩) where
  toFun p := F (p.1.1, p.2)
  continuous_toFun := hF.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  map_zero_left x := h₀ x
  map_one_left x := h₁ x

@[simp]
lemma smoothTopHomotopy_apply {f₀ f₁ : M → N} (hf₀ : ContMDiff I J ∞ f₀)
    (hf₁ : ContMDiff I J ∞ f₁) (F : ℝ × M → N) (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) J ∞ F)
    (h₀ : ∀ x, F (0, x) = f₀ x) (h₁ : ∀ x, F (1, x) = f₁ x) (t : unitInterval) (x : M) :
    smoothTopHomotopy hf₀ hf₁ F hF h₀ h₁ (t, x) = F (t.1, x) := by
  dsimp only [smoothTopHomotopy]; rfl

/-- Evaluating `SSet.stdSimplex.toSSetObjI` on the canonical `1`-simplex `𝟙 ⦋1⦌` recovers
`StdSimplex.homeomorphI`. -/
private lemma homeomorph_toSSetObjI_id (w : StdSimplex ℝ (Fin 2)) :
    TopCat.I.homeomorph.{w}
      ((TopCat.I.toSSetObjEquiv (op ⦋1⦌)
        (SSet.stdSimplex.toSSetObjI.{w}.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) w) =
      StdSimplex.homeomorphI w := by
  have hun := sSetTopAdj_unit_app_app_down (Δ[1] : SSet.{w}) (op ⦋1⦌)
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  have hyon : SSet.yonedaEquiv.symm (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
      𝟙 (Δ[1] : SSet.{w}) := by
    apply SSet.yonedaEquiv.injective
    simp
  have h1 : ((sSetTopAdj.{w}.unit.app Δ[1]).app (op ⦋1⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).down = SSet.toTopSimplex.inv.app ⦋1⦌ := by
    refine hun.trans ?_
    have hmap : SSet.toTop.map (SSet.yonedaEquiv.symm (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
        𝟙 (SSet.toTop.obj Δ[1]) := by
      rw [hyon, CategoryTheory.Functor.map_id]
    change SSet.toTopSimplex.inv.app ⦋1⦌ ≫
      SSet.toTop.map (SSet.yonedaEquiv.symm (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) = _
    rw [hmap]
    exact Category.comp_id (SSet.toTopSimplex.inv.app ⦋1⦌)
  have h2 : (SSet.stdSimplex.toSSetObjI.{w}.app (op ⦋1⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).down =
      SSet.toTopSimplex.inv.app ⦋1⦌ ≫ SSet.stdSimplex.toTopObjIsoI.hom := by
    rw [SSet.stdSimplex.toSSetObjI, Adjunction.homEquiv_unit]
    change ((sSetTopAdj.{w}.unit.app Δ[1]).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).down ≫
      SSet.stdSimplex.toTopObjIsoI.hom = _
    rw [h1]
  have h3 : (TopCat.I.toSSetObjEquiv (op ⦋1⦌)
      (SSet.stdSimplex.toSSetObjI.{w}.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) w =
      (SSet.toTopSimplex.inv.app ⦋1⦌ ≫ SSet.stdSimplex.toTopObjIsoI.hom) (ULift.up w) :=
    congrArg (fun f : SimplexCategory.toTop.{w}.obj ⦋1⦌ ⟶ TopCat.I.{w} ↦ f (ULift.up w)) h2
  rw [h3]
  change TopCat.I.homeomorph.{w}
    (SSet.stdSimplex.toTopObjIsoI.{w}.hom (SSet.toTopSimplex.{w}.inv.app ⦋1⦌ (ULift.up w))) = _
  simp only [SSet.stdSimplex.toTopObjIsoI, TopCat.isoOfHomeo_hom, SimplexCategory.toTopHomeo,
    TopCat.stdSimplexHomeomorphI]
  change TopCat.I.homeomorph.{w}
    (Homeomorph.ulift.{w, 0}.symm (StdSimplex.homeomorphI
      (Homeomorph.ulift.{w, 0} ((SSet.toTopSimplex.{w}.inv.app ⦋1⦌ ≫
        SSet.toTopSimplex.{w}.hom.app ⦋1⦌) (ULift.up w))))) = _
  rw [Iso.inv_hom_id_app]
  rfl

/-- Naturality of a morphism of simplicial sets evaluated on a simplex (parametrized by a generic
`φ` to keep typechecking independent of the definition of `φ`). -/
private lemma sset_hom_naturality_apply {X Y : SSet.{w}} (φ : X ⟶ Y) {m n : SimplexCategory}
    (θ : m ⟶ n) (x : X.obj (op n)) :
    φ.app (op m) (X.map θ.op x) = Y.map θ.op (φ.app (op n) x) :=
  NatTrans.naturality_apply φ θ.op x

/-- Evaluating `SSet.stdSimplex.toSSetObjI` on a `p`-simplex `α` of `Δ[1]` yields the first
coordinate of the ambient affine map `simplexMapAmbient`. -/
private lemma homeomorph_toSSetObjI_apply_coe {p : ℕ}
    (α : (Δ[1] : SSet.{w}).obj (op ⦋p⦌)) (x : fullSimplex p) :
    (TopCat.I.homeomorph.{w} ((TopCat.I.toSSetObjEquiv (op ⦋p⦌)
        (SSet.stdSimplex.toSSetObjI.{w}.app (op ⦋p⦌) α))
      (fullSimplexEquivStdSimplex p x)) : ℝ) =
      simplexMapAmbient (SSet.stdSimplex.objEquiv α).toOrderHom x.val 0 := by
  let θ : ⦋p⦌ ⟶ ⦋1⦌ := SSet.stdSimplex.objEquiv α
  let z : StdSimplex ℝ (Fin (p + 1)) := fullSimplexEquivStdSimplex p x
  have hα : α = (Δ[1] : SSet.{w}).map θ.op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
    rw [SSet.stdSimplex.map_objEquiv_symm]
    change α = SSet.stdSimplex.objEquiv.symm (θ ≫ 𝟙 ⦋1⦌)
    rw [Category.comp_id]
    exact (SSet.stdSimplex.objEquiv.symm_apply_apply α).symm
  have hnat := sset_hom_naturality_apply SSet.stdSimplex.toSSetObjI.{w} θ
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  have h1 : (TopCat.I.toSSetObjEquiv (op ⦋p⦌) (SSet.stdSimplex.toSSetObjI.{w}.app (op ⦋p⦌) α)) z =
      (TopCat.I.toSSetObjEquiv (op ⦋1⦌)
        (SSet.stdSimplex.toSSetObjI.{w}.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))
        (StdSimplex.map θ.toOrderHom z) := by
    rw [hα, hnat]
    exact TopCat.toSSetObjEquiv_naturality_apply θ _ z
  have h2 : TopCat.I.homeomorph.{w}
      ((TopCat.I.toSSetObjEquiv (op ⦋p⦌) (SSet.stdSimplex.toSSetObjI.{w}.app (op ⦋p⦌) α)) z) =
      StdSimplex.homeomorphI (StdSimplex.map θ.toOrderHom z) :=
    (congrArg TopCat.I.homeomorph.{w} h1).trans (homeomorph_toSSetObjI_id _)
  have h3 : (TopCat.I.homeomorph.{w} ((TopCat.I.toSSetObjEquiv (op ⦋p⦌)
      (SSet.stdSimplex.toSSetObjI.{w}.app (op ⦋p⦌) α)) z) : ℝ) =
      (StdSimplex.map θ.toOrderHom z).weights 1 :=
    (congrArg Subtype.val h2).trans (StdSimplex.homeomorphI_apply_coe _)
  have h4 : ((fullSimplexEquivStdSimplex 1).symm (StdSimplex.map θ.toOrderHom z)).val 0 =
      (StdSimplex.map θ.toOrderHom z).weights 1 :=
    fullSimplexEquivStdSimplex_symm_apply (StdSimplex.map θ.toOrderHom z) 0
  have h5 : (simplexMapAmbient θ.toOrderHom x.val) 0 =
      ((fullSimplexEquivStdSimplex 1).symm (StdSimplex.map θ.toOrderHom z)).val 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (simplexMapAmbient_coe θ.toOrderHom x)
  exact h3.trans (h4.symm.trans h5.symm)

/-- A `C^∞` homotopy `F : ℝ × M → N` induces a simplicial homotopy between the smooth singular
subcomplex maps of `F (0, ·)` and `F (1, ·)`, obtained by restricting `TopCat.Homotopy.toSSet`. -/
def smoothSingularHomotopy {f₀ f₁ : M → N} (hf₀ : ContMDiff I J ∞ f₀)
    (hf₁ : ContMDiff I J ∞ f₁) (F : ℝ × M → N) (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) J ∞ F)
    (h₀ : ∀ x, F (0, x) = f₀ x) (h₁ : ∀ x, F (1, x) = f₁ x) :
    SSet.Homotopy (smoothSingularSubcomplexMap f₀ hf₀) (smoothSingularSubcomplexMap f₁ hf₁) := by
  let H := smoothTopHomotopy hf₀ hf₁ F hF h₀ h₁
  let hLift : ((smoothSingularSubcomplex I M : SSet.{w}) ⊗ Δ[1]) ⟶
      (smoothSingularSubcomplex J N : SSet.{w}) :=
    SSet.Subcomplex.lift (((smoothSingularSubcomplex I M).ι ▷ Δ[1]) ≫ H.toSSet.h) (by
      rintro ⟨⟨p⟩⟩ _ ⟨⟨σ, α⟩, rfl⟩
      rw [mem_smoothSingularSubcomplex_iff]
      intro x
      have hσ := (mem_smoothSingularSubcomplex_iff σ.1).mp σ.2
      obtain ⟨U, hU, g, hg, hgf⟩ := hσ x
      let tAff : EuclideanSpace ℝ (Fin p) → ℝ :=
        fun u ↦ simplexMapAmbient (SSet.stdSimplex.objEquiv α).toOrderHom u 0
      have htAff : ContDiff ℝ ∞ tAff :=
        (EuclideanSpace.proj (0 : Fin 1)).contDiff.comp (simplexMapAmbient _).contDiff
      refine ⟨U, hU, fun u ↦ F (tAff u, g u),
        hF.comp_contMDiffOn (htAff.contMDiff.contMDiffOn.prodMk hg), fun y hy ↦ ?_⟩
      have hσy : g y = (TopCat.of M).toSSetObjEquiv (op ⦋p⦌) σ.1
          (fullSimplexEquivStdSimplex p y) := hgf y hy
      have hty : tAff y = (TopCat.I.homeomorph.{w} ((TopCat.I.toSSetObjEquiv (op ⦋p⦌)
          (SSet.stdSimplex.toSSetObjI.{w}.app (op ⦋p⦌) α))
          (fullSimplexEquivStdSimplex p y)) : ℝ) :=
        (homeomorph_toSSetObjI_apply_coe α y).symm
      dsimp only
      rw [hσy, hty]
      change F _ =
        ((TopCat.of N).toSSetObjEquiv (op ⦋p⦌)
          ((TopCat.toSSet.map H.h).app (op ⦋p⦌)
            ((CategoryTheory.Functor.LaxMonoidal.μ TopCat.toSSet (TopCat.of M) TopCat.I).app
              (op ⦋p⦌) ⟨σ.1, SSet.stdSimplex.toSSetObjI.app (op ⦋p⦌) α⟩)))
          (fullSimplexEquivStdSimplex p y)
      have hμ := TauCeti.TopCat.simplexMap_μ_apply σ.1
        (SSet.stdSimplex.toSSetObjI.app (op ⦋p⦌) α)
        (ULift.up (fullSimplexEquivStdSimplex p y))
      have happ := TauCeti.TopCat.simplexMap_app H.h
        ((CategoryTheory.Functor.LaxMonoidal.μ TopCat.toSSet (TopCat.of M) TopCat.I).app (op ⦋p⦌)
          ⟨σ.1, SSet.stdSimplex.toSSetObjI.app (op ⦋p⦌) α⟩)
      have hval := congrArg (fun f : C(SimplexCategory.toTop.{w}.obj ⦋p⦌, TopCat.of N) ↦
        f (ULift.up (fullSimplexEquivStdSimplex p y))) happ
      change _ = H.h.hom
        ((TauCeti.TopCat.simplexMap
          ((CategoryTheory.Functor.LaxMonoidal.μ TopCat.toSSet (TopCat.of M) TopCat.I).app (op ⦋p⦌)
            ⟨σ.1, SSet.stdSimplex.toSSetObjI.app (op ⦋p⦌) α⟩))
          (ULift.up (fullSimplexEquivStdSimplex p y))) at hval
      rw [hμ] at hval
      exact hval.symm)
  refine SSet.Homotopy.mk' hLift ?_ ?_
  · rw [← cancel_mono (smoothSingularSubcomplex J N).ι, Category.assoc]
    have hl : hLift ≫ (smoothSingularSubcomplex J N).ι =
        ((smoothSingularSubcomplex I M).ι ▷ Δ[1]) ≫ H.toSSet.h :=
      SSet.Subcomplex.lift_ι _ _
    rw [hl, ← Category.assoc, SSet.ι₀_comp, Category.assoc, H.toSSet.h₀,
      smoothSingularSubcomplexMap_ι]
  · rw [← cancel_mono (smoothSingularSubcomplex J N).ι, Category.assoc]
    have hl : hLift ≫ (smoothSingularSubcomplex J N).ι =
        ((smoothSingularSubcomplex I M).ι ▷ Δ[1]) ≫ H.toSSet.h :=
      SSet.Subcomplex.lift_ι _ _
    rw [hl, ← Category.assoc, SSet.ι₁_comp, Category.assoc, H.toSSet.h₁,
      smoothSingularSubcomplexMap_ι]

@[reassoc (attr := simp)]
lemma smoothSingularHomotopy_h_ι {f₀ f₁ : M → N} (hf₀ : ContMDiff I J ∞ f₀)
    (hf₁ : ContMDiff I J ∞ f₁) (F : ℝ × M → N) (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) J ∞ F)
    (h₀ : ∀ x, F (0, x) = f₀ x) (h₁ : ∀ x, F (1, x) = f₁ x) :
    (smoothSingularHomotopy hf₀ hf₁ F hF h₀ h₁).h ≫ (smoothSingularSubcomplex J N).ι =
      ((smoothSingularSubcomplex I M).ι ▷ Δ[1]) ≫
        (smoothTopHomotopy hf₀ hf₁ F hF h₀ h₁).toSSet.h := by
  dsimp only [smoothSingularHomotopy, SSet.Homotopy.mk']
  exact SSet.Subcomplex.lift_ι _ _

/-- The prism chain homotopy on smooth singular chains induced by a `C^∞` homotopy
`F : ℝ × M → N`. -/
def smoothSingularChainHomotopy {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
    (R : C) {f₀ f₁ : M → N} (hf₀ : ContMDiff I J ∞ f₀) (hf₁ : ContMDiff I J ∞ f₁)
    (F : ℝ × M → N) (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) J ∞ F)
    (h₀ : ∀ x, F (0, x) = f₀ x) (h₁ : ∀ x, F (1, x) = f₁ x) :
    _root_.Homotopy (SSet.chainComplexMap (smoothSingularSubcomplexMap f₀ hf₀) R)
      (SSet.chainComplexMap (smoothSingularSubcomplexMap f₁ hf₁) R) :=
  (smoothSingularHomotopy hf₀ hf₁ F hF h₀ h₁).chainComplexMap R

/-- Smoothly homotopic `C^∞` maps induce the same morphism on smooth singular homology. -/
theorem homologyMap_smoothSingularSubcomplexMap_eq_of_homotopy {C : Type u} [Category.{v} C]
    [Preadditive C] [HasCoproducts.{w} C] [CategoryWithHomology C] (R : C)
    {f₀ f₁ : M → N} (hf₀ : ContMDiff I J ∞ f₀) (hf₁ : ContMDiff I J ∞ f₁)
    (F : ℝ × M → N) (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) J ∞ F)
    (h₀ : ∀ x, F (0, x) = f₀ x) (h₁ : ∀ x, F (1, x) = f₁ x) (n : ℕ) :
    SSet.homologyMap (smoothSingularSubcomplexMap f₀ hf₀) R n =
      SSet.homologyMap (smoothSingularSubcomplexMap f₁ hf₁) R n :=
  (smoothSingularHomotopy hf₀ hf₁ F hF h₀ h₁).congr_homologyMap R n

/-- The dual prism cochain homotopy on smooth singular cochains induced by a `C^∞` homotopy
`F : ℝ × M → N`. -/
def smoothSingularCochainHomotopy {C : Type u} [Category.{v} C] [Abelian C]
    [HasCoproducts.{w} C] (R : C) (k : Type*) [Ring k] [Linear k C] (A : C)
    {f₀ f₁ : M → N} (hf₀ : ContMDiff I J ∞ f₀) (hf₁ : ContMDiff I J ∞ f₁)
    (F : ℝ × M → N) (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) J ∞ F)
    (h₀ : ∀ x, F (0, x) = f₀ x) (h₁ : ∀ x, F (1, x) = f₁ x) :
    _root_.Homotopy
      (SSet.cochainComplexMap (R := R) (k := k) (M := A) (smoothSingularSubcomplexMap f₀ hf₀))
      (SSet.cochainComplexMap (R := R) (k := k) (M := A) (smoothSingularSubcomplexMap f₁ hf₁)) :=
  (smoothSingularChainHomotopy R hf₀ hf₁ F hF h₀ h₁).linearYonedaFunctorMap k A

/-- Smoothly homotopic `C^∞` maps induce the same morphism on smooth singular cohomology. -/
theorem cohomologyMap_smoothSingularSubcomplexMap_eq_of_homotopy {C : Type u} [Category.{v} C]
    [Abelian C] [HasCoproducts.{w} C] (R : C) (k : Type*) [Ring k] [Linear k C] (A : C)
    {f₀ f₁ : M → N} (hf₀ : ContMDiff I J ∞ f₀) (hf₁ : ContMDiff I J ∞ f₁)
    (F : ℝ × M → N) (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) J ∞ F)
    (h₀ : ∀ x, F (0, x) = f₀ x) (h₁ : ∀ x, F (1, x) = f₁ x) (n : ℕ) :
    HomologicalComplex.homologyMap
        (SSet.cochainComplexMap (R := R) (k := k) (M := A)
          (smoothSingularSubcomplexMap f₀ hf₀)) n =
      HomologicalComplex.homologyMap
        (SSet.cochainComplexMap (R := R) (k := k) (M := A)
          (smoothSingularSubcomplexMap f₁ hf₁)) n :=
  (smoothSingularCochainHomotopy R k A hf₀ hf₁ F hF h₀ h₁).homologyMap_eq n

end SmoothHomotopy

/-! ### Smoothly contractible manifolds and relatively convex model open subsets -/

section RelativelyConvex

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- On a manifold smoothly contractible to a point `x₀`, the smooth-to-singular chain inclusion
is a quasi-isomorphism. -/
theorem quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_of_smoothContractible
    {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
    {M : Type w} [TopologicalSpace M] [ChartedSpace H M]
    (x₀ : M) (F : ℝ × M → M) (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ F)
    (h₀ : ∀ x, F (0, x) = x₀) (h₁ : ∀ x, F (1, x) = x) :
    QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R) := by
  let P := TopCat.of PUnit.{w + 1}
  let iTop : P ⟶ TopCat.of M := TopCat.ofHom (ContinuousMap.const P x₀)
  let rTop : TopCat.of M ⟶ P := TopCat.ofHom (ContinuousMap.const (TopCat.of M) PUnit.unit)
  have hirTop : iTop ≫ rTop = 𝟙 P := by ext x
  let iSmooth : TopCat.toSSet.obj P ⟶ (smoothSingularSubcomplex I M : SSet.{w}) :=
    SSet.Subcomplex.lift (TopCat.toSSet.map iTop) (by
      rintro k _ ⟨σ, rfl⟩
      rw [mem_smoothSingularSubcomplex_iff]
      exact contMDiffOnSubset_const I ∞ x₀)
  let rSmooth : (smoothSingularSubcomplex I M : SSet.{w}) ⟶ TopCat.toSSet.obj P :=
    (smoothSingularSubcomplex I M).ι ≫ TopCat.toSSet.map rTop
  have hiSmooth_ι : iSmooth ≫ (smoothSingularSubcomplex I M).ι = TopCat.toSSet.map iTop :=
    SSet.Subcomplex.lift_ι _ _
  have hirSmooth : iSmooth ≫ rSmooth = 𝟙 (TopCat.toSSet.obj P) := by
    rw [show rSmooth = (smoothSingularSubcomplex I M).ι ≫ TopCat.toSSet.map rTop from rfl,
      ← Category.assoc, hiSmooth_ι, ← CategoryTheory.Functor.map_comp, hirTop,
      CategoryTheory.Functor.map_id]
  have hriSmooth : rSmooth ≫ iSmooth =
      smoothSingularSubcomplexMap (I := I) (J := I) (fun _ : M ↦ x₀) contMDiff_const := by
    rw [← cancel_mono (smoothSingularSubcomplex I M).ι, Category.assoc, hiSmooth_ι,
      smoothSingularSubcomplexMap_ι, show rSmooth = (smoothSingularSubcomplex I M).ι ≫
        TopCat.toSSet.map rTop from rfl, Category.assoc, ← CategoryTheory.Functor.map_comp]
    rfl
  let HTop := smoothTopHomotopy (I := I) (J := I) (f₀ := fun _ : M ↦ x₀) (f₁ := id)
    contMDiff_const contMDiff_id F hF h₀ h₁
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hSmoothIso : IsIso (SSet.homologyMap iSmooth R n) := by
    refine ⟨SSet.homologyMap rSmooth R n, ?_, ?_⟩
    · rw [← SSet.homologyMap_comp, hirSmooth, SSet.homologyMap_id]
    · rw [← SSet.homologyMap_comp, hriSmooth,
        homologyMap_smoothSingularSubcomplexMap_eq_of_homotopy R contMDiff_const contMDiff_id
          F hF h₀ h₁ n, smoothSingularSubcomplexMap_id, SSet.homologyMap_id]
  have hTopIso : IsIso (SSet.homologyMap (TopCat.toSSet.map iTop) R n) := by
    refine ⟨SSet.homologyMap (TopCat.toSSet.map rTop) R n, ?_, ?_⟩
    · rw [← SSet.homologyMap_comp, ← CategoryTheory.Functor.map_comp, hirTop,
        CategoryTheory.Functor.map_id, SSet.homologyMap_id]
    · rw [← SSet.homologyMap_comp, ← CategoryTheory.Functor.map_comp]
      have hriTop : rTop ≫ iTop = TopCat.ofHom ⟨fun _ : M ↦ x₀, continuous_const⟩ := rfl
      rw [hriTop, HTop.toSSet.congr_homologyMap R n]
      have hid : TopCat.ofHom ⟨(id : M → M), continuous_id⟩ = 𝟙 (TopCat.of M) := rfl
      rw [hid, CategoryTheory.Functor.map_id, SSet.homologyMap_id]
  have hfac : SSet.homologyMap iSmooth R n ≫
      HomologicalComplex.homologyMap (SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R) n =
      SSet.homologyMap (TopCat.toSSet.map iTop) R n := by
    change SSet.homologyMap iSmooth R n ≫ SSet.homologyMap (smoothSingularSubcomplex I M).ι R n = _
    rw [← SSet.homologyMap_comp, hiSmooth_ι]
  have : IsIso (SSet.homologyMap iSmooth R n ≫
      HomologicalComplex.homologyMap (SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R) n) :=
    hfac ▸ hTopIso
  exact IsIso.of_isIso_comp_left (SSet.homologyMap iSmooth R n) _

/-- On a manifold smoothly contractible to a point `x₀`, the singular-to-smooth cochain
restriction is a quasi-isomorphism. -/
theorem quasiIso_cochainComplexMap_smoothSingularSubcomplex_ι_of_smoothContractible
    {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (A : C)
    {M : Type w} [TopologicalSpace M] [ChartedSpace H M]
    (x₀ : M) (F : ℝ × M → M) (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ F)
    (h₀ : ∀ x, F (0, x) = x₀) (h₁ : ∀ x, F (1, x) = x) :
    QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := A)
      (smoothSingularSubcomplex I M).ι) := by
  let P := TopCat.of PUnit.{w + 1}
  let iTop : P ⟶ TopCat.of M := TopCat.ofHom (ContinuousMap.const P x₀)
  let rTop : TopCat.of M ⟶ P := TopCat.ofHom (ContinuousMap.const (TopCat.of M) PUnit.unit)
  have hirTop : iTop ≫ rTop = 𝟙 P := by ext x
  let iSmooth : TopCat.toSSet.obj P ⟶ (smoothSingularSubcomplex I M : SSet.{w}) :=
    SSet.Subcomplex.lift (TopCat.toSSet.map iTop) (by
      rintro k _ ⟨σ, rfl⟩
      rw [mem_smoothSingularSubcomplex_iff]
      exact contMDiffOnSubset_const I ∞ x₀)
  let rSmooth : (smoothSingularSubcomplex I M : SSet.{w}) ⟶ TopCat.toSSet.obj P :=
    (smoothSingularSubcomplex I M).ι ≫ TopCat.toSSet.map rTop
  have hiSmooth_ι : iSmooth ≫ (smoothSingularSubcomplex I M).ι = TopCat.toSSet.map iTop :=
    SSet.Subcomplex.lift_ι _ _
  have hirSmooth : iSmooth ≫ rSmooth = 𝟙 (TopCat.toSSet.obj P) := by
    rw [show rSmooth = (smoothSingularSubcomplex I M).ι ≫ TopCat.toSSet.map rTop from rfl,
      ← Category.assoc, hiSmooth_ι, ← CategoryTheory.Functor.map_comp, hirTop,
      CategoryTheory.Functor.map_id]
  have hriSmooth : rSmooth ≫ iSmooth =
      smoothSingularSubcomplexMap (I := I) (J := I) (fun _ : M ↦ x₀) contMDiff_const := by
    rw [← cancel_mono (smoothSingularSubcomplex I M).ι, Category.assoc, hiSmooth_ι,
      smoothSingularSubcomplexMap_ι, show rSmooth = (smoothSingularSubcomplex I M).ι ≫
        TopCat.toSSet.map rTop from rfl, Category.assoc, ← CategoryTheory.Functor.map_comp]
    rfl
  let HTop := smoothTopHomotopy (I := I) (J := I) (f₀ := fun _ : M ↦ x₀) (f₁ := id)
    contMDiff_const contMDiff_id F hF h₀ h₁
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hSmoothIso : IsIso (HomologicalComplex.homologyMap
      (SSet.cochainComplexMap (R := R) (k := k) (M := A) iSmooth) n) := by
    refine ⟨HomologicalComplex.homologyMap
      (SSet.cochainComplexMap (R := R) (k := k) (M := A) rSmooth) n, ?_, ?_⟩
    · rw [← HomologicalComplex.homologyMap_comp, ← SSet.cochainComplexMap_comp, hriSmooth,
        cohomologyMap_smoothSingularSubcomplexMap_eq_of_homotopy R k A contMDiff_const
          contMDiff_id F hF h₀ h₁ n, smoothSingularSubcomplexMap_id, SSet.cochainComplexMap_id,
        HomologicalComplex.homologyMap_id]
    · rw [← HomologicalComplex.homologyMap_comp, ← SSet.cochainComplexMap_comp, hirSmooth,
        SSet.cochainComplexMap_id, HomologicalComplex.homologyMap_id]
  have hTopIso : IsIso (HomologicalComplex.homologyMap
      (SSet.cochainComplexMap (R := R) (k := k) (M := A) (TopCat.toSSet.map iTop)) n) := by
    refine ⟨HomologicalComplex.homologyMap
      (SSet.cochainComplexMap (R := R) (k := k) (M := A) (TopCat.toSSet.map rTop)) n, ?_, ?_⟩
    · rw [← HomologicalComplex.homologyMap_comp, ← SSet.cochainComplexMap_comp,
        ← CategoryTheory.Functor.map_comp]
      have hriTop : rTop ≫ iTop = TopCat.ofHom ⟨fun _ : M ↦ x₀, continuous_const⟩ := rfl
      rw [hriTop]
      have hH := ((HTop.toSSet.chainComplexMap R).linearYonedaFunctorMap k A).homologyMap_eq n
      change HomologicalComplex.homologyMap (SSet.cochainComplexMap (R := R) (k := k) (M := A)
          (TopCat.toSSet.map (TopCat.ofHom ⟨fun _ : M ↦ x₀, continuous_const⟩))) n =
        HomologicalComplex.homologyMap (SSet.cochainComplexMap (R := R) (k := k) (M := A)
          (TopCat.toSSet.map (TopCat.ofHom ⟨(id : M → M), continuous_id⟩))) n at hH
      rw [hH]
      have hid : TopCat.ofHom ⟨(id : M → M), continuous_id⟩ = 𝟙 (TopCat.of M) := rfl
      rw [hid, CategoryTheory.Functor.map_id, SSet.cochainComplexMap_id,
        HomologicalComplex.homologyMap_id]
    · rw [← HomologicalComplex.homologyMap_comp, ← SSet.cochainComplexMap_comp,
        ← CategoryTheory.Functor.map_comp, hirTop, CategoryTheory.Functor.map_id,
        SSet.cochainComplexMap_id, HomologicalComplex.homologyMap_id]
  have hfac : HomologicalComplex.homologyMap
        (SSet.cochainComplexMap (R := R) (k := k) (M := A) (smoothSingularSubcomplex I M).ι) n ≫
      HomologicalComplex.homologyMap
        (SSet.cochainComplexMap (R := R) (k := k) (M := A) iSmooth) n =
      HomologicalComplex.homologyMap
        (SSet.cochainComplexMap (R := R) (k := k) (M := A) (TopCat.toSSet.map iTop)) n := by
    rw [← HomologicalComplex.homologyMap_comp, ← SSet.cochainComplexMap_comp, hiSmooth_ι]
  have : IsIso (HomologicalComplex.homologyMap
      (SSet.cochainComplexMap (R := R) (k := k) (M := A) (smoothSingularSubcomplex I M).ι) n ≫
      HomologicalComplex.homologyMap
        (SSet.cochainComplexMap (R := R) (k := k) (M := A) iSmooth) n) :=
    hfac ▸ hTopIso
  exact IsIso.of_isIso_comp_right _ (HomologicalComplex.homologyMap
    (SSet.cochainComplexMap (R := R) (k := k) (M := A) iSmooth) n)

/-- Smooth contraction of a nonempty relatively convex open subset `V : Opens H` onto `x₀ : ↥V`,
using `Real.smoothTransition`. -/
private lemma exists_smooth_contraction_of_relativelyConvex {V : Opens H}
    (hV : Convex ℝ (I '' (V : Set H))) (x₀ : ↥V) :
    ∃ F : ℝ × ↥V → ↥V, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ F ∧
      (∀ y, F (0, y) = x₀) ∧ (∀ y, F (1, y) = y) := by
  let G : ℝ × ↥V → E := fun p ↦
    (1 - Real.smoothTransition p.1) • I x₀.1 + Real.smoothTransition p.1 • I p.2.1
  have hG_mem : ∀ p : ℝ × ↥V, G p ∈ I '' (V : Set H) := fun p ↦
    hV ⟨x₀.1, x₀.2, rfl⟩ ⟨p.2.1, p.2.2, rfl⟩
      (sub_nonneg.2 (Real.smoothTransition.le_one p.1))
      (Real.smoothTransition.nonneg p.1) (sub_add_cancel _ _)
  have hG_V : ∀ p : ℝ × ↥V, I.symm (G p) ∈ V := fun p ↦ by
    obtain ⟨z, hz, hIz⟩ := hG_mem p
    rw [← hIz, I.left_inv]
    exact hz
  let F : ℝ × ↥V → ↥V := fun p ↦ ⟨I.symm (G p), hG_V p⟩
  have hG_smooth : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞ G := by
    have hχ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × ↥V ↦ Real.smoothTransition p.1) :=
      Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
    have h1χ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × ↥V ↦ 1 - Real.smoothTransition p.1) :=
      (contDiff_const.sub Real.smoothTransition.contDiff).contMDiff.comp contMDiff_fst
    have hI : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞ (fun p : ℝ × ↥V ↦ I p.2.1) :=
      I.contMDiff.comp (contMDiff_subtype_val.comp contMDiff_snd)
    exact (h1χ.smul contMDiff_const).add (hχ.smul hI)
  have hF_smooth : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ F :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff V F).mp <|
      I.contMDiffOn_symm.comp_contMDiff hG_smooth fun p ↦ by
        obtain ⟨z, -, hIz⟩ := hG_mem p
        exact ⟨z, hIz⟩
  refine ⟨F, hF_smooth, fun y ↦ Subtype.ext ?_, fun y ↦ Subtype.ext ?_⟩
  · change I.symm ((1 - Real.smoothTransition 0) • I x₀.1 + Real.smoothTransition 0 • I y.1) = x₀.1
    simp [I.left_inv]
  · change I.symm ((1 - Real.smoothTransition 1) • I x₀.1 + Real.smoothTransition 1 • I y.1) = y.1
    simp [I.left_inv]

/-- Any manifold diffeomorphic to a relatively convex open subset of `H` satisfies the chain
quasi-isomorphism (with completely independent universes for `E`, `H`, and `M`). -/
theorem quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_of_diffeomorph_relativelyConvex
    {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
    {M : Type w} [TopologicalSpace M] [ChartedSpace H M]
    {V : Opens H} (hV : Convex ℝ (I '' (V : Set H))) (e : M ≃ₘ⟮I, I⟯ ↥V) :
    QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R) := by
  by_cases hne : Nonempty M
  · obtain ⟨x₀⟩ := hne
    obtain ⟨FV, hFV, hFV₀, hFV₁⟩ := exists_smooth_contraction_of_relativelyConvex hV (e x₀)
    let F : ℝ × M → M := fun p ↦ e.symm (FV (p.1, e p.2))
    have hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ F :=
      e.symm.contMDiff.comp (hFV.comp (contMDiff_fst.prodMk (e.contMDiff.comp contMDiff_snd)))
    exact quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_of_smoothContractible R x₀ F hF
      (fun x ↦ by simp [F, hFV₀]) (fun x ↦ by simp [F, hFV₁])
  · have : IsEmpty M := not_nonempty_iff.mp hne
    exact quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_of_isEmpty R I M

/-- Any manifold diffeomorphic to a relatively convex open subset of `H` satisfies the cochain
quasi-isomorphism (with completely independent universes for `E`, `H`, and `M`). -/
theorem quasiIso_cochainComplexMap_smoothSingularSubcomplex_ι_of_diffeomorph_relativelyConvex
    {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (A : C)
    {M : Type w} [TopologicalSpace M] [ChartedSpace H M]
    {V : Opens H} (hV : Convex ℝ (I '' (V : Set H))) (e : M ≃ₘ⟮I, I⟯ ↥V) :
    QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := A)
      (smoothSingularSubcomplex I M).ι) := by
  by_cases hne : Nonempty M
  · obtain ⟨x₀⟩ := hne
    obtain ⟨FV, hFV, hFV₀, hFV₁⟩ := exists_smooth_contraction_of_relativelyConvex hV (e x₀)
    let F : ℝ × M → M := fun p ↦ e.symm (FV (p.1, e p.2))
    have hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ F :=
      e.symm.contMDiff.comp (hFV.comp (contMDiff_fst.prodMk (e.contMDiff.comp contMDiff_snd)))
    exact quasiIso_cochainComplexMap_smoothSingularSubcomplex_ι_of_smoothContractible R k A x₀ F hF
      (fun x ↦ by simp [F, hFV₀]) (fun x ↦ by simp [F, hFV₁])
  · have : IsEmpty M := not_nonempty_iff.mp hne
    exact quasiIso_cochainComplexMap_smoothSingularSubcomplex_ι_of_isEmpty R k A I M

end RelativelyConvex

section RelativelyConvexModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

/-- **Relatively convex base case (chains).** On any relatively convex open subset `V : Opens H`
of a model with corners `I : ModelWithCorners ℝ E H`, the smooth-to-singular chain inclusion is
a quasi-isomorphism. -/
theorem quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_of_relativelyConvex
    {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
    (V : Opens H) (hV : Convex ℝ (I '' (V : Set H))) :
    QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I ↥V).ι R) :=
  quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_of_diffeomorph_relativelyConvex R hV
    (Diffeomorph.refl I ↥V ∞)

/-- **Relatively convex base case (cochains).** On any relatively convex open subset `V : Opens H`
of a model with corners `I : ModelWithCorners ℝ E H`, the singular-to-smooth cochain restriction
is a quasi-isomorphism. -/
theorem quasiIso_cochainComplexMap_smoothSingularSubcomplex_ι_of_relativelyConvex
    {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (A : C)
    (V : Opens H) (hV : Convex ℝ (I '' (V : Set H))) :
    QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := A)
      (smoothSingularSubcomplex I ↥V).ι) :=
  quasiIso_cochainComplexMap_smoothSingularSubcomplex_ι_of_diffeomorph_relativelyConvex R k A hV
    (Diffeomorph.refl I ↥V ∞)

/-- Degree-`n` homology isomorphism on a relatively convex open subset of a model with corners. -/
theorem isIso_smoothSingularHomology_of_relativelyConvex
    {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
    (V : Opens H) (hV : Convex ℝ (I '' (V : Set H))) (n : ℕ) :
    IsIso (SSet.homologyMap (smoothSingularSubcomplex I ↥V).ι R n) := by
  have := quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_of_relativelyConvex I R V hV
  exact (quasiIsoAt_iff_isIso_homologyMap _ n).mp (QuasiIso.quasiIsoAt n)

/-- Degree-`n` cohomology isomorphism on a relatively convex open subset of a model with corners. -/
theorem isIso_smoothSingularCohomology_of_relativelyConvex
    {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (A : C)
    (V : Opens H) (hV : Convex ℝ (I '' (V : Set H))) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      (SSet.cochainComplexMap (R := R) (k := k) (M := A)
        (smoothSingularSubcomplex I ↥V).ι) n) := by
  have := quasiIso_cochainComplexMap_smoothSingularSubcomplex_ι_of_relativelyConvex I R k A V hV
  exact (quasiIsoAt_iff_isIso_homologyMap _ n).mp (QuasiIso.quasiIsoAt n)

end RelativelyConvexModel

/-! ### Pairwise-disjoint open covers: additivity of smooth singular chains and cochains -/

section DisjointUnion

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M]

/-- A continuous map from a connected space into `M` covered by pairwise-disjoint opens `U`
lands in a unique `U i`. -/
private lemma exists_range_subset_of_disjointUnion {X : Type*} [TopologicalSpace X]
    [ConnectedSpace X] {ι : Type*} (U : ι → Opens M) (hU : Pairwise (Disjoint on U))
    (htop : ⨆ i, U i = ⊤) (f : C(X, M)) : ∃ i, Set.range f ⊆ (U i : Set M) := by
  obtain ⟨x₀⟩ := ‹ConnectedSpace X›.toNonempty
  have hmem : f x₀ ∈ (⨆ i, U i : Opens M) := htop.symm ▸ trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hmem
  refine ⟨i, ?_⟩
  have hopen : IsOpen (f ⁻¹' (U i : Set M)) := (U i).isOpen.preimage f.continuous
  have hcompl : (f ⁻¹' (U i : Set M))ᶜ = ⋃ j, ⋃ (_ : j ≠ i), f ⁻¹' (U j : Set M) := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_preimage, SetLike.mem_coe, Set.mem_iUnion]
    constructor
    · intro hx
      have hmx : f x ∈ (⨆ j, U j : Opens M) := htop.symm ▸ trivial
      obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hmx
      exact ⟨j, fun hji ↦ hx (hji ▸ hj), hj⟩
    · rintro ⟨j, hji, hj⟩ hxi
      have hbot : f x ∈ (U j ⊓ U i : Opens M) := ⟨hj, hxi⟩
      rw [(hU hji).eq_bot] at hbot
      exact hbot
  have hclosed : IsClosed (f ⁻¹' (U i : Set M)) := by
    rw [← isOpen_compl_iff, hcompl]
    exact isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ (U j).isOpen.preimage f.continuous
  have huniv : f ⁻¹' (U i : Set M) = Set.univ :=
    (isClopen_iff.mp ⟨hclosed, hopen⟩).resolve_left
      (Set.nonempty_iff_ne_empty.mp ⟨x₀, hi⟩)
  rintro _ ⟨x, rfl⟩
  exact Set.mem_preimage.mp (huniv.symm ▸ Set.mem_univ x)

private lemma smoothSingularSubcomplexMap_subtypeVal_app_bijective {ι : Type w} (U : ι → Opens M)
    (hU : Pairwise (Disjoint on U)) (htop : ⨆ i, U i = ⊤) (n : SimplexCategoryᵒᵖ) :
    Function.Bijective (fun p : Σ i, (smoothSingularSubcomplex I ↥(U i) : SSet.{w}).obj n ↦
      (smoothSingularSubcomplexMap (I := I) (J := I) (Subtype.val : U p.1 → M)
        contMDiff_subtype_val).app n p.2) := by
  constructor
  · rintro ⟨i, σ⟩ ⟨j, τ⟩ h
    have hev : ∀ z, ((TopCat.of ↥(U i)).toSSetObjEquiv n σ.1 z : M) =
        ((TopCat.of ↥(U j)).toSSetObjEquiv n τ.1 z : M) := fun z ↦ by
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
        (smoothSingularSubcomplexMap_ι (I := I) (J := I) (M := ↥(U i)) (N := M)
          (φ := Subtype.val) contMDiff_subtype_val) n) σ
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app
        (smoothSingularSubcomplexMap_ι (I := I) (J := I) (M := ↥(U j)) (N := M)
          (φ := Subtype.val) contMDiff_subtype_val) n) τ
      have h12 : ((TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).app n
          σ.1) = ((TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).app n
          τ.1) := by
        calc _ = ((smoothSingularSubcomplexMap (I := I) (J := I) (Subtype.val : U i → M)
              contMDiff_subtype_val ≫ (smoothSingularSubcomplex I M).ι).app n σ) := h1.symm
          _ = ((smoothSingularSubcomplexMap (I := I) (J := I) (Subtype.val : U j → M)
              contMDiff_subtype_val ≫ (smoothSingularSubcomplex I M).ι).app n τ) :=
            congrArg ((smoothSingularSubcomplex I M).ι.app n) h
          _ = _ := h2
      have h3 := congrArg (fun s ↦ ((TopCat.of M).toSSetObjEquiv n s) z) h12
      exact h3
    have hij : i = j := by
      by_contra hne
      let z₀ : StdSimplex ℝ (Fin (n.unop.len + 1)) := StdSimplex.single 0
      have hi : ((TopCat.of ↥(U i)).toSSetObjEquiv n σ.1 z₀ : M) ∈ U i :=
        ((TopCat.of ↥(U i)).toSSetObjEquiv n σ.1 z₀).2
      have hj : ((TopCat.of ↥(U i)).toSSetObjEquiv n σ.1 z₀ : M) ∈ U j :=
        (hev z₀).symm ▸ ((TopCat.of ↥(U j)).toSSetObjEquiv n τ.1 z₀).2
      have hbot : ((TopCat.of ↥(U i)).toSSetObjEquiv n σ.1 z₀ : M) ∈ (U i ⊓ U j : Opens M) :=
        ⟨hi, hj⟩
      rw [(hU hne).eq_bot] at hbot
      exact hbot
    subst hij
    refine Sigma.ext rfl (heq_of_eq ?_)
    have : Mono (smoothSingularSubcomplexMap (I := I) (J := I) (Subtype.val : U i → M)
        contMDiff_subtype_val) :=
      mono_smoothSingularSubcomplexMap_of_injective contMDiff_subtype_val Subtype.val_injective
    have : Mono ((smoothSingularSubcomplexMap (I := I) (J := I) (Subtype.val : U i → M)
        contMDiff_subtype_val).app n) := inferInstance
    exact (CategoryTheory.mono_iff_injective _).mp this h
  · intro σ
    obtain ⟨i, hi⟩ := exists_range_subset_of_disjointUnion U hU htop
      ((TopCat.of M).toSSetObjEquiv n σ.1)
    exact ⟨⟨i, smoothToOpensCodRestrict (U i) σ hi⟩, smoothToOpensCodRestrict_coe (U i) σ hi⟩

private lemma toSSet_map_subtypeVal_app_bijective {ι : Type w} (U : ι → Opens M)
    (hU : Pairwise (Disjoint on U)) (htop : ⨆ i, U i = ⊤) (n : SimplexCategoryᵒᵖ) :
    Function.Bijective (fun p : Σ i, (TopCat.toSSet.obj (TopCat.of ↥(U i))).obj n ↦
      (TopCat.toSSet.map (TopCat.ofHom ⟨(Subtype.val : U p.1 → M), continuous_subtype_val⟩)).app n
        p.2) := by
  constructor
  · rintro ⟨i, σ⟩ ⟨j, τ⟩ h
    have hev : ∀ z, ((TopCat.of ↥(U i)).toSSetObjEquiv n σ z : M) =
        ((TopCat.of ↥(U j)).toSSetObjEquiv n τ z : M) := fun z ↦
      congrArg (fun s ↦ ((TopCat.of M).toSSetObjEquiv n s) z) h
    have hij : i = j := by
      by_contra hne
      let z₀ : StdSimplex ℝ (Fin (n.unop.len + 1)) := StdSimplex.single 0
      have hi : ((TopCat.of ↥(U i)).toSSetObjEquiv n σ z₀ : M) ∈ U i :=
        ((TopCat.of ↥(U i)).toSSetObjEquiv n σ z₀).2
      have hj : ((TopCat.of ↥(U i)).toSSetObjEquiv n σ z₀ : M) ∈ U j :=
        (hev z₀).symm ▸ ((TopCat.of ↥(U j)).toSSetObjEquiv n τ z₀).2
      have hbot : ((TopCat.of ↥(U i)).toSSetObjEquiv n σ z₀ : M) ∈ (U i ⊓ U j : Opens M) :=
        ⟨hi, hj⟩
      rw [(hU hne).eq_bot] at hbot
      exact hbot
    subst hij
    refine Sigma.ext rfl (heq_of_eq ?_)
    apply ((TopCat.of ↥(U i)).toSSetObjEquiv n).injective
    ext z
    exact hev z
  · intro σ
    obtain ⟨i, hi⟩ := exists_range_subset_of_disjointUnion U hU htop
      ((TopCat.of M).toSSetObjEquiv n σ)
    let fU : C(StdSimplex ℝ (Fin (n.unop.len + 1)), ↥(U i)) :=
      ⟨fun z ↦ ⟨((TopCat.of M).toSSetObjEquiv n σ) z, hi ⟨z, rfl⟩⟩,
        continuous_induced_rng.mpr ((TopCat.of M).toSSetObjEquiv n σ).continuous⟩
    refine ⟨⟨i, ((TopCat.of ↥(U i)).toSSetObjEquiv n).symm fU⟩, ?_⟩
    apply ((TopCat.of M).toSSetObjEquiv n).injective
    ext z
    change (fU z : M) = ((TopCat.of M).toSSetObjEquiv n σ) z
    rfl

/-- For a pairwise-disjoint open cover `U` of `M`, the smooth singular simplicial set of `M` is
the coproduct of the smooth singular simplicial sets of `U i`. -/
def isColimitCofanSmoothSingularSubcomplex {ι : Type w} (U : ι → Opens M)
    (hU : Pairwise (Disjoint on U)) (htop : ⨆ i, U i = ⊤) :
    IsColimit (Cofan.mk (smoothSingularSubcomplex I M : SSet.{w})
      (fun i ↦ smoothSingularSubcomplexMap (I := I) (J := I) (Subtype.val : U i → M)
        contMDiff_subtype_val) :
      Cofan fun i ↦ (smoothSingularSubcomplex I ↥(U i) : SSet.{w})) :=
  evaluationJointlyReflectsColimits _ fun n ↦
    ((isColimitMapCoconeCofanMkEquiv _ _ _).symm
      (((Cofan.nonempty_isColimit_iff_bijective_fromSigma _).2
        (smoothSingularSubcomplexMap_subtypeVal_app_bijective U hU htop n)).some))

/-- For a pairwise-disjoint open cover `U` of `M`, the singular simplicial set of `M` is the
coproduct of the singular simplicial sets of `U i`. -/
def isColimitCofanToSSetOpens {ι : Type w} (U : ι → Opens M)
    (hU : Pairwise (Disjoint on U)) (htop : ⨆ i, U i = ⊤) :
    IsColimit (Cofan.mk (TopCat.toSSet.obj (TopCat.of M))
      (fun i ↦ TopCat.toSSet.map (TopCat.ofHom ⟨(Subtype.val : U i → M), continuous_subtype_val⟩)) :
      Cofan fun i ↦ TopCat.toSSet.obj (TopCat.of ↥(U i))) :=
  evaluationJointlyReflectsColimits _ fun n ↦
    ((isColimitMapCoconeCofanMkEquiv _ _ _).symm
      (((Cofan.nonempty_isColimit_iff_bijective_fromSigma _).2
        (toSSet_map_subtypeVal_app_bijective U hU htop n)).some))

/-- **Additivity of smooth singular chains** for a pairwise-disjoint open cover. -/
def isColimitCofanSmoothSingularChainComplex {C : Type u} [Category.{v} C] [Preadditive C]
    [HasCoproducts.{w} C] (R : C) {ι : Type w} (U : ι → Opens M)
    (hU : Pairwise (Disjoint on U)) (htop : ⨆ i, U i = ⊤) :
    IsColimit (Cofan.mk ((smoothSingularSubcomplex I M : SSet.{w}).chainComplex R)
      (fun i ↦ SSet.chainComplexMap
        (smoothSingularSubcomplexMap (I := I) (J := I) (Subtype.val : U i → M)
          contMDiff_subtype_val) R) :
      Cofan fun i ↦ (smoothSingularSubcomplex I ↥(U i) : SSet.{w}).chainComplex R) :=
  isColimitCofanMkObjOfIsColimit ((SSet.chainComplexFunctor.{w} C).obj R) _ _
    (isColimitCofanSmoothSingularSubcomplex (I := I) U hU htop)

/-- **Additivity of smooth singular homology** for a pairwise-disjoint open cover when coproducts
indexed by `ι` are exact in `C`. -/
def isColimitCofanSmoothSingularHomology {C : Type u} [Category.{v} C] [Abelian C]
    [HasCoproducts.{w} C] (R : C) {ι : Type w} [HasExactColimitsOfShape (Discrete ι) C]
    (U : ι → Opens M) (hU : Pairwise (Disjoint on U)) (htop : ⨆ i, U i = ⊤) (n : ℕ) :
    IsColimit (Cofan.mk ((smoothSingularSubcomplex I M : SSet.{w}).homology R n)
      (fun i ↦ SSet.homologyMap
        (smoothSingularSubcomplexMap (I := I) (J := I) (Subtype.val : U i → M)
          contMDiff_subtype_val) R n) :
      Cofan fun i ↦ (smoothSingularSubcomplex I ↥(U i) : SSet.{w}).homology R n) :=
  isColimitCofanMkObjOfIsColimit (HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) n) _ _
    (isColimitCofanSmoothSingularChainComplex (I := I) R U hU htop)

/-- **Additivity of smooth singular cochains** for a pairwise-disjoint open cover. -/
def isLimitFanSmoothSingularCochainComplex {C : Type u} [Category.{v} C] [Abelian C]
    [HasCoproducts.{w} C] (R : C) (k : Type*) [Ring k] [Linear k C] (A : C)
    {ι : Type w} (U : ι → Opens M) (hU : Pairwise (Disjoint on U))
    (htop : ⨆ i, U i = ⊤) :
    IsLimit (Fan.mk (((smoothSingularSubcomplex I M : SSet.{w}).chainComplex R).linearYonedaObj
        k A)
      (fun i ↦ SSet.cochainComplexMap (R := R) (k := k) (M := A)
        (smoothSingularSubcomplexMap (I := I) (J := I) (Subtype.val : U i → M)
          contMDiff_subtype_val)) :
      Fan fun i ↦ ((smoothSingularSubcomplex I ↥(U i) : SSet.{w}).chainComplex R).linearYonedaObj
        k A) :=
  isLimitFanMkObjOfIsLimit (TauCeti.ChainComplex.linearYonedaFunctor (α := ℕ) k A) _ _
    (Cofan.IsColimit.op (isColimitCofanSmoothSingularChainComplex (I := I) R U hU htop))

/-- **Additivity of smooth singular cohomology** for a pairwise-disjoint open cover. -/
def isLimitFanSmoothSingularCohomology {C : Type u} [Category.{v} C] [Abelian C]
    [HasCoproducts.{w} C] (R : C) (k : Type*) [Ring k] [Linear k C] (A : C)
    {ι : Type w} [Small.{v} ι] (U : ι → Opens M) (hU : Pairwise (Disjoint on U))
    (htop : ⨆ i, U i = ⊤) (n : ℕ) :
    IsLimit (Fan.mk
      ((((smoothSingularSubcomplex I M : SSet.{w}).chainComplex R).linearYonedaObj
        k A).homology n)
      (fun i ↦ HomologicalComplex.homologyMap
        (SSet.cochainComplexMap (R := R) (k := k) (M := A)
          (smoothSingularSubcomplexMap (I := I) (J := I) (Subtype.val : U i → M)
            contMDiff_subtype_val)) n) :
      Fan fun i ↦ (((smoothSingularSubcomplex I ↥(U i) : SSet.{w}).chainComplex R).linearYonedaObj
        k A).homology n) :=
  have : HasLimitsOfShape (Discrete ι) (ModuleCat.{v} k) := ModuleCat.hasLimitsOfShape
  isLimitFanMkObjOfIsLimit
    (HomologicalComplex.homologyFunctor (ModuleCat.{v} k) (ComplexShape.up ℕ) n) _ _
    (isLimitFanSmoothSingularCochainComplex (I := I) R k A U hU htop)

/-- A morphism between the points of two colimit cofans whose legs are pointwise isomorphisms is an
isomorphism. -/
private lemma isIso_of_isColimit_cofan {D : Type*} [Category* D] {ι : Type*}
    {F G : ι → D} {cF : Cofan F} {cG : Cofan G} (hcF : IsColimit cF) (hcG : IsColimit cG)
    (φ : cF.pt ⟶ cG.pt) (α : ∀ i, F i ⟶ G i) [∀ i, IsIso (α i)]
    (hcomm : ∀ i, cF.inj i ≫ φ = α i ≫ cG.inj i) : IsIso φ := by
  let ψ : cG.pt ⟶ cF.pt := hcG.desc (Cofan.mk cF.pt fun i ↦ inv (α i) ≫ cF.inj i)
  have hfac (i : ι) : cG.inj i ≫ ψ = inv (α i) ≫ cF.inj i :=
    hcG.fac (Cofan.mk cF.pt fun i ↦ inv (α i) ≫ cF.inj i) ⟨i⟩
  refine ⟨ψ, ?_, ?_⟩
  · apply hcF.hom_ext
    rintro ⟨i⟩
    change cF.inj i ≫ (φ ≫ ψ) = cF.inj i ≫ 𝟙 cF.pt
    rw [← Category.assoc, hcomm i, Category.assoc, hfac i, IsIso.hom_inv_id_assoc, Category.comp_id]
  · apply hcG.hom_ext
    rintro ⟨i⟩
    change cG.inj i ≫ (ψ ≫ φ) = cG.inj i ≫ 𝟙 cG.pt
    rw [← Category.assoc, hfac i, Category.assoc, hcomm i, IsIso.inv_hom_id_assoc, Category.comp_id]

/-- A morphism between the points of two limit fans whose legs are pointwise isomorphisms is an
isomorphism. -/
private lemma isIso_of_isLimit_fan {D : Type*} [Category* D] {ι : Type*}
    {F G : ι → D} {cF : Fan F} {cG : Fan G} (hcF : IsLimit cF) (hcG : IsLimit cG)
    (φ : cF.pt ⟶ cG.pt) (α : ∀ i, F i ⟶ G i) [∀ i, IsIso (α i)]
    (hcomm : ∀ i, φ ≫ cG.proj i = cF.proj i ≫ α i) : IsIso φ := by
  let ψ : cG.pt ⟶ cF.pt := hcF.lift (Fan.mk cG.pt fun i ↦ cG.proj i ≫ inv (α i))
  have hfac (i : ι) : ψ ≫ cF.proj i = cG.proj i ≫ inv (α i) :=
    hcF.fac (Fan.mk cG.pt fun i ↦ cG.proj i ≫ inv (α i)) ⟨i⟩
  refine ⟨ψ, ?_, ?_⟩
  · apply hcF.hom_ext
    rintro ⟨i⟩
    change (φ ≫ ψ) ≫ cF.proj i = 𝟙 cF.pt ≫ cF.proj i
    rw [Category.assoc, hfac i, ← Category.assoc, hcomm i, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  · apply hcG.hom_ext
    rintro ⟨i⟩
    change (ψ ≫ φ) ≫ cG.proj i = 𝟙 cG.pt ≫ cG.proj i
    rw [Category.assoc, hcomm i, ← Category.assoc, hfac i, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id, Category.id_comp]

/-- **Disjoint-union closure (chains).** If the smooth-to-singular chain inclusion is a
quasi-isomorphism on each piece of a pairwise-disjoint open cover `U` of `M`, then it is a
quasi-isomorphism on `M`. -/
theorem quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_of_disjointUnion
    {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
    {ι : Type w} [HasExactColimitsOfShape (Discrete ι) C]
    (U : ι → Opens M) (hU : Pairwise (Disjoint on U)) (htop : ⨆ i, U i = ⊤)
    (hqi : ∀ i, QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I ↥(U i)).ι R)) :
    QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hcS := isColimitCofanSmoothSingularHomology (I := I) R U hU htop n
  have hcT : IsColimit (Cofan.mk ((TopCat.toSSet.obj (TopCat.of M)).homology R n)
      (fun i ↦ SSet.homologyMap
        (TopCat.toSSet.map (TopCat.ofHom ⟨(Subtype.val : U i → M), continuous_subtype_val⟩)) R n) :
      Cofan fun i ↦ (TopCat.toSSet.obj (TopCat.of ↥(U i))).homology R n) :=
    isColimitCofanMkObjOfIsColimit
      ((SSet.chainComplexFunctor.{w} C).obj R ⋙
        HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) n) _ _
      (isColimitCofanToSSetOpens U hU htop)
  have hIso (i : ι) : IsIso (SSet.homologyMap (smoothSingularSubcomplex I ↥(U i)).ι R n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ n).mp ((hqi i).quasiIsoAt n)
  exact isIso_of_isColimit_cofan hcS hcT
    (SSet.homologyMap (smoothSingularSubcomplex I M).ι R n)
    (fun i ↦ SSet.homologyMap (smoothSingularSubcomplex I ↥(U i)).ι R n) fun i ↦ by
      change SSet.homologyMap _ R n ≫ SSet.homologyMap _ R n =
        SSet.homologyMap _ R n ≫ SSet.homologyMap _ R n
      rw [← SSet.homologyMap_comp, ← SSet.homologyMap_comp, smoothSingularSubcomplexMap_ι]

/-- **Disjoint-union closure (cochains).** If the singular-to-smooth cochain restriction is a
quasi-isomorphism on each piece of a pairwise-disjoint open cover `U` of `M`, then it is a
quasi-isomorphism on `M`. -/
theorem quasiIso_cochainComplexMap_smoothSingularSubcomplex_ι_of_disjointUnion
    {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (A : C)
    {ι : Type w} [Small.{v} ι]
    (U : ι → Opens M) (hU : Pairwise (Disjoint on U)) (htop : ⨆ i, U i = ⊤)
    (hqi : ∀ i, QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := A)
      (smoothSingularSubcomplex I ↥(U i)).ι)) :
    QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := A)
      (smoothSingularSubcomplex I M).ι) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hcS := isLimitFanSmoothSingularCohomology (I := I) R k A U hU htop n
  have hlimC : IsLimit (Fan.mk ((TopCat.of M).singularCochainComplex R k A)
      (fun i ↦ SSet.cochainComplexMap (R := R) (k := k) (M := A)
        (TopCat.toSSet.map (TopCat.ofHom ⟨(Subtype.val : U i → M), continuous_subtype_val⟩))) :
      Fan fun i ↦ (TopCat.of ↥(U i)).singularCochainComplex R k A) :=
    isLimitFanMkObjOfIsLimit (TauCeti.ChainComplex.linearYonedaFunctor (α := ℕ) k A) _ _
      (Cofan.IsColimit.op (isColimitCofanMkObjOfIsColimit ((SSet.chainComplexFunctor.{w} C).obj R)
        _ _ (isColimitCofanToSSetOpens U hU htop)))
  have : HasLimitsOfShape (Discrete ι) (ModuleCat.{v} k) := ModuleCat.hasLimitsOfShape
  have hcT : IsLimit (Fan.mk ((TopCat.of M).singularCohomology R k A n)
      (fun i ↦ HomologicalComplex.homologyMap
        (SSet.cochainComplexMap (R := R) (k := k) (M := A)
          (TopCat.toSSet.map (TopCat.ofHom ⟨(Subtype.val : U i → M), continuous_subtype_val⟩)))
          n) :
      Fan fun i ↦ (TopCat.of ↥(U i)).singularCohomology R k A n) :=
    isLimitFanMkObjOfIsLimit
      (HomologicalComplex.homologyFunctor (ModuleCat.{v} k) (ComplexShape.up ℕ) n) _ _ hlimC
  have hIso (i : ι) : IsIso (HomologicalComplex.homologyMap
      (SSet.cochainComplexMap (R := R) (k := k) (M := A)
        (smoothSingularSubcomplex I ↥(U i)).ι) n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ n).mp ((hqi i).quasiIsoAt n)
  exact isIso_of_isLimit_fan hcT hcS
    (HomologicalComplex.homologyMap
      (SSet.cochainComplexMap (R := R) (k := k) (M := A) (smoothSingularSubcomplex I M).ι) n)
    (fun i ↦ HomologicalComplex.homologyMap
      (SSet.cochainComplexMap (R := R) (k := k) (M := A)
        (smoothSingularSubcomplex I ↥(U i)).ι) n) fun i ↦ by
      change HomologicalComplex.homologyMap
            (SSet.cochainComplexMap (R := R) (k := k) (M := A)
              (smoothSingularSubcomplex I M).ι) n ≫
          HomologicalComplex.homologyMap
            (SSet.cochainComplexMap (R := R) (k := k) (M := A)
              (smoothSingularSubcomplexMap (I := I) (J := I) (Subtype.val : U i → M)
                contMDiff_subtype_val)) n =
        HomologicalComplex.homologyMap
            (SSet.cochainComplexMap (R := R) (k := k) (M := A)
              (TopCat.toSSet.map (TopCat.ofHom
                ⟨(Subtype.val : U i → M), continuous_subtype_val⟩))) n ≫
          HomologicalComplex.homologyMap
            (SSet.cochainComplexMap (R := R) (k := k) (M := A)
              (smoothSingularSubcomplex I ↥(U i)).ι) n
      rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
        ← SSet.cochainComplexMap_comp, ← SSet.cochainComplexMap_comp,
        smoothSingularSubcomplexMap_ι]

end DisjointUnion

end Manifold.DeRham
