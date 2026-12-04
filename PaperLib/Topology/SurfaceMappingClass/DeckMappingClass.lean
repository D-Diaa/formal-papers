module

public import PaperLib.Topology.SurfaceMappingClass.Defs
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicRealization
public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.Topology.Homotopy.Isotopy.Basic

/-!
# Covering-Space and Deck-Group Bridge for Surface Mapping Class Groups

This file connects `Homeomorph.MappingClassGroup.toOutFundamentalGroup` with equivariant
homeomorphisms and equivariant ambient isotopies on the universal cover `ℍ` of the closed
oriented hyperbolic surface `HyperbolicSurface hg` (`g ≥ 2`).

## Main declarations

- **Transport of Dehn--Nielsen--Baer bijectivity** (`namespace Homeomorph.MappingClassGroup`):
  - `congr_homeomorphMulEquiv_toOutFundamentalGroup`,
    `bijective_toOutFundamentalGroup_iff_of_homeomorph`,
    `bijective_toOutFundamentalGroup_iff_of_pathConnected`
- **Universal-cover deck isomorphism** (`namespace TauCeti.UpperHalfPlane`):
  - `hyperbolicSurfaceProj`, `hyperbolicSurfaceBasepoint`,
    `hyperbolicSurfaceProj_isQuotientCoveringMap`, `hyperbolicSurfaceDeckMulEquiv`,
    `hyperbolicSurfaceDeckMulEquiv_symm_apply_eq_iff`,
    `hyperbolicSurfaceDeckMulEquiv_apply_eq_of_path`
- **Descending equivariant homeomorphisms (surjectivity / Nielsen realization)**:
  - `descendEquivariantHomeomorph`, `descendEquivariantHomeomorph_apply`,
    `fundamentalGroupAutOfPath_eq_congr_of_equivariant_lift`,
    `toOutFundamentalGroup_descendEquivariantHomeomorph`,
    `surjective_toOutFundamentalGroup_hyperbolicSurface_of_forall_exists_equivariant`
- **Lifting kernel elements and descending equivariant isotopies (injectivity / Baer isotopy)**:
  - `exists_equivariant_homeomorph_lift_of_hyperbolicSurface`,
    `exists_deckEquivariant_homeomorph_lift_of_toOutFundamentalGroup_eq_one`,
    `descendEquivariantAmbientIsotopy`, `descendEquivariantAmbientIsotopy_apply`,
    `mappingClassGroup_mk_eq_one_of_equivariant_ambientIsotopy`,
    `injective_toOutFundamentalGroup_hyperbolicSurface_of_forall_equivariant_isotopic`
-/

public section

noncomputable section

open Set Topology UpperHalfPlane
open scoped MatrixGroups unitInterval

/-! ### 1. Homeomorphism and Basepoint Invariance of `toOutFundamentalGroup` -/

namespace Homeomorph.MappingClassGroup

private lemma fundamentalGroupMulEquivOfPath_cast_symm_mapOfEq
    {Y : Type*} [TopologicalSpace Y] {x y y' : Y} (γ : Path x y) (hy : y' = y)
    (g : C(Y, Y)) (hg : g x = y') (p : FundamentalGroup Y x) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (γ.cast rfl hy).symm
      (FundamentalGroup.mapOfEq g hg p) =
    FundamentalGroup.fundamentalGroupMulEquivOfPath γ.symm
      (FundamentalGroup.mapOfEq g (hg.trans hy) p) := by
  subst hy; rfl

private lemma fundamentalGroupAutOfPath_homeoCongr
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (f : X ≃ₜ X) {x₀ : X} (γ : Path x₀ (f x₀)) :
    Homeomorph.fundamentalGroupAutOfPath (Homeomorph.homeoCongr e f)
        ((γ.map e.continuous).cast rfl (by simp)) =
      MulAut.congr (FundamentalGroup.homeomorphMulEquiv e x₀)
        (Homeomorph.fundamentalGroupAutOfPath f γ) := by
  let γ' : Path (e x₀) (Homeomorph.homeoCongr e f (e x₀)) :=
    (γ.map e.continuous).cast rfl (by simp)
  change Homeomorph.fundamentalGroupAutOfPath (Homeomorph.homeoCongr e f) γ' = _
  ext p : 1
  rw [Homeomorph.fundamentalGroupAutOfPath_apply, MulAut.congr_apply, MulEquiv.trans_apply,
    MulEquiv.trans_apply, Homeomorph.fundamentalGroupAutOfPath_apply]
  have h1 : FundamentalGroup.homeomorphMulEquiv e x₀
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm
        (FundamentalGroup.homeomorphMulEquiv f x₀
          ((FundamentalGroup.homeomorphMulEquiv e x₀).symm p))) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath (γ.symm.map e.continuous)
        (FundamentalGroup.map ⟨e, e.continuous⟩ (f x₀)
          (FundamentalGroup.homeomorphMulEquiv f x₀
            ((FundamentalGroup.homeomorphMulEquiv e x₀).symm p))) := by
    rw [FundamentalGroup.homeomorphMulEquiv_apply, FundamentalGroup.mapOfEq_rfl,
      ← FundamentalGroup.fundamentalGroupMulEquivOfPath_symm]
    exact FundamentalGroup.map_fundamentalGroupMulEquivOfPath ⟨e, e.continuous⟩ γ.symm _
  rw [h1]
  have hcomp : FundamentalGroup.map ⟨e, e.continuous⟩ (f x₀)
      (FundamentalGroup.homeomorphMulEquiv f x₀
        ((FundamentalGroup.homeomorphMulEquiv e x₀).symm p)) =
      FundamentalGroup.mapOfEq ⟨Homeomorph.homeoCongr e f, (Homeomorph.homeoCongr e f).continuous⟩
        (by simp) p := by
    rw [FundamentalGroup.homeomorphMulEquiv_apply, FundamentalGroup.homeomorphMulEquiv_symm_apply,
      show FundamentalGroup.map ⟨e, e.continuous⟩ (f x₀) =
        FundamentalGroup.mapOfEq ⟨e, e.continuous⟩ (rfl : e (f x₀) = e (f x₀)) from
        (FundamentalGroup.mapOfEq_rfl ⟨e, e.continuous⟩).symm,
      FundamentalGroup.mapOfEq_comp, FundamentalGroup.mapOfEq_comp]
    have hfun : (⟨e, e.continuous⟩ : C(X, Y)).comp
        ((⟨f, f.continuous⟩ : C(X, X)).comp ⟨e.symm, e.symm.continuous⟩) =
        ⟨Homeomorph.homeoCongr e f, (Homeomorph.homeoCongr e f).continuous⟩ := by
      ext y; simp [Homeomorph.homeoCongr_apply_apply]
    have hcast : ∀ (g₁ g₂ : C(Y, Y)) (_ : g₁ = g₂) (h₁ : g₁ (e x₀) = e (f x₀))
        (h₂ : g₂ (e x₀) = e (f x₀)),
        FundamentalGroup.mapOfEq g₁ h₁ p = FundamentalGroup.mapOfEq g₂ h₂ p := by
      rintro g₁ _ rfl _ _; rfl
    exact hcast _ _ hfun _ _
  rw [hcomp, FundamentalGroup.homeomorphMulEquiv_apply,
    ← FundamentalGroup.fundamentalGroupMulEquivOfPath_symm]
  exact fundamentalGroupMulEquivOfPath_cast_symm_mapOfEq (γ.map e.continuous) (by simp)
    ⟨Homeomorph.homeoCongr e f, (Homeomorph.homeoCongr e f).continuous⟩ rfl p

/-- Intertwining of `toOutFundamentalGroup` with homeomorphism transport `e : X ≃ₜ Y`. -/
theorem congr_homeomorphMulEquiv_toOutFundamentalGroup
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [PathConnectedSpace Y]
    (e : X ≃ₜ Y) (x₀ : X) (x : MappingClassGroup X) :
    MulAut.OutAut.congr (FundamentalGroup.homeomorphMulEquiv e x₀)
        (toOutFundamentalGroup x₀ x) =
      toOutFundamentalGroup (e x₀) (congr e x) := by
  obtain ⟨f, rfl⟩ := mk_surjective X x
  let γ := PathConnectedSpace.somePath x₀ (f x₀)
  rw [congr_mk, toOutFundamentalGroup_mk_eq_outAutMk f γ,
    toOutFundamentalGroup_mk_eq_outAutMk (Homeomorph.homeoCongr e f)
      ((γ.map e.continuous).cast rfl (by simp)),
    fundamentalGroupAutOfPath_homeoCongr e f γ, MulAut.outAutMk_apply, MulAut.outAutMk_apply,
    MulAut.OutAut.congr_mk]

/-- **Homeomorphism invariance of Dehn--Nielsen--Baer bijectivity**: `toOutFundamentalGroup x₀` is
bijective if and only if `toOutFundamentalGroup (e x₀)` is bijective along any `e : X ≃ₜ Y`. -/
theorem bijective_toOutFundamentalGroup_iff_of_homeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [PathConnectedSpace Y]
    (e : X ≃ₜ Y) (x₀ : X) :
    Function.Bijective (toOutFundamentalGroup x₀) ↔
      Function.Bijective (toOutFundamentalGroup (e x₀)) := by
  let ψ := MulAut.OutAut.congr (FundamentalGroup.homeomorphMulEquiv e x₀)
  have hcomp : (ψ : _ → _) ∘ toOutFundamentalGroup x₀ = toOutFundamentalGroup (e x₀) ∘ congr e :=
    funext (congr_homeomorphMulEquiv_toOutFundamentalGroup e x₀)
  rw [← Function.Bijective.of_comp_iff' ψ.bijective (toOutFundamentalGroup x₀), hcomp,
    Function.Bijective.of_comp_iff _ (congr e).bijective]

/-- **Basepoint invariance of Dehn--Nielsen--Baer bijectivity**: on a path-connected space `X`,
bijectivity of `toOutFundamentalGroup x₀` does not depend on the choice of basepoint `x₀ : X`. -/
theorem bijective_toOutFundamentalGroup_iff_of_pathConnected
    {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] (x₀ x₁ : X) :
    Function.Bijective (toOutFundamentalGroup x₀) ↔
      Function.Bijective (toOutFundamentalGroup x₁) := by
  let ψ := MulAut.OutAut.congr
    (FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath x₀ x₁))
  have hcomp : (ψ : _ → _) ∘ toOutFundamentalGroup x₀ = toOutFundamentalGroup x₁ :=
    funext (congr_fundamentalGroupMulEquivOfPath_toOutFundamentalGroup _)
  rw [← hcomp]
  exact (Function.Bijective.of_comp_iff' ψ.bijective (toOutFundamentalGroup x₀)).symm

end Homeomorph.MappingClassGroup

/-! ### 2. Universal-Cover Deck Isomorphism for `HyperbolicSurface hg` -/

namespace TauCeti.UpperHalfPlane

private def upperHalfPlaneHomeomorphComplexAux : ℍ ≃ₜ ℂ where
  toFun z := ⟨z.re, Real.log z.im⟩
  invFun w := UpperHalfPlane.mk ⟨w.re, Real.exp w.im⟩ (Real.exp_pos w.im)
  left_inv z := UpperHalfPlane.ext (Complex.ext rfl (Real.exp_log z.im_pos))
  right_inv w := Complex.ext rfl (Real.log_exp w.im)
  continuous_toFun :=
    Complex.equivRealProdCLM.symm.continuous.comp
      ((Complex.continuous_re.comp UpperHalfPlane.continuous_coe).prodMk
        (continuous_iff_continuousAt.2 fun z ↦ (Real.continuousAt_log z.im_pos.ne').comp
          (Complex.continuous_im.comp UpperHalfPlane.continuous_coe).continuousAt))
  continuous_invFun := UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff.2
    (Complex.equivRealProdCLM.symm.continuous.comp
      (Complex.continuous_re.prodMk (Real.continuous_exp.comp Complex.continuous_im)))

private lemma simplyConnectedSpace_upperHalfPlaneAux : SimplyConnectedSpace ℍ :=
  upperHalfPlaneHomeomorphComplexAux.toHomotopyEquiv.simplyConnectedSpace_iff.2 inferInstance

private lemma pathConnectedSpace_upperHalfPlaneAux : PathConnectedSpace ℍ :=
  upperHalfPlaneHomeomorphComplexAux.symm.surjective.pathConnectedSpace
    upperHalfPlaneHomeomorphComplexAux.symm.continuous

private lemma locallyPathConnectedSpace_upperHalfPlaneAux : LocallyPathConnectedSpace ℍ :=
  ChartedSpace.locallyPathConnectedSpace ℂ ℍ

/-- The universal covering projection `ℍ → HyperbolicSurface hg`. -/
abbrev hyperbolicSurfaceProj {g : ℕ} (hg : 2 ≤ g) : ℍ → HyperbolicSurface hg :=
  Quotient.mk (MulAction.orbitRel (hyperbolicSurfaceGroup hg) ℍ)

/-- The canonical basepoint `hyperbolicSurfaceProj hg UpperHalfPlane.I` on `HyperbolicSurface hg`.
-/
abbrev hyperbolicSurfaceBasepoint {g : ℕ} (hg : 2 ≤ g) : HyperbolicSurface hg :=
  hyperbolicSurfaceProj hg UpperHalfPlane.I

/-- The projection `ℍ → HyperbolicSurface hg` is a quotient covering map with deck group
`hyperbolicSurfaceGroup hg`. -/
theorem hyperbolicSurfaceProj_isQuotientCoveringMap {g : ℕ} (hg : 2 ≤ g) :
    IsQuotientCoveringMap (hyperbolicSurfaceProj hg) (hyperbolicSurfaceGroup hg) :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

private def mulOppositeInvMulEquiv (G : Type*) [Group G] : Gᵐᵒᵖ ≃* G where
  toFun a := a.unop⁻¹
  invFun a := MulOpposite.op a⁻¹
  left_inv a := by simp
  right_inv a := by simp
  map_mul' a b := by simp [mul_inv_rev]

/-- Canonical deck-group isomorphism between `hyperbolicSurfaceGroup hg` and
`FundamentalGroup (HyperbolicSurface hg) (hyperbolicSurfaceBasepoint hg)` sending `γ` to the loop
obtained by projecting any path in `ℍ` from `I` to `γ⁻¹ • I`. -/
def hyperbolicSurfaceDeckMulEquiv {g : ℕ} (hg : 2 ≤ g) :
    hyperbolicSurfaceGroup hg ≃*
      FundamentalGroup (HyperbolicSurface hg) (hyperbolicSurfaceBasepoint hg) :=
  have := simplyConnectedSpace_upperHalfPlaneAux
  (mulOppositeInvMulEquiv (hyperbolicSurfaceGroup hg)).symm.trans
    ((hyperbolicSurfaceProj_isQuotientCoveringMap hg).fundamentalGroupEquiv
      ⟨UpperHalfPlane.I, rfl⟩).symm

/-- Characterization of `(hyperbolicSurfaceDeckMulEquiv hg).symm` via covering monodromy:
`α` maps to `γ` iff lifting `α` from `I` terminates at `γ⁻¹ • I`. -/
theorem hyperbolicSurfaceDeckMulEquiv_symm_apply_eq_iff {g : ℕ} (hg : 2 ≤ g)
    (α : FundamentalGroup (HyperbolicSurface hg) (hyperbolicSurfaceBasepoint hg))
    (γ : hyperbolicSurfaceGroup hg) :
    (hyperbolicSurfaceDeckMulEquiv hg).symm α = γ ↔
      γ⁻¹ • UpperHalfPlane.I =
        ((hyperbolicSurfaceProj_isQuotientCoveringMap hg).isCoveringMap.monodromy α.asHom
          ⟨UpperHalfPlane.I, rfl⟩ : ℍ) := by
  have := simplyConnectedSpace_upperHalfPlaneAux
  let hqc := hyperbolicSurfaceProj_isQuotientCoveringMap hg
  change (hqc.fundamentalGroupToMulOpposite ⟨UpperHalfPlane.I, rfl⟩ α).unop⁻¹ = γ ↔ _
  rw [inv_eq_iff_eq_inv]
  have hop : (hqc.fundamentalGroupToMulOpposite ⟨UpperHalfPlane.I, rfl⟩ α).unop = γ⁻¹ ↔
      hqc.fundamentalGroupToMulOpposite ⟨UpperHalfPlane.I, rfl⟩ α = MulOpposite.op γ⁻¹ :=
    ⟨fun h ↦ MulOpposite.unop_injective (by simpa using h),
      fun h ↦ by simpa using congrArg MulOpposite.unop h⟩
  rw [hop, hqc.fundamentalGroupToMulOpposite_apply_eq_iff]; rfl

/-- Applying `hyperbolicSurfaceDeckMulEquiv hg` to `γ` produces the loop obtained by projecting
any path in `ℍ` from `I` to `γ⁻¹ • I`. -/
theorem hyperbolicSurfaceDeckMulEquiv_apply_eq_of_path {g : ℕ} (hg : 2 ≤ g)
    (γ : hyperbolicSurfaceGroup hg) (pLift : Path UpperHalfPlane.I (γ⁻¹ • UpperHalfPlane.I)) :
    hyperbolicSurfaceDeckMulEquiv hg γ =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((pLift.map (hyperbolicSurfaceProj_isQuotientCoveringMap hg).continuous).cast rfl
          ((hyperbolicSurfaceProj_isQuotientCoveringMap hg).map_smul γ⁻¹).symm)) := by
  symm
  rw [← (hyperbolicSurfaceDeckMulEquiv hg).symm_apply_eq,
    hyperbolicSurfaceDeckMulEquiv_symm_apply_eq_iff]
  symm
  exact ((hyperbolicSurfaceProj_isQuotientCoveringMap hg).isCoveringMap.monodromy_eq_apply_one
    (Γ := pLift.toContinuousMap) rfl pLift.source).trans pLift.target

/-! ### 3. Descending Equivariant Homeomorphisms and Outer Automorphism Identification -/

/-- Descend a `φ`-equivariant homeomorphism `fLift : ℍ ≃ₜ ℍ` (satisfying
`fLift (γ • z) = (φ γ) • fLift z`) to a self-homeomorphism of `HyperbolicSurface hg`. -/
def descendEquivariantHomeomorph {g : ℕ} (hg : 2 ≤ g)
    (φ : MulAut (hyperbolicSurfaceGroup hg)) (fLift : ℍ ≃ₜ ℍ)
    (hφ : ∀ (γ : hyperbolicSurfaceGroup hg) (z : ℍ), fLift (γ • z) = (φ γ) • fLift z) :
    HyperbolicSurface hg ≃ₜ HyperbolicSurface hg := by
  have hqc := hyperbolicSurfaceProj_isQuotientCoveringMap hg
  have hφ_symm : ∀ (γ : hyperbolicSurfaceGroup hg) (w : ℍ),
      fLift.symm (γ • w) = (φ.symm γ) • fLift.symm w := fun γ w ↦
    fLift.injective (by rw [fLift.apply_symm_apply, hφ, MulEquiv.apply_symm_apply,
      fLift.apply_symm_apply])
  refine
    { toFun := Quotient.lift (hyperbolicSurfaceProj hg ∘ fLift) fun _ z₂ ⟨γ, h⟩ ↦
        h ▸ Quotient.sound ⟨φ γ, (hφ γ z₂).symm⟩
      invFun := Quotient.lift (hyperbolicSurfaceProj hg ∘ fLift.symm) fun _ z₂ ⟨γ, h⟩ ↦
        h ▸ Quotient.sound ⟨φ.symm γ, (hφ_symm γ z₂).symm⟩
      left_inv := fun x ↦ by
        obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
        exact congrArg (hyperbolicSurfaceProj hg) (fLift.symm_apply_apply z)
      right_inv := fun x ↦ by
        obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
        exact congrArg (hyperbolicSurfaceProj hg) (fLift.apply_symm_apply z)
      continuous_toFun :=
        hqc.toIsQuotientMap.continuous_iff.mpr (hqc.continuous.comp fLift.continuous)
      continuous_invFun :=
        hqc.toIsQuotientMap.continuous_iff.mpr (hqc.continuous.comp fLift.symm.continuous) }

/-- Pointwise evaluation of `descendEquivariantHomeomorph` on projections from `ℍ`. -/
@[simp]
theorem descendEquivariantHomeomorph_apply {g : ℕ} (hg : 2 ≤ g)
    (φ : MulAut (hyperbolicSurfaceGroup hg)) (fLift : ℍ ≃ₜ ℍ)
    (hφ : ∀ (γ : hyperbolicSurfaceGroup hg) (z : ℍ), fLift (γ • z) = (φ γ) • fLift z) (z : ℍ) :
    descendEquivariantHomeomorph hg φ fLift hφ (hyperbolicSurfaceProj hg z) =
      hyperbolicSurfaceProj hg (fLift z) := by
  rw [descendEquivariantHomeomorph]; rfl

/-- **Deck-automorphism identification**: if `fLift : ℍ ≃ₜ ℍ` is a `φ`-equivariant lift of
`f : HyperbolicSurface hg ≃ₜ HyperbolicSurface hg` and `sigmaLift : Path I (fLift I)`, then
transporting `f_*` back along `q ∘ sigmaLift` agrees with `φ` conjugated by
`hyperbolicSurfaceDeckMulEquiv hg`. -/
theorem fundamentalGroupAutOfPath_eq_congr_of_equivariant_lift {g : ℕ} (hg : 2 ≤ g)
    (φ : MulAut (hyperbolicSurfaceGroup hg))
    (f : HyperbolicSurface hg ≃ₜ HyperbolicSurface hg) (fLift : ℍ ≃ₜ ℍ)
    (hlift : ∀ z : ℍ, hyperbolicSurfaceProj hg (fLift z) = f (hyperbolicSurfaceProj hg z))
    (hφ : ∀ (γ : hyperbolicSurfaceGroup hg) (z : ℍ), fLift (γ • z) = (φ γ) • fLift z)
    (sigmaLift : Path UpperHalfPlane.I (fLift UpperHalfPlane.I)) :
    Homeomorph.fundamentalGroupAutOfPath f
        ((sigmaLift.map (hyperbolicSurfaceProj_isQuotientCoveringMap hg).continuous).cast rfl
          (hlift UpperHalfPlane.I).symm) =
      MulAut.congr (hyperbolicSurfaceDeckMulEquiv hg) φ := by
  have := pathConnectedSpace_upperHalfPlaneAux
  have hqc := hyperbolicSurfaceProj_isQuotientCoveringMap hg
  set x₀ := hyperbolicSurfaceBasepoint hg
  set e₀ : hyperbolicSurfaceProj hg ⁻¹' {x₀} := ⟨UpperHalfPlane.I, rfl⟩
  set e₁ : hyperbolicSurfaceProj hg ⁻¹' {f x₀} := ⟨fLift UpperHalfPlane.I, hlift UpperHalfPlane.I⟩
  set pathSigma : Path x₀ (f x₀) :=
    (sigmaLift.map hqc.continuous).cast rfl (hlift UpperHalfPlane.I).symm
  apply MulEquiv.ext; intro α
  obtain ⟨γ, rfl⟩ := (hyperbolicSurfaceDeckMulEquiv hg).surjective α
  rw [MulAut.congr_apply, MulEquiv.trans_apply, MulEquiv.trans_apply, MulEquiv.symm_apply_apply,
    ← (hyperbolicSurfaceDeckMulEquiv hg).symm_apply_eq,
    hyperbolicSurfaceDeckMulEquiv_symm_apply_eq_iff]
  set pLift := PathConnectedSpace.somePath UpperHalfPlane.I (γ⁻¹ • UpperHalfPlane.I)
  set p : Path x₀ x₀ := (pLift.map hqc.continuous).cast rfl (hqc.map_smul γ⁻¹).symm
  rw [hyperbolicSurfaceDeckMulEquiv_apply_eq_of_path hg γ pLift,
    Homeomorph.fundamentalGroupAutOfPath_apply,
    ← FundamentalGroup.fundamentalGroupMulEquivOfPath_symm,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_apply]
  have hmap_p :
      (FundamentalGroup.homeomorphMulEquiv f x₀ (FundamentalGroup.fromPath (.mk p))).asHom =
        Path.Homotopic.Quotient.mk (p.map f.continuous) := by
    rw [FundamentalGroup.homeomorphMulEquiv_apply, FundamentalGroup.mapOfEq_rfl]
    exact Path.Homotopic.Quotient.mk_map p ⟨f, f.continuous⟩
  rw [hmap_p]
  have hstep1 : hqc.isCoveringMap.monodromy (.mk pathSigma) e₀ = e₁ := Subtype.ext <|
    (hqc.isCoveringMap.monodromy_eq_apply_one (Γ := sigmaLift.toContinuousMap) rfl
      sigmaLift.source).trans sigmaLift.target
  have hstep2 :
      hqc.isCoveringMap.monodromy (.mk (p.map f.continuous)) e₁ =
        hqc.toPermFiber (f x₀) (φ γ)⁻¹ e₁ := Subtype.ext <|
    (hqc.isCoveringMap.monodromy_eq_apply_one (γ := p.map f.continuous)
      (Γ := (pLift.map fLift.continuous).toContinuousMap)
      (funext fun t ↦ hlift (pLift t))
      (by change fLift (pLift 0) = fLift UpperHalfPlane.I; rw [pLift.source])).trans
      (by change fLift (pLift 1) = (φ γ)⁻¹ • fLift UpperHalfPlane.I; rw [pLift.target, hφ, map_inv])
  have hstep3 : hqc.isCoveringMap.monodromy (.mk pathSigma.symm) e₁ = e₀ := Subtype.ext <|
    (hqc.isCoveringMap.monodromy_eq_apply_one (Γ := sigmaLift.symm.toContinuousMap)
      (funext fun _ ↦ rfl) sigmaLift.symm.source).trans sigmaLift.symm.target
  have hsigma_symm :
      (Path.Homotopic.Quotient.mk pathSigma.symm).symm = Path.Homotopic.Quotient.mk pathSigma := by
    rw [Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.symm_symm]
  change (φ γ)⁻¹ • UpperHalfPlane.I =
    (hqc.isCoveringMap.monodromy
      ((Path.Homotopic.Quotient.mk pathSigma.symm).symm.trans
        ((Path.Homotopic.Quotient.mk (p.map f.continuous)).trans
          (Path.Homotopic.Quotient.mk pathSigma.symm))) e₀ : ℍ)
  rw [hsigma_symm, hqc.isCoveringMap.monodromy_trans_apply, hstep1,
    hqc.isCoveringMap.monodromy_trans_apply, hstep2, hqc.monodromy_toPermFiber, hstep3]
  rfl

/-- **Outer automorphism of a descended equivariant homeomorphism**: `descendEquivariantHomeomorph`
realizes the outer automorphism class of `φ` transported along `hyperbolicSurfaceDeckMulEquiv hg`.
-/
theorem toOutFundamentalGroup_descendEquivariantHomeomorph {g : ℕ} (hg : 2 ≤ g)
    (φ : MulAut (hyperbolicSurfaceGroup hg)) (fLift : ℍ ≃ₜ ℍ)
    (hφ : ∀ (γ : hyperbolicSurfaceGroup hg) (z : ℍ), fLift (γ • z) = (φ γ) • fLift z) :
    Homeomorph.MappingClassGroup.toOutFundamentalGroup (hyperbolicSurfaceBasepoint hg)
        (Homeomorph.MappingClassGroup.mk (descendEquivariantHomeomorph hg φ fLift hφ)) =
      MulAut.OutAut.congr (hyperbolicSurfaceDeckMulEquiv hg)
        (MulAut.outAutMk (hyperbolicSurfaceGroup hg) φ) := by
  have := pathConnectedSpace_upperHalfPlaneAux
  let sigmaLift := PathConnectedSpace.somePath UpperHalfPlane.I (fLift UpperHalfPlane.I)
  rw [Homeomorph.MappingClassGroup.toOutFundamentalGroup_mk_eq_outAutMk
      (descendEquivariantHomeomorph hg φ fLift hφ)
      ((sigmaLift.map (hyperbolicSurfaceProj_isQuotientCoveringMap hg).continuous).cast rfl
        (descendEquivariantHomeomorph_apply hg φ fLift hφ UpperHalfPlane.I)),
    fundamentalGroupAutOfPath_eq_congr_of_equivariant_lift hg φ
      (descendEquivariantHomeomorph hg φ fLift hφ) fLift
      (fun z ↦ (descendEquivariantHomeomorph_apply hg φ fLift hφ z).symm) hφ sigmaLift,
    MulAut.outAutMk_apply, MulAut.outAutMk_apply, MulAut.OutAut.congr_mk]

/-- **Surjectivity criterion for `toOutFundamentalGroup` on `HyperbolicSurface hg`**: if every
automorphism `φ : MulAut (hyperbolicSurfaceGroup hg)` is realized by a `φ`-equivariant
homeomorphism `fLift : ℍ ≃ₜ ℍ`, then `toOutFundamentalGroup (hyperbolicSurfaceBasepoint hg)` is
surjective. -/
theorem surjective_toOutFundamentalGroup_hyperbolicSurface_of_forall_exists_equivariant
    {g : ℕ} (hg : 2 ≤ g)
    (h : ∀ φ : MulAut (hyperbolicSurfaceGroup hg),
      ∃ fLift : ℍ ≃ₜ ℍ,
        ∀ (γ : hyperbolicSurfaceGroup hg) (z : ℍ), fLift (γ • z) = (φ γ) • fLift z) :
    Function.Surjective
      (Homeomorph.MappingClassGroup.toOutFundamentalGroup (hyperbolicSurfaceBasepoint hg)) := by
  intro outα
  obtain ⟨outφ, rfl⟩ := (MulAut.OutAut.congr (hyperbolicSurfaceDeckMulEquiv hg)).surjective outα
  obtain ⟨φ, rfl⟩ := MulAut.outAutMk_surjective (hyperbolicSurfaceGroup hg) outφ
  obtain ⟨fLift, hφ⟩ := h φ
  exact ⟨Homeomorph.MappingClassGroup.mk (descendEquivariantHomeomorph hg φ fLift hφ),
    toOutFundamentalGroup_descendEquivariantHomeomorph hg φ fLift hφ⟩

/-! ### 4. Lifting Self-Homeomorphisms, Kernel Lifting, and Descending Equivariant Isotopies -/

/-- Every self-homeomorphism `f : HyperbolicSurface hg ≃ₜ HyperbolicSurface hg` lifts to a
homeomorphism `fLift : ℍ ≃ₜ ℍ` that is `φ`-equivariant for some
`φ : MulAut (hyperbolicSurfaceGroup hg)`. -/
theorem exists_equivariant_homeomorph_lift_of_hyperbolicSurface {g : ℕ} (hg : 2 ≤ g)
    (f : HyperbolicSurface hg ≃ₜ HyperbolicSurface hg) :
    ∃ (fLift : ℍ ≃ₜ ℍ) (φ : MulAut (hyperbolicSurfaceGroup hg)),
      (∀ z : ℍ, hyperbolicSurfaceProj hg (fLift z) = f (hyperbolicSurfaceProj hg z)) ∧
      (∀ (γ : hyperbolicSurfaceGroup hg) (z : ℍ), fLift (γ • z) = (φ γ) • fLift z) := by
  have := simplyConnectedSpace_upperHalfPlaneAux
  have := pathConnectedSpace_upperHalfPlaneAux
  have := locallyPathConnectedSpace_upperHalfPlaneAux
  have hconn : ConnectedSpace ℍ := pathConnectedSpace_upperHalfPlaneAux.connectedSpace
  have hqc := hyperbolicSurfaceProj_isQuotientCoveringMap hg
  have hq := hqc.isCoveringMap
  set q := hyperbolicSurfaceProj hg
  obtain ⟨z₀, hz₀⟩ := Quotient.mk_surjective (f (hyperbolicSurfaceBasepoint hg))
  change q z₀ = f (hyperbolicSurfaceBasepoint hg) at hz₀
  obtain ⟨F, ⟨hFI, hFq⟩, -⟩ := hq.existsUnique_continuousMap_lifts
    ⟨f ∘ q, f.continuous.comp hqc.continuous⟩ UpperHalfPlane.I z₀ hz₀
  have hFq' : ∀ z : ℍ, q (F z) = f (q z) := fun z ↦ congrFun hFq z
  obtain ⟨G, ⟨hGz₀, hGq⟩, -⟩ := hq.existsUnique_continuousMap_lifts
    ⟨f.symm ∘ q, f.symm.continuous.comp hqc.continuous⟩ z₀ UpperHalfPlane.I
    (by change q UpperHalfPlane.I = f.symm (q z₀); rw [hz₀, f.symm_apply_apply])
  have hGq' : ∀ z : ℍ, q (G z) = f.symm (q z) := fun z ↦ congrFun hGq z
  have hGF : ∀ z : ℍ, G (F z) = z := fun z ↦ congrFun (hq.eq_of_comp_eq
    (G.continuous.comp F.continuous) continuous_id
    (funext fun w ↦ by change q (G (F w)) = q w; rw [hGq', hFq', f.symm_apply_apply])
    (a := UpperHalfPlane.I) (by change G (F UpperHalfPlane.I) = _; rw [hFI, hGz₀]; rfl)) z
  have hFG : ∀ z : ℍ, F (G z) = z := fun z ↦ congrFun (hq.eq_of_comp_eq
    (F.continuous.comp G.continuous) continuous_id
    (funext fun w ↦ by change q (F (G w)) = q w; rw [hFq', hGq', f.apply_symm_apply])
    (a := z₀) (by change F (G z₀) = _; rw [hGz₀, hFI]; rfl)) z
  let fLift : ℍ ≃ₜ ℍ := ⟨⟨F, G, hGF, hFG⟩, F.continuous, G.continuous⟩
  have hex_conj : ∀ (k : ℍ ≃ₜ ℍ) (g' : HyperbolicSurface hg ≃ₜ HyperbolicSurface hg)
      (_ : ∀ z : ℍ, q (k z) = g' (q z)) (γ : hyperbolicSurfaceGroup hg),
      ∃ δ : hyperbolicSurfaceGroup hg, ∀ z : ℍ, k (γ • z) = δ • k z := fun k g' hg' γ ↦ by
    obtain ⟨δ, hδ⟩ := hqc.apply_eq_iff_mem_orbit.mp
      (by rw [hg', hqc.map_smul γ, ← hg'] : q (k (γ • UpperHalfPlane.I)) = q (k UpperHalfPlane.I))
    exact ⟨δ, fun z ↦ congrFun (hq.eq_of_comp_eq (k.continuous.comp (continuous_const_smul γ))
      ((continuous_const_smul δ).comp k.continuous)
      (funext fun w ↦ by change q (k (γ • w)) = q (δ • k w); rw [hg', hqc.map_smul, hqc.map_smul,
        hg']) (a := UpperHalfPlane.I) hδ.symm) z⟩
  let φf := fun γ ↦ (hex_conj fLift f hFq' γ).choose
  have hφf : ∀ (γ : hyperbolicSurfaceGroup hg) (z : ℍ), fLift (γ • z) = φf γ • fLift z :=
    fun γ ↦ (hex_conj fLift f hFq' γ).choose_spec
  let ψf := fun γ ↦ (hex_conj fLift.symm f.symm hGq' γ).choose
  have hψf : ∀ (γ : hyperbolicSurfaceGroup hg) (z : ℍ), fLift.symm (γ • z) = ψf γ • fLift.symm z :=
    fun γ ↦ (hex_conj fLift.symm f.symm hGq' γ).choose_spec
  refine ⟨fLift,
    { toFun := φf, invFun := ψf
      left_inv := fun γ ↦ IsCancelSMul.right_cancel _ _ UpperHalfPlane.I (by
        rw [← fLift.symm_apply_apply (γ • UpperHalfPlane.I), hφf, hψf, fLift.symm_apply_apply])
      right_inv := fun γ ↦ IsCancelSMul.right_cancel _ _ UpperHalfPlane.I (by
        rw [← fLift.apply_symm_apply (γ • UpperHalfPlane.I), hψf, hφf, fLift.apply_symm_apply])
      map_mul' := fun γ₁ γ₂ ↦ IsCancelSMul.right_cancel _ _ (fLift UpperHalfPlane.I) (by
        rw [← hφf, mul_smul, hφf, hφf, mul_smul]) },
    hFq', hφf⟩

/-- **Kernel lifting for `toOutFundamentalGroup`**: if a self-homeomorphism `f` of
`HyperbolicSurface hg` induces the trivial outer automorphism on `π₁(HyperbolicSurface hg)`, then
`f` lifts to a strictly `hyperbolicSurfaceGroup hg`-equivariant homeomorphism `fLift : ℍ ≃ₜ ℍ`. -/
theorem exists_deckEquivariant_homeomorph_lift_of_toOutFundamentalGroup_eq_one
    {g : ℕ} (hg : 2 ≤ g) (f : HyperbolicSurface hg ≃ₜ HyperbolicSurface hg)
    (hf : Homeomorph.MappingClassGroup.toOutFundamentalGroup (hyperbolicSurfaceBasepoint hg)
      (Homeomorph.MappingClassGroup.mk f) = 1) :
    ∃ fLift : ℍ ≃ₜ ℍ,
      (∀ z : ℍ, hyperbolicSurfaceProj hg (fLift z) = f (hyperbolicSurfaceProj hg z)) ∧
      (∀ (γ : hyperbolicSurfaceGroup hg) (z : ℍ), fLift (γ • z) = γ • fLift z) := by
  have := pathConnectedSpace_upperHalfPlaneAux
  have hqc := hyperbolicSurfaceProj_isQuotientCoveringMap hg
  obtain ⟨fLift₀, φ, hlift₀, hφ₀⟩ := exists_equivariant_homeomorph_lift_of_hyperbolicSurface hg f
  let sigmaLift := PathConnectedSpace.somePath UpperHalfPlane.I (fLift₀ UpperHalfPlane.I)
  have hout : MulAut.OutAut.congr (hyperbolicSurfaceDeckMulEquiv hg)
      (MulAut.outAutMk (hyperbolicSurfaceGroup hg) φ) = 1 := by
    rw [← hf, Homeomorph.MappingClassGroup.toOutFundamentalGroup_mk_eq_outAutMk f
        ((sigmaLift.map hqc.continuous).cast rfl (hlift₀ UpperHalfPlane.I).symm),
      fundamentalGroupAutOfPath_eq_congr_of_equivariant_lift hg φ f fLift₀ hlift₀ hφ₀ sigmaLift,
      MulAut.outAutMk_apply, MulAut.outAutMk_apply, MulAut.OutAut.congr_mk]
  have hinner : φ ∈ MulAut.innerAut (hyperbolicSurfaceGroup hg) := by
    rw [← MulAut.ker_outAutMk]
    exact (MulAut.OutAut.congr (hyperbolicSurfaceDeckMulEquiv hg)).injective
      (hout.trans (map_one _).symm)
  obtain ⟨δ, hδ⟩ := MulAut.mem_innerAut_iff.mp hinner
  refine ⟨fLift₀.trans (Homeomorph.smul δ⁻¹), fun z ↦ ?_, fun γ z ↦ ?_⟩
  · change hyperbolicSurfaceProj hg (δ⁻¹ • fLift₀ z) = f (hyperbolicSurfaceProj hg z)
    rw [hqc.map_smul δ⁻¹, hlift₀]
  · change δ⁻¹ • fLift₀ (γ • z) = γ • (δ⁻¹ • fLift₀ z)
    have hφγ : φ γ = δ * γ * δ⁻¹ := by
      simpa [MulAut.conj_apply] using (MulEquiv.congr_fun hδ γ).symm
    rw [hφ₀, hφγ, ← mul_smul, ← mul_smul]; congr 1; group

/-- Descend a `hyperbolicSurfaceGroup hg`-equivariant ambient isotopy
`PhiLift : TauCeti.AmbientIsotopy ℍ` to an ambient isotopy of `HyperbolicSurface hg`. -/
def descendEquivariantAmbientIsotopy {g : ℕ} (hg : 2 ≤ g)
    (PhiLift : TauCeti.AmbientIsotopy ℍ)
    (hPhi : ∀ (t : I) (γ : hyperbolicSurfaceGroup hg) (z : ℍ),
      PhiLift.toContinuousMap (t, γ • z) = γ • PhiLift.toContinuousMap (t, z)) :
    TauCeti.AmbientIsotopy (HyperbolicSurface hg) := by
  have hqc := hyperbolicSurfaceProj_isQuotientCoveringMap hg
  let q := hyperbolicSurfaceProj hg
  have hprod_quot : Topology.IsQuotientMap (Prod.map (id : I → I) q) :=
    ((IsOpenQuotientMap.mk Function.surjective_id continuous_id IsOpenMap.id).prodMap
      (IsOpenQuotientMap.mk Quotient.mk_surjective hqc.continuous
        hqc.isCoveringMap.isOpenMap)).isQuotientMap
  let fwdFun : I × HyperbolicSurface hg → HyperbolicSurface hg := fun p ↦
    Quotient.lift (fun z : ℍ ↦ q (PhiLift.toContinuousMap (p.1, z)))
      (fun _ z₂ h ↦ by obtain ⟨γ, rfl⟩ := h; exact Quotient.sound ⟨γ, (hPhi p.1 γ z₂).symm⟩) p.2
  have hfwd_cont : Continuous fwdFun :=
    hprod_quot.continuous_iff.mpr (hqc.continuous.comp PhiLift.continuous)
  let HLift : (I × ℍ) ≃ₜ (I × ℍ) := PhiLift.isHomeomorph_total.homeomorph _
  have hHLift : ∀ p : I × ℍ, HLift p = (p.1, PhiLift.toContinuousMap p) := PhiLift.totalMap_apply
  have hfst : ∀ t w, (HLift.symm (t, w)).1 = t := fun t w ↦ by
    have h := congrArg Prod.fst (HLift.apply_symm_apply (t, w)); rwa [hHLift] at h
  have hsnd : ∀ t w, PhiLift.toContinuousMap (t, (HLift.symm (t, w)).2) = w := fun t w ↦ by
    have h := congrArg Prod.snd (HLift.apply_symm_apply (t, w))
    rwa [hHLift, show HLift.symm (t, w) = ((HLift.symm (t, w)).1, (HLift.symm (t, w)).2) from rfl,
      hfst t w] at h
  have hPsi_eq : ∀ (t : I) (γ : hyperbolicSurfaceGroup hg) (w : ℍ),
      (HLift.symm (t, γ • w)).2 = γ • (HLift.symm (t, w)).2 := fun t γ w ↦ by
    have h1 : HLift (HLift.symm (t, γ • w)) = HLift (t, γ • (HLift.symm (t, w)).2) := by
      rw [HLift.apply_symm_apply, hHLift, hPhi, hsnd]
    exact congrArg Prod.snd (HLift.injective h1)
  let invFun : I × HyperbolicSurface hg → HyperbolicSurface hg := fun p ↦
    Quotient.lift (fun w : ℍ ↦ q (HLift.symm (p.1, w)).2)
      (fun _ w₂ h ↦ by obtain ⟨γ, rfl⟩ := h; exact Quotient.sound ⟨γ, (hPsi_eq p.1 γ w₂).symm⟩) p.2
  have hinv_cont : Continuous invFun :=
    hprod_quot.continuous_iff.mpr (hqc.continuous.comp (continuous_snd.comp HLift.symm.continuous))
  let totalH : (I × HyperbolicSurface hg) ≃ₜ (I × HyperbolicSurface hg) :=
    { toFun := fun p ↦ (p.1, fwdFun p)
      invFun := fun p ↦ (p.1, invFun p)
      left_inv := fun ⟨t, x⟩ ↦ by
        obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
        have h : HLift.symm (t, PhiLift.toContinuousMap (t, z)) = (t, z) := by
          rw [← hHLift (t, z), HLift.symm_apply_apply]
        exact Prod.ext rfl (congrArg q (congrArg Prod.snd h))
      right_inv := fun ⟨t, x⟩ ↦ by
        obtain ⟨w, rfl⟩ := Quotient.mk_surjective x
        exact Prod.ext rfl (congrArg q (hsnd t w))
      continuous_toFun := continuous_fst.prodMk hfwd_cont
      continuous_invFun := continuous_fst.prodMk hinv_cont }
  exact
    { toContinuousMap := ⟨fwdFun, hfwd_cont⟩
      isHomeomorph_total' := totalH.isHomeomorph
      map_zero_left' := fun x ↦ by
        obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
        exact congrArg q (PhiLift.map_zero_left z) }

/-- Pointwise evaluation of `descendEquivariantAmbientIsotopy` on projections from `ℍ`. -/
@[simp]
theorem descendEquivariantAmbientIsotopy_apply {g : ℕ} (hg : 2 ≤ g)
    (PhiLift : TauCeti.AmbientIsotopy ℍ)
    (hPhi : ∀ (t : I) (γ : hyperbolicSurfaceGroup hg) (z : ℍ),
      PhiLift.toContinuousMap (t, γ • z) = γ • PhiLift.toContinuousMap (t, z))
    (t : I) (z : ℍ) :
    (descendEquivariantAmbientIsotopy hg PhiLift hPhi).toContinuousMap
        (t, hyperbolicSurfaceProj hg z) =
      hyperbolicSurfaceProj hg (PhiLift.toContinuousMap (t, z)) := by
  rw [descendEquivariantAmbientIsotopy]; rfl

/-- **Descending an equivariant ambient isotopy**: if a self-homeomorphism `f` of
`HyperbolicSurface hg` lifts to `fLift : ℍ ≃ₜ ℍ` which is the time-`1` map of a
`hyperbolicSurfaceGroup hg`-equivariant ambient isotopy of `ℍ`, then
`Homeomorph.MappingClassGroup.mk f = 1`. -/
theorem mappingClassGroup_mk_eq_one_of_equivariant_ambientIsotopy {g : ℕ} (hg : 2 ≤ g)
    (f : HyperbolicSurface hg ≃ₜ HyperbolicSurface hg) (fLift : ℍ ≃ₜ ℍ)
    (hlift : ∀ z : ℍ, hyperbolicSurfaceProj hg (fLift z) = f (hyperbolicSurfaceProj hg z))
    (PhiLift : TauCeti.AmbientIsotopy ℍ) (hfinal : PhiLift.finalHomeomorph = fLift)
    (hPhi : ∀ (t : I) (γ : hyperbolicSurfaceGroup hg) (z : ℍ),
      PhiLift.toContinuousMap (t, γ • z) = γ • PhiLift.toContinuousMap (t, z)) :
    Homeomorph.MappingClassGroup.mk f = 1 := by
  rw [Homeomorph.MappingClassGroup.mk_eq_one_iff]
  refine ⟨descendEquivariantAmbientIsotopy hg PhiLift hPhi, ?_⟩
  ext x
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
  rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
    descendEquivariantAmbientIsotopy_apply, ← TauCeti.AmbientIsotopy.final_apply,
    ← TauCeti.AmbientIsotopy.finalHomeomorph_apply, hfinal, hlift]

/-- **Injectivity criterion for `toOutFundamentalGroup` on `HyperbolicSurface hg`**: if every
`hyperbolicSurfaceGroup hg`-equivariant homeomorphism `fLift : ℍ ≃ₜ ℍ` is the time-`1` map of a
`hyperbolicSurfaceGroup hg`-equivariant ambient isotopy of `ℍ`, then
`toOutFundamentalGroup (hyperbolicSurfaceBasepoint hg)` is injective. -/
theorem injective_toOutFundamentalGroup_hyperbolicSurface_of_forall_equivariant_isotopic
    {g : ℕ} (hg : 2 ≤ g)
    (h : ∀ fLift : ℍ ≃ₜ ℍ,
      (∀ (γ : hyperbolicSurfaceGroup hg) (z : ℍ), fLift (γ • z) = γ • fLift z) →
      ∃ PhiLift : TauCeti.AmbientIsotopy ℍ, PhiLift.finalHomeomorph = fLift ∧
        ∀ (t : I) (γ : hyperbolicSurfaceGroup hg) (z : ℍ),
          PhiLift.toContinuousMap (t, γ • z) = γ • PhiLift.toContinuousMap (t, z)) :
    Function.Injective
      (Homeomorph.MappingClassGroup.toOutFundamentalGroup (hyperbolicSurfaceBasepoint hg)) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨f, rfl⟩ := Homeomorph.MappingClassGroup.mk_surjective (HyperbolicSurface hg) x
  obtain ⟨fLift, hlift, hdeck⟩ :=
    exists_deckEquivariant_homeomorph_lift_of_toOutFundamentalGroup_eq_one hg f hx
  obtain ⟨PhiLift, hfinal, hPhi⟩ := h fLift hdeck
  exact mappingClassGroup_mk_eq_one_of_equivariant_ambientIsotopy hg f fLift hlift PhiLift hfinal
    hPhi

end TauCeti.UpperHalfPlane

end
