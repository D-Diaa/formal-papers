/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EtaleBaseChange
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivLerayHirsch

/-! # Equivariant Derived Pushforward Comparison and Truncated Leray–Hirsch Criterion
Following Grothendieck (*Tohoku Math. J.* **9**, 1957; SGA 4 IV–VII), Deligne (SGA 4½, 1977), and
Soulé (*Invent. Math.* **55**, 1979), we establish action- and module-forgetting acyclicity of
injective equivariant module sheaves, the derived pushforward comparison
`π_*^{eq} ⋙ U_B ≅ U_P ⋙ π_*^{ét}`, and the non-equivariant reduction theorem
`bijective_equivLerayHirschGraded_of_forget`.
All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
public noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.MonoidalCategory
  Functor.OplaxMonoidal CategoryTheory.Abelian CategoryTheory.Triangulated
  CategoryTheory.Pretriangulated Opposite AlgebraicGeometry Scheme TauCeti TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Scheme
  PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleSite
  PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleTopos
  PaperLib.NumberTheory.Iwasawa.SouleChernTower.EtaleYonedaCup
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.DerivedPlusAdj
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.AcyclicDerivedComp
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EtaleBaseChange
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivProjAction
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivTateRing
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivLerayHirsch
open scoped TensorProduct ZeroObject PaperLib
namespace PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivLeraySpec
universe u
attribute [local instance high] hasExt_smallEtaleAb
/-- Cached `HasExt` witness for equivariant `ZModULift n`-module sheaves. -/
theorem hasExt_equivModSheaf (H : Type u) [Group H] (X : Scheme.{u}) (ρ : H →* Aut X) (n : ℕ) :
    HasExt.{u} (EquivModSheaf H X ρ (ZModULift.{u} n)) := inferInstance
attribute [local instance high] hasExt_equivModSheaf

private abbrev ETop := @equivEtaleTopology
private abbrev Ab := AddCommGrpCat.{u}
private abbrev MMod (n : ℕ) := ModuleCat.{u} (ZModULift.{u} n)
private abbrev MSh (H : Type u) [Group H] (X : Scheme.{u}) (ρ : H →* Aut X) (n : ℕ) :=
  EquivModSheaf H X ρ (ZModULift.{u} n)
private abbrev S2P := @sheafToPresheaf
/-! ### 1. Action-Forgetting & Module-Forgetting Acyclicity and Derived Pushforward Comparison -/
section EquivForgetComparison
/-- Combined exact conservative forgetful functor from equivariant `ZModULift n`-module sheaves to
ordinary abelian small-étale sheaves on `X`. -/
@[expose] def equivModForgetAb (H : Type u) [Group H] (X : Scheme.{u}) (ρ : H →* Aut X)
    (n : ℕ) :
    EquivModSheaf H X ρ (ZModULift.{u} n) ⥤ Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  equivSheafForget H X ρ (ModuleCat.{u} (ZModULift.{u} n)) ⋙ forgetModSheaf X (ZModLift.{u} n)
instance additive_equivModForgetAb (H : Type u) [Group H] (X : Scheme.{u}) (ρ : H →* Aut X)
    (n : ℕ) : (equivModForgetAb H X ρ n).Additive := by
  dsimp only [equivModForgetAb]; infer_instance
instance preservesFiniteLimits_equivModForgetAb (H : Type u) [Group H] (X : Scheme.{u})
    (ρ : H →* Aut X) (n : ℕ) : PreservesFiniteLimits (equivModForgetAb H X ρ n) :=
  comp_preservesFiniteLimits _ _
instance preservesFiniteColimits_equivModForgetAb (H : Type u) [Group H] (X : Scheme.{u})
    (ρ : H →* Aut X) (n : ℕ) : PreservesFiniteColimits (equivModForgetAb H X ρ n) :=
  comp_preservesFiniteColimits _ _
instance reflectsIsomorphisms_equivModForgetAb (H : Type u) [Group H] (X : Scheme.{u})
    (ρ : H →* Aut X) (n : ℕ) : (equivModForgetAb H X ρ n).ReflectsIsomorphisms := by
  have : (forgetModSheaf X (ZModLift.{u} n)).ReflectsIsomorphisms := ⟨fun {F G} f _ ↦ by
    have _ : ∀ U : X.Etaleᵒᵖ, IsIso (f.hom.app U) := fun U ↦ by
      have : IsIso ((forget₂ (ModuleCat.{u} (ZModLift.{u} n)) Ab.{u}).map (f.hom.app U)) :=
        inferInstanceAs (IsIso (((S2P X.smallEtaleTopology Ab.{u}).map
          ((forgetModSheaf X (ZModLift.{u} n)).map f)).app U))
      exact isIso_of_reflects_iso (f.hom.app U) (forget₂ (ModuleCat.{u} (ZModLift.{u} n)) Ab.{u})
    have : IsIso ((S2P X.smallEtaleTopology (ModuleCat.{u} (ZModLift.{u} n))).map f) :=
      NatIso.isIso_of_isIso_app f.hom
    exact isIso_of_reflects_iso f (S2P X.smallEtaleTopology (ModuleCat.{u} (ZModLift.{u} n)))⟩
  dsimp only [equivModForgetAb]; infer_instance
private lemma preservesLimits_forget₂_mod_ab (Λ : Type u) [CommRing Λ] :
    PreservesLimitsOfSize.{u, u + 1} (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}) :=
  ⟨fun {J} _ ↦
    have : PreservesLimitsOfShape J
        (forget₂ (ModuleCat.{u} Λ) Ab.{u} ⋙ CategoryTheory.forget Ab.{u}) :=
      ((ModuleCat.adj.{u} Λ).rightAdjoint_preservesLimits).preservesLimitsOfShape
    preservesLimitsOfShape_of_reflects_of_preserves _ (CategoryTheory.forget AddCommGrpCat.{u})⟩
private def geomPtHom (X : Scheme.{u}) (x : X) :
    Spec (.of (SeparableClosure (X.residueField x))) ⟶ X :=
  (Scheme.SpecToEquivOfField (SeparableClosure (X.residueField x)) X).symm
    ⟨x, CommRingCat.ofHom (algebraMap (X.residueField x) _)⟩
private lemma equivForgetFiber_sigma_ext {H : Type u} [Group H] {X : Scheme.{u}} {ρ : H →* Aut X}
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) (U : X.Etale)
    {h₁ h₂ : H} (eh : h₁ = h₂)
    {q₁ : (Scheme.pointSmallEtale (s ≫ (ρ h₁).asIso.hom)).fiber.obj U}
    {q₂ : (Scheme.pointSmallEtale (s ≫ (ρ h₂).asIso.hom)).fiber.obj U}
    (hl : q₁.left = q₂.left) :
    (⟨h₁, q₁⟩ : Σ (h : H), (Scheme.pointSmallEtale (s ≫ (ρ h).asIso.hom)).fiber.obj U) =
      ⟨h₂, q₂⟩ := by
  subst eh; exact congrArg (Sigma.mk h₁) (Over.OverMorphism.ext hl)
private def equivForgetFiberCocone {H : Type u} [Group H] {X : Scheme.{u}} {ρ : H →* Aut X}
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) (U : X.Etale) :
    Cocone ((Functor.Elements.π (Scheme.pointSmallEtale s).fiber ⋙
        forgetActionFunctor H X ρ).op ⋙
      shrinkYoneda.{u}.obj ((forgetActionFunctor H X ρ).obj U)) :=
  let Φ₀ := Scheme.pointSmallEtale s
  let G := forgetActionFunctor H X ρ
  let p := Functor.Elements.π Φ₀.fiber ⋙ G
  let T := Σ (h : H), (Scheme.pointSmallEtale (s ≫ (ρ h).asIso.hom)).fiber.obj U
  let mkPt (W : Φ₀.fiber.Elements) (ψ : G.obj W.1 ⟶ G.obj U) : T :=
    ⟨ψ.groupElem, Over.homMk (W.2.left ≫ ψ.left) <|
      (Category.assoc W.2.left ψ.left U.hom).trans <|
        (congrArg (W.2.left ≫ ·) ψ.w.symm).trans <|
          (Category.assoc W.2.left W.1.hom (ρ ψ.groupElem).asIso.hom).symm.trans <|
            congrArg (· ≫ (ρ ψ.groupElem).asIso.hom) (Over.w W.2)⟩
  { pt := T
    ι :=
      { app := fun W ↦ TypeCat.ofHom fun ψ' ↦ mkPt W.unop (shrinkYonedaObjObjEquiv.{u} ψ')
        naturality := fun {W₁ W₂} f ↦ by
          ext ψ'
          obtain ⟨ψ, rfl⟩ := shrinkYonedaObjObjEquiv.{u}.symm.surjective ψ'
          have hψ : shrinkYonedaObjObjEquiv.{u}
              ((p.op ⋙ shrinkYoneda.{u}.obj (G.obj U)).map f
                (shrinkYonedaObjObjEquiv.{u}.symm ψ)) = p.map f.unop ≫ ψ := by
            change shrinkYonedaObjObjEquiv.{u}
              ((shrinkYoneda.{u}.obj (G.obj U)).map (p.map f.unop).op
                (shrinkYonedaObjObjEquiv.{u}.symm ψ)) = _
            rw [shrinkYoneda_obj_map_shrinkYonedaObjObjEquiv_symm.{u}, Equiv.apply_symm_apply]
            rfl
          have hψ₀ : shrinkYonedaObjObjEquiv.{u} (shrinkYonedaObjObjEquiv.{u}.symm ψ) = ψ :=
            Equiv.apply_symm_apply _ ψ
          have hMid : mkPt W₂.unop (p.map f.unop ≫ ψ) = mkPt W₁.unop ψ :=
            equivForgetFiber_sigma_ext s U (mul_one ψ.groupElem) <|
              (Category.assoc W₂.unop.2.left f.unop.1.left ψ.left).symm.trans
                (congrArg (· ≫ ψ.left) (congrArg Over.Hom.left f.unop.2))
          exact (congrArg (mkPt W₂.unop) hψ).trans <|
            hMid.trans (congrArg (mkPt W₁.unop) hψ₀).symm } }
private def equivForgetFiberEquivGen {H : Type u} [Group H] {X : Scheme.{u}} {ρ : H →* Aut X}
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) (U : X.Etale) :
    (((Scheme.pointSmallEtale s).map (forgetActionFunctor H X ρ) (ETop H X ρ)).fiber.obj
        ((forgetActionFunctor H X ρ).obj U)) ≃
      Σ (h : H), (Scheme.pointSmallEtale (s ≫ (ρ h).asIso.hom)).fiber.obj U := by
  let Φ₀ := Scheme.pointSmallEtale s; let G := forgetActionFunctor H X ρ
  let p := Functor.Elements.π Φ₀.fiber ⋙ G
  let T := Σ (h : H), (Scheme.pointSmallEtale (s ≫ (ρ h).asIso.hom)).fiber.obj U
  have hMulInv (h : H) : (ρ h⁻¹).asIso.hom ≫ (ρ h).asIso.hom = 𝟙 X := by
    rw [← Iso.trans_hom, ← Aut.mul_asIso, ← map_mul, mul_inv_cancel, map_one, Aut.one_asIso]
    rfl
  have hInvMul (h : H) : (ρ h).asIso.hom ≫ (ρ h⁻¹).asIso.hom = 𝟙 X := by
    rw [← Iso.trans_hom, ← Aut.mul_asIso, ← map_mul, inv_mul_cancel, map_one, Aut.one_asIso]
    rfl
  let c := equivForgetFiberCocone (H := H) (ρ := ρ) s U
  let toFun : (GrothendieckTopology.Point.ofIsCofiltered.fiber.{u} p).obj (G.obj U) → T :=
    colimit.desc _ c
  have hToMk : ∀ {W : Φ₀.fiber.Elements} (ψ : p.obj W ⟶ G.obj U),
      toFun (GrothendieckTopology.Point.ofIsCofiltered.fiberMk.{u} (p := p) ψ) =
        ⟨ψ.groupElem, Over.homMk (W.2.left ≫ ψ.left) <|
          (assoc W.2.left ψ.left U.hom).trans <| (congrArg (W.2.left ≫ ·) ψ.w.symm).trans <|
            (assoc W.2.left W.1.hom (ρ ψ.groupElem).asIso.hom).symm.trans <|
              congrArg (· ≫ (ρ ψ.groupElem).asIso.hom) (Over.w W.2)⟩ := fun {W} ψ ↦ by
    have h1 := ConcreteCategory.congr_hom
      (colimit.ι_desc c (op W)) (shrinkYonedaObjObjEquiv.{u}.symm ψ)
    exact h1.trans <| congrArg
      (fun φ : G.obj W.1 ⟶ G.obj U ↦ (⟨φ.groupElem, Over.homMk (W.2.left ≫ φ.left) (
        (assoc W.2.left φ.left U.hom).trans <| (congrArg (W.2.left ≫ ·) φ.w.symm).trans <|
          (assoc W.2.left W.1.hom (ρ φ.groupElem).asIso.hom).symm.trans <|
            congrArg (· ≫ (ρ φ.groupElem).asIso.hom) (Over.w W.2))⟩ : T))
      (Equiv.apply_symm_apply shrinkYonedaObjObjEquiv.{u} ψ)
  let mkInv (h : H) : G.obj (Etale.mk (U.hom ≫ (ρ h⁻¹).asIso.hom)) ⟶ G.obj U :=
    { groupElem := h, left := 𝟙 U.left
      w := (assoc U.hom (ρ h⁻¹).asIso.hom (ρ h).asIso.hom).trans <|
        (congrArg (U.hom ≫ ·) (hMulInv h)).trans <| (comp_id U.hom).trans (id_comp U.hom).symm }
  let invFun : T → (GrothendieckTopology.Point.ofIsCofiltered.fiber.{u} p).obj (G.obj U) :=
    fun ⟨h, q⟩ ↦
      let W : X.Etale := Etale.mk (U.hom ≫ (ρ h⁻¹).asIso.hom)
      let w : Φ₀.fiber.obj W := Over.homMk q.left <|
        (assoc q.left U.hom (ρ h⁻¹).asIso.hom).symm.trans <|
          (congrArg (· ≫ (ρ h⁻¹).asIso.hom) (Over.w q)).trans <|
            (assoc s (ρ h).asIso.hom (ρ h⁻¹).asIso.hom).trans <|
              (congrArg (s ≫ ·) (hInvMul h)).trans (comp_id s)
      GrothendieckTopology.Point.ofIsCofiltered.fiberMk.{u} (p := p)
        (U := Φ₀.fiber.elementsMk W w) (mkInv h)
  refine ⟨toFun, invFun, ?_, fun ⟨h, q⟩ ↦ by
      dsimp only [invFun]; rw [hToMk]; exact equivForgetFiber_sigma_ext s U rfl (comp_id q.left)⟩
  intro z
  obtain ⟨W, ψ, rfl⟩ :=
    GrothendieckTopology.Point.ofIsCofiltered.fiberMk_jointly_surjective.{u} (p := p) z
  rw [hToMk]
  let h := ψ.groupElem; let W' : X.Etale := Etale.mk (U.hom ≫ (ρ h⁻¹).asIso.hom)
  let f : W.1 ⟶ W' := mkEtaleHom X ψ.left <|
    (assoc ψ.left U.hom (ρ h⁻¹).asIso.hom).symm.trans <|
      (congrArg (· ≫ (ρ h⁻¹).asIso.hom) ψ.w.symm).trans <|
        (assoc W.1.hom (ρ h).asIso.hom (ρ h⁻¹).asIso.hom).trans <|
          (congrArg (W.1.hom ≫ ·) (hInvMul h)).trans (comp_id W.1.hom)
  let w' : Φ₀.fiber.obj W' := Over.homMk (W.2.left ≫ ψ.left) <|
    (assoc (W.2.left ≫ ψ.left) U.hom (ρ h⁻¹).asIso.hom).symm.trans <|
      (congrArg (· ≫ (ρ h⁻¹).asIso.hom) ((assoc W.2.left ψ.left U.hom).trans <|
        (congrArg (W.2.left ≫ ·) ψ.w.symm).trans <|
          (assoc W.2.left W.1.hom (ρ h).asIso.hom).symm.trans <|
            congrArg (· ≫ (ρ h).asIso.hom) (Over.w W.2))).trans <|
        (assoc s (ρ h).asIso.hom (ρ h⁻¹).asIso.hom).trans <|
          (congrArg (s ≫ ·) (hInvMul h)).trans (comp_id s)
  let g : W ⟶ Φ₀.fiber.elementsMk W' w' := Functor.Elements.homMk f (Over.OverMorphism.ext rfl)
  have hcomp : p.map g ≫ mkInv h = ψ :=
    EquivEtaleHom.hom_ext H X ρ (mul_one h) (comp_id ψ.left)
  exact (GrothendieckTopology.Point.ofIsCofiltered.fiberMk_map_comp.{u} (p := p) g
    (mkInv h)).symm.trans (by rw [hcomp])
private lemma equivForgetFiberEquivGen_fiberMk {H : Type u} [Group H] {X : Scheme.{u}}
    {ρ : H →* Aut X} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
    (U : X.Etale)
    {W : (Scheme.pointSmallEtale s).fiber.Elements}
    (ψ : (forgetActionFunctor H X ρ).obj W.1 ⟶ (forgetActionFunctor H X ρ).obj U) :
    equivForgetFiberEquivGen s U
        (GrothendieckTopology.Point.ofIsCofiltered.fiberMk.{u}
          (p := Functor.Elements.π (Scheme.pointSmallEtale s).fiber ⋙ forgetActionFunctor H X ρ)
          ψ) =
      ⟨ψ.groupElem, Over.homMk (W.2.left ≫ ψ.left) <|
        (Category.assoc W.2.left ψ.left U.hom).trans <|
          (congrArg (W.2.left ≫ ·) ψ.w.symm).trans <|
            (Category.assoc W.2.left W.1.hom (ρ ψ.groupElem).asIso.hom).symm.trans <|
              congrArg (· ≫ (ρ ψ.groupElem).asIso.hom) (Over.w W.2)⟩ := by
  dsimp only [equivForgetFiberEquivGen, Equiv.coe_fn_mk]
  have h1 := ConcreteCategory.congr_hom
    (colimit.ι_desc (equivForgetFiberCocone (H := H) (ρ := ρ) s U) (op W))
    (shrinkYonedaObjObjEquiv.{u}.symm ψ)
  exact h1.trans <| congrArg
    (fun φ : (forgetActionFunctor H X ρ).obj W.1 ⟶ (forgetActionFunctor H X ρ).obj U ↦
      (⟨φ.groupElem, Over.homMk (W.2.left ≫ φ.left) (
        (Category.assoc W.2.left φ.left U.hom).trans <|
          (congrArg (W.2.left ≫ ·) φ.w.symm).trans <|
            (Category.assoc W.2.left W.1.hom (ρ φ.groupElem).asIso.hom).symm.trans <|
              congrArg (· ≫ (ρ φ.groupElem).asIso.hom) (Over.w W.2))⟩ :
        Σ (h : H), (Scheme.pointSmallEtale (s ≫ (ρ h).asIso.hom)).fiber.obj U))
    (Equiv.apply_symm_apply shrinkYonedaObjObjEquiv.{u} ψ)
private lemma equivForgetFiberEquivGen_symm_naturality {H : Type u} [Group H] {X : Scheme.{u}}
    {ρ : H →* Aut X} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
    {U V : X.Etale} (ψ : U ⟶ V) (h : H)
    (u : (Scheme.pointSmallEtale (s ≫ (ρ h).asIso.hom)).fiber.obj U) :
    (equivForgetFiberEquivGen s V).symm ⟨h, (Scheme.pointSmallEtale _).fiber.map ψ u⟩ =
      ((Scheme.pointSmallEtale s).map (forgetActionFunctor H X ρ) (ETop H X ρ)).fiber.map
        ((forgetActionFunctor H X ρ).map ψ)
        ((equivForgetFiberEquivGen s U).symm ⟨h, u⟩) := by
  let Φ₀ := Scheme.pointSmallEtale s
  let GF := forgetActionFunctor H X ρ
  let pF := Functor.Elements.π Φ₀.fiber ⋙ GF
  apply (equivForgetFiberEquivGen s V).injective
  rw [Equiv.apply_symm_apply]
  dsimp only [equivForgetFiberEquivGen, Equiv.symm_mk, Equiv.coe_fn_mk]
  change _ = equivForgetFiberEquivGen s V
    ((GrothendieckTopology.Point.ofIsCofiltered.fiber.{u} pF).map (GF.map ψ)
      (GrothendieckTopology.Point.ofIsCofiltered.fiberMk.{u} (p := pF) _))
  rw [GrothendieckTopology.Point.ofIsCofiltered.fiber_map_fiberMk.{u},
    equivForgetFiberEquivGen_fiberMk]
  exact equivForgetFiber_sigma_ext s V (by change h = 1 * h; exact (one_mul h).symm)
    ((congrArg (u.left ≫ ·) (Category.id_comp ψ.left)).symm)
private def equivForgetFiberEquiv {H : Type u} [Group H] {X : Scheme.{u}} {ρ : H →* Aut X}
    (x : X) (U : X.Etale) :
    ((equivGeomPoint H X ρ x).fiber.obj ((forgetActionFunctor H X ρ).obj U)) ≃
      Σ (h : H), (Scheme.pointSmallEtale (geomPtHom X x ≫ (ρ h).asIso.hom)).fiber.obj U :=
  equivForgetFiberEquivGen (geomPtHom X x) U
private lemma equivForgetFiberEquiv_symm_naturality {H : Type u} [Group H] {X : Scheme.{u}}
    {ρ : H →* Aut X} (x : X) {U V : X.Etale} (ψ : U ⟶ V) (h : H)
    (u : (Scheme.pointSmallEtale (geomPtHom X x ≫ (ρ h).asIso.hom)).fiber.obj U) :
    (equivForgetFiberEquiv x V).symm ⟨h, (Scheme.pointSmallEtale _).fiber.map ψ u⟩ =
      (equivGeomPoint H X ρ x).fiber.map ((forgetActionFunctor H X ρ).map ψ)
        ((equivForgetFiberEquiv x U).symm ⟨h, u⟩) :=
  equivForgetFiberEquivGen_symm_naturality (geomPtHom X x) ψ h u
private lemma isZero_higherDirectImage_succ_skyscraper_pi {P B : Scheme.{u}} (π : P ⟶ B)
    {ι : Type u} (Φ : ι → GrothendieckTopology.Point.{u} P.smallEtaleTopology)
    (A : ι → AddCommGrpCat.{u}) (q : ℕ) :
    have : HasLimitsOfShape (Discrete ι) (Sheaf P.smallEtaleTopology AddCommGrpCat.{u}) :=
      have : HasLimitsOfShape (Discrete ι) AddCommGrpCat.{u} := AddCommGrpCat.hasLimitsOfShape
      have : HasLimitsOfShape (Discrete ι) (P.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) :=
        Limits.functorCategoryHasLimitsOfShape
      hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape
        (S2P P.smallEtaleTopology AddCommGrpCat.{u})
    IsZero (((π.smallEtaleHigherDirectImage (q + 1)).obj
      (∏ᶜ fun i : ι ↦ (Φ i).skyscraperSheaf (A := AddCommGrpCat.{u}) (A i)))) := by
  have _ : HasLimitsOfShape (Discrete ι) AddCommGrpCat.{u} := AddCommGrpCat.hasLimitsOfShape
  have _ : HasLimitsOfShape (Discrete ι) (P.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) :=
    Limits.functorCategoryHasLimitsOfShape
  have _ : HasLimitsOfShape (Discrete ι) (Sheaf P.smallEtaleTopology AddCommGrpCat.{u}) :=
    hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape
      (S2P P.smallEtaleTopology AddCommGrpCat.{u})
  let JP := P.smallEtaleTopology; let JB := B.smallEtaleTopology
  let pf := π.smallEtalePushforward AddCommGrpCat.{u}
  let D i : Ab.{u} := AddCommGrpCat.of (CharacterModule (A i) → ULift.{u} (AddCircle (1 : ℚ)))
  let j i : A i ⟶ D i := AddCommGrpCat.ofHom ⟨⟨fun a c ↦ ULift.up (c a), funext fun c ↦
    congrArg ULift.up (map_zero c)⟩, fun a b ↦ funext fun c ↦
      congrArg ULift.up (map_add c a b)⟩
  have hj i : Mono (j i) := (AddCommGrpCat.mono_iff_injective (j i)).mpr <|
    (injective_iff_map_eq_zero _).mpr fun _ h0 ↦
      CharacterModule.eq_zero_of_character_apply fun c ↦ congrArg ULift.down (congrFun h0 c)
  let Q i := cokernel (j i); let p i := cokernel.π (j i)
  have hQ i : Injective (Q i) :=
    have hs := (AddCommGrpCat.epi_iff_surjective (p i)).mp inferInstance
    have : DivisibleBy (Q i) ℤ := ⟨fun x m ↦
        (p i).hom (DivisibleBy.div (Classical.choose (hs x)) m),
      fun _ ↦ by rw [DivisibleBy.div_zero, map_zero], fun {m} x hm ↦ by
        rw [← map_zsmul, DivisibleBy.div_cancel _ hm, Classical.choose_spec (hs x)]⟩
    AddCommGrpCat.injective_of_divisible (Q i)
  have hD i : Injective (D i) := AddCommGrpCat.injective_of_divisible _
  let PA := ∏ᶜ fun i : ι ↦ (Φ i).skyscraperSheaf (A := Ab.{u}) (A i)
  let PD := ∏ᶜ fun i : ι ↦ (Φ i).skyscraperSheaf (A := Ab.{u}) (D i)
  let PQ := ∏ᶜ fun i : ι ↦ (Φ i).skyscraperSheaf (A := Ab.{u}) (Q i)
  let fP : PA ⟶ PD := Limits.Pi.map fun i ↦ (Φ i).skyscraperSheafFunctor.map (j i)
  let gP : PD ⟶ PQ := Limits.Pi.map fun i ↦ (Φ i).skyscraperSheafFunctor.map (p i)
  have hfgP : fP ≫ gP = 0 := Pi.hom_ext _ _ fun i ↦ by
    rw [assoc, Pi.map_π, Pi.map_π_assoc, ← Functor.map_comp, cokernel.condition,
      Functor.map_zero, comp_zero, zero_comp]
  have hInjPi : ∀ (B' : ι → Sheaf JP Ab.{u}) [∀ i, Injective (B' i)],
      Injective (∏ᶜ B') := fun B' _ ↦ ⟨fun {_ _} f g _ ↦
        ⟨Pi.lift fun i ↦ Injective.factorThru (f ≫ Pi.π B' i) g,
          Pi.hom_ext _ _ fun _ ↦ by simp⟩⟩
  have _ i : Injective ((Φ i).skyscraperSheaf (A := Ab.{u}) (D i)) :=
    Injective.injective_of_adjoint ((Φ i).skyscraperSheafAdjunction (A := Ab.{u})) (D i)
  have _ i : Injective ((Φ i).skyscraperSheaf (A := Ab.{u}) (Q i)) :=
    Injective.injective_of_adjoint ((Φ i).skyscraperSheafAdjunction (A := Ab.{u})) (Q i)
  have hPD : Injective PD := hInjPi _
  have hPQ : Injective PQ := hInjPi _
  have hSE_eval : ∀ (W : P.Etaleᵒᵖ), (ShortComplex.mk (fP.hom.app W) (gP.hom.app W)
      (by
        rw [← NatTrans.comp_app, show fP.hom ≫ gP.hom = (fP ≫ gP).hom from rfl, hfgP]
        rfl)).ShortExact := by
    intro W
    let Fe := S2P JP Ab.{u} ⋙ (evaluation _ Ab.{u}).obj W
    let pI (B' : ι → Ab.{u}) := PreservesProduct.iso Fe fun i ↦ (Φ i).skyscraperSheaf (B' i)
    have hsq {B₁ B₂ : ι → Ab.{u}} (k : ∀ i, B₁ i ⟶ B₂ i) :
        (pI B₁).hom ≫ Limits.Pi.map (fun i ↦ Fe.map (((Φ i).skyscraperSheafFunctor
          (A := Ab.{u})).map (k i))) =
          Fe.map (Limits.Pi.map fun i ↦ ((Φ i).skyscraperSheafFunctor).map (k i)) ≫
          (pI B₂).hom := Pi.hom_ext _ _ fun i ↦ by
      rw [assoc, Limits.Pi.map_π, ← assoc, PreservesProduct.iso_hom, piComparison_comp_π, assoc,
        PreservesProduct.iso_hom, piComparison_comp_π, ← Fe.map_comp]
      change _ = Fe.map (Limits.Pi.map fun l ↦ ((Φ l).skyscraperSheafFunctor (A := Ab.{u})).map
          (k l)) ≫ Fe.map (Pi.π (fun l ↦ (Φ l).skyscraperSheaf (B₂ l)) i)
      rw [← Fe.map_comp, Limits.Pi.map_π]
    have hPiAb : ∀ {κ : Type u} {X₁ X₂ X₃ : κ → Ab.{u}} (u : ∀ k, X₁ k ⟶ X₂ k)
        (v : ∀ k, X₂ k ⟶ X₃ k) (hz : ∀ k, u k ≫ v k = 0)
        (_ : ∀ k, (ShortComplex.mk (u k) (v k) (hz k)).ShortExact),
        (ShortComplex.mk (Limits.Pi.map u) (Limits.Pi.map v) (Pi.hom_ext _ _ fun k ↦ by
          rw [assoc, Pi.map_π, Pi.map_π_assoc, hz k, comp_zero, zero_comp])).ShortExact := by
      intro κ X₁ X₂ X₃ u v hz hS
      have _ : HasLimitsOfShape (Discrete κ) Ab.{u} := AddCommGrpCat.hasLimitsOfShape
      let S' : ShortComplex (Discrete κ ⥤ Ab.{u}) := ShortComplex.mk
        (Discrete.natTrans (F := Discrete.functor X₁) (G := Discrete.functor X₂)
          fun k ↦ u k.as)
        (Discrete.natTrans (F := Discrete.functor X₂) (G := Discrete.functor X₃)
          fun k ↦ v k.as)
        (NatTrans.ext (funext fun k ↦ by
          change (Discrete.natTrans (F := Discrete.functor X₁) (G := Discrete.functor X₂)
              fun l ↦ u l.as).app k ≫
            (Discrete.natTrans (F := Discrete.functor X₂) (G := Discrete.functor X₃)
              fun l ↦ v l.as).app k = 0
          simpa using hz k.as))
      have hS' : S'.ShortExact := by
        have hM : ∀ k, Mono (S'.f.app k) := fun k ↦ (hS k.as).mono_f
        have hE : ∀ k, Epi (S'.g.app k) := fun k ↦ (hS k.as).epi_g
        have : Mono S'.f := NatTrans.mono_of_mono_app S'.f
        have : Epi S'.g := NatTrans.epi_of_epi_app S'.g
        exact ⟨(ShortComplex.exact_iff_isZero_homology S').mpr <| (IsZero.iff_id_eq_zero _).mpr <|
          NatTrans.ext <| funext fun k ↦ (IsZero.of_iso ((ShortComplex.exact_iff_isZero_homology
            _).mp (hS k.as).exact)
            (ShortComplex.mapHomologyIso S' ((evaluation _ Ab.{u}).obj k)).symm).eq_of_src _ _⟩
      exact ShortComplex.shortExact_of_iso (ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
        (Iso.refl _) (Pi.hom_ext _ _ fun _ ↦ rfl) (Pi.hom_ext _ _ fun _ ↦ rfl))
        (hS'.map_of_exact lim)
    have hZ1 : fP.hom.app W ≫ gP.hom.app W = 0 := by
      rw [← NatTrans.comp_app, show fP.hom ≫ gP.hom = (fP ≫ gP).hom from rfl, hfgP]; rfl
    have hZ2_i (i : ι) : Fe.map (((Φ i).skyscraperSheafFunctor (A := Ab.{u})).map (j i)) ≫
        Fe.map (((Φ i).skyscraperSheafFunctor (A := Ab.{u})).map (p i)) = 0 := by
      rw [← Fe.map_comp, ← Functor.map_comp, cokernel.condition, Functor.map_zero, Fe.map_zero]
    have hZ2 : (Limits.Pi.map fun i ↦
          Fe.map (((Φ i).skyscraperSheafFunctor (A := Ab.{u})).map (j i))) ≫
        (Limits.Pi.map fun i ↦
          Fe.map (((Φ i).skyscraperSheafFunctor (A := Ab.{u})).map (p i))) = 0 :=
      Pi.hom_ext _ _ fun i ↦ by
        rw [assoc, Pi.map_π, Pi.map_π_assoc, hZ2_i i, comp_zero, zero_comp]
    have hS2 := hPiAb
      (fun i ↦ Fe.map (((Φ i).skyscraperSheafFunctor (A := Ab.{u})).map (j i)))
      (fun i ↦ Fe.map (((Φ i).skyscraperSheafFunctor (A := Ab.{u})).map (p i)))
      hZ2_i
      fun i ↦ hPiAb _ _ (fun _ ↦ cokernel.condition (j i)) fun _ ↦
        { exact := ShortComplex.cokernelSequence_exact (j i), mono_f := hj i }
    let eW : ShortComplex.mk (fP.hom.app W) (gP.hom.app W) hZ1 ≅
        ShortComplex.mk
          (Limits.Pi.map fun i ↦ Fe.map (((Φ i).skyscraperSheafFunctor (A := Ab.{u})).map (j i)))
          (Limits.Pi.map fun i ↦ Fe.map (((Φ i).skyscraperSheafFunctor (A := Ab.{u})).map (p i)))
          hZ2 :=
      ShortComplex.isoMk (pI A) (pI D) (pI Q) (hsq j) (hsq p)
    exact ShortComplex.shortExact_of_iso eW.symm hS2
  have hS_sheaf : (ShortComplex.mk fP gP hfgP).ShortExact := by
    let cIso := asIso (sheafificationAdjunction JP Ab.{u}).counit
    let SPre := (ShortComplex.mk fP gP hfgP).map (S2P JP Ab.{u})
    have hPre : SPre.ShortExact := by
      have : ∀ W, Mono (fP.hom.app W) := fun W ↦ (hSE_eval W).mono_f
      have : ∀ W, Epi (gP.hom.app W) := fun W ↦ (hSE_eval W).epi_g
      have : Mono SPre.f := NatTrans.mono_of_mono_app fP.hom
      have : Epi SPre.g := NatTrans.epi_of_epi_app gP.hom
      exact ⟨(ShortComplex.exact_iff_isZero_homology SPre).mpr <| (IsZero.iff_id_eq_zero _).mpr <|
        NatTrans.ext <| funext fun W ↦ (IsZero.of_iso ((ShortComplex.exact_iff_isZero_homology
          _).mp (hSE_eval W).exact)
          (ShortComplex.mapHomologyIso SPre ((evaluation _ Ab.{u}).obj W)).symm).eq_of_src _ _⟩
    exact ShortComplex.shortExact_of_iso (ShortComplex.isoMk (cIso.app PA) (cIso.app PD)
      (cIso.app PQ) (cIso.hom.naturality fP).symm (cIso.hom.naturality gP).symm)
      (hPre.map_of_exact (presheafToSheaf JP Ab.{u}))
  have hPfEpi : Epi (pf.map gP) := by
    let cIsoB := asIso (sheafificationAdjunction JB Ab.{u}).counit
    have _ : ∀ V : B.Etaleᵒᵖ, Epi ((pf.map gP).hom.app V) := fun V ↦
      (hSE_eval (op (π.smallEtaleBaseChange.obj V.unop))).epi_g
    have _ : Epi ((sheafToPresheaf JB Ab.{u}).map (pf.map gP)) :=
      NatTrans.epi_of_epi_app (pf.map gP).hom
    have hsq := cIsoB.hom.naturality (pf.map gP)
    dsimp only [Functor.comp_map, Functor.id_map] at hsq
    have : Epi ((presheafToSheaf JB Ab.{u}).map ((sheafToPresheaf JB Ab.{u}).map (pf.map gP)) ≫
        cIsoB.hom.app (pf.obj PQ)) := inferInstance
    rw [hsq] at this; exact epi_of_epi (cIsoB.hom.app (pf.obj PD)) (pf.map gP)
  let Cpx : CochainComplex (Sheaf JP Ab.{u}) ℕ :=
    { X := fun | 0 => PD | 1 => PQ | _ + 2 => 0
      d := fun | 0, 1 => gP | _, _ => 0
      shape := fun i j hij ↦ by rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp_all
      d_comp_d' := fun i j k _ _ ↦ by
        rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> rcases k with _ | _ | k <;> simp }
  let ιCpx : (CochainComplex.single₀ (Sheaf JP Ab.{u})).obj PA ⟶ Cpx :=
    (CochainComplex.fromSingle₀Equiv Cpx PA).symm ⟨fP, hfgP⟩
  let res : InjectiveResolution PA :=
    { cocomplex := Cpx, ι := ιCpx, injective := fun | 0 => hPD | 1 => hPQ | _ + 2 => inferInstance
      quasiIso := by
        rw [quasiIso_iff]; intro n; rw [quasiIsoAt_iff_isIso_homologyMap]
        rcases n with _ | _ | n
        · let hIso0 := HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0 PA
          let eK : PA ≅ Cpx.cycles 0 :=
            IsLimit.conePointUniqueUpToIso hS_sheaf.fIsKernel (Cpx.cyclesIsKernel 0 1 (by simp))
          let e0 : PA ≅ Cpx.homology 0 := eK ≪≫ (Cpx.sc 0).asIsoHomologyπ (by simp [Cpx])
          have hEq : hIso0.inv ≫ HomologicalComplex.homologyMap ιCpx 0 = e0.hom := by
            rw [← HomologicalComplex.singleObjCyclesSelfIso_inv_homologyπ, assoc,
              HomologicalComplex.homologyπ_naturality]
            dsimp only [e0, Iso.trans_hom]; rw [ShortComplex.asIsoHomologyπ_hom, ← assoc]
            refine congrArg (· ≫ (Cpx.sc 0).homologyπ) ?_
            rw [← cancel_mono (Cpx.iCycles 0), assoc, HomologicalComplex.cyclesMap_i,
              HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles_assoc]
            have hK : eK.hom ≫ Cpx.iCycles 0 = fP :=
              IsLimit.conePointUniqueUpToIso_hom_comp hS_sheaf.fIsKernel
                (Cpx.cyclesIsKernel 0 1 (by simp)) WalkingParallelPair.zero
            rw [hK]
            exact CochainComplex.fromSingle₀Equiv_symm_apply_f_zero (C := Cpx) (X := PA)
              (f := fP) (hf := hfgP)
          have : IsIso (hIso0.inv ≫ HomologicalComplex.homologyMap ιCpx 0) :=
            hEq ▸ inferInstance
          exact IsIso.of_isIso_comp_left hIso0.inv (HomologicalComplex.homologyMap ιCpx 0)
        · exact ⟨⟨0,
            (HomologicalComplex.isZero_single_obj_homology _ 0 PA 1 (by simp)).eq_of_src _ _,
            (IsZero.of_iso ((ShortComplex.exact_iff_isZero_homology _).mp
              (((Cpx.sc' 0 1 2).exact_iff_epi (by simp [Cpx])).mpr hS_sheaf.epi_g))
              (Cpx.homologyIsoSc' 0 1 2 (by simp) (by simp))).eq_of_src _ _⟩⟩
        · exact ⟨⟨0,
            (HomologicalComplex.isZero_single_obj_homology _ 0 PA (n + 2) (by simp)).eq_of_src _ _,
            ((Cpx.sc (n + 2)).isZero_homology_of_isZero_X₂ (isZero_zero _)).eq_of_src _ _⟩⟩ }
  refine IsZero.of_iso ?_ (res.isoRightDerivedObj pf (q + 1))
  cases q with
  | zero =>
    let Kpf := (pf.mapHomologicalComplex (ComplexShape.up ℕ)).obj Cpx
    exact IsZero.of_iso ((ShortComplex.exact_iff_isZero_homology _).mp
      (((Kpf.sc' 0 1 2).exact_iff_epi (by simp [Kpf, Cpx])).mpr hPfEpi))
      (Kpf.homologyIsoSc' 0 1 2 (by simp) (by simp))
  | succ q =>
    exact (((pf.mapHomologicalComplex _).obj Cpx).sc (q + 2)).isZero_homology_of_isZero_X₂
      (Functor.map_isZero pf (isZero_zero _))
private def piProdIso {C : Type*} [Category* C] {α β : Type u} (F : α × β → C)
    [∀ a, HasProduct fun b ↦ F (a, b)] [HasProduct fun a ↦ ∏ᶜ fun b ↦ F (a, b)]
    [HasProduct F] : (∏ᶜ fun a ↦ ∏ᶜ fun b ↦ F (a, b)) ≅ ∏ᶜ F where
  hom := Pi.lift fun p ↦ Pi.π _ p.1 ≫ Pi.π _ p.2
  inv := Pi.lift fun a ↦ Pi.lift fun b ↦ Pi.π F (a, b)
  hom_inv_id := Pi.hom_ext _ _ fun a ↦ Pi.hom_ext _ _ fun b ↦ by simp
  inv_hom_id := Pi.hom_ext _ _ fun ⟨a, b⟩ ↦ by simp
private lemma preservesLimitsOfShape_equivModForgetAb {H : Type u} [Group H] {P : Scheme.{u}}
    {ρP : H →* Aut P} (n : ℕ) (α : Type u) [HasLimitsOfShape (Discrete α) (MMod.{u} n)] :
    PreservesLimitsOfShape (Discrete α) (equivModForgetAb H P ρP n) := by
  let Λ := ZModULift.{u} n; let U := forget₂ (ModuleCat.{u} Λ) Ab.{u}
  have _ : PreservesLimitsOfSize.{u, u + 1} U := preservesLimits_forget₂_mod_ab Λ
  have : PreservesLimitsOfShape (Discrete α) (equivSheafForget H P ρP (MMod.{u} n)) := by
    have : PreservesLimitsOfShape (Discrete α)
        (equivSheafForget H P ρP (MMod.{u} n) ⋙ S2P P.smallEtaleTopology (MMod.{u} n)) :=
      preservesLimitsOfShape_of_natIso
        ((forgetActionFunctor H P ρP).sheafPushforwardContinuousCompSheafToPresheafIso _ _ _).symm
    exact preservesLimitsOfShape_of_reflects_of_preserves _ (S2P P.smallEtaleTopology (MMod.{u} n))
  have : PreservesLimitsOfShape (Discrete α) (forgetModSheaf P Λ) := by
    have : PreservesLimitsOfShape (Discrete α)
        (forgetModSheaf P Λ ⋙ S2P P.smallEtaleTopology Ab.{u}) :=
      preservesLimitsOfShape_of_natIso <|
        NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ (comp_id _).trans (id_comp _).symm
    exact preservesLimitsOfShape_of_reflects_of_preserves _ (S2P P.smallEtaleTopology Ab.{u})
  exact Limits.comp_preservesLimitsOfShape _ _
private def equivModForgetAbSingleSkyscraperIso {H : Type u} [Group H] {P : Scheme.{u}}
    {ρP : H →* Aut P} (n : ℕ) (x : P) (M : MMod.{u} n)
    [HasLimitsOfShape (Discrete H) Ab.{u}]
    [HasLimitsOfShape (Discrete H) (Sheaf P.smallEtaleTopology Ab.{u})] :
    (equivModForgetAb H P ρP n).obj ((equivGeomPoint H P ρP x).skyscraperSheaf M) ≅
      ∏ᶜ fun h : H ↦
        (Scheme.pointSmallEtale (geomPtHom P x ≫ (ρP h).asIso.hom)).skyscraperSheaf
          ((forget₂ (MMod.{u} n) Ab.{u}).obj M) := by
  let Λ := ZModULift.{u} n; let U := forget₂ (ModuleCat.{u} Λ) Ab.{u}
  have _ : PreservesLimitsOfSize.{u, u + 1} U := preservesLimits_forget₂_mod_ab Λ
  let Φ := equivGeomPoint H P ρP x
  let pt (h : H) := Scheme.pointSmallEtale (geomPtHom P x ≫ (ρP h).asIso.hom)
  let A : Ab.{u} := U.obj M
  let PA : Sheaf P.smallEtaleTopology Ab.{u} := ∏ᶜ fun h : H ↦ (pt h).skyscraperSheaf A
  let ev (Z : P.Etaleᵒᵖ) := S2P P.smallEtaleTopology Ab.{u} ⋙ (evaluation _ Ab.{u}).obj Z
  let skyObj (Z : P.Etaleᵒᵖ) (h : H) : Ab.{u} := (ev Z).obj ((pt h).skyscraperSheaf A)
  let skyProj (Z : P.Etaleᵒᵖ) (h : H) (u : (pt h).fiber.obj Z.unop) : skyObj Z h ⟶ A :=
    Pi.π (fun _ : (pt h).fiber.obj Z.unop ↦ A) u
  let skyLift (Z : P.Etaleᵒᵖ) (h : H) {X : Ab.{u}}
      (f : ∀ u : (pt h).fiber.obj Z.unop, X ⟶ A) : X ⟶ skyObj Z h := Pi.lift f
  have hSkyLift (Z : P.Etaleᵒᵖ) (h : H) {X : Ab.{u}}
      (f : ∀ u : (pt h).fiber.obj Z.unop, X ⟶ A) (u) :
      skyLift Z h f ≫ skyProj Z h u = f u := Pi.lift_comp_π f u
  have hSkyExt (Z : P.Etaleᵒᵖ) (h : H) {X : Ab.{u}} (f g : X ⟶ skyObj Z h)
      (hEq : ∀ u, f ≫ skyProj Z h u = g ≫ skyProj Z h u) : f = g := Pi.hom_ext f g hEq
  let ePA (Z : P.Etaleᵒᵖ) : PA.obj.obj Z ≅ ∏ᶜ fun h : H ↦ skyObj Z h :=
    PreservesProduct.iso (ev Z) fun h : H ↦ (pt h).skyscraperSheaf A
  let eU (Z : P.Etaleᵒᵖ) :
      ((equivModForgetAb H P ρP n).obj (Φ.skyscraperSheaf M)).obj.obj Z ≅
        ∏ᶜ fun (_ : Φ.fiber.obj ((forgetActionFunctor H P ρP).obj Z.unop)) ↦ A :=
    PreservesProduct.iso U (fun (_ : Φ.fiber.obj ((forgetActionFunctor H P ρP).obj Z.unop)) ↦ M)
  let eSkyAb (Z : P.Etaleᵒᵖ) (v : Φ.fiber.obj ((forgetActionFunctor H P ρP).obj Z.unop)) :
      ((equivModForgetAb H P ρP n).obj (Φ.skyscraperSheaf M)).obj.obj Z ⟶ A :=
    U.map (Pi.π (fun _ ↦ M) v)
  have hEU_pi (Z : P.Etaleᵒᵖ) (v : Φ.fiber.obj ((forgetActionFunctor H P ρP).obj Z.unop)) :
      (eU Z).hom ≫ Pi.π (fun _ ↦ A) v = eSkyAb Z v := piComparison_comp_π U (fun _ ↦ M) v
  let eReidx (Z : P.Etaleᵒᵖ) :
      (∏ᶜ fun (_ : Φ.fiber.obj ((forgetActionFunctor H P ρP).obj Z.unop)) ↦ A) ≅
        ∏ᶜ fun h : H ↦ skyObj Z h :=
    { hom := Pi.lift fun h ↦ skyLift Z h fun u ↦
        Pi.π _ ((equivForgetFiberEquiv x Z.unop).symm ⟨h, u⟩)
      inv := Pi.lift fun v ↦ Pi.π (skyObj Z) (equivForgetFiberEquiv x Z.unop v).1 ≫
        skyProj Z (equivForgetFiberEquiv x Z.unop v).1 (equivForgetFiberEquiv x Z.unop v).2
      hom_inv_id := Pi.hom_ext _ _ fun v ↦ by
        rw [assoc, Pi.lift_comp_π, Pi.lift_comp_π_assoc, hSkyLift, Sigma.eta,
          Equiv.symm_apply_apply, id_comp]
      inv_hom_id := Pi.hom_ext _ _ fun h ↦ hSkyExt Z h _ _ fun u ↦ by
        rw [assoc, assoc, Pi.lift_comp_π_assoc, hSkyLift, Pi.lift_comp_π, id_comp]
        have h1 := Equiv.apply_symm_apply (equivForgetFiberEquiv x Z.unop) ⟨h, u⟩
        rcases hEq : equivForgetFiberEquiv x Z.unop
            ((equivForgetFiberEquiv x Z.unop).symm ⟨h, u⟩) with ⟨h', u'⟩
        rw [hEq] at h1; cases h1; rfl }
  have hPA_inv_pi (Z : P.Etaleᵒᵖ) (h : H) :
      (ePA Z).inv ≫ (Pi.π (fun h' : H ↦ (pt h').skyscraperSheaf A) h).hom.app Z =
        Pi.π (skyObj Z) h := by
    rw [← cancel_epi (ePA Z).hom, Iso.hom_inv_id_assoc]
    dsimp only [ePA]; rw [PreservesProduct.iso_hom, piComparison_comp_π]; rfl
  exact ObjectProperty.isoMk (Presheaf.IsSheaf P.smallEtaleTopology) <|
    NatIso.ofComponents (fun Z ↦ eU Z ≪≫ eReidx Z ≪≫ (ePA Z).symm) fun {V W} ψ ↦ by
      rw [← cancel_mono (ePA W).hom]
      simp only [Iso.trans_hom, Iso.symm_hom, assoc, Iso.inv_hom_id, comp_id]
      apply Pi.hom_ext; intro h; apply hSkyExt W h; intro u
      have hSky : ((pt h).skyscraperSheaf A).obj.map ψ ≫ skyProj W h u =
          skyProj V h ((pt h).fiber.map ψ.unop u) :=
        (Limits.Pi.map'_comp_π (f := fun _ ↦ A) (g := fun _ ↦ A)
          ((pt h).fiber.map ψ.unop) (fun _ ↦ 𝟙 A) u).trans (comp_id _)
      have hNatPA := (Pi.π (fun h' : H ↦ (pt h').skyscraperSheaf A) h).hom.naturality ψ
      have hPA_W : (ePA W).hom ≫ Pi.π (skyObj W) h =
          (Pi.π (fun h' : H ↦ (pt h').skyscraperSheaf A) h).hom.app W := by
        dsimp only [ePA]; rw [PreservesProduct.iso_hom, piComparison_comp_π]; rfl
      have hRHS : (eU V).hom ≫ (eReidx V).hom ≫ (ePA V).inv ≫ PA.obj.map ψ ≫
          (ePA W).hom ≫ Pi.π (skyObj W) h ≫ skyProj W h u =
          eSkyAb V ((equivForgetFiberEquiv x V.unop).symm ⟨h, (pt h).fiber.map ψ.unop u⟩) := by
        rw [← assoc (ePA W).hom, hPA_W, reassoc_of% hNatPA, ← assoc (ePA V).inv, hPA_inv_pi]
        dsimp only [eReidx]; rw [Pi.lift_comp_π_assoc, hSky, hSkyLift, hEU_pi]
      have hLHS : ((equivModForgetAb H P ρP n).obj (Φ.skyscraperSheaf M)).obj.map ψ ≫
          (eU W).hom ≫ (eReidx W).hom ≫ Pi.π (skyObj W) h ≫ skyProj W h u =
          eSkyAb V ((equivForgetFiberEquiv x V.unop).symm ⟨h, (pt h).fiber.map ψ.unop u⟩) := by
        dsimp only [eReidx]; rw [Pi.lift_comp_π_assoc, hSkyLift, hEU_pi]; dsimp only [eSkyAb]
        refine (U.map_comp _ _).symm.trans (congrArg U.map ?_)
        rw [equivForgetFiberEquiv_symm_naturality x ψ.unop h u]
        exact (Limits.Pi.map'_comp_π (f := fun _ ↦ M) (g := fun _ ↦ M)
          (Φ.fiber.map ((forgetActionFunctor H P ρP).map ψ.unop))
          (fun _ ↦ 𝟙 M) _).trans (comp_id _)
      simpa only [assoc] using hLHS.trans hRHS.symm
/-- Every injective equivariant `ZModULift n`-module sheaf maps under `equivModForgetAb` to a
`π_*^{ét}`-acyclic abelian étale sheaf on `P`. -/
theorem isZero_higherDirectImage_succ_equivModForgetAb_injective {H : Type u} [Group H]
    {P B : Scheme.{u}} {ρP : H →* Aut P} (π : P ⟶ B) (n : ℕ)
    (I : EquivModSheaf H P ρP (ZModULift.{u} n)) [Injective I] (q : ℕ) :
    IsZero (((π.smallEtaleHigherDirectImage (q + 1)).obj
      ((equivModForgetAb H P ρP n).obj I))) := by
  let Λ := ZModULift.{u} n; let G := equivModForgetAb H P ρP n; let Φ := equivGeomPoint H P ρP
  have _ : HasLimitsOfShape (Discrete P) (MMod.{u} n) := inferInstance
  have _ : HasLimitsOfShape (Discrete P) (MSh H P ρP n) :=
    hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (S2P (ETop H P ρP) (MMod.{u} n))
  have _ (α : Type u) : HasLimitsOfShape (Discrete α) Ab.{u} := AddCommGrpCat.hasLimitsOfShape
  have _ (α : Type u) : HasLimitsOfShape (Discrete α) (P.Etaleᵒᵖ ⥤ Ab.{u}) :=
    Limits.functorCategoryHasLimitsOfShape
  have _ (α : Type u) : HasLimitsOfShape (Discrete α) (Sheaf P.smallEtaleTopology Ab.{u}) :=
    hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (S2P P.smallEtaleTopology Ab.{u})
  have _ : PreservesLimitsOfShape (Discrete P) G := preservesLimitsOfShape_equivModForgetAb n P
  let PM : MSh H P ρP n := ∏ᶜ fun x : P ↦ (Φ x).skyscraperSheaf ((Φ x).sheafFiber.obj I)
  let ι : I ⟶ PM := Pi.lift fun x ↦ ((Φ x).skyscraperSheafAdjunction.homEquiv I _) (𝟙 _)
  have : Mono ι := mono_godement_equivModSheaf H P ρP Λ
    (fun x ↦ (Φ x).sheafFiber.obj I) fun _ ↦ 𝟙 _
  let r : PM ⟶ I := Injective.factorThru (𝟙 I) ι
  have hιr : ι ≫ r = 𝟙 I := Injective.comp_factorThru (𝟙 I) ι
  let ePM : G.obj PM ≅ ∏ᶜ fun p : P × H ↦
      (Scheme.pointSmallEtale (geomPtHom P p.1 ≫ (ρP p.2).asIso.hom)).skyscraperSheaf
        ((forget₂ (MMod.{u} n) Ab.{u}).obj ((Φ p.1).sheafFiber.obj I)) :=
    PreservesProduct.iso G (fun x : P ↦ (Φ x).skyscraperSheaf ((Φ x).sheafFiber.obj I)) ≪≫
      Pi.mapIso (fun x : P ↦
        equivModForgetAbSingleSkyscraperIso n x ((Φ x).sheafFiber.obj I)) ≪≫
      piProdIso (fun p : P × H ↦
        (Scheme.pointSmallEtale (geomPtHom P p.1 ≫ (ρP p.2).asIso.hom)).skyscraperSheaf
          ((forget₂ (MMod.{u} n) Ab.{u}).obj ((Φ p.1).sheafFiber.obj I)))
  have hPA : IsZero (((π.smallEtaleHigherDirectImage (q + 1)).obj _)) :=
    isZero_higherDirectImage_succ_skyscraper_pi π
      (fun p : P × H ↦ Scheme.pointSmallEtale (geomPtHom P p.1 ≫ (ρP p.2).asIso.hom))
      (fun p : P × H ↦ (forget₂ (ModuleCat.{u} Λ) Ab.{u}).obj ((Φ p.1).sheafFiber.obj I)) q
  let Rq := π.smallEtaleHigherDirectImage (q + 1)
  have hid : Rq.map (G.map ι ≫ ePM.hom) ≫ Rq.map (ePM.inv ≫ G.map r) =
      𝟙 (Rq.obj (G.obj I)) := by
    rw [← Rq.map_comp, assoc, Iso.hom_inv_id_assoc, ← G.map_comp, hιr, G.map_id, Rq.map_id]
  rw [IsZero.iff_id_eq_zero, ← hid, hPA.eq_of_src (Rq.map (ePM.inv ≫ G.map r)) 0, comp_zero]
/-- Site-level natural isomorphism commuting `forgetActionFunctor` with base change along an
$H$-equivariant morphism `π : P ⟶ B`. -/
@[expose] def forgetActionBaseChangeIso {H : Type u} [Group H] {P B : Scheme.{u}}
    {ρP : H →* Aut P} {ρB : H →* Aut B} (π : P ⟶ B)
    (hπ : ∀ h, (ρP h).asIso.hom ≫ π = π ≫ (ρB h).asIso.hom) :
    π.smallEtaleBaseChange ⋙ forgetActionFunctor H P ρP ≅
      forgetActionFunctor H B ρB ⋙ equivBaseChangeFunctor π hπ :=
  NatIso.ofComponents (fun U ↦
      let eU := Comma.leftIso (π.smallEtaleBaseChangeCompForgetIso.app U)
      { hom :=
          { groupElem := 1
            left := eU.hom
            w := (congrArg ((π.smallEtaleBaseChange.obj U).hom ≫ ·)
                (by rw [map_one, Aut.one_asIso, Iso.refl_hom]; rfl)).trans <|
              (comp_id _).trans (Over.w (π.smallEtaleBaseChangeCompForgetIso.hom.app U)).symm }
        inv :=
          { groupElem := 1
            left := eU.inv
            w := (congrArg (pullback.snd U.hom π ≫ ·)
                (by rw [map_one, Aut.one_asIso, Iso.refl_hom])).trans <|
              (comp_id _).trans (Over.w (π.smallEtaleBaseChangeCompForgetIso.inv.app U)).symm }
        hom_inv_id := EquivEtaleHom.hom_ext H P ρP (mul_one 1) eU.hom_inv_id
        inv_hom_id := EquivEtaleHom.hom_ext H P ρP (mul_one 1) eU.inv_hom_id })
    fun {U V} φ ↦ EquivEtaleHom.hom_ext H P ρP rfl <|
      (congrArg Over.Hom.left (π.smallEtaleBaseChangeCompForgetIso.hom.naturality φ)).trans <|
        congrArg ((Comma.leftIso (π.smallEtaleBaseChangeCompForgetIso.app U)).hom ≫ ·) <| by
          apply pullback.hom_ext
          · exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
          · exact (pullback.lift_snd _ _ _).trans <|
              ((congrArg (pullback.snd U.hom π ≫ ·)
                (by change (ρP 1).asIso.hom = 𝟙 P; rw [map_one, Aut.one_asIso, Iso.refl_hom]))
                |>.trans (comp_id _)).symm.trans (pullback.lift_snd _ _ _).symm
/-- Natural isomorphism commuting equivariant pushforward with `equivModForgetAb`:
`π_*^{eq} ⋙ U_B ≅ U_P ⋙ π_*^{ét}`. -/
@[expose] def equivPushforwardForgetAbIso {H : Type u} [Group H] {P B : Scheme.{u}}
    {ρP : H →* Aut P} {ρB : H →* Aut B} (π : P ⟶ B)
    (hπ : ∀ h, (ρP h).asIso.hom ≫ π = π ≫ (ρB h).asIso.hom) (n : ℕ) :
    (equivBaseChangeFunctor π hπ).sheafPushforwardContinuous (ModuleCat.{u} (ZModULift.{u} n))
        (equivEtaleTopology H B ρB) (equivEtaleTopology H P ρP) ⋙ equivModForgetAb H B ρB n ≅
      equivModForgetAb H P ρP n ⋙ π.smallEtalePushforward AddCommGrpCat.{u} :=
  let eS := forgetActionBaseChangeIso π hπ
  let Uf := forget₂ (ModuleCat.{u} (ZModULift.{u} n)) AddCommGrpCat.{u}
  NatIso.ofComponents (fun F ↦ ObjectProperty.isoMk (Presheaf.IsSheaf B.smallEtaleTopology) <|
      NatIso.ofComponents (fun U ↦ Uf.mapIso (F.obj.mapIso (eS.app U.unop).op))
        fun {U V} φ ↦ by
        change Uf.map (F.obj.map
            ((forgetActionFunctor H B ρB ⋙ equivBaseChangeFunctor π hπ).map φ.unop).op) ≫
          Uf.map (F.obj.map (eS.hom.app V.unop).op) =
          Uf.map (F.obj.map (eS.hom.app U.unop).op) ≫
          Uf.map (F.obj.map
            ((π.smallEtaleBaseChange ⋙ forgetActionFunctor H P ρP).map φ.unop).op)
        rw [← Uf.map_comp, ← Uf.map_comp, ← F.obj.map_comp, ← F.obj.map_comp,
          ← op_comp, ← op_comp, (eS.hom.naturality φ.unop).symm])
    fun {F G} α ↦ ObjectProperty.hom_ext (Presheaf.IsSheaf B.smallEtaleTopology) <|
      NatTrans.ext <| funext fun U ↦ by
        change Uf.map (α.hom.app (op ((forgetActionFunctor H B ρB ⋙
            equivBaseChangeFunctor π hπ).obj U.unop))) ≫
          Uf.map (G.obj.map (eS.hom.app U.unop).op) =
          Uf.map (F.obj.map (eS.hom.app U.unop).op) ≫
          Uf.map (α.hom.app (op ((π.smallEtaleBaseChange ⋙
            forgetActionFunctor H P ρP).obj U.unop)))
        rw [← Uf.map_comp, ← Uf.map_comp, α.hom.naturality (eS.hom.app U.unop).op]
end EquivForgetComparison
/-! ### 2. Truncated Equivariant Derived Splitting and Graded Leray–Hirsch Criterion -/
/-- Categorical `Ext` multiplication class `A ⟶ D[p]` induced by `β : Ext^p(𝟙, B)` and
`m : A ⊗ B ⟶ D` when `tensorLeft A` is exact. -/
@[expose] def extTensorMulClass {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
    [HasExt.{u} C] {A B D : C} (m : A ⊗ B ⟶ D) {p : ℕ} (β : Ext.{u} (𝟙_ C) B p)
    [(tensorLeft A).Additive] [PreservesFiniteLimits (tensorLeft A)]
    [PreservesFiniteColimits (tensorLeft A)] : Ext.{u} A D p :=
  ((Ext.mk₀ (ρ_ A).inv).comp (β.mapExactFunctor (tensorLeft A)) (zero_add p)).comp
    (Ext.mk₀ m) (add_zero p)
private lemma yonedaExtCup_comp_mk₀_eq {Λ : Type u} [CommRing Λ] {C : Type*} [Category* C]
    [Abelian C] [CategoryTheory.Linear Λ C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear Λ C] [HasExt.{u} C] {A B D : C}
    [PreservesFiniteLimits (tensorLeft A)] [PreservesFiniteColimits (tensorLeft A)]
    (m : A ⊗ B ⟶ D) {p q r : ℕ} (h : p + q = r)
    (α : Ext.{u} (𝟙_ C) A p) (β : Ext.{u} (𝟙_ C) B q) :
    (yonedaExtCup Λ A B h α β).comp (Ext.mk₀ m) (add_zero r) =
      α.comp (extTensorMulClass m β) h :=
  Ext.comp_assoc_of_third_deg_zero _ _ _ h
section TruncatedEquivSplitting
variable {H : Type u} [Group H] {P B : Scheme.{u}} {ρP : H →* Aut P} {ρB : H →* Aut B}
  (π : P ⟶ B) (hπ : ∀ h, (ρP h).asIso.hom ≫ π = π ≫ (ρB h).asIso.hom)
  (n : ℕ) (hnB : IsUnit (n : Γ(B, ⊤))) (hnP : IsUnit (n : Γ(P, ⊤)))
  (ξ₁ : EquivTateCohom H P ρP n 2 1)
/-- Iterated cup power `ξ₁^j ∈ EquivTateCohom H P ρP n (2 * j) j`. -/
@[expose] def equivTatePow (j : ℕ) : EquivTateCohom H P ρP n (2 * j) j :=
  Nat.rec (motive := fun m ↦ EquivTateCohom H P ρP n (2 * m) m)
    (equivTateOne H P ρP n)
    (fun _ ih ↦ equivTateCup H P ρP n hnP (by omega) rfl ih ξ₁) j
@[simp] lemma equivTatePow_zero : equivTatePow n hnP ξ₁ 0 = equivTateOne H P ρP n := rfl
lemma equivTatePow_succ (j : ℕ) :
    equivTatePow n hnP ξ₁ (j + 1) =
      equivTateCup H P ρP n hnP (by omega) rfl (equivTatePow n hnP ξ₁ j) ξ₁ := rfl
lemma equivEvenTateOf_equivTatePow : ∀ j : ℕ,
    equivEvenTateOf H P ρP n hnP j (equivTatePow n hnP ξ₁ j) =
      equivEvenTateOf H P ρP n hnP 1 ξ₁ ^ j
  | 0 => rfl
  | j + 1 => by
    rw [pow_succ, ← equivEvenTateOf_equivTatePow j]
    exact (equivEvenTateOf_mul H P ρP n hnP (equivTatePow n hnP ξ₁ j) ξ₁).symm
/-- `Ext^{2j}` cup-product class `μ_{n, P}^{⊗ (k - j)} ⟶ μ_{n, P}^{⊗ k}[2j]`
induced by `ξ₁^j`. -/
@[expose] def equivPowerExtClass (k j : ℕ) (hj : j ≤ k) :
    Ext.{u} (tateTwistEquivSheaf H P ρP n (k - j)) (tateTwistEquivSheaf H P ρP n k) (2 * j) :=
  let Ma : EquivModSheaf H P ρP (ZModULift.{u} n) := tateTwistEquivSheaf H P ρP n (k - j)
  have hfe := exact_tensorLeft_of_isEquivStalkwiseFlat (ZModULift.{u} n)
    (isEquivStalkwiseFlat_tateTwistEquivSheaf H P ρP n hnP (k - j))
  @extTensorMulClass _ _ _ _ _ Ma _ _
    (tateTwistEquivMulIsoOfEq H P ρP n (Nat.sub_add_cancel hj)).hom _
    (equivTatePow n hnP ξ₁ j) (tensoringLeft_additive Ma) hfe.1 hfe.2
/-- Adjoint equivariant Tate-twist pushforward morphism
`μ_{n, B}^{⊗ m} ⟶ π_*^{eq}(μ_{n, P}^{⊗ m})`. -/
@[expose] def equivTateTwistPushforwardHom (m : ℕ) :
    tateTwistEquivSheaf H B ρB n m ⟶
      ((equivBaseChangeFunctor π hπ).sheafPushforwardContinuous (ModuleCat.{u} (ZModULift.{u} n))
        (equivEtaleTopology H B ρB) (equivEtaleTopology H P ρP)).obj
        (tateTwistEquivSheaf H P ρP n m) :=
  ((equivBaseChangeFunctor π hπ).sheafAdjunctionContinuous (ModuleCat.{u} (ZModULift.{u} n))
    (equivEtaleTopology H B ρB) (equivEtaleTopology H P ρP)).homEquiv _ _
      (tateTwistTransition ((equivBaseChangeFunctor π hπ).sheafPullback
        (ModuleCat.{u} (ZModULift.{u} n)) (equivEtaleTopology H B ρB) (equivEtaleTopology H P ρP))
        (muModPullbackHom π hπ n) m)
end TruncatedEquivSplitting
/-- Categorical `D^+` splitting summand `A[-m] ⟶ R(pf)(D[0])` induced by
`pushHom : A ⟶ pf(B)` and `γ : Ext^m(B, D)`. -/
@[expose] def derivedSplittingSummand {CB CP : Type*} [Category* CB] [Category* CP]
    [Abelian CB] [Abelian CP] [EnoughInjectives CP] [HasDerivedCategory CB] [HasDerivedCategory CP]
    [HasExt.{u} CP] (pf : CP ⥤ CB) [pf.Additive] {A : CB} {B D : CP}
    (pushHom : A ⟶ pf.obj B) {m : ℕ} (γ : Ext.{u} B D m) :
    (DerivedCategory.Plus.singleFunctor CB (m : ℤ)).obj A ⟶
      pf.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor CP 0).obj D) :=
  (DerivedCategory.Plus.singleFunctor CB (m : ℤ)).map pushHom ≫
    singlePlusRightDerivedComparison pf (m : ℤ) B ≫
    pf.rightDerivedFunctorPlus.map (extToSinglePlusHom γ)
/-- Homology-level cup morphism `A ⟶ R` induced by `derivedSplittingSummand` together with
identifications `eL` on `H^m(A[-m])` and `eR` on `H^m(R(pf)(D[0]))`. -/
@[expose] def derivedSplittingCupHom {CB CP : Type*} [Category* CB] [Category* CP]
    [Abelian CB] [Abelian CP] [EnoughInjectives CP] [HasDerivedCategory CB] [HasDerivedCategory CP]
    [HasExt.{u} CP] (pf : CP ⥤ CB) [pf.Additive] {A R : CB} {B D : CP} (m : ℕ)
    (pushHom : A ⟶ pf.obj B) (γ : Ext.{u} B D m)
    (eL : (DerivedCategory.Plus.homologyFunctor CB (m : ℤ)).obj
      ((DerivedCategory.Plus.singleFunctor CB (m : ℤ)).obj A) ≅ A)
    (eR : (DerivedCategory.Plus.homologyFunctor CB (m : ℤ)).obj
      (pf.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor CP 0).obj D)) ≅ R) :
    A ⟶ R :=
  eL.inv ≫ (DerivedCategory.Plus.homologyFunctor CB (m : ℤ)).map
    (derivedSplittingSummand pf pushHom γ) ≫ eR.hom
private lemma extToSinglePlusShiftHom_mk₀_comp {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] [HasExt.{u} C] {A B D : C} (f : A ⟶ B) {m : ℕ}
    (α : Ext.{u} B D m) (a b : ℤ) (h : (m : ℤ) + a = b) :
    (DerivedCategory.Plus.singleFunctor C b).map f ≫ extToSinglePlusShiftHom α a b h =
      extToSinglePlusShiftHom ((Ext.mk₀ f).comp α (zero_add m)) a b h := by
  let f1 : (DerivedCategory.singleFunctor C (m : ℤ)).obj B ⟶
      (DerivedCategory.singleFunctor C 0).obj D :=
    DerivedCategory.Plus.ι.map (extToSinglePlusHom α)
  let f2 : (DerivedCategory.singleFunctor C (m : ℤ)).obj A ⟶
      (DerivedCategory.singleFunctor C 0).obj D :=
    DerivedCategory.Plus.ι.map (extToSinglePlusHom ((Ext.mk₀ f).comp α (zero_add m)))
  have hmk : f2 = (DerivedCategory.singleFunctor C (m : ℤ)).map f ≫ f1 := by
    let sIso := (DerivedCategory.singleFunctors C).shiftIso (-(m : ℤ)) (m : ℤ) 0
      (neg_add_cancel _)
    let cIso := shiftFunctorCompIsoId (DerivedCategory C) (m : ℤ) (-(m : ℤ)) (add_neg_cancel _)
    change sIso.inv.app A ≫ (shiftFunctor _ _).map ((Ext.mk₀ f).comp α (zero_add m)).hom ≫
        cIso.hom.app ((DerivedCategory.singleFunctor C 0).obj D) = _
    simp only [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp, Functor.map_comp, assoc]
    have hnat := sIso.inv.naturality f; dsimp only [Functor.comp_map] at hnat
    rw [← reassoc_of% hnat]; rfl
  ext1; let s1 := (DerivedCategory.singleFunctors C).shiftIso (-a) b (m : ℤ) (by omega)
  let s2 := (DerivedCategory.singleFunctors C).shiftIso (-a) a 0 (by omega)
  change (DerivedCategory.singleFunctor C b).map f ≫
      (s1.inv.app B ≫ (shiftFunctor (DerivedCategory C) (-a)).map f1 ≫ s2.hom.app D) =
    s1.inv.app A ≫ (shiftFunctor (DerivedCategory C) (-a)).map f2 ≫ s2.hom.app D
  rw [hmk, (shiftFunctor (DerivedCategory C) (-a)).map_comp, assoc]
  have hnat := s1.inv.naturality f; dsimp only [Functor.comp_map] at hnat; rw [← reassoc_of% hnat]
private lemma extToSinglePlusShiftHom_comp_mk₀ {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] [HasExt.{u} C] {A B D : C} {m : ℕ}
    (α : Ext.{u} A B m) (g : B ⟶ D) (a b : ℤ) (h : (m : ℤ) + a = b) :
    extToSinglePlusShiftHom α a b h ≫ (DerivedCategory.Plus.singleFunctor C a).map g =
      extToSinglePlusShiftHom (α.comp (Ext.mk₀ g) (add_zero m)) a b h := by
  let f1 : (DerivedCategory.singleFunctor C (m : ℤ)).obj A ⟶
      (DerivedCategory.singleFunctor C 0).obj B :=
    DerivedCategory.Plus.ι.map (extToSinglePlusHom α)
  let f2 : (DerivedCategory.singleFunctor C (m : ℤ)).obj A ⟶
      (DerivedCategory.singleFunctor C 0).obj D :=
    DerivedCategory.Plus.ι.map (extToSinglePlusHom (α.comp (Ext.mk₀ g) (add_zero m)))
  have hmk : f2 = f1 ≫ (DerivedCategory.singleFunctor C 0).map g := by
    let sIso := (DerivedCategory.singleFunctors C).shiftIso (-(m : ℤ)) (m : ℤ) 0
      (neg_add_cancel _)
    let cIso := shiftFunctorCompIsoId (DerivedCategory C) (m : ℤ) (-(m : ℤ)) (add_neg_cancel _)
    change sIso.inv.app A ≫ (shiftFunctor _ _).map (α.comp (Ext.mk₀ g) (add_zero m)).hom ≫
        cIso.hom.app ((DerivedCategory.singleFunctor C 0).obj D) = _
    simp only [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.comp_mk₀, Functor.map_comp, assoc]
    have hnat := cIso.hom.naturality ((DerivedCategory.singleFunctor C 0).map g)
    dsimp only [Functor.comp_map, Functor.id_map] at hnat
    rw [hnat, ← assoc, ← assoc (sIso.inv.app A ≫ _), assoc (sIso.inv.app A)]; rfl
  ext1; let s1 := (DerivedCategory.singleFunctors C).shiftIso (-a) b (m : ℤ) (by omega)
  let s2 := (DerivedCategory.singleFunctors C).shiftIso (-a) a 0 (by omega)
  change (s1.inv.app A ≫ (shiftFunctor (DerivedCategory C) (-a)).map f1 ≫ s2.hom.app B) ≫
      (DerivedCategory.singleFunctor C a).map g =
    s1.inv.app A ≫ (shiftFunctor (DerivedCategory C) (-a)).map f2 ≫ s2.hom.app D
  rw [hmk, (shiftFunctor (DerivedCategory C) (-a)).map_comp, assoc, assoc, assoc]
  have hnat := s2.hom.naturality g; dsimp only [Functor.comp_map] at hnat; rw [hnat]
/-- **Abstract Truncated Derived Splitting Criterion**: if a finite direct sum of shifted
splitting summands `⨁_i TB(i)[-2 d_i] ⟶ R(pf)(Target[0])` induces homology isomorphisms in all
degrees `≤ 2k`, the corresponding graded `Ext` map into `Ext^{2k}(OneP, Target)` is bijective. -/
theorem bijective_of_truncHomologyIso {CB CP : Type*} [Category* CB] [Category* CP]
    [Abelian CB] [Abelian CP] [EnoughInjectives CP]
    [HasDerivedCategory CB] [HasDerivedCategory CP] [HasExt.{u} CB] [HasExt.{u} CP]
    {pb : CB ⥤ CP} {pf : CP ⥤ CB} (adj : pb ⊣ pf)
    [pb.Additive] [PreservesFiniteLimits pb] [PreservesFiniteColimits pb] [pf.Additive]
    {OneB : CB} {OneP : CP} (eOne : pb.obj OneB ≅ OneP)
    {ι : Type*} [Fintype ι] (k : ℕ) (deg : ι → ℕ) (hdeg : ∀ i, deg i ≤ k)
    (TB : ι → CB) (TP : ι → CP) (Target : CP)
    (tr : ∀ i, pb.obj (TB i) ⟶ TP i)
    (γ : ∀ i, Ext.{u} (TP i) Target (2 * deg i))
    (hIso : ∀ m : ℤ, m ≤ ((2 * k : ℕ) : ℤ) →
      IsIso ((DerivedCategory.Plus.homologyFunctor CB m).map
        (biproduct.desc fun i : ι ↦
          derivedSplittingSummand pf (adj.homEquiv (TB i) (TP i) (tr i)) (γ i)))) :
    Function.Bijective (fun (a : ∀ i : ι, Ext.{u} OneB (TB i) (2 * (k - deg i))) ↦
      ∑ i : ι, (((Ext.mk₀ eOne.inv).comp ((a i).mapExactFunctor pb)
          (zero_add (2 * (k - deg i)))).comp
        (Ext.mk₀ (tr i)) (add_zero (2 * (k - deg i)))).comp (γ i)
          (show 2 * (k - deg i) + 2 * deg i = 2 * k by have := hdeg i; omega)) := by
  let adjD := derivedPlusAdjunction adj
  let F_i (i : ι) : DerivedCategory.Plus CB :=
    (DerivedCategory.Plus.singleFunctor CB ((2 * deg i : ℕ) : ℤ)).obj (TB i)
  let L := ⨁ F_i
  let K := pf.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor CP 0).obj Target)
  let Ψ : L ⟶ K :=
    biproduct.desc fun i : ι ↦ derivedSplittingSummand pf (adj.homEquiv _ _ (tr i)) (γ i)
  let P0 := (DerivedCategory.Plus.singleFunctor CB ((2 * k : ℕ) : ℤ)).obj OneB
  have hL_le : L.IsLE ((2 * k : ℕ) : ℤ) := by
    rw [← DerivedCategory.Plus.isLE_ι_obj_iff, DerivedCategory.isLE_iff]
    intro m hm
    let Hm := DerivedCategory.Plus.homologyFunctor CB m
    refine IsZero.of_iso ?_ (Hm.mapBiproduct F_i)
    rw [IsZero.iff_id_eq_zero]; apply biproduct.hom_ext'; intro i
    exact (DerivedCategory.Plus.isZero_homology_of_isLE (F_i i) ((2 * deg i : ℕ) : ℤ) m
      (by have := hdeg i; omega)).eq_of_src _ _
  have hBijΨ : Function.Bijective (fun f : P0 ⟶ L ↦ f ≫ Ψ) :=
    bijective_comp_of_isLE_of_homology_isIso Ψ ((2 * k : ℕ) : ℤ) hIso P0
  let eDom : (∀ i : ι, Ext.{u} OneB (TB i) (2 * (k - deg i))) ≃ (P0 ⟶ L) :=
    (Equiv.piCongrRight fun i ↦
      (extToSinglePlusShiftAddEquiv OneB (TB i) (2 * (k - deg i))
        ((2 * deg i : ℕ) : ℤ) ((2 * k : ℕ) : ℤ) (by have := hdeg i; omega)).toEquiv).trans
      { toFun := fun f ↦ biproduct.lift f
        invFun := fun g i ↦ g ≫ biproduct.π F_i i
        left_inv := fun f ↦ funext fun i ↦ biproduct.lift_π f i
        right_inv := fun g ↦ biproduct.hom_ext _ _ fun i ↦ biproduct.lift_π _ i }
  let eCod : (P0 ⟶ K) ≃ Ext.{u} OneP Target (2 * k) :=
    { toFun := fun g ↦ (extToSinglePlusAddEquiv OneP Target (2 * k)).symm
        ((DerivedCategory.Plus.singleFunctor CP ((2 * k : ℕ) : ℤ)).map eOne.inv ≫
          (mapDerivedCategoryPlusSingleIso pb ((2 * k : ℕ) : ℤ)).inv.app OneB ≫
          (adjD.homEquiv P0 _).symm g)
      invFun := fun y ↦ adjD.homEquiv P0 _
        ((mapDerivedCategoryPlusSingleIso pb ((2 * k : ℕ) : ℤ)).hom.app OneB ≫
          (DerivedCategory.Plus.singleFunctor CP ((2 * k : ℕ) : ℤ)).map eOne.hom ≫
          extToSinglePlusHom y)
      left_inv := fun g ↦ by
        dsimp only
        rw [← extToSinglePlusAddEquiv_apply, AddEquiv.apply_symm_apply,
          ← (DerivedCategory.Plus.singleFunctor CP ((2 * k : ℕ) : ℤ)).map_comp_assoc,
          Iso.hom_inv_id, CategoryTheory.Functor.map_id, id_comp,
          Iso.hom_inv_id_app_assoc, Equiv.apply_symm_apply]
      right_inv := fun y ↦ by
        apply (extToSinglePlusAddEquiv OneP Target (2 * k)).injective
        dsimp only
        rw [AddEquiv.apply_symm_apply, Equiv.symm_apply_apply, Iso.inv_hom_id_app_assoc,
          ← (DerivedCategory.Plus.singleFunctor CP ((2 * k : ℕ) : ℤ)).map_comp_assoc,
          Iso.inv_hom_id, CategoryTheory.Functor.map_id, id_comp, extToSinglePlusAddEquiv_apply] }
  have hFactor : (fun (a : ∀ i : ι, Ext.{u} OneB (TB i) (2 * (k - deg i))) ↦
      ∑ i : ι, (((Ext.mk₀ eOne.inv).comp ((a i).mapExactFunctor pb)
          (zero_add (2 * (k - deg i)))).comp
        (Ext.mk₀ (tr i)) (add_zero (2 * (k - deg i)))).comp (γ i)
          (show 2 * (k - deg i) + 2 * deg i = 2 * k by have := hdeg i; omega)) =
      eCod ∘ (fun f : P0 ⟶ L ↦ f ≫ Ψ) ∘ eDom := by
    funext a
    apply (extToSinglePlusAddEquiv OneP Target (2 * k)).injective
    dsimp only [Function.comp_apply, eCod, Equiv.coe_fn_mk]
    rw [AddEquiv.apply_symm_apply, map_sum]
    have hBiprod : eDom a ≫ Ψ =
        ∑ i : ι, extToSinglePlusShiftHom (a i) ((2 * deg i : ℕ) : ℤ) ((2 * k : ℕ) : ℤ)
          (by have := hdeg i; omega) ≫
            derivedSplittingSummand pf (adj.homEquiv _ _ (tr i)) (γ i) := by
      change biproduct.lift _ ≫ biproduct.desc _ = _
      rw [biproduct.lift_desc]; rfl
    rw [hBiprod]
    have hAdjAdd : (adjD.homEquiv P0 _).symm
        (∑ i : ι, extToSinglePlusShiftHom (a i) ((2 * deg i : ℕ) : ℤ) ((2 * k : ℕ) : ℤ)
          (by have := hdeg i; omega) ≫
            derivedSplittingSummand pf (adj.homEquiv _ _ (tr i)) (γ i)) =
        ∑ i : ι, (adjD.homEquiv P0 _).symm
          (extToSinglePlusShiftHom (a i) ((2 * deg i : ℕ) : ℤ) ((2 * k : ℕ) : ℤ)
            (by have := hdeg i; omega) ≫
            derivedSplittingSummand pf (adj.homEquiv _ _ (tr i)) (γ i)) := by
      rw [adjD.homEquiv_counit, Functor.map_sum, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ (adjD.homEquiv_counit _ _ _).symm
    rw [hAdjAdd, Preadditive.comp_sum, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hAdjTerm : (adjD.homEquiv P0 _).symm
        (extToSinglePlusShiftHom (a i) ((2 * deg i : ℕ) : ℤ) ((2 * k : ℕ) : ℤ)
          (by have := hdeg i; omega) ≫
          derivedSplittingSummand pf (adj.homEquiv _ _ (tr i)) (γ i)) =
        (mapDerivedCategoryPlus pb).map
          (extToSinglePlusShiftHom (a i) ((2 * deg i : ℕ) : ℤ) ((2 * k : ℕ) : ℤ)
            (by have := hdeg i; omega)) ≫
        (mapDerivedCategoryPlusSingleIso pb ((2 * deg i : ℕ) : ℤ)).hom.app (TB i) ≫
        (DerivedCategory.Plus.singleFunctor CP ((2 * deg i : ℕ) : ℤ)).map (tr i) ≫
        extToSinglePlusHom (γ i) := by
      dsimp only [derivedSplittingSummand]
      rw [adjD.homEquiv_naturality_left_symm,
        ← assoc ((DerivedCategory.Plus.singleFunctor CB ((2 * deg i : ℕ) : ℤ)).map _),
        adjD.homEquiv_naturality_right_symm,
        derivedPlusAdjunction_homEquiv_symm_single adj ((2 * deg i : ℕ) : ℤ) _ _
          (adj.homEquiv (TB i) (TP i) (tr i)), Equiv.symm_apply_apply, assoc]
    rw [hAdjTerm,
      reassoc_of% (mapDerivedCategoryPlus_extToSinglePlusShiftHom pb (a i)
        ((2 * deg i : ℕ) : ℤ) ((2 * k : ℕ) : ℤ) (by have := hdeg i; omega)),
      Iso.inv_hom_id_app_assoc,
      ← assoc, extToSinglePlusShiftHom_mk₀_comp eOne.inv ((a i).mapExactFunctor pb)
        ((2 * deg i : ℕ) : ℤ) ((2 * k : ℕ) : ℤ) (by have := hdeg i; omega),
      ← assoc, extToSinglePlusShiftHom_comp_mk₀ _ (tr i) ((2 * deg i : ℕ) : ℤ)
        ((2 * k : ℕ) : ℤ) (by have := hdeg i; omega),
      extToSinglePlusAddEquiv_apply]
    exact (extToSinglePlusShiftHom_comp_extToSinglePlusHom _ (γ i)
      (show 2 * (k - deg i) + 2 * deg i = 2 * k by have := hdeg i; omega)).symm
  exact hFactor ▸ eCod.bijective.comp (hBijΨ.comp eDom.bijective)
/-- **Abstract Non-Equivariant Homology Reduction**: detects truncated homology isomorphisms on a
`D^+` direct-sum splitting after applying an exact conservative functor `UB : CB ⥤ CB_et`. -/
theorem truncHomologyIso_of_forget {CB CP CB_et CP_et : Type*}
    [Category* CB] [Category* CP] [Category* CB_et] [Category* CP_et]
    [Abelian CB] [Abelian CP] [Abelian CB_et] [Abelian CP_et]
    [EnoughInjectives CP] [EnoughInjectives CP_et]
    [HasDerivedCategory CB] [HasDerivedCategory CP]
    [HasDerivedCategory CB_et] [HasDerivedCategory CP_et]
    [HasExt.{u} CP] [HasExt.{u} CP_et]
    (pfEq : CP ⥤ CB) (pfEt : CP_et ⥤ CB_et) (UB : CB ⥤ CB_et) (UP : CP ⥤ CP_et)
    [pfEq.Additive] [pfEt.Additive]
    [UB.Additive] [PreservesFiniteLimits UB] [PreservesFiniteColimits UB] [UB.ReflectsIsomorphisms]
    [UP.Additive] [PreservesFiniteLimits UP] [PreservesFiniteColimits UP]
    (ePF : pfEq ⋙ UB ≅ UP ⋙ pfEt)
    (Θ : pfEq.rightDerivedFunctorPlus ⋙ mapDerivedCategoryPlus UB ≅
      mapDerivedCategoryPlus UP ⋙ pfEt.rightDerivedFunctorPlus)
    (hΘ : ∀ (p : ℤ) (X : CP),
      (mapDerivedCategoryPlusSingleIso UB p).inv.app (pfEq.obj X) ≫
        (mapDerivedCategoryPlus UB).map (singlePlusRightDerivedComparison pfEq p X) ≫
        Θ.hom.app ((DerivedCategory.Plus.singleFunctor CP p).obj X) =
      (DerivedCategory.Plus.singleFunctor CB_et p).map (ePF.hom.app X) ≫
        singlePlusRightDerivedComparison pfEt p (UP.obj X) ≫
        pfEt.rightDerivedFunctorPlus.map ((mapDerivedCategoryPlusSingleIso UP p).inv.app X))
    (N k : ℕ)
    (TB : {j : Fin N // j.1 ≤ k} → CB) (TP : {j : Fin N // j.1 ≤ k} → CP) (Target : CP)
    (pushHom : ∀ j, TB j ⟶ pfEq.obj (TP j))
    (γ : ∀ j, Ext.{u} (TP j) Target (2 * j.1.1))
    (hCup : ∀ j : {j : Fin N // j.1 ≤ k},
      IsIso ((DerivedCategory.Plus.homologyFunctor CB_et ((2 * j.1.1 : ℕ) : ℤ)).map
        (derivedSplittingSummand pfEt (UB.map (pushHom j) ≫ ePF.hom.app (TP j))
          ((γ j).mapExactFunctor UP))))
    (hNeg : ∀ m : ℤ, m < 0 →
      IsZero ((DerivedCategory.Plus.homologyFunctor CB_et m).obj
        (pfEt.rightDerivedFunctorPlus.obj
          ((DerivedCategory.Plus.singleFunctor CP_et 0).obj (UP.obj Target)))))
    (hVan : ∀ q : ℕ, q ≤ 2 * k → (Odd q ∨ 2 * N ≤ q) →
      IsZero ((DerivedCategory.Plus.homologyFunctor CB_et (q : ℤ)).obj
        (pfEt.rightDerivedFunctorPlus.obj
          ((DerivedCategory.Plus.singleFunctor CP_et 0).obj (UP.obj Target))))) :
    ∀ m : ℤ, m ≤ ((2 * k : ℕ) : ℤ) →
      IsIso ((DerivedCategory.Plus.homologyFunctor CB m).map
        (biproduct.desc fun j : {j : Fin N // j.1 ≤ k} ↦
          derivedSplittingSummand pfEq (pushHom j) (γ j))) := by
  intro m hm
  let idx := {j : Fin N // j.1 ≤ k}
  let F_j (j : idx) := (DerivedCategory.Plus.singleFunctor CB ((2 * j.1.1 : ℕ) : ℤ)).obj (TB j)
  let F_et (j : idx) :=
    (DerivedCategory.Plus.singleFunctor CB_et ((2 * j.1.1 : ℕ) : ℤ)).obj (UB.obj (TB j))
  let Ψ := biproduct.desc fun j : idx ↦ derivedSplittingSummand pfEq (pushHom j) (γ j)
  let eB_m := (mapDerivedCategoryPlusHomologyIso UB m).app
  suffices hIsoU : IsIso ((DerivedCategory.Plus.homologyFunctor CB_et m).map
      ((mapDerivedCategoryPlus UB).map Ψ)) by
    have hnat := (mapDerivedCategoryPlusHomologyIso UB m).hom.naturality Ψ
    dsimp only [Functor.comp_map] at hnat
    have : IsIso (UB.map ((DerivedCategory.Plus.homologyFunctor CB m).map Ψ)) := by
      have : IsIso ((eB_m _).hom ≫ UB.map ((DerivedCategory.Plus.homologyFunctor CB m).map Ψ)) :=
        hnat ▸ inferInstance
      exact IsIso.of_isIso_comp_left (eB_m _).hom _
    exact isIso_of_reflects_iso _ UB
  let RHS_et := pfEt.rightDerivedFunctorPlus.obj
    ((DerivedCategory.Plus.singleFunctor CP_et 0).obj (UP.obj Target))
  let eRHS : (mapDerivedCategoryPlus UB).obj (pfEq.rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor CP 0).obj Target)) ≅ RHS_et :=
    Θ.app _ ≪≫ pfEt.rightDerivedFunctorPlus.mapIso
      ((mapDerivedCategoryPlusSingleIso UP 0).app Target)
  let eLHS : (⨁ F_et) ≅ (mapDerivedCategoryPlus UB).obj (⨁ F_j) :=
    (biproduct.mapIso fun j ↦
      ((mapDerivedCategoryPlusSingleIso UB ((2 * j.1.1 : ℕ) : ℤ)).app _).symm) ≪≫
      ((mapDerivedCategoryPlus UB).mapBiproduct F_j).symm
  let Ψ_et : (⨁ F_et) ⟶ RHS_et := eLHS.hom ≫ (mapDerivedCategoryPlus UB).map Ψ ≫ eRHS.hom
  suffices hΨ_et : IsIso ((DerivedCategory.Plus.homologyFunctor CB_et m).map Ψ_et) by
    dsimp only [Ψ_et] at hΨ_et; simp only [Functor.map_comp] at hΨ_et
    have : IsIso ((DerivedCategory.Plus.homologyFunctor CB_et m).map
        ((mapDerivedCategoryPlus UB).map Ψ) ≫
        (DerivedCategory.Plus.homologyFunctor CB_et m).map eRHS.hom) :=
      IsIso.of_isIso_comp_left ((DerivedCategory.Plus.homologyFunctor CB_et m).map eLHS.hom) _
    exact IsIso.of_isIso_comp_right _
      ((DerivedCategory.Plus.homologyFunctor CB_et m).map eRHS.hom)
  have hSummand_et (j : idx) : biproduct.ι F_et j ≫ Ψ_et =
      derivedSplittingSummand pfEt (UB.map (pushHom j) ≫ ePF.hom.app (TP j))
        ((γ j).mapExactFunctor UP) := by
    dsimp only [Ψ_et, eLHS, eRHS, Ψ]
    rw [Iso.trans_hom, biproduct.mapIso_hom, assoc, biproduct.ι_map_assoc,
      Iso.symm_hom, Iso.symm_hom, Functor.mapBiproduct_inv, biproduct.ι_desc_assoc,
      ← (mapDerivedCategoryPlus UB).map_comp_assoc, biproduct.ι_desc]
    dsimp only [derivedSplittingSummand, Iso.trans_hom, Functor.mapIso_hom]
    simp only [(mapDerivedCategoryPlus UB).map_comp, assoc]
    have hnat1 := (mapDerivedCategoryPlusSingleIso UB ((2 * j.1.1 : ℕ) : ℤ)).inv.naturality
      (pushHom j)
    have hnat2 := Θ.hom.naturality (extToSinglePlusHom (γ j))
    dsimp only [Functor.comp_map] at hnat1 hnat2
    rw [show ((mapDerivedCategoryPlusSingleIso UB ((2 * j.1.1 : ℕ) : ℤ)).app (TB j)).inv =
        (mapDerivedCategoryPlusSingleIso UB ((2 * j.1.1 : ℕ) : ℤ)).inv.app (TB j) from rfl,
      ← reassoc_of% hnat1,
      show (Θ.app ((DerivedCategory.Plus.singleFunctor CP 0).obj Target)).hom =
        Θ.hom.app ((DerivedCategory.Plus.singleFunctor CP 0).obj Target) from rfl,
      reassoc_of% hnat2]
    change _ ≫ (mapDerivedCategoryPlusSingleIso UB ((2 * j.1.1 : ℕ) : ℤ)).inv.app _ ≫
        (mapDerivedCategoryPlus UB).map (singlePlusRightDerivedComparison pfEq _ (TP j)) ≫
        Θ.hom.app ((DerivedCategory.Plus.singleFunctor CP
          ((2 * j.1.1 : ℕ) : ℤ)).obj (TP j)) ≫ _ = _
    rw [reassoc_of% (hΘ ((2 * j.1.1 : ℕ) : ℤ) (TP j)),
      ← pfEt.rightDerivedFunctorPlus.map_comp, ← pfEt.rightDerivedFunctorPlus.map_comp]
    have hExt : (mapDerivedCategoryPlusSingleIso UP ((2 * j.1.1 : ℕ) : ℤ)).inv.app _ ≫
        (mapDerivedCategoryPlus UP).map (extToSinglePlusHom (γ j)) ≫
        ((mapDerivedCategoryPlusSingleIso UP 0).app _).hom =
        extToSinglePlusHom ((γ j).mapExactFunctor UP) := by
      have h0 := mapDerivedCategoryPlus_extToSinglePlusShiftHom UP (γ j) 0
        ((2 * j.1.1 : ℕ) : ℤ) (add_zero _)
      rw [extToSinglePlusHom_eq_shift_zero, extToSinglePlusHom_eq_shift_zero] at h0
      change (mapDerivedCategoryPlusSingleIso UP ((2 * j.1.1 : ℕ) : ℤ)).inv.app (TP j) ≫
          (mapDerivedCategoryPlus UP).map (extToSinglePlusHom (γ j)) ≫
          (mapDerivedCategoryPlusSingleIso UP 0).hom.app Target = _
      rw [← assoc, h0, assoc, Iso.inv_hom_id_app]; exact comp_id _
    rw [hExt, Functor.map_comp, assoc]
  let Hm := DerivedCategory.Plus.homologyFunctor CB_et m
  have hSummandZero (j : idx) (hneq : m ≠ ((2 * j.1.1 : ℕ) : ℤ)) :
      IsZero (Hm.obj (F_et j)) := by
    by_cases hlt : m < ((2 * j.1.1 : ℕ) : ℤ)
    · exact DerivedCategory.Plus.isZero_homology_of_isGE (F_et j) ((2 * j.1.1 : ℕ) : ℤ) m hlt
    · exact DerivedCategory.Plus.isZero_homology_of_isLE (F_et j) ((2 * j.1.1 : ℕ) : ℤ) m
        (by omega)
  have hLZero (hne : ∀ j : idx, m ≠ ((2 * j.1.1 : ℕ) : ℤ)) :
      IsZero (Hm.obj (⨁ F_et)) := by
    refine IsZero.of_iso ?_ (Hm.mapBiproduct F_et)
    rw [IsZero.iff_id_eq_zero]; apply biproduct.hom_ext'; intro j
    exact (hSummandZero j (hne j)).eq_of_src _ _
  by_cases hneg : m < 0
  · exact ⟨⟨0, (hLZero fun j ↦ by omega).eq_of_src _ _, (hNeg m hneg).eq_of_src _ _⟩⟩
  · obtain ⟨q, rfl⟩ : ∃ q : ℕ, m = (q : ℤ) := ⟨m.toNat, by omega⟩
    by_cases hq : Odd q ∨ 2 * N ≤ q
    · exact ⟨⟨0,
        (hLZero fun j ↦ by rcases hq with ⟨t, rfl⟩ | hge <;> omega).eq_of_src _ _,
        (hVan q (by omega) hq).eq_of_src _ _⟩⟩
    · push Not at hq
      obtain ⟨j₀, rfl⟩ : ∃ j₀ : ℕ, q = 2 * j₀ := by
        obtain ⟨t, ht⟩ := hq.1; exact ⟨t, by omega⟩
      let j : idx := ⟨⟨j₀, by omega⟩, show j₀ ≤ k by omega⟩
      have hInjIso : IsIso (Hm.map (biproduct.ι F_et j)) := by
        let eB := Hm.mapBiproduct F_et
        have _ : HasFiniteBiproducts CB_et := Abelian.hasFiniteBiproducts
        have hι : IsIso (biproduct.ι (fun l : idx ↦ Hm.obj (F_et l)) j) := by
          refine ⟨⟨biproduct.π _ j, biproduct.ι_π_self _ j, ?_⟩⟩
          apply biproduct.hom_ext'; intro l
          by_cases hlj : l = j
          · subst hlj; simp
          · exact (hSummandZero l fun he ↦ hlj (Subtype.ext (Fin.ext (by
              have hj : j.1.1 = j₀ := rfl; omega)))).eq_of_src _ _
        have hcomp : biproduct.ι (fun l : idx ↦ Hm.obj (F_et l)) j ≫ eB.inv =
            Hm.map (biproduct.ι F_et j) := by
          dsimp only [eB]; rw [Functor.mapBiproduct_inv]; exact biproduct.ι_desc _ j
        exact hcomp ▸ inferInstance
      have hSumIso : IsIso (Hm.map (biproduct.ι F_et j ≫ Ψ_et)) := by
        rw [hSummand_et j]; exact hCup j
      rw [Hm.map_comp] at hSumIso
      exact IsIso.of_isIso_comp_left (Hm.map (biproduct.ι F_et j)) (Hm.map Ψ_et)
private lemma isIso_mid_of_comp {C : Type*} [Category* C] {A B D E : C}
    (e₁ : B ≅ A) (f : B ⟶ D) (e₂ : D ≅ E)
    (h : IsIso (e₁.inv ≫ f ≫ e₂.hom)) : IsIso f := by
  have : IsIso (e₁.inv ≫ (f ≫ e₂.hom)) := by simpa only [assoc] using h
  have : IsIso (f ≫ e₂.hom) := IsIso.of_isIso_comp_left e₁.inv (f ≫ e₂.hom)
  exact IsIso.of_isIso_comp_right f e₂.hom
/-- Combined abstract bijectivity reduction: reduces graded `Ext` bijectivity directly to
forgotten cup-map isomorphisms and higher-direct-image vanishing on `CB_et`. -/
private theorem bijective_extSum_of_forget {CB CP CB_et CP_et : Type*}
    [Category* CB] [Category* CP] [Category* CB_et] [Category* CP_et]
    [Abelian CB] [Abelian CP] [Abelian CB_et] [Abelian CP_et]
    [EnoughInjectives CP] [EnoughInjectives CP_et]
    [HasDerivedCategory CB] [HasDerivedCategory CP]
    [HasDerivedCategory CB_et] [HasDerivedCategory CP_et]
    [HasExt.{u} CB] [HasExt.{u} CP] [HasExt.{u} CP_et]
    {pb : CB ⥤ CP} {pfEq : CP ⥤ CB} (adj : pb ⊣ pfEq)
    [pb.Additive] [PreservesFiniteLimits pb] [PreservesFiniteColimits pb] [pfEq.Additive]
    (pfEt : CP_et ⥤ CB_et) [pfEt.Additive] [PreservesFiniteLimits pfEt]
    (UB : CB ⥤ CB_et) (UP : CP ⥤ CP_et)
    [UB.Additive] [PreservesFiniteLimits UB] [PreservesFiniteColimits UB] [UB.ReflectsIsomorphisms]
    [UP.Additive] [PreservesFiniteLimits UP] [PreservesFiniteColimits UP]
    (ePF : pfEq ⋙ UB ≅ UP ⋙ pfEt)
    (hAcyc : ∀ (I : CP) [Injective I] (q : ℕ),
      IsZero ((pfEt.rightDerived (q + 1)).obj (UP.obj I)))
    {OneB : CB} {OneP : CP} (eOne : pb.obj OneB ≅ OneP) (N k : ℕ)
    (TB : {j : Fin N // j.1 ≤ k} → CB) (TP : {j : Fin N // j.1 ≤ k} → CP) (Target : CP)
    (tr : ∀ j, pb.obj (TB j) ⟶ TP j)
    (pushHom : ∀ j, TB j ⟶ pfEq.obj (TP j))
    (hPush : ∀ j, adj.homEquiv (TB j) (TP j) (tr j) = pushHom j)
    (γ : ∀ j, Ext.{u} (TP j) Target (2 * j.1.1))
    (eL : ∀ j : {j : Fin N // j.1 ≤ k},
      (DerivedCategory.Plus.homologyFunctor CB_et ((2 * j.1.1 : ℕ) : ℤ)).obj
        ((DerivedCategory.Plus.singleFunctor CB_et ((2 * j.1.1 : ℕ) : ℤ)).obj
          (UB.obj (TB j))) ≅ UB.obj (TB j))
    (R : {j : Fin N // j.1 ≤ k} → CB_et)
    (eR : ∀ j : {j : Fin N // j.1 ≤ k},
      (DerivedCategory.Plus.homologyFunctor CB_et ((2 * j.1.1 : ℕ) : ℤ)).obj
        (pfEt.rightDerivedFunctorPlus.obj
          ((DerivedCategory.Plus.singleFunctor CP_et 0).obj (UP.obj Target))) ≅ R j)
    (hCup : ∀ j : {j : Fin N // j.1 ≤ k},
      IsIso (derivedSplittingCupHom pfEt (2 * j.1.1)
        (UB.map (pushHom j) ≫ ePF.hom.app (TP j))
        ((γ j).mapExactFunctor UP) (eL j) (eR j)))
    (hNeg : ∀ m : ℤ, m < 0 →
      IsZero ((DerivedCategory.Plus.homologyFunctor CB_et m).obj
        (pfEt.rightDerivedFunctorPlus.obj
          ((DerivedCategory.Plus.singleFunctor CP_et 0).obj (UP.obj Target)))))
    (hVan : ∀ q : ℕ, q ≤ 2 * k → (Odd q ∨ 2 * N ≤ q) →
      IsZero ((DerivedCategory.Plus.homologyFunctor CB_et (q : ℤ)).obj
        (pfEt.rightDerivedFunctorPlus.obj
          ((DerivedCategory.Plus.singleFunctor CP_et 0).obj (UP.obj Target)))))
    (m : ∀ j : {j : Fin N // j.1 ≤ k},
      Ext.{u} OneB (TB j) (2 * (k - j.1.1)) → Ext.{u} OneP (TP j) (2 * (k - j.1.1)))
    (hm : ∀ j x, m j x = ((Ext.mk₀ eOne.inv).comp (x.mapExactFunctor pb)
      (zero_add (2 * (k - j.1.1)))).comp (Ext.mk₀ (tr j)) (add_zero (2 * (k - j.1.1)))) :
    Function.Bijective
      (fun (a : ∀ j : {j : Fin N // j.1 ≤ k}, Ext.{u} OneB (TB j) (2 * (k - j.1.1))) ↦
        ∑ j : {j : Fin N // j.1 ≤ k}, (m j (a j)).comp (γ j)
          (show 2 * (k - j.1.1) + 2 * j.1.1 = 2 * k by have := j.2; omega)) := by
  have heq : (fun (a : ∀ j : {j : Fin N // j.1 ≤ k}, Ext.{u} OneB (TB j) (2 * (k - j.1.1))) ↦
      ∑ j : {j : Fin N // j.1 ≤ k}, (m j (a j)).comp (γ j)
        (show 2 * (k - j.1.1) + 2 * j.1.1 = 2 * k by have := j.2; omega)) =
      fun a ↦ ∑ j : {j : Fin N // j.1 ≤ k},
        (((Ext.mk₀ eOne.inv).comp ((a j).mapExactFunctor pb) (zero_add (2 * (k - j.1.1)))).comp
          (Ext.mk₀ (tr j)) (add_zero (2 * (k - j.1.1)))).comp (γ j)
          (show 2 * (k - j.1.1) + 2 * j.1.1 = 2 * k by have := j.2; omega) :=
    funext fun a ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hm]
  exact heq ▸ bijective_of_truncHomologyIso adj eOne k
    (fun j : {j : Fin N // j.1 ≤ k} ↦ j.1.1) (fun j ↦ j.2)
    TB TP Target tr γ (truncHomologyIso_of_forget pfEq pfEt UB UP ePF
      (derivedPushforwardCommIso pfEq pfEt UB UP ePF hAcyc)
      (singlePlusRightDerivedComparison_derivedPushforwardCommIso pfEq pfEt UB UP ePF hAcyc)
      N k TB TP Target (fun j ↦ adj.homEquiv (TB j) (TP j) (tr j)) γ
      (fun j ↦ by
        have h : IsIso ((DerivedCategory.Plus.homologyFunctor CB_et ((2 * j.1.1 : ℕ) : ℤ)).map
            (derivedSplittingSummand pfEt (UB.map (pushHom j) ≫ ePF.hom.app (TP j))
              ((γ j).mapExactFunctor UP))) :=
          isIso_mid_of_comp (eL j) _ (eR j) (hCup j)
        rw [← hPush j] at h; exact h)
      hNeg hVan)
private lemma bijective_of_sum_congr {ι : Type*} [Fintype ι] {A : ι → Type*} {M : Type*}
    [AddCommMonoid M] {F : (∀ i, A i) → M} {g₁ g₂ : ∀ i, A i → M}
    (hg : ∀ i x, g₁ i x = g₂ i x) (hF : ∀ a, F a = ∑ i, g₁ i (a i))
    (hBij : Function.Bijective (fun (a : ∀ i, A i) ↦ ∑ i, g₂ i (a i))) :
    Function.Bijective F :=
  (funext fun a ↦ (hF a).trans (Finset.sum_congr rfl fun i _ ↦ hg i (a i))).symm ▸ hBij
/-- Canonical identification `H^m(X[-m]) ≅ X` in `DerivedCategory.Plus C`. -/
@[expose] def singlePlusHomologyObjIso (C : Type*) [Category* C] [Abelian C] [HasDerivedCategory C]
    (m : ℤ) (X : C) :
    (DerivedCategory.Plus.homologyFunctor C m).obj
      ((DerivedCategory.Plus.singleFunctor C m).obj X) ≅ X :=
  ((Functor.associator (DerivedCategory.Plus.singleFunctor C m) DerivedCategory.Plus.ι
      (DerivedCategory.homologyFunctor C m)).symm ≪≫
    Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso C m) _ ≪≫
    DerivedCategory.singleFunctorCompHomologyFunctorIso C m).app X
section EquivForgetSplitting
variable {H : Type u} [Group H] {P B : Scheme.{u}} {ρP : H →* Aut P} {ρB : H →* Aut B}
  (π : P ⟶ B) (hπ : ∀ h, (ρP h).asIso.hom ≫ π = π ≫ (ρB h).asIso.hom)
  (n : ℕ) (hnB : IsUnit (n : Γ(B, ⊤))) (hnP : IsUnit (n : Γ(P, ⊤)))
  (ξ₁ : EquivTateCohom H P ρP n 2 1)
/-- Underlying non-equivariant abelian étale cup-product map on $B_{\mathrm{ét}}$ obtained by
forgetting the group action and module structure on the `j`-th splitting summand. -/
@[expose] def equivForgetHigherDirectImageCupHom (k j : ℕ) (hj : j ≤ k)
    [HasDerivedCategory (Sheaf B.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf P.smallEtaleTopology AddCommGrpCat.{u})] :
    (equivModForgetAb H B ρB n).obj (tateTwistEquivSheaf H B ρB n (k - j)) ⟶
      (π.smallEtaleHigherDirectImage (2 * j)).obj
        ((equivModForgetAb H P ρP n).obj (tateTwistEquivSheaf H P ρP n k)) :=
  derivedSplittingCupHom (π.smallEtalePushforward AddCommGrpCat.{u}) (2 * j)
    ((equivModForgetAb H B ρB n).map (equivTateTwistPushforwardHom π hπ n (k - j)) ≫
      (equivPushforwardForgetAbIso π hπ n).hom.app (tateTwistEquivSheaf H P ρP n (k - j)))
    ((equivPowerExtClass n hnP ξ₁ k j hj).mapExactFunctor (equivModForgetAb H P ρP n))
    (singlePlusHomologyObjIso (Sheaf B.smallEtaleTopology AddCommGrpCat.{u}) ((2 * j : ℕ) : ℤ)
      ((equivModForgetAb H B ρB n).obj (tateTwistEquivSheaf H B ρB n (k - j))))
    (((π.smallEtalePushforward AddCommGrpCat.{u}).singleZeroCompRightDerivedPlusCohomologyIso
      (2 * j)).app ((equivModForgetAb H P ρP n).obj (tateTwistEquivSheaf H P ρP n k)))
private lemma equivEvenTateOf_mul_apply_pow (k j : ℕ) (hj : j ≤ k)
    (x : EquivTateCohom H P ρP n (2 * (k - j)) (k - j)) :
    (equivEvenTateOf H P ρP n hnP (k - j) x * equivEvenTateOf H P ρP n hnP 1 ξ₁ ^ j) k =
      x.comp (equivPowerExtClass n hnP ξ₁ k j hj) (by omega) := by
  have hfe := exact_tensorLeft_of_isEquivStalkwiseFlat (ZModULift.{u} n)
    (isEquivStalkwiseFlat_tateTwistEquivSheaf H P ρP n hnP (k - j))
  have _ := hfe.1; have _ := hfe.2
  have hsub : k - j + j = k := Nat.sub_add_cancel hj
  have hmul : equivEvenTateOf H P ρP n hnP (k - j) x * equivEvenTateOf H P ρP n hnP 1 ξ₁ ^ j =
      equivEvenTateOf H P ρP n hnP (k - j + j)
        (equivTateCup H P ρP n hnP (Nat.mul_add 2 (k - j) j).symm rfl x
          (equivTatePow n hnP ξ₁ j)) :=
    (congrArg (equivEvenTateOf H P ρP n hnP (k - j) x * ·)
      (equivEvenTateOf_equivTatePow n hnP ξ₁ j).symm).trans
      (equivEvenTateOf_mul H P ρP n hnP x (equivTatePow n hnP ξ₁ j))
  have hstep : ∀ (m : ℕ) (hm : m = k) (hadd : k - j + j = m),
      (equivEvenTateOf H P ρP n hnP m
        (equivTateCup H P ρP n hnP (show 2 * (k - j) + 2 * j = 2 * m by omega) hadd x
          (equivTatePow n hnP ξ₁ j))) k =
      x.comp (@extTensorMulClass _ _ _ _ _ (tateTwistEquivSheaf H P ρP n (k - j)) _ _
        (tateTwistEquivMulIsoOfEq H P ρP n (hadd.trans hm)).hom (2 * j)
        (equivTatePow n hnP ξ₁ j) (tensoringLeft_additive _) hfe.1 hfe.2) (by omega) := by
    rintro m rfl hadd
    exact (DirectSum.of_eq_same m _).trans <|
      (equivTateCup_apply H P ρP n hnP _ hadd x _).trans <|
        yonedaExtCup_comp_mk₀_eq (tateTwistEquivMulIsoOfEq H P ρP n hadd).hom _ x _
  exact (congrArg (fun z : EquivEvenTateRing H P ρP n hnP ↦ z k) hmul).trans
    (hstep (k - j + j) hsub rfl)
private lemma equivLerayHirschGraded_term (N k : ℕ) (j : {j : Fin N // j.1 ≤ k})
    (x : EquivEvenTateComp H B ρB n hnB (k - j.1.1)) :
    let pb := (equivBaseChangeFunctor π hπ).sheafPullback (ModuleCat.{u} (ZModULift.{u} n))
      (equivEtaleTopology H B ρB) (equivEtaleTopology H P ρP)
    (equivEvenTatePullback π hπ n hnB hnP (equivEvenTateOf H B ρB n hnB (k - j.1.1) x) *
      equivEvenTateOf H P ρP n hnP 1 ξ₁ ^ j.1.1) k =
    (equivTateMap pb (muModPullbackHom π hπ n) (2 * (k - j.1.1)) (k - j.1.1) x).comp
      (equivPowerExtClass n hnP ξ₁ k j.1.1 j.2)
      (show 2 * (k - j.1.1) + 2 * j.1.1 = 2 * k by have := j.2; omega) :=
  (congrArg (fun z : EquivEvenTateRing H P ρP n hnP ↦ (z * _ ^ j.1.1) k)
    (equivEvenTateMap_of _ (muModPullbackHom π hπ n) hnB hnP (k - j.1.1) x)).trans
    (equivEvenTateOf_mul_apply_pow n hnP ξ₁ k j.1.1 j.2 _)
private theorem bijective_extSum_equiv
    [HasDerivedCategory (EquivModSheaf H B ρB (ZModULift.{u} n))]
    [HasDerivedCategory (EquivModSheaf H P ρP (ZModULift.{u} n))]
    [HasDerivedCategory (Sheaf B.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf P.smallEtaleTopology AddCommGrpCat.{u})]
    (N k : ℕ)
    (hCup : ∀ (j : Fin N) (hj : j.1 ≤ k),
      IsIso (equivForgetHigherDirectImageCupHom π hπ n hnP ξ₁ k j.1 hj))
    (hVan : ∀ q : ℕ, q ≤ 2 * k → (Odd q ∨ 2 * N ≤ q) →
      IsZero ((π.smallEtaleHigherDirectImage q).obj
        ((equivModForgetAb H P ρP n).obj (tateTwistEquivSheaf H P ρP n k)))) :
    let pb := (equivBaseChangeFunctor π hπ).sheafPullback (ModuleCat.{u} (ZModULift.{u} n))
      (equivEtaleTopology H B ρB) (equivEtaleTopology H P ρP)
    Function.Bijective
      (fun (a : ∀ j : {j : Fin N // j.1 ≤ k}, EquivEvenTateComp H B ρB n hnB (k - j.1.1)) ↦
        ∑ j : {j : Fin N // j.1 ≤ k},
          (equivTateMap pb (muModPullbackHom π hπ n) (2 * (k - j.1.1)) (k - j.1.1) (a j)).comp
            (equivPowerExtClass n hnP ξ₁ k j.1.1 j.2)
            (show 2 * (k - j.1.1) + 2 * j.1.1 = 2 * k by have := j.2; omega)) := by
  let u := equivBaseChangeFunctor π hπ
  let pb := u.sheafPullback (ModuleCat.{u} (ZModULift.{u} n))
    (equivEtaleTopology H B ρB) (equivEtaleTopology H P ρP)
  let adj := u.sheafAdjunctionContinuous (ModuleCat.{u} (ZModULift.{u} n))
    (equivEtaleTopology H B ρB) (equivEtaleTopology H P ρP)
  let idx := {j : Fin N // j.1 ≤ k}
  let pf := π.smallEtalePushforward AddCommGrpCat.{u}
  exact bijective_extSum_of_forget adj pf
    (equivModForgetAb H B ρB n) (equivModForgetAb H P ρP n)
    (equivPushforwardForgetAbIso π hπ n)
    (fun I _ q ↦ isZero_higherDirectImage_succ_equivModForgetAb_injective π n I q)
    (asIso (η pb)) N k
    (fun j : idx ↦ tateTwistEquivSheaf H B ρB n (k - j.1.1))
    (fun j : idx ↦ tateTwistEquivSheaf H P ρP n (k - j.1.1))
    (tateTwistEquivSheaf H P ρP n k)
    (fun j : idx ↦ tateTwistTransition pb (muModPullbackHom π hπ n) (k - j.1.1))
    (fun j : idx ↦ equivTateTwistPushforwardHom π hπ n (k - j.1.1))
    (fun _ ↦ rfl)
    (fun j : idx ↦ equivPowerExtClass n hnP ξ₁ k j.1.1 j.2)
    (fun j : idx ↦ singlePlusHomologyObjIso (Sheaf B.smallEtaleTopology AddCommGrpCat.{u})
      ((2 * j.1.1 : ℕ) : ℤ)
      ((equivModForgetAb H B ρB n).obj (tateTwistEquivSheaf H B ρB n (k - j.1.1))))
    (fun j : idx ↦ (π.smallEtaleHigherDirectImage (2 * j.1.1)).obj
      ((equivModForgetAb H P ρP n).obj (tateTwistEquivSheaf H P ρP n k)))
    (fun j : idx ↦ (pf.singleZeroCompRightDerivedPlusCohomologyIso (2 * j.1.1)).app
      ((equivModForgetAb H P ρP n).obj (tateTwistEquivSheaf H P ρP n k)))
    (fun j ↦ hCup j.1 j.2)
    (fun m hm ↦ pf.isZero_rightDerivedPlusCohomology_single_of_lt _ hm)
    (fun q hqk hq ↦ (hVan q hqk hq).of_iso
      ((pf.singleZeroCompRightDerivedPlusCohomologyIso q).app _))
    (fun j x ↦ equivTateMap pb (muModPullbackHom π hπ n) (2 * (k - j.1.1)) (k - j.1.1) x)
    (fun _ _ ↦ rfl)
/-- **Non-Equivariant Reduction Theorem**: `equivLerayHirschGraded π hπ n hnB hnP ξ₁ N k` is
bijective whenever on the underlying non-equivariant small étale sites, each
`equivForgetHigherDirectImageCupHom` (`j < N, j ≤ k`) is an isomorphism and
`R^q π_*^{ét}(U_P(μ_{n, P}^{⊗ k})) = 0` for all `q ≤ 2k` with `Odd q ∨ 2 * N ≤ q`. -/
theorem bijective_equivLerayHirschGraded_of_forget (N k : ℕ)
    (hCup : ∀ (j : Fin N) (hj : j.1 ≤ k),
      let _ := HasDerivedCategory.standard (Sheaf B.smallEtaleTopology AddCommGrpCat.{u})
      let _ := HasDerivedCategory.standard (Sheaf P.smallEtaleTopology AddCommGrpCat.{u})
      IsIso (equivForgetHigherDirectImageCupHom π hπ n hnP ξ₁ k j.1 hj))
    (hVan : ∀ q : ℕ, q ≤ 2 * k → (Odd q ∨ 2 * N ≤ q) →
      IsZero ((π.smallEtaleHigherDirectImage q).obj
        ((equivModForgetAb H P ρP n).obj (tateTwistEquivSheaf H P ρP n k)))) :
    Function.Bijective (equivLerayHirschGraded π hπ n hnB hnP ξ₁ N k) :=
  let _ := HasDerivedCategory.standard (EquivModSheaf H B ρB (ZModULift.{u} n))
  let _ := HasDerivedCategory.standard (EquivModSheaf H P ρP (ZModULift.{u} n))
  let _ := HasDerivedCategory.standard (Sheaf B.smallEtaleTopology AddCommGrpCat.{u})
  let _ := HasDerivedCategory.standard (Sheaf P.smallEtaleTopology AddCommGrpCat.{u})
  bijective_of_sum_congr
    (equivLerayHirschGraded_term π hπ n hnB hnP ξ₁ N k)
    (fun a ↦ DirectSum.sum_apply (Finset.univ : Finset {j : Fin N // j.1 ≤ k})
      (fun j ↦ equivEvenTatePullback π hπ n hnB hnP
        (equivEvenTateOf H B ρB n hnB (k - j.1.1) (a j)) *
        equivEvenTateOf H P ρP n hnP 1 ξ₁ ^ j.1.1) k)
    (bijective_extSum_equiv π hπ n hnB hnP ξ₁ N k hCup hVan)
end EquivForgetSplitting
end PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivLeraySpec
