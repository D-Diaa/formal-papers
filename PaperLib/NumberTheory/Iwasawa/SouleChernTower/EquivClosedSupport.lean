/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.EtaleSheafExcision
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivLerayHirsch
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivProjAction
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivTateRing


/-!
# Equivariant Closed-Support Pushforward and Projection Formula

Following A. Grothendieck (*Bull. Soc. Math. France* **86** (1958), 137–154; SGA 4 IV/VII–VIII),
W. Fulton (*Intersection Theory*, 2nd ed., Springer, 1998, Ch. 3), P. Berthelot–A. Grothendieck–
L. Illusie (SGA 6, LNM **225**, 1971), J. S. Milne (*Étale Cohomology*, 1980, Ch. II–III), and
C. Soulé (*Invent. Math.* **55** (1979), 251–295), this module proves unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Equivariant coinduction `equivCoInd` right adjoint to `equivSheafForget`, and base-change
   compatibility of `EquivModSheaf` pushforward and pullback with small-étale `Ab` sheaves.
2. Exactness of equivariant finite/closed pushforward `i_*`, vanishing of stalks outside
   `Set.range i`, and stalkwise isomorphism of the unit `M ⟶ i_* i^* M` along `Set.range i`.
3. Stalkwise flatness of `Λ_Z = i_* 𝟙_Z`, exactness of `Λ_Z ⊗ -`, and the equivariant closed
   projection formula `Λ_Z ⊗ M ≅ i_* (i^* M)`.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.BraidedCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal Abelian
  Opposite AlgebraicGeometry AlgebraicGeometry.Scheme TauCeti TauCeti.AlgebraicGeometry.Scheme
  PaperLib.AlgebraicGeometry.Cohomology.Etale
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivProjAction
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivTateRing
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivLerayHirsch
  PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleSite
  PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleTopos
  PaperLib.NumberTheory.Iwasawa.SouleChernTower.EtaleYonedaCup
open scoped TensorProduct ZeroObject BigOperators

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivClosedSupport

universe u

private abbrev Ab := AddCommGrpCat.{u}
private abbrev ESite := @EquivEtaleSite
private abbrev ETop := @equivEtaleTopology
private abbrev EBC := @equivBaseChangeFunctor
private abbrev ModSh := @EquivModSheaf
private abbrev MMod (n : ℕ) := ModuleCat.{u} (ZModULift.{u} n)
private abbrev S2P := @sheafToPresheaf
private abbrev cA := @congrArg
private abbrev cH := @ConcreteCategory.congr_hom

private lemma sh_ext {C A : Type*} [Category* C] [Category* A] {J : GrothendieckTopology C}
    {F G : Sheaf J A} {f g : F ⟶ G} (h : ∀ V, f.hom.app V = g.hom.app V) : f = g :=
  ObjectProperty.hom_ext _ <| NatTrans.ext <| funext h
private lemma ab_ext {A B : Ab.{u}} {f g : A ⟶ B} (h : ∀ x, f.hom x = g.hom x) : f = g :=
  AddCommGrpCat.hom_ext (AddMonoidHom.ext h)
private lemma sh_map_comp {C : Type*} [Category* C] (F : Cᵒᵖ ⥤ Ab.{u}) {U V W : C}
    (f : U ⟶ V) (g : V ⟶ W) (s : F.obj (op W)) :
    (F.map f.op).hom ((F.map g.op).hom s) = (F.map (f ≫ g).op).hom s := by
  rw [op_comp, F.map_comp]; rfl
private lemma sh_map_id {C : Type*} [Category* C] (F : Cᵒᵖ ⥤ Ab.{u}) {U : C} (s : F.obj (op U)) :
    (F.map (𝟙 U).op).hom s = s := by rw [op_id, F.map_id]; rfl
private lemma aut_hom_comp {X : Scheme.{u}} {H : Type u} [Group H] (ρ : H →* Aut X) (a b : H) :
    (ρ a).asIso.hom ≫ (ρ b).asIso.hom = (ρ (b * a)).asIso.hom := by rw [map_mul, Aut.mul_asIso]; rfl
private lemma aut_hom_one {X : Scheme.{u}} {H : Type u} [Group H] (ρ : H →* Aut X) :
    (ρ 1).asIso.hom = 𝟙 X := by rw [map_one, Aut.one_asIso]; rfl
private lemma etale_hom_ext {X : Scheme.{u}} {U V : X.Etale} {f g : U ⟶ V} (h : f.left = g.left) :
    f = g := (Scheme.Etale.forget X).map_injective (Over.OverMorphism.ext h)
private lemma zmodULift_nsmul (n : ℕ) {M : Type u} [AddCommGroup M] [Module (ZModULift.{u} n) M]
    (k : ℕ) (m : M) : (k : ZModULift.{u} n) • m = k • m := by rw [← nsmul_one, smul_assoc, one_smul]
@[instance_reducible]
private def zmodULiftMod (n : ℕ) (A : Type u) [AddCommGroup A] (hn : ∀ x : A, n • x = 0) :
    Module (ZModULift.{u} n) A :=
  let _ : Module (ZMod n) A := zmodModuleOfNsmulZero n hn
  Module.compHom A ULift.ringEquiv.toRingHom
private def mkZModObj (n : ℕ) (A : Type u) [AddCommGroup A] (hn : ∀ x : A, n • x = 0) :
    MMod.{u} n := let _ := zmodULiftMod n A hn; ModuleCat.of (ZModULift.{u} n) A
private def mkZModHom (n : ℕ) {A B : MMod.{u} n} (g : (A : Type u) →+ (B : Type u)) : A ⟶ B :=
  ModuleCat.ofHom
    { toFun := g
      map_add' := g.map_add'
      map_smul' := fun r x ↦ by
        obtain ⟨k, hk⟩ := ZMod.intCast_surjective r.down
        have hr : r = (k : ZModULift.{u} n) := ULift.ext (by simpa using hk.symm)
        rw [hr, RingHom.id_apply, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul] }

/-! ### 1. Coinduction, Equivariant Closed Pushforward Exactness, and Projection Formula -/

section CoinductionAndForget
variable {H : Type u} [Group H]
section SingleSpace
variable (H) (X : Scheme.{u}) (ρ : H →* Aut X)

private def twistEtaleObj (h : H) (U : X.Etale) : X.Etale :=
  have := U.prop; Scheme.Etale.mk (U.hom ≫ (ρ h).asIso.hom)
private lemma eqToHom_twist_left {U : X.Etale} {a b : H} (h : a = b) :
    (eqToHom (cA (fun k ↦ twistEtaleObj H X ρ k U) h)).left = 𝟙 U.left := by subst h; rfl
private def twistEtaleFunctor (h : H) : X.Etale ⥤ X.Etale where
  obj U := twistEtaleObj H X ρ h U
  map {U V} ψ := mkEtaleHom X ψ.left (by
    change ψ.left ≫ V.hom ≫ (ρ h).asIso.hom = U.hom ≫ (ρ h).asIso.hom
    rw [← assoc, MorphismProperty.Over.w ψ])
  map_id _ := etale_hom_ext rfl; map_comp _ _ := etale_hom_ext rfl
private def twistEtaleEquiv (h : H) : X.Etale ≌ X.Etale where
  functor := twistEtaleFunctor H X ρ h; inverse := twistEtaleFunctor H X ρ h⁻¹
  unitIso := NatIso.ofComponents (fun U ↦
    { hom := mkEtaleHom X (𝟙 U.left) (by
        change 𝟙 U.left ≫ (U.hom ≫ (ρ h).asIso.hom) ≫ (ρ h⁻¹).asIso.hom = U.hom
        rw [id_comp, assoc, aut_hom_comp, inv_mul_cancel, aut_hom_one, comp_id])
      inv := mkEtaleHom X (𝟙 U.left) (by
        change 𝟙 U.left ≫ U.hom = (U.hom ≫ (ρ h).asIso.hom) ≫ (ρ h⁻¹).asIso.hom
        rw [id_comp, assoc, aut_hom_comp, inv_mul_cancel, aut_hom_one, comp_id])
      hom_inv_id := etale_hom_ext (id_comp _), inv_hom_id := etale_hom_ext (id_comp _) })
    fun _ ↦ etale_hom_ext ((comp_id _).trans (id_comp _).symm)
  counitIso := NatIso.ofComponents (fun U ↦
    { hom := mkEtaleHom X (𝟙 U.left) (by
        change 𝟙 U.left ≫ U.hom = (U.hom ≫ (ρ h⁻¹).asIso.hom) ≫ (ρ h).asIso.hom
        rw [id_comp, assoc, aut_hom_comp, mul_inv_cancel, aut_hom_one, comp_id])
      inv := mkEtaleHom X (𝟙 U.left) (by
        change 𝟙 U.left ≫ (U.hom ≫ (ρ h⁻¹).asIso.hom) ≫ (ρ h).asIso.hom = U.hom
        rw [id_comp, assoc, aut_hom_comp, mul_inv_cancel, aut_hom_one, comp_id])
      hom_inv_id := etale_hom_ext (id_comp _), inv_hom_id := etale_hom_ext (id_comp _) })
    fun _ ↦ etale_hom_ext ((comp_id _).trans (id_comp _).symm)
  functor_unitIso_comp _ := etale_hom_ext (id_comp _)
private lemma isContinuous_twistEtale (h : H) :
    (twistEtaleFunctor H X ρ h).IsContinuous X.smallEtaleTopology X.smallEtaleTopology := by
  have hcov : CoverPreserving X.smallEtaleTopology X.smallEtaleTopology
      (twistEtaleFunctor H X ρ h) := ⟨fun {U S} hS ↦ by
    rw [mem_smallEtaleTopology_iff] at hS ⊢; intro u; obtain ⟨V, ψ, v, hψ, hv⟩ := hS u
    exact ⟨(twistEtaleFunctor H X ρ h).obj V, (twistEtaleFunctor H X ρ h).map ψ, v,
      ⟨V, ψ, 𝟙 _, hψ, (id_comp _).symm⟩, hv⟩⟩
  have : PreservesFiniteLimits (twistEtaleFunctor H X ρ h) :=
    ((twistEtaleEquiv H X ρ h).symm.toAdjunction.rightAdjoint_preservesLimits.{0, 0}
      ).preservesFiniteLimits
  have : RepresentablyFlat (twistEtaleFunctor H X ρ h) := flat_of_preservesFiniteLimits _
  exact Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ _) hcov
private def twistHomOfEquiv {U V : ESite H X ρ} (k : H) (ψ : U ⟶ V) :
    twistEtaleObj H X ρ k U.toEtale ⟶ twistEtaleObj H X ρ (k * ψ.groupElem⁻¹) V.toEtale :=
  mkEtaleHom X ψ.left (by
    change ψ.left ≫ V.toEtale.hom ≫ (ρ (k * ψ.groupElem⁻¹)).asIso.hom =
      U.toEtale.hom ≫ (ρ k).asIso.hom
    rw [← assoc, ← ψ.w, assoc, aut_hom_comp, mul_assoc, inv_mul_cancel, mul_one])
private lemma twistObj_cast_eval {U : X.Etale} {a b : H} (h : a = b) (G : X.Etaleᵒᵖ ⥤ Ab.{u})
    (s : ∀ k : H, G.obj (op (twistEtaleObj H X ρ k U)))
    (ψ : twistEtaleObj H X ρ b U ⟶ twistEtaleObj H X ρ a U) (hψ : ψ.left = 𝟙 U.left) :
    (G.map ψ.op).hom (s a) = s b := by
  subst h; exact (cH (cA (fun θ : _ ⟶ _ ↦ G.map θ.op) (etale_hom_ext hψ)) (s a)).trans
    (sh_map_id G (s a))
private def equivCoIndPre (G : Sheaf X.smallEtaleTopology Ab.{u}) :
    (ESite H X ρ)ᵒᵖ ⥤ Ab.{u} where
  obj U := AddCommGrpCat.of (∀ k : H, G.obj.obj (op (twistEtaleObj H X ρ k U.unop.toEtale)))
  map {V U} ψ := AddCommGrpCat.ofHom
    { toFun := fun s k ↦ (G.obj.map (twistHomOfEquiv H X ρ k ψ.unop).op).hom
        (s (k * ψ.unop.groupElem⁻¹))
      map_zero' := funext fun _ ↦ map_zero _, map_add' := fun _ _ ↦ funext fun _ ↦ map_add .. }
  map_id U := ab_ext fun s ↦ funext fun k ↦ twistObj_cast_eval H X ρ (by simp) G.obj s _ rfl
  map_comp {W V U} ψ₂ ψ₁ := ab_ext fun s ↦ funext fun k ↦ by
    have hmul : k * (ψ₁.unop ≫ ψ₂.unop).groupElem⁻¹ =
        k * ψ₁.unop.groupElem⁻¹ * ψ₂.unop.groupElem⁻¹ := by
      change k * (ψ₂.unop.groupElem * ψ₁.unop.groupElem)⁻¹ = _; rw [mul_inv_rev, mul_assoc]
    let e : twistEtaleObj H X ρ (k * ψ₁.unop.groupElem⁻¹ * ψ₂.unop.groupElem⁻¹) W.unop.toEtale ⟶
        twistEtaleObj H X ρ (k * (ψ₁.unop ≫ ψ₂.unop).groupElem⁻¹) W.unop.toEtale :=
      eqToHom (cA (fun h ↦ twistEtaleObj H X ρ h W.unop.toEtale) hmul.symm)
    have hfac : twistHomOfEquiv H X ρ k (ψ₁.unop ≫ ψ₂.unop) =
        (twistHomOfEquiv H X ρ k ψ₁.unop ≫
          twistHomOfEquiv H X ρ (k * ψ₁.unop.groupElem⁻¹) ψ₂.unop) ≫ e :=
      etale_hom_ext <| (comp_id (ψ₁.unop.left ≫ ψ₂.unop.left)).symm.trans <|
        cA ((ψ₁.unop.left ≫ ψ₂.unop.left) ≫ ·) (eqToHom_twist_left H X ρ hmul.symm).symm
    exact (cH (cA (fun θ : _ ⟶ _ ↦ G.obj.map θ.op) hfac) _).trans <|
      (sh_map_comp G.obj _ e _).symm.trans <| (cA (G.obj.map _).hom
        (twistObj_cast_eval H X ρ hmul G.obj s e (eqToHom_twist_left H X ρ hmul.symm))).trans
        (sh_map_comp G.obj _ _ _).symm
private lemma isSheaf_equivCoIndPre (G : Sheaf X.smallEtaleTopology Ab.{u}) :
    Presheaf.IsSheaf (ETop H X ρ) (equivCoIndPre H X ρ G) := by
  have hsh : ∀ k : H, Presheaf.IsSheaf X.smallEtaleTopology
      ((twistEtaleFunctor H X ρ k).op ⋙ G.obj) := fun k ↦
    have := isContinuous_twistEtale H X ρ k
    ((twistEtaleFunctor H X ρ k).sheafPushforwardContinuous Ab.{u} X.smallEtaleTopology
      X.smallEtaleTopology |>.obj G).2
  have hmap (k : H) {U V : X.Etale} (ψ : V ⟶ U)
      (s : ∀ h : H, G.obj.obj (op (twistEtaleObj H X ρ h U))) :
      (((forgetActionFunctor H X ρ).op ⋙ equivCoIndPre H X ρ G).map ψ.op).hom s k =
        (G.obj.map ((twistEtaleFunctor H X ρ k).map ψ).op).hom (s k) := by
    have hk : k * ((forgetActionFunctor H X ρ).map ψ).groupElem⁻¹ = k := by simp
    let e : twistEtaleObj H X ρ k U ⟶
        twistEtaleObj H X ρ (k * ((forgetActionFunctor H X ρ).map ψ).groupElem⁻¹) U :=
      eqToHom (cA (fun h ↦ twistEtaleObj H X ρ h U) hk.symm)
    have hfac : twistHomOfEquiv H X ρ k ((forgetActionFunctor H X ρ).map ψ) =
        (twistEtaleFunctor H X ρ k).map ψ ≫ e := etale_hom_ext <| (comp_id ψ.left).symm.trans <|
      cA (ψ.left ≫ ·) (eqToHom_twist_left H X ρ (U := U) hk.symm).symm
    exact (cH (cA (fun θ : _ ⟶ _ ↦ G.obj.map θ.op) hfac) _).trans <|
      (sh_map_comp G.obj _ e _).symm.trans <| cA (G.obj.map _).hom
        (twistObj_cast_eval H X ρ hk G.obj s e (eqToHom_twist_left H X ρ (U := U) hk.symm))
  rw [isSheaf_equivEtaleTopology_iff_cat]; intro A U S hS x hx
  let πk (k : H) (V : X.Etale) :
      ((forgetActionFunctor H X ρ).op ⋙ equivCoIndPre H X ρ G).obj (op V) ⟶
        ((twistEtaleFunctor H X ρ k).op ⋙ G.obj).obj (op V) :=
    AddCommGrpCat.ofHom { toFun := fun s ↦ s k, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let hfam (k : H) : Presieve.FamilyOfElements
      (((twistEtaleFunctor H X ρ k).op ⋙ G.obj) ⋙ coyoneda.obj (op A)) S :=
    fun V f hf ↦ x f hf ≫ πk k V
  have hcomp (k : H) : (hfam k).Compatible := fun {Y₁ Y₂ Z} g₁ g₂ f₁ f₂ h₁ h₂ hcomm ↦
    ab_ext fun a ↦ by
      have h := cA (fun s : ∀ h, _ ↦ s k) (cH (hx g₁ g₂ h₁ h₂ hcomm) a)
      dsimp only [Functor.comp_map, coyoneda, hfam, πk]
      exact (hmap k g₁ _).symm.trans (h.trans (hmap k g₂ _))
  choose a ha huniq using fun k ↦ hsh k A S hS (hfam k) (hcomp k)
  refine ⟨AddCommGrpCat.ofHom
      { toFun := fun z k ↦ (a k).hom z
        map_zero' := funext fun k ↦ map_zero (a k).hom
        map_add' := fun z₁ z₂ ↦ funext fun k ↦ map_add (a k).hom z₁ z₂ },
    fun V f hf ↦ ab_ext fun z ↦ funext fun k ↦ by
      have hk := cH (ha k f hf) z
      dsimp only [Functor.comp_map, coyoneda, hfam, πk] at hk ⊢; exact (hmap k f _).trans hk,
    fun y hy ↦ ab_ext fun z ↦ funext fun k ↦
      cH (huniq k (y ≫ πk k U) fun V f hf ↦ ab_ext fun w ↦ by
        have hk := cA (fun s : ∀ h, _ ↦ s k) (cH (hy f hf) w)
        dsimp only [Functor.comp_map, coyoneda, hfam, πk] at hk ⊢
        exact (hmap k f _).symm.trans hk) z⟩

/-- Coinduction right adjoint `Sheaf X.smallEtaleTopology Ab ⥤ Sheaf (equivEtaleTopology H X ρ) Ab`
to `equivSheafForget H X ρ Ab`. -/
def equivCoInd : Sheaf X.smallEtaleTopology AddCommGrpCat.{u} ⥤
    Sheaf (equivEtaleTopology H X ρ) AddCommGrpCat.{u} where
  obj G := ⟨equivCoIndPre H X ρ G, isSheaf_equivCoIndPre H X ρ G⟩
  map α := ⟨⟨fun U ↦ AddCommGrpCat.ofHom
      { toFun := fun s k ↦ (α.hom.app (op (twistEtaleObj H X ρ k U.unop.toEtale))).hom (s k)
        map_zero' := funext fun _ ↦ map_zero _, map_add' := fun _ _ ↦ funext fun _ ↦ map_add .. },
    fun {_ _} ψ ↦ ab_ext fun s ↦ funext fun k ↦
      cH (α.hom.naturality (twistHomOfEquiv H X ρ k ψ.unop).op) (s (k * ψ.unop.groupElem⁻¹))⟩⟩
  map_id _ := sh_ext fun _ ↦ ab_ext fun _ ↦ funext fun _ ↦ rfl
  map_comp _ _ := sh_ext fun _ ↦ ab_ext fun _ ↦ funext fun _ ↦ rfl

private def twistShiftHom (U : ESite H X ρ) (k : H) : ⟨twistEtaleObj H X ρ k U.toEtale⟩ ⟶ U where
  groupElem := k⁻¹; left := 𝟙 U.toEtale.left
  w := by change (U.toEtale.hom ≫ (ρ k).asIso.hom) ≫ (ρ k⁻¹).asIso.hom = 𝟙 _ ≫ U.toEtale.hom
          rw [id_comp, assoc, aut_hom_comp, inv_mul_cancel, aut_hom_one, comp_id]
private def twistOneIso (U : X.Etale) : twistEtaleObj H X ρ 1 U ≅ U where
  hom := mkEtaleHom X (𝟙 U.left)
    ((id_comp U.hom).trans ((comp_id U.hom).symm.trans (cA (U.hom ≫ ·) (aut_hom_one ρ).symm)))
  inv := mkEtaleHom X (𝟙 U.left)
    ((id_comp _).trans ((cA (U.hom ≫ ·) (aut_hom_one ρ)).trans (comp_id U.hom)))
  hom_inv_id := etale_hom_ext (id_comp _); inv_hom_id := etale_hom_ext (id_comp _)
private def forgetAdjTo {F : Sheaf (ETop H X ρ) Ab.{u}} {G : Sheaf X.smallEtaleTopology Ab.{u}}
    (α : (equivSheafForget H X ρ Ab.{u}).obj F ⟶ G) : F ⟶ (equivCoInd H X ρ).obj G :=
  ⟨⟨fun U ↦ AddCommGrpCat.ofHom
      { toFun := fun s k ↦ (α.hom.app (op (twistEtaleObj H X ρ k U.unop.toEtale))).hom
          ((F.obj.map (twistShiftHom H X ρ U.unop k).op).hom s)
        map_zero' := funext fun k ↦
          (cA (α.hom.app (op (twistEtaleObj H X ρ k U.unop.toEtale))).hom (map_zero _)).trans
            (map_zero (α.hom.app _).hom)
        map_add' := fun s t ↦ funext fun k ↦
          (cA (α.hom.app (op (twistEtaleObj H X ρ k U.unop.toEtale))).hom (map_add _ s t)).trans
            (map_add (α.hom.app _).hom _ _) },
    fun {V U} ψ ↦ ab_ext fun s ↦ funext fun k ↦ by
      have hF : twistShiftHom H X ρ U.unop k ≫ ψ.unop =
          ofEtaleHom H X ρ (twistHomOfEquiv H X ρ k ψ.unop) ≫
            twistShiftHom H X ρ V.unop (k * ψ.unop.groupElem⁻¹) :=
        EquivEtaleHom.hom_ext H X ρ (by
          change ψ.unop.groupElem * k⁻¹ = (k * ψ.unop.groupElem⁻¹)⁻¹ * 1
          rw [mul_one, mul_inv_rev, inv_inv]) ((id_comp _).trans (comp_id _).symm)
      have h1 : (F.obj.map (twistShiftHom H X ρ U.unop k).op).hom ((F.obj.map ψ).hom s) =
          (F.obj.map (ofEtaleHom H X ρ (twistHomOfEquiv H X ρ k ψ.unop)).op).hom
            ((F.obj.map (twistShiftHom H X ρ V.unop (k * ψ.unop.groupElem⁻¹)).op).hom s) :=
        (sh_map_comp F.obj (twistShiftHom H X ρ U.unop k) ψ.unop s).trans <|
          (cH (cA (fun θ : _ ⟶ _ ↦ F.obj.map θ.op) hF) s).trans (sh_map_comp F.obj _ _ s).symm
      exact (cA (α.hom.app (op (twistEtaleObj H X ρ k U.unop.toEtale))).hom h1).trans <|
        cH (α.hom.naturality (twistHomOfEquiv H X ρ k ψ.unop).op) _⟩⟩
private def forgetAdjInv {F : Sheaf (ETop H X ρ) Ab.{u}} {G : Sheaf X.smallEtaleTopology Ab.{u}}
    (β : F ⟶ (equivCoInd H X ρ).obj G) : (equivSheafForget H X ρ Ab.{u}).obj F ⟶ G :=
  ⟨⟨fun U ↦ AddCommGrpCat.ofHom
      { toFun := fun s ↦ (G.obj.map (twistOneIso H X ρ U.unop).inv.op).hom
          ((β.hom.app (op ⟨U.unop⟩)).hom s 1)
        map_zero' :=
          let hz : (β.hom.app (op ⟨U.unop⟩)).hom 0 = 0 := map_zero (β.hom.app (op ⟨U.unop⟩)).hom
          (cA (G.obj.map (twistOneIso H X ρ U.unop).inv.op).hom (congrFun hz 1)).trans (map_zero _)
        map_add' := fun s t ↦
          let s' : F.obj.obj (op ⟨U.unop⟩) := s; let t' : F.obj.obj (op ⟨U.unop⟩) := t
          let ha : (β.hom.app (op ⟨U.unop⟩)).hom (s' + t') =
              (β.hom.app (op ⟨U.unop⟩)).hom s' + (β.hom.app (op ⟨U.unop⟩)).hom t' :=
            map_add (β.hom.app (op ⟨U.unop⟩)).hom s' t'
          (cA (G.obj.map (twistOneIso H X ρ U.unop).inv.op).hom (congrFun ha 1)).trans
            (map_add _ _ _) },
    fun {V U} ψ ↦ ab_ext fun s ↦ by
      have h1 : (1 : H) * ((forgetActionFunctor H X ρ).map ψ.unop).groupElem⁻¹ = 1 := by simp
      let e : twistEtaleObj H X ρ 1 V.unop ⟶
          twistEtaleObj H X ρ (1 * ((forgetActionFunctor H X ρ).map ψ.unop).groupElem⁻¹) V.unop :=
        eqToHom (cA (fun h ↦ twistEtaleObj H X ρ h V.unop) h1.symm)
      have hhom : (twistOneIso H X ρ U.unop).inv ≫
          twistHomOfEquiv H X ρ 1 ((forgetActionFunctor H X ρ).map ψ.unop) =
          (ψ.unop ≫ (twistOneIso H X ρ V.unop).inv) ≫ e := etale_hom_ext <|
        (id_comp ψ.unop.left).trans <| (comp_id ψ.unop.left).symm.trans <|
          (comp_id (ψ.unop.left ≫ 𝟙 V.unop.left)).symm.trans <|
            cA ((ψ.unop.left ≫ 𝟙 V.unop.left) ≫ ·) (eqToHom_twist_left H X ρ h1.symm).symm
      have hβ := cA (fun f : ∀ k : H, _ ↦ f 1)
        (cH (β.hom.naturality ((forgetActionFunctor H X ρ).map ψ.unop).op) s)
      exact (cA (G.obj.map (twistOneIso H X ρ U.unop).inv.op).hom hβ).trans <|
        (sh_map_comp G.obj (twistOneIso H X ρ U.unop).inv _ _).trans <|
        (cH (cA (fun θ : _ ⟶ _ ↦ G.obj.map θ.op) hhom) _).trans <|
        (sh_map_comp G.obj (ψ.unop ≫ (twistOneIso H X ρ V.unop).inv) e _).symm.trans <|
        (cA (G.obj.map _).hom (twistObj_cast_eval H X ρ h1 G.obj ((β.hom.app (op ⟨V.unop⟩)).hom s)
          e (eqToHom_twist_left H X ρ h1.symm))).trans
          (sh_map_comp G.obj ψ.unop (twistOneIso H X ρ V.unop).inv _).symm⟩⟩

/-- Adjunction `equivSheafForget H X ρ Ab ⊣ equivCoInd H X ρ`. -/
def equivSheafForgetAdj : equivSheafForget H X ρ AddCommGrpCat.{u} ⊣ equivCoInd H X ρ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun F G ↦
        { toFun := forgetAdjTo H X ρ, invFun := forgetAdjInv H X ρ
          left_inv := fun α ↦ sh_ext fun U ↦ ab_ext fun s ↦ by
            let U' : ESite H X ρ := ⟨U.unop⟩
            have h1 : (forgetActionFunctor H X ρ).map (twistOneIso H X ρ U.unop).inv ≫
                twistShiftHom H X ρ U' 1 = 𝟙 U' :=
              EquivEtaleHom.hom_ext H X ρ (by change (1 : H)⁻¹ * 1 = 1; simp) (id_comp _)
            dsimp only [forgetAdjInv, forgetAdjTo]
            exact (cH (α.hom.naturality (twistOneIso H X ρ U.unop).inv.op) _).symm.trans <|
              (cA (α.hom.app U).hom ((sh_map_comp F.obj _ (twistShiftHom H X ρ U' 1) s).trans
                ((cH (cA (fun θ : _ ⟶ _ ↦ F.obj.map θ.op) h1) s).trans (sh_map_id F.obj s))))
          right_inv := fun β ↦ sh_ext fun U ↦ ab_ext fun s ↦ funext fun k ↦ by
            have hk : (1 : H) * (twistShiftHom H X ρ U.unop k).groupElem⁻¹ = k := by
              simp [twistShiftHom]
            let e : twistEtaleObj H X ρ k U.unop.toEtale ⟶
                twistEtaleObj H X ρ (1 * (twistShiftHom H X ρ U.unop k).groupElem⁻¹)
                  U.unop.toEtale :=
              eqToHom (cA (fun h ↦ twistEtaleObj H X ρ h U.unop.toEtale) hk.symm)
            have hm : (twistOneIso H X ρ (twistEtaleObj H X ρ k U.unop.toEtale)).inv ≫
                twistHomOfEquiv H X ρ 1 (twistShiftHom H X ρ U.unop k) = e :=
              etale_hom_ext ((id_comp _).trans (eqToHom_twist_left H X ρ hk.symm).symm)
            have hβ := cA (fun f : ∀ h : H, _ ↦ f 1)
              (cH (β.hom.naturality (twistShiftHom H X ρ U.unop k).op) s)
            dsimp only [forgetAdjTo, forgetAdjInv]
            exact (cA (G.obj.map _).hom hβ).trans <| (sh_map_comp G.obj _ _ _).trans <|
              (cH (cA (fun θ : _ ⟶ _ ↦ G.obj.map θ.op) hm) _).trans
                (twistObj_cast_eval H X ρ hk G.obj ((β.hom.app U).hom s) e
                  (eqToHom_twist_left H X ρ hk.symm)) }
      homEquiv_naturality_left_symm := fun _ _ ↦ sh_ext fun _ ↦ ab_ext fun _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦ sh_ext fun _ ↦ ab_ext fun _ ↦ funext fun _ ↦ rfl }
end SingleSpace

section BaseChangeCompare
variable {Z Y : Scheme.{u}} {ρZ : H →* Aut Z} {ρY : H →* Aut Y}

/-- Natural isomorphism comparing `etaleBaseChange f` with `f.smallEtaleBaseChange`. -/
def etaleBaseChangeIsoSmallEtaleBaseChange (f : Z ⟶ Y) :
    etaleBaseChange f ≅ f.smallEtaleBaseChange :=
  ((Scheme.Etale.forgetFullyFaithful Z).whiskeringRight Y.Etale).preimageIso
    (etaleBaseChangeCompForgetIso f ≪≫ f.smallEtaleBaseChangeCompForgetIso.symm)

private def equivPushforwardCompForgetAbIso (f : Z ⟶ Y)
    (hf : ∀ h, (ρZ h).asIso.hom ≫ f = f ≫ (ρY h).asIso.hom) :
    (EBC f hf).sheafPushforwardContinuous Ab.{u} (ETop H Y ρY) (ETop H Z ρZ) ⋙
      equivSheafForget H Y ρY Ab.{u} ≅
    equivSheafForget H Z ρZ Ab.{u} ⋙ f.smallEtalePushforward Ab.{u} :=
  let eS := etaleBaseChangeIsoSmallEtaleBaseChange f
  NatIso.ofComponents (fun G ↦ ObjectProperty.isoMk (Presheaf.IsSheaf Y.smallEtaleTopology) <|
    NatIso.ofComponents (fun V ↦
      G.obj.mapIso ((forgetActionFunctor H Z ρZ).mapIso (eS.symm.app V.unop)).op)
      fun {V W} ψ ↦ by
        have hnat := cA (·.left) (eS.inv.naturality ψ.unop)
        have hbc : ((EBC f hf).map ((forgetActionFunctor H Y ρY).map ψ.unop)).left =
            ((etaleBaseChange f).map ψ.unop).left := pullback.hom_ext
          ((pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm)
          ((pullback.lift_snd _ _ _).trans <| (by simp : pullback.snd _ f ≫ (ρZ 1).asIso.hom =
            pullback.snd _ f).trans (pullback.lift_snd _ _ _).symm)
        have heq : (forgetActionFunctor H Z ρZ).map (eS.inv.app W.unop) ≫
            (EBC f hf).map ((forgetActionFunctor H Y ρY).map ψ.unop) =
            (forgetActionFunctor H Z ρZ).map (f.smallEtaleBaseChange.map ψ.unop) ≫
            (forgetActionFunctor H Z ρZ).map (eS.inv.app V.unop) :=
          EquivEtaleHom.hom_ext H Z ρZ (by
            change ((EBC f hf).map ((forgetActionFunctor H Y ρY).map ψ.unop)).groupElem * 1 =
              1 * 1; rfl) (by
            change (eS.inv.app W.unop).left ≫ _ = _; rw [hbc]; exact hnat.symm)
        exact (G.obj.map_comp ..).symm.trans <| (cA G.obj.map (op_comp ..).symm).trans <|
          (cA (fun θ : _ ⟶ _ ↦ G.obj.map θ.op) heq).trans <|
            (cA G.obj.map (op_comp ..)).trans (G.obj.map_comp ..))
    fun α ↦ sh_ext fun V ↦ (α.hom.naturality _).symm

private def twistBaseChangeIso (f : Z ⟶ Y)
    (hf : ∀ h, (ρZ h).asIso.hom ≫ f = f ≫ (ρY h).asIso.hom) (k : H) (V : Y.Etale) :
    twistEtaleObj H Z ρZ k ((etaleBaseChange f).obj V) ≅
      (etaleBaseChange f).obj (twistEtaleObj H Y ρY k V) :=
  let h1 : pullback.fst V.hom f ≫ (twistEtaleObj H Y ρY k V).hom =
      (pullback.snd V.hom f ≫ (ρZ k).asIso.hom) ≫ f :=
    (assoc ..).symm.trans <| (cA (· ≫ (ρY k).asIso.hom) pullback.condition).trans <|
      (assoc ..).trans <| (cA (pullback.snd V.hom f ≫ ·) (hf k).symm).trans (assoc ..).symm
  let h2 : pullback.fst (twistEtaleObj H Y ρY k V).hom f ≫ V.hom =
      (pullback.snd (twistEtaleObj H Y ρY k V).hom f ≫ (ρZ k⁻¹).asIso.hom) ≫ f :=
    (cA (pullback.fst _ f ≫ ·) ((comp_id V.hom).symm.trans <| (cA (V.hom ≫ ·)
      ((aut_hom_one ρY).symm.trans <| (cA (fun g ↦ (ρY g).asIso.hom) (inv_mul_cancel k).symm).trans
        (aut_hom_comp ρY k k⁻¹).symm)).trans (assoc ..).symm)).trans <|
      (assoc ..).symm.trans <| (cA (· ≫ (ρY k⁻¹).asIso.hom) pullback.condition).trans <|
      (assoc ..).trans <| (cA (pullback.snd _ f ≫ ·) (hf k⁻¹).symm).trans (assoc ..).symm
  let l1 := pullback.lift (pullback.fst V.hom f) (pullback.snd V.hom f ≫ (ρZ k).asIso.hom) h1
  let l2 := pullback.lift (pullback.fst (twistEtaleObj H Y ρY k V).hom f)
    (pullback.snd (twistEtaleObj H Y ρY k V).hom f ≫ (ρZ k⁻¹).asIso.hom) h2
  { hom := mkEtaleHom Z l1 (pullback.lift_snd _ _ _)
    inv := mkEtaleHom Z l2 <|
      (assoc l2 (pullback.snd V.hom f) (ρZ k).asIso.hom).symm.trans <|
        (cA (· ≫ (ρZ k).asIso.hom) (pullback.lift_snd _ _ _)).trans <|
        (assoc _ (ρZ k⁻¹).asIso.hom (ρZ k).asIso.hom).trans <|
        (cA (pullback.snd _ f ≫ ·) ((aut_hom_comp ρZ k⁻¹ k).trans <|
          (cA (fun g ↦ (ρZ g).asIso.hom) (mul_inv_cancel k)).trans (aut_hom_one ρZ))).trans
          (comp_id _)
    hom_inv_id := etale_hom_ext <| pullback.hom_ext
      ((assoc l1 l2 _).trans <| (cA (l1 ≫ ·) (pullback.lift_fst _ _ _)).trans <|
        (pullback.lift_fst _ _ _).trans (id_comp _).symm)
      ((assoc l1 l2 _).trans <| (cA (l1 ≫ ·) (pullback.lift_snd _ _ _)).trans <|
        (assoc l1 _ _).symm.trans <| (cA (· ≫ _) (pullback.lift_snd _ _ _)).trans <|
        (assoc _ _ _).trans <| (cA (pullback.snd V.hom f ≫ ·) ((aut_hom_comp ρZ k k⁻¹).trans <|
          (cA (fun g ↦ (ρZ g).asIso.hom) (inv_mul_cancel k)).trans (aut_hom_one ρZ))).trans <|
        (comp_id _).trans (id_comp _).symm)
    inv_hom_id := etale_hom_ext <| pullback.hom_ext
      ((assoc l2 l1 _).trans <| (cA (l2 ≫ ·) (pullback.lift_fst _ _ _)).trans <|
        (pullback.lift_fst _ _ _).trans (id_comp _).symm)
      ((assoc l2 l1 _).trans <| (cA (l2 ≫ ·) (pullback.lift_snd _ _ _)).trans <|
        (assoc l2 _ _).symm.trans <| (cA (· ≫ _) (pullback.lift_snd _ _ _)).trans <|
        (assoc _ _ _).trans <| (cA (pullback.snd _ f ≫ ·) ((aut_hom_comp ρZ k⁻¹ k).trans <|
          (cA (fun g ↦ (ρZ g).asIso.hom) (mul_inv_cancel k)).trans (aut_hom_one ρZ))).trans <|
        (comp_id _).trans (id_comp _).symm) }

private def equivCoIndCompPushforwardIso (f : Z ⟶ Y)
    (hf : ∀ h, (ρZ h).asIso.hom ≫ f = f ≫ (ρY h).asIso.hom) :
    equivCoInd H Z ρZ ⋙ (EBC f hf).sheafPushforwardContinuous Ab.{u} (ETop H Y ρY) (ETop H Z ρZ) ≅
      f.smallEtalePushforward Ab.{u} ⋙ equivCoInd H Y ρY :=
  let eS := etaleBaseChangeIsoSmallEtaleBaseChange f
  let isoK (k : H) (V : Y.Etale) :=
    twistBaseChangeIso f hf k V ≪≫ eS.app (twistEtaleObj H Y ρY k V)
  NatIso.ofComponents (fun G ↦ ObjectProperty.isoMk (Presheaf.IsSheaf (ETop H Y ρY)) <|
    NatIso.ofComponents (fun V ↦
      { hom := AddCommGrpCat.ofHom
          { toFun := fun s k ↦ (G.obj.map (isoK k V.unop.toEtale).inv.op).hom (s k)
            map_zero' := funext fun _ ↦ map_zero _
            map_add' := fun _ _ ↦ funext fun _ ↦ map_add .. }
        inv := AddCommGrpCat.ofHom
          { toFun := fun s k ↦ (G.obj.map (isoK k V.unop.toEtale).hom.op).hom (s k)
            map_zero' := funext fun _ ↦ map_zero _
            map_add' := fun _ _ ↦ funext fun _ ↦ map_add .. }
        hom_inv_id := ab_ext fun s ↦ funext fun k ↦
          (sh_map_comp G.obj (isoK k V.unop.toEtale).hom (isoK k V.unop.toEtale).inv (s k)).trans <|
            (cH (cA (fun θ : _ ⟶ _ ↦ G.obj.map θ.op) (isoK k V.unop.toEtale).hom_inv_id) _).trans
              (sh_map_id G.obj (s k))
        inv_hom_id := ab_ext fun s ↦ funext fun k ↦
          (sh_map_comp G.obj (isoK k V.unop.toEtale).inv (isoK k V.unop.toEtale).hom (s k)).trans <|
            (cH (cA (fun θ : _ ⟶ _ ↦ G.obj.map θ.op) (isoK k V.unop.toEtale).inv_hom_id) _).trans
              (sh_map_id G.obj (s k)) })
      fun {V W} ψ ↦ ab_ext fun s ↦ funext fun k ↦ by
        have hcomp : (isoK k W.unop.toEtale).inv ≫
            twistHomOfEquiv H Z ρZ k ((EBC f hf).map ψ.unop) =
            f.smallEtaleBaseChange.map (twistHomOfEquiv H Y ρY k ψ.unop) ≫
              (isoK (k * ψ.unop.groupElem⁻¹) V.unop.toEtale).inv := by
          let a := (isoK k W.unop.toEtale).hom
          let b := (isoK (k * ψ.unop.groupElem⁻¹) V.unop.toEtale).hom
          have hcore : twistHomOfEquiv H Z ρZ k ((EBC f hf).map ψ.unop) ≫ b =
              a ≫ f.smallEtaleBaseChange.map (twistHomOfEquiv H Y ρY k ψ.unop) := by
            have hnat := eS.hom.naturality (twistHomOfEquiv H Y ρY k ψ.unop)
            have h2 : twistHomOfEquiv H Z ρZ k ((EBC f hf).map ψ.unop) ≫
                (twistBaseChangeIso f hf _ _).hom =
                (twistBaseChangeIso f hf k W.unop.toEtale).hom ≫
                  (etaleBaseChange f).map (twistHomOfEquiv H Y ρY k ψ.unop) :=
              etale_hom_ext <| pullback.hom_ext
                ((assoc ..).trans <| (cA (_ ≫ ·) (pullback.lift_fst ..)).trans <|
                  (pullback.lift_fst ..).trans <| ((assoc ..).trans <| (cA (_ ≫ ·)
                    (pullback.lift_fst ..)).trans <|
                    (assoc ..).symm.trans (cA (· ≫ _) (pullback.lift_fst ..))).symm)
                ((assoc ..).trans <| (cA (_ ≫ ·) (pullback.lift_snd ..)).trans <|
                  (assoc ..).symm.trans <| (cA (· ≫ _) (pullback.lift_snd ..)).trans <|
                  (assoc ..).trans <| (cA (pullback.snd _ f ≫ ·) ((aut_hom_comp ρZ _ _).trans <|
                    cA (fun g ↦ (ρZ g).asIso.hom) (by
                      change k * ψ.unop.groupElem⁻¹ * ψ.unop.groupElem = k
                      rw [mul_assoc, inv_mul_cancel, mul_one]))).trans
                  ((assoc ..).trans <| (cA (_ ≫ ·) (pullback.lift_snd ..)).trans
                    (pullback.lift_snd ..)).symm)
            exact (assoc ..).symm.trans <| (cA (· ≫ eS.hom.app _) h2).trans <| (assoc ..).trans <|
              (cA ((twistBaseChangeIso f hf k W.unop.toEtale).hom ≫ ·) hnat).trans (assoc ..).symm
          exact (cancel_mono b).mp <| (cancel_epi a).mp <| (assoc ..).symm.trans <|
            (cA (· ≫ b) ((assoc ..).symm.trans <| (cA (· ≫ _)
              (isoK k W.unop.toEtale).hom_inv_id).trans (id_comp _))).trans <| hcore.trans <|
              (cA (a ≫ ·) ((comp_id _).symm.trans <| (cA (_ ≫ ·)
                (isoK _ V.unop.toEtale).inv_hom_id.symm).trans (assoc ..).symm))
        exact (sh_map_comp G.obj (isoK k W.unop.toEtale).inv _ _).trans <|
          (cH (cA (fun θ : _ ⟶ _ ↦ G.obj.map θ.op) hcomp) _).trans
            (sh_map_comp G.obj _ (isoK _ V.unop.toEtale).inv _).symm)
    fun α ↦ sh_ext fun V ↦ ab_ext fun s ↦ funext fun k ↦
      (cH (α.hom.naturality (isoK k V.unop.toEtale).inv.op) (s k)).symm

/-- Natural isomorphism `equivSheafForget Y Ab ⋙ f^* ≅ pb_f ⋙ equivSheafForget Z Ab`
obtained by taking left adjoints of `equivCoIndCompPushforwardIso`. -/
def equivPullbackCompForgetAbIso (f : Z ⟶ Y)
    (hf : ∀ h, (ρZ h).asIso.hom ≫ f = f ≫ (ρY h).asIso.hom) :
    equivSheafForget H Y ρY AddCommGrpCat.{u} ⋙ f.smallEtalePullback AddCommGrpCat.{u} ≅
      (equivBaseChangeFunctor f hf).sheafPullback AddCommGrpCat.{u} (equivEtaleTopology H Y ρY)
        (equivEtaleTopology H Z ρZ) ⋙
      equivSheafForget H Z ρZ AddCommGrpCat.{u} :=
  (conjugateIsoEquiv
    (((EBC f hf).sheafAdjunctionContinuous Ab.{u} (ETop H Y ρY) (ETop H Z ρZ)).comp
      (equivSheafForgetAdj H Z ρZ))
    ((equivSheafForgetAdj H Y ρY).comp (f.smallEtaleAdjunction Ab.{u}))).symm
    (equivCoIndCompPushforwardIso f hf)

/-- Equivariant `ModSh` pushforward commutes with forgetting `ZModULift n`-scalars and `H`. -/
def equivModPushforwardCompForgetAbIso (f : Z ⟶ Y)
    (hf : ∀ h, (ρZ h).asIso.hom ≫ f = f ≫ (ρY h).asIso.hom) (n : ℕ) :
    (equivBaseChangeFunctor f hf).sheafPushforwardContinuous (ModuleCat.{u} (ZModULift.{u} n))
        (equivEtaleTopology H Y ρY) (equivEtaleTopology H Z ρZ) ⋙
      equivModToAbFunctor H Y ρY n ⋙ equivSheafForget H Y ρY AddCommGrpCat.{u} ≅
    (equivModToAbFunctor H Z ρZ n ⋙ equivSheafForget H Z ρZ AddCommGrpCat.{u}) ⋙
      f.smallEtalePushforward AddCommGrpCat.{u} :=
  let e1 : (EBC f hf).sheafPushforwardContinuous (MMod.{u} n) (ETop H Y ρY) (ETop H Z ρZ) ⋙
      equivModToAbFunctor H Y ρY n ≅ equivModToAbFunctor H Z ρZ n ⋙
        (EBC f hf).sheafPushforwardContinuous Ab.{u} (ETop H Y ρY) (ETop H Z ρZ) :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ (comp_id _).trans (id_comp _).symm
  Functor.isoWhiskerRight e1 (equivSheafForget H Y ρY Ab.{u}) ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (equivModToAbFunctor H Z ρZ n) (equivPushforwardCompForgetAbIso f hf) ≪≫
    (Functor.associator _ _ _).symm

private def modPullbackToAbHom (f : Z ⟶ Y)
    (hf : ∀ h, (ρZ h).asIso.hom ≫ f = f ≫ (ρY h).asIso.hom) (n : ℕ)
    (F : EquivModSheaf H Y ρY (ZModULift.{u} n)) :
    ((EBC f hf).sheafPullback Ab.{u} (ETop H Y ρY) (ETop H Z ρZ)).obj
        ((equivModToAbFunctor H Y ρY n).obj F) ⟶
      (equivModToAbFunctor H Z ρZ n).obj
        (((EBC f hf).sheafPullback (MMod.{u} n) (ETop H Y ρY) (ETop H Z ρZ)).obj F) :=
  (((EBC f hf).sheafAdjunctionContinuous Ab.{u} (ETop H Y ρY) (ETop H Z ρZ)).homEquiv _ _).symm
    ((equivModToAbFunctor H Y ρY n).map (((EBC f hf).sheafAdjunctionContinuous (MMod.{u} n)
      (ETop H Y ρY) (ETop H Z ρZ)).unit.app F))

private lemma isIso_modPullbackToAbHom (f : Z ⟶ Y)
    (hf : ∀ h, (ρZ h).asIso.hom ≫ f = f ≫ (ρY h).asIso.hom) (n : ℕ)
    (F : EquivModSheaf H Y ρY (ZModULift.{u} n)) : IsIso (modPullbackToAbHom f hf n F) := by
  let u := EBC f hf; let JY := ETop H Y ρY; let JX := ETop H Z ρZ
  let adjA := u.sheafAdjunctionContinuous Ab.{u} JY JX
  let adjM := u.sheafAdjunctionContinuous (MMod.{u} n) JY JX
  let pbA := u.sheafPullback Ab.{u} JY JX; let pbM := u.sheafPullback (MMod.{u} n) JY JX
  let pfM := u.sheafPushforwardContinuous (MMod.{u} n) JY JX
  let GY := equivModToAbFunctor H Y ρY n; let GZ := equivModToAbFunctor H Z ρZ n
  let Q := pbA.obj (GY.obj F)
  have hτ0 : adjA.homEquiv (GY.obj F) (GZ.obj (pbM.obj F)) (modPullbackToAbHom f hf n F) =
      GY.map (adjM.unit.app F) := Equiv.apply_symm_apply _ _
  have hnF : n • 𝟙 (GY.obj F) = 0 := sh_ext fun V ↦ ab_ext fun s ↦ by
    let s' : F.obj.obj V := s; change n • s' = 0
    rw [← zmodULift_nsmul n n s', show (n : ZModULift.{u} n) = 0 from
      ULift.ext (ZMod.natCast_self n), zero_smul]
  have hnQ : n • 𝟙 Q = 0 := by rw [← pbA.map_id, ← pbA.map_nsmul, hnF, pbA.map_zero]
  have hQsec (V) (x : Q.obj.obj V) : n • x = 0 := cH (cA (fun η : Q ⟶ Q ↦ η.hom.app V) hnQ) x
  let QPre : (ESite H Z ρZ)ᵒᵖ ⥤ MMod.{u} n :=
    { obj := fun V ↦ mkZModObj n (Q.obj.obj V) (hQsec V)
      map := fun {V W} ψ ↦ mkZModHom n (A := mkZModObj n _ (hQsec V)) (B := mkZModObj n _ (hQsec W))
        (Q.obj.map ψ).hom
      map_id := fun V ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
        change (Q.obj.map (𝟙 V)).hom x = x; rw [Q.obj.map_id]; rfl
      map_comp := fun {U V W} ψ₁ ψ₂ ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
        change (Q.obj.map (ψ₁ ≫ ψ₂)).hom x = _; rw [Q.obj.map_comp]; rfl }
  have hQsh : Presheaf.IsSheaf JX QPre := fun A U S hS x hx ↦ by
    let Uf := forget₂ (MMod.{u} n) Ab.{u}
    obtain ⟨a, ha, huniq⟩ := Q.2 (Uf.obj A) S hS (fun V f hf ↦ Uf.map (x f hf))
      (fun {Y₁ Y₂ Z'} g₁ g₂ f₁ f₂ h₁ h₂ hc ↦ cA Uf.map (hx g₁ g₂ h₁ h₂ hc))
    refine ⟨mkZModHom n (A := A) (B := QPre.obj (op U)) a.hom,
      fun V f hf ↦ ModuleCat.hom_ext <| LinearMap.ext fun z ↦ cH (ha f hf) z,
      fun y hy ↦ ModuleCat.hom_ext <| LinearMap.ext fun z ↦
        cH (huniq (Uf.map y) fun V f hf ↦ cA Uf.map (hy f hf)) z⟩
  let QM : ModSh H Z ρZ (ZModULift.{u} n) := ⟨QPre, hQsh⟩
  let uM : F ⟶ pfM.obj QM := ⟨⟨fun V ↦ mkZModHom n (A := F.obj.obj V) (B := QPre.obj (u.op.obj V))
    ((adjA.unit.app (GY.obj F)).hom.app V).hom, fun {V W} ψ ↦ ModuleCat.hom_ext <| LinearMap.ext
      fun x ↦ cH ((adjA.unit.app (GY.obj F)).hom.naturality ψ) x⟩⟩
  let invM : pbM.obj F ⟶ QM := (adjM.homEquiv F QM).symm uM
  refine ⟨GZ.map invM, ?_, ?_⟩
  · apply (adjA.homEquiv (GY.obj F) Q).injective
    have hL : adjA.homEquiv (GY.obj F) Q (modPullbackToAbHom f hf n F ≫ GZ.map invM) =
        GY.map (adjM.unit.app F) ≫ (u.sheafPushforwardContinuous Ab.{u} JY JX).map (GZ.map invM) :=
      (adjA.homEquiv_naturality_right (modPullbackToAbHom f hf n F) (GZ.map invM)).trans
        (cA (· ≫ _) hτ0)
    have hR : adjA.homEquiv (GY.obj F) Q (𝟙 Q) = adjA.unit.app (GY.obj F) :=
      (adjA.homEquiv_unit (GY.obj F) Q (𝟙 Q)).trans <|
        (cA (_ ≫ ·) ((u.sheafPushforwardContinuous Ab.{u} JY JX).map_id Q)).trans (comp_id _)
    have h1 : GY.map (adjM.unit.app F) ≫ (u.sheafPushforwardContinuous Ab.{u} JY JX).map
        (GZ.map invM) = GY.map (adjM.unit.app F ≫ pfM.map invM) := rfl
    rw [hL, hR, h1, show adjM.unit.app F ≫ pfM.map invM = uM from
      (adjM.homEquiv_unit ..).symm.trans (Equiv.apply_symm_apply _ _)]
    exact sh_ext fun _ ↦ ab_ext fun _ ↦ rfl
  · let τM : QM ⟶ pbM.obj F := ⟨⟨fun V ↦ mkZModHom n (A := QPre.obj V) (B := (pbM.obj F).obj.obj V)
        ((modPullbackToAbHom f hf n F).hom.app V).hom, fun {V W} ψ ↦ ModuleCat.hom_ext <|
        LinearMap.ext fun x ↦ cH ((modPullbackToAbHom f hf n F).hom.naturality ψ) x⟩⟩
    change GZ.map (invM ≫ τM) = 𝟙 (GZ.obj (pbM.obj F)); refine (cA GZ.map ?_).trans (GZ.map_id _)
    apply (adjM.homEquiv F (pbM.obj F)).injective
    rw [adjM.homEquiv_naturality_right, show adjM.homEquiv F QM invM = uM from
      Equiv.apply_symm_apply _ _, adjM.homEquiv_unit, pfM.map_id]
    exact (sh_ext fun V ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦
      cH (cA (fun η : GY.obj F ⟶ _ ↦ η.hom.app V) ((adjA.homEquiv_unit (GY.obj F)
        (GZ.obj (pbM.obj F)) (modPullbackToAbHom f hf n F)).symm.trans hτ0)) x).trans
      (comp_id _).symm

/-- Equivariant `ModSh` pullback commutes with `equivModToAbFunctor`. -/
def equivModPullbackCompModToAbIso (f : Z ⟶ Y)
    (hf : ∀ h, (ρZ h).asIso.hom ≫ f = f ≫ (ρY h).asIso.hom) (n : ℕ) :
    equivModToAbFunctor H Y ρY n ⋙
        (equivBaseChangeFunctor f hf).sheafPullback AddCommGrpCat.{u} (equivEtaleTopology H Y ρY)
          (equivEtaleTopology H Z ρZ) ≅
      (equivBaseChangeFunctor f hf).sheafPullback (ModuleCat.{u} (ZModULift.{u} n))
          (equivEtaleTopology H Y ρY) (equivEtaleTopology H Z ρZ) ⋙
        equivModToAbFunctor H Z ρZ n :=
  let u := EBC f hf; let JY := ETop H Y ρY; let JX := ETop H Z ρZ
  let adjA := u.sheafAdjunctionContinuous Ab.{u} JY JX
  let adjM := u.sheafAdjunctionContinuous (MMod.{u} n) JY JX
  let pfM := u.sheafPushforwardContinuous (MMod.{u} n) JY JX; let GY := equivModToAbFunctor H Y ρY n
  NatIso.ofComponents (fun F ↦ have := isIso_modPullbackToAbHom f hf n F
    asIso (modPullbackToAbHom f hf n F)) fun {F₁ F₂} g ↦ (adjA.homEquiv _ _).injective <| by
      dsimp only [Functor.comp_obj, Functor.comp_map, asIso_hom]
      rw [adjA.homEquiv_naturality_left, adjA.homEquiv_naturality_right,
        show adjA.homEquiv _ _ (modPullbackToAbHom f hf n F₂) = GY.map (adjM.unit.app F₂) from
          Equiv.apply_symm_apply _ _,
        show adjA.homEquiv _ _ (modPullbackToAbHom f hf n F₁) = GY.map (adjM.unit.app F₁) from
          Equiv.apply_symm_apply _ _]
      exact (GY.map_comp g (adjM.unit.app F₂)).symm.trans <|
        (cA GY.map (adjM.unit.naturality g)).trans (GY.map_comp (adjM.unit.app F₁) (pfM.map _))

/-- Composite pullback compatibility: equivariant `ModSh` pullback matches small-étale `Ab`
pullback after applying `equivModToAbFunctor ⋙ equivSheafForget`. -/
def equivModPullbackCompForgetAbIso (f : Z ⟶ Y)
    (hf : ∀ h, (ρZ h).asIso.hom ≫ f = f ≫ (ρY h).asIso.hom) (n : ℕ) :
    (equivBaseChangeFunctor f hf).sheafPullback (ModuleCat.{u} (ZModULift.{u} n))
        (equivEtaleTopology H Y ρY) (equivEtaleTopology H Z ρZ) ⋙
      (equivModToAbFunctor H Z ρZ n ⋙ equivSheafForget H Z ρZ AddCommGrpCat.{u}) ≅
    (equivModToAbFunctor H Y ρY n ⋙ equivSheafForget H Y ρY AddCommGrpCat.{u}) ⋙
      f.smallEtalePullback AddCommGrpCat.{u} :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
    (equivModPullbackCompModToAbIso f hf n).symm (equivSheafForget H Z ρZ Ab.{u}) ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (equivModToAbFunctor H Y ρY n)
      (equivPullbackCompForgetAbIso f hf).symm ≪≫ (Functor.associator _ _ _).symm
end BaseChangeCompare
end CoinductionAndForget

section ClosedPushforward
variable {H : Type u} [Group H] {Z Y : Scheme.{u}} {ρZ : H →* Aut Z} {ρY : H →* Aut Y}

instance additive_equivBaseChange_sheafPushforward_mod (f : Z ⟶ Y)
    (hf : ∀ h, (ρZ h).asIso.hom ≫ f = f ≫ (ρY h).asIso.hom) (Λ : Type u) [CommRing Λ] :
    ((equivBaseChangeFunctor f hf).sheafPushforwardContinuous (ModuleCat.{u} Λ)
      (equivEtaleTopology H Y ρY) (equivEtaleTopology H Z ρZ)).Additive where

instance preservesFiniteLimits_equivBaseChange_sheafPushforward_mod (f : Z ⟶ Y)
    (hf : ∀ h, (ρZ h).asIso.hom ≫ f = f ≫ (ρY h).asIso.hom) (Λ : Type u) [CommRing Λ] :
    PreservesFiniteLimits ((equivBaseChangeFunctor f hf).sheafPushforwardContinuous
      (ModuleCat.{u} Λ) (equivEtaleTopology H Y ρY) (equivEtaleTopology H Z ρZ)) :=
  (((equivBaseChangeFunctor f hf).sheafAdjunctionContinuous (ModuleCat.{u} Λ)
    (equivEtaleTopology H Y ρY) (equivEtaleTopology H Z ρZ)).rightAdjoint_preservesLimits.{0, 0}
    ).preservesFiniteLimits

private lemma reflectsIsomorphisms_equivModToAb (X : Scheme.{u})
    (ρ : H →* Aut X) (n : ℕ) : (equivModToAbFunctor H X ρ n).ReflectsIsomorphisms where
  reflects {F G} α _ := isIso_of_forall_equivStalk H X ρ (ZModULift.{u} n) α fun x ↦ by
    let Φ := equivGeomPoint H X ρ x; let U := forget₂ (MMod.{u} n) Ab.{u}
    let e := Φ.presheafFiberCompIso U
    have hF : IsIso (e.inv.app F.obj) := ⟨⟨e.hom.app F.obj, e.inv_hom_id_app _, e.hom_inv_id_app _⟩⟩
    have hG : IsIso (e.inv.app G.obj) := ⟨⟨e.hom.app G.obj, e.inv_hom_id_app _, e.hom_inv_id_app _⟩⟩
    have hΦ : IsIso (Φ.sheafFiber.map ((equivModToAbFunctor H X ρ n).map α)) :=
      Functor.map_isIso Φ.sheafFiber ((equivModToAbFunctor H X ρ n).map α)
    have hnat : U.map ((equivStalk H X ρ (ZModULift.{u} n) x).map α) ≫ e.inv.app G.obj =
        e.inv.app F.obj ≫ Φ.sheafFiber.map ((equivModToAbFunctor H X ρ n).map α) :=
      e.inv.naturality α.hom
    have hL : IsIso (U.map ((equivStalk H X ρ (ZModULift.{u} n) x).map α) ≫ e.inv.app G.obj) :=
      hnat.symm ▸ @IsIso.comp_isIso _ _ _ _ _ _ _ hF hΦ
    have : IsIso (U.map ((equivStalk H X ρ (ZModULift.{u} n) x).map α)) :=
      @IsIso.of_isIso_comp_right _ _ _ _ _ _ (e.inv.app G.obj) hG hL
    exact isIso_of_reflects_iso _ U
private lemma preservesFiniteColimits_equivSheafForget_ab (X : Scheme.{u})
    (ρ : H →* Aut X) : PreservesFiniteColimits (equivSheafForget H X ρ Ab.{u}) :=
  have := AddCommGrpCat.adj.{u}.rightAdjoint_preservesLimits
  preservesFiniteColimits_of_points _ (isConservativeFamilyOfPoints_pointSmallEtale' X) _ fun
    ⟨_, ⟨x⟩⟩ ↦ preservesFiniteColimits_of_natIso ((smallEtaleGeomPt X x).sheafFiberMapIso
      (forgetActionFunctor H X ρ) _ Ab.{u})
private lemma preservesFiniteLimits_equivSheafForget_ab (X : Scheme.{u})
    (ρ : H →* Aut X) : PreservesFiniteLimits (equivSheafForget H X ρ Ab.{u}) := ⟨fun I _ _ ↦ by
  let u := forgetActionFunctor H X ρ
  have : PreservesLimitsOfShape I (equivSheafForget H X ρ Ab.{u} ⋙
      S2P X.smallEtaleTopology Ab.{u}) := preservesLimitsOfShape_of_natIso
    (u.sheafPushforwardContinuousCompSheafToPresheafIso Ab.{u} X.smallEtaleTopology
      (ETop H X ρ)).symm
  exact preservesLimitsOfShape_of_reflects_of_preserves
    (equivSheafForget H X ρ Ab.{u}) (S2P X.smallEtaleTopology Ab.{u})⟩
private lemma additive_equivSheafForget_ab (X : Scheme.{u})
    (ρ : H →* Aut X) : (equivSheafForget H X ρ Ab.{u}).Additive where
private lemma shortExact_of_map_exact_reflects {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] [G.ReflectsIsomorphisms] {S : ShortComplex C}
    (h : (S.map G).ShortExact) : S.ShortExact := by
  have hzH : IsZero S.homology := by
    have h0 : IsZero (G.obj S.homology) :=
      ((ShortComplex.exact_iff_isZero_homology _).mp h.exact).of_iso (S.mapHomologyIso G).symm
    have : IsIso (G.map (0 : S.homology ⟶ 0)) := by
      rw [G.map_zero]; exact ⟨0, h0.eq_of_src _ _, (G.map_isZero (isZero_zero _)).eq_of_src _ _⟩
    have : IsIso (0 : S.homology ⟶ 0) := isIso_of_reflects_iso (0 : S.homology ⟶ 0) G
    exact (isZero_zero _).of_iso (asIso (0 : S.homology ⟶ 0))
  have : Mono (G.map S.f) := h.mono_f; have : Epi (G.map S.g) := h.epi_g
  exact ShortComplex.ShortExact.mk' ((ShortComplex.exact_iff_isZero_homology S).mpr hzH)
    (Functor.mono_of_mono_map G inferInstance) (Functor.epi_of_epi_map G inferInstance)

/-- **Exactness of Finite Equivariant Pushforward** (SGA 4 VIII §5.5): for any finite
`H`-equivariant morphism `f : Z ⟶ Y` (in particular any closed immersion), `f_*` on
`EquivModSheaf` preserves finite colimits (hence is exact). -/
instance preservesFiniteColimits_equivBaseChange_sheafPushforward_of_isFinite (f : Z ⟶ Y)
    [IsFinite f] (hf : ∀ h, (ρZ h).asIso.hom ≫ f = f ≫ (ρY h).asIso.hom) (n : ℕ) :
    PreservesFiniteColimits ((equivBaseChangeFunctor f hf).sheafPushforwardContinuous
      (ModuleCat.{u} (ZModULift.{u} n)) (equivEtaleTopology H Y ρY) (equivEtaleTopology H Z ρZ)) :=
  by
  let pf := (EBC f hf).sheafPushforwardContinuous (MMod.{u} n) (ETop H Y ρY) (ETop H Z ρZ)
  let GZ := equivModToAbFunctor H Z ρZ n ⋙ equivSheafForget H Z ρZ Ab.{u}
  let GY := equivModToAbFunctor H Y ρY n ⋙ equivSheafForget H Y ρY Ab.{u}
  have := additive_equivSheafForget_ab Z ρZ; have := additive_equivSheafForget_ab Y ρY
  have := preservesFiniteLimits_equivSheafForget_ab Z ρZ
  have := preservesFiniteLimits_equivSheafForget_ab Y ρY
  have := preservesFiniteColimits_equivSheafForget_ab Z ρZ
  have := preservesFiniteColimits_equivSheafForget_ab Y ρY
  have := reflectsIsomorphisms_equivModToAb Y ρY n
  have : GY.ReflectsIsomorphisms := ⟨fun g hg ↦
    have : IsIso ((equivSheafForget H Y ρY Ab.{u}).map ((equivModToAbFunctor H Y ρY n).map g)) := hg
    have : IsIso ((equivModToAbFunctor H Y ρY n).map g) :=
      isIso_of_reflects_iso _ (equivSheafForget H Y ρY Ab.{u})
    isIso_of_reflects_iso g (equivModToAbFunctor H Y ρY n)⟩
  have hEx : ∀ (S : ShortComplex (ModSh H Z ρZ (ZModULift.{u} n))),
      S.ShortExact → (S.map pf).ShortExact := fun S hS ↦
    let e := equivModPushforwardCompForgetAbIso f hf n
    shortExact_of_map_exact_reflects GY <| ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk (e.app S.X₁) (e.app S.X₂) (e.app S.X₃)
        (e.hom.naturality S.f).symm (e.hom.naturality S.g).symm).symm
      (shortExact_map_smallEtalePushforward_of_isFinite f (hS.map_of_exact GZ))
  have hE : PreservesFiniteLimits pf ∧ PreservesFiniteColimits pf :=
    ((Functor.exact_tfae pf).out 1 4).mp hEx
  exact hE.2

private def equivStalkForgetAbIso (X : Scheme.{u}) (ρ : H →* Aut X)
    (n : ℕ) (x : X) :
    equivStalk H X ρ (ZModULift.{u} n) x ⋙ forget₂ (MMod.{u} n) Ab.{u} ≅
      (equivModToAbFunctor H X ρ n ⋙ equivSheafForget H X ρ Ab.{u}) ⋙
        (smallEtaleGeomPt X x).sheafFiber :=
  let Φ := equivGeomPoint H X ρ x; let U := forget₂ (MMod.{u} n) Ab.{u}
  let e1 : equivStalk H X ρ (ZModULift.{u} n) x ⋙ U ≅ equivModToAbFunctor H X ρ n ⋙ Φ.sheafFiber :=
    NatIso.ofComponents (fun F ↦ (Φ.presheafFiberCompIso U).symm.app F.obj)
      fun α ↦ (Φ.presheafFiberCompIso U).inv.naturality α.hom
  e1 ≪≫ Functor.isoWhiskerLeft (equivModToAbFunctor H X ρ n)
    ((smallEtaleGeomPt X x).sheafFiberMapIso (forgetActionFunctor H X ρ) (ETop H X ρ) Ab.{u})
private lemma smallEtaleGeomPt_base (X : Scheme.{u}) (x : X) :
    ((SpecToEquivOfField (SeparableClosure (X.residueField x)) X).symm
      ⟨x, CommRingCat.ofHom (algebraMap (X.residueField x) _)⟩) default = x := by
  let K := SeparableClosure (X.residueField x)
  let p : (x : X) × (X.residueField x ⟶ CommRingCat.of K) :=
    ⟨x, CommRingCat.ofHom (algebraMap (X.residueField x) K)⟩
  simpa [p, Subsingleton.elim (default : Spec (.of K)) (IsLocalRing.closedPoint _)] using
    cA Sigma.fst ((SpecToEquivOfField K X).apply_symm_apply p)

/-- Outside `Set.range i`, the geometric stalk of `i_* G` vanishes for a closed immersion `i`. -/
theorem isZero_equivStalk_closedPushforward_of_notMem (i : Z ⟶ Y) [IsClosedImmersion i]
    (hi : ∀ h, (ρZ h).asIso.hom ≫ i = i ≫ (ρY h).asIso.hom) (n : ℕ)
    (G : EquivModSheaf H Z ρZ (ZModULift.{u} n)) (y : Y) (hy : y ∉ Set.range i) :
    IsZero ((equivStalk H Y ρY (ZModULift.{u} n) y).obj
      (((equivBaseChangeFunctor i hi).sheafPushforwardContinuous (ModuleCat.{u} (ZModULift.{u} n))
        (equivEtaleTopology H Y ρY) (equivEtaleTopology H Z ρZ)).obj G)) := by
  let pf := (EBC i hi).sheafPushforwardContinuous (MMod.{u} n) (ETop H Y ρY) (ETop H Z ρZ)
  let U := forget₂ (MMod.{u} n) Ab.{u}
  let ybar : Spec (.of (SeparableClosure (Y.residueField y))) ⟶ Y :=
    (SpecToEquivOfField (SeparableClosure (Y.residueField y)) Y).symm
      ⟨y, CommRingCat.ofHom (algebraMap (Y.residueField y) _)⟩
  have hAb0 := isZero_closedPushforwardStalk_of_notMem i
    ((equivModToAbFunctor H Z ρZ n ⋙ equivSheafForget H Z ρZ Ab.{u}).obj G) ybar
    ((smallEtaleGeomPt_base Y y).symm ▸ hy)
  let M := (equivStalk H Y ρY (ZModULift.{u} n) y).obj (pf.obj G)
  have hU0 : IsZero (U.obj M) := hAb0.of_iso ((equivStalkForgetAbIso Y ρY n y).app (pf.obj G) ≪≫
    (smallEtaleGeomPt Y y).sheafFiber.mapIso ((equivModPushforwardCompForgetAbIso i hi n).app G))
  have : IsIso (U.map (0 : M ⟶ 0)) := by
    rw [U.map_zero]; exact ⟨0, hU0.eq_of_src _ _, (U.map_isZero (isZero_zero _)).eq_of_src _ _⟩
  have : IsIso (0 : M ⟶ 0) := isIso_of_reflects_iso (0 : M ⟶ 0) U
  exact (isZero_zero (MMod.{u} n)).of_iso (asIso (0 : M ⟶ 0))

private lemma exists_lift_closedImmersion_of_field {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] {Ω : Type u} [Field Ω] (xbar : Spec (.of Ω) ⟶ X)
    (hx : xbar default ∈ Set.range i) : ∃ zbar : Spec (.of Ω) ⟶ Z, zbar ≫ i = xbar := by
  obtain ⟨z, hz⟩ := hx
  have hker : i.ker ≤ xbar.ker := Scheme.IdealSheafData.le_def.mpr fun U s hs ↦ by
    by_cases hmem : xbar default ∈ U.1
    · have hi0 : i.stalkMap z (X.presheaf.germ U.1 (i z) (hz ▸ hmem) s) = 0 := by
        rw [Scheme.Hom.germ_stalkMap_apply, show i.app U.1 s = 0 by simpa [Scheme.Hom.ker_apply]
          using hs, map_zero]
      have hmem' : X.presheaf.germ U.1 (xbar default) hmem s ∈ IsLocalRing.maximalIdeal _ := by
        have hm : X.presheaf.germ U.1 (i z) (hz ▸ hmem) s ∈ IsLocalRing.maximalIdeal _ := by
          by_contra hu; exact not_isUnit_zero (hi0 ▸
            (IsLocalRing.notMem_maximalIdeal.mp hu).map (i.stalkMap z).hom)
        exact (fun (y : X) (hy : y ∈ U.1) (heq : y = xbar default)
          (h : X.presheaf.germ U.1 y hy s ∈ IsLocalRing.maximalIdeal _) ↦ by subst heq; exact h)
          (i z) (hz ▸ hmem) hz hm
      have hU_top : xbar ⁻¹ᵁ U.1 = ⊤ := eq_top_iff.mpr fun a _ ↦ Subsingleton.elim a default ▸ hmem
      have hF : IsField Γ(Spec (.of Ω), xbar ⁻¹ᵁ U.1) := MulEquiv.isField (Field.toIsField Ω)
        (((Spec (.of Ω)).presheaf.mapIso (eqToIso hU_top.symm).op ≪≫
          Scheme.ΓSpecIso (.of Ω)).commRingCatIsoToRingEquiv.toMulEquiv)
      rw [Scheme.Hom.ker_apply]; by_contra hne
      have hu_st : IsUnit (xbar.stalkMap default (X.presheaf.germ U.1 (xbar default) hmem s)) := by
        rw [Scheme.Hom.germ_stalkMap_apply]
        exact (isUnit_iff_exists_inv.mpr (hF.mul_inv_cancel hne)).map
          ((Spec (.of Ω)).presheaf.germ (xbar ⁻¹ᵁ U.1) default hmem).hom
      exact (IsLocalRing.mem_maximalIdeal _).mp hmem'
        (isUnit_of_map_unit (xbar.stalkMap default).hom _ hu_st)
    · have hU_bot : xbar ⁻¹ᵁ U.1 = ⊥ :=
        eq_bot_iff.mpr fun a ha ↦ hmem (Subsingleton.elim a default ▸ ha)
      have hsub : Subsingleton Γ(Spec (.of Ω), xbar ⁻¹ᵁ U.1) := by rw [hU_bot]; infer_instance
      rw [Scheme.Hom.ker_apply]; exact hsub.elim _ _
  exact ⟨IsClosedImmersion.lift i xbar hker, IsClosedImmersion.lift_fac i xbar hker⟩

private lemma forget_pushforward_unit_compat (f : Z ⟶ Y)
    (hf : ∀ h, (ρZ h).asIso.hom ≫ f = f ≫ (ρY h).asIso.hom)
    (G : Sheaf (ETop H Z ρZ) Ab.{u}) :
    let u := EBC f hf; let pfA := u.sheafPushforwardContinuous Ab.{u} (ETop H Y ρY) (ETop H Z ρZ)
    pfA.map ((equivSheafForgetAdj H Z ρZ).unit.app G) ≫
      (equivCoIndCompPushforwardIso f hf).hom.app ((equivSheafForget H Z ρZ Ab.{u}).obj G) =
    (equivSheafForgetAdj H Y ρY).homEquiv (pfA.obj G) _
      ((equivPushforwardCompForgetAbIso f hf).hom.app G) := by
  let u := EBC f hf; let eS := etaleBaseChangeIsoSmallEtaleBaseChange f
  refine sh_ext fun V ↦ ab_ext fun s ↦ funext fun k ↦ ?_
  have heq : (forgetActionFunctor H Z ρZ).map
        ((twistBaseChangeIso f hf k V.unop.toEtale ≪≫ eS.app _).inv) ≫
      twistShiftHom H Z ρZ (u.obj V.unop) k =
      (forgetActionFunctor H Z ρZ).map (eS.inv.app (twistEtaleObj H Y ρY k V.unop.toEtale)) ≫
      u.map (twistShiftHom H Y ρY V.unop k) :=
    EquivEtaleHom.hom_ext H Z ρZ (by change k⁻¹ * 1 = k⁻¹ * 1; rfl) <| by
      change (eS.inv.app _).left ≫ (twistBaseChangeIso f hf k V.unop.toEtale).inv.left ≫ 𝟙 _ =
        (eS.inv.app _).left ≫ (u.map (twistShiftHom H Y ρY V.unop k)).left
      rw [comp_id]; congr 1
  dsimp only [equivSheafForgetAdj, Adjunction.mkOfHomEquiv_unit_app,
    Adjunction.mkOfHomEquiv_homEquiv, forgetAdjTo, equivCoIndCompPushforwardIso,
    equivPushforwardCompForgetAbIso]
  exact (sh_map_comp G.obj _ _ s).trans <|
    (cH (cA (fun θ : _ ⟶ _ ↦ G.obj.map θ.op) heq) s).trans (sh_map_comp G.obj _ _ s).symm

private lemma equivModPullback_unit_compat (f : Z ⟶ Y)
    (hf : ∀ h, (ρZ h).asIso.hom ≫ f = f ≫ (ρY h).asIso.hom) (n : ℕ)
    (M : EquivModSheaf H Y ρY (ZModULift.{u} n)) :
    let u := EBC f hf; let JY := ETop H Y ρY; let JZ := ETop H Z ρZ
    let adjM := u.sheafAdjunctionContinuous (MMod.{u} n) JY JZ
    let GY := equivModToAbFunctor H Y ρY n ⋙ equivSheafForget H Y ρY Ab.{u}
    GY.map (adjM.unit.app M) ≫
      (equivModPushforwardCompForgetAbIso f hf n).hom.app ((u.sheafPullback (MMod.{u} n) JY JZ).obj
        M) ≫
      (f.smallEtalePushforward Ab.{u}).map ((equivModPullbackCompForgetAbIso f hf n).hom.app M) =
    (f.smallEtaleAdjunction Ab.{u}).unit.app (GY.obj M) := by
  let u := EBC f hf; let JY := ETop H Y ρY; let JZ := ETop H Z ρZ
  let adjM := u.sheafAdjunctionContinuous (MMod.{u} n) JY JZ
  let adjA := u.sheafAdjunctionContinuous Ab.{u} JY JZ
  let pbM := u.sheafPullback (MMod.{u} n) JY JZ
  let pfA := u.sheafPushforwardContinuous Ab.{u} JY JZ
  let pbA := u.sheafPullback Ab.{u} JY JZ
  let eMod := equivModPullbackCompModToAbIso f hf n; let eForg := equivPullbackCompForgetAbIso f hf
  let adjFY := equivSheafForgetAdj H Y ρY; let adjFZ := equivSheafForgetAdj H Z ρZ
  let adjS := f.smallEtaleAdjunction Ab.{u}
  have hMod : (equivModToAbFunctor H Y ρY n).map (adjM.unit.app M) =
      adjA.unit.app ((equivModToAbFunctor H Y ρY n).obj M) ≫ pfA.map (eMod.hom.app M) :=
    ((adjA.homEquiv_unit ((equivModToAbFunctor H Y ρY n).obj M)
      ((equivModToAbFunctor H Z ρZ n).obj (pbM.obj M))
      (modPullbackToAbHom f hf n M)).symm.trans (Equiv.apply_symm_apply _ _)).symm
  have hForg (F : Sheaf JY Ab.{u}) :
      (equivSheafForget H Y ρY Ab.{u}).map (adjA.unit.app F) ≫
        (equivPushforwardCompForgetAbIso f hf).hom.app (pbA.obj F) ≫
        (f.smallEtalePushforward Ab.{u}).map (eForg.inv.app F) =
      adjS.unit.app ((equivSheafForget H Y ρY Ab.{u}).obj F) := by
    apply (adjFY.homEquiv F _).injective
    have hu := unit_conjugateEquiv_symm (adjA.comp adjFZ) (adjFY.comp adjS)
      (equivCoIndCompPushforwardIso f hf).hom F
    have hR : adjFY.homEquiv F _ (adjS.unit.app ((equivSheafForget H Y ρY Ab.{u}).obj F)) =
        (adjA.comp adjFZ).unit.app F ≫ (equivCoIndCompPushforwardIso f hf).hom.app
          ((equivSheafForget H Z ρZ Ab.{u}).obj (pbA.obj F)) ≫
          (equivCoInd H Y ρY).map ((f.smallEtalePushforward Ab.{u}).map (eForg.inv.app F)) := by
      have h1 : (adjFY.comp adjS).unit.app F =
          adjFY.homEquiv F _ (adjS.unit.app ((equivSheafForget H Y ρY Ab.{u}).obj F)) := by
        simp [Adjunction.comp_unit, adjFY.homEquiv_unit]
      have h2 : (adjA.comp adjFZ).unit.app F ≫ (equivCoIndCompPushforwardIso f hf).hom.app
          ((equivSheafForget H Z ρZ Ab.{u}).obj (pbA.obj F)) = (adjFY.comp adjS).unit.app F ≫
            (equivCoInd H Y ρY).map ((f.smallEtalePushforward Ab.{u}).map (eForg.hom.app F)) := hu
      rw [← h1, ← assoc, h2, assoc, ← CategoryTheory.Functor.map_comp,
        ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app,
        CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]; exact (comp_id _).symm
    have hL : adjFY.homEquiv F _ ((equivSheafForget H Y ρY Ab.{u}).map (adjA.unit.app F) ≫
          (equivPushforwardCompForgetAbIso f hf).hom.app (pbA.obj F) ≫
          (f.smallEtalePushforward Ab.{u}).map (eForg.inv.app F)) =
        (adjA.comp adjFZ).unit.app F ≫ (equivCoIndCompPushforwardIso f hf).hom.app
          ((equivSheafForget H Z ρZ Ab.{u}).obj (pbA.obj F)) ≫
          (equivCoInd H Y ρY).map ((f.smallEtalePushforward Ab.{u}).map (eForg.inv.app F)) := by
      rw [adjFY.homEquiv_naturality_left, adjFY.homEquiv_naturality_right]
      have hA : (adjA.comp adjFZ).unit.app F =
          adjA.unit.app F ≫ pfA.map (adjFZ.unit.app (pbA.obj F)) := by
        simp [Adjunction.comp_unit]; rfl
      rw [hA, assoc, ← assoc (pfA.map _), forget_pushforward_unit_compat f hf (pbA.obj F)]; rfl
    exact hL.trans hR.symm
  have hnat : (equivSheafForget H Y ρY Ab.{u}).map (pfA.map (eMod.inv.app M)) ≫
      (equivPushforwardCompForgetAbIso f hf).hom.app (pbA.obj ((equivModToAbFunctor H Y ρY n).obj
        M)) = (equivPushforwardCompForgetAbIso f hf).hom.app ((equivModToAbFunctor H Z ρZ n).obj
          (pbM.obj M)) ≫ (f.smallEtalePushforward Ab.{u}).map ((equivSheafForget H Z ρZ Ab.{u}).map
            (eMod.inv.app M)) :=
    (equivPushforwardCompForgetAbIso f hf).hom.naturality (eMod.inv.app M)
  have hcancel : (equivSheafForget H Y ρY Ab.{u}).map (pfA.map (eMod.hom.app M)) ≫
      (equivPushforwardCompForgetAbIso f hf).hom.app
        ((equivModToAbFunctor H Z ρZ n).obj (pbM.obj M))
      ≫ (f.smallEtalePushforward Ab.{u}).map ((equivSheafForget H Z ρZ Ab.{u}).map
          (eMod.inv.app M)) = (equivPushforwardCompForgetAbIso f hf).hom.app
            (pbA.obj ((equivModToAbFunctor H Y ρY n).obj M)) := by
    rw [← hnat, ← assoc, ← CategoryTheory.Functor.map_comp, ← pfA.map_comp, Iso.hom_inv_id_app,
      pfA.map_id, CategoryTheory.Functor.map_id]; exact id_comp _
  have he1 : (equivModPushforwardCompForgetAbIso f hf n).hom.app (pbM.obj M) =
      (equivPushforwardCompForgetAbIso f hf).hom.app
        ((equivModToAbFunctor H Z ρZ n).obj (pbM.obj M)) :=
    sh_ext fun _ ↦ (id_comp _).trans <| (id_comp _).trans (comp_id _)
  have he2 : (equivModPullbackCompForgetAbIso f hf n).hom.app M =
      (equivSheafForget H Z ρZ Ab.{u}).map (eMod.inv.app M) ≫
        eForg.inv.app ((equivModToAbFunctor H Y ρY n).obj M) := by
    simp [equivModPullbackCompForgetAbIso, eMod, eForg]
  have hModF : (equivSheafForget H Y ρY Ab.{u}).map
        ((equivModToAbFunctor H Y ρY n).map (adjM.unit.app M)) =
      (equivSheafForget H Y ρY Ab.{u}).map (adjA.unit.app ((equivModToAbFunctor H Y ρY n).obj M)) ≫
        (equivSheafForget H Y ρY Ab.{u}).map (pfA.map (eMod.hom.app M)) :=
    (cA (equivSheafForget H Y ρY Ab.{u}).map hMod).trans (Functor.map_comp ..)
  have htail : (equivModPushforwardCompForgetAbIso f hf n).hom.app (pbM.obj M) ≫
      (f.smallEtalePushforward Ab.{u}).map ((equivModPullbackCompForgetAbIso f hf n).hom.app M) =
      ((equivPushforwardCompForgetAbIso f hf).hom.app ((equivModToAbFunctor H Z ρZ n).obj
          (pbM.obj M)) ≫ (f.smallEtalePushforward Ab.{u}).map ((equivSheafForget H Z ρZ Ab.{u}).map
            (eMod.inv.app M))) ≫
      (f.smallEtalePushforward Ab.{u}).map (eForg.inv.app ((equivModToAbFunctor H Y ρY n).obj M)) :=
    (congrArg₂ (· ≫ ·) he1 ((cA _ he2).trans (Functor.map_comp ..))).trans (assoc ..).symm
  exact (congrArg₂ (· ≫ ·) hModF htail).trans <| (assoc ..).trans <|
    (cA (_ ≫ ·) ((assoc ..).symm.trans <| (cA (· ≫ _) ((assoc ..).trans hcancel)))).trans
      (hForg ((equivModToAbFunctor H Y ρY n).obj M))

/-- For an equivariant closed immersion `i : Z ⟶ Y`, the unit `M ⟶ i_* i^* M` is an isomorphism
on geometric stalks at every point `y ∈ Set.range i`. -/
theorem isIso_equivStalk_closedPushforward_unit_of_mem (i : Z ⟶ Y) [IsClosedImmersion i]
    (hi : ∀ h, (ρZ h).asIso.hom ≫ i = i ≫ (ρY h).asIso.hom) (n : ℕ)
    (M : EquivModSheaf H Y ρY (ZModULift.{u} n)) (y : Y) (hy : y ∈ Set.range i) :
    IsIso ((equivStalk H Y ρY (ZModULift.{u} n) y).map
      (((equivBaseChangeFunctor i hi).sheafAdjunctionContinuous (ModuleCat.{u} (ZModULift.{u} n))
        (equivEtaleTopology H Y ρY) (equivEtaleTopology H Z ρZ)).unit.app M)) := by
  let u := EBC i hi; let JY := ETop H Y ρY; let JZ := ETop H Z ρZ
  let adjM := u.sheafAdjunctionContinuous (MMod.{u} n) JY JZ
  let pbM := u.sheafPullback (MMod.{u} n) JY JZ
  let pfM := u.sheafPushforwardContinuous (MMod.{u} n) JY JZ
  let GY := equivModToAbFunctor H Y ρY n ⋙ equivSheafForget H Y ρY Ab.{u}
  let ePF := equivModPushforwardCompForgetAbIso i hi n
  let ePB := equivModPullbackCompForgetAbIso i hi n; let U := forget₂ (MMod.{u} n) Ab.{u}
  let ybar : Spec (.of (SeparableClosure (Y.residueField y))) ⟶ Y :=
    (SpecToEquivOfField (SeparableClosure (Y.residueField y)) Y).symm
      ⟨y, CommRingCat.ofHom (algebraMap (Y.residueField y) _)⟩
  obtain ⟨zbar, hzbar⟩ := exists_lift_closedImmersion_of_field i ybar
    ((smallEtaleGeomPt_base Y y).symm ▸ hy)
  have hSt : IsIso ((smallEtaleGeomPt Y y).sheafFiber.map
      ((i.smallEtaleAdjunction Ab.{u}).unit.app (GY.obj M))) := by
    change IsIso ((Scheme.pointSmallEtale ybar).sheafFiber.map
      ((i.smallEtaleAdjunction Ab.{u}).unit.app (GY.obj M))); rw [← hzbar]; infer_instance
  let eSt := equivStalkForgetAbIso Y ρY n y
  let tail := ePF.hom.app (pbM.obj M) ≫ (i.smallEtalePushforward Ab.{u}).map (ePB.hom.app M)
  have h1 : IsIso ((smallEtaleGeomPt Y y).sheafFiber.map (GY.map (adjM.unit.app M))) := by
    have : IsIso (ePF.hom.app (pbM.obj M)) := NatIso.isIso_app_of_isIso ePF.hom _
    have : IsIso (ePB.hom.app M) := NatIso.isIso_app_of_isIso ePB.hom _
    have : IsIso ((smallEtaleGeomPt Y y).sheafFiber.map tail) := Functor.map_isIso _ tail
    have hcomp : (smallEtaleGeomPt Y y).sheafFiber.map (GY.map (adjM.unit.app M)) ≫
        (smallEtaleGeomPt Y y).sheafFiber.map tail = (smallEtaleGeomPt Y y).sheafFiber.map
          ((i.smallEtaleAdjunction Ab.{u}).unit.app (GY.obj M)) :=
      (Functor.map_comp ..).symm.trans (cA _ (equivModPullback_unit_compat i hi n M))
    have : IsIso ((smallEtaleGeomPt Y y).sheafFiber.map (GY.map (adjM.unit.app M)) ≫
        (smallEtaleGeomPt Y y).sheafFiber.map tail) := hcomp.symm ▸ hSt
    exact IsIso.of_isIso_comp_right _ ((smallEtaleGeomPt Y y).sheafFiber.map tail)
  have h2 : IsIso (U.map ((equivStalk H Y ρY (ZModULift.{u} n) y).map (adjM.unit.app M))) := by
    have : IsIso (eSt.hom.app M) := NatIso.isIso_app_of_isIso eSt.hom M
    have : IsIso (eSt.hom.app (pfM.obj (pbM.obj M))) := NatIso.isIso_app_of_isIso eSt.hom _
    have hnat : U.map ((equivStalk H Y ρY (ZModULift.{u} n) y).map (adjM.unit.app M)) ≫
        eSt.hom.app (pfM.obj (pbM.obj M)) =
        eSt.hom.app M ≫ (smallEtaleGeomPt Y y).sheafFiber.map (GY.map (adjM.unit.app M)) :=
      eSt.hom.naturality (adjM.unit.app M)
    have : IsIso (U.map ((equivStalk H Y ρY (ZModULift.{u} n) y).map (adjM.unit.app M)) ≫
        eSt.hom.app (pfM.obj (pbM.obj M))) := hnat.symm ▸ IsIso.comp_isIso
    exact IsIso.of_isIso_comp_right _ (eSt.hom.app (pfM.obj (pbM.obj M)))
  exact isIso_of_reflects_iso _ U

/-- Constant closed-support sheaf `Λ_Z = i_* 𝟙_Z` on `Y`. -/
@[expose] def equivClosedUnitSheaf (i : Z ⟶ Y)
    (hi : ∀ h, (ρZ h).asIso.hom ≫ i = i ≫ (ρY h).asIso.hom) (n : ℕ) :
    EquivModSheaf H Y ρY (ZModULift.{u} n) :=
  ((equivBaseChangeFunctor i hi).sheafPushforwardContinuous (ModuleCat.{u} (ZModULift.{u} n))
    (equivEtaleTopology H Y ρY) (equivEtaleTopology H Z ρZ)).obj (𝟙_ _)

/-- Canonical restriction morphism `u_Z : 𝟙_Y ⟶ i_* 𝟙_Z`. -/
@[expose] def equivClosedUnitHom (i : Z ⟶ Y)
    (hi : ∀ h, (ρZ h).asIso.hom ≫ i = i ≫ (ρY h).asIso.hom) (n : ℕ) :
    𝟙_ (EquivModSheaf H Y ρY (ZModULift.{u} n)) ⟶ equivClosedUnitSheaf i hi n :=
  ε ((equivBaseChangeFunctor i hi).sheafPushforwardContinuous (ModuleCat.{u} (ZModULift.{u} n))
    (equivEtaleTopology H Y ρY) (equivEtaleTopology H Z ρZ))

/-- On `y ∈ Set.range i`, `u_Z : 𝟙_Y ⟶ i_* 𝟙_Z` is an isomorphism on stalks. -/
theorem isIso_equivStalk_closedUnitHom_of_mem (i : Z ⟶ Y) [IsClosedImmersion i]
    (hi : ∀ h, (ρZ h).asIso.hom ≫ i = i ≫ (ρY h).asIso.hom) (n : ℕ) (y : Y)
    (hy : y ∈ Set.range i) :
    IsIso ((equivStalk H Y ρY (ZModULift.{u} n) y).map (equivClosedUnitHom i hi n)) := by
  let u := EBC i hi; let adj := u.sheafAdjunctionContinuous (MMod.{u} n) (ETop H Y ρY) (ETop H Z ρZ)
  let pf := u.sheafPushforwardContinuous (MMod.{u} n) (ETop H Y ρY) (ETop H Z ρZ)
  let pb := u.sheafPullback (MMod.{u} n) (ETop H Y ρY) (ETop H Z ρZ)
  have hmap : (equivStalk H Y ρY (ZModULift.{u} n) y).map (equivClosedUnitHom i hi n) =
      (equivStalk H Y ρY (ZModULift.{u} n) y).map (adj.unit.app (𝟙_ _)) ≫
        (equivStalk H Y ρY (ZModULift.{u} n) y).map (pf.map (η pb)) :=
    (cA (equivStalk H Y ρY (ZModULift.{u} n) y).map
      (Adjunction.unit_app_unit_comp_map_η (adj := adj)).symm).trans (Functor.map_comp ..)
  rw [hmap]
  have := isIso_equivStalk_closedPushforward_unit_of_mem i hi n (𝟙_ _) y hy
  have : IsIso (pf.map (η pb)) := Functor.map_isIso pf (η pb)
  have : IsIso ((equivStalk H Y ρY (ZModULift.{u} n) y).map (pf.map (η pb))) :=
    Functor.map_isIso (equivStalk H Y ρY (ZModULift.{u} n) y) (pf.map (η pb))
  exact IsIso.comp_isIso (f := (equivStalk H Y ρY (ZModULift.{u} n) y).map (adj.unit.app (𝟙_ _)))
    (h := (equivStalk H Y ρY (ZModULift.{u} n) y).map (pf.map (η pb)))

/-- Every geometric stalk of `Λ_Z = i_* 𝟙_Z` is flat over `ZModULift.{u} n`. -/
theorem flat_equivStalk_closedUnitSheaf (i : Z ⟶ Y) [IsClosedImmersion i]
    (hi : ∀ h, (ρZ h).asIso.hom ≫ i = i ≫ (ρY h).asIso.hom) (n : ℕ) (y : Y) :
    Module.Flat (ZModULift.{u} n)
      ((equivStalk H Y ρY (ZModULift.{u} n) y).obj (equivClosedUnitSheaf i hi n)) := by
  by_cases hy : y ∈ Set.range i
  · have := isIso_equivStalk_closedUnitHom_of_mem i hi n y hy
    have : Module.Flat (ZModULift.{u} n)
        ((equivStalk H Y ρY (ZModULift.{u} n) y).obj (𝟙_ (ModSh H Y ρY (ZModULift.{u} n)))) :=
      Module.Flat.of_linearEquiv (εIso (equivStalk H Y ρY (ZModULift.{u} n) y)).symm.toLinearEquiv
    exact Module.Flat.of_linearEquiv (asIso
      ((equivStalk H Y ρY (ZModULift.{u} n) y).map (equivClosedUnitHom i hi n))).symm.toLinearEquiv
  · have h0 := isZero_equivStalk_closedPushforward_of_notMem i hi n (𝟙_ _) y hy
    have : Subsingleton ((equivStalk H Y ρY (ZModULift.{u} n) y).obj
        (equivClosedUnitSheaf i hi n)) := ⟨fun a b ↦ by
      have h1 : (𝟙 _ : (equivStalk H Y ρY (ZModULift.{u} n) y).obj
          (equivClosedUnitSheaf i hi n) ⟶ _) = 0 := h0.eq_of_src _ _
      exact ((cH h1 a).trans rfl).trans ((cH h1 b).trans rfl).symm⟩
    exact Module.Flat.of_linearEquiv (LinearEquiv.ofSubsingleton
      (R := ZModULift.{u} n) (M := _) (M₂ := PUnit.{u + 1}))

/-- Tensoring on the left with `Λ_Z = i_* 𝟙_Z` is exact. -/
theorem exact_tensorLeft_equivClosedUnitSheaf (i : Z ⟶ Y) [IsClosedImmersion i]
    (hi : ∀ h, (ρZ h).asIso.hom ≫ i = i ≫ (ρY h).asIso.hom) (n : ℕ) :
    PreservesFiniteLimits (tensorLeft (equivClosedUnitSheaf i hi n)) ∧
      PreservesFiniteColimits (tensorLeft (equivClosedUnitSheaf i hi n)) :=
  ((Functor.exact_tfae (tensorLeft (equivClosedUnitSheaf i hi n))).out 2 4).mp
    fun (K : ShortComplex _) (hK : K.Exact) ↦
      (exact_iff_forall_equivStalk H Y ρY (ZModULift.{u} n)).mpr fun y ↦
        have := flat_equivStalk_closedUnitSheaf i hi n y
        let Sx := equivStalk H Y ρY (ZModULift.{u} n) y
        (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk
          (μIso Sx (equivClosedUnitSheaf i hi n) K.X₁)
          (μIso Sx (equivClosedUnitSheaf i hi n) K.X₂)
          (μIso Sx (equivClosedUnitSheaf i hi n) K.X₃)
          (μ_natural_right Sx _ K.f).symm (μ_natural_right Sx _ K.g).symm)).mp
          (Module.Flat.lTensor_shortComplex_exact (Sx.obj _) _ (hK.map Sx))

/-- Projection formula morphism `Λ_Z ⊗ M ⟶ i_* (i^* M)`. -/
@[expose] def equivClosedProjFormHom (i : Z ⟶ Y)
    (hi : ∀ h, (ρZ h).asIso.hom ≫ i = i ≫ (ρY h).asIso.hom) (n : ℕ)
    (M : EquivModSheaf H Y ρY (ZModULift.{u} n)) :
    equivClosedUnitSheaf i hi n ⊗ M ⟶
      ((equivBaseChangeFunctor i hi).sheafPushforwardContinuous (ModuleCat.{u} (ZModULift.{u} n))
        (equivEtaleTopology H Y ρY) (equivEtaleTopology H Z ρZ)).obj
        (((equivBaseChangeFunctor i hi).sheafPullback (ModuleCat.{u} (ZModULift.{u} n))
          (equivEtaleTopology H Y ρY) (equivEtaleTopology H Z ρZ)).obj M) :=
  (equivClosedUnitSheaf i hi n ◁ ((equivBaseChangeFunctor i hi).sheafAdjunctionContinuous
      (ModuleCat.{u} (ZModULift.{u} n)) (equivEtaleTopology H Y ρY)
      (equivEtaleTopology H Z ρZ)).unit.app M) ≫
    μ ((equivBaseChangeFunctor i hi).sheafPushforwardContinuous (ModuleCat.{u} (ZModULift.{u} n))
        (equivEtaleTopology H Y ρY) (equivEtaleTopology H Z ρZ)) (𝟙_ _)
      (((equivBaseChangeFunctor i hi).sheafPullback (ModuleCat.{u} (ZModULift.{u} n))
        (equivEtaleTopology H Y ρY) (equivEtaleTopology H Z ρZ)).obj M) ≫
    ((equivBaseChangeFunctor i hi).sheafPushforwardContinuous (ModuleCat.{u} (ZModULift.{u} n))
        (equivEtaleTopology H Y ρY) (equivEtaleTopology H Z ρZ)).map (λ_ _).hom

/-- Projection-formula unit triangle: `u_Z ▷ M ≫ projForm = λ_M ≫ adj.unit M`. -/
theorem equivClosedUnitHom_whiskerRight_projFormHom (i : Z ⟶ Y)
    (hi : ∀ h, (ρZ h).asIso.hom ≫ i = i ≫ (ρY h).asIso.hom) (n : ℕ)
    (M : EquivModSheaf H Y ρY (ZModULift.{u} n)) :
    (equivClosedUnitHom i hi n ▷ M) ≫ equivClosedProjFormHom i hi n M =
      (λ_ M).hom ≫ ((equivBaseChangeFunctor i hi).sheafAdjunctionContinuous
        (ModuleCat.{u} (ZModULift.{u} n)) (equivEtaleTopology H Y ρY)
        (equivEtaleTopology H Z ρZ)).unit.app M := by
  let u := EBC i hi; let adj := u.sheafAdjunctionContinuous (MMod.{u} n) (ETop H Y ρY) (ETop H Z ρZ)
  let pf := u.sheafPushforwardContinuous (MMod.{u} n) (ETop H Y ρY) (ETop H Z ρZ)
  let pb := u.sheafPullback (MMod.{u} n) (ETop H Y ρY) (ETop H Z ρZ)
  change (ε pf ▷ M) ≫ (pf.obj (𝟙_ _) ◁ adj.unit.app M) ≫ μ pf (𝟙_ _) (pb.obj M) ≫
    pf.map (λ_ (pb.obj M)).hom = (λ_ M).hom ≫ adj.unit.app M
  rw [← assoc, ← whisker_exchange, assoc]
  exact (cA (_ ◁ adj.unit.app M ≫ ·) (Functor.LaxMonoidal.left_unitality pf (pb.obj M)).symm).trans
    (leftUnitor_naturality (adj.unit.app M))

/-- **Equivariant Closed Projection Formula**: `Λ_Z ⊗ M ≅ i_* (i^* M)` for closed `i : Z ⟶ Y`. -/
def equivClosedProjFormIso (i : Z ⟶ Y) [IsClosedImmersion i]
    (hi : ∀ h, (ρZ h).asIso.hom ≫ i = i ≫ (ρY h).asIso.hom) (n : ℕ)
    (M : EquivModSheaf H Y ρY (ZModULift.{u} n)) :
    equivClosedUnitSheaf i hi n ⊗ M ≅
      ((equivBaseChangeFunctor i hi).sheafPushforwardContinuous (ModuleCat.{u} (ZModULift.{u} n))
        (equivEtaleTopology H Y ρY) (equivEtaleTopology H Z ρZ)).obj
        (((equivBaseChangeFunctor i hi).sheafPullback (ModuleCat.{u} (ZModULift.{u} n))
          (equivEtaleTopology H Y ρY) (equivEtaleTopology H Z ρZ)).obj M) :=
  have : IsIso (equivClosedProjFormHom i hi n M) :=
    isIso_of_forall_equivStalk H Y ρY (ZModULift.{u} n) _ fun y ↦ by
      let S := equivStalk H Y ρY (ZModULift.{u} n) y
      by_cases hy : y ∈ Set.range i
      · have hu := isIso_equivStalk_closedUnitHom_of_mem i hi n y hy
        have hadj := isIso_equivStalk_closedPushforward_unit_of_mem i hi n M y hy
        have htri := cA S.map (equivClosedUnitHom_whiskerRight_projFormHom i hi n M)
        rw [S.map_comp, S.map_comp] at htri
        have hW : IsIso (S.map (equivClosedUnitHom i hi n ▷ M)) := by
          have hm := μ_natural_left S (equivClosedUnitHom i hi n) M
          have : IsIso (μ S (𝟙_ _) M ≫ S.map (equivClosedUnitHom i hi n ▷ M)) :=
            hm ▸ IsIso.comp_isIso
          exact IsIso.of_isIso_comp_left (μ S (𝟙_ _) M) _
        have : IsIso (S.map (equivClosedUnitHom i hi n ▷ M) ≫
            S.map (equivClosedProjFormHom i hi n M)) := htri.symm ▸ IsIso.comp_isIso
        exact IsIso.of_isIso_comp_left (S.map (equivClosedUnitHom i hi n ▷ M)) _
      · have h0L : IsZero (S.obj (equivClosedUnitSheaf i hi n ⊗ M)) :=
          ((tensorRight (S.obj M)).map_isZero
            (isZero_equivStalk_closedPushforward_of_notMem i hi n (𝟙_ _) y hy)).of_iso
            (μIso S (equivClosedUnitSheaf i hi n) M).symm
        have h0R := isZero_equivStalk_closedPushforward_of_notMem i hi n
          (((EBC i hi).sheafPullback (MMod.{u} n) (ETop H Y ρY) (ETop H Z ρZ)).obj M) y hy
        exact ⟨0, h0L.eq_of_src _ _, h0R.eq_of_src _ _⟩
  asIso (equivClosedProjFormHom i hi n M)

/-- Underlying morphism of `equivClosedProjFormIso` is `equivClosedProjFormHom`. -/
@[simp] theorem equivClosedProjFormIso_hom (i : Z ⟶ Y) [IsClosedImmersion i]
    (hi : ∀ h, (ρZ h).asIso.hom ≫ i = i ≫ (ρY h).asIso.hom) (n : ℕ)
    (M : EquivModSheaf H Y ρY (ZModULift.{u} n)) :
    (equivClosedProjFormIso i hi n M).hom = equivClosedProjFormHom i hi n M := by
  unfold equivClosedProjFormIso; rfl

end ClosedPushforward

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivClosedSupport
