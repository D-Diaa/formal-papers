/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.DirectSum.Ring
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Sites.Monoidal
public import Mathlib.CategoryTheory.Sites.Point.Monoidal
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Flat.CategoryTheory
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivProjAction
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleSite
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleTopos
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.EtaleYonedaCup
public import TauCeti.CategoryTheory.Sites.ConstantSheaf

import Mathlib.Tactic.Ring

/-! # Equivariant Étale Module Sheaves and the Graded-Commutative Ring `EquivEvenTateRing`
Following Grothendieck (*Tohoku Math. J.* **9** (1957); SGA 4 IV/VII), Yoneda (*J. Fac. Sci. Univ.
Tokyo* **7** (1954), 193–227), and Soulé (*Invent. Math.* **55** (1979), 251–295), we build the
monoidal `Λ`-linear structure on `EquivModSheaf`, `μ_{n,X}^{⊗k}`, `EquivEvenTateRing`, pullback. -/
public noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.BraidedCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal Abelian
  Opposite AlgebraicGeometry Scheme TauCeti
  PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleSite
  PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleTopos
  PaperLib.NumberTheory.Iwasawa.SouleChernTower.EtaleYonedaCup
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivProjAction
open scoped TensorProduct ZeroObject
namespace PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivTateRing
universe u
private abbrev ESite := @EquivEtaleSite

private abbrev ETop := @equivEtaleTopology

private abbrev EBC := @equivBaseChangeFunctor

private abbrev ModSh := @EquivModSheaf

private abbrev wL := @Functor.whiskerLeft

private abbrev S2P := @sheafToPresheaf
/-! ### 1. Equivariant Module Sheaves, Stalkwise Flatness, and Tate-Twist Sheaves -/
section EquivModSheaves
variable (H : Type u) [Group H] (X : Scheme.{u}) (ρ : H →* Aut X) (Λ : Type u) [CommRing Λ]
instance isMonoidal_W_equivEtaleTopology :
    ((equivEtaleTopology H X ρ).W (A := ModuleCat.{u} Λ)).IsMonoidal :=
  have : PreservesLimitsOfSize.{u + 1, u + 1} (CategoryTheory.forget (ModuleCat.{u} Λ)) :=
    (ModuleCat.adj.{u} Λ).rightAdjoint_preservesLimits
  have : (ETop H X ρ).HasSheafCompose (CategoryTheory.forget (ModuleCat.{u} Λ)) :=
    hasSheafCompose_of_preservesMulticospan _ _
  instIsMonoidalFunctorOppositeWOfHasSheafComposeForgetOfHasEnoughPoints.{u} (C := ESite H X ρ)
    (J := ETop H X ρ) (ModuleCat.{u} Λ)

instance monoidalCategoryEquivModSheaf : MonoidalCategory (EquivModSheaf H X ρ Λ) :=
  Sheaf.monoidalCategory _ _

instance symmetricCategoryEquivModSheaf : SymmetricCategory (EquivModSheaf H X ρ Λ) :=
  Sheaf.symmetricCategory _ _

instance laxMonoidalSheafToPresheafEquivMod :
    (sheafToPresheaf (equivEtaleTopology H X ρ) (ModuleCat.{u} Λ)).LaxMonoidal :=
  (sheafificationAdjunction (equivEtaleTopology H X ρ) (ModuleCat.{u} Λ)).rightAdjointLaxMonoidal

/-- Geometric stalk functor on `EquivModSheaf H X ρ Λ` at `x : X`. -/
abbrev equivStalk (x : X) : EquivModSheaf H X ρ Λ ⥤ ModuleCat.{u} Λ :=
  (equivGeomPoint H X ρ x).sheafFiber

instance additive_equivStalk (x : X) : (equivStalk H X ρ Λ x).Additive where
  map_add {F _} f g := (equivGeomPoint H X ρ x).presheafFiber_hom_ext fun U u ↦ by
    let Φ := equivGeomPoint H X ρ x; let t := Φ.toPresheafFiber U u F.obj
    change t ≫ Φ.presheafFiber.map (f.hom + g.hom) =
      t ≫ (Φ.presheafFiber.map f.hom + Φ.presheafFiber.map g.hom)
    simp only [t, Preadditive.comp_add, GrothendieckTopology.Point.toPresheafFiber_naturality,
      NatTrans.app_add, Preadditive.add_comp]

instance linear_equivStalk (x : X) : (equivStalk H X ρ Λ x).Linear Λ where
  map_smul {F _} f r := (equivGeomPoint H X ρ x).presheafFiber_hom_ext fun U u ↦ by
    let Φ := equivGeomPoint H X ρ x; let t := Φ.toPresheafFiber U u F.obj
    change t ≫ Φ.presheafFiber.map (r • f.hom) = t ≫ (r • Φ.presheafFiber.map f.hom)
    simp only [t, Linear.comp_smul, GrothendieckTopology.Point.toPresheafFiber_naturality,
      NatTrans.app_smul, Linear.smul_comp]

/-- Equivariant geometric stalks jointly reflect isomorphisms in `EquivModSheaf H X ρ Λ`. -/
theorem isIso_of_forall_equivStalk {F G : EquivModSheaf H X ρ Λ} (f : F ⟶ G)
    (h : ∀ x : X, IsIso ((equivStalk H X ρ Λ x).map f)) : IsIso f :=
  have : ∀ Φ : (ObjectProperty.ofObj (equivGeomPoint H X ρ)).FullSubcategory,
      IsIso (Φ.obj.sheafFiber.map f) := fun ⟨_, ⟨x⟩⟩ ↦ h x
  ((isConservativeFamilyOfPoints_equivGeomPoint H X ρ).jointlyReflectIsomorphisms _).isIso f

/-- Equivariant geometric stalks are jointly faithful on `EquivModSheaf H X ρ Λ`. -/
theorem hom_ext_of_forall_equivStalk {F G : EquivModSheaf H X ρ Λ} {f g : F ⟶ G}
    (h : ∀ x : X, (equivStalk H X ρ Λ x).map f = (equivStalk H X ρ Λ x).map g) : f = g := by
  suffices h0 : f - g = 0 from sub_eq_zero.mp h0
  have : IsIso (kernel.ι (f - g)) := isIso_of_forall_equivStalk H X ρ Λ _ fun x ↦ by
    let Sx := equivStalk H X ρ Λ x; have hk := KernelFork.mapIsLimit _ (kernelIsKernel (f - g)) Sx
    have hz := KernelFork.IsLimit.ofι (𝟙 (Sx.obj F)) (by rw [Functor.map_sub, h x, sub_self,
      comp_zero] : 𝟙 _ ≫ Sx.map (f - g) = 0) (fun k _ ↦ k) (fun _ _ ↦ comp_id _)
      (fun _ _ _ hm ↦ (comp_id _).symm.trans hm)
    rw [show Sx.map (kernel.ι (f - g)) = (IsLimit.conePointUniqueUpToIso hk hz).hom from
      (comp_id _).symm.trans (IsLimit.conePointUniqueUpToIso_hom_comp hk hz .zero).symm]
    infer_instance
  rw [← id_comp (f - g), ← IsIso.inv_hom_id (kernel.ι (f - g)), assoc, kernel.condition, comp_zero]

/-- A sheaf with zero geometric stalks at all `x : X` is zero. -/
theorem isZero_of_forall_equivStalk {F : EquivModSheaf H X ρ Λ}
    (h : ∀ x : X, IsZero ((equivStalk H X ρ Λ x).obj F)) : IsZero F :=
  have : IsIso (0 : F ⟶ 0) := isIso_of_forall_equivStalk H X ρ Λ _ fun x ↦
    ⟨0, (h x).eq_of_src _ _, ((equivStalk H X ρ Λ x).map_isZero (isZero_zero _)).eq_of_src _ _⟩
  (isZero_zero _).of_iso (asIso (0 : F ⟶ 0))

/-- Exactness in `EquivModSheaf H X ρ Λ` is detected on geometric stalks. -/
theorem exact_iff_forall_equivStalk {S : ShortComplex (EquivModSheaf H X ρ Λ)} : S.Exact ↔
    ∀ x : X, (S.map (equivStalk H X ρ Λ x)).Exact := ⟨fun h _ ↦ h.map _, fun h ↦
  (ShortComplex.exact_iff_isZero_homology S).mpr <| isZero_of_forall_equivStalk H X ρ Λ fun x ↦
    ((ShortComplex.exact_iff_isZero_homology _).mp (h x)).of_iso (S.mapHomologyIso _).symm⟩

/-- Godement embedding into a product of skyscraper sheaves is a monomorphism. -/
theorem mono_godement_equivModSheaf {F : EquivModSheaf H X ρ Λ} (M : X → ModuleCat.{u} Λ)
    (j : ∀ x, (equivStalk H X ρ Λ x).obj F ⟶ M x) [∀ x, Mono (j x)] :
    Mono (Pi.lift (f := fun x : X ↦ (equivGeomPoint H X ρ x).skyscraperSheaf (M x)) fun x ↦
      ((equivGeomPoint H X ρ x).skyscraperSheafAdjunction.homEquiv F (M x)) (j x)) := by
  let Φ := equivGeomPoint H X ρ; let Sky x := (Φ x).skyscraperSheaf (M x)
  let ι : F ⟶ ∏ᶜ Sky := Pi.lift fun x ↦ ((Φ x).skyscraperSheafAdjunction.homEquiv F (M x)) (j x)
  exact ⟨fun {_} _ _ hg ↦ hom_ext_of_forall_equivStalk H X ρ Λ fun x ↦ by
    let adj := (Φ x).skyscraperSheafAdjunction (A := ModuleCat.{u} Λ); let S := equivStalk H X ρ Λ x
    have hcomp : S.map ι ≫ (S.map (Pi.π Sky x) ≫ adj.counit.app (M x)) = j x := by
      rw [← assoc, ← Functor.map_comp, show ι ≫ Pi.π Sky x = (adj.homEquiv F (M x)) (j x) from
        limit.lift_π (Fan.mk F _) (.mk x)]
      exact (adj.homEquiv_counit F (M x) _).symm.trans ((adj.homEquiv F (M x)).symm_apply_apply _)
    have : Mono (S.map ι) := mono_of_mono_fac hcomp
    exact (cancel_mono _).mp (by rw [← Functor.map_comp, ← Functor.map_comp, hg])⟩

instance monoidalPreadditive_equivModSheaf : MonoidalPreadditive (EquivModSheaf H X ρ Λ) where
  whiskerLeft_zero {_ _ _} := hom_ext_of_forall_equivStalk H X ρ Λ fun _ ↦ by
    simp [map_whiskerLeft, MonoidalPreadditive.whiskerLeft_zero]
  zero_whiskerRight {_ _ _} := hom_ext_of_forall_equivStalk H X ρ Λ fun _ ↦ by
    simp [map_whiskerRight, MonoidalPreadditive.zero_whiskerRight]
  whiskerLeft_add {_ _ _} _ _ := hom_ext_of_forall_equivStalk H X ρ Λ fun _ ↦ by
    simp only [map_whiskerLeft, Functor.map_add, MonoidalPreadditive.whiskerLeft_add,
      Preadditive.add_comp, Preadditive.comp_add]
  add_whiskerRight {_ _ _} _ _ := hom_ext_of_forall_equivStalk H X ρ Λ fun _ ↦ by
    simp only [map_whiskerRight, Functor.map_add, MonoidalPreadditive.add_whiskerRight,
      Preadditive.add_comp, Preadditive.comp_add]

instance monoidalLinear_equivModSheaf : MonoidalLinear Λ (EquivModSheaf H X ρ Λ) where
  whiskerLeft_smul _ {_ _} _ _ := hom_ext_of_forall_equivStalk H X ρ Λ fun _ ↦ by
    simp only [map_whiskerLeft, Functor.map_smul, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul]
  smul_whiskerRight _ {_ _} _ _ := hom_ext_of_forall_equivStalk H X ρ Λ fun _ ↦ by
    simp only [map_whiskerRight, Functor.map_smul, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp, Linear.comp_smul]
end EquivModSheaves
section EquivStalkwiseFlat
variable {H : Type u} [Group H] {X : Scheme.{u}} {ρ : H →* Aut X} (Λ : Type u) [CommRing Λ]
/-- Stalkwise flatness predicate on `EquivModSheaf H X ρ Λ`. -/
@[expose] def IsEquivStalkwiseFlat (F : EquivModSheaf H X ρ Λ) : Prop :=
  ∀ x : X, Module.Flat Λ ((equivStalk H X ρ Λ x).obj F)

/-- Unfolding lemma for `IsEquivStalkwiseFlat`. -/
theorem isEquivStalkwiseFlat_iff (F : EquivModSheaf H X ρ Λ) :
    IsEquivStalkwiseFlat Λ F ↔ ∀ x : X, Module.Flat Λ ((equivStalk H X ρ Λ x).obj F) := Iff.rfl

theorem isEquivStalkwiseFlat_unit : IsEquivStalkwiseFlat Λ (𝟙_ (EquivModSheaf H X ρ Λ)) := fun x ↦
  Module.Flat.of_linearEquiv (εIso (equivStalk H X ρ Λ x)).symm.toLinearEquiv

theorem isEquivStalkwiseFlat_tensor {F G : EquivModSheaf H X ρ Λ} (hF : IsEquivStalkwiseFlat Λ F)
    (hG : IsEquivStalkwiseFlat Λ G) : IsEquivStalkwiseFlat Λ (F ⊗ G) := fun x ↦ by
  let Fx := (equivStalk H X ρ Λ x).obj F; let Gx := (equivStalk H X ρ Λ x).obj G
  have := hF x; have := hG x; have : Module.Flat Λ (Fx ⊗ Gx : ModuleCat.{u} Λ) :=
    (Module.Flat.iff_preservesFiniteLimits_tensorLeft _).mpr <| preservesFiniteLimits_of_natIso
      (NatIso.ofComponents (fun Z ↦ α_ Fx Gx Z) (fun f ↦ associator_naturality_right Fx Gx f) :
        tensorLeft (Fx ⊗ Gx) ≅ tensorLeft Gx ⋙ tensorLeft Fx).symm
  exact Module.Flat.of_linearEquiv (μIso (equivStalk H X ρ Λ x) F G).symm.toLinearEquiv

/-- Tensoring on the left with a stalkwise-flat equivariant sheaf is exact. -/
theorem exact_tensorLeft_of_isEquivStalkwiseFlat {F : EquivModSheaf H X ρ Λ}
    (hF : IsEquivStalkwiseFlat Λ F) :
    PreservesFiniteLimits (tensorLeft F) ∧ PreservesFiniteColimits (tensorLeft F) :=
  ((Functor.exact_tfae (tensorLeft F)).out 2 4).mp fun (K : ShortComplex _) (hK : K.Exact) ↦
    (exact_iff_forall_equivStalk ..).mpr fun x ↦ have := hF x; let Sx := equivStalk H X ρ Λ x
      (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk (μIso Sx F K.X₁) (μIso Sx F K.X₂)
        (μIso Sx F K.X₃) (μ_natural_right Sx F K.f).symm (μ_natural_right Sx F K.g).symm)).mp
        (Module.Flat.lTensor_shortComplex_exact (Sx.obj F) _ (hK.map Sx))

/-- Tensoring on the right with a stalkwise-flat equivariant sheaf is exact. -/
theorem exact_tensorRight_of_isEquivStalkwiseFlat {G : EquivModSheaf H X ρ Λ}
    (hG : IsEquivStalkwiseFlat Λ G) :
    PreservesFiniteLimits (tensorRight G) ∧ PreservesFiniteColimits (tensorRight G) :=
  have h := exact_tensorLeft_of_isEquivStalkwiseFlat Λ hG; have := h.1; have := h.2
  ⟨preservesFiniteLimits_of_natIso (tensorLeftIsoTensorRight G),
    preservesFiniteColimits_of_natIso (tensorLeftIsoTensorRight G)⟩
end EquivStalkwiseFlat
section EquivMuAndTate
variable (H : Type u) [Group H] (X : Scheme.{u}) (ρ : H →* Aut X)
/-- Presheaf `U ↦ μ_n(Γ(U, ⊤))` of `ZModULift.{u} n`-modules on `EquivEtaleSite H X ρ`. -/
@[expose] def muModEquivPresheaf (n : ℕ) :
    (EquivEtaleSite H X ρ)ᵒᵖ ⥤ ModuleCat.{u} (ZModULift.{u} n) where
  obj U := ModuleCat.of (ZModULift.{u} n) (RootsOfUnityZMod Γ(U.unop.toEtale.left, ⊤) n)
  map f := ModuleCat.ofHom (rootsOfUnityZModMap n f.unop.left.appTop.hom)
  map_id U := by
    ext u; exact congrArg Additive.ofMul <| Subtype.ext <| Units.ext <| by
      change (Scheme.Hom.appTop (𝟙 U.unop.toEtale.left)).hom (u.toMul.1 : _) = _; simp; rfl
  map_comp f g := by
    ext u; exact congrArg Additive.ofMul <| Subtype.ext <| Units.ext <| by
      change (g.unop.left ≫ f.unop.left).appTop.hom (u.toMul.1 : _) = _
      rw [Scheme.Hom.comp_appTop]; rfl

/-- Equivariant small-étale `ZModULift.{u} n`-module sheaf `μ_{n, X}`. -/
@[expose] def muModEquivSheaf (n : ℕ) : EquivModSheaf H X ρ (ZModULift.{u} n) :=
  ⟨muModEquivPresheaf H X ρ n, fun T ↦ (isSheaf_equivEtaleTopology_iff H X ρ _).mpr <|
    Presieve.isSheaf_iso (smallEtaleTopology X) (NatIso.ofComponents (fun _ ↦ Iso.refl _)
      fun _ ↦ rfl) ((muModEtaleSheaf X n).2 T)⟩

/-- Equivariant `k`-th Tate-twist sheaf `μ_{n, X}^{⊗ k}`. -/
abbrev tateTwistEquivSheaf (n : ℕ) : ℕ → EquivModSheaf H X ρ (ZModULift.{u} n)
  | 0 => 𝟙_ (EquivModSheaf H X ρ (ZModULift.{u} n))
  | k + 1 => tateTwistEquivSheaf n k ⊗ muModEquivSheaf H X ρ n

/-- Canonical multiplication isomorphism `μ^{⊗ a} ⊗ μ^{⊗ b} ≅ μ^{⊗ (a + b)}`. -/
@[expose] def tateTwistEquivMulIso (n a : ℕ) : ∀ b : ℕ, tateTwistEquivSheaf H X ρ n a ⊗
    tateTwistEquivSheaf H X ρ n b ≅ tateTwistEquivSheaf H X ρ n (a + b)
  | 0 => ρ_ _
  | b + 1 => (α_ _ _ _).symm ≪≫ whiskerRightIso (tateTwistEquivMulIso n a b) _

/-- Reindexed Tate-twist multiplication isomorphism for `a + b = c`. -/
@[expose] def tateTwistEquivMulIsoOfEq (n : ℕ) {a b c : ℕ} (h : a + b = c) :
    tateTwistEquivSheaf H X ρ n a ⊗ tateTwistEquivSheaf H X ρ n b ≅ tateTwistEquivSheaf H X ρ n c :=
  tateTwistEquivMulIso H X ρ n a b ≪≫ eqToIso (congrArg (tateTwistEquivSheaf H X ρ n) h)

/-- Rank-1 freeness of geometric stalks of `muModEquivSheaf H X ρ n` when `IsUnit (n : Γ(X, ⊤))`. -/
@[expose] def equivStalkMuModIso (n : ℕ) (hn : IsUnit (n : Γ(X, ⊤))) (x : X) :
    (equivStalk H X ρ (ZModULift.{u} n) x).obj (muModEquivSheaf H X ρ n) ≅
      ModuleCat.of (ZModULift.{u} n) (ZModULift.{u} n) :=
  ((smallEtaleGeomPt X x).sheafFiberMapIso (forgetActionFunctor H X ρ) (equivEtaleTopology H X ρ)
    _).app _ ≪≫ (smallEtaleGeomPt X x).sheafFiber.mapIso (ObjectProperty.isoMk
      (Presheaf.IsSheaf (smallEtaleTopology X)) (NatIso.ofComponents (fun _ ↦ Iso.refl _)
        fun _ ↦ (comp_id _).trans (id_comp _).symm) :
      (equivSheafForget H X ρ (ModuleCat.{u} (ZModULift.{u} n))).obj (muModEquivSheaf H X ρ n) ≅
        muModEtaleSheaf X n) ≪≫ etaleStalkMuModEtaleSheafIsoSelf X n hn _

/-- Every geometric stalk of `tateTwistEquivSheaf H X ρ n k` is free of rank 1 over `ZModULift`. -/
@[expose] def equivStalkTateTwistIso (n : ℕ) (hn : IsUnit (n : Γ(X, ⊤))) (x : X) : ∀ k : ℕ,
    (equivStalk H X ρ (ZModULift.{u} n) x).obj (tateTwistEquivSheaf H X ρ n k) ≅
      ModuleCat.of (ZModULift.{u} n) (ZModULift.{u} n)
  | 0 => (εIso (equivStalk H X ρ (ZModULift.{u} n) x)).symm
  | k + 1 => (μIso (equivStalk H X ρ (ZModULift.{u} n) x) _ _).symm ≪≫
      tensorIso (equivStalkTateTwistIso n hn x k) (equivStalkMuModIso H X ρ n hn x) ≪≫ λ_ _

theorem isEquivStalkwiseFlat_tateTwistEquivSheaf (n : ℕ) (hn : IsUnit (n : Γ(X, ⊤))) (k : ℕ) :
    IsEquivStalkwiseFlat (ZModULift.{u} n) (tateTwistEquivSheaf H X ρ n k) := fun x ↦
  Module.Flat.of_linearEquiv (equivStalkTateTwistIso H X ρ n hn x k).toLinearEquiv

/-- Bigraded equivariant Tate-twist cohomology `H^p_H(X, μ_n^{⊗ k})`. -/
abbrev EquivTateCohom (n p k : ℕ) : Type u :=
  Ext.{u} (𝟙_ (EquivModSheaf H X ρ (ZModULift.{u} n))) (tateTwistEquivSheaf H X ρ n k) p

/-- Unit element `1 ∈ EquivTateCohom H X ρ n 0 0`. -/
@[expose] def equivTateOne (n : ℕ) : EquivTateCohom H X ρ n 0 0 := Ext.mk₀ (𝟙 _)
end EquivMuAndTate
private abbrev TT := @tateTwistEquivSheaf
section ZModGradedComm
private def DivZMod (n : ℕ) (M : Type u) [AddCommGroup M] : Prop :=
  ∀ d q : ℕ, d * q = n → ∀ y : M, q • y = 0 → ∃ c : M, d • c = y

private lemma zmodULift_nsmul (n : ℕ) {M : Type u} [AddCommGroup M] [Module (ZModULift.{u} n) M]
    (k : ℕ) (m : M) : (k : ZModULift.{u} n) • m = k • m := by rw [← nsmul_one, smul_assoc, one_smul]

private lemma divZMod_zmodULift (n : ℕ) [NeZero n] : DivZMod n (ZModULift.{u} n) :=
  fun d q hdq y hqy ↦ by
    have hq0 : 0 < q := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hdq; exact NeZero.ne n hdq.symm
    have hdvd : d ∣ y.down.val := (Nat.mul_dvd_mul_iff_left hq0).mp <| by
      rw [mul_comm q d, hdq]; exact (ZMod.natCast_eq_zero_iff _ n).mp
        (by simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using congrArg ULift.down hqy)
    refine ⟨((y.down.val / d : ℕ) : ZModULift.{u} n), ?_⟩
    rw [← zmodULift_nsmul n, smul_eq_mul]; apply ULift.ext
    change (d : ZMod n) * ((y.down.val / d : ℕ) : ZMod n) = y.down
    rw [← Nat.cast_mul, mul_comm, Nat.div_mul_cancel hdvd, ZMod.natCast_zmod_val]

private lemma injective_to_divZMod (n : ℕ) [NeZero n] (M : ModuleCat.{u} (ZModULift.{u} n))
    [Injective M] : DivZMod n M := fun d q hdq y hqy ↦ by
  let R := ZModULift.{u} n; let ψ : R →ₗ[R] R := LinearMap.mulLeft R (d : R)
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hdq; exact NeZero.ne n hdq.symm
  let g₀ : R ⧸ LinearMap.ker ψ →ₗ[R] M := (LinearMap.ker ψ).liftQ (LinearMap.toSpanSingleton R M y)
    fun x hx ↦ by
      have hqd : q ∣ x.down.val := (Nat.mul_dvd_mul_iff_left hd0).mp <| hdq.symm ▸
        (ZMod.natCast_eq_zero_iff _ n).mp (by simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using
          (congrArg ULift.down hx : (d : ZMod n) * x.down = 0))
      change x • y = 0; rw [show x = (x.down.val : R) from ULift.ext (ZMod.natCast_zmod_val _).symm,
        zmodULift_nsmul n, ← Nat.mul_div_cancel' hqd, mul_comm q, mul_nsmul', hqy, smul_zero]
  obtain ⟨G, hG⟩ := (Module.injective_module_of_injective_object (R := R) (M := M)).out
    (LinearMap.range ψ).subtype Subtype.val_injective (g₀.comp ψ.quotKerEquivRange.symm.toLinearMap)
  have hdR : (d : R) ∈ LinearMap.range ψ := ⟨1, mul_one (d : R)⟩
  have h1 : ψ.quotKerEquivRange.symm ⟨(d : R), hdR⟩ = Submodule.Quotient.mk (1 : R) :=
    ψ.quotKerEquivRange.injective <| (LinearEquiv.apply_symm_apply ..).trans <| Subtype.ext <|
      (mul_one (d : R)).symm.trans (LinearMap.quotKerEquivRange_apply_mk ψ (1 : R)).symm
  refine ⟨G 1, ?_⟩; rw [← zmodULift_nsmul n, ← map_smul, smul_eq_mul, mul_one]
  exact (hG ⟨(d : R), hdR⟩).trans <| (congrArg g₀ h1).trans <|
    (Submodule.liftQ_apply _ _ (1 : R)).trans (one_smul _ y)

private lemma divZMod_to_flat (n : ℕ) [NeZero n] {M : Type u} [AddCommGroup M]
    [Module (ZModULift.{u} n) M] (hM : DivZMod n M) : Module.Flat (ZModULift.{u} n) M := by
  let R := ZModULift.{u} n; rw [Module.Flat.iff_lift_lsmul_comp_subtype_injective]; intro I _
  let J : Ideal ℤ := I.comap (Int.castRingHom R); let g := Submodule.IsPrincipal.generator J
  let d : ℕ := g.natAbs; have hdJ : (d : ℤ) ∈ J :=
    (Int.natAbs_eq g).elim (· ▸ Submodule.IsPrincipal.generator_mem J)
      fun h ↦ (show (d : ℤ) = -g by omega) ▸ J.neg_mem (Submodule.IsPrincipal.generator_mem J)
  obtain ⟨q, hq⟩ : d ∣ n := by
    have h := Int.natAbs_dvd_natAbs.mpr ((Submodule.IsPrincipal.mem_iff_generator_dvd J).mp
      ((ULift.ext (by simp) : ((n : ℤ) : R) = 0) ▸ I.zero_mem)); rwa [Int.natAbs_natCast] at h
  let dI : I := ⟨(d : R), by simpa [J, Ideal.mem_comap] using hdJ⟩
  have hgen x (hx : x ∈ I) : ∃ r : R, x = r * (d : R) := by
    have hdx : d ∣ x.down.val := by
      have h := Int.natAbs_dvd_natAbs.mpr ((Submodule.IsPrincipal.mem_iff_generator_dvd J).mp
        ((ULift.ext (by change ((x.down.val : ℤ) : ZMod n) = x.down; simp) :
          ((x.down.val : ℤ) : R) = x).symm ▸ hx)); rwa [Int.natAbs_natCast] at h
    refine ⟨((x.down.val / d : ℕ) : R), ULift.ext ?_⟩
    change x.down = ((x.down.val / d : ℕ) : ZMod n) * (d : ZMod n)
    rw [← Nat.cast_mul, Nat.div_mul_cancel hdx, ZMod.natCast_zmod_val]
  have hpure (z : I ⊗[R] M) : ∃ m : M, z = dI ⊗ₜ[R] m := TensorProduct.inductionOn z
    (fun x m ↦ let ⟨r, hr⟩ := hgen x.1 x.2
      ⟨r • m, by rw [(Subtype.ext hr : x = r • dI), TensorProduct.smul_tmul]⟩)
    (fun _ _ ⟨m₁, h₁⟩ ⟨m₂, h₂⟩ ↦ ⟨m₁ + m₂, by rw [h₁, h₂, TensorProduct.tmul_add]⟩)
  rw [injective_iff_map_eq_zero]; intro z hz; obtain ⟨m, rfl⟩ := hpure z
  obtain ⟨c, hc⟩ := hM q d (mul_comm d q ▸ hq.symm) m <| (zmodULift_nsmul n d m).symm.trans <| by
    simpa [dI, R, TensorProduct.lift.tmul] using hz
  have hqdI : (q : R) • dI = 0 := Subtype.ext <| ULift.ext <| by
    change (q : ZMod n) * (d : ZMod n) = 0; rw [← Nat.cast_mul, mul_comm, ← hq, ZMod.natCast_self]
  rw [← hc, ← zmodULift_nsmul n, ← TensorProduct.smul_tmul, hqdI, TensorProduct.zero_tmul]

private lemma divZMod_of_addEquiv (n : ℕ) {M N : Type u} [AddCommGroup M] [AddCommGroup N] (e : M ≃+
    N) (hM : DivZMod n M) : DivZMod n N := fun d q hdq y hqy ↦
  let ⟨c, hc⟩ := hM d q hdq (e.symm y) (by rw [← map_nsmul, hqy, map_zero])
  ⟨e c, by rw [← map_nsmul, hc, e.apply_symm_apply]⟩

private lemma divZMod_colimit {J : Type u} [Category.{u} J] [IsFiltered J] (n : ℕ)
    (F : J ⥤ ModuleCat.{u} (ZModULift.{u} n)) (hF : ∀ j, DivZMod n (F.obj j)) :
    DivZMod n (colimit F : ModuleCat.{u} (ZModULift.{u} n)) := fun d q hdq y hqy ↦ by
  let U := CategoryTheory.forget (ModuleCat.{u} (ZModULift.{u} n))
  let e := (preservesColimitIso U F).toEquiv
  have heι j x : e (colimit.ι F j x) = colimit.ι (F ⋙ U) j x :=
    ConcreteCategory.congr_hom (ι_preservesColimitIso_hom U F j) x
  obtain ⟨j, yj, hyj⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit (F ⋙ U)) (e y)
  have hy : colimit.ι F j yj = y := e.injective ((heι j yj).trans hyj)
  obtain ⟨k, f, g, hf⟩ := (Types.FilteredColimit.colimit_eq_iff (F := F ⋙ U)).mp <|
    show colimit.ι (F ⋙ U) j (q • yj) = colimit.ι (F ⋙ U) j (0 : F.obj j) by
      rw [← heι j (q • yj), ← heι j 0, map_nsmul, hy, hqy, map_zero (colimit.ι F j).hom]
  obtain ⟨c, hc⟩ := hF k d q hdq (F.map f yj) (by
    have h1 : F.map f (q • yj) = F.map g (0 : F.obj j) := hf; rwa [map_nsmul, map_zero] at h1)
  exact ⟨colimit.ι F k c, by
    rw [← map_nsmul, hc, ← hy]; exact ConcreteCategory.congr_hom (colimit.w F f) yj⟩

private lemma injective_pi {C : Type*} [Category* C] {ι : Type u} (F : ι → C) [HasProduct F]
    [∀ i, Injective (F i)] : Injective (∏ᶜ F) := ⟨fun {_ _} f g _ ↦
  ⟨Pi.lift fun i ↦ Injective.factorThru (f ≫ Pi.π F i) g, Pi.hom_ext _ _ fun _ ↦ by simp⟩⟩

private def IsEquivDivZMod {H : Type u} [Group H] {X : Scheme.{u}} {ρ : H →* Aut X} (n : ℕ) (F :
    ModSh H X ρ (ZModULift.{u} n)) : Prop := ∀ x : X, DivZMod n ((equivStalk H X ρ _ x).obj F)

private theorem exists_divZMod_injective_hull {H : Type u} [Group H] {X : Scheme.{u}}
    {ρ : H →* Aut X} (n : ℕ) [NeZero n] (F : ModSh H X ρ (ZModULift.{u} n))
    (hF : IsEquivDivZMod n F) : ∃ (I Q : ModSh H X ρ (ZModULift.{u} n)) (_ : Injective I)
      (ι : F ⟶ I) (π : I ⟶ Q) (hιπ : ι ≫ π = 0), (ShortComplex.mk ι π hιπ).ShortExact ∧
        IsEquivDivZMod n I ∧ IsEquivDivZMod n Q := by
  let R := ZModULift.{u} n; let Φ x := equivGeomPoint H X ρ x; let Sx x := equivStalk H X ρ R x
  let M x := Injective.under ((Sx x).obj F); let j x := Injective.ι ((Sx x).obj F)
  let Sky : X → ModSh H X ρ R := fun x ↦ (Φ x).skyscraperSheaf (M x); let I := ∏ᶜ Sky
  have : ∀ x, Injective (Sky x) := fun x ↦ Injective.injective_of_adjoint
    (Φ x).skyscraperSheafAdjunction _; have hIi : Injective I := injective_pi Sky
  let ι : F ⟶ I := Pi.lift fun x ↦ ((Φ x).skyscraperSheafAdjunction.homEquiv F (M x)) (j x)
  have hmono : Mono ι := mono_godement_equivModSheaf H X ρ R M j
  have hId : IsEquivDivZMod n I := fun x₀ ↦ by
    have hpi {ι' : Type u} {G : ι' → Type u} [∀ i, AddCommGroup (G i)] (hG : ∀ i, DivZMod n (G i))
        : DivZMod n (∀ i, G i) := fun d q hdq y hqy ↦ ⟨fun i ↦ (hG i d q hdq (y i)
      (congrFun hqy i)).choose, funext fun i ↦ (hG i d q hdq (y i) (congrFun hqy i)).choose_spec⟩
    have hobj (U : (ESite H X ρ)ᵒᵖ) : DivZMod n (I.obj.obj U) := by
      let Ev := S2P (ETop H X ρ) (ModuleCat.{u} R) ⋙ (evaluation _ (ModuleCat.{u} R)).obj U
      exact divZMod_of_addEquiv n (PreservesProduct.iso Ev Sky ≪≫
          ModuleCat.piIsoPi.{u, u} (fun x : X ↦ Ev.obj (Sky x))).symm.toLinearEquiv.toAddEquiv <|
        hpi fun x ↦ divZMod_of_addEquiv n (ModuleCat.piIsoPi.{u, u} _).symm.toLinearEquiv.toAddEquiv
          (hpi fun _ ↦ injective_to_divZMod n (M x))
    exact divZMod_of_addEquiv n (Functor.Final.colimitIso (FinallySmall.fromFilteredFinalModel.{u}
      (Φ x₀).fiber.Elementsᵒᵖ) ((Functor.Elements.π _).op ⋙ I.obj)).toLinearEquiv.toAddEquiv
      (divZMod_colimit n _ fun _ ↦ hobj _)
  have hse : (ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)).ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact ι, mono_f := hmono }
  have hQd : IsEquivDivZMod n (cokernel ι) := fun x d q hdq y hqy ↦ by
    have hse_x := hse.map_of_exact (equivStalk H X ρ R x); have := hse_x.mono_f; have := hse_x.epi_g
    let ιx := (equivStalk H X ρ R x).map ι; let πx := (equivStalk H X ρ R x).map (cokernel.π ι)
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective πx).mp inferInstance y
    obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).mp hse_x.exact (q • z)
      (by change πx (q • z) = 0; rw [map_nsmul, hz, hqy])
    have hdw : d • w = 0 := (ModuleCat.mono_iff_injective ιx).mp inferInstance <| by
      rw [map_nsmul, map_zero, show ιx w = q • z from hw, ← mul_nsmul', hdq, ← zmodULift_nsmul n,
        show (n : R) = 0 from ULift.ext (ZMod.natCast_self n), zero_smul]
    obtain ⟨u, hu⟩ := hF x q d (mul_comm d q ▸ hdq) w hdw
    obtain ⟨c, hc⟩ := hId x d q hdq (z - ιx u)
      (by rw [smul_sub, ← map_nsmul, hu, show ιx w = q • z from hw, sub_self])
    have h0 : πx (ιx u) = 0 := by
      simpa using ConcreteCategory.congr_hom (show ιx ≫ πx = 0 by
        rw [← Functor.map_comp, cokernel.condition, Functor.map_zero]) u
    exact ⟨πx c, by rw [← map_nsmul, hc, map_sub, hz, h0, sub_zero]⟩
  exact ⟨I, cokernel ι, hIi, ι, cokernel.π ι, cokernel.condition ι, hse, hId, hQd⟩
section ExtGrid
variable {C : Type*} [Category* C] [Abelian C] [HasExt.{u} C]
private lemma ext_zsmul_comp {X Y Z : C} {a b c : ℕ} (k : ℤ) (α : Ext.{u} X Y a) (β : Ext.{u} Y Z b)
    (h : a + b = c) : (k • α).comp β h = k • (α.comp β h) := map_zsmul (β.postcomp X h) k α

private lemma ext_comp_zsmul {X Y Z : C} {a b c : ℕ} (k : ℤ) (α : Ext.{u} X Y a) (β : Ext.{u} Y Z b)
    (h : a + b = c) : α.comp (k • β) h = k • (α.comp β h) := map_zsmul (α.precomp Z h) k β

private lemma exists_coker_extClass {S : ShortComplex C} (hS : S.ShortExact) {A B : C} (α : A ⟶ B)
    [Mono α] (a : S.X₁ ⟶ A) (b : S.X₂ ⟶ B) (hsq : a ≫ α = S.f ≫ b) :
    ∃ c : S.X₃ ⟶ cokernel α, S.g ≫ c = b ≫ cokernel.π α ∧ hS.extClass.comp (Ext.mk₀ a) (add_zero 1)
      = (Ext.mk₀ c).comp (ShortComplex.ShortExact.mk (S := ShortComplex.mk α (cokernel.π α)
        (cokernel.condition α)) (ShortComplex.cokernelSequence_exact α)).extClass (zero_add 1) :=
  have := hS.epi_g
  let ⟨c, hc⟩ := hS.exact.desc' (b ≫ cokernel.π α) (by rw [← assoc, ← hsq, assoc]; simp)
  ⟨c, hc, hS.extClass_naturality ⟨ShortComplex.cokernelSequence_exact α⟩ ⟨a, b, c, hsq, hc.symm⟩⟩

private lemma extClass_grid_add_eq_zero {A₁ B₁ C₁ A₂ B₂ C₂ A₃ B₃ C₃ : C} {f₁ : A₁ ⟶ B₁}
    {g₁ : B₁ ⟶ C₁} {zR₁ : f₁ ≫ g₁ = 0} {f₂ : A₂ ⟶ B₂} {g₂ : B₂ ⟶ C₂} {zR₂ : f₂ ≫ g₂ = 0}
    {f₃ : A₃ ⟶ B₃} {g₃ : B₃ ⟶ C₃} {zR₃ : f₃ ≫ g₃ = 0} {uA : A₁ ⟶ A₂} {vA : A₂ ⟶ A₃}
    {zCA : uA ≫ vA = 0} {uB : B₁ ⟶ B₂} {vB : B₂ ⟶ B₃} {zCB : uB ≫ vB = 0} {uC : C₁ ⟶ C₂}
    {vC : C₂ ⟶ C₃} {zCC : uC ≫ vC = 0} (hR₁ : (ShortComplex.mk f₁ g₁ zR₁).ShortExact)
    (hR₂ : (ShortComplex.mk f₂ g₂ zR₂).ShortExact) (hR₃ : (ShortComplex.mk f₃ g₃ zR₃).ShortExact)
    (hCA : (ShortComplex.mk uA vA zCA).ShortExact) (hCB : (ShortComplex.mk uB vB zCB).ShortExact)
    (hCC : (ShortComplex.mk uC vC zCC).ShortExact) (c₁ : f₁ ≫ uB = uA ≫ f₂) (c₂ : g₁ ≫ uC = uB ≫ g₂)
    (c₃ : f₂ ≫ vB = vA ≫ f₃) (c₄ : g₂ ≫ vC = vB ≫ g₃) : hCC.extClass.comp hR₁.extClass (rfl : 1 + 1
    = 2) + hR₃.extClass.comp hCA.extClass (rfl : 1 + 1 = 2) = 0 := by
  have := hR₁.mono_f; have := hR₁.epi_g; have := hR₂.epi_g; have := hR₃.mono_f; have := hCB.mono_f
  let α : A₁ ⟶ B₂ := f₁ ≫ uB
  obtain ⟨u, hu, huC⟩ := exists_coker_extClass hR₁ α (𝟙 A₁) uB (id_comp α)
  obtain ⟨v, hv, hvC⟩ := exists_coker_extClass hCA α (𝟙 A₁) f₂ ((id_comp α).trans c₁)
  obtain ⟨c, hc, hcC⟩ := exists_coker_extClass hR₃ (pushout.inl v f₃) v (pushout.inr v f₃)
    pushout.condition
  obtain ⟨b, hb⟩ := hR₂.exact.desc' (cokernel.π α ≫ pushout.inl v f₃ - vB ≫ pushout.inr v f₃) <| by
    rw [Preadditive.comp_sub, ← assoc, ← hv, assoc, pushout.condition, ← assoc, ← c₃, assoc,
      sub_self]
  have hL : u ≫ pushout.inl v f₃ = uC ≫ b := (cancel_epi g₁).mp <| by
    rw [← assoc, hu, assoc, ← assoc g₁, c₂, assoc, hb, Preadditive.comp_sub, ← assoc uB vB, zCB,
      zero_comp, sub_zero]
  have hR : b ≫ cokernel.π (pushout.inl v f₃) = vC ≫ (-c) := (cancel_epi g₂).mp <| by
    rw [← assoc, hb, Preadditive.sub_comp, assoc, cokernel.condition, comp_zero, zero_sub,
      Preadditive.comp_neg, Preadditive.comp_neg, ← assoc g₂, c₄, assoc, ← hc,
      ← Preadditive.neg_comp, assoc, Preadditive.neg_comp]
  have hcol : hCC.extClass.comp (Ext.mk₀ u) (add_zero 1) = (Ext.mk₀ (-c)).comp
      (ShortComplex.ShortExact.mk (S := ShortComplex.mk (pushout.inl v f₃) (cokernel.π _)
        (cokernel.condition _)) (ShortComplex.cokernelSequence_exact _)).extClass (zero_add 1) :=
    hCC.extClass_naturality ⟨ShortComplex.cokernelSequence_exact _⟩ ⟨u, b, -c, hL, hR⟩
  rw [Ext.comp_mk₀_id] at huC hvC; rw [huC, hvC,
    ← Ext.comp_assoc hCC.extClass (Ext.mk₀ u) _ (add_zero 1) (zero_add 1) rfl, hcol,
    ← Ext.comp_assoc hR₃.extClass (Ext.mk₀ v) _ (add_zero 1) (zero_add 1) rfl, hcC,
    Ext.mk₀_neg, Ext.neg_comp, Ext.neg_comp, neg_add_cancel]

private lemma yonedaExtCup_equiv_comm_succ_alg [MonoidalCategory C] [SymmetricCategory C]
    [MonoidalPreadditive C] (Λ : Type*) [CommRing Λ] [CategoryTheory.Linear Λ C] [MonoidalLinear Λ
    C] {F I Q G : C} {ι : F ⟶ I} {π : I ⟶ Q} {hιπ : ι ≫ π = 0} (hS : (ShortComplex.mk ι π
    hιπ).ShortExact) {p q : ℕ} [PreservesFiniteLimits (tensorLeft F)] [PreservesFiniteColimits
    (tensorLeft F)] [PreservesFiniteLimits (tensorLeft Q)] [PreservesFiniteColimits (tensorLeft Q)]
    [PreservesFiniteLimits (tensorLeft G)] [PreservesFiniteColimits (tensorLeft G)]
    [PreservesFiniteLimits (tensorRight (𝟙_ C))] [PreservesFiniteColimits (tensorRight (𝟙_ C))]
    [PreservesFiniteLimits (tensorRight G)] [PreservesFiniteColimits (tensorRight G)] (α' : Ext.{u}
    (𝟙_ C) Q p) (β : Ext.{u} (𝟙_ C) G q) (hStep : (hS.map_of_exact (tensorRight (𝟙_
    C))).extClass.comp (β.mapExactFunctor (tensorLeft F)) (Nat.add_comm 1 q) = (-1 : ℤ) ^ q •
    ((β.mapExactFunctor (tensorLeft Q)).comp (hS.map_of_exact (tensorRight G)).extClass rfl)) (hIH :
    (yonedaExtCup Λ Q G rfl α' β).comp (Ext.mk₀ (β_ Q G).hom) (add_zero (p + q)) = (-1 : ℤ) ^ (p *
    q) • yonedaExtCup Λ G Q (by omega : q + p = p + q) β α') (hqp : q + (p + 1) = p + 1 + q) :
    (yonedaExtCup Λ F G rfl (α'.comp hS.extClass rfl) β).comp (Ext.mk₀ (β_ F G).hom) (add_zero (p +
    1 + q)) = (-1 : ℤ) ^ ((p + 1) * q) • yonedaExtCup Λ G F hqp β (α'.comp hS.extClass rfl) := by
  let zq := zero_add q; let aq := add_zero q
  have hρS := hS.extClass_naturality (hS.map_of_exact (tensorRight (𝟙_ C))) ⟨(ρ_ F).inv, (ρ_ I).inv,
    (ρ_ Q).inv, (rightUnitor_inv_naturality ι).symm, (rightUnitor_inv_naturality π).symm⟩
  have hβS := (hS.map_of_exact (tensorRight G)).extClass_naturality (hS.map_of_exact (tensorLeft G))
    ⟨(β_ F G).hom, (β_ I G).hom, (β_ Q G).hom, (braiding_naturality_left ι G).symm,
      (braiding_naturality_left π G).symm⟩
  have h1 : (hS.extClass.comp (Ext.mk₀ (ρ_ F).inv) (add_zero 1)).comp ((β.mapExactFunctor
      (tensorLeft F)).comp (Ext.mk₀ (β_ F G).hom) aq) (by omega : 1 + q = q + 1) = (-1 : ℤ) ^ q •
      (((Ext.mk₀ (ρ_ Q).inv).comp ((β.mapExactFunctor (tensorLeft Q)).comp (Ext.mk₀ (β_ Q G).hom)
        aq) zq).comp (hS.map_of_exact (tensorLeft G)).extClass rfl) := by
    rw [hρS, Ext.comp_assoc (Ext.mk₀ (ρ_ Q).inv) (hS.map_of_exact (tensorRight (𝟙_ C))).extClass
        ((β.mapExactFunctor (tensorLeft F)).comp (Ext.mk₀ (β_ F G).hom) aq) (zero_add 1)
        (Nat.add_comm 1 q) (by omega), ← Ext.comp_assoc (hS.map_of_exact (tensorRight (𝟙_
        C))).extClass (β.mapExactFunctor (tensorLeft F)) (Ext.mk₀ (β_ F G).hom) (Nat.add_comm 1 q)
        aq (by omega : 1 + q + 0 = q + 1), hStep, ext_zsmul_comp, ext_comp_zsmul, Ext.comp_assoc
        (β.mapExactFunctor (tensorLeft Q)) (hS.map_of_exact (tensorRight G)).extClass (Ext.mk₀
        (β_ F G).hom) rfl (add_zero 1) rfl, hβS, ← Ext.comp_assoc (β.mapExactFunctor (tensorLeft Q))
        (Ext.mk₀ (β_ Q G).hom) (hS.map_of_exact (tensorLeft G)).extClass aq (zero_add 1) rfl,
      ← Ext.comp_assoc (Ext.mk₀ (ρ_ Q).inv) ((β.mapExactFunctor (tensorLeft Q)).comp (Ext.mk₀
        (β_ Q G).hom) aq) (hS.map_of_exact (tensorLeft G)).extClass zq rfl (zero_add (q + 1))]
  have h2 : (yonedaExtCup Λ F G rfl (α'.comp hS.extClass rfl) β).comp (Ext.mk₀ (β_ F G).hom)
      (add_zero (p + 1 + q)) = α'.comp ((hS.extClass.comp (Ext.mk₀ (ρ_ F).inv) (add_zero 1)).comp
        ((β.mapExactFunctor (tensorLeft F)).comp (Ext.mk₀ (β_ F G).hom) aq) (by omega : 1 + q =
          q + 1)) (by omega) := by
    rw [yonedaExtCup_apply, Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc α' hS.extClass _ (rfl :
        p + 1 = p + 1) (by omega : 1 + q = q + 1) (by omega), Ext.comp_assoc (Ext.mk₀ (ρ_ F).inv)
        (β.mapExactFunctor (tensorLeft F)) (Ext.mk₀ (β_ F G).hom) zq aq zq,
      ← Ext.comp_assoc hS.extClass (Ext.mk₀ (ρ_ F).inv) _ (add_zero 1) zq (by omega)]
  have hL : α'.comp ((Ext.mk₀ (ρ_ Q).inv).comp ((β.mapExactFunctor (tensorLeft Q)).comp (Ext.mk₀
      (β_ Q G).hom) aq) zq) rfl = (yonedaExtCup Λ Q G rfl α' β).comp (Ext.mk₀ (β_ Q G).hom)
        (add_zero (p + q)) := by
    rw [yonedaExtCup_apply, Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero]
  rw [h2, h1, ext_comp_zsmul, ← Ext.comp_assoc α' _ (hS.map_of_exact (tensorLeft G)).extClass (rfl :
      p + q = p + q) rfl (by omega), hL, hIH, ext_zsmul_comp, ← mul_zsmul, show (-1 : ℤ) ^ q *
      (-1 : ℤ) ^ (p * q) = (-1 : ℤ) ^ ((p + 1) * q) by rw [← pow_add]; congr 1; ring]
  congr 1; rw [yonedaExtCup_apply, yonedaExtCup_apply, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_extClass (tensorLeft G) hS, ← Ext.comp_assoc β (Ext.mk₀ (ρ_ G).inv) _ aq
      (zero_add (p + 1)) (by omega), ← Ext.comp_assoc (β.comp (Ext.mk₀ (ρ_ G).inv) aq) _ _ (by
      omega : q + p = p + q) (rfl : p + 1 = p + 1) (by omega), Ext.comp_assoc β (Ext.mk₀ (ρ_ G).inv)
      _ aq (zero_add p) (by omega)]
end ExtGrid
section SheafComm
variable {H : Type u} [Group H] {X : Scheme.{u}} {ρ : H →* Aut X}
private lemma extClass_wR_comp_wL (n : ℕ) [NeZero n] {F I Q : ModSh H X ρ (ZModULift.{u} n)} (hI :
    IsEquivDivZMod n I) {ι : F ⟶ I} {π : I ⟶ Q} {hιπ : ι ≫ π = 0} (hS : (ShortComplex.mk ι π
    hιπ).ShortExact) (q : ℕ) {G : ModSh H X ρ (ZModULift.{u} n)} (hG : IsEquivDivZMod n G)
    [PreservesFiniteLimits (tensorLeft F)] [PreservesFiniteColimits (tensorLeft F)]
    [PreservesFiniteLimits (tensorLeft Q)] [PreservesFiniteColimits (tensorLeft Q)]
    [PreservesFiniteLimits (tensorRight (𝟙_ (ModSh H X ρ (ZModULift.{u} n))))]
    [PreservesFiniteColimits (tensorRight (𝟙_ (ModSh H X ρ (ZModULift.{u} n))))]
    [PreservesFiniteLimits (tensorRight G)] [PreservesFiniteColimits (tensorRight G)] (β : Ext.{u}
    (𝟙_ (ModSh H X ρ (ZModULift.{u} n))) G q) : (hS.map_of_exact (tensorRight (𝟙_ _))).extClass.comp
    (β.mapExactFunctor (tensorLeft F)) (Nat.add_comm 1 q) = (-1 : ℤ) ^ q • ((β.mapExactFunctor
    (tensorLeft Q)).comp (hS.map_of_exact (tensorRight G)).extClass rfl) := by
  have hIe := exact_tensorLeft_of_isEquivStalkwiseFlat _ fun x ↦ divZMod_to_flat n (hI x)
  have := hIe.1; have := hIe.2; induction q generalizing G with
  | zero =>
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 β
    rw [pow_zero, one_zsmul, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀]
    exact (hS.map_of_exact (tensorRight (𝟙_ _))).extClass_naturality (hS.map_of_exact
      (tensorRight G)) ⟨F ◁ g, I ◁ g, Q ◁ g, whisker_exchange ι g, whisker_exchange π g⟩
  | succ q ih =>
    obtain ⟨J, R, _, j, p, _, hT, hJd, hRd⟩ := exists_divZMod_injective_hull n G hG
    have hJe := exact_tensorRight_of_isEquivStalkwiseFlat _ fun x ↦ divZMod_to_flat n (hJd x)
    have hRe := exact_tensorRight_of_isEquivStalkwiseFlat _ fun x ↦ divZMod_to_flat n (hRd x)
    have := hJe.1; have := hJe.2; have := hRe.1; have := hRe.2
    obtain ⟨γ, rfl⟩ := Ext.covariant_sequence_exact₁ _ hT β (Ext.eq_zero_of_injective _) rfl
    have hanti := eq_neg_of_add_eq_zero_left <| extClass_grid_add_eq_zero (hS.map_of_exact
      (tensorRight G)) (hS.map_of_exact (tensorRight J)) (hS.map_of_exact (tensorRight R))
      (hT.map_of_exact (tensorLeft F)) (hT.map_of_exact (tensorLeft I)) (hT.map_of_exact
      (tensorLeft Q)) (whisker_exchange ι j).symm (whisker_exchange π j).symm
      (whisker_exchange ι p).symm (whisker_exchange π p).symm
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass
        (tensorLeft F) hT, Ext.mapExactFunctor_extClass (tensorLeft Q) hT, ← Ext.comp_assoc
        (hS.map_of_exact (tensorRight (𝟙_ _))).extClass (γ.mapExactFunctor (tensorLeft F)) _
        (Nat.add_comm 1 q) rfl (by omega), ih hRd γ, ext_zsmul_comp, Ext.comp_assoc
        (γ.mapExactFunctor (tensorLeft Q)) (hS.map_of_exact (tensorRight R)).extClass _ rfl (rfl :
        1 + 1 = 2) (by omega), Ext.comp_assoc (γ.mapExactFunctor (tensorLeft Q)) (hT.map_of_exact
        (tensorLeft Q)).extClass _ rfl (rfl : 1 + 1 = 2) (by omega), hanti, Ext.comp_neg, pow_succ,
      mul_comm ((-1 : ℤ) ^ q) (-1), mul_zsmul, neg_one_zsmul, smul_neg, neg_neg]

private lemma yonedaExtCup_equiv_comm (n : ℕ) [NeZero n] {F G : ModSh H X ρ (ZModULift.{u} n)}
    (hF : IsEquivDivZMod n F) (hG : IsEquivDivZMod n G) [PreservesFiniteLimits (tensorLeft F)]
    [PreservesFiniteColimits (tensorLeft F)] [PreservesFiniteLimits (tensorLeft G)]
    [PreservesFiniteColimits (tensorLeft G)] {p q r : ℕ} (hpq : p + q = r) (hqp : q + p = r)
    (α : Ext.{u} (𝟙_ (ModSh H X ρ (ZModULift.{u} n))) F p)
    (β : Ext.{u} (𝟙_ (ModSh H X ρ (ZModULift.{u} n))) G q) :
    (yonedaExtCup (ZModULift.{u} n) F G hpq α β).comp (Ext.mk₀ (β_ F G).hom) (add_zero r) =
      (-1 : ℤ) ^ (p * q) • yonedaExtCup (ZModULift.{u} n) G F hqp β α := by
  let Λ := ZModULift.{u} n; have hUe := exact_tensorRight_of_isEquivStalkwiseFlat (H := H)
    (X := X) (ρ := ρ) _ (isEquivStalkwiseFlat_unit Λ); have := hUe.1; have := hUe.2
  induction p generalizing F r with
  | zero =>
    have hFe := exact_tensorRight_of_isEquivStalkwiseFlat _ fun x ↦ divZMod_to_flat n (hF x)
    have := hFe.1; have := hFe.2; obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 α
    obtain rfl : r = q := by omega
    rw [zero_mul, pow_zero, one_zsmul, yonedaExtCup_apply, yonedaExtCup_apply,
      Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero]
    let τ : tensorLeft F ⟶ tensorRight F := ⟨fun Y ↦ (β_ F Y).hom, fun _ _ _ ↦ by simp⟩
    have htr : ((Ext.mk₀ f).comp (Ext.mk₀ (ρ_ F).inv) (add_zero 0)).comp
        (Ext.mk₀ (β_ F (𝟙_ _)).hom) (add_zero 0) = Ext.mk₀ ((λ_ (𝟙_ _)).inv ≫ (𝟙_ _ ◁ f)) := by
      rw [Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, assoc, show (ρ_ F).inv ≫ (β_ F (𝟙_ _)).hom =
        (λ_ F).inv from (cancel_mono (λ_ F).hom).mp (by simp), leftUnitor_inv_naturality]
    have hσ : (β.mapExactFunctor (tensorRight (𝟙_ _))).comp (Ext.mk₀ (G ◁ f)) (add_zero r) =
        (Ext.mk₀ (𝟙_ _ ◁ f)).comp (β.mapExactFunctor (tensorRight F)) (zero_add r) :=
      Ext.mapExactFunctor_comp_mk₀_natTransApp β ((tensoringRight _).map f)
    have hid : β.mapExactFunctor (tensorRight (𝟙_ _)) = (Ext.mk₀ (ρ_ (𝟙_ _)).hom).comp
        (β.comp (Ext.mk₀ (ρ_ G).inv) (add_zero r)) (zero_add r) := by
      let ρN : tensorRight (𝟙_ (ModSh H X ρ Λ)) ⟶ 𝟭 _ :=
        ⟨fun Y ↦ (ρ_ Y).hom, fun _ _ _ ↦ rightUnitor_naturality _⟩
      have he : (β.mapExactFunctor (tensorRight (𝟙_ _))).comp (Ext.mk₀ (ρ_ G).hom) (add_zero r) =
          (Ext.mk₀ (ρ_ (𝟙_ _)).hom).comp β (zero_add r) := by
        simpa only [Ext.id_mapExactFunctor] using Ext.mapExactFunctor_comp_mk₀_natTransApp β ρN
      rw [← Ext.comp_mk₀_id (β.mapExactFunctor (tensorRight (𝟙_ _)))]
      change (β.mapExactFunctor (tensorRight (𝟙_ _))).comp (Ext.mk₀ (𝟙 (G ⊗ 𝟙_ _))) (add_zero r) = _
      rw [← Iso.hom_inv_id (ρ_ G), ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero _
        (Ext.mk₀ (ρ_ G).hom), he, Ext.comp_assoc_of_third_deg_zero]
    rw [Ext.mapExactFunctor_comp_mk₀_natTransApp β τ, ← Ext.comp_assoc (Ext.mk₀ f) (Ext.mk₀
        (ρ_ F).inv) _ (add_zero 0) (zero_add r) (zero_add r), ← Ext.comp_assoc _ (Ext.mk₀ (β_ F
        (𝟙_ _)).hom) _ (add_zero 0) (zero_add r) (zero_add r), htr, ← Ext.mk₀_comp_mk₀,
      Ext.comp_assoc (Ext.mk₀ (λ_ (𝟙_ _)).inv) (Ext.mk₀ (𝟙_ _ ◁ f)) _ (zero_add 0) (zero_add r)
        (zero_add r), ← hσ, hid, Ext.comp_assoc_of_third_deg_zero, ← Ext.comp_assoc (Ext.mk₀ (λ_
        (𝟙_ _)).inv) (Ext.mk₀ (ρ_ (𝟙_ _)).hom) _ (zero_add 0) (zero_add r) (zero_add r),
      Ext.mk₀_comp_mk₀, show (λ_ (𝟙_ (ModSh H X ρ Λ))).inv ≫ (ρ_ (𝟙_ _)).hom = 𝟙 _ by
        rw [unitors_inv_equal, Iso.inv_hom_id], Ext.mk₀_id_comp, Ext.comp_assoc_of_third_deg_zero]
    rfl
  | succ p ih =>
    obtain rfl : r = p + 1 + q := hpq.symm
    obtain ⟨I, Q, _, ι, π, _, hS, hId, hQd⟩ := exists_divZMod_injective_hull n F hF
    have hQe := exact_tensorLeft_of_isEquivStalkwiseFlat _ fun x ↦ divZMod_to_flat n (hQd x)
    have hGe := exact_tensorRight_of_isEquivStalkwiseFlat _ fun x ↦ divZMod_to_flat n (hG x)
    have := hQe.1; have := hQe.2; have := hGe.1; have := hGe.2
    obtain ⟨α', rfl⟩ := Ext.covariant_sequence_exact₁ _ hS α (Ext.eq_zero_of_injective _) rfl
    exact yonedaExtCup_equiv_comm_succ_alg Λ hS α' β (extClass_wR_comp_wL n hId hS q hG β)
      (ih hQd rfl (by omega : q + p = p + q) α') hqp
end SheafComm
end ZModGradedComm
private lemma gCommRing_laws_of_bigraded {R : Type u} [CommRing R] (G : ℕ → ℕ → Type u)
    [∀ p k, AddCommGroup (G p k)] [∀ p k, Module R (G p k)] (A : ℕ → Type u) (hA : ∀ k, A k = G
    (2 * k) k) [GradedMonoid.GOne A] [GradedMonoid.GMul A] (one : G 0 0) (cup : ∀ {p q r a b c},
    p + q = r → a + b = c → G p a →ₗ[R] G q b →ₗ[R] G r c) (hone : cast (hA 0)
    (GradedMonoid.GOne.one (A := A)) = one) (hmul : ∀ {i j} (a : A i) (b : A j), cast (hA (i + j))
    (GradedMonoid.GMul.mul a b) = cup (Nat.mul_add 2 i j).symm rfl (cast (hA i) a) (cast (hA j) b))
    (h1L : ∀ {q b} (β : G q b), cup (zero_add q) (zero_add b) one β = β) (h1R : ∀ {p a} (α : G p a),
    cup (add_zero p) (add_zero a) α one = α) (hassoc : ∀ {p q r pq qr s a b c ab bc d} (hpq : p + q
    = pq) (hqr : q + r = qr) (hpqr : pq + r = s) (hpqr' : p + qr = s) (hab : a + b = ab) (hbc : b +
    c = bc) (habc : ab + c = d) (habc' : a + bc = d) (α : G p a) (β : G q b) (γ : G r c), cup hpqr
    habc (cup hpq hab α β) γ = cup hpqr' habc' α (cup hqr hbc β γ)) (hcomm : ∀ {p q r a b c} (hpq :
    p + q = r) (hqp : q + p = r) (hab : a + b = c) (hba : b + a = c) (α : G p a) (β : G q b), cup
    hpq hab α β = (-1 : ℤ) ^ (p * q) • cup hqp hba β α) : (∀ a : GradedMonoid A, 1 * a = a) ∧ (∀ a
    : GradedMonoid A, a * 1 = a) ∧ (∀ a b c : GradedMonoid A, a * b * c = a * (b * c)) ∧ (∀ a b :
    GradedMonoid A, a * b = b * a) := by
  let e i j := (Nat.mul_add 2 i j).symm; let o : A 0 := GradedMonoid.GOne.one
  let m {i j} := GradedMonoid.GMul.mul (A := A) (i := i) (j := j)
  have mk (i j : ℕ) (h : i = j) (x : A i) (y : A j) (f : ∀ s, i = s → G (2 * s) s) (hx : cast (hA
      i) x = f i rfl) (hy : f j h = cast (hA j) y) : (⟨i, x⟩ : GradedMonoid A) = ⟨j, y⟩ := by
    cases h; exact congrArg (Sigma.mk i) (eq_of_heq <| (cast_heq (hA i) x).symm.trans <|
      (heq_of_eq (hx.trans hy)).trans (cast_heq (hA i) y))
  refine ⟨fun ⟨i, x⟩ ↦ mk _ _ (zero_add i) (m o x) x (fun _ h ↦ cup (h ▸ e 0 i) h one (cast (hA i)
    x)) (by rw [hmul, hone]) (h1L _), fun ⟨i, x⟩ ↦ mk _ _ (add_zero i) (m x o) x (fun _ h ↦ cup
    (h ▸ e i 0) h (cast (hA i) x) one) (by rw [hmul, hone]) (h1R _), fun ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ ↦
    mk _ _ (add_assoc i j k) (m (m x y) z) (m x (m y z)) (fun _ h ↦ cup (h ▸ e (i + j) k) h (cup
    (e i j) rfl (cast (hA i) x) (cast (hA j) y)) (cast (hA k) z)) (by rw [hmul, hmul]) ?_,
    fun ⟨i, x⟩ ⟨j, y⟩ ↦ mk _ _ (add_comm i j) (m x y) (m y x) (fun _ h ↦ cup (h ▸ e i j) h
    (cast (hA i) x) (cast (hA j) y)) (hmul x y) ?_⟩
  · rw [hmul, hmul]; exact hassoc _ _ _ _ rfl rfl (add_assoc ..) rfl _ _ _
  · rw [hmul]; have hc := hcomm ((add_comm i j) ▸ e i j) (e j i) (add_comm i j) rfl (cast (hA i) x)
      (cast (hA j) y)
    rwa [show (-1 : ℤ) ^ ((2 * i) * (2 * j)) = 1 by rw [mul_assoc 2, pow_mul, neg_one_sq, one_pow],
      one_zsmul] at hc
section EquivTateRing
variable (H : Type u) [Group H] (X : Scheme.{u}) (ρ : H →* Aut X)
private lemma equivStalk_braided (n : ℕ) (x : X) (F G : ModSh H X ρ (ZModULift.{u} n)) :
    μ (equivStalk H X ρ (ZModULift.{u} n) x) F G ≫ (equivStalk H X ρ (ZModULift.{u} n) x).map
      (β_ F G).hom = (β_ ((equivStalk H X ρ (ZModULift.{u} n) x).obj F)
        ((equivStalk H X ρ (ZModULift.{u} n) x).obj G)).hom ≫ μ (equivStalk H X ρ _ x) G F := by
  let R := ZModULift.{u} n; let Φ := equivGeomPoint H X ρ x
  let L := presheafToSheaf (ETop H X ρ) (ModuleCat.{u} R); let Sx := equivStalk H X ρ R x
  have hpre (P₁ P₂ : (ESite H X ρ)ᵒᵖ ⥤ ModuleCat.{u} R) : μ Φ.presheafFiber P₁ P₂ ≫
      Φ.presheafFiber.map (β_ P₁ P₂).hom = (β_ (Φ.presheafFiber.obj P₁)
        (Φ.presheafFiber.obj P₂)).hom ≫ μ Φ.presheafFiber P₂ P₁ := by
    rw [← cancel_mono (δ Φ.presheafFiber P₂ P₁), assoc, assoc, μ_δ, comp_id,
      ← cancel_epi (δ Φ.presheafFiber P₁ P₂), δ_μ_assoc]
    exact Φ.presheafFiber_hom_ext fun U u ↦ by
      rw [GrothendieckTopology.Point.toPresheafFiber_naturality_assoc,
        GrothendieckTopology.Point.toPresheafFiber_δ,
        GrothendieckTopology.Point.toPresheafFiber_δ_assoc]; exact (braiding_naturality _ _).symm
  have hL (P₁ P₂ : (ESite H X ρ)ᵒᵖ ⥤ ModuleCat.{u} R) : μ Sx (L.obj P₁) (L.obj P₂) ≫
      Sx.map (β_ (L.obj P₁) (L.obj P₂)).hom =
        (β_ (Sx.obj (L.obj P₁)) (Sx.obj (L.obj P₂))).hom ≫ μ Sx (L.obj P₂) (L.obj P₁) := by
    let e := Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} R)
    rw [← cancel_mono (Sx.map (μ L P₂ P₁)), ← cancel_mono (e.hom.app (P₂ ⊗ P₁))]
    have hbrL : (β_ (L.obj P₁) (L.obj P₂)).hom ≫ μ L P₂ P₁ = μ L P₁ P₂ ≫ L.map (β_ P₁ P₂).hom :=
      (Functor.Braided.braided (F := Localization.Monoidal.toMonoidalCategory
        (L := L) (W := (ETop H X ρ).W) (Iso.refl _)) P₁ P₂).symm
    have hμc (A B) : μ (L ⋙ Sx) A B = μ Sx (L.obj A) (L.obj B) ≫ Sx.map (μ L A B) := rfl
    rw [assoc, assoc, ← Functor.map_comp_assoc, hbrL, Functor.map_comp_assoc, ← assoc (μ Sx _ _),
      ← hμc, assoc, show Sx.map (L.map (β_ P₁ P₂).hom) = (L ⋙ Sx).map (β_ P₁ P₂).hom from rfl,
      e.hom.naturality, ← assoc, NatTrans.IsMonoidal.tensor (τ := e.hom) P₁ P₂, assoc, hpre P₁ P₂,
      braiding_naturality_assoc, ← NatTrans.IsMonoidal.tensor (τ := e.hom) P₂ P₁, hμc, assoc,
      assoc]; rfl
  let adj := sheafificationAdjunction (ETop H X ρ) (ModuleCat.{u} R)
  let mk (A : ModSh H X ρ R) : L.obj A.obj ≅ A :=
    @asIso _ _ _ _ (adj.counit.app A) (isIso_sheafificationAdjunction_counit _)
  let eF := mk F; let eG := mk G; have : IsIso (Sx.map eF.hom ⊗ₘ Sx.map eG.hom) := inferInstance
  change μ Sx F G ≫ Sx.map (β_ F G).hom = (β_ (Sx.obj F) (Sx.obj G)).hom ≫ μ Sx G F
  rw [← cancel_epi (Sx.map eF.hom ⊗ₘ Sx.map eG.hom), μ_natural_assoc Sx, ← Functor.map_comp,
    braiding_naturality, Functor.map_comp, ← assoc (μ Sx _ _), hL F.obj G.obj, assoc,
    ← μ_natural Sx eG.hom eF.hom, ← braiding_naturality_assoc]

private lemma tensor_leftUnitor_assoc {C : Type*} [Category* C] [MonoidalCategory C] {A B D : C}
    (f : A ⟶ 𝟙_ C) (g : B ⟶ 𝟙_ C) (h : D ⟶ 𝟙_ C) : (((f ⊗ₘ g) ≫ (λ_ (𝟙_ C)).hom) ⊗ₘ h) ≫
    (λ_ (𝟙_ C)).hom = (α_ A B D).hom ≫ (f ⊗ₘ ((g ⊗ₘ h) ≫ (λ_ (𝟙_ C)).hom)) ≫ (λ_ (𝟙_ C)).hom := by
  have hL : (((f ⊗ₘ g) ≫ (λ_ (𝟙_ C)).hom) ⊗ₘ h) = ((f ⊗ₘ g) ⊗ₘ h) ≫ ((λ_ (𝟙_ C)).hom ▷ 𝟙_ C) :=
    by rw [← tensorHom_id, tensorHom_comp_tensorHom, comp_id]
  have hR : (f ⊗ₘ ((g ⊗ₘ h) ≫ (λ_ (𝟙_ C)).hom)) = (f ⊗ₘ (g ⊗ₘ h)) ≫ (𝟙_ C ◁ (λ_ (𝟙_ C)).hom) :=
    by rw [← id_tensorHom, tensorHom_comp_tensorHom, comp_id]
  rw [hL, hR, assoc, assoc, ← associator_naturality_assoc, triangle_assoc, unitors_equal]
section TateMulAux
variable (n : ℕ) (hn : IsUnit (n : Γ(X, ⊤)))
include hn
private lemma stalk_tateTwistMulIso (x : X) (a : ℕ) : ∀ b : ℕ, μ (equivStalk H X ρ (ZModULift.{u}
    n) x) (TT H X ρ n a) (TT H X ρ n b) ≫ (equivStalk H X ρ (ZModULift.{u} n) x).map
    (tateTwistEquivMulIso H X ρ n a b).hom ≫ (equivStalkTateTwistIso H X ρ n hn x (a + b)).hom =
    ((equivStalkTateTwistIso H X ρ n hn x a).hom ⊗ₘ (equivStalkTateTwistIso H X ρ n hn x b).hom) ≫
      (λ_ (ModuleCat.of (ZModULift.{u} n) (ZModULift.{u} n))).hom
  | 0 => by
    let Sx := equivStalk H X ρ (ZModULift.{u} n) x; let Ta := TT H X ρ n a
    let ea := equivStalkTateTwistIso H X ρ n hn x a
    change μ Sx Ta (𝟙_ _) ≫ Sx.map (ρ_ Ta).hom ≫ ea.hom =
      (ea.hom ⊗ₘ (εIso Sx).inv) ≫ (λ_ (𝟙_ _)).hom
    rw [← cancel_epi (Sx.obj Ta ◁ ε Sx), ← assoc _ (Sx.map _), ← assoc (Sx.obj Ta ◁ _),
      ← Functor.LaxMonoidal.right_unitality Sx Ta, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      id_comp, show ε Sx ≫ (εIso Sx).inv = 𝟙 _ from (εIso Sx).hom_inv_id, tensorHom_id,
      unitors_equal (C := ModuleCat.{u} (ZModULift.{u} n)), ← rightUnitor_naturality]; rfl
  | b + 1 => by
    let Sx := equivStalk H X ρ (ZModULift.{u} n) x; let T := TT H X ρ n
    let M := muModEquivSheaf H X ρ n; let e := equivStalkTateTwistIso H X ρ n hn x
    let eM := equivStalkMuModIso H X ρ n hn x; let U : ModuleCat.{u} (ZModULift.{u} n) := 𝟙_ _
    let m := (tateTwistEquivMulIso H X ρ n a b).hom; have ih := stalk_tateTwistMulIso x a b
    apply (cancel_epi ((α_ (Sx.obj (T a)) (Sx.obj (T b)) (Sx.obj M)).hom ≫
      (Sx.obj (T a) ◁ (μIso Sx (T b) M).hom))).mp
    change ((α_ _ _ _).hom ≫ (_ ◁ μ Sx (T b) M)) ≫ μ Sx (T a) (T b ⊗ M) ≫ Sx.map ((α_ (T a) (T b)
      M).inv ≫ (m ▷ M)) ≫ ((μIso Sx (T (a + b)) M).inv ≫ ((e (a + b)).hom ⊗ₘ eM.hom) ≫ (λ_ U).hom) =
      ((α_ _ _ _).hom ≫ (_ ◁ μ Sx (T b) M)) ≫ ((e a).hom ⊗ₘ ((μIso Sx (T b) M).inv ≫
        ((e b).hom ⊗ₘ eM.hom) ≫ (λ_ U).hom)) ≫ (λ_ U).hom
    have hμinv (k : ℕ) : μ Sx (T k) M ≫ (μIso Sx (T k) M).inv = 𝟙 _ := (μIso Sx _ _).hom_inv_id
    rw [assoc, assoc, ← Functor.LaxMonoidal.associativity_assoc Sx (T a) (T b) M,
      Functor.map_comp, assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id, Sx.map_id, id_comp,
      ← assoc (μ Sx (T a ⊗ T b) M), ← μ_natural_left Sx m M, assoc,
      ← assoc (μ Sx (T (a + b)) M), hμinv (a + b), id_comp, ← assoc (μ Sx (T a) (T b) ▷ _),
      ← comp_whiskerRight, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, id_comp, assoc, ih,
      ← id_tensorHom _ (μ Sx (T b) M), tensorHom_comp_tensorHom_assoc, id_comp,
      show μ Sx (T b) M ≫ (μIso Sx (T b) M).inv ≫ ((e b).hom ⊗ₘ eM.hom) ≫ (λ_ U).hom =
        ((e b).hom ⊗ₘ eM.hom) ≫ (λ_ U).hom by rw [← assoc, hμinv b, id_comp]]
    exact tensor_leftUnitor_assoc (e a).hom (e b).hom eM.hom

private lemma stalk_tateTwistMulIsoOfEq (x : X) {a b c : ℕ} (h : a + b = c) : μ (equivStalk H X ρ
    (ZModULift.{u} n) x) (TT H X ρ n a) (TT H X ρ n b) ≫ (equivStalk H X ρ (ZModULift.{u} n) x).map
    (tateTwistEquivMulIsoOfEq H X ρ n h).hom ≫ (equivStalkTateTwistIso H X ρ n hn x c).hom =
    ((equivStalkTateTwistIso H X ρ n hn x a).hom ⊗ₘ (equivStalkTateTwistIso H X ρ n hn x b).hom) ≫
      (λ_ (ModuleCat.of (ZModULift.{u} n) (ZModULift.{u} n))).hom := by
  subst h; simpa [tateTwistEquivMulIsoOfEq] using stalk_tateTwistMulIso H X ρ n hn x a b

private lemma tateTwistEquivMulIso_zero_left (b : ℕ) :
    (tateTwistEquivMulIsoOfEq H X ρ n (zero_add b)).hom = (λ_ (TT H X ρ n b)).hom :=
  hom_ext_of_forall_equivStalk H X ρ (ZModULift.{u} n) fun x ↦ by
    let Sx := equivStalk H X ρ (ZModULift.{u} n) x; let T := TT H X ρ n
    let e := equivStalkTateTwistIso H X ρ n hn x
    apply (cancel_epi (μIso Sx (T 0) (T b)).hom).mp; apply (cancel_mono (e b).hom).mp
    rw [assoc, assoc]; change μ Sx (T 0) (T b) ≫ _ = μ Sx (T 0) (T b) ≫ _
    rw [stalk_tateTwistMulIsoOfEq H X ρ n hn x (zero_add b)]
    apply (cancel_epi ((εIso Sx).hom ▷ Sx.obj (T b))).mp
    change (ε Sx ▷ _) ≫ _ = (ε Sx ▷ _) ≫ μ Sx (𝟙_ _) (T b) ≫ Sx.map (λ_ (T b)).hom ≫ (e b).hom
    rw [← Functor.LaxMonoidal.left_unitality_assoc Sx (T b), ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, id_comp, show ε Sx ≫ (e 0).hom = 𝟙 _ from
        (εIso Sx).hom_inv_id, id_tensorHom, leftUnitor_naturality]

private lemma tateTwistEquivMulIso_assoc (a b c : ℕ) : ((tateTwistEquivMulIso H X ρ n a b).hom ▷
    TT H X ρ n c) ≫ (tateTwistEquivMulIso H X ρ n (a + b) c).hom ≫ eqToHom (congrArg (TT H X ρ n)
    (Nat.add_assoc a b c)) = (α_ _ _ _).hom ≫ (TT H X ρ n a ◁ (tateTwistEquivMulIso H X ρ n b
    c).hom) ≫ (tateTwistEquivMulIso H X ρ n a (b + c)).hom :=
  hom_ext_of_forall_equivStalk H X ρ (ZModULift.{u} n) fun x ↦ by
    let Sx := equivStalk H X ρ (ZModULift.{u} n) x; let T := TT H X ρ n
    let e := equivStalkTateTwistIso H X ρ n hn x
    apply (cancel_epi (((μIso Sx (T a) (T b)).hom ▷ Sx.obj (T c)) ≫ (μIso Sx _ (T c)).hom)).mp
    apply (cancel_mono (e (a + (b + c))).hom).mp; simp only [Functor.map_comp, assoc]
    change (μ Sx (T a) (T b) ▷ _) ≫ μ Sx (T a ⊗ T b) (T c) ≫ _ =
      (μ Sx (T a) (T b) ▷ _) ≫ μ Sx (T a ⊗ T b) (T c) ≫ _
    have heq {k l : ℕ} (h : k = l) : Sx.map (eqToHom (congrArg T h)) ≫ (e l).hom = (e k).hom := by
      subst h; simp
    rw [heq (Nat.add_assoc a b c), ← assoc (μ Sx (T a ⊗ T b) (T c)), ← μ_natural_left Sx _ (T c),
      assoc, stalk_tateTwistMulIso H X ρ n hn x (a + b) c, ← assoc (μ Sx (T a) (T b) ▷ _),
      ← comp_whiskerRight, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, id_comp, assoc,
      stalk_tateTwistMulIso H X ρ n hn x a b, Functor.LaxMonoidal.associativity_assoc Sx (T a) _ _,
      ← assoc (μ Sx (T a) (T b ⊗ T c)), ← μ_natural_right Sx (T a), assoc, stalk_tateTwistMulIso H
      X ρ n hn x a (b + c), ← assoc (Sx.obj (T a) ◁ μ Sx (T b) (T c)), ← whiskerLeft_comp,
      ← id_tensorHom, tensorHom_comp_tensorHom_assoc, id_comp, assoc, stalk_tateTwistMulIso H X ρ n
      hn x b c]; exact tensor_leftUnitor_assoc (e a).hom (e b).hom (e c).hom

private lemma braiding_tateTwistEquivMulIso {a b c : ℕ} (hab : a + b = c) (hba : b + a = c) :
    (β_ (TT H X ρ n a) (TT H X ρ n b)).hom ≫ (tateTwistEquivMulIsoOfEq H X ρ n hba).hom =
      (tateTwistEquivMulIsoOfEq H X ρ n hab).hom :=
  hom_ext_of_forall_equivStalk H X ρ (ZModULift.{u} n) fun x ↦ by
    let Sx := equivStalk H X ρ (ZModULift.{u} n) x; let T := TT H X ρ n
    let e := equivStalkTateTwistIso H X ρ n hn x
    apply (cancel_epi (μIso Sx (T a) (T b)).hom).mp; apply (cancel_mono (e c).hom).mp
    rw [Functor.map_comp, assoc, assoc, assoc]; change μ Sx (T a) (T b) ≫ _ = μ Sx (T a) (T b) ≫ _
    rw [← assoc (μ Sx _ _), equivStalk_braided H X ρ n x, assoc,
      stalk_tateTwistMulIsoOfEq H X ρ n hn x hba, stalk_tateTwistMulIsoOfEq H X ρ n hn x hab,
      ← braiding_naturality_assoc]
    congr 1; apply ModuleCat.hom_ext; apply TensorProduct.ext'; intro u v; exact mul_comm v u
end TateMulAux
private lemma neZero_of_nonempty_isUnit {n : ℕ} (hn : IsUnit (n : Γ(X, ⊤))) (x : X) : NeZero n :=
  ⟨fun h0 ↦ ((by subst h0; simpa only [map_natCast] using (hn.map
      (X.fromSpecResidueField x).appTop.hom).map (Scheme.ΓSpecIso _).hom.hom) :
    IsUnit ((0 : ℕ) : X.residueField x)).ne_zero Nat.cast_zero⟩

private lemma isEquivDivZMod_tateTwistEquivSheaf (n : ℕ) [NeZero n] (hn : IsUnit (n : Γ(X, ⊤)))
    (k : ℕ) : IsEquivDivZMod n (TT H X ρ n k) := fun x ↦ divZMod_of_addEquiv n
  (equivStalkTateTwistIso H X ρ n hn x k).symm.toLinearEquiv.toAddEquiv (divZMod_zmodULift n)

/-- Degree-`k` graded summand `H^{2k}_H(X, μ_n^{⊗ k})` of `EquivEvenTateRing`. -/
@[expose] def EquivEvenTateComp (n : ℕ) (_hn : IsUnit (n : Γ(X, ⊤))) (k : ℕ) : Type u :=
  EquivTateCohom H X ρ n (2 * k) k
section TateCupAndRing
variable (n : ℕ) (hn : IsUnit (n : Γ(X, ⊤)))
include hn
/-- Equivariant Tate-twist cup product `H^p_H(X, μ_n^{⊗ a}) × H^q_H(X, μ_n^{⊗ b}) → H^r_H`. -/
@[expose] def equivTateCup {p q r a b c : ℕ} (hdeg : p + q = r) (htw : a + b = c) :
    EquivTateCohom H X ρ n p a →ₗ[ZModULift.{u} n] EquivTateCohom H X ρ n q b →ₗ[ZModULift.{u} n]
      EquivTateCohom H X ρ n r c :=
  have hfe := exact_tensorLeft_of_isEquivStalkwiseFlat _ (isEquivStalkwiseFlat_tateTwistEquivSheaf
    H X ρ n hn a); have := hfe.1; have := hfe.2
  { toFun := fun α ↦ (Ext.postcompOfLinear (Ext.mk₀ (tateTwistEquivMulIsoOfEq H X ρ n htw).hom)
      (ZModULift.{u} n) _ (add_zero r)).comp (yonedaExtCup (ZModULift.{u} n)
      (tateTwistEquivSheaf H X ρ n a) (tateTwistEquivSheaf H X ρ n b) hdeg α)
    map_add' := fun _ _ ↦ by ext _; simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
    map_smul' := fun _ _ ↦ by
      ext _; simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, RingHom.id_apply] }

lemma equivTateCup_apply {p q r a b c : ℕ} (hdeg : p + q = r) (htw : a + b = c)
    [PreservesFiniteLimits (tensorLeft (tateTwistEquivSheaf H X ρ n a))] [PreservesFiniteColimits
    (tensorLeft (tateTwistEquivSheaf H X ρ n a))] (α : EquivTateCohom H X ρ n p a) (β :
    EquivTateCohom H X ρ n q b) : equivTateCup H X ρ n hn hdeg htw α β = (yonedaExtCup
      (ZModULift.{u} n) (tateTwistEquivSheaf H X ρ n a) (tateTwistEquivSheaf H X ρ n b) hdeg α
      β).comp (Ext.mk₀ (tateTwistEquivMulIsoOfEq H X ρ n htw).hom) (add_zero r) := rfl

@[simp] theorem equivTateCup_one_left {q b : ℕ} (β : EquivTateCohom H X ρ n q b) :
    equivTateCup H X ρ n hn (zero_add q) (zero_add b) (equivTateOne H X ρ n) β = β := by
  rw [equivTateCup_apply, equivTateOne, tateTwistEquivMulIso_zero_left H X ρ n hn,
    yonedaExtCup_one_left, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.inv_hom_id,
    Ext.comp_mk₀_id]

@[simp] theorem equivTateCup_one_right {p a : ℕ} (α : EquivTateCohom H X ρ n p a) :
    equivTateCup H X ρ n hn (add_zero p) (add_zero a) α (equivTateOne H X ρ n) = α := by
  have hfe := exact_tensorLeft_of_isEquivStalkwiseFlat _
    (isEquivStalkwiseFlat_tateTwistEquivSheaf H X ρ n hn a); have := hfe.1; have := hfe.2
  rw [equivTateCup_apply, equivTateOne, show (tateTwistEquivMulIsoOfEq H X ρ n (add_zero a)).hom =
      (ρ_ (tateTwistEquivSheaf H X ρ n a)).hom from comp_id _, yonedaExtCup_one_right,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Ext.comp_mk₀_id]

theorem equivTateCup_assoc {p q r pq qr s a b c ab bc d : ℕ} (hpq : p + q = pq) (hqr : q + r = qr)
    (hpqr : pq + r = s) (hpqr' : p + qr = s) (hab : a + b = ab) (hbc : b + c = bc)
    (habc : ab + c = d) (habc' : a + bc = d) (α : EquivTateCohom H X ρ n p a)
    (β : EquivTateCohom H X ρ n q b) (γ : EquivTateCohom H X ρ n r c) :
    equivTateCup H X ρ n hn hpqr habc (equivTateCup H X ρ n hn hpq hab α β) γ =
      equivTateCup H X ρ n hn hpqr' habc' α (equivTateCup H X ρ n hn hqr hbc β γ) := by
  subst hab; subst hbc; subst habc'
  have hT := isEquivStalkwiseFlat_tateTwistEquivSheaf H X ρ n hn
  have hf k := exact_tensorLeft_of_isEquivStalkwiseFlat _ (hT k)
  have := (hf a).1; have := (hf a).2; have := (hf b).1; have := (hf b).2; have := (hf (a + b)).1
  have := (hf (a + b)).2; have hft := exact_tensorLeft_of_isEquivStalkwiseFlat _
    (isEquivStalkwiseFlat_tensor _ (hT a) (hT b)); have := hft.1; have := hft.2
  rw [equivTateCup_apply, equivTateCup_apply, equivTateCup_apply, equivTateCup_apply]
  have hL := yonedaExtCup_naturality (ZModULift.{u} n) (tateTwistEquivMulIso H X ρ n a b).hom (𝟙 _)
    hpqr (yonedaExtCup (ZModULift.{u} n) _ _ hpq α β) γ
  have hR := yonedaExtCup_naturality (ZModULift.{u} n) (𝟙 _) (tateTwistEquivMulIso H X ρ n b c).hom
    hpqr' α (yonedaExtCup (ZModULift.{u} n) _ _ hqr β γ)
  rw [Ext.comp_mk₀_id, tensorHom_id] at hL; rw [Ext.comp_mk₀_id, id_tensorHom] at hR
  have hme (x y : ℕ) : (tateTwistEquivMulIsoOfEq H X ρ n (rfl : x + y = x + y)).hom =
      (tateTwistEquivMulIso H X ρ n x y).hom := comp_id _
  rw [hme a b, hme b c, hme a (b + c), ← hL, ← hR, Ext.comp_assoc_of_third_deg_zero,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, show
      (tateTwistEquivMulIsoOfEq H X ρ n habc).hom = (tateTwistEquivMulIso H X ρ n (a + b) c).hom ≫
      eqToHom (congrArg (TT H X ρ n) (Nat.add_assoc a b c)) from rfl, tateTwistEquivMulIso_assoc H
      X ρ n hn a b c, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero _ (Ext.mk₀
      (α_ _ _ _).hom), yonedaExtCup_assoc (ZModULift.{u} n) _ _ _ hpq hqr hpqr hpqr' α β γ]

/-- **Graded Commutativity of Equivariant Étale Tate-Twist Cup Product**. -/
theorem equivTateCup_comm {p q r a b c : ℕ} (hpq : p + q = r) (hqp : q + p = r) (hab : a + b = c)
    (hba : b + a = c) (α : EquivTateCohom H X ρ n p a) (β : EquivTateCohom H X ρ n q b) :
    equivTateCup H X ρ n hn hpq hab α β =
      (-1 : ℤ) ^ (p * q) • equivTateCup H X ρ n hn hqp hba β α := by
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne; have := neZero_of_nonempty_isUnit X hn x₀
    have hf k := exact_tensorLeft_of_isEquivStalkwiseFlat _
      (isEquivStalkwiseFlat_tateTwistEquivSheaf H X ρ n hn k)
    have := (hf a).1; have := (hf a).2; have := (hf b).1; have := (hf b).2
    rw [equivTateCup_apply, equivTateCup_apply, ← braiding_tateTwistEquivMulIso H X ρ n hn hab hba,
      ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero,
      yonedaExtCup_equiv_comm n (isEquivDivZMod_tateTwistEquivSheaf H X ρ n hn a)
        (isEquivDivZMod_tateTwistEquivSheaf H X ρ n hn b) hpq hqp α β, ext_zsmul_comp]
  · have hz := isZero_of_forall_equivStalk H X ρ (ZModULift.{u} n) (F := TT H X ρ n c) fun x ↦
      (hne ⟨x⟩).elim; have : Injective (TT H X ρ n c) := ⟨fun _ _ _ ↦ ⟨0, hz.eq_of_tgt _ _⟩⟩
    let U := 𝟙_ (ModSh H X ρ (ZModULift.{u} n)); cases r with
    | zero =>
      have : Subsingleton (U ⟶ TT H X ρ n c) := ⟨fun _ _ ↦ hz.eq_of_tgt _ _⟩
      exact (Ext.addEquiv₀ (X := U) (Y := TT H X ρ n c)).injective.subsingleton.elim _ _
    | succ r => exact (Ext.subsingleton_of_injective (X := U) (I := TT H X ρ n c) r).elim _ _

instance addCommGroupEquivEvenTateComp (k : ℕ) : AddCommGroup (EquivEvenTateComp H X ρ n hn k) :=
  inferInstanceAs (AddCommGroup (EquivTateCohom H X ρ n (2 * k) k))

instance moduleEquivEvenTateComp (k : ℕ) :
    Module (ZModULift.{u} n) (EquivEvenTateComp H X ρ n hn k) :=
  inferInstanceAs (Module (ZModULift.{u} n) (EquivTateCohom H X ρ n (2 * k) k))

instance gOneEquivEvenTateComp : GradedMonoid.GOne (EquivEvenTateComp H X ρ n hn) where
  one := equivTateOne H X ρ n

instance gMulEquivEvenTateComp : GradedMonoid.GMul (EquivEvenTateComp H X ρ n hn) where
  mul {i j} a b := equivTateCup H X ρ n hn (Nat.mul_add 2 i j).symm rfl a b

private lemma equivEvenTate_laws : (∀ a : GradedMonoid (EquivEvenTateComp H X ρ n hn), 1 * a = a) ∧
    (∀ a : GradedMonoid (EquivEvenTateComp H X ρ n hn), a * 1 = a) ∧ (∀ a b c : GradedMonoid
    (EquivEvenTateComp H X ρ n hn), a * b * c = a * (b * c)) ∧ (∀ a b : GradedMonoid
    (EquivEvenTateComp H X ρ n hn), a * b = b * a) :=
  gCommRing_laws_of_bigraded (R := ZModULift.{u} n) (EquivTateCohom H X ρ n) (EquivEvenTateComp H X
    ρ n hn) (fun _ ↦ rfl) (equivTateOne H X ρ n) (fun h1 h2 ↦ equivTateCup H X ρ n hn h1 h2) rfl
    (fun _ _ ↦ rfl) (equivTateCup_one_left H X ρ n hn) (equivTateCup_one_right H X ρ n hn)
    (equivTateCup_assoc H X ρ n hn) (equivTateCup_comm H X ρ n hn)

instance gCommRingEquivEvenTateComp : DirectSum.GCommRing (EquivEvenTateComp H X ρ n hn) where
  one_mul a := by exact (equivEvenTate_laws H X ρ n hn).1 a
  mul_one a := by exact (equivEvenTate_laws H X ρ n hn).2.1 a
  mul_assoc a b c := by exact (equivEvenTate_laws H X ρ n hn).2.2.1 a b c
  mul_zero _ := map_zero _; mul_add _ _ _ := map_add _ _ _
  zero_mul _ := LinearMap.congr_fun (map_zero (equivTateCup H X ρ n hn _ rfl)) _
  add_mul _ _ _ := LinearMap.congr_fun (map_add (equivTateCup H X ρ n hn _ rfl) _ _) _
  natCast m := m • equivTateOne H X ρ n; natCast_zero := zero_nsmul _
  natCast_succ m := succ_nsmul _ m; intCast z := z • equivTateOne H X ρ n
  intCast_ofNat m := natCast_zsmul _ m; intCast_negSucc_ofNat m := negSucc_zsmul _ m
  mul_comm a b := by exact (equivEvenTate_laws H X ρ n hn).2.2.2 a b

/-- **Even Equivariant Étale Tate-Twist Cohomology Ring**: `⨁_{k : ℕ} H^{2k}_H(X, μ_n^{⊗ k})`. -/
abbrev EquivEvenTateRing : Type u := DirectSum ℕ (EquivEvenTateComp H X ρ n hn)

/-- Degree-`k` inclusion `H^{2k}_H(X, μ_n^{⊗ k}) →+ EquivEvenTateRing H X ρ n hn`. -/
abbrev equivEvenTateOf (k : ℕ) : EquivEvenTateComp H X ρ n hn k →+ EquivEvenTateRing H X ρ n hn :=
  DirectSum.of (EquivEvenTateComp H X ρ n hn) k

theorem equivEvenTateOf_mul {a b : ℕ} (x : EquivEvenTateComp H X ρ n hn a)
    (y : EquivEvenTateComp H X ρ n hn b) : equivEvenTateOf H X ρ n hn a x *
    equivEvenTateOf H X ρ n hn b y = equivEvenTateOf H X ρ n hn (a + b) (equivTateCup H X ρ n hn
      (by omega) rfl x y) := DirectSum.of_mul_of (A := EquivEvenTateComp H X ρ n hn) x y
end TateCupAndRing
/-- Exact additive functors preserve stalkwise flatness of `tateTwistEquivSheaf`. -/
theorem isEquivStalkwiseFlat_map_tateTwist {H₁ H₂ : Type u} [Group H₁] [Group H₂]
    {X₁ X₂ : Scheme.{u}} {ρ₁ : H₁ →* Aut X₁} {ρ₂ : H₂ →* Aut X₂} {n : ℕ}
    (Φ : EquivModSheaf H₂ X₂ ρ₂ (ZModULift.{u} n) ⥤ EquivModSheaf H₁ X₁ ρ₁ (ZModULift.{u} n))
    [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
    (hn₂ : IsUnit (n : Γ(X₂, ⊤))) (hn₁ : IsUnit (n : Γ(X₁, ⊤))) (k : ℕ) :
    IsEquivStalkwiseFlat (ZModULift.{u} n) (Φ.obj (tateTwistEquivSheaf H₂ X₂ ρ₂ n k)) := fun x ↦ by
  let R := ZModULift.{u} n; have := neZero_of_nonempty_isUnit X₁ hn₁ x
  suffices ∀ (F : ModSh H₂ X₂ ρ₂ R), IsEquivDivZMod n F →
      Module.Flat R ((equivStalk H₁ X₁ ρ₁ R x).obj (Φ.obj F)) from
    this _ (isEquivDivZMod_tateTwistEquivSheaf H₂ X₂ ρ₂ n hn₂ k)
  intro F hF; refine divZMod_to_flat n fun d q hdq m hm ↦ ?_
  have hdq0 : (d • 𝟙 F) ≫ (q • 𝟙 F) = 0 := by
    rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, comp_id, smul_smul, hdq]
    refine hom_ext_of_forall_equivStalk H₂ X₂ ρ₂ _ fun _ ↦ ?_
    rw [Functor.map_nsmul, Functor.map_zero, CategoryTheory.Functor.map_id]
    apply ModuleCat.hom_ext; ext v; change n • v = 0; rw [← zmodULift_nsmul n,
      show (n : R) = 0 from ULift.ext (ZMod.natCast_self n), zero_smul]
  have hsm (T : ModSh H₂ X₂ ρ₂ R ⥤ ModuleCat.{u} R) [T.Additive] (c : ℕ) (w : T.obj F) :
      (T.map (c • 𝟙 F)) w = c • w := by rw [T.map_nsmul, T.map_id]; rfl
  have hS : (ShortComplex.mk (d • 𝟙 F) (q • 𝟙 F) hdq0).Exact :=
    (exact_iff_forall_equivStalk H₂ X₂ ρ₂ _).mpr fun y ↦ (ShortComplex.moduleCat_exact_iff _).mpr
      fun v hv ↦ let ⟨c, hc⟩ := hF y d q hdq v ((hsm (equivStalk H₂ X₂ ρ₂ R y) q v).symm.trans hv)
      ⟨c, (hsm (equivStalk H₂ X₂ ρ₂ R y) d c).trans hc⟩
  obtain ⟨c, hc⟩ := (ShortComplex.moduleCat_exact_iff _).mp ((hS.map Φ).map (equivStalk H₁ X₁ ρ₁ R
    x)) m ((hsm (Φ ⋙ equivStalk H₁ X₁ ρ₁ R x) q m).trans hm)
  exact ⟨c, (hsm (Φ ⋙ equivStalk H₁ X₁ ρ₁ R x) d c).symm.trans hc⟩
end EquivTateRing
section OplaxPullbackAndRingHoms
instance instIsIsoEtaComp {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] (Φ : C ⥤ D) (Ψ : D ⥤ E)
    [Φ.OplaxMonoidal] [Ψ.OplaxMonoidal] [IsIso (η Φ)] [IsIso (η Ψ)] : IsIso (η (Φ ⋙ Ψ)) :=
  inferInstanceAs (IsIso (Ψ.map (η Φ) ≫ η Ψ))

/-- Compatibility of `yonedaExtCup` with exact oplax-monoidal functors having `IsIso (η Φ)`. -/
theorem yonedaExtCup_mapExactOplax {Λ : Type*} [CommRing Λ] {C D : Type*} [Category* C] [Category*
    D] [Abelian C] [Abelian D] [CategoryTheory.Linear Λ C] [CategoryTheory.Linear Λ D]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalPreadditive C] [MonoidalPreadditive D]
    [MonoidalLinear Λ C] [MonoidalLinear Λ D] [HasExt.{u} C] [HasExt.{u} D] (Φ : C ⥤ D) [Φ.Additive]
    [Φ.OplaxMonoidal] [IsIso (η Φ)] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ] (F G : C)
    [PreservesFiniteLimits (tensorLeft F)] [PreservesFiniteColimits (tensorLeft F)]
    [PreservesFiniteLimits (tensorLeft (Φ.obj F))] [PreservesFiniteColimits (tensorLeft (Φ.obj F))]
    {p q r : ℕ} (h : p + q = r) (α : Ext.{u} (𝟙_ C) F p) (β : Ext.{u} (𝟙_ C) G q) :
    (Ext.mk₀ (inv (η Φ))).comp (((yonedaExtCup Λ F G h α β).mapExactFunctor Φ).comp
      (Ext.mk₀ (δ Φ F G)) (add_zero r)) (zero_add r) =
    yonedaExtCup Λ (Φ.obj F) (Φ.obj G) h ((Ext.mk₀ (inv (η Φ))).comp (α.mapExactFunctor Φ)
      (zero_add p)) ((Ext.mk₀ (inv (η Φ))).comp (β.mapExactFunctor Φ) (zero_add q)) := by
  let τ : tensorLeft F ⋙ Φ ⟶ Φ ⋙ tensorLeft (Φ.obj F) :=
    ⟨fun X ↦ δ Φ F X, fun _ _ f ↦ (δ_natural_right Φ F f).symm⟩
  have hβ : ((β.mapExactFunctor (tensorLeft F)).mapExactFunctor Φ).comp (Ext.mk₀ (δ Φ F G))
      (add_zero q) = (Ext.mk₀ (δ Φ F (𝟙_ C))).comp ((β.mapExactFunctor Φ).mapExactFunctor
      (tensorLeft (Φ.obj F))) (zero_add q) := by
    have hnat := Ext.mapExactFunctor_comp_mk₀_natTransApp β τ
    rwa [Ext.comp_mapExactFunctor, Ext.comp_mapExactFunctor] at hnat
  have hρ : Φ.map (ρ_ F).inv ≫ δ Φ F (𝟙_ C) = (ρ_ (Φ.obj F)).inv ≫ (Φ.obj F ◁ inv (η Φ)) := by
    rw [oplax_right_unitality, assoc, assoc, ← whiskerLeft_comp, IsIso.hom_inv_id, whiskerLeft_id,
      comp_id]
  have hL : (Ext.mk₀ (Φ.obj F ◁ inv (η Φ))).comp ((β.mapExactFunctor Φ).mapExactFunctor (tensorLeft
      (Φ.obj F))) (zero_add q) = ((Ext.mk₀ (inv (η Φ))).comp (β.mapExactFunctor Φ)
      (zero_add q)).mapExactFunctor (tensorLeft (Φ.obj F)) := by
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]; rfl
  rw [yonedaExtCup_apply, yonedaExtCup_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, hβ,
    ← Ext.comp_assoc (Ext.mk₀ (Φ.map (ρ_ F).inv)) (Ext.mk₀ (δ Φ F (𝟙_ C))) _ (zero_add 0)
      (zero_add q) (zero_add q), Ext.mk₀_comp_mk₀, hρ, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc (Ext.mk₀
      (ρ_ (Φ.obj F)).inv) (Ext.mk₀ (Φ.obj F ◁ inv (η Φ))) _ (zero_add 0) (zero_add q) (zero_add q),
    hL, ← Ext.comp_assoc (Ext.mk₀ (inv (η Φ))) (α.mapExactFunctor Φ) _ (zero_add p) h (by omega)]
section EquivPushforwardMonoidal
variable {H₁ H₂ : Type u} [Group H₁] [Group H₂] {X₁ X₂ : Scheme.{u}} {ρ₁ : H₁ →* Aut X₁}
  {ρ₂ : H₂ →* Aut X₂} (Λ : Type u) [CommRing Λ]
section PushforwardSingle
variable (u : EquivEtaleSite H₁ X₁ ρ₁ ⥤ EquivEtaleSite H₂ X₂ ρ₂)
  [u.IsContinuous (equivEtaleTopology H₁ X₁ ρ₁) (equivEtaleTopology H₂ X₂ ρ₂)]
/-- Canonical lax-monoidal structure on `u.sheafPushforwardContinuous` between equivariant sites. -/
@[expose, instance_reducible] def equivPushforwardLaxMonoidal : (u.sheafPushforwardContinuous
    (ModuleCat.{u} Λ) (equivEtaleTopology H₁ X₁ ρ₁) (equivEtaleTopology H₂ X₂ ρ₂)).LaxMonoidal :=
  let J := equivEtaleTopology H₁ X₁ ρ₁; let K := equivEtaleTopology H₂ X₂ ρ₂
  let M := ModuleCat.{u} Λ; let pf := u.sheafPushforwardContinuous M J K
  let F : EquivModSheaf H₂ X₂ ρ₂ Λ ⥤ EquivModSheaf H₁ X₁ ρ₁ Λ :=
    sheafToPresheaf K M ⋙ ((Functor.whiskeringLeft _ _ _).obj u.op) ⋙ presheafToSheaf J M
  let i : F ≅ pf := NatIso.ofComponents (fun G ↦ @asIso _ _ _ _ ((sheafificationAdjunction J
    M).counit.app (pf.obj G)) (isIso_sheafificationAdjunction_counit _)) fun f ↦
    (sheafificationAdjunction J M).counit.naturality (pf.map f)
  { ε := ε F ≫ i.hom.app (𝟙_ _)
    μ := fun X Y ↦ (i.inv.app X ⊗ₘ i.inv.app Y) ≫ μ F X Y ≫ i.hom.app (X ⊗ Y)
    μ_natural_left := fun f Z ↦ by
      rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, i.inv.naturality, id_comp,
        ← comp_id (i.inv.app Z), ← tensorHom_comp_tensorHom_assoc, tensorHom_id,
        μ_natural_left_assoc, comp_id, assoc, assoc, i.hom.naturality]
    μ_natural_right := fun Z g ↦ by
      rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, i.inv.naturality, id_comp,
        ← comp_id (i.inv.app Z), ← tensorHom_comp_tensorHom_assoc, id_tensorHom,
        μ_natural_right_assoc, comp_id, assoc, assoc, i.hom.naturality]
    associativity := fun A B C ↦ by
      simp only [comp_whiskerRight, whiskerLeft_comp, assoc]
      let iA := i.inv.app A; let iB := i.inv.app B; let iC := i.inv.app C
      have hL : ((iA ⊗ₘ iB) ▷ pf.obj C) ≫ (μ F A B ▷ pf.obj C) ≫ (i.hom.app (A ⊗ B) ▷ pf.obj C) ≫
          (i.inv.app (A ⊗ B) ⊗ₘ iC) = ((iA ⊗ₘ iB) ⊗ₘ iC) ≫ (μ F A B ▷ F.obj C) := by
        rw [← tensorHom_id (i.hom.app _), tensorHom_comp_tensorHom, Iso.hom_inv_id_app, id_comp,
          ← tensorHom_id (iA ⊗ₘ iB), ← tensorHom_id (μ F A B), tensorHom_comp_tensorHom, comp_id,
          id_comp, tensorHom_comp_tensorHom, id_comp, ← tensorHom_id (μ F A B),
          tensorHom_comp_tensorHom, comp_id]
      have hR : (pf.obj A ◁ (iB ⊗ₘ iC)) ≫ (pf.obj A ◁ μ F B C) ≫ (pf.obj A ◁ i.hom.app (B ⊗ C)) ≫
          (iA ⊗ₘ i.inv.app (B ⊗ C)) = (iA ⊗ₘ (iB ⊗ₘ iC)) ≫ (F.obj A ◁ μ F B C) := by
        rw [← id_tensorHom _ (i.hom.app _), tensorHom_comp_tensorHom, Iso.hom_inv_id_app, id_comp,
          ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, comp_id, id_comp,
          tensorHom_comp_tensorHom, id_comp, ← id_tensorHom, tensorHom_comp_tensorHom, comp_id]
      rw [reassoc_of% hL, ← i.hom.naturality, Functor.LaxMonoidal.associativity_assoc F A B C,
        reassoc_of% hR, associator_naturality_assoc]
    left_unitality := fun A ↦ by
      simp only [assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_app, comp_id,
        id_comp]; rw [← i.hom.naturality, ← id_comp (ε F), ← comp_id (i.inv.app A),
        ← tensorHom_comp_tensorHom_assoc, tensorHom_id,
        ← Functor.LaxMonoidal.left_unitality_assoc F, id_tensorHom, leftUnitor_naturality_assoc,
        Iso.inv_hom_id_app, comp_id]
    right_unitality := fun A ↦ by
      simp only [assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_app, comp_id,
        id_comp]; rw [← i.hom.naturality, ← id_comp (ε F), ← comp_id (i.inv.app A),
        ← tensorHom_comp_tensorHom_assoc, id_tensorHom,
        ← Functor.LaxMonoidal.right_unitality_assoc F, tensorHom_id, rightUnitor_naturality_assoc,
        Iso.inv_hom_id_app, comp_id] }

/-- Presheaf-level unit formula for `equivPushforwardLaxMonoidal`. -/
theorem equivPushforward_ε_hom :
    let : (u.sheafPushforwardContinuous (ModuleCat.{u} Λ) (equivEtaleTopology H₁ X₁ ρ₁)
      (equivEtaleTopology H₂ X₂ ρ₂)).LaxMonoidal := equivPushforwardLaxMonoidal Λ u
    ε (sheafToPresheaf (equivEtaleTopology H₁ X₁ ρ₁) (ModuleCat.{u} Λ)) ≫
      (ε (u.sheafPushforwardContinuous (ModuleCat.{u} Λ) (equivEtaleTopology H₁ X₁ ρ₁)
        (equivEtaleTopology H₂ X₂ ρ₂))).hom = Functor.whiskerLeft u.op
      (ε (sheafToPresheaf (equivEtaleTopology H₂ X₂ ρ₂) (ModuleCat.{u} Λ))) :=
  let : (u.sheafPushforwardContinuous _ _ _).LaxMonoidal := equivPushforwardLaxMonoidal Λ u; by
    dsimp only; let J := ETop H₁ X₁ ρ₁; let K := ETop H₂ X₂ ρ₂; let M := ModuleCat.{u} Λ
    let LJ := presheafToSheaf J M; let pf := u.sheafPushforwardContinuous M J K
    let φ : 𝟙_ ((ESite H₁ X₁ ρ₁)ᵒᵖ ⥤ M) ⟶ (pf.obj (𝟙_ _)).obj := wL u.op (ε (S2P K M))
    let adjJ := sheafificationAdjunction J M; let q := LJ.map φ ≫ adjJ.counit.app (pf.obj (𝟙_ _))
    have h1 : η LJ ≫ ((ε LJ ≫ LJ.map (𝟙 _)) ≫ q) = q := by
      rw [LJ.map_id, comp_id, ← assoc, ← assoc, η_ε LJ, id_comp]
    change (toSheafify J _ ≫ (η LJ).hom) ≫ (((ε LJ ≫ LJ.map (𝟙 _)) ≫ q)).hom = φ; rw [assoc]
    change toSheafify J _ ≫ (S2P J M).map (η LJ ≫ ((ε LJ ≫ LJ.map (𝟙 _)) ≫ q)) = φ; rw [h1]
    change toSheafify J _ ≫ (LJ.map φ).hom ≫ (adjJ.counit.app (pf.obj (𝟙_ _))).hom = φ
    rw [← assoc, ← toSheafify_naturality J φ, assoc]
    exact (congrArg (φ ≫ ·) (adjJ.right_triangle_components (pf.obj (𝟙_ _)))).trans (comp_id φ)

/-- Presheaf-level tensor formula for `equivPushforwardLaxMonoidal`. -/
theorem equivPushforward_μ_hom (F G : EquivModSheaf H₂ X₂ ρ₂ Λ) :
    let : (u.sheafPushforwardContinuous (ModuleCat.{u} Λ) (equivEtaleTopology H₁ X₁ ρ₁)
      (equivEtaleTopology H₂ X₂ ρ₂)).LaxMonoidal := equivPushforwardLaxMonoidal Λ u
    μ (sheafToPresheaf (equivEtaleTopology H₁ X₁ ρ₁) (ModuleCat.{u} Λ)) _ _ ≫
      (μ (u.sheafPushforwardContinuous (ModuleCat.{u} Λ) (equivEtaleTopology H₁ X₁ ρ₁)
        (equivEtaleTopology H₂ X₂ ρ₂)) F G).hom = Functor.whiskerLeft u.op
      (μ (sheafToPresheaf (equivEtaleTopology H₂ X₂ ρ₂) (ModuleCat.{u} Λ)) F G) :=
  let : (u.sheafPushforwardContinuous _ _ _).LaxMonoidal := equivPushforwardLaxMonoidal Λ u; by
    dsimp only; let J := ETop H₁ X₁ ρ₁; let K := ETop H₂ X₂ ρ₂; let M := ModuleCat.{u} Λ
    let LJ := presheafToSheaf J M; let adjJ := sheafificationAdjunction J M
    let pf := u.sheafPushforwardContinuous M J K
    let c (A : ModSh H₂ X₂ ρ₂ Λ) := @asIso _ _ _ _ (adjJ.counit.app (pf.obj A))
      (isIso_sheafificationAdjunction_counit _)
    let φ : (pf.obj F).obj ⊗ (pf.obj G).obj ⟶ (pf.obj (F ⊗ G)).obj := wL u.op (μ (S2P K M) F G)
    let lhs := δ LJ (pf.obj F).obj (pf.obj G).obj ≫ ((c F).hom ⊗ₘ (c G).hom)
    let rhs := ((c F).inv ⊗ₘ (c G).inv) ≫ ((μ LJ (pf.obj F).obj (pf.obj G).obj ≫ LJ.map (𝟙 _)) ≫
      LJ.map φ) ≫ adjJ.counit.app (pf.obj (F ⊗ G))
    have h1 : lhs ≫ rhs = LJ.map φ ≫ adjJ.counit.app (pf.obj (F ⊗ G)) := by
      dsimp only [lhs, rhs]; rw [LJ.map_id, comp_id, assoc, ← assoc ((c F).hom ⊗ₘ (c G).hom),
        tensorHom_comp_tensorHom, (c F).hom_inv_id, (c G).hom_inv_id, id_tensorHom_id, id_comp,
        assoc, δ_μ_assoc LJ]
    change (toSheafify J _ ≫ lhs.hom) ≫ rhs.hom = φ; rw [assoc]
    change toSheafify J _ ≫ (S2P J M).map (lhs ≫ rhs) = φ; rw [h1]
    change toSheafify J _ ≫ (LJ.map φ).hom ≫ (adjJ.counit.app (pf.obj (F ⊗ G))).hom = φ
    rw [← assoc, ← toSheafify_naturality J φ, assoc]
    exact (congrArg (φ ≫ ·) (adjJ.right_triangle_components (pf.obj (F ⊗ G)))).trans (comp_id φ)
end PushforwardSingle
/-- Extensionality for morphisms out of the monoidal unit in `EquivModSheaf`. -/
theorem equivSheaf_unit_hom_ext {G : EquivModSheaf H₁ X₁ ρ₁ Λ} {f g : 𝟙_ (EquivModSheaf H₁ X₁ ρ₁ Λ)
    ⟶ G} (h : ε (sheafToPresheaf (equivEtaleTopology H₁ X₁ ρ₁) (ModuleCat.{u} Λ)) ≫ f.hom = ε
    (sheafToPresheaf (equivEtaleTopology H₁ X₁ ρ₁) (ModuleCat.{u} Λ)) ≫ g.hom) : f = g :=
  (cancel_epi (η (presheafToSheaf (ETop H₁ X₁ ρ₁) (ModuleCat.{u} Λ)))).mp <|
    ((sheafificationAdjunction (ETop H₁ X₁ ρ₁) (ModuleCat.{u} Λ)).homEquiv _ G).injective <|
      (assoc _ _ _).symm.trans (h.trans (assoc _ _ _))

/-- Extensionality for morphisms out of a tensor product in `EquivModSheaf`. -/
theorem equivSheaf_tensor_hom_ext {F₁ F₂ G : EquivModSheaf H₁ X₁ ρ₁ Λ} {f g : F₁ ⊗ F₂ ⟶ G}
    (h : μ (sheafToPresheaf (equivEtaleTopology H₁ X₁ ρ₁) (ModuleCat.{u} Λ)) F₁ F₂ ≫ f.hom =
      μ (sheafToPresheaf (equivEtaleTopology H₁ X₁ ρ₁) (ModuleCat.{u} Λ)) F₁ F₂ ≫ g.hom) : f = g :=
  let J := ETop H₁ X₁ ρ₁; let adjJ := sheafificationAdjunction J (ModuleCat.{u} Λ)
  let e : (presheafToSheaf J (ModuleCat.{u} Λ)).obj (F₁.obj ⊗ F₂.obj) ⟶ F₁ ⊗ F₂ :=
    δ (presheafToSheaf J _) F₁.obj F₂.obj ≫ (adjJ.counit.app F₁ ⊗ₘ adjJ.counit.app F₂)
  have : IsIso e := inferInstance
  (cancel_epi e).mp <| (adjJ.homEquiv _ G).injective <| (assoc ..).symm.trans (h.trans (assoc ..))
section PushforwardComp
variable {H₃ : Type u} [Group H₃] {X₃ : Scheme.{u}} {ρ₃ : H₃ →* Aut X₃}
  (u : EquivEtaleSite H₁ X₁ ρ₁ ⥤ EquivEtaleSite H₂ X₂ ρ₂)
  (v : EquivEtaleSite H₂ X₂ ρ₂ ⥤ EquivEtaleSite H₃ X₃ ρ₃)
  [u.IsContinuous (equivEtaleTopology H₁ X₁ ρ₁) (equivEtaleTopology H₂ X₂ ρ₂)]
  [v.IsContinuous (equivEtaleTopology H₂ X₂ ρ₂) (equivEtaleTopology H₃ X₃ ρ₃)]
/-- Composite pushforward unit formula for `equivPushforwardLaxMonoidal`. -/
theorem equivPushforward_comp_ε_hom :
    let : (u.sheafPushforwardContinuous (ModuleCat.{u} Λ) (equivEtaleTopology H₁ X₁ ρ₁)
      (equivEtaleTopology H₂ X₂ ρ₂)).LaxMonoidal := equivPushforwardLaxMonoidal Λ u
    let : (v.sheafPushforwardContinuous (ModuleCat.{u} Λ) (equivEtaleTopology H₂ X₂ ρ₂)
      (equivEtaleTopology H₃ X₃ ρ₃)).LaxMonoidal := equivPushforwardLaxMonoidal Λ v
    ε (sheafToPresheaf (equivEtaleTopology H₁ X₁ ρ₁) (ModuleCat.{u} Λ)) ≫
      (ε (v.sheafPushforwardContinuous (ModuleCat.{u} Λ) (equivEtaleTopology H₂ X₂ ρ₂)
        (equivEtaleTopology H₃ X₃ ρ₃) ⋙ u.sheafPushforwardContinuous (ModuleCat.{u} Λ)
        (equivEtaleTopology H₁ X₁ ρ₁) (equivEtaleTopology H₂ X₂ ρ₂))).hom = Functor.whiskerLeft
      (u ⋙ v).op (ε (sheafToPresheaf (equivEtaleTopology H₃ X₃ ρ₃) (ModuleCat.{u} Λ))) :=
  let : (u.sheafPushforwardContinuous _ _ _).LaxMonoidal := equivPushforwardLaxMonoidal Λ u
  let : (v.sheafPushforwardContinuous _ _ _).LaxMonoidal := equivPushforwardLaxMonoidal Λ v
  (assoc ..).symm.trans <| (congrArg (· ≫ wL u.op (ε (v.sheafPushforwardContinuous _ _ _)).hom)
    (equivPushforward_ε_hom Λ u)).trans <| (Functor.whiskerLeft_comp u.op _ _).symm.trans
    (congrArg (wL u.op) (equivPushforward_ε_hom Λ v))

/-- Composite pushforward tensor formula for `equivPushforwardLaxMonoidal`. -/
theorem equivPushforward_comp_μ_hom (A B : EquivModSheaf H₃ X₃ ρ₃ Λ) :
    let : (u.sheafPushforwardContinuous (ModuleCat.{u} Λ) (equivEtaleTopology H₁ X₁ ρ₁)
      (equivEtaleTopology H₂ X₂ ρ₂)).LaxMonoidal := equivPushforwardLaxMonoidal Λ u
    let : (v.sheafPushforwardContinuous (ModuleCat.{u} Λ) (equivEtaleTopology H₂ X₂ ρ₂)
      (equivEtaleTopology H₃ X₃ ρ₃)).LaxMonoidal := equivPushforwardLaxMonoidal Λ v
    μ (sheafToPresheaf (equivEtaleTopology H₁ X₁ ρ₁) (ModuleCat.{u} Λ)) _ _ ≫
      (μ (v.sheafPushforwardContinuous (ModuleCat.{u} Λ) (equivEtaleTopology H₂ X₂ ρ₂)
        (equivEtaleTopology H₃ X₃ ρ₃) ⋙ u.sheafPushforwardContinuous (ModuleCat.{u} Λ)
        (equivEtaleTopology H₁ X₁ ρ₁) (equivEtaleTopology H₂ X₂ ρ₂)) A B).hom = Functor.whiskerLeft
      (u ⋙ v).op (μ (sheafToPresheaf (equivEtaleTopology H₃ X₃ ρ₃) (ModuleCat.{u} Λ)) A B) :=
  let : (u.sheafPushforwardContinuous _ _ _).LaxMonoidal := equivPushforwardLaxMonoidal Λ u
  let : (v.sheafPushforwardContinuous _ _ _).LaxMonoidal := equivPushforwardLaxMonoidal Λ v
  (assoc ..).symm.trans <| (congrArg (· ≫ wL u.op (μ (v.sheafPushforwardContinuous _ _ _) A B).hom)
    (equivPushforward_μ_hom Λ u _ _)).trans <| (Functor.whiskerLeft_comp u.op _ _).symm.trans
    (congrArg (wL u.op) (equivPushforward_μ_hom Λ v A B))
end PushforwardComp
/-- Natural isomorphism induced by a site isomorphism preserves lax-monoidal `ε` and `μ`. -/
theorem isMonoidal_of_siteIso {w₁ w₂ : EquivEtaleSite H₁ X₁ ρ₁ ⥤ EquivEtaleSite H₂ X₂ ρ₂} (eS : w₁
    ≅ w₂) (F G : EquivModSheaf H₂ X₂ ρ₂ Λ ⥤ EquivModSheaf H₁ X₁ ρ₁ Λ) [F.LaxMonoidal]
    [G.LaxMonoidal] (eF : ∀ A, (F.obj A).obj ≅ w₁.op ⋙ A.obj) (eG : ∀ A, (G.obj A).obj ≅ w₂.op ⋙
    A.obj) (hFε : ε (sheafToPresheaf (equivEtaleTopology H₁ X₁ ρ₁) (ModuleCat.{u} Λ)) ≫ (ε F).hom ≫
    (eF (𝟙_ _)).hom = Functor.whiskerLeft w₁.op (ε (sheafToPresheaf (equivEtaleTopology H₂ X₂ ρ₂)
    (ModuleCat.{u} Λ)))) (hGε : ε (sheafToPresheaf (equivEtaleTopology H₁ X₁ ρ₁) (ModuleCat.{u} Λ))
    ≫ (ε G).hom ≫ (eG (𝟙_ _)).hom = Functor.whiskerLeft w₂.op (ε (sheafToPresheaf
    (equivEtaleTopology H₂ X₂ ρ₂) (ModuleCat.{u} Λ)))) (hFμ : ∀ A B, μ (sheafToPresheaf
    (equivEtaleTopology H₁ X₁ ρ₁) (ModuleCat.{u} Λ)) (F.obj A) (F.obj B) ≫ (μ F A B).hom ≫ (eF (A ⊗
    B)).hom = ((eF A).hom ⊗ₘ (eF B).hom) ≫ Functor.whiskerLeft w₁.op (μ (sheafToPresheaf
    (equivEtaleTopology H₂ X₂ ρ₂) (ModuleCat.{u} Λ)) A B)) (hGμ : ∀ A B, μ (sheafToPresheaf
    (equivEtaleTopology H₁ X₁ ρ₁) (ModuleCat.{u} Λ)) (G.obj A) (G.obj B) ≫ (μ G A B).hom ≫ (eG (A ⊗
    B)).hom = ((eG A).hom ⊗ₘ (eG B).hom) ≫ Functor.whiskerLeft w₂.op (μ (sheafToPresheaf
    (equivEtaleTopology H₂ X₂ ρ₂) (ModuleCat.{u} Λ)) A B)) (ePF : F ≅ G) (hobj : ∀ A V, (eF
    A).inv.app V ≫ (ePF.hom.app A).hom.app V ≫ (eG A).hom.app V = A.obj.map (eS.inv.app V.unop).op)
    : (ε F ≫ ePF.hom.app (𝟙_ _) = ε G) ∧ (∀ A B, μ F A B ≫ ePF.hom.app (A ⊗ B) = (ePF.hom.app A ⊗ₘ
    ePF.hom.app B) ≫ μ G A B) := by
  let M := ModuleCat.{u} Λ; let S₁ := S2P (ETop H₁ X₁ ρ₁) M; let S₂ := S2P (ETop H₂ X₂ ρ₂) M
  refine ⟨equivSheaf_unit_hom_ext Λ <| NatTrans.ext <| funext fun V ↦ (cancel_mono
    ((eG (𝟙_ _)).hom.app V)).mp ?_, fun A B ↦ equivSheaf_tensor_hom_ext Λ <| NatTrans.ext <|
      funext fun V ↦ (cancel_mono ((eG (A ⊗ B)).hom.app V)).mp ?_⟩
  · have hF1 := NatTrans.congr_app hFε V; have hG1 := NatTrans.congr_app hGε V
    let e1 := (ε S₁).app V; change (e1 ≫ (ε F).hom.app V ≫ (ePF.hom.app _).hom.app V) ≫
      (eG _).hom.app V = (e1 ≫ (ε G).hom.app V) ≫ (eG _).hom.app V
    change e1 ≫ (ε F).hom.app V ≫ (eF _).hom.app V = _ at hF1
    change e1 ≫ (ε G).hom.app V ≫ (eG _).hom.app V = _ at hG1
    rw [← Iso.hom_inv_id_app_assoc (eF (𝟙_ _)) V ((ePF.hom.app _).hom.app V)]; simp only [assoc]
    rw [reassoc_of% hF1, hG1, hobj]
    exact ((ε S₂).naturality (eS.inv.app V.unop).op).symm.trans (id_comp _)
  · have hF1 := NatTrans.congr_app (hFμ A B) V; have hG1 := NatTrans.congr_app (hGμ A B) V
    have hμN := NatTrans.congr_app (μ_natural S₁ (ePF.hom.app A) (ePF.hom.app B)) V
    let mF : ((F.obj A).obj.obj V ⊗ (F.obj B).obj.obj V : M) ⟶ (F.obj A ⊗ F.obj B).obj.obj V :=
      (μ S₁ (F.obj A) (F.obj B)).app V
    let mG : ((G.obj A).obj.obj V ⊗ (G.obj B).obj.obj V : M) ⟶ (G.obj A ⊗ G.obj B).obj.obj V :=
      (μ S₁ (G.obj A) (G.obj B)).app V
    let m2 (U : (ESite H₂ X₂ ρ₂)ᵒᵖ) : (A.obj.obj U ⊗ B.obj.obj U : M) ⟶ (A ⊗ B).obj.obj U :=
      (μ S₂ A B).app U; let s := (eS.inv.app V.unop).op
    let fA := (eF A).hom.app V; let fB := (eF B).hom.app V; let gA := (eG A).hom.app V
    let gB := (eG B).hom.app V; let pA := (ePF.hom.app A).hom.app V
    let pB := (ePF.hom.app B).hom.app V; let fAB := (eF (A ⊗ B)).hom.app V
    let gAB := (eG (A ⊗ B)).hom.app V; let pAB := (ePF.hom.app (A ⊗ B)).hom.app V
    have hm2N : (A.obj.map s ⊗ₘ B.obj.map s) ≫ m2 (w₂.op.obj V) =
        m2 (w₁.op.obj V) ≫ (A ⊗ B).obj.map s := (μ S₂ A B).naturality s
    change (mF ≫ (μ F A B).hom.app V ≫ pAB) ≫ gAB =
      (mF ≫ (ePF.hom.app A ⊗ₘ ePF.hom.app B).hom.app V ≫ (μ G A B).hom.app V) ≫ gAB
    change mF ≫ (μ F A B).hom.app V ≫ fAB = (fA ⊗ₘ fB) ≫ m2 (w₁.op.obj V) at hF1
    change mG ≫ (μ G A B).hom.app V ≫ gAB = (gA ⊗ₘ gB) ≫ m2 (w₂.op.obj V) at hG1
    change (pA ⊗ₘ pB) ≫ mG = mF ≫ (ePF.hom.app A ⊗ₘ ePF.hom.app B).hom.app V at hμN
    have hAB (P : ModSh H₂ X₂ ρ₂ Λ) : (ePF.hom.app P).hom.app V ≫ (eG P).hom.app V =
        (eF P).hom.app V ≫ P.obj.map s := by rw [← hobj P V, Iso.hom_inv_id_app_assoc]
    rw [← Iso.hom_inv_id_app_assoc (eF (A ⊗ B)) V pAB]; simp only [assoc]
    rw [reassoc_of% hF1, hobj, show (A ⊗ B).obj.map (eS.inv.app V.unop).op = (A ⊗ B).obj.map s from
      rfl, ← hm2N, tensorHom_comp_tensorHom_assoc, ← hAB A, ← hAB B,
      ← tensorHom_comp_tensorHom_assoc, ← hG1, ← assoc _ mG, hμN]; simp only [assoc]
end EquivPushforwardMonoidal
section RestrictAndPullbackInstances
variable (Λ : Type u) [CommRing Λ]
section RestrictMod
variable {H₁ H₂ : Type u} [Group H₁] [Group H₂] {X : Scheme.{u}} (ρ : H₂ →* Aut X) (φ : H₁ →* H₂)
private lemma isIso_restrict_of_whisker {F₁ : ModSh H₁ X (ρ.comp φ) Λ} {G₂ : ModSh H₂ X ρ Λ}
    (f : F₁ ⟶ (equivSheafRestrict ρ φ (ModuleCat.{u} Λ)).obj G₂)
    (Q₁ : (ESite H₂ X ρ)ᵒᵖ ⥤ ModuleCat.{u} Λ) (α : (restrictActionFunctor ρ φ).op ⋙ Q₁ ⟶ F₁.obj)
    (β : Q₁ ⟶ G₂.obj) (heq : α ≫ f.hom = wL (restrictActionFunctor ρ φ).op β)
    (hα : ∀ x : X, IsIso ((equivGeomPoint H₁ X (ρ.comp φ) x).presheafFiber.map α))
    (hβ : ∀ Ψ : GrothendieckTopology.Point.{u} (ETop H₂ X ρ), IsIso (Ψ.presheafFiber.map β)) :
    IsIso f := let u := restrictActionFunctor ρ φ; let K := ETop H₂ X ρ
  isIso_of_forall_equivStalk H₁ X (ρ.comp φ) Λ f fun x ↦ by
    let Φ := equivGeomPoint H₁ X (ρ.comp φ) x
    have hm : Φ.presheafFiber.map α ≫ Φ.sheafFiber.map f = Φ.presheafFiber.map (wL u.op β) :=
      (Φ.presheafFiber.map_comp α f.hom).symm.trans (congrArg Φ.presheafFiber.map heq)
    have := hβ (Φ.map u K); have h1 := hα x; let e := Φ.presheafFiberMapIso u K (ModuleCat.{u} Λ)
    have hR : IsIso (Φ.presheafFiber.map (wL u.op β)) :=
      have : IsIso (e.hom.app _ ≫ Φ.presheafFiber.map (wL u.op β)) := e.hom.naturality β ▸
        inferInstance; IsIso.of_isIso_comp_left (e.hom.app _) _
    have h2 : IsIso (Φ.presheafFiber.map α ≫ Φ.sheafFiber.map f) := hm ▸ hR
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ h1 h2

theorem isIso_ε_equivSheafRestrict_mod :
    let : (equivSheafRestrict ρ φ (ModuleCat.{u} Λ)).LaxMonoidal :=
      equivPushforwardLaxMonoidal Λ (restrictActionFunctor ρ φ)
    IsIso (ε (equivSheafRestrict ρ φ (ModuleCat.{u} Λ))) :=
  let : (equivSheafRestrict ρ φ _).LaxMonoidal := equivPushforwardLaxMonoidal Λ _
  have hεPt {H' : Type u} [Group H'] {ρ' : H' →* Aut X} (Ψ : GrothendieckTopology.Point.{u}
      (ETop H' X ρ')) : IsIso (Ψ.presheafFiber.map (ε (S2P (ETop H' X ρ') (ModuleCat.{u} Λ)))) := by
    let L := presheafToSheaf (ETop H' X ρ') (ModuleCat.{u} Λ)
    have hη : IsIso (Ψ.sheafFiber.map (η L)) := inferInstance
    rw [show Ψ.presheafFiber.map (ε (S2P (ETop H' X ρ') (ModuleCat.{u} Λ))) =
      (Ψ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).inv.app _ ≫ Ψ.sheafFiber.map (η L)
      from Ψ.presheafFiber.map_comp _ _]; exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance hη
  isIso_restrict_of_whisker Λ ρ φ (ε (equivSheafRestrict ρ φ _)) _ _ _
    (equivPushforward_ε_hom Λ (restrictActionFunctor ρ φ)) (fun _ ↦ hεPt _) hεPt

theorem isIso_μ_equivSheafRestrict_mod (F G : EquivModSheaf H₂ X ρ Λ) :
    let : (equivSheafRestrict ρ φ (ModuleCat.{u} Λ)).LaxMonoidal :=
      equivPushforwardLaxMonoidal Λ (restrictActionFunctor ρ φ)
    IsIso (μ (equivSheafRestrict ρ φ (ModuleCat.{u} Λ)) F G) :=
  let : (equivSheafRestrict ρ φ _).LaxMonoidal := equivPushforwardLaxMonoidal Λ _
  have hμPt {H' : Type u} [Group H'] {ρ' : H' →* Aut X} (Ψ : GrothendieckTopology.Point.{u}
      (ETop H' X ρ')) (A B : ModSh H' X ρ' Λ) : IsIso (Ψ.presheafFiber.map (μ (S2P (ETop H' X ρ')
      (ModuleCat.{u} Λ)) A B)) := by
    let J := ETop H' X ρ'; let M := ModuleCat.{u} Λ; let adj := sheafificationAdjunction J M
    let L := presheafToSheaf J M; let d := δ L A.obj B.obj ≫ (adj.counit.app A ⊗ₘ adj.counit.app B)
    have hδ : IsIso (Ψ.sheafFiber.map d) := inferInstance
    rw [show Ψ.presheafFiber.map (μ (S2P J M) A B) = (Ψ.presheafToSheafCompSheafFiberIso M).inv.app
      (A.obj ⊗ B.obj) ≫ Ψ.sheafFiber.map d from Ψ.presheafFiber.map_comp _ _]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance hδ
  isIso_restrict_of_whisker Λ ρ φ (μ (equivSheafRestrict ρ φ _) F G) (F.obj ⊗ G.obj) _ _
    (equivPushforward_μ_hom Λ (restrictActionFunctor ρ φ) F G) (fun _ ↦ hμPt _ _ _) (hμPt · F G)

instance monoidalEquivSheafRestrictMod : (equivSheafRestrict ρ φ (ModuleCat.{u} Λ)).Monoidal :=
  let : (equivSheafRestrict ρ φ _).LaxMonoidal := equivPushforwardLaxMonoidal Λ _
  have := isIso_ε_equivSheafRestrict_mod Λ ρ φ; have := isIso_μ_equivSheafRestrict_mod Λ ρ φ
  Functor.Monoidal.ofLaxMonoidal (equivSheafRestrict ρ φ (ModuleCat.{u} Λ))
end RestrictMod
section EquivPullbackMod
variable {H : Type u} [Group H] {X Y : Scheme.{u}} {ρX : H →* Aut X} {ρY : H →* Aut Y}
  (f : X ⟶ Y) (hρ : ∀ h : H, (ρX h).asIso.hom ≫ f = f ≫ (ρY h).asIso.hom)
instance laxMonoidalEquivBaseChangeSheafPushforwardMod : ((equivBaseChangeFunctor f
    hρ).sheafPushforwardContinuous (ModuleCat.{u} Λ) (equivEtaleTopology H Y ρY) (equivEtaleTopology
    H X ρX)).LaxMonoidal := equivPushforwardLaxMonoidal Λ (equivBaseChangeFunctor f hρ)

instance oplaxMonoidalEquivBaseChangeSheafPullbackMod : ((equivBaseChangeFunctor f
    hρ).sheafPullback (ModuleCat.{u} Λ) (equivEtaleTopology H Y ρY) (equivEtaleTopology H X
    ρX)).OplaxMonoidal := ((equivBaseChangeFunctor f hρ).sheafAdjunctionContinuous (ModuleCat.{u} Λ)
    (equivEtaleTopology H Y ρY) (equivEtaleTopology H X ρX)).leftAdjointOplaxMonoidal

instance isIso_η_equivBaseChange_sheafPullback_mod : IsIso (η ((equivBaseChangeFunctor f
    hρ).sheafPullback (ModuleCat.{u} Λ) (equivEtaleTopology H Y ρY) (equivEtaleTopology H X
    ρX))) := by
  let u := EBC f hρ; let JY := ETop H Y ρY; let JX := ETop H X ρX; let M := ModuleCat.{u} Λ
  let pb := u.sheafPullback M JY JX; let pf := u.sheafPushforwardContinuous M JY JX
  let adjM := u.sheafAdjunctionContinuous M JY JX; let adjY := sheafificationAdjunction JY M
  let adjX := sheafificationAdjunction JX M; let LY := presheafToSheaf JY M
  let LX := presheafToSheaf JX M; let mkC (C : Type (u + 1)) [Category.{u} C] : (Functor.const
    Cᵒᵖ).obj (𝟙_ M) ≅ 𝟙_ (Cᵒᵖ ⥤ M) := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
    (comp_id _).trans (id_comp _).symm; let cY := mkC (ESite H Y ρY); let cX := mkC (ESite H X ρX)
  let eC : pb.obj (LY.obj ((Functor.const _).obj (𝟙_ M))) ⟶ 𝟙_ (ModSh H X ρX Λ) :=
    u.sheafPullbackConstantSheafHom M JY JX (𝟙_ _) ≫ LX.map cX.hom ≫ η LX
  have hEq : pb.map (LY.map cY.hom ≫ η LY) ≫ η pb = eC :=
      ((adjY.comp adjM).homEquiv _ _).injective <| by
    rw [show eC = u.sheafPullbackConstantSheafHom _ JY JX _ ≫ (LX.map cX.hom ≫ η LX) from rfl,
      u.homEquiv_sheafPullbackConstantSheafHom_comp _ JY JX _ _]
    change (adjY.homEquiv _ _) ((adjM.homEquiv _ _) (pb.map (LY.map cY.hom ≫ η LY) ≫ η pb)) = _
    rw [adjM.homEquiv_naturality_left, adjM.homEquiv_unit,
      Adjunction.unit_app_unit_comp_map_η (adj := adjM), adjY.homEquiv_naturality_right,
      adjY.homEquiv_naturality_left]
    change cY.hom ≫ ε (S2P JY M) ≫ (ε pf).hom = wL u.op (adjX.homEquiv _ _ (LX.map cX.hom ≫ η LX))
    rw [equivPushforward_ε_hom Λ u, adjX.homEquiv_naturality_left]
    apply NatTrans.ext; funext _; apply ModuleCat.hom_ext; rfl
  have : IsIso (u.sheafPullbackConstantSheafHom M JY JX (𝟙_ _)) := inferInstance
  have : IsIso (pb.map (LY.map cY.hom ≫ η LY) ≫ η pb) := hEq.symm ▸ inferInstance
  exact IsIso.of_isIso_comp_left (pb.map (LY.map cY.hom ≫ η LY)) (η pb)
end EquivPullbackMod
end RestrictAndPullbackInstances
end OplaxPullbackAndRingHoms
end PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivTateRing
