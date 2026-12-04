module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.SymmetricFiltration

/-!
# Symmetric Power Euler Characteristic Recursions

This module identifies `Sym^d L ≅ L^{⊗d}` for an invertible sheaf `L` and derives the global
characteristic-free symmetric-power Euler characteristic identities for a short exact sequence
`0 → A → B → L → 0` with `B` quasicoherent and `L` invertible:

1. `symPowerInvertibleIso`: `Sym^d L ≅ L^{⊗d}` for any invertible sheaf `L` and `d : ℕ`.
2. `hasFiniteCohom_and_eulerChar_symPower_extension`:
   `χ(G ⊗ Sym^m B) = ∑_{j=0}^m χ(G ⊗ (Sym^j A ⊗ L^{⊗(m-j)}))`.
3. `hasFiniteCohom_and_eulerChar_symPower_kernel`:
   `χ(G ⊗ Sym^{n+1} A) = χ(G ⊗ Sym^{n+1} B) - χ(G ⊗ (L ⊗ Sym^n B))`.

## Main declarations

* `tensorPow`, `tensorPow_zero`, `tensorPow_succ`, `isInvertible_tensorPow`, `tensorPowAddIso`.
* `symPowerInvertibleIso`.
* `hasFiniteCohom_and_eulerChar_symPower_extension`,
  `hasFiniteCohom_and_eulerChar_symPower_kernel`.
-/

public section

namespace AlgebraicGeometry.BrillNoetherModuli.SymmetricEuler

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed
open TopologicalSpace Opposite AlgebraicGeometry Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.BrillNoetherModuli.KoszulComplex
open AlgebraicGeometry.BrillNoetherModuli.SymmetricSplitting
open AlgebraicGeometry.BrillNoetherModuli.SymmetricFiltration
open scoped BigOperators TensorProduct

universe u

noncomputable section

section SymPowerEuler

variable {X : Scheme.{u}}

private lemma epi_whiskerLeft_modules {G A B : X.Modules} (f : A ⟶ B) [Epi f] :
    Epi (G ◁ f) := by
  have : PreservesColimits (tensorLeft G) :=
    (ihom.adjunction G).leftAdjoint_preservesColimits
  exact Functor.map_epi (tensorLeft G) f

private lemma epi_whiskerRight_modules {A B G : X.Modules} (f : A ⟶ B) [Epi f] :
    Epi (f ▷ G) := by
  have : Epi (G ◁ f) := epi_whiskerLeft_modules f
  have h : f ▷ G = (β_ A G).hom ≫ (G ◁ f) ≫ (β_ G B).hom := by
    rw [← Category.assoc, ← BraidedCategory.braiding_naturality_left, Category.assoc,
      SymmetricCategory.symmetry, Category.comp_id]
  rw [h]
  exact epi_comp _ _

private lemma epi_tensorHom_modules {A B C D : X.Modules} (f : A ⟶ B) (g : C ⟶ D)
    [Epi f] [Epi g] : Epi (f ⊗ₘ g) := by
  rw [tensorHom_def]
  have : Epi (f ▷ C) := epi_whiskerRight_modules f
  have : Epi (B ◁ g) := epi_whiskerLeft_modules g
  exact epi_comp _ _

/-- Iterated tensor power `M^{⊗d}` of an `𝒪_X`-module. -/
def tensorPow (M : X.Modules) : ℕ → X.Modules
  | 0 => 𝟙_ X.Modules
  | n + 1 => tensorPow M n ⊗ M

/-- The zeroth tensor power of `M` is the structure sheaf `𝟙_ X.Modules`. -/
@[simp]
lemma tensorPow_zero (M : X.Modules) : tensorPow M 0 = 𝟙_ X.Modules := by rfl

/-- The `(n + 1)`-st tensor power of `M` is `tensorPow M n ⊗ M`. -/
@[simp]
lemma tensorPow_succ (M : X.Modules) (n : ℕ) :
    tensorPow M (n + 1) = tensorPow M n ⊗ M := by rfl

/-- Tensor powers of an invertible sheaf are invertible. -/
lemma isInvertible_tensorPow (L : InvertibleSheaf X) :
    ∀ d : ℕ, TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (tensorPow L.obj d)
  | 0 => TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_tensorUnit X
  | n + 1 => by
    let Ln : InvertibleSheaf X := ⟨tensorPow L.obj n, isInvertible_tensorPow L n⟩
    exact (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).prop_of_iso
      (InvertibleSheaf.tensorProductObjIso Ln L) (InvertibleSheaf.tensorProduct Ln L).property

/-- Canonical associativity isomorphism `M^{⊗a} ⊗ M^{⊗b} ≅ M^{⊗(a+b)}`. -/
def tensorPowAddIso (M : X.Modules) (a : ℕ) :
    ∀ b : ℕ, tensorPow M a ⊗ tensorPow M b ≅ tensorPow M (a + b)
  | 0 => ρ_ (tensorPow M a)
  | b + 1 => (α_ (tensorPow M a) (tensorPow M b) M).symm ≪≫
      (tensorPowAddIso M a b ⊗ᵢ Iso.refl M)

private def symPowE (Y : Scheme.{u}) (n : ℕ) : Y.Modules ⥤ Y.Modules :=
  _root_.SheafOfModules.symmetricPower Y.sheaf n

private def symPowOneIso (Y : Scheme.{u}) : symPowE Y 1 ≅ 𝟭 Y.Modules :=
  _root_.SheafOfModules.symmetricPowerOneIso Y.sheaf

private def symPowMulE (M : X.Modules) (a b : ℕ) :
    (symPowE X a).obj M ⊗ (symPowE X b).obj M ⟶ (symPowE X (a + b)).obj M :=
  _root_.SheafOfModules.symmetricPowerMul M a b

private lemma epi_symPowMulE (M : X.Modules) (a b : ℕ) : Epi (symPowMulE M a b) :=
  _root_.SheafOfModules.epi_symmetricPowerMul (R := X.sheaf) M a b

private lemma symPowMulE_naturality {M N : X.Modules} (f : M ⟶ N) (a b : ℕ) :
    ((symPowE X a).map f ⊗ₘ (symPowE X b).map f) ≫ symPowMulE N a b =
      symPowMulE M a b ≫ (symPowE X (a + b)).map f :=
  _root_.SheafOfModules.symmetricPowerMul_naturality f a b

private def symPowUnitIsoE (Y : Scheme.{u}) (n : ℕ) :
    (symPowE Y n).obj (𝟙_ Y.Modules) ≅ 𝟙_ Y.Modules :=
  symUnitIso n

private def restrictSymPowIsoE {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (n : ℕ) :
    restrictFunctor j ⋙ symPowE U n ≅ symPowE X n ⋙ restrictFunctor j :=
  restrictSymmetricPowerIso j n

private lemma restrictSymPowIsoE_mul {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (M : X.Modules) (a b : ℕ) :
    ((restrictSymPowIsoE j a).hom.app M ⊗ₘ (restrictSymPowIsoE j b).hom.app M) ≫
        Functor.LaxMonoidal.μ (restrictFunctor j) ((symPowE X a).obj M) ((symPowE X b).obj M) ≫
        (restrictFunctor j).map (symPowMulE M a b) =
      symPowMulE (M.restrict j) a b ≫ (restrictSymPowIsoE j (a + b)).hom.app M :=
  restrictSymmetricPowerIso_mul j M a b

/-- Positive-degree iterated tensor power `M^{⊗(n+1)}` built without `𝟙_`. -/
private def tensorPowPos (M : X.Modules) : ℕ → X.Modules
  | 0 => M
  | n + 1 => tensorPowPos M n ⊗ M

private def tensorPowSuccIsoPos (M : X.Modules) :
    ∀ n : ℕ, tensorPow M (n + 1) ≅ tensorPowPos M n
  | 0 => λ_ M
  | n + 1 => tensorPowSuccIsoPos M n ⊗ᵢ Iso.refl M

private def tensorPowPosToSym (M : X.Modules) :
    ∀ n : ℕ, tensorPowPos M n ⟶ (symPowE X (n + 1)).obj M
  | 0 => (symPowOneIso X).inv.app M
  | n + 1 =>
    (tensorPowPosToSym M n ⊗ₘ (symPowOneIso X).inv.app M) ≫ symPowMulE M (n + 1) 1

private def restrictTensorPowPosIso {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (M : X.Modules) :
    ∀ n : ℕ, tensorPowPos (M.restrict j) n ≅ (restrictFunctor j).obj (tensorPowPos M n)
  | 0 => Iso.refl _
  | n + 1 =>
    (restrictTensorPowPosIso j M n ⊗ᵢ Iso.refl (M.restrict j)) ≪≫
      @asIso _ _ _ _ (Functor.LaxMonoidal.μ (restrictFunctor j) (tensorPowPos M n) M)
        (isIso_restrictFunctor_μ j (tensorPowPos M n) M)

private lemma restrictSymPowOneIso_inv {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (M : X.Modules) :
    (restrictFunctor j).map ((symPowOneIso X).inv.app M) =
      (symPowOneIso U).inv.app (M.restrict j) ≫ (restrictSymPowIsoE j 1).hom.app M := by
  apply (cancel_mono ((restrictFunctor j).map ((symPowOneIso X).hom.app M))).1
  rw [← (restrictFunctor j).map_comp, Iso.inv_hom_id_app, (restrictFunctor j).map_id,
    Category.assoc]
  have h1 : (restrictSymPowIsoE j 1).hom.app M ≫
      (restrictFunctor j).map ((symPowOneIso X).hom.app M) =
      (symPowOneIso U).hom.app (M.restrict j) := by
    dsimp only [restrictSymPowIsoE, symPowOneIso]
    rw [restrictSymmetricPowerIso_hom_app]
    exact
      _root_.SheafOfModules.pushforwardSymmetricPowerComparison_app_comp_map_symmetricPowerOneIso
        (restrictRingCatSheafHom j) M
  rw [h1, Iso.inv_hom_id_app]
  rfl

private lemma tensorPowPosToSym_restrict {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (M : X.Modules) (n : ℕ) :
    (restrictTensorPowPosIso j M n).hom ≫
        (restrictFunctor j).map (tensorPowPosToSym M n) =
      tensorPowPosToSym (M.restrict j) n ≫
        (restrictSymPowIsoE j (n + 1)).hom.app M := by
  induction n with
  | zero =>
    dsimp only [restrictTensorPowPosIso, tensorPowPosToSym, tensorPowPos]
    rw [Iso.refl_hom, Category.id_comp]
    exact restrictSymPowOneIso_inv j M
  | succ n ih =>
    dsimp only [restrictTensorPowPosIso, tensorPowPosToSym, tensorPowPos]
    rw [Iso.trans_hom, tensorIso_hom, Iso.refl_hom, asIso_hom, (restrictFunctor j).map_comp,
      Category.assoc, ← Functor.LaxMonoidal.μ_natural_assoc (restrictFunctor j),
      tensorHom_comp_tensorHom_assoc, ih, Category.id_comp, restrictSymPowOneIso_inv j M,
      ← tensorHom_comp_tensorHom_assoc, Category.assoc, restrictSymPowIsoE_mul j M (n + 1) 1]

private lemma epi_tensorPowPosToSym (M : X.Modules) :
    ∀ n : ℕ, Epi (tensorPowPosToSym M n)
  | 0 => inferInstanceAs (Epi ((symPowOneIso X).inv.app M))
  | n + 1 => by
    have h1 : Epi (tensorPowPosToSym M n) := epi_tensorPowPosToSym M n
    have h2 : Epi ((symPowOneIso X).inv.app M) := inferInstance
    have h3 : Epi (tensorPowPosToSym M n ⊗ₘ (symPowOneIso X).inv.app M) :=
      epi_tensorHom_modules _ _
    have h4 : Epi (symPowMulE M (n + 1) 1) := epi_symPowMulE M (n + 1) 1
    dsimp only [tensorPowPosToSym, tensorPowPos]
    exact ⟨fun a b hab ↦
      h4.left_cancellation a b
        (h3.left_cancellation _ _
          ((Category.assoc _ _ _).symm.trans (hab.trans (Category.assoc _ _ _))))⟩

private def tensorPowPosUnitIso (Y : Scheme.{u}) :
    ∀ n : ℕ, tensorPowPos (𝟙_ Y.Modules) n ≅ 𝟙_ Y.Modules
  | 0 => Iso.refl _
  | n + 1 => (tensorPowPosUnitIso Y n ⊗ᵢ Iso.refl _) ≪≫ ρ_ _

private lemma symUnitIso_one_hom_eq_oneIso (Y : Scheme.{u}) :
    (symPowUnitIsoE Y 1).hom = (symPowOneIso Y).hom.app (𝟙_ Y.Modules) := by
  apply siteSymmetricPower_hom_ext (R := Y.sheaf) (n := 1)
    (M := 𝟙_ Y.Modules) (N := 𝟙_ Y.Modules)
  intro W x
  have hlhs := siteSymUnitIso_hom_val_app_unit (R := Y.sheaf) 1 W x
  have hrhs_hom : ((symPowOneIso Y).hom.app (𝟙_ Y.Modules) :
      (_root_.SheafOfModules.symmetricPower Y.sheaf 1).obj (𝟙_ Y.Modules) ⟶ 𝟙_ Y.Modules) =
      TauCeti.SheafOfModules.symmetricPowerLift (R := Y.sheaf)
        ((PresheafOfModulesOfCommRing.symmetricPowerOneIso Y.sheaf.obj).hom.app
          (𝟙_ Y.Modules).val) :=
    (_root_.SheafOfModules.symmetricPowerOneIso_hom_app (R := Y.sheaf) (𝟙_ Y.Modules)).trans
      (TauCeti.SheafOfModules.symmetricPowerLift_def (R := Y.sheaf)
        ((PresheafOfModulesOfCommRing.symmetricPowerOneIso Y.sheaf.obj).hom.app
          (𝟙_ Y.Modules).val)).symm
  have hrhs : PresheafOfModules.Hom.app' (R := Y.sheaf.obj)
      ((symPowOneIso Y).hom.app (𝟙_ Y.Modules)).val W
      (PresheafOfModules.Hom.app' (R := Y.sheaf.obj)
        (_root_.SheafOfModules.symmetricPowerUnit (R := Y.sheaf) 1 (𝟙_ Y.Modules)) W x) =
      (ModuleCat.symmetricPower.iso₁
        (ModuleCat.of (Y.sheaf.obj.obj W) (Y.sheaf.obj.obj W))).hom x :=
    (ConcreteCategory.congr_hom
      (congrArg (fun α ↦ PresheafOfModules.Hom.app' (R := Y.sheaf.obj) α.val W) hrhs_hom) _).trans
      ((siteSymmetricPowerLift_val_app_unit (R := Y.sheaf)
        (M := 𝟙_ Y.Modules) (B := 𝟙_ Y.Modules)
        ((PresheafOfModulesOfCommRing.symmetricPowerOneIso Y.sheaf.obj).hom.app
          (𝟙_ Y.Modules).val) W x).trans
        (ConcreteCategory.congr_hom
          (PresheafOfModulesOfCommRing.symmetricPowerOneIso_hom_app_app (R := Y.sheaf.obj)
            (𝟙_ Y.Modules).val W) x))
  have hval : SymmetricAlgebra.lift
      (LinearMap.id : Y.sheaf.obj.obj W →ₗ[Y.sheaf.obj.obj W] _) x.1 =
      (ModuleCat.symmetricPower.iso₁
        (ModuleCat.of (Y.sheaf.obj.obj W) (Y.sheaf.obj.obj W))).hom x := by
    have hι := ModuleCat.symmetricPower.ι_iso₁_hom_apply
      (ModuleCat.of (Y.sheaf.obj.obj W) (Y.sheaf.obj.obj W)) x
    rw [← hι, SymmetricAlgebra.lift_ι_apply, LinearMap.id_apply]
  exact hlhs.trans (hval.trans hrhs.symm)

private lemma symUnitIso_one_hom_eq (Y : Scheme.{u}) :
    (symPowOneIso Y).inv.app (𝟙_ Y.Modules) ≫ (symPowUnitIsoE Y 1).hom =
      𝟙 (𝟙_ Y.Modules) := by
  rw [symUnitIso_one_hom_eq_oneIso Y, Iso.inv_hom_id_app]
  rfl

private lemma symUnitIso_hom_mul (Y : Scheme.{u}) (a b : ℕ) :
    symPowMulE (𝟙_ Y.Modules) a b ≫ (symPowUnitIsoE Y (a + b)).hom =
      ((symPowUnitIsoE Y a).hom ⊗ₘ (symPowUnitIsoE Y b).hom) ≫
        (ρ_ (𝟙_ Y.Modules)).hom := by
  let F := _root_.SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)
  let Sa : Y.Modules := (_root_.SheafOfModules.symmetricPower Y.sheaf a).obj (𝟙_ Y.Modules)
  let Sb : Y.Modules := (_root_.SheafOfModules.symmetricPower Y.sheaf b).obj (𝟙_ Y.Modules)
  apply siteSymmetricPower_tensor_hom_ext_tmul (R := Y.sheaf)
  intro W x y
  have hmul := ConcreteCategory.congr_hom
    (congrArg (fun α ↦ PresheafOfModules.Hom.app' (R := Y.sheaf.obj) α W)
      (_root_.SheafOfModules.symmetricPowerUnit_mul (R := Y.sheaf) (𝟙_ Y.Modules) a b))
    (x ⊗ₜ[Y.sheaf.obj.obj W] y)
  have hlhs : PresheafOfModules.Hom.app' (R := Y.sheaf.obj)
      ((_root_.SheafOfModules.symmetricPowerMul (𝟙_ Y.Modules) a b ≫
        (symUnitIso (X := Y) (a + b)).hom).val) W
      (PresheafOfModules.Hom.app' (R := Y.sheaf.obj) (Functor.LaxMonoidal.μ F Sa Sb) W
        ((PresheafOfModules.Hom.app' (R := Y.sheaf.obj)
            (_root_.SheafOfModules.symmetricPowerUnit (R := Y.sheaf) a (𝟙_ Y.Modules)) W x)
          ⊗ₜ[Y.sheaf.obj.obj W]
          (PresheafOfModules.Hom.app' (R := Y.sheaf.obj)
            (_root_.SheafOfModules.symmetricPowerUnit (R := Y.sheaf) b (𝟙_ Y.Modules)) W y))) =
      SymmetricAlgebra.lift (LinearMap.id : Y.sheaf.obj.obj W →ₗ[Y.sheaf.obj.obj W] _) x.1 *
        SymmetricAlgebra.lift (LinearMap.id : Y.sheaf.obj.obj W →ₗ[Y.sheaf.obj.obj W] _) y.1 := by
    refine (congrArg (PresheafOfModules.Hom.app' (R := Y.sheaf.obj)
        (symUnitIso (X := Y) (a + b)).hom.val W) hmul).trans ?_
    refine (siteSymUnitIso_hom_val_app_unit (R := Y.sheaf) (a + b) W _).trans ?_
    have hcoe : (((PresheafOfModulesOfCommRing.symmetricPowerMul (𝟙_ Y.Modules).val a b).app W
        (x ⊗ₜ[Y.sheaf.obj.obj W] y)).1 :
        SymmetricAlgebra (Y.sheaf.obj.obj W) (Y.sheaf.obj.obj W)) = x.1 * y.1 :=
      (congrArg Subtype.val (ConcreteCategory.congr_hom
        (PresheafOfModulesOfCommRing.symmetricPowerMul_app (𝟙_ Y.Modules).val a b W) _)).trans
        (ModuleCat.symmetricPower.coe_mul_tmul (R := Y.sheaf.obj.obj W)
          (M := ModuleCat.of (Y.sheaf.obj.obj W) (Y.sheaf.obj.obj W)) x y)
    exact (congrArg (SymmetricAlgebra.lift
        (LinearMap.id : Y.sheaf.obj.obj W →ₗ[Y.sheaf.obj.obj W] _)) hcoe).trans
      (map_mul _ x.1 y.1)
  have hnat := ConcreteCategory.congr_hom
    (congrArg (fun α : F.obj Sa ⊗ F.obj Sb ⟶ F.obj (𝟙_ Y.Modules ⊗ 𝟙_ Y.Modules) ↦
        PresheafOfModules.Hom.app' (R := Y.sheaf.obj) α W)
      (Functor.LaxMonoidal.μ_natural F (symUnitIso (X := Y) a).hom (symUnitIso (X := Y) b).hom))
    ((PresheafOfModules.Hom.app' (R := Y.sheaf.obj)
        (_root_.SheafOfModules.symmetricPowerUnit (R := Y.sheaf) a (𝟙_ Y.Modules)) W x)
      ⊗ₜ[Y.sheaf.obj.obj W]
      (PresheafOfModules.Hom.app' (R := Y.sheaf.obj)
        (_root_.SheafOfModules.symmetricPowerUnit (R := Y.sheaf) b (𝟙_ Y.Modules)) W y))
  have hρ := (Functor.LaxMonoidal.right_unitality F (𝟙_ Y.Modules)).symm
  have hε : Functor.LaxMonoidal.ε F = 𝟙 _ := TauCeti.SheafOfModules.forget_ε Y.sheaf
  have hρ' : Functor.LaxMonoidal.μ F (𝟙_ Y.Modules) (𝟙_ Y.Modules) ≫
      F.map (ρ_ (𝟙_ Y.Modules)).hom = (ρ_ (𝟙_ Y.Modules).val).hom :=
    (Category.id_comp _).symm.trans
      ((congrArg (· ≫ _) ((congrArg (F.obj (𝟙_ Y.Modules) ◁ ·) hε).trans
        (whiskerLeft_id (F.obj (𝟙_ Y.Modules)) _)).symm).trans hρ)
  let cx : Y.sheaf.obj.obj W := PresheafOfModules.Hom.app' (R := Y.sheaf.obj)
    (symUnitIso (X := Y) a).hom.val W
    (PresheafOfModules.Hom.app' (R := Y.sheaf.obj)
      (_root_.SheafOfModules.symmetricPowerUnit (R := Y.sheaf) a (𝟙_ Y.Modules)) W x)
  let cy : Y.sheaf.obj.obj W := PresheafOfModules.Hom.app' (R := Y.sheaf.obj)
    (symUnitIso (X := Y) b).hom.val W
    (PresheafOfModules.Hom.app' (R := Y.sheaf.obj)
      (_root_.SheafOfModules.symmetricPowerUnit (R := Y.sheaf) b (𝟙_ Y.Modules)) W y)
  have hcx : cx = SymmetricAlgebra.lift
      (LinearMap.id : Y.sheaf.obj.obj W →ₗ[Y.sheaf.obj.obj W] _) x.1 :=
    siteSymUnitIso_hom_val_app_unit (R := Y.sheaf) a W x
  have hcy : cy = SymmetricAlgebra.lift
      (LinearMap.id : Y.sheaf.obj.obj W →ₗ[Y.sheaf.obj.obj W] _) y.1 :=
    siteSymUnitIso_hom_val_app_unit (R := Y.sheaf) b W y
  have hrhs : PresheafOfModules.Hom.app' (R := Y.sheaf.obj)
      ((((symUnitIso (X := Y) a).hom ⊗ₘ (symUnitIso (X := Y) b).hom) ≫
        (ρ_ (𝟙_ Y.Modules)).hom).val) W
      (PresheafOfModules.Hom.app' (R := Y.sheaf.obj) (Functor.LaxMonoidal.μ F Sa Sb) W
        ((PresheafOfModules.Hom.app' (R := Y.sheaf.obj)
            (_root_.SheafOfModules.symmetricPowerUnit (R := Y.sheaf) a (𝟙_ Y.Modules)) W x)
          ⊗ₜ[Y.sheaf.obj.obj W]
          (PresheafOfModules.Hom.app' (R := Y.sheaf.obj)
            (_root_.SheafOfModules.symmetricPowerUnit (R := Y.sheaf) b (𝟙_ Y.Modules)) W y))) =
      SymmetricAlgebra.lift (LinearMap.id : Y.sheaf.obj.obj W →ₗ[Y.sheaf.obj.obj W] _) x.1 *
        SymmetricAlgebra.lift (LinearMap.id : Y.sheaf.obj.obj W →ₗ[Y.sheaf.obj.obj W] _) y.1 := by
    have hstep1 := congrArg (PresheafOfModules.Hom.app' (R := Y.sheaf.obj)
      (ρ_ (𝟙_ Y.Modules)).hom.val W) hnat.symm
    have hρapp := ConcreteCategory.congr_hom
      (congrArg (fun α : F.obj (𝟙_ Y.Modules) ⊗ F.obj (𝟙_ Y.Modules) ⟶ F.obj (𝟙_ Y.Modules) ↦
          PresheafOfModules.Hom.app' (R := Y.sheaf.obj) α W) hρ')
      (cx ⊗ₜ[Y.sheaf.obj.obj W] cy)
    have hρval : PresheafOfModules.Hom.app' (R := Y.sheaf.obj) (ρ_ (𝟙_ Y.Modules).val).hom W
        (cx ⊗ₜ[Y.sheaf.obj.obj W] cy) = cy * cx :=
      ModuleCat.MonoidalCategory.rightUnitor_hom_apply
        (M := ModuleCat.of (Y.sheaf.obj.obj W) (Y.sheaf.obj.obj W)) cx cy
    exact ((hstep1.trans hρapp).trans hρval).trans
      ((mul_comm cy cx).trans (congrArg₂ (· * ·) hcx hcy))
  exact hlhs.trans hrhs.symm

private lemma tensorPowPosToSym_unit_comp (Y : Scheme.{u}) (n : ℕ) :
    tensorPowPosToSym (𝟙_ Y.Modules) n ≫ (symPowUnitIsoE Y (n + 1)).hom =
      (tensorPowPosUnitIso Y n).hom := by
  induction n with
  | zero => exact symUnitIso_one_hom_eq Y
  | succ n ih =>
    dsimp only [tensorPowPosToSym, tensorPowPosUnitIso, tensorPowPos]
    rw [Category.assoc, symUnitIso_hom_mul Y (n + 1) 1, tensorHom_comp_tensorHom_assoc,
      ih, symUnitIso_one_hom_eq Y, Iso.trans_hom, tensorIso_hom, Iso.refl_hom]

private lemma isIso_tensorPowPosToSym_invertible (L : InvertibleSheaf X) (n : ℕ) :
    IsIso (tensorPowPosToSym L.obj n) := by
  have hepi : Epi (tensorPowPosToSym L.obj n) := epi_tensorPowPosToSym L.obj n
  have hmono : Mono (tensorPowPosToSym L.obj n) := by
    obtain ⟨ι, U, hcov, he⟩ :=
      TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_exists_isOpenCover.mp L.property
    refine (mono_iff_of_iSup_eq_top U hcov.iSup_eq_top _).2 fun x ↦ ?_
    let rF := restrictFunctor (U x).ι
    let eL : L.obj.restrict (U x).ι ≅ 𝟙_ (U x : Scheme).Modules := (he x).some.symm
    let mapPos : ∀ k : ℕ, tensorPowPos (L.obj.restrict (U x).ι) k ≅
        tensorPowPos (𝟙_ (U x : Scheme).Modules) k := by
      intro k
      induction k with
      | zero => exact eL
      | succ k ihk => exact ihk ⊗ᵢ eL
    have hnat1 : eL.hom ≫ (symPowOneIso (U x : Scheme)).inv.app (𝟙_ (U x : Scheme).Modules) =
        (symPowOneIso (U x : Scheme)).inv.app (L.obj.restrict (U x).ι) ≫
          (symPowE (U x : Scheme) 1).map eL.hom :=
      (symPowOneIso (U x : Scheme)).inv.naturality eL.hom
    have hmapPos_hom : ∀ k : ℕ, (mapPos k).hom ≫
        tensorPowPosToSym (𝟙_ (U x : Scheme).Modules) k =
        tensorPowPosToSym (L.obj.restrict (U x).ι) k ≫
          (symPowE (U x : Scheme) (k + 1)).map eL.hom := by
      intro k
      induction k with
      | zero =>
        dsimp only [mapPos, tensorPowPosToSym, tensorPowPos]
        exact hnat1
      | succ k ihk =>
        dsimp only [mapPos, tensorPowPosToSym, tensorPowPos]
        rw [tensorIso_hom, tensorHom_comp_tensorHom_assoc, ihk, hnat1,
          ← tensorHom_comp_tensorHom_assoc, symPowMulE_naturality eL.hom (k + 1) 1,
          Category.assoc]
    have hmonoUnit : Mono (tensorPowPosToSym (𝟙_ (U x : Scheme).Modules) n) := by
      have hfac := tensorPowPosToSym_unit_comp (U x : Scheme) n
      refine ⟨fun a b h ↦ (cancel_mono (tensorPowPosUnitIso (U x : Scheme) n).hom).1 ?_⟩
      rw [← hfac, ← Category.assoc, h, Category.assoc]
    have hmonoLoc : Mono (tensorPowPosToSym (L.obj.restrict (U x).ι) n) := by
      have hfac : tensorPowPosToSym (L.obj.restrict (U x).ι) n ≫
          (symPowE (U x : Scheme) (n + 1)).map eL.hom =
          (mapPos n).hom ≫ tensorPowPosToSym (𝟙_ (U x : Scheme).Modules) n :=
        (hmapPos_hom n).symm
      have hm1 : Mono ((mapPos n).hom ≫ tensorPowPosToSym (𝟙_ (U x : Scheme).Modules) n) :=
        mono_comp _ _
      refine ⟨fun a b h ↦ (cancel_mono
        ((mapPos n).hom ≫ tensorPowPosToSym (𝟙_ (U x : Scheme).Modules) n)).1 ?_⟩
      rw [← hfac, ← Category.assoc, h, Category.assoc]
    have hres : rF.map (tensorPowPosToSym L.obj n) =
        (restrictTensorPowPosIso (U x).ι L.obj n).inv ≫
          tensorPowPosToSym (L.obj.restrict (U x).ι) n ≫
          (restrictSymPowIsoE (U x).ι (n + 1)).hom.app L.obj :=
      (Iso.eq_inv_comp (restrictTensorPowPosIso (U x).ι L.obj n)).mpr
        (tensorPowPosToSym_restrict (U x).ι L.obj n)
    rw [hres]
    have hm2 : Mono (tensorPowPosToSym (L.obj.restrict (U x).ι) n ≫
        (restrictSymPowIsoE (U x).ι (n + 1)).hom.app L.obj) := mono_comp _ _
    exact mono_comp _ _
  exact isIso_of_mono_of_epi _

/-- For an invertible sheaf `L` and any `d : ℕ`, `Sym^d L ≅ L^{⊗d}`. -/
def symPowerInvertibleIso (L : InvertibleSheaf X) :
    ∀ d : ℕ, (symPow X d).obj L.obj ≅ tensorPow L.obj d
  | 0 => symPowZeroIso X L.obj
  | n + 1 =>
    have : IsIso (tensorPowPosToSym L.obj n) := isIso_tensorPowPosToSym_invertible L n
    symPowIso (n + 1) L.obj ≪≫
      (asIso (tensorPowPosToSym L.obj n)).symm ≪≫ (tensorPowSuccIsoPos L.obj n).symm

/-- **Symmetric power Euler characteristic of an extension**: for `0 → A → B → L → 0` with `B`
quasicoherent and `L` invertible,
`χ(G ⊗ Sym^m B) = ∑_{j=0}^m χ(G ⊗ (Sym^j A ⊗ L^{⊗(m-j)}))`. -/
theorem hasFiniteCohom_and_eulerChar_symPower_extension
    (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    {S : ShortComplex X.Modules} (hS : S.ShortExact) [S.X₂.IsQuasicoherent]
    (L : InvertibleSheaf X) (h3 : S.X₃ = L.obj) (G : X.Modules) (m : ℕ)
    (hfin : ∀ j ≤ m, HasFiniteCohom k X
      (G ⊗ ((symPow X j).obj S.X₁ ⊗ tensorPow L.obj (m - j)))) :
    HasFiniteCohom k X (G ⊗ (symPow X m).obj S.X₂) ∧
      eulerChar k X (G ⊗ (symPow X m).obj S.X₂) =
        ∑ j ∈ Finset.range (m + 1),
          eulerChar k X (G ⊗ ((symPow X j).obj S.X₁ ⊗ tensorPow L.obj (m - j))) := by
  have hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₃ := h3.symm ▸ L.property
  have hdesc : ∀ d ≤ m,
      HasFiniteCohom k X (G ⊗ symFiltObj S m (m - d) (Nat.sub_le m d)) ∧
        eulerChar k X (G ⊗ symFiltObj S m (m - d) (Nat.sub_le m d)) =
          ∑ i ∈ Finset.range (d + 1),
            eulerChar k X (G ⊗ ((symPow X (m - i)).obj S.X₁ ⊗
              tensorPow L.obj (m - (m - i)))) := by
    intro d
    induction d with
    | zero =>
      intro _
      have eTop : G ⊗ symFiltObj S m (m - 0) (Nat.sub_le m 0) ≅
          G ⊗ ((symPow X m).obj S.X₁ ⊗ tensorPow L.obj 0) :=
        Iso.refl G ⊗ᵢ
          (symFiltObjCongr S m (Nat.sub_zero m) (Nat.sub_le m 0) le_rfl ≪≫
            (symFiltTopIso hS hL m).symm ≪≫
            (ρ_ ((symPow X m).obj S.X₁)).symm)
      have hfm : HasFiniteCohom k X
          (G ⊗ ((symPow X m).obj S.X₁ ⊗ tensorPow L.obj (m - m))) := hfin m le_rfl
      rw [Nat.sub_self] at hfm
      refine ⟨(hasFiniteCohom_congr k eTop).mpr hfm, ?_⟩
      rw [eulerChar_congr k eTop]
      simp
    | succ d ih =>
      intro hd
      obtain ⟨hfc1, hχ1⟩ := ih (Nat.le_of_succ_le hd)
      let j := m - (d + 1)
      have hj : j + 1 ≤ m := by omega
      have hj1 : j + 1 = m - d := by omega
      have hSES := symFilt_shortExact_tensorLeft hS hL G m j hj
      have eLeft : G ⊗ symFiltObj S m (j + 1) hj ≅
          G ⊗ symFiltObj S m (m - d) (Nat.sub_le m d) :=
        Iso.refl G ⊗ᵢ symFiltObjCongr S m hj1 hj (Nat.sub_le m d)
      have hfcLeft : HasFiniteCohom k X (G ⊗ symFiltObj S m (j + 1) hj) :=
        (hasFiniteCohom_congr k eLeft).mpr hfc1
      have eRight : G ⊗ ((symPow X j).obj S.X₁ ⊗ (symPow X (m - j)).obj S.X₃) ≅
          G ⊗ ((symPow X j).obj S.X₁ ⊗ tensorPow L.obj (m - j)) :=
        Iso.refl G ⊗ᵢ
          (Iso.refl _ ⊗ᵢ (eqToIso (by rw [h3]) ≪≫ symPowerInvertibleIso L (m - j)))
      have hfcRight : HasFiniteCohom k X
          (G ⊗ ((symPow X j).obj S.X₁ ⊗ (symPow X (m - j)).obj S.X₃)) :=
        (hasFiniteCohom_congr k eRight).mpr (hfin j (Nat.le_of_succ_le hj))
      have hfcMid := hasFiniteCohom_of_shortExact_mid k hSES hfcLeft hfcRight
      refine ⟨hfcMid, ?_⟩
      have hadd := eulerChar_eq_add k hSES hfcLeft hfcMid hfcRight
      change eulerChar k X (G ⊗ symFiltObj S m j (Nat.le_of_succ_le hj)) =
        eulerChar k X (G ⊗ symFiltObj S m (j + 1) hj) +
          eulerChar k X (G ⊗ ((symPow X j).obj S.X₁ ⊗ (symPow X (m - j)).obj S.X₃)) at hadd
      rw [hadd, eulerChar_congr k eLeft, hχ1, eulerChar_congr k eRight,
        Finset.sum_range_succ (n := d + 1)]
  obtain ⟨hfc0, hχ0⟩ := hdesc m le_rfl
  have e0 : G ⊗ (symPow X m).obj S.X₂ ≅
      G ⊗ symFiltObj S m (m - m) (Nat.sub_le m m) :=
    Iso.refl G ⊗ᵢ
      ((symFiltZeroIso S m).symm ≪≫
        symFiltObjCongr S m (Nat.sub_self m).symm (Nat.zero_le m) (Nat.sub_le m m))
  refine ⟨(hasFiniteCohom_congr k e0).mpr hfc0, ?_⟩
  rw [eulerChar_congr k e0, hχ0]
  rw [← Finset.sum_range_reflect (fun j ↦ eulerChar k X
    (G ⊗ ((symPow X j).obj S.X₁ ⊗ tensorPow L.obj (m - j)))) (m + 1)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub : m + 1 - 1 - i = m - i := by omega
  rw [hsub]

/-- **Symmetric power Euler characteristic of a kernel**: for `0 → A → B → L → 0` with `B`
quasicoherent and `L` invertible,
`χ(G ⊗ Sym^{n+1} A) = χ(G ⊗ Sym^{n+1} B) - χ(G ⊗ (L ⊗ Sym^n B))`. -/
theorem hasFiniteCohom_and_eulerChar_symPower_kernel
    (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    {S : ShortComplex X.Modules} (hS : S.ShortExact) [S.X₂.IsQuasicoherent]
    (L : InvertibleSheaf X) (h3 : S.X₃ = L.obj) :
    ∀ (m : ℕ) (G : X.Modules),
      (∀ r ≤ m, HasFiniteCohom k X
        (G ⊗ ((symPow X r).obj S.X₂ ⊗ tensorPow L.obj (m - r)))) →
      HasFiniteCohom k X (G ⊗ (symPow X m).obj S.X₁) ∧
        (∀ n : ℕ, m = n + 1 →
          eulerChar k X (G ⊗ (symPow X (n + 1)).obj S.X₁) =
            eulerChar k X (G ⊗ (symPow X (n + 1)).obj S.X₂) -
              eulerChar k X (G ⊗ (L.obj ⊗ (symPow X n).obj S.X₂))) := by
  have hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₃ := h3.symm ▸ L.property
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro G hfinB
    cases m with
    | zero =>
      have h0 := hfinB 0 le_rfl
      have e0 : G ⊗ (symPow X 0).obj S.X₁ ≅
          G ⊗ ((symPow X 0).obj S.X₂ ⊗ tensorPow L.obj 0) :=
        Iso.refl G ⊗ᵢ
          (symPowZeroIso X S.X₁ ≪≫ (symPowZeroIso X S.X₂).symm ≪≫ (ρ_ _).symm)
      exact ⟨(hasFiniteCohom_congr k e0).mpr h0, fun _ h ↦ absurd h (Nat.zero_ne_add_one _)⟩
    | succ n =>
      have hfinA_lt : ∀ j ≤ n, HasFiniteCohom k X
          (G ⊗ ((symPow X j).obj S.X₁ ⊗ tensorPow L.obj (n + 1 - j))) := by
        intro j hj
        let Gj := G ⊗ tensorPow L.obj (n + 1 - j)
        have hfinGj : ∀ r ≤ j, HasFiniteCohom k X
            (Gj ⊗ ((symPow X r).obj S.X₂ ⊗ tensorPow L.obj (j - r))) := by
          intro r hr
          have hsub : (n + 1 - j) + (j - r) = n + 1 - r := by omega
          let eR : Gj ⊗ ((symPow X r).obj S.X₂ ⊗ tensorPow L.obj (j - r)) ≅
              G ⊗ ((symPow X r).obj S.X₂ ⊗ tensorPow L.obj (n + 1 - r)) :=
            α_ G (tensorPow L.obj (n + 1 - j)) _ ≪≫
              (Iso.refl G ⊗ᵢ
                ((α_ (tensorPow L.obj (n + 1 - j)) _ _).symm ≪≫
                  (β_ (tensorPow L.obj (n + 1 - j)) _ ⊗ᵢ Iso.refl _) ≪≫
                  α_ _ (tensorPow L.obj (n + 1 - j)) _ ≪≫
                  (Iso.refl _ ⊗ᵢ (tensorPowAddIso L.obj (n + 1 - j) (j - r) ≪≫
                    eqToIso (by rw [hsub])))))
          exact (hasFiniteCohom_congr k eR).mpr (hfinB r (le_trans hr (Nat.le_succ_of_le hj)))
        have hA := (ih j (Nat.lt_succ_of_le hj) Gj hfinGj).1
        let eSw : G ⊗ ((symPow X j).obj S.X₁ ⊗ tensorPow L.obj (n + 1 - j)) ≅
            Gj ⊗ (symPow X j).obj S.X₁ :=
          (Iso.refl G ⊗ᵢ β_ _ _) ≪≫ (α_ G (tensorPow L.obj (n + 1 - j)) _).symm
        exact (hasFiniteCohom_congr k eSw).mpr hA
      have hasc : ∀ (j : ℕ) (hj : j ≤ n + 1),
          HasFiniteCohom k X (G ⊗ symFiltObj S (n + 1) j hj) := by
        intro j
        induction j with
        | zero =>
          intro _
          have e0 : G ⊗ symFiltObj S (n + 1) 0 (Nat.zero_le (n + 1)) ≅
              G ⊗ ((symPow X (n + 1)).obj S.X₂ ⊗ tensorPow L.obj (n + 1 - (n + 1))) :=
            Iso.refl G ⊗ᵢ (symFiltZeroIso S (n + 1) ≪≫
              (ρ_ _).symm ≪≫ (Iso.refl _ ⊗ᵢ eqToIso (by rw [Nat.sub_self, tensorPow_zero])))
          exact (hasFiniteCohom_congr k e0).mpr (hfinB (n + 1) le_rfl)
        | succ j ihj =>
          intro hj
          have hMid := ihj (Nat.le_of_succ_le hj)
          have hSES := symFilt_shortExact_tensorLeft hS hL G (n + 1) j hj
          have eRight : G ⊗ ((symPow X j).obj S.X₁ ⊗ (symPow X (n + 1 - j)).obj S.X₃) ≅
              G ⊗ ((symPow X j).obj S.X₁ ⊗ tensorPow L.obj (n + 1 - j)) :=
            Iso.refl G ⊗ᵢ
              (Iso.refl _ ⊗ᵢ (eqToIso (by rw [h3]) ≪≫ symPowerInvertibleIso L (n + 1 - j)))
          have hRight := (hasFiniteCohom_congr k eRight).mpr
            (hfinA_lt j (Nat.le_of_succ_le_succ hj))
          exact hasFiniteCohom_of_shortExact_left k hSES hMid hRight
      have hfinTop : HasFiniteCohom k X (G ⊗ (symPow X (n + 1)).obj S.X₁) :=
        (hasFiniteCohom_congr k (Iso.refl G ⊗ᵢ symFiltTopIso hS hL (n + 1))).mpr
          (hasc (n + 1) le_rfl)
      refine ⟨hfinTop, fun n' hn' ↦ ?_⟩
      obtain rfl : n = n' := Nat.succ.inj hn'
      have hfinAll : ∀ j ≤ n + 1, HasFiniteCohom k X
          (G ⊗ ((symPow X j).obj S.X₁ ⊗ tensorPow L.obj (n + 1 - j))) := by
        intro j hj
        by_cases hjn : j ≤ n
        · exact hfinA_lt j hjn
        · obtain rfl : j = n + 1 := by omega
          have eTop : G ⊗ ((symPow X (n + 1)).obj S.X₁ ⊗ tensorPow L.obj (n + 1 - (n + 1))) ≅
              G ⊗ (symPow X (n + 1)).obj S.X₁ :=
            Iso.refl G ⊗ᵢ
              ((Iso.refl _ ⊗ᵢ eqToIso (by rw [Nat.sub_self, tensorPow_zero])) ≪≫ ρ_ _)
          exact (hasFiniteCohom_congr k eTop).mpr hfinTop
      have hfinAllL : ∀ j ≤ n, HasFiniteCohom k X
          ((G ⊗ L.obj) ⊗ ((symPow X j).obj S.X₁ ⊗ tensorPow L.obj (n - j))) := by
        intro j hj
        have hsub : n - j + 1 = n + 1 - j := by omega
        let eL : (G ⊗ L.obj) ⊗ ((symPow X j).obj S.X₁ ⊗ tensorPow L.obj (n - j)) ≅
            G ⊗ ((symPow X j).obj S.X₁ ⊗ tensorPow L.obj (n + 1 - j)) :=
          α_ G L.obj _ ≪≫
            (Iso.refl G ⊗ᵢ
              ((α_ L.obj _ _).symm ≪≫ (β_ L.obj _ ⊗ᵢ Iso.refl _) ≪≫
                α_ _ L.obj _ ≪≫
                (Iso.refl _ ⊗ᵢ (β_ L.obj _ ≪≫ eqToIso (by rw [← hsub, tensorPow_succ])))))
        exact (hasFiniteCohom_congr k eL).mpr (hfinA_lt j hj)
      have hB1 := (hasFiniteCohom_and_eulerChar_symPower_extension k X hS L h3 G (n + 1)
        hfinAll).2
      have hBL := (hasFiniteCohom_and_eulerChar_symPower_extension k X hS L h3 (G ⊗ L.obj) n
        hfinAllL).2
      have hsum_eq : ∑ j ∈ Finset.range (n + 1),
          eulerChar k X ((G ⊗ L.obj) ⊗ ((symPow X j).obj S.X₁ ⊗ tensorPow L.obj (n - j))) =
        ∑ j ∈ Finset.range (n + 1),
          eulerChar k X (G ⊗ ((symPow X j).obj S.X₁ ⊗ tensorPow L.obj (n + 1 - j))) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub : n - j + 1 = n + 1 - j := by omega
        let eL : (G ⊗ L.obj) ⊗ ((symPow X j).obj S.X₁ ⊗ tensorPow L.obj (n - j)) ≅
            G ⊗ ((symPow X j).obj S.X₁ ⊗ tensorPow L.obj (n + 1 - j)) :=
          α_ G L.obj _ ≪≫
            (Iso.refl G ⊗ᵢ
              ((α_ L.obj _ _).symm ≪≫ (β_ L.obj _ ⊗ᵢ Iso.refl _) ≪≫
                α_ _ L.obj _ ≪≫
                (Iso.refl _ ⊗ᵢ (β_ L.obj _ ≪≫ eqToIso (by rw [← hsub, tensorPow_succ])))))
        exact eulerChar_congr k eL
      have htop_eq : eulerChar k X
          (G ⊗ ((symPow X (n + 1)).obj S.X₁ ⊗ tensorPow L.obj (n + 1 - (n + 1)))) =
          eulerChar k X (G ⊗ (symPow X (n + 1)).obj S.X₁) :=
        eulerChar_congr k (Iso.refl G ⊗ᵢ
          ((Iso.refl _ ⊗ᵢ eqToIso (by rw [Nat.sub_self, tensorPow_zero])) ≪≫ ρ_ _))
      have hBL_eq : eulerChar k X (G ⊗ (L.obj ⊗ (symPow X n).obj S.X₂)) =
          eulerChar k X ((G ⊗ L.obj) ⊗ (symPow X n).obj S.X₂) :=
        eulerChar_congr k (α_ G L.obj _).symm
      rw [Finset.sum_range_succ, htop_eq] at hB1
      rw [hBL_eq, hBL, hsum_eq, hB1]
      ring

end SymPowerEuler

end

end AlgebraicGeometry.BrillNoetherModuli.SymmetricEuler
