module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.LineBundleFiltration
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.SymmetricSplitting
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Mul
public import TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Quasicoherent
public import TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Restriction

/-!
# Symmetric Power Filtrations

This module builds the global characteristic-free symmetric power filtration for an extension
`0 → A → B → L → 0` with `B` quasicoherent and `L` invertible:

1. **Restriction compatibility**: `restrictSymmetricPowerIso_mul` and `symFiltPsi_restrict` show
   that `symmetricPowerMul` and `symFiltPsi` commute with restriction along open immersions.
2. **Global symmetric filtration**: `F_j = im(Sym^j A ⊗ Sym^{m-j} B ⟶ Sym^m B)` satisfies
   `F_0 ≅ Sym^m B`, `Sym^m A ≅ F_m`, and locally split short exact sequences
   `0 → F_{j+1} → F_j → Sym^j A ⊗ Sym^{m-j} L → 0` that remain short exact after tensoring on the
   left with any `𝒪_X`-module `G`.

## Main declarations

* `restrictSymmetricPowerIso_mul`, `symPow`, `symPowIso`, `symPowZeroIso`, `restrictSymPowIso`,
  `symFiltPsiMod`, `symFiltPsi_restrict`.
* `symFiltObj`, `symFiltObjCongr`, `symFiltIncl`, `symFiltIncl_comp_ι`, `symFiltInclLe`,
  `symFiltInclLe_comp_ι`, `symFiltQuot`, `factorThruImage_comp_symFiltQuot`,
  `symFiltIncl_comp_quot`.
* `symFilt_shortExact_tensorLeft`, `symFiltZeroIso`, `symFiltTopIso`.
-/

public section

namespace AlgebraicGeometry.BrillNoetherModuli.SymmetricFiltration

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed
open TopologicalSpace Opposite AlgebraicGeometry Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.BrillNoetherModuli.KoszulComplex
open AlgebraicGeometry.BrillNoetherModuli.ExteriorFiltration
open AlgebraicGeometry.BrillNoetherModuli.LineBundleFiltration
open AlgebraicGeometry.BrillNoetherModuli.SymmetricSplitting
open scoped BigOperators TensorProduct

universe u

noncomputable section

/-! ### Section 1: Restriction compatibility of symmetric multiplication and `symFiltPsi` -/

section RestrictSymFilt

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

private lemma whiskerRight_restrict_iso_comm {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    {A1 A2 B : X.Modules} {A1U A2U BU : U.Modules}
    (e1 : A1U ≅ (restrictFunctor j).obj A1) (e2 : A2U ≅ (restrictFunctor j).obj A2)
    (eB : BU ≅ (restrictFunctor j).obj B)
    (f : A1 ⟶ A2) (fU : A1U ⟶ A2U) (hnat : e1.hom ≫ (restrictFunctor j).map f = fU ≫ e2.hom) :
    (((e1 ⊗ᵢ eB) ≪≫ @asIso _ _ _ _ (Functor.LaxMonoidal.μ (restrictFunctor j) A1 B)
        (isIso_restrictFunctor_μ j A1 B)).hom) ≫ (restrictFunctor j).map (f ▷ B) =
      (fU ▷ BU) ≫ (((e2 ⊗ᵢ eB) ≪≫ @asIso _ _ _ _ (Functor.LaxMonoidal.μ (restrictFunctor j) A2 B)
        (isIso_restrictFunctor_μ j A2 B)).hom) := by
  have hten : (fU ≫ e2.hom) ⊗ₘ eB.hom = (fU ▷ BU) ≫ (e2.hom ⊗ₘ eB.hom) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  rw [Iso.trans_hom, Iso.trans_hom, tensorIso_hom, tensorIso_hom, asIso_hom, asIso_hom,
    Category.assoc, ← tensorHom_id f B,
    ← Functor.LaxMonoidal.μ_natural (restrictFunctor j) f (𝟙 B),
    (restrictFunctor j).map_id, tensorHom_comp_tensorHom_assoc, Category.comp_id, hnat, hten,
    Category.assoc]

private lemma whiskerLeft_restrict_iso_comm {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    {A B1 B2 : X.Modules} {AU B1U B2U : U.Modules}
    (eA : AU ≅ (restrictFunctor j).obj A)
    (e1 : B1U ≅ (restrictFunctor j).obj B1) (e2 : B2U ≅ (restrictFunctor j).obj B2)
    (g : B1 ⟶ B2) (gU : B1U ⟶ B2U) (hnat : e1.hom ≫ (restrictFunctor j).map g = gU ≫ e2.hom) :
    (((eA ⊗ᵢ e1) ≪≫ @asIso _ _ _ _ (Functor.LaxMonoidal.μ (restrictFunctor j) A B1)
        (isIso_restrictFunctor_μ j A B1)).hom) ≫ (restrictFunctor j).map (A ◁ g) =
      (AU ◁ gU) ≫ (((eA ⊗ᵢ e2) ≪≫ @asIso _ _ _ _ (Functor.LaxMonoidal.μ (restrictFunctor j) A B2)
        (isIso_restrictFunctor_μ j A B2)).hom) := by
  have hten : eA.hom ⊗ₘ (gU ≫ e2.hom) = (AU ◁ gU) ≫ (eA.hom ⊗ₘ e2.hom) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  rw [Iso.trans_hom, Iso.trans_hom, tensorIso_hom, tensorIso_hom, asIso_hom, asIso_hom,
    Category.assoc, ← id_tensorHom A g,
    ← Functor.LaxMonoidal.μ_natural (restrictFunctor j) (𝟙 A) g,
    (restrictFunctor j).map_id, tensorHom_comp_tensorHom_assoc, Category.comp_id, hnat, hten,
    Category.assoc]

private lemma restrictSymmetricPowerIso_hom_app_val_app_unit {U : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (n : ℕ) (M : X.Modules) (W : U.Opensᵒᵖ)
    (x : (PresheafOfModulesOfCommRing.obj (R := U.sheaf.obj) (M.restrict j).val W).symmetricPower
      n) :
    PresheafOfModules.Hom.app' (R := U.sheaf.obj)
        ((restrictSymmetricPowerIso j n).hom.app M).val W
      (PresheafOfModules.Hom.app' (R := U.sheaf.obj)
        (_root_.SheafOfModules.symmetricPowerUnit (R := U.sheaf) n (M.restrict j)) W x) =
      PresheafOfModules.Hom.app' (R := X.sheaf.obj)
        (_root_.SheafOfModules.symmetricPowerUnit (R := X.sheaf) n M)
        (j.opensFunctor.op.obj W)
        (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ
          ((ModuleCat.semilinearMapAddEquiv
            ((TauCeti.SheafOfModules.commRingCatHom (restrictRingCatSheafHom j)).app W).hom
            ((ModuleCat.restrictScalars
              ((TauCeti.SheafOfModules.commRingCatHom (restrictRingCatSheafHom j)).app W).hom).obj
              (PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) M.val
                (j.opensFunctor.op.obj W)))
            (PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) M.val
              (j.opensFunctor.op.obj W))).symm (𝟙 _)) n x) := by
  let y := TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ
    ((ModuleCat.semilinearMapAddEquiv
      ((TauCeti.SheafOfModules.commRingCatHom (restrictRingCatSheafHom j)).app W).hom
      ((ModuleCat.restrictScalars
        ((TauCeti.SheafOfModules.commRingCatHom (restrictRingCatSheafHom j)).app W).hom).obj
        (PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) M.val
          (j.opensFunctor.op.obj W)))
      (PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) M.val
        (j.opensFunctor.op.obj W))).symm (𝟙 _)) n x
  have huU := _root_.SheafOfModules.symmetricPowerUnit_app (R := U.sheaf) n (M.restrict j) W x
  have huX := (_root_.SheafOfModules.symmetricPowerUnit_app (R := X.sheaf) n M
    (j.opensFunctor.op.obj W) y).symm
  have hcmp := _root_.SheafOfModules.pushforwardSymmetricPowerComparison_app_val_app_unit
    (restrictRingCatSheafHom j) n M W x
  rw [restrictSymmetricPowerIso_hom_app]
  exact (congrArg
    (((_root_.SheafOfModules.pushforwardSymmetricPowerComparison
        (restrictRingCatSheafHom j) n).app M).val.app W) huU).trans (hcmp.trans huX)

/-- Symmetric power multiplication commutes with restriction along an open immersion. -/
lemma restrictSymmetricPowerIso_mul {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (M : X.Modules) (a b : ℕ) :
    ((restrictSymmetricPowerIso j a).hom.app M ⊗ₘ (restrictSymmetricPowerIso j b).hom.app M) ≫
        Functor.LaxMonoidal.μ (restrictFunctor j)
          ((_root_.SheafOfModules.symmetricPower X.sheaf a).obj M)
          ((_root_.SheafOfModules.symmetricPower X.sheaf b).obj M) ≫
        (restrictFunctor j).map (_root_.SheafOfModules.symmetricPowerMul M a b) =
      _root_.SheafOfModules.symmetricPowerMul (M.restrict j) a b ≫
        (restrictSymmetricPowerIso j (a + b)).hom.app M := by
  let FU := _root_.SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf U.sheaf)
  let FX := _root_.SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)
  let SaU : U.Modules := (_root_.SheafOfModules.symmetricPower U.sheaf a).obj (M.restrict j)
  let SbU : U.Modules := (_root_.SheafOfModules.symmetricPower U.sheaf b).obj (M.restrict j)
  let SaX : X.Modules := (_root_.SheafOfModules.symmetricPower X.sheaf a).obj M
  let SbX : X.Modules := (_root_.SheafOfModules.symmetricPower X.sheaf b).obj M
  apply siteSymmetricPower_tensor_hom_ext_tmul (R := U.sheaf)
  intro W x y
  let fA : SaU ⟶ (restrictFunctor j).obj SaX := (restrictSymmetricPowerIso j a).hom.app M
  let fB : SbU ⟶ (restrictFunctor j).obj SbX := (restrictSymmetricPowerIso j b).hom.app M
  let φ := restrictRingCatSheafHom j
  let σ := (ModuleCat.semilinearMapAddEquiv ((TauCeti.SheafOfModules.commRingCatHom φ).app W).hom
    ((ModuleCat.restrictScalars ((TauCeti.SheafOfModules.commRingCatHom φ).app W).hom).obj
      (PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) M.val (j.opensFunctor.op.obj W)))
    (PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) M.val
      (j.opensFunctor.op.obj W))).symm (𝟙 _)
  have ha := restrictSymmetricPowerIso_hom_app_val_app_unit j a M W x
  have hb := restrictSymmetricPowerIso_hom_app_val_app_unit j b M W y
  have hnat := ConcreteCategory.congr_hom
    (congrArg (fun α : FU.obj SaU ⊗ FU.obj SbU ⟶
        FU.obj ((restrictFunctor j).obj SaX ⊗ (restrictFunctor j).obj SbX) ↦
        PresheafOfModules.Hom.app' (R := U.sheaf.obj) α W)
      (Functor.LaxMonoidal.μ_natural FU fA fB))
    ((PresheafOfModules.Hom.app' (R := U.sheaf.obj)
        (_root_.SheafOfModules.symmetricPowerUnit (R := U.sheaf) a (M.restrict j)) W x)
      ⊗ₜ[U.sheaf.obj.obj W]
      (PresheafOfModules.Hom.app' (R := U.sheaf.obj)
        (_root_.SheafOfModules.symmetricPowerUnit (R := U.sheaf) b (M.restrict j)) W y))
  have hμ := _root_.SheafOfModules.pushforward_μ_app_tmul φ SaX SbX W
    (PresheafOfModules.Hom.app' (R := U.sheaf.obj) fA.val W
      (PresheafOfModules.Hom.app' (R := U.sheaf.obj)
        (_root_.SheafOfModules.symmetricPowerUnit (R := U.sheaf) a (M.restrict j)) W x))
    (PresheafOfModules.Hom.app' (R := U.sheaf.obj) fB.val W
      (PresheafOfModules.Hom.app' (R := U.sheaf.obj)
        (_root_.SheafOfModules.symmetricPowerUnit (R := U.sheaf) b (M.restrict j)) W y))
  have hmulX := ConcreteCategory.congr_hom
    (congrArg (fun α ↦ PresheafOfModules.Hom.app' (R := X.sheaf.obj) α (j.opensFunctor.op.obj W))
      (_root_.SheafOfModules.symmetricPowerUnit_mul (R := X.sheaf) M a b))
    ((TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ σ a x)
      ⊗ₜ[X.sheaf.obj.obj (j.opensFunctor.op.obj W)]
      (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ σ b y))
  have hmulU := ConcreteCategory.congr_hom
    (congrArg (fun α ↦ PresheafOfModules.Hom.app' (R := U.sheaf.obj) α W)
      (_root_.SheafOfModules.symmetricPowerUnit_mul (R := U.sheaf) (M.restrict j) a b))
    (x ⊗ₜ[U.sheaf.obj.obj W] y)
  have hab := restrictSymmetricPowerIso_hom_app_val_app_unit j (a + b) M W
    ((PresheafOfModulesOfCommRing.symmetricPowerMul (M.restrict j).val a b).app W
      (x ⊗ₜ[U.sheaf.obj.obj W] y))
  have hlhs : PresheafOfModules.Hom.app' (R := U.sheaf.obj)
      (((fA ⊗ₘ fB) ≫ Functor.LaxMonoidal.μ (restrictFunctor j) SaX SbX ≫
        (restrictFunctor j).map (_root_.SheafOfModules.symmetricPowerMul M a b)).val) W
      (PresheafOfModules.Hom.app' (R := U.sheaf.obj) (Functor.LaxMonoidal.μ FU SaU SbU) W
        ((PresheafOfModules.Hom.app' (R := U.sheaf.obj)
            (_root_.SheafOfModules.symmetricPowerUnit (R := U.sheaf) a (M.restrict j)) W x)
          ⊗ₜ[U.sheaf.obj.obj W]
          (PresheafOfModules.Hom.app' (R := U.sheaf.obj)
            (_root_.SheafOfModules.symmetricPowerUnit (R := U.sheaf) b (M.restrict j)) W y))) =
      PresheafOfModules.Hom.app' (R := X.sheaf.obj)
        (_root_.SheafOfModules.symmetricPowerUnit (R := X.sheaf) (a + b) M)
        (j.opensFunctor.op.obj W)
        ((PresheafOfModulesOfCommRing.symmetricPowerMul M.val a b).app (j.opensFunctor.op.obj W)
          ((TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ σ a x)
            ⊗ₜ[X.sheaf.obj.obj (j.opensFunctor.op.obj W)]
            (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ σ b y))) := by
    have hstep1 := congrArg (PresheafOfModules.Hom.app' (R := U.sheaf.obj)
      (Functor.LaxMonoidal.μ (restrictFunctor j) SaX SbX).val W) hnat.symm
    have hstep2 : PresheafOfModules.Hom.app' (R := U.sheaf.obj)
        (Functor.LaxMonoidal.μ (restrictFunctor j) SaX SbX).val W
        (PresheafOfModules.Hom.app' (R := U.sheaf.obj)
          (Functor.LaxMonoidal.μ FU ((restrictFunctor j).obj SaX) ((restrictFunctor j).obj SbX)) W
          ((PresheafOfModules.Hom.app' (R := U.sheaf.obj) fA.val W
              (PresheafOfModules.Hom.app' (R := U.sheaf.obj)
                (_root_.SheafOfModules.symmetricPowerUnit (R := U.sheaf) a (M.restrict j)) W x))
            ⊗ₜ[U.sheaf.obj.obj W]
            (PresheafOfModules.Hom.app' (R := U.sheaf.obj) fB.val W
              (PresheafOfModules.Hom.app' (R := U.sheaf.obj)
                (_root_.SheafOfModules.symmetricPowerUnit (R := U.sheaf) b (M.restrict j)) W y)))) =
        PresheafOfModules.Hom.app' (R := X.sheaf.obj) (Functor.LaxMonoidal.μ FX SaX SbX)
          (j.opensFunctor.op.obj W)
          ((PresheafOfModules.Hom.app' (R := X.sheaf.obj)
              (_root_.SheafOfModules.symmetricPowerUnit (R := X.sheaf) a M)
              (j.opensFunctor.op.obj W)
              (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ σ a x))
            ⊗ₜ[X.sheaf.obj.obj (j.opensFunctor.op.obj W)]
            (PresheafOfModules.Hom.app' (R := X.sheaf.obj)
              (_root_.SheafOfModules.symmetricPowerUnit (R := X.sheaf) b M)
              (j.opensFunctor.op.obj W)
              (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ σ b y))) :=
      hμ.trans (congrArg
        (PresheafOfModules.Hom.app' (R := X.sheaf.obj)
          (Functor.LaxMonoidal.μ FX SaX SbX) (j.opensFunctor.op.obj W))
        (congrArg₂ (· ⊗ₜ[X.sheaf.obj.obj (j.opensFunctor.op.obj W)] ·) ha hb))
    exact (congrArg (PresheafOfModules.Hom.app' (R := X.sheaf.obj)
        (_root_.SheafOfModules.symmetricPowerMul M a b).val (j.opensFunctor.op.obj W))
      (hstep1.trans hstep2)).trans hmulX
  have hrhs : PresheafOfModules.Hom.app' (R := U.sheaf.obj)
      ((_root_.SheafOfModules.symmetricPowerMul (M.restrict j) a b ≫
        (restrictSymmetricPowerIso j (a + b)).hom.app M).val) W
      (PresheafOfModules.Hom.app' (R := U.sheaf.obj) (Functor.LaxMonoidal.μ FU SaU SbU) W
        ((PresheafOfModules.Hom.app' (R := U.sheaf.obj)
            (_root_.SheafOfModules.symmetricPowerUnit (R := U.sheaf) a (M.restrict j)) W x)
          ⊗ₜ[U.sheaf.obj.obj W]
          (PresheafOfModules.Hom.app' (R := U.sheaf.obj)
            (_root_.SheafOfModules.symmetricPowerUnit (R := U.sheaf) b (M.restrict j)) W y))) =
      PresheafOfModules.Hom.app' (R := X.sheaf.obj)
        (_root_.SheafOfModules.symmetricPowerUnit (R := X.sheaf) (a + b) M)
        (j.opensFunctor.op.obj W)
        (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ σ (a + b)
          ((PresheafOfModulesOfCommRing.symmetricPowerMul (M.restrict j).val a b).app W
            (x ⊗ₜ[U.sheaf.obj.obj W] y))) :=
    (congrArg (PresheafOfModules.Hom.app' (R := U.sheaf.obj)
      ((restrictSymmetricPowerIso j (a + b)).hom.app M).val W) hmulU).trans hab
  refine hlhs.trans (Eq.trans (congrArg (PresheafOfModules.Hom.app' (R := X.sheaf.obj)
      (_root_.SheafOfModules.symmetricPowerUnit (R := X.sheaf) (a + b) M)
      (j.opensFunctor.op.obj W)) (Subtype.ext ?_)) hrhs.symm)
  have h1 : (((PresheafOfModulesOfCommRing.symmetricPowerMul M.val a b).app
      (j.opensFunctor.op.obj W)
      ((TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ σ a x)
        ⊗ₜ[X.sheaf.obj.obj (j.opensFunctor.op.obj W)]
        (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ σ b y))).1 :
      SymmetricAlgebra (X.sheaf.obj.obj (j.opensFunctor.op.obj W))
        (PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) M.val (j.opensFunctor.op.obj W))) =
      SymmetricAlgebra.mapₛₗ σ x.1 * SymmetricAlgebra.mapₛₗ σ y.1 := by
    refine (congrArg Subtype.val (ConcreteCategory.congr_hom
      (PresheafOfModulesOfCommRing.symmetricPowerMul_app M.val a b (j.opensFunctor.op.obj W))
      _)).trans ?_
    exact (ModuleCat.symmetricPower.coe_mul_tmul (R := X.sheaf.obj.obj (j.opensFunctor.op.obj W))
        (M := PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) M.val (j.opensFunctor.op.obj W))
        _ _).trans
      (congrArg₂ (· * ·)
        (TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleMapₛₗ_apply σ a x)
        (TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleMapₛₗ_apply σ b y))
  have h2 : ((TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ σ (a + b)
      ((PresheafOfModulesOfCommRing.symmetricPowerMul (M.restrict j).val a b).app W
        (x ⊗ₜ[U.sheaf.obj.obj W] y))).1 :
      SymmetricAlgebra (X.sheaf.obj.obj (j.opensFunctor.op.obj W))
        (PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) M.val (j.opensFunctor.op.obj W))) =
      SymmetricAlgebra.mapₛₗ σ (x.1 * y.1) := by
    refine (TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleMapₛₗ_apply σ (a + b) _).trans ?_
    refine congrArg (SymmetricAlgebra.mapₛₗ σ) ?_
    refine (congrArg Subtype.val (ConcreteCategory.congr_hom
      (PresheafOfModulesOfCommRing.symmetricPowerMul_app (M.restrict j).val a b W) _)).trans ?_
    exact ModuleCat.symmetricPower.coe_mul_tmul (R := U.sheaf.obj.obj W)
      (M := PresheafOfModulesOfCommRing.obj (R := U.sheaf.obj) (M.restrict j).val W) x y
  exact h1.trans ((map_mul (SymmetricAlgebra.mapₛₗ σ) x.1 y.1).symm.trans h2.symm)

private lemma restrictSymmetricPowerIso_eqToHom {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (M : X.Modules) {k l : ℕ} (h : k = l) :
    (restrictSymmetricPowerIso j k).hom.app M ≫
        (restrictFunctor j).map
          (eqToHom (congrArg (fun n ↦
            ((_root_.SheafOfModules.symmetricPower X.sheaf n).obj M : X.Modules)) h)) =
      eqToHom (congrArg (fun n ↦
          ((_root_.SheafOfModules.symmetricPower U.sheaf n).obj (M.restrict j) : U.Modules)) h) ≫
        (restrictSymmetricPowerIso j l).hom.app M := by
  subst h
  dsimp only [eqToHom_refl]
  exact (congrArg ((restrictSymmetricPowerIso j k).hom.app M ≫ ·)
      ((restrictFunctor j).map_id _)).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The `n`-th symmetric power functor typed natively on `X.Modules`. -/
def symPow (X : Scheme.{u}) (n : ℕ) : X.Modules ⥤ X.Modules :=
  _root_.SheafOfModules.symmetricPower X.sheaf n

/-- Canonical isomorphism `(symPow X n).obj M ≅ (symmetricPower X.sheaf n).obj M`. -/
def symPowIso (n : ℕ) (M : X.Modules) :
    (symPow X n).obj M ≅ (_root_.SheafOfModules.symmetricPower X.sheaf n).obj M :=
  Iso.refl _

private def symPowMul (M : X.Modules) (a b : ℕ) :
    (symPow X a).obj M ⊗ (symPow X b).obj M ⟶ (symPow X (a + b)).obj M :=
  _root_.SheafOfModules.symmetricPowerMul M a b

/-- Canonical isomorphism `Sym^0 M ≅ 𝒪_X` typed natively in `X.Modules`. -/
def symPowZeroIso (X : Scheme.{u}) (M : X.Modules) :
    (symPow X 0).obj M ≅ 𝟙_ X.Modules :=
  (_root_.SheafOfModules.symmetricPowerZeroIso X.sheaf).app M

/-- Restriction commutes with `symPow` along open immersions. -/
def restrictSymPowIso {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (n : ℕ) :
    restrictFunctor j ⋙ symPow U n ≅ symPow X n ⋙ restrictFunctor j :=
  restrictSymmetricPowerIso j n

private def symPowUnitIso (X : Scheme.{u}) (n : ℕ) :
    (symPow X n).obj (𝟙_ X.Modules) ≅ 𝟙_ X.Modules :=
  symUnitIso n

private def sheafSymProjMod {S : ShortComplex X.Modules} (sp : ShortComplex.Splitting S)
    (e : S.X₃ ≅ 𝟙_ X.Modules) (m j : ℕ) (hj : j ≤ m) :
    (symPow X m).obj S.X₂ ⟶ (symPow X j).obj S.X₁ :=
  sheafSymProj sp e m j hj

private def sheafSymInclMod {S : ShortComplex X.Modules} (sp : ShortComplex.Splitting S)
    (e : S.X₃ ≅ 𝟙_ X.Modules) (m j : ℕ) (hj : j ≤ m) :
    (symPow X j).obj S.X₁ ⟶ (symPow X m).obj S.X₂ :=
  sheafSymIncl sp e m j hj

private def symTrivIsoMod {S : ShortComplex X.Modules} (e : S.X₃ ≅ 𝟙_ X.Modules) (m j : ℕ) :
    (symPow X j).obj S.X₁ ⊗ (symPow X (m - j)).obj S.X₃ ≅ (symPow X j).obj S.X₁ :=
  symTrivIso e m j

private lemma sheafSymInclMod_comp_proj {S : ShortComplex X.Modules}
    (sp : ShortComplex.Splitting S) (e : S.X₃ ≅ 𝟙_ X.Modules) {m i j : ℕ}
    (hi : i ≤ m) (hj : j ≤ m) :
    sheafSymInclMod sp e m j hj ≫ sheafSymProjMod sp e m i hi =
      if h : i = j then eqToHom (by subst h; rfl) else 0 :=
  sheafSymIncl_comp_proj sp e hi hj

private lemma sum_sheafSymProjMod_comp_incl {S : ShortComplex X.Modules}
    (sp : ShortComplex.Splitting S) (e : S.X₃ ≅ 𝟙_ X.Modules) (m : ℕ) :
    ∑ j : Fin (m + 1),
        sheafSymProjMod sp e m j (Nat.le_of_lt_succ j.2) ≫
          sheafSymInclMod sp e m j (Nat.le_of_lt_succ j.2) =
      𝟙 ((symPow X m).obj S.X₂) :=
  sum_sheafSymProj_comp_incl sp e m

/-- `symFiltPsi` typed explicitly as a morphism in `X.Modules`. -/
def symFiltPsiMod (S : ShortComplex X.Modules) (m k : ℕ) (hk : k ≤ m) :
    (symPow X k).obj S.X₁ ⊗ (symPow X (m - k)).obj S.X₂ ⟶ (symPow X m).obj S.X₂ :=
  symFiltPsi S m k hk

private lemma symFiltPsiMod_eq (S : ShortComplex X.Modules) (m k : ℕ) (hk : k ≤ m) :
    symFiltPsiMod S m k hk =
      (((symPow X k).map S.f) ▷ (symPow X (m - k)).obj S.X₂) ≫
        symPowMul S.X₂ k (m - k) ≫
        eqToHom (congrArg (fun n ↦ (symPow X n).obj S.X₂) (Nat.add_sub_cancel' hk)) :=
  rfl

private lemma symFiltPsiMod_comp_proj_lt {S : ShortComplex X.Modules}
    (sp : ShortComplex.Splitting S) (e : S.X₃ ≅ 𝟙_ X.Modules)
    {m i j : ℕ} (hi : i < j) (hj : j ≤ m) :
    symFiltPsiMod S m j hj ≫ sheafSymProjMod sp e m i (le_of_lt (lt_of_lt_of_le hi hj)) = 0 :=
  symFiltPsi_comp_sheafSymProj_lt sp e hi hj

private lemma symFiltPsiMod_comp_proj_eq {S : ShortComplex X.Modules}
    (sp : ShortComplex.Splitting S) (e : S.X₃ ≅ 𝟙_ X.Modules) {m j : ℕ} (hj : j ≤ m) :
    symFiltPsiMod S m j hj ≫ sheafSymProjMod sp e m j hj =
      (((symPow X j).obj S.X₁) ◁ (symPow X (m - j)).map S.g) ≫ (symTrivIsoMod e m j).hom :=
  symFiltPsi_comp_sheafSymProj_eq sp e hj

private lemma sheafSymInclMod_factors_through_psi {S : ShortComplex X.Modules}
    (sp : ShortComplex.Splitting S) (e : S.X₃ ≅ 𝟙_ X.Modules) {m j : ℕ} (hj : j ≤ m) :
    let s : 𝟙_ X.Modules ⟶ S.X₂ := e.inv ≫ sp.s
    let sPow : 𝟙_ X.Modules ⟶ (symPow X (m - j)).obj S.X₂ :=
      (symPowUnitIso X (m - j)).inv ≫ (symPow X (m - j)).map s
    sheafSymInclMod sp e m j hj =
      (ρ_ ((symPow X j).obj S.X₁)).inv ≫ (((symPow X j).obj S.X₁) ◁ sPow) ≫
        symFiltPsiMod S m j hj :=
  sheafSymIncl_factors_through_psi sp e hj

/-- `symFiltPsiMod` commutes with restriction along an open immersion. -/
lemma symFiltPsi_restrict {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (S : ShortComplex X.Modules) (m k : ℕ) (hk : k ≤ m) :
    let AkX := (symPow X k).obj S.X₁
    let BdX := (symPow X (m - k)).obj S.X₂
    let AkU := (symPow U k).obj ((restrictFunctor j).obj S.X₁)
    let BdU := (symPow U (m - k)).obj ((restrictFunctor j).obj S.X₂)
    let eDom : AkU ⊗ BdU ≅ (restrictFunctor j).obj (AkX ⊗ BdX) :=
      ((restrictSymPowIso j k).app S.X₁ ⊗ᵢ (restrictSymPowIso j (m - k)).app S.X₂) ≪≫
        @asIso _ _ _ _ (Functor.LaxMonoidal.μ (restrictFunctor j) AkX BdX)
          (isIso_restrictFunctor_μ j AkX BdX)
    eDom.hom ≫ (restrictFunctor j).map (symFiltPsiMod S m k hk) =
      symFiltPsiMod (S.map (restrictFunctor j)) m k hk ≫
        (restrictSymPowIso j m).hom.app S.X₂ := by
  intro AkX BdX AkU BdU eDom
  let rF := restrictFunctor j
  let BkX := (symPow X k).obj S.X₂
  let BmX := (symPow X m).obj S.X₂
  let BsumX := (symPow X (k + (m - k))).obj S.X₂
  let BkU := (symPow U k).obj (rF.obj S.X₂)
  let BmU := (symPow U m).obj (rF.obj S.X₂)
  let BsumU := (symPow U (k + (m - k))).obj (rF.obj S.X₂)
  let fkX : AkX ⟶ BkX := (symPow X k).map S.f
  let fkU : AkU ⟶ BkU := (symPow U k).map (rF.map S.f)
  let mulX : BkX ⊗ BdX ⟶ BsumX := symPowMul S.X₂ k (m - k)
  let mulU : BkU ⊗ BdU ⟶ BsumU := symPowMul (rF.obj S.X₂) k (m - k)
  let eqX : BsumX ⟶ BmX :=
    eqToHom (congrArg (fun n ↦ (symPow X n).obj S.X₂) (Nat.add_sub_cancel' hk))
  let eqU : BsumU ⟶ BmU :=
    eqToHom (congrArg (fun n ↦ (symPow U n).obj (rF.obj S.X₂)) (Nat.add_sub_cancel' hk))
  let eAk : AkU ≅ rF.obj AkX := (restrictSymPowIso j k).app S.X₁
  let eBk : BkU ≅ rF.obj BkX := (restrictSymPowIso j k).app S.X₂
  let eBd : BdU ≅ rF.obj BdX := (restrictSymPowIso j (m - k)).app S.X₂
  let eBsum : BsumU ≅ rF.obj BsumX := (restrictSymPowIso j (k + (m - k))).app S.X₂
  let eBm : BmU ≅ rF.obj BmX := (restrictSymPowIso j m).app S.X₂
  let eB : BkU ⊗ BdU ≅ rF.obj (BkX ⊗ BdX) :=
    (eBk ⊗ᵢ eBd) ≪≫ @asIso _ _ _ _ (Functor.LaxMonoidal.μ rF BkX BdX)
      (isIso_restrictFunctor_μ j BkX BdX)
  have hnat : eAk.hom ≫ rF.map fkX = fkU ≫ eBk.hom :=
    ((restrictSymPowIso j k).hom.naturality S.f).symm
  have h1 : rF.map (symFiltPsiMod S m k hk) =
      rF.map (fkX ▷ BdX) ≫ rF.map mulX ≫ rF.map eqX := by
    rw [symFiltPsiMod_eq S m k hk, rF.map_comp, rF.map_comp]
  have h2 : eDom.hom ≫ rF.map (fkX ▷ BdX) = (fkU ▷ BdU) ≫ eB.hom :=
    whiskerRight_restrict_iso_comm j eAk eBk eBd fkX fkU hnat
  have h3 : eB.hom ≫ rF.map mulX = mulU ≫ eBsum.hom :=
    restrictSymmetricPowerIso_mul j S.X₂ k (m - k)
  have h4 : eBsum.hom ≫ rF.map eqX = eqU ≫ eBm.hom :=
    restrictSymmetricPowerIso_eqToHom j S.X₂ (Nat.add_sub_cancel' hk)
  have h5 : (fkU ▷ BdU) ≫ mulU ≫ eqU = symFiltPsiMod (S.map rF) m k hk :=
    (symFiltPsiMod_eq (S.map rF) m k hk).symm
  rw [h1, ← Category.assoc, h2, Category.assoc, ← Category.assoc eB.hom, h3, Category.assoc,
    h4, ← Category.assoc mulU, ← Category.assoc (fkU ▷ BdU), h5]
  rfl

end RestrictSymFilt

/-! ### Section 2: Global symmetric power filtration and locally split short exact sequences -/

section SymFiltrationSES

variable {X : Scheme.{u}}

/-- The `j`-th filtration subsheaf `F_j = im(Sym^j A ⊗ Sym^{m-j} B ⟶ Sym^m B)` of `Sym^m B`. -/
abbrev symFiltObj (S : ShortComplex X.Modules) (m j : ℕ) (hj : j ≤ m) : X.Modules :=
  image (symFiltPsiMod S m j hj)

/-- Congruence isomorphism between filtration pieces at equal indices. -/
def symFiltObjCongr (S : ShortComplex X.Modules) (m : ℕ) {j₁ j₂ : ℕ} (h : j₁ = j₂)
    (h₁ : j₁ ≤ m) (h₂ : j₂ ≤ m) :
    symFiltObj S m j₁ h₁ ≅ symFiltObj S m j₂ h₂ :=
  eqToIso (by subst h; rfl)

/-- Factoring `ψ_{j+1}` after precomposition with `Sym^j A ⊗ Sym^1 A ↠ Sym^{j+1} A` through
`ψ_j`. -/
private lemma symFiltPsi_succ_fac (S : ShortComplex X.Modules) {m j : ℕ} (hj : j + 1 ≤ m) :
    let Aj := (symPow X j).obj S.X₁
    let A1 := (symPow X 1).obj S.X₁
    let Bd := (symPow X (m - (j + 1))).obj S.X₂
    let B1 := (symPow X 1).obj S.X₂
    let Bmj := (symPow X (m - j)).obj S.X₂
    let B1d := (symPow X (1 + (m - (j + 1)))).obj S.X₂
    let mulA : Aj ⊗ A1 ⟶ (symPow X (j + 1)).obj S.X₁ := symPowMul S.X₁ j 1
    let f1 : A1 ⟶ B1 := (symPow X 1).map S.f
    let mul1d : B1 ⊗ Bd ⟶ B1d := symPowMul S.X₂ 1 (m - (j + 1))
    let eq1d : B1d ⟶ Bmj :=
      eqToHom (congrArg (fun n ↦ (symPow X n).obj S.X₂) (by omega : 1 + (m - (j + 1)) = m - j))
    let step : A1 ⊗ Bd ⟶ Bmj := (f1 ▷ Bd) ≫ mul1d ≫ eq1d
    (mulA ▷ Bd) ≫ symFiltPsiMod S m (j + 1) hj =
      (α_ Aj A1 Bd).hom ≫ (Aj ◁ step) ≫ symFiltPsiMod S m j (Nat.le_of_succ_le hj) := by
  intro Aj A1 Bd B1 Bmj B1d mulA f1 mul1d eq1d step
  let Aj1 := (symPow X (j + 1)).obj S.X₁
  let Bj := (symPow X j).obj S.X₂
  let Bj1 := (symPow X (j + 1)).obj S.X₂
  let Bsum1 := (symPow X ((j + 1) + (m - (j + 1)))).obj S.X₂
  let Bsum0 := (symPow X (j + (m - j))).obj S.X₂
  let BsumA := (symPow X (j + (1 + (m - (j + 1))))).obj S.X₂
  let Bm := (symPow X m).obj S.X₂
  let fj : Aj ⟶ Bj := (symPow X j).map S.f
  let fj1 : Aj1 ⟶ Bj1 := (symPow X (j + 1)).map S.f
  let mulB_j1 : Bj ⊗ B1 ⟶ Bj1 := symPowMul S.X₂ j 1
  let mulB_1 : Bj1 ⊗ Bd ⟶ Bsum1 := symPowMul S.X₂ (j + 1) (m - (j + 1))
  let mulB_0 : Bj ⊗ Bmj ⟶ Bsum0 := symPowMul S.X₂ j (m - j)
  let mulB_A : Bj ⊗ B1d ⟶ BsumA := symPowMul S.X₂ j (1 + (m - (j + 1)))
  let eq1 : Bsum1 ⟶ Bm :=
    eqToHom (congrArg (fun n ↦ (symPow X n).obj S.X₂) (Nat.add_sub_cancel' hj))
  let eq0 : Bsum0 ⟶ Bm :=
    eqToHom (congrArg (fun n ↦ (symPow X n).obj S.X₂) (Nat.add_sub_cancel' (Nat.le_of_succ_le hj)))
  let eqAssoc : BsumA ⟶ Bsum1 :=
    eqToHom (congrArg (fun n ↦ (symPow X n).obj S.X₂) (add_assoc j 1 (m - (j + 1))).symm)
  let eqj1d : BsumA ⟶ Bsum0 :=
    eqToHom (congrArg (fun n ↦ (symPow X n).obj S.X₂)
      (congrArg (j + ·) (by omega : 1 + (m - (j + 1)) = m - j)))
  have hnatA : mulA ≫ fj1 = (fj ⊗ₘ f1) ≫ mulB_j1 :=
    (_root_.SheafOfModules.symmetricPowerMul_naturality S.f j 1).symm
  have h1 : (mulA ▷ Bd) ≫ (fj1 ▷ Bd) = ((fj ⊗ₘ f1) ▷ Bd) ≫ (mulB_j1 ▷ Bd) := by
    rw [← comp_whiskerRight, hnatA, comp_whiskerRight]
  have h2 : ((fj ⊗ₘ f1) ▷ Bd) ≫ (α_ Bj B1 Bd).hom =
      (α_ Aj A1 Bd).hom ≫ (fj ⊗ₘ (f1 ⊗ₘ 𝟙 Bd)) := by
    rw [← tensorHom_id (fj ⊗ₘ f1) Bd, associator_naturality]
  have hassoc : (mulB_j1 ▷ Bd) ≫ mulB_1 = (α_ Bj B1 Bd).hom ≫ (Bj ◁ mul1d) ≫ mulB_A ≫ eqAssoc :=
    _root_.SheafOfModules.symmetricPowerMul_assoc S.X₂ j 1 (m - (j + 1))
  have h3 : ∀ {k l : ℕ} (h : k = l),
      (Bj ◁ eqToHom (congrArg (fun n ↦ (symPow X n).obj S.X₂) h)) ≫ symPowMul S.X₂ j l =
      symPowMul S.X₂ j k ≫
        eqToHom (congrArg (fun n ↦ (symPow X n).obj S.X₂) (congrArg (j + ·) h)) := by
    intro k l h; subst h; simp
  have h3' : (Bj ◁ eq1d) ≫ mulB_0 = mulB_A ≫ eqj1d :=
    h3 (by omega : 1 + (m - (j + 1)) = m - j)
  have heq_comm : eqAssoc ≫ eq1 = eqj1d ≫ eq0 := by
    simp [eqAssoc, eq1, eqj1d, eq0]
  have hlhs : (mulA ▷ Bd) ≫ symFiltPsiMod S m (j + 1) hj =
      (α_ Aj A1 Bd).hom ≫ (fj ⊗ₘ (f1 ⊗ₘ 𝟙 Bd)) ≫ (Bj ◁ mul1d) ≫ mulB_A ≫ eqAssoc ≫ eq1 := by
    rw [symFiltPsiMod_eq S m (j + 1) hj]
    change (mulA ▷ Bd) ≫ (fj1 ▷ Bd) ≫ mulB_1 ≫ eq1 = _
    rw [← Category.assoc, h1, Category.assoc, ← Category.assoc (mulB_j1 ▷ Bd),
      hassoc, Category.assoc, ← Category.assoc ((fj ⊗ₘ f1) ▷ Bd), h2, Category.assoc,
      Category.assoc, Category.assoc]
  have hrhs : (α_ Aj A1 Bd).hom ≫ (Aj ◁ step) ≫ symFiltPsiMod S m j (Nat.le_of_succ_le hj) =
      (α_ Aj A1 Bd).hom ≫ (fj ⊗ₘ (f1 ⊗ₘ 𝟙 Bd)) ≫ (Bj ◁ mul1d) ≫ mulB_A ≫ eqj1d ≫ eq0 := by
    rw [symFiltPsiMod_eq S m j (Nat.le_of_succ_le hj)]
    change (α_ Aj A1 Bd).hom ≫ (Aj ◁ ((f1 ▷ Bd) ≫ mul1d ≫ eq1d)) ≫
        (fj ▷ Bmj) ≫ mulB_0 ≫ eq0 = _
    rw [whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc,
      ← Category.assoc (Aj ◁ eq1d), whisker_exchange, Category.assoc,
      ← Category.assoc (Bj ◁ eq1d), h3', Category.assoc,
      ← Category.assoc (Aj ◁ mul1d), whisker_exchange, Category.assoc,
      ← Category.assoc (Aj ◁ (f1 ▷ Bd)), whisker_exchange, ← tensorHom_def,
      ← tensorHom_id f1 Bd]
  rw [hlhs, hrhs, heq_comm]

private def symFiltInclSpec (S : ShortComplex X.Modules) (m j : ℕ) (hj : j + 1 ≤ m) :
    { ι : symFiltObj S m (j + 1) hj ⟶ symFiltObj S m j (Nat.le_of_succ_le hj) //
      ι ≫ image.ι (symFiltPsiMod S m j (Nat.le_of_succ_le hj)) =
        image.ι (symFiltPsiMod S m (j + 1) hj) } := by
  let ψ1 := symFiltPsiMod S m (j + 1) hj
  let ψ0 := symFiltPsiMod S m j (Nat.le_of_succ_le hj)
  let Aj := (symPow X j).obj S.X₁
  let A1 := (symPow X 1).obj S.X₁
  let Aj1 := (symPow X (j + 1)).obj S.X₁
  let Bd := (symPow X (m - (j + 1))).obj S.X₂
  let mulA : Aj ⊗ A1 ⟶ Aj1 := symPowMul S.X₁ j 1
  have hcok : image.ι ψ1 ≫ cokernel.π (image.ι ψ0) = 0 := by
    apply (cancel_epi (factorThruImage ψ1)).1
    rw [comp_zero, image.fac_assoc]
    have : Epi mulA := _root_.SheafOfModules.epi_symmetricPowerMul S.X₁ j 1
    have : Epi (mulA ▷ Bd) := epi_whiskerRight_modules mulA
    apply (cancel_epi (mulA ▷ Bd)).1
    rw [comp_zero, ← Category.assoc, symFiltPsi_succ_fac S hj, Category.assoc, Category.assoc]
    have hψ0cok : ψ0 ≫ cokernel.π (image.ι ψ0) = 0 := by
      rw [← image.fac_assoc ψ0, cokernel.condition, comp_zero]
    rw [show symFiltPsiMod S m j (Nat.le_of_succ_le hj) ≫ cokernel.π (image.ι ψ0) = 0 from hψ0cok,
      comp_zero, comp_zero]
  exact KernelFork.IsLimit.lift'
    (Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel (image.ι ψ0)))
    (image.ι ψ1) hcok

/-- Canonical filtration inclusion `F_{j+1} ⟶ F_j`. -/
def symFiltIncl (S : ShortComplex X.Modules) (m j : ℕ) (hj : j + 1 ≤ m) :
    symFiltObj S m (j + 1) hj ⟶ symFiltObj S m j (Nat.le_of_succ_le hj) :=
  (symFiltInclSpec S m j hj).1

/-- Compatibility of the step inclusion `symFiltIncl` with the image monomorphisms into
`Sym^m B`. -/
@[reassoc]
lemma symFiltIncl_comp_ι (S : ShortComplex X.Modules) (m j : ℕ) (hj : j + 1 ≤ m) :
    symFiltIncl S m j hj ≫ image.ι (symFiltPsiMod S m j (Nat.le_of_succ_le hj)) =
      image.ι (symFiltPsiMod S m (j + 1) hj) :=
  (symFiltInclSpec S m j hj).2

private def symFiltInclLeSpec (S : ShortComplex X.Modules) (m : ℕ) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ m) :
    { ι : symFiltObj S m b hb ⟶ symFiltObj S m a (le_trans hab hb) //
      ι ≫ image.ι (symFiltPsiMod S m a (le_trans hab hb)) = image.ι (symFiltPsiMod S m b hb) } := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab
    exact ⟨𝟙 _, Category.id_comp _⟩
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h; exact ⟨𝟙 _, Category.id_comp _⟩
    · have hab' : a ≤ b := by omega
      obtain ⟨ι0, hι0⟩ := ih hab' (Nat.le_of_succ_le hb)
      exact ⟨symFiltIncl S m b hb ≫ ι0, by rw [Category.assoc, hι0, symFiltIncl_comp_ι]⟩

/-- Canonical filtration inclusion `F_b ⟶ F_a` for any `a ≤ b ≤ m`. -/
def symFiltInclLe (S : ShortComplex X.Modules) (m : ℕ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m) :
    symFiltObj S m b hb ⟶ symFiltObj S m a (le_trans hab hb) :=
  (symFiltInclLeSpec S m hab hb).1

/-- Compatibility of the iterated inclusion `symFiltInclLe` with the image monomorphisms into
`Sym^m B`. -/
@[reassoc]
lemma symFiltInclLe_comp_ι (S : ShortComplex X.Modules) (m : ℕ) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ m) :
    symFiltInclLe S m hab hb ≫ image.ι (symFiltPsiMod S m a (le_trans hab hb)) =
      image.ι (symFiltPsiMod S m b hb) :=
  (symFiltInclLeSpec S m hab hb).2

private lemma kernel_symFiltPsi_comp_whiskerLeft_eq_zero {S : ShortComplex X.Modules}
    (hS : S.ShortExact) [S.X₂.IsQuasicoherent]
    (hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₃)
    (m j : ℕ) (hj : j ≤ m) :
    let Aj := (symPow X j).obj S.X₁
    let Bd := (symPow X (m - j)).obj S.X₂
    let Ld := (symPow X (m - j)).obj S.X₃
    let gd : Bd ⟶ Ld := (symPow X (m - j)).map S.g
    kernel.ι (symFiltPsiMod S m j hj) ≫ (Aj ◁ gd) = 0 := by
  intro Aj Bd Ld gd
  let ψ := symFiltPsiMod S m j hj
  let qmap : Aj ⊗ Bd ⟶ Aj ⊗ Ld := Aj ◁ gd
  choose U hU _ he hsp using exists_affineOpen_splitting hS hL
  have hcov : iSup U = ⊤ := top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hU x⟩
  refine (eq_zero_iff_of_iSup_eq_top U hcov (kernel.ι ψ ≫ qmap)).2 fun x ↦ ?_
  let rF := restrictFunctor (U x).ι
  let SU := S.map rF
  let AjU := (symPow (U x : Scheme) j).obj (rF.obj S.X₁)
  let BdU := (symPow (U x : Scheme) (m - j)).obj (rF.obj S.X₂)
  let LdU := (symPow (U x : Scheme) (m - j)).obj (rF.obj S.X₃)
  let BmU := (symPow (U x : Scheme) m).obj (rF.obj S.X₂)
  let BmX := (symPow X m).obj S.X₂
  let gdU : BdU ⟶ LdU := (symPow (U x : Scheme) (m - j)).map SU.g
  let eAj : AjU ≅ rF.obj Aj := (restrictSymPowIso (U x).ι j).app S.X₁
  let eBd : BdU ≅ rF.obj Bd := (restrictSymPowIso (U x).ι (m - j)).app S.X₂
  let eLd : LdU ≅ rF.obj Ld := (restrictSymPowIso (U x).ι (m - j)).app S.X₃
  let eB : BmU ≅ rF.obj BmX := (restrictSymPowIso (U x).ι m).app S.X₂
  let eDom : AjU ⊗ BdU ≅ rF.obj (Aj ⊗ Bd) :=
    (eAj ⊗ᵢ eBd) ≪≫ @asIso _ _ _ _ (Functor.LaxMonoidal.μ rF Aj Bd)
      (isIso_restrictFunctor_μ (U x).ι Aj Bd)
  let eQ : AjU ⊗ LdU ≅ rF.obj (Aj ⊗ Ld) :=
    (eAj ⊗ᵢ eLd) ≪≫ @asIso _ _ _ _ (Functor.LaxMonoidal.μ rF Aj Ld)
      (isIso_restrictFunctor_μ (U x).ι Aj Ld)
  let ψU : AjU ⊗ BdU ⟶ BmU := symFiltPsiMod SU m j hj
  let projU : BmU ⟶ AjU := sheafSymProjMod (hsp x).some (he x).some m j hj
  let trivU : AjU ⊗ LdU ≅ AjU := symTrivIsoMod (S := SU) (he x).some m j
  have hψU : eDom.hom ≫ rF.map ψ = ψU ≫ eB.hom :=
    symFiltPsi_restrict (U x).ι S m j hj
  have hnatg : eBd.hom ≫ rF.map gd = gdU ≫ eLd.hom :=
    ((restrictSymPowIso (U x).ι (m - j)).hom.naturality S.g).symm
  have hqU : eDom.hom ≫ rF.map qmap = (AjU ◁ gdU) ≫ eQ.hom :=
    whiskerLeft_restrict_iso_comm (U x).ι eAj eBd eLd gd gdU hnatg
  have hker0 : (rF.map (kernel.ι ψ) ≫ eDom.inv) ≫ ψU = 0 := by
    apply (cancel_mono eB.hom).1
    rw [zero_comp, Category.assoc, Category.assoc, ← hψU, Iso.inv_hom_id_assoc, ← rF.map_comp,
      kernel.condition, rF.map_zero]
  have heq : ψU ≫ projU = (AjU ◁ gdU) ≫ trivU.hom :=
    symFiltPsiMod_comp_proj_eq (hsp x).some (he x).some hj
  have htriv : (rF.map (kernel.ι ψ) ≫ eDom.inv) ≫ (AjU ◁ gdU) = 0 := by
    apply (cancel_mono trivU.hom).1
    rw [zero_comp, Category.assoc, ← heq, ← Category.assoc, hker0, zero_comp]
  rw [rF.map_comp]
  calc rF.map (kernel.ι ψ) ≫ rF.map qmap
      = (rF.map (kernel.ι ψ) ≫ eDom.inv) ≫ (eDom.hom ≫ rF.map qmap) := by
        rw [Category.assoc, Iso.inv_hom_id_assoc]
    _ = ((rF.map (kernel.ι ψ) ≫ eDom.inv) ≫ (AjU ◁ gdU)) ≫ eQ.hom := by
        simp only [hqU, Category.assoc]
    _ = 0 := by rw [htriv, zero_comp]

private def symFiltQuotSpec {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₂.IsQuasicoherent] (hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₃)
    (m j : ℕ) (hj : j ≤ m) :
    { q : symFiltObj S m j hj ⟶ (symPow X j).obj S.X₁ ⊗ (symPow X (m - j)).obj S.X₃ //
      factorThruImage (symFiltPsiMod S m j hj) ≫ q =
        (symPow X j).obj S.X₁ ◁ (symPow X (m - j)).map S.g } := by
  let ψ := symFiltPsiMod S m j hj
  have hker : IsLimit (KernelFork.ofι (kernel.ι ψ)
      (show kernel.ι ψ ≫ factorThruImage ψ = 0 by
        apply (cancel_mono (image.ι ψ)).1
        rw [Category.assoc, image.fac, kernel.condition, zero_comp])) := by
    refine KernelFork.IsLimit.ofι _ _ (fun k hk ↦ kernel.lift ψ k (by
        rw [← image.fac ψ, ← Category.assoc, hk, zero_comp]))
      (fun k hk ↦ kernel.lift_ι ψ k _)
      (fun k hk m hm ↦ (cancel_mono (kernel.ι ψ)).1 (hm.trans (kernel.lift_ι ψ k _).symm))
  have hcok : IsColimit (CokernelCofork.ofπ (factorThruImage ψ)
      (show kernel.ι ψ ≫ factorThruImage ψ = 0 by
        apply (cancel_mono (image.ι ψ)).1
        rw [Category.assoc, image.fac, kernel.condition, zero_comp])) :=
    Abelian.epiIsCokernelOfKernel _ hker
  exact CokernelCofork.IsColimit.desc' hcok _
    (kernel_symFiltPsi_comp_whiskerLeft_eq_zero hS hL m j hj)

/-- Canonical quotient map `F_j ⟶ Sym^j A ⊗ Sym^{m-j} L`. -/
def symFiltQuot {S : ShortComplex X.Modules} (hS : S.ShortExact) [S.X₂.IsQuasicoherent]
    (hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₃)
    (m j : ℕ) (hj : j ≤ m) :
    symFiltObj S m j hj ⟶ (symPow X j).obj S.X₁ ⊗ (symPow X (m - j)).obj S.X₃ :=
  (symFiltQuotSpec hS hL m j hj).1

/-- Precomposing `symFiltQuot` with `factorThruImage` recovers `Sym^j A ◁ Sym^{m-j} g`. -/
@[reassoc]
lemma factorThruImage_comp_symFiltQuot {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₂.IsQuasicoherent] (hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₃)
    (m j : ℕ) (hj : j ≤ m) :
    factorThruImage (symFiltPsiMod S m j hj) ≫ symFiltQuot hS hL m j hj =
      (symPow X j).obj S.X₁ ◁ (symPow X (m - j)).map S.g :=
  (symFiltQuotSpec hS hL m j hj).2

/-- The composition of the filtration inclusion `symFiltIncl` with `symFiltQuot` vanishes. -/
@[simp]
lemma symFiltIncl_comp_quot {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₂.IsQuasicoherent] (hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₃)
    (m j : ℕ) (hj : j + 1 ≤ m) :
    symFiltIncl S m j hj ≫ symFiltQuot hS hL m j (Nat.le_of_succ_le hj) = 0 := by
  let ψ1 := symFiltPsiMod S m (j + 1) hj
  let ψ0 := symFiltPsiMod S m j (Nat.le_of_succ_le hj)
  apply (cancel_epi (factorThruImage ψ1)).1
  rw [comp_zero]
  let Aj := (symPow X j).obj S.X₁
  let A1 := (symPow X 1).obj S.X₁
  let Aj1 := (symPow X (j + 1)).obj S.X₁
  let B1 := (symPow X 1).obj S.X₂
  let Bd := (symPow X (m - (j + 1))).obj S.X₂
  let B1d := (symPow X (1 + (m - (j + 1)))).obj S.X₂
  let Bmj := (symPow X (m - j)).obj S.X₂
  let L1 := (symPow X 1).obj S.X₃
  let Ld := (symPow X (m - (j + 1))).obj S.X₃
  let L1d := (symPow X (1 + (m - (j + 1)))).obj S.X₃
  let Lmj := (symPow X (m - j)).obj S.X₃
  let mulA : Aj ⊗ A1 ⟶ Aj1 := symPowMul S.X₁ j 1
  have : Epi mulA := _root_.SheafOfModules.epi_symmetricPowerMul S.X₁ j 1
  have : Epi (mulA ▷ Bd) := epi_whiskerRight_modules mulA
  apply (cancel_epi (mulA ▷ Bd)).1
  rw [comp_zero]
  let f1 : A1 ⟶ B1 := (symPow X 1).map S.f
  let mul1d : B1 ⊗ Bd ⟶ B1d := symPowMul S.X₂ 1 (m - (j + 1))
  let eq1d : B1d ⟶ Bmj :=
    eqToHom (congrArg (fun n ↦ (symPow X n).obj S.X₂) (by omega : 1 + (m - (j + 1)) = m - j))
  let step : A1 ⊗ Bd ⟶ Bmj := (f1 ▷ Bd) ≫ mul1d ≫ eq1d
  let g1 : B1 ⟶ L1 := (symPow X 1).map S.g
  let gd : Bd ⟶ Ld := (symPow X (m - (j + 1))).map S.g
  let g1d : B1d ⟶ L1d := (symPow X (1 + (m - (j + 1)))).map S.g
  let gmj : Bmj ⟶ Lmj := (symPow X (m - j)).map S.g
  let mulL1d : L1 ⊗ Ld ⟶ L1d := symPowMul S.X₃ 1 (m - (j + 1))
  let eqL1d : L1d ⟶ Lmj :=
    eqToHom (congrArg (fun n ↦ (symPow X n).obj S.X₃) (by omega : 1 + (m - (j + 1)) = m - j))
  have hfac : (mulA ▷ Bd) ≫ factorThruImage ψ1 ≫ symFiltIncl S m j hj =
      (α_ Aj A1 Bd).hom ≫ (Aj ◁ step) ≫ factorThruImage ψ0 := by
    apply (cancel_mono (image.ι ψ0)).1
    rw [Category.assoc, Category.assoc, symFiltIncl_comp_ι S m j hj, image.fac, Category.assoc,
      Category.assoc, image.fac]
    exact symFiltPsi_succ_fac S hj
  rw [← Category.assoc (factorThruImage ψ1), ← Category.assoc (mulA ▷ Bd), hfac,
    Category.assoc, Category.assoc, factorThruImage_comp_symFiltQuot, ← whiskerLeft_comp]
  have hzero : step ≫ gmj = 0 := by
    have heq_nat : ∀ {k l : ℕ} (h : k = l),
        eqToHom (congrArg (fun n ↦ (symPow X n).obj S.X₂) h) ≫ (symPow X l).map S.g =
          (symPow X k).map S.g ≫ eqToHom (congrArg (fun n ↦ (symPow X n).obj S.X₃) h) := by
      intro k l h; subst h; simp
    have h1zero : f1 ≫ g1 = 0 := by
      let e1 := _root_.SheafOfModules.symmetricPowerOneIso X.sheaf
      let eA : A1 ≅ S.X₁ := e1.app S.X₁
      let eB : B1 ≅ S.X₂ := e1.app S.X₂
      let eL : L1 ≅ S.X₃ := e1.app S.X₃
      have hnat : (f1 ≫ g1) ≫ eL.hom = 0 := by
        have hf : f1 ≫ eB.hom = eA.hom ≫ S.f := e1.hom.naturality S.f
        have hg : g1 ≫ eL.hom = eB.hom ≫ S.g := e1.hom.naturality S.g
        rw [Category.assoc, hg, ← Category.assoc, hf, Category.assoc, S.zero, comp_zero]
      exact (cancel_mono eL.hom).1 (hnat.trans zero_comp.symm)
    have heq' : eq1d ≫ gmj = g1d ≫ eqL1d := heq_nat (by omega : 1 + (m - (j + 1)) = m - j)
    have hmul_nat : mul1d ≫ g1d = (g1 ⊗ₘ gd) ≫ mulL1d :=
      (_root_.SheafOfModules.symmetricPowerMul_naturality S.g 1 (m - (j + 1))).symm
    dsimp only [step]
    rw [Category.assoc, Category.assoc, heq', ← Category.assoc mul1d, hmul_nat, Category.assoc,
      ← Category.assoc (f1 ▷ Bd), ← tensorHom_id f1 Bd, tensorHom_comp_tensorHom, h1zero]
    have hz : ((0 : A1 ⟶ L1) ⊗ₘ (𝟙 Bd ≫ gd)) = 0 := by
      rw [tensorHom_def]
      have hzw0 : (0 : A1 ⟶ L1) ▷ Bd = 0 :=
        @MonoidalPreadditive.zero_whiskerRight _ _ _ _
          (TauCeti.SheafOfModules.monoidalPreadditive X.sheaf) Bd _ _
      rw [hzw0, zero_comp]
    rw [hz, zero_comp]
  have hzw : (Aj ◁ (step ≫ gmj)) = 0 := by
    rw [hzero]
    exact @MonoidalPreadditive.whiskerLeft_zero _ _ _ _
      (TauCeti.SheafOfModules.monoidalPreadditive X.sheaf) Aj _ _
  rw [hzw, comp_zero]

/-- The filtration short complex `0 → F_{j+1} → F_j → Sym^j A ⊗ Sym^{m-j} L → 0`. -/
private def symFiltShortComplex {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₂.IsQuasicoherent] (hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₃)
    (m j : ℕ) (hj : j + 1 ≤ m) : ShortComplex X.Modules :=
  ShortComplex.mk (symFiltIncl S m j hj) (symFiltQuot hS hL m j (Nat.le_of_succ_le hj))
    (symFiltIncl_comp_quot hS hL m j hj)

/-- On any open where `0 → A → B → L → 0` splits with `L ≅ 𝒪_U`, the filtration short complex
`0 → F_{j+1} → F_j → Sym^j A ⊗ Sym^{m-j} L → 0` splits. -/
private lemma symFilt_locally_split {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₂.IsQuasicoherent] (hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₃)
    (m j : ℕ) (hj : j + 1 ≤ m) :
    ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U),
      Nonempty (ShortComplex.Splitting
        ((symFiltShortComplex hS hL m j hj).map (restrictFunctor U.ι))) := by
  intro x
  obtain ⟨U, hx, _, ⟨he⟩, ⟨hsp⟩⟩ := exists_affineOpen_splitting hS hL x
  refine ⟨U, hx, ?_⟩
  let rF := restrictFunctor U.ι
  let SU := S.map rF
  let BmX := (symPow X m).obj S.X₂
  let BmU := (symPow (U : Scheme) m).obj (rF.obj S.X₂)
  let eB : BmU ≅ rF.obj BmX := (restrictSymPowIso U.ι m).app S.X₂
  let ι (k : ℕ) (hk : k ≤ m) : rF.obj (symFiltObj S m k hk) ⟶ BmU :=
    rF.map (image.ι (symFiltPsiMod S m k hk)) ≫ eB.inv
  have hι_mono : ∀ (k : ℕ) (hk : k ≤ m), Mono (ι k hk) := fun k hk ↦ by
    have : Mono (rF.map (image.ι (symFiltPsiMod S m k hk))) := rF.map_mono _
    exact mono_comp _ _
  let AkX (k : ℕ) := (symPow X k).obj S.X₁
  let BmkX (k : ℕ) := (symPow X (m - k)).obj S.X₂
  let AkU (k : ℕ) := (symPow (U : Scheme) k).obj (rF.obj S.X₁)
  let BmkU (k : ℕ) := (symPow (U : Scheme) (m - k)).obj (rF.obj S.X₂)
  let eAk (k : ℕ) : AkU k ≅ rF.obj (AkX k) := (restrictSymPowIso U.ι k).app S.X₁
  let eBmk (k : ℕ) : BmkU k ≅ rF.obj (BmkX k) := (restrictSymPowIso U.ι (m - k)).app S.X₂
  let eDom (k : ℕ) : AkU k ⊗ BmkU k ≅ rF.obj (AkX k ⊗ BmkX k) :=
    (eAk k ⊗ᵢ eBmk k) ≪≫
      @asIso _ _ _ _ (Functor.LaxMonoidal.μ rF (AkX k) (BmkX k))
        (isIso_restrictFunctor_μ U.ι (AkX k) (BmkX k))
  let sU : 𝟙_ (U : Scheme).Modules ⟶ SU.X₂ := he.inv ≫ hsp.s
  let sPow (k : ℕ) : 𝟙_ (U : Scheme).Modules ⟶ BmkU k :=
    (symPowUnitIso (U : Scheme) (m - k)).inv ≫ (symPow (U : Scheme) (m - k)).map sU
  let σ (k : ℕ) (hk : k ≤ m) : AkU k ⟶ rF.obj (symFiltObj S m k hk) :=
    (ρ_ (AkU k)).inv ≫ (AkU k ◁ sPow k) ≫ (eDom k).hom ≫
      rF.map (factorThruImage (symFiltPsiMod S m k hk))
  have hpsi : ∀ (k : ℕ) (hk : k ≤ m),
      (eDom k).hom ≫ rF.map (factorThruImage (symFiltPsiMod S m k hk)) ≫ ι k hk =
        symFiltPsiMod SU m k hk := fun k hk ↦ by
    dsimp only [ι]
    rw [← Category.assoc (rF.map (factorThruImage _)), ← rF.map_comp, image.fac,
      ← Category.assoc, symFiltPsi_restrict U.ι S m k hk, Category.assoc]
    change symFiltPsiMod SU m k hk ≫ eB.hom ≫ eB.inv = symFiltPsiMod SU m k hk
    rw [eB.hom_inv_id]
    exact Category.comp_id _
  have hσ_ι : ∀ (k : ℕ) (hk : k ≤ m), σ k hk ≫ ι k hk = sheafSymInclMod hsp he m k hk := by
    intro k hk
    dsimp only [σ]
    rw [Category.assoc, Category.assoc, Category.assoc, hpsi k hk]
    exact (sheafSymInclMod_factors_through_psi hsp he hk).symm
  have hι_proj_lt : ∀ {k i : ℕ} (hi : i < k) (hk : k ≤ m),
      ι k hk ≫ sheafSymProjMod hsp he m i (le_of_lt (lt_of_lt_of_le hi hk)) = 0 := by
    intro k i hi hk
    have : Epi (rF.map (factorThruImage (symFiltPsiMod S m k hk))) := rF.map_epi _
    apply (cancel_epi ((eDom k).hom ≫ rF.map (factorThruImage (symFiltPsiMod S m k hk)))).1
    rw [comp_zero, Category.assoc, ← Category.assoc (rF.map _),
      ← Category.assoc (eDom k).hom, hpsi k hk]
    exact symFiltPsiMod_comp_proj_lt hsp he hi hk
  let LmjX := (symPow X (m - j)).obj S.X₃
  let LmjU := (symPow (U : Scheme) (m - j)).obj (rF.obj S.X₃)
  let eLmj : LmjU ≅ rF.obj LmjX := (restrictSymPowIso U.ι (m - j)).app S.X₃
  let eQ : AkU j ⊗ LmjU ≅ rF.obj (AkX j ⊗ LmjX) :=
    (eAk j ⊗ᵢ eLmj) ≪≫
      @asIso _ _ _ _ (Functor.LaxMonoidal.μ rF (AkX j) LmjX)
        (isIso_restrictFunctor_μ U.ι (AkX j) LmjX)
  let gd : BmkX j ⟶ LmjX := (symPow X (m - j)).map S.g
  let gdU : BmkU j ⟶ LmjU := (symPow (U : Scheme) (m - j)).map SU.g
  let trivJ : AkU j ⊗ LmjU ≅ AkU j := symTrivIsoMod (S := SU) he m j
  have hq_triv : rF.map (symFiltQuot hS hL m j (Nat.le_of_succ_le hj)) ≫
      eQ.inv ≫ trivJ.hom =
      ι j (Nat.le_of_succ_le hj) ≫ sheafSymProjMod hsp he m j (Nat.le_of_succ_le hj) := by
    have : Epi (rF.map (factorThruImage (symFiltPsiMod S m j (Nat.le_of_succ_le hj)))) :=
      rF.map_epi _
    apply (cancel_epi ((eDom j).hom ≫
      rF.map (factorThruImage (symFiltPsiMod S m j (Nat.le_of_succ_le hj))))).1
    have hrhs : ((eDom j).hom ≫
        rF.map (factorThruImage (symFiltPsiMod S m j (Nat.le_of_succ_le hj)))) ≫
        ι j (Nat.le_of_succ_le hj) ≫ sheafSymProjMod hsp he m j (Nat.le_of_succ_le hj) =
        (AkU j ◁ gdU) ≫ trivJ.hom := by
      rw [Category.assoc, ← Category.assoc (rF.map _),
        ← Category.assoc (eDom j).hom, hpsi j (Nat.le_of_succ_le hj)]
      exact symFiltPsiMod_comp_proj_eq hsp he (Nat.le_of_succ_le hj)
    have hnatg : (eBmk j).hom ≫ rF.map gd = gdU ≫ eLmj.hom :=
      ((restrictSymPowIso U.ι (m - j)).hom.naturality S.g).symm
    have hqU : (eDom j).hom ≫ rF.map (AkX j ◁ gd) = (AkU j ◁ gdU) ≫ eQ.hom :=
      whiskerLeft_restrict_iso_comm U.ι (eAk j) (eBmk j) eLmj gd gdU hnatg
    have hlhs : ((eDom j).hom ≫
        rF.map (factorThruImage (symFiltPsiMod S m j (Nat.le_of_succ_le hj)))) ≫
        rF.map (symFiltQuot hS hL m j (Nat.le_of_succ_le hj)) ≫
        eQ.inv ≫ trivJ.hom = (AkU j ◁ gdU) ≫ trivJ.hom := by
      rw [Category.assoc, ← Category.assoc (rF.map (factorThruImage _)), ← rF.map_comp,
        factorThruImage_comp_symFiltQuot, ← Category.assoc, ← Category.assoc, hqU,
        Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
    exact hlhs.trans hrhs.symm
  let rMap : rF.obj (symFiltObj S m j (Nat.le_of_succ_le hj)) ⟶
      rF.obj (symFiltObj S m (j + 1) hj) :=
    ∑ k : Fin (m + 1), if hk : j + 1 ≤ k.val then
      ι j (Nat.le_of_succ_le hj) ≫
        sheafSymProjMod hsp he m k (Nat.le_of_lt_succ k.2) ≫
        σ k (Nat.le_of_lt_succ k.2) ≫
        rF.map (symFiltInclLe S m hk (Nat.le_of_lt_succ k.2))
    else 0
  let sMap : rF.obj (AkX j ⊗ LmjX) ⟶ rF.obj (symFiltObj S m j (Nat.le_of_succ_le hj)) :=
    eQ.inv ≫ trivJ.hom ≫ σ j (Nat.le_of_succ_le hj)
  have hincl_ι : rF.map (symFiltIncl S m j hj) ≫ ι j (Nat.le_of_succ_le hj) = ι (j + 1) hj := by
    dsimp only [ι]
    rw [← Category.assoc, ← rF.map_comp, symFiltIncl_comp_ι]
  have hr_ι : rMap ≫ ι (j + 1) hj =
      ∑ k : Fin (m + 1), if j + 1 ≤ k.val then
        ι j (Nat.le_of_succ_le hj) ≫
          sheafSymProjMod hsp he m k (Nat.le_of_lt_succ k.2) ≫
          sheafSymInclMod hsp he m k (Nat.le_of_lt_succ k.2)
      else 0 := by
    dsimp only [rMap]
    rw [Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · have hle : rF.map (symFiltInclLe S m hk (Nat.le_of_lt_succ k.2)) ≫ ι (j + 1) hj =
          ι k (Nat.le_of_lt_succ k.2) := by
        dsimp only [ι]
        rw [← Category.assoc, ← rF.map_comp, symFiltInclLe_comp_ι]
      exact (Category.assoc (ι j (Nat.le_of_succ_le hj)) _ _).trans <|
        congrArg (ι j (Nat.le_of_succ_le hj) ≫ ·) <|
          (Category.assoc (sheafSymProjMod hsp he m k (Nat.le_of_lt_succ k.2)) _ _).trans <|
            congrArg (sheafSymProjMod hsp he m k (Nat.le_of_lt_succ k.2) ≫ ·) <|
              (Category.assoc (σ k (Nat.le_of_lt_succ k.2)) _ _).trans (by
                rw [hle, hσ_ι k (Nat.le_of_lt_succ k.2)])
    · rw [zero_comp]
  have hf_r : rF.map (symFiltIncl S m j hj) ≫ rMap = 𝟙 _ := by
    have := hι_mono (j + 1) hj
    apply (cancel_mono (ι (j + 1) hj)).1
    rw [Category.id_comp, Category.assoc, hr_ι, Preadditive.comp_sum]
    have hsum : ∑ k : Fin (m + 1),
        rF.map (symFiltIncl S m j hj) ≫
          (if j + 1 ≤ k.val then
            ι j (Nat.le_of_succ_le hj) ≫
              sheafSymProjMod hsp he m k (Nat.le_of_lt_succ k.2) ≫
              sheafSymInclMod hsp he m k (Nat.le_of_lt_succ k.2)
          else 0) =
        ∑ k : Fin (m + 1),
          ι (j + 1) hj ≫
            sheafSymProjMod hsp he m k (Nat.le_of_lt_succ k.2) ≫
            sheafSymInclMod hsp he m k (Nat.le_of_lt_succ k.2) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · rw [← Category.assoc, hincl_ι]
      · rw [comp_zero, ← Category.assoc, hι_proj_lt (by omega : k.val < j + 1) hj, zero_comp]
    rw [hsum, ← Preadditive.comp_sum, sum_sheafSymProjMod_comp_incl hsp he m]
    exact Category.comp_id _
  have hs_g : sMap ≫ rF.map (symFiltQuot hS hL m j (Nat.le_of_succ_le hj)) = 𝟙 _ := by
    let isoQ : rF.obj (AkX j ⊗ LmjX) ≅ AkU j := eQ.symm ≪≫ trivJ
    apply (cancel_mono isoQ.hom).1
    rw [Category.id_comp]
    have hσq : σ j (Nat.le_of_succ_le hj) ≫
        rF.map (symFiltQuot hS hL m j (Nat.le_of_succ_le hj)) ≫ isoQ.hom = 𝟙 _ := by
      have h1 : rF.map (symFiltQuot hS hL m j (Nat.le_of_succ_le hj)) ≫ isoQ.hom =
          ι j (Nat.le_of_succ_le hj) ≫ sheafSymProjMod hsp he m j (Nat.le_of_succ_le hj) := hq_triv
      rw [h1, ← Category.assoc, hσ_ι j (Nat.le_of_succ_le hj),
        sheafSymInclMod_comp_proj hsp he (Nat.le_of_succ_le hj) (Nat.le_of_succ_le hj)]
      simp
      rfl
    dsimp only [sMap]
    change (isoQ.hom ≫ σ j (Nat.le_of_succ_le hj)) ≫
        rF.map (symFiltQuot hS hL m j (Nat.le_of_succ_le hj)) ≫ isoQ.hom = isoQ.hom
    rw [Category.assoc, hσq, Category.comp_id]
  have hid : rMap ≫ rF.map (symFiltIncl S m j hj) +
      rF.map (symFiltQuot hS hL m j (Nat.le_of_succ_le hj)) ≫ sMap = 𝟙 _ := by
    have := hι_mono j (Nat.le_of_succ_le hj)
    apply (cancel_mono (ι j (Nat.le_of_succ_le hj))).1
    rw [Category.id_comp, Preadditive.add_comp, Category.assoc, hincl_ι, hr_ι]
    have hqs : (rF.map (symFiltQuot hS hL m j (Nat.le_of_succ_le hj)) ≫ sMap) ≫
        ι j (Nat.le_of_succ_le hj) =
        ι j (Nat.le_of_succ_le hj) ≫
          sheafSymProjMod hsp he m j (Nat.le_of_succ_le hj) ≫
          sheafSymInclMod hsp he m j (Nat.le_of_succ_le hj) := by
      dsimp only [sMap]
      rw [Category.assoc, Category.assoc, Category.assoc, hσ_ι j (Nat.le_of_succ_le hj),
        ← Category.assoc, ← Category.assoc, Category.assoc (rF.map _), hq_triv, Category.assoc]
    rw [hqs]
    let jFin : Fin (m + 1) := ⟨j, Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (Nat.le_succ_of_le hj)⟩
    have htotal : (∑ k : Fin (m + 1), if j + 1 ≤ k.val then
          ι j (Nat.le_of_succ_le hj) ≫
            sheafSymProjMod hsp he m k (Nat.le_of_lt_succ k.2) ≫
            sheafSymInclMod hsp he m k (Nat.le_of_lt_succ k.2)
        else 0) +
        ι j (Nat.le_of_succ_le hj) ≫
          sheafSymProjMod hsp he m j (Nat.le_of_succ_le hj) ≫
          sheafSymInclMod hsp he m j (Nat.le_of_succ_le hj) =
        ∑ k : Fin (m + 1),
          ι j (Nat.le_of_succ_le hj) ≫
            sheafSymProjMod hsp he m k (Nat.le_of_lt_succ k.2) ≫
            sheafSymInclMod hsp he m k (Nat.le_of_lt_succ k.2) := by
      have hsplit : ∑ k : Fin (m + 1),
          ι j (Nat.le_of_succ_le hj) ≫
            sheafSymProjMod hsp he m k (Nat.le_of_lt_succ k.2) ≫
            sheafSymInclMod hsp he m k (Nat.le_of_lt_succ k.2) =
          (∑ k : Fin (m + 1), if k ≠ jFin then
            ι j (Nat.le_of_succ_le hj) ≫
              sheafSymProjMod hsp he m k (Nat.le_of_lt_succ k.2) ≫
              sheafSymInclMod hsp he m k (Nat.le_of_lt_succ k.2)
          else 0) +
          (∑ k : Fin (m + 1), if k = jFin then
            ι j (Nat.le_of_succ_le hj) ≫
              sheafSymProjMod hsp he m k (Nat.le_of_lt_succ k.2) ≫
              sheafSymInclMod hsp he m k (Nat.le_of_lt_succ k.2)
          else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hkj : k = jFin <;> simp [hkj]
      rw [hsplit]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : j + 1 ≤ k.val
        · have hne : k ≠ jFin := fun h ↦ by
            have := congrArg Fin.val h; dsimp [jFin] at this; omega
          simp [hk, hne]
        · by_cases hkj : k = jFin
          · subst hkj; simp [jFin]
          · have hlt : k.val < j := by
              have hne : k.val ≠ j := fun h ↦ hkj (Fin.ext h)
              omega
            simp only [hk, ↓reduceIte]
            split_ifs with hne
            · rw [← Category.assoc, hι_proj_lt hlt (Nat.le_of_succ_le hj), zero_comp]
            · exact absurd hkj hne
      · rw [Finset.sum_ite_eq' Finset.univ jFin]
        simp [jFin]
    rw [htotal, ← Preadditive.comp_sum, sum_sheafSymProjMod_comp_incl hsp he m]
    exact Category.comp_id _
  exact ⟨{ r := rMap, s := sMap, f_r := hf_r, s_g := hs_g, id := hid }⟩

private lemma splitting_tensorLeft' {U : Scheme.{u}} (G : U.Modules)
    {T : ShortComplex U.Modules} (sp : ShortComplex.Splitting T) :
    Nonempty (ShortComplex.Splitting (ShortComplex.mk (G ◁ T.f) (G ◁ T.g)
      ((whiskerLeft_comp G T.f T.g).symm.trans ((congrArg (G ◁ ·) T.zero).trans
        (@MonoidalPreadditive.whiskerLeft_zero _ _ _ _
          (TauCeti.SheafOfModules.monoidalPreadditive U.sheaf) G _ _))))) :=
  ⟨{ r := G ◁ sp.r
     s := G ◁ sp.s
     f_r := (whiskerLeft_comp G T.f sp.r).symm.trans
       ((congrArg (G ◁ ·) sp.f_r).trans (whiskerLeft_id G _))
     s_g := (whiskerLeft_comp G sp.s T.g).symm.trans
       ((congrArg (G ◁ ·) sp.s_g).trans (whiskerLeft_id G _))
     id := ((congrArg₂ (· + ·) (whiskerLeft_comp G sp.r T.f).symm
       (whiskerLeft_comp G T.g sp.s).symm).trans
       ((@MonoidalPreadditive.whiskerLeft_add _ _ _ _
         (TauCeti.SheafOfModules.monoidalPreadditive U.sheaf) G _ _ _ _).symm.trans
         (congrArg (G ◁ ·) sp.id))).trans (whiskerLeft_id G _) }⟩

/-- Tensoring the symmetric filtration short exact sequence on the left with ANY `𝒪_X`-module `G`
preserves short exactness. -/
theorem symFilt_shortExact_tensorLeft {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₂.IsQuasicoherent] (hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₃)
    (G : X.Modules) (m j : ℕ) (hj : j + 1 ≤ m) :
    (ShortComplex.mk
      (G ◁ symFiltIncl S m j hj)
      (G ◁ symFiltQuot hS hL m j (Nat.le_of_succ_le hj))
      ((whiskerLeft_comp G _ _).symm.trans
        ((congrArg (G ◁ ·) (symFiltIncl_comp_quot hS hL m j hj)).trans
          (@MonoidalPreadditive.whiskerLeft_zero _ _ _ _
            (TauCeti.SheafOfModules.monoidalPreadditive X.sheaf) G _ _)))).ShortExact := by
  choose U hU hsp using symFilt_locally_split hS hL m j hj
  have hcov : iSup U = ⊤ := top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hU x⟩
  let f₁ := symFiltIncl S m j hj
  let q₁ := symFiltQuot hS hL m j (Nat.le_of_succ_le hj)
  let T : ShortComplex X.Modules := ShortComplex.mk (G ◁ f₁) (G ◁ q₁)
    ((whiskerLeft_comp G f₁ q₁).symm.trans
      ((congrArg (G ◁ ·) (symFiltIncl_comp_quot hS hL m j hj)).trans
        (@MonoidalPreadditive.whiskerLeft_zero _ _ _ _
          (TauCeti.SheafOfModules.monoidalPreadditive X.sheaf) G _ _)))
  refine (shortExact_iff_of_iSup_eq_top U hcov T).2 fun x ↦ ?_
  let rF := restrictFunctor (U x).ι
  let e (M : X.Modules) :=
    @asIso _ _ _ _ (Functor.LaxMonoidal.μ rF G M) (isIso_restrictFunctor_μ (U x).ι G M)
  have hcomm1 : (e _).hom ≫ rF.map (G ◁ f₁) = (rF.obj G ◁ rF.map f₁) ≫ (e _).hom := by
    dsimp only [e, asIso_hom]
    rw [← id_tensorHom, ← Functor.LaxMonoidal.μ_natural rF (𝟙 G) f₁, rF.map_id, id_tensorHom]
  have hcomm2 : (e _).hom ≫ rF.map (G ◁ q₁) = (rF.obj G ◁ rF.map q₁) ≫ (e _).hom := by
    dsimp only [e, asIso_hom]
    rw [← id_tensorHom, ← Functor.LaxMonoidal.μ_natural rF (𝟙 G) q₁, rF.map_id, id_tensorHom]
  have hsplG := (splitting_tensorLeft' (rF.obj G) (hsp x).some).some
  exact ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (e _) (e _) (e _) hcomm1 hcomm2) hsplG.shortExact

/-- The `0`-th filtration piece `F_0` is canonically isomorphic to `Sym^m B`. -/
def symFiltZeroIso (S : ShortComplex X.Modules) (m : ℕ) :
    symFiltObj S m 0 (Nat.zero_le m) ≅ (symPow X m).obj S.X₂ := by
  let A0 := (symPow X 0).obj S.X₁
  let B0 := (symPow X 0).obj S.X₂
  let Bm0 := (symPow X (m - 0)).obj S.X₂
  let Bsum := (symPow X (0 + (m - 0))).obj S.X₂
  let Bm := (symPow X m).obj S.X₂
  let f0 : A0 ⟶ B0 := (symPow X 0).map S.f
  let mul0 : B0 ⊗ Bm0 ⟶ Bsum := symPowMul S.X₂ 0 (m - 0)
  let eq0 : Bsum ⟶ Bm :=
    eqToHom (congrArg (fun n ↦ (symPow X n).obj S.X₂) (Nat.add_sub_cancel' (Nat.zero_le m)))
  have hiso0 : IsIso f0 := by
    let e0 := _root_.SheafOfModules.symmetricPowerZeroIso X.sheaf
    let a1 : A0 ≅ 𝟙_ X.Modules := e0.app S.X₁
    let a2 : B0 ≅ 𝟙_ X.Modules := e0.app S.X₂
    have h1 : f0 ≫ a2.hom = a1.hom :=
      (e0.hom.naturality S.f).trans (Category.comp_id a1.hom)
    have heq : f0 = a1.hom ≫ a2.inv := by
      rw [← h1, Category.assoc, a2.hom_inv_id, Category.comp_id]
    rw [heq]
    infer_instance
  have hEpiPsi : Epi (symFiltPsiMod S m 0 (Nat.zero_le m)) := by
    rw [symFiltPsiMod_eq S m 0 (Nat.zero_le m)]
    change Epi ((f0 ▷ Bm0) ≫ mul0 ≫ eq0)
    have : Epi (f0 ▷ Bm0) := epi_whiskerRight_modules f0
    have : Epi mul0 := _root_.SheafOfModules.epi_symmetricPowerMul S.X₂ 0 (m - 0)
    have : IsIso eq0 := by dsimp only [eq0]; infer_instance
    have : Epi (mul0 ≫ eq0) := epi_comp mul0 eq0
    exact epi_comp (f0 ▷ Bm0) (mul0 ≫ eq0)
  have : Epi (image.ι (symFiltPsiMod S m 0 (Nat.zero_le m))) :=
    epi_of_epi_fac (image.fac (symFiltPsiMod S m 0 (Nat.zero_le m)))
  have : IsIso (image.ι (symFiltPsiMod S m 0 (Nat.zero_le m))) := isIso_of_mono_of_epi _
  exact asIso (image.ι (symFiltPsiMod S m 0 (Nat.zero_le m)))

private lemma mono_symmetricPower_map_f {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₂.IsQuasicoherent] (hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₃)
    (m : ℕ) :
    Mono ((symPow X m).map S.f) := by
  let AmX := (symPow X m).obj S.X₁
  let BmX := (symPow X m).obj S.X₂
  let fmX : AmX ⟶ BmX := (symPow X m).map S.f
  choose U hU _ _ hsp using exists_affineOpen_splitting hS hL
  have hcov : iSup U = ⊤ := top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hU x⟩
  refine (mono_iff_of_iSup_eq_top U hcov fmX).2 fun x ↦ ?_
  let rF := restrictFunctor (U x).ι
  let AmU := (symPow (U x : Scheme) m).obj (rF.obj S.X₁)
  let BmU := (symPow (U x : Scheme) m).obj (rF.obj S.X₂)
  let e1 : AmU ≅ rF.obj AmX := (restrictSymPowIso (U x).ι m).app S.X₁
  let e2 : BmU ≅ rF.obj BmX := (restrictSymPowIso (U x).ι m).app S.X₂
  let fU : AmU ⟶ BmU := (symPow (U x : Scheme) m).map (rF.map S.f)
  let rU : BmU ⟶ AmU := (symPow (U x : Scheme) m).map (hsp x).some.r
  have hfr : fU ≫ rU = 𝟙 AmU := by
    rw [← (symPow (U x : Scheme) m).map_comp]
    change (symPow (U x : Scheme) m).map
      ((S.map (restrictFunctor (U x).ι)).f ≫ (hsp x).some.r) = 𝟙 AmU
    rw [(hsp x).some.f_r, (symPow (U x : Scheme) m).map_id]
    rfl
  have hnat : rF.map fmX = e1.inv ≫ fU ≫ e2.hom :=
    (Iso.eq_inv_comp e1).mpr (((restrictSymPowIso (U x).ι m).hom.naturality S.f).symm)
  rw [hnat]
  have : Mono fU := ⟨fun a b h ↦ by
    have := congrArg (· ≫ rU) h
    simpa [Category.assoc, hfr] using this⟩
  have : Mono (fU ≫ e2.hom) := mono_comp fU e2.hom
  exact mono_comp e1.inv (fU ≫ e2.hom)

/-- The top filtration piece `F_m` is canonically isomorphic to `Sym^m A`. -/
def symFiltTopIso {S : ShortComplex X.Modules} (hS : S.ShortExact) [S.X₂.IsQuasicoherent]
    (hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₃) (m : ℕ) :
    (symPow X m).obj S.X₁ ≅ symFiltObj S m m le_rfl := by
  let Am := (symPow X m).obj S.X₁
  let Bm := (symPow X m).obj S.X₂
  let B0 := (symPow X 0).obj S.X₂
  let Bmm := (symPow X (m - m)).obj S.X₂
  let fm : Am ⟶ Bm := (symPow X m).map S.f
  let z0 : 𝟙_ X.Modules ⟶ Bmm :=
    (symPowZeroIso X S.X₂).inv ≫
      eqToHom (congrArg (fun n ↦ (symPow X n).obj S.X₂) (Nat.sub_self m).symm)
  let φ : Am ⟶ symFiltObj S m m le_rfl :=
    (ρ_ Am).inv ≫ (Am ◁ z0) ≫ factorThruImage (symFiltPsiMod S m m le_rfl)
  have hfac : φ ≫ image.ι (symFiltPsiMod S m m le_rfl) = fm := by
    have hmul0 : ∀ (k : ℕ) (hk : k = 0) (hmk : m + k = m),
        let Bk := (symPow X k).obj S.X₂
        let Bmk := (symPow X (m + k)).obj S.X₂
        let zk : 𝟙_ X.Modules ⟶ Bk :=
          (symPowZeroIso X S.X₂).inv ≫
            eqToHom (congrArg (fun n ↦ (symPow X n).obj S.X₂) hk.symm)
        let mulk : Bm ⊗ Bk ⟶ Bmk := symPowMul S.X₂ m k
        let eqk : Bmk ⟶ Bm := eqToHom (congrArg (fun n ↦ (symPow X n).obj S.X₂) hmk)
        (ρ_ Am).inv ≫ (Am ◁ zk) ≫ (fm ▷ Bk) ≫ mulk ≫ eqk = fm := by
      intro k hk hmk
      subst hk
      intro Bk Bmk zk mulk eqk
      dsimp only [zk, eqToHom_refl]
      rw [Category.comp_id, ← Category.assoc (Am ◁ _), whisker_exchange, Category.assoc]
      have h1 : (Bm ◁ (symPowZeroIso X S.X₂).inv) ≫ mulk =
          (ρ_ Bm).hom ≫ eqToHom (congrArg (fun n ↦ (symPow X n).obj S.X₂) (Nat.add_zero m).symm) :=
        _root_.SheafOfModules.symmetricPowerMul_mul_one S.X₂ m
      rw [← Category.assoc (Bm ◁ _), h1, Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id, rightUnitor_naturality, ← Category.assoc, Iso.inv_hom_id,
        Category.id_comp]
    dsimp only [φ, z0]
    rw [Category.assoc, Category.assoc, image.fac, symFiltPsiMod_eq S m m le_rfl]
    exact hmul0 (m - m) (Nat.sub_self m) (Nat.add_sub_cancel' le_rfl)
  have : Mono fm := mono_symmetricPower_map_f hS hL m
  have : Mono φ := ⟨fun a b h ↦ (cancel_mono fm).1 (by
    rw [← hfac, ← Category.assoc, h, Category.assoc])⟩
  have : IsIso z0 := by
    dsimp only [z0]
    infer_instance
  have : Epi φ := by
    dsimp only [φ]
    have : Epi ((Am ◁ z0) ≫ factorThruImage (symFiltPsiMod S m m le_rfl)) := epi_comp _ _
    exact epi_comp _ _
  have : IsIso φ := isIso_of_mono_of_epi φ
  exact asIso φ

end SymFiltrationSES

end

end AlgebraicGeometry.BrillNoetherModuli.SymmetricFiltration
