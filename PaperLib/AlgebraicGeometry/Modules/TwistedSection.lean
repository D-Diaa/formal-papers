module

public import PaperLib.AlgebraicGeometry.Cohomology.CastelnuovoMumford
public import PaperLib.AlgebraicGeometry.Modules.GradedSection

import TauCeti.AlgebraicGeometry.Modules.Restriction.Monoidal
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample

/-!
# Twisted Global Section Modules, Ample Torsion-Freeness, and Projective-Line Witnesses

For an arbitrary scheme `X : Scheme.{u}` and an invertible `𝒪_X`-module `L : InvertibleSheaf X`,
twisting `M : X.Modules` defines the `ℤ`-indexed twisted global section family
`Scheme.Modules.twistedSections L M m = Γ(M ⊗ (L.zpow m).obj, ⊤)` and direct-sum module
`Scheme.Modules.gradedTwistedSections L M`, acted on homogeneously over `Γ(X, ⊤)` by
`n ↦ Γ((L.npow n).obj, ⊤)` via `InvertibleSheaf.npowTensorZpowIso` (Stacks Project, Tags 01PZ and
0B8F).

Without quasi-coherence or Noetherian hypotheses on `M` or `X`, this module establishes:
1. **Twisted global section modules and unit/degree-zero identifications**:
   `InvertibleSheaf.objTensorZpowIso`, `InvertibleSheaf.npowTensorZpowIso`,
   `Scheme.Modules.twistedSections`, `Scheme.Modules.gradedTwistedSections`,
   `Scheme.Modules.twistedSectionsHom`, `Scheme.Modules.twistedSectionsZeroEquiv`,
   `Scheme.Modules.twistedSectionsUnitEquiv`, and
   `DirectSum.GradedSectionHom.IsSaturatedHom.twistedSectionsZeroLinearEquiv`.
2. **Asymptotic base-point-freeness and ample `S_+`-torsion-freeness**:
   `InvertibleSheaf.IsAsymptoticallyBasePointFree`,
   `InvertibleSheaf.isAsymptoticallyBasePointFree_trivial`,
   `InvertibleSheaf.IsAmple.isAsymptoticallyBasePointFree`,
   `Scheme.Modules.isIrrelevantTorsionFree_of_isAsymptoticallyBasePointFree`, and
   `Scheme.Modules.isIrrelevantTorsionFree_twistedSections_of_isAmple`.
3. **Projective-line saturation and negative-twist separation witnesses**:
   `projectiveLine.twistingSheaf`, `projectiveLine.isIrrelevantTorsionFree_twistedSections_one`,
   `projectiveLine.nontrivial_twistedSections_unit_one_nat`,
   `projectiveLine.isAsymptoticIso_truncGeInclusion_one`,
   `projectiveLine.not_isIrrelevantClosed_truncGeInclusion_one`,
   `projectiveLine.not_isSaturatedHom_truncGeInclusion_one`,
   `projectiveLine.not_isAsymptoticallyBasePointFree_neg_one`, and
   `projectiveLine.not_isIrrelevantTorsionFree_neg_one`.

## Main declarations

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.npowTensorZpowIso`,
  `AlgebraicGeometry.Scheme.Modules.twistedSections`,
  `AlgebraicGeometry.Scheme.Modules.gradedTwistedSections`,
  `AlgebraicGeometry.Scheme.Modules.twistedSectionsHom`,
  `AlgebraicGeometry.Scheme.Modules.twistedSectionsZeroEquiv`,
  `AlgebraicGeometry.Scheme.Modules.twistedSectionsUnitEquiv`,
  `DirectSum.GradedSectionHom.IsSaturatedHom.twistedSectionsZeroLinearEquiv`
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.IsAsymptoticallyBasePointFree`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.IsAmple.isAsymptoticallyBasePointFree`,
  `AlgebraicGeometry.Scheme.Modules.isIrrelevantTorsionFree_of_isAsymptoticallyBasePointFree`,
  `AlgebraicGeometry.Scheme.Modules.isIrrelevantTorsionFree_twistedSections_of_isAmple`
* `TauCeti.AlgebraicGeometry.projectiveLine.twistingSheaf`,
  `TauCeti.AlgebraicGeometry.projectiveLine.isIrrelevantTorsionFree_twistedSections_one`,
  `TauCeti.AlgebraicGeometry.projectiveLine.not_isIrrelevantClosed_truncGeInclusion_one`,
  `TauCeti.AlgebraicGeometry.projectiveLine.not_isSaturatedHom_truncGeInclusion_one`,
  `TauCeti.AlgebraicGeometry.projectiveLine.not_isIrrelevantTorsionFree_neg_one`
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory MonoidalClosed Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry
open scoped DirectSum

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf
open _root_.AlgebraicGeometry
section TensorPowersIso
variable {X : Scheme.{u}}

/-- Canonical monoidal isomorphism `L.obj ⊗ (L.zpow m).obj ≅ (L.zpow (1 + m)).obj`. -/
noncomputable def objTensorZpowIso (L : InvertibleSheaf X) :
    ∀ m : ℤ, L.obj ⊗ (L.zpow m).obj ≅ (L.zpow ((1 : ℤ) + m)).obj
  | Int.ofNat k =>
    have hk : (1 : ℤ) + Int.ofNat k = ((k + 1 : ℕ) : ℤ) := by
      change (1 : ℤ) + (k : ℤ) = ((k + 1 : ℕ) : ℤ); omega
    (β_ L.obj (L.zpow (Int.ofNat k)).obj) ≪≫
      whiskerRightIso (eqToIso (congrArg ObjectProperty.FullSubcategory.obj (L.zpow_ofNat k)))
        L.obj ≪≫ (tensorProductObjIso (L.npow k) L).symm ≪≫
      eqToIso (congrArg ObjectProperty.FullSubcategory.obj
        ((L.npow_succ k).symm.trans
          ((L.zpow_natCast (k + 1)).symm.trans (congrArg L.zpow hk.symm))))
  | Int.negSucc 0 =>
    whiskerLeftIso L.obj (eqToIso (congrArg ObjectProperty.FullSubcategory.obj
        ((L.zpow_negSucc 0).trans ((L.dual.npow_succ 0).trans
          (congrArg (fun M ↦ tensorProduct M L.dual) L.dual.npow_zero)))) ≪≫
        tensorProductObjIso (trivial X) L.dual ≪≫
        whiskerRightIso (trivialObjIsoUnit X) (L.dual).obj ≪≫
        λ_ (L.dual).obj ≪≫ eqToIso (dual_obj L)) ≪≫
      evaluationDualIsoSheaf L ≪≫ (trivialObjIsoUnit X).symm ≪≫
      eqToIso (congrArg ObjectProperty.FullSubcategory.obj L.zpow_zero.symm)
  | Int.negSucc (k + 1) =>
    have hk : (1 : ℤ) + Int.negSucc (k + 1) = Int.negSucc k := by omega
    whiskerLeftIso L.obj (eqToIso (congrArg ObjectProperty.FullSubcategory.obj
        ((L.zpow_negSucc (k + 1)).trans (L.dual.npow_succ (k + 1)))) ≪≫
        tensorProductObjIso (L.dual.npow (k + 1)) L.dual ≪≫
        (β_ (L.dual.npow (k + 1)).obj (L.dual).obj)) ≪≫
      (α_ L.obj (L.dual).obj (L.dual.npow (k + 1)).obj).symm ≪≫
      whiskerRightIso (whiskerLeftIso L.obj (eqToIso (dual_obj L)) ≪≫ evaluationDualIsoSheaf L)
        (L.dual.npow (k + 1)).obj ≪≫ λ_ (L.dual.npow (k + 1)).obj ≪≫
      eqToIso (congrArg ObjectProperty.FullSubcategory.obj
        ((L.zpow_negSucc k).symm.trans (congrArg L.zpow hk.symm)))

/-- Canonical monoidal multiplication isomorphism
`(L.npow n).obj ⊗ (L.zpow m).obj ≅ (L.zpow ((n : ℤ) + m)).obj`. -/
noncomputable def npowTensorZpowIso (L : InvertibleSheaf X) :
    ∀ (n : ℕ) (m : ℤ), (L.npow n).obj ⊗ (L.zpow m).obj ≅ (L.zpow ((n : ℤ) + m)).obj
  | 0, m =>
    whiskerRightIso
        (eqToIso (congrArg ObjectProperty.FullSubcategory.obj L.npow_zero) ≪≫ trivialObjIsoUnit X)
        (L.zpow m).obj ≪≫
      λ_ (L.zpow m).obj ≪≫ eqToIso (congrArg (fun z ↦ (L.zpow z).obj) (zero_add m).symm)
  | n + 1, m =>
    have hadd : ((n : ℤ) + ((1 : ℤ) + m)) = (((n + 1 : ℕ) : ℤ) + m) := by omega
    whiskerRightIso (eqToIso (congrArg ObjectProperty.FullSubcategory.obj (L.npow_succ n)) ≪≫
        tensorProductObjIso (L.npow n) L) (L.zpow m).obj ≪≫
      α_ (L.npow n).obj L.obj (L.zpow m).obj ≪≫
      whiskerLeftIso (L.npow n).obj (objTensorZpowIso L m) ≪≫
      npowTensorZpowIso L n ((1 : ℤ) + m) ≪≫ eqToIso (congrArg (fun z ↦ (L.zpow z).obj) hadd)

/-- Degree-`0` unfolding of `InvertibleSheaf.npowTensorZpowIso`. -/
@[simp, grind =] theorem npowTensorZpowIso_zero (L : InvertibleSheaf X) (m : ℤ) :
    npowTensorZpowIso L 0 m = whiskerRightIso
      (eqToIso (congrArg ObjectProperty.FullSubcategory.obj L.npow_zero) ≪≫ trivialObjIsoUnit X)
      (L.zpow m).obj ≪≫ λ_ (L.zpow m).obj ≪≫
        eqToIso (congrArg (fun z ↦ (L.zpow z).obj) (zero_add m).symm) := by rfl
end TensorPowersIso
end TauCeti.AlgebraicGeometry.InvertibleSheaf

namespace AlgebraicGeometry.Scheme.Modules
section TwistedSectionsConstruction
variable {X : Scheme.{u}}

private lemma whiskerLeft_globalSectionsSmul (A B : X.Modules) (c : Γ(X, ⊤)) :
    A ◁ globalSectionsSmul B c = globalSectionsSmul (A ⊗ B) c := by
  apply curry_injective
  have hcoev : curry (𝟙 (A ⊗ B)) = (ihom.coev A).app B := curry_id_eq_coev A B
  have h1 : curry (A ◁ globalSectionsSmul B c) =
      globalSectionsSmul B c ≫ (ihom.coev A).app B := by
    rw [← Category.comp_id (A ◁ globalSectionsSmul B c), curry_natural_left, hcoev]
  have h2 : curry (globalSectionsSmul (A ⊗ B) c) =
      (ihom.coev A).app B ≫ globalSectionsSmul ((ihom A).obj (A ⊗ B)) c :=
    (curry_eq (globalSectionsSmul (A ⊗ B) c)).trans
      (congrArg ((ihom.coev A).app B ≫ ·) (ihom_map_globalSectionsSmul A (A ⊗ B) c))
  exact h1.trans ((globalSectionsSmul_naturality ((ihom.coev A).app B) c).trans h2.symm)

private noncomputable def unitSectionHom (N : X.Modules) (s : Γ(N, ⊤)) : 𝟙_ X.Modules ⟶ N :=
  N.unitHomEquivTop.symm s

private lemma unitSectionHom_add (N : X.Modules) (s₁ s₂ : Γ(N, ⊤)) :
    unitSectionHom N (s₁ + s₂) = unitSectionHom N s₁ + unitSectionHom N s₂ := by
  refine hom_ext _ _ fun U ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun r ↦ ?_)
  let r₀ : Γ(X, U) := r
  have h1 : (unitSectionHom N (s₁ + s₂)).app U r = r₀ • N.presheaf.map U.leTop.op (s₁ + s₂) :=
    N.unitHomEquivTop_symm_val_app (s₁ + s₂) U r₀
  have h2 : (unitSectionHom N s₁ + unitSectionHom N s₂).app U r =
      r₀ • N.presheaf.map U.leTop.op s₁ + r₀ • N.presheaf.map U.leTop.op s₂ :=
    congrArg₂ (· + ·) (N.unitHomEquivTop_symm_val_app s₁ U r₀)
      (N.unitHomEquivTop_symm_val_app s₂ U r₀)
  exact h1.trans ((congrArg (r₀ • ·) (map_add (N.presheaf.map U.leTop.op).hom s₁ s₂)).trans
    ((smul_add r₀ _ _).trans h2.symm))

private lemma unitSectionHom_smul (N : X.Modules) (c : Γ(X, ⊤)) (s : Γ(N, ⊤)) :
    unitSectionHom N (c • s) = globalSectionsSmul (𝟙_ X.Modules) c ≫ unitSectionHom N s := by
  refine hom_ext _ _ fun U ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun r ↦ ?_)
  let r₀ : Γ(X, U) := r
  let rc : Γ(X, U) := (globalSectionsSmul (𝟙_ X.Modules) c).app U r
  have hrc : rc = X.presheaf.map U.leTop.op c * r₀ :=
    (ConcreteCategory.congr_hom (globalSectionsSmul_app (𝟙_ X.Modules) c U) r).trans
      ((𝟙_ X.Modules).smul_apply (X.presheaf.map U.leTop.op c) r)
  have h1 : (unitSectionHom N (c • s)).app U r = r₀ • N.presheaf.map U.leTop.op (c • s) :=
    N.unitHomEquivTop_symm_val_app (c • s) U r₀
  have h2 : (globalSectionsSmul (𝟙_ X.Modules) c ≫ unitSectionHom N s).app U r =
      rc • N.presheaf.map U.leTop.op s := N.unitHomEquivTop_symm_val_app s U rc
  have hcs : N.presheaf.map U.leTop.op (c • s) =
      X.presheaf.map U.leTop.op c • N.presheaf.map U.leTop.op s := N.map_smul U.leTop c s
  rw [h1, h2, hrc, hcs, smul_smul, mul_comm]

private noncomputable def twistedMulIso (L : InvertibleSheaf X) (M : X.Modules) (n : ℕ) (m : ℤ) :
    (M ⊗ (L.zpow m).obj) ⊗ (L.npow n).obj ≅ M ⊗ (L.zpow ((n : ℤ) + m)).obj :=
  β_ (M ⊗ (L.zpow m).obj) (L.npow n).obj ≪≫ (α_ (L.npow n).obj M (L.zpow m).obj).symm ≪≫
    whiskerRightIso (β_ (L.npow n).obj M) (L.zpow m).obj ≪≫ α_ M (L.npow n).obj (L.zpow m).obj ≪≫
    whiskerLeftIso M (L.npowTensorZpowIso n m)

/-- Sheaf-level multiplication morphism `M ⊗ L^{⊗ m} ⟶ M ⊗ L^{⊗ (n + m)}` by `s ∈ Γ(L^{⊗ n}, ⊤)`. -/
noncomputable def twistedMulHom (L : InvertibleSheaf X) (M : X.Modules)
    (n : ℕ) (m : ℤ) (s : Γ((L.npow n).obj, ⊤)) :
    M ⊗ (L.zpow m).obj ⟶ M ⊗ (L.zpow ((n : ℤ) + m)).obj :=
  (ρ_ (M ⊗ (L.zpow m).obj)).inv ≫ ((M ⊗ (L.zpow m).obj) ◁ unitSectionHom (L.npow n).obj s) ≫
    (twistedMulIso L M n m).hom

private lemma twistedMulHom_add (L : InvertibleSheaf X) (M : X.Modules)
    (n : ℕ) (m : ℤ) (s₁ s₂ : Γ((L.npow n).obj, ⊤)) :
    twistedMulHom L M n m (s₁ + s₂) = twistedMulHom L M n m s₁ + twistedMulHom L M n m s₂ := by
  let : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  rw [twistedMulHom, unitSectionHom_add, MonoidalPreadditive.whiskerLeft_add,
    Preadditive.add_comp, Preadditive.comp_add]; rfl

private lemma twistedMulHom_smul (L : InvertibleSheaf X) (M : X.Modules)
    (n : ℕ) (m : ℤ) (c : Γ(X, ⊤)) (s : Γ((L.npow n).obj, ⊤)) :
    twistedMulHom L M n m (c • s) =
      globalSectionsSmul (M ⊗ (L.zpow m).obj) c ≫ twistedMulHom L M n m s := by
  rw [twistedMulHom, unitSectionHom_smul, whiskerLeft_comp, whiskerLeft_globalSectionsSmul,
    Category.assoc (globalSectionsSmul _ c),
    ← Category.assoc (ρ_ (M ⊗ (L.zpow m).obj)).inv (globalSectionsSmul _ c),
    ← globalSectionsSmul_naturality (ρ_ (M ⊗ (L.zpow m).obj)).inv c, Category.assoc]; rfl

private lemma twistedMulHom_naturality {M₁ M₂ : X.Modules} (f : M₁ ⟶ M₂) (L : InvertibleSheaf X)
    (n : ℕ) (m : ℤ) (s : Γ((L.npow n).obj, ⊤)) :
    (f ▷ (L.zpow m).obj) ≫ twistedMulHom L M₂ n m s =
      twistedMulHom L M₁ n m s ≫ (f ▷ (L.zpow ((n : ℤ) + m)).obj) := by
  have h1 := rightUnitor_inv_naturality (f ▷ (L.zpow m).obj)
  have h2 : (twistedMulIso L M₂ n m).hom =
      (β_ (M₂ ⊗ (L.zpow m).obj) (L.npow n).obj).hom ≫ (α_ (L.npow n).obj M₂ (L.zpow m).obj).inv ≫
        ((β_ (L.npow n).obj M₂).hom ▷ (L.zpow m).obj) ≫ (α_ M₂ (L.npow n).obj (L.zpow m).obj).hom ≫
        (M₂ ◁ (L.npowTensorZpowIso n m).hom) := rfl
  have h3 : (twistedMulIso L M₁ n m).hom =
      (β_ (M₁ ⊗ (L.zpow m).obj) (L.npow n).obj).hom ≫ (α_ (L.npow n).obj M₁ (L.zpow m).obj).inv ≫
        ((β_ (L.npow n).obj M₁).hom ▷ (L.zpow m).obj) ≫ (α_ M₁ (L.npow n).obj (L.zpow m).obj).hom ≫
        (M₁ ◁ (L.npowTensorZpowIso n m).hom) := rfl
  rw [twistedMulHom, twistedMulHom, ← Category.assoc (f ▷ (L.zpow m).obj), h1]
  simp only [Category.assoc, h2, h3]
  congr 1; rw [← whisker_exchange_assoc, BraidedCategory.braiding_naturality_left_assoc]; congr 1
  have hassoc := MonoidalCategory.associator_inv_naturality_middle (L.npow n).obj f (L.zpow m).obj
  rw [← Category.assoc ((L.npow n).obj ◁ (f ▷ (L.zpow m).obj)), hassoc]; simp only [Category.assoc]
  congr 1
  rw [← comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_right,
    comp_whiskerRight_assoc, MonoidalCategory.associator_naturality_left_assoc, ← whisker_exchange]

/-- The **twisted global section family** `Γ_m(X, M; L) := Γ(M ⊗ (L.zpow m).obj, ⊤)` (`m : ℤ`). -/
abbrev twistedSections (L : InvertibleSheaf X) (M : X.Modules) (m : ℤ) : Type u :=
  Γ(M ⊗ (L.zpow m).obj, ⊤)

/-- Definitional unfolding of `Scheme.Modules.twistedSections L M m`. -/
theorem twistedSections_def (L : InvertibleSheaf X) (M : X.Modules) (m : ℤ) :
    twistedSections L M m = Γ(M ⊗ (L.zpow m).obj, ⊤) := rfl

/-- Direct-sum graded module `Γ_*(X, M; L) := ⨁ m : ℤ, twistedSections L M m` over `Γ(X, ⊤)`. -/
abbrev gradedTwistedSections (L : InvertibleSheaf X) (M : X.Modules) : Type u :=
  ⨁ m : ℤ, twistedSections L M m

/-- Definitional unfolding of `Scheme.Modules.gradedTwistedSections L M`. -/
theorem gradedTwistedSections_def (L : InvertibleSheaf X) (M : X.Modules) :
    gradedTwistedSections L M = (⨁ m : ℤ, twistedSections L M m) := rfl

/-- Global-section `Γ(X, ⊤)`-linear map induced by `φ : M₁ ⟶ M₂` in `X.Modules`. -/
noncomputable def globalSectionLinearMap {M₁ M₂ : X.Modules} (φ : M₁ ⟶ M₂) :
    Γ(M₁, ⊤) →ₗ[Γ(X, ⊤)] Γ(M₂, ⊤) where
  toFun := φ.app ⊤
  map_add' := map_add _
  map_smul' c x := by rw [RingHom.id_apply]; exact Hom.app_smul φ c x

/-- Evaluation of `globalSectionLinearMap φ` on a global section `x : Γ(M₁, ⊤)`. -/
@[simp, grind =] theorem globalSectionLinearMap_apply {M₁ M₂ : X.Modules} (φ : M₁ ⟶ M₂)
    (x : Γ(M₁, ⊤)) : globalSectionLinearMap φ x = φ.app ⊤ x := by rfl

private lemma globalSectionLinearMap_add {M₁ M₂ : X.Modules} (φ₁ φ₂ : M₁ ⟶ M₂) :
    globalSectionLinearMap (φ₁ + φ₂) = globalSectionLinearMap φ₁ + globalSectionLinearMap φ₂ := by
  ext x; rw [LinearMap.add_apply, globalSectionLinearMap_apply, globalSectionLinearMap_apply,
    globalSectionLinearMap_apply, Hom.add_app]; rfl

private lemma globalSectionLinearMap_comp_smul {M₁ M₂ : X.Modules} (c : Γ(X, ⊤)) (φ : M₁ ⟶ M₂) :
    globalSectionLinearMap (globalSectionsSmul M₁ c ≫ φ) = c • globalSectionLinearMap φ := by
  ext x; rw [LinearMap.smul_apply, globalSectionLinearMap_apply, globalSectionLinearMap_apply,
    Hom.comp_app, ConcreteCategory.comp_apply]
  have htop : X.presheaf.map (⊤ : X.Opens).leTop.op c = c := by
    rw [Subsingleton.elim (⊤ : X.Opens).leTop (𝟙 ⊤), op_id, X.presheaf.map_id]; rfl
  have hc : (globalSectionsSmul M₁ c).app ⊤ x = c • x :=
    (ConcreteCategory.congr_hom (globalSectionsSmul_app M₁ c ⊤) x).trans
      ((M₁.smul_apply _ x).trans (congrArg (· • x) htop))
  rw [hc, Hom.app_smul]

/-- Canonical homogeneous `GradedSectionAction` on `twistedSections L M` over `Γ(X, ⊤)`. -/
noncomputable instance instGradedSectionActionTwistedSections (L : InvertibleSheaf X)
    (M : X.Modules) : DirectSum.GradedSectionAction Γ(X, ⊤) (fun n : ℕ ↦ Γ((L.npow n).obj, ⊤))
      (twistedSections L M) where
  hmul n m :=
    { toFun := fun s ↦ globalSectionLinearMap (twistedMulHom L M n m s)
      map_add' := fun s₁ s₂ ↦ by rw [twistedMulHom_add, globalSectionLinearMap_add]
      map_smul' := fun c s ↦ by
        rw [RingHom.id_apply, twistedMulHom_smul, globalSectionLinearMap_comp_smul] }

private lemma twistedSections_hmul_eq (L : InvertibleSheaf X) (M : X.Modules)
    (n : ℕ) (m : ℤ) (s : Γ((L.npow n).obj, ⊤)) :
    DirectSum.GradedSectionAction.hmul (k := Γ(X, ⊤))
        (H := fun d : ℕ ↦ Γ((L.npow d).obj, ⊤)) (M := twistedSections L M) n m s =
      globalSectionLinearMap (twistedMulHom L M n m s) := by rfl

private lemma globalSectionLinearMap_comp_apply {M₁ M₂ M₃ : X.Modules} (φ : M₁ ⟶ M₂) (ψ : M₂ ⟶ M₃)
    (x : Γ(M₁, ⊤)) :
    globalSectionLinearMap ψ (globalSectionLinearMap φ x) = globalSectionLinearMap (φ ≫ ψ) x := by
  rw [globalSectionLinearMap_apply, globalSectionLinearMap_apply, globalSectionLinearMap_apply,
    Hom.comp_app, ConcreteCategory.comp_apply]

/-- Functorial `GradedSectionHom` on `twistedSections` induced by `f : M₁ ⟶ M₂`. -/
noncomputable def twistedSectionsHom (L : InvertibleSheaf X) {M₁ M₂ : X.Modules} (f : M₁ ⟶ M₂) :
    DirectSum.GradedSectionHom Γ(X, ⊤) (fun n : ℕ ↦ Γ((L.npow n).obj, ⊤))
      (twistedSections L M₁) (twistedSections L M₂) where
  hom m := globalSectionLinearMap (f ▷ (L.zpow m).obj)
  map_hmul n m s x := by
    rw [twistedSections_hmul_eq, twistedSections_hmul_eq, globalSectionLinearMap_comp_apply,
      globalSectionLinearMap_comp_apply, ← twistedMulHom_naturality]

/-- Degree-`m` evaluation of `twistedSectionsHom L f`. -/
@[simp, grind =] theorem twistedSectionsHom_hom_apply (L : InvertibleSheaf X) {M₁ M₂ : X.Modules}
    (f : M₁ ⟶ M₂) (m : ℤ) (x : twistedSections L M₁ m) :
    (twistedSectionsHom L f).hom m x = (f ▷ (L.zpow m).obj).app ⊤ x := by rfl

/-- `twistedSectionsHom L` sends `𝟙 M` to `GradedSectionHom.id`. -/
@[simp, grind =] theorem twistedSectionsHom_id (L : InvertibleSheaf X) (M : X.Modules) :
    twistedSectionsHom L (𝟙 M) = DirectSum.GradedSectionHom.id := by
  ext m x; rw [twistedSectionsHom_hom_apply, id_whiskerRight, Hom.id_app,
    DirectSum.GradedSectionHom.id_hom_apply]; rfl

/-- `twistedSectionsHom L` preserves composition of module morphisms. -/
@[simp, grind =] theorem twistedSectionsHom_comp (L : InvertibleSheaf X) {M₁ M₂ M₃ : X.Modules}
    (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃) :
    twistedSectionsHom L (f ≫ g) = (twistedSectionsHom L g).comp (twistedSectionsHom L f) := by
  ext m x; rw [twistedSectionsHom_hom_apply, comp_whiskerRight, Hom.comp_app,
    DirectSum.GradedSectionHom.comp_hom_apply, twistedSectionsHom_hom_apply,
    twistedSectionsHom_hom_apply]; rfl
end TwistedSectionsConstruction
end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules
section Identifications
variable {X : Scheme.{u}}

/-- **Degree-`0` twisted section identification (`Γ_0(X, M; L) ≃ₗ[Γ(X, ⊤)] Γ(M, ⊤)`).** -/
noncomputable def twistedSectionsZeroEquiv (L : InvertibleSheaf X) (M : X.Modules) :
    twistedSections L M 0 ≃ₗ[Γ(X, ⊤)] Γ(M, ⊤) :=
  sectionsLinearEquiv (whiskerLeftIso M
    (eqToIso (congrArg ObjectProperty.FullSubcategory.obj L.zpow_zero) ≪≫
      InvertibleSheaf.trivialObjIsoUnit X) ≪≫ ρ_ M) ⊤

/-- Definitional unfolding of `twistedSectionsZeroEquiv L M`. -/
theorem twistedSectionsZeroEquiv_def (L : InvertibleSheaf X) (M : X.Modules) :
    twistedSectionsZeroEquiv L M = sectionsLinearEquiv (whiskerLeftIso M
      (eqToIso (congrArg ObjectProperty.FullSubcategory.obj L.zpow_zero) ≪≫
        InvertibleSheaf.trivialObjIsoUnit X) ≪≫ ρ_ M) ⊤ := by rfl

/-- Forward evaluation of `twistedSectionsZeroEquiv L M`. -/
@[simp, grind =] theorem twistedSectionsZeroEquiv_apply (L : InvertibleSheaf X) (M : X.Modules)
    (s : twistedSections L M 0) : twistedSectionsZeroEquiv L M s =
      (whiskerLeftIso M (eqToIso (congrArg ObjectProperty.FullSubcategory.obj L.zpow_zero) ≪≫
        InvertibleSheaf.trivialObjIsoUnit X) ≪≫ ρ_ M).hom.app ⊤ s := sectionsLinearEquiv_apply _ ⊤ s

/-- Inverse evaluation of `twistedSectionsZeroEquiv L M`. -/
@[simp, grind =] theorem twistedSectionsZeroEquiv_symm_apply (L : InvertibleSheaf X) (M : X.Modules)
    (s : Γ(M, ⊤)) : (twistedSectionsZeroEquiv L M).symm s =
      (whiskerLeftIso M (eqToIso (congrArg ObjectProperty.FullSubcategory.obj L.zpow_zero) ≪≫
        InvertibleSheaf.trivialObjIsoUnit X) ≪≫ ρ_ M).inv.app ⊤ s :=
  sectionsLinearEquiv_symm_apply _ ⊤ s

/-- **Unit twisted section identification (`Γ_m(X, 𝒪_X; L) ≃ₗ[Γ(X, ⊤)] Γ((L.zpow m).obj, ⊤)`).** -/
noncomputable def twistedSectionsUnitEquiv (L : InvertibleSheaf X) (m : ℤ) :
    twistedSections L (𝟙_ X.Modules) m ≃ₗ[Γ(X, ⊤)] Γ((L.zpow m).obj, ⊤) :=
  sectionsLinearEquiv (λ_ (L.zpow m).obj) ⊤

/-- Definitional unfolding of `twistedSectionsUnitEquiv L m`. -/
theorem twistedSectionsUnitEquiv_def (L : InvertibleSheaf X) (m : ℤ) :
    twistedSectionsUnitEquiv L m = sectionsLinearEquiv (λ_ (L.zpow m).obj) ⊤ := by rfl

/-- Forward evaluation of `twistedSectionsUnitEquiv L m`. -/
@[simp, grind =] theorem twistedSectionsUnitEquiv_apply (L : InvertibleSheaf X) (m : ℤ)
    (s : twistedSections L (𝟙_ X.Modules) m) :
    twistedSectionsUnitEquiv L m s = (λ_ (L.zpow m).obj).hom.app ⊤ s :=
  sectionsLinearEquiv_apply (λ_ (L.zpow m).obj) ⊤ s

/-- Inverse evaluation of `twistedSectionsUnitEquiv L m`. -/
@[simp, grind =] theorem twistedSectionsUnitEquiv_symm_apply (L : InvertibleSheaf X) (m : ℤ)
    (s : Γ((L.zpow m).obj, ⊤)) :
    (twistedSectionsUnitEquiv L m).symm s = (λ_ (L.zpow m).obj).inv.app ⊤ s :=
  sectionsLinearEquiv_symm_apply (λ_ (L.zpow m).obj) ⊤ s

/-- Degree-`0` recovery `N 0 ≃ₗ[Γ(X, ⊤)] Γ(M, ⊤)` for saturated homomorphisms into
`twistedSections L M`. -/
noncomputable def _root_.DirectSum.GradedSectionHom.IsSaturatedHom.twistedSectionsZeroLinearEquiv
    {L : InvertibleSheaf X} {M : X.Modules} {N : ℤ → Type*}
    [∀ m, AddCommGroup (N m)] [∀ m, Module Γ(X, ⊤) (N m)]
    [DirectSum.GradedSectionAction Γ(X, ⊤) (fun n : ℕ ↦ Γ((L.npow n).obj, ⊤)) N]
    {Φ : DirectSum.GradedSectionHom Γ(X, ⊤) (fun n : ℕ ↦ Γ((L.npow n).obj, ⊤)) N
      (twistedSections L M)} (hΦ : Φ.IsSaturatedHom) : N 0 ≃ₗ[Γ(X, ⊤)] Γ(M, ⊤) :=
  (hΦ.toEquiv.equiv 0).trans (twistedSectionsZeroEquiv L M)
end Identifications
end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf
open _root_.AlgebraicGeometry
section AsymptoticBasePointFreeness
variable {X : Scheme.{u}}

/-- An invertible sheaf `L` on `X` is **asymptotically base-point-free** if every `x : X` lies in
`X_σ` for some `d > 0` and `σ ∈ Γ((L.npow d).obj, ⊤)`. -/
def IsAsymptoticallyBasePointFree (L : InvertibleSheaf X) : Prop :=
  ∀ x : X, ∃ d : ℕ, 0 < d ∧ ∃ σ : Γ((L.npow d).obj, ⊤), x ∈ (L.npow d).obj.nonvanishingLocus σ

/-- Characterization of `L.IsAsymptoticallyBasePointFree` by pointwise nonvanishing sections. -/
@[grind =] theorem isAsymptoticallyBasePointFree_iff {L : InvertibleSheaf X} :
    L.IsAsymptoticallyBasePointFree ↔ ∀ x : X, ∃ d : ℕ, 0 < d ∧
      ∃ σ : Γ((L.npow d).obj, ⊤), x ∈ (L.npow d).obj.nonvanishingLocus σ := Iff.rfl

/-- **The trivial invertible sheaf `𝒪_X` is asymptotically base-point-free on every scheme `X`.** -/
theorem isAsymptoticallyBasePointFree_trivial (X : Scheme.{u}) :
    (trivial X).IsAsymptoticallyBasePointFree := by
  intro x
  let oneSec : Γ((trivial X).obj, ⊤) := (trivialObjIsoUnit X).inv.app ⊤ (1 : Γ(X, ⊤))
  refine ⟨1, Nat.one_pos, (trivial X).npowSection 1 ⊤ oneSec, ?_⟩
  rw [(trivial X).nonvanishingLocus_npowSection_of_pos Nat.one_pos]
  have h1 : (trivial X).obj.nonvanishingLocus oneSec = ⊤ :=
    (Scheme.Modules.nonvanishingLocus_hom_app (trivialObjIsoUnit X).symm (1 : Γ(X, ⊤))).trans
      ((Scheme.Modules.nonvanishingLocus_unit (1 : Γ(X, ⊤))).trans X.basicOpen_one)
  rw [h1]; exact Opens.mem_top x

/-- **Every ample invertible sheaf `L` on `X` is asymptotically base-point-free.** -/
theorem IsAmple.isAsymptoticallyBasePointFree {L : InvertibleSheaf X} (hL : L.IsAmple) :
    L.IsAsymptoticallyBasePointFree := by
  rw [isAmple_iff] at hL; intro x
  obtain ⟨d, hd, hsec⟩ := hL.exists_pos_forall_mk_eq x
  obtain ⟨σ, hxσ, -⟩ := hsec (L.npow d) (L.mk_npow d)
  exact ⟨d, hd, σ, hxσ⟩
end AsymptoticBasePointFreeness
end TauCeti.AlgebraicGeometry.InvertibleSheaf

namespace AlgebraicGeometry.Scheme.Modules
section AmpleTorsionFreeness
variable {X : Scheme.{u}}

private lemma isIso_restrictFunctor_unitSectionHom (N : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N] (s : Γ(N, ⊤)) :
    IsIso ((restrictFunctor (N.nonvanishingLocus s).ι).map (unitSectionHom N s)) := by
  refine isIso_restrictFunctor_map_of_isIso_app (unitSectionHom N s)
    (N.nonvanishingLocus s) fun V hV ↦ ?_
  rw [ConcreteCategory.isIso_iff_bijective]
  have hbij := (N.le_nonvanishingLocus_iff s (N.nonvanishingLocus s).leTop).mp le_rfl V (homOfLE hV)
  rw [Subsingleton.elim (homOfLE hV ≫ (N.nonvanishingLocus s).leTop) V.leTop] at hbij
  have hfun : (⇑((unitSectionHom N s).app V) : Γ(𝟙_ X.Modules, V) → Γ(N, V)) =
      fun r : Γ(X, V) ↦ r • N.presheaf.map V.leTop.op s :=
    funext fun r ↦ N.unitHomEquivTop_symm_val_app s V r
  rw [hfun]; exact hbij

private lemma injective_app_of_isIso_restrictFunctor_map {M N : X.Modules}
    (φ : M ⟶ N) (U : X.Opens) [IsIso ((restrictFunctor U.ι).map φ)] (W : X.Opens) (hW : W ≤ U) :
    Function.Injective (φ.app W) := by
  let W' : U.toScheme.Opens := U.ι ⁻¹ᵁ W
  have hWW' : U.ι ''ᵁ W' = W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.mpr hW
  have hiso : IsIso (φ.app (U.ι ''ᵁ W')) := by
    change IsIso (((restrictFunctor U.ι).map φ).app W'); infer_instance
  rw [hWW'] at hiso; exact ((ConcreteCategory.isIso_iff_bijective _).mp hiso).1

private lemma isIso_restrictFunctor_twistedMulHom (L : InvertibleSheaf X)
    (M : X.Modules) (n : ℕ) (m : ℤ) (s : Γ((L.npow n).obj, ⊤)) :
    IsIso ((restrictFunctor ((L.npow n).obj.nonvanishingLocus s).ι).map
      (twistedMulHom L M n m s)) := by
  let F := restrictFunctor ((L.npow n).obj.nonvanishingLocus s).ι
  have : IsIso (F.map (unitSectionHom (L.npow n).obj s)) :=
    isIso_restrictFunctor_unitSectionHom (L.npow n).obj s
  have : IsIso (F.map ((M ⊗ (L.zpow m).obj) ◁ unitSectionHom (L.npow n).obj s)) := by
    have hnat := Functor.LaxMonoidal.μ_natural_right F (M ⊗ (L.zpow m).obj)
      (unitSectionHom (L.npow n).obj s)
    have : IsIso (Functor.LaxMonoidal.μ F (M ⊗ (L.zpow m).obj) (𝟙_ X.Modules) ≫
        F.map ((M ⊗ (L.zpow m).obj) ◁ unitSectionHom (L.npow n).obj s)) := by
      rw [← hnat]; infer_instance
    exact IsIso.of_isIso_comp_left
      (Functor.LaxMonoidal.μ F (M ⊗ (L.zpow m).obj) (𝟙_ X.Modules)) _
  rw [twistedMulHom, Functor.map_comp, Functor.map_comp]; infer_instance

private noncomputable def npowMulIso (L : InvertibleSheaf X) (d : ℕ) :
    ∀ k : ℕ, ((L.npow d).npow k).obj ≅ (L.npow (d * k)).obj
  | 0 => eqToIso (congrArg ObjectProperty.FullSubcategory.obj
      (by rw [(L.npow d).npow_zero, Nat.mul_zero, L.npow_zero]))
  | k + 1 => by
    have hmk : LineBundleClass.mk ((L.npow d).npow (k + 1)) =
        LineBundleClass.mk (L.npow (d * (k + 1))) := by
      rw [(L.npow d).mk_npow, L.mk_npow, L.mk_npow, ← pow_mul]
    exact Classical.choice (LineBundleClass.mk_eq_mk_iff.mp hmk)

private lemma app_restrict_eq_zero_of_app_top_eq_zero {M₁ M₂ : X.Modules} (φ : M₁ ⟶ M₂)
    (U : X.Opens) (τ : Γ(M₁, ⊤)) (hτ : φ.app ⊤ τ = 0) :
    φ.app U (M₁.presheaf.map U.leTop.op τ) = 0 := by
  have hnat := congrArg (fun g : Γ(M₁, ⊤) ⟶ Γ(M₂, U) ↦ (g : Γ(M₁, ⊤) → Γ(M₂, U)) τ)
    (φ.mapPresheaf.naturality U.leTop.op)
  change φ.app U (M₁.presheaf.map U.leTop.op τ) = M₂.presheaf.map U.leTop.op (φ.app ⊤ τ) at hnat
  rw [hτ, map_zero] at hnat; exact hnat

/-- **Asymptotic base-point-free twisted section torsion-freeness.** If `L : InvertibleSheaf X` is
asymptotically base-point-free, then for **every** `M : X.Modules` (with no quasi-coherence or
Noetherian hypothesis on `M` or `X`), `twistedSections L M` is `S_+`-torsion-free. -/
theorem isIrrelevantTorsionFree_of_isAsymptoticallyBasePointFree
    {L : InvertibleSheaf X} (hL : L.IsAsymptoticallyBasePointFree) (M : X.Modules) :
    DirectSum.IsIrrelevantTorsionFree Γ(X, ⊤) (fun n : ℕ ↦ Γ((L.npow n).obj, ⊤))
      (twistedSections L M) := by
  rw [DirectSum.isIrrelevantTorsionFree_iff]
  intro m τ n₀ hn₀ hkill; choose d hd σ hxσ using hL
  let U : X → X.Opens := fun x ↦ (L.npow (d x)).obj.nonvanishingLocus (σ x)
  have hcov : (⊤ : X.Opens) ≤ ⨆ x : X, U x := fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxσ x⟩
  refine TopCat.Sheaf.eq_of_locally_eq'
    (⟨(M ⊗ (L.zpow m).obj).presheaf, (M ⊗ (L.zpow m).obj).isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
    U ⊤ (fun x ↦ (U x).leTop) hcov τ 0 fun x ↦ ?_
  change (M ⊗ (L.zpow m).obj).presheaf.map (U x).leTop.op τ =
    (M ⊗ (L.zpow m).obj).presheaf.map (U x).leTop.op 0
  rw [map_zero]
  let nx : ℕ := d x * n₀
  have hnx : n₀ ≤ nx := Nat.le_mul_of_pos_left n₀ (hd x)
  let eIso := npowMulIso L (d x) n₀
  let η0 : Γ(((L.npow (d x)).npow n₀).obj, ⊤) := (L.npow (d x)).npowSection n₀ ⊤ (σ x)
  let η : Γ((L.npow nx).obj, ⊤) := eIso.hom.app ⊤ η0
  have hUη : (L.npow nx).obj.nonvanishingLocus η = U x := by
    rw [nonvanishingLocus_hom_app eIso η0,
      (L.npow (d x)).nonvanishingLocus_npowSection_of_pos hn₀ ⊤ (σ x)]
  have hglob : (twistedMulHom L M nx m η).app ⊤ τ = 0 := by
    have h0 := hkill nx hnx η
    rw [twistedSections_hmul_eq, globalSectionLinearMap_apply] at h0; exact h0
  have hres : (twistedMulHom L M nx m η).app (U x)
      ((M ⊗ (L.zpow m).obj).presheaf.map (U x).leTop.op τ) =
      (twistedMulHom L M nx m η).app (U x) 0 :=
    (app_restrict_eq_zero_of_app_top_eq_zero (twistedMulHom L M nx m η) (U x) τ hglob).trans
      (map_zero _).symm
  have : IsIso ((restrictFunctor ((L.npow nx).obj.nonvanishingLocus η).ι).map
      (twistedMulHom L M nx m η)) := isIso_restrictFunctor_twistedMulHom L M nx m η
  have hinj : Function.Injective ((twistedMulHom L M nx m η).app (U x)) :=
    injective_app_of_isIso_restrictFunctor_map (twistedMulHom L M nx m η)
      ((L.npow nx).obj.nonvanishingLocus η) (U x) hUη.symm.le
  exact hinj hres

/-- **Ample twisted section torsion-freeness.** If `L : InvertibleSheaf X` is ample, then for every
`M : X.Modules`, `twistedSections L M` is `S_+`-torsion-free over `n ↦ Γ((L.npow n).obj, ⊤)`. -/
theorem isIrrelevantTorsionFree_twistedSections_of_isAmple
    {L : InvertibleSheaf X} (hL : L.IsAmple) (M : X.Modules) :
    DirectSum.IsIrrelevantTorsionFree Γ(X, ⊤) (fun n : ℕ ↦ Γ((L.npow n).obj, ⊤))
      (twistedSections L M) :=
  isIrrelevantTorsionFree_of_isAsymptoticallyBasePointFree hL.isAsymptoticallyBasePointFree M

/-- Twisted global sections along `InvertibleSheaf.trivial X` are `S_+`-torsion-free for every
`M : X.Modules` on every scheme `X`. -/
theorem isIrrelevantTorsionFree_twistedSections_trivial (M : X.Modules) :
    DirectSum.IsIrrelevantTorsionFree Γ(X, ⊤)
      (fun n : ℕ ↦ Γ(((InvertibleSheaf.trivial X).npow n).obj, ⊤))
      (twistedSections (InvertibleSheaf.trivial X) M) :=
  isIrrelevantTorsionFree_of_isAsymptoticallyBasePointFree
    (InvertibleSheaf.isAsymptoticallyBasePointFree_trivial X) M
end AmpleTorsionFreeness
end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.projectiveLine
section ProjectiveLineWitnesses
/-- Bundled twisting invertible sheaf `𝒪_{ℙ¹_R}(d)` (`d : ℤ`) on `projectiveLine R`. -/
noncomputable def twistingSheaf (R : Type u) [CommRing R] (d : ℤ) :
    InvertibleSheaf (projectiveLine R) :=
  ⟨Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) d, inferInstance⟩

/-- Definitional unfolding of `projectiveLine.twistingSheaf R d`. -/
theorem twistingSheaf_def (R : Type u) [CommRing R] (d : ℤ) : twistingSheaf R d =
    ⟨Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) d, inferInstance⟩ :=
  by rfl

/-- Underlying `𝒪_{ℙ¹_R}`-module of `projectiveLine.twistingSheaf R d`. -/
@[simp, grind =] theorem twistingSheaf_obj (R : Type u) [CommRing R] (d : ℤ) :
    (twistingSheaf R d).obj =
      Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) d := by rfl

variable (K : Type u) [Field K]

/-- On `ℙ¹_K` over any field `K`, `twistingSheaf K 1` (`𝒪_{ℙ¹_K}(1)`) is ample. -/
theorem isAmple_twistingSheaf_one_bundle : (twistingSheaf K 1).IsAmple :=
  InvertibleSheaf.isAmple_iff.mpr (isAmple_twistingSheaf_one K)

/-- **For every `𝒪_{ℙ¹_K}`-module `M`, `twistedSections (twistingSheaf K 1) M` on `ℙ¹_K` is
`S_+`-torsion-free.** -/
theorem isIrrelevantTorsionFree_twistedSections_one (M : (projectiveLine K).Modules) :
    DirectSum.IsIrrelevantTorsionFree Γ(projectiveLine K, ⊤)
      (fun n : ℕ ↦ Γ(((twistingSheaf K 1).npow n).obj, ⊤))
      (Scheme.Modules.twistedSections (twistingSheaf K 1) M) :=
  Scheme.Modules.isIrrelevantTorsionFree_twistedSections_of_isAmple
    (isAmple_twistingSheaf_one_bundle K) M

private lemma nontrivial_npow_twistingSheaf_one (n : ℕ) :
    Nontrivial Γ(((twistingSheaf K 1).npow n).obj, ⊤) := by
  let 𝒜 := SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)
  let s₀ : Γ((twistingSheaf K 1).obj, ⊤) :=
    Proj.toTwistingSheaf 𝒜 (rfl : ((1 : ℕ) : ℤ) = 1) ⊤ ⟨coord K 0, coord_mem K 0⟩
  let sn : Γ(((twistingSheaf K 1).npow n).obj, ⊤) := (twistingSheaf K 1).npowSection n ⊤ s₀
  refine ⟨⟨sn, 0, fun h0 ↦ ?_⟩⟩
  let p₀ : Spec (.of (Polynomial K)) :=
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K))) default
  let x₀ : projectiveLine K := (polynomialChartι K 0).base p₀
  have hx₀ : x₀ ∈ ((twistingSheaf K 1).npow n).obj.nonvanishingLocus sn := by
    rcases n.eq_zero_or_pos with rfl | hn
    · rw [(twistingSheaf K 1).nonvanishingLocus_npowSection_zero]; exact Opens.mem_top x₀
    · rw [(twistingSheaf K 1).nonvanishingLocus_npowSection_of_pos hn]
      have hcov : ⨆ i : ULift.{u} (Fin 2), Proj.basicOpen 𝒜 (coord K i.down) = ⊤ := by
        simpa only [iSup_ulift] using iSup_basicOpen_coord_eq_top K
      have hloc : (twistingSheaf K 1).obj.nonvanishingLocus s₀ =
          (polynomialChartι K 0).opensRange :=
        (Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf
          (fun i : ULift.{u} (Fin 2) ↦ coord K i.down) (fun i ↦ coord_mem K i.down) hcov 1
          ⟨coord K 0, coord_mem K 0⟩).trans (opensRange_polynomialChartι K 0).symm
      rw [hloc]; exact ⟨p₀, rfl⟩
  rw [h0, Scheme.Modules.nonvanishingLocus_zero] at hx₀; exact hx₀

/-- **Every nonnegative graded piece (`n : ℕ`) of `Γ_*(ℙ¹_K, 𝒪_{ℙ¹_K}; 𝒪_{ℙ¹_K}(1))` is
nontrivial.** -/
theorem nontrivial_twistedSections_unit_one_nat (n : ℕ) :
    Nontrivial (Scheme.Modules.twistedSections (twistingSheaf K 1) (𝟙_ (projectiveLine K).Modules)
      (n : ℤ)) := by
  have : Nontrivial Γ(((twistingSheaf K 1).zpow (n : ℤ)).obj, ⊤) := by
    rw [(twistingSheaf K 1).zpow_natCast n]; exact nontrivial_npow_twistingSheaf_one K n
  exact (Scheme.Modules.twistedSectionsUnitEquiv (twistingSheaf K 1) (n : ℤ)).toEquiv.nontrivial

/-- **Positive truncation (`m₀ = 1`) on `ℙ¹_K` is an asymptotic isomorphism.** -/
theorem isAsymptoticIso_truncGeInclusion_one :
    (DirectSum.truncGeInclusion (k := Γ(projectiveLine K, ⊤))
      (H := fun n : ℕ ↦ Γ(((twistingSheaf K 1).npow n).obj, ⊤))
      (M := Scheme.Modules.twistedSections (twistingSheaf K 1) (𝟙_ (projectiveLine K).Modules))
      1).IsAsymptoticIso := DirectSum.isAsymptoticIso_truncGeInclusion 1

/-- Negative witness on `ℙ¹_K`: the zero homomorphism on `Γ_*(ℙ¹_K, 𝒪_{ℙ¹_K}; 𝒪_{ℙ¹_K}(1))` fails
`IsAsymptoticIso`. -/
theorem not_isAsymptoticIso_zero_twistingSheaf_one :
    ¬ DirectSum.GradedSectionHom.IsAsymptoticIso
      (0 : DirectSum.GradedSectionHom Γ(projectiveLine K, ⊤)
        (fun n : ℕ ↦ Γ(((twistingSheaf K 1).npow n).obj, ⊤))
        (Scheme.Modules.twistedSections (twistingSheaf K 1) (𝟙_ (projectiveLine K).Modules))
        (Scheme.Modules.twistedSections (twistingSheaf K 1) (𝟙_ (projectiveLine K).Modules))) := by
  rw [DirectSum.GradedSectionHom.isAsymptoticIso_iff]
  rintro ⟨m₀, hm₀⟩; let n : ℕ := m₀.toNat
  have : Nontrivial (Scheme.Modules.twistedSections (twistingSheaf K 1)
      (𝟙_ (projectiveLine K).Modules) (n : ℤ)) := nontrivial_twistedSections_unit_one_nat K n
  obtain ⟨y, hy⟩ := exists_ne (0 : Scheme.Modules.twistedSections (twistingSheaf K 1)
    (𝟙_ (projectiveLine K).Modules) (n : ℤ))
  obtain ⟨x, hx⟩ := (hm₀ (n : ℤ) (by omega)).2 y; exact hy hx.symm

/-- **The positive truncation `Γ_{\ge 1}(ℙ¹_K, 𝒪_{ℙ¹_K}; 𝒪_{ℙ¹_K}(1))` is `S_+`-torsion-free.** -/
theorem isIrrelevantTorsionFree_gradedTruncGe_one :
    DirectSum.IsIrrelevantTorsionFree Γ(projectiveLine K, ⊤)
      (fun n : ℕ ↦ Γ(((twistingSheaf K 1).npow n).obj, ⊤))
      (DirectSum.GradedTruncGe
        (Scheme.Modules.twistedSections (twistingSheaf K 1) (𝟙_ (projectiveLine K).Modules)) 1) :=
  DirectSum.isIrrelevantTorsionFree_gradedTruncGe 1
    (isIrrelevantTorsionFree_twistedSections_one K (𝟙_ (projectiveLine K).Modules))

/-- **The positive truncation inclusion `Γ_{\ge 1} ↪ Γ_*` on `ℙ¹_K` fails `IsIrrelevantClosed`.** -/
theorem not_isIrrelevantClosed_truncGeInclusion_one :
    ¬ (DirectSum.truncGeInclusion (k := Γ(projectiveLine K, ⊤))
      (H := fun n : ℕ ↦ Γ(((twistingSheaf K 1).npow n).obj, ⊤))
      (M := Scheme.Modules.twistedSections (twistingSheaf K 1) (𝟙_ (projectiveLine K).Modules))
      1).IsIrrelevantClosed := by
  have : Nontrivial (Scheme.Modules.twistedSections (twistingSheaf K 1)
      (𝟙_ (projectiveLine K).Modules) (1 - 1)) := by
    simpa using nontrivial_twistedSections_unit_one_nat K 0
  exact DirectSum.not_isIrrelevantClosed_truncGeInclusion 1

/-- **The positive truncation inclusion `Γ_{\ge 1} ↪ Γ_*` on `ℙ¹_K` is not saturated.** -/
theorem not_isSaturatedHom_truncGeInclusion_one :
    ¬ (DirectSum.truncGeInclusion (k := Γ(projectiveLine K, ⊤))
      (H := fun n : ℕ ↦ Γ(((twistingSheaf K 1).npow n).obj, ⊤))
      (M := Scheme.Modules.twistedSections (twistingSheaf K 1) (𝟙_ (projectiveLine K).Modules))
      1).IsSaturatedHom := fun hsat ↦
    not_isIrrelevantClosed_truncGeInclusion_one K
      ((DirectSum.GradedSectionHom.isSaturatedHom_iff.mp hsat).2.1)

private lemma nonempty_npow_neg_one_iso {d : ℕ} :
    Nonempty (((twistingSheaf K (-1)).npow d).obj ≅ (twistingSheaf K (-(d : ℤ))).obj) := by
  let 𝒜 := SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)
  have hcov : ⨆ i : ULift.{u} (Fin 2), Proj.basicOpen 𝒜 (coord K i.down) = ⊤ := by
    simpa only [iSup_ulift] using iSup_basicOpen_coord_eq_top K
  refine LineBundleClass.mk_eq_mk_iff.mp ?_
  rw [(twistingSheaf K (-1)).mk_npow, twistingSheaf_def, twistingSheaf_def,
    Proj.lineBundleClass_twistingSheaf_eq_zpow (fun i : ULift.{u} (Fin 2) ↦ coord K i.down)
      (fun i ↦ coord_mem K i.down) hcov (-1),
    Proj.lineBundleClass_twistingSheaf_eq_zpow (fun i : ULift.{u} (Fin 2) ↦ coord K i.down)
      (fun i ↦ coord_mem K i.down) hcov (-(d : ℤ)),
    ← zpow_natCast, ← zpow_mul, neg_one_mul]

private lemma npow_twistingSheaf_neg_one_eq_zero {d : ℕ} (hd : 0 < d)
    (s : Γ(((twistingSheaf K (-1)).npow d).obj, ⊤)) : s = 0 := by
  obtain ⟨e⟩ := nonempty_npow_neg_one_iso K (d := d)
  have hneg : -(d : ℤ) < 0 := neg_lt_zero.mpr (Int.natCast_pos.mpr hd)
  have hes : e.hom.app ⊤ s = 0 :=
    TauCeti.SymmetricAlgebra.twistingSheaf_top_eq_zero_of_neg hneg (Pi.basisFun K (Fin 2))
      (e.hom.app ⊤ s)
  exact (Scheme.Modules.sectionsLinearEquiv e ⊤).injective (by simpa using hes)

/-- Negative witness on `ℙ¹_K`: `𝒪_{ℙ¹_K}(-1)` fails `IsAsymptoticallyBasePointFree`. -/
theorem not_isAsymptoticallyBasePointFree_neg_one :
    ¬ (twistingSheaf K (-1)).IsAsymptoticallyBasePointFree := by
  rintro habpf; obtain ⟨d, hd, σ, hxσ⟩ := habpf (infinity K)
  rw [npow_twistingSheaf_neg_one_eq_zero K hd σ, Scheme.Modules.nonvanishingLocus_zero] at hxσ
  exact hxσ

/-- Negative witness on `ℙ¹_K`: `twistedSections (twistingSheaf K (-1)) (𝟙_ _)` fails
`IsIrrelevantTorsionFree`. -/
theorem not_isIrrelevantTorsionFree_neg_one :
    ¬ DirectSum.IsIrrelevantTorsionFree Γ(projectiveLine K, ⊤)
      (fun n : ℕ ↦ Γ(((twistingSheaf K (-1)).npow n).obj, ⊤))
      (Scheme.Modules.twistedSections (twistingSheaf K (-1)) (𝟙_ (projectiveLine K).Modules)) := by
  rw [DirectSum.isIrrelevantTorsionFree_iff]; intro htf
  have : Nontrivial (Scheme.Modules.twistedSections (twistingSheaf K (-1))
      (𝟙_ (projectiveLine K).Modules) 0) := by
    have : Nontrivial Γ(((twistingSheaf K (-1)).zpow 0).obj, ⊤) := by
      rw [(twistingSheaf K (-1)).zpow_zero, ← (twistingSheaf K 1).npow_zero]
      exact nontrivial_npow_twistingSheaf_one K 0
    exact (Scheme.Modules.twistedSectionsUnitEquiv (twistingSheaf K (-1)) 0).toEquiv.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : Scheme.Modules.twistedSections (twistingSheaf K (-1))
    (𝟙_ (projectiveLine K).Modules) 0)
  refine hx (htf 0 x 1 Nat.one_pos fun n hn s ↦ ?_)
  rw [npow_twistingSheaf_neg_one_eq_zero K hn s, map_zero, LinearMap.zero_apply]
end ProjectiveLineWitnesses
end TauCeti.AlgebraicGeometry.projectiveLine

end
