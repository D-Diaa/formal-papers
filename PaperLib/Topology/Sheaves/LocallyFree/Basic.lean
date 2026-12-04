module

public import PaperLib.Topology.Sheaves.FineSheaf
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.CategoryTheory.Sites.ConcreteSheafification
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Over
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Submodule

import Mathlib.CategoryTheory.Sites.CoversTop.Over
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocalIsomorphism

/-!
# Locally Free Sheaves of Modules, Free-Product Comparisons, and Monomorphism Ranges

API for locally free sheaves of modules of constant type or rank over an arbitrary (possibly
non-commutative) sheaf of rings `R` on a site `(C, J)` and on `X : TopCat.{u}` (`R : X.Sheaf
RingCat.{u}`), built on Mathlib's `SheafOfModules` and `TauCeti`'s biproducts and slice APIs.

## Main declarations

- **Transport**: `over_unit`, `isZero_free_fin_zero`, `freeEquivIso`, `overFreeIso`,
  `overMapFreeIso`, `overIsoFreeOfHom`, `overIteratedIsoFree`, `overIsoFreeOfIterated`.
- **Locally free**: `IsLocallyFreeOfType`, `IsLocallyFreeOfRank`, `isLocallyFreeOfType_def`,
  `of_coversTop`, `isLocallyFreeOfType_iff_exists_coversTop`, `of_iso`/`congr`, `of_equiv`/
  `congr_equiv`, `isLocallyFreeOfType_free`, `isLocallyFreeOfRank_unit`, `over`,
  `of_coversTop_over`, `isLocallyFree`, `coversTop_opens_iff_iSup_eq_top`,
  `isLocallyFreeOfType_iff`, `isLocallyFreeOfType_iff_exists_cover`, `of_iSup_eq_top`,
  `isLocallyFreeOfType_over_iff`, `exists_finite_trivializing_cover`.
- **Products & gluing**: `piEvalEquiv`, `piEquivIso`, `piProdIso`, `countableProductUnit`,
  `countableProductUnitEvalEquiv`, `natProdFinEquiv`, `freeIsoPiUnit`, `freeEvalEquiv`,
  `freeFinEvalEquiv`, `countableProductBlockIso`, `finiteProductBlockIso`, `freeToPiUnit`,
  `countableFreeToCountableProductUnit`, `freeMap_mono_of_injective`, `freeFinToCountableFree`,
  `isIso_of_glued_free`, `overFreeIsoOfPairwiseDisjoint`.
- **Monomorphism ranges**: `injective_app_of_mono`, `mono_of_injective_app`, `mono_iff_injective`,
  `rangeSubmodule`, `mem_rangeSubmodule_iff`, `rangeIso`, `rangeIso_hom_ι`.
- **Witnesses**: `not_isLocallyFreeOfRank_zero_of_nontrivial`,
  `nontrivial_continuousRealRingSheaf_of_mem`, `isLocallyFreeOfRank_unit_continuousReal_real`,
  `not_isLocallyFreeOfRank_zero_continuousReal_real`,
  `exists_nontrivial_isLocallyFreeOfRank_and_not`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace ZeroObject

universe u v u₁ v₁

namespace SheafOfModules

noncomputable section

private lemma heq_val_app_eqToHom_comp {D : Type*} [Category D] {K : GrothendieckTopology D}
    {S : Sheaf K RingCat.{u}} {A A' B B' : SheafOfModules.{u} S} (hA : A' = A) (hB : B = B')
    (g : A ⟶ B) (U : Dᵒᵖ) (x' : A'.val.obj U) (x : A.val.obj U) (hx : HEq x' x) :
    HEq ((eqToHom hA ≫ g ≫ eqToHom hB).val.app U x') (g.val.app U x) := by
  subst hA; subst hB; cases hx; simp

/-! ### Open restriction (`over`) and free-sheaf transport -/

section SiteAPI

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}

/-- The restriction of `unit R` to `Over U` is `unit (R.over U)`. -/
lemma over_unit (U : C) : (unit R).over U = unit (R.over U) := rfl

section FreeEquiv
variable [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The free sheaf of modules on `ULift.{u} (Fin 0)` is a zero object. -/
theorem isZero_free_fin_zero : IsZero (free (R := R) (ULift.{u} (Fin 0))) :=
  TauCeti.SheafOfModules.isZero_free (S := R) (ULift.{u} (Fin 0))

/-- An equivalence of index types induces a canonical isomorphism of free sheaves of modules. -/
def freeEquivIso {κ₁ κ₂ : Type u} (e : κ₁ ≃ κ₂) : free (R := R) κ₁ ≅ free (R := R) κ₂ where
  hom := freeMap e
  inv := freeMap e.symm
  hom_inv_id := Cofan.IsColimit.hom_ext (isColimitFreeCofan κ₁) _ _ fun i ↦ by
    change ιFree i ≫ freeMap e ≫ freeMap e.symm = ιFree i ≫ 𝟙 _
    rw [Category.comp_id, ← Category.assoc, ιFree_freeMap, ιFree_freeMap, e.symm_apply_apply]
  inv_hom_id := Cofan.IsColimit.hom_ext (isColimitFreeCofan κ₂) _ _ fun j ↦ by
    change ιFree j ≫ freeMap e.symm ≫ freeMap e = ιFree j ≫ 𝟙 _
    rw [Category.comp_id, ← Category.assoc, ιFree_freeMap, ιFree_freeMap, e.apply_symm_apply]

@[reassoc (attr := simp)] lemma ιFree_freeEquivIso_hom {κ₁ κ₂ : Type u} (e : κ₁ ≃ κ₂) (i : κ₁) :
    ιFree (R := R) i ≫ (freeEquivIso (R := R) e).hom = ιFree (e i) := ιFree_freeMap e i

@[reassoc (attr := simp)] lemma ιFree_freeEquivIso_inv {κ₁ κ₂ : Type u} (e : κ₁ ≃ κ₂) (j : κ₂) :
    ιFree (R := R) j ≫ (freeEquivIso (R := R) e).inv = ιFree (e.symm j) := ιFree_freeMap e.symm j

section OverFree
variable [HasBinaryProducts C] (U : C) (κ : Type u)
  [HasWeakSheafify (J.over U) AddCommGrpCat.{u}]
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Restriction to `Over U` preserves free sheaves on an arbitrary index type `κ`. -/
def overFreeIso : (free (R := R) κ).over U ≅ free (R := R.over U) κ :=
  have : (overFunctor.{u} R U).IsLeftAdjoint :=
    inferInstanceAs (Functor.IsLeftAdjoint (pushforward.{u} (𝟙 (R.over U))))
  (isColimitOfPreserves (overFunctor.{u} R U)
    (isColimitFreeCofan (R := R) κ)).coconePointsIsoOfNatIso
    (isColimitFreeCofan (R := R.over U) κ) (Discrete.natIso fun _ ↦ eqToIso (over_unit (R := R) U))

@[reassoc (attr := simp)] lemma over_ιFree_overFreeIso_hom (i : κ) :
    (ιFree (R := R) i).over U ≫ (overFreeIso (R := R) U κ).hom =
      eqToHom (over_unit (R := R) U) ≫ ιFree (R := R.over U) i :=
  have : (overFunctor.{u} R U).IsLeftAdjoint :=
    inferInstanceAs (Functor.IsLeftAdjoint (pushforward.{u} (𝟙 (R.over U))))
  IsColimit.ι_map (isColimitOfPreserves (overFunctor.{u} R U) (isColimitFreeCofan (R := R) κ))
    (freeCofan (R := R.over U) κ)
    (Discrete.natTrans fun _ ↦ eqToHom (over_unit (R := R) U)) (Discrete.mk i)

@[reassoc (attr := simp)] lemma ιFree_overFreeIso_inv (i : κ) :
    ιFree (R := R.over U) i ≫ (overFreeIso (R := R) U κ).inv =
      eqToHom (over_unit (R := R) U).symm ≫ (ιFree (R := R) i).over U := by
  rw [Iso.comp_inv_eq, Category.assoc, over_ιFree_overFreeIso_hom, ← Category.assoc,
    eqToHom_trans, eqToHom_refl, Category.id_comp]

private lemma overFreeIso_inv_over_eval {M : SheafOfModules.{u} R} (φ : free (R := R) κ ⟶ M)
    (k : κ) :
    ((M.over U).freeHomEquiv ((overFreeIso (R := R) U κ).inv ≫ φ.over U) k).eval
        (op (Over.mk (𝟙 U))) = (M.freeHomEquiv φ k).eval (op U) := by
  change ((ιFree k ≫ (overFreeIso (R := R) U κ).inv ≫ φ.over U).val.app (op (Over.mk (𝟙 U))))
      (1 : R.obj.obj (op U)) = _
  rw [← Category.assoc, ιFree_overFreeIso_inv, Category.assoc,
    show eqToHom (over_unit (R := R) U).symm ≫ (ιFree k).over U ≫ φ.over U =
      eqToHom (over_unit (R := R) U).symm ≫ ((ιFree k).over U ≫ φ.over U) ≫ eqToHom rfl by simp]
  exact eq_of_heq (heq_val_app_eqToHom_comp (over_unit (R := R) U).symm rfl
    ((ιFree k).over U ≫ φ.over U) (op (Over.mk (𝟙 U)))
    (1 : R.obj.obj (op U)) (1 : R.obj.obj (op U)) HEq.rfl)

end OverFree
end FreeEquiv

section OverMapFree
variable [HasPullbacks C] {V U : C} (f : V ⟶ U)
  [HasWeakSheafify (J.over U) AddCommGrpCat.{u}]
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify (J.over V) AddCommGrpCat.{u}]
  [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Pushforward along `Over.map f` sends `free κ` over `U` to `free κ` over `V`. -/
def overMapFreeIso (κ : Type u) :
    (overMap.{u} R f).obj (free (R := R.over U) κ) ≅ free (R := R.over V) κ :=
  (isColimitOfPreserves (overMap.{u} R f)
    (isColimitFreeCofan (R := R.over U) κ)).coconePointsIsoOfNatIso
    (isColimitFreeCofan (R := R.over V) κ) (Discrete.natIso fun _ ↦ overMapUnitIso f)

/-- A trivialization `M.over U ≅ free κ` restricts along any `f : V ⟶ U` to `M.over V ≅ free κ`. -/
def overIsoFreeOfHom {M : SheafOfModules.{u} R} {κ : Type u}
    (e : M.over U ≅ free (R := R.over U) κ) : M.over V ≅ free (R := R.over V) κ :=
  ((overFunctorMap.{u} R f).app M).symm ≪≫ (overMap.{u} R f).mapIso e ≪≫ overMapFreeIso f κ

end OverMapFree

section IteratedSlice
variable {U : C} (V : Over U)
  [HasWeakSheafify (J.over V.left) AddCommGrpCat.{u}]
  [(J.over V.left).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify ((J.over U).over V) AddCommGrpCat.{u}]
  [((J.over U).over V).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Transport a trivialization on `V.left` to the iterated slice `(M.over U).over V`. -/
def overIteratedIsoFree {M : SheafOfModules.{u} R} {κ : Type u}
    (e : M.over V.left ≅ free (R := R.over V.left) κ) :
    (M.over U).over V ≅ free (R := (R.over U).over V) κ :=
  let eqv := Sheaf.iteratedSliceEquivalence.{u} R V
  have hobj : (M.over U).over V = eqv.functor.obj (M.over V.left) := by
    rw [Sheaf.iteratedSliceEquivalence_functor]; rfl
  have hunit : eqv.functor.obj (unit (R.over V.left)) = unit ((R.over U).over V) := by
    rw [Sheaf.iteratedSliceEquivalence_functor]; rfl
  have hcolim : IsColimit (eqv.functor.mapCocone (freeCofan (R := R.over V.left) κ)) :=
    (eqv.toAdjunction.leftAdjoint_preservesColimits.preservesColimitsOfShape.preservesColimit
      |>.preserves (isColimitFreeCofan (R := R.over V.left) κ)).some
  eqToIso hobj ≪≫ eqv.functor.mapIso e ≪≫
    hcolim.coconePointsIsoOfNatIso (isColimitFreeCofan (R := (R.over U).over V) κ)
      (Discrete.natIso fun _ ↦ eqToIso hunit)

/-- Transport a trivialization on the iterated slice `(M.over U).over V` back to `M.over V.left`. -/
def overIsoFreeOfIterated {M : SheafOfModules.{u} R} {κ : Type u}
    (e : (M.over U).over V ≅ free (R := (R.over U).over V) κ) :
    M.over V.left ≅ free (R := R.over V.left) κ :=
  let eqv := Sheaf.iteratedSliceEquivalence.{u} R V
  have hcolim : IsColimit (eqv.inverse.mapCocone (freeCofan (R := (R.over U).over V) κ)) :=
    (eqv.symm.toAdjunction.leftAdjoint_preservesColimits.preservesColimitsOfShape.preservesColimit
      |>.preserves (isColimitFreeCofan (R := (R.over U).over V) κ)).some
  (Sheaf.iteratedSliceEquivalenceInverseObjIso R V M).symm ≪≫ eqv.inverse.mapIso e ≪≫
    hcolim.coconePointsIsoOfNatIso (isColimitFreeCofan (R := R.over V.left) κ)
      (Discrete.natIso fun _ ↦ (Sheaf.iteratedSliceEquivalenceUnitSheafIso R V).symm)

private lemma overIteratedIsoFree_inv_eval {M : SheafOfModules.{u} R} {κ : Type u}
    (e : M.over V.left ≅ free (R := R.over V.left) κ) (k : κ) :
    ((M.over U).over V |>.freeHomEquiv (overIteratedIsoFree (R := R) V e).inv k).eval
        (op (Over.mk (𝟙 V))) =
      M.overSectionsEquiv V.left (sectionsMap e.inv (freeSection k)) := by
  let eqv := Sheaf.iteratedSliceEquivalence.{u} R V
  let G := pushforward.{u} (F := (Over.iteratedSliceEquiv V).functor)
    (S := (R.over U).over V) (R := R.over V.left) (𝟙 _)
  have hG : eqv.functor = G := Sheaf.iteratedSliceEquivalence_functor R V
  have hobj : (M.over U).over V = eqv.functor.obj (M.over V.left) := by rw [hG]; rfl
  have hunit : eqv.functor.obj (unit (R.over V.left)) = unit ((R.over U).over V) := by rw [hG]; rfl
  have hι : ιFree k ≫ (overIteratedIsoFree (R := R) V e).inv =
      eqToHom hunit.symm ≫ eqv.functor.map (ιFree k ≫ e.inv) ≫ eqToHom hobj.symm := by
    let hc : IsColimit (eqv.functor.mapCocone (freeCofan (R := R.over V.left) κ)) :=
      (eqv.toAdjunction.leftAdjoint_preservesColimits.preservesColimitsOfShape.preservesColimit
        |>.preserves (isColimitFreeCofan (R := R.over V.left) κ)).some
    let ec : eqv.functor.obj (free (R := R.over V.left) κ) ≅ free (R := (R.over U).over V) κ :=
      hc.coconePointsIsoOfNatIso (isColimitFreeCofan _) (Discrete.natIso fun _ ↦ eqToIso hunit)
    have h1 : eqv.functor.map (ιFree (R := R.over V.left) k ≫ e.inv) ≫ eqv.functor.map e.hom =
        eqv.functor.map (ιFree (R := R.over V.left) k) := by
      rw [← eqv.functor.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hmap : eqv.functor.map (ιFree (R := R.over V.left) k) ≫ ec.hom =
        eqToHom hunit ≫ ιFree (R := (R.over U).over V) k :=
      IsColimit.ι_map hc (freeCofan _) (Discrete.natTrans fun _ ↦ eqToHom hunit) (Discrete.mk k)
    rw [Iso.comp_inv_eq, show (overIteratedIsoFree (R := R) V e).hom =
      eqToHom hobj ≫ eqv.functor.map e.hom ≫ ec.hom from rfl]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (eqv.functor.map (ιFree k ≫ e.inv)), h1, hmap,
      ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  have hpush (F : SheafOfModules.{u} (R.over V.left) ⥤ SheafOfModules.{u} ((R.over U).over V))
      (hF : F = G) (h1 : F.obj (unit (R.over V.left)) = unit ((R.over U).over V))
      (h2 : (M.over U).over V = F.obj (M.over V.left)) (g : unit (R.over V.left) ⟶ M.over V.left) :
      ((eqToHom h1.symm ≫ F.map g ≫ eqToHom h2.symm).val.app (op (Over.mk (𝟙 V))))
        (1 : R.obj.obj (op V.left)) =
      g.val.app (op (Over.mk (𝟙 V.left))) (1 : R.obj.obj (op V.left)) := by
    subst hF
    exact eq_of_heq (heq_val_app_eqToHom_comp h1.symm h2.symm (G.map g)
      (op (Over.mk (𝟙 V))) (1 : R.obj.obj (op V.left)) (1 : R.obj.obj (op V.left)) HEq.rfl)
  change ((ιFree k ≫ (overIteratedIsoFree (R := R) V e).inv).val.app (op (Over.mk (𝟙 V))))
      (1 : R.obj.obj (op V.left)) = _
  rw [hι, hpush eqv.functor hG hunit hobj (ιFree k ≫ e.inv), overSectionsEquiv_apply]
  exact congrArg (fun s ↦ s.eval (op (Over.mk (𝟙 V.left))))
    (unitHomEquiv_comp_apply (ιFree (R := R.over V.left) k) e.inv)

end IteratedSlice

/-! ### Universe-free locally free predicates -/

section LocallyFreeOfType
variable [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{u}]
  [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- A sheaf of modules `M` over `R` is *locally free of type `κ`* if the objects `U : C` on which
`M.over U ≅ free (R := R.over U) κ` form a covering family of the terminal object for `J`. -/
def IsLocallyFreeOfType (M : SheafOfModules.{u} R) (κ : Type u) : Prop :=
  J.CoversTop (fun U : {U : C // Nonempty (M.over U ≅ free (R := R.over U) κ)} ↦ U.1)

/-- Definitional expansion of `SheafOfModules.IsLocallyFreeOfType`. -/
theorem isLocallyFreeOfType_def (M : SheafOfModules.{u} R) (κ : Type u) :
    M.IsLocallyFreeOfType κ ↔
      J.CoversTop (fun U : {U : C // Nonempty (M.over U ≅ free (R := R.over U) κ)} ↦ U.1) :=
  Iff.rfl

/-- A sheaf of modules `M` is *locally free of rank `n`* if locally free of type `ULift (Fin n)`. -/
abbrev IsLocallyFreeOfRank (M : SheafOfModules.{u} R) (n : ℕ) : Prop :=
  M.IsLocallyFreeOfType (ULift.{u} (Fin n))

variable {M N : SheafOfModules.{u} R} {κ κ₁ κ₂ : Type u} {n : ℕ}

/-- Any covering family of objects on which `M` is free of type `κ` witnesses local freeness. -/
theorem IsLocallyFreeOfType.of_coversTop {ι : Type*} {U : ι → C} (hU : J.CoversTop U)
    (he : ∀ i : ι, Nonempty (M.over (U i) ≅ free (R := R.over (U i)) κ)) :
    M.IsLocallyFreeOfType κ := fun W ↦
  J.superset_covering (fun _ _ hf ↦ by obtain ⟨i, ⟨g⟩⟩ := hf; exact ⟨⟨U i, he i⟩, ⟨g⟩⟩) (hU W)

/-- `M.IsLocallyFreeOfType κ` iff a `J`-covering family trivializes `M` of type `κ`. -/
theorem isLocallyFreeOfType_iff_exists_coversTop :
    M.IsLocallyFreeOfType κ ↔
      ∃ (ι : Type u₁) (U : ι → C), J.CoversTop U ∧
        ∀ i : ι, Nonempty (M.over (U i) ≅ free (R := R.over (U i)) κ) :=
  ⟨fun h ↦ ⟨_, _, h, fun U ↦ U.2⟩, fun ⟨_, _, hU, he⟩ ↦ .of_coversTop hU he⟩

/-- Local freeness of type `κ` transfers across isomorphisms. -/
theorem IsLocallyFreeOfType.of_iso (h : M.IsLocallyFreeOfType κ) (e : M ≅ N) :
    N.IsLocallyFreeOfType κ :=
  .of_coversTop h fun U ↦ ⟨((overFunctor R U.1).mapIso e).symm ≪≫ U.2.some⟩

/-- Isomorphic sheaves of modules share `IsLocallyFreeOfType`. -/
theorem isLocallyFreeOfType_congr (e : M ≅ N) :
    M.IsLocallyFreeOfType κ ↔ N.IsLocallyFreeOfType κ := ⟨(·.of_iso e), (·.of_iso e.symm)⟩

/-- Local freeness of rank `n` transfers across isomorphisms. -/
theorem IsLocallyFreeOfRank.of_iso (h : M.IsLocallyFreeOfRank n) (e : M ≅ N) :
    N.IsLocallyFreeOfRank n := IsLocallyFreeOfType.of_iso h e

/-- Isomorphic sheaves of modules share `IsLocallyFreeOfRank`. -/
theorem isLocallyFreeOfRank_congr (e : M ≅ N) :
    M.IsLocallyFreeOfRank n ↔ N.IsLocallyFreeOfRank n := isLocallyFreeOfType_congr e

/-- Equivalent index types preserve `IsLocallyFreeOfType`. -/
theorem IsLocallyFreeOfType.of_equiv (h : M.IsLocallyFreeOfType κ₁) (e : κ₁ ≃ κ₂) :
    M.IsLocallyFreeOfType κ₂ := .of_coversTop h fun U ↦ ⟨U.2.some ≪≫ freeEquivIso e⟩

/-- Congruence of `IsLocallyFreeOfType` under index-type equivalence. -/
theorem isLocallyFreeOfType_congr_equiv (e : κ₁ ≃ κ₂) :
    M.IsLocallyFreeOfType κ₁ ↔ M.IsLocallyFreeOfType κ₂ := ⟨(·.of_equiv e), (·.of_equiv e.symm)⟩

/-- A free sheaf of modules on `κ` is locally free of type `κ`. -/
theorem isLocallyFreeOfType_free [HasBinaryProducts C]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (κ : Type u) : (free (R := R) κ).IsLocallyFreeOfType κ :=
  .of_coversTop (U := (id : C → C))
    (fun W ↦ J.superset_covering (fun Y _ _ ↦ ⟨Y, ⟨𝟙 Y⟩⟩) (J.top_mem W)) (fun U ↦ ⟨overFreeIso U κ⟩)

/-- The structure sheaf `unit R` is locally free of rank `1`. -/
theorem isLocallyFreeOfRank_unit : (unit R).IsLocallyFreeOfRank 1 :=
  .of_coversTop (U := (id : C → C))
    (fun W ↦ J.superset_covering (fun Y _ _ ↦ ⟨Y, ⟨𝟙 Y⟩⟩) (J.top_mem W)) fun U ↦
    ⟨(TauCeti.SheafOfModules.freePUnitIsoUnit (R.over U)).symm ≪≫
      freeEquivIso ⟨fun _ ↦ ⟨0⟩, fun _ ↦ PUnit.unit, fun _ ↦ rfl, fun _ ↦ Subsingleton.elim _ _⟩⟩

/-- Restricting a locally free sheaf of modules to `Over U` preserves `IsLocallyFreeOfType κ`. -/
theorem IsLocallyFreeOfType.over [HasPullbacks C] (h : M.IsLocallyFreeOfType κ) (U : C)
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) AddCommGrpCat.{u}]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    (M.over U).IsLocallyFreeOfType κ := fun Y ↦ by
  change Sieve.functorPushforward (Over.forget U) _ ∈ J Y.left
  refine J.superset_covering ?_ (h Y.left)
  rintro Z f ⟨W, ⟨g⟩⟩
  let Z' : Over U := Over.mk (f ≫ Y.hom)
  exact ⟨Z', Over.homMk f, 𝟙 Z,
    ⟨⟨Z', ⟨overIteratedIsoFree Z' (overIsoFreeOfHom g W.2.some)⟩⟩, ⟨𝟙 Z'⟩⟩, by simp⟩

/-- Local freeness of type `κ` descends along any covering family `U : ι → C`. -/
theorem IsLocallyFreeOfType.of_coversTop_over {ι : Type*} {U : ι → C} (hU : J.CoversTop U)
    [∀ (i : ι) (V : Over (U i)), HasWeakSheafify ((J.over (U i)).over V) AddCommGrpCat.{u}]
    [∀ (i : ι) (V : Over (U i)),
      ((J.over (U i)).over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hM : ∀ i : ι, (M.over (U i)).IsLocallyFreeOfType κ) : M.IsLocallyFreeOfType κ :=
  .of_coversTop (hU.over hM) fun ⟨_, V, ⟨e⟩⟩ ↦ ⟨overIsoFreeOfIterated V e⟩

/-- Every locally free sheaf of type `κ` satisfies Mathlib's `SheafOfModules.IsLocallyFree`. -/
theorem IsLocallyFreeOfType.isLocallyFree (h : M.IsLocallyFreeOfType κ) : M.IsLocallyFree := by
  let q : M.LocalGeneratorsData :=
    { I := {U : C // Nonempty (M.over U ≅ free (R := R.over U) κ)}, X := Subtype.val,
      coversTop := h, generators U :=
        { I := κ, s := (M.over U.1).freeHomEquiv U.2.some.symm.hom,
          epi := by rw [Equiv.symm_apply_apply]; infer_instance } }
  have : q.IsLocallyFreeData := ⟨fun U ↦ by
    change IsIso ((M.over U.1).freeHomEquiv.symm ((M.over U.1).freeHomEquiv U.2.some.symm.hom))
    rw [Equiv.symm_apply_apply]; infer_instance⟩
  exact q.isLocallyFree

end LocallyFreeOfType

/-! ### Sectionwise product & free equivalences, countable products, and block isomorphisms -/

/-- Explicit linear equivalence between sections of `∏ᶜ F` over `U` and `∀ i, (F i).val.obj U`. -/
def piEvalEquiv {ι : Type u} (F : ι → SheafOfModules.{u} R) (U : Cᵒᵖ) :
    (∏ᶜ F).val.obj U ≃ₗ[R.obj.obj U] (∀ i : ι, (F i).val.obj U) :=
  (PreservesProduct.iso (evaluation R U) F ≪≫ ModuleCat.piIsoPi _).toLinearEquiv

@[simp] lemma piEvalEquiv_apply {ι : Type u} (F : ι → SheafOfModules.{u} R) (U : Cᵒᵖ)
    (s : (∏ᶜ F).val.obj U) (i : ι) : piEvalEquiv F U s i = (Pi.π F i).val.app U s :=
  ConcreteCategory.congr_hom (show (PreservesProduct.iso (evaluation R U) F).hom ≫
      (ModuleCat.piIsoPi fun j ↦ (evaluation R U).obj (F j)).hom ≫
        ModuleCat.ofHom (LinearMap.proj i) = (evaluation R U).map (Pi.π F i) by
    rw [ModuleCat.piIsoPi_hom_ker_subtype, PreservesProduct.iso_hom, piComparison_comp_π]) s

/-- Naturality of `piEvalEquiv` with respect to restriction maps. -/
lemma piEvalEquiv_map {ι : Type u} (F : ι → SheafOfModules.{u} R) {U V : Cᵒᵖ} (g : U ⟶ V)
    (s : (∏ᶜ F).val.obj U) (i : ι) :
    piEvalEquiv F V ((∏ᶜ F).val.map g s) i = (F i).val.map g (piEvalEquiv F U s i) :=
  (piEvalEquiv_apply F V _ i).trans <|
    (PresheafOfModules.naturality_apply (Pi.π F i).val g s).trans <|
      congrArg ((F i).val.map g) (piEvalEquiv_apply F U s i).symm

/-- Reindexing a small product in `SheafOfModules.{u} R` along an equivalence of index types. -/
def piEquivIso {ι₁ ι₂ : Type u} (F : ι₂ → SheafOfModules.{u} R) (e : ι₁ ≃ ι₂) :
    ∏ᶜ (fun i : ι₁ ↦ F (e i)) ≅ ∏ᶜ F where
  hom := Pi.lift fun j ↦ Pi.π (fun i ↦ F (e i)) (e.symm j) ≫ eqToHom (by simp)
  inv := Pi.lift fun i ↦ Pi.π F (e i)
  hom_inv_id := limit.hom_ext fun ⟨i⟩ ↦ by simp
  inv_hom_id := limit.hom_ext fun ⟨j⟩ ↦ by simp

/-- Uncurrying an iterated small product into a single product indexed by the product type. -/
def piProdIso {α β : Type u} (F : α → β → SheafOfModules.{u} R) :
    ∏ᶜ (fun a : α ↦ ∏ᶜ (fun b : β ↦ F a b)) ≅ ∏ᶜ (fun p : α × β ↦ F p.1 p.2) where
  hom := Pi.lift fun p ↦ Pi.π _ p.1 ≫ Pi.π _ p.2
  inv := Pi.lift fun a ↦ Pi.lift fun b ↦ Pi.π (fun p : α × β ↦ F p.1 p.2) (a, b)
  hom_inv_id := limit.hom_ext fun ⟨a⟩ ↦ limit.hom_ext fun ⟨b⟩ ↦ by simp
  inv_hom_id := limit.hom_ext fun ⟨p⟩ ↦ by simp

/-- The countable product `∏ᶜ_{n : ℕ} R` of copies of the structure sheaf `unit R`. -/
def countableProductUnit (R : Sheaf J RingCat.{u}) : SheafOfModules.{u} R :=
  ∏ᶜ (fun _ : ULift.{u} ℕ ↦ unit R)

/-- Definitional expansion of `SheafOfModules.countableProductUnit`. -/
theorem countableProductUnit_def (R : Sheaf J RingCat.{u}) :
    countableProductUnit R = ∏ᶜ (fun _ : ULift.{u} ℕ ↦ unit R) := rfl

/-- Explicit linear equivalence `(countableProductUnit R).val.obj U ≃ₗ (ℕ → R.obj.obj U)`. -/
def countableProductUnitEvalEquiv (U : Cᵒᵖ) :
    (countableProductUnit R).val.obj U ≃ₗ[R.obj.obj U] (ℕ → R.obj.obj U) :=
  (piEvalEquiv (fun _ : ULift.{u} ℕ ↦ unit R) U).trans
    (LinearEquiv.funCongrLeft (R.obj.obj U) (R.obj.obj U) Equiv.ulift.symm)

@[simp] lemma countableProductUnitEvalEquiv_apply (U : Cᵒᵖ)
    (s : (countableProductUnit R).val.obj U) (n : ℕ) :
    countableProductUnitEvalEquiv (R := R) U s n =
      (Pi.π (fun _ : ULift.{u} ℕ ↦ unit R) (ULift.up n)).val.app U s :=
  piEvalEquiv_apply (fun _ : ULift.{u} ℕ ↦ unit R) U s (ULift.up n)

/-- Naturality of `countableProductUnitEvalEquiv` with respect to restriction maps. -/
lemma countableProductUnitEvalEquiv_map {U V : Cᵒᵖ} (g : U ⟶ V)
    (s : (countableProductUnit R).val.obj U) (n : ℕ) :
    countableProductUnitEvalEquiv (R := R) V ((countableProductUnit R).val.map g s) n =
      R.obj.map g (countableProductUnitEvalEquiv (R := R) U s n) :=
  piEvalEquiv_map (fun _ : ULift.{u} ℕ ↦ unit R) g s (ULift.up n)

/-- Standard bijection `ℕ × Fin k ≃ ℕ` sending `(q, r)` to `k * q + r` for `0 < k`. -/
def natProdFinEquiv {k : ℕ} (hk : 0 < k) : ℕ × Fin k ≃ ℕ where
  toFun p := k * p.1 + p.2.val
  invFun m := (m / k, ⟨m % k, Nat.mod_lt m hk⟩)
  left_inv := fun ⟨_, r⟩ ↦ by
    ext <;> simp [Nat.mul_add_div hk, Nat.div_eq_of_lt r.isLt, Nat.mod_eq_of_lt r.isLt]
  right_inv m := Nat.div_add_mod m k

section FreeProducts
variable [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Over an arbitrary (possibly non-commutative) sheaf of rings `R`, `free κ` on a finite type `κ`
is canonically isomorphic to `∏ᶜ (fun _ : κ ↦ unit R)`. -/
def freeIsoPiUnit (κ : Type u) [Finite κ] : free (R := R) κ ≅ ∏ᶜ (fun _ : κ ↦ unit R) :=
  (isColimitFreeCofan (R := R) κ).coconePointUniqueUpToIso (biproduct.isColimit _) ≪≫
    biproduct.isoProduct _

@[reassoc (attr := simp)] lemma ιFree_freeIsoPiUnit_hom_π (κ : Type u) [Finite κ] [DecidableEq κ]
    (i j : κ) : ιFree (R := R) i ≫ (freeIsoPiUnit (R := R) κ).hom ≫
      Pi.π (fun _ : κ ↦ unit R) j = if i = j then 𝟙 (unit R) else 0 := by
  let e₁ : free (R := R) κ ≅ ⨁ (fun _ : κ ↦ unit R) :=
    (isColimitFreeCofan (R := R) κ).coconePointUniqueUpToIso (biproduct.isColimit _)
  have h1 : ιFree (R := R) i ≫ e₁.hom = biproduct.ι (fun _ : κ ↦ unit R) i :=
    (isColimitFreeCofan (R := R) κ).comp_coconePointUniqueUpToIso_hom _ (Discrete.mk i)
  have h2 : (biproduct.isoProduct (fun _ : κ ↦ unit R)).hom ≫ Pi.π _ j = biproduct.π _ j := by
    rw [biproduct.isoProduct_hom, limit.lift_π]; rfl
  rw [show (freeIsoPiUnit (R := R) κ).hom = e₁.hom ≫ (biproduct.isoProduct _).hom from rfl,
    Category.assoc, h2, ← Category.assoc, h1, biproduct.ι_π]; split_ifs <;> simp

/-- Explicit linear equivalence between sections of `free κ` over `U` and `κ → R.obj.obj U`. -/
def freeEvalEquiv (κ : Type u) [Finite κ] (U : Cᵒᵖ) :
    (free (R := R) κ).val.obj U ≃ₗ[R.obj.obj U] (κ → R.obj.obj U) :=
  ((evaluation R U).mapIso (freeIsoPiUnit (R := R) κ)).toLinearEquiv.trans
    (piEvalEquiv (fun _ : κ ↦ unit R) U)

@[simp] lemma freeEvalEquiv_apply (κ : Type u) [Finite κ] (U : Cᵒᵖ)
    (s : (free (R := R) κ).val.obj U) (i : κ) : freeEvalEquiv (R := R) κ U s i =
      ((freeIsoPiUnit (R := R) κ).hom ≫ Pi.π (fun _ : κ ↦ unit R) i).val.app U s := by
  change piEvalEquiv (fun _ : κ ↦ unit R) U ((freeIsoPiUnit (R := R) κ).hom.val.app U s) i = _
  rw [piEvalEquiv_apply]; rfl

/-- Naturality of `freeEvalEquiv` with respect to restriction maps. -/
lemma freeEvalEquiv_map (κ : Type u) [Finite κ] {U V : Cᵒᵖ} (g : U ⟶ V)
    (s : (free (R := R) κ).val.obj U) (i : κ) :
    freeEvalEquiv (R := R) κ V ((free (R := R) κ).val.map g s) i =
      R.obj.map g (freeEvalEquiv (R := R) κ U s i) :=
  (freeEvalEquiv_apply (R := R) κ V _ i).trans <|
    (PresheafOfModules.naturality_apply
      ((freeIsoPiUnit (R := R) κ).hom ≫ Pi.π (fun _ : κ ↦ unit R) i).val g s).trans <|
      congrArg (R.obj.map g) (freeEvalEquiv_apply (R := R) κ U s i).symm

/-- Explicit linear equivalence `(free (ULift (Fin n))).val.obj U ≃ₗ (Fin n → R.obj.obj U)`. -/
def freeFinEvalEquiv (n : ℕ) (U : Cᵒᵖ) :
    (free (R := R) (ULift.{u} (Fin n))).val.obj U ≃ₗ[R.obj.obj U] (Fin n → R.obj.obj U) :=
  (freeEvalEquiv (R := R) (ULift.{u} (Fin n)) U).trans
    (LinearEquiv.funCongrLeft (R.obj.obj U) (R.obj.obj U) Equiv.ulift.symm)

@[simp] lemma freeFinEvalEquiv_apply (n : ℕ) (U : Cᵒᵖ)
    (s : (free (R := R) (ULift.{u} (Fin n))).val.obj U) (i : Fin n) :
    freeFinEvalEquiv (R := R) n U s i =
      ((freeIsoPiUnit (R := R) (ULift.{u} (Fin n))).hom ≫
        Pi.π (fun _ : ULift.{u} (Fin n) ↦ unit R) (ULift.up i)).val.app U s :=
  freeEvalEquiv_apply (R := R) (ULift.{u} (Fin n)) U s (ULift.up i)

/-- Naturality of `freeFinEvalEquiv` with respect to restriction maps. -/
lemma freeFinEvalEquiv_map (n : ℕ) {U V : Cᵒᵖ} (g : U ⟶ V)
    (s : (free (R := R) (ULift.{u} (Fin n))).val.obj U) (i : Fin n) :
    freeFinEvalEquiv (R := R) n V ((free (R := R) (ULift.{u} (Fin n))).val.map g s) i =
      R.obj.map g (freeFinEvalEquiv (R := R) n U s i) :=
  freeEvalEquiv_map (R := R) (ULift.{u} (Fin n)) g s (ULift.up i)

/-- Whitney block isomorphism: for `0 < k`, a countable product of rank-`k` free sheaves is
canonically isomorphic to `countableProductUnit R`. -/
def countableProductBlockIso (k : ℕ) (hk : 0 < k) :
    ∏ᶜ (fun _ : ULift.{u} ℕ ↦ free (R := R) (ULift.{u} (Fin k))) ≅ countableProductUnit R :=
  let e := (Equiv.prodCongr Equiv.ulift Equiv.ulift).trans
    ((natProdFinEquiv hk).trans Equiv.ulift.symm)
  Pi.mapIso (fun _ ↦ freeIsoPiUnit (R := R) (ULift.{u} (Fin k))) ≪≫
    piProdIso (fun (_ : ULift.{u} ℕ) (_ : ULift.{u} (Fin k)) ↦ unit R) ≪≫
    piEquivIso (fun _ : ULift.{u} ℕ ↦ unit R) e

/-- Finite block isomorphism: an `n`-fold product of rank-`k` free sheaves is canonically
isomorphic to `free (ULift.{u} (Fin (n * k)))`. -/
def finiteProductBlockIso (k n : ℕ) :
    ∏ᶜ (fun _ : ULift.{u} (Fin n) ↦ free (R := R) (ULift.{u} (Fin k))) ≅
      free (R := R) (ULift.{u} (Fin (n * k))) :=
  let e := (Equiv.prodCongr Equiv.ulift Equiv.ulift).trans (finProdFinEquiv.trans Equiv.ulift.symm)
  Pi.mapIso (fun _ ↦ freeIsoPiUnit (R := R) (ULift.{u} (Fin k))) ≪≫
    piProdIso (fun (_ : ULift.{u} (Fin n)) (_ : ULift.{u} (Fin k)) ↦ unit R) ≪≫
    piEquivIso (fun _ : ULift.{u} (Fin (n * k)) ↦ unit R) e ≪≫
    (freeIsoPiUnit (R := R) (ULift.{u} (Fin (n * k)))).symm

/-- Canonical comparison morphism `free κ ⟶ ∏ᶜ (fun _ : κ ↦ unit R)`. -/
def freeToPiUnit (κ : Type u) : free (R := R) κ ⟶ ∏ᶜ (fun _ : κ ↦ unit R) := by
  classical
  exact Cofan.IsColimit.desc (isColimitFreeCofan (R := R) κ)
    fun i ↦ Pi.lift fun j ↦ if i = j then 𝟙 (unit R) else 0

@[reassoc (attr := simp)] lemma ιFree_freeToPiUnit_π (κ : Type u) (i j : κ) [Decidable (i = j)] :
    ιFree (R := R) i ≫ freeToPiUnit (R := R) κ ≫ Pi.π (fun _ : κ ↦ unit R) j =
      if i = j then 𝟙 (unit R) else 0 := by
  classical
  have h1 : ιFree (R := R) i ≫ freeToPiUnit (R := R) κ =
      Pi.lift fun j' ↦ if i = j' then 𝟙 (unit R) else 0 :=
    Cofan.IsColimit.fac (isColimitFreeCofan (R := R) κ) _ i
  rw [← Category.assoc, h1, limit.lift_π]; dsimp only [Fan.mk_π_app]; split_ifs <;> rfl

/-- When sheafification is left exact, `freeToPiUnit κ : free κ ⟶ ∏ᶜ (fun _ ↦ unit R)` is mono. -/
instance instMonoFreeToPiUnit [HasSheafify J AddCommGrpCat.{u}] (κ : Type u) :
    Mono (freeToPiUnit (R := R) κ) := by
  classical
  let P : PresheafOfModules.{u} R.obj := ∐ (fun _ : κ ↦ (unit R).val)
  let Q : SheafOfModules.{u} R := ∏ᶜ (fun _ : κ ↦ unit R)
  let π (j : κ) : Q ⟶ unit R := Pi.π (fun _ : κ ↦ unit R) j
  let ι (i : κ) : (unit R).val ⟶ P := Sigma.ι (fun _ : κ ↦ (unit R).val) i
  let α : P ⟶ Q.val := Sigma.desc fun i ↦ (Pi.lift fun j : κ ↦ if i = j then 𝟙 (unit R) else 0).val
  have hα : Mono α := PresheafOfModules.mono_of_injective fun U ↦ by
    let ev := PresheafOfModules.evaluation R.obj U
    let e_ds := (ModuleCat.coprodIsoDirectSum (fun _ : κ ↦ ev.obj (unit R).val)).symm ≪≫
      (PreservesCoproduct.iso ev (fun _ : κ ↦ (unit R).val)).symm
    have hproj (j : κ) (x : DirectSum κ fun _ ↦ (ev.obj (unit R).val : Type u)) :
        (π j).val.app U (α.app U (e_ds.hom x)) = x j := by
      let f : ModuleCat.of (R.obj.obj U) (DirectSum κ fun _ ↦ (ev.obj (unit R).val : Type u)) ⟶
          (unit R).val.obj U := e_ds.hom ≫ α.app U ≫ (π j).val.app U
      change f x = x j
      induction x using DirectSum.induction_on with
      | zero => exact map_zero f.hom
      | of i r =>
        have h1 : e_ds.hom (DirectSum.of (fun _ : κ ↦ (ev.obj (unit R).val : Type u)) i r) =
            (ι i).app U r := ConcreteCategory.congr_hom (show ModuleCat.ofHom (DirectSum.lof
            (R.obj.obj U) κ (fun _ ↦ (ev.obj (unit R).val : Type u)) i) ≫ e_ds.hom =
            ev.map (ι i) by
          dsimp only [e_ds]; rw [Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, ← Category.assoc,
            ModuleCat.lof_coprodIsoDirectSum_inv, PreservesCoproduct.inv_hom]
          exact Sigma.ι_comp_desc _ i) r
        have hfac : (ι i ≫ α) ≫ (π j).val = (if i = j then 𝟙 (unit R) else 0).val := by
          rw [Sigma.ι_comp_desc]; exact congrArg Hom.val (limit.lift_π
            (Fan.mk (unit R) fun j' : κ ↦ if i = j' then 𝟙 (unit R) else 0) (Discrete.mk j))
        have happ := congrArg (fun (φ : (unit R).val ⟶ (unit R).val) ↦ φ.app U r) hfac
        change (π j).val.app U (α.app U (e_ds.hom _)) = _; rw [h1]
        change (π j).val.app U (α.app U ((ι i).app U r)) = _ at happ; rw [happ]
        by_cases hij : i = j
        · subst hij; simp [DirectSum.of_eq_same]; rfl
        · simp [hij, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hij)]; rfl
      | add a b ha hb => exact (map_add f.hom a b).trans (by rw [ha, hb]; rfl)
    intro a b hab
    have ha : e_ds.hom (e_ds.inv a) = a := ConcreteCategory.congr_hom e_ds.inv_hom_id a
    have hb : e_ds.hom (e_ds.inv b) = b := ConcreteCategory.congr_hom e_ds.inv_hom_id b
    exact (ha.symm.trans (congrArg e_ds.hom (DFinsupp.ext fun j ↦ by
      rw [← hproj j (e_ds.inv a), ← hproj j (e_ds.inv b), ha, hb, hab]))).trans hb
  let L := PresheafOfModules.sheafification (R := R) (𝟙 R.obj)
  let iso := TauCeti.SheafOfModules.sheafificationIso R (unit R)
  have : Mono (L.map α) := inferInstance
  let e_src : free (R := R) κ ≅ L.obj P :=
    (isColimitFreeCofan (R := R) κ).coconePointsIsoOfNatIso
      (isColimitOfPreserves L (coproductIsCoproduct _)) (Discrete.natIso fun _ ↦ iso.symm)
  let e_tgt : L.obj Q.val ≅ Q := TauCeti.SheafOfModules.sheafificationIso R Q
  have hfac : e_src.hom ≫ L.map α ≫ e_tgt.hom = freeToPiUnit (R := R) κ :=
    Cofan.IsColimit.hom_ext (isColimitFreeCofan (R := R) κ) _ _ fun i ↦ limit.hom_ext fun ⟨j⟩ ↦ by
      have h1 : ιFree (R := R) i ≫ e_src.hom = iso.inv ≫ L.map (ι i) :=
        IsColimit.ι_map (isColimitFreeCofan (R := R) κ) _ _ (Discrete.mk i)
      change (ιFree (R := R) i ≫ e_src.hom ≫ L.map α ≫ e_tgt.hom) ≫ π j =
        (ιFree (R := R) i ≫ freeToPiUnit (R := R) κ) ≫ π j
      simp only [Category.assoc]
      rw [ιFree_freeToPiUnit_π, ← Category.assoc (ιFree (R := R) i), h1, Category.assoc,
        ← L.map_comp_assoc, Sigma.ι_comp_desc, ← Category.assoc (L.map _), ← Category.assoc iso.inv,
        Category.assoc iso.inv, TauCeti.SheafOfModules.sheafificationIso_hom_naturality,
        Category.assoc, Iso.inv_hom_id_assoc]
      exact limit.lift_π (Fan.mk (unit R) fun j' ↦ if i = j' then 𝟙 (unit R) else 0) (Discrete.mk j)
  rw [← hfac]; infer_instance

/-- Canonical inclusion `free (ULift.{u} ℕ) ⟶ countableProductUnit R`. -/
def countableFreeToCountableProductUnit :
    free (R := R) (ULift.{u} ℕ) ⟶ countableProductUnit R := freeToPiUnit (R := R) (ULift.{u} ℕ)

/-- The canonical comparison `free (ULift.{u} ℕ) ⟶ countableProductUnit R` is a monomorphism. -/
instance instMonoCountableFreeToCountableProductUnit [HasSheafify J AddCommGrpCat.{u}] :
    Mono (countableFreeToCountableProductUnit (R := R)) := instMonoFreeToPiUnit _

/-- For any injective map `g : α → β`, `freeMap g` admits a retraction and is a monomorphism. -/
theorem freeMap_mono_of_injective {α β : Type u} {g : α → β} (hg : Function.Injective g) :
    Mono (freeMap (R := R) g) := by
  classical
  let r : free (R := R) β ⟶ free (R := R) α := (freeHomEquiv _).symm fun b ↦
    if hb : ∃ a : α, g a = b then freeSection hb.choose else (free α).unitHomEquiv 0
  have hr : freeMap (R := R) g ≫ r = 𝟙 _ := (freeHomEquiv _).injective <| funext fun a ↦ by
    have hex : ∃ a' : α, g a' = g a := ⟨a, rfl⟩
    simp only [r, freeHomEquiv_comp_apply, freeHomEquiv_freeMap, Function.comp_apply,
      sectionsMap_freeHomEquiv_symm_freeSection, dite_eq_left hex, hg hex.choose_spec]
  have : IsSplitMono (freeMap (R := R) g) := ⟨⟨⟨r, hr⟩⟩⟩; infer_instance

/-- Canonical inclusion of `free (ULift.{u} (Fin n))` into `free (ULift.{u} ℕ)`. -/
def freeFinToCountableFree (n : ℕ) :
    free (R := R) (ULift.{u} (Fin n)) ⟶ free (R := R) (ULift.{u} ℕ) :=
  freeMap (R := R) (fun i : ULift.{u} (Fin n) ↦ ULift.up i.down.val)

/-- The canonical inclusion `free (ULift.{u} (Fin n)) ⟶ free (ULift.{u} ℕ)` is a monomorphism. -/
instance instMonoFreeFinToCountableFree (n : ℕ) : Mono (freeFinToCountableFree (R := R) n) :=
  freeMap_mono_of_injective fun i j h ↦ by ext; exact congrArg ULift.down h

end FreeProducts

/-! ### Monomorphisms and sectionwise `rangeSubmodule` (no sheafification needed) -/

section RangeSubmodule
variable {M N : SheafOfModules.{v} R}

/-- Every monomorphism `f : M ⟶ N` in `SheafOfModules.{v} R` is injective on sections. -/
theorem injective_app_of_mono (f : M ⟶ N) [Mono f] (U : Cᵒᵖ) : Function.Injective (f.val.app U) :=
  have : Mono f.val := inferInstanceAs (Mono ((forget.{v} R).map f))
  PresheafOfModules.injective_of_mono f.val U

/-- A morphism in `SheafOfModules.{v} R` that is injective on sections is a monomorphism. -/
theorem mono_of_injective_app (f : M ⟶ N) (hf : ∀ U : Cᵒᵖ, Function.Injective (f.val.app U)) :
    Mono f := (forget.{v} R).mono_of_mono_map (PresheafOfModules.mono_of_injective hf)

/-- A morphism in `SheafOfModules.{v} R` is a monomorphism iff it is sectionwise injective. -/
theorem mono_iff_injective (f : M ⟶ N) : Mono f ↔ ∀ U : Cᵒᵖ, Function.Injective (f.val.app U) :=
  ⟨fun _ ↦ injective_app_of_mono f, mono_of_injective_app f⟩

/-- The sectionwise image submodule of a monomorphism `f : M ⟶ N` (no sheafification needed). -/
def rangeSubmodule (f : M ⟶ N) [Mono f] : N.Submodule where
  obj U := LinearMap.range (f.val.app U).hom
  map {U V} g s hs := by
    obtain ⟨t, rfl⟩ := hs; exact ⟨M.val.map g t, PresheafOfModules.naturality_apply f.val g t⟩
  isSheaf U s hs := by
    induction U with | op U =>
    have hsheaf (K : SheafOfModules.{v} R) :
        Presieve.IsSheaf J (K.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) :=
      (isSheaf_iff_isSheaf_of_type J _).mp
        (GrothendieckTopology.HasSheafCompose.isSheaf _ K.isSheaf)
    let S : Sieve U :=
      { arrows := fun V g ↦ N.val.map g.op s ∈ LinearMap.range (f.val.app (op V)).hom
        downward_closed := fun {V W} {g} ⟨t, ht⟩ h ↦ ⟨M.val.map h.op t, by
          rw [PresheafOfModules.naturality_apply f.val h.op t, ht,
            ← PresheafOfModules.map_comp_apply N.val g.op h.op s, ← op_comp]⟩ }
    let x : Presieve.FamilyOfElements (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat)
        S.arrows := fun _ _ hg ↦ hg.choose
    have hcompat : x.Compatible := fun _ _ W h₁ h₂ g₁ g₂ hg₁ hg₂ hcomm ↦
      injective_app_of_mono f (op W) <| by
        change f.val.app (op W) (M.val.map h₁.op hg₁.choose) =
          f.val.app (op W) (M.val.map h₂.op hg₂.choose)
        rw [PresheafOfModules.naturality_apply, PresheafOfModules.naturality_apply,
          hg₁.choose_spec, hg₂.choose_spec, ← PresheafOfModules.map_comp_apply,
          ← PresheafOfModules.map_comp_apply, ← op_comp, ← op_comp, hcomm]
    obtain ⟨t, ht, _⟩ := hsheaf M S hs x hcompat
    let t' : M.val.obj (op U) := t
    refine ⟨t', ((hsheaf N).isSeparated S hs).ext fun V g hg ↦ ?_⟩
    change N.val.map g.op (f.val.app (op U) t') = N.val.map g.op s
    rw [← PresheafOfModules.naturality_apply, ← hg.choose_spec]
    exact congrArg (f.val.app (op V)) (ht g hg)

/-- Sections of `rangeSubmodule f` over `U` equal `LinearMap.range (f.val.app U).hom`. -/
lemma rangeSubmodule_obj (f : M ⟶ N) [Mono f] (U : Cᵒᵖ) :
    (rangeSubmodule f).toSubmodule.obj U = LinearMap.range (f.val.app U).hom := rfl

@[simp] lemma mem_rangeSubmodule_iff (f : M ⟶ N) [Mono f] {U : Cᵒᵖ} {s : N.val.obj U} :
    s ∈ (rangeSubmodule f).toSubmodule.obj U ↔ ∃ t : M.val.obj U, f.val.app U t = s := Iff.rfl

/-- Canonical isomorphism `M ≅ (rangeSubmodule f).toSheafOfModules` for a monomorphism `f`. -/
def rangeIso (f : M ⟶ N) [Mono f] : M ≅ (rangeSubmodule f).toSheafOfModules :=
  have hmem : ∀ (U : Cᵒᵖ) (t : M.val.obj U),
      f.val.app U t ∈ (rangeSubmodule f).toSubmodule.obj U := fun _ t ↦ ⟨t, rfl⟩
  have : IsIso ((rangeSubmodule f).lift f hmem) :=
    (rangeSubmodule f).isIso_lift f hmem (injective_app_of_mono f) (fun _ _ hs ↦ hs)
  asIso ((rangeSubmodule f).lift f hmem)

@[reassoc (attr := simp)] lemma rangeIso_hom_ι (f : M ⟶ N) [Mono f] :
    (rangeIso f).hom ≫ (rangeSubmodule f).ι = f :=
  (rangeSubmodule f).lift_ι f (fun _ t ↦ ⟨t, rfl⟩)

@[simp] lemma rangeIso_hom_val_app_coe (f : M ⟶ N) [Mono f] (U : Cᵒᵖ) (t : M.val.obj U) :
    ((rangeIso f).hom.val.app U t).val = f.val.app U t :=
  (rangeSubmodule f).lift_val_app_coe f (fun _ t ↦ ⟨t, rfl⟩) U t

end RangeSubmodule
end SiteAPI

/-! ### Topological-space characterizations, compact covers, and disjoint gluing -/

section TopologicalSpace
variable {X : TopCat.{u}} {R : X.Sheaf RingCat.{u}} {M : SheafOfModules.{u} R} {κ : Type u}

/-- On `X`, `CoversTop U` for `Opens.grothendieckTopology X` holds iff `iSup U = ⊤`. -/
theorem coversTop_opens_iff_iSup_eq_top {ι : Type*} (U : ι → Opens X) :
    (Opens.grothendieckTopology X).CoversTop U ↔ iSup U = ⊤ :=
  ⟨fun h ↦ by
    ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    obtain ⟨W, _, ⟨i, ⟨g⟩⟩, hxW⟩ := h ⊤ x trivial; exact Opens.mem_iSup.mpr ⟨i, g.le hxW⟩,
   fun h V x hxV ↦ by
    obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp (by rw [h]; trivial : x ∈ iSup U)
    exact ⟨V ⊓ U i, homOfLE inf_le_left, ⟨i, ⟨homOfLE inf_le_right⟩⟩, ⟨hxV, hxi⟩⟩⟩

/-- On `X`, `M.IsLocallyFreeOfType κ` iff every `x : X` has an open neighborhood `U` with
`M.over U ≅ free κ`. -/
theorem isLocallyFreeOfType_iff :
    M.IsLocallyFreeOfType κ ↔
      ∀ x : X, ∃ U : Opens X, x ∈ U ∧ Nonempty (M.over U ≅ free (R := R.over U) κ) := by
  change (Opens.grothendieckTopology X).CoversTop _ ↔ _
  rw [coversTop_opens_iff_iSup_eq_top]
  exact ⟨fun h x ↦ by
      have hx : x ∈ (⊤ : Opens X) := trivial; rw [← h] at hx
      obtain ⟨⟨U, hU⟩, hxU⟩ := Opens.mem_iSup.mp hx; exact ⟨U, hxU, hU⟩,
    fun h ↦ by ext x; exact ⟨fun _ ↦ trivial, fun _ ↦
      let ⟨U, hxU, hU⟩ := h x; Opens.mem_iSup.mpr ⟨⟨U, hU⟩, hxU⟩⟩⟩

/-- `M.IsLocallyFreeOfType κ` iff there exists an open cover `U : X → Opens X` with `iSup U = ⊤`
on which `M` is trivialized of type `κ`. -/
theorem isLocallyFreeOfType_iff_exists_cover :
    M.IsLocallyFreeOfType κ ↔
      ∃ U : X → Opens X, iSup U = ⊤ ∧
        ∀ x : X, Nonempty (M.over (U x) ≅ free (R := R.over (U x)) κ) := by
  rw [isLocallyFreeOfType_iff]
  exact ⟨fun h ↦ by
      choose U hxU he using h
      exact ⟨U, by ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ Opens.mem_iSup.mpr ⟨x, hxU x⟩⟩, he⟩,
    fun ⟨U, htop, he⟩ x ↦ let ⟨y, hxy⟩ := Opens.mem_iSup.mp (by rw [htop]; trivial : x ∈ iSup U);
      ⟨U y, hxy, he y⟩⟩

/-- Any open cover `U : ι → Opens X` with `iSup U = ⊤` trivializing `M` witnesses local freeness. -/
theorem IsLocallyFreeOfType.of_iSup_eq_top {ι : Type*} {U : ι → Opens X} (hU : iSup U = ⊤)
    (he : ∀ i : ι, Nonempty (M.over (U i) ≅ free (R := R.over (U i)) κ)) :
    M.IsLocallyFreeOfType κ :=
  IsLocallyFreeOfType.of_coversTop (M := M) ((coversTop_opens_iff_iSup_eq_top U).mpr hU) he

/-- Pointwise characterization of `(M.over W).IsLocallyFreeOfType κ` for an open `W : Opens X`. -/
theorem isLocallyFreeOfType_over_iff (W : Opens X) :
    (M.over W).IsLocallyFreeOfType κ ↔
      ∀ x ∈ W, ∃ V : Opens X, x ∈ V ∧ V ≤ W ∧ Nonempty (M.over V ≅ free (R := R.over V) κ) :=
  ⟨fun h x hxW ↦ by
    obtain ⟨V, _, ⟨_, _, b, ⟨⟨U, hU⟩, ⟨g⟩⟩, _⟩, hxV⟩ := h (Over.mk (𝟙 W)) x hxW
    exact ⟨U.left, g.left.le (b.le hxV), U.hom.le, ⟨overIsoFreeOfIterated U hU.some⟩⟩,
   fun h Y x hxY ↦ by
    obtain ⟨V, hxV, hVW, ⟨e⟩⟩ := h x (Y.hom.le hxY)
    let Z : Over W := Over.mk (homOfLE (inf_le_right.trans hVW) : Y.left ⊓ V ⟶ W)
    have hZ : Nonempty ((M.over W).over Z ≅ free (R := (R.over W).over Z) κ) :=
      ⟨overIteratedIsoFree (R := R) Z (overIsoFreeOfHom (R := R) (homOfLE inf_le_right) e)⟩
    exact ⟨Y.left ⊓ V, homOfLE inf_le_left,
      ⟨Z, Over.homMk (homOfLE inf_le_left), 𝟙 _, ⟨⟨Z, hZ⟩, ⟨𝟙 Z⟩⟩, by simp⟩, hxY, hxV⟩⟩

/-- On a compact space `X`, any locally free sheaf of modules of type `κ` admits a finite open
cover `U : Fin m → Opens X` with `iSup U = ⊤` on which it is trivialized. -/
theorem IsLocallyFreeOfType.exists_finite_trivializing_cover [CompactSpace X]
    (h : M.IsLocallyFreeOfType κ) :
    ∃ (m : ℕ) (U : Fin m → Opens X), iSup U = ⊤ ∧
      ∀ i : Fin m, Nonempty (M.over (U i) ≅ free (R := R.over (U i)) κ) := by
  classical
  obtain ⟨U₀, htop, he⟩ := isLocallyFreeOfType_iff_exists_cover.mp h
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ (U₀ x : Set X))
    (fun x ↦ (U₀ x).isOpen) fun x _ ↦
      let ⟨y, hxy⟩ := Opens.mem_iSup.mp (by rw [htop]; trivial : x ∈ iSup U₀)
      Set.mem_iUnion.mpr ⟨y, hxy⟩
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  refine ⟨s.card, fun i ↦ U₀ (e i).1, ?_, fun i ↦ he (e i).1⟩
  ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact Opens.mem_iSup.mpr ⟨e.symm ⟨y, hy⟩, by simpa using hxy⟩

/-- A morphism `φ : free κ ⟶ M.over (iSup V)` whose generators restrict on each `V i` to the
generators of local trivializations `e i : M.over (V i) ≅ free κ` is an isomorphism. -/
theorem isIso_of_glued_free {ι : Type*} (V : ι → Opens X)
    (e : ∀ i : ι, M.over (V i) ≅ free (R := R.over (V i)) κ)
    (φ : free (R := R.over (iSup V)) κ ⟶ M.over (iSup V))
    (hφ : ∀ (k : κ) (i : ι),
      ((M.over (iSup V)).freeHomEquiv φ k).eval (op (Over.mk (homOfLE (le_iSup V i)))) =
        M.overSectionsEquiv (V i) (sectionsMap (e i).inv (freeSection k))) : IsIso φ := by
  let W : ι → Over (iSup V) := fun i ↦ Over.mk (homOfLE (le_iSup V i))
  have hW : ((Opens.grothendieckTopology X).over (iSup V)).CoversTop W := fun Y x hxY ↦ by
    obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp (Y.hom.le hxY)
    exact ⟨Y.left ⊓ V i, homOfLE inf_le_left,
      ⟨Over.mk (homOfLE (inf_le_left.trans Y.hom.le) : Y.left ⊓ V i ⟶ iSup V),
        Over.homMk (homOfLE inf_le_left), 𝟙 _, ⟨i, ⟨Over.homMk (homOfLE inf_le_right)⟩⟩,
        by simp⟩, hxY, hxi⟩
  refine isIso_of_coversTop hW fun i ↦ ?_
  have hcomp : (overFreeIso (R := R.over (iSup V)) (W i) κ).inv ≫ φ.over (W i) =
      (overIteratedIsoFree (R := R) (W i) (e i)).inv :=
    ((M.over (iSup V)).over (W i)).freeHomEquiv.injective <| funext fun k ↦
      ((M.over (iSup V)).overSectionsEquiv (W i)).injective <| by
        rw [overSectionsEquiv_apply, overSectionsEquiv_apply,
          overFreeIso_inv_over_eval (W i) κ φ k, overIteratedIsoFree_inv_eval (W i) (e i) k]
        exact hφ k i
  have : IsIso ((overFreeIso (R := R.over (iSup V)) (W i) κ).inv ≫ φ.over (W i)) := by
    rw [hcomp]; infer_instance
  exact IsIso.of_isIso_comp_left (overFreeIso (R := R.over (iSup V)) (W i) κ).inv (φ.over (W i))

/-- On a pairwise-disjoint family of opens `V : ι → Opens X`, local trivializations
`e i : M.over (V i) ≅ free (R := R.over (V i)) κ` glue uniquely to a trivialization
`M.over (iSup V) ≅ free (R := R.over (iSup V)) κ`. -/
def overFreeIsoOfPairwiseDisjoint {ι : Type*} (V : ι → Opens X)
    (hV : Pairwise fun i j ↦ Disjoint (V i) (V j))
    (e : ∀ i : ι, M.over (V i) ≅ free (R := R.over (V i)) κ) :
    M.over (iSup V) ≅ free (R := R.over (iSup V)) κ :=
  let F : X.Sheaf AddCommGrpCat.{u} := (toSheaf R).obj M
  let s_loc (k : κ) (i : ι) : F.1.obj (op (V i)) :=
    M.overSectionsEquiv (V i) (sectionsMap (e i).inv (freeSection k))
  have hcpt : ∀ k : κ, TopCat.Presheaf.IsCompatible F.1 V (s_loc k) := fun k i j ↦ by
    by_cases hij : i = j
    · subst hij; rfl
    · have h0 : (0 : F.1.obj (op (V i ⊓ V j)) ⟶ F.1.obj (op (V i ⊓ V j))) = 𝟙 _ :=
        (F.isTerminalOfEqEmpty (hV hij).eq_bot).hom_ext _ _
      have hzero (a : F.1.obj (op (V i ⊓ V j))) : a = 0 := (ConcreteCategory.congr_hom h0 a).symm
      exact (hzero _).trans (hzero _).symm
  let g (k : κ) := F.existsUnique_gluing V (s_loc k) (hcpt k)
  let s_gl (k : κ) : M.val.obj (op (iSup V)) := (g k).choose
  let φ : free (R := R.over (iSup V)) κ ⟶ M.over (iSup V) := (freeHomEquiv (M.over (iSup V))).symm
    fun k ↦ (M.overSectionsEquiv (iSup V)).symm (s_gl k)
  have : IsIso φ := isIso_of_glued_free V e φ fun k i ↦ by
    dsimp only [φ]; rw [Equiv.apply_symm_apply]
    exact (overSectionsEquiv_symm_apply_eval (M := M) (X := iSup V) (s_gl k) _).trans
      ((g k).choose_spec.1 i)
  (asIso φ).symm

end TopologicalSpace

/-! ### Positive and negative `[Nontrivial]` witnesses -/

section Witnesses

/-- Over a sheaf of rings `R` whose section rings at every neighborhood of `x : X` are nontrivial,
the zero sheaf of modules is not locally free of any positive rank `n`. -/
theorem not_isLocallyFreeOfRank_zero_of_nontrivial {X : TopCat.{u}} {R : X.Sheaf RingCat.{u}}
    (x : X) (hR : ∀ U : Opens X, x ∈ U → Nontrivial (R.obj.obj (op U)))
    {n : ℕ} (hn : 0 < n) : ¬ (0 : SheafOfModules.{u} R).IsLocallyFreeOfRank n := fun h ↦ by
  obtain ⟨U, hxU, ⟨e⟩⟩ := isLocallyFreeOfType_iff.mp h x
  have : Nontrivial (R.obj.obj (op U)) := hR U hxU
  let W : (Over U)ᵒᵖ := op (Over.mk (𝟙 U))
  have h0 : (0 : (0 : SheafOfModules.{u} R).over U ⟶ (0 : SheafOfModules.{u} R).over U) = 𝟙 _ :=
    ((overFunctor R U).map_isZero (isZero_zero (SheafOfModules.{u} R))).eq_of_src _ _
  have hzero : Subsingleton (((0 : SheafOfModules.{u} R).over U).val.obj W) :=
    ⟨fun a b ↦ (ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.val.app W) h0) a).symm.trans
      (ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.val.app W) h0) b)⟩
  have : Subsingleton ((free (R := R.over U) (ULift.{u} (Fin n))).val.obj W) :=
    ((evaluation (R.over U) W).mapIso e).toLinearEquiv.toEquiv.subsingleton_congr.mp hzero
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact not_subsingleton (Fin n → R.obj.obj (op U))
    (freeFinEvalEquiv (R := R.over U) n W).toEquiv.symm.subsingleton

/-- For every nonempty open `U` of `ℝ`, the ring `C(U, ℝ)` is nontrivial. -/
theorem nontrivial_continuousRealRingSheaf_of_mem {U : Opens (TopCat.of ℝ)} {x : ℝ} (hx : x ∈ U) :
    Nontrivial ((TopCat.continuousRealRingSheaf (TopCat.of ℝ)).obj.obj (op U)) :=
  ⟨⟨(0 : C(U, ℝ)), (1 : C(U, ℝ)), fun h ↦ by
    have := congrArg (fun f : C(U, ℝ) ↦ f ⟨x, hx⟩) h; norm_num at this⟩⟩

/-- Positive witness: `unit (continuousRealRingSheaf (TopCat.of ℝ))` is locally free of rank `1`. -/
theorem isLocallyFreeOfRank_unit_continuousReal_real :
    (unit (TopCat.continuousRealRingSheaf (TopCat.of ℝ))).IsLocallyFreeOfRank 1 :=
  isLocallyFreeOfRank_unit

/-- Negative witness: `0` over `continuousRealRingSheaf (TopCat.of ℝ)` is not rank-`1` free. -/
theorem not_isLocallyFreeOfRank_zero_continuousReal_real :
    ¬ (0 : SheafOfModules.{0} (TopCat.continuousRealRingSheaf (TopCat.of ℝ))).IsLocallyFreeOfRank
      1 :=
  not_isLocallyFreeOfRank_zero_of_nontrivial (x := (0 : ℝ))
    (fun _ hx ↦ nontrivial_continuousRealRingSheaf_of_mem hx) Nat.zero_lt_one

/-- Bundled non-vacuity and non-tautology witness on `continuousRealRingSheaf (TopCat.of ℝ)`. -/
theorem exists_nontrivial_isLocallyFreeOfRank_and_not :
    Nontrivial ((TopCat.continuousRealRingSheaf (TopCat.of ℝ)).obj.obj (op ⊤)) ∧
    (∃ M : SheafOfModules.{0} (TopCat.continuousRealRingSheaf (TopCat.of ℝ)),
      M.IsLocallyFreeOfRank 1) ∧
    (∃ N : SheafOfModules.{0} (TopCat.continuousRealRingSheaf (TopCat.of ℝ)),
      ¬ N.IsLocallyFreeOfRank 1) :=
  ⟨nontrivial_continuousRealRingSheaf_of_mem (x := (0 : ℝ)) trivial,
    ⟨unit _, isLocallyFreeOfRank_unit_continuousReal_real⟩,
    ⟨0, not_isLocallyFreeOfRank_zero_continuousReal_real⟩⟩

end Witnesses
end
end SheafOfModules
