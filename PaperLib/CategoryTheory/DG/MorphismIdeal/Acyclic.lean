module

public import PaperLib.CategoryTheory.DG.MorphismIdeal.Quotient

import PaperLib.CategoryTheory.DG.MorphismIdeal.EndIdeal
import TauCeti.Algebra.Homology.ModuleCat.QuasiIso

/-!
# Acyclic Morphism Ideals, Opposite and Restricted Ideals, and Separation Witnesses

This module proves the sharp acyclicity criterion characterizing when the canonical quotient
functor `TauCeti.DGMorphismIdeal.quotientFunctor` is quasi-fully faithful or a quasi-equivalence
(`isQuasiFullyFaithful_quotientFunctor_iff`, `isQuasiEquivalence_quotientFunctor_iff`,
`tfae_isAcyclic_quotientFunctor`), constructs opposite morphism ideals (`op`, `unop`, `opOrderIso`)
and full-subcategory pullbacks (`comap_inclusion_*`), and establishes `[Nontrivial R]` separation
witnesses for proper nonzero acyclic and non-acyclic differential graded morphism ideals.

## Main declarations

- `TauCeti.DGMorphismIdeal.isQuasiFullyFaithful_quotientFunctor_iff`,
  `TauCeti.DGMorphismIdeal.isQuasiEquivalence_quotientFunctor_iff`,
  `TauCeti.DGMorphismIdeal.tfae_isAcyclic_quotientFunctor`,
  `TauCeti.DGMorphismIdeal.IsAcyclic.isEquivalence_mapDGHomotopyCategory_quotientFunctor`.
- `TauCeti.DGMorphismIdeal.op`, `TauCeti.DGMorphismIdeal.unop`,
  `TauCeti.DGMorphismIdeal.opOrderIso`, `TauCeti.DGMorphismIdeal.isAcyclic_op_iff`.
- `TauCeti.DGMorphismIdeal.comap_inclusion_hom`, `TauCeti.DGMorphismIdeal.comap_inclusion_bot`,
  `TauCeti.DGMorphismIdeal.comap_inclusion_top`, `TauCeti.DGMorphismIdeal.comap_inclusion_sInf`,
  `TauCeti.DGMorphismIdeal.comap_inclusion_sSup`,
  `TauCeti.DGMorphismIdeal.IsAcyclic.comap_inclusion`.
- `TauCeti.exists_proper_nontrivial_isAcyclic_dgMorphismIdeal`,
  `TauCeti.exists_ne_bot_dgMorphismIdeal_not_isAcyclic`.
-/

@[expose] public section

open CategoryTheory HomologicalComplex

universe v u

namespace TauCeti

/-! ### Acyclic morphism ideal criterion, opposites, full subcategories, and witnesses -/

namespace DGMorphismIdeal
section AcyclicAndFunctorial
variable {R : Type v} [CommRing R] {C : Type u} [DGCategory R C]
/-- **Acyclic Morphism Ideal Criterion for Quotient Quasi-Full-Faithfulness**: `I.quotientFunctor`
is quasi-fully faithful if and only if `I` is acyclic. -/
theorem isQuasiFullyFaithful_quotientFunctor_iff (I : DGMorphismIdeal R C) :
    I.quotientFunctor.IsQuasiFullyFaithful ↔ I.IsAcyclic := by
  rw [EnrichedFunctor.isQuasiFullyFaithful_iff_isIso_homologyMap]
  refine ⟨fun hqff X Y n f hf hdf ↦ ?_, fun hac X Y n ↦ ?_⟩
  · obtain ⟨_, hinj⟩ := (CochainComplex.moduleCat_quasiIsoAt_iff (I.quotientFunctor.map X Y) n).mp
      ((quasiIsoAt_iff_isIso_homologyMap (I.quotientFunctor.map X Y) n).mpr (hqff X Y n))
    have hπf := (I.quotientFunctor.dgMap_apply f).symm.trans
      ((I.quotientFunctor_dgMap_eq_zero_iff).mpr hf)
    obtain ⟨b, hdb⟩ := hinj f hdf 0 (by rw [map_zero, hπf])
    have hdb_cast : dgDifferential R (n - 1) b = castDeg R (sub_add_cancel n 1).symm f := by
      have hd := d_castDeg R (rfl : n - 1 = n - 1) (sub_add_cancel n 1).symm b
      rw [castDeg_self] at hd; exact hd.trans (congrArg (castDeg R _) hdb)
    have hdb_π : ((dgHomComplex R (I.quotientFunctor.obj X) (I.quotientFunctor.obj Y)).d
        (n - 1) (n - 1 + 1)).hom (I.quotientFunctor.dgMap (n - 1) b) = 0 := by
      rw [← I.quotientFunctor.dgMap_dgDifferential, hdb_cast,
        (I.quotientFunctor_dgMap_eq_zero_iff).mpr (I.castDeg_mem _ hf)]
    obtain ⟨hsurj, _⟩ := (CochainComplex.moduleCat_quasiIsoAt_iff _ (n - 1)).mp
      ((quasiIsoAt_iff_isIso_homologyMap _ (n - 1)).mpr (hqff X Y (n - 1)))
    obtain ⟨c, hdc, v', hdv'⟩ := hsurj (I.quotientFunctor.dgMap (n - 1) b) hdb_π
    obtain ⟨v, rfl⟩ := I.quotientFunctor_dgMap_surjective X Y (n - 1 - 1) v'
    have hmem : b - c - ((dgHomComplex R X Y).d (n - 1 - 1) (n - 1)).hom v ∈ I.hom X Y (n - 1) := by
      rw [← I.quotientFunctor_dgMap_eq_zero_iff, map_sub, map_sub, I.quotientFunctor.dgMap_d,
        hdv', I.quotientFunctor.dgMap_apply c, sub_self]
    have hdc' := (dgHomComplex R X Y).d_apply_eq_zero_of_d_next_apply_eq_zero
      (CochainComplex.next ℤ (n - 1)) hdc n
    exact ⟨_, hmem, by rw [map_sub, map_sub, hdb, hdc', HomologicalComplex.d_comp_d_apply,
      sub_zero, sub_zero]⟩
  · rw [← quasiIsoAt_iff_isIso_homologyMap, CochainComplex.moduleCat_quasiIsoAt_iff]
    refine ⟨fun y' hdy' ↦ ?_, fun x hdx b' hdb' ↦ ?_⟩
    · obtain ⟨y, rfl⟩ := I.quotientFunctor_dgMap_surjective X Y n y'
      have hdy_mem : dgDifferential R n y ∈ I.hom X Y (n + 1) := by
        rw [← I.quotientFunctor_dgMap_eq_zero_iff, I.quotientFunctor.dgMap_dgDifferential]
        exact hdy'
      obtain ⟨u, hu_mem, hdu⟩ := hac X Y (n + 1) hdy_mem (dgDifferential_dgDifferential R y)
      have hu_mem' := I.castDeg_mem (add_sub_cancel_right n 1) hu_mem
      have hdu'' : dgDifferential R n (castDeg R (add_sub_cancel_right n 1) u) =
          dgDifferential R n y := by
        have hd := d_castDeg R (add_sub_cancel_right n 1) (rfl : n + 1 = n + 1) u
        rw [castDeg_self] at hd; exact hd.trans hdu
      refine ⟨y - castDeg R (add_sub_cancel_right n 1) u, by rw [map_sub, hdu'', sub_self], 0, ?_⟩
      rw [map_zero, ← I.quotientFunctor.dgMap_apply, map_sub,
        (I.quotientFunctor_dgMap_eq_zero_iff).mpr hu_mem', sub_zero, sub_self]
    · obtain ⟨b, rfl⟩ := I.quotientFunctor_dgMap_surjective X Y (n - 1) b'
      have hxdb_mem : x - ((dgHomComplex R X Y).d (n - 1) n).hom b ∈ I.hom X Y n := by
        rw [← I.quotientFunctor_dgMap_eq_zero_iff, map_sub, I.quotientFunctor.dgMap_d, hdb',
          I.quotientFunctor.dgMap_apply, sub_self]
      obtain ⟨w, _, hdw⟩ := hac X Y n hxdb_mem
        (by rw [map_sub, hdx, HomologicalComplex.d_comp_d_apply, sub_self])
      exact ⟨b + w, by rw [map_add, hdw, add_sub_cancel]⟩

/-- **Acyclic Morphism Ideal Criterion for Quotient Quasi-Equivalences**: `I.quotientFunctor` is a
quasi-equivalence if and only if `I` is acyclic. -/
theorem isQuasiEquivalence_quotientFunctor_iff (I : DGMorphismIdeal R C) :
    I.quotientFunctor.IsQuasiEquivalence ↔ I.IsAcyclic := by
  rw [EnrichedFunctor.isQuasiEquivalence_iff_isQuasiFullyFaithful_and_essSurj,
    isQuasiFullyFaithful_quotientFunctor_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, I.essSurj_mapDGHomotopyCategory_quotientFunctor⟩⟩

/-- **Three-Way Equivalence for Acyclic Differential Graded Morphism Ideals**:
`I.IsAcyclic`, `I.quotientFunctor.IsQuasiFullyFaithful`, and `I.quotientFunctor.IsQuasiEquivalence`
are equivalent. -/
theorem tfae_isAcyclic_quotientFunctor (I : DGMorphismIdeal R C) :
    List.TFAE [I.IsAcyclic, I.quotientFunctor.IsQuasiFullyFaithful,
      I.quotientFunctor.IsQuasiEquivalence] := by
  tfae_have 1 ↔ 2 := I.isQuasiFullyFaithful_quotientFunctor_iff.symm
  tfae_have 3 ↔ 1 := I.isQuasiEquivalence_quotientFunctor_iff
  tfae_finish

/-- When `I` is acyclic, `H⁰(I.quotientFunctor) : H⁰(C) ⥤ H⁰(I.Quotient)` is an equivalence. -/
theorem IsAcyclic.isEquivalence_mapDGHomotopyCategory_quotientFunctor {I : DGMorphismIdeal R C}
    (hI : I.IsAcyclic) : I.quotientFunctor.mapDGHomotopyCategory.IsEquivalence :=
  ((I.isQuasiEquivalence_quotientFunctor_iff).mpr hI).isEquivalence_mapDGHomotopyCategory

/-- The **opposite differential graded morphism ideal** `I.op : DGMorphismIdeal R Cᵒᵖ`. -/
def op (I : DGMorphismIdeal R C) : DGMorphismIdeal R Cᵒᵖ where
  hom X Y n := I.hom Y.unop X.unop n
  dgDifferential_mem hf := I.dgDifferential_mem hf
  dgComp_mem_left {X Y Z p q n} f {g} h hg := by
    rcases X with ⟨X⟩; rcases Y with ⟨Y⟩; rcases Z with ⟨Z⟩
    rw [dgComp_op (R := R) (C := C) (X := X) (Y := Y) (Z := Z) f g h, Units.smul_def]
    exact (I.hom Z X n).toAddSubgroup.zsmul_mem (I.dgComp_mem_right f (add_comm p q ▸ h) hg) _
  dgComp_mem_right {X Y Z p q n f} g h hf := by
    rcases X with ⟨X⟩; rcases Y with ⟨Y⟩; rcases Z with ⟨Z⟩
    rw [dgComp_op (R := R) (C := C) (X := X) (Y := Y) (Z := Z) f g h, Units.smul_def]
    exact (I.hom Z X n).toAddSubgroup.zsmul_mem (I.dgComp_mem_left g (add_comm p q ▸ h) hf) _

/-- Morphism submodules of `I.op` swap source and target objects in `C`. -/
@[simp, grind =] theorem op_hom (I : DGMorphismIdeal R C) (X Y : Cᵒᵖ) (n : ℤ) :
    I.op.hom X Y n = I.hom Y.unop X.unop n := rfl

/-- Inverse operation transporting a differential graded morphism ideal on `Cᵒᵖ` back to `C`. -/
def unop (J : DGMorphismIdeal R Cᵒᵖ) : DGMorphismIdeal R C where
  hom X Y n := J.hom (Opposite.op Y) (Opposite.op X) n
  dgDifferential_mem hf := J.dgDifferential_mem hf
  dgComp_mem_left {X Y Z p q n} f {g} h hg := by
    subst h
    have hcomp := J.dgComp_mem_right (X := Opposite.op Z) (Y := Opposite.op Y) (Z := Opposite.op X)
      (p := q) (q := p) (n := p + q) f (add_comm q p) hg
    rw [dgComp_op (R := R) (C := C) (X := Z) (Y := Y) (Z := X) g f (add_comm q p),
      Units.smul_def] at hcomp
    have hsmul : ((q * p).negOnePow : ℤ) • ((q * p).negOnePow : ℤ) • dgComp R f g rfl ∈
        J.hom (Opposite.op Z) (Opposite.op X) (p + q) :=
      (J.hom (Opposite.op Z) (Opposite.op X) (p + q)).toAddSubgroup.zsmul_mem hcomp
        (q * p).negOnePow
    simpa only [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul] using hsmul
  dgComp_mem_right {X Y Z p q n f} g h hf := by
    subst h
    have hcomp := J.dgComp_mem_left (X := Opposite.op Z) (Y := Opposite.op Y) (Z := Opposite.op X)
      (p := q) (q := p) (n := p + q) g (add_comm q p) hf
    rw [dgComp_op (R := R) (C := C) (X := Z) (Y := Y) (Z := X) g f (add_comm q p),
      Units.smul_def] at hcomp
    have hsmul : ((q * p).negOnePow : ℤ) • ((q * p).negOnePow : ℤ) • dgComp R f g rfl ∈
        J.hom (Opposite.op Z) (Opposite.op X) (p + q) :=
      (J.hom (Opposite.op Z) (Opposite.op X) (p + q)).toAddSubgroup.zsmul_mem hcomp
        (q * p).negOnePow
    simpa only [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul] using hsmul

/-- Morphism submodules of `J.unop` swap and un-op source and target objects in `Cᵒᵖ`. -/
@[simp, grind =] theorem unop_hom (J : DGMorphismIdeal R Cᵒᵖ) (X Y : C) (n : ℤ) :
    J.unop.hom X Y n = J.hom (Opposite.op Y) (Opposite.op X) n := rfl

/-- Applying `unop` to `I.op` recovers `I`. -/
@[simp] theorem unop_op (I : DGMorphismIdeal R C) : I.op.unop = I := rfl

/-- Applying `op` to `J.unop` recovers `J`. -/
@[simp] theorem op_unop (J : DGMorphismIdeal R Cᵒᵖ) : J.unop.op = J := rfl

/-- Order isomorphism between differential graded morphism ideals of `C` and of `Cᵒᵖ`. -/
def opOrderIso : DGMorphismIdeal R C ≃o DGMorphismIdeal R Cᵒᵖ where
  toFun := op
  invFun := unop
  left_inv := unop_op
  right_inv := op_unop
  map_rel_iff' {_ _} := by
    dsimp only [Equiv.coe_fn_mk]
    exact ⟨fun h X Y n ↦ h (Opposite.op Y) (Opposite.op X) n, fun h X Y n ↦ h Y.unop X.unop n⟩

/-- Forward map of `opOrderIso` is `op`. -/
@[simp, grind =] theorem opOrderIso_apply (I : DGMorphismIdeal R C) : opOrderIso I = I.op := rfl

/-- Inverse map of `opOrderIso` is `unop`. -/
@[simp, grind =] theorem opOrderIso_symm_apply (J : DGMorphismIdeal R Cᵒᵖ) :
    opOrderIso.symm J = J.unop := rfl

/-- Opposite of the zero ideal `⊥` is `⊥`. -/
@[simp] theorem op_bot : (⊥ : DGMorphismIdeal R C).op = ⊥ := opOrderIso.map_bot

/-- Opposite of the improper ideal `⊤` is `⊤`. -/
@[simp] theorem op_top : (⊤ : DGMorphismIdeal R C).op = ⊤ := opOrderIso.map_top

/-- Opposite distributes over binary infima of morphism ideals. -/
@[simp] theorem op_inf (I J : DGMorphismIdeal R C) : (I ⊓ J).op = I.op ⊓ J.op :=
  opOrderIso.map_inf I J

/-- Opposite distributes over binary suprema of morphism ideals. -/
@[simp] theorem op_sup (I J : DGMorphismIdeal R C) : (I ⊔ J).op = I.op ⊔ J.op :=
  opOrderIso.map_sup I J

/-- Taking the opposite ideal preserves and reflects acyclicity. -/
@[simp↓, grind =] theorem isAcyclic_op_iff (I : DGMorphismIdeal R C) :
    I.op.IsAcyclic ↔ I.IsAcyclic := by
  refine ⟨fun hac X Y n f hf hdf ↦ hac (Opposite.op Y) (Opposite.op X) n hf hdf,
    fun hac X Y n f hf hdf ↦ ?_⟩
  rcases X with ⟨X⟩; rcases Y with ⟨Y⟩; exact hac Y X n hf hdf
section FullSubcategory
variable {P : C → Prop}
/-- Pulling back `I` along `DGFullSubcategory.inclusion R` restricts `I.hom` to objects in `P`. -/
@[simp, grind =] theorem comap_inclusion_hom (I : DGMorphismIdeal R C)
    (X Y : DGFullSubcategory P) (n : ℤ) :
    (comap (DGFullSubcategory.inclusion R) I).hom X Y n = I.hom X.obj Y.obj n := by
  ext f; rw [mem_comap_hom]
  have hgen : ∀ (X' Y' : C) (hX : X' = X.obj) (hY : Y' = Y.obj)
      (g : DGHom R n X' Y'), g ≍ f → (g ∈ I.hom X' Y' n ↔ f ∈ I.hom X.obj Y.obj n) := by
    rintro _ _ rfl rfl g hg; rw [eq_of_heq hg]
  exact hgen _ _ (DGFullSubcategory.inclusion_obj R X) (DGFullSubcategory.inclusion_obj R Y)
    _ (DGFullSubcategory.inclusion_dgMap_heq (R := R) (P := P) f)

/-- Restriction along `DGFullSubcategory.inclusion` preserves `⊥`. -/
@[simp] theorem comap_inclusion_bot :
    comap (DGFullSubcategory.inclusion (R := R) (P := P)) ⊥ = ⊥ :=
  DGMorphismIdeal.ext <| funext fun X ↦ funext fun Y ↦ funext fun n ↦ comap_inclusion_hom ⊥ X Y n

/-- Restriction along `DGFullSubcategory.inclusion` preserves `⊤`. -/
@[simp] theorem comap_inclusion_top :
    comap (DGFullSubcategory.inclusion (R := R) (P := P)) ⊤ = ⊤ :=
  DGMorphismIdeal.ext <| funext fun X ↦ funext fun Y ↦ funext fun n ↦ comap_inclusion_hom ⊤ X Y n

/-- Restriction along `DGFullSubcategory.inclusion` preserves arbitrary infima `sInf`. -/
@[simp] theorem comap_inclusion_sInf (S : Set (DGMorphismIdeal R C)) :
    comap (DGFullSubcategory.inclusion (R := R) (P := P)) (sInf S) =
      sInf ((comap (DGFullSubcategory.inclusion (R := R) (P := P))) '' S) := by
  refine DGMorphismIdeal.ext <| funext fun X ↦ funext fun Y ↦ funext fun n ↦ ?_
  rw [comap_inclusion_hom, sInf_hom, sInf_hom, iInf_image]
  exact iInf_congr fun I ↦ iInf_congr fun _ ↦ (comap_inclusion_hom I X Y n).symm

/-- Restriction along `DGFullSubcategory.inclusion` preserves arbitrary suprema `sSup`. -/
@[simp] theorem comap_inclusion_sSup (S : Set (DGMorphismIdeal R C)) :
    comap (DGFullSubcategory.inclusion (R := R) (P := P)) (sSup S) =
      sSup ((comap (DGFullSubcategory.inclusion (R := R) (P := P))) '' S) := by
  refine DGMorphismIdeal.ext <| funext fun X ↦ funext fun Y ↦ funext fun n ↦ ?_
  rw [comap_inclusion_hom, sSup_hom, sSup_hom, iSup_image]
  exact iSup_congr fun I ↦ iSup_congr fun _ ↦ (comap_inclusion_hom I X Y n).symm

/-- Restricting an acyclic differential graded morphism ideal to `DGFullSubcategory P` preserves
acyclicity. -/
theorem IsAcyclic.comap_inclusion {I : DGMorphismIdeal R C} (hI : I.IsAcyclic) :
    (comap (DGFullSubcategory.inclusion (R := R) (P := P)) I).IsAcyclic := by
  rw [isAcyclic_iff_forall_exists_dgDifferential_eq] at hI ⊢
  intro X Y p f hf hdf
  rw [comap_inclusion_hom] at hf; rw [DGFullSubcategory.dgDifferential_eq] at hdf
  obtain ⟨h, hh, hdh⟩ := hI X.obj Y.obj p hf hdf; exact ⟨h, by rwa [comap_inclusion_hom], hdh⟩
end FullSubcategory

end AcyclicAndFunctorial

end DGMorphismIdeal

section SeparationWitnesses
private noncomputable def uliftSingleObjData {R A : Type v} [CommRing R] [Ring A] [Algebra R A]
    {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} (hA : IsDGAlgebra 𝒜 d) :
    DGCategoryData R (ULift.{v} (DGSingleObj hA)) where
  hom _ _ := dgHomComplex R (DGSingleObj.star hA) (DGSingleObj.star hA)
  comp {_ _ _} p q n h := (dgCategoryData R (DGSingleObj hA)).comp p q n h
  id _ := dgId R (DGSingleObj.star hA)
  d_comp h f g := dgDifferential_dgComp R f g h
  comp_assoc hpq hqr h f g k := dgComp_assoc R f g k hpq hqr h
  id_comp g := dgId_dgComp R g
  comp_id f := dgComp_dgId R f

private noncomputable instance instDGCategoryULiftSingleObj {R A : Type v} [CommRing R] [Ring A]
    [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
    (hA : IsDGAlgebra 𝒜 d) : DGCategory R (ULift.{v} (DGSingleObj hA)) :=
  (uliftSingleObjData hA).toDGCategory

private noncomputable def uliftSingleObjIdealIso {R A : Type v} [CommRing R] [Ring A]
    [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
    (hA : IsDGAlgebra 𝒜 d) :
    DGMorphismIdeal R (DGSingleObj hA) ≃o DGMorphismIdeal R (ULift.{v} (DGSingleObj hA)) where
  toFun I := { hom _ _ n := I.hom (DGSingleObj.star hA) (DGSingleObj.star hA) n
               dgDifferential_mem hf := I.dgDifferential_mem hf
               dgComp_mem_left {_ _ _ _ _ _} f {_} h hg := by
                 rw [(uliftSingleObjData hA).dgComp_toDGCategory]; exact I.dgComp_mem_left f h hg
               dgComp_mem_right {_ _ _ _ _ _ _} g h hf := by
                 rw [(uliftSingleObjData hA).dgComp_toDGCategory]; exact I.dgComp_mem_right g h hf }
  invFun J :=
    { hom _ _ n := J.hom ⟨DGSingleObj.star hA⟩ ⟨DGSingleObj.star hA⟩ n
      dgDifferential_mem {X Y _ _} hf := by
        obtain rfl : X = DGSingleObj.star hA := Subsingleton.elim _ _
        obtain rfl : Y = DGSingleObj.star hA := Subsingleton.elim _ _
        exact J.dgDifferential_mem (X := ⟨DGSingleObj.star hA⟩) (Y := ⟨DGSingleObj.star hA⟩) hf
      dgComp_mem_left {X Y Z _ _ _} f {g} h hg := by
        obtain rfl : X = DGSingleObj.star hA := Subsingleton.elim _ _
        obtain rfl : Y = DGSingleObj.star hA := Subsingleton.elim _ _
        obtain rfl : Z = DGSingleObj.star hA := Subsingleton.elim _ _
        have hcomp := J.dgComp_mem_left (X := ⟨DGSingleObj.star hA⟩)
          (Y := ⟨DGSingleObj.star hA⟩) (Z := ⟨DGSingleObj.star hA⟩) f h hg
        rwa [(uliftSingleObjData hA).dgComp_toDGCategory (X := ⟨DGSingleObj.star hA⟩)
          (Y := ⟨DGSingleObj.star hA⟩) (Z := ⟨DGSingleObj.star hA⟩) f g h] at hcomp
      dgComp_mem_right {X Y Z _ _ _ f} g h hf := by
        obtain rfl : X = DGSingleObj.star hA := Subsingleton.elim _ _
        obtain rfl : Y = DGSingleObj.star hA := Subsingleton.elim _ _
        obtain rfl : Z = DGSingleObj.star hA := Subsingleton.elim _ _
        have hcomp := J.dgComp_mem_right (X := ⟨DGSingleObj.star hA⟩)
          (Y := ⟨DGSingleObj.star hA⟩) (Z := ⟨DGSingleObj.star hA⟩) g h hf
        rwa [(uliftSingleObjData hA).dgComp_toDGCategory (X := ⟨DGSingleObj.star hA⟩)
          (Y := ⟨DGSingleObj.star hA⟩) (Z := ⟨DGSingleObj.star hA⟩) f g h] at hcomp }
  left_inv _ := DGMorphismIdeal.ext <| funext fun X ↦ funext fun Y ↦ funext fun _ ↦ by
    obtain rfl : X = DGSingleObj.star hA := Subsingleton.elim _ _
    obtain rfl : Y = DGSingleObj.star hA := Subsingleton.elim _ _; rfl
  right_inv _ := DGMorphismIdeal.ext <| funext fun ⟨X⟩ ↦ funext fun ⟨Y⟩ ↦ funext fun _ ↦ by
    obtain rfl : X = DGSingleObj.star hA := Subsingleton.elim _ _
    obtain rfl : Y = DGSingleObj.star hA := Subsingleton.elim _ _; rfl
  map_rel_iff' {_ _} := by
    dsimp only [Equiv.coe_fn_mk]
    refine ⟨fun h X Y n ↦ ?_, fun h _ _ n ↦ h (DGSingleObj.star hA) (DGSingleObj.star hA) n⟩
    obtain rfl : X = DGSingleObj.star hA := Subsingleton.elim _ _
    obtain rfl : Y = DGSingleObj.star hA := Subsingleton.elim _ _
    exact h ⟨DGSingleObj.star hA⟩ ⟨DGSingleObj.star hA⟩ n

private lemma isAcyclic_uliftSingleObjIdealIso_iff {R A : Type v} [CommRing R] [Ring A]
    [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
    {hA : IsDGAlgebra 𝒜 d} (I : DGMorphismIdeal R (DGSingleObj hA)) :
    (uliftSingleObjIdealIso hA I).IsAcyclic ↔ I.IsAcyclic := by
  refine ⟨fun hac X Y n f hf hdf ↦ ?_,
    fun hac _ _ n f hf hdf ↦ hac (DGSingleObj.star hA) (DGSingleObj.star hA) n hf hdf⟩
  obtain rfl : X = DGSingleObj.star hA := Subsingleton.elim _ _
  obtain rfl : Y = DGSingleObj.star hA := Subsingleton.elim _ _
  exact hac ⟨DGSingleObj.star hA⟩ ⟨DGSingleObj.star hA⟩ n hf hdf

private lemma uliftSingleObjIdeal_ne_bot_and_ne_top {R A : Type v} [CommRing R] [Ring A]
    [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
    (hA : IsDGAlgebra 𝒜 d) {J : TwoSidedIdeal A} (hJ : IsDGIdeal 𝒜 d J)
    (hbot : J ≠ ⊥) (htop : J ≠ ⊤) :
    let I := uliftSingleObjIdealIso hA ((DGSingleObj.dgMorphismIdealOrderIso hA).symm ⟨J, hJ⟩)
    I ≠ ⊥ ∧ I ≠ ⊤ := by
  let e := (DGSingleObj.dgMorphismIdealOrderIso hA).symm.trans (uliftSingleObjIdealIso hA)
  refine ⟨fun heq ↦ hbot (le_bot_iff.mp ?_), fun heq ↦ htop (top_le_iff.mp ?_)⟩
  · exact (e.le_iff_le (x := ⟨J, hJ⟩) (y := ⟨⊥, IsDGIdeal.bot⟩)).mp (heq.le.trans bot_le)
  · exact (e.le_iff_le (x := ⟨⊤, IsDGIdeal.top⟩) (y := ⟨J, hJ⟩)).mp (le_top.trans heq.ge)

/-- Over any nontrivial commutative ring `R`, there exists a differential graded category `C` over
`R` and a proper nonzero (`I ≠ ⊥ ∧ I ≠ ⊤`) acyclic differential graded morphism ideal `I` of `C`. -/
theorem exists_proper_nontrivial_isAcyclic_dgMorphismIdeal (R : Type v) [CommRing R]
    [Nontrivial R] :
    ∃ (C : Type v) (inst : DGCategory R C) (I : @DGMorphismIdeal R _ C inst),
      I ≠ ⊥ ∧ I ≠ ⊤ ∧ I.IsAcyclic := by
  obtain ⟨A, instRing, instAlg, 𝒜, instGrad, d, hA, J, hJ, _, _, hbot_lt, hlt_top, hac, _⟩ :=
    exists_proper_nontrivial_isAcyclic_isDGIdeal R
  let _ : Ring A := instRing; let _ : Algebra R A := instAlg; let _ : GradedAlgebra 𝒜 := instGrad
  obtain ⟨hbot, htop⟩ := uliftSingleObjIdeal_ne_bot_and_ne_top hA hJ hbot_lt.ne' hlt_top.ne
  refine ⟨ULift.{v} (DGSingleObj hA), inferInstance,
    uliftSingleObjIdealIso hA ((DGSingleObj.dgMorphismIdealOrderIso hA).symm ⟨J, hJ⟩),
    hbot, htop, ?_⟩
  rwa [isAcyclic_uliftSingleObjIdealIso_iff, DGSingleObj.isAcyclic_dgMorphismIdealOrderIso_symm_iff]

/-- Over any nontrivial commutative ring `R`, there exists a differential graded category `C` over
`R` and a proper nonzero (`I ≠ ⊥ ∧ I ≠ ⊤`) differential graded morphism ideal `I` of `C` that is
not acyclic (`¬ I.IsAcyclic`). -/
theorem exists_ne_bot_dgMorphismIdeal_not_isAcyclic (R : Type v) [CommRing R] [Nontrivial R] :
    ∃ (C : Type v) (inst : DGCategory R C) (I : @DGMorphismIdeal R _ C inst),
      I ≠ ⊥ ∧ I ≠ ⊤ ∧ ¬ I.IsAcyclic := by
  obtain ⟨A, instRing, instAlg, 𝒜, instGrad, d, J, _, hne_bot, hlt_top, hA, hJ, hnot_ac⟩ :=
    exists_ne_bot_isDGIdeal_not_isAcyclic R
  let _ : Ring A := instRing; let _ : Algebra R A := instAlg; let _ : GradedAlgebra 𝒜 := instGrad
  obtain ⟨hbot, htop⟩ := uliftSingleObjIdeal_ne_bot_and_ne_top hA hJ hne_bot hlt_top.ne
  refine ⟨ULift.{v} (DGSingleObj hA), inferInstance,
    uliftSingleObjIdealIso hA ((DGSingleObj.dgMorphismIdealOrderIso hA).symm ⟨J, hJ⟩),
    hbot, htop, ?_⟩
  rwa [isAcyclic_uliftSingleObjIdealIso_iff, DGSingleObj.isAcyclic_dgMorphismIdealOrderIso_symm_iff]
end SeparationWitnesses

end TauCeti
