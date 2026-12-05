module

public import PaperLib.RepresentationTheory.SiltingMutation.Defs
public import PaperLib.RepresentationTheory.Tilting.Defs.Coresolution
public import TauCeti.Algebra.Homology.Ext.Equivalence

/-!
# Bongartz--Miyashita Tilting and Cotilting Objects

This module defines self-orthogonal, partial `d`-tilting, `d`-tilting, partial `d`-cotilting, and
`d`-cotilting objects in abelian categories, and establishes their permanence properties (degree
monotonicity, retract and isomorphism stability, biproduct and `TauCeti.additiveClosure`
characterizations), degree-`1` and degree-`0` characterizations, faithfulness on projectives and
cofaithfulness on injectives, and invariance under equivalences of abelian categories.

## Main declarations

* `CategoryTheory.Abelian.IsSelfOrthogonal`, `IsPartialTilting`, `IsTiltingObject`,
  `IsPartialCotilting`, `IsCotiltingObject`: self-orthogonal, partial `d`-tilting, `d`-tilting,
  partial `d`-cotilting, and `d`-cotilting predicates in an abelian category.
* `CategoryTheory.Abelian.isPartialTilting_one_iff`, `isPartialCotilting_one_iff`,
  `isPartialTilting_zero_iff`, `isTiltingObject_zero_iff`, `isPartialCotilting_zero_iff`,
  `isCotiltingObject_zero_iff`: degree-`1` and degree-`0` characterizations.
* `CategoryTheory.Abelian.isSelfOrthogonal_biprod_iff`, `isPartialTilting_biprod_iff`,
  `isPartialCotilting_biprod_iff`, `isTiltingObject_iff_of_additiveClosure_eq`,
  `isCotiltingObject_iff_of_additiveClosure_eq`: biproduct and additive-closure permanence.
* `CategoryTheory.Abelian.IsTiltingObject.isZero_of_projective_of_forall_hom_eq_zero`,
  `IsTiltingObject.not_isZero_of_projective`,
  `IsCotiltingObject.isZero_of_injective_of_forall_hom_eq_zero`,
  `IsCotiltingObject.not_isZero_of_injective`: faithfulness on projectives and cofaithfulness on
  injectives.
* `CategoryTheory.Abelian.isSelfOrthogonal_functor_obj_iff`, `isPartialTilting_functor_obj_iff`,
  `isTiltingObject_functor_obj_iff`, `isPartialCotilting_functor_obj_iff`,
  `isCotiltingObject_functor_obj_iff`: invariance under equivalences of abelian categories.
-/

@[expose] public section

universe w v' v u' u

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

namespace CategoryTheory.Abelian

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty TauCeti ZeroObject

section TiltingDefs

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- An object `T` of an abelian category `C` is *self-orthogonal* if
$\mathrm{Ext}^{k+1}_{\mathcal{C}}(T, T) = 0$ for all `k : ℕ` (defined via `HasExt.standard C` so no
`[HasExt C]` binder is required; see `isSelfOrthogonal_iff`). -/
def IsSelfOrthogonal (T : C) : Prop :=
  let _ := HasExt.standard C; ∀ (k : ℕ) (e : Ext.{max u v} T T (k + 1)), e = 0

/-- Definitional equation for `IsSelfOrthogonal`. -/
lemma isSelfOrthogonal_def (T : C) :
    IsSelfOrthogonal T =
      (let _ := HasExt.standard C; ∀ (k : ℕ) (e : Ext.{max u v} T T (k + 1)), e = 0) := rfl

/-- Characterization of `IsSelfOrthogonal T` in any `[HasExt.{w} C]` universe via `Ext.chgUniv`. -/
theorem isSelfOrthogonal_iff [HasExt.{w} C] {T : C} :
    IsSelfOrthogonal T ↔ ∀ (k : ℕ) (e : Ext.{w} T T (k + 1)), e = 0 := by
  dsimp only [IsSelfOrthogonal]; refine ⟨fun h k e ↦ ?_, fun h k ↦ ?_⟩
  · let _ := HasExt.standard C
    have : Subsingleton (Ext.{max u v} T T (k + 1)) := ⟨fun a b ↦ by rw [h k a, h k b]⟩
    exact Ext.chgUniv.{w, max u v}.symm.subsingleton.elim _ _
  · have : Subsingleton (Ext.{w} T T (k + 1)) := ⟨fun a b ↦ by rw [h k a, h k b]⟩
    let _ := HasExt.standard C; exact fun _ ↦ Ext.chgUniv.{max u v, w}.symm.subsingleton.elim _ _

/-- `T` is self-orthogonal iff `posExtRightOrthogonalObj T T` ($T \in T^{\perp_{>0}}$). -/
theorem isSelfOrthogonal_iff_posExtRightOrthogonalObj [HasExt.{w} C] {T : C} :
    IsSelfOrthogonal T ↔ posExtRightOrthogonalObj T T := by
  rw [isSelfOrthogonal_iff, posExtRightOrthogonalObj_iff]

/-- `T : C` is *partial `d`-tilting* if `HasProjectiveDimensionLE T d` and `IsSelfOrthogonal T`. -/
def IsPartialTilting (T : C) (d : ℕ) : Prop := HasProjectiveDimensionLE T d ∧ IsSelfOrthogonal T

/-- Definitional equation for `IsPartialTilting`. -/
lemma isPartialTilting_def (T : C) (d : ℕ) :
    IsPartialTilting T d = (HasProjectiveDimensionLE T d ∧ IsSelfOrthogonal T) := rfl

/-- Characterization of `IsPartialTilting T d`. -/
@[simp, grind =] theorem isPartialTilting_iff {T : C} {d : ℕ} :
    IsPartialTilting T d ↔ HasProjectiveDimensionLE T d ∧ IsSelfOrthogonal T := Iff.rfl

/-- Classical ($d = 1$) partial tilting: `IsPartialTilting T 1` holds iff
`HasProjectiveDimensionLE T 1` and $\mathrm{Ext}^1_{\mathcal{C}}(T, T) = 0$. -/
theorem isPartialTilting_one_iff [HasExt.{w} C] {T : C} :
    IsPartialTilting T 1 ↔ HasProjectiveDimensionLE T 1 ∧ ∀ e : Ext.{w} T T 1, e = 0 := by
  rw [isPartialTilting_iff, isSelfOrthogonal_iff]
  refine ⟨fun ⟨hpd, hso⟩ ↦ ⟨hpd, hso 0⟩, fun ⟨hpd, h1⟩ ↦ ⟨hpd, fun k e ↦ ?_⟩⟩
  cases k with
  | zero => exact h1 e
  | succ _ => exact e.eq_zero_of_hasProjectiveDimensionLT 2 (by lia)

/-- `T : C` is a *`d`-tilting object* (in the sense of Miyashita) if `IsPartialTilting T d` and
`isProjective C ≤ (TauCeti.additiveClosure T).hasFiniteCoresolutionOfLength d`. -/
def IsTiltingObject (T : C) (d : ℕ) : Prop :=
  IsPartialTilting T d ∧ isProjective C ≤ (additiveClosure T).hasFiniteCoresolutionOfLength d

/-- Definitional equation for `IsTiltingObject`. -/
lemma isTiltingObject_def (T : C) (d : ℕ) :
    IsTiltingObject T d = (IsPartialTilting T d ∧
      isProjective C ≤ (additiveClosure T).hasFiniteCoresolutionOfLength d) := rfl

/-- Characterization of `IsTiltingObject T d`. -/
@[simp, grind =] theorem isTiltingObject_iff {T : C} {d : ℕ} :
    IsTiltingObject T d ↔ IsPartialTilting T d ∧
      isProjective C ≤ (additiveClosure T).hasFiniteCoresolutionOfLength d := Iff.rfl

/-- `X : C` is *partial `d`-cotilting* if `HasInjectiveDimensionLE X d` and `IsSelfOrthogonal X`. -/
def IsPartialCotilting (X : C) (d : ℕ) : Prop := HasInjectiveDimensionLE X d ∧ IsSelfOrthogonal X

/-- Definitional equation for `IsPartialCotilting`. -/
lemma isPartialCotilting_def (X : C) (d : ℕ) :
    IsPartialCotilting X d = (HasInjectiveDimensionLE X d ∧ IsSelfOrthogonal X) := rfl

/-- Characterization of `IsPartialCotilting X d`. -/
@[simp, grind =] theorem isPartialCotilting_iff {X : C} {d : ℕ} :
    IsPartialCotilting X d ↔ HasInjectiveDimensionLE X d ∧ IsSelfOrthogonal X := Iff.rfl

/-- Classical ($d = 1$) partial cotilting: `IsPartialCotilting X 1` holds iff
`HasInjectiveDimensionLE X 1` and $\mathrm{Ext}^1_{\mathcal{C}}(X, X) = 0$. -/
theorem isPartialCotilting_one_iff [HasExt.{w} C] {X : C} :
    IsPartialCotilting X 1 ↔ HasInjectiveDimensionLE X 1 ∧ ∀ e : Ext.{w} X X 1, e = 0 := by
  rw [isPartialCotilting_iff, isSelfOrthogonal_iff]
  refine ⟨fun ⟨hid, hso⟩ ↦ ⟨hid, hso 0⟩, fun ⟨hid, h1⟩ ↦ ⟨hid, fun k e ↦ ?_⟩⟩
  cases k with
  | zero => exact h1 e
  | succ _ => exact e.eq_zero_of_hasInjectiveDimensionLT 2 (by lia)

/-- `X : C` is a *`d`-cotilting object* if `IsPartialCotilting X d` and
`isInjective C ≤ (TauCeti.additiveClosure X).hasFiniteResolutionOfLength d`. -/
def IsCotiltingObject (X : C) (d : ℕ) : Prop :=
  IsPartialCotilting X d ∧ isInjective C ≤ (additiveClosure X).hasFiniteResolutionOfLength d

/-- Definitional equation for `IsCotiltingObject`. -/
lemma isCotiltingObject_def (X : C) (d : ℕ) :
    IsCotiltingObject X d = (IsPartialCotilting X d ∧
      isInjective C ≤ (additiveClosure X).hasFiniteResolutionOfLength d) := rfl

/-- Characterization of `IsCotiltingObject X d`. -/
@[simp, grind =] theorem isCotiltingObject_iff {X : C} {d : ℕ} :
    IsCotiltingObject X d ↔ IsPartialCotilting X d ∧
      isInjective C ≤ (additiveClosure X).hasFiniteResolutionOfLength d := Iff.rfl

/-- Projective objects are self-orthogonal. -/
theorem IsSelfOrthogonal.of_projective (P : C) [Projective P] : IsSelfOrthogonal P := by
  let _ := HasExt.standard C; exact isSelfOrthogonal_iff.mpr fun _ e ↦ e.eq_zero_of_projective

/-- Injective objects are self-orthogonal. -/
theorem IsSelfOrthogonal.of_injective (I : C) [Injective I] : IsSelfOrthogonal I := by
  let _ := HasExt.standard C; exact isSelfOrthogonal_iff.mpr fun _ e ↦ e.eq_zero_of_injective

/-- Zero objects are self-orthogonal. -/
theorem IsSelfOrthogonal.of_isZero {Z : C} (hZ : IsZero Z) : IsSelfOrthogonal Z := by
  let _ := HasExt.standard C
  exact isSelfOrthogonal_iff.mpr fun k _ ↦ (subsingleton_ext_of_isZero_left hZ Z (k + 1)).elim _ _

/-- Degree monotonicity for `IsPartialTilting`. -/
theorem IsPartialTilting.mono {T : C} {d d' : ℕ} (h : IsPartialTilting T d) (hdd' : d ≤ d') :
    IsPartialTilting T d' :=
  have := h.1; ⟨hasProjectiveDimensionLT_of_ge T (d + 1) (d' + 1) (Nat.succ_le_succ hdd'), h.2⟩

/-- Degree monotonicity for `IsTiltingObject`. -/
theorem IsTiltingObject.mono {T : C} {d d' : ℕ} (h : IsTiltingObject T d) (hdd' : d ≤ d') :
    IsTiltingObject T d' :=
  ⟨h.1.mono hdd', h.2.trans (hasFiniteCoresolutionOfLength.mono_length (additiveClosure T) hdd')⟩

/-- Degree monotonicity for `IsPartialCotilting`. -/
theorem IsPartialCotilting.mono {X : C} {d d' : ℕ} (h : IsPartialCotilting X d) (hdd' : d ≤ d') :
    IsPartialCotilting X d' :=
  have := h.1; ⟨hasInjectiveDimensionLT_of_ge X (d + 1) (d' + 1) (Nat.succ_le_succ hdd'), h.2⟩

/-- Degree monotonicity for `IsCotiltingObject`. -/
theorem IsCotiltingObject.mono {X : C} {d d' : ℕ} (h : IsCotiltingObject X d) (hdd' : d ≤ d') :
    IsCotiltingObject X d' :=
  ⟨h.1.mono hdd', h.2.trans (hasFiniteResolutionOfLength.mono_length (additiveClosure X) hdd')⟩

private lemma ext_eq_zero_of_sandwich [HasExt.{w} C] {W A B : C} (iA : A ⟶ W) (rA : W ⟶ A)
    (hrA : iA ≫ rA = 𝟙 A) (pB : W ⟶ B) (sB : B ⟶ W) (hsB : sB ≫ pB = 𝟙 B)
    {n : ℕ} (hW : ∀ e : Ext.{w} W W n, e = 0) (e : Ext.{w} A B n) : e = 0 := by
  have hmid : (Ext.mk₀ rA).comp (e.comp (Ext.mk₀ sB) (add_zero n)) (zero_add n) = 0 := hW _
  calc
    e = (Ext.mk₀ (𝟙 A)).comp (e.comp (Ext.mk₀ (𝟙 B)) (add_zero n)) (zero_add n) := by simp
    _ = (Ext.mk₀ iA).comp (((Ext.mk₀ rA).comp (e.comp (Ext.mk₀ sB) (add_zero n))
          (zero_add n)).comp (Ext.mk₀ pB) (add_zero n)) (zero_add n) := by
      rw [← hrA, ← hsB, ← Ext.mk₀_comp_mk₀, ← Ext.mk₀_comp_mk₀,
        Ext.comp_assoc_of_second_deg_zero, ← Ext.comp_assoc_of_second_deg_zero e]
      simp only [Ext.comp_assoc_of_third_deg_zero]
    _ = 0 := by rw [hmid, Ext.zero_comp, Ext.comp_zero]

/-- Self-orthogonality passes to retracts. -/
theorem IsSelfOrthogonal.of_retract {X T : C} (r : Retract X T) (hT : IsSelfOrthogonal T) :
    IsSelfOrthogonal X := by
  let _ := HasExt.standard C; rw [isSelfOrthogonal_iff] at hT ⊢
  exact fun k ↦ ext_eq_zero_of_sandwich r.i r.r r.retract r.r r.i r.retract (hT k)

/-- `IsPartialTilting` passes to retracts. -/
theorem IsPartialTilting.of_retract {X T : C} {d : ℕ} (r : Retract X T)
    (hT : IsPartialTilting T d) : IsPartialTilting X d :=
  have := hT.1; ⟨r.hasProjectiveDimensionLT (d + 1), hT.2.of_retract r⟩

/-- `IsPartialCotilting` passes to retracts. -/
theorem IsPartialCotilting.of_retract {X Y : C} {d : ℕ} (r : Retract X Y)
    (hY : IsPartialCotilting Y d) : IsPartialCotilting X d :=
  have := hY.1; ⟨r.hasInjectiveDimensionLT (d + 1), hY.2.of_retract r⟩

/-- Isomorphism invariance of `IsSelfOrthogonal`. -/
theorem IsSelfOrthogonal.of_iso {X Y : C} (e : X ≅ Y) (hX : IsSelfOrthogonal X) :
    IsSelfOrthogonal Y := hX.of_retract e.symm.retract

/-- Isomorphism equivalence for `IsSelfOrthogonal`. -/
theorem isSelfOrthogonal_iff_of_iso {X Y : C} (e : X ≅ Y) :
    IsSelfOrthogonal X ↔ IsSelfOrthogonal Y := ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Isomorphism invariance of `IsPartialTilting`. -/
theorem IsPartialTilting.of_iso {X Y : C} {d : ℕ} (e : X ≅ Y) (hX : IsPartialTilting X d) :
    IsPartialTilting Y d := hX.of_retract e.symm.retract

/-- Isomorphism equivalence for `IsPartialTilting`. -/
theorem isPartialTilting_iff_of_iso {X Y : C} {d : ℕ} (e : X ≅ Y) :
    IsPartialTilting X d ↔ IsPartialTilting Y d := ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Isomorphism invariance of `IsPartialCotilting`. -/
theorem IsPartialCotilting.of_iso {X Y : C} {d : ℕ} (e : X ≅ Y) (hX : IsPartialCotilting X d) :
    IsPartialCotilting Y d := hX.of_retract e.symm.retract

/-- Isomorphism equivalence for `IsPartialCotilting`. -/
theorem isPartialCotilting_iff_of_iso {X Y : C} {d : ℕ} (e : X ≅ Y) :
    IsPartialCotilting X d ↔ IsPartialCotilting Y d := ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Binary biproduct characterization of `IsSelfOrthogonal`. -/
theorem isSelfOrthogonal_biprod_iff [HasExt.{w} C] {T₁ T₂ : C} :
    IsSelfOrthogonal (T₁ ⊞ T₂) ↔
      IsSelfOrthogonal T₁ ∧ IsSelfOrthogonal T₂ ∧
        (∀ (k : ℕ) (e : Ext.{w} T₁ T₂ (k + 1)), e = 0) ∧
        (∀ (k : ℕ) (e : Ext.{w} T₂ T₁ (k + 1)), e = 0) := by
  simp only [isSelfOrthogonal_iff.{w}]
  refine ⟨fun h ↦ ⟨fun k ↦ ext_eq_zero_of_sandwich biprod.inl biprod.fst (by simp)
        biprod.fst biprod.inl (by simp) (h k),
      fun k ↦ ext_eq_zero_of_sandwich biprod.inr biprod.snd (by simp)
        biprod.snd biprod.inr (by simp) (h k),
      fun k ↦ ext_eq_zero_of_sandwich biprod.inl biprod.fst (by simp)
        biprod.snd biprod.inr (by simp) (h k),
      fun k ↦ ext_eq_zero_of_sandwich biprod.inr biprod.snd (by simp)
        biprod.fst biprod.inl (by simp) (h k)⟩, ?_⟩
  rintro ⟨h₁, h₂, h12, h21⟩ k e
  apply Ext.biprodAddEquiv.injective; rw [map_zero]; ext
  · change (Ext.biprodAddEquiv e).1 = 0
    apply Ext.addEquivBiprod.injective; rw [map_zero]; exact Prod.ext (h₁ k _) (h12 k _)
  · change (Ext.biprodAddEquiv e).2 = 0
    apply Ext.addEquivBiprod.injective; rw [map_zero]; exact Prod.ext (h21 k _) (h₂ k _)

/-- Binary biproduct characterization of `IsPartialTilting`. -/
theorem isPartialTilting_biprod_iff [HasExt.{w} C] {T₁ T₂ : C} {d : ℕ} :
    IsPartialTilting (T₁ ⊞ T₂) d ↔
      IsPartialTilting T₁ d ∧ IsPartialTilting T₂ d ∧
        (∀ (k : ℕ) (e : Ext.{w} T₁ T₂ (k + 1)), e = 0) ∧
        (∀ (k : ℕ) (e : Ext.{w} T₂ T₁ (k + 1)), e = 0) := by
  rw [isPartialTilting_iff, isPartialTilting_iff, isPartialTilting_iff, isSelfOrthogonal_biprod_iff]
  exact ⟨fun ⟨_, hso₁, hso₂, h12, h21⟩ ↦
      ⟨⟨(BinaryBiproduct.bicone T₁ T₂).retract_left.hasProjectiveDimensionLT (d + 1), hso₁⟩,
        ⟨(BinaryBiproduct.bicone T₁ T₂).retract_right.hasProjectiveDimensionLT (d + 1), hso₂⟩,
        h12, h21⟩,
    fun ⟨⟨_, hso₁⟩, ⟨_, hso₂⟩, h12, h21⟩ ↦ ⟨inferInstance, hso₁, hso₂, h12, h21⟩⟩

/-- Binary biproduct characterization of `IsPartialCotilting`. -/
theorem isPartialCotilting_biprod_iff [HasExt.{w} C] {X₁ X₂ : C} {d : ℕ} :
    IsPartialCotilting (X₁ ⊞ X₂) d ↔
      IsPartialCotilting X₁ d ∧ IsPartialCotilting X₂ d ∧
        (∀ (k : ℕ) (e : Ext.{w} X₁ X₂ (k + 1)), e = 0) ∧
        (∀ (k : ℕ) (e : Ext.{w} X₂ X₁ (k + 1)), e = 0) := by
  rw [isPartialCotilting_iff, isPartialCotilting_iff, isPartialCotilting_iff,
    isSelfOrthogonal_biprod_iff]
  exact ⟨fun ⟨_, hso₁, hso₂, h12, h21⟩ ↦
      ⟨⟨(BinaryBiproduct.bicone X₁ X₂).retract_left.hasInjectiveDimensionLT (d + 1), hso₁⟩,
        ⟨(BinaryBiproduct.bicone X₁ X₂).retract_right.hasInjectiveDimensionLT (d + 1), hso₂⟩,
        h12, h21⟩,
    fun ⟨⟨_, hso₁⟩, ⟨_, hso₂⟩, h12, h21⟩ ↦ ⟨inferInstance, hso₁, hso₂, h12, h21⟩⟩

private lemma isSelfOrthogonal_of_additiveClosure {T W : C} (hT : IsSelfOrthogonal T)
    (hW : additiveClosure T W) : IsSelfOrthogonal W := by
  let _ := HasExt.standard C
  have hWT : posExtRightOrthogonalObj T W :=
    additiveClosure_le_iff.mpr (isSelfOrthogonal_iff_posExtRightOrthogonalObj.mp hT) W hW
  have hleL : additiveClosure T ≤ posExtLeftOrthogonalObj W :=
    additiveClosure_le_iff.mpr ((posExtLeftOrthogonalObj_iff W T).mpr
      ((posExtRightOrthogonalObj_iff T W).mp hWT))
  exact isSelfOrthogonal_iff.mpr ((posExtLeftOrthogonalObj_iff W W).mp (hleL W hW))

/-- Every object in `TauCeti.additiveClosure T` inherits `IsPartialTilting · d` from `T`. -/
theorem IsPartialTilting.of_additiveClosure {T W : C} {d : ℕ} (hT : IsPartialTilting T d)
    (hW : additiveClosure T W) : IsPartialTilting W d := by
  let _ := HasExt.standard C; obtain ⟨m, ⟨r⟩⟩ := additiveClosure_iff.mp hW
  have _ : HasProjectiveDimensionLT T (d + 1) := hT.1
  have _ : HasProjectiveDimensionLT (⨁ fun _ : Fin m ↦ T) (d + 1) :=
    (hasProjectiveDimensionLT_iff _ _).mpr fun i hi Y _ ↦ by
      apply (Ext.biproductAddEquiv (biproduct.isBilimit _) Y i).injective
      rw [map_zero]; ext; exact Ext.eq_zero_of_hasProjectiveDimensionLT _ (d + 1) hi
  exact ⟨r.hasProjectiveDimensionLT (d + 1), isSelfOrthogonal_of_additiveClosure hT.2 hW⟩

/-- Every object in `TauCeti.additiveClosure X` inherits `IsPartialCotilting · d` from `X`. -/
theorem IsPartialCotilting.of_additiveClosure {X W : C} {d : ℕ} (hX : IsPartialCotilting X d)
    (hW : additiveClosure X W) : IsPartialCotilting W d := by
  let _ := HasExt.standard C; obtain ⟨m, ⟨r⟩⟩ := additiveClosure_iff.mp hW
  have _ : HasInjectiveDimensionLT X (d + 1) := hX.1
  have _ : HasInjectiveDimensionLT (⨁ fun _ : Fin m ↦ X) (d + 1) :=
    (hasInjectiveDimensionLT_iff _ _).mpr fun i hi Y _ ↦ by
      apply (Ext.addEquivBiproduct Y (biproduct.isBilimit _) i).injective
      rw [map_zero]; ext; exact Ext.eq_zero_of_hasInjectiveDimensionLT _ (d + 1) hi
  exact ⟨r.hasInjectiveDimensionLT (d + 1), isSelfOrthogonal_of_additiveClosure hX.2 hW⟩

/-- Additive-closure invariance of `IsTiltingObject`. -/
theorem isTiltingObject_iff_of_additiveClosure_eq {T T' : C} {d : ℕ}
    (hadd : additiveClosure T = additiveClosure T') :
    IsTiltingObject T d ↔ IsTiltingObject T' d := by
  rw [isTiltingObject_iff, isTiltingObject_iff, hadd]
  exact and_congr_left fun _ ↦
    ⟨fun h ↦ h.of_additiveClosure (hadd ▸ additiveClosure_self T'),
      fun h ↦ h.of_additiveClosure (hadd.symm ▸ additiveClosure_self T)⟩

/-- Adding a direct summand `W ∈ TauCeti.additiveClosure T` preserves `IsTiltingObject · d`. -/
theorem isTiltingObject_biprod_iff_of_additiveClosure {T W : C} {d : ℕ}
    (hW : additiveClosure T W) : IsTiltingObject T d ↔ IsTiltingObject (T ⊞ W) d :=
  isTiltingObject_iff_of_additiveClosure_eq <| le_antisymm
    (additiveClosure_mono ((additiveClosure (T ⊞ W)).prop_of_retract
      (BinaryBiproduct.bicone T W).retract_left (additiveClosure_self _)))
    (additiveClosure_mono (additiveClosure_biprod (additiveClosure_self T) hW))

/-- Isomorphism invariance of `IsTiltingObject`. -/
theorem IsTiltingObject.of_iso {T T' : C} {d : ℕ} (e : T ≅ T') (hT : IsTiltingObject T d) :
    IsTiltingObject T' d :=
  (isTiltingObject_iff_of_additiveClosure_eq <| le_antisymm
    (additiveClosure_mono ((additiveClosure T').prop_of_iso e.symm (additiveClosure_self T')))
    (additiveClosure_mono ((additiveClosure T).prop_of_iso e (additiveClosure_self T)))).mp hT

/-- Isomorphism equivalence for `IsTiltingObject`. -/
theorem isTiltingObject_iff_of_iso {T T' : C} {d : ℕ} (e : T ≅ T') :
    IsTiltingObject T d ↔ IsTiltingObject T' d := ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Additive-closure invariance of `IsCotiltingObject`. -/
theorem isCotiltingObject_iff_of_additiveClosure_eq {X X' : C} {d : ℕ}
    (hadd : additiveClosure X = additiveClosure X') :
    IsCotiltingObject X d ↔ IsCotiltingObject X' d := by
  rw [isCotiltingObject_iff, isCotiltingObject_iff, hadd]
  exact and_congr_left fun _ ↦
    ⟨fun h ↦ h.of_additiveClosure (hadd ▸ additiveClosure_self X'),
      fun h ↦ h.of_additiveClosure (hadd.symm ▸ additiveClosure_self X)⟩

/-- Adding a direct summand `W ∈ TauCeti.additiveClosure X` preserves `IsCotiltingObject · d`. -/
theorem isCotiltingObject_biprod_iff_of_additiveClosure {X W : C} {d : ℕ}
    (hW : additiveClosure X W) : IsCotiltingObject X d ↔ IsCotiltingObject (X ⊞ W) d :=
  isCotiltingObject_iff_of_additiveClosure_eq <| le_antisymm
    (additiveClosure_mono ((additiveClosure (X ⊞ W)).prop_of_retract
      (BinaryBiproduct.bicone X W).retract_left (additiveClosure_self _)))
    (additiveClosure_mono (additiveClosure_biprod (additiveClosure_self X) hW))

/-- Isomorphism invariance of `IsCotiltingObject`. -/
theorem IsCotiltingObject.of_iso {X X' : C} {d : ℕ} (e : X ≅ X') (hX : IsCotiltingObject X d) :
    IsCotiltingObject X' d :=
  (isCotiltingObject_iff_of_additiveClosure_eq <| le_antisymm
    (additiveClosure_mono ((additiveClosure X').prop_of_iso e.symm (additiveClosure_self X')))
    (additiveClosure_mono ((additiveClosure X).prop_of_iso e (additiveClosure_self X)))).mp hX

/-- Isomorphism equivalence for `IsCotiltingObject`. -/
theorem isCotiltingObject_iff_of_iso {X X' : C} {d : ℕ} (e : X ≅ X') :
    IsCotiltingObject X d ↔ IsCotiltingObject X' d := ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- In degree `0`, `IsPartialTilting T 0 ↔ Projective T`. -/
theorem isPartialTilting_zero_iff {T : C} : IsPartialTilting T 0 ↔ Projective T := by
  rw [isPartialTilting_iff, ← projective_iff_hasProjectiveDimensionLE_zero]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, IsSelfOrthogonal.of_projective T⟩⟩

/-- In degree `0`, `IsTiltingObject T 0 ↔ Projective T ∧ isProjective C ≤ additiveClosure T`. -/
theorem isTiltingObject_zero_iff {T : C} :
    IsTiltingObject T 0 ↔ Projective T ∧ isProjective C ≤ additiveClosure T := by
  rw [isTiltingObject_iff, isPartialTilting_zero_iff, hasFiniteCoresolutionOfLength_zero_eq]

/-- In degree `0`, `IsPartialCotilting X 0 ↔ Injective X`. -/
theorem isPartialCotilting_zero_iff {X : C} : IsPartialCotilting X 0 ↔ Injective X := by
  rw [isPartialCotilting_iff, ← injective_iff_hasInjectiveDimensionLE_zero]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, IsSelfOrthogonal.of_injective X⟩⟩

/-- In degree `0`, `IsCotiltingObject X 0 ↔ Injective X ∧ isInjective C ≤ additiveClosure X`. -/
theorem isCotiltingObject_zero_iff {X : C} :
    IsCotiltingObject X 0 ↔ Injective X ∧ isInjective C ≤ additiveClosure X := by
  rw [isCotiltingObject_iff, isPartialCotilting_zero_iff, ← hasFiniteResolutionOfLength.property]

/-- Faithfulness on coresolved objects: if `X ∈ (additiveClosure T).hasFiniteCoresolution` and
every `f : X ⟶ T` vanishes, then `IsZero X`. -/
theorem isZero_of_hasFiniteCoresolution_additiveClosure {T X : C}
    (hX : (additiveClosure T).hasFiniteCoresolution X) (h0 : ∀ f : X ⟶ T, f = 0) : IsZero X := by
  obtain ⟨n, hn⟩ := hasFiniteCoresolution_iff.mp hX; cases hn with
  | zero X hXT =>
    exact (IsZero.iff_id_eq_zero _).mpr (hom_eq_zero_of_additiveClosure_right hXT h0 _)
  | succ S _ hS hE _ =>
    have hf : S.f = 0 := hom_eq_zero_of_additiveClosure_right hE h0 S.f; have := hS.mono_f
    rw [IsZero.iff_id_eq_zero, ← cancel_mono S.f, Category.id_comp, zero_comp, hf]

/-- For `IsTiltingObject T d` and `Projective P`, `(∀ f : P ⟶ T, f = 0) → IsZero P`. -/
theorem IsTiltingObject.isZero_of_projective_of_forall_hom_eq_zero {T P : C} {d : ℕ}
    (hT : IsTiltingObject T d) [Projective P] (h0 : ∀ f : P ⟶ T, f = 0) : IsZero P :=
  isZero_of_hasFiniteCoresolution_additiveClosure
    (hasFiniteCoresolutionOfLength.le_hasFiniteCoresolution P (hT.2 P ‹_›)) h0

/-- For `IsTiltingObject T d` and `Projective P`, `¬ IsZero P → ¬ IsZero T`. -/
theorem IsTiltingObject.not_isZero_of_projective {T P : C} {d : ℕ}
    (hT : IsTiltingObject T d) [Projective P] (hP : ¬ IsZero P) : ¬ IsZero T :=
  fun hZT ↦ hP (hT.isZero_of_projective_of_forall_hom_eq_zero fun f ↦ hZT.eq_of_tgt f 0)

/-- Dual cofaithfulness on resolved objects: if `Y ∈ (additiveClosure C₀).hasFiniteResolution` and
every `f : C₀ ⟶ Y` vanishes, then `IsZero Y`. -/
theorem isZero_of_hasFiniteResolution_additiveClosure {C₀ Y : C}
    (hY : (additiveClosure C₀).hasFiniteResolution Y) (h0 : ∀ f : C₀ ⟶ Y, f = 0) : IsZero Y := by
  obtain ⟨n, hn⟩ := hasFiniteResolution_iff.mp hY; cases hn with
  | zero Y hYC =>
    exact (IsZero.iff_id_eq_zero _).mpr (hom_eq_zero_of_additiveClosure_left hYC h0 _)
  | succ S _ hS hE _ =>
    have hg : S.g = 0 := hom_eq_zero_of_additiveClosure_left hE h0 S.g; have := hS.epi_g
    rw [IsZero.iff_id_eq_zero, ← cancel_epi S.g, Category.comp_id, comp_zero, hg]

/-- For `IsCotiltingObject C₀ d` and `Injective I`, `(∀ f : C₀ ⟶ I, f = 0) → IsZero I`. -/
theorem IsCotiltingObject.isZero_of_injective_of_forall_hom_eq_zero {C₀ I : C} {d : ℕ}
    (hC : IsCotiltingObject C₀ d) [Injective I] (h0 : ∀ f : C₀ ⟶ I, f = 0) : IsZero I :=
  isZero_of_hasFiniteResolution_additiveClosure
    (hasFiniteResolutionOfLength.le_hasFiniteResolution I (hC.2 I ‹_›)) h0

/-- For `IsCotiltingObject C₀ d` and `Injective I`, `¬ IsZero I → ¬ IsZero C₀`. -/
theorem IsCotiltingObject.not_isZero_of_injective {C₀ I : C} {d : ℕ}
    (hC : IsCotiltingObject C₀ d) [Injective I] (hI : ¬ IsZero I) : ¬ IsZero C₀ :=
  fun hZC ↦ hI (hC.isZero_of_injective_of_forall_hom_eq_zero fun f ↦ hZC.eq_of_src f 0)

end TiltingDefs

section EquivalenceInvariance

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D] (e : C ≌ D)

private lemma hasInjectiveDimensionLT_functor_obj_iff (X : C) (n : ℕ) :
    HasInjectiveDimensionLT (e.functor.obj X) n ↔ HasInjectiveDimensionLT X n := by
  have := e.functor.additive_of_preserves_binary_products
  let _ := HasExt.standard C; let _ := HasExt.standard D
  simp only [hasInjectiveDimensionLT_iff]
  refine ⟨fun h i hi Y α ↦ (e.extAddEquiv Y X i).injective (by rw [map_zero]; exact h i hi _),
    fun h i hi Y β ↦ ?_⟩
  let isoY : e.functor.obj (e.inverse.obj Y) ≅ Y := e.counitIso.app Y
  simpa only [AddEquivClass.map_eq_zero_iff] using h i hi ((e.extAddEquiv _ X i).symm
    ((extAddEquivOfIso isoY (Iso.refl _) i).symm β))

/-- An equivalence of abelian categories preserves and reflects `IsSelfOrthogonal`. -/
@[simp] theorem isSelfOrthogonal_functor_obj_iff {T : C} :
    IsSelfOrthogonal (e.functor.obj T) ↔ IsSelfOrthogonal T := by
  have := e.functor.additive_of_preserves_binary_products
  let _ := HasExt.standard C; let _ := HasExt.standard D
  simp only [isSelfOrthogonal_iff]
  refine ⟨fun h k α ↦ (e.extAddEquiv T T (k + 1)).injective (by rw [map_zero]; exact h k _),
    fun h k β ↦ ?_⟩
  obtain ⟨α, rfl⟩ := (e.extAddEquiv T T (k + 1)).surjective β; rw [h k α, map_zero]

/-- An equivalence of abelian categories preserves and reflects `IsPartialTilting`. -/
theorem isPartialTilting_functor_obj_iff {T : C} {d : ℕ} :
    IsPartialTilting (e.functor.obj T) d ↔ IsPartialTilting T d :=
  and_congr (e.hasProjectiveDimensionLT_functor_obj_iff T (d + 1))
    (isSelfOrthogonal_functor_obj_iff e)

/-- An equivalence of abelian categories preserves and reflects `IsPartialCotilting`. -/
theorem isPartialCotilting_functor_obj_iff {X : C} {d : ℕ} :
    IsPartialCotilting (e.functor.obj X) d ↔ IsPartialCotilting X d :=
  and_congr (hasInjectiveDimensionLT_functor_obj_iff e X (d + 1))
    (isSelfOrthogonal_functor_obj_iff e)

private lemma additiveClosure_le_inverseImage_inverse [e.functor.Additive] {T : C} :
    additiveClosure (e.functor.obj T) ≤ (additiveClosure T).inverseImage e.inverse := fun Y hY ↦ by
  change additiveClosure T (e.inverse.obj Y)
  rw [← additiveClosure_map_iff e.functor]
  exact (additiveClosure (e.functor.obj T)).prop_of_iso (e.counitIso.app Y).symm hY

/-- An equivalence of abelian categories preserves and reflects `IsTiltingObject`. -/
theorem isTiltingObject_functor_obj_iff {T : C} {d : ℕ} :
    IsTiltingObject (e.functor.obj T) d ↔ IsTiltingObject T d := by
  have := e.functor.additive_of_preserves_binary_products
  have := e.inverse.additive_of_preserves_binary_products
  rw [isTiltingObject_iff, isTiltingObject_iff, isPartialTilting_functor_obj_iff]
  refine and_congr_right fun _ ↦ ⟨fun h P hP ↦ ?_, fun h Q hQ ↦ ?_⟩
  · have hFP : isProjective D (e.functor.obj P) :=
      projective_iff_hasProjectiveDimensionLT_one.mpr
        ((e.hasProjectiveDimensionLT_functor_obj_iff P 1).mpr
          (projective_iff_hasProjectiveDimensionLT_one.mp hP))
    exact ((additiveClosure T).hasFiniteCoresolutionOfLength d).prop_of_iso (e.unitIso.app P).symm
      (hasFiniteCoresolutionOfLength.map_exactFunctor e.inverse
        (additiveClosure_le_inverseImage_inverse e) _ (h _ hFP))
  · have hIQ : isProjective C (e.inverse.obj Q) :=
      projective_iff_hasProjectiveDimensionLT_one.mpr
        ((e.symm.hasProjectiveDimensionLT_functor_obj_iff Q 1).mpr
          (projective_iff_hasProjectiveDimensionLT_one.mp hQ))
    exact ((additiveClosure (e.functor.obj T)).hasFiniteCoresolutionOfLength d).prop_of_iso
      (e.counitIso.app Q)
      (hasFiniteCoresolutionOfLength.map_exactFunctor
        (Q := additiveClosure (e.functor.obj T)) e.functor
        (fun X hX ↦ (additiveClosure_map_iff e.functor T X).mpr hX) _ (h _ hIQ))

/-- An equivalence of abelian categories preserves and reflects `IsCotiltingObject`. -/
theorem isCotiltingObject_functor_obj_iff {X : C} {d : ℕ} :
    IsCotiltingObject (e.functor.obj X) d ↔ IsCotiltingObject X d := by
  have := e.functor.additive_of_preserves_binary_products
  have := e.inverse.additive_of_preserves_binary_products
  rw [isCotiltingObject_iff, isCotiltingObject_iff, isPartialCotilting_functor_obj_iff]
  refine and_congr_right fun _ ↦ ⟨fun h I hI ↦ ?_, fun h J hJ ↦ ?_⟩
  · have hFI : isInjective D (e.functor.obj I) :=
      injective_iff_hasInjectiveDimensionLT_one.mpr
        ((hasInjectiveDimensionLT_functor_obj_iff e I 1).mpr
          (injective_iff_hasInjectiveDimensionLT_one.mp hI))
    exact ((additiveClosure X).hasFiniteResolutionOfLength d).prop_of_iso (e.unitIso.app I).symm
      (hasFiniteResolutionOfLength.map_exactFunctor e.inverse
        (additiveClosure_le_inverseImage_inverse e) _ (h _ hFI))
  · have hIJ : isInjective C (e.inverse.obj J) :=
      injective_iff_hasInjectiveDimensionLT_one.mpr
        ((hasInjectiveDimensionLT_functor_obj_iff e.symm J 1).mpr
          (injective_iff_hasInjectiveDimensionLT_one.mp hJ))
    exact ((additiveClosure (e.functor.obj X)).hasFiniteResolutionOfLength d).prop_of_iso
      (e.counitIso.app J)
      (hasFiniteResolutionOfLength.map_exactFunctor
        (Q := additiveClosure (e.functor.obj X)) e.functor
        (fun Y hY ↦ (additiveClosure_map_iff e.functor X Y).mpr hY) _ (h _ hIJ))

end EquivalenceInvariance

end CategoryTheory.Abelian
