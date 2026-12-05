module

public import PaperLib.RepresentationTheory.Tilting.Defs.TiltingObject
public import TauCeti.Algebra.Category.FGModuleCat.Projective
public import TauCeti.RepresentationTheory.Quiver.Kronecker.Indecomposable
public import TauCeti.RepresentationTheory.Quiver.Representation.Projective.Basic

import TauCeti.Algebra.Category.FGModuleCat.Semisimple
import TauCeti.CategoryTheory.AlmostSplit.Ext
import TauCeti.RepresentationTheory.Quiver.Kronecker.AlmostSplit
import TauCeti.RepresentationTheory.Quiver.Kronecker.Injective

/-!
# Tilting and Cotilting Witnesses on the Oriented `A₂` Quiver and `FGModuleCat`

This module provides explicit positive, negative, and separation witnesses for self-orthogonal,
partial `d`-tilting, `d`-tilting, partial `d`-cotilting, and `d`-cotilting objects in
`QuiverRep k (Quiver.Kronecker Unit)` (the oriented $A_2$ quiver $1 \to 2$) and
`FGModuleCat.{u} k` over a field `k`.

## Main declarations

* `CategoryTheory.Abelian.kroneckerAPRTilting`: the Auslander--Platzeck--Reiten object
  $P_1 \oplus S_1$ on the oriented $A_2$ quiver `Quiver.Kronecker Unit`, which is partial
  `1`-tilting and partial `0`-cotilting but not projective.
* `CategoryTheory.Abelian.hasProjectiveDimensionLE_simpleRep_biprod_kronecker`,
  `not_isSelfOrthogonal_simpleRep_biprod_kronecker`: separation witness $S_1 \oplus S_2$ with
  projective dimension at most `1` and nonvanishing self-`Ext¹`.
* `CategoryTheory.Abelian.isTiltingObject_fgModuleCat_self`,
  `isCotiltingObject_fgModuleCat_self`, `not_isTiltingObject_fgModuleCat_zero`,
  `not_isCotiltingObject_fgModuleCat_zero`: `0`-tilting and `0`-cotilting witnesses in
  `FGModuleCat.{u} k`.
* `CategoryTheory.Abelian.exists_nontrivial_isTiltingObject`,
  `exists_nontrivial_isCotiltingObject`, `exists_nontrivial_isPartialTilting_not_projective`:
  bundled `[Nontrivial]` existential separation witnesses.
-/

@[expose] public section

universe u

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

namespace CategoryTheory.Abelian

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty TauCeti ZeroObject

section KroneckerWitnesses

open Quiver.Kronecker

variable (k : Type) [Field k]

/-- On the oriented $A_2$ quiver `Quiver.Kronecker Unit`, $P_2 \cong S_2$. -/
theorem nonempty_iso_indecProjRep_tgt_simpleRep_kronecker :
    Nonempty (indecProjRep k (Quiver.Kronecker Unit) tgt ≅
      simpleRep k (Quiver.Kronecker Unit) tgt) := by
  rcases nonempty_iso_simpleRep_src_or_simpleRep_tgt_or_indecProjRep_of_indecomposable_kronecker
    (indecProjRep k (Quiver.Kronecker Unit) tgt)
    (indecomposable_indecProjRep_of_isAcyclic Quiver.Kronecker.isAcyclic tgt) with h | h | h
  · obtain ⟨e⟩ := h; have hd := congrFun (dimVector_eq_of_iso e) tgt
    rw [dimVector_indecProjRep, dimVector_simpleRep] at hd; simp at hd
  · exact h
  · obtain ⟨e⟩ := h; exact False.elim
      (not_nonempty_indecProjRep_iso_of_isAcyclic Quiver.Kronecker.isAcyclic src_ne_tgt.symm ⟨e⟩)

/-- On the oriented $A_2$ quiver, $\mathrm{pd}(S_1) \le 1$ via `0 ⟶ S₂ ⟶ P₁ ⟶ S₁ ⟶ 0`. -/
theorem hasProjectiveDimensionLE_simpleRep_kronecker_src :
    HasProjectiveDimensionLE (simpleRep k (Quiver.Kronecker Unit) src) 1 := by
  obtain ⟨e₂⟩ := nonempty_iso_indecProjRep_tgt_simpleRep_kronecker k
  have hproj₂ : Projective (simpleRep k (Quiver.Kronecker Unit) tgt) :=
    Projective.of_iso e₂ (projective_indecProjRep tgt)
  exact (shortExact_kroneckerARSequence k Unit).hasProjectiveDimensionLT_X₃ 1
    (projective_iff_hasProjectiveDimensionLT_one.mp hproj₂)
    (inferInstanceAs (HasProjectiveDimensionLT (indecProjRep k (Quiver.Kronecker Unit) src) 2))

/-- The Auslander--Platzeck--Reiten object $T_{\mathrm{APR}} := P_1 \oplus S_1$ on the oriented
$A_2$ quiver `Quiver.Kronecker Unit`. -/
noncomputable def kroneckerAPRTilting : QuiverRep k (Quiver.Kronecker Unit) :=
  indecProjRep k (Quiver.Kronecker Unit) src ⊞ simpleRep k (Quiver.Kronecker Unit) src

/-- Definitional equation for `kroneckerAPRTilting k`. -/
lemma kroneckerAPRTilting_def :
    kroneckerAPRTilting k =
      (indecProjRep k (Quiver.Kronecker Unit) src ⊞ simpleRep k (Quiver.Kronecker Unit) src) := rfl

/-- `QuiverRep.{0, 0, 0, 0} k (Quiver.Kronecker Unit)` is `[Nontrivial]`. -/
theorem nontrivial_quiverRep_kronecker :
    Nontrivial (QuiverRep.{0, 0, 0, 0} k (Quiver.Kronecker Unit)) :=
  ⟨⟨0, indecProjRep k (Quiver.Kronecker Unit) src, fun h ↦
    not_isZero_indecProjRep (k := k) (Q := Quiver.Kronecker Unit) src (h ▸ isZero_zero _)⟩⟩

/-- `kroneckerAPRTilting k` is nonzero. -/
theorem not_isZero_kroneckerAPRTilting : ¬ IsZero (kroneckerAPRTilting k) := fun h ↦
  not_isZero_indecProjRep (k := k) (Q := Quiver.Kronecker Unit) src
    (IsZero.of_mono (biprod.inl : indecProjRep k (Quiver.Kronecker Unit) src ⟶ _)
      (kroneckerAPRTilting_def k ▸ h))

/-- `kroneckerAPRTilting k` ($P_1 \oplus S_1 \cong I_2 \oplus I_1$) is partial `0`-cotilting. -/
theorem isPartialCotilting_kroneckerAPRTilting :
    IsPartialCotilting (kroneckerAPRTilting k) 0 := by
  rw [kroneckerAPRTilting_def]
  obtain ⟨e₁⟩ := nonempty_iso_indecInjRep_tgt_indecProjRep_kronecker k Unit
  obtain ⟨e₂⟩ := nonempty_iso_indecInjRep_src_simpleRep_kronecker k Unit
  have _ : Injective (indecProjRep k (Quiver.Kronecker Unit) src) :=
    Injective.of_iso e₁ inferInstance
  have _ : Injective (simpleRep k (Quiver.Kronecker Unit) src) :=
    Injective.of_iso e₂ inferInstance
  have hid : HasInjectiveDimensionLE (indecProjRep k (Quiver.Kronecker Unit) src ⊞
      simpleRep k (Quiver.Kronecker Unit) src) 0 := inferInstance
  exact isPartialCotilting_zero_iff.mpr ((injective_iff_hasInjectiveDimensionLE_zero _).mpr hid)

/-- `kroneckerAPRTilting k` ($P_1 \oplus S_1$) is partial `1`-tilting. -/
theorem isPartialTilting_kroneckerAPRTilting : IsPartialTilting (kroneckerAPRTilting k) 1 := by
  have hso := (isPartialCotilting_kroneckerAPRTilting k).2
  rw [kroneckerAPRTilting_def] at hso ⊢
  have _ := hasProjectiveDimensionLE_simpleRep_kronecker_src k; exact ⟨inferInstance, hso⟩

/-- `kroneckerAPRTilting k` is not projective. -/
theorem not_projective_kroneckerAPRTilting : ¬ Projective (kroneckerAPRTilting k) := by
  intro hproj; rw [kroneckerAPRTilting_def] at hproj
  have : Projective (kroneckerARSequence k Unit).X₃ :=
    Retract.projective (BinaryBiproduct.bicone (indecProjRep k (Quiver.Kronecker Unit) src)
      (simpleRep k (Quiver.Kronecker Unit) src)).retract_right
  exact (isRightAlmostSplit_kroneckerARSequence_g k Unit).not_isSplitEpi
    (shortExact_kroneckerARSequence k Unit).splittingOfProjective.isSplitEpi_g

/-- `kroneckerAPRTilting k` is not partial `0`-tilting. -/
theorem not_isPartialTilting_kroneckerAPRTilting_zero :
    ¬ IsPartialTilting (kroneckerAPRTilting k) 0 :=
  mt isPartialTilting_zero_iff.mp (not_projective_kroneckerAPRTilting k)

/-- $P_1$ belongs to `(additiveClosure (kroneckerAPRTilting k)).hasFiniteCoresolutionOfLength 1`. -/
theorem hasFiniteCoresolutionOfLength_kroneckerAPRTilting_src :
    (additiveClosure (kroneckerAPRTilting k)).hasFiniteCoresolutionOfLength 1
      (indecProjRep k (Quiver.Kronecker Unit) src) :=
  hasFiniteCoresolutionOfLength.le_succ (additiveClosure (kroneckerAPRTilting k)) 0 _
    (.zero _ ((additiveClosure (kroneckerAPRTilting k)).prop_of_retract
      (BinaryBiproduct.bicone (indecProjRep k (Quiver.Kronecker Unit) src)
        (simpleRep k (Quiver.Kronecker Unit) src)).retract_left (additiveClosure_self _)))

/-- $P_2$ belongs to `(additiveClosure (kroneckerAPRTilting k)).hasFiniteCoresolutionOfLength 1`. -/
theorem hasFiniteCoresolutionOfLength_kroneckerAPRTilting_tgt :
    (additiveClosure (kroneckerAPRTilting k)).hasFiniteCoresolutionOfLength 1
      (indecProjRep k (Quiver.Kronecker Unit) tgt) := by
  obtain ⟨e₂⟩ := nonempty_iso_indecProjRep_tgt_simpleRep_kronecker k
  have hP₁ : additiveClosure (kroneckerAPRTilting k)
      (indecProjRep k (Quiver.Kronecker Unit) src) :=
    (additiveClosure (kroneckerAPRTilting k)).prop_of_retract
      (BinaryBiproduct.bicone (indecProjRep k (Quiver.Kronecker Unit) src)
        (simpleRep k (Quiver.Kronecker Unit) src)).retract_left (additiveClosure_self _)
  have hS₁ : additiveClosure (kroneckerAPRTilting k) (simpleRep k (Quiver.Kronecker Unit) src) :=
    (additiveClosure (kroneckerAPRTilting k)).prop_of_retract
      (BinaryBiproduct.bicone (indecProjRep k (Quiver.Kronecker Unit) src)
        (simpleRep k (Quiver.Kronecker Unit) src)).retract_right (additiveClosure_self _)
  exact ((additiveClosure (kroneckerAPRTilting k)).hasFiniteCoresolutionOfLength 1).prop_of_iso
    e₂.symm
    (.succ (kroneckerARSequence k Unit) 0 (shortExact_kroneckerARSequence k Unit) hP₁ (.zero _ hS₁))

/-- On the oriented $A_2$ quiver, $S_1 \oplus S_2$ has projective dimension at most `1`. -/
theorem hasProjectiveDimensionLE_simpleRep_biprod_kronecker :
    HasProjectiveDimensionLE
      (simpleRep k (Quiver.Kronecker Unit) src ⊞ simpleRep k (Quiver.Kronecker Unit) tgt) 1 := by
  obtain ⟨e₂⟩ := nonempty_iso_indecProjRep_tgt_simpleRep_kronecker k
  have _ : Projective (simpleRep k (Quiver.Kronecker Unit) tgt) :=
    Projective.of_iso e₂ (projective_indecProjRep tgt)
  have _ := hasProjectiveDimensionLE_simpleRep_kronecker_src k; infer_instance

/-- On the oriented $A_2$ quiver, $S_1 \oplus S_2$ is not self-orthogonal
($\mathrm{Ext}^1(S_1, S_2) \neq 0$). -/
theorem not_isSelfOrthogonal_simpleRep_biprod_kronecker :
    ¬ IsSelfOrthogonal
      (simpleRep k (Quiver.Kronecker Unit) src ⊞ simpleRep k (Quiver.Kronecker Unit) tgt) := by
  let _ := HasExt.standard (QuiverRep k (Quiver.Kronecker Unit)); intro hso
  exact ((shortExact_kroneckerARSequence k Unit).isLeftAlmostSplit_f_iff_extClass.mp
    (isLeftAlmostSplit_kroneckerARSequence_f k Unit)).1
    ((isSelfOrthogonal_biprod_iff.mp hso).2.2.1 0 (shortExact_kroneckerARSequence k Unit).extClass)

/-- On the oriented $A_2$ quiver, $S_1 \oplus S_2$ is not partial `d`-tilting for any `d : ℕ`. -/
theorem not_isPartialTilting_simpleRep_biprod_kronecker (d : ℕ) :
    ¬ IsPartialTilting
      (simpleRep k (Quiver.Kronecker Unit) src ⊞ simpleRep k (Quiver.Kronecker Unit) tgt) d :=
  fun h ↦ not_isSelfOrthogonal_simpleRep_biprod_kronecker k h.2

/-- On the oriented $A_2$ quiver, $S_1 \oplus S_2$ is not partial `d`-cotilting for any `d : ℕ`. -/
theorem not_isPartialCotilting_simpleRep_biprod_kronecker (d : ℕ) :
    ¬ IsPartialCotilting
      (simpleRep k (Quiver.Kronecker Unit) src ⊞ simpleRep k (Quiver.Kronecker Unit) tgt) d :=
  fun h ↦ not_isSelfOrthogonal_simpleRep_biprod_kronecker k h.2

end KroneckerWitnesses

section FGModuleCatWitnesses

variable {k : Type u} [Field k]

private lemma additiveClosure_fgModuleCat_self (X : FGModuleCat.{u} k) :
    additiveClosure (FGModuleCat.of k k) X := by
  let ι := Fin (Module.finrank k X)
  let f : ι → FGModuleCat.{u} k := fun _ ↦ FGModuleCat.of k k
  let F := forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)
  have := preservesBiproduct_of_preservesProduct F (f := f)
  let e₁ : F.obj X ≅ ModuleCat.of k (ι → k) := (Module.finBasis k X).equivFun.toModuleIso
  let e₂ : ModuleCat.of k (ι → k) ≅ ⨁ fun _ : ι ↦ ModuleCat.of k k :=
    (ModuleCat.biproductIsoPi fun _ : ι ↦ ModuleCat.of k k).symm
  exact additiveClosure_iff.mpr
    ⟨Module.finrank k X, ⟨(F.preimageIso (e₁ ≪≫ e₂ ≪≫ (F.mapBiproduct f).symm)).retract⟩⟩

private lemma not_isZero_fgModuleCat_self : ¬ IsZero (FGModuleCat.of k k) := fun h ↦ by
  have hsub : Subsingleton (FGModuleCat.of k k : Type u) :=
    ModuleCat.subsingleton_of_isZero ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map_isZero h)
  exact one_ne_zero (hsub.elim (1 : k) (0 : k))

/-- Over any field `k`, `FGModuleCat.{u} k` is `[Nontrivial]`. -/
theorem nontrivial_fgModuleCat : Nontrivial (FGModuleCat.{u} k) :=
  ⟨⟨0, FGModuleCat.of k k, fun h ↦ not_isZero_fgModuleCat_self (h ▸ isZero_zero _)⟩⟩

/-- `FGModuleCat.of k k` is a `0`-tilting object in `FGModuleCat.{u} k`. -/
theorem isTiltingObject_fgModuleCat_self : IsTiltingObject (FGModuleCat.of k k) 0 :=
  isTiltingObject_zero_iff.mpr
    ⟨FGModuleCat.projective k _, fun X _ ↦ additiveClosure_fgModuleCat_self X⟩

/-- `FGModuleCat.of k k` is a `0`-cotilting object in `FGModuleCat.{u} k`. -/
theorem isCotiltingObject_fgModuleCat_self : IsCotiltingObject (FGModuleCat.of k k) 0 :=
  isCotiltingObject_zero_iff.mpr
    ⟨IsFiniteSemisimpleCategory.injective _, fun X _ ↦ additiveClosure_fgModuleCat_self X⟩

/-- `(0 : FGModuleCat.{u} k)` is not a `d`-tilting object for any `d : ℕ`. -/
theorem not_isTiltingObject_fgModuleCat_zero (d : ℕ) :
    ¬ IsTiltingObject (0 : FGModuleCat.{u} k) d := fun h ↦ by
  have _ : Projective (FGModuleCat.of k k) := FGModuleCat.projective k _
  exact h.not_isZero_of_projective (P := FGModuleCat.of k k) not_isZero_fgModuleCat_self
    (isZero_zero _)

/-- `(0 : FGModuleCat.{u} k)` is not a `d`-cotilting object for any `d : ℕ`. -/
theorem not_isCotiltingObject_fgModuleCat_zero (d : ℕ) :
    ¬ IsCotiltingObject (0 : FGModuleCat.{u} k) d := fun h ↦ by
  have _ : Injective (FGModuleCat.of k k) := IsFiniteSemisimpleCategory.injective _
  exact h.not_isZero_of_injective (I := FGModuleCat.of k k) not_isZero_fgModuleCat_self
    (isZero_zero _)

end FGModuleCatWitnesses

section ExistentialWitnesses

/-- Nontrivial abelian category witness with both positive and negative `IsTiltingObject` objects
(`FGModuleCat.{0} ℚ`). -/
theorem exists_nontrivial_isTiltingObject (d : ℕ) :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Abelian C) (_ : Nontrivial C) (T X : C),
      IsTiltingObject T d ∧ ¬ IsTiltingObject X d :=
  ⟨FGModuleCat.{0} ℚ, inferInstance, inferInstance, nontrivial_fgModuleCat,
    FGModuleCat.of ℚ ℚ, (0 : FGModuleCat.{0} ℚ),
    isTiltingObject_fgModuleCat_self.mono (Nat.zero_le d),
    not_isTiltingObject_fgModuleCat_zero d⟩

/-- Nontrivial abelian category witness with both positive and negative `IsCotiltingObject` objects
(`FGModuleCat.{0} ℚ`). -/
theorem exists_nontrivial_isCotiltingObject (d : ℕ) :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Abelian C) (_ : Nontrivial C) (T X : C),
      IsCotiltingObject T d ∧ ¬ IsCotiltingObject X d :=
  ⟨FGModuleCat.{0} ℚ, inferInstance, inferInstance, nontrivial_fgModuleCat,
    FGModuleCat.of ℚ ℚ, (0 : FGModuleCat.{0} ℚ),
    isCotiltingObject_fgModuleCat_self.mono (Nat.zero_le d),
    not_isCotiltingObject_fgModuleCat_zero d⟩

/-- Nontrivial abelian category witness separating classical partial `1`-tilting from `0`-tilting
and bounded projective dimension from self-orthogonality (`QuiverRep ℚ (Quiver.Kronecker Unit)`). -/
theorem exists_nontrivial_isPartialTilting_not_projective :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Abelian C) (_ : Nontrivial C) (T X : C),
      IsPartialTilting T 1 ∧ ¬ IsPartialTilting T 0 ∧
        HasProjectiveDimensionLE X 1 ∧ ¬ IsSelfOrthogonal X :=
  ⟨QuiverRep.{0, 0, 0, 0} ℚ (Quiver.Kronecker Unit), inferInstance, inferInstance,
    nontrivial_quiverRep_kronecker ℚ, kroneckerAPRTilting ℚ,
    simpleRep ℚ (Quiver.Kronecker Unit) Quiver.Kronecker.src ⊞
      simpleRep ℚ (Quiver.Kronecker Unit) Quiver.Kronecker.tgt,
    isPartialTilting_kroneckerAPRTilting ℚ, not_isPartialTilting_kroneckerAPRTilting_zero ℚ,
    hasProjectiveDimensionLE_simpleRep_biprod_kronecker ℚ,
    not_isSelfOrthogonal_simpleRep_biprod_kronecker ℚ⟩

end ExistentialWitnesses

end CategoryTheory.Abelian
