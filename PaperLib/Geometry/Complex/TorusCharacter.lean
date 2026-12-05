/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Compact.TorusUnitary.TorusChar

import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Algebraic and Unitary Character Groups of Lattices and Thin Subsets

This module develops the algebraic character group `CharacterGroup Λ = Multiplicative Λ →* ℂˣ`
and unitary character group `UnitaryCharacterGroup Λ = Multiplicative Λ →* Circle` of an additive
abelian group `Λ`, functorial restriction along additive homomorphisms, surjectivity of unitary
restriction along injections via Baer divisibility of `UnitAddCircle`, canonical identification of
restriction kernels with character groups of quotients (and with compact tori `TorusChar r` in the
finitely generated torsion-free-quotient case), and thin / arithmetic thin subsets of character
groups.

## Main declarations

* `TauCeti.CharacterGroup`, `TauCeti.UnitaryCharacterGroup`, `TauCeti.toCharacterGroup`,
  `TauCeti.toCharacterGroup_injective`, `TauCeti.unitaryCharacterGroupFinEquiv`: algebraic and
  unitary character groups, canonical unitary inclusion, and identification with `TorusChar N`.
* `TauCeti.characterRes`, `TauCeti.unitaryCharacterRes`, `TauCeti.unitaryCharacterGroupCongr`:
  contravariant functorial restriction and unitary congruence.
* `TauCeti.characterResKer`, `TauCeti.unitaryCharacterResKer`,
  `TauCeti.comap_toCharacterGroup_characterResKer`, `TauCeti.unitaryCharacterRes_surjective`,
  `TauCeti.characterResKerEquivQuotient`, `TauCeti.unitaryCharacterResKerEquivQuotient`:
  restriction kernels, surjectivity for injective maps, and quotient character identifications.
* `TauCeti.moduleFree_quotient_of_isAddTorsionFree`, `TauCeti.finrank_quotient_range_add_finrank`,
  `TauCeti.finrank_quotient_range`, `TauCeti.unitaryCharacterGroupEquivTorusCharOfBasis`,
  `TauCeti.unitaryCharacterResKerEquivTorusChar`: free finite-rank quotient rank formula and
  torus identification of unitary restriction kernels.
* `TauCeti.IsSubtorusLattice`, `TauCeti.IsThinCharacterSet`,
  `TauCeti.IsArithmeticThinCharacterSet`: subtorus lattices, (arithmetic) thin subsets of
  `CharacterGroup Λ`, union/translation/inversion closure, unitary slices
  (`preimage_toCharacterGroup`), strictness (`exists_unitary_not_mem`, `ne_univ`,
  `preimage_toCharacterGroup_ne_univ`), and witnesses on `ℤ` and `ℤ × ℤ`.
-/

@[expose] public section

noncomputable section

open PaperLib

namespace TauCeti

/-! ### Algebraic and Unitary Character Groups -/

section CharacterGroups

/-- The algebraic character group $\mathrm{Hom}(\Lambda, \mathbb{C}^\times)$. -/
abbrev CharacterGroup (Λ : Type*) [AddCommGroup Λ] : Type _ := Multiplicative Λ →* ℂˣ

/-- The unitary character group $\mathrm{Hom}(\Lambda, S^1)$. -/
abbrev UnitaryCharacterGroup (Λ : Type*) [AddCommGroup Λ] : Type _ := Multiplicative Λ →* Circle

variable {Λ Λ' Λ'' : Type*} [AddCommGroup Λ] [AddCommGroup Λ'] [AddCommGroup Λ'']

/-- Canonical inclusion `UnitaryCharacterGroup Λ →* CharacterGroup Λ` via `Circle.toUnits`. -/
def toCharacterGroup : UnitaryCharacterGroup Λ →* CharacterGroup Λ where
  toFun χ := Circle.toUnits.comp χ
  map_one' := MonoidHom.ext fun _ ↦ map_one Circle.toUnits
  map_mul' χ₁ χ₂ := MonoidHom.ext fun x ↦ map_mul Circle.toUnits (χ₁ x) (χ₂ x)

theorem toCharacterGroup_def (χ : UnitaryCharacterGroup Λ) :
    toCharacterGroup χ = Circle.toUnits.comp χ := rfl

@[simp, grind =]
theorem toCharacterGroup_apply (χ : UnitaryCharacterGroup Λ) (x : Multiplicative Λ) :
    toCharacterGroup χ x = Circle.toUnits (χ x) := rfl

@[simp]
theorem coe_toCharacterGroup_apply (χ : UnitaryCharacterGroup Λ) (x : Multiplicative Λ) :
    ((toCharacterGroup χ x : ℂˣ) : ℂ) = (χ x : ℂ) := rfl

/-- The canonical inclusion `toCharacterGroup` is injective. -/
theorem toCharacterGroup_injective : Function.Injective (toCharacterGroup (Λ := Λ)) :=
  fun _ _ h ↦ MonoidHom.ext fun x ↦
    Circle.coe_inj.mp (congrArg (fun u : ℂˣ ↦ (u : ℂ)) (DFunLike.congr_fun h x))

/-- Canonical isomorphism identifying `UnitaryCharacterGroup (Fin N → ℤ)` with `TorusChar N`. -/
def unitaryCharacterGroupFinEquiv (N : ℕ) : UnitaryCharacterGroup (Fin N → ℤ) ≃* TorusChar N :=
  (TorusChar.equivMonoidHom (N := N)).symm

theorem unitaryCharacterGroupFinEquiv_def (N : ℕ) :
    unitaryCharacterGroupFinEquiv N = (TorusChar.equivMonoidHom (N := N)).symm := rfl

@[simp, grind =]
theorem unitaryCharacterGroupFinEquiv_apply (N : ℕ)
    (χ : UnitaryCharacterGroup (Fin N → ℤ)) (i : Fin N) :
    unitaryCharacterGroupFinEquiv N χ i = χ (Multiplicative.ofAdd (Pi.single i 1)) := rfl

@[simp, grind =]
theorem unitaryCharacterGroupFinEquiv_symm_apply (N : ℕ)
    (χ : TorusChar N) (x : Multiplicative (Fin N → ℤ)) :
    (unitaryCharacterGroupFinEquiv N).symm χ x = χ.eval x.toAdd := rfl

/-- Contravariant restriction `CharacterGroup Λ →* CharacterGroup Λ'` along `φ : Λ' →+ Λ`. -/
def characterRes (φ : Λ' →+ Λ) : CharacterGroup Λ →* CharacterGroup Λ' where
  toFun χ := χ.comp φ.toMultiplicative
  map_one' := MonoidHom.ext fun _ ↦ rfl
  map_mul' _ _ := MonoidHom.ext fun _ ↦ rfl

theorem characterRes_def (φ : Λ' →+ Λ) (χ : CharacterGroup Λ) :
    characterRes φ χ = χ.comp φ.toMultiplicative := rfl

@[simp, grind =]
theorem characterRes_apply (φ : Λ' →+ Λ) (χ : CharacterGroup Λ) (x : Multiplicative Λ') :
    characterRes φ χ x = χ (Multiplicative.ofAdd (φ x.toAdd)) := rfl

@[simp]
theorem characterRes_id : characterRes (AddMonoidHom.id Λ) = MonoidHom.id (CharacterGroup Λ) :=
  MonoidHom.ext fun _ ↦ MonoidHom.ext fun _ ↦ rfl

@[simp]
theorem characterRes_comp (φ : Λ' →+ Λ) (ψ : Λ'' →+ Λ') :
    characterRes (φ.comp ψ) = (characterRes ψ).comp (characterRes φ) :=
  MonoidHom.ext fun _ ↦ MonoidHom.ext fun _ ↦ rfl

/-- Contravariant restriction `UnitaryCharacterGroup Λ →* UnitaryCharacterGroup Λ'` along
`φ : Λ' →+ Λ`. -/
def unitaryCharacterRes (φ : Λ' →+ Λ) :
    UnitaryCharacterGroup Λ →* UnitaryCharacterGroup Λ' where
  toFun χ := χ.comp φ.toMultiplicative
  map_one' := MonoidHom.ext fun _ ↦ rfl
  map_mul' _ _ := MonoidHom.ext fun _ ↦ rfl

theorem unitaryCharacterRes_def (φ : Λ' →+ Λ) (χ : UnitaryCharacterGroup Λ) :
    unitaryCharacterRes φ χ = χ.comp φ.toMultiplicative := rfl

@[simp, grind =]
theorem unitaryCharacterRes_apply (φ : Λ' →+ Λ) (χ : UnitaryCharacterGroup Λ)
    (x : Multiplicative Λ') :
    unitaryCharacterRes φ χ x = χ (Multiplicative.ofAdd (φ x.toAdd)) := rfl

@[simp]
theorem unitaryCharacterRes_id :
    unitaryCharacterRes (AddMonoidHom.id Λ) = MonoidHom.id (UnitaryCharacterGroup Λ) :=
  MonoidHom.ext fun _ ↦ MonoidHom.ext fun _ ↦ rfl

@[simp]
theorem unitaryCharacterRes_comp (φ : Λ' →+ Λ) (ψ : Λ'' →+ Λ') :
    unitaryCharacterRes (φ.comp ψ) = (unitaryCharacterRes ψ).comp (unitaryCharacterRes φ) :=
  MonoidHom.ext fun _ ↦ MonoidHom.ext fun _ ↦ rfl

/-- Compatibility of `characterRes` and `unitaryCharacterRes` with `toCharacterGroup`. -/
theorem characterRes_comp_toCharacterGroup (φ : Λ' →+ Λ) :
    (characterRes φ).comp (toCharacterGroup (Λ := Λ)) =
      (toCharacterGroup (Λ := Λ')).comp (unitaryCharacterRes φ) :=
  MonoidHom.ext fun _ ↦ MonoidHom.ext fun _ ↦ rfl

@[simp, grind =]
theorem characterRes_toCharacterGroup (φ : Λ' →+ Λ) (χ : UnitaryCharacterGroup Λ) :
    characterRes φ (toCharacterGroup χ) = toCharacterGroup (unitaryCharacterRes φ χ) :=
  DFunLike.congr_fun (characterRes_comp_toCharacterGroup φ) χ

/-- Contravariant isomorphism `UnitaryCharacterGroup Λ ≃* UnitaryCharacterGroup Λ'` induced by
`e : Λ' ≃+ Λ`. -/
def unitaryCharacterGroupCongr (e : Λ' ≃+ Λ) :
    UnitaryCharacterGroup Λ ≃* UnitaryCharacterGroup Λ' where
  toFun := unitaryCharacterRes e.toAddMonoidHom
  invFun := unitaryCharacterRes e.symm.toAddMonoidHom
  left_inv _ := MonoidHom.ext fun _ ↦ by simp
  right_inv _ := MonoidHom.ext fun _ ↦ by simp
  map_mul' _ _ := MonoidHom.ext fun _ ↦ rfl

@[simp, grind =]
theorem unitaryCharacterGroupCongr_apply (e : Λ' ≃+ Λ) (χ : UnitaryCharacterGroup Λ)
    (x : Multiplicative Λ') :
    unitaryCharacterGroupCongr e χ x = χ (Multiplicative.ofAdd (e x.toAdd)) := rfl

@[simp, grind =]
theorem unitaryCharacterGroupCongr_symm_apply (e : Λ' ≃+ Λ) (χ : UnitaryCharacterGroup Λ')
    (x : Multiplicative Λ) :
    (unitaryCharacterGroupCongr e).symm χ x = χ (Multiplicative.ofAdd (e.symm x.toAdd)) := rfl

end CharacterGroups

/-! ### Restriction Kernels, Surjectivity, and Quotient Identifications -/

section RestrictionKernels

variable {Λ Λ' : Type*} [AddCommGroup Λ] [AddCommGroup Λ']

/-- The kernel of the algebraic character restriction `characterRes φ`. -/
def characterResKer (φ : Λ' →+ Λ) : Subgroup (CharacterGroup Λ) := (characterRes φ).ker

theorem characterResKer_def (φ : Λ' →+ Λ) : characterResKer φ = (characterRes φ).ker := rfl

@[simp, grind =]
theorem mem_characterResKer_iff (φ : Λ' →+ Λ) (χ : CharacterGroup Λ) :
    χ ∈ characterResKer φ ↔ ∀ x : Λ', χ (Multiplicative.ofAdd (φ x)) = 1 := by
  simp only [characterResKer_def, MonoidHom.mem_ker, DFunLike.ext_iff, characterRes_apply,
    MonoidHom.one_apply]
  exact ⟨fun h x ↦ h (Multiplicative.ofAdd x), fun h x ↦ h x.toAdd⟩

/-- The kernel of the unitary character restriction `unitaryCharacterRes φ`. -/
def unitaryCharacterResKer (φ : Λ' →+ Λ) : Subgroup (UnitaryCharacterGroup Λ) :=
  (unitaryCharacterRes φ).ker

theorem unitaryCharacterResKer_def (φ : Λ' →+ Λ) :
    unitaryCharacterResKer φ = (unitaryCharacterRes φ).ker := rfl

@[simp, grind =]
theorem mem_unitaryCharacterResKer_iff (φ : Λ' →+ Λ) (χ : UnitaryCharacterGroup Λ) :
    χ ∈ unitaryCharacterResKer φ ↔ ∀ x : Λ', χ (Multiplicative.ofAdd (φ x)) = 1 := by
  simp only [unitaryCharacterResKer_def, MonoidHom.mem_ker, DFunLike.ext_iff,
    unitaryCharacterRes_apply, MonoidHom.one_apply]
  exact ⟨fun h x ↦ h (Multiplicative.ofAdd x), fun h x ↦ h x.toAdd⟩

/-- The preimage of `characterResKer φ` under `toCharacterGroup` is `unitaryCharacterResKer φ`. -/
@[simp, grind =]
theorem comap_toCharacterGroup_characterResKer (φ : Λ' →+ Λ) :
    (characterResKer φ).comap toCharacterGroup = unitaryCharacterResKer φ := by
  ext χ
  simp only [Subgroup.mem_comap, characterResKer_def, unitaryCharacterResKer_def, MonoidHom.mem_ker,
    characterRes_toCharacterGroup]
  exact ⟨fun h ↦ toCharacterGroup_injective (h.trans (map_one toCharacterGroup).symm),
    fun h ↦ by rw [h, map_one]⟩

private def unitAddCircleMulEquivCircle : Multiplicative UnitAddCircle ≃* Circle where
  toFun x := AddCircle.toCircle x.toAdd
  invFun z := Multiplicative.ofAdd ((AddCircle.homeomorphCircle one_ne_zero).symm z)
  left_inv x := by
    dsimp only
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero, Homeomorph.symm_apply_apply, ofAdd_toAdd]
  right_inv z := by
    dsimp only
    rw [toAdd_ofAdd, ← AddCircle.homeomorphCircle_apply one_ne_zero, Homeomorph.apply_symm_apply]
  map_mul' x y := AddCircle.toCircle_add x.toAdd y.toAdd

/-- **Surjectivity of unitary character restriction**: for every injective additive homomorphism
`φ : Λ' →+ Λ`, every unitary character of `Λ'` extends to a unitary character of `Λ`. -/
theorem unitaryCharacterRes_surjective {φ : Λ' →+ Λ} (hφ : Function.Injective φ) :
    Function.Surjective (unitaryCharacterRes φ) := by
  intro χ
  let g : Λ' →+ UnitAddCircle :=
    { toFun := fun x ↦ (unitAddCircleMulEquivCircle.symm (χ (Multiplicative.ofAdd x))).toAdd
      map_zero' := by simp
      map_add' := fun x y ↦ by
        change (unitAddCircleMulEquivCircle.symm (χ (Multiplicative.ofAdd (x + y)))).toAdd = _
        rw [ofAdd_add, map_mul, map_mul, toAdd_mul] }
  obtain ⟨ψ, hψ⟩ := (Module.Baer.of_divisible UnitAddCircle).extension_property_addMonoidHom φ hφ g
  refine ⟨{
    toFun := fun x ↦ unitAddCircleMulEquivCircle (Multiplicative.ofAdd (ψ x.toAdd))
    map_one' := by simp
    map_mul' := fun x y ↦ by
      change unitAddCircleMulEquivCircle (Multiplicative.ofAdd (ψ (x * y).toAdd)) = _
      rw [toAdd_mul, map_add, ofAdd_add, map_mul] }, MonoidHom.ext fun x ↦ ?_⟩
  have hx : ψ (φ x.toAdd) = g x.toAdd := DFunLike.congr_fun hψ x.toAdd
  change unitAddCircleMulEquivCircle (Multiplicative.ofAdd (ψ (φ x.toAdd))) = χ x
  rw [hx]; simp [g]

/-- Canonical isomorphism identifying `characterResKer φ` with `CharacterGroup (Λ ⧸ φ.range)`. -/
def characterResKerEquivQuotient (φ : Λ' →+ Λ) :
    characterResKer φ ≃* CharacterGroup (Λ ⧸ φ.range) where
  toFun χ :=
    let L : Λ ⧸ φ.range →+ Additive ℂˣ := QuotientAddGroup.lift φ.range
      { toFun := fun x ↦ Additive.ofMul (χ.1 (Multiplicative.ofAdd x))
        map_zero' := by simp
        map_add' := fun x y ↦ by
          change Additive.ofMul (χ.1 (Multiplicative.ofAdd (x + y))) = _
          rw [ofAdd_add, map_mul, ofMul_mul] }
      (by rintro _ ⟨x', rfl⟩; change Additive.ofMul (χ.1 (Multiplicative.ofAdd (φ x'))) = 0
          rw [(mem_characterResKer_iff φ χ.1).mp χ.2 x', ofMul_one])
    { toFun := fun q ↦ Additive.toMul (L q.toAdd), map_one' := by simp
      map_mul' := fun q₁ q₂ ↦ by
        change Additive.toMul (L (q₁ * q₂).toAdd) = _; rw [toAdd_mul, map_add, toMul_add] }
  invFun ψ :=
    ⟨characterRes (QuotientAddGroup.mk' φ.range) ψ, (mem_characterResKer_iff φ _).mpr fun x' ↦ by
      have h0 : (QuotientAddGroup.mk (φ x') : Λ ⧸ φ.range) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr ⟨x', rfl⟩
      change ψ (Multiplicative.ofAdd (QuotientAddGroup.mk (φ x'))) = 1
      rw [h0, ofAdd_zero, map_one]⟩
  left_inv _ := Subtype.ext (MonoidHom.ext fun _ ↦ rfl)
  right_inv _ := MonoidHom.ext fun q ↦ by
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective q.toAdd; rw [← ofAdd_toAdd q, ← hx]; rfl
  map_mul' _ _ := MonoidHom.ext fun q ↦ by
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective q.toAdd; rw [← ofAdd_toAdd q, ← hx]; rfl

@[simp, grind =]
theorem characterResKerEquivQuotient_apply_mk (φ : Λ' →+ Λ) (χ : characterResKer φ) (x : Λ) :
    characterResKerEquivQuotient φ χ (Multiplicative.ofAdd (QuotientAddGroup.mk x)) =
      χ.1 (Multiplicative.ofAdd x) := rfl

@[simp, grind =]
theorem characterResKerEquivQuotient_symm_apply (φ : Λ' →+ Λ)
    (ψ : CharacterGroup (Λ ⧸ φ.range)) (x : Λ) :
    ((characterResKerEquivQuotient φ).symm ψ : CharacterGroup Λ) (Multiplicative.ofAdd x) =
      ψ (Multiplicative.ofAdd (QuotientAddGroup.mk x)) := rfl

/-- Canonical isomorphism identifying `unitaryCharacterResKer φ` with
`UnitaryCharacterGroup (Λ ⧸ φ.range)`. -/
def unitaryCharacterResKerEquivQuotient (φ : Λ' →+ Λ) :
    unitaryCharacterResKer φ ≃* UnitaryCharacterGroup (Λ ⧸ φ.range) where
  toFun χ :=
    let L : Λ ⧸ φ.range →+ Additive Circle := QuotientAddGroup.lift φ.range
      { toFun := fun x ↦ Additive.ofMul (χ.1 (Multiplicative.ofAdd x))
        map_zero' := by simp
        map_add' := fun x y ↦ by
          change Additive.ofMul (χ.1 (Multiplicative.ofAdd (x + y))) = _
          rw [ofAdd_add, map_mul, ofMul_mul] }
      (by rintro _ ⟨x', rfl⟩; change Additive.ofMul (χ.1 (Multiplicative.ofAdd (φ x'))) = 0
          rw [(mem_unitaryCharacterResKer_iff φ χ.1).mp χ.2 x', ofMul_one])
    { toFun := fun q ↦ Additive.toMul (L q.toAdd), map_one' := by simp
      map_mul' := fun q₁ q₂ ↦ by
        change Additive.toMul (L (q₁ * q₂).toAdd) = _; rw [toAdd_mul, map_add, toMul_add] }
  invFun ψ :=
    ⟨unitaryCharacterRes (QuotientAddGroup.mk' φ.range) ψ,
      (mem_unitaryCharacterResKer_iff φ _).mpr fun x' ↦ by
        have h0 : (QuotientAddGroup.mk (φ x') : Λ ⧸ φ.range) = 0 :=
          (QuotientAddGroup.eq_zero_iff _).mpr ⟨x', rfl⟩
        change ψ (Multiplicative.ofAdd (QuotientAddGroup.mk (φ x'))) = 1
        rw [h0, ofAdd_zero, map_one]⟩
  left_inv _ := Subtype.ext (MonoidHom.ext fun _ ↦ rfl)
  right_inv _ := MonoidHom.ext fun q ↦ by
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective q.toAdd; rw [← ofAdd_toAdd q, ← hx]; rfl
  map_mul' _ _ := MonoidHom.ext fun q ↦ by
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective q.toAdd; rw [← ofAdd_toAdd q, ← hx]; rfl

@[simp, grind =]
theorem unitaryCharacterResKerEquivQuotient_apply_mk (φ : Λ' →+ Λ)
    (χ : unitaryCharacterResKer φ) (x : Λ) :
    unitaryCharacterResKerEquivQuotient φ χ (Multiplicative.ofAdd (QuotientAddGroup.mk x)) =
      χ.1 (Multiplicative.ofAdd x) := rfl

@[simp, grind =]
theorem unitaryCharacterResKerEquivQuotient_symm_apply (φ : Λ' →+ Λ)
    (ψ : UnitaryCharacterGroup (Λ ⧸ φ.range)) (x : Λ) :
    ((unitaryCharacterResKerEquivQuotient φ).symm ψ : UnitaryCharacterGroup Λ)
      (Multiplicative.ofAdd x) = ψ (Multiplicative.ofAdd (QuotientAddGroup.mk x)) := rfl

end RestrictionKernels

/-! ### Finite-Rank Free Lattices and Torus Identification -/

section FiniteRankFree

private lemma moduleIsTorsionFree_int_of_isAddTorsionFree (M : Type*) [AddCommGroup M]
    [IsAddTorsionFree M] : Module.IsTorsionFree ℤ M := by
  have _ : HasUniqueDiv M :=
    { nsmul_right_injective := fun {n} hn x y h ↦
        eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all x y) h }
  infer_instance

/-- Every torsion-free quotient `Λ ⧸ B` of a finitely generated `ℤ`-module `Λ` is free over `ℤ`. -/
theorem moduleFree_quotient_of_isAddTorsionFree {Λ : Type*} [AddCommGroup Λ] [Module.Finite ℤ Λ]
    (B : AddSubgroup Λ) [IsAddTorsionFree (Λ ⧸ B)] : Module.Free ℤ (Λ ⧸ B) := by
  have _ : Module.Finite ℤ (Λ ⧸ B) :=
    Module.Finite.of_surjective (QuotientAddGroup.mk' B).toIntLinearMap
      QuotientAddGroup.mk_surjective
  have _ : Module.IsTorsionFree ℤ (Λ ⧸ B) := moduleIsTorsionFree_int_of_isAddTorsionFree (Λ ⧸ B)
  exact Module.free_of_finite_type_torsion_free'

/-- Rank-nullity identity for an injective `φ : Λ' →+ Λ` into a finitely generated `ℤ`-module `Λ`:
`finrank ℤ (Λ ⧸ φ.range) + finrank ℤ Λ' = finrank ℤ Λ`. -/
theorem finrank_quotient_range_add_finrank {Λ Λ' : Type*} [AddCommGroup Λ] [AddCommGroup Λ']
    [Module.Finite ℤ Λ] (φ : Λ' →+ Λ) (hφ : Function.Injective φ) :
    Module.finrank ℤ (Λ ⧸ φ.range) + Module.finrank ℤ Λ' = Module.finrank ℤ Λ := by
  have hsub := Submodule.finrank_quotient_add_finrank φ.range.toIntSubmodule
  have hrange : Module.finrank ℤ φ.range.toIntSubmodule = Module.finrank ℤ Λ' :=
    (LinearEquiv.ofInjective φ.toIntLinearMap hφ).symm.finrank_eq
  let e : (Λ ⧸ φ.range) ≃ₗ[ℤ] (Λ ⧸ φ.range.toIntSubmodule) :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, ← hrange]; exact hsub

/-- Subtraction form of the quotient rank formula for an injective `φ : Λ' →+ Λ` into a finitely
generated `ℤ`-module `Λ`. -/
theorem finrank_quotient_range {Λ Λ' : Type*} [AddCommGroup Λ] [AddCommGroup Λ']
    [Module.Finite ℤ Λ] (φ : Λ' →+ Λ) (hφ : Function.Injective φ) :
    Module.finrank ℤ (Λ ⧸ φ.range) = Module.finrank ℤ Λ - Module.finrank ℤ Λ' :=
  Nat.eq_sub_of_add_eq (finrank_quotient_range_add_finrank φ hφ)

/-- A `ℤ`-basis `b : Module.Basis (Fin N) ℤ M` induces `UnitaryCharacterGroup M ≃* TorusChar N`. -/
def unitaryCharacterGroupEquivTorusCharOfBasis {M : Type*} [AddCommGroup M]
    {N : ℕ} (b : Module.Basis (Fin N) ℤ M) : UnitaryCharacterGroup M ≃* TorusChar N :=
  (unitaryCharacterGroupCongr b.equivFun.symm.toAddEquiv).trans (unitaryCharacterGroupFinEquiv N)

theorem unitaryCharacterGroupEquivTorusCharOfBasis_def {M : Type*} [AddCommGroup M]
    {N : ℕ} (b : Module.Basis (Fin N) ℤ M) :
    unitaryCharacterGroupEquivTorusCharOfBasis b =
      (unitaryCharacterGroupCongr b.equivFun.symm.toAddEquiv).trans
        (unitaryCharacterGroupFinEquiv N) := rfl

@[simp, grind =]
theorem unitaryCharacterGroupEquivTorusCharOfBasis_apply {M : Type*} [AddCommGroup M]
    {N : ℕ} (b : Module.Basis (Fin N) ℤ M) (χ : UnitaryCharacterGroup M) (i : Fin N) :
    unitaryCharacterGroupEquivTorusCharOfBasis b χ i = χ (Multiplicative.ofAdd (b i)) := by
  change χ (Multiplicative.ofAdd (b.equivFun.symm (Pi.single i 1))) = _
  congr 2; exact b.equivFun.symm_apply_eq.mpr (funext fun j ↦ by simp [Pi.single_apply, eq_comm])

@[simp, grind =]
theorem unitaryCharacterGroupEquivTorusCharOfBasis_symm_apply {M : Type*} [AddCommGroup M]
    {N : ℕ} (b : Module.Basis (Fin N) ℤ M) (τ : TorusChar N) (x : Multiplicative M) :
    (unitaryCharacterGroupEquivTorusCharOfBasis b).symm τ x = τ.eval (b.equivFun x.toAdd) := rfl

/-- For an injective `φ : Λ' →+ Λ` into a finitely generated `ℤ`-module `Λ` with torsion-free
quotient `Λ ⧸ φ.range`, `unitaryCharacterResKer φ` is isomorphic to
`TorusChar (Module.finrank ℤ Λ - Module.finrank ℤ Λ')`. -/
def unitaryCharacterResKerEquivTorusChar {Λ Λ' : Type*} [AddCommGroup Λ] [AddCommGroup Λ']
    [Module.Finite ℤ Λ] (φ : Λ' →+ Λ) (hφ : Function.Injective φ)
    [IsAddTorsionFree (Λ ⧸ φ.range)] :
    unitaryCharacterResKer φ ≃* TorusChar (Module.finrank ℤ Λ - Module.finrank ℤ Λ') :=
  let _ : Module.Free ℤ (Λ ⧸ φ.range) := moduleFree_quotient_of_isAddTorsionFree φ.range
  let _ : Module.Finite ℤ (Λ ⧸ φ.range) :=
    Module.Finite.of_surjective (QuotientAddGroup.mk' φ.range).toIntLinearMap
      QuotientAddGroup.mk_surjective
  (unitaryCharacterResKerEquivQuotient φ).trans
    (unitaryCharacterGroupEquivTorusCharOfBasis
      (Module.finBasisOfFinrankEq ℤ (Λ ⧸ φ.range) (finrank_quotient_range φ hφ)))

end FiniteRankFree

/-! ### Subtorus Lattices and Thin Character Subsets -/

section ThinSubsets

/-- A subgroup $B \le \Lambda$ is a **subtorus lattice** if $B \ne 0$ and $\Lambda / B$ is
torsion-free. -/
def IsSubtorusLattice (Λ : Type*) [AddCommGroup Λ] (B : AddSubgroup Λ) : Prop :=
  B ≠ ⊥ ∧ IsAddTorsionFree (Λ ⧸ B)

theorem isSubtorusLattice_def (Λ : Type*) [AddCommGroup Λ] (B : AddSubgroup Λ) :
    IsSubtorusLattice Λ B = (B ≠ ⊥ ∧ IsAddTorsionFree (Λ ⧸ B)) := rfl

@[simp, grind =]
theorem isSubtorusLattice_iff (Λ : Type*) [AddCommGroup Λ] (B : AddSubgroup Λ) :
    IsSubtorusLattice Λ B ↔ B ≠ ⊥ ∧ IsAddTorsionFree (Λ ⧸ B) := Iff.rfl

/-- Every subtorus lattice contains a nonzero element. -/
theorem IsSubtorusLattice.exists_ne_zero {Λ : Type*} [AddCommGroup Λ] {B : AddSubgroup Λ}
    (hB : IsSubtorusLattice Λ B) : ∃ b : Λ, b ∈ B ∧ b ≠ 0 := by
  by_contra h; push Not at h; exact hB.1 (eq_bot_iff.mpr fun x hx ↦ h x hx)

/-- The trivial subgroup `⊥` is never a subtorus lattice. -/
theorem not_isSubtorusLattice_bot (Λ : Type*) [AddCommGroup Λ] : ¬ IsSubtorusLattice Λ ⊥ :=
  fun h ↦ h.1 rfl

/-- On a nontrivial abelian group `Λ`, `⊤` is a subtorus lattice. -/
theorem isSubtorusLattice_top (Λ : Type*) [AddCommGroup Λ] [Nontrivial Λ] :
    IsSubtorusLattice Λ ⊤ := by
  refine ⟨top_ne_bot, ⟨fun {n} _ a b _ _ ↦ ?_⟩⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective b
  exact QuotientAddGroup.eq.mpr trivial

/-- A subset $S \subseteq \mathrm{Hom}(\Lambda, \mathbb{C}^\times)$ is **thin** if it is a finite
union of cosets $\chi_i \cdot K(B_i)$ of restriction kernels of subtorus lattices $B_i \le \Lambda$.
-/
def IsThinCharacterSet (Λ : Type*) [AddCommGroup Λ] (S : Set (CharacterGroup Λ)) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (χ : ι → CharacterGroup Λ) (B : ι → AddSubgroup Λ),
    (∀ i, IsSubtorusLattice Λ (B i)) ∧
    S = ⋃ i, (fun k ↦ χ i * k) '' (characterResKer (B i).subtype : Set (CharacterGroup Λ))

theorem isThinCharacterSet_def (Λ : Type*) [AddCommGroup Λ] (S : Set (CharacterGroup Λ)) :
    IsThinCharacterSet Λ S =
      (∃ (ι : Type) (_ : Finite ι) (χ : ι → CharacterGroup Λ) (B : ι → AddSubgroup Λ),
        (∀ i, IsSubtorusLattice Λ (B i)) ∧ S = ⋃ i, (fun k ↦ χ i * k) ''
          (characterResKer (B i).subtype : Set (CharacterGroup Λ))) := rfl

@[simp, grind =]
theorem isThinCharacterSet_iff (Λ : Type*) [AddCommGroup Λ] (S : Set (CharacterGroup Λ)) :
    IsThinCharacterSet Λ S ↔
      ∃ (ι : Type) (_ : Finite ι) (χ : ι → CharacterGroup Λ) (B : ι → AddSubgroup Λ),
        (∀ i, IsSubtorusLattice Λ (B i)) ∧ S = ⋃ i, (fun k ↦ χ i * k) ''
          (characterResKer (B i).subtype : Set (CharacterGroup Λ)) := Iff.rfl

/-- A subset $S \subseteq \mathrm{Hom}(\Lambda, \mathbb{C}^\times)$ is **arithmetic thin** if it is
a finite union of torsion translates $\chi_i \cdot K(B_i)$ of restriction kernels of subtorus
lattices $B_i \le \Lambda$. -/
def IsArithmeticThinCharacterSet (Λ : Type*) [AddCommGroup Λ]
    (S : Set (CharacterGroup Λ)) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (χ : ι → CharacterGroup Λ) (B : ι → AddSubgroup Λ),
    (∀ i, IsOfFinOrder (χ i)) ∧ (∀ i, IsSubtorusLattice Λ (B i)) ∧
    S = ⋃ i, (fun k ↦ χ i * k) '' (characterResKer (B i).subtype : Set (CharacterGroup Λ))

theorem isArithmeticThinCharacterSet_def (Λ : Type*) [AddCommGroup Λ]
    (S : Set (CharacterGroup Λ)) :
    IsArithmeticThinCharacterSet Λ S =
      (∃ (ι : Type) (_ : Finite ι) (χ : ι → CharacterGroup Λ) (B : ι → AddSubgroup Λ),
        (∀ i, IsOfFinOrder (χ i)) ∧ (∀ i, IsSubtorusLattice Λ (B i)) ∧
        S = ⋃ i, (fun k ↦ χ i * k) ''
          (characterResKer (B i).subtype : Set (CharacterGroup Λ))) := rfl

@[simp, grind =]
theorem isArithmeticThinCharacterSet_iff (Λ : Type*) [AddCommGroup Λ]
    (S : Set (CharacterGroup Λ)) :
    IsArithmeticThinCharacterSet Λ S ↔
      ∃ (ι : Type) (_ : Finite ι) (χ : ι → CharacterGroup Λ) (B : ι → AddSubgroup Λ),
        (∀ i, IsOfFinOrder (χ i)) ∧ (∀ i, IsSubtorusLattice Λ (B i)) ∧
        S = ⋃ i, (fun k ↦ χ i * k) ''
          (characterResKer (B i).subtype : Set (CharacterGroup Λ)) := Iff.rfl

variable {Λ : Type*} [AddCommGroup Λ]

/-- Every arithmetic thin character subset is thin. -/
theorem IsArithmeticThinCharacterSet.isThinCharacterSet {S : Set (CharacterGroup Λ)}
    (hS : IsArithmeticThinCharacterSet Λ S) : IsThinCharacterSet Λ S := by
  rcases hS with ⟨ι, hfin, χ, B, _, hB, hEq⟩; exact ⟨ι, hfin, χ, B, hB, hEq⟩

/-- The empty subset of `CharacterGroup Λ` is arithmetic thin. -/
theorem isArithmeticThinCharacterSet_empty :
    IsArithmeticThinCharacterSet Λ (∅ : Set (CharacterGroup Λ)) :=
  ⟨PEmpty, inferInstance, PEmpty.elim, PEmpty.elim, fun i ↦ i.elim, fun i ↦ i.elim, by simp⟩

/-- The empty subset of `CharacterGroup Λ` is thin. -/
theorem isThinCharacterSet_empty : IsThinCharacterSet Λ (∅ : Set (CharacterGroup Λ)) :=
  isArithmeticThinCharacterSet_empty.isThinCharacterSet

/-- The union of two thin character subsets is thin. -/
theorem IsThinCharacterSet.union {S₁ S₂ : Set (CharacterGroup Λ)}
    (h₁ : IsThinCharacterSet Λ S₁) (h₂ : IsThinCharacterSet Λ S₂) :
    IsThinCharacterSet Λ (S₁ ∪ S₂) := by
  rcases h₁ with ⟨ι₁, _, χ₁, B₁, hB₁, rfl⟩; rcases h₂ with ⟨ι₂, _, χ₂, B₂, hB₂, rfl⟩
  refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim χ₁ χ₂, Sum.elim B₁ B₂,
    fun i ↦ match i with | Sum.inl j => hB₁ j | Sum.inr j => hB₂ j, ?_⟩
  ext ψ; simp only [Set.mem_union, Set.mem_iUnion, Sum.exists, Sum.elim_inl, Sum.elim_inr]
  exact Iff.rfl

/-- The union of two arithmetic thin character subsets is arithmetic thin. -/
theorem IsArithmeticThinCharacterSet.union {S₁ S₂ : Set (CharacterGroup Λ)}
    (h₁ : IsArithmeticThinCharacterSet Λ S₁) (h₂ : IsArithmeticThinCharacterSet Λ S₂) :
    IsArithmeticThinCharacterSet Λ (S₁ ∪ S₂) := by
  rcases h₁ with ⟨ι₁, _, χ₁, B₁, hχ₁, hB₁, rfl⟩; rcases h₂ with ⟨ι₂, _, χ₂, B₂, hχ₂, hB₂, rfl⟩
  refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim χ₁ χ₂, Sum.elim B₁ B₂,
    fun i ↦ match i with | Sum.inl j => hχ₁ j | Sum.inr j => hχ₂ j,
    fun i ↦ match i with | Sum.inl j => hB₁ j | Sum.inr j => hB₂ j, ?_⟩
  ext ψ; simp only [Set.mem_union, Set.mem_iUnion, Sum.exists, Sum.elim_inl, Sum.elim_inr]
  exact Iff.rfl

private lemma image_mul_iUnion_cosets {ι : Type} (χ₀ : CharacterGroup Λ)
    (χ : ι → CharacterGroup Λ) (B : ι → AddSubgroup Λ) :
    (fun y ↦ χ₀ * y) '' (⋃ i, (fun k ↦ χ i * k) ''
        (characterResKer (B i).subtype : Set (CharacterGroup Λ))) =
      ⋃ i, (fun k ↦ (χ₀ * χ i) * k) ''
        (characterResKer (B i).subtype : Set (CharacterGroup Λ)) := by
  ext ψ; simp only [Set.mem_image, Set.mem_iUnion]
  constructor
  · rintro ⟨_, ⟨i, k, hk, rfl⟩, rfl⟩; exact ⟨i, k, hk, mul_assoc _ _ _⟩
  · rintro ⟨i, k, hk, rfl⟩; exact ⟨χ i * k, ⟨i, k, hk, rfl⟩, (mul_assoc _ _ _).symm⟩

/-- Translating a thin character subset by any character `χ₀` yields a thin subset. -/
theorem IsThinCharacterSet.translate {S : Set (CharacterGroup Λ)}
    (hS : IsThinCharacterSet Λ S) (χ₀ : CharacterGroup Λ) :
    IsThinCharacterSet Λ ((fun y ↦ χ₀ * y) '' S) := by
  rcases hS with ⟨ι, hfin, χ, B, hB, rfl⟩
  exact ⟨ι, hfin, fun i ↦ χ₀ * χ i, B, hB, image_mul_iUnion_cosets χ₀ χ B⟩

/-- Translating an arithmetic thin character subset by a torsion character yields an arithmetic
thin subset. -/
theorem IsArithmeticThinCharacterSet.translate {S : Set (CharacterGroup Λ)}
    (hS : IsArithmeticThinCharacterSet Λ S) {χ₀ : CharacterGroup Λ} (hχ₀ : IsOfFinOrder χ₀) :
    IsArithmeticThinCharacterSet Λ ((fun y ↦ χ₀ * y) '' S) := by
  rcases hS with ⟨ι, hfin, χ, B, hχ, hB, rfl⟩
  exact ⟨ι, hfin, fun i ↦ χ₀ * χ i, B, fun i ↦ hχ₀.mul (hχ i), hB, image_mul_iUnion_cosets χ₀ χ B⟩

private lemma image_inv_iUnion_cosets {ι : Type}
    (χ : ι → CharacterGroup Λ) (B : ι → AddSubgroup Λ) :
    Inv.inv '' (⋃ i, (fun k ↦ χ i * k) ''
        (characterResKer (B i).subtype : Set (CharacterGroup Λ))) =
      ⋃ i, (fun k ↦ (χ i)⁻¹ * k) ''
        (characterResKer (B i).subtype : Set (CharacterGroup Λ)) := by
  ext ψ; simp only [Set.mem_image, Set.mem_iUnion]
  constructor
  · rintro ⟨_, ⟨i, k, hk, rfl⟩, rfl⟩
    exact ⟨i, k⁻¹, (characterResKer (B i).subtype).inv_mem hk, by rw [mul_inv_rev, mul_comm]⟩
  · rintro ⟨i, k, hk, rfl⟩
    exact ⟨χ i * k⁻¹, ⟨i, k⁻¹, (characterResKer (B i).subtype).inv_mem hk, rfl⟩,
      by rw [mul_inv_rev, inv_inv, mul_comm]⟩

/-- Inversion preserves thin character subsets. -/
theorem IsThinCharacterSet.inv {S : Set (CharacterGroup Λ)} (hS : IsThinCharacterSet Λ S) :
    IsThinCharacterSet Λ (Inv.inv '' S) := by
  rcases hS with ⟨ι, hfin, χ, B, hB, rfl⟩
  exact ⟨ι, hfin, fun i ↦ (χ i)⁻¹, B, hB, image_inv_iUnion_cosets χ B⟩

/-- Inversion preserves arithmetic thin character subsets. -/
theorem IsArithmeticThinCharacterSet.inv {S : Set (CharacterGroup Λ)}
    (hS : IsArithmeticThinCharacterSet Λ S) :
    IsArithmeticThinCharacterSet Λ (Inv.inv '' S) := by
  rcases hS with ⟨ι, hfin, χ, B, hχ, hB, rfl⟩
  exact ⟨ι, hfin, fun i ↦ (χ i)⁻¹, B, fun i ↦ (hχ i).inv, hB, image_inv_iUnion_cosets χ B⟩

/-- Every finite-order algebraic character is unitary of finite order. -/
theorem exists_unitary_of_isOfFinOrder {χ : CharacterGroup Λ} (hχ : IsOfFinOrder χ) :
    ∃ ψ : UnitaryCharacterGroup Λ, toCharacterGroup ψ = χ ∧ IsOfFinOrder ψ := by
  obtain ⟨n, hn_pos, hn⟩ := isOfFinOrder_iff_pow_eq_one.mp hχ
  have hnorm : ∀ x : Multiplicative Λ, ‖((χ x : ℂˣ) : ℂ)‖ = 1 := fun x ↦ by
    have hpow : (((χ x : ℂˣ) : ℂ) ^ n) = 1 := by
      have hx := DFunLike.congr_fun hn x
      rw [MonoidHom.pow_apply, MonoidHom.one_apply] at hx
      simpa using congrArg (fun u : ℂˣ ↦ (u : ℂ)) hx
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hn_pos.ne').mp
      (by rw [← norm_pow, hpow, norm_one, one_pow])
  let ψ : UnitaryCharacterGroup Λ :=
    { toFun := fun x ↦ ⟨((χ x : ℂˣ) : ℂ), by simpa [Submonoid.unitSphere] using hnorm x⟩
      map_one' := Circle.ext (by simp)
      map_mul' := fun x y ↦ Circle.ext (by
        change ((χ (x * y) : ℂˣ) : ℂ) = ((χ x : ℂˣ) : ℂ) * ((χ y : ℂˣ) : ℂ)
        rw [map_mul, Units.val_mul]) }
  have hto : toCharacterGroup ψ = χ := MonoidHom.ext fun _ ↦ Units.ext rfl
  refine ⟨ψ, hto, isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn_pos, ?_⟩⟩
  exact toCharacterGroup_injective (by rw [map_pow, hto, hn, map_one])

private lemma preimage_coset_eq_of_mem {χ : CharacterGroup Λ} {B : AddSubgroup Λ}
    {ψ₀ : UnitaryCharacterGroup Λ}
    (hψ₀ : toCharacterGroup ψ₀ ∈
      (fun k ↦ χ * k) '' (characterResKer B.subtype : Set (CharacterGroup Λ))) :
    toCharacterGroup ⁻¹'
        ((fun k ↦ χ * k) '' (characterResKer B.subtype : Set (CharacterGroup Λ))) =
      (fun k ↦ ψ₀ * k) ''
        (unitaryCharacterResKer B.subtype : Set (UnitaryCharacterGroup Λ)) := by
  rcases hψ₀ with ⟨k₀, hk₀, hEq₀⟩
  ext ψ; simp only [Set.mem_preimage, Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨k, hk, hEq⟩
    refine ⟨ψ₀⁻¹ * ψ, ?_, mul_inv_cancel_left ψ₀ ψ⟩
    rw [← comap_toCharacterGroup_characterResKer B.subtype, Subgroup.mem_comap, map_mul, map_inv,
      ← hEq₀, ← hEq, mul_inv_rev, mul_assoc, ← mul_assoc χ⁻¹ χ, inv_mul_cancel, one_mul]
    exact (characterResKer B.subtype).mul_mem ((characterResKer B.subtype).inv_mem hk₀) hk
  · rintro ⟨k, hk, rfl⟩
    rw [← comap_toCharacterGroup_characterResKer B.subtype] at hk
    exact ⟨k₀ * toCharacterGroup k, (characterResKer B.subtype).mul_mem hk₀ hk,
      by rw [map_mul, ← hEq₀, mul_assoc]⟩

/-- **Unitary slice of a thin subset**: `toCharacterGroup ⁻¹' S` is a finite union of translates
of unitary restriction kernels `unitaryCharacterResKer (B i).subtype` for subtorus lattices
`B i`. -/
theorem IsThinCharacterSet.preimage_toCharacterGroup {S : Set (CharacterGroup Λ)}
    (hS : IsThinCharacterSet Λ S) :
    ∃ (ι : Type) (_ : Finite ι) (ψ : ι → UnitaryCharacterGroup Λ) (B : ι → AddSubgroup Λ),
      (∀ i, IsSubtorusLattice Λ (B i)) ∧
      toCharacterGroup ⁻¹' S =
        ⋃ i, (fun k ↦ ψ i * k) ''
          (unitaryCharacterResKer (B i).subtype : Set (UnitaryCharacterGroup Λ)) := by
  rcases hS with ⟨ι, _, χ, B, hB, rfl⟩
  let P : ι → Prop := fun i ↦
    (toCharacterGroup ⁻¹'
      ((fun k ↦ χ i * k) '' (characterResKer (B i).subtype : Set (CharacterGroup Λ)))).Nonempty
  refine ⟨{i : ι // P i}, Subtype.finite, fun i ↦ i.2.some, fun i ↦ B i.1, fun i ↦ hB i.1, ?_⟩
  ext u; simp only [Set.mem_preimage, Set.mem_iUnion]
  constructor
  · rintro ⟨i, hu⟩
    have hi : P i := ⟨u, hu⟩
    exact ⟨⟨i, hi⟩, by rwa [← preimage_coset_eq_of_mem hi.some_mem]⟩
  · rintro ⟨⟨i, hi⟩, hu⟩
    exact ⟨i, by rwa [← preimage_coset_eq_of_mem hi.some_mem] at hu⟩

/-- **Unitary slice of an arithmetic thin subset**: `toCharacterGroup ⁻¹' S` is a finite union of
torsion translates of unitary restriction kernels `unitaryCharacterResKer (B i).subtype`. -/
theorem IsArithmeticThinCharacterSet.preimage_toCharacterGroup {S : Set (CharacterGroup Λ)}
    (hS : IsArithmeticThinCharacterSet Λ S) :
    ∃ (ι : Type) (_ : Finite ι) (ψ : ι → UnitaryCharacterGroup Λ) (B : ι → AddSubgroup Λ),
      (∀ i, IsOfFinOrder (ψ i)) ∧ (∀ i, IsSubtorusLattice Λ (B i)) ∧
      toCharacterGroup ⁻¹' S =
        ⋃ i, (fun k ↦ ψ i * k) ''
          (unitaryCharacterResKer (B i).subtype : Set (UnitaryCharacterGroup Λ)) := by
  rcases hS with ⟨ι, hfin, χ, B, hχ, hB, rfl⟩
  choose ψ hψ_eq hψ_ord using fun i ↦ exists_unitary_of_isOfFinOrder (hχ i)
  refine ⟨ι, hfin, ψ, B, hψ_ord, hB, ?_⟩
  ext u; simp only [Set.mem_preimage, Set.mem_iUnion]
  refine exists_congr fun i ↦ Set.ext_iff.mp (preimage_coset_eq_of_mem
    ⟨1, (characterResKer (B i).subtype).one_mem, by dsimp only; rw [mul_one, hψ_eq i]⟩) u

/-! ### Strictness of Thin Character Subsets -/

private lemma exists_addMonoidHom_real_ne_zero [IsAddTorsionFree Λ] {b : Λ} (hb : b ≠ 0) :
    ∃ ℓ : Λ →+ ℝ, ℓ b = 1 := by
  let φ : ℤ →+ Λ := zmultiplesHom Λ b
  have hφ_inj : Function.Injective φ := (injective_iff_map_eq_zero φ).mpr fun k hk ↦ by
    change k • b = 0 at hk
    have habs : k.natAbs • b = 0 := by
      rcases Int.natAbs_eq k with h | h
      · exact_mod_cast h ▸ hk
      · have hneg : (-k) • b = 0 := by rw [neg_zsmul, hk, neg_zero]
        exact_mod_cast (show (k.natAbs : ℤ) = -k by omega) ▸ hneg
    by_contra hk0
    exact hb (eq_of_nsmul_eq_nsmul_of_addCommute (Int.natAbs_ne_zero.mpr hk0)
      (AddCommute.all b 0) (by rwa [nsmul_zero]))
  obtain ⟨ℓ, hℓ⟩ :=
    (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom φ hφ_inj (Int.castAddHom ℝ)
  exact ⟨ℓ, by simpa [φ] using DFunLike.congr_fun hℓ 1⟩

private lemma exists_addMonoidHom_real_avoiding [IsAddTorsionFree Λ] {ι : Type*}
    (s : Finset ι) {b : ι → Λ} (hb : ∀ i ∈ s, b i ≠ 0) :
    ∃ ℓ : Λ →+ ℝ, ∀ i ∈ s, ℓ (b i) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
  | insert i₀ s hi₀ ih =>
    obtain ⟨ℓ, hℓ⟩ := ih fun i hi ↦ hb i (Finset.mem_insert_of_mem hi)
    obtain ⟨ℓ₀, hℓ₀⟩ := exists_addMonoidHom_real_ne_zero (hb i₀ (Finset.mem_insert_self i₀ s))
    let bad : Set ℝ := {-ℓ (b i₀)} ∪ ⋃ i ∈ s, {t : ℝ | ℓ (b i) + t * ℓ₀ (b i) = 0}
    have hbad_fin : bad.Finite := by
      refine (Set.finite_singleton _).union (s.finite_toSet.biUnion fun i hi ↦ ?_)
      by_cases h0 : ℓ₀ (b i) = 0
      · rw [show {t : ℝ | ℓ (b i) + t * ℓ₀ (b i) = 0} = ∅ by ext t; simp [h0, hℓ i hi]]
        exact Set.finite_empty
      · have hsing : {t : ℝ | ℓ (b i) + t * ℓ₀ (b i) = 0} = {-ℓ (b i) / ℓ₀ (b i)} := by
          ext t; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          exact ⟨fun ht ↦ (eq_div_iff h0).mpr (eq_neg_of_add_eq_zero_right ht),
            fun ht ↦ by rw [ht, div_mul_cancel₀ _ h0, add_neg_cancel]⟩
        rw [hsing]; exact Set.finite_singleton _
    obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
    refine ⟨{ toFun := fun x ↦ ℓ x + t * ℓ₀ x, map_zero' := by simp
              map_add' := fun x y ↦ by simp only [map_add, mul_add]; ring }, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · change ℓ (b i) + t * ℓ₀ (b i) ≠ 0; rw [hℓ₀, mul_one]
      exact fun hzero ↦ ht.2 (Or.inl (eq_neg_of_add_eq_zero_right hzero))
    · exact fun hzero ↦ ht.2 (Or.inr (Set.mem_biUnion his hzero))

private lemma countable_circle_exp_eq {r : ℝ} (hr : r ≠ 0) (z : ℂ) :
    {t : ℝ | Complex.exp (((t * r : ℝ) : ℂ) * Complex.I) = z}.Countable := by
  by_cases hne : {t : ℝ | Complex.exp (((t * r : ℝ) : ℂ) * Complex.I) = z}.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    refine (Set.countable_range (fun n : ℤ ↦ t₀ + (n : ℝ) * (2 * Real.pi / r))).mono fun t ht ↦ ?_
    have hdiv : Complex.exp ((((t - t₀) * r : ℝ) : ℂ) * Complex.I) = 1 := by
      have hdiff : (((t - t₀) * r : ℝ) : ℂ) * Complex.I =
          (((t * r : ℝ) : ℂ) * Complex.I) - (((t₀ * r : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [hdiff, Complex.exp_sub, ht, ht₀, div_self (ht₀ ▸ Complex.exp_ne_zero _)]
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hdiv
    have hreal : (t - t₀) * r = (n : ℝ) * (2 * Real.pi) :=
      Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero (by simpa [mul_assoc] using hn))
    have hsub : t - t₀ = (n : ℝ) * (2 * Real.pi / r) := by
      rw [← mul_div_assoc, eq_div_iff hr]; exact hreal
    exact ⟨n, by linarith⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.countable_empty

/-- **Strictness of thin subsets (unitary witness)**: on any torsion-free additive abelian group
`Λ`, every thin subset `S` of `CharacterGroup Λ` misses some unitary character `ψ`. -/
theorem IsThinCharacterSet.exists_unitary_not_mem [IsAddTorsionFree Λ]
    {S : Set (CharacterGroup Λ)} (hS : IsThinCharacterSet Λ S) :
    ∃ ψ : UnitaryCharacterGroup Λ, toCharacterGroup ψ ∉ S := by
  classical
  rcases hS with ⟨ι, _, χ, B, hB, rfl⟩
  have _ : Fintype ι := Fintype.ofFinite ι
  choose b hb_mem hb_ne using fun i ↦ (hB i).exists_ne_zero
  obtain ⟨ℓ, hℓ⟩ :=
    exists_addMonoidHom_real_avoiding (Finset.univ : Finset ι) (fun i _ ↦ hb_ne i)
  let ψ : ℝ → UnitaryCharacterGroup Λ := fun t ↦
    { toFun := fun x ↦ Circle.exp (t * ℓ x.toAdd), map_one' := by simp
      map_mul' := fun x y ↦ by
        change Circle.exp (t * ℓ (x * y).toAdd) = _
        rw [toAdd_mul, map_add, mul_add, Circle.exp_add] }
  let bad : Set ℝ := ⋃ i : ι, {t : ℝ | Complex.exp (((t * ℓ (b i) : ℝ) : ℂ) * Complex.I) =
      ((χ i (Multiplicative.ofAdd (b i)) : ℂˣ) : ℂ)}
  have hnot_univ : bad ≠ Set.univ := fun hEq ↦ Cardinal.not_countable_real <|
    hEq ▸ Set.countable_iUnion fun i ↦ countable_circle_exp_eq (hℓ i (Finset.mem_univ i)) _
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t ∉ bad := by
    by_contra hall; push Not at hall; exact hnot_univ (Set.eq_univ_of_forall hall)
  refine ⟨ψ t, ?_⟩
  simp only [Set.mem_iUnion, Set.mem_image, SetLike.mem_coe, not_exists, not_and]
  intro i k hk hEq
  have hk_bi : k (Multiplicative.ofAdd (b i)) = 1 :=
    (mem_characterResKer_iff (B i).subtype k).mp hk ⟨b i, hb_mem i⟩
  have hev : ((χ i (Multiplicative.ofAdd (b i)) : ℂˣ) : ℂ) =
      ((ψ t (Multiplicative.ofAdd (b i)) : Circle) : ℂ) := by
    have h1 := congrArg (fun u : ℂˣ ↦ (u : ℂ)) (DFunLike.congr_fun hEq (Multiplicative.ofAdd (b i)))
    rwa [MonoidHom.mul_apply, hk_bi, mul_one, coe_toCharacterGroup_apply] at h1
  exact ht (Set.mem_iUnion.mpr ⟨i, by simpa [ψ, Circle.coe_exp] using hev.symm⟩)

/-- **Strictness of thin subsets**: on any torsion-free additive abelian group `Λ`, no thin
subset of `CharacterGroup Λ` equals `Set.univ`. -/
theorem IsThinCharacterSet.ne_univ [IsAddTorsionFree Λ] {S : Set (CharacterGroup Λ)}
    (hS : IsThinCharacterSet Λ S) : S ≠ Set.univ := by
  obtain ⟨ψ, hψ⟩ := hS.exists_unitary_not_mem; exact fun h ↦ hψ (h ▸ Set.mem_univ _)

/-- **Strictness of unitary slices of thin subsets**: on any torsion-free additive abelian group
`Λ`, `toCharacterGroup ⁻¹' S ≠ Set.univ` for every thin subset `S`. -/
theorem IsThinCharacterSet.preimage_toCharacterGroup_ne_univ [IsAddTorsionFree Λ]
    {S : Set (CharacterGroup Λ)} (hS : IsThinCharacterSet Λ S) :
    toCharacterGroup ⁻¹' S ≠ Set.univ := by
  obtain ⟨ψ, hψ⟩ := hS.exists_unitary_not_mem
  intro h; exact hψ (show ψ ∈ toCharacterGroup ⁻¹' S by rw [h]; trivial)

end ThinSubsets

/-! ### Nontriviality and Non-Tautology Witnesses -/

section Witnesses

/-- Positive witness for `IsSubtorusLattice`: `ℤ × {0} = ker snd ≤ ℤ × ℤ` is a subtorus lattice. -/
theorem isSubtorusLattice_ker_snd_int_prod :
    IsSubtorusLattice (ℤ × ℤ) (AddMonoidHom.snd ℤ ℤ).ker := by
  refine ⟨fun hbot ↦ ?_, ?_⟩
  · have hmem : ((1 : ℤ), (0 : ℤ)) ∈ (AddMonoidHom.snd ℤ ℤ).ker := rfl
    rw [hbot, AddSubgroup.mem_bot] at hmem; exact one_ne_zero (congrArg Prod.fst hmem)
  · let e : (ℤ × ℤ) ⧸ (AddMonoidHom.snd ℤ ℤ).ker ≃+ ℤ :=
      QuotientAddGroup.quotientKerEquivOfSurjective (AddMonoidHom.snd ℤ ℤ) Prod.snd_surjective
    refine ⟨fun {n} hn a b _ hab ↦ e.injective ?_⟩
    exact eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all (e a) (e b))
      (by rw [← map_nsmul, ← map_nsmul, hab])

/-- Negative witness for `IsSubtorusLattice`: `2ℤ ≤ ℤ` fails because `ℤ ⧸ 2ℤ` has 2-torsion. -/
theorem not_isSubtorusLattice_zmultiples_two :
    ¬ IsSubtorusLattice ℤ (AddSubgroup.zmultiples (2 : ℤ)) := by
  intro h
  have _ := h.2
  let x : ℤ ⧸ AddSubgroup.zmultiples (2 : ℤ) := QuotientAddGroup.mk 1
  have h2x : (2 : ℕ) • x = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨1, by simp⟩
  have hx0 : x = 0 :=
    eq_of_nsmul_eq_nsmul_of_addCommute (by decide : (2 : ℕ) ≠ 0) (AddCommute.all x 0)
      (by rwa [nsmul_zero])
  obtain ⟨k, hk⟩ := (QuotientAddGroup.eq_zero_iff _).mp hx0
  simp only [zsmul_eq_mul] at hk; omega

/-- Positive witness for `IsArithmeticThinCharacterSet`: the restriction kernel of `ℤ × {0}` in
`CharacterGroup (ℤ × ℤ)` is a nonempty, strict arithmetic thin subset. -/
theorem exists_nonempty_strict_arithmeticThinCharacterSet_int_prod :
    ∃ S : Set (CharacterGroup (ℤ × ℤ)),
      IsArithmeticThinCharacterSet (ℤ × ℤ) S ∧ S.Nonempty ∧ S ≠ Set.univ := by
  let B : AddSubgroup (ℤ × ℤ) := (AddMonoidHom.snd ℤ ℤ).ker
  let S : Set (CharacterGroup (ℤ × ℤ)) :=
    (characterResKer B.subtype : Set (CharacterGroup (ℤ × ℤ)))
  have hthin : IsArithmeticThinCharacterSet (ℤ × ℤ) S :=
    ⟨Unit, inferInstance, fun _ ↦ 1, fun _ ↦ B, fun _ ↦ IsOfFinOrder.one,
      fun _ ↦ isSubtorusLattice_ker_snd_int_prod, by ext χ; simp [S]⟩
  exact ⟨S, hthin, ⟨1, (characterResKer B.subtype).one_mem⟩, hthin.isThinCharacterSet.ne_univ⟩

/-- Negative witness for `IsThinCharacterSet`: `Set.univ` in `CharacterGroup ℤ` is not thin. -/
theorem not_isThinCharacterSet_univ_int :
    ¬ IsThinCharacterSet ℤ (Set.univ : Set (CharacterGroup ℤ)) := fun h ↦ h.ne_univ rfl

end Witnesses

end TauCeti
