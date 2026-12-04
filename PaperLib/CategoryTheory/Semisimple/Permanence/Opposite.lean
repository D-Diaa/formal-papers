module

public import Mathlib.CategoryTheory.Abelian.Opposite
public import TauCeti.CategoryTheory.Semisimple.Multiplicity

import TauCeti.CategoryTheory.Semisimple.Equivalence

/-!
# Opposite Category Permanence of Finite Semisimplicity

Stability of `TauCeti.IsFiniteSemisimpleCategory` under passing to the opposite category `Cᵒᵖ`,
together with the canonical simple-class duality equivalence `TauCeti.SimpleClasses.opEquiv` and
invariance of `TauCeti.simpleMultiplicities`.

## Main declarations

* `CategoryTheory.simple_op_iff`, `CategoryTheory.simple_unop_iff`,
  `CategoryTheory.instSimpleOp`, `CategoryTheory.instSimpleUnop`: simplicity in `Cᵒᵖ` matches
  simplicity in `C` for any abelian category `C`.
* `TauCeti.SimpleClasses.opEquiv`, `TauCeti.SimpleClasses.opEquiv_apply_classOf`,
  `TauCeti.SimpleClasses.opEquiv_symm_apply_classOf`,
  `TauCeti.SimpleClasses.opEquiv_trans_opEquiv`: canonical bijection
  `SimpleClasses C ≃ SimpleClasses Cᵒᵖ` and its involutivity coherence.
* `TauCeti.instIsFiniteSemisimpleCategoryOp`, `TauCeti.isFiniteSemisimpleCategory_op_iff`,
  `TauCeti.simpleMultiplicities_op_apply`, `TauCeti.simpleMultiplicities_op`: permanence of finite
  semisimplicity and simple multiplicities under opposites.
-/

public section
open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]

/-- In an abelian category `C`, `Opposite.op X` is simple in `Cᵒᵖ` iff `X` is simple in `C`. -/
@[simp, grind =] theorem simple_op_iff (X : C) : Simple (Opposite.op X) ↔ Simple X where
  mp hX := simple_of_cosimple X fun f _ ↦ by
    have : Mono f.op := inferInstance; rw [← isIso_op_iff, hX.mono_isIso_iff_nonzero f.op]
    exact ⟨fun h h0 ↦ h (by simp [h0]), fun h h0 ↦ h (Quiver.Hom.op_inj h0)⟩
  mpr _ := ⟨fun {Z} g _ ↦ by
    have : Epi g.unop := inferInstance; refine ⟨fun _ h0 ↦ ?_, fun hg ↦ ?_⟩
    · subst h0
      have hid : 𝟙 (Opposite.op X) = 0 := by simpa using (IsIso.inv_hom_id (0 : Z ⟶ _)).symm
      exact CategoryTheory.id_ne_zero X (Quiver.Hom.op_inj (by simpa using hid))
    · have : IsIso g.unop := isIso_of_epi_of_ne_zero fun h0 ↦ hg (Quiver.Hom.unop_inj h0)
      exact ⟨⟨(inv g.unop).op, by simp, by simp⟩⟩⟩

/-- In the opposite `Cᵒᵖ` of an abelian category `C`, `Y.unop` is simple in `C` iff `Y` is simple
in `Cᵒᵖ`. -/
@[simp, grind =] theorem simple_unop_iff (Y : Cᵒᵖ) : Simple Y.unop ↔ Simple Y :=
  (simple_op_iff Y.unop).symm

/-- The opposite of a simple object in an abelian category is simple. -/
instance instSimpleOp (X : C) [Simple X] : Simple (Opposite.op X) := (simple_op_iff X).mpr ‹_›

/-- The un-opposite of a simple object in `Cᵒᵖ` over an abelian category `C` is simple. -/
instance instSimpleUnop (Y : Cᵒᵖ) [Simple Y] : Simple Y.unop := (simple_unop_iff Y).mpr ‹_›

end CategoryTheory

namespace TauCeti
section OppositePermanence
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]

namespace SimpleClasses
variable (C) in
/-- Canonical bijection `SimpleClasses C ≃ SimpleClasses Cᵒᵖ` sending `[S] ↦ [Sᵒᵖ]`. -/
@[expose] noncomputable def opEquiv : SimpleClasses C ≃ SimpleClasses Cᵒᵖ where
  toFun S := classOf (Opposite.op S.repr)
  invFun T := classOf T.repr.unop
  left_inv S := (eq_iff_nonempty_iso _ _).2
    ⟨classOfReprIso _ ≪≫ (Iso.unop (classOfReprIso (Opposite.op S.repr))).symm⟩
  right_inv T := (eq_iff_nonempty_iso _ _).2
    ⟨classOfReprIso _ ≪≫ (Iso.op (classOfReprIso T.repr.unop)).symm⟩

/-- `opEquiv C` maps the class of a simple object `X` to the class of `Opposite.op X`. -/
@[simp, grind =] theorem opEquiv_apply_classOf (X : C) [Simple X] :
    opEquiv C (classOf X) = classOf (Opposite.op X) :=
  (eq_iff_nonempty_iso _ _).2
    ⟨classOfReprIso _ ≪≫ (Iso.op (classOfReprIso X)).symm ≪≫ (classOfReprIso _).symm⟩

/-- `(opEquiv C).symm` maps the class of a simple object `Y : Cᵒᵖ` to the class of `Y.unop`. -/
@[simp, grind =] theorem opEquiv_symm_apply_classOf (Y : Cᵒᵖ) [Simple Y] :
    (opEquiv C).symm (classOf Y) = classOf Y.unop :=
  (opEquiv C).injective (by rw [Equiv.apply_symm_apply, opEquiv_apply_classOf])

/-- Involutivity coherence of `SimpleClasses.opEquiv` along `(opOpEquivalence C).symm`. -/
theorem opEquiv_trans_opEquiv :
    (opEquiv C).trans (opEquiv Cᵒᵖ) = equiv (CategoryTheory.opOpEquivalence C).symm :=
  Equiv.ext fun S ↦ by
    rw [← classOf_repr S, Equiv.trans_apply, opEquiv_apply_classOf, opEquiv_apply_classOf,
      equiv_apply_classOf]; rfl
end SimpleClasses

private noncomputable def opBicone {ι : Type*} (f : ι → C) [HasBiproduct f] :
    Bicone (fun i ↦ Opposite.op (f i)) where
  pt := Opposite.op (⨁ f)
  π i := (biproduct.ι f i).op
  ι i := (biproduct.π f i).op
  ι_π i j := by
    rw [← op_comp]; by_cases h : i = j
    · subst h; simp
    · rw [biproduct.ι_π_ne f (Ne.symm h), op_zero, dite_eq_right h]

private noncomputable def opBiconeIsBilimit {ι : Type*} [Fintype ι] (f : ι → C)
    [HasBiproduct f] : (opBicone f).IsBilimit := isBilimitOfTotal (opBicone f) <| by
  change ∑ j : ι, ((biproduct.ι f j).op ≫ (biproduct.π f j).op :
    Opposite.op (⨁ f) ⟶ Opposite.op (⨁ f)) = 𝟙 (Opposite.op (⨁ f))
  simp_rw [← op_comp]
  rw [← CategoryTheory.op_sum (⨁ f) (⨁ f) .univ, biproduct.total, op_id]

/-- The opposite of a finite semisimple abelian category is finite semisimple. -/
noncomputable instance instIsFiniteSemisimpleCategoryOp [IsFiniteSemisimpleCategory C] :
    IsFiniteSemisimpleCategory Cᵒᵖ := ⟨fun Y ↦ by
  obtain ⟨ι, hι, f, hf, hbf, ⟨e⟩⟩ :=
    IsFiniteSemisimpleCategory.exists_biproduct_simples Y.unop
  let _ := hι; let _ := hf; let _ := hbf
  exact ⟨ι, hι, fun i ↦ Opposite.op (f i), fun _ ↦ inferInstance,
    ⟨⟨opBicone f, opBiconeIsBilimit f⟩⟩,
    ⟨let _ : HasBiproduct (fun i ↦ Opposite.op (f i)) :=
       ⟨⟨opBicone f, opBiconeIsBilimit f⟩⟩
     (Iso.op e).symm ≪≫ biproduct.uniqueUpToIso _ (opBiconeIsBilimit f)⟩⟩⟩

/-- For an abelian category `C`, `Cᵒᵖ` is finite semisimple iff `C` is finite semisimple. -/
@[simp, grind =] theorem isFiniteSemisimpleCategory_op_iff :
    IsFiniteSemisimpleCategory Cᵒᵖ ↔ IsFiniteSemisimpleCategory C :=
  ⟨fun h ↦ by let _ := h; exact IsFiniteSemisimpleCategory.of_equivalence (opOpEquivalence C),
    fun h ↦ by let _ := h; infer_instance⟩

/-- Simple multiplicities in `Cᵒᵖ` agree with those in `C` along `SimpleClasses.opEquiv`. -/
@[simp, grind =] theorem simpleMultiplicities_op_apply [IsFiniteSemisimpleCategory C] (X : C)
    (S : SimpleClasses C) :
    simpleMultiplicities (Opposite.op X) (SimpleClasses.opEquiv C S) =
      simpleMultiplicities X S := by
  obtain ⟨ι, hι, f, hf, hbf, ⟨e⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples X
  let _ := hι; let _ := hf; let _ := hbf; let _ := Abelian.hasFiniteBiproducts (C := Cᵒᵖ)
  rw [simpleMultiplicities_apply_eq_card (fun i ↦ Opposite.op (f i))
      ((Iso.op e).symm ≪≫ biproduct.uniqueUpToIso _ (opBiconeIsBilimit f)),
    simpleMultiplicities_apply_eq_card f e]
  simp_rw [← SimpleClasses.opEquiv_apply_classOf, (SimpleClasses.opEquiv C).injective.eq_iff]

/-- Transporting `simpleMultiplicities X` along `opEquiv C` gives `simpleMultiplicities (op X)`. -/
@[simp] theorem simpleMultiplicities_op [IsFiniteSemisimpleCategory C] (X : C) :
    Finsupp.equivMapDomain (SimpleClasses.opEquiv C) (simpleMultiplicities X) =
      simpleMultiplicities (Opposite.op X) := by
  ext T; obtain ⟨S, rfl⟩ := (SimpleClasses.opEquiv C).surjective T
  rw [Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply, simpleMultiplicities_op_apply]

end OppositePermanence
end TauCeti
