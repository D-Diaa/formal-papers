module

public import PaperLib.Algebra.Semiring.AddIdempotentWord
public import PaperLib.Algebra.Semiring.AdditivelyIdempotent
public import Mathlib.Algebra.Ring.Defs

import Mathlib.Data.ZMod.Basic

/-!
# Constant-Free Semirings, Ideal Quotients, Opposite Duality, and Absorption Reductions

General constant-free semirings (`ConstFreeSemiring`) without additive idempotence, their canonical
first-order interpretation in `FirstOrder.Language.addIdempSemiring` (registered at priority `50`
to avoid diamonds with `AddIdempSemiring`), the five-axiom equational presentation `srAxioms` and
generated varieties, semiring ideals and ideal quotients (`IsSemiringIdeal`, `SrIdealQuotient`),
positive syntactic multiples (`posMul`, `posMulTerm`), multiplicative-opposite duality including the
free-algebra equivalence `mulOppositeFreeAlgebraEquiv`, and the two absorption reduction lemmas for
additively idempotent semirings (`isBasisFor_of_absorb` and `derives_absorb_of_chain`).

## Main declarations

- `ConstFreeSemiring`, `AddIdempSemiring.toConstFreeSemiring`,
  `NonUnitalSemiring.toConstFreeSemiring`, `ConstFreeSemiring.toStructure`,
  `ConstFreeSemiring.instProd`, `ConstFreeSemiring.instPi`,
  `ConstFreeSemiring.instMulOpposite`, `ConstFreeSemiring.instULift`.
- `ConstFreeSemiring.SrEquationalAxiom`, `ConstFreeSemiring.srAxioms`,
  `ConstFreeSemiring.constFreeSemiringOfModels`, `ConstFreeSemiring.models_srAxioms_iff`,
  `ConstFreeSemiring.constFreeSemiringOfCongruence`, `ConstFreeSemiring.srSemiringClass`,
  `ConstFreeSemiring.isFinitelyBasedClass_srSemiringClass`, `ConstFreeSemiring.srBundled`,
  `ConstFreeSemiring.ofMemSrSemiringClass`, `ConstFreeSemiring.mem_srSemiringClass_iff`,
  `ConstFreeSemiring.mkSrHom`, `ConstFreeSemiring.mkSrEquiv`, `ConstFreeSemiring.instSubstructure`,
  `ConstFreeSemiring.srVariety`,
  `ConstFreeSemiring.isFinitelyBased_iff_isFinitelyBasedClass_srVariety`,
  `ConstFreeSemiring.derives_aiAxioms_iff_srAxioms_addIdemp`.
- `ConstFreeSemiring.IsSemiringIdeal`, `ConstFreeSemiring.srIdealRel`,
  `ConstFreeSemiring.srIdealCongruence`, `ConstFreeSemiring.SrIdealQuotient`,
  `ConstFreeSemiring.instConstFreeSemiringIdealQuotient`, `ConstFreeSemiring.srIdealQuotMk_eq_iff`.
- `ConstFreeSemiring.posMul`, `ConstFreeSemiring.posMulTerm`.
- `ConstFreeSemiring.realize_reverse_srMulOpposite`,
  `ConstFreeSemiring.satisfiesEquation_srMulOpposite_iff`,
  `ConstFreeSemiring.finEqTheory_srMulOpposite_eq_image_reverseFinEq`,
  `ConstFreeSemiring.isBasisFor_mulOpposite_iff`,
  `ConstFreeSemiring.isFinitelyBased_srMulOpposite_iff`,
  `ConstFreeSemiring.mulOppositeFreeAlgebraEquiv`.
- `AddIdempSemiring.isBasisFor_of_absorb`, `AddIdempSemiring.isBasisFor_of_absorb_sr`,
  `AddIdempSemiring.isBasisFor_of_absorb_finset`, `AddIdempSemiring.addCommSemigroupIdempAxioms`,
  `AddIdempSemiring.derives_absorb_of_step`, `AddIdempSemiring.derives_absorb_of_chain`.
-/

public section

universe u v w

open FirstOrder FirstOrder.Language
open CategoryTheory (Bundled)

/-! ### General Constant-Free Semirings and Converters -/

/-- General constant-free semiring: `(S, +)` is a commutative semigroup, `(S, *)` is a
semigroup, and `*` distributes over `+` on both sides, with no additive idempotence assumed. -/
class ConstFreeSemiring (S : Type*) extends AddCommSemigroup S, Semigroup S, Distrib S

/-- View any additively idempotent semiring as a `ConstFreeSemiring` (explicit `def`, never a
global instance, preventing structure-synthesis diamonds). -/
@[expose, instance_reducible]
def AddIdempSemiring.toConstFreeSemiring (S : Type*) [AddIdempSemiring S] :
    ConstFreeSemiring S := {}

/-- View any non-unital semiring as a `ConstFreeSemiring` (explicit `def`, never a global
instance, preventing structure-synthesis diamonds). -/
@[expose, instance_reducible]
def NonUnitalSemiring.toConstFreeSemiring (S : Type*) [NonUnitalSemiring S] :
    ConstFreeSemiring S := {}

namespace ConstFreeSemiring

/-! ### Language Interface and Canonical Constructions -/

section LanguageInterface

/-- Canonical `addIdempSemiring.Structure` on a `ConstFreeSemiring`, registered at priority `50`
so `AddIdempSemiring.toStructure` (`priority := 100`) and product/lift structures take
precedence. -/
instance (priority := 50) toStructure {S : Type*} [ConstFreeSemiring S] :
    addIdempSemiring.Structure S where
  funMap | .add, x => x 0 + x 1 | .mul, x => x 0 * x 1
  RelMap r _ := r.elim

/-- `ConstFreeSemiring.toStructure` is compatible with the carrier's `+` and `*`. -/
instance (priority := 50) instCompatibleToStructure {S : Type*} [ConstFreeSemiring S] :
    AddIdempSemiring.CompatibleAddIdempSemiring S := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Binary Cartesian product of two `ConstFreeSemiring`s. -/
instance instProd {S T : Type*} [ConstFreeSemiring S] [ConstFreeSemiring T] :
    ConstFreeSemiring (S × T) := {}

/-- Indexed dependent product of `ConstFreeSemiring`s. -/
instance instPi {ι : Type*} {S : ι → Type*} [∀ i, ConstFreeSemiring (S i)] :
    ConstFreeSemiring (∀ i, S i) := {}

/-- Multiplicative opposite of a `ConstFreeSemiring`. -/
instance instMulOpposite {S : Type*} [ConstFreeSemiring S] :
    ConstFreeSemiring Sᵐᵒᵖ := {}

/-- Universe lift of a `ConstFreeSemiring`. -/
instance instULift {S : Type u} [ConstFreeSemiring S] :
    ConstFreeSemiring (ULift.{v} S) := {}

/-- Compatibility of `toStructure` on `S × T` with componentwise `+` and `*`. -/
instance (priority := 50) instCompatibleProd {S T : Type*} [ConstFreeSemiring S]
    [ConstFreeSemiring T] :
    @AddIdempSemiring.CompatibleAddIdempSemiring (S × T) _ _
      (@toStructure (S × T) instProd) :=
  @AddIdempSemiring.CompatibleAddIdempSemiring.mk (S × T) _ _
    (@toStructure (S × T) instProd) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Compatibility of `toStructure` on `∀ i, S i` with pointwise `+` and `*`. -/
instance (priority := 50) instCompatiblePi {ι : Type*} {S : ι → Type*}
    [∀ i, ConstFreeSemiring (S i)] :
    @AddIdempSemiring.CompatibleAddIdempSemiring (∀ i, S i) _ _
      (@toStructure (∀ i, S i) instPi) :=
  @AddIdempSemiring.CompatibleAddIdempSemiring.mk (∀ i, S i) _ _
    (@toStructure (∀ i, S i) instPi) (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma eq_of_structure_fields {M : Type*} {s₁ s₂ : addIdempSemiring.Structure M}
    (hf : ∀ {n} (f : addIdempSemiring.Functions n) (x : Fin n → M),
      @Structure.funMap _ _ s₁ n f x = @Structure.funMap _ _ s₂ n f x) : s₁ = s₂ := by
  rcases s₁ with ⟨_, _⟩; rcases s₂ with ⟨_, _⟩; congr <;>
    [funext _ f x; funext _ r] <;> [exact hf f x; exact r.elim]

/-- On `S × T`, `ConstFreeSemiring.toStructure` coincides with `prodStructure`. -/
theorem toStructure_srProd_eq_prodStructure (S T : Type*) [ConstFreeSemiring S]
    [ConstFreeSemiring T] : @toStructure (S × T) instProd = prodStructure :=
  eq_of_structure_fields fun f _ ↦ by cases f <;> rfl

/-- On `∀ i, S i`, `ConstFreeSemiring.toStructure` coincides with `piStructure`. -/
theorem toStructure_srPi_eq_piStructure {ι : Type*} (S : ι → Type*)
    [∀ i, ConstFreeSemiring (S i)] : @toStructure (∀ i, S i) instPi = piStructure :=
  eq_of_structure_fields fun f _ ↦ by cases f <;> rfl

/-- On `ULift.{v} S`, `ConstFreeSemiring.toStructure` coincides with `uliftLanguageStructure`. -/
theorem toStructure_srUlift_eq_uliftStructure (S : Type u) [ConstFreeSemiring S] :
    @toStructure (ULift.{v} S) instULift = uliftLanguageStructure :=
  eq_of_structure_fields fun f _ ↦ by cases f <;> rfl

end LanguageInterface

/-! ### Five-Axiom Equational Presentation `srAxioms` -/

section Axiomatics

/-- Enumeration of the five equational axioms of constant-free semirings. -/
inductive SrEquationalAxiom : Type
  | addAssoc | addComm | mulAssoc | leftDistrib | rightDistrib
  deriving DecidableEq

/-- `Fintype` instance on `SrEquationalAxiom`. -/
instance instFintypeSrEquationalAxiom : Fintype SrEquationalAxiom :=
  ⟨{.addAssoc, .addComm, .mulAssoc, .leftDistrib, .rightDistrib}, fun x ↦ by cases x <;> simp⟩

/-- Finitary `addIdempSemiring`-equation associated to each `SrEquationalAxiom`. -/
def SrEquationalAxiom.toFinEquation : SrEquationalAxiom → addIdempSemiring.FinEquation
  | .addAssoc => ⟨3, AddIdempSemiring.addTerm (AddIdempSemiring.addTerm (.var 0) (.var 1)) (.var 2),
      AddIdempSemiring.addTerm (.var 0) (AddIdempSemiring.addTerm (.var 1) (.var 2))⟩
  | .addComm => ⟨2, AddIdempSemiring.addTerm (.var 0) (.var 1),
      AddIdempSemiring.addTerm (.var 1) (.var 0)⟩
  | .mulAssoc => ⟨3, AddIdempSemiring.mulTerm (AddIdempSemiring.mulTerm (.var 0) (.var 1)) (.var 2),
      AddIdempSemiring.mulTerm (.var 0) (AddIdempSemiring.mulTerm (.var 1) (.var 2))⟩
  | .leftDistrib => ⟨3,
      AddIdempSemiring.mulTerm (.var 0) (AddIdempSemiring.addTerm (.var 1) (.var 2)),
      AddIdempSemiring.addTerm (AddIdempSemiring.mulTerm (.var 0) (.var 1))
        (AddIdempSemiring.mulTerm (.var 0) (.var 2))⟩
  | .rightDistrib => ⟨3,
      AddIdempSemiring.mulTerm (AddIdempSemiring.addTerm (.var 0) (.var 1)) (.var 2),
      AddIdempSemiring.addTerm (AddIdempSemiring.mulTerm (.var 0) (.var 2))
        (AddIdempSemiring.mulTerm (.var 1) (.var 2))⟩

/-- Definitional characterization of `SrEquationalAxiom.toFinEquation`. -/
theorem SrEquationalAxiom.toFinEquation_def (ax : SrEquationalAxiom) :
    ax.toFinEquation = match ax with
      | .addAssoc => ⟨3, AddIdempSemiring.addTerm
          (AddIdempSemiring.addTerm (.var 0) (.var 1)) (.var 2),
          AddIdempSemiring.addTerm (.var 0) (AddIdempSemiring.addTerm (.var 1) (.var 2))⟩
      | .addComm => ⟨2, AddIdempSemiring.addTerm (.var 0) (.var 1),
          AddIdempSemiring.addTerm (.var 1) (.var 0)⟩
      | .mulAssoc => ⟨3, AddIdempSemiring.mulTerm
          (AddIdempSemiring.mulTerm (.var 0) (.var 1)) (.var 2),
          AddIdempSemiring.mulTerm (.var 0) (AddIdempSemiring.mulTerm (.var 1) (.var 2))⟩
      | .leftDistrib => ⟨3, AddIdempSemiring.mulTerm (.var 0)
          (AddIdempSemiring.addTerm (.var 1) (.var 2)),
          AddIdempSemiring.addTerm (AddIdempSemiring.mulTerm (.var 0) (.var 1))
            (AddIdempSemiring.mulTerm (.var 0) (.var 2))⟩
      | .rightDistrib => ⟨3, AddIdempSemiring.mulTerm
          (AddIdempSemiring.addTerm (.var 0) (.var 1)) (.var 2),
          AddIdempSemiring.addTerm (AddIdempSemiring.mulTerm (.var 0) (.var 2))
            (AddIdempSemiring.mulTerm (.var 1) (.var 2))⟩ := by
  cases ax <;> rfl

/-- The five finitary equations axiomatizing constant-free semirings. -/
def srAxioms : Finset addIdempSemiring.FinEquation :=
  Finset.univ.image SrEquationalAxiom.toFinEquation

/-- Definitional equality for `srAxioms`. -/
theorem srAxioms_def : srAxioms = Finset.univ.image SrEquationalAxiom.toFinEquation := (rfl)

/-- Every `SrEquationalAxiom` produces a member of `srAxioms`. -/
theorem mem_srAxioms_of_axiom (ax : SrEquationalAxiom) : ax.toFinEquation ∈ srAxioms :=
  Finset.mem_image.mpr ⟨ax, Finset.mem_univ ax, rfl⟩

/-- Every compatible `ConstFreeSemiring` satisfies all five axioms in `srAxioms`. -/
theorem satisfies_srAxioms {S : Type*} [ConstFreeSemiring S] [addIdempSemiring.Structure S]
    [AddIdempSemiring.CompatibleAddIdempSemiring S] :
    ∀ e ∈ srAxioms, SatisfiesEquation S e.2.1 e.2.2 := by
  intro e he; rcases Finset.mem_image.mp he with ⟨ax, _, rfl⟩
  cases ax <;> dsimp [SrEquationalAxiom.toFinEquation] <;> intro v <;>
    simp [add_assoc, add_comm, mul_assoc, left_distrib, right_distrib]

/-- `srAxioms` is contained in `finEqTheory addIdempSemiring S` for every compatible
`ConstFreeSemiring S`. -/
theorem srAxioms_subset_finEqTheory {S : Type*} [ConstFreeSemiring S]
    [addIdempSemiring.Structure S] [AddIdempSemiring.CompatibleAddIdempSemiring S] :
    (srAxioms : Set addIdempSemiring.FinEquation) ⊆ finEqTheory addIdempSemiring S :=
  fun e he ↦ mem_finEqTheory_iff.mpr (satisfies_srAxioms e (Finset.mem_coe.mp he))

private lemma fin2_eta {α : Type*} (x : Fin 2 → α) : x = ![x 0, x 1] :=
  funext fun i ↦ by fin_cases i <;> rfl

private lemma realize_addTerm_raw {S α : Type*} [addIdempSemiring.Structure S]
    (t₁ t₂ : addIdempSemiring.Term α) (v : α → S) :
    (AddIdempSemiring.addTerm t₁ t₂).realize v =
      Structure.funMap addIdempAddFunc ![t₁.realize v, t₂.realize v] := by
  rw [AddIdempSemiring.addTerm_def, Term.realize_func]; exact congrArg _ (fin2_eta _)

private lemma realize_mulTerm_raw {S α : Type*} [addIdempSemiring.Structure S]
    (t₁ t₂ : addIdempSemiring.Term α) (v : α → S) :
    (AddIdempSemiring.mulTerm t₁ t₂).realize v =
      Structure.funMap addIdempMulFunc ![t₁.realize v, t₂.realize v] := by
  rw [AddIdempSemiring.mulTerm_def, Term.realize_func]; exact congrArg _ (fin2_eta _)

/-- Reconstruct a `ConstFreeSemiring S` from an `addIdempSemiring.Structure S` modeling
`srAxioms`. -/
@[expose, instance_reducible] def constFreeSemiringOfModels (S : Type*)
    [addIdempSemiring.Structure S] (h : ∀ e ∈ srAxioms, SatisfiesEquation S e.2.1 e.2.2) :
    ConstFreeSemiring S :=
  let hax (ax : SrEquationalAxiom) := h _ (mem_srAxioms_of_axiom ax)
  let addOp (a b : S) : S := Structure.funMap addIdempAddFunc ![a, b]
  let mulOp (a b : S) : S := Structure.funMap addIdempMulFunc ![a, b]
  { add := addOp, mul := mulOp
    add_assoc a b c := show addOp (addOp a b) c = addOp a (addOp b c) by
      simpa [SrEquationalAxiom.toFinEquation, realize_addTerm_raw, addOp] using
        hax .addAssoc ![a, b, c]
    add_comm a b := show addOp a b = addOp b a by
      simpa [SrEquationalAxiom.toFinEquation, realize_addTerm_raw, addOp] using
        hax .addComm ![a, b]
    mul_assoc a b c := show mulOp (mulOp a b) c = mulOp a (mulOp b c) by
      simpa [SrEquationalAxiom.toFinEquation, realize_mulTerm_raw, mulOp] using
        hax .mulAssoc ![a, b, c]
    left_distrib a b c := show mulOp a (addOp b c) = addOp (mulOp a b) (mulOp a c) by
      simpa [SrEquationalAxiom.toFinEquation, realize_addTerm_raw, realize_mulTerm_raw, addOp,
        mulOp] using hax .leftDistrib ![a, b, c]
    right_distrib a b c := show mulOp (addOp a b) c = addOp (mulOp a c) (mulOp b c) by
      simpa [SrEquationalAxiom.toFinEquation, realize_addTerm_raw, realize_mulTerm_raw, addOp,
        mulOp] using hax .rightDistrib ![a, b, c] }

/-- Compatibility of `constFreeSemiringOfModels` with the given `addIdempSemiring.Structure`. -/
theorem compatible_constFreeSemiringOfModels (S : Type*) [addIdempSemiring.Structure S]
    (h : ∀ e ∈ srAxioms, SatisfiesEquation S e.2.1 e.2.2) :
    @AddIdempSemiring.CompatibleAddIdempSemiring S (constFreeSemiringOfModels S h).toAdd
      (constFreeSemiringOfModels S h).toMul _ :=
  @AddIdempSemiring.CompatibleAddIdempSemiring.mk S (constFreeSemiringOfModels S h).toAdd
    (constFreeSemiringOfModels S h).toMul _
    (fun x ↦ congrArg (Structure.funMap addIdempAddFunc) (fin2_eta x))
    (fun x ↦ congrArg (Structure.funMap addIdempMulFunc) (fin2_eta x))

/-- An `addIdempSemiring.Structure S` satisfies `srAxioms` iff it is compatible with some
`ConstFreeSemiring S` instance. -/
theorem models_srAxioms_iff (S : Type*) [addIdempSemiring.Structure S] :
    (∀ e ∈ srAxioms, SatisfiesEquation S e.2.1 e.2.2) ↔
      ∃ inst : ConstFreeSemiring S,
        @AddIdempSemiring.CompatibleAddIdempSemiring S inst.toAdd inst.toMul _ :=
  ⟨fun h ↦ ⟨constFreeSemiringOfModels S h, compatible_constFreeSemiringOfModels S h⟩,
   fun ⟨inst, hc⟩ ↦ @satisfies_srAxioms S inst _ hc⟩

/-- Every quotient of a compatible `ConstFreeSemiring` by an `addIdempSemiring.Congruence`
inherits a compatible `ConstFreeSemiring` instance. -/
@[expose, instance_reducible] noncomputable def constFreeSemiringOfCongruence {S : Type*}
    [ConstFreeSemiring S] [addIdempSemiring.Structure S]
    [AddIdempSemiring.CompatibleAddIdempSemiring S] (c : addIdempSemiring.Congruence S) :
    ConstFreeSemiring c.Quotient :=
  constFreeSemiringOfModels c.Quotient fun e he ↦
    SatisfiesEquation.of_surjective c.quotMk c.quotMk_surjective (satisfies_srAxioms e he)

/-- Compatibility of `constFreeSemiringOfCongruence c` with `c.instStructureQuotient`. -/
theorem compatible_constFreeSemiringOfCongruence {S : Type*} [ConstFreeSemiring S]
    [addIdempSemiring.Structure S] [AddIdempSemiring.CompatibleAddIdempSemiring S]
    (c : addIdempSemiring.Congruence S) :
    @AddIdempSemiring.CompatibleAddIdempSemiring c.Quotient
      (constFreeSemiringOfCongruence c).toAdd (constFreeSemiringOfCongruence c).toMul _ :=
  compatible_constFreeSemiringOfModels c.Quotient _

end Axiomatics

/-! ### Equational Class, Bundled Morphisms, Substructures, and Varieties -/

section Varieties

/-- The equational variety `srSemiringClass` of all constant-free semirings. -/
def srSemiringClass : Set (Bundled.{w} addIdempSemiring.Structure) :=
  modelsFinEquations (srAxioms : Set addIdempSemiring.FinEquation)

/-- Definitional equality for `srSemiringClass`. -/
theorem srSemiringClass_def :
    srSemiringClass.{w} = modelsFinEquations (srAxioms : Set addIdempSemiring.FinEquation) :=
  (rfl)

/-- `srSemiringClass` is finitely based. -/
theorem isFinitelyBasedClass_srSemiringClass : IsFinitelyBasedClass srSemiringClass.{w} :=
  ⟨(srAxioms : Set addIdempSemiring.FinEquation), srAxioms.finite_toSet, srSemiringClass_def⟩

/-- Bundled `addIdempSemiring.Structure` of a `ConstFreeSemiring S`. -/
def srBundled (S : Type u) [ConstFreeSemiring S] : Bundled.{u} addIdempSemiring.Structure :=
  ⟨S, toStructure⟩

/-- Definitional equality for `ConstFreeSemiring.srBundled`. -/
theorem srBundled_def (S : Type u) [ConstFreeSemiring S] : srBundled S = ⟨S, toStructure⟩ := (rfl)

/-- Every `ConstFreeSemiring` belongs to `srSemiringClass`. -/
theorem srBundled_mem_srSemiringClass (S : Type u) [ConstFreeSemiring S] :
    srBundled S ∈ srSemiringClass.{u} := by
  rw [srSemiringClass_def, mem_modelsFinEquations_iff]
  exact fun e he ↦ satisfies_srAxioms (S := S) e (Finset.mem_coe.mp he)

/-- Reconstruct a `ConstFreeSemiring` instance from any member of `srSemiringClass`. -/
@[expose, instance_reducible] def ofMemSrSemiringClass
    {A : Bundled.{u} addIdempSemiring.Structure} (hA : A ∈ srSemiringClass.{u}) :
    ConstFreeSemiring A :=
  constFreeSemiringOfModels A fun e he ↦
    mem_modelsFinEquations_iff.mp (srSemiringClass_def ▸ hA) e (Finset.mem_coe.mpr he)

/-- `toStructure` of `ofMemSrSemiringClass hA` coincides with `A.str`. -/
theorem toStructure_ofMemSrSemiringClass {A : Bundled.{u} addIdempSemiring.Structure}
    (hA : A ∈ srSemiringClass.{u}) : @toStructure A (ofMemSrSemiringClass hA) = A.str :=
  eq_of_structure_fields fun f xs ↦ by
    cases f with
    | add => exact congrArg (A.str.funMap addIdempAddFunc) (fin2_eta xs).symm
    | mul => exact congrArg (A.str.funMap addIdempMulFunc) (fin2_eta xs).symm

/-- A bundled `addIdempSemiring`-structure lies in `srSemiringClass` iff it arises from some
`ConstFreeSemiring` instance on its carrier. -/
theorem mem_srSemiringClass_iff {A : Bundled.{u} addIdempSemiring.Structure} :
    A ∈ srSemiringClass.{u} ↔ ∃ inst : ConstFreeSemiring A, @toStructure A inst = A.str :=
  ⟨fun hA ↦ ⟨ofMemSrSemiringClass hA, toStructure_ofMemSrSemiringClass hA⟩,
   fun ⟨inst, hstr⟩ ↦ by
     rcases A with ⟨α, str⟩; dsimp only at inst hstr ⊢; subst hstr
     exact @srBundled_mem_srSemiringClass α inst⟩

/-- Build an `addIdempSemiring`-homomorphism between `ConstFreeSemiring`s from a map preserving
`+` and `*`. -/
def mkSrHom {S : Type u} {T : Type v} [ConstFreeSemiring S] [ConstFreeSemiring T] (f : S → T)
    (hadd : ∀ a b, f (a + b) = f a + f b) (hmul : ∀ a b, f (a * b) = f a * f b) :
    S →[addIdempSemiring] T where
  toFun := f
  map_fun' := fun {_} g xs ↦ by cases g <;> [exact hadd (xs 0) (xs 1); exact hmul (xs 0) (xs 1)]
  map_rel' := fun {_} r _ ↦ Empty.elim r

theorem mkSrHom_def {S : Type u} {T : Type v} [ConstFreeSemiring S] [ConstFreeSemiring T]
    (f : S → T) (hadd : ∀ a b, f (a + b) = f a + f b) (hmul : ∀ a b, f (a * b) = f a * f b) :
    (mkSrHom f hadd hmul).toFun = f := (rfl)

@[simp] theorem mkSrHom_apply {S : Type u} {T : Type v} [ConstFreeSemiring S] [ConstFreeSemiring T]
    (f : S → T) (hadd : ∀ a b, f (a + b) = f a + f b) (hmul : ∀ a b, f (a * b) = f a * f b)
    (a : S) : mkSrHom f hadd hmul a = f a := (rfl)

/-- Build an `addIdempSemiring`-isomorphism between `ConstFreeSemiring`s from an equivalence
preserving `+` and `*`. -/
def mkSrEquiv {S : Type u} {T : Type v} [ConstFreeSemiring S] [ConstFreeSemiring T] (e : S ≃ T)
    (hadd : ∀ a b, e (a + b) = e a + e b) (hmul : ∀ a b, e (a * b) = e a * e b) :
    S ≃[addIdempSemiring] T where
  toEquiv := e
  map_fun' := fun {_} g xs ↦ by cases g <;> [exact hadd (xs 0) (xs 1); exact hmul (xs 0) (xs 1)]
  map_rel' := fun {_} r _ ↦ Empty.elim r

theorem mkSrEquiv_def {S : Type u} {T : Type v} [ConstFreeSemiring S] [ConstFreeSemiring T]
    (e : S ≃ T) (hadd : ∀ a b, e (a + b) = e a + e b) (hmul : ∀ a b, e (a * b) = e a * e b) :
    (mkSrEquiv e hadd hmul).toEquiv = e := (rfl)

@[simp] theorem mkSrEquiv_apply {S : Type u} {T : Type v} [ConstFreeSemiring S]
    [ConstFreeSemiring T] (e : S ≃ T) (hadd : ∀ a b, e (a + b) = e a + e b)
    (hmul : ∀ a b, e (a * b) = e a * e b) (a : S) :
    mkSrEquiv e hadd hmul a = e a := (rfl)

@[simp] theorem mkSrEquiv_symm_apply {S : Type u} {T : Type v} [ConstFreeSemiring S]
    [ConstFreeSemiring T] (e : S ≃ T) (hadd : ∀ a b, e (a + b) = e a + e b)
    (hmul : ∀ a b, e (a * b) = e a * e b) (b : T) :
    (mkSrEquiv e hadd hmul).symm b = e.symm b := (rfl)

/-- Any `addIdempSemiring`-substructure of a `ConstFreeSemiring` inherits `ConstFreeSemiring`. -/
instance instSubstructure {T : Type u} [ConstFreeSemiring T]
    (S : addIdempSemiring.Substructure T) : ConstFreeSemiring S where
  add a b := ⟨a.1 + b.1, S.fun_mem addIdempAddFunc ![a.1, b.1] fun i ↦ by
    fin_cases i <;> [exact a.2; exact b.2]⟩
  add_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  add_comm a b := Subtype.ext (add_comm a.1 b.1)
  mul a b := ⟨a.1 * b.1, S.fun_mem addIdempMulFunc ![a.1, b.1] fun i ↦ by
    fin_cases i <;> [exact a.2; exact b.2]⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  left_distrib a b c := Subtype.ext (left_distrib a.1 b.1 c.1)
  right_distrib a b c := Subtype.ext (right_distrib a.1 b.1 c.1)

@[simp] theorem coe_srSubstructure_add {T : Type u} [ConstFreeSemiring T]
    (S : addIdempSemiring.Substructure T) (a b : S) : ((a + b : S) : T) = a.1 + b.1 := rfl

@[simp] theorem coe_srSubstructure_mul {T : Type u} [ConstFreeSemiring T]
    (S : addIdempSemiring.Substructure T) (a b : S) : ((a * b : S) : T) = a.1 * b.1 := rfl

instance instCompatibleSubstructure {T : Type u} [ConstFreeSemiring T]
    (S : addIdempSemiring.Substructure T) : AddIdempSemiring.CompatibleAddIdempSemiring S :=
  ⟨fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩

theorem toStructure_srSubstructure_eq {T : Type u} [ConstFreeSemiring T]
    (S : addIdempSemiring.Substructure T) :
    @toStructure S (instSubstructure S) = Substructure.inducedStructure :=
  eq_of_structure_fields fun f _ ↦ by cases f <;> rfl

theorem srBundled_substructure_eq {T : Type u} [ConstFreeSemiring T]
    (S : addIdempSemiring.Substructure T) :
    srBundled S = Bundled.of (c := addIdempSemiring.Structure) S :=
  congrArg (fun str ↦ (⟨S, str⟩ : Bundled.{u} addIdempSemiring.Structure))
    (toStructure_srSubstructure_eq S)

/-- The equational variety `V(S)` generated by a `ConstFreeSemiring S`. -/
def srVariety (S : Type u) [ConstFreeSemiring S] : Set (Bundled.{u} addIdempSemiring.Structure) :=
  classHSP.{0, 0, u} {srBundled S}

theorem srVariety_def (S : Type u) [ConstFreeSemiring S] :
    srVariety S = classHSP.{0, 0, u} {srBundled S} := (rfl)

/-- Every generated class `ConstFreeSemiring.srVariety S` is an equational variety. -/
theorem isEquationalVariety_srVariety (S : Type u) [ConstFreeSemiring S] :
    IsEquationalVariety (srVariety S) :=
  isEquationalVariety_iff_eq_classHSP.mpr (classHSP_idem _).symm

/-- Every variety generated by a `ConstFreeSemiring` is contained in `srSemiringClass`. -/
theorem srVariety_subset_srSemiringClass (S : Type u) [ConstFreeSemiring S] :
    srVariety S ⊆ srSemiringClass.{u} := by
  have hcl := isEquationalVariety_iff_closed.mp
    (isEquationalVariety_modelsFinEquations (L := addIdempSemiring)
      (E := (srAxioms : Set addIdempSemiring.FinEquation)))
  rw [srVariety_def, srSemiringClass_def, classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2]
  exact Set.singleton_subset_iff.mpr (srBundled_mem_srSemiringClass S)

/-- Membership in `ConstFreeSemiring.srVariety S` is equivalent to satisfying all finitary
identities of `S`. -/
theorem mem_srVariety_iff {S : Type u} [ConstFreeSemiring S]
    {A : Bundled.{u} addIdempSemiring.Structure} :
    A ∈ srVariety S ↔ ∀ e : addIdempSemiring.FinEquation,
      SatisfiesEquation S e.2.1 e.2.2 → SatisfiesEquation A e.2.1 e.2.2 := by
  rw [srVariety_def, ← modelsFinEquations_finEquationalTheory_eq_classHSP,
    mem_modelsFinEquations_iff]
  constructor
  · intro h e he
    exact h e (mem_finEquationalTheory_iff.mpr fun B hB ↦ by
      rw [Set.mem_singleton_iff.mp hB]; exact he)
  · intro h e he
    exact h e (mem_finEquationalTheory_iff.mp he (srBundled S) (Set.mem_singleton _))

/-- Isomorphic `ConstFreeSemiring`s generate the same variety. -/
theorem srVariety_eq_of_equiv {S T : Type u} [ConstFreeSemiring S] [ConstFreeSemiring T]
    (e : S ≃[addIdempSemiring] T) : srVariety S = srVariety T := by
  ext A; simp only [mem_srVariety_iff]
  exact forall_congr' fun eq ↦ imp_congr e.satisfiesEquation_iff Iff.rfl

/-- `IsFinitelyBased addIdempSemiring S` iff `ConstFreeSemiring.srVariety S` is a finitely based
equational class. -/
theorem isFinitelyBased_iff_isFinitelyBasedClass_srVariety (S : Type u) [ConstFreeSemiring S] :
    IsFinitelyBased addIdempSemiring S ↔ IsFinitelyBasedClass (srVariety S) := by
  rw [FirstOrder.Language.isFinitelyBased_iff, isFinitelyBasedTheory_iff,
    isFinitelyBasedClass_iff_exists_finset]
  refine exists_congr fun F ↦ ?_
  rw [finEqTheory_eq_finEquationalTheory_singleton S,
    isBasisFor_finEquationalTheory_iff_eq_classHSP.{0, 0, u}, srVariety_def, eq_comm]
  rfl

/-- Finite basability of `ConstFreeSemiring.srVariety S` is invariant under isomorphism. -/
theorem isFinitelyBasedClass_srVariety_iff_of_equiv {S T : Type u} [ConstFreeSemiring S]
    [ConstFreeSemiring T] (e : S ≃[addIdempSemiring] T) :
    IsFinitelyBasedClass (srVariety S) ↔ IsFinitelyBasedClass (srVariety T) := by
  rw [srVariety_eq_of_equiv e]

/-- Finite basability of `ConstFreeSemiring.srVariety S` is invariant under universe lifting. -/
theorem isFinitelyBasedClass_srVariety_ulift_iff (S : Type u) [ConstFreeSemiring S] :
    IsFinitelyBasedClass (srVariety (ULift.{v} S)) ↔ IsFinitelyBasedClass (srVariety S) := by
  rw [← isFinitelyBased_iff_isFinitelyBasedClass_srVariety,
    ← isFinitelyBased_iff_isFinitelyBasedClass_srVariety,
    toStructure_srUlift_eq_uliftStructure S, FirstOrder.Language.isFinitelyBased_ulift_iff]

end Varieties

/-! ### Relative Equational Derivability and Equivalence with `aiAxioms` -/

section RelativeDerivability

/-- Semantic completeness modulo `srAxioms` across all `ConstFreeSemiring`s in universe `u`. -/
theorem derives_srAxioms_union_iff {E : Set addIdempSemiring.FinEquation} {n : ℕ}
    {t₁ t₂ : addIdempSemiring.Term (Fin n)} :
    Derives ((srAxioms : Set addIdempSemiring.FinEquation) ∪ E) t₁ t₂ ↔
      ∀ (T : Type u) [ConstFreeSemiring T],
        (∀ e ∈ E, SatisfiesEquation T e.2.1 e.2.2) → SatisfiesEquation T t₁ t₂ := by
  rw [derives_fin_iff_forall_modelsFinEquations_zero.{u}]
  refine ⟨fun h T _ hT ↦ h (Bundled.of (c := addIdempSemiring.Structure) T)
    (mem_modelsFinEquations_iff.mpr fun e he ↦ he.elim
      (fun ha ↦ @satisfies_srAxioms T _ _ _ e (Finset.mem_coe.mp ha)) (hT e)), fun h A hA ↦ ?_⟩
  have hmod := mem_modelsFinEquations_iff.mp hA
  have hsr : ∀ e ∈ srAxioms, SatisfiesEquation A e.2.1 e.2.2 :=
    fun e he ↦ hmod e (Or.inl (Finset.mem_coe.mpr he))
  let instA : ConstFreeSemiring A := constFreeSemiringOfModels A hsr
  have hcomp := compatible_constFreeSemiringOfModels A hsr
  have hE : ∀ e ∈ E, @SatisfiesEquation _ A (@toStructure A instA) _ e.2.1 e.2.2 :=
    fun e he ↦ (@AddIdempSemiring.satisfiesEquation_iff_of_compatible (Fin e.1) A instA.toAdd
      instA.toMul A.str (@toStructure A instA) hcomp (@instCompatibleToStructure A instA)
      e.2.1 e.2.2).mp (hmod e (Or.inr he))
  exact (@AddIdempSemiring.satisfiesEquation_iff_of_compatible (Fin n) A instA.toAdd instA.toMul
    (@toStructure A instA) A.str (@instCompatibleToStructure A instA) hcomp t₁ t₂).mp
    (@h A instA hE)

/-- Semantic completeness of `srAxioms` alone across all `ConstFreeSemiring`s in universe `u`. -/
theorem derives_srAxioms_iff {n : ℕ} {t₁ t₂ : addIdempSemiring.Term (Fin n)} :
    Derives (srAxioms : Set addIdempSemiring.FinEquation) t₁ t₂ ↔
      ∀ (T : Type u) [ConstFreeSemiring T], SatisfiesEquation T t₁ t₂ := by
  simpa using derives_srAxioms_union_iff.{u} (E := ∅) (t₁ := t₁) (t₂ := t₂)

/-- Semantic criterion for `srAxioms ∪ E` to form an equational basis for `S`. -/
theorem isBasisFor_srAxioms_union_of_models {S : Type*} [ConstFreeSemiring S]
    [addIdempSemiring.Structure S] [AddIdempSemiring.CompatibleAddIdempSemiring S]
    {E : Set addIdempSemiring.FinEquation} (hS : ∀ e ∈ E, SatisfiesEquation S e.2.1 e.2.2)
    (hmod : ∀ e ∈ finEqTheory addIdempSemiring S, ∀ (T : Type) [ConstFreeSemiring T],
      (∀ d ∈ E, SatisfiesEquation T d.2.1 d.2.2) → SatisfiesEquation T e.2.1 e.2.2) :
    IsBasisFor ((srAxioms : Set addIdempSemiring.FinEquation) ∪ E)
      (finEqTheory addIdempSemiring S) :=
  ⟨Set.union_subset srAxioms_subset_finEqTheory fun e he ↦ mem_finEqTheory_iff.mpr (hS e he),
   fun e he ↦ (derives_srAxioms_union_iff.{0}).mpr (hmod e he)⟩

/-- Semantic finite-basis criterion for a `ConstFreeSemiring` from a finite axiom set `F`. -/
theorem isFinitelyBased_of_finset_srModels {S : Type*} [ConstFreeSemiring S]
    [addIdempSemiring.Structure S] [AddIdempSemiring.CompatibleAddIdempSemiring S]
    (F : Finset addIdempSemiring.FinEquation) (hS : ∀ e ∈ F, SatisfiesEquation S e.2.1 e.2.2)
    (hmod : ∀ e ∈ finEqTheory addIdempSemiring S, ∀ (T : Type) [ConstFreeSemiring T],
      (∀ d ∈ F, SatisfiesEquation T d.2.1 d.2.2) → SatisfiesEquation T e.2.1 e.2.2) :
    IsFinitelyBased addIdempSemiring S := by
  classical
  refine ⟨srAxioms ∪ F, ?_⟩; rw [Finset.coe_union]
  exact isBasisFor_srAxioms_union_of_models (fun e he ↦ hS e (Finset.mem_coe.mp he))
    fun e he T _ hT ↦ hmod e he T fun d hd ↦ hT d (Finset.mem_coe.mpr hd)

/-- Every equation in `aiAxioms` is derivable from `srAxioms ∪ {x + x ≈ x}`, and conversely. -/
theorem derives_aiAxioms_iff_srAxioms_addIdemp {α : Type*} {t₁ t₂ : addIdempSemiring.Term α} :
    Derives (AddIdempSemiring.aiAxioms : Set addIdempSemiring.FinEquation) t₁ t₂ ↔
      Derives ((srAxioms : Set addIdempSemiring.FinEquation) ∪
        {⟨1, AddIdempSemiring.addTerm (.var 0) (.var 0), .var 0⟩}) t₁ t₂ := by
  let E : Set addIdempSemiring.FinEquation :=
    (srAxioms : Set addIdempSemiring.FinEquation) ∪
      {⟨1, AddIdempSemiring.addTerm (.var 0) (.var 0), .var 0⟩}
  have h1 : ∀ e ∈ (AddIdempSemiring.aiAxioms : Set addIdempSemiring.FinEquation),
      Derives E e.2.1 e.2.2 := fun e he ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp he) with ⟨ax, _, rfl⟩
    cases ax with
    | addAssoc => exact Derives.of_mem_self (Or.inl (mem_srAxioms_of_axiom .addAssoc))
    | addComm => exact Derives.of_mem_self (Or.inl (mem_srAxioms_of_axiom .addComm))
    | addIdemp => exact Derives.of_mem_self (Or.inr (Set.mem_singleton _))
    | mulAssoc => exact Derives.of_mem_self (Or.inl (mem_srAxioms_of_axiom .mulAssoc))
    | leftDistrib => exact Derives.of_mem_self (Or.inl (mem_srAxioms_of_axiom .leftDistrib))
    | rightDistrib => exact Derives.of_mem_self (Or.inl (mem_srAxioms_of_axiom .rightDistrib))
  have h2 : ∀ e ∈ E,
      Derives (AddIdempSemiring.aiAxioms : Set addIdempSemiring.FinEquation) e.2.1 e.2.2 := by
    rintro e (he | rfl)
    · rcases Finset.mem_image.mp (Finset.mem_coe.mp he) with ⟨ax, _, rfl⟩
      cases ax with
      | addAssoc =>
        exact Derives.of_mem_self (AddIdempSemiring.mem_aiAxioms_of_axiom .addAssoc)
      | addComm =>
        exact Derives.of_mem_self (AddIdempSemiring.mem_aiAxioms_of_axiom .addComm)
      | mulAssoc =>
        exact Derives.of_mem_self (AddIdempSemiring.mem_aiAxioms_of_axiom .mulAssoc)
      | leftDistrib =>
        exact Derives.of_mem_self (AddIdempSemiring.mem_aiAxioms_of_axiom .leftDistrib)
      | rightDistrib =>
        exact Derives.of_mem_self (AddIdempSemiring.mem_aiAxioms_of_axiom .rightDistrib)
    · exact Derives.of_mem_self (AddIdempSemiring.mem_aiAxioms_of_axiom .addIdemp)
  exact ⟨fun h ↦ h.cut h1, fun h ↦ h.cut h2⟩

end RelativeDerivability

/-! ### Semiring Ideals and Ideal Quotients -/

section SrIdealQuotient

/-- Equivalence relation collapsing a subset `J` to a single class and leaving elements outside
`J` as singletons. -/
def srIdealRel {S : Type u} (J : Set S) (a b : S) : Prop := a = b ∨ (a ∈ J ∧ b ∈ J)

theorem srIdealRel_def {S : Type u} (J : Set S) (a b : S) :
    srIdealRel J a b = (a = b ∨ (a ∈ J ∧ b ∈ J)) := (rfl)

@[simp, grind =] theorem srIdealRel_iff {S : Type u} (J : Set S) {a b : S} :
    srIdealRel J a b ↔ a = b ∨ (a ∈ J ∧ b ∈ J) := Iff.rfl

/-- A subset `J ⊆ S` is a *semiring ideal* (absorbing ideal) of a `ConstFreeSemiring` if it is
nonempty, closed under right addition by any element of `S` (`a ∈ J → a + b ∈ J`), and closed
under left and right multiplication by any element of `S`. -/
structure IsSemiringIdeal {S : Type*} [AddCommSemigroup S] [Mul S] (J : Set S) : Prop where
  /-- The subset `J` is nonempty. -/
  nonempty : J.Nonempty
  /-- Right additive absorption: `a ∈ J → a + b ∈ J`. -/
  add_mem_right : ∀ a ∈ J, ∀ b : S, a + b ∈ J
  /-- Left multiplicative absorption: `b ∈ J → a * b ∈ J`. -/
  mul_mem_left : ∀ a : S, ∀ b ∈ J, a * b ∈ J
  /-- Right multiplicative absorption: `a ∈ J → a * b ∈ J`. -/
  mul_mem_right : ∀ a ∈ J, ∀ b : S, a * b ∈ J

theorem isSemiringIdeal_def {S : Type*} [AddCommSemigroup S] [Mul S] (J : Set S) :
    IsSemiringIdeal J ↔ J.Nonempty ∧ (∀ a ∈ J, ∀ b : S, a + b ∈ J) ∧
      (∀ a : S, ∀ b ∈ J, a * b ∈ J) ∧ (∀ a ∈ J, ∀ b : S, a * b ∈ J) :=
  ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Left additive absorption of a semiring ideal: `b ∈ J → a + b ∈ J`. -/
theorem IsSemiringIdeal.add_mem_left {S : Type*} [AddCommSemigroup S] [Mul S] {J : Set S}
    (hJ : IsSemiringIdeal J) {a b : S} (hb : b ∈ J) : a + b ∈ J := by
  rw [add_comm]; exact hJ.add_mem_right b hb a

/-- Congruence on a `ConstFreeSemiring S` collapsing a semiring ideal `J` to a single class. -/
def srIdealCongruence {S : Type u} [ConstFreeSemiring S] {J : Set S} (hJ : IsSemiringIdeal J) :
    addIdempSemiring.Congruence S where
  r := srIdealRel J
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := fun h ↦ h.elim (fun h ↦ Or.inl h.symm) (fun ⟨ha, hb⟩ ↦ Or.inr ⟨hb, ha⟩)
      trans := fun h₁ h₂ ↦ by
        rcases h₁ with rfl | ⟨ha, hb⟩
        · exact h₂
        · rcases h₂ with rfl | ⟨_, hc⟩
          · exact Or.inr ⟨ha, hb⟩
          · exact Or.inr ⟨ha, hc⟩ }
  fun_equiv' := fun {_} f xs ys hxy ↦ by
    cases f with
    | add =>
      change srIdealRel J (xs 0 + xs 1) (ys 0 + ys 1)
      rcases hxy 0 with h0 | ⟨hx0, hy0⟩
      · rcases hxy 1 with h1 | ⟨hx1, hy1⟩
        · exact Or.inl (by rw [h0, h1])
        · exact Or.inr ⟨hJ.add_mem_left hx1, hJ.add_mem_left hy1⟩
      · exact Or.inr ⟨hJ.add_mem_right _ hx0 _, hJ.add_mem_right _ hy0 _⟩
    | mul =>
      change srIdealRel J (xs 0 * xs 1) (ys 0 * ys 1)
      rcases hxy 0 with h0 | ⟨hx0, hy0⟩
      · rcases hxy 1 with h1 | ⟨hx1, hy1⟩
        · exact Or.inl (by rw [h0, h1])
        · exact Or.inr ⟨hJ.mul_mem_left _ _ hx1, hJ.mul_mem_left _ _ hy1⟩
      · exact Or.inr ⟨hJ.mul_mem_right _ hx0 _, hJ.mul_mem_right _ hy0 _⟩

@[simp, grind =] theorem srIdealCongruence_rel {S : Type u} [ConstFreeSemiring S] {J : Set S}
    (hJ : IsSemiringIdeal J) {a b : S} : srIdealCongruence hJ a b ↔ srIdealRel J a b := Iff.rfl

/-- Ideal quotient `S / J` of a `ConstFreeSemiring S` by a semiring ideal `J`. -/
abbrev SrIdealQuotient {S : Type u} [ConstFreeSemiring S] {J : Set S} (hJ : IsSemiringIdeal J) :
    Type u :=
  (srIdealCongruence hJ).Quotient

/-- Every ideal quotient `SrIdealQuotient hJ` belongs to `srSemiringClass`. -/
theorem idealQuotient_mem_srSemiringClass {S : Type u} [ConstFreeSemiring S] {J : Set S}
    (hJ : IsSemiringIdeal J) :
    Bundled.of (c := addIdempSemiring.Structure) (SrIdealQuotient hJ) ∈ srSemiringClass.{u} :=
  (isEquationalVariety_iff_closed.mp
    (isEquationalVariety_modelsFinEquations (L := addIdempSemiring)
      (E := (srAxioms : Set addIdempSemiring.FinEquation)))).1
    ⟨srBundled S, srBundled_mem_srSemiringClass S,
      (srIdealCongruence hJ).quotMk, (srIdealCongruence hJ).quotMk_surjective⟩

/-- Canonical `ConstFreeSemiring` instance on `SrIdealQuotient hJ`. -/
@[expose, instance_reducible] def instConstFreeSemiringIdealQuotient {S : Type u}
    [ConstFreeSemiring S] {J : Set S} (hJ : IsSemiringIdeal J) :
    ConstFreeSemiring (SrIdealQuotient hJ) :=
  ofMemSrSemiringClass (idealQuotient_mem_srSemiringClass hJ)

/-- `toStructure` for `instConstFreeSemiringIdealQuotient hJ` coincides with the quotient
structure on `SrIdealQuotient hJ`. -/
theorem toStructure_srIdealQuotient_eq {S : Type u} [ConstFreeSemiring S] {J : Set S}
    (hJ : IsSemiringIdeal J) :
    @toStructure (SrIdealQuotient hJ) (instConstFreeSemiringIdealQuotient hJ) =
      (srIdealCongruence hJ).instStructureQuotient :=
  toStructure_ofMemSrSemiringClass (idealQuotient_mem_srSemiringClass hJ)

/-- Two elements of `S` have equal images in `SrIdealQuotient hJ` iff they are equal or both lie in
`J`. -/
theorem srIdealQuotMk_eq_iff {S : Type u} [ConstFreeSemiring S] {J : Set S} (hJ : IsSemiringIdeal J)
    {a b : S} :
    (srIdealCongruence hJ).quotMk a = (srIdealCongruence hJ).quotMk b ↔ a = b ∨ (a ∈ J ∧ b ∈ J) :=
  (srIdealCongruence hJ).quotMk_eq_iff

end SrIdealQuotient

/-! ### Positive Multiples `posMul` and `posMulTerm` -/

section PosMul

/-- Positive multiple `(n + 1) • x = x + ⋯ + x` (`n + 1` summands) in any `[Add S]`. -/
@[expose] def posMul {S : Type*} [Add S] (x : S) : ℕ → S
  | 0 => x
  | n + 1 => posMul x n + x

theorem posMul_def {S : Type*} [Add S] (x : S) :
    posMul x = fun n ↦ match n with | 0 => x | n + 1 => posMul x n + x := by ext (_ | _) <;> rfl

@[simp, grind =] theorem posMul_zero {S : Type*} [Add S] (x : S) : posMul x 0 = x := rfl

@[simp, grind =] theorem posMul_succ {S : Type*} [Add S] (x : S) (n : ℕ) :
    posMul x (n + 1) = posMul x n + x := rfl

@[simp] theorem posMul_eq_self {S : Type*} [AddIdempSemiring S] (x : S) (n : ℕ) :
    posMul x n = x := by
  induction n with | zero => rfl | succ _ ih => rw [posMul_succ, ih, AddIdempSemiring.add_self]

/-- Positive multiple term `posMulTerm t n` representing `(n + 1) * t`. -/
@[expose] def posMulTerm {α : Type*} (t : addIdempSemiring.Term α) :
    ℕ → addIdempSemiring.Term α
  | 0 => t
  | n + 1 => AddIdempSemiring.addTerm (posMulTerm t n) t

theorem posMulTerm_def {α : Type*} (t : addIdempSemiring.Term α) :
    posMulTerm t = fun n ↦ match n with
      | 0 => t | n + 1 => AddIdempSemiring.addTerm (posMulTerm t n) t := by ext (_ | _) <;> rfl

@[simp, grind =] theorem posMulTerm_zero {α : Type*} (t : addIdempSemiring.Term α) :
    posMulTerm t 0 = t := rfl

@[simp, grind =] theorem posMulTerm_succ {α : Type*} (t : addIdempSemiring.Term α) (n : ℕ) :
    posMulTerm t (n + 1) = AddIdempSemiring.addTerm (posMulTerm t n) t := rfl

@[simp, grind =] theorem realize_posMulTerm {T α : Type*} [Add T] [Mul T]
    [addIdempSemiring.Structure T] [AddIdempSemiring.CompatibleAddIdempSemiring T]
    (t : addIdempSemiring.Term α) (n : ℕ) (v : α → T) :
    (posMulTerm t n).realize v = posMul (t.realize v) n := by
  induction n with | zero => rfl | succ _ ih => simp [ih]

@[simp, grind =] theorem subst_posMulTerm {α β : Type*} (t : addIdempSemiring.Term α) (n : ℕ)
    (σ : α → addIdempSemiring.Term β) :
    (posMulTerm t n).subst σ = posMulTerm (t.subst σ) n := by
  induction n with | zero => rfl | succ _ ih => simp [ih]

@[simp, grind =] theorem relabel_posMulTerm {α β : Type*} (t : addIdempSemiring.Term α) (n : ℕ)
    (g : α → β) : (posMulTerm t n).relabel g = posMulTerm (t.relabel g) n := by
  induction n with | zero => rfl | succ _ ih => simp [ih]

@[simp, grind =] theorem varFinset_posMulTerm {α : Type*} [DecidableEq α]
    (t : addIdempSemiring.Term α) (n : ℕ) : (posMulTerm t n).varFinset = t.varFinset := by
  induction n with | zero => rfl | succ _ ih => simp [ih]

@[simp, grind =] theorem reverse_posMulTerm {α : Type*} (t : addIdempSemiring.Term α) (n : ℕ) :
    (posMulTerm t n).reverse = posMulTerm t.reverse n := by
  induction n with | zero => rfl | succ _ ih => simp [ih]

end PosMul

/-! ### Multiplicative-Opposite Duality (`lem:opposite`) -/

section OppositeDuality

/-- Realizing `t.reverse` in `Sᵐᵒᵖ` equals `MulOpposite.op` of realizing `t` in `S`. -/
theorem realize_reverse_srMulOpposite {S α : Type*} [ConstFreeSemiring S]
    (t : addIdempSemiring.Term α) (v : α → S) :
    t.reverse.realize (MulOpposite.op ∘ v) = MulOpposite.op (t.realize v) := by
  induction t using AddIdempSemiring.term_ind with
  | var _ => rfl | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp [ih₁, ih₂, ← MulOpposite.op_mul]

/-- `Sᵐᵒᵖ` satisfies `t₁ ≈ t₂` if and only if `S` satisfies `t₁.reverse ≈ t₂.reverse`. -/
theorem satisfiesEquation_srMulOpposite_iff {S α : Type*} [ConstFreeSemiring S]
    (t₁ t₂ : addIdempSemiring.Term α) :
    SatisfiesEquation Sᵐᵒᵖ t₁ t₂ ↔ SatisfiesEquation S t₁.reverse t₂.reverse := by
  refine ⟨fun h v ↦ MulOpposite.op_injective ?_, fun h v ↦ ?_⟩
  · simpa only [← realize_reverse_srMulOpposite, Term.reverse_reverse] using h (MulOpposite.op ∘ v)
  · have hv : v = MulOpposite.op ∘ (MulOpposite.unop ∘ v) := rfl
    rw [hv, ← Term.reverse_reverse t₁, ← Term.reverse_reverse t₂,
      realize_reverse_srMulOpposite, realize_reverse_srMulOpposite]
    exact congrArg MulOpposite.op (h (MulOpposite.unop ∘ v))

theorem mem_finEqTheory_srMulOpposite_iff {S : Type*} [ConstFreeSemiring S]
    {e : addIdempSemiring.FinEquation} :
    e ∈ finEqTheory addIdempSemiring Sᵐᵒᵖ ↔
      AddIdempSemiring.reverseFinEq e ∈ finEqTheory addIdempSemiring S :=
  satisfiesEquation_srMulOpposite_iff e.2.1 e.2.2

theorem finEqTheory_srMulOpposite_eq_image_reverseFinEq (S : Type*) [ConstFreeSemiring S] :
    finEqTheory addIdempSemiring Sᵐᵒᵖ =
      AddIdempSemiring.reverseFinEq '' finEqTheory addIdempSemiring S := by
  ext e; simp only [mem_finEqTheory_srMulOpposite_iff, Set.mem_image]
  exact ⟨fun h ↦ ⟨AddIdempSemiring.reverseFinEq e, h, AddIdempSemiring.reverseFinEq_involutive e⟩,
    fun ⟨_, hd, hde⟩ ↦ by rw [← hde, AddIdempSemiring.reverseFinEq_involutive]; exact hd⟩

/-- `E` is an equational basis for `Sᵐᵒᵖ` iff `reverseFinEq '' E` is a basis for `S`. -/
theorem isBasisFor_mulOpposite_iff {S : Type*} [ConstFreeSemiring S]
    {E : Set addIdempSemiring.FinEquation} :
    IsBasisFor E (finEqTheory addIdempSemiring Sᵐᵒᵖ) ↔
      IsBasisFor (AddIdempSemiring.reverseFinEq '' E) (finEqTheory addIdempSemiring S) := by
  rw [finEqTheory_srMulOpposite_eq_image_reverseFinEq]
  have himg : ∀ A : Set addIdempSemiring.FinEquation,
      AddIdempSemiring.reverseFinEq '' (AddIdempSemiring.reverseFinEq '' A) = A := fun A ↦ by
    ext e
    exact ⟨by rintro ⟨d, ⟨f, hf, rfl⟩, rfl⟩
              simpa [AddIdempSemiring.reverseFinEq_involutive] using hf,
      fun he ↦ ⟨AddIdempSemiring.reverseFinEq e, ⟨e, he, rfl⟩,
        AddIdempSemiring.reverseFinEq_involutive e⟩⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [himg] using AddIdempSemiring.isBasisFor_image_reverseFinEq h
  · simpa only [himg] using AddIdempSemiring.isBasisFor_image_reverseFinEq h

/-- Theory inclusion `Id(S) ⊆ Id(T)` is invariant under taking multiplicative opposites. -/
theorem finEqTheory_subset_mulOpposite_iff {S T : Type*} [ConstFreeSemiring S]
    [ConstFreeSemiring T] :
    finEqTheory addIdempSemiring S ⊆ finEqTheory addIdempSemiring T ↔
      finEqTheory addIdempSemiring Sᵐᵒᵖ ⊆ finEqTheory addIdempSemiring Tᵐᵒᵖ := by
  rw [finEqTheory_srMulOpposite_eq_image_reverseFinEq,
    finEqTheory_srMulOpposite_eq_image_reverseFinEq]
  refine ⟨Set.image_mono, fun h e he ↦ ?_⟩
  have he' := h (Set.mem_image_of_mem AddIdempSemiring.reverseFinEq he)
  rcases he' with ⟨d, hd, hde⟩
  have hdd : d = e := by
    have := congrArg AddIdempSemiring.reverseFinEq hde
    simpa only [AddIdempSemiring.reverseFinEq_involutive] using this
  exact hdd ▸ hd

/-- Variety inclusion `V(S) ⊆ V(T)` is invariant under taking multiplicative opposites. -/
theorem srVariety_subset_mulOpposite_iff {S T : Type u} [ConstFreeSemiring S]
    [ConstFreeSemiring T] :
    srVariety S ⊆ srVariety T ↔ srVariety Sᵐᵒᵖ ⊆ srVariety Tᵐᵒᵖ := by
  have hiff : ∀ (A B : Type u) [ConstFreeSemiring A] [ConstFreeSemiring B],
      srVariety A ⊆ srVariety B ↔ finEqTheory addIdempSemiring B ⊆ finEqTheory addIdempSemiring A :=
    fun A B _ _ ↦ by
      refine ⟨fun h e he ↦
          (mem_srVariety_iff.mp (h (subset_classHSP _ (Set.mem_singleton _)))) e he,
        fun h X hX ↦ mem_srVariety_iff.mpr fun e he ↦ mem_srVariety_iff.mp hX e (h he)⟩
  rw [hiff, hiff, finEqTheory_subset_mulOpposite_iff]

private def mulOppositeMulOppositeEquiv (S : Type u) [ConstFreeSemiring S] :
    Sᵐᵒᵖᵐᵒᵖ ≃[addIdempSemiring] S :=
  ⟨⟨fun x ↦ x.unop.unop, fun y ↦ .op (.op y), fun _ ↦ rfl, fun _ ↦ rfl⟩,
   fun f _ ↦ by cases f <;> rfl, fun r _ ↦ r.elim⟩

private lemma isFinitelyBased_mulOpposite_of_isFinitelyBased {S : Type u} [ConstFreeSemiring S]
    (h : IsFinitelyBased addIdempSemiring S) : IsFinitelyBased addIdempSemiring Sᵐᵒᵖ := by
  classical rcases h with ⟨F, hF⟩
  exact ⟨F.image AddIdempSemiring.reverseFinEq, by
    rw [Finset.coe_image, finEqTheory_srMulOpposite_eq_image_reverseFinEq]
    exact AddIdempSemiring.isBasisFor_image_reverseFinEq hF⟩

/-- `Sᵐᵒᵖ` is finitely based if and only if `S` is finitely based. -/
@[simp] theorem isFinitelyBased_srMulOpposite_iff {S : Type u} [ConstFreeSemiring S] :
    IsFinitelyBased addIdempSemiring Sᵐᵒᵖ ↔ IsFinitelyBased addIdempSemiring S :=
  ⟨fun h ↦ (mulOppositeMulOppositeEquiv S).isFinitelyBased_iff.mp
    (isFinitelyBased_mulOpposite_of_isFinitelyBased h),
   isFinitelyBased_mulOpposite_of_isFinitelyBased⟩

/-- Finite basability of `ConstFreeSemiring.srVariety S` is invariant under multiplicative
opposite. -/
theorem isFinitelyBasedClass_srVariety_mulOpposite_iff (S : Type u) [ConstFreeSemiring S] :
    IsFinitelyBasedClass (srVariety Sᵐᵒᵖ) ↔ IsFinitelyBasedClass (srVariety S) := by
  rw [← isFinitelyBased_iff_isFinitelyBasedClass_srVariety,
    ← isFinitelyBased_iff_isFinitelyBasedClass_srVariety, isFinitelyBased_srMulOpposite_iff]

/-- Every free algebra `FreeAlgebra (srVariety S) α` inherits a compatible `ConstFreeSemiring`. -/
instance instConstFreeSemiringFreeAlgebraVariety (S : Type u) [ConstFreeSemiring S]
    (α : Type*) : ConstFreeSemiring (FreeAlgebra (srVariety S) α) :=
  constFreeSemiringOfModels _ fun e he ↦
    FreeAlgebra.satisfiesEquation_of_equationalCongruence α fun _ hA ↦
      mem_modelsFinEquations_iff.mp (srSemiringClass_def ▸ srVariety_subset_srSemiringClass S hA) e
        (Finset.mem_coe.mpr he)

private lemma compatible_freeAlgebraVariety (S : Type u) [ConstFreeSemiring S] (α : Type*) :
    @AddIdempSemiring.CompatibleAddIdempSemiring (FreeAlgebra (srVariety S) α)
      (instConstFreeSemiringFreeAlgebraVariety S α).toAdd
      (instConstFreeSemiringFreeAlgebraVariety S α).toMul
      (FreeAlgebra.instStructureFreeAlgebra (srVariety S) α) :=
  compatible_constFreeSemiringOfModels _ _

private lemma equationalCongruence_variety_iff {S : Type u} [ConstFreeSemiring S] {α : Type*}
    {t₁ t₂ : addIdempSemiring.Term α} :
    equationalCongruence (srVariety S) α t₁ t₂ ↔ SatisfiesEquation S t₁ t₂ := by
  refine ⟨fun h ↦ h (srBundled S) (subset_classHSP _ (Set.mem_singleton _)), fun h A hA ↦ ?_⟩
  rw [srVariety_def, ← modelsFinEquations_finEquationalTheory_eq_classHSP] at hA
  exact satisfiesEquation_of_finEquationalTheory
    (fun e he ↦ mem_modelsFinEquations_iff.mp hA e he)
    (equationalCongruence_rel.mpr fun B hB ↦ by
      rcases Set.mem_singleton_iff.mp hB with rfl; exact h)

private lemma equationalCongruence_variety_mulOpposite_iff {S : Type u} [ConstFreeSemiring S]
    {α : Type*} {t₁ t₂ : addIdempSemiring.Term α} :
    equationalCongruence (srVariety Sᵐᵒᵖ) α t₁ t₂ ↔
      equationalCongruence (srVariety S) α t₁.reverse t₂.reverse := by
  rw [equationalCongruence_variety_iff, equationalCongruence_variety_iff,
    satisfiesEquation_srMulOpposite_iff]

private lemma freeAlgebra_satisfies_mulOpposite {S : Type u} [ConstFreeSemiring S] {α : Type*}
    {t₁ t₂ : addIdempSemiring.Term α}
    (h : equationalCongruence (srVariety Sᵐᵒᵖ) α t₁ t₂) :
    SatisfiesEquation (FreeAlgebra (srVariety S) α)ᵐᵒᵖ t₁ t₂ := by
  have hr : SatisfiesEquation (FreeAlgebra (srVariety S) α) t₁.reverse t₂.reverse :=
    FreeAlgebra.satisfiesEquation_of_equationalCongruence α
      (equationalCongruence_variety_mulOpposite_iff.mp h)
  have hr' : @SatisfiesEquation _ (FreeAlgebra (srVariety S) α)
      (@toStructure _ (instConstFreeSemiringFreeAlgebraVariety S α)) _
      t₁.reverse t₂.reverse :=
    (@AddIdempSemiring.satisfiesEquation_iff_of_compatible α (FreeAlgebra (srVariety S) α)
      (instConstFreeSemiringFreeAlgebraVariety S α).toAdd
      (instConstFreeSemiringFreeAlgebraVariety S α).toMul
      (FreeAlgebra.instStructureFreeAlgebra (srVariety S) α)
      (@toStructure _ (instConstFreeSemiringFreeAlgebraVariety S α))
      (compatible_freeAlgebraVariety S α) (@instCompatibleToStructure _ _)
      t₁.reverse t₂.reverse).mp hr
  exact (satisfiesEquation_srMulOpposite_iff t₁ t₂).mpr hr'

private lemma freeAlgebra_mulOpposite_satisfies {S : Type u} [ConstFreeSemiring S] {α : Type*}
    {t₁ t₂ : addIdempSemiring.Term α}
    (h : equationalCongruence (srVariety S) α t₁ t₂) :
    SatisfiesEquation (FreeAlgebra (srVariety Sᵐᵒᵖ) α)ᵐᵒᵖ t₁ t₂ := by
  have hr : equationalCongruence (srVariety Sᵐᵒᵖ) α t₁.reverse t₂.reverse :=
    equationalCongruence_variety_mulOpposite_iff.mpr (by simpa using h)
  have h1 : SatisfiesEquation (FreeAlgebra (srVariety Sᵐᵒᵖ) α) t₁.reverse t₂.reverse :=
    FreeAlgebra.satisfiesEquation_of_equationalCongruence α hr
  have h2 : @SatisfiesEquation _ (FreeAlgebra (srVariety Sᵐᵒᵖ) α)
      (@toStructure _ (instConstFreeSemiringFreeAlgebraVariety Sᵐᵒᵖ α)) _
      t₁.reverse t₂.reverse :=
    (@AddIdempSemiring.satisfiesEquation_iff_of_compatible α (FreeAlgebra (srVariety Sᵐᵒᵖ) α)
      (instConstFreeSemiringFreeAlgebraVariety Sᵐᵒᵖ α).toAdd
      (instConstFreeSemiringFreeAlgebraVariety Sᵐᵒᵖ α).toMul
      (FreeAlgebra.instStructureFreeAlgebra (srVariety Sᵐᵒᵖ) α)
      (@toStructure _ (instConstFreeSemiringFreeAlgebraVariety Sᵐᵒᵖ α))
      (compatible_freeAlgebraVariety Sᵐᵒᵖ α) (@instCompatibleToStructure _ _)
      t₁.reverse t₂.reverse).mp h1
  exact (satisfiesEquation_srMulOpposite_iff t₁ t₂).mpr h2

private def unopLiftHom {A B : Type*} [ConstFreeSemiring A] [ConstFreeSemiring B]
    [addIdempSemiring.Structure A] [addIdempSemiring.Structure B]
    (hcA : @AddIdempSemiring.CompatibleAddIdempSemiring A _ _ ‹addIdempSemiring.Structure A›)
    (hcB : @AddIdempSemiring.CompatibleAddIdempSemiring B _ _ ‹addIdempSemiring.Structure B›)
    (f : A →[addIdempSemiring] Bᵐᵒᵖ) : Aᵐᵒᵖ →[addIdempSemiring] B where
  toFun x := (f x.unop).unop
  map_fun' g xs := by
    cases g with
    | add =>
      change (f (xs 0 + xs 1).unop).unop =
        Structure.funMap addIdempAddFunc (fun i ↦ (f (xs i).unop).unop)
      have ha : (xs 0).unop + (xs 1).unop =
          Structure.funMap addIdempAddFunc ![(xs 0).unop, (xs 1).unop] :=
        (hcA.funMap_add ![(xs 0).unop, (xs 1).unop]).symm
      rw [MulOpposite.unop_add, hcB.funMap_add, ha, f.map_fun addIdempAddFunc]
      rw [(instCompatibleToStructure (S := Bᵐᵒᵖ)).funMap_add]
      rfl
    | mul =>
      change (f (xs 0 * xs 1).unop).unop =
        Structure.funMap addIdempMulFunc (fun i ↦ (f (xs i).unop).unop)
      have hm : (xs 1).unop * (xs 0).unop =
          Structure.funMap addIdempMulFunc ![(xs 1).unop, (xs 0).unop] :=
        (hcA.funMap_mul ![(xs 1).unop, (xs 0).unop]).symm
      rw [MulOpposite.unop_mul, hcB.funMap_mul, hm, f.map_fun addIdempMulFunc]
      rw [(instCompatibleToStructure (S := Bᵐᵒᵖ)).funMap_mul]
      rfl
  map_rel' r _ := r.elim

/-- Canonical `addIdempSemiring`-isomorphism
`FreeAlgebra (srVariety Sᵐᵒᵖ) α ≃[addIdempSemiring] (FreeAlgebra (srVariety S) α)ᵐᵒᵖ` preserving
generators `iot _ _ a ↦ op (iot _ _ a)`. -/
def mulOppositeFreeAlgebraEquiv (S : Type u) [ConstFreeSemiring S] (α : Type*) :
    FreeAlgebra (srVariety Sᵐᵒᵖ) α ≃[addIdempSemiring] (FreeAlgebra (srVariety S) α)ᵐᵒᵖ :=
  let φ : FreeAlgebra (srVariety Sᵐᵒᵖ) α →[addIdempSemiring] (FreeAlgebra (srVariety S) α)ᵐᵒᵖ :=
    FreeAlgebra.lift (fun _ _ h ↦ freeAlgebra_satisfies_mulOpposite h)
      (fun a ↦ MulOpposite.op (FreeAlgebra.iot (srVariety S) α a))
  let ψ₀ : FreeAlgebra (srVariety S) α →[addIdempSemiring] (FreeAlgebra (srVariety Sᵐᵒᵖ) α)ᵐᵒᵖ :=
    FreeAlgebra.lift (fun _ _ h ↦ freeAlgebra_mulOpposite_satisfies h)
      (fun a ↦ MulOpposite.op (FreeAlgebra.iot (srVariety Sᵐᵒᵖ) α a))
  let ψ : (FreeAlgebra (srVariety S) α)ᵐᵒᵖ →[addIdempSemiring] FreeAlgebra (srVariety Sᵐᵒᵖ) α :=
    unopLiftHom (compatible_freeAlgebraVariety S α) (compatible_freeAlgebraVariety Sᵐᵒᵖ α) ψ₀
  let φ' : (FreeAlgebra (srVariety Sᵐᵒᵖ) α)ᵐᵒᵖ →[addIdempSemiring] FreeAlgebra (srVariety S) α :=
    unopLiftHom (compatible_freeAlgebraVariety Sᵐᵒᵖ α) (compatible_freeAlgebraVariety S α) φ
  { toFun := φ
    invFun := ψ
    left_inv x := by
      have hcomp : ψ.comp φ = Hom.id addIdempSemiring (FreeAlgebra (srVariety Sᵐᵒᵖ) α) :=
        FreeAlgebra.hom_ext fun a ↦ by
          change (ψ₀ (φ (FreeAlgebra.iot (srVariety Sᵐᵒᵖ) α a)).unop).unop =
            FreeAlgebra.iot (srVariety Sᵐᵒᵖ) α a
          simp [φ, ψ₀]
      exact DFunLike.congr_fun hcomp x
    right_inv y := by
      rcases y with ⟨z⟩
      have hcomp : φ'.comp ψ₀ = Hom.id addIdempSemiring (FreeAlgebra (srVariety S) α) :=
        FreeAlgebra.hom_ext fun a ↦ by
          change (φ (ψ₀ (FreeAlgebra.iot (srVariety S) α a)).unop).unop =
            FreeAlgebra.iot (srVariety S) α a
          simp [φ, ψ₀]
      exact congrArg MulOpposite.op (DFunLike.congr_fun hcomp z)
    map_fun' := φ.map_fun'
    map_rel' r _ := by cases r }

@[simp] theorem mulOppositeFreeAlgebraEquiv_iot (S : Type u) [ConstFreeSemiring S] (α : Type*)
    (a : α) :
    mulOppositeFreeAlgebraEquiv S α (FreeAlgebra.iot (srVariety Sᵐᵒᵖ) α a) =
      MulOpposite.op (FreeAlgebra.iot (srVariety S) α a) :=
  FreeAlgebra.lift_iot (fun _ _ h ↦ freeAlgebra_satisfies_mulOpposite h)
    (fun a ↦ MulOpposite.op (FreeAlgebra.iot (srVariety S) α a)) a

end OppositeDuality

end ConstFreeSemiring

/-! ### Word-Absorption and Temporary-Term Lemmas (`lem:mutual`, `lem:temporary`) -/

namespace AddIdempSemiring

section MutualAbsorption

private lemma derives_aiAxioms_of_derives_srAddIdemp {α : Type*}
    {E : Set addIdempSemiring.FinEquation}
    (hsr : ((ConstFreeSemiring.srAxioms : Set addIdempSemiring.FinEquation) ∪
      {⟨1, addTerm (.var 0) (.var 0), .var 0⟩}) ⊆ E)
    {t₁ t₂ : addIdempSemiring.Term α}
    (h : Derives (aiAxioms : Set addIdempSemiring.FinEquation) t₁ t₂) :
    Derives E t₁ t₂ :=
  (ConstFreeSemiring.derives_aiAxioms_iff_srAxioms_addIdemp.mp h).mono hsr

private lemma derives_addAssoc_step {E : Set addIdempSemiring.FinEquation}
    (h : Derives E AiEquationalAxiom.addAssoc.toFinEquation.2.1
      AiEquationalAxiom.addAssoc.toFinEquation.2.2) {α : Type*}
    (a b c : addIdempSemiring.Term α) :
    Derives E (addTerm (addTerm a b) c) (addTerm a (addTerm b c)) := by
  have hd : Derives E
      ((addTerm (addTerm (.var 0) (.var 1)) (.var 2)).subst ![a, b, c])
      ((addTerm (.var 0) (addTerm (.var 1) (.var 2))).subst ![a, b, c]) :=
    h.subst ![a, b, c]
  simpa using hd

private lemma derives_addComm_step {E : Set addIdempSemiring.FinEquation}
    (h : Derives E AiEquationalAxiom.addComm.toFinEquation.2.1
      AiEquationalAxiom.addComm.toFinEquation.2.2) {α : Type*}
    (a b : addIdempSemiring.Term α) :
    Derives E (addTerm a b) (addTerm b a) := by
  have hd : Derives E
      ((addTerm (.var 0) (.var 1)).subst ![a, b])
      ((addTerm (.var 1) (.var 0)).subst ![a, b]) :=
    h.subst ![a, b]
  simpa using hd

private lemma derives_addIdemp_step {E : Set addIdempSemiring.FinEquation}
    (h : Derives E AiEquationalAxiom.addIdemp.toFinEquation.2.1
      AiEquationalAxiom.addIdemp.toFinEquation.2.2) {α : Type*}
    (a : addIdempSemiring.Term α) :
    Derives E (addTerm a a) a := by
  have hd : Derives E ((addTerm (.var 0) (.var 0)).subst ![a]) ((Term.var 0).subst ![a]) :=
    h.subst ![a]
  simpa using hd

private lemma derives_addTerm_listSum {E : Set addIdempSemiring.FinEquation} {α : Type*}
    (hai : ∀ e ∈ (aiAxioms : Set addIdempSemiring.FinEquation), Derives E e.2.1 e.2.2)
    (q : addIdempSemiring.Term α) :
    ∀ (l : List (addIdempSemiring.Term α)) (hl : l ≠ []),
      (∀ t ∈ l, Derives E (addTerm q t) q) → Derives E (addTerm q (termListSum l hl)) q
  | [], hl, _ => (hl rfl).elim
  | [t], _, ht => ht t (by simp)
  | t₁ :: t₂ :: ts, hl, ht => by
    have ih := derives_addTerm_listSum hai q (t₂ :: ts) (List.cons_ne_nil t₂ ts)
      fun t htmem ↦ ht t (List.mem_cons_of_mem t₁ htmem)
    have ht1 : Derives E (addTerm q t₁) q := ht t₁ List.mem_cons_self
    have hassoc : Derives E (addTerm (addTerm q t₁)
        (termListSum (t₂ :: ts) (List.cons_ne_nil t₂ ts)))
        (addTerm q (addTerm t₁ (termListSum (t₂ :: ts) (List.cons_ne_nil t₂ ts)))) :=
      derives_addAssoc_step (hai _ (mem_aiAxioms_of_axiom .addAssoc))
        q t₁ (termListSum (t₂ :: ts) (List.cons_ne_nil t₂ ts))
    have hdef : termListSum (t₁ :: t₂ :: ts) hl =
        addTerm t₁ (termListSum (t₂ :: ts) (List.cons_ne_nil t₂ ts)) := rfl
    rw [hdef]
    exact hassoc.symm.trans ((derives_addTerm ht1 (Derives.refl _)).trans ih)

private lemma wordSupport_termListSum_toTerm {n : ℕ} (ws : List (FreeSemigroup (Fin n)))
    (hws : ws ≠ []) :
    (termListSum (ws.map FreeSemigroup.toTerm) (by simpa using hws)).wordSupport = ws.toFinset := by
  induction ws with
  | nil => exact (hws rfl).elim
  | cons a ws ih =>
    cases ws with
    | nil =>
      change a.toTerm.wordSupport = ({a} : Finset _)
      rw [Term.wordSupport_toTerm]
    | cons b ws' =>
      change (addTerm a.toTerm (termListSum ((b :: ws').map FreeSemigroup.toTerm)
        (by simp))).wordSupport = (a :: b :: ws').toFinset
      rw [Term.wordSupport_addTerm, Term.wordSupport_toTerm, ih (List.cons_ne_nil b ws')]
      ext
      simp
      tauto

private lemma isBasisFor_of_absorb_core {S : Type*} [AddIdempSemiring S]
    [addIdempSemiring.Structure S] [CompatibleAddIdempSemiring S]
    {E : Set addIdempSemiring.FinEquation}
    (hai : ∀ e ∈ (aiAxioms : Set addIdempSemiring.FinEquation), Derives E e.2.1 e.2.2)
    (hE : E ⊆ finEqTheory addIdempSemiring S)
    (habs : ∀ {n : ℕ} (p : addIdempSemiring.Term (Fin n)) (w : FreeSemigroup (Fin n)),
      SatisfiesEquation S (addTerm p w.toTerm) p → Derives E (addTerm p w.toTerm) p) :
    IsBasisFor E (finEqTheory addIdempSemiring S) := by
  classical
  refine ⟨hE, fun e he ↦ ?_⟩
  rcases e with ⟨n, P, Q⟩
  have hPQ : SatisfiesEquation S P Q := mem_finEqTheory_iff.mp he
  have hcomm : ∀ x y : addIdempSemiring.Term (Fin n), Derives E (addTerm x y) (addTerm y x) :=
    fun x y ↦ derives_addComm_step (hai _ (mem_aiAxioms_of_axiom .addComm)) x y
  have habsorb_pair : ∀ A B : addIdempSemiring.Term (Fin n),
      SatisfiesEquation S A B → Derives E (addTerm B A) B := fun A B hAB ↦ by
    let l : List (addIdempSemiring.Term (Fin n)) := A.wordSupport.toList.map FreeSemigroup.toTerm
    have hws : A.wordSupport.toList ≠ [] := by
      rcases A.wordSupport_nonempty with ⟨w, hw⟩
      exact List.ne_nil_of_mem (Finset.mem_toList.mpr hw)
    have hl : l ≠ [] := by simpa [l] using hws
    let A' := termListSum l hl
    have hsupp : A'.wordSupport = A.wordSupport := by
      change (termListSum (A.wordSupport.toList.map FreeSemigroup.toTerm)
        (by simpa using hws)).wordSupport = A.wordSupport
      rw [wordSupport_termListSum_toTerm A.wordSupport.toList hws]
      ext
      simp
    have hAA' : Derives E A A' := (derives_aiAxioms_of_wordSupport_eq hsupp.symm).cut hai
    have hsum : Derives E (addTerm B A') B := by
      refine derives_addTerm_listSum hai B l hl fun t ht ↦ ?_
      rcases List.mem_map.mp ht with ⟨w, hw, rfl⟩
      have hwS : SatisfiesEquation S (addTerm B w.toTerm) B := fun v ↦ by
        have h1 := ((satisfiesEquation_iff_forall_wordSupport_absorb A B).mp hAB).1 w
          (Finset.mem_toList.mp hw) v
        rw [realize_addTerm] at h1
        rw [realize_addTerm, add_comm]
        exact h1
      exact habs B w hwS
    exact (derives_addTerm (Derives.refl B) hAA').trans hsum
  have h1 : Derives E (addTerm Q P) Q := habsorb_pair P Q hPQ
  have h2 : Derives E (addTerm P Q) P := habsorb_pair Q P hPQ.symm
  exact h2.symm.trans ((hcomm Q P).symm.trans h1)

/-- **Mutual absorption equational-basis criterion** (`lem:mutual`): if `aiAxioms ⊆ E ⊆ Id(S)` and
every single-word absorption `p + w ≈ p` satisfied by `S` is derivable from `E`, then `E` is an
equational basis for `S`. -/
theorem isBasisFor_of_absorb {S : Type*} [AddIdempSemiring S] [addIdempSemiring.Structure S]
    [CompatibleAddIdempSemiring S] {E : Set addIdempSemiring.FinEquation}
    (hai : (aiAxioms : Set addIdempSemiring.FinEquation) ⊆ E)
    (hE : E ⊆ finEqTheory addIdempSemiring S)
    (habs : ∀ {n : ℕ} (p : addIdempSemiring.Term (Fin n)) (w : FreeSemigroup (Fin n)),
      SatisfiesEquation S (addTerm p w.toTerm) p → Derives E (addTerm p w.toTerm) p) :
    IsBasisFor E (finEqTheory addIdempSemiring S) :=
  isBasisFor_of_absorb_core (fun _ he ↦ Derives.of_mem_self (hai he)) hE habs

/-- Variant of `isBasisFor_of_absorb` using `srAxioms ∪ {x + x ≈ x}` in place of `aiAxioms`. -/
theorem isBasisFor_of_absorb_sr {S : Type*} [AddIdempSemiring S] [addIdempSemiring.Structure S]
    [CompatibleAddIdempSemiring S] {E : Set addIdempSemiring.FinEquation}
    (hsr : ((ConstFreeSemiring.srAxioms : Set addIdempSemiring.FinEquation) ∪
      {⟨1, addTerm (.var 0) (.var 0), .var 0⟩}) ⊆ E)
    (hE : E ⊆ finEqTheory addIdempSemiring S)
    (habs : ∀ {n : ℕ} (p : addIdempSemiring.Term (Fin n)) (w : FreeSemigroup (Fin n)),
      SatisfiesEquation S (addTerm p w.toTerm) p → Derives E (addTerm p w.toTerm) p) :
    IsBasisFor E (finEqTheory addIdempSemiring S) :=
  isBasisFor_of_absorb_core (fun _ he ↦ derives_aiAxioms_of_derives_srAddIdemp hsr
    (Derives.of_mem_self he)) hE habs

/-- Polynomial-sum variant of `isBasisFor_of_absorb` quantified over nonempty
`P : Finset (FreeSemigroup (Fin n))`. -/
theorem isBasisFor_of_absorb_finset {S : Type*} [AddIdempSemiring S]
    [addIdempSemiring.Structure S] [CompatibleAddIdempSemiring S]
    {E : Set addIdempSemiring.FinEquation}
    (hai : (aiAxioms : Set addIdempSemiring.FinEquation) ⊆ E)
    (hE : E ⊆ finEqTheory addIdempSemiring S)
    (habs : ∀ {n : ℕ} (P : Finset (FreeSemigroup (Fin n))) (hP : P.Nonempty)
      (w : FreeSemigroup (Fin n)),
      let p : addIdempSemiring.Term (Fin n) :=
        termListSum (P.toList.map FreeSemigroup.toTerm)
          (by rcases hP with ⟨u, hu⟩
              exact List.ne_nil_of_mem (List.mem_map.mpr ⟨u, Finset.mem_toList.mpr hu, rfl⟩))
      SatisfiesEquation S (addTerm p w.toTerm) p → Derives E (addTerm p w.toTerm) p) :
    IsBasisFor E (finEqTheory addIdempSemiring S) := by
  classical
  refine isBasisFor_of_absorb hai hE fun {n} p w hw ↦ ?_
  let l := p.wordSupport.toList.map FreeSemigroup.toTerm
  have hws : p.wordSupport.toList ≠ [] := by
    rcases p.wordSupport_nonempty with ⟨u, hu⟩
    exact List.ne_nil_of_mem (Finset.mem_toList.mpr hu)
  have hl : l ≠ [] := by simpa [l] using hws
  let p' : addIdempSemiring.Term (Fin n) := termListSum l hl
  have hsupp : p'.wordSupport = p.wordSupport := by
    change (termListSum (p.wordSupport.toList.map FreeSemigroup.toTerm)
      (by simpa using hws)).wordSupport = p.wordSupport
    rw [wordSupport_termListSum_toTerm p.wordSupport.toList hws]
    ext
    simp
  have hp : Derives E p p' := (derives_aiAxioms_of_wordSupport_eq hsupp.symm).mono hai
  have hw' : SatisfiesEquation S (addTerm p' w.toTerm) p' := fun v ↦ by
    have hpp' : p.realize v = p'.realize v := realize_eq_of_wordSupport_eq hsupp.symm v
    simpa [hpp'] using hw v
  have hd' : Derives E (addTerm p' w.toTerm) p' := habs p.wordSupport p.wordSupport_nonempty w hw'
  exact (derives_addTerm hp (Derives.refl _)).trans (hd'.trans hp.symm)

end MutualAbsorption

section TemporaryAbsorption

/-- The additive commutative idempotent semigroup axioms `{addAssoc, addComm, addIdemp}`. -/
def addCommSemigroupIdempAxioms : Finset addIdempSemiring.FinEquation :=
  {AiEquationalAxiom.addAssoc.toFinEquation, AiEquationalAxiom.addComm.toFinEquation,
   AiEquationalAxiom.addIdemp.toFinEquation}

theorem addCommSemigroupIdempAxioms_def :
    addCommSemigroupIdempAxioms =
      {AiEquationalAxiom.addAssoc.toFinEquation, AiEquationalAxiom.addComm.toFinEquation,
       AiEquationalAxiom.addIdemp.toFinEquation} := (rfl)

private lemma mem_addCommSemigroupIdemp_assoc :
    AiEquationalAxiom.addAssoc.toFinEquation ∈ addCommSemigroupIdempAxioms := by
  simp [addCommSemigroupIdempAxioms_def]

private lemma mem_addCommSemigroupIdemp_idemp :
    AiEquationalAxiom.addIdemp.toFinEquation ∈ addCommSemigroupIdempAxioms := by
  simp [addCommSemigroupIdempAxioms_def]

/-- **Temporary-term elimination (single step)** (`lem:temporary`): if `E` contains the commutative
idempotent semigroup axioms, `E ⊢ p ≈ p + r`, and `E ⊢ p + r ≈ (p + r) + w`, then
`E ⊢ p ≈ p + w`. -/
theorem derives_absorb_of_step {E : Set addIdempSemiring.FinEquation}
    (hE : (addCommSemigroupIdempAxioms : Set addIdempSemiring.FinEquation) ⊆ E) {α : Type*}
    {p r w : addIdempSemiring.Term α} (h1 : Derives E p (addTerm p r))
    (h2 : Derives E (addTerm p r) (addTerm (addTerm p r) w)) :
    Derives E p (addTerm p w) := by
  have h12 : Derives E p (addTerm (addTerm p r) w) := h1.trans h2
  have hassoc : Derives E (addTerm (addTerm (addTerm p r) w) w)
      (addTerm (addTerm p r) (addTerm w w)) :=
    derives_addAssoc_step (Derives.of_mem_self (hE mem_addCommSemigroupIdemp_assoc))
      (addTerm p r) w w
  have hidemp : Derives E (addTerm w w) w :=
    derives_addIdemp_step (Derives.of_mem_self (hE mem_addCommSemigroupIdemp_idemp)) w
  have hstep : Derives E (addTerm (addTerm (addTerm p r) w) w) (addTerm (addTerm p r) w) :=
    hassoc.trans (derives_addTerm (Derives.refl _) hidemp)
  have hpw : Derives E (addTerm p w) (addTerm (addTerm (addTerm p r) w) w) :=
    derives_addTerm h12 (Derives.refl w)
  exact (hpw.trans (hstep.trans h12.symm)).symm

/-- Predicate asserting a chain of temporary-term absorptions from `p` along `rs`. -/
def AbsorbChain (E : Set addIdempSemiring.FinEquation) {α : Type*} :
    addIdempSemiring.Term α → List (addIdempSemiring.Term α) → Prop
  | _, [] => True
  | p, r :: rs => Derives E p (addTerm p r) ∧ AbsorbChain E (addTerm p r) rs

theorem absorbChain_nil (E : Set addIdempSemiring.FinEquation) {α : Type*}
    (p : addIdempSemiring.Term α) : AbsorbChain E p [] := trivial

@[simp] theorem absorbChain_cons (E : Set addIdempSemiring.FinEquation) {α : Type*}
    (p r : addIdempSemiring.Term α) (rs : List (addIdempSemiring.Term α)) :
    AbsorbChain E p (r :: rs) ↔ Derives E p (addTerm p r) ∧ AbsorbChain E (addTerm p r) rs :=
  Iff.rfl

private lemma derives_foldl_of_absorbChain {E : Set addIdempSemiring.FinEquation} {α : Type*}
    {p : addIdempSemiring.Term α} {rs : List (addIdempSemiring.Term α)}
    (hc : AbsorbChain E p rs) : Derives E p (rs.foldl addTerm p) := by
  induction rs generalizing p with
  | nil => exact Derives.refl p
  | cons r rs ih =>
    rcases (absorbChain_cons E p r rs).mp hc with ⟨hpr, hrest⟩
    exact hpr.trans (ih hrest)

/-- **Temporary-term elimination (list chain)** (`lem:temporary`): if `E` contains the commutative
idempotent semigroup axioms, `AbsorbChain E p rs`, and `E ⊢ q ≈ q + w` for `q = rs.foldl addTerm p`,
then `E ⊢ p ≈ p + w`. -/
theorem derives_absorb_of_chain {E : Set addIdempSemiring.FinEquation}
    (hE : (addCommSemigroupIdempAxioms : Set addIdempSemiring.FinEquation) ⊆ E) {α : Type*}
    (p : addIdempSemiring.Term α) (rs : List (addIdempSemiring.Term α))
    (hc : AbsorbChain E p rs) {w : addIdempSemiring.Term α}
    (hw : Derives E (rs.foldl addTerm p) (addTerm (rs.foldl addTerm p) w)) :
    Derives E p (addTerm p w) := by
  have hpq : Derives E p (rs.foldl addTerm p) := derives_foldl_of_absorbChain hc
  have h12 : Derives E p (addTerm (rs.foldl addTerm p) w) := hpq.trans hw
  have hassoc : Derives E (addTerm (addTerm (rs.foldl addTerm p) w) w)
      (addTerm (rs.foldl addTerm p) (addTerm w w)) :=
    derives_addAssoc_step (Derives.of_mem_self (hE mem_addCommSemigroupIdemp_assoc))
      (rs.foldl addTerm p) w w
  have hidemp : Derives E (addTerm w w) w :=
    derives_addIdemp_step (Derives.of_mem_self (hE mem_addCommSemigroupIdemp_idemp)) w
  have hstep : Derives E (addTerm (addTerm (rs.foldl addTerm p) w) w)
      (addTerm (rs.foldl addTerm p) w) :=
    hassoc.trans (derives_addTerm (Derives.refl _) hidemp)
  exact ((derives_addTerm h12 (Derives.refl w)).trans (hstep.trans h12.symm)).symm

end TemporaryAbsorption

end AddIdempSemiring

/-! ### Non-Vacuity Witnesses -/

namespace ConstFreeSemiring

section Witnesses

/-- Non-idempotent nontrivial `ConstFreeSemiring`: `ZMod 2` via
`NonUnitalSemiring.toConstFreeSemiring`. -/
theorem exists_nontrivial_constFreeSemiring_not_addIdemp :
    ∃ (S : Type) (_ : ConstFreeSemiring S) (_ : Nontrivial S), ∃ a : S, a + a ≠ a := by
  let inst : ConstFreeSemiring (ZMod 2) := NonUnitalSemiring.toConstFreeSemiring (ZMod 2)
  exact ⟨ZMod 2, inst, inferInstance, 1, by decide⟩

private inductive ZMod2Infty : Type
  | some (x : ZMod 2) | infty
  deriving DecidableEq

private instance : ConstFreeSemiring ZMod2Infty where
  add | .some x, .some y => .some (x + y) | _, _ => .infty
  mul | .some x, .some y => .some (x * y) | _, _ => .infty
  add_assoc a b c := by
    cases a <;> cases b <;> cases c <;>
      first | rfl | exact congrArg ZMod2Infty.some (add_assoc _ _ _)
  add_comm a b := by
    cases a <;> cases b <;> first | rfl | exact congrArg ZMod2Infty.some (add_comm _ _)
  mul_assoc a b c := by
    cases a <;> cases b <;> cases c <;>
      first | rfl | exact congrArg ZMod2Infty.some (mul_assoc _ _ _)
  left_distrib a b c := by
    cases a <;> cases b <;> cases c <;>
      first | rfl | exact congrArg ZMod2Infty.some (left_distrib _ _ _)
  right_distrib a b c := by
    cases a <;> cases b <;> cases c <;>
      first | rfl | exact congrArg ZMod2Infty.some (right_distrib _ _ _)

/-- Positive and negative witnesses for `IsSemiringIdeal` on the non-idempotent nontrivial
`ConstFreeSemiring` `ZMod2Infty`: `{.infty}` is an ideal while `{.some 0}` is not. -/
theorem exists_nontrivial_isSemiringIdeal_and_not :
    ∃ (S : Type) (_ : ConstFreeSemiring S) (_ : Nontrivial S) (J₁ J₂ : Set S),
      IsSemiringIdeal J₁ ∧ ¬ IsSemiringIdeal J₂ :=
  ⟨ZMod2Infty, inferInstance, ⟨.some 0, .infty, fun h ↦ by cases h⟩, {.infty}, {.some 0},
    ⟨⟨.infty, rfl⟩,
      fun _ ha b ↦ by rw [Set.mem_singleton_iff.mp ha]; cases b <;> rfl,
      fun a _ hb ↦ by rw [Set.mem_singleton_iff.mp hb]; cases a <;> rfl,
      fun _ ha b ↦ by rw [Set.mem_singleton_iff.mp ha]; cases b <;> rfl⟩,
    fun h ↦ by
      have hm := h.add_mem_right (.some 0) rfl .infty
      simp only [Set.mem_singleton_iff] at hm; cases hm⟩

@[instance_reducible] private def leftZero2 : ConstFreeSemiring Bool where
  add a b := a || b
  mul a _ := a
  add_assoc := by decide
  add_comm := by decide
  mul_assoc _ _ _ := rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib _ _ _ := rfl

/-- Non-symmetry witness for multiplicative-opposite duality: left-zero `Bool` satisfies
`x * y ≈ x` whereas its multiplicative opposite does not. -/
theorem exists_constFreeSemiring_ne_mulOpposite :
    ∃ (S : Type) (inst : ConstFreeSemiring S),
      @SatisfiesEquation addIdempSemiring S (@toStructure S inst) (Fin 2)
        (AddIdempSemiring.mulTerm (.var 0) (.var 1)) (.var 0) ∧
      ¬ @SatisfiesEquation addIdempSemiring Sᵐᵒᵖ (@toStructure Sᵐᵒᵖ (@instMulOpposite S inst))
        (Fin 2) (AddIdempSemiring.mulTerm (.var 0) (.var 1)) (.var 0) :=
  ⟨Bool, leftZero2,
    fun v ↦ by
      let _ := leftZero2
      change @Structure.funMap _ _ (@toStructure Bool leftZero2) 2 addIdempMulFunc
        ![v 0, v 1] = v 0
      rfl,
    fun h ↦ by
      let _ := leftZero2
      have h01 := h ![MulOpposite.op false, MulOpposite.op true]
      rw [AddIdempSemiring.realize_mulTerm] at h01
      simp only [Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at h01
      cases MulOpposite.op_injective (h01 : MulOpposite.op (true * false : Bool) = .op false)⟩

end Witnesses

end ConstFreeSemiring
