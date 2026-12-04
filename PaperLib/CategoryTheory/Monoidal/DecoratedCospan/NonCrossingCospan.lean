module

public import PaperLib.CategoryTheory.Monoidal.DecoratedCospan.HypergraphGen
public import Mathlib.Order.Sum.Order

/-!
# Non-Crossing Cospans and Non-Braided Generation Sharpness

This module defines non-crossing finite-set cospans on linearly ordered interfaces, proves that
non-crossing cospans are closed under monoidal product and pushout composition, equips
linearly ordered finite sets with a symmetric monoidal category
`PaperLib.FintypeCat.OrderedCospan.{u}`, and proves that the braiding on two singleton objects is
not non-crossing—establishing sharpness of non-braided (`MonoidalGen`) and strict
(`StrictTensorCompGen`) monoidal generation by the Frobenius generators.

## Main declarations

* `PaperLib.FintypeCat.sumLexLinearOrder`, `PaperLib.FintypeCat.finObjLinearOrder`: lexicographic
  sum and `Fin` linear orders on finite-set cospan interfaces.
* `PaperLib.FintypeCat.CospanRep.IsNonCrossing`, `PaperLib.FintypeCat.Cospan.IsNonCrossing`:
  non-crossing predicate on cospan representatives and isomorphism classes, with closure
  under `⊗ₘ` and `≫`.
* `PaperLib.FintypeCat.OrderedCospan`, `PaperLib.FintypeCat.OrderedCospanTensorGen`,
  `PaperLib.FintypeCat.OrderedCospan.IsNonCrossing`: linearly ordered finite-set cospan category.
* `PaperLib.FintypeCat.monoidalGen_orderedCospan_isNonCrossing`,
  `PaperLib.FintypeCat.strictTensorCompGen_orderedCospan_isNonCrossing`,
  `PaperLib.FintypeCat.not_monoidalGen_orderedCospan_braiding`,
  `PaperLib.FintypeCat.not_strictTensorCompGen_orderedCospan_braiding`: non-braided generation
  sharpness.
-/

public section

universe u u₁ u₂

open CategoryTheory MonoidalCategory FintypeCat
open PaperLib.CategoryTheory

namespace PaperLib.FintypeCat

private theorem isoOfEquiv_refl_hom (X : Cospan.{u}) :
    (Cospan.isoOfEquiv (Equiv.refl X)).hom = 𝟙 X := by
  rw [Cospan.isoOfEquiv_hom, Cospan.id_eq_mk]
  exact (Cospan.mk_eq_mk_iff _ _).mpr ⟨⟨Equiv.refl _, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩

private theorem isoOfEquiv_inv_eq_symm_hom {X Y : Cospan.{u}} (e : X ≃ Y) :
    (Cospan.isoOfEquiv e).inv = (Cospan.isoOfEquiv e.symm).hom := by
  rw [Cospan.isoOfEquiv_inv, Cospan.isoOfEquiv_hom]

section NonCrossing

/-- Lexicographic linear order on `α ⊕ β`, placing every element of `α` strictly before every
element of `β`. -/
@[instance_reducible]
def sumLexLinearOrder {α : Type u₁} {β : Type u₂} [LinearOrder α] [LinearOrder β] :
    LinearOrder (α ⊕ β) :=
  LinearOrder.lift' (toLex : α ⊕ β → α ⊕ₗ β) fun _ _ h ↦ h

/-- Unfolding equation for `PaperLib.FintypeCat.sumLexLinearOrder`. -/
theorem sumLexLinearOrder_def {α : Type u₁} {β : Type u₂} [LinearOrder α] [LinearOrder β] :
    sumLexLinearOrder (α := α) (β := β) =
      LinearOrder.lift' (toLex : α ⊕ β → α ⊕ₗ β) fun _ _ h ↦ h := (rfl)

private theorem sumLexLinearOrder_le_iff {α : Type u₁} {β : Type u₂}
    [LinearOrder α] [LinearOrder β] (x y : α ⊕ β) :
    @LE.le (α ⊕ β) (sumLexLinearOrder (α := α) (β := β)).toLE x y ↔
      (toLex x : α ⊕ₗ β) ≤ toLex y := Iff.rfl

private theorem sumLexLinearOrder_lt_iff {α : Type u₁} {β : Type u₂}
    [LinearOrder α] [LinearOrder β] (x y : α ⊕ β) :
    @LT.lt (α ⊕ β) (sumLexLinearOrder (α := α) (β := β)).toLT x y ↔
      (toLex x : α ⊕ₗ β) < toLex y := Iff.rfl

private def sumLexAssocOrderIso (α β γ : Type*) [LinearOrder α] [LinearOrder β] [LinearOrder γ] :
    @OrderIso ((α ⊕ β) ⊕ γ) (α ⊕ (β ⊕ γ))
      (@sumLexLinearOrder (α ⊕ β) γ sumLexLinearOrder _).toLE
      (@sumLexLinearOrder α (β ⊕ γ) _ sumLexLinearOrder).toLE where
  toEquiv := Equiv.sumAssoc α β γ
  map_rel_iff' {a b} := by
    rcases a with (a | a) | a <;> rcases b with (b | b) | b <;>
      simp [sumLexLinearOrder_le_iff, Sum.Lex.toLex_le_toLex]

private def emptySumOrderIso (α β : Type*) [LinearOrder α] [LinearOrder β] [IsEmpty α] :
    @OrderIso (α ⊕ β) β (@sumLexLinearOrder α β _ _).toLE inferInstance where
  toEquiv := Equiv.emptySum α β
  map_rel_iff' {a b} := by
    rcases a with a | a <;> [exact False.elim (isEmptyElim a);
      rcases b with b | b <;> [exact False.elim (isEmptyElim b);
        exact ((sumLexLinearOrder_le_iff _ _).trans (@Sum.Lex.inr_le_inr_iff α β _ _ _ _)).symm]]

private def sumEmptyOrderIso (α β : Type*) [LinearOrder α] [LinearOrder β] [IsEmpty β] :
    @OrderIso (α ⊕ β) α (@sumLexLinearOrder α β _ _).toLE inferInstance where
  toEquiv := Equiv.sumEmpty α β
  map_rel_iff' {a b} := by
    rcases a with a | a <;> [rcases b with b | b <;>
      [exact ((sumLexLinearOrder_le_iff _ _).trans (@Sum.Lex.inl_le_inl_iff α β _ _ _ _)).symm;
        exact False.elim (isEmptyElim b)]; exact False.elim (isEmptyElim a)]

/-- Canonical linear order on `Cospan.of (finObj.{u} n)` pulled back along
`finObjEquiv.{u} n : finObj.{u} n ≃ Fin n`. -/
@[instance_reducible]
def finObjLinearOrder (n : ℕ) : LinearOrder (Cospan.of (finObj.{u} n)) :=
  LinearOrder.lift' (finObjEquiv.{u} n) (finObjEquiv.{u} n).injective

/-- Unfolding equation for `PaperLib.FintypeCat.finObjLinearOrder`. -/
theorem finObjLinearOrder_def (n : ℕ) :
    finObjLinearOrder.{u} n =
      LinearOrder.lift' (finObjEquiv.{u} n) (finObjEquiv.{u} n).injective := (rfl)

/-- Boundary map `X ⊕ₗ Yᵒᵈ → P.apex` concatenating `P.inl` in forward order and `P.inr` in
reversed order. -/
@[expose] def CospanRep.boundaryMap {X Y : FintypeCat.{u}} (P : CospanRep X Y) :
    X ⊕ₗ Yᵒᵈ → P.apex :=
  fun s ↦ Sum.elim P.inl (fun y ↦ P.inr (OrderDual.ofDual y)) (ofLex s)

/-- Unfolding equation for `PaperLib.FintypeCat.CospanRep.boundaryMap`. -/
theorem CospanRep.boundaryMap_def {X Y : FintypeCat.{u}} (P : CospanRep X Y) :
    P.boundaryMap =
      fun s ↦ Sum.elim P.inl (fun y ↦ P.inr (OrderDual.ofDual y)) (ofLex s) := rfl

@[simp, grind =] theorem CospanRep.boundaryMap_inl {X Y : FintypeCat.{u}} (P : CospanRep X Y)
    (x : X) : P.boundaryMap (toLex (Sum.inl x)) = P.inl x := rfl

@[simp, grind =] theorem CospanRep.boundaryMap_inr {X Y : FintypeCat.{u}} (P : CospanRep X Y)
    (y : Y) : P.boundaryMap (toLex (Sum.inr (OrderDual.toDual y))) = P.inr y := rfl

/-- Non-crossing condition for a cospan representative `P : CospanRep X Y` between linearly
ordered finite sets: no four-tuple `a < b < c < d` in `X ⊕ₗ Yᵒᵈ` alternates between distinct
components `P.boundaryMap a = P.boundaryMap c ≠ P.boundaryMap b = P.boundaryMap d`. -/
def CospanRep.IsNonCrossing {X Y : FintypeCat.{u}} [LinearOrder X] [LinearOrder Y]
    (P : CospanRep X Y) : Prop :=
  ∀ a b c d : X ⊕ₗ Yᵒᵈ, a < b → b < c → c < d →
    P.boundaryMap a = P.boundaryMap c → P.boundaryMap b = P.boundaryMap d →
    P.boundaryMap a = P.boundaryMap b

/-- Characterization of `PaperLib.FintypeCat.CospanRep.IsNonCrossing`. -/
theorem CospanRep.isNonCrossing_iff {X Y : FintypeCat.{u}} [LinearOrder X] [LinearOrder Y]
    (P : CospanRep X Y) :
    P.IsNonCrossing ↔
      ∀ a b c d : X ⊕ₗ Yᵒᵈ, a < b → b < c → c < d →
        P.boundaryMap a = P.boundaryMap c → P.boundaryMap b = P.boundaryMap d →
        P.boundaryMap a = P.boundaryMap b := Iff.rfl

private theorem CospanIso.boundaryMap_comm {X Y : FintypeCat.{u}} {P Q : CospanRep X Y}
    (e : CospanIso P Q) (s : X ⊕ₗ Yᵒᵈ) : e.equiv (P.boundaryMap s) = Q.boundaryMap s := by
  rcases toLex.surjective s with ⟨x | y, rfl⟩
  · exact e.inl_comm x
  · rcases OrderDual.toDual.surjective y with ⟨y, rfl⟩; exact e.inr_comm y

/-- `CospanIso` preserves and reflects `CospanRep.IsNonCrossing`. -/
theorem CospanIso.isNonCrossing_iff {X Y : FintypeCat.{u}} [LinearOrder X] [LinearOrder Y]
    {P Q : CospanRep X Y} (e : CospanIso P Q) : P.IsNonCrossing ↔ Q.IsNonCrossing := by
  have heq : ∀ s₁ s₂ : X ⊕ₗ Yᵒᵈ, P.boundaryMap s₁ = P.boundaryMap s₂ ↔
      Q.boundaryMap s₁ = Q.boundaryMap s₂ := fun s₁ s₂ ↦ by
    rw [← e.boundaryMap_comm s₁, ← e.boundaryMap_comm s₂]; exact e.equiv.apply_eq_iff_eq.symm
  constructor <;> intro h a b c d hab hbc hcd hac hbd
  · exact (heq a b).mp (h a b c d hab hbc hcd ((heq a c).mpr hac) ((heq b d).mpr hbd))
  · exact (heq a b).mpr (h a b c d hab hbc hcd ((heq a c).mp hac) ((heq b d).mp hbd))

/-- Non-crossing predicate on morphisms `f : X ⟶ Y` in `PaperLib.FintypeCat.Cospan.{u}` equipped
with linear orders on `X` and `Y`. -/
def Cospan.IsNonCrossing {X Y : Cospan.{u}} [LinearOrder X] [LinearOrder Y] (f : X ⟶ Y) : Prop :=
  Cospan.lift CospanRep.IsNonCrossing (fun _ _ ⟨e⟩ ↦ propext (CospanIso.isNonCrossing_iff e)) f

/-- Unfolding equation for `PaperLib.FintypeCat.Cospan.IsNonCrossing`. -/
theorem Cospan.isNonCrossing_def {X Y : Cospan.{u}} [LinearOrder X] [LinearOrder Y]
    (f : X ⟶ Y) :
    Cospan.IsNonCrossing f ↔ Cospan.lift CospanRep.IsNonCrossing
      (fun _ _ ⟨e⟩ ↦ propext (CospanIso.isNonCrossing_iff e)) f := Iff.rfl

@[simp, grind =] theorem Cospan.isNonCrossing_mk {X Y : Cospan.{u}} [LinearOrder X] [LinearOrder Y]
    (P : CospanRep X.asFintype Y.asFintype) :
    Cospan.IsNonCrossing (Cospan.mk P) ↔ P.IsNonCrossing := Iff.rfl

/-- Every cospan representative whose apex is a subsingleton is non-crossing. -/
theorem CospanRep.isNonCrossing_of_subsingleton {X Y : FintypeCat.{u}}
    [LinearOrder X] [LinearOrder Y] (P : CospanRep X Y) [Subsingleton P.apex] :
    P.IsNonCrossing := fun _ _ _ _ _ _ _ _ _ ↦ Subsingleton.elim _ _

/-- Every morphism in `PaperLib.FintypeCat.Cospan.{u}` represented by a subsingleton-apex cospan
is non-crossing under arbitrary boundary linear orders. -/
theorem Cospan.isNonCrossing_of_subsingleton {X Y : Cospan.{u}} [LinearOrder X] [LinearOrder Y]
    (P : CospanRep X.asFintype Y.asFintype) [Subsingleton P.apex] :
    Cospan.IsNonCrossing (Cospan.mk P) := P.isNonCrossing_of_subsingleton

/-- An order isomorphism `e : X ≃o Y` induces a non-crossing cospan representative
`⟨Y, homMk e.toEquiv, 𝟙 Y⟩`. -/
theorem CospanRep.isNonCrossing_of_orderIso {X Y : FintypeCat.{u}} [LinearOrder X] [LinearOrder Y]
    (e : X ≃o Y) : (⟨Y, homMk e.toEquiv, 𝟙 Y⟩ : CospanRep X Y).IsNonCrossing := by
  let P : CospanRep X Y := ⟨Y, homMk e.toEquiv, 𝟙 Y⟩
  have hPair : ∀ {u v : X ⊕ₗ Yᵒᵈ}, u < v → P.boundaryMap u = P.boundaryMap v →
      ∃ x : X, u = toLex (Sum.inl x) ∧ v = toLex (Sum.inr (OrderDual.toDual (e x))) := by
    intro u v huv heq
    rcases toLex.surjective u with ⟨x₁ | y₁, rfl⟩ <;> rcases toLex.surjective v with ⟨x₂ | y₂, rfl⟩
    · exact False.elim (huv.ne (congrArg (fun x ↦ toLex (Sum.inl x)) (e.injective heq)))
    · rcases OrderDual.toDual.surjective y₂ with ⟨y₂, rfl⟩
      exact ⟨x₁, rfl, congrArg (fun y ↦ toLex (Sum.inr (OrderDual.toDual y))) heq.symm⟩
    · exact False.elim (Sum.Lex.not_inr_lt_inl huv)
    · rcases OrderDual.toDual.surjective y₁ with ⟨y₁, rfl⟩
      rcases OrderDual.toDual.surjective y₂ with ⟨y₂, rfl⟩
      exact False.elim (huv.ne (congrArg (fun y ↦ toLex (Sum.inr (OrderDual.toDual y))) heq))
  intro a b c d hab hbc hcd hac hbd
  obtain ⟨x₁, rfl, rfl⟩ := hPair (lt_trans hab hbc) hac
  obtain ⟨x₂, rfl, rfl⟩ := hPair (lt_trans hbc hcd) hbd
  exact False.elim (lt_asymm ((e.lt_iff_lt).mpr (Sum.Lex.inl_lt_inl_iff.mp hab))
    (OrderDual.toDual_lt_toDual.mp (Sum.Lex.inr_lt_inr_iff.mp hcd)))

/-- An order isomorphism `e : X ≃o Y` induces a non-crossing morphism `(Cospan.isoOfEquiv
e.toEquiv).hom` in `PaperLib.FintypeCat.Cospan.{u}`. -/
theorem Cospan.isNonCrossing_of_orderIso {X Y : Cospan.{u}} [LinearOrder X] [LinearOrder Y]
    (e : X ≃o Y) : Cospan.IsNonCrossing (Cospan.isoOfEquiv (X := X) (Y := Y) e.toEquiv).hom := by
  rw [Cospan.isoOfEquiv_hom, Cospan.isNonCrossing_mk]; exact CospanRep.isNonCrossing_of_orderIso e

private def sumPart {X₁ Y₁ X₂ Y₂ : FintypeCat.{u}} :
    FintypeCat.of (X₁ ⊕ X₂) ⊕ₗ (FintypeCat.of (Y₁ ⊕ Y₂))ᵒᵈ → (X₁ ⊕ₗ Y₁ᵒᵈ) ⊕ (X₂ ⊕ₗ Y₂ᵒᵈ) :=
  fun s ↦ match ofLex s with
  | Sum.inl (Sum.inl x₁) => Sum.inl (toLex (Sum.inl x₁))
  | Sum.inl (Sum.inr x₂) => Sum.inr (toLex (Sum.inl x₂))
  | Sum.inr y => match OrderDual.ofDual y with
    | Sum.inl y₁ => Sum.inl (toLex (Sum.inr (OrderDual.toDual y₁)))
    | Sum.inr y₂ => Sum.inr (toLex (Sum.inr (OrderDual.toDual y₂)))

private theorem sumPart_eq_inl {X₁ Y₁ X₂ Y₂ : FintypeCat.{u}}
    {s : FintypeCat.of (X₁ ⊕ X₂) ⊕ₗ (FintypeCat.of (Y₁ ⊕ Y₂))ᵒᵈ} {a : X₁ ⊕ₗ Y₁ᵒᵈ}
    (h : sumPart s = Sum.inl a) :
    (∃ x₁ : X₁, s = toLex (Sum.inl (Sum.inl x₁)) ∧ a = toLex (Sum.inl x₁)) ∨
      (∃ y₁ : Y₁, s = toLex (Sum.inr (OrderDual.toDual (Sum.inl y₁))) ∧
        a = toLex (Sum.inr (OrderDual.toDual y₁))) := by
  rcases toLex.surjective s with ⟨(x₁ | x₂) | y, rfl⟩
  · cases h; exact Or.inl ⟨x₁, rfl, rfl⟩
  · cases h
  · rcases OrderDual.toDual.surjective y with ⟨y₁ | y₂, rfl⟩
    · cases h; exact Or.inr ⟨y₁, rfl, rfl⟩
    · cases h

private theorem sumPart_eq_inr {X₁ Y₁ X₂ Y₂ : FintypeCat.{u}}
    {s : FintypeCat.of (X₁ ⊕ X₂) ⊕ₗ (FintypeCat.of (Y₁ ⊕ Y₂))ᵒᵈ} {a : X₂ ⊕ₗ Y₂ᵒᵈ}
    (h : sumPart s = Sum.inr a) :
    (∃ x₂ : X₂, s = toLex (Sum.inl (Sum.inr x₂)) ∧ a = toLex (Sum.inl x₂)) ∨
      (∃ y₂ : Y₂, s = toLex (Sum.inr (OrderDual.toDual (Sum.inr y₂))) ∧
        a = toLex (Sum.inr (OrderDual.toDual y₂))) := by
  rcases toLex.surjective s with ⟨(x₁ | x₂) | y, rfl⟩
  · cases h
  · cases h; exact Or.inl ⟨x₂, rfl, rfl⟩
  · rcases OrderDual.toDual.surjective y with ⟨y₁ | y₂, rfl⟩
    · cases h
    · cases h; exact Or.inr ⟨y₂, rfl, rfl⟩

private theorem sumPart_boundaryMap_inl {X₁ Y₁ X₂ Y₂ : FintypeCat.{u}}
    (P₁ : CospanRep X₁ Y₁) (P₂ : CospanRep X₂ Y₂)
    {s : FintypeCat.of (X₁ ⊕ X₂) ⊕ₗ (FintypeCat.of (Y₁ ⊕ Y₂))ᵒᵈ} {a : X₁ ⊕ₗ Y₁ᵒᵈ}
    (h : sumPart s = Sum.inl a) : (P₁.sum P₂).boundaryMap s = Sum.inl (P₁.boundaryMap a) := by
  rcases sumPart_eq_inl h with ⟨x₁, rfl, rfl⟩ | ⟨y₁, rfl, rfl⟩ <;> rfl

private theorem sumPart_boundaryMap_inr {X₁ Y₁ X₂ Y₂ : FintypeCat.{u}}
    (P₁ : CospanRep X₁ Y₁) (P₂ : CospanRep X₂ Y₂)
    {s : FintypeCat.of (X₁ ⊕ X₂) ⊕ₗ (FintypeCat.of (Y₁ ⊕ Y₂))ᵒᵈ} {a : X₂ ⊕ₗ Y₂ᵒᵈ}
    (h : sumPart s = Sum.inr a) : (P₁.sum P₂).boundaryMap s = Sum.inr (P₂.boundaryMap a) := by
  rcases sumPart_eq_inr h with ⟨x₂, rfl, rfl⟩ | ⟨y₂, rfl, rfl⟩ <;> rfl

private theorem lex_inl_lt_inl {α β : Type*} {LA : LT α} {LB : LT β} {a b : α}
    (h : @LT.lt (α ⊕ₗ β) (@Sum.Lex.LT _ _ LA LB) (toLex (Sum.inl a)) (toLex (Sum.inl b))) :
    LA.lt a b := (@Sum.Lex.inl_lt_inl_iff _ _ LA LB a b).mp h

private theorem lex_inr_lt_inr {α β : Type*} {LA : LT α} {LB : LT β} {a b : β}
    (h : @LT.lt (α ⊕ₗ β) (@Sum.Lex.LT _ _ LA LB) (toLex (Sum.inr a)) (toLex (Sum.inr b))) :
    LB.lt a b := (@Sum.Lex.inr_lt_inr_iff _ _ LA LB a b).mp h

private theorem lex_not_inr_lt_inl {α β : Type*} {LA : LT α} {LB : LT β} {a : β} {b : α}
    (h : @LT.lt (α ⊕ₗ β) (@Sum.Lex.LT _ _ LA LB) (toLex (Sum.inr a)) (toLex (Sum.inl b))) :
    False := @Sum.Lex.not_inr_lt_inl α β LA LB b a h

private theorem sumPart_lt_inl {X₁ Y₁ X₂ Y₂ : FintypeCat.{u}}
    [LinearOrder X₁] [LinearOrder Y₁] [LinearOrder X₂] [LinearOrder Y₂]
    {LX : LinearOrder (FintypeCat.of (X₁ ⊕ X₂))} {LY : LinearOrder (FintypeCat.of (Y₁ ⊕ Y₂))}
    (hX : LX = sumLexLinearOrder) (hY : LY = sumLexLinearOrder)
    {u v : FintypeCat.of (X₁ ⊕ X₂) ⊕ₗ (FintypeCat.of (Y₁ ⊕ Y₂))ᵒᵈ} {a b : X₁ ⊕ₗ Y₁ᵒᵈ}
    (huv : @LT.lt _ (@Sum.Lex.LT _ _ LX.toLT (@OrderDual.instLT _ LY.toLT)) u v)
    (hu : sumPart u = Sum.inl a) (hv : sumPart v = Sum.inl b) : a < b := by
  subst hX hY
  rcases sumPart_eq_inl hu with ⟨x₁, rfl, rfl⟩ | ⟨y₁, rfl, rfl⟩ <;>
    rcases sumPart_eq_inl hv with ⟨x₁', rfl, rfl⟩ | ⟨y₁', rfl, rfl⟩
  · exact Sum.Lex.inl_lt_inl_iff.mpr
      (lex_inl_lt_inl ((sumLexLinearOrder_lt_iff _ _).mp (lex_inl_lt_inl huv)))
  · exact Sum.Lex.inl_lt_inr _ _
  · exact False.elim (lex_not_inr_lt_inl huv)
  · exact Sum.Lex.inr_lt_inr_iff.mpr (OrderDual.toDual_lt_toDual.mpr (lex_inl_lt_inl
      ((sumLexLinearOrder_lt_iff _ _).mp
        ((@OrderDual.toDual_lt_toDual _ sumLexLinearOrder.toLT _ _).mp (lex_inr_lt_inr huv)))))

private theorem sumPart_lt_inr {X₁ Y₁ X₂ Y₂ : FintypeCat.{u}}
    [LinearOrder X₁] [LinearOrder Y₁] [LinearOrder X₂] [LinearOrder Y₂]
    {LX : LinearOrder (FintypeCat.of (X₁ ⊕ X₂))} {LY : LinearOrder (FintypeCat.of (Y₁ ⊕ Y₂))}
    (hX : LX = sumLexLinearOrder) (hY : LY = sumLexLinearOrder)
    {u v : FintypeCat.of (X₁ ⊕ X₂) ⊕ₗ (FintypeCat.of (Y₁ ⊕ Y₂))ᵒᵈ} {a b : X₂ ⊕ₗ Y₂ᵒᵈ}
    (huv : @LT.lt _ (@Sum.Lex.LT _ _ LX.toLT (@OrderDual.instLT _ LY.toLT)) u v)
    (hu : sumPart u = Sum.inr a) (hv : sumPart v = Sum.inr b) : a < b := by
  subst hX hY
  rcases sumPart_eq_inr hu with ⟨x₂, rfl, rfl⟩ | ⟨y₂, rfl, rfl⟩ <;>
    rcases sumPart_eq_inr hv with ⟨x₂', rfl, rfl⟩ | ⟨y₂', rfl, rfl⟩
  · exact Sum.Lex.inl_lt_inl_iff.mpr
      (lex_inr_lt_inr ((sumLexLinearOrder_lt_iff _ _).mp (lex_inl_lt_inl huv)))
  · exact Sum.Lex.inl_lt_inr _ _
  · exact False.elim (lex_not_inr_lt_inl huv)
  · exact Sum.Lex.inr_lt_inr_iff.mpr (OrderDual.toDual_lt_toDual.mpr (lex_inr_lt_inr
      ((sumLexLinearOrder_lt_iff _ _).mp
        ((@OrderDual.toDual_lt_toDual _ sumLexLinearOrder.toLT _ _).mp (lex_inr_lt_inr huv)))))

private theorem sumPart_not_inr_inl_inr {X₁ Y₁ X₂ Y₂ : FintypeCat.{u}}
    [LinearOrder X₁] [LinearOrder Y₁] [LinearOrder X₂] [LinearOrder Y₂]
    {LX : LinearOrder (FintypeCat.of (X₁ ⊕ X₂))} {LY : LinearOrder (FintypeCat.of (Y₁ ⊕ Y₂))}
    (hX : LX = sumLexLinearOrder) (hY : LY = sumLexLinearOrder)
    {u v w : FintypeCat.of (X₁ ⊕ X₂) ⊕ₗ (FintypeCat.of (Y₁ ⊕ Y₂))ᵒᵈ}
    {a : X₂ ⊕ₗ Y₂ᵒᵈ} {b : X₁ ⊕ₗ Y₁ᵒᵈ} {c : X₂ ⊕ₗ Y₂ᵒᵈ}
    (huv : @LT.lt _ (@Sum.Lex.LT _ _ LX.toLT (@OrderDual.instLT _ LY.toLT)) u v)
    (hvw : @LT.lt _ (@Sum.Lex.LT _ _ LX.toLT (@OrderDual.instLT _ LY.toLT)) v w)
    (hu : sumPart u = Sum.inr a) (hv : sumPart v = Sum.inl b) (hw : sumPart w = Sum.inr c) :
    False := by
  subst hX hY
  rcases sumPart_eq_inl hv with ⟨x₁, rfl, rfl⟩ | ⟨y₁, rfl, rfl⟩
  · rcases sumPart_eq_inr hu with ⟨x₂, rfl, rfl⟩ | ⟨y₂, rfl, rfl⟩
    · exact lex_not_inr_lt_inl ((sumLexLinearOrder_lt_iff _ _).mp (lex_inl_lt_inl huv))
    · exact lex_not_inr_lt_inl huv
  · rcases sumPart_eq_inr hw with ⟨x₂', rfl, rfl⟩ | ⟨y₂', rfl, rfl⟩
    · exact lex_not_inr_lt_inl hvw
    · exact lex_not_inr_lt_inl ((sumLexLinearOrder_lt_iff _ _).mp
        ((@OrderDual.toDual_lt_toDual _ sumLexLinearOrder.toLT _ _).mp (lex_inr_lt_inr hvw)))

private theorem isNonCrossing_sum_aux {X₁ Y₁ X₂ Y₂ : FintypeCat.{u}}
    [LinearOrder X₁] [LinearOrder Y₁] [LinearOrder X₂] [LinearOrder Y₂]
    (LX : LinearOrder (FintypeCat.of (X₁ ⊕ X₂))) (LY : LinearOrder (FintypeCat.of (Y₁ ⊕ Y₂)))
    (hX : LX = sumLexLinearOrder) (hY : LY = sumLexLinearOrder)
    {P₁ : CospanRep X₁ Y₁} {P₂ : CospanRep X₂ Y₂}
    (h₁ : P₁.IsNonCrossing) (h₂ : P₂.IsNonCrossing) :
    @CospanRep.IsNonCrossing (FintypeCat.of (X₁ ⊕ X₂)) (FintypeCat.of (Y₁ ⊕ Y₂))
      LX LY (P₁.sum P₂) := by
  intro a b c d hab hbc hcd hac hbd
  cases hpa : sumPart a <;> cases hpb : sumPart b
  · cases hpc : sumPart c
    · cases hpd : sumPart d
      · rw [sumPart_boundaryMap_inl P₁ P₂ hpa, sumPart_boundaryMap_inl P₁ P₂ hpc] at hac
        rw [sumPart_boundaryMap_inl P₁ P₂ hpb, sumPart_boundaryMap_inl P₁ P₂ hpd] at hbd
        rw [sumPart_boundaryMap_inl P₁ P₂ hpa, sumPart_boundaryMap_inl P₁ P₂ hpb]
        exact congrArg Sum.inl (h₁ _ _ _ _ (sumPart_lt_inl hX hY hab hpa hpb)
          (sumPart_lt_inl hX hY hbc hpb hpc) (sumPart_lt_inl hX hY hcd hpc hpd)
          (Sum.inl.inj hac) (Sum.inl.inj hbd))
      · rw [sumPart_boundaryMap_inl P₁ P₂ hpb, sumPart_boundaryMap_inr P₁ P₂ hpd] at hbd; cases hbd
    · rw [sumPart_boundaryMap_inl P₁ P₂ hpa, sumPart_boundaryMap_inr P₁ P₂ hpc] at hac; cases hac
  · cases hpc : sumPart c
    · cases hpd : sumPart d
      · rw [sumPart_boundaryMap_inr P₁ P₂ hpb, sumPart_boundaryMap_inl P₁ P₂ hpd] at hbd; cases hbd
      · exact False.elim (sumPart_not_inr_inl_inr hX hY hbc hcd hpb hpc hpd)
    · rw [sumPart_boundaryMap_inl P₁ P₂ hpa, sumPart_boundaryMap_inr P₁ P₂ hpc] at hac; cases hac
  · cases hpc : sumPart c
    · rw [sumPart_boundaryMap_inr P₁ P₂ hpa, sumPart_boundaryMap_inl P₁ P₂ hpc] at hac; cases hac
    · exact False.elim (sumPart_not_inr_inl_inr hX hY hab hbc hpa hpb hpc)
  · cases hpc : sumPart c
    · rw [sumPart_boundaryMap_inr P₁ P₂ hpa, sumPart_boundaryMap_inl P₁ P₂ hpc] at hac; cases hac
    · cases hpd : sumPart d
      · rw [sumPart_boundaryMap_inr P₁ P₂ hpb, sumPart_boundaryMap_inl P₁ P₂ hpd] at hbd; cases hbd
      · rw [sumPart_boundaryMap_inr P₁ P₂ hpa, sumPart_boundaryMap_inr P₁ P₂ hpc] at hac
        rw [sumPart_boundaryMap_inr P₁ P₂ hpb, sumPart_boundaryMap_inr P₁ P₂ hpd] at hbd
        rw [sumPart_boundaryMap_inr P₁ P₂ hpa, sumPart_boundaryMap_inr P₁ P₂ hpb]
        exact congrArg Sum.inr (h₂ _ _ _ _ (sumPart_lt_inr hX hY hab hpa hpb)
          (sumPart_lt_inr hX hY hbc hpb hpc) (sumPart_lt_inr hX hY hcd hpc hpd)
          (Sum.inr.inj hac) (Sum.inr.inj hbd))

/-- Disjoint union of non-crossing cospan representatives is non-crossing under
`sumLexLinearOrder`. -/
theorem CospanRep.IsNonCrossing.sum {X₁ Y₁ X₂ Y₂ : FintypeCat.{u}}
    [LinearOrder X₁] [LinearOrder Y₁] [LinearOrder X₂] [LinearOrder Y₂]
    {P₁ : CospanRep X₁ Y₁} {P₂ : CospanRep X₂ Y₂}
    (h₁ : P₁.IsNonCrossing) (h₂ : P₂.IsNonCrossing) :
    @CospanRep.IsNonCrossing (FintypeCat.of (X₁ ⊕ X₂)) (FintypeCat.of (Y₁ ⊕ Y₂))
      sumLexLinearOrder sumLexLinearOrder (P₁.sum P₂) :=
  isNonCrossing_sum_aux _ _ rfl rfl h₁ h₂

/-- Disjoint union `f₁ ⊗ₘ f₂` preserves `Cospan.IsNonCrossing` under `sumLexLinearOrder`. -/
theorem Cospan.isNonCrossing_tensorHom {X₁ Y₁ X₂ Y₂ : Cospan.{u}}
    [LinearOrder X₁] [LinearOrder Y₁] [LinearOrder X₂] [LinearOrder Y₂]
    {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂}
    (hf₁ : Cospan.IsNonCrossing f₁) (hf₂ : Cospan.IsNonCrossing f₂) :
    @Cospan.IsNonCrossing (X₁ ⊗ X₂) (Y₁ ⊗ Y₂)
      sumLexLinearOrder sumLexLinearOrder (f₁ ⊗ₘ f₂) := by
  obtain ⟨P₁, rfl⟩ := Cospan.exists_mk f₁; obtain ⟨P₂, rfl⟩ := Cospan.exists_mk f₂
  rw [Cospan.mk_tensorHom_mk,
    @Cospan.isNonCrossing_mk (X₁ ⊗ X₂) (Y₁ ⊗ Y₂) sumLexLinearOrder sumLexLinearOrder]
  exact @CospanRep.IsNonCrossing.sum X₁.asFintype Y₁.asFintype X₂.asFintype Y₂.asFintype
    _ _ _ _ P₁ P₂ hf₁ hf₂

section CompNonCrossing

private abbrev BPoint (X Y Z : FintypeCat.{u}) := (X ⊕ₗ Yᵒᵈ) ⊕ (Y ⊕ₗ Zᵒᵈ)

private def bToApex {X Y Z : FintypeCat.{u}} (P : CospanRep X Y) (Q : CospanRep Y Z) :
    BPoint X Y Z → P.apex ⊕ Q.apex :=
  Sum.elim (fun s ↦ Sum.inl (P.boundaryMap s)) (fun t ↦ Sum.inr (Q.boundaryMap t))

private def bEmbedXZ {X Z : FintypeCat.{u}} (Y : FintypeCat.{u}) : (X ⊕ₗ Zᵒᵈ) → BPoint X Y Z :=
  fun w ↦ Sum.elim (fun x ↦ Sum.inl (toLex (Sum.inl x)))
    (fun z ↦ Sum.inr (toLex (Sum.inr z))) (ofLex w)

private abbrev pushoutRel {X Y Z : FintypeCat.{u}} (P : CospanRep X Y) (Q : CospanRep Y Z) :
    P.apex ⊕ Q.apex → P.apex ⊕ Q.apex → Prop :=
  fun a b ↦ ∃ y : Y, a = Sum.inl (P.inr y) ∧ b = Sum.inr (Q.inl y)

private theorem quot_bToApex_bEmbedXZ {X Y Z : FintypeCat.{u}}
    (P : CospanRep X Y) (Q : CospanRep Y Z) (w : X ⊕ₗ Zᵒᵈ) :
    Quot.mk (pushoutRel P Q) (bToApex P Q (bEmbedXZ Y w)) = (P.comp Q).boundaryMap w := by
  rcases toLex.surjective w with ⟨x | z, rfl⟩
  · rw [CospanRep.boundaryMap_inl]
    change Quot.mk (pushoutRel P Q) (Sum.inl (P.inl x)) = (P.inl ≫ pushoutInl P.inr Q.inl) x
    rw [comp_apply, pushoutInl_apply]
  · rcases OrderDual.toDual.surjective z with ⟨z, rfl⟩
    rw [CospanRep.boundaryMap_inr]
    change Quot.mk (pushoutRel P Q) (Sum.inr (Q.inr z)) = (Q.inr ≫ pushoutInr P.inr Q.inl) z
    rw [comp_apply, pushoutInr_apply]

private def bTargetP {X Y Z : FintypeCat.{u}} [LinearOrder X] [LinearOrder Y] :
    BPoint X Y Z → X → Bool
  | Sum.inl s, x => decide (s < toLex (Sum.inl x))
  | Sum.inr _, _ => false

private def bTargetQ {X Y Z : FintypeCat.{u}} [LinearOrder Y] [LinearOrder Z] :
    BPoint X Y Z → Z → Bool
  | Sum.inl _, _ => true
  | Sum.inr t, z => decide (t < toLex (Sum.inr (OrderDual.toDual z)))

private def bFlipEnd {X Y Z : FintypeCat.{u}} [LinearOrder Y] : BPoint X Y Z → Y → Bool
  | Sum.inl s, y => match ofLex s with
    | Sum.inr y₀ => decide (OrderDual.ofDual y₀ < y)
    | Sum.inl _ => false
  | Sum.inr t, y => match ofLex t with
    | Sum.inl y₀ => decide (y₀ < y)
    | Sum.inr _ => false

private def ValidSides {X Y Z : FintypeCat.{u}} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
    (P : CospanRep X Y) (Q : CospanRep Y Z) (C₂ : PushoutType P.inr Q.inl)
    (e₁ e₂ : BPoint X Y Z) (sideP : P.apex → Bool) (sideQ : Q.apex → Bool) : Prop :=
  (∀ x : X, Quot.mk (pushoutRel P Q) (Sum.inl (P.inl x)) = C₂ →
    sideP (P.inl x) = xor (bTargetP e₁ x) (bTargetP e₂ x)) ∧
  (∀ z : Z, Quot.mk (pushoutRel P Q) (Sum.inr (Q.inr z)) = C₂ →
    sideQ (Q.inr z) = xor (bTargetQ e₁ z) (bTargetQ e₂ z)) ∧
  (∀ y : Y, Quot.mk (pushoutRel P Q) (Sum.inl (P.inr y)) = C₂ →
    xor (sideP (P.inr y)) (sideQ (Q.inl y)) = xor (bFlipEnd e₁ y) (bFlipEnd e₂ y))

private theorem isNonCrossing_between_eq {X Y : FintypeCat.{u}} [LinearOrder X] [LinearOrder Y]
    {P : CospanRep X Y} (hP : P.IsNonCrossing)
    (s₁ s₂ w₁ w₂ : X ⊕ₗ Yᵒᵈ) (hs : P.boundaryMap s₁ = P.boundaryMap s₂)
    (hw : P.boundaryMap w₁ = P.boundaryMap w₂) (hne : P.boundaryMap w₁ ≠ P.boundaryMap s₁) :
    xor (decide (s₁ < w₁)) (decide (s₂ < w₁)) = xor (decide (s₁ < w₂)) (decide (s₂ < w₂)) := by
  have hAux : ∀ {a₁ a₂ u₁ u₂ : X ⊕ₗ Yᵒᵈ}, a₁ < a₂ → P.boundaryMap a₁ = P.boundaryMap a₂ →
      P.boundaryMap u₁ = P.boundaryMap u₂ → P.boundaryMap u₁ ≠ P.boundaryMap a₁ →
      a₁ < u₁ → u₁ < a₂ → a₁ < u₂ ∧ u₂ < a₂ := fun _ ha hu hne' h1 h2 ↦
    ⟨lt_trichotomy _ _ |>.elim id (Or.elim · (fun h ↦ False.elim (hne' (h ▸ hu)))
      fun h ↦ False.elim (hne' (hu.trans (hP _ _ _ _ h h1 h2 hu.symm ha)))),
     lt_trichotomy _ _ |>.elim id (Or.elim · (fun h ↦ False.elim (hne' (hu.trans (h ▸ ha.symm))))
      fun h ↦ False.elim (hne' (hP _ _ _ _ h1 h2 h ha hu).symm))⟩
  have hXor : ∀ {u₁ u₂ w : X ⊕ₗ Yᵒᵈ}, u₁ < u₂ → w ≠ u₁ → w ≠ u₂ →
      (xor (decide (u₁ < w)) (decide (u₂ < w)) = true ↔ u₁ < w ∧ w < u₂) := by
    intro u₁ u₂ w hu _ h2; by_cases hw1 : u₁ < w <;> by_cases hw2 : u₂ < w
    · simp [hw1, hw2, lt_asymm hw2]
    · simp [hw1, hw2, lt_of_le_of_ne (not_lt.mp hw2) h2]
    · exact False.elim (hw1 (lt_trans hu hw2))
    · simp [hw1, hw2]
  have hn11 : w₁ ≠ s₁ := fun h ↦ hne (h ▸ rfl)
  have hn12 : w₁ ≠ s₂ := fun h ↦ hne (by rw [h, hs])
  have hn21 : w₂ ≠ s₁ := fun h ↦ hne (by rw [hw, h])
  have hn22 : w₂ ≠ s₂ := fun h ↦ hne (by rw [hw, h, hs])
  rcases lt_trichotomy s₁ s₂ with h12 | rfl | h21
  · apply Bool.eq_iff_iff.mpr; rw [hXor h12 hn11 hn12, hXor h12 hn21 hn22]
    exact ⟨fun h ↦ hAux h12 hs hw hne h.1 h.2, fun h ↦ hAux h12 hs hw.symm (by rwa [← hw]) h.1 h.2⟩
  · simp
  · rw [Bool.xor_comm (decide (s₁ < w₁)), Bool.xor_comm (decide (s₁ < w₂))]
    apply Bool.eq_iff_iff.mpr; rw [hXor h21 hn12 hn11, hXor h21 hn22 hn21]
    exact ⟨fun h ↦ hAux h21 hs.symm hw (by rwa [← hs]) h.1 h.2,
      fun h ↦ hAux h21 hs.symm hw.symm (by rwa [← hw, ← hs]) h.1 h.2⟩

private theorem eqvGen_ne_implies_endpoint {X Y Z : FintypeCat.{u}}
    {P : CospanRep X Y} {Q : CospanRep Y Z}
    {u v : P.apex ⊕ Q.apex} (h : Relation.EqvGen (pushoutRel P Q) u v) (hne : u ≠ v) :
    (∃ e₁, bToApex P Q e₁ = u) ∧ (∃ e₂, bToApex P Q e₂ = v) := by
  induction h with
  | refl _ => exact False.elim (hne rfl)
  | rel _ _ hr =>
    rcases hr with ⟨y₀, rfl, rfl⟩
    exact ⟨⟨Sum.inl (toLex (Sum.inr (OrderDual.toDual y₀))), rfl⟩,
      ⟨Sum.inr (toLex (Sum.inl y₀)), rfl⟩⟩
  | symm _ _ _ ih => exact ⟨(ih hne.symm).2, (ih hne.symm).1⟩
  | trans x y z _ _ ih₁ ih₂ =>
    by_cases h1 : x = y
    · subst h1; exact ih₂ hne
    · by_cases h2 : y = z
      · subst h2; exact ih₁ hne
      · exact ⟨(ih₁ h1).1, (ih₂ h2).2⟩

private noncomputable def cutSide {X Y : FintypeCat.{u}} [LinearOrder X] [LinearOrder Y]
    (P : CospanRep X Y) (a₁ a₂ : X ⊕ₗ Yᵒᵈ) (p : P.apex) : Bool := by
  classical
  exact if h : ∃ w : X ⊕ₗ Yᵒᵈ, P.boundaryMap w = p then
    xor (decide (a₁ < h.choose)) (decide (a₂ < h.choose)) else false

private theorem cutSide_eq_xor {X Y : FintypeCat.{u}} [LinearOrder X] [LinearOrder Y]
    {P : CospanRep X Y} (hP : P.IsNonCrossing) {a₁ a₂ : X ⊕ₗ Yᵒᵈ} (w : X ⊕ₗ Yᵒᵈ)
    (ha : P.boundaryMap a₁ = P.boundaryMap a₂) (hne : P.boundaryMap w ≠ P.boundaryMap a₁) :
    cutSide P a₁ a₂ (P.boundaryMap w) = xor (decide (a₁ < w)) (decide (a₂ < w)) := by
  classical
  have hex : ∃ u : X ⊕ₗ Yᵒᵈ, P.boundaryMap u = P.boundaryMap w := ⟨w, rfl⟩
  dsimp only [cutSide]; rw [dite_eq_left hex]
  exact isNonCrossing_between_eq hP a₁ a₂ hex.choose w ha hex.choose_spec
    (by rw [hex.choose_spec]; exact hne)

private theorem bFlipEnd_inl_eq {X Y Z : FintypeCat.{u}} [LinearOrder X] [LinearOrder Y]
    (P : CospanRep X Y) (y : Y) (s : X ⊕ₗ Yᵒᵈ) (hsy : P.boundaryMap s ≠ P.inr y) :
    decide (s < toLex (Sum.inr (OrderDual.toDual y))) = !(bFlipEnd (Z := Z) (Sum.inl s) y) := by
  rcases toLex.surjective s with ⟨x₀ | y₀, rfl⟩
  · simp [bFlipEnd]
  · rcases OrderDual.toDual.surjective y₀ with ⟨y₀, rfl⟩
    have hy₀ : y₀ ≠ y := fun h ↦ hsy (by subst h; rfl)
    by_cases h1 : (toLex (Sum.inr (OrderDual.toDual y₀)) : X ⊕ₗ Yᵒᵈ) <
        toLex (Sum.inr (OrderDual.toDual y))
    · have h2 : y < y₀ := OrderDual.toDual_lt_toDual.mp (Sum.Lex.inr_lt_inr_iff.mp h1)
      change decide ((toLex (Sum.inr (OrderDual.toDual y₀)) : X ⊕ₗ Yᵒᵈ) <
        toLex (Sum.inr (OrderDual.toDual y))) = !decide (y₀ < y)
      rw [decide_eq_true h1, decide_eq_false (not_lt_of_gt h2)]; rfl
    · have h2 : y₀ < y := lt_of_le_of_ne (not_lt.mp fun h ↦ h1
        (Sum.Lex.inr_lt_inr_iff.mpr (OrderDual.toDual_lt_toDual.mpr h))) hy₀
      change decide ((toLex (Sum.inr (OrderDual.toDual y₀)) : X ⊕ₗ Yᵒᵈ) <
        toLex (Sum.inr (OrderDual.toDual y))) = !decide (y₀ < y)
      rw [decide_eq_false h1, decide_eq_true h2]; rfl

private theorem validSides_refl {X Y Z : FintypeCat.{u}}
    [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
    {P : CospanRep X Y} {Q : CospanRep Y Z} (hP : P.IsNonCrossing) (hQ : Q.IsNonCrossing)
    {C₁ C₂ : PushoutType P.inr Q.inl} (hC : C₁ ≠ C₂)
    (e₁ e₂ : BPoint X Y Z) (he : bToApex P Q e₁ = bToApex P Q e₂)
    (hC₁ : Quot.mk (pushoutRel P Q) (bToApex P Q e₁) = C₁) :
    ∃ sideP sideQ, ValidSides P Q C₂ e₁ e₂ sideP sideQ := by
  rcases e₁ with s₁ | t₁ <;> rcases e₂ with s₂ | t₂
  · have hs12 : P.boundaryMap s₁ = P.boundaryMap s₂ := Sum.inl.inj he
    refine ⟨cutSide P s₁ s₂, fun _ ↦ false, ?_, fun _ _ ↦ by simp [bTargetQ], ?_⟩
    · intro x hx
      exact cutSide_eq_xor hP (toLex (Sum.inl x)) hs12
        (fun h ↦ hC (hC₁ ▸ hx ▸ congrArg (Quot.mk (pushoutRel P Q) ∘ Sum.inl) h.symm))
    · intro y hy
      have hne : P.inr y ≠ P.boundaryMap s₁ :=
        fun h ↦ hC (hC₁ ▸ hy ▸ congrArg (Quot.mk (pushoutRel P Q) ∘ Sum.inl) h.symm)
      change xor (cutSide P s₁ s₂ (P.boundaryMap (toLex (Sum.inr (OrderDual.toDual y))))) false = _
      rw [Bool.xor_false, cutSide_eq_xor hP (toLex (Sum.inr (OrderDual.toDual y))) hs12 hne,
        bFlipEnd_inl_eq P y s₁ hne.symm,
        bFlipEnd_inl_eq P y s₂ (by rw [← hs12]; exact hne.symm)]
      cases bFlipEnd (Z := Z) (Sum.inl s₁) y <;> cases bFlipEnd (Z := Z) (Sum.inl s₂) y <;> rfl
  · simp [bToApex] at he
  · simp [bToApex] at he
  · have ht12 : Q.boundaryMap t₁ = Q.boundaryMap t₂ := Sum.inr.inj he
    refine ⟨fun _ ↦ false, cutSide Q t₁ t₂, fun _ _ ↦ by simp [bTargetP], ?_, ?_⟩
    · intro z hz
      exact cutSide_eq_xor hQ (toLex (Sum.inr (OrderDual.toDual z))) ht12
        (fun h ↦ hC (hC₁ ▸ hz ▸ congrArg (Quot.mk (pushoutRel P Q) ∘ Sum.inr) h.symm))
    · intro y hy
      have hyQ := (Quot.sound ⟨y, rfl, rfl⟩).symm.trans hy
      have hne : Q.inl y ≠ Q.boundaryMap t₁ :=
        fun h ↦ hC (hC₁ ▸ hyQ ▸ congrArg (Quot.mk (pushoutRel P Q) ∘ Sum.inr) h.symm)
      have hflip : ∀ t : Y ⊕ₗ Zᵒᵈ, decide (t < toLex (Sum.inl y)) =
          bFlipEnd (X := X) (Sum.inr t) y := fun t ↦ by
        rcases toLex.surjective t with ⟨y₀ | z₀, rfl⟩ <;> simp [bFlipEnd]
      change xor false (cutSide Q t₁ t₂ (Q.boundaryMap (toLex (Sum.inl y)))) = _
      rw [Bool.false_xor, cutSide_eq_xor hQ (toLex (Sum.inl y)) ht12 hne, hflip t₁, hflip t₂]

private theorem validSides_trans {X Y Z : FintypeCat.{u}}
    [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
    {P : CospanRep X Y} {Q : CospanRep Y Z} {C₂ : PushoutType P.inr Q.inl}
    {e₁ em e₂ : BPoint X Y Z} {sP₁ sP₂ : P.apex → Bool} {sQ₁ sQ₂ : Q.apex → Bool}
    (h₁ : ValidSides P Q C₂ e₁ em sP₁ sQ₁) (h₂ : ValidSides P Q C₂ em e₂ sP₂ sQ₂) :
    ValidSides P Q C₂ e₁ e₂ (fun p ↦ xor (sP₁ p) (sP₂ p)) (fun q ↦ xor (sQ₁ q) (sQ₂ q)) := by
  refine ⟨fun x hx ↦ ?_, fun z hz ↦ ?_, fun y hy ↦ ?_⟩
  · dsimp only; rw [h₁.1 x hx, h₂.1 x hx]
    cases bTargetP e₁ x <;> cases bTargetP em x <;> cases bTargetP e₂ x <;> rfl
  · dsimp only; rw [h₁.2.1 z hz, h₂.2.1 z hz]
    cases bTargetQ e₁ z <;> cases bTargetQ em z <;> cases bTargetQ e₂ z <;> rfl
  · have hb₁ := h₁.2.2 y hy; have hb₂ := h₂.2.2 y hy; dsimp only
    rw [show xor (xor (sP₁ (P.inr y)) (sP₂ (P.inr y))) (xor (sQ₁ (Q.inl y)) (sQ₂ (Q.inl y))) =
        xor (xor (sP₁ (P.inr y)) (sQ₁ (Q.inl y))) (xor (sP₂ (P.inr y)) (sQ₂ (Q.inl y))) from by
      cases sP₁ _ <;> cases sP₂ _ <;> cases sQ₁ _ <;> cases sQ₂ _ <;> rfl, hb₁, hb₂]
    cases bFlipEnd e₁ y <;> cases bFlipEnd em y <;> cases bFlipEnd e₂ y <;> rfl

private theorem validSides_of_eqvGen {X Y Z : FintypeCat.{u}}
    [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
    {P : CospanRep X Y} {Q : CospanRep Y Z} (hP : P.IsNonCrossing) (hQ : Q.IsNonCrossing)
    {C₁ C₂ : PushoutType P.inr Q.inl} (hC : C₁ ≠ C₂)
    {u v : P.apex ⊕ Q.apex} (h : Relation.EqvGen (pushoutRel P Q) u v) :
    ∀ e₁ e₂ : BPoint X Y Z, bToApex P Q e₁ = u → bToApex P Q e₂ = v →
      Quot.mk (pushoutRel P Q) u = C₁ → ∃ sideP sideQ, ValidSides P Q C₂ e₁ e₂ sideP sideQ := by
  induction h with
  | refl _ =>
    intro e₁ e₂ he₁ he₂ _; exact validSides_refl hP hQ hC e₁ e₂ (he₁.trans he₂.symm) (by rwa [he₁])
  | rel _ _ hr =>
    intro e₁ e₂ he₁ he₂ hC₁; rcases hr with ⟨y₀, rfl, rfl⟩
    let m₁ : BPoint X Y Z := Sum.inl (toLex (Sum.inr (OrderDual.toDual y₀)))
    let m₂ : BPoint X Y Z := Sum.inr (toLex (Sum.inl y₀))
    obtain ⟨_, _, h₁⟩ := validSides_refl hP hQ hC e₁ m₁ (by simpa [bToApex, m₁] using he₁)
      (by rwa [he₁])
    have hm : ValidSides P Q C₂ m₁ m₂ (fun _ ↦ false) (fun _ ↦ false) :=
      ⟨fun _ _ ↦ by simp [m₁, m₂, bTargetP], fun _ _ ↦ by simp [m₁, m₂, bTargetQ],
        fun _ _ ↦ by simp [m₁, m₂, bFlipEnd]; rfl⟩
    obtain ⟨_, _, h₂⟩ := validSides_refl hP hQ hC m₂ e₂ (by simpa [bToApex, m₂] using he₂.symm)
      (by rw [← hC₁]; exact (Quot.sound ⟨y₀, rfl, rfl⟩).symm)
    exact ⟨_, _, validSides_trans (validSides_trans h₁ hm) h₂⟩
  | symm x y hxy ih =>
    intro e₁ e₂ he₁ he₂ hC₁
    obtain ⟨sP, sQ, hv⟩ := ih e₂ e₁ he₂ he₁ ((Quot.eq.mpr hxy).trans hC₁)
    exact ⟨sP, sQ, fun x hx ↦ (hv.1 x hx).trans (Bool.xor_comm _ _),
      fun z hz ↦ (hv.2.1 z hz).trans (Bool.xor_comm _ _),
      fun y hy ↦ (hv.2.2 y hy).trans (Bool.xor_comm _ _)⟩
  | trans x y z hxy hyz ih₁ ih₂ =>
    intro e₁ e₂ he₁ he₂ hC₁
    by_cases h1 : x = y
    · subst h1; exact ih₂ e₁ e₂ he₁ he₂ hC₁
    · by_cases h2 : y = z
      · subst h2; exact ih₁ e₁ e₂ he₁ he₂ hC₁
      · obtain ⟨em, hem⟩ := (eqvGen_ne_implies_endpoint hxy h1).2
        obtain ⟨_, _, hv₁⟩ := ih₁ e₁ em he₁ hem hC₁
        obtain ⟨_, _, hv₂⟩ := ih₂ em e₂ hem he₂ ((Quot.eq.mpr hxy).symm.trans hC₁)
        exact ⟨_, _, validSides_trans hv₁ hv₂⟩

/-- Pushout composition of non-crossing cospan representatives is non-crossing. -/
theorem CospanRep.IsNonCrossing.comp {X Y Z : FintypeCat.{u}}
    [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
    {P : CospanRep X Y} {Q : CospanRep Y Z} (hP : P.IsNonCrossing) (hQ : Q.IsNonCrossing) :
    (P.comp Q).IsNonCrossing := by
  intro a b c d hab hbc hcd hac hbd; by_contra hne
  let C₂ := (P.comp Q).boundaryMap b
  have heqv : Relation.EqvGen (pushoutRel P Q)
      (bToApex P Q (bEmbedXZ Y a)) (bToApex P Q (bEmbedXZ Y c)) :=
    Quot.eq.mp (by rw [quot_bToApex_bEmbedXZ, quot_bToApex_bEmbedXZ]; exact hac)
  obtain ⟨sP, sQ, hv⟩ := validSides_of_eqvGen hP hQ hne heqv (bEmbedXZ Y a) (bEmbedXZ Y c)
    rfl rfl (quot_bToApex_bEmbedXZ P Q a)
  let sideC₂ : P.apex ⊕ Q.apex → Bool := Sum.elim sP sQ
  have hflipZero : ∀ w : X ⊕ₗ Zᵒᵈ, ∀ y : Y, bFlipEnd (bEmbedXZ Y w) y = false := fun w _ ↦ by
    rcases toLex.surjective w with ⟨x | z, rfl⟩ <;> rfl
  have hInv : ∀ u v : P.apex ⊕ Q.apex, Relation.EqvGen (pushoutRel P Q) u v →
      Quot.mk (pushoutRel P Q) u = C₂ → sideC₂ u = sideC₂ v := by
    intro u v huv hu; induction huv with
    | refl _ => rfl
    | rel _ _ hr =>
      rcases hr with ⟨y, rfl, rfl⟩
      have hb := hv.2.2 y hu; rw [hflipZero a y, hflipZero c y, Bool.xor_false] at hb
      cases hsP : sP (P.inr y) <;> cases hsQ : sQ (Q.inl y) <;> simp_all [sideC₂]
    | symm x y hxy ih => exact (ih ((Quot.eq.mpr hxy).trans hu)).symm
    | trans x y z hxy hyz ih₁ ih₂ =>
      exact (ih₁ hu).trans (ih₂ ((Quot.eq.mpr hxy).symm.trans hu))
  have hEqbd : sideC₂ (bToApex P Q (bEmbedXZ Y b)) = sideC₂ (bToApex P Q (bEmbedXZ Y d)) :=
    hInv _ _ (Quot.eq.mp (by rw [quot_bToApex_bEmbedXZ, quot_bToApex_bEmbedXZ]; exact hbd))
      (quot_bToApex_bEmbedXZ P Q b)
  have hEval : ∀ w : X ⊕ₗ Zᵒᵈ, (P.comp Q).boundaryMap w = C₂ →
      sideC₂ (bToApex P Q (bEmbedXZ Y w)) = xor (decide (a < w)) (decide (c < w)) := by
    intro w hwC2; rcases toLex.surjective w with ⟨x | z, rfl⟩
    · rw [← quot_bToApex_bEmbedXZ P Q (toLex (Sum.inl x))] at hwC2
      have htP : ∀ u : X ⊕ₗ Zᵒᵈ, bTargetP (bEmbedXZ Y u) x = decide (u < toLex (Sum.inl x)) :=
        fun u ↦ by rcases toLex.surjective u with ⟨x₀ | z₀, rfl⟩ <;> simp [bEmbedXZ, bTargetP]
      have hx := hv.1 x hwC2; rwa [htP a, htP c] at hx
    · rcases OrderDual.toDual.surjective z with ⟨z, rfl⟩
      rw [← quot_bToApex_bEmbedXZ P Q (toLex (Sum.inr (OrderDual.toDual z)))] at hwC2
      have htQ : ∀ u : X ⊕ₗ Zᵒᵈ,
          bTargetQ (bEmbedXZ Y u) z = decide (u < toLex (Sum.inr (OrderDual.toDual z))) :=
        fun u ↦ by rcases toLex.surjective u with ⟨x₀ | z₀, rfl⟩ <;> simp [bEmbedXZ, bTargetQ]
      have hz := hv.2.1 z hwC2; rwa [htQ a, htQ c] at hz
  rw [show sideC₂ (bToApex P Q (bEmbedXZ Y b)) = true from by
      rw [hEval b rfl, decide_eq_true hab, decide_eq_false (not_lt_of_gt hbc)]; rfl,
    show sideC₂ (bToApex P Q (bEmbedXZ Y d)) = false from by
      rw [hEval d hbd.symm, decide_eq_true (lt_trans hab (lt_trans hbc hcd)),
        decide_eq_true hcd]; rfl] at hEqbd
  exact Bool.false_ne_true hEqbd.symm

end CompNonCrossing

/-- Pushout composition preserves `Cospan.IsNonCrossing` when the shared intermediate boundary
object carries a linear order. -/
theorem Cospan.isNonCrossing_comp {X Y Z : Cospan.{u}}
    [LinearOrder X] [LinearOrder Y] [LinearOrder Z] {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : Cospan.IsNonCrossing f) (hg : Cospan.IsNonCrossing g) :
    Cospan.IsNonCrossing (f ≫ g) := by
  obtain ⟨P, rfl⟩ := Cospan.exists_mk f; obtain ⟨Q, rfl⟩ := Cospan.exists_mk g
  rw [Cospan.mk_comp_mk, Cospan.isNonCrossing_mk]; exact CospanRep.IsNonCrossing.comp hf hg

private theorem not_isNonCrossing_braiding_aux
    (L : LinearOrder (Cospan.of (finObj.{u} 1) ⊗ Cospan.of (finObj.{u} 1) : Cospan.{u}))
    (hL : L = @sumLexLinearOrder _ _ (finObjLinearOrder.{u} 1) (finObjLinearOrder.{u} 1)) :
    ¬ @Cospan.IsNonCrossing
        (Cospan.of (finObj.{u} 1) ⊗ Cospan.of (finObj.{u} 1))
        (Cospan.of (finObj.{u} 1) ⊗ Cospan.of (finObj.{u} 1))
        L L (β_ (Cospan.of (finObj.{u} 1)) (Cospan.of (finObj.{u} 1))).hom := by
  subst hL; rw [Cospan.braiding_hom_eq, Cospan.isoOfEquiv_hom]; intro hnc
  let X11 : Cospan.{u} := Cospan.of (finObj.{u} 1) ⊗ Cospan.of (finObj.{u} 1)
  let L11 : LinearOrder X11 :=
    @sumLexLinearOrder _ _ (finObjLinearOrder.{u} 1) (finObjLinearOrder.{u} 1)
  let P11 : CospanRep X11.asFintype X11.asFintype :=
    ⟨X11.asFintype, homMk (Equiv.sumComm _ _), 𝟙 X11.asFintype⟩
  have hnc' : @CospanRep.IsNonCrossing X11.asFintype X11.asFintype L11 L11 P11 :=
    (@Cospan.isNonCrossing_mk X11 X11 L11 L11 P11).mp hnc
  let u : finObj.{u} 1 := ULift.up (0 : Fin 1)
  let LD := @OrderDual.instLT _ L11.toLT
  have h12 : @LT.lt _ L11.toLT (Sum.inl u) (Sum.inr u) :=
    (@sumLexLinearOrder_lt_iff _ _ (finObjLinearOrder.{u} 1) (finObjLinearOrder.{u} 1) _ _).mpr
      (@Sum.Lex.inl_lt_inr _ _ (finObjLinearOrder.{u} 1).toLT (finObjLinearOrder.{u} 1).toLT u u)
  cases hnc' (toLex (Sum.inl (Sum.inl u))) (toLex (Sum.inl (Sum.inr u)))
    (toLex (Sum.inr (OrderDual.toDual (Sum.inr u))))
    (toLex (Sum.inr (OrderDual.toDual (Sum.inl u))))
    ((@Sum.Lex.inl_lt_inl_iff _ _ L11.toLT LD _ _).mpr h12)
    (@Sum.Lex.inl_lt_inr _ _ L11.toLT LD _ _)
    ((@Sum.Lex.inr_lt_inr_iff _ _ L11.toLT LD _ _).mpr
      ((@OrderDual.toDual_lt_toDual _ L11.toLT _ _).mpr h12)) rfl rfl

/-- The symmetry braiding `(β_ (Cospan.of (finObj 1)) (Cospan.of (finObj 1))).hom` is NOT
non-crossing under `sumLexLinearOrder (finObjLinearOrder 1) (finObjLinearOrder 1)`. -/
theorem Cospan.not_isNonCrossing_braiding_finOne :
    ¬ @Cospan.IsNonCrossing
        (Cospan.of (finObj.{u} 1) ⊗ Cospan.of (finObj.{u} 1))
        (Cospan.of (finObj.{u} 1) ⊗ Cospan.of (finObj.{u} 1))
        (@sumLexLinearOrder _ _ (finObjLinearOrder.{u} 1) (finObjLinearOrder.{u} 1))
        (@sumLexLinearOrder _ _ (finObjLinearOrder.{u} 1) (finObjLinearOrder.{u} 1))
        (β_ (Cospan.of (finObj.{u} 1)) (Cospan.of (finObj.{u} 1))).hom :=
  not_isNonCrossing_braiding_aux _ rfl

/-- Object of `OrderedCospan.{u}`: a finite-set cospan boundary `toCospan : Cospan.{u}` bundled
with an explicit linear order `linearOrder` on its carrier. -/
@[ext] structure OrderedCospan : Type (u + 1) where
  /-- Underlying finite-set cospan object. -/
  toCospan : Cospan.{u}
  /-- Explicit linear order on `toCospan`. -/
  linearOrder : LinearOrder toCospan

/-- Category of linearly ordered finite-set cospans `OrderedCospan.{u}`, with morphisms and
composition inherited from `PaperLib.FintypeCat.Cospan.{u}`. -/
@[instance_reducible]
instance instCategoryOrderedCospan : Category.{u + 1} OrderedCospan.{u} where
  Hom X Y := X.toCospan ⟶ Y.toCospan; id X := 𝟙 X.toCospan; comp f g := f ≫ g

/-- Generating singleton object `1` in `OrderedCospan.{u}` equipped with `finObjLinearOrder 1`. -/
@[expose] def OrderedCospan.finOne : OrderedCospan.{u} :=
  ⟨Cospan.of (finObj.{u} 1), finObjLinearOrder.{u} 1⟩

/-- Unfolding equation for `PaperLib.FintypeCat.OrderedCospan.finOne`. -/
theorem OrderedCospan.finOne_def :
    OrderedCospan.finOne.{u} = ⟨Cospan.of (finObj.{u} 1), finObjLinearOrder.{u} 1⟩ := rfl

/-- Monoidal structure data on `OrderedCospan.{u}` equipping `X ⊗ Y` with `sumLexLinearOrder`
and `𝟙_` with `finObjLinearOrder 0`. -/
@[instance_reducible]
noncomputable instance instMonoidalCategoryStructOrderedCospan :
    MonoidalCategoryStruct OrderedCospan.{u} where
  tensorObj X Y := ⟨X.toCospan ⊗ Y.toCospan, @sumLexLinearOrder _ _ X.linearOrder Y.linearOrder⟩
  whiskerLeft X {_ _} f := @MonoidalCategoryStruct.whiskerLeft Cospan.{u} _ _ X.toCospan _ _ f
  whiskerRight f Y := @MonoidalCategoryStruct.whiskerRight Cospan.{u} _ _ _ _ f Y.toCospan
  tensorHom f g := @MonoidalCategoryStruct.tensorHom Cospan.{u} _ _ _ _ _ _ f g
  tensorUnit := ⟨Cospan.of (finObj.{u} 0), finObjLinearOrder.{u} 0⟩
  associator X Y Z := ⟨(α_ X.toCospan Y.toCospan Z.toCospan).hom,
    (α_ X.toCospan Y.toCospan Z.toCospan).inv, (α_ X.toCospan Y.toCospan Z.toCospan).hom_inv_id,
    (α_ X.toCospan Y.toCospan Z.toCospan).inv_hom_id⟩
  leftUnitor X := ⟨(λ_ X.toCospan).hom, (λ_ X.toCospan).inv,
    (λ_ X.toCospan).hom_inv_id, (λ_ X.toCospan).inv_hom_id⟩
  rightUnitor X := ⟨(ρ_ X.toCospan).hom, (ρ_ X.toCospan).inv,
    (ρ_ X.toCospan).hom_inv_id, (ρ_ X.toCospan).inv_hom_id⟩

/-- Monoidal category structure on `OrderedCospan.{u}`. -/
noncomputable instance instMonoidalCategoryOrderedCospan : MonoidalCategory OrderedCospan.{u} :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun _ _ ↦ @MonoidalCategory.id_tensorHom_id Cospan.{u} _ _ _ _)
    (id_tensorHom := fun X {_ _} f ↦ @MonoidalCategory.id_tensorHom Cospan.{u} _ _ X.toCospan _ _ f)
    (tensorHom_id := fun {_ _} f Y ↦ @MonoidalCategory.tensorHom_id Cospan.{u} _ _ _ _ f Y.toCospan)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ ↦
      @MonoidalCategory.tensorHom_comp_tensorHom Cospan.{u} _ _ _ _ _ _ _ _ f₁ f₂ g₁ g₂)
    (associator_naturality := fun f₁ f₂ f₃ ↦
      @MonoidalCategory.associator_naturality Cospan.{u} _ _ _ _ _ _ _ _ f₁ f₂ f₃)
    (leftUnitor_naturality := fun f ↦ @MonoidalCategory.leftUnitor_naturality Cospan.{u} _ _ _ _ f)
    (rightUnitor_naturality := fun f ↦
      @MonoidalCategory.rightUnitor_naturality Cospan.{u} _ _ _ _ f)
    (pentagon := fun W X Y Z ↦
      @MonoidalCategory.pentagon Cospan.{u} _ _ W.toCospan X.toCospan Y.toCospan Z.toCospan)
    (triangle := fun X Y ↦ @MonoidalCategory.triangle Cospan.{u} _ _ X.toCospan Y.toCospan)

/-- Braided monoidal structure on `OrderedCospan.{u}` inherited from
`PaperLib.FintypeCat.Cospan.{u}`. -/
@[instance_reducible]
noncomputable instance instBraidedCategoryOrderedCospan : BraidedCategory OrderedCospan.{u} where
  braiding X Y := ⟨(β_ X.toCospan Y.toCospan).hom, (β_ X.toCospan Y.toCospan).inv,
    (β_ X.toCospan Y.toCospan).hom_inv_id, (β_ X.toCospan Y.toCospan).inv_hom_id⟩
  braiding_naturality_right X {_ _} f :=
    @BraidedCategory.braiding_naturality_right Cospan.{u} _ _ _ X.toCospan _ _ f
  braiding_naturality_left {_ _} f Z :=
    @BraidedCategory.braiding_naturality_left Cospan.{u} _ _ _ _ _ f Z.toCospan
  hexagon_forward X Y Z :=
    @BraidedCategory.hexagon_forward Cospan.{u} _ _ _ X.toCospan Y.toCospan Z.toCospan
  hexagon_reverse X Y Z :=
    @BraidedCategory.hexagon_reverse Cospan.{u} _ _ _ X.toCospan Y.toCospan Z.toCospan

/-- Symmetric monoidal structure on `OrderedCospan.{u}`. -/
noncomputable instance instSymmetricCategoryOrderedCospan :
    SymmetricCategory OrderedCospan.{u} where
  symmetry X Y := @SymmetricCategory.symmetry Cospan.{u} _ _ _ X.toCospan Y.toCospan

/-- The four special commutative Frobenius generators lifted to `OrderedCospan.{u}`. -/
inductive OrderedCospanTensorGen : MorphismProperty OrderedCospan.{u} where
  | mu : OrderedCospanTensorGen
      (X := OrderedCospan.finOne.{u} ⊗ OrderedCospan.finOne.{u})
      (Y := OrderedCospan.finOne.{u}) cospanMuTensor.{u}
  | eta : OrderedCospanTensorGen
      (X := 𝟙_ OrderedCospan.{u}) (Y := OrderedCospan.finOne.{u}) cospanEta.{u}
  | delta : OrderedCospanTensorGen
      (X := OrderedCospan.finOne.{u})
      (Y := OrderedCospan.finOne.{u} ⊗ OrderedCospan.finOne.{u}) cospanDeltaTensor.{u}
  | epsilon : OrderedCospanTensorGen
      (X := OrderedCospan.finOne.{u}) (Y := 𝟙_ OrderedCospan.{u}) cospanEpsilon.{u}

/-- Non-crossing predicate on morphisms of `OrderedCospan.{u}`. -/
def OrderedCospan.IsNonCrossing {X Y : OrderedCospan.{u}} (f : X ⟶ Y) : Prop :=
  @Cospan.IsNonCrossing X.toCospan Y.toCospan X.linearOrder Y.linearOrder f

/-- Characterization of `PaperLib.FintypeCat.OrderedCospan.IsNonCrossing`. -/
theorem OrderedCospan.isNonCrossing_def {X Y : OrderedCospan.{u}} (f : X ⟶ Y) :
    OrderedCospan.IsNonCrossing f ↔
      @Cospan.IsNonCrossing X.toCospan Y.toCospan X.linearOrder Y.linearOrder f := Iff.rfl

private theorem orderedCospan_isNonCrossing_of_subsingleton {X Y : OrderedCospan.{u}}
    (P : CospanRep X.toCospan.asFintype Y.toCospan.asFintype) [Subsingleton P.apex] :
    OrderedCospan.IsNonCrossing (X := X) (Y := Y) (Cospan.mk P) :=
  @Cospan.isNonCrossing_of_subsingleton X.toCospan Y.toCospan X.linearOrder Y.linearOrder P _

private theorem orderedCospan_isNonCrossing_of_orderIso {X Y : OrderedCospan.{u}}
    (e : @OrderIso X.toCospan Y.toCospan X.linearOrder.toLE Y.linearOrder.toLE) :
    OrderedCospan.IsNonCrossing (X := X) (Y := Y) (Cospan.isoOfEquiv e.toEquiv).hom :=
  @Cospan.isNonCrossing_of_orderIso X.toCospan Y.toCospan X.linearOrder Y.linearOrder e

private theorem orderedCospan_isNonCrossing_of_orderIso_inv {X Y : OrderedCospan.{u}}
    (e : @OrderIso Y.toCospan X.toCospan Y.linearOrder.toLE X.linearOrder.toLE) :
    OrderedCospan.IsNonCrossing (X := X) (Y := Y) (Cospan.isoOfEquiv e.toEquiv).inv := by
  rw [isoOfEquiv_inv_eq_symm_hom]; exact orderedCospan_isNonCrossing_of_orderIso (RelIso.symm e)

private theorem orderedCospan_isNonCrossing_comp {X Y Z : OrderedCospan.{u}}
    {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : OrderedCospan.IsNonCrossing f) (hg : OrderedCospan.IsNonCrossing g) :
    OrderedCospan.IsNonCrossing (f ≫ g) :=
  @Cospan.isNonCrossing_comp X.toCospan Y.toCospan Z.toCospan
    X.linearOrder Y.linearOrder Z.linearOrder f g hf hg

private theorem orderedCospan_isNonCrossing_tensorHom {X₁ Y₁ X₂ Y₂ : OrderedCospan.{u}}
    {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂}
    (hf : OrderedCospan.IsNonCrossing f) (hg : OrderedCospan.IsNonCrossing g) :
    OrderedCospan.IsNonCrossing (f ⊗ₘ g) :=
  @Cospan.isNonCrossing_tensorHom X₁.toCospan Y₁.toCospan X₂.toCospan Y₂.toCospan
    X₁.linearOrder Y₁.linearOrder X₂.linearOrder Y₂.linearOrder f g hf hg

/-- Every morphism in the non-braided monoidal closure `MonoidalGen OrderedCospanTensorGen` is
non-crossing. -/
theorem monoidalGen_orderedCospan_isNonCrossing {X Y : OrderedCospan.{u}} {f : X ⟶ Y}
    (hf : MonoidalGen OrderedCospanTensorGen f) : OrderedCospan.IsNonCrossing f := by
  induction hf with
  | of hg => cases hg with
    | mu => rw [cospanMuTensor_eq_mk]; exact orderedCospan_isNonCrossing_of_subsingleton _
    | eta => rw [cospanEta_eq_mk]; exact orderedCospan_isNonCrossing_of_subsingleton _
    | delta => rw [cospanDeltaTensor_eq_mk]; exact orderedCospan_isNonCrossing_of_subsingleton _
    | epsilon => rw [cospanEpsilon_eq_mk]; exact orderedCospan_isNonCrossing_of_subsingleton _
  | id X =>
    change @Cospan.IsNonCrossing X.toCospan X.toCospan X.linearOrder X.linearOrder (𝟙 X.toCospan)
    rw [← isoOfEquiv_refl_hom X.toCospan]
    exact orderedCospan_isNonCrossing_of_orderIso (@OrderIso.refl X.toCospan X.linearOrder.toLE)
  | comp _ _ ih₁ ih₂ => exact orderedCospan_isNonCrossing_comp ih₁ ih₂
  | tensorHom _ _ ih₁ ih₂ => exact orderedCospan_isNonCrossing_tensorHom ih₁ ih₂
  | associator_hom X Y Z =>
    rw [show (α_ X Y Z).hom = (Cospan.isoOfEquiv (@sumLexAssocOrderIso X.toCospan Y.toCospan
      Z.toCospan X.linearOrder Y.linearOrder Z.linearOrder).toEquiv).hom from
      Cospan.associator_hom_eq _ _ _]; exact orderedCospan_isNonCrossing_of_orderIso _
  | associator_inv X Y Z =>
    rw [show (α_ X Y Z).inv = (Cospan.isoOfEquiv (@sumLexAssocOrderIso X.toCospan Y.toCospan
      Z.toCospan X.linearOrder Y.linearOrder Z.linearOrder).toEquiv).inv from
      Cospan.associator_inv_eq _ _ _]
    exact orderedCospan_isNonCrossing_of_orderIso_inv (X := X ⊗ (Y ⊗ Z)) (Y := (X ⊗ Y) ⊗ Z)
      (@sumLexAssocOrderIso X.toCospan Y.toCospan Z.toCospan
        X.linearOrder Y.linearOrder Z.linearOrder)
  | leftUnitor_hom X =>
    rw [show (λ_ X).hom = (Cospan.isoOfEquiv (@emptySumOrderIso (Cospan.of (finObj.{u} 0))
      X.toCospan (finObjLinearOrder.{u} 0) X.linearOrder _).toEquiv).hom from
      Cospan.leftUnitor_hom_eq _]; exact orderedCospan_isNonCrossing_of_orderIso _
  | leftUnitor_inv X =>
    rw [show (λ_ X).inv = (Cospan.isoOfEquiv (@emptySumOrderIso (Cospan.of (finObj.{u} 0))
      X.toCospan (finObjLinearOrder.{u} 0) X.linearOrder _).toEquiv).inv from
      Cospan.leftUnitor_inv_eq _]
    exact orderedCospan_isNonCrossing_of_orderIso_inv (X := X) (Y := 𝟙_ OrderedCospan.{u} ⊗ X)
      (@emptySumOrderIso (Cospan.of (finObj.{u} 0)) X.toCospan (finObjLinearOrder.{u} 0)
        X.linearOrder _)
  | rightUnitor_hom X =>
    rw [show (ρ_ X).hom = (Cospan.isoOfEquiv (@sumEmptyOrderIso X.toCospan
      (Cospan.of (finObj.{u} 0)) X.linearOrder (finObjLinearOrder.{u} 0) _).toEquiv).hom from
      Cospan.rightUnitor_hom_eq _]; exact orderedCospan_isNonCrossing_of_orderIso _
  | rightUnitor_inv X =>
    rw [show (ρ_ X).inv = (Cospan.isoOfEquiv (@sumEmptyOrderIso X.toCospan
      (Cospan.of (finObj.{u} 0)) X.linearOrder (finObjLinearOrder.{u} 0) _).toEquiv).inv from
      Cospan.rightUnitor_inv_eq _]
    exact orderedCospan_isNonCrossing_of_orderIso_inv (X := X) (Y := X ⊗ 𝟙_ OrderedCospan.{u})
      (@sumEmptyOrderIso X.toCospan (Cospan.of (finObj.{u} 0)) X.linearOrder
        (finObjLinearOrder.{u} 0) _)

/-- Every morphism in the strict closure `StrictTensorCompGen OrderedCospanTensorGen` is
non-crossing. -/
theorem strictTensorCompGen_orderedCospan_isNonCrossing {X Y : OrderedCospan.{u}} {f : X ⟶ Y}
    (hf : StrictTensorCompGen OrderedCospanTensorGen f) : OrderedCospan.IsNonCrossing f :=
  monoidalGen_orderedCospan_isNonCrossing hf.to_monoidalGen

/-- Sharpness of non-braided monoidal closure: the braiding
`(β_ OrderedCospan.finOne OrderedCospan.finOne).hom` does not belong to
`MonoidalGen OrderedCospanTensorGen`. -/
theorem not_monoidalGen_orderedCospan_braiding :
    ¬ MonoidalGen OrderedCospanTensorGen
        (β_ OrderedCospan.finOne.{u} OrderedCospan.finOne.{u}).hom :=
  fun h ↦ Cospan.not_isNonCrossing_braiding_finOne (monoidalGen_orderedCospan_isNonCrossing h)

/-- Sharpness of strict tensor-and-composition closure: the braiding
`(β_ OrderedCospan.finOne OrderedCospan.finOne).hom` does not belong to
`StrictTensorCompGen OrderedCospanTensorGen`. -/
theorem not_strictTensorCompGen_orderedCospan_braiding :
    ¬ StrictTensorCompGen OrderedCospanTensorGen
        (β_ OrderedCospan.finOne.{u} OrderedCospan.finOne.{u}).hom :=
  fun h ↦ not_monoidalGen_orderedCospan_braiding h.to_monoidalGen

end NonCrossing

end PaperLib.FintypeCat
