module

public import PaperLib.Algebra.Order.Hoop.Filter
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Basic.Finite.Sum

/-!
# Ordinal Sums of Bosbach–Büchi–Owens Hoops

This module constructs the ordinal sum `PaperLib.Hoop.OrdinalSum A B` of two Bosbach–Büchi–Owens
hoops `A` and `B` on `{x : A // x ≠ 1} ⊕ B`, placing `A \ {1}` strictly below `B` with top/unit
`inr 1`. We prove that `inrHom : B →ₕ OrdinalSum A B` is an injective filter homomorphism onto
`inrFilter A B` with `(inrFilter A B).Quotient ≃ₕ A`, exhibit the five-element non-prelinear finite
hoop `DiamondTopHoop = OrdinalSum (Bool × Bool) Bool`, and establish the unbounded idempotent-free
filter properties of `OrdinalSum Bool NonposIntHoop`.

## Main definitions

- `PaperLib.Hoop.OrdinalSum`, `PaperLib.Hoop.OrdinalSum.inl`, `PaperLib.Hoop.OrdinalSum.inlSub`,
  `PaperLib.Hoop.OrdinalSum.inr`, `PaperLib.Hoop.OrdinalSum.equivSum`,
  `PaperLib.Hoop.OrdinalSum.casesOn`, `PaperLib.Hoop.OrdinalSum.instCommMonoid`,
  `PaperLib.Hoop.OrdinalSum.instPartialOrder`, `PaperLib.Hoop.OrdinalSum.instHoop`.
- `PaperLib.Hoop.OrdinalSum.inrHom`, `PaperLib.Hoop.OrdinalSum.inrFilter`,
  `PaperLib.Hoop.OrdinalSum.inrFilterEquiv`, `PaperLib.Hoop.OrdinalSum.quotHom`,
  `PaperLib.Hoop.OrdinalSum.quotientInrFilterEquiv`.
- `PaperLib.Hoop.DiamondTopHoop`.

## Main results

- `PaperLib.Hoop.mul_ne_one_of_ne_one`, `PaperLib.Hoop.imp_ne_one_of_not_le`,
  `PaperLib.Hoop.OrdinalSum.card`, `PaperLib.Hoop.OrdinalSum.isNaturallyOrdered`.
- `PaperLib.Hoop.OrdinalSum.inrHom_injective`, `PaperLib.Hoop.OrdinalSum.isFilterHom_inrHom`,
  `PaperLib.Hoop.OrdinalSum.quotHom_surjective`, `PaperLib.Hoop.OrdinalSum.ker_quotHom`.
- `PaperLib.Hoop.card_diamondTopHoop`, `PaperLib.Hoop.exists_isLUB_imp_ne_one_diamondTopHoop`,
  `PaperLib.Hoop.not_forall_isLUB_imp_one_diamondTopHoop`.
- `PaperLib.Hoop.quotient_inrFilter_bool_nonposIntHoop`,
  `PaperLib.Hoop.idempotents_inrFilter_bool_nonposIntHoop`,
  `PaperLib.Hoop.not_exists_bot_inrFilter_bool_nonposIntHoop`.

## References

- B. Bosbach, *Komplementäre Halbgruppen. Axiomatik und Arithmetik*, Fundamenta Mathematicae 64
  (1969), 257–287, DOI `10.4064/fm-64-3-257-287`.
- W. J. Blok and I. M. A. Ferreirim, *On the structure of hoops*, Algebra Universalis 43 (2000),
  233–257, DOI `10.1007/s000120050156`.
- N. Galatos, P. Jipsen, T. Kowalski, and H. Ono, *Residuated Lattices: An Algebraic Glimpse at
  Substructural Logics*, Elsevier, Amsterdam, 2007, DOI `10.1016/s0049-237x(07)x8002-9`.
-/

public section

namespace PaperLib

namespace Hoop
open scoped Hoop

/-- In any hoop, the product of two elements distinct from `1` is distinct from `1`. -/
theorem mul_ne_one_of_ne_one {A : Type*} [Hoop A] {x y : A} (hx : x ≠ 1) (hy : y ≠ 1) :
    x * y ≠ 1 :=
  fun h ↦ (And.imp hx hy (mul_eq_one_iff.mp h)).1

/-- In any hoop, `x ⇝ y ≠ 1` whenever `¬ x ≤ y`. -/
theorem imp_ne_one_of_not_le {A : Type*} [Hoop A] {x y : A} (h : ¬ x ≤ y) : (x ⇝ y) ≠ 1 :=
  fun h1 ↦ h (imp_eq_one_iff.mp h1)

/-! ### Carrier, Constructors, and Type-Level Instances for `Hoop.OrdinalSum` -/

/-- The *ordinal sum* `A ⊕ B` of two hoops `A` and `B`, realized on `{x : A // x ≠ 1} ⊕ B` so
that `A \ {1}` lies strictly below `B` and `1_B` serves as the top/unit element. -/
@[expose] def OrdinalSum (A B : Type*) [One A] : Type _ := {x : A // x ≠ 1} ⊕ B

namespace OrdinalSum

section Carrier
variable {A B : Type*} [One A]

/-- Lower-summand constructor embedding `x : A` with `hx : x ≠ 1` into `OrdinalSum A B`. -/
@[expose] def inl (x : A) (hx : x ≠ 1) : OrdinalSum A B := Sum.inl ⟨x, hx⟩

/-- Lower-summand subtype constructor embedding `u : {x : A // x ≠ 1}` into `OrdinalSum A B`. -/
@[expose] def inlSub (u : {x : A // x ≠ 1}) : OrdinalSum A B := Sum.inl u

/-- Upper-summand constructor embedding `y : B` into `OrdinalSum A B`. -/
@[expose] def inr (y : B) : OrdinalSum A B := Sum.inr y

/-- Canonical bijection between `OrdinalSum A B` and `{x : A // x ≠ 1} ⊕ B`. -/
@[expose] def equivSum : OrdinalSum A B ≃ {x : A // x ≠ 1} ⊕ B := Equiv.refl _

/-- Definitional expansion of `OrdinalSum.inlSub` in terms of `OrdinalSum.inl`. -/
theorem inlSub_def (u : {x : A // x ≠ 1}) : (inlSub u : OrdinalSum A B) = inl u.1 u.2 := rfl

@[simp, grind =] theorem inlSub_mk (x : A) (hx : x ≠ 1) :
    (inlSub ⟨x, hx⟩ : OrdinalSum A B) = inl x hx := rfl

/-- Definitional expansion of `OrdinalSum.equivSum`. -/
theorem equivSum_def : (equivSum : OrdinalSum A B ≃ {x : A // x ≠ 1} ⊕ B) = Equiv.refl _ := rfl

@[simp, grind =] theorem equivSum_inl (x : A) (hx : x ≠ 1) :
    equivSum (inl x hx : OrdinalSum A B) = Sum.inl ⟨x, hx⟩ := rfl

@[simp, grind =] theorem equivSum_inlSub (u : {x : A // x ≠ 1}) :
    equivSum (inlSub u : OrdinalSum A B) = Sum.inl u := rfl

@[simp, grind =] theorem equivSum_inr (y : B) :
    equivSum (inr y : OrdinalSum A B) = Sum.inr y := rfl

@[simp, grind =] theorem equivSum_symm_inl (u : {x : A // x ≠ 1}) :
    (equivSum : OrdinalSum A B ≃ _).symm (Sum.inl u) = inl u.1 u.2 := rfl

@[simp, grind =] theorem equivSum_symm_inr (y : B) :
    (equivSum : OrdinalSum A B ≃ _).symm (Sum.inr y) = inr y := rfl

/-- `OrdinalSum.inlSub` is injective. -/
theorem inlSub_injective : Function.Injective (inlSub : {x : A // x ≠ 1} → OrdinalSum A B) :=
  Sum.inl_injective

/-- `OrdinalSum.inr` is injective. -/
theorem inr_injective : Function.Injective (inr : B → OrdinalSum A B) := Sum.inr_injective

@[simp, grind =] theorem inl_inj {x y : A} {hx : x ≠ 1} {hy : y ≠ 1} :
    (inl x hx : OrdinalSum A B) = inl y hy ↔ x = y := by
  change (Sum.inl ⟨x, hx⟩ : {a : A // a ≠ 1} ⊕ B) = Sum.inl ⟨y, hy⟩ ↔ x = y
  rw [Sum.inl.injEq, Subtype.mk.injEq]

@[simp, grind =] theorem inlSub_inj {u v : {x : A // x ≠ 1}} :
    (inlSub u : OrdinalSum A B) = inlSub v ↔ u = v := Sum.inl_injective.eq_iff

@[simp, grind =] theorem inr_inj {x y : B} : (inr x : OrdinalSum A B) = inr y ↔ x = y :=
  Sum.inr_injective.eq_iff

@[simp] theorem inl_ne_inr {x : A} {hx : x ≠ 1} {y : B} :
    (inl x hx : OrdinalSum A B) ≠ inr y := Sum.inl_ne_inr

@[simp] theorem inr_ne_inl {y : B} {x : A} {hx : x ≠ 1} :
    (inr y : OrdinalSum A B) ≠ inl x hx := Sum.inr_ne_inl

/-- Case analysis principle on `OrdinalSum A B` decomposing elements into `inl x hx` (`x ≠ 1`) and
`inr y`. -/
@[expose, elab_as_elim, cases_eliminator]
def casesOn {motive : OrdinalSum A B → Sort*} (u : OrdinalSum A B)
    (inl : ∀ (x : A) (hx : x ≠ 1), motive (OrdinalSum.inl x hx))
    (inr : ∀ y : B, motive (OrdinalSum.inr y)) : motive u :=
  match u with
  | Sum.inl ⟨x, hx⟩ => inl x hx
  | Sum.inr y => inr y

@[simp, grind =] theorem casesOn_inl {motive : OrdinalSum A B → Sort*} (x : A) (hx : x ≠ 1)
    (h₁ : ∀ (a : A) (ha : a ≠ 1), motive (inl a ha)) (h₂ : ∀ y : B, motive (inr y)) :
    casesOn (inl x hx) h₁ h₂ = h₁ x hx := rfl

@[simp, grind =] theorem casesOn_inr {motive : OrdinalSum A B → Sort*} (y : B)
    (h₁ : ∀ (a : A) (ha : a ≠ 1), motive (inl a ha)) (h₂ : ∀ b : B, motive (inr b)) :
    casesOn (inr y) h₁ h₂ = h₂ y := rfl

/-- `OrdinalSum A B` is inhabited by `inr 1`. -/
instance instInhabited [One B] : Inhabited (OrdinalSum A B) := ⟨inr 1⟩

/-- Finiteness of `OrdinalSum A B` when both `A` and `B` are finite. -/
instance instFinite [Finite A] [Finite B] : Finite (OrdinalSum A B) :=
  Finite.of_equiv _ equivSum.symm

/-- Decidable equality on `OrdinalSum A B` when both `A` and `B` have decidable equality. -/
instance instDecidableEq [DecidableEq A] [DecidableEq B] : DecidableEq (OrdinalSum A B) :=
  equivSum.decidableEq

/-- `OrdinalSum A B` is nontrivial whenever `A` is nontrivial and `B` has `1`. -/
instance instNontrivialLeft [Nontrivial A] [One B] : Nontrivial (OrdinalSum A B) :=
  let ⟨x, hx⟩ := exists_ne (1 : A); ⟨inl x hx, inr 1, inl_ne_inr⟩

/-- `OrdinalSum A B` is nontrivial whenever the upper hoop `B` is nontrivial. -/
instance instNontrivialRight [Nontrivial B] : Nontrivial (OrdinalSum A B) :=
  inr_injective.nontrivial

/-- `OrdinalSum A B` is infinite whenever the upper hoop `B` is infinite. -/
instance instInfiniteRight [Infinite B] : Infinite (OrdinalSum A B) :=
  Infinite.of_injective inr inr_injective

/-- Cardinality of a finite ordinal sum: `|A ⊕ B| = |A| - 1 + |B|` (`1 ≤ |A|` always holds). -/
theorem card [Finite A] [Finite B] :
    Nat.card (OrdinalSum A B) = Nat.card A - 1 + Nat.card B := by
  classical
  have h1 : Nat.card {x : A // x = 1} = 1 := by
    have e : {x : A // x = 1} ≃ Unit :=
      ⟨fun _ ↦ (), fun _ ↦ ⟨1, rfl⟩, fun a ↦ Subtype.ext a.2.symm, fun _ ↦ rfl⟩
    rw [Nat.card_congr e, Nat.card_unique]
  have hsub : 1 + Nat.card {x : A // x ≠ 1} = Nat.card A := by
    rw [← h1, ← Nat.card_sum]; exact Nat.card_congr (Equiv.sumCompl (· = (1 : A)))
  have hsum : Nat.card (OrdinalSum A B) = Nat.card {x : A // x ≠ 1} + Nat.card B := by
    rw [Nat.card_congr equivSum, Nat.card_sum]
  omega
end Carrier

/-! ### Monoid, Partial Order, and Naturally Ordered Hoop Structure on `OrdinalSum A B` -/

section HoopStructure
variable {A B : Type*} [Hoop A] [Hoop B]

/-- Commutative monoid structure on `OrdinalSum A B` with unit `inr 1` and lower-absorbing
cross-summand multiplication. -/
instance instCommMonoid : CommMonoid (OrdinalSum A B) where
  one := inr 1
  mul
    | Sum.inl x, Sum.inl y => inl (x.1 * y.1) (mul_ne_one_of_ne_one x.2 y.2)
    | Sum.inr x, Sum.inr y => inr (x * y)
    | Sum.inl x, Sum.inr _ => inl x.1 x.2
    | Sum.inr _, Sum.inl y => inl y.1 y.2
  mul_assoc u v w := by
    cases u <;> cases v <;> cases w <;>
      first | rfl | exact inl_inj.mpr (mul_assoc _ _ _) | exact congrArg inr (mul_assoc _ _ _)
  one_mul u := by
    cases u
    exacts [rfl, congrArg inr (one_mul _)]
  mul_one u := by
    cases u
    exacts [rfl, congrArg inr (mul_one _)]
  mul_comm u v := by
    cases u <;> cases v
    exacts [inl_inj.mpr (mul_comm _ _), rfl, rfl, congrArg inr (mul_comm _ _)]

/-- Partial order on `OrdinalSum A B` placing every `inl x hx` strictly below every `inr y` and
preserving the internal hoop orders on `A \ {1}` and `B`. -/
instance instPartialOrder : PartialOrder (OrdinalSum A B) where
  le
    | Sum.inl x, Sum.inl y => x.1 ≤ y.1
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => False
    | Sum.inr x, Sum.inr y => x ≤ y
  le_refl u := by cases u <;> exact le_refl _
  le_trans u v w := by
    cases u <;> cases v <;> cases w
    exacts [le_trans, fun _ _ ↦ trivial, fun _ h ↦ h.elim, fun _ _ ↦ trivial,
      fun h _ ↦ h.elim, fun h _ ↦ h.elim, fun _ h ↦ h.elim, le_trans]
  le_antisymm u v := by
    cases u <;> cases v
    exacts [fun h₁ h₂ ↦ inl_inj.mpr (le_antisymm h₁ h₂), fun _ h ↦ h.elim,
      fun h _ ↦ h.elim, fun h₁ h₂ ↦ congrArg inr (le_antisymm h₁ h₂)]

/-- The ordinal sum `OrdinalSum A B` is a naturally ordered commutative monoid. -/
theorem isNaturallyOrdered : IsNaturallyOrdered (OrdinalSum A B) := fun u v ↦ by
  cases u with
  | inl x hx =>
    cases v with
    | inl y hy =>
      change x ≤ y ↔ ∃ w : OrdinalSum A B, inl y hy * w = inl x hx
      refine ⟨fun hxy ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
      · by_cases hyx : y ≤ x
        · exact ⟨inr 1, by change inl y hy = inl x hx; exact inl_inj.mpr (le_antisymm hyx hxy)⟩
        · refine ⟨inl (y ⇝ x) (imp_ne_one_of_not_le hyx), inl_inj.mpr ?_⟩
          rw [← inf_eq_mul_imp, inf_eq_right.mpr hxy]
      · cases w with
        | inl z _ => exact inl_inj.mp hw ▸ mul_le_left y z
        | inr _ => exact (inl_inj.mp hw).ge
    | inr _ => exact ⟨fun _ ↦ ⟨inl x hx, rfl⟩, fun _ ↦ trivial⟩
  | inr x =>
    cases v with
    | inl _ _ => refine ⟨False.elim, fun ⟨w, hw⟩ ↦ by cases w <;> exact inl_ne_inr hw⟩
    | inr y =>
      change x ≤ y ↔ ∃ w : OrdinalSum A B, inr y * w = inr x
      refine ⟨fun hxy ↦ ⟨inr (y ⇝ x), congrArg inr ?_⟩, fun ⟨w, hw⟩ ↦ ?_⟩
      · rw [← inf_eq_mul_imp, inf_eq_right.mpr hxy]
      · cases w with
        | inl _ _ => exact (inl_ne_inr hw).elim
        | inr z => exact inr_inj.mp hw ▸ mul_le_left y z

/-- Canonical hoop structure on `OrdinalSum A B` extending `instCommMonoid` and
`instPartialOrder`. -/
noncomputable instance instHoop : Hoop (OrdinalSum A B) :=
  let imp : OrdinalSum A B → OrdinalSum A B → OrdinalSum A B
    | Sum.inl x, Sum.inl y =>
      @dite _ (x.1 ≤ y.1) (Classical.propDecidable _) (fun _ ↦ 1)
        (fun h ↦ inl (x.1 ⇝ y.1) (imp_ne_one_of_not_le h))
    | Sum.inr x, Sum.inr y => inr (x ⇝ y)
    | Sum.inl _, Sum.inr _ => 1
    | Sum.inr _, Sum.inl y => inl y.1 y.2
  ofNaturallyOrdered isNaturallyOrdered imp fun u v w ↦ by
    cases u with
    | inl a ha =>
      cases v with
      | inl b _ =>
        cases w with
        | inl c _ =>
          change a * b ≤ c ↔ inl a ha ≤ @dite _ (b ≤ c) (Classical.propDecidable _) _ _
          by_cases hbc : b ≤ c
          · rw [dite_eq_left_of_eq_true (eq_true hbc)]
            exact ⟨fun _ ↦ trivial, fun _ ↦ (mul_le_right a b).trans hbc⟩
          · rw [dite_eq_right_of_eq_false (eq_false hbc)]; exact mul_le_iff_le_imp
        | inr _ => exact Iff.rfl
      | inr _ => cases w <;> exact Iff.rfl
    | inr a =>
      cases v with
      | inl b _ =>
        cases w with
        | inl c _ =>
          change b ≤ c ↔ inr a ≤ @dite _ (b ≤ c) (Classical.propDecidable _) _ _
          by_cases hbc : b ≤ c
          · rw [dite_eq_left_of_eq_true (eq_true hbc)]; exact ⟨fun _ ↦ le_one a, fun _ ↦ hbc⟩
          · rw [dite_eq_right_of_eq_false (eq_false hbc)]
            exact ⟨fun h ↦ (hbc h).elim, False.elim⟩
        | inr _ => exact ⟨fun _ ↦ le_one a, fun _ ↦ trivial⟩
      | inr _ =>
        cases w with
        | inl _ _ => exact Iff.rfl
        | inr _ => exact mul_le_iff_le_imp

@[simp, grind =] theorem inr_one : (inr 1 : OrdinalSum A B) = 1 := rfl

@[simp] theorem inl_ne_one (x : A) (hx : x ≠ 1) : (inl x hx : OrdinalSum A B) ≠ 1 := inl_ne_inr

@[simp, grind =] theorem inr_eq_one_iff {y : B} : (inr y : OrdinalSum A B) = 1 ↔ y = 1 := inr_inj

@[simp, grind =] theorem inl_mul_inl (x y : A) (hx : x ≠ 1) (hy : y ≠ 1) :
    (inl x hx : OrdinalSum A B) * inl y hy = inl (x * y) (mul_ne_one_of_ne_one hx hy) := rfl

@[simp, grind =] theorem inr_mul_inr (x y : B) :
    (inr x : OrdinalSum A B) * inr y = inr (x * y) := rfl

@[simp, grind =] theorem inl_mul_inr (x : A) (hx : x ≠ 1) (y : B) :
    (inl x hx : OrdinalSum A B) * inr y = inl x hx := rfl

@[simp, grind =] theorem inr_mul_inl (x : B) (y : A) (hy : y ≠ 1) :
    (inr x : OrdinalSum A B) * inl y hy = inl y hy := rfl

@[simp, grind =] theorem inl_imp_inl_of_le {x y : A} {hx : x ≠ 1} {hy : y ≠ 1} (h : x ≤ y) :
    (inl x hx : OrdinalSum A B) ⇝ inl y hy = 1 := dite_eq_left_of_eq_true (eq_true h)

@[simp, grind =] theorem inl_imp_inl_of_not_le {x y : A} {hx : x ≠ 1} {hy : y ≠ 1} (h : ¬ x ≤ y) :
    (inl x hx : OrdinalSum A B) ⇝ inl y hy = inl (x ⇝ y) (imp_ne_one_of_not_le h) :=
  dite_eq_right_of_eq_false (eq_false h)

@[simp, grind =] theorem inr_imp_inr (x y : B) :
    (inr x : OrdinalSum A B) ⇝ inr y = inr (x ⇝ y) := rfl

@[simp, grind =] theorem inl_imp_inr (x : A) (hx : x ≠ 1) (y : B) :
    (inl x hx : OrdinalSum A B) ⇝ inr y = 1 := rfl

@[simp, grind =] theorem inr_imp_inl (x : B) (y : A) (hy : y ≠ 1) :
    (inr x : OrdinalSum A B) ⇝ inl y hy = inl y hy := rfl

@[simp, grind =] theorem inl_le_inl_iff {x y : A} {hx : x ≠ 1} {hy : y ≠ 1} :
    (inl x hx : OrdinalSum A B) ≤ inl y hy ↔ x ≤ y := Iff.rfl

@[simp, grind =] theorem inr_le_inr_iff {x y : B} :
    (inr x : OrdinalSum A B) ≤ inr y ↔ x ≤ y := Iff.rfl

@[simp, grind ←] theorem inl_le_inr (x : A) (hx : x ≠ 1) (y : B) :
    (inl x hx : OrdinalSum A B) ≤ inr y := trivial

/-- No upper-summand element `inr x` lies below any lower-summand element `inl y hy`. -/
theorem not_inr_le_inl (x : B) (y : A) (hy : y ≠ 1) :
    ¬ ((inr x : OrdinalSum A B) ≤ inl y hy) := id

@[simp, grind =] theorem inr_le_inl_iff {x : B} {y : A} {hy : y ≠ 1} :
    (inr x : OrdinalSum A B) ≤ inl y hy ↔ False := Iff.rfl

@[simp, grind ←] theorem inl_lt_inr (x : A) (hx : x ≠ 1) (y : B) :
    (inl x hx : OrdinalSum A B) < inr y :=
  lt_of_le_not_ge (inl_le_inr x hx y) (not_inr_le_inl y x hx)

@[simp, grind =] theorem inl_inf_inl (x y : A) (hx : x ≠ 1) (hy : y ≠ 1) :
    (inl x hx : OrdinalSum A B) ⊓ inl y hy =
      inl (x ⊓ y) (fun h ↦ hx (one_le_iff.mp (h ▸ inf_le_left))) := by
  rw [inf_eq_mul_imp]; by_cases h : x ≤ y
  · rw [inl_imp_inl_of_le h, mul_one]; exact inl_inj.mpr (inf_eq_left.mpr h).symm
  · rw [inl_imp_inl_of_not_le h, inl_mul_inl]; exact inl_inj.mpr (inf_eq_mul_imp x y).symm

@[simp, grind =] theorem inr_inf_inr (x y : B) :
    (inr x : OrdinalSum A B) ⊓ inr y = inr (x ⊓ y) := by
  rw [inf_eq_mul_imp, inr_imp_inr, inr_mul_inr, ← inf_eq_mul_imp]

/-- Meet of a lower-summand element `inl x hx` with an upper-summand element `inr y`. -/
@[grind =] theorem inl_inf_inr (x : A) (hx : x ≠ 1) (y : B) :
    (inl x hx : OrdinalSum A B) ⊓ inr y = inl x hx := inf_eq_left.mpr (inl_le_inr x hx y)

/-- Meet of an upper-summand element `inr x` with a lower-summand element `inl y hy`. -/
@[grind =] theorem inr_inf_inl (x : B) (y : A) (hy : y ≠ 1) :
    (inr x : OrdinalSum A B) ⊓ inl y hy = inl y hy := inf_eq_right.mpr (inl_le_inr y hy x)
end HoopStructure

/-! ### Upper Filter Inclusion Homomorphism, Upper Filter, and Quotient Isomorphism -/

section FilterAndQuotient
variable {A B : Type*} [Hoop A] [Hoop B]

variable (A B) in
/-- Upper-summand inclusion `B →ₕ OrdinalSum A B` sending `y ↦ inr y`. -/
@[expose] noncomputable def inrHom : B →ₕ OrdinalSum A B where
  toFun := inr; map_mul' := inr_mul_inr; map_imp' := inr_imp_inr; map_one' := inr_one

/-- Definitional coercion of `OrdinalSum.inrHom`. -/
theorem inrHom_def : ⇑(inrHom A B) = inr := rfl

@[simp, grind =] theorem inrHom_apply (y : B) : inrHom A B y = inr y := rfl

/-- The upper inclusion `inrHom A B : B →ₕ OrdinalSum A B` is injective. -/
theorem inrHom_injective : Function.Injective (inrHom A B) := inr_injective

/-- The upper inclusion `inrHom A B : B →ₕ OrdinalSum A B` is a filter homomorphism. -/
theorem isFilterHom_inrHom : (inrHom A B).IsFilterHom :=
  HoopHom.isFilterHom_iff.mpr fun _ v ⟨y, hy⟩ huv ↦ by
    rw [inrHom_apply] at hy; subst hy; cases v with
    | inl x hx => exact (not_inr_le_inl y x hx huv).elim
    | inr z => exact ⟨z, rfl⟩

variable (A B) in
/-- The upper summand `Set.range (inrHom A B)` as a bundled multiplicative filter of
`OrdinalSum A B`. -/
@[expose] noncomputable def inrFilter : Filter (OrdinalSum A B) :=
  (isFilterHom_inrHom (A := A) (B := B)).filter

/-- Definitional carrier of `OrdinalSum.inrFilter`. -/
theorem inrFilter_def : (inrFilter A B : Set (OrdinalSum A B)) = Set.range (inrHom A B) := rfl

/-- Membership characterization for `OrdinalSum.inrFilter A B`. -/
theorem mem_inrFilter_iff {u : OrdinalSum A B} : u ∈ inrFilter A B ↔ ∃ y : B, inr y = u := Iff.rfl

@[simp, grind ←] theorem inr_mem_inrFilter (y : B) :
    (inr y : OrdinalSum A B) ∈ inrFilter A B := ⟨y, rfl⟩

@[simp] theorem not_inl_mem_inrFilter (x : A) (hx : x ≠ 1) :
    (inl x hx : OrdinalSum A B) ∉ inrFilter A B := fun ⟨_, hy⟩ ↦ inr_ne_inl hy

variable (A B) in
/-- Canonical hoop isomorphism `B ≃ₕ inrFilter A B` induced by the upper inclusion `inr`. -/
@[expose] noncomputable def inrFilterEquiv : B ≃ₕ inrFilter A B where
  toFun y := ⟨inr y, inr_mem_inrFilter y⟩
  invFun w := casesOn (motive := fun u ↦ u ∈ inrFilter A B → B) w.1
    (fun x hx hu ↦ (not_inl_mem_inrFilter x hx hu).elim) (fun y _ ↦ y) w.2
  left_inv _ := rfl
  right_inv := fun ⟨u, hu⟩ ↦ by
    cases u with
    | inl x hx => exact (not_inl_mem_inrFilter x hx hu).elim
    | inr _ => rfl
  map_mul' x y := Subtype.ext (inr_mul_inr x y)
  map_imp' x y := Subtype.ext (inr_imp_inr x y)

@[simp, grind =] theorem coe_inrFilterEquiv_apply (y : B) :
    ((inrFilterEquiv A B y : inrFilter A B) : OrdinalSum A B) = inr y := rfl

@[simp, grind =] theorem inrFilterEquiv_symm_mk_inr (y : B)
    (hy : (inr y : OrdinalSum A B) ∈ inrFilter A B) :
    (inrFilterEquiv A B).symm ⟨inr y, hy⟩ = y := rfl

variable (A B) in
/-- Canonical surjective hoop homomorphism `OrdinalSum A B →ₕ A` collapsing `inrFilter A B` to
`1` and acting as the identity on `A \ {1}`. -/
@[expose] noncomputable def quotHom : OrdinalSum A B →ₕ A where
  toFun u := casesOn u (fun x _ ↦ x) (fun _ ↦ 1)
  map_mul' u v := by
    cases u <;> cases v
    exacts [rfl, (mul_one _).symm, (one_mul _).symm, (one_mul 1).symm]
  map_imp' u v := by
    cases u with
    | inl x _ =>
      cases v with
      | inl y _ =>
        by_cases h : x ≤ y
        · rw [inl_imp_inl_of_le h]; exact (imp_eq_one_iff.mpr h).symm
        · rw [inl_imp_inl_of_not_le h]; rfl
      | inr _ => exact (imp_one x).symm
    | inr _ =>
      cases v with
      | inl y _ => exact (one_imp y).symm
      | inr _ => exact (imp_self (1 : A)).symm
  map_one' := rfl

@[simp, grind =] theorem quotHom_inl (x : A) (hx : x ≠ 1) : quotHom A B (inl x hx) = x := rfl

@[simp, grind =] theorem quotHom_inr (y : B) : quotHom A B (inr y) = 1 := rfl

/-- The collapsing homomorphism `quotHom A B : OrdinalSum A B →ₕ A` is surjective. -/
theorem quotHom_surjective : Function.Surjective (quotHom A B) := fun x ↦ by
  by_cases hx : x = 1; exacts [⟨1, hx ▸ (quotHom A B).map_one⟩, ⟨inl x hx, rfl⟩]

@[simp, grind =] theorem ker_quotHom : (quotHom A B).ker = inrFilter A B :=
  Filter.ext fun u ↦ by
    cases u with
    | inl x hx =>
      rw [HoopHom.mem_ker_iff, quotHom_inl]
      exact ⟨fun h ↦ (hx h).elim, fun h ↦ (not_inl_mem_inrFilter x hx h).elim⟩
    | inr y =>
      rw [HoopHom.mem_ker_iff, quotHom_inr]; exact ⟨fun _ ↦ inr_mem_inrFilter y, fun _ ↦ rfl⟩

variable (A B) in
/-- Canonical hoop isomorphism `(inrFilter A B).Quotient ≃ₕ A` identifying `(A ⊕ B) / inr(B)`
with `A`. -/
@[expose] noncomputable def quotientInrFilterEquiv : (inrFilter A B).Quotient ≃ₕ A :=
  let fwd : (inrFilter A B).Quotient →ₕ A :=
    Filter.Quotient.lift (inrFilter A B) (quotHom A B) (by rintro _ ⟨_, rfl⟩; rfl)
  HoopEquiv.ofBijective fwd
    ⟨fun X Y hXY ↦ by
      induction X using Filter.Quotient.inductionOn with | h u =>
      induction Y using Filter.Quotient.inductionOn with | h v =>
      have hq : (quotHom A B).ker.mkQuot u = (quotHom A B).ker.mkQuot v :=
        HoopHom.apply_eq_apply_iff_mkQuot_eq.mp hXY
      rwa [Filter.mkQuot_eq_mkQuot_iff, ker_quotHom, ← Filter.mkQuot_eq_mkQuot_iff] at hq,
     fun x ↦ by
      obtain ⟨u, rfl⟩ := quotHom_surjective (A := A) (B := B) x
      exact ⟨(inrFilter A B).mkQuot u, rfl⟩⟩

@[simp, grind =] theorem quotientInrFilterEquiv_mkQuot (u : OrdinalSum A B) :
    quotientInrFilterEquiv A B ((inrFilter A B).mkQuot u) = quotHom A B u := rfl

@[simp, grind =] theorem quotientInrFilterEquiv_symm_of_ne_one {x : A} (hx : x ≠ 1) :
    (quotientInrFilterEquiv A B).symm x = (inrFilter A B).mkQuot (inl x hx) :=
  EquivLike.injective (quotientInrFilterEquiv A B) <| by
    rw [(quotientInrFilterEquiv A B).apply_symm_apply, quotientInrFilterEquiv_mkQuot, quotHom_inl]
end FilterAndQuotient
end OrdinalSum

/-! ### Five-Element Non-Prelinear Finite Hoop (`DiamondTopHoop`) -/

/-- Five-element ordinal sum `(Bool × Bool) ⊕ Bool`, a finite hoop whose incomparable lower atoms
violate prelinearity `(u ⇝ v) ⊔ (v ⇝ u) = 1`. -/
abbrev DiamondTopHoop : Type := OrdinalSum (Bool × Bool) Bool

/-- `DiamondTopHoop` has cardinality `5` (`|(Bool × Bool) \ {1}| + |Bool| = 3 + 2 = 5`). -/
theorem card_diamondTopHoop : Nat.card DiamondTopHoop = 5 := by
  change Nat.card (OrdinalSum (Bool × Bool) Bool) = 5; rw [OrdinalSum.card]
  have h1 : Nat.card (Bool × Bool) = 4 := by simp
  have h2 : Nat.card Bool = 2 := by simp
  omega

/-- `DiamondTopHoop` violates prelinearity: there exist elements `u, v, w` such that `w` is the
least upper bound of `{u ⇝ v, v ⇝ u}` and `w ≠ 1` (witnessed by `u = inl (true, false)`,
`v = inl (false, true)`, and `w = inr false`). -/
theorem exists_isLUB_imp_ne_one_diamondTopHoop :
    ∃ u v w : DiamondTopHoop, IsLUB {u ⇝ v, v ⇝ u} w ∧ w ≠ 1 := by
  have hu1 : ((true, false) : Bool × Bool) ≠ 1 := by decide
  have hv1 : ((false, true) : Bool × Bool) ≠ 1 := by decide
  let u : DiamondTopHoop := OrdinalSum.inl (true, false) hu1
  let v : DiamondTopHoop := OrdinalSum.inl (false, true) hv1
  let w : DiamondTopHoop := OrdinalSum.inr false
  have huv_not_le : ¬ ((true, false) : Bool × Bool) ≤ (false, true) := by decide
  have hvu_not_le : ¬ ((false, true) : Bool × Bool) ≤ (true, false) := by decide
  have huv : u ⇝ v = v := by
    change OrdinalSum.inl (true, false) hu1 ⇝ OrdinalSum.inl (false, true) hv1 = _
    rw [OrdinalSum.inl_imp_inl_of_not_le huv_not_le]; exact OrdinalSum.inl_inj.mpr (by decide)
  have hvu : v ⇝ u = u := by
    change OrdinalSum.inl (false, true) hv1 ⇝ OrdinalSum.inl (true, false) hu1 = _
    rw [OrdinalSum.inl_imp_inl_of_not_le hvu_not_le]; exact OrdinalSum.inl_inj.mpr (by decide)
  refine ⟨u, v, w, ⟨?_, fun z hz ↦ ?_⟩, ?_⟩
  · rintro t (rfl | rfl)
    · rw [huv]; exact OrdinalSum.inl_le_inr _ _ _
    · rw [hvu]; exact OrdinalSum.inl_le_inr _ _ _
  · have hzv : v ≤ z := huv ▸ hz (Set.mem_insert (u ⇝ v) _)
    have hzu : u ≤ z := hvu ▸ hz (Set.mem_insert_of_mem (u ⇝ v) rfl)
    cases z using OrdinalSum.casesOn with
    | inl p hp =>
      have hpv : (false, true) ≤ p := OrdinalSum.inl_le_inl_iff.mp hzv
      have hpu : (true, false) ≤ p := OrdinalSum.inl_le_inl_iff.mp hzu
      exact (hp (Prod.ext (le_antisymm (le_one p.1) hpu.1) (le_antisymm (le_one p.2) hpv.2))).elim
    | inr b =>
      change OrdinalSum.inr false ≤ OrdinalSum.inr b
      rw [OrdinalSum.inr_le_inr_iff]; cases b <;> decide
  · change (OrdinalSum.inr false : OrdinalSum (Bool × Bool) Bool) ≠ 1
    rw [ne_eq, OrdinalSum.inr_eq_one_iff]; decide

/-- Prelinearity `∀ u v, IsLUB {u ⇝ v, v ⇝ u} 1` fails in `DiamondTopHoop`. -/
theorem not_forall_isLUB_imp_one_diamondTopHoop :
    ¬ ∀ u v : DiamondTopHoop, IsLUB {u ⇝ v, v ⇝ u} 1 := by
  rintro hpre
  obtain ⟨u, v, w, hw, hw1⟩ := exists_isLUB_imp_ne_one_diamondTopHoop
  exact hw1 (hw.unique (hpre u v))

/-! ### Infinite Unbounded-Filter Ordinal Sum `Bool ⊕ NonposIntHoop` -/

/-- The quotient of `OrdinalSum Bool NonposIntHoop` modulo its upper filter
`inrFilter Bool NonposIntHoop` is isomorphic as a hoop to `Bool`. -/
theorem quotient_inrFilter_bool_nonposIntHoop :
    Nonempty ((OrdinalSum.inrFilter Bool NonposIntHoop).Quotient ≃ₕ Bool) :=
  ⟨OrdinalSum.quotientInrFilterEquiv Bool NonposIntHoop⟩

/-- The upper filter `inrFilter Bool NonposIntHoop` of `OrdinalSum Bool NonposIntHoop` has `{1}`
as its sole idempotent element. -/
theorem idempotents_inrFilter_bool_nonposIntHoop :
    idempotents (OrdinalSum.inrFilter Bool NonposIntHoop) = {1} := by
  let e := OrdinalSum.inrFilterEquiv Bool NonposIntHoop
  ext w; rw [mem_idempotents_iff, Set.mem_singleton_iff]
  refine ⟨fun hw ↦ ?_, fun hw ↦ by rw [hw, mul_one]⟩
  have hm : e.symm w ∈ idempotents NonposIntHoop := by
    rw [mem_idempotents_iff, ← e.symm.map_mul, hw]
  rw [idempotents_nonposIntHoop, Set.mem_singleton_iff] at hm
  exact e.symm.injective (hm.trans e.symm.map_one.symm)

/-- The upper filter `inrFilter Bool NonposIntHoop` of `OrdinalSum Bool NonposIntHoop` possesses
no least element. -/
theorem not_exists_bot_inrFilter_bool_nonposIntHoop :
    ¬ ∃ b : OrdinalSum.inrFilter Bool NonposIntHoop,
        ∀ x : OrdinalSum.inrFilter Bool NonposIntHoop, b ≤ x := by
  let e := OrdinalSum.inrFilterEquiv Bool NonposIntHoop
  rintro ⟨b, hb⟩
  exact not_exists_bot_nonposIntHoop ⟨e.symm b, fun y ↦ by
    rw [← e.map_le_map_iff, e.apply_symm_apply]; exact hb (e y)⟩

end Hoop

end PaperLib
