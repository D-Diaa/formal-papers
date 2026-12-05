module

public import PaperLib.Algebra.NonAssociative.Division
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Central Localization of Unital Nonassociative Rings

Given a unital nonassociative ring `R` and a multiplicative submonoid `S` of its
commutative-associative center `NonAssocRing.assocCenter R`, the **central localization**
`NonAssocRing.CentralLocalization R S` is the formal-fraction ring `R × S / ~` in which
`(x, s) ~ (y, t)` iff `u * (t * x) = u * (s * y)` for some `u ∈ S`. Specializing `S` to
`nonZeroDivisors (NonAssocRing.assocCenter R)` yields `NonAssocRing.CenterLocalization R` (denoted
`R // C` in nonassociative algebra).

## Main declarations

- `NonAssocRing.CentralLocalization`, `NonAssocRing.CentralLocalization.mk`,
  `NonAssocRing.CentralLocalization.of`, `NonAssocRing.CentralLocalization.scalarHom`: formal
  central fractions `x / s`, `NonAssocRing` and `Module (Localization S)` structures, canonical ring
  homomorphism `R →+* CentralLocalization R S`, and central scalar map
  `Localization S →+* CentralLocalization R S`.
- `NonAssocRing.CentralLocalization.mk_eq_mk_iff`,
  `NonAssocRing.CentralLocalization.mk_eq_mk_iff_of_regular`,
  `NonAssocRing.CentralLocalization.of_injective_of_regular`: exact equality criteria and
  injectivity of `of` when `S` has no zero-divisor action on `R`.
- `NonAssocRing.CentralLocalization.lift`, `NonAssocRing.CentralLocalization.lift_of`,
  `NonAssocRing.CentralLocalization.lift_mk`: universal property lifting a ring homomorphism
  `f : R →+* B` sending `S` to central units `(assocCenter B)ˣ` uniquely to
  `CentralLocalization R S →+* B`.
- `NonAssocRing.CentralLocalization.associator_mk`,
  `NonAssocRing.CentralLocalization.commutator_mk`,
  `NonAssocRing.CentralLocalization.instIsLeftAlternative`,
  `NonAssocRing.CentralLocalization.instIsRightAlternative`,
  `NonAssocRing.CentralLocalization.instIsAlternative`,
  `NonAssocRing.CentralLocalization.instIsFlexible`,
  `NonAssocRing.CentralLocalization.associative_iff`,
  `NonAssocRing.CentralLocalization.mul_comm_iff`,
  `NonAssocRing.CentralLocalization.noZeroDivisors_of_regular`: scaling of associators and
  commutators, preservation of alternativity/flexibility/no-zero-divisors, and equivalence of
  associativity and commutativity for regular `S`.
- `NonAssocRing.CentralLocalization.assocCenterEquiv`: canonical ring isomorphism
  `Localization S ≃+* assocCenter (CentralLocalization R S)` when `S` acts regularly on `R`.
- `NonAssocRing.CenterLocalization`, `NonAssocRing.CenterLocalization.of_injective`,
  `NonAssocRing.CenterLocalization.fractionRingEquivAssocCenter`,
  `NonAssocRing.CenterLocalization.isField_assocCenter`: localization `R // C` of a
  domain-like (`NoZeroDivisors R`) nonassociative ring at `nonZeroDivisors (assocCenter R)`, with
  center isomorphic to the field `FractionRing (assocCenter R)`.
-/

public section

namespace NonAssocRing

/-! ### 1. Central element action helpers on `NonAssocRing` -/

section CenterHelpers

variable {B : Type*} [NonAssocRing B]

private lemma center_left_assoc (c : assocCenter B) (x y : B) :
    (c : B) * x * y = (c : B) * (x * y) :=
  sub_eq_zero.mp (mem_leftNucleus_iff.mp
    (mem_nucleus_iff.mp (mem_assocCenter_iff.mp c.2).1).1 x y)

private lemma center_mid_assoc (c : assocCenter B) (x y : B) :
    x * (c : B) * y = x * ((c : B) * y) :=
  sub_eq_zero.mp (mem_middleNucleus_iff.mp
    (mem_nucleus_iff.mp (mem_assocCenter_iff.mp c.2).1).2.1 x y)

private lemma center_right_assoc (c : assocCenter B) (x y : B) :
    x * y * (c : B) = x * (y * (c : B)) :=
  sub_eq_zero.mp (mem_rightNucleus_iff.mp
    (mem_nucleus_iff.mp (mem_assocCenter_iff.mp c.2).1).2.2 x y)

private lemma center_comm (c : assocCenter B) (x : B) :
    (c : B) * x = x * (c : B) :=
  (mem_assocCenter_iff.mp c.2).2 x

private lemma center_mul_coe (c d : assocCenter B) (x : B) :
    ((c * d : assocCenter B) : B) * x = (c : B) * ((d : B) * x) :=
  center_left_assoc c d x

private lemma center_mul_left_comm (c : assocCenter B) (x y : B) :
    (c : B) * (x * y) = x * ((c : B) * y) := by
  rw [← center_left_assoc, center_comm c x, center_mid_assoc]

private lemma center_mul_mul_center (c d : assocCenter B) (x y : B) :
    ((c : B) * x) * ((d : B) * y) = ((c * d : assocCenter B) : B) * (x * y) := by
  calc
    ((c : B) * x) * ((d : B) * y) = (c : B) * (x * ((d : B) * y)) :=
      center_left_assoc c x ((d : B) * y)
    _ = (c : B) * ((d : B) * (x * y)) := by rw [← center_mul_left_comm d x y]
    _ = ((c * d : assocCenter B) : B) * (x * y) := (center_mul_coe c d (x * y)).symm

end CenterHelpers

/-! ### 2. Setoid, quotient carrier, and `NonAssocRing` structure -/

section SetoidAndRing

variable (R : Type*) [NonAssocRing R] (S : Submonoid (assocCenter R))

/-- Equivalence relation on `R × S` for central localization: `(x, s) ~ (y, t)` iff there exists
`u ∈ S` such that `u * (t * x) = u * (s * y)` in `R`. -/
def centralLocalizationSetoid : Setoid (R × S) where
  r p q := ∃ u : S, ((u : assocCenter R) : R) * (((q.2 : assocCenter R) : R) * p.1) =
    ((u : assocCenter R) : R) * (((p.2 : assocCenter R) : R) * q.1)
  iseqv := by
    refine ⟨fun p ↦ ⟨1, rfl⟩, fun ⟨u, hu⟩ ↦ ⟨u, hu.symm⟩, ?_⟩
    rintro ⟨x, s⟩ ⟨y, t⟩ ⟨z, w⟩ ⟨u₁, h₁⟩ ⟨u₂, h₂⟩
    refine ⟨u₁ * u₂ * t, ?_⟩
    have lhs :
        (((u₁ * u₂ * t : S) : assocCenter R) : R) * (((w : assocCenter R) : R) * x) =
          ((u₂ : assocCenter R) : R) * (((w : assocCenter R) : R) *
            (((u₁ : assocCenter R) : R) * (((t : assocCenter R) : R) * x))) := by
      simp only [← center_mul_coe, Submonoid.coe_mul]
      exact congrArg (fun c : assocCenter R ↦ (c : R) * x) (by ring)
    have mid :
        ((u₂ : assocCenter R) : R) * (((w : assocCenter R) : R) *
            (((u₁ : assocCenter R) : R) * (((s : assocCenter R) : R) * y))) =
          ((u₁ : assocCenter R) : R) * (((s : assocCenter R) : R) *
            (((u₂ : assocCenter R) : R) * (((w : assocCenter R) : R) * y))) := by
      simp only [← center_mul_coe]
      exact congrArg (fun c : assocCenter R ↦ (c : R) * y) (by ring)
    have rhs :
        ((u₁ : assocCenter R) : R) * (((s : assocCenter R) : R) *
            (((u₂ : assocCenter R) : R) * (((t : assocCenter R) : R) * z))) =
          (((u₁ * u₂ * t : S) : assocCenter R) : R) * (((s : assocCenter R) : R) * z) := by
      simp only [← center_mul_coe, Submonoid.coe_mul]
      exact congrArg (fun c : assocCenter R ↦ (c : R) * z) (by ring)
    rw [lhs, h₁, mid, h₂, rhs]

/-- The **central localization** `CentralLocalization R S` of a unital nonassociative ring `R` at a
multiplicative submonoid `S` of `NonAssocRing.assocCenter R`. -/
@[expose] def CentralLocalization : Type _ := Quotient (centralLocalizationSetoid R S)

namespace CentralLocalization

variable {R S}

/-- Formal central fraction `x / s` in `CentralLocalization R S` for `x : R` and `s : S`. -/
@[expose] def mk (x : R) (s : S) : CentralLocalization R S :=
  Quotient.mk (centralLocalizationSetoid R S) (x, s)

/-- Induction principle on `CentralLocalization R S`: every element has the form `mk x s`. -/
theorem ind {motive : CentralLocalization R S → Prop}
    (hmk : ∀ (x : R) (s : S), motive (mk x s)) (z : CentralLocalization R S) : motive z :=
  Quotient.ind (fun p ↦ hmk p.1 p.2) z

/-- Exact equality criterion for central fractions `mk x s = mk y t`. -/
theorem mk_eq_mk_iff {x y : R} {s t : S} :
    mk x s = mk y t ↔
      ∃ u : S, ((u : assocCenter R) : R) * (((t : assocCenter R) : R) * x) =
        ((u : assocCenter R) : R) * (((s : assocCenter R) : R) * y) :=
  Quotient.eq

/-- Cancellation of a common central factor `(u : S)` in `mk`. -/
@[simp, grind =]
theorem mk_mul_cancel_left (u : S) (x : R) (s : S) :
    mk (((u : assocCenter R) : R) * x) (u * s) = mk x s := by
  refine mk_eq_mk_iff.mpr ⟨1, ?_⟩
  simp only [Submonoid.coe_one, coe_one_assocCenter, one_mul, Submonoid.coe_mul, ← center_mul_coe]
  exact congrArg (fun c : assocCenter R ↦ (c : R) * x) (mul_comm _ _)

/-- Zero element `mk 0 1` of `CentralLocalization R S`. -/
instance instZero : Zero (CentralLocalization R S) := ⟨mk 0 1⟩

/-- Identity element `mk 1 1` of `CentralLocalization R S`. -/
instance instOne : One (CentralLocalization R S) := ⟨mk 1 1⟩

/-- Default inhabitant `0` on `CentralLocalization R S`. -/
instance instInhabited : Inhabited (CentralLocalization R S) := ⟨0⟩

/-- Negation `-(x / s) = (-x) / s` on `CentralLocalization R S`. -/
instance instNeg : Neg (CentralLocalization R S) where
  neg := Quotient.lift (s := centralLocalizationSetoid R S)
    (fun p : R × S ↦ mk (-p.1) p.2)
    (by rintro ⟨x, s⟩ ⟨y, t⟩ ⟨u, hu⟩
        exact mk_eq_mk_iff.mpr ⟨u, by rw [mul_neg, mul_neg, mul_neg, mul_neg, hu]⟩)

/-- Addition `(x / s) + (y / t) = (t * x + s * y) / (s * t)` on `CentralLocalization R S`. -/
instance instAdd : Add (CentralLocalization R S) where
  add := Quotient.lift₂ (s₁ := centralLocalizationSetoid R S) (s₂ := centralLocalizationSetoid R S)
    (fun p q : R × S ↦
      mk (((q.2 : assocCenter R) : R) * p.1 + ((p.2 : assocCenter R) : R) * q.1) (p.2 * q.2))
    (by rintro ⟨x₁, s₁⟩ ⟨x₂, s₂⟩ ⟨y₁, t₁⟩ ⟨y₂, t₂⟩ ⟨u₁, h₁⟩ ⟨u₂, h₂⟩
        refine mk_eq_mk_iff.mpr ⟨u₁ * u₂, ?_⟩
        dsimp only
        rw [mul_add, mul_add, mul_add, mul_add]
        have e1 :
            (((u₁ * u₂ : S) : assocCenter R) : R) *
                ((((t₁ * t₂ : S) : assocCenter R) : R) * (((s₂ : assocCenter R) : R) * x₁)) =
              (((u₁ * u₂ : S) : assocCenter R) : R) *
                ((((s₁ * s₂ : S) : assocCenter R) : R) * (((t₂ : assocCenter R) : R) * y₁)) := by
          calc
            (((u₁ * u₂ : S) : assocCenter R) : R) *
                ((((t₁ * t₂ : S) : assocCenter R) : R) * (((s₂ : assocCenter R) : R) * x₁))
                = (((u₂ * s₂ * t₂ : S) : assocCenter R) : R) *
                    (((u₁ : assocCenter R) : R) * (((t₁ : assocCenter R) : R) * x₁)) := by
                  simp only [← center_mul_coe, Submonoid.coe_mul]
                  exact congrArg (fun c : assocCenter R ↦ (c : R) * x₁) (by ring)
            _ = (((u₂ * s₂ * t₂ : S) : assocCenter R) : R) *
                    (((u₁ : assocCenter R) : R) * (((s₁ : assocCenter R) : R) * y₁)) := by
                  rw [h₁]
            _ = (((u₁ * u₂ : S) : assocCenter R) : R) *
                  ((((s₁ * s₂ : S) : assocCenter R) : R) *
                    (((t₂ : assocCenter R) : R) * y₁)) := by
                  simp only [← center_mul_coe, Submonoid.coe_mul]
                  exact congrArg (fun c : assocCenter R ↦ (c : R) * y₁) (by ring)
        have e2 :
            (((u₁ * u₂ : S) : assocCenter R) : R) *
                ((((t₁ * t₂ : S) : assocCenter R) : R) * (((s₁ : assocCenter R) : R) * x₂)) =
              (((u₁ * u₂ : S) : assocCenter R) : R) *
                ((((s₁ * s₂ : S) : assocCenter R) : R) * (((t₁ : assocCenter R) : R) * y₂)) := by
          calc
            (((u₁ * u₂ : S) : assocCenter R) : R) *
                ((((t₁ * t₂ : S) : assocCenter R) : R) * (((s₁ : assocCenter R) : R) * x₂))
                = (((u₁ * s₁ * t₁ : S) : assocCenter R) : R) *
                    (((u₂ : assocCenter R) : R) * (((t₂ : assocCenter R) : R) * x₂)) := by
                  simp only [← center_mul_coe, Submonoid.coe_mul]
                  exact congrArg (fun c : assocCenter R ↦ (c : R) * x₂) (by ring)
            _ = (((u₁ * s₁ * t₁ : S) : assocCenter R) : R) *
                    (((u₂ : assocCenter R) : R) * (((s₂ : assocCenter R) : R) * y₂)) := by
                  rw [h₂]
            _ = (((u₁ * u₂ : S) : assocCenter R) : R) *
                  ((((s₁ * s₂ : S) : assocCenter R) : R) *
                    (((t₁ : assocCenter R) : R) * y₂)) := by
                  simp only [← center_mul_coe, Submonoid.coe_mul]
                  exact congrArg (fun c : assocCenter R ↦ (c : R) * y₂) (by ring)
        exact congrArg₂ (· + ·) e1 e2)

/-- Multiplication `(x / s) * (y / t) = (x * y) / (s * t)` on `CentralLocalization R S`. -/
instance instMul : Mul (CentralLocalization R S) where
  mul := Quotient.lift₂ (s₁ := centralLocalizationSetoid R S) (s₂ := centralLocalizationSetoid R S)
    (fun p q : R × S ↦ mk (p.1 * q.1) (p.2 * q.2))
    (by rintro ⟨x₁, s₁⟩ ⟨x₂, s₂⟩ ⟨y₁, t₁⟩ ⟨y₂, t₂⟩ ⟨u₁, h₁⟩ ⟨u₂, h₂⟩
        refine mk_eq_mk_iff.mpr ⟨u₁ * u₂, ?_⟩
        dsimp only at h₁ h₂ ⊢
        have hl :
            (((u₁ * u₂ : S) : assocCenter R) : R) *
                ((((t₁ * t₂ : S) : assocCenter R) : R) * (x₁ * x₂)) =
              (((u₁ : assocCenter R) : R) * (((t₁ : assocCenter R) : R) * x₁)) *
                (((u₂ : assocCenter R) : R) * (((t₂ : assocCenter R) : R) * x₂)) := by
          rw [← center_mul_coe (u₁ : assocCenter R) (t₁ : assocCenter R) x₁,
            ← center_mul_coe (u₂ : assocCenter R) (t₂ : assocCenter R) x₂,
            center_mul_mul_center ((u₁ : assocCenter R) * (t₁ : assocCenter R))
              ((u₂ : assocCenter R) * (t₂ : assocCenter R)) x₁ x₂,
            ← center_mul_coe ((u₁ * u₂ : S) : assocCenter R)
              ((t₁ * t₂ : S) : assocCenter R) (x₁ * x₂)]
          exact congrArg (fun c : assocCenter R ↦ (c : R) * (x₁ * x₂))
            (by simp only [Submonoid.coe_mul]; ring)
        have hr :
            (((u₁ : assocCenter R) : R) * (((s₁ : assocCenter R) : R) * y₁)) *
                (((u₂ : assocCenter R) : R) * (((s₂ : assocCenter R) : R) * y₂)) =
              (((u₁ * u₂ : S) : assocCenter R) : R) *
                ((((s₁ * s₂ : S) : assocCenter R) : R) * (y₁ * y₂)) := by
          rw [← center_mul_coe (u₁ : assocCenter R) (s₁ : assocCenter R) y₁,
            ← center_mul_coe (u₂ : assocCenter R) (s₂ : assocCenter R) y₂,
            center_mul_mul_center ((u₁ : assocCenter R) * (s₁ : assocCenter R))
              ((u₂ : assocCenter R) * (s₂ : assocCenter R)) y₁ y₂,
            ← center_mul_coe ((u₁ * u₂ : S) : assocCenter R)
              ((s₁ * s₂ : S) : assocCenter R) (y₁ * y₂)]
          exact congrArg (fun c : assocCenter R ↦ (c : R) * (y₁ * y₂))
            (by simp only [Submonoid.coe_mul]; ring)
        rw [hl, h₁, h₂, hr])

theorem zero_def : (0 : CentralLocalization R S) = mk 0 1 := rfl

theorem one_def : (1 : CentralLocalization R S) = mk 1 1 := rfl

@[simp, grind =] theorem mk_zero (s : S) : mk (0 : R) s = 0 :=
  mk_eq_mk_iff.mpr ⟨1, by simp⟩

@[simp, grind =] theorem neg_mk (x : R) (s : S) : -mk x s = mk (-x) s :=
  Quotient.sound ⟨1, rfl⟩

@[grind =] theorem add_mk (x y : R) (s t : S) :
    mk x s + mk y t =
      mk (((t : assocCenter R) : R) * x + ((s : assocCenter R) : R) * y) (s * t) :=
  Quotient.sound ⟨1, rfl⟩

@[simp, grind =] theorem add_mk_same (x y : R) (s : S) :
    mk x s + mk y s = mk (x + y) s := by
  rw [add_mk, ← mul_add, mk_mul_cancel_left]

@[simp, grind =] theorem mul_mk (x y : R) (s t : S) :
    mk x s * mk y t = mk (x * y) (s * t) :=
  Quotient.sound ⟨1, rfl⟩

/-- `CentralLocalization R S` is an `AddCommGroup`. -/
instance instAddCommGroup : AddCommGroup (CentralLocalization R S) where
  add_assoc a b c := by
    induction a using ind with | hmk x s =>
    induction b using ind with | hmk y t =>
    induction c using ind with | hmk z w =>
    simp only [add_mk]
    refine mk_eq_mk_iff.mpr ⟨1, ?_⟩
    simp only [Submonoid.coe_one, coe_one_assocCenter, one_mul, mul_add, ← center_mul_coe,
      Submonoid.coe_mul]
    rw [add_assoc]
    exact congrArg₂ (· + ·)
      (congrArg (fun c : assocCenter R ↦ (c : R) * x) (by ring))
      (congrArg₂ (· + ·)
        (congrArg (fun c : assocCenter R ↦ (c : R) * y) (by ring))
        (congrArg (fun c : assocCenter R ↦ (c : R) * z) (by ring)))
  zero_add a := by
    induction a using ind with | hmk x s =>
    rw [zero_def, add_mk]
    simp only [mul_zero, zero_add, Submonoid.coe_one, coe_one_assocCenter, one_mul]
  add_zero a := by
    induction a using ind with | hmk x s =>
    rw [zero_def, add_mk]
    simp only [mul_zero, add_zero, Submonoid.coe_one, coe_one_assocCenter, one_mul, mul_one]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by
    induction a using ind with | hmk x s =>
    rw [neg_mk, add_mk_same, neg_add_cancel, mk_zero]
  add_comm a b := by
    induction a using ind with | hmk x s =>
    induction b using ind with | hmk y t =>
    simp only [add_mk]
    refine mk_eq_mk_iff.mpr ⟨1, ?_⟩
    simp only [Submonoid.coe_one, coe_one_assocCenter, one_mul, mul_add, ← center_mul_coe,
      Submonoid.coe_mul]
    rw [add_comm]
    exact congrArg₂ (· + ·)
      (congrArg (fun c : assocCenter R ↦ (c : R) * y) (by ring))
      (congrArg (fun c : assocCenter R ↦ (c : R) * x) (by ring))

@[simp, grind =] theorem sub_mk_same (x y : R) (s : S) :
    mk x s - mk y s = mk (x - y) s := by
  rw [sub_eq_add_neg, neg_mk, add_mk_same, ← sub_eq_add_neg]

/-- `CentralLocalization R S` is a unital nonassociative ring (`NonAssocRing`). -/
instance instNonAssocRing : NonAssocRing (CentralLocalization R S) where
  __ := instAddCommGroup
  left_distrib a b c := by
    induction a using ind with | hmk x s =>
    induction b using ind with | hmk y t =>
    induction c using ind with | hmk z w =>
    simp only [add_mk, mul_mk]
    refine mk_eq_mk_iff.mpr ⟨1, ?_⟩
    rw [Submonoid.coe_one, coe_one_assocCenter, one_mul, one_mul, mul_add, mul_add, mul_add,
      ← center_mul_left_comm (w : assocCenter R) x y,
      ← center_mul_left_comm (t : assocCenter R) x z]
    simp only [← center_mul_coe, Submonoid.coe_mul]
    exact congrArg₂ (· + ·)
      (congrArg (fun c : assocCenter R ↦ (c : R) * (x * y)) (by ring))
      (congrArg (fun c : assocCenter R ↦ (c : R) * (x * z)) (by ring))
  right_distrib a b c := by
    induction a using ind with | hmk x s =>
    induction b using ind with | hmk y t =>
    induction c using ind with | hmk z w =>
    simp only [add_mk, mul_mk]
    refine mk_eq_mk_iff.mpr ⟨1, ?_⟩
    rw [Submonoid.coe_one, coe_one_assocCenter, one_mul, one_mul, add_mul, mul_add, mul_add,
      center_left_assoc (t : assocCenter R) x z, center_left_assoc (s : assocCenter R) y z]
    simp only [← center_mul_coe, Submonoid.coe_mul]
    exact congrArg₂ (· + ·)
      (congrArg (fun c : assocCenter R ↦ (c : R) * (x * z)) (by ring))
      (congrArg (fun c : assocCenter R ↦ (c : R) * (y * z)) (by ring))
  zero_mul a := by
    induction a using ind with | hmk x s =>
    rw [zero_def, mul_mk, zero_mul, mk_zero, zero_def]
  mul_zero a := by
    induction a using ind with | hmk x s =>
    rw [zero_def, mul_mk, mul_zero, mk_zero, zero_def]
  one_mul a := by
    induction a using ind with | hmk x s =>
    rw [one_def, mul_mk, one_mul, one_mul]
  mul_one a := by
    induction a using ind with | hmk x s =>
    rw [one_def, mul_mk, mul_one, mul_one]

variable (R S)

/-- Canonical ring homomorphism `x ↦ x / 1` from `R` into `CentralLocalization R S`. -/
@[expose] def of : R →+* CentralLocalization R S where
  toFun x := mk x 1
  map_one' := rfl
  map_mul' x y := by rw [mul_mk, one_mul]
  map_zero' := rfl
  map_add' x y := by rw [add_mk_same]

variable {R S}

@[simp, grind =] theorem of_apply (x : R) : of R S x = mk x 1 := rfl

/-- Every element `s : S` maps to a central element of `CentralLocalization R S` with two-sided
inverse `mk 1 s`. -/
theorem of_coe_mul_mk_one (s : S) :
    of R S ((s : assocCenter R) : R) * mk 1 s = 1 ∧
      mk 1 s * of R S ((s : assocCenter R) : R) = 1 := by
  constructor
  · rw [of_apply, mul_mk, mul_one, one_mul, one_def]
    simpa only [mul_one] using mk_mul_cancel_left s (1 : R) 1
  · rw [of_apply, mul_mk, one_mul, mul_one, one_def]
    simpa only [mul_one] using mk_mul_cancel_left s (1 : R) 1

theorem mk_eq_of_mul_mk_one (x : R) (s : S) :
    mk x s = of R S x * mk 1 s := by
  rw [of_apply, mul_mk, mul_one, one_mul]

/-- Every central fraction `mk ((c : R)) s` with `c ∈ assocCenter R` lies in
`assocCenter (CentralLocalization R S)`. -/
theorem mk_coe_mem_assocCenter (c : assocCenter R) (s : S) :
    mk (c : R) s ∈ assocCenter (CentralLocalization R S) := by
  rw [mem_assocCenter_iff, mem_nucleus_iff, mem_leftNucleus_iff_mul_assoc,
    mem_middleNucleus_iff_mul_assoc, mem_rightNucleus_iff_mul_assoc]
  refine ⟨⟨fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩, fun a ↦ ?_⟩
  · induction a using ind with | hmk x t =>
    induction b using ind with | hmk y w =>
    simp only [mul_mk, center_left_assoc, mul_assoc]
  · induction a using ind with | hmk x t =>
    induction b using ind with | hmk y w =>
    simp only [mul_mk, center_mid_assoc, mul_assoc]
  · induction a using ind with | hmk x t =>
    induction b using ind with | hmk y w =>
    simp only [mul_mk, center_right_assoc, mul_assoc]
  · induction a using ind with | hmk x t =>
    simp only [mul_mk, center_comm, mul_comm s t]

variable (R S)

/-- Canonical ring homomorphism from `assocCenter R` into `assocCenter (CentralLocalization R S)`
sending `c` to `mk (c : R) 1`. -/
def ofAssocCenter : assocCenter R →+* assocCenter (CentralLocalization R S) where
  toFun c := ⟨mk (c : R) 1, mk_coe_mem_assocCenter c 1⟩
  map_one' := Subtype.ext rfl
  map_mul' c d := Subtype.ext <| by
    change mk ((c * d : assocCenter R) : R) 1 = mk (c : R) 1 * mk (d : R) 1
    rw [mul_mk, mul_one]
    rfl
  map_zero' := Subtype.ext rfl
  map_add' c d := Subtype.ext <| by
    change mk ((c + d : assocCenter R) : R) 1 = mk (c : R) 1 + mk (d : R) 1
    rw [add_mk_same]
    rfl

variable {R S}

@[simp, grind =]
theorem coe_ofAssocCenter_apply (c : assocCenter R) :
    ((ofAssocCenter R S c) : CentralLocalization R S) = mk (c : R) 1 := by
  rw [ofAssocCenter]
  rfl

theorem ofAssocCenter_apply (c : assocCenter R) :
    ofAssocCenter R S c = ⟨mk (c : R) 1, mk_coe_mem_assocCenter c 1⟩ := by
  rw [ofAssocCenter]
  rfl

private theorem isUnit_ofAssocCenter (s : S) : IsUnit (ofAssocCenter R S (s : assocCenter R)) :=
  ⟨{ val := ofAssocCenter R S (s : assocCenter R)
     inv := ⟨mk 1 s, mk_coe_mem_assocCenter 1 s⟩
     val_inv := Subtype.ext <| by
       change mk ((s : assocCenter R) : R) 1 * mk 1 s = 1
       simpa only [of_apply] using (of_coe_mul_mk_one s).1
     inv_val := Subtype.ext <| by
       change mk 1 s * mk ((s : assocCenter R) : R) 1 = 1
       simpa only [of_apply] using (of_coe_mul_mk_one s).2 }, rfl⟩

/-- Canonical ring homomorphism from `Localization S` into `assocCenter (CentralLocalization R S)`
sending `Localization.mk c s` to `mk (c : R) s`. -/
noncomputable def toAssocCenterHom : Localization S →+* assocCenter (CentralLocalization R S) :=
  IsLocalization.lift (M := S) (S := Localization S) (g := ofAssocCenter R S) isUnit_ofAssocCenter

@[simp, grind =]
theorem coe_toAssocCenterHom_mk (c : assocCenter R) (s : S) :
    ((toAssocCenterHom (Localization.mk c s)) : CentralLocalization R S) = mk (c : R) s := by
  have heq : toAssocCenterHom (Localization.mk c s) =
      ⟨mk (c : R) s, mk_coe_mem_assocCenter c s⟩ := by
    rw [Localization.mk_eq_mk', toAssocCenterHom,
      IsLocalization.lift_mk'_spec (M := S) (S := Localization S)]
    apply Subtype.ext
    change mk (c : R) 1 = mk ((s : assocCenter R) : R) 1 * mk (c : R) s
    rw [mul_mk, one_mul]
    simpa only [mul_one] using (mk_mul_cancel_left s (c : R) 1).symm
  exact congrArg Subtype.val heq

/-- Central scalar ring homomorphism `Localization S →+* CentralLocalization R S`. -/
noncomputable def scalarHom : Localization S →+* CentralLocalization R S :=
  { toFun := fun q ↦ (toAssocCenterHom q : CentralLocalization R S)
    map_one' := congrArg Subtype.val toAssocCenterHom.map_one
    map_mul' := fun p q ↦ congrArg Subtype.val (toAssocCenterHom.map_mul p q)
    map_zero' := congrArg Subtype.val toAssocCenterHom.map_zero
    map_add' := fun p q ↦ congrArg Subtype.val (toAssocCenterHom.map_add p q) }

@[simp, grind =]
theorem scalarHom_mk (c : assocCenter R) (s : S) :
    scalarHom (Localization.mk c s) = mk (c : R) s :=
  coe_toAssocCenterHom_mk c s

theorem scalarHom_mem_assocCenter (q : Localization S) :
    scalarHom q ∈ assocCenter (CentralLocalization R S) :=
  (toAssocCenterHom q).2

/-- Natural `Localization S`-module structure on `CentralLocalization R S` via multiplication by
`scalarHom`. -/
noncomputable instance instModuleLocalization :
    Module (Localization S) (CentralLocalization R S) where
  smul q a := scalarHom q * a
  one_smul a := by change scalarHom 1 * a = a; rw [map_one, one_mul]
  mul_smul p q a := by
    change scalarHom (p * q) * a = scalarHom p * (scalarHom q * a)
    rw [map_mul]
    exact center_left_assoc ⟨scalarHom p, scalarHom_mem_assocCenter p⟩ (scalarHom q) a
  smul_zero q := mul_zero (scalarHom q)
  smul_add q a b := mul_add (scalarHom q) a b
  add_smul p q a := by
    change scalarHom (p + q) * a = scalarHom p * a + scalarHom q * a
    rw [map_add, add_mul]
  zero_smul a := by change scalarHom 0 * a = 0; rw [map_zero, zero_mul]

theorem smul_def (q : Localization S) (a : CentralLocalization R S) :
    q • a = scalarHom q * a := rfl

@[simp, grind =]
theorem mk_smul_mk (c : assocCenter R) (s : S) (x : R) (t : S) :
    Localization.mk c s • mk x t = mk ((c : R) * x) (s * t) := by
  rw [smul_def, scalarHom_mk, mul_mk]

/-- Left scalar-tower compatibility of `Localization S` on `CentralLocalization R S`. -/
instance instIsScalarTowerLocalization :
    IsScalarTower (Localization S) (CentralLocalization R S) (CentralLocalization R S) where
  smul_assoc q a b := by
    change (scalarHom q * a) * b = scalarHom q * (a * b)
    exact center_left_assoc ⟨scalarHom q, scalarHom_mem_assocCenter q⟩ a b

/-- Right scalar commutativity of `Localization S` on `CentralLocalization R S`. -/
instance instSMulCommClassLocalization :
    SMulCommClass (Localization S) (CentralLocalization R S) (CentralLocalization R S) where
  smul_comm q a b :=
    center_mul_left_comm ⟨scalarHom q, scalarHom_mem_assocCenter q⟩ a b

/-! ### 3. Universal property, associator/commutator scaling, and variety preservation -/

/-- **Universal property of central localization**: any ring homomorphism `f : R →+* B` into a
unital nonassociative ring `B` sending every `s ∈ S` to an invertible element of `assocCenter B`
lifts uniquely to `CentralLocalization R S →+* B`. -/
noncomputable def lift {B : Type*} [NonAssocRing B] (f : R →+* B)
    (hf : ∀ s : S, ∃ u : (assocCenter B)ˣ, (u.1 : B) = f ((s : assocCenter R) : R)) :
    CentralLocalization R S →+* B where
  toFun := Quotient.lift (s := centralLocalizationSetoid R S)
    (fun p : R × S ↦ f p.1 * (((Classical.choose (hf p.2))⁻¹ : (assocCenter B)ˣ).1 : B))
    (by rintro ⟨x, s⟩ ⟨y, t⟩ ⟨u, hu⟩
        let us := Classical.choose (hf s)
        have hus : (us.1 : B) = f ((s : assocCenter R) : R) := Classical.choose_spec (hf s)
        let ut := Classical.choose (hf t)
        have hut : (ut.1 : B) = f ((t : assocCenter R) : R) := Classical.choose_spec (hf t)
        let uu := Classical.choose (hf u)
        have huu : (uu.1 : B) = f ((u : assocCenter R) : R) := Classical.choose_spec (hf u)
        change f x * ((us⁻¹ : (assocCenter B)ˣ).1 : B) = f y * ((ut⁻¹ : (assocCenter B)ˣ).1 : B)
        have hfu := congrArg f hu
        simp only [map_mul, ← hus, ← hut, ← huu] at hfu
        have cancel_u : (ut.1 : B) * f x = (us.1 : B) * f y := by
          calc
            (ut.1 : B) * f x
                = (((uu⁻¹ * uu : (assocCenter B)ˣ).1) : B) * ((ut.1 : B) * f x) := by simp
            _ = ((uu⁻¹ : (assocCenter B)ˣ).1 : B) * ((uu.1 : B) * ((ut.1 : B) * f x)) :=
                center_left_assoc (uu⁻¹).1 uu.1 _
            _ = ((uu⁻¹ : (assocCenter B)ˣ).1 : B) * ((uu.1 : B) * ((us.1 : B) * f y)) := by
                rw [hfu]
            _ = (((uu⁻¹ * uu : (assocCenter B)ˣ).1) : B) * ((us.1 : B) * f y) :=
                (center_left_assoc (uu⁻¹).1 uu.1 _).symm
            _ = (us.1 : B) * f y := by simp
        calc
          f x * ((us⁻¹ : (assocCenter B)ˣ).1 : B)
              = (((ut⁻¹ * ut : (assocCenter B)ˣ).1) : B) *
                  (f x * ((us⁻¹ : (assocCenter B)ˣ).1 : B)) := by simp
          _ = ((ut⁻¹ : (assocCenter B)ˣ).1 : B) *
                ((ut.1 : B) * (f x * ((us⁻¹ : (assocCenter B)ˣ).1 : B))) :=
              center_left_assoc (ut⁻¹).1 ut.1 _
          _ = ((ut⁻¹ : (assocCenter B)ˣ).1 : B) *
                (((ut.1 : B) * f x) * ((us⁻¹ : (assocCenter B)ˣ).1 : B)) := by
              rw [center_left_assoc ut.1 (f x)]
          _ = ((ut⁻¹ : (assocCenter B)ˣ).1 : B) *
                (((us.1 : B) * f y) * ((us⁻¹ : (assocCenter B)ˣ).1 : B)) := by rw [cancel_u]
          _ = ((ut⁻¹ : (assocCenter B)ˣ).1 : B) *
                (f y * (((us * us⁻¹ : (assocCenter B)ˣ).1) : B)) := by
              rw [center_comm us.1 (f y), center_mid_assoc us.1 (f y)]
              rfl
          _ = ((ut⁻¹ : (assocCenter B)ˣ).1 : B) * f y := by simp
          _ = f y * ((ut⁻¹ : (assocCenter B)ˣ).1 : B) := center_comm (ut⁻¹).1 (f y))
  map_one' := by
    let u1 := Classical.choose (hf 1)
    have hu1_spec : (u1.1 : B) = f (((1 : S) : assocCenter R) : R) := Classical.choose_spec (hf 1)
    have hu1 : u1 = 1 := Units.ext <| Subtype.ext <| by simpa using hu1_spec
    change f 1 * ((u1⁻¹ : (assocCenter B)ˣ).1 : B) = 1
    simp [hu1]
  map_zero' := by
    change f 0 * _ = 0
    rw [map_zero, zero_mul]
  map_add' a b := by
    induction a using ind with | hmk x s =>
    induction b using ind with | hmk y t =>
    rw [add_mk]
    let us := Classical.choose (hf s)
    have hus : (us.1 : B) = f ((s : assocCenter R) : R) := Classical.choose_spec (hf s)
    let ut := Classical.choose (hf t)
    have hut : (ut.1 : B) = f ((t : assocCenter R) : R) := Classical.choose_spec (hf t)
    let ust := Classical.choose (hf (s * t))
    have hust : ust = us * ut := Units.ext <| Subtype.ext <| by
      calc
        (ust.1 : B) = f (((s * t : S) : assocCenter R) : R) := Classical.choose_spec (hf (s * t))
        _ = f ((s : assocCenter R) : R) * f ((t : assocCenter R) : R) := map_mul f _ _
        _ = (us.1 : B) * (ut.1 : B) := by rw [hus, hut]
    change f (((t : assocCenter R) : R) * x + ((s : assocCenter R) : R) * y) *
        ((ust⁻¹ : (assocCenter B)ˣ).1 : B) =
      f x * ((us⁻¹ : (assocCenter B)ˣ).1 : B) + f y * ((ut⁻¹ : (assocCenter B)ˣ).1 : B)
    let w : assocCenter B := ((us⁻¹ * ut⁻¹ : (assocCenter B)ˣ).1)
    have huinv : (us * ut)⁻¹ = us⁻¹ * ut⁻¹ := by rw [mul_inv_rev, mul_comm]
    have hinv : ((ust⁻¹ : (assocCenter B)ˣ).1 : B) = (w : B) := by rw [hust, huinv]
    simp only [map_add, map_mul, ← hus, ← hut, hinv, add_mul]
    congr 1
    · have hc1 : w * ut.1 = (us⁻¹).1 := by
        change (us⁻¹).1 * (ut⁻¹).1 * ut.1 = (us⁻¹).1
        rw [mul_assoc, Units.inv_mul, mul_one]
      calc
        ((ut.1 : B) * f x) * (w : B)
            = (w : B) * ((ut.1 : B) * f x) := (center_comm w _).symm
        _ = ((w * ut.1 : assocCenter B) : B) * f x := (center_mul_coe w ut.1 (f x)).symm
        _ = ((us⁻¹).1 : B) * f x := by rw [hc1]
        _ = f x * ((us⁻¹).1 : B) := center_comm (us⁻¹).1 (f x)
    · have hc2 : w * us.1 = (ut⁻¹).1 := by
        change (us⁻¹).1 * (ut⁻¹).1 * us.1 = (ut⁻¹).1
        rw [mul_comm (us⁻¹).1 (ut⁻¹).1, mul_assoc, Units.inv_mul, mul_one]
      calc
        ((us.1 : B) * f y) * (w : B)
            = (w : B) * ((us.1 : B) * f y) := (center_comm w _).symm
        _ = ((w * us.1 : assocCenter B) : B) * f y := (center_mul_coe w us.1 (f y)).symm
        _ = ((ut⁻¹).1 : B) * f y := by rw [hc2]
        _ = f y * ((ut⁻¹).1 : B) := center_comm (ut⁻¹).1 (f y)
  map_mul' a b := by
    induction a using ind with | hmk x s =>
    induction b using ind with | hmk y t =>
    rw [mul_mk]
    let us := Classical.choose (hf s)
    have hus : (us.1 : B) = f ((s : assocCenter R) : R) := Classical.choose_spec (hf s)
    let ut := Classical.choose (hf t)
    have hut : (ut.1 : B) = f ((t : assocCenter R) : R) := Classical.choose_spec (hf t)
    let ust := Classical.choose (hf (s * t))
    have hust : ust = us * ut := Units.ext <| Subtype.ext <| by
      calc
        (ust.1 : B) = f (((s * t : S) : assocCenter R) : R) := Classical.choose_spec (hf (s * t))
        _ = f ((s : assocCenter R) : R) * f ((t : assocCenter R) : R) := map_mul f _ _
        _ = (us.1 : B) * (ut.1 : B) := by rw [hus, hut]
    change f (x * y) * ((ust⁻¹ : (assocCenter B)ˣ).1 : B) =
      (f x * ((us⁻¹ : (assocCenter B)ˣ).1 : B)) * (f y * ((ut⁻¹ : (assocCenter B)ˣ).1 : B))
    have huinv : (us * ut)⁻¹ = us⁻¹ * ut⁻¹ := by rw [mul_inv_rev, mul_comm]
    have hinv : ((ust⁻¹ : (assocCenter B)ˣ).1 : B) =
        (((us⁻¹ * ut⁻¹ : (assocCenter B)ˣ).1) : B) := by
      rw [hust, huinv]
    rw [map_mul, hinv, ← center_comm (us⁻¹).1 (f x), ← center_comm (ut⁻¹).1 (f y),
      center_mul_mul_center (us⁻¹).1 (ut⁻¹).1 (f x) (f y),
      center_comm (us⁻¹.1 * ut⁻¹.1) (f x * f y)]
    rfl

@[grind =]
theorem lift_of {B : Type*} [NonAssocRing B] (f : R →+* B)
    (hf : ∀ s : S, ∃ u : (assocCenter B)ˣ, (u.1 : B) = f ((s : assocCenter R) : R)) (x : R) :
    lift f hf (of R S x) = f x := by
  let u1 := Classical.choose (hf 1)
  have hu1_spec : (u1.1 : B) = f (((1 : S) : assocCenter R) : R) := Classical.choose_spec (hf 1)
  have hu1 : u1 = 1 := Units.ext <| Subtype.ext <| by simpa using hu1_spec
  change f x * ((u1⁻¹ : (assocCenter B)ˣ).1 : B) = f x
  simp [hu1]

theorem lift_mk {B : Type*} [NonAssocRing B] (f : R →+* B)
    (hf : ∀ s : S, ∃ u : (assocCenter B)ˣ, (u.1 : B) = f ((s : assocCenter R) : R))
    (x : R) (s : S) (u : (assocCenter B)ˣ) (hu : (u.1 : B) = f ((s : assocCenter R) : R)) :
    lift f hf (mk x s) = f x * ((u⁻¹ : (assocCenter B)ˣ).1 : B) := by
  have heq : u = Classical.choose (hf s) :=
    Units.ext <| Subtype.ext <| hu.trans (Classical.choose_spec (hf s)).symm
  rw [heq, lift]
  rfl

theorem lift_unique {B : Type*} [NonAssocRing B] (f : R →+* B)
    (hf : ∀ s : S, ∃ u : (assocCenter B)ˣ, (u.1 : B) = f ((s : assocCenter R) : R))
    (g : CentralLocalization R S →+* B) (hg : ∀ x : R, g (of R S x) = f x) :
    g = lift f hf := by
  ext a
  induction a using ind with | hmk x s =>
  let us := Classical.choose (hf s)
  have hus : (us.1 : B) = f ((s : assocCenter R) : R) := Classical.choose_spec (hf s)
  have hg_inv : g (mk 1 s) = ((us⁻¹ : (assocCenter B)ˣ).1 : B) := by
    have h1 : (us.1 : B) * g (mk 1 s) = 1 := by
      rw [hus, ← hg, ← map_mul, (of_coe_mul_mk_one s).1, map_one]
    calc
      g (mk 1 s) = (((us⁻¹ * us : (assocCenter B)ˣ).1) : B) * g (mk 1 s) := by simp
      _ = ((us⁻¹ : (assocCenter B)ˣ).1 : B) * ((us.1 : B) * g (mk 1 s)) :=
          center_left_assoc (us⁻¹).1 us.1 _
      _ = ((us⁻¹ : (assocCenter B)ˣ).1 : B) := by rw [h1, mul_one]
  rw [mk_eq_of_mul_mk_one, map_mul, map_mul, hg, lift_of, hg_inv]
  have h1 : lift f hf (mk 1 s) = ((us⁻¹ : (assocCenter B)ˣ).1 : B) := by
    change f 1 * ((us⁻¹ : (assocCenter B)ˣ).1 : B) = _
    rw [map_one, one_mul]
  rw [h1]

/-- Scaling formula for the associator in `CentralLocalization R S`. -/
@[simp, grind =]
theorem associator_mk (x y z : R) (s t w : S) :
    associator (mk x s) (mk y t) (mk z w) = mk (associator x y z) (s * t * w) := by
  simp only [associator_apply, mul_mk]
  have hw : s * (t * w) = s * t * w := (mul_assoc s t w).symm
  rw [hw, sub_mk_same]

/-- Scaling formula for the commutator `(a * b - b * a)` in `CentralLocalization R S`. -/
@[grind =]
theorem commutator_mk (x y : R) (s t : S) :
    mk x s * mk y t - mk y t * mk x s = mk (x * y - y * x) (s * t) := by
  rw [mul_mk, mul_mk, mul_comm t s, sub_mk_same]

/-- Left alternativity passes from `R` to `CentralLocalization R S`. -/
instance instIsLeftAlternative [IsLeftAlternative R] :
    IsLeftAlternative (CentralLocalization R S) where
  left_alt a b := by
    induction a using ind with | hmk x s =>
    induction b using ind with | hmk y t =>
    rw [mul_mk, mul_mk, mul_mk, mul_mk, IsLeftAlternative.left_alt, mul_assoc]

/-- Right alternativity passes from `R` to `CentralLocalization R S`. -/
instance instIsRightAlternative [IsRightAlternative R] :
    IsRightAlternative (CentralLocalization R S) where
  right_alt a b := by
    induction a using ind with | hmk x s =>
    induction b using ind with | hmk y t =>
    rw [mul_mk, mul_mk, mul_mk, mul_mk, IsRightAlternative.right_alt, mul_assoc]

/-- Alternativity passes from `R` to `CentralLocalization R S`. -/
instance instIsAlternative [IsAlternative R] :
    IsAlternative (CentralLocalization R S) where

/-- Flexibility passes from `R` to `CentralLocalization R S`. -/
instance instIsFlexible [IsFlexible R] :
    IsFlexible (CentralLocalization R S) where
  flexible a b := by
    induction a using ind with | hmk x s =>
    induction b using ind with | hmk y t =>
    rw [mul_mk, mul_mk, mul_mk, mul_mk, IsFlexible.flexible, mul_assoc]

/-- Associativity passes from `R` to `CentralLocalization R S`. -/
instance instAssociative [h : Std.Associative (· * · : R → R → R)] :
    Std.Associative (· * · : CentralLocalization R S → CentralLocalization R S →
      CentralLocalization R S) where
  assoc a b c := by
    induction a using ind with | hmk x s =>
    induction b using ind with | hmk y t =>
    induction c using ind with | hmk z w =>
    rw [mul_mk, mul_mk, mul_mk, mul_mk, h.assoc, mul_assoc]

/-- If `(0 : assocCenter R) ∈ S`, then `CentralLocalization R S` is subsingleton. -/
theorem subsingleton_of_zero_mem (h0 : (0 : assocCenter R) ∈ S) :
    Subsingleton (CentralLocalization R S) :=
  ⟨fun a b ↦ by
    induction a using ind with | hmk x s =>
    induction b using ind with | hmk y t =>
    exact mk_eq_mk_iff.mpr ⟨⟨0, h0⟩, by simp⟩⟩

/-! ### 4. Regular central submonoids and center isomorphism -/

section Regular

/-- When `S` acts without zero divisors on `R`, `mk x s = mk y t` iff `t * x = s * y`. -/
theorem mk_eq_mk_iff_of_regular
    (hreg : ∀ (u : S) (r : R), ((u : assocCenter R) : R) * r = 0 → r = 0)
    {x y : R} {s t : S} :
    mk x s = mk y t ↔
      ((t : assocCenter R) : R) * x = ((s : assocCenter R) : R) * y := by
  rw [mk_eq_mk_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ sub_eq_zero.mp (hreg u _ (by rw [mul_sub, hu, sub_self])),
    fun h ↦ ⟨1, by rw [h]⟩⟩

/-- When `S` acts without zero divisors on `R`, `mk x s = 0` iff `x = 0`. -/
theorem mk_eq_zero_iff_of_regular
    (hreg : ∀ (u : S) (r : R), ((u : assocCenter R) : R) * r = 0 → r = 0)
    {x : R} {s : S} :
    mk x s = 0 ↔ x = 0 := by
  rw [zero_def, mk_eq_mk_iff_of_regular hreg]
  simp

/-- When `S` acts without zero divisors on `R`, `of R S : R →+* CentralLocalization R S` is
injective. -/
theorem of_injective_of_regular
    (hreg : ∀ (u : S) (r : R), ((u : assocCenter R) : R) * r = 0 → r = 0) :
    Function.Injective (of R S) := fun x y hxy ↦ by
  simpa using (mk_eq_mk_iff_of_regular hreg).mp hxy

/-- When `R` is nontrivial and `S` acts without zero divisors on `R`, `CentralLocalization R S`
is nontrivial. -/
theorem nontrivial_of_regular [Nontrivial R]
    (hreg : ∀ (u : S) (r : R), ((u : assocCenter R) : R) * r = 0 → r = 0) :
    Nontrivial (CentralLocalization R S) :=
  (of_injective_of_regular hreg).nontrivial

/-- When `S` acts without zero divisors on `R`, `CentralLocalization R S` is associative iff `R`
is associative. -/
theorem associative_iff
    (hreg : ∀ (u : S) (r : R), ((u : assocCenter R) : R) * r = 0 → r = 0) :
    Std.Associative (· * · : CentralLocalization R S → CentralLocalization R S →
        CentralLocalization R S) ↔
      Std.Associative (· * · : R → R → R) := by
  refine ⟨fun ⟨h⟩ ↦ ⟨fun x y z ↦ of_injective_of_regular hreg ?_⟩, fun _ ↦ inferInstance⟩
  simp only [map_mul, h]

/-- When `S` acts without zero divisors on `R`, `CentralLocalization R S` is commutative iff `R`
is commutative. -/
theorem mul_comm_iff
    (hreg : ∀ (u : S) (r : R), ((u : assocCenter R) : R) * r = 0 → r = 0) :
    (∀ a b : CentralLocalization R S, a * b = b * a) ↔ ∀ x y : R, x * y = y * x := by
  refine ⟨fun h x y ↦ of_injective_of_regular hreg ?_, fun h a b ↦ ?_⟩
  · simpa only [map_mul] using h (of R S x) (of R S y)
  · induction a using ind with | hmk x s =>
    induction b using ind with | hmk y t =>
    rw [mul_mk, mul_mk, h x y, mul_comm s t]

/-- `NoZeroDivisors R` passes to `CentralLocalization R S` whenever `S` acts without zero
divisors on `R`. -/
theorem noZeroDivisors_of_regular [NoZeroDivisors R]
    (hreg : ∀ (u : S) (r : R), ((u : assocCenter R) : R) * r = 0 → r = 0) :
    NoZeroDivisors (CentralLocalization R S) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    induction a using ind with | hmk x s =>
    induction b using ind with | hmk y t =>
    rw [mul_mk, mk_eq_zero_iff_of_regular hreg] at hab
    rcases eq_zero_or_eq_zero_of_mul_eq_zero hab with rfl | rfl
    · exact Or.inl (mk_zero s)
    · exact Or.inr (mk_zero t)

/-- When `S` acts without zero divisors on `R`, a fraction `mk x s` lies in
`assocCenter (CentralLocalization R S)` iff `x ∈ assocCenter R`. -/
theorem mk_mem_assocCenter_iff_of_regular
    (hreg : ∀ (u : S) (r : R), ((u : assocCenter R) : R) * r = 0 → r = 0)
    {x : R} {s : S} :
    mk x s ∈ assocCenter (CentralLocalization R S) ↔ x ∈ assocCenter R := by
  refine ⟨fun h ↦ ?_, fun hx ↦ mk_coe_mem_assocCenter ⟨x, hx⟩ s⟩
  obtain ⟨hnuc, hcomm⟩ := mem_assocCenter_iff.mp h
  obtain ⟨hl, hm, hr⟩ := mem_nucleus_iff.mp hnuc
  refine mem_assocCenter_iff.mpr ⟨mem_nucleus_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · refine mem_leftNucleus_iff.mpr fun y z ↦ ?_
    have h0 := mem_leftNucleus_iff.mp hl (of R S y) (of R S z)
    rw [of_apply, of_apply, associator_mk] at h0
    exact (mk_eq_zero_iff_of_regular hreg).mp h0
  · refine mem_middleNucleus_iff.mpr fun y z ↦ ?_
    have h0 := mem_middleNucleus_iff.mp hm (of R S y) (of R S z)
    rw [of_apply, of_apply, associator_mk] at h0
    exact (mk_eq_zero_iff_of_regular hreg).mp h0
  · refine mem_rightNucleus_iff.mpr fun y z ↦ ?_
    have h0 := mem_rightNucleus_iff.mp hr (of R S y) (of R S z)
    rw [of_apply, of_apply, associator_mk] at h0
    exact (mk_eq_zero_iff_of_regular hreg).mp h0
  · intro y
    have hc := sub_eq_zero.mpr (hcomm (of R S y))
    rw [of_apply, commutator_mk] at hc
    exact sub_eq_zero.mp ((mk_eq_zero_iff_of_regular hreg).mp hc)

/-- **Center of a regular central localization**: when `S` acts without zero divisors on `R`,
`toAssocCenterHom` is a ring isomorphism `Localization S ≃+* assocCenter (CentralLocalization R S)`.
-/
noncomputable def assocCenterEquiv
    (hreg : ∀ (u : S) (r : R), ((u : assocCenter R) : R) * r = 0 → r = 0) :
    Localization S ≃+* assocCenter (CentralLocalization R S) :=
  RingEquiv.ofBijective toAssocCenterHom ⟨fun p q hpq ↦ by
    induction p using Localization.induction_on with | H cp =>
    induction q using Localization.induction_on with | H cq =>
    rcases cp with ⟨cp, sp⟩
    rcases cq with ⟨cq, sq⟩
    dsimp only at hpq ⊢
    have hval := congrArg Subtype.val hpq
    rw [coe_toAssocCenterHom_mk, coe_toAssocCenterHom_mk, mk_eq_mk_iff_of_regular hreg] at hval
    rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq]
    exact congrArg (algebraMap (assocCenter R) (Localization S)) (Subtype.ext hval),
    fun z ↦ by
      rcases z with ⟨a, ha⟩
      induction a using ind with | hmk x s =>
      have hx : x ∈ assocCenter R := (mk_mem_assocCenter_iff_of_regular hreg).mp ha
      refine ⟨Localization.mk ⟨x, hx⟩ s, Subtype.ext ?_⟩
      exact coe_toAssocCenterHom_mk ⟨x, hx⟩ s⟩

@[simp, grind =]
theorem coe_assocCenterEquiv_mk
    (hreg : ∀ (u : S) (r : R), ((u : assocCenter R) : R) * r = 0 → r = 0)
    (c : assocCenter R) (s : S) :
    ((assocCenterEquiv hreg (Localization.mk c s)) : CentralLocalization R S) = mk (c : R) s :=
  coe_toAssocCenterHom_mk c s

theorem assocCenterEquiv_apply
    (hreg : ∀ (u : S) (r : R), ((u : assocCenter R) : R) * r = 0 → r = 0)
    (q : Localization S) :
    assocCenterEquiv hreg q = toAssocCenterHom q := by
  rw [assocCenterEquiv]
  rfl

@[simp, grind =]
theorem assocCenterEquiv_symm_mk
    (hreg : ∀ (u : S) (r : R), ((u : assocCenter R) : R) * r = 0 → r = 0)
    (c : assocCenter R) (s : S) :
    (assocCenterEquiv hreg).symm ⟨mk (c : R) s, mk_coe_mem_assocCenter c s⟩ =
      Localization.mk c s := by
  apply (assocCenterEquiv hreg).injective
  rw [RingEquiv.apply_symm_apply]
  exact Subtype.ext (coe_assocCenterEquiv_mk hreg c s).symm

theorem assocCenterEquiv_symm_apply_eq
    (hreg : ∀ (u : S) (r : R), ((u : assocCenter R) : R) * r = 0 → r = 0)
    (z : assocCenter (CentralLocalization R S)) :
    ((assocCenterEquiv hreg ((assocCenterEquiv hreg).symm z) :
      assocCenter (CentralLocalization R S)) : CentralLocalization R S) =
      (z : CentralLocalization R S) := by
  rw [RingEquiv.apply_symm_apply]

end Regular

end CentralLocalization

end SetoidAndRing

/-! ### 5. Full center localization `R // C` (`NonAssocRing.CenterLocalization`) -/

/-- The **localization `R // C` of a unital nonassociative ring `R` at its center**, defined as
`CentralLocalization R (nonZeroDivisors (assocCenter R))`. -/
abbrev CenterLocalization (R : Type*) [NonAssocRing R] : Type _ :=
  CentralLocalization R (nonZeroDivisors (assocCenter R))

namespace CenterLocalization

/-- In any nontrivial unital nonassociative ring `R`, `assocCenter R` is nontrivial (`0 ≠ 1`). -/
instance instNontrivialAssocCenter {R : Type*} [NonAssocRing R] [Nontrivial R] :
    Nontrivial (assocCenter R) :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩

/-- In a nontrivial unital nonassociative ring `R` without zero divisors, `assocCenter R` is an
integral domain (`IsDomain`). -/
instance instIsDomainAssocCenter {R : Type*} [NonAssocRing R] [Nontrivial R] [NoZeroDivisors R] :
    IsDomain (assocCenter R) :=
  NoZeroDivisors.to_isDomain (assocCenter R)

/-- Every element of `nonZeroDivisors (assocCenter R)` acts without zero divisors on `R` when
`NoZeroDivisors R` holds. -/
theorem regular_nonZeroDivisors_assocCenter {R : Type*} [NonAssocRing R] [NoZeroDivisors R]
    (u : nonZeroDivisors (assocCenter R)) (r : R)
    (h : ((u : assocCenter R) : R) * r = 0) : r = 0 := by
  by_cases hnt : Nontrivial (assocCenter R)
  · have hu0 : (u : assocCenter R) ≠ 0 := nonZeroDivisors.ne_zero u.2
    have huR : ((u : assocCenter R) : R) ≠ 0 := fun h0 ↦ hu0 (Subtype.ext h0)
    exact (eq_zero_or_eq_zero_of_mul_eq_zero h).resolve_left huR
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have h10 : (1 : R) = 0 :=
      congrArg Subtype.val (Subsingleton.elim (1 : assocCenter R) (0 : assocCenter R))
    calc r = 1 * r := (one_mul r).symm
      _ = 0 * r := by rw [h10]
      _ = 0 := zero_mul r

/-- For `NoZeroDivisors R`, the canonical embedding `R →+* CenterLocalization R` is injective. -/
theorem of_injective {R : Type*} [NonAssocRing R] [NoZeroDivisors R] :
    Function.Injective (CentralLocalization.of R (nonZeroDivisors (assocCenter R))) :=
  CentralLocalization.of_injective_of_regular regular_nonZeroDivisors_assocCenter

/-- For `NoZeroDivisors R`, `CenterLocalization R` has no zero divisors. -/
instance instNoZeroDivisors {R : Type*} [NonAssocRing R] [NoZeroDivisors R] :
    NoZeroDivisors (CenterLocalization R) :=
  CentralLocalization.noZeroDivisors_of_regular regular_nonZeroDivisors_assocCenter

section NontrivialDomain

variable {R : Type*} [NonAssocRing R] [Nontrivial R] [NoZeroDivisors R]

/-- For `NoZeroDivisors R`, `CenterLocalization R` is nontrivial. -/
instance instNontrivial : Nontrivial (CenterLocalization R) :=
  CentralLocalization.nontrivial_of_regular regular_nonZeroDivisors_assocCenter

/-- **Center of `R // C` is the fraction field of `C`**: for any nontrivial unital nonassociative
ring `R` without zero divisors, `FractionRing (assocCenter R)` is canonically ring-isomorphic to
`assocCenter (CenterLocalization R)`. -/
noncomputable def fractionRingEquivAssocCenter :
    FractionRing (assocCenter R) ≃+* assocCenter (CenterLocalization R) :=
  CentralLocalization.assocCenterEquiv regular_nonZeroDivisors_assocCenter

omit [Nontrivial R] in
@[simp, grind =]
theorem coe_fractionRingEquivAssocCenter_mk (c : assocCenter R)
    (s : nonZeroDivisors (assocCenter R)) :
    ((fractionRingEquivAssocCenter (Localization.mk c s)) : CenterLocalization R) =
      CentralLocalization.mk (c : R) s :=
  CentralLocalization.coe_assocCenterEquiv_mk regular_nonZeroDivisors_assocCenter c s

omit [Nontrivial R] in
theorem fractionRingEquivAssocCenter_apply (q : FractionRing (assocCenter R)) :
    fractionRingEquivAssocCenter q = CentralLocalization.toAssocCenterHom q := by
  rw [fractionRingEquivAssocCenter, CentralLocalization.assocCenterEquiv_apply]

omit [Nontrivial R] in
@[simp, grind =]
theorem fractionRingEquivAssocCenter_symm_mk (c : assocCenter R)
    (s : nonZeroDivisors (assocCenter R)) :
    fractionRingEquivAssocCenter.symm
        ⟨CentralLocalization.mk (c : R) s, CentralLocalization.mk_coe_mem_assocCenter c s⟩ =
      Localization.mk c s :=
  CentralLocalization.assocCenterEquiv_symm_mk regular_nonZeroDivisors_assocCenter c s

/-- Consequently, `assocCenter (CenterLocalization R)` is a field (`IsField`). -/
theorem isField_assocCenter : IsField (assocCenter (CenterLocalization R)) :=
  MulEquiv.isField (Field.toIsField (FractionRing (assocCenter R)))
    (fractionRingEquivAssocCenter (R := R)).symm.toMulEquiv

end NontrivialDomain

private lemma octonion_int_nsmul_eq_zero {k : ℕ} (hk : k ≠ 0) {r : TauCeti.Octonion ℤ}
    (hr : k • r = 0) : r = 0 := by
  have hkZ : (k : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hsmul : (k : ℤ) • r = 0 := by simpa only [natCast_zsmul] using hr
  ext i
  · exact (mul_eq_zero.mp (congrArg TauCeti.Octonion.a hsmul)).resolve_left hkZ
  · exact (mul_eq_zero.mp (congrArg TauCeti.Octonion.b hsmul)).resolve_left hkZ
  · exact (mul_eq_zero.mp (congrFun (congrArg TauCeti.Octonion.v hsmul) i)).resolve_left hkZ
  · exact (mul_eq_zero.mp (congrFun (congrArg TauCeti.Octonion.w hsmul) i)).resolve_left hkZ

private lemma coe_natCast_assocCenter {B : Type*} [NonAssocRing B] (n : ℕ) :
    (((n : assocCenter B) : B)) = (n : B) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    exact congrArg₂ (· + ·) ih rfl

/-- Non-vacuity and separation witness: on Zorn's integral split octonion ring
`TauCeti.Octonion ℤ`, `CentralLocalization` at `Submonoid.powers 2` is an alternative,
nonassociative ring in which `(2 : CentralLocalization _ _)` is invertible. -/
theorem octonionInt_powersTwo_witness :
    let S := Submonoid.powers (2 : assocCenter (TauCeti.Octonion ℤ))
    IsAlternative (CentralLocalization (TauCeti.Octonion ℤ) S) ∧
      ¬ Std.Associative (· * · :
        CentralLocalization (TauCeti.Octonion ℤ) S →
          CentralLocalization (TauCeti.Octonion ℤ) S →
            CentralLocalization (TauCeti.Octonion ℤ) S) ∧
      ∃ inv2 : CentralLocalization (TauCeti.Octonion ℤ) S,
        (2 : CentralLocalization (TauCeti.Octonion ℤ) S) * inv2 = 1 := by
  let S := Submonoid.powers (2 : assocCenter (TauCeti.Octonion ℤ))
  have hmem2 : (2 : assocCenter (TauCeti.Octonion ℤ)) ∈ S :=
    Submonoid.mem_powers (2 : assocCenter (TauCeti.Octonion ℤ))
  have hreg : ∀ (u : S) (r : TauCeti.Octonion ℤ),
      ((u : assocCenter (TauCeti.Octonion ℤ)) : TauCeti.Octonion ℤ) * r = 0 → r = 0 := by
    rintro ⟨_, hu⟩ r hr
    rw [Submonoid.mem_powers_iff] at hu
    obtain ⟨n, rfl⟩ := hu
    have hc : (2 : assocCenter (TauCeti.Octonion ℤ)) ^ n =
        ((2 ^ n : ℕ) : assocCenter (TauCeti.Octonion ℤ)) := by
      have h2nat : (2 : assocCenter (TauCeti.Octonion ℤ)) = (2 : ℕ) := rfl
      rw [h2nat, ← Nat.cast_pow]
    have hcoe : ((((2 : assocCenter (TauCeti.Octonion ℤ)) ^ n :
          assocCenter (TauCeti.Octonion ℤ)) : TauCeti.Octonion ℤ)) * r =
        (2 ^ n : ℕ) • r := by
      rw [hc, coe_natCast_assocCenter, nsmul_eq_mul]
    rw [hcoe] at hr
    exact octonion_int_nsmul_eq_zero (pow_ne_zero n (by decide)) hr
  refine ⟨inferInstance, ?_, ⟨CentralLocalization.mk 1 ⟨2, hmem2⟩, ?_⟩⟩
  · rw [CentralLocalization.associative_iff hreg]
    exact TauCeti.Octonion.not_associative
  · have h2 : (2 : CentralLocalization (TauCeti.Octonion ℤ) S) =
        CentralLocalization.of (TauCeti.Octonion ℤ) S
          (((2 : assocCenter (TauCeti.Octonion ℤ)) : TauCeti.Octonion ℤ)) := by
      have hc2 : ((2 : assocCenter (TauCeti.Octonion ℤ)) : TauCeti.Octonion ℤ) =
          (2 : TauCeti.Octonion ℤ) := by
        have h2nat : (2 : assocCenter (TauCeti.Octonion ℤ)) = (2 : ℕ) := rfl
        rw [h2nat, coe_natCast_assocCenter]
        rfl
      rw [hc2, map_ofNat]
    rw [h2]
    exact (CentralLocalization.of_coe_mul_mk_one ⟨2, hmem2⟩).1

end CenterLocalization

end NonAssocRing

end
