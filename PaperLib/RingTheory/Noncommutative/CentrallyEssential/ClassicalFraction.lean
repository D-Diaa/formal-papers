module

public import PaperLib.RingTheory.OreLocalization.Basic
public import Mathlib.Algebra.MonoidAlgebra.Defs

import Mathlib.Algebra.Group.Units.Opposite
import Mathlib.Algebra.Ring.NonZeroDivisors

/-!
# Classical Rings of Fractions of Associative Rings

This module develops classical right and left rings of fractions for not-necessarily-unital
associative rings (`NonUnitalRing`), constructive existence from a regular element and the regular
right Ore condition, universal ring isomorphisms over the base ring, left/right compatibility,
center permanence, bridges to Mathlib's unital `OreLocalization` at `R⁰`, and the
central-multiplier Ore existence criterion.

## Main definitions

* `PaperLib.NonUnitalRing.SatisfiesRightOreRegular`,
  `PaperLib.NonUnitalRing.SatisfiesLeftOreRegular`,
  `PaperLib.NonUnitalRing.IsRightClassicalQuotient`,
  `PaperLib.NonUnitalRing.IsLeftClassicalQuotient`,
  `PaperLib.NonUnitalRing.RightClassicalQuotient`.

## Main results

* `PaperLib.NonUnitalRing.RightClassicalQuotient.isRightClassicalQuotient`,
  `PaperLib.NonUnitalRing.exists_isRightClassicalQuotient_iff`,
  `PaperLib.NonUnitalRing.IsRightClassicalQuotient.ringEquiv`,
  `PaperLib.NonUnitalRing.IsLeftClassicalQuotient.ringEquiv`,
  `PaperLib.NonUnitalRing.IsRightClassicalQuotient.ringEquivOfLeft`,
  `PaperLib.NonUnitalRing.IsRightClassicalQuotient.map_mem_center_iff`,
  `PaperLib.OreLocalization.satisfiesRightOre_nonZeroDivisors_iff_satisfiesRightOreRegular`,
  `PaperLib.NonUnitalRing.isRightClassicalQuotient_toNonUnitalRingHom_iff`,
  `PaperLib.NonUnitalRing.satisfiesRightOreRegular_of_forall_exists_mul_mem_center`,
  `PaperLib.OreLocalization.satisfiesRightOre_nonZeroDivisors_of_forall_exists_mul_mem_center`.

## References

* T. Y. Lam, *Lectures on Modules and Rings*, Springer GTM 189, 1999, Chapter 4.
* D. S. Passman, *The Algebraic Structure of Group Rings*, Wiley-Interscience, 1977, Section 4.4.
-/

public section

universe u

namespace PaperLib

namespace NonUnitalRing

section OrePredicates

variable (R : Type*) [NonUnitalRing R]

/-- A non-unital associative ring $R$ satisfies the right regular Ore condition if for all
$a, b \in R$ with $b$ regular, there exist $c, d \in R$ with $d$ regular such that $b c = a d$. -/
@[expose] def SatisfiesRightOreRegular : Prop :=
  ∀ a b : R, IsRegular b → ∃ c d : R, IsRegular d ∧ b * c = a * d

/-- Definitional unfolding of `NonUnitalRing.SatisfiesRightOreRegular`. -/
lemma satisfiesRightOreRegular_def :
    SatisfiesRightOreRegular R =
      ∀ a b : R, IsRegular b → ∃ c d : R, IsRegular d ∧ b * c = a * d := rfl

/-- Characterization of `NonUnitalRing.SatisfiesRightOreRegular`. -/
@[grind =]
lemma satisfiesRightOreRegular_iff :
    SatisfiesRightOreRegular R ↔
      ∀ a b : R, IsRegular b → ∃ c d : R, IsRegular d ∧ b * c = a * d := Iff.rfl

/-- A non-unital associative ring $R$ satisfies the left regular Ore condition if for all
$a, b \in R$ with $b$ regular, there exist $c, d \in R$ with $d$ regular such that $c b = d a$. -/
@[expose] def SatisfiesLeftOreRegular : Prop :=
  ∀ a b : R, IsRegular b → ∃ c d : R, IsRegular d ∧ c * b = d * a

/-- Definitional unfolding of `NonUnitalRing.SatisfiesLeftOreRegular`. -/
lemma satisfiesLeftOreRegular_def :
    SatisfiesLeftOreRegular R =
      ∀ a b : R, IsRegular b → ∃ c d : R, IsRegular d ∧ c * b = d * a := rfl

/-- Characterization of `NonUnitalRing.SatisfiesLeftOreRegular`. -/
@[grind =]
lemma satisfiesLeftOreRegular_iff :
    SatisfiesLeftOreRegular R ↔
      ∀ a b : R, IsRegular b → ∃ c d : R, IsRegular d ∧ c * b = d * a := Iff.rfl

variable {R}

/-- Every non-unital commutative ring satisfies `NonUnitalRing.SatisfiesRightOreRegular`. -/
lemma satisfiesRightOreRegular_of_nonUnitalCommRing {A : Type*} [NonUnitalCommRing A] :
    SatisfiesRightOreRegular A :=
  fun a b hb ↦ ⟨a, b, hb, mul_comm b a⟩

/-- Every non-unital commutative ring satisfies `NonUnitalRing.SatisfiesLeftOreRegular`. -/
lemma satisfiesLeftOreRegular_of_nonUnitalCommRing {A : Type*} [NonUnitalCommRing A] :
    SatisfiesLeftOreRegular A :=
  fun a b hb ↦ ⟨a, b, hb, mul_comm a b⟩

/-- Opposite duality between `SatisfiesRightOreRegular` and `SatisfiesLeftOreRegular`. -/
theorem satisfiesRightOreRegular_mulOpposite_iff :
    SatisfiesRightOreRegular Rᵐᵒᵖ ↔ SatisfiesLeftOreRegular R := by
  refine ⟨fun h a b hb ↦ ?_, fun h a b hb ↦ ?_⟩
  · obtain ⟨c, d, hd, hcd⟩ := h (MulOpposite.op a) (MulOpposite.op b) (isRegular_op.mpr hb)
    exact ⟨c.unop, d.unop, isRegular_unop.mpr hd, by simpa using congr_arg MulOpposite.unop hcd⟩
  · obtain ⟨c, d, hd, hcd⟩ := h a.unop b.unop (isRegular_unop.mpr hb)
    exact ⟨MulOpposite.op c, MulOpposite.op d, isRegular_op.mpr hd,
      MulOpposite.unop_injective (by simpa using hcd)⟩

/-- Opposite duality between `SatisfiesLeftOreRegular` and `SatisfiesRightOreRegular`. -/
theorem satisfiesLeftOreRegular_mulOpposite_iff :
    SatisfiesLeftOreRegular Rᵐᵒᵖ ↔ SatisfiesRightOreRegular R := by
  refine ⟨fun h a b hb ↦ ?_, fun h a b hb ↦ ?_⟩
  · obtain ⟨c, d, hd, hcd⟩ := h (MulOpposite.op a) (MulOpposite.op b) (isRegular_op.mpr hb)
    exact ⟨c.unop, d.unop, isRegular_unop.mpr hd, by simpa using congr_arg MulOpposite.unop hcd⟩
  · obtain ⟨c, d, hd, hcd⟩ := h a.unop b.unop (isRegular_unop.mpr hb)
    exact ⟨MulOpposite.op c, MulOpposite.op d, isRegular_op.mpr hd,
      MulOpposite.unop_injective (by simpa using hcd)⟩

end OrePredicates

section QuotientPredicates

variable {R Q : Type*} [NonUnitalRing R] [Ring Q]

/-- A non-unital ring homomorphism $h : R \to_{\mathrm{nu}} Q$ into a unital ring $Q$ makes $Q$
a classical right ring of fractions of $R$ if $h$ is injective, $h(b)$ is a unit in $Q$ for every
regular $b \in R$, and every $q \in Q$ satisfies $q h(b) = h(a)$ for some $a, b \in R$ with $b$
regular. -/
@[expose] def IsRightClassicalQuotient (h : R →ₙ+* Q) : Prop :=
  Function.Injective h ∧ (∀ b : R, IsRegular b → IsUnit (h b)) ∧
    (∀ q : Q, ∃ a b : R, IsRegular b ∧ q * h b = h a)

/-- Definitional unfolding of `NonUnitalRing.IsRightClassicalQuotient`. -/
lemma isRightClassicalQuotient_def (h : R →ₙ+* Q) :
    IsRightClassicalQuotient h = (Function.Injective h ∧
      (∀ b : R, IsRegular b → IsUnit (h b)) ∧
      (∀ q : Q, ∃ a b : R, IsRegular b ∧ q * h b = h a)) := rfl

/-- Characterization of `NonUnitalRing.IsRightClassicalQuotient`. -/
@[grind =]
lemma isRightClassicalQuotient_iff {h : R →ₙ+* Q} :
    IsRightClassicalQuotient h ↔ Function.Injective h ∧
      (∀ b : R, IsRegular b → IsUnit (h b)) ∧
      (∀ q : Q, ∃ a b : R, IsRegular b ∧ q * h b = h a) := Iff.rfl

namespace IsRightClassicalQuotient

variable {h : R →ₙ+* Q}

lemma injective (hh : IsRightClassicalQuotient h) : Function.Injective h := hh.1

lemma isUnit (hh : IsRightClassicalQuotient h) (b : R) (hb : IsRegular b) : IsUnit (h b) :=
  hh.2.1 b hb

lemma exists_mul_eq (hh : IsRightClassicalQuotient h) (q : Q) :
    ∃ a b : R, IsRegular b ∧ q * h b = h a := hh.2.2 q

/-- The chosen unit $h(b) \in Q^\times$ for a regular element $b \in R$. -/
@[expose]
noncomputable def unit (hh : IsRightClassicalQuotient h) (b : R) (hb : IsRegular b) : Qˣ :=
  (hh.isUnit b hb).unit

lemma unit_def (hh : IsRightClassicalQuotient h) (b : R) (hb : IsRegular b) :
    hh.unit b hb = (hh.isUnit b hb).unit := rfl

@[simp, grind =]
lemma coe_unit (hh : IsRightClassicalQuotient h) (b : R) (hb : IsRegular b) :
    ((hh.unit b hb : Qˣ) : Q) = h b := (hh.isUnit b hb).unit_spec

/-- Existence of a right classical quotient ring implies $R$ has a regular element. -/
lemma exists_isRegular (hh : IsRightClassicalQuotient h) : ∃ b : R, IsRegular b := by
  obtain ⟨_, b, hb, _⟩ := hh.exists_mul_eq 1; exact ⟨b, hb⟩

end IsRightClassicalQuotient

/-- A non-unital ring homomorphism $h : R \to_{\mathrm{nu}} Q$ into a unital ring $Q$ makes $Q$
a classical left ring of fractions of $R$ if $h$ is injective, $h(b)$ is a unit in $Q$ for every
regular $b \in R$, and every $q \in Q$ satisfies $h(b) q = h(a)$ for some $a, b \in R$ with $b$
regular. -/
@[expose] def IsLeftClassicalQuotient (h : R →ₙ+* Q) : Prop :=
  Function.Injective h ∧ (∀ b : R, IsRegular b → IsUnit (h b)) ∧
    (∀ q : Q, ∃ a b : R, IsRegular b ∧ h b * q = h a)

/-- Definitional unfolding of `NonUnitalRing.IsLeftClassicalQuotient`. -/
lemma isLeftClassicalQuotient_def (h : R →ₙ+* Q) :
    IsLeftClassicalQuotient h = (Function.Injective h ∧
      (∀ b : R, IsRegular b → IsUnit (h b)) ∧
      (∀ q : Q, ∃ a b : R, IsRegular b ∧ h b * q = h a)) := rfl

/-- Characterization of `NonUnitalRing.IsLeftClassicalQuotient`. -/
@[grind =]
lemma isLeftClassicalQuotient_iff {h : R →ₙ+* Q} :
    IsLeftClassicalQuotient h ↔ Function.Injective h ∧
      (∀ b : R, IsRegular b → IsUnit (h b)) ∧
      (∀ q : Q, ∃ a b : R, IsRegular b ∧ h b * q = h a) := Iff.rfl

namespace IsLeftClassicalQuotient

variable {h : R →ₙ+* Q}

lemma injective (hh : IsLeftClassicalQuotient h) : Function.Injective h := hh.1

lemma isUnit (hh : IsLeftClassicalQuotient h) (b : R) (hb : IsRegular b) : IsUnit (h b) :=
  hh.2.1 b hb

lemma exists_mul_eq (hh : IsLeftClassicalQuotient h) (q : Q) :
    ∃ a b : R, IsRegular b ∧ h b * q = h a := hh.2.2 q

/-- The chosen unit $h(b) \in Q^\times$ for a regular element $b \in R$. -/
@[expose]
noncomputable def unit (hh : IsLeftClassicalQuotient h) (b : R) (hb : IsRegular b) : Qˣ :=
  (hh.isUnit b hb).unit

lemma unit_def (hh : IsLeftClassicalQuotient h) (b : R) (hb : IsRegular b) :
    hh.unit b hb = (hh.isUnit b hb).unit := rfl

@[simp, grind =]
lemma coe_unit (hh : IsLeftClassicalQuotient h) (b : R) (hb : IsRegular b) :
    ((hh.unit b hb : Qˣ) : Q) = h b := (hh.isUnit b hb).unit_spec

/-- Existence of a left classical quotient ring of $R$ implies $R$ has a regular element. -/
lemma exists_isRegular (hh : IsLeftClassicalQuotient h) : ∃ b : R, IsRegular b := by
  obtain ⟨_, b, hb, _⟩ := hh.exists_mul_eq 1
  exact ⟨b, hb⟩

end IsLeftClassicalQuotient

private lemma injective_op_iff (h : R →ₙ+* Q) :
    Function.Injective (NonUnitalRingHom.op h) ↔ Function.Injective h :=
  ⟨fun hi _ _ hxy ↦ MulOpposite.op_injective (hi (congr_arg MulOpposite.op hxy)),
   fun hi _ _ hxy ↦ MulOpposite.unop_injective (hi (MulOpposite.op_injective hxy))⟩

private lemma isUnit_op_forall_iff (h : R →ₙ+* Q) :
    (∀ b : Rᵐᵒᵖ, IsRegular b → IsUnit ((NonUnitalRingHom.op h) b)) ↔
      (∀ b : R, IsRegular b → IsUnit (h b)) :=
  ⟨fun hu b hb ↦ isUnit_op.mp (hu (MulOpposite.op b) (isRegular_op.mpr hb)),
   fun hu b hb ↦ isUnit_op.mpr (hu b.unop (isRegular_unop.mpr hb))⟩

private lemma op_exists_mul_eq_iff (h : R →ₙ+* Q) :
    (∀ q : Qᵐᵒᵖ, ∃ a b : Rᵐᵒᵖ, IsRegular b ∧ (NonUnitalRingHom.op h) b * q =
      (NonUnitalRingHom.op h) a) ↔
      (∀ q : Q, ∃ a b : R, IsRegular b ∧ q * h b = h a) := by
  refine ⟨fun hex q ↦ ?_, fun hex q ↦ ?_⟩
  · obtain ⟨a, b, hb, hab⟩ := hex (MulOpposite.op q)
    exact ⟨a.unop, b.unop, isRegular_unop.mpr hb, MulOpposite.op_injective hab⟩
  · obtain ⟨a, b, hb, hab⟩ := hex q.unop
    exact ⟨MulOpposite.op a, MulOpposite.op b, isRegular_op.mpr hb,
      MulOpposite.unop_injective (by simpa using hab)⟩

/-- Passing to multiplicative opposites turns `IsRightClassicalQuotient h` into
`IsLeftClassicalQuotient (NonUnitalRingHom.op h)`. -/
theorem isLeftClassicalQuotient_op_iff {h : R →ₙ+* Q} :
    IsLeftClassicalQuotient (NonUnitalRingHom.op h) ↔ IsRightClassicalQuotient h :=
  and_congr (injective_op_iff h) (and_congr (isUnit_op_forall_iff h) (op_exists_mul_eq_iff h))

/-- Passing to multiplicative opposites turns `IsLeftClassicalQuotient h` into
`IsRightClassicalQuotient (NonUnitalRingHom.op h)`. -/
theorem isRightClassicalQuotient_op_iff {h : R →ₙ+* Q} :
    IsRightClassicalQuotient (NonUnitalRingHom.op h) ↔ IsLeftClassicalQuotient h := by
  refine and_congr (injective_op_iff h) (and_congr (isUnit_op_forall_iff h) ?_)
  refine ⟨fun hex q ↦ ?_, fun hex q ↦ ?_⟩
  · obtain ⟨a, b, hb, hab⟩ := hex (MulOpposite.op q)
    exact ⟨a.unop, b.unop, isRegular_unop.mpr hb, MulOpposite.op_injective hab⟩
  · obtain ⟨a, b, hb, hab⟩ := hex q.unop
    exact ⟨MulOpposite.op a, MulOpposite.op b, isRegular_op.mpr hb,
      MulOpposite.unop_injective (by simpa using hab)⟩

lemma IsRightClassicalQuotient.op {h : R →ₙ+* Q} (hh : IsRightClassicalQuotient h) :
    IsLeftClassicalQuotient (NonUnitalRingHom.op h) := isLeftClassicalQuotient_op_iff.mpr hh

lemma IsLeftClassicalQuotient.op {h : R →ₙ+* Q} (hh : IsLeftClassicalQuotient h) :
    IsRightClassicalQuotient (NonUnitalRingHom.op h) := isRightClassicalQuotient_op_iff.mpr hh

end QuotientPredicates

section ConstructiveQuotient

section RightOreRel

variable {R : Type*} [NonUnitalRing R]

/-- The right Ore equivalence relation on pairs $(a, b) \in R \times R_{\mathrm{reg}}$:
$(a_1, b_1) \sim (a_2, b_2)$ iff there exist $u \in R$ and regular $s \in R$ with $b_1 u = b_2 s$
and $a_1 u = a_2 s$. -/
@[expose] def rightOreRel (p₁ p₂ : R × {b : R // IsRegular b}) : Prop :=
  ∃ (u : R) (s : {b : R // IsRegular b}),
    p₁.2.1 * u = p₂.2.1 * s.1 ∧ p₁.1 * u = p₂.1 * s.1

/-- Definitional unfolding of `NonUnitalRing.rightOreRel`. -/
lemma rightOreRel_def (p₁ p₂ : R × {b : R // IsRegular b}) :
    rightOreRel p₁ p₂ = ∃ (u : R) (s : {b : R // IsRegular b}),
      p₁.2.1 * u = p₂.2.1 * s.1 ∧ p₁.1 * u = p₂.1 * s.1 := rfl

/-- Characterization of `NonUnitalRing.rightOreRel`. -/
@[grind =]
lemma rightOreRel_iff {p₁ p₂ : R × {b : R // IsRegular b}} :
    rightOreRel p₁ p₂ ↔ ∃ (u : R) (s : {b : R // IsRegular b}),
      p₁.2.1 * u = p₂.2.1 * s.1 ∧ p₁.1 * u = p₂.1 * s.1 := Iff.rfl

end RightOreRel

/-- The setoid on $R \times R_{\mathrm{reg}}$ induced by `NonUnitalRing.rightOreRel` when $R$
satisfies `NonUnitalRing.SatisfiesRightOreRegular`. -/
def rightOreSetoid (R : Type*) [NonUnitalRing R] (hore : SatisfiesRightOreRegular R) :
    Setoid (R × {b : R // IsRegular b}) where
  r := rightOreRel
  iseqv :=
    ⟨fun p ↦ ⟨p.2.1, p.2, rfl, rfl⟩,
     by
       rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨u, s, hbu, hau⟩
       dsimp only at hbu hau
       obtain ⟨r₂, s₂, hs₂, hb₂⟩ := hore b₁.1 b₂.1 b₂.2
       obtain ⟨r₃, s₃, hs₃, hs⟩ := hore r₂ s.1 s.2
       have hur₃ : u * r₃ = s₂ * s₃ := b₁.2.left <| by
         dsimp only; rw [← mul_assoc, hbu, mul_assoc, hs, ← mul_assoc, hb₂, mul_assoc]
       refine ⟨r₂ * s₃, ⟨s₂ * s₃, hs₂.mul hs₃⟩, ?_, ?_⟩
       · dsimp only; rw [← mul_assoc, hb₂, mul_assoc]
       · dsimp only; rw [← hs, ← mul_assoc, ← hau, mul_assoc, hur₃],
     by
       rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨a₃, b₃⟩ ⟨u, s, hbu, hau⟩ ⟨u', s', hbu', hau'⟩
       dsimp only at hbu hau hbu' hau'
       obtain ⟨r', s'', hs'', hs⟩ := hore u' s.1 s.2
       refine ⟨u * r', ⟨s'.1 * s'', s'.2.mul hs''⟩, ?_, ?_⟩
       · dsimp only; rw [← mul_assoc, hbu, mul_assoc, hs, ← mul_assoc, hbu', mul_assoc]
       · dsimp only; rw [← mul_assoc, hau, mul_assoc, hs, ← mul_assoc, hau', mul_assoc]⟩

/-- Constructive classical right ring of fractions $Q_{\mathrm{cl}}(R_r)$ of a non-unital ring
$R$ equipped with a regular element and satisfying `NonUnitalRing.SatisfiesRightOreRegular`. -/
@[expose] def RightClassicalQuotient {R : Type*} [NonUnitalRing R] (_hreg : ∃ b : R, IsRegular b)
    (hore : SatisfiesRightOreRegular R) : Type _ :=
  Quotient (rightOreSetoid R hore)

section QuotAPI

variable {R : Type u} [NonUnitalRing R]

namespace RightClassicalQuotient

section Basics

variable {hreg : ∃ b : R, IsRegular b} {hore : SatisfiesRightOreRegular R}

/-- Form a right Ore fraction $a / b$ in `RightClassicalQuotient hreg hore`. -/
@[expose] def mk (a : R) (b : {x : R // IsRegular x}) : RightClassicalQuotient hreg hore :=
  Quotient.mk (rightOreSetoid R hore) (a, b)

lemma mk_def (a : R) (b : {x : R // IsRegular x}) :
    (mk a b : RightClassicalQuotient hreg hore) = Quotient.mk (rightOreSetoid R hore) (a, b) := rfl

@[elab_as_elim, cases_eliminator, induction_eliminator]
protected theorem ind {P : RightClassicalQuotient hreg hore → Prop}
    (h : ∀ (a : R) (b : {x : R // IsRegular x}), P (mk a b)) : ∀ q, P q :=
  Quotient.ind fun ⟨a, b⟩ ↦ h a b

theorem mk_eq_iff {a₁ a₂ : R} {b₁ b₂ : {x : R // IsRegular x}} :
    (mk a₁ b₁ : RightClassicalQuotient hreg hore) = mk a₂ b₂ ↔
      ∃ (u : R) (s : {x : R // IsRegular x}), b₁.1 * u = b₂.1 * s.1 ∧ a₁ * u = a₂ * s.1 :=
  Quotient.eq (r := rightOreSetoid R hore)

/-- Right-scaling invariance of fractions when the scaled denominator $b t$ remains regular. -/
theorem mk_mul_right (a : R) (b : {x : R // IsRegular x}) {t : R} (hbt : IsRegular (b.1 * t)) :
    (mk (a * t) ⟨b.1 * t, hbt⟩ : RightClassicalQuotient hreg hore) = mk a b :=
  (mk_eq_iff.mpr ⟨t * b.1, b, (mul_assoc _ _ _).symm, (mul_assoc _ _ _).symm⟩).symm

@[simp]
theorem mk_mul_regular_right (a : R) (b s : {x : R // IsRegular x}) :
    (mk (a * s.1) ⟨b.1 * s.1, b.2.mul s.2⟩ : RightClassicalQuotient hreg hore) = mk a b :=
  mk_mul_right a b (b.2.mul s.2)

private lemma mk_mul_right_of_eq (a : R) (b : {x : R // IsRegular x}) {t d : R}
    (htd : b.1 * t = d) (hd : IsRegular d) :
    (mk (a * t) ⟨d, hd⟩ : RightClassicalQuotient hreg hore) = mk a b := by
  have hsub : (⟨d, hd⟩ : {x : R // IsRegular x}) = ⟨b.1 * t, htd ▸ hd⟩ := Subtype.ext htd.symm
  rw [hsub]
  exact mk_mul_right a b (htd ▸ hd)

private noncomputable def baseReg (hreg : ∃ b : R, IsRegular b) : {x : R // IsRegular x} :=
  ⟨hreg.choose, hreg.choose_spec⟩

@[no_expose] noncomputable instance instZero : Zero (RightClassicalQuotient hreg hore) where
  zero := mk 0 (baseReg hreg)

noncomputable instance instInhabited : Inhabited (RightClassicalQuotient hreg hore) where
  default := 0

@[no_expose] noncomputable instance instOne : One (RightClassicalQuotient hreg hore) where
  one := mk (baseReg hreg).1 (baseReg hreg)

@[simp] theorem mk_zero (b : {x : R // IsRegular x}) :
    (mk 0 b : RightClassicalQuotient hreg hore) = 0 := by
  with_unfolding_all
    obtain ⟨u, s, hs, hbu⟩ := hore (baseReg hreg).1 b.1 b.2
    exact mk_eq_iff.mpr ⟨u, ⟨s, hs⟩, hbu, by simp⟩

@[simp] theorem mk_self (b : {x : R // IsRegular x}) :
    (mk b.1 b : RightClassicalQuotient hreg hore) = 1 := by
  with_unfolding_all
    obtain ⟨u, s, hs, hbu⟩ := hore (baseReg hreg).1 b.1 b.2
    exact mk_eq_iff.mpr ⟨u, ⟨s, hs⟩, hbu, hbu⟩

private def negAux : RightClassicalQuotient hreg hore → RightClassicalQuotient hreg hore :=
  Quotient.lift (fun p ↦ mk (-p.1) p.2) fun ⟨_, _⟩ ⟨_, _⟩ ⟨u, s, hbu, hau⟩ ↦
    Quotient.sound ⟨u, s, hbu, by rw [neg_mul, hau, neg_mul]⟩

@[no_expose] instance instNeg : Neg (RightClassicalQuotient hreg hore) where neg := negAux

@[simp] theorem neg_mk (a : R) (b : {x : R // IsRegular x}) :
    -(mk a b : RightClassicalQuotient hreg hore) = mk (-a) b := by with_unfolding_all rfl

private lemma mk_add_mk_congr {x₁ x₂ y₁ y₂ : R} {d₁ d₂ : {x : R // IsRegular x}}
    (hx : (mk x₁ d₁ : RightClassicalQuotient hreg hore) = mk x₂ d₂)
    (hy : (mk y₁ d₁ : RightClassicalQuotient hreg hore) = mk y₂ d₂) :
    (mk (x₁ + y₁) d₁ : RightClassicalQuotient hreg hore) = mk (x₂ + y₂) d₂ := by
  obtain ⟨u, s, hdu, hxu⟩ := mk_eq_iff.mp hx
  obtain ⟨u', s', hdu', hyu'⟩ := mk_eq_iff.mp hy
  obtain ⟨c, t, ht, hst⟩ := hore s'.1 s.1 s.2
  have huc : u * c = u' * t := d₁.2.left <| by
    dsimp only; rw [← mul_assoc, hdu, mul_assoc, hst, ← mul_assoc, ← hdu', mul_assoc]
  refine mk_eq_iff.mpr ⟨u * c, ⟨s'.1 * t, s'.2.mul ht⟩, ?_, ?_⟩
  · dsimp only; rw [← mul_assoc, hdu, mul_assoc, hst]
  · dsimp only
    rw [add_mul, ← mul_assoc x₁, hxu, mul_assoc x₂, hst, huc, ← mul_assoc y₁, hyu',
      mul_assoc, ← add_mul]

private noncomputable def addPair (p₁ p₂ : R × {x : R // IsRegular x}) :
    RightClassicalQuotient hreg hore :=
  let c := (hore p₁.2.1 p₂.2.1 p₂.2.2).choose
  let d := (hore p₁.2.1 p₂.2.1 p₂.2.2).choose_spec.choose
  let hd := (hore p₁.2.1 p₂.2.1 p₂.2.2).choose_spec.choose_spec.1
  mk (p₁.1 * d + p₂.1 * c) ⟨p₁.2.1 * d, p₁.2.2.mul hd⟩

private lemma addPair_eq_of_mul_eq (a₁ a₂ : R) (b₁ b₂ : {x : R // IsRegular x})
    {s₁ s₂ : R} (hs : b₁.1 * s₁ = b₂.1 * s₂) (hbs : IsRegular (b₁.1 * s₁)) :
    (addPair (a₁, b₁) (a₂, b₂) : RightClassicalQuotient hreg hore) =
      mk (a₁ * s₁ + a₂ * s₂) ⟨b₁.1 * s₁, hbs⟩ := by
  have hspec := (hore b₁.1 b₂.1 b₂.2).choose_spec.choose_spec
  set c := (hore b₁.1 b₂.1 b₂.2).choose
  set d := (hore b₁.1 b₂.1 b₂.2).choose_spec.choose
  refine mk_add_mk_congr ?_ ?_
  · rw [mk_mul_regular_right a₁ b₁ ⟨d, hspec.1⟩, mk_mul_right a₁ b₁ hbs]
  · exact (mk_mul_right_of_eq a₂ b₂ hspec.2 (b₁.2.mul hspec.1)).trans
      (mk_mul_right_of_eq a₂ b₂ hs.symm hbs).symm

private noncomputable def addAux :
    RightClassicalQuotient hreg hore → RightClassicalQuotient hreg hore →
      RightClassicalQuotient hreg hore :=
  Quotient.lift₂ addPair fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨a₁', b₁'⟩ ⟨a₂', b₂'⟩ h₁ h₂ ↦ by
    have h₁' : (mk a₁ b₁ : RightClassicalQuotient hreg hore) = mk a₁' b₁' := Quotient.sound h₁
    have h₂' : (mk a₂ b₂ : RightClassicalQuotient hreg hore) = mk a₂' b₂' := Quotient.sound h₂
    obtain ⟨c, d, hd, hbcd⟩ := hore b₁.1 b₂.1 b₂.2
    obtain ⟨c', d', hd', hbcd'⟩ := hore b₁'.1 b₂'.1 b₂'.2
    rw [addPair_eq_of_mul_eq a₁ a₂ b₁ b₂ hbcd.symm (b₁.2.mul hd),
      addPair_eq_of_mul_eq a₁' a₂' b₁' b₂' hbcd'.symm (b₁'.2.mul hd')]
    refine mk_add_mk_congr ?_ ?_
    · rw [mk_mul_regular_right a₁ b₁ ⟨d, hd⟩, mk_mul_regular_right a₁' b₁' ⟨d', hd'⟩, h₁']
    · exact (mk_mul_right_of_eq a₂ b₂ hbcd (b₁.2.mul hd)).trans
        (h₂'.trans (mk_mul_right_of_eq a₂' b₂' hbcd' (b₁'.2.mul hd')).symm)

@[no_expose] noncomputable instance instAdd : Add (RightClassicalQuotient hreg hore) where
  add := addAux

/-- Characterization of addition on `RightClassicalQuotient` with respect to any regular common
right multiple `b₁ * s₁ = b₂ * s₂`. -/
theorem mk_add_mk_of_mul_eq {a₁ a₂ : R} {b₁ b₂ : {x : R // IsRegular x}}
    {s₁ s₂ : R} (hs : b₁.1 * s₁ = b₂.1 * s₂) (hbs : IsRegular (b₁.1 * s₁)) :
    (mk a₁ b₁ : RightClassicalQuotient hreg hore) + mk a₂ b₂ =
      mk (a₁ * s₁ + a₂ * s₂) ⟨b₁.1 * s₁, hbs⟩ := by
  with_unfolding_all exact addPair_eq_of_mul_eq a₁ a₂ b₁ b₂ hs hbs

@[simp]
theorem mk_add_mk_same (a₁ a₂ : R) (b : {x : R // IsRegular x}) :
    (mk a₁ b : RightClassicalQuotient hreg hore) + mk a₂ b = mk (a₁ + a₂) b := by
  rw [mk_add_mk_of_mul_eq (s₁ := b.1) (s₂ := b.1) rfl (b.2.mul b.2), ← add_mul,
    mk_mul_regular_right (a₁ + a₂) b b]

private noncomputable def mulPair (p₁ p₂ : R × {x : R // IsRegular x}) :
    RightClassicalQuotient hreg hore :=
  let h := hore p₂.1 p₁.2.1 p₁.2.2
  mk (p₁.1 * h.choose) ⟨p₂.2.1 * h.choose_spec.choose, p₂.2.2.mul h.choose_spec.choose_spec.1⟩

private lemma mulPair_eq_of_mul_eq (a₁ a₂ : R) (b₁ b₂ : {x : R // IsRegular x})
    {c : R} {d : {x : R // IsRegular x}} (hcd : b₁.1 * c = a₂ * d.1) :
    (mulPair (a₁, b₁) (a₂, b₂) : RightClassicalQuotient hreg hore) =
      mk (a₁ * c) ⟨b₂.1 * d.1, b₂.2.mul d.2⟩ := by
  have hspec := (hore a₂ b₁.1 b₁.2).choose_spec.choose_spec
  set c₀ := (hore a₂ b₁.1 b₁.2).choose
  set d₀ := (hore a₂ b₁.1 b₁.2).choose_spec.choose
  obtain ⟨u, s, hs, hdu⟩ := hore d.1 d₀ hspec.1
  have hcu : c₀ * u = c * s := b₁.2.left <| by
    dsimp only; rw [← mul_assoc, hspec.2, mul_assoc, hdu, ← mul_assoc, ← hcd, mul_assoc]
  refine mk_eq_iff.mpr ⟨u, ⟨s, hs⟩, ?_, ?_⟩
  · dsimp only; rw [mul_assoc, hdu, mul_assoc]
  · dsimp only; rw [mul_assoc, hcu, mul_assoc]

private lemma mulPair_congr_right (a₁ : R) (b₁ : {x : R // IsRegular x})
    {a₂ a₂' : R} {b₂ b₂' : {x : R // IsRegular x}} (h₂ : rightOreRel (a₂, b₂) (a₂', b₂')) :
    (mulPair (a₁, b₁) (a₂, b₂) : RightClassicalQuotient hreg hore) =
      mulPair (a₁, b₁) (a₂', b₂') := by
  obtain ⟨u, s, hbu, hau⟩ := h₂; dsimp only at hbu hau
  obtain ⟨c, d, hd, hbc⟩ := hore a₂ b₁.1 b₁.2
  obtain ⟨c', d', hd', hbc'⟩ := hore a₂' b₁.1 b₁.2
  rw [mulPair_eq_of_mul_eq a₁ a₂ b₁ b₂ (d := ⟨d, hd⟩) hbc,
    mulPair_eq_of_mul_eq a₁ a₂' b₁ b₂' (d := ⟨d', hd'⟩) hbc']
  obtain ⟨v₁, t₁, ht₁, hdv₁⟩ := hore u d hd
  obtain ⟨v₂, t₂, ht₂, hsv₂⟩ := hore d' (s.1 * t₁) (s.2.mul ht₁)
  have hcv : c * (v₁ * v₂) = c' * t₂ := b₁.2.left <| by
    dsimp only
    rw [← mul_assoc, ← mul_assoc, hbc, mul_assoc a₂ d, hdv₁, ← mul_assoc a₂ u, hau,
      mul_assoc a₂' s.1, mul_assoc a₂' (s.1 * t₁), hsv₂, ← mul_assoc, ← hbc', mul_assoc]
  refine mk_eq_iff.mpr ⟨v₁ * v₂, ⟨t₂, ht₂⟩, ?_, ?_⟩
  · dsimp only; calc
      (b₂.1 * d) * (v₁ * v₂) = b₂.1 * ((d * v₁) * v₂) := by simp only [mul_assoc]
      _ = ((b₂.1 * u) * t₁) * v₂ := by rw [hdv₁]; simp only [mul_assoc]
      _ = b₂'.1 * ((s.1 * t₁) * v₂) := by rw [hbu]; simp only [mul_assoc]
      _ = (b₂'.1 * d') * t₂ := by rw [hsv₂, mul_assoc]
  · dsimp only; rw [mul_assoc, hcv, mul_assoc]

private lemma mulPair_congr_left {a₁ a₁' : R} {b₁ b₁' : {x : R // IsRegular x}}
    (h₁ : rightOreRel (a₁, b₁) (a₁', b₁')) (a₂ : R) (b₂ : {x : R // IsRegular x}) :
    (mulPair (a₁, b₁) (a₂, b₂) : RightClassicalQuotient hreg hore) =
      mulPair (a₁', b₁') (a₂, b₂) := by
  obtain ⟨u, s, hbu, hau⟩ := h₁; dsimp only at hbu hau
  obtain ⟨c', d', hd', hbc'⟩ := hore a₂ b₁'.1 b₁'.2
  obtain ⟨w, t, ht, hsw⟩ := hore c' s.1 s.2
  have hbc : b₁.1 * (u * w) = a₂ * (d' * t) := by
    rw [← mul_assoc, hbu, mul_assoc, hsw, ← mul_assoc, hbc', mul_assoc]
  rw [mulPair_eq_of_mul_eq a₁ a₂ b₁ b₂ (d := ⟨d' * t, hd'.mul ht⟩) hbc,
    mulPair_eq_of_mul_eq a₁' a₂ b₁' b₂ (d := ⟨d', hd'⟩) hbc']
  have haw : a₁ * (u * w) = (a₁' * c') * t := by rw [← mul_assoc, hau, mul_assoc, hsw, ← mul_assoc]
  have hsub : (⟨b₂.1 * (d' * t), b₂.2.mul (hd'.mul ht)⟩ : {x : R // IsRegular x}) =
      ⟨(b₂.1 * d') * t, (b₂.2.mul hd').mul ht⟩ := Subtype.ext (mul_assoc b₂.1 d' t).symm
  rw [haw, hsub]
  exact mk_mul_regular_right (a₁' * c') ⟨b₂.1 * d', b₂.2.mul hd'⟩ ⟨t, ht⟩

private noncomputable def mulAux :
    RightClassicalQuotient hreg hore → RightClassicalQuotient hreg hore →
      RightClassicalQuotient hreg hore :=
  Quotient.lift₂ mulPair fun _ p₂ p₁' _ h₁ h₂ ↦
    (mulPair_congr_left h₁ p₂.1 p₂.2).trans (mulPair_congr_right p₁'.1 p₁'.2 h₂)

@[no_expose] noncomputable instance instMul : Mul (RightClassicalQuotient hreg hore) where
  mul := mulAux

/-- Characterization of multiplication on `RightClassicalQuotient` with respect to any witness
`b₁ * c = a₂ * d` with `d` regular. -/
theorem mk_mul_mk_of_mul_eq {a₁ a₂ : R} {b₁ b₂ : {x : R // IsRegular x}}
    {c : R} {d : {x : R // IsRegular x}} (hcd : b₁.1 * c = a₂ * d.1) :
    (mk a₁ b₁ : RightClassicalQuotient hreg hore) * mk a₂ b₂ =
      mk (a₁ * c) ⟨b₂.1 * d.1, b₂.2.mul d.2⟩ := by
  with_unfolding_all exact mulPair_eq_of_mul_eq a₁ a₂ b₁ b₂ hcd

private lemma exists_common_denom₂ (q₁ q₂ : RightClassicalQuotient hreg hore) :
    ∃ (d : {x : R // IsRegular x}) (a₁ a₂ : R), q₁ = mk a₁ d ∧ q₂ = mk a₂ d := by
  induction q₁ with | _ x₁ b₁
  induction q₂ with | _ x₂ b₂
  obtain ⟨c, d, hd, hbcd⟩ := hore b₁.1 b₂.1 b₂.2
  exact ⟨⟨b₁.1 * d, b₁.2.mul hd⟩, x₁ * d, x₂ * c,
    (mk_mul_regular_right x₁ b₁ ⟨d, hd⟩).symm,
    (mk_mul_right_of_eq x₂ b₂ hbcd (b₁.2.mul hd)).symm⟩

private lemma exists_common_denom₃ (q₁ q₂ q₃ : RightClassicalQuotient hreg hore) :
    ∃ (d : {x : R // IsRegular x}) (a₁ a₂ a₃ : R),
      q₁ = mk a₁ d ∧ q₂ = mk a₂ d ∧ q₃ = mk a₃ d := by
  obtain ⟨d₁₂, a₁, a₂, hq₁, hq₂⟩ := exists_common_denom₂ q₁ q₂
  induction q₃ with | _ x₃ b₃
  obtain ⟨c, s, hs, hbc⟩ := hore d₁₂.1 b₃.1 b₃.2
  exact ⟨⟨d₁₂.1 * s, d₁₂.2.mul hs⟩, a₁ * s, a₂ * s, x₃ * c,
    by rw [hq₁, mk_mul_regular_right a₁ d₁₂ ⟨s, hs⟩],
    by rw [hq₂, mk_mul_regular_right a₂ d₁₂ ⟨s, hs⟩],
    (mk_mul_right_of_eq x₃ b₃ hbc (d₁₂.2.mul hs)).symm⟩

noncomputable instance instRing : Ring (RightClassicalQuotient hreg hore) where
  add_assoc q₁ q₂ q₃ := by
    obtain ⟨d, a₁, a₂, a₃, rfl, rfl, rfl⟩ := exists_common_denom₃ q₁ q₂ q₃; simp [add_assoc]
  zero_add q := by
    induction q with | _ a b
    rw [← mk_zero (hreg := hreg) (hore := hore) b, mk_add_mk_same, zero_add]
  add_zero q := by
    induction q with | _ a b
    rw [← mk_zero (hreg := hreg) (hore := hore) b, mk_add_mk_same, add_zero]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel q := by
    induction q with | _ a b
    rw [neg_mk, mk_add_mk_same, neg_add_cancel, mk_zero]
  add_comm q₁ q₂ := by
    obtain ⟨d, a₁, a₂, rfl, rfl⟩ := exists_common_denom₂ q₁ q₂; simp [add_comm]
  left_distrib q₁ q₂ q₃ := by
    induction q₁ with | _ a₁ b₁
    obtain ⟨d, y, z, rfl, rfl⟩ := exists_common_denom₂ q₂ q₃
    rw [mk_add_mk_same]
    obtain ⟨c₁, e₁, he₁, hbe₁⟩ := hore y b₁.1 b₁.2
    obtain ⟨c₂, e₂, he₂, hbe₂⟩ := hore z b₁.1 b₁.2
    obtain ⟨w, t, ht, het⟩ := hore e₁ e₂ he₂
    have he : IsRegular (e₂ * w) := het ▸ he₁.mul ht
    have hsum : b₁.1 * (c₁ * t + c₂ * w) = (y + z) * (e₂ * w) := by
      rw [mul_add, ← mul_assoc, hbe₁, mul_assoc, ← mul_assoc b₁.1 c₂ w, hbe₂, mul_assoc,
        ← het, ← add_mul]
    rw [mk_mul_mk_of_mul_eq (d := ⟨e₂ * w, he⟩) hsum,
      mk_mul_mk_of_mul_eq (d := ⟨e₁, he₁⟩) hbe₁, mk_mul_mk_of_mul_eq (d := ⟨e₂, he₂⟩) hbe₂]
    have h₁ : (mk (a₁ * c₁) ⟨d.1 * e₁, d.2.mul he₁⟩ : RightClassicalQuotient hreg hore) =
        mk (a₁ * (c₁ * t)) ⟨d.1 * (e₂ * w), d.2.mul he⟩ := by
      rw [← mul_assoc a₁ c₁ t]
      exact (mk_mul_right_of_eq (a₁ * c₁) ⟨d.1 * e₁, d.2.mul he₁⟩
        (by rw [mul_assoc, het]) (d.2.mul he)).symm
    have h₂ : (mk (a₁ * c₂) ⟨d.1 * e₂, d.2.mul he₂⟩ : RightClassicalQuotient hreg hore) =
        mk (a₁ * (c₂ * w)) ⟨d.1 * (e₂ * w), d.2.mul he⟩ := by
      rw [← mul_assoc a₁ c₂ w]
      exact (mk_mul_right_of_eq (a₁ * c₂) ⟨d.1 * e₂, d.2.mul he₂⟩
        (mul_assoc d.1 e₂ w) (d.2.mul he)).symm
    rw [h₁, h₂, mk_add_mk_same, ← mul_add]
  right_distrib q₁ q₂ q₃ := by
    obtain ⟨d, x, y, rfl, rfl⟩ := exists_common_denom₂ q₁ q₂
    induction q₃ with | _ a₃ b₃
    obtain ⟨c, e, he, hde⟩ := hore a₃ d.1 d.2
    rw [mk_add_mk_same, mk_mul_mk_of_mul_eq (d := ⟨e, he⟩) hde,
      mk_mul_mk_of_mul_eq (d := ⟨e, he⟩) hde, mk_mul_mk_of_mul_eq (d := ⟨e, he⟩) hde,
      mk_add_mk_same, add_mul]
  zero_mul q := by
    induction q with | _ a b
    obtain ⟨_, d, hd, hbc⟩ := hore a (baseReg hreg).1 (baseReg hreg).2
    nth_rw 1 [← mk_zero (hreg := hreg) (hore := hore) (baseReg hreg)]
    rw [mk_mul_mk_of_mul_eq (d := ⟨d, hd⟩) hbc, zero_mul, mk_zero]
  mul_zero q := by
    induction q with | _ a b
    nth_rw 1 [← mk_zero (hreg := hreg) (hore := hore) b]
    rw [mk_mul_mk_of_mul_eq (c := 0) (d := b) (by simp), mul_zero, mk_zero]
  mul_assoc q₁ q₂ q₃ := by
    induction q₁ with | _ a₁ b₁
    induction q₂ with | _ a₂ b₂
    induction q₃ with | _ a₃ b₃
    obtain ⟨c₂, d₂, hd₂, hb₁⟩ := hore a₂ b₁.1 b₁.2
    obtain ⟨c₃, d₃, hd₃, hb₂d₂⟩ := hore a₃ (b₂.1 * d₂) (b₂.2.mul hd₂)
    rw [mk_mul_mk_of_mul_eq (d := ⟨d₂, hd₂⟩) hb₁,
      mk_mul_mk_of_mul_eq (d := ⟨d₃, hd₃⟩) hb₂d₂,
      mk_mul_mk_of_mul_eq (d := ⟨d₃, hd₃⟩) (by rw [← mul_assoc, hb₂d₂])]
    have hxyz : b₁.1 * ((c₂ * c₃) * b₁.1) = (a₂ * (d₂ * c₃)) * b₁.1 := by
      rw [← mul_assoc, ← mul_assoc b₁.1 c₂ c₃, hb₁, mul_assoc a₂ d₂ c₃]
    rw [mk_mul_mk_of_mul_eq (d := b₁) hxyz,
      show a₁ * ((c₂ * c₃) * b₁.1) = ((a₁ * c₂) * c₃) * b₁.1 by simp only [mul_assoc]]
    exact (mk_mul_regular_right ((a₁ * c₂) * c₃) ⟨b₃.1 * d₃, b₃.2.mul hd₃⟩ b₁).symm
  one_mul q := by
    induction q with | _ a b
    obtain ⟨c, d, hd, hbc⟩ := hore a b.1 b.2
    rw [← mk_self (hreg := hreg) (hore := hore) b,
      mk_mul_mk_of_mul_eq (d := ⟨d, hd⟩) hbc, hbc]
    exact mk_mul_regular_right a b ⟨d, hd⟩
  mul_one q := by
    induction q with | _ a b
    rw [← mk_self (hreg := hreg) (hore := hore) b,
      mk_mul_mk_of_mul_eq (c := b.1) (d := b) rfl, mk_mul_regular_right]

lemma mk_sub_mk_same (a₁ a₂ : R) (b : {x : R // IsRegular x}) :
    (mk a₁ b : RightClassicalQuotient hreg hore) - mk a₂ b = mk (a₁ - a₂) b := by
  rw [sub_eq_add_neg, neg_mk, mk_add_mk_same, sub_eq_add_neg]

variable (hreg hore)

/-- The canonical injective non-unital ring homomorphism $R \to_{\mathrm{nu}} Q_{\mathrm{cl}}(R_r)$
sending $r \mapsto (r b_0) / b_0$ (independent of the regular element $b_0 \in R$). -/
noncomputable def ι : R →ₙ+* RightClassicalQuotient hreg hore where
  toFun r := mk (r * (baseReg hreg).1) (baseReg hreg)
  map_zero' := by simp
  map_add' r₁ r₂ := by rw [add_mul, mk_add_mk_same]
  map_mul' r₁ r₂ := by
    obtain ⟨c, d, hd, hbc⟩ := hore (r₂ * (baseReg hreg).1) (baseReg hreg).1 (baseReg hreg).2
    rw [mk_mul_mk_of_mul_eq (d := ⟨d, hd⟩) hbc, mul_assoc r₁ (baseReg hreg).1 c, hbc,
      ← mul_assoc r₁, ← mul_assoc]
    exact (mk_mul_regular_right ((r₁ * r₂) * (baseReg hreg).1) (baseReg hreg) ⟨d, hd⟩).symm

lemma ι_def :
    (ι hreg hore : R → RightClassicalQuotient hreg hore) =
      fun r ↦ mk (r * hreg.choose) ⟨hreg.choose, hreg.choose_spec⟩ := by
  with_unfolding_all rfl

variable {hreg hore}

/-- Any regular element $b \in R$ represents `ι hreg hore r` as `(r * b) / b`. -/
lemma ι_eq_mk (r : R) (b : {x : R // IsRegular x}) :
    ι hreg hore r = mk (r * b.1) b := by
  rw [ι_def]
  obtain ⟨u, s, hs, hbu⟩ := hore b.1 hreg.choose hreg.choose_spec
  exact mk_eq_iff.mpr ⟨u, ⟨s, hs⟩, hbu, by rw [mul_assoc, hbu, mul_assoc]⟩

@[simp]
theorem mk_mul_ι (a : R) (b : {x : R // IsRegular x}) :
    (mk a b : RightClassicalQuotient hreg hore) * ι hreg hore b.1 = ι hreg hore a := by
  rw [ι_eq_mk b.1 b, mk_mul_mk_of_mul_eq (c := b.1 * b.1) (d := b) (mul_assoc _ _ _).symm,
    ← mul_assoc a b.1 b.1, mk_mul_regular_right (a * b.1) b b, ι_eq_mk a b]

/-- Every regular element $b \in R$ maps to a unit under `RightClassicalQuotient.ι`. -/
theorem isUnit_ι {b : R} (hb : IsRegular b) : IsUnit (ι hreg hore b) := by
  let b' : {x : R // IsRegular x} := ⟨b, hb⟩
  let bb : {x : R // IsRegular x} := ⟨b * b, hb.mul hb⟩
  refine ⟨⟨ι hreg hore b, mk b bb, ?_, ?_⟩, rfl⟩
  · rw [ι_eq_mk b b', mk_mul_mk_of_mul_eq (a₁ := b * b) (a₂ := b)
      (b₁ := b') (b₂ := bb) (c := b) (d := b') rfl]
    have hsub : (⟨bb.1 * b'.1, bb.2.mul b'.2⟩ : {x : R // IsRegular x}) =
        ⟨b'.1 * b'.1 * b'.1, (hb.mul hb).mul hb⟩ := Subtype.ext rfl
    rw [hsub]
    exact mk_self ⟨b'.1 * b'.1 * b'.1, (hb.mul hb).mul hb⟩
  · change (mk b bb : RightClassicalQuotient hreg hore) * ι hreg hore b = 1
    rw [ι_eq_mk b b', mk_mul_mk_of_mul_eq (a₁ := b) (a₂ := b * b)
      (b₁ := bb) (b₂ := b') (c := b) (d := b') rfl]
    exact mk_self bb

/-- The canonical map `RightClassicalQuotient.ι : R →ₙ+* RightClassicalQuotient hreg hore` is
injective. -/
theorem ι_injective : Function.Injective (ι hreg hore) := by
  intro r₁ r₂ hr
  rw [ι_def] at hr
  obtain ⟨u, s, hbu, hru⟩ := mk_eq_iff.mp hr
  have hus : u = s.1 := hreg.choose_spec.left hbu
  rw [hus, mul_assoc, mul_assoc] at hru
  exact (hreg.choose_spec.mul s.2).right hru

/-- The constructive quotient `RightClassicalQuotient.ι hreg hore` satisfies
`NonUnitalRing.IsRightClassicalQuotient`. -/
theorem isRightClassicalQuotient : IsRightClassicalQuotient (ι hreg hore) :=
  ⟨ι_injective, fun _ hb ↦ isUnit_ι hb, fun q ↦ by
    induction q with | _ a b
    exact ⟨a, b.1, b.2, mk_mul_ι a b⟩⟩

/-- Expressing a fraction $a / b$ as $\iota(a) \iota(b)^{-1}$. -/
theorem mk_eq_ι_mul_inv (a : R) (b : {x : R // IsRegular x}) :
    (mk a b : RightClassicalQuotient hreg hore) =
      ι hreg hore a * ↑(isRightClassicalQuotient.unit b.1 b.2)⁻¹ := by
  have hb := isRightClassicalQuotient (hreg := hreg) (hore := hore)
  rw [← mk_mul_ι a b, mul_assoc, ← hb.coe_unit b.1 b.2, Units.mul_inv, mul_one]

end Basics

end RightClassicalQuotient

/-- Any ring having a right classical ring of fractions satisfies
`NonUnitalRing.SatisfiesRightOreRegular`. -/
theorem IsRightClassicalQuotient.satisfiesRightOreRegular {Q : Type*} [Ring Q] {h : R →ₙ+* Q}
    (hh : IsRightClassicalQuotient h) : SatisfiesRightOreRegular R := by
  intro a b hb
  obtain ⟨c, d, hd, hcd⟩ := hh.exists_mul_eq (↑(hh.unit b hb)⁻¹ * h a)
  refine ⟨c, d, hd, hh.injective ?_⟩
  rw [map_mul, map_mul, ← hcd, ← hh.coe_unit b hb, ← mul_assoc, ← mul_assoc,
    Units.mul_inv, one_mul]

/-- Any ring having a left classical ring of fractions satisfies
`NonUnitalRing.SatisfiesLeftOreRegular`. -/
theorem IsLeftClassicalQuotient.satisfiesLeftOreRegular {Q : Type*} [Ring Q] {h : R →ₙ+* Q}
    (hh : IsLeftClassicalQuotient h) : SatisfiesLeftOreRegular R :=
  satisfiesRightOreRegular_mulOpposite_iff.mp hh.op.satisfiesRightOreRegular

end QuotAPI

/-- Existence characterization for classical right rings of fractions of a non-unital associative
ring: $R$ admits a classical right ring of fractions iff $R$ has a regular element and satisfies
`NonUnitalRing.SatisfiesRightOreRegular`. -/
theorem exists_isRightClassicalQuotient_iff (R : Type u) [NonUnitalRing R] :
    (∃ (Q : Type u) (_ : Ring Q) (h : R →ₙ+* Q), IsRightClassicalQuotient h) ↔
      (∃ b : R, IsRegular b) ∧ SatisfiesRightOreRegular R :=
  ⟨fun ⟨_, _, _, hh⟩ ↦ ⟨hh.exists_isRegular, hh.satisfiesRightOreRegular⟩,
    fun ⟨hreg, hore⟩ ↦
      ⟨RightClassicalQuotient hreg hore, inferInstance, RightClassicalQuotient.ι hreg hore,
        RightClassicalQuotient.isRightClassicalQuotient⟩⟩

end ConstructiveQuotient

section UniversalAndCompatibility

variable {R Q Q₁ Q₂ T : Type*} [NonUnitalRing R] [Ring Q] [Ring Q₁] [Ring Q₂] [Ring T]

namespace IsRightClassicalQuotient

/-- Uniqueness of unital ring homomorphisms out of a right classical quotient ring $Q$
determined by their restriction along $h : R \to_{\mathrm{nu}} Q$. -/
theorem ringHom_ext {h : R →ₙ+* Q} (hh : IsRightClassicalQuotient h) {f g : Q →+* T}
    (hfg : ∀ r : R, f (h r) = g (h r)) : f = g := by
  ext q
  obtain ⟨a, b, hb, hab⟩ := hh.exists_mul_eq q
  refine ((hh.isUnit b hb).map f).mul_right_cancel ?_
  calc
    f q * f (h b) = f (h a) := by rw [← map_mul, hab]
    _ = g (q * h b) := by rw [hfg a, hab]
    _ = g q * f (h b) := by rw [map_mul, hfg b]

private noncomputable def toFun {h₁ : R →ₙ+* Q₁} {h₂ : R →ₙ+* Q₂}
    (hh₁ : IsRightClassicalQuotient h₁) (hh₂ : IsRightClassicalQuotient h₂) (q : Q₁) : Q₂ :=
  let a := (hh₁.exists_mul_eq q).choose
  let b := (hh₁.exists_mul_eq q).choose_spec.choose
  let hb := (hh₁.exists_mul_eq q).choose_spec.choose_spec.1
  h₂ a * ↑(hh₂.unit b hb)⁻¹

private lemma toFun_eq_of_mul_eq {h₁ : R →ₙ+* Q₁} {h₂ : R →ₙ+* Q₂}
    (hh₁ : IsRightClassicalQuotient h₁) (hh₂ : IsRightClassicalQuotient h₂)
    {q : Q₁} {a b : R} (hb : IsRegular b) (hab : q * h₁ b = h₁ a) :
    toFun hh₁ hh₂ q = h₂ a * ↑(hh₂.unit b hb)⁻¹ := by
  dsimp only [toFun]
  set a' := (hh₁.exists_mul_eq q).choose
  set b' := (hh₁.exists_mul_eq q).choose_spec.choose
  have hspec := (hh₁.exists_mul_eq q).choose_spec.choose_spec
  set hb' : IsRegular b' := hspec.1
  obtain ⟨c, d, hd, hbc⟩ := hh₁.satisfiesRightOreRegular b b' hb'
  have hac : a' * c = a * d := hh₁.injective <| by
    rw [map_mul, ← hspec.2, mul_assoc, ← map_mul, hbc, map_mul, ← mul_assoc, hab, ← map_mul]
  have hmul : (h₂ a' * ↑(hh₂.unit b' hb')⁻¹) * h₂ b = h₂ a := by
    refine (hh₂.isUnit d hd).mul_right_cancel ?_
    calc
      ((h₂ a' * ↑(hh₂.unit b' hb')⁻¹) * h₂ b) * h₂ d
        = h₂ a' * (↑(hh₂.unit b' hb')⁻¹ * (h₂ b' * h₂ c)) := by
            rw [mul_assoc _ (h₂ b), mul_assoc (h₂ a'), ← map_mul h₂ b d, ← hbc, map_mul]
      _ = h₂ (a' * c) := by
            rw [← mul_assoc _ (h₂ b') (h₂ c), ← hh₂.coe_unit b' hb',
              Units.inv_mul, one_mul, map_mul]
      _ = h₂ a * h₂ d := by rw [hac, map_mul]
  rw [← hmul, mul_assoc, ← hh₂.coe_unit b hb, Units.mul_inv, mul_one]

private lemma toFun_mul_eq_of_mul_eq {h₁ : R →ₙ+* Q₁} {h₂ : R →ₙ+* Q₂}
    (hh₁ : IsRightClassicalQuotient h₁) (hh₂ : IsRightClassicalQuotient h₂)
    {q : Q₁} {a b : R} (hb : IsRegular b) (hab : q * h₁ b = h₁ a) :
    toFun hh₁ hh₂ q * h₂ b = h₂ a := by
  rw [toFun_eq_of_mul_eq hh₁ hh₂ hb hab, mul_assoc, ← hh₂.coe_unit b hb, Units.inv_mul, mul_one]

/-- Canonical ring homomorphism $Q_1 \to+* Q_2$ between two right classical quotient rings of $R$,
compatible with $h_1$ and $h_2$. -/
noncomputable def toRingHom {h₁ : R →ₙ+* Q₁} {h₂ : R →ₙ+* Q₂}
    (hh₁ : IsRightClassicalQuotient h₁) (hh₂ : IsRightClassicalQuotient h₂) : Q₁ →+* Q₂ where
  toFun := toFun hh₁ hh₂
  map_one' := by
    obtain ⟨b, hb⟩ := hh₁.exists_isRegular
    refine (hh₂.isUnit b hb).mul_right_cancel ?_
    rw [toFun_mul_eq_of_mul_eq hh₁ hh₂ hb (one_mul _), one_mul]
  map_mul' q₁ q₂ := by
    obtain ⟨a₁, b₁, hb₁, hq₁⟩ := hh₁.exists_mul_eq q₁
    obtain ⟨a₂, b₂, hb₂, hq₂⟩ := hh₁.exists_mul_eq q₂
    obtain ⟨c, d, hd, hbc⟩ := hh₁.satisfiesRightOreRegular a₂ b₁ hb₁
    have hprod : (q₁ * q₂) * h₁ (b₂ * d) = h₁ (a₁ * c) := by
      rw [map_mul h₁ b₂ d, ← mul_assoc, mul_assoc q₁ q₂, hq₂, mul_assoc, ← map_mul, ← hbc,
        map_mul, ← mul_assoc, hq₁, map_mul]
    refine (hh₂.isUnit (b₂ * d) (hb₂.mul hd)).mul_right_cancel ?_
    rw [toFun_mul_eq_of_mul_eq hh₁ hh₂ (hb₂.mul hd) hprod, map_mul,
      ← toFun_mul_eq_of_mul_eq hh₁ hh₂ hb₁ hq₁, mul_assoc, ← map_mul, hbc, map_mul,
      ← toFun_mul_eq_of_mul_eq hh₁ hh₂ hb₂ hq₂, map_mul]
    simp only [mul_assoc]
  map_zero' := by
    obtain ⟨b, hb⟩ := hh₁.exists_isRegular
    refine (hh₂.isUnit b hb).mul_right_cancel ?_
    rw [toFun_mul_eq_of_mul_eq hh₁ hh₂ hb (by rw [zero_mul, map_zero]), zero_mul, map_zero]
  map_add' q₁ q₂ := by
    obtain ⟨a₁, b₁, hb₁, hq₁⟩ := hh₁.exists_mul_eq q₁
    obtain ⟨a₂, b₂, hb₂, hq₂⟩ := hh₁.exists_mul_eq q₂
    obtain ⟨c, d, hd, hbc⟩ := hh₁.satisfiesRightOreRegular b₁ b₂ hb₂
    have hsum : (q₁ + q₂) * h₁ (b₁ * d) = h₁ (a₁ * d + a₂ * c) := by
      rw [add_mul, map_mul h₁ b₁ d, ← mul_assoc, hq₁, ← map_mul h₁ b₁ d, ← hbc,
        map_mul h₁ b₂ c, ← mul_assoc, hq₂, map_add, map_mul, map_mul]
    refine (hh₂.isUnit (b₁ * d) (hb₁.mul hd)).mul_right_cancel ?_
    rw [toFun_mul_eq_of_mul_eq hh₁ hh₂ (hb₁.mul hd) hsum, map_add, map_mul, map_mul,
      ← toFun_mul_eq_of_mul_eq hh₁ hh₂ hb₁ hq₁, ← toFun_mul_eq_of_mul_eq hh₁ hh₂ hb₂ hq₂,
      add_mul, map_mul, mul_assoc, mul_assoc, ← map_mul h₂ b₂ c, hbc, map_mul]

@[simp] theorem toRingHom_map {h₁ : R →ₙ+* Q₁} {h₂ : R →ₙ+* Q₂}
    (hh₁ : IsRightClassicalQuotient h₁) (hh₂ : IsRightClassicalQuotient h₂) (r : R) :
    hh₁.toRingHom hh₂ (h₁ r) = h₂ r := by
  obtain ⟨b, hb⟩ := hh₁.exists_isRegular
  refine (hh₂.isUnit b hb).mul_right_cancel ?_
  have hmul : (hh₁.toRingHom hh₂) (h₁ r) * h₂ b = h₂ (r * b) := by
    with_unfolding_all exact toFun_mul_eq_of_mul_eq hh₁ hh₂ hb (map_mul h₁ r b).symm
  rw [hmul, map_mul]

theorem toRingHom_eq_of_mul_eq {h₁ : R →ₙ+* Q₁} {h₂ : R →ₙ+* Q₂}
    (hh₁ : IsRightClassicalQuotient h₁) (hh₂ : IsRightClassicalQuotient h₂)
    {q : Q₁} {a b : R} (hb : IsRegular b) (hab : q * h₁ b = h₁ a) :
    hh₁.toRingHom hh₂ q = h₂ a * ↑(hh₂.unit b hb)⁻¹ := by
  with_unfolding_all exact toFun_eq_of_mul_eq hh₁ hh₂ hb hab

/-- Universal ring isomorphism $Q_1 \simeq+* Q_2$ over $R$ between any two right classical
quotient rings of $R$. -/
@[expose] noncomputable def ringEquiv {h₁ : R →ₙ+* Q₁} {h₂ : R →ₙ+* Q₂}
    (hh₁ : IsRightClassicalQuotient h₁) (hh₂ : IsRightClassicalQuotient h₂) : Q₁ ≃+* Q₂ :=
  RingEquiv.ofRingHom (hh₁.toRingHom hh₂) (hh₂.toRingHom hh₁)
    (hh₂.ringHom_ext fun r ↦ by simp) (hh₁.ringHom_ext fun r ↦ by simp)

lemma ringEquiv_def {h₁ : R →ₙ+* Q₁} {h₂ : R →ₙ+* Q₂}
    (hh₁ : IsRightClassicalQuotient h₁) (hh₂ : IsRightClassicalQuotient h₂) :
    (hh₁.ringEquiv hh₂ : Q₁ →+* Q₂) = hh₁.toRingHom hh₂ := rfl

lemma toRingHom_ringEquiv {h₁ : R →ₙ+* Q₁} {h₂ : R →ₙ+* Q₂}
    (hh₁ : IsRightClassicalQuotient h₁) (hh₂ : IsRightClassicalQuotient h₂) :
    (hh₁.ringEquiv hh₂).toRingHom = hh₁.toRingHom hh₂ := rfl

lemma ringEquiv_apply {h₁ : R →ₙ+* Q₁} {h₂ : R →ₙ+* Q₂}
    (hh₁ : IsRightClassicalQuotient h₁) (hh₂ : IsRightClassicalQuotient h₂) (q : Q₁) :
    hh₁.ringEquiv hh₂ q = hh₁.toRingHom hh₂ q := rfl

@[simp, grind =] theorem ringEquiv_map {h₁ : R →ₙ+* Q₁} {h₂ : R →ₙ+* Q₂}
    (hh₁ : IsRightClassicalQuotient h₁) (hh₂ : IsRightClassicalQuotient h₂) (r : R) :
    hh₁.ringEquiv hh₂ (h₁ r) = h₂ r := hh₁.toRingHom_map hh₂ r

lemma ringEquiv_symm_apply {h₁ : R →ₙ+* Q₁} {h₂ : R →ₙ+* Q₂}
    (hh₁ : IsRightClassicalQuotient h₁) (hh₂ : IsRightClassicalQuotient h₂) (q : Q₂) :
    (hh₁.ringEquiv hh₂).symm q = hh₂.toRingHom hh₁ q := rfl

@[simp, grind =] theorem ringEquiv_symm_map {h₁ : R →ₙ+* Q₁} {h₂ : R →ₙ+* Q₂}
    (hh₁ : IsRightClassicalQuotient h₁) (hh₂ : IsRightClassicalQuotient h₂) (r : R) :
    (hh₁.ringEquiv hh₂).symm (h₂ r) = h₁ r := hh₂.toRingHom_map hh₁ r

theorem ringEquiv_eq_of_mul_eq {h₁ : R →ₙ+* Q₁} {h₂ : R →ₙ+* Q₂}
    (hh₁ : IsRightClassicalQuotient h₁) (hh₂ : IsRightClassicalQuotient h₂)
    {q : Q₁} {a b : R} (hb : IsRegular b) (hab : q * h₁ b = h₁ a) :
    hh₁.ringEquiv hh₂ q = h₂ a * ↑(hh₂.unit b hb)⁻¹ := hh₁.toRingHom_eq_of_mul_eq hh₂ hb hab

end IsRightClassicalQuotient

namespace IsLeftClassicalQuotient

/-- Uniqueness of unital ring homomorphisms out of a left classical quotient ring $Q$
determined by their restriction along $h : R \to_{\mathrm{nu}} Q$. -/
theorem ringHom_ext {h : R →ₙ+* Q} (hh : IsLeftClassicalQuotient h) {f g : Q →+* T}
    (hfg : ∀ r : R, f (h r) = g (h r)) : f = g :=
  RingHom.op.injective <| hh.op.ringHom_ext (f := RingHom.op f) (g := RingHom.op g) fun r ↦
    MulOpposite.unop_injective (by simpa using hfg r.unop)

/-- Canonical ring homomorphism $Q_1 \to+* Q_2$ between two left classical quotient rings of $R$. -/
@[expose] noncomputable def toRingHom {h₁ : R →ₙ+* Q₁} {h₂ : R →ₙ+* Q₂}
    (hh₁ : IsLeftClassicalQuotient h₁) (hh₂ : IsLeftClassicalQuotient h₂) : Q₁ →+* Q₂ :=
  RingHom.unop (hh₁.op.toRingHom hh₂.op)

lemma toRingHom_def {h₁ : R →ₙ+* Q₁} {h₂ : R →ₙ+* Q₂}
    (hh₁ : IsLeftClassicalQuotient h₁) (hh₂ : IsLeftClassicalQuotient h₂) :
    hh₁.toRingHom hh₂ = RingHom.unop (hh₁.op.toRingHom hh₂.op) := rfl

@[simp] theorem toRingHom_map {h₁ : R →ₙ+* Q₁} {h₂ : R →ₙ+* Q₂}
    (hh₁ : IsLeftClassicalQuotient h₁) (hh₂ : IsLeftClassicalQuotient h₂) (r : R) :
    hh₁.toRingHom hh₂ (h₁ r) = h₂ r := by
  change ((hh₁.op.toRingHom hh₂.op) (NonUnitalRingHom.op h₁ (MulOpposite.op r))).unop = h₂ r
  rw [hh₁.op.toRingHom_map hh₂.op]; rfl

/-- Characterization of `IsLeftClassicalQuotient.toRingHom` on fractions $h_1(b) q = h_1(a)$. -/
theorem toRingHom_eq_of_mul_eq {h₁ : R →ₙ+* Q₁} {h₂ : R →ₙ+* Q₂}
    (hh₁ : IsLeftClassicalQuotient h₁) (hh₂ : IsLeftClassicalQuotient h₂)
    {q : Q₁} {a b : R} (hb : IsRegular b) (hab : h₁ b * q = h₁ a) :
    hh₁.toRingHom hh₂ q = ↑(hh₂.unit b hb)⁻¹ * h₂ a := by
  refine (hh₂.isUnit b hb).mul_left_cancel ?_
  have hop : MulOpposite.op q * NonUnitalRingHom.op h₁ (MulOpposite.op b) =
      NonUnitalRingHom.op h₁ (MulOpposite.op a) := MulOpposite.unop_injective (by simpa using hab)
  have hres := congr_arg MulOpposite.unop
    (hh₁.op.toRingHom_eq_of_mul_eq hh₂.op (isRegular_op.mpr hb) hop)
  have hu := congr_arg MulOpposite.unop
    (hh₂.op.unit (MulOpposite.op b) (isRegular_op.mpr hb)).inv_mul
  simp only [IsRightClassicalQuotient.coe_unit, MulOpposite.unop_mul, MulOpposite.unop_one] at hu
  change h₂ b * ((((hh₂.op.unit (MulOpposite.op b)
    (isRegular_op.mpr hb))⁻¹ : Q₂ᵐᵒᵖˣ) : Q₂ᵐᵒᵖ).unop) = 1 at hu
  rw [show hh₁.toRingHom hh₂ q = (((hh₂.op.unit (MulOpposite.op b)
    (isRegular_op.mpr hb))⁻¹ : Q₂ᵐᵒᵖˣ) : Q₂ᵐᵒᵖ).unop * h₂ a by simpa [toRingHom] using hres,
    ← mul_assoc, hu, one_mul, ← mul_assoc, ← hh₂.coe_unit b hb, Units.mul_inv, one_mul]

/-- Universal ring isomorphism $Q_1 \simeq+* Q_2$ over $R$ between any two left classical
quotient rings of $R$. -/
@[expose] noncomputable def ringEquiv {h₁ : R →ₙ+* Q₁} {h₂ : R →ₙ+* Q₂}
    (hh₁ : IsLeftClassicalQuotient h₁) (hh₂ : IsLeftClassicalQuotient h₂) : Q₁ ≃+* Q₂ :=
  RingEquiv.ofRingHom (hh₁.toRingHom hh₂) (hh₂.toRingHom hh₁)
    (hh₂.ringHom_ext fun r ↦ by simp) (hh₁.ringHom_ext fun r ↦ by simp)

lemma ringEquiv_def {h₁ : R →ₙ+* Q₁} {h₂ : R →ₙ+* Q₂}
    (hh₁ : IsLeftClassicalQuotient h₁) (hh₂ : IsLeftClassicalQuotient h₂) :
    (hh₁.ringEquiv hh₂ : Q₁ →+* Q₂) = hh₁.toRingHom hh₂ := rfl

lemma ringEquiv_apply {h₁ : R →ₙ+* Q₁} {h₂ : R →ₙ+* Q₂}
    (hh₁ : IsLeftClassicalQuotient h₁) (hh₂ : IsLeftClassicalQuotient h₂) (q : Q₁) :
    hh₁.ringEquiv hh₂ q = hh₁.toRingHom hh₂ q := rfl

@[simp, grind =] theorem ringEquiv_map {h₁ : R →ₙ+* Q₁} {h₂ : R →ₙ+* Q₂}
    (hh₁ : IsLeftClassicalQuotient h₁) (hh₂ : IsLeftClassicalQuotient h₂) (r : R) :
    hh₁.ringEquiv hh₂ (h₁ r) = h₂ r := hh₁.toRingHom_map hh₂ r

lemma ringEquiv_symm_apply {h₁ : R →ₙ+* Q₁} {h₂ : R →ₙ+* Q₂}
    (hh₁ : IsLeftClassicalQuotient h₁) (hh₂ : IsLeftClassicalQuotient h₂) (q : Q₂) :
    (hh₁.ringEquiv hh₂).symm q = hh₂.toRingHom hh₁ q := rfl

@[simp, grind =] theorem ringEquiv_symm_map {h₁ : R →ₙ+* Q₁} {h₂ : R →ₙ+* Q₂}
    (hh₁ : IsLeftClassicalQuotient h₁) (hh₂ : IsLeftClassicalQuotient h₂) (r : R) :
    (hh₁.ringEquiv hh₂).symm (h₂ r) = h₁ r := hh₂.toRingHom_map hh₁ r

end IsLeftClassicalQuotient

/-- Any right classical quotient ring $h : R \to_{\mathrm{nu}} Q$ over a ring $R$ satisfying
`NonUnitalRing.SatisfiesLeftOreRegular` is simultaneously a left classical quotient ring. -/
theorem isLeftClassicalQuotient_of_isRightClassicalQuotient {h : R →ₙ+* Q}
    (hh : IsRightClassicalQuotient h) (hore : SatisfiesLeftOreRegular R) :
    IsLeftClassicalQuotient h := by
  refine ⟨hh.injective, hh.isUnit, fun q ↦ ?_⟩
  obtain ⟨a₁, b₁, hb₁, hq⟩ := hh.exists_mul_eq q
  obtain ⟨c, d, hd, hcd⟩ := hore a₁ b₁ hb₁
  refine ⟨c, d, hd, (hh.isUnit b₁ hb₁).mul_right_cancel ?_⟩
  rw [mul_assoc, hq, ← map_mul, ← hcd, map_mul]

/-- Any left classical quotient ring $h : R \to_{\mathrm{nu}} Q$ over a ring $R$ satisfying
`NonUnitalRing.SatisfiesRightOreRegular` is simultaneously a right classical quotient ring. -/
theorem isRightClassicalQuotient_of_isLeftClassicalQuotient {h : R →ₙ+* Q}
    (hh : IsLeftClassicalQuotient h) (hore : SatisfiesRightOreRegular R) :
    IsRightClassicalQuotient h :=
  isLeftClassicalQuotient_op_iff.mp <|
    isLeftClassicalQuotient_of_isRightClassicalQuotient hh.op
      (satisfiesLeftOreRegular_mulOpposite_iff.mpr hore)

/-- Whenever a non-unital ring $R$ admits both a right classical quotient ring $Q_1$ and a left
classical quotient ring $Q_2$, they are canonically ring-isomorphic over $R$. -/
noncomputable def IsRightClassicalQuotient.ringEquivOfLeft {h₁ : R →ₙ+* Q₁} {h₂ : R →ₙ+* Q₂}
    (hh₁ : IsRightClassicalQuotient h₁) (hh₂ : IsLeftClassicalQuotient h₂) : Q₁ ≃+* Q₂ :=
  hh₁.ringEquiv
    (isRightClassicalQuotient_of_isLeftClassicalQuotient hh₂ hh₁.satisfiesRightOreRegular)

@[simp, grind =]
theorem IsRightClassicalQuotient.ringEquivOfLeft_map {h₁ : R →ₙ+* Q₁} {h₂ : R →ₙ+* Q₂}
    (hh₁ : IsRightClassicalQuotient h₁) (hh₂ : IsLeftClassicalQuotient h₂) (r : R) :
    hh₁.ringEquivOfLeft hh₂ (h₁ r) = h₂ r := IsRightClassicalQuotient.ringEquiv_map hh₁ _ r

@[simp, grind =]
theorem IsRightClassicalQuotient.ringEquivOfLeft_symm_map {h₁ : R →ₙ+* Q₁} {h₂ : R →ₙ+* Q₂}
    (hh₁ : IsRightClassicalQuotient h₁) (hh₂ : IsLeftClassicalQuotient h₂) (r : R) :
    (hh₁.ringEquivOfLeft hh₂).symm (h₂ r) = h₁ r :=
  IsRightClassicalQuotient.ringEquiv_symm_map hh₁ _ r

/-- Permanence of the center under right classical quotient rings: central elements of $R$ map into
`Subring.center Q`. -/
theorem IsRightClassicalQuotient.mem_center_of_mem_center {h : R →ₙ+* Q}
    (hh : IsRightClassicalQuotient h) {c : R} (hc : c ∈ NonUnitalSubring.center R) :
    h c ∈ Subring.center Q := by
  rw [Subring.mem_center_iff]
  rw [NonUnitalSubring.mem_center_iff] at hc
  intro q
  obtain ⟨a, b, hb, hq⟩ := hh.exists_mul_eq q
  refine (hh.isUnit b hb).mul_right_cancel ?_
  calc
    (q * h c) * h b = q * h (c * b) := by rw [mul_assoc, map_mul]
    _ = (q * h b) * h c := by rw [← hc b, map_mul, mul_assoc]
    _ = h (a * c) := by rw [hq, map_mul]
    _ = h c * (q * h b) := by rw [hc a, map_mul, hq]
    _ = (h c * q) * h b := (mul_assoc _ _ _).symm

/-- An element $c \in R$ lies in `NonUnitalSubring.center R` if and only if $h(c)$ lies in
`Subring.center Q` for any right classical quotient ring $h : R \to_{\mathrm{nu}} Q$. -/
theorem IsRightClassicalQuotient.map_mem_center_iff {h : R →ₙ+* Q}
    (hh : IsRightClassicalQuotient h) {c : R} :
    h c ∈ Subring.center Q ↔ c ∈ NonUnitalSubring.center R :=
  ⟨fun hhc ↦ NonUnitalSubring.mem_center_iff.mpr fun g ↦ hh.injective (by
    rw [map_mul, map_mul, Subring.mem_center_iff.mp hhc (h g)]), hh.mem_center_of_mem_center⟩

/-- If a regular element $b \in R$ is central, then the inverse of its image unit in a right
classical quotient ring is also central. -/
theorem IsRightClassicalQuotient.unit_inv_mem_center {h : R →ₙ+* Q}
    (hh : IsRightClassicalQuotient h) {b : R} (hb : IsRegular b)
    (hbc : b ∈ NonUnitalSubring.center R) : ((hh.unit b hb)⁻¹ : Qˣ).1 ∈ Subring.center Q := by
  rw [← SetLike.mem_coe, Subring.coe_center]
  refine Set.units_inv_mem_center ?_
  rw [hh.coe_unit b hb, ← Subring.coe_center]
  exact hh.mem_center_of_mem_center hbc

/-- Permanence of the center under left classical quotient rings: central elements of $R$ map into
`Subring.center Q`. -/
theorem IsLeftClassicalQuotient.mem_center_of_mem_center {h : R →ₙ+* Q}
    (hh : IsLeftClassicalQuotient h) {c : R} (hc : c ∈ NonUnitalSubring.center R) :
    h c ∈ Subring.center Q := by
  have hop := hh.op.mem_center_of_mem_center (c := MulOpposite.op c) <| by
    rw [NonUnitalSubring.mem_center_iff] at hc ⊢
    exact fun g ↦ MulOpposite.unop_injective (by simpa using (hc g.unop).symm)
  rw [Subring.mem_center_iff] at hop ⊢
  intro q
  have hq := hop (MulOpposite.op q)
  change MulOpposite.op q * MulOpposite.op (h c) = MulOpposite.op (h c) * MulOpposite.op q at hq
  exact MulOpposite.op_injective (by rw [MulOpposite.op_mul, MulOpposite.op_mul]; exact hq.symm)

/-- An element $c \in R$ lies in `NonUnitalSubring.center R` if and only if $h(c)$ lies in
`Subring.center Q` for any left classical quotient ring $h : R \to_{\mathrm{nu}} Q$. -/
theorem IsLeftClassicalQuotient.map_mem_center_iff {h : R →ₙ+* Q}
    (hh : IsLeftClassicalQuotient h) {c : R} :
    h c ∈ Subring.center Q ↔ c ∈ NonUnitalSubring.center R :=
  ⟨fun hhc ↦ NonUnitalSubring.mem_center_iff.mpr fun g ↦ hh.injective (by
    rw [map_mul, map_mul, Subring.mem_center_iff.mp hhc (h g)]), hh.mem_center_of_mem_center⟩

/-- If a regular element $b \in R$ is central, then the inverse of its image unit in a left
classical quotient ring is also central. -/
theorem IsLeftClassicalQuotient.unit_inv_mem_center {h : R →ₙ+* Q}
    (hh : IsLeftClassicalQuotient h) {b : R} (hb : IsRegular b)
    (hbc : b ∈ NonUnitalSubring.center R) : ((hh.unit b hb)⁻¹ : Qˣ).1 ∈ Subring.center Q := by
  rw [← SetLike.mem_coe, Subring.coe_center]
  refine Set.units_inv_mem_center ?_
  rw [hh.coe_unit b hb, ← Subring.coe_center]
  exact hh.mem_center_of_mem_center hbc

end UniversalAndCompatibility

end NonUnitalRing

section OreLocalizationBridge

open scoped nonZeroDivisors

namespace OreLocalization

open _root_.OreLocalization

variable {R : Type*} [Ring R]

/-- On a unital ring $R$, `OreLocalization.SatisfiesRightOre R⁰` is equivalent to
`NonUnitalRing.SatisfiesRightOreRegular R`. -/
theorem satisfiesRightOre_nonZeroDivisors_iff_satisfiesRightOreRegular :
    SatisfiesRightOre R⁰ ↔ NonUnitalRing.SatisfiesRightOreRegular R := by
  rw [satisfiesRightOre_iff, NonUnitalRing.satisfiesRightOreRegular_iff]
  refine ⟨fun h a b hb ↦ ?_, fun h a s ↦ ?_⟩
  · obtain ⟨c, d, hcd⟩ := h a ⟨b, isRegular_iff_mem_nonZeroDivisors.mp hb⟩
    exact ⟨c, d.1, isRegular_iff_mem_nonZeroDivisors.mpr d.2, hcd.symm⟩
  · obtain ⟨c, d, hd, hcd⟩ := h a s.1 (isRegular_iff_mem_nonZeroDivisors.mpr s.2)
    exact ⟨c, ⟨d, isRegular_iff_mem_nonZeroDivisors.mp hd⟩, hcd.symm⟩

/-- On a unital ring $R$, `OreLocalization.SatisfiesLeftOre R⁰` is equivalent to
`NonUnitalRing.SatisfiesLeftOreRegular R`. -/
theorem satisfiesLeftOre_nonZeroDivisors_iff_satisfiesLeftOreRegular :
    SatisfiesLeftOre R⁰ ↔ NonUnitalRing.SatisfiesLeftOreRegular R := by
  rw [satisfiesLeftOre_iff, NonUnitalRing.satisfiesLeftOreRegular_iff]
  refine ⟨fun h a b hb ↦ ?_, fun h a s ↦ ?_⟩
  · obtain ⟨c, d, hcd⟩ := h a ⟨b, isRegular_iff_mem_nonZeroDivisors.mp hb⟩
    exact ⟨c, d.1, isRegular_iff_mem_nonZeroDivisors.mpr d.2, hcd.symm⟩
  · obtain ⟨c, d, hd, hcd⟩ := h a s.1 (isRegular_iff_mem_nonZeroDivisors.mpr s.2)
    exact ⟨c, ⟨d, isRegular_iff_mem_nonZeroDivisors.mp hd⟩, hcd.symm⟩

/-- Canonical `OreLocalization.OreSet` structure on $R^0$ from
`NonUnitalRing.SatisfiesLeftOreRegular R`. -/
@[instance_reducible]
noncomputable def oreSetNonZeroDivisorsOfSatisfiesLeftOreRegular
    (hore : NonUnitalRing.SatisfiesLeftOreRegular R) : OreSet R⁰ :=
  oreSetOfRegularAndLeftOre (isRegularSubmonoid_iff.mpr le_rfl)
    (satisfiesLeftOre_nonZeroDivisors_iff_satisfiesLeftOreRegular.mpr hore)

end OreLocalization

namespace NonUnitalRing

variable {R Q : Type*} [Ring R] [Ring Q]

/-- For a unital ring homomorphism $h : R \to+* Q$, `NonUnitalRing.IsRightClassicalQuotient`
agrees with `OreLocalization.IsRightOreLocalization R⁰ h`. -/
theorem isRightClassicalQuotient_toNonUnitalRingHom_iff (h : R →+* Q) :
    IsRightClassicalQuotient h.toNonUnitalRingHom ↔
      OreLocalization.IsRightOreLocalization R⁰ h := by
  rw [isRightClassicalQuotient_iff, OreLocalization.isRightOreLocalization_iff]
  refine and_congr Iff.rfl (and_congr ?_ ⟨fun hex q ↦ ?_, fun hex q ↦ ?_⟩)
  · simp_rw [isRegular_iff_mem_nonZeroDivisors, Subtype.forall]; rfl
  · obtain ⟨a, b, hb, hq⟩ := hex q; exact ⟨a, ⟨b, isRegular_iff_mem_nonZeroDivisors.mp hb⟩, hq⟩
  · obtain ⟨a, s, hq⟩ := hex q; exact ⟨a, s.1, isRegular_iff_mem_nonZeroDivisors.mpr s.2, hq⟩

/-- For a unital ring homomorphism $h : R \to+* Q$, `NonUnitalRing.IsLeftClassicalQuotient`
agrees with `OreLocalization.IsLeftOreLocalization R⁰ h`. -/
theorem isLeftClassicalQuotient_toNonUnitalRingHom_iff (h : R →+* Q) :
    IsLeftClassicalQuotient h.toNonUnitalRingHom ↔
      OreLocalization.IsLeftOreLocalization R⁰ h := by
  rw [isLeftClassicalQuotient_iff, OreLocalization.isLeftOreLocalization_iff]
  refine and_congr Iff.rfl (and_congr ?_ ⟨fun hex q ↦ ?_, fun hex q ↦ ?_⟩)
  · simp_rw [isRegular_iff_mem_nonZeroDivisors, Subtype.forall]; rfl
  · obtain ⟨a, b, hb, hq⟩ := hex q; exact ⟨a, ⟨b, isRegular_iff_mem_nonZeroDivisors.mp hb⟩, hq⟩
  · obtain ⟨a, s, hq⟩ := hex q; exact ⟨a, s.1, isRegular_iff_mem_nonZeroDivisors.mpr s.2, hq⟩

end NonUnitalRing

namespace OreLocalization

open _root_.OreLocalization

/-- For any ring $R$ with `[OreLocalization.OreSet R⁰]`, the canonical homomorphism
`OreLocalization.numeratorRingHom` makes $R[(R^0)^{-1}]$ a classical left quotient ring of $R$. -/
theorem isLeftClassicalQuotient_numeratorRingHom {R : Type*} [Ring R] [OreSet R⁰] :
    NonUnitalRing.IsLeftClassicalQuotient (numeratorRingHom (S := R⁰)).toNonUnitalRingHom :=
  (NonUnitalRing.isLeftClassicalQuotient_toNonUnitalRingHom_iff _).mpr <|
    isLeftOreLocalization_numeratorRingHom
      (IsRegularSubmonoid.le_nonZeroDivisorsLeft (isRegularSubmonoid_iff.mpr le_rfl))

/-- For a unital ring $R$ satisfying `NonUnitalRing.SatisfiesRightOreRegular` and admitting
`OreLocalization.OreSet R⁰`, the constructive right classical quotient ring is canonically
ring-isomorphic to $R[(R^0)^{-1}]$ over $R$. -/
noncomputable def rightClassicalQuotientRingEquiv {R : Type*} [Ring R] [OreSet R⁰]
    (hore : NonUnitalRing.SatisfiesRightOreRegular R) :
    NonUnitalRing.RightClassicalQuotient ⟨(1 : R), isRegular_one⟩ hore ≃+* R[R⁰⁻¹] :=
  NonUnitalRing.RightClassicalQuotient.isRightClassicalQuotient.ringEquivOfLeft
    isLeftClassicalQuotient_numeratorRingHom

end OreLocalization

end OreLocalizationBridge

section CentralMultiplierCriteria

namespace NonUnitalRing

variable {R : Type u} [NonUnitalRing R]

/-- **Central-multiplier right Ore criterion**: if every regular element $b \in R$ admits a
regular right multiplier $x \in R$ with $b x \in Z(R)$, then $R$ satisfies
`NonUnitalRing.SatisfiesRightOreRegular`. -/
theorem satisfiesRightOreRegular_of_forall_exists_mul_mem_center
    (h : ∀ b : R, IsRegular b → ∃ x : R, IsRegular x ∧ b * x ∈ NonUnitalSubring.center R) :
    SatisfiesRightOreRegular R := by
  intro a b hb
  obtain ⟨x, hx, hbx⟩ := h b hb
  refine ⟨x * a, b * x, hb.mul hx, ?_⟩
  rw [← mul_assoc, (NonUnitalSubring.mem_center_iff.mp hbx a).symm]

/-- **Central-multiplier left Ore criterion**: if every regular element $b \in R$ admits a
regular left multiplier $x \in R$ with $x b \in Z(R)$, then $R$ satisfies
`NonUnitalRing.SatisfiesLeftOreRegular`. -/
theorem satisfiesLeftOreRegular_of_forall_exists_mul_mem_center
    (h : ∀ b : R, IsRegular b → ∃ x : R, IsRegular x ∧ x * b ∈ NonUnitalSubring.center R) :
    SatisfiesLeftOreRegular R := by
  intro a b hb
  obtain ⟨x, hx, hxb⟩ := h b hb
  refine ⟨a * x, x * b, hx.mul hb, ?_⟩
  rw [mul_assoc, (NonUnitalSubring.mem_center_iff.mp hxb a).symm]

/-- If $R$ contains a regular element and every regular element admits a regular right multiplier
into $Z(R)$, then $R$ admits a classical right ring of fractions. -/
theorem exists_isRightClassicalQuotient_of_forall_exists_mul_mem_center
    (hreg : ∃ b : R, IsRegular b)
    (h : ∀ b : R, IsRegular b → ∃ x : R, IsRegular x ∧ b * x ∈ NonUnitalSubring.center R) :
    ∃ (Q : Type u) (_ : Ring Q) (f : R →ₙ+* Q), IsRightClassicalQuotient f :=
  ⟨RightClassicalQuotient hreg (satisfiesRightOreRegular_of_forall_exists_mul_mem_center h),
    inferInstance, RightClassicalQuotient.ι hreg _,
    RightClassicalQuotient.isRightClassicalQuotient⟩

end NonUnitalRing

namespace OreLocalization

open _root_.OreLocalization

open scoped nonZeroDivisors

/-- **Central-multiplier right Ore criterion for unital rings**: if every non-zero-divisor
$b \in R^0$ admits $x \in R^0$ with $b x \in Z(R)$, then $R^0$ satisfies
`OreLocalization.SatisfiesRightOre`. -/
theorem satisfiesRightOre_nonZeroDivisors_of_forall_exists_mul_mem_center {R : Type*} [Ring R]
    (h : ∀ b ∈ R⁰, ∃ x ∈ R⁰, b * x ∈ Subring.center R) : SatisfiesRightOre R⁰ := by
  rw [satisfiesRightOre_nonZeroDivisors_iff_satisfiesRightOreRegular]
  refine NonUnitalRing.satisfiesRightOreRegular_of_forall_exists_mul_mem_center fun b hb ↦ ?_
  obtain ⟨x, hx, hbx⟩ := h b (isRegular_iff_mem_nonZeroDivisors.mp hb)
  exact ⟨x, isRegular_iff_mem_nonZeroDivisors.mpr hx,
    NonUnitalSubring.mem_center_iff.mpr (Subring.mem_center_iff.mp hbx)⟩

/-- **Central-multiplier left Ore criterion for unital rings**: if every non-zero-divisor
$b \in R^0$ admits $x \in R^0$ with $x b \in Z(R)$, then $R^0$ satisfies
`OreLocalization.SatisfiesLeftOre`. -/
theorem satisfiesLeftOre_nonZeroDivisors_of_forall_exists_mul_mem_center {R : Type*} [Ring R]
    (h : ∀ b ∈ R⁰, ∃ x ∈ R⁰, x * b ∈ Subring.center R) : SatisfiesLeftOre R⁰ := by
  rw [satisfiesLeftOre_nonZeroDivisors_iff_satisfiesLeftOreRegular]
  refine NonUnitalRing.satisfiesLeftOreRegular_of_forall_exists_mul_mem_center fun b hb ↦ ?_
  obtain ⟨x, hx, hxb⟩ := h b (isRegular_iff_mem_nonZeroDivisors.mp hb)
  exact ⟨x, isRegular_iff_mem_nonZeroDivisors.mpr hx,
    NonUnitalSubring.mem_center_iff.mpr (Subring.mem_center_iff.mp hxb)⟩

/-- Canonical `OreLocalization.OreSet` structure on $R^0$ when every non-zero-divisor admits a
left regular multiplier into the center of $R$. -/
@[instance_reducible]
noncomputable def oreSetNonZeroDivisorsOfForallExistsMulMemCenter {R : Type*} [Ring R]
    (h : ∀ b ∈ R⁰, ∃ x ∈ R⁰, x * b ∈ Subring.center R) : OreSet R⁰ :=
  oreSetOfRegularAndLeftOre (isRegularSubmonoid_iff.mpr le_rfl)
    (satisfiesLeftOre_nonZeroDivisors_of_forall_exists_mul_mem_center h)

end OreLocalization

end CentralMultiplierCriteria

section ConcreteWitnesses

namespace NonUnitalRing

lemma satisfiesRightOreRegular_int : SatisfiesRightOreRegular ℤ :=
  satisfiesRightOreRegular_of_nonUnitalCommRing

lemma satisfiesLeftOreRegular_int : SatisfiesLeftOreRegular ℤ :=
  satisfiesLeftOreRegular_of_nonUnitalCommRing

/-- Positive witness for `NonUnitalRing.IsRightClassicalQuotient`: the canonical inclusion
$\mathbb{Z} \to \mathbb{Q}$ makes $\mathbb{Q}$ a classical right quotient ring of $\mathbb{Z}$. -/
theorem isRightClassicalQuotient_intCast_rat :
    IsRightClassicalQuotient (Int.castRingHom ℚ).toNonUnitalRingHom := by
  refine ⟨Int.cast_injective, fun b hb ↦ isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hb.ne_zero),
    fun q ↦ ⟨q.num, (q.den : ℤ), IsRegular.of_ne_zero (Int.natCast_ne_zero.mpr q.den_nz), ?_⟩⟩
  change q * (q.den : ℚ) = (q.num : ℚ)
  nth_rw 1 [← q.num_div_den]
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_nz)

/-- The constructive right classical quotient ring of $\mathbb{Z}$ is canonically ring-isomorphic
to $\mathbb{Q}$. -/
noncomputable def rightClassicalQuotientIntEquivRat :
    RightClassicalQuotient ⟨(1 : ℤ), isRegular_one⟩ satisfiesRightOreRegular_int ≃+* ℚ :=
  RightClassicalQuotient.isRightClassicalQuotient.ringEquiv isRightClassicalQuotient_intCast_rat

lemma exists_satisfiesRightOreRegular :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R), SatisfiesRightOreRegular R :=
  ⟨ℤ, inferInstance, inferInstance, satisfiesRightOreRegular_int⟩

lemma exists_satisfiesLeftOreRegular :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R), SatisfiesLeftOreRegular R :=
  ⟨ℤ, inferInstance, inferInstance, satisfiesLeftOreRegular_int⟩

/-- The non-unital subring $2\mathbb{Z} \subseteq \mathbb{Z}$ of even integers. -/
def evenIntSubring : NonUnitalSubring ℤ where
  carrier := {n : ℤ | 2 ∣ n}
  mul_mem' ha _ := dvd_mul_of_dvd_left ha _
  zero_mem' := dvd_zero 2
  add_mem' ha hb := dvd_add ha hb
  neg_mem' ha := dvd_neg.mpr ha

@[simp] lemma mem_evenIntSubring_iff {n : ℤ} : n ∈ evenIntSubring ↔ 2 ∣ n := Iff.rfl

/-- The non-unital ring $2\mathbb{Z}$ has no left identity element. -/
theorem not_exists_one_evenIntSubring :
    ¬ ∃ e : evenIntSubring, ∀ x : evenIntSubring, e * x = x := by
  rintro ⟨e, he⟩
  have hval : (e : ℤ) * 2 = 2 := congr_arg Subtype.val (he ⟨2, dvd_refl 2⟩)
  have he1 : (e : ℤ) = 1 := by omega
  have hdvd : (2 : ℤ) ∣ 1 := he1 ▸ e.2
  omega

lemma exists_isRegular_evenIntSubring : ∃ b : evenIntSubring, IsRegular b := by
  refine ⟨⟨2, dvd_refl 2⟩, ⟨fun _ _ hxy ↦ Subtype.ext ?_, fun _ _ hxy ↦ Subtype.ext ?_⟩⟩
  · have hv : (2 : ℤ) * _ = 2 * _ := congr_arg Subtype.val hxy; omega
  · have hv : _ * (2 : ℤ) = _ * 2 := congr_arg Subtype.val hxy; omega

lemma satisfiesRightOreRegular_evenIntSubring : SatisfiesRightOreRegular evenIntSubring :=
  satisfiesRightOreRegular_of_nonUnitalCommRing

private lemma even_two_mul_isRegular (q : ℚ) :
    IsRegular (⟨2 * (q.den : ℤ), dvd_mul_right 2 _⟩ : evenIntSubring) := by
  have hne : 2 * (q.den : ℤ) ≠ 0 := by have := q.den_nz; omega
  exact ⟨fun _ _ hxy ↦ Subtype.ext (mul_left_cancel₀ hne (congr_arg Subtype.val hxy)),
    fun _ _ hxy ↦ Subtype.ext (mul_right_cancel₀ hne (congr_arg Subtype.val hxy))⟩

/-- Positive non-unital witness: the natural embedding $2\mathbb{Z} \to_{\mathrm{nu}} \mathbb{Q}$
makes $\mathbb{Q}$ a classical right quotient ring of the non-unital ring $2\mathbb{Z}$. -/
theorem isRightClassicalQuotient_evenIntSubring_rat :
    IsRightClassicalQuotient
      ((Int.castRingHom ℚ).toNonUnitalRingHom.comp
        (NonUnitalSubringClass.subtype evenIntSubring)) := by
  refine ⟨Int.cast_injective.comp Subtype.coe_injective, fun b hb ↦ ?_, fun q ↦ ?_⟩
  · have hnt : Nontrivial evenIntSubring :=
      ⟨⟨0, ⟨2, dvd_refl 2⟩, fun h ↦ by simpa using congr_arg Subtype.val h⟩⟩
    exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr (fun h0 ↦ hb.ne_zero (Subtype.ext h0)))
  · refine ⟨⟨2 * q.num, dvd_mul_right 2 _⟩, ⟨2 * (q.den : ℤ), dvd_mul_right 2 _⟩,
      even_two_mul_isRegular q, ?_⟩
    change q * ((2 * (q.den : ℤ) : ℤ) : ℚ) = ((2 * q.num : ℤ) : ℚ)
    push_cast; nth_rw 1 [← q.num_div_den]
    rw [mul_left_comm, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_nz)]

/-- The constructive right classical quotient ring of $2\mathbb{Z}$ is canonically ring-isomorphic
to $\mathbb{Q}$. -/
noncomputable def rightClassicalQuotientEvenIntEquivRat :
    RightClassicalQuotient exists_isRegular_evenIntSubring
      satisfiesRightOreRegular_evenIntSubring ≃+* ℚ :=
  RightClassicalQuotient.isRightClassicalQuotient.ringEquiv
    isRightClassicalQuotient_evenIntSubring_rat

/-- Non-unital positive witness: a genuinely non-unital ring with a regular element satisfying
`NonUnitalRing.SatisfiesRightOreRegular`. -/
theorem exists_nonUnital_satisfiesRightOreRegular :
    ∃ (R : Type) (_ : NonUnitalRing R) (_ : Nontrivial R),
      (¬ ∃ e : R, ∀ x : R, e * x = x) ∧ (∃ b : R, IsRegular b) ∧ SatisfiesRightOreRegular R :=
  ⟨evenIntSubring, inferInstance,
    ⟨⟨0, ⟨2, dvd_refl 2⟩, fun h ↦ by simpa using congr_arg Subtype.val h⟩⟩,
    not_exists_one_evenIntSubring, exists_isRegular_evenIntSubring,
    satisfiesRightOreRegular_evenIntSubring⟩

/-- In $\mathbb{Q}[\mathrm{FreeMonoid}\,\mathrm{Bool}]$, generator monomials are regular. -/
theorem isRegular_monoidAlgebra_single_one (b : Bool) :
    IsRegular (MonoidAlgebra.single (FreeMonoid.of b) (1 : ℚ)) := by
  refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
  · ext w; simpa [MonoidAlgebra.coeff_single_mul_mul] using
      congr_arg (fun f : MonoidAlgebra ℚ (FreeMonoid Bool) ↦ f.coeff (FreeMonoid.of b * w)) hxy
  · ext w; simpa [MonoidAlgebra.coeff_mul_single_mul] using
      congr_arg (fun f : MonoidAlgebra ℚ (FreeMonoid Bool) ↦ f.coeff (w * FreeMonoid.of b)) hxy

private lemma exists_coeff_ne_zero {R M : Type*} [Semiring R] {d : MonoidAlgebra R M}
    (hd : d ≠ 0) : ∃ w : M, d.coeff w ≠ 0 := by
  by_contra hnone; push Not at hnone; exact hd (by ext w; exact hnone w)

/-- $\mathbb{Q}[\mathrm{FreeMonoid}\,\mathrm{Bool}]$ fails `SatisfiesRightOreRegular`. -/
theorem not_satisfiesRightOreRegular_monoidAlgebra_freeMonoid_bool :
    ¬ SatisfiesRightOreRegular (MonoidAlgebra ℚ (FreeMonoid Bool)) := by
  intro hore
  obtain ⟨c, d, hd, hcd⟩ := hore (MonoidAlgebra.single (FreeMonoid.of false) (1 : ℚ))
    (MonoidAlgebra.single (FreeMonoid.of true) (1 : ℚ)) (isRegular_monoidAlgebra_single_one true)
  obtain ⟨w, hw⟩ := exists_coeff_ne_zero hd.ne_zero
  have heq := congr_arg
    (fun f : MonoidAlgebra ℚ (FreeMonoid Bool) ↦ f.coeff (FreeMonoid.of false * w)) hcd
  have hleft : (MonoidAlgebra.single (FreeMonoid.of true) (1 : ℚ) * c).coeff
      (FreeMonoid.of false * w) = 0 := by
    refine MonoidAlgebra.coeff_single_mul_of_forall_mul_ne (1 : ℚ) c fun u hu ↦ ?_
    have hlist := congr_arg FreeMonoid.toList hu
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
      List.cons.injEq] at hlist
    exact Bool.noConfusion hlist.1
  rw [hleft, MonoidAlgebra.coeff_single_mul_mul, one_mul] at heq
  exact hw heq.symm

/-- $\mathbb{Q}[\mathrm{FreeMonoid}\,\mathrm{Bool}]$ fails `SatisfiesLeftOreRegular`. -/
theorem not_satisfiesLeftOreRegular_monoidAlgebra_freeMonoid_bool :
    ¬ SatisfiesLeftOreRegular (MonoidAlgebra ℚ (FreeMonoid Bool)) := by
  intro hore
  obtain ⟨c, d, hd, hcd⟩ := hore (MonoidAlgebra.single (FreeMonoid.of false) (1 : ℚ))
    (MonoidAlgebra.single (FreeMonoid.of true) (1 : ℚ)) (isRegular_monoidAlgebra_single_one true)
  obtain ⟨w, hw⟩ := exists_coeff_ne_zero hd.ne_zero
  have heq := congr_arg
    (fun f : MonoidAlgebra ℚ (FreeMonoid Bool) ↦ f.coeff (w * FreeMonoid.of false)) hcd
  have hleft : (c * MonoidAlgebra.single (FreeMonoid.of true) (1 : ℚ)).coeff
      (w * FreeMonoid.of false) = 0 := by
    refine MonoidAlgebra.coeff_mul_single_of_forall_mul_ne (1 : ℚ) c fun u hu ↦ ?_
    have hlist := congr_arg (fun z : FreeMonoid Bool ↦ z.toList.getLast?) hu
    rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul, FreeMonoid.toList_of, FreeMonoid.toList_of,
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast?_singleton, List.getLast?_singleton, Option.some.injEq] at hlist
    exact Bool.noConfusion hlist
  rw [hleft, MonoidAlgebra.coeff_mul_single_mul, mul_one] at heq
  exact hw heq.symm

/-- Negative non-tautology witness for `NonUnitalRing.SatisfiesRightOreRegular`. -/
theorem exists_not_satisfiesRightOreRegular :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R),
      (∃ b : R, IsRegular b) ∧ ¬ SatisfiesRightOreRegular R :=
  ⟨MonoidAlgebra ℚ (FreeMonoid Bool), inferInstance, inferInstance,
    ⟨_, isRegular_monoidAlgebra_single_one true⟩,
    not_satisfiesRightOreRegular_monoidAlgebra_freeMonoid_bool⟩

/-- Negative non-tautology witness for `NonUnitalRing.SatisfiesLeftOreRegular`. -/
theorem exists_not_satisfiesLeftOreRegular :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R),
      (∃ b : R, IsRegular b) ∧ ¬ SatisfiesLeftOreRegular R :=
  ⟨MonoidAlgebra ℚ (FreeMonoid Bool), inferInstance, inferInstance,
    ⟨_, isRegular_monoidAlgebra_single_one true⟩,
    not_satisfiesLeftOreRegular_monoidAlgebra_freeMonoid_bool⟩

end NonUnitalRing

namespace OreLocalization

open _root_.OreLocalization

open scoped nonZeroDivisors

/-- $\mathbb{Q}[\mathrm{FreeMonoid}\,\mathrm{Bool}]$ fails `OreLocalization.SatisfiesRightOre`
on its regular submonoid. -/
theorem not_satisfiesRightOre_nonZeroDivisors_monoidAlgebra_freeMonoid_bool :
    ¬ SatisfiesRightOre (MonoidAlgebra ℚ (FreeMonoid Bool))⁰ := by
  rw [satisfiesRightOre_nonZeroDivisors_iff_satisfiesRightOreRegular]
  exact NonUnitalRing.not_satisfiesRightOreRegular_monoidAlgebra_freeMonoid_bool

/-- $\mathbb{Q}[\mathrm{FreeMonoid}\,\mathrm{Bool}]$ fails `OreLocalization.SatisfiesLeftOre`
on its regular submonoid. -/
theorem not_satisfiesLeftOre_nonZeroDivisors_monoidAlgebra_freeMonoid_bool :
    ¬ SatisfiesLeftOre (MonoidAlgebra ℚ (FreeMonoid Bool))⁰ := by
  rw [satisfiesLeftOre_nonZeroDivisors_iff_satisfiesLeftOreRegular]
  exact NonUnitalRing.not_satisfiesLeftOreRegular_monoidAlgebra_freeMonoid_bool

end OreLocalization

end ConcreteWitnesses

end PaperLib
