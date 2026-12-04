module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.GroupTheory.Congruence.Defs

/-!
# Quillen Negation Monoids and Retracts of Cartesian Powers

This module develops two general categorical constructions around diagonal lifting classes under
standard Lean axioms:

1. **The Quillen negation monoid** (`PaperLib.CategoryTheory.MorphismProperty.QuillenGen`,
   `PaperLib.CategoryTheory.MorphismProperty.quillenAct`,
   `PaperLib.CategoryTheory.MorphismProperty.QuillenNegationMonoid`,
   `PaperLib.CategoryTheory.MorphismProperty.PropertyQuillenNegationMonoid`): the right action of
   the two-generator free monoid `{l, r}^*` on `MorphismProperty C` by iterated left and right
   lifting classes (`llp` and `rlp`), the universal absorption laws `l * r * l = l` and
   `r * l * r = r`, the global quotient monoid `QN(C)`, the relative quotient monoid `QN(C, P₀)` of
   a morphism property `P₀`, and the orbit predicates `InOrbit` and `IsProperNegationOf`.
2. **Retracts of Cartesian powers** (`PaperLib.CategoryTheory.Limits.IsRetractOfPower`,
   `PaperLib.CategoryTheory.Limits.terminal_from_mem_llp_rlp_of_retract_power`,
   `PaperLib.CategoryTheory.Limits.terminal_from_mem_llp_rlp_iff_isRetractOfPower`): in any
   category `C` with a terminal object `⊤_ C` and `v`-small products, a morphism `X ⟶ ⊤_ C`
   belongs to the double orthogonal `{A ⟶ ⊤_ C}^{lr}` if and only if `X` is a retract of a
   Cartesian power of `A`.

## Main definitions

- `PaperLib.CategoryTheory.MorphismProperty.QuillenGen`,
  `PaperLib.CategoryTheory.MorphismProperty.quillenStep`,
  `PaperLib.CategoryTheory.MorphismProperty.quillenAct`: generators `l`, `r` and the right action
  of `FreeMonoid QuillenGen` on `MorphismProperty C`.
- `PaperLib.CategoryTheory.MorphismProperty.quillenCon`,
  `PaperLib.CategoryTheory.MorphismProperty.QuillenNegationMonoid`: universal congruence and
  Quillen negation monoid `QN(C)`.
- `PaperLib.CategoryTheory.MorphismProperty.propertyQuillenCon`,
  `PaperLib.CategoryTheory.MorphismProperty.PropertyQuillenNegationMonoid`,
  `PaperLib.CategoryTheory.MorphismProperty.InOrbit`,
  `PaperLib.CategoryTheory.MorphismProperty.IsProperNegationOf`: orbit congruence, relative
  Quillen negation monoid `QN(C, P₀)`, and orbit membership predicates.
- `PaperLib.CategoryTheory.Limits.IsRetractOfPower`: predicate asserting that an object `X` is a
  retract of a `v`-small Cartesian power of `A`.

## Main results

- `PaperLib.CategoryTheory.MorphismProperty.quillenCon_lrl`,
  `PaperLib.CategoryTheory.MorphismProperty.quillenCon_rlr`,
  `PaperLib.CategoryTheory.MorphismProperty.quillenCon_lr_idem`,
  `PaperLib.CategoryTheory.MorphismProperty.quillenCon_rl_idem`: universal absorption and
  alternating-idempotence laws in `QN(C)`.
- `PaperLib.CategoryTheory.MorphismProperty.quillenCon_le_propertyQuillenCon`,
  `PaperLib.CategoryTheory.MorphismProperty.propertyQuillenCon_le_of_inOrbit`,
  `PaperLib.CategoryTheory.MorphismProperty.IsProperNegationOf.isomorphisms_le`: relative
  congruence refinement, orbit monotonicity, and inclusion of isomorphisms in proper negations.
- `PaperLib.CategoryTheory.Limits.terminal_from_mem_llp_rlp_of_retract_power`,
  `PaperLib.CategoryTheory.Limits.terminal_from_mem_llp_rlp_iff_isRetractOfPower`: characterization
  of retracts of Cartesian powers via `{A ⟶ ⊤_ C}^{lr}`.

## References

* D. G. Quillen, *Homotopical algebra*, Lecture Notes in Mathematics 43, Springer-Verlag,
  Berlin–New York, 1967, Chapter I, MR223432.
* P. S. Hirschhorn, *Model categories and their localizations*, Mathematical Surveys and
  Monographs 99, American Mathematical Society, Providence, RI, 2003, Chapter 7.
-/

public section

universe w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty

namespace PaperLib

namespace CategoryTheory

namespace MorphismProperty

/-- The two formal Quillen negation generators `l` (left orthogonal) and `r` (right orthogonal). -/
inductive QuillenGen : Type
  /-- Left orthogonal generator `l`, acting as `P ↦ P.llp`. -/
  | l : QuillenGen
  /-- Right orthogonal generator `r`, acting as `P ↦ P.rlp`. -/
  | r : QuillenGen
  deriving DecidableEq, Repr

section QuillenNegationAction

variable {C : Type u} [Category.{v} C]

/-- Single-step Quillen negation: `l` maps `P ↦ P.llp` and `r` maps `P ↦ P.rlp`. -/
def quillenStep (g : QuillenGen) (P : MorphismProperty C) :
    MorphismProperty C :=
  match g with
  | .l => P.llp
  | .r => P.rlp

/-- Action of the left orthogonal generator `l`. -/
@[simp]
lemma quillenStep_l (P : MorphismProperty C) :
    quillenStep .l P = P.llp := by rfl

/-- Action of the right orthogonal generator `r`. -/
@[simp]
lemma quillenStep_r (P : MorphismProperty C) :
    quillenStep .r P = P.rlp := by rfl

/-- Every single-step Quillen negation is antitone in the morphism property `P`. -/
lemma quillenStep_antitone (g : QuillenGen) :
    Antitone (quillenStep g : MorphismProperty C → MorphismProperty C) := by
  intro P Q hPQ
  cases g with
  | l => exact antitone_llp hPQ
  | r => exact antitone_rlp hPQ

/-- Every single-step Quillen negation contains all isomorphisms in `C`. -/
lemma isomorphisms_le_quillenStep (g : QuillenGen) (P : MorphismProperty C) :
    isomorphisms C ≤ quillenStep g P := by
  cases g with
  | l => exact fun _ _ i (_ : IsIso i) ↦ P.llp_of_isIso i
  | r => exact fun _ _ p (_ : IsIso p) ↦ P.rlp_of_isIso p

/-- Right action of a word `w : FreeMonoid QuillenGen` on a morphism property `P`, reading letters
left-to-right so `P^(u * v) = (P^u)^v`. -/
def quillenAct (P : MorphismProperty C) (w : FreeMonoid QuillenGen) : MorphismProperty C :=
  w.toList.foldl (fun Q g ↦ quillenStep g Q) P

/-- The empty word acts trivially on every morphism property. -/
@[simp]
lemma quillenAct_one (P : MorphismProperty C) :
    quillenAct P 1 = P := by rfl

/-- A singleton generator `FreeMonoid.of g` acts by `quillenStep g`. -/
lemma quillenAct_of (P : MorphismProperty C) (g : QuillenGen) :
    quillenAct P (FreeMonoid.of g) = quillenStep g P := by rfl

/-- The singleton word `l` acts as `P.llp`. -/
@[simp]
lemma quillenAct_of_l (P : MorphismProperty C) :
    quillenAct P (FreeMonoid.of .l) = P.llp := by rfl

/-- The singleton word `r` acts as `P.rlp`. -/
@[simp]
lemma quillenAct_of_r (P : MorphismProperty C) :
    quillenAct P (FreeMonoid.of .r) = P.rlp := by rfl

/-- Concatenation of words acts by composition of the left-to-right actions. -/
@[simp]
lemma quillenAct_mul (P : MorphismProperty C) (u w : FreeMonoid QuillenGen) :
    quillenAct P (u * w) = quillenAct (quillenAct P u) w := by
  simp only [quillenAct, FreeMonoid.toList_mul, List.foldl_append]

/-- Right-appending a generator `g` applies `quillenStep g` on the outside. -/
lemma quillenAct_mul_of (P : MorphismProperty C) (u : FreeMonoid QuillenGen) (g : QuillenGen) :
    quillenAct P (u * FreeMonoid.of g) = quillenStep g (quillenAct P u) := by
  rw [quillenAct_mul, quillenAct_of]

/-- Left-prepending a generator `g` shifts the base property by `quillenStep g`. -/
lemma quillenAct_of_mul (P : MorphismProperty C) (g : QuillenGen) (w : FreeMonoid QuillenGen) :
    quillenAct P (FreeMonoid.of g * w) = quillenAct (quillenStep g P) w := by
  rw [quillenAct_mul, quillenAct_of]

/-- Triple-negation absorption `P^{l * r * l} = P^l`. -/
lemma quillenAct_lrl (P : MorphismProperty C) :
    quillenAct P (FreeMonoid.of .l * FreeMonoid.of .r * FreeMonoid.of .l) = P.llp := by
  simp only [quillenAct_mul, quillenAct_of_l, quillenAct_of_r, llp_rlp_llp]

/-- Triple-negation absorption `P^{r * l * r} = P^r`. -/
lemma quillenAct_rlr (P : MorphismProperty C) :
    quillenAct P (FreeMonoid.of .r * FreeMonoid.of .l * FreeMonoid.of .r) = P.rlp := by
  simp only [quillenAct_mul, quillenAct_of_l, quillenAct_of_r, rlp_llp_rlp]

/-- Alternating closure idempotence `P^{l * r * l * r} = P^{l * r}`. -/
lemma quillenAct_lr_idem (P : MorphismProperty C) :
    quillenAct P ((FreeMonoid.of .l * FreeMonoid.of .r) * (FreeMonoid.of .l * FreeMonoid.of .r)) =
      quillenAct P (FreeMonoid.of .l * FreeMonoid.of .r) := by
  simp only [quillenAct_mul, quillenAct_of_l, quillenAct_of_r, rlp_llp_rlp]

/-- Alternating closure idempotence `P^{r * l * r * l} = P^{r * l}`. -/
lemma quillenAct_rl_idem (P : MorphismProperty C) :
    quillenAct P ((FreeMonoid.of .r * FreeMonoid.of .l) * (FreeMonoid.of .r * FreeMonoid.of .l)) =
      quillenAct P (FreeMonoid.of .r * FreeMonoid.of .l) := by
  simp only [quillenAct_mul, quillenAct_of_l, quillenAct_of_r, llp_rlp_llp]

/-- Every nonempty word `w ≠ 1` sends any morphism property `P` to a class containing all
isomorphisms of `C`. -/
lemma isomorphisms_le_quillenAct_of_ne_one {w : FreeMonoid QuillenGen} (hw : w ≠ 1)
    (P : MorphismProperty C) :
    isomorphisms C ≤ quillenAct P w := by
  induction w using FreeMonoid.inductionOn' generalizing P with
  | one => exact False.elim (hw rfl)
  | of_mul g w ih =>
    by_cases hw' : w = 1
    · subst hw'
      simpa only [mul_one, quillenAct_of] using isomorphisms_le_quillenStep g P
    · rw [quillenAct_of_mul]
      exact ih hw' (quillenStep g P)

end QuillenNegationAction

section QuillenNegationMonoid

/-- The word congruence on `FreeMonoid QuillenGen` identifying words that act identically on every
morphism property in `C`. -/
def quillenCon (C : Type u) [Category.{v} C] : Con (FreeMonoid QuillenGen) where
  r a b := ∀ P : MorphismProperty C, quillenAct P a = quillenAct P b
  iseqv := ⟨fun _ _ ↦ rfl, fun h P ↦ (h P).symm, fun h₁ h₂ P ↦ (h₁ P).trans (h₂ P)⟩
  mul' {a₁ a₂ b₁ b₂} ha hb P := by
    rw [quillenAct_mul, ha P, quillenAct_mul, hb (quillenAct P a₂)]

/-- Pointwise characterization of the universal Quillen negation congruence `quillenCon C`. -/
lemma quillenCon_iff (C : Type u) [Category.{v} C] (a b : FreeMonoid QuillenGen) :
    quillenCon C a b ↔ ∀ P : MorphismProperty C, quillenAct P a = quillenAct P b :=
  Iff.rfl

/-- The Quillen negation monoid `QN(C)` of a category `C`. -/
abbrev QuillenNegationMonoid (C : Type u) [Category.{v} C] := (quillenCon C).Quotient

/-- In any category `C`, the word `l * r * l` acts identically to `l`. -/
lemma quillenCon_lrl (C : Type u) [Category.{v} C] :
    quillenCon C (FreeMonoid.of .l * FreeMonoid.of .r * FreeMonoid.of .l)
      (FreeMonoid.of .l) :=
  fun P ↦ quillenAct_lrl P

/-- In any category `C`, the word `r * l * r` acts identically to `r`. -/
lemma quillenCon_rlr (C : Type u) [Category.{v} C] :
    quillenCon C (FreeMonoid.of .r * FreeMonoid.of .l * FreeMonoid.of .r)
      (FreeMonoid.of .r) :=
  fun P ↦ quillenAct_rlr P

/-- In any category `C`, the alternating word `l * r` is idempotent modulo `quillenCon C`. -/
lemma quillenCon_lr_idem (C : Type u) [Category.{v} C] :
    quillenCon C ((FreeMonoid.of .l * FreeMonoid.of .r) * (FreeMonoid.of .l * FreeMonoid.of .r))
      (FreeMonoid.of .l * FreeMonoid.of .r) :=
  fun P ↦ quillenAct_lr_idem P

/-- In any category `C`, the alternating word `r * l` is idempotent modulo `quillenCon C`. -/
lemma quillenCon_rl_idem (C : Type u) [Category.{v} C] :
    quillenCon C ((FreeMonoid.of .r * FreeMonoid.of .l) * (FreeMonoid.of .r * FreeMonoid.of .l))
      (FreeMonoid.of .r * FreeMonoid.of .l) :=
  fun P ↦ quillenAct_rl_idem P

end QuillenNegationMonoid

section RelativeQuillenMonoidAndOrbits

variable {C : Type u} [Category.{v} C]

/-- The word congruence on `FreeMonoid QuillenGen` identifying words that act identically on every
morphism property in the orbit of a fixed property `P₀`. -/
def propertyQuillenCon (P₀ : MorphismProperty C) : Con (FreeMonoid QuillenGen) where
  r a b := ∀ s : FreeMonoid QuillenGen, quillenAct P₀ (s * a) = quillenAct P₀ (s * b)
  iseqv := ⟨fun _ _ ↦ rfl, fun h s ↦ (h s).symm, fun h₁ h₂ s ↦ (h₁ s).trans (h₂ s)⟩
  mul' {a₁ a₂ b₁ b₂} ha hb s := by
    calc
      quillenAct P₀ (s * (a₁ * b₁))
          = quillenAct (quillenAct P₀ (s * a₁)) b₁ := by rw [← mul_assoc, quillenAct_mul]
      _ = quillenAct (quillenAct P₀ (s * a₂)) b₁ := by rw [ha s]
      _ = quillenAct P₀ (s * a₂ * b₁) := by rw [← quillenAct_mul]
      _ = quillenAct P₀ (s * a₂ * b₂) := hb (s * a₂)
      _ = quillenAct P₀ (s * (a₂ * b₂)) := by rw [mul_assoc]

/-- Pointwise characterization of the relative Quillen negation congruence
`propertyQuillenCon P₀`. -/
lemma propertyQuillenCon_iff (P₀ : MorphismProperty C) (a b : FreeMonoid QuillenGen) :
    propertyQuillenCon P₀ a b ↔
      ∀ s : FreeMonoid QuillenGen, quillenAct P₀ (s * a) = quillenAct P₀ (s * b) :=
  Iff.rfl

/-- The relative Quillen negation monoid `QN(C, P₀)` of a morphism property `P₀` in `C`. -/
abbrev PropertyQuillenNegationMonoid (P₀ : MorphismProperty C) :=
  (propertyQuillenCon P₀).Quotient

/-- The universal congruence `quillenCon C` refines every relative congruence
`propertyQuillenCon P₀`. -/
lemma quillenCon_le_propertyQuillenCon (P₀ : MorphismProperty C) :
    quillenCon C ≤ propertyQuillenCon P₀ := by
  intro a b hab s
  rw [quillenAct_mul, quillenAct_mul]
  exact hab (quillenAct P₀ s)

/-- In `propertyQuillenCon P₀`, the word `l * r * l` is equivalent to `l`. -/
lemma propertyQuillenCon_lrl (P₀ : MorphismProperty C) :
    propertyQuillenCon P₀ (FreeMonoid.of .l * FreeMonoid.of .r * FreeMonoid.of .l)
      (FreeMonoid.of .l) :=
  quillenCon_le_propertyQuillenCon P₀ (quillenCon_lrl C)

/-- In `propertyQuillenCon P₀`, the word `r * l * r` is equivalent to `r`. -/
lemma propertyQuillenCon_rlr (P₀ : MorphismProperty C) :
    propertyQuillenCon P₀ (FreeMonoid.of .r * FreeMonoid.of .l * FreeMonoid.of .r)
      (FreeMonoid.of .r) :=
  quillenCon_le_propertyQuillenCon P₀ (quillenCon_rlr C)

/-- Words equivalent under `propertyQuillenCon P₀` act identically on `P₀`. -/
lemma quillenAct_eq_of_propertyQuillenCon {P₀ : MorphismProperty C} {a b : FreeMonoid QuillenGen}
    (h : propertyQuillenCon P₀ a b) :
    quillenAct P₀ a = quillenAct P₀ b := by
  simpa only [one_mul] using h 1

/-- A morphism property `Q` lies in the orbit of `P₀` under the Quillen negation monoid (including
the identity word `1`). -/
def InOrbit (P₀ Q : MorphismProperty C) : Prop :=
  ∃ w : FreeMonoid QuillenGen, quillenAct P₀ w = Q

/-- Membership characterization of `InOrbit`. -/
lemma inOrbit_iff (P₀ Q : MorphismProperty C) :
    InOrbit P₀ Q ↔ ∃ w : FreeMonoid QuillenGen, quillenAct P₀ w = Q :=
  Iff.rfl

/-- Every morphism property lies in its own orbit via the identity word `1`. -/
lemma inOrbit_refl (P₀ : MorphismProperty C) :
    InOrbit P₀ P₀ :=
  ⟨1, rfl⟩

/-- Any image `quillenAct P₀ w` lies in the orbit of `P₀`. -/
lemma quillenAct_mem_inOrbit (P₀ : MorphismProperty C) (w : FreeMonoid QuillenGen) :
    InOrbit P₀ (quillenAct P₀ w) :=
  ⟨w, rfl⟩

/-- The left lifting class `P₀.llp` lies in the orbit of `P₀`. -/
lemma inOrbit_llp (P₀ : MorphismProperty C) :
    InOrbit P₀ P₀.llp :=
  ⟨FreeMonoid.of .l, rfl⟩

/-- The right lifting class `P₀.rlp` lies in the orbit of `P₀`. -/
lemma inOrbit_rlp (P₀ : MorphismProperty C) :
    InOrbit P₀ P₀.rlp :=
  ⟨FreeMonoid.of .r, rfl⟩

/-- Orbit membership is transitive. -/
lemma inOrbit_trans {P₀ P₁ P₂ : MorphismProperty C}
    (h₁ : InOrbit P₀ P₁) (h₂ : InOrbit P₁ P₂) :
    InOrbit P₀ P₂ := by
  obtain ⟨w₁, rfl⟩ := h₁
  obtain ⟨w₂, rfl⟩ := h₂
  exact ⟨w₁ * w₂, quillenAct_mul P₀ w₁ w₂⟩

/-- If `Q` lies in the orbit of `P₀`, so does `quillenAct Q w` for any word `w`. -/
lemma InOrbit.quillenAct {P₀ Q : MorphismProperty C} (h : InOrbit P₀ Q)
    (w : FreeMonoid QuillenGen) :
    InOrbit P₀ (quillenAct Q w) :=
  inOrbit_trans h (quillenAct_mem_inOrbit Q w)

/-- If `Q` lies in the orbit of `P₀`, so does `Q.llp`. -/
lemma InOrbit.llp {P₀ Q : MorphismProperty C} (h : InOrbit P₀ Q) :
    InOrbit P₀ Q.llp :=
  inOrbit_trans h (inOrbit_llp Q)

/-- If `Q` lies in the orbit of `P₀`, so does `Q.rlp`. -/
lemma InOrbit.rlp {P₀ Q : MorphismProperty C} (h : InOrbit P₀ Q) :
    InOrbit P₀ Q.rlp :=
  inOrbit_trans h (inOrbit_rlp Q)

/-- Passing to any property `Q` in the orbit of `P₀` coarsens the relative congruence. -/
lemma propertyQuillenCon_le_of_inOrbit {P₀ Q : MorphismProperty C} (h : InOrbit P₀ Q) :
    propertyQuillenCon P₀ ≤ propertyQuillenCon Q := by
  obtain ⟨w, rfl⟩ := h
  intro a b hab s
  simpa only [mul_assoc, quillenAct_mul] using hab (w * s)

/-- A morphism property `Q` is a proper Quillen negation of `P₀` (`P₀^w` for a nonempty word
`w`). -/
def IsProperNegationOf (P₀ Q : MorphismProperty C) : Prop :=
  ∃ w : FreeMonoid QuillenGen, w ≠ 1 ∧ quillenAct P₀ w = Q

/-- Membership characterization of `IsProperNegationOf`. -/
lemma isProperNegationOf_iff (P₀ Q : MorphismProperty C) :
    IsProperNegationOf P₀ Q ↔ ∃ w : FreeMonoid QuillenGen, w ≠ 1 ∧ quillenAct P₀ w = Q :=
  Iff.rfl

/-- Every proper Quillen negation of `P₀` lies in the orbit of `P₀`. -/
lemma isProperNegationOf_le_inOrbit {P₀ Q : MorphismProperty C} (h : IsProperNegationOf P₀ Q) :
    InOrbit P₀ Q := by
  obtain ⟨w, _, hw⟩ := h
  exact ⟨w, hw⟩

/-- For any nonempty word `w ≠ 1`, `quillenAct P₀ w` is a proper Quillen negation of `P₀`. -/
lemma isProperNegationOf_quillenAct (P₀ : MorphismProperty C) {w : FreeMonoid QuillenGen}
    (hw : w ≠ 1) :
    IsProperNegationOf P₀ (quillenAct P₀ w) :=
  ⟨w, hw, rfl⟩

/-- `P₀.llp` is a proper Quillen negation of `P₀`. -/
lemma isProperNegationOf_llp (P₀ : MorphismProperty C) :
    IsProperNegationOf P₀ P₀.llp :=
  ⟨FreeMonoid.of QuillenGen.l, FreeMonoid.of_ne_one QuillenGen.l, rfl⟩

/-- `P₀.rlp` is a proper Quillen negation of `P₀`. -/
lemma isProperNegationOf_rlp (P₀ : MorphismProperty C) :
    IsProperNegationOf P₀ P₀.rlp :=
  ⟨FreeMonoid.of QuillenGen.r, FreeMonoid.of_ne_one QuillenGen.r, rfl⟩

/-- Every proper Quillen negation contains all isomorphisms of `C`. -/
lemma IsProperNegationOf.isomorphisms_le {P₀ Q : MorphismProperty C}
    (h : IsProperNegationOf P₀ Q) :
    isomorphisms C ≤ Q := by
  obtain ⟨w, hw, rfl⟩ := h
  exact isomorphisms_le_quillenAct_of_ne_one hw P₀

private lemma freeMonoid_mul_ne_one_left {α : Type*} {a b : FreeMonoid α} (ha : a ≠ 1) :
    a * b ≠ 1 := by
  intro h
  apply ha
  have hlen : a.toList.length + b.toList.length = 0 := by
    simpa only [FreeMonoid.toList_mul, List.length_append, FreeMonoid.toList_one,
      List.length_nil] using congrArg (fun x ↦ x.toList.length) h
  ext1
  exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_add_eq_zero_right hlen)

private lemma freeMonoid_mul_ne_one_right {α : Type*} {a b : FreeMonoid α} (hb : b ≠ 1) :
    a * b ≠ 1 := by
  intro h
  apply hb
  have hlen : a.toList.length + b.toList.length = 0 := by
    simpa only [FreeMonoid.toList_mul, List.length_append, FreeMonoid.toList_one,
      List.length_nil] using congrArg (fun x ↦ x.toList.length) h
  ext1
  exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_add_eq_zero_left hlen)

/-- Being a proper Quillen negation composes with downstream orbit membership. -/
lemma IsProperNegationOf.trans_inOrbit {P₀ P₁ P₂ : MorphismProperty C}
    (h₁ : IsProperNegationOf P₀ P₁) (h₂ : InOrbit P₁ P₂) :
    IsProperNegationOf P₀ P₂ := by
  obtain ⟨w₁, hw₁, rfl⟩ := h₁
  obtain ⟨w₂, rfl⟩ := h₂
  exact ⟨w₁ * w₂, freeMonoid_mul_ne_one_left hw₁, quillenAct_mul P₀ w₁ w₂⟩

/-- Orbit membership composed with a downstream proper Quillen negation yields a proper Quillen
negation. -/
lemma InOrbit.trans_isProperNegationOf {P₀ P₁ P₂ : MorphismProperty C}
    (h₁ : InOrbit P₀ P₁) (h₂ : IsProperNegationOf P₁ P₂) :
    IsProperNegationOf P₀ P₂ := by
  obtain ⟨w₁, rfl⟩ := h₁
  obtain ⟨w₂, hw₂, rfl⟩ := h₂
  exact ⟨w₁ * w₂, freeMonoid_mul_ne_one_right hw₂, quillenAct_mul P₀ w₁ w₂⟩

-- Non-vacuity and distinctness examples on `Type 0`: `1`, `l`, and `r` act distinctly.
example : ¬ quillenCon (Type 0) (FreeMonoid.of .l) 1 := by
  intro h
  have hbot := h (⊥ : MorphismProperty (Type 0))
  have hid : (⊥ : MorphismProperty (Type 0)).llp (𝟙 (PUnit : Type 0)) :=
    (⊥ : MorphismProperty (Type 0)).llp_of_isIso _
  rw [← quillenAct_of_l, hbot, quillenAct_one] at hid
  exact hid

example : ¬ quillenCon (Type 0) (FreeMonoid.of .l) (FreeMonoid.of .r) := by
  intro h
  let f : Empty ⟶ (PUnit : Type 0) := TypeCat.ofHom (fun e ↦ Empty.elim e)
  let g : (PUnit : Type 0) ⟶ Bool := TypeCat.ofHom (fun _ ↦ true)
  have hl : (single f).llp g := by
    intro _ _ _ hp
    cases hp
    exact ⟨fun {t _} _ ↦ Empty.elim (t PUnit.unit)⟩
  have hr : (single f).rlp g := by
    rw [← quillenAct_of_r, ← h (single f), quillenAct_of_l]
    exact hl
  have _ : HasLiftingProperty f g := hr f (prop_single f)
  have sq : CommSq (TypeCat.ofHom (fun e ↦ Empty.elim e)) f g
      (TypeCat.ofHom (fun _ ↦ false)) := ⟨by ext e; exact Empty.elim e⟩
  have hfalse : (true : Bool) = false := congrArg (fun k ↦ k PUnit.unit) sq.fac_right
  exact Bool.noConfusion hfalse

end RelativeQuillenMonoidAndOrbits

end MorphismProperty

namespace Limits

section CartesianRetract

variable {C : Type u} [Category.{v} C]

/-- An object `X` in `C` is a retract of a Cartesian power of `A` indexed by some `ι : Type v`. -/
def IsRetractOfPower [HasProducts.{v} C] (A X : C) : Prop :=
  ∃ ι : Type v, Nonempty (Retract X (∏ᶜ fun _ : ι ↦ A))

/-- Unfolding equivalence for `IsRetractOfPower`. -/
lemma isRetractOfPower_iff [HasProducts.{v} C] (A X : C) :
    IsRetractOfPower A X ↔ ∃ ι : Type v, Nonempty (Retract X (∏ᶜ fun _ : ι ↦ A)) :=
  Iff.rfl

/-- Every object `A` is a retract of a Cartesian power of itself (indexed by `PUnit.{v + 1}`). -/
lemma isRetractOfPower_self [HasProducts.{v} C] (A : C) :
    IsRetractOfPower A A :=
  ⟨PUnit.{v + 1}, ⟨{
    i := Pi.lift fun _ ↦ 𝟙 A
    r := Pi.π (fun _ : PUnit.{v + 1} ↦ A) PUnit.unit
    retract := Pi.lift_comp_π _ _ }⟩⟩

/-- Every Cartesian power `∏ᶜ fun _ : ι ↦ A` is trivially a retract of a Cartesian power of `A`. -/
lemma isRetractOfPower_pi [HasProducts.{v} C] (A : C) (ι : Type v) :
    IsRetractOfPower A (∏ᶜ fun _ : ι ↦ A) :=
  ⟨ι, ⟨Retract.refl _⟩⟩

/-- Being a retract of a Cartesian power of `A` is closed under retracts. -/
lemma isRetractOfPower_of_retract [HasProducts.{v} C] {A X Y : C}
    (hXY : Nonempty (Retract X Y)) (hY : IsRetractOfPower A Y) :
    IsRetractOfPower A X := by
  obtain ⟨r₁⟩ := hXY
  obtain ⟨ι, ⟨r₂⟩⟩ := hY
  exact ⟨ι, ⟨r₁.trans r₂⟩⟩

/-- Being a retract of a Cartesian power is transitive. -/
theorem isRetractOfPower_trans [HasProducts.{v} C] {A B X : C}
    (hAB : IsRetractOfPower A B) (hBX : IsRetractOfPower B X) :
    IsRetractOfPower A X := by
  obtain ⟨ι₁, ⟨r₁⟩⟩ := hAB
  obtain ⟨ι₂, ⟨r₂⟩⟩ := hBX
  refine ⟨ι₂ × ι₁, ⟨{
    i := r₂.i ≫ Pi.lift fun p ↦ Pi.π (fun _ : ι₂ ↦ B) p.1 ≫ r₁.i ≫ Pi.π (fun _ : ι₁ ↦ A) p.2
    r := Pi.lift (fun j ↦ (Pi.lift fun i ↦ Pi.π (fun _ : ι₂ × ι₁ ↦ A) (j, i)) ≫ r₁.r) ≫ r₂.r
    retract := ?_ }⟩⟩
  have hmid :
      (Pi.lift fun p : ι₂ × ι₁ ↦ Pi.π (fun _ : ι₂ ↦ B) p.1 ≫ r₁.i ≫ Pi.π (fun _ : ι₁ ↦ A) p.2) ≫
        Pi.lift (fun j : ι₂ ↦ (Pi.lift fun i : ι₁ ↦ Pi.π (fun _ : ι₂ × ι₁ ↦ A) (j, i)) ≫ r₁.r) =
      𝟙 (∏ᶜ fun _ : ι₂ ↦ B) := by
    refine Pi.hom_ext _ _ fun j ↦ ?_
    have hinner :
        (Pi.lift fun p : ι₂ × ι₁ ↦ Pi.π (fun _ : ι₂ ↦ B) p.1 ≫ r₁.i ≫ Pi.π (fun _ : ι₁ ↦ A) p.2) ≫
          Pi.lift (fun i : ι₁ ↦ Pi.π (fun _ : ι₂ × ι₁ ↦ A) (j, i)) =
        Pi.π (fun _ : ι₂ ↦ B) j ≫ r₁.i := by
      refine Pi.hom_ext _ _ fun i ↦ ?_
      rw [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π, Category.assoc]
    rw [Category.assoc, Pi.lift_comp_π, ← Category.assoc, hinner, Category.assoc, r₁.retract,
      Category.comp_id, Category.id_comp]
  rw [Category.assoc, ← Category.assoc (Pi.lift _), hmid, Category.id_comp, r₂.retract]

/-- Any terminal object is a retract of the empty Cartesian power of `A`. -/
lemma isRetractOfPower_terminal [HasTerminal C] [HasProducts.{v} C] (A : C) :
    IsRetractOfPower A (⊤_ C) :=
  ⟨PEmpty.{v + 1}, ⟨{
    i := Pi.lift fun e ↦ PEmpty.elim e
    r := terminal.from _
    retract := terminal.hom_ext _ _ }⟩⟩

/-- Lifting against `terminal.from A` passes to any Cartesian power
`terminal.from (∏ᶜ fun _ ↦ A)`. -/
theorem hasLiftingProperty_terminal_from_pi [HasTerminal C] {U V A : C} (f : U ⟶ V)
    {ι : Type w} [HasProduct (fun _ : ι ↦ A)] [HasLiftingProperty f (terminal.from A)] :
    HasLiftingProperty f (terminal.from (∏ᶜ fun _ : ι ↦ A)) where
  sq_hasLift {t _} _ := by
    let sqi (i : ι) : CommSq (t ≫ Pi.π (fun _ : ι ↦ A) i) f (terminal.from A)
        (terminal.from V) := ⟨terminal.hom_ext _ _⟩
    exact ⟨⟨{
      l := Pi.lift fun i ↦ (sqi i).lift
      fac_left := Pi.hom_ext _ _ fun i ↦ by
        rw [Category.assoc, Pi.lift_comp_π]
        exact (sqi i).fac_left
      fac_right := terminal.hom_ext _ _ }⟩⟩

/-- **Retracts of Cartesian powers**: in a category with a terminal object `⊤_ C` and a Cartesian
power `∏ᶜ fun _ : ι ↦ A`, if `X` is a retract of `∏ᶜ fun _ : ι ↦ A`, then `terminal.from X` lies
in `(single (terminal.from A)).llp.rlp`. -/
theorem terminal_from_mem_llp_rlp_of_retract_power [HasTerminal C] {A X : C} {ι : Type w}
    [HasProduct (fun _ : ι ↦ A)] (h : Nonempty (Retract X (∏ᶜ fun _ : ι ↦ A))) :
    (single (terminal.from A)).llp.rlp (terminal.from X) := by
  obtain ⟨r⟩ := h
  have hprod : (single (terminal.from A)).llp.rlp (terminal.from (∏ᶜ fun _ : ι ↦ A)) := by
    intro U V f hf
    have : HasLiftingProperty f (terminal.from A) := hf (terminal.from A) (prop_single _)
    exact hasLiftingProperty_terminal_from_pi f
  refine (single (terminal.from A)).llp.rlp.of_retract ?_ hprod
  exact
    { i := Arrow.homMk r.i (𝟙 _) (terminal.hom_ext _ _)
      r := Arrow.homMk r.r (𝟙 _) (terminal.hom_ext _ _)
      retract := by ext <;> simp [r.retract] }

/-- **Retracts of Cartesian powers**: in a category `C` with terminal object `⊤_ C` and `v`-small
products, `terminal.from X ∈ (single (terminal.from A)).llp.rlp` if and only if `X` is a retract
of a Cartesian power of `A`. -/
theorem terminal_from_mem_llp_rlp_iff_isRetractOfPower [HasTerminal C] [HasProducts.{v} C]
    (A X : C) :
    (single (terminal.from A)).llp.rlp (terminal.from X) ↔ IsRetractOfPower A X := by
  refine ⟨fun hX ↦ ⟨X ⟶ A, ?_⟩, fun ⟨ι, h⟩ ↦ terminal_from_mem_llp_rlp_of_retract_power h⟩
  let ι := X ⟶ A
  let prodA : C := ∏ᶜ fun _ : ι ↦ A
  let diag : X ⟶ prodA := Pi.lift fun f ↦ f
  have hdiag : (single (terminal.from A)).llp diag := by
    intro Y Z p hp
    cases hp
    refine ⟨fun {t b} _ ↦ ⟨⟨{
      l := Pi.π (fun _ : ι ↦ A) t
      fac_left := by simp only [diag, Pi.lift_comp_π]
      fac_right := terminal.hom_ext _ _ }⟩⟩⟩
  have : HasLiftingProperty diag (terminal.from X) := hX diag hdiag
  have sq : CommSq (𝟙 X) diag (terminal.from X) (terminal.from prodA) := ⟨terminal.hom_ext _ _⟩
  exact ⟨{ i := diag, r := sq.lift, retract := sq.fac_left }⟩

private lemma not_isRetractOfPower_punit_bool :
    ¬ IsRetractOfPower (PUnit : Type 0) (Bool : Type 0) := by
  rintro ⟨ι, ⟨r⟩⟩
  let t : (PUnit : Type 0) ⟶ Bool := TypeCat.ofHom (fun _ ↦ true)
  let f : (PUnit : Type 0) ⟶ Bool := TypeCat.ofHom (fun _ ↦ false)
  have htf : t ≫ r.i = f ≫ r.i := Pi.hom_ext _ _ fun _ ↦ by ext
  have htf' : t = f := by
    calc
      t = t ≫ r.i ≫ r.r := by rw [r.retract, Category.comp_id]
      _ = (t ≫ r.i) ≫ r.r := (Category.assoc _ _ _).symm
      _ = (f ≫ r.i) ≫ r.r := by rw [htf]
      _ = f ≫ r.i ≫ r.r := Category.assoc _ _ _
      _ = f := by rw [r.retract, Category.comp_id]
  exact Bool.noConfusion (congrArg (fun k ↦ k PUnit.unit) htf')

-- Non-vacuity and sharpness examples on `Type 0`: `Bool` is a retract of a Cartesian power of
-- `Bool`, whereas `Bool` is not a retract of any Cartesian power of `PUnit`.
example : IsRetractOfPower (Bool : Type 0) (Bool : Type 0) :=
  isRetractOfPower_self _

example :
    (single (terminal.from (Bool : Type 0))).llp.rlp (terminal.from (Bool : Type 0)) :=
  (terminal_from_mem_llp_rlp_iff_isRetractOfPower _ _).mpr (isRetractOfPower_self _)

example : ¬ IsRetractOfPower (PUnit : Type 0) (Bool : Type 0) :=
  not_isRetractOfPower_punit_bool

example :
    ¬ (single (terminal.from (PUnit : Type 0))).llp.rlp (terminal.from (Bool : Type 0)) := by
  intro h
  exact not_isRetractOfPower_punit_bool
    ((terminal_from_mem_llp_rlp_iff_isRetractOfPower _ _).mp h)

end CartesianRetract

end Limits

end CategoryTheory

end PaperLib
