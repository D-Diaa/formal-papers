module

public import PaperLib.Algebra.Band.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Data.Int.Basic

/-!
# Canonical Examples of Bands and Idylls

This module constructs the five standard families of bands and idylls on genuine mathematical
carriers:

1. **Commutative rings and fields**: `Band.ofCommRing` equips any `CommRing R` with the null set
   `{s | s.sum = 0}` (`Band.eps R = -1`), and `IsIdyll.ofField` upgrades any `Field K` to
   `Band.IsIdyll K`.
2. **Krasner band $\mathbb{K}$ (`KrasnerBand`)**: the two-element idyll `{0, 1}` with `eps = 1`
   whose null set consists of multisets not containing a unique `1`.
3. **Tropical band $\mathbb{T}$ (`TropicalBand`)**: `ℝ≥0` as a `CommGroupWithZero` and
   `LinearOrder` with `eps = 1` whose null set consists of multisets where every nonzero element
   is attained or exceeded elsewhere in the multiset.
4. **Sign band $\mathbb{S}$ (`SignType`)**: `Band.instSignType` and `IsIdyll.instSignType` on
   `SignType` (`{-1, 0, 1}`), with `eps = -1` and null set `{s | 1 ∈ s ↔ -1 ∈ s}`.
5. **Triangular hyperfield $\mathbb{T}_2$ (`TriangularBand`)**: `ℝ≥0` as a `CommGroupWithZero`
   and `LinearOrder` with `eps = 1` whose null set consists of multisets satisfying the triangle
   inequality `∀ a ∈ s, a ≤ (s.erase a).sum`.

Concrete positive and negative benchmark theorems verify non-vacuity and sharpness on each
example.

## Main declarations

- `Band.ofCommRing`, `eps_ofCommRing`, `isNullFamily_ofCommRing_iff`, `IsIdyll.ofField`:
  band and idyll instances for commutative rings and fields.
- `KrasnerBand`, `eps_krasnerBand`: the two-element Krasner idyll.
- `TropicalBand`, `TropicalBand.ext`, `TropicalBand.val_zero`, `TropicalBand.val_one`,
  `TropicalBand.val_mul`, `TropicalBand.val_inv`, `eps_tropicalBand`: the tropical idyll.
- `Band.instSignType`, `IsIdyll.instSignType`, `eps_signType`: the sign idyll.
- `TriangularBand`, `TriangularBand.ext`, `TriangularBand.val_zero`, `TriangularBand.val_one`,
  `TriangularBand.val_mul`, `TriangularBand.val_inv`, `eps_triangularBand`: the triangular idyll.
-/

@[expose] public section

section CommRingAndField

private theorem multiset_sum_map_mul_left {R : Type*} [CommRing R] (a : R) (s : Multiset R) :
    (s.map (a * ·)).sum = a * s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih => simp [ih, mul_add]

/-- Every commutative ring `R` carries a canonical band structure with `nullSet = {s | s.sum = 0}`.
-/
instance Band.ofCommRing (R : Type*) [CommRing R] : Band R where
  toCommMonoidWithZero := inferInstance
  nullSet := {s | s.sum = 0}
  zero_mem_nullSet := Multiset.sum_zero
  zero_cons_mem_nullSet s := by simp
  add_mem_nullSet s t hs ht := by
    simp only [Set.mem_ofPred_eq] at hs ht ⊢
    simp [hs, ht]
  mul_mem_nullSet a s hs := by
    simp only [Set.mem_ofPred_eq] at hs ⊢
    rw [multiset_sum_map_mul_left, hs, mul_zero]
  existsUnique_add_mem_nullSet a := by
    refine ⟨-a, by simp, fun b hb ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, Multiset.insert_eq_cons, Multiset.sum_cons,
      Multiset.sum_singleton] at hb
    exact eq_neg_of_add_eq_zero_right hb

/-- In the canonical band of a commutative ring `R`, `Band.eps R = -1`. -/
@[simp]
theorem eps_ofCommRing (R : Type*) [CommRing R] : Band.eps R = -1 :=
  Band.eps_eq_iff.mpr (by simp [Band.nullSet])

/-- In the canonical band of a commutative ring `R`, a finite family is null if and only if its
sum vanishes. -/
theorem isNullFamily_ofCommRing_iff {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → R) : Band.IsNullFamily s f ↔ ∑ i ∈ s, f i = 0 := by
  change (s.val.map f).sum = 0 ↔ ∑ i ∈ s, f i = 0
  rw [Finset.sum_eq_multiset_sum]

/-- Every field `K` is an idyll under its canonical ring band structure. -/
instance IsIdyll.ofField (K : Type*) [Field K] : Band.IsIdyll K where
  isUnit_of_ne_zero _ ha := Ne.isUnit ha

end CommRingAndField

section Krasner

/-- The two-element Krasner band `𝕂 = {0, 1}`. -/
inductive KrasnerBand : Type
  | zero : KrasnerBand
  | one : KrasnerBand
  deriving DecidableEq

namespace KrasnerBand

instance : Fintype KrasnerBand :=
  Fintype.ofEquiv Bool
    ⟨fun b ↦ if b then .one else .zero,
      fun | .zero => false | .one => true,
      fun b ↦ by cases b <;> rfl,
      fun a ↦ by cases a <;> rfl⟩

instance : Zero KrasnerBand := ⟨.zero⟩

instance : One KrasnerBand := ⟨.one⟩

/-- Definitional identification of `KrasnerBand.zero` with `0`. -/
theorem zero_eq : KrasnerBand.zero = 0 := rfl

/-- Definitional identification of `KrasnerBand.one` with `1`. -/
theorem one_eq : KrasnerBand.one = 1 := rfl

instance : Mul KrasnerBand :=
  ⟨fun a b ↦ match a, b with
    | .one, .one => .one
    | _, _ => .zero⟩

instance : Inv KrasnerBand := ⟨id⟩

instance : CommGroupWithZero KrasnerBand where
  mul_zero a := by cases a <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  one_mul a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  exists_pair_ne := ⟨0, 1, by decide⟩
  inv_zero := rfl
  mul_inv_cancel a ha := by
    cases a
    · exact absurd rfl ha
    · rfl

instance : Band KrasnerBand where
  nullSet := {s | (s.filter (· = 1)).card ≠ 1}
  zero_mem_nullSet := by simp
  zero_cons_mem_nullSet s := by
    simp only [Set.mem_ofPred_eq, ne_eq, Multiset.filter_cons]
    have h01 : ¬ ((0 : KrasnerBand) = 1) := by decide
    simp [h01]
  add_mem_nullSet s t hs ht := by
    simp only [Set.mem_ofPred_eq, Multiset.filter_add, Multiset.card_add] at hs ht ⊢
    omega
  mul_mem_nullSet a s hs := by
    cases a
    · have h0 : (s.map (KrasnerBand.zero * ·)).filter (· = 1) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro x hx
        rcases Multiset.mem_map.mp hx with ⟨y, _, rfl⟩
        cases y <;> decide
      change (Multiset.filter (· = 1) (s.map (KrasnerBand.zero * ·))).card ≠ 1
      rw [h0, Multiset.card_zero]
      decide
    · simpa [one_eq] using hs
  existsUnique_add_mem_nullSet a := by
    cases a
    · refine ⟨0, by decide, fun b hb ↦ ?_⟩
      cases b
      · rfl
      · exfalso; exact hb (by decide)
    · refine ⟨1, by decide, fun b hb ↦ ?_⟩
      cases b
      · exfalso; exact hb (by decide)
      · rfl

instance : Band.IsIdyll KrasnerBand where
  isUnit_of_ne_zero _ ha := Ne.isUnit ha

end KrasnerBand

/-- In the Krasner band `KrasnerBand`, `Band.eps KrasnerBand = 1`. -/
@[simp]
theorem eps_krasnerBand : Band.eps KrasnerBand = 1 :=
  Band.eps_eq_iff.mpr (by simp [Band.nullSet])

end Krasner

section Tropical

/-- The tropical band `𝕋 = ℝ≥0` under ordinary multiplication and order. -/
@[ext]
structure TropicalBand : Type where
  /-- Underlying nonnegative real value. -/
  val : NNReal

namespace TropicalBand

instance : Zero TropicalBand := ⟨⟨0⟩⟩

instance : One TropicalBand := ⟨⟨1⟩⟩

instance : Mul TropicalBand := ⟨fun a b ↦ ⟨a.val * b.val⟩⟩

noncomputable instance : Inv TropicalBand := ⟨fun a ↦ ⟨a.val⁻¹⟩⟩

/-- Underlying value of `0 : TropicalBand`. -/
@[simp]
theorem val_zero : (0 : TropicalBand).val = 0 := rfl

/-- Underlying value of `1 : TropicalBand`. -/
@[simp]
theorem val_one : (1 : TropicalBand).val = 1 := rfl

/-- Underlying value of `a * b` in `TropicalBand`. -/
@[simp]
theorem val_mul (a b : TropicalBand) : (a * b).val = a.val * b.val := rfl

/-- Underlying value of `a⁻¹` in `TropicalBand`. -/
@[simp]
theorem val_inv (a : TropicalBand) : (a⁻¹).val = a.val⁻¹ := rfl

noncomputable instance : LinearOrder TropicalBand where
  le a b := a.val ≤ b.val
  lt a b := a.val < b.val
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h1 h2 := TropicalBand.ext (le_antisymm h1 h2)
  le_total a b := le_total a.val b.val
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  toDecidableLE a b := inferInstanceAs (Decidable (a.val ≤ b.val))
  toDecidableEq a b :=
    decidable_of_iff (a.val = b.val) ⟨TropicalBand.ext, congrArg TropicalBand.val⟩

private theorem le_iff_val_le {a b : TropicalBand} : a ≤ b ↔ a.val ≤ b.val := Iff.rfl

noncomputable instance : CommGroupWithZero TropicalBand where
  mul_zero a := TropicalBand.ext (mul_zero a.val)
  zero_mul a := TropicalBand.ext (zero_mul a.val)
  mul_one a := TropicalBand.ext (mul_one a.val)
  one_mul a := TropicalBand.ext (one_mul a.val)
  mul_assoc a b c := TropicalBand.ext (mul_assoc a.val b.val c.val)
  mul_comm a b := TropicalBand.ext (mul_comm a.val b.val)
  exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg TropicalBand.val h)⟩
  inv_zero := TropicalBand.ext inv_zero
  mul_inv_cancel a ha := TropicalBand.ext (mul_inv_cancel₀ fun h ↦ ha (TropicalBand.ext h))

noncomputable instance : Band TropicalBand where
  nullSet := {s | ∀ a ∈ s, a ≠ 0 → ∃ b ∈ s.erase a, a ≤ b}
  zero_mem_nullSet := by simp
  zero_cons_mem_nullSet s := by
    simp only [Set.mem_ofPred_eq, Multiset.mem_cons]
    constructor
    · intro h a ha ha0
      obtain ⟨b, hb, hab⟩ := h a (Or.inr ha) ha0
      rw [Multiset.erase_cons_tail _ (Ne.symm ha0), Multiset.mem_cons] at hb
      rcases hb with rfl | hb
      · exfalso
        exact ha0 (TropicalBand.ext (le_antisymm hab bot_le))
      · exact ⟨b, hb, hab⟩
    · intro h a ha ha0
      rcases ha with rfl | ha
      · exact absurd rfl ha0
      · obtain ⟨b, hb, hab⟩ := h a ha ha0
        rw [Multiset.erase_cons_tail s (Ne.symm ha0)]
        exact ⟨b, Multiset.mem_cons_of_mem hb, hab⟩
  add_mem_nullSet s t hs ht := by
    simp only [Set.mem_ofPred_eq, Multiset.mem_add] at hs ht ⊢
    rintro a (ha | ha) ha0
    · obtain ⟨b, hb, hab⟩ := hs a ha ha0
      refine ⟨b, ?_, hab⟩
      rw [Multiset.erase_add_left_pos t ha, Multiset.mem_add]
      exact Or.inl hb
    · obtain ⟨b, hb, hab⟩ := ht a ha ha0
      refine ⟨b, ?_, hab⟩
      rw [Multiset.erase_add_right_pos s ha, Multiset.mem_add]
      exact Or.inr hb
  mul_mem_nullSet c s hs := by
    simp only [Set.mem_ofPred_eq, Multiset.mem_map] at hs ⊢
    rintro x ⟨a, ha, rfl⟩ hca
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hca (mul_zero c)
    obtain ⟨b, hb, hab⟩ := hs a ha ha0
    refine ⟨c * b, ?_, ?_⟩
    · have hsdecomp : s.map (c * ·) = (c * a) ::ₘ (s.erase a).map (c * ·) := by
        conv_lhs => rw [← Multiset.cons_erase ha, Multiset.map_cons]
      rw [hsdecomp, Multiset.erase_cons_head]
      exact Multiset.mem_map.mpr ⟨b, hb, rfl⟩
    · change c.val * a.val ≤ c.val * b.val
      exact mul_le_mul_of_nonneg_left hab (NNReal.coe_nonneg c.val)
  existsUnique_add_mem_nullSet a := by
    refine ⟨a, ?_, fun b hb ↦ ?_⟩
    · simp only [Set.mem_ofPred_eq, Multiset.insert_eq_cons, Multiset.mem_cons,
        Multiset.mem_singleton]
      rintro x (rfl | rfl) _
      · exact ⟨x, by simp, le_rfl⟩
      · exact ⟨x, by simp, le_rfl⟩
    · simp only [Set.mem_ofPred_eq, Multiset.insert_eq_cons] at hb
      by_cases ha0 : a = 0
      · subst ha0
        by_contra hb0
        obtain ⟨c, hc, hbc⟩ := hb b (by simp) hb0
        have hcb0 : c = 0 := by
          rw [Multiset.erase_cons_tail _ (Ne.symm hb0), Multiset.erase_singleton] at hc
          simpa using hc
        subst hcb0
        exact hb0 (TropicalBand.ext (le_antisymm hbc bot_le))
      · obtain ⟨c, hc, hac⟩ := hb a (by simp) ha0
        have hcb : c = b := by simpa using hc
        subst hcb
        have hc0 : c ≠ 0 := fun h ↦ ha0 (TropicalBand.ext (le_antisymm (h ▸ hac) bot_le))
        obtain ⟨d, hd, hcd⟩ := hb c (by simp) hc0
        have hda : d = a := by
          rw [← Multiset.insert_eq_cons, Multiset.pair_comm, Multiset.insert_eq_cons,
            Multiset.erase_cons_head, Multiset.mem_singleton] at hd
          exact hd
        subst hda
        exact le_antisymm hcd hac

instance : Band.IsIdyll TropicalBand where
  isUnit_of_ne_zero _ ha := Ne.isUnit ha

end TropicalBand

/-- In the tropical band `TropicalBand`, `Band.eps TropicalBand = 1`. -/
@[simp]
theorem eps_tropicalBand : Band.eps TropicalBand = 1 :=
  Band.eps_eq_iff.mpr (by
    simp only [Band.nullSet, Set.mem_ofPred_eq, Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton]
    rintro a (rfl | rfl) _ <;> exact ⟨1, by simp, le_rfl⟩)

end Tropical

section Sign

/-- The sign band `𝕊 = {-1, 0, 1}` on `SignType`, where a multiset is null iff `1` and `-1`
either both appear or both fail to appear. -/
instance Band.instSignType : Band SignType where
  toCommMonoidWithZero := inferInstance
  nullSet := {s | ((1 : SignType) ∈ s ↔ (-1 : SignType) ∈ s)}
  zero_mem_nullSet := by simp
  zero_cons_mem_nullSet s := by simp
  add_mem_nullSet s t hs ht := by
    simp only [Set.mem_ofPred_eq, Multiset.mem_add] at hs ht ⊢
    tauto
  mul_mem_nullSet a s hs := by
    cases a
    · simp only [Set.mem_ofPred_eq, SignType.zero_eq_zero, Multiset.mem_map]
      constructor <;> rintro ⟨x, _, hx⟩ <;> simp at hx
    · simp only [Set.mem_ofPred_eq, SignType.neg_eq_neg_one, Multiset.mem_map] at hs ⊢
      constructor
      · rintro ⟨x, hx, h⟩
        have hx' : x = -1 := by cases x <;> simp_all
        subst hx'
        exact ⟨1, hs.mpr hx, by decide⟩
      · rintro ⟨x, hx, h⟩
        have hx' : x = 1 := by cases x <;> simp_all
        subst hx'
        exact ⟨-1, hs.mp hx, by decide⟩
    · simpa [SignType.pos_eq_one] using hs
  existsUnique_add_mem_nullSet a := by
    refine ⟨-a, ?_, fun b hb ↦ ?_⟩
    · cases a <;> simp [SignType.zero_eq_zero, SignType.neg_eq_neg_one, SignType.pos_eq_one]
    · cases a <;> cases b <;> simp_all [SignType.zero_eq_zero, SignType.neg_eq_neg_one,
        SignType.pos_eq_one]

/-- `SignType` is an idyll under its canonical sign band structure. -/
instance IsIdyll.instSignType : Band.IsIdyll SignType where
  isUnit_of_ne_zero _ ha := Ne.isUnit ha

/-- In the sign band `SignType`, `Band.eps SignType = -1`. -/
@[simp]
theorem eps_signType : Band.eps SignType = -1 :=
  Band.eps_eq_iff.mpr (by simp [Band.nullSet])

end Sign

section Triangular

/-- Viro's triangular hyperfield `𝕋₂ = ℝ≥0` as a band under ordinary multiplication and order. -/
@[ext]
structure TriangularBand : Type where
  /-- Underlying nonnegative real value. -/
  val : NNReal

namespace TriangularBand

instance : Zero TriangularBand := ⟨⟨0⟩⟩

instance : One TriangularBand := ⟨⟨1⟩⟩

instance : Add TriangularBand := ⟨fun a b ↦ ⟨a.val + b.val⟩⟩

instance : Mul TriangularBand := ⟨fun a b ↦ ⟨a.val * b.val⟩⟩

noncomputable instance : Inv TriangularBand := ⟨fun a ↦ ⟨a.val⁻¹⟩⟩

/-- Underlying value of `0 : TriangularBand`. -/
@[simp]
theorem val_zero : (0 : TriangularBand).val = 0 := rfl

/-- Underlying value of `1 : TriangularBand`. -/
@[simp]
theorem val_one : (1 : TriangularBand).val = 1 := rfl

/-- Underlying value of `a * b` in `TriangularBand`. -/
@[simp]
theorem val_mul (a b : TriangularBand) : (a * b).val = a.val * b.val := rfl

/-- Underlying value of `a⁻¹` in `TriangularBand`. -/
@[simp]
theorem val_inv (a : TriangularBand) : (a⁻¹).val = a.val⁻¹ := rfl

@[simp]
private theorem val_add (a b : TriangularBand) : (a + b).val = a.val + b.val := rfl

instance : AddCommMonoid TriangularBand where
  add_assoc a b c := TriangularBand.ext (add_assoc a.val b.val c.val)
  zero_add a := TriangularBand.ext (zero_add a.val)
  add_zero a := TriangularBand.ext (add_zero a.val)
  add_comm a b := TriangularBand.ext (add_comm a.val b.val)
  nsmul := nsmulRec

noncomputable instance : LinearOrder TriangularBand where
  le a b := a.val ≤ b.val
  lt a b := a.val < b.val
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h1 h2 := TriangularBand.ext (le_antisymm h1 h2)
  le_total a b := le_total a.val b.val
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  toDecidableLE a b := inferInstanceAs (Decidable (a.val ≤ b.val))
  toDecidableEq a b :=
    decidable_of_iff (a.val = b.val) ⟨TriangularBand.ext, congrArg TriangularBand.val⟩

noncomputable instance : CommGroupWithZero TriangularBand where
  mul_zero a := TriangularBand.ext (mul_zero a.val)
  zero_mul a := TriangularBand.ext (zero_mul a.val)
  mul_one a := TriangularBand.ext (mul_one a.val)
  one_mul a := TriangularBand.ext (one_mul a.val)
  mul_assoc a b c := TriangularBand.ext (mul_assoc a.val b.val c.val)
  mul_comm a b := TriangularBand.ext (mul_comm a.val b.val)
  exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg TriangularBand.val h)⟩
  inv_zero := TriangularBand.ext inv_zero
  mul_inv_cancel a ha := TriangularBand.ext (mul_inv_cancel₀ fun h ↦ ha (TriangularBand.ext h))

private theorem bot_le_band (a : TriangularBand) : (0 : TriangularBand) ≤ a :=
  NNReal.coe_nonneg a.val

private theorem le_self_add_band (a b : TriangularBand) : a ≤ a + b :=
  le_self_add (a := a.val) (b := b.val)

private theorem mul_sum_band (c : TriangularBand) (s : Multiset TriangularBand) :
    (s.map (c * ·)).sum = c * s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih]
    exact TriangularBand.ext (mul_add c.val x.val s.sum.val).symm

noncomputable instance : Band TriangularBand where
  nullSet := {s | ∀ a ∈ s, a ≤ (s.erase a).sum}
  zero_mem_nullSet := by simp
  zero_cons_mem_nullSet s := by
    simp only [Set.mem_ofPred_eq, Multiset.mem_cons]
    constructor
    · intro h a ha
      by_cases ha0 : a = 0
      · subst ha0; exact bot_le_band _
      · have h' := h a (Or.inr ha)
        rwa [Multiset.erase_cons_tail _ (Ne.symm ha0), Multiset.sum_cons, zero_add] at h'
    · intro h a ha
      rcases ha with rfl | ha
      · exact bot_le_band _
      · by_cases ha0 : a = 0
        · subst ha0; exact bot_le_band _
        · rw [Multiset.erase_cons_tail _ (Ne.symm ha0), Multiset.sum_cons, zero_add]
          exact h a ha
  add_mem_nullSet s t hs ht := by
    simp only [Set.mem_ofPred_eq, Multiset.mem_add] at hs ht ⊢
    rintro a (ha | ha)
    · rw [Multiset.erase_add_left_pos t ha, Multiset.sum_add]
      exact le_trans (hs a ha) (le_self_add_band _ _)
    · rw [Multiset.erase_add_right_pos s ha, Multiset.sum_add, add_comm s.sum]
      exact le_trans (ht a ha) (le_self_add_band _ _)
  mul_mem_nullSet c s hs := by
    simp only [Set.mem_ofPred_eq, Multiset.mem_map] at hs ⊢
    rintro x ⟨a, ha, rfl⟩
    have hsdecomp : s.map (c * ·) = (c * a) ::ₘ (s.erase a).map (c * ·) := by
      conv_lhs => rw [← Multiset.cons_erase ha, Multiset.map_cons]
    rw [hsdecomp, Multiset.erase_cons_head, mul_sum_band]
    change c.val * a.val ≤ c.val * (s.erase a).sum.val
    exact mul_le_mul_of_nonneg_left (hs a ha) (NNReal.coe_nonneg c.val)
  existsUnique_add_mem_nullSet a := by
    refine ⟨a, ?_, fun b hb ↦ ?_⟩
    · simp only [Set.mem_ofPred_eq, Multiset.insert_eq_cons, Multiset.mem_cons,
        Multiset.mem_singleton]
      rintro x (rfl | rfl) <;>
        rw [Multiset.erase_cons_head, Multiset.sum_singleton]
    · simp only [Set.mem_ofPred_eq, Multiset.insert_eq_cons] at hb
      have h1 : a ≤ b := by simpa using hb a (by simp)
      have h2 : b ≤ a := by
        have hba := hb b (by simp)
        rw [← Multiset.insert_eq_cons, Multiset.pair_comm, Multiset.insert_eq_cons,
          Multiset.erase_cons_head, Multiset.sum_singleton] at hba
        exact hba
      exact le_antisymm h2 h1

instance : Band.IsIdyll TriangularBand where
  isUnit_of_ne_zero _ ha := Ne.isUnit ha

end TriangularBand

/-- In the triangular band `TriangularBand`, `Band.eps TriangularBand = 1`. -/
@[simp]
theorem eps_triangularBand : Band.eps TriangularBand = 1 :=
  Band.eps_eq_iff.mpr (by
    simp only [Band.nullSet, Set.mem_ofPred_eq, Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton]
    rintro a (rfl | rfl) <;>
      rw [Multiset.erase_cons_head, Multiset.sum_singleton])

end Triangular

section Benchmarks

/-- Positive benchmark: `{1, 1}` is null in `KrasnerBand`. -/
theorem krasnerBand_pair_one_mem_nullSet :
    ({(1 : KrasnerBand), 1} : Multiset KrasnerBand) ∈ Band.nullSet := by
  change (Multiset.filter (· = 1) ({(1 : KrasnerBand), 1} : Multiset KrasnerBand)).card ≠ 1
  decide

/-- Negative benchmark: `{0, 1}` is not null in `KrasnerBand`. -/
theorem krasnerBand_zero_one_not_mem_nullSet :
    ({(0 : KrasnerBand), 1} : Multiset KrasnerBand) ∉ Band.nullSet := by
  change ¬ ((Multiset.filter (· = 1) ({(0 : KrasnerBand), 1} : Multiset KrasnerBand)).card ≠ 1)
  decide

/-- Positive benchmark: `{2, 2, 1}` is null in `TropicalBand` (maximum attained twice). -/
theorem tropicalBand_two_two_one_mem_nullSet :
    ({⟨2⟩, ⟨2⟩, ⟨1⟩} : Multiset TropicalBand) ∈ Band.nullSet := by
  simp only [Band.nullSet, Set.mem_ofPred_eq, Multiset.insert_eq_cons, Multiset.mem_cons,
    Multiset.mem_singleton]
  rintro a (rfl | rfl | rfl) _
  · exact ⟨⟨2⟩, by simp, le_rfl⟩
  · exact ⟨⟨2⟩, by simp, le_rfl⟩
  · refine ⟨⟨2⟩, by simp, ?_⟩
    change (1 : NNReal) ≤ 2
    norm_num

/-- Negative benchmark: `{2, 1, 1}` is not null in `TropicalBand` (unique maximum `2`). -/
theorem tropicalBand_two_one_one_not_mem_nullSet :
    ({⟨2⟩, ⟨1⟩, ⟨1⟩} : Multiset TropicalBand) ∉ Band.nullSet := by
  intro h
  have h2 : (⟨2⟩ : TropicalBand) ≠ 0 := fun he ↦ by
    have := congrArg TropicalBand.val he
    norm_num at this
  obtain ⟨b, hb, hle⟩ := h ⟨2⟩ (by simp) h2
  rw [Multiset.insert_eq_cons, Multiset.erase_cons_head] at hb
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> (change (2 : NNReal) ≤ 1 at hle; norm_num at hle)

/-- Positive benchmark: `{2, 1, 1}` is null in `TriangularBand` (`2 ≤ 1 + 1`). -/
theorem triangularBand_two_one_one_mem_nullSet :
    ({⟨2⟩, ⟨1⟩, ⟨1⟩} : Multiset TriangularBand) ∈ Band.nullSet := by
  simp only [Band.nullSet, Set.mem_ofPred_eq, Multiset.insert_eq_cons, Multiset.mem_cons,
    Multiset.mem_singleton]
  rintro a (rfl | rfl | rfl)
  · rw [Multiset.erase_cons_head, Multiset.sum_cons, Multiset.sum_singleton]
    change (2 : NNReal) ≤ 1 + 1
    norm_num
  · have h21 : (⟨2⟩ : TriangularBand) ≠ ⟨1⟩ := fun h ↦ by
      have := congrArg TriangularBand.val h
      norm_num at this
    rw [Multiset.erase_cons_tail _ h21, Multiset.erase_cons_head,
      Multiset.sum_cons, Multiset.sum_singleton]
    change (1 : NNReal) ≤ 2 + 1
    norm_num
  · have h21 : (⟨2⟩ : TriangularBand) ≠ ⟨1⟩ := fun h ↦ by
      have := congrArg TriangularBand.val h
      norm_num at this
    rw [Multiset.erase_cons_tail _ h21, Multiset.erase_cons_head,
      Multiset.sum_cons, Multiset.sum_singleton]
    change (1 : NNReal) ≤ 2 + 1
    norm_num

/-- Negative benchmark: `{3, 1, 1}` is not null in `TriangularBand` (`3 > 1 + 1`). -/
theorem triangularBand_three_one_one_not_mem_nullSet :
    ({⟨3⟩, ⟨1⟩, ⟨1⟩} : Multiset TriangularBand) ∉ Band.nullSet := by
  intro h
  have h3 := h ⟨3⟩ (by simp)
  rw [Multiset.insert_eq_cons, Multiset.erase_cons_head, Multiset.insert_eq_cons,
    Multiset.sum_cons, Multiset.sum_singleton] at h3
  change (3 : NNReal) ≤ 1 + 1 at h3
  norm_num at h3

/-- Positive benchmark: `{1, 1, -1}` is null in `SignType`. -/
theorem signType_one_one_neg_one_mem_nullSet :
    ({(1 : SignType), 1, -1} : Multiset SignType) ∈ Band.nullSet := by
  change (1 : SignType) ∈ ({(1 : SignType), 1, -1} : Multiset SignType) ↔
    (-1 : SignType) ∈ ({(1 : SignType), 1, -1} : Multiset SignType)
  decide

/-- Negative benchmark: `{1, 1}` is not null in `SignType`. -/
theorem signType_one_one_not_mem_nullSet :
    ({(1 : SignType), 1} : Multiset SignType) ∉ Band.nullSet := by
  change ¬ ((1 : SignType) ∈ ({(1 : SignType), 1} : Multiset SignType) ↔
    (-1 : SignType) ∈ ({(1 : SignType), 1} : Multiset SignType))
  decide

/-- Positive benchmark: `![1, 2, -3]` is a null family in `ℤ`. -/
theorem int_nullFamily_benchmark :
    Band.IsNullFamily (Finset.univ : Finset (Fin 3)) ![1, 2, (-3 : ℤ)] := by
  rw [isNullFamily_ofCommRing_iff]
  decide

/-- Negative benchmark: `![1, 1]` is not a null family in `ℤ`. -/
theorem int_not_nullFamily_benchmark :
    ¬ Band.IsNullFamily (Finset.univ : Finset (Fin 2)) ![1, (1 : ℤ)] := by
  rw [isNullFamily_ofCommRing_iff]
  decide

end Benchmarks
