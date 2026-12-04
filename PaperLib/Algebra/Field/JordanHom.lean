module

public import Mathlib.Algebra.Quaternion
public import TauCeti.Algebra.Field.Equivariant

import PaperLib.Algebra.Field.Basic

/-!
# Jordan Ring Homomorphisms, the Herstein–Jacobson–Rickart Theorem, and Hua's Theorem

A map `f : R → S` between semirings is a *Jordan ring homomorphism* (`IsJordanRingHom f`) if it
preserves `0`, `1`, addition, and the quadratic Jordan product `a * b * a` (`f (a * b * a) =
f a * f b * f a`). Expressing the multiplicative law via `a * b * a` rather than `a ^ 2` gives the
characteristic-free notion of Jordan homomorphism valid even in characteristic `2`.

Over rings, linearizing `a * b * a` yields preservation of the symmetric triple product
`a * b * c + c * b * a` (`IsJordanRingHom.map_mul_add_mul`) and the anticommutator `a * b + b * a`
(`IsJordanRingHom.map_anticommutator`), from which we derive the **Jacobson–Rickart identity**
`(f (a * b) - f a * f b) * (f (a * b) - f b * f a) = 0`
(`IsJordanRingHom.jacobson_rickart_identity`) in arbitrary characteristic. When `S` has no zero
divisors, Brauer's bi-additive subgroup covering argument yields the
**Herstein–Jacobson–Rickart theorem** (`IsJordanRingHom.mul_or_mul_swap_of_noZeroDivisors` and
`isJordanRingHom_iff_ringHom_or_mulOpposite`): every Jordan ring homomorphism `R → S` is either a
ring homomorphism or a ring anti-homomorphism.

For division rings `D` and `E`, **Hua's theorem**
(`AddMonoidHom.isJordanRingHom_of_mul_map_inv_eq_one`
and `AddMonoidHom.eq_ringHom_or_mulOpposite_of_mul_map_inv_eq_one`) shows that any additive map
`f : D →+ E` satisfying `f 1 = 1` and `f x * f x⁻¹ = 1` for all `x ≠ 0` is automatically a Jordan
ring homomorphism—and hence either a ring homomorphism or a ring anti-homomorphism—via Hua's
identity `a - (a⁻¹ + (b⁻¹ - a)⁻¹)⁻¹ = a * b * a`. We also complete Steinberg scalar rigidity for
equivariant additive maps from `TauCeti.Algebra.Field.Equivariant`
(`AddMonoidHom.map_one_ne_zero_of_equivariant`, `AddMonoidHom.mul_comm_of_equivariant`, and
`AddMonoidHom.isJordanRingHom_of_equivariant`) and exhibit quaternion conjugation on `ℍ[ℚ]` as a
genuine Jordan ring homomorphism that is not multiplicative.

## Main declarations
- `IsJordanRingHom`
- `isJordanRingHom_def`
- `isJordanRingHom_iff`
- `IsJordanRingHom.map_zero`
- `IsJordanRingHom.map_one`
- `IsJordanRingHom.map_add`
- `IsJordanRingHom.map_mul_self`
- `IsJordanRingHom.toAddMonoidHom`
- `IsJordanRingHom.coe_toAddMonoidHom`
- `IsJordanRingHom.toAddMonoidHom_apply`
- `IsJordanRingHom.of_isCancelAdd`
- `IsJordanRingHom.id`
- `IsJordanRingHom.comp`
- `IsJordanRingHom.of_ringHomClass`
- `IsJordanRingHom.of_mulOpposite_ringHom`
- `IsJordanRingHom.map_sq`
- `IsJordanRingHom.map_pow`
- `IsJordanRingHom.map_units_inv`
- `IsJordanRingHom.isUnit_map`
- `IsJordanRingHom.map_neg`
- `IsJordanRingHom.map_sub`
- `IsJordanRingHom.map_mul_add_mul`
- `IsJordanRingHom.map_anticommutator`
- `IsJordanRingHom.jacobson_rickart_identity`
- `IsJordanRingHom.mul_or_mul_swap_of_noZeroDivisors`
- `isJordanRingHom_iff_ringHom_or_mulOpposite`
- `IsJordanRingHom.existsUnique_ringHom_of_commRing_target`
- `IsJordanRingHom.existsUnique_ringHom_of_commRing_source`
- `AddMonoidHom.injective_of_mul_map_inv_eq_one`
- `AddMonoidHom.isJordanRingHom_of_mul_map_inv_eq_one`
- `AddMonoidHom.eq_ringHom_or_mulOpposite_of_mul_map_inv_eq_one`
- `AddMonoidHom.existsUnique_ringHom_of_mul_map_inv_eq_one`
- `AddMonoidHom.map_one_ne_zero_of_equivariant`
- `AddMonoidHom.mul_comm_of_equivariant`
- `AddMonoidHom.isJordanRingHom_of_equivariant`
- `isJordanRingHom_star_quaternionRat`
- `exists_isJordanRingHom_not_map_mul_quaternionRat`
- `exists_addMonoidHom_not_isJordanRingHom_rat`
- `exists_not_isJordanRingHom_rat`
-/

@[expose] public section

open scoped Quaternion

/-! ### Definition and semiring properties of Jordan ring homomorphisms -/

/-- A map `f : R → S` between semirings is a Jordan ring homomorphism if it preserves `0`, `1`,
addition, and the quadratic Jordan product `a * b * a`. -/
def IsJordanRingHom {R S : Type*} [Semiring R] [Semiring S] (f : R → S) : Prop :=
  f 0 = 0 ∧ f 1 = 1 ∧ (∀ x y, f (x + y) = f x + f y) ∧ ∀ a b, f (a * b * a) = f a * f b * f a

/-- Definitional equality for `IsJordanRingHom`. -/
theorem isJordanRingHom_def {R S : Type*} [Semiring R] [Semiring S] (f : R → S) :
    IsJordanRingHom f =
      (f 0 = 0 ∧ f 1 = 1 ∧ (∀ x y, f (x + y) = f x + f y) ∧
        ∀ a b, f (a * b * a) = f a * f b * f a) :=
  rfl

/-- Logical characterization of `IsJordanRingHom`. -/
theorem isJordanRingHom_iff {R S : Type*} [Semiring R] [Semiring S] {f : R → S} :
    IsJordanRingHom f ↔
      f 0 = 0 ∧ f 1 = 1 ∧ (∀ x y, f (x + y) = f x + f y) ∧
        ∀ a b, f (a * b * a) = f a * f b * f a :=
  Iff.rfl

namespace IsJordanRingHom

/-- The identity map on a semiring is a Jordan ring homomorphism. -/
@[simp]
protected theorem id (R : Type*) [Semiring R] : IsJordanRingHom (_root_.id : R → R) :=
  ⟨rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

section Semiring

variable {R S T : Type*} [Semiring R] [Semiring S] [Semiring T]

/-- A Jordan ring homomorphism maps `0` to `0`. -/
theorem map_zero {f : R → S} (hf : IsJordanRingHom f) : f 0 = 0 :=
  hf.1

/-- A Jordan ring homomorphism maps `1` to `1`. -/
theorem map_one {f : R → S} (hf : IsJordanRingHom f) : f 1 = 1 :=
  hf.2.1

/-- A Jordan ring homomorphism preserves addition. -/
theorem map_add {f : R → S} (hf : IsJordanRingHom f) (x y : R) : f (x + y) = f x + f y :=
  hf.2.2.1 x y

/-- A Jordan ring homomorphism preserves the quadratic Jordan product `a * b * a`. -/
theorem map_mul_self {f : R → S} (hf : IsJordanRingHom f) (a b : R) :
    f (a * b * a) = f a * f b * f a :=
  hf.2.2.2 a b

/-- Reinterpret a Jordan ring homomorphism between semirings as an `AddMonoidHom`. -/
def toAddMonoidHom {f : R → S} (hf : IsJordanRingHom f) : R →+ S where
  toFun := f
  map_zero' := hf.map_zero
  map_add' := hf.map_add

/-- Coercion of `IsJordanRingHom.toAddMonoidHom` to a function recovers `f`. -/
@[simp]
theorem coe_toAddMonoidHom {f : R → S} (hf : IsJordanRingHom f) :
    ⇑hf.toAddMonoidHom = f :=
  rfl

/-- Evaluation of `IsJordanRingHom.toAddMonoidHom`. -/
theorem toAddMonoidHom_apply {f : R → S} (hf : IsJordanRingHom f) (x : R) :
    hf.toAddMonoidHom x = f x :=
  rfl

/-- Construct a Jordan ring homomorphism into an additively cancellative semiring (in particular,
any ring), deriving `f 0 = 0` automatically from additivity. -/
theorem of_isCancelAdd [IsCancelAdd S] {f : R → S} (h1 : f 1 = 1)
    (hadd : ∀ x y, f (x + y) = f x + f y)
    (hmul : ∀ a b, f (a * b * a) = f a * f b * f a) :
    IsJordanRingHom f := by
  have h0 : f 0 + f 0 = f 0 + 0 := by rw [← hadd 0 0, add_zero, add_zero]
  exact ⟨add_left_cancel h0, h1, hadd, hmul⟩

/-- The composition of two Jordan ring homomorphisms is a Jordan ring homomorphism. -/
theorem comp {g : S → T} {f : R → S} (hg : IsJordanRingHom g) (hf : IsJordanRingHom f) :
    IsJordanRingHom (g ∘ f) :=
  ⟨by simp [hf.map_zero, hg.map_zero],
    by simp [hf.map_one, hg.map_one],
    fun x y ↦ by simp [hf.map_add, hg.map_add],
    fun a b ↦ by simp [hf.map_mul_self, hg.map_mul_self]⟩

/-- Every bundled semiring homomorphism `f` is a Jordan ring homomorphism. -/
theorem of_ringHomClass {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F) :
    IsJordanRingHom f :=
  ⟨_root_.map_zero f, _root_.map_one f, _root_.map_add f, fun a b ↦ by simp⟩

/-- Every semiring homomorphism into the multiplicative opposite `Sᵐᵒᵖ` induces a Jordan ring
homomorphism into `S` (i.e. a semiring anti-homomorphism). -/
theorem of_mulOpposite_ringHom (g : R →+* Sᵐᵒᵖ) :
    IsJordanRingHom (fun x ↦ MulOpposite.unop (g x)) :=
  ⟨by simp, by simp, fun x y ↦ by simp, fun a b ↦ by simp [mul_assoc]⟩

/-- A Jordan ring homomorphism preserves squares. -/
theorem map_sq {f : R → S} (hf : IsJordanRingHom f) (a : R) : f (a ^ 2) = f a ^ 2 := by
  calc
    f (a ^ 2) = f (a * 1 * a) := by rw [sq, mul_one]
    _ = f a * f 1 * f a := hf.map_mul_self a 1
    _ = f a ^ 2 := by rw [hf.map_one, mul_one, sq]

/-- A Jordan ring homomorphism preserves all natural-number powers. -/
theorem map_pow {f : R → S} (hf : IsJordanRingHom f) (a : R) (n : ℕ) : f (a ^ n) = f a ^ n := by
  match n with
  | 0 => simp [hf.map_one]
  | 1 => simp
  | k + 2 =>
    have ha : a ^ (k + 2) = a * a ^ k * a := by rw [pow_succ, pow_succ', mul_assoc]
    have hfa : f a ^ (k + 2) = f a * f a ^ k * f a := by rw [pow_succ, pow_succ', mul_assoc]
    rw [ha, hf.map_mul_self, hf.map_pow a k, ← hfa]

private lemma map_unit_mul_inv_eq_one {f : R → S} (hf : IsJordanRingHom f) (u : Rˣ) :
    f (u : R) * f (↑u⁻¹ : R) = 1 := by
  set x : S := f (u : R) * f (↑u⁻¹ : R)
  set y : S := f (↑u⁻¹ : R) * f (u : R)
  have hxy : x * y = 1 := by
    calc
      x * y = f (u : R) * f (↑u⁻¹ : R) ^ 2 * f (u : R) := by
        simp only [x, y, sq, mul_assoc]
      _ = f (u : R) * f ((↑u⁻¹ : R) ^ 2) * f (u : R) := by rw [hf.map_sq]
      _ = f ((u : R) * (↑u⁻¹ : R) ^ 2 * (u : R)) := (hf.map_mul_self _ _).symm
      _ = f 1 := by
        congr 1
        rw [sq, ← mul_assoc, Units.mul_inv, one_mul, Units.inv_mul]
      _ = 1 := hf.map_one
  have hxx : x * x = x := by
    calc
      x * x = (f (u : R) * f (↑u⁻¹ : R) * f (u : R)) * f (↑u⁻¹ : R) := by simp only [x, mul_assoc]
      _ = f ((u : R) * (↑u⁻¹ : R) * (u : R)) * f (↑u⁻¹ : R) := by rw [hf.map_mul_self]
      _ = x := by simp [x]
  calc
    x = x * 1 := (mul_one x).symm
    _ = x * (x * y) := by rw [hxy]
    _ = (x * x) * y := (mul_assoc x x y).symm
    _ = x * y := by rw [hxx]
    _ = 1 := hxy

/-- A Jordan ring homomorphism sends a unit and its inverse to two-sided multiplicative inverses
in the target semiring. -/
theorem map_units_inv {f : R → S} (hf : IsJordanRingHom f) (u : Rˣ) :
    f (↑u⁻¹ : R) * f (u : R) = 1 ∧ f (u : R) * f (↑u⁻¹ : R) = 1 :=
  ⟨by simpa using hf.map_unit_mul_inv_eq_one u⁻¹, hf.map_unit_mul_inv_eq_one u⟩

/-- A Jordan ring homomorphism preserves invertibility (`IsUnit`). -/
theorem isUnit_map {f : R → S} (hf : IsJordanRingHom f) {u : R} (hu : IsUnit u) :
    IsUnit (f u) := by
  obtain ⟨u, rfl⟩ := hu
  obtain ⟨h1, h2⟩ := hf.map_units_inv u
  exact ⟨⟨f u, f ↑u⁻¹, h2, h1⟩, rfl⟩

end Semiring

/-! ### Ring properties, Jacobson–Rickart identity, and Herstein–Jacobson–Rickart theorem -/

section Ring

variable {R S : Type*} [Ring R] [Ring S]

/-- A Jordan ring homomorphism between rings commutes with negation. -/
theorem map_neg {f : R → S} (hf : IsJordanRingHom f) (x : R) : f (-x) = -f x :=
  hf.toAddMonoidHom.map_neg x

/-- A Jordan ring homomorphism between rings preserves subtraction. -/
theorem map_sub {f : R → S} (hf : IsJordanRingHom f) (x y : R) : f (x - y) = f x - f y :=
  hf.toAddMonoidHom.map_sub x y

/-- A Jordan ring homomorphism between rings preserves the linearized symmetric triple product
`a * b * c + c * b * a` in arbitrary characteristic. -/
theorem map_mul_add_mul {f : R → S} (hf : IsJordanRingHom f) (a b c : R) :
    f (a * b * c + c * b * a) = f a * f b * f c + f c * f b * f a := by
  have hexp : (a + c) * b * (a + c) = (a * b * a + c * b * c) + (a * b * c + c * b * a) := by
    simp only [add_mul, mul_add]
    abel
  have hexpS :
      (f a + f c) * f b * (f a + f c) =
        (f a * f b * f a + f c * f b * f c) + (f a * f b * f c + f c * f b * f a) := by
    simp only [add_mul, mul_add]
    abel
  have h := hf.map_mul_self (a + c) b
  rw [hexp, hf.map_add, hf.map_add, hf.map_mul_self a b, hf.map_mul_self c b,
    hf.map_add a c, hexpS] at h
  exact add_left_cancel h

/-- A Jordan ring homomorphism between rings preserves the anticommutator `a * b + b * a` in
arbitrary characteristic. -/
theorem map_anticommutator {f : R → S} (hf : IsJordanRingHom f) (a b : R) :
    f (a * b + b * a) = f a * f b + f b * f a := by
  simpa [hf.map_one] using hf.map_mul_add_mul a 1 b

/-- **Jacobson–Rickart identity**: for any Jordan ring homomorphism `f : R → S` between rings and
any `a, b : R`, the product `(f (a * b) - f a * f b) * (f (a * b) - f b * f a)` vanishes. -/
theorem jacobson_rickart_identity {f : R → S} (hf : IsJordanRingHom f) (a b : R) :
    (f (a * b) - f a * f b) * (f (a * b) - f b * f a) = 0 := by
  have htriple := hf.map_mul_add_mul (a * b) b a
  have hlhs :
      f ((a * b) * b * a + a * b * (a * b)) =
        f a * (f b * f b) * f a + f (a * b) * f (a * b) := by
    have h1 : (a * b) * b * a = a * b ^ 2 * a := by rw [sq, mul_assoc a b b]
    have h2 : a * b * (a * b) = (a * b) ^ 2 := (sq (a * b)).symm
    rw [h1, h2, hf.map_add, hf.map_mul_self a (b ^ 2), hf.map_sq b, hf.map_sq (a * b), sq, sq]
  rw [hlhs] at htriple
  calc
    (f (a * b) - f a * f b) * (f (a * b) - f b * f a)
        = (f a * (f b * f b) * f a + f (a * b) * f (a * b)) -
            (f (a * b) * f b * f a + f a * f b * f (a * b)) := by
          simp only [sub_mul, mul_sub, mul_assoc]
          abel
    _ = 0 := sub_eq_zero.mpr htriple

private lemma forall_or_forall_of_sub_closed {G : Type*} [AddCommGroup G] {P Q : G → Prop}
    (hsubP : ∀ {x y}, P x → P y → P (x - y))
    (hsubQ : ∀ {x y}, Q x → Q y → Q (x - y))
    (hor : ∀ x, P x ∨ Q x) :
    (∀ x, P x) ∨ (∀ x, Q x) := by
  by_contra! h
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := h
  have hQx : Q x := (hor x).resolve_left hx
  have hPy : P y := (hor y).resolve_right hy
  rcases hor (x + y) with hPxy | hQxy
  · exact hx (by simpa [add_sub_cancel_right] using hsubP hPxy hPy)
  · exact hy (by simpa [add_sub_cancel_left] using hsubQ hQxy hQx)

/-- **Herstein–Jacobson–Rickart Theorem**: a Jordan ring homomorphism from a ring `R` into a ring
`S` with `NoZeroDivisors S` is either multiplicative (`f (a * b) = f a * f b` for all `a, b`) or
anti-multiplicative (`f (a * b) = f b * f a` for all `a, b`), in arbitrary characteristic. -/
theorem mul_or_mul_swap_of_noZeroDivisors [NoZeroDivisors S] {f : R → S}
    (hf : IsJordanRingHom f) :
    (∀ a b : R, f (a * b) = f a * f b) ∨ (∀ a b : R, f (a * b) = f b * f a) := by
  have hpt (a : R) : (∀ b : R, f (a * b) = f a * f b) ∨ (∀ b : R, f (a * b) = f b * f a) := by
    refine forall_or_forall_of_sub_closed
      (P := fun b ↦ f (a * b) = f a * f b)
      (Q := fun b ↦ f (a * b) = f b * f a)
      (fun hx hy ↦ ?_) (fun hx hy ↦ ?_) (fun b ↦ ?_)
    · rw [mul_sub, hf.map_sub, hx, hy, ← mul_sub, ← hf.map_sub]
    · rw [mul_sub, hf.map_sub, hx, hy, ← sub_mul, ← hf.map_sub]
    · rcases mul_eq_zero.mp (hf.jacobson_rickart_identity a b) with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (sub_eq_zero.mp h2)
  refine forall_or_forall_of_sub_closed
    (P := fun a ↦ ∀ b : R, f (a * b) = f a * f b)
    (Q := fun a ↦ ∀ b : R, f (a * b) = f b * f a)
    (fun hx hy b ↦ ?_) (fun hx hy b ↦ ?_) hpt
  · rw [sub_mul, hf.map_sub, hx b, hy b, ← sub_mul, ← hf.map_sub]
  · rw [sub_mul, hf.map_sub, hx b, hy b, ← mul_sub, ← hf.map_sub]

private def toRingHomOfMapMul {f : R → S} (hf : IsJordanRingHom f)
    (hmul : ∀ a b : R, f (a * b) = f a * f b) : R →+* S where
  toFun := f
  map_one' := hf.map_one
  map_mul' := hmul
  map_zero' := hf.map_zero
  map_add' := hf.map_add

end Ring

end IsJordanRingHom

/-- Characterization of Jordan ring homomorphisms into a ring without zero divisors: `f : R → S` is
a Jordan ring homomorphism if and only if `f` comes from a ring homomorphism `R →+* S` or from a
ring homomorphism `R →+* Sᵐᵒᵖ`. -/
theorem isJordanRingHom_iff_ringHom_or_mulOpposite {R S : Type*} [Ring R] [Ring S]
    [NoZeroDivisors S] {f : R → S} :
    IsJordanRingHom f ↔
      (∃ g : R →+* S, ⇑g = f) ∨ (∃ g : R →+* Sᵐᵒᵖ, (fun x ↦ MulOpposite.unop (g x)) = f) := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · rcases hf.mul_or_mul_swap_of_noZeroDivisors with hmul | hanti
    · exact Or.inl ⟨hf.toRingHomOfMapMul hmul, rfl⟩
    · let g : R →+* Sᵐᵒᵖ :=
        { toFun := fun x ↦ MulOpposite.op (f x)
          map_one' := by simp [hf.map_one]
          map_mul' := fun a b ↦ by simp [hanti a b]
          map_zero' := by simp [hf.map_zero]
          map_add' := fun a b ↦ by simp [hf.map_add a b] }
      exact Or.inr ⟨g, rfl⟩
  · rintro (⟨g, rfl⟩ | ⟨g, rfl⟩)
    · exact IsJordanRingHom.of_ringHomClass g
    · exact IsJordanRingHom.of_mulOpposite_ringHom g

namespace IsJordanRingHom

/-- Any Jordan ring homomorphism from a ring `R` into a commutative domain `S` lifts to a unique
bundled ring homomorphism `R →+* S`. -/
theorem existsUnique_ringHom_of_commRing_target {R S : Type*} [Ring R] [CommRing S]
    [NoZeroDivisors S] {f : R → S} (hf : IsJordanRingHom f) :
    ∃! g : R →+* S, ⇑g = f := by
  have hmul : ∀ a b : R, f (a * b) = f a * f b := by
    rcases hf.mul_or_mul_swap_of_noZeroDivisors with h | h
    · exact h
    · exact fun a b ↦ (h a b).trans (mul_comm (f b) (f a))
  exact ⟨hf.toRingHomOfMapMul hmul, rfl, fun g' hg' ↦ DFunLike.ext' hg'⟩

/-- Any Jordan ring homomorphism from a commutative ring `R` into a ring `S` without zero divisors
lifts to a unique bundled ring homomorphism `R →+* S`. -/
theorem existsUnique_ringHom_of_commRing_source {R S : Type*} [CommRing R] [Ring S]
    [NoZeroDivisors S] {f : R → S} (hf : IsJordanRingHom f) :
    ∃! g : R →+* S, ⇑g = f := by
  have hmul : ∀ a b : R, f (a * b) = f a * f b := by
    rcases hf.mul_or_mul_swap_of_noZeroDivisors with h | h
    · exact h
    · exact fun a b ↦ by rw [mul_comm a b, h b a]
  exact ⟨hf.toRingHomOfMapMul hmul, rfl, fun g' hg' ↦ DFunLike.ext' hg'⟩

end IsJordanRingHom

/-! ### Hua's theorem and Steinberg scalar rigidity -/

namespace AddMonoidHom

/-- An additive map between division rings sending every nonzero element and its inverse to
multiplicative inverses (`f x * f x⁻¹ = 1`) is injective. -/
theorem injective_of_mul_map_inv_eq_one {D E : Type*} [DivisionRing D] [DivisionRing E]
    (f : D →+ E) (hinv : ∀ ⦃x : D⦄, x ≠ 0 → f x * f x⁻¹ = 1) :
    Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro x hx0
  by_contra hx
  have h1 := hinv hx
  rw [hx0, zero_mul] at h1
  exact one_ne_zero h1.symm

/-- **Hua's Theorem (Jordan form)**: an additive map `f : D →+ E` between division rings satisfying
`f 1 = 1` and `f x * f x⁻¹ = 1` for all `x ≠ 0` is a Jordan ring homomorphism, in arbitrary
characteristic. -/
theorem isJordanRingHom_of_mul_map_inv_eq_one {D E : Type*} [DivisionRing D] [DivisionRing E]
    (f : D →+ E) (hf1 : f 1 = 1) (hinv : ∀ ⦃x : D⦄, x ≠ 0 → f x * f x⁻¹ = 1) :
    IsJordanRingHom f := by
  have hne : ∀ {x : D}, x ≠ 0 → f x ≠ 0 := fun {x} hx hfx ↦
    (one_ne_zero : (1 : E) ≠ 0) (by simpa [hfx] using (hinv hx).symm)
  have hmap_inv : ∀ {x : D}, x ≠ 0 → f x⁻¹ = (f x)⁻¹ := fun {x} hx ↦
    (left_inv_eq_right_inv (inv_mul_cancel₀ (hne hx)) (hinv hx)).symm
  refine IsJordanRingHom.of_isCancelAdd hf1 f.map_add fun a b ↦ ?_
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  rcases eq_or_ne (a * b) 1 with hab1 | hab
  · have hb_eq : b = a⁻¹ := eq_inv_of_mul_eq_one_right hab1
    rw [hab1, one_mul, hb_eq, hinv ha, one_mul]
  · have hba : b⁻¹ - a ≠ 0 := DivisionRing.inv_sub_ne_zero_of_mul_ne_one hb hab
    have hu : a⁻¹ + (b⁻¹ - a)⁻¹ ≠ 0 := DivisionRing.inv_add_inv_sub_ne_zero ha hb hab
    have haba := DivisionRing.sub_inv_inv_add_inv_sub ha hb hab
    have hfa : f a ≠ 0 := hne ha
    have hfb : f b ≠ 0 := hne hb
    have hfab_eq : (f b)⁻¹ - f a = f (b⁻¹ - a) := by rw [map_sub, hmap_inv hb]
    have hfab_ne : (f b)⁻¹ - f a ≠ 0 := hfab_eq ▸ hne hba
    have hfab1 : f a * f b ≠ 1 := fun h1 ↦
      hfab_ne (sub_eq_zero.mpr (inv_eq_of_mul_eq_one_left h1))
    calc
      f (a * b * a) = f (a - (a⁻¹ + (b⁻¹ - a)⁻¹)⁻¹) := by rw [← haba]
      _ = f a - (f a⁻¹ + f (b⁻¹ - a)⁻¹)⁻¹ := by rw [map_sub, hmap_inv hu, map_add]
      _ = f a - ((f a)⁻¹ + ((f b)⁻¹ - f a)⁻¹)⁻¹ := by
        rw [hmap_inv ha, hmap_inv hba, ← hfab_eq]
      _ = f a * f b * f a := DivisionRing.sub_inv_inv_add_inv_sub hfa hfb hfab1

/-- **Hua's Theorem**: an additive map `f : D →+ E` between division rings with `f 1 = 1` and
`f x * f x⁻¹ = 1` for all `x ≠ 0` is either a ring homomorphism or a ring anti-homomorphism. -/
theorem eq_ringHom_or_mulOpposite_of_mul_map_inv_eq_one {D E : Type*}
    [DivisionRing D] [DivisionRing E] (f : D →+ E) (hf1 : f 1 = 1)
    (hinv : ∀ ⦃x : D⦄, x ≠ 0 → f x * f x⁻¹ = 1) :
    (∃ g : D →+* E, g.toAddMonoidHom = f) ∨
      (∃ g : D →+* Eᵐᵒᵖ, ∀ x, MulOpposite.unop (g x) = f x) := by
  have hfJ := f.isJordanRingHom_of_mul_map_inv_eq_one hf1 hinv
  rcases isJordanRingHom_iff_ringHom_or_mulOpposite.mp hfJ with ⟨g, hg⟩ | ⟨g, hg⟩
  · exact Or.inl ⟨g, DFunLike.ext' hg⟩
  · exact Or.inr ⟨g, congr_fun hg⟩

/-- **Hua's Theorem for commutative sources**: an additive map `f : K →+ E` from a field `K` to a
division ring `E` with `f 1 = 1` and `f x * f x⁻¹ = 1` for all `x ≠ 0` lifts to a unique ring
homomorphism `K →+* E`. -/
theorem existsUnique_ringHom_of_mul_map_inv_eq_one {K E : Type*}
    [Field K] [DivisionRing E] (f : K →+ E) (hf1 : f 1 = 1)
    (hinv : ∀ ⦃x : K⦄, x ≠ 0 → f x * f x⁻¹ = 1) :
    ∃! g : K →+* E, g.toAddMonoidHom = f := by
  obtain ⟨g, hg, huniq⟩ :=
    (f.isJordanRingHom_of_mul_map_inv_eq_one hf1 hinv).existsUnique_ringHom_of_commRing_source
  refine ⟨g, DFunLike.ext' hg, fun g' hg' ↦ huniq g' (congr_arg DFunLike.coe hg')⟩

/-- Steinberg scalar rigidity (nonvanishing at `1`): a nonzero additive map from a division ring to
a field that intertwines a surjective family of units satisfies `f 1 ≠ 0`. -/
theorem map_one_ne_zero_of_equivariant {D L T : Type*} [DivisionRing D] [Field L] (f : D →+ L)
    {a : T → Dˣ} {b : T → Lˣ} (ha : Function.Surjective a) (hf : f ≠ 0)
    (heq : ∀ t x, f ((a t : D) * x) = (b t : L) * f x) :
    f 1 ≠ 0 := by
  obtain ⟨g, ⟨hfg, _⟩, _⟩ := f.existsUnique_ringHom_of_equivariant ha hf heq
  intro h1
  apply hf
  ext x
  simp [hfg x, h1]

/-- Steinberg scalar rigidity (commutativity of the source): if a division ring `D` admits a
nonzero additive map into a field `L` intertwining a surjective family of units, then multiplication
in `D` is commutative. -/
theorem mul_comm_of_equivariant {D L T : Type*} [DivisionRing D] [Field L] (f : D →+ L)
    {a : T → Dˣ} {b : T → Lˣ} (ha : Function.Surjective a) (hf : f ≠ 0)
    (heq : ∀ t x, f ((a t : D) * x) = (b t : L) * f x) (x y : D) :
    x * y = y * x := by
  obtain ⟨g, _, _⟩ := f.existsUnique_ringHom_of_equivariant ha hf heq
  have hginj : Function.Injective g :=
    g.toAddMonoidHom.injective_of_mul_map_inv_eq_one fun x hx ↦ by
      change g x * g x⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  exact hginj (by rw [map_mul, map_mul, mul_comm])

/-- Bridge to `TauCeti.Algebra.Field.Equivariant`: an additive map from a division ring to a field
that sends `1` to `1` and intertwines a surjective family of units is a Jordan ring
homomorphism. -/
theorem isJordanRingHom_of_equivariant {D L T : Type*} [DivisionRing D] [Field L] (f : D →+ L)
    {a : T → Dˣ} {b : T → Lˣ} (ha : Function.Surjective a) (hf1 : f 1 = 1)
    (heq : ∀ t x, f ((a t : D) * x) = (b t : L) * f x) :
    IsJordanRingHom f := by
  have hf0 : f ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : L) ≠ 0) (by simpa [h0] using hf1.symm)
  obtain ⟨g, ⟨hfg, _⟩, _⟩ := f.existsUnique_ringHom_of_equivariant ha hf0 heq
  have hfeq : (f : D → L) = g := funext fun x ↦ by rw [hfg x, hf1, one_mul]
  exact hfeq ▸ IsJordanRingHom.of_ringHomClass g

end AddMonoidHom

/-! ### Domain-authentic non-vacuity and non-tautology witnesses -/

/-- Quaternion conjugation `star : ℍ[ℚ] → ℍ[ℚ]` is a Jordan ring homomorphism. -/
theorem isJordanRingHom_star_quaternionRat :
    IsJordanRingHom (star : ℍ[ℚ] → ℍ[ℚ]) :=
  IsJordanRingHom.of_mulOpposite_ringHom (Quaternion.starAe (R := ℚ)).toRingHom

/-- Over `ℍ[ℚ]`, quaternion conjugation witnesses a Jordan ring homomorphism into a division ring
that is not multiplicative (it is a genuine anti-homomorphism). -/
theorem exists_isJordanRingHom_not_map_mul_quaternionRat :
    ∃ f : ℍ[ℚ] → ℍ[ℚ], IsJordanRingHom f ∧ ¬ ∀ x y : ℍ[ℚ], f (x * y) = f x * f y := by
  refine ⟨star, isJordanRingHom_star_quaternionRat, fun hmul ↦ ?_⟩
  have h := congr_arg QuaternionAlgebra.imK
    (hmul (⟨0, 1, 0, 0⟩ : ℍ[ℚ]) (⟨0, 0, 1, 0⟩ : ℍ[ℚ]))
  norm_num at h

/-- On `ℚ`, doubling (`x ↦ x + x`) is an additive homomorphism (hence preserves `0` and addition)
that is not a Jordan ring homomorphism. -/
theorem exists_addMonoidHom_not_isJordanRingHom_rat :
    ∃ f : ℚ →+ ℚ, ¬ IsJordanRingHom f := by
  refine ⟨AddMonoidHom.id ℚ + AddMonoidHom.id ℚ, fun hf ↦ ?_⟩
  have h1 := hf.map_one
  norm_num at h1

/-- On `ℚ`, the zero map is not a Jordan ring homomorphism, witnessing non-tautology of
`IsJordanRingHom`. -/
theorem exists_not_isJordanRingHom_rat :
    ∃ f : ℚ → ℚ, ¬ IsJordanRingHom f :=
  ⟨fun _ ↦ 0, fun hf ↦ zero_ne_one hf.map_one⟩
