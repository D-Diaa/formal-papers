module

public import PaperLib.NumberTheory.Divisor.CompositeSequence.Basic

/-!
# Sierpiński, Riesel, and Brier Numbers

This module defines Sierpiński, Riesel, and Brier numbers via `PaperLib.Nat.IsComposite`,
establishes their basic structural properties (oddness, positivity, non-truncation of
`k * 2 ^ n - 1`, bridges to `PaperLib.Nat.IsEventuallyPrimeFree`, and `ℤ`-compositeness
characterizations), and records elementary negative witnesses at `k = 3`.

## Main declarations

- `PaperLib.Nat.IsSierpinskiNumber`,
  `PaperLib.Nat.isSierpinskiNumber_iff`, `PaperLib.Nat.IsSierpinskiNumber.odd`,
  `PaperLib.Nat.IsSierpinskiNumber.pos`, `PaperLib.Nat.IsSierpinskiNumber.isComposite`,
  `PaperLib.Nat.IsSierpinskiNumber.isEventuallyPrimeFree`,
  `PaperLib.Nat.isSierpinskiNumber_iff_int`: odd integers `k` for which `k * 2 ^ n + 1` is
  composite for every `n : ℕ`.
- `PaperLib.Nat.IsRieselNumber`,
  `PaperLib.Nat.isRieselNumber_iff`, `PaperLib.Nat.IsRieselNumber.odd`,
  `PaperLib.Nat.IsRieselNumber.pos`, `PaperLib.Nat.IsRieselNumber.one_le_mul_two_pow`,
  `PaperLib.Nat.IsRieselNumber.isComposite`,
  `PaperLib.Nat.IsRieselNumber.isEventuallyPrimeFree`, `PaperLib.Nat.isRieselNumber_iff_int`:
  odd integers `k` for which `k * 2 ^ n - 1` is composite for every `n : ℕ`.
- `PaperLib.Nat.IsBrierNumber`,
  `PaperLib.Nat.isBrierNumber_iff`, `PaperLib.Nat.IsBrierNumber.isSierpinskiNumber`,
  `PaperLib.Nat.IsBrierNumber.isRieselNumber`, `PaperLib.Nat.IsBrierNumber.odd`,
  `PaperLib.Nat.IsBrierNumber.pos`: integers that are simultaneously Sierpiński and Riesel
  numbers.
- `PaperLib.Nat.not_isSierpinskiNumber_three`, `PaperLib.Nat.not_isRieselNumber_three`,
  `PaperLib.Nat.not_isBrierNumber_three`: concrete negative witnesses at `k = 3`.
-/

public section

namespace PaperLib

namespace Nat

/-! ### 1. Sierpiński, Riesel, and Brier Numbers -/

section SierpinskiRieselBrier

/-- An odd natural number `k` is a *Sierpiński number* if `k * 2 ^ n + 1` is composite for every
`n : ℕ`. -/
@[expose] def IsSierpinskiNumber (k : ℕ) : Prop :=
  Odd k ∧ ∀ n : ℕ, IsComposite (k * 2 ^ n + 1)

/-- Unfolding characterization of `PaperLib.Nat.IsSierpinskiNumber`. -/
@[grind =]
theorem isSierpinskiNumber_iff {k : ℕ} :
    IsSierpinskiNumber k ↔ Odd k ∧ ∀ n : ℕ, IsComposite (k * 2 ^ n + 1) :=
  Iff.rfl

/-- A Sierpiński number is odd. -/
theorem IsSierpinskiNumber.odd {k : ℕ} (hk : IsSierpinskiNumber k) : Odd k :=
  hk.1

/-- A Sierpiński number is positive. -/
theorem IsSierpinskiNumber.pos {k : ℕ} (hk : IsSierpinskiNumber k) : 0 < k := by
  obtain ⟨m, rfl⟩ := hk.odd
  omega

/-- Every term `k * 2 ^ n + 1` of a Sierpiński number is composite. -/
theorem IsSierpinskiNumber.isComposite {k : ℕ} (hk : IsSierpinskiNumber k) (n : ℕ) :
    IsComposite (k * 2 ^ n + 1) :=
  hk.2 n

/-- The sequence `n ↦ k * 2 ^ n + 1` for a Sierpiński number is eventually prime-free. -/
theorem IsSierpinskiNumber.isEventuallyPrimeFree {k : ℕ} (hk : IsSierpinskiNumber k) :
    IsEventuallyPrimeFree (fun n ↦ k * 2 ^ n + 1) :=
  (isEventuallyPrimeFree_iff).mpr ⟨1, le_rfl, fun n _ ↦ hk.isComposite n⟩

/-- Integer characterization of `PaperLib.Nat.IsSierpinskiNumber`. -/
theorem isSierpinskiNumber_iff_int {k : ℕ} :
    IsSierpinskiNumber k ↔ Odd k ∧ ∀ n : ℕ, PaperLib.Int.IsComposite ((k : ℤ) * 2 ^ n + 1) := by
  simp only [isSierpinskiNumber_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun n ↦ ?_
  have hcast : (((k * 2 ^ n + 1 : ℕ) : ℤ)) = (k : ℤ) * 2 ^ n + 1 := by
    push_cast
    rfl
  rw [← hcast, PaperLib.Int.isComposite_natCast_iff]

/-- An odd natural number `k` is a *Riesel number* if `k * 2 ^ n - 1` is composite for every
`n : ℕ`. -/
@[expose] def IsRieselNumber (k : ℕ) : Prop :=
  Odd k ∧ ∀ n : ℕ, IsComposite (k * 2 ^ n - 1)

/-- Unfolding characterization of `PaperLib.Nat.IsRieselNumber`. -/
@[grind =]
theorem isRieselNumber_iff {k : ℕ} :
    IsRieselNumber k ↔ Odd k ∧ ∀ n : ℕ, IsComposite (k * 2 ^ n - 1) :=
  Iff.rfl

/-- A Riesel number is odd. -/
theorem IsRieselNumber.odd {k : ℕ} (hk : IsRieselNumber k) : Odd k :=
  hk.1

/-- A Riesel number is positive. -/
theorem IsRieselNumber.pos {k : ℕ} (hk : IsRieselNumber k) : 0 < k := by
  obtain ⟨m, rfl⟩ := hk.odd
  omega

/-- For any Riesel number `k` and exponent `n`, `1 ≤ k * 2 ^ n`, so subtraction in `k * 2 ^ n - 1`
never truncates. -/
theorem IsRieselNumber.one_le_mul_two_pow {k : ℕ} (hk : IsRieselNumber k) (n : ℕ) :
    1 ≤ k * 2 ^ n :=
  Nat.mul_pos hk.pos Nat.one_le_two_pow

/-- Every term `k * 2 ^ n - 1` of a Riesel number is composite. -/
theorem IsRieselNumber.isComposite {k : ℕ} (hk : IsRieselNumber k) (n : ℕ) :
    IsComposite (k * 2 ^ n - 1) :=
  hk.2 n

/-- The sequence `n ↦ k * 2 ^ n - 1` for a Riesel number is eventually prime-free. -/
theorem IsRieselNumber.isEventuallyPrimeFree {k : ℕ} (hk : IsRieselNumber k) :
    IsEventuallyPrimeFree (fun n ↦ k * 2 ^ n - 1) :=
  (isEventuallyPrimeFree_iff).mpr ⟨1, le_rfl, fun n _ ↦ hk.isComposite n⟩

/-- Integer characterization of `PaperLib.Nat.IsRieselNumber`, matching `1 ≤ k * 2 ^ n` with
integer subtraction `(k : ℤ) * 2 ^ n - 1`. -/
theorem isRieselNumber_iff_int {k : ℕ} :
    IsRieselNumber k ↔ Odd k ∧ ∀ n : ℕ, PaperLib.Int.IsComposite ((k : ℤ) * 2 ^ n - 1) := by
  simp only [isRieselNumber_iff]
  refine and_congr_right fun hk_odd ↦ forall_congr' fun n ↦ ?_
  have hk_pos : 0 < k := by
    obtain ⟨m, rfl⟩ := hk_odd
    omega
  have hle : 1 ≤ k * 2 ^ n := Nat.mul_pos hk_pos Nat.one_le_two_pow
  have hcast : ((k * 2 ^ n - 1 : ℕ) : ℤ) = (k : ℤ) * 2 ^ n - 1 := by
    rw [Nat.cast_sub hle]
    push_cast
    rfl
  rw [← hcast, PaperLib.Int.isComposite_natCast_iff]

/-- An odd natural number `k` is a *Brier number* if it is simultaneously a Sierpiński number and
a Riesel number. -/
@[expose] def IsBrierNumber (k : ℕ) : Prop :=
  IsSierpinskiNumber k ∧ IsRieselNumber k

/-- Unfolding characterization of `PaperLib.Nat.IsBrierNumber`. -/
@[grind =]
theorem isBrierNumber_iff {k : ℕ} :
    IsBrierNumber k ↔ IsSierpinskiNumber k ∧ IsRieselNumber k :=
  Iff.rfl

/-- Every Brier number is a Sierpiński number. -/
theorem IsBrierNumber.isSierpinskiNumber {k : ℕ} (hk : IsBrierNumber k) :
    IsSierpinskiNumber k :=
  hk.1

/-- Every Brier number is a Riesel number. -/
theorem IsBrierNumber.isRieselNumber {k : ℕ} (hk : IsBrierNumber k) :
    IsRieselNumber k :=
  hk.2

/-- Every Brier number is odd. -/
theorem IsBrierNumber.odd {k : ℕ} (hk : IsBrierNumber k) : Odd k :=
  hk.1.odd

/-- Every Brier number is positive. -/
theorem IsBrierNumber.pos {k : ℕ} (hk : IsBrierNumber k) : 0 < k :=
  hk.1.pos

end SierpinskiRieselBrier

/-! ### 2. Concrete Negative Witnesses -/

section Witnesses

/-- Negative witness: `3` is not a Sierpiński number since `3 * 2 ^ 1 + 1 = 7` is prime. -/
theorem not_isSierpinskiNumber_three : ¬ IsSierpinskiNumber 3 := by
  intro h
  exact (h.isComposite 1).not_prime (by decide)

/-- Negative witness: `3` is not a Riesel number since `3 * 2 ^ 0 - 1 = 2` is prime. -/
theorem not_isRieselNumber_three : ¬ IsRieselNumber 3 := by
  intro h
  exact (h.isComposite 0).not_prime (by decide)

/-- Negative witness: `3` is not a Brier number. -/
theorem not_isBrierNumber_three : ¬ IsBrierNumber 3 :=
  fun h ↦ not_isSierpinskiNumber_three h.isSierpinskiNumber

end Witnesses

end Nat

end PaperLib
