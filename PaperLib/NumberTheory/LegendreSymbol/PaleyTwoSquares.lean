module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Two-Squares Uniqueness for Primes Congruent to `1` Modulo `4`

This module proves uniqueness of the representation `x² + y² = p` for primes `p ≡ 1 (mod 4)`
via unique factorization in `GaussianInt`, defines the canonical positive even second coordinate
`Nat.paleySumSqY p`, provides its specification and `@[simp]` API, and records concrete
evaluations at `p = 5` and `p = 13`.

## Main declarations

- `Nat.Prime.sq_eq_sq_of_sq_add_sq`, `Nat.Prime.fst_sq_eq_sq_of_sq_add_sq`,
  `Nat.Prime.existsUnique_sq_add_sq_even`.
- `Nat.paleySumSqY` (`paleySumSqY_def`, `paleySumSqY_of_not`, `paleySumSqY_spec`,
  `paleySumSqY_pos`, `paleySumSqY_even`, `paleySumSqY_sq_add`, `paleySumSqY_eq_iff`,
  `paleySumSqY_sq_eq_of_sq_add_sq`).
- `Nat.paleySumSqY_five`, `Nat.paleySumSqY_thirteen`: concrete witnesses at `p = 5` and `p = 13`.
-/

@[expose] public section

namespace Nat

private lemma gaussianInt_units_cases {u : GaussianInt} (hu : IsUnit u) :
    u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ := by
  rcases u with ⟨a, b⟩
  have hsq : a ^ 2 + b ^ 2 = 1 := by
    simpa [Zsqrtd.norm_def, sq] using
      (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) ⟨a, b⟩).mpr hu
  have ha1 : -1 ≤ a := by nlinarith [sq_nonneg b]
  have ha2 : a ≤ 1 := by nlinarith [sq_nonneg b]
  have hb1 : -1 ≤ b := by nlinarith [sq_nonneg a]
  have hb2 : b ≤ 1 := by nlinarith [sq_nonneg a]
  interval_cases a <;> interval_cases b <;> simp_all

private lemma gaussianInt_prime_of_norm_prime {p : ℕ} (hp : p.Prime) {z : GaussianInt}
    (hz : z.norm = p) : _root_.Prime z := by
  rw [← _root_.irreducible_iff_prime]
  refine ⟨fun hu ↦ ?_, fun {a b} hab ↦ ?_⟩
  · have h1 := Zsqrtd.norm_eq_one_iff.mpr hu; rw [hz, Int.natAbs_natCast] at h1; exact hp.ne_one h1
  · have hmul : a.norm.natAbs * b.norm.natAbs = p := by
      rw [← Int.natAbs_mul, ← Zsqrtd.norm_mul, ← hab, hz, Int.natAbs_natCast]
    rcases hp.eq_one_or_self_of_dvd a.norm.natAbs ⟨b.norm.natAbs, hmul.symm⟩ with ha | ha
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp ha)
    · exact Or.inr (Zsqrtd.norm_eq_one_iff.mp
        (by rw [ha] at hmul; exact (Nat.mul_eq_left hp.ne_zero).mp hmul))

namespace Prime

/-- Uniqueness of the even-square part in `x² + y² = p` for primes `p ≡ 1 (mod 4)`. -/
theorem sq_eq_sq_of_sq_add_sq {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) {x₁ y₁ x₂ y₂ : ℤ}
    (hy₁ : Even y₁) (hy₂ : Even y₂) (h₁ : x₁ ^ 2 + y₁ ^ 2 = p) (h₂ : x₂ ^ 2 + y₂ ^ 2 = p) :
    y₁ ^ 2 = y₂ ^ 2 := by
  let z₁ : GaussianInt := ⟨x₁, y₁⟩; let z₂ : GaussianInt := ⟨x₂, y₂⟩
  have hnz₁ : z₁.norm = p := by simpa [z₁, Zsqrtd.norm_def, sq] using h₁
  have hnz₂ : z₂.norm = p := by simpa [z₂, Zsqrtd.norm_def, sq] using h₂
  have hpz₁ : _root_.Prime z₁ := gaussianInt_prime_of_norm_prime hp hnz₁
  have hdvd : z₁ ∣ z₂ * star z₂ := ⟨star z₁, by
    rw [← Zsqrtd.norm_eq_mul_conj, hnz₂, ← hnz₁, Zsqrtd.norm_eq_mul_conj]⟩
  have hx₁_odd : Odd x₁ := by
    rcases Int.even_or_odd x₁ with ⟨m, rfl⟩ | hx
    · exfalso; obtain ⟨k, rfl⟩ := hy₁
      have : (p : ℤ) = 4 * (m ^ 2 + k ^ 2) := by linear_combination -h₁
      omega
    · exact hx
  have check_unit : ∀ {w u : GaussianInt},
      w = z₁ * u → IsUnit u → Even w.im → w.im ^ 2 = y₁ ^ 2 := fun {w u} hwu hu hw_even ↦ by
    rcases gaussianInt_units_cases hu with rfl | rfl | rfl | rfl
    · have him : w.im = y₁ := by rw [hwu]; simp [z₁]
      rw [him]
    · have him : w.im = -y₁ := by rw [hwu]; simp [z₁]
      rw [him, neg_sq]
    · have him : w.im = x₁ := by rw [hwu]; simp [z₁]
      exact (Int.not_odd_iff_even.mpr (him ▸ hw_even) hx₁_odd).elim
    · have him : w.im = -x₁ := by rw [hwu]; simp [z₁]
      exact (Int.not_odd_iff_even.mpr (even_neg.mp (him ▸ hw_even)) hx₁_odd).elim
  rcases hpz₁.dvd_or_dvd hdvd with ⟨u, hu⟩ | ⟨u, hu⟩
  · have hun : z₂.norm = z₁.norm * u.norm := by rw [hu, Zsqrtd.norm_mul]
    rw [hnz₂, hnz₁] at hun
    have hu1 : u.norm = 1 := mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.ne_zero)
      (by linear_combination -hun)
    exact (check_unit hu ((Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) u).mp hu1)
      hy₂).symm
  · have hun : (star z₂).norm = z₁.norm * u.norm := by rw [hu, Zsqrtd.norm_mul]
    rw [Zsqrtd.norm_conj, hnz₂, hnz₁] at hun
    have hu1 : u.norm = 1 := mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.ne_zero)
      (by linear_combination -hun)
    simpa [z₂] using (check_unit hu ((Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) u).mp hu1)
      (by simpa [z₂] using hy₂.neg)).symm

/-- Uniqueness of the odd-square part in `x² + y² = p` for primes `p ≡ 1 (mod 4)`. -/
theorem fst_sq_eq_sq_of_sq_add_sq {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) {x₁ y₁ x₂ y₂ : ℤ}
    (hy₁ : Even y₁) (hy₂ : Even y₂) (h₁ : x₁ ^ 2 + y₁ ^ 2 = p) (h₂ : x₂ ^ 2 + y₂ ^ 2 = p) :
    x₁ ^ 2 = x₂ ^ 2 := by
  have hy := sq_eq_sq_of_sq_add_sq hp hp4 hy₁ hy₂ h₁ h₂
  linarith

/-- For every prime `p ≡ 1 (mod 4)`, there exists a unique pair `(x, y) : ℕ × ℕ` with `0 < x`,
`0 < y`, `Odd x`, `Even y`, and `x² + y² = p`. -/
theorem existsUnique_sq_add_sq_even {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    ∃! p' : ℕ × ℕ, 0 < p'.1 ∧ 0 < p'.2 ∧ Odd p'.1 ∧ Even p'.2 ∧ p'.1 ^ 2 + p'.2 ^ 2 = p := by
  have hfact : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have hnot_sq : ∀ n : ℕ, n ^ 2 ≠ p := fun n hn ↦ Irreducible.not_isSquare hp ⟨n, by rw [← hn, sq]⟩
  have hex : ∃ p' : ℕ × ℕ,
      0 < p'.1 ∧ 0 < p'.2 ∧ Odd p'.1 ∧ Even p'.2 ∧ p'.1 ^ 2 + p'.2 ^ 2 = p := by
    rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
    · obtain ⟨k, rfl⟩ := ha; obtain ⟨l, rfl⟩ := hb
      have h4 : p = 4 * (k ^ 2 + l ^ 2) := by linear_combination -hab
      omega
    · refine ⟨(b, a), Nat.pos_of_ne_zero fun hb0 ↦ ?_, Nat.pos_of_ne_zero fun ha0 ↦ ?_,
        hb, ha, by linarith⟩
      · dsimp at hb0; rw [hb0, zero_pow two_ne_zero, add_zero] at hab; exact hnot_sq a hab
      · dsimp at ha0; rw [ha0, zero_pow two_ne_zero, zero_add] at hab; exact hnot_sq b hab
    · refine ⟨(a, b), Nat.pos_of_ne_zero fun ha0 ↦ ?_, Nat.pos_of_ne_zero fun hb0 ↦ ?_,
        ha, hb, hab⟩
      · dsimp at ha0; rw [ha0, zero_pow two_ne_zero, zero_add] at hab; exact hnot_sq b hab
      · dsimp at hb0; rw [hb0, zero_pow two_ne_zero, add_zero] at hab; exact hnot_sq a hab
    · obtain ⟨k, rfl⟩ := ha; obtain ⟨l, rfl⟩ := hb
      have h4 : p = 4 * (k ^ 2 + k + l ^ 2 + l) + 2 := by linear_combination -hab
      omega
  obtain ⟨⟨x₀, y₀⟩, hx₀, hy₀, hox₀, hey₀, hsq₀⟩ := hex
  refine ⟨(x₀, y₀), ⟨hx₀, hy₀, hox₀, hey₀, hsq₀⟩, fun ⟨x, y⟩ ⟨_, _, _, hey, hsq⟩ ↦ ?_⟩
  have h1 : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 = p := by norm_cast
  have h2 : (x₀ : ℤ) ^ 2 + (y₀ : ℤ) ^ 2 = p := by norm_cast
  have he1 : Even (y : ℤ) := by obtain ⟨k, rfl⟩ := hey; exact ⟨k, by push_cast; ring⟩
  have he2 : Even (y₀ : ℤ) := by obtain ⟨k, rfl⟩ := hey₀; exact ⟨k, by push_cast; ring⟩
  ext
  · exact Nat.pow_left_injective two_ne_zero
      (by exact_mod_cast fst_sq_eq_sq_of_sq_add_sq hp hp4 he1 he2 h1 h2)
  · exact Nat.pow_left_injective two_ne_zero
      (by exact_mod_cast sq_eq_sq_of_sq_add_sq hp hp4 he1 he2 h1 h2)

end Prime

/-- Canonical positive even second coordinate `y` in the unique two-squares decomposition
`x² + y² = p` (`Odd x`, `Even y`, `0 < x`, `0 < y`) when `p` is prime with `p ≡ 1 (mod 4)`, and `0`
otherwise. -/
noncomputable def paleySumSqY (p : ℕ) : ℕ :=
  if h : p.Prime ∧ p % 4 = 1 then
    (Classical.choose (h.1.existsUnique_sq_add_sq_even h.2).exists).2
  else 0

/-- Definitional unfolding of `Nat.paleySumSqY`. -/
theorem paleySumSqY_def (p : ℕ) :
    paleySumSqY p = if h : p.Prime ∧ p % 4 = 1 then
      (Classical.choose (h.1.existsUnique_sq_add_sq_even h.2).exists).2 else 0 := rfl

/-- Outside primes congruent to `1` modulo `4`, `Nat.paleySumSqY` defaults to `0`. -/
@[simp]
theorem paleySumSqY_of_not {p : ℕ} (h : ¬ (p.Prime ∧ p % 4 = 1)) : paleySumSqY p = 0 := by
  rw [paleySumSqY_def, dite_eq_right h]

/-- Specification of `Nat.paleySumSqY` for primes `p ≡ 1 (mod 4)`. -/
theorem paleySumSqY_spec {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    0 < paleySumSqY p ∧ Even (paleySumSqY p) ∧
      ∃ x : ℕ, 0 < x ∧ Odd x ∧ x ^ 2 + paleySumSqY p ^ 2 = p := by
  rw [paleySumSqY_def, dite_eq_left ⟨hp, hp4⟩]
  have hs := Classical.choose_spec (hp.existsUnique_sq_add_sq_even hp4).exists
  exact ⟨hs.2.1, hs.2.2.2.1, _, hs.1, hs.2.2.1, hs.2.2.2.2⟩

/-- For every prime `p ≡ 1 (mod 4)`, `Nat.paleySumSqY p` is strictly positive. -/
theorem paleySumSqY_pos {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) : 0 < paleySumSqY p :=
  (paleySumSqY_spec hp hp4).1

/-- `Nat.paleySumSqY p` is always even. -/
theorem paleySumSqY_even (p : ℕ) : Even (paleySumSqY p) := by
  by_cases h : p.Prime ∧ p % 4 = 1
  · exact (paleySumSqY_spec h.1 h.2).2.1
  · rw [paleySumSqY_of_not h]; exact Even.zero

/-- For every prime `p ≡ 1 (mod 4)`, there exists a positive odd `x` with
`x² + (paleySumSqY p)² = p`. -/
theorem paleySumSqY_sq_add {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    ∃ x : ℕ, 0 < x ∧ Odd x ∧ x ^ 2 + paleySumSqY p ^ 2 = p :=
  (paleySumSqY_spec hp hp4).2.2

/-- Characterization of `Nat.paleySumSqY p = y` for primes `p ≡ 1 (mod 4)`. -/
theorem paleySumSqY_eq_iff {p y : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    paleySumSqY p = y ↔ 0 < y ∧ Even y ∧ ∃ x : ℕ, Odd x ∧ x ^ 2 + y ^ 2 = p := by
  constructor
  · rintro rfl; obtain ⟨hypos, hyeven, x, _, hxodd, hsq⟩ := paleySumSqY_spec hp hp4
    exact ⟨hypos, hyeven, x, hxodd, hsq⟩
  · rintro ⟨_, hyeven, x, _, hsq⟩
    obtain ⟨_, hyeven₀, x₀, _, _, hsq₀⟩ := paleySumSqY_spec hp hp4
    have h1 : (x₀ : ℤ) ^ 2 + (paleySumSqY p : ℤ) ^ 2 = p := by norm_cast
    have h2 : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 = p := by norm_cast
    have he1 : Even (paleySumSqY p : ℤ) := by
      obtain ⟨k, hk⟩ := hyeven₀; exact ⟨k, by rw [hk]; push_cast; ring⟩
    have he2 : Even (y : ℤ) := by obtain ⟨k, rfl⟩ := hyeven; exact ⟨k, by push_cast; ring⟩
    exact Nat.pow_left_injective two_ne_zero
      (by exact_mod_cast hp.sq_eq_sq_of_sq_add_sq hp4 he1 he2 h1 h2)

/-- Any integer decomposition `x² + y² = p` with `Even y` has `y² = (paleySumSqY p)²`. -/
theorem paleySumSqY_sq_eq_of_sq_add_sq {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    {x y : ℤ} (hy : Even y) (hsq : x ^ 2 + y ^ 2 = p) : (paleySumSqY p : ℤ) ^ 2 = y ^ 2 := by
  obtain ⟨_, hyeven₀, x₀, _, _, hsq₀⟩ := paleySumSqY_spec hp hp4
  have h1 : (x₀ : ℤ) ^ 2 + (paleySumSqY p : ℤ) ^ 2 = p := by norm_cast
  have he1 : Even (paleySumSqY p : ℤ) := by
    obtain ⟨k, hk⟩ := hyeven₀; exact ⟨k, by rw [hk]; push_cast; ring⟩
  exact hp.sq_eq_sq_of_sq_add_sq hp4 he1 hy h1 hsq

/-- Concrete two-squares witness at `p = 5`: `Nat.paleySumSqY 5 = 2`. -/
theorem paleySumSqY_five : paleySumSqY 5 = 2 :=
  (paleySumSqY_eq_iff (by decide) (by decide)).mpr
    ⟨by decide, by decide, 1, by decide, by decide⟩

/-- Concrete two-squares witness at `p = 13`: `Nat.paleySumSqY 13 = 2`. -/
theorem paleySumSqY_thirteen : paleySumSqY 13 = 2 :=
  (paleySumSqY_eq_iff (by decide) (by decide)).mpr
    ⟨by decide, by decide, 3, by decide, by decide⟩

end Nat
