module

public import Mathlib.Algebra.Field.Rat

import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Euler–Fermat Quartic Descent and Rational Points on $y^2 = x^3 - 1$ and $y^2 = x^3 + 27$

Diophantine descent theorems over $\mathbb{Z}$ and $\mathbb{Q}$ proved under standard Lean axioms:

1. **Euler–Fermat quartic descent (`Int.not_quartic_add_three_sq_eq_sq`)**: the equation
   $x^4 + 3 x^2 y^2 + 3 y^4 = z^2$ has no integer solutions with $y \ne 0$.
2. **Rational points on $y^2 = x^3 - 1$ (`Rat.weierstrass_sub_one_y_eq_zero`)**: the only rational
   point on $y^2 = x^3 - 1$ is $(1, 0)$.
3. **Rational points on $y^2 = x^3 + 27$ (`Rat.weierstrass_add_twentySeven_y_eq_zero`)**: the only
   rational point on $y^2 = x^3 + 27$ is $(-3, 0)$, proved via the $3$-isogeny to
   $y_1^2 = x_1^3 - 1$.

## Main declarations

- `Int.not_quartic_add_three_sq_eq_sq`, `Int.quartic_add_three_sq_eq_sq_iff`
- `Rat.weierstrass_sub_one_y_eq_zero`, `Rat.weierstrass_sub_one_iff`
- `Rat.weierstrass_add_twentySeven_y_eq_zero`, `Rat.weierstrass_add_twentySeven_iff`
-/

public section

/-! ### 1. Coprime-factorization and modular congruence helpers -/

private lemma nat_exists_eq_pow_of_mul_eq_pow {a b c k : ℕ} (hk : k ≠ 0) (hab : Nat.Coprime a b)
    (h : a * b = c ^ k) : ∃ u v : ℕ, a = u ^ k ∧ b = v ^ k ∧ u * v = c := by
  have hu : IsUnit (gcd a b) := by simpa [gcd_eq_nat_gcd] using hab.gcd_eq_one
  have hu' : IsUnit (gcd b a) := by simpa [gcd_eq_nat_gcd] using hab.symm.gcd_eq_one
  obtain ⟨u, hu_eq⟩ := exists_eq_pow_of_mul_eq_pow hu h
  obtain ⟨v, hv_eq⟩ := exists_eq_pow_of_mul_eq_pow hu' (mul_comm a b ▸ h)
  refine ⟨u, v, hu_eq, hv_eq, Nat.pow_left_injective hk ?_⟩
  dsimp only
  rw [mul_pow, ← hu_eq, ← hv_eq, h]

private lemma nat_mul_eq_three_mul_pow_four {a b c : ℕ} (hab : Nat.Coprime a b)
    (h : a * b = 3 * c ^ 4) :
    (∃ u v : ℕ, a = 3 * u ^ 4 ∧ b = v ^ 4 ∧ u * v = c) ∨
      (∃ u v : ℕ, a = u ^ 4 ∧ b = 3 * v ^ 4 ∧ u * v = c) := by
  have h3dvd : 3 ∣ a * b := ⟨c ^ 4, h⟩
  rcases Nat.prime_three.dvd_mul.mp h3dvd with ⟨a₁, rfl⟩ | ⟨b₁, rfl⟩
  · have hcop : Nat.Coprime a₁ b := hab.coprime_dvd_left (dvd_mul_left a₁ 3)
    have hpow : a₁ * b = c ^ 4 := by linarith
    obtain ⟨u, v, rfl, rfl, huv⟩ :=
      nat_exists_eq_pow_of_mul_eq_pow (by decide : 4 ≠ 0) hcop hpow
    exact Or.inl ⟨u, v, rfl, rfl, huv⟩
  · have hcop : Nat.Coprime a b₁ := hab.coprime_dvd_right (dvd_mul_left b₁ 3)
    have hpow : a * b₁ = c ^ 4 := by linarith
    obtain ⟨u, v, rfl, rfl, huv⟩ :=
      nat_exists_eq_pow_of_mul_eq_pow (by decide : 4 ≠ 0) hcop hpow
    exact Or.inr ⟨u, v, rfl, rfl, huv⟩

private lemma nat_mul_eq_fortyEight_mul_pow_four {s t c : ℕ} (hst : Nat.Coprime s t)
    (h : s * t = 48 * c ^ 4) :
    (∃ u v : ℕ, ((s = 48 * u ^ 4 ∧ t = v ^ 4) ∨ (s = v ^ 4 ∧ t = 48 * u ^ 4)) ∧ u * v = c) ∨
      (∃ u v : ℕ, ((s = 16 * u ^ 4 ∧ t = 3 * v ^ 4) ∨ (s = 3 * v ^ 4 ∧ t = 16 * u ^ 4)) ∧
        u * v = c) := by
  have h2dvd : 2 ∣ s * t := ⟨24 * c ^ 4, by linarith⟩
  rcases Nat.prime_two.dvd_mul.mp h2dvd with h2s | h2t
  · have ht_odd : ¬ 2 ∣ t := fun h2t ↦ absurd (Nat.dvd_gcd h2s h2t) (by rw [hst.gcd_eq_one]; decide)
    have h16dvd : 16 ∣ s :=
      (Nat.Coprime.pow_left 4 (Nat.prime_two.coprime_iff_not_dvd.mpr ht_odd)).dvd_of_dvd_mul_right
        ⟨3 * c ^ 4, by linarith⟩
    obtain ⟨s₁, rfl⟩ := h16dvd
    have hcop : Nat.Coprime s₁ t := hst.coprime_dvd_left (dvd_mul_left s₁ 16)
    have hs1t : s₁ * t = 3 * c ^ 4 := by linarith
    rcases nat_mul_eq_three_mul_pow_four hcop hs1t with
      ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩
    · exact Or.inl ⟨u, v, Or.inl ⟨by ring, rfl⟩, huv⟩
    · exact Or.inr ⟨u, v, Or.inl ⟨rfl, rfl⟩, huv⟩
  · have hs_odd : ¬ 2 ∣ s := fun h2s ↦ absurd (Nat.dvd_gcd h2s h2t) (by rw [hst.gcd_eq_one]; decide)
    have h16dvd : 16 ∣ t :=
      (Nat.Coprime.pow_left 4 (Nat.prime_two.coprime_iff_not_dvd.mpr hs_odd)).dvd_of_dvd_mul_left
        ⟨3 * c ^ 4, by linarith⟩
    obtain ⟨t₁, rfl⟩ := h16dvd
    have hcop : Nat.Coprime s t₁ := hst.coprime_dvd_right (dvd_mul_left t₁ 16)
    have hst1 : s * t₁ = 3 * c ^ 4 := by linarith
    rcases nat_mul_eq_three_mul_pow_four (Nat.coprime_comm.mp hcop) (mul_comm s t₁ ▸ hst1) with
      ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩
    · exact Or.inl ⟨u, v, Or.inr ⟨rfl, by ring⟩, huv⟩
    · exact Or.inr ⟨u, v, Or.inr ⟨rfl, rfl⟩, huv⟩

private lemma int_zmod4_sq_eq_one {x : ℤ} (hx : ¬ 2 ∣ x) : (x : ZMod 4) ^ 2 = 1 := by
  have hmod : x % 4 = 1 ∨ x % 4 = 3 := by omega
  obtain ⟨k, hk⟩ : ∃ k, x = 4 * k + x % 4 := ⟨x / 4, by omega⟩
  have h4 : (4 : ZMod 4) = 0 := by decide
  rcases hmod with hm | hm <;>
    · rw [hk, hm]; push_cast; rw [h4, zero_mul, zero_add]; decide

private lemma nat_zmod4_pow4_eq_one {n : ℕ} (hn : ¬ 2 ∣ n) : (n : ZMod 4) ^ 4 = 1 := by
  have hsq : ((n : ℤ) : ZMod 4) ^ 2 = 1 := int_zmod4_sq_eq_one (by exact_mod_cast hn)
  have hsq' : (n : ZMod 4) ^ 2 = 1 := by simpa using hsq
  calc
    (n : ZMod 4) ^ 4 = ((n : ZMod 4) ^ 2) ^ 2 := by ring
    _ = 1 ^ 2 := by rw [hsq']
    _ = 1 := one_pow 2

private lemma int_zmod8_sq_eq_one {x : ℤ} (hx : ¬ 2 ∣ x) : (x : ZMod 8) ^ 2 = 1 := by
  have hmod : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  obtain ⟨k, hk⟩ : ∃ k, x = 8 * k + x % 8 := ⟨x / 8, by omega⟩
  have h8 : (8 : ZMod 8) = 0 := by decide
  rcases hmod with hm | hm | hm | hm <;>
    · rw [hk, hm]; push_cast; rw [h8, zero_mul, zero_add]; decide

private lemma nat_zmod8_pow4_eq_one {n : ℕ} (hn : ¬ 2 ∣ n) : (n : ZMod 8) ^ 4 = 1 := by
  have hsq : ((n : ℤ) : ZMod 8) ^ 2 = 1 := int_zmod8_sq_eq_one (by exact_mod_cast hn)
  have hsq' : (n : ZMod 8) ^ 2 = 1 := by simpa using hsq
  calc
    (n : ZMod 8) ^ 4 = ((n : ZMod 8) ^ 2) ^ 2 := by ring
    _ = 1 ^ 2 := by rw [hsq']
    _ = 1 := one_pow 2

private lemma rat_not_isSquare_three : ¬ IsSquare (3 : ℚ) := by
  rintro ⟨r, hr⟩
  let a : ℤ := r.num
  let b : ℕ := r.den
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
  have hrq : r = (a : ℚ) / b := (Rat.num_div_den r).symm
  have hmul : (a : ℚ) ^ 2 = 3 * (b : ℚ) ^ 2 := by
    rw [hrq] at hr
    have h3 : (3 : ℚ) = ((a : ℚ) / b) * ((a : ℚ) / b) := hr
    field_simp [hb0] at h3
    linarith
  have hz : a ^ 2 = 3 * (b : ℤ) ^ 2 := by exact_mod_cast hmul
  have hn : a.natAbs ^ 2 = 3 * b ^ 2 := by
    have := congrArg Int.natAbs hz
    simpa [Int.natAbs_pow, Int.natAbs_mul] using this
  obtain ⟨a₁, ha₁⟩ := Nat.prime_three.dvd_of_dvd_pow ⟨b ^ 2, hn⟩
  have hn1 : 3 * a₁ ^ 2 = b ^ 2 := by rw [ha₁] at hn; linarith
  have h3b : 3 ∣ b := Nat.prime_three.dvd_of_dvd_pow ⟨a₁ ^ 2, hn1.symm⟩
  exact absurd (Nat.dvd_gcd ⟨a₁, ha₁⟩ h3b) (by rw [r.reduced.gcd_eq_one]; decide)

/-! ### 2. Euler–Fermat quartic descent: `x ^ 4 + 3 * x ^ 2 * y ^ 2 + 3 * y ^ 4 = z ^ 2` -/

private lemma quartic_mod_four_not_sq {x y z : ℤ} (hy : ¬ 2 ∣ y) :
    x ^ 4 + 3 * x ^ 2 * y ^ 2 + 3 * y ^ 4 ≠ z ^ 2 := by
  have hy4 : (y : ZMod 4) ^ 2 = 1 := int_zmod4_sq_eq_one hy
  have hsq : ∀ t : ZMod 4, t ^ 2 = 0 ∨ t ^ 2 = 1 := by decide
  intro h
  have hz4 := congrArg (Int.cast : ℤ → ZMod 4) h
  push_cast at hz4
  rw [show (y : ZMod 4) ^ 4 = ((y : ZMod 4) ^ 2) ^ 2 by ring, hy4, one_pow,
    show (x : ZMod 4) ^ 4 = ((x : ZMod 4) ^ 2) ^ 2 by ring] at hz4
  rcases hsq (x : ZMod 4) with hx | hx <;> rcases hsq (z : ZMod 4) with hz | hz <;>
    · rw [hx, hz] at hz4
      revert hz4
      decide

private lemma case4a_odd_mod_eight {x : ℤ} {a b : ℕ} (ha : ¬ 2 ∣ a) (hb : 2 ∣ b) (hx : ¬ 2 ∣ x) :
    (b : ℤ) ^ 4 - 3 * (a : ℤ) ^ 4 ≠ x ^ 2 + 6 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 := by
  have hx_odd : (x : ZMod 8) ^ 2 = 1 := int_zmod8_sq_eq_one hx
  have ha_odd : (a : ZMod 8) ^ 4 = 1 := nat_zmod8_pow4_eq_one ha
  obtain ⟨b₁, rfl⟩ := hb
  intro h
  have h8 := congrArg (Int.cast : ℤ → ZMod 8) h
  push_cast at h8
  have h16 : (16 : ZMod 8) = 0 := by decide
  have h24 : (24 : ZMod 8) = 0 := by decide
  have hb4 : (2 * (b₁ : ZMod 8)) ^ 4 = 0 := by
    calc
      (2 * (b₁ : ZMod 8)) ^ 4 = (16 : ZMod 8) * (b₁ : ZMod 8) ^ 4 := by ring
      _ = 0 := by rw [h16, zero_mul]
  have h6 : (6 : ZMod 8) * (a : ZMod 8) ^ 2 * (2 * (b₁ : ZMod 8)) ^ 2 = 0 := by
    calc
      (6 : ZMod 8) * (a : ZMod 8) ^ 2 * (2 * (b₁ : ZMod 8)) ^ 2 =
          (24 : ZMod 8) * ((a : ZMod 8) ^ 2 * (b₁ : ZMod 8) ^ 2) := by ring
      _ = 0 := by rw [h24, zero_mul]
  rw [hb4, h6, ha_odd, hx_odd] at h8
  revert h8
  decide

private lemma case4b_mod_four {x : ℤ} {a b : ℕ} (hx : ¬ 2 ∣ x) (hcop : Nat.Coprime a b)
    (hodd_diff : Odd (((3 : ℤ) * (b : ℤ) ^ 4 - (a : ℤ) ^ 4).natAbs)) :
    3 * (b : ℤ) ^ 4 - (a : ℤ) ^ 4 ≠ x ^ 2 + 6 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 := by
  have hx4 : (x : ZMod 4) ^ 2 = 1 := int_zmod4_sq_eq_one hx
  have h2ab : 2 ∣ a ∨ 2 ∣ b := by
    by_contra h
    push Not at h
    obtain ⟨ka, hka⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
    obtain ⟨kb, hkb⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
    have h2dvd_z : (2 : ℤ) ∣ 3 * (b : ℤ) ^ 4 - (a : ℤ) ^ 4 := by
      rw [hka, hkb]
      push_cast
      refine ⟨24 * (kb : ℤ) ^ 4 + 48 * kb ^ 3 + 36 * kb ^ 2 + 12 * kb + 1 -
        (8 * (ka : ℤ) ^ 4 + 16 * ka ^ 3 + 12 * ka ^ 2 + 4 * ka), by ring⟩
    have h2dvd_n : 2 ∣ (3 * (b : ℤ) ^ 4 - (a : ℤ) ^ 4).natAbs := Int.natCast_dvd.mp h2dvd_z
    exact Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h2dvd_n) hodd_diff
  intro h
  have h4 := congrArg (Int.cast : ℤ → ZMod 4) h
  push_cast at h4
  have h16 : (16 : ZMod 4) = 0 := by decide
  have h24 : (24 : ZMod 4) = 0 := by decide
  rcases h2ab with ⟨a₁, rfl⟩ | ⟨b₁, rfl⟩
  · have hb_odd : ¬ 2 ∣ b := fun hb ↦ absurd (Nat.dvd_gcd (dvd_mul_right 2 a₁) hb)
      (by rw [hcop.gcd_eq_one]; decide)
    have hb4 : (b : ZMod 4) ^ 4 = 1 := nat_zmod4_pow4_eq_one hb_odd
    rw [Nat.cast_mul, Nat.cast_ofNat] at h4
    have ha4 : (2 * (a₁ : ZMod 4)) ^ 4 = 0 := by
      calc
        (2 * (a₁ : ZMod 4)) ^ 4 = (16 : ZMod 4) * (a₁ : ZMod 4) ^ 4 := by ring
        _ = 0 := by rw [h16, zero_mul]
    have h6 : (6 : ZMod 4) * (2 * (a₁ : ZMod 4)) ^ 2 * (b : ZMod 4) ^ 2 = 0 := by
      calc
        (6 : ZMod 4) * (2 * (a₁ : ZMod 4)) ^ 2 * (b : ZMod 4) ^ 2 =
            (24 : ZMod 4) * ((a₁ : ZMod 4) ^ 2 * (b : ZMod 4) ^ 2) := by ring
        _ = 0 := by rw [h24, zero_mul]
    rw [ha4, h6, hb4, hx4] at h4
    revert h4
    decide
  · have ha_odd : ¬ 2 ∣ a := fun ha ↦ absurd (Nat.dvd_gcd ha (dvd_mul_right 2 b₁))
      (by rw [hcop.gcd_eq_one]; decide)
    have ha4 : (a : ZMod 4) ^ 4 = 1 := nat_zmod4_pow4_eq_one ha_odd
    rw [Nat.cast_mul, Nat.cast_ofNat] at h4
    have hb4 : (2 * (b₁ : ZMod 4)) ^ 4 = 0 := by
      calc
        (2 * (b₁ : ZMod 4)) ^ 4 = (16 : ZMod 4) * (b₁ : ZMod 4) ^ 4 := by ring
        _ = 0 := by rw [h16, zero_mul]
    have h6 : (6 : ZMod 4) * (a : ZMod 4) ^ 2 * (2 * (b₁ : ZMod 4)) ^ 2 = 0 := by
      calc
        (6 : ZMod 4) * (a : ZMod 4) ^ 2 * (2 * (b₁ : ZMod 4)) ^ 2 =
            (24 : ZMod 4) * ((a : ZMod 4) ^ 2 * (b₁ : ZMod 4) ^ 2) := by ring
        _ = 0 := by rw [h24, zero_mul]
    rw [hb4, h6, ha4, hx4] at h4
    revert h4
    decide

private lemma descent_step_even_a {a₁ b : ℕ} {x : ℤ}
    (ha1_pos : 0 < a₁) (hab_cop : Nat.Coprime (2 * a₁) b)
    (hx_odd : ¬ 2 ∣ x)
    (heq_ab : (b : ℤ) ^ 4 - 3 * ((2 * a₁ : ℕ) : ℤ) ^ 4 =
      x ^ 2 + 6 * ((2 * a₁ : ℕ) : ℤ) ^ 2 * (b : ℤ) ^ 2) :
    ∃ u v : ℕ, 0 < u ∧ u ≤ a₁ ∧ Nat.Coprime v (2 * u) ∧
      (v : ℤ) ^ 4 + 3 * (v : ℤ) ^ 2 * ((2 * u : ℕ) : ℤ) ^ 2 +
        3 * ((2 * u : ℕ) : ℤ) ^ 4 = (b : ℤ) ^ 2 := by
  have hb_odd : ¬ 2 ∣ b := fun h2b ↦ absurd (Nat.dvd_gcd (dvd_mul_right 2 a₁) h2b)
    (by rw [hab_cop.gcd_eq_one]; decide)
  let B : ℤ := (b : ℤ) ^ 2 - 3 * ((2 * a₁ : ℕ) : ℤ) ^ 2
  have hBdef : B = (b : ℤ) ^ 2 - 12 * (a₁ : ℤ) ^ 2 := by dsimp [B]; ring
  have hB_sq : B ^ 2 - x ^ 2 = 12 * ((2 * a₁ : ℕ) : ℤ) ^ 4 := by
    have : B ^ 2 - 12 * ((2 * a₁ : ℕ) : ℤ) ^ 4 =
        (b : ℤ) ^ 4 - 3 * ((2 * a₁ : ℕ) : ℤ) ^ 4 -
          6 * ((2 * a₁ : ℕ) : ℤ) ^ 2 * (b : ℤ) ^ 2 := by dsimp [B]; ring
    linarith
  have hB_odd : ¬ 2 ∣ B := by
    rintro ⟨k, hk⟩
    have h2b2 : (2 : ℤ) ∣ (b : ℤ) ^ 2 := ⟨k + 6 * (a₁ : ℤ) ^ 2, by linarith⟩
    exact hb_odd (Int.natCast_dvd.mp (Int.prime_two.dvd_of_dvd_pow h2b2))
  have hB_abs_ge : (x.natAbs : ℤ) < B.natAbs := by
    have : (x.natAbs : ℤ) ^ 2 < (B.natAbs : ℤ) ^ 2 := by
      rw [Int.natAbs_sq, Int.natAbs_sq]
      have ha14 : 0 < ((2 * a₁ : ℕ) : ℤ) ^ 4 := by positivity
      linarith
    nlinarith [Int.natCast_nonneg B.natAbs, Int.natCast_nonneg x.natAbs]
  have hB_abs_odd : Odd (B.natAbs : ℤ) :=
    Int.not_even_iff_odd.mp (mt even_iff_two_dvd.mp fun h ↦
      hB_odd (Int.natCast_dvd.mpr (Int.natCast_dvd_natCast.mp h)))
  have hx_abs_odd : Odd (x.natAbs : ℤ) :=
    Int.not_even_iff_odd.mp (mt even_iff_two_dvd.mp fun h ↦
      hx_odd (Int.natCast_dvd.mpr (Int.natCast_dvd_natCast.mp h)))
  obtain ⟨sZ, hsZ⟩ : 2 ∣ (B.natAbs : ℤ) - x.natAbs :=
    even_iff_two_dvd.mp (hB_abs_odd.sub_odd hx_abs_odd)
  obtain ⟨tZ, htZ⟩ : 2 ∣ (B.natAbs : ℤ) + x.natAbs :=
    even_iff_two_dvd.mp (hB_abs_odd.add_odd hx_abs_odd)
  have hs_pos : 0 < sZ := by linarith
  have ht_pos : 0 < tZ := by linarith
  have hst_mul : sZ * tZ = 48 * (a₁ : ℤ) ^ 4 := by
    have h4 : (2 * sZ) * (2 * tZ) = 192 * (a₁ : ℤ) ^ 4 := by
      rw [← hsZ, ← htZ]
      have hsq' : (B.natAbs : ℤ) ^ 2 - (x.natAbs : ℤ) ^ 2 =
          12 * ((2 * a₁ : ℕ) : ℤ) ^ 4 := by rw [Int.natAbs_sq, Int.natAbs_sq, hB_sq]
      have h192 : 12 * ((2 * a₁ : ℕ) : ℤ) ^ 4 = 192 * (a₁ : ℤ) ^ 4 := by push_cast; ring
      linarith
    linarith
  have hst_sum : sZ + tZ = B.natAbs := by linarith
  let s : ℕ := sZ.toNat
  let t : ℕ := tZ.toNat
  have hs_eq : (s : ℤ) = sZ := Int.toNat_of_nonneg hs_pos.le
  have ht_eq : (t : ℤ) = tZ := Int.toNat_of_nonneg ht_pos.le
  have hst_nat : s * t = 48 * a₁ ^ 4 := by zify; rw [hs_eq, ht_eq, hst_mul]
  have hst_cop : Nat.Coprime s t := by
    by_contra hnc
    obtain ⟨p, hp, hps, hpt⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hpB_nat : (p : ℤ) ∣ (B.natAbs : ℤ) := by
      rw [← hst_sum, ← hs_eq, ← ht_eq]
      exact dvd_add (Int.natCast_dvd.mpr hps) (Int.natCast_dvd.mpr hpt)
    have hpB : (p : ℤ) ∣ B := Int.dvd_natAbs.mp hpB_nat
    have hp_ne_2 : p ≠ 2 := by rintro rfl; exact hB_odd hpB
    have hps2 : p ^ 2 ∣ 48 * a₁ ^ 4 := by rw [sq, ← hst_nat]; exact mul_dvd_mul hps hpt
    have hpa1 : p ∣ a₁ := by
      by_contra hna1
      have hp48 : p ^ 2 ∣ 48 :=
        (((hp.coprime_iff_not_dvd.mpr hna1).pow_left 2).pow_right 4).dvd_of_dvd_mul_right hps2
      have hp_le : p ≤ 6 := by nlinarith [Nat.le_of_dvd (by decide) hp48]
      have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
      have hp_odd : p % 2 = 1 := by have := hp.eq_two_or_odd; omega
      have hbot : ∀ q : ℕ, 3 ≤ q → q ≤ 6 → q % 2 = 1 → ¬ (q ^ 2 ∣ 48) := by decide
      exact hbot p hp_ge3 hp_le hp_odd hp48
    obtain ⟨k, hk⟩ := hpB
    have ⟨l, hl⟩ := hpa1
    have hpb2 : (p : ℤ) ∣ (b : ℤ) ^ 2 := by
      refine ⟨k + 12 * a₁ * l, ?_⟩
      have hlz : (a₁ : ℤ) = p * l := by exact_mod_cast hl
      linear_combination -hBdef + hk + 12 * (a₁ : ℤ) * hlz
    have hpb : p ∣ b := Int.natCast_dvd.mp (hp_int.dvd_of_dvd_pow hpb2)
    exact hp.ne_one (Nat.dvd_one.mp
      (hab_cop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_mul_of_dvd_right hpa1 2) hpb))
  have hB_mod4 : (B : ZMod 4) = 1 := by
    have hb4 : ((b : ℤ) : ZMod 4) ^ 2 = 1 :=
      int_zmod4_sq_eq_one (by exact_mod_cast hb_odd)
    have hb4' : (b : ZMod 4) ^ 2 = 1 := by simpa using hb4
    have hBmod : (B : ZMod 4) = (b : ZMod 4) ^ 2 - (12 : ZMod 4) * (a₁ : ZMod 4) ^ 2 := by
      rw [hBdef]; push_cast; ring
    rw [hBmod, hb4', show (12 : ZMod 4) = 0 by decide, zero_mul, sub_zero]
  rcases nat_mul_eq_fortyEight_mul_pow_four hst_cop hst_nat with
    ⟨u, v, huv_eq, huv⟩ | ⟨u, v, huv_eq, huv⟩
  · have hs_add_t : s + t = 48 * u ^ 4 + v ^ 4 := by
      rcases huv_eq with ⟨hs', ht'⟩ | ⟨hs', ht'⟩ <;> omega
    have hBn_eq : (B.natAbs : ℤ) = 48 * (u : ℤ) ^ 4 + (v : ℤ) ^ 4 := by
      have : (s : ℤ) + t = B.natAbs := by rw [hs_eq, ht_eq, hst_sum]
      zify at hs_add_t; linarith
    have hv_odd : ¬ 2 ∣ v := fun h2v ↦ hB_odd (Int.dvd_natAbs.mp
      (by rw [← hst_sum, ← hs_eq, ← ht_eq]; exact_mod_cast (by
        rw [hs_add_t]; exact dvd_add ⟨24 * u ^ 4, by ring⟩ (dvd_pow h2v (by decide)) : 2 ∣ s + t)))
    have hv4 : (v : ZMod 4) ^ 4 = 1 := nat_zmod4_pow4_eq_one hv_odd
    have hB_pos : 0 < B := by
      by_contra hle
      have hneg : B < 0 := lt_of_le_of_ne (not_lt.mp hle) (fun h0 ↦ hB_odd (h0 ▸ dvd_zero 2))
      have hBn : (B.natAbs : ℤ) = -B := Int.ofNat_natAbs_of_nonpos hneg.le
      have hmod4 := congrArg (Int.cast : ℤ → ZMod 4) (hBn.symm.trans hBn_eq)
      push_cast at hmod4
      rw [hB_mod4, show (48 : ZMod 4) = 0 by decide, zero_mul, zero_add, hv4] at hmod4
      revert hmod4; decide
    have hB_val : B = 48 * (u : ℤ) ^ 4 + (v : ℤ) ^ 4 := by
      have : (B.natAbs : ℤ) = B := Int.natAbs_of_nonneg hB_pos.le; linarith
    have hrec : (v : ℤ) ^ 4 + 3 * (v : ℤ) ^ 2 * ((2 * u : ℕ) : ℤ) ^ 2 +
        3 * ((2 * u : ℕ) : ℤ) ^ 4 = (b : ℤ) ^ 2 := by
      have ha1z : (a₁ : ℤ) = (u : ℤ) * (v : ℤ) := by exact_mod_cast huv.symm
      rw [hBdef, ha1z] at hB_val
      push_cast
      linear_combination -hB_val
    have hu_pos : 0 < u := by
      by_contra hu0; have : u = 0 := by omega
      simp [this] at huv; omega
    have hv_pos : 0 < v := by
      by_contra hv0; have : v = 0 := by omega
      simp [this] at huv; omega
    have hu_le : u ≤ a₁ := by rw [← huv]; exact Nat.le_mul_of_pos_right u hv_pos
    have huv_cop' : Nat.Coprime v (2 * u) := by
      have hst_c : Nat.Coprime (48 * u ^ 4) (v ^ 4) := by
        rcases huv_eq with ⟨hs', ht'⟩ | ⟨hs', ht'⟩
        · rw [← hs', ← ht']; exact hst_cop
        · rw [← ht', ← hs']; exact hst_cop.symm
      have h_uv : Nat.Coprime u v :=
        (Nat.coprime_pow_left_iff (by decide : 0 < 4) u v).mp
          ((Nat.coprime_pow_right_iff (by decide : 0 < 4) (u ^ 4) v).mp
            (hst_c.coprime_dvd_left (dvd_mul_left _ _)))
      have h_v2 : Nat.Coprime v 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hv_odd).symm
      exact h_v2.mul_right h_uv.symm
    exact ⟨u, v, hu_pos, hu_le, huv_cop', hrec⟩
  · exfalso
    have hs_add_t : s + t = 16 * u ^ 4 + 3 * v ^ 4 := by
      rcases huv_eq with ⟨hs', ht'⟩ | ⟨hs', ht'⟩ <;> omega
    have hBn_eq : (B.natAbs : ℤ) = 16 * (u : ℤ) ^ 4 + 3 * (v : ℤ) ^ 4 := by
      have : (s : ℤ) + t = B.natAbs := by rw [hs_eq, ht_eq, hst_sum]
      zify at hs_add_t; linarith
    have hv_odd : ¬ 2 ∣ v := fun h2v ↦ hB_odd (Int.dvd_natAbs.mp
      (by rw [← hst_sum, ← hs_eq, ← ht_eq]; exact_mod_cast (by
        rw [hs_add_t]; exact dvd_add ⟨8 * u ^ 4, by ring⟩
          (dvd_mul_of_dvd_right (dvd_pow h2v (by decide)) 3) : 2 ∣ s + t)))
    have hv4 : (v : ZMod 4) ^ 4 = 1 := nat_zmod4_pow4_eq_one hv_odd
    have hB_neg : B < 0 := by
      by_contra hge
      have hpos : 0 ≤ B := not_lt.mp hge
      have hBn : (B.natAbs : ℤ) = B := Int.natAbs_of_nonneg hpos
      have hmod4 := congrArg (Int.cast : ℤ → ZMod 4) (hBn.symm.trans hBn_eq)
      push_cast at hmod4
      rw [hB_mod4, show (16 : ZMod 4) = 0 by decide, zero_mul, zero_add, hv4] at hmod4
      revert hmod4; decide
    have hBn : (B.natAbs : ℤ) = -B := Int.ofNat_natAbs_of_nonpos hB_neg.le
    have ha1z : (a₁ : ℤ) = (u : ℤ) * (v : ℤ) := by exact_mod_cast huv.symm
    have hdisc : (8 * (u : ℤ) ^ 2 - 3 * (v : ℤ) ^ 2) ^ 2 + 3 * (v : ℤ) ^ 4 + 4 * (b : ℤ) ^ 2 =
        0 := by
      have hEq : -(4 : ℤ) * (-((b : ℤ) ^ 2 - 12 * ((u : ℤ) * (v : ℤ)) ^ 2)) =
          -(4 : ℤ) * (16 * (u : ℤ) ^ 4 + 3 * (v : ℤ) ^ 4) := by
        rw [← ha1z, ← hBdef, ← hBn, hBn_eq]
      linear_combination hEq
    have hv_pos : 0 < (v : ℤ) := by
      by_contra hv0; have : v = 0 := by omega
      simp [this] at hv_odd
    have hv4_pos : 0 < 3 * (v : ℤ) ^ 4 := by positivity
    nlinarith [sq_nonneg (8 * (u : ℤ) ^ 2 - 3 * (v : ℤ) ^ 2), sq_nonneg (b : ℤ)]

private lemma not_quartic_add_three_sq_eq_sq_coprime :
    ∀ m : ℕ, 0 < m → ∀ x y z : ℤ, y.natAbs = m → Nat.Coprime x.natAbs y.natAbs →
      x ^ 4 + 3 * x ^ 2 * y ^ 2 + 3 * y ^ 4 ≠ z ^ 2 := by
  intro m
  refine Nat.strong_induction_on m ?_
  intro m ih hm x y z hy_abs hxy_cop heq
  have h2y : 2 ∣ y := by
    by_contra h2y
    exact quartic_mod_four_not_sq h2y heq
  obtain ⟨y₁, rfl⟩ := h2y
  have hy1_abs : 0 < y₁.natAbs := by
    have : (2 * y₁).natAbs = 2 * y₁.natAbs := by simp [Int.natAbs_mul]
    omega
  have hx_odd : ¬ 2 ∣ x := fun h2x ↦ by
    have hd : 2 ∣ Nat.gcd x.natAbs (2 * y₁).natAbs :=
      Nat.dvd_gcd (Int.natCast_dvd.mp h2x) (by simp [Int.natAbs_mul])
    rw [hxy_cop.gcd_eq_one] at hd
    omega
  have hz_abs_sq : (z.natAbs : ℤ) ^ 2 = (x ^ 2 + 6 * y₁ ^ 2) ^ 2 + 12 * y₁ ^ 4 := by
    rw [Int.natAbs_sq, ← heq]
    ring
  let A : ℤ := x ^ 2 + 6 * y₁ ^ 2
  have hA_pos : 0 < A := by
    have hx1 : 0 < x ^ 2 := sq_pos_of_ne_zero fun h0 ↦ hx_odd (h0 ▸ dvd_zero 2)
    nlinarith [sq_nonneg y₁]
  have hz_gt : A < (z.natAbs : ℤ) := by
    have hy1_nz : y₁ ≠ 0 := Int.natAbs_pos.mp hy1_abs
    have hy1_pos : 0 < y₁ ^ 4 := by positivity
    have hsq : A ^ 2 < (z.natAbs : ℤ) ^ 2 := by
      rw [hz_abs_sq]
      nlinarith [show A = x ^ 2 + 6 * y₁ ^ 2 from rfl]
    nlinarith [Int.natCast_nonneg z.natAbs]
  have hA_odd : ¬ 2 ∣ A := fun ⟨k, hk⟩ ↦
    hx_odd (Int.prime_two.dvd_of_dvd_pow (n := 2) ⟨k - 3 * y₁ ^ 2, by
      linarith [show A = x ^ 2 + 6 * y₁ ^ 2 from rfl]⟩)
  have hz_odd : ¬ 2 ∣ (z.natAbs : ℤ) := fun h2z ↦ by
    have h2z2 : 2 ∣ (z.natAbs : ℤ) ^ 2 := dvd_pow h2z (by decide)
    rw [hz_abs_sq] at h2z2
    obtain ⟨k, hk⟩ := h2z2
    exact hA_odd (Int.prime_two.dvd_of_dvd_pow (n := 2) ⟨k - 6 * y₁ ^ 4, by
      linarith [show A = x ^ 2 + 6 * y₁ ^ 2 from rfl]⟩)
  obtain ⟨uZ, huZ⟩ : 2 ∣ (z.natAbs : ℤ) - A :=
    even_iff_two_dvd.mp ((Int.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hz_odd)).sub_odd
      (Int.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hA_odd)))
  obtain ⟨vZ, hvZ⟩ : 2 ∣ (z.natAbs : ℤ) + A :=
    even_iff_two_dvd.mp ((Int.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hz_odd)).add_odd
      (Int.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hA_odd)))
  have hu_pos : 0 < uZ := by linarith
  have hv_pos : 0 < vZ := by linarith
  have huv_mul : uZ * vZ = 3 * y₁ ^ 4 := by
    have : (2 * uZ) * (2 * vZ) = 12 * y₁ ^ 4 := by
      rw [← huZ, ← hvZ]
      linarith [hz_abs_sq, show A = x ^ 2 + 6 * y₁ ^ 2 from rfl]
    linarith
  have hv_sub_u : vZ - uZ = A := by linarith
  have huv_cop : Nat.Coprime uZ.natAbs vZ.natAbs := by
    by_contra hnc
    obtain ⟨p, hp, hpu, hpv⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hpu_z : (p : ℤ) ∣ uZ := Int.natCast_dvd.mpr hpu
    have hpv_z : (p : ℤ) ∣ vZ := Int.natCast_dvd.mpr hpv
    have hpA : (p : ℤ) ∣ A := hv_sub_u ▸ dvd_sub hpv_z hpu_z
    have hp_sq_dvd : (p : ℤ) ^ 2 ∣ 3 * y₁ ^ 4 := by
      rw [sq, ← huv_mul]; exact mul_dvd_mul hpu_z hpv_z
    have hpy1 : (p : ℤ) ∣ y₁ := by
      by_contra hnpy1
      have hcop : IsCoprime ((p : ℤ) ^ 2) (y₁ ^ 4) :=
        ((hp_int.coprime_iff_not_dvd.mpr hnpy1).pow_left).pow_right
      have hpn : p ^ 2 ∣ 3 := Int.natCast_dvd_natCast.mp (hcop.dvd_of_dvd_mul_right hp_sq_dvd)
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith [Nat.le_of_dvd (by decide) hpn]
    have hpx2 : (p : ℤ) ∣ x ^ 2 := by
      obtain ⟨k, hk⟩ := hpA
      obtain ⟨l, hl⟩ := hpy1
      have hAdef : A = x ^ 2 + 6 * y₁ ^ 2 := rfl
      exact ⟨k - 6 * y₁ * l, by linear_combination -hAdef + hk - 6 * y₁ * hl⟩
    have hpx_nat : p ∣ x.natAbs := Int.natCast_dvd.mp (hp_int.dvd_of_dvd_pow hpx2)
    have hpy_nat : p ∣ (2 * y₁).natAbs := by
      rw [Int.natAbs_mul]; exact dvd_mul_of_dvd_right (Int.natCast_dvd.mp hpy1) _
    exact hp.ne_one (Nat.dvd_one.mp (hxy_cop.gcd_eq_one ▸ Nat.dvd_gcd hpx_nat hpy_nat))
  have huv_nat : uZ.natAbs * vZ.natAbs = 3 * y₁.natAbs ^ 4 := by
    have := congrArg Int.natAbs huv_mul
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  rcases nat_mul_eq_three_mul_pow_four huv_cop huv_nat with
    ⟨a, b, hua, hvb, hab⟩ | ⟨a, b, hua, hvb, hab⟩
  · have hu_eq : uZ = 3 * (a : ℤ) ^ 4 := by
      have : (uZ.natAbs : ℤ) = 3 * (a : ℤ) ^ 4 := by exact_mod_cast hua
      linarith [Int.natAbs_of_nonneg hu_pos.le]
    have hv_eq : vZ = (b : ℤ) ^ 4 := by
      have : (vZ.natAbs : ℤ) = (b : ℤ) ^ 4 := by exact_mod_cast hvb
      linarith [Int.natAbs_of_nonneg hv_pos.le]
    have hab_cop : Nat.Coprime a b := by
      have hcop4 : Nat.Coprime (3 * a ^ 4) (b ^ 4) := hua ▸ hvb ▸ huv_cop
      exact (Nat.coprime_pow_left_iff (by decide : 0 < 4) a b).mp
        ((Nat.coprime_pow_right_iff (by decide : 0 < 4) (a ^ 4) b).mp
          (hcop4.coprime_dvd_left (dvd_mul_left _ _)))
    have ha_pos : 0 < a := by
      by_contra ha0; have : a = 0 := by omega
      simp [this] at hu_eq; omega
    have hb_pos : 0 < b := by
      by_contra hb0; have : b = 0 := by omega
      simp [this] at hv_eq; omega
    have hy1_sq : y₁ ^ 2 = (a : ℤ) ^ 2 * (b : ℤ) ^ 2 := by
      calc
        y₁ ^ 2 = (y₁.natAbs : ℤ) ^ 2 := (Int.natAbs_sq y₁).symm
        _ = ((a * b : ℕ) : ℤ) ^ 2 := by rw [hab]
        _ = (a : ℤ) ^ 2 * (b : ℤ) ^ 2 := by push_cast; ring
    have heq_ab : (b : ℤ) ^ 4 - 3 * (a : ℤ) ^ 4 = x ^ 2 + 6 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 := by
      have hAdef : A = x ^ 2 + 6 * y₁ ^ 2 := rfl
      rw [← hu_eq, ← hv_eq, hv_sub_u, hAdef, hy1_sq]
      ring
    have h2_or : 2 ∣ a ∨ 2 ∣ b := by
      by_contra hneither
      push Not at hneither
      obtain ⟨ka, rfl⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
      obtain ⟨kb, rfl⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
      have h_even : Even (((2 * kb + 1 : ℕ) : ℤ) ^ 4 - 3 * ((2 * ka + 1 : ℕ) : ℤ) ^ 4) := by
        refine ⟨8 * kb ^ 4 + 16 * kb ^ 3 + 12 * kb ^ 2 + 4 * kb -
          (24 * ka ^ 4 + 48 * ka ^ 3 + 36 * ka ^ 2 + 12 * ka + 1), ?_⟩
        push_cast; ring
      have h_odd : Odd (x ^ 2 + 6 * ((2 * ka + 1 : ℕ) : ℤ) ^ 2 * ((2 * kb + 1 : ℕ) : ℤ) ^ 2) :=
        (Int.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hx_odd)).pow.add_even
          ⟨3 * ((2 * ka + 1 : ℕ) : ℤ) ^ 2 * ((2 * kb + 1 : ℕ) : ℤ) ^ 2, by ring⟩
      exact Int.not_odd_iff_even.mpr h_even (heq_ab ▸ h_odd)
    rcases h2_or with ⟨a₁, rfl⟩ | h2b
    · obtain ⟨u, v, hu_pos, hu_le, huv_cop', hrec⟩ :=
        descent_step_even_a (by omega) hab_cop hx_odd heq_ab
      have hlt_m : (2 * u : ℤ).natAbs < m := by
        have h2u_abs : (2 * u : ℤ).natAbs = 2 * u := by simp [Int.natAbs_mul]
        have h2a_le : 2 * a₁ ≤ y₁.natAbs := by rw [← hab]; exact Nat.le_mul_of_pos_right _ hb_pos
        have hy_eq : m = 2 * y₁.natAbs := by rw [← hy_abs, Int.natAbs_mul]; rfl
        omega
      have huv_cop_z : Nat.Coprime (v : ℤ).natAbs (2 * u : ℤ).natAbs := by
        simpa [Int.natAbs_mul] using huv_cop'
      exact ih (2 * u : ℤ).natAbs hlt_m (by simp [Int.natAbs_mul]; omega) v (2 * u) b rfl
        huv_cop_z hrec
    · exact case4a_odd_mod_eight
        (fun h2a ↦ absurd (Nat.dvd_gcd h2a h2b) (by rw [hab_cop.gcd_eq_one]; decide))
        h2b hx_odd heq_ab
  · have hu_eq : uZ = (a : ℤ) ^ 4 := by
      have : (uZ.natAbs : ℤ) = (a : ℤ) ^ 4 := by exact_mod_cast hua
      linarith [Int.natAbs_of_nonneg hu_pos.le]
    have hv_eq : vZ = 3 * (b : ℤ) ^ 4 := by
      have : (vZ.natAbs : ℤ) = 3 * (b : ℤ) ^ 4 := by exact_mod_cast hvb
      linarith [Int.natAbs_of_nonneg hv_pos.le]
    have hab_cop : Nat.Coprime a b := by
      have hcop4 : Nat.Coprime (a ^ 4) (3 * b ^ 4) := hua ▸ hvb ▸ huv_cop
      exact (Nat.coprime_pow_left_iff (by decide : 0 < 4) a b).mp
        ((Nat.coprime_pow_right_iff (by decide : 0 < 4) (a ^ 4) b).mp
          (hcop4.coprime_dvd_right (dvd_mul_left _ _)))
    have hy1_sq : y₁ ^ 2 = (a : ℤ) ^ 2 * (b : ℤ) ^ 2 := by
      calc
        y₁ ^ 2 = (y₁.natAbs : ℤ) ^ 2 := (Int.natAbs_sq y₁).symm
        _ = ((a * b : ℕ) : ℤ) ^ 2 := by rw [hab]
        _ = (a : ℤ) ^ 2 * (b : ℤ) ^ 2 := by push_cast; ring
    have heq_ab : 3 * (b : ℤ) ^ 4 - (a : ℤ) ^ 4 = x ^ 2 + 6 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 := by
      have hAdef : A = x ^ 2 + 6 * y₁ ^ 2 := rfl
      rw [← hu_eq, ← hv_eq, hv_sub_u, hAdef, hy1_sq]
      ring
    have hodd_diff : Odd (((3 : ℤ) * (b : ℤ) ^ 4 - (a : ℤ) ^ 4).natAbs) := by
      rw [← hu_eq, ← hv_eq, hv_sub_u]
      exact Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp fun h ↦ hA_odd (Int.natCast_dvd.mpr h))
    exact case4b_mod_four hx_odd hab_cop hodd_diff heq_ab

/-- **Euler–Fermat quartic descent**: if integers $x, y, z$ satisfy
$x^4 + 3 x^2 y^2 + 3 y^4 = z^2$, then $y = 0$. -/
theorem Int.not_quartic_add_three_sq_eq_sq {x y z : ℤ}
    (h : x ^ 4 + 3 * x ^ 2 * y ^ 2 + 3 * y ^ 4 = z ^ 2) : y = 0 := by
  by_contra hy0
  let g : ℕ := Nat.gcd x.natAbs y.natAbs
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hy0)
  obtain ⟨x', hx'⟩ : (g : ℤ) ∣ x := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  obtain ⟨y', hy'⟩ : (g : ℤ) ∣ y := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hg4_dvd : ((g : ℤ) ^ 2) ^ 2 ∣ z ^ 2 := by
    rw [← h, hx', hy']
    exact ⟨x' ^ 4 + 3 * x' ^ 2 * y' ^ 2 + 3 * y' ^ 4, by ring⟩
  have hg2_dvd : (g : ℤ) ^ 2 ∣ z := (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hg4_dvd
  obtain ⟨z', hz'⟩ := hg2_dvd
  have hred : x' ^ 4 + 3 * x' ^ 2 * y' ^ 2 + 3 * y' ^ 4 = z' ^ 2 := by
    have hg0 : ((g : ℤ) ^ 4) ≠ 0 := by positivity
    apply mul_left_cancel₀ hg0
    calc
      (g : ℤ) ^ 4 * (x' ^ 4 + 3 * x' ^ 2 * y' ^ 2 + 3 * y' ^ 4) =
          x ^ 4 + 3 * x ^ 2 * y ^ 2 + 3 * y ^ 4 := by rw [hx', hy']; ring
      _ = z ^ 2 := h
      _ = (g : ℤ) ^ 4 * z' ^ 2 := by rw [hz']; ring
  have hy'0 : y' ≠ 0 := fun h0 ↦ hy0 (by rw [hy', h0, mul_zero])
  have hcop : Nat.Coprime x'.natAbs y'.natAbs := by
    have hxa : x.natAbs = g * x'.natAbs := by rw [hx', Int.natAbs_mul]; rfl
    have hya : y.natAbs = g * y'.natAbs := by rw [hy', Int.natAbs_mul]; rfl
    have hmul : g * Nat.gcd x'.natAbs y'.natAbs = g := by
      calc
        g * Nat.gcd x'.natAbs y'.natAbs = Nat.gcd (g * x'.natAbs) (g * y'.natAbs) :=
          (Nat.gcd_mul_left g _ _).symm
        _ = Nat.gcd x.natAbs y.natAbs := by rw [← hxa, ← hya]
        _ = g := rfl
    exact Nat.eq_of_mul_eq_mul_left hg_pos (hmul.trans (mul_one g).symm)
  exact not_quartic_add_three_sq_eq_sq_coprime y'.natAbs (Int.natAbs_pos.mpr hy'0)
    x' y' z' rfl hcop hred

/-- Characterization of integer solutions to $x^4 + 3 x^2 y^2 + 3 y^4 = z^2$. -/
theorem Int.quartic_add_three_sq_eq_sq_iff {x y z : ℤ} :
    x ^ 4 + 3 * x ^ 2 * y ^ 2 + 3 * y ^ 4 = z ^ 2 ↔ y = 0 ∧ (z = x ^ 2 ∨ z = -(x ^ 2)) := by
  constructor
  · intro h
    have hy := Int.not_quartic_add_three_sq_eq_sq h
    subst hy
    have hz : z ^ 2 = (x ^ 2) ^ 2 := by linarith
    exact ⟨rfl, sq_eq_sq_iff_eq_or_eq_neg.mp hz⟩
  · rintro ⟨rfl, rfl | rfl⟩ <;> ring

/-! ### 3. Rational points on `y ^ 2 = x ^ 3 - 1` and `y ^ 2 = x ^ 3 + 27` -/

/-- The only rational point on the elliptic curve $y^2 = x^3 - 1$ is $(1, 0)$. -/
theorem Rat.weierstrass_sub_one_y_eq_zero {x y : ℚ} (h : y ^ 2 = x ^ 3 - 1) :
    y = 0 ∧ x = 1 := by
  let p : ℤ := x.num
  let q : ℕ := x.den
  let a : ℤ := y.num
  let b : ℕ := y.den
  have hq0 : 0 < q := x.pos
  have hb0 : 0 < b := y.pos
  have hxq : x = (p : ℚ) / q := (Rat.num_div_den x).symm
  have hyb : y = (a : ℚ) / b := (Rat.num_div_den y).symm
  have hmul_q : ((a : ℚ) / b) ^ 2 = ((p : ℚ) / q) ^ 3 - 1 := by rwa [← hxq, ← hyb]
  have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq0.ne'
  have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0.ne'
  have hmul_int : a ^ 2 * (q : ℤ) ^ 3 = (b : ℤ) ^ 2 * (p ^ 3 - (q : ℤ) ^ 3) := by
    have hmul_q' : ((a ^ 2 * (q : ℤ) ^ 3 : ℤ) : ℚ) =
        (((b : ℤ) ^ 2 * (p ^ 3 - (q : ℤ) ^ 3) : ℤ) : ℚ) := by
      push_cast
      field_simp [hq_ne, hb_ne] at hmul_q
      linarith
    exact Int.cast_injective hmul_q'
  have hqp_cop : IsCoprime (q : ℤ) p := Int.isCoprime_iff_nat_coprime.mpr x.reduced.symm
  have hq3_cop : IsCoprime ((q : ℤ) ^ 3) (p ^ 3 - (q : ℤ) ^ 3) := by
    obtain ⟨u, v, huv⟩ := hqp_cop.pow (m := 3) (n := 3)
    refine ⟨u + v, v, ?_⟩
    linear_combination huv
  have hq3_dvd_b2 : (q : ℤ) ^ 3 ∣ (b : ℤ) ^ 2 :=
    hq3_cop.dvd_of_dvd_mul_right ⟨a ^ 2, by linarith⟩
  have hab_cop : IsCoprime (a ^ 2) ((b : ℤ) ^ 2) :=
    (Int.isCoprime_iff_nat_coprime.mpr y.reduced).pow
  have hb2_dvd_q3 : (b : ℤ) ^ 2 ∣ (q : ℤ) ^ 3 :=
    hab_cop.symm.dvd_of_dvd_mul_left ⟨p ^ 3 - (q : ℤ) ^ 3, by linarith⟩
  have hb2_eq_q3 : b ^ 2 = q ^ 3 :=
    Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp hb2_dvd_q3)
      (Int.natCast_dvd_natCast.mp hq3_dvd_b2)
  have hq_dvd_b : q ∣ b := by
    rw [← Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0), hb2_eq_q3]
    exact ⟨q, by ring⟩
  obtain ⟨d, hbd⟩ := hq_dvd_b
  have hd_pos : 0 < d := by nlinarith
  have hqd : q = d ^ 2 := by
    have : q ^ 2 * d ^ 2 = q ^ 2 * q := by calc
      q ^ 2 * d ^ 2 = (q * d) ^ 2 := by ring
      _ = b ^ 2 := by rw [← hbd]
      _ = q ^ 3 := hb2_eq_q3
      _ = q ^ 2 * q := by ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this.symm
  have hbd3 : b = d ^ 3 := by rw [hbd, hqd]; ring
  have ha2 : a ^ 2 = p ^ 3 - (d : ℤ) ^ 6 := by
    have hd6 : ((d : ℤ) ^ 6) ≠ 0 := by positivity
    apply mul_left_cancel₀ hd6
    calc
      (d : ℤ) ^ 6 * a ^ 2 = a ^ 2 * (q : ℤ) ^ 3 := by rw [hqd]; push_cast; ring
      _ = (b : ℤ) ^ 2 * (p ^ 3 - (q : ℤ) ^ 3) := hmul_int
      _ = (d : ℤ) ^ 6 * (p ^ 3 - (d : ℤ) ^ 6) := by rw [hqd, hbd3]; push_cast; ring
  let A : ℤ := p - (d : ℤ) ^ 2
  let B : ℤ := p ^ 2 + p * (d : ℤ) ^ 2 + (d : ℤ) ^ 4
  have hAB : A * B = a ^ 2 := by dsimp [A, B]; linear_combination -ha2
  have hB_pos : 0 < B := by
    have h4B : 4 * B = (2 * p + (d : ℤ) ^ 2) ^ 2 + 3 * (d : ℤ) ^ 4 := by dsimp [B]; ring
    have hd4 : 0 < 3 * (d : ℤ) ^ 4 := by positivity
    nlinarith [sq_nonneg (2 * p + (d : ℤ) ^ 2)]
  by_cases hA0 : A = 0
  · have hp_eq : p = (d : ℤ) ^ 2 := sub_eq_zero.mp hA0
    have hx1 : x = 1 := by rw [hxq, hp_eq, hqd]; push_cast; exact div_self (by positivity)
    have hy0 : y = 0 := sq_eq_zero_iff.mp (by rw [h, hx1]; norm_num)
    exact ⟨hy0, hx1⟩
  · exfalso
    have hA_pos : 0 < A := by
      have hAB_nonneg : 0 ≤ A * B := hAB ▸ sq_nonneg a
      exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left hAB_nonneg hB_pos) (Ne.symm hA0)
    have hB_rel : B = A ^ 2 + 3 * A * (d : ℤ) ^ 2 + 3 * (d : ℤ) ^ 4 := by dsimp [A, B]; ring
    have hpd_cop : IsCoprime p (d : ℤ) := by
      have hcop_nat : Nat.Coprime p.natAbs (d ^ 2) := hqd ▸ x.reduced
      exact Int.isCoprime_iff_nat_coprime.mpr
        ((Nat.coprime_pow_right_iff (by decide : 0 < 2) p.natAbs d).mp hcop_nat)
    have hAd_cop : IsCoprime A (d : ℤ) := by
      obtain ⟨u, v, huv⟩ := hpd_cop
      refine ⟨u, v + u * d, ?_⟩
      dsimp [A]
      linear_combination huv
    let g : ℕ := Nat.gcd A.natAbs B.natAbs
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hB_pos.ne')
    have hgA : (g : ℤ) ∣ A := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hgB : (g : ℤ) ∣ B := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    have hg_cop_d : IsCoprime (g : ℤ) (d : ℤ) := by
      obtain ⟨k, hk⟩ := hgA
      rw [hk] at hAd_cop
      exact hAd_cop.of_mul_left_left
    have hg_dvd_3d4 : (g : ℤ) ∣ 3 * (d : ℤ) ^ 4 := by
      have hsub : B - (A ^ 2 + 3 * A * (d : ℤ) ^ 2) = 3 * (d : ℤ) ^ 4 := by linarith
      rw [← hsub]
      exact dvd_sub hgB (dvd_add (dvd_pow hgA (by decide))
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hgA 3) _))
    have hg_dvd_3 : g ∣ 3 :=
      Int.natCast_dvd_natCast.mp ((hg_cop_d.pow_right (n := 4)).dvd_of_dvd_mul_right hg_dvd_3d4)
    rcases (Nat.dvd_prime Nat.prime_three).mp hg_dvd_3 with hg1 | hg3
    · have hAB_cop : Nat.Coprime A.natAbs B.natAbs := by dsimp [g] at hg1; exact hg1
      have hAB_nat : A.natAbs * B.natAbs = a.natAbs ^ 2 := by
        have := congrArg Int.natAbs hAB
        simpa [Int.natAbs_mul, Int.natAbs_sq] using this
      obtain ⟨m, n, hm, hn, -⟩ :=
        nat_exists_eq_pow_of_mul_eq_pow (by decide : 2 ≠ 0) hAB_cop hAB_nat
      have hA_eq : A = (m : ℤ) ^ 2 := by
        have : (A.natAbs : ℤ) = (m : ℤ) ^ 2 := by exact_mod_cast hm
        linarith [Int.natAbs_of_nonneg hA_pos.le]
      have hB_eq : B = (n : ℤ) ^ 2 := by
        have : (B.natAbs : ℤ) = (n : ℤ) ^ 2 := by exact_mod_cast hn
        linarith [Int.natAbs_of_nonneg hB_pos.le]
      have hq4 : (m : ℤ) ^ 4 + 3 * (m : ℤ) ^ 2 * (d : ℤ) ^ 2 + 3 * (d : ℤ) ^ 4 = (n : ℤ) ^ 2 := by
        rw [← hB_eq, hB_rel, hA_eq]; ring
      have hd0 := Int.not_quartic_add_three_sq_eq_sq hq4
      omega
    · rw [hg3] at hgA hgB
      obtain ⟨A₁, hA1⟩ := hgA
      obtain ⟨B₁, hB1⟩ := hgB
      have hA1_pos : 0 < A₁ := by omega
      have hB1_pos : 0 < B₁ := by omega
      have h3a : (3 : ℤ) ∣ a := Int.prime_three.dvd_of_dvd_pow (n := 2)
        ⟨3 * (A₁ * B₁), by rw [hA1, hB1] at hAB; push_cast at hAB; linear_combination -hAB⟩
      obtain ⟨a₁, ha1⟩ := h3a
      have hA1B1 : A₁ * B₁ = a₁ ^ 2 := by
        rw [hA1, hB1, ha1] at hAB
        push_cast at hAB
        linarith
      have hA1B1_cop : Nat.Coprime A₁.natAbs B₁.natAbs := by
        have hA_nat : A.natAbs = 3 * A₁.natAbs := by rw [hA1, Int.natAbs_mul]; rfl
        have hB_nat : B.natAbs = 3 * B₁.natAbs := by rw [hB1, Int.natAbs_mul]; rfl
        have hmul : 3 * Nat.gcd A₁.natAbs B₁.natAbs = 3 := by
          dsimp [g] at hg3; rw [hA_nat, hB_nat, Nat.gcd_mul_left] at hg3; exact hg3
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hmul
      have hA1B1_nat : A₁.natAbs * B₁.natAbs = a₁.natAbs ^ 2 := by
        have := congrArg Int.natAbs hA1B1
        simpa [Int.natAbs_mul, Int.natAbs_sq] using this
      obtain ⟨m, n, hm, hn, -⟩ :=
        nat_exists_eq_pow_of_mul_eq_pow (by decide : 2 ≠ 0) hA1B1_cop hA1B1_nat
      have hA1_eq : A₁ = (m : ℤ) ^ 2 := by
        have : (A₁.natAbs : ℤ) = (m : ℤ) ^ 2 := by exact_mod_cast hm
        linarith [Int.natAbs_of_nonneg hA1_pos.le]
      have hB1_eq : B₁ = (n : ℤ) ^ 2 := by
        have : (B₁.natAbs : ℤ) = (n : ℤ) ^ 2 := by exact_mod_cast hn
        linarith [Int.natAbs_of_nonneg hB1_pos.le]
      have hm_pos : 0 < (m : ℤ) := by
        by_contra hm0; have : m = 0 := by omega
        simp [this] at hA1_eq; omega
      have hq4 : (d : ℤ) ^ 4 + 3 * (d : ℤ) ^ 2 * (m : ℤ) ^ 2 + 3 * (m : ℤ) ^ 4 = (n : ℤ) ^ 2 := by
        have : 3 * (n : ℤ) ^ 2 =
            9 * (m : ℤ) ^ 4 + 9 * (m : ℤ) ^ 2 * (d : ℤ) ^ 2 + 3 * (d : ℤ) ^ 4 := by
          calc
            3 * (n : ℤ) ^ 2 = 3 * B₁ := by rw [hB1_eq]
            _ = B := hB1.symm
            _ = A ^ 2 + 3 * A * (d : ℤ) ^ 2 + 3 * (d : ℤ) ^ 4 := hB_rel
            _ = 9 * (m : ℤ) ^ 4 + 9 * (m : ℤ) ^ 2 * (d : ℤ) ^ 2 + 3 * (d : ℤ) ^ 4 := by
              rw [hA1, hA1_eq]; ring
        linarith
      have hm0 := Int.not_quartic_add_three_sq_eq_sq hq4
      omega

/-- Characterization of rational points on $y^2 = x^3 - 1$. -/
theorem Rat.weierstrass_sub_one_iff {x y : ℚ} :
    y ^ 2 = x ^ 3 - 1 ↔ x = 1 ∧ y = 0 := by
  refine ⟨fun h ↦ (Rat.weierstrass_sub_one_y_eq_zero h).symm, ?_⟩
  rintro ⟨rfl, rfl⟩
  norm_num

/-- The only rational point on the elliptic curve $y^2 = x^3 + 27$ is $(-3, 0)$, proved via the
$3$-isogeny $(x, y) \mapsto \bigl(\frac{x^3 + 108}{9 x^2}, \frac{y (x^3 - 216)}{27 x^3}\bigr)$
to $y_1^2 = x_1^3 - 1$. -/
theorem Rat.weierstrass_add_twentySeven_y_eq_zero {x y : ℚ} (h : y ^ 2 = x ^ 3 + 27) :
    y = 0 ∧ x = -3 := by
  by_cases hx0 : x = 0
  · exfalso
    rw [hx0, zero_pow (by decide), zero_add] at h
    exact rat_not_isSquare_three ⟨y / 3, by linear_combination -h / 9⟩
  · let x₁ : ℚ := (x ^ 3 + 108) / (9 * x ^ 2)
    let y₁ : ℚ := y * (x ^ 3 - 216) / (27 * x ^ 3)
    have hisog : y₁ ^ 2 = x₁ ^ 3 - 1 := by
      have hid : (y * (x ^ 3 - 216)) ^ 2 = (x ^ 3 + 108) ^ 3 - 729 * x ^ 6 := by
        linear_combination (x ^ 3 - 216) ^ 2 * h
      dsimp [x₁, y₁]
      rw [div_pow, div_pow, hid]
      field_simp [hx0]
      ring
    obtain ⟨hy1, _⟩ := Rat.weierstrass_sub_one_y_eq_zero hisog
    have hmul0 : y * (x ^ 3 - 216) = 0 := by
      dsimp [y₁] at hy1
      exact (div_eq_zero_iff.mp hy1).resolve_right (by positivity [pow_ne_zero 3 hx0])
    rcases mul_eq_zero.mp hmul0 with rfl | hx216
    · have hfac : (x + 3) * (x ^ 2 - 3 * x + 9) = 0 := by linear_combination -h
      have hquad : 0 < x ^ 2 - 3 * x + 9 := by
        have : x ^ 2 - 3 * x + 9 = (x - 3 / 2) ^ 2 + 27 / 4 := by ring
        linarith [sq_nonneg (x - 3 / 2)]
      exact ⟨rfl, add_eq_zero_iff_eq_neg.mp ((mul_eq_zero.mp hfac).resolve_right hquad.ne')⟩
    · exfalso
      have hx6 : x = 6 := by
        have hfac : (x - 6) * (x ^ 2 + 6 * x + 36) = 0 := by linear_combination hx216
        have hquad : 0 < x ^ 2 + 6 * x + 36 := by
          have : x ^ 2 + 6 * x + 36 = (x + 3) ^ 2 + 27 := by ring
          linarith [sq_nonneg (x + 3)]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hquad.ne')
      rw [hx6] at h
      exact rat_not_isSquare_three ⟨y / 9, by linear_combination -h / 81⟩

/-- Characterization of rational points on $y^2 = x^3 + 27$. -/
theorem Rat.weierstrass_add_twentySeven_iff {x y : ℚ} :
    y ^ 2 = x ^ 3 + 27 ↔ x = -3 ∧ y = 0 := by
  refine ⟨fun h ↦ (Rat.weierstrass_add_twentySeven_y_eq_zero h).symm, ?_⟩
  rintro ⟨rfl, rfl⟩
  norm_num
