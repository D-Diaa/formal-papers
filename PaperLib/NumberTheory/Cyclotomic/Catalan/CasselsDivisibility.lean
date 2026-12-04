module

public import Mathlib.Tactic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Units.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

@[expose] public section

namespace PaperLib.NumberTheory.Cyclotomic.Catalan.CasselsWieferich

open scoped NumberField

/-!
# Cassels Divisibility Relations for Prime-Exponent Catalan Equations

Sections 1–5: elementary properties of prime-exponent solutions `x^p - y^q = 1`,
lifting-the-exponent lemmas, coprime power factorizations, Cassels divisibility
relations, and the elementary Wieferich lift.
-/

/-! ### Section 1: Catalan Prime Solutions and Basic Properties -/

/-- A nontrivial integer solution to the prime-exponent exponential difference equation
`x ^ p - y ^ q = 1`, where `p` and `q` are distinct odd primes and `x, y` are nonzero integers. -/
def IsCatalanPrimeSol (x y : ℤ) (p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≠ q ∧ x ≠ 0 ∧ y ≠ 0 ∧ x ^ p - y ^ q = 1

lemma isCatalanPrimeSol_iff (x y : ℤ) (p q : ℕ) :
    IsCatalanPrimeSol x y p q ↔
      p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≠ q ∧ x ≠ 0 ∧ y ≠ 0 ∧ x ^ p - y ^ q = 1 :=
  Iff.rfl

lemma IsCatalanPrimeSol.odd_p {x y : ℤ} {p q : ℕ} (h : IsCatalanPrimeSol x y p q) : Odd p :=
  h.1.odd_of_ne_two h.2.2.1

lemma IsCatalanPrimeSol.odd_q {x y : ℤ} {p q : ℕ} (h : IsCatalanPrimeSol x y p q) : Odd q :=
  h.2.1.odd_of_ne_two h.2.2.2.1

lemma IsCatalanPrimeSol.three_le_p {x y : ℤ} {p q : ℕ} (h : IsCatalanPrimeSol x y p q) : 3 ≤ p := by
  have hp2 := h.1.two_le
  have hne := h.2.2.1
  omega

lemma IsCatalanPrimeSol.three_le_q {x y : ℤ} {p q : ℕ} (h : IsCatalanPrimeSol x y p q) : 3 ≤ q := by
  have hq2 := h.2.1.two_le
  have hne := h.2.2.2.1
  omega

/-- Negating and swapping `(x, y, p, q) ↦ (-y, -x, q, p)` preserves `IsCatalanPrimeSol`. -/
lemma IsCatalanPrimeSol.symm {x y : ℤ} {p q : ℕ} (h : IsCatalanPrimeSol x y p q) :
    IsCatalanPrimeSol (-y) (-x) q p := by
  refine ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.1.symm, neg_ne_zero.mpr h.2.2.2.2.2.2.1,
    neg_ne_zero.mpr h.2.2.2.2.2.1, ?_⟩
  rw [h.odd_q.neg_pow, h.odd_p.neg_pow]
  linarith [h.2.2.2.2.2.2.2]

/-- In any solution to `x ^ p - y ^ q = 1` with odd primes `p, q`, we have `x ≠ 1` and `y ≠ -1`. -/
lemma IsCatalanPrimeSol.x_ne_one_and_y_ne_neg_one {x y : ℤ} {p q : ℕ}
    (h : IsCatalanPrimeSol x y p q) : x ≠ 1 ∧ y ≠ -1 := by
  refine ⟨fun hx => ?_, fun hy => ?_⟩
  · have hEq := h.2.2.2.2.2.2.2
    rw [hx, one_pow] at hEq
    have hy0 : y ^ q = 0 := by linarith
    exact pow_ne_zero q h.2.2.2.2.2.2.1 hy0
  · have hEq := h.2.2.2.2.2.2.2
    rw [hy, h.odd_q.neg_pow, one_pow] at hEq
    have hx0 : x ^ p = 0 := by linarith
    exact pow_ne_zero p h.2.2.2.2.2.1 hx0

/-- In any solution to `x ^ p - y ^ q = 1` with odd primes `p, q`, we have `2 ≤ |x|` and
`2 ≤ |y|`. -/
lemma IsCatalanPrimeSol.two_le_abs {x y : ℤ} {p q : ℕ} (h : IsCatalanPrimeSol x y p q) :
    2 ≤ |x| ∧ 2 ≤ |y| := by
  have aux : ∀ {a b : ℤ} {r s : ℕ}, IsCatalanPrimeSol a b r s → 2 ≤ |a| := by
    intro a b r s hab
    have ha0 : a ≠ 0 := hab.2.2.2.2.2.1
    have ha1 : a ≠ 1 := hab.x_ne_one_and_y_ne_neg_one.1
    have ham1 : a ≠ -1 := by
      intro h1
      have heq := hab.2.2.2.2.2.2.2
      rw [h1, hab.odd_p.neg_one_pow] at heq
      have hbq : b ^ s = -2 := by linarith
      have habs : |b| ^ s = 2 := by
        rw [← abs_pow, hbq]
        norm_num
      have hs3 : 3 ≤ s := hab.three_le_q
      rcases le_or_gt |b| 1 with hb1 | hb2
      · have hle : |b| ^ s ≤ 1 ^ s := pow_le_pow_left₀ (abs_nonneg b) hb1 s
        rw [one_pow, habs] at hle
        omega
      · have hb2' : 2 ≤ |b| := by omega
        have hge : (2 : ℤ) ^ 3 ≤ |b| ^ s :=
          le_trans (pow_le_pow_right₀ (by norm_num) hs3) (pow_le_pow_left₀ (by norm_num) hb2' s)
        rw [habs] at hge
        norm_num at hge
    rcases abs_cases a with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  exact ⟨aux h, by simpa only [abs_neg] using aux h.symm⟩

/-- In any solution to `x ^ p - y ^ q = 1` with odd primes `p, q`, `x` and `y` have the same
sign. -/
lemma IsCatalanPrimeSol.same_sign {x y : ℤ} {p q : ℕ} (h : IsCatalanPrimeSol x y p q) :
    (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0) := by
  have heq := h.2.2.2.2.2.2.2
  rcases lt_or_gt_of_ne h.2.2.2.2.2.1 with hx | hx <;>
    rcases lt_or_gt_of_ne h.2.2.2.2.2.2.1 with hy | hy
  · exact Or.inr ⟨hx, hy⟩
  · have hxp : 0 < (-x) ^ p := pow_pos (neg_pos.mpr hx) p
    rw [h.odd_p.neg_pow] at hxp
    have hyq : 0 < y ^ q := pow_pos hy q
    linarith
  · have hxp : 0 < x ^ p := pow_pos hx p
    have hyq : 0 < (-y) ^ q := pow_pos (neg_pos.mpr hy) q
    rw [h.odd_q.neg_pow] at hyq
    linarith
  · exact Or.inl ⟨hx, hy⟩

/-- In any solution to `x ^ p - y ^ q = 1`, the bases `x` and `y` are coprime. -/
lemma IsCatalanPrimeSol.isCoprime_xy {x y : ℤ} {p q : ℕ} (h : IsCatalanPrimeSol x y p q) :
    IsCoprime x y := by
  refine ⟨x ^ (p - 1), -y ^ (q - 1), ?_⟩
  have hp : p - 1 + 1 = p := Nat.sub_add_cancel h.1.pos
  have hq : q - 1 + 1 = q := Nat.sub_add_cancel h.2.1.pos
  rw [← pow_succ, hp, neg_mul, ← pow_succ, hq, ← sub_eq_add_neg]
  exact h.2.2.2.2.2.2.2

/-! ### Section 2: Geometric Sum Divisibility and Lifting the Exponent -/

/-- Fundamental factorization `(x - 1) * ∑ i < p, x ^ i = x ^ p - 1`. -/
lemma sub_one_mul_geom_sum (x : ℤ) (p : ℕ) :
    (x - 1) * ∑ i ∈ Finset.range p, x ^ i = x ^ p - 1 := by
  rw [mul_comm, geom_sum_mul]

/-- For an odd exponent `p`, the geometric sum `∑ i < p, x ^ i` is strictly positive for all
`x : ℤ`. -/
lemma geom_sum_pos_of_odd (x : ℤ) (p : ℕ) (hp : Odd p) :
    0 < ∑ i ∈ Finset.range p, x ^ i := by
  rcases lt_trichotomy x 1 with hx | rfl | hx
  · have hmul := sub_one_mul_geom_sum x p
    have hpow : x ^ p < 1 := by
      simpa using hp.strictMono_pow hx
    nlinarith
  · simp [hp.pos]
  · have hmul := sub_one_mul_geom_sum x p
    have hpow : 1 < x ^ p := by
      simpa using hp.strictMono_pow hx
    nlinarith

/-- For `3 ≤ p` odd and `x : ℤ` with `x ≠ 0` and `x ≠ -1`, `1 < ∑ i < p, x ^ i`. -/
lemma one_lt_geom_sum_of_odd (x : ℤ) (p : ℕ) (hp : Odd p) (hp3 : 3 ≤ p)
    (hx0 : x ≠ 0) (hx1 : x ≠ -1) : 1 < ∑ i ∈ Finset.range p, x ^ i := by
  by_cases hx : 1 ≤ x
  · have hsub : Finset.range 2 ⊆ Finset.range p := Finset.range_mono (by omega)
    have hle : ∑ i ∈ Finset.range 2, x ^ i ≤ ∑ i ∈ Finset.range p, x ^ i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => pow_nonneg (by omega) i
    simp [Finset.sum_range_succ] at hle
    omega
  · have hx2 : x ≤ -2 := by omega
    obtain ⟨k, rfl⟩ := hp
    have h1 : 1 < x ^ 2 := by nlinarith
    have h2 : 1 < (x ^ 2) ^ k := one_lt_pow₀ h1 (by omega)
    have h3 : (x - 1) * ∑ i ∈ Finset.range (2 * k + 1), x ^ i = (x ^ 2) ^ k * x - 1 := by
      rw [sub_one_mul_geom_sum, pow_succ, pow_mul]
    nlinarith

/-- Modulo `x - 1`, the geometric sum `∑ i < p, x ^ i` is congruent to `p`. -/
lemma geom_sum_modEq_self (x : ℤ) (p : ℕ) :
    ∑ i ∈ Finset.range p, x ^ i ≡ (p : ℤ) [ZMOD x - 1] := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    refine ih.add ?_
    have hx : x ≡ 1 [ZMOD x - 1] := Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
    simpa using hx.pow p

/-- If a prime `p` does not divide `x - 1`, then `x - 1` and `∑ i < p, x ^ i` are coprime. -/
lemma isCoprime_sub_one_geom_sum_of_not_dvd (x : ℤ) (p : ℕ) (hp : p.Prime)
    (hndvd : ¬ (p : ℤ) ∣ x - 1) : IsCoprime (x - 1) (∑ i ∈ Finset.range p, x ^ i) := by
  apply isCoprime_of_dvd
  · rintro ⟨h0, -⟩
    exact hndvd (h0 ▸ dvd_zero _)
  · intro z hzu _ hz1 hz2
    have hmod : x - 1 ∣ (p : ℤ) - ∑ i ∈ Finset.range p, x ^ i :=
      Int.modEq_iff_dvd.mp (geom_sum_modEq_self x p)
    have hzp : z ∣ (p : ℤ) := by
      simpa using dvd_add (dvd_trans hz1 hmod) hz2
    have hzdvd : z.natAbs ∣ p := by
      simpa using Int.natAbs_dvd_natAbs.mpr hzp
    rcases hp.eq_one_or_self_of_dvd z.natAbs hzdvd with h1 | hpz
    · exact hzu (Int.isUnit_iff_natAbs_eq.mpr h1)
    · have hp_dvd_z : (p : ℤ) ∣ z := by
        rw [← hpz]
        exact Int.natAbs_dvd.mpr dvd_rfl
      exact hndvd (dvd_trans hp_dvd_z hz1)

/-- Lifting-the-Exponent modulo `p ^ 2`: for an odd prime `p` dividing `x - 1`,
`∑ i < p, x ^ i ≡ p [ZMOD p ^ 2]`. -/
lemma geom_sum_modEq_prime_sq (x : ℤ) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hdvd : (p : ℤ) ∣ x - 1) :
    ∑ i ∈ Finset.range p, x ^ i ≡ (p : ℤ) [ZMOD (p : ℤ) ^ 2] := by
  obtain ⟨k, hk⟩ := hdvd
  have hx : x = 1 + (p : ℤ) * k := by linarith
  have hpow : ∀ i : ℕ, (p : ℤ) ^ 2 ∣ x ^ i - (1 + (i : ℤ) * (p : ℤ) * k) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨t * x + (i : ℤ) * k ^ 2, ?_⟩
      have h1 : x ^ i = 1 + (i : ℤ) * (p : ℤ) * k + (p : ℤ) ^ 2 * t := by linarith
      rw [pow_succ, h1, hx]
      push_cast
      ring
  have hsum_dvd : (p : ℤ) ^ 2 ∣
      (∑ i ∈ Finset.range p, x ^ i) - ∑ i ∈ Finset.range p, (1 + (i : ℤ) * (p : ℤ) * k) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun i _ => hpow i
  have hsum_eq : ∑ i ∈ Finset.range p, (1 + (i : ℤ) * (p : ℤ) * k) =
      (p : ℤ) + ((∑ i ∈ Finset.range p, i : ℕ) : ℤ) * ((p : ℤ) * k) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    congr 1
    rw [Nat.cast_sum, Finset.sum_mul]
    congr 1
    ext i
    ring
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2
  have htri : ∑ i ∈ Finset.range p, i = p * m := by
    rw [Finset.sum_range_id]
    have hp1 : p - 1 = 2 * m := by omega
    rw [hp1, ← mul_assoc, mul_comm p 2, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
  rw [Int.modEq_iff_dvd]
  obtain ⟨s, hs⟩ := hsum_dvd
  refine ⟨-(s + (m : ℤ) * k), ?_⟩
  rw [hsum_eq, htri] at hs
  push_cast at hs
  linear_combination -hs

/-- If an odd prime `p` divides `x - 1`, then `∑ i < p, x ^ i = p * w` for a unique positive
integer `w` coprime to both `p` and `x - 1`, satisfying `w ≡ 1 [ZMOD x - 1]`. -/
lemma geom_sum_eq_prime_mul_of_dvd (x : ℤ) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hdvd : (p : ℤ) ∣ x - 1) :
    ∃ w : ℤ, 0 < w ∧ ¬ (p : ℤ) ∣ w ∧ IsCoprime (x - 1) w ∧
      ∑ i ∈ Finset.range p, x ^ i = (p : ℤ) * w ∧ w ≡ 1 [ZMOD x - 1] := by
  have hsq := Int.modEq_iff_dvd.mp (geom_sum_modEq_prime_sq x p hp hp2 hdvd)
  have hp_dvd : (p : ℤ) ∣ ∑ i ∈ Finset.range p, x ^ i := by
    obtain ⟨t, ht⟩ := hsq
    refine ⟨1 - (p : ℤ) * t, ?_⟩
    linear_combination -ht
  obtain ⟨w, hw⟩ := hp_dvd
  have hw_pos : 0 < w := by
    have hpos := geom_sum_pos_of_odd x p (hp.odd_of_ne_two hp2)
    rw [hw] at hpos
    have hp_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.pos
    nlinarith
  have hp_ndvd_w : ¬ (p : ℤ) ∣ w := by
    rintro ⟨k, rfl⟩
    obtain ⟨t, ht⟩ := hsq
    rw [hw] at ht
    have h1 : (p : ℤ) ^ 2 ∣ (p : ℤ) := ⟨t + k, by linear_combination ht⟩
    have hle := Int.le_of_dvd (Nat.cast_pos.mpr hp.pos) h1
    have hp2_le : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    nlinarith
  have hpow : ∀ i : ℕ, x ^ i ≡ 1 + (i : ℤ) * (x - 1) [ZMOD (p : ℤ) * (x - 1)] := by
    intro i
    induction i with
    | zero => simp [Int.ModEq.refl]
    | succ i ih =>
      have h1 : x ^ (i + 1) ≡ (1 + (i : ℤ) * (x - 1)) * x [ZMOD (p : ℤ) * (x - 1)] := by
        rw [pow_succ]
        exact ih.mul_right x
      refine h1.trans ?_
      rw [Int.modEq_iff_dvd]
      obtain ⟨c, hc⟩ := hdvd
      refine ⟨-(i : ℤ) * c, ?_⟩
      push_cast
      linear_combination -(i : ℤ) * (x - 1) * hc
  have hsum_mod : ∀ n : ℕ,
      ∑ i ∈ Finset.range n, x ^ i ≡ ∑ i ∈ Finset.range n, (1 + (i : ℤ) * (x - 1))
        [ZMOD (p : ℤ) * (x - 1)] := by
    intro n
    induction n with
    | zero => simp [Int.ModEq.refl]
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      exact ih.add (hpow n)
  have hsum_eq : ∑ i ∈ Finset.range p, (1 + (i : ℤ) * (x - 1)) =
      (p : ℤ) + (∑ i ∈ Finset.range p, (i : ℤ)) * (x - 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ← Finset.sum_mul]
  have hsum_id : ∀ n : ℕ, 2 * ∑ i ∈ Finset.range n, (i : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  have hsum_p_id : ∑ i ∈ Finset.range p, (i : ℤ) = (p : ℤ) * (k : ℤ) := by
    have h1 := hsum_id p
    have h2 : (p : ℤ) - 1 = 2 * (k : ℤ) := by omega
    rw [h2] at h1
    linarith
  have hmod_pd : (p : ℤ) * (x - 1) ∣ (p : ℤ) - (p : ℤ) * w := by
    have h1 := Int.modEq_iff_dvd.mp (hsum_mod p)
    rw [hw, hsum_eq, hsum_p_id] at h1
    obtain ⟨t, ht⟩ := h1
    refine ⟨t - (k : ℤ), ?_⟩
    linear_combination ht
  have hdvd_w : x - 1 ∣ 1 - w := by
    have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have h1 : (p : ℤ) * (x - 1) ∣ (p : ℤ) * (1 - w) := by
      simpa [mul_sub, mul_one] using hmod_pd
    exact (mul_dvd_mul_iff_left hp0).mp h1
  have hcop : IsCoprime (x - 1) w := by
    obtain ⟨m, hm⟩ := hdvd_w
    exact ⟨m, 1, by linarith⟩
  exact ⟨w, hw_pos, hp_ndvd_w, hcop, hw, Int.modEq_iff_dvd.mpr hdvd_w⟩

/-! ### Section 3: Coprime Power Factorizations and Cassels Factorizations -/

/-- If `m * n = y ^ q` with `IsCoprime m n` and `q` odd, then both `m` and `n` are `q`-th powers
in `ℤ`. -/
lemma exists_pow_of_mul_eq_pow_of_isCoprime (m n y : ℤ) (q : ℕ) (hq : Odd q)
    (hcop : IsCoprime m n) (hmn : m * n = y ^ q) :
    (∃ a : ℤ, m = a ^ q) ∧ (∃ u : ℤ, n = u ^ q) := by
  have aux : ∀ {a b : ℤ}, IsCoprime a b → a * b = y ^ q → ∃ d : ℤ, a = d ^ q := by
    intro a b hab h
    have hgcd : IsUnit (gcd a b) := by
      obtain ⟨r, s, hrs⟩ := hab
      exact isUnit_of_dvd_one (hrs ▸ dvd_add (dvd_mul_of_dvd_right (gcd_dvd_left a b) r)
        (dvd_mul_of_dvd_right (gcd_dvd_right a b) s))
    obtain ⟨d, u, hdu⟩ := exists_associated_pow_of_mul_eq_pow hgcd h
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨d, by simp at hdu; linarith⟩
    · exact ⟨-d, by rw [hq.neg_pow]; simp at hdu; linarith⟩
  exact ⟨aux hcop hmn, aux hcop.symm (by rw [mul_comm, hmn])⟩

/-- Non-divisible Cassels factorization: if `x ^ p - y ^ q = 1` and `p ∤ y`, then `x - 1 = a ^ q`
and `∑ i < p, x ^ i = u ^ q` with `y = a * u`, `1 < u`, and `IsCoprime a u`. -/
lemma cassels_factor_of_not_dvd (x y : ℤ) (p q : ℕ) (h : IsCatalanPrimeSol x y p q)
    (hndvd : ¬ (p : ℤ) ∣ y) :
    ∃ a u : ℤ, a ≠ 0 ∧ 1 < u ∧ IsCoprime a u ∧ ¬ (p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ u ∧
      x - 1 = a ^ q ∧ ∑ i ∈ Finset.range p, x ^ i = u ^ q ∧ y = a * u := by
  have hprod : (x - 1) * ∑ i ∈ Finset.range p, x ^ i = y ^ q := by
    rw [sub_one_mul_geom_sum]
    linarith [h.2.2.2.2.2.2.2]
  have hndvd_x1 : ¬ (p : ℤ) ∣ x - 1 := by
    intro hd
    have hpyq : (p : ℤ) ∣ y ^ q := hprod ▸ dvd_mul_of_dvd_left hd _
    exact hndvd ((Nat.prime_iff_prime_int.mp h.1).dvd_of_dvd_pow hpyq)
  have hcop_mn : IsCoprime (x - 1) (∑ i ∈ Finset.range p, x ^ i) :=
    isCoprime_sub_one_geom_sum_of_not_dvd x p h.1 hndvd_x1
  obtain ⟨⟨a, ha⟩, ⟨u, hu⟩⟩ :=
    exists_pow_of_mul_eq_pow_of_isCoprime _ _ y q h.odd_q hcop_mn hprod
  have hy_eq : y = a * u :=
    h.odd_q.strictMono_pow.injective (by rw [mul_pow, ← ha, ← hu, hprod])
  have ha0 : a ≠ 0 := by
    intro h0
    apply h.2.2.2.2.2.2.1
    rw [hy_eq, h0, zero_mul]
  have hu1 : 1 < u := by
    have hsum1 : 1 < u ^ q :=
      hu ▸ one_lt_geom_sum_of_odd x p h.odd_p h.three_le_p h.2.2.2.2.2.1
        (by intro hx; have := h.two_le_abs.1; rw [hx] at this; norm_num at this)
    by_contra hle
    push Not at hle
    have := h.odd_q.strictMono_pow.monotone hle
    simp only [one_pow] at this
    omega
  have hcop_au : IsCoprime a u := by
    obtain ⟨c, d, hcd⟩ := hcop_mn
    rw [ha, hu] at hcd
    have hq1 : 1 ≤ q := by have := h.three_le_q; omega
    have hpow_a : a ^ q = a * a ^ (q - 1) := by rw [← pow_succ', Nat.sub_add_cancel hq1]
    have hpow_u : u ^ q = u * u ^ (q - 1) := by rw [← pow_succ', Nat.sub_add_cancel hq1]
    rw [hpow_a, hpow_u] at hcd
    exact ⟨c * a ^ (q - 1), d * u ^ (q - 1), by linear_combination hcd⟩
  have hndvd_a : ¬ (p : ℤ) ∣ a := fun hd => hndvd (hy_eq ▸ dvd_mul_of_dvd_left hd u)
  have hndvd_u : ¬ (p : ℤ) ∣ u := fun hd => hndvd (hy_eq ▸ dvd_mul_of_dvd_right hd a)
  exact ⟨a, u, ha0, hu1, hcop_au, hndvd_a, hndvd_u, ha, hu, hy_eq⟩

/-- Divisible Cassels factorization: if `x ^ p - y ^ q = 1` and `p ∣ y`, then `p ∣ x - 1` and
there exist `a, u : ℤ` with `a ≠ 0`, `1 < u`, `IsCoprime a u`, `p ∤ u`,
`x - 1 = p ^ (q - 1) * a ^ q`, `∑ i < p, x ^ i = p * u ^ q`, `y = p * a * u`, and
`u ^ q ≡ 1 [ZMOD p ^ (q - 1) * a ^ q]`. -/
theorem cassels_factor_of_dvd (x y : ℤ) (p q : ℕ) (h : IsCatalanPrimeSol x y p q)
    (hdvd : (p : ℤ) ∣ y) :
    (p : ℤ) ∣ x - 1 ∧
      ∃ a u : ℤ, a ≠ 0 ∧ 1 < u ∧ IsCoprime a u ∧ ¬ (p : ℤ) ∣ u ∧
        x - 1 = (p : ℤ) ^ (q - 1) * a ^ q ∧
        ∑ i ∈ Finset.range p, x ^ i = (p : ℤ) * u ^ q ∧
        y = (p : ℤ) * a * u ∧
        u ^ q ≡ 1 [ZMOD (p : ℤ) ^ (q - 1) * a ^ q] := by
  have hp : p.Prime := h.1
  have hq : q.Prime := h.2.1
  have hp2 : p ≠ 2 := h.2.2.1
  have hq_odd : Odd q := h.odd_q
  have hp3 : 3 ≤ p := h.three_le_p
  have hq3 : 3 ≤ q := h.three_le_q
  have heq : x ^ p - y ^ q = 1 := h.2.2.2.2.2.2.2
  have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpx : (p : ℤ) ∣ x - 1 := by
    have : Fact p.Prime := ⟨hp⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hy0 : (y : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mpr hdvd
    have hxp1 : ((x ^ p - y ^ q : ℤ) : ZMod p) = (1 : ZMod p) := by
      rw [heq]; simp
    push_cast at hxp1
    rw [hy0, zero_pow (by omega), sub_zero, ZMod.pow_card] at hxp1
    push_cast
    rw [hxp1, sub_self]
  refine ⟨hpx, ?_⟩
  obtain ⟨w, hw_pos, hpw, hcop_xw, hsum_w, hw_mod⟩ :=
    geom_sum_eq_prime_mul_of_dvd x p hp hp2 hpx
  have hcop_pw : IsCoprime (p : ℤ) w :=
    hp_prime.irreducible.coprime_iff_not_dvd.mpr hpw
  have hcop_pxw : IsCoprime ((p : ℤ) * (x - 1)) w :=
    hcop_pw.mul_left hcop_xw
  have hmul : ((p : ℤ) * (x - 1)) * w = y ^ q := by
    have h1 := sub_one_mul_geom_sum x p
    rw [hsum_w] at h1
    linarith
  obtain ⟨⟨b, hb⟩, ⟨u, hu⟩⟩ :=
    exists_pow_of_mul_eq_pow_of_isCoprime ((p : ℤ) * (x - 1)) w y q hq_odd hcop_pxw hmul
  have hpb : (p : ℤ) ∣ b := hp_prime.dvd_of_dvd_pow ⟨x - 1, hb.symm⟩
  obtain ⟨a, rfl⟩ := hpb
  have hx1 : x - 1 = (p : ℤ) ^ (q - 1) * a ^ q := by
    apply mul_left_cancel₀ hp_ne
    rw [hb, mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
  have ha0 : a ≠ 0 := by
    intro ha
    rw [ha, zero_pow (by omega), mul_zero] at hx1
    exact h.x_ne_one_and_y_ne_neg_one.1 (by linarith)
  have hw_gt1 : 1 < w := by
    by_contra hw1
    have hw_eq1 : w = 1 := by omega
    have hx_sub_ge : (p : ℤ) ^ 2 ≤ |x - 1| := by
      rw [hx1, abs_mul, abs_pow, abs_pow, abs_of_nonneg (by positivity : (0 : ℤ) ≤ p)]
      have ha1 : (1 : ℤ) ≤ |a| := Int.one_le_abs ha0
      have haq : (1 : ℤ) ≤ |a| ^ q := one_le_pow₀ ha1
      have hpq : (p : ℤ) ^ 2 ≤ (p : ℤ) ^ (q - 1) :=
        pow_le_pow_right₀ (by omega) (by omega)
      nlinarith
    have hx_abs_ge : (p : ℤ) < |x| := by
      have htri : |x - 1| ≤ |x| + 1 := by
        simpa using abs_sub x 1
      nlinarith
    have hsum1 : x ^ p - 1 = (x - 1) * (p : ℤ) := by
      have h1 := sub_one_mul_geom_sum x p
      rw [hsum_w, hw_eq1, mul_one] at h1
      exact h1.symm
    have hlow : |x| ^ p - 1 ≤ |x ^ p - 1| := by
      have h1 := abs_sub_abs_le_abs_sub (x ^ p) 1
      rw [abs_pow, abs_one] at h1
      linarith
    have hhigh : |x ^ p - 1| ≤ (|x| + 1) * |x| := by
      rw [hsum1, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ p)]
      have htri : |x - 1| ≤ |x| + 1 := by
        simpa using abs_sub x 1
      nlinarith
    have hpow3 : |x| ^ 3 ≤ |x| ^ p :=
      pow_le_pow_right₀ (by omega) hp3
    have hx4 : 4 ≤ |x| := by omega
    have hsq : 4 * |x| ≤ |x| ^ 2 := by nlinarith
    have hcub : 4 * |x| ^ 2 ≤ |x| ^ 3 := by nlinarith
    nlinarith
  have hu1 : 1 < u := by
    by_contra hu_le
    push Not at hu_le
    rcases le_or_gt u 0 with hu0 | hu_pos
    · have : u ^ q ≤ 0 := hq_odd.pow_nonpos hu0
      omega
    · have : u = 1 := by omega
      rw [this, one_pow] at hu
      omega
  have hcop_au : IsCoprime a u := by
    rw [hx1, hu] at hcop_xw
    have h1 : IsCoprime (a ^ q) (u ^ q) := hcop_xw.of_mul_left_right
    have h2 : IsCoprime a (u ^ q) := (IsCoprime.pow_left_iff (by omega)).mp h1
    exact (IsCoprime.pow_right_iff (by omega)).mp h2
  have hpu : ¬ (p : ℤ) ∣ u := by
    intro hdu
    exact hpw (hu ▸ dvd_pow hdu (by omega))
  have hy_eq : y = (p : ℤ) * a * u := by
    apply hq_odd.strictMono_pow.injective
    dsimp only
    rw [← hmul, hb, hu]
    ring
  refine ⟨a, u, ha0, hu1, hcop_au, hpu, hx1, ?_, hy_eq, ?_⟩
  · rw [hsum_w, hu]
  · rw [← hu, ← hx1]
    exact hw_mod

/-- Symmetric divisible Cassels factorization for `y ^ q + 1 = x ^ p` when `q ∣ x`. -/
lemma cassels_factor_symm_of_dvd (x y : ℤ) (p q : ℕ) (h : IsCatalanPrimeSol x y p q)
    (hdvd : (q : ℤ) ∣ x) :
    (q : ℤ) ∣ y + 1 ∧
      ∃ b v : ℤ, b ≠ 0 ∧ 1 < v ∧ IsCoprime b v ∧ ¬ (q : ℤ) ∣ v ∧
        y + 1 = (q : ℤ) ^ (p - 1) * b ^ p ∧
        ∑ i ∈ Finset.range q, (-y) ^ i = (q : ℤ) * v ^ p ∧
        x = (q : ℤ) * b * v := by
  obtain ⟨hqy, a, u, ha0, hu1, hcop, hqu, hy1, hsum, hx, -⟩ :=
    cassels_factor_of_dvd (-y) (-x) q p h.symm hdvd.neg_right
  refine ⟨?_, -a, u, neg_ne_zero.mpr ha0, hu1, hcop.neg_left, hqu, ?_, hsum, ?_⟩
  · have : y + 1 = -(-y - 1) := by ring
    rw [this]
    exact hqy.neg_right
  · rw [h.odd_p.neg_pow]
    linarith [hy1]
  · linarith [hx]

/-- Symmetric non-divisible Cassels factorization for `y ^ q + 1 = x ^ p` when `q ∤ x`. -/
lemma cassels_factor_symm_of_not_dvd (x y : ℤ) (p q : ℕ) (h : IsCatalanPrimeSol x y p q)
    (hndvd : ¬ (q : ℤ) ∣ x) :
    ∃ b v : ℤ, b ≠ 0 ∧ 1 < v ∧ IsCoprime b v ∧ ¬ (q : ℤ) ∣ b ∧ ¬ (q : ℤ) ∣ v ∧
      y + 1 = b ^ p ∧ ∑ i ∈ Finset.range q, (-y) ^ i = v ^ p ∧ x = b * v := by
  obtain ⟨a, v, ha0, hv1, hcop, hqa, hqv, h1, h2, h3⟩ :=
    cassels_factor_of_not_dvd (-y) (-x) q p h.symm (by simpa using hndvd)
  refine ⟨-a, v, neg_ne_zero.mpr ha0, hv1, hcop.neg_left, by simpa using hqa, hqv, ?_, h2, ?_⟩
  · rw [h.odd_p.neg_pow]
    linarith
  · linarith

/-! ### Section 4: Cassels Divisibility Theorem and Bounds -/

/-- Positive-base power sandwich for `p < q`: for `a ≥ 1`,
`a ^ q * (a ^ (p - 1)) ^ q < (a ^ q + 1) ^ p - 1 < a ^ q * (a ^ (p - 1) + 1) ^ q`. -/
lemma pos_pow_sandwich (a p q : ℕ) (ha : 1 ≤ a) (hp : 3 ≤ p) (hpq : p < q) :
    a ^ q * (a ^ (p - 1)) ^ q < (a ^ q + 1) ^ p - 1 ∧
      (a ^ q + 1) ^ p - 1 < a ^ q * (a ^ (p - 1) + 1) ^ q := by
  constructor
  · have h1 : a ^ q * (a ^ (p - 1)) ^ q = (a ^ q) ^ p := by
      rw [← pow_mul, ← pow_add, ← pow_mul]
      congr 1
      have : 1 + (p - 1) = p := by omega
      calc q + (p - 1) * q = (1 + (p - 1)) * q := by ring
        _ = p * q := by rw [this]
        _ = q * p := by ring
    rw [h1]
    set x := a ^ q
    have hx : 1 ≤ x := Nat.one_le_pow q a ha
    have h2 : x ^ p + 1 < (x + 1) ^ p := by
      have hp2 : p = (p - 2) + 2 := by omega
      rw [hp2, pow_add, pow_add]
      have hle : x ^ (p - 2) ≤ (x + 1) ^ (p - 2) := Nat.pow_le_pow_left (by omega) _
      have hpos : 1 ≤ x ^ (p - 2) := Nat.one_le_pow _ _ hx
      have hsq : x ^ 2 + 2 ≤ (x + 1) ^ 2 := by nlinarith
      calc x ^ (p - 2) * x ^ 2 + 1
          < x ^ (p - 2) * (x ^ 2 + 2) := by nlinarith
        _ ≤ (x + 1) ^ (p - 2) * (x + 1) ^ 2 := Nat.mul_le_mul hle hsq
    omega
  · have hpos : 1 ≤ (a ^ q + 1) ^ p := Nat.one_le_pow p _ (by omega)
    have hle : (a ^ q + 1) ^ p ≤ a ^ q * (a ^ (p - 1) + 1) ^ q := by
      have haq : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (by omega : 0 < a)
      have ha1 : (1 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
      have h_eq1 : ((a : ℚ) ^ q + 1) ^ p = (a : ℚ) ^ (q * p) * (1 + 1 / (a : ℚ) ^ q) ^ p := by
        rw [pow_mul, ← mul_pow]
        congr 1
        field_simp
      have h_eq2 : (a : ℚ) ^ q * ((a : ℚ) ^ (p - 1) + 1) ^ q =
          (a : ℚ) ^ (p * q) * (1 + 1 / (a : ℚ) ^ (p - 1)) ^ q := by
        rw [← mul_pow, pow_mul, ← mul_pow]
        congr 1
        have hp1 : p - 1 + 1 = p := by omega
        have hpow : (a : ℚ) ^ (p - 1) * (a : ℚ) = (a : ℚ) ^ p := by
          rw [← pow_succ, hp1]
        field_simp
        rw [← hpow]
        ring
      have h_ineq : ((a : ℚ) ^ q + 1) ^ p ≤ (a : ℚ) ^ q * ((a : ℚ) ^ (p - 1) + 1) ^ q := by
        rw [h_eq1, h_eq2, mul_comm q p]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hpow_le : (a : ℚ) ^ (p - 1) ≤ (a : ℚ) ^ q :=
          pow_le_pow_right₀ ha1 (by omega)
        have hdiv : 1 / (a : ℚ) ^ q ≤ 1 / (a : ℚ) ^ (p - 1) :=
          one_div_le_one_div_of_le (by positivity) hpow_le
        have hbase : 1 + 1 / (a : ℚ) ^ q ≤ 1 + 1 / (a : ℚ) ^ (p - 1) := by linarith
        calc (1 + 1 / (a : ℚ) ^ q) ^ p
            ≤ (1 + 1 / (a : ℚ) ^ (p - 1)) ^ p := pow_le_pow_left₀ (by positivity) hbase p
          _ ≤ (1 + 1 / (a : ℚ) ^ (p - 1)) ^ q :=
              pow_le_pow_right₀ (by linarith [show (0 : ℚ) ≤ 1 / (a : ℚ) ^ (p - 1) by positivity])
                (by omega)
      exact_mod_cast h_ineq
    omega

/-- Negative-base power sandwich for `p < q`: for `b ≥ 2`,
`b ^ q * (b ^ (p - 1) - 1) ^ q < (b ^ q - 1) ^ p + 1 < b ^ q * (b ^ (p - 1)) ^ q`. -/
lemma neg_pow_sandwich (b p q : ℕ) (hb : 2 ≤ b) (hp : 3 ≤ p) (hpq : p < q) :
    b ^ q * (b ^ (p - 1) - 1) ^ q < (b ^ q - 1) ^ p + 1 ∧
      (b ^ q - 1) ^ p + 1 < b ^ q * (b ^ (p - 1)) ^ q := by
  have hb0 : 0 < b := by omega
  have hbp_ge : 1 ≤ b ^ (p - 1) := Nat.one_le_pow _ _ hb0
  have hbq_ge : 1 ≤ b ^ q := Nat.one_le_pow _ _ hb0
  have hmul_eq : b ^ q * (b ^ (p - 1)) ^ q = (b ^ q) ^ p := by
    rw [← pow_mul, ← pow_add, ← pow_mul]
    congr 1
    cases p with
    | zero => omega
    | succ k => simp only [Nat.add_sub_cancel]; ring
  constructor
  · suffices h : b ^ q * (b ^ (p - 1) - 1) ^ q < (b ^ q - 1) ^ p by omega
    rw [← Nat.cast_lt (α := ℚ)]
    push_cast [Nat.cast_sub hbp_ge, Nat.cast_sub hbq_ge]
    have hbQ : (1 : ℚ) < (b : ℚ) := by exact_mod_cast (by omega : 1 < b)
    have hbp_pos : (0 : ℚ) < (b : ℚ) ^ (p - 1) := by positivity
    have hbq_pos : (0 : ℚ) < (b : ℚ) ^ q := by positivity
    have h1 : (b : ℚ) ^ (p - 1) - 1 = (b : ℚ) ^ (p - 1) * (1 - 1 / (b : ℚ) ^ (p - 1)) := by
      field_simp
    have h2 : (b : ℚ) ^ q - 1 = (b : ℚ) ^ q * (1 - 1 / (b : ℚ) ^ q) := by
      field_simp
    rw [h1, h2, mul_pow, mul_pow, ← mul_assoc]
    have hcoeff : (b : ℚ) ^ q * ((b : ℚ) ^ (p - 1)) ^ q = ((b : ℚ) ^ q) ^ p := by
      exact_mod_cast hmul_eq
    rw [hcoeff]
    apply mul_lt_mul_of_pos_left _ (by positivity)
    have hbp_gt1 : (1 : ℚ) < (b : ℚ) ^ (p - 1) := one_lt_pow₀ hbQ (by omega)
    have hx_pos : 0 < 1 - 1 / (b : ℚ) ^ (p - 1) := by
      rw [sub_pos, div_lt_one hbp_pos]
      exact hbp_gt1
    have hx_lt1 : 1 - 1 / (b : ℚ) ^ (p - 1) < 1 := by
      linarith [one_div_pos.mpr hbp_pos]
    have hxy : 1 - 1 / (b : ℚ) ^ (p - 1) < 1 - 1 / (b : ℚ) ^ q := by
      have hpow_lt : (b : ℚ) ^ (p - 1) < (b : ℚ) ^ q := pow_lt_pow_right₀ hbQ (by omega)
      have hdiv_lt : 1 / (b : ℚ) ^ q < 1 / (b : ℚ) ^ (p - 1) :=
        one_div_lt_one_div_of_lt hbp_pos hpow_lt
      linarith
    calc (1 - 1 / (b : ℚ) ^ (p - 1)) ^ q
        < (1 - 1 / (b : ℚ) ^ (p - 1)) ^ p := pow_lt_pow_right_of_lt_one₀ hx_pos hx_lt1 hpq
      _ < (1 - 1 / (b : ℚ) ^ q) ^ p := pow_lt_pow_left₀ hxy hx_pos.le (by omega)
  · rw [hmul_eq]
    set m := b ^ q - 1
    have hm1 : 1 ≤ m := by
      have : 2 ≤ b ^ q := le_trans hb (Nat.le_self_pow (by omega) b)
      omega
    have hbq_eq : b ^ q = m + 1 := by omega
    rw [hbq_eq]
    have hlt : m ^ (p - 1) < (m + 1) ^ (p - 1) :=
      Nat.pow_lt_pow_left (Nat.lt_succ_self m) (by omega)
    have hstep : (m + 1) ^ p = (m + 1) * (m + 1) ^ (p - 1) := by
      cases p with
      | zero => omega
      | succ k => simp [pow_succ']
    rw [hstep]
    have hge : (m + 1) * (m ^ (p - 1) + 1) ≤ (m + 1) * (m + 1) ^ (p - 1) :=
      Nat.mul_le_mul_left (m + 1) hlt
    have hm_pow : m * m ^ (p - 1) = m ^ p := by
      cases p with
      | zero => omega
      | succ k => simp [pow_succ']
    have hexp : (m + 1) * (m ^ (p - 1) + 1) = m ^ p + m ^ (p - 1) + m + 1 := by
      rw [← hm_pow]
      ring
    omega

/-- **Cassels's Divisibility Theorem (smaller exponent)**: if `x ^ p - y ^ q = 1` with odd primes
`p < q` and nonzero integers `x, y`, then `p ∣ y`. -/
theorem cassels_dvd_y_of_lt (x y : ℤ) (p q : ℕ) (h : IsCatalanPrimeSol x y p q)
    (hpq : p < q) : (p : ℤ) ∣ y := by
  by_contra hndvd
  obtain ⟨a, u, ha0, hu1, -, -, -, hx, -, hy⟩ := cassels_factor_of_not_dvd x y p q h hndvd
  rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
  · have ha_ne_neg_one : a ≠ -1 := by
      intro h1
      rw [h1, h.odd_q.neg_one_pow] at hx
      exact h.2.2.2.2.2.1 (by linarith)
    set b₀ : ℕ := (-a).toNat
    set u₀ : ℕ := u.toNat
    have hb₀_eq : (b₀ : ℤ) = -a := Int.toNat_of_nonneg (by omega)
    have hu₀_eq : (u₀ : ℤ) = u := Int.toNat_of_nonneg (by omega)
    have hb₀ : 2 ≤ b₀ := by omega
    have h_eq : b₀ ^ q * u₀ ^ q = (b₀ ^ q - 1) ^ p + 1 := by
      have h1 : 1 ≤ b₀ ^ q := Nat.one_le_pow q b₀ (by omega)
      zify [h1]
      have ha_eq : a = -(b₀ : ℤ) := by linarith
      have hx' : x = -((b₀ : ℤ) ^ q - 1) := by
        rw [ha_eq, h.odd_q.neg_pow] at hx
        linarith
      have hy' : y ^ q = -((b₀ : ℤ) ^ q * (u₀ : ℤ) ^ q) := by
        rw [hy, ha_eq, ← hu₀_eq, mul_pow, h.odd_q.neg_pow]
        ring
      have hsol : x ^ p - y ^ q = 1 := h.2.2.2.2.2.2.2
      rw [hx', h.odd_p.neg_pow, hy'] at hsol
      linarith
    obtain ⟨h_lo, h_hi⟩ := neg_pow_sandwich b₀ p q hb₀ h.three_le_p hpq
    rw [← h_eq] at h_lo h_hi
    have h_lo' : b₀ ^ (p - 1) - 1 < u₀ :=
      lt_of_pow_lt_pow_left₀ q (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left h_lo)
    have h_hi' : u₀ < b₀ ^ (p - 1) :=
      lt_of_pow_lt_pow_left₀ q (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left h_hi)
    omega
  · set a₀ : ℕ := a.toNat
    set u₀ : ℕ := u.toNat
    have ha₀_eq : (a₀ : ℤ) = a := Int.toNat_of_nonneg (le_of_lt ha_pos)
    have hu₀_eq : (u₀ : ℤ) = u := Int.toNat_of_nonneg (by omega)
    have ha₀ : 1 ≤ a₀ := by omega
    have h_eq : a₀ ^ q * u₀ ^ q = (a₀ ^ q + 1) ^ p - 1 := by
      have h1 : 1 ≤ (a₀ ^ q + 1) ^ p := Nat.one_le_pow p (a₀ ^ q + 1) (by positivity)
      zify [h1]
      rw [ha₀_eq, hu₀_eq]
      have hx' : x = a ^ q + 1 := by linarith
      have hy' : y ^ q = a ^ q * u ^ q := by rw [hy, mul_pow]
      have hsol : x ^ p - y ^ q = 1 := h.2.2.2.2.2.2.2
      rw [hx', hy'] at hsol
      linarith
    obtain ⟨h_lo, h_hi⟩ := pos_pow_sandwich a₀ p q ha₀ h.three_le_p hpq
    rw [← h_eq] at h_lo h_hi
    have h_lo' : a₀ ^ (p - 1) < u₀ :=
      lt_of_pow_lt_pow_left₀ q (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left h_lo)
    have h_hi' : u₀ < a₀ ^ (p - 1) + 1 :=
      lt_of_pow_lt_pow_left₀ q (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left h_hi)
    omega

/-- **Cassels's Divisibility Theorem (larger exponent)**: if `x ^ p - y ^ q = 1` with odd primes
`q < p` and nonzero integers `x, y`, then `q ∣ x`. -/
lemma cassels_dvd_x_of_gt (x y : ℤ) (p q : ℕ) (h : IsCatalanPrimeSol x y p q)
    (hqp : q < p) : (q : ℤ) ∣ x := by
  have hsymm := cassels_dvd_y_of_lt (-y) (-x) q p h.symm hqp
  exact dvd_neg.mp hsymm

/-- **Cassels's Minimum Prime Divisibility Theorem**: in any prime-exponent solution to
`x ^ p - y ^ q = 1`, the smaller prime divides the opposite base. -/
theorem cassels_min_prime_dvd (x y : ℤ) (p q : ℕ) (h : IsCatalanPrimeSol x y p q) :
    (p < q ∧ (p : ℤ) ∣ y) ∨ (q < p ∧ (q : ℤ) ∣ x) := by
  rcases lt_or_gt_of_ne h.2.2.2.2.1 with hpq | hqp
  · exact Or.inl ⟨hpq, cassels_dvd_y_of_lt x y p q h hpq⟩
  · exact Or.inr ⟨hqp, cassels_dvd_x_of_gt x y p q h hqp⟩

/-- Lower bounds and prime-square congruences from Cassels divisibility for positive solutions. -/
lemma cassels_lower_bounds (x y : ℤ) (p q : ℕ) (h : IsCatalanPrimeSol x y p q)
    (hx : 0 < x) (hy : 0 < y) (hpy : (p : ℤ) ∣ y) (hqx : (q : ℤ) ∣ x) :
    (p : ℤ) ^ (q - 1) + 1 ≤ x ∧ (q : ℤ) ^ (p - 1) - 1 ≤ y ∧
      (p : ℤ) ^ 2 ∣ x - 1 ∧ (q : ℤ) ^ 2 ∣ y + 1 := by
  obtain ⟨_, a, u, -, hu1, -, -, hx1, -, hy_eq, -⟩ := cassels_factor_of_dvd x y p q h hpy
  obtain ⟨_, b, v, -, hv1, -, -, hy1, -, hx_eq⟩ := cassels_factor_symm_of_dvd x y p q h hqx
  have hp3 : 3 ≤ p := h.three_le_p
  have hq3 : 3 ≤ q := h.three_le_q
  have ha_pos : 0 < a := by
    by_contra ha
    push Not at ha
    have : (p : ℤ) * a * u ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by omega) ha) (by omega)
    omega
  have hb_pos : 0 < b := by
    by_contra hb
    push Not at hb
    have : (q : ℤ) * b * v ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by omega) hb) (by omega)
    omega
  have haq : (1 : ℤ) ≤ a ^ q := one_le_pow₀ (by omega)
  have hbp : (1 : ℤ) ≤ b ^ p := one_le_pow₀ (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hp_nonneg : (0 : ℤ) ≤ (p : ℤ) ^ (q - 1) := by positivity
    nlinarith
  · have hq_nonneg : (0 : ℤ) ≤ (q : ℤ) ^ (p - 1) := by positivity
    nlinarith
  · exact dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) ⟨a ^ q, hx1⟩
  · exact dvd_trans (pow_dvd_pow (q : ℤ) (by omega)) ⟨b ^ p, hy1⟩

/-- Cassels sandwich relations when `p < q` and `q ∤ x` for a positive solution `x ^ p - y ^ q
    = 1`. -/
lemma cassels_sandwich_of_lt_not_dvd (x y : ℤ) (p q : ℕ) (h : IsCatalanPrimeSol x y p q)
    (hx : 0 < x) (hy : 0 < y) (hpq : p < q) (hndvd : ¬ (q : ℤ) ∣ x) :
    ∃ a b : ℤ, 0 < a ∧ 1 < b ∧
      x - 1 = (p : ℤ) ^ (q - 1) * a ^ q ∧
      y + 1 = b ^ p ∧
      (p : ℤ) ∣ b - 1 ∧
      (p : ℤ) ∣ a ∧
      (p : ℤ) ^ 2 ∣ y ∧
      b < (p : ℤ) * a ∧
      (p : ℤ) ^ (q - 1) * a ^ q < b ^ q := by
  have hpy : (p : ℤ) ∣ y := cassels_dvd_y_of_lt x y p q h hpq
  obtain ⟨_, a, u, _, hu1, _, hndvd_pu, hx1, hgeom_x, hy_eq, _⟩ :=
    cassels_factor_of_dvd x y p q h hpy
  obtain ⟨b, _, _, _, _, _, _, hy1, _, _⟩ :=
    cassels_factor_symm_of_not_dvd x y p q h hndvd
  have hp3 : 3 ≤ p := h.three_le_p
  have hq3 : 3 ≤ q := h.three_le_q
  have hp_pos : (0 : ℤ) < p := by omega
  have ha_pos : 0 < a := by
    by_contra ha
    push Not at ha
    have hpu : 0 < (p : ℤ) * u := mul_pos hp_pos (by omega)
    have : (p : ℤ) * a * u ≤ 0 := by
      have h1 : (p : ℤ) * a * u = ((p : ℤ) * u) * a := by ring
      rw [h1]
      exact mul_nonpos_of_nonneg_of_nonpos hpu.le ha
    linarith [hy_eq]
  have hb_gt_one : 1 < b := by
    by_contra hb
    push Not at hb
    rcases le_or_gt 0 b with hb0 | hb0
    · have : b ^ p ≤ 1 ^ p := pow_le_pow_left₀ hb0 hb p
      rw [one_pow] at this
      linarith [hy1]
    · have : b ^ p < 0 := h.odd_p.pow_neg hb0
      linarith [hy1]
  have hpb1 : (p : ℤ) ∣ b - 1 := by
    have : Fact p.Prime := ⟨h.1⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hy0 : (y : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mpr hpy
    have hbp : ((b : ZMod p) ^ p) = (b : ZMod p) := ZMod.pow_card (b : ZMod p)
    have hcast : ((y + 1 : ℤ) : ZMod p) = ((b ^ p : ℤ) : ZMod p) := congrArg Int.cast hy1
    push_cast at hcast ⊢
    rw [hy0, zero_add, hbp] at hcast
    rw [← hcast, sub_self]
  have hp2y : (p : ℤ) ^ 2 ∣ y := by
    obtain ⟨w, _, _, _, hgeom_b, _⟩ := geom_sum_eq_prime_mul_of_dvd b p h.1 h.2.2.1 hpb1
    obtain ⟨k, hk⟩ := hpb1
    have hy_fac : y = (b - 1) * ∑ i ∈ Finset.range p, b ^ i := by
      rw [sub_one_mul_geom_sum]
      linarith [hy1]
    rw [hy_fac, hk, hgeom_b]
    exact ⟨k * w, by ring⟩
  have hpa : (p : ℤ) ∣ a := by
    have hprime_p : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp h.1
    have hdvd_au : (p : ℤ) ∣ a * u := by
      obtain ⟨k, hk⟩ := hp2y
      refine ⟨k, ?_⟩
      have : (p : ℤ) * (a * u) = (p : ℤ) * ((p : ℤ) * k) := by
        calc (p : ℤ) * (a * u) = y := by linarith [hy_eq]
          _ = (p : ℤ) ^ 2 * k := hk
          _ = (p : ℤ) * ((p : ℤ) * k) := by ring
      exact mul_left_cancel₀ (by omega : (p : ℤ) ≠ 0) this
    rcases hprime_p.dvd_or_dvd hdvd_au with h1 | h2
    · exact h1
    · exact absurd h2 hndvd_pu
  have hx_gt_one : 1 < x := by
    have hpow_pos : 0 < (p : ℤ) ^ (q - 1) * a ^ q := by positivity
    linarith [hx1]
  have hx_lt_paq : x < ((p : ℤ) * a) ^ q := by
    have hM_pos : 0 < (p : ℤ) ^ (q - 1) * a ^ q := by positivity
    have hpaq : ((p : ℤ) * a) ^ q = (p : ℤ) * ((p : ℤ) ^ (q - 1) * a ^ q) := by
      rw [mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ q)]
    rw [hpaq]
    have hp3' : (3 : ℤ) ≤ p := by exact_mod_cast hp3
    nlinarith [hx1]
  have hba : b < (p : ℤ) * a := by
    have hsum_lt : ∑ i ∈ Finset.range p, x ^ i < (p : ℤ) * x ^ (p - 1) := by
      have hconst : (p : ℤ) * x ^ (p - 1) = ∑ _i ∈ Finset.range p, x ^ (p - 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hconst]
      apply Finset.sum_lt_sum
      · intro i hi
        have hi' : i ≤ p - 1 := by
          have := Finset.mem_range.mp hi
          omega
        exact pow_le_pow_right₀ (by omega) hi'
      · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
        rw [pow_zero]
        exact one_lt_pow₀ hx_gt_one (by omega)
    have huq_lt : u ^ q < x ^ (p - 1) := by
      nlinarith [hgeom_x, hsum_lt]
    have hxp1_lt : x ^ (p - 1) < (((p : ℤ) * a) ^ (p - 1)) ^ q := by
      calc x ^ (p - 1) < (((p : ℤ) * a) ^ q) ^ (p - 1) :=
            pow_lt_pow_left₀ hx_lt_paq hx.le (by omega)
        _ = (((p : ℤ) * a) ^ (p - 1)) ^ q := by rw [← pow_mul, mul_comm q (p - 1), pow_mul]
    have hu_lt : u < ((p : ℤ) * a) ^ (p - 1) := by
      by_contra hle
      push Not at hle
      have hpow : (((p : ℤ) * a) ^ (p - 1)) ^ q ≤ u ^ q :=
        pow_le_pow_left₀ (by positivity) hle q
      linarith
    have hpa_gt_one : 1 < (p : ℤ) * a := by nlinarith
    have hbp_lt : b ^ p < ((p : ℤ) * a) ^ p := by
      have hu_le : u ≤ ((p : ℤ) * a) ^ (p - 1) - 1 := by omega
      have hmul : (p : ℤ) * a * u ≤ (p : ℤ) * a * (((p : ℤ) * a) ^ (p - 1) - 1) :=
        mul_le_mul_of_nonneg_left hu_le (by positivity)
      have hpow_eq : (p : ℤ) * a * ((p : ℤ) * a) ^ (p - 1) = ((p : ℤ) * a) ^ p := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p)]
      nlinarith [hy1, hy_eq, hmul, hpow_eq]
    by_contra hle
    push Not at hle
    have : ((p : ℤ) * a) ^ p ≤ b ^ p := pow_le_pow_left₀ (by positivity) hle p
    linarith
  have hsand : (p : ℤ) ^ (q - 1) * a ^ q < b ^ q := by
    have hyq_lt : y ^ q + 1 < (y + 1) ^ q := by
      have hq_split : q = (q - 2) + 2 := by omega
      have hy_ge : (1 : ℤ) ≤ y ^ (q - 2) := one_le_pow₀ (by omega)
      have hpow_le : y ^ (q - 2) ≤ (y + 1) ^ (q - 2) :=
        pow_le_pow_left₀ hy.le (by omega) (q - 2)
      have hmul_le : y ^ (q - 2) * (y + 1) ^ 2 ≤ (y + 1) ^ (q - 2) * (y + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right hpow_le (by positivity)
      have hpow_y : y ^ (q - 2) * y ^ 2 = y ^ q := by
        rw [← pow_add, ← hq_split]
      have hpow_y1 : (y + 1) ^ (q - 2) * (y + 1) ^ 2 = (y + 1) ^ q := by
        rw [← pow_add, ← hq_split]
      nlinarith [hmul_le, hpow_y, hpow_y1, hy_ge]
    have hxp_lt : x ^ p < (b ^ q) ^ p := by
      have hxp : x ^ p = y ^ q + 1 := by linarith [h.2.2.2.2.2.2.2]
      calc x ^ p = y ^ q + 1 := hxp
        _ < (y + 1) ^ q := hyq_lt
        _ = (b ^ p) ^ q := by rw [hy1]
        _ = (b ^ q) ^ p := by rw [← pow_mul, mul_comm, pow_mul]
    have hx_lt_bq : x < b ^ q := by
      by_contra hle
      push Not at hle
      have : (b ^ q) ^ p ≤ x ^ p := pow_le_pow_left₀ (by positivity) hle p
      linarith
    linarith [hx1]
  exact ⟨a, b, ha_pos, hb_gt_one, hx1, hy1, hpb1, hpa, hp2y, hba, hsand⟩

/-! ### Section 5: Double Wieferich Pairs and Elementary Wieferich Lift -/

/-- A pair of distinct primes `(p, q)` is a **double Wieferich pair** if
`p ^ (q - 1) ≡ 1 [MOD q ^ 2]` and `q ^ (p - 1) ≡ 1 [MOD p ^ 2]`. -/
def IsDoubleWieferichPair (p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ^ (q - 1) ≡ 1 [MOD q ^ 2] ∧ q ^ (p - 1) ≡ 1 [MOD p ^ 2]

lemma isDoubleWieferichPair_iff (p q : ℕ) :
    IsDoubleWieferichPair p q ↔
      p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ^ (q - 1) ≡ 1 [MOD q ^ 2] ∧ q ^ (p - 1) ≡ 1 [MOD p ^ 2] :=
  Iff.rfl

lemma IsDoubleWieferichPair.symm {p q : ℕ} (h : IsDoubleWieferichPair p q) :
    IsDoubleWieferichPair q p :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.2, h.2.2.2.1⟩

/-- The pair `(3, 5)` is not a double Wieferich pair (`3 ^ 4 = 81 ≢ 1 [MOD 25]`). -/
lemma not_isDoubleWieferichPair_3_5 : ¬ IsDoubleWieferichPair 3 5 := by
  intro h
  have h1 := h.2.2.2.1
  norm_num [Nat.ModEq] at h1

/-- The pair `(83, 4871)` is a classical double Wieferich pair. -/
lemma isDoubleWieferichPair_83_4871 : IsDoubleWieferichPair 83 4871 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [← ZMod.natCast_eq_natCast_iff]
    rw [Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
    change (83 : ZMod (4871 ^ 2)) ^ 4870 = 1
    have h : (83 : ZMod (4871 ^ 2)) ^ 4870 =
        ((83 : ZMod (4871 ^ 2)) ^ 70) ^ 69 * (83 : ZMod (4871 ^ 2)) ^ 40 := by
      rw [← pow_mul, ← pow_add]
    rw [h]
    decide
  · rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    decide

/-- Lifting a congruence modulo `q` to a `q`-th power modulo `q ^ 2`:
if `z ≡ 1 [ZMOD q]`, then `z ^ q ≡ 1 [ZMOD q ^ 2]`. -/
lemma pow_prime_modEq_one_sq_of_modEq_one (q : ℕ) (z : ℤ)
    (hz : z ≡ 1 [ZMOD (q : ℤ)]) : z ^ q ≡ 1 [ZMOD (q : ℤ) ^ 2] := by
  have h1 : (q : ℤ) ∣ z - 1 := Int.modEq_iff_dvd.mp hz.symm
  have h2 : (q : ℤ) ∣ ∑ i ∈ Finset.range q, z ^ i :=
    Int.modEq_zero_iff_dvd.mp
      (((geom_sum_modEq_self z q).of_dvd h1).trans (Int.modEq_zero_iff_dvd.mpr dvd_rfl))
  have hmul : (q : ℤ) ^ 2 ∣ (z - 1) * ∑ i ∈ Finset.range q, z ^ i := by
    rw [sq]
    exact mul_dvd_mul h1 h2
  rw [sub_one_mul_geom_sum] at hmul
  exact (Int.modEq_iff_dvd.mpr hmul).symm

/-- **Elementary Wieferich Lift**: if `∑ i < p, x ^ i = p * u ^ q` with `IsCoprime (q : ℤ) u` and
`q ^ 2 ∣ x`, then `p ^ (q - 1) ≡ 1 [MOD q ^ 2]`. -/
theorem wieferich_of_sq_dvd (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (_hqp : q ≠ p)
    (x u : ℤ) (hsum : ∑ i ∈ Finset.range p, x ^ i = (p : ℤ) * u ^ q)
    (hcop : IsCoprime (q : ℤ) u) (hq2x : (q : ℤ) ^ 2 ∣ x) :
    p ^ (q - 1) ≡ 1 [MOD q ^ 2] := by
  have hsum_mod : ∑ i ∈ Finset.range p, x ^ i ≡ 1 [ZMOD (q : ℤ) ^ 2] := by
    rw [Int.modEq_iff_dvd]
    have hsum_split :
        ∑ i ∈ Finset.range p, x ^ i = (∑ i ∈ Finset.range (p - 1), x ^ (i + 1)) + 1 := by
      conv_lhs => rw [← Nat.sub_add_cancel hp.one_le, Finset.sum_range_succ']
      simp
    rw [hsum_split]
    have hdvd : (q : ℤ) ^ 2 ∣ ∑ i ∈ Finset.range (p - 1), x ^ (i + 1) :=
      Finset.dvd_sum fun i _ => hq2x.trans (dvd_pow_self x (Nat.succ_ne_zero i))
    simpa [sub_eq_add_neg] using hdvd.neg_right
  have hpu : (p : ℤ) * u ^ q ≡ 1 [ZMOD (q : ℤ) ^ 2] := hsum ▸ hsum_mod
  have hpow : (p : ℤ) ^ (q - 1) * (u ^ (q - 1)) ^ q ≡ 1 [ZMOD (q : ℤ) ^ 2] := by
    have h1 := hpu.pow (q - 1)
    rw [mul_pow, ← pow_mul, mul_comm q (q - 1), pow_mul, one_pow] at h1
    exact h1
  have hu_flt : u ^ (q - 1) ≡ 1 [ZMOD (q : ℤ)] := by
    have : Fact q.Prime := ⟨hq⟩
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    apply ZMod.pow_card_sub_one_eq_one
    intro hu0
    have hqu : (q : ℤ) ∣ u := (ZMod.intCast_zmod_eq_zero_iff_dvd u q).mp hu0
    have hunit : IsUnit (q : ℤ) := hcop.isUnit_of_dvd' dvd_rfl hqu
    rcases Int.isUnit_iff.mp hunit with h1 | h1 <;> have := hq.two_le <;> omega
  have hu_pow : (u ^ (q - 1)) ^ q ≡ 1 [ZMOD (q : ℤ) ^ 2] :=
    pow_prime_modEq_one_sq_of_modEq_one q (u ^ (q - 1)) hu_flt
  have hp_mod : (p : ℤ) ^ (q - 1) ≡ 1 [ZMOD (q : ℤ) ^ 2] := by
    have h1 : (p : ℤ) ^ (q - 1) * 1 ≡ (p : ℤ) ^ (q - 1) * (u ^ (q - 1)) ^ q [ZMOD (q : ℤ) ^ 2] :=
      (Int.ModEq.refl _).mul hu_pow.symm
    rw [mul_one] at h1
    exact h1.trans hpow
  exact Int.natCast_modEq_iff.mp (by simpa using hp_mod)

/-- If a Catalan prime solution satisfies Cassels divisibility together with the prime-square
divisibilities `q ^ 2 ∣ x` and `p ^ 2 ∣ y`, then `(p, q)` is a double Wieferich pair. -/
lemma double_wieferich_of_sq_dvd (x y : ℤ) (p q : ℕ) (h : IsCatalanPrimeSol x y p q)
    (hpy : (p : ℤ) ∣ y) (hqx : (q : ℤ) ∣ x)
    (hq2x : (q : ℤ) ^ 2 ∣ x) (hp2y : (p : ℤ) ^ 2 ∣ y) :
    IsDoubleWieferichPair p q := by
  obtain ⟨_, a, u, _, _, _, _, _, hsum_p, hy_eq, _⟩ := cassels_factor_of_dvd x y p q h hpy
  obtain ⟨_, b, v, _, _, _, _, _, hsum_q, hx_eq⟩ := cassels_factor_symm_of_dvd x y p q h hqx
  obtain ⟨r, s, hrs⟩ := h.isCoprime_xy
  obtain ⟨kx, hkx⟩ := hqx
  obtain ⟨ky, hky⟩ := hpy
  have hcop_qu : IsCoprime (q : ℤ) u :=
    ⟨r * kx, s * ((p : ℤ) * a), by rw [hkx, hy_eq] at hrs; linear_combination hrs⟩
  have hcop_pv : IsCoprime (p : ℤ) v :=
    ⟨s * ky, r * ((q : ℤ) * b), by rw [hx_eq, hky] at hrs; linear_combination hrs⟩
  exact ⟨h.1, h.2.1, h.2.2.2.2.1,
    wieferich_of_sq_dvd p q h.1 h.2.1 h.2.2.2.2.1.symm x u hsum_p hcop_qu hq2x,
    wieferich_of_sq_dvd q p h.2.1 h.1 h.2.2.2.2.1 (-y) v hsum_q hcop_pv (dvd_neg.mpr hp2y)⟩

end PaperLib.NumberTheory.Cyclotomic.Catalan.CasselsWieferich
