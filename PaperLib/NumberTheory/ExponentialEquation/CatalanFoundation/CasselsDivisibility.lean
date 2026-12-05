module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.RingTheory.Coprime.Basic

import PaperLib.NumberTheory.Cyclotomic.LiftingExponent
import PaperLib.NumberTheory.Diophantine.ConsecutivePowers
import PaperLib.NumberTheory.ExponentialEquation.RepunitDivisibility
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cassels's Divisibility Theorems for Catalan's Equation

Elementary arithmetic foundations for Catalan's equation `x ^ p - y ^ q = 1` with odd
prime exponents `p` and `q`: canonical predicates, sign symmetry, base lower bounds,
exact factorization dichotomies via Lifting the Exponent, Cassels's divisibility theorems
(including `q ∣ x` for `p < q < 2 * p`), Cassels lower bounds, modular congruences on the
repunit factors, and sharpness witnesses.
-/

public section

namespace CatalanFoundation

/-! ### Canonical Predicates -/

/-- Signed-integer solution `(x, y)` to `x ^ p - y ^ q = 1` with odd primes `p, q`. -/
@[expose] def IsCatalanPrimeSol (x y : ℤ) (p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ x ≠ 0 ∧ y ≠ 0 ∧ x ^ p - y ^ q = 1

/-- Definitional unfolding of `IsCatalanPrimeSol`. -/
theorem isCatalanPrimeSol_def (x y : ℤ) (p q : ℕ) : IsCatalanPrimeSol x y p q =
    (p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ x ≠ 0 ∧ y ≠ 0 ∧ x ^ p - y ^ q = 1) := rfl

/-- Logical characterization of `IsCatalanPrimeSol`. -/
theorem isCatalanPrimeSol_iff (x y : ℤ) (p q : ℕ) : IsCatalanPrimeSol x y p q ↔
    p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ x ≠ 0 ∧ y ≠ 0 ∧ x ^ p - y ^ q = 1 := Iff.rfl

/-- Positive natural-number solution `(x, y)` to `x ^ p = y ^ q + 1` with odd primes `p, q`. -/
@[expose] def IsPositiveCatalanPrimeSol (x y p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 0 < x ∧ 0 < y ∧ x ^ p = y ^ q + 1

/-- Definitional unfolding of `IsPositiveCatalanPrimeSol`. -/
theorem isPositiveCatalanPrimeSol_def (x y p q : ℕ) : IsPositiveCatalanPrimeSol x y p q =
    (p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 0 < x ∧ 0 < y ∧ x ^ p = y ^ q + 1) := rfl

/-- Logical characterization of `IsPositiveCatalanPrimeSol`. -/
theorem isPositiveCatalanPrimeSol_iff (x y p q : ℕ) :
    IsPositiveCatalanPrimeSol x y p q ↔
      p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 0 < x ∧ 0 < y ∧ x ^ p = y ^ q + 1 := Iff.rfl

private theorem toPositive {x y : ℤ} {p q : ℕ} (h : IsCatalanPrimeSol x y p q)
    (hx : 0 < x) (hy : 0 < y) : IsPositiveCatalanPrimeSol x.toNat y.toNat p q := by
  rcases h with ⟨hp, hq, hp2, hq2, _, _, heq⟩
  refine ⟨hp, hq, hp2, hq2, Int.pos_iff_toNat_pos.mp hx, Int.pos_iff_toNat_pos.mp hy, ?_⟩
  zify; rw [Int.toNat_of_nonneg hx.le, Int.toNat_of_nonneg hy.le]; omega

/-! ### Sign Symmetry, Positivity, and Base Reduction -/

/-- Sign symmetry of Catalan's equation for odd prime exponents: `(x, y, p, q) ↦ (-y, -x, q, p)`. -/
theorem IsCatalanPrimeSol.symm {x y : ℤ} {p q : ℕ} (h : IsCatalanPrimeSol x y p q) :
    IsCatalanPrimeSol (-y) (-x) q p := by
  rcases h with ⟨hp, hq, hp2, hq2, hx, hy, heq⟩
  refine ⟨hq, hp, hq2, hp2, neg_ne_zero.mpr hy, neg_ne_zero.mpr hx, ?_⟩
  rw [(hq.odd_of_ne_two hq2).neg_pow, (hp.odd_of_ne_two hp2).neg_pow]; omega

private theorem pow_add_one_lt_succ_pow {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) :
    m ^ k + 1 < (m + 1) ^ k := by
  induction hk with | refl => nlinarith | @step n _ ih =>
    rw [Nat.succ_eq_add_one, pow_succ, pow_succ]; nlinarith [Nat.one_le_pow n m hm]

/-- Any signed-integer Catalan solution with odd prime exponents has same-sign bases. -/
theorem IsCatalanPrimeSol.same_sign {x y : ℤ} {p q : ℕ} (h : IsCatalanPrimeSol x y p q) :
    (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0) := by
  rcases h with ⟨hp, hq, hp2, hq2, hx, hy, heq⟩
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos <;>
    rcases lt_or_gt_of_ne hy with hy_neg | hy_pos
  · exact Or.inr ⟨hx_neg, hy_neg⟩
  · have h1 : 0 < (-x) ^ p := pow_pos (by omega) p
    rw [(hp.odd_of_ne_two hp2).neg_pow] at h1; have : 1 ≤ y ^ q := one_le_pow₀ hy_pos; omega
  · have : 1 ≤ x ^ p := one_le_pow₀ hx_pos; have h2 : 0 < (-y) ^ q := pow_pos (by omega) q
    rw [(hq.odd_of_ne_two hq2).neg_pow] at h2; omega
  · exact Or.inl ⟨hx_pos, hy_pos⟩

/-- Every signed-integer Catalan solution is either positive or becomes positive via `symm`. -/
theorem IsCatalanPrimeSol.exists_positive {x y : ℤ} {p q : ℕ} (h : IsCatalanPrimeSol x y p q) :
    (0 < x ∧ 0 < y) ∨ (0 < -y ∧ 0 < -x ∧ IsCatalanPrimeSol (-y) (-x) q p) :=
  h.same_sign.imp id fun ⟨hx, hy⟩ ↦ ⟨by omega, by omega, h.symm⟩

/-- The prime exponents of any Catalan solution are distinct. -/
theorem IsCatalanPrimeSol.ne_exp {x y : ℤ} {p q : ℕ} (h : IsCatalanPrimeSol x y p q) :
    p ≠ q := fun hpq ↦ by
  subst hpq
  have hne : ∀ {a b : ℕ}, 0 < b → 2 ≤ p → a ^ p ≠ b ^ p + 1 := fun {a b} hb hp2 heq ↦ by
    have hba : b + 1 ≤ a := by by_contra h; have := Nat.pow_le_pow_left (by omega : a ≤ b) p; omega
    have := Nat.pow_le_pow_left hba p; have := pow_add_one_lt_succ_pow hb hp2; omega
  rcases h.exists_positive with ⟨hx, hy⟩ | ⟨hy, hx, hsym⟩
  · rcases toPositive h hx hy with ⟨hp, _, _, _, _, hy', heq⟩; exact hne hy' hp.two_le heq
  · rcases toPositive hsym hy hx with ⟨hp, _, _, _, _, hx', heq⟩; exact hne hx' hp.two_le heq

/-- In any positive Catalan solution with odd prime exponents, `3 ≤ x ∧ 3 ≤ y`. -/
theorem IsPositiveCatalanPrimeSol.three_le_x_and_three_le_y {x y p q : ℕ}
    (h : IsPositiveCatalanPrimeSol x y p q) : 3 ≤ x ∧ 3 ≤ y := by
  rcases h with ⟨hp, hq, hp2, _, hx, hy, heq⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hx2 : 2 ≤ x := by
    by_contra hlt; rw [show x = 1 by omega, one_pow] at heq; have := Nat.one_le_pow q y hy; omega
  have hy2 : 2 ≤ y := by
    by_contra hlt; rw [show y = 1 by omega, one_pow] at heq
    have := (Nat.pow_le_pow_left hx2 3).trans (Nat.pow_le_pow_right (by omega) hp3); omega
  have hx_ne2 : x ≠ 2 := fun h2 ↦ Nat.pow_add_one_ne_two_pow hy2 hq.two_le (h2 ▸ heq).symm
  have hy_ne2 : y ≠ 2 := fun h2 ↦ hp2 ((Nat.pow_sub_one_eq_two_pow_iff (u := q) hx2 hp.two_le).mp
    (Nat.sub_eq_of_eq_add (h2 ▸ heq))).2.1
  omega

/-- The bases `x` and `y` of a positive Catalan solution are coprime. -/
theorem IsPositiveCatalanPrimeSol.coprime_xy {x y p q : ℕ}
    (h : IsPositiveCatalanPrimeSol x y p q) : x.Coprime y := by
  rcases h with ⟨hp, hq, _, _, _, _, heq⟩
  refine Nat.coprime_of_dvd fun r hr hrx hry ↦ ?_
  have hrxp : r ∣ x ^ p := dvd_pow hrx hp.ne_zero
  rw [heq] at hrxp; exact hr.not_dvd_one ((Nat.dvd_add_right (dvd_pow hry hq.ne_zero)).mp hrxp)

/-! ### Exact Factorization Dichotomies -/

private theorem exists_pow_of_coprime_mul_eq_pow {A B y q : ℕ}
    (hq : Odd q) (hcop : A.Coprime B) (hmul : A * B = y ^ q) :
    ∃ a u : ℕ, A = a ^ q ∧ B = u ^ q ∧ y = a * u := by
  have hmul_z : (A : ℤ) * (B : ℤ) = (y : ℤ) ^ q := by exact_mod_cast hmul
  obtain ⟨⟨d, hd⟩, ⟨e, he⟩⟩ :=
    Int.eq_pow_of_mul_eq_pow_odd (Nat.isCoprime_iff_coprime.mpr hcop) hq hmul_z
  have hnn : ∀ {z : ℤ} {n : ℕ}, (n : ℤ) = z ^ q → 0 ≤ z := fun {z _} hz ↦ by
    by_contra hlt; have : 0 < (-z) ^ q := pow_pos (by omega) q; rw [hq.neg_pow] at this; omega
  have hd0 := hnn hd; have he0 := hnn he
  refine ⟨d.toNat, e.toNat, by zify; rwa [Int.toNat_of_nonneg hd0],
    by zify; rwa [Int.toNat_of_nonneg he0], (Nat.pow_left_inj hq.pos.ne').mp ?_⟩
  rw [mul_pow]; zify; rw [Int.toNat_of_nonneg hd0, Int.toNat_of_nonneg he0, ← hd, ← he, hmul_z]

private theorem gcd_sub_one_pow_sub_one_div_dvd {x p : ℕ} (hx : 1 < x) :
    Nat.gcd (x - 1) ((x ^ p - 1) / (x - 1)) ∣ p :=
  (Nat.ModEq.dvd_iff (Nat.pow_sub_one_div_modEq_of_modEq_one hx
    ((Nat.modEq_iff_dvd' (by omega)).mpr (Nat.gcd_dvd_left _ _)).symm p) (dvd_refl _)).mp
    (Nat.gcd_dvd_right _ _)

private theorem prime_dvd_sub_one_of_dvd_pow_sub_one {x p : ℕ}
    (hp : p.Prime) (hx : 1 ≤ x) (hdvd : p ∣ x ^ p - 1) : p ∣ x - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hz : ((x ^ p - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  rw [Nat.cast_sub (Nat.one_le_pow p x hx), Nat.cast_pow, Nat.cast_one, sub_eq_zero] at hz
  exact (ZMod.natCast_eq_zero_iff _ _).mp
    (by rw [Nat.cast_sub hx, Nat.cast_one, ← ZMod.pow_card (x : ZMod p), hz, sub_self])

private theorem prime_dvd_add_one_of_dvd_pow_add_one {y q : ℕ}
    (hq : q.Prime) (hdvd : q ∣ y ^ q + 1) : q ∣ y + 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hz : ((y ^ q + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one, add_eq_zero_iff_eq_neg] at hz
  exact (ZMod.natCast_eq_zero_iff _ _).mp
    (by rw [Nat.cast_add, Nat.cast_one, ← ZMod.pow_card (y : ZMod q), hz, neg_add_cancel])

private theorem int_modEq_sum {ι : Type*} {s : Finset ι} {f g : ι → ℤ} {m : ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) : ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private theorem alt_geom_sum_int (y : ℕ) {q : ℕ} (hq : Odd q) :
    ((y : ℤ) + 1) * (∑ i ∈ Finset.range q, (-(y : ℤ)) ^ i) = (y : ℤ) ^ q + 1 := by
  rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ (by ring :
    ((y : ℤ) + 1) * (-(y : ℤ)) ^ i = (-(y : ℤ)) ^ i - (-(y : ℤ)) ^ (i + 1)),
    Finset.sum_range_sub' (fun i ↦ (-(y : ℤ)) ^ i) q, pow_zero, hq.neg_pow]; ring

private theorem mul_pow_add_one_div (y : ℕ) {q : ℕ} (hq : Odd q) :
    (y + 1) * ((y ^ q + 1) / (y + 1)) = y ^ q + 1 :=
  Nat.mul_div_cancel' (by simpa [one_pow] using hq.nat_add_dvd_pow_add_pow y 1)

private theorem gcd_add_one_pow_add_one_div_dvd (y : ℕ) {q : ℕ} (hq : Odd q) :
    Nat.gcd (y + 1) ((y ^ q + 1) / (y + 1)) ∣ q := by
  set R := (y ^ q + 1) / (y + 1); set d := Nat.gcd (y + 1) R
  have hR_int : (R : ℤ) = ∑ i ∈ Finset.range q, (-(y : ℤ)) ^ i := mul_left_cancel₀ (by omega)
    ((by exact_mod_cast mul_pow_add_one_div y hq : ((y : ℤ) + 1) * R = (y : ℤ) ^ q + 1).trans
      (alt_geom_sum_int y hq).symm)
  have hmod_y : -(y : ℤ) ≡ 1 [ZMOD (d : ℤ)] := Int.modEq_iff_dvd.mpr <| by
    simpa [sub_neg_eq_add, add_comm] using
      (by exact_mod_cast Nat.gcd_dvd_left (y + 1) R : (d : ℤ) ∣ (y : ℤ) + 1)
  have hmod_R : (R : ℤ) ≡ (q : ℤ) [ZMOD (d : ℤ)] := by
    rw [hR_int]
    have hsum := int_modEq_sum (s := Finset.range q) fun i _ ↦ by simpa using hmod_y.pow i
    simpa [Finset.sum_const, Finset.card_range] using hsum
  exact_mod_cast (Int.ModEq.dvd_iff hmod_R).mp (by exact_mod_cast Nat.gcd_dvd_right (y + 1) R)

private theorem lt_pow_add_one_div {y q : ℕ} (hy : 3 ≤ y) (hq : 3 ≤ q) (hq_odd : Odd q) :
    q < (y ^ q + 1) / (y + 1) := by
  have h2q : 2 * q < 3 ^ (q - 1) := by
    clear hy hq_odd; induction hq with | refl => norm_num | @step k hk ih =>
      have : 3 ≤ k := hk
      rw [Nat.succ_eq_add_one, show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]; linarith
  have h1 := Nat.mul_lt_mul_of_pos_left
    (lt_of_lt_of_le h2q (Nat.pow_le_pow_left hy (q - 1))) (by omega : 0 < y)
  rw [← pow_succ', Nat.sub_add_cancel (by omega)] at h1
  exact (Nat.lt_div_iff_mul_lt' (by simpa [one_pow] using hq_odd.nat_add_dvd_pow_add_pow y 1)
    q).mpr (by nlinarith)

private theorem coprime_mul_not_dvd_pow {A R y p q : ℕ}
    (hp : p.Prime) (hq : Odd q) (hA : 1 < A) (hR : 1 < R) (hgcd : Nat.gcd A R ∣ p)
    (hndvd : ¬ p ∣ y) (hmul : A * R = y ^ q) :
    ∃ a u : ℕ, 1 < a ∧ 1 < u ∧ a.Coprime u ∧ ¬ p ∣ a ∧ ¬ p ∣ u ∧
      A = a ^ q ∧ R = u ^ q ∧ y = a * u := by
  have hcop : A.Coprime R := ((Nat.dvd_prime hp).mp hgcd).resolve_right fun hp_eq ↦
    hndvd (hp.dvd_of_dvd_pow (hmul ▸ dvd_mul_of_dvd_left (hp_eq ▸ Nat.gcd_dvd_left A R) R))
  obtain ⟨a, u, ha, hu, hy⟩ := exists_pow_of_coprime_mul_eq_pow hq hcop hmul
  have hlt1 : ∀ {n : ℕ}, 1 < n ^ q → 1 < n := fun {n} hn ↦ by
    by_contra hle; have := Nat.pow_le_pow_left (by omega : n ≤ 1) q; simp at this; omega
  exact ⟨a, u, hlt1 (ha ▸ hA), hlt1 (hu ▸ hR),
    (Nat.coprime_pow_left_iff hq.pos _ _).mp
      ((Nat.coprime_pow_right_iff hq.pos _ _).mp (ha ▸ hu ▸ hcop)),
    fun hd ↦ hndvd (hy ▸ dvd_mul_of_dvd_left hd u),
    fun hd ↦ hndvd (hy ▸ dvd_mul_of_dvd_right hd a), ha, hu, hy⟩

private theorem coprime_mul_exact_prime_pow {A R y p q : ℕ}
    (hp : p.Prime) (hq : Odd q) (hA : 1 < A) (hpR : p ∣ R) (hnp2R : ¬ p ^ 2 ∣ R)
    (hgcd : Nat.gcd A R ∣ p) (hRgt : p < R) (hmul : A * R = y ^ q) :
    ∃ a u : ℕ, 0 < a ∧ 1 < u ∧ a.Coprime u ∧ ¬ p ∣ u ∧
      A = p ^ (q - 1) * a ^ q ∧ R = p * u ^ q ∧ y = p * a * u := by
  set Q := R / p; have hQeq : R = p * Q := (Nat.mul_div_cancel' hpR).symm
  have hnpQ : ¬ p ∣ Q := fun hd ↦ hnp2R (by rw [hQeq, sq]; exact mul_dvd_mul_left p hd)
  have hcop : (A * p).Coprime Q := Nat.coprime_of_dvd fun r hr hr1 hrQ ↦ by
    rcases hr.dvd_mul.mp hr1 with hrA | hrp
    · exact hnpQ (((Nat.dvd_prime hp).mp (dvd_trans (Nat.dvd_gcd hrA
        (hQeq ▸ dvd_mul_of_dvd_right hrQ p)) hgcd)).resolve_left hr.ne_one ▸ hrQ)
    · exact hnpQ (((Nat.dvd_prime hp).mp hrp).resolve_left hr.ne_one ▸ hrQ)
  obtain ⟨B, u, hB, hQ, hy⟩ :=
    exists_pow_of_coprime_mul_eq_pow hq hcop (by rw [mul_assoc, ← hQeq, hmul])
  obtain ⟨a, rfl⟩ := hp.dvd_of_dvd_pow (hB ▸ dvd_mul_left p A)
  have hA_eq : A = p ^ (q - 1) * a ^ q := Nat.eq_of_mul_eq_mul_right hp.pos <| by
    rw [hB, mul_pow, show p ^ q = p ^ (q - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hq.pos]]
    ring
  have ha0 : 0 < a := by
    by_contra ha; rw [show a = 0 by omega, zero_pow hq.pos.ne', mul_zero] at hA_eq; omega
  have hu1 : 1 < u := by
    have : 1 < u ^ q := (Nat.mul_lt_mul_left hp.pos).mp (by simpa [hQeq, hQ] using hRgt)
    by_contra hle; have := Nat.pow_le_pow_left (by omega : u ≤ 1) q; simp at this; omega
  have hcop_pau : (p * a).Coprime u := (Nat.coprime_pow_left_iff hq.pos _ _).mp
    ((Nat.coprime_pow_right_iff hq.pos _ _).mp (hB ▸ hQ ▸ hcop))
  exact ⟨a, u, ha0, hu1, hcop_pau.coprime_mul_left, fun hd ↦ hp.not_dvd_one
    (hcop_pau.coprime_mul_right.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hd),
    hA_eq, by rw [hQeq, hQ], hy⟩

/-- Exact factorization of `x ^ p - 1 = y ^ q` when `¬ p ∣ y`. -/
theorem factor_pow_sub_one_of_not_dvd {x y p q : ℕ}
    (h : IsPositiveCatalanPrimeSol x y p q) (hndvd : ¬ p ∣ y) :
    ∃ a u : ℕ, 1 < a ∧ 1 < u ∧ a.Coprime u ∧ ¬ p ∣ a ∧ ¬ p ∣ u ∧
      x - 1 = a ^ q ∧ (x ^ p - 1) / (x - 1) = u ^ q ∧ y = a * u := by
  have ⟨hx3, _⟩ := h.three_le_x_and_three_le_y; rcases h with ⟨hp, hq, _, hq2, _, _, heq⟩
  exact coprime_mul_not_dvd_pow hp (hq.odd_of_ne_two hq2) (by omega)
    (Nat.one_lt_pow_sub_one_div (by omega) hp.one_lt) (gcd_sub_one_pow_sub_one_div_dvd (by omega))
    hndvd (by rw [Nat.mul_pow_sub_one_div (by omega)]; omega)

/-- Exact factorization of `x ^ p - 1 = y ^ q` when `p ∣ y`. -/
theorem factor_pow_sub_one_of_dvd {x y p q : ℕ}
    (h : IsPositiveCatalanPrimeSol x y p q) (hdvd : p ∣ y) :
    p ∣ x - 1 ∧ ∃ a u : ℕ, 0 < a ∧ 1 < u ∧ a.Coprime u ∧ ¬ p ∣ u ∧
      x - 1 = p ^ (q - 1) * a ^ q ∧ (x ^ p - 1) / (x - 1) = p * u ^ q ∧ y = p * a * u := by
  have ⟨hx3, _⟩ := h.three_le_x_and_three_le_y; rcases h with ⟨hp, hq, hp2, hq2, _, _, heq⟩
  have hsub : x ^ p - 1 = y ^ q := by omega
  have hpx1 := prime_dvd_sub_one_of_dvd_pow_sub_one hp (by omega) (hsub ▸ dvd_pow hdvd hq.ne_zero)
  have ⟨hpQ, hnp2Q⟩ := Nat.exactDvd_pow_sub_one_div_of_modEq_one (by omega) hp
    (hp.odd_of_ne_two hp2) ((Nat.modEq_iff_dvd' (by omega)).mpr hpx1).symm
  exact ⟨hpx1, coprime_mul_exact_prime_pow hp (hq.odd_of_ne_two hq2) (by omega) hpQ hnp2Q
    (gcd_sub_one_pow_sub_one_div_dvd (by omega)) (Nat.lt_pow_sub_one_div (by omega) hp.one_lt)
    (by rw [Nat.mul_pow_sub_one_div (by omega), hsub])⟩

/-- Exact factorization of `y ^ q + 1 = x ^ p` when `¬ q ∣ x`. -/
theorem factor_pow_add_one_of_not_dvd {x y p q : ℕ}
    (h : IsPositiveCatalanPrimeSol x y p q) (hndvd : ¬ q ∣ x) :
    ∃ b v : ℕ, 1 < b ∧ 1 < v ∧ b.Coprime v ∧ ¬ q ∣ b ∧ ¬ q ∣ v ∧
      y + 1 = b ^ p ∧ (y ^ q + 1) / (y + 1) = v ^ p ∧ x = b * v := by
  have ⟨_, hy3⟩ := h.three_le_x_and_three_le_y; rcases h with ⟨hp, hq, hp2, hq2, _, _, heq⟩
  have hq_odd := hq.odd_of_ne_two hq2; have hq3 : 3 ≤ q := by have := hq.two_le; omega
  exact coprime_mul_not_dvd_pow hq (hp.odd_of_ne_two hp2) (by omega)
    (lt_trans hq.one_lt (lt_pow_add_one_div hy3 hq3 hq_odd))
    (gcd_add_one_pow_add_one_div_dvd y hq_odd) hndvd (by rw [mul_pow_add_one_div y hq_odd, heq])

/-- Exact factorization of `y ^ q + 1 = x ^ p` when `q ∣ x`. -/
theorem factor_pow_add_one_of_dvd {x y p q : ℕ}
    (h : IsPositiveCatalanPrimeSol x y p q) (hdvd : q ∣ x) :
    q ∣ y + 1 ∧ ∃ b v : ℕ, 0 < b ∧ 1 < v ∧ b.Coprime v ∧ ¬ q ∣ v ∧
      y + 1 = q ^ (p - 1) * b ^ p ∧ (y ^ q + 1) / (y + 1) = q * v ^ p ∧ x = q * b * v := by
  have ⟨_, hy3⟩ := h.three_le_x_and_three_le_y; rcases h with ⟨hp, hq, hp2, hq2, _, _, heq⟩
  have hq_odd := hq.odd_of_ne_two hq2; have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hqy1 := prime_dvd_add_one_of_dvd_pow_add_one hq (heq ▸ dvd_pow hdvd hp.ne_zero)
  set R := (y ^ q + 1) / (y + 1); have hRgt := lt_pow_add_one_div hy3 hq3 hq_odd
  have hordR : ordProj[q] R = q := by
    have hlte := Nat.ordProj_pow_add_one_of_dvd_add_one hq hqy1 hq_odd
    rw [← mul_pow_add_one_div y hq_odd,
      show ordProj[q] ((y + 1) * R) = ordProj[q] (y + 1) * ordProj[q] R by
        simp [Nat.factorization_mul (by omega : y + 1 ≠ 0) (by omega : R ≠ 0), pow_add],
      Nat.ordProj_self hq, mul_comm q] at hlte
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (Nat.ordProj_ne_zero (y + 1) q)) hlte
  have hnq2R : ¬ q ^ 2 ∣ R := fun hd2 ↦ by
    have hle := Nat.ordProj_le_ordProj_of_dvd (by omega) hd2 q
    rw [Nat.ordProj_pow, Nat.ordProj_self hq, hordR] at hle; nlinarith
  exact ⟨hqy1, coprime_mul_exact_prime_pow hq (hp.odd_of_ne_two hp2) (by omega)
    (hordR ▸ Nat.ordProj_dvd R q) hnq2R (gcd_add_one_pow_add_one_div_dvd y hq_odd) hRgt
    (by rw [mul_pow_add_one_div y hq_odd, heq])⟩

/-- Signed-integer factorization of `x ^ p - 1 = y ^ q` when `(p : ℤ) ∣ y`. -/
theorem factor_int_pow_sub_one_of_dvd {x y : ℤ} {p q : ℕ}
    (h : IsCatalanPrimeSol x y p q) (hdvd : (p : ℤ) ∣ y) :
    (p : ℤ) ∣ x - 1 ∧ ∃ a u : ℤ, a ≠ 0 ∧ 1 < u ∧ IsCoprime a u ∧ ¬ (p : ℤ) ∣ u ∧
      x - 1 = (p : ℤ) ^ (q - 1) * a ^ q ∧
      x ^ p - 1 = (x - 1) * ((p : ℤ) * u ^ q) ∧ y = (p : ℤ) * a * u := by
  have ⟨_, hq, _, hq2, _, _, heq⟩ := h
  have hpq_s : (p : ℤ) ^ q = (p : ℤ) ^ (q - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hq.pos]
  have hp_pow : (p : ℤ) ∣ (p : ℤ) ^ (q - 1) := dvd_pow_self (p : ℤ) (by have := hq.two_le; omega)
  rcases h.exists_positive with ⟨hx, hy⟩ | ⟨hy, hx, hsym⟩
  · have hxc := Int.toNat_of_nonneg hx.le; have hyc := Int.toNat_of_nonneg hy.le
    obtain ⟨_, a, u, ha0, hu1, hcop, hpu, hx1, _, hy_eq⟩ := factor_pow_sub_one_of_dvd
      (toPositive h hx hy) (by exact_mod_cast (hyc.symm ▸ hdvd : (p : ℤ) ∣ (y.toNat : ℤ)))
    have hx1_z : x - 1 = (p : ℤ) ^ (q - 1) * (a : ℤ) ^ q := by
      have : ((x.toNat - 1 : ℕ) : ℤ) = (p : ℤ) ^ (q - 1) * (a : ℤ) ^ q := by exact_mod_cast hx1
      rwa [Nat.cast_sub (Int.pos_iff_toNat_pos.mp hx), hxc, Nat.cast_one] at this
    have hy_z : y = (p : ℤ) * a * u := hyc ▸ (by exact_mod_cast hy_eq : (y.toNat : ℤ) = p * a * u)
    exact ⟨hx1_z ▸ dvd_mul_of_dvd_left hp_pow _, a, u, Int.ofNat_ne_zero.mpr ha0.ne',
      by exact_mod_cast hu1, Nat.isCoprime_iff_coprime.mpr hcop,
      fun hd ↦ hpu (by exact_mod_cast hd), hx1_z,
      by rw [show x ^ p - 1 = y ^ q by omega, hy_z, hx1_z, mul_pow, mul_pow, hpq_s]; ring, hy_z⟩
  · have hxc := Int.toNat_of_nonneg hy.le; have hyc := Int.toNat_of_nonneg hx.le
    obtain ⟨_, b, v, hb0, hv1, hcop, hpv, hy1, _, hx_eq⟩ := factor_pow_add_one_of_dvd
      (toPositive hsym hy hx)
      (by exact_mod_cast (hxc.symm ▸ dvd_neg.mpr hdvd : (p : ℤ) ∣ ((-y).toNat : ℤ)))
    have hx1_z : x - 1 = (p : ℤ) ^ (q - 1) * (-(b : ℤ)) ^ q := by
      have h1 : ((-x).toNat : ℤ) + 1 = (p : ℤ) ^ (q - 1) * b ^ q := by exact_mod_cast hy1
      rw [hyc] at h1; rw [(hq.odd_of_ne_two hq2).neg_pow]; linarith
    have hy_z : y = (p : ℤ) * (-(b : ℤ)) * v := by
      have h1 : ((-y).toNat : ℤ) = (p : ℤ) * b * v := by exact_mod_cast hx_eq
      rw [hxc] at h1; linarith
    exact ⟨hx1_z ▸ dvd_mul_of_dvd_left hp_pow _, -(b : ℤ), v,
      neg_ne_zero.mpr (Int.ofNat_ne_zero.mpr hb0.ne'), by exact_mod_cast hv1,
      (Nat.isCoprime_iff_coprime.mpr hcop).neg_left, fun hd ↦ hpv (by exact_mod_cast hd), hx1_z,
      by rw [show x ^ p - 1 = y ^ q by omega, hy_z, hx1_z, mul_pow, mul_pow, hpq_s]; ring, hy_z⟩

/-- Signed-integer factorization of `y ^ q + 1 = x ^ p` when `(q : ℤ) ∣ x`. -/
theorem factor_int_pow_add_one_of_dvd {x y : ℤ} {p q : ℕ}
    (h : IsCatalanPrimeSol x y p q) (hdvd : (q : ℤ) ∣ x) :
    (q : ℤ) ∣ y + 1 ∧ ∃ b v : ℤ, b ≠ 0 ∧ 1 < v ∧ IsCoprime b v ∧ ¬ (q : ℤ) ∣ v ∧
      y + 1 = (q : ℤ) ^ (p - 1) * b ^ p ∧
      y ^ q + 1 = (y + 1) * ((q : ℤ) * v ^ p) ∧ x = (q : ℤ) * b * v := by
  have ⟨hp, hq, hp2, hq2, _, _, _⟩ := h
  obtain ⟨hqy1, a, u, ha0, hu1, hcop, hqu, hy1, hmul, hx_eq⟩ :=
    factor_int_pow_sub_one_of_dvd h.symm (dvd_neg.mpr hdvd)
  refine ⟨dvd_neg.mp ((show -(y + 1) = -y - 1 from by ring) ▸ hqy1), -a, u, neg_ne_zero.mpr ha0,
    hu1, hcop.neg_left, hqu, ?_, ?_, by linarith⟩
  · rw [(hp.odd_of_ne_two hp2).neg_pow]; linarith
  · rw [(hq.odd_of_ne_two hq2).neg_pow] at hmul; linarith

/-! ### Cassels's Divisibility Theorems -/

/-- Cassels's divisibility for the smaller exponent (`p < q`): `p ∣ y`. -/
theorem cassels_dvd_y_of_lt {x y p q : ℕ}
    (h : IsPositiveCatalanPrimeSol x y p q) (hpq : p < q) : p ∣ y := by
  by_contra hndvd
  obtain ⟨a, _, ha1, _, _, _, _, hx1, _, _⟩ := factor_pow_sub_one_of_not_dvd h hndvd
  rcases h with ⟨hp, hq, _, _, _, _, heq⟩; have hx_eq : x = a ^ q + 1 := by omega
  have hlow : (a ^ p) ^ q < y ^ q := by
    have := pow_add_one_lt_succ_pow (Nat.one_le_pow q a (by omega)) hp.two_le
    have : (a ^ p) ^ q = (a ^ q) ^ p := by rw [← pow_mul, ← pow_mul, mul_comm]
    rw [hx_eq] at heq; omega
  have hhigh : y ^ q < (a ^ p + 1) ^ q := by
    have h1 := one_lt_pow₀ ha1 (by omega : q - p ≠ 0)
    have h2 : a ^ q + 1 < a ^ (q - p) * (a ^ p + 1) := by
      have : a ^ (q - p) * a ^ p = a ^ q := by rw [← pow_add, Nat.sub_add_cancel hpq.le]
      nlinarith
    have h4 : (a ^ q + 1) ^ p < (a ^ p + 1) ^ q :=
      (Nat.pow_lt_pow_left h2 hp.ne_zero).trans_le <| by
        rw [mul_pow, ← pow_mul, mul_comm (q - p) p, pow_mul]
        exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _)).trans_eq
          (by rw [← pow_add, Nat.sub_add_cancel hpq.le])
    rw [hx_eq] at heq; omega
  have := (Nat.pow_lt_pow_iff_left hq.ne_zero).mp hlow
  have := (Nat.pow_lt_pow_iff_left hq.ne_zero).mp hhigh; omega

/-- Cassels's divisibility for the smaller exponent (`q < p`): `q ∣ x`. -/
theorem cassels_dvd_x_of_gt {x y p q : ℕ}
    (h : IsPositiveCatalanPrimeSol x y p q) (hqp : q < p) : q ∣ x := by
  by_contra hndvd
  obtain ⟨b, _, hb1, _, _, _, _, hy1, _, _⟩ := factor_pow_add_one_of_not_dvd h hndvd
  rcases h with ⟨hp, hq, _, _, _, _, heq⟩; have hy_eq : y = b ^ p - 1 := by omega
  have hbp_ge2 : 2 ≤ b ^ p := by
    simpa using (Nat.pow_le_pow_left hb1 1).trans (Nat.pow_le_pow_right (by omega) hp.pos)
  have hlow : (b ^ q - 1) ^ p < x ^ p := by
    have h2 : b ^ (p - q) * (b ^ q - 1) < b ^ p - 1 := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.sub_add_cancel hqp.le]
      exact Nat.sub_lt_sub_left (by omega) (one_lt_pow₀ hb1 (by omega))
    have h4 : (b ^ q - 1) ^ p < (b ^ p - 1) ^ q := by
      calc (b ^ q - 1) ^ p = (b ^ q - 1) ^ (p - q) * (b ^ q - 1) ^ q := by
            rw [← pow_add, Nat.sub_add_cancel hqp.le]
        _ ≤ (b ^ q) ^ (p - q) * (b ^ q - 1) ^ q :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
        _ = (b ^ (p - q) * (b ^ q - 1)) ^ q := by rw [← pow_mul, mul_comm q, pow_mul, ← mul_pow]
        _ < (b ^ p - 1) ^ q := Nat.pow_lt_pow_left h2 hq.ne_zero
    rw [hy_eq] at heq; omega
  have hhigh : x ^ p < (b ^ q) ^ p := by
    have : (b ^ q) ^ p = (b ^ p) ^ q := by rw [← pow_mul, ← pow_mul, mul_comm]
    have hbin := pow_add_one_lt_succ_pow (m := b ^ p - 1) (by omega) hq.two_le
    rw [Nat.sub_add_cancel (by omega)] at hbin; rw [hy_eq] at heq; omega
  have := (Nat.pow_lt_pow_iff_left hp.ne_zero).mp hlow
  have := (Nat.pow_lt_pow_iff_left hp.ne_zero).mp hhigh; omega

/-- For every signed-integer Catalan solution, the smaller prime divides the opposite base. -/
theorem cassels_min_prime_dvd {x y : ℤ} {p q : ℕ} (h : IsCatalanPrimeSol x y p q) :
    (p < q ∧ (p : ℤ) ∣ y) ∨ (q < p ∧ (q : ℤ) ∣ x) := by
  rcases lt_or_gt_of_ne h.ne_exp with hpq | hqp
  · refine Or.inl ⟨hpq, ?_⟩
    rcases h.exists_positive with ⟨hx, hy⟩ | ⟨hy, hx, hsym⟩
    · rw [← Int.toNat_of_nonneg hy.le]; exact_mod_cast cassels_dvd_y_of_lt (toPositive h hx hy) hpq
    · exact dvd_neg.mp (Int.toNat_of_nonneg hy.le ▸
        (by exact_mod_cast cassels_dvd_x_of_gt (toPositive hsym hy hx) hpq))
  · refine Or.inr ⟨hqp, ?_⟩
    rcases h.exists_positive with ⟨hx, hy⟩ | ⟨hy, hx, hsym⟩
    · rw [← Int.toNat_of_nonneg hx.le]; exact_mod_cast cassels_dvd_x_of_gt (toPositive h hx hy) hqp
    · exact dvd_neg.mp (Int.toNat_of_nonneg hx.le ▸
        (by exact_mod_cast cassels_dvd_y_of_lt (toPositive hsym hy hx) hqp))

/-- Cassels's sandwich constraints when `p < q` and `¬ q ∣ x`. -/
theorem cassels_sandwich_of_lt_not_dvd {x y p q : ℕ}
    (h : IsPositiveCatalanPrimeSol x y p q) (hpq : p < q) (hndvd : ¬ q ∣ x) :
    ∃ a b : ℕ, 0 < a ∧ 1 < b ∧ x - 1 = p ^ (q - 1) * a ^ q ∧ y + 1 = b ^ p ∧
      p ∣ b - 1 ∧ p ∣ a ∧ p ^ 2 ∣ y ∧ b < p * a ∧ p ^ (q - 1) * a ^ q < b ^ q := by
  obtain ⟨_, a, u, ha0, _, _, hpu, hx1, _, hy_pau⟩ :=
    factor_pow_sub_one_of_dvd h (cassels_dvd_y_of_lt h hpq)
  obtain ⟨b, _, hb1, _, _, _, _, hy1, _, _⟩ := factor_pow_add_one_of_not_dvd h hndvd
  rcases h with ⟨hp, hq, hp2, _, _, _, heq⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hby : b ^ p - 1 = y := by omega
  have hpb1 : p ∣ b - 1 := prime_dvd_sub_one_of_dvd_pow_sub_one hp (by omega)
    (by rw [hby, hy_pau]; exact dvd_mul_of_dvd_left (dvd_mul_right p a) u)
  have hp2y : p ^ 2 ∣ y := by
    have hlte := Nat.ordProj_pow_sub_one_of_lteModulus_dvd_sub_one (t := b) hp (by omega) hp.pos
      (by rwa [Nat.lteModulus_of_ne_two hp2])
    have hp_ord : p ∣ ordProj[p] (b - 1) :=
      dvd_pow_self p (by have := (hp.dvd_iff_one_le_factorization (by omega)).mp hpb1; omega)
    exact hby ▸ dvd_trans (by rw [hlte, Nat.ordProj_self hp, sq]; exact mul_dvd_mul_left p hp_ord)
      (Nat.ordProj_dvd (b ^ p - 1) p)
  have hpa : p ∣ a := (hp.dvd_mul.mp ((mul_dvd_mul_iff_left hp.ne_zero).mp
    (sq p ▸ (by rw [← mul_assoc, ← hy_pau]; exact hp2y : p ^ 2 ∣ p * (a * u))))).resolve_right hpu
  have hba : b < p * a := by
    have hx_lt : x < p ^ q * a ^ q := by
      have := mul_pos (pow_pos hp.pos (q - 1)) (pow_pos ha0 q)
      have : p * (p ^ (q - 1) * a ^ q) = p ^ q * a ^ q := by
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hq.pos]
      have : x = p ^ (q - 1) * a ^ q + 1 := (by omega); nlinarith
    have hyq_lt : y ^ q < ((p * a) ^ p) ^ q :=
      (by omega : y ^ q < x ^ p).trans ((Nat.pow_lt_pow_left hx_lt hp.ne_zero).trans_eq
        (by rw [← mul_pow, ← pow_mul, mul_comm q p, pow_mul]))
    have hb_le : b ≤ p * a := (Nat.pow_le_pow_iff_left hp.ne_zero).mp
      (by have := (Nat.pow_lt_pow_iff_left hq.ne_zero).mp hyq_lt; omega)
    have hb_ne : b ≠ p * a := fun hEq ↦ hp.not_dvd_one <| by
      rw [show (1 : ℕ) = b - (b - 1) by omega]; exact Nat.dvd_sub (hEq ▸ dvd_mul_right p a) hpb1
    omega
  have hlow : p ^ (q - 1) * a ^ q < b ^ q := by
    have hbp_ge2 : 2 ≤ b ^ p := by
      simpa using (Nat.pow_le_pow_left hb1 1).trans (Nat.pow_le_pow_right (by omega) hp.pos)
    have hbin := pow_add_one_lt_succ_pow (m := b ^ p - 1) (by omega) hq.two_le
    rw [Nat.sub_add_cancel (by omega)] at hbin; rw [← hby] at heq
    have : (b ^ q) ^ p = (b ^ p) ^ q := by rw [← pow_mul, ← pow_mul, mul_comm]
    have := (Nat.pow_lt_pow_iff_left hp.ne_zero).mp (by omega : x ^ p < (b ^ q) ^ p); omega
  exact ⟨a, b, ha0, hb1, hx1, hy1, hpb1, hpa, hp2y, hba, hlow⟩

private theorem one_sub_pow_le_quad {t : ℚ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ) :
    (1 - t) ^ n ≤ 1 - (n : ℚ) * t + (n : ℚ) * ((n : ℚ) - 1) / 2 * t ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hmul := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 - t); rw [← pow_succ'] at hmul
    have hk : 0 ≤ (k : ℚ) * ((k : ℚ) - 1) := by
      cases k with | zero => simp | succ m => push_cast; nlinarith [Nat.cast_nonneg (α := ℚ) m]
    have : 0 ≤ (k : ℚ) * ((k : ℚ) - 1) / 2 * t ^ 3 := by positivity
    push_cast; linarith

private theorem one_sub_pow_ge_cubic {t : ℚ} (ht1 : t ≤ 1) (n : ℕ) :
    1 - (n : ℚ) * t + (n : ℚ) * ((n : ℚ) - 1) / 2 * t ^ 2 -
      (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) / 6 * t ^ 3 ≤ (1 - t) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hmul := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 - t); rw [← pow_succ'] at hmul
    have hk : 0 ≤ (k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) := by
      match k with
      | 0 | 1 => simp
      | r + 2 =>
        have : (0 : ℚ) ≤ r := Nat.cast_nonneg r; push_cast
        rw [show (r : ℚ) + 2 - 2 = r by ring, show (r : ℚ) + 2 - 1 = r + 1 by ring]; positivity
    have : 0 ≤ (k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) / 6 * t ^ 4 := by positivity
    push_cast; linarith

private theorem rat_low_lt_two_mul {p q : ℕ} {t : ℚ} (hp : 3 ≤ p) (hqp2 : p + 2 ≤ q)
    (h2p : q < 2 * p) (ht0 : 0 < t) (ht_sm : t < 1 / 216) (hp3t : (p : ℚ) ^ 3 * t < 1 / 8) :
    (1 - (q : ℚ) / p * t) ^ p < (1 - t) ^ q + t ^ q := by
  have hpq : (3 : ℚ) ≤ p := by exact_mod_cast hp
  have hqq_ge : (p : ℚ) + 2 ≤ q := by exact_mod_cast hqp2
  have hqq_lt : (q : ℚ) < 2 * p := by exact_mod_cast h2p
  have hU := one_sub_pow_le_quad (by positivity : 0 ≤ (q : ℚ) / p * t)
    (by have : (q : ℚ) / p < 2 := (div_lt_iff₀ (by linarith)).mpr hqq_lt; nlinarith) p
  have hL := one_sub_pow_ge_cubic (by linarith : t ≤ 1) q
  have h1 : (q : ℚ) / p ≤ q * (q - p) / (2 * p) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (by linarith : (2 : ℚ) ≤ q - p) (by linarith : (0 : ℚ) ≤ p)) (by linarith : (0 : ℚ) ≤ q)]
  have h2 : (q : ℚ) * (q - 1) * (q - 2) / 6 * t < (q : ℚ) / p := by
    have : (q : ℚ) * (4 * (p : ℚ) ^ 2) / 6 * t = (q : ℚ) / p * (4 / 6 * ((p : ℚ) ^ 3 * t)) := by
      field_simp
    linarith [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
      (by nlinarith : ((q : ℚ) - 1) * (q - 2) < 4 * p ^ 2) (by linarith : (0 : ℚ) < q))
      (by positivity : 0 < t / 6), mul_lt_mul_of_pos_left
      (by linarith : 4 / 6 * ((p : ℚ) ^ 3 * t) < 1)
      (div_pos (by linarith : (0 : ℚ) < q) (by linarith : (0 : ℚ) < p))]
  have := mul_pos (by linarith : 0 < (q : ℚ) * (q - p) / (2 * p) -
    q * (q - 1) * (q - 2) / 6 * t) (sq_pos_of_pos ht0); have : 0 < t ^ q := pow_pos ht0 q
  have : (1 - (q : ℚ) * t + q * (q - 1) / 2 * t ^ 2 - q * (q - 1) * (q - 2) / 6 * t ^ 3) -
      (1 - p * ((q : ℚ) / p * t) + p * (p - 1) / 2 * ((q : ℚ) / p * t) ^ 2) =
      ((q : ℚ) * (q - p) / (2 * p) - q * (q - 1) * (q - 2) / 6 * t) * t ^ 2 := by field_simp; ring
  linarith

private theorem rat_high_lt_two_mul {p q : ℕ} {t ε : ℚ} (hp : 3 ≤ p) (hpq : p < q)
    (h2p : q < 2 * p) (ht0 : 0 < t) (ht_sm : t < 1 / 216) (hε0 : 0 < ε) (hεt : ε < t)
    (hp3t : (p : ℚ) ^ 3 * t < 1 / 8) (hpe : 2 * (p : ℚ) * t ^ 2 < p * ε) :
    (1 - t) ^ q + t ^ q < (1 - ((q : ℚ) / p * t - ε)) ^ p := by
  have hp3 : (3 : ℚ) ≤ p := by exact_mod_cast hp
  have hq_gt : (p : ℚ) < q := by exact_mod_cast hpq
  have hq_lt : (q : ℚ) < 2 * p := by exact_mod_cast h2p
  set s : ℚ := (q : ℚ) / p * t - ε
  have hp2t : (p : ℚ) ^ 2 * t < 1 / 24 := by nlinarith
  have hqt : (q : ℚ) * t < 1 / 12 := by nlinarith
  have hs0 : 0 < s := by
    have := (one_lt_div (by linarith : (0 : ℚ) < p)).mpr hq_gt; dsimp only [s]; nlinarith
  have hs_2t : s < 2 * t := by
    have := (div_lt_iff₀ (by linarith : (0 : ℚ) < p)).mpr hq_lt; dsimp only [s]; nlinarith
  have hU := one_sub_pow_le_quad ht0.le (by linarith) q
  have hL := one_sub_pow_ge_cubic (by linarith : s ≤ 1) p
  have hps : (p : ℚ) * s = q * t - p * ε := by dsimp only [s]; field_simp
  have hquad : (p : ℚ) * (p - 1) / 2 * ((q / p) ^ 2 * t ^ 2 - 2 * (q / p) * t * ε) ≤
      (p : ℚ) * (p - 1) / 2 * s ^ 2 :=
    mul_le_mul_of_nonneg_left (by dsimp only [s]; nlinarith [sq_nonneg ε]) (by nlinarith)
  have hdiff : (q : ℚ) * (q - 1) / 2 * t ^ 2 -
      (p : ℚ) * (p - 1) / 2 * ((q / p) ^ 2 * t ^ 2 - 2 * (q / p) * t * ε) =
      (q : ℚ) * (q - p) / (2 * p) * t ^ 2 + (p - 1) * q * t * ε := by field_simp; ring
  have ht1' : (q : ℚ) * (q - p) / (2 * p) * t ^ 2 < 1 / 2 * (p * ε) := by
    linarith [mul_lt_mul_of_pos_right
      (by rw [div_lt_iff₀ (by linarith)]; nlinarith : (q : ℚ) * (q - p) / (2 * p) < p)
      (sq_pos_of_pos ht0)]
  have ht2' : ((p : ℚ) - 1) * q * t * ε < 1 / 12 * (p * ε) := by
    linarith [mul_lt_mul_of_pos_right (by nlinarith : ((p : ℚ) - 1) * (q * t) < p * (1 / 12)) hε0]
  have ht3' : (p : ℚ) * (p - 1) * (p - 2) / 6 * s ^ 3 < 1 / 36 * (p * ε) := by
    have hs3 : s ^ 3 < 8 * t ^ 3 := by
      linarith [pow_lt_pow_left₀ hs_2t hs0.le (by norm_num : 3 ≠ 0)]
    have hc_pos : (0 : ℚ) < (p : ℚ) * (p - 1) * (p - 2) / 6 :=
      div_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by norm_num)
    have hc_le : (p : ℚ) * (p - 1) * (p - 2) / 6 ≤ (p : ℚ) ^ 3 / 6 := by
      linarith [mul_nonneg (by linarith : (0 : ℚ) ≤ p) (by linarith : (0 : ℚ) ≤ 3 * p - 2)]
    have h1 := (mul_lt_mul_of_pos_left hs3 hc_pos).trans_le
      (mul_le_mul_of_nonneg_right hc_le (by positivity))
    have : (p : ℚ) ^ 3 / 6 * (8 * t ^ 3) = 4 / 3 * ((p : ℚ) ^ 2 * t) * ((p : ℚ) * t ^ 2) := by ring
    linarith [mul_lt_mul_of_pos_right (by linarith : 4 / 3 * ((p : ℚ) ^ 2 * t) < 4 / 3 * (1 / 24))
      (by positivity : 0 < (p : ℚ) * t ^ 2)]
  have ht4' : t ^ q < 1 / 6 * (p * ε) := by
    have := pow_le_pow_of_le_one ht0.le (by linarith : t ≤ 1) (by omega : 2 ≤ q)
    linarith [mul_le_mul_of_nonneg_right hp3 (sq_nonneg t)]
  have : 0 < (p : ℚ) * ε := mul_pos (by linarith) hε0; linarith

/-- Cassels's divisibility for the larger exponent in the range `p < q < 2 * p`: `q ∣ x`. -/
theorem cassels_dvd_x_of_lt_two_mul {x y p q : ℕ}
    (h : IsPositiveCatalanPrimeSol x y p q) (hpq : p < q) (h2p : q < 2 * p) : q ∣ x := by
  by_contra hndvd
  obtain ⟨a, b, ha0, hb1, _, hy1, _, hpa, _, _, hlow⟩ := cassels_sandwich_of_lt_not_dvd h hpq hndvd
  rcases h with ⟨hp, hq, hp2, hq2, _, _, heq⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hqp2 : p + 2 ≤ q := by
    rcases hp.odd_of_ne_two hp2 with ⟨_, rfl⟩; rcases hq.odd_of_ne_two hq2 with ⟨_, rfl⟩; omega
  have h2q : 2 ^ q < p ^ (q - 1) := lt_of_lt_of_le
    ((show ∀ m, 5 ≤ m → 2 ^ m < 3 ^ (m - 1) from fun m hm ↦ by
      induction hm with | refl => norm_num | @step k hk ih =>
        have : 5 ≤ k := hk
        rw [Nat.succ_eq_add_one, show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ, pow_succ]; omega)
      q (by omega)) (Nat.pow_le_pow_left hp3 (q - 1))
  have hb_gt_2p : 2 * p < b := (Nat.pow_lt_pow_iff_left hq.ne_zero).mp <|
    ((show (2 * p) ^ q < p ^ (q - 1) * p ^ q by
      rw [mul_pow]; exact Nat.mul_lt_mul_of_pos_right h2q (pow_pos hp.pos q)).trans_le
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_dvd ha0 hpa) q))).trans hlow
  have hbp_ge : 8 * p ^ 3 < b ^ p := lt_of_le_of_lt (show 8 * p ^ 3 ≤ (2 * p) ^ p by
      rw [mul_pow]; exact Nat.mul_le_mul
        ((by norm_num : 8 = 2 ^ 3) ▸ Nat.pow_le_pow_right (by omega) hp3)
        (Nat.pow_le_pow_right hp.pos hp3)) (Nat.pow_lt_pow_left hb_gt_2p hp.ne_zero)
  set M : ℕ := p * b ^ q - q * b ^ (q - p)
  have hM_sub : q * b ^ (q - p) < p * b ^ q := (Nat.mul_lt_mul_of_pos_right
    (by nlinarith : q < p * b ^ p) (pow_pos (by omega) _)).trans_eq
    (by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hpq.le])
  set t : ℚ := (b : ℚ)⁻¹ ^ p; set ε : ℚ := (p : ℚ)⁻¹ * (b : ℚ)⁻¹ ^ q
  have hbp_pos : (0 : ℚ) < (b : ℚ) ^ p := by positivity
  have hpq_pos : (0 : ℚ) < p := Nat.cast_pos.mpr hp.pos
  have hbq_pos : (0 : ℚ) < b := Nat.cast_pos.mpr (by omega)
  have ht0 : 0 < t := (by positivity); have hε0 : 0 < ε := by positivity
  have hp3t : (p : ℚ) ^ 3 * t < 1 / 8 := by
    have : 8 * (p : ℚ) ^ 3 < (b : ℚ) ^ p := by exact_mod_cast hbp_ge
    rw [show t = ((b : ℚ) ^ p)⁻¹ from inv_pow _ p, ← div_eq_mul_inv,
      div_lt_div_iff₀ hbp_pos (by norm_num : (0 : ℚ) < 8)]; linarith
  have ht_sm : t < 1 / 216 := by
    have : (27 : ℚ) ≤ (p : ℚ) ^ 3 := by exact_mod_cast Nat.pow_le_pow_left hp3 3
    nlinarith
  have hεt : ε < t := by
    have := pow_lt_pow_right_of_lt_one₀ (inv_pos.mpr hbq_pos)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hb1)) hpq
    have : (p : ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    dsimp only [ε, t]; nlinarith [pow_pos (inv_pos.mpr hbq_pos) q]
  have hpe : 2 * (p : ℚ) * t ^ 2 < (p : ℚ) * ε := by
    have hpe_eq : (p : ℚ) * ε = (b : ℚ) ^ (2 * p - q) * t ^ 2 := by
      dsimp only [ε, t]; rw [inv_pow, inv_pow, inv_pow, mul_inv_cancel_left₀ hpq_pos.ne',
        ← pow_mul, mul_comm p 2, show (b : ℚ) ^ (2 * p) = (b : ℚ) ^ (2 * p - q) * (b : ℚ) ^ q by
          rw [← pow_add, Nat.sub_add_cancel h2p.le], mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hbq_pos.ne'), one_mul]
    have : (b : ℚ) ≤ (b : ℚ) ^ (2 * p - q) := by
      simpa using pow_le_pow_right₀ (by exact_mod_cast hb1.le : (1 : ℚ) ≤ b)
        (by omega : 1 ≤ 2 * p - q)
    have : 2 * (p : ℚ) < b := by exact_mod_cast hb_gt_2p
    rw [hpe_eq]; nlinarith [sq_pos_of_pos ht0]
  have hpx_rat : ((p * x : ℕ) : ℚ) ^ p = ((p : ℚ) * (b : ℚ) ^ q) ^ p * ((1 - t) ^ q + t ^ q) := by
    rw [(by exact_mod_cast (by rw [mul_pow, heq, show y = b ^ p - 1 by omega] :
      (p * x) ^ p = p ^ p * ((b ^ p - 1) ^ q + 1)) :
      ((p * x : ℕ) : ℚ) ^ p = ((p ^ p * ((b ^ p - 1) ^ q + 1) : ℕ) : ℚ))]
    push_cast [Nat.cast_sub (Nat.one_le_pow p b (by omega))]
    have h2t : (b : ℚ) ^ p * t = 1 := by dsimp only [t]; rw [inv_pow, mul_inv_cancel₀ hbp_pos.ne']
    have h1t : (b : ℚ) ^ p * (1 - t) = (b : ℚ) ^ p - 1 := by rw [mul_sub, mul_one, h2t]
    conv_rhs => rw [mul_pow, show ((b : ℚ) ^ q) ^ p = ((b : ℚ) ^ p) ^ q by
        rw [← pow_mul, ← pow_mul, mul_comm], mul_assoc, mul_add, ← mul_pow, ← mul_pow, h1t, h2t,
      one_pow]
  have hM_rat : (M : ℚ) = (p : ℚ) * (b : ℚ) ^ q * (1 - (q : ℚ) / p * t) := by
    have hbp : (b : ℚ) ^ q * t = (b : ℚ) ^ (q - p) := by
      dsimp only [t]; conv_lhs => rw [← Nat.sub_add_cancel hpq.le]
      rw [inv_pow, pow_add, mul_assoc, mul_inv_cancel₀ hbp_pos.ne', mul_one]
    dsimp only [M]; rw [Nat.cast_sub hM_sub.le]; push_cast; rw [mul_sub, mul_one,
      show (p : ℚ) * (b : ℚ) ^ q * ((q : ℚ) / p * t) = q * ((b : ℚ) ^ q * t) by field_simp, hbp]
  have hM1_rat : ((M + 1 : ℕ) : ℚ) = (p : ℚ) * (b : ℚ) ^ q * (1 - ((q : ℚ) / p * t - ε)) := by
    have : (p : ℚ) * (b : ℚ) ^ q * ε = 1 := by dsimp only [ε]; rw [inv_pow]; field_simp
    push_cast; rw [hM_rat]; linarith
  have hlt : ∀ {u v : ℕ}, (u : ℚ) ^ p < (v : ℚ) ^ p → u < v := fun h ↦
    (Nat.pow_lt_pow_iff_left hp.ne_zero).mp (by exact_mod_cast h)
  have h1 : M < p * x := hlt <| by
    rw [hM_rat, mul_pow ((p : ℚ) * (b : ℚ) ^ q), hpx_rat]
    exact mul_lt_mul_of_pos_left (rat_low_lt_two_mul hp3 hqp2 h2p ht0 ht_sm hp3t) (by positivity)
  have h2 : p * x < M + 1 := hlt <| by
    rw [hpx_rat, hM1_rat, mul_pow ((p : ℚ) * (b : ℚ) ^ q)]
    exact mul_lt_mul_of_pos_left (rat_high_lt_two_mul hp3 hpq h2p ht0 ht_sm hε0 hεt hp3t hpe)
      (by positivity)
  omega

/-! ### Cassels Lower Bounds and Modular Congruences -/

/-- Cassels's lower bounds and square-divisibility consequences when `p ∣ y` and `q ∣ x`. -/
theorem cassels_lower_bounds {x y p q : ℕ}
    (h : IsPositiveCatalanPrimeSol x y p q) (hpy : p ∣ y) (hqx : q ∣ x) :
    p ^ (q - 1) + 1 ≤ x ∧ q ^ (p - 1) - 1 ≤ y ∧ p ^ 2 ∣ x - 1 ∧ q ^ 2 ∣ y + 1 := by
  obtain ⟨_, a, _, ha0, _, _, _, hx1, _, _⟩ := factor_pow_sub_one_of_dvd h hpy
  obtain ⟨_, b, _, hb0, _, _, _, hy1, _, _⟩ := factor_pow_add_one_of_dvd h hqx
  rcases h with ⟨hp, hq, _, _, _, _, _⟩
  have := Nat.le_mul_of_pos_right (p ^ (q - 1)) (Nat.one_le_pow q a ha0)
  have := Nat.le_mul_of_pos_right (q ^ (p - 1)) (Nat.one_le_pow p b hb0)
  have := hp.two_le; have := hq.two_le
  exact ⟨by omega, by omega, hx1 ▸ dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _,
    hy1 ▸ dvd_mul_of_dvd_left (pow_dvd_pow q (by omega)) _⟩

private theorem sum_range_one_add_pow_modEq_int (d : ℤ) {p : ℕ} (hp : Odd p) (hpd : (p : ℤ) ∣ d) :
    ∑ i ∈ Finset.range p, (1 + d) ^ i ≡ (p : ℤ) [ZMOD (p : ℤ) * d] := by
  have hlin : ∀ i : ℕ, (1 + d) ^ i ≡ 1 + (i : ℤ) * d [ZMOD d ^ 2] := fun i ↦ by
    induction i with | zero => simp [Int.ModEq] | succ k ih =>
      exact (pow_succ (1 + d) k ▸ ih.mul_right (1 + d) :
        (1 + d) ^ (k + 1) ≡ (1 + (k : ℤ) * d) * (1 + d) [ZMOD d ^ 2]).trans
        (Int.modEq_iff_dvd.mpr ⟨-(k : ℤ), by push_cast; ring⟩)
  have hsum1 := int_modEq_sum (s := Finset.range p) fun i _ ↦
    (hlin i).of_dvd (show (p : ℤ) * d ∣ d ^ 2 by rw [sq]; exact mul_dvd_mul_right hpd d)
  rcases hp with ⟨k, rfl⟩
  have htri : ∑ i ∈ Finset.range (2 * k + 1), (i : ℤ) = ((2 * k + 1 : ℕ) : ℤ) * k := by
    have hnat : ∑ i ∈ Finset.range (2 * k + 1), i = (2 * k + 1) * k := by
      have := Finset.sum_range_id_mul_two (2 * k + 1)
      have : (2 * k + 1) * (2 * k + 1 - 1) = (2 * k + 1) * k * 2 := by
        rw [show 2 * k + 1 - 1 = 2 * k by omega]; ring
      omega
    rw [← Nat.cast_sum, hnat, Nat.cast_mul]
  have heval : ∑ i ∈ Finset.range (2 * k + 1), (1 + (i : ℤ) * d) =
      ((2 * k + 1 : ℕ) : ℤ) + (((2 * k + 1 : ℕ) : ℤ) * d) * k := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_mul, htri]; ring
  exact (heval ▸ hsum1).trans (Int.modEq_iff_dvd.mpr ⟨-k, by ring⟩)

private theorem cancel_mul_left_modEq_nat {p m d : ℕ} (hp : 0 < p)
    (h : (p : ℤ) * (m : ℤ) ≡ (p : ℤ) [ZMOD (p : ℤ) * (d : ℤ)]) : m ≡ 1 [MOD d] := by
  refine Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr ?_)
  rw [Int.modEq_iff_dvd, show (p : ℤ) - (p : ℤ) * (m : ℤ) = (p : ℤ) * (1 - (m : ℤ)) by ring] at h
  exact (mul_dvd_mul_iff_left (by positivity : (p : ℤ) ≠ 0)).mp h

/-- Modular congruence on the repunit factor `u ^ q`: `u ^ q ≡ 1 [MOD p ^ (q - 1) * a ^ q]`. -/
theorem cassels_modEq_u_pow_q {x p q a u : ℕ} (hp : Odd p) (hq : 2 ≤ q) (hx : 1 < x)
    (hx1 : x - 1 = p ^ (q - 1) * a ^ q) (hu : p * u ^ q = (x ^ p - 1) / (x - 1)) :
    u ^ q ≡ 1 [MOD p ^ (q - 1) * a ^ q] := by
  set d := p ^ (q - 1) * a ^ q
  have hsum : (p : ℤ) * ((u ^ q : ℕ) : ℤ) = ∑ i ∈ Finset.range p, (1 + (d : ℤ)) ^ i := by
    exact_mod_cast (by rw [hu, ← Nat.geomSum_eq_pow_sub_one_div hx p, show x = 1 + d by omega] :
      p * u ^ q = ∑ i ∈ Finset.range p, (1 + d) ^ i)
  exact cancel_mul_left_modEq_nat hp.pos (hsum ▸ sum_range_one_add_pow_modEq_int (d : ℤ) hp
    (by exact_mod_cast dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) (a ^ q)))

/-- Modular congruence on the alternating-repunit factor `v ^ p`:
`v ^ p ≡ 1 [MOD q ^ (p - 1) * b ^ p]`. -/
theorem cassels_modEq_v_pow_p {y p q b v : ℕ} (hq : Odd q) (hp : 2 ≤ p)
    (hy1 : y + 1 = q ^ (p - 1) * b ^ p) (hv : q * v ^ p = (y ^ q + 1) / (y + 1)) :
    v ^ p ≡ 1 [MOD q ^ (p - 1) * b ^ p] := by
  set d := q ^ (p - 1) * b ^ p
  have hsum : (q : ℤ) * ((v ^ p : ℕ) : ℤ) = ∑ i ∈ Finset.range q, (1 + -(d : ℤ)) ^ i := by
    have hmul : ((y : ℤ) + 1) * ((q : ℤ) * ((v ^ p : ℕ) : ℤ)) = (y : ℤ) ^ q + 1 := by
      exact_mod_cast (by rw [hv, mul_pow_add_one_div y hq] : (y + 1) * (q * v ^ p) = y ^ q + 1)
    have hny : -(y : ℤ) = 1 + -(d : ℤ) := by linarith [(by exact_mod_cast hy1 : (y : ℤ) + 1 = d)]
    simpa [hny] using mul_left_cancel₀ (by omega : ((y : ℤ) + 1) ≠ 0)
      (hmul.trans (alt_geom_sum_int y hq).symm)
  have hmod := hsum ▸ sum_range_one_add_pow_modEq_int (-(d : ℤ)) hq
    (dvd_neg.mpr (by exact_mod_cast dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) (b ^ p)))
  exact cancel_mul_left_modEq_nat hq.pos
    (Int.modEq_iff_dvd.mpr (neg_dvd.mp (by simpa [mul_neg] using Int.modEq_iff_dvd.mp hmod)))

/-! ### Sharpness and Non-Degenerate Witnesses -/

/-- Sharpness of `p ≠ 2`: `3 ^ 2 = 2 ^ 3 + 1` has `2 ∣ 2` and `3 ∣ 3`, yet `3 - 1 = 2` is not
of the form `2 ^ (3 - 1) * a ^ 3`. -/
theorem odd_prime_sharpness_two_three :
    3 ^ 2 = 2 ^ 3 + 1 ∧ Nat.Prime 2 ∧ Nat.Prime 3 ∧ 2 ∣ 2 ∧ 3 ∣ 3 ∧
      ¬ ∃ a : ℕ, 3 - 1 = 2 ^ (3 - 1) * a ^ 3 := by
  refine ⟨by norm_num, Nat.prime_two, Nat.prime_three, dvd_refl 2, dvd_refl 3, ?_⟩
  rintro ⟨_ | a, ha⟩ <;> [norm_num at ha;
    (have := Nat.one_le_pow 3 (a + 1) (by omega); norm_num at ha; nlinarith)]

/-- Non-degenerate witness illustrating `factor_pow_sub_one_of_dvd` and `cassels_modEq_u_pow_q`
at `x = 10, p = 3`. -/
theorem exists_pos_pow_sub_one_factor_witness :
    ∃ x p u : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 < x ∧ p ∣ x - 1 ∧
      p ∣ (x ^ p - 1) / (x - 1) ∧ ¬ p ^ 2 ∣ (x ^ p - 1) / (x - 1) ∧
      (x ^ p - 1) / (x - 1) = p * u ∧ u ≡ 1 [MOD x - 1] :=
  ⟨10, 3, 37, Nat.prime_three, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by decide⟩

end CatalanFoundation
