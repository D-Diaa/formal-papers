module

public import PaperLib.Algebra.DivisionRing.HuaIdentity
public import Mathlib.Algebra.Field.ZMod

import PaperLib.Algebra.DivisionRing.CartanBrauerHua
import PaperLib.Algebra.DivisionRing.KaplanskyCentralPower
import PaperLib.Algebra.DivisionRing.PowerAdditivity
import Mathlib.Tactic.NoncommRing

/-!
# Odd-Characteristic and Non-Characteristic-Two Inversion Identities on Division Rings

This module classifies additive maps $f, g : D \to+ D$ satisfying $f(x) = x^n g(x^{-1})$ ($x \ne 0$)
on noncommutative division rings $D$ with $(2 : D) \ne 0$, eliminating non-Frobenius even exponents
via shifted Hua binomials, symmetric and equal-exponent Frobenius sums via Frobenius additivity and
$p$-th power centrality, and skew sums $n = p^i + p^k$ ($i < k$) via a twisted Brešar dichotomy.

## Main declarations
- `DivisionRing.eq_zero_of_not_pow_add_pow_of_apply_eq_pow_mul_self_inv_of_two_ne_zero`,
  `DivisionRing.eq_zero_of_pow_char_pow_add_lt_of_add_pow_mul_inv_of_two_ne_zero`,
  `DivisionRing.commutator_pow_eq_zero_of_add_pow_eq`, `DivisionRing.ringHomOfSelfMulAndCenter`,
  `DivisionRing.exists_commute_self_mul_of_mul_apply_eq_apply_mul`
- `DivisionRing.eq_zero_of_two_ne_zero_of_add_pow_mul_inv`,
  `DivisionRing.eq_zero_of_two_ne_zero_of_apply_eq_pow_mul_self_inv`,
  `DivisionRing.apply_eq_mul_apply_one_of_two_ne_zero_of_apply_eq_pow_mul_self_inv`,
  `DivisionRing.eq_of_two_ne_zero_of_apply_eq_pow_mul_inv`,
  `DivisionRing.ratFuncZModThreeSkewAddHom`, `DivisionRing.ratFuncZModThreeSkewAddHom_ne_zero`
-/
@[expose] public section
section OddPrimeAndCharNeTwoClassification
open Polynomial
namespace DivisionRing
/-- Modulo a prime $p$, $\binom{p^k q + 1}{p^k + 1} = q$ in $\mathbb{Z}/p\mathbb{Z}$ ($k \ge 1$). -/
lemma choose_pow_mul_succ_cast_zmod (p k q : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    ((p ^ k * q + 1).choose (p ^ k + 1) : ZMod p) = (q : ZMod p) := by
  have hp : p.Prime := Fact.out; have hpk := hp.two_le.trans (Nat.le_self_pow (by omega : k ≠ 0) p)
  rcases eq_or_ne q 0 with rfl | hq0; · simp [Nat.choose_eq_zero_of_lt (by omega : 1 < p ^ k + 1)]
  rw [← coeff_one_add_X_pow (ZMod p) (p ^ k * q + 1) (p ^ k + 1), pow_succ, pow_mul,
    add_pow_char_pow, one_pow, mul_comm _ (1 + X), one_add_mul, coeff_add, coeff_X_mul,
    add_comm 1 (X ^ p ^ k), add_pow]
  simp only [one_pow, mul_one, ← pow_mul, finsetSum_coeff, coeff_mul_natCast, coeff_X_pow]
  have h0 : ∑ x ∈ Finset.range (q + 1),
      (if p ^ k + 1 = p ^ k * x then (1 : ZMod p) else 0) * (q.choose x : ZMod p) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ by
      suffices p ^ k + 1 ≠ p ^ k * r by simp [this]
      intro heq; have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 ↦ by simp [hr0] at heq
      exact absurd (Nat.le_of_dvd one_pos (⟨r - 1, by zify [hr1]; linarith⟩ : p ^ k ∣ 1)) (by omega)
  have h1 : ∑ x ∈ Finset.range (q + 1),
      (if p ^ k = p ^ k * x then (1 : ZMod p) else 0) * (q.choose x : ZMod p) = (q : ZMod p) := by
    rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega)) fun r _ hr1 ↦ ?_]; · simp
    simp [show p ^ k ≠ p ^ k * r from fun heq ↦
      hr1 (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) (by simpa using heq.symm))]
  rw [h0, h1, zero_add]

/-- For any odd prime $p$ and even integer $m \ge 4$ with $p \nmid m$ and $m \ne p^k + 1$ for all
$k \in \mathbb{N}$, there exists an even index $1 \le j < m$ such that $p \nmid \binom{m}{j}$. -/
lemma exists_even_lt_not_dvd_choose {p m : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (heven : Even m)
    (hm4 : 4 ≤ m) (hndvd : ¬ p ∣ m) (hnot : ∀ k : ℕ, m ≠ p ^ k + 1) : ∃ j : ℕ, 1 ≤ j ∧ j < m ∧ Even
    j ∧ ¬ p ∣ m.choose j := by
  have hp : p.Prime := Fact.out; by_cases hdvd1 : p ∣ (m - 1)
  · rcases exists_prime_pow_mul_not_dvd hp (by omega : 1 ≤ m - 1) with ⟨k, q, hq1, hq_ndvd, hmq⟩
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ hq_ndvd (by simpa [hk0, hmq] using hdvd1)
    have hm_eq : m = p ^ k * q + 1 := by omega
    have hq_odd : Odd q := Nat.not_even_iff_odd.mp fun hqe ↦ (Nat.not_odd_iff_even.mpr heven)
      (hm_eq ▸ Even.add_one (hqe.mul_left (p ^ k)))
    have hq3 : 3 ≤ q := by
      have : q ≠ 1 := fun hq_eq ↦ hnot k (by rw [hm_eq, hq_eq, mul_one])
      rcases hq_odd with ⟨r, rfl⟩; omega
    have hp3 : 3 ≤ p ^ k := le_trans (by have := hp.two_le; omega) (Nat.le_self_pow (by omega) p)
    refine ⟨p ^ k + 1, by omega, by nlinarith, (hp.odd_of_ne_two hp2).pow.add_odd odd_one, ?_⟩
    rwa [← ZMod.natCast_eq_zero_iff, hm_eq, choose_pow_mul_succ_cast_zmod p k q hk1,
      ZMod.natCast_eq_zero_iff]
  · refine ⟨2, by decide, by omega, even_two, fun hdvd2 ↦ ?_⟩
    have hmul : 2 * m.choose 2 = m * (m - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (heven.two_dvd.mul_right (m - 1))]
    exact (hp.dvd_mul.mp (hmul ▸ dvd_mul_of_dvd_right hdvd2 2)).elim hndvd hdvd1

variable {D : Type*} [DivisionRing D]
private lemma commute_of_mem_subfield (E : Subfield D) [IsMulCommutative E] {a b : D}
    (ha : a ∈ E) (hb : b ∈ E) : Commute a b :=
  congrArg Subtype.val (isMulCommutative_iff.mp ‹IsMulCommutative E› ⟨a, ha⟩ ⟨b, hb⟩)

private lemma ne_two_of_two_ne_zero (p : ℕ) [CharP D p] (h2 : (2 : D) ≠ 0) : p ≠ 2 := by
  rintro rfl; exact h2 (by simpa using CharP.cast_eq_zero D 2)

private lemma odd_of_two_ne_zero (p : ℕ) [CharP D p] [Fact p.Prime] (h2 : (2 : D) ≠ 0) : Odd p :=
  (Fact.out : p.Prime).odd_of_ne_two (ne_two_of_two_ne_zero p h2)

/-- On $D$ of prime characteristic $p \ne 2$, for $i \in \mathbb{N}$, even $m \ge 1$, and $y \in D$,
$\Phi_{p^i m}(y+1) - \Phi_{p^i m}(y) - 2 = \sum_{j=1}^{m-1} (1+(-1)^j)\binom{m}{j} y^{p^i j}$. -/
lemma shifted_huaPhi_pow_char_pow_mul_eq_sum (p : ℕ) [CharP D p] [Fact p.Prime] (hp2 : p ≠ 2)
    (i : ℕ) {m : ℕ} (heven : Even m) (hm : 1 ≤ m) (y : D) : huaPhi (p ^ i * m) (y + 1) - huaPhi (p ^
    i * m) y - 2 = ∑ j ∈ Finset.range (m + 1), (if j = 0 ∨ j = m then (0 : D) else ((1 : D) + (-1 :
    D) ^ j) * (m.choose j : D)) * (y ^ p ^ i) ^ j := by
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2; let z : D := y ^ p ^ i
  have hexpand : huaPhi (p ^ i * m) (y + 1) - huaPhi (p ^ i * m) y - 2 =
      (z + 1) ^ m + (-z + 1) ^ m - 2 * z ^ m - 2 := by
    rw [huaPhi_apply, huaPhi_apply, (by abel : 1 - (y + 1) = -y),
      show (y + 1) ^ (p ^ i * m) = (z + 1) ^ m by
        rw [pow_mul, add_pow_expChar_pow_of_commute p i (Commute.one_right y), one_pow],
      show (1 - y) ^ (p ^ i * m) = (-z + 1) ^ m by
        rw [pow_mul, sub_eq_add_neg, add_pow_expChar_pow_of_commute p i (Commute.one_left (-y)),
          one_pow, (hodd.pow).neg_pow, add_comm],
      pow_mul (-y), (hodd.pow).neg_pow, heven.neg_pow, pow_mul y]; noncomm_ring
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨m', rfl⟩
  rw [hexpand, (Commute.one_right z).add_pow (m' + 1), (Commute.one_right (-z)).add_pow (m' + 1)]
  have hsplit : ∀ w : D, ∑ k ∈ Finset.range (m' + 1 + 1), w ^ k * 1 ^ (m' + 1 - k) * ((m' +
      1).choose k : D) = 1 + (∑ k ∈ Finset.range m', ((m' + 1).choose (k + 1) : D) * w ^ (k + 1)) +
      w ^ (m' + 1) := fun w ↦ by
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
      mul_one, Finset.sum_range_succ', pow_zero, one_pow, mul_one, Nat.choose_zero_right,
      Nat.cast_one, mul_one, add_comm _ (1 : D)]
    refine congrArg (· + w ^ (m' + 1)) (congrArg (1 + ·) (Finset.sum_congr rfl fun k _ ↦ ?_))
    rw [one_pow, mul_one, (Nat.commute_cast (w ^ (k + 1)) ((m' + 1).choose (k + 1))).eq]
  rw [hsplit z, hsplit (-z), heven.neg_pow, Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [true_or, or_true, ↓reduceIte, zero_mul, add_zero]
  have hrhs : ∑ k ∈ Finset.range m', (if k + 1 = 0 ∨ k + 1 = m' + 1 then (0 : D) else
      ((1 : D) + (-1 : D) ^ (k + 1)) * ((m' + 1).choose (k + 1) : D)) * z ^ (k + 1) =
      ∑ k ∈ Finset.range m', (((m' + 1).choose (k + 1) : D) * z ^ (k + 1) +
        ((m' + 1).choose (k + 1) : D) * (-z) ^ (k + 1)) := Finset.sum_congr rfl fun k hk ↦ by
    have hkm : k + 1 ≠ m' + 1 := by have := Finset.mem_range.mp hk; omega
    simp only [Nat.succ_ne_zero, hkm, or_self, ↓reduceIte]
    rw [neg_eq_neg_one_mul z, (Commute.neg_one_left z).mul_pow (k + 1), ← mul_assoc,
      ← (Nat.commute_cast ((-1 : D) ^ (k + 1)) ((m' + 1).choose (k + 1))).eq, ← add_mul,
      ← one_add_mul]
  dsimp only [z, Nat.succ_eq_add_one] at *
  rw [hrhs, Finset.sum_add_distrib, two_mul, ← one_add_one_eq_two]; abel

/-- On noncommutative $D$ of prime char. $p$ ($2 \ne 0$), for even $n \ge 4$ ($n \ne p^i + p^k$),
$(\Phi_n(y + 1) - \Phi_n(y) - 2) v = 0$ for all $y \ne 0$ commuting with $x$ implies $v = 0$. -/
lemma eq_zero_of_shifted_huaPhi_mul_eq_zero_of_not_pow_add_pow (p : ℕ) [CharP D p] [Fact p.Prime]
    (h2 : (2 : D) ≠ 0) (hD : ¬ IsMulCommutative D) {n : ℕ} (heven : Even n) (hn4 : 4 ≤ n)
    (hnot : ¬ ∃ i k : ℕ, n = p ^ i + p ^ k) {x v : D} (hann : ∀ y : D, Commute x y → y ≠ 0 → (huaPhi
    n (y + 1) - huaPhi n y - 2) * v = 0) : v = 0 := by
  by_contra hv0; have hp : p.Prime := Fact.out; have hp2 : p ≠ 2 := ne_two_of_two_ne_zero p h2
  rcases exists_prime_pow_mul_not_dvd hp (by omega : 1 ≤ n) with ⟨i, m, hm1, hndvd, hnm⟩
  have hm_even : Even m := Nat.not_odd_iff_even.mp fun hmo ↦
    (Nat.not_odd_iff_even.mpr heven) (hnm ▸ (hp.odd_of_ne_two hp2).pow.mul hmo)
  have hm4 : 4 ≤ m := by
    have : m ≠ 2 := fun hm2 ↦ hnot ⟨i, i, by rw [hnm, hm2, mul_two]⟩
    rcases hm_even with ⟨q, rfl⟩; omega
  have hm_not : ∀ k : ℕ, m ≠ p ^ k + 1 := fun k hmk ↦
    hnot ⟨i + k, i, by rw [hnm, hmk, mul_add, mul_one, pow_add]⟩
  rcases exists_even_lt_not_dvd_choose hp2 hm_even hm4 hndvd hm_not with ⟨j, hj1, hjm, hje, hjnd⟩
  rcases exists_commute_forall_pow_ne_one_of_not_isMulCommutative hD x with ⟨t, ht0, hxt, ht_ord⟩
  let s₀ : D := t ^ p ^ i; have hs₀0 : s₀ ≠ 0 := pow_ne_zero (p ^ i) ht0
  have hs₀_ord : ∀ k : ℕ, 1 ≤ k → s₀ ^ k ≠ 1 := fun k hk ↦ by
    dsimp only [s₀]; rw [← pow_mul]; exact ht_ord (p ^ i * k) (Nat.mul_pos (Nat.pow_pos hp.pos) hk)
  let d : ℕ → D := fun r ↦ if r = 0 ∨ r = m then 0 else ((1 : D) + (-1 : D) ^ r) * (m.choose r : D)
  have hd_vanish : ∀ r : ℕ, ∑ l ∈ Finset.range (m + 1), d l * (s₀ ^ r) ^ l = 0 := fun r ↦ by
    have hy := (mul_eq_zero.mp (hann (t ^ r) (hxt.pow_right r) (pow_ne_zero r ht0))).resolve_right
      hv0; rw [hnm, shifted_huaPhi_pow_char_pow_mul_eq_sum p hp2 i hm_even hm1 (t ^ r)] at hy
    have hpow_swap : (t ^ r) ^ p ^ i = s₀ ^ r := by dsimp [s₀]; rw [← pow_mul, ← pow_mul, mul_comm]
    simpa only [d, hpow_swap] using hy
  have hdj := eq_zero_of_sum_mul_pow_eq_zero_of_forall_pow_ne_one hs₀0 hs₀_ord hd_vanish
    (Nat.lt_succ_of_lt hjm)
  simp only [d, Nat.ne_of_gt hj1, hjm.ne, or_self, ↓reduceIte, hje.neg_one_pow,
    one_add_one_eq_two] at hdj
  exact hjnd ((CharP.cast_eq_zero_iff D p (m.choose j)).mp ((mul_eq_zero.mp hdj).resolve_left h2))

/-- On noncommutative $D$ of prime characteristic $p$ ($2 \ne 0$), for even $n \ge 4$ not of the
form $p^i + p^k$, any $f : D \to+ D$ with $f(x) = x^n f(x^{-1})$ ($x \ne 0$) has $f = 0$. -/
theorem eq_zero_of_not_pow_add_pow_of_apply_eq_pow_mul_self_inv_of_two_ne_zero (p : ℕ) [CharP D p]
    [Fact p.Prime] (h2 : (2 : D) ≠ 0) (hD : ¬ IsMulCommutative D) {n : ℕ} (heven : Even n)
    (hn4 : 4 ≤ n) (hnot : ¬ ∃ i k : ℕ, n = p ^ i + p ^ k) {f : D →+ D}
    (hf : ∀ x : D, x ≠ 0 → f x = x ^ n * f x⁻¹) : f = 0 := by
  exact AddMonoidHom.ext fun x ↦ eq_zero_of_shifted_huaPhi_mul_eq_zero_of_not_pow_add_pow p h2
    hD heven hn4 hnot fun y hxy hy0 ↦ shifted_huaPhi_mul_eq_zero_of_even heven (by omega) hf hxy hy0

/-- On noncommutative $D$ of prime characteristic $p$ ($(2 : D) \ne 0$), for even $n \ge 4$ not of
the form $p^i + p^k$, any $h : D \to+ D$ with $h(x) + x^n h(x^{-1}) = 0$ ($x \ne 0$) has $h = 0$. -/
theorem eq_zero_of_not_pow_add_pow_of_add_pow_mul_inv_of_two_ne_zero (p : ℕ) [CharP D p]
    [Fact p.Prime] (h2 : (2 : D) ≠ 0) (hD : ¬ IsMulCommutative D) {n : ℕ} (heven : Even n)
    (hn4 : 4 ≤ n) (hnot : ¬ ∃ i k : ℕ, n = p ^ i + p ^ k) {h : D →+ D}
    (hh : ∀ x : D, x ≠ 0 → h x + x ^ n * h x⁻¹ = 0) : h = 0 := by
  exact AddMonoidHom.ext fun x ↦ eq_zero_of_shifted_huaPhi_mul_eq_zero_of_not_pow_add_pow p h2 hD
    heven hn4 hnot fun y hxy hy0 ↦
      shifted_huaPhi_mul_eq_zero_of_add_pow_mul_inv (by omega) hh hxy hy0 (heven.neg_pow y).symm

/-- On a division ring $D$ of odd prime characteristic $p \ne 2$,
$\Phi_{p^i + p^k}(y) = y^{p^i} + y^{p^k}$ holds for all $i, k \in \mathbb{N}$ and $y \in D$. -/
lemma huaPhi_pow_char_pow_add (p : ℕ) [CharP D p] [Fact p.Prime] (hp2 : p ≠ 2) (i k : ℕ) (y :
    D) : huaPhi (p ^ i + p ^ k) y = y ^ p ^ i + y ^ p ^ k := by
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  rw [huaPhi_apply, pow_add (1 - y), sub_eq_add_neg (1 : D) y, add_pow_expChar_pow_of_commute p i
    (Commute.one_left (-y)), add_pow_expChar_pow_of_commute p k (Commute.one_left (-y)), one_pow,
    one_pow, (hodd.pow).neg_pow, (hodd.pow).neg_pow, pow_add y]; noncomm_ring

/-- On noncommutative $D$ of prime characteristic $p$ ($(2 : D) \ne 0$), for $i \le k$ ($1 \le k$),
any $f : D \to+ D$ satisfying $f(x) = x^{p^i + p^k} f(x^{-1})$ ($x \ne 0$) satisfies $f = 0$. -/
theorem eq_zero_of_pow_char_pow_add_of_apply_eq_pow_mul_self_inv_of_two_ne_zero (p : ℕ) [CharP D p]
    [Fact p.Prime] (h2 : (2 : D) ≠ 0) (hD : ¬ IsMulCommutative D) {i k : ℕ} (hik : i ≤ k)
    (hk : 1 ≤ k) {f : D →+ D}
    (hf : ∀ x : D, x ≠ 0 → f x = x ^ (p ^ i + p ^ k) * f x⁻¹) : f = 0 := by
  have hp2 : p ≠ 2 := ne_two_of_two_ne_zero p h2; have hodd : Odd p := odd_of_two_ne_zero p h2
  have htwo : ∀ y : D, 2 * f y = (y ^ p ^ i + y ^ p ^ k) * f 1 := fun y ↦
    huaPhi_pow_char_pow_add p hp2 i k y ▸ two_mul_apply_eq_huaPhi_mul_apply_one
      (hodd.pow.add_odd hodd.pow) (Nat.add_pos_left (Nat.pow_pos (Fact.out : p.Prime).pos) _) hf y
  have hf1 : f 1 = 0 := by
    by_contra hf10; refine hD (isMulCommutative_of_two_ne_zero_of_pow_char_pow_add_map_add p h2 hik
      hk fun x y ↦ mul_right_cancel₀ hf10 ?_)
    linear_combination (norm := noncomm_ring) -htwo (x + y) + htwo x + htwo y + 2 * map_add f x y
  exact AddMonoidHom.ext fun y ↦ (mul_eq_zero.mp (by simpa [hf1] using htwo y)).resolve_left h2

/-- On $D$ of prime characteristic $p$ ($(2 : D) \ne 0$), if $h : D \to+ D$ satisfies
$h(x) + x^{p^i + p^k} h(x^{-1}) = 0$ ($x \ne 0$), then $h(y^2) = (y^{p^i} + y^{p^k}) h(y)$. -/
lemma apply_sq_of_pow_char_pow_add_of_add_pow_mul_inv (p : ℕ) [CharP D p] [Fact p.Prime] (h2 :
    (2 : D) ≠ 0) (i k : ℕ) {h : D →+ D} (hh : ∀ x : D, x ≠ 0 → h x + x ^ (p ^ i + p ^ k) * h x⁻¹ =
    0) (y : D) : h (y ^ 2) = (y ^ p ^ i + y ^ p ^ k) * h y := by
  have h1 := (mul_eq_zero.mp (by simpa [← two_mul] using hh 1 one_ne_zero)).resolve_left h2
  have hy := apply_sq_mul_of_add_pow_mul_inv_of_commute
    (Nat.add_pos_left (Nat.pow_pos (Fact.out : p.Prime).pos) _) hh (Commute.one_left y)
  rwa [mul_one, mul_one, h1, mul_zero, sub_zero,
    huaPhi_pow_char_pow_add p (ne_two_of_two_ne_zero p h2) i k y] at hy

/-- On $D$ of prime characteristic $p$ ($2 \ne 0$), $h(x) + x^{p^i + p^k} h(x^{-1}) = 0$ ($x \ne 0$)
and $u v = v u$ give $2 h(u v) = (v^{p^i} + v^{p^k}) h(u) + (u^{p^i} + u^{p^k}) h(v)$. -/
lemma two_mul_apply_mul_of_commute_of_pow_char_pow_add (p : ℕ) [CharP D p] [Fact p.Prime] (h2 : (2 :
    D) ≠ 0) (i k : ℕ) {h : D →+ D} (hh : ∀ x : D, x ≠ 0 → h x + x ^ (p ^ i + p ^ k) * h x⁻¹ = 0) {u
    v : D} (huv : Commute u v) :
    2 * h (u * v) = (v ^ p ^ i + v ^ p ^ k) * h u + (u ^ p ^ i + u ^ p ^ k) * h v := by
  have hsq := apply_sq_of_pow_char_pow_add_of_add_pow_mul_inv p h2 i k hh; have heq := hsq (u + v)
  rw [show (u + v) ^ 2 = u ^ 2 + (u * v + u * v) + v ^ 2 by
      linear_combination (norm := noncomm_ring) -huv.eq, map_add, map_add, map_add, hsq u, hsq v,
    add_pow_expChar_pow_of_commute p i huv, add_pow_expChar_pow_of_commute p k huv, map_add] at heq
  linear_combination (norm := noncomm_ring) heq

/-- On $D$ of prime characteristic $p$ ($(2 : D) \ne 0$), if $h : D \to+ D$ satisfies
$h(x) + x^{p^k + p^k} h(x^{-1}) = 0$ ($x \ne 0$), then $h(z^p) = 0$ for all $z \in D$. -/
lemma apply_pow_char_eq_zero_of_two_mul_pow_char_pow (p : ℕ) [CharP D p] [Fact p.Prime] (h2 :
    (2 : D) ≠ 0) (k : ℕ) {h : D →+ D} (hh : ∀ x : D, x ≠ 0 → h x + x ^ (p ^ k + p ^ k) * h x⁻¹ = 0)
    (z : D) : h (z ^ p) = 0 := by
  have hder : ∀ u v : D, Commute u v → h (u * v) = v ^ p ^ k * h u + u ^ p ^ k * h v :=
    fun u v huv ↦ mul_left_cancel₀ h2 (by
      have htwo := two_mul_apply_mul_of_commute_of_pow_char_pow_add p h2 k k hh huv
      linear_combination (norm := noncomm_ring) htwo)
  have hpow : ∀ m : ℕ, 1 ≤ m → h (z ^ m) = (m : D) * z ^ ((m - 1) * p ^ k) * h z := by
    intro m hm; induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [pow_succ', hder z (z ^ m) ((Commute.refl z).pow_right m), ih, ← pow_mul]
      have hsub : p ^ k + (m - 1) * p ^ k = m * p ^ k := by
        simpa [one_mul] using (Nat.add_mul 1 (m - 1) (p ^ k)).symm.trans
          (congrArg (· * p ^ k) (by omega : 1 + (m - 1) = m))
      calc z ^ (m * p ^ k) * h z + z ^ p ^ k * ((m : D) * z ^ ((m - 1) * p ^ k) * h z)
          = z ^ (m * p ^ k) * h z + (m : D) * (z ^ p ^ k * z ^ ((m - 1) * p ^ k)) * h z := by
            linear_combination (norm := noncomm_ring)
              (Nat.commute_cast (z ^ p ^ k) m).eq * z ^ ((m - 1) * p ^ k) * h z
        _ = ((m + 1 : ℕ) : D) * z ^ (m * p ^ k) * h z := by
            rw [← pow_add, hsub, Nat.cast_add, Nat.cast_one]; noncomm_ring
  rw [hpow p (Fact.out : p.Prime).pos, CharP.cast_eq_zero D p, zero_mul, zero_mul]

/-- On noncommutative $D$ of prime characteristic $p$ ($(2 : D) \ne 0$), for any $k \in \mathbb{N}$,
every $h : D \to+ D$ with $h(x) + x^{p^k + p^k} h(x^{-1}) = 0$ ($x \ne 0$) satisfies $h = 0$. -/
theorem eq_zero_of_two_mul_pow_char_pow_of_add_pow_mul_inv_of_two_ne_zero (p : ℕ) [CharP D p]
    [Fact p.Prime] (h2 : (2 : D) ≠ 0) (hD : ¬ IsMulCommutative D) (k : ℕ) {h : D →+ D}
    (hh : ∀ x : D, x ≠ 0 → h x + x ^ (p ^ k + p ^ k) * h x⁻¹ = 0) : h = 0 := by
  by_contra hne; have hle := skewInvKernelSubfield_le_center_of_ne_zero h2 hh hne
  refine hD (isMulCommutative_of_pow_mem_subfieldCenter (Fact.out : p.Prime).pos fun x ↦ hle ?_)
  rw [mem_skewInvKernelSubfield_iff]; intro g hg; rw [← conjRingHom_apply hg, map_pow]
  exact apply_pow_char_eq_zero_of_two_mul_pow_char_pow p h2 k hh (conjRingHom hg x)

/-- On $D$ of prime characteristic $p$ ($2 \ne 0$), $h(x) + x^{p^i + p^k} h(x^{-1}) = 0$ ($x \ne 0$)
and $u v = v u$ imply $h(u^2 v) = (u^{p^i} v^{p^i} + u^{p^k} v^{p^k}) h(u) + u^{p^i+p^k} h(v)$. -/
lemma apply_sq_mul_of_commute_of_pow_char_pow_add (p : ℕ) [CharP D p] [Fact p.Prime] (h2 : (2 :
    D) ≠ 0) (i k : ℕ) {h : D →+ D} (hh : ∀ x : D, x ≠ 0 → h x + x ^ (p ^ i + p ^ k) * h x⁻¹ = 0) {u
    v : D} (huv : Commute u v) : h (u ^ 2 * v) = (u ^ p ^ i * v ^ p ^ i + u ^ p ^ k * v ^ p ^ k) * h
    u + u ^ (p ^ i + p ^ k) * h v := by
  have hp_pos := (Fact.out : p.Prime).pos; rcases eq_or_ne u 0 with rfl | hu0
  · simp [zero_pow (pow_ne_zero _ hp_pos.ne'), zero_pow (by positivity : p ^ i + p ^ k ≠ 0)]
  by_cases hv0 : v = 0; · simp [hv0, zero_pow (pow_ne_zero _ hp_pos.ne')]
  let n : ℕ := p ^ i + p ^ k; by_cases huv1 : u * v = 1
  · have hinv_u : u ^ (p ^ i + p ^ k) * h v = -h u := (inv_eq_of_mul_eq_one_right huv1).symm ▸
      eq_neg_of_add_eq_zero_right (hh u hu0)
    rw [sq, mul_assoc, huv1, mul_one, ← huv.mul_pow (p ^ i), ← huv.mul_pow (p ^ k), huv1, one_pow,
      one_pow, hinv_u]; noncomm_ring
  have hodd : Odd p := odd_of_two_ne_zero p h2
  have hinv_eq : ∀ z : D, z ≠ 0 → h z⁻¹ = -((z ^ n)⁻¹ * h z) := fun z hz0 ↦ by
    simpa only [n, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero (p ^ i + p ^ k) hz0), one_mul,
      mul_neg] using congrArg ((z ^ n)⁻¹ * ·) (eq_neg_of_add_eq_zero_right (hh z hz0))
  let w : D := 1 - u * v; have hw0 : w ≠ 0 := sub_ne_zero.mpr (Ne.symm huv1)
  have hcuw : Commute u w := (Commute.one_right u).sub_right ((Commute.refl u).mul_right huv)
  have hcvw : Commute v⁻¹ w := (Commute.one_right v⁻¹).sub_right (huv.symm.inv_left₀.mul_right
    (Commute.refl v).inv_left₀)
  have hvw_eq : v⁻¹ - u = v⁻¹ * w := by rw [mul_sub, mul_one, huv.eq, inv_mul_cancel_left₀ hv0]
  have hhua := congrArg h (hua_identity hu0 hv0 huv1)
  rw [show u - u * v * u = u * w by
      dsimp only [w]; linear_combination (norm := noncomm_ring) -u * huv.symm.eq,
    hvw_eq, map_add, hinv_eq (u * w) (mul_ne_zero hu0 hw0), hinv_eq u hu0,
    hinv_eq (v⁻¹ * w) (mul_ne_zero (inv_ne_zero hv0) hw0), hcuw.mul_pow n, hcvw.mul_pow n,
    mul_inv_rev, mul_inv_rev, inv_pow, inv_inv] at hhua
  have hcw_un : Commute (w ^ n) ((u ^ n)⁻¹) := ((hcuw.symm.pow_left n).pow_right n).inv_right₀
  have h2 := congrArg (w ^ n * ·) (by linear_combination (norm := noncomm_ring) -hhua :
    (w ^ n)⁻¹ * ((u ^ n)⁻¹ * h (u * w)) = (u ^ n)⁻¹ * h u + (w ^ n)⁻¹ * (v ^ n * h (v⁻¹ * w)))
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hw0), one_mul, mul_add, ← mul_assoc, hcw_un.eq,
    mul_assoc, ← mul_assoc (w ^ n), mul_inv_cancel₀ (pow_ne_zero n hw0), one_mul] at h2
  have hmul_w := congrArg (u ^ n * ·) h2
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hu0), one_mul, mul_add, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero n hu0), one_mul] at hmul_w
  rw [show h (u * w) = h u - h (u ^ 2 * v) by
      dsimp only [w]; rw [mul_sub, mul_one, ← mul_assoc, ← sq, map_sub],
    show v ^ n * h (v⁻¹ * w) = -h v - v ^ n * h u by
      rw [← hvw_eq, map_sub, hinv_eq v hv0, mul_sub, mul_neg, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero n hv0), one_mul],
    show w ^ n = (1 - u ^ p ^ i * v ^ p ^ i) * (1 - u ^ p ^ k * v ^ p ^ k) by
      dsimp only [w, n]; rw [pow_add, sub_eq_add_neg, add_pow_expChar_pow_of_commute p i
        (Commute.one_left (-(u * v))), add_pow_expChar_pow_of_commute p k (Commute.one_left
        (-(u * v))), one_pow, one_pow, (hodd.pow).neg_pow, (hodd.pow).neg_pow, huv.mul_pow,
        huv.mul_pow, ← sub_eq_add_neg, ← sub_eq_add_neg]] at hmul_w
  have hprod_u : u ^ p ^ i * (v ^ p ^ i * (u ^ p ^ k * v ^ p ^ k)) = u ^ n * v ^ n := by
    dsimp only [n]; rw [← mul_assoc (v ^ p ^ i), (huv.symm.pow_pow (p ^ i) (p ^ k)).eq, mul_assoc,
      ← mul_assoc (u ^ p ^ i), ← pow_add, ← pow_add]
  linear_combination (norm := noncomm_ring) -hmul_w - hprod_u * h u

/-- On $D$ of prime characteristic $p$ ($(2 : D) \ne 0$), $h(x) + x^{p^i + p^k} h(x^{-1}) = 0$
($x \ne 0$) and $u v = v u$ imply $(u^{p^k} - u^{p^i}) h(v) = (v^{p^k} - v^{p^i}) h(u)$. -/
lemma pow_sub_pow_mul_apply_eq_of_commute (p : ℕ) [CharP D p] [Fact p.Prime] (h2 : (2 : D) ≠ 0)
    (i k : ℕ) {h : D →+ D} (hh : ∀ x : D, x ≠ 0 → h x + x ^ (p ^ i + p ^ k) * h x⁻¹ = 0) {u v : D}
    (huv : Commute u v) : (u ^ p ^ k - u ^ p ^ i) * h v = (v ^ p ^ k - v ^ p ^ i) * h u := by
  have hquad : ∀ x y : D, Commute x y → (x ^ p ^ k - x ^ p ^ i) * ((x ^ p ^ k - x ^ p ^ i) * h y -
      (y ^ p ^ k - y ^ p ^ i) * h x) = 0 := fun x y hxy ↦ by
    have hn1 : 1 ≤ p ^ i + p ^ k := Nat.add_pos_left (Nat.pow_pos (Fact.out : p.Prime).pos) _
    have h1 := apply_sq_mul_of_commute_of_pow_char_pow_add p h2 i k hh hxy
    have h2' := apply_sq_mul_of_add_pow_mul_inv_of_commute hn1 hh hxy.symm
    rw [huaPhi_pow_char_pow_add p (ne_two_of_two_ne_zero p h2) i k x] at h2'
    have h3 := two_mul_apply_mul_of_commute_of_pow_char_pow_add p h2 i k hh hxy
    linear_combination (norm := noncomm_ring) 2 * h1 - 2 * h2' - (x ^ p ^ i + x ^ p ^ k) * h3 -
      (2 * (pow_add x (p ^ i) (p ^ k)).symm +
        2 * (by rw [← pow_add, add_comm] : x ^ p ^ k * x ^ p ^ i = x ^ (p ^ i + p ^ k))) * h y
  by_cases hu : u ^ p ^ k - u ^ p ^ i = 0
  · by_cases hv : v ^ p ^ k - v ^ p ^ i = 0; · rw [hu, hv, zero_mul, zero_mul]
    · exact (sub_eq_zero.mp ((mul_eq_zero.mp (hquad v u huv.symm)).resolve_left hv)).symm
  · exact sub_eq_zero.mp ((mul_eq_zero.mp (hquad u v huv)).resolve_left hu)

/-- On $D$ of prime characteristic $p$ ($2 \ne 0$), if $i < k$, $h \ne 0$, and $w \notin Z(D)$,
$h(x) + x^{p^i + p^k} h(x^{-1}) = 0$ ($x \ne 0$) implies $w^{p^k} \ne w^{p^i}$. -/
lemma pow_ne_pow_of_notMem_center_of_add_pow_mul_inv (p : ℕ) [CharP D p] [Fact p.Prime] (h2 :
    (2 : D) ≠ 0) {i k : ℕ} (hik : i < k) {h : D →+ D} (hh : ∀ x : D, x ≠ 0 → h x + x ^ (p ^ i +
    p ^ k) * h x⁻¹ = 0) (hne : h ≠ 0) {w : D} (hw : w ∉ Subring.center D) :
    w ^ p ^ k ≠ w ^ p ^ i := by
  intro heq; have hp : p.Prime := Fact.out; have hD : ¬ IsMulCommutative D := fun hmc ↦
    hw (Subring.mem_center_iff.mpr fun g ↦ hmc.is_comm.comm g w)
  have hle := skewInvKernelSubfield_le_center_of_ne_zero h2 hh hne; refine hw (hle ?_)
  rw [mem_skewInvKernelSubfield_iff]; intro g hg; let w' : D := conjRingHom hg w
  have hw'_eq : w' ^ p ^ k - w' ^ p ^ i = 0 := by simp only [w', ← map_pow, heq, sub_self]
  rcases exists_commute_forall_pow_ne_one_of_not_isMulCommutative hD w' with ⟨t, ht0, hwt, ht_ord⟩
  have hprop := pow_sub_pow_mul_apply_eq_of_commute p h2 i k hh hwt; rw [hw'_eq, zero_mul] at hprop
  have ht_ne := pow_ne_pow_of_forall_pow_ne_one ht0 ht_ord (Nat.pow_lt_pow_right hp.one_lt hik)
  simpa only [w', conjRingHom_apply] using (mul_eq_zero.mp hprop.symm).resolve_left ht_ne

/-- On $D$ of prime characteristic $p$ ($(2 : D) \ne 0$), if $h : D \to+ D$ satisfies
$h(x) + x^{p^i + p^k} h(x^{-1}) = 0$ ($x \ne 0$), the $(y \pm t)^2$ polarization identity holds. -/
lemma add_sub_pow_mul_apply_add_eq_zero (p : ℕ) [CharP D p] [Fact p.Prime] (h2 : (2 : D) ≠ 0)
    (i k : ℕ) {h : D →+ D} (hh : ∀ x : D, x ≠ 0 → h x + x ^ (p ^ i + p ^ k) * h x⁻¹ = 0) (y t : D) :
    ((y + t) ^ p ^ i + (y + t) ^ p ^ k + (y - t) ^ p ^ i + (y - t) ^ p ^ k -
      2 * (y ^ p ^ i + y ^ p ^ k)) * h y + ((t + y) ^ p ^ i + (t + y) ^ p ^ k + (t - y) ^ p ^ i +
      (t - y) ^ p ^ k - 2 * (t ^ p ^ i + t ^ p ^ k)) * h t = 0 := by
  have hodd := odd_of_two_ne_zero p h2; have hsq := apply_sq_of_pow_char_pow_add_of_add_pow_mul_inv
    p h2 i k hh
  have hsum := congrArg h (by noncomm_ring : (y + t) ^ 2 + (y - t) ^ 2 = y ^ 2 + y ^ 2 +
    (t ^ 2 + t ^ 2))
  rw [map_add h ((y + t) ^ 2), hsq (y + t), hsq (y - t), map_add h (y ^ 2 + y ^ 2),
    map_add h (y ^ 2), map_add h (t ^ 2), hsq y, hsq t, map_add h y t, map_sub h y t] at hsum
  rw [add_comm t y, show (t - y) ^ p ^ i = -(y - t) ^ p ^ i by
      rw [← neg_sub y t, (hodd.pow).neg_pow],
    show (t - y) ^ p ^ k = -(y - t) ^ p ^ k by rw [← neg_sub y t, (hodd.pow).neg_pow]]
  linear_combination (norm := noncomm_ring) hsum

/-- For a commutative subfield $E \le D$, if $(y + t)^a + (y + t)^b = y^a + y^b + (t^a + t^b)$ on
$E$, then $[y, t^a](s^a - s) + [y, t^b](s^b - s) + (t^a - t)[y, s^a] + (t^b - t)[y, s^b] = 0$. -/
lemma derivation_defect_of_add_pow_eq (E : Subfield D) [IsMulCommutative E] {a b : ℕ} {y : D}
    (hadd : ∀ t ∈ E, (y + t) ^ a + (y + t) ^ b = y ^ a + y ^ b + (t ^ a + t ^ b)) {t s : D}
    (ht : t ∈ E) (hs : s ∈ E) :
    (y * t ^ a - t ^ a * y) * (s ^ a - s) + (y * t ^ b - t ^ b * y) * (s ^ b - s) +
    (t ^ a - t) * (y * s ^ a - s ^ a * y) + (t ^ b - t) * (y * s ^ b - s ^ b * y) = 0 := by
  have hcomm_symm : ∀ w ∈ E, y * (w ^ a + w ^ b) - (w ^ a + w ^ b) * y = (y ^ a + y ^ b) * w - w *
      (y ^ a + y ^ b) := fun w hw ↦ by
      have hc : ∀ z : D, z * (z ^ a + z ^ b) = (z ^ a + z ^ b) * z := fun z ↦
        ((Commute.refl z).pow_right a).add_right ((Commute.refl z).pow_right b)
      have h1 := hc (y + w); rw [hadd w hw] at h1
      linear_combination (norm := noncomm_ring) h1 - hc y - hc w
  have hc : Commute t s := commute_of_mem_subfield E ht hs
  have hts := hcomm_symm (t * s) (E.mul_mem ht hs); rw [hc.mul_pow a, hc.mul_pow b] at hts
  linear_combination (norm := noncomm_ring) hts - hcomm_symm t ht * s - t * hcomm_symm s hs

private lemma commutator_pow_eq_zero_of_defect_one (E : Subfield D) [IsMulCommutative E] {b : ℕ}
    (hb : 2 ≤ b) {u₀ y : D} (hu₀E : u₀ ∈ E) (hu₀0 : u₀ ≠ 0) (hu₀_ord : ∀ k : ℕ, 1 ≤ k → u₀ ^ k ≠ 1)
    (hdef : ∀ t ∈ E, ∀ s ∈ E, (y * t ^ b - t ^ b * y) * (s ^ b - s) +
      (t ^ b - t) * (y * s ^ b - s ^ b * y) = 0) : y * u₀ ^ b - u₀ ^ b * y = 0 := by
  let c₀ : D := u₀ ^ b - u₀; let M : D := -c₀⁻¹ * (y * u₀ ^ b - u₀ ^ b * y)
  have hc₀ : c₀ ≠ 0 := pow_sub_self_ne_zero_of_forall_pow_ne_one hu₀0 hu₀_ord hb
  have hcomm_s : ∀ s ∈ E, y * s ^ b - s ^ b * y = M * (s ^ b - s) := fun s hs ↦ by
    have h1 := congrArg (c₀⁻¹ * ·) (hdef u₀ hu₀E s hs); dsimp only [c₀, M] at h1 ⊢
    rw [mul_add, ← mul_assoc _ (u₀ ^ b - u₀), inv_mul_cancel₀ hc₀, one_mul, mul_zero] at h1
    linear_combination (norm := noncomm_ring) h1
  have hanti : ∀ t ∈ E, M * (t ^ b - t) + (t ^ b - t) * M = 0 := fun t ht ↦ by
    have h2 := hdef t ht u₀ hu₀E; rw [hcomm_s t ht, hcomm_s u₀ hu₀E] at h2
    exact (mul_eq_zero.mp (by dsimp only [c₀]; linear_combination (norm := noncomm_ring) h2 :
      (M * (t ^ b - t) + (t ^ b - t) * M) * c₀ = 0)).resolve_right hc₀
  have hinter : ∀ t ∈ E, t ^ b * M = M * t := fun t ht ↦ by
    have hts_comm : Commute t u₀ := commute_of_mem_subfield E ht hu₀E
    have hder : y * (t * u₀) ^ b - (t * u₀) ^ b * y = (y * t ^ b - t ^ b * y) * u₀ ^ b +
        t ^ b * (y * u₀ ^ b - u₀ ^ b * y) := by rw [hts_comm.mul_pow b]; noncomm_ring
    rw [hcomm_s (t * u₀) (E.mul_mem ht hu₀E), hts_comm.mul_pow b, hcomm_s t ht,
      hcomm_s u₀ hu₀E] at hder
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by
      dsimp only [c₀]; linear_combination (norm := noncomm_ring) -hder :
      (t ^ b * M - M * t) * c₀ = 0)).resolve_right hc₀)
  have hinter_rev : ∀ t ∈ E, M * t ^ b = t * M := fun t ht ↦ by
    linear_combination (norm := noncomm_ring) hanti t ht - hinter t ht
  have hb2 : (u₀ ^ (b * b) - u₀) * M = 0 := by
    have h2 := hinter (u₀ ^ b) (E.pow_mem hu₀E b); rw [← pow_mul] at h2
    linear_combination (norm := noncomm_ring) h2 + hinter_rev u₀ hu₀E
  rw [hcomm_s u₀ hu₀E, (mul_eq_zero.mp hb2).resolve_left
    (pow_sub_self_ne_zero_of_forall_pow_ne_one hu₀0 hu₀_ord (by nlinarith)), zero_mul]

private lemma linear_comb_of_two_eq_zero (E : Subfield D) [IsMulCommutative E]
    {α₁₁ α₁₂ α₂₁ α₂₂ A₁ B₁ A₂ B₂ X Y U V : D} (hα₁₁ : α₁₁ ∈ E) (hα₁₂ : α₁₂ ∈ E) (hα₂₂ : α₂₂ ∈ E)
    (hΔ : α₁₁ * α₂₂ - α₁₂ * α₂₁ ≠ 0) (heq₁ : A₁ * U + B₁ * V + α₁₁ * X + α₁₂ * Y = 0)
    (heq₂ : A₂ * U + B₂ * V + α₂₁ * X + α₂₂ * Y = 0) :
    X = ((α₁₁ * α₂₂ - α₁₂ * α₂₁)⁻¹ * -(α₂₂ * A₁ - α₁₂ * A₂)) * U +
      ((α₁₁ * α₂₂ - α₁₂ * α₂₁)⁻¹ * -(α₂₂ * B₁ - α₁₂ * B₂)) * V := by
  have hcE : ∀ x ∈ E, ∀ z ∈ E, x * z = z * x := fun _ hx _ hz ↦ (commute_of_mem_subfield E hx hz).eq
  have hlin : (α₁₁ * α₂₂ - α₁₂ * α₂₁) * X =
      -(α₂₂ * A₁ - α₁₂ * A₂) * U + -(α₂₂ * B₁ - α₁₂ * B₂) * V := by
    linear_combination (norm := noncomm_ring) α₂₂ * heq₁ - α₁₂ * heq₂ -
      hcE α₂₂ hα₂₂ α₁₁ hα₁₁ * X - hcE α₂₂ hα₂₂ α₁₂ hα₁₂ * Y
  simpa only [← mul_assoc, inv_mul_cancel₀ hΔ, one_mul, mul_add] using
    congrArg ((α₁₁ * α₂₂ - α₁₂ * α₂₁)⁻¹ * ·) hlin

private lemma three_pow_eq_zero_of_linear_comb (E : Subfield D) [IsMulCommutative E] {a b : ℕ}
    {u₀ y M₂₁ M₂₂ : D} (hu₀E : u₀ ∈ E)
    (hDb : ∀ s ∈ E, y * s ^ b - s ^ b * y = M₂₁ * (s ^ a - s) + M₂₂ * (s ^ b - s)) {t : D}
    (ht : t ∈ E) (r : ℕ) : (t ^ b * (M₂₁ + M₂₂) - (M₂₁ + M₂₂) * t) * (u₀ ^ r) ^ 1 +
      (M₂₁ * t ^ a - t ^ b * M₂₁) * (u₀ ^ r) ^ a +
      (M₂₂ * t ^ b - (y * t ^ b - t ^ b * y) - t ^ b * M₂₂) * (u₀ ^ r) ^ b = 0 := by
  have hsE : u₀ ^ r ∈ E := E.pow_mem hu₀E r; have hts := commute_of_mem_subfield E ht hsE
  have hder : y * (t * u₀ ^ r) ^ b - (t * u₀ ^ r) ^ b * y = (y * t ^ b - t ^ b * y) *
      (u₀ ^ r) ^ b + t ^ b * (y * (u₀ ^ r) ^ b - (u₀ ^ r) ^ b * y) := by
    rw [hts.mul_pow b]; noncomm_ring
  rw [hDb (t * u₀ ^ r) (E.mul_mem ht hsE), hts.mul_pow a, hts.mul_pow b, hDb (u₀ ^ r) hsE] at hder
  linear_combination (norm := noncomm_ring) hder

private lemma commutator_pow_eq_zero_of_linear_comb (E : Subfield D) [IsMulCommutative E] {a b : ℕ}
    (ha : 2 ≤ a) (hab : a < b) {u₀ y M₁₁ M₁₂ M₂₁ M₂₂ : D} (hu₀E : u₀ ∈ E) (hu₀0 : u₀ ≠ 0)
    (hu₀_ord : ∀ k : ℕ, 1 ≤ k → u₀ ^ k ≠ 1)
    (hDa : ∀ s ∈ E, y * s ^ a - s ^ a * y = M₁₁ * (s ^ a - s) + M₁₂ * (s ^ b - s))
    (hDb : ∀ s ∈ E, y * s ^ b - s ^ b * y = M₂₁ * (s ^ a - s) + M₂₂ * (s ^ b - s))
    (hdef : ∀ t ∈ E, ∀ s ∈ E, (y * t ^ a - t ^ a * y) * (s ^ a - s) +
      (y * t ^ b - t ^ b * y) * (s ^ b - s) + (t ^ a - t) * (y * s ^ a - s ^ a * y) +
      (t ^ b - t) * (y * s ^ b - s ^ b * y) = 0) : y * u₀ ^ b - u₀ ^ b * y = 0 := by
  have hint1 : ∀ {t}, t ∈ E → M₁₂ * t ^ b = t ^ a * M₁₂ := fun {t} ht ↦ sub_eq_zero.mp
    (eq_zero_of_three_mul_pow_eq_zero_of_forall_pow_ne_one hu₀0 hu₀_ord (m₁ := 1) (m₂ := a)
      (m₃ := b) (by omega) hab (c₁ := t ^ a * (M₁₁ + M₁₂) - (M₁₁ + M₁₂) * t)
      (c₂ := M₁₁ * t ^ a - (y * t ^ a - t ^ a * y) - t ^ a * M₁₁)
      (c₃ := M₁₂ * t ^ b - t ^ a * M₁₂) fun r ↦ by
        have h := three_pow_eq_zero_of_linear_comb E hu₀E
          (fun s hs ↦ (hDa s hs).trans (add_comm _ _)) ht r
        linear_combination (norm := noncomm_ring) h)
  have hmul2 : ∀ {t}, t ∈ E → t ^ b * M₂₂ = (M₂₁ + M₂₂) * t - M₂₁ * t ^ a := fun {t} ht ↦ by
    have hsum := three_pow_eq_zero_of_linear_comb E hu₀E hDb ht
    have hc₃ := eq_zero_of_three_mul_pow_eq_zero_of_forall_pow_ne_one hu₀0 hu₀_ord (by omega) hab
      hsum
    have h21 : M₂₁ * t ^ a = t ^ b * M₂₁ := sub_eq_zero.mp
      (eq_zero_of_three_mul_pow_eq_zero_of_forall_pow_ne_one hu₀0 hu₀_ord (m₁ := 0) (m₂ := 1)
        (m₃ := a) (by omega) (by omega) (c₁ := 0) (c₂ := t ^ b * (M₂₁ + M₂₂) - (M₂₁ + M₂₂) * t)
        (c₃ := M₂₁ * t ^ a - t ^ b * M₂₁) fun r ↦ by
          have hr := hsum r; rw [hc₃, zero_mul, add_zero] at hr; simpa using hr)
    have hr1 := hsum 1; simp only [sub_eq_zero.mpr h21, hc₃, pow_one, zero_mul, add_zero] at hr1
    linear_combination (norm := noncomm_ring)
      sub_eq_zero.mp ((mul_eq_zero.mp hr1).resolve_right hu₀0) + h21
  have hrel : ∀ t ∈ E, (y * t ^ b - t ^ b * y) + (t ^ a - t) * M₁₂ + (t ^ b - t) * M₂₂ = 0 :=
    fun t ht ↦ eq_zero_of_three_mul_pow_eq_zero_of_forall_pow_ne_one hu₀0 hu₀_ord (m₁ := 1)
      (m₂ := a) (m₃ := b) (by omega) hab
      (c₁ := -(y * t ^ a - t ^ a * y) - (y * t ^ b - t ^ b * y) -
        (t ^ a - t) * (M₁₁ + M₁₂) - (t ^ b - t) * (M₂₁ + M₂₂))
      (c₂ := (y * t ^ a - t ^ a * y) + (t ^ a - t) * M₁₁ + (t ^ b - t) * M₂₁)
      (c₃ := (y * t ^ b - t ^ b * y) + (t ^ a - t) * M₁₂ + (t ^ b - t) * M₂₂) fun r ↦ by
        have hsE : u₀ ^ r ∈ E := E.pow_mem hu₀E r; have hd := hdef t ht (u₀ ^ r) hsE
        rw [hDa (u₀ ^ r) hsE, hDb (u₀ ^ r) hsE] at hd; linear_combination (norm := noncomm_ring) hd
  have haba : a * b * a = a * a * b := by ring
  have hfour : ∀ r : ℕ, -(M₂₁ + M₂₂) * (u₀ ^ r) ^ a + M₂₁ * (u₀ ^ r) ^ (a * a) +
      -M₁₂ * (u₀ ^ r) ^ (b * b) + (M₁₂ + M₂₂) * (u₀ ^ r) ^ (a * (b * b)) = 0 := fun r ↦ by
    let w : D := u₀ ^ r; have hwE : w ∈ E := E.pow_mem hu₀E r
    have hwab : w ^ (a * b) ∈ E := E.pow_mem hwE (a * b)
    have hr := hrel (w ^ (a * b)) hwab; rw [hDb (w ^ (a * b)) hwab] at hr
    have h1 := (by rw [← hint1 hwab, ← pow_mul, mul_assoc] :
      (w ^ (a * b)) ^ a * M₁₂ = M₁₂ * w ^ (a * (b * b)))
    have h2 := (by rw [mul_comm a b, pow_mul, ← hint1 (E.pow_mem hwE b), ← pow_mul] :
      w ^ (a * b) * M₁₂ = M₁₂ * w ^ (b * b))
    have h3 := (by rw [hmul2 hwab, ← pow_mul w, haba] :
      (w ^ (a * b)) ^ b * M₂₂ = (M₂₁ + M₂₂) * w ^ (a * b) - M₂₁ * w ^ (a * a * b))
    have h4 := (by rw [pow_mul w a a, pow_mul w a b]; exact hmul2 (E.pow_mem hwE a) :
      w ^ (a * b) * M₂₂ = (M₂₁ + M₂₂) * w ^ a - M₂₁ * w ^ (a * a))
    linear_combination (norm := noncomm_ring) hr - h1 + h2 - h3 + h4 -
      M₂₁ * (by rw [← pow_mul, haba] : (w ^ (a * b)) ^ a = w ^ (a * a * b)) -
      M₂₂ * (by rw [← pow_mul, mul_assoc] : (w ^ (a * b)) ^ b = w ^ (a * (b * b)))
  have ha_aa : a < a * a := by nlinarith
  have haa_bb := Nat.mul_lt_mul'' hab hab
  have hbb_abb : b * b < a * (b * b) := lt_mul_of_one_lt_left (by nlinarith) ha
  have hM12_22 : M₁₂ + M₂₂ = 0 := eq_zero_of_four_mul_pow_eq_zero_of_forall_pow_ne_one hu₀0 hu₀_ord
    (ha_aa.trans (haa_bb.trans hbb_abb)) (haa_bb.trans hbb_abb) hbb_abb hfour
  have hthree1 : ∀ r : ℕ, -(M₂₁ + M₂₂) * (u₀ ^ r) ^ a + M₂₁ * (u₀ ^ r) ^ (a * a) +
      -M₁₂ * (u₀ ^ r) ^ (b * b) = 0 := fun r ↦ by simpa [hM12_22] using hfour r
  have hM12 : M₁₂ = 0 := neg_eq_zero.mp (eq_zero_of_three_mul_pow_eq_zero_of_forall_pow_ne_one hu₀0
    hu₀_ord (ha_aa.trans haa_bb) haa_bb hthree1)
  have hM21 : M₂₁ = 0 := eq_zero_of_three_mul_pow_eq_zero_of_forall_pow_ne_one hu₀0 hu₀_ord
    (m₁ := 0) (c₁ := 0) (by omega) ha_aa fun r ↦ by
      have hr := hthree1 r; rw [hM12, neg_zero, zero_mul, add_zero] at hr; simpa using hr
  simp [hDb u₀ hu₀E, hM21, (by rwa [hM12, zero_add] at hM12_22 : M₂₂ = 0)]

/-- For commutative $E \le D$, $1 \le a < b$, and $u_0 \in E \setminus \{0\}$ ($u_0^k \ne 1$ for
$k \ge 1$), $(y + t)^a + (y + t)^b = y^a + y^b + t^a + t^b$ on $E$ gives $y u_0^b - u_0^b y = 0$. -/
lemma commutator_pow_eq_zero_of_add_pow_eq (E : Subfield D) [IsMulCommutative E] {a b : ℕ}
    (ha1 : 1 ≤ a) (hab : a < b) {u₀ y : D} (hu₀E : u₀ ∈ E) (hu₀0 : u₀ ≠ 0)
    (hu₀_ord : ∀ k : ℕ, 1 ≤ k → u₀ ^ k ≠ 1)
    (hadd : ∀ t ∈ E, (y + t) ^ a + (y + t) ^ b = y ^ a + y ^ b + (t ^ a + t ^ b)) :
    y * u₀ ^ b - u₀ ^ b * y = 0 := by
  have hdef := fun t (ht : t ∈ E) s (hs : s ∈ E) ↦ derivation_defect_of_add_pow_eq E hadd ht hs
  rcases eq_or_lt_of_le ha1 with rfl | ha_gt
  · refine commutator_pow_eq_zero_of_defect_one E (by omega) hu₀E hu₀0 hu₀_ord fun t ht s hs ↦ ?_
    simpa only [pow_one, sub_self, zero_mul, mul_zero, zero_add, add_zero] using hdef t ht s hs
  · have hex : ∃ t₂ ∈ E, (u₀ ^ a - u₀) * (t₂ ^ b - t₂) - (u₀ ^ b - u₀) * (t₂ ^ a - t₂) ≠ 0 := by
      by_contra! hno; exact pow_sub_self_ne_zero_of_forall_pow_ne_one hu₀0 hu₀_ord ha_gt
        (eq_zero_of_three_mul_pow_eq_zero_of_forall_pow_ne_one hu₀0 hu₀_ord (by omega : 1 < b) hab
          (c₁ := u₀ ^ b - u₀ ^ a) (c₂ := -(u₀ ^ b - u₀)) (c₃ := u₀ ^ a - u₀) fun r ↦ by
            linear_combination (norm := noncomm_ring) hno (u₀ ^ r) (E.pow_mem hu₀E r))
    obtain ⟨u₂, hu₂E, hΔ0⟩ := hex
    have hsubE : ∀ {w}, w ∈ E → ∀ m : ℕ, w ^ m - w ∈ E := fun hw m ↦ E.sub_mem (E.pow_mem hw m) hw
    have hΔ_swap : (u₀ ^ b - u₀) * (u₂ ^ a - u₂) - (u₀ ^ a - u₀) * (u₂ ^ b - u₂) ≠ 0 := fun h0 ↦
      hΔ0 (by linear_combination (norm := noncomm_ring) -h0)
    have hDa := fun s (hs : s ∈ E) ↦ linear_comb_of_two_eq_zero E (hsubE hu₀E a) (hsubE hu₀E b)
      (hsubE hu₂E b) hΔ0 (hdef u₀ hu₀E s hs) (hdef u₂ hu₂E s hs)
    have hDb := fun s (hs : s ∈ E) ↦ linear_comb_of_two_eq_zero (A₁ := y * u₀ ^ a - u₀ ^ a * y)
      (B₁ := y * u₀ ^ b - u₀ ^ b * y) (A₂ := y * u₂ ^ a - u₂ ^ a * y)
      (B₂ := y * u₂ ^ b - u₂ ^ b * y) (X := y * s ^ b - s ^ b * y) (Y := y * s ^ a - s ^ a * y)
      (U := s ^ a - s) (V := s ^ b - s) E (hsubE hu₀E b) (hsubE hu₀E a) (hsubE hu₂E a) hΔ_swap
      (by linear_combination (norm := noncomm_ring) hdef u₀ hu₀E s hs)
      (by linear_combination (norm := noncomm_ring) hdef u₂ hu₂E s hs)
    exact commutator_pow_eq_zero_of_linear_comb E ha_gt hab hu₀E hu₀0 hu₀_ord hDa hDb hdef

/-- Construct a ring endomorphism $D \to+* D$ from a multiplicative map $\varphi : D \to D$ with
$\varphi(0) = 0$ fixing $Z(D)$ pointwise such that $z h(z) = h(z) \varphi(z)$ for an additive map
$h : D \to+ D$ satisfying $h(1) = 0$ and $z \notin Z(D) \implies h(z) \ne 0$. -/
def ringHomOfSelfMulAndCenter (h : D →+ D) (h1 : h 1 = 0)
    (hker : ∀ {z : D}, z ∉ Subring.center D → h z ≠ 0) (φ : D → D) (hφ0 : φ 0 = 0)
    (hself : ∀ z : D, z * h z = h z * φ z) (hZ : ∀ z ∈ Subring.center D, φ z = z)
    (hmul : ∀ a b : D, φ (a * b) = φ a * φ b) : D →+* D where
  toFun := φ; map_zero' := hφ0; map_one' := hZ 1 (Subring.center D).one_mem; map_mul' := hmul
  map_add' x y := by
    have hadd_one : ∀ g : D, φ (g + 1) = φ g + 1 := fun g ↦ by
      by_cases hgZ : g ∈ Subring.center D
      · rw [hZ (g + 1) ((Subring.center D).add_mem hgZ (Subring.center D).one_mem), hZ g hgZ]
      · have hg1 := hself (g + 1); rw [map_add, h1, add_zero, add_mul, one_mul, hself g] at hg1
        exact mul_left_cancel₀ (hker hgZ) (by linear_combination (norm := noncomm_ring) -hg1)
    by_cases hy : y = 0; · simp [hy, hφ0]
    have hxy : x + y = (x * y⁻¹ + 1) * y := by rw [add_mul, one_mul, inv_mul_cancel_right₀ hy]
    rw [hxy, hmul, hadd_one, add_mul, one_mul, hmul, mul_assoc, ← hmul y⁻¹ y, inv_mul_cancel₀ hy,
      hZ 1 (Subring.center D).one_mem, mul_one]

/-- Underlying function unfolding for `DivisionRing.ringHomOfSelfMulAndCenter`. -/
lemma ringHomOfSelfMulAndCenter_def (h : D →+ D) (h1 : h 1 = 0)
    (hker : ∀ {z : D}, z ∉ Subring.center D → h z ≠ 0) (φ : D → D) (hφ0 : φ 0 = 0)
    (hself : ∀ z : D, z * h z = h z * φ z) (hZ : ∀ z ∈ Subring.center D, φ z = z)
    (hmul : ∀ a b : D, φ (a * b) = φ a * φ b) :
    ⇑(ringHomOfSelfMulAndCenter h h1 hker φ hφ0 hself hZ hmul) = φ := rfl

/-- Evaluating `DivisionRing.ringHomOfSelfMulAndCenter` at $z \in D$ recovers $\varphi(z)$. -/
@[simp, defeq, grind =] lemma ringHomOfSelfMulAndCenter_apply (h : D →+ D) (h1 : h 1 = 0) (hker : ∀
    {z : D}, z ∉ Subring.center D → h z ≠ 0) (φ : D → D) (hφ0 : φ 0 = 0) (hself : ∀ z : D, z * h z =
    h z * φ z) (hZ : ∀ z ∈ Subring.center D, φ z = z) (hmul : ∀ a b : D, φ (a * b) = φ a * φ b) (z :
    D) : ringHomOfSelfMulAndCenter h h1 hker φ hφ0 hself hZ hmul z = φ z := rfl

/-- **Twisted Brešar dichotomy**: if $h : D \to+ D$ and $\sigma : D \to+* D$ on a division ring $D$
satisfy $z h(z) = h(z) \sigma(z)$ for all $z \in D$ and $\sigma$ fixes $Z(D)$ pointwise, then either
$x h(y) = h(y) \sigma(x)$ for all $x, y \in D$, or $\sigma(z) = c_1 z c_1^{-1}$ for some $c_1 \ne 0$
with $h(z) c_1$ commuting with $z$ for all $z \in D$. -/
lemma exists_commute_self_mul_of_mul_apply_eq_apply_mul (h : D →+ D) (σ : D →+* D) (hself : ∀ z : D,
    z * h z = h z * σ z) (hZ : ∀ z ∈ Subring.center D, σ z = z) : (∀ x y : D, x * h y = h y * σ x) ∨
    ∃ c₁ : D, c₁ ≠ 0 ∧ (∀ z : D, σ z = c₁ * z * c₁⁻¹) ∧ ∀ z : D, Commute (h z * c₁) z := by
  by_cases hall : ∀ x y : D, x * h y = h y * σ x; · exact Or.inl hall
  refine Or.inr ?_; push Not at hall; rcases hall with ⟨x₁, y₀, hxy₀⟩
  let v₀ : D := x₁ * h y₀ - h y₀ * σ x₁; have hv₀ : v₀ ≠ 0 := sub_ne_zero.mpr hxy₀
  have hsymm : ∀ a b : D, a * h b - h b * σ a = h a * σ b - b * h a := fun a b ↦ by
    have hab := hself (a + b); rw [map_add, map_add] at hab
    linear_combination (norm := noncomm_ring) hab - hself a - hself b
  have hprod : ∀ a b c : D, a * h (b * c) - h (b * c) * σ a =
      (a * h b - h b * σ a) * σ c + b * (a * h c - h c * σ a) := fun a b c ↦ by
    have h1 := hsymm a (b * c); rw [map_mul σ] at h1
    linear_combination (norm := noncomm_ring) h1 - hsymm a b * σ c - b * hsymm a c
  let c₁ : D := v₀⁻¹ * (x₁ * y₀ - y₀ * x₁)
  have hc_eq : ∀ x₂ z : D, σ (x₂ * z - z * x₂) = c₁ * (x₂ * h z - h z * σ x₂) := fun x₂ z ↦ by
    have hbal : v₀ * σ (x₂ * z - z * x₂) = (x₁ * y₀ - y₀ * x₁) * (x₂ * h z - h z * σ x₂) := by
      have h12 := hprod (x₁ * x₂) y₀ z; rw [map_mul σ] at h12; rw [map_sub, map_mul, map_mul]
      dsimp [v₀]
      linear_combination (norm := noncomm_ring) -h12 + x₁ * hprod x₂ y₀ z + hprod x₁ y₀ z * σ x₂
    have hleft := congrArg (v₀⁻¹ * ·) hbal; dsimp only [c₁] at hleft ⊢
    rwa [← mul_assoc, inv_mul_cancel₀ hv₀, one_mul, ← mul_assoc] at hleft
  have hD_nc : ¬ IsMulCommutative D := fun hcomm ↦ hv₀ (by
    have hx₁Z : x₁ ∈ Subring.center D := Subring.mem_center_iff.mpr fun w ↦ hcomm.is_comm.comm w x₁
    dsimp only [v₀]; rw [hZ x₁ hx₁Z]; exact sub_eq_zero.mpr (hcomm.is_comm.comm x₁ (h y₀)))
  obtain ⟨w₁, z₁, hw₁_ne⟩ : ∃ w₁ z₁ : D, w₁ * z₁ ≠ z₁ * w₁ := by
    by_contra! hall'; exact hD_nc (isMulCommutative_iff.mpr hall')
  have hc₁0 : c₁ ≠ 0 := fun hc0 ↦ sub_ne_zero.mpr hw₁_ne
    (σ.injective (by simpa [hc0] using hc_eq w₁ z₁))
  have hσ_inner : ∀ z : D, σ z = c₁ * z * c₁⁻¹ := fun z ↦ by
    by_cases hz : z ∈ Subring.center D
    · rw [hZ z hz]; conv_rhs => rw [Subring.mem_center_iff.mp hz c₁, mul_assoc, mul_inv_cancel₀
        hc₁0, mul_one]
    · obtain ⟨x₂, hx₂_ne⟩ := not_forall.mp (mt Subring.mem_center_iff.mpr hz)
      have hB_ne' : x₂ * h z - h z * σ x₂ ≠ 0 := fun h0 ↦ (map_ne_zero_iff σ σ.injective).mpr
        (sub_ne_zero.mpr hx₂_ne) (by rw [hc_eq x₂ z, h0, mul_zero])
      have hzx := hc_eq (z * x₂) z
      rw [(by noncomm_ring : (z * x₂) * z - z * (z * x₂) = z * (x₂ * z - z * x₂)), map_mul σ,
        hc_eq x₂ z, show (z * x₂) * h z - h z * σ (z * x₂) = z * (x₂ * h z - h z * σ x₂) by
          rw [map_mul σ]; linear_combination (norm := noncomm_ring) (hself z) * σ x₂,
        ← mul_assoc (σ z) c₁, ← mul_assoc c₁ z] at hzx
      rw [← mul_right_cancel₀ hB_ne' hzx, mul_assoc, mul_inv_cancel₀ hc₁0, mul_one]
  refine ⟨c₁, hc₁0, hσ_inner, fun z ↦ ?_⟩
  rw [Commute, SemiconjBy]; have hmul := congrArg (· * c₁) (hself z)
  rw [hσ_inner z, mul_assoc (h z) (c₁ * z * c₁⁻¹) c₁, mul_assoc (c₁ * z) c₁⁻¹ c₁, inv_mul_cancel₀
    hc₁0, mul_one] at hmul; linear_combination (norm := noncomm_ring) -hmul

private lemma eq_zero_of_apply_eq_zero_on_centralizer (p : ℕ) [CharP D p] [Fact p.Prime]
    (h2 : (2 : D) ≠ 0) {i k : ℕ} (hik : i < k) {u₀ : D} (hu₀0 : u₀ ≠ 0)
    (hu₀_ord : ∀ m : ℕ, 1 ≤ m → u₀ ^ m ≠ 1) (hu₀Z : u₀ ^ p ^ k ∉ Subring.center D)
    [IsMulCommutative (Subfield.setCentralizer ({u₀} : Set D))] {h₀ ψ : D →+ D}
    (hh₀ : ∀ x : D, x ≠ 0 → h₀ x + x ^ (p ^ i + p ^ k) * h₀ x⁻¹ = 0)
    (h₀_ker : ∀ t ∈ Subfield.setCentralizer ({u₀} : Set D), t ∉ Subring.center D → h₀ t ≠ 0)
    (hψ : ∀ x : D, x ≠ 0 → ψ x + x ^ (p ^ i + p ^ k) * ψ x⁻¹ = 0) (hψ_u₀ : ψ u₀ = 0) : ψ = 0 := by
  have hp : p.Prime := Fact.out; have hodd : Odd p := odd_of_two_ne_zero p h2
  let E := Subfield.setCentralizer ({u₀} : Set D)
  have hu₀E : u₀ ∈ E := Subfield.mem_setCentralizer_singleton_self u₀
  have hab : p ^ i < p ^ k := Nat.pow_lt_pow_right hp.one_lt hik
  have hψE : ∀ t ∈ E, ψ t = 0 := fun t ht ↦ (mul_eq_zero.mp (by
    have hprop := pow_sub_pow_mul_apply_eq_of_commute p h2 i k hψ
      (Subfield.mem_setCentralizer_iff.mp ht u₀ rfl)
    rwa [hψ_u₀, mul_zero] at hprop)).resolve_left (pow_ne_pow_of_forall_pow_ne_one hu₀0 hu₀_ord hab)
  have hcomm_y : ∀ y : D, ψ y ≠ 0 → y * u₀ ^ p ^ k - u₀ ^ p ^ k * y = 0 := fun y hy0 ↦ by
    refine commutator_pow_eq_zero_of_add_pow_eq E (Nat.pow_pos hp.pos) hab hu₀E hu₀0 hu₀_ord
      fun t ht ↦ ?_; by_cases htZ : t ∈ Subring.center D
    · have hyt : Commute y t := Subring.mem_center_iff.mp htZ y
      rw [add_pow_expChar_pow_of_commute p i hyt, add_pow_expChar_pow_of_commute p k hyt]; abel
    · have hb_ψ := add_sub_pow_mul_apply_add_eq_zero p h2 i k hψ y t
      rw [hψE t ht, mul_zero, add_zero] at hb_ψ
      have hByt := (mul_eq_zero.mp hb_ψ).resolve_right hy0
      have hb_h₀ := add_sub_pow_mul_apply_add_eq_zero p h2 i k hh₀ y t
      rw [hByt, zero_mul, zero_add] at hb_h₀
      have hBty := (mul_eq_zero.mp hb_h₀).resolve_right (h₀_ker t ht htZ)
      rw [add_comm t y, show (t - y) ^ p ^ i = -(y - t) ^ p ^ i by
          rw [← neg_sub y t, (hodd.pow).neg_pow],
        show (t - y) ^ p ^ k = -(y - t) ^ p ^ k by rw [← neg_sub y t, (hodd.pow).neg_pow]] at hBty
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by
        linear_combination (norm := noncomm_ring) hByt + hBty :
        2 * ((y + t) ^ p ^ i + (y + t) ^ p ^ k -
          (y ^ p ^ i + y ^ p ^ k + (t ^ p ^ i + t ^ p ^ k))) = 0)).resolve_left h2)
  by_contra hne; obtain ⟨y₀, hy₀⟩ : ∃ y₀ : D, ψ y₀ ≠ 0 := by
    by_contra! hall; exact hne (AddMonoidHom.ext hall)
  refine hu₀Z (Subring.mem_center_iff.mpr fun z ↦ sub_eq_zero.mp ?_)
  by_cases hz : ψ z = 0
  · linear_combination (norm := noncomm_ring)
      hcomm_y (y₀ + z) (by rwa [map_add, hz, add_zero]) - hcomm_y y₀ hy₀
  · exact hcomm_y z hz

private lemma exists_ringHom_mul_apply_eq_of_normalized (p : ℕ) [CharP D p] [Fact p.Prime]
    (h2 : (2 : D) ≠ 0) {i k : ℕ} (hik : i < k) {u₀ : D} (hu₀0 : u₀ ≠ 0)
    (hu₀_ord : ∀ m : ℕ, 1 ≤ m → u₀ ^ m ≠ 1) (hu₀Z : u₀ ^ p ^ k ∉ Subring.center D)
    [IsMulCommutative (Subfield.setCentralizer ({u₀} : Set D))] {h₀ : D →+ D}
    (hh₀ : ∀ x : D, x ≠ 0 → h₀ x + x ^ (p ^ i + p ^ k) * h₀ x⁻¹ = 0)
    (h₀_E : ∀ t ∈ Subfield.setCentralizer ({u₀} : Set D), h₀ t = t ^ p ^ k - t ^ p ^ i) :
    ∃ σ : D →+* D, (∀ z : D, z * h₀ z = h₀ z * σ z) ∧ (∀ z ∈ Subring.center D, σ z = z) ∧
      σ u₀ = u₀ := by
  let E := Subfield.setCentralizer ({u₀} : Set D); let c₀ := u₀ ^ p ^ k - u₀ ^ p ^ i
  have hu₀E : u₀ ∈ E := Subfield.mem_setCentralizer_singleton_self u₀
  have hc₀ := pow_ne_pow_of_forall_pow_ne_one hu₀0 hu₀_ord
    (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hik)
  have h₀_u₀ := h₀_E u₀ hu₀E; have h₀_ne : h₀ ≠ 0 := fun h0 ↦ hc₀ (by simpa [h0] using h₀_u₀.symm)
  have h₀_ker : ∀ t ∈ E, t ∉ Subring.center D → h₀ t ≠ 0 := fun t ht htZ ↦
    (h₀_E t ht).symm ▸ sub_ne_zero.mpr
      (pow_ne_pow_of_notMem_center_of_add_pow_mul_inv p h2 hik hh₀ h₀_ne htZ)
  let r : D → D := fun g ↦ c₀⁻¹ * (g⁻¹ * h₀ (g * u₀ * g⁻¹))
  have hconj : ∀ {g : D}, g ≠ 0 → ∀ z : D, h₀ (g * z * g⁻¹) = g * h₀ z * r g := fun {g} hg z ↦ by
    let ψ : D →+ D := skewConjAddHom h₀ g - (AddMonoidHom.mulRight (r g)).comp h₀
    have hψ : ∀ x : D, x ≠ 0 → ψ x + x ^ (p ^ i + p ^ k) * ψ x⁻¹ = 0 := fun x hx ↦ by
      simp only [ψ, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, AddMonoidHom.mulRight_apply]
      linear_combination (norm := noncomm_ring)
        skewConjAddHom_add_pow_mul_inv hh₀ hg hx - hh₀ x hx * r g
    have hψ_u₀ : ψ u₀ = 0 := by
      simp only [ψ, r, c₀, AddMonoidHom.sub_apply, skewConjAddHom_apply, AddMonoidHom.comp_apply,
        AddMonoidHom.mulRight_apply, h₀_E u₀ hu₀E]
      rw [← mul_assoc (u₀ ^ p ^ k - u₀ ^ p ^ i), mul_inv_cancel₀ hc₀, one_mul, sub_self]
    have hψ0 := DFunLike.congr_fun (eq_zero_of_apply_eq_zero_on_centralizer p h2 hik hu₀0 hu₀_ord
      hu₀Z hh₀ h₀_ker hψ hψ_u₀) z
    simp only [ψ, AddMonoidHom.sub_apply, skewConjAddHom_apply, AddMonoidHom.comp_apply,
      AddMonoidHom.mulRight_apply, AddMonoidHom.zero_apply] at hψ0
    simpa only [← mul_assoc, mul_inv_cancel₀ hg, one_mul] using
      congrArg (g * ·) (sub_eq_zero.mp hψ0)
  have hr_ne : ∀ {g : D}, g ≠ 0 → r g ≠ 0 := fun {g} hg hr0 ↦ hc₀ (by
    have hz := hconj hg (g⁻¹ * u₀ * g)
    rwa [hr0, mul_zero, ← mul_assoc g, ← mul_assoc g, mul_inv_cancel₀ hg, one_mul, mul_assoc,
      mul_inv_cancel₀ hg, mul_one, h₀_u₀] at hz)
  have hz_ker : ∀ {z : D}, z ∉ Subring.center D → h₀ z ≠ 0 := fun {z} hzZ hz0 ↦
    hzZ (skewInvKernelSubfield_le_center_of_ne_zero h2 hh₀ h₀_ne
      ((mem_skewInvKernelSubfield_iff h2 hh₀).mpr fun g hg ↦ by
        rw [hconj hg z, hz0, mul_zero, zero_mul]))
  have hZ_fn : ∀ z ∈ Subring.center D, (r z)⁻¹ = z := fun z hzZ ↦ by
    rcases eq_or_ne z 0 with rfl | hz0; · simp [r]
    suffices r z = z⁻¹ by rw [this, inv_inv]
    dsimp [r]; rw [show z * u₀ * z⁻¹ = u₀ by
      rw [← Subring.mem_center_iff.mp hzZ u₀, mul_assoc, mul_inv_cancel₀ hz0, mul_one], h₀_u₀,
      ← Subfield.mem_center_iff.mp ((Subfield.center D).inv_mem hzZ) c₀, ← mul_assoc,
      inv_mul_cancel₀ hc₀, one_mul]
  have hself_fn : ∀ z : D, z * h₀ z = h₀ z * (r z)⁻¹ := fun z ↦ by
    by_cases hz0 : z = 0; · simp [hz0, r]
    simpa only [mul_assoc z z z⁻¹, mul_inv_cancel₀ hz0, mul_one, mul_assoc (z * h₀ z),
      mul_inv_cancel₀ (hr_ne hz0)] using (congrArg (· * (r z)⁻¹) (hconj hz0 z)).symm
  have hmul_fn : ∀ a b : D, (r (a * b))⁻¹ = (r a)⁻¹ * (r b)⁻¹ := fun a b ↦ by
    rcases eq_or_ne a 0 with rfl | ha; · simp [r]
    rcases eq_or_ne b 0 with rfl | hb; · simp [r]
    have hab := hconj (mul_ne_zero ha hb) u₀
    rw [show (a * b) * u₀ * (a * b)⁻¹ = a * (b * u₀ * b⁻¹) * a⁻¹ by simp [mul_inv_rev, mul_assoc],
      hconj ha (b * u₀ * b⁻¹), hconj hb u₀, h₀_u₀] at hab
    have hrm : r (a * b) = r b * r a := mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ha hb) hc₀)
      (by linear_combination (norm := noncomm_ring) -hab); rw [hrm, mul_inv_rev]
  have hru₀ : (r u₀)⁻¹ = u₀ := by
    have hcu : Commute u₀⁻¹ c₀ := ((Commute.refl u₀).inv_left₀.pow_right _).sub_right
      ((Commute.refl u₀).inv_left₀.pow_right _)
    dsimp only [r]; rw [mul_assoc u₀ u₀ u₀⁻¹, mul_inv_cancel₀ hu₀0, mul_one, h₀_u₀, hcu.eq,
      ← mul_assoc, inv_mul_cancel₀ hc₀, one_mul, inv_inv]
  exact ⟨ringHomOfSelfMulAndCenter h₀ (by simpa using h₀_E 1 E.one_mem) hz_ker (fun z ↦ (r z)⁻¹)
    (by simp [r]) hself_fn hZ_fn hmul_fn, hself_fn, hZ_fn, hru₀⟩

private lemma eq_zero_of_add_mul_pow_sub_pow_mem_center [Finite (Subring.center D)] {u₀ α q : D}
    (hu₀0 : u₀ ≠ 0) (hu₀_ord : ∀ m : ℕ, 1 ≤ m → u₀ ^ m ≠ 1) {a b : ℕ} (hb2 : 2 ≤ b) (hab : a < b)
    (hmem : ∀ r : ℕ, α * u₀ ^ r + q * ((u₀ ^ r) ^ b - (u₀ ^ r) ^ a) ∈ Subring.center D) :
    q = 0 := by
  let d : ℕ → D := fun j ↦ (if j = 1 then α else 0) + (if j = a then -q else 0) +
    (if j = b then q else 0)
  have hd : ∀ r : ℕ, ∑ j ∈ Finset.range (b + 1), d j * (u₀ ^ r) ^ j ∈ Subring.center D := fun r ↦ by
    simp only [d, add_mul, Finset.sum_add_distrib]
    rw [sum_range_ite_eq_mul_pow (by omega), sum_range_ite_eq_mul_pow (by omega),
      sum_range_ite_eq_mul_pow (Nat.lt_succ_self _)]
    have heq : α * (u₀ ^ r) ^ 1 + -q * (u₀ ^ r) ^ a + q * (u₀ ^ r) ^ b =
        α * u₀ ^ r + q * ((u₀ ^ r) ^ b - (u₀ ^ r) ^ a) := by rw [pow_one]; noncomm_ring
    rw [heq]; exact hmem r
  have hb1 : b ≠ 1 := by omega
  simpa [d, hb1, hab.ne'] using
    eq_zero_of_sum_mul_pow_mem_center_of_forall_pow_ne_one hu₀0 hu₀_ord hd (by omega) b.lt_succ_self

private lemma eq_zero_of_pow_char_pow_add_lt_of_finite_center (p : ℕ) [CharP D p] [Fact p.Prime]
    [Finite (Subring.center D)] (h2 : (2 : D) ≠ 0) (hD : ¬ IsMulCommutative D) {i k : ℕ}
    (hik : i < k) {h : D →+ D} (hh : ∀ x : D, x ≠ 0 → h x + x ^ (p ^ i + p ^ k) * h x⁻¹ = 0) :
    h = 0 := by
  by_contra hne; have hab : p ^ i < p ^ k := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hik
  have hpk2 : 2 ≤ p ^ k := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (by omega) p)
  obtain ⟨u₁, hu₁0, hu₁_ord⟩ := exists_ne_zero_forall_pow_ne_one_of_not_isMulCommutative hD
  have hnotZ : ∀ {w : D}, w ≠ 0 → (∀ m : ℕ, 1 ≤ m → w ^ m ≠ 1) → w ∉ Subring.center D :=
    fun {w} hw0 hword hwZ ↦ (infinite_range_pow_of_forall_pow_ne_one hw0 hword)
      ((Set.toFinite (Subring.center D : Set D)).subset
        (by rintro _ ⟨r, rfl⟩; exact (Subring.center D).pow_mem hwZ r))
  have hu₁K : u₁ ∉ skewInvKernelSubfield h2 hh := fun hmem ↦ hnotZ hu₁0 hu₁_ord
    (skewInvKernelSubfield_le_center_of_ne_zero h2 hh hne hmem)
  obtain ⟨g, hg, hgu₁⟩ : ∃ g : D, g ≠ 0 ∧ h (g * u₁ * g⁻¹) ≠ 0 := by
    by_contra! hall; exact hu₁K ((mem_skewInvKernelSubfield_iff h2 hh).mpr hall)
  let u₀ : D := conjRingHom hg u₁; let c₀ : D := u₀ ^ p ^ k - u₀ ^ p ^ i
  have hu₀0 : u₀ ≠ 0 := (map_ne_zero_iff _ (conjRingHom hg).injective).mpr hu₁0
  have hu₀_ord : ∀ m : ℕ, 1 ≤ m → u₀ ^ m ≠ 1 := fun m hm heq ↦
    hu₁_ord m hm ((conjRingHom hg).injective (by rw [map_pow, map_one]; exact heq))
  have hu₀Z : u₀ ^ p ^ k ∉ Subring.center D := hnotZ (pow_ne_zero _ hu₀0) fun m hm ↦ by
    rw [← pow_mul]; exact hu₀_ord _ (Nat.mul_pos (Nat.pow_pos (Fact.out : p.Prime).pos) hm)
  have hu₀_apply : h u₀ ≠ 0 := by simpa [u₀, conjRingHom_apply] using hgu₁
  have hc₀ : c₀ ≠ 0 := pow_ne_pow_of_forall_pow_ne_one hu₀0 hu₀_ord hab
  let s₀ : D := (h u₀)⁻¹ * c₀; let h₀ : D →+ D := (AddMonoidHom.mulRight s₀).comp h
  have hh₀ : ∀ x : D, x ≠ 0 → h₀ x + x ^ (p ^ i + p ^ k) * h₀ x⁻¹ = 0 := fun x hx ↦ by
    simp only [h₀, AddMonoidHom.comp_apply, AddMonoidHom.mulRight_apply]
    linear_combination (norm := noncomm_ring) (hh x hx) * s₀
  let E : Subfield D := Subfield.setCentralizer ({u₀} : Set D)
  have hu₀E : u₀ ∈ E := Subfield.mem_setCentralizer_singleton_self u₀
  have h₀_E : ∀ t ∈ E, h₀ t = t ^ p ^ k - t ^ p ^ i := fun t ht ↦ by
    have hct : Commute u₀ t := Subfield.mem_setCentralizer_iff.mp ht u₀ rfl
    have hmul := congrArg (· * s₀) (pow_sub_pow_mul_apply_eq_of_commute p h2 i k hh hct)
    dsimp only [s₀] at hmul
    have hct' := (hct.symm.pow_left (p ^ k)).sub_left (hct.symm.pow_left (p ^ i))
    have hc_pow := (hct'.pow_right (p ^ k)).sub_right (hct'.pow_right (p ^ i))
    rw [mul_assoc (t ^ p ^ k - t ^ p ^ i), ← mul_assoc (h u₀), mul_inv_cancel₀ hu₀_apply, one_mul,
      hc_pow.eq, mul_assoc c₀] at hmul; exact mul_left_cancel₀ hc₀ hmul
  have : IsMulCommutative E := isMulCommutative_of_pow_char_pow_sub_map_add_of_lt p hik fun x y ↦
    Subtype.ext (by
      have hxy := map_add h₀ x.1 y.1; rw [h₀_E _ (E.add_mem x.2 y.2), h₀_E _ x.2, h₀_E _ y.2] at hxy
      simpa only [Subfield.coe_add, Subfield.coe_sub, SubmonoidClass.coe_pow] using
        (by linear_combination (norm := noncomm_ring) -hxy :
          (x.1 + y.1) ^ p ^ i - (x.1 + y.1) ^ p ^ k =
            x.1 ^ p ^ i - x.1 ^ p ^ k + (y.1 ^ p ^ i - y.1 ^ p ^ k)))
  obtain ⟨σ, hself, hσZ, hσu₀⟩ := exists_ringHom_mul_apply_eq_of_normalized p h2 hik hu₀0 hu₀_ord
    hu₀Z hh₀ h₀_E
  rcases exists_commute_self_mul_of_mul_apply_eq_apply_mul h₀ σ hself hσZ with hall | ⟨c₁, hc₁0,
    hσ_in, hcomm_c₁⟩
  · refine inv_ne_zero hc₀ (eq_zero_of_add_mul_pow_sub_pow_mem_center hu₀0 hu₀_ord hpk2 hab
      (α := 0) fun r ↦ ?_)
    have hcu : Commute c₀⁻¹ u₀ :=
      (((Commute.refl u₀).pow_left (p ^ k)).sub_left ((Commute.refl u₀).pow_left (p ^ i))).inv_left₀
    have hc := ((hcu.pow_right r).pow_right (p ^ k)).sub_right ((hcu.pow_right r).pow_right (p ^ i))
    rw [zero_mul, zero_add, hc.eq, ← h₀_E (u₀ ^ r) (E.pow_mem hu₀E r)]
    refine Subring.mem_center_iff.mpr fun x ↦ ?_
    have hx2 := hall x u₀; rw [show h₀ u₀ = c₀ from h₀_E u₀ hu₀E] at hx2
    have hσx : σ x = c₀⁻¹ * (x * c₀) := by
      simpa only [← mul_assoc, inv_mul_cancel₀ hc₀, one_mul] using (congrArg (c₀⁻¹ * ·) hx2).symm
    simpa only [hσx, mul_assoc, mul_inv_cancel₀ hc₀, mul_one] using
      congrArg (· * c₀⁻¹) (hall x (u₀ ^ r))
  · have hc₁u₀ : Commute c₁ u₀ := by
      rw [Commute, SemiconjBy]; have heq := congrArg (· * c₁) ((hσ_in u₀).symm.trans hσu₀)
      rwa [mul_assoc (c₁ * u₀) c₁⁻¹ c₁, inv_mul_cancel₀ hc₁0, mul_one] at heq
    let φ : D →+ D := (AddMonoidHom.mulRight c₁).comp h₀
    have hc₁_pow : ∀ r : ℕ, Commute c₁ ((u₀ ^ r) ^ p ^ k - (u₀ ^ r) ^ p ^ i) := fun r ↦
      ((hc₁u₀.pow_right r).pow_right _).sub_right ((hc₁u₀.pow_right r).pow_right _)
    rcases forall_mem_center_or_exists_sub_mul_mem_center_of_commute_self φ hcomm_c₁ with hcen |
      ⟨c, _, hc0, hsubZ⟩
    · refine hc₁0 (eq_zero_of_add_mul_pow_sub_pow_mem_center hu₀0 hu₀_ord hpk2 hab (α := 0)
        fun r ↦ ?_)
      rw [zero_mul, zero_add, (hc₁_pow r).eq]
      simpa only [φ, AddMonoidHom.comp_apply, AddMonoidHom.mulRight_apply, h₀_E (u₀ ^ r)
        (E.pow_mem hu₀E r)] using hcen (u₀ ^ r)
    · refine mul_ne_zero hc0 hc₁0 (neg_eq_zero.mp (eq_zero_of_add_mul_pow_sub_pow_mem_center hu₀0
        hu₀_ord hpk2 hab (α := 1) (q := -(c * c₁)) fun r ↦ ?_))
      have hz := hsubZ (u₀ ^ r); simp only [φ, AddMonoidHom.comp_apply,
        AddMonoidHom.mulRight_apply, h₀_E (u₀ ^ r) (E.pow_mem hu₀E r)] at hz
      rwa [show 1 * u₀ ^ r + -(c * c₁) * ((u₀ ^ r) ^ p ^ k - (u₀ ^ r) ^ p ^ i) =
        u₀ ^ r - c * (((u₀ ^ r) ^ p ^ k - (u₀ ^ r) ^ p ^ i) * c₁) by
          linear_combination (norm := noncomm_ring) -c * (hc₁_pow r).eq]

/-- On noncommutative $D$ of prime characteristic $p$ ($(2 : D) \ne 0$), for $i < k$, any
$h : D \to+ D$ with $h(x) + x^{p^i + p^k} h(x^{-1}) = 0$ ($x \ne 0$) satisfies $h = 0$. -/
theorem eq_zero_of_pow_char_pow_add_lt_of_add_pow_mul_inv_of_two_ne_zero (p : ℕ) [CharP D p]
    [Fact p.Prime] (h2 : (2 : D) ≠ 0) (hD : ¬ IsMulCommutative D) {i k : ℕ} (hik : i < k)
    {h : D →+ D} (hh : ∀ x : D, x ≠ 0 → h x + x ^ (p ^ i + p ^ k) * h x⁻¹ = 0) : h = 0 := by
  by_cases hfin : Finite (Subring.center D)
  · exact eq_zero_of_pow_char_pow_add_lt_of_finite_center p h2 hD hik hh
  rw [← not_infinite_iff_finite, not_not] at hfin
  have hab : p ^ i < p ^ k := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hik
  obtain ⟨z₀, hz₀Z, hz₀_ne⟩ : ∃ z₀ ∈ Subring.center D, z₀ ^ p ^ k - z₀ ^ p ^ i ≠ 0 := by
    by_contra! hno
    let d : ℕ → D := fun j ↦ (if j = p ^ i then -1 else 0) + (if j = p ^ k then 1 else 0)
    have hd : ∀ z ∈ (Subring.center D : Set D),
        ∑ j ∈ Finset.range (p ^ k + 1), d j * z ^ j = 0 := fun z hz ↦ by
      simp only [d, add_mul, Finset.sum_add_distrib]
      rw [sum_range_ite_eq_mul_pow (by omega), sum_range_ite_eq_mul_pow (Nat.lt_succ_self _)]
      linear_combination (norm := noncomm_ring) hno z hz
    have h10 := eq_zero_of_sum_mul_pow_eq_zero_of_infinite (Set.infinite_coe_iff.mp hfin)
      (fun a ha _ _ ↦ (Subring.mem_center_iff.mp ha _).symm) hd (Nat.lt_succ_self _)
    simp [d, hab.ne'] at h10
  have hprop : ∀ x : D, (z₀ ^ p ^ k - z₀ ^ p ^ i) * h x = (x ^ p ^ k - x ^ p ^ i) * h z₀ := fun x ↦
    pow_sub_pow_mul_apply_eq_of_commute p h2 i k hh (Subring.mem_center_iff.mp hz₀Z x).symm
  have hz₀_apply : h z₀ = 0 := by
    by_contra hnz; refine hD (isMulCommutative_of_pow_char_pow_sub_map_add_of_lt p hik fun x y ↦
      mul_right_cancel₀ hnz ?_)
    have hxy := hprop (x + y); rw [map_add] at hxy
    linear_combination (norm := noncomm_ring) hxy - hprop x - hprop y
  ext x; exact (mul_eq_zero.mp (by simpa [hz₀_apply] using hprop x)).resolve_left hz₀_ne

/-- On noncommutative $D$ of prime characteristic $p$ ($(2 : D) \ne 0$), for even $n \ge 4$, any
$f : D \to+ D$ with $f(x) = x^n f(x^{-1})$ ($x \ne 0$) satisfies $f = 0$. -/
theorem eq_zero_of_even_of_apply_eq_pow_mul_self_inv_of_two_ne_zero (p : ℕ) [CharP D p]
    [Fact p.Prime] (h2 : (2 : D) ≠ 0) (hD : ¬ IsMulCommutative D) {n : ℕ} (heven : Even n)
    (hn4 : 4 ≤ n) {f : D →+ D} (hf : ∀ x : D, x ≠ 0 → f x = x ^ n * f x⁻¹) : f = 0 := by
  by_cases hex : ∃ i k : ℕ, n = p ^ i + p ^ k
  · rcases hex with ⟨i, k, rfl⟩; rcases le_total i k with hik | hki
    · exact eq_zero_of_pow_char_pow_add_of_apply_eq_pow_mul_self_inv_of_two_ne_zero p h2 hD hik
        (Nat.pos_of_ne_zero fun h ↦ by simp [h, Nat.le_zero.mp (h ▸ hik)] at hn4) hf
    · exact eq_zero_of_pow_char_pow_add_of_apply_eq_pow_mul_self_inv_of_two_ne_zero p h2 hD hki
        (Nat.pos_of_ne_zero fun h ↦ by simp [h, Nat.le_zero.mp (h ▸ hki)] at hn4)
        fun x hx ↦ by rw [add_comm (p ^ k) (p ^ i)]; exact hf x hx
  · exact eq_zero_of_not_pow_add_pow_of_apply_eq_pow_mul_self_inv_of_two_ne_zero p h2 hD heven hn4
      hex hf

/-- On noncommutative $D$ of prime characteristic $p$ ($(2 : D) \ne 0$), for even $n \ge 4$, any
$h : D \to+ D$ with $h(x) + x^n h(x^{-1}) = 0$ ($x \ne 0$) satisfies $h = 0$. -/
theorem eq_zero_of_even_of_add_pow_mul_inv_of_two_ne_zero (p : ℕ) [CharP D p] [Fact p.Prime]
    (h2 : (2 : D) ≠ 0) (hD : ¬ IsMulCommutative D) {n : ℕ} (heven : Even n) (hn4 : 4 ≤ n)
    {h : D →+ D} (hh : ∀ x : D, x ≠ 0 → h x + x ^ n * h x⁻¹ = 0) : h = 0 := by
  by_cases hex : ∃ i k : ℕ, n = p ^ i + p ^ k
  · rcases hex with ⟨i, k, rfl⟩; rcases lt_trichotomy i k with hik | rfl | hki
    · exact eq_zero_of_pow_char_pow_add_lt_of_add_pow_mul_inv_of_two_ne_zero p h2 hD hik hh
    · exact eq_zero_of_two_mul_pow_char_pow_of_add_pow_mul_inv_of_two_ne_zero p h2 hD i hh
    · exact eq_zero_of_pow_char_pow_add_lt_of_add_pow_mul_inv_of_two_ne_zero p h2 hD hki
        fun x hx ↦ by rw [add_comm (p ^ k) (p ^ i)]; exact hh x hx
  · exact eq_zero_of_not_pow_add_pow_of_add_pow_mul_inv_of_two_ne_zero p h2 hD heven hn4 hex hh

/-- On noncommutative $D$ with $(2 : D) \ne 0$, for any $n \in \mathbb{N}$, every $h : D \to+ D$
satisfying $h(x) + x^n h(x^{-1}) = 0$ ($x \ne 0$) satisfies $h = 0$. -/
theorem eq_zero_of_two_ne_zero_of_add_pow_mul_inv (h2 : (2 : D) ≠ 0) (hD : ¬ IsMulCommutative D)
    {n : ℕ} {h : D →+ D} (hh : ∀ x : D, x ≠ 0 → h x + x ^ n * h x⁻¹ = 0) : h = 0 := by
  rcases n.even_or_odd with heven | hodd
  · rcases eq_or_ne n 0 with rfl | hn0
    · exact eq_zero_of_add_apply_inv_eq_zero hD fun x hx ↦ by simpa using hh x hx
    · rcases eq_or_ne n 2 with rfl | hn2
      · exact eq_zero_of_add_sq_mul_inv h2 hD hh
      · have hn4 : 4 ≤ n := by rcases heven with ⟨m, rfl⟩; omega
        obtain ⟨p, _ | ⟨hp, _⟩⟩ := ExpChar.exists D
        · exact eq_zero_of_charZero_of_even_of_add_pow_mul_inv heven hn4 hh
        · have : Fact p.Prime := ⟨hp⟩
          exact eq_zero_of_even_of_add_pow_mul_inv_of_two_ne_zero p h2 hD heven hn4 hh
  · exact eq_zero_of_odd_of_add_pow_mul_inv h2 hodd hh

/-- On a noncommutative division ring $D$ with $(2 : D) \ne 0$, for any $n \ne 2$, every additive
map $f : D \to+ D$ satisfying $f(x) = x^n f(x^{-1})$ for all $x \ne 0$ vanishes identically. -/
theorem eq_zero_of_two_ne_zero_of_apply_eq_pow_mul_self_inv (h2 : (2 : D) ≠ 0)
    (hD : ¬ IsMulCommutative D) {n : ℕ} (hn : n ≠ 2) {f : D →+ D}
    (hf : ∀ x : D, x ≠ 0 → f x = x ^ n * f x⁻¹) : f = 0 := by
  rcases n.even_or_odd with heven | hodd
  · rcases eq_or_ne n 0 with rfl | hn0
    · exact eq_zero_of_apply_eq_self_inv hD fun x hx ↦ by simpa using hf x hx
    · have hn4 : 4 ≤ n := by rcases heven with ⟨m, rfl⟩; omega
      obtain ⟨p, _ | ⟨hp, _⟩⟩ := ExpChar.exists D
      · exact eq_zero_of_charZero_of_even_of_apply_eq_pow_mul_self_inv heven hn4 hf
      · have : Fact p.Prime := ⟨hp⟩
        exact eq_zero_of_even_of_apply_eq_pow_mul_self_inv_of_two_ne_zero p h2 hD heven hn4 hf
  · exact eq_zero_of_odd_of_apply_eq_pow_mul_inv h2 hodd hf

/-- On noncommutative $D$ with $(2 : D) \ne 0$, for any $n \in \mathbb{N}$, every $f : D \to+ D$
satisfying $f(x) = x^n f(x^{-1})$ ($x \ne 0$) satisfies $f(x) = x f(1)$ for all $x \in D$. -/
theorem apply_eq_mul_apply_one_of_two_ne_zero_of_apply_eq_pow_mul_self_inv (h2 : (2 : D) ≠ 0)
    (hD : ¬ IsMulCommutative D) {n : ℕ} {f : D →+ D} (hf : ∀ x : D, x ≠ 0 → f x = x ^ n * f x⁻¹)
    (x : D) : f x = x * f 1 := by
  rcases eq_or_ne n 2 with rfl | hn2
  · exact apply_eq_mul_apply_one_of_apply_eq_sq_mul_self_inv h2 hf x
  · rw [eq_zero_of_two_ne_zero_of_apply_eq_pow_mul_self_inv h2 hD hn2 hf]; simp

/-- On noncommutative $D$ with $(2 : D) \ne 0$, for any $n \in \mathbb{N}$, any $f, g : D \to+ D$
satisfying $f(x) = x^n g(x^{-1})$ ($x \ne 0$) satisfy $f = g$. -/
theorem eq_of_two_ne_zero_of_apply_eq_pow_mul_inv (h2 : (2 : D) ≠ 0) (hD : ¬ IsMulCommutative D)
    {n : ℕ} {f g : D →+ D} (hfg : ∀ x : D, x ≠ 0 → f x = x ^ n * g x⁻¹) : f = g :=
  sub_eq_zero.mp (eq_zero_of_two_ne_zero_of_add_pow_mul_inv h2 hD fun _ hx ↦
    sub_apply_add_pow_mul_inv_eq_zero hfg hx)

/-- On a noncommutative division ring $D$ with $(2 : D) \ne 0$, if $n \ne 2$ and $f, g : D \to+ D$
satisfy $f(x) = x^n g(x^{-1})$ for all $x \ne 0$, then $f = 0$. -/
theorem eq_zero_of_two_ne_zero_of_apply_eq_pow_mul_inv_left (h2 : (2 : D) ≠ 0)
    (hD : ¬ IsMulCommutative D) {n : ℕ} (hn : n ≠ 2) {f g : D →+ D}
    (hfg : ∀ x : D, x ≠ 0 → f x = x ^ n * g x⁻¹) : f = 0 :=
  eq_zero_of_two_ne_zero_of_apply_eq_pow_mul_self_inv h2 hD hn fun x hx ↦
    (eq_of_two_ne_zero_of_apply_eq_pow_mul_inv h2 hD hfg).symm ▸ hfg x hx

/-- On a noncommutative division ring $D$ with $(2 : D) \ne 0$, if $n \ne 2$ and $f, g : D \to+ D$
satisfy $f(x) = x^n g(x^{-1})$ for all $x \ne 0$, then $g = 0$. -/
theorem eq_zero_of_two_ne_zero_of_apply_eq_pow_mul_inv_right (h2 : (2 : D) ≠ 0)
    (hD : ¬ IsMulCommutative D) {n : ℕ} (hn : n ≠ 2) {f g : D →+ D}
    (hfg : ∀ x : D, x ≠ 0 → f x = x ^ n * g x⁻¹) : g = 0 :=
  (eq_of_two_ne_zero_of_apply_eq_pow_mul_inv h2 hD hfg).symm.trans
    (eq_zero_of_two_ne_zero_of_apply_eq_pow_mul_inv_left h2 hD hn hfg)

/-- On noncommutative $D$ with $(2 : D) \ne 0$, for any $n \in \mathbb{N}$, $f(x) = x^n g(x^{-1})$
($x \ne 0$) for $f, g : D \to+ D$ implies $f(x) = x f(1)$ for all $x \in D$. -/
theorem apply_eq_mul_apply_one_of_two_ne_zero_of_apply_eq_pow_mul_inv_left (h2 : (2 : D) ≠ 0)
    (hD : ¬ IsMulCommutative D) {n : ℕ} {f g : D →+ D}
    (hfg : ∀ x : D, x ≠ 0 → f x = x ^ n * g x⁻¹) (x : D) : f x = x * f 1 :=
  apply_eq_mul_apply_one_of_two_ne_zero_of_apply_eq_pow_mul_self_inv h2 hD
    (fun y hy ↦ (eq_of_two_ne_zero_of_apply_eq_pow_mul_inv h2 hD hfg).symm ▸ hfg y hy) x

/-- On noncommutative $D$ with $(2 : D) \ne 0$, for any $n \in \mathbb{N}$, $f(x) = x^n g(x^{-1})$
($x \ne 0$) for $f, g : D \to+ D$ implies $g(x) = x g(1)$ for all $x \in D$. -/
theorem apply_eq_mul_apply_one_of_two_ne_zero_of_apply_eq_pow_mul_inv_right (h2 : (2 : D) ≠ 0)
    (hD : ¬ IsMulCommutative D) {n : ℕ} {f g : D →+ D}
    (hfg : ∀ x : D, x ≠ 0 → f x = x ^ n * g x⁻¹) (x : D) : g x = x * g 1 :=
  apply_eq_mul_apply_one_of_two_ne_zero_of_apply_eq_pow_mul_inv_left h2 hD
    (fun _ hx ↦ symm_of_apply_eq_pow_mul_inv hfg hx) x
end DivisionRing
end OddPrimeAndCharNeTwoClassification

section CharNeTwoWitnesses
open scoped Polynomial
namespace DivisionRing
/-- On `Quaternion ℝ`, for any $n \ne 2$, every pair of additive endomorphisms $f, g$ satisfying
$f(x) = x^n g(x^{-1})$ for all $x \ne 0$ satisfies $f = 0$. -/
theorem quaternion_eq_zero_of_apply_eq_pow_mul_inv_of_ne_two {n : ℕ} (hn : n ≠ 2)
    {f g : Quaternion ℝ →+ Quaternion ℝ} (hfg : ∀ x : Quaternion ℝ, x ≠ 0 → f x = x ^ n * g x⁻¹) :
    f = 0 := eq_zero_of_two_ne_zero_of_apply_eq_pow_mul_inv_left
    (fun h0 ↦ (by norm_num : (1 : ℝ) + 1 ≠ 0)
      (by simpa [← one_add_one_eq_two] using congrArg (·.re) h0))
    (not_isMulCommutative_quaternion (by norm_num : (2 : ℝ) ≠ 0)) hn hfg

/-- The Frobenius-difference additive endomorphism $x \mapsto x^3 - x$ on $\mathbb{F}_3(X)$. -/
noncomputable def ratFuncZModThreeSkewAddHom : RatFunc (ZMod 3) →+ RatFunc (ZMod 3) :=
  (frobenius (RatFunc (ZMod 3)) 3).toAddMonoidHom - AddMonoidHom.id (RatFunc (ZMod 3))

/-- Definitional unfolding of `DivisionRing.ratFuncZModThreeSkewAddHom`. -/
lemma ratFuncZModThreeSkewAddHom_def :
    ratFuncZModThreeSkewAddHom = (frobenius (RatFunc (ZMod 3)) 3).toAddMonoidHom -
      AddMonoidHom.id (RatFunc (ZMod 3)) := rfl

/-- Evaluating `DivisionRing.ratFuncZModThreeSkewAddHom` at $x$ yields $x^3 - x$. -/
@[simp, defeq, grind =] lemma ratFuncZModThreeSkewAddHom_apply (x : RatFunc (ZMod 3)) :
    ratFuncZModThreeSkewAddHom x = x ^ 3 - x := rfl

/-- On $\mathbb{F}_3(X)$, `DivisionRing.ratFuncZModThreeSkewAddHom` satisfies
$h(x) + x^4 h(x^{-1}) = 0$ for every nonzero $x \in \mathbb{F}_3(X)$. -/
theorem ratFuncZModThreeSkewAddHom_add_pow_four_mul_inv {x : RatFunc (ZMod 3)} (hx : x ≠ 0) :
    ratFuncZModThreeSkewAddHom x + x ^ 4 * ratFuncZModThreeSkewAddHom x⁻¹ = 0 := by
  simp only [ratFuncZModThreeSkewAddHom_apply, inv_pow, mul_sub]
  rw [show x ^ 4 * (x ^ 3)⁻¹ = x by
      rw [(by ring : x ^ 4 = x * x ^ 3), mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hx), mul_one],
    show x ^ 4 * x⁻¹ = x ^ 3 by
      rw [(by ring : x ^ 4 = x ^ 3 * x), mul_assoc, mul_inv_cancel₀ hx, mul_one]]; abel

/-- On $\mathbb{F}_3(X)$, `DivisionRing.ratFuncZModThreeSkewAddHom` is nonzero. -/
theorem ratFuncZModThreeSkewAddHom_ne_zero : ratFuncZModThreeSkewAddHom ≠ 0 := by
  intro h; have hX := DFunLike.congr_fun h (algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)) Polynomial.X)
  rw [ratFuncZModThreeSkewAddHom_apply, AddMonoidHom.zero_apply, sub_eq_zero, ← map_pow] at hX
  have hdeg := congrArg Polynomial.natDegree (FaithfulSMul.algebraMap_injective (ZMod 3)[X]
    (RatFunc (ZMod 3)) hX); simp at hdeg
end DivisionRing
end CharNeTwoWitnesses
