module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.OrderOfElement

import PaperLib.NumberTheory.Cyclotomic.Zsigmondy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Data.ZMod.OrderOf

/-!
# Inductive Zsigmondy Lifting for Exponential Congruences

This module formalizes inductive multiplicative-order lifting via Zsigmondy primitive prime
divisors (the Kiss--Phong lifting lemmas) under standard Lean axioms.

Given a base $a > 1$, an integer shift $k \in \mathbb{Z}$, and an initial modulus $m \ge 1$
coprime to $a$ such that $m - k > 1$, $\mathrm{ord}_m(a) \mid m - k$,
$\mathrm{ord}_m(a) < m - k$, and $(a, m - k)$ avoids the Zsigmondy exceptional pairs
$(2^i - 1, 2)$ and $(2, 6)$, repeatedly adjoining a Zsigmondy prime $p$ for $(a, m - k)$ preserves
the lifting invariants while strictly enlarging $m$ and keeping $(a, m p - k)$ non-exceptional.
Iterating this step produces infinitely many composite integers $n > \max(k, 0)$ satisfying
$a^{n - k} \equiv 1 \pmod n$, together with the specialized positive-shift ($k > 0$) forms.

## Main declarations

- `Nat.infinite_composite_pow_sub_intCast_modEq_one_of_orderOf_dvd_lt`: generalized Kiss--Phong
  lifting lemma producing infinitely many composite $n > \max(k, 0)$ with
  $a^{n - k} \equiv 1 \pmod n$ for $k \in \mathbb{Z}$.
- `Nat.infinite_pow_sub_intCast_modEq_one_of_orderOf_dvd_lt`: generalized Kiss--Phong lifting
  lemma for $n > \max(k, 0)$ and $k \in \mathbb{Z}$.
- `Nat.infinite_composite_pow_sub_modEq_one_of_orderOf_dvd_lt`: positive-shift ($k > 0$)
  Kiss--Phong lifting lemma producing infinitely many composite $n > k$ with
  $a^{n - k} \equiv 1 \pmod n$.
- `Nat.infinite_pow_sub_modEq_one_of_orderOf_dvd_lt`: positive-shift ($k > 0$) Kiss--Phong
  lifting lemma for $n > k$.
-/

public section

namespace Nat

private lemma infinite_of_forall_exists_gt {S : Set ℕ} (h : ∀ B : ℕ, ∃ n ∈ S, B < n) :
    S.Infinite := by
  by_contra hfin
  obtain ⟨B, hB⟩ := (Set.not_infinite.mp hfin).bddAbove
  obtain ⟨n, hn, hlt⟩ := h B
  exact absurd (hB hn) (not_le_of_gt hlt)

private lemma infinite_mono {S T : Set ℕ} (hS : S.Infinite) (hsub : ∀ n, n ∈ S → n ∈ T) :
    T.Infinite :=
  hS.mono hsub

private lemma orderOf_natCast_mul_of_coprime {m p : ℕ} (hcop : m.Coprime p) (a : ℕ) :
    orderOf (a : ZMod (m * p)) = Nat.lcm (orderOf (a : ZMod m)) (orderOf (a : ZMod p)) := by
  have hiff : ∀ k : ℕ, orderOf (a : ZMod (m * p)) ∣ k ↔
      Nat.lcm (orderOf (a : ZMod m)) (orderOf (a : ZMod p)) ∣ k := fun k ↦ by
    rw [orderOf_dvd_iff_pow_eq_one, Nat.lcm_dvd_iff, orderOf_dvd_iff_pow_eq_one,
      orderOf_dvd_iff_pow_eq_one, ← (ZMod.chineseRemainder hcop).injective.eq_iff,
      map_pow, map_natCast, map_one, Prod.ext_iff]
    rfl
  exact Nat.dvd_antisymm ((hiff _).mpr dvd_rfl) ((hiff _).mp dvd_rfl)

private def IsKissSeed (a : ℕ) (k : ℤ) (m : ℕ) : Prop :=
  1 < a ∧ 1 ≤ m ∧ 1 < (m : ℤ) - k ∧ a.Coprime m ∧
    (orderOf (a : ZMod m) : ℤ) ∣ (m : ℤ) - k ∧
    (orderOf (a : ZMod m) : ℤ) < (m : ℤ) - k ∧
    ¬ (((m : ℤ) - k = 2 ∧ ∃ i : ℕ, a + 1 = 2 ^ i) ∨ ((m : ℤ) - k = 6 ∧ a = 2))

private lemma modEq_one_of_isKissSeed {a n : ℕ} {k : ℤ} (h : IsKissSeed a k n) :
    (a : ℤ) ^ ((n : ℤ) - k).toNat ≡ 1 [ZMOD (n : ℤ)] := by
  rcases h with ⟨-, -, hnk, -, hdvd, -, -⟩
  set e : ℕ := ((n : ℤ) - k).toNat
  have he_cast : (e : ℤ) = (n : ℤ) - k := Int.toNat_of_nonneg (by omega)
  have hord_dvd : orderOf (a : ZMod n) ∣ e := Int.natCast_dvd_natCast.mp (he_cast ▸ hdvd)
  have hzmod : ((a ^ e : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
    rw [Nat.cast_pow, Nat.cast_one]
    exact orderOf_dvd_iff_pow_eq_one.mp hord_dvd
  simpa using Int.natCast_modEq_iff.mpr ((ZMod.natCast_eq_natCast_iff _ _ _).mp hzmod)

private lemma isKissSeed_step {a m : ℕ} {k : ℤ} (h : IsKissSeed a k m) :
    ∃ p : ℕ, p.Prime ∧ IsKissSeed a k (m * p) := by
  rcases h with ⟨ha, hm, hmk, hcop, hdvd, hlt, hne⟩
  set N : ℕ := ((m : ℤ) - k).toNat
  have hN_cast : (N : ℤ) = (m : ℤ) - k := Int.toNat_of_nonneg (by omega)
  have hN_gt1 : 1 < N := by omega
  obtain ⟨p, hp⟩ : ∃ p : ℕ, IsZsigmondyPrime a N p := by
    rw [exists_isZsigmondyPrime_iff ha hN_gt1]
    rintro (⟨hN2, i, _, ha_eq⟩ | ⟨hN6, ha2⟩)
    · have h1i : 1 ≤ 2 ^ i := Nat.one_le_two_pow
      exact hne (Or.inl ⟨by omega, i, by omega⟩)
    · exact hne (Or.inr ⟨by omega, ha2⟩)
  have hp_prime : p.Prime := hp.prime
  have hord_p : orderOf (a : ZMod p) = N := hp.orderOf_eq
  have hord_m_dvd_N : orderOf (a : ZMod m) ∣ N := Int.natCast_dvd_natCast.mp (hN_cast ▸ hdvd)
  have hord_m_pos : 0 < orderOf (a : ZMod m) := Nat.pos_of_dvd_of_pos hord_m_dvd_N (by omega)
  have hpm : ¬ p ∣ m := fun hdiv ↦ by
    have hle := Nat.le_of_dvd hord_m_pos
      (hord_p ▸ ZMod.orderOf_natCast_dvd_orderOf_natCast hdiv a)
    omega
  have hcop_mp : m.Coprime p := (hp_prime.coprime_iff_not_dvd.mpr hpm).symm
  have hcop_ap : a.Coprime p := (hp_prime.coprime_iff_not_dvd.mpr hp.not_dvd_base).symm
  have hord_mp : orderOf (a : ZMod (m * p)) = N := by
    rw [orderOf_natCast_mul_of_coprime hcop_mp, hord_p, Nat.lcm_eq_right hord_m_dvd_N]
  have hN_dvd_p1 : (N : ℤ) ∣ (p : ℤ) - 1 := by
    simpa [Int.ofNat_sub hp_prime.one_lt.le] using Int.natCast_dvd_natCast.mpr hp.dvd_sub_one
  have hmp_sub : ((m * p : ℕ) : ℤ) - k = (m : ℤ) * ((p : ℤ) - 1) + (N : ℤ) := by
    push_cast; linarith
  have hdvd' : (orderOf (a : ZMod (m * p)) : ℤ) ∣ ((m * p : ℕ) : ℤ) - k := by
    rw [hord_mp, hmp_sub]
    exact dvd_add (dvd_mul_of_dvd_right hN_dvd_p1 _) dvd_rfl
  have hp_gt_N : N < p := hp.lt_prime
  have hN_ge2 : (2 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN_gt1
  have h2N_le : 2 * (N : ℤ) ≤ ((m * p : ℕ) : ℤ) - k := by
    rw [hmp_sub]
    have hm_ge1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    have hp1_ge : (N : ℤ) ≤ (p : ℤ) - 1 := by omega
    nlinarith
  refine ⟨p, hp_prime, ha, Nat.mul_pos hm hp_prime.pos, by linarith, hcop.mul_right hcop_ap,
    hdvd', by rw [hord_mp]; linarith, ?_⟩
  rintro (⟨h2, -⟩ | ⟨h6, ha2⟩)
  · linarith
  · have hN_cases : N = 2 ∨ N = 3 := by omega
    subst ha2
    rcases hN_cases with hN2 | hN3
    · have hp_dvd3 : p ∣ 3 := by simpa [hN2] using hp.dvd
      have hp3 : p = 3 := ((Nat.dvd_prime prime_three).mp hp_dvd3).resolve_left hp_prime.ne_one
      rw [hmp_sub, hp3, hN2] at h6
      have hm2 : m = 2 := by omega
      rw [hm2] at hcop; exact absurd hcop (by norm_num)
    · have hp_dvd7 : p ∣ 7 := by simpa [hN3] using hp.dvd
      have hp7 : p = 7 :=
        ((Nat.dvd_prime (by decide)).mp hp_dvd7).resolve_left hp_prime.ne_one
      rw [hmp_sub, hp7, hN3] at h6; omega

/-- Generalized Kiss--Phong lifting lemma (composite form): if $a > 1$, $m \ge 1$,
$k \in \mathbb{Z}$, $m - k > 1$, $\gcd(a, m) = 1$, $\mathrm{ord}_m(a) \mid m - k$,
$\mathrm{ord}_m(a) < m - k$, and neither $(m - k = 2 \wedge \exists i, a + 1 = 2^i)$ nor
$(m - k = 6 \wedge a = 2)$, then there are infinitely many composite integers $n > \max(k, 0)$
satisfying $a^{n - k} \equiv 1 \pmod n$. -/
theorem infinite_composite_pow_sub_intCast_modEq_one_of_orderOf_dvd_lt {a m : ℕ} {k : ℤ}
    (ha : 1 < a) (hm : 1 ≤ m) (hmk : 1 < (m : ℤ) - k) (hcop : a.Coprime m)
    (hdvd : (orderOf (a : ZMod m) : ℤ) ∣ (m : ℤ) - k)
    (hlt : (orderOf (a : ZMod m) : ℤ) < (m : ℤ) - k)
    (hne : ¬ (((m : ℤ) - k = 2 ∧ ∃ i : ℕ, a + 1 = 2 ^ i) ∨
      ((m : ℤ) - k = 6 ∧ a = 2))) :
    {n : ℕ | max k 0 < (n : ℤ) ∧ 1 < n ∧ ¬ n.Prime ∧
      (a : ℤ) ^ ((n : ℤ) - k).toNat ≡ 1 [ZMOD (n : ℤ)]}.Infinite := by
  obtain ⟨p₀, hp₀, hseed1⟩ := isKissSeed_step ⟨ha, hm, hmk, hcop, hdvd, hlt, hne⟩
  have hm1_gt1 : 1 < m * p₀ := by nlinarith [hp₀.two_le]
  have hex_gt : ∀ B : ℕ, ∃ n : ℕ, B < n ∧ 1 < n ∧ ¬ n.Prime ∧ IsKissSeed a k n := fun B ↦ by
    induction B with
    | zero =>
      obtain ⟨p, hp, hseed2⟩ := isKissSeed_step hseed1
      have hgt1 : 1 < m * p₀ * p := by nlinarith [hp.two_le]
      exact ⟨m * p₀ * p, by omega, hgt1, Nat.not_prime_mul hm1_gt1.ne' hp.ne_one, hseed2⟩
    | succ B ih =>
      obtain ⟨n₀, hn₀_gt, hn₀_1, -, hseed_n₀⟩ := ih
      obtain ⟨p, hp, hseed_np⟩ := isKissSeed_step hseed_n₀
      have hgt : B + 1 < n₀ * p := by nlinarith [hp.two_le]
      exact ⟨n₀ * p, hgt, by omega, Nat.not_prime_mul hn₀_1.ne' hp.ne_one, hseed_np⟩
  refine infinite_of_forall_exists_gt fun B ↦ ?_
  obtain ⟨n, hn_gt, hn1, hn_comp, hseed_n⟩ := hex_gt (max B (max k 0).toNat)
  have hB_lt : B < n := lt_of_le_of_lt (le_max_left _ _) hn_gt
  have hk_lt : max k 0 < (n : ℤ) := by
    have hle : (max k 0).toNat < n := lt_of_le_of_lt (le_max_right _ _) hn_gt
    omega
  exact ⟨n, ⟨hk_lt, hn1, hn_comp, modEq_one_of_isKissSeed hseed_n⟩, hB_lt⟩

/-- Generalized Kiss--Phong lifting lemma: if $a > 1$, $m \ge 1$, $k \in \mathbb{Z}$, $m - k > 1$,
$\gcd(a, m) = 1$, $\mathrm{ord}_m(a) \mid m - k$, $\mathrm{ord}_m(a) < m - k$, and neither
$(m - k = 2 \wedge \exists i, a + 1 = 2^i)$ nor $(m - k = 6 \wedge a = 2)$, then there are
infinitely many integers $n > \max(k, 0)$ satisfying $a^{n - k} \equiv 1 \pmod n$. -/
theorem infinite_pow_sub_intCast_modEq_one_of_orderOf_dvd_lt {a m : ℕ} {k : ℤ}
    (ha : 1 < a) (hm : 1 ≤ m) (hmk : 1 < (m : ℤ) - k) (hcop : a.Coprime m)
    (hdvd : (orderOf (a : ZMod m) : ℤ) ∣ (m : ℤ) - k)
    (hlt : (orderOf (a : ZMod m) : ℤ) < (m : ℤ) - k)
    (hne : ¬ (((m : ℤ) - k = 2 ∧ ∃ i : ℕ, a + 1 = 2 ^ i) ∨
      ((m : ℤ) - k = 6 ∧ a = 2))) :
    {n : ℕ | max k 0 < (n : ℤ) ∧
      (a : ℤ) ^ ((n : ℤ) - k).toNat ≡ 1 [ZMOD (n : ℤ)]}.Infinite :=
  infinite_mono
    (infinite_composite_pow_sub_intCast_modEq_one_of_orderOf_dvd_lt ha hm hmk hcop hdvd hlt hne)
    fun _ ⟨h1, _, _, h4⟩ ↦ ⟨h1, h4⟩

/-- Kiss--Phong lifting lemma for positive shifts (composite form): for $a > 1$, $k > 0$, and
$m > k + 1$ with $\gcd(a, m) = 1$, $\mathrm{ord}_m(a) \mid m - k$, $\mathrm{ord}_m(a) < m - k$,
and neither $(m - k = 2 \wedge \exists i, a + 1 = 2^i)$ nor $(m - k = 6 \wedge a = 2)$, there are
infinitely many composite integers $n > k$ satisfying $a^{n - k} \equiv 1 \pmod n$. -/
theorem infinite_composite_pow_sub_modEq_one_of_orderOf_dvd_lt {a k m : ℕ}
    (ha : 1 < a) (hk : 0 < k) (hmk : k + 1 < m) (hcop : a.Coprime m)
    (hdvd : orderOf (a : ZMod m) ∣ m - k) (hlt : orderOf (a : ZMod m) < m - k)
    (hne : ¬ ((m - k = 2 ∧ ∃ i : ℕ, a + 1 = 2 ^ i) ∨ (m - k = 6 ∧ a = 2))) :
    {n : ℕ | k < n ∧ ¬ n.Prime ∧ a ^ (n - k) ≡ 1 [MOD n]}.Infinite := by
  have hsub : ((m - k : ℕ) : ℤ) = (m : ℤ) - (k : ℤ) := Int.ofNat_sub (by omega)
  have hinf := infinite_composite_pow_sub_intCast_modEq_one_of_orderOf_dvd_lt
    (k := (k : ℤ)) ha (by omega) (by omega) hcop
    (hsub ▸ Int.natCast_dvd_natCast.mpr hdvd) (by omega)
    (fun h ↦ hne (h.imp (fun ⟨h2, hi⟩ ↦ ⟨by omega, hi⟩)
      (fun ⟨h6, ha2⟩ ↦ ⟨by omega, ha2⟩)))
  refine infinite_mono hinf fun n ⟨hkn, _, hnp, hmod⟩ ↦ ?_
  have he : ((n : ℤ) - (k : ℤ)).toNat = n - k := by omega
  rw [he] at hmod
  exact ⟨by omega, hnp, Int.natCast_modEq_iff.mp (by simpa using hmod)⟩

/-- Kiss--Phong lifting lemma for positive shifts: for $a > 1$, $k > 0$, and $m > k + 1$ with
$\gcd(a, m) = 1$, $\mathrm{ord}_m(a) \mid m - k$, $\mathrm{ord}_m(a) < m - k$, and neither
$(m - k = 2 \wedge \exists i, a + 1 = 2^i)$ nor $(m - k = 6 \wedge a = 2)$, there are infinitely
many integers $n > k$ satisfying $a^{n - k} \equiv 1 \pmod n$. -/
theorem infinite_pow_sub_modEq_one_of_orderOf_dvd_lt {a k m : ℕ}
    (ha : 1 < a) (hk : 0 < k) (hmk : k + 1 < m) (hcop : a.Coprime m)
    (hdvd : orderOf (a : ZMod m) ∣ m - k) (hlt : orderOf (a : ZMod m) < m - k)
    (hne : ¬ ((m - k = 2 ∧ ∃ i : ℕ, a + 1 = 2 ^ i) ∨ (m - k = 6 ∧ a = 2))) :
    {n : ℕ | k < n ∧ a ^ (n - k) ≡ 1 [MOD n]}.Infinite :=
  infinite_mono (infinite_composite_pow_sub_modEq_one_of_orderOf_dvd_lt ha hk hmk hcop hdvd hlt hne)
    fun _ ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩

end Nat
