/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import PaperLib.NumberTheory.Iwasawa.KatoSelmer.RohrlichCyclotomic

import Mathlib.GroupTheory.Exponent
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.NumberTheory.DirichletCharacter.GaussSum

/-!
# Twisted Prime-Power Kloosterman Sums and Primitive Cyclotomic Gauss-Sum Averages

Under strictly standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), this module
establishes elementary all-prime (including $p = 2$) square-root
cancellation for twisted prime-power Kloosterman sums and primitive cyclotomic Gauss-sum averages
(Rohrlich 1984; Iwaniec–Kowalski, Lemma 12.2):

1. **Square roots of unity modulo prime powers**: for EVERY prime $p$ (including $p = 2$) and
   every $r \ge 1$, the equation $u^2 = 1$ (hence also $a u^2 = b$ for units $a, b$) has at most
   $4$ solutions in $(\mathbb{Z}/p^r\mathbb{Z})^\times$.
2. **Stationary-phase bound for character-twisted prime-power Kloosterman sums**
   (`twistedPrimePowKloostermanSum`, `norm_twistedPrimePowKloostermanSum_le`): for any prime $p$,
   character $\eta \bmod p^e$, depth $m \ge \max(2, 2 e)$, and units
   $a, b \in \mathbb{Z}/p^m\mathbb{Z}$,
   fiberwise decomposition over $(\mathbb{Z}/p^{\lceil m/2\rceil}\mathbb{Z})^\times$ yields
   $$\|K_{\tilde{\eta}}(a, b; p^m)\| \le 4 \sqrt{p} \sqrt{p^m}.$$
3. **Primitive cyclotomic double Gauss-sum average** (`primitive_average_twistedGauss_norm_le`):
   expanding $\tau(\psi)\,\tau(\psi\tilde{\eta})$ and applying primitive character orthogonality
   modulo $p^m$ (where the imprimitive level-$p^{m-1}$ contribution vanishes identically by
   additive-character shifting) yields
   $$\left\|\frac{1}{\varphi^*(p^m)} \sum_{\substack{\psi \bmod p^m \\ \psi \text{ prim}}}
     \psi(N_0)\,\psi^{-1}(n)\,\eta(n)^{-1}\,\frac{\tau(\psi)\,\tau(\psi\tilde{\eta})}{p^m}\right\|
     \le \frac{8 \sqrt{p}}{\sqrt{p^m}}$$
   for all $n \in \mathbb{N}$ and $\gcd(N_0, p) = 1$.

## Main declarations

* `twistedPrimePowKloostermanSum`
* `norm_twistedPrimePowKloostermanSum_le`
* `primitiveCharactersPrimePow`
* `mem_primitiveCharactersPrimePow`
* `sum_primitive_dirichletCharacter_primePow`
* `card_primitive_dirichletCharacter_primePow`
* `primitive_average_twistedGauss_norm_le`
-/

public section
noncomputable section

open AddChar Complex DirichletCharacter Finset PaperLib.NumberTheory.Iwasawa.KatoSelmer ZMod
open scoped BigOperators Real

namespace PaperLib.NumberTheory.Iwasawa.KatoCohortAssembly

/-! ### 1. Counting Solutions to $a u^2 = b$ in $(\mathbb{Z}/p^r\mathbb{Z})^\times$ -/

section UnitSquares

private lemma unit_sq_eq_one_odd_prime {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (u : (ZMod (p ^ r))ˣ) (hsq : u ^ 2 = 1) : u = 1 ∨ u = -1 := by
  have hval : ((u : ZMod (p ^ r)) - 1) * ((u : ZMod (p ^ r)) + 1) = 0 := by
    have h1 : (u : ZMod (p ^ r)) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, hsq, Units.val_one]
    linear_combination h1
  obtain ⟨x, hx⟩ := ZMod.intCast_surjective (u : ZMod (p ^ r))
  have hdvd : ((p ^ r : ℕ) : ℤ) ∣ (x - 1) * (x + 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [hx]
    exact hval
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnot_both : ¬ ((p : ℤ) ∣ x - 1 ∧ (p : ℤ) ∣ x + 1) := by
    rintro ⟨h1, h2⟩
    have h2dvd : (p : ℤ) ∣ 2 := by
      have := dvd_sub h2 h1
      rwa [show x + 1 - (x - 1) = 2 by ring] at this
    have hp_dvd_2 : p ∣ 2 := Int.ofNat_dvd.mp h2dvd
    have := Nat.le_of_dvd zero_lt_two hp_dvd_2
    have := hp.two_le
    omega
  have hsplit : ((p ^ r : ℕ) : ℤ) ∣ x - 1 ∨ ((p ^ r : ℕ) : ℤ) ∣ x + 1 := by
    by_cases h1 : (p : ℤ) ∣ x - 1
    · left
      have hcop : IsCoprime ((p ^ r : ℕ) : ℤ) (x + 1) := by
        rw [Nat.cast_pow]
        exact (hpr.coprime_iff_not_dvd.mpr fun h2 ↦ hnot_both ⟨h1, h2⟩).pow_left
      exact hcop.dvd_of_dvd_mul_right hdvd
    · right
      have hcop : IsCoprime ((p ^ r : ℕ) : ℤ) (x - 1) := by
        rw [Nat.cast_pow]
        exact (hpr.coprime_iff_not_dvd.mpr h1).pow_left
      exact hcop.dvd_of_dvd_mul_left hdvd
  rcases hsplit with h1 | h2
  · left
    apply Units.ext
    rw [Units.val_one, ← hx]
    have h0 : ((x - 1 : ℤ) : ZMod (p ^ r)) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h1
    push_cast at h0
    exact sub_eq_zero.mp h0
  · right
    apply Units.ext
    rw [Units.val_neg, Units.val_one, ← hx]
    have h0 : ((x + 1 : ℤ) : ZMod (p ^ r)) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h2
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0

private def dyadicHalfShift {r : ℕ} (hr : 3 ≤ r) : (ZMod (2 ^ r))ˣ :=
  have h0 : ((2 ^ (2 * (r - 1)) : ℕ) : ZMod (2 ^ r)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow 2 (by omega))
  have hsq : (1 + (2 ^ (r - 1) : ZMod (2 ^ r))) * (1 + (2 ^ (r - 1) : ZMod (2 ^ r))) = 1 := by
    calc _ = 1 + ((2 ^ r : ℕ) : ZMod (2 ^ r)) +
          ((2 ^ (2 * (r - 1)) : ℕ) : ZMod (2 ^ r)) := by
          push_cast
          rw [show 2 * (r - 1) = (r - 1) * 2 by ring, pow_mul, sq]
          have h2 : (2 : ZMod (2 ^ r)) * (2 : ZMod (2 ^ r)) ^ (r - 1) =
              (2 : ZMod (2 ^ r)) ^ r := by
            rw [← pow_succ', show r - 1 + 1 = r by omega]
          linear_combination h2
      _ = 1 := by rw [ZMod.natCast_self, h0, add_zero, add_zero]
  ⟨1 + (2 ^ (r - 1) : ZMod (2 ^ r)), 1 + (2 ^ (r - 1) : ZMod (2 ^ r)), hsq, hsq⟩

private lemma unit_sq_eq_one_two_pow {r : ℕ} (hr : 3 ≤ r) (u : (ZMod (2 ^ r))ˣ)
    (hsq : u ^ 2 = 1) :
    u = 1 ∨ u = dyadicHalfShift hr ∨ u = -1 ∨ u = -dyadicHalfShift hr := by
  have _ : NeZero (2 ^ r) := ⟨pow_ne_zero r two_ne_zero⟩
  have hsq' : (u : ZMod (2 ^ r)) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, hsq, Units.val_one]
  let x := (u : ZMod (2 ^ r)).val
  have hxlt : x < 2 ^ r := ZMod.val_lt _
  have hxodd : Odd x := Nat.odd_iff.mpr (by
    have := (ZMod.val_coe_unit_coprime u).coprime_dvd_right (dvd_pow_self 2 (by omega : r ≠ 0))
    rwa [Nat.coprime_two_right, Nat.odd_iff] at this)
  have hdvd : 2 ^ r ∣ (x - 1) * (x + 1) := (ZMod.natCast_eq_zero_iff _ _).mp (by
    rw [Nat.cast_mul, Nat.cast_sub hxodd.pos, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    linear_combination hsq')
  obtain ⟨m, hm⟩ : 2 ∣ x - 1 := by obtain ⟨k, hk⟩ := hxodd; exact ⟨k, by omega⟩
  have hx_pos : 1 ≤ x := hxodd.pos
  have hm1 : x + 1 = 2 * (m + 1) := by omega
  have hdvd' : 2 ^ (r - 2) ∣ m * (m + 1) := by
    rw [show 2 ^ r = 4 * 2 ^ (r - 2) by
        rw [show 4 = 2 ^ 2 by norm_num, ← pow_add, show 2 + (r - 2) = r by omega],
      show (x - 1) * (x + 1) = 4 * (m * (m + 1)) by rw [hm, hm1]; ring] at hdvd
    exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 4)).mp hdvd
  have hpow2 : 2 ^ r = 2 * 2 ^ (r - 2) * 2 := by
    rw [show 2 * 2 ^ (r - 2) * 2 = 2 ^ 2 * 2 ^ (r - 2) by ring, ← pow_add,
      show 2 + (r - 2) = r by omega]
  have hpow1 : 2 * 2 ^ (r - 2) = 2 ^ (r - 1) := by
    rw [← pow_succ', show r - 2 + 1 = r - 1 by omega]
  have hsplit : 2 ^ (r - 2) ∣ m ∨ 2 ^ (r - 2) ∣ m + 1 := by
    rcases Nat.even_or_odd m with hm_ev | hm_odd
    · exact Or.inl (((Nat.coprime_two_left.mpr (hm_ev.add_odd odd_one)).pow_left
        _).dvd_of_dvd_mul_right hdvd')
    · exact Or.inr (((Nat.coprime_two_left.mpr hm_odd).pow_left _).dvd_of_dvd_mul_left hdvd')
  rcases hsplit with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hlt : t < 2 := by
      have : 2 * (2 ^ (r - 2) * t) < 2 ^ r := by omega
      rw [hpow2] at this; nlinarith
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · left; apply Units.ext
      rw [← ZMod.natCast_zmod_val (u : ZMod (2 ^ r)),
        show (u : ZMod (2 ^ r)).val = 1 by omega, Nat.cast_one, Units.val_one]
    · right; left; apply Units.ext
      rw [← ZMod.natCast_zmod_val (u : ZMod (2 ^ r)),
        show (u : ZMod (2 ^ r)).val = 1 + 2 ^ (r - 1) by omega]; push_cast; rfl
  · have htpos : 1 ≤ t := by rcases eq_or_ne t 0 with rfl | _ <;> [simp at ht; omega]
    have hlt : t ≤ 2 := by
      have : 2 * (2 ^ (r - 2) * t - 1) < 2 ^ r := by omega
      have hpos : 0 < 2 ^ (r - 2) := by positivity
      rw [hpow2] at this; nlinarith
    rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl
    · right; right; right; apply Units.ext
      have hxval : x = 2 ^ (r - 1) - 1 := by omega
      have hsum : (u : ZMod (2 ^ r)) + (dyadicHalfShift hr : ZMod (2 ^ r)) = 0 := by
        rw [← ZMod.natCast_zmod_val (u : ZMod (2 ^ r)), show (u : ZMod (2 ^ r)).val = x from rfl,
          hxval, dyadicHalfShift]
        change ((2 ^ (r - 1) - 1 : ℕ) : ZMod (2 ^ r)) + (1 + (2 : ZMod (2 ^ r)) ^ (r - 1)) = 0
        have h1le : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow _ _ zero_lt_two
        rw [Nat.cast_sub h1le, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
        have h2 : (2 : ZMod (2 ^ r)) ^ (r - 1) + (2 : ZMod (2 ^ r)) ^ (r - 1) =
            ((2 ^ r : ℕ) : ZMod (2 ^ r)) := by
          rw [show 2 ^ r = 2 ^ (r - 1) + 2 ^ (r - 1) by
            rw [← two_mul, ← pow_succ', show r - 1 + 1 = r by omega]]
          push_cast; rfl
        linear_combination h2 + ZMod.natCast_self (2 ^ r)
      exact eq_neg_of_add_eq_zero_left hsum
    · right; right; left; apply Units.ext
      have hxval : x = 2 ^ r - 1 := by omega
      have hsum : (u : ZMod (2 ^ r)) + 1 = 0 := by
        rw [← ZMod.natCast_zmod_val (u : ZMod (2 ^ r)), show (u : ZMod (2 ^ r)).val = x from rfl,
          hxval]
        have h1le : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ zero_lt_two
        rw [Nat.cast_sub h1le, Nat.cast_one, ZMod.natCast_self]; ring
      exact eq_neg_of_add_eq_zero_left hsum

private lemma unit_sq_eq_one_card_le_four {p r : ℕ} (hp : p.Prime) [NeZero (p ^ r)] :
    (Finset.univ.filter fun u : (ZMod (p ^ r))ˣ ↦ u ^ 2 = 1).card ≤ 4 := by
  by_cases hp2 : p = 2
  · subst hp2
    by_cases hr3 : 3 ≤ r
    · have hsub : (Finset.univ.filter fun u : (ZMod (2 ^ r))ˣ ↦ u ^ 2 = 1) ⊆
          ({1, dyadicHalfShift hr3, -1, -dyadicHalfShift hr3} : Finset (ZMod (2 ^ r))ˣ) := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact unit_sq_eq_one_two_pow hr3 u hu
      have h4 : ({1, dyadicHalfShift hr3, -1, -dyadicHalfShift hr3} :
          Finset (ZMod (2 ^ r))ˣ).card ≤ 4 := by
        have h1 := Finset.card_insert_le (1 : (ZMod (2 ^ r))ˣ)
          {dyadicHalfShift hr3, -1, -dyadicHalfShift hr3}
        have h2 := Finset.card_insert_le (dyadicHalfShift hr3) {-1, -dyadicHalfShift hr3}
        have h3 := Finset.card_insert_le (-1 : (ZMod (2 ^ r))ˣ) {-dyadicHalfShift hr3}
        have h0 := Finset.card_singleton (-dyadicHalfShift hr3)
        omega
      exact (Finset.card_le_card hsub).trans h4
    · calc (Finset.univ.filter fun u : (ZMod (2 ^ r))ˣ ↦ u ^ 2 = 1).card
          ≤ Fintype.card (ZMod (2 ^ r))ˣ := Finset.card_filter_le _ _
        _ = Nat.totient (2 ^ r) := ZMod.card_units_eq_totient _
        _ ≤ 2 ^ r := Nat.totient_le _
        _ ≤ 4 := by
            have hr2 : r ≤ 2 := by omega
            exact (Nat.pow_le_pow_right zero_lt_two hr2).trans (by norm_num)
  · have hsub : (Finset.univ.filter fun u : (ZMod (p ^ r))ˣ ↦ u ^ 2 = 1) ⊆
        ({1, -1} : Finset (ZMod (p ^ r))ˣ) := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact unit_sq_eq_one_odd_prime hp hp2 u hu
    have h2 : ({1, -1} : Finset (ZMod (p ^ r))ˣ).card ≤ 4 := by
      have h1 := Finset.card_insert_le (1 : (ZMod (p ^ r))ˣ) {-1}
      have h0 := Finset.card_singleton (-1 : (ZMod (p ^ r))ˣ)
      omega
    exact (Finset.card_le_card hsub).trans h2

private lemma unit_mul_sq_eq_card_le_four {p r : ℕ} (hp : p.Prime) [NeZero (p ^ r)]
    (a b : (ZMod (p ^ r))ˣ) :
    (Finset.univ.filter fun u : (ZMod (p ^ r))ˣ ↦ a * u ^ 2 = b).card ≤ 4 := by
  set S := Finset.univ.filter fun u : (ZMod (p ^ r))ˣ ↦ a * u ^ 2 = b
  rcases S.eq_empty_or_nonempty with hemp | ⟨u₀, hu₀⟩
  · rw [hemp, Finset.card_empty]; omega
  · have hu₀_eq : a * u₀ ^ 2 = b := (Finset.mem_filter.mp hu₀).2
    have hcard : S.card ≤ (Finset.univ.filter fun v : (ZMod (p ^ r))ˣ ↦ v ^ 2 = 1).card := by
      refine Finset.card_le_card_of_injOn (fun u ↦ u * u₀⁻¹) (fun u hu ↦ ?_) (fun u₁ _ u₂ _ h ↦ ?_)
      · have hu_eq : a * u ^ 2 = b := (Finset.mem_filter.mp hu).2
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        have hsq : u ^ 2 = u₀ ^ 2 := mul_left_cancel (hu_eq.trans hu₀_eq.symm)
        rw [mul_pow, hsq, inv_pow, mul_inv_cancel]
      · exact mul_right_cancel h
    exact hcard.trans (unit_sq_eq_one_card_le_four hp)

end UnitSquares

/-! ### 2. Twisted Prime-Power Kloosterman Sum and All-Prime Square-Root Bound -/

section TwistedKloosterman

/-- Character-twisted Kloosterman sum modulo a prime power $p^m$:
$$K_{\tilde{\eta}}(a, b; p^m) = \sum_{y \in (\mathbb{Z}/p^m\mathbb{Z})^\times}
  \eta(y \bmod p^e) \, e\!\left(\frac{a y + b y^{-1}}{p^m}\right).$$ -/
@[expose] def twistedPrimePowKloostermanSum {p e m : ℕ} (η : DirichletCharacter ℂ (p ^ e))
    (hem : e ≤ m) [NeZero (p ^ m)] (a b : ZMod (p ^ m)) : ℂ :=
  ∑ y : (ZMod (p ^ m))ˣ,
    η (ZMod.castHom (pow_dvd_pow p hem) (ZMod (p ^ e)) (y : ZMod (p ^ m))) *
      ZMod.stdAddChar (a * (y : ZMod (p ^ m)) + b * ((y⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)))

private lemma norm_stdAddChar_eq_one {n : ℕ} [NeZero n] (x : ZMod n) :
    ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

private lemma stdAddChar_mul_pow_eq {p r s m : ℕ} (hp : p.Prime) (hm : s + r = m)
    [NeZero (p ^ m)] [NeZero (p ^ r)] (z : ZMod (p ^ m)) :
    ZMod.stdAddChar (((p ^ s : ℕ) : ZMod (p ^ m)) * z) =
      ZMod.stdAddChar (ZMod.castHom (pow_dvd_pow p (by omega : r ≤ m)) (ZMod (p ^ r)) z) := by
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective z
  have h1 : (((p ^ s : ℕ) : ZMod (p ^ m)) * (j : ZMod (p ^ m))) =
      ((((p ^ s : ℕ) : ℤ) * j : ℤ) : ZMod (p ^ m)) := by push_cast; rfl
  rw [h1, ZMod.stdAddChar_coe, map_intCast, ZMod.stdAddChar_coe]
  congr 1
  have hpm : ((p ^ m : ℕ) : ℂ) = (p : ℂ) ^ s * (p : ℂ) ^ r := by
    rw [← hm, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  have hps_ne : (p : ℂ) ^ s ≠ 0 := pow_ne_zero s (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hpr_ne : (p : ℂ) ^ r ≠ 0 := pow_ne_zero r (Nat.cast_ne_zero.mpr hp.ne_zero)
  rw [hpm]
  push_cast
  field_simp [hps_ne, hpr_ne]

private lemma sum_stdAddChar_mul_eq {n : ℕ} [NeZero n] (c : ZMod n) :
    (∑ t : ZMod n, ZMod.stdAddChar (c * t)) = if c = 0 then (n : ℂ) else 0 := by
  split_ifs with hc
  · simp [hc, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n hc)

private lemma unitsMap_fiber_card_le {p r s : ℕ} (hp : p.Prime) (hrs : r ≤ s)
    [NeZero (p ^ s)] (v : (ZMod (p ^ r))ˣ) :
    (Finset.univ.filter fun u : (ZMod (p ^ s))ˣ ↦
      ZMod.unitsMap (pow_dvd_pow p hrs) u = v).card ≤ p ^ (s - r) := by
  have hps_eq : p ^ s = p ^ r * p ^ (s - r) := by rw [← pow_add, Nat.add_sub_of_le hrs]
  have hlt : ∀ u : (ZMod (p ^ s))ˣ, (u : ZMod (p ^ s)).val / p ^ r < p ^ (s - r) := fun u ↦ by
    have h1 : (u : ZMod (p ^ s)).val < p ^ r * p ^ (s - r) := hps_eq ▸ ZMod.val_lt _
    exact (Nat.div_lt_iff_lt_mul (pow_pos hp.pos r)).mpr (by rwa [mul_comm])
  let g : (ZMod (p ^ s))ˣ → Fin (p ^ (s - r)) := fun u ↦ ⟨(u : ZMod (p ^ s)).val / p ^ r, hlt u⟩
  have hinj : Set.InjOn g
      ↑(Finset.univ.filter fun u : (ZMod (p ^ s))ˣ ↦ ZMod.unitsMap (pow_dvd_pow p hrs) u = v) := by
    intro u₁ hu₁ u₂ hu₂ hg
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    have hdiv : (u₁ : ZMod (p ^ s)).val / p ^ r = (u₂ : ZMod (p ^ s)).val / p ^ r :=
      congrArg Fin.val hg
    have hmod : (u₁ : ZMod (p ^ s)).val % p ^ r = (u₂ : ZMod (p ^ s)).val % p ^ r := by
      have hcast : ZMod.castHom (pow_dvd_pow p hrs) (ZMod (p ^ r)) (u₁ : ZMod (p ^ s)) =
          ZMod.castHom (pow_dvd_pow p hrs) (ZMod (p ^ r)) (u₂ : ZMod (p ^ s)) := by
        have h1 : ZMod.unitsMap (pow_dvd_pow p hrs) u₁ = ZMod.unitsMap (pow_dvd_pow p hrs) u₂ :=
          hu₁.trans hu₂.symm
        exact congrArg Units.val h1
      have hv1 : (ZMod.castHom (pow_dvd_pow p hrs) (ZMod (p ^ r)) (u₁ : ZMod (p ^ s))).val =
          (u₁ : ZMod (p ^ s)).val % p ^ r := by
        conv_lhs => rw [← ZMod.natCast_zmod_val (u₁ : ZMod (p ^ s))]
        rw [map_natCast, ZMod.val_natCast]
      have hv2 : (ZMod.castHom (pow_dvd_pow p hrs) (ZMod (p ^ r)) (u₂ : ZMod (p ^ s))).val =
          (u₂ : ZMod (p ^ s)).val % p ^ r := by
        conv_lhs => rw [← ZMod.natCast_zmod_val (u₂ : ZMod (p ^ s))]
        rw [map_natCast, ZMod.val_natCast]
      rw [← hv1, ← hv2, hcast]
    have hval : (u₁ : ZMod (p ^ s)).val = (u₂ : ZMod (p ^ s)).val := by
      rw [← Nat.div_add_mod (u₁ : ZMod (p ^ s)).val (p ^ r),
        ← Nat.div_add_mod (u₂ : ZMod (p ^ s)).val (p ^ r), hdiv, hmod]
    exact Units.ext ((ZMod.val_injective (p ^ s)) hval)
  calc (Finset.univ.filter fun u : (ZMod (p ^ s))ˣ ↦
          ZMod.unitsMap (pow_dvd_pow p hrs) u = v).card
      ≤ (Finset.univ : Finset (Fin (p ^ (s - r)))).card :=
        Finset.card_le_card_of_injOn g (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
    _ = p ^ (s - r) := by simp

/-- **All-Prime Square-Root Bound for Twisted Prime-Power Kloosterman Sums**: for every prime $p$
(including $p = 2$), character $\eta \bmod p^e$, depth $m \ge \max(2, 2 e)$, and units
$a, b \in \mathbb{Z}/p^m\mathbb{Z}$,
$$\|K_{\tilde{\eta}}(a, b; p^m)\| \le 4 \sqrt{p} \sqrt{p^m}.$$ -/
theorem norm_twistedPrimePowKloostermanSum_le {p e m : ℕ} (hp : p.Prime)
    (hm : max 2 (2 * e) ≤ m) (η : DirichletCharacter ℂ (p ^ e)) [NeZero (p ^ m)]
    {a b : ZMod (p ^ m)} (ha : IsUnit a) (hb : IsUnit b) :
    ‖twistedPrimePowKloostermanSum η (by omega : e ≤ m) a b‖ ≤
      4 * Real.sqrt p * Real.sqrt ((p ^ m : ℕ) : ℝ) := by
  classical
  have hem : e ≤ m := by omega
  let r : ℕ := m / 2
  let s : ℕ := m - r
  have hr_pos : 1 ≤ r := by omega
  have hrs : r ≤ s := by omega
  have hsr1 : s ≤ r + 1 := by omega
  have hrm : r ≤ m := by omega
  have hsm : s ≤ m := by omega
  have hes : e ≤ s := by omega
  have h2s : m ≤ 2 * s := by omega
  have hsr_sum : s + r = m := by omega
  have _ : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have _ : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
  have _ : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  let πs : (ZMod (p ^ m))ˣ →* (ZMod (p ^ s))ˣ := ZMod.unitsMap (pow_dvd_pow p hsm)
  let πr : (ZMod (p ^ m))ˣ →* (ZMod (p ^ r))ˣ := ZMod.unitsMap (pow_dvd_pow p hrm)
  let πsr : (ZMod (p ^ s))ˣ →* (ZMod (p ^ r))ˣ := ZMod.unitsMap (pow_dvd_pow p hrs)
  let a_r : (ZMod (p ^ r))ˣ := πr ha.unit
  let b_r : (ZMod (p ^ r))ˣ := πr hb.unit
  have hπsr_comp : ∀ y : (ZMod (p ^ m))ˣ, πsr (πs y) = πr y := fun y ↦ by
    apply Units.ext
    change ZMod.castHom (pow_dvd_pow p hrs) (ZMod (p ^ r))
      (ZMod.castHom (pow_dvd_pow p hsm) (ZMod (p ^ s)) (y : ZMod (p ^ m))) =
      ZMod.castHom (pow_dvd_pow p hrm) (ZMod (p ^ r)) (y : ZMod (p ^ m))
    rw [← RingHom.comp_apply, ZMod.castHom_comp]
  have hp2s0 : ((p ^ s : ℕ) : ZMod (p ^ m)) * ((p ^ s : ℕ) : ZMod (p ^ m)) = 0 := by
    rw [← Nat.cast_mul, ← pow_add, ← two_mul]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow p h2s)
  let shiftUnit : ZMod (p ^ r) → (ZMod (p ^ m))ˣ := fun t ↦
    ⟨1 + ((p ^ s : ℕ) : ZMod (p ^ m)) * (t.val : ZMod (p ^ m)),
     1 - ((p ^ s : ℕ) : ZMod (p ^ m)) * (t.val : ZMod (p ^ m)),
     by linear_combination -((t.val : ZMod (p ^ m)) ^ 2) * hp2s0,
     by linear_combination -((t.val : ZMod (p ^ m)) ^ 2) * hp2s0⟩
  have hfiber_norm : ∀ u : (ZMod (p ^ s))ˣ,
      ‖∑ y ∈ Finset.univ.filter fun y : (ZMod (p ^ m))ˣ ↦ πs y = u,
        η (ZMod.castHom (pow_dvd_pow p hem) (ZMod (p ^ e)) (y : ZMod (p ^ m))) *
          ZMod.stdAddChar (a * (y : ZMod (p ^ m)) + b * ((y⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)))‖ ≤
        if a_r * (πsr u) ^ 2 = b_r then ((p ^ r : ℕ) : ℝ) else 0 := fun u ↦ by
    set F := Finset.univ.filter fun y : (ZMod (p ^ m))ˣ ↦ πs y = u
    rcases F.eq_empty_or_nonempty with hemp | ⟨y₀, hy₀⟩
    · rw [hemp, Finset.sum_empty, norm_zero]; split_ifs <;> positivity
    · have hy₀_eq : πs y₀ = u := (Finset.mem_filter.mp hy₀).2
      have hbij : Finset.image (fun t : ZMod (p ^ r) ↦ y₀ * shiftUnit t) Finset.univ = F := by
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and, F, Finset.mem_filter]
        constructor
        · rintro ⟨t, rfl⟩
          rw [map_mul, hy₀_eq]
          suffices h1 : πs (shiftUnit t) = 1 by rw [h1, mul_one]
          apply Units.ext
          change ZMod.castHom (pow_dvd_pow p hsm) (ZMod (p ^ s))
            (1 + ((p ^ s : ℕ) : ZMod (p ^ m)) * (t.val : ZMod (p ^ m))) = 1
          rw [map_add, map_one, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero]
        · intro hyu
          have h1 : πs (y₀⁻¹ * y) = 1 := by rw [map_mul, map_inv, hy₀_eq, hyu, inv_mul_cancel]
          have hsub : ZMod.castHom (pow_dvd_pow p hsm) (ZMod (p ^ s))
              ((y₀⁻¹ * y : (ZMod (p ^ m))ˣ) - 1 : ZMod (p ^ m)) = 0 := by
            rw [map_sub, map_one]
            exact sub_eq_zero.mpr (congrArg Units.val h1)
          have hdvd : ((p ^ s : ℕ) : ℤ) ∣
              (((y₀⁻¹ * y : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)).val : ℤ) - 1 := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast
            rw [← map_natCast (ZMod.castHom (pow_dvd_pow p hsm) (ZMod (p ^ s))),
              ZMod.natCast_zmod_val, ← map_one (ZMod.castHom (pow_dvd_pow p hsm) (ZMod (p ^ s))),
              ← map_sub]
            exact hsub
          obtain ⟨q, hq⟩ := hdvd
          let t : ZMod (p ^ r) := (q : ZMod (p ^ r))
          refine ⟨t, ?_⟩
          have hqt : ((p ^ s : ℕ) : ZMod (p ^ m)) * (t.val : ZMod (p ^ m)) =
              ((p ^ s : ℕ) : ZMod (p ^ m)) * (q : ZMod (p ^ m)) := by
            have hd : ((p ^ r : ℕ) : ℤ) ∣ (t.val : ℤ) - q := by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
              push_cast [ZMod.natCast_zmod_val]
              simp [t]
            obtain ⟨w, hw⟩ := hd
            have hwC := congrArg (fun z : ℤ ↦ ((p ^ s : ℕ) : ZMod (p ^ m)) * (z : ZMod (p ^ m))) hw
            have h0 : ((p ^ s : ℕ) : ZMod (p ^ m)) * ((p ^ r : ℕ) : ZMod (p ^ m)) = 0 := by
              rw [← Nat.cast_mul, ← pow_add, hsr_sum, ZMod.natCast_self]
            have hsub0 : ((p ^ s : ℕ) : ZMod (p ^ m)) *
                ((t.val : ZMod (p ^ m)) - (q : ZMod (p ^ m))) = 0 := by
              rw [Int.cast_sub, Int.cast_natCast, Int.cast_mul, Int.cast_natCast] at hwC
              rw [hwC, ← mul_assoc, h0, zero_mul]
            linear_combination hsub0
          have hy0y : y₀⁻¹ * y = shiftUnit t := by
            apply Units.ext
            change ((y₀⁻¹ * y : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) =
              1 + ((p ^ s : ℕ) : ZMod (p ^ m)) * (t.val : ZMod (p ^ m))
            rw [hqt, ← ZMod.natCast_zmod_val ((y₀⁻¹ * y : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))]
            have hqC := congrArg (Int.cast : ℤ → ZMod (p ^ m)) hq
            rw [Int.cast_sub, Int.cast_natCast, Int.cast_one, Int.cast_mul, Int.cast_natCast] at hqC
            linear_combination hqC
          rw [← hy0y, mul_inv_cancel_left]
      have hinj : Function.Injective (fun t : ZMod (p ^ r) ↦ y₀ * shiftUnit t) := by
        intro t₁ t₂ h
        have h1 : (shiftUnit t₁ : ZMod (p ^ m)) = (shiftUnit t₂ : ZMod (p ^ m)) :=
          congrArg Units.val (mul_left_cancel h)
        change 1 + ((p ^ s : ℕ) : ZMod (p ^ m)) * (t₁.val : ZMod (p ^ m)) =
          1 + ((p ^ s : ℕ) : ZMod (p ^ m)) * (t₂.val : ZMod (p ^ m)) at h1
        have hdiff : ((p ^ s : ℕ) : ZMod (p ^ m)) *
            ((t₁.val : ZMod (p ^ m)) - (t₂.val : ZMod (p ^ m))) = 0 := by
          linear_combination h1
        have hdvd : ((p ^ m : ℕ) : ℤ) ∣ ((p ^ s : ℕ) : ℤ) * ((t₁.val : ℤ) - (t₂.val : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, Int.cast_natCast,
            Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
          exact hdiff
        rw [← hsr_sum, pow_add, Nat.cast_mul] at hdvd
        have hdr : ((p ^ r : ℕ) : ℤ) ∣ (t₁.val : ℤ) - (t₂.val : ℤ) :=
          (mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr (pow_ne_zero s hp.ne_zero))).mp hdvd
        have h0 : (((t₁.val : ℤ) - (t₂.val : ℤ) : ℤ) : ZMod (p ^ r)) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdr
        rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
          ZMod.natCast_zmod_val] at h0
        exact sub_eq_zero.mp h0
      rw [← hbij, Finset.sum_image fun _ _ _ _ h ↦ hinj h]
      let c_r : ZMod (p ^ r) := ZMod.castHom (pow_dvd_pow p hrm) (ZMod (p ^ r))
        (a * (y₀ : ZMod (p ^ m)) - b * ((y₀⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)))
      have hterm : ∀ t : ZMod (p ^ r),
          η (ZMod.castHom (pow_dvd_pow p hem) (ZMod (p ^ e))
              ((y₀ * shiftUnit t : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))) *
            ZMod.stdAddChar (a * ((y₀ * shiftUnit t : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) +
              b * (((y₀ * shiftUnit t)⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))) =
          (η (ZMod.castHom (pow_dvd_pow p hem) (ZMod (p ^ e)) (y₀ : ZMod (p ^ m))) *
            ZMod.stdAddChar (a * (y₀ : ZMod (p ^ m)) +
              b * ((y₀⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)))) *
            ZMod.stdAddChar (c_r * t) := fun t ↦ by
        have hη : ZMod.castHom (pow_dvd_pow p hem) (ZMod (p ^ e))
            ((y₀ * shiftUnit t : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) =
            ZMod.castHom (pow_dvd_pow p hem) (ZMod (p ^ e)) (y₀ : ZMod (p ^ m)) := by
          rw [Units.val_mul, map_mul]
          have h1 : ZMod.castHom (pow_dvd_pow p hem) (ZMod (p ^ e))
              ((shiftUnit t : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) = 1 := by
            change ZMod.castHom (pow_dvd_pow p hem) (ZMod (p ^ e))
              (1 + ((p ^ s : ℕ) : ZMod (p ^ m)) * (t.val : ZMod (p ^ m))) = 1
            rw [map_add, map_one, map_mul, map_natCast,
              (ZMod.natCast_eq_zero_iff (p ^ s) (p ^ e)).mpr (pow_dvd_pow p hes), zero_mul,
              add_zero]
          rw [h1, mul_one]
        have harg : a * ((y₀ * shiftUnit t : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) +
            b * (((y₀ * shiftUnit t)⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) =
            (a * (y₀ : ZMod (p ^ m)) + b * ((y₀⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))) +
              ((p ^ s : ℕ) : ZMod (p ^ m)) *
                ((a * (y₀ : ZMod (p ^ m)) - b * ((y₀⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))) *
                  (t.val : ZMod (p ^ m))) := by
          rw [mul_inv_rev, Units.val_mul, Units.val_mul]
          change a * ((y₀ : ZMod (p ^ m)) *
              (1 + ((p ^ s : ℕ) : ZMod (p ^ m)) * (t.val : ZMod (p ^ m)))) +
            b * ((1 - ((p ^ s : ℕ) : ZMod (p ^ m)) * (t.val : ZMod (p ^ m))) *
              ((y₀⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))) = _
          ring
        rw [hη, harg, AddChar.map_add_eq_mul, stdAddChar_mul_pow_eq hp hsr_sum,
          map_mul, map_natCast, ZMod.natCast_zmod_val]
        ring
      simp_rw [hterm, ← Finset.mul_sum, sum_stdAddChar_mul_eq]
      have hcr_eq : c_r = (a_r : ZMod (p ^ r)) * (πr y₀ : ZMod (p ^ r)) -
          (b_r : ZMod (p ^ r)) * (((πr y₀)⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) := by
        dsimp only [c_r, a_r, b_r, πr]
        have hca : ZMod.castHom (pow_dvd_pow p hrm) (ZMod (p ^ r)) a =
            (ZMod.unitsMap (pow_dvd_pow p hrm) ha.unit : ZMod (p ^ r)) :=
          congrArg (ZMod.castHom (pow_dvd_pow p hrm) (ZMod (p ^ r))) ha.unit_spec.symm
        have hcb : ZMod.castHom (pow_dvd_pow p hrm) (ZMod (p ^ r)) b =
            (ZMod.unitsMap (pow_dvd_pow p hrm) hb.unit : ZMod (p ^ r)) :=
          congrArg (ZMod.castHom (pow_dvd_pow p hrm) (ZMod (p ^ r))) hb.unit_spec.symm
        have hcy : ZMod.castHom (pow_dvd_pow p hrm) (ZMod (p ^ r)) (y₀ : ZMod (p ^ m)) =
            (ZMod.unitsMap (pow_dvd_pow p hrm) y₀ : ZMod (p ^ r)) := rfl
        have hcy_inv : ZMod.castHom (pow_dvd_pow p hrm) (ZMod (p ^ r))
              ((y₀⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) =
            (((ZMod.unitsMap (pow_dvd_pow p hrm) y₀)⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) := by
          have hinv_r : ((ZMod.unitsMap (pow_dvd_pow p hrm) y₀)⁻¹ : (ZMod (p ^ r))ˣ) =
              ZMod.unitsMap (pow_dvd_pow p hrm) y₀⁻¹ := (map_inv _ y₀).symm
          rw [hinv_r]; rfl
        rw [map_sub, map_mul, map_mul, hca, hcb, hcy, hcy_inv]
      have hcr_iff : c_r = 0 ↔ a_r * (πsr u) ^ 2 = b_r := by
        rw [← hy₀_eq, hπsr_comp, hcr_eq]
        constructor
        · intro hc0
          apply Units.ext
          have h1 : (a_r : ZMod (p ^ r)) * (πr y₀ : ZMod (p ^ r)) =
              (b_r : ZMod (p ^ r)) * (((πr y₀)⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) :=
            sub_eq_zero.mp hc0
          have h2 := congrArg (fun z : ZMod (p ^ r) ↦ z * (πr y₀ : ZMod (p ^ r))) h1
          simp only [Units.val_mul, Units.val_pow_eq_pow_val]
          have hinv : (((πr y₀)⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * (πr y₀ : ZMod (p ^ r)) = 1 :=
            Units.inv_mul (πr y₀)
          linear_combination h2 + (b_r : ZMod (p ^ r)) * hinv
        · intro heq
          have hv := congrArg Units.val heq
          simp only [Units.val_mul, Units.val_pow_eq_pow_val] at hv
          have h1 : (a_r : ZMod (p ^ r)) * (πr y₀ : ZMod (p ^ r)) =
              (b_r : ZMod (p ^ r)) * (((πr y₀)⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) := by
            have hinv : (πr y₀ : ZMod (p ^ r)) *
                (((πr y₀)⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) = 1 :=
              Units.mul_inv (πr y₀)
            calc (a_r : ZMod (p ^ r)) * (πr y₀ : ZMod (p ^ r))
                = (a_r : ZMod (p ^ r)) * (πr y₀ : ZMod (p ^ r)) ^ 2 *
                    (((πr y₀)⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) := by
                  linear_combination -((a_r : ZMod (p ^ r)) * (πr y₀ : ZMod (p ^ r))) * hinv
              _ = (b_r : ZMod (p ^ r)) * (((πr y₀)⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) := by
                  rw [hv]
          rw [h1, sub_self]
      by_cases hc0 : c_r = 0
      · have hcond : a_r * (πsr u) ^ 2 = b_r := hcr_iff.mp hc0
        simp only [hc0, hcond, ↓reduceIte, norm_mul, norm_stdAddChar_eq_one, mul_one,
          Complex.norm_natCast]
        have hη_le :
            ‖η (ZMod.castHom (pow_dvd_pow p hem) (ZMod (p ^ e)) (y₀ : ZMod (p ^ m)))‖ ≤ 1 :=
          DirichletCharacter.norm_le_one η _
        simpa using mul_le_mul_of_nonneg_right hη_le (Nat.cast_nonneg (α := ℝ) (p ^ r))
      · have hcond : a_r * (πsr u) ^ 2 ≠ b_r := mt hcr_iff.mpr hc0
        simp only [hc0, hcond, ↓reduceIte, mul_zero, norm_zero, le_rfl]
  unfold twistedPrimePowKloostermanSum
  rw [← Finset.sum_fiberwise_of_maps_to (g := πs) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  have htri : ‖∑ u : (ZMod (p ^ s))ˣ,
        ∑ y ∈ Finset.univ.filter fun y : (ZMod (p ^ m))ˣ ↦ πs y = u,
          η (ZMod.castHom (pow_dvd_pow p hem) (ZMod (p ^ e)) (y : ZMod (p ^ m))) *
            ZMod.stdAddChar
              (a * (y : ZMod (p ^ m)) + b * ((y⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)))‖ ≤
      ∑ u : (ZMod (p ^ s))ˣ, if a_r * (πsr u) ^ 2 = b_r then ((p ^ r : ℕ) : ℝ) else 0 :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ ↦ hfiber_norm u)
  have hcount : (Finset.univ.filter fun u : (ZMod (p ^ s))ˣ ↦ a_r * (πsr u) ^ 2 = b_r).card ≤
      4 * p ^ (s - r) := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := πsr)
      (s := Finset.univ.filter fun u : (ZMod (p ^ s))ˣ ↦ a_r * (πsr u) ^ 2 = b_r)
      (t := Finset.univ.filter fun v : (ZMod (p ^ r))ˣ ↦ a_r * v ^ 2 = b_r)
      (fun u hu ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu)
    rw [hfib]
    calc ∑ v ∈ Finset.univ.filter fun v : (ZMod (p ^ r))ˣ ↦ a_r * v ^ 2 = b_r,
            ((Finset.univ.filter fun u : (ZMod (p ^ s))ˣ ↦ a_r * (πsr u) ^ 2 = b_r).filter
              fun u ↦ πsr u = v).card
        ≤ ∑ _v ∈ Finset.univ.filter fun v : (ZMod (p ^ r))ˣ ↦ a_r * v ^ 2 = b_r, p ^ (s - r) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          refine (Finset.card_le_card fun u hu ↦ ?_).trans (unitsMap_fiber_card_le hp hrs v)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          exact hu.2
      _ = (Finset.univ.filter fun v : (ZMod (p ^ r))ˣ ↦ a_r * v ^ 2 = b_r).card * p ^ (s - r) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 4 * p ^ (s - r) := Nat.mul_le_mul_right _ (unit_mul_sq_eq_card_le_four hp a_r b_r)
  have hsum_eq : (∑ u : (ZMod (p ^ s))ˣ, if a_r * (πsr u) ^ 2 = b_r then ((p ^ r : ℕ) : ℝ) else 0) =
      ((Finset.univ.filter fun u : (ZMod (p ^ s))ˣ ↦ a_r * (πsr u) ^ 2 = b_r).card : ℝ) *
        ((p ^ r : ℕ) : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hps_le : ((p ^ s : ℕ) : ℝ) ≤ Real.sqrt p * Real.sqrt ((p ^ m : ℕ) : ℝ) := by
    have hsq : ((p ^ s : ℕ) : ℝ) ^ 2 ≤ (Real.sqrt p * Real.sqrt ((p ^ m : ℕ) : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p), Real.sq_sqrt (Nat.cast_nonneg (p ^ m)),
        ← Nat.cast_pow, ← Nat.cast_mul, ← pow_mul, ← pow_succ']
      exact_mod_cast Nat.pow_le_pow_right hp.pos (by omega : s * 2 ≤ m + 1)
    nlinarith [Nat.cast_nonneg (α := ℝ) (p ^ s),
      mul_nonneg (Real.sqrt_nonneg p) (Real.sqrt_nonneg ((p ^ m : ℕ) : ℝ))]
  calc ‖∑ u : (ZMod (p ^ s))ˣ,
          ∑ y ∈ Finset.univ.filter fun y : (ZMod (p ^ m))ˣ ↦ πs y = u,
            η (ZMod.castHom (pow_dvd_pow p hem) (ZMod (p ^ e)) (y : ZMod (p ^ m))) *
              ZMod.stdAddChar
                (a * (y : ZMod (p ^ m)) + b * ((y⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)))‖
      ≤ ((Finset.univ.filter fun u : (ZMod (p ^ s))ˣ ↦ a_r * (πsr u) ^ 2 = b_r).card : ℝ) *
          ((p ^ r : ℕ) : ℝ) := hsum_eq ▸ htri
    _ ≤ ((4 * p ^ (s - r) : ℕ) : ℝ) * ((p ^ r : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (mod_cast hcount) (Nat.cast_nonneg _)
    _ = 4 * ((p ^ s : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc, ← Nat.cast_mul, ← pow_add,
          Nat.sub_add_cancel hrs]
    _ ≤ 4 * (Real.sqrt p * Real.sqrt ((p ^ m : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hps_le (by norm_num)
    _ = 4 * Real.sqrt p * Real.sqrt ((p ^ m : ℕ) : ℝ) := by ring

end TwistedKloosterman

/-! ### 3. Primitive Cyclotomic Double Gauss-Sum Average Bound -/

section PrimitiveGaussAverage

/-- The finite set of primitive Dirichlet characters modulo $p^m$. -/
@[expose] noncomputable def primitiveCharactersPrimePow (p m : ℕ) :
    Finset (DirichletCharacter ℂ (p ^ m)) := by
  classical
  exact Finset.univ.filter fun ψ : DirichletCharacter ℂ (p ^ m) ↦ ψ.IsPrimitive

/-- Membership characterization for `primitiveCharactersPrimePow`. -/
@[simp]
theorem mem_primitiveCharactersPrimePow (p m : ℕ) (ψ : DirichletCharacter ℂ (p ^ m)) :
    ψ ∈ primitiveCharactersPrimePow p m ↔ ψ.IsPrimitive := by
  classical
  simp [primitiveCharactersPrimePow]

/-- Exact sieve orthogonality for primitive Dirichlet characters modulo $p^{k + 1}$ ($k \ge 1$). -/
theorem sum_primitive_dirichletCharacter_primePow {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k)
    [NeZero (p ^ (k + 1))] [NeZero (p ^ k)] (z : ZMod (p ^ (k + 1))) :
    (∑ ψ ∈ primitiveCharactersPrimePow p (k + 1), ψ z) =
      (if z = 1 then (Nat.totient (p ^ (k + 1)) : ℂ) else 0) -
        (if ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k)) z = 1 then
          (Nat.totient (p ^ k) : ℂ) else 0) := by
  classical
  let hdvd := pow_dvd_pow p (Nat.le_succ k)
  let Pset := primitiveCharactersPrimePow p (k + 1)
  let Iset := Finset.univ.image (DirichletCharacter.changeLevel (R := ℂ) hdvd)
  have hcompl : Psetᶜ = Iset := by
    ext ψ
    simp only [Pset, Iset, Finset.mem_compl, mem_primitiveCharactersPrimePow,
      Finset.mem_image, Finset.mem_univ, true_and,
      rohrlichCyclotomic_not_isPrimitive_iff_mem_range hp, Set.mem_range]
  have hdisj : Disjoint Pset Iset := hcompl ▸ disjoint_compl_right
  have hunion : Pset ∪ Iset = Finset.univ := hcompl ▸ Finset.union_compl Pset
  have hinj : Function.Injective (DirichletCharacter.changeLevel (R := ℂ) hdvd) :=
    DirichletCharacter.changeLevel_injective hdvd
  let _ : NeZero ((Monoid.exponent (ZMod (p ^ (k + 1)))ˣ : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  let _ : NeZero ((Monoid.exponent (ZMod (p ^ k))ˣ : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  have hsplit := Finset.sum_union hdisj (f := fun ψ : DirichletCharacter ℂ (p ^ (k + 1)) ↦ ψ z)
  rw [hunion, DirichletCharacter.sum_characters_eq ℂ z] at hsplit
  have hI : ∑ ψ ∈ Iset, ψ z =
      if ZMod.castHom hdvd (ZMod (p ^ k)) z = 1 then (Nat.totient (p ^ k) : ℂ) else 0 := by
    rw [Finset.sum_image fun _ _ _ _ h ↦ hinj h]
    have hcl : ∀ ψ : DirichletCharacter ℂ (p ^ k),
        DirichletCharacter.changeLevel hdvd ψ z = ψ (ZMod.castHom hdvd (ZMod (p ^ k)) z) := by
      intro ψ
      by_cases hu : IsUnit z
      · obtain ⟨u, rfl⟩ := hu
        exact DirichletCharacter.changeLevel_eq_cast_of_dvd ψ hdvd u
      · have hu' : ¬ IsUnit (ZMod.castHom hdvd (ZMod (p ^ k)) z) := by
          intro h1
          have hcop : Nat.Coprime z.val (p ^ k) := by
            rw [← ZMod.isUnit_iff_coprime]
            rwa [← map_natCast (ZMod.castHom hdvd (ZMod (p ^ k))), ZMod.natCast_zmod_val]
          have hcopp : Nat.Coprime z.val p := hcop.of_dvd_right (dvd_pow_self p (by omega))
          have hcop1 : Nat.Coprime z.val (p ^ (k + 1)) := hcopp.pow_right (k + 1)
          have huz : IsUnit z := by
            rw [← ZMod.natCast_zmod_val z, ZMod.isUnit_iff_coprime]; exact hcop1
          exact hu huz
        rw [MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hu']
    simp_rw [hcl]
    exact DirichletCharacter.sum_characters_eq ℂ (ZMod.castHom hdvd (ZMod (p ^ k)) z)
  rw [hI] at hsplit
  linear_combination -hsplit

/-- Cardinality of the set of primitive Dirichlet characters modulo $p^m$ for $m \ge 2$:
$\varphi^*(p^m) = (p - 1)\varphi(p^{m - 1})$. -/
theorem card_primitive_dirichletCharacter_primePow {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) :
    (primitiveCharactersPrimePow p m).card = (p - 1) * Nat.totient (p ^ (m - 1)) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
  have hk1 : 1 ≤ k := by omega
  have _ : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero (k + 1) hp.ne_zero⟩
  have _ : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let _ : NeZero ((Monoid.exponent (ZMod (p ^ (k + 1)))ˣ : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  let _ : NeZero ((Monoid.exponent (ZMod (p ^ k))ˣ : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  let hdvd := pow_dvd_pow p (Nat.le_succ k)
  let Pset := primitiveCharactersPrimePow p (k + 1)
  let Iset := Finset.univ.image (DirichletCharacter.changeLevel (R := ℂ) hdvd)
  have hcompl : Psetᶜ = Iset := by
    ext ψ
    simp only [Pset, Iset, Finset.mem_compl, mem_primitiveCharactersPrimePow,
      Finset.mem_image, Finset.mem_univ, true_and,
      rohrlichCyclotomic_not_isPrimitive_iff_mem_range hp, Set.mem_range]
  have hdisj : Disjoint Pset Iset := hcompl ▸ disjoint_compl_right
  have hunion : Pset ∪ Iset = Finset.univ := hcompl ▸ Finset.union_compl Pset
  have hinj := DirichletCharacter.changeLevel_injective (R := ℂ) hdvd
  have hcard_u : (Finset.univ : Finset (DirichletCharacter ℂ (p ^ (k + 1)))).card =
      Nat.totient (p ^ (k + 1)) := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ (p ^ (k + 1))]
  have hcard_I : Iset.card = Nat.totient (p ^ k) := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ (p ^ k)]
  have htot_succ : Nat.totient (p ^ (k + 1)) = p * Nat.totient (p ^ k) := by
    rw [Nat.totient_prime_pow hp (Nat.succ_pos k), Nat.totient_prime_pow hp hk1, Nat.succ_sub_one]
    have hpow : p ^ k = p * p ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
    rw [hpow, mul_assoc]
  have hadd := Finset.card_union_of_disjoint hdisj
  rw [hunion, hcard_u, hcard_I, htot_succ] at hadd
  have hp1 : 1 ≤ p := hp.pos
  change Pset.card = (p - 1) * Nat.totient (p ^ (k + 1 - 1))
  rw [Nat.add_sub_cancel]
  zify [hp1] at hadd ⊢
  linarith

/-- **Primitive Cyclotomic Double Gauss-Sum Average Bound**: for every prime $p$ (including
$p = 2$), character $\eta \bmod p^e$, depth $m \ge \max(2, 2 e)$, $\gcd(N_0, p) = 1$, and
$n \in \mathbb{N}$, the normalized primitive-character average of
$\psi(N_0)\,\psi^{-1}(n)\,\eta(n)^{-1}\,\tau(\psi)\,\tau(\psi\tilde{\eta}) / p^m$
is bounded in norm by $8 \sqrt{p} / \sqrt{p^m}$. -/
theorem primitive_average_twistedGauss_norm_le {p e m : ℕ} (hp : p.Prime)
    (hm : max 2 (2 * e) ≤ m) (η : DirichletCharacter ℂ (p ^ e))
    [NeZero (p ^ m)] [NeZero (p ^ e)] {N₀ : ℕ} (hN0 : Nat.Coprime N₀ p) (n : ℕ) :
    ‖((primitiveCharactersPrimePow p m).card : ℂ)⁻¹ *
      ∑ ψ ∈ primitiveCharactersPrimePow p m, ψ N₀ * ψ⁻¹ n * (η (n : ZMod (p ^ e)))⁻¹ *
        (gaussSum ψ ZMod.stdAddChar *
          gaussSum (ψ * DirichletCharacter.changeLevel (pow_dvd_pow p (by omega : e ≤ m)) η)
            ZMod.stdAddChar / ((p ^ m : ℕ) : ℂ))‖ ≤
      8 * Real.sqrt p / Real.sqrt ((p ^ m : ℕ) : ℝ) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
  let Pset := primitiveCharactersPrimePow p (k + 1)
  change ‖(Pset.card : ℂ)⁻¹ * _‖ ≤ _
  have hem : e ≤ k + 1 := by omega
  have hm2 : 2 ≤ k + 1 := by omega
  have hk1 : 1 ≤ k := by omega
  have _ : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  by_cases hnp : Nat.Coprime n p
  · have huN0 : IsUnit (N₀ : ZMod (p ^ (k + 1))) :=
      (ZMod.isUnit_iff_coprime N₀ (p ^ (k + 1))).mpr (hN0.pow_right (k + 1))
    have hun : IsUnit (n : ZMod (p ^ (k + 1))) :=
      (ZMod.isUnit_iff_coprime n (p ^ (k + 1))).mpr (hnp.pow_right (k + 1))
    have hune : IsUnit (n : ZMod (p ^ e)) :=
      (ZMod.isUnit_iff_coprime n (p ^ e)).mpr (hnp.pow_right e)
    let ηLift : DirichletCharacter ℂ (p ^ (k + 1)) :=
      DirichletCharacter.changeLevel (pow_dvd_pow p hem) η
    have hηn_norm : ‖(η (n : ZMod (p ^ e)))⁻¹‖ = 1 := by
      have hpow : (η (n : ZMod (p ^ e))) ^ Fintype.card (ZMod (p ^ e))ˣ = 1 := by
        rw [← hune.unit_spec, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one,
          Units.val_one, map_one]
      have hn1 : ‖η (n : ZMod (p ^ e))‖ ^ Fintype.card (ZMod (p ^ e))ˣ = 1 := by
        rw [← norm_pow, hpow, norm_one]
      have hn : ‖η (n : ZMod (p ^ e))‖ = 1 :=
        (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp hn1
      rw [norm_inv, hn, inv_one]
    have hsum_expand : (∑ ψ ∈ Pset, ψ N₀ * ψ⁻¹ n * (η (n : ZMod (p ^ e)))⁻¹ *
          (gaussSum ψ ZMod.stdAddChar * gaussSum (ψ * ηLift) ZMod.stdAddChar /
            ((p ^ (k + 1) : ℕ) : ℂ))) =
        (η (n : ZMod (p ^ e)))⁻¹ * ((p ^ (k + 1) : ℕ) : ℂ)⁻¹ *
          ∑ x : ZMod (p ^ (k + 1)), ∑ y : ZMod (p ^ (k + 1)),
            ηLift y * ZMod.stdAddChar (x + y) *
              ∑ ψ ∈ Pset, ψ ((huN0.unit * hun.unit⁻¹ : (ZMod (p ^ (k + 1)))ˣ) * x * y) := by
      have hinner : ∀ ψ ∈ Pset,
          ψ N₀ * ψ⁻¹ n * (η (n : ZMod (p ^ e)))⁻¹ *
            (gaussSum ψ ZMod.stdAddChar * gaussSum (ψ * ηLift) ZMod.stdAddChar /
              ((p ^ (k + 1) : ℕ) : ℂ)) =
          (η (n : ZMod (p ^ e)))⁻¹ * ((p ^ (k + 1) : ℕ) : ℂ)⁻¹ *
            ∑ x : ZMod (p ^ (k + 1)), ∑ y : ZMod (p ^ (k + 1)),
              ηLift y * ZMod.stdAddChar (x + y) *
                ψ ((huN0.unit * hun.unit⁻¹ : (ZMod (p ^ (k + 1)))ˣ) * x * y) := fun ψ _ ↦ by
        rw [gaussSum, gaussSum, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hψn : ψ⁻¹ (n : ZMod (p ^ (k + 1))) =
            ψ ((hun.unit⁻¹ : (ZMod (p ^ (k + 1)))ˣ) : ZMod (p ^ (k + 1))) := by
          have hne : ψ (n : ZMod (p ^ (k + 1))) ≠ 0 := MulChar.apply_ne_zero_iff.mpr hun
          refine mul_right_cancel₀ hne ?_
          rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply hun, ← map_mul]
          have h1 : ((hun.unit⁻¹ : (ZMod (p ^ (k + 1)))ˣ) : ZMod (p ^ (k + 1))) *
              (n : ZMod (p ^ (k + 1))) = 1 := by simp
          rw [h1, map_one]
        have hprod : ψ ((huN0.unit * hun.unit⁻¹ : (ZMod (p ^ (k + 1)))ˣ) * x * y) =
            ψ N₀ * ψ⁻¹ n * ψ x * ψ y := by
          rw [map_mul, map_mul, Units.val_mul, map_mul, huN0.unit_spec, ← hψn]
        rw [hprod, MulChar.mul_apply, AddChar.map_add_eq_mul]
        ring
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum]
    have hdouble : (∑ x : ZMod (p ^ (k + 1)), ∑ y : ZMod (p ^ (k + 1)),
          ηLift y * ZMod.stdAddChar (x + y) *
            ∑ ψ ∈ Pset, ψ ((huN0.unit * hun.unit⁻¹ : (ZMod (p ^ (k + 1)))ˣ) * x * y)) =
        (Nat.totient (p ^ (k + 1)) : ℂ) *
          twistedPrimePowKloostermanSum η hem 1
            ((hun.unit * huN0.unit⁻¹ : (ZMod (p ^ (k + 1)))ˣ) : ZMod (p ^ (k + 1))) := by
      simp_rw [Pset, sum_primitive_dirichletCharacter_primePow hp hk1, mul_sub,
        Finset.sum_sub_distrib]
      have h_old_zero : (∑ x : ZMod (p ^ (k + 1)), ∑ y : ZMod (p ^ (k + 1)),
          ηLift y * ZMod.stdAddChar (x + y) *
            if ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k))
                ((huN0.unit * hun.unit⁻¹ : (ZMod (p ^ (k + 1)))ˣ) * x * y) = 1
            then (Nat.totient (p ^ k) : ℂ) else 0) = 0 := by
        let δ : ZMod (p ^ (k + 1)) := ((p ^ k : ℕ) : ZMod (p ^ (k + 1)))
        have hδ_ne : δ ≠ 0 := by
          intro h0
          have hdvd := (ZMod.natCast_eq_zero_iff (p ^ k) (p ^ (k + 1))).mp h0
          have hle := Nat.le_of_dvd (pow_pos hp.pos k) hdvd
          exact absurd hle (not_le.mpr (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self k)))
        have heδ_ne : ZMod.stdAddChar δ ≠ 1 := by
          intro h1
          have h0 : ZMod.toCircle δ = 1 := Circle.coe_injective h1
          have h0' : ZMod.toCircle δ = ZMod.toCircle (0 : ZMod (p ^ (k + 1))) := by
            rw [h0, AddChar.map_zero_eq_one]
          exact hδ_ne (ZMod.injective_toCircle h0')
        refine eq_zero_of_mul_eq_self_left heδ_ne ?_
        rw [Finset.mul_sum]
        refine Finset.sum_equiv (Equiv.addRight δ) (fun _ ↦ by simp) fun x _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hcast_shift : ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k))
            ((huN0.unit * hun.unit⁻¹ : (ZMod (p ^ (k + 1)))ˣ) * (x + δ) * y) =
            ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k))
              ((huN0.unit * hun.unit⁻¹ : (ZMod (p ^ (k + 1)))ˣ) * x * y) := by
          have hδ0 : ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k)) δ = 0 := by
            dsimp only [δ]
            rw [map_natCast, ZMod.natCast_self]
          simp only [map_mul, map_add, hδ0, add_zero]
        simp only [Equiv.coe_addRight, hcast_shift]
        rw [show x + δ + y = δ + (x + y) by ring,
          AddChar.map_add_eq_mul ZMod.stdAddChar δ (x + y)]
        ring
      rw [h_old_zero, sub_zero, Finset.sum_comm]
      have h_main : (∑ y : ZMod (p ^ (k + 1)), ∑ x : ZMod (p ^ (k + 1)),
          ηLift y * ZMod.stdAddChar (x + y) *
            if ((huN0.unit * hun.unit⁻¹ : (ZMod (p ^ (k + 1)))ˣ) : ZMod (p ^ (k + 1))) * x * y = 1
            then (Nat.totient (p ^ (k + 1)) : ℂ) else 0) =
          (Nat.totient (p ^ (k + 1)) : ℂ) *
            ∑ y : (ZMod (p ^ (k + 1)))ˣ,
              ηLift (y : ZMod (p ^ (k + 1))) *
                ZMod.stdAddChar ((y : ZMod (p ^ (k + 1))) +
                  ((hun.unit * huN0.unit⁻¹ : (ZMod (p ^ (k + 1)))ˣ) : ZMod (p ^ (k + 1))) *
                    ((y⁻¹ : (ZMod (p ^ (k + 1)))ˣ) : ZMod (p ^ (k + 1)))) := by
        rw [Finset.mul_sum]
        have hsum_u : ∀ y : ZMod (p ^ (k + 1)),
            (∑ x : ZMod (p ^ (k + 1)), ηLift y * ZMod.stdAddChar (x + y) *
              if ((huN0.unit * hun.unit⁻¹ : (ZMod (p ^ (k + 1)))ˣ) : ZMod (p ^ (k + 1))) * x * y = 1
              then (Nat.totient (p ^ (k + 1)) : ℂ) else 0) =
            if hy : IsUnit y then
              (Nat.totient (p ^ (k + 1)) : ℂ) *
                (ηLift y * ZMod.stdAddChar (y +
                  ((hun.unit * huN0.unit⁻¹ : (ZMod (p ^ (k + 1)))ˣ) : ZMod (p ^ (k + 1))) *
                    ((hy.unit⁻¹ : (ZMod (p ^ (k + 1)))ˣ) : ZMod (p ^ (k + 1)))))
            else 0 := fun y ↦ by
          by_cases hy : IsUnit y
          · simp only [hy, ↓reduceDIte]
            let x₀ : ZMod (p ^ (k + 1)) :=
              ((hun.unit * huN0.unit⁻¹ : (ZMod (p ^ (k + 1)))ˣ) : ZMod (p ^ (k + 1))) *
              ((hy.unit⁻¹ : (ZMod (p ^ (k + 1)))ˣ) : ZMod (p ^ (k + 1)))
            have hcond : ∀ x : ZMod (p ^ (k + 1)),
                (((huN0.unit * hun.unit⁻¹ : (ZMod (p ^ (k + 1)))ˣ) : ZMod (p ^ (k + 1))) * x * y =
                  1) ↔ x = x₀ := fun x ↦ by
              constructor
              · intro h1
                have h2 := congrArg (fun z : ZMod (p ^ (k + 1)) ↦
                  ((hun.unit * huN0.unit⁻¹ : (ZMod (p ^ (k + 1)))ˣ) : ZMod (p ^ (k + 1))) *
                    ((hy.unit⁻¹ : (ZMod (p ^ (k + 1)))ˣ) : ZMod (p ^ (k + 1))) * z) h1
                have hL :
                    ((hun.unit * huN0.unit⁻¹ : (ZMod (p ^ (k + 1)))ˣ) : ZMod (p ^ (k + 1))) *
                      ((huN0.unit * hun.unit⁻¹ : (ZMod (p ^ (k + 1)))ˣ) : ZMod (p ^ (k + 1))) =
                    1 := by
                  rw [← Units.val_mul]
                  have hg : (hun.unit * huN0.unit⁻¹) * (huN0.unit * hun.unit⁻¹) = 1 := by
                    simp [mul_assoc]
                  rw [hg, Units.val_one]
                have hY : ((hy.unit⁻¹ : (ZMod (p ^ (k + 1)))ˣ) : ZMod (p ^ (k + 1))) * y = 1 := by
                  simp
                dsimp only [x₀]
                rw [mul_one] at h2
                rw [← h2]
                calc x = 1 * 1 * x := by ring
                  _ = (((hun.unit * huN0.unit⁻¹ : (ZMod (p ^ (k + 1)))ˣ) : ZMod (p ^ (k + 1))) *
                        ((huN0.unit * hun.unit⁻¹ : (ZMod (p ^ (k + 1)))ˣ) : ZMod (p ^ (k + 1)))) *
                      (((hy.unit⁻¹ : (ZMod (p ^ (k + 1)))ˣ) : ZMod (p ^ (k + 1))) * y) * x := by
                      rw [hL, hY]
                  _ = _ := by ring
              · rintro rfl
                dsimp only [x₀]
                have hL :
                    ((huN0.unit * hun.unit⁻¹ : (ZMod (p ^ (k + 1)))ˣ) : ZMod (p ^ (k + 1))) *
                      ((hun.unit * huN0.unit⁻¹ : (ZMod (p ^ (k + 1)))ˣ) : ZMod (p ^ (k + 1))) =
                    1 := by
                  rw [← Units.val_mul]
                  have hg : (huN0.unit * hun.unit⁻¹) * (hun.unit * huN0.unit⁻¹) = 1 := by
                    simp [mul_assoc]
                  rw [hg, Units.val_one]
                have hY : ((hy.unit⁻¹ : (ZMod (p ^ (k + 1)))ˣ) : ZMod (p ^ (k + 1))) * y = 1 := by
                  simp
                calc ((huN0.unit * hun.unit⁻¹ : (ZMod (p ^ (k + 1)))ˣ) : ZMod (p ^ (k + 1))) *
                      (((hun.unit * huN0.unit⁻¹ : (ZMod (p ^ (k + 1)))ˣ) : ZMod (p ^ (k + 1))) *
                        ((hy.unit⁻¹ : (ZMod (p ^ (k + 1)))ˣ) : ZMod (p ^ (k + 1)))) * y
                    = (((huN0.unit * hun.unit⁻¹ : (ZMod (p ^ (k + 1)))ˣ) : ZMod (p ^ (k + 1))) *
                        ((hun.unit * huN0.unit⁻¹ : (ZMod (p ^ (k + 1)))ˣ) : ZMod (p ^ (k + 1)))) *
                      (((hy.unit⁻¹ : (ZMod (p ^ (k + 1)))ˣ) : ZMod (p ^ (k + 1))) * y) := by ring
                  _ = 1 := by rw [hL, hY, mul_one]
            simp only [hcond, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            rw [add_comm x₀ y]; ring
          · simp only [hy, ↓reduceDIte]
            refine Finset.sum_eq_zero fun x _ ↦ ?_
            rw [MulChar.map_nonunit ηLift hy, zero_mul, zero_mul]
        simp_rw [hsum_u]
        refine (Finset.sum_of_injOn (fun u : (ZMod (p ^ (k + 1)))ˣ ↦ (u : ZMod (p ^ (k + 1))))
          Units.val_injective.injOn (fun _ _ ↦ Finset.mem_univ _) (fun y _ hy ↦ ?_)
          (fun u _ ↦ ?_)).symm
        · have hnu : ¬ IsUnit y := by
            rintro ⟨u, rfl⟩
            exact hy ⟨u, Finset.mem_univ u, rfl⟩
          simp [hnu]
        · simp only [u.isUnit, ↓reduceDIte]
          have hu : u.isUnit.unit = u := Units.ext u.isUnit.unit_spec
          rw [hu]
      rw [h_main]
      congr 1
      unfold twistedPrimePowKloostermanSum
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [DirichletCharacter.changeLevel_eq_cast_of_dvd η (pow_dvd_pow p hem) y, one_mul]
      rfl
    rw [hsum_expand, hdouble]
    have hK_bd := norm_twistedPrimePowKloostermanSum_le hp hm η isUnit_one
      (hun.unit * huN0.unit⁻¹).isUnit
    have hcard_P : Pset.card = (p - 1) * Nat.totient (p ^ k) := by
      simpa using card_primitive_dirichletCharacter_primePow hp hm2
    have htot_m : Nat.totient (p ^ (k + 1)) = p * Nat.totient (p ^ k) := by
      rw [Nat.totient_prime_pow hp (Nat.succ_pos k), Nat.totient_prime_pow hp hk1, Nat.succ_sub_one]
      have hpow : p ^ k = p * p ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
      rw [hpow, mul_assoc]
    have hratio : (Pset.card : ℝ)⁻¹ * (Nat.totient (p ^ (k + 1)) : ℝ) ≤ 2 := by
      rw [hcard_P, htot_m, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp.pos, Nat.cast_one]
      have htot_pos : (0 : ℝ) < (Nat.totient (p ^ k) : ℝ) :=
        Nat.cast_pos.mpr (Nat.totient_pos.mpr (pow_pos hp.pos _))
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := mod_cast hp.two_le
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      rw [mul_inv]
      field_simp [htot_pos.ne', hp1_pos.ne']
      linarith
    have hpm_pos : (0 : ℝ) < ((p ^ (k + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hp.pos (k + 1))
    have hsq_pm : Real.sqrt ((p ^ (k + 1) : ℕ) : ℝ) * Real.sqrt ((p ^ (k + 1) : ℕ) : ℝ) =
        ((p ^ (k + 1) : ℕ) : ℝ) :=
      Real.mul_self_sqrt hpm_pos.le
    rw [norm_mul, norm_mul, norm_mul, norm_mul, hηn_norm, one_mul, norm_inv, norm_inv,
      Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
    calc (Pset.card : ℝ)⁻¹ * (((p ^ (k + 1) : ℕ) : ℝ)⁻¹ *
          ((Nat.totient (p ^ (k + 1)) : ℝ) *
            ‖twistedPrimePowKloostermanSum η hem 1
              ((hun.unit * huN0.unit⁻¹ : (ZMod (p ^ (k + 1)))ˣ) : ZMod (p ^ (k + 1)))‖))
        = ((Pset.card : ℝ)⁻¹ * (Nat.totient (p ^ (k + 1)) : ℝ)) * (((p ^ (k + 1) : ℕ) : ℝ)⁻¹ *
            ‖twistedPrimePowKloostermanSum η hem 1
              ((hun.unit * huN0.unit⁻¹ : (ZMod (p ^ (k + 1)))ˣ) : ZMod (p ^ (k + 1)))‖) := by ring
      _ ≤ 2 * (((p ^ (k + 1) : ℕ) : ℝ)⁻¹ *
            (4 * Real.sqrt p * Real.sqrt ((p ^ (k + 1) : ℕ) : ℝ))) :=
          mul_le_mul hratio
            (mul_le_mul_of_nonneg_left hK_bd (inv_nonneg.mpr hpm_pos.le))
            (by positivity) (by norm_num)
      _ = 8 * Real.sqrt p / Real.sqrt ((p ^ (k + 1) : ℕ) : ℝ) := by
          have hsr_ne : Real.sqrt ((p ^ (k + 1) : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpm_pos).ne'
          have hinv_sq : ((p ^ (k + 1) : ℕ) : ℝ)⁻¹ * Real.sqrt ((p ^ (k + 1) : ℕ) : ℝ) =
              (Real.sqrt ((p ^ (k + 1) : ℕ) : ℝ))⁻¹ := by
            conv_lhs => arg 1; arg 1; rw [← hsq_pm]
            field_simp [hsr_ne]
          calc 2 * (((p ^ (k + 1) : ℕ) : ℝ)⁻¹ *
                (4 * Real.sqrt p * Real.sqrt ((p ^ (k + 1) : ℕ) : ℝ)))
              = 8 * Real.sqrt p *
                (((p ^ (k + 1) : ℕ) : ℝ)⁻¹ * Real.sqrt ((p ^ (k + 1) : ℕ) : ℝ)) := by ring
            _ = 8 * Real.sqrt p * (Real.sqrt ((p ^ (k + 1) : ℕ) : ℝ))⁻¹ := by rw [hinv_sq]
            _ = 8 * Real.sqrt p / Real.sqrt ((p ^ (k + 1) : ℕ) : ℝ) := (div_eq_mul_inv _ _).symm
  · have hsum0 : (∑ ψ ∈ Pset, ψ N₀ * ψ⁻¹ n * (η (n : ZMod (p ^ e)))⁻¹ *
        (gaussSum ψ ZMod.stdAddChar *
          gaussSum (ψ * DirichletCharacter.changeLevel (pow_dvd_pow p hem) η) ZMod.stdAddChar /
            ((p ^ (k + 1) : ℕ) : ℂ))) = 0 := by
      refine Finset.sum_eq_zero fun ψ _ ↦ ?_
      have hnu : ¬ IsUnit (n : ZMod (p ^ (k + 1))) := by
        rw [ZMod.isUnit_iff_coprime]
        exact fun hc ↦ hnp (hc.of_dvd_right (dvd_pow_self p (by omega)))
      rw [MulChar.map_nonunit ψ⁻¹ hnu, mul_zero, zero_mul, zero_mul]
    rw [hsum0, mul_zero, norm_zero]
    positivity

end PrimitiveGaussAverage

end PaperLib.NumberTheory.Iwasawa.KatoCohortAssembly
