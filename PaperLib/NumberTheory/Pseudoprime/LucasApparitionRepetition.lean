/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.LinearRecurrence.Lucas

import PaperLib.NumberTheory.LucasLehmer.ModPrime
import Mathlib.Data.Nat.Factorization.PrimePow

/-!
# Lucas Sequences: Laws of Apparition and Repetition

This module develops structural divisibility laws for two-parameter Lucas sequences
$(U_n(P, Q))_{n \ge 0}$ and $(V_n(P, Q))_{n \ge 0}$ over commutative rings and the integers
under standard Lean axioms, bridging to the canonical rank of apparition `lucasRank` from
`PaperLib.NumberTheory.LehmerSequence.LucasBridge` and the odd-prime theory of
`PaperLib.NumberTheory.LucasLehmer.ModPrime`.

## Main results

* `PaperLib.NumberTheory.Pseudoprime.lucasU_sub_legendreSym`: Law of Apparition congruence
  $p \mid U_{|p - (D/p)|}(P, Q)$ for odd primes $p \nmid Q$.
* `PaperLib.NumberTheory.Pseudoprime.lucasSequence_rankOfApparition_dvd`: rank-of-apparition
  divisibility $r \mid |p - (D/p)|$ and $p \mid U_m(P, Q) \iff r \mid m$ for
  $r = \mathrm{lucasRank}\,P\,Q\,p$.
* `PaperLib.NumberTheory.Pseudoprime.two_dvd_sub_legendreSym_div_rank`: half-period parity
  criterion $2 \mid |p - (D/p)| / r \iff (Q/p) = 1$.
* `PaperLib.NumberTheory.Pseudoprime.lucasU_mul_eq_mul`: multiplicative composition law
  $U_{mk}(P, Q) = U_m(P, Q) \cdot U_k(V_m(P, Q), Q^m)$ over any commutative ring.
* `PaperLib.NumberTheory.Pseudoprime.two_pow_mul_lucasU_odd_eq`: odd-index binomial identity
  $2^{2m} U_{2m+1}(P, Q) = \sum_{k=0}^{m} \binom{2m+1}{2k+1} P^{2m-2k} (P^2 - 4Q)^k$.
* `PaperLib.NumberTheory.Pseudoprime.lucasSequence_lawOfRepetition`: Lucas Law of Repetition
  $v_p(U_{m p^e k}(P, Q)) = v_p(U_m(P, Q)) + e$.

## References

* É. Lucas, *Théorie des fonctions numériques simplement périodiques*, Amer. J. Math. **1**
  (1878), 184–240, 289–321.
* R. D. Carmichael, *On the numerical factors of the arithmetic forms alpha^n +- beta^n*,
  Ann. of Math. (2) **15** (1913), 30–70.
* [H. Cohen, *A Course in Computational Algebraic Number Theory*][cohen1993] (1993), Graduate
  Texts in Mathematics **138**, Springer-Verlag, Berlin, doi:10.1007/978-3-662-02945-9.

## Tags

lucas sequence, law of apparition, law of repetition, rank of apparition, divisibility
-/

public section

namespace PaperLib.NumberTheory.Pseudoprime

/-! ### Law of Apparition and Rank Divisibility -/

section LawOfApparitionAndRepetition

/-- **Lucas Law of Apparition (congruence part)**: for any odd prime `p` (`p ≠ 2`) and
integers `P, Q` with `¬ (p : ℤ) ∣ Q`, `p ∣ U_{|p - (D/p)|}(P, Q)` where `D = P ^ 2 - 4 * Q`. -/
theorem lucasU_sub_legendreSym {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {P Q : ℤ}
    (hpQ : ¬ (p : ℤ) ∣ Q) :
    (p : ℤ) ∣ LinearRecurrence.lucasU P Q ((p : ℤ) - legendreSym p (P ^ 2 - 4 * Q)).natAbs :=
  LucasSequence.int_dvd_lucasU_sub_legendreSym hp2 hpQ

/-- **Lucas rank-of-apparition divisibility theorem**: for any odd prime `p` (`p ≠ 2`) and
integers `P, Q` with `¬ (p : ℤ) ∣ Q`, the canonical rank `r = lucasRank P Q p` divides
`((p : ℤ) - legendreSym p (P ^ 2 - 4 * Q)).natAbs` and satisfies
`(p : ℤ) ∣ U_m(P, Q) ↔ r ∣ m` for all `m`. -/
theorem lucasSequence_rankOfApparition_dvd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {P Q : ℤ}
    (hpQ : ¬ (p : ℤ) ∣ Q) :
    lucasRank P Q p ∣ ((p : ℤ) - legendreSym p (P ^ 2 - 4 * Q)).natAbs ∧
      ∀ m : ℕ, (p : ℤ) ∣ LinearRecurrence.lucasU P Q m ↔ lucasRank P Q p ∣ m :=
  ⟨LucasSequence.lucasRank_dvd_sub_legendreSym hp2 hpQ,
    LucasSequence.int_dvd_lucasU_iff_lucasRank_dvd Fact.out hp2 hpQ⟩

/-- **Half-period parity criterion**: for an odd prime `p` (`p ≠ 2`) and `P, Q : ℤ` with
`¬ (p : ℤ) ∣ Q` and `¬ (p : ℤ) ∣ P ^ 2 - 4 * Q`, the quotient
`((p : ℤ) - legendreSym p (P ^ 2 - 4 * Q)).natAbs / lucasRank P Q p` is even if and only if
`legendreSym p Q = 1`. -/
theorem two_dvd_sub_legendreSym_div_rank {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {P Q : ℤ}
    (hpQ : ¬ (p : ℤ) ∣ Q) (hpD : ¬ (p : ℤ) ∣ P ^ 2 - 4 * Q) :
    2 ∣ ((p : ℤ) - legendreSym p (P ^ 2 - 4 * Q)).natAbs / lucasRank P Q p ↔
      legendreSym p Q = 1 :=
  LucasSequence.two_dvd_sub_legendreSym_div_lucasRank_iff hp2 hpQ hpD

/-! ### Multiplicative Composition, Binomial Expansion, and Law of Repetition -/

/-- Multiplicative composition law for `LinearRecurrence.lucasU`:
$U_{m k}(P, Q) = U_m(P, Q) \cdot U_k(V_m(P, Q), Q^m)$ over any commutative ring `R`. -/
theorem lucasU_mul_eq_mul {R : Type*} [CommRing R] (P Q : R) (m k : ℕ) :
    LinearRecurrence.lucasU P Q (m * k) =
      LinearRecurrence.lucasU P Q m *
        LinearRecurrence.lucasU (LinearRecurrence.lucasV P Q m) (Q ^ m) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [LinearRecurrence.lucasU_mul_add_two, LinearRecurrence.lucasU_add_two, ih1, ih0]
    ring

/-- Binomial-expansion identity for odd-index Lucas numbers over any commutative ring `R`:
$2^{2m} U_{2m+1}(P, Q) = \sum_{k=0}^{m} \binom{2m+1}{2k+1} P^{2m-2k} (P^2 - 4Q)^k$. -/
theorem two_pow_mul_lucasU_odd_eq {R : Type*} [CommRing R] (P Q : R) (m : ℕ) :
    (2 : R) ^ (2 * m) * LinearRecurrence.lucasU P Q (2 * m + 1) =
      ∑ k ∈ Finset.range (m + 1),
        ((Nat.choose (2 * m + 1) (2 * k + 1) : ℕ) : R) *
          P ^ (2 * m - 2 * k) * (P ^ 2 - 4 * Q) ^ k := by
  simpa only [Nat.mul_sub_left_distrib] using LucasSequence.two_pow_mul_lucasU_odd P Q m

private lemma not_dvd_lucasU_of_dvd_disc {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {V Q' : ℤ}
    (hpQ' : ¬ (p : ℤ) ∣ Q') (hdisc : (p : ℤ) ∣ V ^ 2 - 4 * Q') {k : ℕ} (hk : ¬ p ∣ k) :
    ¬ (p : ℤ) ∣ LinearRecurrence.lucasU V Q' k := by
  have : Fact p.Prime := ⟨hp⟩
  have hmap := LinearRecurrence.map_lucasU (Int.castRingHom (ZMod p)) V Q' k
  simp only [eq_intCast] at hmap
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hmap]
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  let a : ZMod p := (2 : ZMod p)⁻¹ * (V : ZMod p)
  have hV_z : (V : ZMod p) = 2 * a := by
    dsimp only [a]
    rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul]
  have hdisc_z : ((V ^ 2 - 4 * Q' : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdisc
  have hQ'_z : (Q' : ZMod p) = a ^ 2 := by
    have h4 : (2 * (2 : ZMod p)⁻¹) ^ 2 = 1 := by rw [mul_inv_cancel₀ h2, one_pow]
    have hVQ : (V : ZMod p) ^ 2 = 4 * (Q' : ZMod p) := by
      push_cast at hdisc_z
      exact sub_eq_zero.mp hdisc_z
    dsimp only [a]
    calc
      (Q' : ZMod p) = (2 * (2 : ZMod p)⁻¹) ^ 2 * (Q' : ZMod p) := by rw [h4, one_mul]
      _ = ((2 : ZMod p)⁻¹) ^ 2 * (4 * (Q' : ZMod p)) := by ring
      _ = ((2 : ZMod p)⁻¹) ^ 2 * (V : ZMod p) ^ 2 := by rw [hVQ]
      _ = ((2 : ZMod p)⁻¹ * (V : ZMod p)) ^ 2 := by ring
  have ha_ne : a ≠ 0 := by
    intro ha0
    rw [ha0, zero_pow two_ne_zero] at hQ'_z
    exact hpQ' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hQ'_z)
  have hk_pos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · exact absurd (dvd_zero p) hk
    · exact hk1
  have hk_ne : (k : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  rw [hV_z, hQ'_z, LinearRecurrence.lucasU_eq_of_repeated_root a hk_pos]
  exact mul_ne_zero hk_ne (pow_ne_zero (k - 1) ha_ne)

private lemma factorization_lucasU_mul_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {P Q : ℤ}
    (hpQ : ¬ (p : ℤ) ∣ Q) {m : ℕ} (hm_dvd : (p : ℤ) ∣ LinearRecurrence.lucasU P Q m)
    (hne : LinearRecurrence.lucasU P Q (m * p) ≠ 0) :
    (LinearRecurrence.lucasU P Q (m * p)).natAbs.factorization p =
      (LinearRecurrence.lucasU P Q m).natAbs.factorization p + 1 := by
  -- Step 1: Factor `U_{mp}(P, Q) = U_m(P, Q) * U_p(V_m(P, Q), Q^m)` and exclude zero factors.
  have hm_ne : LinearRecurrence.lucasU P Q m ≠ 0 := by
    intro h0
    have hdvd := LinearRecurrence.lucasU_dvd_of_dvd P Q (dvd_mul_right m p)
    rw [h0, zero_dvd_iff] at hdvd
    exact hne hdvd
  let V := LinearRecurrence.lucasV P Q m
  let Q' := Q ^ m
  have hmul : LinearRecurrence.lucasU P Q (m * p) =
      LinearRecurrence.lucasU P Q m * LinearRecurrence.lucasU V Q' p :=
    lucasU_mul_eq_mul P Q m p
  have hU_Vp_ne : LinearRecurrence.lucasU V Q' p ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact hne hmul
  -- Step 2: Show `p ^ 2 ∣ V ^ 2 - 4 * Q'` and `p ∤ V` via the discriminant identity.
  have hdisc_eq : V ^ 2 - 4 * Q' = (P ^ 2 - 4 * Q) * LinearRecurrence.lucasU P Q m ^ 2 := by
    dsimp only [V, Q']
    have h := LinearRecurrence.lucasV_sq_sub_discriminant_mul_lucasU_sq P Q m
    linear_combination h
  have hp2_dvd_disc : (p : ℤ) ^ 2 ∣ V ^ 2 - 4 * Q' := by
    rw [hdisc_eq]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hm_dvd 2) _
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_ndvd_Q' : ¬ (p : ℤ) ∣ Q' := fun hdiv ↦ hpQ (hp_int.dvd_of_dvd_pow hdiv)
  have hp_ndvd_V : ¬ (p : ℤ) ∣ V := by
    intro hpV
    have hp_dvd_disc : (p : ℤ) ∣ V ^ 2 - 4 * Q' :=
      dvd_trans (dvd_pow_self (p : ℤ) two_ne_zero) hp2_dvd_disc
    have hp_dvd_4Q' : (p : ℤ) ∣ 4 * Q' := by
      have h := dvd_sub (dvd_pow hpV two_ne_zero) hp_dvd_disc
      rwa [sub_sub_cancel] at h
    rcases hp_int.dvd_or_dvd hp_dvd_4Q' with hp4 | hQ'
    · have hp2_dvd : p ∣ 4 := Int.natCast_dvd_natCast.mp hp4
      have hle : p ≤ 2 :=
        Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using hp2_dvd))
      exact hp2 (le_antisymm hle hp.two_le)
    · exact hp_ndvd_Q' hQ'
  -- Step 3: Expand `2^(p-1) * U_p(V, Q')` via the odd-index binomial identity mod `p^2`.
  have hodd : Odd p := hp.odd_of_ne_two hp2
  let k := (p - 1) / 2
  have hk_eq : 2 * k + 1 = p := by obtain ⟨t, rfl⟩ := hodd; omega
  have hsum := two_pow_mul_lucasU_odd_eq V Q' k
  rw [hk_eq] at hsum
  have hsum_split :
      ∑ j ∈ Finset.range (k + 1),
        ((Nat.choose p (2 * j + 1) : ℕ) : ℤ) * V ^ (2 * k - 2 * j) * (V ^ 2 - 4 * Q') ^ j =
        (p : ℤ) * V ^ (p - 1) +
          ∑ j ∈ Finset.range k,
            ((Nat.choose p (2 * (j + 1) + 1) : ℕ) : ℤ) *
              V ^ (2 * k - 2 * (j + 1)) * (V ^ 2 - 4 * Q') ^ (j + 1) := by
    rw [Finset.sum_range_succ']
    simp only [mul_zero, pow_zero, mul_one, tsub_zero, show 2 * k = p - 1 by omega]
    rw [Nat.choose_one_right p]
    ring
  have hp2_dvd_tail : (p : ℤ) ^ 2 ∣ ∑ j ∈ Finset.range k,
      ((Nat.choose p (2 * (j + 1) + 1) : ℕ) : ℤ) *
        V ^ (2 * k - 2 * (j + 1)) * (V ^ 2 - 4 * Q') ^ (j + 1) := by
    refine Finset.dvd_sum fun j _ ↦ ?_
    exact dvd_mul_of_dvd_right (dvd_trans hp2_dvd_disc (dvd_pow_self _ (Nat.succ_ne_zero j))) _
  have hp_dvd_head : (p : ℤ) ∣ (p : ℤ) * V ^ (p - 1) := dvd_mul_right _ _
  have hp2_ndvd_head : ¬ (p : ℤ) ^ 2 ∣ (p : ℤ) * V ^ (p - 1) := by
    intro hd
    rw [sq] at hd
    have hp_pos_z : (0 : ℤ) < p := Nat.cast_pos.mpr hp.pos
    have hd' : (p : ℤ) ∣ V ^ (p - 1) := (mul_dvd_mul_iff_left hp_pos_z.ne').mp hd
    exact hp_ndvd_V (hp_int.dvd_of_dvd_pow hd')
  have hp_dvd_prod : (p : ℤ) ∣ (2 : ℤ) ^ (2 * k) * LinearRecurrence.lucasU V Q' p := by
    rw [hsum, hsum_split]
    exact dvd_add hp_dvd_head (dvd_trans (dvd_pow_self _ two_ne_zero) hp2_dvd_tail)
  have hp2_ndvd_prod : ¬ (p : ℤ) ^ 2 ∣ (2 : ℤ) ^ (2 * k) * LinearRecurrence.lucasU V Q' p := by
    intro hd
    rw [hsum, hsum_split] at hd
    have hhead : (p : ℤ) ^ 2 ∣ (p : ℤ) * V ^ (p - 1) := by
      have := dvd_sub hd hp2_dvd_tail
      rwa [add_sub_cancel_right] at this
    exact hp2_ndvd_head hhead
  have hp_ndvd_two_pow : ¬ (p : ℤ) ∣ (2 : ℤ) ^ (2 * k) := by
    intro h2
    have hle : p ≤ 2 :=
      Nat.le_of_dvd (by decide) (Int.natCast_dvd_natCast.mp (hp_int.dvd_of_dvd_pow h2))
    exact hp2 (le_antisymm hle hp.two_le)
  have hp_dvd_U : (p : ℤ) ∣ LinearRecurrence.lucasU V Q' p :=
    (hp_int.dvd_or_dvd hp_dvd_prod).resolve_left hp_ndvd_two_pow
  have hp2_ndvd_U : ¬ (p : ℤ) ^ 2 ∣ LinearRecurrence.lucasU V Q' p :=
    fun hd ↦ hp2_ndvd_prod (dvd_mul_of_dvd_right hd _)
  -- Step 4: Conclude `v_p(U_p(V, Q')) = 1` and apply multiplicativity of `factorization`.
  have hfac_Vp : (LinearRecurrence.lucasU V Q' p).natAbs.factorization p = 1 := by
    have h1 : 1 ≤ (LinearRecurrence.lucasU V Q' p).natAbs.factorization p :=
      (hp.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.mpr hU_Vp_ne)).mp
        (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hp_dvd_U))
    have hnot2 : ¬ 2 ≤ (LinearRecurrence.lucasU V Q' p).natAbs.factorization p := by
      intro h2
      have hdvd_nat : p ^ 2 ∣ (LinearRecurrence.lucasU V Q' p).natAbs :=
        (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hU_Vp_ne)).mpr h2
      have hdvd_int : (p : ℤ) ^ 2 ∣ LinearRecurrence.lucasU V Q' p :=
        Int.dvd_natAbs.mp (by exact_mod_cast hdvd_nat)
      exact hp2_ndvd_U hdvd_int
    omega
  rw [hmul, Int.natAbs_mul, Nat.factorization_mul (Int.natAbs_ne_zero.mpr hm_ne)
    (Int.natAbs_ne_zero.mpr hU_Vp_ne), Finsupp.add_apply, hfac_Vp]

/-- **Lucas Law of Repetition**: for an odd prime `p` (`p ≠ 2`), `P, Q : ℤ` with
`¬ (p : ℤ) ∣ Q`, and indices `m, k, e : ℕ` with `(p : ℤ) ∣ U_m(P, Q)`, `¬ p ∣ k`, and
`U_{m p^e k}(P, Q) ≠ 0`, the `p`-adic valuation increases by exactly `e`:
`v_p(U_{m p^e k}(P, Q)) = v_p(U_m(P, Q)) + e`. -/
theorem lucasSequence_lawOfRepetition {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {P Q : ℤ}
    (hpQ : ¬ (p : ℤ) ∣ Q) {m k e : ℕ} (hm : (p : ℤ) ∣ LinearRecurrence.lucasU P Q m)
    (hk : ¬ p ∣ k) (hne : LinearRecurrence.lucasU P Q (m * p ^ e * k) ≠ 0) :
    (LinearRecurrence.lucasU P Q (m * p ^ e * k)).natAbs.factorization p =
      (LinearRecurrence.lucasU P Q m).natAbs.factorization p + e := by
  let M := m * p ^ e
  have hUM_ne : LinearRecurrence.lucasU P Q M ≠ 0 := by
    intro h0
    have hdvd := LinearRecurrence.lucasU_dvd_of_dvd P Q (dvd_mul_right M k)
    rw [h0, zero_dvd_iff] at hdvd
    exact hne hdvd
  have hUM_dvd : (p : ℤ) ∣ LinearRecurrence.lucasU P Q M :=
    dvd_trans hm (LinearRecurrence.lucasU_dvd_of_dvd P Q (dvd_mul_right m (p ^ e)))
  have hmul : LinearRecurrence.lucasU P Q (M * k) =
      LinearRecurrence.lucasU P Q M *
        LinearRecurrence.lucasU (LinearRecurrence.lucasV P Q M) (Q ^ M) k :=
    lucasU_mul_eq_mul P Q M k
  have hUk_ne : LinearRecurrence.lucasU (LinearRecurrence.lucasV P Q M) (Q ^ M) k ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact hne hmul
  have hdisc : (p : ℤ) ∣ LinearRecurrence.lucasV P Q M ^ 2 - 4 * Q ^ M := by
    have h := LinearRecurrence.lucasV_sq_sub_discriminant_mul_lucasU_sq P Q M
    have heq : LinearRecurrence.lucasV P Q M ^ 2 - 4 * Q ^ M =
        (P ^ 2 - 4 * Q) * LinearRecurrence.lucasU P Q M ^ 2 := by
      linear_combination h
    rw [heq]
    exact dvd_mul_of_dvd_right (dvd_trans hUM_dvd (dvd_pow_self _ two_ne_zero)) _
  have hpQ_pow : ¬ (p : ℤ) ∣ Q ^ M := fun hdiv ↦
    hpQ ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hdiv)
  have hp_ndvd_Uk :
      ¬ (p : ℤ) ∣ LinearRecurrence.lucasU (LinearRecurrence.lucasV P Q M) (Q ^ M) k :=
    not_dvd_lucasU_of_dvd_disc hp hp2 hpQ_pow hdisc hk
  have hfac_Uk : (LinearRecurrence.lucasU (LinearRecurrence.lucasV P Q M)
      (Q ^ M) k).natAbs.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun hd ↦
      hp_ndvd_Uk (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd))
  have hfac_M : ∀ j : ℕ, LinearRecurrence.lucasU P Q (m * p ^ j) ≠ 0 →
      (LinearRecurrence.lucasU P Q (m * p ^ j)).natAbs.factorization p =
        (LinearRecurrence.lucasU P Q m).natAbs.factorization p + j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hne_succ
      have hidx : m * p ^ (j + 1) = (m * p ^ j) * p := by rw [pow_succ, mul_assoc]
      rw [hidx] at hne_succ ⊢
      have hne_j : LinearRecurrence.lucasU P Q (m * p ^ j) ≠ 0 := by
        intro h0
        have hdvd := LinearRecurrence.lucasU_dvd_of_dvd P Q (dvd_mul_right (m * p ^ j) p)
        rw [h0, zero_dvd_iff] at hdvd
        exact hne_succ hdvd
      have hstep := factorization_lucasU_mul_prime hp hp2 hpQ
        (dvd_trans hm (LinearRecurrence.lucasU_dvd_of_dvd P Q (dvd_mul_right m (p ^ j)))) hne_succ
      rw [hstep, ih hne_j]
      omega
  rw [hmul, Int.natAbs_mul, Nat.factorization_mul (Int.natAbs_ne_zero.mpr hUM_ne)
    (Int.natAbs_ne_zero.mpr hUk_ne), Finsupp.add_apply, hfac_Uk, add_zero]
  exact hfac_M e hUM_ne

-- Non-vacuity Fibonacci example for `lucasSequence_lawOfRepetition`:
-- `p = 5` divides `F_5 = 5`, `¬ 5 ∣ 2`, and `v_5(F_{5 * 5^1 * 2}) = v_5(F_{50}) = 1 + 1 = 2`.
example :
    (LinearRecurrence.lucasU (1 : ℤ) (-1) (5 * 5 ^ 1 * 2)).natAbs.factorization 5 =
      (LinearRecurrence.lucasU (1 : ℤ) (-1) 5).natAbs.factorization 5 + 1 ∧
      (LinearRecurrence.lucasU (1 : ℤ) (-1) 5).natAbs.factorization 5 = 1 := by
  have hne50 : LinearRecurrence.lucasU (1 : ℤ) (-1) (5 * 5 ^ 1 * 2) ≠ 0 := by
    rw [LinearRecurrence.lucasU_one_neg_one_eq_fib]
    exact_mod_cast (Nat.fib_pos.mpr (by decide : 0 < 5 * 5 ^ 1 * 2)).ne'
  have hrep := lucasSequence_lawOfRepetition (p := 5) (by decide) (by decide)
    (P := 1) (Q := -1) (by decide) (m := 5) (k := 2) (e := 1)
    (by decide) (by decide) hne50
  have h5 : (LinearRecurrence.lucasU (1 : ℤ) (-1) 5).natAbs.factorization 5 = 1 := by
    have hu5 : LinearRecurrence.lucasU (1 : ℤ) (-1) 5 = 5 := by decide
    rw [hu5]
    simp [Nat.Prime.factorization_self (by decide : Nat.Prime 5)]
  exact ⟨hrep, h5⟩

end LawOfApparitionAndRepetition

end PaperLib.NumberTheory.Pseudoprime
