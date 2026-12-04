module

public import Mathlib.FieldTheory.Finite.Basic

import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Roots and Prime-Order Elements in `(ZMod p)ˣ` and Factoring Reductions

This module formalizes four algorithmic number-theoretic results on multiplicative groups modulo
primes and composites:

1. **`q`-th powers and `q`-th roots in `(ZMod p)ˣ`** (`Computability.isQthPower_zmodUnits_iff`,
   `Computability.qthRootZModUnits`, `Computability.qthRootZModUnits_pow`): Euler's criterion for
   `q`-th powers modulo a prime `p` (`q ∣ p - 1`) and deterministic `q`-th root extraction by
   modular exponentiation whenever `Nat.Coprime q ((p - 1) / q)` (in particular when `q` is prime
   and `q ^ 2 ∤ p - 1`).
2. **Prime-order elements in `(ZMod p)ˣ` and `(ZMod n)ˣ`**
   (`Computability.orderOf_pow_div_eq_prime_iff`,
   `Computability.card_units_orderOf_pow_div_eq_prime`,
   `Computability.exists_orderOf_eq_prime_of_dvd_totient`): raising a uniform unit of `(ZMod p)ˣ`
   to `(p - 1) / q` yields an element of exact prime order `q` with exact density `(q - 1) / q`,
   and any prime `q ∣ φ(n)` is realized as an exact unit order in `(ZMod n)ˣ`.
3. **Black-box square-root oracle factoring reduction (Rabin)**
   (`Computability.nontrivial_sqrt_splits`, `Computability.card_sqrtOracleSplits_ge_half`,
   `Computability.sqrtOracle_factoring_amplified`): for every odd composite non-prime-power
   `n = p ^ e * b` (`p` odd prime, `e ≥ 1`, `b > 1` odd, `Nat.Coprime (p ^ e) b`) and every
   square-root oracle `A` on `(ZMod n)ˣ`, a CRT sign-flip involution shows that at least half of
   all units `r ∈ (ZMod n)ˣ` yield a nontrivial factor `gcd(r - A(r^2), n)` of `n`, amplifying to
   success probability at least `1 - 2 ^ (-t)` over `t` trials (`≥ 999 / 1000` for `t = 10`).
4. **Safe-prime discrete-log relation and even exponent-multiple factoring reductions**
   (`Computability.safePrime_dlog_relation_splits_or_multiple`,
   `Computability.card_splitsBySquaringChain_ge_half`,
   `Computability.rsa_even_exponent_amplified`): any discrete-log relation `α ^ M = 1` on a
   nontrivial quadratic residue modulo a safe-prime semiprime `n = p * q` either directly splits
   `n` via `gcd(α - 1, n)` or yields an even multiple `2 * M` of `lcm(p - 1, q - 1)`; and for any
   distinct odd primes `p, q` and any even multiple `E = 2 ^ s * u` (`s ≥ 1`, `Odd u`) of
   `p - 1` and `q - 1`, the Miller–Rabin squaring chain splits `n = p * q` for at least half of
   all units `r ∈ (ZMod n)ˣ`, amplifying to probability at least `1 - 2 ^ (-t)` over `t` trials.

## Main declarations

* `Computability.isQthPower_zmodUnits_iff`, `Computability.qthRootZModUnits`,
  `Computability.qthRootZModUnits_pow`, `Computability.qthRootZModUnits_pow_of_prime`.
* `Computability.orderOf_pow_div_eq_prime_iff`, `Computability.card_units_pow_div_eq_one`,
  `Computability.card_units_orderOf_pow_div_eq_prime`,
  `Computability.exists_orderOf_eq_prime_of_dvd_totient`.
* `Computability.IsNontrivialFactor`, `Computability.IsSqrtOracle`,
  `Computability.SqrtOracleSplits`, `Computability.nontrivial_sqrt_splits`,
  `Computability.card_sqrtOracleSplits_ge_half`, `Computability.sqrtOracle_factoring_amplified`.
* `Computability.SplitsBySquaringChain`, `Computability.safePrime_dlog_relation_splits_or_multiple`,
  `Computability.card_splitsBySquaringChain_ge_half`, `Computability.rsa_even_exponent_amplified`.
* `Computability.exists_factoring_reduction_witness`.
-/

@[expose] public section

namespace Computability

open Finset

/-! ### Amplification Helper on Finite Spaces -/

/-- If a predicate `P` holds on at least half of a finite type `α`, then the failure fraction over
`t` independent coordinates in `Fin t → α` is at most `2 ^ (-t)`, so the success count satisfies
`(2 ^ t - 1) * |α| ^ t ≤ 2 ^ t * |{v | ∃ i, P (v i)}|`. -/
theorem card_exists_ge_of_two_mul_card_ge {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] (hP : Fintype.card α ≤ 2 * (Finset.univ.filter P).card) (t : ℕ) :
    (2 ^ t - 1) * Fintype.card (Fin t → α) ≤
      2 ^ t * (Finset.univ.filter (fun v : Fin t → α ↦ ∃ i : Fin t, P (v i))).card := by
  let S_fail := Finset.univ.filter (fun x : α ↦ ¬ P x)
  have hsum_single : (Finset.univ.filter P).card + S_fail.card = Fintype.card α := by
    simpa [S_fail] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α)) P
  have hfail_le : 2 * S_fail.card ≤ Fintype.card α := by omega
  let F_t := Finset.univ.filter (fun v : Fin t → α ↦ ∀ i : Fin t, ¬ P (v i))
  have hFt_eq : F_t = Fintype.piFinset (fun _ : Fin t ↦ S_fail) := by
    ext v
    simp [F_t, S_fail, Fintype.mem_piFinset]
  have hFt_card : F_t.card = S_fail.card ^ t := by
    rw [hFt_eq, Fintype.card_piFinset_const]
  have hpow : 2 ^ t * F_t.card ≤ Fintype.card (Fin t → α) := by
    rw [hFt_card, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
    exact Nat.pow_le_pow_left hfail_le t
  have hcomp :
      (Finset.univ.filter (fun v : Fin t → α ↦ ∃ i : Fin t, P (v i))).card + F_t.card =
        Fintype.card (Fin t → α) := by
    have hneg : (fun v : Fin t → α ↦ ¬ ∃ i : Fin t, P (v i)) =
        (fun v : Fin t → α ↦ ∀ i : Fin t, ¬ P (v i)) := by
      ext v
      simp
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin t → α)))
      (fun v : Fin t → α ↦ ∃ i : Fin t, P (v i))
    simpa [F_t, hneg] using h
  have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  have hmul :
      2 ^ t * (Finset.univ.filter (fun v : Fin t → α ↦ ∃ i : Fin t, P (v i))).card +
        2 ^ t * F_t.card = 2 ^ t * Fintype.card (Fin t → α) := by
    rw [← mul_add, hcomp]
  have hsub : (2 ^ t - 1) * Fintype.card (Fin t → α) + Fintype.card (Fin t → α) =
      2 ^ t * Fintype.card (Fin t → α) := by
    rw [Nat.sub_mul, one_mul]
    exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by positivity))
  omega

/-! ### `q`-th Powers and `q`-th Roots in `(ZMod p)ˣ` -/

/-- **Euler-type `q`-th power criterion**: for a prime `p` and `q ∣ p - 1`, a unit `a ∈ (ZMod p)ˣ`
is a `q`-th power if and only if `a ^ ((p - 1) / q) = 1`. -/
theorem isQthPower_zmodUnits_iff {p q : ℕ} [Fact p.Prime] (hq : q ∣ p - 1) (a : (ZMod p)ˣ) :
    (∃ x : (ZMod p)ˣ, x ^ q = a) ↔ a ^ ((p - 1) / q) = 1 := by
  have hp : p.Prime := Fact.out
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hq0 : 0 < q := Nat.pos_of_dvd_of_pos hq hp1
  have hmul : q * ((p - 1) / q) = p - 1 := Nat.mul_div_cancel' hq
  constructor
  · rintro ⟨x, rfl⟩
    rw [← pow_mul, hmul]
    exact ZMod.units_pow_card_sub_one_eq_one p x
  · intro ha
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
    have hmem : a ∈ Subgroup.zpowers g := hg a
    rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨k, hk⟩
    have hkn : ∃ m : ℕ, g ^ m = a := by
      let m : ℕ := (k % ((p - 1 : ℕ) : ℤ)).toNat
      have hnonneg : 0 ≤ k % ((p - 1 : ℕ) : ℤ) := Int.emod_nonneg k (by positivity)
      have hmod : (m : ℤ) ≡ k [ZMOD ((p - 1 : ℕ) : ℤ)] := by
        dsimp [m]
        rw [Int.toNat_of_nonneg hnonneg]
        exact Int.mod_modEq k ((p - 1 : ℕ) : ℤ)
      have hmod' : (m : ℤ) ≡ k [ZMOD (orderOf g : ℤ)] := by rwa [hord]
      have hz : g ^ (m : ℤ) = g ^ k := zpow_eq_zpow_iff_modEq.mpr hmod'
      exact ⟨m, by rwa [zpow_natCast, hk] at hz⟩
    rcases hkn with ⟨m, rfl⟩
    rw [← pow_mul] at ha
    have hdvd : orderOf g ∣ m * ((p - 1) / q) := orderOf_dvd_of_pow_eq_one ha
    rw [hord] at hdvd
    have hdiv_pos : 0 < (p - 1) / q := Nat.div_pos (Nat.le_of_dvd hp1 hq) hq0
    have hqm : q ∣ m := by
      have hdvd' : q * ((p - 1) / q) ∣ m * ((p - 1) / q) := hmul.symm ▸ hdvd
      exact (Nat.mul_dvd_mul_iff_right hdiv_pos).mp hdvd'
    rcases hqm with ⟨r, rfl⟩
    exact ⟨g ^ r, by rw [← pow_mul, mul_comm]⟩

/-- Modular exponent used to extract `q`-th roots in `(ZMod p)ˣ` when
`Nat.Coprime q ((p - 1) / q)`. -/
def qthRootExp (p q : ℕ) : ℕ :=
  (Nat.gcdA q ((p - 1) / q) % (((p - 1) / q : ℕ) : ℤ)).toNat

lemma qthRootExp_def (p q : ℕ) :
    qthRootExp p q = (Nat.gcdA q ((p - 1) / q) % (((p - 1) / q : ℕ) : ℤ)).toNat :=
  rfl

/-- Deterministic `q`-th root extraction in `(ZMod p)ˣ` by modular exponentiation. -/
def qthRootZModUnits (p q : ℕ) (a : (ZMod p)ˣ) : (ZMod p)ˣ :=
  a ^ qthRootExp p q

lemma qthRootZModUnits_def (p q : ℕ) (a : (ZMod p)ˣ) :
    qthRootZModUnits p q a = a ^ qthRootExp p q :=
  rfl

@[simp]
lemma qthRootZModUnits_one (p q : ℕ) : qthRootZModUnits p q 1 = 1 := by
  rw [qthRootZModUnits_def, one_pow]

/-- Correctness of `qthRootZModUnits`: if `q ∣ p - 1`, `Nat.Coprime q ((p - 1) / q)`, and
`a ^ ((p - 1) / q) = 1`, then `(qthRootZModUnits p q a) ^ q = a`. -/
theorem qthRootZModUnits_pow {p q : ℕ} [Fact p.Prime] (hq : q ∣ p - 1)
    (hcop : Nat.Coprime q ((p - 1) / q)) {a : (ZMod p)ˣ} (ha : a ^ ((p - 1) / q) = 1) :
    (qthRootZModUnits p q a) ^ q = a := by
  have hp : p.Prime := Fact.out
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hq0 : 0 < q := Nat.pos_of_dvd_of_pos hq hp1
  set m := (p - 1) / q
  have hm0 : 0 < m := Nat.div_pos (Nat.le_of_dvd hp1 hq) hq0
  by_cases hm1 : m = 1
  · have ha1 : a = 1 := by simpa [m, hm1] using ha
    subst ha1
    simp [qthRootZModUnits_def]
  · have hm_gt : 1 < m := by omega
    have hbez : (q : ℤ) * Nat.gcdA q m + (m : ℤ) * Nat.gcdB q m = 1 := by
      have h := (Nat.gcd_eq_gcd_ab q m).symm
      rw [hcop.gcd_eq_one] at h
      simpa using h
    have hnonneg : 0 ≤ Nat.gcdA q m % (m : ℤ) := Int.emod_nonneg _ (by positivity)
    have hcast : (qthRootExp p q : ℤ) = Nat.gcdA q m % (m : ℤ) := by
      rw [qthRootExp_def, Int.toNat_of_nonneg hnonneg]
    have hmod_e : (qthRootExp p q : ℤ) ≡ Nat.gcdA q m [ZMOD m] := by
      rw [hcast]
      exact Int.mod_modEq _ _
    have hmod_prod : (q : ℤ) * (qthRootExp p q : ℤ) ≡ 1 [ZMOD m] := by
      have h1 : (q : ℤ) * (qthRootExp p q : ℤ) ≡ (q : ℤ) * Nat.gcdA q m [ZMOD m] :=
        hmod_e.mul_left (q : ℤ)
      refine h1.trans ?_
      rw [Int.modEq_iff_dvd]
      exact ⟨Nat.gcdB q m, by linarith⟩
    have hnat_mod : q * qthRootExp p q ≡ 1 [MOD m] :=
      Int.natCast_modEq_iff.mp (by simpa [Nat.cast_mul] using hmod_prod)
    have hpos_prod : 1 ≤ q * qthRootExp p q := by
      by_contra h0
      have hzero : q * qthRootExp p q = 0 := by omega
      rw [hzero] at hnat_mod
      have h1 : (0 : ℕ) % m = 1 % m := hnat_mod
      rw [Nat.zero_mod, Nat.mod_eq_of_lt hm_gt] at h1
      omega
    have hdvd : m ∣ q * qthRootExp p q - 1 := by
      have h1 : (q * qthRootExp p q - 1 : ℕ) % m = 0 := by
        have hsub : ((q * qthRootExp p q : ℕ) : ℤ) - 1 ≡ 0 [ZMOD m] := by
          have := (Int.natCast_modEq_iff.mpr hnat_mod).sub_right 1
          simpa using this
        have hcast_sub : (((q * qthRootExp p q - 1 : ℕ) : ℤ)) ≡ 0 [ZMOD m] := by
          simpa [Nat.cast_sub hpos_prod] using hsub
        exact Int.natCast_modEq_iff.mp hcast_sub
      exact Nat.dvd_of_mod_eq_zero h1
    rcases hdvd with ⟨t, ht⟩
    have hexp : qthRootExp p q * q = m * t + 1 := by
      rw [mul_comm]
      omega
    rw [qthRootZModUnits_def, ← pow_mul, hexp, pow_add, pow_mul, ha, one_pow, one_mul, pow_one]

/-- Specialization to a prime `q` with `q ∣ p - 1` and `¬ q ^ 2 ∣ p - 1`: `qthRootZModUnits p q`
extracts exact `q`-th roots of all `q`-th powers in `(ZMod p)ˣ`. -/
theorem qthRootZModUnits_pow_of_prime {p q : ℕ} [Fact p.Prime] (hq_prime : q.Prime)
    (hq : q ∣ p - 1) (hq2 : ¬ q ^ 2 ∣ p - 1) {a : (ZMod p)ˣ} (ha : a ^ ((p - 1) / q) = 1) :
    (qthRootZModUnits p q a) ^ q = a := by
  have hcop : Nat.Coprime q ((p - 1) / q) := by
    rw [hq_prime.coprime_iff_not_dvd]
    intro hdvd
    apply hq2
    rcases hdvd with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have hmul := Nat.mul_div_cancel' hq
    calc
      p - 1 = q * ((p - 1) / q) := hmul.symm
      _ = q * (q * t) := by rw [ht]
      _ = q ^ 2 * t := by ring
  exact qthRootZModUnits_pow hq hcop ha

/-! ### Prime-Order Elements in `(ZMod p)ˣ` and `(ZMod n)ˣ` -/

/-- For primes `p, q` with `q ∣ p - 1`, `u ^ ((p - 1) / q)` has exact order `q` if and only if
`u ^ ((p - 1) / q) ≠ 1`. -/
theorem orderOf_pow_div_eq_prime_iff {p q : ℕ} [Fact p.Prime] (hq_prime : q.Prime)
    (hq : q ∣ p - 1) (u : (ZMod p)ˣ) :
    orderOf (u ^ ((p - 1) / q)) = q ↔ u ^ ((p - 1) / q) ≠ 1 := by
  constructor
  · intro hord h1
    rw [h1, orderOf_one] at hord
    exact hq_prime.ne_one hord.symm
  · intro hne
    have hpow : (u ^ ((p - 1) / q)) ^ q = 1 := by
      rw [← pow_mul, Nat.div_mul_cancel hq]
      exact ZMod.units_pow_card_sub_one_eq_one p u
    have hdvd : orderOf (u ^ ((p - 1) / q)) ∣ q := orderOf_dvd_of_pow_eq_one hpow
    rcases (Nat.dvd_prime hq_prime).mp hdvd with h1 | hqEq
    · exact absurd (orderOf_eq_one_iff.mp h1) hne
    · exact hqEq

/-- Exactly `(p - 1) / q` units in `(ZMod p)ˣ` satisfy `u ^ ((p - 1) / q) = 1`. -/
theorem card_units_pow_div_eq_one {p q : ℕ} [Fact p.Prime] (hq : q ∣ p - 1) :
    ((Finset.univ : Finset (ZMod p)ˣ).filter (fun u ↦ u ^ ((p - 1) / q) = 1)).card =
      (p - 1) / q := by
  have hp : p.Prime := Fact.out
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hq0 : 0 < q := Nat.pos_of_dvd_of_pos hq hp1
  have hmul : q * ((p - 1) / q) = p - 1 := Nat.mul_div_cancel' hq
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  let f : Fin ((p - 1) / q) → (ZMod p)ˣ := fun i ↦ g ^ (q * i.val)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hmod_ord : q * i.val ≡ q * j.val [MOD orderOf g] := pow_eq_pow_iff_modEq.mp hij
    have hmod : q * i.val ≡ q * j.val [MOD p - 1] := by rwa [hord] at hmod_ord
    have hlt_i : q * i.val < p - 1 := by
      calc
        q * i.val < q * ((p - 1) / q) := Nat.mul_lt_mul_of_pos_left i.isLt hq0
        _ = p - 1 := hmul
    have hlt_j : q * j.val < p - 1 := by
      calc
        q * j.val < q * ((p - 1) / q) := Nat.mul_lt_mul_of_pos_left j.isLt hq0
        _ = p - 1 := hmul
    have heq : q * i.val = q * j.val := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt hlt_i, Nat.mod_eq_of_lt hlt_j] at hmod
      exact hmod
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hq0 heq)
  have hset : (Finset.univ : Finset (ZMod p)ˣ).filter (fun u ↦ u ^ ((p - 1) / q) = 1) =
      Finset.univ.image f := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hu
      rcases (isQthPower_zmodUnits_iff hq u).mpr hu with ⟨x, rfl⟩
      rcases Subgroup.mem_zpowers_iff.mp (hg x) with ⟨k, hk⟩
      let r : ℕ := (k % (((p - 1) / q : ℕ) : ℤ)).toNat
      have hdiv_pos : 0 < (p - 1) / q := Nat.div_pos (Nat.le_of_dvd hp1 hq) hq0
      have hnonneg : 0 ≤ k % (((p - 1) / q : ℕ) : ℤ) := Int.emod_nonneg k (by positivity)
      have hr_cast : (r : ℤ) = k % (((p - 1) / q : ℕ) : ℤ) := Int.toNat_of_nonneg hnonneg
      have hr_lt : r < (p - 1) / q := by
        have : (r : ℤ) < ((p - 1) / q : ℕ) := hr_cast ▸ Int.emod_lt_of_pos k (by positivity)
        exact_mod_cast this
      refine ⟨⟨r, hr_lt⟩, ?_⟩
      have hmod1 : (r : ℤ) ≡ k [ZMOD (((p - 1) / q : ℕ) : ℤ)] := by
        rw [hr_cast]
        exact Int.mod_modEq _ _
      have hmod2 : ((q * r : ℕ) : ℤ) ≡ (q : ℤ) * k [ZMOD ((p - 1 : ℕ) : ℤ)] := by
        rw [Nat.cast_mul, ← hmul, Nat.cast_mul]
        exact Int.ModEq.mul_left' hmod1
      have hmod2' : ((q * r : ℕ) : ℤ) ≡ (q : ℤ) * k [ZMOD (orderOf g : ℤ)] := by rwa [hord]
      have hz := zpow_eq_zpow_iff_modEq.mpr hmod2'
      dsimp [f]
      rw [← zpow_natCast, hz, mul_comm, zpow_mul, hk, zpow_natCast]
    · rintro ⟨i, rfl⟩
      dsimp [f]
      rw [← pow_mul, mul_comm q i.val, mul_assoc, hmul, pow_mul]
      exact ZMod.units_pow_card_sub_one_eq_one p (g ^ i.val)
  rw [hset, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

/-- Exact count of units `u ∈ (ZMod p)ˣ` for which `u ^ ((p - 1) / q)` has prime order `q`:
the count equals `(p - 1) - (p - 1) / q`, i.e., a `(q - 1) / q` fraction of `(ZMod p)ˣ`. -/
theorem card_units_orderOf_pow_div_eq_prime {p q : ℕ} [Fact p.Prime] (hq_prime : q.Prime)
    (hq : q ∣ p - 1) :
    ((Finset.univ : Finset (ZMod p)ˣ).filter (fun u ↦ orderOf (u ^ ((p - 1) / q)) = q)).card =
      (p - 1) - (p - 1) / q := by
  have hiff :
      (Finset.univ : Finset (ZMod p)ˣ).filter (fun u ↦ orderOf (u ^ ((p - 1) / q)) = q) =
        (Finset.univ : Finset (ZMod p)ˣ).filter (fun u ↦ u ^ ((p - 1) / q) ≠ 1) := by
    ext u
    simp [orderOf_pow_div_eq_prime_iff hq_prime hq]
  rw [hiff]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (ZMod p)ˣ)) (fun u ↦ u ^ ((p - 1) / q) = 1)
  rw [card_units_pow_div_eq_one hq, Finset.card_univ, ZMod.card_units] at hsum
  exact Nat.eq_sub_of_add_eq' hsum

/-- For every modulus `n ≥ 1` and every prime `q ∣ φ(n)`, there exists a unit `u ∈ (ZMod n)ˣ`
of exact order `q`. -/
theorem exists_orderOf_eq_prime_of_dvd_totient {n q : ℕ} (hn : 0 < n) (hq_prime : q.Prime)
    (hq : q ∣ Nat.totient n) :
    ∃ u : (ZMod n)ˣ, orderOf u = q := by
  have : NeZero n := ⟨by omega⟩
  have hcard : q ∣ Fintype.card (ZMod n)ˣ := by
    rwa [ZMod.card_units_eq_totient]
  exact exists_prime_orderOf_dvd_card q hcard (hp := ⟨hq_prime⟩)

/-! ### Black-Box Square-Root Oracle Factoring Reduction (Rabin) -/

/-- `d` is a nontrivial divisor of `n` (`1 < d < n` and `d ∣ n`). -/
def IsNontrivialFactor (n d : ℕ) : Prop :=
  1 < d ∧ d < n ∧ d ∣ n

lemma isNontrivialFactor_def (n d : ℕ) :
    IsNontrivialFactor n d ↔ 1 < d ∧ d < n ∧ d ∣ n :=
  Iff.rfl

@[simp]
lemma not_isNontrivialFactor_zero (n : ℕ) : ¬ IsNontrivialFactor n 0 := by
  simp [isNontrivialFactor_def]

@[simp]
lemma not_isNontrivialFactor_one (n : ℕ) : ¬ IsNontrivialFactor n 1 := by
  simp [isNontrivialFactor_def]

@[simp]
lemma not_isNontrivialFactor_self (n : ℕ) : ¬ IsNontrivialFactor n n := by
  simp [isNontrivialFactor_def]

/-- Decidability of `IsNontrivialFactor n d`. -/
instance (n d : ℕ) : Decidable (IsNontrivialFactor n d) :=
  inferInstanceAs (Decidable (1 < d ∧ d < n ∧ d ∣ n))

/-- Whenever two elements `x, y : ZMod n` (`n ≥ 2`) have the same square with `x ≠ y` and
`x ≠ -y`, `Nat.gcd (ZMod.val (x - y)) n` is a nontrivial factor of `n`. -/
theorem nontrivial_sqrt_splits {n : ℕ} (hn : 2 ≤ n) {x y : ZMod n}
    (hsq : x ^ 2 = y ^ 2) (hne : x ≠ y) (hne_neg : x ≠ -y) :
    IsNontrivialFactor n (Nat.gcd (ZMod.val (x - y)) n) := by
  have : NeZero n := ⟨by omega⟩
  have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hne
  have hadd_ne : x + y ≠ 0 := by
    intro h0
    exact hne_neg (eq_neg_of_add_eq_zero_left h0)
  have hval_pos : 0 < ZMod.val (x - y) := by
    by_contra h0
    have hz : ZMod.val (x - y) = 0 := by omega
    have hzero : x - y = 0 := by
      rw [← ZMod.natCast_zmod_val (x - y), hz, Nat.cast_zero]
    exact hsub_ne hzero
  have hval_lt : ZMod.val (x - y) < n := ZMod.val_lt (x - y)
  have hprod : (x - y) * (x + y) = 0 := by
    calc
      (x - y) * (x + y) = x ^ 2 - y ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr hsq
  have hnot_unit : ¬ IsUnit (x - y) := by
    rintro ⟨u, hu⟩
    have hmul : (u⁻¹ : (ZMod n)ˣ) * ((x - y) * (x + y)) = 0 := by rw [hprod, mul_zero]
    rw [← mul_assoc, ← hu, Units.inv_mul, one_mul] at hmul
    exact hadd_ne hmul
  have hnot_cop : ¬ Nat.Coprime (ZMod.val (x - y)) n := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact hnot_unit
  have hgcd_pos : 0 < Nat.gcd (ZMod.val (x - y)) n := Nat.gcd_pos_of_pos_right _ (by omega)
  have hgcd_ne_one : Nat.gcd (ZMod.val (x - y)) n ≠ 1 := hnot_cop
  have hgcd_le : Nat.gcd (ZMod.val (x - y)) n ≤ ZMod.val (x - y) := Nat.gcd_le_left n hval_pos
  exact ⟨by omega, by omega, Nat.gcd_dvd_right _ _⟩

/-- Specification of a black-box square-root oracle on `(ZMod n)ˣ`: on every quadratic residue `y`,
it returns a square root of `y`. -/
def IsSqrtOracle (n : ℕ) (A : (ZMod n)ˣ → (ZMod n)ˣ) : Prop :=
  ∀ y : (ZMod n)ˣ, (∃ r : (ZMod n)ˣ, r ^ 2 = y) → (A y) ^ 2 = y

lemma isSqrtOracle_def (n : ℕ) (A : (ZMod n)ˣ → (ZMod n)ˣ) :
    IsSqrtOracle n A ↔ ∀ y : (ZMod n)ˣ, (∃ r : (ZMod n)ˣ, r ^ 2 = y) → (A y) ^ 2 = y :=
  Iff.rfl

/-- Predicate asserting that querying square-root oracle `A` on `r ^ 2` splits `n` via
`gcd(r - A(r ^ 2), n)`. -/
def SqrtOracleSplits (n : ℕ) (A : (ZMod n)ˣ → (ZMod n)ˣ) (r : (ZMod n)ˣ) : Prop :=
  IsNontrivialFactor n (Nat.gcd (ZMod.val ((r : ZMod n) - (A (r ^ 2) : ZMod n))) n)

lemma sqrtOracleSplits_def (n : ℕ) (A : (ZMod n)ˣ → (ZMod n)ˣ) (r : (ZMod n)ˣ) :
    SqrtOracleSplits n A r ↔
      IsNontrivialFactor n (Nat.gcd (ZMod.val ((r : ZMod n) - (A (r ^ 2) : ZMod n))) n) :=
  Iff.rfl

/-- Decidability of `SqrtOracleSplits n A r`. -/
instance (n : ℕ) (A : (ZMod n)ˣ → (ZMod n)ˣ) (r : (ZMod n)ˣ) :
    Decidable (SqrtOracleSplits n A r) :=
  inferInstanceAs (Decidable
    (IsNontrivialFactor n (Nat.gcd (ZMod.val ((r : ZMod n) - (A (r ^ 2) : ZMod n))) n)))

private lemma zmod_odd_gt_one_unit_ne_neg {m : ℕ} (hm1 : 1 < m) (hm : Odd m) (u : (ZMod m)ˣ) :
    u ≠ -u := by
  intro heq
  have : NeZero m := ⟨by omega⟩
  have h2u : (2 : ZMod m) * (u : ZMod m) = 0 := by
    have hcast : (u : ZMod m) = -(u : ZMod m) := congrArg Units.val heq
    calc
      (2 : ZMod m) * (u : ZMod m) = (u : ZMod m) + (u : ZMod m) := by ring
      _ = (u : ZMod m) + -(u : ZMod m) := by nth_rw 2 [hcast]
      _ = 0 := add_neg_cancel _
  have h2 : (2 : ZMod m) = 0 := by
    have hmul := congrArg (fun z : ZMod m ↦ z * (u⁻¹ : (ZMod m)ˣ)) h2u
    simpa [mul_assoc] using hmul
  have hdvd : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp (by simpa using h2)
  rcases hm with ⟨k, rfl⟩
  have hle : 2 * k + 1 ≤ 2 := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma zmod_prime_pow_sq_eq_sq {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e)
    {u v : (ZMod (p ^ e))ˣ} (hsq : u ^ 2 = v ^ 2) :
    u = v ∨ u = -v := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have hprod : ((u : ZMod (p ^ e)) - (v : ZMod (p ^ e))) *
      ((u : ZMod (p ^ e)) + (v : ZMod (p ^ e))) = 0 := by
    have hcast : (u : ZMod (p ^ e)) ^ 2 = (v : ZMod (p ^ e)) ^ 2 := by
      simpa using congrArg Units.val hsq
    calc
      ((u : ZMod (p ^ e)) - (v : ZMod (p ^ e))) * ((u : ZMod (p ^ e)) + (v : ZMod (p ^ e)))
          = (u : ZMod (p ^ e)) ^ 2 - (v : ZMod (p ^ e)) ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr hcast
  let a : ℕ := ZMod.val ((u : ZMod (p ^ e)) - (v : ZMod (p ^ e)))
  let b : ℕ := ZMod.val ((u : ZMod (p ^ e)) + (v : ZMod (p ^ e)))
  have hdvd_prod : p ^ e ∣ a * b := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    exact hprod
  by_cases hpa : p ∣ a
  · have hpb : ¬ p ∣ b := by
      intro hpb
      have hp_sum : p ∣ a + b := Nat.dvd_add hpa hpb
      have hcast_sum : (((a + b : ℕ) : ZMod (p ^ e))) =
          (2 : ZMod (p ^ e)) * (u : ZMod (p ^ e)) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        ring
      have hp_dvd_pe : p ∣ p ^ e := dvd_pow_self p (by omega)
      have hcast_zero : (ZMod.castHom hp_dvd_pe (ZMod p))
          ((2 : ZMod (p ^ e)) * (u : ZMod (p ^ e))) = 0 := by
        rw [← hcast_sum, map_natCast, ZMod.natCast_eq_zero_iff]
        exact hp_sum
      rw [map_mul, map_ofNat] at hcast_zero
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h0
        have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
        rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
        · exact hp.ne_one h1
        · exact hp2 h2
      have hu_unit : IsUnit ((ZMod.castHom hp_dvd_pe (ZMod p)) (u : ZMod (p ^ e))) :=
        u.isUnit.map (ZMod.castHom hp_dvd_pe (ZMod p))
      have : Fact p.Prime := ⟨hp⟩
      rcases mul_eq_zero.mp hcast_zero with h20 | hu0
      · exact h2ne h20
      · exact hu_unit.ne_zero hu0
    have hcop : Nat.Coprime (p ^ e) b := (hp.coprime_iff_not_dvd.mpr hpb).pow_left e
    have hdvd_a : p ^ e ∣ a := hcop.dvd_of_dvd_mul_right hdvd_prod
    have hsub0 : (u : ZMod (p ^ e)) - (v : ZMod (p ^ e)) = 0 := by
      rw [← ZMod.natCast_zmod_val ((u : ZMod (p ^ e)) - (v : ZMod (p ^ e)))]
      exact (ZMod.natCast_eq_zero_iff a (p ^ e)).mpr hdvd_a
    exact Or.inl (Units.ext (sub_eq_zero.mp hsub0))
  · have hcop : Nat.Coprime (p ^ e) a := (hp.coprime_iff_not_dvd.mpr hpa).pow_left e
    have hdvd_b : p ^ e ∣ b := hcop.dvd_of_dvd_mul_left hdvd_prod
    have hadd0 : (u : ZMod (p ^ e)) + (v : ZMod (p ^ e)) = 0 := by
      rw [← ZMod.natCast_zmod_val ((u : ZMod (p ^ e)) + (v : ZMod (p ^ e)))]
      exact (ZMod.natCast_eq_zero_iff b (p ^ e)).mpr hdvd_b
    exact Or.inr (Units.ext (eq_neg_of_add_eq_zero_left hadd0))

private lemma units_crt_val_fst {a b : ℕ} (hcop : Nat.Coprime a b) (u : (ZMod (a * b))ˣ) :
    (((Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits u).1 :
      ZMod a) = (ZMod.chineseRemainder hcop (u : ZMod (a * b))).1 :=
  rfl

private lemma units_crt_val_snd {a b : ℕ} (hcop : Nat.Coprime a b) (u : (ZMod (a * b))ˣ) :
    (((Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits u).2 :
      ZMod b) = (ZMod.chineseRemainder hcop (u : ZMod (a * b))).2 :=
  rfl

private lemma gcd_mul_primes_eq_left {p q m : ℕ} (hq : q.Prime)
    (hp_dvd : p ∣ m) (hq_ndvd : ¬ q ∣ m) :
    Nat.gcd m (p * q) = p := by
  apply Nat.dvd_antisymm
  · have hcop : Nat.Coprime (Nat.gcd m (p * q)) q :=
      (hq.coprime_iff_not_dvd.mpr (fun h ↦ hq_ndvd (h.trans (Nat.gcd_dvd_left _ _)))).symm
    exact hcop.dvd_of_dvd_mul_right (Nat.gcd_dvd_right m (p * q))
  · exact Nat.dvd_gcd hp_dvd (dvd_mul_right p q)

private lemma gcd_mul_primes_eq_right {p q m : ℕ} (hp : p.Prime)
    (hp_ndvd : ¬ p ∣ m) (hq_dvd : q ∣ m) :
    Nat.gcd m (p * q) = q := by
  rw [mul_comm]
  exact gcd_mul_primes_eq_left hp hq_dvd hp_ndvd

/-- **Black-box square-root oracle factoring reduction (Rabin)**: for any odd composite
non-prime-power `n = p ^ e * b` (`p` odd prime, `e ≥ 1`, `b > 1` odd, `Nat.Coprime (p ^ e) b`)
and any square-root oracle `A` on `(ZMod n)ˣ`, at least half of all units `r ∈ (ZMod n)ˣ`
yield a nontrivial factor `gcd(r - A(r ^ 2), n)` of `n`. -/
theorem card_sqrtOracleSplits_ge_half {p e b : ℕ} [Fact p.Prime] [NeZero b]
    (hp2 : p ≠ 2) (he : 1 ≤ e) (hb1 : 1 < b) (hb_odd : Odd b) (hcop : Nat.Coprime (p ^ e) b)
    {A : (ZMod (p ^ e * b))ˣ → (ZMod (p ^ e * b))ˣ} (hA : IsSqrtOracle (p ^ e * b) A) :
    Fintype.card (ZMod (p ^ e * b))ˣ ≤
      2 * (Finset.univ.filter (SqrtOracleSplits (p ^ e * b) A)).card := by
  have hp : p.Prime := Fact.out
  have ha1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
  have hn2 : 2 ≤ p ^ e * b := by
    have : 2 * 2 ≤ p ^ e * b := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have ha_odd : Odd (p ^ e) := hp_odd.pow
  let eCRT : (ZMod (p ^ e * b))ˣ ≃* (ZMod (p ^ e))ˣ × (ZMod b)ˣ :=
    (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits
  let c : (ZMod (p ^ e * b))ˣ := eCRT.symm (-1, 1)
  have hc_sq : c ^ 2 = 1 := by
    apply eCRT.injective
    rw [map_pow, map_one, eCRT.apply_symm_apply]
    ext <;> simp
  let σ : (ZMod (p ^ e * b))ˣ → (ZMod (p ^ e * b))ˣ := fun r ↦ c * r
  have hσ_invol : ∀ r, σ (σ r) = r := fun r ↦ by
    dsimp [σ]
    rw [← mul_assoc, ← sq, hc_sq, one_mul]
  have hσ_sq : ∀ r, (σ r) ^ 2 = r ^ 2 := fun r ↦ by
    dsimp [σ]
    rw [mul_pow, hc_sq, one_mul]
  let S := Finset.univ.filter (SqrtOracleSplits (p ^ e * b) A)
  have hcover : ∀ r : (ZMod (p ^ e * b))ˣ, r ∈ S ∨ σ r ∈ S := by
    intro r
    set s := A (r ^ 2)
    have hs_sq : s ^ 2 = r ^ 2 := hA (r ^ 2) ⟨r, rfl⟩
    have hσ_oracle : A ((σ r) ^ 2) = s := by rw [hσ_sq]
    have hpair_sq : (eCRT s) ^ 2 = (eCRT r) ^ 2 := by
      rw [← map_pow, ← map_pow, hs_sq]
    have ha_sq : (eCRT s).1 ^ 2 = (eCRT r).1 ^ 2 := congrArg Prod.fst hpair_sq
    have ha_cases : (eCRT s).1 = (eCRT r).1 ∨ (eCRT s).1 = -(eCRT r).1 :=
      zmod_prime_pow_sq_eq_sq hp hp2 he ha_sq
    have hsplit_of : ∀ x : (ZMod (p ^ e * b))ˣ, x ^ 2 = s ^ 2 → x ≠ s → x ≠ -s →
        IsNontrivialFactor (p ^ e * b)
          (Nat.gcd (ZMod.val ((x : ZMod (p ^ e * b)) - (s : ZMod (p ^ e * b)))) (p ^ e * b)) := by
      intro x hxsq hxne hxneg
      refine nontrivial_sqrt_splits hn2 (by simpa using congrArg Units.val hxsq) ?_ ?_
      · intro h; exact hxne (Units.ext h)
      · intro h; exact hxneg (Units.ext h)
    have h_a_ne : (eCRT r).1 ≠ -(eCRT r).1 := zmod_odd_gt_one_unit_ne_neg ha1 ha_odd (eCRT r).1
    have h_b_ne : (eCRT r).2 ≠ -(eCRT r).2 := zmod_odd_gt_one_unit_ne_neg hb1 hb_odd (eCRT r).2
    have hσ_crt : eCRT (σ r) = (-(eCRT r).1, (eCRT r).2) := by
      dsimp [σ, c]
      rw [map_mul, eCRT.apply_symm_apply]
      ext <;> simp
    have heCRT_neg : ∀ u : (ZMod (p ^ e * b))ˣ, eCRT (-u) = (-(eCRT u).1, -(eCRT u).2) := fun u ↦ by
      apply Prod.ext
      · apply Units.ext
        rw [units_crt_val_fst, Units.val_neg, map_neg, Prod.fst_neg, Units.val_neg,
          units_crt_val_fst]
      · apply Units.ext
        rw [units_crt_val_snd, Units.val_neg, map_neg, Prod.snd_neg, Units.val_neg,
          units_crt_val_snd]
    by_cases hbr : (eCRT s).2 = (eCRT r).2
    · rcases ha_cases with har | har
      · right
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, sqrtOracleSplits_def,
          hσ_oracle]
        refine hsplit_of (σ r) (by rw [hσ_sq, hs_sq]) ?_ ?_
        · intro heq
          have h1 := congrArg (fun x ↦ (eCRT x).1) heq
          rw [hσ_crt, har] at h1
          exact h_a_ne h1.symm
        · intro heq
          have h2 := congrArg (fun x ↦ (eCRT x).2) heq
          rw [hσ_crt, heCRT_neg, hbr] at h2
          exact h_b_ne h2
      · left
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, sqrtOracleSplits_def]
        refine hsplit_of r hs_sq.symm ?_ ?_
        · intro heq
          have h1 := congrArg (fun x ↦ (eCRT x).1) heq
          rw [har] at h1
          exact h_a_ne h1
        · intro heq
          have h2 := congrArg (fun x ↦ (eCRT x).2) heq
          rw [heCRT_neg, hbr] at h2
          exact h_b_ne h2
    · by_cases hbn : (eCRT s).2 = -(eCRT r).2
      · rcases ha_cases with har | har
        · left
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, sqrtOracleSplits_def]
          refine hsplit_of r hs_sq.symm ?_ ?_
          · intro heq
            have h2 := congrArg (fun x ↦ (eCRT x).2) heq
            exact hbr h2.symm
          · intro heq
            have h1 := congrArg (fun x ↦ (eCRT x).1) heq
            rw [heCRT_neg, har] at h1
            exact h_a_ne h1
        · right
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, sqrtOracleSplits_def,
            hσ_oracle]
          refine hsplit_of (σ r) (by rw [hσ_sq, hs_sq]) ?_ ?_
          · intro heq
            have h2 := congrArg (fun x ↦ (eCRT x).2) heq
            rw [hσ_crt] at h2
            exact hbr h2.symm
          · intro heq
            have h1 := congrArg (fun x ↦ (eCRT x).1) heq
            rw [hσ_crt, heCRT_neg, har, neg_neg] at h1
            exact h_a_ne h1.symm
      · left
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, sqrtOracleSplits_def]
        refine hsplit_of r hs_sq.symm ?_ ?_
        · intro heq
          exact hbr (congrArg (fun x ↦ (eCRT x).2) heq).symm
        · intro heq
          have h2 := congrArg (fun x ↦ (eCRT x).2) heq
          rw [heCRT_neg] at h2
          exact hbn (by rw [h2, neg_neg])
  have huniv : (Finset.univ : Finset (ZMod (p ^ e * b))ˣ) ⊆ S ∪ S.image σ := by
    intro r _
    rcases hcover r with hr | hσr
    · exact Finset.mem_union_left _ hr
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨σ r, hσr, hσ_invol r⟩)
  change Fintype.card (ZMod (p ^ e * b))ˣ ≤ 2 * S.card
  calc
    Fintype.card (ZMod (p ^ e * b))ˣ = (Finset.univ : Finset (ZMod (p ^ e * b))ˣ).card := rfl
    _ ≤ (S ∪ S.image σ).card := Finset.card_le_card huniv
    _ ≤ S.card + (S.image σ).card := Finset.card_union_le _ _
    _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * S.card := by ring

/-- `t`-trial amplification of Rabin's square-root oracle factoring reduction: at least a
`1 - 2 ^ (-t)` fraction of `t`-tuples of units split `n = p ^ e * b` (in particular `≥ 999 / 1000`
for `t = 10`). -/
theorem sqrtOracle_factoring_amplified {p e b : ℕ} [Fact p.Prime] [NeZero b]
    (hp2 : p ≠ 2) (he : 1 ≤ e) (hb1 : 1 < b) (hb_odd : Odd b) (hcop : Nat.Coprime (p ^ e) b)
    {A : (ZMod (p ^ e * b))ˣ → (ZMod (p ^ e * b))ˣ} (hA : IsSqrtOracle (p ^ e * b) A) (t : ℕ) :
    (2 ^ t - 1) * Fintype.card (Fin t → (ZMod (p ^ e * b))ˣ) ≤
      2 ^ t * (Finset.univ.filter
        (fun v : Fin t → (ZMod (p ^ e * b))ˣ ↦
          ∃ i : Fin t, SqrtOracleSplits (p ^ e * b) A (v i))).card :=
  card_exists_ge_of_two_mul_card_ge _
    (card_sqrtOracleSplits_ge_half hp2 he hb1 hb_odd hcop hA) t

/-! ### Safe-Prime Discrete-Log Relation and Even Exponent-Multiple Factoring Reductions -/

private lemma exists_two_pow_mul_odd {m : ℕ} (hm : 0 < m) :
    ∃ v w : ℕ, Odd w ∧ m = 2 ^ v * w := by
  induction m using Nat.strong_induction_on with
  | ind n ih =>
    by_cases heven : 2 ∣ n
    · rcases heven with ⟨k, rfl⟩
      have hkpos : 0 < k := by omega
      rcases ih k (by omega) hkpos with ⟨v, w, hodd, rfl⟩
      exact ⟨v + 1, w, hodd, by ring⟩
    · refine ⟨0, n, ?_, by simp⟩
      exact Nat.odd_iff.mpr (by omega)

/-- **Safe-prime discrete-log relation reduction**: let `p = 2p' + 1` and `q = 2q' + 1` be distinct
safe primes (`p', q'` distinct primes), `n = p * q`, and let `α = β ^ 2` be a nontrivial square in
`(ZMod n)ˣ` satisfying a discrete-log relation `α ^ M = 1`. Then either `gcd(α - 1, n)` is already
a nontrivial factor of `n`, or `2 * M` is a common multiple of `p - 1` and `q - 1`. -/
theorem safePrime_dlog_relation_splits_or_multiple {p p' q q' M : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp' : p'.Prime) (hq' : q'.Prime)
    (hp_safe : p = 2 * p' + 1) (hq_safe : q = 2 * q' + 1) (hneq : p' ≠ q')
    {β : (ZMod (p * q))ˣ} (hα_ne : β ^ 2 ≠ 1) (hrel : (β ^ 2) ^ M = 1) :
    IsNontrivialFactor (p * q) (Nat.gcd (ZMod.val (((β ^ 2 : (ZMod (p * q))ˣ) : ZMod (p * q)) - 1))
      (p * q)) ∨
    ((p - 1) ∣ 2 * M ∧ (q - 1) ∣ 2 * M) := by
  have hpq_ne : p ≠ q := by omega
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq_ne
  let eCRT : (ZMod (p * q))ˣ ≃* (ZMod p)ˣ × (ZMod q)ˣ :=
    (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits
  set α := β ^ 2
  set αp := (eCRT α).1
  set αq := (eCRT α).2
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hαp_pow : αp ^ p' = 1 := by
    have h1 : αp = (eCRT β).1 ^ 2 := by simp [αp, α, map_pow]
    rw [h1, ← pow_mul, show 2 * p' = p - 1 by omega]
    exact ZMod.units_pow_card_sub_one_eq_one p _
  have hαq_pow : αq ^ q' = 1 := by
    have h1 : αq = (eCRT β).2 ^ 2 := by simp [αq, α, map_pow]
    rw [h1, ← pow_mul, show 2 * q' = q - 1 by omega]
    exact ZMod.units_pow_card_sub_one_eq_one q _
  have hsplit_of_one : ∀ (h1 : (αp = 1 ∧ αq ≠ 1) ∨ (αp ≠ 1 ∧ αq = 1)),
      IsNontrivialFactor (p * q) (Nat.gcd (ZMod.val ((α : ZMod (p * q)) - 1)) (p * q)) := by
    intro h1
    have : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
    have hmodp : ((ZMod.val ((α : ZMod (p * q)) - 1) : ℕ) : ZMod p) = (αp : ZMod p) - 1 := by
      have hc := congrArg (fun z : ZMod (p * q) ↦ (ZMod.chineseRemainder hcop z).1)
        (ZMod.natCast_zmod_val ((α : ZMod (p * q)) - 1))
      rw [map_natCast, Prod.fst_natCast, map_sub, map_one, Prod.fst_sub, Prod.fst_one] at hc
      exact hc.trans (by rw [← units_crt_val_fst hcop α])
    have hmodq : ((ZMod.val ((α : ZMod (p * q)) - 1) : ℕ) : ZMod q) = (αq : ZMod q) - 1 := by
      have hc := congrArg (fun z : ZMod (p * q) ↦ (ZMod.chineseRemainder hcop z).2)
        (ZMod.natCast_zmod_val ((α : ZMod (p * q)) - 1))
      rw [map_natCast, Prod.snd_natCast, map_sub, map_one, Prod.snd_sub, Prod.snd_one] at hc
      exact hc.trans (by rw [← units_crt_val_snd hcop α])
    rcases h1 with ⟨hp1, hqne⟩ | ⟨hpne, hq1⟩
    · have hp_dvd : p ∣ ZMod.val ((α : ZMod (p * q)) - 1) := by
        rw [← ZMod.natCast_eq_zero_iff, hmodp, hp1]
        simp
      have hq_ndvd : ¬ q ∣ ZMod.val ((α : ZMod (p * q)) - 1) := by
        rw [← ZMod.natCast_eq_zero_iff, hmodq, sub_eq_zero]
        intro h
        exact hqne (Units.ext h)
      rw [gcd_mul_primes_eq_left hq hp_dvd hq_ndvd]
      exact ⟨hp.one_lt, lt_mul_of_one_lt_right hp.pos hq.one_lt, dvd_mul_right p q⟩
    · have hq_dvd : q ∣ ZMod.val ((α : ZMod (p * q)) - 1) := by
        rw [← ZMod.natCast_eq_zero_iff, hmodq, hq1]
        simp
      have hp_ndvd : ¬ p ∣ ZMod.val ((α : ZMod (p * q)) - 1) := by
        rw [← ZMod.natCast_eq_zero_iff, hmodp, sub_eq_zero]
        intro h
        exact hpne (Units.ext h)
      rw [gcd_mul_primes_eq_right hp hp_ndvd hq_dvd]
      exact ⟨hq.one_lt, lt_mul_of_one_lt_left hq.pos hp.one_lt, dvd_mul_left q p⟩
  by_cases hp1 : αp = 1
  · have hqne : αq ≠ 1 := by
      intro hq1
      apply hα_ne
      apply eCRT.injective
      ext
      · simpa [αp] using hp1
      · simpa [αq] using hq1
    exact Or.inl (hsplit_of_one (Or.inl ⟨hp1, hqne⟩))
  · by_cases hq1 : αq = 1
    · exact Or.inl (hsplit_of_one (Or.inr ⟨hp1, hq1⟩))
    · right
      have hordp : orderOf αp = p' := by
        rcases (Nat.dvd_prime hp').mp (orderOf_dvd_of_pow_eq_one hαp_pow) with h1 | hEq
        · exact absurd (orderOf_eq_one_iff.mp h1) hp1
        · exact hEq
      have hordq : orderOf αq = q' := by
        rcases (Nat.dvd_prime hq').mp (orderOf_dvd_of_pow_eq_one hαq_pow) with h1 | hEq
        · exact absurd (orderOf_eq_one_iff.mp h1) hq1
        · exact hEq
      have hrel_crt : eCRT (α ^ M) = (1, 1) := by rw [hrel, map_one]; rfl
      have hαpM : αp ^ M = 1 := by
        have := congrArg Prod.fst hrel_crt
        simpa [αp, map_pow] using this
      have hαqM : αq ^ M = 1 := by
        have := congrArg Prod.snd hrel_crt
        simpa [αq, map_pow] using this
      have hp'M : p' ∣ M := hordp ▸ orderOf_dvd_of_pow_eq_one hαpM
      have hq'M : q' ∣ M := hordq ▸ orderOf_dvd_of_pow_eq_one hαqM
      refine ⟨?_, ?_⟩
      · rw [show p - 1 = 2 * p' by omega]
        exact mul_dvd_mul_left 2 hp'M
      · rw [show q - 1 = 2 * q' by omega]
        exact mul_dvd_mul_left 2 hq'M

/-- Predicate asserting that the Miller–Rabin squaring chain `r ^ (2 ^ j * u)` (`0 ≤ j < s`)
splits `n` via `gcd(r ^ (2 ^ j * u) - 1, n)`. -/
def SplitsBySquaringChain (n s u : ℕ) (r : (ZMod n)ˣ) : Prop :=
  ∃ j < s, IsNontrivialFactor n
    (Nat.gcd (ZMod.val (((r ^ (2 ^ j * u) : (ZMod n)ˣ) : ZMod n) - 1)) n)

lemma splitsBySquaringChain_def (n s u : ℕ) (r : (ZMod n)ˣ) :
    SplitsBySquaringChain n s u r ↔
      ∃ j < s, IsNontrivialFactor n
        (Nat.gcd (ZMod.val (((r ^ (2 ^ j * u) : (ZMod n)ˣ) : ZMod n) - 1)) n) :=
  Iff.rfl

@[simp]
lemma not_splitsBySquaringChain_zero (n u : ℕ) (r : (ZMod n)ˣ) :
    ¬ SplitsBySquaringChain n 0 u r := by
  simp [splitsBySquaringChain_def]

/-- Decidability of `SplitsBySquaringChain n s u r`. -/
instance (n s u : ℕ) (r : (ZMod n)ˣ) : Decidable (SplitsBySquaringChain n s u r) :=
  inferInstanceAs (Decidable (∃ j < s, IsNontrivialFactor n
    (Nat.gcd (ZMod.val (((r ^ (2 ^ j * u) : (ZMod n)ˣ) : ZMod n) - 1)) n)))

private lemma card_splitsBySquaringChain_ge_half_aux {p q s u vp wp : ℕ}
    [Fact p.Prime] [Fact q.Prime] (hp2 : p ≠ 2) (hpq : p ≠ q)
    (hu_odd : Odd u) (hvp : p - 1 = 2 ^ vp * wp)
    (hvp_ge : 1 ≤ vp) (hvp_le : vp ≤ s) (hwp_dvd : wp ∣ u) :
    Fintype.card (ZMod (p * q))ˣ ≤
      2 * (Finset.univ.filter (SplitsBySquaringChain (p * q) s u)).card := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  let eCRT : (ZMod (p * q))ˣ ≃* (ZMod p)ˣ × (ZMod q)ˣ :=
    (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits
  let j : ℕ := vp - 1
  have hj_lt : j < s := by omega
  let k : ℕ := 2 ^ j * u
  have hp_dvd_2k : p - 1 ∣ 2 * k := by
    rw [hvp]
    have h2 : 2 ^ vp = 2 * 2 ^ j := by
      rw [← pow_succ']
      congr 1
      omega
    rw [h2, mul_assoc]
    exact mul_dvd_mul_left 2 (mul_dvd_mul_left (2 ^ j) hwp_dvd)
  have hp_ndvd_k : ¬ (p - 1) ∣ k := by
    intro hdvd
    have h2dvd : 2 ^ vp ∣ 2 ^ j * u := (dvd_mul_right (2 ^ vp) wp).trans (hvp ▸ hdvd)
    have hcop_u : Nat.Coprime (2 ^ vp) u := (Nat.coprime_two_left.mpr hu_odd).pow_left vp
    have h2le : 2 ^ vp ∣ 2 ^ j := hcop_u.dvd_of_dvd_mul_right h2dvd
    have hle : 2 ^ vp ≤ 2 ^ j := Nat.le_of_dvd (by positivity) h2le
    have hlt : 2 ^ j < 2 ^ vp := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  obtain ⟨gp, hgp⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord_gp : orderOf gp = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hgp, Nat.card_eq_fintype_card, ZMod.card_units]
  have hpow_sq_one : ∀ x : (ZMod p)ˣ, (x ^ k) ^ 2 = 1 := fun x ↦ by
    rw [← pow_mul, mul_comm]
    rcases hp_dvd_2k with ⟨t, ht⟩
    rw [ht, pow_mul, ZMod.units_pow_card_sub_one_eq_one p x, one_pow]
  have hpow_pm : ∀ x : (ZMod p)ˣ, x ^ k = 1 ∨ x ^ k = -1 := fun x ↦ by
    have h0 : ((x ^ k : (ZMod p)ˣ) : ZMod p) ^ 2 = 1 := by
      simpa using congrArg Units.val (hpow_sq_one x)
    rcases sq_eq_one_iff.mp h0 with h1 | hm1
    · exact Or.inl (Units.ext h1)
    · exact Or.inr (Units.ext hm1)
  have hgp_k : gp ^ k = -1 := by
    rcases hpow_pm gp with h1 | hm1
    · exfalso
      apply hp_ndvd_k
      rw [← hord_gp]
      exact orderOf_dvd_of_pow_eq_one h1
    · exact hm1
  have hneg1_ne : (-1 : (ZMod p)ˣ) ≠ 1 := by
    intro h
    have := zmod_odd_gt_one_unit_ne_neg hp.one_lt (hp.odd_of_ne_two hp2) (1 : (ZMod p)ˣ)
    exact this h.symm
  let c : (ZMod (p * q))ˣ := eCRT.symm (gp, 1)
  let fσ : (ZMod (p * q))ˣ → (ZMod (p * q))ˣ := fun r ↦ c * r
  let fσ_inv : (ZMod (p * q))ˣ → (ZMod (p * q))ˣ := fun r ↦ c⁻¹ * r
  have hfσ_inv : ∀ r, fσ_inv (fσ r) = r := fun r ↦ by
    dsimp [fσ, fσ_inv]
    rw [← mul_assoc, inv_mul_cancel, one_mul]
  let S := Finset.univ.filter (SplitsBySquaringChain (p * q) s u)
  have hsplit_at : ∀ x : (ZMod (p * q))ˣ,
      (((eCRT (x ^ k)).1 = 1 ∧ (eCRT (x ^ k)).2 ≠ 1) ∨
       ((eCRT (x ^ k)).1 ≠ 1 ∧ (eCRT (x ^ k)).2 = 1)) → x ∈ S := by
    intro x hcases
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, splitsBySquaringChain_def]
    refine ⟨j, hj_lt, ?_⟩
    change IsNontrivialFactor (p * q)
      (Nat.gcd (ZMod.val (((x ^ k : (ZMod (p * q))ˣ) : ZMod (p * q)) - 1)) (p * q))
    have hmodp : ((ZMod.val (((x ^ k : (ZMod (p * q))ˣ) : ZMod (p * q)) - 1) : ℕ) : ZMod p) =
        ((eCRT (x ^ k)).1 : ZMod p) - 1 := by
      have hc := congrArg (fun z : ZMod (p * q) ↦ (ZMod.chineseRemainder hcop z).1)
        (ZMod.natCast_zmod_val (((x ^ k : (ZMod (p * q))ˣ) : ZMod (p * q)) - 1))
      rw [map_natCast, Prod.fst_natCast, map_sub, map_one, Prod.fst_sub, Prod.fst_one] at hc
      exact hc.trans (by rw [← units_crt_val_fst hcop (x ^ k)])
    have hmodq : ((ZMod.val (((x ^ k : (ZMod (p * q))ˣ) : ZMod (p * q)) - 1) : ℕ) : ZMod q) =
        ((eCRT (x ^ k)).2 : ZMod q) - 1 := by
      have hc := congrArg (fun z : ZMod (p * q) ↦ (ZMod.chineseRemainder hcop z).2)
        (ZMod.natCast_zmod_val (((x ^ k : (ZMod (p * q))ˣ) : ZMod (p * q)) - 1))
      rw [map_natCast, Prod.snd_natCast, map_sub, map_one, Prod.snd_sub, Prod.snd_one] at hc
      exact hc.trans (by rw [← units_crt_val_snd hcop (x ^ k)])
    rcases hcases with ⟨hp1, hqne⟩ | ⟨hpne, hq1⟩
    · have hp_dvd : p ∣ ZMod.val (((x ^ k : (ZMod (p * q))ˣ) : ZMod (p * q)) - 1) := by
        rw [← ZMod.natCast_eq_zero_iff, hmodp, hp1]; simp
      have hq_ndvd : ¬ q ∣ ZMod.val (((x ^ k : (ZMod (p * q))ˣ) : ZMod (p * q)) - 1) := by
        rw [← ZMod.natCast_eq_zero_iff, hmodq, sub_eq_zero]
        intro h; exact hqne (Units.ext h)
      rw [gcd_mul_primes_eq_left hq hp_dvd hq_ndvd]
      exact ⟨hp.one_lt, lt_mul_of_one_lt_right hp.pos hq.one_lt, dvd_mul_right p q⟩
    · have hq_dvd : q ∣ ZMod.val (((x ^ k : (ZMod (p * q))ˣ) : ZMod (p * q)) - 1) := by
        rw [← ZMod.natCast_eq_zero_iff, hmodq, hq1]; simp
      have hp_ndvd : ¬ p ∣ ZMod.val (((x ^ k : (ZMod (p * q))ˣ) : ZMod (p * q)) - 1) := by
        rw [← ZMod.natCast_eq_zero_iff, hmodp, sub_eq_zero]
        intro h; exact hpne (Units.ext h)
      rw [gcd_mul_primes_eq_right hp hp_ndvd hq_dvd]
      exact ⟨hq.one_lt, lt_mul_of_one_lt_left hq.pos hp.one_lt, dvd_mul_left q p⟩
  have hcover : ∀ r : (ZMod (p * q))ˣ, r ∈ S ∨ fσ r ∈ S := by
    intro r
    have hrk_crt : eCRT ((fσ r) ^ k) = (-(eCRT (r ^ k)).1, (eCRT (r ^ k)).2) := by
      dsimp [fσ, c]
      rw [mul_pow, map_mul, map_pow, eCRT.apply_symm_apply]
      ext
      · simp [hgp_k]
      · simp
    have hrp_pm : (eCRT (r ^ k)).1 = 1 ∨ (eCRT (r ^ k)).1 = -1 := by
      simpa [map_pow] using hpow_pm (eCRT r).1
    by_cases hrq : (eCRT (r ^ k)).2 = 1
    · rcases hrp_pm with hrp1 | hrpm1
      · right
        apply hsplit_at (fσ r)
        right
        rw [hrk_crt]
        exact ⟨by rw [hrp1]; exact hneg1_ne, hrq⟩
      · left
        apply hsplit_at r
        right
        exact ⟨by rw [hrpm1]; exact hneg1_ne, hrq⟩
    · rcases hrp_pm with hrp1 | hrpm1
      · left
        apply hsplit_at r
        left
        exact ⟨hrp1, hrq⟩
      · right
        apply hsplit_at (fσ r)
        left
        rw [hrk_crt]
        exact ⟨by rw [hrpm1, neg_neg], hrq⟩
  have huniv : (Finset.univ : Finset (ZMod (p * q))ˣ) ⊆ S ∪ S.image fσ_inv := by
    intro r _
    rcases hcover r with hr | hσr
    · exact Finset.mem_union_left _ hr
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨fσ r, hσr, hfσ_inv r⟩)
  change Fintype.card (ZMod (p * q))ˣ ≤ 2 * S.card
  calc
    Fintype.card (ZMod (p * q))ˣ = (Finset.univ : Finset (ZMod (p * q))ˣ).card := rfl
    _ ≤ (S ∪ S.image fσ_inv).card := Finset.card_le_card huniv
    _ ≤ S.card + (S.image fσ_inv).card := Finset.card_union_le _ _
    _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * S.card := by ring

/-- **Miller–Rabin / RSA exponent-multiple factoring reduction**: for any distinct primes `p, q`
with `p` odd and any multiple `E = 2 ^ s * u` (`Odd u`) of `p - 1` (in particular any multiple of
`λ(p * q)` or `φ(p * q)`), at least half of all units `r ∈ (ZMod (p * q))ˣ` split `p * q` via the
squaring chain `r ^ (2 ^ j * u)` (`0 ≤ j < s`). -/
theorem card_splitsBySquaringChain_ge_half {p q s u : ℕ}
    [Fact p.Prime] [Fact q.Prime] (hp2 : p ≠ 2) (hpq : p ≠ q)
    (hu_odd : Odd u) (hp_dvd : p - 1 ∣ 2 ^ s * u) :
    Fintype.card (ZMod (p * q))ˣ ≤
      2 * (Finset.univ.filter (SplitsBySquaringChain (p * q) s u)).card := by
  have hp : p.Prime := Fact.out
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  rcases exists_two_pow_mul_odd hp1_pos with ⟨vp, wp, hwp_odd, hvp⟩
  have hvp_ge : 1 ≤ vp := by
    by_contra h0
    have hvp0 : vp = 0 := by omega
    rw [hvp0, pow_zero, one_mul] at hvp
    have heven : Even (p - 1) := by
      rcases hp.odd_of_ne_two hp2 with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    rw [hvp] at heven
    exact (Nat.not_even_iff_odd.mpr hwp_odd) heven
  have hvp_le : vp ≤ s := by
    have h2 : 2 ^ vp ∣ 2 ^ s * u := (dvd_mul_right (2 ^ vp) wp).trans (hvp ▸ hp_dvd)
    have hcop : Nat.Coprime (2 ^ vp) u := (Nat.coprime_two_left.mpr hu_odd).pow_left vp
    have hd : 2 ^ vp ∣ 2 ^ s := hcop.dvd_of_dvd_mul_right h2
    have hle : 2 ^ vp ≤ 2 ^ s := Nat.le_of_dvd (by positivity) hd
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hle
  have hwp_dvd : wp ∣ u := by
    have h1 : wp ∣ 2 ^ s * u := (dvd_mul_left wp (2 ^ vp)).trans (hvp ▸ hp_dvd)
    have hcop : Nat.Coprime wp (2 ^ s) := (Nat.coprime_two_right.mpr hwp_odd).pow_right s
    exact hcop.dvd_of_dvd_mul_left h1
  exact card_splitsBySquaringChain_ge_half_aux hp2 hpq hu_odd hvp hvp_ge hvp_le hwp_dvd

/-- `t`-trial amplification of the exponent-multiple factoring reduction: for distinct primes
`p, q` with `p` odd and `p - 1 ∣ 2 ^ s * u` (`Odd u`), at least a `1 - 2 ^ (-t)` fraction of
`t`-tuples of units in `(ZMod (p * q))ˣ` split `n = p * q` (in particular `≥ 999 / 1000` for
`t = 10`). -/
theorem rsa_even_exponent_amplified {p q s u : ℕ}
    [Fact p.Prime] [Fact q.Prime] (hp2 : p ≠ 2) (hpq : p ≠ q)
    (hu_odd : Odd u) (hp_dvd : p - 1 ∣ 2 ^ s * u) (t : ℕ) :
    (2 ^ t - 1) * Fintype.card (Fin t → (ZMod (p * q))ˣ) ≤
      2 ^ t * (Finset.univ.filter
        (fun v : Fin t → (ZMod (p * q))ˣ ↦
          ∃ i : Fin t, SplitsBySquaringChain (p * q) s u (v i))).card :=
  card_exists_ge_of_two_mul_card_ge _
    (card_splitsBySquaringChain_ge_half hp2 hpq hu_odd hp_dvd) t

/-! ### Nontrivial Witness -/

/-- Concrete nontrivial witness: `3` is a nontrivial factor of `15` while `1` is not, and
`4 ^ 2 = 1 ^ 2` in `ZMod 15` splits `15` via `gcd(4 - 1, 15) = 3`. -/
theorem exists_factoring_reduction_witness :
    IsNontrivialFactor 15 (Nat.gcd (ZMod.val ((4 : ZMod 15) - (1 : ZMod 15))) 15) ∧
    ¬ IsNontrivialFactor 15 1 := by
  refine ⟨nontrivial_sqrt_splits (by omega) (by decide : (4 : ZMod 15) ^ 2 = (1 : ZMod 15) ^ 2)
    (by decide) (by decide), ?_⟩
  simp [isNontrivialFactor_def]

end Computability
