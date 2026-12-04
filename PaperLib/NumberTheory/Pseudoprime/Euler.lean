module

public import PaperLib.NumberTheory.Divisor.CompositeSequence.Basic
public import Mathlib.NumberTheory.FermatPsp
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.NormNum.Prime

/-!
# Euler Pseudoprimes, Solovay–Strassen, and Strong Pseudoprimes

This module develops reusable infrastructure for Euler–Jacobi pseudoprimes, the
Solovay–Strassen primality test, and Miller–Rabin strong pseudoprimes:

1. **Euler pseudoprimes (`PaperLib.Nat.EulerPsp`)**: composite odd natural numbers `n` passing
   Euler's Jacobi congruence `J(a | n) ≡ a ^ ((n - 1) / 2) (mod n)` for a coprime base `a`,
   together with decidability, projection lemmas, residue-class invariance modulo `n`,
   multiplicative closure and cancellation in the base, prime-divisor criterion, and implication
   to `Nat.FermatPsp`.
2. **Unit-group homomorphisms and `PaperLib.Nat.eulerLiarSubgroup`**: the Jacobi sign
   homomorphism `PaperLib.Nat.jacobiSignHom : (ZMod n)ˣ →* ℤˣ`, the unit-valued Jacobi
   homomorphism `PaperLib.Nat.jacobiUnitHom : (ZMod n)ˣ →* (ZMod n)ˣ`, the Euler-power
   homomorphism `PaperLib.Nat.eulerPowHom : (ZMod n)ˣ →* (ZMod n)ˣ`, their equalizer subgroup
   `PaperLib.Nat.eulerLiarSubgroup`, its restricted Jacobi-sign homomorphism
   `PaperLib.Nat.eulerLiarJacobiSignHom`, and cardinality bridges to
   `(Finset.range n).filter (EulerPsp n)` and `(Finset.Ico 1 n).filter (EulerPsp n)`.
3. **Solovay–Strassen theorem**: every odd composite `n` has a coprime Euler witness
   (`PaperLib.Nat.exists_coprime_not_eulerPsp`, `PaperLib.Nat.exists_not_mem_eulerLiarSubgroup`),
   so `PaperLib.Nat.eulerLiarSubgroup n hn ≠ ⊤` and at most half of the `(ZMod n)ˣ` units (or
   coprime bases below `n`) are Euler liars
   (`PaperLib.Nat.two_mul_card_eulerLiarSubgroup_le_totient`,
   `PaperLib.Nat.two_mul_card_eulerLiars_range_le_totient`).
4. **Miller–Rabin strong pseudoprimes (`PaperLib.Nat.StrongPsp`)**: definition via
   `padicValNat 2 (n - 1)`, decidability, basic API, implication to `Nat.FermatPsp` and
   `PaperLib.Nat.EulerPsp`, and sufficient conditions
   `PaperLib.Nat.EulerPsp.strongPsp_of_mod_four_eq_three` and
   `PaperLib.Nat.EulerPsp.strongPsp_of_pow_eq_neg_one`.
5. **Positive, negative, and sharpness witnesses**: `561` (base `2` vs `3`), `15`, `341` (Fermat
   pseudoprime failing Euler), `1729` (Euler pseudoprime failing Miller–Rabin), `25` (base `7`),
   and `2047` (base `2`).

## Main declarations

- `PaperLib.Nat.EulerPsp`, `PaperLib.Nat.eulerPsp_def`, `PaperLib.Nat.eulerPsp_iff`,
  `PaperLib.Nat.instDecidableEulerPsp`, `PaperLib.Nat.EulerPsp.odd`,
  `PaperLib.Nat.EulerPsp.isComposite`, `PaperLib.Nat.EulerPsp.coprime`,
  `PaperLib.Nat.EulerPsp.pos_base`, `PaperLib.Nat.EulerPsp.one_lt`,
  `PaperLib.Nat.EulerPsp.four_le`, `PaperLib.Nat.EulerPsp.jacobiSym_eq_pow`,
  `PaperLib.Nat.eulerPsp_congr_base`, `PaperLib.Nat.eulerPsp_mod_base`,
  `PaperLib.Nat.eulerPsp_one`, `PaperLib.Nat.EulerPsp.mul_base`,
  `PaperLib.Nat.EulerPsp.pow_base`, `PaperLib.Nat.EulerPsp.of_mul_base`,
  `PaperLib.Nat.EulerPsp.fermatPsp`, `PaperLib.Nat.eulerPsp_of_forall_prime_dvd`.
- `PaperLib.Nat.jacobiSignHom`, `PaperLib.Nat.jacobiUnitHom`, `PaperLib.Nat.coe_jacobiUnitHom`,
  `PaperLib.Nat.jacobiUnitHom_eq_one_or_neg_one`, `PaperLib.Nat.eulerPowHom`,
  `PaperLib.Nat.eulerLiarSubgroup`, `PaperLib.Nat.mem_eulerLiarSubgroup_iff`,
  `PaperLib.Nat.eulerLiarJacobiSignHom`, `PaperLib.Nat.eulerPsp_iff_unitOfCoprime_mem`,
  `PaperLib.Nat.card_filter_range_eulerPsp_eq_natCard_eulerLiarSubgroup`,
  `PaperLib.Nat.card_filter_Ico_eulerPsp_eq_natCard_eulerLiarSubgroup`.
- `PaperLib.Nat.exists_not_mem_eulerLiarSubgroup`, `PaperLib.Nat.exists_coprime_not_eulerPsp`,
  `PaperLib.Nat.eulerLiarSubgroup_ne_top`,
  `PaperLib.Nat.two_mul_card_eulerLiarSubgroup_le_totient`,
  `PaperLib.Nat.two_mul_card_eulerLiars_range_le_totient`.
- `PaperLib.Nat.StrongPsp`, `PaperLib.Nat.strongPsp_def`, `PaperLib.Nat.strongPsp_iff`,
  `PaperLib.Nat.instDecidableStrongPsp`, `PaperLib.Nat.StrongPsp.fermatPsp`,
  `PaperLib.Nat.StrongPsp.eulerPsp`, `PaperLib.Nat.EulerPsp.strongPsp_of_mod_four_eq_three`,
  `PaperLib.Nat.EulerPsp.strongPsp_of_pow_eq_neg_one`.
- Witnesses `PaperLib.Nat.eulerPsp_561_two`, `PaperLib.Nat.not_eulerPsp_561_three`,
  `PaperLib.Nat.not_eulerPsp_15_two`, `PaperLib.Nat.fermatPsp_341_two_and_not_eulerPsp`,
  `PaperLib.Nat.eulerPsp_1729_two_and_not_strongPsp`, `PaperLib.Nat.strongPsp_25_seven`,
  `PaperLib.Nat.strongPsp_2047_two`, `PaperLib.Nat.not_strongPsp_15_two`,
  `PaperLib.Nat.not_strongPsp_561_two`.
-/

public section

namespace PaperLib.Nat

private lemma gcd_natCast_eq_one_of_coprime {a n : ℕ} (h : a.Coprime n) :
    Int.gcd (a : ℤ) n = 1 := by
  rw [Int.gcd_natCast_natCast]
  exact h

private lemma jacobiSym_modEq {n a b : ℕ} (h : a ≡ b [MOD n]) :
    jacobiSym (a : ℤ) n = jacobiSym (b : ℤ) n := by
  rw [jacobiSym.mod_left (a : ℤ) n, jacobiSym.mod_left (b : ℤ) n]
  congr 1
  rw [← Int.natCast_emod, ← Int.natCast_emod, h]

private lemma zmod_neg_one_ne_one_of_two_lt {n : ℕ} (hn : 2 < n) :
    (-1 : ZMod n) ≠ 1 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by
    have h11 : (1 : ZMod n) + 1 = 0 := by
      calc (1 : ZMod n) + 1 = 1 + (-1) := by rw [h]
        _ = 0 := add_neg_cancel 1
    simpa [one_add_one_eq_two] using h11
  have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp h2
  have hle : n ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma padicValNat_two_eq_of_eq {m : ℕ} (k d : ℕ) (hm : m = 2 ^ k * d) (hd : Odd d) :
    padicValNat 2 m = k := by
  have hd0 : d ≠ 0 := hd.pos.ne'
  have hndvd : ¬ 2 ∣ d := fun h ↦ absurd (even_iff_two_dvd.mpr h) (Nat.not_even_iff_odd.mpr hd)
  rw [hm, Nat.padicValNat_def, multiplicity_base_pow_mul one_lt_two hd0,
    Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr hndvd)), zero_add]

private lemma signUnit_mul_of_sq {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    (if x * y = 1 then (1 : ℤˣ) else -1) =
      (if x = 1 then 1 else -1) * (if y = 1 then 1 else -1) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

private lemma modEq_of_modEq_mul_three {a b p q r : ℕ} (hpq : p.Coprime q)
    (hpqr : (p * q).Coprime r) (hp : a ≡ b [MOD p]) (hq : a ≡ b [MOD q]) (hr : a ≡ b [MOD r]) :
    a ≡ b [MOD p * q * r] :=
  (Nat.modEq_and_modEq_iff_modEq_mul hpqr).mp
    ⟨(Nat.modEq_and_modEq_iff_modEq_mul hpq).mp ⟨hp, hq⟩, hr⟩

/-! ### 1. Euler Pseudoprimes -/

/-- A natural number `n` is an *Euler pseudoprime* (Euler–Jacobi pseudoprime) to base `a` if `n`
is odd and composite, `a` is coprime to `n`, and Euler's Jacobi congruence
`J(a | n) ≡ a ^ ((n - 1) / 2) (mod n)` holds in `ZMod n`. -/
@[expose] def EulerPsp (n a : ℕ) : Prop :=
  Odd n ∧ PaperLib.Nat.IsComposite n ∧ a.Coprime n ∧
    ((jacobiSym (a : ℤ) n : ℤ) : ZMod n) = (a : ZMod n) ^ ((n - 1) / 2)

/-- Definitional equality for `PaperLib.Nat.EulerPsp`. -/
lemma eulerPsp_def (n a : ℕ) :
    EulerPsp n a =
      (Odd n ∧ PaperLib.Nat.IsComposite n ∧ a.Coprime n ∧
        ((jacobiSym (a : ℤ) n : ℤ) : ZMod n) = (a : ZMod n) ^ ((n - 1) / 2)) :=
  rfl

/-- Unfolding characterization of `PaperLib.Nat.EulerPsp`. -/
@[grind =]
theorem eulerPsp_iff {n a : ℕ} :
    EulerPsp n a ↔
      Odd n ∧ PaperLib.Nat.IsComposite n ∧ a.Coprime n ∧
        ((jacobiSym (a : ℤ) n : ℤ) : ZMod n) = (a : ZMod n) ^ ((n - 1) / 2) :=
  Iff.rfl

/-- Decidability of `PaperLib.Nat.EulerPsp`. -/
instance instDecidableEulerPsp (n a : ℕ) : Decidable (EulerPsp n a) :=
  let _ : Decidable (Odd n) := decidable_of_iff (n % 2 = 1) Nat.odd_iff.symm
  decidable_of_iff
    (Odd n ∧ PaperLib.Nat.IsComposite n ∧ a.Coprime n ∧
      ((jacobiSym (a : ℤ) n : ℤ) : ZMod n) = (a : ZMod n) ^ ((n - 1) / 2))
    eulerPsp_iff.symm

namespace EulerPsp

/-- If `n` is an Euler pseudoprime to base `a`, then `n` is odd. -/
theorem odd {n a : ℕ} (h : EulerPsp n a) : Odd n := h.1

/-- If `n` is an Euler pseudoprime to base `a`, then `n` is composite. -/
theorem isComposite {n a : ℕ} (h : EulerPsp n a) : PaperLib.Nat.IsComposite n := h.2.1

/-- If `n` is an Euler pseudoprime to base `a`, then `a` is coprime to `n`. -/
theorem coprime {n a : ℕ} (h : EulerPsp n a) : a.Coprime n := h.2.2.1

/-- If `n` is an Euler pseudoprime to base `a`, then `n` is nonzero. -/
theorem neZero {n a : ℕ} (h : EulerPsp n a) : NeZero n := ⟨h.isComposite.ne_zero⟩

/-- If `n` is an Euler pseudoprime to base `a`, then `1 < n`. -/
theorem one_lt {n a : ℕ} (h : EulerPsp n a) : 1 < n := h.isComposite.one_lt

/-- If `n` is an Euler pseudoprime to base `a`, then `4 ≤ n`. -/
theorem four_le {n a : ℕ} (h : EulerPsp n a) : 4 ≤ n := h.isComposite.four_le

/-- If `n` is an Euler pseudoprime to base `a`, then `0 < a`. -/
theorem pos_base {n a : ℕ} (h : EulerPsp n a) : 0 < a := by
  by_contra h0
  have ha0 : a = 0 := by omega
  have hc := h.coprime
  rw [ha0, Nat.coprime_zero_left] at hc
  exact h.isComposite.ne_one hc

/-- If `n` is an Euler pseudoprime to base `a`, then `J(a | n) = a ^ ((n - 1) / 2)` in `ZMod n`. -/
theorem jacobiSym_eq_pow {n a : ℕ} (h : EulerPsp n a) :
    ((jacobiSym (a : ℤ) n : ℤ) : ZMod n) = (a : ZMod n) ^ ((n - 1) / 2) :=
  h.2.2.2

end EulerPsp

/-- `PaperLib.Nat.EulerPsp n a` depends on `a` only modulo `n`. -/
theorem eulerPsp_congr_base {n a b : ℕ} (h : a ≡ b [MOD n]) :
    EulerPsp n a ↔ EulerPsp n b := by
  simp only [eulerPsp_iff]
  have hcop : a.Coprime n ↔ b.Coprime n := by
    simp only [Nat.Coprime, Nat.ModEq.gcd_eq h]
  have hj : jacobiSym (a : ℤ) n = jacobiSym (b : ℤ) n := jacobiSym_modEq h
  have hz : (a : ZMod n) = (b : ZMod n) := (ZMod.natCast_eq_natCast_iff a b n).mpr h
  rw [hcop, hj, hz]

/-- Reducing the base modulo `n` preserves `PaperLib.Nat.EulerPsp`. -/
theorem eulerPsp_mod_base (n a : ℕ) : EulerPsp n (a % n) ↔ EulerPsp n a :=
  eulerPsp_congr_base (Nat.mod_modEq a n)

/-- Zero is never an Euler pseudoprime base. -/
theorem not_eulerPsp_zero_base (n : ℕ) : ¬ EulerPsp n 0 :=
  fun h ↦ h.pos_base.ne' rfl

/-- Every odd composite number is an Euler pseudoprime to base `1`. -/
theorem eulerPsp_one {n : ℕ} (hn_odd : Odd n) (hn_comp : PaperLib.Nat.IsComposite n) :
    EulerPsp n 1 := by
  refine ⟨hn_odd, hn_comp, Nat.coprime_one_left n, ?_⟩
  simp

namespace EulerPsp

/-- The Euler pseudoprime property is closed under multiplication of bases. -/
theorem mul_base {n a b : ℕ} (ha : EulerPsp n a) (hb : EulerPsp n b) :
    EulerPsp n (a * b) := by
  refine ⟨ha.odd, ha.isComposite, ha.coprime.mul_left hb.coprime, ?_⟩
  rw [Nat.cast_mul, jacobiSym.mul_left, Int.cast_mul, Nat.cast_mul, mul_pow,
    ha.jacobiSym_eq_pow, hb.jacobiSym_eq_pow]

/-- The Euler pseudoprime property is closed under taking natural-number powers of the base. -/
theorem pow_base {n a : ℕ} (ha : EulerPsp n a) (k : ℕ) : EulerPsp n (a ^ k) := by
  induction k with
  | zero => simpa using eulerPsp_one ha.odd ha.isComposite
  | succ k ih => simpa [Nat.pow_succ] using ih.mul_base ha

/-- Cancellation of a left Euler-pseudoprime base factor. -/
theorem of_mul_base {n a b : ℕ} (ha : EulerPsp n a) (hab : EulerPsp n (a * b)) :
    EulerPsp n b := by
  have hb_cop : b.Coprime n := (Nat.coprime_mul_iff_left.mp hab.coprime).2
  refine ⟨ha.odd, ha.isComposite, hb_cop, ?_⟩
  have hmul : ((jacobiSym (a : ℤ) n : ℤ) : ZMod n) * ((jacobiSym (b : ℤ) n : ℤ) : ZMod n) =
      ((jacobiSym (a : ℤ) n : ℤ) : ZMod n) * (b : ZMod n) ^ ((n - 1) / 2) := by
    calc ((jacobiSym (a : ℤ) n : ℤ) : ZMod n) * ((jacobiSym (b : ℤ) n : ℤ) : ZMod n)
      _ = ((jacobiSym ((a * b : ℕ) : ℤ) n : ℤ) : ZMod n) := by
          rw [Nat.cast_mul, jacobiSym.mul_left, Int.cast_mul]
      _ = ((a * b : ℕ) : ZMod n) ^ ((n - 1) / 2) := hab.jacobiSym_eq_pow
      _ = (a : ZMod n) ^ ((n - 1) / 2) * (b : ZMod n) ^ ((n - 1) / 2) := by
          rw [Nat.cast_mul, mul_pow]
      _ = ((jacobiSym (a : ℤ) n : ℤ) : ZMod n) * (b : ZMod n) ^ ((n - 1) / 2) := by
          rw [ha.jacobiSym_eq_pow]
  rcases jacobiSym.eq_one_or_neg_one (gcd_natCast_eq_one_of_coprime ha.coprime) with hj | hj
  · simpa [hj] using hmul
  · simpa [hj] using hmul

/-- Cancellation of a right Euler-pseudoprime base factor. -/
theorem of_mul_base_right {n a b : ℕ} (hb : EulerPsp n b) (hab : EulerPsp n (a * b)) :
    EulerPsp n a :=
  hb.of_mul_base (by rwa [mul_comm])

/-- Every Euler pseudoprime is a Fermat pseudoprime to the same base. -/
theorem fermatPsp {n a : ℕ} (h : EulerPsp n a) : Nat.FermatPsp n a := by
  refine ⟨(Nat.probablePrime_iff_zmod_one n h.pos_base.ne').mpr ?_,
    h.isComposite.not_prime, h.one_lt⟩
  obtain ⟨k, hk⟩ := h.odd
  have hsub : (n - 1) / 2 * 2 = n - 1 := by omega
  have hsq : jacobiSym (a : ℤ) n ^ 2 = 1 :=
    jacobiSym.sq_one (gcd_natCast_eq_one_of_coprime h.coprime)
  have hpow2 : (a : ZMod n) ^ (n - 1) = ((a : ZMod n) ^ ((n - 1) / 2)) ^ 2 := by
    nth_rw 1 [← hsub]
    rw [pow_mul]
  calc (a : ZMod n) ^ (n - 1)
    _ = ((a : ZMod n) ^ ((n - 1) / 2)) ^ 2 := hpow2
    _ = ((jacobiSym (a : ℤ) n : ℤ) : ZMod n) ^ 2 := by rw [h.jacobiSym_eq_pow]
    _ = ((jacobiSym (a : ℤ) n ^ 2 : ℤ) : ZMod n) := by rw [Int.cast_pow]
    _ = 1 := by rw [hsq, Int.cast_one]

end EulerPsp

/-- If `n` is odd and composite and is an Euler pseudoprime to every prime factor of `b ≥ 1`,
then `n` is an Euler pseudoprime to base `b`. -/
theorem eulerPsp_of_forall_prime_dvd {n b : ℕ} (hn_odd : Odd n)
    (hn_comp : PaperLib.Nat.IsComposite n) (hb : 1 ≤ b)
    (h : ∀ p : ℕ, p.Prime → p ∣ b → EulerPsp n p) : EulerPsp n b := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    rcases eq_or_lt_of_le hb with rfl | hb1
    · exact eulerPsp_one hn_odd hn_comp
    · obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hb1.ne'
      set c := b / p
      have hc_pos : 0 < c := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp_prime.pos
      have hc_lt : c < b := Nat.div_lt_self (by omega) hp_prime.one_lt
      have hbc : b = p * c := (Nat.mul_div_cancel' hp_dvd).symm
      rw [hbc]
      refine (h p hp_prime hp_dvd).mul_base (ih c hc_lt hc_pos fun q hq hqc ↦ ?_)
      exact h q hq (hqc.trans (by rw [hbc]; exact dvd_mul_left c p))

/-! ### 2. Jacobi Sign & Euler-Power Unit Homomorphisms and `PaperLib.Nat.eulerLiarSubgroup` -/

/-- The Jacobi-sign group homomorphism `(ZMod n)ˣ →* ℤˣ` for odd `n`, sending a unit `u` to `1`
when `J(u.val.val | n) = 1` and `-1` otherwise. -/
@[expose] def jacobiSignHom (n : ℕ) (hn : Odd n) : (ZMod n)ˣ →* ℤˣ where
  toFun u := if jacobiSym (u.val.val : ℤ) n = 1 then 1 else -1
  map_one' := by
    let _ : NeZero n := ⟨hn.pos.ne'⟩
    have hj : jacobiSym ((1 : (ZMod n)ˣ).val.val : ℤ) n = 1 := by
      have hmod : (1 : (ZMod n)ˣ).val.val ≡ 1 [MOD n] := by
        rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Units.val_one, Nat.cast_one]
      rw [jacobiSym_modEq hmod, Nat.cast_one, jacobiSym.one_left]
    rw [hj]
    simp
  map_mul' u v := by
    let _ : NeZero n := ⟨hn.pos.ne'⟩
    have huv : (u * v).val.val ≡ u.val.val * v.val.val [MOD n] := by
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Units.val_mul,
        Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hj : jacobiSym ((u * v).val.val : ℤ) n =
        jacobiSym (u.val.val : ℤ) n * jacobiSym (v.val.val : ℤ) n := by
      rw [jacobiSym_modEq huv, Nat.cast_mul, jacobiSym.mul_left]
    have hu : jacobiSym (u.val.val : ℤ) n = 1 ∨ jacobiSym (u.val.val : ℤ) n = -1 :=
      jacobiSym.eq_one_or_neg_one (gcd_natCast_eq_one_of_coprime (ZMod.val_coe_unit_coprime u))
    have hv : jacobiSym (v.val.val : ℤ) n = 1 ∨ jacobiSym (v.val.val : ℤ) n = -1 :=
      jacobiSym.eq_one_or_neg_one (gcd_natCast_eq_one_of_coprime (ZMod.val_coe_unit_coprime v))
    rw [hj]
    exact signUnit_mul_of_sq hu hv

/-- Evaluation formula for `PaperLib.Nat.jacobiSignHom`. -/
@[simp]
theorem jacobiSignHom_apply (n : ℕ) (hn : Odd n) (u : (ZMod n)ˣ) :
    jacobiSignHom n hn u = if jacobiSym (u.val.val : ℤ) n = 1 then 1 else -1 :=
  rfl

/-- Coercing `PaperLib.Nat.jacobiSignHom n hn u` to `ℤ` recovers `jacobiSym (u.val.val : ℤ) n`. -/
theorem coe_jacobiSignHom (n : ℕ) (hn : Odd n) (u : (ZMod n)ˣ) :
    ((jacobiSignHom n hn u : ℤˣ) : ℤ) = jacobiSym (u.val.val : ℤ) n := by
  have _ := hn
  have hu := jacobiSym.eq_one_or_neg_one
    (gcd_natCast_eq_one_of_coprime (ZMod.val_coe_unit_coprime u))
  rw [jacobiSignHom_apply]
  split_ifs with hif
  · simp [hif]
  · rcases hu with h | h
    · exact absurd h hif
    · simp [h]

/-- `PaperLib.Nat.jacobiSignHom` on `ZMod.unitOfCoprime a ha`. -/
theorem jacobiSignHom_unitOfCoprime {n a : ℕ} (hn : Odd n) (ha : a.Coprime n) :
    jacobiSignHom n hn (ZMod.unitOfCoprime a ha) =
      if jacobiSym (a : ℤ) n = 1 then 1 else -1 := by
  let _ : NeZero n := ⟨hn.pos.ne'⟩
  have hmod : (ZMod.unitOfCoprime a ha).val.val ≡ a [MOD n] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, ZMod.coe_unitOfCoprime]
  rw [jacobiSignHom_apply, jacobiSym_modEq hmod]

/-- `PaperLib.Nat.jacobiSignHom` equals `1` if and only if `jacobiSym (u.val.val : ℤ) n = 1`. -/
theorem jacobiSignHom_eq_one_iff (n : ℕ) (hn : Odd n) (u : (ZMod n)ˣ) :
    jacobiSignHom n hn u = 1 ↔ jacobiSym (u.val.val : ℤ) n = 1 := by
  rw [jacobiSignHom_apply]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- `PaperLib.Nat.jacobiSignHom` equals `-1` if and only if `jacobiSym (u.val.val : ℤ) n = -1`. -/
theorem jacobiSignHom_eq_neg_one_iff (n : ℕ) (hn : Odd n) (u : (ZMod n)ˣ) :
    jacobiSignHom n hn u = -1 ↔ jacobiSym (u.val.val : ℤ) n = -1 := by
  have _ := hn
  have hu := jacobiSym.eq_one_or_neg_one
    (gcd_natCast_eq_one_of_coprime (ZMod.val_coe_unit_coprime u))
  rw [jacobiSignHom_apply]
  split_ifs with h
  · refine iff_of_false (by decide) ?_
    rw [h]
    decide
  · refine iff_of_true rfl ?_
    rcases hu with h1 | hneg1
    · exact absurd h1 h
    · exact hneg1

/-- The unit-valued Jacobi homomorphism `(ZMod n)ˣ →* (ZMod n)ˣ` for odd `n`, sending `u` to
`1` when `J(u.val.val | n) = 1` and `-1` otherwise. -/
@[expose] def jacobiUnitHom (n : ℕ) (hn : Odd n) : (ZMod n)ˣ →* (ZMod n)ˣ where
  toFun u := if jacobiSym (u.val.val : ℤ) n = 1 then 1 else -1
  map_one' := by
    have h1 := (jacobiSignHom_eq_one_iff n hn 1).mp (jacobiSignHom n hn).map_one
    rw [h1]
    simp
  map_mul' u v := by
    have hmul := (jacobiSignHom n hn).map_mul u v
    simp only [jacobiSignHom_apply] at hmul
    split_ifs at hmul ⊢ <;> simp_all

/-- Evaluation formula for `PaperLib.Nat.jacobiUnitHom`. -/
@[simp]
theorem jacobiUnitHom_apply (n : ℕ) (hn : Odd n) (u : (ZMod n)ˣ) :
    jacobiUnitHom n hn u = if jacobiSym (u.val.val : ℤ) n = 1 then 1 else -1 :=
  rfl

/-- `PaperLib.Nat.jacobiUnitHom` factors as the canonical cast `ℤˣ →* (ZMod n)ˣ` composed with
`PaperLib.Nat.jacobiSignHom`. -/
theorem jacobiUnitHom_eq_comp_jacobiSignHom (n : ℕ) (hn : Odd n) :
    jacobiUnitHom n hn =
      (Units.map (Int.castRingHom (ZMod n)).toMonoidHom).comp (jacobiSignHom n hn) := by
  ext u
  simp only [jacobiUnitHom_apply, MonoidHom.comp_apply, jacobiSignHom_apply]
  split_ifs <;> simp

/-- Coercing `PaperLib.Nat.jacobiUnitHom n hn u` to `ZMod n` gives
`((jacobiSym (u.val.val : ℤ) n : ℤ) : ZMod n)`. -/
theorem coe_jacobiUnitHom (n : ℕ) (hn : Odd n) (u : (ZMod n)ˣ) :
    ((jacobiUnitHom n hn u : (ZMod n)ˣ) : ZMod n) =
      ((jacobiSym (u.val.val : ℤ) n : ℤ) : ZMod n) := by
  have _ := hn
  have hu := jacobiSym.eq_one_or_neg_one
    (gcd_natCast_eq_one_of_coprime (ZMod.val_coe_unit_coprime u))
  rw [jacobiUnitHom_apply]
  split_ifs with hif
  · simp [hif]
  · rcases hu with h | h
    · exact absurd h hif
    · simp [h]

/-- `PaperLib.Nat.jacobiUnitHom n hn u` is always `1` or `-1` in `(ZMod n)ˣ`. -/
theorem jacobiUnitHom_eq_one_or_neg_one (n : ℕ) (hn : Odd n) (u : (ZMod n)ˣ) :
    jacobiUnitHom n hn u = 1 ∨ jacobiUnitHom n hn u = -1 := by
  rw [jacobiUnitHom_apply]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `PaperLib.Nat.jacobiUnitHom` on `ZMod.unitOfCoprime a ha`. -/
theorem jacobiUnitHom_unitOfCoprime {n a : ℕ} (hn : Odd n) (ha : a.Coprime n) :
    jacobiUnitHom n hn (ZMod.unitOfCoprime a ha) =
      if jacobiSym (a : ℤ) n = 1 then 1 else -1 := by
  let _ : NeZero n := ⟨hn.pos.ne'⟩
  have hmod : (ZMod.unitOfCoprime a ha).val.val ≡ a [MOD n] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, ZMod.coe_unitOfCoprime]
  rw [jacobiUnitHom_apply, jacobiSym_modEq hmod]

/-- The Euler-power homomorphism `(ZMod n)ˣ →* (ZMod n)ˣ` sending `u ↦ u ^ ((n - 1) / 2)`. -/
@[expose] def eulerPowHom (n : ℕ) : (ZMod n)ˣ →* (ZMod n)ˣ where
  toFun u := u ^ ((n - 1) / 2)
  map_one' := one_pow _
  map_mul' u v := mul_pow u v ((n - 1) / 2)

/-- Evaluation formula for `PaperLib.Nat.eulerPowHom`. -/
@[simp]
theorem eulerPowHom_apply (n : ℕ) (u : (ZMod n)ˣ) :
    eulerPowHom n u = u ^ ((n - 1) / 2) :=
  rfl

/-- The *Euler liar subgroup* of `(ZMod n)ˣ` for odd `n`, defined as the equalizer locus of
`PaperLib.Nat.jacobiUnitHom n hn` and `PaperLib.Nat.eulerPowHom n`. -/
def eulerLiarSubgroup (n : ℕ) (hn : Odd n) : Subgroup (ZMod n)ˣ :=
  MonoidHom.eqLocus (jacobiUnitHom n hn) (eulerPowHom n)

/-- Homomorphism-equalizer characterization of `PaperLib.Nat.eulerLiarSubgroup`. -/
theorem mem_eulerLiarSubgroup_iff_hom {n : ℕ} {hn : Odd n} {u : (ZMod n)ˣ} :
    u ∈ eulerLiarSubgroup n hn ↔ jacobiUnitHom n hn u = eulerPowHom n u :=
  Iff.rfl

/-- Membership characterization of `PaperLib.Nat.eulerLiarSubgroup` in `ZMod n`. -/
@[simp]
theorem mem_eulerLiarSubgroup_iff {n : ℕ} {hn : Odd n} {u : (ZMod n)ˣ} :
    u ∈ eulerLiarSubgroup n hn ↔
      ((jacobiSym (u.val.val : ℤ) n : ℤ) : ZMod n) = (u : ZMod n) ^ ((n - 1) / 2) := by
  rw [mem_eulerLiarSubgroup_iff_hom, Units.ext_iff, coe_jacobiUnitHom, eulerPowHom_apply,
    Units.val_pow_eq_pow_val]

/-- Decidability of membership in `PaperLib.Nat.eulerLiarSubgroup`. -/
instance instDecidableMemEulerLiarSubgroup (n : ℕ) (hn : Odd n) :
    DecidablePred (· ∈ eulerLiarSubgroup n hn) :=
  fun u ↦ decidable_of_iff
    (((jacobiSym (u.val.val : ℤ) n : ℤ) : ZMod n) = (u : ZMod n) ^ ((n - 1) / 2))
    mem_eulerLiarSubgroup_iff.symm

/-- The Jacobi-sign homomorphism restricted to `PaperLib.Nat.eulerLiarSubgroup n hn`. -/
@[expose] def eulerLiarJacobiSignHom (n : ℕ) (hn : Odd n) : eulerLiarSubgroup n hn →* ℤˣ :=
  (jacobiSignHom n hn).comp (eulerLiarSubgroup n hn).subtype

/-- Evaluation formula for `PaperLib.Nat.eulerLiarJacobiSignHom`. -/
@[simp]
theorem eulerLiarJacobiSignHom_apply (n : ℕ) (hn : Odd n) (u : eulerLiarSubgroup n hn) :
    eulerLiarJacobiSignHom n hn u =
      if jacobiSym ((u : (ZMod n)ˣ).val.val : ℤ) n = 1 then 1 else -1 :=
  rfl

/-- `PaperLib.Nat.eulerLiarJacobiSignHom` agrees with `PaperLib.Nat.jacobiSignHom` on the
underlying unit. -/
theorem eulerLiarJacobiSignHom_eq_jacobiSignHom (n : ℕ) (hn : Odd n)
    (u : eulerLiarSubgroup n hn) :
    eulerLiarJacobiSignHom n hn u = jacobiSignHom n hn u :=
  rfl

/-- For `u ∈ eulerLiarSubgroup n hn`, casting `eulerLiarJacobiSignHom n hn u` to `ZMod n` equals
`(u : ZMod n) ^ ((n - 1) / 2)`. -/
theorem coe_eulerLiarJacobiSignHom_zmod (n : ℕ) (hn : Odd n) (u : eulerLiarSubgroup n hn) :
    (((eulerLiarJacobiSignHom n hn u : ℤˣ) : ℤ) : ZMod n) =
      ((u : (ZMod n)ˣ) : ZMod n) ^ ((n - 1) / 2) := by
  rw [eulerLiarJacobiSignHom_eq_jacobiSignHom, coe_jacobiSignHom]
  exact mem_eulerLiarSubgroup_iff.mp u.2

/-- An odd composite `n` is an Euler pseudoprime to coprime base `a` if and only if
`ZMod.unitOfCoprime a ha` belongs to `PaperLib.Nat.eulerLiarSubgroup n hn_odd`. -/
theorem eulerPsp_iff_unitOfCoprime_mem {n a : ℕ} (hn_odd : Odd n)
    (hn_comp : PaperLib.Nat.IsComposite n) (ha : a.Coprime n) :
    EulerPsp n a ↔ ZMod.unitOfCoprime a ha ∈ eulerLiarSubgroup n hn_odd := by
  let _ : NeZero n := ⟨hn_odd.pos.ne'⟩
  have hmod : (ZMod.unitOfCoprime a ha).val.val ≡ a [MOD n] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, ZMod.coe_unitOfCoprime]
  have hj : jacobiSym ((ZMod.unitOfCoprime a ha).val.val : ℤ) n = jacobiSym (a : ℤ) n :=
    jacobiSym_modEq hmod
  rw [eulerPsp_iff, mem_eulerLiarSubgroup_iff, hj, ZMod.coe_unitOfCoprime]
  exact ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨hn_odd, hn_comp, ha, h⟩⟩

/-- Euler's criterion: for any odd prime `p`, every unit belongs to
`PaperLib.Nat.eulerLiarSubgroup p hp_odd`. -/
theorem eulerLiarSubgroup_eq_top_of_prime {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    eulerLiarSubgroup p hp_odd = ⊤ := by
  let _ : Fact p.Prime := ⟨hp⟩
  refine (Subgroup.eq_top_iff' (eulerLiarSubgroup p hp_odd)).mpr fun u ↦ ?_
  rw [mem_eulerLiarSubgroup_iff, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_pow,
    Int.cast_natCast, ZMod.natCast_zmod_val]
  congr 1
  have hp2 : p % 2 = 1 := Nat.odd_iff.mp hp_odd
  omega

/-- Filtering `Finset.range n` by `EulerPsp n` coincides with filtering `Finset.Ico 1 n`. -/
theorem filter_range_eulerPsp_eq_filter_Ico (n : ℕ) :
    (Finset.range n).filter (fun a ↦ EulerPsp n a) =
      (Finset.Ico 1 n).filter (fun a ↦ EulerPsp n a) := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨ha, hpsp⟩
    exact ⟨⟨hpsp.pos_base, ha⟩, hpsp⟩
  · rintro ⟨⟨_, ha⟩, hpsp⟩
    exact ⟨ha, hpsp⟩

/-- The counts of Euler liars in `Finset.range n` and `Finset.Ico 1 n` agree. -/
theorem card_filter_range_eulerPsp_eq_card_filter_Ico (n : ℕ) :
    ((Finset.range n).filter (fun a ↦ EulerPsp n a)).card =
      ((Finset.Ico 1 n).filter (fun a ↦ EulerPsp n a)).card := by
  rw [filter_range_eulerPsp_eq_filter_Ico]

/-- For an odd composite `n`, the number of Euler liars in `Finset.range n` equals the cardinality
of `Finset.univ.filter (fun u : (ZMod n)ˣ ↦ u ∈ eulerLiarSubgroup n hn_odd)`. -/
theorem card_filter_range_eulerPsp_eq_card_filter_subgroup {n : ℕ} [Fintype (ZMod n)ˣ]
    (hn_odd : Odd n) (hn_comp : PaperLib.Nat.IsComposite n) :
    ((Finset.range n).filter (fun a ↦ EulerPsp n a)).card =
      (Finset.univ.filter (fun u : (ZMod n)ˣ ↦ u ∈ eulerLiarSubgroup n hn_odd)).card := by
  refine Finset.card_bij
    (fun a ha ↦ ZMod.unitOfCoprime a (Finset.mem_filter.mp ha).2.coprime)
    (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ heq ↦ ?_) (fun u hu ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (eulerPsp_iff_unitOfCoprime_mem hn_odd hn_comp _).mp (Finset.mem_filter.mp ha).2
  · have ha₁_lt : a₁ < n := Finset.mem_range.mp (Finset.mem_filter.mp ha₁).1
    have ha₂_lt : a₂ < n := Finset.mem_range.mp (Finset.mem_filter.mp ha₂).1
    have hval := congrArg Units.val heq
    rw [ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime, ZMod.natCast_eq_natCast_iff] at hval
    exact Nat.ModEq.eq_of_lt_of_lt hval ha₁_lt ha₂_lt
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hlt : u.val.val < n := @ZMod.val_lt n ⟨hn_odd.pos.ne'⟩ u.val
    refine ⟨u.val.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, ?_⟩, ?_⟩
    · refine (eulerPsp_iff_unitOfCoprime_mem hn_odd hn_comp (ZMod.val_coe_unit_coprime u)).mpr ?_
      have hueq : ZMod.unitOfCoprime u.val.val (ZMod.val_coe_unit_coprime u) = u :=
        Units.ext (@ZMod.natCast_zmod_val n ⟨hn_odd.pos.ne'⟩ u.val)
      rwa [hueq]
    · exact Units.ext (@ZMod.natCast_zmod_val n ⟨hn_odd.pos.ne'⟩ u.val)

/-- For an odd composite `n`, the number of Euler liars in `Finset.Ico 1 n` equals the cardinality
of `Finset.univ.filter (fun u : (ZMod n)ˣ ↦ u ∈ eulerLiarSubgroup n hn_odd)`. -/
theorem card_filter_Ico_eulerPsp_eq_card_filter_subgroup {n : ℕ} [Fintype (ZMod n)ˣ]
    (hn_odd : Odd n) (hn_comp : PaperLib.Nat.IsComposite n) :
    ((Finset.Ico 1 n).filter (fun a ↦ EulerPsp n a)).card =
      (Finset.univ.filter (fun u : (ZMod n)ˣ ↦ u ∈ eulerLiarSubgroup n hn_odd)).card := by
  rw [← card_filter_range_eulerPsp_eq_card_filter_Ico]
  exact card_filter_range_eulerPsp_eq_card_filter_subgroup hn_odd hn_comp

/-- Filtering `(ZMod n)ˣ` by `eulerLiarSubgroup n hn` has cardinality
`Nat.card (eulerLiarSubgroup n hn)`. -/
theorem card_filter_eulerLiarSubgroup_eq_natCard (n : ℕ) [Fintype (ZMod n)ˣ] (hn : Odd n) :
    (Finset.univ.filter (fun u : (ZMod n)ˣ ↦ u ∈ eulerLiarSubgroup n hn)).card =
      Nat.card (eulerLiarSubgroup n hn) := by
  rw [Nat.card_eq_fintype_card]
  convert (Fintype.card_subtype (· ∈ eulerLiarSubgroup n hn)).symm

/-- For an odd composite `n`, the number of Euler liars in `Finset.range n` equals
`Nat.card (eulerLiarSubgroup n hn_odd)`. -/
theorem card_filter_range_eulerPsp_eq_natCard_eulerLiarSubgroup {n : ℕ} (hn_odd : Odd n)
    (hn_comp : PaperLib.Nat.IsComposite n) :
    ((Finset.range n).filter (fun a ↦ EulerPsp n a)).card =
      Nat.card (eulerLiarSubgroup n hn_odd) := by
  let _ : NeZero n := ⟨hn_odd.pos.ne'⟩
  rw [card_filter_range_eulerPsp_eq_card_filter_subgroup hn_odd hn_comp,
    card_filter_eulerLiarSubgroup_eq_natCard]

/-- For an odd composite `n`, the number of Euler liars in `Finset.Ico 1 n` equals
`Nat.card (eulerLiarSubgroup n hn_odd)`. -/
theorem card_filter_Ico_eulerPsp_eq_natCard_eulerLiarSubgroup {n : ℕ} (hn_odd : Odd n)
    (hn_comp : PaperLib.Nat.IsComposite n) :
    ((Finset.Ico 1 n).filter (fun a ↦ EulerPsp n a)).card =
      Nat.card (eulerLiarSubgroup n hn_odd) := by
  rw [← card_filter_range_eulerPsp_eq_card_filter_Ico]
  exact card_filter_range_eulerPsp_eq_natCard_eulerLiarSubgroup hn_odd hn_comp

/-! ### 3. Solovay–Strassen Theorem -/

private lemma exists_coprime_not_eulerPsp_of_not_squarefree {n : ℕ} (hn_odd : Odd n)
    (hn_comp : PaperLib.Nat.IsComposite n) (hns : ¬ Squarefree n) :
    ∃ a : ℕ, a.Coprime n ∧ ¬ EulerPsp n a := by
  let _ : NeZero n := ⟨hn_odd.pos.ne'⟩
  obtain ⟨p, hp_prime, hp_sq_dvd⟩ : ∃ p, p.Prime ∧ p ^ 2 ∣ n := by
    rw [Nat.squarefree_iff_prime_squarefree] at hns
    push Not at hns
    obtain ⟨p, hp_prime, hpp⟩ := hns
    exact ⟨p, hp_prime, by simpa [sq] using hpp⟩
  have hp_dvd_n : p ∣ n := (dvd_pow_self p two_ne_zero).trans hp_sq_dvd
  have hp_odd : Odd p := hn_odd.of_dvd_nat hp_dvd_n
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp_prime.ne_zero⟩
  obtain ⟨r, hr⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp <|
    (ZMod.isCyclic_units_iff_of_odd hp_odd.pow).mpr ⟨p, 2, hp_prime, hp_odd, rfl⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at hr
  obtain ⟨s, hs⟩ := ZMod.unitsMap_surjective hp_sq_dvd r
  refine ⟨s.val.val, ZMod.val_coe_unit_coprime s, fun heuler ↦ ?_⟩
  have hfermat : Nat.FermatPsp n s.val.val := heuler.fermatPsp
  have hs_pos : s.val.val ≠ 0 := heuler.pos_base.ne'
  have hzpow : (s.val.val : ZMod n) ^ (n - 1) = 1 :=
    (Nat.probablePrime_iff_zmod_one n hs_pos).mp hfermat.1
  have hs_pow : s ^ (n - 1) = 1 := Units.ext <| by
    rw [Units.val_pow_eq_pow_val, ← ZMod.natCast_zmod_val s.val, Units.val_one]
    exact hzpow
  have hr_pow : r ^ (n - 1) = 1 := by
    rw [← hs, ← map_pow, hs_pow, map_one]
  have hphi_dvd : (p ^ 2).totient ∣ n - 1 := by
    rw [← hr]
    exact orderOf_dvd_of_pow_eq_one hr_pow
  have hp_dvd_sub : p ∣ n - 1 := by
    have hp_phi : p ∣ (p ^ 2).totient := by
      rw [Nat.totient_prime_pow_succ hp_prime 1, pow_one]
      exact dvd_mul_right p (p - 1)
    exact hp_phi.trans hphi_dvd
  exact hp_prime.not_dvd_one ((Nat.dvd_sub_iff_right hn_comp.pos hp_dvd_n).mp hp_dvd_sub)

private lemma exists_coprime_not_eulerPsp_of_squarefree {n : ℕ} (hn_odd : Odd n)
    (hn_comp : PaperLib.Nat.IsComposite n) (hsf : Squarefree n) :
    ∃ a : ℕ, a.Coprime n ∧ ¬ EulerPsp n a := by
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hn_comp.ne_one
  have hp_odd : Odd p := hn_odd.of_dvd_nat hp_dvd
  have hp_ne_two : p ≠ 2 := by
    rintro rfl
    exact absurd hp_odd (by decide)
  set m := n / p
  have hpm : n = p * m := (Nat.mul_div_cancel' hp_dvd).symm
  have hm_dvd : m ∣ n := ⟨p, by rw [hpm, mul_comm]⟩
  have hm_odd : Odd m := hn_odd.of_dvd_nat hm_dvd
  have hm_ne_zero : m ≠ 0 := by
    rintro hm0
    rw [hm0, mul_zero] at hpm
    exact hn_comp.ne_zero hpm
  have hm_ne_one : m ≠ 1 := by
    rintro hm1
    rw [hm1, mul_one] at hpm
    exact hn_comp.not_prime (hpm ▸ hp_prime)
  have hm_ge_three : 3 ≤ m := by
    have hm_mod : m % 2 = 1 := Nat.odd_iff.mp hm_odd
    rcases hm_eq : m with _ | _ | _ | k
    · exact absurd hm_eq hm_ne_zero
    · exact absurd hm_eq hm_ne_one
    · rw [hm_eq] at hm_mod; contradiction
    · omega
  have hp_not_dvd_m : ¬ p ∣ m := by
    intro hpm_dvd
    have hpsq : p ^ 2 ∣ n := by
      rw [hpm, sq]
      exact Nat.mul_dvd_mul_left p hpm_dvd
    exact hp_prime.not_isUnit (hsf p (by simpa [sq] using hpsq))
  have hcop_pm : p.Coprime m := hp_prime.coprime_iff_not_dvd.mpr hp_not_dvd_m
  let _ : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare (F := ZMod p)
    ((ZMod.ringChar_zmod_n p).substr hp_ne_two)
  set g := x.val
  have hg_eq : (g : ZMod p) = x := ZMod.natCast_zmod_val x
  have hg_nsq : ¬ IsSquare (g : ZMod p) := hg_eq.symm ▸ hx
  have hg_jacobi : jacobiSym (g : ℤ) p = -1 := by
    rw [ZMod.nonsquare_iff_jacobiSym_eq_neg_one]
    exact mod_cast hg_nsq
  have hg_ne_zero : g ≠ 0 := by
    intro hg0
    apply hg_nsq
    rw [hg0, Nat.cast_zero]
    exact ⟨0, by ring⟩
  have hg_lt : g < p := ZMod.val_lt x
  have hg_cop : g.Coprime p :=
    (hp_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hg_ne_zero)
      hg_lt)).symm
  obtain ⟨a, ha_p, ha_m⟩ := Nat.chineseRemainder hcop_pm g 1
  have ha_cop_p : a.Coprime p := by
    rw [Nat.Coprime, Nat.ModEq.gcd_eq ha_p]
    exact hg_cop
  have ha_cop_m : a.Coprime m := by
    rw [Nat.Coprime, Nat.ModEq.gcd_eq ha_m]
    exact Nat.coprime_one_left m
  have ha_cop_n : a.Coprime n := by
    rw [hpm]
    exact ha_cop_p.mul_right ha_cop_m
  refine ⟨a, ha_cop_n, fun heuler ↦ ?_⟩
  have hj_n : jacobiSym (a : ℤ) n = -1 := by
    rw [hpm, jacobiSym.mul_right' (a : ℤ) hp_prime.ne_zero hm_ne_zero,
      jacobiSym_modEq ha_p, jacobiSym_modEq ha_m, hg_jacobi, Nat.cast_one, jacobiSym.one_left,
      mul_one]
  have hpow : (-1 : ZMod n) = (a : ZMod n) ^ ((n - 1) / 2) := by
    have heq := heuler.jacobiSym_eq_pow
    rwa [hj_n, Int.cast_neg, Int.cast_one] at heq
  have hcast := congrArg (ZMod.castHom hm_dvd (ZMod m)) hpow
  simp only [map_neg, map_one, map_pow, map_natCast] at hcast
  have ham_cast : (a : ZMod m) = 1 := by
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff a 1 m).mpr ha_m
  rw [ham_cast, one_pow] at hcast
  exact zmod_neg_one_ne_one_of_two_lt (by omega : 2 < m) hcast

/-- **Solovay–Strassen theorem (coprime base form)**: every odd composite natural number `n` has a
coprime base `a` to which `n` is not an Euler pseudoprime. -/
theorem exists_coprime_not_eulerPsp {n : ℕ} (hn_odd : Odd n)
    (hn_comp : PaperLib.Nat.IsComposite n) :
    ∃ a : ℕ, a.Coprime n ∧ ¬ EulerPsp n a := by
  by_cases hsf : Squarefree n
  · exact exists_coprime_not_eulerPsp_of_squarefree hn_odd hn_comp hsf
  · exact exists_coprime_not_eulerPsp_of_not_squarefree hn_odd hn_comp hsf

/-- **Solovay–Strassen theorem (unit-group form)**: for every odd composite `n`, there exists a
unit `u : (ZMod n)ˣ` outside `PaperLib.Nat.eulerLiarSubgroup n hn_odd`. -/
theorem exists_not_mem_eulerLiarSubgroup {n : ℕ} (hn_odd : Odd n)
    (hn_comp : PaperLib.Nat.IsComposite n) :
    ∃ u : (ZMod n)ˣ, u ∉ eulerLiarSubgroup n hn_odd := by
  obtain ⟨a, ha, hnot⟩ := exists_coprime_not_eulerPsp hn_odd hn_comp
  exact ⟨ZMod.unitOfCoprime a ha,
    mt (eulerPsp_iff_unitOfCoprime_mem hn_odd hn_comp ha).mpr hnot⟩

/-- For every odd composite `n`, `PaperLib.Nat.eulerLiarSubgroup n hn_odd` is a proper subgroup of
`(ZMod n)ˣ`. -/
theorem eulerLiarSubgroup_ne_top {n : ℕ} (hn_odd : Odd n)
    (hn_comp : PaperLib.Nat.IsComposite n) :
    eulerLiarSubgroup n hn_odd ≠ ⊤ := by
  intro htop
  obtain ⟨u, hu⟩ := exists_not_mem_eulerLiarSubgroup hn_odd hn_comp
  exact hu (htop ▸ Subgroup.mem_top u)

/-- **Solovay–Strassen 1/2 bound (subgroup form)**: for every odd composite `n`, at most half of
`(ZMod n)ˣ` lies in `PaperLib.Nat.eulerLiarSubgroup n hn_odd`. -/
theorem two_mul_card_eulerLiarSubgroup_le_totient {n : ℕ} (hn_odd : Odd n)
    (hn_comp : PaperLib.Nat.IsComposite n) :
    2 * Nat.card (eulerLiarSubgroup n hn_odd) ≤ n.totient := by
  let _ : NeZero n := ⟨hn_odd.pos.ne'⟩
  set H := eulerLiarSubgroup n hn_odd
  have hne_top : H ≠ ⊤ := eulerLiarSubgroup_ne_top hn_odd hn_comp
  have hidx_ne_one : H.index ≠ 1 := by rwa [ne_eq, Subgroup.index_eq_one]
  have hidx_ne_zero : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have htwo_le_idx : 2 ≤ H.index := by omega
  calc 2 * Nat.card H
    _ ≤ H.index * Nat.card H := Nat.mul_le_mul_right (Nat.card H) htwo_le_idx
    _ = Nat.card (ZMod n)ˣ := H.index_mul_card
    _ = n.totient := by rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

/-- **Solovay–Strassen 1/2 bound (`Finset.range` form)**: for every odd composite `n`, at most
`n.totient / 2` bases below `n` satisfy `PaperLib.Nat.EulerPsp n a`. -/
theorem two_mul_card_eulerLiars_range_le_totient {n : ℕ} (hn_odd : Odd n)
    (hn_comp : PaperLib.Nat.IsComposite n) :
    2 * ((Finset.range n).filter (fun a ↦ EulerPsp n a)).card ≤ n.totient := by
  rw [card_filter_range_eulerPsp_eq_natCard_eulerLiarSubgroup hn_odd hn_comp]
  exact two_mul_card_eulerLiarSubgroup_le_totient hn_odd hn_comp

/-- **Solovay–Strassen 1/2 bound (`Finset.Ico` form)**: for every odd composite `n`, at most
`n.totient / 2` positive bases below `n` satisfy `PaperLib.Nat.EulerPsp n a`. -/
theorem two_mul_card_eulerLiars_Ico_le_totient {n : ℕ} (hn_odd : Odd n)
    (hn_comp : PaperLib.Nat.IsComposite n) :
    2 * ((Finset.Ico 1 n).filter (fun a ↦ EulerPsp n a)).card ≤ n.totient := by
  rw [card_filter_Ico_eulerPsp_eq_natCard_eulerLiarSubgroup hn_odd hn_comp]
  exact two_mul_card_eulerLiarSubgroup_le_totient hn_odd hn_comp

/-! ### 4. Miller–Rabin Strong Pseudoprimes (`PaperLib.Nat.StrongPsp`) -/

/-- A natural number `n` is a *strong pseudoprime* (Miller–Rabin pseudoprime) to base `a` if `n`
is odd and composite, `a` is coprime to `n`, and writing `n - 1 = 2 ^ s * d` with
`s = padicValNat 2 (n - 1)` and `d = (n - 1) / 2 ^ s`, either `a ^ d ≡ 1 (mod n)` or
`a ^ (2 ^ r * d) ≡ -1 (mod n)` for some `r < s`. -/
@[expose] def StrongPsp (n a : ℕ) : Prop :=
  let s := padicValNat 2 (n - 1)
  let d := (n - 1) / 2 ^ s
  Odd n ∧ PaperLib.Nat.IsComposite n ∧ a.Coprime n ∧
    ((a : ZMod n) ^ d = 1 ∨ ∃ r < s, (a : ZMod n) ^ (2 ^ r * d) = -1)

/-- Definitional equality for `PaperLib.Nat.StrongPsp`. -/
lemma strongPsp_def (n a : ℕ) :
    StrongPsp n a =
      (Odd n ∧ PaperLib.Nat.IsComposite n ∧ a.Coprime n ∧
        ((a : ZMod n) ^ ((n - 1) / 2 ^ padicValNat 2 (n - 1)) = 1 ∨
          ∃ r < padicValNat 2 (n - 1),
            (a : ZMod n) ^ (2 ^ r * ((n - 1) / 2 ^ padicValNat 2 (n - 1))) = -1)) :=
  rfl

/-- Unfolding characterization of `PaperLib.Nat.StrongPsp`. -/
@[grind =]
theorem strongPsp_iff {n a : ℕ} :
    StrongPsp n a ↔
      Odd n ∧ PaperLib.Nat.IsComposite n ∧ a.Coprime n ∧
        ((a : ZMod n) ^ ((n - 1) / 2 ^ padicValNat 2 (n - 1)) = 1 ∨
          ∃ r < padicValNat 2 (n - 1),
            (a : ZMod n) ^ (2 ^ r * ((n - 1) / 2 ^ padicValNat 2 (n - 1))) = -1) :=
  Iff.rfl

/-- Decidability of `PaperLib.Nat.StrongPsp`. -/
instance instDecidableStrongPsp (n a : ℕ) : Decidable (StrongPsp n a) :=
  let _ : Decidable (Odd n) := decidable_of_iff (n % 2 = 1) Nat.odd_iff.symm
  let s := padicValNat 2 (n - 1)
  let d := (n - 1) / 2 ^ s
  let _ : Decidable (∃ r < s, (a : ZMod n) ^ (2 ^ r * d) = -1) :=
    decidable_of_iff (∃ r ∈ Finset.range s, (a : ZMod n) ^ (2 ^ r * d) = -1)
      (by simp)
  decidable_of_iff
    (Odd n ∧ PaperLib.Nat.IsComposite n ∧ a.Coprime n ∧
      ((a : ZMod n) ^ d = 1 ∨ ∃ r < s, (a : ZMod n) ^ (2 ^ r * d) = -1))
    strongPsp_iff.symm

namespace StrongPsp

/-- If `n` is a strong pseudoprime to base `a`, then `n` is odd. -/
theorem odd {n a : ℕ} (h : StrongPsp n a) : Odd n := h.1

/-- If `n` is a strong pseudoprime to base `a`, then `n` is composite. -/
theorem isComposite {n a : ℕ} (h : StrongPsp n a) : PaperLib.Nat.IsComposite n := h.2.1

/-- If `n` is a strong pseudoprime to base `a`, then `a` is coprime to `n`. -/
theorem coprime {n a : ℕ} (h : StrongPsp n a) : a.Coprime n := h.2.2.1

/-- If `n` is a strong pseudoprime to base `a`, then `n` is nonzero. -/
theorem neZero {n a : ℕ} (h : StrongPsp n a) : NeZero n := ⟨h.isComposite.ne_zero⟩

/-- If `n` is a strong pseudoprime to base `a`, then `1 < n`. -/
theorem one_lt {n a : ℕ} (h : StrongPsp n a) : 1 < n := h.isComposite.one_lt

/-- If `n` is a strong pseudoprime to base `a`, then `4 ≤ n`. -/
theorem four_le {n a : ℕ} (h : StrongPsp n a) : 4 ≤ n := h.isComposite.four_le

/-- If `n` is a strong pseudoprime to base `a`, then `0 < a`. -/
theorem pos_base {n a : ℕ} (h : StrongPsp n a) : 0 < a := by
  by_contra h0
  have ha0 : a = 0 := by omega
  have hc := h.coprime
  rw [ha0, Nat.coprime_zero_left] at hc
  exact h.isComposite.ne_one hc

end StrongPsp

/-- `PaperLib.Nat.StrongPsp n a` depends on `a` only modulo `n`. -/
theorem strongPsp_congr_base {n a b : ℕ} (h : a ≡ b [MOD n]) :
    StrongPsp n a ↔ StrongPsp n b := by
  simp only [strongPsp_iff]
  have hcop : a.Coprime n ↔ b.Coprime n := by
    simp only [Nat.Coprime, Nat.ModEq.gcd_eq h]
  have hz : (a : ZMod n) = (b : ZMod n) := (ZMod.natCast_eq_natCast_iff a b n).mpr h
  rw [hcop, hz]

/-- Reducing the base modulo `n` preserves `PaperLib.Nat.StrongPsp`. -/
theorem strongPsp_mod_base (n a : ℕ) : StrongPsp n (a % n) ↔ StrongPsp n a :=
  strongPsp_congr_base (Nat.mod_modEq a n)

/-- Every odd composite number is a strong pseudoprime to base `1`. -/
theorem strongPsp_one {n : ℕ} (hn_odd : Odd n) (hn_comp : PaperLib.Nat.IsComposite n) :
    StrongPsp n 1 := by
  refine ⟨hn_odd, hn_comp, Nat.coprime_one_left n, Or.inl ?_⟩
  simp

private lemma two_pow_padicValNat_mul_div {n : ℕ} (hn_odd : Odd n) (hn_one : 1 < n) :
    2 ^ padicValNat 2 (n - 1) * ((n - 1) / 2 ^ padicValNat 2 (n - 1)) = n - 1 ∧
      1 ≤ padicValNat 2 (n - 1) ∧
      Odd ((n - 1) / 2 ^ padicValNat 2 (n - 1)) := by
  set s := padicValNat 2 (n - 1)
  have hmul : Nat.divMaxPow (n - 1) 2 * 2 ^ s = n - 1 :=
    Nat.divMaxPow_mul_pow_padicValNat 2 (n - 1)
  have hdiv_eq : (n - 1) / 2 ^ s = Nat.divMaxPow (n - 1) 2 := by
    nth_rw 1 [← hmul]
    exact Nat.mul_div_cancel _ (pow_pos (by decide) s)
  have hpow_mul : 2 ^ s * ((n - 1) / 2 ^ s) = n - 1 := by
    rw [hdiv_eq, mul_comm, hmul]
  have h2_dvd : 2 ∣ n - 1 := by
    obtain ⟨k, hk⟩ := hn_odd
    exact ⟨k, by omega⟩
  have hne : n - 1 ≠ 0 := by omega
  have hs_pos : 1 ≤ padicValNat 2 (n - 1) := by
    have hm_dvd : 2 ^ 1 ∣ n - 1 := by simpa using h2_dvd
    rw [Nat.padicValNat_def]
    exact (Nat.pow_dvd_iff_le_multiplicity (by decide) hne).mp hm_dvd
  have hnot_dvd : ¬ 2 ∣ (n - 1) / 2 ^ s := by
    rw [hdiv_eq]
    exact Nat.not_dvd_divMaxPow one_lt_two hne
  have hd_odd : Odd ((n - 1) / 2 ^ s) :=
    Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp hnot_dvd)
  exact ⟨hpow_mul, hs_pos, hd_odd⟩

namespace StrongPsp

/-- Every strong pseudoprime is a Fermat pseudoprime to the same base. -/
theorem fermatPsp {n a : ℕ} (h : StrongPsp n a) : Nat.FermatPsp n a := by
  refine ⟨(Nat.probablePrime_iff_zmod_one n h.pos_base.ne').mpr ?_,
    h.isComposite.not_prime, h.one_lt⟩
  obtain ⟨hpow_mul, -, -⟩ := two_pow_padicValNat_mul_div h.odd h.one_lt
  set s := padicValNat 2 (n - 1)
  set d := (n - 1) / 2 ^ s
  rcases h.2.2.2 with hd1 | ⟨r, hr_lt, hrd⟩
  · rw [← hpow_mul, mul_comm, pow_mul, hd1, one_pow]
  · have hsplit : n - 1 = (2 ^ r * d) * 2 * 2 ^ (s - r - 1) := by
      have h2s : 2 ^ s = 2 ^ r * 2 * 2 ^ (s - r - 1) := by
        rw [← pow_succ, ← pow_add, show r + 1 + (s - r - 1) = s by omega]
      rw [← hpow_mul, h2s]
      ring
    rw [hsplit, pow_mul, pow_mul, hrd, neg_one_sq, one_pow]

end StrongPsp

private lemma jacobiSym_eq_one_of_pow_odd_eq_one {n a d : ℕ} (hn0 : n ≠ 0) (ha : a.Coprime n)
    (hd : Odd d) (hpow : (a : ZMod n) ^ d = 1) : jacobiSym (a : ℤ) n = 1 := by
  have hprime_j : ∀ p ∈ n.primeFactorsList, jacobiSym (a : ℤ) p = 1 := by
    intro p hp_mem
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactorsList hp_mem
    have ha_p : a.Coprime p := ha.coprime_dvd_right hp_dvd
    have hcast := congrArg (ZMod.castHom hp_dvd (ZMod p)) hpow
    simp only [map_pow, map_natCast, map_one] at hcast
    have hpow_j : jacobiSym (a : ℤ) p ^ d = 1 := by
      have hmod : a ^ d ≡ 1 [MOD p] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        simpa using hcast
      rw [← jacobiSym.pow_left, ← Nat.cast_pow, jacobiSym_modEq hmod, Nat.cast_one,
        jacobiSym.one_left]
    rcases jacobiSym.eq_one_or_neg_one (gcd_natCast_eq_one_of_coprime ha_p) with hj | hj
    · exact hj
    · rw [hj, hd.neg_one_pow] at hpow_j
      exact absurd hpow_j (by decide)
  have hf₀ (p : ℕ) (hp_mem : p ∈ n.primeFactorsList) : p ≠ 0 :=
    (Nat.pos_of_mem_primeFactorsList hp_mem).ne.symm
  rw [← Nat.prod_primeFactorsList hn0, jacobiSym.list_prod_right hf₀]
  exact List.prod_eq_one fun z hz ↦ by
    obtain ⟨p, hp_mem, rfl⟩ := List.mem_map.mp hz
    exact hprime_j p hp_mem

private lemma prime_dvd_sub_one_and_jacobiSym_of_pow_eq_neg_one {n a d r p : ℕ}
    (hn_odd : Odd n) (ha : a.Coprime n) (hd : Odd d) (hp : p ∈ n.primeFactorsList)
    (hrd : (a : ZMod n) ^ (2 ^ r * d) = -1) :
    2 ^ (r + 1) ∣ p - 1 ∧ jacobiSym (a : ℤ) p = (-1) ^ ((p - 1) / 2 ^ (r + 1)) := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactorsList hp
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactorsList hp
  have hp_odd : Odd p := hn_odd.of_dvd_nat hp_dvd
  have hp_ne_two : p ≠ 2 := by rintro rfl; exact absurd hp_odd (by decide)
  have hp_two_lt : 2 < p := lt_of_le_of_ne hp_prime.two_le hp_ne_two.symm
  have ha_p : a.Coprime p := ha.coprime_dvd_right hp_dvd
  have hcast := congrArg (ZMod.castHom hp_dvd (ZMod p)) hrd
  simp only [map_pow, map_natCast, map_neg, map_one] at hcast
  let _ : NeZero p := ⟨hp_prime.ne_zero⟩
  set u : (ZMod p)ˣ := (ZMod.unitOfCoprime a ha_p) ^ d
  have hu_r : u ^ 2 ^ r = -1 := Units.ext <| by
    simpa [u, ZMod.coe_unitOfCoprime, ← pow_mul, mul_comm d (2 ^ r)] using hcast
  have hu_r1 : u ^ 2 ^ (r + 1) = 1 := by
    rw [pow_succ, pow_mul, hu_r, neg_one_sq]
  have hne_neg_one : (-1 : (ZMod p)ˣ) ≠ 1 := by
    intro h1
    exact zmod_neg_one_ne_one_of_two_lt hp_two_lt (congrArg Units.val h1)
  have hord : orderOf u = 2 ^ (r + 1) :=
    orderOf_eq_prime_pow (by rw [hu_r]; exact hne_neg_one) hu_r1
  have hdvd_p1 : 2 ^ (r + 1) ∣ p - 1 := by
    rw [← hord, ← Nat.totient_prime hp_prime, ← ZMod.card_units_eq_totient]
    exact orderOf_dvd_card
  refine ⟨hdvd_p1, ?_⟩
  set k := (p - 1) / 2 ^ (r + 1)
  have hk_eq : (p - 1) / 2 = 2 ^ r * k := by
    have hmul_k : 2 ^ (r + 1) * k = p - 1 := Nat.mul_div_cancel' hdvd_p1
    rw [pow_succ', mul_assoc] at hmul_k
    rw [← hmul_k, Nat.mul_div_right _ (by decide)]
  have hp2_eq : p / 2 = (p - 1) / 2 := by
    have := Nat.odd_iff.mp hp_odd
    omega
  let _ : Fact p.Prime := ⟨hp_prime⟩
  have hleg :
      ((legendreSym p ((a ^ d : ℕ) : ℤ) : ℤ) : ZMod p) = ((((-1 : ℤ) ^ k : ℤ) : ZMod p)) := by
    rw [legendreSym.eq_pow, hp2_eq, hk_eq, Int.cast_natCast, Nat.cast_pow]
    have hpu : ((a : ZMod p) ^ d) ^ (2 ^ r * k) = (-1 : ZMod p) ^ k := by
      rw [pow_mul]
      have hur' : ((a : ZMod p) ^ d) ^ 2 ^ r = -1 := by
        simpa [← pow_mul, mul_comm d (2 ^ r)] using hcast
      rw [hur']
    simpa [Int.cast_pow] using hpu
  have hleg_int : legendreSym p ((a ^ d : ℕ) : ℤ) = (-1) ^ k := by
    have had_p : (a ^ d : ℕ).Coprime p := ha_p.pow_left d
    have hl1 :
        legendreSym p ((a ^ d : ℕ) : ℤ) = 1 ∨ legendreSym p ((a ^ d : ℕ) : ℤ) = -1 := by
      rw [jacobiSym.legendreSym.to_jacobiSym]
      exact mod_cast jacobiSym.eq_one_or_neg_one (gcd_natCast_eq_one_of_coprime had_p)
    rcases hl1 with hl | hl <;> rcases Nat.even_or_odd k with hk_ev | hk_od
    · rw [hl, hk_ev.neg_one_pow]
    · rw [hl, hk_od.neg_one_pow] at hleg
      exfalso
      exact zmod_neg_one_ne_one_of_two_lt hp_two_lt (by simpa using hleg.symm)
    · rw [hl, hk_ev.neg_one_pow] at hleg
      exfalso
      exact zmod_neg_one_ne_one_of_two_lt hp_two_lt (by simpa using hleg)
    · rw [hl, hk_od.neg_one_pow]
  have hj_pow : jacobiSym (a : ℤ) p ^ d = (-1) ^ k := by
    rw [← jacobiSym.pow_left, ← Nat.cast_pow, ← jacobiSym.legendreSym.to_jacobiSym]
    exact mod_cast hleg_int
  rcases jacobiSym.eq_one_or_neg_one (gcd_natCast_eq_one_of_coprime ha_p) with hj | hj
  · rw [hj, one_pow] at hj_pow
    exact hj.trans hj_pow
  · rw [hj, hd.neg_one_pow] at hj_pow
    exact hj.trans hj_pow

private lemma list_prod_zmod_two_mul_eq_one_add (M : ℕ) (hM2 : 2 * M ∣ M ^ 2) (l : List ℕ)
    (hl : ∀ p ∈ l, M ∣ p - 1 ∧ 1 ≤ p) :
    (l.prod : ZMod (2 * M)) =
      1 + (M : ZMod (2 * M)) * ((l.map fun p ↦ (p - 1) / M).sum : ℕ) := by
  induction l with
  | nil => simp
  | cons q qs ih =>
    have hq := hl q List.mem_cons_self
    have hqs := ih fun p hp ↦ hl p (List.mem_cons_of_mem q hp)
    have hq_eq : (q : ZMod (2 * M)) =
        1 + (M : ZMod (2 * M)) * (((q - 1) / M : ℕ) : ZMod (2 * M)) := by
      have hq1 : q = 1 + M * ((q - 1) / M) := by
        have := Nat.mul_div_cancel' hq.1
        omega
      conv_lhs => rw [hq1]
      push_cast
      rfl
    have hM2_zero : (M : ZMod (2 * M)) * (M : ZMod (2 * M)) = 0 := by
      rw [← Nat.cast_mul, ← sq, ZMod.natCast_eq_zero_iff]
      exact hM2
    rw [List.prod_cons, Nat.cast_mul, hq_eq, hqs, List.map_cons, List.sum_cons, Nat.cast_add]
    calc (1 + (M : ZMod (2 * M)) * ((q - 1) / M : ℕ)) *
          (1 + (M : ZMod (2 * M)) * ((qs.map fun p ↦ (p - 1) / M).sum : ℕ))
      _ = 1 + (M : ZMod (2 * M)) *
            (((q - 1) / M : ℕ) + ((qs.map fun p ↦ (p - 1) / M).sum : ℕ)) +
            ((M : ZMod (2 * M)) * (M : ZMod (2 * M))) *
              (((q - 1) / M : ℕ) * ((qs.map fun p ↦ (p - 1) / M).sum : ℕ)) := by ring
      _ = 1 + (M : ZMod (2 * M)) *
            (((q - 1) / M : ℕ) + ((qs.map fun p ↦ (p - 1) / M).sum : ℕ)) := by
          rw [hM2_zero, zero_mul, add_zero]

namespace StrongPsp

/-- **Monier–Rabin / Pomerance–Selfridge–Wagstaff**: every strong pseudoprime is an Euler
pseudoprime to the same base. -/
theorem eulerPsp {n a : ℕ} (h : StrongPsp n a) : EulerPsp n a := by
  refine ⟨h.odd, h.isComposite, h.coprime, ?_⟩
  obtain ⟨hpow_mul, hs_pos, hd_odd⟩ := two_pow_padicValNat_mul_div h.odd h.one_lt
  set s := padicValNat 2 (n - 1)
  set d := (n - 1) / 2 ^ s
  have hn0 : n ≠ 0 := h.isComposite.ne_zero
  have hsub2 : (n - 1) / 2 = 2 ^ (s - 1) * d := by
    have h2s : 2 ^ s = 2 * 2 ^ (s - 1) := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
    rw [← hpow_mul, h2s, mul_assoc, Nat.mul_div_right _ (by decide)]
  rcases h.2.2.2 with hd1 | ⟨r, hr_lt, hrd⟩
  · have hrhs : (a : ZMod n) ^ ((n - 1) / 2) = 1 := by
      rw [hsub2, mul_comm, pow_mul, hd1, one_pow]
    rw [jacobiSym_eq_one_of_pow_odd_eq_one hn0 h.coprime hd_odd hd1, Int.cast_one, hrhs]
  · have hrhs : (a : ZMod n) ^ ((n - 1) / 2) = (((-1 : ℤ) ^ (2 ^ (s - 1 - r)) : ℤ) : ZMod n) := by
      have hsplit : (n - 1) / 2 = (2 ^ r * d) * 2 ^ (s - 1 - r) := by
        rw [hsub2, mul_right_comm, ← pow_add, show r + (s - 1 - r) = s - 1 by omega]
      rw [hsplit, pow_mul, hrd]
      rcases eq_or_lt_of_le (show r ≤ s - 1 by omega) with rfl | hr_lt1
      · simp
      · have heven : Even (2 ^ (s - 1 - r)) := Even.pow_of_ne_zero even_two (by omega)
        simp [heven.neg_one_pow]
    have hprime_dvd : ∀ p ∈ n.primeFactorsList,
        2 ^ (r + 1) ∣ p - 1 ∧ jacobiSym (a : ℤ) p = (-1) ^ ((p - 1) / 2 ^ (r + 1)) :=
      fun p hp ↦ prime_dvd_sub_one_and_jacobiSym_of_pow_eq_neg_one h.odd h.coprime hd_odd hp hrd
    set M := 2 ^ (r + 1)
    have hM2 : 2 * M ∣ M ^ 2 := by
      have h2M : 2 * M = 2 ^ (r + 2) := by rw [pow_succ']
      have hMsq : M ^ 2 = 2 ^ (2 * r + 2) := by rw [← pow_mul]; congr 1; omega
      rw [h2M, hMsq]
      exact Nat.pow_dvd_pow 2 (by omega)
    set S := (n.primeFactorsList.map fun p ↦ (p - 1) / M).sum
    have hprod_eq : (n : ZMod (2 * M)) = 1 + (M : ZMod (2 * M)) * (S : ZMod (2 * M)) := by
      have hl := list_prod_zmod_two_mul_eq_one_add M hM2 n.primeFactorsList fun p hp ↦
        ⟨(hprime_dvd p hp).1, (Nat.prime_of_mem_primeFactorsList hp).one_lt.le⟩
      rw [Nat.prod_primeFactorsList hn0] at hl
      exact hl
    have hn_sub_mod : 2 * M ∣ n - 1 ↔ 2 ∣ S := by
      have hcast_sub : ((n - 1 : ℕ) : ZMod (2 * M)) = (M : ZMod (2 * M)) * (S : ZMod (2 * M)) := by
        rw [Nat.cast_sub h.one_lt.le, hprod_eq]
        ring
      rw [← ZMod.natCast_eq_zero_iff, hcast_sub, ← Nat.cast_mul,
        ZMod.natCast_eq_zero_iff, show 2 * M = M * 2 by ring,
        Nat.mul_dvd_mul_iff_left (pow_pos (by decide) (r + 1))]
    have hj_n : jacobiSym (a : ℤ) n = (-1 : ℤ) ^ S := by
      have hf₀ (p : ℕ) (hp_mem : p ∈ n.primeFactorsList) : p ≠ 0 :=
        (Nat.pos_of_mem_primeFactorsList hp_mem).ne.symm
      rw [← Nat.prod_primeFactorsList hn0, jacobiSym.list_prod_right hf₀]
      have hmap : n.primeFactorsList.map (fun p ↦ jacobiSym (a : ℤ) p) =
          n.primeFactorsList.map (fun p ↦ (-1 : ℤ) ^ ((p - 1) / M)) :=
        List.map_congr_left fun p hp ↦ (hprime_dvd p hp).2
      rw [hmap]
      clear hmap hprod_eq hn_sub_mod hprime_dvd
      dsimp only [S]
      induction n.primeFactorsList with
      | nil => simp
      | cons q qs ih => simp [ih, pow_add]
    have h2r2_dvd : 2 * M ∣ n - 1 ↔ r + 2 ≤ s := by
      have h2M : 2 * M = 2 ^ (r + 2) := by rw [pow_succ']
      rw [h2M]
      change 2 ^ (r + 2) ∣ n - 1 ↔ r + 2 ≤ padicValNat 2 (n - 1)
      rw [Nat.padicValNat_def]
      exact Nat.pow_dvd_iff_le_multiplicity (by decide) (Nat.sub_ne_zero_of_lt h.one_lt)
    rw [hj_n, hrhs]
    rcases eq_or_lt_of_le (show r ≤ s - 1 by omega) with rfl | hr_lt1
    · have hnot_even : ¬ 2 ∣ S := by rw [← hn_sub_mod, h2r2_dvd]; omega
      simp [(Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp hnot_even)).neg_one_pow]
    · have heven_S : 2 ∣ S := by rw [← hn_sub_mod, h2r2_dvd]; omega
      have heven_pow : Even (2 ^ (s - 1 - r)) := Even.pow_of_ne_zero even_two (by omega)
      simp [(even_iff_two_dvd.mpr heven_S).neg_one_pow, heven_pow.neg_one_pow]

end StrongPsp

namespace EulerPsp

/-- Every Euler pseudoprime `n` with `n ≡ 3 (mod 4)` is a strong pseudoprime to the same base. -/
theorem strongPsp_of_mod_four_eq_three {n a : ℕ} (h : EulerPsp n a) (hn4 : n % 4 = 3) :
    StrongPsp n a := by
  have _h1 : 1 < n := h.one_lt
  have _hne : n - 1 ≠ 0 := by omega
  have h2_dvd : 2 ^ 1 ∣ n - 1 := by omega
  have h4_ndvd : ¬ 2 ^ 2 ∣ n - 1 := by omega
  have hs : padicValNat 2 (n - 1) = 1 := by
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_of_dvd_of_not_dvd h2_dvd h4_ndvd
  refine ⟨h.odd, h.isComposite, h.coprime, ?_⟩
  have hd_eq : (n - 1) / 2 ^ padicValNat 2 (n - 1) = (n - 1) / 2 := by rw [hs, pow_one]
  have hpow := h.jacobiSym_eq_pow.symm
  rcases jacobiSym.eq_one_or_neg_one (gcd_natCast_eq_one_of_coprime h.coprime) with hj | hj
  · left
    rw [hd_eq, hpow, hj, Int.cast_one]
  · right
    refine ⟨0, by rw [hs]; exact zero_lt_one, ?_⟩
    rw [pow_zero, one_mul, hd_eq, hpow, hj, Int.cast_neg, Int.cast_one]

/-- Every Euler pseudoprime `n` to base `a` satisfying `a ^ ((n - 1) / 2) = -1` in `ZMod n` is
a strong pseudoprime to base `a`. -/
theorem strongPsp_of_pow_eq_neg_one {n a : ℕ} (h : EulerPsp n a)
    (hpow : (a : ZMod n) ^ ((n - 1) / 2) = -1) : StrongPsp n a := by
  obtain ⟨hpow_mul, hs_pos, -⟩ := two_pow_padicValNat_mul_div h.odd h.one_lt
  set s := padicValNat 2 (n - 1)
  set d := (n - 1) / 2 ^ s
  refine ⟨h.odd, h.isComposite, h.coprime, Or.inr ⟨s - 1, by omega, ?_⟩⟩
  have hsplit : 2 ^ (s - 1) * d = (n - 1) / 2 := by
    have h2s : 2 ^ s = 2 * 2 ^ (s - 1) := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
    rw [← hpow_mul, h2s, mul_assoc, Nat.mul_div_right _ (by decide)]
  rwa [hsplit]

/-- Every Euler pseudoprime `n` to base `a` with `J(a | n) = -1` is a strong pseudoprime to
base `a`. -/
theorem strongPsp_of_jacobiSym_eq_neg_one {n a : ℕ} (h : EulerPsp n a)
    (hj : jacobiSym (a : ℤ) n = -1) : StrongPsp n a := by
  refine h.strongPsp_of_pow_eq_neg_one ?_
  rw [← h.jacobiSym_eq_pow, hj, Int.cast_neg, Int.cast_one]

end EulerPsp

/-! ### 5. Positive, Negative, and Sharpness Witnesses -/

/-- Positive witness: `561` is an Euler pseudoprime to base `2`. -/
theorem eulerPsp_561_two : EulerPsp 561 2 := by
  have hcomp : PaperLib.Nat.IsComposite 561 := by
    rw [show (561 : ℕ) = 3 * 187 by norm_num]
    exact PaperLib.Nat.isComposite_of_mul (by decide) (by decide)
  have hodd : Odd 561 := ⟨280, by norm_num⟩
  have hcop : Nat.Coprime 2 561 := by decide
  have hj : jacobiSym ((2 : ℕ) : ℤ) 561 = 1 := by
    rw [Nat.cast_ofNat, jacobiSym.at_two hodd]
    decide
  have h3 : 2 ^ 280 ≡ 1 [MOD 3] := by
    rw [show (280 : ℕ) = 2 * 140 by norm_num, pow_mul]
    exact ((by decide : 2 ^ 2 ≡ 1 [MOD 3]).pow 140).trans (by rw [Nat.one_pow])
  have h11 : 2 ^ 280 ≡ 1 [MOD 11] := by
    rw [show (280 : ℕ) = 10 * 28 by norm_num, pow_mul]
    exact ((by decide : 2 ^ 10 ≡ 1 [MOD 11]).pow 28).trans (by rw [Nat.one_pow])
  have h17 : 2 ^ 280 ≡ 1 [MOD 17] := by
    rw [show (280 : ℕ) = 8 * 35 by norm_num, pow_mul]
    exact ((by decide : 2 ^ 8 ≡ 1 [MOD 17]).pow 35).trans (by rw [Nat.one_pow])
  have h561 : 2 ^ 280 ≡ 1 [MOD 561] := by
    rw [show (561 : ℕ) = 3 * 11 * 17 by norm_num]
    exact modEq_of_modEq_mul_three (by decide) (by decide) h3 h11 h17
  have hz : ((2 : ℕ) : ZMod 561) ^ ((561 - 1) / 2) = 1 := by
    rw [show (561 - 1) / 2 = 280 by norm_num, ← Nat.cast_pow, ← Nat.cast_one,
      ZMod.natCast_eq_natCast_iff]
    exact h561
  refine ⟨hodd, hcomp, hcop, ?_⟩
  simpa only [hj, Int.cast_one] using hz.symm

/-- Negative witness: `561` is not an Euler pseudoprime to base `3` (`3 ∣ 561`). -/
theorem not_eulerPsp_561_three : ¬ EulerPsp 561 3 := by
  intro h
  have hcop : Nat.Coprime 3 561 := h.coprime
  revert hcop
  decide

/-- Negative witness: `15` is not an Euler pseudoprime to base `2`. -/
theorem not_eulerPsp_15_two : ¬ EulerPsp 15 2 := by
  intro h
  have hpow := h.jacobiSym_eq_pow
  have hj : jacobiSym ((2 : ℕ) : ℤ) 15 = 1 := by
    rw [Nat.cast_ofNat, jacobiSym.at_two h.odd]
    decide
  rw [hj, Int.cast_one] at hpow
  exact absurd hpow (by decide)

/-- Sharpness witness: `341` is a Fermat pseudoprime to base `2`, but not an Euler pseudoprime to
base `2` (`J(2 | 341) = -1` whereas `2 ^ 170 ≡ 1 (mod 341)`). -/
theorem fermatPsp_341_two_and_not_eulerPsp : Nat.FermatPsp 341 2 ∧ ¬ EulerPsp 341 2 := by
  have h2_10 : 2 ^ 10 ≡ 1 [MOD 341] := by decide
  have h2_170 : 2 ^ 170 ≡ 1 [MOD 341] := by
    rw [show (170 : ℕ) = 10 * 17 by norm_num, pow_mul]
    exact (h2_10.pow 17).trans (by rw [Nat.one_pow])
  have h2_340 : 2 ^ 340 ≡ 1 [MOD 341] := by
    rw [show (340 : ℕ) = 10 * 34 by norm_num, pow_mul]
    exact (h2_10.pow 34).trans (by rw [Nat.one_pow])
  have hnot_prime : ¬ Nat.Prime 341 := by
    rw [show (341 : ℕ) = 11 * 31 by norm_num]
    exact Nat.not_prime_mul (by decide) (by decide)
  have hprob : Nat.ProbablePrime 341 2 := by
    rw [Nat.probablePrime_iff_modEq 341 (by decide), show 341 - 1 = 340 by norm_num]
    exact h2_340
  have hfermat : Nat.FermatPsp 341 2 := ⟨hprob, hnot_prime, by decide⟩
  have hj : jacobiSym ((2 : ℕ) : ℤ) 341 = -1 := by
    rw [Nat.cast_ofNat, jacobiSym.at_two ⟨170, by norm_num⟩]
    decide
  refine ⟨hfermat, fun heuler ↦ ?_⟩
  have hz : ((2 : ℕ) : ZMod 341) ^ ((341 - 1) / 2) = 1 := by
    rw [show (341 - 1) / 2 = 170 by norm_num, ← Nat.cast_pow, ← Nat.cast_one,
      ZMod.natCast_eq_natCast_iff]
    exact h2_170
  have hpow := heuler.jacobiSym_eq_pow
  rw [hj, Int.cast_neg, Int.cast_one, hz] at hpow
  exact zmod_neg_one_ne_one_of_two_lt (by decide : 2 < 341) hpow

/-- Sharpness witness: `1729` is an Euler pseudoprime to base `2`, but not a strong pseudoprime to
base `2`. -/
theorem eulerPsp_1729_two_and_not_strongPsp : EulerPsp 1729 2 ∧ ¬ StrongPsp 1729 2 := by
  have hcomp : PaperLib.Nat.IsComposite 1729 := by
    rw [show (1729 : ℕ) = 7 * 247 by norm_num]
    exact PaperLib.Nat.isComposite_of_mul (by decide) (by decide)
  have hodd : Odd 1729 := ⟨864, by norm_num⟩
  have hcop : Nat.Coprime 2 1729 := by decide
  have hj : jacobiSym ((2 : ℕ) : ℤ) 1729 = 1 := by
    rw [Nat.cast_ofNat, jacobiSym.at_two hodd]
    decide
  have h7 : 2 ^ 864 ≡ 1 [MOD 7] := by
    rw [show (864 : ℕ) = 3 * 288 by norm_num, pow_mul]
    exact ((by decide : 2 ^ 3 ≡ 1 [MOD 7]).pow 288).trans (by rw [Nat.one_pow])
  have h13 : 2 ^ 864 ≡ 1 [MOD 13] := by
    rw [show (864 : ℕ) = 12 * 72 by norm_num, pow_mul]
    exact ((by decide : 2 ^ 12 ≡ 1 [MOD 13]).pow 72).trans (by rw [Nat.one_pow])
  have h19 : 2 ^ 864 ≡ 1 [MOD 19] := by
    rw [show (864 : ℕ) = 18 * 48 by norm_num, pow_mul]
    exact ((by decide : 2 ^ 18 ≡ 1 [MOD 19]).pow 48).trans (by rw [Nat.one_pow])
  have h1729 : 2 ^ 864 ≡ 1 [MOD 1729] := by
    rw [show (1729 : ℕ) = 7 * 13 * 19 by norm_num]
    exact modEq_of_modEq_mul_three (by decide) (by decide) h7 h13 h19
  have hz : ((2 : ℕ) : ZMod 1729) ^ ((1729 - 1) / 2) = 1 := by
    rw [show (1729 - 1) / 2 = 864 by norm_num, ← Nat.cast_pow, ← Nat.cast_one,
      ZMod.natCast_eq_natCast_iff]
    exact h1729
  have heuler : EulerPsp 1729 2 := ⟨hodd, hcomp, hcop, by rw [hj, Int.cast_one, hz]⟩
  refine ⟨heuler, fun hstrong ↦ ?_⟩
  have hs : padicValNat 2 (1729 - 1) = 6 :=
    padicValNat_two_eq_of_eq 6 27 (by norm_num) ⟨13, by norm_num⟩
  have hd : (1729 - 1) / 2 ^ padicValNat 2 (1729 - 1) = 27 := by
    rw [hs]; norm_num
  have h7_dvd : 7 ∣ 1729 := ⟨247, by norm_num⟩
  rcases hstrong.2.2.2 with hd1 | ⟨r, -, hrd⟩
  · rw [hd] at hd1
    have h13_dvd : 13 ∣ 1729 := ⟨133, by norm_num⟩
    have hcast := congrArg (ZMod.castHom h13_dvd (ZMod 13)) hd1
    simp only [map_pow, map_natCast, map_one] at hcast
    exact absurd hcast (by decide)
  · rw [hd] at hrd
    have hcast := congrArg (ZMod.castHom h7_dvd (ZMod 7)) hrd
    simp only [map_pow, map_natCast, map_neg, map_one] at hcast
    rw [Nat.cast_ofNat] at hcast
    have h2_3 : (2 : ZMod 7) ^ 3 = 1 := by decide
    have h2_27 : (2 : ZMod 7) ^ (2 ^ r * 27) = 1 := by
      rw [show 2 ^ r * 27 = 3 * (9 * 2 ^ r) by ring, pow_mul, h2_3, one_pow]
    rw [h2_27] at hcast
    exact absurd hcast (by decide)

/-- Positive witness: `25` is a strong pseudoprime to base `7`. -/
theorem strongPsp_25_seven : StrongPsp 25 7 := by
  have hcomp : PaperLib.Nat.IsComposite 25 := by
    rw [show (25 : ℕ) = 5 * 5 by norm_num]
    exact PaperLib.Nat.isComposite_of_mul (by decide) (by decide)
  have hs : padicValNat 2 (25 - 1) = 3 :=
    padicValNat_two_eq_of_eq 3 3 (by norm_num) ⟨1, by norm_num⟩
  have hd : (25 - 1) / 2 ^ padicValNat 2 (25 - 1) = 3 := by rw [hs]; norm_num
  refine ⟨⟨12, by norm_num⟩, hcomp, by decide, Or.inr ⟨1, by rw [hs]; omega, ?_⟩⟩
  rw [hd]
  decide

/-- Positive witness: `2047` is a strong pseudoprime to base `2`. -/
theorem strongPsp_2047_two : StrongPsp 2047 2 := by
  have hcomp : PaperLib.Nat.IsComposite 2047 := by
    rw [show (2047 : ℕ) = 23 * 89 by norm_num]
    exact PaperLib.Nat.isComposite_of_mul (by decide) (by decide)
  have hodd : Odd 2047 := ⟨1023, by norm_num⟩
  have hcop : Nat.Coprime 2 2047 := by decide
  have hs : padicValNat 2 (2047 - 1) = 1 :=
    padicValNat_two_eq_of_eq 1 1023 (by norm_num) ⟨511, by norm_num⟩
  have hd : (2047 - 1) / 2 ^ padicValNat 2 (2047 - 1) = 1023 := by
    rw [hs]; norm_num
  have h2_11 : (2 : ZMod 2047) ^ 11 = 1 := by decide
  have h2_1023 : ((2 : ℕ) : ZMod 2047) ^ 1023 = 1 := by
    rw [Nat.cast_ofNat, show (1023 : ℕ) = 11 * 93 by norm_num, pow_mul, h2_11, one_pow]
  refine ⟨hodd, hcomp, hcop, Or.inl ?_⟩
  rwa [hd]

/-- Negative witness: `15` is not a strong pseudoprime to base `2`. -/
theorem not_strongPsp_15_two : ¬ StrongPsp 15 2 := by
  intro h
  have hs : padicValNat 2 (15 - 1) = 1 :=
    padicValNat_two_eq_of_eq 1 7 (by norm_num) ⟨3, by norm_num⟩
  have hd : (15 - 1) / 2 ^ padicValNat 2 (15 - 1) = 7 := by rw [hs]; norm_num
  rcases h.2.2.2 with hd1 | ⟨r, hr, hrd⟩
  · rw [hd] at hd1
    exact absurd hd1 (by decide)
  · have hr0 : r = 0 := by rw [hs] at hr; omega
    subst hr0
    rw [pow_zero, one_mul, hd] at hrd
    exact absurd hrd (by decide)

/-- Negative witness: `561` is not a strong pseudoprime to base `2` (showing `561` is an Euler
pseudoprime to base `2` without being a strong pseudoprime to base `2`). -/
theorem not_strongPsp_561_two : ¬ StrongPsp 561 2 := by
  intro hstrong
  have hs : padicValNat 2 (561 - 1) = 4 :=
    padicValNat_two_eq_of_eq 4 35 (by norm_num) ⟨17, by norm_num⟩
  have hd : (561 - 1) / 2 ^ padicValNat 2 (561 - 1) = 35 := by
    rw [hs]; norm_num
  have h3_dvd : 3 ∣ 561 := ⟨187, by norm_num⟩
  rcases hstrong.2.2.2 with hd1 | ⟨r, hr, hrd⟩
  · rw [hd] at hd1
    have hcast := congrArg (ZMod.castHom h3_dvd (ZMod 3)) hd1
    simp only [map_pow, map_natCast, map_one] at hcast
    exact absurd hcast (by decide)
  · rw [hd] at hrd
    rcases r with _ | r
    · have h17_dvd : 17 ∣ 561 := ⟨33, by norm_num⟩
      have hcast := congrArg (ZMod.castHom h17_dvd (ZMod 17)) hrd
      simp only [pow_zero, one_mul, map_pow, map_natCast, map_neg, map_one] at hcast
      exact absurd hcast (by decide)
    · have hcast := congrArg (ZMod.castHom h3_dvd (ZMod 3)) hrd
      simp only [map_pow, map_natCast, map_neg, map_one] at hcast
      rw [Nat.cast_ofNat] at hcast
      have h2_2 : (2 : ZMod 3) ^ 2 = 1 := by decide
      have h2_pow : (2 : ZMod 3) ^ (2 ^ (r + 1) * 35) = 1 := by
        rw [pow_succ', mul_assoc, pow_mul, h2_2, one_pow]
      rw [h2_pow] at hcast
      exact absurd hcast (by decide)

end PaperLib.Nat
