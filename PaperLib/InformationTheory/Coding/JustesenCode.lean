module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

@[expose] public section

namespace PaperLib.InformationTheory.Coding.JustesenCode

open Polynomial

/-!
# Explicit Irreducible Trinomials over F2 and Justesen Asymptotically Good Binary Codes

This module formalizes two classical results in finite-field algebra and algebraic coding theory:

1. **Explicit irreducible trinomials over `ZMod 2`**: Using the `3`-adic valuation
   `v_3(2 ^ (2 * 3 ^ ν) - 1) = ν + 1` and the GCD irreducibility criterion over finite fields,
   we prove that `X ^ (2 * 3 ^ ν) + X ^ (3 ^ ν) + 1` is irreducible over `ZMod 2` for every
   `ν : ℕ`.
2. **Explicit asymptotically good binary linear codes (Justesen's construction)**: Concatenating
   an outer Reed-Solomon code over `F_{2^m}` with the Wozencraft inner ensemble yields a binary
   linear code whose minimum distance is bounded via Hamming ball volumes. Instantiating with
   the explicit trinomial tower `m = 2 * 3 ^ ν` produces an explicit infinite family of binary
   linear codes with constant rate `≥ 1 / 6`, constant relative minimum distance `≥ 1 / 96`, and
   quadratic (`O(n^2)`) bit-level polynomial-time encoding.
-/

/-! ### Section 1: 3-adic Valuation and Elementary Divisibility -/

/-- For every `ν : ℕ`, `2 ^ (2 * 3 ^ ν) - 1` is `3 ^ (ν + 1)` times a natural number not
divisible by `3`. -/
private lemma exists_mul_three_pow_eq_two_pow_sub_one (ν : ℕ) :
    ∃ u : ℕ, ¬ (3 ∣ u) ∧ 2 ^ (2 * 3 ^ ν) - 1 = 3 ^ (ν + 1) * u := by
  induction ν with
  | zero =>
    exact ⟨1, by decide, by decide⟩
  | succ ν ih =>
    rcases ih with ⟨u, hu, hEq⟩
    refine ⟨u * (1 + 3 ^ (ν + 1) * u + 3 ^ (2 * ν + 1) * u ^ 2), ?_, ?_⟩
    · intro hdiv
      rcases Nat.prime_three.dvd_mul.mp hdiv with h1 | h2
      · exact hu h1
      · have h3 : 3 ∣ 3 ^ (ν + 1) * u + 3 ^ (2 * ν + 1) * u ^ 2 := by
          apply dvd_add
          · exact dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero ν)) u
          · exact dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero (2 * ν))) (u ^ 2)
        have h1 : 3 ∣ 1 := by
          rw [add_assoc] at h2
          exact (Nat.dvd_add_left h3).mp h2
        omega
    · have ha : 2 ^ (2 * 3 ^ ν) = 1 + 3 ^ (ν + 1) * u := by
        have hpos : 1 ≤ 2 ^ (2 * 3 ^ ν) := Nat.one_le_two_pow
        omega
      have hpow : 2 ^ (2 * 3 ^ (ν + 1)) = (2 ^ (2 * 3 ^ ν)) ^ 3 := by
        rw [← pow_mul]
        congr 1
        ring
      rw [hpow, ha]
      have hcalc : (1 + 3 ^ (ν + 1) * u) ^ 3 =
          1 + 3 ^ (ν + 1 + 1) * (u * (1 + 3 ^ (ν + 1) * u + 3 ^ (2 * ν + 1) * u ^ 2)) := by
        rw [two_mul]
        simp only [pow_succ, pow_add]
        ring
      rw [hcalc, Nat.add_sub_cancel_left]

/-- The `3`-adic valuation of `2 ^ (2 * 3 ^ ν) - 1` equals `ν + 1`. -/
theorem padicValNat_two_pow_two_mul_three_pow_sub_one (ν : ℕ) :
    padicValNat 3 (2 ^ (2 * 3 ^ ν) - 1) = ν + 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨u, hu3, heq⟩ := exists_mul_three_pow_eq_two_pow_sub_one ν
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hu3 (dvd_zero 3)
  rw [heq, Nat.padicValNat_def, Nat.multiplicity_mul (by positivity) hu0,
    multiplicity_eq_zero_of_not_dvd hu3, add_zero,
    multiplicity_pow_self (by decide) Nat.prime_three.not_isUnit]

/-- `3 ^ (ν + 1)` divides `2 ^ (2 * 3 ^ ν) - 1`. -/
lemma three_pow_dvd_two_pow_two_mul_three_pow_sub_one (ν : ℕ) :
    3 ^ (ν + 1) ∣ 2 ^ (2 * 3 ^ ν) - 1 := by
  rcases exists_mul_three_pow_eq_two_pow_sub_one ν with ⟨u, _, hu⟩
  exact ⟨u, hu⟩

/-- `3 ^ (ν + 2)` does not divide `2 ^ (2 * 3 ^ ν) - 1`. -/
private lemma not_three_pow_dvd_two_pow_two_mul_three_pow_sub_one (ν : ℕ) :
    ¬ (3 ^ (ν + 2) ∣ 2 ^ (2 * 3 ^ ν) - 1) := by
  rcases exists_mul_three_pow_eq_two_pow_sub_one ν with ⟨u, hu3, hu⟩
  rw [hu, show ν + 2 = (ν + 1) + 1 by omega, pow_succ]
  intro h
  exact hu3 ((mul_dvd_mul_iff_left (by positivity)).mp h)

/-- `3` does not divide `2 ^ (3 ^ ν) - 1`. -/
private lemma not_three_dvd_two_pow_three_pow_sub_one (ν : ℕ) :
    ¬ (3 ∣ 2 ^ (3 ^ ν) - 1) := by
  have hmod : ∀ n : ℕ, 2 ^ (3 ^ n) % 3 = 2 := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, pow_mul, Nat.pow_mod, ih]
  rw [Nat.dvd_iff_mod_eq_zero]
  have h1 : 2 ^ (3 ^ ν) = 3 * (2 ^ (3 ^ ν) / 3) + 2 := by
    have h2 := Nat.div_add_mod (2 ^ (3 ^ ν)) 3
    rw [hmod ν] at h2
    exact h2.symm
  rw [h1]
  omega

/-- `Nat.gcd (3 ^ (ν + 1)) (2 ^ (3 ^ ν) - 1) = 1`. -/
private lemma gcd_three_pow_two_pow_three_pow_sub_one (ν : ℕ) :
    Nat.gcd (3 ^ (ν + 1)) (2 ^ (3 ^ ν) - 1) = 1 := by
  have h : Nat.Coprime 3 (2 ^ (3 ^ ν) - 1) :=
    Nat.prime_three.coprime_iff_not_dvd.mpr (not_three_dvd_two_pow_three_pow_sub_one ν)
  exact h.pow_left (ν + 1)

/-- `Nat.gcd (3 ^ (ν + 2)) (2 ^ (2 * 3 ^ ν) - 1) = 3 ^ (ν + 1)`. -/
private lemma gcd_three_pow_two_pow_two_mul_three_pow_sub_one (ν : ℕ) :
    Nat.gcd (3 ^ (ν + 2)) (2 ^ (2 * 3 ^ ν) - 1) = 3 ^ (ν + 1) := by
  rcases exists_mul_three_pow_eq_two_pow_sub_one ν with ⟨u, hu3, hu⟩
  rw [hu, pow_succ, Nat.gcd_mul_left]
  have hcop : Nat.Coprime 3 u := Nat.prime_three.coprime_iff_not_dvd.mpr hu3
  rw [hcop.gcd_eq_one, mul_one]

/-- If `a ∣ b`, then `(q ^ a - 1) ∣ (q ^ b - 1)`. -/
lemma pow_sub_one_dvd_pow_sub_one {q a b : ℕ} (hab : a ∣ b) :
    (q ^ a - 1) ∣ (q ^ b - 1) := by
  rcases hab with ⟨k, rfl⟩
  rw [pow_mul]
  simpa using Nat.sub_dvd_pow_sub_pow (q ^ a) 1 k

/-- For `q ≥ 2`, `(q ^ a - 1) ∣ (q ^ b - 1)` implies `a ∣ b`. -/
lemma dvd_of_pow_sub_one_dvd_pow_sub_one {q a b : ℕ} (hq : 2 ≤ q)
    (h : (q ^ a - 1) ∣ (q ^ b - 1)) : a ∣ b := by
  by_cases ha : a = 0
  · subst ha
    simp only [pow_zero, Nat.sub_self, zero_dvd_iff] at h
    have hb : b = 0 := by
      by_contra hb0
      have h1 : 2 ≤ q ^ b := le_trans hq (Nat.le_self_pow hb0 q)
      omega
    simp [hb]
  · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha
    have hr_lt : b % a < a := Nat.mod_lt b ha_pos
    have hdiv : a * (b / a) + b % a = b := Nat.div_add_mod b a
    have h1 : 1 ≤ q ^ (a * (b / a)) := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ q ^ (b % a) := Nat.one_le_pow _ _ (by omega)
    have hdecomp : q ^ b - 1 = q ^ (b % a) * (q ^ (a * (b / a)) - 1) + (q ^ (b % a) - 1) := by
      have hmul : q ^ (b % a) * (q ^ (a * (b / a)) - 1) = q ^ b - q ^ (b % a) := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, add_comm, hdiv]
      rw [hmul]
      have hle : q ^ (b % a) ≤ q ^ b := Nat.pow_le_pow_right (by omega) (Nat.mod_le b a)
      omega
    have hdvd1 : q ^ a - 1 ∣ q ^ (b % a) * (q ^ (a * (b / a)) - 1) :=
      dvd_mul_of_dvd_right (pow_sub_one_dvd_pow_sub_one (dvd_mul_right a (b / a))) _
    have hdvd2 : q ^ a - 1 ∣ q ^ (b % a) - 1 := by
      rw [hdecomp] at h
      exact (Nat.dvd_add_right hdvd1).mp h
    have hlt : q ^ (b % a) - 1 < q ^ a - 1 := by
      have hpow : q ^ (b % a) < q ^ a := Nat.pow_lt_pow_right (by omega) hr_lt
      omega
    have hzero : q ^ (b % a) - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd2 hlt
    have hmod : b % a = 0 := by
      by_contra hne
      have hge : 2 ≤ q ^ (b % a) := le_trans hq (Nat.le_self_pow hne q)
      omega
    exact Nat.dvd_of_mod_eq_zero hmod

/-! ### Section 2: Polynomial Divisibility and GCD Irreducibility Criterion -/

/-- If `m ∣ n`, then `X ^ m - 1 ∣ X ^ n - 1` over any commutative ring. -/
lemma X_pow_sub_one_dvd_X_pow_sub_one {R : Type*} [CommRing R] {m n : ℕ} (h : m ∣ n) :
    (X ^ m - 1 : R[X]) ∣ (X ^ n - 1 : R[X]) := by
  rcases h with ⟨k, rfl⟩
  rw [pow_mul]
  simpa using sub_dvd_pow_sub_pow (X ^ m : R[X]) 1 k

/-- For `1 ≤ q` and `a ∣ b`, `X ^ (q ^ a) - X ∣ X ^ (q ^ b) - X`. -/
lemma X_pow_q_pow_sub_X_dvd {R : Type*} [CommRing R] {q a b : ℕ} (hq : 1 ≤ q) (hab : a ∣ b) :
    (X ^ (q ^ a) - X : R[X]) ∣ (X ^ (q ^ b) - X : R[X]) := by
  have hqa : 1 ≤ q ^ a := Nat.one_le_pow a q hq
  have hqb : 1 ≤ q ^ b := Nat.one_le_pow b q hq
  have h1 : (X ^ (q ^ a) - X : R[X]) = X * (X ^ (q ^ a - 1) - 1) := by
    rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hqa]
  have h2 : (X ^ (q ^ b) - X : R[X]) = X * (X ^ (q ^ b - 1) - 1) := by
    rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hqb]
  rw [h1, h2]
  exact mul_dvd_mul_left X (X_pow_sub_one_dvd_X_pow_sub_one (pow_sub_one_dvd_pow_sub_one hab))

/-- Any common divisor of `X ^ m - 1` and `X ^ n - 1` divides `X ^ (Nat.gcd m n) - 1`. -/
lemma dvd_X_pow_gcd_sub_one {R : Type*} [CommRing R] {g : R[X]} {m n : ℕ}
    (hm : g ∣ X ^ m - 1) (hn : g ∣ X ^ n - 1) :
    g ∣ X ^ (Nat.gcd m n) - 1 := by
  suffices h : ∀ k m n : ℕ, m + n = k → g ∣ X ^ m - 1 → g ∣ X ^ n - 1 →
      g ∣ X ^ (Nat.gcd m n) - 1 from h (m + n) m n rfl hm hn
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m n hmn hm hn
    rcases m.eq_zero_or_pos with rfl | hm_pos
    · simpa using hn
    rcases n.eq_zero_or_pos with rfl | hn_pos
    · simpa using hm
    rcases le_total m n with hle | hle
    · have hsub : g ∣ X ^ (n - m) - 1 := by
        have hid : (X ^ n - 1 : R[X]) = X ^ (n - m) * (X ^ m - 1) + (X ^ (n - m) - 1) := by
          have : (X ^ (n - m) : R[X]) * X ^ m = X ^ n := by
            rw [← pow_add, Nat.sub_add_cancel hle]
          linear_combination -this
        have h1 : g ∣ X ^ (n - m) * (X ^ m - 1) := dvd_mul_of_dvd_right hm _
        rw [hid] at hn
        exact (dvd_add_right h1).mp hn
      have hgcd : Nat.gcd m n = Nat.gcd m (n - m) := by
        apply Nat.dvd_antisymm <;> rw [Nat.dvd_gcd_iff]
        · exact ⟨Nat.gcd_dvd_left m n, Nat.dvd_sub (Nat.gcd_dvd_right m n) (Nat.gcd_dvd_left m n)⟩
        · refine ⟨Nat.gcd_dvd_left m (n - m), ?_⟩
          have hd := Nat.dvd_add (Nat.gcd_dvd_right m (n - m)) (Nat.gcd_dvd_left m (n - m))
          rwa [Nat.sub_add_cancel hle] at hd
      rw [hgcd]
      exact ih (m + (n - m)) (by omega) m (n - m) rfl hm hsub
    · have hsub : g ∣ X ^ (m - n) - 1 := by
        have hid : (X ^ m - 1 : R[X]) = X ^ (m - n) * (X ^ n - 1) + (X ^ (m - n) - 1) := by
          have : (X ^ (m - n) : R[X]) * X ^ n = X ^ m := by
            rw [← pow_add, Nat.sub_add_cancel hle]
          linear_combination -this
        have h1 : g ∣ X ^ (m - n) * (X ^ n - 1) := dvd_mul_of_dvd_right hn _
        rw [hid] at hm
        exact (dvd_add_right h1).mp hm
      have hgcd : Nat.gcd m n = Nat.gcd (m - n) n := by
        apply Nat.dvd_antisymm <;> rw [Nat.dvd_gcd_iff]
        · exact ⟨Nat.dvd_sub (Nat.gcd_dvd_left m n) (Nat.gcd_dvd_right m n), Nat.gcd_dvd_right m n⟩
        · refine ⟨?_, Nat.gcd_dvd_right (m - n) n⟩
          have hd := Nat.dvd_add (Nat.gcd_dvd_left (m - n) n) (Nat.gcd_dvd_right (m - n) n)
          rwa [Nat.sub_add_cancel hle] at hd
      rw [hgcd]
      exact ih ((m - n) + n) (by omega) (m - n) n rfl hsub hn

/-- Over a field, two polynomials whose only common divisors are units are coprime. -/
lemma isCoprime_of_dvd_isUnit {F : Type*} [Field F] (a b : F[X])
    (h : ∀ g : F[X], g ∣ a → g ∣ b → IsUnit g) : IsCoprime a b := by
  classical
  have hu : IsUnit (EuclideanDomain.gcd a b) :=
    h _ (EuclideanDomain.gcd_dvd_left a b) (EuclideanDomain.gcd_dvd_right a b)
  rcases hu with ⟨u, hu⟩
  refine ⟨↑u⁻¹ * EuclideanDomain.gcdA a b, ↑u⁻¹ * EuclideanDomain.gcdB a b, ?_⟩
  have hab := EuclideanDomain.gcd_eq_gcd_ab a b
  rw [← hu] at hab
  calc
    (↑u⁻¹ * EuclideanDomain.gcdA a b) * a + (↑u⁻¹ * EuclideanDomain.gcdB a b) * b
        = ↑u⁻¹ * (a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b) := by ring
    _ = ↑u⁻¹ * ↑u := by rw [← hab]
    _ = 1 := by simp

/-- Every irreducible polynomial `g` over a finite field `F` divides
`X ^ (Fintype.card F ^ g.natDegree) - X`. -/
lemma irreducible_dvd_X_pow_card_pow_sub_X {F : Type*} [Field F] [Fintype F]
    (g : F[X]) (hg : Irreducible g) :
    g ∣ X ^ (Fintype.card F ^ g.natDegree) - X := by
  have : Fact (Irreducible g) := ⟨hg⟩
  let pb := AdjoinRoot.powerBasis hg.ne_zero
  let : Fintype (AdjoinRoot g) :=
    Fintype.ofEquiv (Fin pb.dim → F) pb.basis.equivFun.symm.toEquiv
  have hcard : Fintype.card (AdjoinRoot g) = Fintype.card F ^ g.natDegree := by
    rw [Fintype.card_congr pb.basis.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin]
    rfl
  have hroot : (AdjoinRoot.root g) ^ (Fintype.card F ^ g.natDegree) = AdjoinRoot.root g := by
    rw [← hcard]
    exact FiniteField.pow_card (AdjoinRoot.root g)
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  change AdjoinRoot.mk g (X ^ (Fintype.card F ^ g.natDegree) - X) = 0
  rw [map_sub, map_pow, AdjoinRoot.mk_X, hroot, sub_self]

/-- If an irreducible polynomial `g` over a finite field `F` divides `X ^ (|F| ^ d) - X`,
then `g.natDegree ∣ d`. -/
lemma natDegree_dvd_of_irreducible_dvd_X_pow_sub_X {F : Type*} [Field F] [Fintype F]
    (g : F[X]) (d : ℕ) (hg : Irreducible g)
    (hdvd : g ∣ X ^ (Fintype.card F ^ d) - X) :
    g.natDegree ∣ d := by
  have : Fact (Irreducible g) := ⟨hg⟩
  let q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨p, hp⟩ := CharP.exists F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have : CharP (AdjoinRoot g) p :=
    charP_of_injective_algebraMap (algebraMap F (AdjoinRoot g)).injective p
  obtain ⟨n, _, hn⟩ := FiniteField.card F p
  have hqd : q ^ d = p ^ ((n : ℕ) * d) := by
    change Fintype.card F ^ d = p ^ ((n : ℕ) * d)
    rw [hn, ← pow_mul]
  have hC : ∀ (k : ℕ) (c : F), c ^ (q ^ k) = c := by
    intro k c
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_mul, ih, FiniteField.pow_card]
  have hroot : (AdjoinRoot.root g) ^ (q ^ d) = AdjoinRoot.root g := by
    rcases hdvd with ⟨k, hk⟩
    have h0 : AdjoinRoot.mk g (X ^ (q ^ d) - X) = 0 := by
      rw [hk, map_mul, AdjoinRoot.mk_self, zero_mul]
    rw [map_sub, map_pow, AdjoinRoot.mk_X] at h0
    exact sub_eq_zero.mp h0
  have hpow : ∀ x : AdjoinRoot g, x ^ (q ^ d) = x := by
    intro x
    induction x using AdjoinRoot.induction_on with
    | _ f =>
      induction f using Polynomial.induction_on with
      | C a =>
        rw [← map_pow, ← map_pow, hC d a]
      | add p₁ p₂ ih₁ ih₂ =>
        rw [map_add, hqd, add_pow_char_pow, ← hqd, ih₁, ih₂]
      | monomial m a ih =>
        rw [pow_succ, ← mul_assoc, map_mul, AdjoinRoot.mk_X, mul_pow, ih, hroot]
  let pb := AdjoinRoot.powerBasis hg.ne_zero
  let : Fintype (AdjoinRoot g) := Fintype.ofEquiv _ pb.basis.equivFun.symm.toEquiv
  let := Classical.decEq (AdjoinRoot g)
  have hcard : Fintype.card (AdjoinRoot g) = q ^ g.natDegree := by
    rw [Fintype.card_congr pb.basis.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin,
      AdjoinRoot.powerBasis_dim]
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (AdjoinRoot g)ˣ)
  have hord : orderOf u = q ^ g.natDegree - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card,
      Fintype.card_units, hcard]
  have hu_pow : u ^ (q ^ d - 1) = 1 := by
    ext
    simp only [Units.val_pow_eq_pow_val, Units.val_one]
    have h1 : 1 ≤ q ^ d := Nat.one_le_pow d q (by omega)
    have h2 : (u : AdjoinRoot g) ^ (q ^ d - 1) * (u : AdjoinRoot g) = 1 * (u : AdjoinRoot g) := by
      rw [← pow_succ, Nat.sub_add_cancel h1, one_mul, hpow]
    exact mul_right_cancel₀ u.ne_zero h2
  have hdiv : q ^ g.natDegree - 1 ∣ q ^ d - 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hu_pow
  exact dvd_of_pow_sub_one_dvd_pow_sub_one hq hdiv

/-- **GCD irreducibility criterion over finite fields (Rabin's test)**:
A polynomial `f` of degree `d ≥ 1` over a finite field `F` of cardinality `q` is irreducible if
`f ∣ X ^ (q ^ d) - X` and `f` is coprime to `X ^ (q ^ (d / p)) - X` for every prime `p ∣ d`. -/
theorem irreducible_of_gcd_criterion {F : Type*} [Field F] [Fintype F]
    (f : F[X]) (hdeg : 1 ≤ f.natDegree)
    (hdvd : f ∣ X ^ (Fintype.card F ^ f.natDegree) - X)
    (hgcd : ∀ p : ℕ, p.Prime → p ∣ f.natDegree →
      IsCoprime f (X ^ (Fintype.card F ^ (f.natDegree / p)) - X)) :
    Irreducible f := by
  have hf0 : f ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg
    omega
  have hnu : ¬ IsUnit f := by
    intro h
    rcases Polynomial.isUnit_iff.mp h with ⟨r, _, rfl⟩
    simp at hdeg
  rcases WfDvdMonoid.exists_irreducible_factor hnu hf0 with ⟨g, hg, hgf⟩
  have hgdvd : g.natDegree ∣ f.natDegree :=
    natDegree_dvd_of_irreducible_dvd_X_pow_sub_X g f.natDegree hg (hgf.trans hdvd)
  have hgle : g.natDegree ≤ f.natDegree := Nat.le_of_dvd (by omega) hgdvd
  have hgeq : g.natDegree = f.natDegree := by
    by_contra hne
    have hlt : g.natDegree < f.natDegree := lt_of_le_of_ne hgle hne
    set k := f.natDegree / g.natDegree
    have hgk : g.natDegree * k = f.natDegree := Nat.mul_div_cancel' hgdvd
    have hk1 : 1 < k := by
      by_contra hk
      have hk_le : k ≤ 1 := by omega
      interval_cases k
      · simp at hgk; omega
      · simp at hgk; omega
    set p := k.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpk : p ∣ k := Nat.minFac_dvd k
    rcases hpk with ⟨m, hm⟩
    have hpf : p ∣ f.natDegree := ⟨g.natDegree * m, by rw [← hgk, hm]; ring⟩
    have hfp : f.natDegree / p = g.natDegree * m := by
      have : f.natDegree = p * (g.natDegree * m) := by rw [← hgk, hm]; ring
      rw [this, Nat.mul_div_cancel_left _ hp.pos]
    have hg_div_fp : g.natDegree ∣ f.natDegree / p := ⟨m, hfp⟩
    have hgx : g ∣ X ^ (Fintype.card F ^ (f.natDegree / p)) - X :=
      (irreducible_dvd_X_pow_card_pow_sub_X g hg).trans
        (X_pow_q_pow_sub_X_dvd Fintype.card_pos hg_div_fp)
    rcases hgcd p hp hpf with ⟨a, b, hab⟩
    have hg_unit : IsUnit g :=
      isUnit_of_dvd_one <| by
        rw [← hab]
        exact dvd_add (dvd_mul_of_dvd_right hgf a) (dvd_mul_of_dvd_right hgx b)
    exact hg.1 hg_unit
  rcases hgf with ⟨h, rfl⟩
  have hg0 : g ≠ 0 := left_ne_zero_of_mul hf0
  have hh0 : h ≠ 0 := right_ne_zero_of_mul hf0
  have hhdeg : h.natDegree = 0 := by
    rw [Polynomial.natDegree_mul hg0 hh0] at hgeq
    omega
  have hhC : h = C (h.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hhdeg
  have hc0 : h.coeff 0 ≠ 0 := by
    intro hc
    apply hh0
    rw [hhC, hc, map_zero]
  have hunit : IsUnit h := by
    rw [hhC]
    exact Polynomial.isUnit_C.mpr hc0.isUnit
  rcases hunit with ⟨u, rfl⟩
  refine ⟨?_, ?_⟩
  · intro hgu
    exact hg.1 (isUnit_of_mul_isUnit_left hgu)
  · intro a b hab
    have hgab : g = a * (b * ↑u⁻¹) := by
      calc g = g * ↑u * ↑u⁻¹ := by simp
        _ = a * b * ↑u⁻¹ := by rw [hab]
        _ = a * (b * ↑u⁻¹) := by rw [mul_assoc]
    rcases hg.2 hgab with ha | hb
    · exact Or.inl ha
    · exact Or.inr (isUnit_of_mul_isUnit_left hb)

/-! ### Section 3: Explicit Irreducible Trinomials over F2 -/

/-- The explicit trinomial `X ^ (2 * 3 ^ ν) + X ^ (3 ^ ν) + 1` over `ZMod 2`. -/
noncomputable def justesenTrinomial (ν : ℕ) : (ZMod 2)[X] :=
  X ^ (2 * 3 ^ ν) + X ^ (3 ^ ν) + 1

/-- The degree of `justesenTrinomial ν` is `2 * 3 ^ ν`. -/
lemma justesenTrinomial_natDegree (ν : ℕ) :
    (justesenTrinomial ν).natDegree = 2 * 3 ^ ν := by
  unfold justesenTrinomial
  have hpos : 0 < 3 ^ ν := by positivity
  have h1 : (X ^ (2 * 3 ^ ν) + X ^ (3 ^ ν) : (ZMod 2)[X]).natDegree = 2 * 3 ^ ν := by
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow (2 * 3 ^ ν)
    · rw [natDegree_X_pow, natDegree_X_pow]
      omega
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · exact h1
  · rw [natDegree_one, h1]
    omega

/-- `justesenTrinomial ν` is monic. -/
lemma justesenTrinomial_monic (ν : ℕ) :
    (justesenTrinomial ν).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, justesenTrinomial_natDegree, justesenTrinomial]
  have hpos : 0 < 3 ^ ν := by positivity
  have h1 : 2 * 3 ^ ν ≠ 3 ^ ν := by omega
  have h2 : 2 * 3 ^ ν ≠ 0 := by omega
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, h1, h2]

/-- `justesenTrinomial ν` divides `X ^ (3 ^ (ν + 1)) - 1` in `(ZMod 2)[X]`. -/
lemma justesenTrinomial_dvd_X_pow_sub_one (ν : ℕ) :
    justesenTrinomial ν ∣ X ^ (3 ^ (ν + 1)) - 1 := by
  refine ⟨X ^ (3 ^ ν) - 1, ?_⟩
  unfold justesenTrinomial
  rw [pow_succ, pow_mul, mul_comm 2 (3 ^ ν), pow_mul]
  ring

/-- `justesenTrinomial ν` is coprime to `X`. -/
private lemma justesenTrinomial_isCoprime_X (ν : ℕ) :
    IsCoprime (justesenTrinomial ν) X := by
  have h1 : 1 ≤ 3 ^ ν := Nat.one_le_pow ν 3 (by decide)
  have h2 : 1 ≤ 2 * 3 ^ ν := by omega
  refine ⟨1, -(X ^ (2 * 3 ^ ν - 1) + X ^ (3 ^ ν - 1)), ?_⟩
  unfold justesenTrinomial
  rw [one_mul, neg_mul, add_mul, ← pow_succ, ← pow_succ,
    Nat.sub_add_cancel h2, Nat.sub_add_cancel h1]
  ring

/-- `justesenTrinomial ν` is coprime to `X ^ (3 ^ ν) - 1`. -/
private lemma justesenTrinomial_isCoprime_X_pow_three_pow_sub_one (ν : ℕ) :
    IsCoprime (justesenTrinomial ν) (X ^ (3 ^ ν) - 1) := by
  refine ⟨1, X ^ (3 ^ ν), ?_⟩
  unfold justesenTrinomial
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    have h : C (2 : ZMod 2) = C 0 := congrArg C (by decide)
    rw [map_ofNat, map_zero] at h
    exact h
  rw [two_mul, pow_add]
  trans (2 : (ZMod 2)[X]) * (X ^ (3 ^ ν) * X ^ (3 ^ ν)) + 1
  · ring
  · rw [h2, zero_mul, zero_add]

/-- `justesenTrinomial ν` is coprime to `X - 1`. -/
private lemma justesenTrinomial_isCoprime_X_sub_one (ν : ℕ) :
    IsCoprime (justesenTrinomial ν) (X - 1) := by
  rcases justesenTrinomial_isCoprime_X_pow_three_pow_sub_one ν with ⟨a, b, hab⟩
  have hdvd : (X - 1 : (ZMod 2)[X]) ∣ X ^ (3 ^ ν) - 1 := by
    simpa using X_pow_sub_one_dvd_X_pow_sub_one (R := ZMod 2) (one_dvd (3 ^ ν))
  rcases hdvd with ⟨c, hc⟩
  refine ⟨a, b * c, ?_⟩
  calc a * justesenTrinomial ν + b * c * (X - 1)
      = a * justesenTrinomial ν + b * ((X - 1) * c) := by ring
    _ = a * justesenTrinomial ν + b * (X ^ (3 ^ ν) - 1) := by rw [← hc]
    _ = 1 := hab

/-- For every `ν : ℕ`, the trinomial `X ^ (2 * 3 ^ ν) + X ^ (3 ^ ν) + 1` is irreducible
over `ZMod 2`. -/
theorem irreducible_justesenTrinomial (ν : ℕ) :
    Irreducible (justesenTrinomial ν) := by
  have hX : ∀ n : ℕ, 1 ≤ n → (X ^ n - X : (ZMod 2)[X]) = X * (X ^ (n - 1) - 1) := by
    intro n hn
    have h1 : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    conv_lhs => rw [h1, pow_succ']
    ring
  refine irreducible_of_gcd_criterion (justesenTrinomial ν) ?_ ?_ ?_
  · rw [justesenTrinomial_natDegree]
    have h3 : 1 ≤ 3 ^ ν := Nat.one_le_pow _ _ (by omega)
    omega
  · rw [justesenTrinomial_natDegree, ZMod.card, hX _ (Nat.one_le_pow _ _ (by omega))]
    exact dvd_mul_of_dvd_right
      (dvd_trans (justesenTrinomial_dvd_X_pow_sub_one ν)
        (X_pow_sub_one_dvd_X_pow_sub_one (three_pow_dvd_two_pow_two_mul_three_pow_sub_one ν)))
      X
  · intro p hp hpdvd
    rw [justesenTrinomial_natDegree] at hpdvd ⊢
    rw [ZMod.card]
    rcases hp.dvd_mul.mp hpdvd with h2 | h3
    · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      subst hp2
      rw [Nat.mul_div_cancel_left _ (by omega), hX _ (Nat.one_le_pow _ _ (by omega))]
      refine (justesenTrinomial_isCoprime_X ν).mul_right ?_
      refine isCoprime_of_dvd_isUnit _ _ fun g hg1 hg2 => ?_
      have hg_gcd : g ∣ X ^ (Nat.gcd (3 ^ (ν + 1)) (2 ^ (3 ^ ν) - 1)) - 1 :=
        dvd_X_pow_gcd_sub_one (dvd_trans hg1 (justesenTrinomial_dvd_X_pow_sub_one ν)) hg2
      rw [gcd_three_pow_two_pow_three_pow_sub_one ν, pow_one] at hg_gcd
      rcases justesenTrinomial_isCoprime_X_sub_one ν with ⟨u, v, huv⟩
      exact isUnit_of_dvd_one
        (huv ▸ dvd_add (dvd_mul_of_dvd_right hg1 u) (dvd_mul_of_dvd_right hg_gcd v))
    · rcases ν with _ | k
      · simp only [pow_zero, Nat.dvd_one] at h3
        exact absurd h3 hp.ne_one
      · have hp3 : p = 3 :=
          (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)
        subst hp3
        have hdiv : 2 * 3 ^ (k + 1) / 3 = 2 * 3 ^ k := by
          rw [pow_succ, ← mul_assoc, Nat.mul_div_cancel _ (by omega)]
        rw [hdiv, hX _ (Nat.one_le_pow _ _ (by omega))]
        refine (justesenTrinomial_isCoprime_X (k + 1)).mul_right ?_
        refine isCoprime_of_dvd_isUnit _ _ fun g hg1 hg2 => ?_
        have hg_gcd : g ∣ X ^ (Nat.gcd (3 ^ (k + 2)) (2 ^ (2 * 3 ^ k) - 1)) - 1 :=
          dvd_X_pow_gcd_sub_one (dvd_trans hg1 (justesenTrinomial_dvd_X_pow_sub_one (k + 1))) hg2
        rw [gcd_three_pow_two_pow_two_mul_three_pow_sub_one k] at hg_gcd
        rcases justesenTrinomial_isCoprime_X_pow_three_pow_sub_one (k + 1) with ⟨u, v, huv⟩
        exact isUnit_of_dvd_one
          (huv ▸ dvd_add (dvd_mul_of_dvd_right hg1 u) (dvd_mul_of_dvd_right hg_gcd v))

/-! ### Section 4: Binary Hamming Ball Volume Bounds -/

/-- The volume of the binary Hamming ball of radius `t` in dimension `n`,
given by `∑ j ∈ Finset.range (t + 1), Nat.choose n j`. -/
def hammingBallVolume (n t : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (t + 1), Nat.choose n j

/-- The number of binary vectors of length `|ι|` with Hamming weight at most `t`
equals `hammingBallVolume (Fintype.card ι) t`. -/
lemma card_hammingNorm_le (ι : Type*) [Fintype ι] [DecidableEq ι] (t : ℕ) :
    (Finset.univ.filter (fun w : ι → ZMod 2 => hammingNorm w ≤ t)).card =
      hammingBallVolume (Fintype.card ι) t := by
  have hbij :
      (Finset.univ.filter (fun w : ι → ZMod 2 => hammingNorm w ≤ t)).card =
        ((Finset.range (t + 1)).biUnion
          (fun j => (Finset.univ : Finset ι).powersetCard j)).card := by
    refine Finset.card_bij (fun w _ => Finset.univ.filter (fun k => w k ≠ 0)) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine Finset.mem_biUnion.mpr ⟨hammingNorm w, Finset.mem_range.mpr (Nat.lt_succ_of_le hw), ?_⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩
    · intro w₁ _ w₂ _ heq
      have haux : ∀ a b : ZMod 2, (a ≠ 0 ↔ b ≠ 0) → a = b := by decide
      funext k
      have hk := Finset.ext_iff.mp heq k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact haux (w₁ k) (w₂ k) hk
    · intro s hs
      rcases Finset.mem_biUnion.mp hs with ⟨j, hj, hjs⟩
      rw [Finset.mem_range] at hj
      rw [Finset.mem_powersetCard] at hjs
      refine ⟨fun k => if k ∈ s then (1 : ZMod 2) else 0, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hsupp : Finset.univ.filter (fun k => (if k ∈ s then (1 : ZMod 2) else 0) ≠ 0) = s := by
          ext k
          by_cases hk : k ∈ s <;> simp [hk]
        rw [hammingNorm, hsupp, hjs.2]
        omega
      · ext k
        by_cases hk : k ∈ s <;> simp [hk]
  rw [hbij, Finset.card_biUnion]
  · simp only [Finset.card_powersetCard, Finset.card_univ, hammingBallVolume]
  · intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun s hs₁ hs₂ => ?_
    rw [Finset.mem_powersetCard] at hs₁ hs₂
    exact hne (hs₁.2.symm.trans hs₂.2)

/-- Elementary exponential upper bound on the binary Hamming ball volume:
for `0 < x ≤ 1`, `hammingBallVolume n t ≤ (1 + x) ^ n / x ^ t`. -/
lemma hammingBallVolume_le_pow_div (n t : ℕ) (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (hammingBallVolume n t : ℝ) ≤ (1 + x) ^ n / x ^ t := by
  rw [le_div_iff₀ (pow_pos hx0 t)]
  unfold hammingBallVolume
  rw [Nat.cast_sum, Finset.sum_mul]
  calc
    ∑ j ∈ Finset.range (t + 1), (Nat.choose n j : ℝ) * x ^ t
        ≤ ∑ j ∈ Finset.range (t + 1), (Nat.choose n j : ℝ) * x ^ j := by
          apply Finset.sum_le_sum
          intro j hj
          have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx0.le hx1 hjt) (Nat.cast_nonneg _)
    _ ≤ ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * x ^ j := by
          by_cases htn : t ≤ n
          · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
              (fun _ _ _ => by positivity)
          · refine le_of_eq (Finset.sum_subset (Finset.range_mono (by omega)) ?_).symm
            intro j _ hj
            simp only [Finset.mem_range, not_lt] at hj
            rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    _ = (1 + x) ^ n := by
          rw [add_comm (1 : ℝ) x, add_pow]
          apply Finset.sum_congr rfl
          intro j _
          simp only [one_pow, mul_one]
          ring

/-- For every `m : ℕ`, `hammingBallVolume (2 * m) (m / 8) ≤ (7 / 4) ^ m`. -/
private lemma hammingBallVolume_two_mul_le_seven_fourths_pow (m : ℕ) :
    (hammingBallVolume (2 * m) (m / 8) : ℝ) ≤ (7 / 4 : ℝ) ^ m := by
  have h1 := hammingBallVolume_le_pow_div (2 * m) (m / 8) (1 / 8) (by norm_num) (by norm_num)
  refine h1.trans ?_
  have hpow : ((1 + 1 / 8 : ℝ) ^ (2 * m) / (1 / 8 : ℝ) ^ (m / 8)) ^ 8 ≤ ((7 / 4 : ℝ) ^ m) ^ 8 := by
    have hdiv : (1 + 1 / 8 : ℝ) ^ (2 * m) / (1 / 8 : ℝ) ^ (m / 8) =
        (9 / 8 : ℝ) ^ (2 * m) * (8 : ℝ) ^ (m / 8) := by
      rw [div_eq_mul_inv, ← inv_pow]
      norm_num
    rw [hdiv, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    have hle : (8 : ℝ) ^ (m / 8 * 8) ≤ (8 : ℝ) ^ m :=
      pow_le_pow_right₀ (by norm_num) (Nat.div_mul_le_self m 8)
    have hmul : 2 * m * 8 = 16 * m := by ring
    calc
      (9 / 8 : ℝ) ^ (2 * m * 8) * (8 : ℝ) ^ (m / 8 * 8)
          ≤ (9 / 8 : ℝ) ^ (2 * m * 8) * (8 : ℝ) ^ m := by gcongr
      _ = ((9 / 8 : ℝ) ^ 16 * 8) ^ m := by
          rw [hmul, pow_mul, ← mul_pow]
      _ ≤ ((7 / 4 : ℝ) ^ 8) ^ m := by
          gcongr
          norm_num
      _ = (7 / 4 : ℝ) ^ (m * 8) := by
          rw [← pow_mul, mul_comm]
  exact le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) (by positivity) hpow

/-- For `m ≥ 18`, `(7 / 4) ^ m ≤ (2 ^ m - 1) / 4`. -/
private lemma seven_fourths_pow_le_quarter_two_pow_sub_one (m : ℕ) (hm : 18 ≤ m) :
    (7 / 4 : ℝ) ^ m ≤ ((2 ^ m - 1 : ℕ) : ℝ) / 4 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    have hpow' : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by norm_num)
    rw [Nat.cast_sub hpow] at ih
    rw [Nat.cast_sub hpow']
    push_cast at ih ⊢
    rw [pow_succ, pow_succ]
    have hnn : (0 : ℝ) ≤ (7 / 4 : ℝ) ^ k := by positivity
    linarith

/-! ### Section 5: Reed-Solomon Outer Code and Wozencraft Concatenation -/

/-- Reed-Solomon evaluation of a degree-`< K` polynomial with coefficients `msg : Fin K → E`
at a nonzero evaluation point `α : Eˣ`. -/
def rsEval {E : Type*} [Field E] (K : ℕ) (msg : Fin K → E) (α : Eˣ) : E :=
  ∑ j : Fin K, msg j * (α : E) ^ (j : ℕ)

/-- The Reed-Solomon encoder as an `E`-linear map `(Fin K → E) →ₗ[E] (Eˣ → E)`. -/
def rsEncode {E : Type*} [Field E] (K : ℕ) : (Fin K → E) →ₗ[E] (Eˣ → E) where
  toFun msg α := rsEval K msg α
  map_add' msg₁ msg₂ := by
    ext α
    simp [rsEval, add_mul, Finset.sum_add_distrib]
  map_smul' c msg := by
    ext α
    simp [rsEval, Finset.mul_sum, mul_assoc]

/-- Minimum distance of the Reed-Solomon code over `Eˣ`: any nonzero message of length `K ≤ |Eˣ|`
evaluates to a nonzero value on at least `|Eˣ| - K + 1` points of `Eˣ`. -/
lemma rsEval_weight_ge {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (K : ℕ) (hK : K ≤ Fintype.card Eˣ) (msg : Fin K → E) (hmsg : msg ≠ 0) :
    Fintype.card Eˣ - K + 1 ≤
      (Finset.univ.filter (fun α : Eˣ => rsEval K msg α ≠ 0)).card := by
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin K, msg j ≠ 0 := Function.ne_iff.mp hmsg
  have hKpos : 1 ≤ K := by
    have := j₀.isLt
    omega
  let P : E[X] := ∑ j : Fin K, C (msg j) * X ^ (j : ℕ)
  have coeff_sum : ∀ (s : Finset (Fin K)) (n : ℕ),
      (∑ j ∈ s, C (msg j) * X ^ (j : ℕ)).coeff n =
        ∑ j ∈ s, (C (msg j) * X ^ (j : ℕ)).coeff n := by
    intro s n
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha]
  have hcoeff_j₀ : P.coeff (j₀ : ℕ) = msg j₀ := by
    rw [show P.coeff (j₀ : ℕ) = ∑ j : Fin K, (C (msg j) * X ^ (j : ℕ)).coeff (j₀ : ℕ) from
      coeff_sum Finset.univ (j₀ : ℕ), Finset.sum_eq_single j₀]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro j _ hj
      have hne : (j₀ : ℕ) ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
    · intro h
      exact absurd (Finset.mem_univ j₀) h
  have hP : P ≠ 0 := by
    intro h
    rw [h, Polynomial.coeff_zero] at hcoeff_j₀
    exact hj₀ hcoeff_j₀.symm
  have hdeg : P.natDegree ≤ K - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [show P.coeff n = ∑ j : Fin K, (C (msg j) * X ^ (j : ℕ)).coeff n from
      coeff_sum Finset.univ n]
    apply Finset.sum_eq_zero
    intro j _
    have hjlt := j.isLt
    have hne : n ≠ (j : ℕ) := by omega
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
  have heval : ∀ α : Eˣ, P.eval (α : E) = rsEval K msg α := by
    intro α
    change (∑ j ∈ Finset.univ, C (msg j) * X ^ (j : ℕ)).eval (α : E) =
      ∑ j ∈ Finset.univ, msg j * (α : E) ^ (j : ℕ)
    generalize (Finset.univ : Finset (Fin K)) = s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  let S : Finset Eˣ := Finset.univ.filter (fun α : Eˣ => rsEval K msg α = 0)
  have hS_card : S.card ≤ K - 1 := by
    calc S.card
        = (S.image (fun α : Eˣ => (α : E))).card := by
          rw [Finset.card_image_of_injective _ Units.val_injective]
      _ ≤ P.roots.toFinset.card := by
          apply Finset.card_le_card
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨α, hα, rfl⟩
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def, heval]
          exact (Finset.mem_filter.mp hα).2
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ K - 1 := hdeg
  have hsum : (Finset.univ.filter (fun α : Eˣ => rsEval K msg α ≠ 0)).card + S.card =
      Fintype.card Eˣ := by
    rw [← Finset.card_union_of_disjoint]
    · convert Finset.card_univ
      ext α
      simp [S]
      tauto
    · rw [Finset.disjoint_filter]
      intro α _ hne heq
      exact hne heq
  omega

/-- The Wozencraft inner encoder at parameter `α : Eˣ`, mapping `y : E` to `(φ y, φ (α * y))`
in `Fin m ⊕ Fin m → ZMod 2`. -/
def wozencraftEncode {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    (φ : E ≃ₗ[ZMod 2] (Fin m → ZMod 2)) (α : Eˣ) (y : E) :
    Fin m ⊕ Fin m → ZMod 2 :=
  Sum.elim (φ y) (φ ((α : E) * y))

/-- Key uniqueness property of the Wozencraft ensemble: on nonzero inputs `y ≠ 0`,
the pair `(α, y)` is uniquely determined by `wozencraftEncode φ α y`. -/
lemma wozencraftEncode_inj_on_nonzero {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    (φ : E ≃ₗ[ZMod 2] (Fin m → ZMod 2)) (α₁ α₂ : Eˣ) (y₁ y₂ : E)
    (hy₁ : y₁ ≠ 0) (heq : wozencraftEncode φ α₁ y₁ = wozencraftEncode φ α₂ y₂) :
    α₁ = α₂ ∧ y₁ = y₂ := by
  have h1 : φ y₁ = φ y₂ := by
    ext i
    exact congrFun heq (Sum.inl i)
  have hy : y₁ = y₂ := φ.injective h1
  have h2 : φ ((α₁ : E) * y₁) = φ ((α₂ : E) * y₂) := by
    ext i
    exact congrFun heq (Sum.inr i)
  have hmul : (α₁ : E) * y₁ = (α₂ : E) * y₂ := φ.injective h2
  rw [← hy] at hmul
  exact ⟨Units.ext (mul_right_cancel₀ hy₁ hmul), hy⟩

/-- The Justesen binary encoder concatenating the Reed-Solomon outer code over `Eˣ`
with the Wozencraft inner ensemble via the `ZMod 2`-basis equivalence `φ`. -/
def justesenEncode {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    (φ : E ≃ₗ[ZMod 2] (Fin m → ZMod 2)) (K : ℕ) :
    (Fin K → E) →ₗ[ZMod 2] (Eˣ × (Fin m ⊕ Fin m) → ZMod 2) where
  toFun msg p := wozencraftEncode φ p.1 (rsEval K msg p.1) p.2
  map_add' msg₁ msg₂ := by
    ext ⟨α, s⟩
    cases s with
    | inl i =>
      simp [wozencraftEncode, rsEval, add_mul, Finset.sum_add_distrib]
    | inr i =>
      simp [wozencraftEncode, rsEval, add_mul, mul_add, Finset.sum_add_distrib]
  map_smul' c msg := by
    have hrs : ∀ α : Eˣ, rsEval K (c • msg) α = c • rsEval K msg α := fun α => by
      simp [rsEval, Finset.smul_sum]
    ext ⟨α, s⟩
    cases s with
    | inl i => simp [wozencraftEncode, hrs]
    | inr i => simp [wozencraftEncode, hrs]

/-- The Justesen binary linear code as a `ZMod 2`-submodule of
`Eˣ × (Fin m ⊕ Fin m) → ZMod 2`. -/
def justesenCode {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    (φ : E ≃ₗ[ZMod 2] (Fin m → ZMod 2)) (K : ℕ) :
    Submodule (ZMod 2) (Eˣ × (Fin m ⊕ Fin m) → ZMod 2) :=
  LinearMap.range (justesenEncode φ K)

/-- For `K ≤ |Eˣ|`, the Justesen encoder is injective. -/
lemma justesenEncode_injective {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Algebra (ZMod 2) E] {m : ℕ} (φ : E ≃ₗ[ZMod 2] (Fin m → ZMod 2))
    (K : ℕ) (hK : K ≤ Fintype.card Eˣ) :
    Function.Injective (justesenEncode φ K) := by
  rw [injective_iff_map_eq_zero]
  intro msg h0
  by_contra hmsg
  have hcard := rsEval_weight_ge K hK msg hmsg
  have hpos : 0 < (Finset.univ.filter (fun α : Eˣ => rsEval K msg α ≠ 0)).card := by omega
  obtain ⟨α, hα⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at hα
  have hφ : φ (rsEval K msg α) = 0 := by
    ext i
    have hi := congr_fun h0 (α, Sum.inl i)
    simpa [justesenEncode, wozencraftEncode] using hi
  exact hα.2 (φ.injective (hφ.trans φ.map_zero.symm))

/-- For `K ≤ |Eˣ|`, the `ZMod 2`-dimension of `justesenCode φ K` is `m * K`. -/
lemma justesenCode_finrank {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Algebra (ZMod 2) E] {m : ℕ} (φ : E ≃ₗ[ZMod 2] (Fin m → ZMod 2))
    (K : ℕ) (hK : K ≤ Fintype.card Eˣ) :
    Module.finrank (ZMod 2) (justesenCode φ K) = m * K := by
  rw [justesenCode, LinearMap.finrank_range_of_inj (justesenEncode_injective φ K hK)]
  have hE : Module.finrank (ZMod 2) E = m := by
    rw [φ.finrank_eq, Module.finrank_fin_fun]
  simp [Module.finrank_pi_fintype, hE, mul_comm]

/-- The Hamming weight of a concatenated codeword is the sum of the Hamming weights of its
inner blocks. -/
lemma hammingNorm_prod_eq_sum {α β : Type*} [Fintype α] [Fintype β]
    (w : α × β → ZMod 2) :
    hammingNorm w = ∑ a : α, hammingNorm (fun b : β => w (a, b)) := by
  simp only [hammingNorm, Finset.card_filter]
  exact Fintype.sum_prod_type _

/-- **General Justesen minimum distance bound**:
For every nonzero codeword `c ∈ justesenCode φ K` (with `K ≤ |Eˣ|`) and every threshold `t : ℕ`,
`(t + 1) * (|Eˣ| - K + 1 - hammingBallVolume (2 * m) t) ≤ hammingNorm c`. -/
theorem justesenCode_hammingNorm_ge {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Algebra (ZMod 2) E] {m : ℕ} (φ : E ≃ₗ[ZMod 2] (Fin m → ZMod 2))
    (K : ℕ) (hK : K ≤ Fintype.card Eˣ)
    (c : Eˣ × (Fin m ⊕ Fin m) → ZMod 2) (hc : c ∈ justesenCode φ K) (hc0 : c ≠ 0) (t : ℕ) :
    (t + 1) * (Fintype.card Eˣ - K + 1 - hammingBallVolume (2 * m) t) ≤ hammingNorm c := by
  rcases hc with ⟨msg, rfl⟩
  have hmsg : msg ≠ 0 := by
    intro h
    apply hc0
    subst h
    simp
  let S : Finset Eˣ := Finset.univ.filter (fun α : Eˣ => rsEval K msg α ≠ 0)
  let g : Eˣ → (Fin m ⊕ Fin m → ZMod 2) := fun α => wozencraftEncode φ α (rsEval K msg α)
  have hS : Fintype.card Eˣ - K + 1 ≤ S.card := rsEval_weight_ge K hK msg hmsg
  let S_low := S.filter (fun α => hammingNorm (g α) ≤ t)
  let S_high := S.filter (fun α => ¬ hammingNorm (g α) ≤ t)
  have hcard_split : S_low.card + S_high.card = S.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext α
      by_cases h : hammingNorm (g α) ≤ t <;> simp [S_low, S_high, h, Nat.lt_of_not_ge]
    · rw [Finset.disjoint_left]
      intro α h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hinj : Set.InjOn g S_low := by
    intro α₁ hα₁ α₂ hα₂ heq
    have h1 : rsEval K msg α₁ ≠ 0 :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hα₁).1).2
    exact (wozencraftEncode_inj_on_nonzero φ α₁ α₂ _ _ h1 heq).1
  have hlow_le : S_low.card ≤ hammingBallVolume (2 * m) t := by
    calc S_low.card
        = (S_low.image g).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ.filter (fun w : Fin m ⊕ Fin m → ZMod 2 => hammingNorm w ≤ t)).card := by
          apply Finset.card_le_card
          intro w hw
          rcases Finset.mem_image.mp hw with ⟨α, hα, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hα).2⟩
      _ = hammingBallVolume (Fintype.card (Fin m ⊕ Fin m)) t :=
          card_hammingNorm_le (Fin m ⊕ Fin m) t
      _ = hammingBallVolume (2 * m) t := by
          simp [Fintype.card_sum, two_mul]
  have hhigh_ge : Fintype.card Eˣ - K + 1 - hammingBallVolume (2 * m) t ≤ S_high.card := by
    omega
  rw [hammingNorm_prod_eq_sum]
  calc (t + 1) * (Fintype.card Eˣ - K + 1 - hammingBallVolume (2 * m) t)
      ≤ (t + 1) * S_high.card := Nat.mul_le_mul_left _ hhigh_ge
    _ = ∑ _α ∈ S_high, (t + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ α ∈ S_high, hammingNorm (g α) := by
        apply Finset.sum_le_sum
        intro α hα
        have := (Finset.mem_filter.mp hα).2
        omega
    _ ≤ ∑ α : Eˣ, hammingNorm (g α) := by
        apply Finset.sum_le_univ_sum_of_nonneg
        intro α
        exact Nat.zero_le _
    _ = ∑ α : Eˣ, hammingNorm (fun b : Fin m ⊕ Fin m => justesenEncode φ K msg (α, b)) := rfl

/-! ### Section 6: Explicit Justesen Family over the Trinomial Tower -/

/-- The explicit finite field `F_{2 ^ (2 * 3 ^ ν)} = (ZMod 2)[X] / (justesenTrinomial ν)`. -/
abbrev JustesenField (ν : ℕ) : Type :=
  AdjoinRoot (justesenTrinomial ν)

instance instFactIrreducibleJustesenTrinomial (ν : ℕ) :
    Fact (Irreducible (justesenTrinomial ν)) :=
  ⟨irreducible_justesenTrinomial ν⟩

/-- The `ZMod 2`-linear equivalence `JustesenField ν ≃ₗ[ZMod 2] (Fin (2 * 3 ^ ν) → ZMod 2)`
induced by the power basis `1, α, …, α ^ (2 * 3 ^ ν - 1)`. -/
noncomputable def justesenBasisEquiv (ν : ℕ) :
    JustesenField ν ≃ₗ[ZMod 2] (Fin (2 * 3 ^ ν) → ZMod 2) :=
  ((AdjoinRoot.powerBasis (justesenTrinomial_monic ν).ne_zero).basis.equivFun).trans
    (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2)
      (finCongr (justesenTrinomial_natDegree ν).symm))

/-- `JustesenField ν` is finite, of cardinality `2 ^ (2 * 3 ^ ν)`. -/
noncomputable instance instFintypeJustesenField (ν : ℕ) : Fintype (JustesenField ν) :=
  Fintype.ofEquiv (Fin (2 * 3 ^ ν) → ZMod 2) (justesenBasisEquiv ν).symm.toEquiv

/-- The cardinality of `JustesenField ν` is `2 ^ (2 * 3 ^ ν)`. -/
lemma card_justesenField (ν : ℕ) :
    Fintype.card (JustesenField ν) = 2 ^ (2 * 3 ^ ν) := by
  rw [Fintype.card_congr (justesenBasisEquiv ν).toEquiv, Fintype.card_fun, ZMod.card 2,
    Fintype.card_fin]

/-- The cardinality of `(JustesenField ν)ˣ` is `2 ^ (2 * 3 ^ ν) - 1`. -/
lemma card_units_justesenField (ν : ℕ) :
    Fintype.card (JustesenField ν)ˣ = 2 ^ (2 * 3 ^ ν) - 1 := by
  rw [Fintype.card_units, card_justesenField]

/-- Outer Reed-Solomon dimension parameter `K_ν = ⌊(2 ^ (2 * 3 ^ ν) - 1) / 2⌋`. -/
def justesenDimParam (ν : ℕ) : ℕ :=
  (2 ^ (2 * 3 ^ ν) - 1) / 2

/-- Block length `n_ν = 2 * (2 * 3 ^ ν) * (2 ^ (2 * 3 ^ ν) - 1)` of the `ν`-th explicit
Justesen binary code. -/
def justesenBlockLength (ν : ℕ) : ℕ :=
  2 * (2 * 3 ^ ν) * (2 ^ (2 * 3 ^ ν) - 1)

/-- The `ν`-th explicit Justesen binary linear code, built from the irreducible trinomial
`justesenTrinomial ν`. -/
noncomputable def explicitJustesenCode (ν : ℕ) :
    Submodule (ZMod 2) ((JustesenField ν)ˣ × (Fin (2 * 3 ^ ν) ⊕ Fin (2 * 3 ^ ν)) → ZMod 2) :=
  justesenCode (justesenBasisEquiv ν) (justesenDimParam ν)

/-- The coordinate index type of `explicitJustesenCode ν` has cardinality
`justesenBlockLength ν`. -/
lemma card_explicitJustesenCoords (ν : ℕ) :
    Fintype.card ((JustesenField ν)ˣ × (Fin (2 * 3 ^ ν) ⊕ Fin (2 * 3 ^ ν))) =
      justesenBlockLength ν := by
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, card_units_justesenField,
    justesenBlockLength]
  ring

/-- The block lengths of the explicit Justesen family grow without bound. -/
lemma justesenBlockLength_unbounded (B : ℕ) :
    ∃ ν : ℕ, B < justesenBlockLength ν := by
  refine ⟨B, ?_⟩
  unfold justesenBlockLength
  have h1 : B < 3 ^ B := Nat.lt_pow_self (by decide)
  have h2 : 2 ≤ 2 ^ (2 * 3 ^ B) := by
    calc 2 = 2 ^ 1 := by ring
      _ ≤ 2 ^ (2 * 3 ^ B) := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 2 * (2 * 3 ^ B) * 1 ≤ 2 * (2 * 3 ^ B) * (2 ^ (2 * 3 ^ B) - 1) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- **Explicit constant rate**: For every `ν : ℕ`, the explicit Justesen binary code has
rate at least `1 / 6`. -/
theorem explicitJustesenCode_rate_ge (ν : ℕ) :
    (1 / 6 : ℝ) ≤
      (Module.finrank (ZMod 2) (explicitJustesenCode ν) : ℝ) / (justesenBlockLength ν : ℝ) := by
  classical
  have hK : justesenDimParam ν ≤ Fintype.card (JustesenField ν)ˣ := by
    rw [card_units_justesenField, justesenDimParam]
    exact Nat.div_le_self _ _
  have hrank : Module.finrank (ZMod 2) (explicitJustesenCode ν) =
      (2 * 3 ^ ν) * justesenDimParam ν :=
    justesenCode_finrank (justesenBasisEquiv ν) (justesenDimParam ν) hK
  rw [hrank, justesenBlockLength]
  have hm : 2 ≤ 2 * 3 ^ ν := by
    have : 1 ≤ 3 ^ ν := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hN : 3 ≤ 2 ^ (2 * 3 ^ ν) - 1 := by
    have : 4 ≤ 2 ^ (2 * 3 ^ ν) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (2 * 3 ^ ν) := Nat.pow_le_pow_right (by norm_num) hm
    omega
  have hpos_nat : 0 < 2 * (2 * 3 ^ ν) * (2 ^ (2 * 3 ^ ν) - 1) := by
    nlinarith
  have hpos : (0 : ℝ) < ((2 * (2 * 3 ^ ν) * (2 ^ (2 * 3 ^ ν) - 1) : ℕ) : ℝ) := by
    exact_mod_cast hpos_nat
  rw [le_div_iff₀ hpos]
  have hnat : 2 * (2 * 3 ^ ν) * (2 ^ (2 * 3 ^ ν) - 1) ≤
      6 * ((2 * 3 ^ ν) * justesenDimParam ν) := by
    have hdiv : 2 ^ (2 * 3 ^ ν) - 1 ≤ 3 * justesenDimParam ν := by
      rw [justesenDimParam]
      omega
    calc 2 * (2 * 3 ^ ν) * (2 ^ (2 * 3 ^ ν) - 1)
        ≤ 2 * (2 * 3 ^ ν) * (3 * justesenDimParam ν) := by gcongr
      _ = 6 * ((2 * 3 ^ ν) * justesenDimParam ν) := by ring
  have hreal : ((2 * (2 * 3 ^ ν) * (2 ^ (2 * 3 ^ ν) - 1) : ℕ) : ℝ) ≤
      (6 : ℝ) * (((2 * 3 ^ ν) * justesenDimParam ν : ℕ) : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- **Explicit constant relative minimum distance**: For every `ν : ℕ` and every nonzero
codeword `c ∈ explicitJustesenCode ν`, the relative Hamming weight of `c` is at least `1 / 96`. -/
theorem explicitJustesenCode_relDist_ge (ν : ℕ)
    (c : (JustesenField ν)ˣ × (Fin (2 * 3 ^ ν) ⊕ Fin (2 * 3 ^ ν)) → ZMod 2)
    (hc : c ∈ explicitJustesenCode ν) (hc0 : c ≠ 0) :
    (1 / 96 : ℝ) ≤ (hammingNorm c : ℝ) / (justesenBlockLength ν : ℝ) := by
  have hpow3 : 1 ≤ 3 ^ ν := Nat.one_le_pow _ _ (by omega)
  have hm_ge2 : 2 ≤ 2 * 3 ^ ν := by omega
  have h2pow : 4 ≤ 2 ^ (2 * 3 ^ ν) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 * 3 ^ ν) := Nat.pow_le_pow_right (by omega) hm_ge2
  have hlen_pos : (0 : ℝ) < (justesenBlockLength ν : ℝ) := by
    have : 0 < justesenBlockLength ν := by
      unfold justesenBlockLength
      have : 0 < 2 * 3 ^ ν := by omega
      have : 0 < 2 ^ (2 * 3 ^ ν) - 1 := by omega
      positivity
    exact_mod_cast this
  have hK : justesenDimParam ν ≤ Fintype.card (JustesenField ν)ˣ := by
    rw [card_units_justesenField, justesenDimParam]
    exact Nat.div_le_self _ _
  have hdist : ∀ t : ℕ,
      (t + 1) * ((2 ^ (2 * 3 ^ ν) - 1) - justesenDimParam ν + 1 -
        hammingBallVolume (2 * (2 * 3 ^ ν)) t) ≤ hammingNorm c := fun t => by
    have h := justesenCode_hammingNorm_ge (justesenBasisEquiv ν) (justesenDimParam ν) hK c hc hc0 t
    rwa [card_units_justesenField] at h
  rw [le_div_iff₀ hlen_pos]
  suffices hmain : justesenBlockLength ν ≤ 96 * hammingNorm c by
    have hmain' : (justesenBlockLength ν : ℝ) ≤ 96 * (hammingNorm c : ℝ) := by
      exact_mod_cast hmain
    linarith
  revert hdist
  generalize hammingNorm c = w
  intro hdist
  by_cases h0 : ν = 0
  · have h := hdist 0
    rw [h0] at h ⊢
    simp [justesenDimParam, hammingBallVolume] at h
    simp [justesenBlockLength]
    omega
  · by_cases h1 : ν = 1
    · have h := hdist 1
      rw [h1] at h ⊢
      simp [justesenDimParam, hammingBallVolume, Finset.sum_range_succ] at h
      simp [justesenBlockLength]
      omega
    · have hν2 : 2 ≤ ν := by omega
      set m := 2 * 3 ^ ν
      set N := 2 ^ m - 1
      have hm18 : 18 ≤ m := by
        have : 9 ≤ 3 ^ ν := by
          calc 9 = 3 ^ 2 := by norm_num
            _ ≤ 3 ^ ν := Nat.pow_le_pow_right (by omega) hν2
        omega
      have hV_real : (hammingBallVolume (2 * m) (m / 8) : ℝ) ≤ (N : ℝ) / 4 :=
        (hammingBallVolume_two_mul_le_seven_fourths_pow m).trans
          (seven_fourths_pow_le_quarter_two_pow_sub_one m hm18)
      have hV : 4 * hammingBallVolume (2 * m) (m / 8) ≤ N := by
        have : (4 * hammingBallVolume (2 * m) (m / 8) : ℝ) ≤ (N : ℝ) := by linarith
        exact_mod_cast this
      have hm_le : m ≤ 8 * (m / 8 + 1) := by omega
      have hN_le : N ≤ 4 * (N - N / 2 + 1 - hammingBallVolume (2 * m) (m / 8)) := by omega
      have hd : (m / 8 + 1) * (N - N / 2 + 1 - hammingBallVolume (2 * m) (m / 8)) ≤ w := by
        simpa [justesenDimParam] using hdist (m / 8)
      have hlen_eq : justesenBlockLength ν = 2 * m * N := rfl
      rw [hlen_eq]
      calc 2 * m * N
          ≤ 2 * (8 * (m / 8 + 1)) * (4 * (N - N / 2 + 1 - hammingBallVolume (2 * m) (m / 8))) := by
            gcongr
        _ = 64 * ((m / 8 + 1) * (N - N / 2 + 1 - hammingBallVolume (2 * m) (m / 8))) := by ring
        _ ≤ 64 * w := Nat.mul_le_mul_left 64 hd
        _ ≤ 96 * w := by omega

/-! ### Section 7: Bit-Level Polynomial-Time Encoding -/

/-- Bitwise addition in `Fin m → ZMod 2` (`m` bit operations). -/
def gf2Add {m : ℕ} (a b : Fin m → ZMod 2) : Fin m → ZMod 2 :=
  fun i => a i + b i

/-- Multiplication by `X` modulo a monic polynomial `f : (ZMod 2)[X]` of degree `m`,
acting on coefficient vectors in `Fin m → ZMod 2` (at most `m` bit operations). -/
noncomputable def gf2MulByX (f : (ZMod 2)[X]) (m : ℕ) (a : Fin m → ZMod 2) :
    Fin m → ZMod 2 :=
  fun i =>
    if hm : 0 < m then
      let top := a ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
      if _hi : (i : ℕ) = 0 then
        top * f.coeff 0
      else
        a ⟨i - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ + top * f.coeff i
    else
      0

/-- Auxiliary Horner-style shift-and-add loop for multiplication modulo `f` in `Fin m → ZMod 2`,
computing `acc * X ^ k + (∑_{j < k} b_j X ^ j) * a (mod f)`. -/
noncomputable def gf2MulAux (f : (ZMod 2)[X]) (m : ℕ) (a b : Fin m → ZMod 2) :
    (k : ℕ) → k ≤ m → (Fin m → ZMod 2) → (Fin m → ZMod 2)
  | 0, _, acc => acc
  | k + 1, hk, acc =>
      let shifted := gf2MulByX f m acc
      let acc' := if b ⟨k, hk⟩ = 1 then gf2Add shifted a else shifted
      gf2MulAux f m a b k (Nat.le_of_succ_le hk) acc'

/-- Bit-level field multiplication modulo `f` in `Fin m → ZMod 2` (`≤ 2 * m ^ 2` bit operations). -/
noncomputable def gf2Mul (f : (ZMod 2)[X]) (m : ℕ) (a b : Fin m → ZMod 2) :
    Fin m → ZMod 2 :=
  gf2MulAux f m a b m le_rfl 0

/-- Bit-level Horner evaluation of a degree-`< K` polynomial with coefficients in
`Fin m → ZMod 2` at `α : Fin m → ZMod 2` (`≤ K * (2 * m ^ 2 + m)` bit operations). -/
noncomputable def hornerEval (f : (ZMod 2)[X]) (m : ℕ) :
    (K : ℕ) → (Fin K → (Fin m → ZMod 2)) → (Fin m → ZMod 2) → (Fin m → ZMod 2)
  | 0, _, _ => 0
  | K + 1, coeffs, α =>
      gf2Add (coeffs 0) (gf2Mul f m α (hornerEval f m K (fun j => coeffs j.succ) α))

/-- Bit-level Justesen encoder operating directly on bit-vector representations in
`Fin m → ZMod 2`. -/
noncomputable def justesenBitEncode (f : (ZMod 2)[X]) (m N K : ℕ)
    (evalPts : Fin N → (Fin m → ZMod 2)) (msg : Fin K → (Fin m → ZMod 2)) :
    Fin N × (Fin m ⊕ Fin m) → ZMod 2 :=
  fun p =>
    let α := evalPts p.1
    let y := hornerEval f m K msg α
    Sum.elim y (gf2Mul f m α y) p.2

/-- Power-basis coordinate equivalence for any monic polynomial `f : (ZMod 2)[X]` of degree `m`. -/
noncomputable def polyBasisEquiv {f : (ZMod 2)[X]} (hf : f.Monic) {m : ℕ}
    (hm : f.natDegree = m) :
    AdjoinRoot f ≃ₗ[ZMod 2] (Fin m → ZMod 2) :=
  ((AdjoinRoot.powerBasis hf.ne_zero).basis.equivFun).trans
    (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hm.symm))

/-- `gf2Add` implements addition in `AdjoinRoot f`. -/
lemma polyBasisEquiv_add {f : (ZMod 2)[X]} (hf : f.Monic) {m : ℕ} (hm : f.natDegree = m)
    (x y : AdjoinRoot f) :
    polyBasisEquiv hf hm (x + y) = gf2Add (polyBasisEquiv hf hm x) (polyBasisEquiv hf hm y) := by
  ext i
  simp [gf2Add, map_add]

/-- `gf2MulByX` implements multiplication by `AdjoinRoot.root f` in `AdjoinRoot f`. -/
lemma polyBasisEquiv_mul_root {f : (ZMod 2)[X]} (hf : f.Monic) {m : ℕ}
    (hm : f.natDegree = m) (hpos : 0 < m) (x : AdjoinRoot f) :
    polyBasisEquiv hf hm (AdjoinRoot.root f * x) =
      gf2MulByX f m (polyBasisEquiv hf hm x) := by
  rcases m with _ | k
  · omega
  have h_symm : ∀ c : Fin (k + 1) → ZMod 2,
      (polyBasisEquiv hf hm).symm c =
        ∑ i : Fin (k + 1), c i • (AdjoinRoot.root f) ^ (i : ℕ) := by
    intro c
    simp only [polyBasisEquiv, LinearEquiv.symm_trans_apply,
      LinearEquiv.funCongrLeft_symm, LinearEquiv.funCongrLeft_apply,
      Module.Basis.equivFun_symm_apply]
    refine Fintype.sum_equiv (finCongr hm) _ _ fun i => ?_
    simp [AdjoinRoot.powerBasis_gen]
    rfl
  have h2 : ∀ z : AdjoinRoot f, z + z = 0 := fun z => by
    have h11 : (1 + 1 : ZMod 2) = 0 := rfl
    rw [← one_smul (ZMod 2) z, ← add_smul, h11, zero_smul]
  have hr_pow : (AdjoinRoot.root f) ^ (k + 1) =
      ∑ i : Fin (k + 1), f.coeff (i : ℕ) • (AdjoinRoot.root f) ^ (i : ℕ) := by
    have h0 : Polynomial.aeval (AdjoinRoot.root f)
        (∑ i ∈ Finset.range (f.natDegree + 1), C (f.coeff i) * X ^ i) = 0 := by
      rw [← Polynomial.as_sum_range_C_mul_X_pow f, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    rw [hm, Finset.sum_range_succ] at h0
    have hlead : f.coeff (k + 1) = 1 := by
      rw [← hm]
      exact hf.leadingCoeff
    simp only [map_add, map_sum, map_mul, Polynomial.aeval_C,
      Polynomial.aeval_X_pow, hlead, map_one, one_mul, ← Algebra.smul_def,
      ← Fin.sum_univ_eq_sum_range] at h0
    exact add_left_cancel (h0.trans (h2 _).symm)
  apply (polyBasisEquiv hf hm).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  set a := polyBasisEquiv hf hm x
  have hx : x = ∑ i : Fin (k + 1), a i • (AdjoinRoot.root f) ^ (i : ℕ) := by
    rw [← h_symm a, LinearEquiv.symm_apply_apply]
  rw [h_symm, hx, Finset.mul_sum]
  have hmul : ∀ i : Fin (k + 1),
      AdjoinRoot.root f * (a i • (AdjoinRoot.root f) ^ (i : ℕ)) =
        a i • (AdjoinRoot.root f) ^ ((i : ℕ) + 1) := fun i => by
    rw [mul_smul_comm, ← pow_succ']
  simp_rw [hmul]
  rw [Fin.sum_univ_castSucc, Fin.val_last, hr_pow, Finset.smul_sum]
  simp_rw [smul_smul]
  rw [Fin.sum_univ_succ (f := fun i : Fin (k + 1) =>
    (a (Fin.last k) * f.coeff (i : ℕ)) • (AdjoinRoot.root f) ^ (i : ℕ))]
  rw [Fin.sum_univ_succ (f := fun i : Fin (k + 1) =>
    gf2MulByX f (k + 1) a i • (AdjoinRoot.root f) ^ (i : ℕ))]
  have h0_eq : gf2MulByX f (k + 1) a 0 = a (Fin.last k) * f.coeff 0 := by
    simp [gf2MulByX, Fin.last]
  have hsucc_eq : ∀ i : Fin k,
      gf2MulByX f (k + 1) a i.succ = a i.castSucc + a (Fin.last k) * f.coeff ((i : ℕ) + 1) := by
    intro i
    simp [gf2MulByX, Fin.last, Fin.castSucc]
    rfl
  rw [h0_eq]
  simp_rw [hsucc_eq, add_smul, Finset.sum_add_distrib]
  simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero]
  abel

/-- Loop invariant for `gf2MulAux`: accumulating `k` Horner steps computes
`acc * (AdjoinRoot.root f) ^ k + (∑ j < k, b_j • (AdjoinRoot.root f) ^ j) * a`. -/
lemma polyBasisEquiv_mulAux {f : (ZMod 2)[X]} (hf : f.Monic) {m : ℕ}
    (hm : f.natDegree = m) (hpos : 0 < m) (a b : AdjoinRoot f)
    (k : ℕ) (hk : k ≤ m) (acc : AdjoinRoot f) :
    gf2MulAux f m (polyBasisEquiv hf hm a) (polyBasisEquiv hf hm b) k hk
        (polyBasisEquiv hf hm acc) =
      polyBasisEquiv hf hm
        (acc * (AdjoinRoot.root f) ^ k +
          (∑ j : Fin k,
            (polyBasisEquiv hf hm b ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩) •
              (AdjoinRoot.root f) ^ (j : ℕ)) * a) := by
  induction k generalizing acc with
  | zero =>
    simp [gf2MulAux]
  | succ k ih =>
    simp only [gf2MulAux]
    have hshift : gf2MulByX f m (polyBasisEquiv hf hm acc) =
        polyBasisEquiv hf hm (AdjoinRoot.root f * acc) :=
      (polyBasisEquiv_mul_root hf hm hpos acc).symm
    have hacc' :
        (if polyBasisEquiv hf hm b ⟨k, hk⟩ = 1 then
          gf2Add (gf2MulByX f m (polyBasisEquiv hf hm acc)) (polyBasisEquiv hf hm a)
        else gf2MulByX f m (polyBasisEquiv hf hm acc)) =
        polyBasisEquiv hf hm
          (AdjoinRoot.root f * acc + polyBasisEquiv hf hm b ⟨k, hk⟩ • a) := by
      rw [hshift]
      generalize polyBasisEquiv hf hm b ⟨k, hk⟩ = c
      by_cases hc : c = 1
      · simp [hc, polyBasisEquiv_add]
      · have hc0 : c = 0 := by
          revert c hc
          decide
        simp [hc0]
    rw [hacc', ih (Nat.le_of_succ_le hk)]
    congr 1
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, add_mul, smul_mul_assoc]
    rw [mul_comm a (AdjoinRoot.root f ^ k)]
    ring

/-- `gf2Mul` implements multiplication in `AdjoinRoot f`. -/
lemma polyBasisEquiv_mul {f : (ZMod 2)[X]} (hf : f.Monic) {m : ℕ}
    (hm : f.natDegree = m) (hpos : 0 < m) (x y : AdjoinRoot f) :
    polyBasisEquiv hf hm (x * y) =
      gf2Mul f m (polyBasisEquiv hf hm x) (polyBasisEquiv hf hm y) := by
  have h := polyBasisEquiv_mulAux hf hm hpos x y m le_rfl 0
  rw [map_zero] at h
  rw [gf2Mul, h, zero_mul, zero_add]
  congr 1
  have hy : ∑ j : Fin m, (polyBasisEquiv hf hm y j) • (AdjoinRoot.root f) ^ (j : ℕ) = y := by
    let pb := AdjoinRoot.powerBasis hf.ne_zero
    have h1 : ∑ j : Fin m, (polyBasisEquiv hf hm y j) • (AdjoinRoot.root f) ^ (j : ℕ) =
        ∑ i : Fin pb.dim, (pb.basis.repr y i) • pb.basis i := by
      refine Fintype.sum_equiv (finCongr hm.symm) _ _ (fun j => ?_)
      simp [polyBasisEquiv, pb, AdjoinRoot.powerBasis_gen, finCongr_apply]
      rfl
    rw [h1, pb.basis.sum_repr]
  rw [hy, mul_comm]

/-- `hornerEval` implements polynomial evaluation `∑ j, msg j * α ^ j` in `AdjoinRoot f`. -/
lemma polyBasisEquiv_hornerEval {f : (ZMod 2)[X]} (hf : f.Monic) {m : ℕ}
    (hm : f.natDegree = m) (hpos : 0 < m) (K : ℕ)
    (msg : Fin K → AdjoinRoot f) (α : AdjoinRoot f) :
    polyBasisEquiv hf hm (∑ j : Fin K, msg j * α ^ (j : ℕ)) =
      hornerEval f m K (fun j => polyBasisEquiv hf hm (msg j)) (polyBasisEquiv hf hm α) := by
  induction K with
  | zero =>
    simp [hornerEval]
  | succ K ih =>
    rw [Fin.sum_univ_succ, hornerEval]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    have hsum :
        (∑ j : Fin K, msg j.succ * α ^ ((j : ℕ) + 1)) =
          α * ∑ j : Fin K, msg j.succ * α ^ (j : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsum, polyBasisEquiv_add, polyBasisEquiv_mul hf hm hpos, ih]

/-- The bit-level encoder `justesenBitEncode` agrees bit-for-bit with the algebraic encoder
`justesenEncode` on the `ν`-th explicit Justesen code. -/
theorem justesenBitEncode_eq_justesenEncode (ν : ℕ)
    (enum : Fin (Fintype.card (JustesenField ν)ˣ) ≃ (JustesenField ν)ˣ)
    (K : ℕ) (msg : Fin K → JustesenField ν)
    (i : Fin (Fintype.card (JustesenField ν)ˣ))
    (s : Fin (2 * 3 ^ ν) ⊕ Fin (2 * 3 ^ ν)) :
    justesenBitEncode (justesenTrinomial ν) (2 * 3 ^ ν)
      (Fintype.card (JustesenField ν)ˣ) K
      (fun j => justesenBasisEquiv ν (enum j : JustesenField ν))
      (fun j => justesenBasisEquiv ν (msg j)) (i, s) =
    justesenEncode (justesenBasisEquiv ν) K msg (enum i, s) := by
  have hpos : 0 < 2 * 3 ^ ν := by positivity
  simp only [justesenBitEncode, justesenEncode, wozencraftEncode, rsEval,
    LinearMap.coe_mk, AddHom.coe_mk]
  have h1 :
      hornerEval (justesenTrinomial ν) (2 * 3 ^ ν) K
        (fun j => justesenBasisEquiv ν (msg j))
        (justesenBasisEquiv ν (enum i : JustesenField ν)) =
      justesenBasisEquiv ν (∑ j : Fin K, msg j * (enum i : JustesenField ν) ^ (j : ℕ)) :=
    (polyBasisEquiv_hornerEval (justesenTrinomial_monic ν)
      (justesenTrinomial_natDegree ν) hpos K msg (enum i : JustesenField ν)).symm
  have h2 :
      gf2Mul (justesenTrinomial ν) (2 * 3 ^ ν)
        (justesenBasisEquiv ν (enum i : JustesenField ν))
        (justesenBasisEquiv ν (∑ j : Fin K, msg j * (enum i : JustesenField ν) ^ (j : ℕ))) =
      justesenBasisEquiv ν
        ((enum i : JustesenField ν) * ∑ j : Fin K, msg j * (enum i : JustesenField ν) ^ (j : ℕ)) :=
    (polyBasisEquiv_mul (justesenTrinomial_monic ν)
      (justesenTrinomial_natDegree ν) hpos (enum i : JustesenField ν) _).symm
  rw [h1, h2]

/-- Bit-operation count of `justesenBitEncode`: for each of the `N` evaluation points,
`hornerEval` performs `K` multiplications (`≤ 2 * m ^ 2` ops each) and `K` additions (`m` ops
each), followed by `1` Wozencraft multiplication (`≤ 2 * m ^ 2` ops). -/
def justesenEncodeBitOps (m N K : ℕ) : ℕ :=
  N * (K * (2 * m ^ 2 + m) + 2 * m ^ 2)

/-- **Polynomial-time encoding**: for `1 ≤ m`, `1 ≤ N`, and `K ≤ N`, the bit-operation count
of `justesenBitEncode` is at most `2 * n ^ 2`, where `n = 2 * m * N` is the block length. -/
theorem justesenEncodeBitOps_le_quadratic (m N K : ℕ) (hm : 1 ≤ m) (hN : 1 ≤ N) (hK : K ≤ N) :
    justesenEncodeBitOps m N K ≤ 2 * (2 * m * N) ^ 2 := by
  unfold justesenEncodeBitOps
  have hm2 : m ≤ m ^ 2 := by nlinarith
  have h1 : 2 * m ^ 2 + m ≤ 3 * m ^ 2 := by omega
  have h2 : K * (2 * m ^ 2 + m) ≤ N * (3 * m ^ 2) := Nat.mul_le_mul hK h1
  have h3 : 2 * m ^ 2 ≤ 2 * m ^ 2 * N := Nat.le_mul_of_pos_right _ hN
  calc
    N * (K * (2 * m ^ 2 + m) + 2 * m ^ 2)
      ≤ N * (N * (3 * m ^ 2) + 2 * m ^ 2 * N) := Nat.mul_le_mul_left N (Nat.add_le_add h2 h3)
    _ = 5 * m ^ 2 * N ^ 2 := by ring
    _ ≤ 8 * m ^ 2 * N ^ 2 := by nlinarith
    _ = 2 * (2 * m * N) ^ 2 := by ring

end PaperLib.InformationTheory.Coding.JustesenCode
