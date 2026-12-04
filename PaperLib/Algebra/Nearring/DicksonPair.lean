module

public import Mathlib.FieldTheory.Finite.Basic

/-!
# Dickson Pairs, Geometric Exponent Sums, and Finite-Field Frobenius Arithmetic

Arithmetic theory of Dickson pairs `(q, n)`, the geometric exponent sum `Nearring.dicksonExp`,
its divisibility and bijectivity modulo `n`, and iterated Frobenius power identities over finite
fields of cardinality `q ^ n`:

1. Dickson pairs (`Nearring.IsDicksonPair`), geometric exponent sums (`Nearring.dicksonExp`),
   their multiplicative factorization, prime-power divisibility (`Nearring.pow_dvd_dicksonExp_iff`),
   divisibility equivalence (`Nearring.dvd_dicksonExp_iff`), bijectivity modulo `n`
   (`Nearring.bijective_dicksonExp`), and inverse map `Nearring.dicksonLog` together with its
   coupling addition and negation laws.
2. Finite-field Frobenius identities derived from `Fintype.card F = q ^ n`, showing `q` is a power
   of `ringChar F` so `y ↦ y ^ (q ^ r)` is additive and periodic of period `n`.

## Main declarations
- `Nearring.IsDicksonPair`, `Nearring.IsDicksonPair.coprime`, `Nearring.dicksonPair_three_two`,
  `Nearring.dicksonPair_two_one`: Dickson pair predicate, coprimality, and concrete witnesses.
- `Nearring.dicksonExp`, `Nearring.dicksonExp_mul`, `Nearring.sub_one_mul_dicksonExp`: geometric
  exponent sums, multiplicative factorization, and telescoping identity.
- `Nearring.pow_dvd_dicksonExp_iff`, `Nearring.pow_dvd_dicksonExp_iff_of_odd_or_four_dvd`,
  `Nearring.not_pow_dvd_dicksonExp_iff_three_two`, `Nearring.dvd_dicksonExp_iff`,
  `Nearring.bijective_dicksonExp`, `Nearring.dicksonExpEquiv`, `Nearring.dicksonLog`,
  `Nearring.dicksonLog_add_mul_pow`, `Nearring.dicksonLog_neg_mul_pow`: prime-power and modulo-`n`
  divisibility criteria, sharpness witness, bijection onto `ZMod n`, and coupling identities for
  `dicksonLog`.
- `Nearring.exists_eq_pow_ringChar_of_card_eq`, `Nearring.add_pow_pow_of_card_eq`,
  `Nearring.pow_pow_card_eq_self`, `Nearring.pow_pow_mul_eq_self`,
  `Nearring.pow_pow_mod_eq_pow_pow`: iterated Frobenius additivity and periodicity over finite
  fields of cardinality `q ^ n`.
-/

public section

namespace Nearring

section DicksonArithmetic

/-- A pair `(q, n)` of natural numbers is a Dickson pair if `2 ≤ q`, `1 ≤ n`, every prime `p`
dividing `n` divides `q - 1`, and `4 ∣ n` implies `4 ∣ q - 1`. -/
def IsDicksonPair (q n : ℕ) : Prop :=
  2 ≤ q ∧ 1 ≤ n ∧ (∀ p : ℕ, p.Prime → p ∣ n → p ∣ q - 1) ∧ (4 ∣ n → 4 ∣ q - 1)

/-- Definitional formula for `Nearring.IsDicksonPair`. -/
theorem isDicksonPair_def (q n : ℕ) :
    IsDicksonPair q n =
      (2 ≤ q ∧ 1 ≤ n ∧ (∀ p : ℕ, p.Prime → p ∣ n → p ∣ q - 1) ∧ (4 ∣ n → 4 ∣ q - 1)) := by
  rw [IsDicksonPair]

/-- Characterization of `Nearring.IsDicksonPair q n`. -/
theorem isDicksonPair_iff {q n : ℕ} :
    IsDicksonPair q n ↔
      2 ≤ q ∧ 1 ≤ n ∧ (∀ p : ℕ, p.Prime → p ∣ n → p ∣ q - 1) ∧ (4 ∣ n → 4 ∣ q - 1) :=
  Iff.rfl

namespace IsDicksonPair

/-- The base `q` of a Dickson pair `(q, n)` satisfies `2 ≤ q`. -/
theorem two_le {q n : ℕ} (h : IsDicksonPair q n) : 2 ≤ q := h.1

/-- The base `q` of a Dickson pair `(q, n)` satisfies `1 ≤ q`. -/
theorem one_le_base {q n : ℕ} (h : IsDicksonPair q n) : 1 ≤ q := le_trans (by decide) h.1

/-- The exponent `n` of a Dickson pair `(q, n)` satisfies `1 ≤ n`. -/
theorem one_le {q n : ℕ} (h : IsDicksonPair q n) : 1 ≤ n := h.2.1

/-- The exponent `n` of a Dickson pair `(q, n)` is positive. -/
theorem pos {q n : ℕ} (h : IsDicksonPair q n) : 0 < n := h.2.1

/-- The exponent `n` of a Dickson pair `(q, n)` is nonzero. -/
theorem ne_zero {q n : ℕ} (h : IsDicksonPair q n) : n ≠ 0 := h.pos.ne'

/-- `NeZero n` witness for a Dickson pair `(q, n)`. -/
theorem neZero {q n : ℕ} (h : IsDicksonPair q n) : NeZero n := ⟨h.ne_zero⟩

/-- Every prime dividing `n` divides `q - 1` for a Dickson pair `(q, n)`. -/
theorem prime_dvd_sub_one {q n p : ℕ} (h : IsDicksonPair q n) (hp : p.Prime) (hpn : p ∣ n) :
    p ∣ q - 1 :=
  h.2.2.1 p hp hpn

/-- If `4 ∣ n` for a Dickson pair `(q, n)`, then `4 ∣ q - 1`. -/
theorem four_dvd_sub_one {q n : ℕ} (h : IsDicksonPair q n) (h4 : 4 ∣ n) : 4 ∣ q - 1 :=
  h.2.2.2 h4

/-- For any Dickson pair `(q, n)`, `q` and `n` are coprime. -/
theorem coprime {q n : ℕ} (h : IsDicksonPair q n) : Nat.Coprime q n := by
  refine Nat.coprime_of_dvd fun p hp hpq hpn ↦ ?_
  have hpsub : p ∣ q - 1 := h.prime_dvd_sub_one hp hpn
  have h1 : p ∣ 1 := by
    have hsub := Nat.dvd_sub hpq hpsub
    rwa [Nat.sub_sub_self h.one_le_base] at hsub
  exact hp.not_dvd_one h1

end IsDicksonPair

/-- `(3, 2)` is a Dickson pair. -/
theorem dicksonPair_three_two : IsDicksonPair 3 2 :=
  ⟨by decide, by decide, fun _ _ h ↦ h, fun h ↦ absurd h (by decide)⟩

/-- `(2, 1)` is a Dickson pair. -/
theorem dicksonPair_two_one : IsDicksonPair 2 1 :=
  ⟨by decide, by decide, fun _ hp h1 ↦ absurd (Nat.dvd_one.mp h1) hp.ne_one,
    fun h ↦ absurd h (by decide)⟩

/-- The geometric exponent sum `∑ j ∈ Finset.range r, q ^ j`. -/
def dicksonExp (q r : ℕ) : ℕ :=
  ∑ j ∈ Finset.range r, q ^ j

/-- Definitional formula for `Nearring.dicksonExp`. -/
theorem dicksonExp_def (q r : ℕ) :
    dicksonExp q r = ∑ j ∈ Finset.range r, q ^ j := by
  rw [dicksonExp]

/-- `dicksonExp q 0 = 0`. -/
@[simp, grind =]
theorem dicksonExp_zero (q : ℕ) : dicksonExp q 0 = 0 := by
  simp [dicksonExp]

/-- `dicksonExp q 1 = 1`. -/
theorem dicksonExp_one (q : ℕ) : dicksonExp q 1 = 1 := by
  simp [dicksonExp]

/-- `dicksonExp q (r + 1) = dicksonExp q r + q ^ r`. -/
@[simp, grind =]
theorem dicksonExp_succ (q r : ℕ) : dicksonExp q (r + 1) = dicksonExp q r + q ^ r := by
  simp [dicksonExp, Finset.sum_range_succ]

/-- `dicksonExp q (a + b) = dicksonExp q a + q ^ a * dicksonExp q b`. -/
@[simp, grind =]
theorem dicksonExp_add (q a b : ℕ) :
    dicksonExp q (a + b) = dicksonExp q a + q ^ a * dicksonExp q b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, dicksonExp_succ, ih, dicksonExp_succ, mul_add, pow_add, add_assoc]

/-- Multiplicative factorization of the geometric exponent sum:
`dicksonExp q (a * b) = dicksonExp q a * dicksonExp (q ^ a) b`. -/
theorem dicksonExp_mul (q a b : ℕ) :
    dicksonExp q (a * b) = dicksonExp q a * dicksonExp (q ^ a) b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, dicksonExp_add, ih, dicksonExp_succ, mul_add, ← pow_mul,
      mul_comm (q ^ (a * b)) (dicksonExp q a)]

/-- For `1 ≤ d`, `0 < dicksonExp q d`. -/
theorem dicksonExp_pos (q : ℕ) {d : ℕ} (hd : 1 ≤ d) : 0 < dicksonExp q d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [dicksonExp_add, dicksonExp_one]
  exact Nat.add_pos_left Nat.zero_lt_one _

/-- Telescoping identity `(q - 1) * dicksonExp q r = q ^ r - 1` for `1 ≤ q`. -/
theorem sub_one_mul_dicksonExp (q r : ℕ) (hq : 1 ≤ q) :
    (q - 1) * dicksonExp q r = q ^ r - 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hqr : 1 ≤ q ^ r := Nat.one_le_pow _ _ hq
    rw [dicksonExp_succ, mul_add, ih, pow_succ]
    calc
      q ^ r - 1 + (q - 1) * q ^ r
          = (q ^ r + (q - 1) * q ^ r) - 1 := (Nat.sub_add_comm hqr).symm
      _ = (1 + (q - 1)) * q ^ r - 1 := by rw [Nat.add_mul, one_mul]
      _ = q ^ r * q - 1 := by rw [add_comm 1 (q - 1), Nat.sub_add_cancel hq, mul_comm]

private lemma dicksonExp_zmod_eq_of_dvd_sub_one {q m : ℕ} (hq : 1 ≤ q) (hm : m ∣ q - 1)
    (d : ℕ) : (dicksonExp q d : ZMod m) = (d : ZMod m) := by
  have hqm : (q : ZMod m) = 1 := by
    obtain ⟨y, hy⟩ := hm
    have hqeq : q = 1 + m * y := by omega
    rw [hqeq]
    simp
  rw [dicksonExp_def, Nat.cast_sum]
  simp [hqm]

private lemma one_add_pow_of_sq_eq_zero {R : Type*} [CommSemiring R] {z : R} (hz : z ^ 2 = 0)
    (t : ℕ) : (1 + z) ^ t = 1 + (t : R) * z := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    calc
      (1 + (t : R) * z) * (1 + z)
          = 1 + ((t : R) + 1) * z + (t : R) * z ^ 2 := by ring
      _ = 1 + ((t : R) + 1) * z := by rw [hz, mul_zero, add_zero]

private lemma dicksonExp_prime_zmod_sq {p x : ℕ} (hp : p.Prime) (hx : 1 ≤ x) (hp1 : p ∣ x - 1)
    (hp2 : p ≠ 2 ∨ 4 ∣ x - 1) :
    (dicksonExp x p : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) := by
  obtain ⟨y, hy⟩ := hp1
  have hxeq : x = 1 + p * y := by omega
  let z : ZMod (p ^ 2) := (p : ZMod (p ^ 2)) * y
  have hz2 : z ^ 2 = 0 := by
    have hsq : z ^ 2 = ((p ^ 2 * y ^ 2 : ℕ) : ZMod (p ^ 2)) := by
      dsimp [z]
      push_cast
      ring
    rw [hsq, ZMod.natCast_eq_zero_iff]
    exact dvd_mul_right _ _
  have hxcast : (x : ZMod (p ^ 2)) = 1 + z := by
    dsimp [z]
    rw [hxeq]
    push_cast
    rfl
  rw [dicksonExp_def, Nat.cast_sum]
  simp_rw [Nat.cast_pow]
  have hsum : (∑ t ∈ Finset.range p, (x : ZMod (p ^ 2)) ^ t) =
      (p : ZMod (p ^ 2)) + ((∑ t ∈ Finset.range p, t : ℕ) : ZMod (p ^ 2)) * z := by
    calc
      ∑ t ∈ Finset.range p, (x : ZMod (p ^ 2)) ^ t
          = ∑ t ∈ Finset.range p, (1 + (t : ZMod (p ^ 2)) * z) := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [hxcast, one_add_pow_of_sq_eq_zero hz2 t]
      _ = ∑ _t ∈ Finset.range p, (1 : ZMod (p ^ 2)) +
            ∑ t ∈ Finset.range p, (t : ZMod (p ^ 2)) * z := Finset.sum_add_distrib
      _ = (p : ZMod (p ^ 2)) + ((∑ t ∈ Finset.range p, t : ℕ) : ZMod (p ^ 2)) * z := by
            simp [Finset.sum_mul, Nat.cast_sum]
  rw [hsum]
  have htail : ((∑ t ∈ Finset.range p, t : ℕ) : ZMod (p ^ 2)) * z = 0 := by
    have hdvd : p ^ 2 ∣ (∑ t ∈ Finset.range p, t) * (p * y) := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · have h4 : 4 ∣ x - 1 := hp2.resolve_left (by decide)
        obtain ⟨k, hk⟩ := h4
        have h2y : y = 2 * k := by omega
        rw [h2y, Finset.sum_range_succ, Finset.sum_range_one]
        refine ⟨k, ?_⟩
        ring
      · have h2dvd : 2 ∣ p - 1 := by omega
        obtain ⟨m, hm⟩ := h2dvd
        have hsum_id : ∑ t ∈ Finset.range p, t = p * m := by
          rw [Finset.sum_range_id, hm, Nat.mul_div_assoc _ (dvd_mul_right 2 m),
            Nat.mul_div_cancel_left _ (by decide)]
        rw [hsum_id]
        refine ⟨m * y, ?_⟩
        ring
    have hcast : ((∑ t ∈ Finset.range p, t : ℕ) : ZMod (p ^ 2)) * z =
        (((∑ t ∈ Finset.range p, t) * (p * y) : ℕ) : ZMod (p ^ 2)) := by
      dsimp [z]
      push_cast
      ring
    rw [hcast, ZMod.natCast_eq_zero_iff]
    exact hdvd
  rw [htail, add_zero]

private lemma prime_dvd_dicksonExp_prime_and_not_sq_dvd {p x : ℕ} (hp : p.Prime) (hx : 1 ≤ x)
    (hp1 : p ∣ x - 1) (hp2 : p ≠ 2 ∨ 4 ∣ x - 1) :
    p ∣ dicksonExp x p ∧ ¬ p ^ 2 ∣ dicksonExp x p := by
  have hzmod : (dicksonExp x p : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) :=
    dicksonExp_prime_zmod_sq hp hx hp1 hp2
  have hnot : ¬ p ^ 2 ∣ dicksonExp x p := by
    rw [← ZMod.natCast_eq_zero_iff, hzmod, ZMod.natCast_eq_zero_iff]
    intro h
    have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos h
    nlinarith [hp.two_le]
  have hdvd : p ∣ dicksonExp x p := by
    have hzmod_p : (dicksonExp x p : ZMod p) = 0 := by
      rw [dicksonExp_zmod_eq_of_dvd_sub_one hx hp1 p, ZMod.natCast_self]
    exact (ZMod.natCast_eq_zero_iff _ _).mp hzmod_p
  exact ⟨hdvd, hnot⟩

private lemma pow_dvd_dicksonExp_iff_aux {q p : ℕ} (hq : 2 ≤ q) (hp : p.Prime) (hp1 : p ∣ q - 1)
    (hp2 : p ≠ 2 ∨ 4 ∣ q - 1) :
    ∀ d : ℕ, 1 ≤ d → ∀ k : ℕ, p ^ k ∣ dicksonExp q d ↔ p ^ k ∣ d := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd k
    by_cases hpd : p ∣ d
    · obtain ⟨m, hm_eq⟩ := hpd
      have hm_pos : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · simp at hm_eq; omega
        · exact hm0
      have hm_lt : m < d := by
        calc
          m < 2 * m := by omega
          _ ≤ p * m := Nat.mul_le_mul_right m hp.two_le
          _ = d := hm_eq.symm
      have hq1 : 1 ≤ q := le_trans (by decide) hq
      have hqm1 : 1 ≤ q ^ m := Nat.one_le_pow _ _ hq1
      have hqm_p : p ∣ q ^ m - 1 := by
        have hcast : ((q ^ m : ℕ) : ZMod p) = 1 := by
          have hq_z : (q : ZMod p) = 1 := by
            obtain ⟨y, hy⟩ := hp1
            have hqeq : q = 1 + p * y := by omega
            rw [hqeq]
            simp
          push_cast [hq_z]
          simp
        have hsub_z : ((q ^ m - 1 : ℕ) : ZMod p) = 0 := by
          rw [Nat.cast_sub hqm1, hcast, Nat.cast_one, sub_self]
        exact (ZMod.natCast_eq_zero_iff _ _).mp hsub_z
      have hqm_p2 : p ≠ 2 ∨ 4 ∣ q ^ m - 1 := by
        rcases hp2 with hne2 | h4
        · exact Or.inl hne2
        · refine Or.inr ?_
          have hq_z4 : (q : ZMod 4) = 1 := by
            obtain ⟨y, hy⟩ := h4
            have hqeq : q = 1 + 4 * y := by omega
            have h40 : (4 : ZMod 4) = 0 := by decide
            rw [hqeq]
            push_cast
            rw [h40, zero_mul, add_zero]
          have hcast4 : ((q ^ m : ℕ) : ZMod 4) = 1 := by
            push_cast [hq_z4]
            simp
          have hsub4 : ((q ^ m - 1 : ℕ) : ZMod 4) = 0 := by
            rw [Nat.cast_sub hqm1, hcast4, Nat.cast_one, sub_self]
          exact (ZMod.natCast_eq_zero_iff _ _).mp hsub4
      obtain ⟨hB_dvd, hB_not⟩ := prime_dvd_dicksonExp_prime_and_not_sq_dvd hp hqm1 hqm_p hqm_p2
      obtain ⟨c, hc⟩ := hB_dvd
      have hnc : ¬ p ∣ c := by
        intro hpc
        apply hB_not
        obtain ⟨u, rfl⟩ := hpc
        rw [hc]
        refine ⟨u, ?_⟩
        ring
      cases k with
      | zero => simp
      | succ k =>
        have hcop : Nat.Coprime (p ^ k) c := (hp.coprime_iff_not_dvd.mpr hnc).pow_left k
        have hmul_eq : dicksonExp q d = dicksonExp q m * dicksonExp (q ^ m) p := by
          rw [hm_eq, mul_comm p m, dicksonExp_mul]
        have hlhs : p ^ (k + 1) ∣ dicksonExp q d ↔ p ^ k ∣ dicksonExp q m := by
          rw [hmul_eq, hc, pow_succ']
          have h1 : p * p ^ k ∣ dicksonExp q m * (p * c) ↔
              p * p ^ k ∣ p * (dicksonExp q m * c) := by
            rw [mul_left_comm]
          rw [h1, Nat.mul_dvd_mul_iff_left hp.pos, hcop.dvd_mul_right]
        have hrhs : p ^ (k + 1) ∣ d ↔ p ^ k ∣ m := by
          rw [hm_eq, pow_succ', Nat.mul_dvd_mul_iff_left hp.pos]
        rw [hlhs, hrhs]
        exact ih m hm_lt hm_pos k
    · have hnpd : ¬ p ∣ dicksonExp q d := by
        rw [← ZMod.natCast_eq_zero_iff, dicksonExp_zmod_eq_of_dvd_sub_one (by omega) hp1 d,
          ZMod.natCast_eq_zero_iff]
        exact hpd
      cases k with
      | zero => simp
      | succ k =>
        have h1 : ¬ p ^ (k + 1) ∣ dicksonExp q d :=
          fun h ↦ hnpd (dvd_trans (dvd_pow_self p (Nat.succ_ne_zero k)) h)
        have h2 : ¬ p ^ (k + 1) ∣ d :=
          fun h ↦ hpd (dvd_trans (dvd_pow_self p (Nat.succ_ne_zero k)) h)
        simp [h1, h2]

/-- Sharp `p`-adic prime-power divisibility for `dicksonExp q d`: for a Dickson pair `(q, n)`
and a prime `p ∣ n` with `p ≠ 2` or `4 ∣ q - 1`, `p ^ k ∣ dicksonExp q d ↔ p ^ k ∣ d` for all
`d ≥ 1` and `k : ℕ`. -/
theorem pow_dvd_dicksonExp_iff_of_odd_or_four_dvd {q n p k d : ℕ} (hqn : IsDicksonPair q n)
    (hp : p.Prime) (hpn : p ∣ n) (hp2 : p ≠ 2 ∨ 4 ∣ q - 1) (hd : 1 ≤ d) :
    p ^ k ∣ dicksonExp q d ↔ p ^ k ∣ d :=
  pow_dvd_dicksonExp_iff_aux hqn.two_le hp (hqn.prime_dvd_sub_one hp hpn) hp2 d hd k

/-- Prime divisibility equivalence for `dicksonExp`: for every prime `p ∣ n` and any `d : ℕ`,
`p ∣ dicksonExp q d ↔ p ∣ d`. -/
theorem dvd_dicksonExp_prime_iff {q n p : ℕ} (hqn : IsDicksonPair q n) (hp : p.Prime)
    (hpn : p ∣ n) (d : ℕ) : p ∣ dicksonExp q d ↔ p ∣ d := by
  rw [← ZMod.natCast_eq_zero_iff,
    dicksonExp_zmod_eq_of_dvd_sub_one hqn.one_le_base (hqn.prime_dvd_sub_one hp hpn) d,
    ZMod.natCast_eq_zero_iff]

/-- Prime-power divisibility equivalence for `dicksonExp`: for any Dickson pair `(q, n)`, prime
`p`, exponent `k` with `p ^ k ∣ n`, and `d ≥ 1`, `p ^ k ∣ dicksonExp q d ↔ p ^ k ∣ d`. -/
theorem pow_dvd_dicksonExp_iff {q n p k d : ℕ} (hqn : IsDicksonPair q n) (hp : p.Prime)
    (hpk : p ^ k ∣ n) (hd : 1 ≤ d) : p ^ k ∣ dicksonExp q d ↔ p ^ k ∣ d := by
  rcases k with _ | _ | k
  · simp
  · simpa using dvd_dicksonExp_prime_iff hqn hp (by simpa using hpk) d
  · have hpn : p ∣ n := dvd_trans (dvd_pow_self p (by omega)) hpk
    have hp2 : p ≠ 2 ∨ 4 ∣ q - 1 := by
      by_cases hp_eq : p = 2
      · subst hp_eq
        refine Or.inr (hqn.four_dvd_sub_one ?_)
        exact dvd_trans ⟨2 ^ k, by ring⟩ hpk
      · exact Or.inl hp_eq
    exact pow_dvd_dicksonExp_iff_of_odd_or_four_dvd hqn hp hpn hp2 hd

/-- Sharpness witness for `pow_dvd_dicksonExp_iff` and
`pow_dvd_dicksonExp_iff_of_odd_or_four_dvd`: at the Dickson pair `(3, 2)` and prime `p = 2 ∣ 2`
(where `4 ∤ 3 - 1`), one has `2 ^ 2 ∣ dicksonExp 3 2` even though `¬ 2 ^ 2 ∣ 2`. -/
theorem not_pow_dvd_dicksonExp_iff_three_two :
    IsDicksonPair 3 2 ∧ Nat.Prime 2 ∧ 2 ∣ 2 ∧ 1 ≤ 2 ∧ ¬ (2 ^ 2 ∣ dicksonExp 3 2 ↔ 2 ^ 2 ∣ 2) := by
  refine ⟨dicksonPair_three_two, Nat.prime_two, dvd_rfl, by decide, ?_⟩
  decide

/-- Divisibility equivalence for a Dickson pair `(q, n)`: for every `d ≥ 1`,
`n ∣ dicksonExp q d ↔ n ∣ d`. -/
theorem dvd_dicksonExp_iff {q n d : ℕ} (hqn : IsDicksonPair q n) (hd : 1 ≤ d) :
    n ∣ dicksonExp q d ↔ n ∣ d := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  refine ⟨fun h p k hp hpk ↦ (pow_dvd_dicksonExp_iff hqn hp hpk hd).mp (h p k hp hpk),
    fun h p k hp hpk ↦ (pow_dvd_dicksonExp_iff hqn hp hpk hd).mpr (h p k hp hpk)⟩

/-- For any Dickson pair `(q, n)`, `n ∣ dicksonExp q n`. -/
theorem dvd_dicksonExp_self {q n : ℕ} (hqn : IsDicksonPair q n) : n ∣ dicksonExp q n :=
  (dvd_dicksonExp_iff hqn hqn.one_le).mpr dvd_rfl

/-- For any Dickson pair `(q, n)` and `k : ℕ`, `n ∣ dicksonExp q (n * k)`. -/
theorem dvd_dicksonExp_mul {q n : ℕ} (hqn : IsDicksonPair q n) (k : ℕ) :
    n ∣ dicksonExp q (n * k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [dvd_dicksonExp_iff hqn (Nat.mul_pos hqn.pos (Nat.pos_of_ne_zero hk))]
    exact dvd_mul_right n k

/-- In `ZMod n`, `dicksonExp q n` vanishes for any Dickson pair `(q, n)`. -/
theorem dicksonExp_zmod_self {q n : ℕ} (hqn : IsDicksonPair q n) :
    (dicksonExp q n : ZMod n) = 0 :=
  (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_dicksonExp_self hqn)

/-- For any Dickson pair `(q, n)`, `(q : ZMod n) ^ n = 1`. -/
theorem pow_self_zmod_eq_one {q n : ℕ} (hqn : IsDicksonPair q n) :
    (q : ZMod n) ^ n = 1 := by
  have h1 : 1 ≤ q ^ n := Nat.one_le_pow _ _ hqn.one_le_base
  have hqpow : q ^ n = 1 + (q - 1) * dicksonExp q n := by
    rw [sub_one_mul_dicksonExp q n hqn.one_le_base]
    omega
  rw [← Nat.cast_pow, hqpow]
  push_cast
  rw [dicksonExp_zmod_self hqn, mul_zero, add_zero]

/-- Modular addition identity for `dicksonExp` in `ZMod n`. -/
theorem dicksonExp_add_zmod (q n a b : ℕ) :
    (dicksonExp q (a + b) : ZMod n) =
      (dicksonExp q a : ZMod n) + (q : ZMod n) ^ a * (dicksonExp q b : ZMod n) := by
  rw [dicksonExp_add]
  push_cast
  rfl

/-- In `ZMod n`, `dicksonExp q a` depends only on `a % n` for any Dickson pair `(q, n)`. -/
theorem dicksonExp_mod_zmod {q n : ℕ} (hqn : IsDicksonPair q n) (a : ℕ) :
    (dicksonExp q (a % n) : ZMod n) = (dicksonExp q a : ZMod n) := by
  conv_rhs => rw [← Nat.mod_add_div a n]
  rw [dicksonExp_add_zmod]
  have hdvd : (dicksonExp q (n * (a / n)) : ZMod n) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_dicksonExp_mul hqn (a / n))
  rw [hdvd, mul_zero, add_zero]

/-- For any Dickson pair `(q, n)`, the map `r ↦ (dicksonExp q r.val : ZMod n)` is a bijection
from `Fin n` onto `ZMod n`. -/
theorem bijective_dicksonExp {q n : ℕ} (hqn : IsDicksonPair q n) :
    Function.Bijective (fun r : Fin n ↦ (dicksonExp q r.val : ZMod n)) := by
  have hne : NeZero n := hqn.neZero
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun r₁ r₂ h ↦ ?_, by simp [ZMod.card]⟩
  wlog hle : r₁.val ≤ r₂.val generalizing r₁ r₂
  · exact (this r₂ r₁ h.symm (le_of_not_ge hle)).symm
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  have hsum : (dicksonExp q r₂.val : ZMod n) =
      (dicksonExp q r₁.val : ZMod n) + (q : ZMod n) ^ r₁.val * (dicksonExp q d : ZMod n) := by
    rw [hd, dicksonExp_add_zmod]
  dsimp only at h
  rw [hsum] at h
  have hzero : ((q ^ r₁.val * dicksonExp q d : ℕ) : ZMod n) = 0 := by
    push_cast
    exact add_eq_left.mp h.symm
  have hdvd_mul : n ∣ q ^ r₁.val * dicksonExp q d := (ZMod.natCast_eq_zero_iff _ _).mp hzero
  have hdvd_d : n ∣ dicksonExp q d :=
    (hqn.coprime.pow_left r₁.val).symm.dvd_of_dvd_mul_left hdvd_mul
  rcases eq_or_ne d 0 with rfl | hd0
  · exact Fin.ext (by omega)
  · have hnd : n ∣ d := (dvd_dicksonExp_iff hqn (Nat.one_le_iff_ne_zero.mpr hd0)).mp hdvd_d
    have hnle : n ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hnd
    omega

/-- The canonical bijection `Fin n ≃ ZMod n` sending `r` to `(dicksonExp q r.val : ZMod n)`
for any Dickson pair `(q, n)`. -/
noncomputable def dicksonExpEquiv (q n : ℕ) (hqn : IsDicksonPair q n) : Fin n ≃ ZMod n :=
  Equiv.ofBijective (fun r : Fin n ↦ (dicksonExp q r.val : ZMod n)) (bijective_dicksonExp hqn)

/-- Definitional formula for `Nearring.dicksonExpEquiv`. -/
theorem dicksonExpEquiv_def (q n : ℕ) (hqn : IsDicksonPair q n) :
    dicksonExpEquiv q n hqn =
      Equiv.ofBijective (fun r : Fin n ↦ (dicksonExp q r.val : ZMod n))
        (bijective_dicksonExp hqn) := by
  rw [dicksonExpEquiv]

/-- Inverse Dickson exponent map `ZMod n → Fin n` sending `x : ZMod n` to the unique `r : Fin n`
satisfying `(dicksonExp q r.val : ZMod n) = x`. -/
noncomputable def dicksonLog (q n : ℕ) (hqn : IsDicksonPair q n) (x : ZMod n) : Fin n :=
  (dicksonExpEquiv q n hqn).symm x

/-- Definitional formula for `Nearring.dicksonLog`. -/
theorem dicksonLog_def (q n : ℕ) (hqn : IsDicksonPair q n) (x : ZMod n) :
    dicksonLog q n hqn x = (dicksonExpEquiv q n hqn).symm x := by
  rw [dicksonLog]

/-- Evaluation of `dicksonExpEquiv q n hqn` at `r : Fin n`. -/
@[simp, grind =]
theorem dicksonExpEquiv_apply (q n : ℕ) (hqn : IsDicksonPair q n) (r : Fin n) :
    dicksonExpEquiv q n hqn r = (dicksonExp q r.val : ZMod n) := by
  rw [dicksonExpEquiv, Equiv.ofBijective_apply]

/-- Evaluation of `(dicksonExpEquiv q n hqn).symm` at `x : ZMod n`. -/
@[simp, grind =]
theorem dicksonExpEquiv_symm_apply (q n : ℕ) (hqn : IsDicksonPair q n) (x : ZMod n) :
    (dicksonExpEquiv q n hqn).symm x = dicksonLog q n hqn x := by
  rw [dicksonLog]

/-- Evaluating `dicksonExp q` at `(dicksonLog q n hqn x).val` recovers `x` in `ZMod n`. -/
@[simp, grind =]
theorem dicksonExp_dicksonLog (q n : ℕ) (hqn : IsDicksonPair q n) (x : ZMod n) :
    (dicksonExp q (dicksonLog q n hqn x).val : ZMod n) = x :=
  (dicksonExpEquiv q n hqn).apply_symm_apply x

/-- Applying `dicksonLog q n hqn` to `(dicksonExp q r.val : ZMod n)` recovers `r : Fin n`. -/
@[simp, grind =]
theorem dicksonLog_dicksonExp (q n : ℕ) (hqn : IsDicksonPair q n) (r : Fin n) :
    dicksonLog q n hqn (dicksonExp q r.val : ZMod n) = r :=
  (dicksonExpEquiv q n hqn).symm_apply_apply r

/-- `dicksonLog q n hqn 0` has value `0`. -/
theorem dicksonLog_zero_val {q n : ℕ} (hqn : IsDicksonPair q n) :
    (dicksonLog q n hqn 0).val = 0 := by
  have h : dicksonLog q n hqn 0 = ⟨0, hqn.pos⟩ := by
    simpa using dicksonLog_dicksonExp q n hqn ⟨0, hqn.pos⟩
  simp [h]

/-- `dicksonLog q n hqn 0 = 0` in `Fin n`. -/
@[simp, grind =]
theorem dicksonLog_zero {q n : ℕ} (hqn : IsDicksonPair q n) [NeZero n] :
    dicksonLog q n hqn 0 = 0 :=
  Fin.ext (dicksonLog_zero_val hqn)

/-- Coupling addition identity for `dicksonLog` in `Fin n`:
`dicksonLog q n hqn (x + (q : ZMod n) ^ (dicksonLog q n hqn x).val * y) =
  dicksonLog q n hqn x + dicksonLog q n hqn y`. -/
theorem dicksonLog_add_mul_pow {q n : ℕ} (hqn : IsDicksonPair q n) (x y : ZMod n) :
    dicksonLog q n hqn (x + (q : ZMod n) ^ (dicksonLog q n hqn x).val * y) =
      dicksonLog q n hqn x + dicksonLog q n hqn y := by
  let a := dicksonLog q n hqn x
  let b := dicksonLog q n hqn y
  have hxy : x + (q : ZMod n) ^ a.val * y = (dicksonExp q (a + b).val : ZMod n) := by
    rw [Fin.val_add, dicksonExp_mod_zmod hqn, dicksonExp_add_zmod]
    simp [a, b]
  rw [hxy, dicksonLog_dicksonExp]

/-- Coupling negation identity for `dicksonLog`:
`dicksonLog q n hqn (-((q : ZMod n) ^ (n - (dicksonLog q n hqn x).val) * x)) =
  -(dicksonLog q n hqn x)`. -/
theorem dicksonLog_neg_mul_pow {q n : ℕ} (hqn : IsDicksonPair q n) [NeZero n] (x : ZMod n) :
    dicksonLog q n hqn (-((q : ZMod n) ^ (n - (dicksonLog q n hqn x).val) * x)) =
      -(dicksonLog q n hqn x) := by
  let r := dicksonLog q n hqn x
  have hsum_val : r.val + (n - r.val) = n := Nat.add_sub_of_le r.isLt.le
  have hadd0 : (dicksonExp q r.val : ZMod n) +
      (q : ZMod n) ^ r.val * (dicksonExp q (n - r.val) : ZMod n) = 0 := by
    rw [← dicksonExp_add_zmod, hsum_val, dicksonExp_zmod_self hqn]
  have hpow1 : (q : ZMod n) ^ (n - r.val) * (q : ZMod n) ^ r.val = 1 := by
    rw [← pow_add, add_comm (n - r.val) r.val, hsum_val, pow_self_zmod_eq_one hqn]
  have heq : -((q : ZMod n) ^ (n - r.val) * x) = (dicksonExp q (n - r.val) : ZMod n) := by
    have hmul := congrArg (fun z : ZMod n ↦ (q : ZMod n) ^ (n - r.val) * z) hadd0
    simp only [mul_add, mul_zero] at hmul
    rw [← mul_assoc, hpow1, one_mul] at hmul
    change (q : ZMod n) ^ (n - r.val) * (dicksonExp q r.val : ZMod n) +
        (dicksonExp q (n - r.val) : ZMod n) = 0 at hmul
    have hx : (dicksonExp q r.val : ZMod n) = x := dicksonExp_dicksonLog q n hqn x
    rw [hx] at hmul
    exact (eq_neg_of_add_eq_zero_right hmul).symm
  have hmod : ((n - r.val) % n) = (-r).val := by
    by_cases hr0 : r.val = 0
    · have hr : r = 0 := Fin.ext hr0
      simp [hr]
    · rw [Fin.val_neg', Nat.mod_eq_of_lt (Nat.sub_lt hqn.pos (Nat.pos_of_ne_zero hr0))]
  rw [heq, ← dicksonExp_mod_zmod hqn (n - r.val), hmod, dicksonLog_dicksonExp]

end DicksonArithmetic

section FiniteFieldFrobenius

/-- If a finite field `F` has cardinality `q ^ n` with `1 ≤ n`, then `q` is a power of
`ringChar F`. -/
theorem exists_eq_pow_ringChar_of_card_eq {F : Type*} [Field F] [Fintype F] {q n : ℕ}
    (hn : 1 ≤ n) (hcard : Fintype.card F = q ^ n) :
    ∃ k : ℕ, q = ringChar F ^ k := by
  obtain ⟨m, hp, hm⟩ := FiniteField.card F (ringChar F)
  have hdvd : q ∣ ringChar F ^ (m : ℕ) := by
    rw [← hm, hcard]
    exact dvd_pow_self q (by omega)
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  exact ⟨k, hk⟩

/-- In a finite field `F` of cardinality `q ^ n` with `1 ≤ n`, raising to `q ^ r` distributes over
addition. -/
theorem add_pow_pow_of_card_eq {F : Type*} [Field F] [Fintype F] {q n : ℕ}
    (hn : 1 ≤ n) (hcard : Fintype.card F = q ^ n) (r : ℕ) (y z : F) :
    (y + z) ^ (q ^ r) = y ^ (q ^ r) + z ^ (q ^ r) := by
  obtain ⟨k, hk⟩ := exists_eq_pow_ringChar_of_card_eq hn hcard
  have hprime : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  rw [hk, ← pow_mul]
  exact add_pow_char_pow y z (ringChar F) (k * r)

/-- In a finite field `F` of cardinality `q ^ n`, every element satisfies `y ^ (q ^ n) = y`. -/
theorem pow_pow_card_eq_self {F : Type*} [Field F] [Fintype F] {q n : ℕ}
    (hcard : Fintype.card F = q ^ n) (y : F) :
    y ^ (q ^ n) = y := by
  rw [← hcard]
  exact FiniteField.pow_card y

/-- In a finite field `F` of cardinality `q ^ n`, every element satisfies
`y ^ (q ^ (n * t)) = y`. -/
theorem pow_pow_mul_eq_self {F : Type*} [Field F] [Fintype F] {q n : ℕ}
    (hcard : Fintype.card F = q ^ n) (t : ℕ) (y : F) :
    y ^ (q ^ (n * t)) = y := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, pow_add, pow_mul, ih, pow_pow_card_eq_self hcard]

/-- In a finite field `F` of cardinality `q ^ n`, `y ^ (q ^ a)` depends only on `a % n`. -/
theorem pow_pow_mod_eq_pow_pow {F : Type*} [Field F] [Fintype F] {q n : ℕ}
    (hcard : Fintype.card F = q ^ n) (a : ℕ) (y : F) :
    y ^ (q ^ (a % n)) = y ^ (q ^ a) := by
  conv_rhs => rw [← Nat.mod_add_div a n]
  rw [pow_add, mul_comm (q ^ (a % n)), pow_mul, pow_pow_mul_eq_self hcard]

end FiniteFieldFrobenius

end Nearring
