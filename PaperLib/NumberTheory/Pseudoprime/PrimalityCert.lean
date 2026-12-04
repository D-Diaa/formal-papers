module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Lucas Primality Certificates and Fast Computable Jacobi Evaluation

This module develops Lucas's primality theorem (1876) in both `ZMod` and Lean core's
kernel-friendly binary modular exponentiation `Nat.powMod` forms, a Pratt-style certificate
checker backed by computable prime-factor stripping, and a public kernel-computable Jacobi symbol
evaluator verified against Mathlib's `jacobiSym`.

## Main declarations

- `PaperLib.Nat.prime_of_lucas`, `PaperLib.Nat.prime_of_lucas_powMod`: Lucas's primality criterion
  for $p > 1$ in `ZMod p` and `Nat.powMod` forms.
- `PaperLib.Nat.stripFactor`, `PaperLib.Nat.stripFactor_def`, `PaperLib.Nat.stripFactor_dvd`,
  `PaperLib.Nat.stripFactor_ne_zero`, `PaperLib.Nat.not_dvd_stripFactor`,
  `PaperLib.Nat.prime_dvd_stripFactor`, `PaperLib.Nat.prime_dvd_stripFactor_iff`: computable
  repeated prime-factor stripping with soundness lemmas.
- `PaperLib.Nat.stripFactors`, `PaperLib.Nat.stripFactors_def`,
  `PaperLib.Nat.mem_of_prime_dvd_of_stripFactors_eq_one`: list-based prime-factor stripping and
  completeness of the stripped prime list when the residue reduces to `1`.
- `PaperLib.Nat.checkLucasCert`, `PaperLib.Nat.checkLucasCert_def`,
  `PaperLib.Nat.checkLucasCert_eq_true_iff`, `PaperLib.Nat.prime_of_checkLucasCert`,
  `PaperLib.Nat.checkLucasCertList`, `PaperLib.Nat.checkLucasCertList_def`,
  `PaperLib.Nat.checkLucasCertList_eq_true_iff`, `PaperLib.Nat.primes_of_checkLucasCertList`:
  decidable Lucas certificate checkers and soundness theorems.
- `PaperLib.Nat.evalJacobiAux`, `PaperLib.Nat.evalJacobiAux_def`, `PaperLib.Nat.evalJacobi`,
  `PaperLib.Nat.evalJacobi_def`, `PaperLib.Nat.evalJacobiAux_eq_jacobiSym`,
  `PaperLib.Nat.evalJacobi_eq_jacobiSym`, `PaperLib.Nat.jacobiSym_list_prod_right`,
  `PaperLib.Nat.jacobiSym_mod_right_eval`: kernel-computable quadratic reciprocity evaluator for
  the Jacobi symbol with list-product and right-modulus lemmas.
- Positive, negative, and sharpness witnesses (`PaperLib.Nat.prime_7162849_of_lucas`,
  `PaperLib.Nat.checkLucasCert_15_false`, `PaperLib.Nat.checkLucasCert_561_false`,
  `PaperLib.Nat.checkLucasCertList_small_true`, `PaperLib.Nat.checkLucasCertList_small_false`,
  `PaperLib.Nat.evalJacobi_17_7162849`, `PaperLib.Nat.jacobiSym_17_7162849`,
  `PaperLib.Nat.evalJacobi_3_7`, `PaperLib.Nat.evalJacobi_2_5`, `PaperLib.Nat.evalJacobi_6_15`,
  `PaperLib.Nat.lucas_missing_factor_sharp`).
-/

public section

namespace PaperLib.Nat

/-! ### 1. Lucas's Primality Theorem and Computable Certificates -/

section Lucas

private lemma powMod_eq_one_iff_zmod {p a e : ℕ} (hp : 1 < p) :
    Nat.powMod a e p = 1 ↔ (a : ZMod p) ^ e = 1 := by
  have : NeZero p := ⟨by omega⟩
  rw [Nat.powMod_def, ← Nat.cast_pow (α := ZMod p)]
  have h1 : (1 : ZMod p) = ((1 : ℕ) : ZMod p) := Nat.cast_one.symm
  rw [h1, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp]

/-- **Lucas's primality theorem (1876)**: if $p > 1$ and there exists $a \in \mathbb{Z}/p\mathbb{Z}$
satisfying $a^{p - 1} = 1$ while $a^{(p - 1)/q} \ne 1$ for every prime factor $q \mid p - 1$, then
$p$ is prime. -/
theorem prime_of_lucas {p a : ℕ} (hp : 1 < p) (ha : (a : ZMod p) ^ (p - 1) = 1)
    (hq : ∀ q : ℕ, q.Prime → q ∣ p - 1 → (a : ZMod p) ^ ((p - 1) / q) ≠ 1) :
    p.Prime := by
  have : NeZero p := ⟨by omega⟩
  rw [Nat.prime_iff_card_units]
  apply (Nat.card_units_zmod_lt_sub_one hp).antisymm
  have hmul : (a : ZMod p) * (a : ZMod p) ^ (p - 2) = 1 := by
    calc
      (a : ZMod p) * (a : ZMod p) ^ (p - 2)
        = (a : ZMod p) ^ 1 * (a : ZMod p) ^ (p - 2) := by rw [pow_one]
      _ = (a : ZMod p) ^ (1 + (p - 2)) := (pow_add (a : ZMod p) 1 (p - 2)).symm
      _ = (a : ZMod p) ^ (p - 1) := by rw [show 1 + (p - 2) = p - 1 by omega]
      _ = 1 := ha
  let a' : (ZMod p)ˣ := Units.mkOfMulEqOne (a : ZMod p) ((a : ZMod p) ^ (p - 2)) hmul
  calc
    p - 1 = orderOf (a : ZMod p) := (orderOf_eq_of_pow_and_pow_div_prime ha hq).symm
    _ = orderOf a' := orderOf_injective (Units.coeHom _) Units.val_injective a'
    _ ≤ Fintype.card (ZMod p)ˣ := orderOf_le_card_univ

/-- Lucas's primality theorem stated directly via `Nat.powMod`: if $p > 1$,
`Nat.powMod a (p - 1) p = 1`, and `Nat.powMod a ((p - 1) / q) p ≠ 1` for every prime
$q \mid p - 1$, then $p$ is prime. -/
theorem prime_of_lucas_powMod {p a : ℕ} (hp : 1 < p)
    (ha : Nat.powMod a (p - 1) p = 1)
    (hq : ∀ q : ℕ, q.Prime → q ∣ p - 1 → Nat.powMod a ((p - 1) / q) p ≠ 1) :
    p.Prime := by
  refine prime_of_lucas hp ((powMod_eq_one_iff_zmod hp).mp ha) ?_
  intro q hqp hqd
  exact fun hpow ↦ hq q hqp hqd ((powMod_eq_one_iff_zmod hp).mpr hpow)

/-- Computable repeated division of `m` by `q` when `1 < q` and `m ≠ 0`. -/
@[expose, semireducible]
def stripFactor (m q : ℕ) : ℕ :=
  if 1 < q ∧ m ≠ 0 ∧ m % q = 0 then
    stripFactor (m / q) q
  else
    m
termination_by m
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero ‹1 < q ∧ m ≠ 0 ∧ m % q = 0›.2.1)
    ‹1 < q ∧ m ≠ 0 ∧ m % q = 0›.1

/-- Definitional unfolding of `PaperLib.Nat.stripFactor`. -/
theorem stripFactor_def (m q : ℕ) :
    stripFactor m q =
      if 1 < q ∧ m ≠ 0 ∧ m % q = 0 then stripFactor (m / q) q else m := by
  rw [stripFactor]

@[simp, grind =]
theorem stripFactor_zero_left (q : ℕ) : stripFactor 0 q = 0 := by
  rw [stripFactor_def]
  simp

@[simp, grind =]
theorem stripFactor_one_left (q : ℕ) : stripFactor 1 q = 1 := by
  rw [stripFactor_def]
  split_ifs with h
  · exfalso
    have h1 : 1 % q = 1 := Nat.mod_eq_of_lt h.1
    omega
  · rfl

@[simp, grind =]
theorem stripFactor_zero_right (m : ℕ) : stripFactor m 0 = m := by
  rw [stripFactor_def]
  simp

@[simp, grind =]
theorem stripFactor_one_right (m : ℕ) : stripFactor m 1 = m := by
  rw [stripFactor_def]
  simp

/-- When `q` does not divide `m`, `PaperLib.Nat.stripFactor m q` leaves `m` unchanged. -/
theorem stripFactor_of_not_dvd {m q : ℕ} (hq : ¬ q ∣ m) : stripFactor m q = m := by
  rw [stripFactor_def]
  split_ifs with h
  · exact absurd (Nat.dvd_of_mod_eq_zero h.2.2) hq
  · rfl

private lemma exists_pow_mul_stripFactor_eq (m q : ℕ) :
    ∃ k : ℕ, q ^ k * stripFactor m q = m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [stripFactor_def]
    split_ifs with h
    · obtain ⟨k, hk⟩ := ih (m / q) (Nat.div_lt_self (Nat.pos_of_ne_zero h.2.1) h.1)
      refine ⟨k + 1, ?_⟩
      calc
        q ^ (k + 1) * stripFactor (m / q) q = q * (q ^ k * stripFactor (m / q) q) := by ring
        _ = q * (m / q) := by rw [hk]
        _ = m := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h.2.2)
    · exact ⟨0, by simp⟩

/-- `PaperLib.Nat.stripFactor m q` divides `m`. -/
theorem stripFactor_dvd (m q : ℕ) : stripFactor m q ∣ m := by
  obtain ⟨k, hk⟩ := exists_pow_mul_stripFactor_eq m q
  exact ⟨q ^ k, by rw [mul_comm, hk]⟩

/-- If `m ≠ 0`, then `PaperLib.Nat.stripFactor m q ≠ 0`. -/
theorem stripFactor_ne_zero {m : ℕ} (hm : m ≠ 0) (q : ℕ) : stripFactor m q ≠ 0 := by
  obtain ⟨k, hk⟩ := exists_pow_mul_stripFactor_eq m q
  intro h0
  rw [h0, mul_zero] at hk
  exact hm hk.symm

/-- For `1 < q` and `m ≠ 0`, `q` does not divide `PaperLib.Nat.stripFactor m q`. -/
theorem not_dvd_stripFactor {m q : ℕ} (hq : 1 < q) (hm : m ≠ 0) :
    ¬ q ∣ stripFactor m q := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [stripFactor_def]
    split_ifs with h
    · have hdiv_pos : m / q ≠ 0 := by
        intro h0
        have hm_lt : m < q := Nat.div_eq_zero_iff.mp h0 |>.resolve_left (by omega)
        have hdvd := Nat.dvd_of_mod_eq_zero h.2.2
        exact hm (Nat.eq_zero_of_dvd_of_lt hdvd hm_lt)
      exact ih (m / q) (Nat.div_lt_self (Nat.pos_of_ne_zero hm) hq) hdiv_pos
    · intro hdvd
      exact h ⟨hq, hm, Nat.mod_eq_zero_of_dvd hdvd⟩

/-- If a prime `r` divides `m` and does not divide `q`, then `r` divides
`PaperLib.Nat.stripFactor m q`. -/
theorem prime_dvd_stripFactor {m q r : ℕ} (hr : r.Prime) (hrm : r ∣ m) (hrq : ¬ r ∣ q) :
    r ∣ stripFactor m q := by
  obtain ⟨k, hk⟩ := exists_pow_mul_stripFactor_eq m q
  rw [← hk] at hrm
  rcases hr.dvd_mul.mp hrm with hrqk | hrs
  · exact absurd (hr.dvd_of_dvd_pow hrqk) hrq
  · exact hrs

/-- Characterization of prime divisors of `PaperLib.Nat.stripFactor m q` when `m ≠ 0` and `q` is
prime. -/
theorem prime_dvd_stripFactor_iff {m q r : ℕ} (hm : m ≠ 0) (hq : q.Prime) (hr : r.Prime) :
    r ∣ stripFactor m q ↔ r ∣ m ∧ r ≠ q := by
  refine ⟨fun hd ↦ ⟨hd.trans (stripFactor_dvd m q), ?_⟩, fun ⟨hrm, hne⟩ ↦ ?_⟩
  · rintro rfl
    exact not_dvd_stripFactor hq.one_lt hm hd
  · exact prime_dvd_stripFactor hr hrm fun hqr ↦ hne ((hq.dvd_iff_eq hr.ne_one).mp hqr).symm

/-- Computable stripping of all factors from a list `qs` out of `m`. -/
@[expose]
def stripFactors (m : ℕ) (qs : List ℕ) : ℕ :=
  qs.foldl stripFactor m

/-- Definitional unfolding of `PaperLib.Nat.stripFactors`. -/
theorem stripFactors_def (m : ℕ) (qs : List ℕ) :
    stripFactors m qs = qs.foldl stripFactor m := rfl

@[simp, grind =]
theorem stripFactors_nil (m : ℕ) : stripFactors m [] = m := rfl

@[simp, grind =]
theorem stripFactors_cons (m q : ℕ) (qs : List ℕ) :
    stripFactors m (q :: qs) = stripFactors (stripFactor m q) qs := rfl

@[simp, grind =]
theorem stripFactors_zero_left (qs : List ℕ) : stripFactors 0 qs = 0 := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [ih]

@[simp, grind =]
theorem stripFactors_one_left (qs : List ℕ) : stripFactors 1 qs = 1 := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [ih]

/-- `PaperLib.Nat.stripFactors m qs` divides `m`. -/
theorem stripFactors_dvd (m : ℕ) (qs : List ℕ) : stripFactors m qs ∣ m := by
  induction qs generalizing m with
  | nil => exact dvd_rfl
  | cons q qs ih => exact (ih (stripFactor m q)).trans (stripFactor_dvd m q)

/-- If `m ≠ 0`, then `PaperLib.Nat.stripFactors m qs ≠ 0`. -/
theorem stripFactors_ne_zero {m : ℕ} (hm : m ≠ 0) (qs : List ℕ) :
    stripFactors m qs ≠ 0 := by
  induction qs generalizing m with
  | nil => exact hm
  | cons q qs ih => exact ih (stripFactor_ne_zero hm q)

private lemma exists_dvd_of_prime_dvd_of_stripFactors_eq_one :
    ∀ {qs : List ℕ} {m : ℕ}, stripFactors m qs = 1 →
      m ≠ 0 ∧ ∀ q : ℕ, q.Prime → q ∣ m → ∃ p ∈ qs, 1 < p ∧ q ∣ p
  | [], m, h => by
    rw [stripFactors_nil] at h
    subst h
    exact ⟨one_ne_zero, fun q hq hqd ↦ absurd hqd hq.not_dvd_one⟩
  | p :: qs, m, h => by
    rw [stripFactors_cons] at h
    obtain ⟨hmp_ne0, hex⟩ := exists_dvd_of_prime_dvd_of_stripFactors_eq_one h
    have hm_ne0 : m ≠ 0 := by
      intro hm0
      subst hm0
      rw [stripFactor_zero_left] at hmp_ne0
      exact hmp_ne0 rfl
    refine ⟨hm_ne0, fun q hq hqm ↦ ?_⟩
    by_cases hp1 : 1 < p
    · by_cases hqp : q ∣ p
      · exact ⟨p, List.mem_cons_self, hp1, hqp⟩
      · obtain ⟨r, hr_mem, hr1, hqr⟩ := hex q hq (prime_dvd_stripFactor hq hqm hqp)
        exact ⟨r, List.mem_cons_of_mem p hr_mem, hr1, hqr⟩
    · have hsf_eq : stripFactor m p = m := by
        have hp_cases : p = 0 ∨ p = 1 := by omega
        rcases hp_cases with rfl | rfl <;> simp
      have hqm' : q ∣ stripFactor m p := by
        rw [hsf_eq]
        exact hqm
      obtain ⟨r, hr_mem, hr1, hqr⟩ := hex q hq hqm'
      exact ⟨r, List.mem_cons_of_mem p hr_mem, hr1, hqr⟩

/-- Soundness of `PaperLib.Nat.stripFactors`: if every element of `qs` is prime and
`stripFactors m qs = 1`, then `m ≠ 0` and every prime `q ∣ m` belongs to `qs`. -/
theorem mem_of_prime_dvd_of_stripFactors_eq_one {m : ℕ} {qs : List ℕ}
    (hqs : ∀ p ∈ qs, p.Prime) (h : stripFactors m qs = 1) :
    m ≠ 0 ∧ ∀ q : ℕ, q.Prime → q ∣ m → q ∈ qs := by
  obtain ⟨hm, hex⟩ := exists_dvd_of_prime_dvd_of_stripFactors_eq_one h
  refine ⟨hm, fun q hq hqm ↦ ?_⟩
  obtain ⟨p, hp_mem, _, hqp⟩ := hex q hq hqm
  have hqp_eq : q = p := ((hqs p hp_mem).dvd_iff_eq hq.ne_one).mp hqp |>.symm
  exact hqp_eq ▸ hp_mem

/-- Decidable Pratt-style certificate checker for Lucas's primality test on `p` with base `a`
and candidate prime-factor list `qs` of `p - 1`. -/
@[expose]
def checkLucasCert (qs : List ℕ) (p a : ℕ) : Bool :=
  decide (1 < p) && (stripFactors (p - 1) qs == 1) && (Nat.powMod a (p - 1) p == 1) &&
    qs.all (fun q ↦ (p - 1) % q != 0 || Nat.powMod a ((p - 1) / q) p != 1)

/-- Definitional unfolding of `PaperLib.Nat.checkLucasCert`. -/
theorem checkLucasCert_def (qs : List ℕ) (p a : ℕ) :
    checkLucasCert qs p a =
      (decide (1 < p) && (stripFactors (p - 1) qs == 1) && (Nat.powMod a (p - 1) p == 1) &&
        qs.all (fun q ↦ (p - 1) % q != 0 || Nat.powMod a ((p - 1) / q) p != 1)) := rfl

@[grind =]
theorem checkLucasCert_eq_true_iff (qs : List ℕ) (p a : ℕ) :
    checkLucasCert qs p a = true ↔
      1 < p ∧ stripFactors (p - 1) qs = 1 ∧ Nat.powMod a (p - 1) p = 1 ∧
        ∀ q ∈ qs, q ∣ p - 1 → Nat.powMod a ((p - 1) / q) p ≠ 1 := by
  simp only [checkLucasCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ← Nat.dvd_iff_mod_eq_zero,
    ← imp_iff_not_or, and_assoc]

/-- Soundness of `PaperLib.Nat.checkLucasCert`: if every element of `qs` is prime and
`checkLucasCert qs p a = true`, then `p` is prime. -/
theorem prime_of_checkLucasCert {qs : List ℕ} (hqs : ∀ q ∈ qs, q.Prime)
    {p a : ℕ} (h : checkLucasCert qs p a = true) : p.Prime := by
  obtain ⟨hp, hstrip, hpow, hq⟩ := (checkLucasCert_eq_true_iff qs p a).mp h
  have ⟨_, hmem⟩ := mem_of_prime_dvd_of_stripFactors_eq_one hqs hstrip
  exact prime_of_lucas_powMod hp hpow fun q hqp hqd ↦ hq q (hmem q hqp hqd) hqd

/-- Batch checker applying `PaperLib.Nat.checkLucasCert qs` to a list of `(p, a)` certificate
pairs. -/
@[expose]
def checkLucasCertList (qs : List ℕ) (certs : List (ℕ × ℕ)) : Bool :=
  certs.all (fun pa ↦ checkLucasCert qs pa.1 pa.2)

/-- Definitional unfolding of `PaperLib.Nat.checkLucasCertList`. -/
theorem checkLucasCertList_def (qs : List ℕ) (certs : List (ℕ × ℕ)) :
    checkLucasCertList qs certs = certs.all (fun pa ↦ checkLucasCert qs pa.1 pa.2) := rfl

@[grind =]
theorem checkLucasCertList_eq_true_iff (qs : List ℕ) (certs : List (ℕ × ℕ)) :
    checkLucasCertList qs certs = true ↔ ∀ pa ∈ certs, checkLucasCert qs pa.1 pa.2 = true := by
  simp [checkLucasCertList]

/-- Soundness of `PaperLib.Nat.checkLucasCertList`: if every element of `qs` is prime and
`checkLucasCertList qs certs = true`, then every certified first coordinate `pa.1` in `certs` is
prime. -/
theorem primes_of_checkLucasCertList {qs : List ℕ} (hqs : ∀ q ∈ qs, q.Prime)
    {certs : List (ℕ × ℕ)} (h : checkLucasCertList qs certs = true) :
    ∀ pa ∈ certs, pa.1.Prime := by
  rw [checkLucasCertList_eq_true_iff] at h
  exact fun pa hpa ↦ prime_of_checkLucasCert hqs (h pa hpa)

end Lucas

/-! ### 2. Kernel-Fast Verified Jacobi Evaluator -/

section Jacobi

/-- Auxiliary kernel-computable evaluator for the Jacobi symbol `J(a | b)` (negated when
`flip = true`) via quadratic reciprocity and dyadic extraction on `a > 0`. -/
@[expose, semireducible]
def evalJacobiAux (a b : ℕ) (flip : Bool) (ha0 : 0 < a) : ℤ :=
  if ha4 : a % 4 = 0 then
    evalJacobiAux (a / 4) b flip
      (Nat.div_pos (Nat.le_of_dvd ha0 (Nat.dvd_of_mod_eq_zero ha4)) (by decide))
  else if ha2 : a % 2 = 0 then
    evalJacobiAux (a / 2) b (Bool.xor (b % 8 == 3 || b % 8 == 5) flip)
      (Nat.div_pos (Nat.le_of_dvd ha0 (Nat.dvd_of_mod_eq_zero ha2)) (by decide))
  else if ha1 : a = 1 then
    if flip then -1 else 1
  else if hba : b % a = 0 then
    0
  else
    evalJacobiAux (b % a) a (Bool.xor (a % 4 == 3 && b % 4 == 3) flip) (Nat.pos_of_ne_zero hba)
termination_by a
decreasing_by
  · exact a.div_lt_self ha0 (by decide)
  · exact a.div_lt_self ha0 (by decide)
  · exact b.mod_lt ha0

/-- Definitional unfolding of `PaperLib.Nat.evalJacobiAux`. -/
theorem evalJacobiAux_def (a b : ℕ) (flip : Bool) (ha0 : 0 < a) :
    evalJacobiAux a b flip ha0 =
      if ha4 : a % 4 = 0 then
        evalJacobiAux (a / 4) b flip
          (Nat.div_pos (Nat.le_of_dvd ha0 (Nat.dvd_of_mod_eq_zero ha4)) (by decide))
      else if ha2 : a % 2 = 0 then
        evalJacobiAux (a / 2) b (Bool.xor (b % 8 == 3 || b % 8 == 5) flip)
          (Nat.div_pos (Nat.le_of_dvd ha0 (Nat.dvd_of_mod_eq_zero ha2)) (by decide))
      else if ha1 : a = 1 then
        if flip then -1 else 1
      else if hba : b % a = 0 then
        0
      else
        evalJacobiAux (b % a) a (Bool.xor (a % 4 == 3 && b % 4 == 3) flip)
          (Nat.pos_of_ne_zero hba) := by
  rw [evalJacobiAux]

/-- Public kernel-computable Jacobi symbol evaluator `J(a | b)` for `a b : ℕ`, reducing `b` to
odd by repeated halving and delegating to `PaperLib.Nat.evalJacobiAux`. -/
@[expose, semireducible]
def evalJacobi (a b : ℕ) : ℤ :=
  if b = 0 then
    1
  else if b % 2 = 0 then
    if a % 2 = 0 then
      0
    else
      evalJacobi a (b / 2)
  else if b = 1 then
    1
  else if hab : a % b = 0 then
    0
  else
    evalJacobiAux (a % b) b false (Nat.pos_of_ne_zero hab)
termination_by b
decreasing_by
  exact b.div_lt_self (Nat.pos_of_ne_zero ‹b ≠ 0›) (by decide)

/-- Definitional unfolding of `PaperLib.Nat.evalJacobi`. -/
theorem evalJacobi_def (a b : ℕ) :
    evalJacobi a b =
      if b = 0 then
        1
      else if b % 2 = 0 then
        if a % 2 = 0 then 0 else evalJacobi a (b / 2)
      else if b = 1 then
        1
      else if hab : a % b = 0 then
        0
      else
        evalJacobiAux (a % b) b false (Nat.pos_of_ne_zero hab) := by
  rw [evalJacobi]

/-- Agreement of `PaperLib.Nat.evalJacobiAux` with `jacobiSym` for odd denominators `b > 1`. -/
theorem evalJacobiAux_eq_jacobiSym {a b : ℕ} {flip : Bool} {ha0 : 0 < a}
    (hb2 : b % 2 = 1) (hb1 : 1 < b) :
    evalJacobiAux a b flip ha0 = if flip then -jacobiSym (a : ℤ) b else jacobiSym (a : ℤ) b := by
  induction a using Nat.strongRecOn generalizing b flip with
  | ind a ih =>
    rw [evalJacobiAux_def]
    split <;> rename_i ha4
    · rw [ih (a / 4) (a.div_lt_self ha0 (by decide)) hb2 hb1]
      simp only [Int.natCast_ediv, Nat.cast_ofNat,
        jacobiSym.div_four_left (a := (a : ℤ)) (by exact_mod_cast ha4) hb2]
    split <;> rename_i ha2
    · rw [ih (a / 2) (a.div_lt_self ha0 (by decide)) hb2 hb1]
      simp only [Int.natCast_ediv, Nat.cast_ofNat,
        ← jacobiSym.even_odd (a := (a : ℤ)) (by exact_mod_cast ha2) hb2]
      by_cases h3 : b % 8 = 3 <;> by_cases h5 : b % 8 = 5 <;> cases flip <;> simp [h3, h5]
    split <;> rename_i ha1
    · subst ha1
      simp
    split <;> rename_i hba
    · suffices jacobiSym (a : ℤ) b = 0 by simp [this]
      refine jacobiSym.eq_zero_iff.mpr ⟨by omega, ?_⟩
      rwa [Int.gcd_natCast_natCast, Nat.gcd_eq_left (Nat.dvd_of_mod_eq_zero hba)]
    · have ha_odd : a % 2 = 1 := by omega
      have ha_gt : 1 < a := lt_of_le_of_ne ha0 (Ne.symm ha1)
      rw [ih (b % a) (b.mod_lt ha0) ha_odd ha_gt]
      simp only [Int.natCast_mod, ← jacobiSym.mod_left (b : ℤ) a]
      rw [← jacobiSym.quadratic_reciprocity_if ha_odd hb2]
      by_cases ha3 : a % 4 = 3 <;> by_cases hb3 : b % 4 = 3 <;> cases flip <;> simp [ha3, hb3]

/-- Agreement of the kernel-computable evaluator `PaperLib.Nat.evalJacobi` with `jacobiSym`. -/
theorem evalJacobi_eq_jacobiSym (a b : ℕ) :
    evalJacobi a b = jacobiSym (a : ℤ) b := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    rw [evalJacobi_def]
    split <;> rename_i hb0
    · rw [hb0, jacobiSym.zero_right]
    split <;> rename_i hb2
    · split <;> rename_i ha2
      · refine (jacobiSym.eq_zero_iff.mpr ⟨hb0, ne_of_gt ?_⟩).symm
        rw [Int.gcd_natCast_natCast]
        refine Nat.le_of_dvd (Nat.gcd_pos_of_pos_right a (Nat.pos_of_ne_zero hb0)) ?_
        exact Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ha2) (Nat.dvd_of_mod_eq_zero hb2)
      · rw [ih (b / 2) (b.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide))]
        obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hb2
        have hk0 : k ≠ 0 := fun hk ↦ hb0 (mul_eq_zero_of_right 2 hk)
        rw [jacobiSym.mul_right' (a : ℤ) (by decide) hk0,
          Nat.mul_div_cancel_left k (by decide), jacobiSym.mod_left (a : ℤ) 2,
          ← Int.natCast_emod, show a % 2 = 1 by omega, Nat.cast_one,
          jacobiSym.one_left, one_mul]
    split <;> rename_i hb1
    · rw [hb1, jacobiSym.one_right]
    split <;> rename_i hab
    · rw [jacobiSym.mod_left (a : ℤ) b, ← Int.natCast_emod, hab, Nat.cast_zero,
        jacobiSym.zero_left (by omega)]
    · rw [evalJacobiAux_eq_jacobiSym (by omega) (by omega)]
      simp [jacobiSym.mod_left (a : ℤ) b]

@[simp, grind =]
theorem evalJacobi_zero_right (a : ℕ) : evalJacobi a 0 = 1 := by
  rw [evalJacobi_def]
  simp

@[simp, grind =]
theorem evalJacobi_one_right (a : ℕ) : evalJacobi a 1 = 1 := by
  rw [evalJacobi_def]
  simp

@[simp, grind =]
theorem evalJacobi_one_left (b : ℕ) : evalJacobi 1 b = 1 := by
  rw [evalJacobi_eq_jacobiSym, Nat.cast_one, jacobiSym.one_left]

@[simp, grind =]
theorem evalJacobi_zero_left {b : ℕ} (hb : 1 < b) : evalJacobi 0 b = 0 := by
  rw [evalJacobi_eq_jacobiSym, Nat.cast_zero, jacobiSym.zero_left hb]

/-- Multiplicativity of `jacobiSym` over a list product of nonzero denominators, expressed using
the computable evaluator `PaperLib.Nat.evalJacobi`. -/
theorem jacobiSym_list_prod_right {a : ℕ} {ps : List ℕ} (hps : ∀ p ∈ ps, p ≠ 0) :
    jacobiSym (a : ℤ) ps.prod = (ps.map (fun p ↦ evalJacobi a p)).prod := by
  rw [jacobiSym.list_prod_right hps]
  congr 1
  exact List.map_congr_left fun p _ ↦ (evalJacobi_eq_jacobiSym a p).symm

/-- Periodicity of `jacobiSym (a : ℤ) p` in the odd denominator `p` modulo `4 * a`, expressed
via `PaperLib.Nat.evalJacobi` for `a ≠ 0`. -/
theorem jacobiSym_mod_right_eval {a p : ℕ} (ha : a ≠ 0) (hp : Odd p) :
    jacobiSym (a : ℤ) p = evalJacobi a (p % (4 * a)) := by
  rw [evalJacobi_eq_jacobiSym]
  have hp' : Odd (p % (4 * a)) := hp.mod_even (Even.mul_right (by decide) a)
  obtain ⟨e, a', ha₁', ha₂⟩ := Nat.exists_eq_pow_mul_and_not_dvd ha 2 (by decide)
  have ha₁ : Odd a' := Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp ha₁')
  nth_rw 2 [ha₂]
  nth_rw 1 [ha₂]
  rw [Nat.cast_mul, jacobiSym.mul_left, jacobiSym.mul_left,
    jacobiSym.quadratic_reciprocity' ha₁ hp, jacobiSym.quadratic_reciprocity' ha₁ hp',
    Nat.cast_pow, jacobiSym.pow_left, jacobiSym.pow_left, Nat.cast_two,
    jacobiSym.at_two hp, jacobiSym.at_two hp']
  congr 1
  · rcases e with - | e
    · simp
    · rw [ZMod.χ₈_nat_mod_eight, ZMod.χ₈_nat_mod_eight (p % (4 * a)),
        Nat.mod_mod_of_dvd p ⟨2 ^ e * a', by rw [ha₂, Nat.pow_succ]; ring⟩]
  · congr 1
    · simp_rw [qrSign]
      rw [ZMod.χ₄_nat_mod_four, ZMod.χ₄_nat_mod_four (p % (4 * a)),
        Nat.mod_mod_of_dvd p (dvd_mul_right 4 a)]
    · rw [jacobiSym.mod_left (↑(p % (4 * a))) a', jacobiSym.mod_left (p : ℤ) a',
        Int.natCast_mod, Int.emod_emod_of_dvd (p : ℤ)]
      simp only [ha₂, Nat.cast_mul, ← mul_assoc]
      exact dvd_mul_left (a' : ℤ) _

end Jacobi

/-! ### 3. Positive, Negative, and Sharpness Witnesses -/

section Witnesses

/-- Positive Lucas primality witness: $7162849$ is prime, certified by
`PaperLib.Nat.checkLucasCert` with prime-factor list `[2, 3, 5, 7, 11, 13, 17, 19]` and base
$a = 13$. -/
theorem prime_7162849_of_lucas : (7162849 : ℕ).Prime := by
  refine prime_of_checkLucasCert (qs := [2, 3, 5, 7, 11, 13, 17, 19]) (a := 13) ?_ ?_
  · decide
  · rfl

/-- Negative witness for `PaperLib.Nat.checkLucasCert`: composite `15` is rejected with base `2`
and prime-factor list `[2, 3, 5]`. -/
theorem checkLucasCert_15_false : checkLucasCert [2, 3, 5] 15 2 = false := rfl

/-- Negative witness for `PaperLib.Nat.checkLucasCert`: the Carmichael number `561` is rejected
with base `2` and prime-factor list `[2, 3, 5]`. -/
theorem checkLucasCert_561_false : checkLucasCert [2, 3, 5] 561 2 = false := rfl

/-- Positive batch witness for `PaperLib.Nat.checkLucasCertList` certifying `13` and `7162849`. -/
theorem checkLucasCertList_small_true :
    checkLucasCertList [2, 3, 5, 7, 11, 13, 17, 19] [(13, 2), (7162849, 13)] = true := rfl

/-- Negative batch witness for `PaperLib.Nat.checkLucasCertList`: including composite `561` causes
rejection. -/
theorem checkLucasCertList_small_false :
    checkLucasCertList [2, 3, 5] [(13, 2), (561, 2)] = false := rfl

/-- Kernel-computable Jacobi witness: `PaperLib.Nat.evalJacobi 17 7162849 = 1`. -/
theorem evalJacobi_17_7162849 : evalJacobi 17 7162849 = 1 := rfl

/-- Agreement witness linking `PaperLib.Nat.evalJacobi 17 7162849` with `jacobiSym 17 7162849`. -/
theorem jacobiSym_17_7162849 : jacobiSym 17 7162849 = 1 := by
  rw [show (17 : ℤ) = ((17 : ℕ) : ℤ) from rfl, ← evalJacobi_eq_jacobiSym]
  exact evalJacobi_17_7162849

/-- Kernel-computable Jacobi sign-flip witness under quadratic reciprocity:
`PaperLib.Nat.evalJacobi 3 7 = -1`. -/
theorem evalJacobi_3_7 : evalJacobi 3 7 = -1 := rfl

/-- Kernel-computable Jacobi sign-flip witness for `a = 2` and `b ≡ 5 (mod 8)`:
`PaperLib.Nat.evalJacobi 2 5 = -1`. -/
theorem evalJacobi_2_5 : evalJacobi 2 5 = -1 := rfl

/-- Kernel-computable non-coprime Jacobi witness: `PaperLib.Nat.evalJacobi 6 15 = 0`. -/
theorem evalJacobi_6_15 : evalJacobi 6 15 = 0 := rfl

/-- Sharpness witness showing that omitting a prime factor `q ∣ p - 1` makes the Lucas condition
insufficient: at `p = 35` and `a = 6`, we have `1 < 35`, `(6 : ZMod 35) ^ 34 = 1`, and
`(6 : ZMod 35) ^ (34 / 2) ≠ 1`, yet `35` is composite because the prime factor `17 ∣ 34` is
unchecked. -/
theorem lucas_missing_factor_sharp :
    ∃ p a : ℕ, 1 < p ∧ (a : ZMod p) ^ (p - 1) = 1 ∧ (a : ZMod p) ^ ((p - 1) / 2) ≠ 1 ∧
      ¬ p.Prime := by
  refine ⟨35, 6, by decide, ?_, ?_, by decide⟩ <;> decide

end Witnesses

end PaperLib.Nat
