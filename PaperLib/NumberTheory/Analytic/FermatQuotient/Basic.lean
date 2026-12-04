module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.Supercongruence.MorleyCongruence

import PaperLib.NumberTheory.Analytic.ErdosTuran

/-!
# Integer and Modular Fermat Quotients, Eisenstein Identities, and Additive-Character Phases

This module develops the foundational arithmetic and harmonic analysis of integer, modular,
canonical-representative, and complex-exponential Fermat quotients:

1. **Integer Fermat quotients** (`PaperLib.Int.fermatQuotient`): exact divisibility
   $p \mid (n^{p-1} - 1)$ and $p\,Q_p(n) = n^{p-1} - 1$ for $p \nmid n$, compatibility bridges to
   the rational Fermat quotient `NumberTheory.fermatQuotientRat` and the $p$-adic Fermat quotient
   `PadicInt.fermatQuotient`, the twisted multiplicative $1$-cocycle identity, the second-order
   Taylor congruence $(a p + b)^{p-1} \equiv b^{p-1} - a p\,b^{p-2} \pmod{p^2}$ across all primes
   $p \ge 2$, and odd-prime parity $Q_p(-n) = Q_p(n)$.
2. **Modular Fermat quotients and Eisenstein's laws** (`PaperLib.ZMod.fermatQuotient`):
   compatibility with `PadicInt.fermatQuotientMod`, Eisenstein's logarithmic law
   $\overline{q}_p(m n) = \overline{q}_p(m) + \overline{q}_p(n)$, the uniform Taylor $p$-shift law
   $\overline{q}_p(a p + b) = \overline{q}_p(b) - \overline{a}\,\overline{b}^{-1}$,
   $p^2$-periodicity, odd-prime reflection $\overline{q}_p(p^2 - n) = \overline{q}_p(n)$ together
   with its dyadic failure $\overline{q}_2(3) \ne \overline{q}_2(1)$, fiber bijectivity over
   $\{0, \dots, p - 1\}$, and the universal non-Wieferich witness $\overline{q}_p(p + 1) = -1 \ne
   0$.
3. **Standard representatives and Fermat-quotient phases** (`PaperLib.Int.fermatQuotientRep`,
   `PaperLib.Int.fermatQuotientPhase`): canonical representatives $q_p(n) \in \{0, \dots, p - 1\}$,
   complete multiplicativity and $p^2$-periodicity of $\psi_{p,m}(n)$, linear $p$-shift phase
   twisting, vertical fiber cancellation $\sum_{a=0}^{p-1} \psi_{p,m}(a p + b) = 0$, and complete
   $p^2$-period vanishing $\sum_{n = X + 1}^{X + k p^2} \psi_{p,m}(n) = 0$ for $p \nmid m$.

## Main declarations

- `PaperLib.Int.fermatQuotient`, `PaperLib.Int.dvd_pow_sub_one_of_prime`,
  `PaperLib.Int.mul_fermatQuotient`, `PaperLib.Int.cast_fermatQuotient_eq_fermatQuotientRat`,
  `PaperLib.Int.cast_fermatQuotient_eq_padicInt`, `PaperLib.Int.fermatQuotient_mul`,
  `PaperLib.Int.fermatQuotient_mul_eq_add_mul_pow`,
  `PaperLib.Int.mul_prime_add_pow_pred_modEq_sq`, `PaperLib.Int.fermatQuotient_neg`.
- `PaperLib.ZMod.fermatQuotient`, `PaperLib.ZMod.fermatQuotient_eq_padicInt_fermatQuotientMod`,
  `PaperLib.ZMod.fermatQuotient_mul`, `PaperLib.ZMod.fermatQuotient_mul_prime_add`,
  `PaperLib.ZMod.fermatQuotient_add_mul_prime`, `PaperLib.ZMod.fermatQuotient_add_mul_sq`,
  `PaperLib.ZMod.fermatQuotient_modEq_sq`, `PaperLib.ZMod.fermatQuotient_neg`,
  `PaperLib.ZMod.fermatQuotient_sq_sub`, `PaperLib.ZMod.fermatQuotient_two_three_ne_one`,
  `PaperLib.ZMod.bijective_fermatQuotient_val_mul_prime_add`,
  `PaperLib.ZMod.fermatQuotient_prime_add_one`.
- `PaperLib.Int.fermatQuotientRep`, `PaperLib.Int.fermatQuotientRep_lt`,
  `PaperLib.Int.cast_fermatQuotientRep_zmod`, `PaperLib.Int.fermatQuotientRep_add_mul_sq`.
- `PaperLib.Int.fermatQuotientPhase`, `PaperLib.Int.fermatQuotientPhase_eq_stdExp_rep`,
  `PaperLib.Int.fermatQuotientPhase_mul`, `PaperLib.Int.fermatQuotientPhase_mul_prime_add`,
  `PaperLib.Int.sum_range_fermatQuotientPhase_mul_prime_add`,
  `PaperLib.Int.sum_Ioc_fermatQuotientPhase_sq_mul`.
-/

public section

/-! ### 1. Integer Fermat Quotients and Exact Cocycle Laws -/

namespace PaperLib.Int

/-- The integer Fermat quotient $Q_p(n) = (n^{p - 1} - 1) / p \in \mathbb{Z}$, defined via
Euclidean integer division and exact whenever $p$ is prime and $p \nmid n$. -/
def fermatQuotient (p : ℕ) (n : ℤ) : ℤ :=
  (n ^ (p - 1) - 1) / (p : ℤ)

/-- Definitional unfolding of `Int.fermatQuotient`. -/
theorem fermatQuotient_def (p : ℕ) (n : ℤ) :
    Int.fermatQuotient p n = (n ^ (p - 1) - 1) / (p : ℤ) := by
  rfl

/-- At $n = 1$, the integer Fermat quotient vanishes for every $p \in \mathbb{N}$. -/
@[simp, grind =]
theorem fermatQuotient_one (p : ℕ) : Int.fermatQuotient p 1 = 0 := by
  simp [fermatQuotient_def]

/-- At $p = 0$, the totalized integer Fermat quotient vanishes. -/
@[simp, grind =]
theorem fermatQuotient_zero_left (n : ℤ) : Int.fermatQuotient 0 n = 0 := by
  simp [fermatQuotient_def]

/-- At $p = 1$, the integer Fermat quotient vanishes because $n^0 - 1 = 0$. -/
@[simp, grind =]
theorem fermatQuotient_one_left (n : ℤ) : Int.fermatQuotient 1 n = 0 := by
  simp [fermatQuotient_def]

/-- Fermat's little theorem in divisibility form: if $p$ is prime and $p \nmid n$, then
$p \mid n^{p - 1} - 1$ in $\mathbb{Z}$. -/
theorem dvd_pow_sub_one_of_prime {p : ℕ} {n : ℤ} (hp : p.Prime) (hn : ¬ (p : ℤ) ∣ n) :
    (p : ℤ) ∣ n ^ (p - 1) - 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hn0 : (n : ZMod p) ≠ 0 := by
    rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.pow_card_sub_one_eq_one hn0, sub_self]

/-- Exact division identity $p\,Q_p(n) = n^{p - 1} - 1$ for prime $p$ and $p \nmid n$. -/
theorem mul_fermatQuotient {p : ℕ} {n : ℤ} (hp : p.Prime) (hn : ¬ (p : ℤ) ∣ n) :
    (p : ℤ) * Int.fermatQuotient p n = n ^ (p - 1) - 1 :=
  Int.mul_ediv_cancel' (dvd_pow_sub_one_of_prime hp hn)

private lemma not_dvd_of_padicInt_unit {p : ℕ} [hp : Fact p.Prime] {n : ℤ} (u : ℤ_[p]ˣ)
    (hu : (u : ℤ_[p]) = (n : ℤ_[p])) : ¬ (p : ℤ) ∣ n := by
  rintro ⟨k, rfl⟩
  have hdvd : (p : ℤ_[p]) ∣ (u : ℤ_[p]) := ⟨(k : ℤ_[p]), by rw [hu]; push_cast; rfl⟩
  exact PadicInt.irreducible_p.not_dvd_isUnit u.isUnit hdvd

/-- Compatibility bridge between `Int.fermatQuotient` and `NumberTheory.fermatQuotientRat` when $p$
is prime and $p \nmid n$. -/
theorem cast_fermatQuotient_eq_fermatQuotientRat {p : ℕ} {n : ℤ} (hp : p.Prime)
    (hn : ¬ (p : ℤ) ∣ n) :
    (Int.fermatQuotient p n : ℚ) = NumberTheory.fermatQuotientRat p n := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  apply mul_left_cancel₀ hp0
  have hmul : (p : ℚ) * (Int.fermatQuotient p n : ℚ) = (n : ℚ) ^ (p - 1) - 1 := by
    exact_mod_cast mul_fermatQuotient hp hn
  rw [hmul, NumberTheory.fermatQuotientRat_def, mul_div_cancel₀ _ hp0]

/-- Compatibility bridge between `Int.fermatQuotient` and the $p$-adic Fermat quotient
`PadicInt.fermatQuotient` on $\mathbb{Z}_p^\times$. -/
theorem cast_fermatQuotient_eq_padicInt {p : ℕ} [hp : Fact p.Prime] {n : ℤ} (u : ℤ_[p]ˣ)
    (hu : (u : ℤ_[p]) = (n : ℤ_[p])) :
    (Int.fermatQuotient p n : ℤ_[p]) = PadicInt.fermatQuotient u := by
  have hn : ¬ (p : ℤ) ∣ n := not_dvd_of_padicInt_unit u hu
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  apply mul_left_cancel₀ hp0
  have hmul : (p : ℤ_[p]) * (Int.fermatQuotient p n : ℤ_[p]) = (n : ℤ_[p]) ^ (p - 1) - 1 := by
    exact_mod_cast mul_fermatQuotient hp.out hn
  rw [hmul, PadicInt.mul_fermatQuotient, hu]

/-- Multiplicative $1$-cocycle law
$Q_p(m n) = Q_p(m) + Q_p(n) + p\,Q_p(m)\,Q_p(n)$ for prime $p$ and $p \nmid m$, $p \nmid n$. -/
theorem fermatQuotient_mul {p : ℕ} {m n : ℤ} (hp : p.Prime) (hm : ¬ (p : ℤ) ∣ m)
    (hn : ¬ (p : ℤ) ∣ n) :
    Int.fermatQuotient p (m * n) =
      Int.fermatQuotient p m + Int.fermatQuotient p n +
        (p : ℤ) * Int.fermatQuotient p m * Int.fermatQuotient p n := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hmn : ¬ (p : ℤ) ∣ m * n := hpZ.not_dvd_mul hm hn
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  apply mul_left_cancel₀ hp0
  have h1 := mul_fermatQuotient hp hmn
  have hm1 : m ^ (p - 1) = 1 + (p : ℤ) * Int.fermatQuotient p m := by
    linarith [mul_fermatQuotient hp hm]
  have hn1 : n ^ (p - 1) = 1 + (p : ℤ) * Int.fermatQuotient p n := by
    linarith [mul_fermatQuotient hp hn]
  rw [h1, mul_pow, hm1, hn1]
  ring

/-- Twisted derivation form $Q_p(m n) = Q_p(m)\,n^{p - 1} + Q_p(n)$ of the integer Fermat-quotient
$1$-cocycle for prime $p$ and $p \nmid m$, $p \nmid n$. -/
theorem fermatQuotient_mul_eq_add_mul_pow {p : ℕ} {m n : ℤ} (hp : p.Prime)
    (hm : ¬ (p : ℤ) ∣ m) (hn : ¬ (p : ℤ) ∣ n) :
    Int.fermatQuotient p (m * n) =
      Int.fermatQuotient p m * n ^ (p - 1) + Int.fermatQuotient p n := by
  have hn1 : n ^ (p - 1) = 1 + (p : ℤ) * Int.fermatQuotient p n := by
    linarith [mul_fermatQuotient hp hn]
  rw [fermatQuotient_mul hp hm hn, hn1]
  ring

private lemma add_mul_pow_eq_add_mul_add_sq_mul (a b q : ℤ) :
    ∀ {r : ℕ}, 1 ≤ r → ∃ k : ℤ, (b + a * q) ^ r = b ^ r + (r : ℤ) * a * q * b ^ (r - 1) + q ^ 2 * k
  | 0, hr => absurd hr (by omega)
  | 1, _ => ⟨0, by simp⟩
  | r + 2, _ => by
    obtain ⟨k, hk⟩ := add_mul_pow_eq_add_mul_add_sq_mul a b q (r := r + 1) (by omega)
    refine ⟨((r + 1 : ℕ) : ℤ) * a ^ 2 * b ^ r + (b + a * q) * k, ?_⟩
    simp only [Nat.add_sub_cancel] at hk ⊢
    rw [pow_succ (b + a * q) (r + 1), hk, pow_succ b r]
    push_cast
    ring

private lemma mul_prime_add_pow_pred_eq {p : ℕ} (hp : p.Prime) (a b : ℤ) :
    ∃ k : ℤ, (a * (p : ℤ) + b) ^ (p - 1) =
      b ^ (p - 1) - a * (p : ℤ) * b ^ (p - 2) + (p : ℤ) ^ 2 * k := by
  have hr : 1 ≤ p - 1 := Nat.sub_pos_of_lt hp.one_lt
  obtain ⟨k, hk⟩ := add_mul_pow_eq_add_mul_add_sq_mul a b (p : ℤ) hr
  have hsub : p - 1 - 1 = p - 2 := rfl
  have hcast : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := Nat.cast_sub hp.pos
  refine ⟨a * b ^ (p - 2) + k, ?_⟩
  rw [add_comm (a * (p : ℤ)) b, hk, hsub, hcast]
  ring

/-- Second-order Taylor congruence $(a p + b)^{p - 1} \equiv b^{p - 1} - a p\,b^{p - 2}
\pmod{p^2}$, valid for every prime $p$ (including $p = 2$, where $b^{p - 2} = b^0 = 1$) and all
$a, b \in \mathbb{Z}$. -/
theorem mul_prime_add_pow_pred_modEq_sq {p : ℕ} (hp : p.Prime) (a b : ℤ) :
    (a * (p : ℤ) + b) ^ (p - 1) ≡
      b ^ (p - 1) - a * (p : ℤ) * b ^ (p - 2) [ZMOD (p : ℤ) ^ 2] := by
  obtain ⟨k, hk⟩ := mul_prime_add_pow_pred_eq hp a b
  rw [Int.modEq_iff_dvd]
  exact ⟨-k, by linear_combination -hk⟩

/-- For every odd prime $p \ne 2$, the integer Fermat quotient is even:
$Q_p(-n) = Q_p(n)$ for all $n \in \mathbb{Z}$. -/
theorem fermatQuotient_neg {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (n : ℤ) :
    Int.fermatQuotient p (-n) = Int.fermatQuotient p n := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨k, hk⟩ := hp_odd
  have heven : Even (p - 1) := ⟨k, by omega⟩
  rw [fermatQuotient_def, fermatQuotient_def, heven.neg_pow]

end PaperLib.Int

/-! ### 2. Modular Fermat Quotients and Eisenstein's Congruence Laws -/

namespace PaperLib.ZMod

/-- The modular Fermat quotient $\overline{q}_p(n) \in \mathbb{Z}/p\mathbb{Z}$, set to $0$ when
$p \mid n$ and equal to `Int.fermatQuotient p n` modulo $p$ when $p \nmid n$. -/
def fermatQuotient (p : ℕ) (n : ℤ) : ZMod p :=
  if (p : ℤ) ∣ n then 0 else (Int.fermatQuotient p n : ZMod p)

/-- Definitional unfolding of `ZMod.fermatQuotient`. -/
theorem fermatQuotient_def (p : ℕ) (n : ℤ) :
    ZMod.fermatQuotient p n =
      if (p : ℤ) ∣ n then 0 else (Int.fermatQuotient p n : ZMod p) := by
  rfl

/-- `ZMod.fermatQuotient p n` vanishes whenever $p \mid n$. -/
@[simp, grind =]
theorem fermatQuotient_of_dvd {p : ℕ} {n : ℤ} (hn : (p : ℤ) ∣ n) :
    ZMod.fermatQuotient p n = 0 := by
  simp [fermatQuotient_def, hn]

/-- When $p \nmid n$, `ZMod.fermatQuotient p n` is the residue class of `Int.fermatQuotient p n`
modulo $p$. -/
theorem fermatQuotient_of_not_dvd {p : ℕ} {n : ℤ} (hn : ¬ (p : ℤ) ∣ n) :
    ZMod.fermatQuotient p n = (Int.fermatQuotient p n : ZMod p) := by
  simp [fermatQuotient_def, hn]

/-- At $n = 1$, the modular Fermat quotient vanishes for every $p \in \mathbb{N}$. -/
@[simp, grind =]
theorem fermatQuotient_one (p : ℕ) : ZMod.fermatQuotient p 1 = 0 := by
  rw [fermatQuotient_def]
  split_ifs <;> simp

/-- Compatibility bridge identifying `ZMod.fermatQuotient p n` with `PadicInt.fermatQuotientMod u`
for any $p$-adic unit $u \in \mathbb{Z}_p^\times$ representing $n \in \mathbb{Z}$. -/
theorem fermatQuotient_eq_padicInt_fermatQuotientMod {p : ℕ} [hp : Fact p.Prime] {n : ℤ}
    (u : ℤ_[p]ˣ) (hu : (u : ℤ_[p]) = (n : ℤ_[p])) :
    ZMod.fermatQuotient p n = PadicInt.fermatQuotientMod u := by
  have hn : ¬ (p : ℤ) ∣ n := by
    rintro ⟨k, rfl⟩
    exact PadicInt.irreducible_p.not_dvd_isUnit u.isUnit ⟨(k : ℤ_[p]), by rw [hu]; push_cast; rfl⟩
  rw [fermatQuotient_of_not_dvd hn, PadicInt.fermatQuotientMod_def,
    ← Int.cast_fermatQuotient_eq_padicInt u hu, map_intCast]

/-- **Eisenstein's logarithmic law**: for prime $p$ and integers $m, n$ with $p \nmid m$ and
$p \nmid n$, $\overline{q}_p(m n) = \overline{q}_p(m) + \overline{q}_p(n)$ in
$\mathbb{Z}/p\mathbb{Z}$. -/
theorem fermatQuotient_mul {p : ℕ} {m n : ℤ} (hp : p.Prime) (hm : ¬ (p : ℤ) ∣ m)
    (hn : ¬ (p : ℤ) ∣ n) :
    ZMod.fermatQuotient p (m * n) = ZMod.fermatQuotient p m + ZMod.fermatQuotient p n := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hmn : ¬ (p : ℤ) ∣ m * n := hpZ.not_dvd_mul hm hn
  rw [fermatQuotient_of_not_dvd hmn, fermatQuotient_of_not_dvd hm, fermatQuotient_of_not_dvd hn,
    Int.fermatQuotient_mul hp hm hn]
  push_cast
  simp

/-- Power law $\overline{q}_p(n^k) = k\,\overline{q}_p(n)$ in $\mathbb{Z}/p\mathbb{Z}$ for prime
$p$, $p \nmid n$, and $k \in \mathbb{N}$. -/
theorem fermatQuotient_pow {p : ℕ} {n : ℤ} (hp : p.Prime) (hn : ¬ (p : ℤ) ∣ n) (k : ℕ) :
    ZMod.fermatQuotient p (n ^ k) = k • ZMod.fermatQuotient p n := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  induction k with
  | zero => simp
  | succ k ih =>
    have hnk : ¬ (p : ℤ) ∣ n ^ k := mt hpZ.dvd_of_dvd_pow hn
    rw [pow_succ, fermatQuotient_mul hp hnk hn, ih, succ_nsmul]

/-- **Taylor $p$-shift law**: for every prime $p$ (including $p = 2$), every $b \in \mathbb{Z}$
with $p \nmid b$, and every $a \in \mathbb{Z}$,
$\overline{q}_p(a p + b) = \overline{q}_p(b) - \overline{a}\,\overline{b}^{-1}$ in
$\mathbb{Z}/p\mathbb{Z}$. -/
theorem fermatQuotient_mul_prime_add {p : ℕ} {b : ℤ} (hp : p.Prime) (hb : ¬ (p : ℤ) ∣ b)
    (a : ℤ) :
    ZMod.fermatQuotient p (a * (p : ℤ) + b) =
      ZMod.fermatQuotient p b - (a : ZMod p) * (b : ZMod p)⁻¹ := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hab : ¬ (p : ℤ) ∣ a * (p : ℤ) + b := by
    intro hdvd
    exact hb ((dvd_add_right (dvd_mul_left (p : ℤ) a)).mp hdvd)
  have hmod := Int.mul_prime_add_pow_pred_modEq_sq hp a b
  rw [Int.modEq_iff_dvd] at hmod
  obtain ⟨k, hk⟩ := hmod
  have hQ_eq : Int.fermatQuotient p (a * (p : ℤ) + b) =
      Int.fermatQuotient p b - a * b ^ (p - 2) - (p : ℤ) * k := by
    have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    apply mul_left_cancel₀ hp0
    have h1 := Int.mul_fermatQuotient hp hab
    have h2 := Int.mul_fermatQuotient hp hb
    linear_combination h1 - h2 - hk
  have hb0 : (b : ZMod p) ≠ 0 := by
    rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hpow_inv : (b : ZMod p) ^ (p - 2) = (b : ZMod p)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, show p - 2 + 1 = p - 1 by have := hp.two_le; omega]
    exact ZMod.pow_card_sub_one_eq_one hb0
  rw [fermatQuotient_of_not_dvd hab, fermatQuotient_of_not_dvd hb, hQ_eq]
  push_cast
  rw [ZMod.natCast_self, zero_mul, sub_zero, hpow_inv]

/-- Commuted-addition form of the Taylor $p$-shift law:
$\overline{q}_p(b + a p) = \overline{q}_p(b) - \overline{a}\,\overline{b}^{-1}$ for prime $p$ and
$p \nmid b$. -/
theorem fermatQuotient_add_mul_prime {p : ℕ} {b : ℤ} (hp : p.Prime) (hb : ¬ (p : ℤ) ∣ b)
    (a : ℤ) :
    ZMod.fermatQuotient p (b + a * (p : ℤ)) =
      ZMod.fermatQuotient p b - (a : ZMod p) * (b : ZMod p)⁻¹ := by
  rw [add_comm b (a * (p : ℤ)), fermatQuotient_mul_prime_add hp hb a]

/-- **$p^2$-periodicity** of `ZMod.fermatQuotient`: for any prime $p$ and all $n, k \in \mathbb{Z}$,
$\overline{q}_p(n + k p^2) = \overline{q}_p(n)$. -/
@[simp, grind =]
theorem fermatQuotient_add_mul_sq {p : ℕ} (hp : p.Prime) (n k : ℤ) :
    ZMod.fermatQuotient p (n + k * (p : ℤ) ^ 2) = ZMod.fermatQuotient p n := by
  by_cases hn : (p : ℤ) ∣ n
  · have hn' : (p : ℤ) ∣ n + k * (p : ℤ) ^ 2 :=
      dvd_add hn ⟨k * (p : ℤ), by ring⟩
    rw [fermatQuotient_of_dvd hn', fermatQuotient_of_dvd hn]
  · rw [show n + k * (p : ℤ) ^ 2 = n + (k * (p : ℤ)) * (p : ℤ) by ring,
      fermatQuotient_add_mul_prime hp hn (k * (p : ℤ))]
    simp

/-- Congruence invariance of `ZMod.fermatQuotient` modulo $p^2$ for prime $p$. -/
theorem fermatQuotient_modEq_sq {p : ℕ} {n₁ n₂ : ℤ} (hp : p.Prime)
    (h : n₁ ≡ n₂ [ZMOD (p : ℤ) ^ 2]) :
    ZMod.fermatQuotient p n₁ = ZMod.fermatQuotient p n₂ := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h.symm
  have hn₁ : n₁ = n₂ + k * (p : ℤ) ^ 2 := by linear_combination hk
  rw [hn₁, fermatQuotient_add_mul_sq hp n₂ k]

/-- For every odd prime $p \ne 2$, the modular Fermat quotient is even:
$\overline{q}_p(-n) = \overline{q}_p(n)$ for all $n \in \mathbb{Z}$. -/
theorem fermatQuotient_neg {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (n : ℤ) :
    ZMod.fermatQuotient p (-n) = ZMod.fermatQuotient p n := by
  simp only [fermatQuotient_def, dvd_neg, Int.fermatQuotient_neg hp hp2 n]

/-- Reflection symmetry $\overline{q}_p(p^2 - n) = \overline{q}_p(n)$ for every odd prime
$p \ne 2$ and all $n \in \mathbb{Z}$. -/
theorem fermatQuotient_sq_sub {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (n : ℤ) :
    ZMod.fermatQuotient p ((p : ℤ) ^ 2 - n) = ZMod.fermatQuotient p n := by
  rw [show (p : ℤ) ^ 2 - n = -n + 1 * (p : ℤ) ^ 2 by ring,
    fermatQuotient_add_mul_sq hp (-n) 1, fermatQuotient_neg hp hp2 n]

/-- Explicit dyadic evaluation $\overline{q}_2(3) = 1$ in $\mathbb{Z}/2\mathbb{Z}$. -/
@[simp, grind =]
theorem fermatQuotient_two_three : ZMod.fermatQuotient 2 3 = 1 := by
  decide

/-- Dyadic failure of reflection at $p = 2$: $\overline{q}_2(2^2 - 1) = \overline{q}_2(3) = 1 \ne
0 = \overline{q}_2(1)$, showing that $p \ne 2$ is necessary in `ZMod.fermatQuotient_neg` and
`ZMod.fermatQuotient_sq_sub`. -/
theorem fermatQuotient_two_three_ne_one :
    ZMod.fermatQuotient 2 3 ≠ ZMod.fermatQuotient 2 1 := by
  decide

/-- Fiber bijectivity of `ZMod.fermatQuotient` along $p$-shifts: for any prime $p$ and $b \in
\mathbb{Z}$ with $p \nmid b$, $a \mapsto \overline{q}_p(a p + b)$ is a bijection
$\mathbb{Z}/p\mathbb{Z} \to \mathbb{Z}/p\mathbb{Z}$. -/
theorem bijective_fermatQuotient_val_mul_prime_add {p : ℕ} {b : ℤ} (hp : p.Prime)
    (hb : ¬ (p : ℤ) ∣ b) :
    Function.Bijective (fun a : ZMod p ↦ ZMod.fermatQuotient p ((a.val : ℤ) * (p : ℤ) + b)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hb0 : (b : ZMod p) ≠ 0 := by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hfun : (fun a : ZMod p ↦ ZMod.fermatQuotient p ((a.val : ℤ) * (p : ℤ) + b)) =
      fun a : ZMod p ↦ ZMod.fermatQuotient p b - a * (b : ZMod p)⁻¹ := by
    ext a
    rw [fermatQuotient_mul_prime_add hp hb (a.val : ℤ), Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hfun]
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun y : ZMod p ↦ (ZMod.fermatQuotient p b - y) * (b : ZMod p), fun a ↦ ?_, fun y ↦ ?_⟩
  · dsimp only
    rw [sub_sub_cancel, mul_assoc, inv_mul_cancel₀ hb0, mul_one]
  · dsimp only
    rw [mul_assoc, mul_inv_cancel₀ hb0, mul_one, sub_sub_cancel]

/-- Canonical-range form of fiber bijectivity: for prime $p$ and $p \nmid b$,
$a \mapsto \overline{q}_p(a p + b)$ maps $\{0, \dots, p - 1\}$ bijectively onto
$\mathbb{Z}/p\mathbb{Z}$. -/
theorem bijOn_range_fermatQuotient_mul_prime_add {p : ℕ} {b : ℤ} (hp : p.Prime)
    (hb : ¬ (p : ℤ) ∣ b) :
    Set.BijOn (fun a : ℕ ↦ ZMod.fermatQuotient p ((a : ℤ) * (p : ℤ) + b))
      (↑(Finset.range p)) Set.univ := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hbij := bijective_fermatQuotient_val_mul_prime_add hp hb
  refine ⟨fun _ _ ↦ Set.mem_univ _, fun a₁ ha₁ a₂ ha₂ heq ↦ ?_, fun y _ ↦ ?_⟩
  · rw [Finset.mem_coe, Finset.mem_range] at ha₁ ha₂
    have hv₁ : ((a₁ : ZMod p).val : ℤ) = (a₁ : ℤ) := by
      rw [ZMod.val_natCast_of_lt ha₁]
    have hv₂ : ((a₂ : ZMod p).val : ℤ) = (a₂ : ℤ) := by
      rw [ZMod.val_natCast_of_lt ha₂]
    have hinj : (a₁ : ZMod p) = (a₂ : ZMod p) := hbij.1 (by dsimp only; rw [hv₁, hv₂]; exact heq)
    have hval := congrArg ZMod.val hinj
    rwa [ZMod.val_natCast_of_lt ha₁, ZMod.val_natCast_of_lt ha₂] at hval
  · obtain ⟨x, hx⟩ := hbij.2 y
    exact ⟨x.val, Finset.mem_coe.mpr (Finset.mem_range.mpr x.val_lt), hx⟩

/-- Universal shift evaluation $\overline{q}_p(p + 1) = -1$ in $\mathbb{Z}/p\mathbb{Z}$ for every
prime $p$. -/
@[simp, grind =]
theorem fermatQuotient_prime_add_one {p : ℕ} (hp : p.Prime) :
    ZMod.fermatQuotient p ((p : ℤ) + 1) = -1 := by
  have hb : ¬ (p : ℤ) ∣ 1 := by exact_mod_cast hp.not_dvd_one
  rw [show (p : ℤ) + 1 = 1 * (p : ℤ) + 1 by ring, fermatQuotient_mul_prime_add hp hb 1]
  simp

/-- Non-Wieferich shift witness: for every prime $p$, $\overline{q}_p(p + 1) \ne 0$ in
$\mathbb{Z}/p\mathbb{Z}$. -/
theorem fermatQuotient_prime_add_one_ne_zero {p : ℕ} (hp : p.Prime) :
    ZMod.fermatQuotient p ((p : ℤ) + 1) ≠ 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [fermatQuotient_prime_add_one hp]
  exact neg_ne_zero.mpr one_ne_zero

end PaperLib.ZMod

/-! ### 3. Standard Representatives and Fermat-Quotient Additive-Character Phases -/

namespace PaperLib.Int

/-- The canonical standard representative $q_p(n) \in \{0, \dots, p - 1\}$ (for $p \ge 1$) of
`ZMod.fermatQuotient p n`. -/
def fermatQuotientRep (p : ℕ) (n : ℤ) : ℕ :=
  (ZMod.fermatQuotient p n).val

/-- Definitional unfolding of `Int.fermatQuotientRep`. -/
theorem fermatQuotientRep_def (p : ℕ) (n : ℤ) :
    Int.fermatQuotientRep p n = (ZMod.fermatQuotient p n).val := by
  rfl

/-- `Int.fermatQuotientRep p n` vanishes whenever $p \mid n$. -/
@[simp, grind =]
theorem fermatQuotientRep_of_dvd {p : ℕ} {n : ℤ} (hn : (p : ℤ) ∣ n) :
    Int.fermatQuotientRep p n = 0 := by
  simp [fermatQuotientRep_def, hn]

/-- At $n = 1$, the canonical Fermat-quotient representative vanishes for every $p \in \mathbb{N}$.
-/
@[simp, grind =]
theorem fermatQuotientRep_one (p : ℕ) : Int.fermatQuotientRep p 1 = 0 := by
  simp [fermatQuotientRep_def]

/-- For every positive modulus $p > 0$, the canonical Fermat-quotient representative satisfies
$q_p(n) < p$. -/
theorem fermatQuotientRep_lt {p : ℕ} (hp : 0 < p) (n : ℤ) :
    Int.fermatQuotientRep p n < p := by
  let _ : NeZero p := ⟨hp.ne'⟩
  exact ZMod.val_lt (ZMod.fermatQuotient p n)

/-- Casting `Int.fermatQuotientRep p n` to `ZMod p` (for $p \ne 0$) recovers
`ZMod.fermatQuotient p n`. -/
@[simp, grind =]
theorem cast_fermatQuotientRep_zmod {p : ℕ} [NeZero p] (n : ℤ) :
    (Int.fermatQuotientRep p n : ZMod p) = ZMod.fermatQuotient p n :=
  ZMod.natCast_zmod_val (ZMod.fermatQuotient p n)

/-- $p^2$-periodicity of the canonical representative `Int.fermatQuotientRep` for prime $p$. -/
@[simp, grind =]
theorem fermatQuotientRep_add_mul_sq {p : ℕ} (hp : p.Prime) (n k : ℤ) :
    Int.fermatQuotientRep p (n + k * (p : ℤ) ^ 2) = Int.fermatQuotientRep p n := by
  simp [fermatQuotientRep_def, hp]

/-- Congruence invariance of `Int.fermatQuotientRep` modulo $p^2$ for prime $p$. -/
theorem fermatQuotientRep_modEq_sq {p : ℕ} {n₁ n₂ : ℤ} (hp : p.Prime)
    (h : n₁ ≡ n₂ [ZMOD (p : ℤ) ^ 2]) :
    Int.fermatQuotientRep p n₁ = Int.fermatQuotientRep p n₂ := by
  rw [fermatQuotientRep_def, fermatQuotientRep_def, ZMod.fermatQuotient_modEq_sq hp h]

/-- The Fermat-quotient additive-character phase
$\psi_{p,m}(n) = \mathbf{1}_{p \nmid n}\,e(m Q_p(n) / p) \in \mathbb{C}$, where
$e(u) = \exp(2\pi i u)$ is `CircleMethod.stdExp`. -/
noncomputable def fermatQuotientPhase (p : ℕ) (m n : ℤ) : ℂ :=
  if (p : ℤ) ∣ n then 0
  else CircleMethod.stdExp (((m : ℝ) * (Int.fermatQuotient p n : ℝ)) / (p : ℝ))

/-- Definitional unfolding of `Int.fermatQuotientPhase`. -/
theorem fermatQuotientPhase_def (p : ℕ) (m n : ℤ) :
    Int.fermatQuotientPhase p m n =
      if (p : ℤ) ∣ n then 0
      else CircleMethod.stdExp (((m : ℝ) * (Int.fermatQuotient p n : ℝ)) / (p : ℝ)) := by
  rfl

/-- `Int.fermatQuotientPhase p m n` vanishes whenever $p \mid n$. -/
@[simp, grind =]
theorem fermatQuotientPhase_of_dvd {p : ℕ} {n : ℤ} (hn : (p : ℤ) ∣ n) (m : ℤ) :
    Int.fermatQuotientPhase p m n = 0 := by
  simp [fermatQuotientPhase_def, hn]

/-- Evaluation of `Int.fermatQuotientPhase p m n` when $p \nmid n$. -/
theorem fermatQuotientPhase_of_not_dvd {p : ℕ} {n : ℤ} (hn : ¬ (p : ℤ) ∣ n) (m : ℤ) :
    Int.fermatQuotientPhase p m n =
      CircleMethod.stdExp (((m : ℝ) * (Int.fermatQuotient p n : ℝ)) / (p : ℝ)) := by
  simp [fermatQuotientPhase_def, hn]

/-- Expressing `Int.fermatQuotientPhase p m n` via the canonical representative
`Int.fermatQuotientRep p n` when $p$ is prime and $p \nmid n$. -/
theorem fermatQuotientPhase_eq_stdExp_rep {p : ℕ} {n : ℤ} (hp : p.Prime) (hn : ¬ (p : ℤ) ∣ n)
    (m : ℤ) :
    Int.fermatQuotientPhase p m n =
      CircleMethod.stdExp (((m : ℝ) * (Int.fermatQuotientRep p n : ℝ)) / (p : ℝ)) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hzmod : ((Int.fermatQuotientRep p n : ℤ) : ZMod p) = (Int.fermatQuotient p n : ZMod p) := by
    rw [Int.cast_natCast, cast_fermatQuotientRep_zmod, ZMod.fermatQuotient_of_not_dvd hn]
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp hzmod
  have hQ : Int.fermatQuotient p n = (Int.fermatQuotientRep p n : ℤ) + (p : ℤ) * k := by
    linear_combination hk
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have harg : ((m : ℝ) * (Int.fermatQuotient p n : ℝ)) / (p : ℝ) =
      ((m : ℝ) * (Int.fermatQuotientRep p n : ℝ)) / (p : ℝ) + ((m * k : ℤ) : ℝ) := by
    rw [hQ]
    push_cast
    field_simp [hp0]
  rw [fermatQuotientPhase_of_not_dvd hn m, harg, CircleMethod.stdExp_add_intCast]

/-- For every prime $p$, $\psi_{p,m}(1) = 1$. -/
@[simp, grind =]
theorem fermatQuotientPhase_one {p : ℕ} (hp : p.Prime) (m : ℤ) :
    Int.fermatQuotientPhase p m 1 = 1 := by
  have hn : ¬ (p : ℤ) ∣ 1 := by exact_mod_cast hp.not_dvd_one
  simp [fermatQuotientPhase_def, hn]

/-- When $p \ne 0$, $p \mid m$, and $p \nmid n$, the phase $\psi_{p,m}(n)$ equals $1$. -/
theorem fermatQuotientPhase_of_dvd_left {p : ℕ} {m n : ℤ} (hp : p ≠ 0) (hm : (p : ℤ) ∣ m)
    (hn : ¬ (p : ℤ) ∣ n) :
    Int.fermatQuotientPhase p m n = 1 := by
  obtain ⟨k, rfl⟩ := hm
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  rw [fermatQuotientPhase_of_not_dvd hn]
  have harg : ((((p : ℤ) * k : ℤ) : ℝ) * (Int.fermatQuotient p n : ℝ)) / (p : ℝ) =
      ((k * Int.fermatQuotient p n : ℤ) : ℝ) := by
    push_cast
    field_simp [hp0]
  rw [harg, CircleMethod.stdExp_intCast]

/-- At frequency $m = 0$ and $p \nmid n$, the phase $\psi_{p,0}(n)$ equals $1$. -/
@[simp, grind =]
theorem fermatQuotientPhase_zero_left {p : ℕ} {n : ℤ} (hn : ¬ (p : ℤ) ∣ n) :
    Int.fermatQuotientPhase p 0 n = 1 := by
  simp [fermatQuotientPhase_def, hn]

/-- Unit modulus $|\psi_{p,m}(n)| = 1$ whenever $p \nmid n$. -/
@[simp, grind =]
theorem norm_fermatQuotientPhase_of_not_dvd {p : ℕ} {n : ℤ} (hn : ¬ (p : ℤ) ∣ n) (m : ℤ) :
    ‖Int.fermatQuotientPhase p m n‖ = 1 := by
  rw [fermatQuotientPhase_of_not_dvd hn m, CircleMethod.norm_stdExp]

/-- Pointwise norm bound $|\psi_{p,m}(n)| \le 1$ for all $p \in \mathbb{N}$ and $m, n \in
\mathbb{Z}$. -/
theorem norm_fermatQuotientPhase_le_one (p : ℕ) (m n : ℤ) :
    ‖Int.fermatQuotientPhase p m n‖ ≤ 1 := by
  by_cases hn : (p : ℤ) ∣ n <;> simp [fermatQuotientPhase_def, hn]

/-- Negating the frequency conjugates `Int.fermatQuotientPhase`. -/
theorem fermatQuotientPhase_neg_left (p : ℕ) (m n : ℤ) :
    Int.fermatQuotientPhase p (-m) n = star (Int.fermatQuotientPhase p m n) := by
  by_cases hn : (p : ℤ) ∣ n
  · simp [hn]
  · rw [fermatQuotientPhase_of_not_dvd hn (-m), fermatQuotientPhase_of_not_dvd hn m,
      CircleMethod.star_stdExp]
    push_cast
    ring_nf

/-- **$p^2$-periodicity** of `Int.fermatQuotientPhase` for prime $p$:
$\psi_{p,m}(n + k p^2) = \psi_{p,m}(n)$ for all $m, n, k \in \mathbb{Z}$. -/
@[simp, grind =]
theorem fermatQuotientPhase_add_mul_sq {p : ℕ} (hp : p.Prime) (m n k : ℤ) :
    Int.fermatQuotientPhase p m (n + k * (p : ℤ) ^ 2) = Int.fermatQuotientPhase p m n := by
  by_cases hn : (p : ℤ) ∣ n
  · have hn' : (p : ℤ) ∣ n + k * (p : ℤ) ^ 2 := dvd_add hn ⟨k * (p : ℤ), by ring⟩
    rw [fermatQuotientPhase_of_dvd hn' m, fermatQuotientPhase_of_dvd hn m]
  · have hn' : ¬ (p : ℤ) ∣ n + k * (p : ℤ) ^ 2 := fun hdvd ↦
      hn ((dvd_add_left ⟨k * (p : ℤ), by ring⟩).mp hdvd)
    rw [fermatQuotientPhase_eq_stdExp_rep hp hn' m, fermatQuotientPhase_eq_stdExp_rep hp hn m,
      fermatQuotientRep_add_mul_sq hp n k]

/-- Congruence invariance of `Int.fermatQuotientPhase` modulo $p^2$ for prime $p$. -/
theorem fermatQuotientPhase_modEq_sq {p : ℕ} {n₁ n₂ : ℤ} (hp : p.Prime)
    (h : n₁ ≡ n₂ [ZMOD (p : ℤ) ^ 2]) (m : ℤ) :
    Int.fermatQuotientPhase p m n₁ = Int.fermatQuotientPhase p m n₂ := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h.symm
  have hn₁ : n₁ = n₂ + k * (p : ℤ) ^ 2 := by linear_combination hk
  rw [hn₁, fermatQuotientPhase_add_mul_sq hp m n₂ k]

/-- Evenness $\psi_{p,m}(-n) = \psi_{p,m}(n)$ of `Int.fermatQuotientPhase` for every odd prime
$p \ne 2$. -/
theorem fermatQuotientPhase_neg {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (m n : ℤ) :
    Int.fermatQuotientPhase p m (-n) = Int.fermatQuotientPhase p m n := by
  simp only [fermatQuotientPhase_def, dvd_neg, fermatQuotient_neg hp hp2 n]

/-- Reflection symmetry $\psi_{p,m}(p^2 - n) = \psi_{p,m}(n)$ for every odd prime $p \ne 2$. -/
theorem fermatQuotientPhase_sq_sub {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (m n : ℤ) :
    Int.fermatQuotientPhase p m ((p : ℤ) ^ 2 - n) = Int.fermatQuotientPhase p m n := by
  rw [show (p : ℤ) ^ 2 - n = -n + 1 * (p : ℤ) ^ 2 by ring,
    fermatQuotientPhase_add_mul_sq hp m (-n) 1, fermatQuotientPhase_neg hp hp2 m n]

/-- Dyadic odd-frequency evaluation $\psi_{2,m}(3) = -1$ whenever $2 \nmid m$. -/
theorem fermatQuotientPhase_two_three {m : ℤ} (hm : ¬ (2 : ℤ) ∣ m) :
    Int.fermatQuotientPhase 2 m 3 = -1 := by
  have h3 : ¬ (2 : ℤ) ∣ 3 := by decide
  have hQ : Int.fermatQuotient 2 3 = 1 := by decide
  obtain ⟨k, rfl⟩ : Odd m := Int.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hm)
  rw [fermatQuotientPhase_of_not_dvd h3, hQ]
  have harg : (((2 * k + 1 : ℤ) : ℝ) * ((1 : ℤ) : ℝ)) / ((2 : ℕ) : ℝ) = (1 / 2 : ℝ) + (k : ℝ) := by
    push_cast
    ring
  rw [harg, CircleMethod.stdExp_add_intCast, CircleMethod.stdExp_def]
  have hexp : (2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ)) = Real.pi * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.exp_pi_mul_I]

/-- **Complete multiplicativity** of `Int.fermatQuotientPhase` for prime $p$:
$\psi_{p,m}(n_1 n_2) = \psi_{p,m}(n_1)\,\psi_{p,m}(n_2)$ for all $m, n_1, n_2 \in \mathbb{Z}$. -/
theorem fermatQuotientPhase_mul {p : ℕ} (hp : p.Prime) (m n₁ n₂ : ℤ) :
    Int.fermatQuotientPhase p m (n₁ * n₂) =
      Int.fermatQuotientPhase p m n₁ * Int.fermatQuotientPhase p m n₂ := by
  by_cases hn₁ : (p : ℤ) ∣ n₁
  · rw [fermatQuotientPhase_of_dvd (dvd_mul_of_dvd_left hn₁ n₂) m,
      fermatQuotientPhase_of_dvd hn₁ m, zero_mul]
  by_cases hn₂ : (p : ℤ) ∣ n₂
  · rw [fermatQuotientPhase_of_dvd (dvd_mul_of_dvd_right hn₂ n₁) m,
      fermatQuotientPhase_of_dvd hn₂ m, mul_zero]
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hn₁₂ : ¬ (p : ℤ) ∣ n₁ * n₂ := hpZ.not_dvd_mul hn₁ hn₂
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [fermatQuotientPhase_of_not_dvd hn₁₂ m, fermatQuotientPhase_of_not_dvd hn₁ m,
    fermatQuotientPhase_of_not_dvd hn₂ m, fermatQuotient_mul hp hn₁ hn₂]
  have harg :
      ((m : ℝ) *
          (((Int.fermatQuotient p n₁ + Int.fermatQuotient p n₂ +
              (p : ℤ) * Int.fermatQuotient p n₁ * Int.fermatQuotient p n₂ : ℤ) : ℝ))) /
          (p : ℝ) =
        (((m : ℝ) * (Int.fermatQuotient p n₁ : ℝ)) / (p : ℝ) +
          ((m : ℝ) * (Int.fermatQuotient p n₂ : ℝ)) / (p : ℝ)) +
          ((m * Int.fermatQuotient p n₁ * Int.fermatQuotient p n₂ : ℤ) : ℝ) := by
    push_cast
    field_simp [hp0]
  rw [harg, CircleMethod.stdExp_add_intCast, CircleMethod.stdExp_add]

/-- **Linear $p$-shift phase twisting**: for prime $p$ and $p \nmid b$,
$\psi_{p,m}(a p + b) = \psi_{p,m}(b)\,e(-m a b^{*} / p)$ where $b^{*}$ is the canonical inverse
representative `(b : ZMod p)⁻¹.val`. -/
theorem fermatQuotientPhase_mul_prime_add {p : ℕ} {b : ℤ} (hp : p.Prime) (hb : ¬ (p : ℤ) ∣ b)
    (m a : ℤ) :
    Int.fermatQuotientPhase p m (a * (p : ℤ) + b) =
      Int.fermatQuotientPhase p m b *
        CircleMethod.stdExp (-(((m : ℝ) * (a : ℝ) * ((b : ZMod p)⁻¹.val : ℝ)) / (p : ℝ))) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hab : ¬ (p : ℤ) ∣ a * (p : ℤ) + b := fun hdvd ↦
    hb ((dvd_add_right (dvd_mul_left (p : ℤ) a)).mp hdvd)
  rw [fermatQuotientPhase_eq_stdExp_rep hp hab m, fermatQuotientPhase_eq_stdExp_rep hp hb m]
  have hzmod :
      ((Int.fermatQuotientRep p (a * (p : ℤ) + b) : ℤ) : ZMod p) =
        (((Int.fermatQuotientRep p b : ℤ) - a * ((b : ZMod p)⁻¹.val : ℤ) : ℤ) : ZMod p) := by
    push_cast
    rw [cast_fermatQuotientRep_zmod, cast_fermatQuotientRep_zmod,
      ZMod.natCast_zmod_val, ZMod.fermatQuotient_mul_prime_add hp hb a]
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp hzmod
  have hrep : (Int.fermatQuotientRep p (a * (p : ℤ) + b) : ℤ) =
      (Int.fermatQuotientRep p b : ℤ) - a * ((b : ZMod p)⁻¹.val : ℤ) - (p : ℤ) * k := by
    linear_combination -hk
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have harg :
      ((m : ℝ) * (Int.fermatQuotientRep p (a * (p : ℤ) + b) : ℝ)) / (p : ℝ) =
        (((m : ℝ) * (Int.fermatQuotientRep p b : ℝ)) / (p : ℝ) +
          (-(((m : ℝ) * (a : ℝ) * ((b : ZMod p)⁻¹.val : ℝ)) / (p : ℝ)))) -
          ((m * k : ℤ) : ℝ) := by
    have hrepR : (Int.fermatQuotientRep p (a * (p : ℤ) + b) : ℝ) =
        (Int.fermatQuotientRep p b : ℝ) - (a : ℝ) * ((b : ZMod p)⁻¹.val : ℝ) -
          (p : ℝ) * (k : ℝ) := by exact_mod_cast hrep
    rw [hrepR]; push_cast; field_simp [hp0]; ring
  rw [harg, CircleMethod.stdExp_sub_intCast, CircleMethod.stdExp_add]

/-- **Vertical fiber cancellation**: for prime $p$, $p \nmid m$, and $p \nmid b$,
$\sum_{a=0}^{p-1} \psi_{p,m}(a p + b) = 0$. -/
theorem sum_range_fermatQuotientPhase_mul_prime_add {p : ℕ} {m b : ℤ} (hp : p.Prime)
    (hm : ¬ (p : ℤ) ∣ m) (hb : ¬ (p : ℤ) ∣ b) :
    ∑ a ∈ Finset.range p, Int.fermatQuotientPhase p m ((a : ℤ) * (p : ℤ) + b) = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hsum : (∑ a ∈ Finset.range p, Int.fermatQuotientPhase p m ((a : ℤ) * (p : ℤ) + b)) =
      Int.fermatQuotientPhase p m b * ∑ a ∈ Finset.range p, CircleMethod.stdExp
        (((a : ℝ) * ((-m * ((b : ZMod p)⁻¹.val : ℤ) : ℤ) : ℝ)) / (p : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [fermatQuotientPhase_mul_prime_add hp hb m (a : ℤ)]
    congr 2; push_cast; ring
  have hndvd : ¬ (p : ℤ) ∣ -m * ((b : ZMod p)⁻¹.val : ℤ) := by
    refine (Nat.prime_iff_prime_int.mp hp).not_dvd_mul (mt dvd_neg.mp hm) fun hdvd ↦ hb ?_
    have hz : (((b : ZMod p)⁻¹.val : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    rwa [Int.cast_natCast, ZMod.natCast_zmod_val, inv_eq_zero,
      ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  rw [hsum, CircleMethod.sum_range_stdExp_int_mul_div]
  simp only [hndvd, ↓reduceIte, mul_zero]

/-- Complete base-period sum vanishing $\sum_{r=0}^{p^2 - 1} \psi_{p,m}(r) = 0$ for prime $p$ and
$p \nmid m$. -/
theorem sum_range_fermatQuotientPhase_sq {p : ℕ} {m : ℤ} (hp : p.Prime) (hm : ¬ (p : ℤ) ∣ m) :
    ∑ r ∈ Finset.range (p ^ 2), Int.fermatQuotientPhase p m (r : ℤ) = 0 := by
  have hbij : (∑ r ∈ Finset.range (p ^ 2), Int.fermatQuotientPhase p m (r : ℤ)) =
      ∑ ab ∈ Finset.range p ×ˢ Finset.range p,
        Int.fermatQuotientPhase p m (((ab.1 * p + ab.2 : ℕ) : ℤ)) := by
    symm
    refine Finset.sum_nbij' (fun ab ↦ ab.1 * p + ab.2) (fun r ↦ (r / p, r % p)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hab
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hab
      rw [Finset.mem_range, sq]
      calc a * p + b < a * p + p := Nat.add_lt_add_left hab.2 _
        _ = (a + 1) * p := by ring
        _ ≤ p * p := Nat.mul_le_mul_right p hab.1
    · intro r hr
      rw [Finset.mem_range, sq] at hr
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨Nat.div_lt_of_lt_mul (by rwa [mul_comm]), Nat.mod_lt r hp.pos⟩
    · rintro ⟨a, b⟩ hab
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hab
      ext <;> dsimp
      · rw [mul_comm a p, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hab.2, add_zero]
      · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hab.2]
    · exact fun r _ ↦ Nat.div_add_mod' r p
    · exact fun _ _ ↦ rfl
  rw [hbij, Finset.sum_product_right]
  refine Finset.sum_eq_zero fun b hb ↦ ?_
  rw [Finset.mem_range] at hb
  rcases eq_or_ne b 0 with rfl | hb0
  · refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [add_zero, Nat.cast_mul]
    exact fermatQuotientPhase_of_dvd (dvd_mul_left (p : ℤ) (a : ℤ)) m
  · have hndvd_b : ¬ (p : ℤ) ∣ (b : ℤ) := by
      exact_mod_cast Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hb0) hb
    simpa only [Nat.cast_add, Nat.cast_mul] using
      sum_range_fermatQuotientPhase_mul_prime_add hp hm hndvd_b

private lemma sum_Ioc_eq_sum_range_of_periodic {M : ℕ} (hM : 1 ≤ M) {F : ℤ → ℂ}
    (hper : ∀ n : ℤ, F (n + (M : ℤ)) = F n) (X : ℤ) :
    ∑ n ∈ Finset.Ioc X (X + (M : ℤ)), F n = ∑ r ∈ Finset.range M, F (r : ℤ) := by
  have hIoc : ∑ n ∈ Finset.Ioc X (X + (M : ℤ)), F n =
      ∑ j ∈ Finset.range M, F (X + 1 + (j : ℤ)) := by
    symm
    refine Finset.sum_nbij' (fun j : ℕ ↦ X + 1 + (j : ℤ)) (fun n : ℤ ↦ (n - X - 1).toNat)
      ?_ ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ioc]; omega
    · intro n hn; rw [Finset.mem_Ioc] at hn; rw [Finset.mem_range]; omega
    · intro j _; omega
    · intro n hn; rw [Finset.mem_Ioc] at hn; omega
    · exact fun _ _ ↦ rfl
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hM
  rw [add_comm 1 m] at hper hIoc ⊢
  have hstep (Y : ℤ) : ∑ j ∈ Finset.range (m + 1), F (Y + 1 + (j : ℤ)) =
      ∑ j ∈ Finset.range (m + 1), F (Y + (j : ℤ)) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun j ↦ F (Y + (j : ℤ)))]
    have h1 : (∑ k ∈ Finset.range m, F (Y + 1 + (k : ℤ))) =
        ∑ k ∈ Finset.range m, F (Y + ((k + 1 : ℕ) : ℤ)) :=
      Finset.sum_congr rfl fun k _ ↦ by push_cast; ring_nf
    have h2 : F (Y + 1 + (m : ℤ)) = F (Y + ((0 : ℕ) : ℤ)) := by
      rw [Nat.cast_zero, add_zero,
        show Y + 1 + (m : ℤ) = Y + ((m + 1 : ℕ) : ℤ) by push_cast; ring]
      exact hper Y
    rw [h1, h2]
  have hall (Z : ℤ) : ∑ j ∈ Finset.range (m + 1), F (Z + (j : ℤ)) =
      ∑ r ∈ Finset.range (m + 1), F (r : ℤ) := by
    induction Z using Int.induction_on with
    | zero => simp
    | succ k ih => rw [← ih]; exact hstep k
    | pred k ih =>
      rw [← ih, ← hstep (-(k : ℤ) - 1)]
      exact Finset.sum_congr rfl fun j _ ↦ by ring_nf
  rw [hIoc, show (∑ j ∈ Finset.range (m + 1), F (X + 1 + (j : ℤ))) =
      ∑ j ∈ Finset.range (m + 1), F ((X + 1) + (j : ℤ)) from rfl, hall (X + 1)]

/-- Single-period interval vanishing $\sum_{n = X + 1}^{X + p^2} \psi_{p,m}(n) = 0$ for prime $p$,
$p \nmid m$, and any integer $X \in \mathbb{Z}$. -/
theorem sum_Ioc_fermatQuotientPhase_sq {p : ℕ} {m : ℤ} (hp : p.Prime) (hm : ¬ (p : ℤ) ∣ m)
    (X : ℤ) :
    ∑ n ∈ Finset.Ioc X (X + (p : ℤ) ^ 2), Int.fermatQuotientPhase p m n = 0 := by
  have hM : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
  have hper (n : ℤ) :
      Int.fermatQuotientPhase p m (n + ((p ^ 2 : ℕ) : ℤ)) = Int.fermatQuotientPhase p m n := by
    simpa [Nat.cast_pow] using fermatQuotientPhase_add_mul_sq hp m n 1
  rw [show (p : ℤ) ^ 2 = ((p ^ 2 : ℕ) : ℤ) by push_cast; rfl,
    sum_Ioc_eq_sum_range_of_periodic hM hper X, sum_range_fermatQuotientPhase_sq hp hm]

/-- **Complete $p^2$-period vanishing**: for prime $p$ and $p \nmid m$,
$\sum_{n = X + 1}^{X + k p^2} \psi_{p,m}(n) = 0$ for every $X \in \mathbb{Z}$ and $k \in
\mathbb{N}$. -/
theorem sum_Ioc_fermatQuotientPhase_sq_mul {p : ℕ} {m : ℤ} (hp : p.Prime) (hm : ¬ (p : ℤ) ∣ m)
    (X : ℤ) (k : ℕ) :
    ∑ n ∈ Finset.Ioc X (X + (k : ℤ) * (p : ℤ) ^ 2), Int.fermatQuotientPhase p m n = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hle₁ : X ≤ X + (k : ℤ) * (p : ℤ) ^ 2 := by nlinarith [sq_nonneg (p : ℤ)]
    have hle₂ : X + (k : ℤ) * (p : ℤ) ^ 2 ≤ X + ((k + 1 : ℕ) : ℤ) * (p : ℤ) ^ 2 := by
      push_cast; nlinarith [sq_nonneg (p : ℤ)]
    have hunion : Finset.Ioc X (X + ((k + 1 : ℕ) : ℤ) * (p : ℤ) ^ 2) =
        Finset.Ioc X (X + (k : ℤ) * (p : ℤ) ^ 2) ∪
          Finset.Ioc (X + (k : ℤ) * (p : ℤ) ^ 2)
            ((X + (k : ℤ) * (p : ℤ) ^ 2) + (p : ℤ) ^ 2) := by
      rw [show (X + (k : ℤ) * (p : ℤ) ^ 2) + (p : ℤ) ^ 2 =
          X + ((k + 1 : ℕ) : ℤ) * (p : ℤ) ^ 2 by push_cast; ring]
      exact (Finset.Ioc_union_Ioc_eq_Ioc hle₁ hle₂).symm
    have hdisj : Disjoint (Finset.Ioc X (X + (k : ℤ) * (p : ℤ) ^ 2))
        (Finset.Ioc (X + (k : ℤ) * (p : ℤ) ^ 2)
          ((X + (k : ℤ) * (p : ℤ) ^ 2) + (p : ℤ) ^ 2)) := by
      rw [Finset.disjoint_left]
      intro n hn₁ hn₂; rw [Finset.mem_Ioc] at hn₁ hn₂; omega
    rw [hunion, Finset.sum_union hdisj, ih,
      sum_Ioc_fermatQuotientPhase_sq hp hm (X + (k : ℤ) * (p : ℤ) ^ 2), add_zero]

end PaperLib.Int
