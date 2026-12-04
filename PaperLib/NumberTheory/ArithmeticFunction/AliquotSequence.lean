module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.FactorisationProperties

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Aliquot Sums and Lenstra's Arbitrarily Long Increasing Sequences

This module defines the aliquot sum $s(n) = \sum_{d \in n.\mathrm{properDivisors}} d$
(`Nat.aliquotSum`), establishes its algebraic and number-theoretic API (characterizations of
`Nat.Perfect`, `Nat.Abundant`, and `Nat.Deficient`, prime-power and coprime product formulas, and
the strict growth criterion `Nat.lt_aliquotSum_of_twelve_dvd` for nonzero multiples of $12$),
verifies small witnesses ($6$, $12$, and the $6$-step increasing chain starting at $30$), and proves
**H. W. Lenstra Jr.'s theorem** (AMM Problem 6064, 1975/1977) on the existence of arbitrarily long
strictly increasing aliquot sequences unconditionally under standard Lean axioms.

## Main declarations

- `Nat.aliquotSum`, `Nat.aliquotSum_def`: the aliquot sum $s(n)$ on `ℕ`.
- `Nat.aliquotSum_zero`, `Nat.aliquotSum_one`, `Nat.aliquotSum_add_self`,
  `Nat.aliquotSum_eq_sigma_one_sub`, `Nat.Prime.aliquotSum_eq_one`, `Nat.aliquotSum_prime_pow`,
  `Nat.aliquotSum_eq_zero_iff`, `Nat.aliquotSum_pos_iff`: elementary API and characterizations.
- `Nat.perfect_iff_aliquotSum_eq`, `Nat.abundant_iff_lt_aliquotSum`,
  `Nat.deficient_iff_aliquotSum_lt`: characterizations of perfect, abundant, and deficient numbers.
- `Nat.Coprime.aliquotSum_mul`, `Nat.aliquotSum_twelve_mul_prime`: coprime product formula and
  evaluation $s(12p) = 16p + 28$ for primes $p > 3$.
- `Nat.lt_aliquotSum_of_twelve_dvd`: sufficient criterion $n < s(n)$ whenever $n \neq 0$ and
  $12 \mid n$.
- `Nat.aliquotSum_six`, `Nat.aliquotSum_twelve`, `Nat.aliquotSum_thirty_strictMono`: concrete
  computations and a $6$-step strictly increasing witness starting at $30$.
- `Nat.exists_strictMono_aliquotSum_iterate`, `Nat.exists_strictMono_aliquotSum_iterate_fin`:
  H. W. Lenstra Jr.'s theorem guaranteeing arbitrarily long strictly increasing aliquot chains.
-/

namespace Nat

open Finset
open scoped ArithmeticFunction.sigma Function

section AliquotBasic

/-- The aliquot sum $s(n) = \sum_{d \in n.\mathrm{properDivisors}} d$ of a natural number `n`. -/
@[expose] public def aliquotSum (n : ℕ) : ℕ :=
  ∑ d ∈ n.properDivisors, d

/-- Definitional unfolding of `Nat.aliquotSum`. -/
public theorem aliquotSum_def (n : ℕ) : n.aliquotSum = ∑ d ∈ n.properDivisors, d :=
  rfl

@[simp, grind =]
public theorem aliquotSum_zero : aliquotSum 0 = 0 := by
  simp [aliquotSum_def]

@[simp, grind =]
public theorem aliquotSum_one : aliquotSum 1 = 0 := by
  simp [aliquotSum_def]

/-- For every natural number `n`, `n.aliquotSum + n = σ 1 n`. -/
public theorem aliquotSum_add_self (n : ℕ) : n.aliquotSum + n = σ 1 n := by
  rw [aliquotSum_def, ArithmeticFunction.sigma_one_apply,
    sum_divisors_eq_sum_properDivisors_add_self]

/-- For every natural number `n`, `n.aliquotSum = σ 1 n - n`. -/
public theorem aliquotSum_eq_sigma_one_sub (n : ℕ) : n.aliquotSum = σ 1 n - n := by
  rw [← aliquotSum_add_self n, Nat.add_sub_cancel]

/-- For a prime `p`, the aliquot sum `p.aliquotSum` equals `1`. -/
@[simp, grind =]
public theorem Prime.aliquotSum_eq_one {p : ℕ} (hp : p.Prime) : p.aliquotSum = 1 := by
  simp [aliquotSum_def, hp.properDivisors]

/-- For a prime `p` and exponent `e`, `(p ^ e).aliquotSum = ∑ j ∈ range e, p ^ j`. -/
public theorem aliquotSum_prime_pow {p e : ℕ} (hp : p.Prime) :
    (p ^ e).aliquotSum = ∑ j ∈ Finset.range e, p ^ j := by
  simp [aliquotSum_def, properDivisors_prime_pow hp]

/-- The aliquot sum vanishes if and only if `n = 0` or `n = 1`. -/
@[simp, grind =]
public theorem aliquotSum_eq_zero_iff (n : ℕ) : n.aliquotSum = 0 ↔ n = 0 ∨ n = 1 := by
  rcases le_or_gt n 1 with hle | hgt
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl <;> simp
  · refine ⟨fun h ↦ ?_, ?_⟩
    · have h1mem : 1 ∈ n.properDivisors := one_mem_properDivisors_iff_one_lt.mpr hgt
      have h1le : 1 ≤ n.aliquotSum := by
        rw [aliquotSum_def]
        exact Finset.single_le_sum (f := fun d ↦ d) (fun _ _ ↦ Nat.zero_le _) h1mem
      omega
    · rintro (rfl | rfl) <;> simp at hgt

/-- The aliquot sum is strictly positive if and only if `1 < n`. -/
@[simp, grind =]
public theorem aliquotSum_pos_iff (n : ℕ) : 0 < n.aliquotSum ↔ 1 < n := by
  rw [Nat.pos_iff_ne_zero, ne_eq, aliquotSum_eq_zero_iff]
  omega

/-- A nonzero natural number `n` is perfect if and only if `n.aliquotSum = n`. -/
public theorem perfect_iff_aliquotSum_eq {n : ℕ} (hn : n ≠ 0) :
    n.Perfect ↔ n.aliquotSum = n := by
  rw [aliquotSum_def, perfect_iff_sum_properDivisors (Nat.pos_of_ne_zero hn)]

/-- A natural number `n` is abundant if and only if `n < n.aliquotSum`. -/
public theorem abundant_iff_lt_aliquotSum (n : ℕ) : n.Abundant ↔ n < n.aliquotSum := by
  rw [aliquotSum_def, Abundant]

/-- A natural number `n` is deficient if and only if `n.aliquotSum < n`. -/
public theorem deficient_iff_aliquotSum_lt (n : ℕ) : n.Deficient ↔ n.aliquotSum < n := by
  rw [aliquotSum_def, Deficient]

/-- For coprime `m` and `n`, `(m * n).aliquotSum = σ 1 m * σ 1 n - m * n`. -/
public theorem Coprime.aliquotSum_mul {m n : ℕ} (h : m.Coprime n) :
    (m * n).aliquotSum = σ 1 m * σ 1 n - m * n := by
  rw [aliquotSum_eq_sigma_one_sub, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h]

/-- For every prime `p > 3`, `(12 * p).aliquotSum = 16 * p + 28`. -/
public theorem aliquotSum_twelve_mul_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    (12 * p).aliquotSum = 16 * p + 28 := by
  have hcop : (12 : ℕ).Coprime p :=
    (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ by
      have := Nat.le_of_dvd (by decide) hdvd
      have := hp.two_le
      interval_cases p <;> contradiction).symm
  have h12 : σ 1 12 = 28 := by decide
  have hp_sig : σ 1 p = p + 1 := by
    rw [← aliquotSum_add_self, hp.aliquotSum_eq_one, Nat.add_comm]
  rw [hcop.aliquotSum_mul, h12, hp_sig]
  omega

/-- Every nonzero multiple of `12` has strictly larger aliquot sum than itself. -/
public theorem lt_aliquotSum_of_twelve_dvd {n : ℕ} (hn : n ≠ 0) (h12 : 12 ∣ n) :
    n < n.aliquotSum := by
  rcases h12 with ⟨t, rfl⟩
  have ht : 0 < t := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hn
  let S : Finset ℕ := {t, 2 * t, 3 * t, 4 * t, 6 * t, 12 * t}
  have hS_sub : S ⊆ (12 * t).divisors := by
    intro d hd
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hd
    refine mem_divisors.mpr ⟨?_, hn⟩
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨12, by ring⟩
    · exact ⟨6, by ring⟩
    · exact ⟨4, by ring⟩
    · exact ⟨3, by ring⟩
    · exact ⟨2, by ring⟩
    · exact ⟨1, by ring⟩
  have hsum_S : ∑ d ∈ S, d = 28 * t := by
    have h12' : t ∉ ({2 * t, 3 * t, 4 * t, 6 * t, 12 * t} : Finset ℕ) := by simp; omega
    have h23 : 2 * t ∉ ({3 * t, 4 * t, 6 * t, 12 * t} : Finset ℕ) := by simp; omega
    have h34 : 3 * t ∉ ({4 * t, 6 * t, 12 * t} : Finset ℕ) := by simp; omega
    have h46 : 4 * t ∉ ({6 * t, 12 * t} : Finset ℕ) := by simp; omega
    have h612 : 6 * t ∉ ({12 * t} : Finset ℕ) := by simp; omega
    simp only [S, Finset.sum_insert h12', Finset.sum_insert h23, Finset.sum_insert h34,
      Finset.sum_insert h46, Finset.sum_insert h612, Finset.sum_singleton]
    ring
  have h28 : 28 * t ≤ σ 1 (12 * t) := by
    rw [ArithmeticFunction.sigma_one_apply, ← hsum_S]
    exact Finset.sum_le_sum_of_subset hS_sub
  have hal := aliquotSum_add_self (12 * t)
  omega

end AliquotBasic

section Witnesses

/-- Concrete witness: `6` is perfect, with `aliquotSum 6 = 6`. -/
public theorem aliquotSum_six : (6 : ℕ).aliquotSum = 6 := by
  decide

/-- Concrete witness: `aliquotSum 12 = 16`. -/
public theorem aliquotSum_twelve : (12 : ℕ).aliquotSum = 16 := by
  decide

/-- Concrete witness of a `6`-step strictly increasing aliquot sequence starting at `30`:
`[30, 42, 54, 66, 78, 90, 144]`. -/
public theorem aliquotSum_thirty_strictMono :
    StrictMono (fun i : Fin 7 ↦ Nat.aliquotSum^[i.1] 30) := by
  have h01 : Nat.aliquotSum^[0] 30 = 30 := rfl
  have h1 : Nat.aliquotSum^[1] 30 = 42 := by decide
  have h2 : Nat.aliquotSum^[2] 30 = 54 := by decide
  have h3 : Nat.aliquotSum^[3] 30 = 66 := by decide
  have h4 : Nat.aliquotSum^[4] 30 = 78 := by decide
  have h5 : Nat.aliquotSum^[5] 30 = 90 := by decide
  have h6 : Nat.aliquotSum^[6] 30 = 144 := by decide
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

end Witnesses

section LenstraTheorem

private lemma prime_gt_and_zmodEq_neg_one {M : ℕ} (hM : M ≠ 0) :
    ∃ q : ℕ, 28 < q ∧ q.Prime ∧ (q : ℤ) ≡ -1 [ZMOD M] := by
  have hcop : IsCoprime (-1 : ℤ) M := by
    refine ⟨-1, 0, ?_⟩
    ring
  obtain ⟨q, hq_gt, hq_prime, hq_mod⟩ := Nat.forall_exists_prime_gt_and_zmodEq 28 hM hcop
  exact ⟨q, hq_gt, hq_prime, hq_mod⟩

private lemma exists_decreasing_prime_chain (r : ℕ) :
    ∃ q : Fin r → ℕ,
      (∀ j : Fin r, 28 < q j ∧ (q j).Prime) ∧
      (∀ j : Fin r,
        ((q j : ℤ) ≡ -1 [ZMOD (12 * ∏ t : Fin r, if j < t then (q t) ^ 2 else 1 : ℕ)])) := by
  induction r with
  | zero =>
    exact ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
  | succ r ih =>
    obtain ⟨q_tail, htail_p, htail_mod⟩ := ih
    let M0 : ℕ := 12 * ∏ t : Fin r, (q_tail t) ^ 2
    have hM0_ne : M0 ≠ 0 := by
      refine mul_ne_zero (by decide) (Finset.prod_ne_zero_iff.mpr fun t _ ↦ ?_)
      exact pow_ne_zero 2 (htail_p t).2.ne_zero
    obtain ⟨q0, hq0_gt, hq0_prime, hq0_mod⟩ := prime_gt_and_zmodEq_neg_one hM0_ne
    let q : Fin (r + 1) → ℕ := Fin.cases q0 q_tail
    refine ⟨q, ?_, ?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => exact ⟨hq0_gt, hq0_prime⟩
      | succ j => exact htail_p j
    · intro j
      cases j using Fin.cases with
      | zero =>
        have hprod : (∏ t : Fin (r + 1), if (0 : Fin (r + 1)) < t then q t ^ 2 else 1) =
            ∏ t : Fin r, q_tail t ^ 2 := by
          rw [Fin.prod_univ_succ]
          simp [q, Fin.succ_pos]
        simpa [q, hprod, M0] using hq0_mod
      | succ j =>
        have hprod :
            (∏ t : Fin (r + 1), if j.succ < t then q t ^ 2 else 1) =
              ∏ t : Fin r, if j < t then q_tail t ^ 2 else 1 := by
          rw [Fin.prod_univ_succ]
          have h0 : ¬ (j.succ < (0 : Fin (r + 1))) := not_lt_of_ge (Fin.zero_le _)
          simp [q, h0, Fin.succ_lt_succ_iff]
        simpa [q, hprod] using htail_mod j

private lemma sixteen_isUnit_zmod_sq {q : ℕ} (hq28 : 28 < q) (hq : q.Prime) :
    IsUnit (16 : ZMod (q ^ 2)) := by
  have hq2 : q ≠ 2 := by omega
  have hcop2 : (2 : ℕ).Coprime q :=
    Nat.Prime.coprime_iff_not_dvd prime_two |>.mpr fun h ↦
      hq2 ((Nat.prime_dvd_prime_iff_eq prime_two hq).mp h).symm
  have hcop16 : (16 : ℕ).Coprime (q ^ 2) := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num]
    exact hcop2.pow 4 2
  rw [show (16 : ZMod (q ^ 2)) = ((16 : ℕ) : ZMod (q ^ 2)) by norm_num]
  exact (ZMod.isUnit_iff_coprime 16 (q ^ 2)).mpr hcop16

private lemma zmod_mul_add_eq_of_eq_inv_mul_sub {N : ℕ} (h16 : IsUnit (16 : ZMod N))
    (c : ZMod N) :
    let r : ZMod N := (16 : ZMod N)⁻¹ * (c - 28)
    (16 : ZMod N) * r + 28 = c := by
  intro r
  have hmul : (16 : ZMod N) * (16 : ZMod N)⁻¹ = 1 := ZMod.mul_inv_of_unit _ h16
  calc (16 : ZMod N) * ((16 : ZMod N)⁻¹ * (c - 28)) + 28
      = ((16 : ZMod N) * (16 : ZMod N)⁻¹) * (c - 28) + 28 := by ring
    _ = 1 * (c - 28) + 28 := by rw [hmul]
    _ = c := by ring

private lemma lenstra_mod_step {m_i q M : ℕ} (hq : q.Prime) (hm_pos : 0 < m_i)
    (hq_mod : (m_i : ℤ) ≡ q [ZMOD (q ^ 2)]) (hM_dvd : (M : ℤ) ∣ (q : ℤ) + 1) :
    (m_i.aliquotSum : ℤ) ≡ -(m_i : ℤ) [ZMOD M] := by
  have hq2_dvd_sub : ((q ^ 2 : ℕ) : ℤ) ∣ (m_i : ℤ) - q :=
    Int.modEq_iff_dvd.mp hq_mod.symm
  have hq_dvd_mi : q ∣ m_i := by
    have hq_dvd_q2 : (q : ℤ) ∣ (q ^ 2 : ℕ) :=
      Int.natCast_dvd_natCast.mpr (dvd_pow_self q (by decide))
    have hq_dvd_sub : (q : ℤ) ∣ (m_i : ℤ) - q := hq_dvd_q2.trans hq2_dvd_sub
    have hq_dvd_int : (q : ℤ) ∣ m_i := by
      have := Int.dvd_add hq_dvd_sub (dvd_refl (q : ℤ))
      simpa using this
    exact Int.natCast_dvd_natCast.mp hq_dvd_int
  have hq2_not_dvd_mi : ¬ q ^ 2 ∣ m_i := by
    intro hdiv
    have hdiv_int : ((q ^ 2 : ℕ) : ℤ) ∣ (m_i : ℤ) := Int.natCast_dvd_natCast.mpr hdiv
    have hq2_dvd_q : ((q ^ 2 : ℕ) : ℤ) ∣ (q : ℤ) := by
      have := Int.dvd_sub hdiv_int hq2_dvd_sub
      simpa using this
    have hq2_dvd_q_nat : q ^ 2 ∣ q := Int.natCast_dvd_natCast.mp hq2_dvd_q
    have hle : q ^ 2 ≤ q := Nat.le_of_dvd hq.pos hq2_dvd_q_nat
    have hlt : q < q ^ 2 := by
      rw [sq]
      exact lt_mul_of_one_lt_right hq.pos hq.one_lt
    omega
  obtain ⟨b, hb_eq⟩ := hq_dvd_mi
  have hq_not_dvd_b : ¬ q ∣ b := by
    intro hqb
    apply hq2_not_dvd_mi
    rw [hb_eq, sq]
    exact mul_dvd_mul_left q hqb
  have hcop : q.Coprime b := hq.coprime_iff_not_dvd.mpr hq_not_dvd_b
  have hm_ne : m_i ≠ 0 := hm_pos.ne'
  have h_sig_q : σ 1 q = q + 1 := by
    rw [← aliquotSum_add_self, hq.aliquotSum_eq_one, Nat.add_comm]
  have h_al : m_i.aliquotSum = (q + 1) * σ 1 b - q * b := by
    rw [aliquotSum_eq_sigma_one_sub, hb_eq,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, h_sig_q]
  have hq_b_le : q * b ≤ (q + 1) * σ 1 b := by
    have hb_ne : b ≠ 0 := fun hb0 ↦ hm_ne (hb_eq.trans (by rw [hb0, mul_zero]))
    have hb_le : b ≤ σ 1 b := by
      rw [ArithmeticFunction.sigma_one_apply]
      exact Finset.single_le_sum (f := fun d ↦ d)
        (fun _ _ ↦ Nat.zero_le _) (mem_divisors_self b hb_ne)
    nlinarith
  have h_al_int : (m_i.aliquotSum : ℤ) = ((q : ℤ) + 1) * (σ 1 b : ℤ) - (m_i : ℤ) := by
    rw [h_al, Int.ofNat_sub hq_b_le, hb_eq]
    push_cast
    ring
  rw [h_al_int]
  have hM_mul : (M : ℤ) ∣ ((q : ℤ) + 1) * (σ 1 b : ℤ) := hM_dvd.mul_right _
  have hmod_zero : ((q : ℤ) + 1) * (σ 1 b : ℤ) ≡ 0 [ZMOD M] := Int.modEq_zero_iff_dvd.mpr hM_mul
  simpa using hmod_zero.sub_right (m_i : ℤ)

private lemma lenstra_exists_start_prime (r : ℕ) (q : Fin r → ℕ)
    (hq : ∀ j : Fin r, 28 < q j ∧ (q j).Prime)
    (hq_mod : ∀ j : Fin r,
      ((q j : ℤ) ≡ -1 [ZMOD (12 * ∏ t : Fin r, if j < t then q t ^ 2 else 1 : ℕ)])) :
    ∃ p : ℕ, 28 < p ∧ p.Prime ∧ (p : ℤ) ≡ -1 [ZMOD 12] ∧
      ∀ j : Fin r, (16 * (p : ℤ) + 28) ≡ (-1 : ℤ) ^ (j : ℕ) * (q j : ℤ) [ZMOD (q j ^ 2 : ℕ)] := by
  have hq_pairwise : ∀ j t : Fin r, j < t → (q j).Coprime (q t) := by
    intro j t hjt
    have hqj := (hq j).2
    have hqt := (hq t).2
    refine (hqt.coprime_iff_not_dvd.mpr (fun hdvd ↦ ?_)).symm
    have hqt2_dvd : q t ^ 2 ∣ 12 * ∏ s : Fin r, if j < s then q s ^ 2 else 1 := by
      refine dvd_mul_of_dvd_right ?_ 12
      have hterm := Finset.dvd_prod_of_mem (f := fun s : Fin r ↦ if j < s then q s ^ 2 else 1)
        (Finset.mem_univ t)
      simpa [hjt] using hterm
    have hqt_dvd_prod : (q t : ℤ) ∣ (12 * ∏ s : Fin r, if j < s then q s ^ 2 else 1 : ℕ) :=
      Int.natCast_dvd_natCast.mpr ((dvd_pow_self (q t) (by decide : 2 ≠ 0)).trans hqt2_dvd)
    have hqt_dvd_qj_add : (q t : ℤ) ∣ (q j : ℤ) + 1 := by
      have := Int.modEq_iff_dvd.mp (hq_mod j).symm
      have hsub : ((q j : ℤ) - (-1)) = (q j : ℤ) + 1 := by ring
      rw [hsub] at this
      exact hqt_dvd_prod.trans this
    have hqt_dvd_qj : (q t : ℤ) ∣ (q j : ℤ) := Int.natCast_dvd_natCast.mpr hdvd
    have hqt_dvd_one : (q t : ℤ) ∣ 1 := by
      have := Int.dvd_sub hqt_dvd_qj_add hqt_dvd_qj
      simpa using this
    have hqt_dvd_one_nat : q t ∣ 1 := Int.natCast_dvd_natCast.mp hqt_dvd_one
    exact hqt.not_dvd_one hqt_dvd_one_nat
  have hq_ne : ∀ j t : Fin r, j ≠ t → (q j).Coprime (q t) := by
    intro j t hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hq_pairwise j t hlt
    · exact (hq_pairwise t j hgt).symm
  let idxs : List (Option (Fin r)) := none :: (List.finRange r).map some
  let s : Option (Fin r) → ℕ
    | none => 12
    | some j => q j ^ 2
  let a : Option (Fin r) → ℕ
    | none => 11
    | some j =>
      let c : ZMod (q j ^ 2) := (((-1 : ℤ) ^ (j : ℕ) * (q j : ℤ) : ℤ) : ZMod (q j ^ 2))
      ((16 : ZMod (q j ^ 2))⁻¹ * (c - 28)).val
  have hco : idxs.Pairwise (Nat.Coprime on s) := by
    rw [List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
      have hqj_gt := (hq j).1
      have hqj_p := (hq j).2
      have hcop12 : (12 : ℕ).Coprime (q j) :=
        (hqj_p.coprime_iff_not_dvd.mpr fun hdvd ↦ by
          have := Nat.le_of_dvd (by decide) hdvd
          omega).symm
      exact hcop12.pow_right 2
    · rw [List.pairwise_map]
      refine List.nodup_finRange r |>.pairwise_of_forall_ne fun j _ t _ hjt ↦ ?_
      exact (hq_ne j t hjt).pow 2 2
  let crt := Nat.chineseRemainderOfList a s idxs hco
  let k : ℕ := crt.1
  have hk_none : k ≡ 11 [MOD 12] := by
    simpa [k, s, a, idxs] using crt.2 none (by simp [idxs])
  have hk_some : ∀ j : Fin r, k ≡ a (some j) [MOD q j ^ 2] := fun j ↦ by
    apply crt.2 (some j)
    simp [idxs, List.mem_finRange]
  let M : ℕ := (idxs.map s).prod
  have hM_ne : M ≠ 0 := by
    refine List.prod_ne_zero (fun hmem ↦ ?_)
    rcases List.mem_map.mp hmem with ⟨x, _, hx⟩
    cases x with
    | none => simp [s] at hx
    | some j =>
      have := (hq j).2.ne_zero
      simp [s, this] at hx
  have hM_eq : M = 12 * ∏ j : Fin r, q j ^ 2 := by
    simp only [M, idxs, List.map_cons, List.map_map, List.prod_cons, s, Function.comp_def]
    rw [← List.ofFn_eq_map (f := fun j : Fin r ↦ q j ^ 2), Fin.prod_ofFn]
  have hcop_k_M : k.Coprime M := by
    rw [hM_eq]
    refine Nat.Coprime.mul_right ?_ (Nat.Coprime.prod_right fun j _ ↦ ?_)
    · have h12 : k.gcd 12 = (11 : ℕ).gcd 12 := hk_none.gcd_eq
      rw [Nat.coprime_iff_gcd_eq_one, h12]
      decide
    · refine Nat.Coprime.pow_right 2 ((hq j).2.coprime_iff_not_dvd.mpr (fun hdvd ↦ ?_)).symm
      have hqj_gt := (hq j).1
      have hqj_p := (hq j).2
      let _ : NeZero (q j ^ 2) := ⟨pow_ne_zero 2 hqj_p.ne_zero⟩
      have hk_mod_qj2 : (k : ZMod (q j ^ 2)) = (a (some j) : ZMod (q j ^ 2)) :=
        (ZMod.natCast_eq_natCast_iff k (a (some j)) (q j ^ 2)).mpr (hk_some j)
      have ha_eq : (a (some j) : ZMod (q j ^ 2)) =
          (16 : ZMod (q j ^ 2))⁻¹ *
            (((((-1 : ℤ) ^ (j : ℕ) * (q j : ℤ) : ℤ) : ZMod (q j ^ 2))) - 28) := by
        dsimp [a]
        exact ZMod.natCast_zmod_val _
      have h16_eq : (16 : ZMod (q j ^ 2)) * (k : ZMod (q j ^ 2)) + 28 =
          ((((-1 : ℤ) ^ (j : ℕ) * (q j : ℤ) : ℤ) : ZMod (q j ^ 2))) := by
        rw [hk_mod_qj2, ha_eq]
        exact zmod_mul_add_eq_of_eq_inv_mul_sub (sixteen_isUnit_zmod_sq hqj_gt hqj_p) _
      have hmod_int :
          (16 * (k : ℤ) + 28) ≡ (-1 : ℤ) ^ (j : ℕ) * (q j : ℤ) [ZMOD (q j ^ 2 : ℕ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]
        simpa [Int.cast_add, Int.cast_mul, Int.cast_ofNat] using h16_eq
      have hq_dvd_sq : (q j : ℤ) ∣ (q j ^ 2 : ℕ) :=
        Int.natCast_dvd_natCast.mpr (dvd_pow_self (q j) (by decide))
      have hmod_qj : (16 * (k : ℤ) + 28) ≡ (-1 : ℤ) ^ (j : ℕ) * (q j : ℤ) [ZMOD (q j : ℕ)] :=
        hmod_int.of_dvd hq_dvd_sq
      have hqj_dvd_k : (q j : ℤ) ∣ k := Int.natCast_dvd_natCast.mpr hdvd
      have hqj_dvd_rhs : (q j : ℤ) ∣ (-1 : ℤ) ^ (j : ℕ) * (q j : ℤ) := dvd_mul_left _ _
      have hqj_dvd_lhs : (q j : ℤ) ∣ 16 * (k : ℤ) + 28 :=
        (hmod_qj.dvd_iff).mpr hqj_dvd_rhs
      have hqj_dvd_28 : (q j : ℤ) ∣ 28 := by
        have := Int.dvd_sub hqj_dvd_lhs (hqj_dvd_k.mul_left 16)
        simpa using this
      have hqj_dvd_28_nat : q j ∣ 28 := Int.natCast_dvd_natCast.mp hqj_dvd_28
      have hle : q j ≤ 28 := Nat.le_of_dvd (by decide) hqj_dvd_28_nat
      omega
  obtain ⟨p, hp_gt, hp_prime, hp_mod_M⟩ := Nat.forall_exists_prime_gt_and_modEq 28 hM_ne hcop_k_M
  refine ⟨p, hp_gt, hp_prime, ?_, ?_⟩
  · have hp_mod_12 : p ≡ k [MOD 12] := hp_mod_M.of_dvd (by rw [hM_eq]; exact dvd_mul_right 12 _)
    have hp_mod_11 : p ≡ 11 [MOD 12] := hp_mod_12.trans hk_none
    have hp_int : (p : ℤ) ≡ 11 [ZMOD 12] := Int.natCast_modEq_iff.mpr hp_mod_11
    exact hp_int.trans (by decide : (11 : ℤ) ≡ -1 [ZMOD 12])
  · intro j
    have hqj_gt := (hq j).1
    have hqj_p := (hq j).2
    let _ : NeZero (q j ^ 2) := ⟨pow_ne_zero 2 hqj_p.ne_zero⟩
    have hqj2_dvd_M : q j ^ 2 ∣ M := by
      rw [hM_eq]
      exact dvd_mul_of_dvd_right
        (Finset.dvd_prod_of_mem (fun t : Fin r ↦ q t ^ 2) (Finset.mem_univ j)) 12
    have hp_mod_qj2 : p ≡ a (some j) [MOD q j ^ 2] :=
      (hp_mod_M.of_dvd hqj2_dvd_M).trans (hk_some j)
    have hp_zmod : (p : ZMod (q j ^ 2)) = (a (some j) : ZMod (q j ^ 2)) :=
      (ZMod.natCast_eq_natCast_iff p (a (some j)) (q j ^ 2)).mpr hp_mod_qj2
    have ha_eq : (a (some j) : ZMod (q j ^ 2)) =
        (16 : ZMod (q j ^ 2))⁻¹ *
          (((((-1 : ℤ) ^ (j : ℕ) * (q j : ℤ) : ℤ) : ZMod (q j ^ 2))) - 28) := by
      dsimp [a]
      exact ZMod.natCast_zmod_val _
    have h16_eq : (16 : ZMod (q j ^ 2)) * (p : ZMod (q j ^ 2)) + 28 =
        ((((-1 : ℤ) ^ (j : ℕ) * (q j : ℤ) : ℤ) : ZMod (q j ^ 2))) := by
      rw [hp_zmod, ha_eq]
      exact zmod_mul_add_eq_of_eq_inv_mul_sub (sixteen_isUnit_zmod_sq hqj_gt hqj_p) _
    rw [← ZMod.intCast_eq_intCast_iff]
    simpa [Int.cast_add, Int.cast_mul, Int.cast_ofNat] using h16_eq

/-- **H. W. Lenstra Jr.'s Theorem (AMM Problem 6064, 1975/1977)**: for every `k : ℕ`, there exists
a positive integer `m` whose aliquot sequence strictly increases for at least `k` consecutive steps:
`Nat.aliquotSum^[i] m < Nat.aliquotSum^[i + 1] m` for all `i < k`. -/
public theorem exists_strictMono_aliquotSum_iterate (k : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∀ i < k, Nat.aliquotSum^[i] m < Nat.aliquotSum^[i + 1] m := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exact ⟨1, by decide, fun i hi ↦ by omega⟩
  obtain ⟨r, hk_eq⟩ : ∃ r : ℕ, k = r + 1 := ⟨k - 1, by omega⟩
  subst hk_eq
  obtain ⟨q, hq, hq_mod⟩ := exists_decreasing_prime_chain r
  obtain ⟨p, hp_gt, hp_prime, hp_mod_12, hp_mod_q⟩ := lenstra_exists_start_prime r q hq hq_mod
  let m : ℕ := 12 * p
  have hm_pos : 0 < m := by positivity
  have hm1_eq : Nat.aliquotSum^[1] m = 16 * p + 28 := by
    simpa [Function.iterate_one, m] using aliquotSum_twelve_mul_prime hp_prime (by omega)
  have hm1_pos : 0 < Nat.aliquotSum^[1] m := by rw [hm1_eq]; positivity
  have hm1_12 : 12 ∣ Nat.aliquotSum^[1] m := by
    rw [hm1_eq]
    have h12_mod : (16 * (p : ℤ) + 28) ≡ 0 [ZMOD 12] := by
      have h16 : (16 * (p : ℤ) + 28) ≡ 16 * (-1) + 28 [ZMOD 12] :=
        (hp_mod_12.mul_left 16).add_right 28
      exact h16.trans (by decide : (16 * (-1 : ℤ) + 28) ≡ 0 [ZMOD 12])
    exact Int.natCast_dvd_natCast.mp (Int.modEq_zero_iff_dvd.mp h12_mod)
  have hinv : ∀ i : ℕ, 1 ≤ i → i ≤ r + 1 →
      0 < Nat.aliquotSum^[i] m ∧ 12 ∣ Nat.aliquotSum^[i] m ∧
      ∀ j : Fin r, i - 1 ≤ (j : ℕ) →
        (Nat.aliquotSum^[i] m : ℤ) ≡ (-1 : ℤ) ^ ((j : ℕ) - (i - 1)) * (q j : ℤ)
          [ZMOD (q j ^ 2 : ℕ)] := by
    intro i hi1 hi_le
    induction i with
    | zero => omega
    | succ i ih =>
      rcases eq_or_ne i 0 with rfl | hi_ne
      · refine ⟨hm1_pos, hm1_12, fun j _ ↦ ?_⟩
        rw [hm1_eq]
        simpa using hp_mod_q j
      · have hi_ge : 1 ≤ i := Nat.pos_of_ne_zero hi_ne
        have hi_le' : i ≤ r + 1 := by omega
        obtain ⟨hmi_pos, hmi_12, hmi_mod⟩ := ih hi_ge hi_le'
        have hi_sub_lt : i - 1 < r := by omega
        let i_fin : Fin r := ⟨i - 1, hi_sub_lt⟩
        have hmi_qi : (Nat.aliquotSum^[i] m : ℤ) ≡ (q i_fin : ℤ) [ZMOD (q i_fin ^ 2 : ℕ)] := by
          have := hmi_mod i_fin (le_rfl)
          simpa [i_fin] using this
        let M_i : ℕ := 12 * ∏ t : Fin r, if i_fin < t then q t ^ 2 else 1
        have hMi_dvd : (M_i : ℤ) ∣ (q i_fin : ℤ) + 1 := by
          have := Int.modEq_iff_dvd.mp (hq_mod i_fin).symm
          have hsub : (q i_fin : ℤ) - (-1) = (q i_fin : ℤ) + 1 := by ring
          rwa [hsub] at this
        have hstep_mod : (Nat.aliquotSum^[i + 1] m : ℤ) ≡
            -(Nat.aliquotSum^[i] m : ℤ) [ZMOD M_i] := by
          rw [Function.iterate_succ_apply']
          exact lenstra_mod_step (hq i_fin).2 hmi_pos hmi_qi hMi_dvd
        have h12_dvd_Mi : 12 ∣ M_i := dvd_mul_right 12 _
        have h_next_12 : 12 ∣ Nat.aliquotSum^[i + 1] m := by
          have hmod12 : (Nat.aliquotSum^[i + 1] m : ℤ) ≡ -(Nat.aliquotSum^[i] m : ℤ) [ZMOD 12] :=
            hstep_mod.of_dvd (Int.natCast_dvd_natCast.mpr h12_dvd_Mi)
          have h12_neg : (12 : ℤ) ∣ -(Nat.aliquotSum^[i] m : ℤ) :=
            Int.dvd_neg.mpr (Int.natCast_dvd_natCast.mpr hmi_12)
          exact Int.natCast_dvd_natCast.mp ((hmod12.dvd_iff).mpr h12_neg)
        have h_next_pos : 0 < Nat.aliquotSum^[i + 1] m := by
          rw [Function.iterate_succ_apply']
          exact hmi_pos.trans (lt_aliquotSum_of_twelve_dvd hmi_pos.ne' hmi_12)
        refine ⟨h_next_pos, h_next_12, fun j hj ↦ ?_⟩
        have hj_gt : i_fin < j := by
          change i - 1 < (j : ℕ)
          omega
        have hqj2_dvd_Mi : q j ^ 2 ∣ M_i := by
          refine dvd_mul_of_dvd_right ?_ 12
          have hterm := Finset.dvd_prod_of_mem
            (f := fun t : Fin r ↦ if i_fin < t then q t ^ 2 else 1) (Finset.mem_univ j)
          simpa [hj_gt] using hterm
        have hstep_qj2 : (Nat.aliquotSum^[i + 1] m : ℤ) ≡
            -(Nat.aliquotSum^[i] m : ℤ) [ZMOD (q j ^ 2 : ℕ)] :=
          hstep_mod.of_dvd (Int.natCast_dvd_natCast.mpr hqj2_dvd_Mi)
        have hj_prev : i - 1 ≤ (j : ℕ) := by omega
        have hmi_qj := hmi_mod j hj_prev
        have hpow_eq : (j : ℕ) - (i - 1) = ((j : ℕ) - i) + 1 := by omega
        have hrhs_eq : (-1 : ℤ) ^ ((j : ℕ) - (i - 1)) * (q j : ℤ) =
            -((-1 : ℤ) ^ ((j : ℕ) - i) * (q j : ℤ)) := by
          rw [hpow_eq, pow_succ]
          ring
        have hneg_mod : -(Nat.aliquotSum^[i] m : ℤ) ≡
            (-1 : ℤ) ^ ((j : ℕ) - i) * (q j : ℤ) [ZMOD (q j ^ 2 : ℕ)] := by
          rw [hrhs_eq] at hmi_qj
          have hneg := hmi_qj.neg
          rwa [neg_neg] at hneg
        simpa using hstep_qj2.trans hneg_mod
  refine ⟨m, hm_pos, fun i hi ↦ ?_⟩
  rw [Function.iterate_succ_apply']
  rcases eq_or_ne i 0 with rfl | hi_ne
  · exact lt_aliquotSum_of_twelve_dvd hm_pos.ne' (dvd_mul_right 12 p)
  · obtain ⟨hmi_pos, hmi_12, _⟩ := hinv i (Nat.pos_of_ne_zero hi_ne) (by omega)
    exact lt_aliquotSum_of_twelve_dvd hmi_pos.ne' hmi_12

/-- Bundled `StrictMono` version of H. W. Lenstra Jr.'s theorem: for every `k : ℕ`, there exists
a positive integer `m` such that `i ↦ Nat.aliquotSum^[i.1] m` is strictly monotone on `Fin (k + 1)`.
-/
public theorem exists_strictMono_aliquotSum_iterate_fin (k : ℕ) :
    ∃ m : ℕ, 0 < m ∧ StrictMono (fun i : Fin (k + 1) ↦ Nat.aliquotSum^[i.1] m) := by
  obtain ⟨m, hm_pos, hm_step⟩ := exists_strictMono_aliquotSum_iterate k
  refine ⟨m, hm_pos, fun i j hij ↦ ?_⟩
  have hchain : ∀ d : ℕ, 0 < d → (i : ℕ) + d ≤ k →
      Nat.aliquotSum^[i.1] m < Nat.aliquotSum^[i.1 + d] m := by
    intro d hd_pos hd
    induction d with
    | zero => omega
    | succ d ih =>
      rcases eq_or_ne d 0 with rfl | hd_ne
      · exact hm_step i.1 (by omega)
      · exact (ih (Nat.pos_of_ne_zero hd_ne) (by omega)).trans (hm_step (i.1 + d) (by omega))
  have hij_lt : (i : ℕ) < (j : ℕ) := Fin.lt_def.mp hij
  have hjk : (j : ℕ) ≤ k := Nat.lt_succ_iff.mp j.isLt
  obtain ⟨d, hd_pos, hd_eq⟩ : ∃ d : ℕ, 0 < d ∧ (i : ℕ) + d = (j : ℕ) :=
    ⟨(j : ℕ) - (i : ℕ), by omega, by omega⟩
  have hlt := hchain d hd_pos (by omega)
  rwa [hd_eq] at hlt

end LenstraTheorem

end Nat
