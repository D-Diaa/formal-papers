module

public import PaperLib.RingTheory.Ideal.ChineseRemainder.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Primorial

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Primorial Lower Bounds, Chiu--Davida--Litow CRT Bounds, and Finite-Field Discrete Logarithms

This module develops three reusable number-theoretic and Chinese Remainder Theorem components:
explicit linear lower bounds on Chebyshev's $\vartheta$ function and primorials
(`PaperLib.Chebyshev.theta_ge_quarter_log_two`, `PaperLib.Nat.two_pow_le_primorial`,
`PaperLib.Nat.primesUpTo`), the exact rational and integer quotient-recovery and two's-complement
reconstruction identities of Chiu--Davida--Litow (`PaperLib.Ring.exists_crtInverse`,
`PaperLib.Ring.crtSum_mod_eq`, `PaperLib.Ring.crtQuotient_lt`,
`PaperLib.Ring.crtQuotient_real_identity`, `PaperLib.Ring.crtQuotient_nat_exact`,
`PaperLib.Ring.crtReconstruct_mod_two_pow`), and cyclic discrete-logarithm product identities in
$(\mathbb{Z}/p\mathbb{Z})^\times$ (`PaperLib.ZMod.exists_primitiveRoot_zmod`) under standard Lean
axioms.

## Main declarations

- Chebyshev primorial bounds & prime lists: `PaperLib.Chebyshev.theta_ge_quarter_log_two`,
  `PaperLib.Nat.two_pow_le_primorial`, `PaperLib.Nat.primesUpTo`, `PaperLib.Nat.primesUpTo_def`,
  `PaperLib.Nat.mem_primesUpTo`, `PaperLib.Nat.nodup_primesUpTo`,
  `PaperLib.Nat.pairwise_coprime_primesUpTo`, `PaperLib.Nat.prod_primesUpTo`,
  `PaperLib.Nat.length_primesUpTo_le`, `PaperLib.Nat.one_le_length_primesUpTo`,
  `PaperLib.Nat.primesUpTo_getElem_prime`, `PaperLib.Nat.primesUpTo_getElem_le`,
  `PaperLib.Nat.pairwise_coprime_primesUpTo_getElem`, `PaperLib.Nat.prod_primesUpTo_getElem`,
  `PaperLib.Nat.two_pow_le_prod_primesUpTo`.
- Chiu--Davida--Litow CRT bounds: `PaperLib.Ring.exists_crtInverse`,
  `PaperLib.Ring.crtSum_mod_eq`, `PaperLib.Ring.crtQuotient_lt`,
  `PaperLib.Ring.crtQuotient_real_identity`, `PaperLib.Ring.crtQuotient_nat_exact`,
  `PaperLib.Ring.crtReconstruct_mod_two_pow`.
- Discrete-log products & witnesses: `PaperLib.ZMod.exists_primitiveRoot_zmod`,
  `PaperLib.Ring.crtQuotient_witness_105`.
-/

public section

open scoped Function

namespace PaperLib

/-! ### Explicit Linear Primorial Lower Bound via `Chebyshev.theta_ge` -/

namespace Chebyshev

/-- Explicit linear lower bound on Chebyshev's $\vartheta$ function: for every $n \ge 25000$,
$\vartheta(n) \ge \frac{n}{4} \log 2$. -/
theorem theta_ge_quarter_log_two {n : ℕ} (hn : 25000 ≤ n) :
    (n : ℝ) / 4 * Real.log 2 ≤ Chebyshev.theta n := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge : (25000 : ℝ) ≤ n := by exact_mod_cast hn
  set s : ℝ := Real.sqrt n
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hn_pos
  have hs_sq : s * s = n := Real.mul_self_sqrt (by positivity)
  have hs_ge : (158 : ℝ) ≤ s := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 158)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog_sub : Real.log (s / 128) ≤ s / 128 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlog_s : Real.log s ≤ s / 128 + 6 := by
    have h128 : Real.log (128 : ℝ) = 7 * Real.log 2 := by
      rw [show (128 : ℝ) = (2 : ℝ) ^ 7 by norm_num, Real.log_pow]; norm_num
    have hsplit : Real.log s = Real.log (s / 128) + Real.log 128 := by
      rw [← Real.log_mul (by positivity) (by norm_num : (128 : ℝ) ≠ 0)]
      congr 1; ring
    linarith
  have hlog_n : Real.log n ≤ s / 64 + 12 := by
    have hns : Real.log n = 2 * Real.log s := by
      rw [← hs_sq, Real.log_mul hs_pos.ne' hs_pos.ne']; ring
    linarith
  have hlog_np1 : Real.log ((n : ℝ) + 1) ≤ s / 64 + 13 := by
    have hle : Real.log ((n : ℝ) + 1) ≤ Real.log (2 * n) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) hn_pos.ne'] at hle
    linarith
  have hprod_bound : 2 * s * Real.log n ≤ (n : ℝ) / 32 + 24 * s := by
    have hmul := mul_le_mul_of_nonneg_left hlog_n (by positivity : 0 ≤ 2 * s)
    nlinarith [hs_sq]
  have hs_le_n : 24 * s + s / 64 ≤ (n : ℝ) / 6 := by
    nlinarith [hs_ge, hs_sq]
  have hconst_le : (13 : ℝ) ≤ (n : ℝ) / 1000 := by linarith
  have hmain := Chebyshev.theta_ge n
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 :=
    lt_trans (by norm_num) Real.log_two_gt_d9
  nlinarith

end Chebyshev

namespace Nat

/-- Explicit primorial lower bound: $2^K \le (\max(25000, 4K + 4))\#$ for every
$K \in \mathbb{N}$. -/
theorem two_pow_le_primorial (K : ℕ) : 2 ^ K ≤ primorial (max 25000 (4 * K + 4)) := by
  set P : ℕ := max 25000 (4 * K + 4)
  have hP_ge : 25000 ≤ P := le_max_left _ _
  have hK_le : 4 * K ≤ P := le_trans (Nat.le_add_right _ 4) (le_max_right _ _)
  have hlog2_pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hK_real : (K : ℝ) * Real.log 2 ≤ (P : ℝ) / 4 * Real.log 2 := by
    refine mul_le_mul_of_nonneg_right ?_ hlog2_pos
    have hKP : (4 * K : ℝ) ≤ P := by exact_mod_cast hK_le
    linarith
  have htheta : (K : ℝ) * Real.log 2 ≤ Chebyshev.theta P :=
    le_trans hK_real (Chebyshev.theta_ge_quarter_log_two hP_ge)
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at htheta
  have hlog_pow : Real.log (((2 ^ K : ℕ) : ℝ)) = (K : ℝ) * Real.log 2 := by
    push_cast; rw [Real.log_pow]
  rw [← hlog_pow] at htheta
  have hpos : (0 : ℝ) < primorial P := by exact_mod_cast primorial_pos P
  have hreal : ((2 ^ K : ℕ) : ℝ) ≤ (primorial P : ℝ) :=
    (Real.log_le_log_iff (by positivity) hpos).mp htheta
  exact_mod_cast hreal

/-- Sorted list of all primes $\le P$. -/
def primesUpTo (P : ℕ) : List ℕ := (Nat.primesLE P).sort (· ≤ ·)

/-- Definitional unfolding of `Nat.primesUpTo`. -/
lemma primesUpTo_def (P : ℕ) : primesUpTo P = (Nat.primesLE P).sort (· ≤ ·) := by rfl

/-- Membership in `Nat.primesUpTo P` characterizes primes $\le P$. -/
@[simp] lemma mem_primesUpTo {P q : ℕ} : q ∈ primesUpTo P ↔ q.Prime ∧ q ≤ P := by
  rw [primesUpTo_def, Finset.mem_sort, Nat.primesLE_eq_filter_range, Finset.mem_filter,
    Finset.mem_range, Nat.lt_succ_iff, and_comm]

/-- `Nat.primesUpTo P` has no duplicate primes. -/
lemma nodup_primesUpTo (P : ℕ) : (primesUpTo P).Nodup := Finset.sort_nodup _ _

/-- Distinct primes in `Nat.primesUpTo P` are pairwise coprime. -/
lemma pairwise_coprime_primesUpTo (P : ℕ) : (primesUpTo P).Pairwise Nat.Coprime := by
  refine (nodup_primesUpTo P).imp_of_mem fun {a b} ha hb hab ↦ ?_
  have hap := (mem_primesUpTo.mp ha).1
  have hbp := (mem_primesUpTo.mp hb).1
  exact hap.coprime_iff_not_dvd.mpr fun h ↦
    hab ((Nat.prime_dvd_prime_iff_eq hap hbp).mp h)

/-- The product of `Nat.primesUpTo P` equals `primorial P`. -/
lemma prod_primesUpTo (P : ℕ) : (primesUpTo P).prod = primorial P := by
  rw [primesUpTo_def, primorial_eq_prod_primesLE]
  have hperm := Finset.sort_perm_toList (Nat.primesLE P) (· ≤ ·)
  rw [hperm.prod_eq, ← Finset.prod_toList]

/-- Length of `Nat.primesUpTo P` is at most $P$. -/
lemma length_primesUpTo_le (P : ℕ) : (primesUpTo P).length ≤ P := by
  rw [primesUpTo_def, Finset.length_sort, Nat.primesLE_eq_filter_Icc_one]
  calc
    ((Finset.Icc 1 P).filter Nat.Prime).card ≤ (Finset.Icc 1 P).card :=
      Finset.card_filter_le _ _
    _ = P := by simp

/-- Whenever $2 \le P$, `Nat.primesUpTo P` is nonempty (`1 ≤ length`). -/
lemma one_le_length_primesUpTo {P : ℕ} (hP : 2 ≤ P) : 1 ≤ (primesUpTo P).length :=
  List.length_pos_of_ne_nil (List.ne_nil_of_mem (mem_primesUpTo.mpr ⟨Nat.prime_two, hP⟩))

/-- Every indexed entry `(primesUpTo P)[k]` is prime. -/
lemma primesUpTo_getElem_prime {P : ℕ} (k : Fin (primesUpTo P).length) :
    ((primesUpTo P)[k]).Prime :=
  (mem_primesUpTo.mp (List.getElem_mem k.isLt)).1

/-- Every indexed entry `(primesUpTo P)[k]` is at most $P$. -/
lemma primesUpTo_getElem_le {P : ℕ} (k : Fin (primesUpTo P).length) :
    (primesUpTo P)[k] ≤ P :=
  (mem_primesUpTo.mp (List.getElem_mem k.isLt)).2

/-- Indexed primes `(primesUpTo P)[k]` are pairwise coprime. -/
lemma pairwise_coprime_primesUpTo_getElem (P : ℕ) :
    Pairwise (Nat.Coprime on fun k : Fin (primesUpTo P).length ↦ (primesUpTo P)[k]) := by
  intro i j hij
  have hpw := List.pairwise_iff_getElem.mp (pairwise_coprime_primesUpTo P)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact hpw i.val j.val i.isLt j.isLt hlt
  · exact (hpw j.val i.val j.isLt i.isLt hgt).symm

/-- Indexed product of `(primesUpTo P)[k]` equals `primorial P`. -/
lemma prod_primesUpTo_getElem (P : ℕ) :
    (∏ k : Fin (primesUpTo P).length, (primesUpTo P)[k]) = primorial P := by
  have hlist : (List.ofFn fun k : Fin (primesUpTo P).length ↦ (primesUpTo P)[k]) =
      primesUpTo P := List.ext_getElem (by simp) (by simp)
  rw [← List.prod_ofFn, hlist, prod_primesUpTo]

/-- Indexed prime basis lower bound: $2^K \le \prod_k q_k$ for $P = \max(25000, 4K + 4)$. -/
theorem two_pow_le_prod_primesUpTo (K : ℕ) :
    2 ^ K ≤ ∏ k : Fin (primesUpTo (max 25000 (4 * K + 4))).length,
      (primesUpTo (max 25000 (4 * K + 4)))[k] := by
  rw [prod_primesUpTo_getElem]
  exact two_pow_le_primorial K

end Nat

/-! ### Chiu--Davida--Litow Exact CRT Quotient and Reconstruction Algebra -/

namespace Ring

private lemma coprime_crtCofactor {r : ℕ} {q : Fin r → ℕ} (hcop : Pairwise (Nat.Coprime on q))
    (k : Fin r) : (q k).Coprime (crtCofactor Finset.univ q k) := by
  rw [crtCofactor_def]
  exact Nat.coprime_prod_right_iff.mpr fun j hj ↦ hcop (Finset.ne_of_mem_erase hj).symm

private lemma crtCofactor_pos {r : ℕ} {q : Fin r → ℕ} (hq : ∀ k, 2 ≤ q k) (k : Fin r) :
    0 < crtCofactor Finset.univ q k := by
  rw [crtCofactor_def]
  exact Finset.prod_pos fun j _ ↦ by have := hq j; omega

private lemma prod_pos_of_two_le {r : ℕ} {q : Fin r → ℕ} (hq : ∀ k, 2 ≤ q k) :
    0 < ∏ k : Fin r, q k :=
  Finset.prod_pos fun j _ ↦ by have := hq j; omega

private lemma crtCofactor_mul_mod_one_aux {r : ℕ} {q y : Fin r → ℕ}
    (hcop : Pairwise (Nat.Coprime on q)) (hq : ∀ k, 2 ≤ q k)
    (hy : ∀ k, (crtCofactor Finset.univ q k * y k) % q k = 1) (S : ℕ) :
    (∑ k : Fin r, ((S % q k * y k) % q k) * crtCofactor Finset.univ q k) %
      (∏ k : Fin r, q k) = S % (∏ k : Fin r, q k) := by
  set T : ℕ := ∑ k : Fin r, ((S % q k * y k) % q k) * crtCofactor Finset.univ q k
  set M : ℕ := ∏ k : Fin r, q k
  have hmod_j : ∀ j : Fin r, (T : ℤ) ≡ (S : ℤ) [ZMOD (q j : ℤ)] := fun j ↦ by
    have hj_pos : 0 < q j := by have := hq j; omega
    have : NeZero (q j) := ⟨hj_pos.ne'⟩
    have hz : ((T : ℕ) : ZMod (q j)) = (S : ZMod (q j)) := by
      simp only [T, Nat.cast_sum, Nat.cast_mul]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      have herase : (∑ k ∈ Finset.univ.erase j,
          (((S % q k * y k) % q k : ℕ) : ZMod (q j)) *
            ((crtCofactor Finset.univ q k : ℕ) : ZMod (q j))) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hdvd : q j ∣ crtCofactor Finset.univ q k :=
          dvd_crtCofactor_of_mem_of_ne (Finset.mem_univ j) (Finset.ne_of_mem_erase hk).symm
        rw [(ZMod.natCast_eq_zero_iff _ _).mpr hdvd, mul_zero]
      have hInv : ((crtCofactor Finset.univ q j : ℕ) : ZMod (q j)) * (y j : ZMod (q j)) = 1 := by
        have h1 : (((crtCofactor Finset.univ q j * y j : ℕ) : ZMod (q j))) =
            ((1 : ℕ) : ZMod (q j)) := by
          rw [← ZMod.natCast_mod, hy j]
        simpa [Nat.cast_mul] using h1
      have hSmod : (((S % q j * y j) % q j : ℕ) : ZMod (q j)) =
          (S : ZMod (q j)) * (y j : ZMod (q j)) := by
        simp only [ZMod.natCast_mod, Nat.cast_mul]
      rw [herase, add_zero, hSmod, mul_assoc, mul_comm (y j : ZMod (q j)), hInv, mul_one]
    have hzeq : ((T : ℤ) : ZMod (q j)) = ((S : ℤ) : ZMod (q j)) := by simpa using hz
    exact (ZMod.intCast_eq_intCast_iff (T : ℤ) (S : ℤ) (q j)).mp hzeq
  have hcop_int : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).Pairwise
      (IsCoprime on fun k ↦ (q k : ℤ)) := fun a _ b _ hab ↦
    Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hcop hab)
  have hmod_prod : (T : ℤ) ≡ (S : ℤ) [ZMOD ∏ k : Fin r, (q k : ℤ)] :=
    (Int.forall_modEq_iff_modEq_prod hcop_int).mp fun j _ ↦ hmod_j j
  have hM : (∏ k : Fin r, (q k : ℤ)) = (M : ℤ) := by simp [M]
  rw [hM] at hmod_prod
  exact Int.natCast_modEq_iff.mp hmod_prod

/-- Existence of modular inverses for every CRT cofactor `Ring.crtCofactor Finset.univ q k`
modulo `q k`. -/
theorem exists_crtInverse {r : ℕ} {q : Fin r → ℕ} (hcop : Pairwise (Nat.Coprime on q))
    (hq : ∀ k, 2 ≤ q k) (k : Fin r) :
    ∃ y < q k, (crtCofactor Finset.univ q k * y) % q k = 1 := by
  have hk_ge : 2 ≤ q k := hq k
  have : NeZero (q k) := ⟨by omega⟩
  have hck : (crtCofactor Finset.univ q k).Coprime (q k) := (coprime_crtCofactor hcop k).symm
  let u : (ZMod (q k))ˣ := (ZMod.unitOfCoprime (crtCofactor Finset.univ q k) hck)⁻¹
  refine ⟨(u : ZMod (q k)).val, ZMod.val_lt _, ?_⟩
  have hz : ((crtCofactor Finset.univ q k * (u : ZMod (q k)).val : ℕ) : ZMod (q k)) = 1 := by
    push_cast
    rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime (crtCofactor Finset.univ q k) hck]
    exact congrArg Units.val
      (mul_inv_cancel (ZMod.unitOfCoprime (crtCofactor Finset.univ q k) hck))
  have hval := congrArg ZMod.val hz
  have hv1 : (1 : ZMod (q k)).val = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rw [ZMod.val_natCast, hv1] at hval
  exact hval

/-- For any $S < \prod_k q_k$, the explicit CRT linear combination reconstructs $S$ modulo
$\prod_k q_k$. -/
theorem crtSum_mod_eq {r : ℕ} {q y : Fin r → ℕ} (hcop : Pairwise (Nat.Coprime on q))
    (hq : ∀ k, 2 ≤ q k) (hy : ∀ k, (crtCofactor Finset.univ q k * y k) % q k = 1)
    {S : ℕ} (hS : S < ∏ k : Fin r, q k) :
    (∑ k : Fin r, ((S % q k * y k) % q k) * crtCofactor Finset.univ q k) %
      (∏ k : Fin r, q k) = S := by
  rw [crtCofactor_mul_mod_one_aux hcop hq hy S, Nat.mod_eq_of_lt hS]

/-- When $1 \le r$ and $S < M$, the exact CRT quotient $K = T / M$ satisfies $K < r$ and
$T = S + K M$. -/
theorem crtQuotient_lt {r : ℕ} (hr : 1 ≤ r) {q y : Fin r → ℕ}
    (hcop : Pairwise (Nat.Coprime on q)) (hq : ∀ k, 2 ≤ q k)
    (hy : ∀ k, (crtCofactor Finset.univ q k * y k) % q k = 1)
    {S : ℕ} (hS : S < ∏ k : Fin r, q k) :
    let M := ∏ k : Fin r, q k
    let T := ∑ k : Fin r, ((S % q k * y k) % q k) * crtCofactor Finset.univ q k
    T / M < r ∧ T = S + (T / M) * M := by
  set M := ∏ k : Fin r, q k
  set T := ∑ k : Fin r, ((S % q k * y k) % q k) * crtCofactor Finset.univ q k
  have hM_pos : 0 < M := prod_pos_of_two_le hq
  have hmod : T % M = S := crtSum_mod_eq hcop hq hy hS
  have heq : T = S + (T / M) * M := by
    have h := Nat.mod_add_div T M
    rw [hmod, mul_comm M] at h
    exact h.symm
  have hlt : T < r * M := by
    have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin r)),
        ((S % q k * y k) % q k) * crtCofactor Finset.univ q k < M := fun k _ ↦ by
      have hk_pos : 0 < q k := by have := hq k; omega
      have hck_pos : 0 < crtCofactor Finset.univ q k := crtCofactor_pos hq k
      have hu_lt : (S % q k * y k) % q k < q k := Nat.mod_lt _ hk_pos
      calc
        ((S % q k * y k) % q k) * crtCofactor Finset.univ q k <
            q k * crtCofactor Finset.univ q k := Nat.mul_lt_mul_of_pos_right hu_lt hck_pos
        _ = M := mul_crtCofactor (Finset.mem_univ k)
    have hsum : T < ∑ _k : Fin r, M :=
      Finset.sum_lt_sum_of_nonempty hne hterm
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hsum
  exact ⟨Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt), heq⟩

/-- Exact real-valued CRT quotient identity:
$\sum_{k=0}^{r-1} \frac{u_k}{q_k} = K + \frac{S}{M}$. -/
theorem crtQuotient_real_identity {r : ℕ} {q y : Fin r → ℕ}
    (hcop : Pairwise (Nat.Coprime on q)) (hq : ∀ k, 2 ≤ q k)
    (hy : ∀ k, (crtCofactor Finset.univ q k * y k) % q k = 1)
    {S : ℕ} (hS : S < ∏ k : Fin r, q k) :
    let M := ∏ k : Fin r, q k
    let K := (∑ k : Fin r, ((S % q k * y k) % q k) * crtCofactor Finset.univ q k) / M
    ∑ k : Fin r, (((S % q k * y k) % q k : ℕ) : ℝ) / (q k : ℝ) =
      (K : ℝ) + (S : ℝ) / (M : ℝ) := by
  set M := ∏ k : Fin r, q k
  set T := ∑ k : Fin r, ((S % q k * y k) % q k) * crtCofactor Finset.univ q k
  set K := T / M
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast prod_pos_of_two_le hq
  have hmod : T % M = S := crtSum_mod_eq hcop hq hy hS
  have heq_nat : T = S + K * M := by
    have h := Nat.mod_add_div T M; rw [hmod, mul_comm M] at h; exact h.symm
  have heq_real : (∑ k : Fin r, (((S % q k * y k) % q k : ℕ) : ℝ) *
      ((crtCofactor Finset.univ q k : ℕ) : ℝ)) = (S : ℝ) + (K : ℝ) * (M : ℝ) := by
    have hR : (T : ℝ) = (S : ℝ) + (K : ℝ) * (M : ℝ) := by exact_mod_cast heq_nat
    simpa [T] using hR
  have hdiv : (∑ k : Fin r, (((S % q k * y k) % q k : ℕ) : ℝ) *
      ((crtCofactor Finset.univ q k : ℕ) : ℝ)) / (M : ℝ) = (K : ℝ) + (S : ℝ) / (M : ℝ) := by
    rw [heq_real, add_div, mul_div_cancel_right₀ _ hM_pos.ne', add_comm]
  rw [Finset.sum_div] at hdiv
  change ∑ k : Fin r, (((S % q k * y k) % q k : ℕ) : ℝ) / (q k : ℝ) = (K : ℝ) + (S : ℝ) / (M : ℝ)
  rw [← hdiv]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hq_pos : (0 : ℝ) < q k := by exact_mod_cast (show 0 < q k by have := hq k; omega)
  have hck_pos : (0 : ℝ) < ((crtCofactor Finset.univ q k : ℕ) : ℝ) := by
    exact_mod_cast crtCofactor_pos hq k
  have hmul : (q k : ℝ) * ((crtCofactor Finset.univ q k : ℕ) : ℝ) = (M : ℝ) := by
    exact_mod_cast mul_crtCofactor (Finset.mem_univ k)
  rw [← hmul, mul_div_mul_right _ _ hck_pos.ne']

/-- Chiu--Davida--Litow exact integer quotient recovery: if $4 S < M$, $2 \le t$, and $4 r < 2^t$,
then rounding $\sum_k \lfloor 2^t u_k / q_k \rfloor$ recovers $K = T / M$ exactly. -/
theorem crtQuotient_nat_exact {r : ℕ} {q y : Fin r → ℕ}
    (hcop : Pairwise (Nat.Coprime on q)) (hq : ∀ k, 2 ≤ q k)
    (hy : ∀ k, (crtCofactor Finset.univ q k * y k) % q k = 1)
    {S t : ℕ} (hS : 4 * S < ∏ k : Fin r, q k) (ht₂ : 2 ≤ t) (htr : 4 * r < 2 ^ t) :
    let M := ∏ k : Fin r, q k
    let u := fun k ↦ (S % q k * y k) % q k
    let K := (∑ k : Fin r, u k * crtCofactor Finset.univ q k) / M
    ((∑ k : Fin r, (2 ^ t * u k) / q k) + 2 ^ (t - 1)) / 2 ^ t = K := by
  set M := ∏ k : Fin r, q k; set u := fun k ↦ (S % q k * y k) % q k
  set K := (∑ k : Fin r, u k * crtCofactor Finset.univ q k) / M
  set a := fun k ↦ (2 ^ t * u k) / q k; set A := (∑ k : Fin r, a k) + 2 ^ (t - 1)
  have hSM : S < M := by omega
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast prod_pos_of_two_le hq
  have h2t_pos : 0 < 2 ^ t := by positivity
  have h2t_rpos : (0 : ℝ) < (2 ^ t : ℕ) := by exact_mod_cast h2t_pos
  have hhalf : ((2 ^ (t - 1) : ℕ) : ℝ) = ((2 ^ t : ℕ) : ℝ) / 2 := by
    have hpow : 2 * 2 ^ (t - 1) = 2 ^ t := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
    have hpowR : (2 : ℝ) * ((2 ^ (t - 1) : ℕ) : ℝ) = ((2 ^ t : ℕ) : ℝ) := by exact_mod_cast hpow
    linarith
  have hreal_id : ∑ k : Fin r, (u k : ℝ) / (q k : ℝ) = (K : ℝ) + (S : ℝ) / (M : ℝ) :=
    crtQuotient_real_identity hcop hq hy hSM
  have ha_le : ∀ k : Fin r, (a k : ℝ) ≤ ((2 ^ t : ℕ) : ℝ) * ((u k : ℝ) / (q k : ℝ)) := fun k ↦ by
    have hq_pos : (0 : ℝ) < q k := by exact_mod_cast (show 0 < q k by have := hq k; omega)
    have hR : (a k : ℝ) * (q k : ℝ) ≤ ((2 ^ t : ℕ) : ℝ) * (u k : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (2 ^ t * u k) (q k)
    rw [← mul_div_assoc, le_div_iff₀ hq_pos]; exact hR
  have hle_a : ∀ k : Fin r, ((2 ^ t : ℕ) : ℝ) * ((u k : ℝ) / (q k : ℝ)) - 1 ≤ (a k : ℝ) :=
    fun k ↦ by
      have hq_pos : 0 < q k := by have := hq k; omega
      have hq_rpos : (0 : ℝ) < q k := by exact_mod_cast hq_pos
      have hnat : 2 ^ t * u k < (a k + 1) * q k := by
        rw [mul_comm (a k + 1) (q k)]; exact Nat.lt_mul_div_succ _ hq_pos
      have hR : ((2 ^ t : ℕ) : ℝ) * (u k : ℝ) < ((a k : ℝ) + 1) * (q k : ℝ) := by
        exact_mod_cast hnat
      have hdiv : ((2 ^ t : ℕ) : ℝ) * ((u k : ℝ) / (q k : ℝ)) < (a k : ℝ) + 1 := by
        rw [← mul_div_assoc, div_lt_iff₀ hq_rpos]; exact hR
      linarith
  have hsum_le : (∑ k : Fin r, (a k : ℝ)) ≤
      ((2 ^ t : ℕ) : ℝ) * ((K : ℝ) + (S : ℝ) / (M : ℝ)) := by
    calc
      ∑ k : Fin r, (a k : ℝ) ≤
          ∑ k : Fin r, ((2 ^ t : ℕ) : ℝ) * ((u k : ℝ) / (q k : ℝ)) :=
        Finset.sum_le_sum fun k _ ↦ ha_le k
      _ = ((2 ^ t : ℕ) : ℝ) * ∑ k : Fin r, (u k : ℝ) / (q k : ℝ) := by rw [← Finset.mul_sum]
      _ = ((2 ^ t : ℕ) : ℝ) * ((K : ℝ) + (S : ℝ) / (M : ℝ)) := by rw [hreal_id]
  have hle_sum : ((2 ^ t : ℕ) : ℝ) * ((K : ℝ) + (S : ℝ) / (M : ℝ)) - (r : ℝ) ≤
      ∑ k : Fin r, (a k : ℝ) := by
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin r))) ↦ hle_a k
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hreal_id] at hsum
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hsum
  have hSM_R : (S : ℝ) / (M : ℝ) < 1 / 4 := by
    have h4S : 4 * (S : ℝ) < (M : ℝ) := by exact_mod_cast hS
    rw [div_lt_div_iff₀ hM_pos (by norm_num : (0 : ℝ) < 4)]; linarith
  have hSM_nonneg : 0 ≤ (S : ℝ) / (M : ℝ) := by positivity
  have hr_lt : (r : ℝ) < ((2 ^ t : ℕ) : ℝ) / 4 := by
    have h4r : 4 * (r : ℝ) < ((2 ^ t : ℕ) : ℝ) := by exact_mod_cast htr
    linarith
  have hA_cast : (A : ℝ) = (∑ k : Fin r, (a k : ℝ)) + ((2 ^ (t - 1) : ℕ) : ℝ) := by simp [A]
  have hupper_R : (A : ℝ) < ((K : ℝ) + 1) * ((2 ^ t : ℕ) : ℝ) := by
    have hmul : ((2 ^ t : ℕ) : ℝ) * ((S : ℝ) / (M : ℝ)) < ((2 ^ t : ℕ) : ℝ) * (1 / 4) :=
      mul_lt_mul_of_pos_left hSM_R h2t_rpos
    rw [hA_cast, hhalf]; nlinarith
  have hlower_R : (K : ℝ) * ((2 ^ t : ℕ) : ℝ) < (A : ℝ) := by
    have hmul : 0 ≤ ((2 ^ t : ℕ) : ℝ) * ((S : ℝ) / (M : ℝ)) :=
      mul_nonneg h2t_rpos.le hSM_nonneg
    rw [hA_cast, hhalf]; nlinarith
  have hupper : A < (K + 1) * 2 ^ t := by
    exact_mod_cast (show (A : ℝ) < (((K + 1) * 2 ^ t : ℕ) : ℝ) by
      simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hupper_R)
  have hlower : K * 2 ^ t ≤ A := by exact_mod_cast hlower_R.le
  have hdiv_lt : A / 2 ^ t < K + 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hupper)
  have hdiv_ge : K ≤ A / 2 ^ t := (Nat.le_div_iff_mul_le h2t_pos).mpr hlower
  change A / 2 ^ t = K; omega

/-- Exact two's-complement reconstruction modulo $2^W$: if $S < M$ and $r M < 2^W$, then adding
the precomputed correction $2^W - K M$ to $T$ modulo $2^W$ recovers $S$ exactly. -/
theorem crtReconstruct_mod_two_pow {r : ℕ} {q y : Fin r → ℕ}
    (hcop : Pairwise (Nat.Coprime on q)) (hq : ∀ k, 2 ≤ q k)
    (hy : ∀ k, (crtCofactor Finset.univ q k * y k) % q k = 1)
    {S W : ℕ} (hS : S < ∏ k : Fin r, q k) (hrm : r * (∏ k : Fin r, q k) < 2 ^ W) :
    let M := ∏ k : Fin r, q k
    let T := ∑ k : Fin r, ((S % q k * y k) % q k) * crtCofactor Finset.univ q k
    let K := T / M
    (T + (2 ^ W - K * M)) % 2 ^ W = S := by
  set M := ∏ k : Fin r, q k
  set T := ∑ k : Fin r, ((S % q k * y k) % q k) * crtCofactor Finset.univ q k
  set K := T / M
  change (T + (2 ^ W - K * M)) % 2 ^ W = S
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hM1 : M = 1 := by simp [M]
    have hS0 : S = 0 := by omega
    have hT0 : T = 0 := by simp [T]
    have hK0 : K = 0 := by simp [K, hT0]
    rw [hT0, hK0, hS0]; simp
  · obtain ⟨hK_lt, hTeq⟩ := crtQuotient_lt hr hcop hq hy hS
    change T = S + K * M at hTeq
    have hKM_le : K * M ≤ 2 ^ W := by
      have hKM_lt : K * M < r * M := Nat.mul_lt_mul_of_pos_right hK_lt (prod_pos_of_two_le hq)
      omega
    have hS_lt : S < 2 ^ W := by
      have hM_le : M ≤ r * M := Nat.le_mul_of_pos_left M hr
      omega
    have hsum : T + (2 ^ W - K * M) = S + 2 ^ W := by rw [hTeq]; omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hS_lt]

/-- Concrete Chiu--Davida--Litow non-vacuity witness on primes `![3, 5, 7]` (`M = 105`),
recovering quotient `K = 1` and message `S = 17 < 105 / 4` modulo `2 ^ 9 = 512`. -/
lemma crtQuotient_witness_105 :
    let q : Fin 3 → ℕ := ![3, 5, 7]
    let y : Fin 3 → ℕ := ![2, 1, 1]
    let S : ℕ := 17
    let M := ∏ k : Fin 3, q k
    let u := fun k ↦ (S % q k * y k) % q k
    let T := ∑ k : Fin 3, u k * crtCofactor Finset.univ q k
    let K := T / M
    ((∑ k : Fin 3, (2 ^ 4 * u k) / q k) + 2 ^ (4 - 1)) / 2 ^ 4 = K ∧
      (T + (2 ^ 9 - K * M)) % 2 ^ 9 = S ∧ K = 1 := by
  let q : Fin 3 → ℕ := ![3, 5, 7]
  let y : Fin 3 → ℕ := ![2, 1, 1]
  have hcop : Pairwise (Nat.Coprime on q) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  have hq : ∀ k, 2 ≤ q k := by decide
  have hy : ∀ k, (crtCofactor Finset.univ q k * y k) % q k = 1 := by decide
  have hS4 : 4 * 17 < ∏ k : Fin 3, q k := by decide
  have hS : 17 < ∏ k : Fin 3, q k := by decide
  have htr : 4 * 3 < 2 ^ 4 := by decide
  have hrm : 3 * (∏ k : Fin 3, q k) < 2 ^ 9 := by decide
  refine ⟨crtQuotient_nat_exact hcop hq hy hS4 (by decide) htr,
    crtReconstruct_mod_two_pow hcop hq hy hS hrm, by decide⟩

end Ring

/-! ### Prime Discrete-Logarithm Product Identity in `(ZMod p)ˣ` -/

namespace ZMod

/-- Existence of a primitive root $g \in (\mathbb{Z}/p\mathbb{Z})^\times$ and discrete-logarithm
map $\mathrm{dlog} : \mathbb{Z}/p\mathbb{Z} \to \mathrm{Fin}(p - 1)$ converting nonzero products
into modular exponent sums. -/
theorem exists_primitiveRoot_zmod (p : ℕ) [Fact p.Prime] :
    ∃ (g : (ZMod p)ˣ) (dlog : ZMod p → Fin (p - 1)),
      (∀ x : ZMod p, x ≠ 0 → (g : ZMod p) ^ (dlog x).val = x) ∧
        ∀ (m : ℕ) (f : Fin m → ℕ),
          (∏ i : Fin m, (f i : ZMod p)) =
            if ∃ i : Fin m, (f i : ZMod p) = 0 then 0
            else (g : ZMod p) ^ ((∑ i : Fin m, (dlog (f i : ZMod p)).val) % (p - 1)) := by
  classical
  have hp : p.Prime := Fact.out
  have hp_sub : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)
  have hg_pow : (g : ZMod p) ^ (p - 1) = 1 := by
    have h1 : g ^ (p - 1) = 1 := by rw [← ZMod.card_units p]; exact pow_card_eq_one
    have hcast : (g : ZMod p) ^ (p - 1) = ((g ^ (p - 1) : (ZMod p)ˣ) : ZMod p) := by
      push_cast; rfl
    rw [hcast, h1, Units.val_one]
  have hg_mod : ∀ E : ℕ, (g : ZMod p) ^ E = (g : ZMod p) ^ (E % (p - 1)) := fun E ↦ by
    conv_lhs => rw [← Nat.mod_add_div E (p - 1), pow_add, pow_mul, hg_pow, one_pow, mul_one]
  let dlog : ZMod p → Fin (p - 1) := fun x ↦
    if hx : x = 0 then ⟨0, hp_sub⟩
    else ⟨Nat.find (Submonoid.mem_powers_iff (Ne.isUnit hx).unit g |>.mp (hg _)) % (p - 1),
      Nat.mod_lt _ hp_sub⟩
  have hdlog : ∀ x : ZMod p, x ≠ 0 → (g : ZMod p) ^ (dlog x).val = x := fun x hx ↦ by
    have hspec : g ^ Nat.find (Submonoid.mem_powers_iff (Ne.isUnit hx).unit g |>.mp
        (hg (Ne.isUnit hx).unit)) = (Ne.isUnit hx).unit :=
      Nat.find_spec (Submonoid.mem_powers_iff (Ne.isUnit hx).unit g |>.mp (hg _))
    have hcast := congrArg (fun u : (ZMod p)ˣ ↦ (u : ZMod p)) hspec
    have hux : ((Ne.isUnit hx).unit : ZMod p) = x := IsUnit.unit_spec (Ne.isUnit hx)
    dsimp only [dlog]; split_ifs with h0
    · exact absurd h0 hx
    · dsimp only; rw [← hg_mod]; simpa [hux] using hcast
  refine ⟨g, dlog, hdlog, fun m f ↦ ?_⟩
  split_ifs with hzero
  · obtain ⟨i, hi⟩ := hzero; exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  · push Not at hzero
    calc ∏ i : Fin m, (f i : ZMod p)
      _ = ∏ i : Fin m, (g : ZMod p) ^ (dlog (f i : ZMod p)).val :=
          Finset.prod_congr rfl fun i _ ↦ (hdlog (f i : ZMod p) (hzero i)).symm
      _ = (g : ZMod p) ^ ∑ i : Fin m, (dlog (f i : ZMod p)).val :=
          Finset.prod_pow_eq_pow_sum Finset.univ (fun i ↦ (dlog (f i : ZMod p)).val) (g : ZMod p)
      _ = (g : ZMod p) ^ ((∑ i : Fin m, (dlog (f i : ZMod p)).val) % (p - 1)) := hg_mod _

end ZMod

end PaperLib

end
