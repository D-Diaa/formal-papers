module

public import PaperLib.NumberTheory.Jacobsthal.Basic

import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Residue Covering Duality and Primorial Lower Bounds for the Jacobsthal Function

This module develops two complementary tools for exact evaluations of the extremal Jacobsthal
function $H(r) = \max_{\omega(n) = r} j(n)$ in the range $r \le 23$:
1. **Chinese Remainder Theorem primorial lower bounds**: explicit residue-covering witnesses
   certifying $h_r \le j(p_0 \cdots p_{r-1})$ for every $r \le 23$.
2. **Weighted Farkas covering duality and reflection-pruned certificate verification**: an
   inductive linear-programming dual certificate `Nat.CoverCert` and pure-arithmetic kernel
   checker `Nat.verifyCert` refuting $k$-prime odd coverings of $[0, L)$.

## Main declarations

- `Nat.primorialJacobsthalVal`, `Nat.le_jacobsthal_primorialProd_of_residue_cover`,
  `Nat.primorialJacobsthalVal_le_jacobsthal_primorialProd`: target values and CRT lower bounds.
- `Nat.CoverCert`, `Nat.verifyCert`, `Nat.OddCoverRefuted`, `Nat.oddCoverRefuted_of_verifyCert`,
  `Nat.oddCoverRefuted_of_branch`, `Nat.jacobsthal_odd_le_of_oddCoverRefuted`: LP-dual covering
  certificates, verifier soundness, and `jacobsthal m ≤ L` deduction for odd $m \ge 1$.
-/

@[expose] public section

open Finset

open scoped ArithmeticFunction.omega

namespace Nat

/-! ### 1. Exact Primorial Target Table and CRT Lower Bounds -/

/-- Tabulated exact values $h_r = j(p_0 \cdots p_{r-1})$ of the Jacobsthal function on the first
$24$ primorials ($0 \le r \le 23$), returning $0$ for $r \ge 24$. -/
def primorialJacobsthalVal : ℕ → ℕ
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 6 | 4 => 10 | 5 => 14 | 6 => 22 | 7 => 26
  | 8 => 34 | 9 => 40 | 10 => 46 | 11 => 58 | 12 => 66 | 13 => 74 | 14 => 90 | 15 => 100
  | 16 => 106 | 17 => 118 | 18 => 132 | 19 => 152 | 20 => 174 | 21 => 190 | 22 => 200 | 23 => 216
  | _ => 0

/-- Evaluation `primorialJacobsthalVal 0 = 1`. -/
@[simp, grind =]
theorem primorialJacobsthalVal_zero : primorialJacobsthalVal 0 = 1 := rfl

private lemma prime_nth_prime (i : ℕ) : (Nat.nth Nat.Prime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private lemma strictMono_nth_prime : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma coprime_primorialProd_nth_prime (r : ℕ) :
    Nat.Coprime (primorialProd r) (Nat.nth Nat.Prime r) := by
  refine Nat.Coprime.symm ((prime_nth_prime r).coprime_iff_not_dvd.mpr ?_)
  rw [prime_dvd_primorialProd_iff (prime_nth_prime r)]
  rintro ⟨i, hi, heq⟩
  exact hi.ne (strictMono_nth_prime.injective heq.symm)

private lemma exists_modEq_nth_prime (b : ℕ → ℕ) :
    ∀ r : ℕ, ∃ a : ℕ, ∀ j < r, a ≡ b j [MOD Nat.nth Nat.Prime j]
  | 0 => ⟨0, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | r + 1 => by
      obtain ⟨a₀, ha₀⟩ := exists_modEq_nth_prime b r
      obtain ⟨a, haP, hap⟩ :=
        Nat.chineseRemainder (coprime_primorialProd_nth_prime r) a₀ (b r)
      refine ⟨a, fun j hj ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
      · exact (haP.of_dvd (nth_prime_dvd_primorialProd hlt)).trans (ha₀ j hlt)
      · exact hap

/-- **Chinese Remainder Theorem Primorial Lower Bound**: if `bs` has length `r` and every
offset `i < M` satisfies `(bs[j] + i) % p_j = 0` for some `j < r`, then
`M + 1 ≤ jacobsthal (primorialProd r)`. -/
theorem le_jacobsthal_primorialProd_of_residue_cover {r M : ℕ} (bs : List ℕ)
    (hlen : bs.length = r)
    (hcov : ∀ i < M, ∃ j : Fin bs.length, (bs[j] + i) % Nat.nth Nat.Prime j.1 = 0) :
    M + 1 ≤ jacobsthal (primorialProd r) := by
  obtain ⟨a, ha⟩ := exists_modEq_nth_prime (fun j ↦ bs[j]?.getD 0) r
  by_contra! hlt
  have hle : jacobsthal (primorialProd r) ≤ M := Nat.lt_succ_iff.mp hlt
  obtain ⟨i, hiM, hcop⟩ := (jacobsthal_le_iff_forall_nat (primorialProd_pos r)).mp hle a
  obtain ⟨⟨j, hj_len⟩, hmod0⟩ := hcov i hiM
  have hjr : j < r := hlen ▸ hj_len
  have hgetD : bs[j]?.getD 0 = bs[j] := by simp [hj_len]
  have hcong : a + i ≡ bs[j] + i [MOD Nat.nth Nat.Prime j] := by
    simpa only [hgetD] using (ha j hjr).add_right i
  rw [Nat.ModEq] at hcong
  have hdvd_ai : Nat.nth Nat.Prime j ∣ a + i := by
    rw [Nat.dvd_iff_mod_eq_zero, hcong]
    exact hmod0
  have hdvd_P : Nat.nth Nat.Prime j ∣ primorialProd r := nth_prime_dvd_primorialProd hjr
  exact (prime_nth_prime j).not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd_ai hdvd_P)

private def isPrime169 (n : ℕ) : Bool :=
  Nat.ble 2 n &&
    (Nat.beq n 2 || Nat.beq n 3 || Nat.beq n 5 || Nat.beq n 7 || Nat.beq n 11 ||
      (Nat.ble 1 (Nat.mod n 2) && Nat.ble 1 (Nat.mod n 3) &&
        Nat.ble 1 (Nat.mod n 5) && Nat.ble 1 (Nat.mod n 7) && Nat.ble 1 (Nat.mod n 11)))

private lemma isPrime169_iff_prime {n : ℕ} (hn : n < 169) :
    isPrime169 n = true ↔ n.Prime := by
  have hmod (a b : ℕ) : Nat.mod a b = a % b := rfl
  simp only [isPrime169, hmod, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq]
  constructor
  · rintro ⟨hn2, hsmall | ⟨⟨⟨⟨h2, h3⟩, h5⟩, h7⟩, h11⟩⟩
    · rcases hsmall with (((rfl | rfl) | rfl) | rfl) | rfl <;> decide
    · by_contra hnp
      have hmin_p : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hlt13 : n.minFac < 13 := by nlinarith
      have hp2 : 2 ≤ n.minFac := hmin_p.two_le
      have hmod0 : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
      rcases (by omega : n.minFac = 2 ∨ n.minFac = 3 ∨ n.minFac = 4 ∨ n.minFac = 5 ∨
          n.minFac = 6 ∨ n.minFac = 7 ∨ n.minFac = 8 ∨ n.minFac = 9 ∨ n.minFac = 10 ∨
          n.minFac = 11 ∨ n.minFac = 12) with
        h | h | h | h | h | h | h | h | h | h | h <;>
        (rw [h] at hmod0 hmin_p; first | exact absurd hmin_p (by decide) | omega)
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    by_cases hsmall : (((n = 2 ∨ n = 3) ∨ n = 5) ∨ n = 7) ∨ n = 11
    · exact Or.inl hsmall
    · refine Or.inr ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
      · by_contra! hlt
        have h0 : n % _ = 0 := Nat.lt_one_iff.mp hlt
        rcases hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero h0) with h1 | heq <;> omega

private lemma count_prime_eq_of_le_160 : ∀ n ≤ 160,
    Nat.count Nat.Prime n = (List.range n).countP isPrime169
  | 0, _ => rfl
  | n + 1, hn => by
      rw [Nat.count_succ, count_prime_eq_of_le_160 n (by omega),
        List.range_succ, List.countP_append, List.countP_singleton]
      by_cases hp : n.Prime
      · simp [hp, (isPrime169_iff_prime (by omega)).mpr hp]
      · have hb : isPrime169 n = false :=
          Bool.eq_false_iff.mpr fun ht ↦ hp ((isPrime169_iff_prime (by omega)).mp ht)
        simp [hp, hb]

private def firstPrimes24 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]

private lemma firstPrimes24_spec :
    (List.range 24).all (fun j ↦
      let p := firstPrimes24[j]?.getD 0
      decide (p < 160) && isPrime169 p &&
        decide ((List.range p).countP isPrime169 = j)) = true := rfl

private lemma nth_prime_eq_firstPrimes24 (j : Fin 24) :
    Nat.nth Nat.Prime j.1 = firstPrimes24[j.1]'(by simp [firstPrimes24]) := by
  have hspec := List.all_eq_true.mp firstPrimes24_spec j.1 (List.mem_range.mpr j.2)
  have hj_len : j.1 < firstPrimes24.length := by simp [firstPrimes24]
  simp only [hj_len, List.getElem?_eq_getElem, Option.getD_some, Bool.and_eq_true,
    decide_eq_true_eq] at hspec
  rcases hspec with ⟨⟨hlt, hb⟩, hc⟩
  have hp : firstPrimes24[j.1].Prime := (isPrime169_iff_prime (by omega)).mp hb
  have hcnt : Nat.count Nat.Prime firstPrimes24[j.1] = j.1 := by
    rw [count_prime_eq_of_le_160 _ hlt.le, hc]
  have hnth := Nat.nth_count hp
  rw [hcnt] at hnth
  exact hnth

private def primorialCoverWitness : ℕ → List ℕ
  | 4 => [0, 2, 2, 2] | 5 => [0, 0, 4, 2, 4] | 6 => [0, 2, 0, 4, 2, 2]
  | 7 => [0, 0, 3, 2, 10, 2, 4] | 8 => [0, 2, 4, 5, 6, 10, 2, 2]
  | 9 => [0, 2, 0, 5, 0, 10, 0, 17, 19] | 10 => [0, 2, 3, 6, 0, 4, 12, 16, 2, 6]
  | 11 => [0, 2, 2, 0, 5, 11, 6, 10, 18, 2, 2] | 12 => [0, 2, 2, 4, 4, 11, 12, 10, 12, 8, 4, 2]
  | 13 => [0, 0, 4, 6, 8, 3, 15, 2, 10, 22, 26, 2, 4]
  | 14 => [0, 2, 4, 4, 2, 8, 5, 11, 0, 11, 16, 4, 6, 4]
  | 15 => [0, 2, 3, 3, 10, 11, 16, 5, 17, 24, 28, 28, 20, 35, 35]
  | 16 => [0, 2, 2, 4, 4, 5, 10, 11, 11, 18, 22, 22, 36, 4, 37, 29]
  | 17 => [0, 2, 0, 4, 6, 2, 4, 18, 0, 17, 11, 28, 12, 22, 14, 0, 2]
  | 18 => [0, 2, 0, 4, 6, 10, 8, 6, 16, 18, 10, 35, 0, 10, 24, 6, 2, 59]
  | 19 => [0, 0, 3, 6, 9, 8, 11, 0, 12, 14, 3, 33, 21, 33, 22, 4, 4, 57, 45]
  | 20 => [0, 2, 0, 4, 6, 2, 0, 10, 16, 25, 24, 35, 12, 22, 24, 12, 2, 45, 53, 59]
  | 21 => [0, 2, 0, 4, 6, 2, 4, 18, 0, 5, 5, 12, 0, 22, 11, 2, 30, 52, 17, 29, 40]
  | 22 => [0, 0, 3, 2, 4, 0, 2, 16, 21, 28, 9, 6, 39, 8, 39, 21, 5, 50, 15, 33, 45, 56]
  | 23 => [0, 2, 2, 4, 4, 5, 12, 11, 12, 14, 18, 30, 5, 18, 23, 12, 29, 53, 15, 7, 41, 70, 48]
  | _ => []

private def anyDivides : List ℕ → List ℕ → ℕ → Bool
  | b :: bs, p :: ps, i =>
      match Nat.beq (Nat.mod (Nat.add b i) p) 0 with
      | true => true
      | false => anyDivides bs ps i
  | _, _, _ => false

private lemma anyDivides_iff : ∀ (bs ps : List ℕ) (i : ℕ) (hlen : bs.length ≤ ps.length),
    anyDivides bs ps i = true →
    ∃ j : Fin bs.length, (bs[j.1] + i) % (ps[j.1]'(lt_of_lt_of_le j.2 hlen)) = 0
  | [], _, _, _, h => by simp [anyDivides] at h
  | _ :: _, [], _, hlen, _ => absurd hlen (by simp)
  | b :: bs, p :: ps, i, hlen, h => by
      simp only [anyDivides] at h
      cases h0 : Nat.beq (Nat.mod (Nat.add b i) p) 0
      · rw [h0] at h
        obtain ⟨⟨j, hj⟩, hmod⟩ := anyDivides_iff bs ps i (Nat.le_of_succ_le_succ hlen) h
        exact ⟨⟨j + 1, Nat.succ_lt_succ hj⟩, hmod⟩
      · exact ⟨⟨0, Nat.zero_lt_succ _⟩, Nat.beq_eq.mp h0⟩

private def allCovered : List ℕ → List ℕ → ℕ → Bool
  | _, _, 0 => true
  | bs, ps, m + 1 =>
      match anyDivides bs ps m with
      | true => allCovered bs ps m
      | false => false

private lemma allCovered_imp {bs ps : List ℕ} (hlen : bs.length ≤ ps.length) :
    ∀ {M : ℕ}, allCovered bs ps M = true →
      ∀ i < M, ∃ j : Fin bs.length, (bs[j.1] + i) % (ps[j.1]'(lt_of_lt_of_le j.2 hlen)) = 0
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, h, i, hi => by
      simp only [allCovered] at h
      cases hm : anyDivides bs ps m
      · rw [hm] at h; simp at h
      · rw [hm] at h
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
        · exact allCovered_imp hlen h i hlt
        · exact anyDivides_iff bs ps i hlen hm

private def checkOneWitness (r : ℕ) : Bool :=
  let bs := primorialCoverWitness r
  let h := primorialJacobsthalVal r
  Nat.beq bs.length r && Nat.ble 1 h && allCovered bs firstPrimes24 (Nat.sub h 1)

/-- For every $r \le 23$, `primorialJacobsthalVal r ≤ jacobsthal (primorialProd r)`. -/
theorem primorialJacobsthalVal_le_jacobsthal_primorialProd {r : ℕ} (hr : r ≤ 23) :
    primorialJacobsthalVal r ≤ jacobsthal (primorialProd r) := by
  by_cases hr3 : r ≤ 3
  · rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
    · simp [primorialProd_zero]
    · simp [primorialJacobsthalVal, primorialProd_one, jacobsthal_two]
    · simp [primorialJacobsthalVal, primorialProd_two, jacobsthal_six]
    · simp [primorialJacobsthalVal, primorialProd_three, jacobsthal_thirty]
  · have hchk : checkOneWitness r = true := by
      rcases (by omega : r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨
          r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 ∨
          r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    simp only [checkOneWitness, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hchk
    rcases hchk with ⟨⟨hlen, hh1⟩, hcov_b⟩
    have hfp_len : (primorialCoverWitness r).length ≤ firstPrimes24.length := by
      simp [firstPrimes24]; omega
    have hcov := allCovered_imp hfp_len hcov_b
    have hle := le_jacobsthal_primorialProd_of_residue_cover (primorialCoverWitness r) hlen
      fun i hi ↦ by
        obtain ⟨j, hmod⟩ := hcov i hi
        have hj24 : j.1 < 24 := by omega
        rw [← nth_prime_eq_firstPrimes24 ⟨j.1, hj24⟩] at hmod
        exact ⟨j, hmod⟩
    change primorialJacobsthalVal r - 1 + 1 ≤ _ at hle
    omega

/-! ### 2. Base-8192 Polynomial Residue Folding -/

/-- Inductive linear-programming dual refutation tree for odd-prime interval coverings. -/
inductive CoverCert where
  /-- Leaf inheriting the parent node's weight vector restricted to `u`. -/
  | i : CoverCert
  /-- Leaf with constant unit weight $w(x) = 1$ on `u` and cap $B$. -/
  | c (B : ℕ) : CoverCert
  /-- Leaf with custom $5$-bit weights packed in `wStream` and cap $B$. -/
  | l (B wStream : ℕ) : CoverCert
  /-- Branch on the head prime of `ps`, carrying hint weights `wStream` with cap $B$,
  active-residue children `cs`, and skip child `sk`. -/
  | b (B wStream : ℕ) (cs : List CoverCert) (sk : CoverCert) : CoverCert

/-- Kernel-fast natural-number maximum via `cond` and `Nat.ble`. -/
def natMax (a b : ℕ) : ℕ :=
  cond (Nat.ble a b) b a

@[simp]
private lemma natMax_eq_max (a b : ℕ) : natMax a b = max a b := by
  simp only [natMax]
  cases h : Nat.ble a b
  · have hgt : b < a := not_le.mp (fun hle ↦ Bool.noConfusion (h.symm.trans (Nat.ble_eq.mpr hle)))
    exact (max_eq_left hgt.le).symm
  · exact (max_eq_right (Nat.ble_eq.mp h)).symm

private lemma le_natMax_left {x a b : ℕ} (h : x ≤ a) : x ≤ natMax a b := by
  rw [natMax_eq_max]; exact h.trans (le_max_left a b)

private lemma le_natMax_right {x a b : ℕ} (h : x ≤ b) : x ≤ natMax a b := by
  rw [natMax_eq_max]; exact h.trans (le_max_right a b)

/-- Extracts the maximum of the lowest $16$ base-$8192$ digits of `r` and `r / 8192^16`. -/
def max16 (r : ℕ) : ℕ × ℕ :=
  let d0 := r.mod 8192; let r := r.div 8192; let d1 := r.mod 8192; let r := r.div 8192
  let d2 := r.mod 8192; let r := r.div 8192; let d3 := r.mod 8192; let r := r.div 8192
  let d4 := r.mod 8192; let r := r.div 8192; let d5 := r.mod 8192; let r := r.div 8192
  let d6 := r.mod 8192; let r := r.div 8192; let d7 := r.mod 8192; let r := r.div 8192
  let d8 := r.mod 8192; let r := r.div 8192; let d9 := r.mod 8192; let r := r.div 8192
  let d10 := r.mod 8192; let r := r.div 8192; let d11 := r.mod 8192; let r := r.div 8192
  let d12 := r.mod 8192; let r := r.div 8192; let d13 := r.mod 8192; let r := r.div 8192
  let d14 := r.mod 8192; let r := r.div 8192; let d15 := r.mod 8192; let r := r.div 8192
  let a0 := natMax d0 d1; let a1 := natMax d2 d3; let a2 := natMax d4 d5; let a3 := natMax d6 d7
  let a4 := natMax d8 d9; let a5 := natMax d10 d11
  let a6 := natMax d12 d13; let a7 := natMax d14 d15
  let b0 := natMax a0 a1; let b1 := natMax a2 a3; let b2 := natMax a4 a5; let b3 := natMax a6 a7
  (natMax (natMax b0 b1) (natMax b2 b3), r)

private lemma max16_snd (r : ℕ) : (max16 r).2 = r / 8192 ^ 16 := by
  have hdiv (x y : ℕ) : Nat.div x y = x / y := rfl
  dsimp only [max16]
  simp only [hdiv, Nat.div_div_eq_div_mul]
  rfl

private lemma digit_le_max16 {r j : ℕ} (hj : j < 16) :
    (r / 8192 ^ j) % 8192 ≤ (max16 r).1 := by
  have hdiv (x y : ℕ) : Nat.div x y = x / y := rfl
  have hmod (x y : ℕ) : Nat.mod x y = x % y := rfl
  dsimp only [max16]
  simp only [hdiv, hmod, Nat.div_div_eq_div_mul]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
      j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · try simp only [pow_zero, pow_one, Nat.div_one]
      solve_by_elim (maxDepth := 6) [le_rfl, le_natMax_left, le_natMax_right]

/-- Maximum of the lowest `16 * chunks` base-$8192$ digits of `r`. -/
def maxDigits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, r =>
      match Nat.beq r 0 with
      | true => 0
      | false =>
          let mr := max16 r
          natMax mr.1 (maxDigits k mr.2)

private lemma digit_le_maxDigits : ∀ (chunks r j : ℕ), j < 16 * chunks →
    (r / 8192 ^ j) % 8192 ≤ maxDigits chunks r
  | 0, _, _, hj => absurd hj (by omega)
  | k + 1, r, j, hj => by
      simp only [maxDigits]
      cases h0 : Nat.beq r 0
      · simp only [natMax_eq_max]
        by_cases hj16 : j < 16
        · exact (digit_le_max16 hj16).trans (le_max_left _ _)
        · have hrw : r / 8192 ^ j = (max16 r).2 / 8192 ^ (j - 16) := by
            rw [max16_snd, Nat.div_div_eq_div_mul, ← pow_add,
              show 16 + (j - 16) = j by omega]
          rw [hrw]
          exact (digit_le_maxDigits k (max16 r).2 (j - 16) (by omega)).trans (le_max_right _ _)
      · simp [Nat.beq_eq.mp h0]

/-- Sums $\max(0, \max_{r < p} S_{p, r} - B)$ across the prime specifications `ps`. -/
def sumPrimeExcess (wPoly B : ℕ) : List (ℕ × Bool × ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | sp :: ps =>
      match sp.2.1 with
      | false =>
          let rem := Nat.mod wPoly sp.2.2.1
          let mx := maxDigits sp.2.2.2.2 rem
          Nat.add (Nat.sub mx B) (sumPrimeExcess wPoly B ps)
      | true =>
          let hi := Nat.div wPoly sp.2.2.1
          match Nat.beq hi 0 with
          | true => 0
          | false =>
              let lo := Nat.mod wPoly sp.2.2.2.1
              let mx := maxDigits sp.2.2.2.2 (Nat.add lo hi)
              Nat.add (Nat.sub mx B) (sumPrimeExcess wPoly B ps)

/-- Checks the weighted Farkas dual inequality
$B \cdot k_{\mathrm{rem}} + \sum_{p} \max(0, \max_r S_{p,r} - B) < \sum_{x \in u} w(x)$. -/
def checkLeafPoly (wPoly B kRem : ℕ) (ps : List (ℕ × Bool × ℕ × ℕ × ℕ)) : Bool :=
  let lhs := Nat.mod wPoly 8191
  let ex := sumPrimeExcess wPoly B ps
  Nat.ble (Nat.add (Nat.add (Nat.mul B kRem) ex) 1) lhs

/-- Evaluates $\sum_{(x, w) \in \mathrm{xws}} w \cdot 8192^x$. -/
def evalWeightPoly : List (ℕ × ℕ) → ℕ
  | [] => 0 | xw :: rest => Nat.add (Nat.mul xw.2 (Nat.pow 8192 xw.1)) (evalWeightPoly rest)

/-- Assigns unit weight $1$ to each element of `u`. -/
def constWeights : List ℕ → List (ℕ × ℕ)
  | [] => [] | x :: xs => (x, 1) :: constWeights xs

/-- Decodes $5$-bit weights ($\le B$) for each element of `u` from `s`. -/
def decodeWeights : List ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | [], _, _ => []
  | x :: xs, B, s =>
      let raw := Nat.mod s 32
      (x, cond (Nat.ble raw B) raw B) :: decodeWeights xs B (Nat.div s 32)

/-- Filters `(x, w)` pairs keeping those with `x % p ≠ r`. -/
def filterNotRes (p r : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | xw :: rest =>
      match Nat.beq (Nat.mod xw.1 p) r with
      | true => filterNotRes p r rest | false => xw :: filterNotRes p r rest

/-- Filters elements `x ∈ u` keeping those with `x % p ≠ r`. -/
def filterNotResU (p r : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: rest =>
      match Nat.beq (Nat.mod x p) r with
      | true => filterNotResU p r rest | false => x :: filterNotResU p r rest

/-- Counts elements `x ∈ u` with `x % p = r`. -/
def countHits (p r : ℕ) : List ℕ → ℕ
  | [] => 0 | x :: xs => Nat.add (cond (Nat.beq (Nat.mod x p) r) 1 0) (countHits p r xs)

/-- Enumerates active residues `r < p` hitting at least $2$ elements of `u` (pruned by reflection
symmetry when `symBroken = false`). -/
def activeRes (L p : ℕ) (symBroken : Bool) (u : List ℕ) : ℕ → List (ℕ × Bool)
  | 0 => []
  | rem + 1 =>
      let r := Nat.sub (Nat.sub p 1) rem
      let mir := Nat.mod (Nat.sub (Nat.sub L 1) r) p
      let keepSym := symBroken || Nat.ble r mir
      let ns := symBroken || Nat.ble (Nat.add r 1) mir
      match keepSym && Nat.ble 2 (countHits p r u) with
      | true => (r, ns) :: activeRes L p symBroken u rem
      | false => activeRes L p symBroken u rem

/-- Zips active residues with child certificates and checks all pairs. -/
def checkZipChildren (stepFn : (ℕ × Bool) → CoverCert → Bool) :
    List (ℕ × Bool) → List CoverCert → Bool
  | [], [] => true
  | rn :: rns, c :: cs => stepFn rn c && checkZipChildren stepFn rns cs
  | _, _ => false

/-- Pure-arithmetic recursive checker for `Nat.CoverCert`. -/
def verifyCert : ℕ → CoverCert → ℕ → List (ℕ × Bool × ℕ × ℕ × ℕ) → List ℕ → ℕ → Bool →
    ℕ → List (ℕ × ℕ) → Bool
  | 0, _, _, _, _, _, _, _, _ => false
  | _ + 1, .i, _, ps, _, kRem, _, parB, parXWS =>
      Nat.ble 1 parB && Nat.ble parB 31 &&
        checkLeafPoly (evalWeightPoly parXWS) parB kRem ps
  | _ + 1, .c B, _, ps, u, kRem, _, _, _ =>
      Nat.ble 1 B && Nat.ble B 31 &&
        checkLeafPoly (evalWeightPoly (constWeights u)) B kRem ps
  | _ + 1, .l B wStream, _, ps, u, kRem, _, _, _ =>
      Nat.ble 1 B && Nat.ble B 31 &&
        checkLeafPoly (evalWeightPoly (decodeWeights u B wStream)) B kRem ps
  | fuel + 1, .b B wStream cs sk, L, ps, u, kRem, symBroken, _, _ =>
      match Nat.beq kRem 0 with
      | true => false
      | false =>
          match ps with
          | [] => false
          | pHead :: psRest =>
              let p := pHead.1
              Nat.ble 1 B && Nat.ble B 31 &&
              let xws := decodeWeights u B wStream
              let resList := activeRes L p symBroken u p
              let stepFn := fun (rn : ℕ × Bool) (ch : CoverCert) ↦
                verifyCert fuel ch L psRest (filterNotResU p rn.1 u) (Nat.sub kRem 1) rn.2
                  B (filterNotRes p rn.1 xws)
              checkZipChildren stepFn resList cs &&
                verifyCert fuel sk L psRest u kRem symBroken B xws

/-- Boundary evaluation `verifyCert 0 ... = false`. -/
@[simp, grind =]
theorem verifyCert_zero (cert : CoverCert) (L : ℕ) (ps : List (ℕ × Bool × ℕ × ℕ × ℕ))
    (u : List ℕ) (kRem : ℕ) (symBroken : Bool) (parB : ℕ) (parXWS : List (ℕ × ℕ)) :
    verifyCert 0 cert L ps u kRem symBroken parB parXWS = false := rfl

/-! ### 3. Odd-Prime Specifications up to 160 -/

/-- All $36$ odd primes strictly below $160$. -/
def oddPrimes36 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
   97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157]

/-- Builds the polynomial folding specification for an odd prime `p < L`. -/
def mkPrimeSpec (L p : ℕ) : ℕ × Bool × ℕ × ℕ × ℕ :=
  match Nat.ble (Nat.mul 2 p) L with
  | true => (p, false, Nat.sub (Nat.pow 8192 p) 1, 0, Nat.div (Nat.add p 15) 16)
  | false =>
      let lmp := Nat.sub L p
      (p, true, Nat.pow 8192 p, Nat.pow 8192 lmp, Nat.div (Nat.add lmp 15) 16)

/-- Builds the sorted list of prime specifications from `oddPrimes36.drop idx` that are `< L`. -/
def primeSpecsFrom (L idx : ℕ) : List (ℕ × Bool × ℕ × ℕ × ℕ) :=
  ((oddPrimes36.drop idx).filter (fun p ↦ Nat.ble (Nat.add p 1) L)).map (mkPrimeSpec L)

private def checkOddPrimeRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
      let n := Nat.add lo k
      match (isPrime169 n && !Nat.beq n 2) == oddPrimes36.elem n with
      | true => checkOddPrimeRange lo k
      | false => false

private lemma checkOddPrimeRange_imp (lo : ℕ) :
    ∀ k, checkOddPrimeRange lo k = true →
      ∀ i < k, ((isPrime169 (lo + i) && !Nat.beq (lo + i) 2) == oddPrimes36.elem (lo + i)) = true
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, h, i, hi => by
      simp only [checkOddPrimeRange] at h
      have hadd : Nat.add lo k = lo + k := rfl
      rw [hadd] at h
      cases hcur : ((isPrime169 (lo + k) && !Nat.beq (lo + k) 2) == oddPrimes36.elem (lo + k))
      · rw [hcur] at h; simp at h
      · rw [hcur] at h
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
        · exact checkOddPrimeRange_imp lo k h i hlt
        · exact hcur

private lemma odd_prime_lt_160_iff {q : ℕ} (hq : q < 160) :
    (q.Prime ∧ q ≠ 2) ↔ q ∈ oddPrimes36 := by
  have hb : ((isPrime169 q && !Nat.beq q 2) == oddPrimes36.elem q) = true := by
    by_cases h80 : q < 80
    · simpa using checkOddPrimeRange_imp 0 80 rfl q h80
    · have hsub := checkOddPrimeRange_imp 80 80 rfl (q - 80) (by omega)
      rwa [show 80 + (q - 80) = q by omega] at hsub
  rw [beq_iff_eq] at hb
  rw [← isPrime169_iff_prime (by omega)]
  constructor
  · rintro ⟨hp, hne2⟩
    have h2 : !Nat.beq q 2 = true := by
      cases hq2 : Nat.beq q 2
      · rfl
      · exact absurd (Nat.beq_eq.mp hq2) hne2
    exact List.mem_of_elem_eq_true (hb ▸ Bool.and_eq_true_iff.mpr ⟨hp, h2⟩)
  · intro hmem
    have hlhs := Bool.and_eq_true_iff.mp (hb.symm ▸ List.elem_eq_true_of_mem hmem)
    refine ⟨hlhs.1, fun h2 ↦ ?_⟩
    subst h2
    simp at hlhs

private lemma oddPrimes36_pairwise_lt : oddPrimes36.Pairwise (· < ·) := by decide

private lemma oddPrimes36_three_le : ∀ p ∈ oddPrimes36, 3 ≤ p := by decide

/-! ### 4. Polynomial Digit Extraction and Residue-Sum Bounds -/

private lemma modEq_sum {α : Type*} {m : ℕ} {f g : α → ℕ} (s : Finset α)
    (h : ∀ x ∈ s, f x ≡ g x [MOD m]) :
    (∑ x ∈ s, f x) ≡ (∑ x ∈ s, g x) [MOD m] := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact (h a (Finset.mem_cons.mpr (Or.inl rfl))).add
        (ih fun x hx ↦ h x (Finset.mem_cons.mpr (Or.inr hx)))

private lemma sum_union_le_nat {β : Type*} [DecidableEq β] (u v : Finset β) (f : β → ℕ) :
    ∑ x ∈ u ∪ v, f x ≤ ∑ x ∈ u, f x + ∑ x ∈ v, f x := by
  induction u using Finset.cons_induction with
  | empty => simp
  | cons b u hb ih =>
      rw [Finset.cons_eq_insert, Finset.insert_union, Finset.sum_insert hb]
      by_cases hbv : b ∈ u ∪ v
      · rw [Finset.insert_eq_of_mem hbv]; omega
      · rw [Finset.sum_insert hbv]; omega

private lemma sum_biUnion_le_nat {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℕ) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
      rw [Finset.cons_eq_insert, Finset.biUnion_insert, Finset.sum_insert ha]
      exact (sum_union_le_nat _ _ _).trans (Nat.add_le_add_left ih _)

private lemma sum_mul_pow_lt_pow {d : ℕ → ℕ} (m : ℕ) (hd : ∀ i < m, d i < 8192) :
    ∑ i ∈ Finset.range m, d i * 8192 ^ i < 8192 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ]
      have h1 := ih (fun i hi ↦ hd i (Nat.lt_succ_of_lt hi))
      have h2 : d m ≤ 8191 := Nat.le_sub_one_of_lt (hd m (Nat.lt_succ_self m))
      have h3 : d m * 8192 ^ m ≤ 8191 * 8192 ^ m := Nat.mul_le_mul_right _ h2
      have hpow : 8192 ^ (m + 1) = 8192 ^ m + 8191 * 8192 ^ m := by ring
      omega

private lemma div_pow_mod_sum_range (d : ℕ → ℕ) {m r : ℕ} (hd : ∀ i < m, d i < 8192)
    (hr : r < m) :
    ((∑ i ∈ Finset.range m, d i * 8192 ^ i) / 8192 ^ r) % 8192 = d r := by
  induction m with
  | zero => exact absurd hr (Nat.not_lt_zero _)
  | succ m ih =>
      rw [Finset.sum_range_succ]
      have hlt : ∑ i ∈ Finset.range m, d i * 8192 ^ i < 8192 ^ m :=
        sum_mul_pow_lt_pow m (fun i hi ↦ hd i (Nat.lt_succ_of_lt hi))
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hrm | rfl
      · have hsplit : 8192 ^ m = 8192 ^ (m - r) * 8192 ^ r := by
          rw [← pow_add, show m - r + r = m by omega]
        rw [hsplit, ← mul_assoc, Nat.add_mul_div_right _ _ (by positivity)]
        have hdvd : 8192 ∣ d m * 8192 ^ (m - r) :=
          dvd_mul_of_dvd_right (dvd_pow_self 8192 (by omega)) _
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, add_zero, Nat.mod_mod]
        exact ih (fun i hi ↦ hd i (Nat.lt_succ_of_lt hi)) hrm
      · rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
        exact Nat.mod_eq_of_lt (hd r (Nat.lt_succ_self r))

private def polyOfFn (L : ℕ) (w : ℕ → ℕ) : ℕ :=
  ∑ x ∈ Finset.range L, w x * 8192 ^ x

private def resSum (L p : ℕ) (w : ℕ → ℕ) (r : ℕ) : ℕ :=
  ∑ x ∈ (Finset.range L).filter (fun x ↦ x % p = r), w x

private lemma polyOfFn_mod_8191 {L B : ℕ} {w : ℕ → ℕ} (hL : L ≤ 160) (hB : B ≤ 31)
    (hw : ∀ x, w x ≤ B) :
    (polyOfFn L w) % 8191 = ∑ x ∈ Finset.range L, w x := by
  have hbase : 8192 ≡ 1 [MOD 8191] := by decide
  have hmod : polyOfFn L w ≡ ∑ x ∈ Finset.range L, w x [MOD 8191] := by
    dsimp only [polyOfFn]
    refine modEq_sum _ fun x _ ↦ ?_
    simpa using (hbase.pow x).mul_left (w x)
  have hsum_le : ∑ x ∈ Finset.range L, w x ≤ L * B :=
    (Finset.sum_le_sum fun x _ ↦ hw x).trans_eq (by simp)
  have hlt : ∑ x ∈ Finset.range L, w x < 8191 := by nlinarith
  rw [Nat.ModEq] at hmod
  rw [hmod, Nat.mod_eq_of_lt hlt]

private lemma sum_8190_mul_pow_lt_pow_sub_one {p : ℕ} (hp : 1 ≤ p) :
    ∑ r ∈ Finset.range p, 8190 * 8192 ^ r < 8192 ^ p - 1 := by
  have hgeom : ∀ n : ℕ, ∑ r ∈ Finset.range n, 8191 * 8192 ^ r = 8192 ^ n - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        have h1 : 1 ≤ 8192 ^ n := Nat.one_le_pow n 8192 (by decide)
        have hpow : 8192 ^ (n + 1) = 8192 * 8192 ^ n := by ring
        omega
  rw [← hgeom p]
  refine Finset.sum_lt_sum (fun r _ ↦ Nat.mul_le_mul_right _ (by decide)) ?_
  exact ⟨0, Finset.mem_range.mpr hp, by simp⟩

private lemma resSum_sub_le_small_prime {L B p chunks : ℕ} {w : ℕ → ℕ}
    (hL : L ≤ 160) (hB : B ≤ 31) (hp : 1 ≤ p) (hchunks : p ≤ 16 * chunks)
    (hw : ∀ x, w x ≤ B) {r : ℕ} (hr : r < p) :
    resSum L p w r - B ≤ maxDigits chunks ((polyOfFn L w) % (8192 ^ p - 1)) - B := by
  set M := 8192 ^ p - 1
  have hpow_ge : 2 ≤ 8192 ^ p :=
    (show 2 ≤ 8192 ^ 1 by decide).trans (Nat.pow_le_pow_right (by decide) hp)
  have hbase : 8192 ^ p ≡ 1 [MOD M] := by
    rw [Nat.ModEq]
    have hsub : 8192 ^ p = M + 1 := by omega
    rw [hsub, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]
  have hterm : ∀ x : ℕ, 8192 ^ x ≡ 8192 ^ (x % p) [MOD M] := fun x ↦ by
    conv_lhs => rw [← Nat.div_add_mod x p, pow_add, pow_mul]
    simpa using (hbase.pow (x / p)).mul_right (8192 ^ (x % p))
  have hfiber : polyOfFn L w ≡ ∑ i ∈ Finset.range p, resSum L p w i * 8192 ^ i [MOD M] := by
    have h1 : polyOfFn L w ≡ ∑ x ∈ Finset.range L, w x * 8192 ^ (x % p) [MOD M] :=
      modEq_sum _ fun x _ ↦ (hterm x).mul_left (w x)
    have h2 : ∑ x ∈ Finset.range L, w x * 8192 ^ (x % p) =
        ∑ i ∈ Finset.range p, resSum L p w i * 8192 ^ i := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun x ↦ x % p)
        (fun x _ ↦ Finset.mem_range.mpr (Nat.mod_lt x hp))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [resSum]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
    exact h2 ▸ h1
  have hres_le : ∀ i < p, resSum L p w i ≤ 8190 := fun i _ ↦ by
    have hsub_le : resSum L p w i ≤ ∑ x ∈ Finset.range L, w x :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have htot : ∑ x ∈ Finset.range L, w x ≤ L * B :=
      (Finset.sum_le_sum fun x _ ↦ hw x).trans_eq (by simp)
    nlinarith
  have hsum_lt : ∑ i ∈ Finset.range p, resSum L p w i * 8192 ^ i < M :=
    (Finset.sum_le_sum fun i hi ↦
      Nat.mul_le_mul_right _ (hres_le i (Finset.mem_range.mp hi))).trans_lt
      (sum_8190_mul_pow_lt_pow_sub_one hp)
  have hrem_eq : (polyOfFn L w) % M = ∑ i ∈ Finset.range p, resSum L p w i * 8192 ^ i := by
    rw [Nat.ModEq] at hfiber
    rw [hfiber, Nat.mod_eq_of_lt hsum_lt]
  have hdig : resSum L p w r ≤ maxDigits chunks ((polyOfFn L w) % M) := by
    rw [hrem_eq, ← div_pow_mod_sum_range (fun i ↦ resSum L p w i)
      (fun i hi ↦ lt_of_le_of_lt (hres_le i hi) (by decide)) hr]
    exact digit_le_maxDigits chunks _ r (lt_of_lt_of_le hr hchunks)
  exact Nat.sub_le_sub_right hdig B

private lemma polyOfFn_split (a b : ℕ) (w : ℕ → ℕ) :
    polyOfFn (a + b) w =
      polyOfFn a w + 8192 ^ a * ∑ j ∈ Finset.range b, w (a + j) * 8192 ^ j := by
  simp only [polyOfFn, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_add]
  ring

private lemma filter_mod_eq_large_prime {L p r : ℕ} (hpL : p ≤ L) (hL2p : L ≤ 2 * p)
    (hr : r < p) :
    (Finset.range L).filter (fun x ↦ x % p = r) =
      if r < L - p then {r, p + r} else {r} := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_range]
  split_ifs with hr_lt
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hxL, hmod⟩ ↦ ?_, ?_⟩
    · have hdiv_lt : x / p < 2 := Nat.div_lt_of_lt_mul (by omega)
      have hdecomp := Nat.div_add_mod x p
      rcases hq : x / p with _ | _ | k <;> rw [hq] at hdecomp hdiv_lt <;> omega
    · rintro (rfl | rfl)
      · exact ⟨by omega, Nat.mod_eq_of_lt hr⟩
      · exact ⟨by omega, by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hr]⟩
  · simp only [Finset.mem_singleton]
    refine ⟨fun ⟨hxL, hmod⟩ ↦ ?_, ?_⟩
    · have hdiv_lt : x / p < 2 := Nat.div_lt_of_lt_mul (by omega)
      have hdecomp := Nat.div_add_mod x p
      rcases hq : x / p with _ | _ | k <;> rw [hq] at hdecomp hdiv_lt <;> omega
    · rintro rfl; exact ⟨by omega, Nat.mod_eq_of_lt hr⟩

private lemma resSum_sub_le_large_prime {L B p chunks : ℕ} {w : ℕ → ℕ}
    (hB : B ≤ 31) (hpL : p < L) (hL2p : L ≤ 2 * p) (hchunks : L - p ≤ 16 * chunks)
    (hw : ∀ x, w x ≤ B) {r : ℕ} (hr : r < p) :
    resSum L p w r - B ≤
      (if polyOfFn L w / 8192 ^ p = 0 then 0
       else maxDigits chunks (polyOfFn L w % 8192 ^ (L - p) + polyOfFn L w / 8192 ^ p) - B) := by
  have hsplit := polyOfFn_split p (L - p) w
  rw [show p + (L - p) = L by omega] at hsplit
  have hlo_lt : polyOfFn p w < 8192 ^ p :=
    sum_mul_pow_lt_pow p (fun i _ ↦ lt_of_le_of_lt (hw i) (by omega))
  have hhi_eq : polyOfFn L w / 8192 ^ p = ∑ j ∈ Finset.range (L - p), w (p + j) * 8192 ^ j := by
    rw [hsplit, mul_comm (8192 ^ p), Nat.add_mul_div_right _ _ (by positivity),
      Nat.div_eq_of_lt hlo_lt, zero_add]
  have hres_eq : resSum L p w r = if r < L - p then w r + w (p + r) else w r := by
    dsimp only [resSum]
    rw [filter_mod_eq_large_prime hpL.le hL2p hr]
    split_ifs with hlt
    · rw [Finset.sum_pair (by omega)]
    · rw [Finset.sum_singleton]
  split_ifs with hhi0
  · rw [hhi_eq, Finset.sum_eq_zero_iff] at hhi0
    rw [hres_eq]
    split_ifs with hlt
    · have hw_pr : w (p + r) = 0 := by
        rcases mul_eq_zero.mp (hhi0 r (Finset.mem_range.mpr hlt)) with hw0 | hpow0
        · exact hw0
        · exact absurd hpow0 (by positivity)
      have hwr := hw r; omega
    · have hwr := hw r; omega
  · rw [hres_eq]
    split_ifs with hlt
    · have hsplit2 := polyOfFn_split (L - p) (p - (L - p)) w
      rw [show L - p + (p - (L - p)) = p by omega] at hsplit2
      have hsub_lt : polyOfFn (L - p) w < 8192 ^ (L - p) :=
        sum_mul_pow_lt_pow (L - p) (fun i _ ↦ lt_of_le_of_lt (hw i) (by omega))
      have hmod_eq : polyOfFn L w % 8192 ^ (L - p) = polyOfFn (L - p) w := by
        have hdvd_p : 8192 ^ (L - p) ∣ 8192 ^ p := Nat.pow_dvd_pow 8192 (by omega)
        rw [hsplit, hsplit2, add_assoc]
        have hdvd_tail :
            8192 ^ (L - p) ∣
              8192 ^ (L - p) * ∑ j ∈ Finset.range (p - (L - p)), w (L - p + j) * 8192 ^ j +
                8192 ^ p * ∑ j ∈ Finset.range (L - p), w (p + j) * 8192 ^ j :=
          dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hdvd_p _)
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd_tail, add_zero, Nat.mod_mod,
          Nat.mod_eq_of_lt hsub_lt]
      have hsum_add : polyOfFn L w % 8192 ^ (L - p) + polyOfFn L w / 8192 ^ p =
          ∑ j ∈ Finset.range (L - p), (w j + w (p + j)) * 8192 ^ j := by
        rw [hmod_eq, hhi_eq]
        dsimp only [polyOfFn]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hdig : w r + w (p + r) ≤
          maxDigits chunks (polyOfFn L w % 8192 ^ (L - p) + polyOfFn L w / 8192 ^ p) := by
        rw [hsum_add, ← div_pow_mod_sum_range (fun j ↦ w j + w (p + j))
          (fun j _ ↦ by have := hw j; have := hw (p + j); omega) hlt]
        exact digit_le_maxDigits chunks _ r (lt_of_lt_of_le hlt hchunks)
      exact Nat.sub_le_sub_right hdig B
    · have hwr := hw r; omega

/-! ### 5. Soundness of `verifyCert` and Odd Jacobsthal Bounds -/

private def primeSpecsWf (L : ℕ) (ps : List (ℕ × Bool × ℕ × ℕ × ℕ)) : Prop :=
  ps.Pairwise (fun a b ↦ a.1 < b.1) ∧
  ∀ sp ∈ ps, 3 ≤ sp.1 ∧ sp.1 < L ∧ sp = mkPrimeSpec L sp.1

private lemma mkPrimeSpec_fst (L p : ℕ) : (mkPrimeSpec L p).1 = p := by
  simp only [mkPrimeSpec]
  cases Nat.ble (Nat.mul 2 p) L <;> rfl

private lemma primeSpecsWf_cons_inv {L : ℕ} {sp : ℕ × Bool × ℕ × ℕ × ℕ}
    {ps : List (ℕ × Bool × ℕ × ℕ × ℕ)} (h : primeSpecsWf L (sp :: ps)) :
    primeSpecsWf L ps :=
  ⟨h.1.of_cons, fun s hs ↦ h.2 s (List.mem_cons.mpr (Or.inr hs))⟩

private lemma primeSpecsWf_primeSpecsFrom (L idx : ℕ) :
    primeSpecsWf L (primeSpecsFrom L idx) := by
  dsimp only [primeSpecsFrom]
  set base := (oddPrimes36.drop idx).filter (fun p ↦ Nat.ble (Nat.add p 1) L)
  have hbase_pw : base.Pairwise (· < ·) := oddPrimes36_pairwise_lt.drop.filter _
  have hpw : (base.map (mkPrimeSpec L)).Pairwise (fun a b ↦ a.1 < b.1) := by
    rw [List.pairwise_map]
    simpa only [mkPrimeSpec_fst] using hbase_pw
  refine ⟨hpw, fun sp hsp ↦ ?_⟩
  rcases List.mem_map.mp hsp with ⟨p, hp_base, rfl⟩
  rw [mkPrimeSpec_fst]
  have hp_mem : p ∈ oddPrimes36.drop idx := (List.mem_filter.mp hp_base).1
  have hp_lt : p < L := Nat.ble_eq.mp (List.mem_filter.mp hp_base).2
  exact ⟨oddPrimes36_three_le p (List.mem_of_mem_drop hp_mem), hp_lt, rfl⟩

private lemma sum_prime_excess_ge_subset {L B : ℕ} {w : ℕ → ℕ}
    {ps : List (ℕ × Bool × ℕ × ℕ × ℕ)} (hL : L ≤ 160) (hB : B ≤ 31)
    (hw : ∀ x, w x ≤ B) (hv : primeSpecsWf L ps) (c : ℕ → ℕ)
    (hc : ∀ sp ∈ ps, c sp.1 < sp.1) :
    ∑ q ∈ (ps.map Prod.fst).toFinset, (resSum L q w (c q) - B) ≤
      sumPrimeExcess (polyOfFn L w) B ps := by
  induction ps with
  | nil => simp [sumPrimeExcess]
  | cons sp ps ih =>
      have hv_tail := primeSpecsWf_cons_inv hv
      rcases hv with ⟨hpw, hall⟩
      have hsp_mem : sp ∈ sp :: ps := List.mem_cons.mpr (Or.inl rfl)
      obtain ⟨hp3, hpL, hsp_eq⟩ := hall sp hsp_mem
      have hnot_mem : sp.1 ∉ (ps.map Prod.fst).toFinset := by
        rw [List.mem_toFinset, List.mem_map]
        rintro ⟨s', hs', heq⟩
        exact (List.rel_of_pairwise_cons hpw hs').ne heq.symm
      rw [List.map_cons, List.toFinset_cons, Finset.sum_insert hnot_mem]
      set p := sp.1
      simp only [sumPrimeExcess]
      rw [hsp_eq]
      simp only [mkPrimeSpec]
      cases h2p : Nat.ble (Nat.mul 2 p) L
      · simp only
        have h2p_gt : L < 2 * p := not_le.mp fun hle ↦ by
          have hb : Nat.ble (Nat.mul 2 p) L = true := Nat.ble_eq.mpr hle
          exact Bool.noConfusion (h2p.symm.trans hb)
        have hchunks : L - p ≤ 16 * ((L - p + 15) / 16) := by omega
        have hterm := resSum_sub_le_large_prime hB hpL h2p_gt.le hchunks hw (hc sp hsp_mem)
        cases hhi0 : Nat.beq (Nat.div (polyOfFn L w) (Nat.pow 8192 p)) 0
        · have hne0 : polyOfFn L w / 8192 ^ p ≠ 0 :=
            fun h0 ↦ Bool.noConfusion (hhi0.symm.trans (Nat.beq_eq.mpr h0))
          simp only [hne0, ↓reduceIte] at hterm
          have htail := ih hv_tail (fun s hs ↦ hc s (List.mem_cons.mpr (Or.inr hs)))
          exact add_le_add hterm htail
        · have heq0 : polyOfFn L w / 8192 ^ p = 0 := Nat.beq_eq.mp hhi0
          simp only [heq0, ↓reduceIte, nonpos_iff_eq_zero] at hterm
          rw [hterm, zero_add]
          refine le_of_eq (Finset.sum_eq_zero fun q hq ↦ ?_)
          rw [List.mem_toFinset, List.mem_map] at hq
          rcases hq with ⟨s', hs', rfl⟩
          have hs'_mem : s' ∈ sp :: ps := List.mem_cons.mpr (Or.inr hs')
          have hp_lt_q : p < s'.1 := List.rel_of_pairwise_cons hpw hs'
          obtain ⟨_, hqL, _⟩ := hall s' hs'_mem
          have h2q_gt : L < 2 * s'.1 := by omega
          have hhi_q : polyOfFn L w / 8192 ^ s'.1 = 0 := by
            have hlt_p : polyOfFn L w < 8192 ^ p := Nat.lt_of_div_eq_zero (by positivity) heq0
            exact Nat.div_eq_of_lt
              (lt_of_lt_of_le hlt_p (Nat.pow_le_pow_right (by decide) hp_lt_q.le))
          have hq_term := resSum_sub_le_large_prime hB hqL h2q_gt.le
            (chunks := (L - s'.1 + 15) / 16) (by omega) hw (hc s' hs'_mem)
          simpa [hhi_q, nonpos_iff_eq_zero] using hq_term
      · simp only
        have hchunks : p ≤ 16 * ((p + 15) / 16) := by omega
        have hterm := resSum_sub_le_small_prime hL hB (by omega) hchunks hw (hc sp hsp_mem)
        have htail := ih hv_tail (fun s hs ↦ hc s (List.mem_cons.mpr (Or.inr hs)))
        exact add_le_add hterm htail

private def weightOfList : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0 | xw :: rest, y => if y = xw.1 then xw.2 else weightOfList rest y

private lemma weightOfList_le {xws : List (ℕ × ℕ)} {B : ℕ} (hB : ∀ xw ∈ xws, xw.2 ≤ B) (y : ℕ) :
    weightOfList xws y ≤ B := by
  induction xws with
  | nil => exact Nat.zero_le B
  | cons xw rest ih =>
      simp only [weightOfList]; split_ifs
      · exact hB xw (List.mem_cons.mpr (Or.inl rfl))
      · exact ih (fun z hz ↦ hB z (List.mem_cons.mpr (Or.inr hz)))

private lemma weightOfList_eq_zero_of_not_mem {xws : List (ℕ × ℕ)} {y : ℕ}
    (hy : y ∉ xws.map Prod.fst) : weightOfList xws y = 0 := by
  induction xws with
  | nil => rfl
  | cons xw rest ih =>
      rw [List.map_cons, List.mem_cons, not_or] at hy
      simp only [weightOfList, hy.1, ↓reduceIte]; exact ih hy.2

private lemma evalWeightPoly_eq_polyOfFn {L : ℕ} {xws : List (ℕ × ℕ)}
    (hnodup : (xws.map Prod.fst).Nodup) (hlt : ∀ xw ∈ xws, xw.1 < L) :
    evalWeightPoly xws = polyOfFn L (weightOfList xws) := by
  induction xws with
  | nil => simp [evalWeightPoly, polyOfFn, weightOfList]
  | cons xw rest ih =>
      rw [List.map_cons, List.nodup_cons] at hnodup
      have hxL : xw.1 ∈ Finset.range L :=
        Finset.mem_range.mpr (hlt xw (List.mem_cons.mpr (Or.inl rfl)))
      have h0 : weightOfList rest xw.1 = 0 := weightOfList_eq_zero_of_not_mem hnodup.1
      have ih_eq := ih hnodup.2 (fun z hz ↦ hlt z (List.mem_cons.mpr (Or.inr hz)))
      dsimp only [evalWeightPoly, polyOfFn] at ih_eq ⊢
      rw [← Finset.add_sum_erase _ _ hxL]
      have hhead : weightOfList (xw :: rest) xw.1 = xw.2 := by simp [weightOfList]
      have herase : ∑ x ∈ (Finset.range L).erase xw.1, weightOfList (xw :: rest) x * 8192 ^ x =
          ∑ x ∈ Finset.range L, weightOfList rest x * 8192 ^ x := by
        rw [← Finset.add_sum_erase _ (fun x ↦ weightOfList rest x * 8192 ^ x) hxL, h0, zero_mul,
          zero_add]
        exact Finset.sum_congr rfl fun x hx ↦ by simp [weightOfList, (Finset.mem_erase.mp hx).1]
      rw [hhead, herase, ← ih_eq]; rfl

private lemma sum_range_weightOfList_eq_toFinset {L : ℕ} {xws : List (ℕ × ℕ)}
    (hlt : ∀ xw ∈ xws, xw.1 < L) :
    ∑ x ∈ Finset.range L, weightOfList xws x =
      ∑ x ∈ (xws.map Prod.fst).toFinset, weightOfList xws x := by
  symm; refine Finset.sum_subset (fun x hx ↦ ?_) (fun _ _ hx_not ↦ ?_)
  · rcases List.mem_map.mp (List.mem_toFinset.mp hx) with ⟨xw, hxw, rfl⟩
    exact Finset.mem_range.mpr (hlt xw hxw)
  · exact weightOfList_eq_zero_of_not_mem ( hx_not ∘ List.mem_toFinset.mpr )

/-- Semantic refutation predicate: no set `S` of at most `k` odd primes can cover `u` while
restricting primes outside `ps` to at most $1$ hit in `u`. -/
def OddCoverRefuted (ps : List (ℕ × Bool × ℕ × ℕ × ℕ)) (u : List ℕ) (k : ℕ) : Prop :=
  ¬ ∃ (S : Finset ℕ) (c : ℕ → ℕ), S.card ≤ k ∧ (∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ c q < q) ∧
      (∀ x ∈ u, ∃ q ∈ S, x % q = c q) ∧
      (∀ q ∈ S, q ∉ ps.map Prod.fst → (u.filter (fun x ↦ x % q = c q)).length ≤ 1)

/-- Definitional unfolding of `Nat.OddCoverRefuted`. -/
theorem oddCoverRefuted_def (ps : List (ℕ × Bool × ℕ × ℕ × ℕ)) (u : List ℕ) (k : ℕ) :
    OddCoverRefuted ps u k ↔ ¬ ∃ (S : Finset ℕ) (c : ℕ → ℕ), S.card ≤ k ∧
      (∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ c q < q) ∧ (∀ x ∈ u, ∃ q ∈ S, x % q = c q) ∧
      (∀ q ∈ S, q ∉ ps.map Prod.fst → (u.filter (fun x ↦ x % q = c q)).length ≤ 1) := Iff.rfl

private lemma oddCoverRefuted_of_checkLeafPoly {L B k : ℕ}
    {ps : List (ℕ × Bool × ℕ × ℕ × ℕ)} {u : List ℕ}
    {xws : List (ℕ × ℕ)} (hL : L ≤ 160) (hB31 : B ≤ 31)
    (hv : primeSpecsWf L ps) (hu_nd : u.Nodup) (hu_lt : ∀ x ∈ u, x < L)
    (hxws_u : xws.map Prod.fst = u) (hxws_B : ∀ xw ∈ xws, xw.2 ≤ B)
    (hchk : checkLeafPoly (evalWeightPoly xws) B k ps = true) :
    OddCoverRefuted ps u k := by
  rintro ⟨S, c, hcard, hS_prime, hcov, hsingle⟩
  set w := weightOfList xws
  have hw_le : ∀ x, w x ≤ B := weightOfList_le hxws_B
  have hlt_xws : ∀ xw ∈ xws, xw.1 < L := fun xw hxw ↦
    hu_lt xw.1 (hxws_u ▸ List.mem_map_of_mem hxw)
  have hpoly_eq : evalWeightPoly xws = polyOfFn L w :=
    evalWeightPoly_eq_polyOfFn (hxws_u.symm ▸ hu_nd) hlt_xws
  have hble : B * k + sumPrimeExcess (polyOfFn L w) B ps + 1 ≤ ∑ x ∈ u.toFinset, w x := by
    have h1 : B * k + sumPrimeExcess (polyOfFn L w) B ps + 1 ≤ (polyOfFn L w) % 8191 := by
      rw [← hpoly_eq]
      exact Nat.ble_eq.mp hchk
    rw [polyOfFn_mod_8191 hL hB31 hw_le, sum_range_weightOfList_eq_toFinset hlt_xws, hxws_u] at h1
    exact h1
  have hcover_sub :
      u.toFinset ⊆ S.biUnion (fun q ↦ u.toFinset.filter (fun x ↦ x % q = c q)) := by
    intro x hx
    rw [List.mem_toFinset] at hx
    obtain ⟨q, hqS, hxq⟩ := hcov x hx
    exact Finset.mem_biUnion.mpr ⟨q, hqS, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx, hxq⟩⟩
  have hsum_union : ∑ x ∈ u.toFinset, w x ≤
      ∑ q ∈ S, ∑ x ∈ u.toFinset.filter (fun x ↦ x % q = c q), w x :=
    (Finset.sum_le_sum_of_subset hcover_sub).trans (sum_biUnion_le_nat _ _ _)
  set Pset := (ps.map Prod.fst).toFinset
  let c' : ℕ → ℕ := fun q ↦ if q ∈ S then c q else 0
  have hc'_lt : ∀ sp ∈ ps, c' sp.1 < sp.1 := fun sp hsp ↦ by
    dsimp only [c']
    split_ifs with hqS
    · exact (hS_prime sp.1 hqS).2.2
    · have hp3 := (hv.2 sp hsp).1; omega
  have hq_bound : ∀ q ∈ S,
      ∑ x ∈ u.toFinset.filter (fun x ↦ x % q = c q), w x ≤
        B + (if q ∈ Pset then resSum L q w (c' q) - B else 0) := by
    intro q hqS
    split_ifs with hqP
    · have hsub_range : u.toFinset.filter (fun x ↦ x % q = c q) ⊆
          (Finset.range L).filter (fun x ↦ x % q = c' q) := by
        intro x hx
        rw [Finset.mem_filter, List.mem_toFinset] at hx
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (hu_lt x hx.1), by simp [c', hqS, hx.2]⟩
      have hle_res : ∑ x ∈ u.toFinset.filter (fun x ↦ x % q = c q), w x ≤ resSum L q w (c' q) :=
        Finset.sum_le_sum_of_subset hsub_range
      omega
    · have hnot : q ∉ ps.map Prod.fst := fun hm ↦ hqP (List.mem_toFinset.mpr hm)
      have hcard1 : (u.toFinset.filter (fun x ↦ x % q = c q)).card ≤ 1 := by
        have heq_f : u.toFinset.filter (fun x ↦ x % q = c q) =
            (u.filter (fun x ↦ x % q = c q)).toFinset := by ext x; simp
        rw [heq_f, List.toFinset_card_of_nodup (hu_nd.filter _)]
        exact hsingle q hqS hnot
      calc
        ∑ x ∈ u.toFinset.filter (fun x ↦ x % q = c q), w x
            ≤ ∑ _x ∈ u.toFinset.filter (fun x ↦ x % q = c q), B :=
          Finset.sum_le_sum fun x _ ↦ hw_le x
        _ = (u.toFinset.filter (fun x ↦ x % q = c q)).card * B := by simp
        _ ≤ 1 * B := Nat.mul_le_mul_right B hcard1
        _ = B + 0 := by omega
  have hsum_S : ∑ q ∈ S, ∑ x ∈ u.toFinset.filter (fun x ↦ x % q = c q), w x ≤
      B * k + sumPrimeExcess (polyOfFn L w) B ps := by
    calc
      ∑ q ∈ S, ∑ x ∈ u.toFinset.filter (fun x ↦ x % q = c q), w x
          ≤ ∑ q ∈ S, (B + if q ∈ Pset then resSum L q w (c' q) - B else 0) :=
        Finset.sum_le_sum hq_bound
      _ = S.card * B + ∑ q ∈ S.filter (· ∈ Pset), (resSum L q w (c' q) - B) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_ite,
            Finset.sum_const_zero, add_zero]
      _ ≤ B * k + ∑ q ∈ Pset, (resSum L q w (c' q) - B) :=
          add_le_add (by nlinarith) (Finset.sum_le_sum_of_subset fun _ hq ↦
            (Finset.mem_filter.mp hq).2)
      _ ≤ B * k + sumPrimeExcess (polyOfFn L w) B ps :=
          Nat.add_le_add_left (sum_prime_excess_ge_subset hL hB31 hw_le hv c' hc'_lt) _
  have hcontra := hsum_union.trans hsum_S
  omega

/-! ### 6. List Filtering, Reflection Symmetry, and Branch Soundness -/

private lemma constWeights_map_fst (u : List ℕ) : (constWeights u).map Prod.fst = u := by
  induction u with | nil => rfl | cons _ _ ih => simp [constWeights, ih]

private lemma constWeights_le {u : List ℕ} {B : ℕ} (hB : 1 ≤ B) :
    ∀ xw ∈ constWeights u, xw.2 ≤ B := by
  induction u with
  | nil => simp [constWeights]
  | cons _ _ ih =>
      intro xw hxw; rcases List.mem_cons.mp hxw with rfl | hmem; · exact hB
      exact ih xw hmem

private lemma decodeWeights_map_fst (u : List ℕ) (B s : ℕ) :
    (decodeWeights u B s).map Prod.fst = u := by
  induction u generalizing s with | nil => rfl | cons _ _ ih => simp [decodeWeights, ih]

private lemma decodeWeights_le (u : List ℕ) (B s : ℕ) :
    ∀ xw ∈ decodeWeights u B s, xw.2 ≤ B := by
  induction u generalizing s with
  | nil => simp [decodeWeights]
  | cons _ _ ih =>
      intro xw hxw; rcases List.mem_cons.mp hxw with rfl | hmem
      · dsimp only; cases hble : Nat.ble (Nat.mod s 32) B
        · exact le_rfl
        · exact Nat.ble_eq.mp hble
      · exact ih (Nat.div s 32) xw hmem

private lemma filterNotResU_eq_filter (p r : ℕ) (u : List ℕ) :
    filterNotResU p r u = u.filter (fun x ↦ !(Nat.beq (Nat.mod x p) r)) := by
  induction u with
  | nil => rfl
  | cons x _ ih =>
      simp only [filterNotResU, List.filter_cons]; cases Nat.beq (Nat.mod x p) r <;> simp [ih]

private lemma filterNotRes_map_fst (p r : ℕ) (xws : List (ℕ × ℕ)) :
    (filterNotRes p r xws).map Prod.fst = filterNotResU p r (xws.map Prod.fst) := by
  induction xws with
  | nil => rfl
  | cons xw _ ih =>
      simp only [filterNotRes, List.map_cons, filterNotResU]
      cases Nat.beq (Nat.mod xw.1 p) r <;> simp [ih]

private lemma filterNotRes_le {p r B : ℕ} {xws : List (ℕ × ℕ)} (hB : ∀ xw ∈ xws, xw.2 ≤ B) :
    ∀ xw ∈ filterNotRes p r xws, xw.2 ≤ B := by
  induction xws with
  | nil => simp [filterNotRes]
  | cons xw rest ih =>
      intro z hz; simp only [filterNotRes] at hz
      cases h : Nat.beq (Nat.mod xw.1 p) r <;> rw [h] at hz
      · rcases List.mem_cons.mp hz with rfl | hm
        · exact hB z (List.mem_cons.mpr (Or.inl rfl))
        · exact ih (fun y hy ↦ hB y (List.mem_cons.mpr (Or.inr hy))) z hm
      · exact ih (fun y hy ↦ hB y (List.mem_cons.mpr (Or.inr hy))) z hz

private lemma countHits_eq_length_filter (p r : ℕ) (u : List ℕ) :
    countHits p r u = (u.filter (fun x ↦ x % p = r)).length := by
  induction u with
  | nil => rfl
  | cons x _ ih =>
      have hadd (a b : ℕ) : Nat.add a b = a + b := rfl
      simp only [countHits, List.filter_cons, hadd]
      cases h : Nat.beq (Nat.mod x p) r
      · have hne : x % p ≠ r := fun heq ↦ Bool.noConfusion (h.symm.trans (Nat.beq_eq.mpr heq))
        simp [hne, ih]
      · have heq : x % p = r := Nat.beq_eq.mp h
        simp [heq, ih, Nat.add_comm]

private lemma mem_activeRes_of {L p : ℕ} {symBroken : Bool} {u : List ℕ} {r : ℕ}
    (hr : r < p) (hsym : symBroken = true ∨ r ≤ (L - 1 - r) % p)
    (hhits : 2 ≤ (u.filter (fun x ↦ x % p = r)).length) :
    (r, symBroken || Nat.ble (r + 1) ((L - 1 - r) % p)) ∈ activeRes L p symBroken u p := by
  have hsub (a b : ℕ) : Nat.sub a b = a - b := rfl
  have hadd (a b : ℕ) : Nat.add a b = a + b := rfl
  have hmod (a b : ℕ) : Nat.mod a b = a % b := rfl
  suffices ∀ rem ≤ p, p - rem ≤ r →
      (r, symBroken || Nat.ble (r + 1) ((L - 1 - r) % p)) ∈ activeRes L p symBroken u rem by
    exact this p le_rfl (by omega)
  intro rem hrem hge
  induction rem with
  | zero => omega
  | succ rem ih =>
      simp only [activeRes, hsub, hadd, hmod]
      by_cases heq : p - 1 - rem = r
      · have hkeep : (symBroken || Nat.ble r ((L - 1 - r) % p)) = true := by
          rcases hsym with hsb | hle
          · simp [hsb]
          · simp [Nat.ble_eq.mpr hle]
        have hcnt : Nat.ble 2 (countHits p r u) = true := by
          rw [countHits_eq_length_filter]; exact Nat.ble_eq.mpr hhits
        rw [heq, hkeep, hcnt]
        exact List.mem_cons.mpr (Or.inl rfl)
      · have hnext := ih (by omega) (by omega)
        cases ((symBroken || Nat.ble (p - 1 - rem) ((L - 1 - (p - 1 - rem)) % p)) &&
            Nat.ble 2 (countHits p (p - 1 - rem) u)) <;> simp [hnext]

private lemma mir_mod_iff {L q r x : ℕ} (hL : 1 ≤ L) (hq : 1 ≤ q) (hr : r < q) (hx : x < L) :
    (L - 1 - x) % q = r ↔ x % q = (q * L + (L - 1) - r) % q := by
  set r' := (q * L + (L - 1) - r) % q
  have hr_le : r ≤ q * L + (L - 1) := by nlinarith
  constructor
  · intro h1
    have hcong : x + r ≡ r' + r [MOD q] := by
      calc
        x + r ≡ x + (L - 1 - x) % q [MOD q] := by rw [h1]
        _ ≡ x + (L - 1 - x) [MOD q] := (Nat.mod_modEq (L - 1 - x) q).add_left x
        _ ≡ x + (L - 1 - x) + q * L [MOD q] := by rw [Nat.ModEq, Nat.add_mul_mod_self_left]
        _ = (q * L + (L - 1) - r) + r := by omega
        _ ≡ r' + r [MOD q] := (Nat.mod_modEq _ q).symm.add_right r
    have hxr' : x ≡ r' [MOD q] := Nat.ModEq.add_right_cancel' r hcong
    rw [Nat.ModEq] at hxr'
    rw [hxr', Nat.mod_eq_of_lt (Nat.mod_lt _ hq)]
  · intro h2
    have hcong : (L - 1 - x) + r' ≡ r + r' [MOD q] := by
      calc
        (L - 1 - x) + r' ≡ (L - 1 - x) + x % q [MOD q] := by rw [h2]
        _ ≡ (L - 1 - x) + x [MOD q] := (Nat.mod_modEq x q).add_left _
        _ ≡ (L - 1 - x) + x + q * L [MOD q] := by rw [Nat.ModEq, Nat.add_mul_mod_self_left]
        _ = (q * L + (L - 1) - r) + r := by omega
        _ ≡ r' + r [MOD q] := (Nat.mod_modEq _ q).symm.add_right r
        _ = r + r' := add_comm _ _
    have hlr : L - 1 - x ≡ r [MOD q] := Nat.ModEq.add_right_cancel' r' hcong
    rw [Nat.ModEq] at hlr
    rw [hlr, Nat.mod_eq_of_lt hr]

private lemma card_filter_mir_eq {L q r : ℕ} {u : List ℕ} (hL : 1 ≤ L) (hq : 1 ≤ q) (hr : r < q)
    (hu_nd : u.Nodup) (hu_lt : ∀ x ∈ u, x < L) (hsym : ∀ x ∈ u, L - 1 - x ∈ u) :
    (u.filter (fun x ↦ x % q = (q * L + (L - 1) - r) % q)).length =
      (u.filter (fun y ↦ y % q = r)).length := by
  rw [← List.toFinset_card_of_nodup (hu_nd.filter _),
    ← List.toFinset_card_of_nodup (hu_nd.filter _)]
  refine Finset.card_bij (fun x _ ↦ L - 1 - x) ?_ ?_ ?_
  · intro x hx
    rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx ⊢
    exact ⟨hsym x hx.1, (mir_mod_iff hL hq hr (hu_lt x hx.1)).mpr hx.2⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [List.mem_toFinset, List.mem_filter] at hx₁ hx₂
    have h1 := hu_lt x₁ hx₁.1; have h2 := hu_lt x₂ hx₂.1; omega
  · intro y hy
    rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hy
    have hyL := hu_lt y hy.1
    have hx_mem := hsym y hy.1
    have hinv : L - 1 - (L - 1 - y) = y := by omega
    refine ⟨L - 1 - y, ?_, hinv⟩
    rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨hx_mem, (mir_mod_iff hL hq hr (hu_lt _ hx_mem)).mp (hinv.symm ▸ hy.2)⟩

/-- **Branching & Reflection-Symmetry Combinator**: if every active residue child and the skip
child of `pHead :: psRest` satisfy `OddCoverRefuted`, then `pHead :: psRest` satisfies
`OddCoverRefuted`. -/
theorem oddCoverRefuted_of_branch {L k : ℕ} {pHead : ℕ × Bool × ℕ × ℕ × ℕ}
    {psRest : List (ℕ × Bool × ℕ × ℕ × ℕ)} {u : List ℕ} {symBroken : Bool}
    (_hk : 1 ≤ k) (hpL : pHead.1 < L) (hp1 : 1 ≤ pHead.1)
    (hu_nd : u.Nodup) (hu_lt : ∀ x ∈ u, x < L)
    (hsym : symBroken = true ∨ ∀ x ∈ u, L - 1 - x ∈ u)
    (hchildren : ∀ rn ∈ activeRes L pHead.1 symBroken u pHead.1,
      OddCoverRefuted psRest (filterNotResU pHead.1 rn.1 u) (k - 1))
    (hskip : OddCoverRefuted psRest u k) :
    OddCoverRefuted (pHead :: psRest) u k := by
  set p := pHead.1
  rintro ⟨S, c, hcard, hS_prime, hcov, hsingle⟩
  by_cases hp_act : p ∈ S ∧ 2 ≤ (u.filter (fun x ↦ x % p = c p)).length
  · rcases hp_act with ⟨hpS, hhits⟩
    have hcp : c p < p := (hS_prime p hpS).2.2
    have hL1 : 1 ≤ L := by omega
    have hex_canon : ∃ (c₀ : ℕ → ℕ),
        (∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ c₀ q < q) ∧
        (∀ x ∈ u, ∃ q ∈ S, x % q = c₀ q) ∧
        (∀ q ∈ S, q ∉ (pHead :: psRest).map Prod.fst →
          (u.filter (fun x ↦ x % q = c₀ q)).length ≤ 1) ∧
        2 ≤ (u.filter (fun x ↦ x % p = c₀ p)).length ∧
        (symBroken = true ∨ c₀ p ≤ (L - 1 - c₀ p) % p) := by
      rcases hsym with hsb | hmir_u
      · exact ⟨c, hS_prime, hcov, hsingle, hhits, Or.inl hsb⟩
      · by_cases hle_mir : c p ≤ (L - 1 - c p) % p
        · exact ⟨c, hS_prime, hcov, hsingle, hhits, Or.inr hle_mir⟩
        · push Not at hle_mir
          let c' : ℕ → ℕ := fun q ↦ (q * L + (L - 1) - c q) % q
          have hc'_prime : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ c' q < q := fun q hq ↦ by
            obtain ⟨hqp, hq2, _⟩ := hS_prime q hq
            exact ⟨hqp, hq2, Nat.mod_lt _ hqp.pos⟩
          have hc'_cov : ∀ x ∈ u, ∃ q ∈ S, x % q = c' q := fun x hx ↦ by
            obtain ⟨q, hqS, hyq⟩ := hcov (L - 1 - x) (hmir_u x hx)
            obtain ⟨hqp, _, hcq⟩ := hS_prime q hqS
            exact ⟨q, hqS, (mir_mod_iff hL1 hqp.pos hcq (hu_lt x hx)).mp hyq⟩
          have hc'_single : ∀ q ∈ S, q ∉ (pHead :: psRest).map Prod.fst →
              (u.filter (fun x ↦ x % q = c' q)).length ≤ 1 := fun q hqS hnot ↦ by
            obtain ⟨hqp, _, hcq⟩ := hS_prime q hqS
            rw [card_filter_mir_eq hL1 hqp.pos hcq hu_nd hu_lt hmir_u]
            exact hsingle q hqS hnot
          have hc'_p_eq : c' p = (L - 1 - c p) % p := by
            have h1 : p * L + (L - 1) - c p = p * L + (L - 1 - c p) :=
              Nat.add_sub_assoc (by omega : c p ≤ L - 1) (p * L)
            change (p * L + (L - 1) - c p) % p = _
            rw [h1, Nat.mul_add_mod_self_left]
          have hc'_hits : 2 ≤ (u.filter (fun x ↦ x % p = c' p)).length := by
            rw [card_filter_mir_eq hL1 hp1 hcp hu_nd hu_lt hmir_u]
            exact hhits
          have hc'_mir : c' p ≤ (L - 1 - c' p) % p := by
            rw [hc'_p_eq]
            set m := (L - 1 - c p) % p
            have hm_lt : m < p := Nat.mod_lt _ hp1
            have hcong : L - 1 - m ≡ c p [MOD p] := by
              have h4 : (L - 1 - m) + m ≡ c p + m [MOD p] := by
                calc
                  (L - 1 - m) + m = c p + (L - 1 - c p) := by omega
                  _ ≡ c p + m [MOD p] := (Nat.mod_modEq (L - 1 - c p) p).symm.add_left (c p)
              exact Nat.ModEq.add_right_cancel' m h4
            rw [Nat.ModEq] at hcong
            rw [hcong, Nat.mod_eq_of_lt hcp]
            exact hle_mir.le
          exact ⟨c', hc'_prime, hc'_cov, hc'_single, hc'_hits, Or.inr hc'_mir⟩
    obtain ⟨c₀, hc₀_prime, hc₀_cov, hc₀_single, hc₀_hits, hc₀_sym⟩ := hex_canon
    set r₀ := c₀ p
    have hr₀ : r₀ < p := (hc₀_prime p hpS).2.2
    set ns := symBroken || Nat.ble (r₀ + 1) ((L - 1 - r₀) % p)
    have hmem_act := mem_activeRes_of hr₀ hc₀_sym hc₀_hits
    refine hchildren (r₀, ns) hmem_act ⟨S.erase p, c₀, ?_, ?_, ?_, ?_⟩
    · have hcard_er := Finset.card_erase_of_mem hpS
      have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨p, hpS⟩
      omega
    · exact fun q hq ↦ hc₀_prime q (Finset.mem_of_mem_erase hq)
    · intro x hx
      rw [filterNotResU_eq_filter, List.mem_filter] at hx
      rcases hx with ⟨hxu, hnep⟩
      rw [Bool.not_eq_true'] at hnep
      obtain ⟨q, hqS, hxq⟩ := hc₀_cov x hxu
      have hqp : q ≠ p := fun heq ↦ by
        have hxp : Nat.mod x p = r₀ := by change x % p = c₀ p; rw [← heq]; exact hxq
        exact Bool.noConfusion (hnep.symm.trans (Nat.beq_eq.mpr hxp))
      exact ⟨q, Finset.mem_erase.mpr ⟨hqp, hqS⟩, hxq⟩
    · intro q hq hnot_rest
      rcases Finset.mem_erase.mp hq with ⟨hqp, hqS⟩
      have hqp' : q ≠ pHead.1 := hqp
      have hnot_cons : q ∉ (pHead :: psRest).map Prod.fst := by
        simp [List.map_cons, hqp', hnot_rest]
      rw [filterNotResU_eq_filter]
      have hsub : ((u.filter fun x ↦ !(Nat.beq (Nat.mod x p) r₀)).filter
          fun x ↦ x % q = c₀ q).length ≤ (u.filter fun x ↦ x % q = c₀ q).length := by
        rw [List.filter_comm]; exact List.length_filter_le _ _
      exact hsub.trans (hc₀_single q hqS hnot_cons)
  · refine hskip ⟨S, c, hcard, hS_prime, hcov, fun q hqS hnot_rest ↦ ?_⟩
    by_cases hqp : q = pHead.1
    · rw [hqp] at hqS ⊢; by_contra! hgt; exact hp_act ⟨hqS, hgt⟩
    · exact hsingle q hqS (by simp [List.map_cons, hqp, hnot_rest])

private lemma symValid_filterNotResU {L p r : ℕ} {u : List ℕ} {symBroken : Bool}
    (hL : 1 ≤ L) (hp1 : 1 ≤ p) (hpL : p < L) (hr : r < p) (hu_lt : ∀ x ∈ u, x < L)
    (hsym : symBroken = true ∨ ∀ x ∈ u, L - 1 - x ∈ u)
    (hle : symBroken = true ∨ r ≤ (L - 1 - r) % p) :
    (symBroken || Nat.ble (r + 1) ((L - 1 - r) % p)) = true ∨
      ∀ x ∈ filterNotResU p r u, L - 1 - x ∈ filterNotResU p r u := by
  by_cases hsb : symBroken = true
  · left; simp [hsb]
  · have hmir_u : ∀ x ∈ u, L - 1 - x ∈ u := hsym.resolve_left hsb
    have hle' : r ≤ (L - 1 - r) % p := hle.resolve_left hsb
    by_cases hlt_mir : r + 1 ≤ (L - 1 - r) % p
    · left; simp [Nat.ble_eq.mpr hlt_mir]
    · right
      have hr_eq : r = (L - 1 - r) % p := by omega
      intro x hx
      rw [filterNotResU_eq_filter, List.mem_filter] at hx ⊢
      rcases hx with ⟨hxu, hne⟩
      rw [Bool.not_eq_true'] at hne ⊢
      refine ⟨hmir_u x hxu, ?_⟩
      have hxL := hu_lt x hxu
      have hmir_eq : (p * L + (L - 1) - r) % p = r := by
        have h1 : p * L + (L - 1) - r = p * L + (L - 1 - r) :=
          Nat.add_sub_assoc (by omega : r ≤ L - 1) (p * L)
        rw [h1, Nat.mul_add_mod_self_left, ← hr_eq]
      by_contra hbad
      have hmod_mir : (L - 1 - x) % p = r := Nat.beq_eq.mp (Bool.eq_true_of_not_eq_false hbad)
      have hx_mod : Nat.mod x p = r := by
        change x % p = r; rw [← hmir_eq]; exact (mir_mod_iff hL hp1 hr hxL).mp hmod_mir
      exact Bool.noConfusion (hne.symm.trans (Nat.beq_eq.mpr hx_mod))

/-- Invariant preservation for `List.range L` under `Nodup`, `< L`, and reflection symmetry. -/
theorem nodup_lt_sym_range (L : ℕ) :
    (List.range L).Nodup ∧ (∀ x ∈ List.range L, x < L) ∧
      ((false : Bool) = true ∨ ∀ x ∈ List.range L, L - 1 - x ∈ List.range L) := by
  refine ⟨List.nodup_range, fun _ hx ↦ List.mem_range.mp hx, Or.inr fun x hx ↦ ?_⟩
  rw [List.mem_range] at hx ⊢; omega

/-- Invariant preservation for `filterNotResU p r u` under `Nodup`, `< L`, and reflection. -/
theorem nodup_lt_sym_filterNotResU {L p r : ℕ} {u : List ℕ} {symBroken : Bool}
    (hL : 1 ≤ L) (hp1 : 1 ≤ p) (hpL : p < L) (hr : r < p)
    (hu : u.Nodup ∧ (∀ x ∈ u, x < L) ∧ (symBroken = true ∨ ∀ x ∈ u, L - 1 - x ∈ u))
    (hle : symBroken = true ∨ r ≤ (L - 1 - r) % p) :
    (filterNotResU p r u).Nodup ∧ (∀ x ∈ filterNotResU p r u, x < L) ∧
      ((symBroken || Nat.ble (r + 1) ((L - 1 - r) % p)) = true ∨
        ∀ x ∈ filterNotResU p r u, L - 1 - x ∈ filterNotResU p r u) := by
  refine ⟨by rw [filterNotResU_eq_filter]; exact hu.1.filter _, fun x hx ↦ ?_,
    symValid_filterNotResU hL hp1 hpL hr hu.2.1 hu.2.2 hle⟩
  rw [filterNotResU_eq_filter, List.mem_filter] at hx; exact hu.2.1 x hx.1

private lemma activeRes_props {L p : ℕ} {symBroken : Bool} {u : List ℕ} :
    ∀ (rem : ℕ), rem ≤ p → ∀ rn ∈ activeRes L p symBroken u rem,
      rn.1 < p ∧ (symBroken = true ∨ rn.1 ≤ (L - 1 - rn.1) % p) ∧
        rn.2 = (symBroken || Nat.ble (rn.1 + 1) ((L - 1 - rn.1) % p))
  | 0, _, _, hmem => by simp [activeRes] at hmem
  | rem + 1, hrem, rn, hmem => by
      simp only [activeRes] at hmem
      set r := p - 1 - rem
      set mir := (L - 1 - r) % p
      change rn ∈ match (symBroken || Nat.ble r mir) && Nat.ble 2 (countHits p r u) with
        | true => (r, symBroken || Nat.ble (r + 1) mir) :: activeRes L p symBroken u rem
        | false => activeRes L p symBroken u rem at hmem
      cases hcond : ((symBroken || Nat.ble r mir) && Nat.ble 2 (countHits p r u))
      · rw [hcond] at hmem
        exact activeRes_props rem (by omega) rn hmem
      · rw [hcond, List.mem_cons] at hmem
        rcases hmem with rfl | htail
        · simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hcond
          exact ⟨by omega, hcond.1, rfl⟩
        · exact activeRes_props rem (by omega) rn htail

private lemma checkZipChildren_iff {stepFn : (ℕ × Bool) → CoverCert → Bool} :
    ∀ (rns : List (ℕ × Bool)) (cs : List CoverCert),
      checkZipChildren stepFn rns cs = true →
      ∀ rn ∈ rns, ∃ ch ∈ cs, stepFn rn ch = true
  | [], [], _, _, hrn => absurd hrn List.not_mem_nil
  | [], _ :: _, h, _, _ => by simp [checkZipChildren] at h
  | _ :: _, [], h, _, _ => by simp [checkZipChildren] at h
  | rn₀ :: rns, c₀ :: cs, h, rn, hrn => by
      simp only [checkZipChildren, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hrn with rfl | hmem
      · exact ⟨c₀, List.mem_cons.mpr (Or.inl rfl), h.1⟩
      · obtain ⟨ch, hch, hok⟩ := checkZipChildren_iff rns cs h.2 rn hmem
        exact ⟨ch, List.mem_cons.mpr (Or.inr hch), hok⟩

/-- **Soundness of `Nat.verifyCert`**: whenever `verifyCert` returns `true` on valid inputs,
`OddCoverRefuted ps u kRem` holds. -/
theorem oddCoverRefuted_of_verifyCert :
    ∀ (fuel : ℕ) (cert : CoverCert) {L : ℕ} {ps : List (ℕ × Bool × ℕ × ℕ × ℕ)}
      {u : List ℕ} {kRem : ℕ} {symBroken : Bool} {parB : ℕ} {parXWS : List (ℕ × ℕ)},
      L ≤ 160 →
      (ps.Pairwise (fun a b ↦ a.1 < b.1) ∧
        ∀ sp ∈ ps, 3 ≤ sp.1 ∧ sp.1 < L ∧ sp = mkPrimeSpec L sp.1) →
      u.Nodup → (∀ x ∈ u, x < L) →
      (symBroken = true ∨ ∀ x ∈ u, L - 1 - x ∈ u) →
      (parB = 0 ∨ (parXWS.map Prod.fst = u ∧ ∀ xw ∈ parXWS, xw.2 ≤ parB)) →
      verifyCert fuel cert L ps u kRem symBroken parB parXWS = true →
      OddCoverRefuted ps u kRem
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [verifyCert] at h
  | _ + 1, .i, _, _, _, _, _, parB, _, hL, hv, hu_nd, hu_lt, _, hpar, h => by
      simp only [verifyCert, Bool.and_eq_true, Nat.ble_eq] at h
      rcases h with ⟨⟨hb1, hb31⟩, hchk⟩; rcases hpar with rfl | ⟨hxws_u, hxws_B⟩
      · omega
      · exact oddCoverRefuted_of_checkLeafPoly hL hb31 hv hu_nd hu_lt hxws_u hxws_B hchk
  | _ + 1, .c B, _, _, u, _, _, _, _, hL, hv, hu_nd, hu_lt, _, _, h => by
      simp only [verifyCert, Bool.and_eq_true, Nat.ble_eq] at h; rcases h with ⟨⟨hb1, hb31⟩, hchk⟩
      exact oddCoverRefuted_of_checkLeafPoly hL hb31 hv hu_nd hu_lt
        (constWeights_map_fst u) (constWeights_le hb1) hchk
  | _ + 1, .l B wStream, _, _, u, _, _, _, _, hL, hv, hu_nd, hu_lt, _, _, h => by
      simp only [verifyCert, Bool.and_eq_true, Nat.ble_eq] at h; rcases h with ⟨⟨_, hb31⟩, hchk⟩
      exact oddCoverRefuted_of_checkLeafPoly hL hb31 hv hu_nd hu_lt
        (decodeWeights_map_fst u B wStream) (decodeWeights_le u B wStream) hchk
  | fuel + 1, .b B wStream cs sk, L, ps, u, kRem, symBroken, _, _,
      hL, hv, hu_nd, hu_lt, hsym, _, h => by
      simp only [verifyCert] at h
      cases hk0 : Nat.beq kRem 0
      · rw [hk0] at h
        cases ps with
        | nil => simp at h
        | cons pHead psRest =>
            simp only [Bool.and_eq_true, Nat.ble_eq] at h; rcases h with ⟨_, hzip, hsk⟩
            have hk_pos : 1 ≤ kRem := by
              by_contra hnot; have hk_eq0 : kRem = 0 := by omega
              simp [hk_eq0] at hk0
            obtain ⟨hp3, hpL, _⟩ := hv.2 pHead (List.mem_cons.mpr (Or.inl rfl))
            have hv_rest := primeSpecsWf_cons_inv hv
            set xws := decodeWeights u B wStream
            have hxws_u : xws.map Prod.fst = u := decodeWeights_map_fst u B wStream
            have hxws_B : ∀ xw ∈ xws, xw.2 ≤ B := decodeWeights_le u B wStream
            refine oddCoverRefuted_of_branch hk_pos hpL (by omega) hu_nd hu_lt hsym ?_ ?_
            · intro rn hrn
              obtain ⟨ch, _, hch_ok⟩ :=
                checkZipChildren_iff (activeRes L pHead.1 symBroken u pHead.1) cs hzip rn hrn
              obtain ⟨hr_lt, hr_sym, hrn2⟩ := activeRes_props pHead.1 le_rfl rn hrn
              rw [hrn2] at hch_ok
              have hsub := nodup_lt_sym_filterNotResU (by omega) (by omega) hpL hr_lt
                ⟨hu_nd, hu_lt, hsym⟩ hr_sym
              have hxws_sub_u : (filterNotRes pHead.1 rn.1 xws).map Prod.fst =
                  filterNotResU pHead.1 rn.1 u := by rw [filterNotRes_map_fst, hxws_u]
              exact oddCoverRefuted_of_verifyCert fuel ch hL hv_rest hsub.1 hsub.2.1
                hsub.2.2 (Or.inr ⟨hxws_sub_u, filterNotRes_le hxws_B⟩) hch_ok
            · exact oddCoverRefuted_of_verifyCert fuel sk hL hv_rest hu_nd hu_lt hsym
                (Or.inr ⟨hxws_u, hxws_B⟩) hsk
      · rw [hk0] at h; simp at h

/-- **Bridge from `OddCoverRefuted` to `Nat.jacobsthal`**: if `OddCoverRefuted` holds on
`List.range L` and `primeSpecsFrom L 0` (for `L ≤ 160`), then every odd integer `m ≥ 1`
with `ω m = k` satisfies `jacobsthal m ≤ L`. -/
theorem jacobsthal_odd_le_of_oddCoverRefuted {L k m : ℕ} (hL : L ≤ 160)
    (href : OddCoverRefuted (primeSpecsFrom L 0) (List.range L) k)
    (hm : 1 ≤ m) (hodd : ¬ 2 ∣ m) (hω : ω m = k) :
    jacobsthal m ≤ L := by
  by_contra! hlt
  have hnot_le : ¬ jacobsthal m ≤ L := hlt.not_ge
  rw [jacobsthal_le_iff_forall_nat hm] at hnot_le; push Not at hnot_le
  obtain ⟨a, ha⟩ := hnot_le
  set S := m.primeFactors
  have hS_card : S.card ≤ k := by
    rw [← ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, hω]
  let c : ℕ → ℕ := fun q ↦ (q - a % q) % q
  refine href ⟨S, c, hS_card, fun q hq ↦ ?_, fun x hx ↦ ?_, fun q hqS hnot_ps ↦ ?_⟩
  · have hqp := Nat.prime_of_mem_primeFactors hq
    exact ⟨hqp, fun h2 ↦ hodd (h2 ▸ Nat.dvd_of_mem_primeFactors hq), Nat.mod_lt _ hqp.pos⟩
  · rw [List.mem_range] at hx
    have hncop : ¬ Nat.Coprime (a + x) m := ha x hx
    have hex_p : ∃ q ∈ S, q ∣ a + x := by
      by_contra! hall
      set g := Nat.gcd (a + x) m
      have hg0 : g ≠ 0 := fun h0 ↦ by have := Nat.eq_zero_of_gcd_eq_zero_right h0; omega
      have hmin_p : g.minFac.Prime := Nat.minFac_prime hncop
      have hmin_g : g.minFac ∣ g := Nat.minFac_dvd g
      exact hall g.minFac
        (Nat.mem_primeFactors.mpr ⟨hmin_p, hmin_g.trans (Nat.gcd_dvd_right _ _), by omega⟩)
        (hmin_g.trans (Nat.gcd_dvd_left _ _))
    obtain ⟨q, hqS, hdvd⟩ := hex_p
    have hqp := Nat.prime_of_mem_primeFactors hqS
    refine ⟨q, hqS, ?_⟩
    dsimp only [c]
    have hmod0 : (a + x) % q = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have ha_lt : a % q < q := Nat.mod_lt a hqp.pos
    have hcong : x + a % q ≡ (q - a % q) % q + a % q [MOD q] := by
      have hrhs : (q - a % q) % q + a % q ≡ 0 [MOD q] := by
        rcases Nat.eq_zero_or_pos (a % q) with h0 | hpos
        · simp [h0, Nat.ModEq]
        · rw [Nat.mod_eq_of_lt (by omega : q - a % q < q),
            show q - a % q + a % q = q by omega]
          simp [Nat.ModEq]
      have hlhs : x + a % q ≡ 0 [MOD q] := by
        calc
          x + a % q ≡ x + a [MOD q] := (Nat.mod_modEq a q).add_left x
          _ = a + x := add_comm _ _
          _ ≡ 0 [MOD q] := by rw [Nat.ModEq, hmod0, Nat.zero_mod]
      exact hlhs.trans hrhs.symm
    have hxc := Nat.ModEq.add_right_cancel' (a % q) hcong
    rw [Nat.ModEq] at hxc
    rw [hxc, Nat.mod_eq_of_lt (Nat.mod_lt _ hqp.pos)]
  · have hqp := Nat.prime_of_mem_primeFactors hqS
    have hq2 : q ≠ 2 := fun h2 ↦ hodd (h2 ▸ Nat.dvd_of_mem_primeFactors hqS)
    have hq_ge_L : L ≤ q := by
      by_contra! hqL; apply hnot_ps
      simp only [primeSpecsFrom, List.drop_zero, List.map_map]; rw [List.mem_map]
      have hmem36 : q ∈ oddPrimes36 :=
        (odd_prime_lt_160_iff (lt_of_lt_of_le hqL hL)).mp ⟨hqp, hq2⟩
      exact ⟨q, List.mem_filter.mpr ⟨hmem36, Nat.ble_eq.mpr hqL⟩, mkPrimeSpec_fst L q⟩
    have hsub : ((List.range L).filter (fun x ↦ x % q = c q)).toFinset ⊆ {c q} := fun x hx ↦ by
      rw [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq] at hx
      rw [Finset.mem_singleton, ← hx.2]
      exact (Nat.mod_eq_of_lt (lt_of_lt_of_le hx.1 hq_ge_L)).symm
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    exact (Finset.card_le_card hsub).trans (by simp)

/-- Direct top-level root certificate wrapper: if `verifyCert` returns `true` on `List.range L`
and `primeSpecsFrom L 0`, then `OddCoverRefuted (primeSpecsFrom L 0) (List.range L) k` holds. -/
theorem oddCoverRefuted_root_of_verifyCert {fuel L k : ℕ} {cert : CoverCert}
    {ps : List (ℕ × Bool × ℕ × ℕ × ℕ)} (hL : L ≤ 160) (hps : ps = primeSpecsFrom L 0)
    (hver : verifyCert fuel cert L ps (List.range L) k false 0 [] = true) :
    OddCoverRefuted (primeSpecsFrom L 0) (List.range L) k := by
  subst hps
  have hu := nodup_lt_sym_range L
  exact oddCoverRefuted_of_verifyCert fuel cert hL (primeSpecsWf_primeSpecsFrom L 0)
    hu.1 hu.2.1 hu.2.2 (Or.inl rfl) hver

/-- General subtree certificate wrapper used by root-split subtrees. -/
theorem oddCoverRefuted_sub_of_verifyCert {fuel L idx k : ℕ} {cert : CoverCert}
    {ps : List (ℕ × Bool × ℕ × ℕ × ℕ)} {u : List ℕ} {symBroken : Bool}
    (hL : L ≤ 160) (hps : ps = primeSpecsFrom L idx)
    (hu : u.Nodup ∧ (∀ x ∈ u, x < L) ∧ (symBroken = true ∨ ∀ x ∈ u, L - 1 - x ∈ u))
    (hver : verifyCert fuel cert L ps u k symBroken 0 [] = true) :
    OddCoverRefuted (primeSpecsFrom L idx) u k := by
  subst hps
  exact oddCoverRefuted_of_verifyCert fuel cert hL (primeSpecsWf_primeSpecsFrom L idx)
    hu.1 hu.2.1 hu.2.2 (Or.inl rfl) hver

end Nat
