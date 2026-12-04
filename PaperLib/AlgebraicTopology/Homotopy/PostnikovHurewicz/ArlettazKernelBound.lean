/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Basic
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PowerMapHurewicz
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.WhiteheadPowerWeight

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import PaperLib.AlgebraicTopology.Sphere.HopfHomotopy
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
import TauCeti.AlgebraicTopology.Singular.Sphere

/-!
# Quantitative Arlettaz–Cartan–Serre Hurewicz Kernel Bounds for H-Spaces

This module develops quantitative Arlettaz–Cartan–Serre bounds on the kernel of the integral
Hurewicz homomorphism `h_{m+2} : π_{m+2}(X, x₀) → H_{m+2}(X; ℤ)` for simply-connected
homotopy-commutative H-spaces under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), reusing `eigenweightDiscriminant`, `weightPoly`, `HasWeightRange`, and
`whiteheadStepKerEnd` from the upstream H-space power-map and Whitehead-tower modules.

## Main definitions

* `mersenneProd`: the Mersenne product `∏_{1 ≤ j ≤ n} (2^j - 1)`.
* `smoothPart`, `roughPart`: the `N`-smooth and `N`-rough prime-power parts of `m : ℕ`.

## Main results

* `eigenweightDiscriminant_two_natAbs`, `eval_weightPoly_two_natAbs`,
  `two_pow_mul_mersenneProd_le`: exact Mersenne-product factorization and `2^((n+1)^2)` bound.
* `smoothPart_mul_roughPart`, `smoothPart_eq_of_split`, `smoothPart_dvd_factorial_pow`,
  `smoothPart_mersenne_pow_dvd_factorial_pow`: smooth/rough uniqueness and factorial-power bounds.
* `twoBase_discriminant_gcd_smooth_of_le_ten`: exact two-base (`k = 2, 3`) smoothness through
  degree `10`.
* `smoothPart_annihilates_of_coprime_largePrimes`, `gcd_annihilates_of_two_annihilators`,
  `largePrime_coprime_of_smooth_annihilator`: abstract abelian-group smooth-annihilator engine.
* `kerHurewicz_annihilated_of_stepWeightRange`, `arlettaz_sharp_hurewicz_ker_bound`,
  `arlettaz_hurewicz_ker_smooth_annihilator`, `arlettaz_twoBase_ker_annihilator`,
  `arlettaz_twoBase_largePrime_injective_of_le_ten`: sharp `[2, d + 1]`, degree `m + 2`, and
  two-base Hurewicz kernel bounds and large-prime injectivity.
* `finite_and_card_le_of_gen_and_annihilator`, `finite_ker_hurewicz_of_fg_and_steps`,
  `ker_hurewicz_two_eq_bot_of_simplyConnected`: generator-exponent cardinality/finiteness bounds
  and degree-2 zero-kernel triviality.
* `sharpness_sphereTwo_hurewicz_ker_infinite`, `sharpness_twoBase_fails_at_weightSeven_prime73`:
  topological (`S²`) and arithmetic (`i = 7, r = 73`) sharpness counterexamples.

## References

* D. Arlettaz, *The Hurewicz homomorphism in homotopy theory*, J. Pure Appl. Algebra **79** (1992),
  115–122, `doi:10.1016/0022-4049(92)90076-R`, `Zbl 0760.55008`.
* D. Arlettaz, *The Hurewicz homomorphism in algebraic K-theory*, K-Theory **6** (1992), 347–361,
  `doi:10.1007/BF00961462`, `Zbl 0782.19001`.
* J.-P. Serre, *Groupes d'homotopie et classes de groupes abéliens*, Ann. of Math. (2) **58**
  (1953), 258–294, `doi:10.2307/1969789`.
* J. W. Milnor and J. C. Moore, *On the structure of Hopf algebras*, Ann. of Math. (2) **81**
  (1965), 211–264, `doi:10.2307/1970615`.
* G. W. Whitehead, *Elements of Homotopy Theory*, Springer, 1978, `doi:10.1007/978-1-4612-6318-0`,
  `MR516508`.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Sections 4.2–4.3,
  `ISBN 0-521-79540-0`.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Finset Polynomial TauCeti
  PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PowerMapHurewicz
  PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.WhiteheadPowerWeight
open HomotopyGroup (hurewiczIntHom)
open scoped BigOperators Topology Topology.Homotopy

namespace PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.ArlettazKernelBound

/-! ### 1. Mersenne-Product Factorization, Smooth/Rough Decomposition, and Two-Base Smoothness -/

private theorem exists_mem_dvd_prod {ι : Type*} {s : Finset ι} {f : ι → ℕ} {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  exact Finset.induction_on (motive := fun s ↦ p ∣ ∏ i ∈ s, f i → ∃ i ∈ s, p ∣ f i) s
    (fun h ↦ absurd (Finset.prod_empty (f := f) ▸ h) hp.not_dvd_one)
    (fun a s ha ih h ↦ (hp.dvd_mul.mp (Finset.prod_insert (f := f) ha ▸ h)).elim
      (fun h1 ↦ ⟨a, Finset.mem_insert_self a s, h1⟩)
      fun h2 ↦ (ih h2).imp fun _ ⟨hi, hpi⟩ ↦ ⟨Finset.mem_insert_of_mem hi, hpi⟩) hdvd

/-- The Mersenne product `∏_{1 ≤ j ≤ n} (2^j - 1)`. -/
@[expose] def mersenneProd (n : ℕ) : ℕ := ∏ j ∈ Icc 1 n, (2 ^ j - 1)

/-- Base value `mersenneProd 0 = 1`. -/
@[simp] theorem mersenneProd_zero : mersenneProd 0 = 1 := by simp [mersenneProd]

/-- Strict positivity of `mersenneProd n` for every `n : ℕ`. -/
theorem mersenneProd_pos (n : ℕ) : 0 < mersenneProd n := Finset.prod_pos fun j hj ↦
  Nat.sub_pos_of_lt ((by norm_num : 1 < 2).trans_le
    ((pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by norm_num) (mem_Icc.mp hj).1)))

/-- Recurrence `mersenneProd (n + 1) = mersenneProd n * (2 ^ (n + 1) - 1)`. -/
theorem mersenneProd_succ (n : ℕ) : mersenneProd (n + 1) = mersenneProd n * (2 ^ (n + 1) - 1) :=
  Finset.prod_Icc_succ_top (Nat.le_add_left 1 n) fun j ↦ 2 ^ j - 1

private theorem eigenweightDiscriminant_eq (k : ℤ) (n : ℕ) :
    eigenweightDiscriminant k n = ∏ w ∈ Icc 2 (n + 1), (k - k ^ w) := by
  rw [← eval_higherWeightPoly]
  exact (Polynomial.eval_prod (Icc 2 (n + 1)) (fun w ↦ Polynomial.X - Polynomial.C (k ^ w)) k).trans
    (by simp)

/-- Exact factorization `|eigenweightDiscriminant 2 n| = 2 ^ n * mersenneProd n`. -/
theorem eigenweightDiscriminant_two_natAbs (n : ℕ) :
    (eigenweightDiscriminant 2 n).natAbs = 2 ^ n * mersenneProd n :=
  Nat.rec (by simp [eigenweightDiscriminant_eq, mersenneProd]) (fun n ih ↦ by
    have hfac : ((2 : ℤ) - (2 : ℤ) ^ (n + 2)).natAbs = 2 * (2 ^ (n + 1) - 1) := by
      rw [show (2 : ℤ) - (2 : ℤ) ^ (n + 2) = -((2 * (2 ^ (n + 1) - 1) : ℕ) : ℤ) by
        rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
        push_cast
        ring, Int.natAbs_neg, Int.natAbs_natCast]
    rw [eigenweightDiscriminant_eq, Finset.prod_Icc_succ_top (by omega),
      ← eigenweightDiscriminant_eq, Int.natAbs_mul, ih, hfac, mersenneProd_succ, pow_succ]
    ring) n

/-- `|(weightPoly 2 2 (m + 2)).eval 2| = 2 ^ (m + 1) * mersenneProd (m + 1)`. -/
theorem eval_weightPoly_two_natAbs (m : ℕ) :
    ((weightPoly 2 2 (m + 2)).eval 2).natAbs = 2 ^ (m + 1) * mersenneProd (m + 1) := by
  rw [weightPoly_two_succ, eval_higherWeightPoly, eigenweightDiscriminant_two_natAbs]

/-- Explicit exponential upper bound `2 ^ n * mersenneProd n ≤ 2 ^ ((n + 1) ^ 2)`. -/
theorem two_pow_mul_mersenneProd_le (n : ℕ) : 2 ^ n * mersenneProd n ≤ 2 ^ ((n + 1) ^ 2) :=
  Nat.rec (by simp [mersenneProd]) (fun n ih ↦ by
    rw [mersenneProd_succ, pow_succ]
    exact (by ring : 2 ^ n * 2 * (mersenneProd n * (2 ^ (n + 1) - 1)) =
      (2 ^ n * mersenneProd n) * (2 * (2 ^ (n + 1) - 1))).trans_le
      (((Nat.mul_le_mul ih (Nat.mul_le_mul_left 2 (Nat.sub_le _ 1))).trans_eq
        (by rw [← pow_succ', ← pow_add])).trans
        (Nat.pow_le_pow_right (by norm_num) (by nlinarith)))) n

/-- The `N`-smooth part of `m : ℕ`, retaining all prime factors `p ≤ N` with full multiplicity. -/
@[expose] def smoothPart (N m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (· ≤ N), p ^ m.factorization p

/-- The `N`-rough part of `m : ℕ`, retaining all prime factors `p > N` with full multiplicity. -/
@[expose] def roughPart (N m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (N < ·), p ^ m.factorization p

/-- Base value `smoothPart N 0 = 1`. -/
@[simp] theorem smoothPart_zero (N : ℕ) : smoothPart N 0 = 1 := by simp [smoothPart]

/-- Base value `smoothPart N 1 = 1`. -/
@[simp] theorem smoothPart_one (N : ℕ) : smoothPart N 1 = 1 := by simp [smoothPart]

/-- Base value `roughPart N 0 = 1`. -/
@[simp] theorem roughPart_zero (N : ℕ) : roughPart N 0 = 1 := by simp [roughPart]

/-- Base value `roughPart N 1 = 1`. -/
@[simp] theorem roughPart_one (N : ℕ) : roughPart N 1 = 1 := by simp [roughPart]

/-- Smooth-rough factorization `smoothPart N m * roughPart N m = m` for `m ≠ 0`. -/
theorem smoothPart_mul_roughPart {N m : ℕ} (hm : m ≠ 0) : smoothPart N m * roughPart N m = m := by
  have hfilt : m.primeFactors.filter (N < ·) = m.primeFactors.filter (fun p ↦ ¬ p ≤ N) :=
    Finset.filter_congr fun _ _ ↦ not_le.symm
  rw [smoothPart, roughPart, hfilt, Finset.prod_filter_mul_prod_filter_not,
    ← Nat.support_factorization m]
  exact Nat.prod_factorization_pow_eq_self hm

/-- Positivity of `smoothPart N m`. -/
theorem smoothPart_pos (N m : ℕ) : 0 < smoothPart N m := Finset.prod_pos fun _ hp ↦
  pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _

/-- Positivity of `roughPart N m`. -/
theorem roughPart_pos (N m : ℕ) : 0 < roughPart N m := Finset.prod_pos fun _ hp ↦
  pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _

/-- Divisibility `smoothPart N m ∣ m` for every `m ≠ 0`. -/
theorem smoothPart_dvd {N m : ℕ} (hm : m ≠ 0) : smoothPart N m ∣ m :=
  ⟨roughPart N m, (smoothPart_mul_roughPart hm).symm⟩

/-- Every prime dividing `smoothPart N m` satisfies `p ≤ N`. -/
theorem prime_le_of_dvd_smoothPart {N m p : ℕ} (hp : p.Prime) (hdvd : p ∣ smoothPart N m) :
    p ≤ N :=
  let ⟨_, hq, hdiv⟩ := exists_mem_dvd_prod hp hdvd
  let ⟨hm, hle⟩ := mem_filter.mp hq
  ((Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hm)).mp
    (hp.dvd_of_dvd_pow hdiv)) ▸ hle

/-- Every prime dividing `roughPart N m` satisfies `N < p`. -/
theorem lt_of_dvd_roughPart {N m p : ℕ} (hp : p.Prime) (hdvd : p ∣ roughPart N m) : N < p :=
  let ⟨_, hq, hdiv⟩ := exists_mem_dvd_prod hp hdvd
  let ⟨hm, hgt⟩ := mem_filter.mp hq
  ((Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hm)).mp
    (hp.dvd_of_dvd_pow hdiv)) ▸ hgt

/-- Uniqueness of the smooth-rough split: if `m = s * r` with `s` `N`-smooth and `r` `N`-rough,
then `smoothPart N m = s`. -/
theorem smoothPart_eq_of_split {N m s r : ℕ} (hm : m = s * r) (hs : 0 < s) (hr : 0 < r)
    (hsm : ∀ p : ℕ, p.Prime → p ∣ s → p ≤ N) (hro : ∀ p : ℕ, p.Prime → p ∣ r → N < p) :
    smoothPart N m = s :=
  have hm0 : m ≠ 0 := hm ▸ (Nat.mul_pos hs hr).ne'
  Nat.dvd_antisymm ((Nat.coprime_of_dvd fun p hp hd1 hd2 ↦
      not_lt_of_ge (prime_le_of_dvd_smoothPart hp hd1) (hro p hp hd2)).dvd_of_dvd_mul_right
        (hm ▸ smoothPart_dvd hm0))
    ((Nat.coprime_of_dvd fun p hp hd1 hd2 ↦
      not_lt_of_ge (hsm p hp hd1) (lt_of_dvd_roughPart hp hd2)).dvd_of_dvd_mul_right
        ⟨r, (smoothPart_mul_roughPart (N := N) hm0).trans hm⟩)

/-- If every prime dividing `S > 0` also divides `M ≠ 0`, then `S ∣ M ^ Nat.log 2 S`. -/
theorem smooth_dvd_pow_of_prime_dvd {S M : ℕ} (hS : 0 < S) (hM : M ≠ 0)
    (hd : ∀ p : ℕ, p.Prime → p ∣ S → p ∣ M) : S ∣ M ^ Nat.log 2 S :=
  (Nat.factorization_le_iff_dvd hS.ne' (pow_ne_zero _ hM)).mp fun p ↦
    if hp : p.Prime then if hpd : p ∣ S then by
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        exact (Nat.le_log_of_pow_le (by norm_num : 1 < 2)
          ((Nat.pow_le_pow_left hp.two_le _).trans (Nat.ordProj_le p hS.ne'))).trans
          ((mul_one _).symm.trans_le (Nat.mul_le_mul_left _
            (Nat.Prime.factorization_pos_of_dvd hp hM (hd p hp hpd))))
      else by simp [Nat.factorization_eq_zero_of_not_dvd hpd]
    else by simp [Nat.factorization_eq_zero_of_not_prime S hp]

/-- Every `N`-smooth positive integer `S` divides `N! ^ Nat.log 2 S`. -/
theorem smooth_dvd_factorial_pow {N S : ℕ} (hS : 0 < S)
    (hSmooth : ∀ p : ℕ, p.Prime → p ∣ S → p ≤ N) : S ∣ N.factorial ^ Nat.log 2 S :=
  smooth_dvd_pow_of_prime_dvd hS (Nat.factorial_ne_zero N) fun p hp hpd ↦
    hp.dvd_factorial.mpr (hSmooth p hp hpd)

/-- `smoothPart N m` divides `N! ^ Nat.log 2 m` for every `m ≠ 0`. -/
theorem smoothPart_dvd_factorial_pow {N m : ℕ} (hm : m ≠ 0) :
    smoothPart N m ∣ N.factorial ^ Nat.log 2 m :=
  (smooth_dvd_factorial_pow (smoothPart_pos N m) fun _ hp hd ↦ prime_le_of_dvd_smoothPart hp hd
    ).trans (pow_dvd_pow N.factorial
      (Nat.log_mono_right (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (smoothPart_dvd hm))))

/-- `smoothPart N ((2 ^ n * mersenneProd n) ^ e)` divides `N! ^ (e * (n + 1) ^ 2)`. -/
theorem smoothPart_mersenne_pow_dvd_factorial_pow (N n e : ℕ) :
    smoothPart N ((2 ^ n * mersenneProd n) ^ e) ∣ N.factorial ^ (e * (n + 1) ^ 2) :=
  (smoothPart_dvd_factorial_pow (pow_pos (Nat.mul_pos (pow_pos (by norm_num) n)
    (mersenneProd_pos n)) e).ne').trans (pow_dvd_pow N.factorial ((Nat.log_mono_right
      ((Nat.pow_le_pow_left (two_pow_mul_mersenneProd_le n) e).trans_eq
        (by rw [← pow_mul, mul_comm]))).trans_eq (Nat.log_pow (by norm_num) _)))

private theorem prime_dvd_two_three_le {n j w p : ℕ} (hn : n ≤ 10) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (hw1 : 1 ≤ w) (hwn : w ≤ n) (hp : p.Prime) (hp2 : p ∣ 2 ^ j - 1) (hp3 : p ∣ 3 ^ w - 1) :
    p ≤ n + 1 := by
  have hd : p ∣ 3 * 3 * 5 * 7 * 11 * 17 * 31 * 73 * 127 := hp2.trans (by
    have : j ≤ 10 := by omega
    interval_cases j
    all_goals norm_num)
  have hq := fun q (hq : Nat.Prime q) ↦ Nat.prime_dvd_prime_iff_eq hp hq
  simp only [hp.dvd_mul, hq 3 (by norm_num), hq 5 (by norm_num), hq 7 (by norm_num),
    hq 11 (by norm_num), hq 17 (by norm_num), hq 31 (by norm_num), hq 73 (by norm_num),
    hq 127 (by norm_num)] at hd
  by_contra hgt
  have : w ≤ 10 := by omega
  rcases (by tauto : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 17 ∨ p = 31 ∨ p = 73 ∨ p = 127) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have : j = 1 := by omega
    subst this
    norm_num at hp2
  · have : j ≤ 3 := by omega
    interval_cases j
    all_goals norm_num at hp2
  · have : w ≤ 5 := by omega
    interval_cases w
    all_goals norm_num at hp3
  · have : j ≤ 9 := by omega
    interval_cases j
    all_goals norm_num at hp2
  all_goals interval_cases w
  all_goals norm_num at hp3

/-- **Two-Base (`k = 2, 3`) Exact Smoothness for Degrees `n ≤ 10`.** Every prime dividing
`gcd(|eigenweightDiscriminant 2 n| ^ e₂, |eigenweightDiscriminant 3 n| ^ e₃)` satisfies
`p ≤ n + 1`. -/
theorem twoBase_discriminant_gcd_smooth_of_le_ten {n : ℕ} (hn : n ≤ 10) (e₂ e₃ : ℕ) {p : ℕ}
    (hp : p.Prime)
    (hdvd : p ∣ Nat.gcd ((eigenweightDiscriminant 2 n).natAbs ^ e₂)
      ((eigenweightDiscriminant 3 n).natAbs ^ e₃)) :
    p ≤ n + 1 := by
  by_cases hn0 : n = 0
  · subst hn0
    have h1 : p ∣ 1 := by
      simpa [eigenweightDiscriminant_eq] using
        hp.dvd_of_dvd_pow (hdvd.trans (Nat.gcd_dvd_left _ _))
    exact absurd h1 hp.not_dvd_one
  rcases hp.dvd_mul.mp (eigenweightDiscriminant_two_natAbs n ▸
      hp.dvd_of_dvd_pow (hdvd.trans (Nat.gcd_dvd_left _ _))) with h2p | hmp
  · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2p)
    omega
  · obtain ⟨j, hj, hpj⟩ := exists_mem_dvd_prod hp hmp
    have hjI := mem_Icc.mp hj
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have hj1 : j = 1 := by omega
      subst hj1
      exact hp.not_dvd_one (by simpa using hpj)
    obtain ⟨w, hw, hpw⟩ := exists_mem_dvd_prod hp (by
      simpa [eigenweightDiscriminant_eq, Int.natAbs_prod] using
        hp.dvd_of_dvd_pow (hdvd.trans (Nat.gcd_dvd_right _ _)))
    have hwI := mem_Icc.mp hw
    have h3w : ((3 : ℤ) - (3 : ℤ) ^ w).natAbs = 3 * (3 ^ (w - 1) - 1) := by
      rw [show (3 : ℤ) - (3 : ℤ) ^ w = -((3 * (3 ^ (w - 1) - 1) : ℕ) : ℤ) by
        rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num)),
          show w = (w - 1) + 1 by omega]
        push_cast
        ring, Int.natAbs_neg, Int.natAbs_natCast]
    rcases hp.dvd_mul.mp (h3w ▸ hpw) with hp3 | h3m
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3
      omega
    · exact prime_dvd_two_three_le hn hjI.1 hjI.2 (by omega) (by omega) hp hpj h3m

/-! ### 2. Abstract Smooth-Annihilator Engine and Arlettaz–Cartan–Serre Hurewicz Kernel Bounds -/

private theorem natAbs_pow_smul_eq_zero {A : Type*} [AddCommGroup A] {z : ℤ} {e : ℕ} {x : A}
    (hz : (z ^ e) • x = 0) : (z.natAbs ^ e) • x = 0 :=
  (natCast_zsmul x _).symm.trans <| (Int.natAbs_eq z).elim (fun h ↦ by rw [Nat.cast_pow, ← h, hz])
    fun h ↦ by
      rw [Nat.cast_pow, show (z.natAbs : ℤ) = -z by omega, neg_pow, mul_smul, hz, smul_zero]

/-- **Abstract Smooth-Part Annihilator Theorem.** If `M > 0` annihilates `K` and every prime
`r > N` admits an annihilator coprime to `r`, then `smoothPart N M` annihilates `K`. -/
theorem smoothPart_annihilates_of_coprime_largePrimes {K : Type*} [AddCommGroup K] {N M : ℕ}
    (hM : 0 < M) (hKill : ∀ x : K, M • x = 0)
    (hLarge : ∀ r : ℕ, r.Prime → N < r → ∃ D : ℤ, IsCoprime D (r : ℤ) ∧ ∀ x : K, D • x = 0) :
    ∀ x : K, smoothPart N M • x = 0 := fun x ↦ by
  have hord := addOrderOf_dvd_of_nsmul_eq_zero
    ((smoothPart_mul_roughPart (N := N) hM.ne').symm ▸ hKill x)
  refine addOrderOf_dvd_iff_nsmul_eq_zero.mp ((Nat.coprime_of_dvd fun r hr hrd hrL ↦ ?_
    ).dvd_of_dvd_mul_right hord)
  obtain ⟨D, hDcop, hDkill⟩ := hLarge r hr (lt_of_dvd_roughPart hr hrL)
  have hDabs : D.natAbs • x = 0 := by
    simpa using natAbs_pow_smul_eq_zero (e := 1) (by simpa using hDkill x)
  exact (Nat.prime_iff_prime_int.mp hr).not_isUnit (hDcop.isUnit_of_dvd'
    (Int.natCast_dvd.mpr (hrd.trans (addOrderOf_dvd_of_nsmul_eq_zero hDabs))) (dvd_refl _))

/-- **Two-Annihilator GCD Lemma.** If `M₁` and `M₂` annihilate `K`, so does `Nat.gcd M₁ M₂`. -/
theorem gcd_annihilates_of_two_annihilators {K : Type*} [AddCommGroup K] {M₁ M₂ : ℕ}
    (h₁ : ∀ x : K, M₁ • x = 0) (h₂ : ∀ x : K, M₂ • x = 0) :
    ∀ x : K, Nat.gcd M₁ M₂ • x = 0 := fun x ↦ addOrderOf_dvd_iff_nsmul_eq_zero.mp (Nat.dvd_gcd
      (addOrderOf_dvd_of_nsmul_eq_zero (h₁ x)) (addOrderOf_dvd_of_nsmul_eq_zero (h₂ x)))

-- Kept `private` because `WhiteheadPowerWeight.whiteheadTowerProjFromOne` and `powerMapCover`
-- lack `@[expose]` across strict `module` boundaries.
private def towerProjFromOne : (m : ℕ) → (X : TopCat.{0}) → [T2Space X] → (x : X) →
    nConnectedCover (m + 1) X x ⟶ nConnectedCover 1 X x
  | 0, X, _, x => 𝟙 (nConnectedCover 1 X x)
  | m + 1, X, _, x => whiteheadStepProj (m + 1) X x ≫ towerProjFromOne m X x

private theorem towerProjFromOne_comp_proj : (m : ℕ) → (X : TopCat.{0}) → [T2Space X] → (x : X) →
    towerProjFromOne m X x ≫ nConnectedCoverProj 1 X x = nConnectedCoverProj (m + 1) X x
  | 0, _, _, _ => Category.id_comp _
  | m + 1, X, _, x => (Category.assoc _ _ _).trans <|
      (congrArg (whiteheadStepProj (m + 1) X x ≫ ·) (towerProjFromOne_comp_proj m X x)).trans
        (whiteheadStepProj_comp_nConnectedCoverProj (m + 1) X x)

private theorem singularHomologyIntMap_towerProjFromOne_comp : (m d : ℕ) → {X : TopCat.{0}} →
    [T2Space X] → [PathConnectedSpace X] → (H : HomotopyCommHSpace X) → (k : ℕ) →
    (singularHomologyIntMap d (towerProjFromOne m X H.basepoint)).comp
        (singularHomologyIntMap d
          (nConnectedCoverMap (m + 1) (H.powerMap k) (H.powerMap_basepoint k))) =
      (singularHomologyIntMap d
          (nConnectedCoverMap 1 (H.powerMap k) (H.powerMap_basepoint k))).comp
        (singularHomologyIntMap d (towerProjFromOne m X H.basepoint))
  | 0, _, _, _, _, _, _ => by
    rw [towerProjFromOne, singularHomologyIntMap_id, LinearMap.id_comp, LinearMap.comp_id]
  | m + 1, d, _, _, _, H, k => by
    rw [towerProjFromOne, singularHomologyIntMap_comp, LinearMap.comp_assoc,
      singularHomologyIntMap_whiteheadStepProj_comp_nConnectedCoverMap (m + 1) d
        (H.powerMap k) (H.powerMap_basepoint k),
      ← LinearMap.comp_assoc, singularHomologyIntMap_towerProjFromOne_comp m d H k,
      LinearMap.comp_assoc]

private theorem singularHomologyIntMap_nConnectedCoverMap_bottom {X : TopCat.{0}} [T2Space X]
    [PathConnectedSpace X] (H : HomotopyCommHSpace X) (m k : ℕ) :
    singularHomologyIntMap (m + 2)
        (nConnectedCoverMap (m + 1) (H.powerMap k) (H.powerMap_basepoint k)) =
      (k : ℤ) • (LinearMap.id : Module.End ℤ
        (singularHomologyInt (m + 2) (nConnectedCover (m + 1) X H.basepoint))) := by
  let φ := nConnectedCoverMap (m + 1) (H.powerMap k) (H.powerMap_basepoint k)
  let eH := HomotopyGroup.hurewiczAddEquiv (X := nConnectedCover (m + 1) X H.basepoint)
    (x := nConnectedCoverBasepoint (m + 1) X H.basepoint) (n := m) fun _ _ ↦
      subsingleton_homotopyGroup_nConnectedCover_of_pathConnectedSpace (m + 1) X H.basepoint
        _ (by omega)
  ext y
  obtain ⟨a, rfl⟩ := eH.surjective y
  induction a using Additive.rec with | ofMul a =>
    change singularHomologyIntMap (m + 2) φ (eH (Additive.ofMul a)) =
      (k : ℤ) • (eH (Additive.ofMul a))
    rw [HomotopyGroup.hurewiczAddEquiv_apply_eq_hurewiczIntHom]
    have hnat : singularHomologyIntMap (m + 2) φ (hurewiczIntHom _ _ (m + 1) (Additive.ofMul a)) =
        hurewiczIntHom _ _ (m + 1) (Additive.ofMul
          (HomotopyGroup.map φ.hom (nConnectedCoverMap_basepoint _ _ _) a)) :=
      (HomotopyGroup.hurewiczIntHom_map φ.hom (nConnectedCoverMap_basepoint _ _ _) (n := m + 1)
        a).symm
    have hpi : HomotopyGroup.map φ.hom (nConnectedCoverMap_basepoint _ _ _) a = a ^ k :=
      (nConnectedCoverHomotopyGroupMulEquiv (m + 1) X H.basepoint (m + 2) (by omega)).injective (by
        rw [map_pow, nConnectedCoverHomotopyGroupMulEquiv_apply,
          nConnectedCoverHomotopyGroupMulEquiv_apply, ← H.homotopyGroupMap_powerMap k,
          HomotopyGroup.map_comp_apply, HomotopyGroup.map_comp_apply]
        exact HomotopyGroup.map_congr
          (congrArg TopCat.Hom.hom (nConnectedCoverMap_comp_proj _ _ _)) _ _ a)
    rw [hnat, hpi, show Additive.ofMul (a ^ k) = (k : ℤ) • Additive.ofMul a from
      (natCast_zsmul _ k).symm, map_zsmul]

/-- Whitehead-step weight-range annihilation on steps `1 ≤ j ≤ m` at base `k` implies that
`|eigenweightDiscriminant k d| ^ e` annihilates `ker(hurewiczIntHom X H.basepoint (m + 1))`
for some `e`. -/
theorem kerHurewicz_annihilated_of_stepWeightRange {X : TopCat.{0}} [T2Space X]
    [PathConnectedSpace X] (H : HomotopyCommHSpace X) (hπ₁ : Subsingleton (π_ 1 X H.basepoint))
    (m d k : ℕ) (hsteps : ∀ j, 1 ≤ j → j ≤ m →
      HasWeightRange (whiteheadStepKerEnd H m j k) (k : ℤ) 2 (d + 1)) :
    ∃ e : ℕ, ∀ x ∈ (hurewiczIntHom X H.basepoint (m + 1)).ker,
      ((eigenweightDiscriminant (k : ℤ) d).natAbs ^ e) • x = 0 := by
  let w r := singularHomologyIntMap (m + 2) (towerProjFromOne r X H.basepoint)
  let hw r := singularHomologyIntMap_towerProjFromOne_comp r (m + 2) H k
  have hind : ∀ r ≤ m, HasWeightRange (restrictKer (w r) (hw r)) (k : ℤ) 2 (d + 1) :=
    Nat.rec (fun _ ↦ ⟨0, fun x ↦ Subtype.ext (by
        have hx : x.1 = 0 := by
          simpa [w, towerProjFromOne, singularHomologyIntMap_id] using
            LinearMap.mem_ker.mp x.2
        simp [hx])⟩) fun r ih hr ↦
      let s := singularHomologyIntMap (m + 2) (whiteheadStepProj (r + 1) X H.basepoint)
      have hct : w (r + 1) = (w r).comp s := singularHomologyIntMap_comp (m + 2) _ _
      let ι : LinearMap.ker s →ₗ[ℤ] LinearMap.ker (w (r + 1)) :=
        { toFun := fun x ↦ ⟨x.1, by rw [LinearMap.mem_ker, hct, LinearMap.comp_apply,
            LinearMap.mem_ker.mp x.2, map_zero]⟩
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      let π : LinearMap.ker (w (r + 1)) →ₗ[ℤ] LinearMap.ker (w r) :=
        { toFun := fun x ↦ ⟨s x.1, (LinearMap.congr_fun hct x.1).symm.trans x.2⟩
          map_add' := fun _ _ ↦ Subtype.ext (s.map_add _ _)
          map_smul' := fun c x ↦ Subtype.ext (map_zsmul s c x.1) }
      HasWeightRange.of_exact ι π (fun x ↦
          ⟨fun hx ↦ ⟨⟨x.1, congrArg Subtype.val hx⟩, Subtype.ext rfl⟩,
            fun ⟨y, hy⟩ ↦ hy ▸ Subtype.ext (LinearMap.mem_ker.mp y.2)⟩)
        (LinearMap.ext fun x ↦ Subtype.ext (by
          change (restrictKer _ _ x).1 = (restrictKer (w (r + 1)) (hw (r + 1)) (ι x)).1
          rw [restrictKer_coe, restrictKer_coe]
          rfl))
        (LinearMap.ext fun x ↦ Subtype.ext (by
          change s (restrictKer (w (r + 1)) (hw (r + 1)) x).1 = (restrictKer (w r) (hw r) (π x)).1
          rw [restrictKer_coe, restrictKer_coe]
          exact LinearMap.congr_fun
            (singularHomologyIntMap_whiteheadStepProj_comp_nConnectedCoverMap (r + 1) (m + 2)
              (H.powerMap k) (H.powerMap_basepoint k)) x.1))
        (hsteps (r + 1) (by omega) (by omega)) (ih (Nat.le_of_succ_le hr))
  have hm := (hasWeightRange_two_succ_iff _ _ _ _).mp (hind m le_rfl)
  rw [show restrictKer (w m) (hw m) = (k : ℤ) • (LinearMap.id : Module.End ℤ (LinearMap.ker (w m)))
    from LinearMap.ext fun x ↦ Subtype.ext (by
      rw [restrictKer_coe]
      exact LinearMap.congr_fun (singularHomologyIntMap_nConnectedCoverMap_bottom H m k) x.1)] at hm
  have hkerEq :
      LinearMap.ker (singularHomologyIntMap (m + 2) (nConnectedCoverProj (m + 1) X H.basepoint)) =
        LinearMap.ker (w m) := by
    have := (isWeakHomotopyEquivalence_nConnectedCoverProj_one X H.basepoint
      hπ₁).isIso_singularHomologyMap (ModuleCat.of ℤ ℤ) (m + 2)
    have hinj := (ModuleCat.mono_iff_injective (((singularHomologyFunctor (ModuleCat.{0} ℤ)
      (m + 2)).obj (ModuleCat.of ℤ ℤ)).map (nConnectedCoverProj 1 X H.basepoint))).1 inferInstance
    ext z
    simp only [LinearMap.mem_ker, ← towerProjFromOne_comp_proj m X H.basepoint,
      singularHomologyIntMap_comp, LinearMap.comp_apply]
    exact ⟨fun hz ↦ hinj (hz.trans (map_zero _).symm), fun hz ↦ by rw [hz, map_zero]⟩
  let fH : LinearMap.ker (w m) →ₗ[ℤ] (hurewiczIntHom X H.basepoint (m + 1)).ker :=
    { toFun := fun b ↦ ⟨(whiteheadHurewiczEquiv X H.basepoint m).symm b.1,
        (hurewiczIntHom_eq_nConnectedCoverProj_comp_whiteheadHurewiczEquiv X H.basepoint m _).trans
          ((congrArg _ ((whiteheadHurewiczEquiv X H.basepoint m).apply_symm_apply b.1)).trans
            (hkerEq.symm.le b.2))⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
  obtain ⟨e, hkill, _⟩ := isKilledBySomePower_of_weightOne (HasPowerWeightAnnihilation.of_surjective
    (ψB := (k : ℤ) • (LinearMap.id : Module.End ℤ (hurewiczIntHom X H.basepoint (m + 1)).ker))
    hm fH
    (fun a ↦ ⟨⟨whiteheadHurewiczEquiv X H.basepoint m a.1,
      hkerEq.le ((hurewiczIntHom_eq_nConnectedCoverProj_comp_whiteheadHurewiczEquiv X H.basepoint m
        a.1).symm.trans a.2)⟩,
      Subtype.ext ((whiteheadHurewiczEquiv X H.basepoint m).symm_apply_apply a.1)⟩)
    (LinearMap.ext fun x ↦ map_smul fH (k : ℤ) x))
  exact ⟨e, fun x hx ↦ natAbs_pow_smul_eq_zero (congrArg Subtype.val (hkill ⟨x, hx⟩))⟩

/-- An `N`-smooth annihilator of `h.ker` provides an annihilator coprime to every prime `r > N`. -/
theorem largePrime_coprime_of_smooth_annihilator {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (h : A →+ B) {N S : ℕ} (hSmooth : ∀ p : ℕ, p.Prime → p ∣ S → p ≤ N)
    (hKill : ∀ x ∈ h.ker, S • x = 0) :
    ∀ r : ℕ, r.Prime → N < r → ∃ D : ℤ, IsCoprime D (r : ℤ) ∧ ∀ x ∈ h.ker, D • x = 0 :=
  fun r hr hNr ↦ ⟨(S : ℤ),
    (hr.coprime_iff_not_dvd.mpr fun hd ↦ not_lt_of_ge (hSmooth r hr hd) hNr).symm.isCoprime,
    fun x hx ↦ (natCast_zsmul x S).trans (hKill x hx)⟩

section KernelTheorems

variable {X : TopCat.{0}} [T2Space X] [PathConnectedSpace X] (H : HomotopyCommHSpace X)
  (hπ₁ : Subsingleton (π_ 1 X H.basepoint))
include hπ₁

/-- **Sharp `[2, d + 1]` Arlettaz–Cartan–Serre Hurewicz Kernel Theorem.** -/
theorem arlettaz_sharp_hurewicz_ker_bound (m d : ℕ)
    (hsteps2 : ∀ j, 1 ≤ j → j ≤ m →
      HasWeightRange (whiteheadStepKerEnd H m j 2) 2 2 (d + 1))
    (hstepsLarge : ∀ r : ℕ, r.Prime → d + 1 < r → ∀ k : ℕ, 1 ≤ k → k < r →
      ∀ j, 1 ≤ j → j ≤ m →
        HasWeightRange (whiteheadStepKerEnd H m j k) (k : ℤ) 2 (d + 1)) :
    (∃ e S : ℕ, 0 < S ∧ (∀ p : ℕ, p.Prime → p ∣ S → p ≤ d + 1) ∧
      S ∣ (2 ^ d * mersenneProd d) ^ e ∧
      S ∣ (d + 1).factorial ^ Nat.log 2 ((2 ^ d * mersenneProd d) ^ e) ∧
      S ∣ (d + 1).factorial ^ (e * (d + 1) ^ 2) ∧
      ∀ x ∈ (hurewiczIntHom X H.basepoint (m + 1)).ker, S • x = 0) ∧
    Function.Injective (largePrimeEmbeddingOfCoprimeKer
      (hurewiczIntHom X H.basepoint (m + 1)) (d + 1)) ∧
    (∀ [Finite (π_ (m + 2) X H.basepoint)],
      let _ : Finite (Additive (π_ (m + 2) X H.basepoint)) := Finite.of_equiv _ Additive.ofMul
      Function.Injective ((largePrimeEmbeddingOfCoprimeKer
        (hurewiczIntHom X H.basepoint (m + 1)) (d + 1)).comp
        (largePrimeQuotientEquiv (Additive (π_ (m + 2) X H.basepoint))
          (d + 1)).symm.toAddMonoidHom)) := by
  obtain ⟨e, he⟩ := kerHurewicz_annihilated_of_stepWeightRange H hπ₁ m d 2 hsteps2
  rw [show ((2 : ℕ) : ℤ) = 2 from rfl, eigenweightDiscriminant_two_natAbs] at he
  have hM : 0 < (2 ^ d * mersenneProd d) ^ e :=
    pow_pos (Nat.mul_pos (pow_pos (by norm_num) _) (mersenneProd_pos _)) e
  have hS_kill : ∀ x ∈ (hurewiczIntHom X H.basepoint (m + 1)).ker,
      smoothPart (d + 1) ((2 ^ d * mersenneProd d) ^ e) • x = 0 :=
    fun x hx ↦ congrArg Subtype.val (smoothPart_annihilates_of_coprime_largePrimes
      (K := (hurewiczIntHom X H.basepoint (m + 1)).ker) (N := d + 1) hM
      (fun y ↦ Subtype.ext (he y.1 y.2)) (fun r hr hgt ↦ by
        let _ : Fact r.Prime := ⟨hr⟩
        obtain ⟨k, hk1, hkr, hcop, _, _⟩ :=
          exists_isCoprime_eigenweightDiscriminant (r := r) (n := d) hgt
        obtain ⟨ek, hek⟩ := kerHurewicz_annihilated_of_stepWeightRange H hπ₁ m d k
          (hstepsLarge r hr hgt k hk1 hkr)
        exact ⟨(((eigenweightDiscriminant (k : ℤ) d).natAbs : ℤ) ^ ek),
          ((Int.natAbs_eq (eigenweightDiscriminant (k : ℤ) d)).elim (· ▸ hcop) fun h ↦
            (show ((eigenweightDiscriminant (k : ℤ) d).natAbs : ℤ) =
              -eigenweightDiscriminant (k : ℤ) d by omega) ▸ hcop.neg_left).pow_left,
          fun y ↦ Subtype.ext ((Nat.cast_pow (α := ℤ) _ ek ▸ natCast_zsmul y.1 _).trans
            (hek y.1 y.2))⟩) ⟨x, hx⟩)
  have hcopKer := largePrime_coprime_of_smooth_annihilator (hurewiczIntHom X H.basepoint (m + 1))
    (fun _ hp hd ↦ prime_le_of_dvd_smoothPart hp hd) hS_kill
  have hInj1 := largePrimeEmbeddingOfCoprimeKer_injective _ (d + 1) hcopKer
  refine ⟨⟨e, _, smoothPart_pos _ _, fun _ hp hd ↦ prime_le_of_dvd_smoothPart hp hd,
      smoothPart_dvd hM.ne', smoothPart_dvd_factorial_pow hM.ne',
      smoothPart_mersenne_pow_dvd_factorial_pow (d + 1) d e, hS_kill⟩,
    hInj1, @fun _ ↦ ?_⟩
  let _ : Finite (Additive (π_ (m + 2) X H.basepoint)) := Finite.of_equiv _ Additive.ofMul
  exact hInj1.comp (largePrimeQuotientEquiv _ (d + 1)).symm.injective

/-- **Quantitative Arlettaz–Cartan–Serre Hurewicz Kernel Theorem (Degree `m + 2`).** -/
theorem arlettaz_hurewicz_ker_smooth_annihilator (m : ℕ)
    (hsteps2 : ∀ j, 1 ≤ j → j ≤ m →
      HasWeightRange (whiteheadStepKerEnd H m j 2) 2 2 (m + 3))
    (hstepsLarge : ∀ r : ℕ, r.Prime → m + 3 < r → ∀ k : ℕ, 1 ≤ k → k < r →
      ∀ j, 1 ≤ j → j ≤ m →
        HasWeightRange (whiteheadStepKerEnd H m j k) (k : ℤ) 2 (m + 3)) :
    (∃ e S : ℕ, 0 < S ∧ (∀ p : ℕ, p.Prime → p ∣ S → p ≤ m + 3) ∧
      S ∣ (2 ^ (m + 2) * mersenneProd (m + 2)) ^ e ∧
      S ∣ (m + 3).factorial ^ Nat.log 2 ((2 ^ (m + 2) * mersenneProd (m + 2)) ^ e) ∧
      S ∣ (m + 3).factorial ^ (e * (m + 3) ^ 2) ∧
      ∀ x ∈ (hurewiczIntHom X H.basepoint (m + 1)).ker, S • x = 0) ∧
    Function.Injective (largePrimeEmbeddingOfCoprimeKer
      (hurewiczIntHom X H.basepoint (m + 1)) (m + 3)) ∧
    (∀ [Finite (π_ (m + 2) X H.basepoint)],
      Function.Injective (largePrimeHurewiczEmbedding H m)) :=
  let h := arlettaz_sharp_hurewicz_ker_bound H hπ₁ m (m + 2) hsteps2 hstepsLarge
  ⟨h.1, h.2.1, @fun _ ↦
    largePrimeHurewiczEmbedding_injective_of_whiteheadSteps H hπ₁ m hstepsLarge⟩

/-- **Two-Base (`k = 2, 3`) Kernel Annihilator (All Degrees).** -/
theorem arlettaz_twoBase_ker_annihilator (m : ℕ)
    (hsteps2 : ∀ j, 1 ≤ j → j ≤ m →
      HasWeightRange (whiteheadStepKerEnd H m j 2) 2 2 (m + 3))
    (hsteps3 : ∀ j, 1 ≤ j → j ≤ m →
      HasWeightRange (whiteheadStepKerEnd H m j 3) 3 2 (m + 3)) :
    ∃ e₂ e₃ : ℕ,
      let G := Nat.gcd ((2 ^ (m + 2) * mersenneProd (m + 2)) ^ e₂)
        ((eigenweightDiscriminant 3 (m + 2)).natAbs ^ e₃)
      0 < G ∧ ∀ x ∈ (hurewiczIntHom X H.basepoint (m + 1)).ker, G • x = 0 := by
  obtain ⟨e₂, h2⟩ := kerHurewicz_annihilated_of_stepWeightRange H hπ₁ m (m + 2) 2 hsteps2
  obtain ⟨e₃, h3⟩ := kerHurewicz_annihilated_of_stepWeightRange H hπ₁ m (m + 2) 3 hsteps3
  exact ⟨e₂, e₃, Nat.gcd_pos_of_pos_left _ (pow_pos (Nat.mul_pos (pow_pos (by norm_num) _)
    (mersenneProd_pos _)) e₂), fun x hx ↦ congrArg Subtype.val
      (gcd_annihilates_of_two_annihilators (K := (hurewiczIntHom X H.basepoint (m + 1)).ker)
        (fun y ↦ Subtype.ext ((eigenweightDiscriminant_two_natAbs (m + 2)) ▸ h2 y.1 y.2))
        (fun y ↦ Subtype.ext (h3 y.1 y.2)) ⟨x, hx⟩)⟩

/-- **Two-Base (`k = 2, 3`) Large-Prime Hurewicz Injectivity for Degrees `m + 2 ≤ 10`.** -/
theorem arlettaz_twoBase_largePrime_injective_of_le_ten (m : ℕ) (hm : m ≤ 8)
    (hsteps2 : ∀ j, 1 ≤ j → j ≤ m →
      HasWeightRange (whiteheadStepKerEnd H m j 2) 2 2 (m + 3))
    (hsteps3 : ∀ j, 1 ≤ j → j ≤ m →
      HasWeightRange (whiteheadStepKerEnd H m j 3) 3 2 (m + 3)) :
    (∃ e S : ℕ, 0 < S ∧ (∀ p : ℕ, p.Prime → p ∣ S → p ≤ m + 3) ∧
      S ∣ (2 ^ (m + 2) * mersenneProd (m + 2)) ^ e ∧
      S ∣ (m + 3).factorial ^ Nat.log 2 ((2 ^ (m + 2) * mersenneProd (m + 2)) ^ e) ∧
      S ∣ (m + 3).factorial ^ (e * (m + 3) ^ 2) ∧
      ∀ x ∈ (hurewiczIntHom X H.basepoint (m + 1)).ker, S • x = 0) ∧
    Function.Injective (largePrimeEmbeddingOfCoprimeKer
      (hurewiczIntHom X H.basepoint (m + 1)) (m + 3)) ∧
    (∀ [Finite (π_ (m + 2) X H.basepoint)],
      let _ : Finite (Additive (π_ (m + 2) X H.basepoint)) := Finite.of_equiv _ Additive.ofMul
      Function.Injective ((largePrimeEmbeddingOfCoprimeKer
        (hurewiczIntHom X H.basepoint (m + 1)) (m + 3)).comp
        (largePrimeQuotientEquiv (Additive (π_ (m + 2) X H.basepoint))
          (m + 3)).symm.toAddMonoidHom)) := by
  obtain ⟨e₂, e₃, hGpos, hGkill⟩ := arlettaz_twoBase_ker_annihilator H hπ₁ m hsteps2 hsteps3
  let G := Nat.gcd ((2 ^ (m + 2) * mersenneProd (m + 2)) ^ e₂)
    ((eigenweightDiscriminant 3 (m + 2)).natAbs ^ e₃)
  have hGsmooth : ∀ p : ℕ, p.Prime → p ∣ G → p ≤ m + 3 := fun p hp hd ↦
    twoBase_discriminant_gcd_smooth_of_le_ten (n := m + 2) (by omega) e₂ e₃ hp
      (eigenweightDiscriminant_two_natAbs (m + 2) ▸ hd)
  have hGdvdM : G ∣ (2 ^ (m + 2) * mersenneProd (m + 2)) ^ e₂ := Nat.gcd_dvd_left _ _
  have hLogLe : Nat.log 2 G ≤ Nat.log 2 ((2 ^ (m + 2) * mersenneProd (m + 2)) ^ e₂) :=
    Nat.log_mono_right (Nat.le_of_dvd (pow_pos (Nat.mul_pos (pow_pos (by norm_num) _)
      (mersenneProd_pos _)) _) hGdvdM)
  have hPowLe : Nat.log 2 ((2 ^ (m + 2) * mersenneProd (m + 2)) ^ e₂) ≤ e₂ * (m + 3) ^ 2 :=
    (Nat.log_mono_right ((Nat.pow_le_pow_left (two_pow_mul_mersenneProd_le (m + 2)) e₂).trans_eq
      (by rw [← pow_mul, mul_comm]))).trans_eq (Nat.log_pow (by norm_num) _)
  have hcopKer := largePrime_coprime_of_smooth_annihilator
    (hurewiczIntHom X H.basepoint (m + 1)) hGsmooth hGkill
  have hInj1 := largePrimeEmbeddingOfCoprimeKer_injective _ (m + 3) hcopKer
  refine ⟨⟨e₂, G, hGpos, hGsmooth, hGdvdM,
      (smooth_dvd_factorial_pow hGpos hGsmooth).trans (pow_dvd_pow _ hLogLe),
      (smooth_dvd_factorial_pow hGpos hGsmooth).trans (pow_dvd_pow _ (hLogLe.trans hPowLe)),
      hGkill⟩,
    hInj1, @fun _ ↦ ?_⟩
  let _ : Finite (Additive (π_ (m + 2) X H.basepoint)) := Finite.of_equiv _ Additive.ofMul
  exact hInj1.comp (largePrimeQuotientEquiv _ (m + 3)).symm.injective

end KernelTheorems

/-! ### 3. Finiteness and Cardinality Bounds, Degree-2 Triviality, and Sharpness -/

/-- Abelian group generated by `g` elements and killed by `M ≥ 1` has `|K| ≤ M ^ g`. -/
theorem finite_and_card_le_of_gen_and_annihilator {K : Type*} [AddCommGroup K] {g M : ℕ}
    (hM : 1 ≤ M) (hGen : ∃ φ : (Fin g → ℤ) →+ K, Function.Surjective φ)
    (hKill : ∀ x : K, M • x = 0) :
    Finite K ∧ Nat.card K ≤ M ^ g ∧ Real.log (Nat.card K : ℝ) ≤ (g : ℝ) * Real.log (M : ℝ) := by
  obtain ⟨φ, hφ⟩ := hGen
  let ψ : (Fin g → Fin M) → K := fun v ↦ φ fun j ↦ ((v j : ℕ) : ℤ)
  have hψ : Function.Surjective ψ := fun y ↦ by
    obtain ⟨a, rfl⟩ := hφ y
    refine ⟨fun j ↦ ⟨(a j % (M : ℤ)).toNat, by
      have := Int.emod_lt_of_pos (a j) (by omega : (0 : ℤ) < M)
      have := Int.emod_nonneg (a j) (by omega : (M : ℤ) ≠ 0)
      omega⟩, sub_eq_zero.mp ?_⟩
    rw [← map_sub, show (fun j : Fin g ↦ (((a j % (M : ℤ)).toNat : ℕ) : ℤ)) - a =
        M • (fun j : Fin g ↦ -(a j / (M : ℤ))) from funext fun j ↦ by
      simp only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul]
      rw [Int.toNat_of_nonneg (Int.emod_nonneg (a j) (by omega))]
      linarith [Int.emod_add_mul_ediv (a j) (M : ℤ)], map_nsmul, hKill]
  let _ : Finite K := Finite.of_surjective ψ hψ
  have hCard : Nat.card K ≤ M ^ g := (Nat.card_le_card_of_surjective ψ hψ).trans_eq
    (by rw [Nat.card_fun, Nat.card_fin, Nat.card_fin])
  exact ⟨inferInstance, hCard, (Real.log_le_log (by exact_mod_cast Nat.card_pos)
    (by exact_mod_cast hCard : (Nat.card K : ℝ) ≤ (M : ℝ) ^ g)).trans_eq (Real.log_pow _ _)⟩

/-- Any finitely generated abelian group annihilated by a positive integer `M` is finite. -/
theorem finite_of_fg_and_annihilator {K : Type*} [AddCommGroup K] (hFG : AddGroup.FG K)
    {M : ℕ} (hM : 0 < M) (hKill : ∀ x : K, M • x = 0) : Finite K :=
  let _ : Module.Finite ℤ K := Module.Finite.iff_addGroup_fg.mpr hFG
  let ⟨_, v, hv⟩ := Module.Finite.exists_fin (R := ℤ) (M := K)
  (finite_and_card_le_of_gen_and_annihilator hM ⟨(Fintype.linearCombination ℤ v).toAddMonoidHom,
    LinearMap.range_eq_top.mp (Fintype.range_linearCombination ℤ v ▸ hv)⟩ hKill).1

private theorem addGroupFG_ker_hur {X : TopCat.{0}} (x : X) (m : ℕ)
    (hFG : AddGroup.FG (Additive (π_ (m + 2) X x))) :
    AddGroup.FG (hurewiczIntHom X x (m + 1)).ker := by
  let _ : Module.Finite ℤ (Additive (π_ (m + 2) X x)) := Module.Finite.iff_addGroup_fg.mpr hFG
  let hLin : Additive (π_ (m + 2) X x) →ₗ[ℤ] singularHomologyInt (m + 2) X :=
    { toFun := hurewiczIntHom X x (m + 1)
      map_add' := map_add _
      map_smul' := fun c a ↦ by
        rw [RingHom.id_apply, map_zsmul]
        simpa only [Int.cast_id] using
          (Int.cast_smul_eq_zsmul ℤ c (hurewiczIntHom X x (m + 1) a)).symm }
  let _ : AddGroup.FG (LinearMap.ker hLin) :=
    Module.Finite.iff_addGroup_fg.mp (Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _))
  let eKer : LinearMap.ker hLin ≃+ (hurewiczIntHom X x (m + 1)).ker :=
    { toFun := fun a ↦ ⟨a.1, a.2⟩, invFun := fun a ↦ ⟨a.1, a.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  exact AddGroup.fg_of_surjective (f := eKer.toAddMonoidHom) eKer.surjective

/-- Finiteness of `ker(h_{m+2})` from finite generation of `π_{m+2}(X)` and `k = 2` Whitehead-step
power-weight annihilation. -/
theorem finite_ker_hurewicz_of_fg_and_steps {X : TopCat.{0}} [T2Space X]
    [PathConnectedSpace X] (H : HomotopyCommHSpace X) (hπ₁ : Subsingleton (π_ 1 X H.basepoint))
    (m : ℕ) (hFG : AddGroup.FG (Additive (π_ (m + 2) X H.basepoint)))
    (hsteps2 : ∀ j, 1 ≤ j → j ≤ m →
      HasWeightRange (whiteheadStepKerEnd H m j 2) 2 2 (m + 3)) :
    Finite (hurewiczIntHom X H.basepoint (m + 1)).ker :=
  let ⟨e, he⟩ := kerHurewicz_annihilated_of_stepWeightRange H hπ₁ m (m + 2) 2 hsteps2
  finite_of_fg_and_annihilator (addGroupFG_ker_hur H.basepoint m hFG)
    (pow_pos (Int.natAbs_pos.mpr (eigenweightDiscriminant_two_ne_zero (m + 2))) e)
    (fun x ↦ Subtype.ext (he x.1 x.2))

/-- **Degree-2 Unconditional Zero-Kernel Theorem.** For any simply-connected path-connected space
`X`, the degree-2 Hurewicz map has trivial kernel. -/
theorem ker_hurewicz_two_eq_bot_of_simplyConnected {X : TopCat.{0}} [PathConnectedSpace X]
    (x : X) (hπ₁ : Subsingleton (π_ 1 X x)) :
    (hurewiczIntHom X x 1).ker = ⊥ ∧ Nat.card (hurewiczIntHom X x 1).ker = 1 := by
  have hker : (hurewiczIntHom X x 1).ker = ⊥ :=
    (AddMonoidHom.ker_eq_bot_iff _).mpr fun a b hab ↦ (HomotopyGroup.hurewiczAddEquiv (fun
      | 0, _ => (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x).mp inferInstance
      | 1, _ => hπ₁ | _ + 2, hk => absurd hk (by omega))).injective (by
      rwa [HomotopyGroup.hurewiczAddEquiv_apply_eq_hurewiczIntHom,
        HomotopyGroup.hurewiczAddEquiv_apply_eq_hurewiczIntHom])
  let _ : Subsingleton (hurewiczIntHom X x 1).ker :=
    ⟨fun a b ↦ Subtype.ext ((by simpa [hker] using a.2 : a.1 = 0).trans
      (by simpa [hker] using b.2 : b.1 = 0).symm)⟩
  exact ⟨hker, Nat.card_unique⟩

/-- **Topological Sharpness (`S²`):** `ker(h_3)` is infinite, killed by no nonzero integer, and `S²`
admits no homotopy-commutative H-space with `k = 2` Whitehead step annihilation in degree `3`. -/
theorem sharpness_sphereTwo_hurewicz_ker_infinite :
    let S2 := TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    let x₀ : S2 := sphereNorthPole 2
    PathConnectedSpace S2 ∧ Subsingleton (π_ 1 S2 x₀) ∧ Subsingleton (singularHomologyInt 3 S2) ∧
      hurewiczIntLinearMap S2 x₀ 1 = 0 ∧ LinearMap.ker (hurewiczIntLinearMap S2 x₀ 1) = ⊤ ∧
      Nonempty (LinearMap.ker (hurewiczIntLinearMap S2 x₀ 1) ≃+ ℤ) ∧
      Infinite (LinearMap.ker (hurewiczIntLinearMap S2 x₀ 1)) ∧
      (¬ ∃ D : ℤ, D ≠ 0 ∧ ∀ a ∈ LinearMap.ker (hurewiczIntLinearMap S2 x₀ 1), D • a = 0) ∧
      (¬ ∃ H : HomotopyCommHSpace S2, ∀ _ : PathConnectedSpace S2,
          HasWeightRange (whiteheadStepKerEnd H 1 1 2) 2 2 4) := by
  let S2 := TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  let x₀ : S2 := sphereNorthPole 2
  have hpc : PathConnectedSpace S2 := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num) 0 zero_le_one)
  have hπ1 : Subsingleton (π_ 1 S2 x₀) :=
    subsingleton_homotopyGroup_sphere_of_lt (E := EuclideanSpace ℝ (Fin 3)) (n := 2) (by simp)
      (by simp) x₀
  have hH3_sub : Subsingleton (singularHomologyInt 3 S2) :=
    ModuleCat.isZero_iff_subsingleton.mp ((isZero_singularHomologyFunctor_topCatSphere_of_ne
      (ModuleCat.of ℤ ℤ) (n := 2) (q := 2) (by norm_num)).of_iso
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (ModuleCat.of ℤ ℤ)).mapIso
          (TopCat.isoOfHomeo ((sphereHomeomorphOfFinrankEq ((finrank_euclideanSpace_fin
            (n := 3)).trans (finrank_euclideanSpace_ulift_fin.{0} 3).symm)).trans
            (diskBoundaryHomeomorph 3).symm))))
  have hh0 : ∀ y : S2, hurewiczIntLinearMap S2 y 1 = 0 :=
    fun _ ↦ LinearMap.ext fun _ ↦ hH3_sub.elim _ _
  have hkerTop : LinearMap.ker (hurewiczIntLinearMap S2 x₀ 1) = ⊤ := hh0 x₀ ▸ LinearMap.ker_zero
  let eTop : LinearMap.ker (hurewiczIntLinearMap S2 x₀ 1) ≃+ ℤ :=
    { toFun := fun a ↦ piThreeSphereTwoAddEquiv x₀ a.1
      invFun := fun z ↦ ⟨(piThreeSphereTwoAddEquiv x₀).symm z, hkerTop ▸ trivial⟩
      left_inv := fun a ↦ Subtype.ext ((piThreeSphereTwoAddEquiv x₀).symm_apply_apply a.1)
      right_inv := fun z ↦ (piThreeSphereTwoAddEquiv x₀).apply_symm_apply z
      map_add' := fun a b ↦ map_add _ a.1 b.1 }
  have hNoKill : ∀ (y : S2),
      ¬ ∃ D : ℤ, D ≠ 0 ∧ ∀ a ∈ LinearMap.ker (hurewiczIntLinearMap S2 y 1), D • a = 0 :=
    fun y ⟨D, hDne, hDkill⟩ ↦ hDne (by
      simpa [zsmul_eq_mul] using congrArg (piThreeSphereTwoAddEquiv y)
        (hDkill ((piThreeSphereTwoAddEquiv y).symm 1) ((hh0 y ▸ LinearMap.ker_zero) ▸ trivial)))
  refine ⟨hpc, hπ1, hH3_sub, hh0 x₀, hkerTop, ⟨eTop⟩, eTop.toEquiv.infinite_iff.mpr inferInstance,
    hNoKill x₀, ?_⟩
  rintro ⟨H, hstep⟩
  obtain ⟨e, he, _⟩ := isKilledBySomePower_of_weightOne
    (ker_hurewiczIntLinearMap_hasPowerWeightAnnihilation_of_whiteheadSteps H
      ((homotopyGroupEquivOfPath (PathConnectedSpace.somePath x₀
        H.basepoint)).subsingleton_congr.mp hπ1) 1 2 fun j hj1 hjle ↦ by
        obtain rfl : j = 1 := by omega
        exact hstep hpc)
  exact hNoKill H.basepoint ⟨(eigenweightDiscriminant 2 3) ^ e,
    pow_ne_zero e (eigenweightDiscriminant_two_ne_zero 3),
    fun a ha ↦ congrArg Subtype.val (he ⟨a, ha⟩)⟩

/-- **Arithmetic Sharpness (`i = 7, r = 73`):** `73` divides `k = 2, 3` discriminants at degree
`12`, while `k = 5` gives a discriminant coprime to `73`. -/
theorem sharpness_twoBase_fails_at_weightSeven_prime73 :
    Nat.Prime 73 ∧ 2 * 7 - 1 < 73 ∧ (73 : ℤ) ∣ eigenweightDiscriminant 2 12 ∧
      (73 : ℤ) ∣ eigenweightDiscriminant 3 12 ∧
      IsCoprime (eigenweightDiscriminant 5 12) (73 : ℤ) := by
  have hp73 : Nat.Prime 73 := by norm_num
  refine ⟨hp73, by norm_num, ?_, ?_, ?_⟩
  · rw [eigenweightDiscriminant_eq]
    exact (by norm_num : (73 : ℤ) ∣ (2 : ℤ) - (2 : ℤ) ^ 10).trans
      (Finset.dvd_prod_of_mem _ (mem_Icc.mpr (by norm_num)))
  · rw [eigenweightDiscriminant_eq]
    exact (by norm_num : (73 : ℤ) ∣ (3 : ℤ) - (3 : ℤ) ^ 13).trans
      (Finset.dvd_prod_of_mem _ (mem_Icc.mpr (by norm_num)))
  · rw [eigenweightDiscriminant_eq]
    refine ((Nat.prime_iff_prime_int.mp hp73).coprime_iff_not_dvd.mpr fun hd ↦ ?_).symm
    obtain ⟨w, hw, hpw⟩ := exists_mem_dvd_prod hp73
      (Int.natAbs_prod _ _ ▸ (Int.natCast_dvd.mp hd :
        73 ∣ (∏ x ∈ Icc 2 13, ((5 : ℤ) - (5 : ℤ) ^ x)).natAbs))
    rcases mem_Icc.mp hw with ⟨hw1, hw2⟩
    interval_cases w
    all_goals norm_num at hpw

/-! ### 4. Positive Joint-Hypothesis Non-Vacuity Witnesses -/

example :
    smoothPart 3 360 = 72 ∧
    (7 ≤ 7) ∧
    (∀ x : ZMod 12 × ZMod 18, smoothPart 3 180 • x = 0) ∧
    Nat.card (ZMod 4 × ZMod 6) ≤ 12 ^ 2 := by
  have hsplit : smoothPart 3 360 = 72 := by
    refine smoothPart_eq_of_split (r := 5) (by norm_num) (by norm_num) (by norm_num)
      (fun p hp hd ↦ ?_) fun p hp hd ↦ ?_
    · have hp23 : p ∣ 2 ^ 3 * 3 ^ 2 := hd
      rcases hp.dvd_mul.mp hp23 with h2 | h3
      · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
        omega
      · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)
        omega
    · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5)).mp hd
      omega
  have hgcd : 7 ≤ 6 + 1 :=
    twoBase_discriminant_gcd_smooth_of_le_ten (n := 6) (by norm_num) 2 2 (by norm_num) (by
      refine Nat.dvd_gcd (dvd_pow ?_ (by norm_num)) (dvd_pow ?_ (by norm_num))
      · rw [eigenweightDiscriminant_two_natAbs]
        exact dvd_mul_of_dvd_right (dvd_trans (by norm_num : 7 ∣ 2 ^ 3 - 1)
          (Finset.dvd_prod_of_mem (fun j ↦ 2 ^ j - 1) (by norm_num : 3 ∈ Icc 1 6))) _
      · rw [eigenweightDiscriminant_eq]
        exact Int.natCast_dvd.mp ((by norm_num : (7 : ℤ) ∣ (3 : ℤ) - (3 : ℤ) ^ 7).trans
          (Finset.dvd_prod_of_mem (fun w ↦ (3 : ℤ) - (3 : ℤ) ^ w)
            (by norm_num : 7 ∈ Icc 2 7))))
  have hkill : ∀ x : ZMod 12 × ZMod 18, smoothPart 3 180 • x = 0 :=
    smoothPart_annihilates_of_coprime_largePrimes (K := ZMod 12 × ZMod 18) (N := 3) (M := 180)
      (by norm_num) (fun x ↦ Prod.ext (by
        change (180 : ℕ) • x.1 = 0
        rw [nsmul_eq_mul, show ((180 : ℕ) : ZMod 12) = 0 from by decide, zero_mul]) (by
        change (180 : ℕ) • x.2 = 0
        rw [nsmul_eq_mul, show ((180 : ℕ) : ZMod 18) = 0 from by decide, zero_mul]))
      fun r hr hgt ↦ ⟨(36 : ℤ), (Nat.coprime_comm.mp (hr.coprime_iff_not_dvd.mpr fun hd ↦ by
        have : r ≤ 3 := by
          rcases hr.dvd_mul.mp (show r ∣ 4 * 9 from hd) with h2 | h3
          · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
              (hr.dvd_of_dvd_pow (show r ∣ 2 ^ 2 from h2))
            omega
          · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp
              (hr.dvd_of_dvd_pow (show r ∣ 3 ^ 2 from h3))
            omega
        omega)).isCoprime, fun x ↦ Prod.ext (by
          change (36 : ℤ) • x.1 = 0
          rw [zsmul_eq_mul, show ((36 : ℤ) : ZMod 12) = 0 from by decide, zero_mul]) (by
          change (36 : ℤ) • x.2 = 0
          rw [zsmul_eq_mul, show ((36 : ℤ) : ZMod 18) = 0 from by decide, zero_mul])⟩
  have hcard := (finite_and_card_le_of_gen_and_annihilator (K := ZMod 4 × ZMod 6) (g := 2)
    (M := 12) (by norm_num) ⟨{
      toFun := fun f ↦ ((f 0 : ZMod 4), (f 1 : ZMod 6))
      map_zero' := by simp
      map_add' := fun a b ↦ by simp }, fun x ↦ ⟨![x.1.val, x.2.val], by simp⟩⟩
    fun x ↦ Prod.ext (by
      change (12 : ℕ) • x.1 = 0
      rw [nsmul_eq_mul, show ((12 : ℕ) : ZMod 4) = 0 from by decide, zero_mul]) (by
      change (12 : ℕ) • x.2 = 0
      rw [nsmul_eq_mul, show ((12 : ℕ) : ZMod 6) = 0 from by decide, zero_mul])).2.1
  exact ⟨hsplit, hgcd, hkill, hcard⟩

example :
    let E3 := TopCat.of (Multiplicative (EuclideanSpace ℝ (Fin 3)))
    let H := HomotopyCommHSpace.ofCommMonoid (Multiplicative (EuclideanSpace ℝ (Fin 3)))
    let S2 := TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    let x₀ : S2 := sphereNorthPole 2
    Finite (hurewiczIntHom E3 H.basepoint 1).ker ∧
    (∃ e S : ℕ, 0 < S ∧ (∀ p : ℕ, p.Prime → p ∣ S → p ≤ 3) ∧
      S ∣ (2 ^ 2 * mersenneProd 2) ^ e ∧
      S ∣ (3 : ℕ).factorial ^ Nat.log 2 ((2 ^ 2 * mersenneProd 2) ^ e) ∧
      ∀ x ∈ (hurewiczIntHom E3 H.basepoint 1).ker, S • x = 0) ∧
    (∃ e₂ e₃ : ℕ,
      let G := Nat.gcd ((2 ^ 2 * mersenneProd 2) ^ e₂) ((eigenweightDiscriminant 3 2).natAbs ^ e₃)
      0 < G ∧ ∀ x ∈ (hurewiczIntHom E3 H.basepoint 1).ker, G • x = 0) ∧
    (hurewiczIntHom S2 x₀ 1).ker = ⊥ := by
  let E3 := TopCat.of (Multiplicative (EuclideanSpace ℝ (Fin 3)))
  let H := HomotopyCommHSpace.ofCommMonoid (Multiplicative (EuclideanSpace ℝ (Fin 3)))
  let eHomeo : E3 ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    { toFun := Multiplicative.toAdd, invFun := Multiplicative.ofAdd
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_id, continuous_invFun := continuous_id }
  let _ : ContractibleSpace E3 := eHomeo.contractibleSpace
  let _ : PathConnectedSpace E3 := inferInstance
  have hπ1 : Subsingleton (π_ 1 E3 H.basepoint) := inferInstance
  have hFG : AddGroup.FG (Additive (π_ 2 E3 H.basepoint)) := by
    have : Subsingleton (Additive (π_ 2 E3 H.basepoint)) :=
      Equiv.subsingleton Additive.toMul
    exact AddGroup.fg_iff.mpr ⟨∅, Subsingleton.elim _ _, Set.finite_empty⟩
  have hFin := finite_ker_hurewicz_of_fg_and_steps H hπ1 0 hFG fun _ h1 h0 ↦ absurd h1 (by omega)
  have hSm := arlettaz_hurewicz_ker_smooth_annihilator H hπ1 0
    (fun _ h1 h0 ↦ absurd h1 (by omega)) (fun _ _ _ _ _ _ _ h1 h0 ↦ absurd h1 (by omega))
  have hTwo := arlettaz_twoBase_ker_annihilator H hπ1 0
    (fun _ h1 h0 ↦ absurd h1 (by omega)) (fun _ h1 h0 ↦ absurd h1 (by omega))
  let S2 := TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  let x₀ : S2 := sphereNorthPole 2
  have hS2pc : PathConnectedSpace S2 := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num) 0 zero_le_one)
  have hS2π1 : Subsingleton (π_ 1 S2 x₀) :=
    subsingleton_homotopyGroup_sphere_of_lt (E := EuclideanSpace ℝ (Fin 3)) (n := 2) (by simp)
      (by simp) x₀
  obtain ⟨e, S, hSpos, hSp, hSd1, hSd2, _, hSkill⟩ := hSm.1
  exact ⟨hFin, ⟨e, S, hSpos, hSp, hSd1, hSd2, hSkill⟩, hTwo,
    (ker_hurewicz_two_eq_bot_of_simplyConnected x₀ hS2π1).1⟩

end PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.ArlettazKernelBound
