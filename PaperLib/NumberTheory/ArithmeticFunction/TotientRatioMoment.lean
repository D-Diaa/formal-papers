/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Totient

import Mathlib.Data.Nat.GCD.BigOperators
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient

/-!
# Moments of Euler's Totient Ratio

This module establishes the squarefree-divisor expansion of Euler's totient ratio $n / \varphi(n)$,
its reciprocal prime-factor Euler product identities, and unconditional linear-growth upper bounds
for all integer and real moments of $n / \varphi(n)$, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
\[
  \sum_{n = 1}^{N} \left(\frac{n}{\varphi(n)}\right)^k \le C_k \, N
  \qquad (N \in \mathbb{N}),
\]
with the explicit constant $C_k := \exp(4 k \cdot 2^k) > 0$, together with real-cutoff, symmetric
nonzero integer-interval, and real-exponent generalizations.

The proof expands $(n / \varphi(n))^k$ over $k$-tuples of squarefree divisors $d_1, \dots, d_k$
of $n$ via `PaperLib.Nat.div_totient_eq_sum_squarefree_inv_totient`, interchanges summation with
$n \in [1, N]$, bounds the multiple count by $N / \mathrm{lcm}(d_1, \dots, d_k)$, embeds squarefree
divisors into prime-factor subsets $S_i \subseteq \{p \le N : p \text{ prime}\}$, identifies
$\mathrm{lcm}(\prod_{p \in S_1} p, \dots, \prod_{p \in S_k} p) = \prod_{p \in \bigcup_i S_i} p$,
factors the resulting sum as a finite Euler product
\[
  \prod_{\substack{p \le N \\ p \text{ prime}}}
    \left(1 + \frac{1}{p}\left(\left(1 + \frac{1}{p - 1}\right)^k - 1\right)\right),
\]
and bounds the product via $1 + u \le \exp(u)$ and $\sum_{p \le N} p^{-2} \le \sum_{n=1}^N n^{-2}
\le 2$.

## Main definitions

* `PaperLib.Nat.totientRatioMomentConst`: explicit positive moment constant $\exp(4 k \cdot 2^k)$.

## Main results

* `PaperLib.Nat.div_totient_eq_sum_squarefree_inv_totient`: exact squarefree-divisor expansion
  $n / \varphi(n) = \sum_{d \mid n,\, \mu^2(d) = 1} 1 / \varphi(d)$ for $n \neq 0$.
* `PaperLib.Nat.prod_primeFactors_one_sub_inv_eq_totient_div`,
  `PaperLib.Nat.inv_prod_primeFactors_one_sub_inv_eq_div_totient`: Euler-product identities relating
  $\prod_{p \mid n} (1 - p^{-1})$ and its reciprocal to $\varphi(n) / n$ and $n / \varphi(n)$ for
  $n \neq 0$.
* `PaperLib.Nat.one_le_div_totient`: pointwise lower bound $1 \le n / \varphi(n)$ for $n \neq 0$.
* `PaperLib.Nat.sum_Icc_div_totient_pow_le_nat`,
  `PaperLib.Nat.exists_const_sum_Icc_div_totient_pow_le_nat`: explicit and existential linear-growth
  bounds for integer moments over `Finset.Icc 1 N`.
* `PaperLib.Nat.sum_Icc_div_totient_pow_le`,
  `PaperLib.Nat.exists_const_sum_Icc_div_totient_pow_le`: real-cutoff linear-growth bounds over
  `Finset.Icc 1 ⌊X⌋₊` for $X \ge 1$.
* `PaperLib.Nat.exists_const_sum_Icc_int_div_totient_pow_le`: linear-growth moment bound over
  nonzero integers in the symmetric interval `Finset.Icc (-(A : ℤ)) A`.
* `PaperLib.Nat.exists_const_sum_Icc_div_totient_rpow_le_nat`,
  `PaperLib.Nat.exists_const_sum_Icc_div_totient_rpow_le`: linear-growth bounds for real moments
  $s \in \mathbb{R}$ over natural and real cutoffs.
* `PaperLib.Nat.div_totient_six`, `PaperLib.Nat.totientRatioMoment_six`,
  `PaperLib.Nat.sum_Icc_div_totient_three`, `PaperLib.Nat.sum_Icc_div_totient_sq_three`,
  `PaperLib.Nat.sum_Icc_int_div_totient_three`,
  `PaperLib.Nat.inv_prod_primeFactors_one_sub_inv_zero_ne_div_totient`: concrete evaluations and
  domain-guard witnesses.

## References

* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers* (6th ed.), Oxford
  University Press, 2008, `doi:10.1093/oso/9780199219858.001.0001`.
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*, Cambridge
  University Press, 2006, `doi:10.1017/cbo9780511618314`.
* C. Pomerance, *Popular values of Euler's function*, *Mathematika* **27** (1980), no. 1, 84–89,
  `doi:10.1112/s0025579300009967`.
* I. Schoenberg, *Über die asymptotische Verteilung reeller Zahlen mod 1*, *Math. Z.* **28**
  (1928), no. 1, 171–199, `doi:10.1007/bf01181156`.
* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory* (3rd ed.), Graduate
  Studies in Mathematics **163**, AMS, 2015, `doi:10.1090/gsm/163`.

## Tags

Euler totient, totient ratio, moments, squarefree divisors, Euler product
-/

public section

namespace PaperLib.Nat

/-! ### Squarefree-Divisor Expansion and Euler Product Identities -/

section SquarefreeExpansion

private lemma totient_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).totient = ∏ p ∈ S, (p - 1) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert q T hq ih =>
    have hq_prime : q.Prime := hS q (Finset.mem_insert_self q T)
    have hT_prime : ∀ p ∈ T, p.Prime := fun p hp ↦ hS p (Finset.mem_insert_of_mem hp)
    have hcop : q.Coprime (∏ p ∈ T, p) := _root_.Nat.Coprime.prod_right fun p hp ↦
      (_root_.Nat.coprime_primes hq_prime (hT_prime p hp)).mpr fun h ↦ hq (h ▸ hp)
    rw [Finset.prod_insert hq, Finset.prod_insert hq, _root_.Nat.totient_mul hcop,
      _root_.Nat.totient_prime hq_prime, ih hT_prime]

private lemma cast_totient_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ((∏ p ∈ S, p).totient : ℝ) = ∏ p ∈ S, ((p : ℝ) - 1) := by
  rw [totient_prod_primes hS, _root_.Nat.cast_prod]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  simpa using _root_.Nat.cast_sub (R := ℝ) (hS p hp).one_le

/-- Exact squarefree-divisor expansion of Euler's totient ratio: for every nonzero natural
number `n`, `(n : ℝ) / (n.totient : ℝ) = ∑ d ∈ n.divisors, if Squarefree d then (d.totient : ℝ)⁻¹
else 0`. -/
theorem div_totient_eq_sum_squarefree_inv_totient {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) / (n.totient : ℝ) =
      ∑ d ∈ n.divisors, if Squarefree d then (d.totient : ℝ)⁻¹ else 0 := by
  rw [_root_.Nat.div_totient_eq_prod_primeFactors hn]
  have hfactor : ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) =
      ∏ p ∈ n.primeFactors, (1 + ((p : ℝ) - 1)⁻¹) := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (_root_.Nat.prime_of_mem_primeFactors hp).two_le
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hp1_ne]
    ring
  rw [hfactor, Finset.prod_one_add, ← Finset.sum_filter,
    _root_.Nat.sum_divisors_filter_squarefree hn]
  have hnorm : (UniqueFactorizationMonoid.normalizedFactors n).toFinset = n.primeFactors := by
    rw [_root_.Nat.factors_eq, List.toFinset_coe, _root_.Nat.toFinset_factors]
  rw [hnorm]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hS_sub : S ⊆ n.primeFactors := Finset.mem_powerset.mp hS
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp ↦ _root_.Nat.prime_of_mem_primeFactors (hS_sub hp)
  have hprod : S.val.prod = ∏ p ∈ S, p := Finset.prod_val S
  rw [hprod, cast_totient_prod_primes hS_prime, ← Finset.prod_inv_distrib]

/-- Euler product formula for `φ(n) / n`: for every nonzero natural number `n`,
`∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) = (n.totient : ℝ) / (n : ℝ)`. -/
theorem prod_primeFactors_one_sub_inv_eq_totient_div {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) = (n.totient : ℝ) / (n : ℝ) := by
  have hq := congr_arg (Rat.cast (K := ℝ)) (_root_.Nat.totient_eq_mul_prod_factors n)
  push_cast at hq
  have hn_ne : (n : ℝ) ≠ 0 := _root_.Nat.cast_ne_zero.mpr hn
  exact (eq_div_iff hn_ne).mpr (mul_comm (n : ℝ) _ ▸ hq.symm)

/-- Reciprocal Euler product formula for `n / φ(n)`: for every nonzero natural number `n`,
`(∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹))⁻¹ = (n : ℝ) / (n.totient : ℝ)`. -/
theorem inv_prod_primeFactors_one_sub_inv_eq_div_totient {n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹))⁻¹ = (n : ℝ) / (n.totient : ℝ) := by
  rw [prod_primeFactors_one_sub_inv_eq_totient_div hn, inv_div]

/-- Pointwise lower bound on the totient ratio: for every nonzero natural number `n`,
`1 ≤ (n : ℝ) / (n.totient : ℝ)`. -/
theorem one_le_div_totient {n : ℕ} (hn : n ≠ 0) :
    1 ≤ (n : ℝ) / (n.totient : ℝ) := by
  have htot_pos : (0 : ℝ) < (n.totient : ℝ) :=
    _root_.Nat.cast_pos.mpr (_root_.Nat.totient_pos.mpr (_root_.Nat.pos_of_ne_zero hn))
  rw [one_le_div htot_pos]
  exact_mod_cast _root_.Nat.totient_le n

end SquarefreeExpansion

/-! ### Moments of Euler's Totient Ratio -/

section Moments

/-- Explicit positive constant `exp(4 * k * 2 ^ k)` bounding the `k`-th moment of `n / φ(n)`. -/
@[expose] noncomputable def totientRatioMomentConst (k : ℕ) : ℝ :=
  Real.exp (4 * (k : ℝ) * 2 ^ k)

/-- Definitional unfolding of `PaperLib.Nat.totientRatioMomentConst`. -/
lemma totientRatioMomentConst_def (k : ℕ) :
    totientRatioMomentConst k = Real.exp (4 * (k : ℝ) * 2 ^ k) := rfl

/-- At `k = 0`, `PaperLib.Nat.totientRatioMomentConst 0 = 1`. -/
@[simp, grind =]
lemma totientRatioMomentConst_zero : totientRatioMomentConst 0 = 1 := by
  simp [totientRatioMomentConst_def]

/-- `PaperLib.Nat.totientRatioMomentConst k` is strictly positive for every `k : ℕ`. -/
lemma totientRatioMomentConst_pos (k : ℕ) : 0 < totientRatioMomentConst k := by
  rw [totientRatioMomentConst_def]
  exact Real.exp_pos _

private lemma lcm_prod_primes_eq_prod_biUnion {k : ℕ} (S : Fin k → Finset ℕ)
    (hS : ∀ i, ∀ p ∈ S i, p.Prime) :
    Finset.univ.lcm (fun i ↦ ∏ p ∈ S i, p) = ∏ p ∈ Finset.univ.biUnion S, p := by
  classical
  apply _root_.Nat.dvd_antisymm
  · refine Finset.lcm_dvd fun i _ ↦ ?_
    exact Finset.prod_dvd_prod_of_subset _ _ id
      (Finset.subset_biUnion_of_mem S (Finset.mem_univ i))
  · refine Finset.prod_primes_dvd _ (fun p hp ↦ ?_) fun p hp ↦ ?_
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
      exact (hS i p hi).prime
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.dvd_prod_of_mem _ hi).trans
        (Finset.dvd_lcm (f := fun j ↦ ∏ p ∈ S j, p) (Finset.mem_univ i))

private lemma card_filter_Icc_dvd_le (L N : ℕ) (hL : 0 < L) :
    (((Finset.Icc 1 N).filter fun n ↦ L ∣ n).card : ℝ) ≤ (N : ℝ) * (L : ℝ)⁻¹ := by
  have hcard : ((Finset.Icc 1 N).filter fun n ↦ L ∣ n).card ≤ (Finset.Icc 1 (N / L)).card := by
    refine Finset.card_le_card_of_injOn (fun n ↦ n / L)
      (fun n hn ↦ ?_) (fun n₁ hn₁ n₂ hn₂ hdiv ↦ ?_)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨_root_.Nat.div_pos (_root_.Nat.le_of_dvd hn.1.1 hn.2) hL,
        _root_.Nat.div_le_div_right hn.1.2⟩
    · simp only [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
      dsimp only at hdiv
      rw [← _root_.Nat.mul_div_cancel' hn₁.2, hdiv, _root_.Nat.mul_div_cancel' hn₂.2]
  rw [_root_.Nat.card_Icc, _root_.Nat.add_sub_cancel] at hcard
  have hdiv_le : ((N / L : ℕ) : ℝ) ≤ (N : ℝ) * (L : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (_root_.Nat.cast_pos.mpr hL)]
    exact_mod_cast (mul_comm (N / L) L ▸ _root_.Nat.mul_div_le N L)
  exact (_root_.Nat.cast_le.mpr hcard).trans hdiv_le

private lemma sum_Icc_div_totient_pow_eq_sum_pi (k N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) / (n.totient : ℝ)) ^ k =
      ∑ d ∈ Fintype.piFinset (fun _ : Fin k ↦ (Finset.Icc 1 N).filter Squarefree),
        (((Finset.Icc 1 N).filter fun n ↦ Finset.univ.lcm d ∣ n).card : ℝ) *
          ∏ i : Fin k, ((d i).totient : ℝ)⁻¹ := by
  classical
  let I : Finset (Fin k → ℕ) :=
    Fintype.piFinset fun _ : Fin k ↦ (Finset.Icc 1 N).filter Squarefree
  have hexpand : ∀ n ∈ Finset.Icc 1 N,
      ((n : ℝ) / (n.totient : ℝ)) ^ k =
        ∑ d ∈ I, if Finset.univ.lcm d ∣ n then ∏ i : Fin k, ((d i).totient : ℝ)⁻¹ else 0 := by
    intro n hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    have hn0 : n ≠ 0 := by omega
    rw [div_totient_eq_sum_squarefree_inv_totient hn0, ← Finset.sum_filter]
    have hpow : (∑ d ∈ n.divisors.filter Squarefree, (d.totient : ℝ)⁻¹) ^ k =
        ∑ d ∈ Fintype.piFinset (fun _ : Fin k ↦ n.divisors.filter Squarefree),
          ∏ i : Fin k, ((d i).totient : ℝ)⁻¹ := by
      rw [← Finset.prod_univ_sum (fun _ : Fin k ↦ n.divisors.filter Squarefree)
        (fun _ d ↦ (d.totient : ℝ)⁻¹)]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hpow, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d
    simp only [I, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
      _root_.Nat.mem_divisors, Finset.lcm_dvd_iff, Finset.mem_univ, forall_true_left]
    constructor
    · intro hd
      refine ⟨fun i ↦ ?_, fun i ↦ (hd i).1.1⟩
      exact ⟨⟨_root_.Nat.pos_of_dvd_of_pos (hd i).1.1 hn1,
        (_root_.Nat.le_of_dvd hn1 (hd i).1.1).trans hnN⟩, (hd i).2⟩
    · rintro ⟨hd_mem, hd_dvd⟩ i
      exact ⟨⟨hd_dvd i, hn0⟩, (hd_mem i).2⟩
  calc
    ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) / (n.totient : ℝ)) ^ k
      = ∑ n ∈ Finset.Icc 1 N,
          ∑ d ∈ I, if Finset.univ.lcm d ∣ n then ∏ i : Fin k, ((d i).totient : ℝ)⁻¹ else 0 :=
        Finset.sum_congr rfl hexpand
    _ = ∑ d ∈ I, ∑ n ∈ Finset.Icc 1 N,
          if Finset.univ.lcm d ∣ n then ∏ i : Fin k, ((d i).totient : ℝ)⁻¹ else 0 :=
        Finset.sum_comm
    _ = ∑ d ∈ I, (((Finset.Icc 1 N).filter fun n ↦ Finset.univ.lcm d ∣ n).card : ℝ) *
          ∏ i : Fin k, ((d i).totient : ℝ)⁻¹ := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private lemma prod_biUnion_ite_insert_inv {k : ℕ} (q : ℕ) (T : Fin k → Finset ℕ)
    (A : Finset (Fin k)) (hqT : ∀ i, q ∉ T i) :
    ∏ r ∈ Finset.univ.biUnion (fun i ↦ if i ∈ A then insert q (T i) else T i), (r : ℝ)⁻¹ =
      (if A = ∅ then 1 else (q : ℝ)⁻¹) * ∏ r ∈ Finset.univ.biUnion T, (r : ℝ)⁻¹ := by
  classical
  let ψ : Fin k → Finset ℕ := fun i ↦ if i ∈ A then insert q (T i) else T i
  have hq_biU : q ∉ Finset.univ.biUnion T := by
    intro hqU
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hqU
    exact hqT i hi
  split_ifs with hA
  · have hψ_eq : ψ = T := by
      ext i x
      simp [ψ, hA]
    rw [show Finset.univ.biUnion (fun i ↦ if i ∈ A then insert q (T i) else T i) =
      Finset.univ.biUnion T from congrArg Finset.univ.biUnion hψ_eq, one_mul]
  · have hbiU_eq : Finset.univ.biUnion ψ = insert q (Finset.univ.biUnion T) := by
      ext r
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert, ψ]
      constructor
      · rintro ⟨i, hi⟩
        split_ifs at hi
        · exact (Finset.mem_insert.mp hi).imp id fun h ↦ ⟨i, h⟩
        · exact Or.inr ⟨i, hi⟩
      · rintro (rfl | ⟨i, hi⟩)
        · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hA
          exact ⟨i₀, by simp [hi₀]⟩
        · refine ⟨i, ?_⟩
          split_ifs
          · exact Finset.mem_insert_of_mem hi
          · exact hi
    change ∏ r ∈ Finset.univ.biUnion ψ, (r : ℝ)⁻¹ = _
    rw [hbiU_eq, Finset.prod_insert hq_biU]

private lemma prod_coord_ite_insert_sub_one_inv {k : ℕ} (q : ℕ) (T : Fin k → Finset ℕ)
    (A : Finset (Fin k)) (hqT : ∀ i, q ∉ T i) :
    ∏ i : Fin k, ∏ r ∈ (if i ∈ A then insert q (T i) else T i), ((r : ℝ) - 1)⁻¹ =
      (((q : ℝ) - 1)⁻¹) ^ A.card * ∏ i : Fin k, ∏ r ∈ T i, ((r : ℝ) - 1)⁻¹ := by
  classical
  have hterm : ∀ i : Fin k,
      ∏ r ∈ (if i ∈ A then insert q (T i) else T i), ((r : ℝ) - 1)⁻¹ =
        (if i ∈ A then ((q : ℝ) - 1)⁻¹ else 1) * ∏ r ∈ T i, ((r : ℝ) - 1)⁻¹ := by
    intro i
    split_ifs
    · rw [Finset.prod_insert (hqT i)]
    · rw [one_mul]
  rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

private lemma sum_powerset_insert_weight_eq (k q : ℕ) :
    ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset,
        (if A = ∅ then 1 else (q : ℝ)⁻¹) * (((q : ℝ) - 1)⁻¹) ^ A.card =
      1 + (q : ℝ)⁻¹ * ((1 + ((q : ℝ) - 1)⁻¹) ^ k - 1) := by
  classical
  have hpow_eq : ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset,
      (((q : ℝ) - 1)⁻¹) ^ A.card = (1 + ((q : ℝ) - 1)⁻¹) ^ k := by
    have h1 := Finset.prod_one_add (s := (Finset.univ : Finset (Fin k)))
      (f := fun _ ↦ ((q : ℝ) - 1)⁻¹)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    exact h1.symm
  have hpow_split : ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset,
      (((q : ℝ) - 1)⁻¹) ^ A.card =
      1 + ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅,
        (((q : ℝ) - 1)⁻¹) ^ A.card := by
    rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset Finset.univ)]
    simp
  have herase : ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅,
      (((q : ℝ) - 1)⁻¹) ^ A.card = (1 + ((q : ℝ) - 1)⁻¹) ^ k - 1 := by
    linarith
  rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset Finset.univ)]
  have h0 : (if (∅ : Finset (Fin k)) = ∅ then (1 : ℝ) else (q : ℝ)⁻¹) *
      (((q : ℝ) - 1)⁻¹) ^ (∅ : Finset (Fin k)).card = 1 := by
    simp
  have hrest : ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅,
        (if A = ∅ then (1 : ℝ) else (q : ℝ)⁻¹) * (((q : ℝ) - 1)⁻¹) ^ A.card =
      (q : ℝ)⁻¹ * ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅,
        (((q : ℝ) - 1)⁻¹) ^ A.card := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hAne : A ≠ ∅ := (Finset.mem_erase.mp hA).1
    simp [hAne]
  rw [h0, hrest, herase]

private lemma sum_pi_powerset_insert (k : ℕ) (q : ℕ) (Q : Finset ℕ) (hqQ : q ∉ Q) :
    ∑ S ∈ Fintype.piFinset (fun _ : Fin k ↦ (insert q Q).powerset),
        (∏ p ∈ Finset.univ.biUnion S, (p : ℝ)⁻¹) *
          ∏ i : Fin k, ∏ p ∈ S i, ((p : ℝ) - 1)⁻¹ =
      (1 + (q : ℝ)⁻¹ * ((1 + ((q : ℝ) - 1)⁻¹) ^ k - 1)) *
        ∑ T ∈ Fintype.piFinset (fun _ : Fin k ↦ Q.powerset),
          (∏ p ∈ Finset.univ.biUnion T, (p : ℝ)⁻¹) *
            ∏ i : Fin k, ∏ p ∈ T i, ((p : ℝ) - 1)⁻¹ := by
  classical
  let Dom := (Fintype.piFinset fun _ : Fin k ↦ Q.powerset) ×ˢ
    (Finset.univ : Finset (Fin k)).powerset
  let ψ : (Fin k → Finset ℕ) × Finset (Fin k) → (Fin k → Finset ℕ) :=
    fun p i ↦ if i ∈ p.2 then insert q (p.1 i) else p.1 i
  let weightA : Finset (Fin k) → ℝ :=
    fun A ↦ (if A = ∅ then 1 else (q : ℝ)⁻¹) * (((q : ℝ) - 1)⁻¹) ^ A.card
  let weightT : (Fin k → Finset ℕ) → ℝ :=
    fun T ↦ (∏ p ∈ Finset.univ.biUnion T, (p : ℝ)⁻¹) *
      ∏ i : Fin k, ∏ p ∈ T i, ((p : ℝ) - 1)⁻¹
  -- Step 1: Partition the k-tuple sum by the active coordinate set `{i | q ∈ S i}`.
  have hsplit : ∑ S ∈ Fintype.piFinset (fun _ : Fin k ↦ (insert q Q).powerset), weightT S =
      ∑ p ∈ Dom, weightA p.2 * weightT p.1 := by
    refine (Finset.sum_bij (fun p _ ↦ ψ p) ?_ ?_ ?_ ?_).symm
    · intro p hp
      obtain ⟨hT, _⟩ := Finset.mem_product.mp hp
      rw [Fintype.mem_piFinset] at hT ⊢
      intro i
      simp only [Finset.mem_powerset] at hT ⊢
      dsimp only [ψ]
      split_ifs
      · exact Finset.insert_subset_insert q (hT i)
      · exact (hT i).trans (Finset.subset_insert q Q)
    · intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨hT₁, _⟩ := Finset.mem_product.mp hp₁
      obtain ⟨hT₂, _⟩ := Finset.mem_product.mp hp₂
      rw [Fintype.mem_piFinset] at hT₁ hT₂
      have hq₁ : ∀ i, q ∉ p₁.1 i := fun i hqi ↦ hqQ (Finset.mem_powerset.mp (hT₁ i) hqi)
      have hq₂ : ∀ i, q ∉ p₂.1 i := fun i hqi ↦ hqQ (Finset.mem_powerset.mp (hT₂ i) hqi)
      have hA : p₁.2 = p₂.2 := by
        ext i
        have hmem : q ∈ ψ p₁ i ↔ q ∈ ψ p₂ i := by rw [heq]
        dsimp only [ψ] at hmem
        by_cases h1 : i ∈ p₁.2 <;> by_cases h2 : i ∈ p₂.2 <;>
          simp [h1, h2, hq₁ i, hq₂ i] at hmem ⊢
      have hT : p₁.1 = p₂.1 := by
        ext i x
        have hfun : (ψ p₁ i).erase q = (ψ p₂ i).erase q := by rw [heq]
        dsimp only [ψ] at hfun
        have hx₁ : (if i ∈ p₁.2 then insert q (p₁.1 i) else p₁.1 i).erase q = p₁.1 i := by
          split_ifs
          · exact Finset.erase_insert (hq₁ i)
          · exact Finset.erase_eq_of_notMem (hq₁ i)
        have hx₂ : (if i ∈ p₂.2 then insert q (p₂.1 i) else p₂.1 i).erase q = p₂.1 i := by
          split_ifs
          · exact Finset.erase_insert (hq₂ i)
          · exact Finset.erase_eq_of_notMem (hq₂ i)
        rw [hx₁, hx₂] at hfun
        rw [hfun]
      exact Prod.ext hT hA
    · intro S hS
      rw [Fintype.mem_piFinset] at hS
      refine ⟨(fun i ↦ (S i).erase q, Finset.univ.filter fun i ↦ q ∈ S i), ?_, ?_⟩
      · refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_,
          Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
        rw [Finset.mem_powerset]
        intro x hx
        have hxS := Finset.mem_erase.mp hx
        exact (Finset.mem_insert.mp (Finset.mem_powerset.mp (hS i) hxS.2)).resolve_left hxS.1
      · ext i x
        dsimp only [ψ]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hqS
        · rw [Finset.insert_erase hqS]
        · rw [Finset.erase_eq_of_notMem hqS]
    · intro p hp
      obtain ⟨hT, _⟩ := Finset.mem_product.mp hp
      rw [Fintype.mem_piFinset] at hT
      have hqT : ∀ i, q ∉ p.1 i := fun i hqi ↦ hqQ (Finset.mem_powerset.mp (hT i) hqi)
      dsimp only [weightA, weightT, ψ]
      rw [prod_biUnion_ite_insert_inv q p.1 p.2 hqT,
        prod_coord_ite_insert_sub_one_inv q p.1 p.2 hqT]
      ring
  -- Step 2: Factor the product sum over `Dom = T-tuples ×ˢ active-subsets` and sum over `A`.
  calc
    ∑ S ∈ Fintype.piFinset (fun _ : Fin k ↦ (insert q Q).powerset), weightT S
      = ∑ p ∈ Dom, weightA p.2 * weightT p.1 := hsplit
    _ = (∑ T ∈ Fintype.piFinset (fun _ : Fin k ↦ Q.powerset), weightT T) *
          (∑ A ∈ (Finset.univ : Finset (Fin k)).powerset, weightA A) := by
        dsimp only [Dom]
        rw [Finset.sum_product, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr rfl fun A _ ↦ mul_comm _ _
    _ = (1 + (q : ℝ)⁻¹ * ((1 + ((q : ℝ) - 1)⁻¹) ^ k - 1)) *
          ∑ T ∈ Fintype.piFinset (fun _ : Fin k ↦ Q.powerset), weightT T := by
        rw [sum_powerset_insert_weight_eq, mul_comm]

private lemma sum_pi_powerset_prod_eq_prod (k : ℕ) (P : Finset ℕ) :
    ∑ S ∈ Fintype.piFinset (fun _ : Fin k ↦ P.powerset),
        (∏ p ∈ Finset.univ.biUnion S, (p : ℝ)⁻¹) *
          ∏ i : Fin k, ∏ p ∈ S i, ((p : ℝ) - 1)⁻¹ =
      ∏ p ∈ P, (1 + (p : ℝ)⁻¹ * ((1 + ((p : ℝ) - 1)⁻¹) ^ k - 1)) := by
  classical
  induction P using Finset.induction with
  | empty =>
    simp only [Finset.powerset_empty, Finset.prod_empty]
    have hpi : Fintype.piFinset (fun _ : Fin k ↦ ({∅} : Finset (Finset ℕ))) =
        {fun _ : Fin k ↦ (∅ : Finset ℕ)} := by
      ext S
      simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun h ↦ funext h, fun h i ↦ congrFun h i⟩
    have hbiu : (Finset.univ.biUnion fun _ : Fin k ↦ (∅ : Finset ℕ)) = ∅ := by
      ext x
      simp
    simp [hpi, hbiu]
  | @insert q Q hqQ ih =>
    rw [Finset.prod_insert hqQ, sum_pi_powerset_insert k q Q hqQ, ih]

private lemma sum_Icc_inv_sq_le_two (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ ^ 2 ≤ 2 := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  · have htele : ∀ n : ℕ, 1 ≤ n →
        ∑ a ∈ Finset.Icc 1 n, (a : ℝ)⁻¹ ^ 2 ≤ 2 - (n : ℝ)⁻¹ := by
      intro n hn
      induction n, hn using _root_.Nat.le_induction with
      | base => norm_num
      | succ r hr ihr =>
        have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hr_pos : (0 : ℝ) < r := _root_.Nat.cast_pos.mpr hr
        have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
        have hdiff : (r : ℝ)⁻¹ - ((r + 1 : ℕ) : ℝ)⁻¹ =
            ((r : ℝ) * ((r + 1 : ℕ) : ℝ))⁻¹ := by
          push_cast
          field_simp [hr_pos.ne']
          ring
        have hstep : (((r + 1 : ℕ) : ℝ)⁻¹) ^ 2 ≤ (r : ℝ)⁻¹ - ((r + 1 : ℕ) : ℝ)⁻¹ := by
          rw [hdiff, inv_pow]
          exact inv_anti₀ (mul_pos hr_pos hr1_pos) (by push_cast; nlinarith)
        linarith
    have hbound := htele N (_root_.Nat.one_le_iff_ne_zero.mpr hN0)
    have hpos : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
    linarith

private lemma prod_prime_euler_factor_le_exp (k : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hsum2 : ∑ p ∈ P, (p : ℝ)⁻¹ ^ 2 ≤ 2) :
    ∏ p ∈ P, (1 + (p : ℝ)⁻¹ * ((1 + ((p : ℝ) - 1)⁻¹) ^ k - 1)) ≤
      totientRatioMomentConst k := by
  -- Step 1: Bound each local Euler factor by `exp ((2 * k * 2^k) / p^2)`.
  have hfactor : ∀ p ∈ P,
      1 + (p : ℝ)⁻¹ * ((1 + ((p : ℝ) - 1)⁻¹) ^ k - 1) ≤
        Real.exp ((2 * (k : ℝ) * 2 ^ k) * (p : ℝ)⁻¹ ^ 2) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
    have hp1_ge1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by linarith
    let x : ℝ := ((p : ℝ) - 1)⁻¹
    have hx_pos : 0 < x := inv_pos.mpr (by linarith)
    have hx_le1 : x ≤ 1 := inv_le_one_of_one_le₀ hp1_ge1
    have hgeom : (1 + x) ^ k - 1 = x * ∑ j ∈ Finset.range k, (1 + x) ^ j := by
      have hgs := mul_geom_sum (1 + x) k
      have hsub : (1 + x) - 1 = x := by ring
      rw [hsub] at hgs
      exact hgs.symm
    have hsum_le : ∑ j ∈ Finset.range k, (1 + x) ^ j ≤ (k : ℝ) * 2 ^ k := by
      calc
        ∑ j ∈ Finset.range k, (1 + x) ^ j
          ≤ ∑ _ ∈ Finset.range k, (2 : ℝ) ^ k := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have h1x_le2 : 1 + x ≤ 2 := by linarith
            calc
              (1 + x) ^ j ≤ (2 : ℝ) ^ j := pow_le_pow_left₀ (by linarith) h1x_le2 j
              _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ one_le_two (Finset.mem_range.mp hj).le
        _ = (k : ℝ) * 2 ^ k := by simp
    have hpow_le : (1 + x) ^ k - 1 ≤ x * ((k : ℝ) * 2 ^ k) := by
      rw [hgeom]
      exact mul_le_mul_of_nonneg_left hsum_le hx_pos.le
    have hx_le_two_inv : x ≤ 2 * (p : ℝ)⁻¹ := by
      dsimp only [x]
      rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    have hmul_le : (p : ℝ)⁻¹ * ((1 + x) ^ k - 1) ≤ (2 * (k : ℝ) * 2 ^ k) * (p : ℝ)⁻¹ ^ 2 := by
      calc
        (p : ℝ)⁻¹ * ((1 + x) ^ k - 1)
          ≤ (p : ℝ)⁻¹ * (x * ((k : ℝ) * 2 ^ k)) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ ≤ (p : ℝ)⁻¹ * (2 * (p : ℝ)⁻¹ * ((k : ℝ) * 2 ^ k)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right hx_le_two_inv (by positivity)
        _ = (2 * (k : ℝ) * 2 ^ k) * (p : ℝ)⁻¹ ^ 2 := by ring
    have hexp := Real.add_one_le_exp ((2 * (k : ℝ) * 2 ^ k) * (p : ℝ)⁻¹ ^ 2)
    linarith
  have hnonneg : ∀ p ∈ P, 0 ≤ 1 + (p : ℝ)⁻¹ * ((1 + ((p : ℝ) - 1)⁻¹) ^ k - 1) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
    have hx_nn : 0 ≤ ((p : ℝ) - 1)⁻¹ := inv_nonneg.mpr (by linarith)
    have h1_le : 1 ≤ (1 + ((p : ℝ) - 1)⁻¹) ^ k := one_le_pow₀ (by linarith)
    have hmul_nn : 0 ≤ (p : ℝ)⁻¹ * ((1 + ((p : ℝ) - 1)⁻¹) ^ k - 1) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr h1_le)
    linarith
  -- Step 2: Multiply the exponential bounds and apply `∑ p ∈ P, p⁻² ≤ 2`.
  calc
    ∏ p ∈ P, (1 + (p : ℝ)⁻¹ * ((1 + ((p : ℝ) - 1)⁻¹) ^ k - 1))
      ≤ ∏ p ∈ P, Real.exp ((2 * (k : ℝ) * 2 ^ k) * (p : ℝ)⁻¹ ^ 2) :=
        Finset.prod_le_prod₀ hnonneg hfactor
    _ = Real.exp (∑ p ∈ P, (2 * (k : ℝ) * 2 ^ k) * (p : ℝ)⁻¹ ^ 2) :=
        (Real.exp_sum _ _).symm
    _ = Real.exp ((2 * (k : ℝ) * 2 ^ k) * ∑ p ∈ P, (p : ℝ)⁻¹ ^ 2) := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp ((2 * (k : ℝ) * 2 ^ k) * 2) := by
        refine Real.exp_le_exp.mpr ?_
        exact mul_le_mul_of_nonneg_left hsum2 (by positivity)
    _ = totientRatioMomentConst k := by
        rw [totientRatioMomentConst_def]
        congr 1
        ring

/-- Explicit linear-growth upper bound for integer moments of Euler's totient ratio over
`Finset.Icc 1 N`: for all `k, N : ℕ`,
`∑ n ∈ Finset.Icc 1 N, ((n : ℝ) / (n.totient : ℝ)) ^ k ≤ totientRatioMomentConst k * (N : ℝ)`. -/
theorem sum_Icc_div_totient_pow_le_nat (k N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) / (n.totient : ℝ)) ^ k ≤
      totientRatioMomentConst k * (N : ℝ) := by
  let D : Finset (Fin k → ℕ) :=
    Fintype.piFinset fun _ : Fin k ↦ (Finset.Icc 1 N).filter Squarefree
  let P : Finset ℕ := (Finset.Icc 1 N).filter _root_.Nat.Prime
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp ↦ (Finset.mem_filter.mp hp).2
  -- Step 1: Expand over squarefree divisor tuples and bound multiple counts by `N / lcm d`.
  have h1 : ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) / (n.totient : ℝ)) ^ k ≤
      (N : ℝ) * ∑ d ∈ D,
        ((Finset.univ.lcm d : ℕ) : ℝ)⁻¹ * ∏ i : Fin k, ((d i).totient : ℝ)⁻¹ := by
    rw [sum_Icc_div_totient_pow_eq_sum_pi k N, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd_pos : ∀ i, 0 < d i := fun i ↦
      (Finset.mem_Icc.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hd i)).1).1
    have hlcm_pos : 0 < Finset.univ.lcm d :=
      _root_.Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i _ ↦ (hd_pos i).ne')
    have hprod_nn : 0 ≤ ∏ i : Fin k, ((d i).totient : ℝ)⁻¹ :=
      Finset.prod_nonneg fun _ _ ↦ by positivity
    calc
      (((Finset.Icc 1 N).filter fun n ↦ Finset.univ.lcm d ∣ n).card : ℝ) *
          ∏ i : Fin k, ((d i).totient : ℝ)⁻¹
        ≤ ((N : ℝ) * ((Finset.univ.lcm d : ℕ) : ℝ)⁻¹) *
            ∏ i : Fin k, ((d i).totient : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (card_filter_Icc_dvd_le (Finset.univ.lcm d) N hlcm_pos)
            hprod_nn
      _ = (N : ℝ) *
            (((Finset.univ.lcm d : ℕ) : ℝ)⁻¹ * ∏ i : Fin k, ((d i).totient : ℝ)⁻¹) :=
          mul_assoc _ _ _
  -- Step 2: Embed squarefree tuples into tuples of subsets of `P` via `d ↦ (d ·).primeFactors`.
  let pfMap : (Fin k → ℕ) → (Fin k → Finset ℕ) := fun d i ↦ (d i).primeFactors
  have hpf_maps : ∀ d ∈ D, pfMap d ∈ Fintype.piFinset (fun _ : Fin k ↦ P.powerset) := by
    intro d hd
    rw [Fintype.mem_piFinset] at hd ⊢
    intro i
    rw [Finset.mem_powerset]
    intro p hp
    have hd_mem := Finset.mem_filter.mp (hd i)
    have hd_Icc := Finset.mem_Icc.mp hd_mem.1
    have hp_prime := _root_.Nat.prime_of_mem_primeFactors hp
    have hp_dvd := _root_.Nat.dvd_of_mem_primeFactors hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.pos,
      (_root_.Nat.le_of_dvd hd_Icc.1 hp_dvd).trans hd_Icc.2⟩, hp_prime⟩
  have hpf_inj : Set.InjOn pfMap D := by
    intro d₁ hd₁ d₂ hd₂ heq
    rw [Finset.mem_coe, Fintype.mem_piFinset] at hd₁ hd₂
    ext i
    have hsq₁ : Squarefree (d₁ i) := (Finset.mem_filter.mp (hd₁ i)).2
    have hsq₂ : Squarefree (d₂ i) := (Finset.mem_filter.mp (hd₂ i)).2
    have hpf : (d₁ i).primeFactors = (d₂ i).primeFactors := congrFun heq i
    rw [← _root_.Nat.prod_primeFactors_of_squarefree hsq₁, hpf,
      _root_.Nat.prod_primeFactors_of_squarefree hsq₂]
  have hpf_term : ∀ d ∈ D,
      ((Finset.univ.lcm d : ℕ) : ℝ)⁻¹ * ∏ i : Fin k, ((d i).totient : ℝ)⁻¹ =
        (∏ p ∈ Finset.univ.biUnion (pfMap d), (p : ℝ)⁻¹) *
          ∏ i : Fin k, ∏ p ∈ pfMap d i, ((p : ℝ) - 1)⁻¹ := by
    intro d hd
    rw [Fintype.mem_piFinset] at hd
    have hd_eq : ∀ i, d i = ∏ p ∈ pfMap d i, p := fun i ↦
      (_root_.Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp (hd i)).2).symm
    have hlcm_eq : Finset.univ.lcm d = ∏ p ∈ Finset.univ.biUnion (pfMap d), p := by
      have hfun : d = fun i ↦ ∏ p ∈ pfMap d i, p := funext hd_eq
      conv_lhs => rw [hfun]
      exact lcm_prod_primes_eq_prod_biUnion (pfMap d) fun i p hp ↦
        _root_.Nat.prime_of_mem_primeFactors hp
    have htot_eq : ∀ i, ((d i).totient : ℝ)⁻¹ = ∏ p ∈ pfMap d i, ((p : ℝ) - 1)⁻¹ := by
      intro i
      have hS_prime : ∀ p ∈ pfMap d i, p.Prime :=
        fun p hp ↦ _root_.Nat.prime_of_mem_primeFactors hp
      conv_lhs => rw [hd_eq i]
      rw [cast_totient_prod_primes hS_prime, Finset.prod_inv_distrib]
    rw [hlcm_eq, _root_.Nat.cast_prod, ← Finset.prod_inv_distrib]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ htot_eq i
  have h2 : ∑ d ∈ D, ((Finset.univ.lcm d : ℕ) : ℝ)⁻¹ * ∏ i : Fin k, ((d i).totient : ℝ)⁻¹ ≤
      ∑ S ∈ Fintype.piFinset (fun _ : Fin k ↦ P.powerset),
        (∏ p ∈ Finset.univ.biUnion S, (p : ℝ)⁻¹) *
          ∏ i : Fin k, ∏ p ∈ S i, ((p : ℝ) - 1)⁻¹ := by
    calc
      ∑ d ∈ D, ((Finset.univ.lcm d : ℕ) : ℝ)⁻¹ * ∏ i : Fin k, ((d i).totient : ℝ)⁻¹
        = ∑ d ∈ D, (∏ p ∈ Finset.univ.biUnion (pfMap d), (p : ℝ)⁻¹) *
            ∏ i : Fin k, ∏ p ∈ pfMap d i, ((p : ℝ) - 1)⁻¹ :=
          Finset.sum_congr rfl hpf_term
      _ = ∑ S ∈ D.image pfMap, (∏ p ∈ Finset.univ.biUnion S, (p : ℝ)⁻¹) *
            ∏ i : Fin k, ∏ p ∈ S i, ((p : ℝ) - 1)⁻¹ :=
          (Finset.sum_image (f := fun S : Fin k → Finset ℕ ↦
            (∏ p ∈ Finset.univ.biUnion S, (p : ℝ)⁻¹) *
              ∏ i : Fin k, ∏ p ∈ S i, ((p : ℝ) - 1)⁻¹)
            (fun d₁ hd₁ d₂ hd₂ heq ↦ hpf_inj hd₁ hd₂ heq)).symm
      _ ≤ ∑ S ∈ Fintype.piFinset (fun _ : Fin k ↦ P.powerset),
            (∏ p ∈ Finset.univ.biUnion S, (p : ℝ)⁻¹) *
              ∏ i : Fin k, ∏ p ∈ S i, ((p : ℝ) - 1)⁻¹ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun S hS _ ↦ ?_
          · intro S hS
            obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hS
            exact hpf_maps d hd
          · refine mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)
              (Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun p hp ↦ ?_)
            have hpP : p ∈ P :=
              Finset.mem_powerset.mp ((Fintype.mem_piFinset.mp hS) i) hp
            have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP_prime p hpP).two_le
            exact inv_nonneg.mpr (by linarith)
  -- Step 3: Factor the subset sum into a finite Euler product and apply the exponential bound.
  have hsum2 : ∑ p ∈ P, (p : ℝ)⁻¹ ^ 2 ≤ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
      by positivity).trans (sum_Icc_inv_sq_le_two N)
  have h3 : ∑ S ∈ Fintype.piFinset (fun _ : Fin k ↦ P.powerset),
        (∏ p ∈ Finset.univ.biUnion S, (p : ℝ)⁻¹) *
          ∏ i : Fin k, ∏ p ∈ S i, ((p : ℝ) - 1)⁻¹ ≤ totientRatioMomentConst k := by
    rw [sum_pi_powerset_prod_eq_prod]
    exact prod_prime_euler_factor_le_exp k P hP_prime hsum2
  calc
    ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) / (n.totient : ℝ)) ^ k
      ≤ (N : ℝ) * ∑ d ∈ D,
          ((Finset.univ.lcm d : ℕ) : ℝ)⁻¹ * ∏ i : Fin k, ((d i).totient : ℝ)⁻¹ := h1
    _ ≤ (N : ℝ) * totientRatioMomentConst k :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (_root_.Nat.cast_nonneg N)
    _ = totientRatioMomentConst k * (N : ℝ) := mul_comm _ _

/-- Linear-growth bound for integer moments of Euler's totient ratio over `Finset.Icc 1 N`:
for every `k : ℕ`, there exists `C > 0` such that for all `N : ℕ`,
`∑ n ∈ Finset.Icc 1 N, ((n : ℝ) / (n.totient : ℝ)) ^ k ≤ C * (N : ℝ)`. -/
theorem exists_const_sum_Icc_div_totient_pow_le_nat (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) / (n.totient : ℝ)) ^ k ≤ C * (N : ℝ) :=
  ⟨totientRatioMomentConst k, totientRatioMomentConst_pos k,
    fun N ↦ sum_Icc_div_totient_pow_le_nat k N⟩

/-- Explicit real-cutoff linear-growth bound for integer moments of Euler's totient ratio:
for every `k : ℕ` and `X : ℝ` with `1 ≤ X`,
`∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((n : ℝ) / (n.totient : ℝ)) ^ k ≤ totientRatioMomentConst k * X`. -/
theorem sum_Icc_div_totient_pow_le (k : ℕ) {X : ℝ} (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((n : ℝ) / (n.totient : ℝ)) ^ k ≤
      totientRatioMomentConst k * X := by
  calc
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((n : ℝ) / (n.totient : ℝ)) ^ k
      ≤ totientRatioMomentConst k * (⌊X⌋₊ : ℝ) :=
        sum_Icc_div_totient_pow_le_nat k ⌊X⌋₊
    _ ≤ totientRatioMomentConst k * X :=
        mul_le_mul_of_nonneg_left (_root_.Nat.floor_le (zero_le_one.trans hX))
          (totientRatioMomentConst_pos k).le

/-- Real-cutoff linear-growth bound for integer moments of Euler's totient ratio:
for every `k : ℕ`, there exists `C > 0` such that for all `X : ℝ` with `1 ≤ X`,
`∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((n : ℝ) / (n.totient : ℝ)) ^ k ≤ C * X`. -/
theorem exists_const_sum_Icc_div_totient_pow_le (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((n : ℝ) / (n.totient : ℝ)) ^ k ≤ C * X :=
  ⟨totientRatioMomentConst k, totientRatioMomentConst_pos k,
    fun _ hX ↦ sum_Icc_div_totient_pow_le k hX⟩

/-- Symmetric integer-interval moment bound for Euler's totient ratio: for every `k : ℕ`,
there exists `C > 0` such that for all `A : ℕ`,
`∑ a ∈ (Finset.Icc (-(A : ℤ)) A).filter (· ≠ 0), ((a.natAbs : ℝ) / (a.natAbs.totient : ℝ)) ^ k ≤
C * (A : ℝ)`. -/
theorem exists_const_sum_Icc_int_div_totient_pow_le (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℕ,
      ∑ a ∈ (Finset.Icc (-(A : ℤ)) A).filter (· ≠ 0),
          ((a.natAbs : ℝ) / (a.natAbs.totient : ℝ)) ^ k ≤
        C * (A : ℝ) := by
  refine ⟨2 * totientRatioMomentConst k,
    mul_pos two_pos (totientRatioMomentConst_pos k), fun A ↦ ?_⟩
  let f : ℕ → ℝ := fun n ↦ ((n : ℝ) / (n.totient : ℝ)) ^ k
  -- Step 1: Partition nonzero integers in `[-A, A]` into positive and negative copies of `[1, A]`.
  have hpart : (Finset.Icc (-(A : ℤ)) A).filter (· ≠ 0) =
      (Finset.Icc 1 A).image (fun n : ℕ ↦ (n : ℤ)) ∪
        (Finset.Icc 1 A).image (fun n : ℕ ↦ -(n : ℤ)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, ha0⟩
      rcases lt_trichotomy a 0 with hneg | rfl | hpos
      · refine Or.inr ⟨a.natAbs, ⟨?_, ?_⟩, ?_⟩ <;> omega
      · exact False.elim (ha0 rfl)
      · refine Or.inl ⟨a.natAbs, ⟨?_, ?_⟩, ?_⟩ <;> omega
    · rintro (⟨n, ⟨hn1, hnA⟩, rfl⟩ | ⟨n, ⟨hn1, hnA⟩, rfl⟩) <;> refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega
  have hdisj : Disjoint ((Finset.Icc 1 A).image (fun n : ℕ ↦ (n : ℤ)))
      ((Finset.Icc 1 A).image (fun n : ℕ ↦ -(n : ℤ))) := by
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    obtain ⟨n₁, hn₁, rfl⟩ := Finset.mem_image.mp ha₁
    obtain ⟨n₂, hn₂, heq⟩ := Finset.mem_image.mp ha₂
    simp only [Finset.mem_Icc] at hn₁ hn₂
    omega
  -- Step 2: Double the positive-interval sum and apply `sum_Icc_div_totient_pow_le_nat`.
  have hsum_eq : ∑ a ∈ (Finset.Icc (-(A : ℤ)) A).filter (· ≠ 0), f a.natAbs =
      2 * ∑ n ∈ Finset.Icc 1 A, f n := by
    rw [hpart, Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h ↦ Int.natCast_inj.mp h),
      Finset.sum_image (fun _ _ _ _ h ↦ Int.natCast_inj.mp (neg_inj.mp h))]
    simp only [Int.natAbs_natCast, Int.natAbs_neg]
    ring
  calc
    ∑ a ∈ (Finset.Icc (-(A : ℤ)) A).filter (· ≠ 0), f a.natAbs
      = 2 * ∑ n ∈ Finset.Icc 1 A, f n := hsum_eq
    _ ≤ 2 * (totientRatioMomentConst k * (A : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_Icc_div_totient_pow_le_nat k A) zero_le_two
    _ = (2 * totientRatioMomentConst k) * (A : ℝ) := by ring

/-- Real-exponent moment bound over `Finset.Icc 1 N`: for every `s : ℝ`, there exists `C > 0`
such that for all `N : ℕ`,
`∑ n ∈ Finset.Icc 1 N, ((n : ℝ) / (n.totient : ℝ)) ^ s ≤ C * (N : ℝ)`. -/
theorem exists_const_sum_Icc_div_totient_rpow_le_nat (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) / (n.totient : ℝ)) ^ s ≤ C * (N : ℝ) := by
  refine ⟨totientRatioMomentConst ⌈s⌉₊, totientRatioMomentConst_pos ⌈s⌉₊, fun N ↦ ?_⟩
  have hle : ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) / (n.totient : ℝ)) ^ s ≤
      ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) / (n.totient : ℝ)) ^ ⌈s⌉₊ := by
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by have hn1 := (Finset.mem_Icc.mp hn).1; omega
    have h1 : 1 ≤ (n : ℝ) / (n.totient : ℝ) := one_le_div_totient hn0
    calc
      ((n : ℝ) / (n.totient : ℝ)) ^ s
        ≤ ((n : ℝ) / (n.totient : ℝ)) ^ (⌈s⌉₊ : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 (_root_.Nat.le_ceil s)
      _ = ((n : ℝ) / (n.totient : ℝ)) ^ ⌈s⌉₊ := Real.rpow_natCast _ _
  exact hle.trans (sum_Icc_div_totient_pow_le_nat ⌈s⌉₊ N)

/-- Real-cutoff and real-exponent moment bound: for every `s : ℝ`, there exists `C > 0` such that
for all `X : ℝ` with `1 ≤ X`,
`∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((n : ℝ) / (n.totient : ℝ)) ^ s ≤ C * X`. -/
theorem exists_const_sum_Icc_div_totient_rpow_le (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((n : ℝ) / (n.totient : ℝ)) ^ s ≤ C * X := by
  obtain ⟨C, hC_pos, hC⟩ := exists_const_sum_Icc_div_totient_rpow_le_nat s
  refine ⟨C, hC_pos, fun X hX ↦ ?_⟩
  calc
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((n : ℝ) / (n.totient : ℝ)) ^ s
      ≤ C * (⌊X⌋₊ : ℝ) := hC ⌊X⌋₊
    _ ≤ C * X :=
        mul_le_mul_of_nonneg_left (_root_.Nat.floor_le (zero_le_one.trans hX)) hC_pos.le

end Moments

/-! ### Concrete Witnesses -/

section Witnesses

private lemma sum_Icc_one_three {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ n ∈ Finset.Icc 1 3, f n = f 1 + f 2 + f 3 := by
  rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
    Finset.Icc_self, Finset.sum_singleton]

private lemma totient_one_two_three :
    (1 : ℕ).totient = 1 ∧ (2 : ℕ).totient = 1 ∧ (3 : ℕ).totient = 2 := by
  decide

/-- Concrete evaluation at `n = 6`: `(6 : ℝ) / ((6 : ℕ).totient : ℝ) = 3`. -/
theorem div_totient_six : (6 : ℝ) / ((6 : ℕ).totient : ℝ) = 3 := by
  have htot : (6 : ℕ).totient = 2 := by decide
  rw [htot]
  norm_num

/-- Concrete first-moment witness at `N = 6`:
`∑ n ∈ Finset.Icc 1 6, (n : ℝ) / (n.totient : ℝ) = 43 / 4`. -/
theorem totientRatioMoment_six :
    ∑ n ∈ Finset.Icc (1 : ℕ) 6, (n : ℝ) / (n.totient : ℝ) = 43 / 4 := by
  have h456 : (4 : ℕ).totient = 2 ∧ (5 : ℕ).totient = 4 ∧ (6 : ℕ).totient = 2 := by decide
  rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
    Finset.sum_Icc_succ_top (by omega), sum_Icc_one_three, totient_one_two_three.1,
    totient_one_two_three.2.1, totient_one_two_three.2.2, h456.1, h456.2.1, h456.2.2]
  norm_num

/-- Concrete first-moment witness at `N = 3`:
`∑ n ∈ Finset.Icc 1 3, (n : ℝ) / (n.totient : ℝ) = 9 / 2`. -/
theorem sum_Icc_div_totient_three :
    ∑ n ∈ Finset.Icc (1 : ℕ) 3, (n : ℝ) / (n.totient : ℝ) = 9 / 2 := by
  rw [sum_Icc_one_three, totient_one_two_three.1, totient_one_two_three.2.1,
    totient_one_two_three.2.2]
  norm_num

/-- Concrete second-moment witness at `N = 3`:
`∑ n ∈ Finset.Icc 1 3, ((n : ℝ) / (n.totient : ℝ)) ^ 2 = 29 / 4`. -/
theorem sum_Icc_div_totient_sq_three :
    ∑ n ∈ Finset.Icc (1 : ℕ) 3, ((n : ℝ) / (n.totient : ℝ)) ^ 2 = 29 / 4 := by
  rw [sum_Icc_one_three, totient_one_two_three.1, totient_one_two_three.2.1,
    totient_one_two_three.2.2]
  norm_num

/-- Concrete symmetric integer-interval witness at `A = 3`:
`∑ a ∈ (Finset.Icc (-(3 : ℤ)) 3).filter (· ≠ 0), (a.natAbs : ℝ) / (a.natAbs.totient : ℝ) = 9`. -/
theorem sum_Icc_int_div_totient_three :
    ∑ a ∈ (Finset.Icc (-(3 : ℤ)) 3).filter (· ≠ 0),
        (a.natAbs : ℝ) / (a.natAbs.totient : ℝ) = 9 := by
  have hflt : (Finset.Icc (-(3 : ℤ)) 3).filter (· ≠ 0) = {-3, -2, -1, 1, 2, 3} := by decide
  rw [hflt, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  norm_num
  rw [totient_one_two_three.2.2]
  norm_num

/-- Domain-guard witness at `n = 0` showing that `n ≠ 0` is essential in
`PaperLib.Nat.inv_prod_primeFactors_one_sub_inv_eq_div_totient`: at `n = 0`, the Euler product
reciprocal is `1`, whereas `(0 : ℝ) / ((0 : ℕ).totient : ℝ) = 0`. -/
theorem inv_prod_primeFactors_one_sub_inv_zero_ne_div_totient :
    (∏ p ∈ (0 : ℕ).primeFactors, (1 - (p : ℝ)⁻¹))⁻¹ ≠
      (0 : ℝ) / ((0 : ℕ).totient : ℝ) := by
  simp

end Witnesses

end PaperLib.Nat
