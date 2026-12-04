/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic

/-!
# Admissible Tuples and Multidimensional Selberg Sieve Diagonalization

This module develops the foundational algebraic and arithmetic machinery of the
multidimensional Selberg sieve for admissible `k`-tuples:

1. **Admissible `k`-tuples and the `W`-trick**: characterization of admissibility via residue
   classes modulo primes, and Chinese Remainder Theorem construction of a residue class `v₀ (mod W)`
   ensuring coprimality with `W` and pairwise coprimality of the shifted values `n + h i`.
2. **Multidimensional Selberg sieve weights**: divisor tuples `(d₁, ..., dₖ)` with squarefree
   product `< R` coprime to `W`, and squared linear sieve weights `sieveWeight`.
3. **Möbius change of variables and diagonalization**: exact bijective Möbius transforms
   `lambdaToMobius` and `mobiusToLambda`, exact diagonalization of both the `S₁` and `S₂`
   multidimensional quadratic forms on arbitrary downward-closed squarefree supports `S` (and
   specifically on `validDivisorTuples k W R`), and the exact linear relation between the `S₂`
   and `S₁` transformed variables.
4. **Sieve sums and cross-coprime quadratic forms**: the `S₁` sieve sum `sieveSumS1` over
   `(N, N + X]` in the residue class `v₀ (mod W)` and the cross-coprime quadratic form
   `quadFormS1Coprime`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `IsAdmissibleTuple`: admissibility of a `k`-tuple of shifts `h : Fin k → ℕ`.
- `validDivisorTuples`: finite set of `k`-tuples with squarefree product `< R` coprime to `W`.
- `sieveWeight`, `sieveSumS1`, `quadFormS1`, `quadFormS1Coprime`: multidimensional Selberg `S₁`
  weights, sums, and quadratic forms.
- `lambdaToMobius`, `mobiusToLambda`: forward and inverse `S₁` Möbius transforms.
- `totientShift`, `lambdaToMobiusS2`, `quadFormS2`: shifted totient function and `S₂` diagonalized
  transform and quadratic form.

## Main results

- `exists_wTrick_residue`, `wTrick_coprime_and_pairwise_coprime`: `W`-trick residue construction.
- `lambdaToMobius_mobiusToLambda_of_squarefree`, `mobiusToLambda_lambdaToMobius_of_squarefree`:
  mutual inversion of `lambdaToMobius` and `mobiusToLambda` on downward-closed squarefree supports.
- `quadFormS1_eq_sum_sq_mobius_of_squarefree`, `quadFormS2_eq_sum_sq_mobiusS2_of_squarefree`:
  exact diagonalization of `quadFormS1` and `quadFormS2`, with corollaries on
  `validDivisorTuples`.
- `lambdaToMobiusS2_eq_linear_mobius_of_squarefree`: exact linear relation between `y^(m)` and `y`.

## References

- J. Maynard, *Small gaps between primes*, Ann. of Math. **181** (2015), no. 1, 383–413,
  DOI `10.4007/annals.2015.181.1.7`.
- H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*,
  Cambridge Studies in Advanced Mathematics **97**, Cambridge University Press, 2006.
- A. Selberg, *On an elementary method in the theory of primes*, Norske Vid. Selsk. Forh.
  Trondheim **19** (1947), no. 18, 64–67.
-/

public section

namespace PaperLib.NumberTheory.Sieve.MaynardTaoFdn.MultidimSelbergWeights

open scoped ArithmeticFunction.Moebius

/-! ### Section 1: Admissible Tuples and the W-Trick -/

/-- A `k`-tuple of natural number shifts `h : Fin k → ℕ` is admissible if for every prime `p`,
there exists a residue `a` such that `p` does not divide `a + h i` for any `i`. -/
@[expose] def IsAdmissibleTuple {k : ℕ} (h : Fin k → ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ a : ℕ, ∀ i : Fin k, ¬ p ∣ (a + h i)

/-- A `k`-tuple `h` is admissible if and only if for every prime `p`, the image of `h` in
`ZMod p` has cardinality strictly less than `p`. -/
theorem isAdmissibleTuple_iff_card_image_lt {k : ℕ} (h : Fin k → ℕ) :
    IsAdmissibleTuple h ↔
      ∀ p : ℕ, p.Prime → (Finset.univ.image (fun i : Fin k => (h i : ZMod p))).card < p := by
  refine forall₂_congr fun p hp => ?_
  have : NeZero p := ⟨hp.ne_zero⟩
  set s : Finset (ZMod p) := Finset.univ.image (fun i : Fin k => (h i : ZMod p))
  constructor
  · rintro ⟨a, ha⟩
    have hx : -(a : ZMod p) ∉ s := by
      simp only [s, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i hi
      apply ha i
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, hi, add_neg_cancel]
    have hlt : s ⊂ Finset.univ
        := Finset.ssubset_univ_iff.mpr fun h_eq => hx (h_eq ▸ Finset.mem_univ _)
    simpa [ZMod.card] using Finset.card_lt_card hlt
  · intro hs
    have hex : ∃ x : ZMod p, x ∉ s := by
      by_contra h_all
      push Not at h_all
      have h_eq : s = Finset.univ := Finset.eq_univ_iff_forall.mpr h_all
      rw [h_eq, Finset.card_univ, ZMod.card] at hs
      exact lt_irrefl p hs
    rcases hex with ⟨x, hx⟩
    refine ⟨(-x).val, fun i hi => hx ?_⟩
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val] at hi
    have hxi : (h i : ZMod p) = x := by
      calc (h i : ZMod p) = x + (-x + (h i : ZMod p)) := by ring
        _ = x + 0 := by rw [hi]
        _ = x := add_zero x
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hxi⟩

/-- **W-trick residue existence**: For any admissible `k`-tuple `h` and any nonzero `W`,
there exists `v₀ < W` such that `v₀ + h i` is coprime to `W` for every `i : Fin k`. -/
theorem exists_wTrick_residue {k : ℕ} (h : Fin k → ℕ) (W : ℕ)
    (hadm : IsAdmissibleTuple h) (hW : W ≠ 0) :
    ∃ v₀ < W, ∀ i : Fin k, Nat.Coprime (v₀ + h i) W := by
  have hW_pos : 0 < W := Nat.pos_of_ne_zero hW
  let a : ℕ → ℕ := fun p => if hp : p.Prime then (hadm p hp).choose else 0
  have ha : ∀ p, (hp : p.Prime) → ∀ i, ¬ p ∣ a p + h i := fun p hp => by
    simp only [a, dite_eq_left hp]
    exact (hadm p hp).choose_spec
  have hne : ∀ p ∈ W.primeFactors, id p ≠ 0 := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hpp : (W.primeFactors : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq
  obtain ⟨x, hx⟩ := Nat.chineseRemainderOfFinset a id W.primeFactors hne hpp
  refine ⟨x % W, Nat.mod_lt x hW_pos, fun i => ?_⟩
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hgcd
  set p := ((x % W + h i).gcd W).minFac
  have hp : p.Prime := Nat.minFac_prime hgcd
  have hp_dvd_gcd : p ∣ (x % W + h i).gcd W := Nat.minFac_dvd _
  have hp_dvd_lhs : p ∣ x % W + h i := hp_dvd_gcd.trans (Nat.gcd_dvd_left _ _)
  have hp_dvd_W : p ∣ W := hp_dvd_gcd.trans (Nat.gcd_dvd_right _ _)
  have hp_mem : p ∈ W.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_W, hW⟩
  have hmod : x % W ≡ a p [MOD p] :=
    ((Nat.mod_modEq x W).of_dvd hp_dvd_W).trans (hx p hp_mem)
  exact ha p hp i (((hmod.add_right (h i)).dvd_iff dvd_rfl).mp hp_dvd_lhs)

/-- **W-trick coprimality and pairwise coprimality**: If `n ≡ v₀ [MOD W]` with `v₀ + h i`
coprime to `W` for all `i`, and every prime dividing `Nat.dist (h i) (h j)` (for `i ≠ j`)
divides `W`, then each `n + h i` is coprime to `W` and the values `n + h i` are pairwise
coprime. -/
theorem wTrick_coprime_and_pairwise_coprime {k : ℕ} (h : Fin k → ℕ) (W v₀ n : ℕ)
    (hv : ∀ i : Fin k, Nat.Coprime (v₀ + h i) W) (hn : n ≡ v₀ [MOD W])
    (hdiff : ∀ i j : Fin k, i ≠ j → ∀ p : ℕ, p.Prime → p ∣ Nat.dist (h i) (h j) → p ∣ W) :
    (∀ i : Fin k, Nat.Coprime (n + h i) W) ∧
      Pairwise (fun i j : Fin k => Nat.Coprime (n + h i) (n + h j)) := by
  have hcop : ∀ i : Fin k, Nat.Coprime (n + h i) W := fun i => by
    rw [Nat.Coprime, (hn.add_right (h i)).gcd_eq]
    exact hv i
  refine ⟨hcop, fun i j hij => Nat.coprime_of_dvd fun p hp hpi hpj => ?_⟩
  have hdvd : p ∣ Nat.dist (h i) (h j) := by
    rcases le_total (h i) (h j) with hle | hle
    · rw [Nat.dist_eq_sub_of_le hle, ← Nat.add_sub_add_left n (h j) (h i)]
      exact Nat.dvd_sub hpj hpi
    · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hle, ← Nat.add_sub_add_left n (h i) (h j)]
      exact Nat.dvd_sub hpi hpj
  have hpW : p ∣ W := hdiff i j hij p hp hdvd
  exact hp.not_dvd_one ((hcop i).gcd_eq_one ▸ Nat.dvd_gcd hpi hpW)

/-! ### Section 2: Multidimensional Selberg Sieve Support and Weights -/

/-- A product of natural numbers is squarefree if and only if each factor is squarefree and
the factors are pairwise coprime. -/
lemma squarefree_prod_iff {k : ℕ} (d : Fin k → ℕ) :
    Squarefree (∏ i : Fin k, d i) ↔
      (∀ i : Fin k, Squarefree (d i)) ∧ Pairwise (fun i j : Fin k => Nat.Coprime (d i) (d j)) := by
  constructor
  · intro h
    refine ⟨fun i => h.squarefree_of_dvd (Finset.dvd_prod_of_mem d (Finset.mem_univ i)), ?_⟩
    intro i j hij
    have hdvd : d i * d j ∣ ∏ l : Fin k, d l := by
      rw [← Finset.prod_pair hij]
      exact Finset.prod_dvd_prod_of_subset {i, j} Finset.univ d (Finset.subset_univ _)
    exact (Nat.squarefree_mul_iff.mp (h.squarefree_of_dvd hdvd)).1
  · rintro ⟨hsq, hcop⟩
    suffices ∀ s : Finset (Fin k), Squarefree (∏ i ∈ s, d i) from this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Nat.squarefree_mul_iff]
      refine ⟨Nat.Coprime.prod_right fun b hb => hcop ?_, hsq a, ih⟩
      rintro rfl
      exact ha hb

/-- The finite set of valid `k`-tuples of divisors `d : Fin k → ℕ` supported on
`∏ i, d i < R`, with `∏ i, d i` squarefree and coprime to `W`. -/
@[expose] def validDivisorTuples (k W R : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ : Fin k => Finset.range R)).filter fun d =>
    ∏ i, d i < R ∧ Squarefree (∏ i, d i) ∧ Nat.Coprime (∏ i, d i) W

/-- Membership characterization for `validDivisorTuples k W R`. -/
lemma mem_validDivisorTuples_iff (k W R : ℕ) (d : Fin k → ℕ) :
    d ∈ validDivisorTuples k W R ↔
      ∏ i, d i < R ∧ Squarefree (∏ i, d i) ∧ Nat.Coprime (∏ i, d i) W := by
  unfold validDivisorTuples
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨hR, hsq, _⟩ i
  have hpos : 0 < ∏ j, d j := Nat.pos_of_ne_zero hsq.ne_zero
  have hdvd : d i ∣ ∏ j, d j := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  exact lt_of_le_of_lt (Nat.le_of_dvd hpos hdvd) hR

/-- At truncation `R = 0`, `validDivisorTuples k W 0` is empty. -/
@[simp] lemma validDivisorTuples_zero_right (k W : ℕ) : validDivisorTuples k W 0 = ∅ := by
  ext d
  simp [mem_validDivisorTuples_iff]

/-- `validDivisorTuples k W R` is downward closed under coordinatewise divisibility. -/
lemma validDivisorTuples_dvd_mem {k W R : ℕ} {d : Fin k → ℕ} (r : Fin k → ℕ)
    (hd : d ∈ validDivisorTuples k W R) (hr : ∀ i : Fin k, r i ∣ d i) :
    r ∈ validDivisorTuples k W R := by
  rw [mem_validDivisorTuples_iff] at hd ⊢
  rcases hd with ⟨hlt, hsq, hcop⟩
  have hdvd : (∏ i : Fin k, r i) ∣ ∏ i : Fin k, d i :=
    Finset.prod_dvd_prod_of_dvd _ _ fun i _ => hr i
  exact ⟨lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) hdvd) hlt,
    hsq.squarefree_of_dvd hdvd, hcop.coprime_dvd_left hdvd⟩

/-- Every coordinate of a tuple in `validDivisorTuples k W R` is squarefree. -/
lemma validDivisorTuples_squarefree {k W R : ℕ} {d : Fin k → ℕ}
    (hd : d ∈ validDivisorTuples k W R) (i : Fin k) : Squarefree (d i) :=
  ((squarefree_prod_iff d).mp ((mem_validDivisorTuples_iff k W R d).mp hd).2.1).1 i

/-- The multidimensional Selberg sieve weight at `n`, defined as the square of the divisor
sum of `lam` over tuples `d ∈ S` satisfying `d i ∣ n + h i` for all `i`. -/
@[expose] def sieveWeight {k : ℕ} (h : Fin k → ℕ) (S : Finset (Fin k → ℕ))
    (lam : (Fin k → ℕ) → ℝ) (n : ℕ) : ℝ :=
  (∑ d ∈ S with ∀ i : Fin k, d i ∣ n + h i, lam d) ^ 2

/-- Every multidimensional Selberg sieve weight is nonnegative. -/
lemma sieveWeight_nonneg {k : ℕ} (h : Fin k → ℕ) (S : Finset (Fin k → ℕ))
    (lam : (Fin k → ℕ) → ℝ) (n : ℕ) :
    0 ≤ sieveWeight h S lam n :=
  sq_nonneg _

/-- The multidimensional Selberg sieve weight over the empty support vanishes identically. -/
@[simp] lemma sieveWeight_empty {k : ℕ} (h : Fin k → ℕ) (lam : (Fin k → ℕ) → ℝ) (n : ℕ) :
    sieveWeight h ∅ lam n = 0 := by
  simp [sieveWeight]

/-! ### Section 3: Möbius Change of Variables and Diagonalization -/

/-- Forward Möbius change of variables `λ ↦ y` for the `S₁` quadratic form:
`y_r = (∏ i, μ(r_i) φ(r_i)) ∑_{d ∈ S, r ∣ d} λ_d / (∏ i, d_i)` for `r ∈ S`, and `0` otherwise. -/
@[expose] noncomputable def lambdaToMobius {k : ℕ} (S : Finset (Fin k → ℕ))
    (lam : (Fin k → ℕ) → ℝ) (r : Fin k → ℕ) : ℝ :=
  if r ∈ S then
    (∏ i : Fin k, (μ (r i) : ℝ) * ((r i).totient : ℝ)) *
      ∑ d ∈ S with ∀ i : Fin k, r i ∣ d i, lam d / (∏ i : Fin k, (d i : ℝ))
  else 0

/-- Outside the support `S`, `lambdaToMobius S lam r` vanishes. -/
@[simp] lemma lambdaToMobius_of_notMem {k : ℕ} {S : Finset (Fin k → ℕ)}
    {lam : (Fin k → ℕ) → ℝ} {r : Fin k → ℕ} (hr : r ∉ S) :
    lambdaToMobius S lam r = 0 := by
  simp [lambdaToMobius, hr]

/-- Evaluation formula for `lambdaToMobius S lam r` on `r ∈ S`. -/
lemma lambdaToMobius_of_mem {k : ℕ} {S : Finset (Fin k → ℕ)} {lam : (Fin k → ℕ) → ℝ}
    {r : Fin k → ℕ} (hr : r ∈ S) :
    lambdaToMobius S lam r =
      (∏ i : Fin k, (μ (r i) : ℝ) * ((r i).totient : ℝ)) *
        ∑ d ∈ S with ∀ i : Fin k, r i ∣ d i, lam d / (∏ i : Fin k, (d i : ℝ)) := by
  simp [lambdaToMobius, hr]

/-- Inverse Möbius change of variables `y ↦ λ` for the `S₁` quadratic form:
`λ_d = (∏ i, μ(d_i) d_i) ∑_{r ∈ S, d ∣ r} y_r / (∏ i, φ(r_i))` for `d ∈ S`, and `0` otherwise. -/
@[expose] noncomputable def mobiusToLambda {k : ℕ} (S : Finset (Fin k → ℕ))
    (y : (Fin k → ℕ) → ℝ) (d : Fin k → ℕ) : ℝ :=
  if d ∈ S then
    (∏ i : Fin k, (μ (d i) : ℝ) * (d i : ℝ)) *
      ∑ r ∈ S with ∀ i : Fin k, d i ∣ r i, y r / (∏ i : Fin k, ((r i).totient : ℝ))
  else 0

/-- Outside the support `S`, `mobiusToLambda S y d` vanishes. -/
@[simp] lemma mobiusToLambda_of_notMem {k : ℕ} {S : Finset (Fin k → ℕ)}
    {y : (Fin k → ℕ) → ℝ} {d : Fin k → ℕ} (hd : d ∉ S) :
    mobiusToLambda S y d = 0 := by
  simp [mobiusToLambda, hd]

/-- Evaluation formula for `mobiusToLambda S y d` on `d ∈ S`. -/
lemma mobiusToLambda_of_mem {k : ℕ} {S : Finset (Fin k → ℕ)} {y : (Fin k → ℕ) → ℝ}
    {d : Fin k → ℕ} (hd : d ∈ S) :
    mobiusToLambda S y d =
      (∏ i : Fin k, (μ (d i) : ℝ) * (d i : ℝ)) *
        ∑ r ∈ S with ∀ i : Fin k, d i ∣ r i, y r / (∏ i : Fin k, ((r i).totient : ℝ)) := by
  simp [mobiusToLambda, hd]

private lemma sum_dvd_between_moebius {r u : ℕ} (hu : Squarefree u) (hru : r ∣ u) :
    ∑ d ∈ u.divisors with r ∣ d, (μ d : ℝ) = if u = r then (μ r : ℝ) else 0 := by
  have hu0 : u ≠ 0 := hu.ne_zero
  have hr0 : r ≠ 0 := fun h => hu0 (by simpa [h] using hru)
  set q := u / r
  have hmul : r * q = u := Nat.mul_div_cancel' hru
  have hq0 : q ≠ 0 := fun h => hu0 (by simpa [h] using hmul.symm)
  have hcop : Nat.Coprime r q := (Nat.squarefree_mul_iff.mp (hmul.symm ▸ hu)).1
  have hbij : ∑ d ∈ u.divisors with r ∣ d, (μ d : ℝ) =
      ∑ t ∈ q.divisors, (μ r : ℝ) * (μ t : ℝ) := by
    refine Finset.sum_nbij' (fun d => d / r) (fun t => r * t) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      refine Nat.mem_divisors.mpr ⟨?_, hq0⟩
      exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hr0)).mp
        (by rw [Nat.mul_div_cancel' hd.2, hmul]; exact hd.1.1)
    · intro t ht
      simp only [Finset.mem_filter, Nat.mem_divisors] at ht ⊢
      exact ⟨⟨hmul ▸ Nat.mul_dvd_mul_left r ht.1, hu0⟩, dvd_mul_right r t⟩
    · intro d hd
      simp only [Finset.mem_filter] at hd
      exact Nat.mul_div_cancel' hd.2
    · intro t _
      exact Nat.mul_div_cancel_left t (Nat.pos_of_ne_zero hr0)
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      have htdvd : d / r ∣ q :=
        (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hr0)).mp
          (by rw [Nat.mul_div_cancel' hd.2, hmul]; exact hd.1.1)
      have hcop_t : Nat.Coprime r (d / r) := hcop.coprime_dvd_right htdvd
      have hmu := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_t
      rw [Nat.mul_div_cancel' hd.2] at hmu
      exact_mod_cast hmu
  rw [hbij, ← Finset.mul_sum]
  have hsum : ∑ t ∈ q.divisors, μ t = if q = 1 then 1 else 0 := by
    have h1 := congr_arg (fun f : ArithmeticFunction ℤ => f q)
      ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h1
    rw [← h1, ← Nat.sum_divisorsAntidiagonal (f := fun d _ => μ d)]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx2 : x.2 ≠ 0 := fun h =>
      (Nat.mem_divisorsAntidiagonal.mp hx).2
        (by simpa [h] using (Nat.mem_divisorsAntidiagonal.mp hx).1.symm)
    simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hx2]
  have hsumR : ∑ t ∈ q.divisors, (μ t : ℝ) = if q = 1 then 1 else 0 := by
    rw [← Int.cast_sum, hsum]
    split_ifs <;> simp
  rw [hsumR]
  have hq1 : q = 1 ↔ u = r := by
    constructor
    · intro h; rw [← hmul, h, mul_one]
    · intro h
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hr0) (by rw [hmul, h, mul_one])
  simp [hq1]

/-- `lambdaToMobius` is a left inverse to `mobiusToLambda` on any downward-closed support `S`
consisting of tuples with squarefree coordinates. -/
theorem lambdaToMobius_mobiusToLambda_of_squarefree {k : ℕ} (S : Finset (Fin k → ℕ))
    (hS_sq : ∀ x ∈ S, ∀ i : Fin k, Squarefree (x i))
    (hS_dvd : ∀ d ∈ S, ∀ r : Fin k → ℕ, (∀ i : Fin k, r i ∣ d i) → r ∈ S)
    (y : (Fin k → ℕ) → ℝ) (r : Fin k → ℕ) (hr : r ∈ S) :
    lambdaToMobius S (mobiusToLambda S y) r = y r := by
  have hr_sqf : ∀ i : Fin k, Squarefree (r i) := hS_sq r hr
  have hr_tot_ne : (∏ i : Fin k, ((r i).totient : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ =>
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (hr_sqf i).ne_zero)).ne'
  have hr_mu_sq : (∏ i : Fin k, (μ (r i) : ℝ)) * (∏ i : Fin k, (μ (r i) : ℝ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [ArithmeticFunction.moebius_apply_of_squarefree (hr_sqf i)]
    push_cast
    rw [← sq, ← pow_mul, mul_comm, pow_mul]
    norm_num
  simp only [lambdaToMobius, hr, ↓reduceIte]
  have hsum :
      ∑ d ∈ S with ∀ i : Fin k, r i ∣ d i,
          mobiusToLambda S y d / (∏ i : Fin k, (d i : ℝ)) =
        (∏ i : Fin k, (μ (r i) : ℝ)) * (y r / (∏ i : Fin k, ((r i).totient : ℝ))) := by
    have hstep1 :
        ∑ d ∈ S with ∀ i : Fin k, r i ∣ d i,
            mobiusToLambda S y d / (∏ i : Fin k, (d i : ℝ)) =
          ∑ d ∈ S with ∀ i : Fin k, r i ∣ d i,
            (∏ i : Fin k, (μ (d i) : ℝ)) *
              ∑ u ∈ S with ∀ i : Fin k, d i ∣ u i,
                y u / (∏ i : Fin k, ((u i).totient : ℝ)) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdS : d ∈ S := (Finset.mem_filter.mp hd).1
      have hd_sqf : ∀ i : Fin k, Squarefree (d i) := hS_sq d hdS
      have hd_ne : (∏ i : Fin k, (d i : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (hd_sqf i).ne_zero
      simp only [mobiusToLambda, hdS, ↓reduceIte, Finset.prod_mul_distrib]
      field_simp [hd_ne]
    rw [hstep1]
    have hstep2 :
        ∑ d ∈ S with ∀ i : Fin k, r i ∣ d i,
            (∏ i : Fin k, (μ (d i) : ℝ)) *
              ∑ u ∈ S with ∀ i : Fin k, d i ∣ u i,
                y u / (∏ i : Fin k, ((u i).totient : ℝ)) =
          ∑ u ∈ S,
            (∑ d ∈ S with (∀ i : Fin k, r i ∣ d i) ∧ (∀ i : Fin k, d i ∣ u i),
              ∏ i : Fin k, (μ (d i) : ℝ)) *
              (y u / (∏ i : Fin k, ((u i).totient : ℝ))) := by
      calc
        ∑ d ∈ S with ∀ i : Fin k, r i ∣ d i,
            (∏ i : Fin k, (μ (d i) : ℝ)) *
              ∑ u ∈ S with ∀ i : Fin k, d i ∣ u i,
                y u / (∏ i : Fin k, ((u i).totient : ℝ))
          = ∑ d ∈ S, ∑ u ∈ S,
              if (∀ i : Fin k, r i ∣ d i) ∧ (∀ i : Fin k, d i ∣ u i) then
                (∏ i : Fin k, (μ (d i) : ℝ)) * (y u / (∏ i : Fin k, ((u i).totient : ℝ)))
              else 0 := by
              simp only [Finset.sum_filter, Finset.mul_sum]
              refine Finset.sum_congr rfl fun d _ => ?_
              by_cases h1 : ∀ i : Fin k, r i ∣ d i <;> simp [h1]
        _ = ∑ u ∈ S, ∑ d ∈ S,
              if (∀ i : Fin k, r i ∣ d i) ∧ (∀ i : Fin k, d i ∣ u i) then
                (∏ i : Fin k, (μ (d i) : ℝ)) * (y u / (∏ i : Fin k, ((u i).totient : ℝ)))
              else 0 := Finset.sum_comm
        _ = ∑ u ∈ S,
              (∑ d ∈ S with (∀ i : Fin k, r i ∣ d i) ∧ (∀ i : Fin k, d i ∣ u i),
                ∏ i : Fin k, (μ (d i) : ℝ)) *
                (y u / (∏ i : Fin k, ((u i).totient : ℝ))) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_mul, Finset.sum_filter]
    rw [hstep2]
    have hstep3 :
        ∑ u ∈ S,
            (∑ d ∈ S with (∀ i : Fin k, r i ∣ d i) ∧ (∀ i : Fin k, d i ∣ u i),
              ∏ i : Fin k, (μ (d i) : ℝ)) *
              (y u / (∏ i : Fin k, ((u i).totient : ℝ))) =
          ∑ u ∈ S,
            if u = r then
              (∏ i : Fin k, (μ (r i) : ℝ)) * (y r / (∏ i : Fin k, ((r i).totient : ℝ)))
            else 0 := by
      refine Finset.sum_congr rfl fun u hu => ?_
      by_cases hru : ∀ i : Fin k, r i ∣ u i
      · have hu_sqf : ∀ i : Fin k, Squarefree (u i) := hS_sq u hu
        have hfilt :
            (S.filter fun d => (∀ i : Fin k, r i ∣ d i) ∧ (∀ i : Fin k, d i ∣ u i)) =
              Fintype.piFinset (fun i : Fin k => (u i).divisors.filter (fun x => r i ∣ x)) := by
          ext d
          simp only [Finset.mem_filter, Fintype.mem_piFinset, Nat.mem_divisors]
          constructor
          · rintro ⟨_, h1, h2⟩ i
            exact ⟨⟨h2 i, (hu_sqf i).ne_zero⟩, h1 i⟩
          · intro h
            have h1 : ∀ i : Fin k, r i ∣ d i := fun i => (h i).2
            have h2 : ∀ i : Fin k, d i ∣ u i := fun i => (h i).1.1
            exact ⟨hS_dvd u hu d h2, h1, h2⟩
        rw [hfilt, ← Finset.prod_univ_sum (f := fun (_ : Fin k) (x : ℕ) => (μ x : ℝ))]
        have hprod :
            (∏ i : Fin k, ∑ x ∈ (u i).divisors with r i ∣ x, (μ x : ℝ)) =
              if u = r then ∏ i : Fin k, (μ (r i) : ℝ) else 0 := by
          trans ∏ i : Fin k, (if u i = r i then (μ (r i) : ℝ) else 0)
          · exact Finset.prod_congr rfl fun i _ => sum_dvd_between_moebius (hu_sqf i) (hru i)
          · by_cases hur : u = r
            · subst hur; simp
            · rw [ite_eq_right hur]
              have hex : ∃ i : Fin k, u i ≠ r i := by
                by_contra hall
                push Not at hall
                exact hur (funext hall)
              rcases hex with ⟨i, hi⟩
              exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
        rw [hprod]
        split_ifs with hur
        · subst hur; rfl
        · ring
      · have hur : u ≠ r := fun h => hru (by subst h; intro i; exact dvd_refl _)
        rw [ite_eq_right hur]
        have hempty :
            (S.filter fun d => (∀ i : Fin k, r i ∣ d i) ∧ (∀ i : Fin k, d i ∣ u i)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro d _ h
          exact hru fun i => dvd_trans (h.1 i) (h.2 i)
        rw [hempty, Finset.sum_empty, zero_mul]
    rw [hstep3, Finset.sum_ite_eq' S r, ite_eq_left hr]
  rw [hsum, Finset.prod_mul_distrib]
  calc
    (∏ i : Fin k, (μ (r i) : ℝ)) * (∏ i : Fin k, ((r i).totient : ℝ)) *
        ((∏ i : Fin k, (μ (r i) : ℝ)) * (y r / (∏ i : Fin k, ((r i).totient : ℝ))))
      = ((∏ i : Fin k, (μ (r i) : ℝ)) * (∏ i : Fin k, (μ (r i) : ℝ))) *
          ((∏ i : Fin k, ((r i).totient : ℝ)) * (y r / (∏ i : Fin k, ((r i).totient : ℝ)))) := by
          ring
    _ = y r := by
          rw [hr_mu_sq]
          field_simp [hr_tot_ne]

/-- `lambdaToMobius` is a left inverse to `mobiusToLambda` on `validDivisorTuples k W R`. -/
theorem lambdaToMobius_mobiusToLambda {k W R : ℕ} (y : (Fin k → ℕ) → ℝ)
    (r : Fin k → ℕ) (hr : r ∈ validDivisorTuples k W R) :
    lambdaToMobius (validDivisorTuples k W R) (mobiusToLambda (validDivisorTuples k W R) y) r =
      y r :=
  lambdaToMobius_mobiusToLambda_of_squarefree (validDivisorTuples k W R)
    (fun _ hx => validDivisorTuples_squarefree hx)
    (fun _ hd t ht => validDivisorTuples_dvd_mem t hd ht) y r hr

/-- `mobiusToLambda` is a left inverse to `lambdaToMobius` on any downward-closed support `S`
consisting of tuples with squarefree coordinates. -/
theorem mobiusToLambda_lambdaToMobius_of_squarefree {k : ℕ} (S : Finset (Fin k → ℕ))
    (hS_sq : ∀ x ∈ S, ∀ i : Fin k, Squarefree (x i))
    (hS_dvd : ∀ e ∈ S, ∀ r : Fin k → ℕ, (∀ i : Fin k, r i ∣ e i) → r ∈ S)
    (lam : (Fin k → ℕ) → ℝ) (d : Fin k → ℕ) (hd : d ∈ S) :
    mobiusToLambda S (lambdaToMobius S lam) d = lam d := by
  have hd_sq : ∀ i : Fin k, Squarefree (d i) := hS_sq d hd
  have hd_ne : ∀ i : Fin k, d i ≠ 0 := fun i => (hd_sq i).ne_zero
  have hd_prod_ne : (∏ i : Fin k, (d i : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (hd_ne i)
  unfold mobiusToLambda
  rw [ite_eq_left hd]
  have hinner :
      (∑ r ∈ S with ∀ i : Fin k, d i ∣ r i,
        lambdaToMobius S lam r / ∏ i : Fin k, ((r i).totient : ℝ)) =
      (∏ i : Fin k, (μ (d i) : ℝ)) * (lam d / ∏ i : Fin k, (d i : ℝ)) := by
    have hstep1 :
        (∑ r ∈ S with ∀ i : Fin k, d i ∣ r i,
          lambdaToMobius S lam r / ∏ i : Fin k, ((r i).totient : ℝ)) =
        ∑ r ∈ S, ∑ e ∈ S,
          if (∀ i : Fin k, d i ∣ r i) ∧ (∀ i : Fin k, r i ∣ e i) then
            (∏ i : Fin k, (μ (r i) : ℝ)) * (lam e / ∏ i : Fin k, (e i : ℝ))
          else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r hr => ?_
      by_cases hdr : ∀ i : Fin k, d i ∣ r i
      · rw [ite_eq_left hdr]
        unfold lambdaToMobius
        rw [ite_eq_left hr]
        have hr_sq : ∀ i : Fin k, Squarefree (r i) := hS_sq r hr
        have hφ_ne : (∏ i : Fin k, ((r i).totient : ℝ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ =>
            Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (hr_sq i).ne_zero)).ne'
        rw [Finset.prod_mul_distrib, mul_right_comm, mul_div_cancel_right₀ _ hφ_ne,
          Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp [hdr]
      · rw [ite_eq_right hdr]
        symm
        exact Finset.sum_eq_zero fun e _ => ite_eq_right (fun h => hdr h.1)
    rw [hstep1, Finset.sum_comm]
    have hstep2 :
        (∑ e ∈ S, ∑ r ∈ S,
          if (∀ i : Fin k, d i ∣ r i) ∧ (∀ i : Fin k, r i ∣ e i) then
            (∏ i : Fin k, (μ (r i) : ℝ)) * (lam e / ∏ i : Fin k, (e i : ℝ))
          else 0) =
        ∑ e ∈ S,
          if e = d then
            (∏ i : Fin k, (μ (d i) : ℝ)) * (lam e / ∏ i : Fin k, (e i : ℝ))
          else 0 := by
      refine Finset.sum_congr rfl fun e he => ?_
      by_cases hde : ∀ i : Fin k, d i ∣ e i
      · have he_sq : ∀ i : Fin k, Squarefree (e i) := hS_sq e he
        have he_ne : ∀ i : Fin k, e i ≠ 0 := fun i => (he_sq i).ne_zero
        rw [← Finset.sum_filter, ← Finset.sum_mul]
        have hfilt :
            S.filter (fun r => (∀ i : Fin k, d i ∣ r i) ∧ (∀ i : Fin k, r i ∣ e i)) =
            Fintype.piFinset (fun i : Fin k => (e i).divisors.filter (fun x => d i ∣ x)) := by
          ext r
          simp only [Finset.mem_filter, Fintype.mem_piFinset, Nat.mem_divisors]
          constructor
          · intro ⟨_, h1, h2⟩ i
            exact ⟨⟨h2 i, he_ne i⟩, h1 i⟩
          · intro h
            exact ⟨hS_dvd e he r fun i => (h i).1.1,
              fun i => (h i).2, fun i => (h i).1.1⟩
        rw [hfilt, ← Finset.prod_univ_sum
          (t := fun i : Fin k => (e i).divisors.filter (fun x => d i ∣ x))
          (f := fun _ x => (μ x : ℝ))]
        have hprod :
            (∏ i : Fin k, ∑ x ∈ (e i).divisors with d i ∣ x, (μ x : ℝ)) =
            if e = d then ∏ i : Fin k, (μ (d i) : ℝ) else 0 := by
          have hterm : ∀ i : Fin k,
              (∑ x ∈ (e i).divisors with d i ∣ x, (μ x : ℝ)) =
              if e i = d i then (μ (d i) : ℝ) else 0 :=
            fun i => sum_dvd_between_moebius (he_sq i) (hde i)
          simp_rw [hterm]
          by_cases hed : e = d
          · subst hed
            simp
          · rw [ite_eq_right hed]
            have hne : ∃ i : Fin k, e i ≠ d i := by
              by_contra h
              push Not at h
              exact hed (funext h)
            rcases hne with ⟨i, hi⟩
            exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
        rw [hprod]
        split_ifs <;> simp
      · have hed : e ≠ d := by
          intro h
          subst h
          exact hde (fun _ => dvd_rfl)
        rw [ite_eq_right hed]
        exact Finset.sum_eq_zero fun r _ =>
          ite_eq_right fun ⟨h1, h2⟩ => hde fun i => dvd_trans (h1 i) (h2 i)
    rw [hstep2, Finset.sum_ite_eq' S d, ite_eq_left hd]
  rw [hinner, Finset.prod_mul_distrib]
  have hmu_sq : (∏ i : Fin k, (μ (d i) : ℝ)) * (∏ i : Fin k, (μ (d i) : ℝ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [ArithmeticFunction.moebius_apply_of_squarefree (hd_sq i)]
    push_cast
    rw [← sq, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  calc
    ((∏ i : Fin k, (μ (d i) : ℝ)) * (∏ i : Fin k, (d i : ℝ))) *
        ((∏ i : Fin k, (μ (d i) : ℝ)) * (lam d / ∏ i : Fin k, (d i : ℝ)))
      = ((∏ i : Fin k, (μ (d i) : ℝ)) * (∏ i : Fin k, (μ (d i) : ℝ))) *
          ((∏ i : Fin k, (d i : ℝ)) * (lam d / ∏ i : Fin k, (d i : ℝ))) := by ring
    _ = 1 * lam d := by rw [hmu_sq, mul_div_cancel₀ _ hd_prod_ne]
    _ = lam d := one_mul _

/-- `mobiusToLambda` is a left inverse to `lambdaToMobius` on `validDivisorTuples k W R`. -/
theorem mobiusToLambda_lambdaToMobius {k W R : ℕ} (lam : (Fin k → ℕ) → ℝ)
    (d : Fin k → ℕ) (hd : d ∈ validDivisorTuples k W R) :
    mobiusToLambda (validDivisorTuples k W R) (lambdaToMobius (validDivisorTuples k W R) lam) d =
      lam d :=
  mobiusToLambda_lambdaToMobius_of_squarefree (validDivisorTuples k W R)
    (fun _ hx => validDivisorTuples_squarefree hx)
    (fun _ he t ht => validDivisorTuples_dvd_mem t he ht) lam d hd

/-- The unrestricted `S₁` quadratic form `∑_{d, e ∈ S} λ_d λ_e / ∏ i, lcm(d_i, e_i)`. -/
@[expose] noncomputable def quadFormS1 {k : ℕ} (S : Finset (Fin k → ℕ))
    (lam : (Fin k → ℕ) → ℝ) : ℝ :=
  ∑ d ∈ S, ∑ e ∈ S, lam d * lam e / (∏ i : Fin k, (Nat.lcm (d i) (e i) : ℝ))

/-- The `S₁` quadratic form over the empty support is zero. -/
@[simp] lemma quadFormS1_empty {k : ℕ} (lam : (Fin k → ℕ) → ℝ) :
    quadFormS1 (∅ : Finset (Fin k → ℕ)) lam = 0 := by
  simp [quadFormS1]

/-- **Exact diagonalization of `Q₁`**: on any downward-closed squarefree support `S`,
`quadFormS1` diagonalizes in the Möbius-transformed variables `y_r` as
`∑_{r ∈ S} y_r^2 / ∏ i, φ(r_i)`. -/
theorem quadFormS1_eq_sum_sq_mobius_of_squarefree {k : ℕ} (S : Finset (Fin k → ℕ))
    (hS_sq : ∀ x ∈ S, ∀ i : Fin k, Squarefree (x i))
    (hS_dvd : ∀ d ∈ S, ∀ r : Fin k → ℕ, (∀ i : Fin k, r i ∣ d i) → r ∈ S)
    (lam : (Fin k → ℕ) → ℝ) :
    quadFormS1 S lam =
      ∑ r ∈ S, (lambdaToMobius S lam r) ^ 2 / (∏ i : Fin k, ((r i).totient : ℝ)) := by
  have hS_ne : ∀ x ∈ S, ∀ i : Fin k, x i ≠ 0 := fun x hx i => (hS_sq x hx i).ne_zero
  symm
  calc
    ∑ r ∈ S, (lambdaToMobius S lam r) ^ 2 / (∏ i : Fin k, ((r i).totient : ℝ))
      = ∑ r ∈ S, (∏ i : Fin k, ((r i).totient : ℝ)) *
          (∑ d ∈ S with ∀ i : Fin k, r i ∣ d i, lam d / (∏ i : Fin k, (d i : ℝ))) ^ 2 := by
        refine Finset.sum_congr rfl fun r hr => ?_
        simp only [lambdaToMobius, ite_eq_left hr]
        have hμ_sq : (∏ i : Fin k, (μ (r i) : ℝ)) ^ 2 = 1 := by
          rw [← Finset.prod_pow]
          refine Finset.prod_eq_one fun i _ => ?_
          rw [ArithmeticFunction.moebius_apply_of_squarefree (hS_sq r hr i)]
          push_cast
          rw [← pow_mul, mul_comm, pow_mul]
          simp
        have hφ_ne : (∏ i : Fin k, ((r i).totient : ℝ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ =>
            Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (hS_ne r hr i))).ne'
        rw [Finset.prod_mul_distrib, mul_pow, mul_pow, hμ_sq, one_mul,
          sq (∏ i : Fin k, ((r i).totient : ℝ)), mul_assoc, mul_div_cancel_left₀ _ hφ_ne]
    _ = ∑ r ∈ S, ∑ d ∈ S, ∑ e ∈ S,
          if (∀ i : Fin k, r i ∣ d i) ∧ (∀ i : Fin k, r i ∣ e i) then
            (∏ i : Fin k, ((r i).totient : ℝ)) *
              ((lam d / (∏ i : Fin k, (d i : ℝ))) * (lam e / (∏ i : Fin k, (e i : ℝ))))
          else 0 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        simp_rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ => ?_
        split_ifs with hrd
        · refine Finset.sum_congr rfl fun e _ => ?_
          simp [hrd]
        · simp [hrd]
    _ = ∑ d ∈ S, ∑ e ∈ S,
          (∑ r ∈ S with (∀ i : Fin k, r i ∣ d i) ∧ (∀ i : Fin k, r i ∣ e i),
            ∏ i : Fin k, ((r i).totient : ℝ)) *
            ((lam d / (∏ i : Fin k, (d i : ℝ))) * (lam e / (∏ i : Fin k, (e i : ℝ)))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_mul, Finset.sum_filter]
    _ = quadFormS1 S lam := by
        unfold quadFormS1
        refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => ?_
        have hfilt :
            S.filter (fun r => (∀ i : Fin k, r i ∣ d i) ∧ (∀ i : Fin k, r i ∣ e i)) =
              Fintype.piFinset (fun i : Fin k => (Nat.gcd (d i) (e i)).divisors) := by
          ext r
          simp only [Finset.mem_filter, Fintype.mem_piFinset, Nat.mem_divisors]
          constructor
          · rintro ⟨_, hrd, hre⟩ i
            refine ⟨Nat.dvd_gcd (hrd i) (hre i), ?_⟩
            exact mt Nat.gcd_eq_zero_iff.mp (by simp [hS_ne d hd i])
          · intro h
            have hrd : ∀ i : Fin k, r i ∣ d i :=
              fun i => (h i).1.trans (Nat.gcd_dvd_left _ _)
            have hre : ∀ i : Fin k, r i ∣ e i :=
              fun i => (h i).1.trans (Nat.gcd_dvd_right _ _)
            exact ⟨hS_dvd d hd r hrd, hrd, hre⟩
        rw [hfilt]
        have hsum_phi :
            ∑ r ∈ Fintype.piFinset (fun i : Fin k => (Nat.gcd (d i) (e i)).divisors),
              ∏ i : Fin k, ((r i).totient : ℝ) =
              ∏ i : Fin k, (Nat.gcd (d i) (e i) : ℝ) := by
          have h1 := Finset.prod_sum (Finset.univ : Finset (Fin k))
            (fun i => (Nat.gcd (d i) (e i)).divisors)
            (fun _ x => (x.totient : ℝ))
          rw [Finset.sum_univ_pi] at h1
          have h2 :
              ∑ r ∈ Fintype.piFinset (fun i : Fin k => (Nat.gcd (d i) (e i)).divisors),
                ∏ i : Fin k, ((r i).totient : ℝ) =
                ∏ a : Fin k, ∑ b ∈ (Nat.gcd (d a) (e a)).divisors, (b.totient : ℝ) := by
            rw [h1]
            refine Finset.sum_congr rfl fun r _ => ?_
            exact (Finset.prod_attach Finset.univ (fun i : Fin k => ((r i).totient : ℝ))).symm
          rw [h2]
          refine Finset.prod_congr rfl fun i _ => ?_
          exact_mod_cast Nat.sum_totient (Nat.gcd (d i) (e i))
        rw [hsum_phi]
        have hd_ne : (∏ i : Fin k, (d i : ℝ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (hS_ne d hd i)
        have he_ne : (∏ i : Fin k, (e i : ℝ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (hS_ne e he i)
        have hlcm_ne : (∏ i : Fin k, (Nat.lcm (d i) (e i) : ℝ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ =>
            Nat.cast_ne_zero.mpr (Nat.lcm_ne_zero (hS_ne d hd i) (hS_ne e he i))
        have hgl :
            (∏ i : Fin k, (Nat.gcd (d i) (e i) : ℝ)) *
              (∏ i : Fin k, (Nat.lcm (d i) (e i) : ℝ)) =
              (∏ i : Fin k, (d i : ℝ)) * (∏ i : Fin k, (e i : ℝ)) := by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          exact_mod_cast Nat.gcd_mul_lcm (d i) (e i)
        field_simp [hd_ne, he_ne, hlcm_ne]
        linear_combination lam d * lam e * hgl

/-- **Exact diagonalization of `Q₁`** on `validDivisorTuples k W R`: in the Möbius-transformed
variables `y_r`, `quadFormS1` diagonalizes as `∑_{r ∈ S} y_r^2 / ∏ i, φ(r_i)`. -/
theorem quadFormS1_eq_sum_sq_mobius (k W R : ℕ) (lam : (Fin k → ℕ) → ℝ) :
    quadFormS1 (validDivisorTuples k W R) lam =
      ∑ r ∈ validDivisorTuples k W R,
        (lambdaToMobius (validDivisorTuples k W R) lam r) ^ 2 /
          (∏ i : Fin k, ((r i).totient : ℝ)) :=
  quadFormS1_eq_sum_sq_mobius_of_squarefree (validDivisorTuples k W R)
    (fun _ hx => validDivisorTuples_squarefree hx)
    (fun _ hd t ht => validDivisorTuples_dvd_mem t hd ht) lam

/-- The multiplicative function `g₂(n) = ∏_{p ∣ n} (p - 2)` arising in the diagonalization
of the prime-weighted quadratic form `S₂`. -/
@[expose] def totientShift (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, ((p : ℝ) - 2)

/-- At `n = 0`, `totientShift 0 = 1`. -/
@[simp] lemma totientShift_zero : totientShift 0 = 1 := by
  simp [totientShift]

/-- At `n = 1`, `totientShift 1 = 1`. -/
@[simp] lemma totientShift_one : totientShift 1 = 1 := by
  simp [totientShift]

/-- At any prime `p`, `totientShift p = p - 2`. -/
lemma totientShift_prime {p : ℕ} (hp : p.Prime) : totientShift p = (p : ℝ) - 2 := by
  simp [totientShift, hp.primeFactors]

/-- At any positive prime power `p ^ k`, `totientShift (p ^ k) = p - 2`. -/
lemma totientShift_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    totientShift (p ^ k) = (p : ℝ) - 2 := by
  simp [totientShift, Nat.primeFactors_prime_pow hk.ne' hp]

/-- `totientShift` is multiplicative on coprime natural numbers. -/
lemma totientShift_mul_of_coprime {a b : ℕ} (hab : a.Coprime b) :
    totientShift (a * b) = totientShift a * totientShift b := by
  by_cases ha : a = 0
  · subst ha
    have hb : b = 1 := (Nat.coprime_zero_left b).mp hab
    subst hb
    simp
  · by_cases hb : b = 0
    · subst hb
      have ha1 : a = 1 := (Nat.coprime_zero_right a).mp hab
      subst ha1
      simp
    · simp only [totientShift, Nat.primeFactors_mul ha hb,
        Finset.prod_union hab.disjoint_primeFactors]

/-- For squarefree `n`, the divisor sum of `totientShift` equals `φ(n)`. -/
lemma sum_divisors_totientShift (n : ℕ) (hn : Squarefree n) :
    ∑ u ∈ n.divisors, totientShift u = (n.totient : ℝ) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd hn (by simp)
  | one => simp [totientShift]
  | prime_pow p k hp hk =>
    have hk1 : k = 1 := by
      by_contra hne
      have hk2 : 2 ≤ k := by omega
      have hdvd : p * p ∣ p ^ k := by
        rw [← sq]
        exact pow_dvd_pow p hk2
      exact hp.ne_one (Nat.isUnit_iff.mp (hn p hdvd))
    subst hk1
    simp only [pow_one, hp.divisors, Finset.sum_pair hp.ne_one.symm, totientShift,
      Nat.primeFactors_one, Finset.prod_empty, hp.primeFactors, Finset.prod_singleton,
      Nat.totient_prime hp]
    rw [Nat.cast_sub hp.one_le, Nat.cast_one]
    ring
  | coprime a b ha hb hcop iha ihb =>
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    have ha_sq : Squarefree a := hn.squarefree_of_dvd (dvd_mul_right a b)
    have hb_sq : Squarefree b := hn.squarefree_of_dvd (dvd_mul_left b a)
    rw [Nat.totient_mul hcop, Nat.cast_mul, ← iha ha_sq, ← ihb hb_sq,
      Finset.sum_mul_sum, ← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      simp only [Finset.mem_product, Nat.mem_divisors] at hp ⊢
      exact ⟨mul_dvd_mul hp.1.1 hp.2.1, mul_ne_zero ha0 hb0⟩
    · intro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ heq
      simp only [Finset.mem_product, Nat.mem_divisors] at hp₁ hp₂
      have hu₁₂ : u₁ ∣ u₂ :=
        (hcop.coprime_dvd_left hp₁.1.1 |>.coprime_dvd_right hp₂.2.1).dvd_of_dvd_mul_right
          (heq ▸ dvd_mul_right u₁ v₁)
      have hu₂₁ : u₂ ∣ u₁ :=
        (hcop.coprime_dvd_left hp₂.1.1 |>.coprime_dvd_right hp₁.2.1).dvd_of_dvd_mul_right
          (heq.symm ▸ dvd_mul_right u₂ v₂)
      have hu : u₁ = u₂ := Nat.dvd_antisymm hu₁₂ hu₂₁
      have hu0 : u₁ ≠ 0 := ne_zero_of_dvd_ne_zero ha0 hp₁.1.1
      have hv : v₁ = v₂ := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hu0) (hu ▸ heq)
      exact Prod.ext hu hv
    · intro u hu
      simp only [Nat.mem_divisors] at hu
      obtain ⟨m, n, hm, hn', rfl⟩ := Nat.dvd_mul.mp hu.1
      exact ⟨(m, n), by simp [Nat.mem_divisors, hm, hn', ha0, hb0], rfl⟩
    · intro ⟨u, v⟩ hp
      simp only [Finset.mem_product, Nat.mem_divisors] at hp
      have hu0 : u ≠ 0 := ne_zero_of_dvd_ne_zero ha0 hp.1.1
      have hv0 : v ≠ 0 := ne_zero_of_dvd_ne_zero hb0 hp.2.1
      have hcop_uv : u.Coprime v := hcop.coprime_dvd_left hp.1.1 |>.coprime_dvd_right hp.2.1
      simp only [totientShift, Nat.primeFactors_mul hu0 hv0,
        Finset.prod_union hcop_uv.disjoint_primeFactors]

private lemma totient_lcm_mul_totient_gcd {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    (Nat.lcm a b).totient * (Nat.gcd a b).totient = a.totient * b.totient := by
  have ha0 : a ≠ 0 := ha.ne_zero
  have hb0 : b ≠ 0 := hb.ne_zero
  have hlcm0 : a.lcm b ≠ 0 := Nat.lcm_ne_zero ha0 hb0
  have hgcd0 : a.gcd b ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha0))
  have hlcm_pf : (a.lcm b).primeFactors = a.primeFactors ∪ b.primeFactors := by
    ext p
    simp only [Finset.mem_union, Nat.mem_primeFactors, ne_eq, hlcm0, ha0, hb0,
      not_false_eq_true, and_true]
    constructor
    · rintro ⟨hp, hd⟩
      have hmul : a.lcm b ∣ a * b := Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a)
      rcases hp.dvd_mul.mp (dvd_trans hd hmul) with hpa | hpb
      · exact Or.inl ⟨hp, hpa⟩
      · exact Or.inr ⟨hp, hpb⟩
    · rintro (⟨hp, hpa⟩ | ⟨hp, hpb⟩)
      · exact ⟨hp, dvd_trans hpa (Nat.dvd_lcm_left a b)⟩
      · exact ⟨hp, dvd_trans hpb (Nat.dvd_lcm_right a b)⟩
  have hgcd_pf : (a.gcd b).primeFactors = a.primeFactors ∩ b.primeFactors := by
    ext p
    simp only [Finset.mem_inter, Nat.mem_primeFactors, ne_eq, hgcd0, ha0, hb0,
      not_false_eq_true, and_true, Nat.dvd_gcd_iff]
    tauto
  have hP_pos : 0 < (∏ p ∈ a.primeFactors, p) * (∏ p ∈ b.primeFactors, p) :=
    mul_pos
      (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
      (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  apply Nat.eq_of_mul_eq_mul_right hP_pos
  have h1 : (∏ p ∈ (a.lcm b).primeFactors, p) * (∏ p ∈ (a.gcd b).primeFactors, p) =
      (∏ p ∈ a.primeFactors, p) * (∏ p ∈ b.primeFactors, p) := by
    rw [hlcm_pf, hgcd_pf, Finset.prod_union_inter]
  have h2 : (∏ p ∈ (a.lcm b).primeFactors, (p - 1)) * (∏ p ∈ (a.gcd b).primeFactors, (p - 1)) =
      (∏ p ∈ a.primeFactors, (p - 1)) * (∏ p ∈ b.primeFactors, (p - 1)) := by
    rw [hlcm_pf, hgcd_pf, Finset.prod_union_inter]
  calc
    (a.lcm b).totient * (a.gcd b).totient *
        ((∏ p ∈ a.primeFactors, p) * (∏ p ∈ b.primeFactors, p))
      = ((a.lcm b).totient * ∏ p ∈ (a.lcm b).primeFactors, p) *
          ((a.gcd b).totient * ∏ p ∈ (a.gcd b).primeFactors, p) := by
            rw [← h1]; ring
    _ = (a.lcm b * ∏ p ∈ (a.lcm b).primeFactors, (p - 1)) *
          (a.gcd b * ∏ p ∈ (a.gcd b).primeFactors, (p - 1)) := by
            rw [Nat.totient_mul_prod_primeFactors, Nat.totient_mul_prod_primeFactors]
    _ = (a.gcd b * a.lcm b) *
          ((∏ p ∈ (a.lcm b).primeFactors, (p - 1)) * (∏ p ∈ (a.gcd b).primeFactors, (p - 1))) := by
            ring
    _ = (a * b) *
          ((∏ p ∈ a.primeFactors, (p - 1)) * (∏ p ∈ b.primeFactors, (p - 1))) := by
            rw [Nat.gcd_mul_lcm, h2]
    _ = (a * ∏ p ∈ a.primeFactors, (p - 1)) * (b * ∏ p ∈ b.primeFactors, (p - 1)) := by
            ring
    _ = (a.totient * ∏ p ∈ a.primeFactors, p) * (b.totient * ∏ p ∈ b.primeFactors, p) := by
            rw [← Nat.totient_mul_prod_primeFactors, ← Nat.totient_mul_prod_primeFactors]
    _ = a.totient * b.totient *
          ((∏ p ∈ a.primeFactors, p) * (∏ p ∈ b.primeFactors, p)) := by
            ring

/-- Forward Möbius change of variables `λ ↦ y^(m)` for the `m`-th prime-weighted quadratic
form `S₂^(m)`: supported on `r ∈ S` with `r m = 1`. -/
@[expose] noncomputable def lambdaToMobiusS2 {k : ℕ} (m : Fin k) (S : Finset (Fin k → ℕ))
    (lam : (Fin k → ℕ) → ℝ) (r : Fin k → ℕ) : ℝ :=
  if r ∈ S ∧ r m = 1 then
    (∏ i : Fin k, (μ (r i) : ℝ) * totientShift (r i)) *
      ∑ d ∈ S with d m = 1 ∧ ∀ i : Fin k, r i ∣ d i,
        lam d / (∏ i : Fin k, ((d i).totient : ℝ))
  else 0

/-- Outside the support `S`, `lambdaToMobiusS2 m S lam r` vanishes. -/
@[simp] lemma lambdaToMobiusS2_of_notMem {k : ℕ} {m : Fin k} {S : Finset (Fin k → ℕ)}
    {lam : (Fin k → ℕ) → ℝ} {r : Fin k → ℕ} (hr : r ∉ S) :
    lambdaToMobiusS2 m S lam r = 0 := by
  simp [lambdaToMobiusS2, hr]

/-- When coordinate `r m ≠ 1`, `lambdaToMobiusS2 m S lam r` vanishes. -/
@[simp] lemma lambdaToMobiusS2_of_coord_ne_one {k : ℕ} {m : Fin k} {S : Finset (Fin k → ℕ)}
    {lam : (Fin k → ℕ) → ℝ} {r : Fin k → ℕ} (hrm : r m ≠ 1) :
    lambdaToMobiusS2 m S lam r = 0 := by
  simp [lambdaToMobiusS2, hrm]

/-- Evaluation formula for `lambdaToMobiusS2 m S lam r` when `r ∈ S` and `r m = 1`. -/
lemma lambdaToMobiusS2_of_mem {k : ℕ} {m : Fin k} {S : Finset (Fin k → ℕ)}
    {lam : (Fin k → ℕ) → ℝ} {r : Fin k → ℕ} (hr : r ∈ S) (hrm : r m = 1) :
    lambdaToMobiusS2 m S lam r =
      (∏ i : Fin k, (μ (r i) : ℝ) * totientShift (r i)) *
        ∑ d ∈ S with d m = 1 ∧ ∀ i : Fin k, r i ∣ d i,
          lam d / (∏ i : Fin k, ((d i).totient : ℝ)) := by
  simp [lambdaToMobiusS2, hr, hrm]

/-- The unrestricted `m`-th prime-weighted quadratic form
`∑_{d, e ∈ S, d_m = e_m = 1} λ_d λ_e / ∏ i, φ(lcm(d_i, e_i))`. -/
@[expose] noncomputable def quadFormS2 {k : ℕ} (m : Fin k) (S : Finset (Fin k → ℕ))
    (lam : (Fin k → ℕ) → ℝ) : ℝ :=
  ∑ d ∈ S with d m = 1, ∑ e ∈ S with e m = 1,
    lam d * lam e / (∏ i : Fin k, ((Nat.lcm (d i) (e i)).totient : ℝ))

/-- The `m`-th prime-weighted quadratic form `quadFormS2` over the empty support is zero. -/
@[simp] lemma quadFormS2_empty {k : ℕ} (m : Fin k) (lam : (Fin k → ℕ) → ℝ) :
    quadFormS2 m (∅ : Finset (Fin k → ℕ)) lam = 0 := by
  simp [quadFormS2]

/-- **Exact diagonalization of `Q₂^(m)`**: on any downward-closed squarefree odd support `S`,
`quadFormS2` diagonalizes as `∑_{r ∈ S, r_m = 1} (y^(m)_r)^2 / ∏ i, totientShift(r_i)`. -/
theorem quadFormS2_eq_sum_sq_mobiusS2_of_squarefree {k : ℕ} (S : Finset (Fin k → ℕ))
    (hS_sq : ∀ x ∈ S, ∀ i : Fin k, Squarefree (x i))
    (hS_two : ∀ x ∈ S, ∀ i : Fin k, ¬ 2 ∣ x i)
    (hS_dvd : ∀ d ∈ S, ∀ r : Fin k → ℕ, (∀ i : Fin k, r i ∣ d i) → r ∈ S)
    (m : Fin k) (lam : (Fin k → ℕ) → ℝ) :
    quadFormS2 m S lam =
      ∑ r ∈ S with r m = 1,
        (lambdaToMobiusS2 m S lam r) ^ 2 / (∏ i : Fin k, totientShift (r i)) := by
  set Sm := S.filter fun d => d m = 1
  have hts_ne : ∀ r ∈ S, ∏ i : Fin k, totientShift (r i) ≠ 0 := by
    intro r hr
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    unfold totientShift
    refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
    obtain ⟨_, hpr, _⟩ := Nat.mem_primeFactors.mp hp
    intro h0
    have hp2 : p = 2 := by
      have : (p : ℝ) = 2 := by linarith
      exact_mod_cast this
    subst hp2
    exact hS_two r hr i hpr
  have hmu_sq : ∀ r ∈ S, (∏ i : Fin k, (μ (r i) : ℝ)) ^ 2 = 1 := by
    intro r hr
    rw [← Finset.prod_pow]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [ArithmeticFunction.moebius_apply_of_squarefree (hS_sq r hr i)]
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  symm
  calc
    ∑ r ∈ Sm, (lambdaToMobiusS2 m S lam r) ^ 2 / ∏ i : Fin k, totientShift (r i)
        = ∑ r ∈ Sm, (∏ i : Fin k, totientShift (r i)) *
            (∑ d ∈ Sm, if ∀ i : Fin k, r i ∣ d i then
              lam d / ∏ i : Fin k, ((d i).totient : ℝ) else 0) ^ 2 := by
          refine Finset.sum_congr rfl fun r hr => ?_
          obtain ⟨hrS, hrm⟩ := Finset.mem_filter.mp hr
          simp only [lambdaToMobiusS2, hrS, hrm, and_self, ↓reduceIte]
          have hsum_eq :
              (∑ d ∈ S with d m = 1 ∧ ∀ i : Fin k, r i ∣ d i,
                lam d / ∏ i : Fin k, ((d i).totient : ℝ)) =
              ∑ d ∈ Sm, if ∀ i : Fin k, r i ∣ d i then
                lam d / ∏ i : Fin k, ((d i).totient : ℝ) else 0 := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext d
            simp only [Sm, Finset.mem_filter, and_assoc]
          rw [hsum_eq, Finset.prod_mul_distrib, mul_pow, mul_pow, hmu_sq r hrS, one_mul]
          have hne := hts_ne r hrS
          field_simp
    _ = ∑ r ∈ Sm, ∑ d ∈ Sm, ∑ e ∈ Sm,
          if (∀ i : Fin k, r i ∣ d i) ∧ (∀ i : Fin k, r i ∣ e i) then
            (∏ i : Fin k, totientShift (r i)) *
              ((lam d / ∏ i : Fin k, ((d i).totient : ℝ)) *
                (lam e / ∏ i : Fin k, ((e i).totient : ℝ)))
          else 0 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases hd : ∀ i : Fin k, r i ∣ d i <;>
            by_cases he : ∀ i : Fin k, r i ∣ e i <;>
            simp [hd, he]
    _ = ∑ d ∈ Sm, ∑ e ∈ Sm, ∑ r ∈ Sm,
          if (∀ i : Fin k, r i ∣ d i) ∧ (∀ i : Fin k, r i ∣ e i) then
            (∏ i : Fin k, totientShift (r i)) *
              ((lam d / ∏ i : Fin k, ((d i).totient : ℝ)) *
                (lam e / ∏ i : Fin k, ((e i).totient : ℝ)))
          else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => Finset.sum_comm
    _ = quadFormS2 m S lam := by
          unfold quadFormS2
          refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => ?_
          obtain ⟨hdS, hdm⟩ := Finset.mem_filter.mp hd
          obtain ⟨heS, _⟩ := Finset.mem_filter.mp he
          rw [← Finset.sum_filter, ← Finset.sum_mul]
          have hset :
              (Sm.filter fun r => (∀ i : Fin k, r i ∣ d i) ∧ (∀ i : Fin k, r i ∣ e i)) =
              Fintype.piFinset fun i : Fin k => (Nat.gcd (d i) (e i)).divisors := by
            ext r
            simp only [Sm, Finset.mem_filter, Fintype.mem_piFinset, Nat.mem_divisors,
              Nat.dvd_gcd_iff]
            constructor
            · rintro ⟨⟨_, _⟩, hrd, hre⟩ i
              exact ⟨⟨hrd i, hre i⟩, Nat.gcd_ne_zero_left (hS_sq d hdS i).ne_zero⟩
            · intro h
              have hrd : ∀ i : Fin k, r i ∣ d i := fun i => (h i).1.1
              have hre : ∀ i : Fin k, r i ∣ e i := fun i => (h i).1.2
              refine ⟨⟨hS_dvd d hdS r hrd, ?_⟩, hrd, hre⟩
              exact Nat.dvd_one.mp (hdm ▸ hrd m)
          rw [hset, ← Finset.prod_univ_sum]
          have hprod_gcd :
              (∏ i : Fin k, ∑ u ∈ (Nat.gcd (d i) (e i)).divisors, totientShift u) =
              ∏ i : Fin k, ((Nat.gcd (d i) (e i)).totient : ℝ) := by
            refine Finset.prod_congr rfl fun i _ => sum_divisors_totientShift _ ?_
            exact (hS_sq d hdS i).squarefree_of_dvd (Nat.gcd_dvd_left _ _)
          rw [hprod_gcd]
          have hrel :
              (∏ i : Fin k, ((Nat.lcm (d i) (e i)).totient : ℝ)) *
                (∏ i : Fin k, ((Nat.gcd (d i) (e i)).totient : ℝ)) =
              (∏ i : Fin k, ((d i).totient : ℝ)) *
                (∏ i : Fin k, ((e i).totient : ℝ)) := by
            rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ => ?_
            exact_mod_cast totient_lcm_mul_totient_gcd (hS_sq d hdS i) (hS_sq e heS i)
          have hpd : (∏ i : Fin k, ((d i).totient : ℝ)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun i _ =>
              Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero
                (hS_sq d hdS i).ne_zero)).ne'
          have hpe : (∏ i : Fin k, ((e i).totient : ℝ)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun i _ =>
              Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero
                (hS_sq e heS i).ne_zero)).ne'
          have hplcm : (∏ i : Fin k, ((Nat.lcm (d i) (e i)).totient : ℝ)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun i _ =>
              Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.lcm_pos
                (Nat.pos_of_ne_zero (hS_sq d hdS i).ne_zero)
                (Nat.pos_of_ne_zero (hS_sq e heS i).ne_zero))).ne'
          field_simp
          linear_combination lam d * lam e * hrel

/-- **Exact diagonalization of `Q₂^(m)`**: when `2 ∣ W` (so `totientShift (r i) > 0` for all
`r ∈ S`), `quadFormS2` diagonalizes as `∑_{r ∈ S, r_m = 1} (y^(m)_r)^2 / ∏ i, totientShift(r_i)`. -/
theorem quadFormS2_eq_sum_sq_mobiusS2 {k W R : ℕ} (h2W : 2 ∣ W) (m : Fin k)
    (lam : (Fin k → ℕ) → ℝ) :
    quadFormS2 m (validDivisorTuples k W R) lam =
      ∑ r ∈ validDivisorTuples k W R with r m = 1,
        (lambdaToMobiusS2 m (validDivisorTuples k W R) lam r) ^ 2 /
          (∏ i : Fin k, totientShift (r i)) :=
  quadFormS2_eq_sum_sq_mobiusS2_of_squarefree (validDivisorTuples k W R)
    (fun _ hx => validDivisorTuples_squarefree hx)
    (fun x hx i h2x =>
      have hcop := ((mem_validDivisorTuples_iff k W R x).mp hx).2.2
      have h2prod : 2 ∣ ∏ j : Fin k, x j :=
        dvd_trans h2x (Finset.dvd_prod_of_mem x (Finset.mem_univ i))
      Nat.Prime.not_dvd_one Nat.prime_two (hcop.gcd_eq_one ▸ Nat.dvd_gcd h2prod h2W))
    (fun _ hd t ht => validDivisorTuples_dvd_mem t hd ht) m lam

private lemma sum_dvd_between_moebius_div_totient {r u : ℕ} (hu : Squarefree u) (hru : r ∣ u) :
    ∑ d ∈ u.divisors with r ∣ d, (μ d : ℝ) * (d : ℝ) / (d.totient : ℝ) =
      (μ u : ℝ) * (r : ℝ) / (u.totient : ℝ) := by
  have hsum : ∀ m : ℕ, Squarefree m →
      ∑ t ∈ m.divisors, (μ t : ℝ) * (t : ℝ) / (t.totient : ℝ) =
        (μ m : ℝ) / (m.totient : ℝ) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      by_cases hm1 : m = 1
      · subst hm1
        simp
      · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
        set k := m / p
        have hpk : p * k = m := Nat.mul_div_cancel' hpm
        have hsq : p.Coprime k ∧ Squarefree p ∧ Squarefree k :=
          Nat.squarefree_mul_iff.mp (hpk ▸ hm)
        have hcop : p.Coprime k := hsq.1
        have hk_sq : Squarefree k := hsq.2.2
        have hk_ne : k ≠ 0 := hk_sq.ne_zero
        have hk_lt : k < m := by
          rw [← hpk]
          exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hk_ne) hp.one_lt
        have hdiv : m.divisors = k.divisors ∪ k.divisors.image (p * ·) := by
          ext d
          simp only [Finset.mem_union, Finset.mem_image, Nat.mem_divisors]
          constructor
          · rintro ⟨hd, _⟩
            by_cases hpd : p ∣ d
            · right
              refine ⟨d / p, ⟨?_, hk_ne⟩, Nat.mul_div_cancel' hpd⟩
              rw [← hpk] at hd
              exact (Nat.mul_dvd_mul_iff_left hp.pos).mp (by rw [Nat.mul_div_cancel' hpd]; exact hd)
            · left
              refine ⟨?_, hk_ne⟩
              rw [← hpk] at hd
              exact (hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd
          · rintro (⟨hdk, _⟩ | ⟨t, ⟨htk, _⟩, rfl⟩)
            · exact ⟨hdk.trans (hpk ▸ dvd_mul_left k p), hm.ne_zero⟩
            · exact ⟨hpk ▸ Nat.mul_dvd_mul_left p htk, hm.ne_zero⟩
        have hdisj : Disjoint k.divisors (k.divisors.image (p * ·)) := by
          rw [Finset.disjoint_left]
          intro d hd1 hd2
          rw [Finset.mem_image] at hd2
          rcases hd2 with ⟨t, _, rfl⟩
          have hpk_dvd : p ∣ k := (dvd_mul_right p t).trans (Nat.mem_divisors.mp hd1).1
          exact (hp.coprime_iff_not_dvd.mp hcop) hpk_dvd
        rw [hdiv, Finset.sum_union hdisj,
          Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
        have hmul_sum :
            ∑ t ∈ k.divisors, (μ (p * t) : ℝ) * ((p * t : ℕ) : ℝ) / ((p * t).totient : ℝ) =
              ((μ p : ℝ) * (p : ℝ) / (p.totient : ℝ)) *
                ∑ t ∈ k.divisors, (μ t : ℝ) * (t : ℝ) / (t.totient : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t ht => ?_
          have hpt : p.Coprime t := hcop.coprime_dvd_right (Nat.mem_divisors.mp ht).1
          rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hpt,
            Nat.totient_mul hpt]
          push_cast
          ring
        rw [hmul_sum, ih k hk_lt hk_sq]
        have hp_fac : 1 + (μ p : ℝ) * (p : ℝ) / (p.totient : ℝ) =
            (μ p : ℝ) / (p.totient : ℝ) := by
          rw [ArithmeticFunction.moebius_apply_prime hp, Nat.totient_prime hp,
            Nat.cast_sub hp.one_le]
          have hp1 : (p : ℝ) - 1 ≠ 0 := by
            have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
            linarith
          push_cast
          field_simp [hp1]
          ring
        have hstep :
            (μ k : ℝ) / (k.totient : ℝ) +
                (μ p : ℝ) * (p : ℝ) / (p.totient : ℝ) * ((μ k : ℝ) / (k.totient : ℝ)) =
              (1 + (μ p : ℝ) * (p : ℝ) / (p.totient : ℝ)) * ((μ k : ℝ) / (k.totient : ℝ)) := by
          ring
        rw [hstep, hp_fac, ← hpk,
          ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
          Nat.totient_mul hcop]
        push_cast
        ring
  set m := u / r
  have hrm : r * m = u := Nat.mul_div_cancel' hru
  have hsq : r.Coprime m ∧ Squarefree r ∧ Squarefree m :=
    Nat.squarefree_mul_iff.mp (hrm ▸ hu)
  have hcop : r.Coprime m := hsq.1
  have hr_pos : 0 < r := Nat.pos_of_ne_zero hsq.2.1.ne_zero
  have hbij :
      ∑ d ∈ u.divisors with r ∣ d, (μ d : ℝ) * (d : ℝ) / (d.totient : ℝ) =
        ∑ t ∈ m.divisors, (μ (r * t) : ℝ) * ((r * t : ℕ) : ℝ) / ((r * t).totient : ℝ) := by
    symm
    refine Finset.sum_bij (fun t _ => r * t) ?_ ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨hrm ▸ Nat.mul_dvd_mul_left r (Nat.mem_divisors.mp ht).1, hu.ne_zero⟩,
        dvd_mul_right r t⟩
    · intro t₁ _ t₂ _ h
      exact Nat.eq_of_mul_eq_mul_left hr_pos h
    · intro d hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      refine ⟨d / r, ?_, Nat.mul_div_cancel' hd.2⟩
      rw [Nat.mem_divisors]
      refine ⟨?_, hsq.2.2.ne_zero⟩
      rw [← hrm] at hd
      exact (Nat.mul_dvd_mul_iff_left hr_pos).mp (by rw [Nat.mul_div_cancel' hd.2]; exact hd.1.1)
    · intro _ _
      rfl
  rw [hbij]
  have hfactor :
      ∑ t ∈ m.divisors, (μ (r * t) : ℝ) * ((r * t : ℕ) : ℝ) / ((r * t).totient : ℝ) =
        ((μ r : ℝ) * (r : ℝ) / (r.totient : ℝ)) *
          ∑ t ∈ m.divisors, (μ t : ℝ) * (t : ℝ) / (t.totient : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hrt : r.Coprime t := hcop.coprime_dvd_right (Nat.mem_divisors.mp ht).1
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hrt,
      Nat.totient_mul hrt]
    push_cast
    ring
  rw [hfactor, hsum m hsq.2.2, ← hrm,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
    Nat.totient_mul hcop]
  push_cast
  ring

/-- **Exact linear relation between `y^(m)` and `y`**: on any downward-closed squarefree support
`S`, when `λ = mobiusToLambda S y`, the `S₂^(m)` transformed variable `y^(m)_r` (for `r ∈ S`,
`r m = 1`) is given explicitly as a linear combination of `y_u` over `u ∈ S` with
`∀ i, r i ∣ u i`. -/
theorem lambdaToMobiusS2_eq_linear_mobius_of_squarefree {k : ℕ} (S : Finset (Fin k → ℕ))
    (hS_sq : ∀ x ∈ S, ∀ i : Fin k, Squarefree (x i))
    (hS_dvd : ∀ d ∈ S, ∀ r : Fin k → ℕ, (∀ i : Fin k, r i ∣ d i) → r ∈ S)
    (m : Fin k) (y : (Fin k → ℕ) → ℝ) (r : Fin k → ℕ) (hr : r ∈ S) (hrm : r m = 1) :
    lambdaToMobiusS2 m S (mobiusToLambda S y) r =
      (∏ i : Fin k, (μ (r i) : ℝ) * totientShift (r i) * (r i : ℝ)) *
        ∑ u ∈ S with ∀ i : Fin k, r i ∣ u i,
          ((∏ i ∈ Finset.univ.erase m, (μ (u i) : ℝ)) * y u) /
            (((u m).totient : ℝ) * ∏ i ∈ Finset.univ.erase m, ((u i).totient : ℝ) ^ 2) := by
  rw [lambdaToMobiusS2, ite_eq_left ⟨hr, hrm⟩]
  have hsum_d :
      ∑ d ∈ S with d m = 1 ∧ ∀ i : Fin k, r i ∣ d i,
        mobiusToLambda S y d / (∏ i : Fin k, ((d i).totient : ℝ)) =
      ∑ d ∈ S with d m = 1 ∧ ∀ i : Fin k, r i ∣ d i,
        ∑ u ∈ S with ∀ i : Fin k, d i ∣ u i,
          (∏ i : Fin k, (μ (d i) : ℝ) * (d i : ℝ) / ((d i).totient : ℝ)) *
            (y u / (∏ i : Fin k, ((u i).totient : ℝ))) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdS : d ∈ S := (Finset.mem_filter.mp hd).1
    rw [mobiusToLambda, ite_eq_left hdS, mul_div_right_comm, Finset.mul_sum,
        Finset.prod_div_distrib]
  rw [hsum_d]
  have hswap :
      ∑ d ∈ S with d m = 1 ∧ ∀ i : Fin k, r i ∣ d i,
        ∑ u ∈ S with ∀ i : Fin k, d i ∣ u i,
          (∏ i : Fin k, (μ (d i) : ℝ) * (d i : ℝ) / ((d i).totient : ℝ)) *
            (y u / (∏ i : Fin k, ((u i).totient : ℝ))) =
      ∑ u ∈ S with ∀ i : Fin k, r i ∣ u i,
        (∑ d ∈ S with d m = 1 ∧ (∀ i : Fin k, r i ∣ d i) ∧ (∀ i : Fin k, d i ∣ u i),
          ∏ i : Fin k, (μ (d i) : ℝ) * (d i : ℝ) / ((d i).totient : ℝ)) *
            (y u / (∏ i : Fin k, ((u i).totient : ℝ))) := by
    simp_rw [Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
    have hL :
        ∑ d ∈ S, (if d m = 1 ∧ ∀ i : Fin k, r i ∣ d i then
          ∑ u ∈ S, if ∀ i : Fin k, d i ∣ u i then
            (∏ i : Fin k, (μ (d i) : ℝ) * (d i : ℝ) / ((d i).totient : ℝ)) *
              (y u / (∏ i : Fin k, ((u i).totient : ℝ))) else 0 else 0) =
        ∑ d ∈ S, ∑ u ∈ S,
          if (d m = 1 ∧ ∀ i : Fin k, r i ∣ d i) ∧ (∀ i : Fin k, d i ∣ u i) then
            (∏ i : Fin k, (μ (d i) : ℝ) * (d i : ℝ) / ((d i).totient : ℝ)) *
              (y u / (∏ i : Fin k, ((u i).totient : ℝ))) else 0 := by
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases h : d m = 1 ∧ ∀ i : Fin k, r i ∣ d i <;> simp [h]
    rw [hL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hru : ∀ i : Fin k, r i ∣ u i
    · rw [ite_eq_left hru]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hd1 : d m = 1 ∧ ∀ i : Fin k, r i ∣ d i <;>
        by_cases hd2 : ∀ i : Fin k, d i ∣ u i <;> simp [hd1, hd2]
    · rw [ite_eq_right hru, Finset.sum_eq_zero]
      intro d _
      rw [ite_eq_right]
      rintro ⟨⟨_, hrd⟩, hdu⟩
      exact hru fun i => dvd_trans (hrd i) (hdu i)
  rw [hswap]
  have hinner :
      ∀ u ∈ S.filter (fun u => ∀ i : Fin k, r i ∣ u i),
        (∑ d ∈ S with d m = 1 ∧ (∀ i : Fin k, r i ∣ d i) ∧ (∀ i : Fin k, d i ∣ u i),
          ∏ i : Fin k, (μ (d i) : ℝ) * (d i : ℝ) / ((d i).totient : ℝ)) *
            (y u / (∏ i : Fin k, ((u i).totient : ℝ))) =
        (∏ i : Fin k, (r i : ℝ)) *
          (((∏ i ∈ Finset.univ.erase m, (μ (u i) : ℝ)) * y u) /
            (((u m).totient : ℝ) * ∏ i ∈ Finset.univ.erase m, ((u i).totient : ℝ) ^ 2)) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huS, hru⟩
    have hu_sq : ∀ i : Fin k, Squarefree (u i) := hS_sq u huS
    let T : Fin k → Finset ℕ := fun i =>
      if i = m then {1} else (u i).divisors.filter (fun x => r i ∣ x)
    have hset :
        S.filter (fun d => d m = 1 ∧ (∀ i : Fin k, r i ∣ d i) ∧ (∀ i : Fin k, d i ∣ u i)) =
        Fintype.piFinset T := by
      ext d
      simp only [Finset.mem_filter, Fintype.mem_piFinset, T]
      constructor
      · rintro ⟨_, hdm, hrd, hdu⟩ i
        by_cases him : i = m
        · subst him; simp [hdm]
        · rw [ite_eq_right him, Finset.mem_filter, Nat.mem_divisors]
          exact ⟨⟨hdu i, (hu_sq i).ne_zero⟩, hrd i⟩
      · intro hd
        have hdm : d m = 1 := by simpa using hd m
        have hrd : ∀ i : Fin k, r i ∣ d i := by
          intro i
          by_cases him : i = m
          · subst him; simp [hrm, hdm]
          · have hi := hd i; rw [ite_eq_right him, Finset.mem_filter] at hi; exact hi.2
        have hdu : ∀ i : Fin k, d i ∣ u i := by
          intro i
          by_cases him : i = m
          · subst him; simp [hdm]
          · have hi := hd i
            rw [ite_eq_right him, Finset.mem_filter, Nat.mem_divisors] at hi
            exact hi.1.1
        exact ⟨hS_dvd u huS d hdu, hdm, hrd, hdu⟩
    rw [hset, ← Finset.prod_univ_sum T (fun _ x => (μ x : ℝ) * (x : ℝ) / (x.totient : ℝ))]
    have hprod_eval :
        (∏ i : Fin k, ∑ x ∈ T i, (μ x : ℝ) * (x : ℝ) / (x.totient : ℝ)) =
        ∏ i ∈ Finset.univ.erase m, ((μ (u i) : ℝ) * (r i : ℝ) / ((u i).totient : ℝ)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
      have hm_val : ∑ x ∈ T m, (μ x : ℝ) * (x : ℝ) / (x.totient : ℝ) = 1 := by
        simp [T]
      rw [hm_val, one_mul]
      refine Finset.prod_congr rfl fun i hi => ?_
      have him : i ≠ m := (Finset.mem_erase.mp hi).1
      simp only [T, ite_eq_right him]
      exact sum_dvd_between_moebius_div_totient (hu_sq i) (hru i)
    rw [hprod_eval]
    have hr_prod : ∏ i ∈ Finset.univ.erase m, (r i : ℝ) = ∏ i : Fin k, (r i : ℝ) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i => (r i : ℝ)) (Finset.mem_univ m),
        hrm, Nat.cast_one, one_mul]
    have hu_tot :
        ∏ i : Fin k, ((u i).totient : ℝ) =
        ((u m).totient : ℝ) * ∏ i ∈ Finset.univ.erase m, ((u i).totient : ℝ) :=
      (Finset.mul_prod_erase Finset.univ (fun i => ((u i).totient : ℝ)) (Finset.mem_univ m)).symm
    have hsq :
        (∏ i ∈ Finset.univ.erase m, ((u i).totient : ℝ)) *
          (∏ i ∈ Finset.univ.erase m, ((u i).totient : ℝ)) =
        ∏ i ∈ Finset.univ.erase m, ((u i).totient : ℝ) ^ 2 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => (sq _).symm
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, hr_prod, hu_tot]
    rw [div_mul_div_comm, ← hsq]
    ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← mul_assoc, ← Finset.prod_mul_distrib]

/-- **Exact linear relation between `y^(m)` and `y`** on `validDivisorTuples k W R`: when
`λ = mobiusToLambda S y`, the `S₂^(m)` transformed variable `y^(m)_r` (for `r ∈ S`, `r m = 1`)
is given explicitly as a linear combination of `y_u` over `u ∈ S` with `∀ i, r i ∣ u i`. -/
theorem lambdaToMobiusS2_eq_linear_mobius {k W R : ℕ} (m : Fin k)
    (y : (Fin k → ℕ) → ℝ) (r : Fin k → ℕ)
    (hr : r ∈ validDivisorTuples k W R) (hrm : r m = 1) :
    lambdaToMobiusS2 m (validDivisorTuples k W R)
        (mobiusToLambda (validDivisorTuples k W R) y) r =
      (∏ i : Fin k, (μ (r i) : ℝ) * totientShift (r i) * (r i : ℝ)) *
        ∑ u ∈ validDivisorTuples k W R with ∀ i : Fin k, r i ∣ u i,
          ((∏ i ∈ Finset.univ.erase m, (μ (u i) : ℝ)) * y u) /
            (((u m).totient : ℝ) * ∏ i ∈ Finset.univ.erase m, ((u i).totient : ℝ) ^ 2) :=
  lambdaToMobiusS2_eq_linear_mobius_of_squarefree (validDivisorTuples k W R)
    (fun _ hx => validDivisorTuples_squarefree hx)
    (fun _ hd t ht => validDivisorTuples_dvd_mem t hd ht) m y r hr hrm

/-! ### Section 4: Sieve Sums and Cross-Coprime Quadratic Forms -/

/-- The total sieve weight sum `S₁` over `n ∈ (N, N + X]` with `n ≡ v₀ [MOD W]`. -/
@[expose] def sieveSumS1 {k : ℕ} (h : Fin k → ℕ) (W v₀ N X : ℕ) (S : Finset (Fin k → ℕ))
    (lam : (Fin k → ℕ) → ℝ) : ℝ :=
  ∑ n ∈ (Finset.Ioc N (N + X)).filter (fun n => n ≡ v₀ [MOD W]),
    sieveWeight h S lam n

/-- The total `S₁` sieve sum over the empty support vanishes identically. -/
@[simp] lemma sieveSumS1_empty {k : ℕ} (h : Fin k → ℕ) (W v₀ N X : ℕ)
    (lam : (Fin k → ℕ) → ℝ) :
    sieveSumS1 h W v₀ N X ∅ lam = 0 := by
  simp [sieveSumS1]

/-- The cross-coprime `S₁` quadratic form, restricted to pairs `(d, e)` with `d i` coprime
to `e j` for all `i ≠ j`. -/
@[expose] noncomputable def quadFormS1Coprime {k : ℕ} (S : Finset (Fin k → ℕ))
    (lam : (Fin k → ℕ) → ℝ) : ℝ :=
  ∑ d ∈ S, ∑ e ∈ S,
    if ∀ i j : Fin k, i ≠ j → Nat.Coprime (d i) (e j) then
      lam d * lam e / (∏ i : Fin k, (Nat.lcm (d i) (e i) : ℝ))
    else 0

/-- The cross-coprime `S₁` quadratic form over the empty support is zero. -/
@[simp] lemma quadFormS1Coprime_empty {k : ℕ} (lam : (Fin k → ℕ) → ℝ) :
    quadFormS1Coprime (∅ : Finset (Fin k → ℕ)) lam = 0 := by
  simp [quadFormS1Coprime]

/-! ### Non-Vacuity Witness -/

private example :
    IsAdmissibleTuple (![0, 2] : Fin 2 → ℕ) ∧
      (∃ v₀ < 6, (∀ i : Fin 2, Nat.Coprime (v₀ + ![0, 2] i) 6) ∧
        Pairwise (fun i j : Fin 2 =>
          Nat.Coprime ((v₀ + 6) + ![0, 2] i) ((v₀ + 6) + ![0, 2] j))) ∧
      (![1, 5] : Fin 2 → ℕ) ∈ validDivisorTuples 2 6 6 := by
  have hadm : IsAdmissibleTuple (![0, 2] : Fin 2 → ℕ) := by
    intro p hp
    by_cases hp2 : p = 2
    · subst hp2
      refine ⟨1, fun i => ?_⟩
      fin_cases i <;> decide
    · refine ⟨2, fun i => ?_⟩
      fin_cases i
      · intro h
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      · intro h
        have h2 : p ∣ 2 := by
          have h4 : p ∣ 2 * 2 := by simpa using h
          exact (hp.dvd_mul.mp h4).elim id id
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
  obtain ⟨v₀, hv₀_lt, hv₀_cop⟩ :=
    exists_wTrick_residue (![0, 2] : Fin 2 → ℕ) 6 hadm (by decide)
  have hdiff : ∀ i j : Fin 2, i ≠ j → ∀ p : ℕ, p.Prime →
      p ∣ Nat.dist ((![0, 2] : Fin 2 → ℕ) i) ((![0, 2] : Fin 2 → ℕ) j) → p ∣ 6 := by
    intro i j hij p hp hdvd
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · have hp2 : p ∣ 2 := by simpa [Nat.dist] using hdvd
      have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
      subst this
      decide
    · have hp2 : p ∣ 2 := by simpa [Nat.dist] using hdvd
      have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
      subst this
      decide
    · exact absurd rfl hij
  have hw := wTrick_coprime_and_pairwise_coprime (![0, 2] : Fin 2 → ℕ) 6 v₀ (v₀ + 6) hv₀_cop
    (by simp [Nat.ModEq]) hdiff
  refine ⟨hadm, ⟨v₀, hv₀_lt, hv₀_cop, hw.2⟩, ?_⟩
  rw [mem_validDivisorTuples_iff, Fin.prod_univ_two]
  refine ⟨by decide, ?_, by decide⟩
  simpa using (by decide : Nat.Prime 5).squarefree

end PaperLib.NumberTheory.Sieve.MaynardTaoFdn.MultidimSelbergWeights
