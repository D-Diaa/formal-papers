/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Localization.Integral

/-!
# Polynomial Weight Idempotents and Universal Lagrange Decomposition

This module develops the universal weight-projection algebra over any commutative ring `R` in
which `q!` is invertible (in particular `ℤ_{(r)}` for any prime `r > q`):

1. **Iterated forward differences (`finiteDiff`)**: alternating subset formula, vanishing on
   monomials of degree `< d`, and uniqueness of functions annihilated by `Δ^{q+1}` that vanish on
   `{0, …, q}`.
2. **Localization `ℤ_{(r)}` (`IntLocalizedAt`)**: primality of `(r)`, invertibility of integers
   coprime to `r` and of `q!` for `q < r`, and regularity of nonzero integers.
3. **Universal weight idempotents (`weightCoeff`, `weightProj`, `weightAnnPoly`)**: Lagrange
   interpolation on `{0, …, q}` produces universal coefficients `weightCoeff R q hq w i : R` such
   that every multiplicative family `φ : ℤ → Module.End R M` annihilated by `Δ^{d+1}` (`d ≤ q`)
   splits canonically into pairwise orthogonal idempotents `φ k = ∑_{w=0}^q k^w • e_w`.
   Consequently, nilpotence of the weight-`1` projector `e_1` forces `e_1 = 0` and annihilates `M`
   by the squarefree polynomial `∏_{w=2}^q (X - k^w)` evaluated at `φ k` without Jordan blocks.

## Main definitions

* `finiteDiff`: iterated forward difference operator.
* `IntLocalizedAt`: the localization `ℤ_{(r)}` of `ℤ`
  at a prime `r`.
* `weightAnnPoly`: the squarefree monic polynomial
  `∏_{w=2}^q (X - k^w)` over `R`.
* `weightCoeff`: universal Lagrange interpolation
  coefficients for extracting pure-weight components.
* `weightProj`: canonical weight-`w` projector
  associated to a multiplicative endomorphism family.

## Main results

* `weightProj_mul_weightProj`: orthogonality and
  idempotency of weight projectors.
* `aeval_weightAnnPoly_eq_zero_of_weightProj_one_pow`:
  squarefree polynomial annihilation `∏_{w=2}^q (φ k - k^w) = 0` from nilpotence of `e_1`.
* `weightProj_one_eq_zero_of_aeval_weightAnnPoly`:
  extraction of `e_1 = 0` over `ℤ_{(r)}` (`r > q`) from squarefree annihilation in degrees `≤ q`.

## References

* A. Dold and D. Puppe, *Homologie nicht-additiver Funktoren. Anwendungen*, Ann. Inst. Fourier
  **11** (1961), 201–312.
* J.-P. Serre, *Groupes d'homotopie et classes de groupes abéliens*, Ann. of Math. (2) **58**
  (1953), 258–294.
-/

public section

noncomputable section

namespace PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PowerWeightAlgebra

/-! ### 1. Iterated Forward Differences -/

section FiniteDiff

variable {M : Type*} [AddCommGroup M]

/-- The `n`-th iterated forward difference operator `(Δ^n f)(k)` on functions `f : ℤ → M`. -/
@[expose]
def finiteDiff : ℕ → (ℤ → M) → ℤ → M
  | 0, f, k => f k
  | n + 1, f, k => finiteDiff n f (k + 1) - finiteDiff n f k

@[simp]
theorem finiteDiff_zero (f : ℤ → M) (k : ℤ) : finiteDiff 0 f k = f k := rfl

@[simp]
theorem finiteDiff_succ (n : ℕ) (f : ℤ → M) (k : ℤ) :
    finiteDiff (n + 1) f k = finiteDiff n f (k + 1) - finiteDiff n f k := rfl

theorem finiteDiff_add (n : ℕ) (f g : ℤ → M) (k : ℤ) :
    finiteDiff n (fun x ↦ f x + g x) k = finiteDiff n f k + finiteDiff n g k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [finiteDiff_succ, ih]
    abel

theorem finiteDiff_sub (n : ℕ) (f g : ℤ → M) (k : ℤ) :
    finiteDiff n (fun x ↦ f x - g x) k = finiteDiff n f k - finiteDiff n g k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [finiteDiff_succ, ih]
    abel

theorem finiteDiff_zero_fun (n : ℕ) (k : ℤ) : finiteDiff n (fun _ : ℤ ↦ (0 : M)) k = 0 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [finiteDiff_succ, ih]

theorem finiteDiff_smul {R : Type*} [Ring R] [Module R M] (n : ℕ) (c : R) (f : ℤ → M) (k : ℤ) :
    finiteDiff n (fun x ↦ c • f x) k = c • finiteDiff n f k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [finiteDiff_succ, ih, smul_sub]

theorem finiteDiff_sum {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → ℤ → M) (k : ℤ) :
    finiteDiff n (fun x ↦ ∑ i ∈ s, f i x) k = ∑ i ∈ s, finiteDiff n (f i) k := by
  classical
  induction s using Finset.induction with
  | empty => simp [finiteDiff_zero_fun]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [finiteDiff_add, ih]

theorem finiteDiff_map {N : Type*} [AddCommGroup N] (φ : M →+ N) (n : ℕ) (f : ℤ → M) (k : ℤ) :
    finiteDiff n (fun x ↦ φ (f x)) k = φ (finiteDiff n f k) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [finiteDiff_succ, ih, map_sub]

theorem finiteDiff_eq_zero_of_le {m n : ℕ} (hmn : m ≤ n) {f : ℤ → M}
    (hf : ∀ k, finiteDiff m f k = 0) (k : ℤ) : finiteDiff n f k = 0 := by
  induction hmn generalizing k with
  | refl => exact hf k
  | step _ ih => simp [finiteDiff_succ, ih]

/-- Bijection splitting `Finset (Fin (n + 1))` according to membership of `Fin.last n`. -/
def finsetSuccSplit (n : ℕ) :
    Finset (Fin (n + 1)) ≃ Finset (Fin n) ⊕ Finset (Fin n) where
  toFun s :=
    if Fin.last n ∈ s then
      Sum.inl (s.preimage Fin.castSucc (Fin.castSucc_injective n).injOn)
    else
      Sum.inr (s.preimage Fin.castSucc (Fin.castSucc_injective n).injOn)
  invFun x :=
    match x with
    | Sum.inl s => insert (Fin.last n) (s.map Fin.castSuccEmb)
    | Sum.inr s => s.map Fin.castSuccEmb
  left_inv s := by
    by_cases h : Fin.last n ∈ s
    · simp only [h, ↓reduceIte]
      ext i
      simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_preimage, Fin.castSuccEmb_apply]
      refine i.lastCases (by simp [h]) fun j ↦ by simp [Fin.castSucc_ne_last]
    · simp only [h, ↓reduceIte]
      ext i
      simp only [Finset.mem_map, Finset.mem_preimage, Fin.castSuccEmb_apply]
      refine i.lastCases (by simp [h, Fin.castSucc_ne_last]) fun j ↦ by simp
  right_inv x := by
    rcases x with s | s
    · have hmem : Fin.last n ∈ insert (Fin.last n) (s.map Fin.castSuccEmb) :=
        Finset.mem_insert_self _ _
      simp only [hmem, ↓reduceIte]
      congr 1
      ext j
      simp [Fin.castSucc_ne_last]
    · have hmem : Fin.last n ∉ s.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
      simp only [hmem, ↓reduceIte]
      congr 1
      ext j
      simp

@[simp]
theorem finsetSuccSplit_symm_inl (n : ℕ) (s : Finset (Fin n)) :
    (finsetSuccSplit n).symm (Sum.inl s) = insert (Fin.last n) (s.map Fin.castSuccEmb) := by
  rfl

@[simp]
theorem finsetSuccSplit_symm_inr (n : ℕ) (s : Finset (Fin n)) :
    (finsetSuccSplit n).symm (Sum.inr s) = s.map Fin.castSuccEmb := by
  rfl

/-- Explicit alternating subset formula for the `n`-th forward difference:
`(Δ^n f)(k) = ∑_{s ⊆ Fin n} (-1)^{n - |s|} f(k + |s|)`. -/
theorem finiteDiff_eq_sum_finset (n : ℕ) (f : ℤ → M) (k : ℤ) :
    finiteDiff n f k =
      ∑ s : Finset (Fin n), (-1 : ℤ) ^ (n - s.card) • f (k + (s.card : ℤ)) := by
  induction n generalizing k with
  | zero =>
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext s
      rw [Finset.mem_singleton]
      exact ⟨fun _ ↦ Finset.eq_empty_of_isEmpty s, fun _ ↦ Finset.mem_univ s⟩
    rw [huniv]
    simp
  | succ n ih =>
    rw [finiteDiff_succ, ih (k + 1), ih k]
    let e := finsetSuccSplit n
    have hsum :
        (∑ s : Finset (Fin (n + 1)), (-1 : ℤ) ^ (n + 1 - s.card) • f (k + (s.card : ℤ))) =
          ∑ x : Finset (Fin n) ⊕ Finset (Fin n),
            (-1 : ℤ) ^ (n + 1 - (e.symm x).card) • f (k + ((e.symm x).card : ℤ)) :=
      (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm
    rw [hsum, Fintype.sum_sum_type, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hnot : Fin.last n ∉ s.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
      have hcard : (e.symm (Sum.inl s)).card = s.card + 1 := by
        simp [e, finsetSuccSplit, Finset.card_insert_of_notMem hnot]
      rw [hcard, Nat.add_sub_add_right]
      push_cast
      rw [add_assoc, add_comm (s.card : ℤ) 1]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hcard : (e.symm (Sum.inr s)).card = s.card := by simp [e, finsetSuccSplit]
      have hle : s.card ≤ n := by simpa using s.card_le_univ
      rw [hcard, Nat.sub_add_comm hle, pow_succ, mul_neg_one, neg_smul]

/-- Forward difference of a monomial `k ↦ (k : R)^m` vanishes once the order `d` exceeds `m`. -/
theorem finiteDiff_pow_eq_zero {R : Type*} [CommRing R] {m d : ℕ} (hmd : m < d) (k : ℤ) :
    finiteDiff d (fun x : ℤ ↦ (x : R) ^ m) k = 0 := by
  induction m using Nat.strong_induction_on generalizing d k with
  | _ m ih =>
    rcases d with _ | d
    · omega
    · rw [finiteDiff_succ]
      have hstep : ∀ x : ℤ,
          ((x + 1 : ℤ) : R) ^ m - (x : R) ^ m =
            ∑ j ∈ Finset.range m, ((m.choose j : ℕ) : R) • (x : R) ^ j := by
        intro x
        push_cast
        rw [add_pow, Finset.sum_range_succ]
        simp only [one_pow, Nat.choose_self, Nat.cast_one, mul_one, add_sub_cancel_right,
          smul_eq_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hshift :
          finiteDiff d (fun x : ℤ ↦ (x : R) ^ m) (k + 1) -
            finiteDiff d (fun x : ℤ ↦ (x : R) ^ m) k =
          finiteDiff d (fun x : ℤ ↦ ((x + 1 : ℤ) : R) ^ m - (x : R) ^ m) k := by
        have h1 : finiteDiff d (fun x : ℤ ↦ (x : R) ^ m) (k + 1) =
            finiteDiff d (fun x : ℤ ↦ ((x + 1 : ℤ) : R) ^ m) k := by
          clear hstep hmd ih
          induction d generalizing k with
          | zero => rfl
          | succ d hd => simp [finiteDiff_succ, hd]
        rw [h1, finiteDiff_sub]
      rw [hshift, show (fun x : ℤ ↦ ((x + 1 : ℤ) : R) ^ m - (x : R) ^ m) =
        (fun x : ℤ ↦ ∑ j ∈ Finset.range m, ((m.choose j : ℕ) : R) • (x : R) ^ j) from
        funext hstep, finiteDiff_sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [finiteDiff_smul, ih j hj (by omega), smul_zero]

/-- A function `g : ℤ → M` annihilated by `finiteDiff (q + 1)` that vanishes on `{0, …, q}`
vanishes identically on `ℤ`. -/
theorem eq_zero_of_finiteDiff_eq_zero_of_eq_zero_range {q : ℕ} {g : ℤ → M}
    (hg : ∀ k, finiteDiff (q + 1) g k = 0)
    (h0 : ∀ i : ℕ, i ≤ q → g i = 0) (k : ℤ) : g k = 0 := by
  have hrec : ∀ a : ℤ,
      ∑ s : Finset (Fin (q + 1)), (-1 : ℤ) ^ (q + 1 - s.card) • g (a + (s.card : ℤ)) = 0 :=
    fun a ↦ by rw [← finiteDiff_eq_sum_finset, hg a]
  have hnat : ∀ n : ℕ, g n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n ≤ q
      · exact h0 n hn
      · let a : ℤ := (n - (q + 1) : ℕ)
        have ha : a + ((q + 1 : ℕ) : ℤ) = (n : ℤ) := by
          dsimp [a]
          omega
        have hsum := hrec a
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Finset.univ : Finset (Fin (q + 1))))]
          at hsum
        have hrest :
            ∑ s ∈ Finset.univ.erase (Finset.univ : Finset (Fin (q + 1))),
              (-1 : ℤ) ^ (q + 1 - s.card) • g (a + (s.card : ℤ)) = 0 := by
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          have hne : s ≠ Finset.univ := (Finset.mem_erase.1 hs).1
          have hlt : s.card < q + 1 := by
            have hle : s.card ≤ q + 1 := by simpa using s.card_le_univ
            have hne' : s.card ≠ q + 1 := fun hcard ↦ hne <| Finset.eq_univ_of_card s (by simpa)
            omega
          have hval : a + (s.card : ℤ) = ((n - (q + 1) + s.card : ℕ) : ℤ) := by omega
          rw [hval, ih (n - (q + 1) + s.card) (by omega), smul_zero]
        rw [hrest, add_zero] at hsum
        have hcard : (Finset.univ : Finset (Fin (q + 1))).card = q + 1 := by simp
        rw [hcard, Nat.sub_self, pow_zero, one_smul, ha] at hsum
        exact hsum
  cases k with
  | ofNat n => exact hnat n
  | negSucc n =>
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have hsum := hrec (Int.negSucc n)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin (q + 1))))] at hsum
      have hrest :
          ∑ s ∈ Finset.univ.erase (∅ : Finset (Fin (q + 1))),
            (-1 : ℤ) ^ (q + 1 - s.card) • g (Int.negSucc n + (s.card : ℤ)) = 0 := by
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hpos : 0 < s.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2
          (Finset.mem_erase.1 hs).1)
        by_cases hge : n + 1 ≤ s.card
        · have hval : Int.negSucc n + (s.card : ℤ) = ((s.card - (n + 1) : ℕ) : ℤ) := by omega
          rw [hval, hnat, smul_zero]
        · have hval : Int.negSucc n + (s.card : ℤ) = Int.negSucc (n - s.card) := by omega
          rw [hval, ih (n - s.card) (by omega), smul_zero]
      rw [hrest, add_zero, Finset.card_empty, Nat.sub_zero, Nat.cast_zero, add_zero] at hsum
      have hunit : (-1 : ℤ) ^ (q + 1) * (-1 : ℤ) ^ (q + 1) = 1 := by
        rw [← mul_pow]
        norm_num
      have hmul := congrArg (fun x : M ↦ (-1 : ℤ) ^ (q + 1) • x) hsum
      rw [smul_smul, hunit, one_smul, smul_zero] at hmul
      exact hmul

end FiniteDiff

/-! ### 2. Localization `ℤ_{(r)}` and Universal Weight Projectors -/

section IntLocalizedAt

/-- The prime ideal `(r)` in `ℤ` is prime whenever `r : ℕ` is prime. -/
theorem isPrime_intPrimeIdeal {r : ℕ} (hr : r.Prime) :
    (Ideal.span {(r : ℤ)}).IsPrime := by
  rw [Ideal.span_singleton_prime (Nat.cast_ne_zero.2 hr.ne_zero)]
  exact Nat.prime_iff_prime_int.1 hr

/-- The localization `ℤ_{(r)}` of `ℤ` at a prime `r : ℕ`. -/
abbrev IntLocalizedAt (r : ℕ) (hr : r.Prime) : Type :=
  @Localization.AtPrime ℤ _ (Ideal.span {(r : ℤ)}) (isPrime_intPrimeIdeal hr)

/-- Any integer not divisible by `r` becomes a unit in `ℤ_{(r)}`. -/
theorem isUnit_intCast_intLocalizedAt {r : ℕ} (hr : r.Prime) {z : ℤ}
    (hz : ¬ (r : ℤ) ∣ z) : IsUnit (z : IntLocalizedAt r hr) := by
  let _ : (Ideal.span {(r : ℤ)}).IsPrime := isPrime_intPrimeIdeal hr
  have hmem : z ∈ (Ideal.span {(r : ℤ)}).primeCompl := fun h ↦
    hz (Ideal.mem_span_singleton.1 h)
  simpa [IntLocalizedAt] using
    (IsLocalization.map_units (Localization.AtPrime (Ideal.span {(r : ℤ)})) ⟨z, hmem⟩)

/-- Every positive natural number `n < r` is a unit in `ℤ_{(r)}`. -/
theorem isUnit_natCast_intLocalizedAt {r : ℕ} (hr : r.Prime) {n : ℕ}
    (hn0 : 0 < n) (hnr : n < r) : IsUnit (n : IntLocalizedAt r hr) := by
  have hdvd : ¬ (r : ℤ) ∣ (n : ℤ) := by
    rw [Int.ofNat_dvd]
    exact Nat.not_dvd_of_pos_of_lt hn0 hnr
  simpa using isUnit_intCast_intLocalizedAt hr hdvd

/-- For every `q < r` with `r` prime, `q!` is a unit in `ℤ_{(r)}`. -/
theorem isUnit_factorial_intLocalizedAt {r q : ℕ} (hr : r.Prime) (hqr : q < r) :
    IsUnit (q.factorial : IntLocalizedAt r hr) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact (isUnit_natCast_intLocalizedAt hr (Nat.succ_pos q) hqr).mul (ih (by omega))

/-- Every nonzero natural number is a nonzerodivisor in `ℤ_{(r)}`. -/
theorem isSMulRegular_natCast_intLocalizedAt {r n : ℕ} (hr : r.Prime) (hn : n ≠ 0) :
    IsSMulRegular (IntLocalizedAt r hr) (n : IntLocalizedAt r hr) := by
  let _ : (Ideal.span {(r : ℤ)}).IsPrime := isPrime_intPrimeIdeal hr
  have hinj : Function.Injective (algebraMap ℤ (IntLocalizedAt r hr)) :=
    IsLocalization.injective (IntLocalizedAt r hr)
      (Ideal.span {(r : ℤ)}).primeCompl_le_nonZeroDivisors
  have hne : (n : IntLocalizedAt r hr) ≠ 0 := by
    intro h
    have h0 : algebraMap ℤ (IntLocalizedAt r hr) (n : ℤ) =
        algebraMap ℤ (IntLocalizedAt r hr) 0 := by simpa using h
    exact hn (Int.ofNat.inj (hinj h0))
  exact IsSMulRegular.of_ne_zero hne

end IntLocalizedAt

section UniversalWeights

/-- The squarefree monic polynomial `∏_{w=2}^q (X - k^w)` over a commutative ring `R`. -/
@[expose]
def weightAnnPoly (R : Type*) [CommRing R] (k : ℤ) (q : ℕ) : Polynomial R :=
  ∏ w ∈ Finset.Icc 2 q, (Polynomial.X - Polynomial.C ((k : R) ^ w))

section PolyEval

variable {R : Type*} [CommRing R]

/-- Evaluating `weightAnnPoly R k q` at `k^u` vanishes for every `2 ≤ u ≤ q`. -/
theorem eval_weightAnnPoly_pow {k : ℤ} {q u : ℕ} (hu : u ∈ Finset.Icc 2 q) :
    (weightAnnPoly R k q).eval ((k : R) ^ u) = 0 := by
  rw [weightAnnPoly, Polynomial.eval_prod]
  exact Finset.prod_eq_zero hu (by simp)

/-- Evaluating `Polynomial.aeval T P` on an eigenvector (`T * e = c • e`) acts by `P.eval c`. -/
theorem aeval_mul_of_mul_eq_smul {M : Type*} [AddCommGroup M] [Module R M]
    {T e : Module.End R M} {c : R} (h : T * e = c • e) (P : Polynomial R) :
    Polynomial.aeval T P * e = P.eval c • e := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, add_mul, ihp, ihq, Polynomial.eval_add, add_smul]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, smul_mul_assoc]
    have hpow : T ^ n * e = c ^ n • e := by
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [pow_succ', mul_assoc, ihn, mul_smul_comm, h, smul_smul, pow_succ', mul_comm]
    rw [hpow, smul_smul]

/-- Polynomial evaluation commutes with any linear map intertwining two endomorphisms. -/
theorem comp_aeval_of_comm {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {T₁ : Module.End R M} {T₂ : Module.End R N}
    (f : M →ₗ[R] N) (hf : f.comp T₁ = T₂.comp f) (P : Polynomial R) :
    f.comp (Polynomial.aeval T₁ P) = (Polynomial.aeval T₂ P).comp f := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, ihp, ihq]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul,
      LinearMap.comp_smul, LinearMap.smul_comp]
    congr 1
    induction n with
    | zero => simp [Module.End.one_eq_id]
    | succ n ihn =>
      rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← LinearMap.comp_assoc, ihn, LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc]

private theorem isUnit_natCast_of_isUnit_factorial {q m : ℕ} (hq : IsUnit (q.factorial : R))
    (hm0 : 0 < m) (hmq : m ≤ q) : IsUnit (m : R) := by
  obtain ⟨c, hc⟩ := Nat.dvd_factorial hm0 hmq
  have hmul : (q.factorial : R) = (m : R) * (c : R) := by
    rw [hc, Nat.cast_mul]
  rw [hmul] at hq
  exact isUnit_of_mul_isUnit_left hq

private theorem isUnit_sub_natCast_of_isUnit_factorial {q i j : ℕ} (hq : IsUnit (q.factorial : R))
    (hi : i ≤ q) (hj : j ≤ q) (hne : i ≠ j) : IsUnit ((i : R) - (j : R)) := by
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hu := isUnit_natCast_of_isUnit_factorial hq (m := j - i) (by omega) (by omega)
    have heq : (i : R) - (j : R) = -((j - i : ℕ) : R) := by
      rw [Nat.cast_sub hij.le]
      ring
    rw [heq]
    exact hu.neg
  · have hu := isUnit_natCast_of_isUnit_factorial hq (m := i - j) (by omega) (by omega)
    have heq : (i : R) - (j : R) = ((i - j : ℕ) : R) := by
      rw [Nat.cast_sub hji.le]
    rw [heq]
    exact hu

end PolyEval

/-- The `i`-th Lagrange basis polynomial on `{0, …, q}` over a commutative ring `R` in which `q!`
is invertible. -/
def lagrangeBasis (R : Type*) [CommRing R] (q : ℕ) (hq : IsUnit (q.factorial : R)) (i : ℕ) :
    Polynomial R :=
  if hi : i ≤ q then
    ∏ j ∈ ((Finset.range (q + 1)).erase i).attach,
      Polynomial.C
        (((isUnit_sub_natCast_of_isUnit_factorial hq hi
          (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_of_mem_erase j.2)))
          (Ne.symm (Finset.mem_erase.1 j.2).1)).unit⁻¹ : Rˣ) : R) *
        (Polynomial.X - Polynomial.C (j.1 : R))
  else 0

/-- Universal Lagrange weight coefficient `weightCoeff R q hq w i`, extracting the coefficient
of `X^w` in the `i`-th Lagrange basis polynomial on `{0, …, q}`. -/
def weightCoeff (R : Type*) [CommRing R] (q : ℕ) (hq : IsUnit (q.factorial : R)) (w i : ℕ) : R :=
  (lagrangeBasis R q hq i).coeff w

section LagrangeInterp

variable {R : Type*} [CommRing R]

/-- Evaluation of the Lagrange basis polynomial `lagrangeBasis R q hq i` at `m ≤ q` is `δ_{i, m}`.
-/
theorem eval_lagrangeBasis {q i m : ℕ} (hq : IsUnit (q.factorial : R)) (hi : i ≤ q) (hm : m ≤ q) :
    (lagrangeBasis R q hq i).eval (m : R) = if m = i then 1 else 0 := by
  unfold lagrangeBasis
  simp only [hi, ↓reduceDIte, Polynomial.eval_prod]
  split_ifs with hmi
  · subst hmi
    refine Finset.prod_eq_one fun j _ ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    exact (isUnit_sub_natCast_of_isUnit_factorial hq hi
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_of_mem_erase j.2)))
      (Ne.symm (Finset.mem_erase.1 j.2).1)).unit.inv_mul
  · have hmem : m ∈ (Finset.range (q + 1)).erase i :=
      Finset.mem_erase.2 ⟨hmi, Finset.mem_range.2 (Nat.lt_succ_of_le hm)⟩
    refine Finset.prod_eq_zero (Finset.mem_attach _ ⟨m, hmem⟩) ?_
    simp

/-- The degree of `lagrangeBasis R q hq i` is at most `q`. -/
theorem natDegree_lagrangeBasis_le {q i : ℕ} (hq : IsUnit (q.factorial : R)) :
    (lagrangeBasis R q hq i).natDegree ≤ q := by
  unfold lagrangeBasis
  split_ifs with hi
  · refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc
      ∑ j ∈ ((Finset.range (q + 1)).erase i).attach, _ ≤
          ∑ _j ∈ ((Finset.range (q + 1)).erase i).attach, 1 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        refine Polynomial.natDegree_mul_le.trans ?_
        simp only [Polynomial.natDegree_C, zero_add]
        exact (Polynomial.natDegree_sub_le _ _).trans
          (max_le Polynomial.natDegree_X_le (by simp))
      _ = (((Finset.range (q + 1)).erase i).attach).card := by simp
      _ = ((Finset.range (q + 1)).erase i).card := Finset.card_attach
      _ = q := by
        rw [Finset.card_erase_of_mem (Finset.mem_range.2 (Nat.lt_succ_of_le hi)),
          Finset.card_range]
        omega
  · simp

/-- Any polynomial of degree `≤ q` over `R` (with `IsUnit (q! : R)`) that vanishes at `0, …, q`
is the zero polynomial. -/
private theorem polynomial_eq_zero_of_eval_range_eq_zero {q : ℕ} (hq : IsUnit (q.factorial : R))
    {P : Polynomial R} (hdeg : P.natDegree ≤ q)
    (heval : ∀ i : ℕ, i ≤ q → P.eval (i : R) = 0) : P = 0 := by
  by_cases hnt : Nontrivial R
  · let _ : Nontrivial R := hnt
    have hstep : ∀ d : ℕ, d ≤ q → ∀ Q : Polynomial R, Q.natDegree ≤ d →
        (∀ i : ℕ, i ≤ d → Q.eval (i : R) = 0) → Q = 0 := by
      intro d
      induction d with
      | zero =>
        intro _ Q hQ hQ0
        have hQeq := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ)
        have hc : Q.coeff 0 = 0 := by
          have := hQ0 0 le_rfl
          rw [hQeq, Polynomial.eval_C] at this
          exact this
        rw [hQeq, hc, map_zero]
      | succ d ih =>
        intro hd Q hQ hQ0
        have hroot : Polynomial.X - Polynomial.C ((d + 1 : ℕ) : R) ∣ Q :=
          Polynomial.dvd_iff_isRoot.2 (hQ0 (d + 1) le_rfl)
        obtain ⟨S, rfl⟩ := hroot
        by_cases hS : S = 0
        · simp [hS]
        · have hmonic : (Polynomial.X - Polynomial.C ((d + 1 : ℕ) : R)).Monic :=
            Polynomial.monic_X_sub_C _
          have hdegS : S.natDegree ≤ d := by
            have hmul := hmonic.natDegree_mul' hS
            rw [Polynomial.natDegree_X_sub_C] at hmul
            omega
          have hS0 : ∀ i : ℕ, i ≤ d → S.eval (i : R) = 0 := by
            intro i hi
            have h0 := hQ0 i (by omega)
            simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_C] at h0
            have hu : IsUnit ((i : R) - ((d + 1 : ℕ) : R)) :=
              isUnit_sub_natCast_of_isUnit_factorial hq (by omega) hd (by omega)
            exact hu.mul_right_eq_zero.1 h0
          exact absurd (ih (by omega) S hdegS hS0) hS
    exact hstep q le_rfl P hdeg heval
  · have _ : Subsingleton R := not_nontrivial_iff_subsingleton.1 hnt
    exact Subsingleton.elim _ _

/-- **Orthogonality of Lagrange weight coefficients**: for `0 ≤ u ≤ q`,
`∑_{i=0}^q weightCoeff R q hq w i * i^u = δ_{w, u}`. -/
theorem sum_weightCoeff_mul_pow {q w u : ℕ} (hq : IsUnit (q.factorial : R)) (hu : u ≤ q) :
    ∑ i ∈ Finset.range (q + 1), weightCoeff R q hq w i * (i : R) ^ u =
      if w = u then 1 else 0 := by
  let P : Polynomial R :=
    (∑ i ∈ Finset.range (q + 1), Polynomial.C ((i : R) ^ u) * lagrangeBasis R q hq i) -
      Polynomial.X ^ u
  have hdeg : P.natDegree ≤ q := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
      refine Polynomial.natDegree_mul_le.trans ?_
      simp only [Polynomial.natDegree_C, zero_add]
      exact natDegree_lagrangeBasis_le hq
    · refine Polynomial.natDegree_pow_le.trans ?_
      exact (Nat.mul_le_mul_left u Polynomial.natDegree_X_le).trans (by omega)
  have heval : ∀ m : ℕ, m ≤ q → P.eval (m : R) = 0 := by
    intro m hm
    have hsum_eval :
        (∑ i ∈ Finset.range (q + 1), Polynomial.C ((i : R) ^ u) * lagrangeBasis R q hq i).eval
            (m : R) =
          ∑ i ∈ Finset.range (q + 1), (i : R) ^ u * (lagrangeBasis R q hq i).eval (m : R) := by
      change (Polynomial.evalRingHom (m : R)) _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by simp
    simp only [P, Polynomial.eval_sub, hsum_eval, Polynomial.eval_pow, Polynomial.eval_X]
    have hsum :
        ∑ i ∈ Finset.range (q + 1), (i : R) ^ u * (lagrangeBasis R q hq i).eval (m : R) =
          (m : R) ^ u := by
      rw [Finset.sum_eq_single m]
      · simp [eval_lagrangeBasis hq hm hm]
      · intro i hi hne
        simp [eval_lagrangeBasis hq (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hm, Ne.symm hne]
      · intro hnot
        exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hm)) hnot
    rw [hsum, sub_self]
  have hP0 : P = 0 := polynomial_eq_zero_of_eval_range_eq_zero hq hdeg heval
  have hcoeff := congrArg (fun Q : Polynomial R ↦ Q.coeff w) hP0
  have hsum_coeff :
      (∑ i ∈ Finset.range (q + 1), Polynomial.C ((i : R) ^ u) * lagrangeBasis R q hq i).coeff w =
        ∑ i ∈ Finset.range (q + 1), (i : R) ^ u * (lagrangeBasis R q hq i).coeff w := by
    change (Polynomial.lcoeff R w) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
  simp only [P, Polynomial.coeff_sub, hsum_coeff, Polynomial.coeff_X_pow, Polynomial.coeff_zero,
    sub_eq_zero] at hcoeff
  rw [← hcoeff]
  refine Finset.sum_congr rfl fun i _ ↦ by
    rw [weightCoeff, mul_comm]

/-- **Lagrange-difference interpolation**: every function `f : ℤ → M` into an `R`-module
annihilated by `finiteDiff (d + 1)` (`d ≤ q`, `IsUnit (q! : R)`) is a polynomial of degree `≤ q`
whose degree-`w` coefficient is `∑_{i=0}^q weightCoeff R q hq w i • f i`. -/
theorem poly_interp_of_finiteDiff_eq_zero {M : Type*} [AddCommGroup M] [Module R M]
    {q d : ℕ} (hq : IsUnit (q.factorial : R)) (hdq : d ≤ q) {f : ℤ → M}
    (hf : ∀ k, finiteDiff (d + 1) f k = 0) (k : ℤ) :
    f k =
      ∑ w ∈ Finset.range (q + 1),
        (k : R) ^ w • (∑ i ∈ Finset.range (q + 1), weightCoeff R q hq w i • f i) := by
  let g : ℤ → M := fun x ↦
    f x - ∑ w ∈ Finset.range (q + 1),
      (x : R) ^ w • (∑ i ∈ Finset.range (q + 1), weightCoeff R q hq w i • f i)
  have hg_diff : ∀ x, finiteDiff (q + 1) g x = 0 := by
    intro x
    change finiteDiff (q + 1) (fun y ↦ f y - ∑ w ∈ Finset.range (q + 1),
        (y : R) ^ w • (∑ i ∈ Finset.range (q + 1), weightCoeff R q hq w i • f i)) x = 0
    rw [finiteDiff_sub, finiteDiff_eq_zero_of_le (Nat.add_le_add_right hdq 1) hf, zero_sub,
      finiteDiff_sum, neg_eq_zero]
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hwq : w < q + 1 := Finset.mem_range.1 hw
    let c : M := ∑ i ∈ Finset.range (q + 1), weightCoeff R q hq w i • f i
    let φ : R →+ M := (LinearMap.toSpanSingleton R M c).toAddMonoidHom
    have hmap := finiteDiff_map φ (q + 1) (fun y : ℤ ↦ (y : R) ^ w) x
    change finiteDiff (q + 1) (fun y : ℤ ↦ φ ((y : R) ^ w)) x = 0
    rw [hmap, finiteDiff_pow_eq_zero hwq x, map_zero]
  have hg_zero : ∀ m : ℕ, m ≤ q → g m = 0 := by
    intro m hm
    dsimp only [g]
    rw [sub_eq_zero]
    have hswap :
        ∑ w ∈ Finset.range (q + 1),
            ((m : ℤ) : R) ^ w • (∑ i ∈ Finset.range (q + 1), weightCoeff R q hq w i • f i) =
          ∑ i ∈ Finset.range (q + 1),
            ((lagrangeBasis R q hq i).eval (m : R)) • f i := by
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_smul]
      congr 1
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_lagrangeBasis_le hq))]
      refine Finset.sum_congr rfl fun w _ ↦ by
        simp [weightCoeff, mul_comm]
    rw [hswap, Finset.sum_eq_single m]
    · simp [eval_lagrangeBasis hq hm hm]
    · intro i hi hne
      simp [eval_lagrangeBasis hq (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hm, Ne.symm hne]
    · intro hnot
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hm)) hnot
  exact sub_eq_zero.1 (eq_zero_of_finiteDiff_eq_zero_of_eq_zero_range hg_diff hg_zero k)

/-- The canonical weight-`w` projector associated to a family of endomorphisms `φ : ℤ → End_R(M)`.
-/
@[expose]
def weightProj {M : Type*} [AddCommGroup M] [Module R M]
    (q : ℕ) (hq : IsUnit (q.factorial : R)) (φ : ℤ → Module.End R M) (w : ℕ) :
    Module.End R M :=
  ∑ i ∈ Finset.range (q + 1), weightCoeff R q hq w i • φ i

/-- Spectral decomposition `φ k = ∑_{w=0}^q k^w • e_w` for a family of endomorphisms of
polynomial degree `≤ d ≤ q`. -/
theorem eq_sum_pow_smul_weightProj {M : Type*} [AddCommGroup M] [Module R M]
    {q d : ℕ} (hq : IsUnit (q.factorial : R)) (hdq : d ≤ q)
    {φ : ℤ → Module.End R M} (hdiff : ∀ k, finiteDiff (d + 1) φ k = 0) (k : ℤ) :
    φ k = ∑ w ∈ Finset.range (q + 1), (k : R) ^ w • weightProj q hq φ w :=
  poly_interp_of_finiteDiff_eq_zero hq hdq hdiff k

/-- **Orthogonality and idempotency of weight projectors**: if `φ : ℤ → End_R(M)` is
multiplicative (`φ (k * l) = φ k * φ l`) and annihilated by `finiteDiff (d + 1)` (`d ≤ q`),
then `e_u * e_v = δ_{u, v} e_u` for `0 ≤ u, v ≤ q`. -/
theorem weightProj_mul_weightProj {M : Type*} [AddCommGroup M] [Module R M]
    {q d : ℕ} (hq : IsUnit (q.factorial : R)) (hdq : d ≤ q)
    {φ : ℤ → Module.End R M} (hmul : ∀ k l : ℤ, φ (k * l) = φ k * φ l)
    (hdiff : ∀ k, finiteDiff (d + 1) φ k = 0) {u v : ℕ} (hu : u ≤ q) (hv : v ≤ q) :
    weightProj q hq φ u * weightProj q hq φ v =
      if u = v then weightProj q hq φ u else 0 := by
  have hdouble :
      weightProj q hq φ u * weightProj q hq φ v =
        ∑ i ∈ Finset.range (q + 1), ∑ j ∈ Finset.range (q + 1),
          (weightCoeff R q hq u i * weightCoeff R q hq v j) • φ ((i : ℤ) * (j : ℤ)) := by
    unfold weightProj
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hmul, smul_mul_smul_comm]
  rw [hdouble]
  have hsub :
      ∑ i ∈ Finset.range (q + 1), ∑ j ∈ Finset.range (q + 1),
          (weightCoeff R q hq u i * weightCoeff R q hq v j) • φ ((i : ℤ) * (j : ℤ)) =
        ∑ w ∈ Finset.range (q + 1),
          ((∑ i ∈ Finset.range (q + 1), weightCoeff R q hq u i * (i : R) ^ w) *
            (∑ j ∈ Finset.range (q + 1), weightCoeff R q hq v j * (j : R) ^ w)) •
            weightProj q hq φ w := by
    calc
      ∑ i ∈ Finset.range (q + 1), ∑ j ∈ Finset.range (q + 1),
          (weightCoeff R q hq u i * weightCoeff R q hq v j) • φ ((i : ℤ) * (j : ℤ))
        = ∑ i ∈ Finset.range (q + 1), ∑ j ∈ Finset.range (q + 1),
            ∑ w ∈ Finset.range (q + 1),
              ((weightCoeff R q hq u i * (i : R) ^ w) *
                (weightCoeff R q hq v j * (j : R) ^ w)) • weightProj q hq φ w := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [eq_sum_pow_smul_weightProj hq hdq hdiff ((i : ℤ) * (j : ℤ)), Finset.smul_sum]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [smul_smul]
          congr 1
          push_cast
          rw [mul_pow]
          ring
      _ = ∑ i ∈ Finset.range (q + 1), ∑ w ∈ Finset.range (q + 1),
            ∑ j ∈ Finset.range (q + 1),
              ((weightCoeff R q hq u i * (i : R) ^ w) *
                (weightCoeff R q hq v j * (j : R) ^ w)) • weightProj q hq φ w :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ w ∈ Finset.range (q + 1), ∑ i ∈ Finset.range (q + 1),
            ∑ j ∈ Finset.range (q + 1),
              ((weightCoeff R q hq u i * (i : R) ^ w) *
                (weightCoeff R q hq v j * (j : R) ^ w)) • weightProj q hq φ w :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_smul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_smul]
  rw [hsub]
  have hterm : ∀ w ∈ Finset.range (q + 1),
      ((∑ i ∈ Finset.range (q + 1), weightCoeff R q hq u i * (i : R) ^ w) *
        (∑ j ∈ Finset.range (q + 1), weightCoeff R q hq v j * (j : R) ^ w)) •
        weightProj q hq φ w =
      if w = u ∧ w = v then weightProj q hq φ w else 0 := by
    intro w hw
    have hwq : w ≤ q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hw)
    rw [sum_weightCoeff_mul_pow hq hwq, sum_weightCoeff_mul_pow hq hwq]
    by_cases hwu : u = w
    · by_cases hwv : v = w
      · subst hwu hwv
        simp
      · simp [hwu, hwv, eq_comm]
    · simp [hwu, eq_comm]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with huv
  · subst huv
    rw [Finset.sum_eq_single u]
    · simp
    · intro w _ hne
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hu)) hnot
  · refine Finset.sum_eq_zero fun w _ ↦ ?_
    have hne : ¬ (w = u ∧ w = v) := fun ⟨h1, h2⟩ ↦ huv (h1.symm.trans h2)
    simp [hne]

/-- The weight projectors sum to the identity when `φ 1 = 1`. -/
theorem sum_weightProj {M : Type*} [AddCommGroup M] [Module R M]
    {q d : ℕ} (hq : IsUnit (q.factorial : R)) (hdq : d ≤ q)
    {φ : ℤ → Module.End R M} (hone : φ 1 = 1)
    (hdiff : ∀ k, finiteDiff (d + 1) φ k = 0) :
    ∑ w ∈ Finset.range (q + 1), weightProj q hq φ w = 1 := by
  have h := eq_sum_pow_smul_weightProj hq hdq hdiff 1
  simpa [hone] using h.symm

/-- The weight-`0` projector equals `φ 0`. -/
theorem weightProj_zero_eq {M : Type*} [AddCommGroup M] [Module R M]
    {q d : ℕ} (hq : IsUnit (q.factorial : R)) (hdq : d ≤ q)
    {φ : ℤ → Module.End R M} (hdiff : ∀ k, finiteDiff (d + 1) φ k = 0) :
    weightProj q hq φ 0 = φ 0 := by
  have h := eq_sum_pow_smul_weightProj hq hdq hdiff 0
  rw [Finset.sum_eq_single 0] at h
  · simpa using h.symm
  · intro w _ hw0
    simp [zero_pow hw0]
  · intro hnot
    exact absurd (Finset.mem_range.2 (Nat.succ_pos q)) hnot

/-- **Idempotent squarefree annihilation principle**: if `φ : ℤ → End_R(M)` is multiplicative,
unital, annihilated by `finiteDiff (d + 1)` (`d ≤ q`, `IsUnit (q! : R)`), with `φ 0 = 0` and
`(weightProj q hq φ 1) ^ N = 0` for some `N ≥ 1`, then `weightProj q hq φ 1 = 0` and
`Polynomial.aeval (φ k) (weightAnnPoly R k q) = 0` for every `k : ℤ`. -/
theorem aeval_weightAnnPoly_eq_zero_of_weightProj_one_pow {M : Type*} [AddCommGroup M]
    [Module R M] {q d N : ℕ} (hq : IsUnit (q.factorial : R)) (hdq : d ≤ q) (hN : 1 ≤ N)
    {φ : ℤ → Module.End R M} (hone : φ 1 = 1) (hmul : ∀ k l : ℤ, φ (k * l) = φ k * φ l)
    (hdiff : ∀ k, finiteDiff (d + 1) φ k = 0) (hzero : φ 0 = 0)
    (hpow : (weightProj q hq φ 1) ^ N = 0) :
    (q ≥ 1 → weightProj q hq φ 1 = 0) ∧
      ∀ k : ℤ, Polynomial.aeval (φ k) (weightAnnPoly R k q) = 0 := by
  have he1 : q ≥ 1 → weightProj q hq φ 1 = 0 := by
    intro hq1
    have hidem : weightProj q hq φ 1 * weightProj q hq φ 1 = weightProj q hq φ 1 := by
      simpa using weightProj_mul_weightProj hq hdq hmul hdiff hq1 hq1
    have hpow_eq : ∀ n : ℕ, 1 ≤ n → (weightProj q hq φ 1) ^ n = weightProj q hq φ 1 := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        rcases eq_or_ne n 0 with rfl | hn0
        · simp
        · rw [pow_succ, ih (by omega), hidem]
    rw [← hpow_eq N hN, hpow]
  refine ⟨he1, fun k ↦ ?_⟩
  have hsum1 : ∑ w ∈ Finset.Icc 2 q, weightProj q hq φ w = 1 := by
    have htot := sum_weightProj hq hdq hone hdiff
    have he0 : weightProj q hq φ 0 = 0 := (weightProj_zero_eq hq hdq hdiff).trans hzero
    rcases q with _ | q'
    · rw [Finset.sum_range_one, he0] at htot
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, htot]
    · rcases q' with _ | q''
      · rw [Finset.sum_range_succ, Finset.sum_range_one, he0, he1 le_rfl, add_zero] at htot
        rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, htot]
      · have hsplit : Finset.range (q'' + 2 + 1) =
            insert 0 (insert 1 (Finset.Icc 2 (q'' + 2))) := by
          ext x
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
          omega
        rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          he0, he1 (by omega), zero_add, zero_add] at htot
        exact htot
  have hcomp_mul : ∀ u ∈ Finset.Icc 2 q,
      φ k * weightProj q hq φ u = (k : R) ^ u • weightProj q hq φ u := by
    intro u hu
    have huq : u ≤ q := (Finset.mem_Icc.1 hu).2
    rw [eq_sum_pow_smul_weightProj hq hdq hdiff k, Finset.sum_mul, Finset.sum_eq_single u]
    · simp [weightProj_mul_weightProj hq hdq hmul hdiff huq huq]
    · intro w hw hne
      simp [weightProj_mul_weightProj hq hdq hmul hdiff
          (Nat.lt_succ_iff.1 (Finset.mem_range.1 hw)) huq, hne]
    · intro hnot
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le huq)) hnot
  calc
    Polynomial.aeval (φ k) (weightAnnPoly R k q)
      = Polynomial.aeval (φ k) (weightAnnPoly R k q) * 1 := (mul_one _).symm
    _ = Polynomial.aeval (φ k) (weightAnnPoly R k q) *
          ∑ u ∈ Finset.Icc 2 q, weightProj q hq φ u := by rw [hsum1]
    _ = ∑ u ∈ Finset.Icc 2 q,
          Polynomial.aeval (φ k) (weightAnnPoly R k q) * weightProj q hq φ u :=
        Finset.mul_sum _ _ _
    _ = 0 := by
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        rw [aeval_mul_of_mul_eq_smul (hcomp_mul u hu), eval_weightAnnPoly_pow hu, zero_smul]

/-- **Weight-`1` extraction over `ℤ_{(r)}`**: if `r > q` is prime and a multiplicative
polynomial family `φ : ℤ → End_{ℤ_{(r)}}(M)` of degree `≤ q` satisfies
`Polynomial.aeval (φ k) (weightAnnPoly _ k p) = 0` for some `p ≤ q` and all `k : ℤ`, then the
universal weight-`1` projector `weightProj q _ φ 1` vanishes identically on `M`. -/
theorem weightProj_one_eq_zero_of_aeval_weightAnnPoly {M : Type*} {r q p d : ℕ}
    (hr : r.Prime) (hqr : q < r) (hpq : p ≤ q) (hdq : d ≤ q) (hq1 : 1 ≤ q)
    [AddCommGroup M] [Module (IntLocalizedAt r hr) M]
    {φ : ℤ → Module.End (IntLocalizedAt r hr) M}
    (hmul : ∀ k l : ℤ, φ (k * l) = φ k * φ l)
    (hdiff : ∀ k, finiteDiff (d + 1) φ k = 0)
    (hann : ∀ k : ℤ, Polynomial.aeval (φ k) (weightAnnPoly (IntLocalizedAt r hr) k p) = 0) :
    weightProj q (isUnit_factorial_intLocalizedAt hr hqr) φ 1 = 0 := by
  let _ : Fact r.Prime := ⟨hr⟩
  have hq := isUnit_factorial_intLocalizedAt hr hqr
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (ZMod r)ˣ)
  have hord : orderOf u = r - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card, ZMod.card_units]
  let k : ℤ := ((u : ZMod r).val : ℤ)
  have hku : (k : ZMod r) = (u : ZMod r) := by simp [k]
  have hunit_fac : ∀ w ∈ Finset.Icc 2 p,
      IsUnit ((k : IntLocalizedAt r hr) - (k : IntLocalizedAt r hr) ^ w) := by
    intro w hw
    have hw2 : 2 ≤ w := (Finset.mem_Icc.1 hw).1
    have hwp : w ≤ p := (Finset.mem_Icc.1 hw).2
    have hne0 : (k : ZMod r) - (k : ZMod r) ^ w ≠ 0 := by
      rw [hku]
      have hpow_ne : u ^ (w - 1) ≠ 1 := by
        apply pow_ne_one_of_lt_orderOf (by omega)
        rw [hord]
        omega
      have hval_ne : ((u : ZMod r) ^ (w - 1)) ≠ 1 := fun h ↦
        hpow_ne (Units.ext (by simpa using h))
      have hfac : (u : ZMod r) - (u : ZMod r) ^ w =
          (u : ZMod r) * (1 - (u : ZMod r) ^ (w - 1)) := by
        have hw' : w = (w - 1) + 1 := by omega
        conv_lhs =>
          rhs
          rw [hw', pow_succ']
        ring
      rw [hfac]
      exact mul_ne_zero (Units.ne_zero u) (sub_ne_zero.2 hval_ne.symm)
    have hndvd : ¬ (r : ℤ) ∣ (k - k ^ w) := by
      intro hdvd
      apply hne0
      have h0 : ((k - k ^ w : ℤ) : ZMod r) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdvd
      simpa using h0
    simpa using isUnit_intCast_intLocalizedAt hr hndvd
  have hunit :
      IsUnit ((weightAnnPoly (IntLocalizedAt r hr) k p).eval (k : IntLocalizedAt r hr)) := by
    rw [weightAnnPoly, Polynomial.eval_prod]
    exact Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun w hw ↦ by
      simpa using hunit_fac w hw
  have he1_mul :
      φ k * weightProj q hq φ 1 = (k : IntLocalizedAt r hr) • weightProj q hq φ 1 := by
    rw [eq_sum_pow_smul_weightProj hq hdq hdiff k, Finset.sum_mul, Finset.sum_eq_single 1]
    · simp [pow_one, weightProj_mul_weightProj hq hdq hmul hdiff hq1 hq1]
    · intro w hw hne
      simp [weightProj_mul_weightProj hq hdq hmul hdiff
          (Nat.lt_succ_iff.1 (Finset.mem_range.1 hw)) hq1, hne]
    · intro hnot
      exact absurd (Finset.mem_range.2 (by omega)) hnot
  have hzero_smul :
      ((weightAnnPoly (IntLocalizedAt r hr) k p).eval (k : IntLocalizedAt r hr)) •
        weightProj q hq φ 1 = 0 := by
    rw [← aeval_mul_of_mul_eq_smul he1_mul, hann k, zero_mul]
  have hinv := congrArg (fun x : Module.End (IntLocalizedAt r hr) M ↦ hunit.unit⁻¹.val • x)
    hzero_smul
  simpa [smul_smul, hunit.unit.inv_mul] using hinv

/-- If `φ k = 1` for all `k : ℤ` (weight-`0` action), then `weightProj q hq φ 1 = 0`. -/
theorem weightProj_one_eq_zero_of_const_one {M : Type*} [AddCommGroup M] [Module R M]
    {q : ℕ} (hq : IsUnit (q.factorial : R)) :
    weightProj q hq (fun _ : ℤ ↦ (1 : Module.End R M)) 1 = 0 := by
  unfold weightProj
  rw [← Finset.sum_smul]
  have h := sum_weightCoeff_mul_pow (R := R) (w := 1) (u := 0) hq (Nat.zero_le q)
  simp only [pow_zero, mul_one, one_ne_zero, ↓reduceIte] at h
  rw [h, zero_smul]

end LagrangeInterp

end UniversalWeights

end PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PowerWeightAlgebra
