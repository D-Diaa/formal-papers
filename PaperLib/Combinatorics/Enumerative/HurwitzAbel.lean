module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Partition.Finpartition

import PaperLib.Combinatorics.Enumerative.FinpartitionBlockEquiv
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Hurwitz–Abel Multinomial and Set-Partition Identities

Algebraic identities for Hurwitz's multinomial generalization of Abel's binomial theorem,
finite-difference vanishing on subsets, and closed-form alternating factorial sums over finite set
partitions `Finpartition s`. All results are proved under standard Lean axioms.

## Main declarations &

- `\label{lem:ha-finset-alt-sum}`: `Combinatorics.finset_alt_sum_pow_eq_zero`,
  `Combinatorics.finset_alt_sum_card_mul_pow_eq_zero`.
- `\label{def:ha-abel-factor}`: `Combinatorics.abelFactor`, `Combinatorics.abelFactor_def`,
  `Combinatorics.abelFactor_empty`, `Combinatorics.abelFactor_of_nonempty`,
  `Combinatorics.add_sum_mul_abelFactor`.
- `\label{thm:ha-hurwitz-abel}`: `Combinatorics.hurwitzAbel_oneSided`,
  `Combinatorics.hurwitzAbel_symm`, `Combinatorics.hurwitzAbel_proper_sum`.
- `\label{def:ha-finpartition-abel-sum}`: `Combinatorics.finpartitionAbelSum`,
  `Combinatorics.finpartitionAbelSum_def`, `Combinatorics.finpartitionAbelSum_zero`,
  `Combinatorics.finpartitionAbelSum_one`, `Combinatorics.finpartitionAbelSum_eq_zero_of_lt`.
- `\label{thm:ha-finpartition-abel-sum-eq}`: `Combinatorics.finpartitionAbelSum_eq`.
- `\label{thm:ha-finpartition-alt-factorial}`:
  `Combinatorics.finpartition_alt_factorial_sum_ge_two`,
  `Combinatorics.finpartition_alt_factorial_sum_ge_three`,
  `Combinatorics.finpartition_alt_factorial_sum_ge_three_of_sum_eq_two`.
-/

public section

namespace Combinatorics

open Finset

/-! ### Finite-difference vanishing on subsets -/

private lemma sum_powerset_sum_mem {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (s : Finset α) (f : Finset α → α → M) :
    ∑ t ∈ s.powerset, ∑ j ∈ t, f t j = ∑ j ∈ s, ∑ t ∈ (s.erase j).powerset, f (insert j t) j := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ ↦ ⟨p.2, p.1.erase p.2⟩) (fun q _ ↦ ⟨insert q.1 q.2, q.1⟩)
    (fun ⟨t, j⟩ hp ↦ by simp only [mem_sigma, mem_powerset] at hp ⊢
                        exact ⟨hp.1 hp.2, erase_subset_erase j hp.1⟩)
    (fun ⟨j, t⟩ hq ↦ by simp only [mem_sigma, mem_powerset] at hq ⊢
                        exact ⟨insert_subset hq.1 (hq.2.trans (erase_subset j s)),
                          mem_insert_self j t⟩)
    (fun ⟨_, _⟩ hp ↦ Sigma.ext (insert_erase (mem_sigma.mp hp).2) (by simp))
    (fun ⟨j, _⟩ hq ↦ Sigma.ext rfl (by
      simp only [mem_sigma, mem_powerset] at hq
      simp [erase_insert (fun h ↦ notMem_erase j s (hq.2 h))]))
    (fun ⟨_, _⟩ hp ↦ by simp [insert_erase (mem_sigma.mp hp).2])

private lemma sum_powerset_sum_sdiff {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (s : Finset α) (f : Finset α → α → M) :
    ∑ t ∈ s.powerset, ∑ j ∈ s \ t, f t j = ∑ j ∈ s, ∑ t ∈ (s.erase j).powerset, f t j := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ ↦ ⟨p.2, p.1⟩) (fun q _ ↦ ⟨q.2, q.1⟩)
    (fun ⟨_, _⟩ hp ↦ by simp only [mem_sigma, mem_powerset, mem_sdiff] at hp ⊢
                        exact ⟨hp.2.1, subset_erase.mpr ⟨hp.1, hp.2.2⟩⟩)
    (fun ⟨_, _⟩ hq ↦ by simp only [mem_sigma, mem_powerset, mem_sdiff] at hq ⊢
                        have h := subset_erase.mp hq.2; exact ⟨h.1, hq.1, h.2⟩)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private lemma sum_powerset_erase_insert_alt {α R : Type*} [DecidableEq α] [CommRing R]
    (s : Finset α) (x : α → R) (a c : R) (k : ℕ) (j : α) :
    ∑ t ∈ (s.erase j).powerset,
        (-1 : R) ^ (insert j t).card * c * (a + ∑ i ∈ insert j t, x i) ^ k =
      (-c) * ∑ t ∈ (s.erase j).powerset,
        (-1 : R) ^ t.card * ((a + x j) + ∑ i ∈ t, x i) ^ k := by
  rw [mul_sum]; refine sum_congr rfl fun t ht ↦ ?_
  have hjnt : j ∉ t := fun h ↦ notMem_erase j s ((mem_powerset.mp ht) h)
  rw [card_insert_of_notMem hjnt, sum_insert hjnt, pow_succ]; ring

/-- The alternating subset sum of `k`-th powers of affine subset sums vanishes whenever
`k < s.card`. -/
theorem finset_alt_sum_pow_eq_zero {α R : Type*} [CommRing R]
    {s : Finset α} (x : α → R) (a : R) {k : ℕ} (hk : k < s.card) :
    ∑ t ∈ s.powerset, (-1 : R) ^ t.card * (a + ∑ i ∈ t, x i) ^ k = 0 := by
  classical
  induction k generalizing s a with
  | zero =>
    simpa [pow_zero] using congrArg (Int.cast (R := R))
      (sum_powerset_neg_one_pow_card_of_nonempty (card_pos.mp hk))
  | succ k ih =>
    simp_rw [show ∀ t : Finset α, (-1 : R) ^ t.card * (a + ∑ i ∈ t, x i) ^ (k + 1) =
        a * ((-1 : R) ^ t.card * (a + ∑ i ∈ t, x i) ^ k) +
          ∑ j ∈ t, (-1 : R) ^ t.card * x j * (a + ∑ i ∈ t, x i) ^ k from fun t ↦ by
      rw [pow_succ', add_mul, sum_mul, mul_add, mul_sum]; congr 1; · ring
      exact sum_congr rfl fun _ _ ↦ by ring]
    rw [sum_add_distrib, ← mul_sum, ih a (Nat.lt_of_succ_lt hk), mul_zero, zero_add,
      sum_powerset_sum_mem]
    exact sum_eq_zero fun j hj ↦ by
      rw [sum_powerset_erase_insert_alt, ih (a + x j) (by rw [card_erase_of_mem hj]; omega),
        mul_zero]

/-- The cardinality-weighted alternating subset sum of `k`-th powers of affine subset sums
vanishes whenever `k + 1 < s.card`. -/
theorem finset_alt_sum_card_mul_pow_eq_zero {α R : Type*} [CommRing R]
    {s : Finset α} (x : α → R) (a : R) {k : ℕ} (hk : k + 1 < s.card) :
    ∑ t ∈ s.powerset, (-1 : R) ^ t.card * (t.card : R) * (a + ∑ i ∈ t, x i) ^ k = 0 := by
  classical
  simp_rw [show ∀ t : Finset α, (-1 : R) ^ t.card * (t.card : R) * (a + ∑ i ∈ t, x i) ^ k =
      ∑ _j ∈ t, (-1 : R) ^ t.card * 1 * (a + ∑ i ∈ t, x i) ^ k from fun t ↦ by
    rw [sum_const, nsmul_eq_mul]; ring]
  rw [sum_powerset_sum_mem]
  exact sum_eq_zero fun j hj ↦ by
    rw [sum_powerset_erase_insert_alt,
      finset_alt_sum_pow_eq_zero x (a + x j) (by rw [card_erase_of_mem hj]; omega), mul_zero]

/-! ### Hurwitz's multinomial Abel identities -/

section HurwitzAbel

open Polynomial

/-- The Hurwitz–Abel weight factor `a * (a + ∑ i ∈ t, x i) ^ (t.card - 1)` for nonempty `t`,
and `1` for `t = ∅`. -/
def abelFactor {α R : Type*} [CommRing R] (x : α → R) (a : R) (t : Finset α) : R :=
  if t.card = 0 then 1 else a * (a + ∑ i ∈ t, x i) ^ (t.card - 1)

/-- Defining equation for `abelFactor`. -/
theorem abelFactor_def {α R : Type*} [CommRing R] (x : α → R) (a : R) (t : Finset α) :
    abelFactor x a t = if t.card = 0 then 1 else a * (a + ∑ i ∈ t, x i) ^ (t.card - 1) := by rfl

/-- `abelFactor` evaluates to `1` on the empty set. -/
@[simp]
theorem abelFactor_empty {α R : Type*} [CommRing R] (x : α → R) (a : R) :
    abelFactor x a ∅ = 1 := by simp [abelFactor_def]

/-- `abelFactor` on a nonempty finite set `t`. -/
theorem abelFactor_of_nonempty {α R : Type*} [CommRing R] (x : α → R) (a : R)
    {t : Finset α} (ht : t.Nonempty) :
    abelFactor x a t = a * (a + ∑ i ∈ t, x i) ^ (t.card - 1) := by
  rw [abelFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht.card_ne_zero]

/-- Multiplying `abelFactor x a t` by `a + ∑ i ∈ t, x i` absorbs the empty-set branch uniformly
into `a * (a + ∑ i ∈ t, x i) ^ t.card`. -/
theorem add_sum_mul_abelFactor {α R : Type*} [CommRing R] (x : α → R) (a : R) (t : Finset α) :
    (a + ∑ i ∈ t, x i) * abelFactor x a t = a * (a + ∑ i ∈ t, x i) ^ t.card := by
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simp
  · rw [abelFactor_of_nonempty x a ht, mul_left_comm, ← pow_succ',
      Nat.sub_add_cancel (one_le_card.mpr ht)]

private lemma map_abelFactor {α R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : α → R)
    (a : R) (t : Finset α) : f (abelFactor x a t) = abelFactor (f ∘ x) (f a) t := by
  rw [abelFactor_def, abelFactor_def]; split_ifs <;> simp

private lemma poly_eval_sum {ι R : Type*} [CommRing R] (s : Finset ι)
    (f : ι → Polynomial R) (r : R) : (∑ i ∈ s, f i).eval r = ∑ i ∈ s, (f i).eval r :=
  map_sum (evalRingHom r) f s

private lemma hurwitzAbel_oneSided_domain {α R : Type*} [DecidableEq α]
    [CommRing R] [IsDomain R] [CharZero R] (s : Finset α) (x : α → R) (a b : R) :
    ∑ t ∈ s.powerset, abelFactor x a t * (b + ∑ i ∈ s \ t, x i) ^ (s \ t).card =
      (a + b + ∑ i ∈ s, x i) ^ s.card := by
  suffices h : ∀ n : ℕ, ∀ s : Finset α, s.card = n → ∀ (a b : R),
      ∑ t ∈ s.powerset, abelFactor x a t * (b + ∑ i ∈ s \ t, x i) ^ (s \ t).card =
        (a + b + ∑ i ∈ s, x i) ^ s.card from h s.card s rfl a b
  intro n; induction n with
  | zero => intro s hs a b; rw [card_eq_zero.mp hs]; simp
  | succ n ih =>
    intro s hs a b
    let P : Polynomial R :=
      ∑ t ∈ s.powerset, C (abelFactor x a t) * (X + C (∑ i ∈ s \ t, x i)) ^ (s \ t).card
    let Q : Polynomial R := (X + C (a + ∑ i ∈ s, x i)) ^ s.card
    have hderiv : derivative P = derivative Q := by
      apply Polynomial.funext; intro r
      rw [show (derivative P).eval r = ∑ t ∈ s.powerset, ∑ _j ∈ s \ t,
            abelFactor x a t * (r + ∑ i ∈ s \ t, x i) ^ ((s \ t).card - 1) by
          simp only [P, map_sum, derivative_mul, derivative_C, zero_mul, zero_add, derivative_pow,
            derivative_add, derivative_X, poly_eval_sum, eval_mul, eval_C, eval_pow, eval_add,
            eval_X, eval_one, eval_zero]
          refine sum_congr rfl fun _ _ ↦ ?_; simp only [sum_const, nsmul_eq_mul]; ring,
        sum_powerset_sum_sdiff, sum_congr rfl
          (g := fun _ ↦ (a + r + ∑ i ∈ s, x i) ^ n) fun j hj ↦ by
          have hcard : (s.erase j).card = n := by rw [card_erase_of_mem hj, hs]; omega
          rw [sum_congr rfl (g := fun t ↦ abelFactor x a t *
                ((r + x j) + ∑ i ∈ (s.erase j) \ t, x i) ^ ((s.erase j) \ t).card) fun t ht ↦ by
              have hjsd : j ∈ s \ t := mem_sdiff.mpr ⟨hj, (subset_erase.mp (mem_powerset.mp ht)).2⟩
              have her : (s \ t).erase j = (s.erase j) \ t := by
                ext i; simp only [mem_erase, mem_sdiff]; tauto
              rw [show (s \ t).card - 1 = ((s.erase j) \ t).card by
                  rw [← her, card_erase_of_mem hjsd],
                show ∑ i ∈ s \ t, x i = x j + ∑ i ∈ (s.erase j) \ t, x i by
                  rw [← her, add_sum_erase _ _ hjsd], add_assoc],
            ih (s.erase j) hcard a (r + x j), hcard,
            show a + (r + x j) + ∑ i ∈ s.erase j, x i = a + r + (x j + ∑ i ∈ s.erase j, x i)
              by ring, add_sum_erase s x hj], sum_const, nsmul_eq_mul]
      simp only [Q, derivative_pow, derivative_add, derivative_X, derivative_C, add_zero, mul_one,
        eval_mul, eval_C, eval_pow, eval_add, eval_X, hs, Nat.add_sub_cancel]; ring
    let c : R := -(a + ∑ i ∈ s, x i)
    have hPeval_c : P.eval c = 0 := by
      rw [poly_eval_sum, sum_congr rfl (g := fun t ↦
          (-1 : R) ^ s.card * a * ((-1 : R) ^ t.card * (a + ∑ i ∈ t, x i) ^ n)) fun t ht ↦ by
        have hts : t ⊆ s := mem_powerset.mp ht
        simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X]
        have hst := sum_sdiff (f := x) hts
        have hsign : (-1 : R) ^ (s.card - t.card) = (-1 : R) ^ s.card * (-1 : R) ^ t.card := by
          have h1 : (-1 : R) ^ t.card * (-1 : R) ^ t.card = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; simp
          have h2 : (-1 : R) ^ (s.card - t.card) * (-1 : R) ^ t.card = (-1 : R) ^ s.card := by
            rw [← pow_add, Nat.sub_add_cancel (card_le_card hts)]
          linear_combination (-1 : R) ^ (s.card - t.card) * (-h1) + (-1 : R) ^ t.card * h2
        rw [show c + ∑ i ∈ s \ t, x i = -(a + ∑ i ∈ t, x i) by
            simp only [c]; linear_combination hst,
          neg_pow, card_sdiff_of_subset hts, hsign]
        rcases t.eq_empty_or_nonempty with rfl | htne
        · simp only [abelFactor_empty, one_mul, card_empty, Nat.sub_zero, pow_zero, sum_empty,
            add_zero, hs, pow_succ']; ring
        · rw [abelFactor_of_nonempty x a htne]
          have hle := card_le_card hts; have hpos := one_le_card.mpr htne
          have hpow : (a + ∑ i ∈ t, x i) ^ (t.card - 1) * (a + ∑ i ∈ t, x i) ^ (s.card - t.card) =
              (a + ∑ i ∈ t, x i) ^ n := by
            rw [← pow_add, show t.card - 1 + (s.card - t.card) = n by omega]
          linear_combination (-1 : R) ^ s.card * a * (-1 : R) ^ t.card * hpow,
        ← mul_sum, finset_alt_sum_pow_eq_zero x a (by omega), mul_zero]
    have hPQ : P = Q := by
      have hC := eq_C_of_derivative_eq_zero (p := P - Q) (by rw [derivative_sub, hderiv, sub_self])
      have hc0 : (P - Q).coeff 0 = 0 := by
        have he := congrArg (eval c) hC
        have hQc : Q.eval c = 0 := by
          simp only [Q, eval_pow, eval_add, eval_X, eval_C, c, neg_add_cancel, hs,
            zero_pow (Nat.succ_ne_zero n)]
        rw [eval_sub, hPeval_c, hQc, sub_self, eval_C] at he; exact he.symm
      rw [hc0, map_zero] at hC; exact sub_eq_zero.mp hC
    have heval := congrArg (eval b) hPQ
    simp only [P, Q, poly_eval_sum, eval_mul, eval_C, eval_pow, eval_add, eval_X] at heval
    simpa only [show b + (a + ∑ i ∈ s, x i) = a + b + ∑ i ∈ s, x i by ring] using heval

/-- **One-sided Hurwitz–Abel multinomial identity**: over any commutative ring `R`,
`∑ t ⊆ s, abelFactor x a t * (b + ∑ i ∈ s \ t, x i) ^ (s \ t).card` equals
`(a + b + ∑ i ∈ s, x i) ^ s.card`. -/
theorem hurwitzAbel_oneSided {α R : Type*} [DecidableEq α] [CommRing R]
    (s : Finset α) (x : α → R) (a b : R) :
    ∑ t ∈ s.powerset, abelFactor x a t * (b + ∑ i ∈ s \ t, x i) ^ (s \ t).card =
      (a + b + ∑ i ∈ s, x i) ^ s.card := by
  have : CharZero (MvPolynomial (α ⊕ Bool) ℤ) :=
    ⟨fun _ _ h ↦ by simpa using congrArg MvPolynomial.constantCoeff h⟩
  let φ : MvPolynomial (α ⊕ Bool) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim x (fun c ↦ if c then a else b))
  have hx : ∀ i, φ (MvPolynomial.X (Sum.inl i)) = x i := fun i ↦ by simp [φ]
  simpa only [map_sum, map_mul, map_pow, map_add, map_abelFactor, show φ ∘ _ = x from funext hx,
    hx, show φ (MvPolynomial.X (Sum.inr true)) = a by simp [φ],
    show φ (MvPolynomial.X (Sum.inr false)) = b by simp [φ]] using
    congrArg φ (hurwitzAbel_oneSided_domain s (fun i ↦ MvPolynomial.X (Sum.inl i))
      (MvPolynomial.X (Sum.inr true)) (MvPolynomial.X (Sum.inr false)))

/-- **Symmetric Hurwitz–Abel multinomial identity**: over any commutative ring `R`,
`∑ t ⊆ s, abelFactor x a t * abelFactor x b (s \ t) = abelFactor x (a + b) s`. -/
theorem hurwitzAbel_symm {α R : Type*} [DecidableEq α] [CommRing R]
    (s : Finset α) (x : α → R) (a b : R) :
    ∑ t ∈ s.powerset, abelFactor x a t * abelFactor x b (s \ t) = abelFactor x (a + b) s := by
  let xM : α → MvPolynomial (α ⊕ Bool) ℤ := fun i ↦ MvPolynomial.X (Sum.inl i)
  let aM : MvPolynomial (α ⊕ Bool) ℤ := MvPolynomial.X (Sum.inr true)
  let bM : MvPolynomial (α ⊕ Bool) ℤ := MvPolynomial.X (Sum.inr false)
  have hmul : (aM + bM + ∑ i ∈ s, xM i) *
        (∑ t ∈ s.powerset, abelFactor xM aM t * abelFactor xM bM (s \ t)) =
      (aM + bM + ∑ i ∈ s, xM i) * abelFactor xM (aM + bM) s := by
    rw [mul_sum, sum_congr rfl (g := fun t ↦
        aM * (abelFactor xM bM (s \ t) * (aM + ∑ i ∈ t, xM i) ^ t.card) +
          bM * (abelFactor xM aM t * (bM + ∑ i ∈ s \ t, xM i) ^ (s \ t).card)) fun t ht ↦ by
      have hsum := sum_sdiff (f := xM) (mem_powerset.mp ht)
      rw [show aM + bM + ∑ i ∈ s, xM i = (aM + ∑ i ∈ t, xM i) + (bM + ∑ i ∈ s \ t, xM i) by
        linear_combination -hsum, add_mul]
      linear_combination abelFactor xM bM (s \ t) * add_sum_mul_abelFactor xM aM t +
        abelFactor xM aM t * add_sum_mul_abelFactor xM bM (s \ t),
      sum_add_distrib, ← mul_sum, ← mul_sum,
      show ∑ t ∈ s.powerset, abelFactor xM bM (s \ t) * (aM + ∑ i ∈ t, xM i) ^ t.card =
          ∑ u ∈ s.powerset, abelFactor xM bM u * (aM + ∑ i ∈ s \ u, xM i) ^ (s \ u).card from
        sum_bij' (fun t _ ↦ s \ t) (fun u _ ↦ s \ u) (fun _ _ ↦ mem_powerset.mpr sdiff_subset)
          (fun _ _ ↦ mem_powerset.mpr sdiff_subset)
          (fun t ht ↦ Finset.sdiff_sdiff_eq_self (mem_powerset.mp ht))
          (fun u hu ↦ Finset.sdiff_sdiff_eq_self (mem_powerset.mp hu))
          (fun t ht ↦ by rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp ht)]),
      hurwitzAbel_oneSided s xM bM aM, hurwitzAbel_oneSided s xM aM bM,
      show bM + aM + ∑ i ∈ s, xM i = aM + bM + ∑ i ∈ s, xM i by ring, ← add_mul,
      ← add_sum_mul_abelFactor xM (aM + bM) s]
  have hne : aM + bM + ∑ i ∈ s, xM i ≠ 0 := fun h0 ↦ by
    let e : MvPolynomial (α ⊕ Bool) ℤ →+* ℤ :=
      MvPolynomial.eval₂Hom (RingHom.id ℤ) (Sum.elim (fun _ ↦ 0) (fun c ↦ if c then 1 else 0))
    have h1 := congrArg e h0; simp [e, xM, aM, bM] at h1
  let φ : MvPolynomial (α ⊕ Bool) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim x (fun c ↦ if c then a else b))
  simpa only [map_sum, map_mul, map_add, map_abelFactor,
    show φ ∘ xM = x from funext fun i ↦ by simp [φ, xM], show φ aM = a by simp [φ, aM],
    show φ bM = b by simp [φ, bM]] using congrArg φ (mul_left_cancel₀ hne hmul)

/-- **Proper-subset form of Hurwitz–Abel**: over any field `R`, for `2 ≤ s.card`, `a ≠ 0`, and
`b + ∑ i ∈ s, w i ≠ 0`, the sum over proper nonempty subsets `t ⊂ s` decomposes into two
difference quotients. -/
theorem hurwitzAbel_proper_sum {α R : Type*} [DecidableEq α] [Field R]
    {s : Finset α} (hs : 2 ≤ s.card) (w : α → R) {a b : R}
    (ha : a ≠ 0) (hb : b + ∑ i ∈ s, w i ≠ 0) :
    ∑ t ∈ s.powerset.filter (fun t ↦ t.Nonempty ∧ t ≠ s),
      (a - ∑ i ∈ t, w i) ^ (t.card - 1) * (b + ∑ i ∈ t, w i) ^ ((s \ t).card - 1) =
    ((a + b) ^ (s.card - 1) - b ^ (s.card - 1)) / a +
      ((a + b) ^ (s.card - 1) - (a - ∑ i ∈ s, w i) ^ (s.card - 1)) / (b + ∑ i ∈ s, w i) := by
  let b' : R := b + ∑ i ∈ s, w i
  have hsne : s.Nonempty := card_pos.mp (by omega)
  have hsymm := hurwitzAbel_symm s (fun i ↦ -w i) a b'
  rw [← add_sum_erase _ _ (empty_mem_powerset s),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨hsne.ne_empty, mem_powerset_self s⟩),
    show (s.powerset.erase ∅).erase s = s.powerset.filter (fun t ↦ t.Nonempty ∧ t ≠ s) by
      ext t; simp only [mem_filter, mem_erase, nonempty_iff_ne_empty]; tauto,
    show ∑ t ∈ s.powerset.filter (fun t ↦ t.Nonempty ∧ t ≠ s),
          abelFactor (fun i ↦ -w i) a t * abelFactor (fun i ↦ -w i) b' (s \ t) =
        (a * b') * ∑ t ∈ s.powerset.filter (fun t ↦ t.Nonempty ∧ t ≠ s),
          (a - ∑ i ∈ t, w i) ^ (t.card - 1) * (b + ∑ i ∈ t, w i) ^ ((s \ t).card - 1) by
      rw [mul_sum]; refine sum_congr rfl fun t ht ↦ ?_
      simp only [mem_filter, mem_powerset] at ht
      have hst_ne : (s \ t).Nonempty := sdiff_nonempty.mpr fun h ↦ ht.2.2 (Subset.antisymm ht.1 h)
      rw [abelFactor_of_nonempty _ _ ht.2.1, abelFactor_of_nonempty _ _ hst_ne, sum_neg_distrib,
        sum_neg_distrib, show b' + -∑ i ∈ s \ t, w i = b + ∑ i ∈ t, w i by
          have hst := sum_sdiff (f := w) ht.1; simp only [b']; linear_combination -hst,
        ← sub_eq_add_neg]; ring,
    Finset.sdiff_empty, Finset.sdiff_self, abelFactor_empty, abelFactor_empty, one_mul, mul_one,
    abelFactor_of_nonempty _ _ hsne, abelFactor_of_nonempty _ _ hsne,
    abelFactor_of_nonempty _ _ hsne, sum_neg_distrib,
    show b' + -∑ i ∈ s, w i = b by simp only [b']; ring,
    show a + b' + -∑ i ∈ s, w i = a + b by simp only [b']; ring, ← sub_eq_add_neg] at hsymm
  have hb' : b' ≠ 0 := hb
  field_simp [ha, hb']; linear_combination hsymm

end HurwitzAbel

/-! ### Partition Abel-power sums and closed form -/

/-- The `k`-block Abel-power sum over finite set partitions of `s`. -/
def finpartitionAbelSum {α R : Type*} [DecidableEq α] [CommRing R]
    (s : Finset α) (y : α → R) (k : ℕ) : R :=
  ∑ P ∈ (univ : Finset (Finpartition s)).filter (fun P ↦ P.parts.card = k),
    ∏ B ∈ P.parts, (1 - ∑ i ∈ B, y i) ^ (B.card - 1)

/-- Defining equation for `finpartitionAbelSum`. -/
theorem finpartitionAbelSum_def {α R : Type*} [DecidableEq α] [CommRing R]
    (s : Finset α) (y : α → R) (k : ℕ) :
    finpartitionAbelSum s y k =
      ∑ P ∈ (univ : Finset (Finpartition s)).filter (fun P ↦ P.parts.card = k),
        ∏ B ∈ P.parts, (1 - ∑ i ∈ B, y i) ^ (B.card - 1) := by rfl

/-- `finpartitionAbelSum` for `0` blocks is `1` when `s = ∅` and `0` otherwise. -/
@[simp]
theorem finpartitionAbelSum_zero {α R : Type*} [DecidableEq α] [CommRing R]
    (s : Finset α) (y : α → R) : finpartitionAbelSum s y 0 = if s = ∅ then 1 else 0 := by
  rw [finpartitionAbelSum_def]
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      show (univ : Finset (Finpartition (∅ : Finset α))).filter (fun P ↦ P.parts.card = 0) =
          {Finpartition.empty (Finset α)} by
        ext P; have hPe : P = Finpartition.empty (Finset α) := by
          ext B; simp only [Finpartition.empty_parts, notMem_empty, iff_false]
          exact fun hB ↦ P.ne_bot hB (subset_empty.mp (P.le hB))
        simp [hPe]]; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs.ne_empty]
    refine sum_eq_zero fun P hP ↦ absurd (by
      simpa [card_eq_zero.mp (mem_filter.mp hP).2] using P.sup_parts : (∅ : Finset α) = s).symm
      hs.ne_empty

/-- `finpartitionAbelSum` for `1` block on a nonempty finite set `s`. -/
theorem finpartitionAbelSum_one {α R : Type*} [DecidableEq α] [CommRing R]
    {s : Finset α} (hs : s.Nonempty) (y : α → R) :
    finpartitionAbelSum s y 1 = (1 - ∑ i ∈ s, y i) ^ (s.card - 1) := by
  rw [finpartitionAbelSum_def,
    show (univ : Finset (Finpartition s)).filter (fun P ↦ P.parts.card = 1) =
        {Finpartition.indiscrete hs.ne_empty} by
      ext P; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      refine ⟨fun hcard ↦ ?_, fun h ↦ by subst h; simp⟩
      obtain ⟨B, hB⟩ := card_eq_one.mp hcard
      have hBs : B = s := by simpa [hB] using P.sup_parts
      ext; simp [hB, hBs]]; simp

/-- `finpartitionAbelSum s y k` vanishes whenever `s.card < k`. -/
theorem finpartitionAbelSum_eq_zero_of_lt {α R : Type*} [DecidableEq α] [CommRing R]
    {s : Finset α} {k : ℕ} (hk : s.card < k) (y : α → R) : finpartitionAbelSum s y k = 0 := by
  rw [finpartitionAbelSum_def]
  refine sum_eq_zero fun P hP ↦ absurd ((mem_filter.mp hP).2 ▸ P.card_parts_le_card) (not_le.mpr hk)

private lemma mul_finpartitionAbelSum_succ {α R : Type*} [DecidableEq α] [CommRing R]
    (s : Finset α) (y : α → R) {k : ℕ} (hk : 1 ≤ k) :
    ((k + 1 : ℕ) : R) * finpartitionAbelSum s y (k + 1) =
      ∑ D ∈ s.powerset.filter (fun D ↦ D.Nonempty ∧ D ≠ s),
        (1 - ∑ i ∈ D, y i) ^ (D.card - 1) * finpartitionAbelSum (s \ D) y k := by
  let w : Finset α → R := fun B ↦ (1 - ∑ i ∈ B, y i) ^ (B.card - 1)
  let U : Finset (Finpartition s) := univ
  rw [finpartitionAbelSum_def, mul_sum,
    sum_congr rfl (g := fun P ↦ ∑ _D ∈ P.parts, ∏ B ∈ P.parts, w B) fun P hP ↦ by
      simp only [mem_filter, mem_univ, true_and] at hP; rw [sum_const, nsmul_eq_mul, hP],
    sum_sigma', show ∑ x ∈ (U.filter (fun P ↦ P.parts.card = k + 1)).sigma Finpartition.parts,
        ∏ B ∈ x.1.parts, w B =
      ∑ D ∈ s.powerset.filter (fun D ↦ D.Nonempty ∧ D ≠ s),
        ∑ P ∈ U.filter (fun P ↦ P.parts.card = k + 1 ∧ D ∈ P.parts), ∏ B ∈ P.parts, w B by
      rw [sum_sigma']
      refine sum_bij' (fun x _ ↦ ⟨x.2, x.1⟩) (fun z _ ↦ ⟨z.2, z.1⟩)
        (fun ⟨P, D⟩ hx ↦ by
          simp only [U, mem_sigma, mem_filter, mem_univ, true_and, mem_powerset] at hx ⊢
          refine ⟨⟨P.le hx.2, nonempty_iff_ne_empty.mpr (P.ne_bot hx.2), ?_⟩, hx.1, hx.2⟩
          rintro rfl
          have hPeq : P.parts = {D} := by
            ext B; simp only [mem_singleton]; refine ⟨fun hBP ↦ ?_, fun h ↦ h ▸ hx.2⟩
            by_contra hBD
            exact P.ne_bot hBP (disjoint_self.mp ((P.disjoint hBP hx.2 hBD).mono_right (P.le hBP)))
          have : P.parts.card = 1 := by rw [hPeq, card_singleton]
          omega)
        (fun ⟨D, P⟩ hz ↦ by
          simp only [U, mem_sigma, mem_filter, mem_univ, true_and] at hz ⊢; exact ⟨hz.2.1, hz.2.2⟩)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)]
  refine sum_congr rfl fun D hD ↦ ?_
  simp only [mem_filter, mem_powerset] at hD; rw [finpartitionAbelSum_def, mul_sum]
  let e := Finpartition.extendBlockEquiv hD.1 hD.2.1
  refine sum_bij' (fun P hP ↦ e.symm ⟨P, (mem_filter.mp hP).2.2⟩) (fun Q _ ↦ (e Q).1)
    (fun P hP ↦ by
      simp only [U, mem_filter, mem_univ, true_and] at hP ⊢
      have hc : (e (e.symm ⟨P, hP.2⟩)).1.parts.card = (e.symm ⟨P, hP.2⟩).parts.card + 1 :=
        Finpartition.card_parts_extendBlockEquiv hD.1 hD.2.1 _
      simp only [Equiv.apply_symm_apply] at hc; omega)
    (fun Q hQ ↦ by
      simp only [U, mem_filter, mem_univ, true_and] at hQ ⊢
      exact ⟨by rw [Finpartition.card_parts_extendBlockEquiv, hQ], (e Q).2⟩)
    (fun P hP ↦ congrArg Subtype.val (e.apply_symm_apply ⟨P, (mem_filter.mp hP).2.2⟩))
    (fun Q _ ↦ e.symm_apply_apply Q) fun P hP ↦ ?_
  simp only [U, mem_filter, mem_univ, true_and] at hP
  set Q := e.symm ⟨P, hP.2⟩
  have hparts : P.parts = insert D Q.parts := by
    have hp : (e Q).1.parts = insert D Q.parts := Finpartition.parts_extendBlockEquiv hD.1 hD.2.1 Q
    rwa [congrArg Subtype.val (e.apply_symm_apply ⟨P, hP.2⟩)] at hp
  rw [hparts, prod_insert fun hDQ ↦ by
    obtain ⟨x, hx⟩ := hD.2.1; exact (mem_sdiff.mp (Q.le hDQ hx)).2 hx]

private lemma sum_range_alt_choose_diff {R : Type*} [CommRing R] (n : ℕ) (g : ℕ → R) :
    ∑ j ∈ range (n + 1), (-1 : R) ^ (n - j) * (n.choose j : R) * (g (j + 1) - g j) =
      ∑ j ∈ range (n + 2), (-1 : R) ^ (n + 1 - j) * ((n + 1).choose j : R) * g j := by
  simp_rw [mul_sub, sum_sub_distrib]
  rw [sum_range_succ _ n, sum_range_succ' _ n, sum_range_succ' _ (n + 1), sum_range_succ _ n]
  have hmid : (∑ j ∈ range n, (-1 : R) ^ (n - j) * (n.choose j : R) * g (j + 1)) -
        (∑ j ∈ range n, (-1 : R) ^ (n - (j + 1)) * (n.choose (j + 1) : R) * g (j + 1)) =
      ∑ j ∈ range n, (-1 : R) ^ (n - j) * ((n + 1).choose (j + 1) : R) * g (j + 1) := by
    rw [← sum_sub_distrib]; refine sum_congr rfl fun j hj ↦ ?_
    have hj' := mem_range.mp hj
    rw [Nat.choose_succ_succ, Nat.cast_add,
      show (-1 : R) ^ (n - j) = -((-1 : R) ^ (n - (j + 1))) by
        rw [show n - j = (n - (j + 1)) + 1 by omega, pow_succ]; ring]; ring
  simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul,
    Nat.choose_zero_right, mul_one, Nat.sub_zero, Nat.add_sub_add_right]
  rw [show (-1 : R) ^ (n + 1) = -((-1 : R) ^ n) by rw [pow_succ]; ring]; linear_combination hmid

private lemma sum_range_alt_choose_zero {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ range (k + 1), (-1 : R) ^ (k - j) * (k.choose j : R) = 0 := by
  rw [show ∑ j ∈ range (k + 1), (-1 : R) ^ (k - j) * (k.choose j : R) = (1 + (-1 : R)) ^ k by
    rw [add_pow]; exact sum_congr rfl fun _ _ ↦ by rw [one_pow, one_mul],
    add_neg_cancel, zero_pow (by omega)]

/-- **Closed form for the `k`-block Abel-power sum** over a field of characteristic zero:
for nonempty `s` and `1 ≤ k`, `finpartitionAbelSum s y k` equals `((k - 1)!)⁻¹` times the
`(k - 1)`-st forward difference of `t ↦ (t - ∑ i ∈ s, y i) ^ (s.card - 1)` at `t = 1`. -/
theorem finpartitionAbelSum_eq {α R : Type*} [DecidableEq α] [Field R] [CharZero R]
    {s : Finset α} (hs : s.Nonempty) (y : α → R) {k : ℕ} (hk : 1 ≤ k) :
    finpartitionAbelSum s y k =
      ((k - 1).factorial : R)⁻¹ *
        ∑ j ∈ range k, (-1 : R) ^ (k - 1 - j) * ((k - 1).choose j : R) *
          ((j + 1 : R) - ∑ i ∈ s, y i) ^ (s.card - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction m generalizing s with
  | zero => simp [finpartitionAbelSum_one hs]
  | succ m ih =>
    rcases lt_or_ge s.card 2 with hs1 | hs2
    · have hsc : s.card = 1 := by have := one_le_card.mpr hs; omega
      rw [finpartitionAbelSum_eq_zero_of_lt (by omega)]
      simp only [hsc, Nat.sub_self, pow_zero, mul_one, Nat.add_sub_cancel]
      rw [sum_range_alt_choose_zero (by omega), mul_zero]
    · apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega : m + 2 ≠ 0) : ((m + 2 : ℕ) : R) ≠ 0)
      rw [mul_finpartitionAbelSum_succ s y (by omega)]
      let Y : R := ∑ i ∈ s, y i
      let g : ℕ → R := fun r ↦ ((r + 1 : R) - Y) ^ (s.card - 1)
      let S := s.powerset.filter (fun D ↦ D.Nonempty ∧ D ≠ s)
      let f : Finset α → R := fun D ↦ (1 - ∑ i ∈ D, y i) ^ (D.card - 1)
      have hm1 : ((m + 1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hih : ∑ D ∈ S, f D * finpartitionAbelSum (s \ D) y (m + 1) =
          (m.factorial : R)⁻¹ * ∑ j ∈ range (m + 1), (-1 : R) ^ (m - j) * (m.choose j : R) *
            ((g (j + 1) - g j) + (g (j + 1) - g 0) / (j + 1 : R)) := by
        rw [sum_congr rfl (g := fun D ↦ ∑ j ∈ range (m + 1),
              (m.factorial : R)⁻¹ * ((-1 : R) ^ (m - j) * (m.choose j : R) *
                (f D * (((j + 1 : R) - Y) + ∑ i ∈ D, y i) ^ ((s \ D).card - 1)))) fun D hD ↦ by
            simp only [S, mem_filter, mem_powerset] at hD
            rw [ih (sdiff_nonempty.mpr fun h ↦ hD.2.2 (Subset.antisymm hD.1 h)), mul_sum, mul_sum]
            refine sum_congr rfl fun j _ ↦ ?_
            have hst := sum_sdiff (f := y) hD.1
            rw [show (j + 1 : R) - ∑ i ∈ s \ D, y i = ((j + 1 : R) - Y) + ∑ i ∈ D, y i by
              simp only [Y]; linear_combination -hst, Nat.add_sub_cancel]; ring,
          sum_comm, mul_sum]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [← mul_sum, ← mul_sum]
        have hb : ((j + 1 : R) - Y) + ∑ i ∈ s, y i ≠ 0 := by
          rw [show ((j + 1 : R) - Y) + ∑ i ∈ s, y i = ((j + 1 : ℕ) : R) by
            simp only [Y, Nat.cast_add, Nat.cast_one]; ring]
          exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
        rw [show ∑ D ∈ S, f D * (((j + 1 : R) - Y) + ∑ i ∈ D, y i) ^ ((s \ D).card - 1) = _ from
          hurwitzAbel_proper_sum hs2 y one_ne_zero hb]
        simp only [g, show 1 + ((j + 1 : R) - Y) = ((j + 1 : ℕ) + 1 : R) - Y by push_cast; ring,
          show ((j + 1 : R) - Y) + ∑ i ∈ s, y i = (j + 1 : R) by simp only [Y]; ring,
          show (1 : R) - ∑ i ∈ s, y i = ((0 : ℕ) + 1 : R) - Y by simp [Y], div_one]
      have hpart2 : ∑ j ∈ range (m + 1), (-1 : R) ^ (m - j) * (m.choose j : R) *
            ((g (j + 1) - g 0) / (j + 1 : R)) =
          ((m + 1 : ℕ) : R)⁻¹ * ∑ j ∈ range (m + 2),
            (-1 : R) ^ (m + 1 - j) * ((m + 1).choose j : R) * g j := by
        rw [sum_congr rfl (g := fun j ↦ ((m + 1 : ℕ) : R)⁻¹ *
              ((-1 : R) ^ (m - j) * ((m + 1).choose (j + 1) : R) * (g (j + 1) - g 0))) fun j _ ↦ by
            have hj1 : (j + 1 : R) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
            have hch : ((m + 1 : ℕ) : R) * (m.choose j : R) =
                (j + 1 : R) * ((m + 1).choose (j + 1) : R) := by
              have := (Nat.add_one_mul_choose_eq m j).trans (mul_comm _ _); exact_mod_cast this
            have hcore : (m.choose j : R) / (j + 1 : R) =
                ((m + 1 : ℕ) : R)⁻¹ * ((m + 1).choose (j + 1) : R) := by
              field_simp [hm1, hj1]; linear_combination hch
            rw [show (-1 : R) ^ (m - j) * (m.choose j : R) * ((g (j + 1) - g 0) / (j + 1 : R)) =
              (-1 : R) ^ (m - j) * (g (j + 1) - g 0) * ((m.choose j : R) / (j + 1 : R)) by ring,
              hcore]; ring,
          ← mul_sum]; congr 1
        rw [sum_range_succ' _ (m + 1)]
        have hz := sum_range_alt_choose_zero (R := R) (k := m + 1) (by omega)
        rw [sum_range_succ' _ (m + 1)] at hz
        simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
        simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero,
          Nat.add_sub_add_right] at hz ⊢
        linear_combination -g 0 * hz
      rw [hih]; simp_rw [mul_add, sum_add_distrib]
      rw [sum_range_alt_choose_diff m g, hpart2, Nat.add_sub_cancel, Nat.factorial_succ,
        Nat.cast_mul]
      have hmf : (m.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hcoeff : (m.factorial : R)⁻¹ * (1 + ((m + 1 : ℕ) : R)⁻¹) =
          ((m + 2 : ℕ) : R) * (((m + 1 : ℕ) : R) * (m.factorial : R))⁻¹ := by
        field_simp [hm1, hmf]; push_cast; ring
      linear_combination (∑ j ∈ range (m + 2),
        (-1 : R) ^ (m + 1 - j) * ((m + 1).choose j : R) * g j) * hcoeff

/-! ### Forward-difference operator identities and alternating factorial sums -/

section AlternatingFactorialSums

open Polynomial

private noncomputable def polyFwdDiff {R : Type*} [CommRing R] (p : Polynomial R) : Polynomial R :=
  p.comp (X + 1) - p

private lemma polyFwdDiff_iter_add {R : Type*} [CommRing R] :
    ∀ (r : ℕ) (p q : Polynomial R), polyFwdDiff^[r] (p + q) = polyFwdDiff^[r] p + polyFwdDiff^[r] q
  | 0, _, _ => rfl
  | r + 1, p, q => by
    simp only [Function.iterate_succ_apply', polyFwdDiff_iter_add r, polyFwdDiff, add_comp]; ring

private lemma polyFwdDiff_iter_C_mul {R : Type*} [CommRing R] :
    ∀ (r : ℕ) (c : R) (p : Polynomial R), polyFwdDiff^[r] (C c * p) = C c * polyFwdDiff^[r] p
  | 0, _, _ => rfl
  | r + 1, c, p => by
    simp only [Function.iterate_succ_apply', polyFwdDiff_iter_C_mul r, polyFwdDiff, mul_comp,
      C_comp]; ring

private lemma polyFwdDiff_iter_eval {R : Type*} [CommRing R] :
    ∀ (r : ℕ) (p : Polynomial R) (t : R), (polyFwdDiff^[r] p).eval t =
      ∑ j ∈ range (r + 1), (-1 : R) ^ (r - j) * (r.choose j : R) * p.eval (t + j)
  | 0, _, _ => by simp
  | r + 1, p, t => by
    rw [Function.iterate_succ_apply',
      show (polyFwdDiff (polyFwdDiff^[r] p)).eval t =
        (polyFwdDiff^[r] p).eval (t + 1) - (polyFwdDiff^[r] p).eval t by
        simp [polyFwdDiff, eval_comp], polyFwdDiff_iter_eval r p (t + 1),
      polyFwdDiff_iter_eval r p t, ← sum_sub_distrib,
      sum_congr rfl (g := fun j ↦ (-1 : R) ^ (r - j) * (r.choose j : R) *
          (p.eval (t + ((j + 1 : ℕ) : R)) - p.eval (t + (j : R)))) fun j _ ↦ by
        rw [show t + 1 + (j : R) = t + ((j + 1 : ℕ) : R) by push_cast; ring]; ring]
    exact sum_range_alt_choose_diff r (fun j ↦ p.eval (t + (j : R)))

private lemma polyFwdDiff_iter_descPochhammer_eval_zero {R : Type*} [CommRing R] (r d : ℕ) :
    (polyFwdDiff^[r] (descPochhammer R d)).eval 0 = if r = d then (d.factorial : R) else 0 := by
  induction r generalizing d with
  | zero =>
    simp only [Function.iterate_zero_apply, descPochhammer_eval_zero]
    split_ifs with h1 h2 h2 <;> [simp [h1]; exact absurd h1.symm h2; exact absurd h2.symm h1; rfl]
  | succ r ih =>
    cases d with
    | zero =>
      rw [Function.iterate_succ_apply, descPochhammer_zero,
        show polyFwdDiff (1 : Polynomial R) = C 0 * 1 by simp [polyFwdDiff],
        polyFwdDiff_iter_C_mul]; simp
    | succ d =>
      rw [Function.iterate_succ_apply,
        show polyFwdDiff (descPochhammer R (d + 1)) = C ((d + 1 : ℕ) : R) * descPochhammer R d by
          rw [polyFwdDiff, descPochhammer_succ_left, mul_comp, X_comp, comp_assoc,
            show (X - 1 : Polynomial R).comp (X + 1) = X by simp, comp_X,
            ← descPochhammer_succ_left, descPochhammer_succ_right, C_eq_natCast]
          push_cast; ring,
        polyFwdDiff_iter_C_mul, eval_mul, eval_C, ih d]
      split_ifs with h1 h2 h2
      · subst h1; rw [Nat.factorial_succ, Nat.cast_mul]
      · exact absurd (by omega : r + 1 = d + 1) h2
      · exact absurd (by omega : r = d) h1
      · simp

private lemma descPochhammer_eval_neg_one {R : Type*} [CommRing R] :
    ∀ m : ℕ, (descPochhammer R m).eval (-1) = (-1 : R) ^ m * (m.factorial : R)
  | 0 => by simp
  | m + 1 => by
    rw [descPochhammer_succ_eval, descPochhammer_eval_neg_one m, Nat.factorial_succ, Nat.cast_mul,
      pow_succ]; push_cast; ring

private lemma descPochhammer_monic_natDegree {R : Type*} [CommRing R] [Nontrivial R] :
    ∀ d : ℕ, (descPochhammer R d).Monic ∧ (descPochhammer R d).natDegree = d
  | 0 => by simp [monic_one]
  | d + 1 => by
    have ih := descPochhammer_monic_natDegree (R := R) d
    rw [descPochhammer_succ_right, ← C_eq_natCast]
    exact ⟨ih.1.mul (monic_X_sub_C (d : R)), by
      rw [ih.1.natDegree_mul (monic_X_sub_C (d : R)), ih.2, natDegree_X_sub_C]⟩

private lemma sum_Icc_fwdDiff_eq_of_descPochhammer {R : Type*} [CommRing R] [Nontrivial R]
    (lo n : ℕ) (w : ℕ → R) (L : Polynomial R → R)
    (hadd : ∀ p q, L (p + q) = L p + L q) (hsmul : ∀ c p, L (C c * p) = c * L p)
    (hlt : ∀ d < lo, L (descPochhammer R d) = 0)
    (hge : ∀ d, lo ≤ d → d ≤ n → w d * (d.factorial : R) = L (descPochhammer R d)) :
    ∀ p : Polynomial R, p.natDegree ≤ n →
      ∑ r ∈ Icc lo n, w r * (polyFwdDiff^[r] p).eval 0 = L p := by
  have hbasis : ∀ d ≤ n,
      ∑ r ∈ Icc lo n, w r * (polyFwdDiff^[r] (descPochhammer R d)).eval 0 =
        L (descPochhammer R d) := fun d hd ↦ by
    simp_rw [polyFwdDiff_iter_descPochhammer_eval_zero]
    rcases lt_or_ge d lo with hdlt | hdge
    · rw [sum_eq_zero fun r hr ↦ by
        rw [mem_Icc] at hr; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), mul_zero],
        hlt d hdlt]
    · rw [sum_eq_single d
        (fun r _ hrd ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrd, mul_zero])
        (fun hnot ↦ absurd (mem_Icc.mpr ⟨hdge, hd⟩) hnot),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hge d hdge hd]
  have hsc : ∀ (c : R) (d : ℕ), d ≤ n →
      ∑ r ∈ Icc lo n, w r * (polyFwdDiff^[r] (C c * descPochhammer R d)).eval 0 =
        L (C c * descPochhammer R d) := fun c d hd ↦ by
    simp only [polyFwdDiff_iter_C_mul, eval_mul, eval_C, hsmul]
    rw [← hbasis d hd, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  suffices h : ∀ m ≤ n, ∀ p : Polynomial R, p.natDegree ≤ m →
      ∑ r ∈ Icc lo n, w r * (polyFwdDiff^[r] p).eval 0 = L p from h n le_rfl
  intro m hm; induction m with
  | zero =>
    intro p hp
    rw [show p = C (p.coeff 0) * descPochhammer R 0 by
      rw [descPochhammer_zero, mul_one]; exact eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hp)]
    exact hsc (p.coeff 0) 0 (Nat.zero_le n)
  | succ m ih =>
    intro p hp
    let q : Polynomial R := p - C (p.coeff (m + 1)) * descPochhammer R (m + 1)
    have hmd := descPochhammer_monic_natDegree (R := R) (m + 1)
    have hq_deg : q.natDegree ≤ m := by
      rw [natDegree_le_iff_coeff_eq_zero]; intro k hk; simp only [q, coeff_sub, coeff_C_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hgt
      · simp [show (descPochhammer R (m + 1)).coeff (m + 1) = 1 by
          simpa [hmd.2] using hmd.1.coeff_natDegree]
      · simp [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hgt),
          coeff_eq_zero_of_natDegree_lt (by rw [hmd.2]; omega :
            (descPochhammer R (m + 1)).natDegree < k)]
    rw [show p = q + C (p.coeff (m + 1)) * descPochhammer R (m + 1) by simp [q]]
    simp only [polyFwdDiff_iter_add, eval_add, mul_add, sum_add_distrib, hadd,
      ih (Nat.le_of_succ_le hm) q hq_deg, hsc (p.coeff (m + 1)) (m + 1) hm]

private lemma sum_finpartition_eq_fwdDiff {α R : Type*} [DecidableEq α] [Field R] [CharZero R]
    {s : Finset α} (hs : s.Nonempty) (y : α → R) {lo : ℕ} (hlo : 1 ≤ lo) (c : ℕ → R) :
    (∑ P : Finpartition s with lo ≤ P.parts.card,
        c P.parts.card * ∏ B ∈ P.parts, (1 - ∑ i ∈ B, y i) ^ (B.card - 1)) =
      ∑ r ∈ Icc (lo - 1) (s.card - 1), c (r + 1) * (r.factorial : R)⁻¹ *
        (polyFwdDiff^[r] ((X + C (1 - ∑ i ∈ s, y i)) ^ (s.card - 1))).eval 0 := by
  have hs1 : 1 ≤ s.card := one_le_card.mpr hs
  rw [← sum_fiberwise_of_maps_to (g := fun P : Finpartition s ↦ P.parts.card) (t := Icc lo s.card)
    (fun P hP ↦ mem_Icc.mpr ⟨(mem_filter.mp hP).2, P.card_parts_le_card⟩)]
  refine sum_bij' (fun k _ ↦ k - 1) (fun r _ ↦ r + 1)
    (fun k hk ↦ by rw [mem_Icc] at hk ⊢; omega) (fun r hr ↦ by rw [mem_Icc] at hr ⊢; omega)
    (fun k hk ↦ by rw [mem_Icc] at hk; omega) (fun _ _ ↦ by omega) fun k hk ↦ ?_
  rw [mem_Icc] at hk
  have hfilt : ((univ : Finset (Finpartition s)).filter (fun P ↦ lo ≤ P.parts.card)).filter
        (fun P ↦ P.parts.card = k) =
      (univ : Finset (Finpartition s)).filter (fun P ↦ P.parts.card = k) := by
    ext P; simp only [mem_filter, mem_univ, true_and]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hk.1, h⟩⟩
  rw [hfilt, sum_congr rfl fun P hP ↦ by rw [(mem_filter.mp hP).2], ← mul_sum,
    ← finpartitionAbelSum_def, finpartitionAbelSum_eq hs y (by omega), polyFwdDiff_iter_eval,
    show k - 1 + 1 = k by omega, mul_assoc]
  congr 2; refine sum_congr rfl fun j _ ↦ ?_
  simp only [eval_pow, eval_add, eval_X, eval_C, zero_add]; congr 2; ring

private lemma natDegree_X_add_C_pow_le {R : Type*} [CommRing R] (c : R) (m : ℕ) :
    ((X + C c) ^ m).natDegree ≤ m :=
  natDegree_pow_le.trans <| (Nat.mul_le_mul_left m <| (natDegree_add_le _ _).trans <| by
    simpa [natDegree_C] using natDegree_X_le (R := R)).trans (mul_one m).le

/-- **Alternating factorial partition identity for `|P| ≥ 2`**: over a field of characteristic zero,
for `2 ≤ s.card`,
`∑ P with 2 ≤ P.parts.card, (-1)^|P| * (|P| - 2)! * ∏ B ∈ P.parts, (1 - y_B)^(|B|-1)`
equals `(s.card - 1) * (1 - ∑ i ∈ s, y i) ^ (s.card - 2)`. -/
theorem finpartition_alt_factorial_sum_ge_two {α R : Type*} [DecidableEq α] [Field R] [CharZero R]
    {s : Finset α} (hs : 2 ≤ s.card) (y : α → R) :
    (∑ P : Finpartition s with 2 ≤ P.parts.card,
        (-1 : R) ^ P.parts.card * ((P.parts.card - 2).factorial : R) *
          ∏ B ∈ P.parts, (1 - ∑ i ∈ B, y i) ^ (B.card - 1)) =
      ((s.card - 1 : ℕ) : R) * (1 - ∑ i ∈ s, y i) ^ (s.card - 2) := by
  rw [sum_finpartition_eq_fwdDiff (card_pos.mp (by omega)) y (by omega)
    (fun k ↦ (-1 : R) ^ k * ((k - 2).factorial : R)), show 2 - 1 = 1 by rfl,
    sum_Icc_fwdDiff_eq_of_descPochhammer (R := R) 1 (s.card - 1) _ (fun p ↦ (derivative p).eval 0)
      (fun _ _ ↦ by simp only [map_add, eval_add])
      (fun _ _ ↦ by simp only [derivative_C_mul, eval_mul, eval_C])
      (fun d hd ↦ by rcases d with _ | _ <;> [simp; omega])
      (fun d hd _ ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
        rw [mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))),
          mul_one, descPochhammer_succ_left, derivative_mul, derivative_X, one_mul]
        simp only [eval_add, eval_comp, eval_sub, eval_X, eval_one, eval_mul, zero_sub, zero_mul,
          add_zero, descPochhammer_eval_neg_one, show m + 1 + 1 - 2 = m by omega,
          show (-1 : R) ^ (m + 1 + 1) = (-1 : R) ^ m by
            rw [show m + 1 + 1 = m + 2 by omega, pow_add]; norm_num])
      _ (natDegree_X_add_C_pow_le _ _)]
  simp only [derivative_pow, derivative_add, derivative_X, derivative_C, add_zero, mul_one,
    eval_mul, eval_pow, eval_add, eval_X, eval_C, zero_add,
    show s.card - 1 - 1 = s.card - 2 by omega]

/-- **Alternating factorial partition identity for `|P| ≥ 3`**: over a field of characteristic zero,
for `3 ≤ s.card`,
`∑ P with 3 ≤ P.parts.card, (-1)^(|P| + 1) * (|P| - 3)! * ∏ B ∈ P.parts, (1 - y_B)^(|B|-1)`
equals `(s.card - 1) * (2 - ∑ i ∈ s, y i)^(s.card - 2) - (2 - ∑ i ∈ s, y i)^(s.card - 1) +
(1 - ∑ i ∈ s, y i)^(s.card - 1)`. -/
theorem finpartition_alt_factorial_sum_ge_three {α R : Type*} [DecidableEq α] [Field R] [CharZero R]
    {s : Finset α} (hs : 3 ≤ s.card) (y : α → R) :
    (∑ P : Finpartition s with 3 ≤ P.parts.card,
        (-1 : R) ^ (P.parts.card + 1) * ((P.parts.card - 3).factorial : R) *
          ∏ B ∈ P.parts, (1 - ∑ i ∈ B, y i) ^ (B.card - 1)) =
      ((s.card - 1 : ℕ) : R) * (2 - ∑ i ∈ s, y i) ^ (s.card - 2) -
        (2 - ∑ i ∈ s, y i) ^ (s.card - 1) + (1 - ∑ i ∈ s, y i) ^ (s.card - 1) := by
  rw [sum_finpartition_eq_fwdDiff (card_pos.mp (by omega)) y (by omega)
    (fun k ↦ (-1 : R) ^ (k + 1) * ((k - 3).factorial : R)), show 3 - 1 = 2 by rfl,
    sum_Icc_fwdDiff_eq_of_descPochhammer (R := R) 2 (s.card - 1) _
      (fun p ↦ (derivative p).eval 1 - p.eval 1 + p.eval 0)
      (fun _ _ ↦ by simp only [map_add, eval_add]; ring)
      (fun _ _ ↦ by simp only [derivative_C_mul, eval_mul, eval_C]; ring)
      (fun d hd ↦ by rcases d with _ | _ | _ <;> [simp; simp; omega])
      (fun d hd _ ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
        have hfac : descPochhammer R (m + 2) =
            (X - 1) * (X * (descPochhammer R m).comp (X - 2)) := by
          rw [descPochhammer_succ_left, descPochhammer_succ_left, mul_comp, X_comp, comp_assoc,
            show (X - 1 : Polynomial R).comp (X - 1) = X - 2 by
              simp only [sub_comp, X_comp, one_comp]; ring]; ring
        rw [mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 2))),
          mul_one, descPochhammer_eval_zero, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), hfac,
          derivative_mul, derivative_sub, derivative_X, derivative_one, sub_zero, one_mul]
        simp only [eval_add, eval_mul, eval_X, eval_comp, eval_sub, eval_ofNat, eval_one, sub_self,
          zero_mul, add_zero, one_mul, sub_zero, show (1 : R) - 2 = -1 by ring,
          descPochhammer_eval_neg_one, show m + 2 + 1 - 3 = m by omega,
          show (-1 : R) ^ (m + 2 + 1 + 1) = (-1 : R) ^ m by
            rw [show m + 2 + 1 + 1 = m + 4 by omega, pow_add]; norm_num])
      _ (natDegree_X_add_C_pow_le _ _)]
  simp only [derivative_pow, derivative_add, derivative_X, derivative_C, add_zero, mul_one,
    eval_mul, eval_pow, eval_add, eval_X, eval_C, zero_add,
    show s.card - 1 - 1 = s.card - 2 by omega,
    show (1 : R) + (1 - ∑ i ∈ s, y i) = 2 - ∑ i ∈ s, y i by ring]

/-- Specialization of `finpartition_alt_factorial_sum_ge_three` when `∑ i ∈ s, y i = 2`. -/
theorem finpartition_alt_factorial_sum_ge_three_of_sum_eq_two
    {α R : Type*} [DecidableEq α] [Field R] [CharZero R]
    {s : Finset α} (hs : 3 ≤ s.card) {y : α → R} (hy : ∑ i ∈ s, y i = 2) :
    (∑ P : Finpartition s with 3 ≤ P.parts.card,
        (-1 : R) ^ (P.parts.card + 1) * ((P.parts.card - 3).factorial : R) *
          ∏ B ∈ P.parts, (1 - ∑ i ∈ B, y i) ^ (B.card - 1)) =
      (-1 : R) ^ (s.card - 1) := by
  rw [finpartition_alt_factorial_sum_ge_three hs y, hy, sub_self, zero_pow (by omega),
    zero_pow (by omega), mul_zero, sub_zero, zero_add, show (1 : R) - 2 = -1 by ring]

end AlternatingFactorialSums

end Combinatorics
