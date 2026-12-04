/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Principle of Permanence of Polynomial Identities from Integer Points

This module formalizes the principle of permanence of polynomial identities over integral domains
of characteristic zero and the integer polynomial ring `ℤ`:

1. **Infinite-box base-change permanence**:
   if `P, Q : MvPolynomial σ R` over an integral domain `R` agree on a Cartesian product
   `Set.pi Set.univ s` where every `s i : Set R` is infinite, then `P = Q`, and hence
   `map φ P = map φ Q`, `eval₂ φ x P = eval₂ φ x Q`, and `aeval x P = aeval x Q` hold for every
   ring homomorphism `φ : R →+* K` (and every `R`-algebra `K`) over an arbitrary commutative
   semiring `K`.
2. **Characteristic-zero and integer `ℕ`-point permanence**:
   if `[CharZero R]` and `P, Q : MvPolynomial σ R` agree at all natural-number tuples
   `fun i ↦ (k i : R)` (or all strictly positive natural-number tuples), then `P = Q` and the
   identity transfers to any ring homomorphism `R →+* K`. Specializing to `R = ℤ` yields the
   classical integer polynomial identity trick: any equality between `P, Q : MvPolynomial σ ℤ` on
   all nonnegative integer points (or all positive integer points) holds identically as polynomials
   in `MvPolynomial σ ℤ` and evaluates identically over every commutative ring `K`.

## Main declarations

- `MvPolynomial.eq_of_eval_natCast_eq_of_charZero`,
  `MvPolynomial.eq_zero_of_eval_natCast_eq_zero_of_charZero`,
  `MvPolynomial.eq_of_eval_pos_natCast_eq_of_charZero`,
  `MvPolynomial.map_eq_of_eval_eq_on_infinite_pi`,
  `MvPolynomial.eval₂_eq_of_eval_eq_on_infinite_pi`,
  `MvPolynomial.aeval_eq_of_eval_eq_on_infinite_pi`.
- `MvPolynomial.eq_of_eval_natCast_eq`, `MvPolynomial.eq_zero_of_eval_natCast_eq_zero`,
  `MvPolynomial.eq_of_eval_pos_natCast_eq`, `MvPolynomial.map_intCast_eq_of_eval_natCast_eq`,
  `MvPolynomial.eval₂_intCast_eq_of_eval_natCast_eq`, `MvPolynomial.aeval_eq_of_eval_natCast_eq`,
  `MvPolynomial.aeval_eq_zero_of_eval_natCast_eq_zero`,
  `MvPolynomial.aeval_eq_of_eval_pos_natCast_eq`.
-/

public section

namespace MvPolynomial

/-! ### Infinite-box base-change permanence -/

section InfinitePiPermanence

variable {σ R K : Type*} [CommRing R] [IsDomain R] [CommSemiring K]

/-- Two multivariate polynomials over an integral domain `R` that agree on a Cartesian product of
infinite sets have equal images under any ring homomorphism `φ : R →+* K` to an arbitrary
commutative semiring `K`. -/
theorem map_eq_of_eval_eq_on_infinite_pi (φ : R →+* K) (s : σ → Set R) (hs : ∀ i, (s i).Infinite)
    {P Q : MvPolynomial σ R} (h : ∀ x ∈ Set.pi Set.univ s, eval x P = eval x Q) :
    map φ P = map φ Q := by
  rw [funext_set s hs h]

/-- Two multivariate polynomials over an integral domain `R` that agree on a Cartesian product of
infinite sets satisfy `eval₂ φ x P = eval₂ φ x Q` at every `x : σ → K` for any ring homomorphism
`φ : R →+* K` to an arbitrary commutative semiring `K`. -/
theorem eval₂_eq_of_eval_eq_on_infinite_pi (φ : R →+* K) (s : σ → Set R)
    (hs : ∀ i, (s i).Infinite) {P Q : MvPolynomial σ R}
    (h : ∀ x ∈ Set.pi Set.univ s, eval x P = eval x Q) (x : σ → K) :
    eval₂ φ x P = eval₂ φ x Q := by
  rw [funext_set s hs h]

/-- Two multivariate polynomials over an integral domain `R` that agree on a Cartesian product of
infinite sets evaluate identically via `aeval x` in every `R`-algebra `K`. -/
theorem aeval_eq_of_eval_eq_on_infinite_pi [Algebra R K] (s : σ → Set R)
    (hs : ∀ i, (s i).Infinite) {P Q : MvPolynomial σ R}
    (h : ∀ x ∈ Set.pi Set.univ s, eval x P = eval x Q) (x : σ → K) :
    aeval x P = aeval x Q := by
  rw [funext_set s hs h]

end InfinitePiPermanence

/-! ### Permanence from natural-number and integer points -/

section NatAndIntPermanence

variable {σ : Type*}

/-- Over any integral domain `R` of characteristic zero, two multivariate polynomials agreeing on
all natural-number tuples `fun i ↦ (k i : R)` are equal. -/
theorem eq_of_eval_natCast_eq_of_charZero {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {P Q : MvPolynomial σ R}
    (h : ∀ k : σ → ℕ, eval (fun i ↦ (k i : R)) P = eval (fun i ↦ (k i : R)) Q) : P = Q := by
  refine funext_set (fun _ ↦ Set.range (Nat.cast : ℕ → R))
    (fun _ ↦ Set.infinite_range_of_injective Nat.cast_injective) fun x hx ↦ ?_
  have hx' : ∀ i : σ, ∃ n : ℕ, (n : R) = x i := fun i ↦ hx i (Set.mem_univ i)
  choose k hk using hx'
  have hfun : (fun i ↦ (k i : R)) = x := _root_.funext hk
  rw [← hfun]
  exact h k

/-- Over any integral domain `R` of characteristic zero, a multivariate polynomial vanishing on all
natural-number tuples `fun i ↦ (k i : R)` is the zero polynomial. -/
theorem eq_zero_of_eval_natCast_eq_zero_of_charZero {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {P : MvPolynomial σ R}
    (h : ∀ k : σ → ℕ, eval (fun i ↦ (k i : R)) P = 0) : P = 0 :=
  eq_of_eval_natCast_eq_of_charZero fun k ↦ by simpa using h k

/-- **Principle of permanence of polynomial identities (`ℤ` points):** if `P, Q : MvPolynomial σ ℤ`
agree on all tuples `k : σ → ℕ` of nonnegative integers, then `P = Q`. -/
theorem eq_of_eval_natCast_eq {P Q : MvPolynomial σ ℤ}
    (h : ∀ k : σ → ℕ, eval (fun i ↦ (k i : ℤ)) P = eval (fun i ↦ (k i : ℤ)) Q) : P = Q :=
  eq_of_eval_natCast_eq_of_charZero h

/-- If `P : MvPolynomial σ ℤ` vanishes on all tuples `k : σ → ℕ` of nonnegative integers, then
`P = 0`. -/
theorem eq_zero_of_eval_natCast_eq_zero {P : MvPolynomial σ ℤ}
    (h : ∀ k : σ → ℕ, eval (fun i ↦ (k i : ℤ)) P = 0) : P = 0 :=
  eq_zero_of_eval_natCast_eq_zero_of_charZero h

/-- Over any integral domain `R` of characteristic zero, two multivariate polynomials agreeing on
all strictly positive natural-number tuples `fun i ↦ (k i : R)` are equal. -/
theorem eq_of_eval_pos_natCast_eq_of_charZero {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {P Q : MvPolynomial σ R}
    (h : ∀ k : σ → ℕ, (∀ i, 0 < k i) →
      eval (fun i ↦ (k i : R)) P = eval (fun i ↦ (k i : R)) Q) : P = Q := by
  refine funext_set (fun _ ↦ {z : R | ∃ n : ℕ, 0 < n ∧ (n : R) = z}) (fun _ ↦ ?_)
    fun x hx ↦ ?_
  · refine Set.infinite_of_injective_forall_mem
      ((Nat.cast_injective (R := R)).comp Nat.succ_injective) fun n ↦ ?_
    exact ⟨n + 1, Nat.succ_pos n, rfl⟩
  · have hx' : ∀ i : σ, ∃ n : ℕ, 0 < n ∧ (n : R) = x i := fun i ↦ hx i (Set.mem_univ i)
    choose k hk_pos hk_eq using hx'
    have hfun : (fun i ↦ (k i : R)) = x := _root_.funext hk_eq
    rw [← hfun]
    exact h k hk_pos

/-- If `P, Q : MvPolynomial σ ℤ` agree on all strictly positive integer tuples `k : σ → ℕ`
with `∀ i, 0 < k i`, then `P = Q`. -/
theorem eq_of_eval_pos_natCast_eq {P Q : MvPolynomial σ ℤ}
    (h : ∀ k : σ → ℕ, (∀ i, 0 < k i) →
      eval (fun i ↦ (k i : ℤ)) P = eval (fun i ↦ (k i : ℤ)) Q) : P = Q :=
  eq_of_eval_pos_natCast_eq_of_charZero h

/-- If `P, Q : MvPolynomial σ ℤ` agree on all nonnegative integer tuples `k : σ → ℕ`, then their
images under `Int.castRingHom K` coincide in `MvPolynomial σ K` for every commutative ring `K`. -/
theorem map_intCast_eq_of_eval_natCast_eq {K : Type*} [CommRing K] {P Q : MvPolynomial σ ℤ}
    (h : ∀ k : σ → ℕ, eval (fun i ↦ (k i : ℤ)) P = eval (fun i ↦ (k i : ℤ)) Q) :
    map (Int.castRingHom K) P = map (Int.castRingHom K) Q := by
  rw [eq_of_eval_natCast_eq h]

/-- If `P, Q : MvPolynomial σ ℤ` agree on all nonnegative integer tuples `k : σ → ℕ`, then
`eval₂ (Int.castRingHom K) x P = eval₂ (Int.castRingHom K) x Q` for every commutative ring `K`
and every `x : σ → K`. -/
theorem eval₂_intCast_eq_of_eval_natCast_eq {K : Type*} [CommRing K] {P Q : MvPolynomial σ ℤ}
    (h : ∀ k : σ → ℕ, eval (fun i ↦ (k i : ℤ)) P = eval (fun i ↦ (k i : ℤ)) Q) (x : σ → K) :
    eval₂ (Int.castRingHom K) x P = eval₂ (Int.castRingHom K) x Q := by
  rw [eq_of_eval_natCast_eq h]

/-- If `P, Q : MvPolynomial σ ℤ` agree on all nonnegative integer tuples `k : σ → ℕ`, then
`aeval x P = aeval x Q` for every commutative ring `K` and every `x : σ → K`. -/
theorem aeval_eq_of_eval_natCast_eq {K : Type*} [CommRing K] {P Q : MvPolynomial σ ℤ}
    (h : ∀ k : σ → ℕ, eval (fun i ↦ (k i : ℤ)) P = eval (fun i ↦ (k i : ℤ)) Q) (x : σ → K) :
    aeval x P = aeval x Q := by
  rw [eq_of_eval_natCast_eq h]

/-- If `P : MvPolynomial σ ℤ` vanishes on all nonnegative integer tuples `k : σ → ℕ`, then
`aeval x P = 0` for every commutative ring `K` and every `x : σ → K`. -/
theorem aeval_eq_zero_of_eval_natCast_eq_zero {K : Type*} [CommRing K] {P : MvPolynomial σ ℤ}
    (h : ∀ k : σ → ℕ, eval (fun i ↦ (k i : ℤ)) P = 0) (x : σ → K) : aeval x P = 0 := by
  rw [eq_zero_of_eval_natCast_eq_zero h, map_zero]

/-- If `P, Q : MvPolynomial σ ℤ` agree on all positive integer tuples `k : σ → ℕ`, then
`aeval x P = aeval x Q` for every commutative ring `K` and every `x : σ → K`. -/
theorem aeval_eq_of_eval_pos_natCast_eq {K : Type*} [CommRing K] {P Q : MvPolynomial σ ℤ}
    (h : ∀ k : σ → ℕ, (∀ i, 0 < k i) →
      eval (fun i ↦ (k i : ℤ)) P = eval (fun i ↦ (k i : ℤ)) Q) (x : σ → K) :
    aeval x P = aeval x Q := by
  rw [eq_of_eval_pos_natCast_eq h]

end NatAndIntPermanence

end MvPolynomial
