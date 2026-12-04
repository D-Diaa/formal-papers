/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Polynomial.PostcriticallyFinite
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Dynatomic Polynomials, Möbius Inversion, and Formal Periodic Points

This module develops formal periodic polynomials $P^{[d]}(X) - X$, dynatomic rational functions
$\Phi_{n, P}^*(X) = \prod_{d \mid n} (P^{[d]}(X) - X)^{\mu(n/d)}$
(`PaperLib.Polynomial.dynatomicRatFunc`), dynatomic polynomial lifts $\Phi_{n, P}(X)$
(`PaperLib.Polynomial.dynatomic`), explicit evaluations on the quadratic family $X^2 + c$, the
Morton–Silverman theorem on polynomiality, degree, base change, minimal-period roots, and integral
descent for monic $\mathbb{Z}[X]$ polynomials in characteristic zero, and explicit quadratic
normal-form conjugation in characteristic $\ne 2$ together with hyperbolic and parabolic
dynatomic root benchmarks. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Polynomial.dynatomicRatFunc`: the $n$-th dynatomic rational function
  $\Phi_{n, P}^* \in \mathrm{RatFunc}(R)$.
* `PaperLib.Polynomial.dynatomic`: the $n$-th dynatomic polynomial lift $\Phi_{n, P} \in R[X]$.

## Main results

* `PaperLib.Polynomial.natDegree_polyIterate_sub_X`,
  `PaperLib.Polynomial.polyIterate_sub_X_ne_zero`, `PaperLib.Polynomial.monic_polyIterate_sub_X`,
  `PaperLib.Polynomial.isRoot_polyIterate_sub_X`: degree, nonvanishing, monicity, and
  periodic-point root characterization of $P^{[d]}(X) - X$.
* `PaperLib.Polynomial.dynatomicRatFunc_prime_pow`,
  `PaperLib.Polynomial.dynatomicRatFunc_ne_zero`,
  `PaperLib.Polynomial.prod_dynatomicRatFunc_eq`: prime-power formula, nonvanishing, and
  multiplicative Möbius inversion for $\Phi_{n, P}^*$.
* `PaperLib.Polynomial.eq_dynatomic_of_algebraMap_eq`,
  `PaperLib.Polynomial.dynatomic_one_X_sq_add_C`, `PaperLib.Polynomial.dynatomic_two_X_sq_add_C`,
  `PaperLib.Polynomial.dynatomic_three_X_sq_add_C`: uniqueness of polynomial lifts and explicit
  quadratic formulas for $n = 1, 2, 3$ over any integral domain.
* `PaperLib.Polynomial.nonneg_sum_moebius_rootMultiplicity_polyIterate_sub_X`,
  `PaperLib.Polynomial.one_le_sum_moebius_rootMultiplicity_of_minimalPeriod`,
  `PaperLib.Polynomial.exists_algebraMap_eq_dynatomicRatFunc`,
  `PaperLib.Polynomial.algebraMap_dynatomic_eq`,
  `PaperLib.Polynomial.prod_dynatomic_eq_polyIterate_sub_X`,
  `PaperLib.Polynomial.dynatomic_dvd_polyIterate_sub_X`, `PaperLib.Polynomial.monic_dynatomic`,
  `PaperLib.Polynomial.natDegree_dynatomic_eq_sum_moebius`, `PaperLib.Polynomial.map_dynatomic`,
  `PaperLib.Polynomial.isRoot_dynatomic_of_minimalPeriod`: the Morton–Silverman theorem in
  characteristic zero.
* `PaperLib.Polynomial.algebraMap_dynatomic_int_eq`, `PaperLib.Polynomial.monic_dynatomic_int`,
  `PaperLib.Polynomial.prod_dynatomic_int_eq_polyIterate_sub_X`,
  `PaperLib.Polynomial.map_int_rat_dynatomic`: integral descent for monic polynomials in
  $\mathbb{Z}[X]$.
* `PaperLib.Polynomial.comp_quadratic_normal_form_eq_X_sq_add_C`,
  `PaperLib.Polynomial.isLinearConjugacy_quadratic_X_sq_add_C`,
  `PaperLib.Polynomial.not_isRoot_dynatomic_two_X_sq_sub_two`,
  `PaperLib.Polynomial.isRoot_dynatomic_two_X_sq_sub_three_quarters`: quadratic normal-form
  conjugation for $2 \ne 0$ and dynatomic root benchmarks.

## References

* P. Morton and J. H. Silverman, *Periodic points, multiplicities, and dynamical units*,
  Int. Math. Res. Notices **1994**, no. 2, 97–110.
* J. H. Silverman, *The Arithmetic of Dynamical Systems*, Graduate Texts in Mathematics **241**,
  Springer, New York, 2007, Section 4.1, Theorem 4.5.

## Tags

dynatomic polynomial, periodic point, Mobius inversion, arithmetic dynamics
-/

public section

open scoped ArithmeticFunction.Moebius

namespace PaperLib.Polynomial

open _root_.Polynomial

section FormalPeriodicAndDynatomicRatFunc

section CommRing

variable {R : Type*} [CommRing R]

/-- Over a commutative ring $R$, an element $\alpha \in R$ is a root of $P^{[d]}(X) - X$ if and
only if $\alpha$ is fixed by the $d$-th functional iterate $(x \mapsto P(x))^{[d]}$. -/
@[grind =]
theorem isRoot_polyIterate_sub_X (P : R[X]) (d : ℕ) (α : R) :
    (P.polyIterate d - X).IsRoot α ↔ (P.eval^[d]) α = α := by
  rw [IsRoot.def, eval_sub, eval_polyIterate, eval_X, sub_eq_zero]

private lemma map_polyIterate_aux {S : Type*} [CommSemiring S] (φ : R →+* S) (P : R[X]) (n : ℕ) :
    (P.polyIterate n).map φ = (P.map φ).polyIterate n := by
  induction n with
  | zero => simp [polyIterate_zero]
  | succ n ih => rw [polyIterate_succ, polyIterate_succ, map_comp, ih]

end CommRing

section Domain

variable {R : Type*} [CommRing R] [IsDomain R]

private lemma monic_polyIterate_aux {P : R[X]} (hP : P.Monic) (hd : 1 ≤ P.natDegree) (n : ℕ) :
    (P.polyIterate n).Monic := by
  induction n with
  | zero => rw [polyIterate_zero]; exact monic_X
  | succ n ih =>
    rw [polyIterate_succ]
    exact hP.comp ih (by rw [natDegree_polyIterate]; exact Nat.ne_of_gt (Nat.one_le_pow n _ hd))

/-- Over an integral domain $R$, if $\mathrm{natDegree}(P) \ge 2$ and $d \ge 1$, then
$\mathrm{natDegree}(P^{[d]} - X) = (\mathrm{natDegree}\,P)^d$. -/
theorem natDegree_polyIterate_sub_X {P : R[X]} (hdeg : 2 ≤ P.natDegree) {d : ℕ} (hd : 1 ≤ d) :
    (P.polyIterate d - X).natDegree = P.natDegree ^ d := by
  have hge : 2 ≤ P.natDegree ^ d := hdeg.trans (Nat.le_self_pow (by omega) _)
  have hgt : (X : R[X]).natDegree < (P.polyIterate d).natDegree := by
    rw [natDegree_X, natDegree_polyIterate]; omega
  rw [natDegree_sub_eq_left_of_natDegree_lt hgt, natDegree_polyIterate]

/-- Over an integral domain $R$, if $\mathrm{natDegree}(P) \ge 2$ and $d \ge 1$, then
$P^{[d]}(X) - X \ne 0$. -/
theorem polyIterate_sub_X_ne_zero {P : R[X]} (hdeg : 2 ≤ P.natDegree) {d : ℕ} (hd : 1 ≤ d) :
    P.polyIterate d - X ≠ 0 := by
  intro h0
  have h := natDegree_polyIterate_sub_X hdeg hd
  have hge : 2 ≤ P.natDegree ^ d := hdeg.trans (Nat.le_self_pow (by omega) _)
  rw [h0, natDegree_zero] at h; omega

/-- Over an integral domain $R$, if $P \in R[X]$ is monic with $\mathrm{natDegree}(P) \ge 2$ and
$d \ge 1$, then $P^{[d]}(X) - X$ is monic. -/
theorem monic_polyIterate_sub_X {P : R[X]} (hP : P.Monic) (hdeg : 2 ≤ P.natDegree) {d : ℕ}
    (hd : 1 ≤ d) : (P.polyIterate d - X).Monic := by
  have hmon : (P.polyIterate d).Monic := monic_polyIterate_aux hP (by omega) d
  have hge : 2 ≤ P.natDegree ^ d := hdeg.trans (Nat.le_self_pow (by omega) _)
  refine hmon.sub_of_left ?_
  rw [degree_X, degree_eq_natDegree hmon.ne_zero, natDegree_polyIterate]
  exact_mod_cast (by omega : 1 < P.natDegree ^ d)

/-- The $n$-th dynatomic rational function $\Phi_{n, P}^*(X) \in \mathrm{RatFunc}(R)$ of a
polynomial $P \in R[X]$ over an integral domain $R$, defined by
$\Phi_{n, P}^*(X) := \prod_{d \mid n} \iota(P^{[d]}(X) - X)^{\mu(n / d)}$. -/
@[expose] noncomputable def dynatomicRatFunc (n : ℕ) (P : R[X]) : RatFunc R :=
  ∏ d ∈ n.divisors,
    algebraMap R[X] (RatFunc R) (P.polyIterate d - X) ^ (ArithmeticFunction.moebius (n / d))

/-- Definitional unfolding of `PaperLib.Polynomial.dynatomicRatFunc`. -/
theorem dynatomicRatFunc_def (n : ℕ) (P : R[X]) :
    dynatomicRatFunc n P =
      ∏ d ∈ n.divisors,
        algebraMap R[X] (RatFunc R) (P.polyIterate d - X) ^
          (ArithmeticFunction.moebius (n / d)) := rfl

/-- At $n = 0$, the empty divisor product gives $\Phi_{0, P}^* = 1$. -/
@[simp, grind =]
theorem dynatomicRatFunc_zero (P : R[X]) : dynatomicRatFunc 0 P = 1 := by
  simp [dynatomicRatFunc_def]

/-- At $n = 1$, $\Phi_{1, P}^* = \iota(P(X) - X)$. -/
@[simp, grind =]
theorem dynatomicRatFunc_one (P : R[X]) :
    dynatomicRatFunc 1 P = algebraMap R[X] (RatFunc R) (P - X) := by
  simp [dynatomicRatFunc_def]

/-- Prime-power formula for `PaperLib.Polynomial.dynatomicRatFunc`: for any prime $p$ and
$k \ge 1$, $\Phi_{p^k, P}^* = \iota(P^{[p^k]} - X) \cdot \iota(P^{[p^{k-1}]} - X)^{-1}$. -/
theorem dynatomicRatFunc_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (P : R[X]) :
    dynatomicRatFunc (p ^ k) P =
      algebraMap R[X] (RatFunc R) (P.polyIterate (p ^ k) - X) *
        (algebraMap R[X] (RatFunc R) (P.polyIterate (p ^ (k - 1)) - X))⁻¹ := by
  rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
  rw [dynatomicRatFunc_def, Nat.prod_divisors_prime_pow hp, Finset.prod_range_succ,
    Finset.prod_range_succ, Nat.div_self (pow_pos hp.pos _),
    ArithmeticFunction.moebius_apply_one, zpow_one, Nat.add_sub_cancel]
  have hdiv_pred : p ^ (m + 1) / p ^ m = p := by
    rw [pow_succ, Nat.mul_div_cancel_left _ (pow_pos hp.pos m)]
  rw [hdiv_pred, ArithmeticFunction.moebius_apply_prime hp, zpow_neg_one]
  have hrest :
      ∏ x ∈ Finset.range m,
        algebraMap R[X] (RatFunc R) (P.polyIterate (p ^ x) - X) ^
          ArithmeticFunction.moebius (p ^ (m + 1) / p ^ x) = 1 :=
    Finset.prod_eq_one fun x hx ↦ by
      rw [Finset.mem_range] at hx
      rw [Nat.pow_div (by omega) hp.pos, ArithmeticFunction.moebius_apply_prime_pow hp (by omega),
        ite_eq_right (by omega), zpow_zero]
  rw [hrest, one_mul, mul_comm]

/-- Over an integral domain $R$, if $\mathrm{natDegree}(P) \ge 2$, then $\Phi_{n, P}^* \ne 0$ in
$\mathrm{RatFunc}(R)$ for every $n \in \mathbb{N}$. -/
theorem dynatomicRatFunc_ne_zero {P : R[X]} (hdeg : 2 ≤ P.natDegree) (n : ℕ) :
    dynatomicRatFunc n P ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hd ↦
    zpow_ne_zero _ (RatFunc.algebraMap_ne_zero
      (polyIterate_sub_X_ne_zero hdeg (Nat.pos_of_mem_divisors hd)))

/-- Multiplicative Möbius inversion for `PaperLib.Polynomial.dynatomicRatFunc`: if
$\mathrm{natDegree}(P) \ge 2$ and $n \ge 1$, then
$\prod_{d \mid n} \Phi_{d, P}^* = \iota(P^{[n]}(X) - X)$. -/
theorem prod_dynatomicRatFunc_eq {P : R[X]} (hdeg : 2 ≤ P.natDegree) {n : ℕ} (hn : 1 ≤ n) :
    ∏ d ∈ n.divisors, dynatomicRatFunc d P =
      algebraMap R[X] (RatFunc R) (P.polyIterate n - X) := by
  let g : ℕ → RatFunc R := fun m ↦ algebraMap R[X] (RatFunc R) (P.polyIterate m - X)
  have hf_ne : ∀ m > 0, dynatomicRatFunc m P ≠ 0 := fun m _ ↦ dynatomicRatFunc_ne_zero hdeg m
  have hg_ne : ∀ m > 0, g m ≠ 0 := fun m hm ↦
    RatFunc.algebraMap_ne_zero (polyIterate_sub_X_ne_zero hdeg hm)
  refine (ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_of_ne_zero hf_ne hg_ne).mpr
    (fun m _ ↦ ?_) n hn
  rw [Nat.prod_divisorsAntidiagonal' fun x y ↦ g y ^ ArithmeticFunction.moebius x]; rfl

/-- The $n$-th dynatomic polynomial $\Phi_{n, P} \in R[X]$ of $P \in R[X]$ over an integral domain
$R$, defined as the unique polynomial $Q \in R[X]$ lifting `dynatomicRatFunc n P` along
`algebraMap R[X] (RatFunc R)` when such a lift exists, and $0$ otherwise. -/
@[expose] noncomputable def dynatomic (n : ℕ) (P : R[X]) : R[X] :=
  let _ := Classical.propDecidable
  if h : ∃ Q : R[X], algebraMap R[X] (RatFunc R) Q = dynatomicRatFunc n P then h.choose else 0

/-- Definitional unfolding of `PaperLib.Polynomial.dynatomic`. -/
theorem dynatomic_def (n : ℕ) (P : R[X]) :
    dynatomic n P =
      let _ := Classical.propDecidable
      if h : ∃ Q : R[X], algebraMap R[X] (RatFunc R) Q = dynatomicRatFunc n P
      then h.choose else 0 := rfl

/-- Uniqueness characterization of `PaperLib.Polynomial.dynatomic`: if $\iota(Q) = \Phi_{n, P}^*$
in $\mathrm{RatFunc}(R)$, then $\Phi_{n, P} = Q$. -/
theorem eq_dynatomic_of_algebraMap_eq {n : ℕ} {P Q : R[X]}
    (hQ : algebraMap R[X] (RatFunc R) Q = dynatomicRatFunc n P) :
    dynatomic n P = Q := by
  have hex : ∃ Q' : R[X], algebraMap R[X] (RatFunc R) Q' = dynatomicRatFunc n P := ⟨Q, hQ⟩
  rw [dynatomic_def, dite_eq_left hex]
  exact RatFunc.algebraMap_injective R (hex.choose_spec.trans hQ.symm)

/-- At $n = 0$, $\Phi_{0, P} = 1$. -/
@[simp, grind =]
theorem dynatomic_zero (P : R[X]) : dynatomic 0 P = 1 :=
  eq_dynatomic_of_algebraMap_eq (by simp)

/-- At $n = 1$, $\Phi_{1, P} = P - X$. -/
@[simp, grind =]
theorem dynatomic_one (P : R[X]) : dynatomic 1 P = P - X :=
  eq_dynatomic_of_algebraMap_eq (by simp)

private lemma algebraMap_X_sq_add_C_sub_X_ne_zero (c : R) :
    algebraMap R[X] (RatFunc R) (X ^ 2 + C c - X) ≠ 0 :=
  RatFunc.algebraMap_ne_zero <| by
    simpa only [polyIterate_one] using
      polyIterate_sub_X_ne_zero (natDegree_X_pow_add_C (n := 2) (r := c)).ge (d := 1) le_rfl

/-- Explicit first dynatomic polynomial for $X^2 + C(c)$ over any integral domain $R$:
$\Phi_{1, X^2 + c}(X) = X^2 - X + c$. -/
theorem dynatomic_one_X_sq_add_C (c : R) :
    dynatomic 1 (X ^ 2 + C c) = X ^ 2 - X + C c := by rw [dynatomic_one]; ring

/-- Explicit second dynatomic polynomial for $X^2 + C(c)$ over any integral domain $R$:
$\Phi_{2, X^2 + c}(X) = X^2 + X + C(c + 1)$. -/
theorem dynatomic_two_X_sq_add_C (c : R) :
    dynatomic 2 (X ^ 2 + C c) = X ^ 2 + X + C (c + 1) := by
  apply eq_dynatomic_of_algebraMap_eq
  rw [show (2 : ℕ) = 2 ^ 1 from rfl, dynatomicRatFunc_prime_pow Nat.prime_two le_rfl]
  simp only [Nat.sub_self, pow_zero, pow_one, polyIterate_one, polyIterate_two]
  rw [eq_mul_inv_iff_mul_eq₀ (algebraMap_X_sq_add_C_sub_X_ne_zero c), ← map_mul]
  congr 1
  simp only [add_comp, pow_comp, X_comp, C_comp, map_add, map_one]; ring

/-- Explicit third dynatomic polynomial for $X^2 + C(c)$ over any integral domain $R$:
$\Phi_{3, X^2 + c}(X) = X^6 + X^5 + (3c + 1)X^4 + (2c + 1)X^3 + (3c^2 + 3c + 1)X^2 +
(c^2 + 2c + 1)X + (c^3 + 2c^2 + c + 1)$. -/
theorem dynatomic_three_X_sq_add_C (c : R) :
    dynatomic 3 (X ^ 2 + C c) =
      X ^ 6 + X ^ 5 + C (3 * c + 1) * X ^ 4 + C (2 * c + 1) * X ^ 3 +
        C (3 * c ^ 2 + 3 * c + 1) * X ^ 2 + C (c ^ 2 + 2 * c + 1) * X +
        C (c ^ 3 + 2 * c ^ 2 + c + 1) := by
  apply eq_dynatomic_of_algebraMap_eq
  rw [show (3 : ℕ) = 3 ^ 1 from rfl, dynatomicRatFunc_prime_pow Nat.prime_three le_rfl]
  simp only [Nat.sub_self, pow_zero, pow_one, polyIterate_one, polyIterate_three, polyIterate_two]
  rw [eq_mul_inv_iff_mul_eq₀ (algebraMap_X_sq_add_C_sub_X_ne_zero c), ← map_mul]
  congr 1
  simp only [add_comp, pow_comp, X_comp, C_comp, map_add, map_mul, map_pow, map_one, map_ofNat]
  ring

end Domain

end FormalPeriodicAndDynatomicRatFunc

section MortonSilvermanCharZero

section LocalFixedPointMultiplicity

variable {L : Type*} [Field L]

/-- Over a field $L$, if $Q \in L[X]$ satisfies $Q(0) = 0$, then for every $k \ge 1$,
$X^2 \mid Q^{[k]}(X) - C((Q_1)^k) X$, where $Q_1 = [X^1] Q$. -/
theorem X_sq_dvd_polyIterate_sub_C_pow_mul_X {Q : L[X]} (hQ0 : Q.eval 0 = 0) {k : ℕ}
    (hk : 1 ≤ k) :
    X ^ 2 ∣ Q.polyIterate k - C (Q.coeff 1 ^ k) * X := by
  obtain ⟨A, hA⟩ : X ^ 2 ∣ Q - C (Q.coeff 1) * X := by
    rw [X_pow_dvd_iff]; intro d hd; interval_cases d <;> simp [coeff_zero_eq_eval_zero, hQ0]
  have hQ_eq : Q = C (Q.coeff 1) * X + X ^ 2 * A := by linear_combination hA
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction m with
  | zero => simpa only [zero_add, polyIterate_one, pow_one] using ⟨A, hA⟩
  | succ m ih =>
    obtain ⟨B, hB⟩ := ih
    have hQm_eq : Q.polyIterate (m + 1) = C (Q.coeff 1 ^ (m + 1)) * X + X ^ 2 * B := by
      linear_combination hB
    obtain ⟨W, hW⟩ : X ∣ Q.polyIterate (m + 1) := by
      rw [hQm_eq]
      exact dvd_add (dvd_mul_left X _) (dvd_mul_of_dvd_left (dvd_pow_self X (by decide)) B)
    have hstep : Q.polyIterate (m + 1 + 1) =
        C (Q.coeff 1) * Q.polyIterate (m + 1) +
          Q.polyIterate (m + 1) ^ 2 * A.comp (Q.polyIterate (m + 1)) :=
      (polyIterate_succ Q (m + 1)).trans <|
        (congr_arg (fun T : L[X] ↦ T.comp (Q.polyIterate (m + 1))) hQ_eq).trans <| by
          simp only [add_comp, mul_comp, pow_comp, C_comp, X_comp]
    rw [hstep]
    refine ⟨C (Q.coeff 1) * B + W ^ 2 * A.comp (Q.polyIterate (m + 1)), ?_⟩
    have hsq : Q.polyIterate (m + 1) ^ 2 = (X * W) ^ 2 := by rw [hW]
    calc C (Q.coeff 1) * Q.polyIterate (m + 1) +
            Q.polyIterate (m + 1) ^ 2 * A.comp (Q.polyIterate (m + 1)) -
          C (Q.coeff 1 ^ (m + 1 + 1)) * X
        = (C (Q.coeff 1) * Q.polyIterate (m + 1) - C (Q.coeff 1 ^ (m + 1) * Q.coeff 1) * X) +
            (X * W) ^ 2 * A.comp (Q.polyIterate (m + 1)) := by
          rw [hsq, pow_succ (Q.coeff 1) (m + 1)]; ring
      _ = (C (Q.coeff 1) * (C (Q.coeff 1 ^ (m + 1)) * X + X ^ 2 * B) -
            C (Q.coeff 1 ^ (m + 1) * Q.coeff 1) * X) +
            (X * W) ^ 2 * A.comp (Q.polyIterate (m + 1)) := by rw [hQm_eq]
      _ = X ^ 2 * (C (Q.coeff 1) * B + W ^ 2 * A.comp (Q.polyIterate (m + 1))) := by
          simp only [C_mul]; ring

/-- Over a field $L$, if $Q \in L[X]$ satisfies $\mathrm{natDegree}(Q) \ge 2$, $Q(0) = 0$, $k \ge
1$, and $(Q_1)^k \ne 1$, then $\mathrm{mult}_0(Q^{[k]}(X) - X) = 1$. -/
theorem rootMultiplicity_zero_polyIterate_sub_X_eq_one {Q : L[X]} (hdeg : 2 ≤ Q.natDegree)
    (hQ0 : Q.eval 0 = 0) {k : ℕ} (hk : 1 ≤ k) (hμ : Q.coeff 1 ^ k ≠ 1) :
    (Q.polyIterate k - X).rootMultiplicity 0 = 1 := by
  have hne : Q.polyIterate k - X ≠ 0 := polyIterate_sub_X_ne_zero hdeg hk
  obtain ⟨B, hB⟩ := X_sq_dvd_polyIterate_sub_C_pow_mul_X hQ0 hk
  have hQk : Q.polyIterate k - X = C (Q.coeff 1 ^ k - 1) * X + X ^ 2 * B := by
    have h1 : Q.polyIterate k = C (Q.coeff 1 ^ k) * X + X ^ 2 * B := by linear_combination hB
    rw [h1, C_sub, C_1]; ring
  apply le_antisymm
  · rw [rootMultiplicity_le_iff hne, C_0, sub_zero, show 1 + 1 = 2 by rfl, X_pow_dvd_iff]
    intro hall
    have h0 := hall 1 (by decide)
    have hc1 : (Q.polyIterate k - X).coeff 1 = Q.coeff 1 ^ k - 1 := by
      rw [hQk, coeff_add, coeff_C_mul, coeff_X_one, mul_one, coeff_X_pow_mul']; simp
    exact hμ (sub_eq_zero.mp (hc1.symm.trans h0))
  · rw [le_rootMultiplicity_iff hne, C_0, sub_zero, pow_one, X_dvd_iff, hQk]; simp

/-- Over a field $L$, if $s \ge 2$ and $R_0 = X + X^s U \in L[X]$, then for every $j \ge 1$,
$X^{s + 1} \mid R_0^{[j]}(X) - (X + C(j \cdot U(0)) X^s)$. -/
theorem X_pow_succ_dvd_polyIterate_sub_linear_part {R₀ U : L[X]} {s : ℕ} (hs : 2 ≤ s)
    (hR₀ : R₀ = X + X ^ s * U) {j : ℕ} (hj : 1 ≤ j) :
    X ^ (s + 1) ∣ R₀.polyIterate j - (X + C ((j : L) * U.eval 0) * X ^ s) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj; clear hj
  induction m with
  | zero =>
    rw [zero_add, polyIterate_one, Nat.cast_one, one_mul, hR₀]
    obtain ⟨V, hV⟩ : X ∣ U - C (U.eval 0) := by
      rw [X_dvd_iff, coeff_sub, coeff_zero_eq_eval_zero, coeff_C_zero, sub_self]
    exact ⟨V, by calc X + X ^ s * U - (X + C (U.eval 0) * X ^ s)
        = X ^ s * (U - C (U.eval 0)) := by ring
      _ = X ^ (s + 1) * V := by rw [hV, pow_succ]; ring⟩
  | succ m ih =>
    obtain ⟨V, hV⟩ := ih
    set J := m + 1
    have hRJ : R₀.polyIterate J = X + C ((J : L) * U.eval 0) * X ^ s + X ^ (s + 1) * V := by
      linear_combination hV
    let W : L[X] := C ((J : L) * U.eval 0) * X ^ (s - 2) + X ^ (s - 1) * V
    have hRJ_fac : R₀.polyIterate J = X * (1 + X * W) := by
      have hW_mul : X * (1 + X * W) =
          X + C ((J : L) * U.eval 0) * (X ^ (s - 2) * X ^ 2) + (X ^ (s - 1) * X ^ 2) * V := by
        dsimp only [W]; ring
      rw [← pow_add, Nat.sub_add_cancel hs, ← pow_add, show s - 1 + 2 = s + 1 by omega] at hW_mul
      exact hRJ.trans hW_mul.symm
    obtain ⟨Z, hZ⟩ : X ∣ (1 + X * W) ^ s - 1 := by
      refine ⟨W * ∑ i ∈ Finset.range s, (1 + X * W) ^ i, ?_⟩
      exact (geom_sum_mul (1 + X * W) s).symm.trans (by ring)
    obtain ⟨T, hT⟩ : X ∣ U.comp (R₀.polyIterate J) - C (U.eval 0) := by
      rw [X_dvd_iff, coeff_sub, coeff_zero_eq_eval_zero, eval_comp, hRJ_fac]; simp
    have hpow_eq : (1 + X * W) ^ s = 1 + X * Z := by linear_combination hZ
    have hU_eq : U.comp (R₀.polyIterate J) = C (U.eval 0) + X * T := by linear_combination hT
    have hstep : R₀.polyIterate (m + 1 + 1) =
        R₀.polyIterate J + (R₀.polyIterate J) ^ s * U.comp (R₀.polyIterate J) :=
      (polyIterate_succ R₀ J).trans <|
        (congr_arg (fun P₀ : L[X] ↦ P₀.comp (R₀.polyIterate J)) hR₀).trans <| by
          simp only [add_comp, mul_comp, pow_comp, X_comp]
    rw [hstep]
    refine ⟨V + Z * C (U.eval 0) + T + X * Z * T, ?_⟩
    have hRJs : (R₀.polyIterate J) ^ s = X ^ s * (1 + X * Z) := by rw [hRJ_fac, mul_pow, hpow_eq]
    have hJcast : ((m + 1 + 1 : ℕ) : L) = (J : L) + 1 := by dsimp only [J]; push_cast; ring
    rw [hRJs, hU_eq, hRJ, hJcast, add_one_mul, C_add, pow_succ]; ring

/-- Over a field $L$ of characteristic zero, if $R_0 \in L[X]$ satisfies $\mathrm{natDegree}(R_0)
\ge 2$ and $s := \mathrm{mult}_0(R_0 - X) \ge 2$, then for every $j \ge 1$,
$\mathrm{mult}_0(R_0^{[j]}(X) - X) = s$. -/
theorem rootMultiplicity_zero_polyIterate_sub_X_eq_of_charZero [CharZero L] {R₀ : L[X]}
    (hdeg : 2 ≤ R₀.natDegree) (hs : 2 ≤ (R₀ - X).rootMultiplicity 0) {j : ℕ} (hj : 1 ≤ j) :
    (R₀.polyIterate j - X).rootMultiplicity 0 = (R₀ - X).rootMultiplicity 0 := by
  set s := (R₀ - X).rootMultiplicity 0
  have hR₀_ne : R₀ - X ≠ 0 := by
    simpa only [polyIterate_one] using polyIterate_sub_X_ne_zero hdeg (d := 1) le_rfl
  obtain ⟨U, hU_eq, hU_ndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (R₀ - X) hR₀_ne 0
  rw [C_0, sub_zero] at hU_eq hU_ndvd
  have hU0 : U.eval 0 ≠ 0 := by rwa [X_dvd_iff, coeff_zero_eq_eval_zero] at hU_ndvd
  have hR₀_form : R₀ = X + X ^ s * U := by linear_combination hU_eq
  obtain ⟨V, hV⟩ := X_pow_succ_dvd_polyIterate_sub_linear_part hs hR₀_form hj
  have hRj_sub : R₀.polyIterate j - X = X ^ s * (C ((j : L) * U.eval 0) + X * V) := by
    have h1 : R₀.polyIterate j = X + C ((j : L) * U.eval 0) * X ^ s + X ^ (s + 1) * V := by
      linear_combination hV
    rw [h1, pow_succ]; ring
  have hRj_ne : R₀.polyIterate j - X ≠ 0 := polyIterate_sub_X_ne_zero hdeg hj
  have hj_ne : (j : L) * U.eval 0 ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hU0
  refine le_antisymm ?_ ((le_rootMultiplicity_iff hRj_ne).mpr
    (by rw [C_0, sub_zero, hRj_sub]; exact dvd_mul_right _ _))
  rw [rootMultiplicity_le_iff hRj_ne, C_0, sub_zero]
  intro hdvd
  rw [hRj_sub, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero s X_ne_zero), X_dvd_iff] at hdvd
  simp only [coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero] at hdvd
  exact hj_ne hdvd

end LocalFixedPointMultiplicity

section MoebiusDivisorSums

private lemma divisors_filter_mul_dvd {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) :
    (m * q).divisors.filter (m ∣ ·) = q.divisors.image (m * ·) := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image, ne_eq, mul_eq_zero]
  constructor
  · rintro ⟨⟨hd_dvd, _⟩, k, rfl⟩
    exact ⟨k, ⟨(mul_dvd_mul_iff_left (by omega : m ≠ 0)).mp hd_dvd, by omega⟩, rfl⟩
  · rintro ⟨k, ⟨hk_dvd, _⟩, rfl⟩
    exact ⟨⟨mul_dvd_mul_left m hk_dvd, by omega⟩, dvd_mul_right m k⟩

private lemma sum_divisors_moebius_div (q : ℕ) :
    ∑ k ∈ q.divisors, ArithmeticFunction.moebius (q / k) = if q = 1 then 1 else 0 := by
  rw [← Nat.sum_divisorsAntidiagonal' fun x _ ↦ ArithmeticFunction.moebius x,
    Nat.sum_divisorsAntidiagonal fun x _ ↦ ArithmeticFunction.moebius x]
  have hmul := congr_arg (fun F : ArithmeticFunction ℤ ↦ F q)
    ArithmeticFunction.moebius_mul_coe_zeta
  rcases eq_or_ne q 0 with rfl | _
  · simp
  · simpa only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] using hmul

private lemma sum_divisors_moebius_filter_dvd {q ℓ : ℕ} (hq : 1 ≤ q) (hℓ : 1 ≤ ℓ) :
    (∑ k ∈ q.divisors with ℓ ∣ k, ArithmeticFunction.moebius (q / k)) =
      if q = ℓ then 1 else 0 := by
  by_cases hℓq : ℓ ∣ q
  · rcases hℓq with ⟨m, rfl⟩
    have hm : 1 ≤ m := by rcases eq_or_ne m 0 with rfl | _ <;> [simp at hq; omega]
    rw [divisors_filter_mul_dvd hℓ hm,
      Finset.sum_image (fun a _ b _ hab ↦ mul_left_cancel₀ (by omega : ℓ ≠ 0) hab),
      show ∑ x ∈ m.divisors, ArithmeticFunction.moebius (ℓ * m / (ℓ * x)) =
        ∑ x ∈ m.divisors, ArithmeticFunction.moebius (m / x) from
          Finset.sum_congr rfl fun x _ ↦ by rw [Nat.mul_div_mul_left _ _ (by omega : 0 < ℓ)],
      sum_divisors_moebius_div m]
    have heq : ℓ * m = ℓ ↔ m = 1 :=
      ⟨fun h ↦ mul_left_cancel₀ (by omega : ℓ ≠ 0) (h.trans (mul_one ℓ).symm),
        fun h ↦ h ▸ mul_one ℓ⟩
    simp [heq]
  · rw [Finset.filter_eq_empty_iff.mpr fun k hk hℓk ↦
      hℓq (hℓk.trans (Nat.dvd_of_mem_divisors hk))]
    simp [show q ≠ ℓ from fun h ↦ hℓq (h ▸ dvd_rfl)]

private lemma moebius_sum_fixed_zero_nonneg_and_pos {L : Type*} [Field L] [CharZero L] {Q : L[X]}
    (hdeg : 2 ≤ Q.natDegree) (hQ0 : Q.eval 0 = 0) {q : ℕ} (hq : 1 ≤ q) :
    (0 ≤ ∑ k ∈ q.divisors,
      ArithmeticFunction.moebius (q / k) * ((Q.polyIterate k - X).rootMultiplicity 0 : ℤ)) ∧
    (q = 1 → 1 ≤ ∑ k ∈ q.divisors,
      ArithmeticFunction.moebius (q / k) * ((Q.polyIterate k - X).rootMultiplicity 0 : ℤ)) := by
  let μ₀ := Q.coeff 1
  by_cases hfin : ∃ k : ℕ, 1 ≤ k ∧ μ₀ ^ k = 1
  · -- Step 1: Multiplier `μ₀` has finite order `ℓ ≥ 1`; compute multiplicity `s ≥ 2`.
    have hℓ : 1 ≤ orderOf μ₀ := by
      rcases hfin with ⟨k, hk, hpow⟩
      exact orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, hpow⟩)
    set ℓ := orderOf μ₀
    let R₀ := Q.polyIterate ℓ
    have hR₀_deg : 2 ≤ R₀.natDegree := by
      rw [natDegree_polyIterate]; exact hdeg.trans (Nat.le_self_pow (by omega) _)
    have hR₀_ne : R₀ - X ≠ 0 := by
      simpa only [polyIterate_one] using polyIterate_sub_X_ne_zero hR₀_deg (d := 1) le_rfl
    set s := (R₀ - X).rootMultiplicity 0
    have hs_ge_two : 2 ≤ s := by
      rw [le_rootMultiplicity_iff hR₀_ne, C_0, sub_zero]
      have hdvd := X_sq_dvd_polyIterate_sub_C_pow_mul_X hQ0 hℓ
      change X ^ 2 ∣ R₀ - C (μ₀ ^ ℓ) * X at hdvd
      rwa [pow_orderOf_eq_one, map_one, one_mul] at hdvd
    -- Step 2: Evaluate `rootMultiplicity 0 (Q^[k] - X)` as `1 + (s - 1) [ℓ ∣ k]`.
    have hmult : ∀ k ∈ q.divisors,
        ((Q.polyIterate k - X).rootMultiplicity 0 : ℤ) =
          1 + ((s : ℤ) - 1) * (if ℓ ∣ k then 1 else 0) := by
      intro k hk
      have hk_pos : 1 ≤ k := Nat.pos_of_mem_divisors hk
      by_cases hdiv : ℓ ∣ k
      · rcases hdiv with ⟨j, rfl⟩
        have hj_pos : 1 ≤ j := by rcases eq_or_ne j 0 with rfl | _ <;> [simp at hk_pos; omega]
        rw [ite_eq_left (dvd_mul_right ℓ j), polyIterate_mul Q ℓ j,
          rootMultiplicity_zero_polyIterate_sub_X_eq_of_charZero hR₀_deg hs_ge_two hj_pos]; ring
      · have hpow_ne : μ₀ ^ k ≠ 1 := fun h1 ↦ hdiv (orderOf_dvd_iff_pow_eq_one.mpr h1)
        rw [ite_eq_right hdiv,
          rootMultiplicity_zero_polyIterate_sub_X_eq_one hdeg hQ0 hk_pos hpow_ne]; ring
    -- Step 3: Collapse both Möbius divisor sums to `[q = 1] + (s - 1) [q = ℓ]`.
    have hsum_eq :
        ∑ k ∈ q.divisors,
          ArithmeticFunction.moebius (q / k) * ((Q.polyIterate k - X).rootMultiplicity 0 : ℤ) =
        (if q = 1 then 1 else 0) + ((s : ℤ) - 1) * (if q = ℓ then 1 else 0) := by
      calc ∑ k ∈ q.divisors,
            ArithmeticFunction.moebius (q / k) * ((Q.polyIterate k - X).rootMultiplicity 0 : ℤ)
          = ∑ k ∈ q.divisors,
              ArithmeticFunction.moebius (q / k) *
                (1 + ((s : ℤ) - 1) * (if ℓ ∣ k then 1 else 0)) :=
            Finset.sum_congr rfl fun k hk ↦ by rw [hmult k hk]
        _ = (∑ k ∈ q.divisors, ArithmeticFunction.moebius (q / k)) +
              ((s : ℤ) - 1) * ∑ k ∈ q.divisors,
                (if ℓ ∣ k then ArithmeticFunction.moebius (q / k) else 0) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
        _ = (if q = 1 then 1 else 0) + ((s : ℤ) - 1) * (if q = ℓ then 1 else 0) := by
            rw [sum_divisors_moebius_div q, ← Finset.sum_filter,
              sum_divisors_moebius_filter_dvd hq hℓ]
    rw [hsum_eq]
    refine ⟨by split_ifs <;> omega, fun hq1 ↦ ?_⟩
    subst hq1; simp only [↓reduceIte]; split_ifs <;> omega
  · -- Step 4: Non-root-of-unity multiplier gives multiplicity `1` for every `k ∣ q`.
    push Not at hfin
    have hsum_eq :
        ∑ k ∈ q.divisors,
          ArithmeticFunction.moebius (q / k) * ((Q.polyIterate k - X).rootMultiplicity 0 : ℤ) =
        if q = 1 then 1 else 0 := by
      calc ∑ k ∈ q.divisors,
            ArithmeticFunction.moebius (q / k) * ((Q.polyIterate k - X).rootMultiplicity 0 : ℤ)
          = ∑ k ∈ q.divisors, ArithmeticFunction.moebius (q / k) * 1 :=
            Finset.sum_congr rfl fun k hk ↦ by
              have hk_pos : 1 ≤ k := Nat.pos_of_mem_divisors hk
              rw [rootMultiplicity_zero_polyIterate_sub_X_eq_one hdeg hQ0 hk_pos (hfin k hk_pos),
                Nat.cast_one]
        _ = if q = 1 then 1 else 0 := by simp_rw [mul_one]; exact sum_divisors_moebius_div q
    rw [hsum_eq]
    exact ⟨by split_ifs <;> omega, fun hq1 ↦ by simp [hq1]⟩

private lemma shift_translation_conjugacy {L : Type*} [CommRing L] (P : L[X]) (α : L) :
    P.IsLinearConjugacy ((X - C α).comp (P.comp (X + C α))) 1 (-α) ∧
      ∀ d : ℕ, (P.polyIterate d - X).rootMultiplicity α =
        (((X - C α).comp (P.comp (X + C α))).polyIterate d - X).rootMultiplicity 0 := by
  let G : L[X] := (X - C α).comp (P.comp (X + C α))
  have hconj : P.IsLinearConjugacy G 1 (-α) := by
    refine ⟨isUnit_one, ?_⟩
    dsimp only [G]
    simp only [map_one, one_mul, map_neg, sub_eq_add_neg, comp_assoc]
    have hinv : ((X + C α).comp (X + -C α) : L[X]) = X := by
      simp only [add_comp, X_comp, C_comp]; ring
    rw [hinv, comp_X]
  refine ⟨hconj, fun d ↦ ?_⟩
  have h2 := congr_arg (fun T : L[X] ↦ T.comp (X + C α)) (hconj.polyIterate d).C_mul_add_C_eq
  simp only [map_one, one_mul, map_neg, add_comp, neg_comp, X_comp, C_comp, comp_assoc] at h2
  rw [show (X + C α + -C α : L[X]) = X by ring, comp_X] at h2
  have hcomp_eq : (P.polyIterate d - X).comp (C 1 * X + C α) = G.polyIterate d - X := by
    simp only [map_one, one_mul, sub_comp, X_comp]; linear_combination h2
  have hrm := rootMultiplicity_comp_C_mul_X_add_C (P.polyIterate d - X) 1 α 0 isUnit_one
  rw [mul_zero, zero_add, hcomp_eq] at hrm
  exact hrm.symm

private lemma sum_moebius_periodic_eq_fixed_zero {L : Type*} [Field L] (P : L[X])
    (hdeg : 2 ≤ P.natDegree) {α : L} {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q)
    (hmin : Function.minimalPeriod P.eval α = m) :
    ∃ Q : L[X], 2 ≤ Q.natDegree ∧ Q.eval 0 = 0 ∧
      ∑ d ∈ (m * q).divisors,
        ArithmeticFunction.moebius ((m * q) / d) *
          ((P.polyIterate d - X).rootMultiplicity α : ℤ) =
      ∑ k ∈ q.divisors,
        ArithmeticFunction.moebius (q / k) *
          ((Q.polyIterate k - X).rootMultiplicity 0 : ℤ) := by
  set G : L[X] := (X - C α).comp (P.comp (X + C α))
  obtain ⟨hconj, hshift_mult⟩ := shift_translation_conjugacy P α
  set Q : L[X] := G.polyIterate m
  have hQ_deg : 2 ≤ Q.natDegree := by
    rw [natDegree_polyIterate, hconj.natDegree_eq.symm]
    exact hdeg.trans (Nat.le_self_pow (by omega) _)
  have hQ0 : Q.eval 0 = 0 := by
    have hmin_fix : P.eval^[m] α = α := hmin ▸ Function.iterate_minimalPeriod
    have h1 := hconj.eval_polyIterate_eq m α
    rw [eval_polyIterate, hmin_fix, show (1 : L) * α + -α = 0 by ring] at h1
    exact h1.symm
  refine ⟨Q, hQ_deg, hQ0, ?_⟩
  have hfilter :
      ∑ d ∈ (m * q).divisors,
        ArithmeticFunction.moebius ((m * q) / d) *
          ((P.polyIterate d - X).rootMultiplicity α : ℤ) =
      ∑ d ∈ (m * q).divisors with m ∣ d,
        ArithmeticFunction.moebius ((m * q) / d) *
          ((P.polyIterate d - X).rootMultiplicity α : ℤ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs with hmd
    · rfl
    · have hnot_root : ¬ (P.polyIterate d - X).IsRoot α := by
        rw [isRoot_polyIterate_sub_X]
        change ¬ Function.IsPeriodicPt P.eval d α
        rwa [Function.isPeriodicPt_iff_minimalPeriod_dvd, hmin]
      rw [rootMultiplicity_eq_zero hnot_root, Nat.cast_zero, mul_zero]
  rw [hfilter, divisors_filter_mul_dvd hm hq,
    Finset.sum_image (fun a _ b _ hab ↦ mul_left_cancel₀ (by omega : m ≠ 0) hab)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.mul_div_mul_left _ _ (by omega : 0 < m), hshift_mult (m * k), polyIterate_mul G m k]

/-- **Morton–Silverman formal dynatomic multiplicity nonnegativity**: over any field $L$ of
characteristic zero, if $P \in L[X]$ satisfies $\mathrm{natDegree}(P) \ge 2$ and $n \ge 1$, then for
every $\alpha \in L$,
$0 \le \sum_{d \mid n} \mu(n / d) \mathrm{mult}_\alpha(P^{[d]}(X) - X)$. -/
theorem nonneg_sum_moebius_rootMultiplicity_polyIterate_sub_X {L : Type*} [Field L] [CharZero L]
    {P : L[X]} (hdeg : 2 ≤ P.natDegree) {n : ℕ} (hn : 1 ≤ n) (α : L) :
    0 ≤ ∑ d ∈ n.divisors,
      ArithmeticFunction.moebius (n / d) * ((P.polyIterate d - X).rootMultiplicity α : ℤ) := by
  by_cases hper_n : Function.IsPeriodicPt P.eval n α
  · have hper : α ∈ Function.periodicPts P.eval := Function.mk_mem_periodicPts (by omega) hper_n
    set m := Function.minimalPeriod P.eval α
    have hm : 1 ≤ m := Function.minimalPeriod_pos_of_mem_periodicPts hper
    rcases hper_n.minimalPeriod_dvd with ⟨q, hnq⟩
    have hq : 1 ≤ q := Nat.pos_of_ne_zero fun hq0 ↦ by simp only [hq0, mul_zero] at hnq; omega
    obtain ⟨Q, hQ_deg, hQ0, hsum⟩ := sum_moebius_periodic_eq_fixed_zero P hdeg hm hq rfl
    rw [hnq, hsum]
    exact (moebius_sum_fixed_zero_nonneg_and_pos hQ_deg hQ0 hq).1
  · rw [Finset.sum_eq_zero fun d hd ↦ ?_]
    have hnot_root : ¬ (P.polyIterate d - X).IsRoot α := by
      rw [isRoot_polyIterate_sub_X]
      exact fun hper_d ↦
        hper_n (Function.IsPeriodicPt.trans_dvd hper_d (Nat.dvd_of_mem_divisors hd))
    rw [rootMultiplicity_eq_zero hnot_root, Nat.cast_zero, mul_zero]

/-- **Morton–Silverman minimal-period multiplicity positivity**: over any field $L$ of
characteristic zero, if $P \in L[X]$ satisfies $\mathrm{natDegree}(P) \ge 2$ and $\alpha \in L$ is a
periodic point of $P$ of exact minimal period $n$, then
$1 \le \sum_{d \mid n} \mu(n / d) \mathrm{mult}_\alpha(P^{[d]}(X) - X)$. -/
theorem one_le_sum_moebius_rootMultiplicity_of_minimalPeriod {L : Type*} [Field L] [CharZero L]
    {P : L[X]} (hdeg : 2 ≤ P.natDegree) {α : L} {n : ℕ}
    (hper : α ∈ Function.periodicPts P.eval) (hmin : Function.minimalPeriod P.eval α = n) :
    1 ≤ ∑ d ∈ n.divisors,
      ArithmeticFunction.moebius (n / d) * ((P.polyIterate d - X).rootMultiplicity α : ℤ) := by
  have hn : 1 ≤ n := hmin ▸ Function.minimalPeriod_pos_of_mem_periodicPts hper
  obtain ⟨Q, hQ_deg, hQ0, hsum⟩ :=
    sum_moebius_periodic_eq_fixed_zero P hdeg hn (q := 1) le_rfl hmin
  rw [mul_one] at hsum; rw [hsum]
  exact (moebius_sum_fixed_zero_nonneg_and_pos hQ_deg hQ0 (q := 1) le_rfl).2 rfl

end MoebiusDivisorSums

section FieldCharZero

private lemma rootMultiplicity_finset_prod {R : Type*} [CommRing R] [IsDomain R] {ι : Type*}
    (s : Finset ι) (f : ι → R[X]) (hf : ∀ i ∈ s, f i ≠ 0) (α : R) :
    (∏ i ∈ s, f i).rootMultiplicity α = ∑ i ∈ s, (f i).rootMultiplicity α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_ne : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs_ne : ∏ i ∈ s, f i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, rootMultiplicity_mul (mul_ne_zero ha_ne hs_ne),
      Finset.sum_insert ha, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private def posMoebiusDivisors (n : ℕ) : Finset ℕ :=
  n.divisors.filter fun d ↦ ArithmeticFunction.moebius (n / d) = 1

private def negMoebiusDivisors (n : ℕ) : Finset ℕ :=
  n.divisors.filter fun d ↦ ArithmeticFunction.moebius (n / d) = -1

private lemma disjoint_pos_neg_moebiusDivisors (n : ℕ) :
    Disjoint (posMoebiusDivisors n) (negMoebiusDivisors n) := by
  rw [Finset.disjoint_left]; intro d h1 h2
  simp only [posMoebiusDivisors, negMoebiusDivisors, Finset.mem_filter] at h1 h2; omega

private lemma union_pos_neg_moebiusDivisors_subset (n : ℕ) :
    posMoebiusDivisors n ∪ negMoebiusDivisors n ⊆ n.divisors :=
  Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private lemma moebius_eq_zero_of_notMem_union {n d : ℕ} (hd : d ∈ n.divisors)
    (hnot : d ∉ posMoebiusDivisors n ∪ negMoebiusDivisors n) :
    ArithmeticFunction.moebius (n / d) = 0 := by
  simp only [Finset.mem_union, posMoebiusDivisors, negMoebiusDivisors, Finset.mem_filter] at hnot
  push Not at hnot
  rcases ArithmeticFunction.moebius_eq_or (n / d) with h0 | h1 | hm1
  · exact h0
  · exact absurd h1 (hnot.1 hd)
  · exact absurd hm1 (hnot.2 hd)

private lemma prod_negMoebiusDivisors_ne_zero {R : Type*} [CommRing R] [IsDomain R] {P : R[X]}
    (hdeg : 2 ≤ P.natDegree) (n : ℕ) :
    ∏ d ∈ negMoebiusDivisors n, (P.polyIterate d - X) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hd ↦
    polyIterate_sub_X_ne_zero hdeg (Nat.pos_of_mem_divisors (Finset.mem_of_mem_filter _ hd))

private lemma prod_posMoebiusDivisors_ne_zero {R : Type*} [CommRing R] [IsDomain R] {P : R[X]}
    (hdeg : 2 ≤ P.natDegree) (n : ℕ) :
    ∏ d ∈ posMoebiusDivisors n, (P.polyIterate d - X) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hd ↦
    polyIterate_sub_X_ne_zero hdeg (Nat.pos_of_mem_divisors (Finset.mem_of_mem_filter _ hd))

private lemma rootMultiplicity_prod_moebiusDivisors {R : Type*} [CommRing R] [IsDomain R]
    {P : R[X]} (hdeg : 2 ≤ P.natDegree) {n : ℕ} (s : Finset ℕ) (hs : s ⊆ n.divisors) (α : R) :
    (∏ d ∈ s, (P.polyIterate d - X)).rootMultiplicity α =
      ∑ d ∈ s, (P.polyIterate d - X).rootMultiplicity α :=
  rootMultiplicity_finset_prod s (fun d ↦ P.polyIterate d - X)
    (fun _ hd ↦ polyIterate_sub_X_ne_zero hdeg (Nat.pos_of_mem_divisors (hs hd))) α

private lemma dynatomicRatFunc_eq_pos_mul_neg_inv {R : Type*} [CommRing R] [IsDomain R]
    (n : ℕ) (P : R[X]) :
    dynatomicRatFunc n P =
      algebraMap R[X] (RatFunc R) (∏ d ∈ posMoebiusDivisors n, (P.polyIterate d - X)) *
        (algebraMap R[X] (RatFunc R) (∏ d ∈ negMoebiusDivisors n, (P.polyIterate d - X)))⁻¹ := by
  rw [map_prod, map_prod, ← Finset.prod_inv_distrib, dynatomicRatFunc_def]
  symm
  calc (∏ d ∈ posMoebiusDivisors n, algebraMap R[X] (RatFunc R) (P.polyIterate d - X)) *
          (∏ d ∈ negMoebiusDivisors n, (algebraMap R[X] (RatFunc R) (P.polyIterate d - X))⁻¹)
      = (∏ d ∈ posMoebiusDivisors n,
            algebraMap R[X] (RatFunc R) (P.polyIterate d - X) ^
              ArithmeticFunction.moebius (n / d)) *
          (∏ d ∈ negMoebiusDivisors n,
            algebraMap R[X] (RatFunc R) (P.polyIterate d - X) ^
              ArithmeticFunction.moebius (n / d)) := by
        congr 1
        · exact Finset.prod_congr rfl fun d hd ↦ by
            simp only [posMoebiusDivisors, Finset.mem_filter] at hd; rw [hd.2, zpow_one]
        · exact Finset.prod_congr rfl fun d hd ↦ by
            simp only [negMoebiusDivisors, Finset.mem_filter] at hd; rw [hd.2, zpow_neg_one]
    _ = ∏ d ∈ posMoebiusDivisors n ∪ negMoebiusDivisors n,
          algebraMap R[X] (RatFunc R) (P.polyIterate d - X) ^
            ArithmeticFunction.moebius (n / d) :=
        (Finset.prod_union (disjoint_pos_neg_moebiusDivisors n)).symm
    _ = ∏ d ∈ n.divisors,
          algebraMap R[X] (RatFunc R) (P.polyIterate d - X) ^
            ArithmeticFunction.moebius (n / d) :=
        Finset.prod_subset (union_pos_neg_moebiusDivisors_subset n) fun d hd hnot ↦ by
          rw [moebius_eq_zero_of_notMem_union hd hnot, zpow_zero]

private lemma neg_moebius_prod_mul_eq_pos_moebius_prod {R : Type*} [CommRing R] [IsDomain R]
    {P : R[X]} (hdeg : 2 ≤ P.natDegree) {n : ℕ}
    (halg : algebraMap R[X] (RatFunc R) (dynatomic n P) = dynatomicRatFunc n P) :
    (∏ d ∈ negMoebiusDivisors n, (P.polyIterate d - X)) * dynatomic n P =
      ∏ d ∈ posMoebiusDivisors n, (P.polyIterate d - X) := by
  apply RatFunc.algebraMap_injective R
  rw [map_mul, halg, dynatomicRatFunc_eq_pos_mul_neg_inv, mul_comm,
    inv_mul_cancel_right₀ (RatFunc.algebraMap_ne_zero (prod_negMoebiusDivisors_ne_zero hdeg n))]

private lemma sum_moebius_int_eq_pos_sub_neg (n : ℕ) (f : ℕ → ℤ) :
    ∑ d ∈ n.divisors, ArithmeticFunction.moebius (n / d) * f d =
      (∑ d ∈ posMoebiusDivisors n, f d) - (∑ d ∈ negMoebiusDivisors n, f d) := by
  rw [← Finset.sum_subset (union_pos_neg_moebiusDivisors_subset n) fun d hd hnot ↦ by
      rw [moebius_eq_zero_of_notMem_union hd hnot, zero_mul],
    Finset.sum_union (disjoint_pos_neg_moebiusDivisors n), sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun d hd ↦ by
      simp only [posMoebiusDivisors, Finset.mem_filter] at hd; rw [hd.2, one_mul]
  · exact Finset.sum_congr rfl fun d hd ↦ by
      simp only [negMoebiusDivisors, Finset.mem_filter] at hd; rw [hd.2, neg_one_mul]

variable {K : Type*} [Field K] [CharZero K]

private lemma neg_moebius_prod_dvd_pos_moebius_prod {P : K[X]} (hdeg : 2 ≤ P.natDegree) {n : ℕ}
    (hn : 1 ≤ n) :
    (∏ d ∈ negMoebiusDivisors n, (P.polyIterate d - X)) ∣
      (∏ d ∈ posMoebiusDivisors n, (P.polyIterate d - X)) := by
  classical
  let L := AlgebraicClosure K
  let ι := algebraMap K L
  let P_L : L[X] := P.map ι
  have hP_L_deg : 2 ≤ P_L.natDegree := by
    dsimp only [P_L]; rwa [natDegree_map_eq_of_injective ι.injective]
  set A : K[X] := ∏ d ∈ posMoebiusDivisors n, (P.polyIterate d - X)
  set B : K[X] := ∏ d ∈ negMoebiusDivisors n, (P.polyIterate d - X)
  -- Step 1: Base-change to `AlgebraicClosure K`, where `B.map ι` splits.
  rw [← map_dvd_map' ι]
  have hA_map : A.map ι = ∏ d ∈ posMoebiusDivisors n, (P_L.polyIterate d - X) := by
    simp only [A, P_L, Polynomial.map_prod, Polynomial.map_sub, map_X, map_polyIterate_aux]
  have hB_map : B.map ι = ∏ d ∈ negMoebiusDivisors n, (P_L.polyIterate d - X) := by
    simp only [B, P_L, Polynomial.map_prod, Polynomial.map_sub, map_X, map_polyIterate_aux]
  -- Step 2: Compare root multiplicities pointwise using nonnegativity of the Möbius sum.
  rw [(IsAlgClosed.splits (B.map ι)).dvd_iff_roots_le_roots
      (hB_map ▸ prod_negMoebiusDivisors_ne_zero hP_L_deg n)
      (hA_map ▸ prod_posMoebiusDivisors_ne_zero hP_L_deg n),
    Multiset.le_iff_count]
  intro α
  rw [count_roots, count_roots, hB_map, hA_map,
    rootMultiplicity_prod_moebiusDivisors hP_L_deg (negMoebiusDivisors n)
      (Finset.filter_subset _ _) α,
    rootMultiplicity_prod_moebiusDivisors hP_L_deg (posMoebiusDivisors n)
      (Finset.filter_subset _ _) α]
  have hnonneg := nonneg_sum_moebius_rootMultiplicity_polyIterate_sub_X hP_L_deg hn α
  rw [sum_moebius_int_eq_pos_sub_neg, sub_nonneg] at hnonneg
  exact_mod_cast hnonneg

/-- **Morton–Silverman dynatomic polynomiality theorem**: over a field $K$ of characteristic zero,
for every $P \in K[X]$ with $\mathrm{natDegree}(P) \ge 2$ and every $n \in \mathbb{N}$, there exists
$Q \in K[X]$ lifting `dynatomicRatFunc n P`. -/
theorem exists_algebraMap_eq_dynatomicRatFunc {P : K[X]} (hdeg : 2 ≤ P.natDegree) (n : ℕ) :
    ∃ Q : K[X], algebraMap K[X] (RatFunc K) Q = dynatomicRatFunc n P := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact ⟨1, by simp⟩
  · obtain ⟨Q, hQ⟩ := neg_moebius_prod_dvd_pos_moebius_prod hdeg (Nat.pos_of_ne_zero hn0)
    exact ⟨Q, by rw [dynatomicRatFunc_eq_pos_mul_neg_inv,
      eq_mul_inv_iff_mul_eq₀
        (RatFunc.algebraMap_ne_zero (prod_negMoebiusDivisors_ne_zero hdeg n)),
      ← map_mul, mul_comm, ← hQ]⟩

/-- Over a field $K$ of characteristic zero, for $\mathrm{natDegree}(P) \ge 2$ and any $n \in
\mathbb{N}$, `dynatomic n P` lifts `dynatomicRatFunc n P` in $\mathrm{RatFunc}(K)$. -/
theorem algebraMap_dynatomic_eq {P : K[X]} (hdeg : 2 ≤ P.natDegree) (n : ℕ) :
    algebraMap K[X] (RatFunc K) (dynatomic n P) = dynatomicRatFunc n P := by
  have hex := exists_algebraMap_eq_dynatomicRatFunc hdeg n
  rw [dynatomic_def, dite_eq_left hex]; exact hex.choose_spec

private lemma neg_moebius_prod_mul_dynatomic_eq {P : K[X]} (hdeg : 2 ≤ P.natDegree) (n : ℕ) :
    (∏ d ∈ negMoebiusDivisors n, (P.polyIterate d - X)) * dynatomic n P =
      ∏ d ∈ posMoebiusDivisors n, (P.polyIterate d - X) :=
  neg_moebius_prod_mul_eq_pos_moebius_prod hdeg (algebraMap_dynatomic_eq hdeg n)

/-- Over a field $K$ of characteristic zero, if $\mathrm{natDegree}(P) \ge 2$, then
`dynatomic n P ≠ 0` for every $n \in \mathbb{N}$. -/
theorem dynatomic_ne_zero {P : K[X]} (hdeg : 2 ≤ P.natDegree) (n : ℕ) :
    dynatomic n P ≠ 0 := fun h0 ↦
  dynatomicRatFunc_ne_zero hdeg n (by rw [← algebraMap_dynatomic_eq hdeg n, h0, map_zero])

/-- Divisor product factorization of $P^{[n]}(X) - X$ into dynatomic polynomials over a field $K$ of
characteristic zero ($\mathrm{natDegree}(P) \ge 2$, $n \ge 1$):
$\prod_{d \mid n} \Phi_{d, P} = P^{[n]}(X) - X$. -/
theorem prod_dynatomic_eq_polyIterate_sub_X {P : K[X]} (hdeg : 2 ≤ P.natDegree) {n : ℕ}
    (hn : 1 ≤ n) :
    ∏ d ∈ n.divisors, dynatomic d P = P.polyIterate n - X := by
  apply RatFunc.algebraMap_injective K
  rw [map_prod, ← prod_dynatomicRatFunc_eq hdeg hn]
  exact Finset.prod_congr rfl fun d _ ↦ algebraMap_dynatomic_eq hdeg d

/-- Over a field $K$ of characteristic zero, if $\mathrm{natDegree}(P) \ge 2$ and $n \ge 1$, then
$\Phi_{n, P} \mid P^{[n]}(X) - X$ in $K[X]$. -/
theorem dynatomic_dvd_polyIterate_sub_X {P : K[X]} (hdeg : 2 ≤ P.natDegree) {n : ℕ} (hn : 1 ≤ n) :
    dynatomic n P ∣ P.polyIterate n - X := by
  rw [← prod_dynatomic_eq_polyIterate_sub_X hdeg hn]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors_self n (by omega))

/-- Over a field $K$ of characteristic zero, if $P \in K[X]$ is monic with $\mathrm{natDegree}(P)
\ge 2$, then $\Phi_{n, P}$ is monic for every $n \in \mathbb{N}$. -/
theorem monic_dynatomic {P : K[X]} (hP : P.Monic) (hdeg : 2 ≤ P.natDegree) (n : ℕ) :
    (dynatomic n P).Monic := by
  rcases eq_or_ne n 0 with rfl | _
  · simp
  · have hA_mon : (∏ d ∈ posMoebiusDivisors n, (P.polyIterate d - X)).Monic :=
      monic_prod_of_monic _ _ fun d hd ↦
        monic_polyIterate_sub_X hP hdeg (Nat.pos_of_mem_divisors (Finset.mem_of_mem_filter d hd))
    have hB_mon : (∏ d ∈ negMoebiusDivisors n, (P.polyIterate d - X)).Monic :=
      monic_prod_of_monic _ _ fun d hd ↦
        monic_polyIterate_sub_X hP hdeg (Nat.pos_of_mem_divisors (Finset.mem_of_mem_filter d hd))
    have hlc := congr_arg leadingCoeff (neg_moebius_prod_mul_dynatomic_eq hdeg n)
    rwa [leadingCoeff_monic_mul hB_mon, hA_mon.leadingCoeff] at hlc

/-- Degree formula for `PaperLib.Polynomial.dynatomic` over a field $K$ of characteristic zero
($\mathrm{natDegree}(P) \ge 2$, $n \ge 1$):
$\mathrm{natDegree}(\Phi_{n, P}) = \sum_{d \mid n} \mu(n / d) (\mathrm{natDegree}\,P)^d$ in
$\mathbb{Z}$. -/
theorem natDegree_dynatomic_eq_sum_moebius {P : K[X]} (hdeg : 2 ≤ P.natDegree) {n : ℕ}
    (hn : 1 ≤ n) :
    ((dynatomic n P).natDegree : ℤ) =
      ∑ d ∈ n.divisors, ArithmeticFunction.moebius (n / d) * ((P.natDegree ^ d : ℕ) : ℤ) := by
  have hsum_deg : ∀ m > 0,
      ∑ d ∈ m.divisors, ((dynatomic d P).natDegree : ℤ) = ((P.natDegree ^ m : ℕ) : ℤ) := by
    intro m hm
    have hprod := congr_arg natDegree (prod_dynatomic_eq_polyIterate_sub_X hdeg hm)
    rw [natDegree_prod _ _ (fun d _ ↦ dynatomic_ne_zero hdeg d),
      natDegree_polyIterate_sub_X hdeg hm] at hprod
    exact_mod_cast hprod
  rw [← (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq (R := ℤ)).mp hsum_deg n hn,
    Nat.sum_divisorsAntidiagonal' fun x y ↦
      ArithmeticFunction.moebius x • ((P.natDegree ^ y : ℕ) : ℤ)]
  exact Finset.sum_congr rfl fun _ _ ↦ zsmul_eq_mul _ _

/-- Base-change compatibility of `PaperLib.Polynomial.dynatomic` along any ring homomorphism between
fields of characteristic zero ($\mathrm{natDegree}(P) \ge 2$). -/
theorem map_dynatomic {F : Type*} [Field F] [CharZero F] (φ : K →+* F) {P : K[X]}
    (hdeg : 2 ≤ P.natDegree) (n : ℕ) :
    (dynatomic n P).map φ = dynatomic n (P.map φ) := by
  have hPφ_deg : 2 ≤ (P.map φ).natDegree := by rwa [natDegree_map_eq_of_injective φ.injective]
  have hmul := congr_arg (Polynomial.map φ) (neg_moebius_prod_mul_dynatomic_eq hdeg n)
  simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub, map_X,
    map_polyIterate_aux] at hmul
  exact mul_left_cancel₀ (prod_negMoebiusDivisors_ne_zero hPφ_deg n)
    (hmul.trans (neg_moebius_prod_mul_dynatomic_eq hPφ_deg n).symm)

/-- **Morton–Silverman minimal-period root theorem**: over a field $K$ of characteristic zero, if
$P \in K[X]$ satisfies $\mathrm{natDegree}(P) \ge 2$ and $\alpha \in K$ is a periodic point of
$P.\mathrm{eval}$ with exact minimal period $n$, then $\alpha$ is a root of `dynatomic n P`. -/
theorem isRoot_dynatomic_of_minimalPeriod {P : K[X]} (hdeg : 2 ≤ P.natDegree) {α : K} {n : ℕ}
    (hper : α ∈ Function.periodicPts P.eval) (hmin : Function.minimalPeriod P.eval α = n) :
    (dynatomic n P).IsRoot α := by
  have hpos := one_le_sum_moebius_rootMultiplicity_of_minimalPeriod hdeg hper hmin
  rw [sum_moebius_int_eq_pos_sub_neg] at hpos
  have hmul_eq := neg_moebius_prod_mul_dynatomic_eq hdeg n
  have hrm_eq := congr_arg (rootMultiplicity α) hmul_eq
  rw [rootMultiplicity_mul (hmul_eq.symm ▸ prod_posMoebiusDivisors_ne_zero hdeg n),
    rootMultiplicity_prod_moebiusDivisors hdeg (negMoebiusDivisors n)
      (Finset.filter_subset _ _) α,
    rootMultiplicity_prod_moebiusDivisors hdeg (posMoebiusDivisors n)
      (Finset.filter_subset _ _) α] at hrm_eq
  have hrm_int :
      ((∑ d ∈ negMoebiusDivisors n, (P.polyIterate d - X).rootMultiplicity α : ℕ) : ℤ) +
          ((dynatomic n P).rootMultiplicity α : ℤ) =
        ((∑ d ∈ posMoebiusDivisors n, (P.polyIterate d - X).rootMultiplicity α : ℕ) : ℤ) := by
    exact_mod_cast hrm_eq
  simp only [Nat.cast_sum] at hrm_int
  exact (rootMultiplicity_pos (dynatomic_ne_zero hdeg n)).mp (by omega)

end FieldCharZero

section IntegralDescent

private lemma exists_monic_int_map_rat_eq_dynatomic {P : ℤ[X]} (hP : P.Monic)
    (hdeg : 2 ≤ P.natDegree) :
    ∀ n : ℕ,
      ∃ Q : ℤ[X], Q.Monic ∧ Q.map (algebraMap ℤ ℚ) = dynatomic n (P.map (algebraMap ℤ ℚ)) := by
  let ι := algebraMap ℤ ℚ
  have hPQ_deg : 2 ≤ (P.map ι).natDegree := by rwa [hP.natDegree_map]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · exact ⟨1, monic_one, by simp⟩
    · -- Step 1: Assemble the monic proper-divisor product `D ∈ ℤ[X]` via strong induction.
      have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
      choose Q hQ_mon hQ_map using fun d (hd : d < n) ↦ ih d hd
      let D : ℤ[X] := ∏ d ∈ n.properDivisors.attach, Q d.1 (Nat.mem_properDivisors.mp d.2).2
      have hD_mon : D.Monic := monic_prod_of_monic _ _ fun d _ ↦ hQ_mon d.1 _
      have hD_map : D.map ι = ∏ d ∈ n.properDivisors, dynatomic d (P.map ι) := by
        rw [Polynomial.map_prod, ← Finset.prod_attach (s := n.properDivisors)]
        exact Finset.prod_congr rfl fun d _ ↦ hQ_map d.1 _
      -- Step 2: Relate `D.map ι * dynatomic n (P.map ι)` to `(P.polyIterate n - X).map ι`.
      have hnot_mem : n ∉ n.properDivisors := fun hm ↦ (Nat.mem_properDivisors.mp hm).2.false
      have hins : insert n n.properDivisors = n.divisors := by
        ext d
        simp only [Finset.mem_insert, Nat.mem_properDivisors, Nat.mem_divisors]
        exact ⟨fun h ↦ h.elim (fun heq ↦ ⟨heq ▸ dvd_rfl, hn0⟩) fun ⟨hdvd, _⟩ ↦ ⟨hdvd, hn0⟩,
          fun ⟨hdvd, _⟩ ↦ (eq_or_lt_of_le (Nat.le_of_dvd hn hdvd)).imp id fun hlt ↦ ⟨hdvd, hlt⟩⟩
      have hdiv_Q : D.map ι * dynatomic n (P.map ι) = (P.polyIterate n - X).map ι := by
        have hcons :
            dynatomic n (P.map ι) * ∏ d ∈ n.properDivisors, dynatomic d (P.map ι) =
              ∏ d ∈ n.divisors, dynatomic d (P.map ι) := by
          rw [← hins, Finset.prod_insert hnot_mem]
        rw [hD_map, mul_comm, hcons, prod_dynatomic_eq_polyIterate_sub_X hPQ_deg hn,
          Polynomial.map_sub, map_X, map_polyIterate_aux]
      -- Step 3: Descend divisibility from `ℚ[X]` to `ℤ[X]` along monic `D`.
      obtain ⟨Qn, hQn_eq⟩ : D ∣ P.polyIterate n - X :=
        (map_dvd_map ι Int.cast_injective hD_mon).mp ⟨dynatomic n (P.map ι), hdiv_Q.symm⟩
      refine ⟨Qn, ?_, ?_⟩
      · have hlc := congr_arg leadingCoeff hQn_eq
        rwa [(monic_polyIterate_sub_X hP hdeg hn).leadingCoeff, leadingCoeff_monic_mul hD_mon,
          eq_comm] at hlc
      · have hmap := congr_arg (Polynomial.map ι) hQn_eq
        rw [Polynomial.map_mul, ← hdiv_Q] at hmap
        exact mul_left_cancel₀ (hD_mon.map ι).ne_zero hmap.symm

/-- Integral polynomiality of `PaperLib.Polynomial.dynatomic` for monic $P \in \mathbb{Z}[X]$ with
$\mathrm{natDegree}(P) \ge 2$: for every $n \in \mathbb{N}$, `dynatomic n P` lifts
`dynatomicRatFunc n P` in $\mathrm{RatFunc}(\mathbb{Z})$. -/
theorem algebraMap_dynatomic_int_eq {P : ℤ[X]} (hP : P.Monic) (hdeg : 2 ≤ P.natDegree) (n : ℕ) :
    algebraMap ℤ[X] (RatFunc ℤ) (dynatomic n P) = dynatomicRatFunc n P := by
  rcases eq_or_ne n 0 with rfl | _
  · simp
  · let ι := algebraMap ℤ ℚ
    have hPQ_deg : 2 ≤ (P.map ι).natDegree := by rwa [hP.natDegree_map]
    obtain ⟨Qn, _, hQn_map⟩ := exists_monic_int_map_rat_eq_dynatomic hP hdeg n
    have hmul_Q := neg_moebius_prod_mul_dynatomic_eq hPQ_deg n
    rw [← hQn_map] at hmul_Q
    have hmul_Z :
        (∏ d ∈ negMoebiusDivisors n, (P.polyIterate d - X)) * Qn =
          ∏ d ∈ posMoebiusDivisors n, (P.polyIterate d - X) := by
      apply Polynomial.map_injective ι Int.cast_injective
      simpa only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub, map_X,
        map_polyIterate_aux] using hmul_Q
    have hQn_alg : algebraMap ℤ[X] (RatFunc ℤ) Qn = dynatomicRatFunc n P := by
      rw [dynatomicRatFunc_eq_pos_mul_neg_inv,
        eq_mul_inv_iff_mul_eq₀
          (RatFunc.algebraMap_ne_zero (prod_negMoebiusDivisors_ne_zero hdeg n)),
        ← map_mul, mul_comm, ← hmul_Z]
    rwa [eq_dynatomic_of_algebraMap_eq hQn_alg]

/-- Base-change compatibility from $\mathbb{Z}[X]$ to $\mathbb{Q}[X]$ for
`PaperLib.Polynomial.dynatomic` of a monic polynomial $P \in \mathbb{Z}[X]$ with
$\mathrm{natDegree}(P) \ge 2$. -/
theorem map_int_rat_dynatomic {P : ℤ[X]} (hP : P.Monic) (hdeg : 2 ≤ P.natDegree) (n : ℕ) :
    (dynatomic n P).map (algebraMap ℤ ℚ) = dynatomic n (P.map (algebraMap ℤ ℚ)) := by
  let ι := algebraMap ℤ ℚ
  have hPQ_deg : 2 ≤ (P.map ι).natDegree := by rwa [hP.natDegree_map]
  have hmul_Z :=
    neg_moebius_prod_mul_eq_pos_moebius_prod hdeg (algebraMap_dynatomic_int_eq hP hdeg n)
  have hmap := congr_arg (Polynomial.map ι) hmul_Z
  simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub, map_X,
    map_polyIterate_aux] at hmap
  exact mul_left_cancel₀ (prod_negMoebiusDivisors_ne_zero hPQ_deg n)
    (hmap.trans (neg_moebius_prod_mul_dynatomic_eq hPQ_deg n).symm)

/-- For any monic $P \in \mathbb{Z}[X]$ with $\mathrm{natDegree}(P) \ge 2$ and any $n \in
\mathbb{N}$, `dynatomic n P` is monic in $\mathbb{Z}[X]$. -/
theorem monic_dynatomic_int {P : ℤ[X]} (hP : P.Monic) (hdeg : 2 ≤ P.natDegree) (n : ℕ) :
    (dynatomic n P).Monic := by
  let ι := algebraMap ℤ ℚ
  have hPQ_deg : 2 ≤ (P.map ι).natDegree := by rwa [hP.natDegree_map]
  have hmon_Q : ((dynatomic n P).map ι).Monic := by
    rw [map_int_rat_dynatomic hP hdeg n]; exact monic_dynatomic (hP.map ι) hPQ_deg n
  exact Int.cast_injective <|
    (leadingCoeff_map_of_injective Int.cast_injective (dynatomic n P)).symm.trans
      (hmon_Q.leadingCoeff.trans (map_one ι).symm)

/-- Divisor product factorization $\prod_{d \mid n} \Phi_{d, P} = P^{[n]}(X) - X$ in $\mathbb{Z}[X]$
for any monic $P \in \mathbb{Z}[X]$ with $\mathrm{natDegree}(P) \ge 2$ and $n \ge 1$. -/
theorem prod_dynatomic_int_eq_polyIterate_sub_X {P : ℤ[X]} (hP : P.Monic)
    (hdeg : 2 ≤ P.natDegree) {n : ℕ} (hn : 1 ≤ n) :
    ∏ d ∈ n.divisors, dynatomic d P = P.polyIterate n - X := by
  apply RatFunc.algebraMap_injective ℤ
  rw [map_prod, ← prod_dynatomicRatFunc_eq hdeg hn]
  exact Finset.prod_congr rfl fun d _ ↦ algebraMap_dynatomic_int_eq hP hdeg d

end IntegralDescent

end MortonSilvermanCharZero

section QuadraticNormalFormAndBenchmarks

section CharNeTwo

variable {K : Type*} [Field K]

/-- Over a field $K$ with $2 \ne 0$, for any $A, B, D \in K$ with $A \ne 0$, the pair $(A, B / 2)$
is an explicit linear conjugacy (`Polynomial.IsLinearConjugacy`) from $A X^2 + B X + D$ to
$X^2 + C(B / 2 - B^2 / 4 + A D)$. -/
theorem isLinearConjugacy_quadratic_X_sq_add_C (h2 : (2 : K) ≠ 0) {A : K} (hA : A ≠ 0)
    (B D : K) :
    (C A * X ^ 2 + C B * X + C D).IsLinearConjugacy
      (X ^ 2 + C (B / 2 - B ^ 2 / 4 + A * D)) A (B / 2) := by
  refine ⟨hA.isUnit, ?_⟩
  simp only [add_comp, mul_comp, pow_comp, C_comp, X_comp]
  have h2C : (2 : K[X]) = C 2 := (map_ofNat C 2).symm
  have h1 : C A * C B = 2 * C A * C (B / 2) := by
    rw [h2C, ← C_mul, ← C_mul, ← C_mul]; congr 1; field_simp [h2]
  have h0 : C A * C D + C (B / 2) = C (B / 2) ^ 2 + C (B / 2 - B ^ 2 / 4 + A * D) := by
    rw [← C_mul, ← C_add, ← C_pow, ← C_add]; congr 1
    rw [show (4 : K) = 2 * 2 by norm_num]; field_simp [h2]; ring
  calc C A * (C A * X ^ 2 + C B * X + C D) + C (B / 2)
      = C A ^ 2 * X ^ 2 + (C A * C B) * X + (C A * C D + C (B / 2)) := by ring
    _ = C A ^ 2 * X ^ 2 + (2 * C A * C (B / 2)) * X +
          (C (B / 2) ^ 2 + C (B / 2 - B ^ 2 / 4 + A * D)) := by rw [h1, h0]
    _ = (C A * X + C (B / 2)) ^ 2 + C (B / 2 - B ^ 2 / 4 + A * D) := by ring

/-- Over a field $K$ with $2 \ne 0$, for any $A, B, D \in K$ with $A \ne 0$, conjugating
$A X^2 + B X + D$ by $L(X) = A X + B / 2$ and $L^{-1}(X) = (2 X - B)(2 A)^{-1}$ yields the quadratic
normal form $X^2 + C(B / 2 - B^2 / 4 + A D)$. -/
theorem comp_quadratic_normal_form_eq_X_sq_add_C (h2 : (2 : K) ≠ 0) {A : K} (hA : A ≠ 0)
    (B D : K) :
    (C A * X + C (B / 2)).comp ((C A * X ^ 2 + C B * X + C D).comp ((2 * X - C B) * C (2 * A)⁻¹)) =
      X ^ 2 + C (B / 2 - B ^ 2 / 4 + A * D) := by
  have hconj := (isLinearConjugacy_quadratic_X_sq_add_C h2 hA B D).2
  have h2C : (2 : K[X]) = C 2 := (map_ofNat C 2).symm
  have hinv : (C A * X + C (B / 2)).comp ((2 * X - C B) * C (2 * A)⁻¹) = X := by
    have hcoef1 : A * (2 * (2 * A)⁻¹) = 1 := by field_simp [h2, hA]
    have hcoef0 : A * (B * (2 * A)⁻¹) = B / 2 := by field_simp [h2, hA]
    have h2X : (2 * X : K[X]) = C 2 * X := by rw [h2C]
    simp only [add_comp, mul_comp, C_comp, X_comp]
    calc C A * ((2 * X - C B) * C (2 * A)⁻¹) + C (B / 2)
        = (C A * (C 2 * C (2 * A)⁻¹)) * X - C A * (C B * C (2 * A)⁻¹) + C (B / 2) := by
          rw [h2X]; ring
      _ = C (A * (2 * (2 * A)⁻¹)) * X - C (A * (B * (2 * A)⁻¹)) + C (B / 2) := by
          simp only [← C_mul]
      _ = X := by rw [hcoef1, hcoef0, C_1, one_mul, sub_add_cancel]
  rw [← comp_assoc, hconj, comp_assoc, hinv, comp_X]

end CharNeTwo

section Benchmarks

/-- For $P(X) = X^2 - 2 \in \mathbb{Q}[X]$, the fixed point $2 \in \mathbb{Q}$ is a root of the
second formal periodic polynomial $P^{[2]}(X) - X$. -/
theorem isRoot_polyIterate_two_sub_X_X_sq_sub_two :
    (((X ^ 2 - C (2 : ℚ) : ℚ[X]).polyIterate 2) - X).IsRoot 2 := by
  rw [isRoot_polyIterate_sub_X]; norm_num [Function.iterate_succ_apply']

/-- **Lower-period filtering benchmark**: for $P(X) = X^2 - 2 \in \mathbb{Q}[X]$, the fixed point
$2 \in \mathbb{Q}$ is filtered out of the second dynatomic polynomial $\Phi_{2, X^2 - 2}$. -/
theorem not_isRoot_dynatomic_two_X_sq_sub_two :
    ¬ (dynatomic 2 (X ^ 2 - C (2 : ℚ))).IsRoot 2 := by
  rw [show (X ^ 2 - C (2 : ℚ) : ℚ[X]) = X ^ 2 + C (-2 : ℚ) by rw [map_neg, sub_eq_add_neg],
    dynatomic_two_X_sq_add_C, IsRoot.def]
  norm_num

/-- For $P(X) = X^2 - 3 / 4 \in \mathbb{Q}[X]$, the point $-1 / 2 \in \mathbb{Q}$ has minimal period
$1$ (and parabolic multiplier $P'(-1 / 2) = -1$). -/
theorem minimalPeriod_X_sq_sub_three_quarters_neg_half :
    Function.minimalPeriod (X ^ 2 - C (3 / 4 : ℚ) : ℚ[X]).eval (-1 / 2) = 1 ∧
      (X ^ 2 - C (3 / 4 : ℚ) : ℚ[X]).derivative.eval (-1 / 2) = -1 := by
  refine ⟨?_, by norm_num⟩
  rw [Function.minimalPeriod_eq_one_iff_isFixedPt, Function.IsFixedPt]; norm_num

/-- **Parabolic converse-sharpness witness**: for $P(X) = X^2 - 3 / 4 \in \mathbb{Q}[X]$, the fixed
point $-1 / 2 \in \mathbb{Q}$ (of minimal period $1 \ne 2$ and multiplier $-1$) is nonetheless a
root of $\Phi_{2, X^2 - 3/4}$. -/
theorem isRoot_dynatomic_two_X_sq_sub_three_quarters :
    (dynatomic 2 (X ^ 2 - C (3 / 4 : ℚ))).IsRoot (-1 / 2) := by
  have hsub : (X ^ 2 - C (3 / 4 : ℚ) : ℚ[X]) = X ^ 2 + C (-(3 / 4 : ℚ)) := by
    rw [map_neg, sub_eq_add_neg]
  rw [hsub, dynatomic_two_X_sq_add_C, IsRoot.def]
  norm_num

end Benchmarks

end QuadraticNormalFormAndBenchmarks

end PaperLib.Polynomial

end
