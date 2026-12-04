/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.RingTheory.AdjoinRoot.StandardTameCover.Basic

import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# Abhyankar Residual Exponents and Kummer Normalization of Standard Root Covers

This module develops the valuation-theoretic and commutative-algebraic arithmetic of Abhyankar's
ramification-elimination criterion and Kummer branch normalization on `TauCeti.standardTameCover`,
proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Unit-scaled power cancellation**: in any cancellative commutative monoid with zero, scaling
   powers of a nonzero non-unit `π` (in particular any irreducible element) by a unit `u` yields
   `(u : R) * π ^ m = (u : R) * π ^ n ↔ m = n`.
2. **Residual branch exponent and Abhyankar degree pairs**: the residual branch exponent
   `e / Nat.gcd e (N * a)`, its positivity for `0 < e` and divisibility characterization
   `= 1 ↔ e ∣ N * a`, the mixin `PaperLib.Algebra.IsAbhyankarDegree e N` (`0 < e`, `0 < N`,
   `e ∣ N`), tower stability, and ramification elimination.
3. **Kummer branch factorization and standard root cover normalization**: algebraic Kummer branch
   factorization, cancellation, and unit preservation along `φ(t) = τ ^ N`; nontriviality of
   `TauCeti.standardTameCover R f e` for `0 < e` over any nontrivial commutative ring `R`; and the
   canonical Kummer normalization ring homomorphism from `R[Z] / ⟨Z^e - u t^a⟩` to
   `S[W] / ⟨W^e - φ(u)⟩` sending `Z̄ ↦ τ^((N / e) a) W̄`.

## Main definitions

* `PaperLib.Algebra.residualBranchExponent`: residual special-fiber branch exponent
  `e / Nat.gcd e (N * a)` after a degree-`N` ramified base change.
* `PaperLib.Algebra.IsAbhyankarDegree`: mixin asserting that `(e, N)` satisfies `0 < e`, `0 < N`,
  and `e ∣ N`.
* `PaperLib.StandardTameCover.standardTameCoverKummerNormalizationHom`: canonical Kummer
  normalization ring homomorphism
  `TauCeti.standardTameCover R (u * t ^ a) e →+* TauCeti.standardTameCover S (φ u) e`.

## Main results

* `PaperLib.Units.mul_pow_eq_iff_of_not_isUnit`, `PaperLib.Units.mul_pow_eq_iff_of_irreducible`:
  unit-scaled power cancellation for nonzero non-units and irreducible elements.
* `PaperLib.Algebra.residualBranchExponent_pos`,
  `PaperLib.Algebra.residualBranchExponent_eq_one_iff`,
  `PaperLib.Algebra.residualBranchExponent_eq_one_of_isAbhyankarDegree`: positivity, divisibility
  characterization, and Abhyankar elimination for residual branch exponents.
* `PaperLib.Algebra.uniformizer_pow_eq_of_dvd`, `PaperLib.Algebra.kummer_branch_sub_eq`,
  `PaperLib.Algebra.kummer_branch_eq_iff`, `PaperLib.Algebra.isUnit_of_kummer_branch_eq`: Kummer
  uniformizer factorization, cancellation, and unit preservation along `φ(t) = τ ^ N`.
* `PaperLib.StandardTameCover.nontrivial_standardTameCover`,
  `PaperLib.StandardTameCover.eval₂_X_pow_sub_C_kummerNormalization`,
  `PaperLib.StandardTameCover.standardTameCoverKummerNormalizationHom_unique`: nontriviality and
  canonical Kummer normalization of `TauCeti.standardTameCover`.

## References

* S. S. Abhyankar, *Ramification Theoretic Methods in Algebraic Geometry*, Annals of Mathematics
  Studies 43, Princeton University Press, 1959, `doi:10.1515/9781400881390`.
* A. Grothendieck, *Revêtements étales et groupe fondamental (SGA 1)*, Documents Mathématiques 3,
  Société Mathématique de France, 2003, Exposé XIII, `ISBN 978-2-85629-141-2`.
* J. Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften 322,
  Springer, 1999, Chapter II, `doi:10.1007/978-3-662-03983-0`.

## Tags

discrete valuation ring, Abhyankar's lemma, Kummer cover, tamely ramified cover,
residual branch exponent
-/

public section

/-! ### Unit-scaled uniformizer power injectivity -/

namespace PaperLib.Units

section CancelCommMonoidWithZero

variable {R : Type*} [CommMonoidWithZero R] [IsCancelMulZero R]

/-- For a unit `u` and a nonzero non-unit `π` in a cancellative commutative monoid with zero,
`u.val * π ^ m = u.val * π ^ n` holds if and only if `m = n`. -/
theorem mul_pow_eq_iff_of_not_isUnit (u : Rˣ) {π : R} (hπ0 : π ≠ 0) (hπu : ¬ IsUnit π)
    (m n : ℕ) : u.val * π ^ m = u.val * π ^ n ↔ m = n := by
  rw [u.isUnit.mul_right_inj, pow_inj_of_not_isUnit hπu hπ0]

/-- For a unit `u` and an irreducible element `π` in a cancellative commutative monoid with zero,
`u.val * π ^ m = u.val * π ^ n` holds if and only if `m = n`. -/
theorem mul_pow_eq_iff_of_irreducible (u : Rˣ) {π : R} (hπ : Irreducible π) (m n : ℕ) :
    u.val * π ^ m = u.val * π ^ n ↔ m = n :=
  mul_pow_eq_iff_of_not_isUnit u hπ.ne_zero hπ.not_isUnit m n

end CancelCommMonoidWithZero

end PaperLib.Units

/-! ### Residual branch exponent, Abhyankar degree pairs, and Kummer branch identities -/

namespace PaperLib.Algebra

/-- Residual special-fiber branch exponent `e / Nat.gcd e (N * a)` after pulling back a local
branch equation `Z ^ e = u * t ^ a` along a degree-`N` ramified substitution `t = τ ^ N`. -/
@[expose] def residualBranchExponent (e a N : ℕ) : ℕ :=
  e / Nat.gcd e (N * a)

/-- Definitional unfolding of `PaperLib.Algebra.residualBranchExponent`. -/
lemma residualBranchExponent_def (e a N : ℕ) :
    residualBranchExponent e a N = e / Nat.gcd e (N * a) :=
  rfl

/-- The residual branch exponent vanishes when the branch multiplicity `e` is `0`. -/
@[simp, grind =]
lemma residualBranchExponent_zero_left (a N : ℕ) : residualBranchExponent 0 a N = 0 := by
  simp [residualBranchExponent_def]

/-- The residual branch exponent is `1` when the branch multiplicity `e` is `1`. -/
@[simp, grind =]
lemma residualBranchExponent_one_left (a N : ℕ) : residualBranchExponent 1 a N = 1 := by
  simp [residualBranchExponent_def]

/-- When the branch valuation exponent `a` vanishes and `0 < e`, the residual branch exponent
equals `1`. -/
lemma residualBranchExponent_zero_middle {e : ℕ} (he : 0 < e) (N : ℕ) :
    residualBranchExponent e 0 N = 1 := by
  simp [residualBranchExponent_def, Nat.div_self he]

/-- Whenever `0 < e`, `residualBranchExponent e a N` is strictly positive. -/
theorem residualBranchExponent_pos {e : ℕ} (he : 0 < e) (a N : ℕ) :
    0 < residualBranchExponent e a N :=
  Nat.div_pos (Nat.le_of_dvd he (Nat.gcd_dvd_left e (N * a)))
    (Nat.gcd_pos_of_pos_left (N * a) he)

/-- For `0 < e`, `residualBranchExponent e a N = 1` holds if and only if `e ∣ N * a`. -/
theorem residualBranchExponent_eq_one_iff {e : ℕ} (he : 0 < e) (a N : ℕ) :
    residualBranchExponent e a N = 1 ↔ e ∣ N * a := by
  constructor
  · intro h
    have heq : e = Nat.gcd e (N * a) := by
      have hmul := Nat.div_mul_cancel (Nat.gcd_dvd_left e (N * a))
      rw [← residualBranchExponent_def, h, one_mul] at hmul
      exact hmul.symm
    rw [heq]
    exact Nat.gcd_dvd_right e (N * a)
  · intro hdvd
    rw [residualBranchExponent_def, Nat.gcd_eq_left hdvd]
    exact Nat.div_self he

/-- Mixin asserting that `(e, N)` is an Abhyankar degree pair: `0 < e`, `0 < N`, and `e ∣ N`. -/
class IsAbhyankarDegree (e N : ℕ) : Prop where
  /-- Positive branch multiplicity `0 < e`. -/
  branch_pos : 0 < e
  /-- Positive base-change ramification degree `0 < N`. -/
  degree_pos : 0 < N
  /-- Divisibility `e ∣ N`. -/
  dvd_degree : e ∣ N

/-- Characterization of `IsAbhyankarDegree e N` in terms of positivity and divisibility. -/
theorem isAbhyankarDegree_iff (e N : ℕ) :
    IsAbhyankarDegree e N ↔ 0 < e ∧ 0 < N ∧ e ∣ N :=
  ⟨fun h ↦ ⟨h.branch_pos, h.degree_pos, h.dvd_degree⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- For every `0 < e`, `(e, e)` is an Abhyankar degree pair. -/
theorem isAbhyankarDegree_self {e : ℕ} (he : 0 < e) : IsAbhyankarDegree e e :=
  ⟨he, he, dvd_rfl⟩

/-- Tower stability: if `(e, N)` is an Abhyankar degree pair and `0 < m`, then `(e, m * N)` is an
Abhyankar degree pair. -/
theorem IsAbhyankarDegree.mul_left {e N m : ℕ} (h : IsAbhyankarDegree e N) (hm : 0 < m) :
    IsAbhyankarDegree e (m * N) :=
  ⟨h.branch_pos, Nat.mul_pos hm h.degree_pos, dvd_mul_of_dvd_right h.dvd_degree m⟩

/-- Every Abhyankar degree pair `(e, N)` satisfies `e ≤ N`. -/
theorem IsAbhyankarDegree.le {e N : ℕ} (h : IsAbhyankarDegree e N) : e ≤ N :=
  Nat.le_of_dvd h.degree_pos h.dvd_degree

/-- For every Abhyankar degree pair `(e, N)`, the quotient `N / e` is strictly positive. -/
theorem IsAbhyankarDegree.div_pos {e N : ℕ} (h : IsAbhyankarDegree e N) : 0 < N / e :=
  Nat.div_pos h.le h.branch_pos

/-- For every Abhyankar degree pair `(e, N)` and `a : ℕ`, `e ∣ N * a`. -/
theorem IsAbhyankarDegree.dvd_mul_right {e N : ℕ} (h : IsAbhyankarDegree e N) (a : ℕ) :
    e ∣ N * a :=
  dvd_mul_of_dvd_left h.dvd_degree a

/-- Under `IsAbhyankarDegree e N`, `residualBranchExponent e a N = 1` for every `a : ℕ`. -/
theorem residualBranchExponent_eq_one_of_isAbhyankarDegree {e N : ℕ} (h : IsAbhyankarDegree e N)
    (a : ℕ) : residualBranchExponent e a N = 1 :=
  (residualBranchExponent_eq_one_iff h.branch_pos a N).mpr (h.dvd_mul_right a)

/-- Positive non-vacuity example: `(3, 6)` is an Abhyankar degree pair. -/
theorem isAbhyankarDegree_three_six : IsAbhyankarDegree 3 6 :=
  ⟨by decide, by decide, ⟨2, rfl⟩⟩

/-- Negative non-tautology example: `(3, 4)` is not an Abhyankar degree pair. -/
theorem not_isAbhyankarDegree_three_four : ¬ IsAbhyankarDegree 3 4 := by
  rw [isAbhyankarDegree_iff]
  decide

/-- When `e ∤ N * a` (at `(e, a, N) = (3, 2, 4)`), `residualBranchExponent 3 2 4 ≠ 1`. -/
theorem residualBranchExponent_three_two_four_ne_one :
    residualBranchExponent 3 2 4 ≠ 1 := by
  decide

/-- Whenever `e ∣ N`, `(τ ^ N) ^ a = (τ ^ ((N / e) * a)) ^ e` in any monoid `S`. -/
theorem uniformizer_pow_eq_of_dvd {S : Type*} [Monoid S] {e N : ℕ} (hdvd : e ∣ N) (a : ℕ)
    (τ : S) : (τ ^ N) ^ a = (τ ^ ((N / e) * a)) ^ e := by
  rw [← pow_mul, ← pow_mul]
  conv_lhs => rw [← Nat.mul_div_cancel' hdvd]
  congr 1
  ring

/-- Kummer branch difference factorization along `φ : R →+* S` with `e ∣ N` and `φ t = τ ^ N`:
`(w * τ ^ ((N / e) * a)) ^ e - φ u * φ (t ^ a) = (w ^ e - φ u) * (τ ^ N) ^ a`. -/
theorem kummer_branch_sub_eq {R S : Type*} [CommSemiring R] [CommRing S] (φ : R →+* S) {t u : R}
    {τ w : S} {e a N : ℕ} (hdvd : e ∣ N) (ht : φ t = τ ^ N) :
    (w * τ ^ ((N / e) * a)) ^ e - φ u * φ (t ^ a) =
      (w ^ e - φ u) * (τ ^ N) ^ a := by
  rw [map_pow, ht, mul_pow, ← uniformizer_pow_eq_of_dvd hdvd a τ, sub_mul]

/-- Exact Kummer branch cancellation in a cancellative commutative ring `S` without zero divisors:
if `e ∣ N`, `φ t = τ ^ N`, and `τ ≠ 0`, then
`(w * τ ^ ((N / e) * a)) ^ e = φ u * φ (t ^ a) ↔ w ^ e = φ u`. -/
theorem kummer_branch_eq_iff {R S : Type*} [CommRing R] [CommRing S] [IsCancelMulZero S]
    (φ : R →+* S) {t u : R} {τ w : S} {e a N : ℕ} (hdvd : e ∣ N) (ht : φ t = τ ^ N)
    (hτ : τ ≠ 0) :
    (w * τ ^ ((N / e) * a)) ^ e = φ u * φ (t ^ a) ↔ w ^ e = φ u := by
  rw [← sub_eq_zero, kummer_branch_sub_eq φ hdvd ht, mul_eq_zero,
    or_iff_left (pow_ne_zero a (pow_ne_zero N hτ)), sub_eq_zero]

/-- Unit preservation under Kummer root extraction: if `S` has no zero divisors, `0 < e`,
`e ∣ N`, `φ t = τ ^ N` with `τ ≠ 0`, `u : Rˣ`, and
`(w * τ ^ ((N / e) * a)) ^ e = φ u.val * φ (t ^ a)`, then `IsUnit w`. -/
theorem isUnit_of_kummer_branch_eq {R S : Type*} [CommRing R] [CommRing S] [IsCancelMulZero S]
    (φ : R →+* S) {t : R} {u : Rˣ} {τ w : S} {e a N : ℕ} (he : 0 < e) (hdvd : e ∣ N)
    (ht : φ t = τ ^ N) (hτ : τ ≠ 0)
    (hbranch : (w * τ ^ ((N / e) * a)) ^ e = φ u.val * φ (t ^ a)) : IsUnit w := by
  have hwe : w ^ e = φ u.val := (kummer_branch_eq_iff φ hdvd ht hτ).mp hbranch
  have hu : IsUnit (w ^ e) := hwe ▸ u.isUnit.map φ
  exact (isUnit_pow_iff he.ne').mp hu

end PaperLib.Algebra

/-! ### Nontriviality and Kummer normalization on `TauCeti.standardTameCover` -/

namespace PaperLib.StandardTameCover

open Polynomial TauCeti

/-- Over any nontrivial commutative ring `R` and for any `f : R` and `0 < e`, the standard root
cover `TauCeti.standardTameCover R f e = R[Z] / ⟨Z ^ e - f⟩` is nontrivial. -/
theorem nontrivial_standardTameCover {R : Type*} [CommRing R] [Nontrivial R] (f : R) {e : ℕ}
    (he : 0 < e) : Nontrivial (standardTameCover R f e) := by
  obtain ⟨_, hrank⟩ := standardTameCover_free R f e he
  exact Module.nontrivial_of_finrank_pos (hrank ▸ he)

/-- Concrete polynomial example: the cubic root cover `ℤ[X][Z] / ⟨Z ^ 3 + X ^ 2⟩` is nontrivial. -/
theorem nontrivial_polynomial_standardTameCover :
    Nontrivial (standardTameCover ℤ[X] (-X ^ 2) 3) :=
  nontrivial_standardTameCover (-X ^ 2) (by decide : 0 < 3)

/-- Vanishing of the Kummer relator `X ^ e - C (u * t ^ a)` at `τ ^ ((N / e) * a) * root` inside
`TauCeti.standardTameCover S (φ u) e` when `e ∣ N` and `φ t = τ ^ N`. -/
theorem eval₂_X_pow_sub_C_kummerNormalization {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {t u : R} {τ : S} {e a N : ℕ} (hdvd : e ∣ N) (ht : φ t = τ ^ N) :
    (X ^ e - C (u * t ^ a)).eval₂ ((AdjoinRoot.of (X ^ e - C (φ u))).comp φ)
      (algebraMap S (standardTameCover S (φ u) e) (τ ^ ((N / e) * a)) *
        AdjoinRoot.root (X ^ e - C (φ u))) = 0 := by
  rw [eval₂_sub, eval₂_X_pow, eval₂_C, RingHom.comp_apply, mul_pow,
    AdjoinRoot.root_X_pow_sub_C_pow, AdjoinRoot.algebraMap_eq, ← map_pow,
    ← PaperLib.Algebra.uniformizer_pow_eq_of_dvd hdvd a τ, ← ht, ← map_pow, ← map_mul, ← map_mul,
    mul_comm, sub_self]

/-- Canonical Kummer normalization ring homomorphism
`R[Z] / ⟨Z ^ e - u * t ^ a⟩ →+* S[W] / ⟨W ^ e - φ u⟩` induced by `φ : R →+* S` when `e ∣ N` and
`φ t = τ ^ N`, restricting to `φ` on `R` and mapping `Z̄ ↦ τ ^ ((N / e) * a) * W̄`. -/
@[expose]
noncomputable def standardTameCoverKummerNormalizationHom {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {t u : R} {τ : S} {e a N : ℕ} (hdvd : e ∣ N) (ht : φ t = τ ^ N) :
    standardTameCover R (u * t ^ a) e →+* standardTameCover S (φ u) e :=
  AdjoinRoot.lift ((AdjoinRoot.of (X ^ e - C (φ u))).comp φ)
    (algebraMap S (standardTameCover S (φ u) e) (τ ^ ((N / e) * a)) *
      AdjoinRoot.root (X ^ e - C (φ u)))
    (eval₂_X_pow_sub_C_kummerNormalization φ hdvd ht)

/-- Definitional unfolding of
`PaperLib.StandardTameCover.standardTameCoverKummerNormalizationHom`. -/
lemma standardTameCoverKummerNormalizationHom_def {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {t u : R} {τ : S} {e a N : ℕ} (hdvd : e ∣ N) (ht : φ t = τ ^ N) :
    standardTameCoverKummerNormalizationHom φ hdvd ht =
      AdjoinRoot.lift ((AdjoinRoot.of (X ^ e - C (φ u))).comp φ)
        (algebraMap S (standardTameCover S (φ u) e) (τ ^ ((N / e) * a)) *
          AdjoinRoot.root (X ^ e - C (φ u)))
        (eval₂_X_pow_sub_C_kummerNormalization φ hdvd ht) :=
  rfl

/-- Action of `standardTameCoverKummerNormalizationHom` on elements `AdjoinRoot.of _ r`. -/
@[simp, grind =]
theorem standardTameCoverKummerNormalizationHom_of {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {t u : R} {τ : S} {e a N : ℕ} (hdvd : e ∣ N) (ht : φ t = τ ^ N) (r : R) :
    standardTameCoverKummerNormalizationHom φ hdvd ht
        (AdjoinRoot.of (X ^ e - C (u * t ^ a)) r) =
      AdjoinRoot.of (X ^ e - C (φ u)) (φ r) := by
  rw [standardTameCoverKummerNormalizationHom_def, AdjoinRoot.lift_of, RingHom.comp_apply]

/-- `standardTameCoverKummerNormalizationHom` restricts on `R` to `φ`. -/
theorem standardTameCoverKummerNormalizationHom_algebraMap {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {t u : R} {τ : S} {e a N : ℕ} (hdvd : e ∣ N) (ht : φ t = τ ^ N) (r : R) :
    standardTameCoverKummerNormalizationHom φ hdvd ht
        (algebraMap R (standardTameCover R (u * t ^ a) e) r) =
      algebraMap S (standardTameCover S (φ u) e) (φ r) := by
  rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.algebraMap_eq,
    standardTameCoverKummerNormalizationHom_of]

/-- Action of `standardTameCoverKummerNormalizationHom` on the canonical root. -/
@[simp, grind =]
theorem standardTameCoverKummerNormalizationHom_root {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {t u : R} {τ : S} {e a N : ℕ} (hdvd : e ∣ N) (ht : φ t = τ ^ N) :
    standardTameCoverKummerNormalizationHom φ hdvd ht
        (AdjoinRoot.root (X ^ e - C (u * t ^ a))) =
      algebraMap S (standardTameCover S (φ u) e) (τ ^ ((N / e) * a)) *
        AdjoinRoot.root (X ^ e - C (φ u)) := by
  rw [standardTameCoverKummerNormalizationHom_def, AdjoinRoot.lift_root]

/-- Uniqueness of the Kummer normalization homomorphism: any ring homomorphism
`ψ : standardTameCover R (u * t ^ a) e →+* standardTameCover S (φ u) e` agreeing with `φ` on `R`
and sending the canonical root to `τ ^ ((N / e) * a) * root` equals
`standardTameCoverKummerNormalizationHom φ hdvd ht`. -/
theorem standardTameCoverKummerNormalizationHom_unique {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {t u : R} {τ : S} {e a N : ℕ} (hdvd : e ∣ N) (ht : φ t = τ ^ N)
    (ψ : standardTameCover R (u * t ^ a) e →+* standardTameCover S (φ u) e)
    (h_of : ∀ r : R,
      ψ (algebraMap R (standardTameCover R (u * t ^ a) e) r) =
        algebraMap S (standardTameCover S (φ u) e) (φ r))
    (h_root :
      ψ (AdjoinRoot.root (X ^ e - C (u * t ^ a))) =
        algebraMap S (standardTameCover S (φ u) e) (τ ^ ((N / e) * a)) *
          AdjoinRoot.root (X ^ e - C (φ u))) :
    ψ = standardTameCoverKummerNormalizationHom φ hdvd ht := by
  refine AdjoinRoot.ringHom_ext (RingHom.ext fun r ↦ ?_)
    (h_root.trans (standardTameCoverKummerNormalizationHom_root φ hdvd ht).symm)
  simpa [RingHom.comp_apply] using h_of r

end PaperLib.StandardTameCover

end
