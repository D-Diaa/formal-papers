module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.BaseChange

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.CategoryTheory.Limits.Lattice
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Ordered.HomotopyEquiv
import TauCeti.RingTheory.Flat.Extensions
import TauCeti.RingTheory.Flat.Pi

/-!
# Frobenius–Vandermonde Determinant Identity and Flat Čech Nakayama Descent

This module provides two (under standard Lean axioms) algebraic and homological tools used in
characteristic-zero
Fujita vanishing:

1. **Hankel-trace discriminant and Frobenius–Vandermonde identity**:
   For a commutative ring `A`, `n : ℕ`, a polynomial `P : Polynomial A`, and `p : ℕ`, we define
   the Frobenius power matrix `frobPowerMatrix P p`, the Hankel trace matrix `hankelTraceMatrix P`,
   and the Hankel discriminant `hankelDiscriminant P`. We prove base-change compatibility,
   nonvanishing of `hankelDiscriminant P` for separable monic polynomials over a field, the
   characteristic-`p` determinant identity
   `(frobPowerMatrix P p).det = (hankelDiscriminant P) ^ ((p - 1) / 2)` for every odd prime `p`,
   power-reduction and adjugate identities for roots of `P`, and weighted homogeneity in a
   `ℕ`-graded ring `GradedRing 𝒜`.
2. **Bounded-above flat complex Nakayama lemma and ordered Čech cohomology base-change bridge**:
   For a bounded-above cochain complex of flat modules over a local ring with finite cohomology,
   vanishing of positive-degree cohomology after base change to the residue field implies vanishing
   of positive-degree cohomology of the complex itself. Combining this with the ordered Čech
   complex homotopy equivalence and flat base change yields vanishing of higher cohomology on the
   generic fibre from vanishing on a single closed fibre.

## Main declarations

* `AlgebraicGeometry.frobPowerMatrix`, `AlgebraicGeometry.hankelTraceMatrix`,
  `AlgebraicGeometry.hankelDiscriminant`
* `AlgebraicGeometry.frobPowerMatrix_map`, `AlgebraicGeometry.hankelTraceMatrix_map`,
  `AlgebraicGeometry.hankelDiscriminant_map`
* `AlgebraicGeometry.hankelDiscriminant_ne_zero_of_separable`
* `AlgebraicGeometry.det_frobPowerMatrix_eq_hankelDiscriminant_pow`
* `AlgebraicGeometry.aeval_pow_mul_eq_sum_frobPowerMatrix`,
  `AlgebraicGeometry.det_frobPowerMatrix_mul_pow_eq_sum_adjugate`
* `AlgebraicGeometry.det_mem_graded_of_weighted`,
  `AlgebraicGeometry.adjugate_mem_graded_of_weighted`,
  `AlgebraicGeometry.modByMonic_X_pow_coeff_mem_graded`,
  `AlgebraicGeometry.frobPowerMatrix_mem_graded`,
  `AlgebraicGeometry.hankelDiscriminant_mem_graded`,
  `AlgebraicGeometry.adjugate_frobPowerMatrix_mem_graded`
* `AlgebraicGeometry.subsingleton_homology_of_extendScalars_residueField`
* `AlgebraicGeometry.subsingleton_cohomology_pullback_of_fiber_subsingleton`
-/

public section

noncomputable section

open Polynomial Matrix CategoryTheory Limits Opposite TensorProduct
open scoped ChangeOfRings
open TauCeti.CategoryTheory
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open AlgebraicGeometry.Scheme.Modules (sectionsBasePresheafFunctor homologyCechComplexLinearEquiv)

universe u

namespace AlgebraicGeometry

/-! ### Part 1: Hankel-trace discriminant & Frobenius–Vandermonde identity -/

section FrobeniusVandermondeDefs

/-- The `n × n` matrix whose `(i, j)`-entry is the coefficient of `X ^ j` in
`X ^ (i * p) %ₘ P`. -/
def frobPowerMatrix {A : Type*} [CommRing A] {n : ℕ} (P : Polynomial A) (p : ℕ) :
    Matrix (Fin n) (Fin n) A :=
  Matrix.of fun i j ↦ (Polynomial.X ^ (i.1 * p) %ₘ P).coeff j.1

/-- The `(i, j)`-entry of `frobPowerMatrix P p`. -/
@[simp]
theorem frobPowerMatrix_apply {A : Type*} [CommRing A] {n : ℕ} (P : Polynomial A) (p : ℕ)
    (i j : Fin n) :
    frobPowerMatrix (n := n) P p i j = (Polynomial.X ^ (i.1 * p) %ₘ P).coeff j.1 := by
  rw [frobPowerMatrix, Matrix.of_apply]

/-- The `n × n` Hankel trace matrix of `P`, whose `(i, j)`-entry is the trace
`∑ k, (X ^ (i + j + k) %ₘ P).coeff k` of multiplication by `X ^ (i + j)` modulo `P`. -/
def hankelTraceMatrix {A : Type*} [CommRing A] {n : ℕ} (P : Polynomial A) :
    Matrix (Fin n) (Fin n) A :=
  Matrix.of fun i j ↦ ∑ k : Fin n, (Polynomial.X ^ (i.1 + j.1 + k.1) %ₘ P).coeff k.1

/-- The `(i, j)`-entry of `hankelTraceMatrix P`. -/
@[simp]
theorem hankelTraceMatrix_apply {A : Type*} [CommRing A] {n : ℕ} (P : Polynomial A)
    (i j : Fin n) :
    hankelTraceMatrix (n := n) P i j =
      ∑ k : Fin n, (Polynomial.X ^ (i.1 + j.1 + k.1) %ₘ P).coeff k.1 := by
  rw [hankelTraceMatrix, Matrix.of_apply]

/-- The Hankel discriminant of `P`, defined as the determinant of `hankelTraceMatrix P`. -/
def hankelDiscriminant {A : Type*} [CommRing A] {n : ℕ} (P : Polynomial A) : A :=
  (hankelTraceMatrix (n := n) P).det

/-- The Hankel discriminant equals the determinant of `hankelTraceMatrix P`. -/
@[simp]
theorem hankelDiscriminant_eq_det {A : Type*} [CommRing A] {n : ℕ} (P : Polynomial A) :
    hankelDiscriminant (n := n) P = (hankelTraceMatrix (n := n) P).det := by
  rw [hankelDiscriminant]

/-- Base change commutes with `frobPowerMatrix` for monic polynomials. -/
theorem frobPowerMatrix_map {A B : Type*} [CommRing A] [CommRing B] {n : ℕ} {P : Polynomial A}
    (hP : P.Monic) (f : A →+* B) (p : ℕ) :
    f.mapMatrix (frobPowerMatrix (n := n) P p) = frobPowerMatrix (n := n) (P.map f) p := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, frobPowerMatrix_apply,
    ← Polynomial.coeff_map, Polynomial.map_modByMonic f hP, Polynomial.map_pow, Polynomial.map_X]

/-- Base change commutes with `hankelTraceMatrix` for monic polynomials. -/
theorem hankelTraceMatrix_map {A B : Type*} [CommRing A] [CommRing B] {n : ℕ} {P : Polynomial A}
    (hP : P.Monic) (f : A →+* B) :
    f.mapMatrix (hankelTraceMatrix (n := n) P) = hankelTraceMatrix (n := n) (P.map f) := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, hankelTraceMatrix_apply, map_sum,
    ← Polynomial.coeff_map, Polynomial.map_modByMonic f hP, Polynomial.map_pow, Polynomial.map_X]

/-- Base change commutes with `hankelDiscriminant` for monic polynomials. -/
theorem hankelDiscriminant_map {A B : Type*} [CommRing A] [CommRing B] {n : ℕ} {P : Polynomial A}
    (hP : P.Monic) (f : A →+* B) :
    f (hankelDiscriminant (n := n) P) = hankelDiscriminant (n := n) (P.map f) := by
  rw [hankelDiscriminant, hankelDiscriminant, ← hankelTraceMatrix_map (n := n) hP f,
    RingHom.map_det]

end FrobeniusVandermondeDefs

section FrobeniusVandermondeProofs

/-- Coefficient of a finite sum of polynomials. -/
private lemma coeff_finset_sum {A ι : Type*} [CommRing A] (s : Finset ι) (f : ι → Polynomial A)
    (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  simp

/-- Any polynomial of degree strictly less than `n` expands as a finite sum over `Fin n`. -/
private lemma eq_sum_fin_of_degree_lt {A : Type*} [CommRing A] {n : ℕ} {q : Polynomial A}
    (hq : q.degree < n) :
    q = ∑ j : Fin n, Polynomial.C (q.coeff j.1) * Polynomial.X ^ j.1 := by
  ext k
  rw [coeff_finset_sum]
  by_cases hk : k < n
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hj
      have hne : k ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  · have hzero : q.coeff k = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt (hq.trans_le (Nat.cast_le.mpr (not_lt.mp hk)))
    rw [hzero]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : k ≠ j.1 := fun h ↦ hk (h.symm ▸ j.2)
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]

/-- Every monic polynomial of degree `n` equals `X ^ n + ∑ j : Fin n, C (coeff j) * X ^ j`. -/
private lemma monic_eq_X_pow_add_sum_fin {A : Type*} [CommRing A] {n : ℕ} {P : Polynomial A}
    (hP : P.Monic) (hn : P.natDegree = n) :
    P = Polynomial.X ^ n + ∑ j : Fin n, Polynomial.C (P.coeff j.1) * Polynomial.X ^ j.1 := by
  nontriviality A
  ext k
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, coeff_finset_sum]
  rcases lt_trichotomy k n with hk | rfl | hk
  · rw [ite_eq_right_iff.mpr fun h ↦ (ne_of_lt hk h).elim, zero_add,
      Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hj
      have hne : k ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  · rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    have hlead : P.coeff k = 1 := hn ▸ hP.coeff_natDegree
    have hsum : ∑ j : Fin k, (Polynomial.C (P.coeff j.1) * Polynomial.X ^ j.1).coeff k = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : k ≠ j.1 := ne_of_gt j.2
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
    rw [hlead, hsum, add_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ (ne_of_gt hk h).elim, zero_add,
      Polynomial.coeff_eq_zero_of_natDegree_lt (hn.symm ▸ hk)]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : k ≠ j.1 := ne_of_gt (j.2.trans hk)
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]

/-- Evaluating a power of a root `θ` of a monic polynomial `P` via reduction modulo `P`. -/
private lemma aeval_pow_eq_sum_modByMonic {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    {n : ℕ} {P : Polynomial A} (hP : P.Monic) (hn : P.natDegree = n)
    {θ : B} (hθ : Polynomial.aeval θ P = 0) (m : ℕ) :
    θ ^ m = ∑ j : Fin n, algebraMap A B ((Polynomial.X ^ m %ₘ P).coeff j.1) * θ ^ j.1 := by
  by_cases hA : Subsingleton A
  · have _ : Subsingleton B := RingHom.codomain_trivial (algebraMap A B)
    exact Subsingleton.elim _ _
  · have _ : Nontrivial A := not_subsingleton_iff_nontrivial.mp hA
    have hdeg : (Polynomial.X ^ m %ₘ P).degree < n := by
      have hlt := Polynomial.degree_modByMonic_lt (Polynomial.X ^ m) hP
      rwa [Polynomial.degree_eq_natDegree hP.ne_zero, hn] at hlt
    have hexp := eq_sum_fin_of_degree_lt hdeg
    have hdiv := Polynomial.modByMonic_add_div (Polynomial.X ^ m) P
    have heval := congrArg (Polynomial.aeval θ) hdiv
    simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, hθ, zero_mul, add_zero] at heval
    rw [← heval]
    conv_lhs => rw [hexp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]

/-- For a root `θ` of a monic degree-`n` polynomial `P`, the `p`-th powers `θ ^ (i * p)` expand in
terms of `1, θ, ..., θ ^ (n - 1)` via `frobPowerMatrix P p`. -/
theorem aeval_pow_mul_eq_sum_frobPowerMatrix {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    {n : ℕ} {P : Polynomial A} (hP : P.Monic) (hn : P.natDegree = n)
    {θ : B} (hθ : Polynomial.aeval θ P = 0) (p : ℕ) :
    ∀ i : Fin n,
      θ ^ (i.1 * p) =
        ∑ j : Fin n, algebraMap A B (frobPowerMatrix (n := n) P p i j) * θ ^ j.1 :=
  fun i ↦ aeval_pow_eq_sum_modByMonic hP hn hθ (i.1 * p)

/-- Cramer-adjugate identity expressing `det(frobPowerMatrix P p) * θ ^ j` as an `A`-linear
combination of the Frobenius powers `θ ^ (i * p)`. -/
theorem det_frobPowerMatrix_mul_pow_eq_sum_adjugate {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] {n : ℕ} {P : Polynomial A} (hP : P.Monic) (hn : P.natDegree = n)
    {θ : B} (hθ : Polynomial.aeval θ P = 0) (p : ℕ) :
    ∀ j : Fin n,
      algebraMap A B ((frobPowerMatrix (n := n) P p).det) * θ ^ j.1 =
        ∑ i : Fin n,
          algebraMap A B ((frobPowerMatrix (n := n) P p).adjugate j i) * θ ^ (i.1 * p) := by
  intro j
  set M := frobPowerMatrix (n := n) P p
  have hstep :
      ∑ i : Fin n, algebraMap A B (M.adjugate j i) * θ ^ (i.1 * p) =
        ∑ i : Fin n, ∑ k : Fin n,
          algebraMap A B (M.adjugate j i * M i k) * θ ^ k.1 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [aeval_pow_mul_eq_sum_frobPowerMatrix hP hn hθ p i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, mul_assoc]
  rw [hstep, Finset.sum_comm]
  have hrow :
      ∑ k : Fin n, ∑ i : Fin n, algebraMap A B (M.adjugate j i * M i k) * θ ^ k.1 =
        ∑ k : Fin n, algebraMap A B ((M.adjugate * M) j k) * θ ^ k.1 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_mul, ← map_sum, Matrix.mul_apply]
  rw [hrow, Matrix.adjugate_mul]
  rw [Finset.sum_eq_single j]
  · simp [Matrix.smul_apply]
  · intro k _ hkj
    simp [Matrix.smul_apply, Ne.symm hkj]
  · intro hmem
    exact (hmem (Finset.mem_univ j)).elim

/-- Evaluation version of `aeval_pow_eq_sum_modByMonic` over a commutative ring. -/
private lemma eval_pow_eq_sum_modByMonic {K : Type*} [CommRing K] {n : ℕ} {P : Polynomial K}
    (hP : P.Monic) (hn : P.natDegree = n) {a : K} (ha : P.eval a = 0) (m : ℕ) :
    a ^ m = ∑ j : Fin n, (Polynomial.X ^ m %ₘ P).coeff j.1 * a ^ j.1 := by
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
    aeval_pow_eq_sum_modByMonic (A := K) (B := K) hP hn
      (by simpa [Polynomial.aeval_def] using ha) m

/-- Matrix of multiplication by `f` modulo `P` in the power basis `1, X, ..., X ^ (n - 1)`. -/
private def mulModMatrix {K : Type*} [CommRing K] {n : ℕ} (P f : Polynomial K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun j k ↦ ((f * Polynomial.X ^ j.1) %ₘ P).coeff k.1

private lemma mulModMatrix_apply {K : Type*} [CommRing K] {n : ℕ} (P f : Polynomial K)
    (j k : Fin n) :
    mulModMatrix (n := n) P f j k = ((f * Polynomial.X ^ j.1) %ₘ P).coeff k.1 :=
  rfl

/-- `f * (h %ₘ P) %ₘ P = (f * h) %ₘ P` for monic `P`. -/
private lemma mul_modByMonic_modByMonic {K : Type*} [CommRing K] {P : Polynomial K}
    (hP : P.Monic) (f h : Polynomial K) :
    (f * (h %ₘ P)) %ₘ P = (f * h) %ₘ P := by
  have h1 : f * h = f * (h %ₘ P) + P * (f * (h /ₘ P)) := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div h P]
    ring
  have hzero : (P * (f * (h /ₘ P))) %ₘ P = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hP).mpr (dvd_mul_right P _)
  rw [h1, Polynomial.add_modByMonic, hzero, add_zero]

/-- `modByMonic` distributes over finite sums. -/
private lemma sum_modByMonic {K ι : Type*} [CommRing K] (s : Finset ι) (f : ι → Polynomial K)
    (P : Polynomial K) :
    (∑ i ∈ s, f i) %ₘ P = ∑ i ∈ s, (f i %ₘ P) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_modByMonic, ih]

/-- Multiplicativity of `mulModMatrix` for monic `P` of degree `n`. -/
private lemma mulModMatrix_mul {K : Type*} [Field K] {n : ℕ} {P : Polynomial K}
    (hP : P.Monic) (hn : P.natDegree = n) (f g : Polynomial K) :
    mulModMatrix (n := n) P g * mulModMatrix (n := n) P f = mulModMatrix (n := n) P (f * g) := by
  ext j k
  rw [Matrix.mul_apply, mulModMatrix_apply]
  have hdeg : ((g * Polynomial.X ^ j.1) %ₘ P).degree < n := by
    have hlt := Polynomial.degree_modByMonic_lt (g * Polynomial.X ^ j.1) hP
    rwa [Polynomial.degree_eq_natDegree hP.ne_zero, hn] at hlt
  have hexp := eq_sum_fin_of_degree_lt hdeg
  have hmod : (f * ((g * Polynomial.X ^ j.1) %ₘ P)) %ₘ P =
      ∑ l : Fin n,
        Polynomial.C (((g * Polynomial.X ^ j.1) %ₘ P).coeff l.1) *
          ((f * Polynomial.X ^ l.1) %ₘ P) := by
    conv_lhs => rw [hexp, Finset.mul_sum]
    rw [sum_modByMonic]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hmul : f * (Polynomial.C (((g * Polynomial.X ^ j.1) %ₘ P).coeff l.1) *
        Polynomial.X ^ l.1) =
        (((g * Polynomial.X ^ j.1) %ₘ P).coeff l.1) • (f * Polynomial.X ^ l.1) := by
      rw [Polynomial.smul_eq_C_mul]
      ring
    rw [hmul, Polynomial.smul_modByMonic, Polynomial.smul_eq_C_mul]
  have hcoeff := congrArg (fun q : Polynomial K ↦ q.coeff k.1) hmod
  rw [mul_modByMonic_modByMonic hP, ← mul_assoc, coeff_finset_sum] at hcoeff
  rw [hcoeff]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp [mulModMatrix_apply, Polynomial.coeff_C_mul]

/-- If a monic polynomial `P : K[X]` of degree `n` over a field `K` has `n` distinct roots
`α : Fin n → K`, then `hankelTraceMatrix P = (vandermonde α)ᵀ * vandermonde α`. -/
private lemma hankelTraceMatrix_eq_vandermonde_transpose_mul {K : Type*} [Field K] {n : ℕ}
    {P : Polynomial K} (hP : P.Monic) (hn : P.natDegree = n)
    {α : Fin n → K} (hinj : Function.Injective α) (hroots : ∀ r : Fin n, P.eval (α r) = 0) :
    hankelTraceMatrix (n := n) P = (Matrix.vandermonde α)ᵀ * Matrix.vandermonde α := by
  let V := Matrix.vandermonde α
  have hdet : IsUnit Vᵀ.det := by
    rw [Matrix.det_transpose, isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
    exact hinj
  have hinv : Vᵀ⁻¹ * Vᵀ = 1 := Matrix.nonsing_inv_mul Vᵀ hdet
  have hinv' : Vᵀ * Vᵀ⁻¹ = 1 := Matrix.mul_nonsing_inv Vᵀ hdet
  ext i j
  rw [hankelTraceMatrix_apply, Matrix.vandermonde_transpose_mul_vandermonde]
  let m : ℕ := i.1 + j.1
  let T : Matrix (Fin n) (Fin n) K := mulModMatrix (n := n) P (Polynomial.X ^ m)
  let D : Matrix (Fin n) (Fin n) K := Matrix.diagonal fun r ↦ α r ^ m
  have hTV : T * Vᵀ = Vᵀ * D := by
    ext l r
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hlhs : ∑ k : Fin n, T l k * Vᵀ k r = α r ^ (m + l.1) := by
      have hev := eval_pow_eq_sum_modByMonic hP hn (hroots r) (m + l.1)
      rw [hev]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [T, mulModMatrix_apply, V, Matrix.vandermonde_apply, pow_add]
    have hrhs : ∑ k : Fin n, Vᵀ l k * D k r = α r ^ (m + l.1) := by
      rw [Finset.sum_eq_single r]
      · simp [D, V, Matrix.vandermonde_apply, pow_add, mul_comm]
      · intro k _ hkr
        simp [D, hkr]
      · intro hmem
        exact (hmem (Finset.mem_univ r)).elim
    exact hlhs.trans hrhs.symm
  have hT_eq : T = (Vᵀ * D) * Vᵀ⁻¹ := by
    rw [← hTV, Matrix.mul_assoc, hinv', Matrix.mul_one]
  have htrace : T.trace = ∑ r : Fin n, α r ^ m := by
    rw [hT_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hinv, Matrix.one_mul,
      Matrix.trace_diagonal]
  have hT_trace : T.trace = ∑ k : Fin n, (Polynomial.X ^ (i.1 + j.1 + k.1) %ₘ P).coeff k.1 := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [T, mulModMatrix_apply, m, pow_add]
  rw [← hT_trace, htrace]

/-- Under `n` distinct roots `α : Fin n → K`,
`hankelDiscriminant P = (det (vandermonde α)) ^ 2`. -/
private lemma hankelDiscriminant_eq_det_vandermonde_sq {K : Type*} [Field K] {n : ℕ}
    {P : Polynomial K} (hP : P.Monic) (hn : P.natDegree = n)
    {α : Fin n → K} (hinj : Function.Injective α) (hroots : ∀ r : Fin n, P.eval (α r) = 0) :
    hankelDiscriminant (n := n) P = (Matrix.vandermonde α).det ^ 2 := by
  rw [hankelDiscriminant, hankelTraceMatrix_eq_vandermonde_transpose_mul hP hn hinj hroots,
    Matrix.det_mul, Matrix.det_transpose, sq]

/-- Under `n` distinct roots `α : Fin n → K`, the Frobenius power matrix transforms
`(vandermonde α)ᵀ` to `(vandermonde (α · ^ p))ᵀ`. -/
private lemma frobPowerMatrix_mul_vandermonde_transpose {K : Type*} [CommRing K] {n : ℕ}
    {P : Polynomial K} (hP : P.Monic) (hn : P.natDegree = n)
    {α : Fin n → K} (hroots : ∀ r : Fin n, P.eval (α r) = 0) (p : ℕ) :
    frobPowerMatrix (n := n) P p * (Matrix.vandermonde α)ᵀ =
      (Matrix.vandermonde fun r ↦ α r ^ p)ᵀ := by
  ext i r
  rw [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vandermonde_apply, ← pow_mul, mul_comm]
  rw [eval_pow_eq_sum_modByMonic hP hn (hroots r) (i.1 * p)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.vandermonde_apply]

/-- Indexing the distinct roots of a polynomial with `Q.roots.Nodup` and `Q.roots.card = n`. -/
private lemma exists_injective_roots_of_nodup_card {K : Type*} [Field K] {n : ℕ}
    {Q : Polynomial K} (hQ0 : Q ≠ 0) (hnodup : Q.roots.Nodup) (hcard : Q.roots.card = n) :
    ∃ α : Fin n → K, Function.Injective α ∧ ∀ r : Fin n, Q.eval (α r) = 0 := by
  let L := Q.roots.toList
  have hlen : L.length = n := by
    rw [Multiset.length_toList, hcard]
  have hLnodup : L.Nodup := by
    rwa [← Multiset.coe_nodup, Multiset.coe_toList]
  refine ⟨fun r ↦ L[r.1]'(hlen.symm ▸ r.2), ?_, ?_⟩
  · intro r s hrs
    have hidx := (List.Nodup.getElem_inj_iff hLnodup).mp hrs
    exact Fin.ext hidx
  · intro r
    have hmem : L[r.1]'(hlen.symm ▸ r.2) ∈ Q.roots :=
      Multiset.mem_toList.mp (List.getElem_mem _)
    exact (Polynomial.mem_roots hQ0).mp hmem

/-- The Hankel discriminant of a separable monic polynomial over a field is nonzero. -/
theorem hankelDiscriminant_ne_zero_of_separable {K : Type*} [Field K] {n : ℕ}
    {P : Polynomial K} (hP : P.Monic) (hn : P.natDegree = n) (hsep : P.Separable) :
    hankelDiscriminant (n := n) P ≠ 0 := by
  let L := P.SplittingField
  let f : K →+* L := algebraMap K L
  intro hzero
  have hQzero : hankelDiscriminant (n := n) (P.map f) = 0 := by
    rw [← hankelDiscriminant_map (n := n) hP f, hzero, map_zero]
  set Q := P.map f
  have hQmon : Q.Monic := hP.map f
  have hQdeg : Q.natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective f.injective, hn]
  have hQsplits : Q.Splits := Polynomial.SplittingField.splits P
  have hQsep : Q.Separable := hsep.map
  have hcard : Q.roots.card = n := by
    rw [← hQsplits.natDegree_eq_card_roots, hQdeg]
  obtain ⟨α, hinj, hroots⟩ :=
    exists_injective_roots_of_nodup_card hQmon.ne_zero (Polynomial.nodup_roots hQsep) hcard
  rw [hankelDiscriminant_eq_det_vandermonde_sq hQmon hQdeg hinj hroots] at hQzero
  exact (Matrix.det_vandermonde_ne_zero_iff.mpr hinj) (sq_eq_zero_iff.mp hQzero)

/-- If `(X - C a) ^ 2` divides a monic polynomial `Q` of degree `n` over a field `K`, then its
Hankel discriminant vanishes. -/
private lemma hankelDiscriminant_eq_zero_of_sq_dvd {K : Type*} [Field K] {n : ℕ}
    {Q : Polynomial K} (hQ : Q.Monic) (hn : Q.natDegree = n)
    {a : K} (hdvd : (Polynomial.X - Polynomial.C a) ^ 2 ∣ Q) :
    hankelDiscriminant (n := n) Q = 0 := by
  obtain ⟨R, hQR⟩ := hdvd
  let S : Polynomial K := (Polynomial.X - Polynomial.C a) * R
  have hQS : Q = (Polynomial.X - Polynomial.C a) * S := by
    rw [hQR, sq, mul_assoc]
  have hS0 : S ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hQS
    exact hQ.ne_zero hQS
  have hSdeg : S.natDegree < n := by
    have hmul := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hS0
    rw [← hQS, hn, Polynomial.natDegree_X_sub_C] at hmul
    omega
  have hS_lt_deg : S.degree < n := by
    rw [Polynomial.degree_eq_natDegree hS0]
    exact Nat.cast_lt.mpr hSdeg
  have hSexp := eq_sum_fin_of_degree_lt hS_lt_deg
  let v : Fin n → K := fun j ↦ S.coeff j.1
  have hv0 : v ≠ 0 := by
    intro hv
    have hc : S.coeff S.natDegree = 0 := congrFun hv ⟨S.natDegree, hSdeg⟩
    exact hS0 (Polynomial.leadingCoeff_eq_zero.mp hc)
  have hmulVec : (hankelTraceMatrix (n := n) Q).mulVec v = 0 := by
    ext i
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
    have hsum :
        ∑ j : Fin n, hankelTraceMatrix (n := n) Q i j * v j =
          (mulModMatrix (n := n) Q (S * Polynomial.X ^ i.1)).trace := by
      simp_rw [hankelTraceMatrix_apply, Finset.sum_mul]
      rw [Finset.sum_comm, Matrix.trace]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.diag_apply, mulModMatrix_apply]
      have hpoly :
          (S * Polynomial.X ^ i.1 * Polynomial.X ^ k.1) %ₘ Q =
            ∑ j : Fin n,
              Polynomial.C (S.coeff j.1) * (Polynomial.X ^ (i.1 + j.1 + k.1) %ₘ Q) := by
        conv_lhs => rw [hSexp, Finset.sum_mul, Finset.sum_mul]
        rw [sum_modByMonic]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hterm : Polynomial.C (S.coeff j.1) * Polynomial.X ^ j.1 *
            Polynomial.X ^ i.1 * Polynomial.X ^ k.1 =
            S.coeff j.1 • Polynomial.X ^ (i.1 + j.1 + k.1) := by
          rw [Polynomial.smul_eq_C_mul]
          have hpow : Polynomial.X ^ j.1 * Polynomial.X ^ i.1 * Polynomial.X ^ k.1 =
              (Polynomial.X : Polynomial K) ^ (i.1 + j.1 + k.1) := by
            rw [← pow_add, ← pow_add]
            congr 1
            omega
          rw [mul_assoc, mul_assoc, ← mul_assoc (Polynomial.X ^ j.1), hpow]
        rw [hterm, Polynomial.smul_modByMonic, Polynomial.smul_eq_C_mul]
      rw [hpoly, coeff_finset_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [v, mul_comm]
    rw [hsum]
    have hnilp : IsNilpotent (mulModMatrix (n := n) Q (S * Polynomial.X ^ i.1)) := by
      refine ⟨2, ?_⟩
      rw [sq, mulModMatrix_mul hQ hn]
      ext l m
      rw [mulModMatrix_apply, Matrix.zero_apply]
      have hdvd2 :
          Q ∣ S * Polynomial.X ^ i.1 * (S * Polynomial.X ^ i.1) * Polynomial.X ^ l.1 := by
        refine ⟨R * Polynomial.X ^ i.1 * Polynomial.X ^ i.1 * Polynomial.X ^ l.1, ?_⟩
        rw [hQR]
        simp only [S]
        ring
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hQ).mpr hdvd2, Polynomial.coeff_zero]
    exact IsNilpotent.eq_zero (Matrix.isNilpotent_trace_of_isNilpotent hnilp)
  by_contra hdet
  have hinv := Matrix.eq_zero_of_mulVec_eq_zero hdet hmulVec
  exact hv0 hinv

/-- Universal characteristic-`p` Frobenius–Vandermonde determinant identity: for any commutative
ring `A` of odd prime characteristic `p` and any monic polynomial `P : A[X]` of degree `n`,
`(frobPowerMatrix P p).det = (hankelDiscriminant P) ^ ((p - 1) / 2)`. -/
theorem det_frobPowerMatrix_eq_hankelDiscriminant_pow {A : Type*} [CommRing A] {n p : ℕ}
    [Fact p.Prime] [CharP A p] (hp2 : p ≠ 2) {P : Polynomial A}
    (hP : P.Monic) (hn : P.natDegree = n) :
    (frobPowerMatrix (n := n) P p).det = (hankelDiscriminant (n := n) P) ^ ((p - 1) / 2) := by
  classical
  let U := MvPolynomial (Fin n) (ZMod p)
  let P_univ : Polynomial U :=
    Polynomial.X ^ n + ∑ j : Fin n, Polynomial.C (MvPolynomial.X j) * Polynomial.X ^ j.1
  have hP_univ_deg : (∑ j : Fin n, Polynomial.C (MvPolynomial.X j) *
      (Polynomial.X : Polynomial U) ^ j.1).degree < (n : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun j _ ↦ ?_
    refine (Polynomial.degree_C_mul_X_pow_le j.1 (MvPolynomial.X j)).trans_lt ?_
    exact Nat.cast_lt.mpr j.2
  have hP_univ_monic : P_univ.Monic := by
    refine (Polynomial.monic_X_pow n).add_of_left ?_
    rwa [Polynomial.degree_X_pow]
  have hP_univ_natDeg : P_univ.natDegree = n := by
    have hdeg : P_univ.degree = n := by
      rw [Polynomial.degree_add_eq_left_of_degree_lt]
      · exact Polynomial.degree_X_pow n
      · rwa [Polynomial.degree_X_pow]
    exact Polynomial.natDegree_eq_of_degree_eq_some hdeg
  -- Embed `U` into `K := AlgebraicClosure (FractionRing U)` of characteristic `p`.
  let K := AlgebraicClosure (FractionRing U)
  let ι : U →+* K := (algebraMap (FractionRing U) K).comp (algebraMap U (FractionRing U))
  have hι : Function.Injective ι :=
    (algebraMap (FractionRing U) K).injective.comp (IsFractionRing.injective U (FractionRing U))
  have _ : CharP K p := charP_of_injective_ringHom hι p
  -- Specialize `P_univ` to a separable polynomial in `K` to see `hankelDiscriminant P_univ ≠ 0`.
  let β : Fin n → K := fun r ↦ Infinite.natEmbedding K r.1
  have hβ : Function.Injective β := fun r s h ↦
    Fin.ext ((Infinite.natEmbedding K).injective h)
  let Q₀ : Polynomial K := ∏ r : Fin n, (Polynomial.X - Polynomial.C (β r))
  have hQ₀_monic : Q₀.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun r _ ↦ Polynomial.monic_X_sub_C (β r)
  have hQ₀_deg : Q₀.natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun r _ ↦ Polynomial.monic_X_sub_C (β r)]
    simp
  have hQ₀_roots : ∀ r : Fin n, Q₀.eval (β r) = 0 := fun r ↦ by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp)
  have hQ₀_disc : hankelDiscriminant (n := n) Q₀ ≠ 0 := by
    rw [hankelDiscriminant_eq_det_vandermonde_sq hQ₀_monic hQ₀_deg hβ hQ₀_roots]
    exact pow_ne_zero 2 (Matrix.det_vandermonde_ne_zero_iff.mpr hβ)
  let φ : U →+* K :=
    MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl p) K) fun j ↦ Q₀.coeff j.1
  have hP_univ_map_φ : P_univ.map φ = Q₀ := by
    rw [monic_eq_X_pow_add_sum_fin hQ₀_monic hQ₀_deg]
    simp only [P_univ, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    congr 2
    exact MvPolynomial.eval₂Hom_X' _ _ j
  have hdisc_univ_ne : hankelDiscriminant (n := n) P_univ ≠ 0 := by
    intro h0
    have h1 := hankelDiscriminant_map (n := n) hP_univ_monic φ
    rw [h0, map_zero, hP_univ_map_φ] at h1
    exact hQ₀_disc h1.symm
  -- Hence `P_K := P_univ.map ι` splits into `n` distinct roots in `K`.
  let P_K : Polynomial K := P_univ.map ι
  have hP_K_monic : P_K.Monic := hP_univ_monic.map ι
  have hP_K_deg : P_K.natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective hι, hP_univ_natDeg]
  have hP_K_disc_ne : hankelDiscriminant (n := n) P_K ≠ 0 := by
    rw [← hankelDiscriminant_map (n := n) hP_univ_monic ι]
    exact fun h ↦ hdisc_univ_ne (hι (h.trans (map_zero ι).symm))
  have hP_K_splits : P_K.Splits := IsAlgClosed.splits P_K
  have hP_K_card : P_K.roots.card = n := by
    rw [← hP_K_splits.natDegree_eq_card_roots, hP_K_deg]
  have hP_K_nodup : P_K.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro a
    by_contra hlt
    have h2 : 2 ≤ P_K.roots.count a := by omega
    have hle : Multiset.replicate 2 a ≤ P_K.roots := Multiset.le_count_iff_replicate_le.mp h2
    have hdvd : (Polynomial.X - Polynomial.C a) ^ 2 ∣ P_K := by
      have h1 := Multiset.prod_dvd_prod_of_le
        (Multiset.map_le_map (f := fun x : K ↦ Polynomial.X - Polynomial.C x) hle)
      have h2' : ((Multiset.replicate 2 a).map fun x ↦ Polynomial.X - Polynomial.C x).prod =
          (Polynomial.X - Polynomial.C a) ^ 2 := by
        simp [sq]
      rw [h2'] at h1
      exact h1.trans P_K.prod_multiset_X_sub_C_dvd
    exact hP_K_disc_ne (hankelDiscriminant_eq_zero_of_sq_dvd hP_K_monic hP_K_deg hdvd)
  obtain ⟨α, hα_inj, hα_roots⟩ :=
    exists_injective_roots_of_nodup_card hP_K_monic.ne_zero hP_K_nodup hP_K_card
  -- Compute `det (frobPowerMatrix P_K p)` in `K` using `sub_pow_char`.
  have hmul_det :
      (frobPowerMatrix (n := n) P_K p).det * (Matrix.vandermonde α).det =
        (Matrix.vandermonde α).det ^ p := by
    have hmat := frobPowerMatrix_mul_vandermonde_transpose hP_K_monic hP_K_deg hα_roots p
    have hdet := congrArg Matrix.det hmat
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_transpose] at hdet
    rw [hdet, Matrix.det_vandermonde, Matrix.det_vandermonde]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact (sub_pow_char (α j) (α i)).symm
  have hdet_V_ne : (Matrix.vandermonde α).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hα_inj
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 1 ≤ p := hp_prime.one_le
  have htwo_mul : 2 * ((p - 1) / 2) = p - 1 := by
    have hodd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left hp2
    omega
  have hdet_K :
      (frobPowerMatrix (n := n) P_K p).det = (hankelDiscriminant (n := n) P_K) ^ ((p - 1) / 2) := by
    have hcancel :
        (frobPowerMatrix (n := n) P_K p).det = (Matrix.vandermonde α).det ^ (p - 1) := by
      apply mul_right_cancel₀ hdet_V_ne
      rw [hmul_det, ← pow_succ, Nat.sub_add_cancel hp_pos]
    rw [hcancel, hankelDiscriminant_eq_det_vandermonde_sq hP_K_monic hP_K_deg hα_inj hα_roots,
      ← pow_mul, htwo_mul]
  -- Pull back along `ι : U →+* K` and specialize to `P : A[X]`.
  have hdet_univ :
      (frobPowerMatrix (n := n) P_univ p).det =
        (hankelDiscriminant (n := n) P_univ) ^ ((p - 1) / 2) := by
    apply hι
    rw [RingHom.map_det, frobPowerMatrix_map hP_univ_monic ι p, map_pow,
      hankelDiscriminant_map (n := n) hP_univ_monic ι]
    exact hdet_K
  let ψ : U →+* A := MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl p) A) fun j ↦ P.coeff j.1
  have hP_univ_map_ψ : P_univ.map ψ = P := by
    rw [monic_eq_X_pow_add_sum_fin hP hn]
    simp only [P_univ, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    congr 2
    exact MvPolynomial.eval₂Hom_X' _ _ j
  have hres := congrArg ψ hdet_univ
  rw [RingHom.map_det, frobPowerMatrix_map hP_univ_monic ψ p, map_pow,
    hankelDiscriminant_map (n := n) hP_univ_monic ψ, hP_univ_map_ψ] at hres
  exact hres

end FrobeniusVandermondeProofs

section WeightedGraded

variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℕ → σ} [GradedRing 𝒜]

/-- Weighted homogeneity of the determinant of a matrix over an `ℕ`-graded ring. -/
theorem det_mem_graded_of_weighted {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (a b : Fin n → ℕ)
    (hM : ∀ i j, (b j ≤ a i → M i j ∈ 𝒜 (a i - b j)) ∧ (a i < b j → M i j = 0)) :
    (∑ j, b j ≤ ∑ i, a i → M.det ∈ 𝒜 ((∑ i, a i) - ∑ j, b j)) ∧
      (∑ i, a i < ∑ j, b j → M.det = 0) := by
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (∑ j, b j ≤ ∑ i, a i →
        (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, M (σ i) i ∈
          𝒜 ((∑ i, a i) - ∑ j, b j)) ∧
      (∑ i, a i < ∑ j, b j →
        (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, M (σ i) i = 0) := by
    intro τ
    by_cases hall : ∀ i : Fin n, b i ≤ a (τ i)
    · have hsum_a : ∑ i : Fin n, a (τ i) = ∑ i : Fin n, a i := Equiv.sum_comp τ a
      have hle : ∑ j : Fin n, b j ≤ ∑ i : Fin n, a i := by
        rw [← hsum_a]
        exact Finset.sum_le_sum fun i _ ↦ hall i
      refine ⟨fun _ ↦ ?_, fun hlt ↦ (not_lt.mpr hle hlt).elim⟩
      have hdeg : ∑ i : Fin n, (a (τ i) - b i) = (∑ i : Fin n, a i) - ∑ j : Fin n, b j := by
        rw [← hsum_a, ← Finset.sum_tsub_distrib _ fun i _ ↦ hall i]
      have hprod :
          ∏ i : Fin n, M (τ i) i ∈ 𝒜 ((∑ i : Fin n, a i) - ∑ j : Fin n, b j) := by
        rw [← hdeg]
        exact SetLike.prod_mem_graded 𝒜 _ _ fun i _ ↦ (hM (τ i) i).1 (hall i)
      exact zsmul_mem hprod _
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      have hzero : ∏ i : Fin n, M (τ i) i = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) ((hM (τ i₀) i₀).2 hi₀)
      rw [hzero, smul_zero]
      exact ⟨fun _ ↦ zero_mem _, fun _ ↦ rfl⟩
  rw [Matrix.det_apply]
  refine ⟨fun hle ↦ sum_mem fun τ _ ↦ ?_, fun hlt ↦ Finset.sum_eq_zero fun τ _ ↦ ?_⟩
  · simpa [Units.smul_def] using (hterm τ).1 hle
  · simpa [Units.smul_def] using (hterm τ).2 hlt

/-- Weighted homogeneity of the adjugate matrix over an `ℕ`-graded ring. -/
theorem adjugate_mem_graded_of_weighted {n : ℕ} (M : Matrix (Fin n) (Fin n) A)
    (a b : Fin n → ℕ)
    (hM : ∀ i j, (b j ≤ a i → M i j ∈ 𝒜 (a i - b j)) ∧ (a i < b j → M i j = 0)) :
    ∀ j k : Fin n,
      (a k + ∑ i, b i ≤ b j + ∑ i, a i →
        M.adjugate j k ∈ 𝒜 (b j + ∑ i, a i - (a k + ∑ i, b i))) ∧
      (b j + ∑ i, a i < a k + ∑ i, b i → M.adjugate j k = 0) := by
  intro j k
  classical
  let M' : Matrix (Fin n) (Fin n) A := M.updateRow k (Pi.single j 1)
  let a' : Fin n → ℕ := Function.update a k (b j)
  have hM' : ∀ i l,
      (b l ≤ a' i → M' i l ∈ 𝒜 (a' i - b l)) ∧ (a' i < b l → M' i l = 0) := by
    intro i l
    by_cases hik : i = k
    · subst hik
      simp only [M', a', Matrix.updateRow_self, Function.update_self]
      by_cases hlj : l = j
      · subst hlj
        simp only [Pi.single_eq_same, Nat.sub_self, lt_irrefl, IsEmpty.forall_iff, and_true]
        exact fun _ ↦ SetLike.one_mem_graded 𝒜
      · simp [Pi.single_eq_of_ne hlj, zero_mem]
    · simp only [M', a', Matrix.updateRow_ne hik, Function.update_of_ne hik]
      exact hM i l
  have hsum_a' : ∑ i : Fin n, a' i + a k = b j + ∑ i : Fin n, a i := by
    have h1 : ∑ i : Fin n, a' i = b j + ∑ i ∈ Finset.univ.erase k, a i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      simp only [a', Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
    have h2 : a k + ∑ i ∈ Finset.univ.erase k, a i = ∑ i : Fin n, a i :=
      Finset.add_sum_erase _ _ (Finset.mem_univ k)
    omega
  have hdet := det_mem_graded_of_weighted (𝒜 := 𝒜) M' a' b hM'
  rw [Matrix.adjugate_apply]
  refine ⟨fun hle ↦ ?_, fun hlt ↦ ?_⟩
  · have hle' : ∑ l, b l ≤ ∑ i, a' i := by omega
    have hsub : (∑ i, a' i) - ∑ l, b l = b j + ∑ i, a i - (a k + ∑ i, b i) := by omega
    rw [← hsub]
    exact hdet.1 hle'
  · exact hdet.2 (by omega)

/-- Step recurrence `X ^ (m + 1) %ₘ P = X * (X ^ m %ₘ P) - C ((X ^ m %ₘ P).coeff (n - 1)) * P`
for a monic polynomial `P` of positive degree `n`. -/
private lemma modByMonic_X_pow_succ {n : ℕ} (hn0 : 0 < n) {P : Polynomial A}
    (hP : P.Monic) (hn : P.natDegree = n) (m : ℕ) :
    Polynomial.X ^ (m + 1) %ₘ P =
      Polynomial.X * (Polynomial.X ^ m %ₘ P) -
        Polynomial.C ((Polynomial.X ^ m %ₘ P).coeff (n - 1)) * P := by
  nontriviality A
  set r := Polynomial.X ^ m %ₘ P
  set q := Polynomial.X * r - Polynomial.C (r.coeff (n - 1)) * P
  have hr_deg : r.degree < n := by
    have hlt := Polynomial.degree_modByMonic_lt (Polynomial.X ^ m) hP
    rwa [Polynomial.degree_eq_natDegree hP.ne_zero, hn] at hlt
  have hq_deg : q.degree < P.degree := by
    rw [Polynomial.degree_eq_natDegree hP.ne_zero, hn, Polynomial.degree_lt_iff_coeff_zero]
    intro k hk
    simp only [q, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    rcases eq_or_lt_of_le hk with rfl | hgt
    · cases n with
      | zero => omega
      | succ n' =>
        have hlead : P.coeff (n' + 1) = 1 := by
          rw [← hn]
          exact hP.coeff_natDegree
        simp [hlead]
    · have hk1 : n ≤ k - 1 := by omega
      have hP0 : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hn.symm ▸ hgt)
      cases k with
      | zero => omega
      | succ k' =>
        have hr0 : r.coeff k' = 0 :=
          Polynomial.coeff_eq_zero_of_degree_lt (hr_deg.trans_le (Nat.cast_le.mpr (by omega)))
        simp [hr0, hP0]
  have hident :
      q + P * (Polynomial.X * (Polynomial.X ^ m /ₘ P) + Polynomial.C (r.coeff (n - 1))) =
        Polynomial.X ^ (m + 1) := by
    have hdiv := Polynomial.modByMonic_add_div (Polynomial.X ^ m) P
    have hmul : Polynomial.X * (r + P * (Polynomial.X ^ m /ₘ P)) = Polynomial.X ^ (m + 1) := by
      rw [hdiv, pow_succ']
    calc
      q + P * (Polynomial.X * (Polynomial.X ^ m /ₘ P) + Polynomial.C (r.coeff (n - 1)))
          = Polynomial.X * (r + P * (Polynomial.X ^ m /ₘ P)) := by simp only [q]; ring
      _ = Polynomial.X ^ (m + 1) := hmul
  exact (Polynomial.div_modByMonic_unique
    (Polynomial.X * (Polynomial.X ^ m /ₘ P) + Polynomial.C (r.coeff (n - 1))) q hP
    ⟨hident, hq_deg⟩).2

/-- Weighted homogeneity of the coefficients of `X ^ m %ₘ P` when `P` is monic of weighted degree
`n * e`. -/
theorem modByMonic_X_pow_coeff_mem_graded {n : ℕ} {P : Polynomial A}
    (hP : P.Monic) (hn : P.natDegree = n) (e : ℕ)
    (hdeg : ∀ j < n, P.coeff j ∈ 𝒜 ((n - j) * e)) :
    ∀ (m j : ℕ), j < n →
      (j ≤ m → (Polynomial.X ^ m %ₘ P).coeff j ∈ 𝒜 ((m - j) * e)) ∧
        (m < j → (Polynomial.X ^ m %ₘ P).coeff j = 0) := by
  intro m
  induction m with
  | zero =>
    intro j hj
    by_cases hA : Subsingleton A
    · refine ⟨fun _ ↦ ?_, fun _ ↦ Subsingleton.elim _ _⟩
      rw [Subsingleton.elim ((Polynomial.X ^ 0 %ₘ P).coeff j) 0]
      exact zero_mem _
    · have _ : Nontrivial A := not_subsingleton_iff_nontrivial.mp hA
      have h1deg : (1 : Polynomial A).degree < P.degree := by
        rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hP.ne_zero, hn]
        exact Nat.cast_lt.mpr (Nat.zero_lt_of_lt hj)
      have hmod1 : (Polynomial.X ^ 0 : Polynomial A) %ₘ P = 1 := by
        rw [pow_zero, Polynomial.modByMonic_eq_self_iff hP]
        exact h1deg
      rw [hmod1]
      refine ⟨fun hle ↦ ?_, fun hlt ↦ ?_⟩
      · obtain rfl : j = 0 := Nat.le_zero.mp hle
        simpa using SetLike.one_mem_graded 𝒜
      · simp [Polynomial.coeff_one, ne_of_gt hlt]
  | succ m ih =>
    intro j hj
    have hn0 : 0 < n := Nat.zero_lt_of_lt hj
    rw [modByMonic_X_pow_succ hn0 hP hn m, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    refine ⟨fun hle ↦ ?_, fun hlt ↦ ?_⟩
    · have hfirst :
          (Polynomial.X * (Polynomial.X ^ m %ₘ P)).coeff j ∈ 𝒜 ((m + 1 - j) * e) := by
        cases j with
        | zero =>
          simp [zero_mem]
        | succ j' =>
          rw [Polynomial.coeff_X_mul]
          have h1 := (ih j' (by omega)).1 (by omega)
          simpa [Nat.succ_sub_succ] using h1
      have hsecond :
          (Polynomial.X ^ m %ₘ P).coeff (n - 1) * P.coeff j ∈ 𝒜 ((m + 1 - j) * e) := by
        by_cases hmn : n - 1 ≤ m
        · have h1 := (ih (n - 1) (by omega)).1 hmn
          have h2 := hdeg j hj
          have hmul := SetLike.mul_mem_graded h1 h2
          have hdeg_eq : (m - (n - 1)) * e + (n - j) * e = (m + 1 - j) * e := by
            rw [← Nat.add_mul]
            congr 1
            omega
          rwa [hdeg_eq] at hmul
        · have h0 := (ih (n - 1) (by omega)).2 (by omega)
          rw [h0, zero_mul]
          exact zero_mem _
      exact sub_mem hfirst hsecond
    · have hfirst : (Polynomial.X * (Polynomial.X ^ m %ₘ P)).coeff j = 0 := by
        cases j with
        | zero => omega
        | succ j' =>
          rw [Polynomial.coeff_X_mul]
          exact (ih j' (by omega)).2 (by omega)
      have hsecond : (Polynomial.X ^ m %ₘ P).coeff (n - 1) * P.coeff j = 0 := by
        have h0 := (ih (n - 1) (by omega)).2 (by omega)
        rw [h0, zero_mul]
      rw [hfirst, hsecond, sub_zero]

/-- Weighted homogeneity of the entries of `frobPowerMatrix P p`. -/
theorem frobPowerMatrix_mem_graded {n : ℕ} {P : Polynomial A}
    (hP : P.Monic) (hn : P.natDegree = n) (e : ℕ)
    (hdeg : ∀ j < n, P.coeff j ∈ 𝒜 ((n - j) * e)) (p : ℕ) :
    ∀ i j : Fin n,
      (j.1 * e ≤ i.1 * p * e →
        frobPowerMatrix (n := n) P p i j ∈ 𝒜 (i.1 * p * e - j.1 * e)) ∧
      (i.1 * p * e < j.1 * e → frobPowerMatrix (n := n) P p i j = 0) := by
  intro i j
  have hmod := modByMonic_X_pow_coeff_mem_graded (𝒜 := 𝒜) hP hn e hdeg (i.1 * p) j.1 j.2
  rw [frobPowerMatrix_apply]
  refine ⟨fun hle ↦ ?_, fun hlt ↦ ?_⟩
  · by_cases hij : j.1 ≤ i.1 * p
    · have hsub : (i.1 * p - j.1) * e = i.1 * p * e - j.1 * e := Nat.sub_mul _ _ _
      rw [← hsub]
      exact hmod.1 hij
    · rw [hmod.2 (not_le.mp hij)]
      exact zero_mem _
  · have hij : i.1 * p < j.1 := by
      by_contra h
      exact not_lt.mpr (Nat.mul_le_mul_right e (not_lt.mp h)) hlt
    exact hmod.2 hij

/-- Sum of `i.1` over `Fin n` satisfies `2 * ∑ i : Fin n, i.1 = n * (n - 1)`. -/
private lemma two_mul_sum_fin_val (n : ℕ) :
    2 * ∑ i : Fin n, i.1 = n * (n - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ k), mul_comm]
  exact Finset.sum_range_id_mul_two n

/-- Weighted homogeneity of `hankelDiscriminant P` in degree `n * (n - 1) * e`. -/
theorem hankelDiscriminant_mem_graded {n : ℕ} {P : Polynomial A}
    (hP : P.Monic) (hn : P.natDegree = n) (e : ℕ)
    (hdeg : ∀ j < n, P.coeff j ∈ 𝒜 ((n - j) * e)) :
    hankelDiscriminant (n := n) P ∈ 𝒜 (n * (n - 1) * e) := by
  let a : Fin n → ℕ := fun i ↦ (i.1 + n) * e
  let b : Fin n → ℕ := fun j ↦ (n - j.1) * e
  have hle_ab : ∀ i j : Fin n, b j ≤ a i := fun i j ↦
    Nat.mul_le_mul_right e (by omega)
  have hsub_ab : ∀ i j : Fin n, a i - b j = (i.1 + j.1) * e := fun i j ↦ by
    rw [← Nat.sub_mul]
    congr 1
    have hj : j.1 < n := j.2
    omega
  have hM : ∀ i j : Fin n,
      (b j ≤ a i → hankelTraceMatrix (n := n) P i j ∈ 𝒜 (a i - b j)) ∧
      (a i < b j → hankelTraceMatrix (n := n) P i j = 0) := by
    intro i j
    refine ⟨fun _ ↦ ?_, fun hlt ↦ (not_lt.mpr (hle_ab i j) hlt).elim⟩
    rw [hankelTraceMatrix_apply, hsub_ab i j]
    refine sum_mem fun k _ ↦ ?_
    have hmod := modByMonic_X_pow_coeff_mem_graded (𝒜 := 𝒜) hP hn e hdeg
      (i.1 + j.1 + k.1) k.1 k.2
    have h1 := hmod.1 (by omega)
    simpa [Nat.add_sub_cancel] using h1
  have hsum_le : ∑ j : Fin n, b j ≤ ∑ i : Fin n, a i :=
    Finset.sum_le_sum fun i _ ↦ hle_ab i i
  have hsum_eq : (∑ i : Fin n, a i) - ∑ j : Fin n, b j = n * (n - 1) * e := by
    rw [← Finset.sum_tsub_distrib _ fun i _ ↦ hle_ab i i]
    have h1 : ∑ i : Fin n, (a i - b i) = (2 * ∑ i : Fin n, i.1) * e := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsub_ab i i, two_mul]
    rw [h1, two_mul_sum_fin_val]
  rw [hankelDiscriminant, ← hsum_eq]
  exact (det_mem_graded_of_weighted (𝒜 := 𝒜) (hankelTraceMatrix (n := n) P) a b hM).1 hsum_le

/-- Weighted homogeneity of the adjugate of `frobPowerMatrix P p`. -/
theorem adjugate_frobPowerMatrix_mem_graded {n p : ℕ} (hp : 1 ≤ p) {P : Polynomial A}
    (hP : P.Monic) (hn : P.natDegree = n) (e : ℕ)
    (hdeg : ∀ j < n, P.coeff j ∈ 𝒜 ((n - j) * e)) :
    let D := (n * (n - 1) / 2) * (p - 1) * e
    ∀ j k : Fin n,
      (k.1 * p * e ≤ D + j.1 * e →
        (frobPowerMatrix (n := n) P p).adjugate j k ∈ 𝒜 (D + j.1 * e - k.1 * p * e)) ∧
      (D + j.1 * e < k.1 * p * e → (frobPowerMatrix (n := n) P p).adjugate j k = 0) := by
  intro D j k
  let a : Fin n → ℕ := fun i ↦ i.1 * p * e
  let b : Fin n → ℕ := fun i ↦ i.1 * e
  have hM := frobPowerMatrix_mem_graded (𝒜 := 𝒜) hP hn e hdeg p
  have hS : ∑ i : Fin n, i.1 = n * (n - 1) / 2 := by
    have h2 := two_mul_sum_fin_val n
    omega
  have hsum_a : ∑ i : Fin n, a i = (n * (n - 1) / 2) * p * e := by
    simp only [a, ← Finset.sum_mul, hS]
  have hsum_b : ∑ i : Fin n, b i = (n * (n - 1) / 2) * e := by
    simp only [b, ← Finset.sum_mul, hS]
  have hsum_rel : ∑ i : Fin n, a i = D + ∑ i : Fin n, b i := by
    rw [hsum_a, hsum_b]
    dsimp only [D]
    have hp' : (p - 1) + 1 = p := Nat.sub_add_cancel hp
    calc
      n * (n - 1) / 2 * p * e = n * (n - 1) / 2 * ((p - 1) + 1) * e := by rw [hp']
      _ = n * (n - 1) / 2 * (p - 1) * e + n * (n - 1) / 2 * e := by ring
  have hadj := adjugate_mem_graded_of_weighted (𝒜 := 𝒜)
    (frobPowerMatrix (n := n) P p) a b hM j k
  refine ⟨fun hle ↦ ?_, fun hlt ↦ ?_⟩
  · have hle' : a k + ∑ i, b i ≤ b j + ∑ i, a i := by
      rw [hsum_rel]; dsimp only [a, b]; omega
    have hsub : b j + ∑ i, a i - (a k + ∑ i, b i) = D + j.1 * e - k.1 * p * e := by
      rw [hsum_rel]; dsimp only [a, b]; omega
    rw [← hsub]
    exact hadj.1 hle'
  · refine hadj.2 ?_
    rw [hsum_rel]; dsimp only [a, b]; omega

end WeightedGraded

/-! ### Part 2: Bounded-above flat complex Nakayama lemma & ordered Čech base-change bridge -/

section FlatComplexNakayama

/-- Naturality of `ModuleCat.extendScalarsAlgebraMapIso` with respect to `LinearMap.baseChange`. -/
private lemma extendScalarsAlgebraMapIso_naturality {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] {M N : ModuleCat.{u} R} (f : M ⟶ N) :
    (ModuleCat.extendScalars (algebraMap R S)).map f ≫
        (ModuleCat.extendScalarsAlgebraMapIso N).hom =
      (ModuleCat.extendScalarsAlgebraMapIso M).hom ≫
        ModuleCat.ofHom (f.hom.baseChange S) := by
  rw [← Iso.inv_comp_eq]
  apply ModuleCat.hom_ext
  refine TensorProduct.AlgebraTensorModule.ext fun s m ↦ ?_
  change (ModuleCat.extendScalarsAlgebraMapIso N).hom
      (((ModuleCat.extendScalars (algebraMap R S)).map f)
        ((ModuleCat.extendScalarsAlgebraMapIso M).inv (s ⊗ₜ[R] m))) =
    (f.hom.baseChange S) (s ⊗ₜ[R] m)
  rw [ModuleCat.extendScalarsAlgebraMapIso_inv_tmul, LinearMap.baseChange_tmul]
  exact ModuleCat.extendScalarsAlgebraMapIso_hom_tmul N s (f m)

/-- Helper for `ComplexShape.up ℕ`: `prev (k + 1) = k`. -/
private lemma complexShape_up_prev_succ (k : ℕ) :
    (ComplexShape.up ℕ).prev (k + 1) = k :=
  (ComplexShape.up ℕ).prev_eq' (rfl : (ComplexShape.up ℕ).Rel k (k + 1))

/-- Helper for `ComplexShape.up ℕ`: `next (k + 1) = k + 2`. -/
private lemma complexShape_up_next_succ (k : ℕ) :
    (ComplexShape.up ℕ).next (k + 1) = k + 2 :=
  (ComplexShape.up ℕ).next_eq' (rfl : (ComplexShape.up ℕ).Rel (k + 1) (k + 2))

/-- Exactness of `S.map (extendScalars (algebraMap R B))` implies
`ker (g.lTensor B) ≤ range (f.lTensor B)`. -/
private lemma ker_lTensor_le_range_lTensor_of_subsingleton_homology {R B : Type u} [CommRing R]
    [CommRing B] [Algebra R B] {C : CochainComplex (ModuleCat.{u} R) ℕ} {k : ℕ}
    (hsub : Subsingleton ((((ModuleCat.extendScalars.{u, u, u}
      (algebraMap R B)).mapHomologicalComplex _).obj C).homology (k + 1))) :
    LinearMap.ker ((C.d (k + 1) (k + 2)).hom.lTensor B) ≤
      LinearMap.range ((C.d k (k + 1)).hom.lTensor B) := by
  let F := ModuleCat.extendScalars.{u, u, u} (algebraMap R B)
  let FC := (F.mapHomologicalComplex _).obj C
  have hzero : IsZero (FC.homology (k + 1)) :=
    ModuleCat.isZero_iff_subsingleton.mpr hsub
  have hiso : FC.sc (k + 1) ≅ FC.sc' k (k + 1) (k + 2) :=
    FC.isoSc' k (k + 1) (k + 2) (complexShape_up_prev_succ k) (complexShape_up_next_succ k)
  have hzero' : IsZero (FC.sc' k (k + 1) (k + 2)).homology :=
    hzero.of_iso (ShortComplex.homologyMapIso hiso).symm
  have hexactFC : (FC.sc' k (k + 1) (k + 2)).Exact :=
    (ShortComplex.exact_iff_isZero_homology _).mpr hzero'
  let S' : ShortComplex (ModuleCat.{u} B) :=
    ShortComplex.moduleCatMk ((C.d k (k + 1)).hom.baseChange B)
      ((C.d (k + 1) (k + 2)).hom.baseChange B) (by
        rw [← LinearMap.baseChange_comp]
        have hdd : (C.d (k + 1) (k + 2)).hom.comp (C.d k (k + 1)).hom = 0 := by
          have h := C.d_comp_d k (k + 1) (k + 2)
          exact ModuleCat.hom_ext_iff.mp h
        rw [hdd, LinearMap.baseChange_zero])
  let eSC : FC.sc' k (k + 1) (k + 2) ≅ S' :=
    ShortComplex.isoMk
      (ModuleCat.extendScalarsAlgebraMapIso (C.X k))
      (ModuleCat.extendScalarsAlgebraMapIso (C.X (k + 1)))
      (ModuleCat.extendScalarsAlgebraMapIso (C.X (k + 2)))
      (extendScalarsAlgebraMapIso_naturality (C.d k (k + 1))).symm
      (extendScalarsAlgebraMapIso_naturality (C.d (k + 1) (k + 2))).symm
  have hexactS' : S'.Exact := ShortComplex.exact_of_iso eSC hexactFC
  have hle : LinearMap.ker S'.g.hom ≤ LinearMap.range S'.f.hom :=
    (ShortComplex.moduleCat_exact_iff_ker_sub_range S').mp hexactS'
  intro x hx
  have hx' : x ∈ LinearMap.ker S'.g.hom := by
    rw [LinearMap.mem_ker] at hx
    change ((C.d (k + 1) (k + 2)).hom.baseChange B) x = 0
    rw [LinearMap.baseChange_eq_lTensor]
    exact hx
  obtain ⟨y, hy⟩ := hle hx'
  refine ⟨y, ?_⟩
  change ((C.d k (k + 1)).hom.baseChange B) y = x at hy
  rwa [LinearMap.baseChange_eq_lTensor] at hy

/-- Concrete quotient presentation of `C.homology (k + 1)` as `ker d_{k+1} ⧸ range f'`. -/
private def homologySuccLinearEquiv {A : Type u} [CommRing A]
    (C : CochainComplex (ModuleCat.{u} A) ℕ) (k : ℕ) :
    C.homology (k + 1) ≃ₗ[A]
      (LinearMap.ker (C.d (k + 1) (k + 2)).hom ⧸
        LinearMap.range ((C.sc' k (k + 1) (k + 2)).moduleCatToCycles)) :=
  (ShortComplex.homologyMapIso
      (C.isoSc' k (k + 1) (k + 2)
        (complexShape_up_prev_succ k) (complexShape_up_next_succ k)) ≪≫
    (C.sc' k (k + 1) (k + 2)).moduleCatLeftHomologyData.homologyIso).toLinearEquiv

/-- **Bounded-above flat complex Nakayama lemma.** Let `C` be a cochain complex of flat modules over
a local ring `A` which vanishes in sufficiently high degrees and has finite cohomology in every
degree. If `H ^ q (κ ⊗_A C) = 0` for all `q > 0` where `κ` is the residue field of `A`, then
`H ^ q (C) = 0` for all `q > 0`. -/
theorem subsingleton_homology_of_extendScalars_residueField
    {A : Type u} [CommRing A] [IsLocalRing A]
    (C : CochainComplex (ModuleCat.{u} A) ℕ)
    (hflat : ∀ i, Module.Flat A (C.X i))
    (hbdd : ∃ N : ℕ, ∀ i ≥ N, Subsingleton (C.X i))
    (hfin : ∀ q : ℕ, Module.Finite A (C.homology q))
    (hres : ∀ q : ℕ, 0 < q →
      Subsingleton ((((ModuleCat.extendScalars
        (algebraMap A (IsLocalRing.ResidueField A))).mapHomologicalComplex _).obj C).homology q)) :
    ∀ q : ℕ, 0 < q → Subsingleton (C.homology q) := by
  let κ := IsLocalRing.ResidueField A
  let Z : ∀ m : ℕ, Submodule A (C.X m) := fun m ↦ LinearMap.ker (C.d m (m + 1)).hom
  let I : ∀ m : ℕ, Submodule A (C.X (m + 1)) := fun m ↦ LinearMap.range (C.d m (m + 1)).hom
  have hsub_of_sub :
      ∀ q : ℕ, Subsingleton (C.X q) → Subsingleton (C.homology q) := fun q hq ↦ by
    have hzeroX : IsZero (C.X q) := ModuleCat.isZero_iff_subsingleton.mpr hq
    have hzeroH : IsZero (C.homology q) :=
      ShortComplex.isZero_homology_of_isZero_X₂ (C.sc q) hzeroX
    exact ModuleCat.isZero_iff_subsingleton.mp hzeroH
  have hinv : ∀ k : ℕ,
      (∀ j > k, Subsingleton (C.homology j)) ∧
      (∀ j ≥ k, Module.Flat A (Z j) ∧ Module.Flat A (I j)) := by
    obtain ⟨N, hN⟩ := hbdd
    suffices hdown : ∀ m : ℕ, m ≤ N →
        (∀ j > N - m, Subsingleton (C.homology j)) ∧
        (∀ j ≥ N - m, Module.Flat A (Z j) ∧ Module.Flat A (I j)) by
      intro k
      by_cases hk : k ≤ N
      · have h := hdown (N - k) (Nat.sub_le N k)
        rwa [Nat.sub_sub_self hk] at h
      · have h0 := hdown 0 (Nat.zero_le N)
        rw [Nat.sub_zero] at h0
        exact ⟨fun j hj ↦ h0.1 j (by omega), fun j hj ↦ h0.2 j (by omega)⟩
    intro m
    induction m with
    | zero =>
      intro _
      rw [Nat.sub_zero]
      refine ⟨fun j hj ↦ hsub_of_sub j (hN j (by omega)), fun j hj ↦ ?_⟩
      have _ : Subsingleton (C.X j) := hN j hj
      have _ : Subsingleton (C.X (j + 1)) := hN (j + 1) (by omega)
      have _ : Subsingleton (Z j) := inferInstance
      have _ : Subsingleton (I j) := inferInstance
      exact ⟨inferInstance, inferInstance⟩
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      set k := N - (m + 1)
      have hk1 : k + 1 = N - m := by omega
      rw [← hk1] at hprev
      have hH2 : Subsingleton (C.homology (k + 2)) := hprev.1 (k + 2) (by omega)
      have _ : Module.Flat A (Z (k + 1)) := (hprev.2 (k + 1) (le_refl _)).1
      have _ : Module.Flat A (I (k + 1)) := (hprev.2 (k + 1) (le_refl _)).2
      have _ : Module.Flat A (I (k + 2)) := (hprev.2 (k + 2) (by omega)).2
      have _ : Module.Flat A (C.X k) := hflat k
      have _ : Module.Flat A (C.X (k + 1)) := hflat (k + 1)
      -- From `H^{k+2}(C) = 0`, we have `I (k + 1) = Z (k + 2)`.
      have hI1_eq_Z2 : I (k + 1) = Z (k + 2) := by
        have hsubQ : Subsingleton (Z (k + 2) ⧸
            LinearMap.range (C.sc' (k + 1) (k + 2) (k + 3)).moduleCatToCycles) :=
          (homologySuccLinearEquiv C (k + 1)).toEquiv.subsingleton_congr.mp hH2
        apply le_antisymm
        · rintro _ ⟨x, rfl⟩
          have hdd : (C.d (k + 1) (k + 2) ≫ C.d (k + 2) (k + 3)) x = 0 := by
            rw [C.d_comp_d]; rfl
          exact hdd
        · intro x hx
          have h0 : Submodule.Quotient.mk (p := LinearMap.range
              (C.sc' (k + 1) (k + 2) (k + 3)).moduleCatToCycles) ⟨x, hx⟩ = 0 :=
            Subsingleton.elim _ _
          obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp h0
          exact ⟨y, congrArg Subtype.val hy⟩
      -- Hence `0 → I (k+1) → C^{k+2} → I (k+2) → 0` is exact with flat `I (k+2)`, so
      -- `κ ⊗ I (k+1) → κ ⊗ C^{k+2}` is injective.
      have hexI1 : Function.Exact (I (k + 1)).subtype (C.d (k + 2) (k + 3)).hom.rangeRestrict := by
        rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype]
        exact hI1_eq_Z2.symm
      have hinj_I1 : Function.Injective ((I (k + 1)).subtype.lTensor κ) :=
        LinearMap.lTensor_injective_of_exact_of_flat _
          (C.d (k + 2) (k + 3)).hom.surjective_rangeRestrict
          _ (I (k + 1)).injective_subtype hexI1 κ
      -- Likewise `0 → Z (k+1) → C^{k+1} → I (k+1) → 0` stays exact after `κ ⊗ -`.
      have hexZ1 : Function.Exact (Z (k + 1)).subtype (C.d (k + 1) (k + 2)).hom.rangeRestrict := by
        rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype]
      have hinj_Z1 : Function.Injective ((Z (k + 1)).subtype.lTensor κ) :=
        LinearMap.lTensor_injective_of_exact_of_flat _
          (C.d (k + 1) (k + 2)).hom.surjective_rangeRestrict
          _ (Z (k + 1)).injective_subtype hexZ1 κ
      have hexZ1_κ : Function.Exact ((Z (k + 1)).subtype.lTensor κ)
          ((C.d (k + 1) (k + 2)).hom.rangeRestrict.lTensor κ) :=
        lTensor_exact κ hexZ1 (C.d (k + 1) (k + 2)).hom.surjective_rangeRestrict
      -- Consequently `range (Z (k+1).subtype.lTensor κ) = ker (d_{k+1}.lTensor κ)`.
      have hker_eq : LinearMap.ker ((C.d (k + 1) (k + 2)).hom.lTensor κ) =
          LinearMap.range ((Z (k + 1)).subtype.lTensor κ) := by
        have hcomp : (C.d (k + 1) (k + 2)).hom =
            (I (k + 1)).subtype.comp (C.d (k + 1) (k + 2)).hom.rangeRestrict := rfl
        rw [hcomp, LinearMap.lTensor_comp, LinearMap.ker_comp_of_ker_eq_bot _
          (LinearMap.ker_eq_bot.mpr hinj_I1)]
        exact LinearMap.exact_iff.mp hexZ1_κ
      -- Now `H^{k+1}(κ ⊗ C) = 0` forces `f'.lTensor κ` to be surjective.
      let f' : C.X k →ₗ[A] Z (k + 1) := (C.sc' k (k + 1) (k + 2)).moduleCatToCycles
      have hsurj_f' : Function.Surjective (f'.lTensor κ) := by
        intro x
        have hx_ker : ((Z (k + 1)).subtype.lTensor κ) x ∈
            LinearMap.ker ((C.d (k + 1) (k + 2)).hom.lTensor κ) := by
          rw [hker_eq]
          exact ⟨x, rfl⟩
        have hx_range : ((Z (k + 1)).subtype.lTensor κ) x ∈
            LinearMap.range ((C.d k (k + 1)).hom.lTensor κ) :=
          ker_lTensor_le_range_lTensor_of_subsingleton_homology
            (hres (k + 1) (Nat.succ_pos k)) hx_ker
        obtain ⟨y, hy⟩ := hx_range
        have hf'_comp : (C.d k (k + 1)).hom = (Z (k + 1)).subtype.comp f' := rfl
        rw [hf'_comp, LinearMap.lTensor_comp, LinearMap.comp_apply] at hy
        exact ⟨y, hinj_Z1 hy⟩
      -- By right exactness of `κ ⊗ -`, `κ ⊗ (Z (k+1) ⧸ range f') = 0`.
      have hexQ : Function.Exact f' (LinearMap.range f').mkQ := by
        rw [LinearMap.exact_iff, Submodule.ker_mkQ]
      have hexQ_κ : Function.Exact (f'.lTensor κ) ((LinearMap.range f').mkQ.lTensor κ) :=
        lTensor_exact κ hexQ (Submodule.mkQ_surjective _)
      have hsub_κQ : Subsingleton (κ ⊗[A] (Z (k + 1) ⧸ LinearMap.range f')) := by
        refine subsingleton_iff_forall_eq 0 |>.mpr fun z ↦ ?_
        obtain ⟨w, rfl⟩ := LinearMap.lTensor_surjective κ (Submodule.mkQ_surjective _) z
        obtain ⟨y, rfl⟩ := hsurj_f' w
        exact hexQ_κ.apply_apply_eq_zero y
      -- Apply Nakayama's lemma to the finite `A`-module `Z (k+1) ⧸ range f' ≃ H^{k+1}(C)`.
      have _ : Module.Finite A (Z (k + 1) ⧸ LinearMap.range f') :=
        Module.Finite.equiv (homologySuccLinearEquiv C k)
      have hsubQ : Subsingleton (Z (k + 1) ⧸ LinearMap.range f') :=
        (IsLocalRing.subsingleton_tensorProduct (R := A)).mp hsub_κQ
      have hH1 : Subsingleton (C.homology (k + 1)) :=
        (homologySuccLinearEquiv C k).toEquiv.subsingleton_congr.mpr hsubQ
      -- Deduce `I k = Z (k + 1)`, so `I k` is flat and hence `Z k` is flat.
      have hIk_eq : I k = Z (k + 1) := by
        apply le_antisymm
        · rintro _ ⟨x, rfl⟩
          have hdd : (C.d k (k + 1) ≫ C.d (k + 1) (k + 2)) x = 0 := by
            rw [C.d_comp_d]; rfl
          exact hdd
        · intro x hx
          have h0 : Submodule.Quotient.mk (p := LinearMap.range f') ⟨x, hx⟩ = 0 :=
            Subsingleton.elim _ _
          obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp h0
          exact ⟨y, congrArg Subtype.val hy⟩
      have hflat_Ik : Module.Flat A (I k) := by
        rw [hIk_eq]; infer_instance
      have hflat_Zk : Module.Flat A (Z k) := by
        have hexZk : Function.Exact (Z k).subtype (C.d k (k + 1)).hom.rangeRestrict := by
          rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype]
        exact hexZk.flat_left_of_injective_of_surjective (Z k).injective_subtype
          (C.d k (k + 1)).hom.surjective_rangeRestrict
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with rfl | hjgt
        · exact hH1
        · exact hprev.1 j hjgt
      · rcases eq_or_lt_of_le hj with rfl | hjgt
        · exact ⟨hflat_Zk, hflat_Ik⟩
        · exact hprev.2 j hjgt
  exact (hinv 0).1

/-- Every term of the ordered Čech complex of a presheaf with flat values on nonempty finite
intersections is flat. -/
private lemma flat_strictMonoCechComplexFunctor_obj_X {R : Type u} [CommRing R]
    {α : Type u} [CompleteLattice α] {ι : Type u} [Finite ι] [LinearOrder ι]
    (U : ι → α) (P : αᵒᵖ ⥤ ModuleCat.{u} R)
    (hP : ∀ s : Finset ι, s.Nonempty → Module.Flat R (P.obj (op (s.inf U)))) (n : ℕ) :
    Module.Flat R (((strictMonoCechComplexFunctor U).obj P).X n) := by
  have _ (a : {a : Fin (n + 1) → ι // StrictMono a}) :
      Module.Flat R (P.obj (op (∏ᶜ fun j ↦ U (a.1 j)))) :=
    CompleteLattice.finite_product_of_forall_finset_inf
      (p := fun W ↦ Module.Flat R (P.obj (op W))) U hP a.1
  let e : ((strictMonoCechComplexFunctor U).obj P).X n ≅
      ∏ᶜ fun a : {a : Fin (n + 1) → ι // StrictMono a} ↦
        P.obj (op (∏ᶜ fun j ↦ U (a.1 j))) :=
    (isLimitStrictMonoCechComplexFan U P n).conePointUniqueUpToIso (limit.isLimit _)
  exact Module.Flat.of_linearEquiv
    (e ≪≫ ModuleCat.piIsoPi fun a : {a : Fin (n + 1) → ι // StrictMono a} ↦
      P.obj (op (∏ᶜ fun j ↦ U (a.1 j)))).toLinearEquiv

/-- An injective ring homomorphism from a domain `R` into a field `κ` makes `κ` flat over `R`. -/
private lemma flat_of_injective_field {R κ : Type u} [CommRing R] [IsDomain R] [Field κ]
    [Algebra R κ] (hinj : Function.Injective (algebraMap R κ)) :
    Module.Flat R κ := by
  let K := FractionRing R
  let φ : K →+* κ :=
    IsLocalization.lift (M := nonZeroDivisors R) (g := algebraMap R κ) fun s ↦ by
      rw [isUnit_iff_ne_zero]
      intro h0
      exact nonZeroDivisors.ne_zero s.2 (hinj (h0.trans (map_zero _).symm))
  let _ : Algebra K κ := φ.toAlgebra
  have _ : IsScalarTower R K κ := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap R κ r = φ (algebraMap R K r)
    exact (IsLocalization.lift_eq _ r).symm
  have _ : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  exact Module.Flat.trans R K κ

/-- **Spreading higher cohomology vanishing from a closed fibre to a generic fibre.**
Let `X` be a scheme over a domain `R`, let `M` be a quasi-coherent `𝒪_X`-module with finite
cohomology `H^q(X, M)` over `R`, and let `U` be a finite open cover of `X` with affine nonempty
finite intersections over which `M` has flat `R`-module sections. If `H^q(X_{R/𝔪}, M_{R/𝔪})`
vanishes for all `q > 0` at a maximal ideal `𝔪` of `R`, then `H^q(X_κ, M_κ) = 0` for all
`q > 0` for any field `κ` receiving an injective homomorphism `R ↪ κ`. -/
theorem subsingleton_cohomology_pullback_of_fiber_subsingleton
    {R : Type u} [CommRing R] [IsDomain R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))]
    (M : X.Modules) [M.IsQuasicoherent]
    {ι : Type u} [Finite ι] (U : ι → X.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hcov : ⨆ i, U i = ⊤)
    (hflat : ∀ s : Finset ι, s.Nonempty →
      Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (op (s.inf U))))
    (hfin : ∀ q : ℕ, Module.Finite R (Cohomology M q))
    (𝔪 : Ideal R) [𝔪.IsMaximal]
    {Y₀ : Scheme.{u}} [Y₀.Over (Spec (.of (R ⧸ 𝔪)))] {g₀ : Y₀ ⟶ X}
    (H₀ : IsPullback g₀ (Y₀ ↘ Spec (.of (R ⧸ 𝔪))) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk 𝔪))))
    (h₀ : ∀ q : ℕ, 0 < q →
      Subsingleton (Cohomology ((Scheme.Modules.pullback g₀).obj M) q))
    {κ : Type u} [Field κ] [Algebra R κ] (hinj : Function.Injective (algebraMap R κ))
    {Y : Scheme.{u}} [Y.Over (Spec (.of κ))] {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of κ)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R κ)))) :
    ∀ q : ℕ, 0 < q → Subsingleton (Cohomology ((Scheme.Modules.pullback g).obj M) q) := by
  classical
  -- Equip `ι` with a linear order so we can work with the bounded-above ordered Čech complex.
  let _ : Fintype ι := Fintype.ofFinite ι
  let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let _ : LinearOrder ι := LinearOrder.lift' eι eι.injective
  let P := (sectionsBasePresheafFunctor R).obj M
  let C_full := (cechComplexFunctor U).obj P
  let C₀ := (strictMonoCechComplexFunctor U).obj P
  let heq : HomotopyEquiv C_full C₀ := strictMonoCechComplexHomotopyEquiv U P
  have hflatC₀ : ∀ i, Module.Flat R (C₀.X i) :=
    flat_strictMonoCechComplexFunctor_obj_X U P hflat
  -- Base-change `C₀` to the local ring `A := Localization.AtPrime 𝔪`.
  let A := Localization.AtPrime 𝔪
  let E_A := ModuleCat.extendScalars.{u, u, u} (algebraMap R A)
  let C_A : CochainComplex (ModuleCat.{u} A) ℕ := (E_A.mapHomologicalComplex _).obj C₀
  have _ : Module.Flat R A := IsLocalization.flat A 𝔪.primeCompl
  have _ : PreservesFiniteLimits E_A :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat
      (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have _ : E_A.PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels E_A
  -- (1) Degreewise flatness of `C_A` over `A`.
  have hflatA : ∀ i, Module.Flat A (C_A.X i) := fun i ↦ by
    have _ : Module.Flat R (C₀.X i) := hflatC₀ i
    let e : C_A.X i ≃ₗ[A] (A ⊗[R] C₀.X i) :=
      (ModuleCat.extendScalarsAlgebraMapIso (R := R) (S := A) (C₀.X i)).toLinearEquiv
    exact Module.Flat.of_linearEquiv e
  -- (2) Boundedness above of `C_A`.
  have hbddA : ∃ N : ℕ, ∀ i ≥ N, Subsingleton (C_A.X i) := by
    refine ⟨Nat.card ι, fun i hi ↦ ?_⟩
    have hzero : IsZero (C₀.X i) := isZero_strictMonoCechComplexFunctor_obj_X U hi P
    have _ : Subsingleton (C₀.X i) := ModuleCat.isZero_iff_subsingleton.mp hzero
    exact (ModuleCat.extendScalarsAlgebraMapIso
      (C₀.X i)).toLinearEquiv.toEquiv.subsingleton_congr.mpr inferInstance
  -- (3) Identification `C_A.homology q ≃ₗ[A] A ⊗[R] Cohomology M q` and finiteness over `A`.
  have hhomA : ∀ q : ℕ,
      Nonempty (C_A.homology q ≃ₗ[A] A ⊗[R] Cohomology M q) := fun q ↦ by
    have _ : QuasiIso heq.hom := heq.quasiIso_hom
    have hiso1 : C_A.homology q ≅ E_A.obj (C₀.homology q) := (C₀.sc q).mapHomologyIso E_A
    have hiso2 : C₀.homology q ≅ C_full.homology q :=
      (asIso (HomologicalComplex.homologyMap heq.hom q)).symm
    let eR : C₀.homology q ≃ₗ[R] Cohomology M q :=
      hiso2.toLinearEquiv ≪≫ₗ homologyCechComplexLinearEquiv U hU hcov M q
    exact ⟨hiso1.toLinearEquiv ≪≫ₗ
      (ModuleCat.extendScalarsAlgebraMapIso (C₀.homology q)).toLinearEquiv ≪≫ₗ
      LinearEquiv.baseChange R A _ _ eR⟩
  have hfinA : ∀ q : ℕ, Module.Finite A (C_A.homology q) := fun q ↦ by
    obtain ⟨e⟩ := hhomA q
    have _ : Module.Finite R (Cohomology M q) := hfin q
    exact Module.Finite.equiv e.symm
  -- (4) Positive-degree cohomology of `ResidueField A ⊗_A C_A` vanishes from `h₀`.
  let kA := IsLocalRing.ResidueField A
  let E_kA := ModuleCat.extendScalars.{u, u, u} (algebraMap A kA)
  have hresA : ∀ q : ℕ, 0 < q →
      Subsingleton (((E_kA.mapHomologicalComplex _).obj C_A).homology q) := by
    intro q hq
    let eQuot : (R ⧸ 𝔪) ≃ₐ[R] kA := IsLocalization.AtPrime.equivQuotMaximalIdeal 𝔪 A
    have hcomp_hom :
        (algebraMap A kA).comp (algebraMap R A) =
          eQuot.toRingHom.comp (Ideal.Quotient.mk 𝔪) := by
      ext r
      exact (IsScalarTower.algebraMap_apply R A kA r).symm.trans (eQuot.commutes r).symm
    let E_q := ModuleCat.extendScalars.{u, u, u} (Ideal.Quotient.mk 𝔪)
    let E_e := ModuleCat.extendScalars.{u, u, u} eQuot.toRingHom
    have hisoF : E_A ⋙ E_kA ≅ E_q ⋙ E_e :=
      (ModuleCat.extendScalarsComp (algebraMap R A) (algebraMap A kA)).symm ≪≫
        eqToIso (congrArg ModuleCat.extendScalars hcomp_hom) ≪≫
        ModuleCat.extendScalarsComp (Ideal.Quotient.mk 𝔪) eQuot.toRingHom
    let hisoC : (E_kA.mapHomologicalComplex _).obj C_A ≅
        (E_e.mapHomologicalComplex _).obj ((E_q.mapHomologicalComplex _).obj C₀) :=
      (NatIso.mapHomologicalComplex hisoF _).app C₀
    let _ : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
    let _ : Algebra (R ⧸ 𝔪) kA := eQuot.toRingHom.toAlgebra
    have hflat_e : eQuot.toRingHom.Flat :=
      (RingHom.flat_algebraMap_iff (R := R ⧸ 𝔪) (S := kA)).mpr inferInstance
    have _ : PreservesFiniteLimits E_e :=
      ModuleCat.preservesFiniteLimits_extendScalars_of_flat hflat_e
    have _ : E_e.PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels E_e
    have hHEq : HomotopyEquiv ((E_q.mapHomologicalComplex _).obj C_full)
        ((E_q.mapHomologicalComplex _).obj C₀) :=
      E_q.mapHomotopyEquiv heq
    have _ : QuasiIso hHEq.hom := hHEq.quasiIso_hom
    obtain ⟨eFiber⟩ :=
      nonempty_linearEquiv_homology_extendScalars_cechComplex_cohomology_pullback_of_iSup_eq_top
        (R' := R ⧸ 𝔪) H₀ M U hU hcov q
    have hsubEq : Subsingleton (((E_q.mapHomologicalComplex _).obj C₀).homology q) := by
      have _ : Subsingleton (Cohomology ((Scheme.Modules.pullback g₀).obj M) q) := h₀ q hq
      have hsubFull : Subsingleton (((E_q.mapHomologicalComplex _).obj C_full).homology q) :=
        eFiber.toEquiv.subsingleton_congr.mpr inferInstance
      exact (asIso
        (HomologicalComplex.homologyMap hHEq.hom q)).toLinearEquiv.toEquiv.subsingleton_congr.mp
        hsubFull
    have hzeroEq : IsZero (((E_q.mapHomologicalComplex _).obj C₀).homology q) :=
      ModuleCat.isZero_iff_subsingleton.mpr hsubEq
    have hzeroEe : IsZero (E_e.obj (((E_q.mapHomologicalComplex _).obj C₀).homology q)) :=
      Functor.map_isZero E_e hzeroEq
    have hzeroEeH : IsZero (((E_e.mapHomologicalComplex _).obj
        ((E_q.mapHomologicalComplex _).obj C₀)).homology q) :=
      hzeroEe.of_iso ((((E_q.mapHomologicalComplex _).obj C₀).sc q).mapHomologyIso E_e)
    have hzeroFinal : IsZero (((E_kA.mapHomologicalComplex _).obj C_A).homology q) :=
      hzeroEeH.of_iso (HomologicalComplex.homologyMapIso hisoC q)
    exact ModuleCat.isZero_iff_subsingleton.mp hzeroFinal
  -- Apply Part 2.1 to deduce `A ⊗_R H^q(X, M) = 0` for all `q > 0`.
  have hvanishA : ∀ q : ℕ, 0 < q → Subsingleton (C_A.homology q) :=
    subsingleton_homology_of_extendScalars_residueField C_A hflatA hbddA hfinA hresA
  -- Lift `R ↪ κ` through `A = Localization.AtPrime 𝔪` and apply flat base change to `κ`.
  let φA : A →+* κ :=
    IsLocalization.lift (M := 𝔪.primeCompl) (g := algebraMap R κ) fun s ↦ by
      rw [isUnit_iff_ne_zero]
      intro h0
      have hs0 : (s : R) = 0 := hinj (h0.trans (map_zero _).symm)
      exact s.2 (hs0 ▸ 𝔪.zero_mem)
  let _ : Algebra A κ := φA.toAlgebra
  have _ : IsScalarTower R A κ := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap R κ r = φA (algebraMap R A r)
    exact (IsLocalization.lift_eq _ r).symm
  have _ : Module.Flat R κ := flat_of_injective_field hinj
  intro q hq
  obtain ⟨eA⟩ := hhomA q
  have _ : Subsingleton (A ⊗[R] Cohomology M q) :=
    eA.toEquiv.subsingleton_congr.mp (hvanishA q hq)
  have eCancel : κ ⊗[A] (A ⊗[R] Cohomology M q) ≃ₗ[κ] κ ⊗[R] Cohomology M q :=
    AlgebraTensorModule.cancelBaseChange R A κ κ (Cohomology M q)
  have _ : Subsingleton (κ ⊗[R] Cohomology M q) :=
    eCancel.toEquiv.subsingleton_congr.mp inferInstance
  obtain ⟨eκ⟩ :=
    nonempty_linearEquiv_tensor_cohomology_pullback_of_iSup_eq_top H M U hU hcov q
  exact eκ.toEquiv.subsingleton_congr.mp inferInstance

end FlatComplexNakayama

end AlgebraicGeometry
