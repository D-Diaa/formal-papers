/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Derivation.Transcendence
public import PaperLib.RingTheory.PowerSeries.DFinite
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.RingTheory.PowerSeries.Radius

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.LaurentSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Restricted

/-!
# Differentially Algebraic and Differentially Transcendental Power and Laurent Series

This module develops the theory of differentially algebraic (*D-algebraic*) and differentially
transcendental formal power series `f : K⟦X⟧` over polynomial coefficient rings `k[X]` and formal
Laurent series `f : K⸨X⸩` over rational function fields `RatFunc k`.

1. **Differential polynomial evaluation and D-algebraicity on `K⟦X⟧`**
   (`PowerSeries.diffPolyEval`, `PowerSeries.IsDAlgebraic`, `PowerSeries.IsDTranscendental`):
   evaluation of multivariate differential polynomials `P : MvPolynomial (Fin (r + 1)) k[X]` on
   formal derivative jets `(f, d⁄dX f, …, (d⁄dX)^[r] f)`, ring-homomorphism simplification lemmas,
   the hierarchy `IsAlgebraic k[X] f → IsDFinite k f → IsDAlgebraic k f`, and the bridge from
   constant-coefficient differential algebraicity
   `(PowerSeries.derivative).IsDifferentiallyAlgebraic`.
2. **Rescaling permanence and subfield descent** (`PowerSeries.isDAlgebraic_rescale`,
   `PowerSeries.isDAlgebraic_rescale_iff`, `PowerSeries.isDAlgebraic_map_iff`,
   `PowerSeries.isDTranscendental_map_iff`): invariance under nonzero rescaling `X ↦ c X` via a
   jet ring automorphism, and subfield descent along any field homomorphism `ι : E →+* K` via
   Hamel-basis coordinate projection.
3. **Laurent-series differential algebraicity and compatibility** (`LaurentSeries.diffPolyEval`,
   `LaurentSeries.IsDAlgebraic`, `LaurentSeries.IsDTranscendental`,
   `LaurentSeries.isDAlgebraic_coe_iff`): evaluation of differential polynomials over `RatFunc k`
   on `K⸨X⸩`, exact equivalence with `PowerSeries.IsDAlgebraic` on `K⟦X⟧` by clearing
   denominators, and `IsAlgebraic (RatFunc k) f → IsDFinite k f → IsDAlgebraic k f` on `K⸨X⸩`.
4. **Euler factorial series and strict hierarchy witnesses** (`PowerSeries.eulerFactorialSeries`,
   `PowerSeries.radius_eulerFactorialSeries_complex`, `PowerSeries.not_isAlgebraic_exp`,
   `PowerSeries.invTwoSubExp`, `PowerSeries.isDAlgebraic_invTwoSubExp`,
   `PowerSeries.not_isDFinite_invTwoSubExp`): the Euler series `∑ n! Xⁿ` satisfies a first-order
   inhomogeneous ADE and a second-order homogeneous linear ODE (hence is D-finite and D-algebraic)
   despite having radius of convergence `0` over `ℂ`; `exp K` separates `IsDFinite` from
   `IsAlgebraic`; and `(2 - exp K)⁻¹` satisfies the autonomous Riccati equation `g' = 2 g² - g`
   (hence is constant-coefficient differentially algebraic and D-algebraic) yet is not D-finite.

## Main declarations

* `PowerSeries.diffPolyEval`, `PowerSeries.IsDAlgebraic`, `PowerSeries.IsDTranscendental`,
  `PowerSeries.isDAlgebraic_of_isAlgebraic`, `PowerSeries.IsDFinite.isDAlgebraic`,
  `PowerSeries.isDAlgebraic_of_isDFinite`, `PowerSeries.IsDTranscendental.not_isDFinite`,
  `PowerSeries.isDAlgebraic_of_isDifferentiallyAlgebraic`.
* `PowerSeries.isDAlgebraic_rescale`, `PowerSeries.isDAlgebraic_rescale_iff`,
  `PowerSeries.isDTranscendental_rescale_iff`, `PowerSeries.isDAlgebraic_map_iff`,
  `PowerSeries.isDTranscendental_map_iff`.
* `LaurentSeries.diffPolyEval`, `LaurentSeries.coe_diffPolyEval`, `LaurentSeries.IsDAlgebraic`,
  `LaurentSeries.IsDTranscendental`, `LaurentSeries.isDAlgebraic_coe_iff`,
  `LaurentSeries.isDTranscendental_coe_iff`, `LaurentSeries.IsDFinite.isDAlgebraic`,
  `LaurentSeries.IsDTranscendental.not_isDFinite`.
* `PowerSeries.eulerFactorialSeries`, `PowerSeries.eulerFactorialSeries_ade`,
  `PowerSeries.eulerFactorialSeries_linear_ode`, `PowerSeries.isDFinite_eulerFactorialSeries`,
  `PowerSeries.isDAlgebraic_eulerFactorialSeries`,
  `PowerSeries.radius_eulerFactorialSeries_complex`, `PowerSeries.not_isAlgebraic_exp`,
  `PowerSeries.invTwoSubExp`, `PowerSeries.derivative_invTwoSubExp`,
  `PowerSeries.isDifferentiallyAlgebraic_invTwoSubExp`, `PowerSeries.isDAlgebraic_invTwoSubExp`,
  `PowerSeries.not_isDFinite_invTwoSubExp`.
-/

public section

open scoped Polynomial PowerSeries LaurentSeries

/-! ### Part 1: Differential polynomial evaluation and D-algebraicity on `K⟦X⟧` -/

namespace PowerSeries

section EvalSemiring

variable {k : Type*} [CommSemiring k] {K : Type*} [CommSemiring K] [Algebra k K]

/-- Evaluation of a differential polynomial `P : MvPolynomial (Fin (r + 1)) k[X]` at the tuple of
iterated formal derivatives `(f, d⁄dX f, …, (d⁄dX)^[r] f)` in `K⟦X⟧`. -/
noncomputable def diffPolyEval {r : ℕ} (P : MvPolynomial (Fin (r + 1)) k[X]) (f : K⟦X⟧) : K⟦X⟧ :=
  MvPolynomial.eval₂ (algebraMap k[X] K⟦X⟧) (fun i : Fin (r + 1) ↦ (d⁄dX)^[(i : ℕ)] f) P

/-- Unfolding lemma for `PowerSeries.diffPolyEval`. -/
theorem diffPolyEval_def {r : ℕ} (P : MvPolynomial (Fin (r + 1)) k[X]) (f : K⟦X⟧) :
    diffPolyEval P f =
      MvPolynomial.eval₂ (algebraMap k[X] K⟦X⟧) (fun i : Fin (r + 1) ↦ (d⁄dX)^[(i : ℕ)] f) P := by
  rfl

@[simp]
theorem diffPolyEval_zero {r : ℕ} (f : K⟦X⟧) :
    diffPolyEval (0 : MvPolynomial (Fin (r + 1)) k[X]) f = 0 := by simp [diffPolyEval_def]

@[simp]
theorem diffPolyEval_one {r : ℕ} (f : K⟦X⟧) :
    diffPolyEval (1 : MvPolynomial (Fin (r + 1)) k[X]) f = 1 := by simp [diffPolyEval_def]

@[simp]
theorem diffPolyEval_C {r : ℕ} (p : k[X]) (f : K⟦X⟧) :
    diffPolyEval (MvPolynomial.C p : MvPolynomial (Fin (r + 1)) k[X]) f =
      algebraMap k[X] K⟦X⟧ p := by simp [diffPolyEval_def]

@[simp]
theorem diffPolyEval_X {r : ℕ} (i : Fin (r + 1)) (f : K⟦X⟧) :
    diffPolyEval (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) k[X]) f = (d⁄dX)^[(i : ℕ)] f := by
  simp [diffPolyEval_def]

@[simp]
theorem diffPolyEval_add {r : ℕ} (P Q : MvPolynomial (Fin (r + 1)) k[X]) (f : K⟦X⟧) :
    diffPolyEval (P + Q) f = diffPolyEval P f + diffPolyEval Q f := by simp [diffPolyEval_def]

@[simp]
theorem diffPolyEval_mul {r : ℕ} (P Q : MvPolynomial (Fin (r + 1)) k[X]) (f : K⟦X⟧) :
    diffPolyEval (P * Q) f = diffPolyEval P f * diffPolyEval Q f := by simp [diffPolyEval_def]

@[simp]
theorem diffPolyEval_pow {r : ℕ} (P : MvPolynomial (Fin (r + 1)) k[X]) (n : ℕ) (f : K⟦X⟧) :
    diffPolyEval (P ^ n) f = diffPolyEval P f ^ n := by simp [diffPolyEval_def]

@[simp]
theorem diffPolyEval_monomial {r : ℕ} (m : Fin (r + 1) →₀ ℕ) (p : k[X]) (f : K⟦X⟧) :
    diffPolyEval (MvPolynomial.monomial m p) f =
      algebraMap k[X] K⟦X⟧ p * m.prod fun i e ↦ ((d⁄dX)^[(i : ℕ)] f) ^ e := by
  simp [diffPolyEval_def]

@[simp]
theorem diffPolyEval_sum {ι : Type*} {r : ℕ} (s : Finset ι)
    (g : ι → MvPolynomial (Fin (r + 1)) k[X]) (f : K⟦X⟧) :
    diffPolyEval (∑ x ∈ s, g x) f = ∑ x ∈ s, diffPolyEval (g x) f := by
  simp [diffPolyEval_def, MvPolynomial.eval₂_sum]

end EvalSemiring

section EvalRing

variable {k : Type*} [CommRing k] {K : Type*} [CommRing K] [Algebra k K]

@[simp]
theorem diffPolyEval_neg {r : ℕ} (P : MvPolynomial (Fin (r + 1)) k[X]) (f : K⟦X⟧) :
    diffPolyEval (-P) f = -diffPolyEval P f := by simp [diffPolyEval_def]

@[simp]
theorem diffPolyEval_sub {r : ℕ} (P Q : MvPolynomial (Fin (r + 1)) k[X]) (f : K⟦X⟧) :
    diffPolyEval (P - Q) f = diffPolyEval P f - diffPolyEval Q f := by simp [diffPolyEval_def]

end EvalRing

section DefsAndBasic

variable (k : Type*) [CommSemiring k] in
/-- A formal power series `f : K⟦X⟧` is *differentially algebraic* (or *D-algebraic*) over `k` if
there exist an order `r : ℕ` and a nonzero multivariate differential polynomial
`P : MvPolynomial (Fin (r + 1)) k[X]` such that `diffPolyEval P f = 0`. -/
def IsDAlgebraic {K : Type*} [CommSemiring K] [Algebra k K] (f : K⟦X⟧) : Prop :=
  ∃ (r : ℕ) (P : MvPolynomial (Fin (r + 1)) k[X]), P ≠ 0 ∧ diffPolyEval P f = 0

/-- Unfolding lemma for `PowerSeries.IsDAlgebraic`. -/
theorem isDAlgebraic_def {k : Type*} [CommSemiring k] {K : Type*} [CommSemiring K] [Algebra k K]
    {f : K⟦X⟧} :
    IsDAlgebraic k f ↔
      ∃ (r : ℕ) (P : MvPolynomial (Fin (r + 1)) k[X]), P ≠ 0 ∧ diffPolyEval P f = 0 := by
  rfl

variable (k : Type*) [CommSemiring k] in
/-- A formal power series `f : K⟦X⟧` is *differentially transcendental* over `k` if it is not
differentially algebraic over `k`. -/
def IsDTranscendental {K : Type*} [CommSemiring K] [Algebra k K] (f : K⟦X⟧) : Prop :=
  ¬ IsDAlgebraic k f

/-- Unfolding lemma for `PowerSeries.IsDTranscendental`. -/
theorem isDTranscendental_def {k : Type*} [CommSemiring k] {K : Type*} [CommSemiring K]
    [Algebra k K] {f : K⟦X⟧} :
    IsDTranscendental k f ↔ ¬ IsDAlgebraic k f := by rfl

@[simp]
theorem not_isDAlgebraic_iff {k : Type*} [CommSemiring k] {K : Type*} [CommSemiring K]
    [Algebra k K] {f : K⟦X⟧} :
    ¬ IsDAlgebraic k f ↔ IsDTranscendental k f := by rfl

@[simp]
theorem not_isDTranscendental_iff {k : Type*} [CommSemiring k] {K : Type*} [CommSemiring K]
    [Algebra k K] {f : K⟦X⟧} :
    ¬ IsDTranscendental k f ↔ IsDAlgebraic k f := by
  rw [isDTranscendental_def, Classical.not_not]

/-- A differentially transcendental formal power series is not D-algebraic. -/
theorem IsDTranscendental.not_isDAlgebraic {k : Type*} [CommSemiring k] {K : Type*}
    [CommSemiring K] [Algebra k K] {f : K⟦X⟧} (hf : IsDTranscendental k f) :
    ¬ IsDAlgebraic k f := by exact hf

/-- Over any nontrivial base semiring `k`, the zero power series `0 : K⟦X⟧` is D-algebraic over
`k`. -/
theorem isDAlgebraic_zero {k K : Type*} [CommSemiring k] [Nontrivial k] [CommSemiring K]
    [Algebra k K] : IsDAlgebraic k (0 : K⟦X⟧) := by
  exact ⟨0, MvPolynomial.X 0, MvPolynomial.X_ne_zero 0, by simp⟩

/-- Over any nontrivial base semiring `k`, every constant power series `C a : K⟦X⟧` is D-algebraic
over `k`. -/
theorem isDAlgebraic_C {k K : Type*} [CommSemiring k] [Nontrivial k] [CommSemiring K]
    [Algebra k K] (a : K) : IsDAlgebraic k (C a) := by
  exact ⟨1, MvPolynomial.X 1, MvPolynomial.X_ne_zero 1, by simp⟩

/-- Over any nontrivial base semiring `k`, the unit power series `1 : K⟦X⟧` is D-algebraic over
`k`. -/
theorem isDAlgebraic_one {k K : Type*} [CommSemiring k] [Nontrivial k] [CommSemiring K]
    [Algebra k K] : IsDAlgebraic k (1 : K⟦X⟧) := by
  simpa using isDAlgebraic_C (k := k) (1 : K)

/-- Over any nontrivial base semiring `k`, every polynomial `p : K[X]` viewed in `K⟦X⟧` is
D-algebraic over `k`. -/
theorem isDAlgebraic_polynomial {k K : Type*} [CommSemiring k] [Nontrivial k] [CommSemiring K]
    [Algebra k K] (p : K[X]) : IsDAlgebraic k (p : K⟦X⟧) := by
  refine ⟨p.natDegree + 1, MvPolynomial.X (Fin.last (p.natDegree + 1)),
    MvPolynomial.X_ne_zero _, ?_⟩
  rw [diffPolyEval_X, Fin.val_last, iterate_derivative_coe,
    Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self p.natDegree), Polynomial.coe_zero]

/-- Over any nontrivial base semiring `k`, the image of any polynomial `p : k[X]` in `K⟦X⟧` is
D-algebraic over `k`. -/
theorem isDAlgebraic_algebraMap {k K : Type*} [CommSemiring k] [Nontrivial k] [CommSemiring K]
    [Algebra k K] (p : k[X]) : IsDAlgebraic k (algebraMap k[X] K⟦X⟧ p) := by
  refine ⟨p.natDegree + 1, MvPolynomial.X (Fin.last (p.natDegree + 1)),
    MvPolynomial.X_ne_zero _, ?_⟩
  rw [diffPolyEval_X, Fin.val_last, iterate_derivative_algebraMap_polynomial,
    Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self p.natDegree), map_zero]

/-- Every formal power series `f : K⟦X⟧` algebraic over `k[X]` is D-algebraic over `k`. -/
theorem isDAlgebraic_of_isAlgebraic {k K : Type*} [CommRing k] [CommRing K] [Algebra k K]
    {f : K⟦X⟧} (hf : IsAlgebraic k[X] f) : IsDAlgebraic k f := by
  classical
  obtain ⟨q, hq_ne, hq_eval⟩ := hf
  let P : MvPolynomial (Fin 1) k[X] :=
    ∑ d ∈ q.support, MvPolynomial.monomial (Finsupp.single 0 d) (q.coeff d)
  have hP_coeff : ∀ d ∈ q.support, P.coeff (Finsupp.single 0 d) = q.coeff d := fun d hd ↦ by
    dsimp only [P]
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single d
      (fun d' _ hne ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (by simpa using congrArg (fun m : Fin 1 →₀ ℕ ↦ m 0) h) hne)
      (fun h ↦ absurd hd h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hP_ne : P ≠ 0 := by
    obtain ⟨d₀, hd₀⟩ := Polynomial.support_nonempty.mpr hq_ne
    intro hP0
    have h0 : P.coeff (Finsupp.single 0 d₀) = 0 := by simp [hP0]
    exact Polynomial.mem_support_iff.mp hd₀ (by rwa [← hP_coeff d₀ hd₀])
  refine ⟨0, P, hP_ne, ?_⟩
  dsimp only [P]
  rw [diffPolyEval_sum]
  have haeval : Polynomial.aeval f q =
      ∑ d ∈ q.support, algebraMap k[X] K⟦X⟧ (q.coeff d) * f ^ d := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    refine (Finset.sum_subset (fun d hd ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp d hd))) ?_).symm
    intro d _ hd
    rw [Polynomial.notMem_support_iff.mp hd, map_zero, zero_mul]
  rw [← hq_eval, haeval]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [diffPolyEval_monomial, Finsupp.prod_single_index (by simp), Fin.val_zero,
    Function.iterate_zero_apply]

/-- A differentially transcendental formal power series is transcendental over `k[X]`. -/
theorem IsDTranscendental.not_isAlgebraic {k K : Type*} [CommRing k] [CommRing K] [Algebra k K]
    {f : K⟦X⟧} (hf : IsDTranscendental k f) : ¬ IsAlgebraic k[X] f := by
  exact fun h ↦ hf.not_isDAlgebraic (isDAlgebraic_of_isAlgebraic h)

/-- Every D-finite formal power series is D-algebraic. -/
theorem IsDFinite.isDAlgebraic {k K : Type*} [Field k] [CommRing K] [Algebra k K]
    {f : K⟦X⟧} (hf : IsDFinite k f) : IsDAlgebraic k f := by
  classical
  obtain ⟨n, p, hpn, hsum⟩ := isDFinite_def.mp hf
  let P : MvPolynomial (Fin (n + 1)) k[X] :=
    ∑ i : Fin (n + 1), MvPolynomial.C (p i) * MvPolynomial.X i
  have hP_ne : P ≠ 0 := by
    intro hP0
    have hcoeff : P.coeff (Finsupp.single (Fin.last n) (1 : ℕ)) = 0 := by simp [hP0]
    dsimp only [P] at hcoeff
    rw [MvPolynomial.coeff_sum] at hcoeff
    simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] at hcoeff
    rw [Finset.sum_eq_single (Fin.last n)
      (fun i _ hne ↦ by
        have hne' : Finsupp.single i (1 : ℕ) ≠ Finsupp.single (Fin.last n) 1 := fun h ↦ by
          have h1 := congrArg (fun m : Fin (n + 1) →₀ ℕ ↦ m i) h
          simp [hne] at h1
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne', mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h)] at hcoeff
    simp [hpn] at hcoeff
  refine ⟨n, P, hP_ne, ?_⟩
  dsimp only [P]
  rw [diffPolyEval_sum]
  convert hsum using 2 with i _
  rw [diffPolyEval_mul, diffPolyEval_C, diffPolyEval_X, Algebra.smul_def]

/-- Every D-finite formal power series is D-algebraic. -/
theorem isDAlgebraic_of_isDFinite {k K : Type*} [Field k] [CommRing K] [Algebra k K]
    {f : K⟦X⟧} (hf : IsDFinite k f) : IsDAlgebraic k f := by exact hf.isDAlgebraic

/-- A differentially transcendental formal power series is not D-finite. -/
theorem IsDTranscendental.not_isDFinite {k K : Type*} [Field k] [CommRing K] [Algebra k K]
    {f : K⟦X⟧} (hf : IsDTranscendental k f) : ¬ IsDFinite k f := by
  exact fun h ↦ hf.not_isDAlgebraic h.isDAlgebraic

/-- Base-ring extension along a scalar tower `k → k' → K` when `k` is a field and `k'` is
nontrivial. -/
theorem IsDAlgebraic.tower_top {k k' K : Type*} [Field k] [CommSemiring k'] [Nontrivial k']
    [CommSemiring K] [Algebra k k'] [Algebra k K] [Algebra k' K] [IsScalarTower k k' K]
    {f : K⟦X⟧} (hf : IsDAlgebraic k f) : IsDAlgebraic k' f := by
  obtain ⟨r, P, hP_ne, hP_eval⟩ := isDAlgebraic_def.mp hf
  let φ : k[X] →+* k'[X] := Polynomial.mapRingHom (algebraMap k k')
  have hφ_inj : Function.Injective φ :=
    Polynomial.map_injective (algebraMap k k') (RingHom.injective (algebraMap k k'))
  refine isDAlgebraic_def.mpr ⟨r, P.map φ, fun h0 ↦ hP_ne (MvPolynomial.map_injective φ hφ_inj
    (h0.trans (map_zero _).symm)), ?_⟩
  rw [diffPolyEval_def, MvPolynomial.eval₂_map]
  have hcomp : (algebraMap k'[X] K⟦X⟧).comp φ = algebraMap k[X] K⟦X⟧ := by
    apply Polynomial.ringHom_ext'
    · ext c n
      simp [φ, PowerSeries.algebraMap_apply', ← IsScalarTower.algebraMap_apply k k' K]
    · ext n
      simp [φ, PowerSeries.algebraMap_apply']
  rw [hcomp, ← diffPolyEval_def, hP_eval]

/-- Every power series `f : K⟦X⟧` that is differentially algebraic over constants `K` with respect
to the derivation `PowerSeries.derivative` is D-algebraic over `K` (`K[X]`-coefficients). -/
theorem isDAlgebraic_of_isDifferentiallyAlgebraic {K : Type*} [CommRing K] {f : K⟦X⟧}
    (hf : (PowerSeries.derivative (R := K)).IsDifferentiallyAlgebraic f) :
    IsDAlgebraic K f := by
  obtain ⟨r, Q, hQ_ne, hQ_eval⟩ :=
    (Derivation.isDifferentiallyAlgebraic_iff_exists_fin_mvPolynomial _ f).mp hf
  refine ⟨r, Q.map Polynomial.C, fun h0 ↦ hQ_ne
    (MvPolynomial.map_injective Polynomial.C Polynomial.C_injective
      (h0.trans (map_zero _).symm)), ?_⟩
  rw [diffPolyEval_def, MvPolynomial.eval₂_map]
  have hcomp : (algebraMap K[X] K⟦X⟧).comp Polynomial.C = algebraMap K K⟦X⟧ := by
    ext c n
    simp [PowerSeries.algebraMap_apply']
  rw [hcomp]
  exact hQ_eval

end DefsAndBasic

/-! ### Part 2: Rescaling permanence and subfield descent -/

section RescaleAndDescent

private noncomputable def scalePoly {k : Type*} [CommSemiring k] (c : k) : k[X] →+* k[X] :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.C c * Polynomial.X)

private theorem scalePoly_comp {k : Type*} [CommSemiring k] (c₁ c₂ : k) :
    (scalePoly c₁).comp (scalePoly c₂) = scalePoly (c₂ * c₁) := by
  apply Polynomial.ringHom_ext'
  · ext a
    dsimp only [scalePoly]
    simp
  · dsimp only [scalePoly]
    simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, map_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
    ring

private theorem scalePoly_one {k : Type*} [CommSemiring k] :
    scalePoly (1 : k) = RingHom.id k[X] := by
  apply Polynomial.ringHom_ext'
  · ext a
    dsimp only [scalePoly]
    simp
  · dsimp only [scalePoly]
    simp

private theorem scalePoly_monomial {k : Type*} [CommSemiring k] (c : k) (n : ℕ) (b : k) :
    scalePoly c (Polynomial.monomial n b) = Polynomial.monomial n (c ^ n * b) := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul,
    map_pow]
  simp only [scalePoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
    mul_pow, map_mul, map_pow]
  ring

private theorem rescale_algebraMap_polynomial {k K : Type*} [CommSemiring k] [CommSemiring K]
    [Algebra k K] (c : k) (p : k[X]) :
    rescale (algebraMap k K c) (algebraMap k[X] K⟦X⟧ p) =
      algebraMap k[X] K⟦X⟧ (scalePoly c p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n b =>
    rw [scalePoly_monomial]
    ext m
    simp only [coeff_rescale, PowerSeries.algebraMap_apply', coeff_map, Polynomial.coeff_coe,
      Polynomial.coeff_monomial, Finsupp.single_apply]
    split_ifs with hnm
    · subst hnm
      rw [map_mul, map_pow]
    · simp

private noncomputable def rescaleDiffPoly {k : Type*} [Field k] {r : ℕ} (c : k) :
    MvPolynomial (Fin (r + 1)) k[X] →+* MvPolynomial (Fin (r + 1)) k[X] :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (scalePoly c))
    (fun i : Fin (r + 1) ↦ MvPolynomial.C (Polynomial.C ((c⁻¹) ^ (i : ℕ))) * MvPolynomial.X i)

private theorem rescaleDiffPoly_leftInverse {k : Type*} [Field k] {r : ℕ} {c : k} (hc : c ≠ 0) :
    (rescaleDiffPoly c⁻¹).comp (rescaleDiffPoly (r := r) c) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro p
    dsimp only [RingHom.comp_apply, RingHom.id_apply, rescaleDiffPoly]
    simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, RingHom.comp_apply]
    have h1 := RingHom.congr_fun (scalePoly_comp c⁻¹ c) p
    simp only [RingHom.comp_apply, mul_inv_cancel₀ hc, scalePoly_one, RingHom.id_apply] at h1
    rw [h1]
  · intro i
    dsimp only [RingHom.comp_apply, RingHom.id_apply, rescaleDiffPoly]
    simp only [map_mul, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X,
      RingHom.comp_apply, inv_inv]
    have hconst : scalePoly c⁻¹ (Polynomial.C ((c⁻¹) ^ (i : ℕ))) =
        Polynomial.C ((c⁻¹) ^ (i : ℕ)) := by
      dsimp only [scalePoly]
      simp
    rw [hconst, ← mul_assoc, ← MvPolynomial.C_mul, ← Polynomial.C_mul, ← mul_pow,
      inv_mul_cancel₀ hc, one_pow, Polynomial.C_1, MvPolynomial.C_1, one_mul]

private theorem diffPolyEval_rescaleDiffPoly {k K : Type*} [Field k] [CommRing K] [Algebra k K]
    {r : ℕ} {c : k} (hc : c ≠ 0) (P : MvPolynomial (Fin (r + 1)) k[X]) (f : K⟦X⟧) :
    diffPolyEval (rescaleDiffPoly c P) (rescale (algebraMap k K c) f) =
      rescale (algebraMap k K c) (diffPolyEval P f) := by
  let evalHom (g : K⟦X⟧) : MvPolynomial (Fin (r + 1)) k[X] →+* K⟦X⟧ :=
    MvPolynomial.eval₂Hom (algebraMap k[X] K⟦X⟧) (fun i : Fin (r + 1) ↦ (d⁄dX)^[(i : ℕ)] g)
  change (evalHom (rescale (algebraMap k K c) f)).comp (rescaleDiffPoly c) P =
    (rescale (algebraMap k K c)).comp (evalHom f) P
  refine RingHom.congr_fun ?_ P
  apply MvPolynomial.ringHom_ext
  · intro p
    dsimp only [RingHom.comp_apply, rescaleDiffPoly, evalHom]
    simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, RingHom.comp_apply,
      rescale_algebraMap_polynomial]
  · intro i
    dsimp only [RingHom.comp_apply, rescaleDiffPoly, evalHom]
    simp only [map_mul, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X,
      iterate_derivative_rescale]
    have hscalar : algebraMap k[X] K⟦X⟧ (Polynomial.C ((c⁻¹) ^ (i : ℕ))) =
        algebraMap K K⟦X⟧ (algebraMap k K ((c⁻¹) ^ (i : ℕ))) := by
      ext n
      simp [PowerSeries.algebraMap_apply']
    rw [hscalar, Algebra.smul_def, ← mul_assoc, ← map_mul, ← map_pow, ← map_mul, ← mul_pow,
      inv_mul_cancel₀ hc, one_pow, map_one, map_one, one_mul]

/-- Differential algebraicity over a field `k` is preserved under rescaling `X ↦ c X` for any
nonzero scalar `c : k`. -/
theorem isDAlgebraic_rescale {k K : Type*} [Field k] [CommRing K] [Algebra k K] {c : k}
    (hc : c ≠ 0) {f : K⟦X⟧} (hf : IsDAlgebraic k f) :
    IsDAlgebraic k (rescale (algebraMap k K c) f) := by
  obtain ⟨r, P, hP_ne, hP_eval⟩ := isDAlgebraic_def.mp hf
  refine isDAlgebraic_def.mpr ⟨r, rescaleDiffPoly c P, fun h0 ↦ hP_ne ?_, ?_⟩
  · have hleft := RingHom.congr_fun (rescaleDiffPoly_leftInverse (r := r) hc) P
    simp only [RingHom.comp_apply, RingHom.id_apply, h0, map_zero] at hleft
    exact hleft.symm
  · rw [diffPolyEval_rescaleDiffPoly hc P f, hP_eval, map_zero]

/-- For `c ≠ 0`, `rescale (algebraMap k K c) f` is D-algebraic over `k` if and only if `f` is
D-algebraic over `k`. -/
@[simp]
theorem isDAlgebraic_rescale_iff {k K : Type*} [Field k] [CommRing K] [Algebra k K] {c : k}
    (hc : c ≠ 0) {f : K⟦X⟧} :
    IsDAlgebraic k (rescale (algebraMap k K c) f) ↔ IsDAlgebraic k f := by
  refine ⟨fun h ↦ ?_, isDAlgebraic_rescale hc⟩
  have hinv := isDAlgebraic_rescale (inv_ne_zero hc) h
  rwa [rescale_rescale, ← map_mul, mul_inv_cancel₀ hc, map_one, rescale_one] at hinv

/-- For `c ≠ 0`, `rescale (algebraMap k K c) f` is differentially transcendental over `k` if and
only if `f` is differentially transcendental over `k`. -/
@[simp]
theorem isDTranscendental_rescale_iff {k K : Type*} [Field k] [CommRing K] [Algebra k K] {c : k}
    (hc : c ≠ 0) {f : K⟦X⟧} :
    IsDTranscendental k (rescale (algebraMap k K c) f) ↔ IsDTranscendental k f := by
  simp only [isDTranscendental_def, isDAlgebraic_rescale_iff hc]

private theorem iterate_derivative_map {E K : Type*} [CommRing E] [CommRing K] (ι : E →+* K)
    (f : E⟦X⟧) (m : ℕ) :
    (d⁄dX)^[m] (f.map ι) = ((d⁄dX)^[m] f).map ι := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, derivative_map]

private theorem map_algebraMap_polynomial {E K : Type*} [CommRing E] [CommRing K] (ι : E →+* K)
    (p : E[X]) :
    (algebraMap E[X] E⟦X⟧ p).map ι = algebraMap K[X] K⟦X⟧ (p.map ι) := by
  ext n
  simp [PowerSeries.algebraMap_apply']

private theorem map_diffPolyEval {E K : Type*} [CommRing E] [CommRing K] (ι : E →+* K)
    {r : ℕ} (P : MvPolynomial (Fin (r + 1)) E[X]) (f : E⟦X⟧) :
    (diffPolyEval P f).map ι = diffPolyEval (P.map (Polynomial.mapRingHom ι)) (f.map ι) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => simp [diffPolyEval_add, map_add, hP, hQ]
  | monomial m p =>
    simp only [diffPolyEval_monomial, MvPolynomial.map_monomial, map_mul,
      map_algebraMap_polynomial, Polynomial.coe_mapRingHom]
    congr 1
    simp only [Finsupp.prod, map_prod, map_pow, iterate_derivative_map]

private theorem coeff_algebraMap_poly {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (p : R[X]) (n : ℕ) :
    coeff n (algebraMap R[X] A⟦X⟧ p) = algebraMap R A (p.coeff n) := by
  simp [PowerSeries.algebraMap_apply']

private theorem linear_coeff_mul_map {E K : Type*} [Field E] [Field K] [Algebra E K]
    (ψ : K →ₗ[E] E) (q : K[X]) (g : E⟦X⟧) (n : ℕ) :
    ψ (coeff n (algebraMap K[X] K⟦X⟧ q * g.map (algebraMap E K))) =
      coeff n
        (algebraMap E[X] E⟦X⟧ (∑ d ∈ q.support, Polynomial.monomial d (ψ (q.coeff d))) * g) := by
  rw [coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [coeff_algebraMap_poly, Algebra.algebraMap_self, RingHom.id_apply, coeff_map,
    coeff_algebraMap_poly, Algebra.algebraMap_self, RingHom.id_apply, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  have hqψ : (∑ d ∈ q.support, if d = ab.1 then ψ (q.coeff d) else 0) = ψ (q.coeff ab.1) := by
    by_cases hab : ab.1 ∈ q.support
    · rw [Finset.sum_eq_single ab.1 (fun _ _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hne)
        (fun h ↦ absurd hab h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · rw [Finset.sum_eq_zero
          (fun d hd ↦ ite_eq_right_iff.mpr fun h ↦ absurd (by rwa [h] at hd) hab),
        Polynomial.notMem_support_iff.mp hab, map_zero]
  rw [hqψ]
  have hsmul : q.coeff ab.1 * algebraMap E K (coeff ab.2 g) =
      (coeff ab.2 g) • q.coeff ab.1 := by
    rw [Algebra.smul_def, mul_comm]
  rw [hsmul, map_smul, smul_eq_mul, mul_comm]

/-- **Subfield descent for differential algebraicity.** Under any homomorphism of fields
`ι : E →+* K`, a formal power series `f : E⟦X⟧` is D-algebraic over `E` if and only if its
coefficientwise image `f.map ι` is D-algebraic over `K`. -/
theorem isDAlgebraic_map_iff {E K : Type*} [Field E] [Field K] (ι : E →+* K) (f : E⟦X⟧) :
    IsDAlgebraic K (f.map ι) ↔ IsDAlgebraic E f := by
  classical
  simp only [isDAlgebraic_def]
  constructor
  · rintro ⟨r, Q, hQ_ne, hQ_eval⟩
    obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hQ_ne
    have hQm₀_ne : Q.coeff m₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀
    obtain ⟨d₀, hd₀⟩ := Polynomial.support_nonempty.mpr hQm₀_ne
    have hv_ne : (Q.coeff m₀).coeff d₀ ≠ 0 := Polynomial.mem_support_iff.mp hd₀
    let _ : Algebra E K := ι.toAlgebra
    let b := Module.Basis.ofVectorSpace E K
    obtain ⟨j, hj⟩ : ∃ j, b.repr ((Q.coeff m₀).coeff d₀) j ≠ 0 := by
      by_contra h
      push Not at h
      exact hv_ne (b.repr.injective ((Finsupp.ext h).trans (map_zero _).symm))
    let ψ : K →ₗ[E] E := b.coord j
    let ψPoly : K[X] → E[X] := fun q ↦ ∑ d ∈ q.support, Polynomial.monomial d (ψ (q.coeff d))
    let P : MvPolynomial (Fin (r + 1)) E[X] :=
      ∑ m ∈ Q.support, MvPolynomial.monomial m (ψPoly (Q.coeff m))
    have hP_coeff : ∀ m ∈ Q.support, P.coeff m = ψPoly (Q.coeff m) := fun m hm ↦ by
      dsimp only [P]
      rw [MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single m (fun _ _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hne)
        (fun h ↦ absurd hm h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hP_ne : P ≠ 0 := by
      intro hP0
      have h0 : (P.coeff m₀).coeff d₀ = 0 := by simp [hP0]
      rw [hP_coeff m₀ hm₀] at h0
      simp only [ψPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
        Finsupp.single_apply] at h0
      rw [Finset.sum_eq_single d₀ (fun _ _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hne)
        (fun h ↦ absurd hd₀ h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h0
      exact hj h0
    refine ⟨r, P, hP_ne, ?_⟩
    ext n
    rw [map_zero]
    have hQ_coeff0 : ψ (coeff n (diffPolyEval Q (f.map ι))) = 0 := by
      rw [hQ_eval, map_zero, map_zero]
    rw [← hQ_coeff0]
    have hQ_sum : diffPolyEval Q (f.map ι) =
        ∑ m ∈ Q.support, algebraMap K[X] K⟦X⟧ (Q.coeff m) *
          ((∏ i : Fin (r + 1), ((d⁄dX)^[(i : ℕ)] f) ^ (m i)).map ι) := by
      rw [diffPolyEval_def, MvPolynomial.eval₂_eq']
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [map_prod, map_pow, iterate_derivative_map]
    have hP_sum : diffPolyEval P f =
        ∑ m ∈ Q.support, algebraMap E[X] E⟦X⟧ (ψPoly (Q.coeff m)) *
          (∏ i : Fin (r + 1), ((d⁄dX)^[(i : ℕ)] f) ^ (m i)) := by
      have hsupp : P.support ⊆ Q.support := fun m hm ↦ by
        by_contra hnm
        apply MvPolynomial.mem_support_iff.mp hm
        dsimp only [P]
        rw [MvPolynomial.coeff_sum]
        simp only [MvPolynomial.coeff_monomial]
        exact Finset.sum_eq_zero fun m' hm' ↦
          ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hm') hnm
      rw [diffPolyEval_def, MvPolynomial.eval₂_eq',
        (Finset.sum_subset hsupp fun m hmQ hnm ↦ by
          rw [← hP_coeff m hmQ, MvPolynomial.notMem_support_iff.mp hnm, map_zero, zero_mul]).symm]
      exact Finset.sum_congr rfl fun m hm ↦ by rw [hP_coeff m (hsupp hm)]
    rw [hP_sum, hQ_sum, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ (linear_coeff_mul_map ψ (Q.coeff m) _ n).symm
  · rintro ⟨r, P, hP_ne, hP_eval⟩
    let φ : E[X] →+* K[X] := Polynomial.mapRingHom ι
    have hφ_inj : Function.Injective φ := Polynomial.map_injective ι ι.injective
    refine ⟨r, P.map φ,
      fun h0 ↦ hP_ne (MvPolynomial.map_injective φ hφ_inj (h0.trans (map_zero _).symm)), ?_⟩
    rw [← map_diffPolyEval ι P f, hP_eval, map_zero]

/-- **Subfield descent for differential transcendence.** Under any homomorphism of fields
`ι : E →+* K`, `f.map ι` is differentially transcendental over `K` if and only if `f` is
differentially transcendental over `E`. -/
theorem isDTranscendental_map_iff {E K : Type*} [Field E] [Field K] (ι : E →+* K) (f : E⟦X⟧) :
    IsDTranscendental K (f.map ι) ↔ IsDTranscendental E f := by
  simp only [isDTranscendental_def, isDAlgebraic_map_iff ι f]

end RescaleAndDescent

end PowerSeries

/-! ### Part 3: Differential polynomial evaluation and D-algebraicity on `K⸨X⸩` -/

namespace LaurentSeries

section DAlgebraic

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Evaluation of a rational-function differential polynomial
`Q : MvPolynomial (Fin (r + 1)) (RatFunc k)` at the jet tuple `(f, D f, …, D^[r] f)` in `K⸨X⸩`. -/
noncomputable def diffPolyEval {r : ℕ} (Q : MvPolynomial (Fin (r + 1)) (RatFunc k))
    (f : K⸨X⸩) : K⸨X⸩ :=
  MvPolynomial.eval₂ (algebraMap (RatFunc k) K⸨X⸩)
    (fun i : Fin (r + 1) ↦ (derivative K)^[(i : ℕ)] f) Q

/-- Unfolding lemma for `LaurentSeries.diffPolyEval`. -/
theorem diffPolyEval_def {r : ℕ} (Q : MvPolynomial (Fin (r + 1)) (RatFunc k)) (f : K⸨X⸩) :
    diffPolyEval Q f =
      MvPolynomial.eval₂ (algebraMap (RatFunc k) K⸨X⸩)
        (fun i : Fin (r + 1) ↦ (derivative K)^[(i : ℕ)] f) Q := by
  rfl

@[simp]
theorem diffPolyEval_zero {r : ℕ} (f : K⸨X⸩) :
    diffPolyEval (0 : MvPolynomial (Fin (r + 1)) (RatFunc k)) f = 0 := by simp [diffPolyEval_def]

@[simp]
theorem diffPolyEval_one {r : ℕ} (f : K⸨X⸩) :
    diffPolyEval (1 : MvPolynomial (Fin (r + 1)) (RatFunc k)) f = 1 := by simp [diffPolyEval_def]

@[simp]
theorem diffPolyEval_C {r : ℕ} (q : RatFunc k) (f : K⸨X⸩) :
    diffPolyEval (MvPolynomial.C q : MvPolynomial (Fin (r + 1)) (RatFunc k)) f =
      algebraMap (RatFunc k) K⸨X⸩ q := by simp [diffPolyEval_def]

@[simp]
theorem diffPolyEval_X {r : ℕ} (i : Fin (r + 1)) (f : K⸨X⸩) :
    diffPolyEval (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) (RatFunc k)) f =
      (derivative K)^[(i : ℕ)] f := by simp [diffPolyEval_def]

@[simp]
theorem diffPolyEval_add {r : ℕ} (P Q : MvPolynomial (Fin (r + 1)) (RatFunc k)) (f : K⸨X⸩) :
    diffPolyEval (P + Q) f = diffPolyEval P f + diffPolyEval Q f := by simp [diffPolyEval_def]

@[simp]
theorem diffPolyEval_neg {r : ℕ} (P : MvPolynomial (Fin (r + 1)) (RatFunc k)) (f : K⸨X⸩) :
    diffPolyEval (-P) f = -diffPolyEval P f := by simp [diffPolyEval_def]

@[simp]
theorem diffPolyEval_sub {r : ℕ} (P Q : MvPolynomial (Fin (r + 1)) (RatFunc k)) (f : K⸨X⸩) :
    diffPolyEval (P - Q) f = diffPolyEval P f - diffPolyEval Q f := by simp [diffPolyEval_def]

@[simp]
theorem diffPolyEval_mul {r : ℕ} (P Q : MvPolynomial (Fin (r + 1)) (RatFunc k)) (f : K⸨X⸩) :
    diffPolyEval (P * Q) f = diffPolyEval P f * diffPolyEval Q f := by simp [diffPolyEval_def]

@[simp]
theorem diffPolyEval_pow {r : ℕ} (P : MvPolynomial (Fin (r + 1)) (RatFunc k)) (n : ℕ) (f : K⸨X⸩) :
    diffPolyEval (P ^ n) f = diffPolyEval P f ^ n := by simp [diffPolyEval_def]

@[simp]
theorem diffPolyEval_monomial {r : ℕ} (m : Fin (r + 1) →₀ ℕ) (q : RatFunc k) (f : K⸨X⸩) :
    diffPolyEval (MvPolynomial.monomial m q) f =
      algebraMap (RatFunc k) K⸨X⸩ q * m.prod fun i e ↦ ((derivative K)^[(i : ℕ)] f) ^ e := by
  simp [diffPolyEval_def]

@[simp]
theorem diffPolyEval_sum {ι : Type*} {r : ℕ} (s : Finset ι)
    (g : ι → MvPolynomial (Fin (r + 1)) (RatFunc k)) (f : K⸨X⸩) :
    diffPolyEval (∑ x ∈ s, g x) f = ∑ x ∈ s, diffPolyEval (g x) f := by
  simp [diffPolyEval_def, MvPolynomial.eval₂_sum]

/-- Coercion from `K⟦X⟧` to `K⸨X⸩` intertwines `PowerSeries.diffPolyEval` and
`LaurentSeries.diffPolyEval` along `k[X] ↪ RatFunc k`. -/
theorem coe_diffPolyEval {r : ℕ} (P : MvPolynomial (Fin (r + 1)) k[X]) (f : K⟦X⟧) :
    ((PowerSeries.diffPolyEval P f : K⟦X⟧) : K⸨X⸩) =
      diffPolyEval (P.map (algebraMap k[X] (RatFunc k))) (f : K⸨X⸩) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [PowerSeries.diffPolyEval_add, map_add, diffPolyEval_add, hP, hQ]
  | monomial m p =>
    simp only [PowerSeries.diffPolyEval_monomial, MvPolynomial.map_monomial,
      diffPolyEval_monomial, map_mul, ← IsScalarTower.algebraMap_apply k[X] (RatFunc k) K⸨X⸩]
    congr 1
    simp only [Finsupp.prod, map_prod, map_pow, coe_iterate_derivative]

variable (k) in
/-- A formal Laurent series `f : K⸨X⸩` is *differentially algebraic* (or *D-algebraic*) over `k`
if there exist an order `r : ℕ` and a nonzero differential polynomial
`Q : MvPolynomial (Fin (r + 1)) (RatFunc k)` such that `diffPolyEval Q f = 0`. -/
def IsDAlgebraic (f : K⸨X⸩) : Prop :=
  ∃ (r : ℕ) (Q : MvPolynomial (Fin (r + 1)) (RatFunc k)), Q ≠ 0 ∧ diffPolyEval Q f = 0

/-- Unfolding lemma for `LaurentSeries.IsDAlgebraic`. -/
theorem isDAlgebraic_def {f : K⸨X⸩} :
    IsDAlgebraic k f ↔
      ∃ (r : ℕ) (Q : MvPolynomial (Fin (r + 1)) (RatFunc k)), Q ≠ 0 ∧ diffPolyEval Q f = 0 := by
  rfl

variable (k) in
/-- A formal Laurent series `f : K⸨X⸩` is *differentially transcendental* over `k` if it is not
differentially algebraic over `k`. -/
def IsDTranscendental (f : K⸨X⸩) : Prop :=
  ¬ IsDAlgebraic k f

/-- Unfolding lemma for `LaurentSeries.IsDTranscendental`. -/
theorem isDTranscendental_def {f : K⸨X⸩} :
    IsDTranscendental k f ↔ ¬ IsDAlgebraic k f := by rfl

@[simp]
theorem not_isDAlgebraic_iff {f : K⸨X⸩} :
    ¬ IsDAlgebraic k f ↔ IsDTranscendental k f := by rfl

@[simp]
theorem not_isDTranscendental_iff {f : K⸨X⸩} :
    ¬ IsDTranscendental k f ↔ IsDAlgebraic k f := by
  rw [isDTranscendental_def, Classical.not_not]

/-- A differentially transcendental formal Laurent series is not D-algebraic. -/
theorem IsDTranscendental.not_isDAlgebraic {f : K⸨X⸩} (hf : IsDTranscendental k f) :
    ¬ IsDAlgebraic k f := by exact hf

/-- Over field extensions `k → K`, a formal power series `f : K⟦X⟧` is D-algebraic as a Laurent
series over `RatFunc k` if and only if it is D-algebraic as a power series over `k[X]`. -/
@[simp]
theorem isDAlgebraic_coe_iff {f : K⟦X⟧} :
    IsDAlgebraic k (f : K⸨X⸩) ↔ PowerSeries.IsDAlgebraic k f := by
  classical
  simp only [isDAlgebraic_def, PowerSeries.isDAlgebraic_def]
  have hinj := IsFractionRing.injective k[X] (RatFunc k)
  constructor
  · rintro ⟨r, Q, hQ_ne, hQ_eval⟩
    let D : k[X] := ∏ m ∈ Q.support, (Q.coeff m).denom
    have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ ↦ RatFunc.denom_ne_zero (Q.coeff m)
    let P : MvPolynomial (Fin (r + 1)) k[X] :=
      ∑ m ∈ Q.support, MvPolynomial.monomial m
        ((∏ m' ∈ Q.support.erase m, (Q.coeff m').denom) * (Q.coeff m).num)
    have hP_coeff : ∀ m ∈ Q.support,
        algebraMap k[X] (RatFunc k) (P.coeff m) = algebraMap k[X] (RatFunc k) D * Q.coeff m := by
      intro m hm
      have hPm : P.coeff m =
          (∏ m' ∈ Q.support.erase m, (Q.coeff m').denom) * (Q.coeff m).num := by
        dsimp only [P]
        rw [MvPolynomial.coeff_sum]
        simp only [MvPolynomial.coeff_monomial]
        rw [Finset.sum_eq_single m (fun _ _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hne)
          (fun h ↦ absurd hm h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hDm : D = (∏ m' ∈ Q.support.erase m, (Q.coeff m').denom) * (Q.coeff m).denom := by
        rw [mul_comm, Finset.mul_prod_erase Q.support (fun m' ↦ (Q.coeff m').denom) hm]
      have hden_ne : algebraMap k[X] (RatFunc k) (Q.coeff m).denom ≠ 0 :=
        (hinj.ne_iff' (map_zero _)).mpr (RatFunc.denom_ne_zero (Q.coeff m))
      rw [hPm, hDm, map_mul, map_mul, mul_assoc]
      congr 1
      calc algebraMap k[X] (RatFunc k) (Q.coeff m).num
          = algebraMap k[X] (RatFunc k) (Q.coeff m).denom *
              (algebraMap k[X] (RatFunc k) (Q.coeff m).num /
                algebraMap k[X] (RatFunc k) (Q.coeff m).denom) := (mul_div_cancel₀ _ hden_ne).symm
        _ = algebraMap k[X] (RatFunc k) (Q.coeff m).denom * Q.coeff m := by
          rw [RatFunc.num_div_denom]
    have hP_ne : P ≠ 0 := by
      obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hQ_ne
      intro hP0
      have h0 : algebraMap k[X] (RatFunc k) (P.coeff m₀) = 0 := by simp [hP0]
      rw [hP_coeff m₀ hm₀] at h0
      rcases mul_eq_zero.mp h0 with hD0 | hQm0
      · exact (hinj.ne_iff' (map_zero _)).mpr hD_ne hD0
      · exact MvPolynomial.mem_support_iff.mp hm₀ hQm0
    have hP_map : P.map (algebraMap k[X] (RatFunc k)) =
        MvPolynomial.C (algebraMap k[X] (RatFunc k) D) * Q := by
      ext m
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
      by_cases hm : m ∈ Q.support
      · exact hP_coeff m hm
      · have hQm : Q.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
        have hPm : P.coeff m = 0 := by
          dsimp only [P]
          rw [MvPolynomial.coeff_sum]
          simp only [MvPolynomial.coeff_monomial]
          exact Finset.sum_eq_zero fun m' hm' ↦
            ite_eq_right_iff.mpr fun heq ↦ absurd (heq ▸ hm') hm
        simp [hQm, hPm]
    refine ⟨r, P, hP_ne, HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_⟩
    rw [coe_diffPolyEval, hP_map, diffPolyEval_mul, hQ_eval, mul_zero, PowerSeries.coe_zero]
  · rintro ⟨r, P, hP_ne, hP_eval⟩
    refine ⟨r, P.map (algebraMap k[X] (RatFunc k)),
      fun h0 ↦ hP_ne (MvPolynomial.map_injective (algebraMap k[X] (RatFunc k)) hinj
        (h0.trans (map_zero _).symm)), ?_⟩
    rw [← coe_diffPolyEval, hP_eval, PowerSeries.coe_zero]

/-- Over field extensions `k → K`, `f : K⟦X⟧` is differentially transcendental in `K⸨X⸩` over
`RatFunc k` if and only if it is differentially transcendental in `K⟦X⟧` over `k[X]`. -/
@[simp]
theorem isDTranscendental_coe_iff {f : K⟦X⟧} :
    IsDTranscendental k (f : K⸨X⸩) ↔ PowerSeries.IsDTranscendental k f := by
  simp only [isDTranscendental_def, PowerSeries.isDTranscendental_def, isDAlgebraic_coe_iff]

/-- Every D-finite formal Laurent series over `k` is D-algebraic over `k`. -/
theorem IsDFinite.isDAlgebraic {f : K⸨X⸩} (hf : IsDFinite k f) : IsDAlgebraic k f := by
  classical
  obtain ⟨n, a, han, hsum⟩ := isDFinite_iff_exists_ode.mp hf
  have hinj := IsFractionRing.injective k[X] (RatFunc k)
  let Q : MvPolynomial (Fin (n + 1)) (RatFunc k) :=
    ∑ i : Fin (n + 1), MvPolynomial.C (algebraMap k[X] (RatFunc k) (a i)) * MvPolynomial.X i
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have hcoeff : Q.coeff (Finsupp.single (Fin.last n) (1 : ℕ)) = 0 := by simp [hQ0]
    dsimp only [Q] at hcoeff
    rw [MvPolynomial.coeff_sum] at hcoeff
    simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] at hcoeff
    rw [Finset.sum_eq_single (Fin.last n)
      (fun i _ hne ↦ by
        have hne' : Finsupp.single i (1 : ℕ) ≠ Finsupp.single (Fin.last n) 1 := fun h ↦ by
          have h1 := congrArg (fun m : Fin (n + 1) →₀ ℕ ↦ m i) h
          simp [hne] at h1
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne', mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h)] at hcoeff
    simp only [↓reduceIte, mul_one] at hcoeff
    exact (hinj.ne_iff' (map_zero _)).mpr han hcoeff
  refine ⟨n, Q, hQ_ne, ?_⟩
  dsimp only [Q]
  rw [diffPolyEval_sum]
  convert hsum using 2 with i _
  rw [diffPolyEval_mul, diffPolyEval_C, diffPolyEval_X,
    ← IsScalarTower.algebraMap_apply k[X] (RatFunc k) K⸨X⸩]

/-- Every D-finite formal Laurent series over `k` is D-algebraic over `k`. -/
theorem isDAlgebraic_of_isDFinite {f : K⸨X⸩} (hf : IsDFinite k f) : IsDAlgebraic k f := by
  exact hf.isDAlgebraic

/-- A differentially transcendental formal Laurent series is not D-finite. -/
theorem IsDTranscendental.not_isDFinite {f : K⸨X⸩} (hf : IsDTranscendental k f) :
    ¬ IsDFinite k f := by exact fun h ↦ hf.not_isDAlgebraic h.isDAlgebraic

/-- Every rational function in `RatFunc k` embedded into `K⸨X⸩` is D-algebraic over `k`. -/
theorem isDAlgebraic_ratFunc (r : RatFunc k) :
    IsDAlgebraic k (algebraMap (RatFunc k) K⸨X⸩ r) := by exact (isDFinite_ratFunc r).isDAlgebraic

/-- The zero Laurent series `0 : K⸨X⸩` is D-algebraic over `k`. -/
theorem isDAlgebraic_zero : IsDAlgebraic k (0 : K⸨X⸩) := by
  exact ⟨0, MvPolynomial.X 0, MvPolynomial.X_ne_zero 0, by simp⟩

/-- The unit Laurent series `1 : K⸨X⸩` is D-algebraic over `k`. -/
theorem isDAlgebraic_one : IsDAlgebraic k (1 : K⸨X⸩) := by
  simpa using isDAlgebraic_ratFunc (k := k) (K := K) 1

/-- Every formal Laurent series `f : K⸨X⸩` algebraic over `RatFunc k` is D-algebraic over `k`. -/
theorem isDAlgebraic_of_isAlgebraic {f : K⸨X⸩} (hf : IsAlgebraic (RatFunc k) f) :
    IsDAlgebraic k f := by exact (isDFinite_of_isAlgebraic hf).isDAlgebraic

/-- A differentially transcendental formal Laurent series is transcendental over `RatFunc k`. -/
theorem IsDTranscendental.not_isAlgebraic {f : K⸨X⸩} (hf : IsDTranscendental k f) :
    ¬ IsAlgebraic (RatFunc k) f := by
  exact fun h ↦ hf.not_isDAlgebraic (isDAlgebraic_of_isAlgebraic h)

end DAlgebraic

end LaurentSeries

/-! ### Part 4: Euler factorial series and strict hierarchy witnesses -/

namespace PowerSeries

section EulerFactorial

/-- The **Euler factorial power series** `∑_{n ≥ 0} n! Xⁿ` over a semiring `R`. -/
def eulerFactorialSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  mk fun n ↦ (n.factorial : R)

/-- Unfolding lemma for `PowerSeries.eulerFactorialSeries`. -/
theorem eulerFactorialSeries_def (R : Type*) [Semiring R] :
    eulerFactorialSeries R = mk fun n ↦ (n.factorial : R) := by rfl

@[simp]
theorem coeff_eulerFactorialSeries {R : Type*} [Semiring R] (n : ℕ) :
    coeff n (eulerFactorialSeries R) = (n.factorial : R) := by
  rw [eulerFactorialSeries_def, coeff_mk]

@[simp]
theorem constantCoeff_eulerFactorialSeries {R : Type*} [Semiring R] :
    constantCoeff (eulerFactorialSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_eulerFactorialSeries, Nat.factorial_zero, Nat.cast_one]

/-- The Euler factorial series `E(X) = ∑_{n ≥ 0} n! Xⁿ` satisfies the first-order inhomogeneous
linear differential equation `X² E'(X) + (X - 1) E(X) + 1 = 0` over any commutative ring `R`. -/
theorem eulerFactorialSeries_ade {R : Type*} [CommRing R] :
    X ^ 2 * d⁄dX (eulerFactorialSeries R) + (X - 1) * eulerFactorialSeries R + 1 = 0 := by
  have hX1 : (X : R⟦X⟧) * eulerFactorialSeries R = X ^ 1 * eulerFactorialSeries R := by
    rw [pow_one]
  ext n
  rw [map_zero, map_add, map_add, sub_mul, one_mul, map_sub, hX1]
  rcases n with _ | _ | n
  · simp [coeff_X_pow_mul', coeff_zero_eq_constantCoeff]
  · simp [coeff_X_pow_mul']
  · simp only [coeff_X_pow_mul', show (2 : ℕ) ≤ n + 2 by omega, show (1 : ℕ) ≤ n + 2 by omega,
      ↓reduceIte, show n + 2 - 2 = n by omega, show n + 2 - 1 = n + 1 by omega,
      coeff_derivative, coeff_eulerFactorialSeries, coeff_one,
      ite_eq_right_iff.mpr fun h : n + 2 = 0 ↦ absurd h (by omega), Nat.factorial_succ (n + 1)]
    push_cast
    ring

/-- Differentiating `X² E' + (X - 1) E + 1 = 0` yields the second-order homogeneous linear ODE
`X² E''(X) + (3 X - 1) E'(X) + E(X) = 0` over any commutative ring `R`. -/
theorem eulerFactorialSeries_linear_ode {R : Type*} [CommRing R] :
    X ^ 2 * (d⁄dX)^[2] (eulerFactorialSeries R) +
      (C 3 * X - 1) * d⁄dX (eulerFactorialSeries R) + eulerFactorialSeries R = 0 := by
  have h0 := congrArg (d⁄dX) (eulerFactorialSeries_ade (R := R))
  rw [map_zero, map_add, map_add, derivative_one, add_zero, Derivation.leibniz,
    Derivation.leibniz, sq X, Derivation.leibniz, derivative_X, map_sub, derivative_X,
    derivative_one] at h0
  simp only [smul_eq_mul] at h0
  have hiter : d⁄dX (d⁄dX (eulerFactorialSeries R)) = (d⁄dX)^[2] (eulerFactorialSeries R) := rfl
  have h3 : (C (3 : R) : R⟦X⟧) = 1 + 1 + 1 := by
    rw [← map_one C, ← map_add, ← map_add]
    norm_num
  rw [hiter] at h0
  rw [h3]
  linear_combination h0

/-- The Euler factorial series `eulerFactorialSeries K` is D-finite over any base field `k`. -/
theorem isDFinite_eulerFactorialSeries {k K : Type*} [Field k] [CommRing K] [Algebra k K] :
    IsDFinite k (eulerFactorialSeries K) := by
  refine isDFinite_def.mpr ⟨2, ![1, Polynomial.C 3 * Polynomial.X - 1, Polynomial.X ^ 2], ?_, ?_⟩
  · intro h0
    have hcoeff : (0 : k[X]).coeff 2 = 0 := Polynomial.coeff_zero 2
    rw [← h0] at hcoeff
    simp at hcoeff
  · rw [Fin.sum_univ_three]
    change (1 : k[X]) • (d⁄dX)^[0] (eulerFactorialSeries K) +
      (Polynomial.C 3 * Polynomial.X - 1 : k[X]) • (d⁄dX)^[1] (eulerFactorialSeries K) +
      (Polynomial.X ^ 2 : k[X]) • (d⁄dX)^[2] (eulerFactorialSeries K) = 0
    rw [Function.iterate_zero_apply, one_smul, Function.iterate_one, polynomial_X_pow_smul]
    have h1 : (Polynomial.C (3 : k) * Polynomial.X - 1 : k[X]) • d⁄dX (eulerFactorialSeries K) =
        (C 3 * X - 1) * d⁄dX (eulerFactorialSeries K) := by
      rw [Algebra.smul_def, map_sub, map_mul, map_one]
      have hC : algebraMap k[X] K⟦X⟧ (Polynomial.C 3) = C 3 := by
        ext n
        simp [map_ofNat]
      have hX : algebraMap k[X] K⟦X⟧ Polynomial.X = X := by
        ext n
        simp [PowerSeries.algebraMap_apply', coeff_X]
      rw [hC, hX]
    rw [h1]
    linear_combination eulerFactorialSeries_linear_ode (R := K)

/-- The Euler factorial series `eulerFactorialSeries K` is D-algebraic over any nontrivial
commutative base ring `k`. -/
theorem isDAlgebraic_eulerFactorialSeries {k K : Type*} [CommRing k] [Nontrivial k] [CommRing K]
    [Algebra k K] : IsDAlgebraic k (eulerFactorialSeries K) := by
  let P : MvPolynomial (Fin 2) k[X] :=
    MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 1 +
      MvPolynomial.C (Polynomial.X - 1) * MvPolynomial.X 0 + 1
  have hP_ne : P ≠ 0 := by
    intro hP0
    have heval := congrArg (fun Q ↦ (MvPolynomial.eval ![0, 1] Q).coeff 2) hP0
    simp [P, Polynomial.coeff_one] at heval
  refine isDAlgebraic_def.mpr ⟨1, P, hP_ne, ?_⟩
  dsimp only [P]
  simp only [diffPolyEval_add, diffPolyEval_mul, diffPolyEval_pow, diffPolyEval_sub,
    diffPolyEval_C, diffPolyEval_X, diffPolyEval_one, Fin.val_zero, Fin.val_one,
    Function.iterate_zero_apply, Function.iterate_one, map_pow, map_sub, map_one]
  have hX : algebraMap k[X] K⟦X⟧ Polynomial.X = X := by
    ext n
    simp [PowerSeries.algebraMap_apply', coeff_X]
  rw [hX]
  exact eulerFactorialSeries_ade

/-- Over `ℂ`, the Euler factorial series `∑_{n ≥ 0} n! Xⁿ` has radius of convergence `0`, showing
that a formal power series can be both D-finite and D-algebraic while diverging at every nonzero
complex number. -/
@[simp]
theorem radius_eulerFactorialSeries_complex :
    (eulerFactorialSeries ℂ).radius = 0 := by
  by_contra hne
  obtain ⟨r, hr_pos, hrest⟩ := radius_pos_iff.mp (pos_iff_ne_zero.mpr hne)
  obtain ⟨A, _, hA⟩ := hrest.exists_nonneg_norm_coeff_mul_pow_le
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
  have hNr : 1 < (N : ℝ) * r := (div_lt_iff₀ hr_pos).mp hN
  let u : ℕ → ℝ := fun m ↦ ((N + m).factorial : ℝ) * r ^ (N + m)
  have hu0_pos : 0 < u 0 := by dsimp only [u]; positivity
  have hu_ge : ∀ m : ℕ, u 0 + (m : ℝ) * (r * u 0) ≤ u m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hum_ge : u 0 ≤ u m := by
        have hnonneg : 0 ≤ (m : ℝ) * (r * u 0) := by positivity
        linarith
      have hstep : u (m + 1) = (((N + (m + 1) : ℕ) : ℝ) * r) * u m := by
        dsimp only [u]
        rw [← Nat.add_assoc, Nat.factorial_succ (N + m), pow_succ]
        push_cast
        ring
      have hfactor : 1 + r ≤ ((N + (m + 1) : ℕ) : ℝ) * r := by
        have hm_nonneg : 0 ≤ (m : ℝ) * r := by positivity
        push_cast
        nlinarith
      have hmul : (1 + r) * u m ≤ u (m + 1) := by
        rw [hstep]
        exact mul_le_mul_of_nonneg_right hfactor (le_trans hu0_pos.le hum_ge)
      push_cast
      nlinarith
  obtain ⟨M, hM⟩ := exists_nat_gt (A / (r * u 0))
  have hgt : A < u M := by
    have hMr : A < (M : ℝ) * (r * u 0) := (div_lt_iff₀ (mul_pos hr_pos hu0_pos)).mp hM
    linarith [hu_ge M]
  have hAM := hA (N + M)
  rw [coeff_eulerFactorialSeries, Complex.norm_natCast, abs_of_pos hr_pos] at hAM
  linarith

end EulerFactorial

section HierarchySeparation

private theorem charZero_of_ratAlgebra {K : Type*} [Ring K] [Nontrivial K] [Algebra ℚ K] :
    CharZero K :=
  charZero_of_inj_zero fun n hn ↦ by
    have hq : (n : ℚ) = 0 := (algebraMap ℚ K).injective (by simp [hn])
    exact Nat.cast_eq_zero.mp hq

/-- Over any characteristic-zero field `k` (equipped with `[Algebra ℚ k]`), the formal exponential
series `exp k : k⟦X⟧` is transcendental over `k[X]`, separating `IsDFinite` from `IsAlgebraic`. -/
private theorem not_isAlgebraic_exp {k : Type*} [Field k] [Algebra ℚ k] :
    ¬ IsAlgebraic k[X] (exp k) := by
  have : CharZero k := charZero_of_ratAlgebra
  rw [← isAlgebraic_coe_iff]
  intro halg
  let e : k⸨X⸩ := ((exp k : k⟦X⟧) : k⸨X⸩)
  have hint : IsIntegral (RatFunc k) e := isAlgebraic_iff_isIntegral.mp halg
  have he_ne : e ≠ 0 := fun h0 ↦ one_ne_zero (α := k) <| by
    have h0' : exp k = 0 :=
      HahnSeries.ofPowerSeries_injective (h0.trans PowerSeries.coe_zero.symm)
    simpa [h0'] using (constantCoeff_exp (A := k)).symm
  have hexp' : LaurentSeries.derivative k e = e := by
    dsimp only [e]; rw [← coe_derivative, derivative_exp]
  let P : Polynomial (RatFunc k) := minpoly (RatFunc k) e
  have hP_monic : P.Monic := minpoly.monic hint
  have hP_irred : Irreducible P := minpoly.irreducible hint
  have hP_eval : Polynomial.aeval e P = 0 := minpoly.aeval (RatFunc k) e
  let d : ℕ := P.natDegree
  have hd_pos : 0 < d := minpoly.natDegree_pos hint
  have hc0_ne : P.coeff 0 ≠ 0 := by
    intro hc0
    obtain ⟨Q, hQ⟩ := Polynomial.X_dvd_iff.mpr hc0
    rcases hP_irred.isUnit_or_isUnit hQ with huX | huQ
    · exact Polynomial.not_isUnit_X huX
    · have hdegP : P.natDegree = 1 := by
        rw [hQ, Polynomial.natDegree_mul Polynomial.X_ne_zero (IsUnit.ne_zero huQ),
          Polynomial.natDegree_X, Polynomial.natDegree_eq_zero_of_isUnit huQ]
      have hP_eq : P = Polynomial.X := by
        ext m
        rcases m with _ | _ | m
        · simp [hc0]
        · change P.coeff 1 = Polynomial.X.coeff 1
          rw [Polynomial.coeff_X_one, ← hdegP, hP_monic.coeff_natDegree]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Polynomial.natDegree_X]; omega)]
      rw [hP_eq, Polynomial.aeval_X] at hP_eval
      exact he_ne hP_eval
  let ratDeriv : RatFunc k → RatFunc k := fun r ↦
    (algebraMap k[X] (RatFunc k) (Polynomial.derivative r.num) *
        algebraMap k[X] (RatFunc k) r.denom -
      algebraMap k[X] (RatFunc k) r.num *
        algebraMap k[X] (RatFunc k) (Polynomial.derivative r.denom)) /
      (algebraMap k[X] (RatFunc k) r.denom) ^ 2
  have hratDeriv : ∀ r : RatFunc k,
      LaurentSeries.derivative k (algebraMap (RatFunc k) k⸨X⸩ r) =
        algebraMap (RatFunc k) k⸨X⸩ (ratDeriv r) := fun r ↦ by
    dsimp only [ratDeriv]
    conv_lhs => rw [← RatFunc.num_div_denom r]
    simp only [map_div₀, map_sub, map_mul, map_pow,
      ← IsScalarTower.algebraMap_apply k[X] (RatFunc k) k⸨X⸩,
      LaurentSeries.derivative_div, LaurentSeries.derivative_algebraMap_polynomial]
  have he_pow_deriv : ∀ j : ℕ,
      LaurentSeries.derivative k (e ^ j) =
        algebraMap (RatFunc k) k⸨X⸩ (algebraMap k (RatFunc k) (j : k)) * e ^ j := fun j ↦ by
    induction j with
    | zero =>
      rw [pow_zero, ← PowerSeries.coe_one, ← PowerSeries.coe_derivative,
        PowerSeries.derivative_one, PowerSeries.coe_zero]
      simp
    | succ j ih =>
      rw [pow_succ, LaurentSeries.derivative_mul, ih, hexp', mul_assoc, ← pow_succ,
        Nat.cast_succ, map_add, map_one, map_add, map_one, add_mul, one_mul]
  let Q : Polynomial (RatFunc k) :=
    ∑ j ∈ Finset.range d, Polynomial.monomial j
      (ratDeriv (P.coeff j) + algebraMap k (RatFunc k) ((j : k) - (d : k)) * P.coeff j)
  have hQ_eval : Polynomial.aeval e Q = 0 := by
    have hP_sum : Polynomial.aeval e P =
        e ^ d + ∑ j ∈ Finset.range d, algebraMap (RatFunc k) k⸨X⸩ (P.coeff j) * e ^ j := by
      rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, add_comm,
        hP_monic.coeff_natDegree, one_smul]
      exact congrArg (e ^ d + ·) (Finset.sum_congr rfl fun j _ ↦ Algebra.smul_def _ _)
    have hD0 : LaurentSeries.derivative k (Polynomial.aeval e P) = 0 := by rw [hP_eval, map_zero]
    rw [hP_sum, map_add, map_sum, he_pow_deriv d] at hD0
    have hterm : ∀ j ∈ Finset.range d,
        LaurentSeries.derivative k (algebraMap (RatFunc k) k⸨X⸩ (P.coeff j) * e ^ j) =
          algebraMap (RatFunc k) k⸨X⸩
            (ratDeriv (P.coeff j) + algebraMap k (RatFunc k) (j : k) * P.coeff j) * e ^ j := by
      intro j _
      rw [LaurentSeries.derivative_mul, hratDeriv, he_pow_deriv j, map_add, map_mul, add_mul]
      ring
    rw [Finset.sum_congr rfl hterm] at hD0
    have hd_mul : algebraMap (RatFunc k) k⸨X⸩ (algebraMap k (RatFunc k) (d : k)) *
        Polynomial.aeval e P = 0 := by rw [hP_eval, mul_zero]
    rw [hP_sum, mul_add, Finset.mul_sum] at hd_mul
    have hdiff := sub_eq_zero.mpr (hD0.trans hd_mul.symm)
    dsimp only [Q]
    rw [map_sum]
    convert hdiff using 1
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.aeval_monomial, map_add, map_mul, map_sub, map_sub, map_add, map_mul]
    ring
  have hQ_zero : Q = 0 := by
    by_contra hQ_ne
    have hQ_deg : Q.natDegree ≤ d - 1 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
      dsimp only [Q]
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
      exact Finset.sum_eq_zero fun j hj ↦ ite_eq_right_iff.mpr fun hjm ↦ by
        have hjd : j < d := Finset.mem_range.mp hj
        omega
    have hd_le : d ≤ Q.natDegree :=
      Polynomial.natDegree_le_of_dvd (minpoly.dvd (RatFunc k) e hQ_eval) hQ_ne
    omega
  have hQ0 : Q.coeff 0 = 0 := by simp [hQ_zero]
  dsimp only [Q] at hQ0
  rw [Polynomial.finsetSum_coeff] at hQ0
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply] at hQ0
  rw [Finset.sum_eq_single 0 (fun j _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hne)
    (fun h ↦ absurd (Finset.mem_range.mpr hd_pos) h),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Nat.cast_zero, zero_sub, map_neg] at hQ0
  set p : k[X] := (P.coeff 0).num with hp_def
  set q : k[X] := (P.coeff 0).denom with hq_def
  have hp_ne : p ≠ 0 := RatFunc.num_ne_zero hc0_ne
  have hq_ne : q ≠ 0 := RatFunc.denom_ne_zero (P.coeff 0)
  have hinj := IsFractionRing.injective k[X] (RatFunc k)
  have hq_map_ne : algebraMap k[X] (RatFunc k) q ≠ 0 := (hinj.ne_iff' (map_zero _)).mpr hq_ne
  have hrel : Polynomial.derivative p * q - p * Polynomial.derivative q =
      Polynomial.C (d : k) * (p * q) := hinj <| by
    have h1 : ratDeriv (P.coeff 0) = algebraMap k (RatFunc k) (d : k) * P.coeff 0 :=
      eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, neg_mul] using hQ0)
    dsimp only [ratDeriv] at h1
    rw [← hp_def, ← hq_def] at h1
    have hpq : P.coeff 0 = algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) q :=
      (RatFunc.num_div_denom (P.coeff 0)).symm
    have h2 := congrArg (· * (algebraMap k[X] (RatFunc k) q) ^ 2) h1
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hq_map_ne), hpq] at h2
    have hC : algebraMap k (RatFunc k) (d : k) =
        algebraMap k[X] (RatFunc k) (Polynomial.C (d : k)) := rfl
    rw [map_sub, map_mul, map_mul, map_mul, map_mul, h2, hC, sq, ← mul_assoc,
      mul_assoc (algebraMap k[X] (RatFunc k) (Polynomial.C (d : k))),
      div_mul_cancel₀ _ hq_map_ne, mul_assoc]
  have hd_ne : (d : k) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hrhs_ne : Polynomial.C (d : k) * (p * q) ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr hd_ne) (mul_ne_zero hp_ne hq_ne)
  by_cases hdeg0 : p.natDegree = 0 ∧ q.natDegree = 0
  · rw [Polynomial.derivative_of_natDegree_zero hdeg0.1,
      Polynomial.derivative_of_natDegree_zero hdeg0.2, zero_mul, mul_zero, sub_self] at hrel
    exact hrhs_ne hrel.symm
  · have hsum_pos : 0 < p.natDegree + q.natDegree := by omega
    have hdeg_rhs : (Polynomial.C (d : k) * (p * q)).natDegree = p.natDegree + q.natDegree := by
      rw [Polynomial.natDegree_C_mul hd_ne, Polynomial.natDegree_mul hp_ne hq_ne]
    have hlt_mul : ∀ (u v : k[X]), u ≠ 0 → v ≠ 0 → 0 < u.natDegree + v.natDegree →
        (Polynomial.derivative u * v).natDegree < u.natDegree + v.natDegree :=
      fun u v _ hv huv ↦ by
        by_cases hu' : Polynomial.derivative u = 0
        · simp [hu', huv]
        · rw [Polynomial.natDegree_mul hu' hv]
          have hu_pos : 0 < u.natDegree := by
            by_contra hu0
            exact hu' (Polynomial.derivative_of_natDegree_zero (Nat.eq_zero_of_not_pos hu0))
          have hle := Polynomial.natDegree_derivative_le u
          omega
    have hlt1 := hlt_mul p q hp_ne hq_ne hsum_pos
    have hlt2 : (p * Polynomial.derivative q).natDegree < p.natDegree + q.natDegree := by
      rw [mul_comm, add_comm]
      exact hlt_mul q p hq_ne hp_ne (by omega)
    have hdeg_lhs := lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt hlt1 hlt2)
    rw [hrel, hdeg_rhs] at hdeg_lhs
    exact lt_irrefl _ hdeg_lhs

/-- The formal power series `(2 - exp K)⁻¹ : K⟦X⟧` over a field `K` receiving `ℚ`, providing a
canonical witness that is differentially algebraic over constants `K` (hence D-algebraic over `K`)
yet not D-finite over `K`. -/
noncomputable def invTwoSubExp (K : Type*) [Field K] [Algebra ℚ K] : K⟦X⟧ :=
  (C 2 - exp K)⁻¹

/-- Unfolding lemma for `PowerSeries.invTwoSubExp`. -/
theorem invTwoSubExp_def (K : Type*) [Field K] [Algebra ℚ K] :
    invTwoSubExp K = (C 2 - exp K)⁻¹ := by rfl

private theorem mul_invTwoSubExp {K : Type*} [Field K] [Algebra ℚ K] :
    (C 2 - exp K) * invTwoSubExp K = 1 := by
  rw [invTwoSubExp_def]
  apply PowerSeries.mul_inv_cancel
  rw [map_sub, constantCoeff_C, constantCoeff_exp]
  norm_num

@[simp]
theorem constantCoeff_invTwoSubExp {K : Type*} [Field K] [Algebra ℚ K] :
    constantCoeff (invTwoSubExp K) = 1 := by
  have h := congrArg constantCoeff (mul_invTwoSubExp (K := K))
  rw [map_mul, map_sub, constantCoeff_C, constantCoeff_exp, map_one] at h
  linear_combination h

/-- The series `g = (2 - exp K)⁻¹` satisfies the autonomous Riccati differential equation
`d⁄dX g = 2 g² - g`. -/
theorem derivative_invTwoSubExp {K : Type*} [Field K] [Algebra ℚ K] :
    d⁄dX (invTwoSubExp K) = C 2 * invTwoSubExp K ^ 2 - invTwoSubExp K := by
  have hmul := mul_invTwoSubExp (K := K)
  have hderiv := congrArg (d⁄dX) hmul
  rw [derivative_one, Derivation.leibniz, map_sub, derivative_C, derivative_exp,
    zero_sub] at hderiv
  simp only [smul_eq_mul] at hderiv
  have hexp_mul : exp K * invTwoSubExp K = C 2 * invTwoSubExp K - 1 := by linear_combination -hmul
  have h1 : (C 2 - exp K) * d⁄dX (invTwoSubExp K) = C 2 * invTwoSubExp K - 1 := by
    linear_combination hderiv + hexp_mul
  calc d⁄dX (invTwoSubExp K)
      = invTwoSubExp K * (C 2 - exp K) * d⁄dX (invTwoSubExp K) := by
        rw [mul_comm (invTwoSubExp K), hmul, one_mul]
    _ = invTwoSubExp K * ((C 2 - exp K) * d⁄dX (invTwoSubExp K)) := mul_assoc _ _ _
    _ = invTwoSubExp K * (C 2 * invTwoSubExp K - 1) := by rw [h1]
    _ = C 2 * invTwoSubExp K ^ 2 - invTwoSubExp K := by ring

/-- The series `(2 - exp K)⁻¹` is differentially algebraic over constants `K` with respect to
`PowerSeries.derivative`. -/
theorem isDifferentiallyAlgebraic_invTwoSubExp {K : Type*} [Field K] [Algebra ℚ K] :
    (PowerSeries.derivative (R := K)).IsDifferentiallyAlgebraic (invTwoSubExp K) := by
  rw [Derivation.isDifferentiallyAlgebraic_iff_exists_fin_mvPolynomial]
  let Q : MvPolynomial (Fin 2) K :=
    MvPolynomial.X 1 - MvPolynomial.C 2 * MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have heval := congrArg (MvPolynomial.eval ![0, 1]) hQ0
    simp [Q] at heval
  refine ⟨1, Q, hQ_ne, ?_⟩
  dsimp only [Q]
  simp only [map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    Fin.val_zero, Fin.val_one, Function.iterate_zero_apply, Function.iterate_one]
  have hC2 : algebraMap K K⟦X⟧ 2 = C 2 := rfl
  rw [hC2, derivative_invTwoSubExp]
  ring

/-- The series `(2 - exp K)⁻¹` is D-algebraic over `K`. -/
theorem isDAlgebraic_invTwoSubExp {K : Type*} [Field K] [Algebra ℚ K] :
    IsDAlgebraic K (invTwoSubExp K) := by
  exact isDAlgebraic_of_isDifferentiallyAlgebraic isDifferentiallyAlgebraic_invTwoSubExp

private theorem derivative_aeval {K : Type*} [CommRing K] (p : K[X]) (g : K⟦X⟧) :
    d⁄dX (Polynomial.aeval g p) = Polynomial.aeval g (Polynomial.derivative p) * d⁄dX g := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, add_mul]
  | monomial n c =>
    have hpow : ∀ m : ℕ, d⁄dX (g ^ m) = (m : K⟦X⟧) * g ^ (m - 1) * d⁄dX g := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih]
        cases m with
        | zero => simp
        | succ m => simp only [Nat.add_sub_cancel, Nat.cast_succ]; rw [pow_succ]; ring
    rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul]
    have hC : algebraMap K K⟦X⟧ c = C c := rfl
    rw [hC, derivative_C, mul_zero, add_zero, hpow]
    cases n with
    | zero => simp
    | succ n =>
      rw [Polynomial.aeval_monomial, map_mul, map_natCast, hC, Nat.add_sub_cancel]
      push_cast
      ring

private noncomputable def riccatiPoly (K : Type*) [CommRing K] : ℕ → K[X]
  | 0 => Polynomial.X
  | m + 1 => (Polynomial.C 2 * Polynomial.X ^ 2 - Polynomial.X) *
      Polynomial.derivative (riccatiPoly K m)

private theorem iterate_derivative_invTwoSubExp {K : Type*} [Field K] [Algebra ℚ K] (m : ℕ) :
    (d⁄dX)^[m] (invTwoSubExp K) = Polynomial.aeval (invTwoSubExp K) (riccatiPoly K m) := by
  induction m with
  | zero => simp [riccatiPoly]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, derivative_aeval, derivative_invTwoSubExp, riccatiPoly,
      map_mul, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    have hC2 : algebraMap K K⟦X⟧ 2 = C 2 := rfl
    rw [hC2, mul_comm]

private theorem natDegree_and_leadingCoeff_riccatiPoly {K : Type*} [Field K] [Algebra ℚ K]
    (m : ℕ) :
    (riccatiPoly K m).natDegree = m + 1 ∧
      (riccatiPoly K m).leadingCoeff = (2 : K) ^ m * (m.factorial : K) := by
  have : CharZero K := charZero_of_ratAlgebra
  induction m with
  | zero => simp [riccatiPoly]
  | succ m ih =>
    obtain ⟨hdeg, hlead⟩ := ih
    have hquad_deg : (Polynomial.C (2 : K) * Polynomial.X ^ 2 - Polynomial.X).natDegree = 2 := by
      compute_degree!
    have hquad_lead :
        (Polynomial.C (2 : K) * Polynomial.X ^ 2 - Polynomial.X).leadingCoeff = 2 := by
      rw [Polynomial.leadingCoeff, hquad_deg]
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
    have hquad_ne : (Polynomial.C (2 : K) * Polynomial.X ^ 2 - Polynomial.X) ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.leadingCoeff_zero] at hquad_lead
      norm_num at hquad_lead
    have hderiv_coeff : (Polynomial.derivative (riccatiPoly K m)).coeff m =
        ((m + 1 : ℕ) : K) * (riccatiPoly K m).leadingCoeff := by
      rw [Polynomial.coeff_derivative, Polynomial.leadingCoeff, hdeg]
      push_cast
      ring
    have hderiv_coeff_ne : (Polynomial.derivative (riccatiPoly K m)).coeff m ≠ 0 := by
      rw [hderiv_coeff, hlead]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
        (mul_ne_zero (pow_ne_zero m two_ne_zero)
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)))
    have hderiv_ne : Polynomial.derivative (riccatiPoly K m) ≠ 0 := fun h0 ↦
      hderiv_coeff_ne (by simp [h0])
    have hderiv_deg : (Polynomial.derivative (riccatiPoly K m)).natDegree = m :=
      le_antisymm (by have := Polynomial.natDegree_derivative_le (riccatiPoly K m); omega)
        (Polynomial.le_natDegree_of_ne_zero hderiv_coeff_ne)
    rw [riccatiPoly]
    refine ⟨by rw [Polynomial.natDegree_mul hquad_ne hderiv_ne, hquad_deg, hderiv_deg]; omega, ?_⟩
    rw [Polynomial.leadingCoeff_mul, hquad_lead, Polynomial.leadingCoeff, hderiv_deg,
      hderiv_coeff, hlead, Nat.factorial_succ, pow_succ]
    push_cast
    ring

/-- The series `(2 - exp K)⁻¹` is **not** D-finite over `K`, establishing the strictness of the
inclusion `IsDFinite K f → IsDAlgebraic K f`. -/
theorem not_isDFinite_invTwoSubExp {K : Type*} [Field K] [Algebra ℚ K] :
    ¬ IsDFinite K (invTwoSubExp K) := by
  have : CharZero K := charZero_of_ratAlgebra
  intro hdf
  obtain ⟨n, p, hpn, hsum⟩ := isDFinite_def.mp hdf
  let g := invTwoSubExp K
  let B : Polynomial K[X] :=
    ∑ i : Fin (n + 1), Polynomial.C (p i) * (riccatiPoly K i).map Polynomial.C
  have hB_coeff : B.coeff (n + 1) =
      p (Fin.last n) * Polynomial.C ((2 : K) ^ n * (n.factorial : K)) := by
    dsimp only [B]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_map]
    rw [Finset.sum_eq_single (Fin.last n)
      (fun i _ hne ↦ by
        have hi_lt : (i : ℕ) < n := Fin.val_lt_last hne
        have hdeg := (natDegree_and_leadingCoeff_riccatiPoly (K := K) i).1
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    obtain ⟨hdeg, hlead⟩ := natDegree_and_leadingCoeff_riccatiPoly (K := K) n
    rw [Fin.val_last, ← hdeg, ← Polynomial.leadingCoeff, hlead]
  have hB_ne : B ≠ 0 := fun hB0 ↦ by
    have h0 : B.coeff (n + 1) = 0 := by simp [hB0]
    rw [hB_coeff] at h0
    have hc_ne : ((2 : K) ^ n * (n.factorial : K)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero n two_ne_zero) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    exact mul_ne_zero hpn (Polynomial.C_ne_zero.mpr hc_ne) h0
  have hB_eval : Polynomial.aeval g B = 0 := by
    dsimp only [B]
    rw [map_sum]
    convert hsum using 2 with i _
    rw [map_mul, Polynomial.aeval_C, ← Algebra.smul_def, iterate_derivative_invTwoSubExp]
    congr 1
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap K[X] K⟦X⟧).comp Polynomial.C = algebraMap K K⟦X⟧ := by
      ext c m; simp [PowerSeries.algebraMap_apply']
    rw [hcomp, ← Polynomial.aeval_def]
  have hg_alg : IsAlgebraic K[X] g := ⟨B, hB_ne, hB_eval⟩
  have hinv_alg : IsAlgebraic K[X] (C 2 - exp K) := by
    have hgg : g * g⁻¹ = 1 := PowerSeries.mul_inv_cancel g (by simp [g])
    have hginv : g⁻¹ = C 2 - exp K := by
      calc g⁻¹ = 1 * g⁻¹ := (one_mul _).symm
        _ = ((C 2 - exp K) * g) * g⁻¹ := by rw [mul_invTwoSubExp]
        _ = (C 2 - exp K) * (g * g⁻¹) := mul_assoc _ _ _
        _ = C 2 - exp K := by rw [hgg, mul_one]
    rw [← hginv]
    exact isAlgebraic_inv_of_isAlgebraic hg_alg (by simp [g])
  have hexp_alg : IsAlgebraic K[X] (exp K) := by
    have h1 := isAlgebraic_add_of_isAlgebraic (isAlgebraic_algebraMap (Polynomial.C 2))
      (isAlgebraic_mul_of_isAlgebraic (isAlgebraic_algebraMap (-1)) hinv_alg)
    have hsimp : algebraMap K[X] K⟦X⟧ (Polynomial.C 2) +
        algebraMap K[X] K⟦X⟧ (-1) * (C 2 - exp K) = exp K := by
      have hC2 : algebraMap K[X] K⟦X⟧ (Polynomial.C 2) = C 2 := by
        ext m; simp [PowerSeries.algebraMap_apply']
      rw [hC2, map_neg, map_one]
      ring
    rwa [hsimp] at h1
  exact not_isAlgebraic_exp hexp_alg

end HierarchySeparation

end PowerSeries
