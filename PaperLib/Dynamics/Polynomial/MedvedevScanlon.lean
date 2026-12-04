/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Variables
public import PaperLib.Dynamics.Polynomial.Disintegrated

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Div
import PaperLib.Meta.Megatheorem

/-!
# Dynamical Pullbacks, Invariant Hypersurfaces, and Medvedev–Scanlon Classification

This module develops coordinatewise dynamical pullbacks (`PaperLib.MvPolynomial.dynPullback`) and
irreducible invariant hypersurfaces (`PaperLib.MvPolynomial.IsInvariantHypersurface`) for split
polynomial self-maps $(f_0, g_1, \dots, g_n) : \mathbb{A}^{n+1} \to \mathbb{A}^{n+1}$, states the
unified Medvedev–Scanlon–Pakovich polynomial-parametrization megatheorem for invariant
hypersurfaces over algebraically closed fields of characteristic zero
(`PaperLib.MvPolynomial.medvedevScanlon_invariantHypersurface_param`), derives both the general
semi-conjugacy theorem (`PaperLib.MvPolynomial.medvedevScanlon_invariantHypersurface`) and the
diagonal graph classification
(`PaperLib.MvPolynomial.medvedevScanlon_diagonal_invariantHypersurface`) as
`@[megatheorem_corollary]` theorems (the latter via an elementary char-0 polynomial
semiconjugacy factorization argument and multivariate division), derives further disintegrated
family and pair specializations, and establishes geometric invariance, base-case witnesses, and
hypothesis-sharpness counterexamples under standard Lean axioms (`propext`, `Classical.choice`,
(`Quot.sound`) demonstrating that `PaperLib.Polynomial.IsIterateOfDisintegrated` is strictly
indispensable.

## Main definitions

* `PaperLib.MvPolynomial.dynPullback`: the $R$-algebra endomorphism
  $P(X_0, X_1, \dots, X_n) \mapsto P(f_0(X_0), g_1(X_1), \dots, g_n(X_n))$ on
  `MvPolynomial (Fin (n + 1)) R`.
* `PaperLib.MvPolynomial.IsInvariantHypersurface`: predicate that $P \in R[X_0, \dots, X_n]$ is
  irreducible and divides its dynamical pullback `dynPullback f₀ g P`.

## Main results

* `PaperLib.MvPolynomial.aeval_dynPullback`, `PaperLib.MvPolynomial.eval_dynPullback`:
  evaluation laws for dynamical pullbacks.
* `PaperLib.MvPolynomial.IsInvariantHypersurface.aeval_eq_zero_of_aeval_eq_zero`,
  `PaperLib.MvPolynomial.IsInvariantHypersurface.eval_eq_zero_of_eval_eq_zero`,
  `PaperLib.MvPolynomial.isInvariantHypersurface_X_one_sub_X_two`,
  `PaperLib.MvPolynomial.not_isInvariantHypersurface_one`,
  `PaperLib.MvPolynomial.not_isInvariantHypersurface_X_one_sub_X_two_sub_one`,
  `PaperLib.MvPolynomial.not_isInvariantHypersurface_X_one_sub_X_two_add_one`: geometric
  forward-pullback invariance and positive/negative witnesses under standard Lean axioms.
* `PaperLib.MvPolynomial.medvedevScanlon_invariantHypersurface_param`: unified Medvedev–Scanlon–
  Pakovich polynomial-parametrization megatheorem for irreducible invariant hypersurfaces of
  $(X^d, g_1, \dots, g_n)$ with each $g_i$ a positive iterate of a disintegrated polynomial.
* `PaperLib.MvPolynomial.medvedevScanlon_invariantHypersurface`: Medvedev–Scanlon
  invariant-hypersurface semi-conjugacy theorem, proved as a `@[megatheorem_corollary]` from
  `medvedevScanlon_invariantHypersurface_param`.
* `PaperLib.MvPolynomial.medvedevScanlon_diagonal_invariantHypersurface`: Medvedev–Scanlon
  diagonal invariant-hypersurface graph classification for $(X^d, g, \dots, g)$, proved as a
  `@[megatheorem_corollary]` from `medvedevScanlon_invariantHypersurface_param`.
* `PaperLib.MvPolynomial.exists_isSemiConjugate_of_isInvariantHypersurface_disintegrated`,
  `PaperLib.MvPolynomial.exists_isSemiConjugate_pair_of_isInvariantHypersurface`,
  `PaperLib.MvPolynomial.exists_comm_of_isInvariantHypersurface_diagonal_disintegrated`:
  `@[megatheorem_corollary]` ergonomic specializations.
* `PaperLib.MvPolynomial.isInvariantHypersurface_X_zero_sub_X_one_X_sq`,
  `PaperLib.MvPolynomial.isInvariantHypersurface_X_one_sq_sub_X_two_cube`,
  `PaperLib.MvPolynomial.not_exists_graph_eq_X_one_sq_sub_X_two_cube`: hypothesis-sharpness
  theorems under standard Lean axioms showing that omitting
  `PaperLib.Polynomial.IsIterateOfDisintegrated` falsifies the Medvedev–Scanlon classification
  theorems.

## References

* A. Medvedev and T. Scanlon, *Invariant varieties for polynomial dynamical systems*,
  Ann. of Math. (2) **179** (2014), no. 1, 81–177, Theorem 2.30, Proposition 2.34, and
  Theorem 6.24, `doi:10.4007/annals.2014.179.1.2`.
* F. Pakovich, *Polynomial semiconjugacies, decompositions of iterations, and invariant curves*,
  Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) **17** (2017), no. 4, 1417–1446, Theorem 1.1,
  `doi:10.2422/2036-2145.201507_006`.
* K. Nguyen, *Algebraic independence of local conjugacies and related questions in polynomial
  dynamics*, Proc. Amer. Math. Soc. **143** (2015), no. 4, 1491–1499, Section 3 & Remark 3.1.
* J. Bell, D. Ghioca, and T. Tucker, *The Dynamical Mordell–Lang Conjecture*, Mathematical Surveys
  and Monographs **210**, American Mathematical Society, 2016, `doi:10.1090/surv/210`.
* J. H. Silverman, *The Arithmetic of Dynamical Systems*, Graduate Texts in Mathematics **241**,
  Springer, 2007, `doi:10.1007/978-0-387-69904-2`.
-/

public section

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial PaperLib.Polynomial

section DynamicalPullback

variable {R S K : Type*}

/-- The dynamical pullback $R$-algebra endomorphism of `MvPolynomial (Fin (n + 1)) R` sending
$X_0 \mapsto f_0(X_0)$ and $X_{i+1} \mapsto g_i(X_{i+1})$ for each $i : \mathrm{Fin}\, n$. -/
@[expose] noncomputable def dynPullback [CommSemiring R] {n : ℕ} (f₀ : Polynomial R)
    (g : Fin n → Polynomial R) :
    MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin (n + 1)) R :=
  MvPolynomial.aeval
    (Fin.cons (Polynomial.aeval (X 0) f₀) (fun i ↦ Polynomial.aeval (X i.succ) (g i)))

/-- Action of `PaperLib.MvPolynomial.dynPullback` on the $0$-th coordinate variable $X_0$. -/
@[simp] lemma dynPullback_X_zero [CommSemiring R] {n : ℕ} (f₀ : Polynomial R)
    (g : Fin n → Polynomial R) :
    dynPullback f₀ g (X 0) = Polynomial.aeval (X 0) f₀ := by
  simp [dynPullback]

/-- Action of `PaperLib.MvPolynomial.dynPullback` on each successor coordinate variable
$X_{i+1}$. -/
@[simp] lemma dynPullback_X_succ [CommSemiring R] {n : ℕ} (f₀ : Polynomial R)
    (g : Fin n → Polynomial R) (i : Fin n) :
    dynPullback f₀ g (X i.succ) = Polynomial.aeval (X i.succ) (g i) := by
  simp [dynPullback]

/-- Action of `PaperLib.MvPolynomial.dynPullback` on scalar constants $C(c)$. -/
lemma dynPullback_C [CommSemiring R] {n : ℕ} (f₀ : Polynomial R)
    (g : Fin n → Polynomial R) (c : R) :
    dynPullback f₀ g (C c) = C c := by
  simp [dynPullback]

/-- Evaluating `dynPullback f₀ g P` at `Fin.cons x₀ x` in any commutative $R$-algebra $S$ equals
evaluating $P$ at `Fin.cons (Polynomial.aeval x₀ f₀) (fun i ↦ Polynomial.aeval (x i) (g i))`. -/
theorem aeval_dynPullback [CommSemiring R] [CommSemiring S] [Algebra R S] {n : ℕ}
    (f₀ : Polynomial R) (g : Fin n → Polynomial R) (x₀ : S) (x : Fin n → S)
    (P : MvPolynomial (Fin (n + 1)) R) :
    aeval (Fin.cons x₀ x) (dynPullback f₀ g P) =
      aeval (Fin.cons (Polynomial.aeval x₀ f₀) (fun i ↦ Polynomial.aeval (x i) (g i))) P := by
  have hhom : (aeval (Fin.cons x₀ x)).comp (dynPullback f₀ g) =
      aeval (Fin.cons (Polynomial.aeval x₀ f₀) (fun i ↦ Polynomial.aeval (x i) (g i))) := by
    apply MvPolynomial.algHom_ext
    intro k
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · simp only [AlgHom.comp_apply, dynPullback_X_zero, aeval_X, Fin.cons_zero]
      simpa using (Polynomial.aeval_algHom_apply (aeval (Fin.cons x₀ x)) (X 0) f₀).symm
    · simp only [AlgHom.comp_apply, dynPullback_X_succ, aeval_X, Fin.cons_succ]
      simpa using (Polynomial.aeval_algHom_apply (aeval (Fin.cons x₀ x)) (X i.succ) (g i)).symm
  exact AlgHom.congr_fun hhom P

/-- Evaluating `dynPullback f₀ g P` at an affine point `(x₀, x)` over $R$ equals evaluating $P$ at
`(f₀.eval x₀, fun i ↦ (g i).eval (x i))`. -/
theorem eval_dynPullback [CommSemiring R] {n : ℕ} (f₀ : Polynomial R) (g : Fin n → Polynomial R)
    (x₀ : R) (x : Fin n → R) (P : MvPolynomial (Fin (n + 1)) R) :
    eval (Fin.cons x₀ x) (dynPullback f₀ g P) =
      eval (Fin.cons (f₀.eval x₀) (fun i ↦ (g i).eval (x i))) P := by
  simpa [aeval_eq_eval] using aeval_dynPullback f₀ g x₀ x P

/-- A polynomial $P \in R[X_0, \dots, X_n]$ defines an *invariant hypersurface* for the split
polynomial self-map $(f_0, g_1, \dots, g_n)$ if $P$ is irreducible and divides its dynamical
pullback `dynPullback f₀ g P`. -/
@[expose] def IsInvariantHypersurface [CommSemiring R] {n : ℕ} (f₀ : Polynomial R)
    (g : Fin n → Polynomial R) (P : MvPolynomial (Fin (n + 1)) R) : Prop :=
  Irreducible P ∧ P ∣ dynPullback f₀ g P

/-- Characterization of `PaperLib.MvPolynomial.IsInvariantHypersurface`. -/
@[grind =] lemma isInvariantHypersurface_iff [CommSemiring R] {n : ℕ} {f₀ : Polynomial R}
    {g : Fin n → Polynomial R} {P : MvPolynomial (Fin (n + 1)) R} :
    IsInvariantHypersurface f₀ g P ↔ Irreducible P ∧ P ∣ dynPullback f₀ g P :=
  Iff.rfl

/-- Every invariant hypersurface polynomial is irreducible. -/
lemma IsInvariantHypersurface.irreducible [CommSemiring R] {n : ℕ} {f₀ : Polynomial R}
    {g : Fin n → Polynomial R} {P : MvPolynomial (Fin (n + 1)) R}
    (h : IsInvariantHypersurface f₀ g P) : Irreducible P :=
  h.1

/-- Every invariant hypersurface polynomial divides its dynamical pullback. -/
lemma IsInvariantHypersurface.dvd_dynPullback [CommSemiring R] {n : ℕ} {f₀ : Polynomial R}
    {g : Fin n → Polynomial R} {P : MvPolynomial (Fin (n + 1)) R}
    (h : IsInvariantHypersurface f₀ g P) : P ∣ dynPullback f₀ g P :=
  h.2

/-- Algebra-valued geometric invariance of an invariant hypersurface: if $P$ vanishes at $(x_0, x)$,
then $P$ also vanishes at $(f_0(x_0), (g_i(x_i))_i)$. -/
theorem IsInvariantHypersurface.aeval_eq_zero_of_aeval_eq_zero [CommSemiring R] [CommSemiring S]
    [Algebra R S] {n : ℕ} {f₀ : Polynomial R} {g : Fin n → Polynomial R}
    {P : MvPolynomial (Fin (n + 1)) R}
    (h : IsInvariantHypersurface f₀ g P) {x₀ : S} {x : Fin n → S}
    (hx : aeval (Fin.cons x₀ x) P = 0) :
    aeval (Fin.cons (Polynomial.aeval x₀ f₀) (fun i ↦ Polynomial.aeval (x i) (g i))) P = 0 := by
  rcases h.dvd_dynPullback with ⟨Q, hQ⟩
  rw [← aeval_dynPullback, hQ, map_mul, hx, zero_mul]

/-- Affine geometric invariance $V(P) \subseteq \varphi^{-1}(V(P))$ of an invariant hypersurface. -/
theorem IsInvariantHypersurface.eval_eq_zero_of_eval_eq_zero [CommSemiring R] {n : ℕ}
    {f₀ : Polynomial R} {g : Fin n → Polynomial R} {P : MvPolynomial (Fin (n + 1)) R}
    (h : IsInvariantHypersurface f₀ g P) {x₀ : R} {x : Fin n → R}
    (hx : eval (Fin.cons x₀ x) P = 0) :
    eval (Fin.cons (f₀.eval x₀) (fun i ↦ (g i).eval (x i))) P = 0 := by
  rcases h.dvd_dynPullback with ⟨Q, hQ⟩
  rw [← eval_dynPullback, hQ, map_mul, hx, zero_mul]

private lemma irreducible_X_sub_C_domain {A : Type*} [CommRing A] [IsDomain A] (a : A) :
    Irreducible (Polynomial.X - Polynomial.C a) := by
  have hmon : (Polynomial.X - Polynomial.C a).Monic := Polynomial.monic_X_sub_C a
  have hdeg : (Polynomial.X - Polynomial.C a).natDegree = 1 := Polynomial.natDegree_X_sub_C a
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun p q hpq ↦ ?_⟩
  have hp0 : p ≠ 0 := fun h0 ↦ hmon.ne_zero (by rw [hpq, h0, zero_mul])
  have hq0 : q ≠ 0 := fun h0 ↦ hmon.ne_zero (by rw [hpq, h0, mul_zero])
  have hsum : p.natDegree + q.natDegree = 1 := by
    rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, hdeg]
  have hlead : p.leadingCoeff * q.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hpq]
    exact hmon
  rcases (show p.natDegree = 0 ∨ q.natDegree = 0 by omega) with hp | hq
  · left
    rw [Polynomial.eq_C_of_natDegree_eq_zero hp]
    exact (isUnit_iff_exists_inv.mpr ⟨q.leadingCoeff,
      by rwa [Polynomial.leadingCoeff, hp] at hlead⟩).map Polynomial.C
  · right
    rw [Polynomial.eq_C_of_natDegree_eq_zero hq]
    have hql : q.leadingCoeff = q.coeff 0 := by rw [Polynomial.leadingCoeff, hq]
    rw [hql, mul_comm] at hlead
    exact (isUnit_iff_exists_inv.mpr ⟨p.leadingCoeff, hlead⟩).map Polynomial.C

/-- Over any field $K$, $X_1 - X_2$ defines an invariant hypersurface for $(X^2, X^2, X^2)$ on
$\mathbb{A}^3$. -/
theorem isInvariantHypersurface_X_one_sub_X_two [Field K] :
    IsInvariantHypersurface (Polynomial.X ^ 2 : Polynomial K) ![Polynomial.X ^ 2, Polynomial.X ^ 2]
      (X 1 - X 2 : MvPolynomial (Fin 3) K) := by
  refine ⟨?_, ⟨X 1 + X 2, ?_⟩⟩
  · let e : MvPolynomial (Fin 3) K ≃ₐ[K] Polynomial (MvPolynomial (Fin 2) K) :=
      (renameEquiv K (Equiv.swap (0 : Fin 3) 1)).trans (finSuccEquiv K 2)
    have hmap : e (X 1 - X 2 : MvPolynomial (Fin 3) K) =
        Polynomial.X - Polynomial.C (X (1 : Fin 2)) := by
      simp only [e, AlgEquiv.trans_apply, map_sub, renameEquiv_apply, rename_X]
      change finSuccEquiv K 2 (X 0) - finSuccEquiv K 2 (X (1 : Fin 2).succ) = _
      rw [finSuccEquiv_X_zero, finSuccEquiv_X_succ]
    exact (MulEquiv.irreducible_iff e.toMulEquiv).mp (hmap ▸ irreducible_X_sub_C_domain _)
  · have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
    have h2 : (2 : Fin 3) = (1 : Fin 2).succ := rfl
    rw [map_sub, h1, h2, dynPullback_X_succ, dynPullback_X_succ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_pow, Polynomial.aeval_X]
    rw [← h1, ← h2]
    ring

/-- The constant polynomial $1$ never defines an invariant hypersurface. -/
theorem not_isInvariantHypersurface_one [CommSemiring R] {n : ℕ} (f₀ : Polynomial R)
    (g : Fin n → Polynomial R) :
    ¬ IsInvariantHypersurface f₀ g 1 :=
  fun h ↦ h.irreducible.not_isUnit isUnit_one

/-- Over any field $K$ of characteristic zero, $X_1 - X_2 - 1$ does not define an invariant
hypersurface for $(X^2, X^2, X^2)$. -/
theorem not_isInvariantHypersurface_X_one_sub_X_two_sub_one [Field K] [CharZero K] :
    ¬ IsInvariantHypersurface (Polynomial.X ^ 2 : Polynomial K)
      ![Polynomial.X ^ 2, Polynomial.X ^ 2]
      (X 1 - X 2 - 1 : MvPolynomial (Fin 3) K) := fun h ↦ by
  have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
  have h2 : (2 : Fin 3) = (1 : Fin 2).succ := rfl
  have hx : eval (Fin.cons (0 : K) ![2, 1]) (X 1 - X 2 - 1 : MvPolynomial (Fin 3) K) = 0 := by
    rw [h1, h2]
    simp only [map_sub, map_one, eval_X, Fin.cons_succ, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hnext := h.eval_eq_zero_of_eval_eq_zero hx
  rw [h1, h2] at hnext
  simp only [map_sub, map_one, eval_X, Fin.cons_succ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Polynomial.eval_pow, Polynomial.eval_X] at hnext
  exact two_ne_zero (show (2 : K) = 0 by linear_combination hnext)

/-- Over any field $K$, $X_1 - X_2$ does not define an invariant hypersurface for
$(X^2, X^2, X^2 + 1)$. -/
theorem not_isInvariantHypersurface_X_one_sub_X_two_add_one [Field K] :
    ¬ IsInvariantHypersurface (Polynomial.X ^ 2 : Polynomial K)
      ![Polynomial.X ^ 2, Polynomial.X ^ 2 + 1]
      (X 1 - X 2 : MvPolynomial (Fin 3) K) := fun h ↦ by
  have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
  have h2 : (2 : Fin 3) = (1 : Fin 2).succ := rfl
  have hx : eval (Fin.cons (0 : K) ![0, 0]) (X 1 - X 2 : MvPolynomial (Fin 3) K) = 0 := by
    rw [h1, h2]
    simp only [map_sub, eval_X, Fin.cons_succ, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self]
  have hnext := h.eval_eq_zero_of_eval_eq_zero hx
  rw [h1, h2] at hnext
  simp only [map_sub, eval_X, Fin.cons_succ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at hnext
  norm_num at hnext

end DynamicalPullback

section MedvedevScanlon

variable {K : Type*}

/-- **Medvedev–Scanlon–Pakovich Invariant Hypersurface Parametrization Theorem** (A. Medvedev and
T. Scanlon, *Invariant varieties for polynomial dynamical systems*, Ann. of Math. (2) **179**
(2014), no. 1, 81–177, Theorem 2.30, Proposition 2.34, and Theorem 6.24,
`doi:10.4007/annals.2014.179.1.2`; F. Pakovich, *Polynomial semiconjugacies, decompositions of
iterations, and invariant curves*, Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) **17** (2017), no. 4,
1417–1446, Theorem 1.1, `doi:10.2422/2036-2145.201507_006`): over an algebraically closed field $K$
of characteristic zero, if $d \ge 2$, $g_1, \dots, g_n \in K[X]$ are positive iterates of
disintegrated polynomials of common degree $d$, and $P \in K[X_0, \dots, X_n]$ defines an
irreducible invariant hypersurface for $(X^d, g_1, \dots, g_n)$ involving at least two variables
(`2 ≤ P.vars.card`), then $P$ depends on precisely two tail variables $X_{i+1}, X_{j+1}$
(necessarily distinct since $2 \le P.\mathrm{vars.card}$, so $i \ne j$ in `Fin n`) and the plane
curve $V(P) \subset \mathbb{A}^2$ admits a polynomial semi-conjugacy parametrization
$(u, v) \in K[X]^2$ over a polynomial $h \in K[X]$ with $\deg u, \deg v \ge 1$,
$g_i \circ u = u \circ h$, $g_j \circ v = v \circ h$, and $P(u, v) = 0$; moreover, whenever $g_i$
and $g_j$ share a common positive iterate, one of $\deg u, \deg v$ divides the other. -/
megatheorem medvedevScanlon_invariantHypersurface_param
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {n d : ℕ} {g : Fin n → Polynomial K} {P : MvPolynomial (Fin (n + 1)) K}
    (hd : 2 ≤ d)
    (hg : ∀ i, (g i).natDegree = d ∧ IsIterateOfDisintegrated (g i))
    (hP : IsInvariantHypersurface (Polynomial.X ^ d) g P)
    (hvars : 2 ≤ P.vars.card) :
    ∃ i j : Fin n, P.vars = {i.succ, j.succ} ∧
      ∃ h u v : Polynomial K,
        1 ≤ u.natDegree ∧ 1 ≤ v.natDegree ∧
        (g i).comp u = u.comp h ∧ (g j).comp v = v.comp h ∧
        aeval (fun k ↦ if k = i.succ then u else if k = j.succ then v else 0) P = 0 ∧
        (HasCommonIterate (g i) (g j) →
          u.natDegree ∣ v.natDegree ∨ v.natDegree ∣ u.natDegree)

private lemma comp_eq_zero_of_one_le_natDegree [Field K] {R u : Polynomial K}
    (hu : 1 ≤ u.natDegree) (hRu : R.comp u = 0) : R = 0 := by
  by_contra hR
  rcases eq_or_ne R.natDegree 0 with hdeg0 | hdegpos
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hR hRu
    rw [Polynomial.C_comp] at hRu
    exact hR hRu
  · have hdeg : (R.comp u).natDegree = R.natDegree * u.natDegree := Polynomial.natDegree_comp
    rw [hRu, Polynomial.natDegree_zero] at hdeg
    have hpos : 0 < R.natDegree * u.natDegree := Nat.mul_pos (Nat.pos_of_ne_zero hdegpos) hu
    omega

private lemma natDegree_pow_add_sub_lt [Field K] {U R : Polynomial K}
    (hRU : R.natDegree < U.natDegree) {j : ℕ} (hj : 1 ≤ j) :
    ((U + R) ^ j - U ^ j).natDegree ≤ (j - 1) * U.natDegree + R.natDegree := by
  rw [add_comm U R, add_pow]
  have hsplit : ∑ m ∈ Finset.range (j + 1), R ^ m * U ^ (j - m) * ↑(j.choose m) - U ^ j =
      ∑ m ∈ Finset.Ico 1 (j + 1), R ^ m * U ^ (j - m) * ↑(j.choose m) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < j + 1)]
    simp
  rw [hsplit]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm ↦ ?_)
  dsimp only [Function.comp_apply]
  have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
  have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hm).2
  have h1 : (R ^ m * U ^ (j - m) * ↑(j.choose m)).natDegree ≤
      (R ^ m * U ^ (j - m)).natDegree := by
    have hnat : (↑(j.choose m) : Polynomial K) = Polynomial.C (↑(j.choose m) : K) := by simp
    rw [hnat]
    exact Polynomial.natDegree_mul_C_le _ _
  have h2 : (R ^ m * U ^ (j - m)).natDegree ≤
      (R ^ m).natDegree + (U ^ (j - m)).natDegree := Polynomial.natDegree_mul_le
  have h3 : (R ^ m).natDegree ≤ m * R.natDegree := Polynomial.natDegree_pow_le
  have h4 : (U ^ (j - m)).natDegree ≤ (j - m) * U.natDegree := Polynomial.natDegree_pow_le
  have h5 : m * R.natDegree + (j - m) * U.natDegree ≤ (j - 1) * U.natDegree + R.natDegree := by
    have hmul : (m - 1) * R.natDegree ≤ (m - 1) * U.natDegree :=
      Nat.mul_le_mul_left (m - 1) hRU.le
    have hdecomp1 : m * R.natDegree = (m - 1) * R.natDegree + R.natDegree := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq]
      rw [add_mul, one_mul]
    have hdecomp2 : (j - 1) * U.natDegree = (m - 1) * U.natDegree + (j - m) * U.natDegree := by
      rw [← Nat.add_mul, show m - 1 + (j - m) = j - 1 by omega]
    omega
  omega

private lemma natDegree_top_pow_add_sub [Field K] {U R : Polynomial K}
    (hRU : R.natDegree < U.natDegree) {d : ℕ} (hd : 2 ≤ d) :
    ((U + R) ^ d - U ^ d - Polynomial.C (d : K) * R * U ^ (d - 1)).natDegree <
      (d - 1) * U.natDegree + R.natDegree := by
  rw [add_comm U R, add_pow]
  have hsplit :
      ∑ m ∈ Finset.range (d + 1), R ^ m * U ^ (d - m) * ↑(d.choose m) - U ^ d -
        Polynomial.C (d : K) * R * U ^ (d - 1) =
      ∑ m ∈ Finset.Ico 2 (d + 1), R ^ m * U ^ (d - m) * ↑(d.choose m) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < d + 1),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < d + 1)]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      pow_one, Nat.choose_one_right, Polynomial.C_eq_natCast]
    ring
  rw [hsplit]
  have hpos : 0 < (d - 1) * U.natDegree + R.natDegree := by
    have : 1 ≤ U.natDegree := by omega
    have : 1 ≤ d - 1 := by omega
    nlinarith
  refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
  change (Finset.Ico 2 (d + 1)).sup _ < _
  rw [Finset.sup_lt_iff hpos]
  intro m hm
  dsimp only [Function.comp_apply]
  have hm2 : 2 ≤ m := (Finset.mem_Ico.mp hm).1
  have hmd : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hm).2
  have h1 : (R ^ m * U ^ (d - m) * ↑(d.choose m)).natDegree ≤
      (R ^ m * U ^ (d - m)).natDegree := by
    have hnat : (↑(d.choose m) : Polynomial K) = Polynomial.C (↑(d.choose m) : K) := by simp
    rw [hnat]
    exact Polynomial.natDegree_mul_C_le _ _
  have h2 : (R ^ m * U ^ (d - m)).natDegree ≤
      (R ^ m).natDegree + (U ^ (d - m)).natDegree := Polynomial.natDegree_mul_le
  have h3 : (R ^ m).natDegree ≤ m * R.natDegree := Polynomial.natDegree_pow_le
  have h4 : (U ^ (d - m)).natDegree ≤ (d - m) * U.natDegree := Polynomial.natDegree_pow_le
  have h5 : (m - 1) * R.natDegree < (m - 1) * U.natDegree :=
    Nat.mul_lt_mul_of_pos_left hRU (by omega)
  have hdecomp1 : m * R.natDegree = (m - 1) * R.natDegree + R.natDegree := by
    have hm_eq : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm_eq]
    rw [add_mul, one_mul]
  have hdecomp2 : (d - 1) * U.natDegree = (m - 1) * U.natDegree + (d - m) * U.natDegree := by
    rw [← Nat.add_mul, show m - 1 + (d - m) = d - 1 by omega]
  omega

private lemma natDegree_comp_add_sub [Field K] [CharZero K] {g U R : Polynomial K}
    (hd : 2 ≤ g.natDegree) (hR0 : R ≠ 0) (hRU : R.natDegree < U.natDegree) :
    (g.comp (U + R) - g.comp U).natDegree =
      (g.natDegree - 1) * U.natDegree + R.natDegree := by
  set d := g.natDegree
  have hU0 : U ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hRU; omega
  have hg0 : g ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hcomp_eq : ∀ W : Polynomial K,
      g.comp W = ∑ j ∈ Finset.range (d + 1), Polynomial.C (g.coeff j) * W ^ j := fun W ↦ by
    rw [Polynomial.comp, Polynomial.eval₂_eq_sum_range]
  set M : Polynomial K := Polynomial.C (g.leadingCoeff * (d : K)) * R * U ^ (d - 1)
  have hM_coeff : g.leadingCoeff * (d : K) ≠ 0 :=
    mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg0) (Nat.cast_ne_zero.mpr (by omega))
  have hM_deg : M.natDegree = (d - 1) * U.natDegree + R.natDegree := by
    have hCR0 : Polynomial.C (g.leadingCoeff * (d : K)) * R ≠ 0 :=
      mul_ne_zero (Polynomial.C_ne_zero.mpr hM_coeff) hR0
    have hUp0 : U ^ (d - 1) ≠ 0 := pow_ne_zero _ hU0
    rw [show M = (Polynomial.C (g.leadingCoeff * (d : K)) * R) * U ^ (d - 1) from rfl,
      Polynomial.natDegree_mul hCR0 hUp0, Polynomial.natDegree_C_mul hM_coeff,
      Polynomial.natDegree_pow, add_comm]
  have hdecomp : g.comp (U + R) - g.comp U = M +
      (Polynomial.C g.leadingCoeff *
        ((U + R) ^ d - U ^ d - Polynomial.C (d : K) * R * U ^ (d - 1)) +
      ∑ j ∈ Finset.range d, Polynomial.C (g.coeff j) * ((U + R) ^ j - U ^ j)) := by
    have hcd : g.coeff d = g.leadingCoeff := rfl
    rw [hcomp_eq (U + R), hcomp_eq U, ← Finset.sum_sub_distrib, Finset.sum_range_succ, hcd]
    simp only [← mul_sub, M, map_mul]
    ring
  have htop_lt : (Polynomial.C g.leadingCoeff *
      ((U + R) ^ d - U ^ d - Polynomial.C (d : K) * R * U ^ (d - 1))).natDegree < M.natDegree := by
    rw [hM_deg]
    exact (Polynomial.natDegree_C_mul_le _ _).trans_lt (natDegree_top_pow_add_sub hRU hd)
  have hlow_lt : (∑ j ∈ Finset.range d,
      Polynomial.C (g.coeff j) * ((U + R) ^ j - U ^ j)).natDegree < M.natDegree := by
    have hMpos : 0 < M.natDegree := by
      rw [hM_deg]
      have : 1 ≤ U.natDegree := by omega
      have : 1 ≤ d - 1 := by omega
      nlinarith
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
    change (Finset.range d).sup _ < _
    rw [Finset.sup_lt_iff hMpos, hM_deg]
    intro j hj
    dsimp only [Function.comp_apply]
    have hjd : j < d := Finset.mem_range.mp hj
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp only [pow_zero, sub_self, mul_zero, Polynomial.natDegree_zero]
      have : 1 ≤ U.natDegree := by omega
      have : 1 ≤ d - 1 := by omega
      nlinarith
    · refine (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_
      refine (natDegree_pow_add_sub_lt hRU hjpos).trans_lt ?_
      have hUpos : 0 < U.natDegree := by omega
      have : (j - 1) * U.natDegree < (d - 1) * U.natDegree :=
        Nat.mul_lt_mul_of_pos_right (by omega) hUpos
      omega
  have hrest_lt : (Polynomial.C g.leadingCoeff *
      ((U + R) ^ d - U ^ d - Polynomial.C (d : K) * R * U ^ (d - 1)) +
      ∑ j ∈ Finset.range d, Polynomial.C (g.coeff j) * ((U + R) ^ j - U ^ j)).natDegree <
      M.natDegree :=
    (Polynomial.natDegree_add_le _ _).trans_lt (max_lt htop_lt hlow_lt)
  rw [hdecomp, Polynomial.natDegree_add_eq_left_of_natDegree_lt hrest_lt, hM_deg]

private lemma exists_comm_comp_of_semiconj_dvd [Field K] [CharZero K] {g h u v : Polynomial K}
    (hd : 2 ≤ g.natDegree) (hgh : h.natDegree = g.natDegree)
    (hu : 1 ≤ u.natDegree) (hv : 1 ≤ v.natDegree) (hdvd : u.natDegree ∣ v.natDegree)
    (hgu : g.comp u = u.comp h) (hgv : g.comp v = v.comp h) :
    ∃ Q : Polynomial K, 1 ≤ Q.natDegree ∧ v = Q.comp u ∧ g.comp Q = Q.comp g := by
  set d := g.natDegree
  set a := u.natDegree
  obtain ⟨q, hq_eq⟩ := hdvd
  have hq : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with rfl | hpos
    · simp at hq_eq; omega
    · exact hpos
  have hu0 : u ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hv0 : v ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hlu0 : u.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hu0
  have hlv0 : v.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hv0
  have hstep_dvd : ∀ Q : Polynomial K, Q.natDegree = q →
      let R := v - Q.comp u
      R ≠ 0 → R.natDegree < q * a → a ∣ R.natDegree := by
    intro Q hQdeg R hR0 hRlt
    set U := Q.comp u
    have hUdeg : U.natDegree = q * a := by rw [Polynomial.natDegree_comp, hQdeg]
    have hRU : R.natDegree < U.natDegree := hUdeg ▸ hRlt
    have hUR : U + R = v := add_sub_cancel _ _
    set D := g.comp Q - Q.comp g
    set A := g.comp (U + R) - g.comp U
    have hid : D.comp u = R.comp h - A := by
      have h1 : g.comp (U + R) = (Q.comp g).comp u + R.comp h := by
        rw [hUR, hgv, show v = U + R from hUR.symm, Polynomial.add_comp,
          Polynomial.comp_assoc, ← hgu, Polynomial.comp_assoc]
      have h2 : D.comp u = g.comp U - (Q.comp g).comp u := by
        dsimp [D, U]
        rw [Polynomial.sub_comp, Polynomial.comp_assoc, Polynomial.comp_assoc]
      rw [h2]
      dsimp [A]
      rw [h1]
      ring
    have hAdeg : A.natDegree = (d - 1) * (q * a) + R.natDegree := by
      rw [natDegree_comp_add_sub hd hR0 hRU, hUdeg]
    have hRh_lt : (R.comp h).natDegree < A.natDegree := by
      rw [Polynomial.natDegree_comp, hgh, hAdeg]
      have hdm : R.natDegree * d = (d - 1) * R.natDegree + R.natDegree := by
        have hd_eq : d = (d - 1) + 1 := by omega
        conv_lhs => rw [mul_comm, hd_eq]
        rw [add_mul, one_mul]
      have : (d - 1) * R.natDegree < (d - 1) * (q * a) :=
        Nat.mul_lt_mul_of_pos_left hRlt (by omega)
      omega
    have hDu_deg : (D.comp u).natDegree = (d - 1) * (q * a) + R.natDegree := by
      rw [hid, Polynomial.natDegree_sub_eq_right_of_natDegree_lt hRh_lt, hAdeg]
    rw [Polynomial.natDegree_comp] at hDu_deg
    have h1 : a ∣ D.natDegree * a := dvd_mul_left a D.natDegree
    have h2 : a ∣ (d - 1) * (q * a) := ⟨(d - 1) * q, by ring⟩
    rw [hDu_deg] at h1
    exact (Nat.dvd_add_right h2).mp h1
  have hind : ∀ m : ℕ, ∀ Q : Polynomial K, Q.natDegree = q →
      v - Q.comp u = 0 ∨ ((v - Q.comp u).natDegree < m ∧ (v - Q.comp u).natDegree < q * a) →
      ∃ Q' : Polynomial K, Q'.natDegree = q ∧ v = Q'.comp u := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro Q hQdeg hbound
      rcases hbound with hzero | ⟨hRm, hRlt⟩
      · exact ⟨Q, hQdeg, sub_eq_zero.mp hzero⟩
      · set R := v - Q.comp u
        by_cases hR0 : R = 0
        · exact ⟨Q, hQdeg, sub_eq_zero.mp hR0⟩
        · obtain ⟨k, hk⟩ := hstep_dvd Q hQdeg hR0 hRlt
          have hkq : k < q := by
            have : k * a < q * a := by rw [mul_comm, ← hk]; exact hRlt
            exact Nat.lt_of_mul_lt_mul_right this
          set c : K := R.leadingCoeff / u.leadingCoeff ^ k
          have hc0 : c ≠ 0 :=
            div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hR0) (pow_ne_zero k hlu0)
          set T : Polynomial K := Polynomial.C c * Polynomial.X ^ k
          have hTdeg : T.natDegree = k := Polynomial.natDegree_C_mul_X_pow k c hc0
          set Q' : Polynomial K := Q + T
          have hQ'deg : Q'.natDegree = q := by
            rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)]
            exact hQdeg
          have hTu : T.comp u = Polynomial.C c * u ^ k := by
            simp [T, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp]
          have hTu_deg : (T.comp u).natDegree = R.natDegree := by
            rw [hTu, Polynomial.natDegree_C_mul hc0, Polynomial.natDegree_pow, hk, mul_comm]
          have hTu_lc : (T.comp u).leadingCoeff = R.leadingCoeff := by
            rw [hTu, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
              Polynomial.leadingCoeff_pow, div_mul_cancel₀ _ (pow_ne_zero k hlu0)]
          have hR'_eq : v - Q'.comp u = R - T.comp u := by
            dsimp [Q', R]; rw [Polynomial.add_comp]; ring
          by_cases hR'0 : v - Q'.comp u = 0
          · exact ⟨Q', hQ'deg, sub_eq_zero.mp hR'0⟩
          · have hR'_lt : (v - Q'.comp u).natDegree < R.natDegree := by
              rw [hR'_eq]
              have hle : (R - T.comp u).natDegree ≤ R.natDegree :=
                (Polynomial.natDegree_sub_le _ _).trans (max_le le_rfl hTu_deg.le)
              refine lt_of_le_of_ne hle fun heq ↦ ?_
              have hcoeff := Polynomial.leadingCoeff_ne_zero.mpr (hR'_eq ▸ hR'0)
              rw [Polynomial.leadingCoeff, heq, Polynomial.coeff_sub,
                ← Polynomial.leadingCoeff, ← hTu_deg, ← Polynomial.leadingCoeff, hTu_lc,
                sub_self] at hcoeff
              exact hcoeff rfl
            exact ih R.natDegree hRm Q' hQ'deg (Or.inr ⟨hR'_lt, hR'_lt.trans hRlt⟩)
  set c₀ : K := v.leadingCoeff / u.leadingCoeff ^ q
  have hc₀ : c₀ ≠ 0 := div_ne_zero hlv0 (pow_ne_zero q hlu0)
  set Q₀ : Polynomial K := Polynomial.C c₀ * Polynomial.X ^ q
  have hQ₀_deg : Q₀.natDegree = q := Polynomial.natDegree_C_mul_X_pow q c₀ hc₀
  have hQ₀u : Q₀.comp u = Polynomial.C c₀ * u ^ q := by
    simp [Q₀, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp]
  have hQ₀u_deg : (Q₀.comp u).natDegree = v.natDegree := by
    rw [hQ₀u, Polynomial.natDegree_C_mul hc₀, Polynomial.natDegree_pow, hq_eq, mul_comm]
  have hQ₀u_lc : (Q₀.comp u).leadingCoeff = v.leadingCoeff := by
    rw [hQ₀u, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff_pow, div_mul_cancel₀ _ (pow_ne_zero q hlu0)]
  have hinit : v - Q₀.comp u = 0 ∨
      ((v - Q₀.comp u).natDegree < q * a ∧ (v - Q₀.comp u).natDegree < q * a) := by
    by_cases h0 : v - Q₀.comp u = 0
    · exact Or.inl h0
    · right
      have hle : (v - Q₀.comp u).natDegree ≤ v.natDegree :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le le_rfl hQ₀u_deg.le)
      have hlt : (v - Q₀.comp u).natDegree < v.natDegree := by
        refine lt_of_le_of_ne hle fun heq ↦ ?_
        have hcoeff := Polynomial.leadingCoeff_ne_zero.mpr h0
        rw [Polynomial.leadingCoeff, heq, Polynomial.coeff_sub,
          ← Polynomial.leadingCoeff, ← hQ₀u_deg, ← Polynomial.leadingCoeff, hQ₀u_lc,
          sub_self] at hcoeff
        exact hcoeff rfl
      rw [hq_eq, mul_comm] at hlt
      exact ⟨hlt, hlt⟩
  obtain ⟨Q, hQdeg, hvQ⟩ := hind (q * a) Q₀ hQ₀_deg hinit
  have hcomm_u : (g.comp Q - Q.comp g).comp u = 0 := by
    rw [Polynomial.sub_comp, Polynomial.comp_assoc, Polynomial.comp_assoc, ← hvQ, hgv,
      hvQ, Polynomial.comp_assoc, ← hgu, ← Polynomial.comp_assoc, sub_self]
  exact ⟨Q, hQdeg ▸ hq, hvQ, sub_eq_zero.mp (comp_eq_zero_of_one_le_natDegree hu hcomm_u)⟩

private lemma eq_C_mul_X_sub_aeval_of_param [Field K] {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {P : MvPolynomial (Fin (n + 1)) K} (hP_irred : Irreducible P)
    (hPvars : P.vars ⊆ {i.succ, j.succ}) {u Q : Polynomial K} (hu : 1 ≤ u.natDegree)
    (hvanish :
      aeval (fun k ↦ if k = i.succ then u else if k = j.succ then Q.comp u else 0) P = 0) :
    ∃ c : K, c ≠ 0 ∧ P = C c * (X j.succ - Polynomial.aeval (X i.succ) Q) := by
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 j.succ
  let e : MvPolynomial (Fin (n + 1)) K ≃ₐ[K] Polynomial (MvPolynomial (Fin n) K) :=
    (renameEquiv K σ).trans (finSuccEquiv K n)
  have hσj : σ j.succ = 0 := Equiv.swap_apply_right 0 j.succ
  have hσi : σ i.succ = i.succ :=
    Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i) (fun h ↦ hij (Fin.succ_inj.mp h))
  have hej : e (X j.succ) = Polynomial.X := by
    simp only [e, AlgEquiv.trans_apply, renameEquiv_apply, rename_X, hσj, finSuccEquiv_X_zero]
  have hei : e (X i.succ) = Polynomial.C (X i) := by
    simp only [e, AlgEquiv.trans_apply, renameEquiv_apply, rename_X, hσi, finSuccEquiv_X_succ]
  set B : MvPolynomial (Fin n) K := Polynomial.aeval (X i) Q
  set D : MvPolynomial (Fin (n + 1)) K := X j.succ - Polynomial.aeval (X i.succ) Q
  have heD : e D = Polynomial.X - Polynomial.C B := by
    dsimp [D, B]
    rw [map_sub, hej]
    have hQ : ∀ q : Polynomial K,
        e (Polynomial.aeval (X i.succ) q) = Polynomial.C (Polynomial.aeval (X i) q) := fun q ↦ by
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      | monomial m a =>
        simp only [Polynomial.aeval_monomial, map_mul, map_pow, hei]
        rw [AlgEquiv.commutes]
        simp [algebraMap_eq]
    rw [hQ Q]
  set R : Polynomial K :=
    aeval (fun k : Fin (n + 1) ↦ if k = i.succ then Polynomial.X else if k = j.succ then Q else 0) P
  have haeval_poly : ∀ (p : Polynomial K), Polynomial.aeval u p = p.comp u := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => simp [map_add, Polynomial.add_comp, ih₁, ih₂]
    | monomial m a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, map_mul, Polynomial.aeval_C, map_pow,
        Polynomial.aeval_X, Polynomial.algebraMap_eq]
  have hR_comp : R.comp u = 0 := by
    rw [← haeval_poly R]
    dsimp [R]
    have hhom : (Polynomial.aeval u).comp
        (aeval (fun k : Fin (n + 1) ↦
          if k = i.succ then Polynomial.X else if k = j.succ then Q else 0)) =
        aeval (fun k ↦ if k = i.succ then u else if k = j.succ then Q.comp u else 0) := by
      apply MvPolynomial.algHom_ext
      intro k
      simp only [AlgHom.comp_apply, aeval_X]
      split_ifs
      · simp
      · exact haeval_poly Q
      · simp
    rw [← AlgHom.comp_apply, hhom]
    exact hvanish
  have hR0 : R = 0 := comp_eq_zero_of_one_le_natDegree hu hR_comp
  have hevalB : (e P).eval B = 0 := by
    let φ : MvPolynomial (Fin (n + 1)) K →+* MvPolynomial (Fin n) K :=
      (Polynomial.evalRingHom B).comp e.toRingHom
    have hφP : φ P = (e P).eval B := rfl
    have hφ_eq : φ P = Polynomial.aeval (X i) R := by
      have hφ_eval₂ : φ = MvPolynomial.eval₂Hom (algebraMap K (MvPolynomial (Fin n) K))
          (fun k ↦ φ (X k)) := by
        apply MvPolynomial.ringHom_ext
        · intro a
          rw [eval₂Hom_C]
          change (e (C a)).eval B = C a
          rw [show C a = algebraMap K (MvPolynomial (Fin (n + 1)) K) a from rfl,
            AlgEquiv.commutes]
          change (Polynomial.C (C a)).eval B = C a
          exact Polynomial.eval_C
        · intro k; simp
      have hR_eval₂ : Polynomial.aeval (X i) R =
          MvPolynomial.eval₂Hom (algebraMap K (MvPolynomial (Fin n) K))
            (fun k : Fin (n + 1) ↦
              Polynomial.aeval (X i)
                (if k = i.succ then Polynomial.X else if k = j.succ then Q else 0)) P := by
        dsimp [R]
        have hhom : (Polynomial.aeval (X i : MvPolynomial (Fin n) K)).comp
            (aeval (fun k : Fin (n + 1) ↦
              if k = i.succ then Polynomial.X else if k = j.succ then Q else 0)) =
            aeval (fun k : Fin (n + 1) ↦
              Polynomial.aeval (X i : MvPolynomial (Fin n) K)
                (if k = i.succ then Polynomial.X else if k = j.succ then Q else 0)) := by
          apply MvPolynomial.algHom_ext
          intro k
          simp
        rw [← AlgHom.comp_apply, hhom]
        rfl
      rw [hφ_eval₂, hR_eval₂]
      refine MvPolynomial.eval₂Hom_congr' rfl (fun k hk _ ↦ ?_) rfl
      have hmem := hPvars hk
      clear hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · change (e (X i.succ)).eval B = _
        simp [hei]
      · have hji : j.succ ≠ i.succ := fun h ↦ hij (Fin.succ_inj.mp h).symm
        change (e (X j.succ)).eval B = _
        simp [hej, hji, B]
    rw [← hφP, hφ_eq, hR0, map_zero]
  have hdvd_e : e D ∣ e P := by
    rw [heD, Polynomial.dvd_iff_isRoot]
    exact hevalB
  obtain ⟨W_e, hWe⟩ := hdvd_e
  set W : MvPolynomial (Fin (n + 1)) K := e.symm W_e
  have hPW : P = D * W := by
    apply e.injective
    rw [map_mul, AlgEquiv.apply_symm_apply, hWe]
  have hD_irred : Irreducible D :=
    (MulEquiv.irreducible_iff e.toMulEquiv).mp (heD ▸ irreducible_X_sub_C_domain B)
  have hW_unit : IsUnit W :=
    (hP_irred.isUnit_or_isUnit hPW).resolve_left hD_irred.not_isUnit
  obtain ⟨c, hc_unit, hWc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hW_unit
  refine ⟨c, hc_unit.ne_zero, ?_⟩
  rw [hPW, hWc, mul_comm]

/-- **Medvedev–Scanlon Invariant Hypersurface Theorem** (A. Medvedev and T. Scanlon,
*Invariant varieties for polynomial dynamical systems*, Ann. of Math. (2) **179** (2014), no. 1,
81–177, Theorem 2.30 & Proposition 2.34, `doi:10.4007/annals.2014.179.1.2`; see also K. Nguyen,
*Algebraic independence of local conjugacies and related questions in polynomial dynamics*,
Proc. Amer. Math. Soc. **143** (2015), no. 4, 1491–1499, Section 3 & Remark 3.1): over an
algebraically closed field $K$ of characteristic zero, if $d \ge 2$, $g_1, \dots, g_n \in K[X]$
are positive iterates of disintegrated polynomials of common degree $d$, and
$P \in K[X_0, \dots, X_n]$ defines an irreducible invariant hypersurface for
$(X^d, g_1, \dots, g_n)$ involving at least two variables (`2 ≤ P.vars.card`), then there exist
distinct indices $i \ne j$ in `Fin n` such that $g_i$ and $g_j$ are semi-conjugate to a common
polynomial $h \in K[X]$. -/
@[megatheorem_corollary]
theorem medvedevScanlon_invariantHypersurface
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {n d : ℕ} {g : Fin n → Polynomial K} {P : MvPolynomial (Fin (n + 1)) K}
    (hd : 2 ≤ d)
    (hg : ∀ i, (g i).natDegree = d ∧ IsIterateOfDisintegrated (g i))
    (hP : IsInvariantHypersurface (Polynomial.X ^ d) g P)
    (hvars : 2 ≤ P.vars.card) :
    ∃ i j : Fin n, i ≠ j ∧ ∃ h : Polynomial K,
      IsSemiConjugate (g i) h ∧ IsSemiConjugate (g j) h := by
  obtain ⟨i, j, hPvars, h, u, v, hu, hv, hgu, hgv, _, _⟩ :=
    medvedevScanlon_invariantHypersurface_param hd hg hP hvars
  have hij : i ≠ j := by
    rintro rfl
    rw [Finset.pair_eq_singleton] at hPvars
    rw [hPvars, Finset.card_singleton] at hvars
    omega
  have hh_deg : h.natDegree = d := by
    have hdeg := congr_arg Polynomial.natDegree hgu
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_comp, (hg i).1] at hdeg
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < u.natDegree)
      (by rw [← hdeg, mul_comm])
  refine ⟨i, j, hij, h, ?_, ?_⟩
  · exact isSemiConjugate_iff.mpr
      ⟨(hg i).1 ▸ hd, hh_deg ▸ hd, u, hu, hgu⟩
  · exact isSemiConjugate_iff.mpr
      ⟨(hg j).1 ▸ hd, hh_deg ▸ hd, v, hv, hgv⟩

/-- **Medvedev–Scanlon Diagonal Invariant Hypersurface Classification** (A. Medvedev and T. Scanlon,
*Invariant varieties for polynomial dynamical systems*, Ann. of Math. (2) **179** (2014), no. 1,
81–177, Theorem 2.30 & Theorem 6.24, `doi:10.4007/annals.2014.179.1.2`): over an algebraically
closed field $K$ of characteristic zero, if $d \ge 2$, $g \in K[X]$ is a positive iterate of a
disintegrated polynomial of degree $d$, and $P \in K[X_0, \dots, X_n]$ defines an irreducible
invariant hypersurface for the diagonal-tail map $(X^d, g, \dots, g)$ involving at least two
variables (`2 ≤ P.vars.card`), then there exist distinct indices $i \ne j$ in `Fin n`, a
non-constant polynomial $Q \in K[X]$ commuting with $g$, and a nonzero scalar $c \in K$ such that
$P = C(c) (X_{i+1} - Q(X_{j+1}))$. -/
@[megatheorem_corollary]
theorem medvedevScanlon_diagonal_invariantHypersurface
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {n d : ℕ} {g : Polynomial K} {P : MvPolynomial (Fin (n + 1)) K}
    (hd : 2 ≤ d) (hg_deg : g.natDegree = d) (hg : IsIterateOfDisintegrated g)
    (hP : IsInvariantHypersurface (Polynomial.X ^ d) (fun _ : Fin n ↦ g) P)
    (hvars : 2 ≤ P.vars.card) :
    ∃ i j : Fin n, i ≠ j ∧
      ∃ Q : Polynomial K, 1 ≤ Q.natDegree ∧ g.comp Q = Q.comp g ∧
        ∃ c : K, c ≠ 0 ∧ P = C c * (X i.succ - Polynomial.aeval (X j.succ) Q) := by
  obtain ⟨i, j, hPvars, h, u, v, hu, hv, hgu, hgv, hvanish, hdvd⟩ :=
    medvedevScanlon_invariantHypersurface_param hd (fun _ ↦ ⟨hg_deg, hg⟩) hP hvars
  have hij : i ≠ j := by
    rintro rfl
    rw [Finset.pair_eq_singleton] at hPvars
    rw [hPvars, Finset.card_singleton] at hvars
    omega
  have hh_deg : h.natDegree = g.natDegree := by
    have hdeg := congr_arg Polynomial.natDegree hgu
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_comp] at hdeg
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < u.natDegree)
      (by rw [← hdeg, mul_comm])
  rcases hdvd (HasCommonIterate.refl g) with huv | hvu
  · obtain ⟨Q, hQdeg, hvQ, hQcomm⟩ :=
      exists_comm_comp_of_semiconj_dvd (hg_deg ▸ hd) hh_deg hu hv huv hgu hgv
    have hvanish' :
        aeval (fun k ↦ if k = i.succ then u else if k = j.succ then Q.comp u else 0) P = 0 := by
      simpa [hvQ] using hvanish
    obtain ⟨c, hc0, hPeq⟩ :=
      eq_C_mul_X_sub_aeval_of_param hij hP.irreducible hPvars.subset hu hvanish'
    exact ⟨j, i, hij.symm, Q, hQdeg, hQcomm, c, hc0, hPeq⟩
  · obtain ⟨Q, hQdeg, huQ, hQcomm⟩ :=
      exists_comm_comp_of_semiconj_dvd (hg_deg ▸ hd) hh_deg hv hu hvu hgv hgu
    have hPvars' : P.vars ⊆ {j.succ, i.succ} := by
      rw [hPvars, Finset.pair_comm]
    have hvanish' :
        aeval (fun k ↦ if k = j.succ then v else if k = i.succ then Q.comp v else 0) P = 0 := by
      have hfun :
          (fun k : Fin (n + 1) ↦ if k = j.succ then v else if k = i.succ then Q.comp v else 0) =
          (fun k ↦ if k = i.succ then u else if k = j.succ then v else 0) := by
        funext k
        by_cases hki : k = i.succ
        · subst hki
          have hne : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_inj.mp h)
          simp [hne, huQ]
        · by_cases hkj : k = j.succ
          · subst hkj; simp [hki]
          · simp [hki, hkj]
      rw [hfun]
      exact hvanish
    obtain ⟨c, hc0, hPeq⟩ :=
      eq_C_mul_X_sub_aeval_of_param hij.symm hP.irreducible hPvars' hv hvanish'
    exact ⟨i, j, hij, Q, hQdeg, hQcomm, c, hc0, hPeq⟩

/-- Specialization of `PaperLib.MvPolynomial.medvedevScanlon_invariantHypersurface` to families of
disintegrated polynomials $g : \mathrm{Fin}\, n \to K[X]$ of common degree $d \ge 2$. -/
@[megatheorem_corollary]
theorem exists_isSemiConjugate_of_isInvariantHypersurface_disintegrated
    [Field K] [CharZero K] [IsAlgClosed K]
    {n d : ℕ} {g : Fin n → Polynomial K} {P : MvPolynomial (Fin (n + 1)) K}
    (hd : 2 ≤ d)
    (hg : ∀ i, (g i).natDegree = d ∧ IsDisintegrated (g i))
    (hP : IsInvariantHypersurface (Polynomial.X ^ d) g P)
    (hvars : 2 ≤ P.vars.card) :
    ∃ i j : Fin n, i ≠ j ∧
      ∃ h : Polynomial K, IsSemiConjugate (g i) h ∧ IsSemiConjugate (g j) h :=
  medvedevScanlon_invariantHypersurface hd
    (fun i ↦ ⟨(hg i).1, IsIterateOfDisintegrated.of_isDisintegrated (hg i).2⟩) hP hvars

/-- Pair specialization ($n = 2$) of `PaperLib.MvPolynomial.medvedevScanlon_invariantHypersurface`:
if $g_0, g_1 \in K[X]$ are positive iterates of disintegrated polynomials of common degree
$d \ge 2$ and $(X^d, g_0, g_1)$ admits an invariant hypersurface $P \in K[X_0, X_1, X_2]$ in at
least two variables, then $g_0$ and $g_1$ are semi-conjugate to a common polynomial $h \in K[X]$. -/
@[megatheorem_corollary]
theorem exists_isSemiConjugate_pair_of_isInvariantHypersurface
    [Field K] [CharZero K] [IsAlgClosed K]
    {d : ℕ} {g₀ g₁ : Polynomial K} {P : MvPolynomial (Fin 3) K}
    (hd : 2 ≤ d)
    (hg₀_deg : g₀.natDegree = d) (hg₀ : IsIterateOfDisintegrated g₀)
    (hg₁_deg : g₁.natDegree = d) (hg₁ : IsIterateOfDisintegrated g₁)
    (hP : IsInvariantHypersurface (Polynomial.X ^ d) ![g₀, g₁] P)
    (hvars : 2 ≤ P.vars.card) :
    ∃ h : Polynomial K, IsSemiConjugate g₀ h ∧ IsSemiConjugate g₁ h := by
  have hg_all : ∀ k : Fin 2, (![g₀, g₁] k).natDegree = d ∧
      IsIterateOfDisintegrated (![g₀, g₁] k) := fun k ↦ by
    fin_cases k
    · exact ⟨hg₀_deg, hg₀⟩
    · exact ⟨hg₁_deg, hg₁⟩
  obtain ⟨i, j, hij, h, hi, hj⟩ := medvedevScanlon_invariantHypersurface (n := 2) hd
    hg_all hP hvars
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact ⟨h, hi, hj⟩
  · exact ⟨h, hj, hi⟩
  · exact absurd rfl hij

/-- Specialization of `PaperLib.MvPolynomial.medvedevScanlon_diagonal_invariantHypersurface` when
$g$ itself is disintegrated. -/
@[megatheorem_corollary]
theorem exists_comm_of_isInvariantHypersurface_diagonal_disintegrated
    [Field K] [CharZero K] [IsAlgClosed K]
    {n d : ℕ} {g : Polynomial K} {P : MvPolynomial (Fin (n + 1)) K}
    (hg : IsDisintegrated g) (hg_deg : g.natDegree = d)
    (hP : IsInvariantHypersurface (Polynomial.X ^ d) (fun _ : Fin n ↦ g) P)
    (hvars : 2 ≤ P.vars.card) :
    ∃ i j : Fin n, i ≠ j ∧
      ∃ Q : Polynomial K, 1 ≤ Q.natDegree ∧ g.comp Q = Q.comp g ∧
        ∃ c : K, c ≠ 0 ∧ P = C c * (X i.succ - Polynomial.aeval (X j.succ) Q) :=
  medvedevScanlon_diagonal_invariantHypersurface (hg_deg ▸ hg.two_le_natDegree) hg_deg
    (IsIterateOfDisintegrated.of_isDisintegrated hg) hP hvars

end MedvedevScanlon

section SharpnessCounterexamples

variable {K : Type*} [Field K]

/-- **Sharpness (under standard Lean axioms) of `PaperLib.Polynomial.IsIterateOfDisintegrated` in
`medvedevScanlon_invariantHypersurface`**: when $n = 1$ and $g_0(X) = X^2$ (non-disintegrated),
$P = X_0 - X_1 \in K[X_0, X_1]$ is an irreducible invariant hypersurface for $(X^2, X^2)$ involving
all $2$ variables (`P.vars.card = 2`), yet `Fin 1` has **no** distinct pair of indices $i \ne j$. -/
theorem isInvariantHypersurface_X_zero_sub_X_one_X_sq :
    IsInvariantHypersurface (Polynomial.X ^ 2 : Polynomial K) (fun _ : Fin 1 ↦ Polynomial.X ^ 2)
      (X 0 - X 1 : MvPolynomial (Fin 2) K) ∧
    (X 0 - X 1 : MvPolynomial (Fin 2) K).vars.card = 2 ∧
    ¬ ∃ i j : Fin 1, i ≠ j := by
  refine ⟨⟨?_, ⟨X 0 + X 1, ?_⟩⟩, ?_, ?_⟩
  · let e : MvPolynomial (Fin 2) K ≃ₐ[K] Polynomial (MvPolynomial (Fin 1) K) := finSuccEquiv K 1
    have hmap : e (X 0 - X 1 : MvPolynomial (Fin 2) K) =
        Polynomial.X - Polynomial.C (X (0 : Fin 1)) := by
      simp only [e, map_sub]
      change finSuccEquiv K 1 (X 0) - finSuccEquiv K 1 (X (0 : Fin 1).succ) = _
      rw [finSuccEquiv_X_zero, finSuccEquiv_X_succ]
    exact (MulEquiv.irreducible_iff e.toMulEquiv).mp (hmap ▸ irreducible_X_sub_C_domain _)
  · have h1 : (1 : Fin 2) = (0 : Fin 1).succ := rfl
    rw [map_sub, dynPullback_X_zero, h1, dynPullback_X_succ]
    simp only [map_pow, Polynomial.aeval_X]
    rw [← h1]
    ring
  · have hvars : (X 0 - X 1 : MvPolynomial (Fin 2) K).vars = {(0 : Fin 2), 1} := by
      classical
      ext v
      rw [mem_vars_iff_mem_support]
      fin_cases v
      · refine ⟨fun _ ↦ by decide, fun _ ↦ ⟨Finsupp.single 0 1, ?_, by simp⟩⟩
        rw [mem_support_iff, coeff_sub, coeff_X, coeff_X]
        have hne : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := fun h ↦ by
          have hv := DFunLike.congr_fun h 0; simp at hv
        simp [hne]
      · refine ⟨fun _ ↦ by decide, fun _ ↦ ⟨Finsupp.single 1 1, ?_, by simp⟩⟩
        rw [mem_support_iff, coeff_sub, coeff_X, coeff_X]
        have hne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := fun h ↦ by
          have hv := DFunLike.congr_fun h 0; simp at hv
        simp [hne]
    rw [hvars, Finset.card_pair (by decide)]
  · rintro ⟨i, j, hij⟩
    exact hij (Subsingleton.elim i j)

/-- **Sharpness (under standard Lean axioms) of `PaperLib.Polynomial.IsIterateOfDisintegrated` in
`medvedevScanlon_diagonal_invariantHypersurface`** (Part 1 — invariance and variable count): over
any field $K$, for the non-disintegrated map $g(X) = X^2$, the cuspidal cubic polynomial
$P = X_1^2 - X_2^3 \in K[X_0, X_1, X_2]$ is an irreducible invariant hypersurface for
$(X^2, X^2, X^2)$ involving two variables (`P.vars.card = 2`). -/
theorem isInvariantHypersurface_X_one_sq_sub_X_two_cube :
    IsInvariantHypersurface (Polynomial.X ^ 2 : Polynomial K) (fun _ : Fin 2 ↦ Polynomial.X ^ 2)
      (X 1 ^ 2 - X 2 ^ 3 : MvPolynomial (Fin 3) K) ∧
    (X 1 ^ 2 - X 2 ^ 3 : MvPolynomial (Fin 3) K).vars.card = 2 := by
  refine ⟨⟨?_, ⟨X 1 ^ 2 + X 2 ^ 3, ?_⟩⟩, ?_⟩
  · let e : MvPolynomial (Fin 3) K ≃ₐ[K] Polynomial (MvPolynomial (Fin 2) K) :=
      (renameEquiv K (Equiv.swap (0 : Fin 3) 1)).trans (finSuccEquiv K 2)
    let Q : Polynomial (MvPolynomial (Fin 2) K) :=
      Polynomial.X ^ 2 - Polynomial.C (X (1 : Fin 2) ^ 3)
    have hmap : e (X 1 ^ 2 - X 2 ^ 3 : MvPolynomial (Fin 3) K) = Q := by
      simp only [e, Q, AlgEquiv.trans_apply, map_sub, map_pow, renameEquiv_apply, rename_X]
      change finSuccEquiv K 2 (X 0) ^ 2 - finSuccEquiv K 2 (X (1 : Fin 2).succ) ^ 3 = _
      rw [finSuccEquiv_X_zero, finSuccEquiv_X_succ]
    suffices hirr : Irreducible Q from (MulEquiv.irreducible_iff e.toMulEquiv).mp (hmap ▸ hirr)
    have hmon : Q.Monic := Polynomial.monic_X_pow_sub_C _ two_ne_zero
    have hdeg : Q.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C _
    refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun p q hpq ↦ ?_⟩
    have hp0 : p ≠ 0 := fun h0 ↦ hmon.ne_zero (by rw [hpq, h0, zero_mul])
    have hq0 : q ≠ 0 := fun h0 ↦ hmon.ne_zero (by rw [hpq, h0, mul_zero])
    have hsum : p.natDegree + q.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, hdeg]
    have hlead : p.leadingCoeff * q.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hpq]
      exact hmon
    rcases (show p.natDegree = 0 ∨ q.natDegree = 0 ∨ (p.natDegree = 1 ∧ q.natDegree = 1) by omega)
      with hp_deg0 | hq_deg0 | ⟨hp1, q1⟩
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero hp_deg0]
      exact (isUnit_iff_exists_inv.mpr ⟨q.leadingCoeff,
        by rwa [Polynomial.leadingCoeff, hp_deg0] at hlead⟩).map Polynomial.C
    · right
      rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg0]
      have hql : q.leadingCoeff = q.coeff 0 := by rw [Polynomial.leadingCoeff, hq_deg0]
      rw [hql, mul_comm] at hlead
      exact (isUnit_iff_exists_inv.mpr ⟨p.leadingCoeff, hlead⟩).map Polynomial.C
    · exfalso
      have hp_lin : p = Polynomial.C p.leadingCoeff * Polynomial.X + Polynomial.C (p.coeff 0) :=
        Polynomial.eq_C_mul_X_add_C_of_natDegree_eq_one hp1
      let r : MvPolynomial (Fin 2) K := -q.leadingCoeff * p.coeff 0
      have hp_root : p.eval r = 0 := by
        calc p.eval r
            = (Polynomial.C p.leadingCoeff * Polynomial.X + Polynomial.C (p.coeff 0)).eval r :=
              congrArg (Polynomial.eval r) hp_lin
          _ = p.leadingCoeff * (-q.leadingCoeff * p.coeff 0) + p.coeff 0 := by
              simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
                Polynomial.eval_X, r]
          _ = (-(p.leadingCoeff * q.leadingCoeff) + 1) * p.coeff 0 := by ring
          _ = 0 := by rw [hlead, neg_add_cancel, zero_mul]
      have hQ_root : Q.eval r = 0 := by
        rw [hpq, Polynomial.eval_mul, hp_root, zero_mul]
      simp only [Q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C] at hQ_root
      have hr_sq : r ^ 2 = X (1 : Fin 2) ^ 3 := sub_eq_zero.mp hQ_root
      have hr0 : r ≠ 0 := fun hr_zero ↦ by
        rw [hr_zero, zero_pow two_ne_zero] at hr_sq
        have hev := congr_arg (eval (fun _ : Fin 2 ↦ (1 : K))) hr_sq
        simp at hev
      have htd : (r ^ 2).totalDegree = 2 * r.totalDegree := by
        rw [sq, totalDegree_mul_of_isDomain hr0 hr0, two_mul]
      have htd_eq := congr_arg totalDegree hr_sq
      rw [htd, totalDegree_X_pow] at htd_eq
      omega
  · have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
    have h2 : (2 : Fin 3) = (1 : Fin 2).succ := rfl
    rw [map_sub, map_pow, map_pow, h1, h2, dynPullback_X_succ, dynPullback_X_succ]
    simp only [map_pow, Polynomial.aeval_X]
    rw [← h1, ← h2]
    ring
  · have hvars : (X 1 ^ 2 - X 2 ^ 3 : MvPolynomial (Fin 3) K).vars = {(1 : Fin 3), 2} := by
      classical
      ext v
      rw [mem_vars_iff_mem_support]
      fin_cases v
      · refine ⟨?_, fun h ↦ by simp at h⟩
        rintro ⟨d, hd_supp, hd0⟩
        rw [mem_support_iff, coeff_sub, coeff_X_pow, coeff_X_pow] at hd_supp
        by_cases h1 : Finsupp.single 1 2 = d
        · rw [← h1, Finsupp.mem_support_iff, Finsupp.single_eq_of_ne (by decide)] at hd0
          exact False.elim (hd0 rfl)
        · by_cases h2 : Finsupp.single 2 3 = d
          · rw [← h2, Finsupp.mem_support_iff, Finsupp.single_eq_of_ne (by decide)] at hd0
            exact False.elim (hd0 rfl)
          · simp [h1, h2] at hd_supp
      · refine ⟨fun _ ↦ by decide, fun _ ↦ ⟨Finsupp.single 1 2, ?_, by simp⟩⟩
        rw [mem_support_iff, coeff_sub, coeff_X_pow, coeff_X_pow]
        have hne : Finsupp.single (2 : Fin 3) 3 ≠ Finsupp.single 1 2 := fun h ↦ by
          have hv := DFunLike.congr_fun h 1
          simp at hv
        simp [hne]
      · refine ⟨fun _ ↦ by decide, fun _ ↦ ⟨Finsupp.single 2 3, ?_, by simp⟩⟩
        rw [mem_support_iff, coeff_sub, coeff_X_pow, coeff_X_pow]
        have hne : Finsupp.single (1 : Fin 3) 2 ≠ Finsupp.single 2 3 := fun h ↦ by
          have hv := DFunLike.congr_fun h 2
          simp at hv
        simp [hne]
    rw [hvars, Finset.card_pair (by decide)]

/-- **Sharpness (under standard Lean axioms) of `PaperLib.Polynomial.IsIterateOfDisintegrated` in
`medvedevScanlon_diagonal_invariantHypersurface`** (Part 2 — non-graph form): over any field $K$,
the invariant hypersurface $P = X_1^2 - X_2^3 \in K[X_0, X_1, X_2]$ of
`isInvariantHypersurface_X_one_sq_sub_X_two_cube` is **not** of the graph form
$C(c) (X_{i+1} - Q(X_{j+1}))$ for any $i \ne j$ in `Fin 2`, $Q \in K[X]$, and $c \in K$. -/
theorem not_exists_graph_eq_X_one_sq_sub_X_two_cube :
    ¬ ∃ i j : Fin 2, i ≠ j ∧ ∃ Q : Polynomial K, ∃ c : K,
      (X 1 ^ 2 - X 2 ^ 3 : MvPolynomial (Fin 3) K) =
        C c * (X i.succ - Polynomial.aeval (X j.succ) Q) := by
  have h_aeval_deg : ∀ (R : Polynomial K) (w v : Fin 3) (d : ℕ), v ≠ w → 1 ≤ d →
      (Polynomial.aeval (X w) R : MvPolynomial (Fin 3) K).coeff (Finsupp.single v d) = 0 := by
    intro R w v d hv hd
    induction R using Polynomial.induction_on' with
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | monomial m a =>
      simp only [Polynomial.aeval_monomial, algebraMap_eq, coeff_C_mul, coeff_X_pow]
      have hne : Finsupp.single w m ≠ Finsupp.single v d := fun h ↦ by
        have hv' := DFunLike.congr_fun h v
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hv] at hv'
        omega
      simp [hne]
  rintro ⟨i, j, hij, Q, c, heq⟩
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · have hc := congr_arg
      (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (Finsupp.single (1 : Fin 3) 2)) heq
    have hlhs : (X 1 ^ 2 - X 2 ^ 3 : MvPolynomial (Fin 3) K).coeff
        (Finsupp.single (1 : Fin 3) 2) = 1 := by
      rw [coeff_sub, coeff_X_pow, coeff_X_pow]
      have hne : Finsupp.single (2 : Fin 3) 3 ≠ Finsupp.single 1 2 := fun h ↦ by
        have hv := DFunLike.congr_fun h 1; simp at hv
      simp [hne]
    have hrhs : (C c * (X (0 : Fin 2).succ - Polynomial.aeval (X (1 : Fin 2).succ) Q)).coeff
        (Finsupp.single (1 : Fin 3) 2) = 0 := by
      rw [coeff_C_mul, coeff_sub, coeff_X,
        h_aeval_deg Q (1 : Fin 2).succ 1 2 (by decide) (by decide)]
      have hne : Finsupp.single (1 : Fin 3) 1 ≠ Finsupp.single 1 2 := fun h ↦ by
        have hv := DFunLike.congr_fun h 1; simp at hv
      simp [hne]
    exact one_ne_zero (hlhs.symm.trans (hc.trans hrhs))
  · have hc := congr_arg
      (fun P : MvPolynomial (Fin 3) K ↦ P.coeff (Finsupp.single (2 : Fin 3) 3)) heq
    have hlhs : (X 1 ^ 2 - X 2 ^ 3 : MvPolynomial (Fin 3) K).coeff
        (Finsupp.single (2 : Fin 3) 3) = -1 := by
      rw [coeff_sub, coeff_X_pow, coeff_X_pow]
      have hne : Finsupp.single (1 : Fin 3) 2 ≠ Finsupp.single 2 3 := fun h ↦ by
        have hv := DFunLike.congr_fun h 2; simp at hv
      simp [hne]
    have hrhs : (C c * (X (1 : Fin 2).succ - Polynomial.aeval (X (0 : Fin 2).succ) Q)).coeff
        (Finsupp.single (2 : Fin 3) 3) = 0 := by
      rw [coeff_C_mul, coeff_sub, coeff_X,
        h_aeval_deg Q (0 : Fin 2).succ 2 3 (by decide) (by decide)]
      have hne : Finsupp.single (2 : Fin 3) 1 ≠ Finsupp.single 2 3 := fun h ↦ by
        have hv := DFunLike.congr_fun h 2; simp at hv
      simp [hne]
    exact neg_ne_zero.mpr one_ne_zero (hlhs.symm.trans (hc.trans hrhs))
  · exact hij rfl

/-- Unconditional base-case witness under standard Lean axioms for the conclusion of
`PaperLib.MvPolynomial.medvedevScanlon_invariantHypersurface_param`: for any polynomial
$g \in K[X]$, the diagonal hypersurface $P = X_1 - X_2 \in K[X_0, X_1, X_2]$ satisfies all
parametrization conclusions with $i = 0$, $j = 1$, $h = g$, and $u = v = X$. -/
example (g : Polynomial K) :
    let P : MvPolynomial (Fin 3) K := X 1 - X 2
    ∃ i j : Fin 2, P.vars = {i.succ, j.succ} ∧
      ∃ h u v : Polynomial K,
        1 ≤ u.natDegree ∧ 1 ≤ v.natDegree ∧
        g.comp u = u.comp h ∧ g.comp v = v.comp h ∧
        aeval (fun k ↦ if k = i.succ then u else if k = j.succ then v else 0) P = 0 ∧
        (HasCommonIterate g g → u.natDegree ∣ v.natDegree ∨ v.natDegree ∣ u.natDegree) := by
  refine ⟨0, 1, ?_, g, Polynomial.X, Polynomial.X, by simp, by simp, by simp, by simp,
    ?_, fun _ ↦ Or.inl dvd_rfl⟩
  · classical
    ext v
    rw [mem_vars_iff_mem_support]
    fin_cases v
    · refine ⟨?_, fun h ↦ by simp at h⟩
      rintro ⟨d, hd_supp, hd0⟩
      rw [mem_support_iff, coeff_sub, coeff_X, coeff_X] at hd_supp
      by_cases h1 : Finsupp.single (1 : Fin 3) 1 = d
      · rw [← h1, Finsupp.mem_support_iff, Finsupp.single_eq_of_ne (by decide)] at hd0
        exact False.elim (hd0 rfl)
      · by_cases h2 : Finsupp.single (2 : Fin 3) 1 = d
        · rw [← h2, Finsupp.mem_support_iff, Finsupp.single_eq_of_ne (by decide)] at hd0
          exact False.elim (hd0 rfl)
        · simp [h1, h2] at hd_supp
    · refine ⟨fun _ ↦ by decide, fun _ ↦ ⟨Finsupp.single 1 1, ?_, by simp⟩⟩
      rw [mem_support_iff, coeff_sub, coeff_X, coeff_X]
      have hne : Finsupp.single (2 : Fin 3) 1 ≠ Finsupp.single 1 1 := fun h ↦ by
        have hv := DFunLike.congr_fun h 1; simp at hv
      simp [hne]
    · refine ⟨fun _ ↦ by decide, fun _ ↦ ⟨Finsupp.single 2 1, ?_, by simp⟩⟩
      rw [mem_support_iff, coeff_sub, coeff_X, coeff_X]
      have hne : Finsupp.single (1 : Fin 3) 1 ≠ Finsupp.single 2 1 := fun h ↦ by
        have hv := DFunLike.congr_fun h 2; simp at hv
      simp [hne]
  · simp

end SharpnessCounterexamples

end PaperLib.MvPolynomial
