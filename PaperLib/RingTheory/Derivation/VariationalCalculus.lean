/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.RingTheory.Derivation.PolynomialLift

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Formal Variational Calculus on Scalar Differential Polynomial Rings

This module develops classical algebraic variational calculus on the scalar differential
polynomial ring `MvPolynomial ℕ R` equipped with the total spatial shift derivation
`MvPolynomial.natShiftDerivation R` (sending `X n ↦ X (n + 1)`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.MvPolynomial.evolutionDeriv`: the evolutionary derivation $D_F$ on
  $R[X_n : n \in \mathbb{N}]$ sending $X_n \mapsto D_x^n F$.
- `PaperLib.MvPolynomial.frechetDeriv`: the formal Fréchet derivative
  $P'[G] = \sum_k (\partial P / \partial X_k) D_x^k G$, coinciding with `evolutionDeriv G P`.
- `PaperLib.MvPolynomial.eulerOp`: the Euler (variational derivative) operator
  $\mathcal{L}_u(P) = \sum_k (-D_x)^k (\partial P / \partial X_k)$.
- `PaperLib.MvPolynomial.homotopyIntegrand`: the homotopy integrand
  $I_u(E) = \sum_{k \ge 1} \sum_{i=0}^{k-1} X_i (-D_x)^{k - i - 1} (\partial E / \partial X_k)$.
- `PaperLib.MvPolynomial.invDegreeScale`: the inverse-degree scaling operator on
  $R[X_n : n \in \mathbb{N}]$ over a $\mathbb{Q}$-algebra $R$.
- `PaperLib.MvPolynomial.homotopyOp`: the algebraic homotopy operator $\mathcal{H}_u(E)$ over any
  $\mathbb{Q}$-algebra, rescaling each homogeneous component of $I_u(E)$ by the inverse of its
  total degree.

## Main results

- `PaperLib.MvPolynomial.evolutionDeriv_natShiftDerivation`: commutativity $[D_F, D_x] = 0$.
- `PaperLib.MvPolynomial.pderiv_zero_natShiftDerivation`,
  `PaperLib.MvPolynomial.pderiv_succ_natShiftDerivation`: commutation relations between partial
  derivatives and $D_x$.
- `PaperLib.MvPolynomial.eulerOp_natShiftDerivation`: the fundamental exactness theorem
  $\mathcal{L}_u(D_x Q) = 0$ for every differential polynomial $Q$.
- `PaperLib.MvPolynomial.natShiftDerivation_homotopyIntegrand_add`: Olver's identity
  $D_x(I_u E) + X_0 \mathcal{L}_u(E) = E_{\mathrm{deg}}(E)$ relating the homotopy integrand, Euler
  operator, and Euler degree derivation `MvPolynomial.eulerDerivation`.
- `PaperLib.MvPolynomial.natShiftDerivation_homotopyOp`: exact inversion $D_x(\mathcal{H}_u E) =
  E - C(E(0))$ whenever $\mathcal{L}_u(E) = 0$.
- `PaperLib.MvPolynomial.intervalIntegral_homotopyIntegrand_eq_homotopyOp`: the real
  one-dimensional integral representation
  $\int_0^1 (I_u E)[\lambda v]\, d\lambda / \lambda = (\mathcal{H}_u E)[v]$.

## References

- P. J. Olver, *Applications of Lie Groups to Differential Equations*, 2nd ed., Graduate Texts in
  Mathematics 107, Springer-Verlag, New York, 1993, Ch. 4–5, doi:10.1007/978-1-4612-4350-2.
- L. A. Dickey, *Soliton Equations and Hamiltonian Systems*, 2nd ed., Advanced Series in
  Mathematical Physics 26, World Scientific, 2003, doi:10.1142/5108.
- I. M. Gel'fand and I. Ya. Dorfman, *Hamiltonian operators and algebraic structures related to
  them*, Functional Analysis and Its Applications 13 (1979), 248–262, doi:10.1007/bf01078363.
- S. Sternberg, *Some preliminary remarks on the formal variational calculus of Gel'fand and
  Dikii*, in *Differential Geometrical Methods in Mathematical Physics II*, Springer, 1978,
  399–407, doi:10.1007/bfb0063683.

## Tags

variational calculus, differential polynomial, Euler operator, Fréchet derivative, homotopy operator
-/

public section

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

section CommRing

variable {R : Type*} [CommRing R]

/-! ### 1. Evolutionary derivations, Fréchet derivatives, and commutator with $D_x$ -/

/-- The evolutionary $R$-derivation on $R[X_n : n \in \mathbb{N}]$ associated to $F$, sending
$X_n \mapsto D_x^n(F)$ where $D_x = \mathrm{natShiftDerivation}\; R$. -/
noncomputable def evolutionDeriv (F : MvPolynomial ℕ R) :
    Derivation R (MvPolynomial ℕ R) (MvPolynomial ℕ R) :=
  MvPolynomial.mkDerivation R fun k : ℕ ↦ (⇑(natShiftDerivation R))^[k] F

/-- Definitional characterization of `PaperLib.MvPolynomial.evolutionDeriv`. -/
theorem evolutionDeriv_def (F : MvPolynomial ℕ R) :
    evolutionDeriv F = MvPolynomial.mkDerivation R fun k : ℕ ↦ (⇑(natShiftDerivation R))^[k] F :=
  by rfl

/-- Evaluation of `PaperLib.MvPolynomial.evolutionDeriv` on a jet indeterminate $X_k$. -/
@[simp, grind =]
theorem evolutionDeriv_X (F : MvPolynomial ℕ R) (k : ℕ) :
    evolutionDeriv F (X k) = (⇑(natShiftDerivation R))^[k] F := by
  rw [evolutionDeriv_def, mkDerivation_X]

/-- The evolutionary derivation associated to `0` is the zero derivation. -/
@[simp]
theorem evolutionDeriv_zero : evolutionDeriv (0 : MvPolynomial ℕ R) = 0 := by
  ext k
  rw [evolutionDeriv_X, zero_apply, Function.iterate_fixed (map_zero _)]

/-- The formal Fréchet derivative $P'[G]$ of a differential polynomial $P$ in the direction $G$,
defined as `evolutionDeriv G P`. -/
noncomputable def frechetDeriv (P G : MvPolynomial ℕ R) : MvPolynomial ℕ R :=
  evolutionDeriv G P

/-- Definitional characterization of `PaperLib.MvPolynomial.frechetDeriv`. -/
theorem frechetDeriv_def (P G : MvPolynomial ℕ R) :
    frechetDeriv P G = evolutionDeriv G P :=
  by rfl

/-- Evaluation of `PaperLib.MvPolynomial.frechetDeriv` on a constant. -/
@[simp]
theorem frechetDeriv_C (r : R) (G : MvPolynomial ℕ R) :
    frechetDeriv (C r) G = 0 := by
  rw [frechetDeriv_def, ← algebraMap_eq, Derivation.map_algebraMap]

/-- Evaluation of `PaperLib.MvPolynomial.frechetDeriv` on `0` in its first argument. -/
@[simp]
theorem frechetDeriv_zero_left (G : MvPolynomial ℕ R) :
    frechetDeriv (0 : MvPolynomial ℕ R) G = 0 := by
  rw [frechetDeriv_def, map_zero]

/-- Evaluation of `PaperLib.MvPolynomial.frechetDeriv` on `0` in its direction argument. -/
@[simp]
theorem frechetDeriv_zero_right (P : MvPolynomial ℕ R) :
    frechetDeriv P (0 : MvPolynomial ℕ R) = 0 := by
  rw [frechetDeriv_def, evolutionDeriv_zero, zero_apply]

/-- Evaluation of `PaperLib.MvPolynomial.frechetDeriv` on a jet indeterminate $X_k$. -/
@[simp, grind =]
theorem frechetDeriv_X (k : ℕ) (G : MvPolynomial ℕ R) :
    frechetDeriv (X k) G = (⇑(natShiftDerivation R))^[k] G := by
  rw [frechetDeriv_def, evolutionDeriv_X]

/-- Additivity of `PaperLib.MvPolynomial.frechetDeriv` in its first argument. -/
@[simp]
theorem frechetDeriv_add (P Q G : MvPolynomial ℕ R) :
    frechetDeriv (P + Q) G = frechetDeriv P G + frechetDeriv Q G := by
  simp [frechetDeriv_def]

/-- $R$-homogeneity of `PaperLib.MvPolynomial.frechetDeriv` in its first argument. -/
@[simp]
theorem frechetDeriv_smul_left (r : R) (P G : MvPolynomial ℕ R) :
    frechetDeriv (r • P) G = r • frechetDeriv P G := by
  rw [frechetDeriv_def, frechetDeriv_def, Derivation.map_smul]

/-- Negation of `PaperLib.MvPolynomial.frechetDeriv` in its first argument. -/
@[simp]
theorem frechetDeriv_neg_left (P G : MvPolynomial ℕ R) :
    frechetDeriv (-P) G = -frechetDeriv P G := by
  rw [frechetDeriv_def, frechetDeriv_def, map_neg]

/-- Subtraction of `PaperLib.MvPolynomial.frechetDeriv` in its first argument. -/
@[simp]
theorem frechetDeriv_sub_left (P Q G : MvPolynomial ℕ R) :
    frechetDeriv (P - Q) G = frechetDeriv P G - frechetDeriv Q G := by
  rw [frechetDeriv_def, frechetDeriv_def, frechetDeriv_def, map_sub]

/-- Leibniz rule for `PaperLib.MvPolynomial.frechetDeriv` in its first argument. -/
theorem frechetDeriv_mul (P Q G : MvPolynomial ℕ R) :
    frechetDeriv (P * Q) G = P * frechetDeriv Q G + Q * frechetDeriv P G := by
  simp [frechetDeriv_def, smul_eq_mul]

private lemma iterate_natShiftDerivation_X (n k : ℕ) :
    (⇑(natShiftDerivation R))^[k] (X n : MvPolynomial ℕ R) = X (n + k) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, natShiftDerivation_X, Nat.add_assoc]

private lemma iterate_natShiftDerivation_smul (m : ℕ) (r : R) (a : MvPolynomial ℕ R) :
    (⇑(natShiftDerivation R))^[m] (r • a) = r • (⇑(natShiftDerivation R))^[m] a := by
  induction m with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Derivation.map_smul]

private lemma vars_monomial_sub (d : ℕ →₀ ℕ) (a : R) :
    (monomial d a).vars ⊆ d.support := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [vars_monomial ha]

/-- Explicit finite-sum formula for `PaperLib.MvPolynomial.evolutionDeriv` (and hence the Fréchet
derivative) in terms of partial derivatives $\partial P / \partial X_k$ over any finset containing
`P.vars`. -/
theorem evolutionDeriv_eq_sum_pderiv {P F : MvPolynomial ℕ R} {s : Finset ℕ}
    (hs : P.vars ⊆ s) :
    evolutionDeriv F P = ∑ k ∈ s, pderiv k P * (⇑(natShiftDerivation R))^[k] F := by
  classical
  have h1 : ∀ Q : MvPolynomial ℕ R,
      evolutionDeriv F Q = ∑ k ∈ Q.vars, pderiv k Q * (⇑(natShiftDerivation R))^[k] F := by
    intro Q
    induction Q using MvPolynomial.induction_on' with
    | monomial d a =>
      rw [evolutionDeriv_def, mkDerivation_monomial]
      have hvars : (monomial d a).vars ⊆ d.support := vars_monomial_sub d a
      rw [Finsupp.sum]
      have hsum :
          ∑ x ∈ (monomial d a).vars, pderiv x (monomial d a) * (⇑(natShiftDerivation R))^[x] F =
          ∑ x ∈ d.support, pderiv x (monomial d a) * (⇑(natShiftDerivation R))^[x] F := by
        refine Finset.sum_subset hvars ?_
        intro x _ hx
        rw [pderiv_eq_zero_of_notMem_vars hx, zero_mul]
      rw [hsum, Finset.smul_sum]
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [pderiv_monomial, smul_eq_mul, ← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_comm a]
    | add p q hp hq =>
      rw [map_add, hp, hq]
      have hp' : ∑ k ∈ p.vars, pderiv k p * (⇑(natShiftDerivation R))^[k] F =
          ∑ k ∈ (p.vars ∪ q.vars), pderiv k p * (⇑(natShiftDerivation R))^[k] F := by
        refine Finset.sum_subset Finset.subset_union_left ?_
        intro x _ hx
        rw [pderiv_eq_zero_of_notMem_vars hx, zero_mul]
      have hq' : ∑ k ∈ q.vars, pderiv k q * (⇑(natShiftDerivation R))^[k] F =
          ∑ k ∈ (p.vars ∪ q.vars), pderiv k q * (⇑(natShiftDerivation R))^[k] F := by
        refine Finset.sum_subset Finset.subset_union_right ?_
        intro x _ hx
        rw [pderiv_eq_zero_of_notMem_vars hx, zero_mul]
      have hpq' : ∑ k ∈ (p + q).vars, pderiv k (p + q) * (⇑(natShiftDerivation R))^[k] F =
          ∑ k ∈ (p.vars ∪ q.vars), pderiv k (p + q) * (⇑(natShiftDerivation R))^[k] F := by
        refine Finset.sum_subset (vars_add_subset p q) ?_
        intro x _ hx
        rw [pderiv_eq_zero_of_notMem_vars hx, zero_mul]
      rw [hp', hq', hpq', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [map_add, add_mul]
  rw [h1 P]
  refine Finset.sum_subset hs ?_
  intro k _ hk
  rw [pderiv_eq_zero_of_notMem_vars hk, zero_mul]

/-- Explicit `P.vars`-indexed sum formula for `PaperLib.MvPolynomial.frechetDeriv`. -/
theorem frechetDeriv_eq_sum_vars (P G : MvPolynomial ℕ R) :
    frechetDeriv P G = ∑ k ∈ P.vars, pderiv k P * (⇑(natShiftDerivation R))^[k] G :=
  evolutionDeriv_eq_sum_pderiv Finset.Subset.rfl

/-- Explicit finite-sum formula for `MvPolynomial.natShiftDerivation` over any finset containing
`P.vars`. -/
theorem natShiftDerivation_eq_sum_pderiv {P : MvPolynomial ℕ R} {s : Finset ℕ}
    (hs : P.vars ⊆ s) :
    natShiftDerivation R P = ∑ k ∈ s, pderiv k P * X (k + 1) := by
  have h : natShiftDerivation R = evolutionDeriv (X 1 : MvPolynomial ℕ R) := by
    ext k
    rw [natShiftDerivation_X, evolutionDeriv_X, iterate_natShiftDerivation_X, Nat.add_comm]
  rw [h, evolutionDeriv_eq_sum_pderiv hs]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [iterate_natShiftDerivation_X, Nat.add_comm]

/-- Explicit finite-sum formula for `MvPolynomial.eulerDerivation` over any finset containing
`P.vars`. -/
theorem eulerDerivation_eq_sum_pderiv {P : MvPolynomial ℕ R} {s : Finset ℕ}
    (hs : P.vars ⊆ s) :
    eulerDerivation R ℕ P = ∑ k ∈ s, pderiv k P * X k := by
  have h : eulerDerivation R ℕ = evolutionDeriv (X 0 : MvPolynomial ℕ R) := by
    ext k
    rw [eulerDerivation_X, evolutionDeriv_X, iterate_natShiftDerivation_X, Nat.zero_add]
  rw [h, evolutionDeriv_eq_sum_pderiv hs]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [iterate_natShiftDerivation_X, Nat.zero_add]

/-- Commutativity of an evolutionary derivation $D_F$ with the spatial shift derivation $D_x$. -/
theorem evolutionDeriv_natShiftDerivation (F P : MvPolynomial ℕ R) :
    evolutionDeriv F (natShiftDerivation R P) = natShiftDerivation R (evolutionDeriv F P) := by
  have hlie : ⁅evolutionDeriv F, natShiftDerivation R⁆ = 0 := by
    ext k
    simp only [Derivation.commutator_apply, zero_apply, natShiftDerivation_X,
      evolutionDeriv_X, Function.iterate_succ_apply', sub_self]
  have h0 := congr_arg (fun d : Derivation R (MvPolynomial ℕ R) (MvPolynomial ℕ R) ↦ d P) hlie
  simpa [Derivation.commutator_apply, sub_eq_zero] using h0

/-- Iterated commutativity $D_F(D_x^m P) = D_x^m(D_F P)$. -/
theorem evolutionDeriv_iterate_natShiftDerivation (F : MvPolynomial ℕ R) (m : ℕ)
    (P : MvPolynomial ℕ R) :
    evolutionDeriv F ((⇑(natShiftDerivation R))^[m] P) =
      (⇑(natShiftDerivation R))^[m] (evolutionDeriv F P) := by
  induction m generalizing P with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      evolutionDeriv_natShiftDerivation, ih]

/-- Commutator $[\partial / \partial X_0, D_x] = 0$. -/
theorem pderiv_zero_natShiftDerivation (P : MvPolynomial ℕ R) :
    pderiv 0 (natShiftDerivation R P) = natShiftDerivation R (pderiv 0 P) := by
  have hlie : ⁅pderiv (R := R) 0, natShiftDerivation R⁆ = 0 := by
    ext k
    simp only [Derivation.commutator_apply, zero_apply, natShiftDerivation_X]
    rw [pderiv_X_of_ne (Nat.succ_ne_zero k)]
    by_cases hk : k = 0
    · subst hk; simp
    · rw [pderiv_X_of_ne hk, map_zero, sub_self]
  have h0 := congr_arg (fun d : Derivation R (MvPolynomial ℕ R) (MvPolynomial ℕ R) ↦ d P) hlie
  simpa [Derivation.commutator_apply, sub_eq_zero] using h0

/-- Commutator $[\partial / \partial X_{k+1}, D_x] = \partial / \partial X_k$. -/
theorem pderiv_succ_natShiftDerivation (k : ℕ) (P : MvPolynomial ℕ R) :
    pderiv (k + 1) (natShiftDerivation R P) =
      natShiftDerivation R (pderiv (k + 1) P) + pderiv k P := by
  have hlie : ⁅pderiv (R := R) (k + 1), natShiftDerivation R⁆ = pderiv (R := R) k := by
    ext n
    simp only [Derivation.commutator_apply, natShiftDerivation_X]
    by_cases hnk : n = k
    · subst hnk
      simp [pderiv_X_of_ne (Nat.succ_ne_self n).symm]
    · have hsucc : n + 1 ≠ k + 1 := fun h ↦ hnk (Nat.succ.inj h)
      have h1 : pderiv (k + 1) (X (n + 1) : MvPolynomial ℕ R) = 0 := pderiv_X_of_ne hsucc
      have h2 : pderiv k (X n : MvPolynomial ℕ R) = 0 := pderiv_X_of_ne hnk
      by_cases hnk1 : n = k + 1
      · subst hnk1
        simp [h1, h2]
      · simp [h1, h2, pderiv_X_of_ne hnk1]
  have h0 := congr_arg (fun d : Derivation R (MvPolynomial ℕ R) (MvPolynomial ℕ R) ↦ d P) hlie
  simp only [Derivation.commutator_apply] at h0
  exact eq_add_of_sub_eq' h0

/-! ### 2. The Euler (variational derivative) operator and exactness -/

/-- The Euler (variational derivative) operator
$\mathcal{L}_u(P) = \sum_k (-1)^k D_x^k (\partial P / \partial X_k)$ on $R[X_n : n \in \mathbb{N}]$.
-/
noncomputable def eulerOp (P : MvPolynomial ℕ R) : MvPolynomial ℕ R :=
  ∑ k ∈ P.vars, (-1 : R) ^ k • (⇑(natShiftDerivation R))^[k] (pderiv k P)

/-- Definitional characterization of `PaperLib.MvPolynomial.eulerOp`. -/
theorem eulerOp_def (P : MvPolynomial ℕ R) :
    eulerOp P = ∑ k ∈ P.vars, (-1 : R) ^ k • (⇑(natShiftDerivation R))^[k] (pderiv k P) := by
  rfl

/-- Evaluating `PaperLib.MvPolynomial.eulerOp` over any finset containing `P.vars`. -/
theorem eulerOp_eq_sum {P : MvPolynomial ℕ R} {s : Finset ℕ} (hs : P.vars ⊆ s) :
    eulerOp P = ∑ k ∈ s, (-1 : R) ^ k • (⇑(natShiftDerivation R))^[k] (pderiv k P) := by
  rw [eulerOp_def]
  refine Finset.sum_subset hs ?_
  intro k _ hk
  rw [pderiv_eq_zero_of_notMem_vars hk, Function.iterate_fixed (map_zero _), smul_zero]

/-- `PaperLib.MvPolynomial.eulerOp` vanishes on constants. -/
@[simp]
theorem eulerOp_C (r : R) : eulerOp (C r : MvPolynomial ℕ R) = 0 := by
  rw [eulerOp_eq_sum (s := ∅) (by simp)]
  simp

/-- `PaperLib.MvPolynomial.eulerOp` vanishes on zero. -/
@[simp]
theorem eulerOp_zero : eulerOp (0 : MvPolynomial ℕ R) = 0 := by
  simpa using eulerOp_C (0 : R)

/-- `PaperLib.MvPolynomial.eulerOp` is additive. -/
@[simp]
theorem eulerOp_add (P Q : MvPolynomial ℕ R) :
    eulerOp (P + Q) = eulerOp P + eulerOp Q := by
  classical
  have hPQ : (P + Q).vars ⊆ P.vars ∪ Q.vars := vars_add_subset P Q
  rw [eulerOp_eq_sum hPQ, eulerOp_eq_sum (Finset.subset_union_left (s₂ := Q.vars)),
    eulerOp_eq_sum (Finset.subset_union_right (s₁ := P.vars)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [map_add, iterate_map_add, smul_add]

private lemma vars_smul_subset (r : R) (P : MvPolynomial ℕ R) : (r • P).vars ⊆ P.vars := by
  intro k hk
  rw [mem_vars_iff_mem_support] at hk ⊢
  obtain ⟨d, hd, hdk⟩ := hk
  exact ⟨d, MvPolynomial.support_smul hd, hdk⟩

/-- `PaperLib.MvPolynomial.eulerOp` is $R$-homogeneous. -/
@[simp]
theorem eulerOp_smul (r : R) (P : MvPolynomial ℕ R) :
    eulerOp (r • P) = r • eulerOp P := by
  rw [eulerOp_eq_sum (vars_smul_subset r P), eulerOp_def, Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [Derivation.map_smul, iterate_natShiftDerivation_smul, smul_comm]

/-- `PaperLib.MvPolynomial.eulerOp` respects negation. -/
@[simp]
theorem eulerOp_neg (P : MvPolynomial ℕ R) : eulerOp (-P) = -eulerOp P := by
  simpa using eulerOp_smul (-1 : R) P

/-- `PaperLib.MvPolynomial.eulerOp` respects subtraction. -/
@[simp]
theorem eulerOp_sub (P Q : MvPolynomial ℕ R) :
    eulerOp (P - Q) = eulerOp P - eulerOp Q := by
  rw [sub_eq_add_neg, eulerOp_add, eulerOp_neg, ← sub_eq_add_neg]

private lemma vars_subset_range_max (P : MvPolynomial ℕ R) :
    ∃ N : ℕ, P.vars ⊆ Finset.range N := by
  refine ⟨P.vars.sup id + 1, ?_⟩
  intro k hk
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))

/-- **Fundamental theorem of formal variational calculus**: the Euler operator annihilates every
total derivative, i.e., $\mathcal{L}_u(D_x Q) = 0$. -/
@[simp]
theorem eulerOp_natShiftDerivation (Q : MvPolynomial ℕ R) :
    eulerOp (natShiftDerivation R Q) = 0 := by
  obtain ⟨N₁, hN₁⟩ := vars_subset_range_max (natShiftDerivation R Q)
  obtain ⟨N₂, hN₂⟩ := vars_subset_range_max Q
  set N := max N₁ N₂
  have h1 : (natShiftDerivation R Q).vars ⊆ Finset.range (N + 1) :=
    hN₁.trans (Finset.range_mono (le_trans (le_max_left _ _) (Nat.le_succ _)))
  have h2 : Q.vars ⊆ Finset.range N := hN₂.trans (Finset.range_mono (le_max_right _ _))
  rw [eulerOp_eq_sum h1, Finset.sum_range_succ']
  simp only [pow_zero, one_smul, Function.iterate_zero, id_eq, pderiv_zero_natShiftDerivation]
  have hstep :
      ∑ k ∈ Finset.range N,
        (-1 : R) ^ (k + 1) • (⇑(natShiftDerivation R))^[k + 1]
          (pderiv (k + 1) (natShiftDerivation R Q)) =
      ∑ k ∈ Finset.range N,
        ((-1 : R) ^ (k + 1) • (⇑(natShiftDerivation R))^[k + 2] (pderiv (k + 1) Q) +
          (-1 : R) ^ (k + 1) • (⇑(natShiftDerivation R))^[k + 1] (pderiv k Q)) := by
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [pderiv_succ_natShiftDerivation, iterate_map_add, smul_add,
      ← Function.iterate_succ_apply (natShiftDerivation R) (k + 1)]
  rw [hstep, Finset.sum_add_distrib]
  have htele :
      (∑ k ∈ Finset.range N,
          (-1 : R) ^ (k + 1) • (⇑(natShiftDerivation R))^[k + 2] (pderiv (k + 1) Q)) +
        natShiftDerivation R (pderiv 0 Q) =
      ∑ k ∈ Finset.range (N + 1),
        (-1 : R) ^ k • (⇑(natShiftDerivation R))^[k + 1] (pderiv k Q) := by
    rw [Finset.sum_range_succ']
    simp
  have hrearr :
      (∑ k ∈ Finset.range N,
          (-1 : R) ^ (k + 1) • (⇑(natShiftDerivation R))^[k + 2] (pderiv (k + 1) Q)) +
        (∑ k ∈ Finset.range N,
          (-1 : R) ^ (k + 1) • (⇑(natShiftDerivation R))^[k + 1] (pderiv k Q)) +
        natShiftDerivation R (pderiv 0 Q) =
      ((∑ k ∈ Finset.range N,
          (-1 : R) ^ (k + 1) • (⇑(natShiftDerivation R))^[k + 2] (pderiv (k + 1) Q)) +
        natShiftDerivation R (pderiv 0 Q)) +
        ∑ k ∈ Finset.range N,
          (-1 : R) ^ (k + 1) • (⇑(natShiftDerivation R))^[k + 1] (pderiv k Q) := by
    abel
  rw [hrearr, htele, Finset.sum_range_succ]
  have hN_zero : pderiv N Q = 0 :=
    pderiv_eq_zero_of_notMem_vars (fun h ↦ (Finset.mem_range.mp (h2 h)).ne rfl)
  rw [hN_zero, Function.iterate_fixed (map_zero _), smul_zero, add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero ?_
  intro k _
  rw [pow_succ, mul_neg_one, neg_smul, add_neg_cancel]

/-! ### 3. The homotopy integrand, Olver's identity, and homotopy inversion -/

/-- The formal homotopy integrand
$I_u(E) = \sum_{k \ge 1} \sum_{i=0}^{k-1} X_i (-1)^{k-1-i} D_x^{k-1-i}(\partial E / \partial X_k)$.
-/
noncomputable def homotopyIntegrand (E : MvPolynomial ℕ R) : MvPolynomial ℕ R :=
  ∑ k ∈ E.vars, ∑ i ∈ Finset.range k,
    X i * ((-1 : R) ^ (k - 1 - i) • (⇑(natShiftDerivation R))^[k - 1 - i] (pderiv k E))

/-- Definitional characterization of `PaperLib.MvPolynomial.homotopyIntegrand`. -/
theorem homotopyIntegrand_def (E : MvPolynomial ℕ R) :
    homotopyIntegrand E = ∑ k ∈ E.vars, ∑ i ∈ Finset.range k,
      X i * ((-1 : R) ^ (k - 1 - i) • (⇑(natShiftDerivation R))^[k - 1 - i] (pderiv k E)) := by
  rfl

/-- Evaluating `PaperLib.MvPolynomial.homotopyIntegrand` over any finset containing `E.vars`. -/
theorem homotopyIntegrand_eq_sum {E : MvPolynomial ℕ R} {s : Finset ℕ} (hs : E.vars ⊆ s) :
    homotopyIntegrand E = ∑ k ∈ s, ∑ i ∈ Finset.range k,
      X i * ((-1 : R) ^ (k - 1 - i) • (⇑(natShiftDerivation R))^[k - 1 - i] (pderiv k E)) := by
  rw [homotopyIntegrand_def]
  refine Finset.sum_subset hs ?_
  intro k _ hk
  refine Finset.sum_eq_zero ?_
  intro i _
  rw [pderiv_eq_zero_of_notMem_vars hk, Function.iterate_fixed (map_zero _), smul_zero, mul_zero]

/-- `PaperLib.MvPolynomial.homotopyIntegrand` vanishes on constants. -/
@[simp]
theorem homotopyIntegrand_C (r : R) : homotopyIntegrand (C r : MvPolynomial ℕ R) = 0 := by
  rw [homotopyIntegrand_eq_sum (s := ∅) (by simp)]
  simp

/-- `PaperLib.MvPolynomial.homotopyIntegrand` vanishes on zero. -/
@[simp]
theorem homotopyIntegrand_zero : homotopyIntegrand (0 : MvPolynomial ℕ R) = 0 := by
  simpa using homotopyIntegrand_C (0 : R)

/-- `PaperLib.MvPolynomial.homotopyIntegrand` is additive. -/
@[simp]
theorem homotopyIntegrand_add (P Q : MvPolynomial ℕ R) :
    homotopyIntegrand (P + Q) = homotopyIntegrand P + homotopyIntegrand Q := by
  classical
  have hPQ : (P + Q).vars ⊆ P.vars ∪ Q.vars := vars_add_subset P Q
  rw [homotopyIntegrand_eq_sum hPQ,
    homotopyIntegrand_eq_sum (Finset.subset_union_left (s₂ := Q.vars)),
    homotopyIntegrand_eq_sum (Finset.subset_union_right (s₁ := P.vars)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [map_add, iterate_map_add, smul_add, mul_add]

/-- `PaperLib.MvPolynomial.homotopyIntegrand` is $R$-homogeneous. -/
@[simp]
theorem homotopyIntegrand_smul (r : R) (P : MvPolynomial ℕ R) :
    homotopyIntegrand (r • P) = r • homotopyIntegrand P := by
  rw [homotopyIntegrand_eq_sum (vars_smul_subset r P), homotopyIntegrand_def,
    Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Derivation.map_smul, iterate_natShiftDerivation_smul, smul_comm ((-1 : R) ^ _),
    mul_smul_comm]

/-- `PaperLib.MvPolynomial.homotopyIntegrand` respects negation. -/
@[simp]
theorem homotopyIntegrand_neg (P : MvPolynomial ℕ R) :
    homotopyIntegrand (-P) = -homotopyIntegrand P := by
  simpa using homotopyIntegrand_smul (-1 : R) P

/-- `PaperLib.MvPolynomial.homotopyIntegrand` respects subtraction. -/
@[simp]
theorem homotopyIntegrand_sub (P Q : MvPolynomial ℕ R) :
    homotopyIntegrand (P - Q) = homotopyIntegrand P - homotopyIntegrand Q := by
  rw [sub_eq_add_neg, homotopyIntegrand_add, homotopyIntegrand_neg, ← sub_eq_add_neg]

/-- Constant term of `PaperLib.MvPolynomial.homotopyIntegrand` always vanishes. -/
@[simp]
theorem constantCoeff_homotopyIntegrand (E : MvPolynomial ℕ R) :
    constantCoeff (homotopyIntegrand E) = 0 := by
  rw [homotopyIntegrand_def, map_sum]
  refine Finset.sum_eq_zero ?_
  intro k _
  rw [map_sum]
  refine Finset.sum_eq_zero ?_
  intro i _
  rw [map_mul, constantCoeff_X, zero_mul]

private lemma natShiftDerivation_homotopy_inner (k : ℕ) (A : MvPolynomial ℕ R) :
    natShiftDerivation R (∑ i ∈ Finset.range k,
      X i * ((-1 : R) ^ (k - 1 - i) • (⇑(natShiftDerivation R))^[k - 1 - i] A)) =
      X k * A - X 0 * ((-1 : R) ^ k • (⇑(natShiftDerivation R))^[k] A) := by
  cases k with
  | zero => simp
  | succ m =>
    rw [map_sum]
    have hterm : ∀ i ∈ Finset.range (m + 1),
        natShiftDerivation R
          (X i * ((-1 : R) ^ (m - i) • (⇑(natShiftDerivation R))^[m - i] A)) =
        X (i + 1) * ((-1 : R) ^ (m - i) • (⇑(natShiftDerivation R))^[m - i] A) -
        X i * ((-1 : R) ^ (m + 1 - i) • (⇑(natShiftDerivation R))^[m + 1 - i] A) := by
      intro i hi
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsucc_eq : (m - i).succ = m + 1 - i := by omega
      have hpow : (-1 : R) ^ (m + 1 - i) = -((-1 : R) ^ (m - i)) := by
        rw [← hsucc_eq, pow_succ, mul_neg_one]
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, natShiftDerivation_X,
        Derivation.map_smul, ← Function.iterate_succ_apply' (natShiftDerivation R) (m - i),
        hsucc_eq, hpow, neg_smul, mul_neg, sub_neg_eq_add, add_comm, mul_comm (X (i + 1))]
    have hsub : ∀ i ∈ Finset.range (m + 1), m + 1 - 1 - i = m - i := fun _ _ ↦ rfl
    calc
      ∑ i ∈ Finset.range (m + 1),
          natShiftDerivation R
            (X i * ((-1 : R) ^ (m + 1 - 1 - i) • (⇑(natShiftDerivation R))^[m + 1 - 1 - i] A))
          = ∑ i ∈ Finset.range (m + 1),
              (X (i + 1) * ((-1 : R) ^ (m - i) • (⇑(natShiftDerivation R))^[m - i] A) -
                X i * ((-1 : R) ^ (m + 1 - i) • (⇑(natShiftDerivation R))^[m + 1 - i] A)) :=
            Finset.sum_congr rfl fun i hi ↦ by rw [hsub i hi, hterm i hi]
      _ = X (m + 1) * ((-1 : R) ^ (m + 1 - (m + 1)) •
              (⇑(natShiftDerivation R))^[m + 1 - (m + 1)] A) -
            X 0 * ((-1 : R) ^ (m + 1 - 0) • (⇑(natShiftDerivation R))^[m + 1 - 0] A) := by
            let f : ℕ → MvPolynomial ℕ R := fun j ↦
              X j * ((-1 : R) ^ (m + 1 - j) • (⇑(natShiftDerivation R))^[m + 1 - j] A)
            have hcongr : ∀ i ∈ Finset.range (m + 1),
                X (i + 1) * ((-1 : R) ^ (m - i) • (⇑(natShiftDerivation R))^[m - i] A) -
                  X i * ((-1 : R) ^ (m + 1 - i) • (⇑(natShiftDerivation R))^[m + 1 - i] A) =
                f (i + 1) - f i := by
              intro i _
              simp only [f, Nat.succ_sub_succ_eq_sub]
            rw [Finset.sum_congr rfl hcongr, Finset.sum_range_sub]
      _ = X (m + 1) * A - X 0 * ((-1 : R) ^ (m + 1) • (⇑(natShiftDerivation R))^[m + 1] A) := by
            simp

/-- **Olver's fundamental homotopy identity**:
$D_x(I_u E) + X_0 \cdot \mathcal{L}_u(E) = \mathrm{eulerDerivation}(E)$ for every differential
polynomial $E$. -/
theorem natShiftDerivation_homotopyIntegrand_add (E : MvPolynomial ℕ R) :
    natShiftDerivation R (homotopyIntegrand E) + X 0 * eulerOp E = eulerDerivation R ℕ E := by
  rw [homotopyIntegrand_def, eulerOp_def, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    eulerDerivation_eq_sum_pderiv Finset.Subset.rfl]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [natShiftDerivation_homotopy_inner, sub_add_cancel, mul_comm]

end CommRing

section RatAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The $R$-linear operator on $R[X_n : n \in \mathbb{N}]$ rescaling each monomial $a X^s$ of
total degree $d = \sum_n s(n) \ge 1$ by $d^{-1}$ and annihilating the constant term ($d = 0$). -/
noncomputable def invDegreeScale (P : MvPolynomial ℕ R) : MvPolynomial ℕ R :=
  ∑ s ∈ P.support, monomial s (algebraMap ℚ R ((s.sum fun _ e ↦ e : ℚ)⁻¹) * P.coeff s)

/-- Definitional characterization of `PaperLib.MvPolynomial.invDegreeScale`. -/
theorem invDegreeScale_def (P : MvPolynomial ℕ R) :
    invDegreeScale P =
      ∑ s ∈ P.support, monomial s (algebraMap ℚ R ((s.sum fun _ e ↦ e : ℚ)⁻¹) * P.coeff s) := by
  rfl

/-- Evaluation of `PaperLib.MvPolynomial.invDegreeScale` on a single monomial. -/
@[simp]
theorem invDegreeScale_monomial (s : ℕ →₀ ℕ) (a : R) :
    invDegreeScale (monomial s a) =
      monomial s (algebraMap ℚ R ((s.sum fun _ e ↦ e : ℚ)⁻¹) * a) := by
  classical
  by_cases ha : a = 0
  · subst ha; simp [invDegreeScale_def]
  · rw [invDegreeScale_def, support_monomial]
    simp [ha, coeff_monomial]

/-- Coefficient formula for `PaperLib.MvPolynomial.invDegreeScale`. -/
@[simp]
theorem coeff_invDegreeScale (s : ℕ →₀ ℕ) (P : MvPolynomial ℕ R) :
    (invDegreeScale P).coeff s = algebraMap ℚ R ((s.sum fun _ e ↦ e : ℚ)⁻¹) * P.coeff s := by
  classical
  rw [invDegreeScale_def, coeff_sum]
  by_cases hs : s ∈ P.support
  · rw [Finset.sum_eq_single s]
    · simp [coeff_monomial]
    · intro b _ hbs; simp [coeff_monomial, hbs]
    · intro h; exact absurd hs h
  · have hc : P.coeff s = 0 := notMem_support_iff.mp hs
    rw [hc, mul_zero]
    refine Finset.sum_eq_zero ?_
    intro b hb
    have hbs : b ≠ s := fun h ↦ hs (h ▸ hb)
    simp [coeff_monomial, hbs]

/-- `PaperLib.MvPolynomial.invDegreeScale` vanishes on constants. -/
@[simp]
theorem invDegreeScale_C (r : R) : invDegreeScale (C r : MvPolynomial ℕ R) = 0 := by
  rw [C_apply, invDegreeScale_monomial]
  simp

/-- `PaperLib.MvPolynomial.invDegreeScale` vanishes on zero. -/
@[simp]
theorem invDegreeScale_zero : invDegreeScale (0 : MvPolynomial ℕ R) = 0 := by
  ext s
  simp

/-- `PaperLib.MvPolynomial.invDegreeScale` is additive. -/
@[simp]
theorem invDegreeScale_add (P Q : MvPolynomial ℕ R) :
    invDegreeScale (P + Q) = invDegreeScale P + invDegreeScale Q := by
  ext s
  simp [mul_add]

/-- `PaperLib.MvPolynomial.invDegreeScale` is $R$-linear. -/
@[simp]
theorem invDegreeScale_smul (r : R) (P : MvPolynomial ℕ R) :
    invDegreeScale (r • P) = r • invDegreeScale P := by
  ext s
  simp only [coeff_invDegreeScale, coeff_smul, smul_eq_mul]
  ring

/-- `PaperLib.MvPolynomial.invDegreeScale` respects negation. -/
@[simp]
theorem invDegreeScale_neg (P : MvPolynomial ℕ R) :
    invDegreeScale (-P) = -invDegreeScale P := by
  simpa using invDegreeScale_smul (-1 : R) P

/-- `PaperLib.MvPolynomial.invDegreeScale` respects subtraction. -/
@[simp]
theorem invDegreeScale_sub (P Q : MvPolynomial ℕ R) :
    invDegreeScale (P - Q) = invDegreeScale P - invDegreeScale Q := by
  rw [sub_eq_add_neg, invDegreeScale_add, invDegreeScale_neg, ← sub_eq_add_neg]

/-- Constant term of `PaperLib.MvPolynomial.invDegreeScale` always vanishes. -/
@[simp]
theorem constantCoeff_invDegreeScale (P : MvPolynomial ℕ R) :
    constantCoeff (invDegreeScale P) = 0 := by
  rw [constantCoeff_eq, coeff_invDegreeScale]
  simp

private lemma invDegreeScale_finset_sum {ι : Type*} (t : Finset ι) (f : ι → MvPolynomial ℕ R) :
    invDegreeScale (∑ i ∈ t, f i) = ∑ i ∈ t, invDegreeScale (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, invDegreeScale_add, ih]

/-- `PaperLib.MvPolynomial.invDegreeScale` inverts `MvPolynomial.eulerDerivation` up to the
constant term. -/
theorem invDegreeScale_eulerDerivation (P : MvPolynomial ℕ R) :
    invDegreeScale (eulerDerivation R ℕ P) = P - C (constantCoeff P) := by
  ext s
  have hcoeff_euler :
      (eulerDerivation R ℕ P).coeff s = ((s.sum fun _ e ↦ e : ℕ) : R) * P.coeff s := by
    have hlin : ∀ Q : MvPolynomial ℕ R,
        (eulerDerivation R ℕ Q).coeff s = ((s.sum fun _ e ↦ e : ℕ) : R) * Q.coeff s := by
      intro Q
      induction Q using MvPolynomial.induction_on' with
      | monomial d a =>
        rw [eulerDerivation_monomial, coeff_smul, nsmul_eq_mul]
        by_cases hds : d = s
        · subst hds; simp [coeff_monomial]
        · simp [coeff_monomial, hds]
      | add p q hp hq =>
        simp [hp, hq, mul_add]
    exact hlin P
  rw [coeff_invDegreeScale, hcoeff_euler, MvPolynomial.coeff_sub, coeff_C]
  by_cases hs : s = 0
  · subst hs
    simp [constantCoeff_eq]
  · have hsum_ne : (s.sum fun _ e ↦ e) ≠ 0 := by
      intro h0
      apply hs
      ext n
      have hle : s n ≤ s.sum fun _ e ↦ e := by
        by_cases hn : n ∈ s.support
        · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hn
        · simp [Finsupp.notMem_support_iff.mp hn]
      exact Nat.eq_zero_of_le_zero (h0 ▸ hle)
    have hsum_q : (s.sum fun _ e ↦ (e : ℚ)) = ((s.sum fun _ e ↦ e : ℕ) : ℚ) := by
      simp [Finsupp.sum]
    have hq_ne : ((s.sum fun _ e ↦ e : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hsum_ne
    have hcast : ((s.sum fun _ e ↦ e : ℕ) : R) =
        algebraMap ℚ R ((s.sum fun _ e ↦ e : ℕ) : ℚ) :=
      (map_natCast (algebraMap ℚ R) (s.sum fun _ e ↦ e)).symm
    have hmul : algebraMap ℚ R ((s.sum fun _ e ↦ (e : ℚ))⁻¹) *
        ((s.sum fun _ e ↦ e : ℕ) : R) = 1 := by
      rw [hsum_q, hcast, ← map_mul, inv_mul_cancel₀ hq_ne, map_one]
    have h0ne : (0 : ℕ →₀ ℕ) ≠ s := Ne.symm hs
    rw [show (if (0 : ℕ →₀ ℕ) = s then constantCoeff P else 0) = 0 by simp [h0ne], sub_zero,
      ← mul_assoc, hmul, one_mul]

private lemma sum_sub_single_add_single_eq (s : ℕ →₀ ℕ) {k : ℕ} (hk : k ∈ s.support) :
    ((s - Finsupp.single k 1 + Finsupp.single (k + 1) 1).sum fun _ e ↦ e) =
      s.sum fun _ e ↦ e := by
  have h1 : Finsupp.single k 1 ≤ s :=
    Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk))
  have hadd : (s - Finsupp.single k 1) + Finsupp.single k 1 = s := tsub_add_cancel_of_le h1
  have hsum_add : ∀ a b : ℕ →₀ ℕ,
      ((a + b).sum fun _ e ↦ e) = (a.sum fun _ e ↦ e) + (b.sum fun _ e ↦ e) :=
    fun a b ↦ Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  rw [hsum_add, Finsupp.sum_single_index rfl]
  conv_rhs => rw [← hadd, hsum_add, Finsupp.sum_single_index rfl]

/-- `MvPolynomial.natShiftDerivation` preserves total degree and therefore commutes with
`PaperLib.MvPolynomial.invDegreeScale`. -/
theorem natShiftDerivation_invDegreeScale (P : MvPolynomial ℕ R) :
    natShiftDerivation R (invDegreeScale P) = invDegreeScale (natShiftDerivation R P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [invDegreeScale_monomial, natShiftDerivation_def, mkDerivation_monomial,
      mkDerivation_monomial, Finsupp.sum, Finsupp.sum, Finset.smul_sum, Finset.smul_sum,
      invDegreeScale_finset_sum]
    refine Finset.sum_congr rfl ?_
    intro k hk
    simp only [X, smul_eq_mul]
    rw [monomial_mul_monomial, mul_one, smul_monomial, smul_monomial, invDegreeScale_monomial]
    have hsum_q :
        ((s - Finsupp.single k 1 + Finsupp.single (k + 1) 1).sum fun _ e ↦ (e : ℚ)) =
          (s.sum fun _ e ↦ (e : ℚ)) := by
      have hnat := sum_sub_single_add_single_eq s hk
      have h1 : ((s - Finsupp.single k 1 + Finsupp.single (k + 1) 1).sum fun _ e ↦ (e : ℚ)) =
          (((s - Finsupp.single k 1 + Finsupp.single (k + 1) 1).sum fun _ e ↦ e : ℕ) : ℚ) := by
        simp [Finsupp.sum]
      have h2 : (s.sum fun _ e ↦ (e : ℚ)) = ((s.sum fun _ e ↦ e : ℕ) : ℚ) := by
        simp [Finsupp.sum]
      rw [h1, h2, hnat]
    rw [hsum_q]
    congr 1
    simp only [smul_eq_mul, Finsupp.sum]
    ring
  | add p q hp hq =>
    rw [invDegreeScale_add, map_add, map_add, invDegreeScale_add, hp, hq]

/-- The algebraic homotopy operator $\mathcal{H}_u(E) = \mathrm{invDegreeScale}(I_u E)$ over any
$\mathbb{Q}$-algebra, inverting $D_x$ on exact differential polynomials without constant term. -/
noncomputable def homotopyOp (E : MvPolynomial ℕ R) : MvPolynomial ℕ R :=
  invDegreeScale (homotopyIntegrand E)

/-- Definitional characterization of `PaperLib.MvPolynomial.homotopyOp`. -/
theorem homotopyOp_def (E : MvPolynomial ℕ R) :
    homotopyOp E = invDegreeScale (homotopyIntegrand E) := by
  rfl

/-- `PaperLib.MvPolynomial.homotopyOp` vanishes on constants. -/
@[simp]
theorem homotopyOp_C (r : R) : homotopyOp (C r : MvPolynomial ℕ R) = 0 := by
  rw [homotopyOp_def, homotopyIntegrand_C, invDegreeScale_zero]

/-- `PaperLib.MvPolynomial.homotopyOp` vanishes on zero. -/
@[simp]
theorem homotopyOp_zero : homotopyOp (0 : MvPolynomial ℕ R) = 0 := by
  rw [homotopyOp_def, homotopyIntegrand_zero, invDegreeScale_zero]

/-- `PaperLib.MvPolynomial.homotopyOp` is additive. -/
@[simp]
theorem homotopyOp_add (P Q : MvPolynomial ℕ R) :
    homotopyOp (P + Q) = homotopyOp P + homotopyOp Q := by
  rw [homotopyOp_def, homotopyIntegrand_add, invDegreeScale_add, homotopyOp_def, homotopyOp_def]

/-- `PaperLib.MvPolynomial.homotopyOp` is $R$-linear. -/
@[simp]
theorem homotopyOp_smul (r : R) (P : MvPolynomial ℕ R) :
    homotopyOp (r • P) = r • homotopyOp P := by
  rw [homotopyOp_def, homotopyIntegrand_smul, invDegreeScale_smul, homotopyOp_def]

/-- `PaperLib.MvPolynomial.homotopyOp` respects negation. -/
@[simp]
theorem homotopyOp_neg (P : MvPolynomial ℕ R) :
    homotopyOp (-P) = -homotopyOp P := by
  rw [homotopyOp_def, homotopyIntegrand_neg, invDegreeScale_neg, homotopyOp_def]

/-- `PaperLib.MvPolynomial.homotopyOp` respects subtraction. -/
@[simp]
theorem homotopyOp_sub (P Q : MvPolynomial ℕ R) :
    homotopyOp (P - Q) = homotopyOp P - homotopyOp Q := by
  rw [homotopyOp_def, homotopyIntegrand_sub, invDegreeScale_sub, homotopyOp_def, homotopyOp_def]

/-- Constant term of `PaperLib.MvPolynomial.homotopyOp` always vanishes. -/
@[simp]
theorem constantCoeff_homotopyOp (E : MvPolynomial ℕ R) :
    constantCoeff (homotopyOp E) = 0 := by
  rw [homotopyOp_def, constantCoeff_invDegreeScale]

/-- **Homotopy inversion theorem**: if $E$ lies in the kernel of the Euler operator
($\mathcal{L}_u(E) = 0$), then $D_x(\mathcal{H}_u(E)) = E - C(E(0))$. -/
theorem natShiftDerivation_homotopyOp {E : MvPolynomial ℕ R} (hE : eulerOp E = 0) :
    natShiftDerivation R (homotopyOp E) = E - C (constantCoeff E) := by
  have h1 : natShiftDerivation R (homotopyIntegrand E) = eulerDerivation R ℕ E := by
    have h := natShiftDerivation_homotopyIntegrand_add E
    rw [hE, mul_zero, add_zero] at h
    exact h
  rw [homotopyOp_def, natShiftDerivation_invDegreeScale, h1, invDegreeScale_eulerDerivation]

/-- Corollary: if $\mathcal{L}_u(E) = 0$ and $E$ has zero constant term, then
$D_x(\mathcal{H}_u(E)) = E$. -/
theorem natShiftDerivation_homotopyOp_of_constantCoeff_eq_zero {E : MvPolynomial ℕ R}
    (hE : eulerOp E = 0) (h0 : constantCoeff E = 0) :
    natShiftDerivation R (homotopyOp E) = E := by
  rw [natShiftDerivation_homotopyOp hE, h0, map_zero, sub_zero]

end RatAlgebra

section RealIntegral

private lemma intervalIntegral_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hfi : IntervalIntegrable (f i) MeasureTheory.volume a b :=
      hf i (Finset.mem_insert_self i t)
    have hft : ∀ j ∈ t, IntervalIntegrable (f j) MeasureTheory.volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum_int : IntervalIntegrable (fun x ↦ ∑ j ∈ t, f j x) MeasureTheory.volume a b := by
      clear hi ih hfi hf
      induction t using Finset.induction_on with
      | empty => simp
      | insert k u hku ihu =>
        simp_rw [Finset.sum_insert hku]
        exact (hft k (Finset.mem_insert_self k u)).add
          (ihu fun j hj ↦ hft j (Finset.mem_insert_of_mem hj))
    rw [intervalIntegral.integral_add hfi hsum_int, ih hft]

/-- Real one-dimensional integral representation of `PaperLib.MvPolynomial.invDegreeScale` for any
polynomial with vanishing constant term:
$\int_0^1 P(\lambda v)\, \frac{d\lambda}{\lambda} = (\mathrm{invDegreeScale}\; P)(v)$. -/
theorem intervalIntegral_eval_div_eq_invDegreeScale {P : MvPolynomial ℕ ℝ}
    (h0 : constantCoeff P = 0) (v : ℕ → ℝ) :
    ∫ lam in (0 : ℝ)..1, MvPolynomial.eval (fun k ↦ lam * v k) P / lam =
      MvPolynomial.eval v (invDegreeScale P) := by
  have hd_pos_of_mem : ∀ s ∈ P.support, 1 ≤ s.sum fun _ e ↦ e := by
    intro s hs
    have hs_ne : s ≠ 0 := by
      intro hzero
      subst hzero
      have hc : P.coeff 0 = 0 := by rwa [← constantCoeff_eq]
      exact (mem_support_iff.mp hs) hc
    by_contra hlt
    have hd0 : (s.sum fun _ e ↦ e) = 0 := by omega
    apply hs_ne
    ext n
    by_cases hn : n ∈ s.support
    · exact Nat.eq_zero_of_le_zero
        (hd0 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hn)
    · exact Finsupp.notMem_support_iff.mp hn
  have hrewrite : ∀ lam : ℝ, lam ≠ 0 →
      MvPolynomial.eval (fun k ↦ lam * v k) P / lam =
        ∑ s ∈ P.support, (P.coeff s * (s.prod fun k e ↦ v k ^ e)) *
          lam ^ ((s.sum fun _ e ↦ e) - 1) := by
    intro lam hlam
    rw [eval_eq, Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro s hs
    have hd_pos := hd_pos_of_mem s hs
    have hprod : (s.prod fun k e ↦ (lam * v k) ^ e) =
        lam ^ (s.sum fun _ e ↦ e) * (s.prod fun k e ↦ v k ^ e) := by
      rw [Finsupp.prod, Finsupp.prod, Finsupp.sum]
      simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hprod_fin : (∏ k ∈ s.support, (lam * v k) ^ s k) =
        lam ^ (s.sum fun _ e ↦ e) * (s.prod fun k e ↦ v k ^ e) := by
      simpa [Finsupp.prod] using hprod
    have hpow_lam : lam ^ (s.sum fun _ e ↦ e) = lam ^ ((s.sum fun _ e ↦ e) - 1) * lam := by
      conv_lhs => rw [show (s.sum fun _ e ↦ e) = ((s.sum fun _ e ↦ e) - 1) + 1 by omega]
      rw [pow_succ]
    rw [hprod_fin, hpow_lam]
    field_simp [hlam]
  rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun lam hlam ↦
    hrewrite lam (by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hlam
      exact hlam.1.ne'))]
  rw [intervalIntegral_finset_sum_real]
  · rw [invDegreeScale_def, map_sum]
    refine Finset.sum_congr rfl ?_
    intro s hs
    have hd_pos := hd_pos_of_mem s hs
    rw [intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _),
      sub_zero, ← Nat.cast_one, ← Nat.cast_add, Nat.sub_add_cancel hd_pos, eval_monomial]
    have hsum_q : algebraMap ℚ ℝ ((s.sum fun _ e ↦ (e : ℚ))⁻¹) =
        ((s.sum fun _ e ↦ e : ℕ) : ℝ)⁻¹ := by
      have h1 : (s.sum fun _ e ↦ (e : ℚ)) = ((s.sum fun _ e ↦ e : ℕ) : ℚ) := by
        simp [Finsupp.sum]
      rw [h1, map_inv₀, map_natCast]
    rw [hsum_q]
    ring
  · intro s _
    exact (continuous_const.mul (continuous_pow _)).intervalIntegrable 0 1

/-- Real one-dimensional integral representation of the homotopy operator
$\mathcal{H}_u(E)[v] = \int_0^1 (I_u E)[\lambda v]\, \frac{d\lambda}{\lambda}$. -/
theorem intervalIntegral_homotopyIntegrand_eq_homotopyOp (E : MvPolynomial ℕ ℝ) (v : ℕ → ℝ) :
    ∫ lam in (0 : ℝ)..1,
        MvPolynomial.eval (fun k ↦ lam * v k) (homotopyIntegrand E) / lam =
      MvPolynomial.eval v (homotopyOp E) :=
  intervalIntegral_eval_div_eq_invDegreeScale (constantCoeff_homotopyIntegrand E) v

end RealIntegral

/-! ### 4. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-exactness witness: $\mathcal{L}_u(X_0^2) = 2 X_0$. -/
theorem eulerOp_X_zero_sq (R : Type*) [CommRing R] :
    eulerOp ((X 0 : MvPolynomial ℕ R) ^ 2) = 2 * X 0 := by
  by_cases hnt : Nontrivial R
  · have hsub : ((X 0 : MvPolynomial ℕ R) ^ 2).vars ⊆ {0} := by
      intro k hk
      have h := vars_pow (X 0 : MvPolynomial ℕ R) 2 hk
      rwa [vars_X] at h
    rw [eulerOp_eq_sum hsub, Finset.sum_singleton]
    simp [two_mul]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact Subsingleton.elim _ _

/-- Exactness witness: $\mathcal{H}_u(X_0 X_1) = \tfrac{1}{2} X_0^2$ over $\mathbb{Q}$. -/
theorem homotopyOp_X_zero_mul_X_one :
    homotopyOp (X 0 * X 1 : MvPolynomial ℕ ℚ) = C (1 / 2 : ℚ) * X 0 ^ 2 := by
  have hI : homotopyIntegrand (X 0 * X 1 : MvPolynomial ℕ ℚ) = X 0 ^ 2 := by
    have hsub : (X 0 * X 1 : MvPolynomial ℕ ℚ).vars ⊆ {0, 1} := by
      intro k hk
      have h := vars_mul (X 0 : MvPolynomial ℕ ℚ) (X 1) hk
      rw [vars_X, vars_X] at h
      simpa using h
    rw [homotopyIntegrand_eq_sum hsub, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    simp [Derivation.leibniz, sq]
  rw [homotopyOp_def, hI, show (X 0 : MvPolynomial ℕ ℚ) ^ 2 = monomial (Finsupp.single 0 2) 1 by
    simp [X, monomial_pow]]
  rw [invDegreeScale_monomial]
  simp [Finsupp.sum_single_index, C_mul_monomial]

end Witnesses

end PaperLib.MvPolynomial
