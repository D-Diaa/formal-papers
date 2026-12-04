/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Monad
public import PaperLib.Dynamics.NilfactorGowers.GowersBoxNorm

import Mathlib.Algebra.Order.Chebyshev

/-!
# Discrete Directional Derivatives and Gowers Norm Correlation Bounds for Multivariate Polynomials

This module develops discrete directional derivatives of multivariate polynomials over commutative
rings and connects them to finite-group Gowers uniformity norms from
`PaperLib.Dynamics.NilfactorGowers.GowersBoxNorm`, proved entirely under standard Lean axioms.

## Main definitions

* `PaperLib.BooleanFunction.mvPolyDirDeriv`: discrete directional derivative
  $\Delta_h P = P(X + h) - P(X)$ of $P \in R[X_i : i \in \iota]$.
* `PaperLib.BooleanFunction.iterMvPolyDirDeriv`: $k$-fold iterated discrete directional derivative
  $\Delta_h^{(k)} P$.

## Main results

* `PaperLib.BooleanFunction.mvPolyDirDeriv_eval`, `PaperLib.BooleanFunction.mvPolyDirDeriv_zero`,
  `PaperLib.BooleanFunction.mvPolyDirDeriv_C`, `PaperLib.BooleanFunction.mvPolyDirDeriv_X`,
  `PaperLib.BooleanFunction.mvPolyDirDeriv_add`, `PaperLib.BooleanFunction.mvPolyDirDeriv_sub`,
  `PaperLib.BooleanFunction.mvPolyDirDeriv_neg`, `PaperLib.BooleanFunction.mvPolyDirDeriv_smul`,
  `PaperLib.BooleanFunction.mvPolyDirDeriv_zero_dir`: evaluation and $R$-linearity laws.
* `PaperLib.BooleanFunction.totalDegree_mvPolyDirDeriv_le_sub_one`,
  `PaperLib.BooleanFunction.totalDegree_mvPolyDirDeriv_le`,
  `PaperLib.BooleanFunction.mvPolyDirDeriv_eq_zero_of_totalDegree_eq_zero`,
  `PaperLib.BooleanFunction.totalDegree_iterMvPolyDirDeriv_le`,
  `PaperLib.BooleanFunction.iterMvPolyDirDeriv_eq_zero_of_totalDegree_lt`: degree lowering and
  vanishing of iterated directional derivatives.
* `PaperLib.BooleanFunction.norm_addChar_eq_one`,
  `PaperLib.BooleanFunction.star_addChar_eq_neg`: unit modulus and conjugation of complex additive
  characters on finite abelian groups.
* `PaperLib.BooleanFunction.norm_expect_mul_addChar_eval_sq_le`,
  `PaperLib.BooleanFunction.norm_expect_mul_addChar_eval_pow_le_iter`,
  `PaperLib.BooleanFunction.norm_expect_mul_addChar_eval_pow_le_degree_zero`,
  `PaperLib.BooleanFunction.norm_expect_mul_addChar_eval_le_gowersNorm`: directional-derivative
  Cauchy–Schwarz reduction and Gowers $U^{d+1}$ correlation bound for degree-$\le d$ polynomial
  phases.
* `PaperLib.BooleanFunction.iterMulDeriv_pi_prod`,
  `PaperLib.BooleanFunction.expect_norm_expect_iterMulDeriv_pi_prod`,
  `PaperLib.BooleanFunction.gowersBoxDiag_pi_prod`,
  `PaperLib.BooleanFunction.gowersNorm_pi_prod`: product factorization of iterated multiplicative
  derivatives, Gowers box evaluations, and Gowers $U^k$ norms.

## References

* W. T. Gowers, *A new proof of Szemerédi's theorem*, Geometric and Functional Analysis 11 (2001),
  no. 3, 465–588. DOI: 10.1007/s00039-001-0332-9.
* T. Tao, *Higher Order Fourier Analysis*, Graduate Studies in Mathematics 142, American
  Mathematical Society, 2012. DOI: 10.1090/gsm/142.
* T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge Studies in Advanced Mathematics 105,
  Cambridge University Press, 2006. DOI: 10.1017/cbo9780511755149.

## Tags

discrete directional derivative, multivariate polynomial, Gowers norm, additive character,
Cauchy-Schwarz
-/

public section

open Finset
open scoped BigOperators

namespace PaperLib.BooleanFunction

/-! ### Discrete Directional Derivatives of Multivariate Polynomials -/

section MvPolyDirDeriv

variable {ι R : Type*} [CommRing R]

/-- The discrete directional derivative $\Delta_h P = P(X + h) - P(X)$ of a multivariate polynomial
$P \in R[X_i : i \in \iota]$ in direction $h : \iota \to R$. -/
noncomputable def mvPolyDirDeriv (h : ι → R) (P : MvPolynomial ι R) : MvPolynomial ι R :=
  MvPolynomial.bind₁ (fun i ↦ MvPolynomial.X i + MvPolynomial.C (h i)) P - P

/-- Definitional unfolding of `PaperLib.BooleanFunction.mvPolyDirDeriv`. -/
lemma mvPolyDirDeriv_def (h : ι → R) (P : MvPolynomial ι R) :
    mvPolyDirDeriv h P =
      MvPolynomial.bind₁ (fun i ↦ MvPolynomial.X i + MvPolynomial.C (h i)) P - P := by
  rfl

/-- Evaluating `PaperLib.BooleanFunction.mvPolyDirDeriv h P` at `x` yields `P(x + h) - P(x)`. -/
@[simp, grind =]
lemma mvPolyDirDeriv_eval (h x : ι → R) (P : MvPolynomial ι R) :
    MvPolynomial.eval x (mvPolyDirDeriv h P) =
      MvPolynomial.eval (x + h) P - MvPolynomial.eval x P := by
  rw [mvPolyDirDeriv_def, map_sub]
  congr 1
  change MvPolynomial.aeval x
      (MvPolynomial.bind₁ (fun i ↦ MvPolynomial.X i + MvPolynomial.C (h i)) P) =
    MvPolynomial.aeval (x + h) P
  rw [MvPolynomial.aeval_bind₁]
  congr 1
  ext i
  simp only [map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Algebra.algebraMap_self,
    RingHom.id_apply, Pi.add_apply]

/-- The discrete directional derivative of the zero polynomial is zero. -/
@[simp, grind =]
lemma mvPolyDirDeriv_zero (h : ι → R) : mvPolyDirDeriv h (0 : MvPolynomial ι R) = 0 := by
  simp only [mvPolyDirDeriv_def, map_zero, sub_self]

/-- The discrete directional derivative of a constant polynomial is zero. -/
@[simp, grind =]
lemma mvPolyDirDeriv_C (h : ι → R) (c : R) :
    mvPolyDirDeriv h (MvPolynomial.C c) = 0 := by
  simp only [mvPolyDirDeriv_def, MvPolynomial.bind₁_C_right, sub_self]

/-- The discrete directional derivative of a coordinate variable `X i` in direction `h` is
`C (h i)`. -/
@[simp, grind =]
lemma mvPolyDirDeriv_X (h : ι → R) (i : ι) :
    mvPolyDirDeriv h (MvPolynomial.X i) = MvPolynomial.C (h i) := by
  simp only [mvPolyDirDeriv_def, MvPolynomial.bind₁_X_right, add_sub_cancel_left]

/-- `PaperLib.BooleanFunction.mvPolyDirDeriv h` preserves addition. -/
@[simp, grind =]
lemma mvPolyDirDeriv_add (h : ι → R) (P Q : MvPolynomial ι R) :
    mvPolyDirDeriv h (P + Q) = mvPolyDirDeriv h P + mvPolyDirDeriv h Q := by
  simp only [mvPolyDirDeriv_def, map_add]
  abel

/-- `PaperLib.BooleanFunction.mvPolyDirDeriv h` preserves subtraction. -/
@[simp, grind =]
lemma mvPolyDirDeriv_sub (h : ι → R) (P Q : MvPolynomial ι R) :
    mvPolyDirDeriv h (P - Q) = mvPolyDirDeriv h P - mvPolyDirDeriv h Q := by
  simp only [mvPolyDirDeriv_def, map_sub]
  abel

/-- `PaperLib.BooleanFunction.mvPolyDirDeriv h` preserves negation. -/
@[simp, grind =]
lemma mvPolyDirDeriv_neg (h : ι → R) (P : MvPolynomial ι R) :
    mvPolyDirDeriv h (-P) = -mvPolyDirDeriv h P := by
  simp only [mvPolyDirDeriv_def, map_neg]
  abel

/-- `PaperLib.BooleanFunction.mvPolyDirDeriv h` is `R`-homogeneous. -/
@[simp, grind =]
lemma mvPolyDirDeriv_smul (h : ι → R) (c : R) (P : MvPolynomial ι R) :
    mvPolyDirDeriv h (c • P) = c • mvPolyDirDeriv h P := by
  simp only [mvPolyDirDeriv_def, map_smul, smul_sub]

/-- Taking the discrete directional derivative along the zero shift yields `0`. -/
@[simp, grind =]
lemma mvPolyDirDeriv_zero_dir (P : MvPolynomial ι R) :
    mvPolyDirDeriv (0 : ι → R) P = 0 := by
  simp only [mvPolyDirDeriv_def, Pi.zero_apply, map_zero, add_zero,
    MvPolynomial.bind₁_X_left, AlgHom.id_apply, sub_self]

private lemma mvPolyDirDeriv_sum {κ : Type*} (h : ι → R) (s : Finset κ)
    (F : κ → MvPolynomial ι R) :
    mvPolyDirDeriv h (∑ k ∈ s, F k) = ∑ k ∈ s, mvPolyDirDeriv h (F k) := by
  simp only [mvPolyDirDeriv_def, map_sum, Finset.sum_sub_distrib]

/-- Any constant (`totalDegree = 0`) polynomial has vanishing discrete directional derivative. -/
theorem mvPolyDirDeriv_eq_zero_of_totalDegree_eq_zero (h : ι → R) {P : MvPolynomial ι R}
    (hP : P.totalDegree = 0) : mvPolyDirDeriv h P = 0 := by
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hP, mvPolyDirDeriv_C]

private lemma totalDegree_X_le_one (i : ι) :
    (MvPolynomial.X i : MvPolynomial ι R).totalDegree ≤ 1 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [Subsingleton.elim (MvPolynomial.X i : MvPolynomial ι R) 0, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le 1
  · exact (MvPolynomial.totalDegree_X i).le

private lemma totalDegree_shift_le (h : ι → R) (P : MvPolynomial ι R) :
    (MvPolynomial.bind₁ (fun i ↦ MvPolynomial.X i + MvPolynomial.C (h i)) P).totalDegree ≤
      P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun s hs ↦ ?_
  rw [MvPolynomial.bind₁_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd s.support _).trans ?_
  calc
    (∑ i ∈ s.support, ((MvPolynomial.X i + MvPolynomial.C (h i)) ^ s i).totalDegree)
        ≤ ∑ i ∈ s.support, s i := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          refine (MvPolynomial.totalDegree_pow _ _).trans ?_
          have hlin : (MvPolynomial.X i + MvPolynomial.C (h i)).totalDegree ≤ 1 :=
            (MvPolynomial.totalDegree_add _ _).trans
              (max_le (totalDegree_X_le_one i) (by simp))
          exact (Nat.mul_le_mul_left (s i) hlin).trans_eq (Nat.mul_one (s i))
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hs

private lemma totalDegree_mvPolyDirDeriv_monomial_one (h : ι → R) (n : ℕ) :
    ∀ s : ι →₀ ℕ, (s.sum fun _ e ↦ e) = n →
      (mvPolyDirDeriv h (MvPolynomial.monomial s (1 : R))).totalDegree ≤ n - 1 := by
  induction n with
  | zero =>
    intro s hs
    have hs0 : s = 0 := by
      ext i
      by_contra hi
      have hmem : i ∈ s.support := Finsupp.mem_support_iff.mpr hi
      have hpos : 1 ≤ s.sum fun _ e ↦ e := by
        rw [Finsupp.sum]
        calc
          1 ≤ s i := Nat.one_le_iff_ne_zero.mpr hi
          _ ≤ ∑ j ∈ s.support, s j :=
            Finset.single_le_sum (f := fun j ↦ s j) (fun _ _ ↦ Nat.zero_le _) hmem
      omega
    subst hs0
    rw [MvPolynomial.monomial_zero', mvPolyDirDeriv_C, MvPolynomial.totalDegree_zero]
  | succ n ih =>
    intro s hs
    have hsupp : s.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : (s.sum fun _ e ↦ e) = 0 := by
        rw [Finsupp.sum, hempty, Finset.sum_empty]
      omega
    obtain ⟨i, hi⟩ := hsupp
    have hsi : 1 ≤ s i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    let s' : ι →₀ ℕ := s - Finsupp.single i 1
    have hs_eq : s = Finsupp.single i 1 + s' := by
      classical
      ext j
      simp only [s', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hji : i = j
      · subst hji; simp only [↓reduceIte]; omega
      · simp only [hji, ↓reduceIte, zero_add, tsub_zero]
    have hs'_sum : (s'.sum fun _ e ↦ e) = n := by
      have hsum_add : (s.sum fun _ e ↦ e) =
          ((Finsupp.single i (1 : ℕ)).sum fun _ e ↦ e) + (s'.sum fun _ e ↦ e) := by
        rw [hs_eq]
        exact Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      have hsingle : ((Finsupp.single i (1 : ℕ)).sum fun _ e ↦ e) = 1 :=
        Finsupp.sum_single_index rfl
      omega
    have hmon : (MvPolynomial.monomial s (1 : R)) =
        MvPolynomial.X i * MvPolynomial.monomial s' (1 : R) := by
      rw [hs_eq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    set Q : MvPolynomial ι R := MvPolynomial.monomial s' (1 : R)
    have hQ_deg : Q.totalDegree ≤ n :=
      (MvPolynomial.totalDegree_monomial_le s' (1 : R)).trans_eq hs'_sum
    have hprod : mvPolyDirDeriv h (MvPolynomial.X i * Q) =
        MvPolynomial.X i * mvPolyDirDeriv h Q +
          MvPolynomial.C (h i) *
            MvPolynomial.bind₁ (fun j ↦ MvPolynomial.X j + MvPolynomial.C (h j)) Q := by
      simp only [mvPolyDirDeriv_def, map_mul, MvPolynomial.bind₁_X_right]
      ring
    rw [hmon, hprod]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · cases n with
      | zero =>
        have hQ0 : Q.totalDegree = 0 := Nat.le_zero.mp hQ_deg
        rw [mvPolyDirDeriv_eq_zero_of_totalDegree_eq_zero h hQ0, mul_zero,
          MvPolynomial.totalDegree_zero]
      | succ m =>
        have hih : (mvPolyDirDeriv h Q).totalDegree ≤ m := ih s' hs'_sum
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have hXi := totalDegree_X_le_one (R := R) i
        omega
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (totalDegree_shift_le h Q).trans (by omega)

/-- **Degree lowering**: discrete directional differentiation reduces total degree by at least `1`
(with truncated subtraction `0 - 1 = 0` in `ℕ`). -/
theorem totalDegree_mvPolyDirDeriv_le_sub_one (h : ι → R) (P : MvPolynomial ι R) :
    (mvPolyDirDeriv h P).totalDegree ≤ P.totalDegree - 1 := by
  conv_lhs => rw [P.as_sum, mvPolyDirDeriv_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun s hs ↦ ?_
  have hsmul : MvPolynomial.monomial s (P.coeff s) =
      P.coeff s • MvPolynomial.monomial s (1 : R) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsmul, mvPolyDirDeriv_smul]
  refine (MvPolynomial.totalDegree_smul_le (P.coeff s) _).trans ?_
  refine (totalDegree_mvPolyDirDeriv_monomial_one h (s.sum fun _ e ↦ e) s rfl).trans ?_
  exact Nat.sub_le_sub_right (MvPolynomial.le_totalDegree hs) 1

/-- If `P.totalDegree ≤ d + 1`, then `(mvPolyDirDeriv h P).totalDegree ≤ d`. -/
theorem totalDegree_mvPolyDirDeriv_le {d : ℕ} (h : ι → R) {P : MvPolynomial ι R}
    (hP : P.totalDegree ≤ d + 1) : (mvPolyDirDeriv h P).totalDegree ≤ d :=
  (totalDegree_mvPolyDirDeriv_le_sub_one h P).trans (Nat.sub_le_of_le_add hP)

/-- The $k$-fold iterated discrete directional derivative $\Delta_h^{(k)} P$ of a multivariate
polynomial $P \in R[X_i : i \in \iota]$ along directions $h : \mathrm{Fin}\,k \to (\iota \to R)$. -/
noncomputable def iterMvPolyDirDeriv :
    ∀ {k : ℕ}, (Fin k → ι → R) → MvPolynomial ι R → MvPolynomial ι R
  | 0, _, P => P
  | k + 1, h, P => mvPolyDirDeriv (h (Fin.last k)) (iterMvPolyDirDeriv (Fin.init h) P)

/-- The $0$-fold iterated discrete directional derivative is the identity. -/
@[simp, grind =]
lemma iterMvPolyDirDeriv_zero (h : Fin 0 → ι → R) (P : MvPolynomial ι R) :
    iterMvPolyDirDeriv h P = P := by
  rfl

/-- Recursive step for the $(k + 1)$-fold iterated discrete directional derivative. -/
@[simp, grind =]
lemma iterMvPolyDirDeriv_succ {k : ℕ} (h : Fin (k + 1) → ι → R) (P : MvPolynomial ι R) :
    iterMvPolyDirDeriv h P =
      mvPolyDirDeriv (h (Fin.last k)) (iterMvPolyDirDeriv (Fin.init h) P) := by
  rfl

/-- Iterated discrete directional differentiation lowers total degree by at least `k`. -/
theorem totalDegree_iterMvPolyDirDeriv_le {k d : ℕ} (h : Fin k → ι → R) {P : MvPolynomial ι R}
    (hP : P.totalDegree ≤ d) :
    (iterMvPolyDirDeriv h P).totalDegree ≤ d - k := by
  induction k with
  | zero => simpa using hP
  | succ k ih =>
    rw [iterMvPolyDirDeriv_succ]
    have hstep := totalDegree_mvPolyDirDeriv_le_sub_one (h (Fin.last k))
      (iterMvPolyDirDeriv (Fin.init h) P)
    have hprev := ih (Fin.init h)
    omega

/-- Any `k`-fold discrete directional derivative of a polynomial of total degree `< k` vanishes. -/
theorem iterMvPolyDirDeriv_eq_zero_of_totalDegree_lt {k : ℕ} (h : Fin k → ι → R)
    {P : MvPolynomial ι R} (hP : P.totalDegree < k) :
    iterMvPolyDirDeriv h P = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    rw [iterMvPolyDirDeriv_succ]
    refine mvPolyDirDeriv_eq_zero_of_totalDegree_eq_zero (h (Fin.last k)) ?_
    have hle := totalDegree_iterMvPolyDirDeriv_le (Fin.init h) (Nat.le_of_lt_succ hP)
    omega

end MvPolyDirDeriv

/-! ### Unit Modulus and Conjugation of Finite-Group Complex Additive Characters -/

section AddCharUnit

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- Every complex additive character on a finite abelian group takes unit-modulus values. -/
theorem norm_addChar_eq_one (ψ : AddChar G ℂ) (x : G) : ‖ψ x‖ = 1 :=
  AddChar.norm_apply ψ x

/-- Complex conjugation of a finite-group complex additive character negates its argument. -/
theorem star_addChar_eq_neg (ψ : AddChar G ℂ) (x : G) : starRingEnd ℂ (ψ x) = ψ (-x) := by
  rw [← AddChar.inv_apply_eq_conj, AddChar.map_neg_eq_inv]

end AddCharUnit

/-! ### Directional-Derivative Cauchy–Schwarz and Gowers `U^{d+1}` Correlation Bound -/

section GowersCorrelation

private def finSnocEquiv (k : ℕ) (α : Type*) : ((Fin k → α) × α) ≃ (Fin (k + 1) → α) :=
  ⟨fun p ↦ Fin.snoc p.fst p.snd, fun f ↦ (Fin.init f, f (Fin.last k)),
    fun ⟨_, _⟩ ↦ by ext <;> simp [Fin.init], Fin.snoc_init_self⟩

private lemma expect_fin_succ {k : ℕ} {α M : Type*} [Fintype α] [AddCommMonoid M]
    [Module ℚ≥0 M] (F : (Fin (k + 1) → α) → M) :
    (𝔼 h : Fin (k + 1) → α, F h) = 𝔼 h' : Fin k → α, 𝔼 t : α, F (Fin.snoc h' t) := by
  rw [← Fintype.expect_equiv (finSnocEquiv k α) (fun p ↦ F (Fin.snoc p.fst p.snd)) F
    (fun _ ↦ rfl), ← Finset.univ_product_univ, Finset.expect_product]

private lemma norm_expect_le {κ : Type*} (s : Finset κ) (F : κ → ℂ) :
    ‖𝔼 i ∈ s, F i‖ ≤ 𝔼 i ∈ s, ‖F i‖ := by
  simp only [Finset.expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le s F) (Nat.cast_nonneg _)

private lemma sq_expect_le_expect_sq {κ : Type*} [Fintype κ] [Nonempty κ] (u : κ → ℝ) :
    (𝔼 i : κ, u i) ^ 2 ≤ 𝔼 i : κ, u i ^ 2 := by
  have hcs := Finset.expect_mul_sq_le_sq_mul_sq (Finset.univ : Finset κ) u (fun _ ↦ (1 : ℝ))
  simp only [mul_one, one_pow, Finset.expect_const Finset.univ_nonempty] at hcs
  exact hcs

private lemma parityConj_prod {κ : Type*} (s : Finset κ) (k : ℕ) (F : κ → ℂ) :
    AddCommGroup.parityConj k (∏ i ∈ s, F i) = ∏ i ∈ s, AddCommGroup.parityConj k (F i) := by
  simp only [AddCommGroup.parityConj_def]
  split_ifs <;> simp only [map_prod]

private lemma parityConj_expect {κ : Type*} (s : Finset κ) (k : ℕ) (F : κ → ℂ) :
    AddCommGroup.parityConj k (𝔼 i ∈ s, F i) = 𝔼 i ∈ s, AddCommGroup.parityConj k (F i) := by
  simp only [AddCommGroup.parityConj_def]
  split_ifs
  · rfl
  · exact map_expect (starRingEnd ℂ) F s

private lemma parityConj_sub {d k : ℕ} (hk : k ≤ d) (z : ℂ) :
    AddCommGroup.parityConj (d - k) z =
      AddCommGroup.parityConj d (AddCommGroup.parityConj k z) := by
  rw [← AddCommGroup.parityConj_add, show d + k = (d - k) + (k + k) by omega,
    AddCommGroup.parityConj_add, AddCommGroup.parityConj_add, AddCommGroup.parityConj_involutive]

private lemma norm_expect_iterMulDeriv_eq {d : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
    (h : Fin d → G) (f : G → ℂ) :
    ‖𝔼 x : G, AddCommGroup.iterMulDeriv h f x‖ =
      ‖𝔼 x : G, ∏ ω : Fin d → Bool,
        AddCommGroup.parityConj (AddCommGroup.cubeWeight ω)
          (f (x + AddCommGroup.cubeShift ω h))‖ := by
  have hstep : (𝔼 x : G, AddCommGroup.iterMulDeriv h f x) =
      AddCommGroup.parityConj d (𝔼 x : G, ∏ ω : Fin d → Bool,
        AddCommGroup.parityConj (AddCommGroup.cubeWeight ω)
          (f (x + AddCommGroup.cubeShift ω h))) := by
    rw [parityConj_expect]
    refine Finset.expect_congr rfl fun x _ ↦ ?_
    rw [AddCommGroup.iterMulDeriv_eq_prod, parityConj_prod]
    exact Finset.prod_congr rfl fun ω _ ↦ parityConj_sub (AddCommGroup.cubeWeight_le ω) _
  rw [hstep, AddCommGroup.norm_parityConj]

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Fintype R]

/-- **Single-step directional-derivative Cauchy–Schwarz bound**: squaring the correlation against a
polynomial phase replaces `f` with `AddCommGroup.mulDeriv h f` and `P` with
`PaperLib.BooleanFunction.mvPolyDirDeriv h P`. -/
theorem norm_expect_mul_addChar_eval_sq_le (f : (ι → R) → ℂ) (ψ : AddChar R ℂ)
    (P : MvPolynomial ι R) :
    ‖𝔼 x : ι → R, f x * ψ (MvPolynomial.eval x P)‖ ^ 2 ≤
      𝔼 h : ι → R, ‖𝔼 x : ι → R,
        AddCommGroup.mulDeriv h f x * ψ (MvPolynomial.eval x (mvPolyDirDeriv h P))‖ := by
  let g : (ι → R) → ℂ := fun x ↦ f x * ψ (MvPolynomial.eval x P)
  have hsqC : ((‖𝔼 x : ι → R, g x‖ ^ 2 : ℝ) : ℂ) =
      𝔼 h : ι → R, 𝔼 x : ι → R,
        AddCommGroup.mulDeriv h f x * ψ (MvPolynomial.eval x (mvPolyDirDeriv h P)) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_expect, Fintype.expect_mul_expect,
      Finset.expect_comm]
    have hshift (x : ι → R) :
        (𝔼 y : ι → R, g y * starRingEnd ℂ (g x)) =
          𝔼 h : ι → R,
            AddCommGroup.mulDeriv h f x * ψ (MvPolynomial.eval x (mvPolyDirDeriv h P)) := by
      refine (Fintype.expect_equiv (Equiv.addLeft x) _ _ fun h ↦ ?_).symm
      dsimp only [g]
      rw [Equiv.coe_addLeft, map_mul, AddCommGroup.mulDeriv_apply, mvPolyDirDeriv_eval,
        star_addChar_eq_neg, sub_eq_add_neg, AddChar.map_add_eq_mul]
      ring
    simp_rw [hshift]
    rw [Finset.expect_comm]
  have hnorm : ‖𝔼 x : ι → R, g x‖ ^ 2 =
      ‖𝔼 h : ι → R, 𝔼 x : ι → R,
        AddCommGroup.mulDeriv h f x * ψ (MvPolynomial.eval x (mvPolyDirDeriv h P))‖ := by
    rw [← hsqC, Complex.norm_of_nonneg (sq_nonneg _)]
  rw [show (𝔼 x : ι → R, f x * ψ (MvPolynomial.eval x P)) = 𝔼 x : ι → R, g x from rfl, hnorm]
  exact norm_expect_le Finset.univ _

/-- **Iterated $k$-step directional-derivative Cauchy–Schwarz bound**. -/
theorem norm_expect_mul_addChar_eval_pow_le_iter (k : ℕ) (f : (ι → R) → ℂ) (ψ : AddChar R ℂ)
    (P : MvPolynomial ι R) :
    ‖𝔼 x : ι → R, f x * ψ (MvPolynomial.eval x P)‖ ^ (2 ^ k) ≤
      𝔼 h : Fin k → ι → R, ‖𝔼 x : ι → R,
        AddCommGroup.iterMulDeriv h f x * ψ (MvPolynomial.eval x (iterMvPolyDirDeriv h P))‖ := by
  induction k with
  | zero =>
    rw [pow_zero, pow_one,
      show (Finset.univ : Finset (Fin 0 → ι → R)) = {Fin.elim0} from Finset.univ_unique,
      Finset.expect_singleton]
    simp only [AddCommGroup.iterMulDeriv_zero, iterMvPolyDirDeriv_zero]
    exact le_rfl
  | succ k ih =>
    have hsq := pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) ih 2
    rw [← pow_mul, ← pow_succ] at hsq
    refine hsq.trans ((sq_expect_le_expect_sq _).trans ?_)
    rw [expect_fin_succ]
    refine Finset.expect_le_expect fun h' _ ↦ ?_
    refine (norm_expect_mul_addChar_eval_sq_le (AddCommGroup.iterMulDeriv h' f) ψ
      (iterMvPolyDirDeriv h' P)).trans_eq ?_
    refine Finset.expect_congr rfl fun t _ ↦ ?_
    simp only [AddCommGroup.iterMulDeriv_succ, iterMvPolyDirDeriv_succ, Fin.init_snoc,
      Fin.snoc_last]

/-- **Degree-$0$ reduction**: if `P.totalDegree ≤ d`, then the $2^d$-th power of the correlation
against `ψ (eval x P)` is bounded by the mean modulus of `𝔼 x, iterMulDeriv h f x`. -/
theorem norm_expect_mul_addChar_eval_pow_le_degree_zero {d : ℕ} (f : (ι → R) → ℂ)
    (ψ : AddChar R ℂ) {P : MvPolynomial ι R} (hP : P.totalDegree ≤ d) :
    ‖𝔼 x : ι → R, f x * ψ (MvPolynomial.eval x P)‖ ^ (2 ^ d) ≤
      𝔼 h : Fin d → ι → R, ‖𝔼 x : ι → R, AddCommGroup.iterMulDeriv h f x‖ := by
  refine (norm_expect_mul_addChar_eval_pow_le_iter d f ψ P).trans_eq ?_
  refine Finset.expect_congr rfl fun h _ ↦ ?_
  have hdeg0 : (iterMvPolyDirDeriv h P).totalDegree = 0 :=
    Nat.le_zero.mp ((totalDegree_iterMvPolyDirDeriv_le h hP).trans_eq (Nat.sub_self d))
  have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
  have heval : ∀ x : ι → R,
      MvPolynomial.eval x (iterMvPolyDirDeriv h P) = (iterMvPolyDirDeriv h P).coeff 0 := by
    intro x
    conv_lhs => rw [hC]
    rw [MvPolynomial.eval_C]
  simp_rw [heval, ← Finset.expect_mul, norm_mul, norm_addChar_eq_one, mul_one]

/-- **Gowers $U^{d+1}$ correlation bound**: if `P.totalDegree ≤ d`, then the correlation of any
`f : (ι → R) → ℂ` against `ψ (MvPolynomial.eval x P)` is at most
`AddCommGroup.gowersNorm (d + 1) f`. -/
theorem norm_expect_mul_addChar_eval_le_gowersNorm {d : ℕ} (f : (ι → R) → ℂ)
    (ψ : AddChar R ℂ) {P : MvPolynomial ι R} (hP : P.totalDegree ≤ d) :
    ‖𝔼 x : ι → R, f x * ψ (MvPolynomial.eval x P)‖ ≤ AddCommGroup.gowersNorm (d + 1) f := by
  have hd1 : 1 ≤ d + 1 := Nat.succ_pos d
  have hpow : ‖𝔼 x : ι → R, f x * ψ (MvPolynomial.eval x P)‖ ^ (2 ^ (d + 1)) ≤
      AddCommGroup.gowersNorm (d + 1) f ^ (2 ^ (d + 1)) := by
    have h1 := pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _)
      (norm_expect_mul_addChar_eval_pow_le_degree_zero f ψ hP) 2
    rw [← pow_mul, ← pow_succ] at h1
    refine h1.trans ((sq_expect_le_expect_sq _).trans_eq ?_)
    rw [AddCommGroup.gowersNorm_pow_two_pow hd1 f,
      AddCommGroup.gowersBoxDiag_succ_eq_expect_norm_sq,
      ← Complex.ofReal_expect, Complex.ofReal_re]
    exact Finset.expect_congr rfl fun h _ ↦ by rw [norm_expect_iterMulDeriv_eq]
  exact le_of_pow_le_pow_left₀ (by positivity) (AddCommGroup.gowersNorm_nonneg hd1 f) hpow

end GowersCorrelation

/-! ### Product Factorization of Gowers Box Norms and Iterated Multiplicative Derivatives -/

section ProductFactorization

private lemma expect_pi_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] {K : Type*} [Field K] [CharZero K] (F : (i : ι) → α i → K) :
    (𝔼 x : (i : ι) → α i, ∏ i, F i (x i)) = ∏ i, 𝔼 u : α i, F i u := by
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_pi, Nat.cast_prod,
    Finset.prod_div_distrib, Fintype.prod_sum]

private def funSwapEquiv (α β γ : Type*) : (α → β → γ) ≃ (β → α → γ) :=
  ⟨fun f b a ↦ f a b, fun g a b ↦ g b a, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Pointwise product factorization of `AddCommGroup.iterMulDeriv` across coordinates of `ι → G`. -/
theorem iterMulDeriv_pi_prod {ι G : Type*} [Fintype ι] [AddCommGroup G] (k : ℕ)
    (h : Fin k → ι → G) (g : ι → G → ℂ) (x : ι → G) :
    AddCommGroup.iterMulDeriv h (fun y ↦ ∏ i, g i (y i)) x =
      ∏ i, AddCommGroup.iterMulDeriv (fun j ↦ h j i) (g i) (x i) := by
  induction k generalizing x with
  | zero =>
    simp only [AddCommGroup.iterMulDeriv_zero]
  | succ k ih =>
    rw [AddCommGroup.iterMulDeriv_succ, AddCommGroup.mulDeriv_apply,
      ih (Fin.init h) (x + h (Fin.last k)), ih (Fin.init h) x, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [AddCommGroup.iterMulDeriv_succ, AddCommGroup.mulDeriv_apply, Pi.add_apply]
    rfl

variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G]

/-- Product factorization of the mean slice modulus of `AddCommGroup.iterMulDeriv` on `ι → G`. -/
theorem expect_norm_expect_iterMulDeriv_pi_prod (k : ℕ) (g : ι → G → ℂ) :
    (𝔼 h : Fin k → ι → G, ‖𝔼 x : ι → G,
      AddCommGroup.iterMulDeriv h (fun y ↦ ∏ i, g i (y i)) x‖) =
      ∏ i, 𝔼 t : Fin k → G, ‖𝔼 u : G, AddCommGroup.iterMulDeriv t (g i) u‖ := by
  refine (Fintype.expect_equiv (funSwapEquiv (Fin k) ι G) _
    (fun t : ι → Fin k → G ↦
      ‖𝔼 x : ι → G, AddCommGroup.iterMulDeriv (fun j i ↦ t i j) (fun y ↦ ∏ i, g i (y i)) x‖)
    (fun _ ↦ rfl)).trans ?_
  have hinner (t : ι → Fin k → G) :
      ‖𝔼 x : ι → G, AddCommGroup.iterMulDeriv (fun j i ↦ t i j) (fun y ↦ ∏ i, g i (y i)) x‖ =
        ∏ i, ‖𝔼 u : G, AddCommGroup.iterMulDeriv (t i) (g i) u‖ := by
    simp_rw [iterMulDeriv_pi_prod, expect_pi_prod, norm_prod]
  simp_rw [hinner]
  exact expect_pi_prod (fun i (t : Fin k → G) ↦ ‖𝔼 u : G, AddCommGroup.iterMulDeriv t (g i) u‖)

/-- Product factorization of `AddCommGroup.gowersBoxDiag` across coordinates of `ι → G`. -/
theorem gowersBoxDiag_pi_prod (k : ℕ) (g : ι → G → ℂ) :
    AddCommGroup.gowersBoxDiag k (fun y : ι → G ↦ ∏ i, g i (y i)) =
      ∏ i, AddCommGroup.gowersBoxDiag k (g i) := by
  simp only [AddCommGroup.gowersBoxDiag_def, AddCommGroup.gowersBoxInner_def]
  have hshift_apply (ω : Fin k → Bool) (h : Fin k → ι → G) (i : ι) :
      AddCommGroup.cubeShift ω h i = AddCommGroup.cubeShift ω (fun j ↦ h j i) := by
    simp only [AddCommGroup.cubeShift_def, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> rfl
  have hinner (x : ι → G) :
      (𝔼 h : Fin k → ι → G, ∏ ω : Fin k → Bool,
        AddCommGroup.parityConj (AddCommGroup.cubeWeight ω)
          (∏ i, g i ((x + AddCommGroup.cubeShift ω h) i))) =
        ∏ i, 𝔼 t : Fin k → G, ∏ ω : Fin k → Bool,
          AddCommGroup.parityConj (AddCommGroup.cubeWeight ω)
            (g i (x i + AddCommGroup.cubeShift ω t)) := by
    refine (Fintype.expect_equiv (funSwapEquiv (Fin k) ι G) _
      (fun t : ι → Fin k → G ↦ ∏ ω : Fin k → Bool,
        AddCommGroup.parityConj (AddCommGroup.cubeWeight ω)
          (∏ i, g i ((x + AddCommGroup.cubeShift ω (fun j i ↦ t i j)) i)))
      (fun _ ↦ rfl)).trans ?_
    have hprod (t : ι → Fin k → G) :
        (∏ ω : Fin k → Bool, AddCommGroup.parityConj (AddCommGroup.cubeWeight ω)
          (∏ i, g i ((x + AddCommGroup.cubeShift ω (fun j i ↦ t i j)) i))) =
          ∏ i, ∏ ω : Fin k → Bool, AddCommGroup.parityConj (AddCommGroup.cubeWeight ω)
            (g i (x i + AddCommGroup.cubeShift ω (t i))) := by
      simp_rw [parityConj_prod, Pi.add_apply, hshift_apply]
      exact Finset.prod_comm
    simp_rw [hprod]
    exact expect_pi_prod (fun i (t : Fin k → G) ↦
      ∏ ω : Fin k → Bool, AddCommGroup.parityConj (AddCommGroup.cubeWeight ω)
        (g i (x i + AddCommGroup.cubeShift ω t)))
  simp_rw [hinner]
  exact expect_pi_prod (fun i (u : G) ↦ 𝔼 t : Fin k → G, ∏ ω : Fin k → Bool,
    AddCommGroup.parityConj (AddCommGroup.cubeWeight ω) (g i (u + AddCommGroup.cubeShift ω t)))

/-- Product factorization of the Gowers $U^k$ norm across coordinates of `ι → G` for `1 ≤ k`. -/
theorem gowersNorm_pi_prod {k : ℕ} (hk : 1 ≤ k) (g : ι → G → ℂ) :
    AddCommGroup.gowersNorm k (fun y : ι → G ↦ ∏ i, g i (y i)) =
      ∏ i, AddCommGroup.gowersNorm k (g i) := by
  have hre : (AddCommGroup.gowersBoxDiag k (fun y : ι → G ↦ ∏ i, g i (y i))).re =
      ∏ i, (AddCommGroup.gowersBoxDiag k (g i)).re := by
    have hC : AddCommGroup.gowersBoxDiag k (fun y : ι → G ↦ ∏ i, g i (y i)) =
        ((∏ i, (AddCommGroup.gowersBoxDiag k (g i)).re : ℝ) : ℂ) := by
      rw [gowersBoxDiag_pi_prod, Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun i _ ↦ (AddCommGroup.ofReal_gowersBoxDiag_re hk (g i)).symm
    rw [hC, Complex.ofReal_re]
  rw [AddCommGroup.gowersNorm_def, hre,
    ← Real.finsetProd_rpow _ _ (fun i _ ↦ AddCommGroup.gowersBoxDiag_re_nonneg hk (g i))]
  rfl

end ProductFactorization

/-! ### Concrete Non-Degenerate Examples -/

section ConcreteExamples

example :
    let P : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 0 * MvPolynomial.X 1
    let h₁ : Fin 2 → ZMod 2 := ![1, 0]
    let h₂ : Fin 2 → Fin 2 → ZMod 2 := ![h₁, h₁]
    P.totalDegree = 2 ∧
      (mvPolyDirDeriv h₁ P).totalDegree = 1 ∧
      iterMvPolyDirDeriv h₂ P = 0 := by
  intro P h₁ h₂
  have hP_mon : P =
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1 : ZMod 2) := by
    simp only [P, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  have hP_deg : P.totalDegree = 2 := by
    rw [hP_mon, MvPolynomial.totalDegree_monomial _ (one_ne_zero : (1 : ZMod 2) ≠ 0),
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
  have hD1 : mvPolyDirDeriv h₁ P = MvPolynomial.X 1 := by
    rw [mvPolyDirDeriv_def, map_mul, MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_X_right]
    simp only [P, h₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_one, map_zero, add_zero]
    ring
  have hD1_deg : (mvPolyDirDeriv h₁ P).totalDegree = 1 := by
    rw [hD1, MvPolynomial.totalDegree_X]
  have hD2 : iterMvPolyDirDeriv h₂ P = 0 := by
    rw [iterMvPolyDirDeriv_succ, iterMvPolyDirDeriv_succ, iterMvPolyDirDeriv_zero]
    have hlast : h₂ (Fin.last 1) = h₁ := rfl
    have hinit : Fin.init h₂ (Fin.last 0) = h₁ := rfl
    rw [hlast, hinit, hD1, mvPolyDirDeriv_X]
    simp only [h₁, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_zero]
  exact ⟨hP_deg, hD1_deg, hD2⟩

example :
    let P : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 0 * MvPolynomial.X 1
    let ψ : AddChar (ZMod 2) ℂ := ZMod.stdAddChar
    let f : (Fin 2 → ZMod 2) → ℂ := fun x ↦ starRingEnd ℂ (ψ (MvPolynomial.eval x P))
    ‖𝔼 x : Fin 2 → ZMod 2, f x * ψ (MvPolynomial.eval x P)‖ = 1 ∧
      (1 : ℝ) ≤ AddCommGroup.gowersNorm 3 f := by
  intro P ψ f
  have hP_deg : P.totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
  have hcorr : ‖𝔼 x : Fin 2 → ZMod 2, f x * ψ (MvPolynomial.eval x P)‖ = 1 := by
    have hpt (x : Fin 2 → ZMod 2) : f x * ψ (MvPolynomial.eval x P) = 1 := by
      dsimp only [f]
      rw [Complex.conj_mul', norm_addChar_eq_one, Complex.ofReal_one, one_pow]
    simp_rw [hpt]
    rw [Finset.expect_const Finset.univ_nonempty, norm_one]
  refine ⟨hcorr, ?_⟩
  rw [← hcorr]
  exact norm_expect_mul_addChar_eval_le_gowersNorm f ψ hP_deg

end ConcreteExamples

end PaperLib.BooleanFunction
