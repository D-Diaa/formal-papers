module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Separable

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion

/-!
# Univariate Separable Products and Bivariate Curve Polynomials

This module provides elementary algebraic tools over a field $K$ for constructing explicit
smooth irreducible bivariate curve polynomials of the form
$A(X_0) X_1^n + B(X_0) \in K[X_0, X_1]$ from disjoint finite sets of positive-integer roots:

1. `PaperLib.AlgebraicGeometry.hirzebruchProdLinear`: monic product
   $\prod_{i \in s} (T - (i + 1)) \in K[T]$, together with its degree, root characterization,
   separability and coprimality in characteristic zero, and the same properties for its reciprocal
   polynomial.
2. `PaperLib.AlgebraicGeometry.hirzebruchBivCurvePoly`: the bivariate polynomial
   $A(X_0) X_1^n + B(X_0)$, together with its Jacobian-ideal triviality over an algebraically
   closed field of characteristic zero (via Hilbert's Nullstellensatz) and its irreducibility (via
   Eisenstein's criterion).

## Main definitions

- `PaperLib.AlgebraicGeometry.hirzebruchProdLinear`: monic linear product over `s : Finset ℕ`.
- `PaperLib.AlgebraicGeometry.hirzebruchBivCurvePoly`: bivariate polynomial
  `A(X_0) * X_1 ^ n + B(X_0)`.

## Main results

- `PaperLib.AlgebraicGeometry.hirzebruchProdLinear_separable`,
  `PaperLib.AlgebraicGeometry.hirzebruchProdLinear_isCoprime`,
  `PaperLib.AlgebraicGeometry.hirzebruchProdLinear_reverse_separable`,
  `PaperLib.AlgebraicGeometry.hirzebruchProdLinear_reverse_isCoprime`.
- `PaperLib.AlgebraicGeometry.span_insert_range_pderiv_hirzebruchBivCurvePoly_eq_top`,
  `PaperLib.AlgebraicGeometry.irreducible_hirzebruchBivCurvePoly`,
  `PaperLib.AlgebraicGeometry.irreducible_hirzebruchBivCurvePoly_swap`.

## References

- R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Math. 52, Springer, 1977, Ch. V, §2.
-/

public section

universe u

namespace PaperLib.AlgebraicGeometry

section UnivariateAndBivariateAlgebra

/-- Monic univariate polynomial $\prod_{i \in s} (T - (i + 1)) \in K[T]$ attached to a finite
set `s : Finset ℕ`. -/
noncomputable def hirzebruchProdLinear (K : Type u) [Field K] (s : Finset ℕ) : Polynomial K :=
  ∏ i ∈ s, (Polynomial.X - Polynomial.C ((i + 1 : ℕ) : K))

/-- `hirzebruchProdLinear K s` is monic. -/
theorem hirzebruchProdLinear_monic (K : Type u) [Field K] (s : Finset ℕ) :
    (hirzebruchProdLinear K s).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _

/-- `hirzebruchProdLinear K s` is nonzero. -/
theorem hirzebruchProdLinear_ne_zero (K : Type u) [Field K] (s : Finset ℕ) :
    hirzebruchProdLinear K s ≠ 0 :=
  (hirzebruchProdLinear_monic K s).ne_zero

/-- The degree of `hirzebruchProdLinear K s` equals `s.card`. -/
theorem hirzebruchProdLinear_natDegree (K : Type u) [Field K] (s : Finset ℕ) :
    (hirzebruchProdLinear K s).natDegree = s.card := by
  unfold hirzebruchProdLinear
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)]
  exact (Finset.sum_congr rfl fun _ _ ↦ Polynomial.natDegree_X_sub_C _).trans (by simp)

/-- Evaluation formula for `hirzebruchProdLinear K s`. -/
theorem hirzebruchProdLinear_eval (K : Type u) [Field K] (s : Finset ℕ) (x : K) :
    (hirzebruchProdLinear K s).eval x = ∏ i ∈ s, (x - ((i + 1 : ℕ) : K)) := by
  unfold hirzebruchProdLinear
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun _ _ ↦ ?_
  simp

/-- Root characterization for `hirzebruchProdLinear K s`. -/
theorem hirzebruchProdLinear_eval_eq_zero_iff (K : Type u) [Field K] (s : Finset ℕ) (x : K) :
    (hirzebruchProdLinear K s).eval x = 0 ↔ ∃ i ∈ s, x = ((i + 1 : ℕ) : K) := by
  rw [hirzebruchProdLinear_eval, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

/-- In characteristic zero, `hirzebruchProdLinear K s` is separable. -/
theorem hirzebruchProdLinear_separable (K : Type u) [Field K] [CharZero K] (s : Finset ℕ) :
    (hirzebruchProdLinear K s).Separable := by
  unfold hirzebruchProdLinear
  rw [← Finset.prod_attach]
  refine Polynomial.separable_prod ?_ (fun _ ↦ Polynomial.separable_X_sub_C)
  intro i j hij
  refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub (Ne.isUnit (sub_ne_zero.mpr ?_))
  intro hEq
  apply hij
  apply Subtype.ext
  have hnat : i.1 + 1 = j.1 + 1 := Nat.cast_injective hEq
  omega

/-- Disjoint finite sets yield coprime `hirzebruchProdLinear` polynomials in characteristic zero. -/
theorem hirzebruchProdLinear_isCoprime (K : Type u) [Field K] [CharZero K] {s t : Finset ℕ}
    (hdisj : Disjoint s t) :
    IsCoprime (hirzebruchProdLinear K s) (hirzebruchProdLinear K t) := by
  unfold hirzebruchProdLinear
  refine IsCoprime.prod_left fun i hi ↦ IsCoprime.prod_right fun j hj ↦ ?_
  refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub (Ne.isUnit (sub_ne_zero.mpr ?_))
  intro hEq
  have hnat : i + 1 = j + 1 := Nat.cast_injective hEq
  have hij : i = j := by omega
  subst hij
  exact Finset.disjoint_left.mp hdisj hi hj

private lemma reverse_X_sub_C {K : Type u} [Field K] (c : K) :
    (Polynomial.X - Polynomial.C c).reverse = 1 - Polynomial.C c * Polynomial.X := by
  ext n
  rw [Polynomial.coeff_reverse, Polynomial.natDegree_X_sub_C]
  rcases n with _ | _ | n
  · rw [Polynomial.revAt_zero]
    simp
  · rw [Polynomial.revAt_le (le_refl 1), Nat.sub_self]
    simp [Polynomial.coeff_one]
  · rw [Polynomial.revAt_eq_self_of_lt (by omega)]
    simp [Polynomial.coeff_X, Polynomial.coeff_one]

private lemma one_sub_C_mul_X_eq {K : Type u} [Field K] {c : K} (hc : c ≠ 0) :
    1 - Polynomial.C c * Polynomial.X =
      Polynomial.C (-c) * (Polynomial.X - Polynomial.C c⁻¹) := by
  rw [mul_sub, ← Polynomial.C_mul, neg_mul, mul_inv_cancel₀ hc, map_neg, map_neg, map_one]
  ring

private lemma hirzebruchProdLinear_reverse_eq (K : Type u) [Field K] [CharZero K]
    (s : Finset ℕ) :
    (hirzebruchProdLinear K s).reverse =
      Polynomial.C (∏ i ∈ s, -((i + 1 : ℕ) : K)) *
        ∏ i ∈ s, (Polynomial.X - Polynomial.C (((i + 1 : ℕ) : K)⁻¹)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [hirzebruchProdLinear, Finset.prod_empty, map_one, mul_one]
    simpa only [map_one] using Polynomial.reverse_C (1 : K)
  | insert a s ha ih =>
    have hprod : hirzebruchProdLinear K (insert a s) =
        (Polynomial.X - Polynomial.C ((a + 1 : ℕ) : K)) * hirzebruchProdLinear K s := by
      simp [hirzebruchProdLinear, ha]
    have hlead :
        (Polynomial.X - Polynomial.C ((a + 1 : ℕ) : K)).leadingCoeff *
          (hirzebruchProdLinear K s).leadingCoeff ≠ 0 := by
      rw [(Polynomial.monic_X_sub_C _).leadingCoeff,
        (hirzebruchProdLinear_monic K s).leadingCoeff, mul_one]
      exact one_ne_zero
    have ha0 : ((a + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero a)
    rw [hprod, Polynomial.reverse_mul hlead, reverse_X_sub_C, one_sub_C_mul_X_eq ha0, ih,
      Finset.prod_insert ha, Finset.prod_insert ha, map_mul]
    ring

/-- The reciprocal polynomial `(hirzebruchProdLinear K s).reverse` is nonzero. -/
theorem hirzebruchProdLinear_reverse_ne_zero (K : Type u) [Field K] (s : Finset ℕ) :
    (hirzebruchProdLinear K s).reverse ≠ 0 :=
  mt Polynomial.reverse_eq_zero.mp (hirzebruchProdLinear_ne_zero K s)

private lemma isCoprime_of_isUnit_left {R : Type*} [CommRing R] {a b : R} (ha : IsUnit a) :
    IsCoprime a b := by
  obtain ⟨u, rfl⟩ := ha
  exact ⟨(u⁻¹ : Rˣ), 0, by simp⟩

private lemma isCoprime_mul_unit_left {R : Type*} [CommRing R] {u a b : R}
    (hu : IsUnit u) (h : IsCoprime a b) : IsCoprime (u * a) b := by
  obtain ⟨u', rfl⟩ := hu
  obtain ⟨s, t, hst⟩ := h
  exact ⟨s * (u'⁻¹ : Rˣ), t, by
    calc s * (u'⁻¹ : Rˣ) * ((u' : R) * a) + t * b
        = s * (((u'⁻¹ : Rˣ) * (u' : R)) * a) + t * b := by ring
      _ = s * a + t * b := by simp
      _ = 1 := hst⟩

/-- In characteristic zero, `(hirzebruchProdLinear K s).reverse` is separable. -/
theorem hirzebruchProdLinear_reverse_separable (K : Type u) [Field K] [CharZero K]
    (s : Finset ℕ) :
    (hirzebruchProdLinear K s).reverse.Separable := by
  rw [hirzebruchProdLinear_reverse_eq]
  have hc : (∏ i ∈ s, -((i + 1 : ℕ) : K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦
      neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i))
  have hC : (Polynomial.C (∏ i ∈ s, -((i + 1 : ℕ) : K))).Separable :=
    (Polynomial.separable_C _).mpr hc.isUnit
  have hP : (∏ i ∈ s, (Polynomial.X - Polynomial.C (((i + 1 : ℕ) : K)⁻¹))).Separable := by
    rw [← Finset.prod_attach]
    refine Polynomial.separable_prod ?_ (fun _ ↦ Polynomial.separable_X_sub_C)
    intro i j hij
    refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub (Ne.isUnit (sub_ne_zero.mpr ?_))
    intro hEq
    apply hij
    apply Subtype.ext
    have hnat : i.1 + 1 = j.1 + 1 := Nat.cast_injective (inv_injective hEq)
    omega
  exact hC.mul hP (isCoprime_of_isUnit_left (Polynomial.isUnit_C.mpr hc.isUnit))

/-- Disjoint finite sets yield coprime reciprocal polynomials `(hirzebruchProdLinear K s).reverse`.
-/
theorem hirzebruchProdLinear_reverse_isCoprime (K : Type u) [Field K] [CharZero K]
    {s t : Finset ℕ} (hdisj : Disjoint s t) :
    IsCoprime (hirzebruchProdLinear K s).reverse (hirzebruchProdLinear K t).reverse := by
  rw [hirzebruchProdLinear_reverse_eq, hirzebruchProdLinear_reverse_eq]
  have hcs : IsUnit (Polynomial.C (∏ i ∈ s, -((i + 1 : ℕ) : K))) :=
    Polynomial.isUnit_C.mpr (Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i))))
  have hct : IsUnit (Polynomial.C (∏ i ∈ t, -((i + 1 : ℕ) : K))) :=
    Polynomial.isUnit_C.mpr (Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i))))
  refine isCoprime_mul_unit_left hcs (isCoprime_mul_unit_left hct ?_).symm
  refine (IsCoprime.prod_left fun i hi ↦ IsCoprime.prod_right fun j hj ↦ ?_).symm
  refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub (Ne.isUnit (sub_ne_zero.mpr ?_))
  intro hEq
  have hnat : i + 1 = j + 1 := Nat.cast_injective (inv_injective hEq)
  have hij : i = j := by omega
  subst hij
  exact Finset.disjoint_left.mp hdisj hi hj

/-- Every `i ∈ s` gives a root `((i + 1 : ℕ) : K)⁻¹` of `(hirzebruchProdLinear K s).reverse`. -/
theorem hirzebruchProdLinear_reverse_eval_inv_eq_zero (K : Type u) [Field K] [CharZero K]
    {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) :
    (hirzebruchProdLinear K s).reverse.eval (((i + 1 : ℕ) : K)⁻¹) = 0 := by
  rw [hirzebruchProdLinear_reverse_eq, Polynomial.eval_mul, Polynomial.eval_prod]
  have h0 : ∏ j ∈ s, (Polynomial.X - Polynomial.C (((j + 1 : ℕ) : K)⁻¹)).eval
      (((i + 1 : ℕ) : K)⁻¹) = 0 :=
    Finset.prod_eq_zero hi (by simp)
  rw [h0, mul_zero]

/-- Bivariate curve polynomial `A(X_0) * X_1 ^ n + B(X_0)` in `MvPolynomial (Fin 2) K`. -/
noncomputable def hirzebruchBivCurvePoly {K : Type u} [CommRing K]
    (A B : Polynomial K) (n : ℕ) : MvPolynomial (Fin 2) K :=
  Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) A *
    MvPolynomial.X 1 ^ n +
    Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) B

private lemma eval_aeval_X0 {K : Type u} [CommRing K] (A : Polynomial K) (pt : Fin 2 → K) :
    MvPolynomial.eval pt
        (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) A) =
      A.eval (pt 0) := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]

/-- `K`-algebra homomorphism evaluation of `hirzebruchBivCurvePoly`. -/
theorem map_hirzebruchBivCurvePoly {K : Type u} [CommRing K] {R : Type*} [CommRing R]
    [Algebra K R] (f : MvPolynomial (Fin 2) K →ₐ[K] R) (A B : Polynomial K) (n : ℕ) :
    f (hirzebruchBivCurvePoly A B n) =
      Polynomial.aeval (f (MvPolynomial.X 0)) A * (f (MvPolynomial.X 1)) ^ n +
        Polynomial.aeval (f (MvPolynomial.X 0)) B := by
  rw [hirzebruchBivCurvePoly, map_add, map_mul, map_pow,
    Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply]

/-- Pointwise evaluation of `hirzebruchBivCurvePoly`. -/
theorem eval_hirzebruchBivCurvePoly {K : Type u} [CommRing K] (A B : Polynomial K) (n : ℕ)
    (pt : Fin 2 → K) :
    MvPolynomial.eval pt (hirzebruchBivCurvePoly A B n) =
      A.eval (pt 0) * (pt 1) ^ n + B.eval (pt 0) := by
  rw [hirzebruchBivCurvePoly, map_add, map_mul, map_pow, eval_aeval_X0, eval_aeval_X0,
    MvPolynomial.eval_X]

private lemma pderiv_zero_aeval_X0 {K : Type u} [CommRing K] (A : Polynomial K) :
    MvPolynomial.pderiv (0 : Fin 2)
        (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) A) =
      Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) A.derivative := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c =>
    cases n with
    | zero => simp
    | succ m =>
      simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial,
        MvPolynomial.algebraMap_eq, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul,
        zero_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one,
        Nat.add_sub_cancel, map_mul, map_natCast]
      ring

private lemma pderiv_one_aeval_X0 {K : Type u} [CommRing K] (A : Polynomial K) :
    MvPolynomial.pderiv (1 : Fin 2)
        (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) A) = 0 := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c =>
    simp [Polynomial.aeval_monomial, MvPolynomial.pderiv_X]

/-- Over an algebraically closed field of characteristic zero, the Jacobian ideal of
`hirzebruchBivCurvePoly A B n` is the unit ideal whenever `1 ≤ n`, `IsCoprime A B`, and `B` is
separable. -/
theorem span_insert_range_pderiv_hirzebruchBivCurvePoly_eq_top {K : Type u} [Field K]
    [IsAlgClosed K] [CharZero K] {A B : Polynomial K} {n : ℕ}
    (hn : 1 ≤ n) (hcop : IsCoprime A B) (hB : B.Separable) :
    Ideal.span (insert (hirzebruchBivCurvePoly A B n)
      (Set.range fun j : Fin 2 ↦ MvPolynomial.pderiv j (hirzebruchBivCurvePoly A B n))) = ⊤ := by
  set I : Ideal (MvPolynomial (Fin 2) K) :=
    Ideal.span (insert (hirzebruchBivCurvePoly A B n)
      (Set.range fun j : Fin 2 ↦ MvPolynomial.pderiv j (hirzebruchBivCurvePoly A B n)))
  have hzero : MvPolynomial.zeroLocus K I = ∅ := by
    ext pt
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hpt
    have hf : MvPolynomial.eval pt (hirzebruchBivCurvePoly A B n) = 0 := by
      have h := hpt (hirzebruchBivCurvePoly A B n) (Ideal.subset_span (Set.mem_insert _ _))
      simpa [MvPolynomial.aeval_def] using h
    have hp0 :
        MvPolynomial.eval pt (MvPolynomial.pderiv 0 (hirzebruchBivCurvePoly A B n)) = 0 := by
      have h := hpt _ (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨0, rfl⟩))
      simpa [MvPolynomial.aeval_def] using h
    have hp1 :
        MvPolynomial.eval pt (MvPolynomial.pderiv 1 (hirzebruchBivCurvePoly A B n)) = 0 := by
      have h := hpt _ (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨1, rfl⟩))
      simpa [MvPolynomial.aeval_def] using h
    rw [eval_hirzebruchBivCurvePoly] at hf
    have hp0_val : MvPolynomial.pderiv (0 : Fin 2) (hirzebruchBivCurvePoly A B n) =
        Polynomial.aeval (MvPolynomial.X 0) A.derivative * MvPolynomial.X 1 ^ n +
          Polynomial.aeval (MvPolynomial.X 0) B.derivative := by
      have hne10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [hirzebruchBivCurvePoly, map_add, MvPolynomial.pderiv_mul, pderiv_zero_aeval_X0,
        MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hne10, mul_zero,
        add_zero]
    have hp1_val : MvPolynomial.pderiv (1 : Fin 2) (hirzebruchBivCurvePoly A B n) =
        Polynomial.aeval (MvPolynomial.X 0) A *
          ((n : MvPolynomial (Fin 2) K) * MvPolynomial.X 1 ^ (n - 1)) := by
      simp only [hirzebruchBivCurvePoly, map_add, MvPolynomial.pderiv_mul, pderiv_one_aeval_X0,
        zero_mul, add_zero, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one]
      ring
    rw [hp0_val, map_add, map_mul, map_pow, eval_aeval_X0, eval_aeval_X0,
      MvPolynomial.eval_X] at hp0
    rw [hp1_val, map_mul, map_mul, map_natCast, map_pow, eval_aeval_X0,
      MvPolynomial.eval_X] at hp1
    by_cases hA : A.eval (pt 0) = 0
    · rw [hA, zero_mul, zero_add] at hf
      obtain ⟨u, v, huv⟩ := hcop
      have h1 := congrArg (Polynomial.eval (pt 0)) huv
      simp [hA, hf] at h1
    · have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hv : (pt 1) ^ (n - 1) = 0 := by
        rcases mul_eq_zero.mp hp1 with h1 | h2
        · exact absurd h1 hA
        · rcases mul_eq_zero.mp h2 with h3 | h4
          · exact absurd h3 hn0
          · exact h4
      rcases eq_or_lt_of_le hn with rfl | hn2
      · simp at hv
      · have hpt1 : pt 1 = 0 := eq_zero_of_pow_eq_zero hv
        have hpow : (pt 1) ^ n = 0 := by rw [hpt1]; exact zero_pow (by omega)
        rw [hpow, mul_zero, zero_add] at hf hp0
        have hB' : B.derivative.eval (pt 0) ≠ 0 := by
          simpa [Polynomial.aeval_def] using hB.aeval_derivative_ne_zero (x := pt 0) (by
            simpa [Polynomial.aeval_def] using hf)
        exact hB' hp0
  have hrad : I.radical = ⊤ := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K) I, hzero]
    rw [Ideal.eq_top_iff_one]
    intro x hx
    exact False.elim hx
  exact Ideal.radical_eq_top.mp hrad

private lemma reverse_reverse_of_coeff_zero_ne_zero {R : Type*} [Semiring R]
    {g : Polynomial R} (h0 : g.coeff 0 ≠ 0) :
    g.reverse.reverse = g := by
  have htr : g.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr h0)
  have hdeg : g.reverse.natDegree = g.natDegree := by
    rw [Polynomial.reverse_natDegree, htr, Nat.sub_zero]
  refine AddMonoidAlgebra.ext_iff.mpr (Finsupp.ext fun m ↦ ?_)
  change g.reverse.reverse.coeff m = g.coeff m
  rw [Polynomial.coeff_reverse, hdeg, Polynomial.coeff_reverse, Polynomial.revAt_invol]

private lemma irreducible_reverse_of_coeff_zero_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {g : Polynomial R} (hg : Irreducible g) (h0 : g.coeff 0 ≠ 0) :
    Irreducible g.reverse := by
  have hrev_rev : g.reverse.reverse = g := reverse_reverse_of_coeff_zero_ne_zero h0
  refine ⟨?_, ?_⟩
  · intro hu
    obtain ⟨c, hc, hcu⟩ := Polynomial.isUnit_iff.mp hu
    have hg_eq : g = Polynomial.C c := by rw [← hrev_rev, ← hcu, Polynomial.reverse_C]
    exact hg.not_isUnit (hg_eq ▸ Polynomial.isUnit_C.mpr hc)
  · intro u v huv
    have hg0 : g ≠ 0 := hg.ne_zero
    have hrev0 : g.reverse ≠ 0 := mt Polynomial.reverse_eq_zero.mp hg0
    have hu0 : u ≠ 0 := fun h ↦ hrev0 (by rw [huv, h, zero_mul])
    have hv0 : v ≠ 0 := fun h ↦ hrev0 (by rw [huv, h, mul_zero])
    have hlead : u.leadingCoeff * v.leadingCoeff ≠ 0 :=
      mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hu0)
        (Polynomial.leadingCoeff_ne_zero.mpr hv0)
    have hc0 : u.coeff 0 * v.coeff 0 ≠ 0 := by
      have hmul0 : (u * v).coeff 0 = u.coeff 0 * v.coeff 0 := Polynomial.mul_coeff_zero u v
      rw [← hmul0, ← huv, Polynomial.coeff_zero_reverse]
      exact Polynomial.leadingCoeff_ne_zero.mpr hg0
    have hu_c0 : u.coeff 0 ≠ 0 := left_ne_zero_of_mul hc0
    have hv_c0 : v.coeff 0 ≠ 0 := right_ne_zero_of_mul hc0
    have hfact : g = u.reverse * v.reverse := by
      rw [← hrev_rev, huv, Polynomial.reverse_mul hlead]
    rcases hg.isUnit_or_isUnit hfact with hur | hvr
    · left
      obtain ⟨c, hc, hcu⟩ := Polynomial.isUnit_iff.mp hur
      have hu_eq : u = Polynomial.C c := by
        rw [← reverse_reverse_of_coeff_zero_ne_zero hu_c0, ← hcu, Polynomial.reverse_C]
      exact hu_eq ▸ Polynomial.isUnit_C.mpr hc
    · right
      obtain ⟨c, hc, hcv⟩ := Polynomial.isUnit_iff.mp hvr
      have hv_eq : v = Polynomial.C c := by
        rw [← reverse_reverse_of_coeff_zero_ne_zero hv_c0, ← hcv, Polynomial.reverse_C]
      exact hv_eq ▸ Polynomial.isUnit_C.mpr hc

private lemma irreducible_C_mul_X_pow_add_C {K : Type u} [Field K]
    {A B : Polynomial K} {n : ℕ} (hn : 1 ≤ n) (hA : A ≠ 0) (hcop : IsCoprime A B)
    (hB : B.Separable) {r : K} (hr : B.eval r = 0) :
    Irreducible (Polynomial.C A * Polynomial.X ^ n + Polynomial.C B) := by
  set g : Polynomial (Polynomial K) := Polynomial.C A * Polynomial.X ^ n + Polynomial.C B
  set p : Polynomial K := Polynomial.X - Polynomial.C r
  set P : Ideal (Polynomial K) := Ideal.span {p}
  have hp_prime : Prime p := Polynomial.prime_X_sub_C r
  have hP_prime : P.IsPrime := (Ideal.span_singleton_prime hp_prime.ne_zero).mpr hp_prime
  have hdeg_term : (Polynomial.C A * Polynomial.X ^ n).degree = (n : WithBot ℕ) :=
    Polynomial.degree_C_mul_X_pow n hA
  have hdeg_B_lt : (Polynomial.C B).degree < (Polynomial.C A * Polynomial.X ^ n).degree := by
    rw [hdeg_term]
    exact lt_of_le_of_lt Polynomial.degree_C_le (Nat.cast_pos.mpr hn)
  have hdeg_g : g.degree = (n : WithBot ℕ) := by
    dsimp only [g]
    rw [Polynomial.degree_add_eq_left_of_degree_lt hdeg_B_lt, hdeg_term]
  have hnatDeg_g : g.natDegree = n := Polynomial.natDegree_eq_of_degree_eq_some hdeg_g
  have hcoeff_g (m : ℕ) : g.coeff m = (if m = n then A else 0) + (if m = 0 then B else 0) := by
    simp [g, Polynomial.coeff_C, eq_comm]
  have hlead_g : g.leadingCoeff = A := by
    rw [Polynomial.leadingCoeff, hnatDeg_g, hcoeff_g n]
    simp [show n ≠ 0 by omega]
  have hc0_g : g.coeff 0 = B := by
    rw [hcoeff_g 0]
    simp [show (0 : ℕ) ≠ n by omega]
  have hfl : g.leadingCoeff ∉ P := by
    rw [hlead_g, Ideal.mem_span_singleton]
    intro hdvd
    have hAr : A.eval r = 0 := Polynomial.dvd_iff_isRoot.mp hdvd
    obtain ⟨u, v, huv⟩ := hcop
    have h1 := congrArg (Polynomial.eval r) huv
    simp [hAr, hr] at h1
  have hfP : ∀ m : ℕ, (m : WithBot ℕ) < g.degree → g.coeff m ∈ P := by
    intro m hm
    rw [hdeg_g] at hm
    have hmn : m < n := Nat.cast_lt.mp hm
    rw [hcoeff_g m, ite_eq_right_iff.mpr (by omega), zero_add]
    by_cases hm0 : m = 0
    · simp only [hm0, ↓reduceIte]
      exact Ideal.mem_span_singleton.mpr (Polynomial.dvd_iff_isRoot.mpr hr)
    · simp only [hm0, ↓reduceIte]
      exact P.zero_mem
  have hfd0 : 0 < g.degree := by
    rw [hdeg_g]
    exact Nat.cast_pos.mpr hn
  have h0 : g.coeff 0 ∉ P ^ 2 := by
    rw [hc0_g, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rintro ⟨q, hq⟩
    have hdB : B.derivative.eval r = 0 := by
      have hd := congrArg (fun f : Polynomial K ↦ f.derivative.eval r) hq
      simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_pow, p, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero,
        zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 2 - 1 ≠ 0), mul_zero] at hd
      exact hd
    have hne : B.derivative.eval r ≠ 0 := by
      simpa [Polynomial.aeval_def] using hB.aeval_derivative_ne_zero (x := r) (by
        simpa [Polynomial.aeval_def] using hr)
    exact hne hdB
  have hu : g.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro d hd
    have hdA : d ∣ A := by
      have h1 := (Polynomial.C_dvd_iff_dvd_coeff d g).mp hd n
      rw [hcoeff_g n] at h1
      simpa [show n ≠ 0 by omega] using h1
    have hdB : d ∣ B := by
      have h1 := (Polynomial.C_dvd_iff_dvd_coeff d g).mp hd 0
      rw [hcoeff_g 0] at h1
      simpa [show (0 : ℕ) ≠ n by omega] using h1
    obtain ⟨u, v, huv⟩ := hcop
    have hd1 : d ∣ 1 := by
      rw [← huv]
      exact dvd_add (dvd_mul_of_dvd_right hdA u) (dvd_mul_of_dvd_right hdB v)
    exact isUnit_of_dvd_one hd1
  exact Polynomial.irreducible_of_eisenstein_criterion hP_prime hfl hfP hfd0 h0 hu

private noncomputable def mvPolyFin2EquivPolyPoly (K : Type u) [CommRing K] :
    MvPolynomial (Fin 2) K ≃ₐ[K] Polynomial (Polynomial K) :=
  let bwdRing : Polynomial (Polynomial K) →+* MvPolynomial (Fin 2) K :=
    Polynomial.eval₂RingHom
      (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K)).toRingHom
      (MvPolynomial.X 1)
  let bwd : Polynomial (Polynomial K) →ₐ[K] MvPolynomial (Fin 2) K :=
    { bwdRing with
      commutes' := fun c ↦ by
        simp [bwdRing, Polynomial.algebraMap_eq, MvPolynomial.algebraMap_eq] }
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![Polynomial.C (Polynomial.X : Polynomial K), Polynomial.X])
    bwd
    (by
      apply AlgHom.toRingHom_injective
      apply Polynomial.ringHom_ext'
      · apply Polynomial.ringHom_ext'
        · ext c
          simp [bwd, bwdRing, Polynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
        · simp [bwd, bwdRing]
      · simp [bwd, bwdRing])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp [bwd, bwdRing]
      · simp [bwd, bwdRing])

private lemma mvPolyFin2EquivPolyPoly_X0 {K : Type u} [CommRing K] :
    mvPolyFin2EquivPolyPoly K (MvPolynomial.X 0) = Polynomial.C Polynomial.X := by
  change MvPolynomial.aeval _ (MvPolynomial.X 0) = _
  rw [MvPolynomial.aeval_X]
  rfl

private lemma mvPolyFin2EquivPolyPoly_X1 {K : Type u} [CommRing K] :
    mvPolyFin2EquivPolyPoly K (MvPolynomial.X 1) = Polynomial.X := by
  change MvPolynomial.aeval _ (MvPolynomial.X 1) = _
  rw [MvPolynomial.aeval_X]
  rfl

private lemma mvPolyFin2EquivPolyPoly_aeval_X0 {K : Type u} [CommRing K] (A : Polynomial K) :
    mvPolyFin2EquivPolyPoly K
        (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) A) =
      Polynomial.C A := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, map_mul, map_pow, mvPolyFin2EquivPolyPoly_X0,
      AlgEquiv.commutes, IsScalarTower.algebraMap_apply K (Polynomial K),
      Polynomial.algebraMap_eq, Polynomial.algebraMap_eq, ← Polynomial.C_pow, ← Polynomial.C_mul,
      Polynomial.C_mul_X_pow_eq_monomial]

private lemma mvPolyFin2EquivPolyPoly_bivCurvePoly {K : Type u} [CommRing K]
    (A B : Polynomial K) (n : ℕ) :
    mvPolyFin2EquivPolyPoly K (hirzebruchBivCurvePoly A B n) =
      Polynomial.C A * Polynomial.X ^ n + Polynomial.C B := by
  rw [hirzebruchBivCurvePoly, map_add, map_mul, map_pow, mvPolyFin2EquivPolyPoly_aeval_X0,
    mvPolyFin2EquivPolyPoly_aeval_X0, mvPolyFin2EquivPolyPoly_X1]

private lemma reverse_C_mul_X_pow_add_C {K : Type u} [Field K]
    {A B : Polynomial K} {n : ℕ} (hn : 1 ≤ n) (hA : A ≠ 0) :
    (Polynomial.C A * Polynomial.X ^ n + Polynomial.C B).reverse =
      Polynomial.C B * Polynomial.X ^ n + Polynomial.C A := by
  set g : Polynomial (Polynomial K) := Polynomial.C A * Polynomial.X ^ n + Polynomial.C B
  have hdeg_term : (Polynomial.C A * Polynomial.X ^ n).degree = (n : WithBot ℕ) :=
    Polynomial.degree_C_mul_X_pow n hA
  have hdeg_B_lt : (Polynomial.C B).degree < (Polynomial.C A * Polynomial.X ^ n).degree := by
    rw [hdeg_term]
    exact lt_of_le_of_lt Polynomial.degree_C_le (Nat.cast_pos.mpr hn)
  have hnatDeg : g.natDegree = n :=
    Polynomial.natDegree_eq_of_degree_eq_some
      (by dsimp only [g]; rw [Polynomial.degree_add_eq_left_of_degree_lt hdeg_B_lt, hdeg_term])
  have hcoeff (m : ℕ) : g.coeff m = (if m = n then A else 0) + (if m = 0 then B else 0) := by
    simp [g, Polynomial.coeff_C, eq_comm]
  refine AddMonoidAlgebra.ext_iff.mpr (Finsupp.ext fun m ↦ ?_)
  change (Polynomial.C A * Polynomial.X ^ n + Polynomial.C B).reverse.coeff m =
    (Polynomial.C B * Polynomial.X ^ n + Polynomial.C A).coeff m
  rw [Polynomial.coeff_reverse, hnatDeg, hcoeff (Polynomial.revAt n m)]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
  by_cases hm0 : m = 0
  · subst hm0
    rw [Polynomial.revAt_zero]
    simp [show n ≠ 0 by omega, show (0 : ℕ) ≠ n by omega]
  · by_cases hmn : m = n
    · subst hmn
      rw [Polynomial.revAt_le (le_refl _), Nat.sub_self]
      simp [hm0, Ne.symm hm0]
    · by_cases hmle : m ≤ n
      · rw [Polynomial.revAt_le hmle]
        have h1 : n - m ≠ n := by omega
        have h2 : n - m ≠ 0 := by omega
        simp [h1, h2, hm0, hmn]
      · rw [Polynomial.revAt_eq_self_of_lt (by omega)]
        simp [hm0, hmn]

/-- Irreducibility of `hirzebruchBivCurvePoly A B n` by Eisenstein's criterion at a simple root of
`B`. -/
theorem irreducible_hirzebruchBivCurvePoly {K : Type u} [Field K]
    {A B : Polynomial K} {n : ℕ} (hn : 1 ≤ n) (hA : A ≠ 0) (hcop : IsCoprime A B)
    (hB : B.Separable) {r : K} (hr : B.eval r = 0) :
    Irreducible (hirzebruchBivCurvePoly A B n) := by
  have hirr := irreducible_C_mul_X_pow_add_C hn hA hcop hB hr
  rw [← mvPolyFin2EquivPolyPoly_bivCurvePoly] at hirr
  exact (MulEquiv.irreducible_iff (mvPolyFin2EquivPolyPoly K).toMulEquiv).mp hirr

/-- Irreducibility of the $X_1$-reversed polynomial `hirzebruchBivCurvePoly B A n`. -/
theorem irreducible_hirzebruchBivCurvePoly_swap {K : Type u} [Field K]
    {A B : Polynomial K} {n : ℕ} (hn : 1 ≤ n) (hA : A ≠ 0) (hB0 : B ≠ 0)
    (hcop : IsCoprime A B) (hB : B.Separable) {r : K} (hr : B.eval r = 0) :
    Irreducible (hirzebruchBivCurvePoly B A n) := by
  have hirr := irreducible_C_mul_X_pow_add_C hn hA hcop hB hr
  have hc0 : (Polynomial.C A * Polynomial.X ^ n + Polynomial.C B).coeff 0 ≠ 0 := by
    simp [Polynomial.coeff_C, show (0 : ℕ) ≠ n by omega, hB0]
  have hrev := irreducible_reverse_of_coeff_zero_ne_zero hirr hc0
  rw [reverse_C_mul_X_pow_add_C hn hA, ← mvPolyFin2EquivPolyPoly_bivCurvePoly] at hrev
  exact (MulEquiv.irreducible_iff (mvPolyFin2EquivPolyPoly K).toMulEquiv).mp hrev

end UnivariateAndBivariateAlgebra

end PaperLib.AlgebraicGeometry
