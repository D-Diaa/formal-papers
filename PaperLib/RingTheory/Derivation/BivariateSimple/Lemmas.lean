module

public import PaperLib.RingTheory.Derivation.Simple
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Derivation

import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Auxiliary Machinery for Bivariate Shukla Derivations

This module provides the foundational definitions and helper lemmas used to prove simplicity of
bivariate Shukla derivations: coefficientwise polynomial derivations, the bivariate polynomial
algebra isomorphism `MvPolynomial.finTwoAlgEquiv`, the bivariate Shukla derivation on both
`MvPolynomial (Fin 2) k` and `Polynomial (Polynomial k)`, variable-swap helpers, divisibility
criteria over `FractionRing k[X]`, and the `(q, -p)`-weight grading on `(k[X])[X]`.

## Main declarations

- `Polynomial.coeffDerivation`: coefficientwise derivation on `R[X]` induced by a $k$-derivation on
  `R`.
- `MvPolynomial.finTwoAlgEquiv`: canonical $k$-algebra isomorphism
  `MvPolynomial (Fin 2) k ≃ₐ[k] Polynomial (Polynomial k)`.
- `MvPolynomial.bivariateShuklaDerivation`, `Polynomial.bivariateShuklaDerivation`: the bivariate
  Shukla derivation `(1 + c * x^p * y^q) ∂_x + x^m ∂_y`.
- `Polynomial.BivariateSimple.swapXY`, `Polynomial.BivariateSimple.weightPart`: variable swap and
  `(q, -p)`-weighted homogeneous component helpers.
-/

@[expose] public section

open scoped Polynomial

/-! ### Coefficientwise derivations and bivariate polynomial equivalences -/

namespace Polynomial

section CoeffDerivation

variable {k R : Type*} [CommSemiring k] [CommSemiring R] [Algebra k R]

private lemma sum_monomial_coeff (d : Derivation k R R) (p : R[X]) (n : ℕ) :
    (∑ i ∈ p.support, monomial i (d (p.coeff i))).coeff n = d (p.coeff n) := by
  classical
  rw [finsetSum_coeff]
  by_cases hn : n ∈ p.support
  · rw [Finset.sum_eq_single n
      (fun i _ hi ↦ by rw [coeff_monomial_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hi)
      (fun h ↦ absurd hn h), coeff_monomial_apply]
    simp
  · rw [Finset.sum_eq_zero fun i hi ↦ by
      rw [coeff_monomial_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hi) hn,
      notMem_support_iff.mp hn, map_zero]

/-- The coefficientwise $k$-derivation on $R[X]$ induced by a $k$-derivation $d : R \to R$,
sending $\sum_i r_i X^i$ to $\sum_i d(r_i) X^i$. -/
noncomputable def coeffDerivation (d : Derivation k R R) : Derivation k R[X] R[X] where
  toFun p := ∑ i ∈ p.support, monomial i (d (p.coeff i))
  map_add' p q := by
    ext n; rw [coeff_add]
    change (∑ i ∈ (p + q).support, monomial i (d ((p + q).coeff i))).coeff n =
      (∑ i ∈ p.support, monomial i (d (p.coeff i))).coeff n +
        (∑ i ∈ q.support, monomial i (d (q.coeff i))).coeff n
    rw [sum_monomial_coeff, sum_monomial_coeff, sum_monomial_coeff, coeff_add, map_add]
  map_smul' a p := by
    ext n; simp only [RingHom.id_apply, AddMonoidAlgebra.coeff_smul_apply]
    change (∑ i ∈ (a • p).support, monomial i (d ((a • p).coeff i))).coeff n =
      a • (∑ i ∈ p.support, monomial i (d (p.coeff i))).coeff n
    rw [sum_monomial_coeff, sum_monomial_coeff, AddMonoidAlgebra.coeff_smul_apply, d.map_smul]
  map_one_eq_zero' := by
    ext n
    change (∑ i ∈ (1 : R[X]).support, monomial i (d ((1 : R[X]).coeff i))).coeff n = 0
    rw [sum_monomial_coeff, coeff_one]
    split_ifs <;> simp [d.map_one_eq_zero]
  leibniz' p q := by
    ext n
    rw [coeff_add, smul_eq_mul, smul_eq_mul, coeff_mul, coeff_mul]
    change (∑ i ∈ (p * q).support, monomial i (d ((p * q).coeff i))).coeff n =
      ∑ x ∈ Finset.antidiagonal n,
        p.coeff x.1 * (∑ i ∈ q.support, monomial i (d (q.coeff i))).coeff x.2 +
      ∑ x ∈ Finset.antidiagonal n,
        q.coeff x.1 * (∑ i ∈ p.support, monomial i (d (p.coeff i))).coeff x.2
    conv_rhs =>
      arg 2
      rw [← Finset.Nat.sum_antidiagonal_swap]
    rw [sum_monomial_coeff, coeff_mul, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    simp only [Prod.fst_swap, Prod.snd_swap, sum_monomial_coeff, d.leibniz, smul_eq_mul]

/-- Definitional unfolding of `Polynomial.coeffDerivation`. -/
theorem coeffDerivation_def (d : Derivation k R R) (p : R[X]) :
    coeffDerivation d p = ∑ i ∈ p.support, monomial i (d (p.coeff i)) := rfl

@[simp, grind =]
theorem coeffDerivation_coeff (d : Derivation k R R) (p : R[X]) (n : ℕ) :
    (coeffDerivation d p).coeff n = d (p.coeff n) := by
  rw [coeffDerivation_def, sum_monomial_coeff]

@[simp]
theorem coeffDerivation_X (d : Derivation k R R) : coeffDerivation d (X : R[X]) = 0 := by
  ext n; rw [coeffDerivation_coeff, coeff_X]; split_ifs <;> simp

@[simp]
theorem coeffDerivation_C (d : Derivation k R R) (r : R) :
    coeffDerivation d (C r) = C (d r) := by
  ext n; rw [coeffDerivation_coeff, coeff_C, coeff_C]; split_ifs <;> simp

theorem coeffDerivation_derivative (d : Derivation k R R) (p : R[X]) :
    coeffDerivation d p.derivative = (coeffDerivation d p).derivative := by
  ext n
  rw [coeffDerivation_coeff, coeff_derivative, coeff_derivative, coeffDerivation_coeff]
  have h1 : p.coeff (n + 1) * ((n : R) + 1) = (n + 1) • p.coeff (n + 1) := by
    rw [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm]
  have h2 : d (p.coeff (n + 1)) * ((n : R) + 1) = (n + 1) • d (p.coeff (n + 1)) := by
    rw [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm]
  rw [h1, map_nsmul, h2]

end CoeffDerivation

end Polynomial

namespace MvPolynomial

/-- Canonical $k$-algebra isomorphism `MvPolynomial (Fin 2) k ≃ₐ[k] Polynomial (Polynomial k)`
sending `X 0 ↦ X` and `X 1 ↦ C X`. -/
noncomputable def finTwoAlgEquiv (k : Type*) [CommSemiring k] :
    MvPolynomial (Fin 2) k ≃ₐ[k] Polynomial (Polynomial k) :=
  (finSuccEquiv k 1).trans (Polynomial.mapAlgEquiv (uniqueAlgEquiv k (Fin 1)))

/-- Definitional unfolding of `MvPolynomial.finTwoAlgEquiv`. -/
theorem finTwoAlgEquiv_def (k : Type*) [CommSemiring k] :
    finTwoAlgEquiv k =
      (finSuccEquiv k 1).trans (Polynomial.mapAlgEquiv (uniqueAlgEquiv k (Fin 1))) := rfl

@[simp]
theorem finTwoAlgEquiv_X_zero (k : Type*) [CommSemiring k] :
    finTwoAlgEquiv k (X 0) = Polynomial.X := by
  simp [finTwoAlgEquiv_def, finSuccEquiv_X_zero]

@[simp]
theorem finTwoAlgEquiv_X_one (k : Type*) [CommSemiring k] :
    finTwoAlgEquiv k (X 1) = Polynomial.C Polynomial.X := by
  have h1 : (1 : Fin 2) = Fin.succ (0 : Fin 1) := rfl
  rw [finTwoAlgEquiv_def, AlgEquiv.trans_apply, h1, finSuccEquiv_X_succ]; simp

@[simp]
theorem finTwoAlgEquiv_symm_X (k : Type*) [CommSemiring k] :
    (finTwoAlgEquiv k).symm Polynomial.X = X 0 :=
  (finTwoAlgEquiv k).symm_apply_eq.mpr (finTwoAlgEquiv_X_zero k).symm

@[simp]
theorem finTwoAlgEquiv_symm_C_X (k : Type*) [CommSemiring k] :
    (finTwoAlgEquiv k).symm (Polynomial.C Polynomial.X) = X 1 :=
  (finTwoAlgEquiv k).symm_apply_eq.mpr (finTwoAlgEquiv_X_one k).symm

/-- Bivariate Shukla $k$-derivation
`(1 + C c * X 0 ^ p * X 1 ^ q) • pderiv 0 + X 0 ^ m • pderiv 1` on `MvPolynomial (Fin 2) k`. -/
noncomputable def bivariateShuklaDerivation (k : Type*) [CommSemiring k] (c : k) (p q m : ℕ) :
    Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k) :=
  (1 + (C c : MvPolynomial (Fin 2) k) * X 0 ^ p * X 1 ^ q) • pderiv 0 +
    ((X 0 : MvPolynomial (Fin 2) k) ^ m) • pderiv 1

/-- Definitional unfolding of `MvPolynomial.bivariateShuklaDerivation`. -/
theorem bivariateShuklaDerivation_def (k : Type*) [CommSemiring k] (c : k) (p q m : ℕ) :
    bivariateShuklaDerivation k c p q m =
      (1 + (C c : MvPolynomial (Fin 2) k) * X 0 ^ p * X 1 ^ q) • pderiv 0 +
        ((X 0 : MvPolynomial (Fin 2) k) ^ m) • pderiv 1 := rfl

/-- Evaluation formula for `MvPolynomial.bivariateShuklaDerivation`. -/
theorem bivariateShuklaDerivation_apply (k : Type*) [CommSemiring k] (c : k) (p q m : ℕ)
    (f : MvPolynomial (Fin 2) k) :
    bivariateShuklaDerivation k c p q m f =
      (1 + C c * X 0 ^ p * X 1 ^ q) * pderiv 0 f + X 0 ^ m * pderiv 1 f := by
  rw [bivariateShuklaDerivation_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]

@[simp]
theorem bivariateShuklaDerivation_X_zero (k : Type*) [CommSemiring k] (c : k) (p q m : ℕ) :
    bivariateShuklaDerivation k c p q m (X 0) = 1 + C c * X 0 ^ p * X 1 ^ q := by
  rw [bivariateShuklaDerivation_apply, pderiv_X_self, pderiv_X_of_ne (by decide)]; simp

@[simp]
theorem bivariateShuklaDerivation_X_one (k : Type*) [CommSemiring k] (c : k) (p q m : ℕ) :
    bivariateShuklaDerivation k c p q m (X 1) = X 0 ^ m := by
  rw [bivariateShuklaDerivation_apply, pderiv_X_self, pderiv_X_of_ne (by decide)]; simp

theorem bivariateShuklaDerivation_C (k : Type*) [CommSemiring k] (c a : k) (p q m : ℕ) :
    bivariateShuklaDerivation k c p q m (C a) = 0 := by
  rw [bivariateShuklaDerivation_apply, pderiv_C, pderiv_C, mul_zero, mul_zero, add_zero]

end MvPolynomial

namespace Polynomial

/-- The bivariate Shukla $k$-derivation on `Polynomial (Polynomial k)` corresponding to
`(1 + c x^p y^q) ∂_x + x^m ∂_y`. -/
noncomputable def bivariateShuklaDerivation (k : Type*) [CommSemiring k] (c : k) (p q m : ℕ) :
    Derivation k (Polynomial (Polynomial k)) (Polynomial (Polynomial k)) :=
  (1 + C (C c) * (X : (Polynomial k)[X]) ^ p * C (X : Polynomial k) ^ q) •
      (derivative'.restrictScalars k) +
    ((X : (Polynomial k)[X]) ^ m) • coeffDerivation derivative'

/-- Definitional unfolding of `Polynomial.bivariateShuklaDerivation`. -/
theorem bivariateShuklaDerivation_def (k : Type*) [CommSemiring k] (c : k) (p q m : ℕ) :
    bivariateShuklaDerivation k c p q m =
      (1 + C (C c) * (X : (Polynomial k)[X]) ^ p * C (X : Polynomial k) ^ q) •
          (derivative'.restrictScalars k) +
        ((X : (Polynomial k)[X]) ^ m) • coeffDerivation derivative' := rfl

/-- Evaluation formula for `Polynomial.bivariateShuklaDerivation`. -/
theorem bivariateShuklaDerivation_apply (k : Type*) [CommSemiring k] (c : k) (p q m : ℕ)
    (f : Polynomial (Polynomial k)) :
    bivariateShuklaDerivation k c p q m f =
      (1 + C (C c) * X ^ p * C X ^ q) * f.derivative +
        X ^ m * coeffDerivation derivative' f := by
  rw [bivariateShuklaDerivation_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  rfl

@[simp]
theorem bivariateShuklaDerivation_X (k : Type*) [CommSemiring k] (c : k) (p q m : ℕ) :
    bivariateShuklaDerivation k c p q m X = 1 + C (C c) * X ^ p * C X ^ q := by
  rw [bivariateShuklaDerivation_apply, derivative_X, coeffDerivation_X, mul_one, mul_zero, add_zero]

@[simp]
theorem bivariateShuklaDerivation_C_X (k : Type*) [CommSemiring k] (c : k) (p q m : ℕ) :
    bivariateShuklaDerivation k c p q m (C X) = X ^ m := by
  rw [bivariateShuklaDerivation_apply, derivative_C, mul_zero, zero_add, coeffDerivation_C,
    derivative'_apply, derivative_X, map_one, mul_one]

theorem bivariateShuklaDerivation_C (k : Type*) [CommSemiring k] (c : k) (p q m : ℕ)
    (r : Polynomial k) :
    bivariateShuklaDerivation k c p q m (C r) = X ^ m * C r.derivative := by
  rw [bivariateShuklaDerivation_apply, derivative_C, mul_zero, zero_add, coeffDerivation_C,
    derivative'_apply]

end Polynomial

namespace MvPolynomial

/-- Pullback of a $k$-derivation along a $k$-algebra equivalence. -/
noncomputable def pullDerivation {k A B : Type*} [CommSemiring k] [CommSemiring A]
    [CommSemiring B] [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) (D : Derivation k B B) :
    Derivation k A A where
  toLinearMap := e.symm.toLinearMap ∘ₗ D.toLinearMap ∘ₗ e.toLinearMap
  map_one_eq_zero' := by simp
  leibniz' x y := by
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, Derivation.coeFn_coe, map_mul,
      D.leibniz, map_add]
    simp [smul_eq_mul]

@[simp]
theorem pullDerivation_apply {k A B : Type*} [CommSemiring k] [CommSemiring A]
    [CommSemiring B] [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) (D : Derivation k B B)
    (x : A) :
    pullDerivation e D x = e.symm (D (e x)) :=
  rfl

/-- `MvPolynomial.finTwoAlgEquiv` intertwines `MvPolynomial.bivariateShuklaDerivation` and
`Polynomial.bivariateShuklaDerivation`. -/
theorem finTwoAlgEquiv_bivariateShuklaDerivation {k : Type*} [CommSemiring k] (c : k)
    (p q m : ℕ) (f : MvPolynomial (Fin 2) k) :
    finTwoAlgEquiv k (bivariateShuklaDerivation k c p q m f) =
      Polynomial.bivariateShuklaDerivation k c p q m (finTwoAlgEquiv k f) := by
  have hC : ∀ a : k, (finTwoAlgEquiv k).symm (Polynomial.C (Polynomial.C a)) = C a := fun a ↦ by
    have h1 : Polynomial.C (Polynomial.C a) = algebraMap k (Polynomial (Polynomial k)) a := by
      rw [IsScalarTower.algebraMap_apply k (Polynomial k) (Polynomial (Polynomial k)),
        Polynomial.algebraMap_eq, Polynomial.algebraMap_eq]
    rw [h1, AlgEquiv.commutes, algebraMap_eq]
  have hpull :
      bivariateShuklaDerivation k c p q m =
        pullDerivation (finTwoAlgEquiv k) (Polynomial.bivariateShuklaDerivation k c p q m) := by
    apply MvPolynomial.derivation_ext; intro i; fin_cases i
    · change bivariateShuklaDerivation k c p q m (X 0) =
        (finTwoAlgEquiv k).symm (Polynomial.bivariateShuklaDerivation k c p q m
          (finTwoAlgEquiv k (X 0)))
      simp [map_add, map_mul, map_pow, hC]
    · change bivariateShuklaDerivation k c p q m (X 1) =
        (finTwoAlgEquiv k).symm (Polynomial.bivariateShuklaDerivation k c p q m
          (finTwoAlgEquiv k (X 1)))
      simp [map_pow]
  simpa [pullDerivation] using congrArg (finTwoAlgEquiv k) (DFunLike.congr_fun hpull f)

end MvPolynomial

/-! ### Auxiliary `K[x]` divisibility, denominator clearing, and weight grading -/

namespace Polynomial.BivariateSimple

/-- A polynomial of positive degree over an integral domain of characteristic zero has nonzero
derivative. -/
lemma derivative_ne_zero_of_pos {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {g : R[X]} (hg : 0 < g.natDegree) : g.derivative ≠ 0 := by
  intro h0
  have hc : g.derivative.coeff (g.natDegree - 1) = 0 := by rw [h0, coeff_zero]
  have hsub : g.natDegree - 1 + 1 = g.natDegree := Nat.sub_add_cancel hg
  rw [coeff_derivative, hsub] at hc
  have hc' : g.coeff g.natDegree * (g.natDegree : R) = 0 := by
    rw [Nat.cast_pred hg, sub_add_cancel] at hc
    exact hc
  rcases mul_eq_zero.mp hc' with hlc | hdeg0
  · exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hg) hlc
  · exact Nat.cast_ne_zero.mpr hg.ne' hdeg0

/-- Exact maximal power of `q` dividing a nonzero polynomial `D`. -/
lemma exists_nat_pow_dvd {R : Type*} [CommRing R] [IsDomain R] {q D : R[X]}
    (hq_deg : 0 < q.natDegree) (hD : D ≠ 0) :
    ∃ (k : ℕ) (D₁ : R[X]), D = q ^ k * D₁ ∧ ¬ q ∣ D₁ := by
  classical
  have hq0 : q ≠ 0 := ne_zero_of_natDegree_gt hq_deg
  have hbdd : ∃ k : ℕ, ¬ q ^ (k + 1) ∣ D := by
    refine ⟨D.natDegree, fun hdvd ↦ ?_⟩
    have hle := Polynomial.natDegree_le_of_dvd hdvd hD
    rw [Polynomial.natDegree_pow' (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hq0))] at hle
    nlinarith
  let k := Nat.find hbdd
  have hk_not : ¬ q ^ (k + 1) ∣ D := Nat.find_spec hbdd
  have hk_dvd : q ^ k ∣ D := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0, pow_zero]; exact one_dvd D
    · have hspec := Nat.find_min hbdd (Nat.sub_lt hkpos Nat.one_pos)
      rw [Nat.sub_add_cancel hkpos] at hspec; exact not_not.mp hspec
  obtain ⟨D₁, hD₁⟩ := hk_dvd
  refine ⟨k, D₁, hD₁, fun hqD₁ ↦ hk_not ?_⟩
  rw [hD₁, pow_succ]
  exact mul_dvd_mul_left _ hqD₁

/-- Positive exact maximal power of `q` dividing `D` when `q ∣ D`. -/
lemma exists_exact_pow_dvd {R : Type*} [CommRing R] [IsDomain R] {q D : R[X]}
    (hq_deg : 0 < q.natDegree) (hD : D ≠ 0) (hqD : q ∣ D) :
    ∃ (k : ℕ) (D₁ : R[X]), 0 < k ∧ D = q ^ k * D₁ ∧ ¬ q ∣ D₁ := by
  obtain ⟨k, D₁, hD₁, hnot⟩ := exists_nat_pow_dvd hq_deg hD
  refine ⟨k, D₁, ?_, hD₁, hnot⟩
  by_contra hk0
  have hkeq : k = 0 := by omega
  rw [hkeq, pow_zero, one_mul] at hD₁
  exact hnot (hD₁ ▸ hqD)

/-- Swap of the two variables on `(k[X])[X]`. -/
noncomputable def swapXY (k : Type*) [CommSemiring k] :
    (k[X])[X] ≃ₐ[k] (k[X])[X] :=
  (MvPolynomial.finTwoAlgEquiv k).symm.trans
    ((MvPolynomial.renameEquiv k (Equiv.swap (0 : Fin 2) 1)).trans
      (MvPolynomial.finTwoAlgEquiv k))

@[simp]
lemma swapXY_X (k : Type*) [CommSemiring k] : swapXY k X = C X := by simp [swapXY]

@[simp]
lemma swapXY_C_X (k : Type*) [CommSemiring k] : swapXY k (C X) = X := by simp [swapXY]

@[simp]
lemma swapXY_C_C (k : Type*) [CommSemiring k] (a : k) :
    swapXY k (C (C a)) = C (C a) := by
  have h : C (C a) = algebraMap k (k[X])[X] a := by
    rw [IsScalarTower.algebraMap_apply k k[X] (k[X])[X], algebraMap_eq, algebraMap_eq]
  rw [h, AlgEquiv.commutes]

@[simp]
lemma swapXY_involutive (k : Type*) [CommSemiring k] (g : (k[X])[X]) :
    swapXY k (swapXY k g) = g := by
  simp only [swapXY, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
  change (MvPolynomial.finTwoAlgEquiv k)
      (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
        (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
          ((MvPolynomial.finTwoAlgEquiv k).symm g))) = g
  have hcomp : (Equiv.swap (0 : Fin 2) 1 ∘ Equiv.swap (0 : Fin 2) 1) = id := by
    funext i; fin_cases i <;> rfl
  rw [MvPolynomial.rename_rename, hcomp, MvPolynomial.rename_id]
  simp [AlgHom.coe_id, AlgEquiv.apply_symm_apply]

lemma swapXY_C (k : Type*) [CommSemiring k] (r : k[X]) : swapXY k (C r) = r.map C := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, C_mul, C_pow, map_mul, map_pow,
      swapXY_C_C, swapXY_C_X, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X]

lemma coeff_coeff_swapXY {k : Type*} [CommSemiring k] (g : (k[X])[X]) (a b : ℕ) :
    ((swapXY k g).coeff b).coeff a = (g.coeff a).coeff b := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, swapXY_C, swapXY_X]
    induction r using Polynomial.induction_on' with
    | add r₁ r₂ hr₁ hr₂ => simp [Polynomial.map_add, add_mul, hr₁, hr₂]
    | monomial j c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X]
      have h_lhs : C (C c) * X ^ j * C X ^ n = C (C c * X ^ n) * X ^ j := by
        rw [← C_pow, C_mul]; ring
      rw [h_lhs, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
      by_cases hn : a = n <;> by_cases hb : b = j <;> simp [hn, hb]

lemma coeffDerivation_map_C (k : Type*) [CommSemiring k] (r : k[X]) :
    coeffDerivation (derivative' : Derivation k k[X] k[X]) (r.map C) = 0 := by
  ext a b
  rw [coeffDerivation_coeff, derivative'_apply, coeff_map, derivative_C, coeff_zero]
  rfl

lemma swapXY_derivative (k : Type*) [CommSemiring k] (g : (k[X])[X]) :
    swapXY k g.derivative = coeffDerivation derivative' (swapXY k g) := by
  ext b a
  rw [coeff_coeff_swapXY, coeff_derivative, coeffDerivation_coeff, derivative'_apply,
    coeff_derivative, coeff_coeff_swapXY]
  have h1 : ((a : k[X]) + 1) = C ((a : k) + 1) := by simp
  rw [h1, coeff_mul_C]

lemma swapXY_coeffDerivation (k : Type*) [CommSemiring k] (g : (k[X])[X]) :
    swapXY k (coeffDerivation derivative' g) = (swapXY k g).derivative := by
  have h := swapXY_derivative k (swapXY k g)
  rw [swapXY_involutive] at h
  have h2 := congrArg (swapXY k) h.symm
  rwa [swapXY_involutive] at h2

/-- If `(N/D)' * f₀ = R₀` in `K(x)` with `f₀` squarefree (`IsCoprime f₀ f₀'`),
then `f₀ ∣ R₀`. -/
lemma dvd_of_isCoprime_derivative_eq_mul_sq {K : Type*} [Field K] [CharZero K]
    {f₀ N D R₀ : K[X]} (hcop : IsCoprime f₀ f₀.derivative) (hD : D ≠ 0)
    (heq : (N.derivative * D - N * D.derivative) * f₀ = R₀ * D ^ 2) :
    f₀ ∣ R₀ := by
  classical
  set g := EuclideanDomain.gcd N D
  have hg0 : g ≠ 0 := fun hg ↦ hD (zero_dvd_iff.mp (hg ▸ EuclideanDomain.gcd_dvd_right N D))
  obtain ⟨N₀, hN⟩ := EuclideanDomain.gcd_dvd_left N D
  obtain ⟨D₀, hD_eq⟩ := EuclideanDomain.gcd_dvd_right N D
  change N = g * N₀ at hN; change D = g * D₀ at hD_eq
  have hD₀ : D₀ ≠ 0 := fun h0 ↦ hD (by rw [hD_eq, h0, mul_zero])
  have hcopND : IsCoprime N₀ D₀ := by
    set u := EuclideanDomain.gcdA N D
    set v := EuclideanDomain.gcdB N D
    refine ⟨u, v, ?_⟩
    have hbez : g = N * u + D * v := EuclideanDomain.gcd_eq_gcd_ab N D
    rw [hN, hD_eq] at hbez
    exact mul_left_cancel₀ hg0 (by linear_combination hbez.symm)
  have heq₀ : (N₀.derivative * D₀ - N₀ * D₀.derivative) * f₀ = R₀ * D₀ ^ 2 := by
    have h1 : N.derivative * D - N * D.derivative =
        g ^ 2 * (N₀.derivative * D₀ - N₀ * D₀.derivative) := by
      rw [hN, hD_eq, derivative_mul, derivative_mul]; ring
    have h2 : R₀ * D ^ 2 = g ^ 2 * (R₀ * D₀ ^ 2) := by rw [hD_eq]; ring
    rw [h1, h2, mul_assoc] at heq
    exact mul_left_cancel₀ (pow_ne_zero 2 hg0) heq
  have hcop_fD : IsCoprime f₀ D₀ := by
    by_contra hnot
    let d := EuclideanDomain.gcd f₀ D₀
    have hd_not_unit : ¬ IsUnit d := fun hu ↦ by
      obtain ⟨u, hu_eq⟩ := hu.exists_right_inv
      refine hnot ⟨EuclideanDomain.gcdA f₀ D₀ * u, EuclideanDomain.gcdB f₀ D₀ * u, ?_⟩
      linear_combination (congrArg (· * u) (EuclideanDomain.gcd_eq_gcd_ab f₀ D₀).symm) + hu_eq
    have hf₀0 : f₀ ≠ 0 := fun hf0 ↦
      (isCoprime_zero_left.mp (by rwa [hf0, derivative_zero] at hcop)).ne_zero rfl
    have hd0 : d ≠ 0 := fun hd ↦
      hf₀0 (zero_dvd_iff.mp (hd ▸ EuclideanDomain.gcd_dvd_left f₀ D₀))
    obtain ⟨q, hq_irr, hq_dvd_d⟩ := WfDvdMonoid.exists_irreducible_factor hd_not_unit hd0
    have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
    have hq_f : q ∣ f₀ := hq_dvd_d.trans (EuclideanDomain.gcd_dvd_left f₀ D₀)
    have hq_D : q ∣ D₀ := hq_dvd_d.trans (EuclideanDomain.gcd_dvd_right f₀ D₀)
    obtain ⟨f₁, hf₁⟩ := hq_f
    have hq_not_f₁ : ¬ q ∣ f₁ := fun hqf₁ ↦
      hq_irr.not_isUnit (hcop.isUnit_of_dvd' ⟨f₁, hf₁⟩
        (by
          rw [hf₁, derivative_mul]
          exact dvd_add (dvd_mul_of_dvd_right hqf₁ q.derivative) (dvd_mul_right q _)))
    have hq_deg : 0 < q.natDegree := by
      by_contra h0
      have hq0 : q.natDegree = 0 := by omega
      exact hq_irr.not_isUnit (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hq0]
        exact isUnit_C.mpr (Ne.isUnit fun hc ↦ hq_irr.ne_zero
          (by rw [Polynomial.eq_C_of_natDegree_eq_zero hq0, hc, C_0])))
    obtain ⟨k, D₁, hk_pos, hD₁, hq_not_D₁⟩ := exists_exact_pow_dvd hq_deg hD₀ hq_D
    have hq2k_dvd : q ^ (2 * k) ∣
        (N₀.derivative * D₀ - N₀ * D₀.derivative) * (q * f₁) := by
      rw [← hf₁, heq₀, hD₁, mul_pow, ← pow_mul, mul_comm k 2]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have hq2k1_dvd : q ^ (2 * k - 1) ∣
        (N₀.derivative * D₀ - N₀ * D₀.derivative) * f₁ := by
      have h2k : 2 * k = (2 * k - 1) + 1 := by omega
      rw [h2k, pow_succ] at hq2k_dvd
      exact (mul_dvd_mul_iff_right hq_irr.ne_zero).mp
        (by simpa [mul_assoc, mul_comm q f₁] using hq2k_dvd)
    have hqk_dvd : q ^ k ∣ N₀.derivative * D₀ - N₀ * D₀.derivative :=
      (pow_dvd_pow q (by omega : k ≤ 2 * k - 1)).trans
        ((hq_prime.coprime_iff_not_dvd.mpr hq_not_f₁).pow_left.dvd_of_dvd_mul_right hq2k1_dvd)
    have hqk_dvd_ND' : q ^ k ∣ N₀ * D₀.derivative := by
      simpa using dvd_sub (dvd_mul_of_dvd_right ⟨D₁, hD₁⟩ N₀.derivative) hqk_dvd
    have hD₀' : D₀.derivative =
        C (k : K) * q ^ (k - 1) * q.derivative * D₁ + q ^ k * D₁.derivative := by
      rw [hD₁, derivative_mul, derivative_pow, C_eq_natCast]
    rw [hD₀', mul_add] at hqk_dvd_ND'
    have hqk_term : q ^ k ∣ N₀ * (C (k : K) * q ^ (k - 1) * q.derivative * D₁) := by
      have h := dvd_sub hqk_dvd_ND'
        (dvd_mul_of_dvd_right (dvd_mul_right (q ^ k) D₁.derivative) N₀)
      simpa [mul_assoc] using h
    have hq_dvd_prod : q ∣ C (k : K) * N₀ * q.derivative * D₁ := by
      have hk_eq : k = (k - 1) + 1 := by omega
      have hmul : q ^ (k - 1) * q ∣ q ^ (k - 1) * (C (k : K) * N₀ * q.derivative * D₁) := by
        rw [← pow_succ, ← hk_eq]; simpa [mul_assoc, mul_left_comm] using hqk_term
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ hq_irr.ne_zero)).mp hmul
    rcases hq_prime.dvd_or_dvd hq_dvd_prod with h1 | hD1_dvd
    · rcases hq_prime.dvd_or_dvd h1 with h2 | hq'_dvd
      · rcases hq_prime.dvd_or_dvd h2 with hc_dvd | hN₀_dvd
        · exact hq_irr.not_isUnit (isUnit_of_dvd_unit hc_dvd
            (isUnit_C.mpr (Ne.isUnit (Nat.cast_ne_zero.mpr hk_pos.ne'))))
        · exact hq_irr.not_isUnit (hcopND.isUnit_of_dvd' hN₀_dvd hq_D)
      · have hle := Polynomial.natDegree_le_of_dvd hq'_dvd (derivative_ne_zero_of_pos hq_deg)
        have hlt := Polynomial.natDegree_derivative_lt hq_deg.ne'
        omega
    · exact hq_not_D₁ hD1_dvd
  exact hcop_fD.pow_right.dvd_of_dvd_mul_right (heq₀ ▸ dvd_mul_left f₀ _)

/-- Clearing denominators in a polynomial over `FractionRing k[X]`. -/
lemma exists_common_denom_polynomial {k : Type*} [Field k]
    (Q : (FractionRing k[X])[X]) :
    ∃ (d : k[X]) (Q₀ : (k[X])[X]), d ≠ 0 ∧
      Q₀.map (algebraMap k[X] (FractionRing k[X])) =
        C (algebraMap k[X] (FractionRing k[X]) d) * Q := by
  classical
  induction Q using Polynomial.induction_on' with
  | add Q₁ Q₂ h₁ h₂ =>
    obtain ⟨d₁, Q₀₁, hd₁, hQ₁⟩ := h₁
    obtain ⟨d₂, Q₀₂, hd₂, hQ₂⟩ := h₂
    refine ⟨d₁ * d₂, C d₂ * Q₀₁ + C d₁ * Q₀₂, mul_ne_zero hd₁ hd₂, ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_mul, hQ₁, hQ₂]
    ring
  | monomial n q =>
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors k[X]) q
    refine ⟨(b : k[X]), monomial n a, nonZeroDivisors.ne_zero b.2, ?_⟩
    rw [Polynomial.map_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial,
      ← mul_assoc, ← C_mul, mul_comm (algebraMap k[X] _ (b : k[X])), hab]

/-- Descent of divisibility from `(FractionRing k[X])[X]` to `(k[X])[X]` when `f₀(0) = 1`. -/
lemma dvd_of_map_dvd_of_coeff_zero_eq_one {k : Type*} [Field k]
    {f₀ H : (k[X])[X]} (hf₀ : f₀.coeff 0 = 1)
    (hdvd : f₀.map (algebraMap k[X] (FractionRing k[X])) ∣
      H.map (algebraMap k[X] (FractionRing k[X]))) : f₀ ∣ H := by
  classical
  obtain ⟨Q, hQ⟩ := hdvd
  obtain ⟨d, Q₀, hd0, hQ₀⟩ := exists_common_denom_polynomial Q
  have heq : C d * H = f₀ * Q₀ := by
    apply Polynomial.map_injective _ (IsFractionRing.injective k[X] (FractionRing k[X]))
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul, hQ₀, hQ]; ring
  have hind : ∀ (n : ℕ) (d : k[X]) (Q₀ : (k[X])[X]),
      d.natDegree ≤ n → d ≠ 0 → C d * H = f₀ * Q₀ → f₀ ∣ H := by
    intro n; induction n with
    | zero =>
      intro d Q₀ hdeg hd0 heq'
      have hd_deg0 : d.natDegree = 0 := Nat.le_zero.mp hdeg
      exact (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd_deg0]
        exact isUnit_C.mpr (isUnit_C.mpr (Ne.isUnit fun hc ↦ hd0
          (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd_deg0, hc, C_0]))) :
        IsUnit (C d)).dvd_mul_left.mp (heq' ▸ dvd_mul_right f₀ Q₀)
    | succ n ih =>
      intro d Q₀ hdeg hd0 heq'
      by_cases hd_unit : IsUnit d
      · exact (isUnit_C.mpr hd_unit).dvd_mul_left.mp (heq' ▸ dvd_mul_right f₀ Q₀)
      · obtain ⟨π, hπ_irr, d', hd_eq⟩ := WfDvdMonoid.exists_irreducible_factor hd_unit hd0
        have hd'_ne : d' ≠ 0 := fun h0 ↦ hd0 (by rw [hd_eq, h0, mul_zero])
        have hd'_deg : d'.natDegree ≤ n := by
          have hπ_deg : 0 < π.natDegree := by
            by_contra h0
            have hπ0 : π.natDegree = 0 := by omega
            exact hπ_irr.not_isUnit (by
              rw [Polynomial.eq_C_of_natDegree_eq_zero hπ0]
              exact isUnit_C.mpr (Ne.isUnit fun hc ↦ hπ_irr.ne_zero
                (by rw [Polynomial.eq_C_of_natDegree_eq_zero hπ0, hc, C_0])))
          have := Polynomial.natDegree_mul hπ_irr.ne_zero hd'_ne; rw [← hd_eq] at this; omega
        have hπ_dvd_Q₀ : ∀ i : ℕ, π ∣ Q₀.coeff i := by
          intro i; induction i using Nat.strong_induction_on with
          | ind i hi =>
            have hcoeff : (C d * H).coeff i = (f₀ * Q₀).coeff i := congrArg (·.coeff i) heq'
            rw [coeff_C_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun a b ↦ f₀.coeff a * Q₀.coeff b) i, Finset.sum_range_succ', Nat.sub_zero,
              hf₀, one_mul] at hcoeff
            have hπ_sum :
                π ∣ ∑ x ∈ Finset.range i, f₀.coeff (x + 1) * Q₀.coeff (i - (x + 1)) :=
              Finset.dvd_sum fun x hx ↦
                dvd_mul_of_dvd_right (hi _ (by have := Finset.mem_range.mp hx; omega)) _
            have hπ_lhs : π ∣ d * H.coeff i := dvd_mul_of_dvd_left ⟨d', hd_eq⟩ _
            rw [hcoeff, add_comm] at hπ_lhs
            exact (dvd_add_left hπ_sum).mp hπ_lhs
        choose qf hqf using hπ_dvd_Q₀
        let Q₁ : (k[X])[X] := ∑ i ∈ Q₀.support, monomial i (qf i)
        have hQ₀_eq : Q₀ = C π * Q₁ := by
          ext i
          rw [coeff_C_mul]; simp only [Q₁, finsetSum_coeff, coeff_monomial_apply]
          by_cases hi : i ∈ Q₀.support
          · rw [Finset.sum_eq_single i
              (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj)
              (fun hni ↦ absurd hi hni), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ← hqf]
          · rw [Finset.sum_eq_zero
              (fun j hj ↦ ite_eq_right_iff.mpr fun (h : j = i) ↦ absurd (h ▸ hj) hi),
              mul_zero, notMem_support_iff.mp hi]
        have heq_cancel : C π * (C d' * H) = C π * (f₀ * Q₁) := by
          rw [← mul_assoc, ← C_mul, ← hd_eq, heq', hQ₀_eq]; ring
        exact ih d' Q₁ hd'_deg hd'_ne
          (mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hπ_irr.ne_zero) heq_cancel)
  exact hind d.natDegree d Q₀ le_rfl hd0 heq

/-! ### Weight grading on `Polynomial (Polynomial k)` -/

/-- `(q, -p)`-weighted homogeneous component of weight `w` of `g : (k[X])[X]`. -/
noncomputable def weightPart {k : Type*} [CommSemiring k] (p q : ℕ)
    (g : (k[X])[X]) (w : ℤ) : (k[X])[X] :=
  ∑ a ∈ g.support, Polynomial.monomial a
    (∑ b ∈ (g.coeff a).support,
      if (q : ℤ) * a - (p : ℤ) * b = w then Polynomial.monomial b ((g.coeff a).coeff b) else 0)

lemma coeff_coeff_weightPart {k : Type*} [CommSemiring k] (p q : ℕ)
    (g : (k[X])[X]) (w : ℤ) (a b : ℕ) :
    ((weightPart p q g w).coeff a).coeff b =
      if (q : ℤ) * a - (p : ℤ) * b = w then (g.coeff a).coeff b else 0 := by
  classical
  simp only [weightPart, finsetSum_coeff]
  by_cases ha : a ∈ g.support
  · rw [Finset.sum_eq_single a
      (fun a' _ ha' ↦ by
        rw [coeff_monomial_apply, ite_eq_right_iff.mpr fun h ↦ absurd h ha', coeff_zero])
      (fun hna ↦ absurd ha hna), coeff_monomial_apply]
    simp only [ite_true, finsetSum_coeff]
    by_cases hb : b ∈ (g.coeff a).support
    · rw [Finset.sum_eq_single b
        (fun b' _ hb' ↦ by
          split_ifs with hw
          · rw [coeff_monomial_apply]; exact ite_eq_right_iff.mpr fun hbb' ↦ absurd hbb' hb'
          · simp)
        (fun hnb ↦ absurd hb hnb)]
      split_ifs <;> simp
    · rw [Finset.sum_eq_zero fun b' hb' ↦ by
          split_ifs with hw
          · rw [coeff_monomial_apply]
            exact ite_eq_right_iff.mpr fun hbb' ↦ absurd (hbb' ▸ hb') hb
          · simp, notMem_support_iff.mp hb]
      split_ifs <;> rfl
  · rw [Finset.sum_eq_zero fun a' ha' ↦ by
        rw [coeff_monomial_apply, ite_eq_right_iff.mpr fun (h : a' = a) ↦ absurd (h ▸ ha') ha,
          coeff_zero]]
    simp [notMem_support_iff.mp ha]

lemma weightPart_add {k : Type*} [CommSemiring k] (p q : ℕ) (u v : (k[X])[X]) (w : ℤ) :
    weightPart p q (u + v) w = weightPart p q u w + weightPart p q v w := by
  ext a b; simp only [coeff_add, coeff_coeff_weightPart]; split_ifs <;> simp

/-- Finset of `(q, -p)`-weights occurring in nonzero terms of `g : (k[X])[X]`. -/
noncomputable def weights {k : Type*} [CommSemiring k] (p q : ℕ)
    (g : (k[X])[X]) : Finset ℤ :=
  g.support.biUnion fun a ↦
    (g.coeff a).support.image fun b : ℕ ↦ (q : ℤ) * a - (p : ℤ) * b

lemma mem_weights_of_coeff_ne_zero {k : Type*} [CommSemiring k] (p q : ℕ)
    {g : (k[X])[X]} {a b : ℕ} (hab : (g.coeff a).coeff b ≠ 0) :
    (q : ℤ) * a - (p : ℤ) * b ∈ weights p q g :=
  Finset.mem_biUnion.mpr ⟨a, mem_support_iff.mpr fun ha ↦ hab (by simp [ha]),
    Finset.mem_image.mpr ⟨b, mem_support_iff.mpr hab, rfl⟩⟩

lemma weights_nonempty {k : Type*} [CommSemiring k] (p q : ℕ) {g : (k[X])[X]}
    (hg : g ≠ 0) : (weights p q g).Nonempty := by
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hg)
  obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr
    (mt support_eq_empty.mp (mem_support_iff.mp ha))
  exact ⟨_, mem_weights_of_coeff_ne_zero p q (mem_support_iff.mp hb)⟩

lemma weightPart_eq_zero_of_lt_min {k : Type*} [CommSemiring k] (p q : ℕ)
    {g : (k[X])[X]} (hg : g ≠ 0) {w : ℤ}
    (hw : w < (weights p q g).min' (weights_nonempty p q hg)) : weightPart p q g w = 0 := by
  ext a b; rw [coeff_coeff_weightPart, coeff_zero, coeff_zero]
  split_ifs with heq
  · by_contra hne; have hle := Finset.min'_le _ _ (mem_weights_of_coeff_ne_zero p q hne); omega
  · rfl

lemma weightPart_min_ne_zero {k : Type*} [CommSemiring k] (p q : ℕ)
    {g : (k[X])[X]} (hg : g ≠ 0) :
    weightPart p q g ((weights p q g).min' (weights_nonempty p q hg)) ≠ 0 := by
  obtain ⟨a, _, hb⟩ := Finset.mem_biUnion.mp
    (Finset.min'_mem (weights p q g) (weights_nonempty p q hg))
  obtain ⟨b, hb_supp, hbw⟩ := Finset.mem_image.mp hb
  intro h0
  have hcoeff :
      ((weightPart p q g ((weights p q g).min' (weights_nonempty p q hg))).coeff a).coeff b =
        0 := by
    rw [h0]; simp
  rw [coeff_coeff_weightPart] at hcoeff
  simp only [hbw, ite_true] at hcoeff
  exact (mem_support_iff.mp hb_supp) hcoeff

private lemma coeff_weight_ge_of_lower {k : Type*} [CommSemiring k] {p q : ℕ}
    {u : (k[X])[X]} {W : ℤ} (hu : ∀ w < W, weightPart p q u w = 0)
    {a b : ℕ} (hab : (u.coeff a).coeff b ≠ 0) : W ≤ (q : ℤ) * a - (p : ℤ) * b := by
  by_contra hlt
  have h0 : ((weightPart p q u ((q : ℤ) * a - (p : ℤ) * b)).coeff a).coeff b = 0 := by
    rw [hu _ (by omega)]; simp
  rw [coeff_coeff_weightPart] at h0
  simp only [ite_true] at h0
  exact hab h0

/-- Weight decomposition of a product `u * v` when `u` and `v` are supported in weights `≥ W₁`
and `≥ W₂`, respectively. -/
lemma weightPart_mul_of_lower {k : Type*} [CommSemiring k] (p q : ℕ) {u v : (k[X])[X]}
    {W₁ W₂ : ℤ} (hu : ∀ w < W₁, weightPart p q u w = 0)
    (hv : ∀ w < W₂, weightPart p q v w = 0) :
    weightPart p q (u * v) (W₁ + W₂) = weightPart p q u W₁ * weightPart p q v W₂ ∧
      ∀ s : ℕ, weightPart p q (u * v) (W₁ + W₂ + s) =
        ∑ i ∈ Finset.range (s + 1),
          weightPart p q u (W₁ + i) * weightPart p q v (W₂ + ((s - i : ℕ) : ℤ)) := by
  have hu_ge := fun a b hab ↦ coeff_weight_ge_of_lower hu (a := a) (b := b) hab
  have hv_ge := fun a b hab ↦ coeff_weight_ge_of_lower hv (a := a) (b := b) hab
  have h_wadd : ∀ x y : ℕ × ℕ,
      (q : ℤ) * ↑(x.1 + x.2) - (p : ℤ) * ↑(y.1 + y.2) =
        ((q : ℤ) * x.1 - (p : ℤ) * y.1) + ((q : ℤ) * x.2 - (p : ℤ) * y.2) := by
    intro x y; push_cast; ring
  refine ⟨?_, fun s ↦ ?_⟩
  · ext a b
    rw [coeff_coeff_weightPart, coeff_mul, finsetSum_coeff, coeff_mul, finsetSum_coeff]
    split_ifs with hw
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [coeff_coeff_weightPart, coeff_coeff_weightPart]
      have hax := Finset.mem_antidiagonal.mp hx; have hby := Finset.mem_antidiagonal.mp hy
      by_cases hu0 : (u.coeff x.1).coeff y.1 = 0
      · simp [hu0]
      · by_cases hv0 : (v.coeff x.2).coeff y.2 = 0
        · simp [hv0]
        · have h1 := hu_ge x.1 y.1 hu0; have h2 := hv_ge x.2 y.2 hv0
          have heq := h_wadd x y; rw [hax, hby, hw] at heq
          have hw1 : (q : ℤ) * x.1 - (p : ℤ) * y.1 = W₁ := by omega
          have hw2 : (q : ℤ) * x.2 - (p : ℤ) * y.2 = W₂ := by omega
          simp [hw1, hw2]
    · refine (Finset.sum_eq_zero fun x hx ↦ ?_).symm
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      rw [coeff_coeff_weightPart, coeff_coeff_weightPart]
      split_ifs with hw1 hw2
      · exfalso; apply hw
        have := h_wadd x y
        rw [Finset.mem_antidiagonal.mp hx, Finset.mem_antidiagonal.mp hy] at this
        omega
      · simp
      · simp
      · simp
  · ext a b
    have h_rhs_eq :
        ((∑ i ∈ Finset.range (s + 1),
            weightPart p q u (W₁ + i) * weightPart p q v (W₂ + ((s - i : ℕ) : ℤ))).coeff
            a).coeff b =
        ∑ x ∈ Finset.antidiagonal a, ∑ y ∈ Finset.antidiagonal b,
          ∑ i ∈ Finset.range (s + 1),
            ((weightPart p q u (W₁ + i)).coeff x.1).coeff y.1 *
              ((weightPart p q v (W₂ + ((s - i : ℕ) : ℤ))).coeff x.2).coeff y.2 := by
      simp_rw [finsetSum_coeff, coeff_mul, finsetSum_coeff, coeff_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [Finset.sum_comm]
    rw [coeff_coeff_weightPart, h_rhs_eq]
    split_ifs with hw
    · rw [coeff_mul, finsetSum_coeff]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [coeff_mul]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      simp_rw [coeff_coeff_weightPart]
      have hax := Finset.mem_antidiagonal.mp hx; have hby := Finset.mem_antidiagonal.mp hy
      by_cases hu0 : (u.coeff x.1).coeff y.1 = 0
      · simp [hu0]
      · by_cases hv0 : (v.coeff x.2).coeff y.2 = 0
        · simp [hv0]
        · have h1 := hu_ge x.1 y.1 hu0; have h2 := hv_ge x.2 y.2 hv0
          have heq := h_wadd x y; rw [hax, hby, hw] at heq
          let i₀ := ((q : ℤ) * x.1 - (p : ℤ) * y.1 - W₁).toNat
          have hi₀_mem : i₀ ∈ Finset.range (s + 1) := Finset.mem_range.mpr (by omega)
          have hi₀_eq : (q : ℤ) * x.1 - (p : ℤ) * y.1 = W₁ + i₀ := by omega
          have hi₀_eq2 :
              (q : ℤ) * x.2 - (p : ℤ) * y.2 = W₂ + ((s - i₀ : ℕ) : ℤ) := by omega
          rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ by
            have : (q : ℤ) * x.1 - (p : ℤ) * y.1 ≠ W₁ + i := by omega
            simp [this]) (fun hni ↦ absurd hi₀_mem hni)]
          simp [hi₀_eq, hi₀_eq2]
    · refine (Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦
        Finset.sum_eq_zero fun i hi ↦ ?_).symm
      rw [coeff_coeff_weightPart, coeff_coeff_weightPart]
      have hax := Finset.mem_antidiagonal.mp hx; have hby := Finset.mem_antidiagonal.mp hy
      split_ifs with h1 h2
      · exfalso; apply hw; have := Finset.mem_range.mp hi
        have heq := h_wadd x y; rw [hax, hby] at heq; omega
      · simp
      · simp
      · simp

/-- Action of the bivariate Shukla derivation on the `(q, -p)`-weight grading. -/
lemma weightPart_bivariateShuklaDerivation {k : Type*} [CommRing k] (c : k) (p q m : ℕ)
    (g : (k[X])[X]) (w : ℤ) :
    weightPart p q (bivariateShuklaDerivation k c p q m g) w =
      (1 + C (C c) * X ^ p * C X ^ q) * (weightPart p q g (w + q)).derivative +
        X ^ m * coeffDerivation derivative' (weightPart p q g (w - ((q : ℤ) * m + p))) := by
  have hlo :
      weightPart p q ((1 + C (C c) * X ^ p * C X ^ q) * g.derivative) w =
        (1 + C (C c) * X ^ p * C X ^ q) * (weightPart p q g (w + q)).derivative := by
    ext a b
    have h_term : ∀ u : (k[X])[X], C (C c) * X ^ p * C (X ^ q) * u =
        X ^ p * (C (C c * X ^ q) * u) := fun u ↦ by rw [C_mul]; ring
    rw [coeff_coeff_weightPart, add_mul, one_mul, coeff_add, coeff_add]
    conv_rhs => rw [add_mul, one_mul, coeff_add, coeff_add]
    rw [← C_pow, h_term g.derivative, h_term (weightPart p q g (w + q)).derivative,
      coeff_X_pow_mul', coeff_X_pow_mul']
    have hder_c : ∀ a' b' w', ((weightPart p q g w').derivative.coeff a').coeff b' =
        if (q : ℤ) * ((a' : ℤ) + 1) - (p : ℤ) * b' = w' then
          (g.derivative.coeff a').coeff b' else 0 := fun a' b' w' ↦ by
      rw [coeff_derivative, coeff_derivative, ← C_eq_natCast, ← C_1, ← C_add, coeff_mul_C,
        coeff_mul_C, coeff_coeff_weightPart]
      push_cast
      split_ifs <;> simp
    rw [hder_c a b (w + q)]
    have hiff1 : (q : ℤ) * a - (p : ℤ) * b = w ↔
        (q : ℤ) * ((a : ℤ) + 1) - (p : ℤ) * b = w + q := by
      have : (q : ℤ) * ((a : ℤ) + 1) = (q : ℤ) * a + q := by ring
      omega
    have h_cXq : ∀ v : k[X], (C c * X ^ q * v).coeff b =
        if q ≤ b then c * v.coeff (b - q) else 0 := fun v ↦ by
      rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']; split_ifs <;> simp
    by_cases hap : p ≤ a
    · simp only [hap, ite_true, coeff_C_mul, h_cXq]
      by_cases hbq : q ≤ b
      · simp only [hbq, ite_true, hder_c (a - p) (b - q) (w + q)]
        have hiff2 : (q : ℤ) * a - (p : ℤ) * b = w ↔
            (q : ℤ) * (((a - p : ℕ) : ℤ) + 1) - (p : ℤ) * (b - q : ℕ) = w + q := by
          have ha_eq : (a : ℤ) = (a - p : ℕ) + p := by omega
          have hb_eq : (b : ℤ) = (b - q : ℕ) + q := by omega
          have h_id1 : (q : ℤ) * (((a - p : ℕ) : ℤ) + 1) - (p : ℤ) * (b - q : ℕ) =
              (q : ℤ) * a - (p : ℤ) * b + q := by
            rw [ha_eq, hb_eq]; ring
          omega
        by_cases hw : (q : ℤ) * a - (p : ℤ) * b = w
        · simp [hw, hiff1.mp hw, hiff2.mp hw]
        · simp [hw, mt hiff1.mpr hw, mt hiff2.mpr hw]
      · simp [hbq, hiff1]
    · simp [hap, hiff1]
  have hhi :
      weightPart p q (X ^ m * coeffDerivation derivative' g) w =
        X ^ m * coeffDerivation derivative' (weightPart p q g (w - ((q : ℤ) * m + p))) := by
    ext a b
    rw [coeff_coeff_weightPart, coeff_X_pow_mul', coeff_X_pow_mul']
    by_cases ham : m ≤ a
    · simp only [ham, ite_true, coeffDerivation_coeff, derivative'_apply, coeff_derivative,
        coeff_coeff_weightPart]
      have hiff : (q : ℤ) * a - (p : ℤ) * b = w ↔
          (q : ℤ) * (a - m : ℕ) - (p : ℤ) * (b + 1 : ℕ) = w - ((q : ℤ) * m + p) := by
        have ha_eq : (a : ℤ) = (a - m : ℕ) + m := by omega
        rw [ha_eq]; push_cast; ring_nf; omega
      push_cast at hiff ⊢
      by_cases hw : (q : ℤ) * a - (p : ℤ) * b = w
      · simp [hw, hiff.mp hw]
      · simp [hw, mt hiff.mpr hw]
    · simp [ham]
  rw [bivariateShuklaDerivation_apply, weightPart_add, hlo, hhi]

end Polynomial.BivariateSimple
