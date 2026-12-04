module

public import PaperLib.NumberTheory.CayleyHamiltonPseudorepGMA.GMADiagonalCompatibility

import Mathlib.Algebra.Polynomial.Laurent
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Reducibility Ideals for Generalized Matrix Algebras

This file proves the characteristic-free reducibility ideal theorem for determinant laws compatible
with a generalized matrix algebra (GMA) structure (Bellaïche–Chenevier 2009, Chapter 1,
Proposition 1.5.1), together with a concrete non-vacuity witness on the congruence GMA
`[[ℤ, ℤ], [2ℤ, ℤ]]`.

## Main Results

* `GeneralizedMatrixAlgebra.isReducibleAlong_iff_partitionTraceIdeal_le`: Bellaïche–Chenevier
  Proposition 1.5.1 (characteristic-free reducibility ideal theorem): a compatible determinant law
  `(D, E)` is reducible along a binary block partition `P` modulo an ideal `I` if and only if
  `E.partitionTraceIdeal hd P ≤ I`.
* `GeneralizedMatrixAlgebra.exists_nontrivial_reducibility_ideal_int`: concrete non-vacuity
  witness on the congruence GMA `[[ℤ, ℤ], [2ℤ, ℤ]]` over `ℤ`, showing that the partition trace
  ideal equals `2ℤ`, the law is reducible modulo `2ℤ`, and it is not reducible modulo `0`.
-/

open scoped TensorProduct Matrix Polynomial LaurentPolynomial
open TensorProduct Polynomial

namespace GeneralizedMatrixAlgebra

public noncomputable section

universe u v w

/-! ### 1. Internal Tensor, Nilpotent, and Laurent Shift Helpers -/

section InternalHelpers

variable {A : Type u} [CommRing A]

private lemma exists_fin_sum_tmul {M : Type*} [AddCommGroup M] [Module A M]
    {S : Type*} [CommSemiring S] [Algebra A S] (x : S ⊗[A] M) :
    ∃ (k : ℕ) (s : Fin k → S) (m : Fin k → M), x = ∑ i : Fin k, s i ⊗ₜ[A] m i := by
  induction x using TensorProduct.inductionOn with
  | tmul s m => exact ⟨1, fun _ ↦ s, fun _ ↦ m, by simp⟩
  | add x₁ x₂ h₁ h₂ =>
    rcases h₁ with ⟨k₁, s₁, m₁, rfl⟩; rcases h₂ with ⟨k₂, s₂, m₂, rfl⟩
    exact ⟨k₁ + k₂, Fin.append s₁ s₂, Fin.append m₁ m₂, by
      rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]⟩

private lemma rid_mul_eq {S : Type*} [CommSemiring S] [Algebra A S] (u v : S ⊗[A] A) :
    TensorProduct.rid A S (u * v) = TensorProduct.rid A S u * TensorProduct.rid A S v := by
  induction u using TensorProduct.inductionOn with
  | tmul p a =>
    induction v using TensorProduct.inductionOn with
    | tmul q c =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.rid_tmul, Algebra.smul_def,
        map_mul]; ring
    | add _ _ h₁ h₂ => simp [mul_add, h₁, h₂]
  | add _ _ h₁ h₂ => simp [add_mul, h₁, h₂]

private lemma rTensor_mul_eq {S S' : Type*} [CommSemiring S] [Algebra A S]
    [CommSemiring S'] [Algebra A S'] {R : Type*} [Ring R] [Algebra A R]
    (φ : S →ₐ[A] S') (u v : S ⊗[A] R) :
    φ.toLinearMap.rTensor R (u * v) =
      φ.toLinearMap.rTensor R u * φ.toLinearMap.rTensor R v := by
  induction u using TensorProduct.inductionOn with
  | tmul p r =>
    induction v using TensorProduct.inductionOn with
    | tmul q s => simp [Algebra.TensorProduct.tmul_mul_tmul, map_mul]
    | add _ _ h₁ h₂ => simp [mul_add, map_add, h₁, h₂]
  | add _ _ h₁ h₂ => simp [add_mul, map_add, h₁, h₂]

private lemma rTensor_one_eq {S S' : Type*} [CommSemiring S] [Algebra A S]
    [CommSemiring S'] [Algebra A S'] {R : Type*} [Ring R] [Algebra A R] (φ : S →ₐ[A] S') :
    φ.toLinearMap.rTensor R (1 : S ⊗[A] R) = 1 := by
  change φ.toLinearMap.rTensor R ((1 : S) ⊗ₜ[A] (1 : R)) = (1 : S') ⊗ₜ[A] (1 : R); simp

private lemma isMultiplicative_of_mvPoly {R : Type v} [Ring R] [Algebra A R] (f : R →ₚₗ[A] A)
    (h1 : TensorProduct.rid A (MvPolynomial (Fin 0) A) (f.toFun _ 1) = 1)
    (hmul : ∀ (n : ℕ) (x y : MvPolynomial (Fin n) A ⊗[A] R),
      TensorProduct.rid A _ (f.toFun _ (x * y)) =
        TensorProduct.rid A _ (f.toFun _ x) * TensorProduct.rid A _ (f.toFun _ y)) :
    f.IsMultiplicative := by
  refine ⟨fun B _ _ ↦ ?_, fun {B _ _} x y ↦ ?_⟩
  · have h0 : f.toFun (MvPolynomial (Fin 0) A) 1 = 1 := by
      apply (TensorProduct.rid A (MvPolynomial (Fin 0) A)).injective; rw [h1]
      change (1 : MvPolynomial (Fin 0) A) = TensorProduct.rid A _ ((1 : _) ⊗ₜ[A] (1 : A)); simp
    let φ : MvPolynomial (Fin 0) A →ₐ[A] B := MvPolynomial.aeval Fin.elim0
    have hcp := PolynomialLaw.isCompat_apply (f := f) φ (1 : MvPolynomial (Fin 0) A ⊗[A] R)
    rw [rTensor_one_eq, h0, rTensor_one_eq] at hcp; rw [PolynomialLaw.toFun'_eq_toFun, ← hcp]
  · rcases exists_fin_sum_tmul x with ⟨k₁, b₁, m₁, rfl⟩
    rcases exists_fin_sum_tmul y with ⟨k₂, b₂, m₂, rfl⟩
    let P := MvPolynomial (Fin (k₁ + k₂)) A
    let φ : P →ₐ[A] B := MvPolynomial.aeval (Fin.append b₁ b₂)
    let x₀ : P ⊗[A] R := ∑ i : Fin k₁, MvPolynomial.X (Fin.castAdd k₂ i) ⊗ₜ[A] m₁ i
    let y₀ : P ⊗[A] R := ∑ j : Fin k₂, MvPolynomial.X (Fin.natAdd k₁ j) ⊗ₜ[A] m₂ j
    have hx : φ.toLinearMap.rTensor _ x₀ = ∑ i : Fin k₁, b₁ i ⊗ₜ[A] m₁ i := by
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, MvPolynomial.aeval_X, Fin.append_left]
    have hy : φ.toLinearMap.rTensor _ y₀ = ∑ j : Fin k₂, b₂ j ⊗ₜ[A] m₂ j := by
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, MvPolynomial.aeval_X, Fin.append_right]
    have hmulP : f.toFun P (x₀ * y₀) = f.toFun P x₀ * f.toFun P y₀ :=
      (TensorProduct.rid A P).injective ((hmul _ x₀ y₀).trans (rid_mul_eq _ _).symm)
    rw [PolynomialLaw.toFun'_eq_toFun, ← hx, ← hy, ← rTensor_mul_eq φ x₀ y₀,
      ← PolynomialLaw.isCompat_apply (f := f) φ (x₀ * y₀), hmulP, rTensor_mul_eq,
      PolynomialLaw.isCompat_apply (f := f) φ x₀, PolynomialLaw.isCompat_apply (f := f) φ y₀]

private lemma rid_rTensor_eq {S S' : Type*} [CommSemiring S] [Algebra A S]
    [CommSemiring S'] [Algebra A S'] (φ : S →ₐ[A] S') (w : S ⊗[A] A) :
    TensorProduct.rid A S' (φ.toLinearMap.rTensor A w) = φ (TensorProduct.rid A S w) := by
  induction w using TensorProduct.inductionOn with
  | tmul s a =>
    simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.rid_tmul,
      Algebra.smul_def, map_mul, AlgHom.commutes]
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

private lemma rid_smul_eq {S : Type*} [CommSemiring S] [Algebra A S] (s : S) (w : S ⊗[A] A) :
    TensorProduct.rid A S (s • w) = s * TensorProduct.rid A S w := by
  induction w using TensorProduct.inductionOn with
  | tmul t a =>
    change TensorProduct.rid A S ((s * t) ⊗ₜ[A] a) = _
    simp only [TensorProduct.rid_tmul, Algebra.smul_def]; ring
  | add _ _ h₁ h₂ => simp [smul_add, map_add, mul_add, h₁, h₂]

private lemma geom_inv_nilp {T R : Type*} [CommRing T] [Ring R] [Algebra T R]
    {N : ℕ} {t : T} (htN : t ^ N = 0) (w : R) :
    (1 - t • w) * (∑ k ∈ Finset.range N, t ^ k • w ^ k) = 1 ∧
      (∑ k ∈ Finset.range N, t ^ k • w ^ k) * (1 - t • w) = 1 := by
  have hgeo : ∀ m : ℕ, (1 - t • w) * (∑ k ∈ Finset.range m, (t • w) ^ k) = 1 - (t • w) ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']; abel
  have hgeo' : ∀ m : ℕ, (∑ k ∈ Finset.range m, (t • w) ^ k) * (1 - t • w) = 1 - (t • w) ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]; abel
  have hpow : ∀ k, (t • w) ^ k = t ^ k • w ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih, smul_mul_smul_comm]
  have h0 : (t • w) ^ N = 0 := by rw [hpow, htN, zero_smul]
  simp_rw [← hpow]
  exact ⟨(hgeo N).trans (by rw [h0, sub_zero]), (hgeo' N).trans (by rw [h0, sub_zero])⟩

private lemma idem_comm_geom_sum {T R : Type*} [CommRing T] [Ring R] [Algebra T R]
    {e x : R} (he : e * e = e) (N : ℕ) (t : T) :
    e * (∑ k ∈ Finset.range N, t ^ k • (e * x * e) ^ k) =
      (∑ k ∈ Finset.range N, t ^ k • (e * x * e) ^ k) * e := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc]; congr 1
  cases k with
  | zero => simp
  | succ k =>
    rw [show e * (e * x * e) ^ (k + 1) = (e * x * e) ^ (k + 1) by
        rw [pow_succ', ← mul_assoc, ← mul_assoc, ← mul_assoc, he],
      show (e * x * e) ^ (k + 1) * e = (e * x * e) ^ (k + 1) by
        rw [pow_succ, mul_assoc, mul_assoc (e * x), he]]

private lemma poly_coeff_of_laurent_shift {S : Type*} [CommRing S] (p q : Polynomial S) (n : ℕ)
    (h : p.toLaurent = LaurentPolynomial.T (n : ℤ) *
      Polynomial.aeval (LaurentPolynomial.T (-1) : LaurentPolynomial S) q) :
    p.coeff n = q.eval 0 := by
  have hc := congrArg (fun f : LaurentPolynomial S ↦ f.coeff (n : ℤ)) h
  rw [LaurentPolynomial.coeff_T_mul, sub_self] at hc
  have hL : p.toLaurent.coeff (n : ℤ) = p.coeff n := by
    change p.toLaurent.coeff (Nat.castEmbedding n) = p.coeff n
    rw [LaurentPolynomial.coeff_toLaurent]
    exact Finsupp.mapDomain_apply' Set.univ p.coeff (Set.subset_univ _)
      Nat.castEmbedding.injective.injOn (Set.mem_univ n)
  rw [hL] at hc; rw [hc]
  clear h hc hL p n
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ =>
    rw [map_add, Polynomial.eval_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂]
  | monomial k c =>
    simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial]
    have hT : (LaurentPolynomial.T (-1) : LaurentPolynomial S) ^ k =
        LaurentPolynomial.T (-(k : ℤ)) := by
      rw [LaurentPolynomial.T_pow]; congr 1; ring
    rw [hT, ← LaurentPolynomial.C_eq_algebraMap, LaurentPolynomial.coeff_C_mul]
    have hcT : (LaurentPolynomial.T (-(k : ℤ)) : LaurentPolynomial S).coeff 0 =
        if k = 0 then 1 else 0 := by
      rw [show (LaurentPolynomial.T (-(k : ℤ)) : LaurentPolynomial S) =
          LaurentPolynomial.T (-(k : ℤ)) * 1 by rw [mul_one], LaurentPolynomial.coeff_T_mul,
        LaurentPolynomial.coeff_one]; simp
    rw [hcT]; cases k <;> simp

private lemma coeff_eq_of_mk_eq_mod_X_pow {S : Type*} [CommRing S] {N k : ℕ} (hk : k < N)
    {p q : Polynomial S}
    (h : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial S) ^ N}) p =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial S) ^ N}) q) :
    p.coeff k = q.coeff k := by
  rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h) with ⟨g, hg⟩
  have hc := congrArg (fun f : Polynomial S ↦ f.coeff k) hg
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega)] at hc
  exact sub_eq_zero.mp hc

end InternalHelpers

/-! ### 2. Modular Components of the Reducibility Ideal Theorem -/

section ReducibilityProofSteps

variable {A : Type u} [CommRing A] {R : Type v} [Ring R] [Algebra A R] {r : ℕ} {d : Fin r → ℕ}

/-- Forward direction of Proposition 1.5.1: reducibility along `P` modulo `I` forces
`E.partitionTraceIdeal hd P ≤ I`. -/
private lemma partitionTraceIdeal_le_of_isReducibleAlong
    (D : PolynomialLaw.DeterminantLaw A R (∑ i : Fin r, d i))
    (E : GMAStructure A R d) (hd : ∀ i, 0 < d i)
    (P : Fin r → Bool) (I : Ideal A)
    (hred : IsReducibleAlong D E P I) :
    E.partitionTraceIdeal hd P ≤ I := by
  classical
  rcases (isReducibleAlong_iff D E P I).mp hred with ⟨D₁, _, _, hD₁, _⟩
  let B := A ⧸ I
  let R_B := B ⊗[A] R
  rw [GMAStructure.partitionTraceIdeal_le_iff]
  intro i j hij
  suffices hdir : ∀ (i₀ j₀ : Fin r), P i₀ = true → P j₀ = false → E.traceIdeal hd i₀ j₀ ≤ I by
    cases hPi : P i <;> cases hPj : P j
    · exact absurd (hPi.trans hPj.symm) hij
    · rw [E.traceIdeal_symm hd i j]; exact hdir j i hPj hPi
    · exact hdir i j hPi hPj
    · exact absurd (hPi.trans hPj.symm) hij
  intro i₀ j₀ hi₀ hj₀
  rw [E.traceIdeal_eq_span hd i₀ j₀, Ideal.span_le]
  rintro a ⟨x, y, rfl⟩
  let a₀ := E.diagBlockEquiv hd i₀ (E.structMap hd i₀ j₀ i₀ (x ⊗ₜ[A] y))
  have hxy : x.1 * y.1 = a₀ • E.rankOneIdem hd i₀ := by
    have h := congrArg Subtype.val ((E.diagBlockEquiv hd i₀).symm_apply_apply
      (E.structMap hd i₀ j₀ i₀ (x ⊗ₜ[A] y)))
    rw [E.val_diagBlockEquiv_symm, E.val_structMap_tmul] at h; exact h.symm
  have hyx : y.1 * x.1 = a₀ • E.rankOneIdem hd j₀ := by
    have hcomm : E.diagBlockEquiv hd j₀ (E.structMap hd j₀ i₀ j₀ (y ⊗ₜ[A] x)) = a₀ :=
      (E.structMap_comm_diag hd i₀ j₀ x y).symm
    have h := congrArg Subtype.val ((E.diagBlockEquiv hd j₀).symm_apply_apply
      (E.structMap hd j₀ i₀ j₀ (y ⊗ₜ[A] x)))
    rw [hcomm, E.val_diagBlockEquiv_symm, E.val_structMap_tmul] at h; exact h.symm
  let xP : Polynomial B ⊗[B] R_B := Polynomial.X ⊗ₜ[B] ((1 : B) ⊗ₜ[A] x.1)
  let yP : Polynomial B ⊗[B] R_B := Polynomial.X ⊗ₜ[B] ((1 : B) ⊗ₜ[A] y.1)
  let ei : Polynomial B ⊗[B] R_B := (1 : Polynomial B) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] E.idem i₀)
  let ej : Polynomial B ⊗[B] R_B := (1 : Polynomial B) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] E.idem j₀)
  have hne : i₀ ≠ j₀ := fun h ↦ by rw [h, hj₀] at hi₀; cases hi₀
  have hxx : x.1 * x.1 = 0 := by
    have hx := (E.mem_blockModule_iff hd i₀ j₀ x.1).mp x.2
    calc x.1 * x.1
        = (E.rankOneIdem hd i₀ * x.1 * E.rankOneIdem hd j₀) *
            (E.rankOneIdem hd i₀ * x.1 * E.rankOneIdem hd j₀) := by rw [hx]
      _ = E.rankOneIdem hd i₀ * x.1 * (E.rankOneIdem hd j₀ * E.rankOneIdem hd i₀) *
            x.1 * E.rankOneIdem hd j₀ := by simp only [mul_assoc]
      _ = 0 := by rw [E.rankOneIdem_mul_of_ne hd hne.symm]; simp
  have hyy : y.1 * y.1 = 0 := by
    have hy := (E.mem_blockModule_iff hd j₀ i₀ y.1).mp y.2
    calc y.1 * y.1
        = (E.rankOneIdem hd j₀ * y.1 * E.rankOneIdem hd i₀) *
            (E.rankOneIdem hd j₀ * y.1 * E.rankOneIdem hd i₀) := by rw [hy]
      _ = E.rankOneIdem hd j₀ * y.1 * (E.rankOneIdem hd i₀ * E.rankOneIdem hd j₀) *
            y.1 * E.rankOneIdem hd i₀ := by simp only [mul_assoc]
      _ = 0 := by rw [E.rankOneIdem_mul_of_ne hd hne]; simp
  have hxP2 : xP * xP = 0 := by
    simp only [xP, R_B, Algebra.TensorProduct.tmul_mul_tmul, hxx, TensorProduct.tmul_zero]
  have hyP2 : yP * yP = 0 := by
    simp only [yP, R_B, Algebra.TensorProduct.tmul_mul_tmul, hyy, TensorProduct.tmul_zero]
  have hf1 : (1 + yP) * (1 - yP * xP) * (1 + xP) = 1 + xP + yP := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_assoc, ← mul_assoc yP yP,
      hyP2, hxP2, mul_zero, zero_mul]; abel
  have hf2 : (1 + xP) * (1 - xP * yP) * (1 + yP) = 1 + xP + yP := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_assoc, ← mul_assoc xP xP,
      hxP2, hyP2, mul_zero, zero_mul]; abel
  have hei2 : ei * ei = ei := by
    simp [ei, R_B, Algebra.TensorProduct.tmul_mul_tmul, (E.completeOrthogonal.idem i₀).eq]
  have hej2 : ej * ej = ej := by
    simp [ej, R_B, Algebra.TensorProduct.tmul_mul_tmul, (E.completeOrthogonal.idem j₀).eq]
  have hD1x : D₁.eval (Polynomial B) (1 + xP) = 1 := by
    apply eval_one_add_offDiag_eq_one D₁ (Polynomial B) hei2
    · simp only [ei, xP, R_B, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      congr 2; have hx := (E.mem_blockModule_iff hd i₀ j₀ x.1).mp x.2
      rw [← hx, ← mul_assoc, ← mul_assoc, E.rankOneIdem_def, E.idem_mul_matrixUnit]
    · simp only [xP, ei, R_B, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      have hx := (E.mem_blockModule_iff hd i₀ j₀ x.1).mp x.2
      have h0 : x.1 * E.idem i₀ = 0 := by
        rw [← hx, mul_assoc, E.rankOneIdem_def hd j₀, ← E.matrixUnit_mul_idem j₀,
          mul_assoc (E.matrixUnit j₀ _ _), E.completeOrthogonal.ortho hne.symm, mul_zero,
          mul_zero]
      rw [h0, TensorProduct.tmul_zero, TensorProduct.tmul_zero]
  have hD1y : D₁.eval (Polynomial B) (1 + yP) = 1 := by
    apply eval_one_add_offDiag_eq_one D₁ (Polynomial B) hej2
    · simp only [ej, yP, R_B, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      congr 2; have hy := (E.mem_blockModule_iff hd j₀ i₀ y.1).mp y.2
      rw [← hy, ← mul_assoc, ← mul_assoc, E.rankOneIdem_def, E.idem_mul_matrixUnit]
    · simp only [yP, ej, R_B, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      have hy := (E.mem_blockModule_iff hd j₀ i₀ y.1).mp y.2
      have h0 : y.1 * E.idem j₀ = 0 := by
        rw [← hy, mul_assoc, E.rankOneIdem_def hd i₀, ← E.matrixUnit_mul_idem i₀,
          mul_assoc (E.matrixUnit i₀ _ _), E.completeOrthogonal.ortho hne, mul_zero, mul_zero]
      rw [h0, TensorProduct.tmul_zero, TensorProduct.tmul_zero]
  have heq : D₁.eval (Polynomial B) (1 - yP * xP) = D₁.eval (Polynomial B) (1 - xP * yP) := by
    have h1 := congrArg (D₁.eval (Polynomial B)) (hf1.trans hf2.symm)
    simp only [D₁.eval_mul, hD1x, hD1y, one_mul, mul_one] at h1; exact h1
  have hdiag_eval : ∀ (k : Fin r),
      (E.diagEmbeddingBaseChange B).toLinearMap.baseChange (Polynomial B)
        (1 + (-(Polynomial.X ^ 2 * Polynomial.C (algebraMap A B a₀))) ⊗ₜ[B]
          Pi.single k (Matrix.single ⟨0, hd k⟩ ⟨0, hd k⟩ (1 : B))) =
        1 - ((Polynomial.X : Polynomial B) ^ 2) ⊗ₜ[B]
          ((1 : B) ⊗ₜ[A] (a₀ • E.rankOneIdem hd k)) := fun k ↦ by
    rw [map_add, LinearMap.baseChange_tmul, AlgHom.toLinearMap_apply, sub_eq_add_neg]
    have h1 : (E.diagEmbeddingBaseChange B).toLinearMap.baseChange (Polynomial B) 1 = 1 := by
      change (1 : Polynomial B) ⊗ₜ[B] E.diagEmbeddingBaseChange B 1 = 1; rw [map_one]; rfl
    rw [h1]; congr 1
    rw [GMAStructure.diagEmbeddingBaseChange_single_matrixSingle, ← E.rankOneIdem_def hd k,
      ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, ← Polynomial.algebraMap_eq,
      mul_comm (Polynomial.X ^ 2), ← Algebra.smul_def, TensorProduct.neg_tmul,
      TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hLHS : D₁.eval (Polynomial B) (1 - yP * xP) = 1 := by
    have h1 : 1 - yP * xP =
        1 - ((Polynomial.X : Polynomial B) ^ 2) ⊗ₜ[B]
          ((1 : B) ⊗ₜ[A] (a₀ • E.rankOneIdem hd j₀)) := by
      simp only [xP, yP, R_B, Algebra.TensorProduct.tmul_mul_tmul, one_mul, sq, hyx]
    rw [h1, ← hdiag_eval j₀, ← D₁.eval_compAlgHom, hD₁, eval_diagDetLawPart_one_add_single]
    simp [hj₀]
  have hRHS : D₁.eval (Polynomial B) (1 - xP * yP) =
      1 - Polynomial.X ^ 2 * Polynomial.C (algebraMap A B a₀) := by
    have h1 : 1 - xP * yP =
        1 - ((Polynomial.X : Polynomial B) ^ 2) ⊗ₜ[B]
          ((1 : B) ⊗ₜ[A] (a₀ • E.rankOneIdem hd i₀)) := by
      simp only [xP, yP, R_B, Algebra.TensorProduct.tmul_mul_tmul, one_mul, sq, hxy]
    rw [h1, ← hdiag_eval i₀, ← D₁.eval_compAlgHom, hD₁, eval_diagDetLawPart_one_add_single]
    simp [hi₀, sub_eq_add_neg]
  rw [hLHS, hRHS] at heq
  have hc2 := congrArg (fun p : Polynomial B ↦ p.coeff 2) heq
  simp only [Polynomial.coeff_one, OfNat.ofNat_ne_zero, ↓reduceIte, Polynomial.coeff_sub,
    Polynomial.coeff_X_pow_mul', le_refl, tsub_self, Polynomial.coeff_C_zero, zero_sub] at hc2
  exact Ideal.Quotient.eq_zero_iff_mem.mp (neg_eq_zero.mp hc2.symm)

/-- Partition idempotent `e_b = ∑_{P i = b} (1 ⊗ e_i)` in `B ⊗[A] R`. -/
private def partIdem (E : GMAStructure A R d) (P : Fin r → Bool)
    (B : Type w) [CommRing B] [Algebra A B] (b : Bool) : B ⊗[A] R :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ P i = b), (1 : B) ⊗ₜ[A] E.idem i

private lemma partIdem_mul_self (E : GMAStructure A R d) (P : Fin r → Bool)
    (B : Type w) [CommRing B] [Algebra A B] (b : Bool) :
    partIdem E P B b * partIdem E P B b = partIdem E P B b := by
  dsimp only [partIdem]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hji ↦ by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, E.completeOrthogonal.ortho hji.symm,
        TensorProduct.tmul_zero])
    (fun h ↦ absurd hi h), Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    (E.completeOrthogonal.idem i).eq]

private lemma partIdem_mul_not (E : GMAStructure A R d) (P : Fin r → Bool)
    (B : Type w) [CommRing B] [Algebra A B] (b : Bool) :
    partIdem E P B b * partIdem E P B (!b) = 0 := by
  dsimp only [partIdem]
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hij : i ≠ j := fun h ↦ by
    have h1 := (Finset.mem_filter.mp hi).2; have h2 := (Finset.mem_filter.mp hj).2
    rw [h] at h1; rw [h1] at h2; cases b <;> simp at h2
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, E.completeOrthogonal.ortho hij,
    TensorProduct.tmul_zero]

private lemma partIdem_add_not (E : GMAStructure A R d) (P : Fin r → Bool)
    (B : Type w) [CommRing B] [Algebra A B] (b : Bool) :
    partIdem E P B b + partIdem E P B (!b) = 1 := by
  have hflt : Finset.univ.filter (fun i : Fin r ↦ P i = !b) =
      Finset.univ.filter (fun i : Fin r ↦ ¬ P i = b) := by
    ext i; cases P i <;> cases b <;> simp
  dsimp only [partIdem]
  rw [hflt, Finset.sum_filter_add_sum_filter_not, ← TensorProduct.tmul_sum,
    E.completeOrthogonal.complete]; rfl

/-- The affine cut polynomial law `x ↦ e_b * x * e_b + e_{!b}` on `B ⊗[A] R`. -/
private def partCutAff (E : GMAStructure A R d) (P : Fin r → Bool)
    (B : Type w) [CommRing B] [Algebra A B] (b : Bool) :
    (B ⊗[A] R) →ₚₗ[B] (B ⊗[A] R) where
  toFun' S _ _ x :=
    ((1 : S) ⊗ₜ[B] partIdem E P B b) * x * ((1 : S) ⊗ₜ[B] partIdem E P B b) +
      (1 : S) ⊗ₜ[B] partIdem E P B (!b)
  isCompat' {S _ _ S' _ _} φ := by
    ext x
    simp only [Function.comp_apply, map_add, rTensor_mul_eq, LinearMap.rTensor_tmul,
      AlgHom.toLinearMap_apply, map_one]

/-- The candidate partial polynomial law `D_B(e_b * x * e_b + e_{!b})` on `B ⊗[A] R`. -/
private def partCutPolyLaw (D : PolynomialLaw.DeterminantLaw A R (∑ i : Fin r, d i))
    (E : GMAStructure A R d) (P : Fin r → Bool)
    (B : Type w) [CommRing B] [Algebra A B] (b : Bool) :
    (B ⊗[A] R) →ₚₗ[B] B :=
  (D.baseChange B).toPolynomialLaw.comp (partCutAff E P B b)

private lemma eval_partCutPolyLaw (D : PolynomialLaw.DeterminantLaw A R (∑ i : Fin r, d i))
    (E : GMAStructure A R d) (P : Fin r → Bool)
    (B : Type w) [CommRing B] [Algebra A B] (b : Bool)
    (S : Type*) [CommRing S] [Algebra B S] (x : S ⊗[B] (B ⊗[A] R)) :
    TensorProduct.rid B S ((partCutPolyLaw D E P B b).toFun S x) =
      (D.baseChange B).eval S
        (((1 : S) ⊗ₜ[B] partIdem E P B b) * x * ((1 : S) ⊗ₜ[B] partIdem E P B b) +
          (1 : S) ⊗ₜ[B] partIdem E P B (!b)) := by
  rcases exists_fin_sum_tmul x with ⟨k, s, m, rfl⟩
  let φ : MvPolynomial (Fin k) B →ₐ[B] S := MvPolynomial.aeval s
  let x₀ : MvPolynomial (Fin k) B ⊗[B] (B ⊗[A] R) := ∑ i : Fin k, MvPolynomial.X i ⊗ₜ[B] m i
  have hx : φ.toLinearMap.rTensor (B ⊗[A] R) x₀ = ∑ i : Fin k, s i ⊗ₜ[B] m i := by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [φ, LinearMap.rTensor_tmul]
  rw [← hx, ← PolynomialLaw.isCompat_apply (f := partCutPolyLaw D E P B b) φ x₀, rid_rTensor_eq,
    ← PolynomialLaw.toFun'_eq_toFun, partCutPolyLaw, PolynomialLaw.comp_toFun', Function.comp_apply,
    PolynomialLaw.toFun'_eq_toFun, ← PolynomialLaw.DeterminantLaw.eval_def,
    (D.baseChange B).eval_isCompat φ]
  change (D.baseChange B).eval S (φ.toLinearMap.rTensor (B ⊗[A] R)
      (((1 : MvPolynomial (Fin k) B) ⊗ₜ[B] partIdem E P B b) * x₀ *
        ((1 : MvPolynomial (Fin k) B) ⊗ₜ[B] partIdem E P B b) +
      (1 : MvPolynomial (Fin k) B) ⊗ₜ[B] partIdem E P B (!b))) = _
  simp [map_add, rTensor_mul_eq, LinearMap.rTensor_tmul]

private lemma eval_baseChange_scale_part (D : PolynomialLaw.DeterminantLaw A R (∑ i : Fin r, d i))
    (E : GMAStructure A R d) (hD : IsCompatibleDetLaw D E) (P : Fin r → Bool)
    (B : Type w) [CommRing B] [Algebra A B] (b : Bool)
    (S : Type*) [CommRing S] [Algebra B S] (s : S) :
    (D.baseChange B).eval S
        (s • ((1 : S) ⊗ₜ[B] partIdem E P B b) + (1 : S) ⊗ₜ[B] partIdem E P B (!b)) =
      s ^ partitionDeg d P b := by
  let _ : Algebra A S := RingHom.toAlgebra ((algebraMap B S).comp (algebraMap A B))
  have _ : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  rw [PolynomialLaw.DeterminantLaw.eval_baseChange]
  have harg : TensorProduct.AlgebraTensorModule.cancelBaseChange A B S S R
      (s • ((1 : S) ⊗ₜ[B] partIdem E P B b) + (1 : S) ⊗ₜ[B] partIdem E P B (!b)) =
      s • (∑ i ∈ Finset.univ.filter (fun i ↦ P i = b), (1 : S) ⊗ₜ[A] E.idem i) +
        (∑ j ∈ Finset.univ.filter (fun j ↦ P j = !b), (1 : S) ⊗ₜ[A] E.idem j) := by
    simp only [partIdem, TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.tmul_sum,
      map_add, map_sum, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul,
      Finset.smul_sum]
  rw [harg]
  exact eval_diagDetLaw_scale_part E hD P b S s

private lemma partCutPolyLaw_isHomogeneous
    (D : PolynomialLaw.DeterminantLaw A R (∑ i : Fin r, d i))
    (E : GMAStructure A R d) (hD : IsCompatibleDetLaw D E) (P : Fin r → Bool)
    (B : Type w) [CommRing B] [Algebra A B] (b : Bool) :
    (partCutPolyLaw D E P B b).IsHomogeneousOfDegree (partitionDeg d P b) := by
  rw [PolynomialLaw.isHomogeneousOfDegree_iff]
  intro S _ _ s x
  rcases exists_fin_sum_tmul x with ⟨k, c, m, rfl⟩
  let Q := MvPolynomial (Fin (k + 1)) B
  let φ : Q →ₐ[B] S := MvPolynomial.aeval (Fin.cons s c)
  let x₀ : Q ⊗[B] (B ⊗[A] R) := ∑ i : Fin k, MvPolynomial.X i.succ ⊗ₜ[B] m i
  have hx : φ.toLinearMap.rTensor (B ⊗[A] R) x₀ = ∑ i : Fin k, c i ⊗ₜ[B] m i := by
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, MvPolynomial.aeval_X, Fin.cons_succ]
  have hsx : φ.toLinearMap.rTensor (B ⊗[A] R) ((MvPolynomial.X 0 : Q) • x₀) =
      s • ∑ i : Fin k, c i ⊗ₜ[B] m i := by
    dsimp only [x₀]
    rw [Finset.smul_sum, Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TensorProduct.smul_tmul', smul_eq_mul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      map_mul, TensorProduct.smul_tmul', smul_eq_mul]
    dsimp only [φ]
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, Fin.cons_zero, Fin.cons_succ]
  have hQ : (partCutPolyLaw D E P B b).toFun Q ((MvPolynomial.X 0 : Q) • x₀) =
      (MvPolynomial.X 0 : Q) ^ partitionDeg d P b • (partCutPolyLaw D E P B b).toFun Q x₀ := by
    apply (TensorProduct.rid B Q).injective
    rw [rid_smul_eq (A := B) (S := Q), eval_partCutPolyLaw, eval_partCutPolyLaw]
    have hf : ((1 : Q) ⊗ₜ[B] partIdem E P B b) * ((MvPolynomial.X 0 : Q) • x₀) *
          ((1 : Q) ⊗ₜ[B] partIdem E P B b) + (1 : Q) ⊗ₜ[B] partIdem E P B (!b) =
        ((MvPolynomial.X 0 : Q) • ((1 : Q) ⊗ₜ[B] partIdem E P B b) +
            (1 : Q) ⊗ₜ[B] partIdem E P B (!b)) *
          (((1 : Q) ⊗ₜ[B] partIdem E P B b) * x₀ * ((1 : Q) ⊗ₜ[B] partIdem E P B b) +
            (1 : Q) ⊗ₜ[B] partIdem E P B (!b)) := by
      have ho1 : ((1 : Q) ⊗ₜ[B] partIdem E P B b) * ((1 : Q) ⊗ₜ[B] partIdem E P B (!b)) = 0 := by
        simp [Algebra.TensorProduct.tmul_mul_tmul, partIdem_mul_not]
      have ho2 : ((1 : Q) ⊗ₜ[B] partIdem E P B (!b)) * ((1 : Q) ⊗ₜ[B] partIdem E P B b) = 0 := by
        have := partIdem_mul_not E P B (!b); simp only [Bool.not_not] at this
        simp [Algebra.TensorProduct.tmul_mul_tmul, this]
      have hi1 : ((1 : Q) ⊗ₜ[B] partIdem E P B b) * ((1 : Q) ⊗ₜ[B] partIdem E P B b) =
          (1 : Q) ⊗ₜ[B] partIdem E P B b := by
        simp [Algebra.TensorProduct.tmul_mul_tmul, partIdem_mul_self]
      have hi2 : ((1 : Q) ⊗ₜ[B] partIdem E P B (!b)) * ((1 : Q) ⊗ₜ[B] partIdem E P B (!b)) =
          (1 : Q) ⊗ₜ[B] partIdem E P B (!b) := by
        simp [Algebra.TensorProduct.tmul_mul_tmul, partIdem_mul_self]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ← mul_assoc, ho1, ho2,
        hi1, hi2, smul_zero, add_zero, zero_add]
    rw [hf, (D.baseChange B).eval_mul, eval_baseChange_scale_part D E hD P B b]
  simp only [PolynomialLaw.toFun'_eq_toFun]
  rw [← hsx, ← PolynomialLaw.isCompat_apply (f := partCutPolyLaw D E P B b) φ
      ((MvPolynomial.X 0 : Q) • x₀), hQ]
  have hsm : ∀ (p : Q) (w : Q ⊗[B] B),
      φ.toLinearMap.rTensor B (p • w) = φ p • φ.toLinearMap.rTensor B w := fun p w ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul q a => simp [TensorProduct.smul_tmul', smul_eq_mul, map_mul]
    | add _ _ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
  rw [hsm, map_pow, MvPolynomial.aeval_X, Fin.cons_zero,
    PolynomialLaw.isCompat_apply (f := partCutPolyLaw D E P B b) φ x₀, hx]

/-- Abstract ring identity factoring the cut of a product via right inverses of diagonal cuts. -/
private lemma idempotent_block_mul_factor {R' : Type*} [Ring R']
    {eI eJ z₁ z₂ u₁ u₂ : R'}
    (heI2 : eI * eI = eI) (heJ2 : eJ * eJ = eJ)
    (ho1 : eI * eJ = 0) (ho2 : eJ * eI = 0) (heAdd : eI + eJ = 1)
    (hu₁ : (eI * z₁ * eI + eJ) * u₁ = 1) (hu₂ : (eI * z₂ * eI + eJ) * u₂ = 1) :
    eI * (z₁ * z₂) * eI + eJ =
      ((eI * z₁ * eI + eJ) * (eI * z₂ * eI + eJ)) *
        (1 + (eI * (u₂ * u₁ * (eI * z₁ * eJ)) * eJ) * (eJ * z₂ * eI)) := by
  let a₁ := eI * z₁ * eI + eJ
  let a₂ := eI * z₂ * eI + eJ
  have h12 : a₁ * a₂ = (eI * z₁ * eI) * (eI * z₂ * eI) + eJ := by
    simp only [a₁, a₂, add_mul, mul_add, mul_assoc, ho1, heJ2, mul_zero]
    rw [← mul_assoc eJ eI, ho2, zero_mul, zero_add, add_zero]
  have hsplit : eI * (z₁ * z₂) * eI + eJ =
      (eI * z₁ * eI) * (eI * z₂ * eI) + (eI * z₁ * eJ) * (eJ * z₂ * eI) + eJ := by
    have hz12 : eI * (z₁ * z₂) * eI = eI * z₁ * (eI + eJ) * z₂ * eI := by
      rw [heAdd, mul_one]; simp only [mul_assoc]
    rw [hz12]; simp only [mul_add, add_mul, mul_assoc]
    have h1 : eI * (z₁ * (eI * (z₂ * eI))) = eI * (z₁ * (eI * (eI * (z₂ * eI)))) := by
      rw [← mul_assoc eI eI, heI2]
    have h2 : eI * (z₁ * (eJ * (z₂ * eI))) = eI * (z₁ * (eJ * (eJ * (z₂ * eI)))) := by
      rw [← mul_assoc eJ eJ, heJ2]
    rw [h1, h2]
  have hu_comm : (a₁ * a₂) * (eI * (u₂ * u₁ * (eI * z₁ * eJ)) * eJ) = eI * z₁ * eJ := by
    have haeI : ∀ c : R', (eI * c * eI + eJ) * eI = eI * (eI * c * eI + eJ) := fun c ↦ by
      simp only [add_mul, mul_add, mul_assoc, heI2, ho1, ho2, add_zero]
      rw [← mul_assoc eI eI, heI2]
    have ha_u : (a₁ * a₂) * (u₂ * u₁) = 1 := by
      rw [mul_assoc a₁, ← mul_assoc a₂, hu₂, one_mul, hu₁]
    have hcomm12 : (a₁ * a₂) * eI = eI * (a₁ * a₂) := by
      rw [mul_assoc a₁ a₂ eI, haeI z₂, ← mul_assoc a₁ eI, haeI z₁, mul_assoc]
    calc (a₁ * a₂) * (eI * (u₂ * u₁ * (eI * z₁ * eJ)) * eJ)
        = ((a₁ * a₂) * eI) * (u₂ * u₁ * (eI * z₁ * eJ)) * eJ := by simp only [mul_assoc]
      _ = eI * ((a₁ * a₂) * (u₂ * u₁)) * (eI * z₁ * eJ) * eJ := by
          rw [hcomm12]; simp only [mul_assoc]
      _ = eI * (eI * z₁ * eJ) * eJ := by rw [ha_u, mul_one]
      _ = eI * z₁ * eJ := by simp only [← mul_assoc, heI2]; rw [mul_assoc, heJ2]
  rw [hsplit]
  change _ = (a₁ * a₂) * (1 + (eI * (u₂ * u₁ * (eI * z₁ * eJ)) * eJ) * (eJ * z₂ * eI))
  rw [mul_add, mul_one, ← mul_assoc (a₁ * a₂), hu_comm, h12]; abel

/-- Cross-partition unipotence invariance stated directly in terms of `partIdem`. -/
private lemma eval_one_add_cross_partIdem
    (E : GMAStructure A R d) (hd : ∀ i, 0 < d i)
    (D : PolynomialLaw.DeterminantLaw A R (∑ i : Fin r, d i))
    (P : Fin r → Bool) {I : Ideal A} (hI : E.partitionTraceIdeal hd P ≤ I) (b : Bool)
    (T : Type*) [CommRing T] [Algebra (A ⧸ I) T]
    (u v : T ⊗[A ⧸ I] ((A ⧸ I) ⊗[A] R)) :
    (D.baseChange (A ⧸ I)).eval T
      (1 + (((1 : T) ⊗ₜ[A ⧸ I] partIdem E P (A ⧸ I) b) * u *
              ((1 : T) ⊗ₜ[A ⧸ I] partIdem E P (A ⧸ I) (!b))) *
           (((1 : T) ⊗ₜ[A ⧸ I] partIdem E P (A ⧸ I) (!b)) * v *
              ((1 : T) ⊗ₜ[A ⧸ I] partIdem E P (A ⧸ I) b))) = 1 := by
  have heI : (1 : T) ⊗ₜ[A ⧸ I] partIdem E P (A ⧸ I) b =
      ∑ i ∈ Finset.univ.filter (fun i ↦ P i = b),
        (1 : T) ⊗ₜ[A ⧸ I] ((1 : A ⧸ I) ⊗ₜ[A] E.idem i) := by
    simp [partIdem, TensorProduct.tmul_sum]
  have heJ : (1 : T) ⊗ₜ[A ⧸ I] partIdem E P (A ⧸ I) (!b) =
      ∑ j ∈ Finset.univ.filter (fun j ↦ P j = !b),
        (1 : T) ⊗ₜ[A ⧸ I] ((1 : A ⧸ I) ⊗ₜ[A] E.idem j) := by
    simp [partIdem, TensorProduct.tmul_sum]
  rw [heI, heJ]
  exact eval_one_add_cross_eq_one E hd D P hI b T u v

/-- Multiplicativity of `partCutPolyLaw` on `1 - t • x` whenever `t ^ N = 0`. -/
private lemma partCutPolyLaw_eval_mul_one_sub_nilp
    (D : PolynomialLaw.DeterminantLaw A R (∑ i : Fin r, d i))
    (E : GMAStructure A R d) (hd : ∀ i, 0 < d i)
    (P : Fin r → Bool) {I : Ideal A} (hI : E.partitionTraceIdeal hd P ≤ I) (b : Bool)
    (T : Type*) [CommRing T] [Algebra (A ⧸ I) T]
    {N : ℕ} {t : T} (htN : t ^ N = 0)
    (xT yT : T ⊗[A ⧸ I] ((A ⧸ I) ⊗[A] R)) :
    let B := A ⧸ I; let D_B := D.baseChange B
    let eI : T ⊗[B] (B ⊗[A] R) := (1 : T) ⊗ₜ[B] partIdem E P B b
    let eJ : T ⊗[B] (B ⊗[A] R) := (1 : T) ⊗ₜ[B] partIdem E P B (!b)
    D_B.eval T (eI * ((1 - t • xT) * (1 - t • yT)) * eI + eJ) =
      D_B.eval T (eI * (1 - t • xT) * eI + eJ) * D_B.eval T (eI * (1 - t • yT) * eI + eJ) := by
  intro B D_B eI eJ
  have heI2 : eI * eI = eI := by
    simp [eI, Algebra.TensorProduct.tmul_mul_tmul, partIdem_mul_self]
  have heJ2 : eJ * eJ = eJ := by
    simp [eJ, Algebra.TensorProduct.tmul_mul_tmul, partIdem_mul_self]
  have ho1 : eI * eJ = 0 := by
    simp [eI, eJ, Algebra.TensorProduct.tmul_mul_tmul, partIdem_mul_not]
  have ho2 : eJ * eI = 0 := by
    have hnot := partIdem_mul_not E P B (!b); simp only [Bool.not_not] at hnot
    simp [eI, eJ, Algebra.TensorProduct.tmul_mul_tmul, hnot]
  have heAdd : eI + eJ = 1 := by
    dsimp only [eI, eJ]; rw [← TensorProduct.tmul_add, partIdem_add_not E P B b]; rfl
  let z₁ := 1 - t • xT; let z₂ := 1 - t • yT
  let a₁ := eI * z₁ * eI + eJ; let a₂ := eI * z₂ * eI + eJ
  have ha₁_eq : a₁ = 1 - t • (eI * xT * eI) := by
    simp only [a₁, z₁, mul_sub, sub_mul, mul_one, mul_smul_comm, smul_mul_assoc, heI2]
    rw [← heAdd]; abel
  have ha₂_eq : a₂ = 1 - t • (eI * yT * eI) := by
    simp only [a₂, z₂, mul_sub, sub_mul, mul_one, mul_smul_comm, smul_mul_assoc, heI2]
    rw [← heAdd]; abel
  obtain ⟨h1r, _⟩ := geom_inv_nilp htN (eI * xT * eI)
  obtain ⟨h2r, _⟩ := geom_inv_nilp htN (eI * yT * eI)
  let u₁ := ∑ k ∈ Finset.range N, t ^ k • (eI * xT * eI) ^ k
  let u₂ := ∑ k ∈ Finset.range N, t ^ k • (eI * yT * eI) ^ k
  have hcross := idempotent_block_mul_factor heI2 heJ2 ho1 ho2 heAdd
    (ha₁_eq ▸ h1r : a₁ * u₁ = 1) (ha₂_eq ▸ h2r : a₂ * u₂ = 1)
  change D_B.eval T (eI * (z₁ * z₂) * eI + eJ) = D_B.eval T a₁ * D_B.eval T a₂
  rw [hcross, D_B.eval_mul, D_B.eval_mul,
    eval_one_add_cross_partIdem E hd D P hI b T (u₂ * u₁ * (eI * z₁ * eJ)) z₂, mul_one]

/-- Multiplicativity of `partCutPolyLaw` modulo any ideal `I` containing `partitionTraceIdeal`. -/
private lemma partCutPolyLaw_isMultiplicative
    (D : PolynomialLaw.DeterminantLaw A R (∑ i : Fin r, d i))
    (E : GMAStructure A R d) (hd : ∀ i, 0 < d i) (hD : IsCompatibleDetLaw D E)
    (P : Fin r → Bool) {I : Ideal A} (hI : E.partitionTraceIdeal hd P ≤ I) (b : Bool) :
    (partCutPolyLaw D E P (A ⧸ I) b).IsMultiplicative := by
  let B := A ⧸ I
  let R_B := B ⊗[A] R
  let D_B := D.baseChange B
  let f := partCutPolyLaw D E P B b
  have hhom : f.IsHomogeneousOfDegree (partitionDeg d P b) :=
    partCutPolyLaw_isHomogeneous D E hD P B b
  refine isMultiplicative_of_mvPoly f ?_ fun n x y ↦ ?_
  · rw [eval_partCutPolyLaw D E P B b (MvPolynomial (Fin 0) B) 1]
    simp only [mul_one, Algebra.TensorProduct.tmul_mul_tmul, partIdem_mul_self,
      ← TensorProduct.tmul_add, partIdem_add_not]
    exact D_B.eval_one _
  · let S := MvPolynomial (Fin n) B
    let db := partitionDeg d P b
    let N := 2 * db + 1
    let J : Ideal (Polynomial S) := Ideal.span {(Polynomial.X : Polynomial S) ^ N}
    let T := Polynomial S ⧸ J
    let qT : Polynomial S →ₐ[B] T := (Ideal.Quotient.mkₐ S J).restrictScalars B
    let cS : S →ₐ[B] Polynomial S := (Polynomial.CAlgHom (R := S)).restrictScalars B
    let toL : Polynomial S →ₐ[B] LaurentPolynomial S :=
      (Polynomial.toLaurentAlg (R := S)).restrictScalars B
    let xP : Polynomial S ⊗[B] R_B := cS.toLinearMap.rTensor R_B x
    let yP : Polynomial S ⊗[B] R_B := cS.toLinearMap.rTensor R_B y
    let pL : Polynomial S := TensorProduct.rid B (Polynomial S)
      (f.toFun (Polynomial S)
        ((1 - (Polynomial.X : Polynomial S) • xP) * (1 - (Polynomial.X : Polynomial S) • yP)))
    let pR : Polynomial S :=
      TensorProduct.rid B (Polynomial S)
        (f.toFun (Polynomial S) (1 - (Polynomial.X : Polynomial S) • xP)) *
      TensorProduct.rid B (Polynomial S)
        (f.toFun (Polynomial S) (1 - (Polynomial.X : Polynomial S) • yP))
    have hmod : qT pL = qT pR := by
      let t : T := qT Polynomial.X
      let xT := qT.toLinearMap.rTensor R_B xP
      let yT := qT.toLinearMap.rTensor R_B yP
      let eI : T ⊗[B] R_B := (1 : T) ⊗ₜ[B] partIdem E P B b
      let eJ : T ⊗[B] R_B := (1 : T) ⊗ₜ[B] partIdem E P B (!b)
      have htN : t ^ N = 0 := by
        change Ideal.Quotient.mk J ((Polynomial.X : Polynomial S) ^ N) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      have hsm : ∀ w : Polynomial S ⊗[B] (B ⊗[A] R),
          qT.toLinearMap.rTensor (B ⊗[A] R) ((Polynomial.X : Polynomial S) • w) =
            t • qT.toLinearMap.rTensor (B ⊗[A] R) w := fun w ↦ by
        induction w using TensorProduct.inductionOn with
        | tmul p r => simp [TensorProduct.smul_tmul', smul_eq_mul, map_mul, t]
        | add _ _ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
      have hqL : qT pL = D_B.eval T (eI * ((1 - t • xT) * (1 - t • yT)) * eI + eJ) := by
        dsimp only [pL, f]
        rw [eval_partCutPolyLaw D E P B b (Polynomial S), D_B.eval_isCompat qT]
        simp only [map_add, map_sub, rTensor_mul_eq, rTensor_one_eq, LinearMap.rTensor_tmul,
          AlgHom.toLinearMap_apply, map_one, hsm]
        rfl
      have hqR : qT pR = D_B.eval T (eI * (1 - t • xT) * eI + eJ) *
          D_B.eval T (eI * (1 - t • yT) * eI + eJ) := by
        dsimp only [pR, f]
        rw [map_mul, eval_partCutPolyLaw D E P B b (Polynomial S),
          eval_partCutPolyLaw D E P B b (Polynomial S),
          D_B.eval_isCompat qT, D_B.eval_isCompat qT]
        simp only [map_add, map_sub, rTensor_mul_eq, rTensor_one_eq, LinearMap.rTensor_tmul,
          AlgHom.toLinearMap_apply, map_one, hsm]
        rfl
      rw [hqL, hqR]
      exact partCutPolyLaw_eval_mul_one_sub_nilp D E hd P hI b T htN xT yT
    have hc_eq : pL.coeff (2 * db) = pR.coeff (2 * db) :=
      coeff_eq_of_mk_eq_mod_X_pow (by omega : 2 * db < N) hmod
    let qL : Polynomial S := TensorProduct.rid B (Polynomial S)
      (f.toFun (Polynomial S)
        (((Polynomial.X : Polynomial S) • 1 - xP) * ((Polynomial.X : Polynomial S) • 1 - yP)))
    let qR : Polynomial S :=
      TensorProduct.rid B (Polynomial S)
        (f.toFun (Polynomial S) ((Polynomial.X : Polynomial S) • 1 - xP)) *
      TensorProduct.rid B (Polynomial S)
        (f.toFun (Polynomial S) ((Polynomial.X : Polynomial S) • 1 - yP))
    let invL : Polynomial S →ₐ[B] LaurentPolynomial S :=
      (Polynomial.aeval (LaurentPolynomial.T (-1) : LaurentPolynomial S)).restrictScalars B
    have hcomp_poly : ∀ (φ : Polynomial S →ₐ[B] LaurentPolynomial S) (z : Polynomial S ⊗[B] R_B),
        φ (TensorProduct.rid B (Polynomial S) (f.toFun (Polynomial S) z)) =
          TensorProduct.rid B (LaurentPolynomial S)
            (f.toFun (LaurentPolynomial S) (φ.toLinearMap.rTensor R_B z)) :=
      fun φ z ↦ by rw [← PolynomialLaw.isCompat_apply (f := f) φ z, rid_rTensor_eq]
    have htoL_smul : ∀ w : S ⊗[B] R_B,
        toL.toLinearMap.rTensor R_B ((Polynomial.X : Polynomial S) • cS.toLinearMap.rTensor R_B w) =
          (LaurentPolynomial.T 1 : LaurentPolynomial S) •
            (toL.comp cS).toLinearMap.rTensor R_B w := fun w ↦ by
      induction w using TensorProduct.inductionOn with
      | tmul s r =>
        change toL (Polynomial.X * Polynomial.C s) ⊗ₜ[B] r = _
        rw [map_mul, show toL Polynomial.X = LaurentPolynomial.T 1 from Polynomial.toLaurent_X]
        rfl
      | add _ _ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
    have hinv_smul : ∀ w : S ⊗[B] R_B,
        invL.toLinearMap.rTensor R_B (cS.toLinearMap.rTensor R_B w) =
          (toL.comp cS).toLinearMap.rTensor R_B w := fun w ↦ by
      induction w using TensorProduct.inductionOn with
      | tmul s r =>
        change invL (Polynomial.C s) ⊗ₜ[B] r = toL (Polynomial.C s) ⊗ₜ[B] r
        simp [invL, toL]
      | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    have hinv_X : invL.toLinearMap.rTensor R_B
        ((Polynomial.X : Polynomial S) • (1 : Polynomial S ⊗[B] R_B)) =
        (LaurentPolynomial.T (-1) : LaurentPolynomial S) • (1 : LaurentPolynomial S ⊗[B] R_B) := by
      change invL (Polynomial.X * 1) ⊗ₜ[B] (1 : R_B) =
        (LaurentPolynomial.T (-1) : LaurentPolynomial S) •
          ((1 : LaurentPolynomial S) ⊗ₜ[B] (1 : R_B))
      rw [mul_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      simp only [invL, AlgHom.coe_restrictScalars', Polynomial.aeval_X]
    have hhom_L : ∀ (s : LaurentPolynomial S) (z : LaurentPolynomial S ⊗[B] R_B),
        TensorProduct.rid B (LaurentPolynomial S) (f.toFun _ (s • z)) =
          s ^ db * TensorProduct.rid B (LaurentPolynomial S) (f.toFun _ z) := by
      intro s z
      rw [← PolynomialLaw.toFun'_eq_toFun, hhom.toFun'_smul, rid_smul_eq,
        PolynomialLaw.toFun'_eq_toFun]
    have hTT : (LaurentPolynomial.T 1 : LaurentPolynomial S) * LaurentPolynomial.T (-1) = 1 := by
      rw [← LaurentPolynomial.T_add]; simp
    have hlin_shift : ∀ w : S ⊗[B] R_B,
        toL.toLinearMap.rTensor R_B
            (1 - (Polynomial.X : Polynomial S) • cS.toLinearMap.rTensor R_B w) =
          (LaurentPolynomial.T 1 : LaurentPolynomial S) •
            invL.toLinearMap.rTensor R_B
              ((Polynomial.X : Polynomial S) • 1 - cS.toLinearMap.rTensor R_B w) := fun w ↦ by
      simp only [map_sub, rTensor_one_eq, htoL_smul, hinv_smul, hinv_X, smul_sub, smul_smul,
        hTT, one_smul]
    have hshiftL : pL.toLaurent = LaurentPolynomial.T ((2 * db : ℕ) : ℤ) * invL qL := by
      change toL pL = _
      rw [hcomp_poly toL, hcomp_poly invL]
      have hTpow : (LaurentPolynomial.T ((2 * db : ℕ) : ℤ) : LaurentPolynomial S) =
          ((LaurentPolynomial.T 1 : LaurentPolynomial S) ^ 2) ^ db := by
        rw [← pow_mul, LaurentPolynomial.T_pow]; congr 1; push_cast; ring
      rw [hTpow, ← hhom_L]
      congr 2
      simp only [xP, yP, rTensor_mul_eq, hlin_shift, sq, mul_smul, smul_mul_assoc, mul_smul_comm]
    have hshiftR : pR.toLaurent = LaurentPolynomial.T ((2 * db : ℕ) : ℤ) * invL qR := by
      change toL pR = _
      simp only [pR, qR, map_mul, hcomp_poly toL, hcomp_poly invL]
      have hTpow : (LaurentPolynomial.T ((2 * db : ℕ) : ℤ) : LaurentPolynomial S) =
          (LaurentPolynomial.T 1 : LaurentPolynomial S) ^ db *
            (LaurentPolynomial.T 1 : LaurentPolynomial S) ^ db := by
        rw [← pow_add, ← two_mul, LaurentPolynomial.T_pow]; congr 1; push_cast; ring
      rw [hTpow]
      have h1 : ∀ w : S ⊗[B] R_B,
          TensorProduct.rid B (LaurentPolynomial S) (f.toFun _
            (toL.toLinearMap.rTensor R_B
              (1 - (Polynomial.X : Polynomial S) • cS.toLinearMap.rTensor R_B w))) =
          (LaurentPolynomial.T 1 : LaurentPolynomial S) ^ db *
            TensorProduct.rid B (LaurentPolynomial S) (f.toFun _
              (invL.toLinearMap.rTensor R_B
                ((Polynomial.X : Polynomial S) • 1 - cS.toLinearMap.rTensor R_B w))) :=
        fun w ↦ by rw [hlin_shift w, hhom_L]
      dsimp only [xP, yP]; rw [h1 x, h1 y]; ring
    let ev0 : Polynomial S →ₐ[B] S :=
      { Polynomial.evalRingHom (0 : S) with
        commutes' := fun a ↦ by
          change Polynomial.eval 0 (Polynomial.C (algebraMap B S a)) = _; simp }
    have hev_c : ∀ w : S ⊗[B] R_B,
        ev0.toLinearMap.rTensor R_B (cS.toLinearMap.rTensor R_B w) = w := fun w ↦ by
      induction w using TensorProduct.inductionOn with
      | tmul s r => change Polynomial.eval 0 (Polynomial.C s) ⊗ₜ[B] r = s ⊗ₜ[B] r; simp
      | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    have hev_X : ev0.toLinearMap.rTensor R_B
        ((Polynomial.X : Polynomial S) • (1 : Polynomial S ⊗[B] R_B)) = 0 := by
      change Polynomial.eval 0 (Polynomial.X * 1) ⊗ₜ[B] (1 : R_B) = 0; simp
    have hqL0 : qL.eval 0 = TensorProduct.rid B S (f.toFun S (x * y)) := by
      change ev0 qL = _
      rw [← rid_rTensor_eq ev0, PolynomialLaw.isCompat_apply (f := f) ev0]
      dsimp only [xP, yP]
      rw [rTensor_mul_eq, map_sub, map_sub, hev_X, hev_c, hev_c, zero_sub, zero_sub, neg_mul_neg]
    have hqR0 : qR.eval 0 =
        TensorProduct.rid B S (f.toFun S x) * TensorProduct.rid B S (f.toFun S y) := by
      change ev0 qR = _; simp only [qR, map_mul]
      have h1 : ∀ w : S ⊗[B] R_B,
          ev0 (TensorProduct.rid B (Polynomial S) (f.toFun (Polynomial S)
            ((Polynomial.X : Polynomial S) • 1 - cS.toLinearMap.rTensor R_B w))) =
          (-1 : S) ^ db * TensorProduct.rid B S (f.toFun S w) := fun w ↦ by
        rw [← rid_rTensor_eq ev0, PolynomialLaw.isCompat_apply (f := f) ev0, map_sub,
          hev_X, hev_c, zero_sub, ← neg_one_smul S w, ← PolynomialLaw.toFun'_eq_toFun,
          hhom.toFun'_smul, rid_smul_eq, PolynomialLaw.toFun'_eq_toFun]
      dsimp only [xP, yP]; rw [h1 x, h1 y]
      have hsign : (-1 : S) ^ db * (-1 : S) ^ db = 1 := by rw [← mul_pow]; simp
      calc ((-1 : S) ^ db * TensorProduct.rid B S (f.toFun S x)) *
            ((-1 : S) ^ db * TensorProduct.rid B S (f.toFun S y))
          = ((-1 : S) ^ db * (-1 : S) ^ db) *
              (TensorProduct.rid B S (f.toFun S x) * TensorProduct.rid B S (f.toFun S y)) := by ring
        _ = TensorProduct.rid B S (f.toFun S x) * TensorProduct.rid B S (f.toFun S y) := by
          rw [hsign, one_mul]
    rw [poly_coeff_of_laurent_shift pL qL (2 * db) hshiftL,
      poly_coeff_of_laurent_shift pR qR (2 * db) hshiftR, hqL0, hqR0] at hc_eq
    exact hc_eq

/-- The constructed partial determinant law `D_b(z) = D_B(e_b z e_b + e_{!b})` over `A ⧸ I`. -/
private def partCutDetLaw (D : PolynomialLaw.DeterminantLaw A R (∑ i : Fin r, d i))
    (E : GMAStructure A R d) (hd : ∀ i, 0 < d i) (hD : IsCompatibleDetLaw D E)
    (P : Fin r → Bool) {I : Ideal A} (hI : E.partitionTraceIdeal hd P ≤ I) (b : Bool) :
    PolynomialLaw.DeterminantLaw (A ⧸ I) ((A ⧸ I) ⊗[A] R) (partitionDeg d P b) where
  toPolynomialLaw := partCutPolyLaw D E P (A ⧸ I) b
  isHomogeneous := partCutPolyLaw_isHomogeneous D E hD P (A ⧸ I) b
  isMultiplicative := partCutPolyLaw_isMultiplicative D E hd hD P hI b

private lemma partCutDetLaw_comp_diag (D : PolynomialLaw.DeterminantLaw A R (∑ i : Fin r, d i))
    (E : GMAStructure A R d) (hd : ∀ i, 0 < d i) (hD : IsCompatibleDetLaw D E)
    (P : Fin r → Bool) {I : Ideal A} (hI : E.partitionTraceIdeal hd P ≤ I) (b : Bool) :
    (partCutDetLaw D E hd hD P hI b).compAlgHom (E.diagEmbeddingBaseChange (A ⧸ I)) =
      diagDetLawPart (A ⧸ I) d P b := by
  refine PolynomialLaw.DeterminantLaw.ext_eval fun S _ _ z ↦ ?_
  let B := A ⧸ I
  let _ : Algebra A S := RingHom.toAlgebra ((algebraMap B S).comp (algebraMap A B))
  have _ : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  rw [PolynomialLaw.DeterminantLaw.eval_compAlgHom, PolynomialLaw.DeterminantLaw.eval_def]
  change TensorProduct.rid B S ((partCutPolyLaw D E P B b).toFun S _) = _
  rw [eval_partCutPolyLaw]
  exact eval_baseChange_cut_diagEmbeddingBaseChange E hD P b B S z

/-- Abstract ring LDU factorization for `1 - t • x` with nilpotent scalar `t` and complementary
orthogonal idempotents `eI, eJ`. -/
private lemma idempotent_block_ldu_factor {T : Type*} {R' : Type*}
    [CommRing T] [Ring R'] [Algebra T R']
    {eI eJ x : R'} {t : T} {N : ℕ}
    (heI2 : eI * eI = eI) (heJ2 : eJ * eJ = eJ)
    (ho1 : eI * eJ = 0) (ho2 : eJ * eI = 0) (heAdd : eI + eJ = 1) (htN : t ^ N = 0) :
    let x11 := eI * x * eI; let x12 := eI * x * eJ
    let x21 := eJ * x * eI; let x22 := eJ * x * eJ
    let u₁ := eI * (∑ k ∈ Finset.range N, t ^ k • x11 ^ k) * eI
    let u₂ := eJ * (∑ k ∈ Finset.range N, t ^ k • x22 ^ k) * eJ
    1 - t • x = (1 - t • (x21 * u₁)) * (1 - t • x11) * (1 - t • x22) *
      (1 - (t * t) • (u₂ * (x21 * u₁) * x12)) * (1 - t • (u₁ * x12)) := by
  intro x11 x12 x21 x22 u₁ u₂
  let g₁ := ∑ k ∈ Finset.range N, t ^ k • x11 ^ k
  let g₂ := ∑ k ∈ Finset.range N, t ^ k • x22 ^ k
  let a₁ := 1 - t • x11
  let a₂ := 1 - t • x22
  let L := 1 - t • (x21 * u₁)
  let U := 1 - t • (u₁ * x12)
  let W := 1 - (t * t) • (u₂ * (x21 * u₁) * x12)
  obtain ⟨hu1r, hu1l⟩ := geom_inv_nilp htN x11
  obtain ⟨hu2r, _⟩ := geom_inv_nilp htN x22
  have hcomm1 : eI * g₁ = g₁ * eI := idem_comm_geom_sum heI2 N t
  have hu1_mul : (eI - t • x11) * u₁ = eI := by
    have h1 : a₁ * eI = eI - t • x11 := by
      simp only [a₁, x11, sub_mul, one_mul, smul_mul_assoc, mul_assoc, heI2]
    calc (eI - t • x11) * u₁ = (a₁ * eI) * (eI * g₁ * eI) := by rw [h1]
      _ = a₁ * (eI * g₁) * eI := by simp only [mul_assoc, ← mul_assoc eI eI, heI2]
      _ = a₁ * g₁ * eI * eI := by rw [hcomm1]; simp only [mul_assoc]
      _ = eI := by rw [hu1r, one_mul, heI2]
  have hu1_mul' : u₁ * (eI - t • x11) = eI := by
    have h1 : eI * a₁ = eI - t • x11 := by
      simp only [a₁, x11, mul_sub, mul_one, mul_smul_comm, ← mul_assoc, heI2]
    calc u₁ * (eI - t • x11) = (eI * g₁ * eI) * (eI * a₁) := by rw [h1]
      _ = eI * (g₁ * eI) * a₁ := by simp only [mul_assoc, ← mul_assoc eI eI, heI2]
      _ = eI * eI * (g₁ * a₁) := by rw [← hcomm1]; simp only [mul_assoc]
      _ = eI := by rw [hu1l, mul_one, heI2]
  have ha2_u2 : a₂ * u₂ = eJ := by
    have h1 : a₂ * eJ = eJ * a₂ := by
      simp only [a₂, x22, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
        mul_assoc, heJ2, ← mul_assoc eJ eJ]
    calc a₂ * u₂ = a₂ * eJ * g₂ * eJ := by simp only [u₂, g₂, mul_assoc]
      _ = eJ * (a₂ * g₂) * eJ := by rw [h1]; simp only [mul_assoc]
      _ = eJ := by rw [hu2r, mul_one, heJ2]
  have hx_decomp : x = x11 + x12 + x21 + x22 := by
    calc x = (eI + eJ) * x * (eI + eJ) := by rw [heAdd, one_mul, mul_one]
      _ = _ := by simp only [x11, x12, x21, x22, add_mul, mul_add]; abel
  have h1 : a₁ * a₂ = 1 - t • x11 - t • x22 := by
    simp only [a₁, a₂, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
    have hx1122 : x11 * x22 = 0 := by
      simp only [x11, x22, mul_assoc]
      rw [← mul_assoc eI eJ, ho1, zero_mul, mul_zero, mul_zero]
    rw [hx1122, smul_zero, sub_zero]
  have h2 : a₂ * W = a₂ - (t * t) • (x21 * u₁ * x12) := by
    simp only [W, mul_sub, mul_one, mul_smul_comm, ← mul_assoc, ha2_u2]
    congr 2; simp only [x21, ← mul_assoc, heJ2]
  have h3 : a₁ * (a₂ - (t * t) • (x21 * u₁ * x12)) =
      1 - t • x11 - t • x22 - (t * t) • (x21 * u₁ * x12) := by
    rw [mul_sub, h1, mul_smul_comm]
    have h0 : a₁ * (x21 * u₁ * x12) = x21 * u₁ * x12 := by
      simp only [a₁, sub_mul, one_mul, smul_mul_assoc]
      have hx1121 : x11 * (x21 * u₁ * x12) = 0 := by
        simp only [x11, x21, mul_assoc]
        rw [← mul_assoc eI eJ, ho1, zero_mul, mul_zero, mul_zero]
      rw [hx1121, smul_zero, sub_zero]
    rw [h0]
  have h4 : L * (1 - t • x11 - t • x22 - (t * t) • (x21 * u₁ * x12)) =
      1 - t • x11 - t • x21 - t • x22 - (t * t) • (x21 * u₁ * x12) := by
    simp only [L, sub_mul, one_mul, mul_sub, mul_one, smul_mul_assoc, mul_smul_comm]
    have hA : x21 * u₁ * (1 - t • x11) = x21 := by
      have hu1e : u₁ * (1 - t • x11) = u₁ * (eI - t • x11) := by
        simp only [u₁, mul_sub, mul_one, mul_assoc, heI2]
      rw [mul_assoc, hu1e, hu1_mul']; simp only [x21, mul_assoc, heI2]
    have hB : x21 * u₁ * x22 = 0 := by
      simp only [u₁, x22, mul_assoc]
      rw [← mul_assoc eI eJ, ho1, zero_mul]; simp only [mul_zero]
    have hC : x21 * u₁ * (x21 * u₁ * x12) = 0 := by
      simp only [u₁, x21, mul_assoc]
      rw [← mul_assoc eI eJ, ho1, zero_mul]; simp only [mul_zero]
    have hA' : x21 * u₁ - t • (x21 * u₁ * x11) = x21 := by
      simpa [mul_sub, mul_one, mul_smul_comm] using hA
    have hA'' : t • (x21 * u₁) - t • (t • (x21 * u₁ * x11)) = t • x21 := by
      rw [← smul_sub, hA']
    rw [hB, hC, smul_zero, sub_zero, sub_zero, smul_sub, ← hA'']
    abel
  have h5 : (1 - t • x11 - t • x21 - t • x22 - (t * t) • (x21 * u₁ * x12)) * U =
      1 - t • x := by
    simp only [U, mul_sub, mul_one, sub_mul, one_mul, mul_smul_comm, smul_mul_assoc]
    have hA : (1 - t • x11) * (u₁ * x12) = x12 := by
      have hu1e : (1 - t • x11) * u₁ = (eI - t • x11) * u₁ := by
        simp only [u₁, sub_mul, one_mul, ← mul_assoc, heI2]
      rw [← mul_assoc, hu1e, hu1_mul]; simp only [x12, ← mul_assoc, heI2]
    have hB : x22 * (u₁ * x12) = 0 := by
      simp only [x22, u₁, mul_assoc]
      rw [← mul_assoc eJ eI, ho2, zero_mul]; simp only [mul_zero]
    have hC : x21 * u₁ * x12 * (u₁ * x12) = 0 := by
      simp only [x12, u₁, mul_assoc]
      rw [← mul_assoc eJ eI, ho2, zero_mul]; simp only [mul_zero]
    have hA' : u₁ * x12 - t • (x11 * (u₁ * x12)) = x12 := by
      simpa [sub_mul, one_mul, smul_mul_assoc] using hA
    have hA'' : t • (u₁ * x12) - t • (t • (x11 * (u₁ * x12))) = t • x12 := by
      rw [← smul_sub, hA']
    have h21_12 : x21 * (u₁ * x12) = x21 * u₁ * x12 := (mul_assoc _ _ _).symm
    rw [hB, hC, smul_zero, smul_zero, sub_zero, sub_zero, hx_decomp, smul_add, smul_add,
      smul_add, smul_sub, smul_sub, mul_smul, h21_12, ← hA'']
    abel
  change 1 - t • x = L * a₁ * a₂ * W * U
  rw [mul_assoc L a₁ a₂, mul_assoc L (a₁ * a₂) W, mul_assoc a₁ a₂ W, h2, h3, h4, h5]

/-- Block LDU factorization showing `D_{A ⧸ I} = D_true · D_false` as polynomial laws. -/
private lemma baseChange_eq_mul_partCutDetLaw
    (D : PolynomialLaw.DeterminantLaw A R (∑ i : Fin r, d i))
    (E : GMAStructure A R d) (hd : ∀ i, 0 < d i) (hD : IsCompatibleDetLaw D E)
    (P : Fin r → Bool) {I : Ideal A} (hI : E.partitionTraceIdeal hd P ≤ I) :
    (D.baseChange (A ⧸ I)).toPolynomialLaw =
      ((partCutDetLaw D E hd hD P hI true).mul
        (partCutDetLaw D E hd hD P hI false)).toPolynomialLaw := by
  classical
  let B := A ⧸ I
  let R_B := B ⊗[A] R
  let D_B := D.baseChange B
  let Dpart (b : Bool) := partCutDetLaw D E hd hD P hI b
  have heqLaw : D_B =
      { toPolynomialLaw := ((Dpart true).mul (Dpart false)).toPolynomialLaw
        isHomogeneous := partitionDeg_add d P ▸ ((Dpart true).mul (Dpart false)).isHomogeneous
        isMultiplicative := ((Dpart true).mul (Dpart false)).isMultiplicative } := by
    refine PolynomialLaw.DeterminantLaw.ext_eval fun S _ _ x ↦ ?_
    rw [PolynomialLaw.DeterminantLaw.eval_def, PolynomialLaw.DeterminantLaw.eval_def]
    change TensorProduct.rid B S (D_B.toPolynomialLaw.toFun S x) =
      TensorProduct.rid B S (((Dpart true).mul (Dpart false)).toPolynomialLaw.toFun S x)
    rw [← PolynomialLaw.DeterminantLaw.eval_def, ← PolynomialLaw.DeterminantLaw.eval_def,
      PolynomialLaw.DeterminantLaw.eval_mulLaw]
    let dtot := ∑ i : Fin r, d i
    let N := dtot + 1
    let J : Ideal (Polynomial S) := Ideal.span {(Polynomial.X : Polynomial S) ^ N}
    let T := Polynomial S ⧸ J
    let qT : Polynomial S →ₐ[B] T := (Ideal.Quotient.mkₐ S J).restrictScalars B
    let cS : S →ₐ[B] Polynomial S := (Polynomial.CAlgHom (R := S)).restrictScalars B
    let xP := cS.toLinearMap.rTensor R_B x
    let fL : Polynomial S := (D_B.baseChange S).charpolyRev x
    let fR : Polynomial S := ((Dpart true).baseChange S).charpolyRev x *
      ((Dpart false).baseChange S).charpolyRev x
    have hchar_eval : ∀ {m : ℕ} (D₀ : PolynomialLaw.DeterminantLaw B R_B m),
        (D₀.baseChange S).charpolyRev x =
          D₀.eval (Polynomial S) (1 - (Polynomial.X : Polynomial S) • xP) := fun D₀ ↦ by
      rw [PolynomialLaw.DeterminantLaw.charpolyRev_def,
        PolynomialLaw.DeterminantLaw.eval_baseChange]
      congr 1; rw [map_sub]; congr 1
      · change TensorProduct.AlgebraTensorModule.cancelBaseChange B S (Polynomial S)
          (Polynomial S) R_B ((1 : Polynomial S) ⊗ₜ[S] ((1 : S) ⊗ₜ[B] (1 : R_B))) = 1
        simp only [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul]; rfl
      · induction x using TensorProduct.inductionOn with
        | tmul s r => simp [xP, cS, Algebra.smul_def, Polynomial.algebraMap_eq]
        | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, map_add, smul_add, xP, h₁, h₂]
    have hfL_eval : fL = D_B.eval (Polynomial S) (1 - (Polynomial.X : Polynomial S) • xP) :=
      hchar_eval D_B
    have hfR_eval : fR =
        (Dpart true).eval (Polynomial S) (1 - (Polynomial.X : Polynomial S) • xP) *
        (Dpart false).eval (Polynomial S) (1 - (Polynomial.X : Polynomial S) • xP) := by
      dsimp only [fR]; rw [hchar_eval (Dpart true), hchar_eval (Dpart false)]
    have hmod : qT fL = qT fR := by
      let t : T := qT Polynomial.X
      let xT := qT.toLinearMap.rTensor R_B xP
      let eI : T ⊗[B] R_B := (1 : T) ⊗ₜ[B] partIdem E P B true
      let eJ : T ⊗[B] R_B := (1 : T) ⊗ₜ[B] partIdem E P B false
      have heI2 : eI * eI = eI := by
        dsimp only [eI]
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, partIdem_mul_self E P B true]
      have heJ2 : eJ * eJ = eJ := by
        dsimp only [eJ]
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, partIdem_mul_self E P B false]
      have ho1 : eI * eJ = 0 := by
        have hnot := partIdem_mul_not E P B true; simp only [Bool.not_true] at hnot
        dsimp only [eI, eJ]
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hnot, TensorProduct.tmul_zero]
      have ho2 : eJ * eI = 0 := by
        have hnot := partIdem_mul_not E P B false; simp only [Bool.not_false] at hnot
        dsimp only [eI, eJ]
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hnot, TensorProduct.tmul_zero]
      have heAdd : eI + eJ = 1 := by
        have hadd := partIdem_add_not E P B true; simp only [Bool.not_true] at hadd
        dsimp only [eI, eJ]
        rw [← TensorProduct.tmul_add, hadd]; rfl
      have htN : t ^ N = 0 := by
        change Ideal.Quotient.mk J ((Polynomial.X : Polynomial S) ^ N) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      have hsm : ∀ w : Polynomial S ⊗[B] R_B,
          qT.toLinearMap.rTensor R_B ((Polynomial.X : Polynomial S) • w) =
            t • qT.toLinearMap.rTensor R_B w := fun w ↦ by
        induction w using TensorProduct.inductionOn with
        | tmul p r => simp [TensorProduct.smul_tmul', smul_eq_mul, map_mul, t]
        | add _ _ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
      rw [hfL_eval, hfR_eval, map_mul, D_B.eval_isCompat qT, (Dpart true).eval_isCompat qT,
        (Dpart false).eval_isCompat qT, map_sub, rTensor_one_eq, hsm]
      rw [PolynomialLaw.DeterminantLaw.eval_def (Dpart true),
        PolynomialLaw.DeterminantLaw.eval_def (Dpart false)]
      change D_B.eval T (1 - t • xT) =
        TensorProduct.rid B T ((partCutPolyLaw D E P B true).toFun T (1 - t • xT)) *
          TensorProduct.rid B T ((partCutPolyLaw D E P B false).toFun T (1 - t • xT))
      rw [eval_partCutPolyLaw, eval_partCutPolyLaw]
      simp only [Bool.not_true, Bool.not_false]
      let x11 := eI * xT * eI; let x12 := eI * xT * eJ
      let x21 := eJ * xT * eI; let x22 := eJ * xT * eJ
      let a₁ := 1 - t • x11; let a₂ := 1 - t • x22
      have ha1 : eI * (1 - t • xT) * eI + eJ = a₁ := by
        simp only [a₁, x11, mul_sub, sub_mul, mul_one, mul_smul_comm, smul_mul_assoc, heI2]
        rw [← heAdd]; abel
      have ha2 : eJ * (1 - t • xT) * eJ + eI = a₂ := by
        simp only [a₂, x22, mul_sub, sub_mul, mul_one, mul_smul_comm, smul_mul_assoc, heJ2]
        rw [← heAdd]; abel
      rw [show (1 : T) ⊗ₜ[B] partIdem E P B true = eI from rfl,
        show (1 : T) ⊗ₜ[B] partIdem E P B false = eJ from rfl, ha1, ha2]
      let u₁ := eI * (∑ k ∈ Finset.range N, t ^ k • x11 ^ k) * eI
      let u₂ := eJ * (∑ k ∈ Finset.range N, t ^ k • x22 ^ k) * eJ
      let L := 1 - t • (x21 * u₁)
      let U := 1 - t • (u₁ * x12)
      let W := 1 - (t * t) • (u₂ * (x21 * u₁) * x12)
      have hLDU : 1 - t • xT = L * a₁ * a₂ * W * U :=
        idempotent_block_ldu_factor heI2 heJ2 ho1 ho2 heAdd htN
      have hDL : D_B.eval T L = 1 := by
        rw [show L = 1 + (-(t • (x21 * u₁))) by dsimp only [L]; rw [sub_eq_add_neg]]
        apply eval_one_add_offDiag_eq_one D_B T heJ2
        · simp only [x21, mul_neg, mul_smul_comm, ← mul_assoc, heJ2]
        · simp only [u₁, neg_mul, smul_mul_assoc, mul_assoc, ho1, mul_zero, smul_zero, neg_zero]
      have hDU : D_B.eval T U = 1 := by
        rw [show U = 1 + (-(t • (u₁ * x12))) by dsimp only [U]; rw [sub_eq_add_neg]]
        apply eval_one_add_offDiag_eq_one D_B T heI2
        · simp only [u₁, mul_neg, mul_smul_comm, ← mul_assoc, heI2]
        · simp only [x12, neg_mul, smul_mul_assoc, mul_assoc, ho2, mul_zero, smul_zero, neg_zero]
      have hDW : D_B.eval T W = 1 := by
        have hW_eq : W = 1 + (eJ * (-(t * t) • (u₂ * x21 * u₁)) * eI) * (eI * x12 * eJ) := by
          have h1 : eJ * (u₂ * x21 * u₁) * eI = u₂ * x21 * u₁ := by
            simp only [u₂, u₁, ← mul_assoc, heJ2]; simp only [mul_assoc, heI2]
          have h2 : eI * x12 * eJ = x12 := by
            simp only [x12, ← mul_assoc, heI2]; simp only [mul_assoc, heJ2]
          rw [h2, mul_smul_comm, smul_mul_assoc, h1, neg_smul, neg_mul, smul_mul_assoc]
          dsimp only [W]; rw [sub_eq_add_neg, mul_assoc u₂ x21 u₁]
        rw [hW_eq]
        exact eval_one_add_cross_partIdem E hd D P hI false T (-(t * t) • (u₂ * x21 * u₁)) x12
      rw [hLDU, D_B.eval_mul, D_B.eval_mul, D_B.eval_mul, D_B.eval_mul, hDL, hDU, hDW, one_mul,
        mul_one, mul_one]
    have hcd : fL.coeff dtot = fR.coeff dtot :=
      coeff_eq_of_mk_eq_mod_X_pow (by omega : dtot < N) hmod
    have hL_coeff : fL.coeff dtot = (-1 : S) ^ dtot * D_B.eval S x := by
      rw [PolynomialLaw.DeterminantLaw.coeff_charpolyRev_self,
        PolynomialLaw.DeterminantLaw.ground_baseChange]
    have hR_coeff : fR.coeff dtot =
        (-1 : S) ^ dtot * ((Dpart true).eval S x * (Dpart false).eval S x) := by
      have hsum : partitionDeg d P true + partitionDeg d P false = dtot := partitionDeg_add d P
      rw [show fR = ((Dpart true).baseChange S).charpolyRev x *
          ((Dpart false).baseChange S).charpolyRev x from rfl,
        ← hsum, Polynomial.coeff_mul]
      rw [Finset.sum_eq_single (partitionDeg d P true, partitionDeg d P false)]
      · rw [PolynomialLaw.DeterminantLaw.coeff_charpolyRev_self,
          PolynomialLaw.DeterminantLaw.coeff_charpolyRev_self,
          PolynomialLaw.DeterminantLaw.ground_baseChange,
          PolynomialLaw.DeterminantLaw.ground_baseChange, pow_add]
        ring
      · rintro ⟨a, c⟩ hac hne
        rw [Finset.mem_antidiagonal] at hac
        by_cases ha : partitionDeg d P true < a
        · rw [PolynomialLaw.DeterminantLaw.coeff_charpolyRev_eq_zero_of_lt _ _ ha, zero_mul]
        · have hc : partitionDeg d P false < c := by
            by_contra hle; apply hne; exact Prod.ext (by omega) (by omega)
          rw [PolynomialLaw.DeterminantLaw.coeff_charpolyRev_eq_zero_of_lt _ _ hc, mul_zero]
      · intro h
        exact absurd (Finset.mem_antidiagonal.mpr
          (rfl : partitionDeg d P true + partitionDeg d P false = _)) h
    rw [hL_coeff, hR_coeff] at hcd
    have hsign := congrArg (fun c : S ↦ (-1 : S) ^ dtot * c) hcd
    simp only [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at hsign
    exact hsign
  exact congrArg PolynomialLaw.DeterminantLaw.toPolynomialLaw heqLaw

end ReducibilityProofSteps

/-! ### 3. Main Theorem (Proposition 1.5.1) and Concrete Non-Vacuity Witness -/

section MainTheorem

variable {A : Type u} [CommRing A] {R : Type v} [Ring R] [Algebra A R] {r : ℕ} {d : Fin r → ℕ}

/-- **Bellaïche–Chenevier Proposition 1.5.1 (Characteristic-Free Reducibility Ideal Theorem)**:
for any GMA `(R, E)` of positive block ranks `d` over a commutative ring `A`, any compatible
determinant law `D` of degree `∑ d_i`, any binary block partition `P : Fin r → Bool`, and any
ideal `I : Ideal A`, `D` is reducible along `P` modulo `I` if and only if `I` contains the
partition trace ideal `⨆_{P i ≠ P j} I_{i,j}`. -/
theorem isReducibleAlong_iff_partitionTraceIdeal_le
    (D : PolynomialLaw.DeterminantLaw A R (∑ i : Fin r, d i))
    (E : GMAStructure A R d) (hd : ∀ i, 0 < d i) (hD : IsCompatibleDetLaw D E)
    (P : Fin r → Bool) (I : Ideal A) :
    IsReducibleAlong D E P I ↔ E.partitionTraceIdeal hd P ≤ I := by
  refine ⟨partitionTraceIdeal_le_of_isReducibleAlong D E hd P I, fun hI ↦ ?_⟩
  rw [isReducibleAlong_iff]
  exact ⟨partCutDetLaw D E hd hD P hI true, partCutDetLaw D E hd hD P hI false,
    baseChange_eq_mul_partCutDetLaw D E hd hD P hI,
    partCutDetLaw_comp_diag D E hd hD P hI true,
    partCutDetLaw_comp_diag D E hd hD P hI false⟩

private def congSubalg : Subalgebra ℤ (Matrix (Fin 2) (Fin 2) ℤ) where
  carrier := {M | (2 : ℤ) ∣ M 1 0}
  mul_mem' := fun {M N} hM hN ↦ by
    change (2 : ℤ) ∣ (M * N) 1 0
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    rcases hM with ⟨a, ha⟩; rcases hN with ⟨b, hb⟩
    exact ⟨a * N 0 0 + M 1 1 * b, by rw [ha, hb]; ring⟩
  one_mem' := by change (2 : ℤ) ∣ (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0; simp
  add_mem' := fun {M N} hM hN ↦ dvd_add hM hN
  zero_mem' := by change (2 : ℤ) ∣ (0 : Matrix (Fin 2) (Fin 2) ℤ) 1 0; simp
  algebraMap_mem' := fun a ↦ by
    change (2 : ℤ) ∣ (algebraMap ℤ (Matrix (Fin 2) (Fin 2) ℤ) a) 1 0
    simp [Matrix.algebraMap_matrix_apply]

private def congIdem : Fin 2 → congSubalg :=
  ![⟨!![1, 0; 0, 0], ⟨0, by decide⟩⟩, ⟨!![0, 0; 0, 1], ⟨0, by decide⟩⟩]

private lemma congCompleteOrthogonal : CompleteOrthogonalIdempotents congIdem where
  idem := fun i ↦ by
    fin_cases i
    · exact Subtype.ext (by ext a b; fin_cases a <;> fin_cases b <;> decide)
    · exact Subtype.ext (by ext a b; fin_cases a <;> fin_cases b <;> decide)
  ortho := fun {i j} hij ↦ by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Subtype.ext (by ext a b; fin_cases a <;> fin_cases b <;> decide)
    · exact Subtype.ext (by ext a b; fin_cases a <;> fin_cases b <;> decide)
    · exact absurd rfl hij
  complete := by
    rw [Fin.sum_univ_two]
    exact Subtype.ext (by ext a b; fin_cases a <;> fin_cases b <;> decide)

private lemma congCorner0_eq (x : (congCompleteOrthogonal.idem 0).Corner) :
    x.1.1 = !![x.1.1 0 0, 0; 0, 0] := by
  have hl := congrArg (fun r : congSubalg ↦ r.1) ((congCompleteOrthogonal.idem 0).mul_corner_val x)
  have hr := congrArg (fun r : congSubalg ↦ r.1) ((congCompleteOrthogonal.idem 0).corner_val_mul x)
  ext a b
  fin_cases a <;> fin_cases b
  · rfl
  · have := congrFun (congrFun hr 0) 1
    simpa [congIdem, Matrix.mul_apply, Fin.sum_univ_two] using this.symm
  · have := congrFun (congrFun hl 1) 0
    simpa [congIdem, Matrix.mul_apply, Fin.sum_univ_two] using this.symm
  · have := congrFun (congrFun hl 1) 1
    simpa [congIdem, Matrix.mul_apply, Fin.sum_univ_two] using this.symm

private lemma congCorner1_eq (x : (congCompleteOrthogonal.idem 1).Corner) :
    x.1.1 = !![0, 0; 0, x.1.1 1 1] := by
  have hl := congrArg (fun r : congSubalg ↦ r.1) ((congCompleteOrthogonal.idem 1).mul_corner_val x)
  have hr := congrArg (fun r : congSubalg ↦ r.1) ((congCompleteOrthogonal.idem 1).corner_val_mul x)
  ext a b
  fin_cases a <;> fin_cases b
  · have := congrFun (congrFun hl 0) 0
    simpa [congIdem, Matrix.mul_apply, Fin.sum_univ_two] using this.symm
  · have := congrFun (congrFun hl 0) 1
    simpa [congIdem, Matrix.mul_apply, Fin.sum_univ_two] using this.symm
  · have := congrFun (congrFun hr 1) 0
    simpa [congIdem, Matrix.mul_apply, Fin.sum_univ_two] using this.symm
  · rfl

private def congBlockEquiv0 :
    (congCompleteOrthogonal.idem 0).Corner ≃ₐ[ℤ] Matrix (Fin 1) (Fin 1) ℤ where
  toFun x := Matrix.of fun _ _ ↦ x.1.1 0 0
  invFun M := (congCompleteOrthogonal.idem 0).compress ⟨!![M 0 0, 0; 0, 0], ⟨0, rfl⟩⟩
  left_inv x := Subtype.ext <| Subtype.ext <| by
    rw [IsIdempotentElem.val_compress]
    change (congIdem 0).1 * !![x.1.1 0 0, 0; 0, 0] * (congIdem 0).1 = x.1.1
    rw [congCorner0_eq x]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [congIdem, Matrix.mul_apply, Fin.sum_univ_two]
  right_inv M := by
    ext a b; fin_cases a; fin_cases b
    change (((congCompleteOrthogonal.idem 0).compress ⟨!![M 0 0, 0; 0, 0], ⟨0, rfl⟩⟩).1.1) 0 0 =
      M 0 0
    rw [IsIdempotentElem.val_compress]
    change ((congIdem 0).1 * !![M 0 0, 0; 0, 0] * (congIdem 0).1) 0 0 = M 0 0
    simp [congIdem, Matrix.mul_apply, Fin.sum_univ_two]
  map_mul' x y := by
    ext a b; fin_cases a; fin_cases b
    change (x.1.1 * y.1.1) 0 0 = _
    rw [congCorner0_eq x, congCorner0_eq y]; simp [Matrix.mul_apply, Fin.sum_univ_two]
  map_add' _ _ := by ext a b; fin_cases a; fin_cases b; rfl
  commutes' a := by
    ext p q; fin_cases p; fin_cases q
    change ((algebraMap ℤ (congCompleteOrthogonal.idem 0).Corner a).1.1) 0 0 =
      (algebraMap ℤ (Matrix (Fin 1) (Fin 1) ℤ) a) 0 0
    rw [Algebra.algebraMap_eq_smul_one, IsIdempotentElem.Corner.val_smul,
      IsIdempotentElem.Corner.val_one]
    change (a • (congIdem 0).1) 0 0 = (algebraMap ℤ (Matrix (Fin 1) (Fin 1) ℤ) a) 0 0
    simp [congIdem, Matrix.algebraMap_matrix_apply]

private def congBlockEquiv1 :
    (congCompleteOrthogonal.idem 1).Corner ≃ₐ[ℤ] Matrix (Fin 1) (Fin 1) ℤ where
  toFun x := Matrix.of fun _ _ ↦ x.1.1 1 1
  invFun M := (congCompleteOrthogonal.idem 1).compress ⟨!![0, 0; 0, M 0 0], ⟨0, rfl⟩⟩
  left_inv x := Subtype.ext <| Subtype.ext <| by
    rw [IsIdempotentElem.val_compress]
    change (congIdem 1).1 * !![0, 0; 0, x.1.1 1 1] * (congIdem 1).1 = x.1.1
    rw [congCorner1_eq x]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [congIdem, Matrix.mul_apply, Fin.sum_univ_two]
  right_inv M := by
    ext a b; fin_cases a; fin_cases b
    change (((congCompleteOrthogonal.idem 1).compress ⟨!![0, 0; 0, M 0 0], ⟨0, rfl⟩⟩).1.1) 1 1 =
      M 0 0
    rw [IsIdempotentElem.val_compress]
    change ((congIdem 1).1 * !![0, 0; 0, M 0 0] * (congIdem 1).1) 1 1 = M 0 0
    simp [congIdem, Matrix.mul_apply, Fin.sum_univ_two]
  map_mul' x y := by
    ext a b; fin_cases a; fin_cases b
    change (x.1.1 * y.1.1) 1 1 = _
    rw [congCorner1_eq x, congCorner1_eq y]; simp [Matrix.mul_apply, Fin.sum_univ_two]
  map_add' _ _ := by ext a b; fin_cases a; fin_cases b; rfl
  commutes' a := by
    ext p q; fin_cases p; fin_cases q
    change ((algebraMap ℤ (congCompleteOrthogonal.idem 1).Corner a).1.1) 1 1 =
      (algebraMap ℤ (Matrix (Fin 1) (Fin 1) ℤ) a) 0 0
    rw [Algebra.algebraMap_eq_smul_one, IsIdempotentElem.Corner.val_smul,
      IsIdempotentElem.Corner.val_one]
    change (a • (congIdem 1).1) 1 1 = (algebraMap ℤ (Matrix (Fin 1) (Fin 1) ℤ) a) 0 0
    simp [congIdem, Matrix.algebraMap_matrix_apply]

private def congBlockEquiv :
    ∀ i : Fin 2, (congCompleteOrthogonal.idem i).Corner ≃ₐ[ℤ]
      Matrix (Fin (![1, 1] i)) (Fin (![1, 1] i)) ℤ
  | 0 => congBlockEquiv0
  | 1 => congBlockEquiv1

private def congGMAStructure : GMAStructure ℤ congSubalg ![1, 1] where
  idem := congIdem
  completeOrthogonal := congCompleteOrthogonal
  blockEquiv := congBlockEquiv
  trace_mul_comm := fun x y ↦ by
    have htr : ∀ z : congSubalg,
        (∑ i : Fin 2,
          (congBlockEquiv i ((congCompleteOrthogonal.idem i).compress z)).trace) = z.1.trace := by
      intro z
      rw [Fin.sum_univ_two]
      change (congBlockEquiv0 ((congCompleteOrthogonal.idem 0).compress z)).trace +
          (congBlockEquiv1 ((congCompleteOrthogonal.idem 1).compress z)).trace = z.1.trace
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, Fin.sum_univ_two]
      change (((congCompleteOrthogonal.idem 0).compress z).1.1) 0 0 +
          (((congCompleteOrthogonal.idem 1).compress z).1.1) 1 1 = z.1 0 0 + z.1 1 1
      rw [IsIdempotentElem.val_compress, IsIdempotentElem.val_compress]
      change ((congIdem 0).1 * z.1 * (congIdem 0).1) 0 0 +
          ((congIdem 1).1 * z.1 * (congIdem 1).1) 1 1 = z.1 0 0 + z.1 1 1
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_two]
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp [congIdem]
    rw [htr (x * y), htr (y * x)]
    exact Matrix.trace_mul_comm x.1 y.1

private def congDetLaw :
    PolynomialLaw.DeterminantLaw ℤ congSubalg (∑ i : Fin 2, ![1, 1] i) where
  toPolynomialLaw :=
    ((PolynomialLaw.DeterminantLaw.ofMatrixDet ℤ (Fin 2)).compAlgHom congSubalg.val).toPolynomialLaw
  isHomogeneous := by
    simpa [Fintype.card_fin, Fin.sum_univ_two] using
      ((PolynomialLaw.DeterminantLaw.ofMatrixDet ℤ (Fin 2)).compAlgHom congSubalg.val).isHomogeneous
  isMultiplicative :=
    ((PolynomialLaw.DeterminantLaw.ofMatrixDet ℤ (Fin 2)).compAlgHom
      congSubalg.val).isMultiplicative

private lemma congDetLaw_isCompatible : IsCompatibleDetLaw congDetLaw congGMAStructure := by
  have hd : ∀ i : Fin 2, 0 < ![1, 1] i := fun i ↦ by fin_cases i <;> decide
  have hlaw : congDetLaw.toPolynomialLaw =
      ((PolynomialLaw.DeterminantLaw.ofMatrixDet ℤ (Fin 2)).compAlgHom
        congSubalg.val).toPolynomialLaw := rfl
  rw [isCompatibleDetLaw_iff]
  refine PolynomialLaw.DeterminantLaw.ext_eval fun S _ _ z ↦ ?_
  rw [PolynomialLaw.DeterminantLaw.eval_compAlgHom, PolynomialLaw.DeterminantLaw.eval_def, hlaw,
    ← PolynomialLaw.DeterminantLaw.eval_def, PolynomialLaw.DeterminantLaw.eval_compAlgHom,
    PolynomialLaw.DeterminantLaw.eval_ofMatrixDet, eval_diagDetLaw_eq_det_sigma]
  let e : (Σ i : Fin 2, Fin (![1, 1] i)) ≃ Fin 2 :=
    { toFun := fun p ↦ p.1
      invFun := fun i ↦ ⟨i, ⟨0, hd i⟩⟩
      left_inv := fun ⟨i, a⟩ ↦ by fin_cases i <;> fin_cases a <;> rfl
      right_inv := fun i ↦ rfl }
  rw [← Matrix.det_reindex_self e]
  congr 1
  ext p q
  induction z using TensorProduct.inductionOn with
  | tmul s M =>
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, LinearMap.baseChange_tmul,
      LinearMap.baseChange_tmul, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
      matrixEquivTensor_apply_symm, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Matrix.of_apply]
    have hdiag : (congSubalg.val (congGMAStructure.diagEmbedding M)) p q =
        if p = q then M p ⟨0, hd p⟩ ⟨0, hd p⟩ else 0 := by
      rw [GMAStructure.diagEmbedding_apply, Fin.sum_univ_two]
      change (((congBlockEquiv0.symm (M 0)).1.1 + (congBlockEquiv1.symm (M 1)).1.1)) p q = _
      have h0 : (congBlockEquiv0.symm (M 0)).1.1 =
          (congIdem 0).1 * !![M 0 ⟨0, hd 0⟩ ⟨0, hd 0⟩, 0; 0, 0] * (congIdem 0).1 := by
        change (((congCompleteOrthogonal.idem 0).compress
          ⟨!![M 0 ⟨0, hd 0⟩ ⟨0, hd 0⟩, 0; 0, 0], ⟨0, rfl⟩⟩).1.1) = _
        rw [IsIdempotentElem.val_compress]; rfl
      have h1 : (congBlockEquiv1.symm (M 1)).1.1 =
          (congIdem 1).1 * !![0, 0; 0, M 1 ⟨0, hd 1⟩ ⟨0, hd 1⟩] * (congIdem 1).1 := by
        change (((congCompleteOrthogonal.idem 1).compress
          ⟨!![0, 0; 0, M 1 ⟨0, hd 1⟩ ⟨0, hd 1⟩], ⟨0, rfl⟩⟩).1.1) = _
        rw [IsIdempotentElem.val_compress]; rfl
      rw [h0, h1, Matrix.add_apply]
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_two]
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases p <;> fin_cases q <;> simp [congIdem]
    rw [hdiag]
    fin_cases p <;> fin_cases q
    · dsimp only [e, Equiv.coe_fn_symm_mk]
      simp only [↓reduceIte]
      rw [LinearMap.baseChange_tmul, AlgHom.toLinearMap_apply, Pi.evalAlgHom_apply,
        matrixEquivTensor_apply_symm, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      rfl
    · simp [e]
    · simp [e]
    · dsimp only [e, Equiv.coe_fn_symm_mk]
      simp only [↓reduceIte]
      rw [LinearMap.baseChange_tmul, AlgHom.toLinearMap_apply, Pi.evalAlgHom_apply,
        matrixEquivTensor_apply_symm, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      rfl
  | add x y hx hy =>
    simp only [map_add, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply,
      Matrix.of_apply] at hx hy ⊢
    rw [hx, hy]
    split_ifs <;> simp

private lemma congGMAStructure_rankOneIdem_val (i : Fin 2) (hd : ∀ k : Fin 2, 0 < ![1, 1] k) :
    (congGMAStructure.rankOneIdem hd i).1 = (congIdem i).1 := by
  rw [congGMAStructure.rankOneIdem_def, congGMAStructure.matrixUnit_def]
  fin_cases i
  · have h1 : Matrix.single (⟨0, hd 0⟩ : Fin (![1, 1] 0)) (⟨0, hd 0⟩ : Fin (![1, 1] 0)) (1 : ℤ) =
        1 := by
      ext a b; fin_cases a; fin_cases b; simp [Matrix.single]; rfl
    rw [h1, map_one, IsIdempotentElem.Corner.val_one]; rfl
  · have h1 : Matrix.single (⟨0, hd 1⟩ : Fin (![1, 1] 1)) (⟨0, hd 1⟩ : Fin (![1, 1] 1)) (1 : ℤ) =
        1 := by
      ext a b; fin_cases a; fin_cases b; simp [Matrix.single]; rfl
    rw [h1, map_one, IsIdempotentElem.Corner.val_one]; rfl

private lemma cong_e0_mul_e1 (M : Matrix (Fin 2) (Fin 2) ℤ) :
    (congIdem 0).1 * M * (congIdem 1).1 = !![0, M 0 1; 0, 0] := by
  ext p q
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases p <;> fin_cases q <;> simp [congIdem]

private lemma cong_e1_mul_e0 (M : Matrix (Fin 2) (Fin 2) ℤ) :
    (congIdem 1).1 * M * (congIdem 0).1 = !![0, 0; M 1 0, 0] := by
  ext p q
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases p <;> fin_cases q <;> simp [congIdem]

private lemma congGMAStructure_partitionTraceIdeal (hd : ∀ i : Fin 2, 0 < ![1, 1] i) :
    congGMAStructure.partitionTraceIdeal hd ![true, false] = Ideal.span {(2 : ℤ)} := by
  have h0_val := congGMAStructure_rankOneIdem_val 0 hd
  have h1_val := congGMAStructure_rankOneIdem_val 1 hd
  apply le_antisymm
  · rw [GMAStructure.partitionTraceIdeal_le_iff]
    intro i j hij
    suffices h01 : congGMAStructure.traceIdeal hd 0 1 ≤ Ideal.span {(2 : ℤ)} by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact h01
      · change congGMAStructure.traceIdeal hd 1 0 ≤ _
        rw [congGMAStructure.traceIdeal_symm hd 1 0]; exact h01
      · exact absurd rfl hij
    rw [congGMAStructure.traceIdeal_eq_span hd 0 1, Ideal.span_le]
    rintro a ⟨x, y, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    have hx : x.1.1 = !![0, x.1.1 0 1; 0, 0] := by
      have h := congrArg (fun r : congSubalg ↦ r.1)
        ((congGMAStructure.mem_blockModule_iff hd 0 1 x.1).mp x.2)
      change (congGMAStructure.rankOneIdem hd 0).1 * x.1.1 *
        (congGMAStructure.rankOneIdem hd 1).1 = x.1.1 at h
      rw [h0_val, h1_val, cong_e0_mul_e1] at h
      exact h.symm
    have hy : y.1.1 = !![0, 0; y.1.1 1 0, 0] := by
      have h := congrArg (fun r : congSubalg ↦ r.1)
        ((congGMAStructure.mem_blockModule_iff hd 1 0 y.1).mp y.2)
      change (congGMAStructure.rankOneIdem hd 1).1 * y.1.1 *
        (congGMAStructure.rankOneIdem hd 0).1 = y.1.1 at h
      rw [h0_val, h1_val, cong_e1_mul_e0] at h
      exact h.symm
    have hval : congGMAStructure.diagBlockEquiv hd 0
        (congGMAStructure.structMap hd 0 1 0 (x ⊗ₜ[ℤ] y)) = x.1.1 0 1 * y.1.1 1 0 := by
      set m : ℤ := congGMAStructure.diagBlockEquiv hd 0
        (congGMAStructure.structMap hd 0 1 0 (x ⊗ₜ[ℤ] y))
      have h := congrArg (fun r : congSubalg ↦ r.1 0 0)
        (congrArg Subtype.val ((congGMAStructure.diagBlockEquiv hd 0).symm_apply_apply
          (congGMAStructure.structMap hd 0 1 0 (x ⊗ₜ[ℤ] y))))
      rw [congGMAStructure.val_diagBlockEquiv_symm, congGMAStructure.val_structMap_tmul] at h
      change (m • (congGMAStructure.rankOneIdem hd 0).1) 0 0 = (x.1.1 * y.1.1) 0 0 at h
      rw [Matrix.smul_apply, smul_eq_mul, h0_val, hx, hy] at h
      simpa [congIdem, Matrix.mul_apply, Fin.sum_univ_two] using h
    rw [hval]
    exact dvd_mul_of_dvd_right y.1.2 (x.1.1 0 1)
  · rw [Ideal.span_le]
    rintro a ha
    rw [Set.mem_singleton_iff] at ha; subst ha
    let x₀ : congGMAStructure.blockModule hd 0 1 :=
      ⟨⟨!![0, 1; 0, 0], ⟨0, by decide⟩⟩, by
        rw [congGMAStructure.mem_blockModule_iff]
        apply Subtype.ext
        change (congGMAStructure.rankOneIdem hd 0).1 * !![0, 1; 0, 0] *
          (congGMAStructure.rankOneIdem hd 1).1 = !![0, 1; 0, 0]
        rw [h0_val, h1_val]
        ext p q; fin_cases p <;> fin_cases q <;> decide⟩
    let y₀ : congGMAStructure.blockModule hd 1 0 :=
      ⟨⟨!![0, 0; 2, 0], ⟨1, by decide⟩⟩, by
        rw [congGMAStructure.mem_blockModule_iff]
        apply Subtype.ext
        change (congGMAStructure.rankOneIdem hd 1).1 * !![0, 0; 2, 0] *
          (congGMAStructure.rankOneIdem hd 0).1 = !![0, 0; 2, 0]
        rw [h0_val, h1_val]
        ext p q; fin_cases p <;> fin_cases q <;> decide⟩
    have h2 : congGMAStructure.diagBlockEquiv hd 0
        (congGMAStructure.structMap hd 0 1 0 (x₀ ⊗ₜ[ℤ] y₀)) = 2 := by
      set m : ℤ := congGMAStructure.diagBlockEquiv hd 0
        (congGMAStructure.structMap hd 0 1 0 (x₀ ⊗ₜ[ℤ] y₀))
      have h := congrArg (fun r : congSubalg ↦ r.1 0 0)
        (congrArg Subtype.val ((congGMAStructure.diagBlockEquiv hd 0).symm_apply_apply
          (congGMAStructure.structMap hd 0 1 0 (x₀ ⊗ₜ[ℤ] y₀))))
      rw [congGMAStructure.val_diagBlockEquiv_symm, congGMAStructure.val_structMap_tmul] at h
      change (m • (congGMAStructure.rankOneIdem hd 0).1) 0 0 = (x₀.1.1 * y₀.1.1) 0 0 at h
      rw [Matrix.smul_apply, smul_eq_mul, h0_val] at h
      simpa [congIdem, x₀, y₀, Matrix.mul_apply, Fin.sum_univ_two] using h
    have hmem : (2 : ℤ) ∈ congGMAStructure.traceIdeal hd 0 1 := by
      rw [congGMAStructure.traceIdeal_def]; exact ⟨x₀ ⊗ₜ[ℤ] y₀, h2⟩
    have hle : congGMAStructure.traceIdeal hd 0 1 ≤
        congGMAStructure.partitionTraceIdeal hd ![true, false] :=
      (congGMAStructure.partitionTraceIdeal_le_iff hd ![true, false] _).mp le_rfl 0 1 (by decide)
    exact hle hmem

/-- Concrete non-vacuity witness: on the congruence GMA `[[ℤ, ℤ], [2ℤ, ℤ]]` over `ℤ` equipped with
its canonical degree-2 determinant law and the nontrivial partition `![true, false]`, the partition
trace ideal equals `2ℤ`; hence the determinant law is reducible modulo `2ℤ` and not reducible
modulo `0`. -/
theorem exists_nontrivial_reducibility_ideal_int :
    ∃ (R : Type) (_ : Ring R) (_ : Algebra ℤ R)
      (E : GMAStructure ℤ R ![1, 1]) (hd : ∀ i, 0 < ![1, 1] i)
      (D : PolynomialLaw.DeterminantLaw ℤ R (∑ i : Fin 2, ![1, 1] i))
      (P : Fin 2 → Bool),
      IsCompatibleDetLaw D E ∧
      E.partitionTraceIdeal hd P = Ideal.span {(2 : ℤ)} ∧
      IsReducibleAlong D E P (Ideal.span {(2 : ℤ)}) ∧
      ¬ IsReducibleAlong D E P ⊥ := by
  have hd : ∀ i : Fin 2, 0 < ![1, 1] i := fun i ↦ by fin_cases i <;> decide
  have hpart := congGMAStructure_partitionTraceIdeal hd
  refine ⟨congSubalg, inferInstance, inferInstance, congGMAStructure, hd, congDetLaw,
    ![true, false], congDetLaw_isCompatible, hpart, ?_, ?_⟩
  · rw [isReducibleAlong_iff_partitionTraceIdeal_le congDetLaw congGMAStructure hd
      congDetLaw_isCompatible, hpart]
  · rw [isReducibleAlong_iff_partitionTraceIdeal_le congDetLaw congGMAStructure hd
      congDetLaw_isCompatible, hpart, Ideal.span_le]
    intro h
    have h2 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := h (Set.mem_singleton (2 : ℤ))
    rw [Ideal.mem_bot] at h2
    exact absurd h2 (by decide)

end MainTheorem

end

end GeneralizedMatrixAlgebra
