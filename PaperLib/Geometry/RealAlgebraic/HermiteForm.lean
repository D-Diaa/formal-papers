/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Trace.Basic
public import TauCeti.LinearAlgebra.Matrix.Signature

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.LocalRing.Basic
import TauCeti.Analysis.Matrix.HermitianSignature.Basic

/-!
# Hermite Quadratic Form and Real Root Counting

This module develops the Hermite trace-matrix formulation of real and complex root counting for
finite-dimensional commutative `ℝ`-algebras and zero-dimensional ideals in real multivariate
polynomial rings, together with the characteristic-polynomial signature identity for real
symmetric matrices.

## Main results

* `MvPolynomial.finite_zeroLocus_complex_iff_finiteDimensional`: a real polynomial ideal `J` in
  finitely many variables has a finite complex zero locus if and only if the quotient algebra
  `MvPolynomial σ ℝ ⧸ J` is finite-dimensional over `ℝ`.
* `Algebra.isSymm_traceMatrix`, `Algebra.traceMatrix_apply_eq_matrix_trace`,
  `Algebra.rank_traceMatrix_eq_of_basis`, `Algebra.signature_traceMatrix_eq_of_basis`: symmetry,
  multiplication-operator trace formula, and basis-independence of rank and signature for the
  trace (Hermite) matrix `Algebra.traceMatrix`.
* `Algebra.rank_traceMatrix_eq_card_algHom_complex` and
  `Algebra.signature_traceMatrix_eq_card_algHom_real`: for any finite-dimensional commutative
  `ℝ`-algebra `A` with basis `b`, the rank of `Algebra.traceMatrix ℝ b` counts the `ℝ`-algebra
  homomorphisms `A →ₐ[ℝ] ℂ`, and its signature counts the `ℝ`-algebra homomorphisms `A →ₐ[ℝ] ℝ`.
* `MvPolynomial.rank_hermiteMatrix_eq_ncard_zeroLocus_complex` and
  `MvPolynomial.signature_hermiteMatrix_eq_ncard_zeroLocus_real`: for a zero-dimensional real
  polynomial ideal `J`, the rank and signature of the Hermite matrix count the complex and real
  zeros of `J` without multiplicity.
* `Matrix.IsHermitian.rank_eq_card_filter_eigenvalues_ne_zero` and
  `Matrix.IsHermitian.signature_eq_charpoly_pos_sub_neg`: the rank and signature of a real
  symmetric matrix read off its nonzero eigenvalues and the positive versus negative roots of its
  characteristic polynomial.
* `MvPolynomial.hermiteMatrix_span_X_sq_sub_one`,
  `MvPolynomial.hermiteMatrix_span_X_sq_add_one`, and `MvPolynomial.hermiteMatrix_span_X_sq`:
  explicit Hermite-matrix computations for univariate ideals with two real roots, two non-real
  conjugate roots, and a double real root.
-/

public section

open scoped Matrix

/-! ### 1. Zero-dimensionality equivalence for real polynomial ideals -/

namespace MvPolynomial

private noncomputable def algHomQuotientEquivZeroLocusAux {k K σ : Type*} [Field k] [Field K]
    [Algebra k K] (J : Ideal (MvPolynomial σ k)) :
    ((MvPolynomial σ k ⧸ J) →ₐ[k] K) ≃ zeroLocus K J where
  toFun φ :=
    ⟨fun s ↦ φ (Ideal.Quotient.mk J (X s)), by
      rw [mem_zeroLocus_iff]
      intro p hp
      have hcomp : aeval (fun s ↦ φ (Ideal.Quotient.mk J (X s))) =
          φ.comp (Ideal.Quotient.mkₐ k J) := by
        ext s
        simp
      rw [hcomp, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]⟩
  invFun x :=
    Ideal.Quotient.liftₐ J (aeval (x : σ → K)) fun p hp ↦ (mem_zeroLocus_iff.mp x.2) p hp
  left_inv φ := by
    ext y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hcomp : aeval (fun s ↦ φ (Ideal.Quotient.mk J (X s))) =
        φ.comp (Ideal.Quotient.mkₐ k J) := by
      ext s
      simp
    change aeval (fun s ↦ φ (Ideal.Quotient.mk J (X s))) p = φ (Ideal.Quotient.mk J p)
    rw [hcomp]
    rfl
  right_inv x := by
    ext s
    change aeval (x : σ → K) (X s) = (x : σ → K) s
    simp

private lemma aeval_realQuadratic_eq_zero (c : ℂ) :
    Polynomial.aeval c
      (Polynomial.X ^ 2 - Polynomial.C (2 * c.re) * Polynomial.X +
        Polynomial.C (Complex.normSq c)) = 0 := by
  have h1 : algebraMap ℝ ℂ 2 * algebraMap ℝ ℂ c.re = c + starRingEnd ℂ c := by
    change (2 : ℂ) * (c.re : ℂ) = c + starRingEnd ℂ c
    rw [Complex.add_conj]
    push_cast
    ring
  have h2 : algebraMap ℝ ℂ (Complex.normSq c) = c * starRingEnd ℂ c := by
    change ((Complex.normSq c : ℝ) : ℂ) = c * starRingEnd ℂ c
    rw [Complex.mul_conj]
  simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
  rw [h1, h2]
  ring

private lemma monic_realQuadratic (c : ℂ) :
    (Polynomial.X ^ 2 - Polynomial.C (2 * c.re) * Polynomial.X +
      Polynomial.C (Complex.normSq c)).Monic := by
  have hdeg1 : (Polynomial.C (2 * c.re) * Polynomial.X).degree <
      (Polynomial.X ^ 2 : Polynomial ℝ).degree := by
    calc (Polynomial.C (2 * c.re) * Polynomial.X).degree
        ≤ (Polynomial.C (2 * c.re)).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
      _ < 2 := by norm_num
      _ = (Polynomial.X ^ 2 : Polynomial ℝ).degree := by simp
  have hsub : (Polynomial.X ^ 2 - Polynomial.C (2 * c.re) * Polynomial.X).Monic :=
    (Polynomial.monic_X_pow 2).sub_of_left hdeg1
  have hdeg2 : (Polynomial.C (Complex.normSq c)).degree <
      (Polynomial.X ^ 2 - Polynomial.C (2 * c.re) * Polynomial.X).degree := by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg1]
    calc (Polynomial.C (Complex.normSq c)).degree
        ≤ 0 := Polynomial.degree_C_le
      _ < 2 := by norm_num
      _ = (Polynomial.X ^ 2 : Polynomial ℝ).degree := by simp
  exact hsub.add_of_left hdeg2

private lemma isIntegral_mk_X_of_finite_zeroLocus {σ : Type*} [Finite σ]
    {J : Ideal (MvPolynomial σ ℝ)} (hfin : (zeroLocus ℂ J).Finite) (s : σ) :
    IsIntegral ℝ (Ideal.Quotient.mk J (X s)) := by
  classical
  let S : Finset ℂ := (hfin.image (fun x : σ → ℂ ↦ x s)).toFinset
  let q : Polynomial ℝ := ∏ c ∈ S,
    (Polynomial.X ^ 2 - Polynomial.C (2 * c.re) * Polynomial.X +
      Polynomial.C (Complex.normSq c))
  have hq_monic : q.Monic := Polynomial.monic_prod_of_monic _ _ fun c _ ↦ monic_realQuadratic c
  let p : MvPolynomial σ ℝ := Polynomial.aeval (X s) q
  have hp_vanish : p ∈ vanishingIdeal ℝ (zeroLocus ℂ J) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    have hxs : x s ∈ S := by
      simp only [S, Set.Finite.mem_toFinset, Set.mem_image]
      exact ⟨x, hx, rfl⟩
    have haeval : aeval x p = Polynomial.aeval (x s) q := by
      dsimp only [p]
      rw [← Polynomial.aeval_algHom_apply]
      simp
    rw [haeval]
    simp only [q, map_prod]
    exact Finset.prod_eq_zero hxs (aeval_realQuadratic_eq_zero (x s))
  rw [vanishingIdeal_zeroLocus_eq_radical (K := ℂ) J] at hp_vanish
  obtain ⟨m, hm⟩ := hp_vanish
  refine ⟨q ^ m, hq_monic.pow m, ?_⟩
  rw [← Polynomial.aeval_def]
  have hmk : Polynomial.aeval (Ideal.Quotient.mk J (X s)) (q ^ m) =
      Ideal.Quotient.mk J (p ^ m) := by
    change Polynomial.aeval ((Ideal.Quotient.mkₐ ℝ J) (X s)) (q ^ m) =
      (Ideal.Quotient.mkₐ ℝ J) (p ^ m)
    rw [Polynomial.aeval_algHom_apply]
    simp [p, map_pow]
  rw [hmk, Ideal.Quotient.eq_zero_iff_mem]
  exact hm

/-- **Zero-dimensionality equivalence**: an ideal `J` in a real multivariate polynomial ring in
finitely many variables has a finite complex zero locus if and only if the quotient algebra
`MvPolynomial σ ℝ ⧸ J` is finite-dimensional over `ℝ`. -/
theorem finite_zeroLocus_complex_iff_finiteDimensional {σ : Type*} [Finite σ]
    (J : Ideal (MvPolynomial σ ℝ)) :
    (zeroLocus ℂ J).Finite ↔ FiniteDimensional ℝ (MvPolynomial σ ℝ ⧸ J) := by
  classical
  constructor
  · intro hfin
    have _ : Algebra.FiniteType ℝ (MvPolynomial σ ℝ ⧸ J) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℝ J) Ideal.Quotient.mk_surjective
    have _ : Algebra.IsIntegral ℝ (MvPolynomial σ ℝ ⧸ J) := by
      refine ⟨fun y ↦ ?_⟩
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
      induction f using MvPolynomial.induction_on with
      | C r =>
        change IsIntegral ℝ (algebraMap ℝ (MvPolynomial σ ℝ ⧸ J) r)
        exact isIntegral_algebraMap
      | add p q hp hq =>
        rw [map_add]
        exact hp.add hq
      | mul_X p s hp =>
        rw [map_mul]
        exact hp.mul (isIntegral_mk_X_of_finite_zeroLocus hfin s)
    exact Algebra.IsIntegral.finite
  · intro hfd
    have hcoord : ∀ s : σ, ∃ r : Finset ℂ, ∀ x ∈ zeroLocus ℂ J, x s ∈ (r : Set ℂ) := by
      intro s
      obtain ⟨p, hp_monic, hp_eval⟩ :=
        Algebra.IsIntegral.isIntegral (R := ℝ) (Ideal.Quotient.mk J (X s))
      refine ⟨(p.map (algebraMap ℝ ℂ)).roots.toFinset, fun x hx ↦ ?_⟩
      simp only [Finset.mem_coe, Multiset.mem_toFinset]
      have hne : p.map (algebraMap ℝ ℂ) ≠ 0 := (hp_monic.map (algebraMap ℝ ℂ)).ne_zero
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_map,
        ← Polynomial.aeval_def]
      let φ : (MvPolynomial σ ℝ ⧸ J) →ₐ[ℝ] ℂ :=
        (algHomQuotientEquivZeroLocusAux J).symm ⟨x, hx⟩
      have hφs : φ (Ideal.Quotient.mk J (X s)) = x s := by
        change aeval x (X s) = x s
        simp
      rw [← hφs, Polynomial.aeval_algHom_apply, Polynomial.aeval_def, hp_eval, map_zero]
    choose r hr using hcoord
    have hsub : zeroLocus ℂ J ⊆ Set.univ.pi (fun s : σ ↦ (r s : Set ℂ)) := by
      intro x hx s _
      exact hr s x hx
    exact (Set.Finite.pi fun s ↦ (r s).finite_toSet).subset hsub

end MvPolynomial

/-! ### 2. Hermite trace matrix: symmetry, trace formula, and basis-independence -/

namespace Algebra

/-- The trace (Hermite) matrix `Algebra.traceMatrix R b` of a commutative `R`-algebra is
symmetric. -/
theorem isSymm_traceMatrix {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] (b : ι → A) :
    (Algebra.traceMatrix R b).IsSymm := by
  ext i j
  simp [Matrix.transpose_apply, Algebra.traceMatrix_apply, Algebra.traceForm_apply, mul_comm]

/-- Each entry `(i, j)` of the trace (Hermite) matrix equals the matrix trace of the left
multiplication operator by `b i * b j` expressed in the basis `b`. -/
theorem traceMatrix_apply_eq_matrix_trace {K A ι : Type*} [Field K] [CommRing A] [Algebra K A]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K A) (i j : ι) :
    Algebra.traceMatrix K b i j =
      Matrix.trace (LinearMap.toMatrix b b (Algebra.lmul K A (b i * b j))) := by
  rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Algebra.trace_apply,
    LinearMap.trace_eq_matrix_trace K b]

private lemma traceMatrix_change_of_basis {K A ι : Type*} [Field K] [CommRing A] [Algebra K A]
    [Fintype ι] (b₁ b₂ : Module.Basis ι K A) :
    Algebra.traceMatrix K b₂ =
      (b₁.toMatrix b₂)ᵀ * Algebra.traceMatrix K b₁ * b₁.toMatrix b₂ := by
  classical
  have hvec : (b₂ : ι → A) = (b₁ : ι → A) ᵥ* (b₁.toMatrix b₂).map (algebraMap K A) := by
    ext j
    rw [Matrix.vecMul, dotProduct]
    conv_lhs => rw [← b₁.sum_repr (b₂ j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Module.Basis.toMatrix_apply, Algebra.smul_def, mul_comm]
  conv_lhs => rw [hvec]
  exact Algebra.traceMatrix_of_matrix_vecMul b₁ (b₁.toMatrix b₂)

private lemma isUnit_det_toMatrix_basis {K A ι : Type*} [Field K] [CommRing A] [Algebra K A]
    [Fintype ι] [DecidableEq ι] (b₁ b₂ : Module.Basis ι K A) :
    IsUnit (b₁.toMatrix b₂).det := by
  have hmul : (b₁.toMatrix b₂ * b₂.toMatrix b₁).det = 1 := by
    rw [b₁.toMatrix_mul_toMatrix_flip b₂, Matrix.det_one]
  rw [Matrix.det_mul] at hmul
  exact isUnit_iff_exists_inv.mpr ⟨_, hmul⟩

/-- The rank of `Algebra.traceMatrix K b` is independent of the choice of finite `K`-basis `b`. -/
theorem rank_traceMatrix_eq_of_basis {K A ι κ : Type*} [Field K] [CommRing A] [Algebra K A]
    [Fintype ι] [Fintype κ]
    (b₁ : Module.Basis ι K A) (b₂ : Module.Basis κ K A) :
    (Algebra.traceMatrix K b₁).rank = (Algebra.traceMatrix K b₂).rank := by
  classical
  have hcard : Fintype.card κ = Fintype.card ι := by
    rw [← Module.finrank_eq_card_basis b₂, ← Module.finrank_eq_card_basis b₁]
  let e : κ ≃ ι := Fintype.equivOfCardEq hcard
  let b₂' : Module.Basis ι K A := b₂.reindex e
  have hreidx : (Algebra.traceMatrix K b₂').rank = (Algebra.traceMatrix K b₂).rank := by
    rw [Algebra.traceMatrix_reindex, Matrix.rank_reindex]
  rw [← hreidx, traceMatrix_change_of_basis b₁ b₂']
  have hP : IsUnit (b₁.toMatrix b₂').det := isUnit_det_toMatrix_basis b₁ b₂'
  have hPt : IsUnit (b₁.toMatrix b₂')ᵀ.det := by rwa [Matrix.det_transpose]
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hP,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hPt]

/-- The signature of `Algebra.traceMatrix K b` over a linearly ordered field `K` is independent of
the choice of finite `K`-basis `b`. -/
theorem signature_traceMatrix_eq_of_basis {K A ι κ : Type*} [Field K] [LinearOrder K]
    [CommRing A] [Algebra K A] [Fintype ι] [Fintype κ]
    (b₁ : Module.Basis ι K A) (b₂ : Module.Basis κ K A) :
    (Algebra.traceMatrix K b₁).signature = (Algebra.traceMatrix K b₂).signature := by
  classical
  have hcard : Fintype.card κ = Fintype.card ι := by
    rw [← Module.finrank_eq_card_basis b₂, ← Module.finrank_eq_card_basis b₁]
  let e : κ ≃ ι := Fintype.equivOfCardEq hcard
  let b₂' : Module.Basis ι K A := b₂.reindex e
  have hreidx : (Algebra.traceMatrix K b₂').signature = (Algebra.traceMatrix K b₂).signature := by
    rw [Algebra.traceMatrix_reindex]
    exact Matrix.signature_submatrix_equiv_self e (Algebra.traceMatrix K b₂)
  rw [← hreidx, traceMatrix_change_of_basis b₁ b₂']
  have hPt : IsUnit (b₁.toMatrix b₂')ᵀ.det := by
    rw [Matrix.det_transpose]
    exact isUnit_det_toMatrix_basis b₁ b₂'
  simpa [Matrix.transpose_transpose] using
    (Matrix.signature_congr hPt (Algebra.traceMatrix K b₁)).symm

/-! ### 3. Hermite's root-counting theorem for finite-dimensional commutative `ℝ`-algebras -/

private lemma traceMatrix_map_algEquiv {K A B ι : Type*} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] (e : A ≃ₐ[K] B) (b : Module.Basis ι K A) :
    Algebra.traceMatrix K (b.map e.toLinearEquiv) = Algebra.traceMatrix K b := by
  ext i j
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Module.Basis.map_apply,
    AlgEquiv.coe_toLinearEquiv, ← map_mul e]
  exact Algebra.trace_eq_of_algEquiv e (b i * b j)

private lemma rank_fromBlocks_zero {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ]
    (M₁ : Matrix ι ι K) (M₂ : Matrix κ κ K) :
    (Matrix.fromBlocks M₁ 0 0 M₂).rank = M₁.rank + M₂.rank := by
  classical
  have hmul : (Matrix.fromBlocks M₁ 0 0 M₂).mulVecLin =
      (LinearEquiv.sumArrowLequivProdArrow ι κ K K).symm.toLinearMap ∘ₗ
        (LinearMap.prodMap M₁.mulVecLin M₂.mulVecLin) ∘ₗ
        (LinearEquiv.sumArrowLequivProdArrow ι κ K K).toLinearMap := by
    apply LinearMap.ext
    intro v
    ext i
    cases i with
    | inl i₁ =>
      change ((Matrix.fromBlocks M₁ 0 0 M₂) *ᵥ v) (Sum.inl i₁) =
        (M₁ *ᵥ (v ∘ Sum.inl)) i₁
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    | inr i₂ =>
      change ((Matrix.fromBlocks M₁ 0 0 M₂) *ᵥ v) (Sum.inr i₂) =
        (M₂ *ᵥ (v ∘ Sum.inr)) i₂
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  let eProd : ↥(M₁.mulVecLin.range.prod M₂.mulVecLin.range) ≃ₗ[K]
      (↥M₁.mulVecLin.range × ↥M₂.mulVecLin.range) :=
    { toFun := fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun := fun p ↦ ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  change Module.finrank K (LinearMap.range (Matrix.fromBlocks M₁ 0 0 M₂).mulVecLin) =
    Module.finrank K (LinearMap.range M₁.mulVecLin) +
      Module.finrank K (LinearMap.range M₂.mulVecLin)
  rw [hmul, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
    LinearEquiv.finrank_map_eq, LinearMap.range_prodMap, eProd.finrank_eq, Module.finrank_prod]

private lemma traceMatrix_prod {K A₁ A₂ ι₁ ι₂ : Type*} [Field K] [CommRing A₁] [Algebra K A₁]
    [CommRing A₂] [Algebra K A₂] [Finite ι₁] [Finite ι₂]
    (b₁ : Module.Basis ι₁ K A₁) (b₂ : Module.Basis ι₂ K A₂) :
    Algebra.traceMatrix K (b₁.prod b₂) =
      Matrix.fromBlocks (Algebra.traceMatrix K b₁) 0 0 (Algebra.traceMatrix K b₂) := by
  classical
  have _ : Fintype ι₁ := Fintype.ofFinite ι₁
  have _ : Fintype ι₂ := Fintype.ofFinite ι₂
  have htr : ∀ (a₁ : A₁) (a₂ : A₂),
      Algebra.trace K (A₁ × A₂) (a₁, a₂) = Algebra.trace K A₁ a₁ + Algebra.trace K A₂ a₂ := by
    intro a₁ a₂
    rw [Algebra.trace_apply, Algebra.trace_apply, Algebra.trace_apply,
      LinearMap.trace_eq_matrix_trace K (b₁.prod b₂),
      LinearMap.trace_eq_matrix_trace K b₁, LinearMap.trace_eq_matrix_trace K b₂]
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, LinearMap.toMatrix_apply]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Module.Basis.prod_apply, Module.Basis.prod_repr_inl]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Module.Basis.prod_apply, Module.Basis.prod_repr_inr]
  ext i j
  cases i with
  | inl i₁ =>
    cases j with
    | inl j₁ =>
      simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Matrix.fromBlocks_apply₁₁, htr]
    | inr j₂ =>
      simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Matrix.fromBlocks_apply₁₂, htr]
  | inr i₂ =>
    cases j with
    | inl j₁ =>
      simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Matrix.fromBlocks_apply₂₁, htr]
    | inr j₂ =>
      simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Matrix.fromBlocks_apply₂₂, htr]

private noncomputable def algHomProdEquivSum {K A₁ A₂ L : Type*} [CommRing K] [CommRing A₁]
    [Algebra K A₁] [CommRing A₂] [Algebra K A₂] [Field L] [DecidableEq L] [Algebra K L] :
    ((A₁ × A₂) →ₐ[K] L) ≃ (A₁ →ₐ[K] L) ⊕ (A₂ →ₐ[K] L) where
  toFun φ :=
    if h : φ (1, 0) = 1 then
      Sum.inl
        { toFun := fun x ↦ φ (x, 0)
          map_one' := h
          map_mul' := fun x y ↦ by rw [← map_mul]; simp
          map_zero' := map_zero φ
          map_add' := fun x y ↦ by rw [← map_add]; simp
          commutes' := fun r ↦ by
            have hmul : (algebraMap K A₁ r, (0 : A₂)) = algebraMap K (A₁ × A₂) r * (1, 0) := by
              ext <;> simp
            rw [hmul, map_mul, AlgHom.commutes, h, mul_one] }
    else
      Sum.inr
        { toFun := fun y ↦ φ (0, y)
          map_one' := by
            have h00 : ((1 : A₁), (0 : A₂)) * (0, 1) = 0 := by ext <;> simp
            have hmul0 : φ (1, 0) * φ (0, 1) = 0 := by rw [← map_mul, h00, map_zero]
            have hadd : φ (1, 0) + φ (0, 1) = 1 := by
              rw [← map_add]
              have : ((1 : A₁), (0 : A₂)) + (0, 1) = 1 := by ext <;> simp
              rw [this, map_one]
            rcases mul_eq_zero.mp hmul0 with h0 | h1
            · simpa [h0] using hadd
            · exact False.elim (h (by simpa [h1] using hadd))
          map_mul' := fun x y ↦ by rw [← map_mul]; simp
          map_zero' := map_zero φ
          map_add' := fun x y ↦ by rw [← map_add]; simp
          commutes' := fun r ↦ by
            have h00 : ((1 : A₁), (0 : A₂)) * (0, 1) = 0 := by ext <;> simp
            have hmul0 : φ (1, 0) * φ (0, 1) = 0 := by rw [← map_mul, h00, map_zero]
            have hadd : φ (1, 0) + φ (0, 1) = 1 := by
              rw [← map_add]
              have : ((1 : A₁), (0 : A₂)) + (0, 1) = 1 := by ext <;> simp
              rw [this, map_one]
            have h01 : φ (0, 1) = 1 := by
              rcases mul_eq_zero.mp hmul0 with h0 | h1
              · simpa [h0] using hadd
              · exact False.elim (h (by simpa [h1] using hadd))
            have hmul : ((0 : A₁), algebraMap K A₂ r) = algebraMap K (A₁ × A₂) r * (0, 1) := by
              ext <;> simp
            rw [hmul, map_mul, AlgHom.commutes, h01, mul_one] }
  invFun s := match s with
    | Sum.inl ψ => ψ.comp (AlgHom.fst K A₁ A₂)
    | Sum.inr ψ => ψ.comp (AlgHom.snd K A₁ A₂)
  left_inv φ := by
    have h00 : ((1 : A₁), (0 : A₂)) * (0, 1) = 0 := by ext <;> simp
    have hmul : φ (1, 0) * φ (0, 1) = 0 := by rw [← map_mul, h00, map_zero]
    have hadd : φ (1, 0) + φ (0, 1) = 1 := by
      rw [← map_add]
      have : ((1 : A₁), (0 : A₂)) + (0, 1) = 1 := by ext <;> simp
      rw [this, map_one]
    rcases mul_eq_zero.mp hmul with h0 | h1
    · have hne : φ (1, 0) ≠ 1 := by rw [h0]; exact zero_ne_one
      simp only [hne, ↓reduceDIte]
      ext ⟨x, y⟩
      change φ (0, y) = φ (x, y)
      have h10x : φ (x, 0) = 0 := by
        have hx : (x, (0 : A₂)) = (x, 0) * (1, 0) := by ext <;> simp
        rw [hx, map_mul, h0, mul_zero]
      have hxy : (x, y) = (x, 0) + (0, y) := by ext <;> simp
      rw [hxy, map_add, h10x, zero_add]
    · have h10 : φ (1, 0) = 1 := by simpa [h1] using hadd
      simp only [h10, ↓reduceDIte]
      ext ⟨x, y⟩
      change φ (x, 0) = φ (x, y)
      have h01y : φ (0, y) = 0 := by
        have hy : ((0 : A₁), y) = (0, y) * (0, 1) := by ext <;> simp
        rw [hy, map_mul, h1, mul_zero]
      have hxy : (x, y) = (x, 0) + (0, y) := by ext <;> simp
      rw [hxy, map_add, h01y, add_zero]
  right_inv s := by
    cases s with
    | inl ψ =>
      have h1 : (ψ.comp (AlgHom.fst K A₁ A₂)) (1, 0) = 1 := by simp
      dsimp only
      simp only [h1, ↓reduceDIte]
      congr 1
    | inr ψ =>
      have h0 : (ψ.comp (AlgHom.snd K A₁ A₂)) (1, 0) ≠ 1 := by simp
      dsimp only
      simp only [h0, ↓reduceDIte]
      congr 1

private lemma real_field_equiv_real_or_complex {L : Type*} [Field L] [Algebra ℝ L]
    [FiniteDimensional ℝ L] :
    Nonempty (L ≃ₐ[ℝ] ℝ) ∨ Nonempty (L ≃ₐ[ℝ] ℂ) := by
  have _ : Algebra.IsAlgebraic ℝ L := Algebra.IsAlgebraic.of_finite ℝ L
  let φ : L →ₐ[ℝ] ℂ := IsAlgClosed.lift
  have hfin_pos : 0 < Module.finrank ℝ L := Module.finrank_pos
  have hfin_le : Module.finrank ℝ L ≤ 2 := by
    have hle := LinearMap.finrank_le_finrank_of_injective (f := φ.toLinearMap) φ.injective
    rwa [Complex.finrank_real_complex] at hle
  have hcases : Module.finrank ℝ L = 1 ∨ Module.finrank ℝ L = 2 := by omega
  rcases hcases with h1 | h2
  · left
    have hsurj : Function.Surjective (Algebra.ofId ℝ L).toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [Module.finrank_self, h1])).mp (Algebra.ofId ℝ L).injective
    exact ⟨(AlgEquiv.ofBijective (Algebra.ofId ℝ L) ⟨(Algebra.ofId ℝ L).injective, hsurj⟩).symm⟩
  · right
    have hsurj : Function.Surjective φ.toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [h2, Complex.finrank_real_complex])).mp φ.injective
    exact ⟨AlgEquiv.ofBijective φ ⟨φ.injective, hsurj⟩⟩

private noncomputable def algHomQuotientEquivOfIsNilpotent {K B L : Type*} [CommRing K]
    [CommRing B] [Algebra K B] [Field L] [Algebra K L] (𝔪 : Ideal B) (h𝔪 : IsNilpotent 𝔪) :
    (B →ₐ[K] L) ≃ ((B ⧸ 𝔪) →ₐ[K] L) where
  toFun φ :=
    Ideal.Quotient.liftₐ 𝔪 φ fun a ha ↦ by
      obtain ⟨n, hn⟩ := h𝔪
      rw [Ideal.zero_eq_bot] at hn
      have ha_pow : a ^ n = 0 := by
        rw [← Ideal.mem_bot, ← hn]
        exact Ideal.pow_mem_pow ha n
      have hφ_pow : (φ a) ^ n = 0 := by
        rw [← map_pow, ha_pow, map_zero]
      exact eq_zero_of_pow_eq_zero hφ_pow
  invFun ψ := ψ.comp (Ideal.Quotient.mkₐ K 𝔪)
  left_inv φ := by ext a; rfl
  right_inv ψ := by
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl

private lemma card_algHom_complex_real : Nat.card (ℂ →ₐ[ℝ] ℝ) = 0 := by
  have _ : IsEmpty (ℂ →ₐ[ℝ] ℝ) := ⟨fun φ ↦ by
    have h1 : (φ Complex.I) ^ 2 = -1 := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    have h2 : 0 ≤ (φ Complex.I) ^ 2 := sq_nonneg _
    linarith⟩
  exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

private lemma card_algHom_complex_complex : Nat.card (ℂ →ₐ[ℝ] ℂ) = 2 := by
  have heq : (Set.univ : Set (ℂ →ₐ[ℝ] ℂ)) = {AlgHom.id ℝ ℂ, Complex.conjAe.toAlgHom} := by
    ext φ
    simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
    have hsq : (φ Complex.I) ^ 2 = -1 := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    have hfact : (φ Complex.I - Complex.I) * (φ Complex.I + Complex.I) = 0 := by
      linear_combination hsq - Complex.I_sq
    rcases mul_eq_zero.mp hfact with hI | hnegI
    · left
      apply Complex.algHom_ext
      exact sub_eq_zero.mp hI
    · right
      apply Complex.algHom_ext
      have hconjI : Complex.conjAe.toAlgHom Complex.I = -Complex.I := by
        change Complex.conjAe Complex.I = -Complex.I
        rw [Complex.conjAe_coe]
        exact Complex.conj_I
      rw [hconjI]
      exact eq_neg_of_add_eq_zero_left hnegI
  have hne : (AlgHom.id ℝ ℂ : ℂ →ₐ[ℝ] ℂ) ≠ Complex.conjAe.toAlgHom := by
    intro h
    have hI := DFunLike.congr_fun h Complex.I
    have hconjI : Complex.conjAe.toAlgHom Complex.I = -Complex.I := by
      change Complex.conjAe Complex.I = -Complex.I
      rw [Complex.conjAe_coe]
      exact Complex.conj_I
    rw [AlgHom.id_apply, hconjI] at hI
    have := congrArg Complex.im hI
    norm_num at this
  rw [← Set.ncard_univ, heq, Set.ncard_pair hne]

private lemma trace_eq_zero_of_mem_nilpotent_ideal {B : Type*} [CommRing B] [Algebra ℝ B]
    (𝔪 : Ideal B) (h𝔪 : IsNilpotent 𝔪) {ν : B} (hν : ν ∈ 𝔪) :
    Algebra.trace ℝ B ν = 0 := by
  obtain ⟨n, hn⟩ := h𝔪
  rw [Ideal.zero_eq_bot] at hn
  have hnil : IsNilpotent ν := ⟨n, by
    rw [← Ideal.mem_bot, ← hn]
    exact Ideal.pow_mem_pow hν n⟩
  exact IsNilpotent.eq_zero (Algebra.isNilpotent_trace_of_isNilpotent hnil)

private lemma exists_sq_eq_neg_one_and_residue_eq {B : Type*} [CommRing B] [Algebra ℝ B]
    [IsLocalRing B] (h𝔪 : IsNilpotent (IsLocalRing.maximalIdeal B))
    (eL : (B ⧸ IsLocalRing.maximalIdeal B) ≃ₐ[ℝ] ℂ) :
    ∃ j : B, j ^ 2 = -1 ∧ eL (Ideal.Quotient.mk (IsLocalRing.maximalIdeal B) j) = Complex.I := by
  let 𝔪 := IsLocalRing.maximalIdeal B
  have hstep : ∀ k : ℕ, ∃ u : B, u ^ 2 + 1 ∈ 𝔪 ^ (2 ^ k) ∧
      eL (Ideal.Quotient.mk 𝔪 u) = Complex.I := by
    intro k
    induction k with
    | zero =>
      obtain ⟨u₀, hu₀⟩ := Ideal.Quotient.mk_surjective (I := 𝔪) (eL.symm Complex.I)
      refine ⟨u₀, ?_, ?_⟩
      · rw [pow_zero, pow_one]
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        apply eL.injective
        simp only [map_add, map_pow, map_one, map_zero, hu₀, AlgEquiv.apply_symm_apply]
        rw [Complex.I_sq]
        ring
      · rw [hu₀, AlgEquiv.apply_symm_apply]
    | succ k ih =>
      obtain ⟨u, hu_mem, hu_res⟩ := ih
      have hu_not_mem : u ∉ 𝔪 := by
        intro hmem
        have hres0 : Ideal.Quotient.mk 𝔪 u = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
        rw [hres0, map_zero] at hu_res
        exact Complex.I_ne_zero hu_res.symm
      have hu_unit : IsUnit u := by
        rw [← IsLocalRing.notMem_maximalIdeal]
        exact hu_not_mem
      obtain ⟨v, hv⟩ := hu_unit
      let uinv : B := (v⁻¹ : Bˣ)
      have huv : u * uinv = 1 := by
        change u * (v⁻¹ : Bˣ) = 1
        rw [← hv]
        exact Units.mul_inv v
      let u' : B := (1 / 2 : ℝ) • (u - uinv)
      refine ⟨u', ?_, ?_⟩
      · have hid : u' ^ 2 + 1 = ((1 / 4 : ℝ) • uinv ^ 2) * (u ^ 2 + 1) ^ 2 := by
          dsimp only [u']
          rw [smul_pow, Algebra.smul_def, Algebra.smul_def]
          have h4 : algebraMap ℝ B ((1 / 2 : ℝ) ^ 2) = algebraMap ℝ B (1 / 4 : ℝ) := by
            congr 1; norm_num
          rw [h4]
          have hhalf : algebraMap ℝ B (1 / 4 : ℝ) * (4 : B) = 1 := by
            rw [← map_ofNat (algebraMap ℝ B) 4, ← map_mul]
            norm_num
          calc algebraMap ℝ B (1 / 4 : ℝ) * (u - uinv) ^ 2 + 1
              = algebraMap ℝ B (1 / 4 : ℝ) * (u - uinv) ^ 2 +
                  algebraMap ℝ B (1 / 4 : ℝ) * (4 : B) := by rw [hhalf]
            _ = algebraMap ℝ B (1 / 4 : ℝ) * ((u - uinv) ^ 2 + 4 * (u * uinv)) := by
                  rw [huv, mul_one, mul_add]
            _ = algebraMap ℝ B (1 / 4 : ℝ) * (u + uinv) ^ 2 := by ring
            _ = algebraMap ℝ B (1 / 4 : ℝ) * (uinv * (u ^ 2 + 1)) ^ 2 := by
                  congr 1
                  have hfac : uinv * (u ^ 2 + 1) = u + uinv := by
                    calc uinv * (u ^ 2 + 1) = (u * uinv) * u + uinv := by ring
                      _ = 1 * u + uinv := by rw [huv]
                      _ = u + uinv := by ring
                  rw [hfac]
            _ = algebraMap ℝ B (1 / 4 : ℝ) * uinv ^ 2 * (u ^ 2 + 1) ^ 2 := by ring
        rw [hid, pow_succ, pow_mul]
        have hsq : (u ^ 2 + 1) ^ 2 ∈ (𝔪 ^ 2 ^ k) ^ 2 := Ideal.pow_mem_pow hu_mem 2
        exact Ideal.mul_mem_left _ _ hsq
      · have hdiff : u' - u = -((1 / 2 : ℝ) • uinv) * (u ^ 2 + 1) := by
          dsimp only [u']
          rw [Algebra.smul_def, Algebra.smul_def]
          have h2 : algebraMap ℝ B (1 / 2 : ℝ) * (2 : B) = 1 := by
            rw [← map_ofNat (algebraMap ℝ B) 2, ← map_mul]
            norm_num
          have hfac : uinv * (u ^ 2 + 1) = u + uinv := by
            calc uinv * (u ^ 2 + 1) = (u * uinv) * u + uinv := by ring
              _ = 1 * u + uinv := by rw [huv]
              _ = u + uinv := by ring
          calc algebraMap ℝ B (1 / 2 : ℝ) * (u - uinv) - u
              = algebraMap ℝ B (1 / 2 : ℝ) * (u - uinv) -
                  algebraMap ℝ B (1 / 2 : ℝ) * (2 : B) * u := by rw [h2, one_mul]
            _ = -(algebraMap ℝ B (1 / 2 : ℝ) * (u + uinv)) := by ring
            _ = -(algebraMap ℝ B (1 / 2 : ℝ) * uinv) * (u ^ 2 + 1) := by
                  rw [← hfac]; ring
        have hmem1 : u' - u ∈ 𝔪 := by
          rw [hdiff]
          have hle : 𝔪 ^ 2 ^ k ≤ 𝔪 := Ideal.pow_le_self (by positivity)
          exact Ideal.mul_mem_left _ _ (hle hu_mem)
        have hmk : Ideal.Quotient.mk 𝔪 u' = Ideal.Quotient.mk 𝔪 u := by
          rw [Ideal.Quotient.eq]
          exact hmem1
        rw [hmk, hu_res]
  obtain ⟨n, hn⟩ := h𝔪
  rw [Ideal.zero_eq_bot] at hn
  obtain ⟨u, hu_mem, hu_res⟩ := hstep n
  have hle : 𝔪 ^ 2 ^ n ≤ 𝔪 ^ n := Ideal.pow_le_pow_right (Nat.le_of_lt (Nat.lt_two_pow_self))
  have hzero : u ^ 2 + 1 = 0 := by
    rw [← Ideal.mem_bot, ← hn]
    exact hle hu_mem
  exact ⟨u, eq_neg_of_add_eq_zero_left hzero, hu_res⟩

private lemma trace_eq_zero_of_sq_eq_neg_one {B : Type*} [CommRing B] [Algebra ℝ B]
    [FiniteDimensional ℝ B] {j : B} (hj : j ^ 2 = -1) :
    Algebra.trace ℝ B j = 0 := by
  let b := Module.finBasis ℝ B
  let M : Matrix (Fin (Module.finrank ℝ B)) (Fin (Module.finrank ℝ B)) ℝ :=
    LinearMap.toMatrix b b (Algebra.lmul ℝ B j)
  let MC : Matrix (Fin (Module.finrank ℝ B)) (Fin (Module.finrank ℝ B)) ℂ :=
    M.map (algebraMap ℝ ℂ)
  have hM2 : M * M = -1 := by
    rw [← LinearMap.toMatrix_mul]
    have hmul : (Algebra.lmul ℝ B j) * (Algebra.lmul ℝ B j) = -1 := by
      ext x
      change j * (j * x) = -x
      rw [← mul_assoc, ← sq, hj, neg_one_mul]
    rw [hmul, map_neg, LinearMap.toMatrix_one]
  have hMC2 : MC * MC = -1 := by
    change (algebraMap ℝ ℂ).mapMatrix M * (algebraMap ℝ ℂ).mapMatrix M = -1
    rw [← map_mul, hM2, map_neg, map_one]
  have htrC : (M.trace : ℂ) = MC.trace := by
    simp [MC, Matrix.trace, Matrix.diag_apply]
  have hre : ∀ r ∈ MC.charpoly.roots, r.re = 0 := by
    intro r hr
    have hroot : MC.charpoly.IsRoot r := Polynomial.isRoot_of_mem_roots hr
    have hdet : (r • (1 : Matrix _ _ ℂ) - MC).det = 0 := by
      have hev : (Polynomial.evalRingHom r).mapMatrix MC.charmatrix = r • 1 - MC := by
        ext i j
        by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]
      rw [← hev, ← RingHom.map_det]
      exact hroot
    obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hMv : MC *ᵥ v = r • v := by
      have : r • v - MC *ᵥ v = 0 := by
        simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using hv_eq
      exact (sub_eq_zero.mp this).symm
    have hsq : (r ^ 2 + 1) • v = 0 := by
      have h1 : (MC * MC) *ᵥ v = (r ^ 2) • v := by
        rw [← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_smul, hMv, smul_smul, sq]
      rw [hMC2, Matrix.neg_mulVec, Matrix.one_mulVec] at h1
      rw [add_smul, one_smul, ← h1, neg_add_cancel]
    have hr2 : r ^ 2 + 1 = 0 := (smul_eq_zero.mp hsq).resolve_right hv_ne
    have hfac : (r - Complex.I) * (r + Complex.I) = 0 := by
      linear_combination hr2 - Complex.I_sq
    rcases mul_eq_zero.mp hfac with hI | hnI
    · rw [sub_eq_zero.mp hI]; simp
    · rw [eq_neg_of_add_eq_zero_left hnI]; simp
  have hsum_re : (MC.charpoly.roots.sum).re = 0 := by
    have hmap : (MC.charpoly.roots.sum).re = (MC.charpoly.roots.map Complex.re).sum := by
      simpa using (AddMonoidHom.map_multiset_sum Complex.reAddGroupHom MC.charpoly.roots)
    rw [hmap]
    exact Multiset.sum_eq_zero fun x hx ↦ by
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
      exact hre r hr
  have htrM : M.trace = 0 := by
    have h1 : (M.trace : ℂ) = MC.charpoly.roots.sum := by
      rw [htrC, Matrix.trace_eq_sum_roots_charpoly]
    have h2 := congrArg Complex.re h1
    simpa [hsum_re] using h2
  rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace ℝ b]
  exact htrM

private lemma isNilpotent_maximalIdeal_of_finiteDimensional {B : Type*} [CommRing B] [Algebra ℝ B]
    [FiniteDimensional ℝ B] [IsLocalRing B] :
    IsNilpotent (IsLocalRing.maximalIdeal B) := by
  have _ : IsArtinianRing B := IsArtinianRing.of_finite ℝ B
  have hle : IsLocalRing.maximalIdeal B ≤ Ring.jacobson B := by
    rw [Ring.jacobson_eq_sInf_isMaximal, le_sInf_iff]
    intro M hM
    exact (IsLocalRing.eq_maximalIdeal hM).symm.le
  obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := B)
  rw [Ideal.zero_eq_bot] at hn
  refine ⟨n, ?_⟩
  rw [Ideal.zero_eq_bot, ← le_bot_iff, ← hn]
  exact Ideal.pow_right_mono hle n

private lemma local_traceMatrix_rank_and_signature {B ι : Type*} [CommRing B] [Algebra ℝ B]
    [FiniteDimensional ℝ B] [IsLocalRing B] [Fintype ι]
    (b : Module.Basis ι ℝ B) :
    (Algebra.traceMatrix ℝ b).rank = Nat.card (B →ₐ[ℝ] ℂ) ∧
      (Algebra.traceMatrix ℝ b).signature = (Nat.card (B →ₐ[ℝ] ℝ) : ℤ) := by
  classical
  let 𝔪 : Ideal B := IsLocalRing.maximalIdeal B
  have h𝔪 : IsNilpotent 𝔪 := isNilpotent_maximalIdeal_of_finiteDimensional
  let _ : Field (B ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have _ : FiniteDimensional ℝ (B ⧸ 𝔪) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℝ 𝔪).toLinearMap Ideal.Quotient.mk_surjective
  have hfin_pos : (0 : ℝ) < (Module.finrank ℝ B : ℝ) :=
    Nat.cast_pos.mpr Module.finrank_pos
  have htr1 : Algebra.trace ℝ B 1 = (Module.finrank ℝ B : ℝ) := by
    have h := Algebra.trace_algebraMap (R := ℝ) (S := B) 1
    simpa using h
  have hcardC : Nat.card (B →ₐ[ℝ] ℂ) = Nat.card ((B ⧸ 𝔪) →ₐ[ℝ] ℂ) :=
    Nat.card_congr (algHomQuotientEquivOfIsNilpotent 𝔪 h𝔪)
  have hcardR : Nat.card (B →ₐ[ℝ] ℝ) = Nat.card ((B ⧸ 𝔪) →ₐ[ℝ] ℝ) :=
    Nat.card_congr (algHomQuotientEquivOfIsNilpotent 𝔪 h𝔪)
  rw [hcardC, hcardR]
  let 𝔪Sub : Submodule ℝ B := 𝔪.restrictScalars ℝ
  let bM := Module.finBasis ℝ 𝔪Sub
  rcases real_field_equiv_real_or_complex (L := B ⧸ 𝔪) with hreal | hcomp
  · obtain ⟨eL⟩ := hreal
    have hC : Nat.card ((B ⧸ 𝔪) →ₐ[ℝ] ℂ) = 1 := by
      have heq : ((B ⧸ 𝔪) →ₐ[ℝ] ℂ) ≃ (ℝ →ₐ[ℝ] ℂ) :=
        { toFun := fun φ ↦ φ.comp eL.symm.toAlgHom
          invFun := fun ψ ↦ ψ.comp eL.toAlgHom
          left_inv := fun φ ↦ by ext x; simp
          right_inv := fun ψ ↦ by ext }
      rw [Nat.card_congr heq, Nat.card_unique]
    have hR : Nat.card ((B ⧸ 𝔪) →ₐ[ℝ] ℝ) = 1 := by
      have heq : ((B ⧸ 𝔪) →ₐ[ℝ] ℝ) ≃ (ℝ →ₐ[ℝ] ℝ) :=
        { toFun := fun φ ↦ φ.comp eL.symm.toAlgHom
          invFun := fun ψ ↦ ψ.comp eL.toAlgHom
          left_inv := fun φ ↦ by ext x; simp
          right_inv := fun ψ ↦ by ext }
      rw [Nat.card_congr heq, Nat.card_unique]
    let ψ : B →ₗ[ℝ] ℝ :=
      (eL.toLinearEquiv : (B ⧸ 𝔪) →ₗ[ℝ] ℝ).comp (Ideal.Quotient.mkₐ ℝ 𝔪).toLinearMap
    have hψ1 : ψ 1 = 1 := by simp [ψ]
    have hkerψ : ∀ x : B, x ∈ 𝔪 ↔ ψ x = 0 := fun x ↦ by
      change x ∈ 𝔪 ↔ eL (Ideal.Quotient.mk 𝔪 x) = 0
      rw [map_eq_zero_iff _ eL.injective, Ideal.Quotient.eq_zero_iff_mem]
    let eB : (ℝ × 𝔪Sub) ≃ₗ[ℝ] B :=
      { toFun := fun p ↦ p.1 • (1 : B) + (p.2 : B)
        invFun := fun x ↦ (ψ x, ⟨x - ψ x • (1 : B), by
          change x - ψ x • (1 : B) ∈ 𝔪
          rw [hkerψ, map_sub, map_smul, hψ1, smul_eq_mul, mul_one, sub_self]⟩)
        left_inv := fun ⟨r, ⟨ν, hν⟩⟩ ↦ by
          have hψν : ψ ν = 0 := (hkerψ ν).mp hν
          ext
          · simp [hψ1, hψν]
          · simp [hψ1, hψν]
        right_inv := fun x ↦ by simp
        map_add' := fun ⟨r₁, ν₁⟩ ⟨r₂, ν₂⟩ ↦ by
          simp only [Prod.fst_add, Prod.snd_add, add_smul, Submodule.coe_add]
          abel
        map_smul' := fun c ⟨r, ν⟩ ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, Submodule.coe_smul,
            smul_add, RingHom.id_apply] }
    let b0 : Module.Basis (Unit ⊕ Fin (Module.finrank ℝ 𝔪Sub)) ℝ B :=
      ((Module.Basis.singleton Unit ℝ).prod bM).map eB
    have hmat : Algebra.traceMatrix ℝ b0 =
        Matrix.diagonal (Sum.elim (fun _ ↦ (Module.finrank ℝ B : ℝ)) (fun _ ↦ 0)) := by
      ext i j
      cases i with
      | inl u =>
        cases j with
        | inl v =>
          cases u; cases v
          simpa [b0, eB, Algebra.traceMatrix_apply, Algebra.traceForm_apply] using htr1
        | inr k =>
          have hmem : (bM k : B) ∈ 𝔪 := (bM k).2
          have htr0 := trace_eq_zero_of_mem_nilpotent_ideal 𝔪 h𝔪 hmem
          simpa [b0, eB, Algebra.traceMatrix_apply, Algebra.traceForm_apply] using htr0
      | inr k =>
        cases j with
        | inl u =>
          have hmem : (bM k : B) ∈ 𝔪 := (bM k).2
          have htr0 := trace_eq_zero_of_mem_nilpotent_ideal 𝔪 h𝔪 hmem
          simpa [b0, eB, Algebra.traceMatrix_apply, Algebra.traceForm_apply] using htr0
        | inr l =>
          have hmem : (bM k : B) * (bM l : B) ∈ 𝔪 := Ideal.mul_mem_right _ _ (bM k).2
          have htr0 := trace_eq_zero_of_mem_nilpotent_ideal 𝔪 h𝔪 hmem
          simpa [b0, eB, Algebra.traceMatrix_apply, Algebra.traceForm_apply,
            Matrix.diagonal_apply] using htr0
    rw [rank_traceMatrix_eq_of_basis b b0, signature_traceMatrix_eq_of_basis b b0, hmat, hC, hR]
    refine ⟨?_, ?_⟩
    · rw [Matrix.rank_diagonal, Fintype.card_subtype]
      have hfilt : (Finset.univ.filter fun i : Unit ⊕ Fin (Module.finrank ℝ 𝔪Sub) ↦
          Sum.elim (fun _ ↦ (Module.finrank ℝ B : ℝ)) (fun _ ↦ 0) i ≠ 0) = {Sum.inl ()} := by
        ext i
        cases i with
        | inl u => cases u; simp [hfin_pos.ne']
        | inr k => simp
      rw [hfilt, Finset.card_singleton]
    · rw [Matrix.signature_diagonal, Fintype.sum_sum_type]
      simp [hfin_pos]
  · obtain ⟨eL⟩ := hcomp
    have hC : Nat.card ((B ⧸ 𝔪) →ₐ[ℝ] ℂ) = 2 := by
      have heq : ((B ⧸ 𝔪) →ₐ[ℝ] ℂ) ≃ (ℂ →ₐ[ℝ] ℂ) :=
        { toFun := fun φ ↦ φ.comp eL.symm.toAlgHom
          invFun := fun ψ ↦ ψ.comp eL.toAlgHom
          left_inv := fun φ ↦ by ext x; simp
          right_inv := fun ψ ↦ by apply Complex.algHom_ext; simp }
      rw [Nat.card_congr heq, card_algHom_complex_complex]
    have hR : Nat.card ((B ⧸ 𝔪) →ₐ[ℝ] ℝ) = 0 := by
      have heq : ((B ⧸ 𝔪) →ₐ[ℝ] ℝ) ≃ (ℂ →ₐ[ℝ] ℝ) :=
        { toFun := fun φ ↦ φ.comp eL.symm.toAlgHom
          invFun := fun ψ ↦ ψ.comp eL.toAlgHom
          left_inv := fun φ ↦ by ext x; simp
          right_inv := fun ψ ↦ by apply Complex.algHom_ext; simp }
      rw [Nat.card_congr heq, card_algHom_complex_real]
    obtain ⟨j, hj_sq, hj_res⟩ := exists_sq_eq_neg_one_and_residue_eq h𝔪 eL
    have htrj : Algebra.trace ℝ B j = 0 := trace_eq_zero_of_sq_eq_neg_one hj_sq
    have htrjj : Algebra.trace ℝ B (j * j) = -(Module.finrank ℝ B : ℝ) := by
      rw [← sq, hj_sq, map_neg, htr1]
    let ψ : B →ₗ[ℝ] ℂ :=
      (eL.toLinearEquiv : (B ⧸ 𝔪) →ₗ[ℝ] ℂ).comp (Ideal.Quotient.mkₐ ℝ 𝔪).toLinearMap
    have hψ1 : ψ 1 = 1 := by simp [ψ]
    have hψj : ψ j = Complex.I := hj_res
    have hkerψ : ∀ x : B, x ∈ 𝔪 ↔ ψ x = 0 := fun x ↦ by
      change x ∈ 𝔪 ↔ eL (Ideal.Quotient.mk 𝔪 x) = 0
      rw [map_eq_zero_iff _ eL.injective, Ideal.Quotient.eq_zero_iff_mem]
    let eB : ((Fin 2 → ℝ) × 𝔪Sub) ≃ₗ[ℝ] B :=
      { toFun := fun p ↦ p.1 0 • (1 : B) + p.1 1 • j + (p.2 : B)
        invFun := fun x ↦
          (![(ψ x).re, (ψ x).im],
            ⟨x - (ψ x).re • (1 : B) - (ψ x).im • j, by
              change x - (ψ x).re • (1 : B) - (ψ x).im • j ∈ 𝔪
              rw [hkerψ, map_sub, map_sub, map_smul, map_smul, hψ1, hψj]
              apply Complex.ext <;> simp [Complex.real_smul]⟩)
        left_inv := fun ⟨v, ⟨ν, hν⟩⟩ ↦ by
          have hψν : ψ ν = 0 := (hkerψ ν).mp hν
          have hψval : ψ (v 0 • (1 : B) + v 1 • j + ν) = (v 0 : ℂ) + (v 1 : ℂ) * Complex.I := by
            simp [map_add, map_smul, hψ1, hψj, hψν, Complex.real_smul]
          have hre : (ψ (v 0 • (1 : B) + v 1 • j + ν)).re = v 0 := by
            rw [hψval]; simp
          have him : (ψ (v 0 • (1 : B) + v 1 • j + ν)).im = v 1 := by
            rw [hψval]; simp
          ext i
          · fin_cases i
            · simpa using hre
            · simpa using him
          · change v 0 • (1 : B) + v 1 • j + ν -
                (ψ (v 0 • (1 : B) + v 1 • j + ν)).re • (1 : B) -
                (ψ (v 0 • (1 : B) + v 1 • j + ν)).im • j = ν
            rw [hre, him]
            abel
        right_inv := fun x ↦ by simp
        map_add' := fun ⟨v₁, ν₁⟩ ⟨v₂, ν₂⟩ ↦ by
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Submodule.coe_add]
          abel
        map_smul' := fun c ⟨v, ν⟩ ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_smul,
            Submodule.coe_smul, smul_add, RingHom.id_apply] }
    let b0 : Module.Basis (Fin 2 ⊕ Fin (Module.finrank ℝ 𝔪Sub)) ℝ B :=
      ((Pi.basisFun ℝ (Fin 2)).prod bM).map eB
    have hmat : Algebra.traceMatrix ℝ b0 =
        Matrix.diagonal (Sum.elim ![(Module.finrank ℝ B : ℝ), -(Module.finrank ℝ B : ℝ)]
          (fun _ ↦ 0)) := by
      ext i k
      cases i with
      | inl i₁ =>
        cases k with
        | inl k₁ =>
          fin_cases i₁ <;> fin_cases k₁
          · simpa [b0, eB, Algebra.traceMatrix_apply, Algebra.traceForm_apply] using htr1
          · simpa [b0, eB, Algebra.traceMatrix_apply, Algebra.traceForm_apply] using htrj
          · simpa [b0, eB, Algebra.traceMatrix_apply, Algebra.traceForm_apply] using htrj
          · simpa [b0, eB, Algebra.traceMatrix_apply, Algebra.traceForm_apply] using htrjj
        | inr k₂ =>
          fin_cases i₁
          · have htr0 := trace_eq_zero_of_mem_nilpotent_ideal 𝔪 h𝔪 (bM k₂).2
            simpa [b0, eB, Algebra.traceMatrix_apply, Algebra.traceForm_apply] using htr0
          · have hmem : j * (bM k₂ : B) ∈ 𝔪 := Ideal.mul_mem_left _ _ (bM k₂).2
            have htr0 := trace_eq_zero_of_mem_nilpotent_ideal 𝔪 h𝔪 hmem
            simpa [b0, eB, Algebra.traceMatrix_apply, Algebra.traceForm_apply] using htr0
      | inr i₂ =>
        cases k with
        | inl k₁ =>
          fin_cases k₁
          · have htr0 := trace_eq_zero_of_mem_nilpotent_ideal 𝔪 h𝔪 (bM i₂).2
            simpa [b0, eB, Algebra.traceMatrix_apply, Algebra.traceForm_apply] using htr0
          · have hmem : (bM i₂ : B) * j ∈ 𝔪 := Ideal.mul_mem_right _ _ (bM i₂).2
            have htr0 := trace_eq_zero_of_mem_nilpotent_ideal 𝔪 h𝔪 hmem
            simpa [b0, eB, Algebra.traceMatrix_apply, Algebra.traceForm_apply] using htr0
        | inr k₂ =>
          have hmem : (bM i₂ : B) * (bM k₂ : B) ∈ 𝔪 := Ideal.mul_mem_right _ _ (bM i₂).2
          have htr0 := trace_eq_zero_of_mem_nilpotent_ideal 𝔪 h𝔪 hmem
          simpa [b0, eB, Algebra.traceMatrix_apply, Algebra.traceForm_apply,
            Matrix.diagonal_apply] using htr0
    rw [rank_traceMatrix_eq_of_basis b b0, signature_traceMatrix_eq_of_basis b b0, hmat, hC, hR]
    refine ⟨?_, ?_⟩
    · rw [Matrix.rank_diagonal, Fintype.card_subtype]
      have hfilt : (Finset.univ.filter fun i : Fin 2 ⊕ Fin (Module.finrank ℝ 𝔪Sub) ↦
          Sum.elim ![(Module.finrank ℝ B : ℝ), -(Module.finrank ℝ B : ℝ)] (fun _ ↦ 0) i ≠ 0) =
          {Sum.inl 0, Sum.inl 1} := by
        ext i
        cases i with
        | inl i₁ =>
          fin_cases i₁ <;> simp [hfin_pos.ne']
        | inr k₂ => simp
      rw [hfilt, Finset.card_pair]
      simp
    · rw [Matrix.signature_diagonal, Fintype.sum_sum_type, Fin.sum_univ_two]
      have hneg : -(Module.finrank ℝ B : ℝ) < 0 := neg_lt_zero.mpr hfin_pos
      have hnotpos : ¬ (0 : ℝ) < -(Module.finrank ℝ B : ℝ) := not_lt.mpr hneg.le
      simp [hfin_pos, hneg, hnotpos]

private lemma finite_algHom_of_local {C : Type*} [CommRing C] [Algebra ℝ C]
    [FiniteDimensional ℝ C] [IsLocalRing C] :
    Finite (C →ₐ[ℝ] ℂ) ∧ Finite (C →ₐ[ℝ] ℝ) := by
  let 𝔪 := IsLocalRing.maximalIdeal C
  have h𝔪 : IsNilpotent 𝔪 := isNilpotent_maximalIdeal_of_finiteDimensional
  let _ : Field (C ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have _ : FiniteDimensional ℝ (C ⧸ 𝔪) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℝ 𝔪).toLinearMap Ideal.Quotient.mk_surjective
  rcases real_field_equiv_real_or_complex (L := C ⧸ 𝔪) with hreal | hcomp
  · obtain ⟨eL⟩ := hreal
    have h1C : (C →ₐ[ℝ] ℂ) ≃ (ℝ →ₐ[ℝ] ℂ) :=
      (algHomQuotientEquivOfIsNilpotent 𝔪 h𝔪).trans
        { toFun := fun φ ↦ φ.comp eL.symm.toAlgHom
          invFun := fun ψ ↦ ψ.comp eL.toAlgHom
          left_inv := fun φ ↦ by ext x; simp
          right_inv := fun ψ ↦ by ext }
    have h1R : (C →ₐ[ℝ] ℝ) ≃ (ℝ →ₐ[ℝ] ℝ) :=
      (algHomQuotientEquivOfIsNilpotent 𝔪 h𝔪).trans
        { toFun := fun φ ↦ φ.comp eL.symm.toAlgHom
          invFun := fun ψ ↦ ψ.comp eL.toAlgHom
          left_inv := fun φ ↦ by ext x; simp
          right_inv := fun ψ ↦ by ext }
    exact ⟨Finite.of_equiv _ h1C.symm, Finite.of_equiv _ h1R.symm⟩
  · obtain ⟨eL⟩ := hcomp
    have h2C : (C →ₐ[ℝ] ℂ) ≃ (ℂ →ₐ[ℝ] ℂ) :=
      (algHomQuotientEquivOfIsNilpotent 𝔪 h𝔪).trans
        { toFun := fun φ ↦ φ.comp eL.symm.toAlgHom
          invFun := fun ψ ↦ ψ.comp eL.toAlgHom
          left_inv := fun φ ↦ by ext x; simp
          right_inv := fun ψ ↦ by apply Complex.algHom_ext; simp }
    have h2R : (C →ₐ[ℝ] ℝ) ≃ (ℂ →ₐ[ℝ] ℝ) :=
      (algHomQuotientEquivOfIsNilpotent 𝔪 h𝔪).trans
        { toFun := fun φ ↦ φ.comp eL.symm.toAlgHom
          invFun := fun ψ ↦ ψ.comp eL.toAlgHom
          left_inv := fun φ ↦ by ext x; simp
          right_inv := fun ψ ↦ by apply Complex.algHom_ext; simp }
    have hfinCC : Finite (ℂ →ₐ[ℝ] ℂ) :=
      Nat.finite_of_card_ne_zero (by rw [card_algHom_complex_complex]; norm_num)
    have _ : IsEmpty (ℂ →ₐ[ℝ] ℝ) := ⟨fun φ ↦ by
      have h1 : (φ Complex.I) ^ 2 = -1 := by
        rw [← map_pow, Complex.I_sq, map_neg, map_one]
      have h2 : 0 ≤ (φ Complex.I) ^ 2 := sq_nonneg _
      linarith⟩
    exact ⟨Finite.of_equiv _ h2C.symm, Finite.of_equiv _ h2R.symm⟩

private lemma pi_fin_traceMatrix_rank_and_signature :
    ∀ (n : ℕ) (B : Fin n → Type*) [∀ i, CommRing (B i)] [∀ i, Algebra ℝ (B i)]
      [∀ i, FiniteDimensional ℝ (B i)] [∀ i, IsLocalRing (B i)],
      let b := Module.finBasis ℝ (∀ i, B i)
      Finite ((∀ i, B i) →ₐ[ℝ] ℂ) ∧ Finite ((∀ i, B i) →ₐ[ℝ] ℝ) ∧
        (Algebra.traceMatrix ℝ b).rank = Nat.card ((∀ i, B i) →ₐ[ℝ] ℂ) ∧
        (Algebra.traceMatrix ℝ b).signature = (Nat.card ((∀ i, B i) →ₐ[ℝ] ℝ) : ℤ) := by
  intro n
  induction n with
  | zero =>
    intro B _ _ _ _
    dsimp only
    have _ : Subsingleton (∀ i : Fin 0, B i) := inferInstance
    have h0 : Module.finrank ℝ (∀ i : Fin 0, B i) = 0 := Module.finrank_zero_of_subsingleton
    have _ : IsEmpty (Fin (Module.finrank ℝ (∀ i : Fin 0, B i))) := by
      rw [h0]; infer_instance
    have _ : IsEmpty ((∀ i : Fin 0, B i) →ₐ[ℝ] ℂ) := ⟨fun φ ↦
      zero_ne_one (α := ℂ) (by
        have h01 : (0 : ∀ i : Fin 0, B i) = 1 := Subsingleton.elim _ _
        rw [← map_zero φ, ← map_one φ, h01])⟩
    have _ : IsEmpty ((∀ i : Fin 0, B i) →ₐ[ℝ] ℝ) := ⟨fun φ ↦
      zero_ne_one (α := ℝ) (by
        have h01 : (0 : ∀ i : Fin 0, B i) = 1 := Subsingleton.elim _ _
        rw [← map_zero φ, ← map_one φ, h01])⟩
    refine ⟨inferInstance, inferInstance, ?_, ?_⟩
    · have hle :=
        Matrix.rank_le_card_width (Algebra.traceMatrix ℝ (Module.finBasis ℝ (∀ i : Fin 0, B i)))
      rw [Fintype.card_fin] at hle
      have hcard0 : Nat.card ((∀ i : Fin 0, B i) →ₐ[ℝ] ℂ) = 0 :=
        Nat.card_eq_zero.mpr (Or.inl inferInstance)
      omega
    · have hcard0 : Nat.card ((∀ i : Fin 0, B i) →ₐ[ℝ] ℝ) = 0 :=
        Nat.card_eq_zero.mpr (Or.inl inferInstance)
      rw [Matrix.signature_of_isEmpty, hcard0, Nat.cast_zero]
  | succ n ih =>
    intro B _ _ _ _
    classical
    dsimp only
    let e : (B 0 × ∀ i : Fin n, B i.succ) ≃ₐ[ℝ] (∀ i : Fin (n + 1), B i) :=
      { toFun := fun p i ↦ Fin.cases p.1 p.2 i
        invFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun f ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        map_mul' := fun _ _ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        map_add' := fun _ _ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        commutes' := fun _ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }
    let b0 := Module.finBasis ℝ (B 0)
    let bRest := Module.finBasis ℝ (∀ i : Fin n, B i.succ)
    let bProd := (b0.prod bRest).map e.toLinearEquiv
    have h0 := local_traceMatrix_rank_and_signature (B := B 0) b0
    obtain ⟨hRestFinC, hRestFinR, hRestRank, hRestSig⟩ := ih (fun i ↦ B i.succ)
    obtain ⟨h0FinC, h0FinR⟩ := finite_algHom_of_local (C := B 0)
    have heqC : ((∀ i : Fin (n + 1), B i) →ₐ[ℝ] ℂ) ≃
        (B 0 →ₐ[ℝ] ℂ) ⊕ ((∀ i : Fin n, B i.succ) →ₐ[ℝ] ℂ) :=
      (show ((∀ i : Fin (n + 1), B i) →ₐ[ℝ] ℂ) ≃
          ((B 0 × ∀ i : Fin n, B i.succ) →ₐ[ℝ] ℂ) from
        { toFun := fun φ ↦ φ.comp e.toAlgHom
          invFun := fun ψ ↦ ψ.comp e.symm.toAlgHom
          left_inv := fun φ ↦ by ext f; simp
          right_inv := fun ψ ↦ by ext p; simp }).trans algHomProdEquivSum
    have heqR : ((∀ i : Fin (n + 1), B i) →ₐ[ℝ] ℝ) ≃
        (B 0 →ₐ[ℝ] ℝ) ⊕ ((∀ i : Fin n, B i.succ) →ₐ[ℝ] ℝ) :=
      (show ((∀ i : Fin (n + 1), B i) →ₐ[ℝ] ℝ) ≃
          ((B 0 × ∀ i : Fin n, B i.succ) →ₐ[ℝ] ℝ) from
        { toFun := fun φ ↦ φ.comp e.toAlgHom
          invFun := fun ψ ↦ ψ.comp e.symm.toAlgHom
          left_inv := fun φ ↦ by ext f; simp
          right_inv := fun ψ ↦ by ext p; simp }).trans algHomProdEquivSum
    have _ : Fintype (B 0 →ₐ[ℝ] ℂ) := Fintype.ofFinite _
    have _ : Fintype ((∀ i : Fin n, B i.succ) →ₐ[ℝ] ℂ) := Fintype.ofFinite _
    have _ : Fintype (B 0 →ₐ[ℝ] ℝ) := Fintype.ofFinite _
    have _ : Fintype ((∀ i : Fin n, B i.succ) →ₐ[ℝ] ℝ) := Fintype.ofFinite _
    have hcardC : Nat.card ((∀ i : Fin (n + 1), B i) →ₐ[ℝ] ℂ) =
        Nat.card (B 0 →ₐ[ℝ] ℂ) + Nat.card ((∀ i : Fin n, B i.succ) →ₐ[ℝ] ℂ) := by
      rw [Nat.card_congr heqC, Nat.card_eq_fintype_card, Fintype.card_sum,
        Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hcardR : Nat.card ((∀ i : Fin (n + 1), B i) →ₐ[ℝ] ℝ) =
        Nat.card (B 0 →ₐ[ℝ] ℝ) + Nat.card ((∀ i : Fin n, B i.succ) →ₐ[ℝ] ℝ) := by
      rw [Nat.card_congr heqR, Nat.card_eq_fintype_card, Fintype.card_sum,
        Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    refine ⟨Finite.of_equiv _ heqC.symm, Finite.of_equiv _ heqR.symm, ?_, ?_⟩
    · rw [rank_traceMatrix_eq_of_basis (Module.finBasis ℝ _) bProd, traceMatrix_map_algEquiv,
        traceMatrix_prod, rank_fromBlocks_zero, h0.1, hRestRank, hcardC]
    · rw [signature_traceMatrix_eq_of_basis (Module.finBasis ℝ _) bProd, traceMatrix_map_algEquiv,
        traceMatrix_prod, Matrix.signature_fromBlocks_zero, h0.2, hRestSig, hcardR, Nat.cast_add]

private lemma artinian_decomposition_rank_and_signature {A ι : Type*} [CommRing A] [Algebra ℝ A]
    [FiniteDimensional ℝ A] [Fintype ι] (b : Module.Basis ι ℝ A) :
    (Algebra.traceMatrix ℝ b).rank = Nat.card (A →ₐ[ℝ] ℂ) ∧
      (Algebra.traceMatrix ℝ b).signature = (Nat.card (A →ₐ[ℝ] ℝ) : ℤ) := by
  classical
  have _ : IsArtinianRing A := IsArtinianRing.of_finite ℝ A
  have _ : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  obtain ⟨d₀, hd₀⟩ := IsSemiprimaryRing.isNilpotent (R := A)
  rw [Ideal.zero_eq_bot] at hd₀
  let d : ℕ := max d₀ 1
  have hd_pos : 0 < d := lt_of_lt_of_le Nat.zero_lt_one (le_max_right d₀ 1)
  have hnil_le_jac : nilradical A ≤ Ring.jacobson A := by
    rw [Ring.jacobson_eq_sInf_isMaximal, le_sInf_iff]
    intro M hM x ⟨k, hk⟩
    exact hM.isPrime.mem_of_pow_mem k (by rw [hk]; exact M.zero_mem)
  have hnil_pow : nilradical A ^ d = ⊥ := by
    rw [← le_bot_iff]
    calc nilradical A ^ d
        ≤ nilradical A ^ d₀ := Ideal.pow_le_pow_right (le_max_left d₀ 1)
      _ ≤ Ring.jacobson A ^ d₀ := Ideal.pow_right_mono hnil_le_jac d₀
      _ = ⊥ := hd₀
  let e1 : A ≃ₐ[ℝ] A ⧸ nilradical A ^ d :=
    AlgEquiv.ofRingEquiv
      (f := (RingEquiv.quotientBot A).symm.trans (Ideal.quotEquivOfEq hnil_pow.symm))
      fun r ↦ by
        change Ideal.Quotient.mk (nilradical A ^ d) (algebraMap ℝ A r) =
          algebraMap ℝ (A ⧸ nilradical A ^ d) r
        rfl
  let e2 : (A ⧸ nilradical A ^ d) ≃ₐ[ℝ] ∀ I : MaximalSpectrum A, A ⧸ I.asIdeal ^ d :=
    (IsArtinianRing.quotNilradicalPowEquivPi A d).restrictScalars ℝ
  let σ : MaximalSpectrum A ≃ Fin (Fintype.card (MaximalSpectrum A)) :=
    Fintype.equivFin (MaximalSpectrum A)
  let B : Fin (Fintype.card (MaximalSpectrum A)) → Type _ :=
    fun j ↦ A ⧸ (σ.symm j).asIdeal ^ d
  let e3 : (∀ I : MaximalSpectrum A, A ⧸ I.asIdeal ^ d) ≃ₐ[ℝ] ∀ j, B j :=
    { toFun := fun f j ↦ f (σ.symm j)
      invFun := fun f I ↦ Eq.mp (congrArg (fun M : MaximalSpectrum A ↦ A ⧸ M.asIdeal ^ d)
        (σ.symm_apply_apply I)) (f (σ I))
      left_inv := fun f ↦ funext fun I ↦ by
        have aux : ∀ {x y : MaximalSpectrum A} (h : x = y),
            Eq.mp (congrArg (fun M : MaximalSpectrum A ↦ A ⧸ M.asIdeal ^ d) h) (f x) = f y := by
          rintro x _ rfl; rfl
        exact aux (σ.symm_apply_apply I)
      right_inv := fun f ↦ funext fun j ↦ by
        have aux : ∀ {x y : Fin (Fintype.card (MaximalSpectrum A))}
            (h : x = y) (h' : σ.symm x = σ.symm y),
            Eq.mp (congrArg (fun M : MaximalSpectrum A ↦ A ⧸ M.asIdeal ^ d) h') (f x) = f y := by
          rintro x _ rfl _; rfl
        exact aux (σ.apply_symm_apply j) (congrArg σ.symm (σ.apply_symm_apply j))
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  let e : A ≃ₐ[ℝ] ∀ j, B j := (e1.trans e2).trans e3
  have _ : ∀ j, FiniteDimensional ℝ (B j) := fun j ↦
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℝ ((σ.symm j).asIdeal ^ d)).toLinearMap
      Ideal.Quotient.mk_surjective
  have _ : ∀ j, IsLocalRing (B j) := fun j ↦ by
    let I := σ.symm j
    have hmax := I.isMaximal
    have hle : I.asIdeal ^ d ≤ I.asIdeal := Ideal.pow_le_self hd_pos.ne'
    have hlt : I.asIdeal ^ d < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      exact hmax.ne_top (top_unique (htop ▸ hle))
    have _ : Nontrivial (A ⧸ I.asIdeal ^ d) := Ideal.Quotient.nontrivial_iff.mpr hlt.ne
    refine IsLocalRing.of_unique_max_ideal ?_
    refine ⟨Ideal.map (Ideal.Quotient.mk (I.asIdeal ^ d)) I.asIdeal, ?_, ?_⟩
    · dsimp only
      rw [Ideal.isMaximal_iff]
      refine ⟨?_, ?_⟩
      · intro h1
        have hmem : (1 : A) ∈ I.asIdeal := by
          rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h1
          obtain ⟨a, ha, ha1⟩ := h1
          have hsub : 1 - a ∈ I.asIdeal ^ d := by
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, ha1, sub_self]
          have : (1 : A) = (1 - a) + a := by ring
          rw [this]
          exact I.asIdeal.add_mem (hle hsub) ha
        exact hmax.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one)
      · intro K x hmap_le hx_not hxK
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        have ha_not : a ∉ I.asIdeal := fun ha ↦ hx_not (Ideal.mem_map_of_mem _ ha)
        have h1 : (1 : A) ∈ I.asIdeal ⊔ Ideal.span {a} :=
          (Ideal.isMaximal_iff.mp hmax).2 (I.asIdeal ⊔ Ideal.span {a}) a le_sup_left ha_not
            (Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton a)))
        rw [Submodule.mem_sup] at h1
        obtain ⟨m, hm, s, hs, hms⟩ := h1
        rw [Ideal.mem_span_singleton] at hs
        obtain ⟨r, rfl⟩ := hs
        have hmk1 : (1 : B j) = Ideal.Quotient.mk (I.asIdeal ^ d) m +
            Ideal.Quotient.mk (I.asIdeal ^ d) r * Ideal.Quotient.mk (I.asIdeal ^ d) a := by
          have := congrArg (Ideal.Quotient.mk (I.asIdeal ^ d)) hms.symm
          simpa [map_add, map_mul, mul_comm] using this
        rw [hmk1]
        exact K.add_mem (hmap_le (Ideal.mem_map_of_mem _ hm)) (K.mul_mem_left _ hxK)
    · intro J hJ
      let P := J.comap (Ideal.Quotient.mk (I.asIdeal ^ d))
      have hP_prime : P.IsPrime := Ideal.comap_isPrime (Ideal.Quotient.mk (I.asIdeal ^ d)) J
      have hpow_le : I.asIdeal ^ d ≤ P := by
        intro x hx
        change Ideal.Quotient.mk (I.asIdeal ^ d) x ∈ J
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
        exact J.zero_mem
      have hI_le : I.asIdeal ≤ P := hP_prime.le_of_pow_le hpow_le
      have hP_ne_top : P ≠ ⊤ := hP_prime.ne_top
      have hIP : I.asIdeal = P := hmax.eq_of_le hP_ne_top hI_le
      rw [← Ideal.map_comap_of_surjective (Ideal.Quotient.mk (I.asIdeal ^ d))
        Ideal.Quotient.mk_surjective J]
      exact congrArg (Ideal.map (Ideal.Quotient.mk (I.asIdeal ^ d))) hIP.symm
  obtain ⟨_, _, hpiRank, hpiSig⟩ :=
    pi_fin_traceMatrix_rank_and_signature (Fintype.card (MaximalSpectrum A)) B
  have hC : Nat.card (A →ₐ[ℝ] ℂ) = Nat.card ((∀ j, B j) →ₐ[ℝ] ℂ) :=
    Nat.card_congr
      { toFun := fun φ ↦ φ.comp e.symm.toAlgHom
        invFun := fun ψ ↦ ψ.comp e.toAlgHom
        left_inv := fun φ ↦ by ext x; simp
        right_inv := fun ψ ↦ by ext x; simp }
  have hR : Nat.card (A →ₐ[ℝ] ℝ) = Nat.card ((∀ j, B j) →ₐ[ℝ] ℝ) :=
    Nat.card_congr
      { toFun := fun φ ↦ φ.comp e.symm.toAlgHom
        invFun := fun ψ ↦ ψ.comp e.toAlgHom
        left_inv := fun φ ↦ by ext x; simp
        right_inv := fun ψ ↦ by ext x; simp }
  rw [hC, hR]
  refine ⟨?_, ?_⟩
  · rw [← traceMatrix_map_algEquiv e b,
      rank_traceMatrix_eq_of_basis (b.map e.toLinearEquiv) (Module.finBasis ℝ (∀ j, B j))]
    exact hpiRank
  · rw [← traceMatrix_map_algEquiv e b,
      signature_traceMatrix_eq_of_basis (b.map e.toLinearEquiv) (Module.finBasis ℝ (∀ j, B j))]
    exact hpiSig

/-- **Hermite's complex root-counting theorem for finite-dimensional commutative `ℝ`-algebras**:
the rank of the trace (Hermite) matrix in any finite `ℝ`-basis equals the number of `ℝ`-algebra
homomorphisms `A →ₐ[ℝ] ℂ`. -/
theorem rank_traceMatrix_eq_card_algHom_complex {A ι : Type*} [CommRing A] [Algebra ℝ A]
    [FiniteDimensional ℝ A] [Fintype ι] (b : Module.Basis ι ℝ A) :
    (Algebra.traceMatrix ℝ b).rank = Nat.card (A →ₐ[ℝ] ℂ) :=
  (artinian_decomposition_rank_and_signature b).1

/-- **Hermite's real root-counting theorem for finite-dimensional commutative `ℝ`-algebras**:
the signature of the trace (Hermite) matrix in any finite `ℝ`-basis equals the number of
`ℝ`-algebra homomorphisms `A →ₐ[ℝ] ℝ`. -/
theorem signature_traceMatrix_eq_card_algHom_real {A ι : Type*} [CommRing A] [Algebra ℝ A]
    [FiniteDimensional ℝ A] [Fintype ι] (b : Module.Basis ι ℝ A) :
    (Algebra.traceMatrix ℝ b).signature = (Nat.card (A →ₐ[ℝ] ℝ) : ℤ) :=
  (artinian_decomposition_rank_and_signature b).2

end Algebra

/-! ### 4. Hermite's root-counting theorem for polynomial ideals -/

namespace MvPolynomial

/-- **Hermite's complex root-counting theorem for zero-dimensional real polynomial ideals**:
the rank of the Hermite matrix `Algebra.traceMatrix ℝ b` equals the number of distinct complex
zeros of `J`. -/
theorem rank_hermiteMatrix_eq_ncard_zeroLocus_complex {σ ι : Type*} [Fintype ι]
    (J : Ideal (MvPolynomial σ ℝ)) [FiniteDimensional ℝ (MvPolynomial σ ℝ ⧸ J)]
    (b : Module.Basis ι ℝ (MvPolynomial σ ℝ ⧸ J)) :
    (Algebra.traceMatrix ℝ b).rank = (zeroLocus ℂ J).ncard := by
  rw [Algebra.rank_traceMatrix_eq_card_algHom_complex b,
    Nat.card_congr (algHomQuotientEquivZeroLocusAux J), Nat.card_coe_set_eq]

/-- **Hermite's real root-counting theorem for zero-dimensional real polynomial ideals**:
the signature of the Hermite matrix `Algebra.traceMatrix ℝ b` equals the number of distinct real
zeros of `J`. -/
theorem signature_hermiteMatrix_eq_ncard_zeroLocus_real {σ ι : Type*} [Fintype ι]
    (J : Ideal (MvPolynomial σ ℝ)) [FiniteDimensional ℝ (MvPolynomial σ ℝ ⧸ J)]
    (b : Module.Basis ι ℝ (MvPolynomial σ ℝ ⧸ J)) :
    (Algebra.traceMatrix ℝ b).signature = ((zeroLocus ℝ J).ncard : ℤ) := by
  rw [Algebra.signature_traceMatrix_eq_card_algHom_real b,
    Nat.card_congr (algHomQuotientEquivZeroLocusAux J), Nat.card_coe_set_eq]

end MvPolynomial

/-! ### 5. Characteristic-polynomial root counting for real symmetric matrices -/

namespace Matrix.IsHermitian

/-- The rank of a real symmetric matrix equals the cardinality of the `Finset` of indices whose
eigenvalues are nonzero. -/
theorem rank_eq_card_filter_eigenvalues_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    H.rank = (Finset.univ.filter fun i ↦ hH.eigenvalues i ≠ 0).card := by
  rw [hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype]

/-- The signature of a real symmetric matrix equals the number of strictly positive roots of its
characteristic polynomial minus the number of strictly negative roots (counted with
multiplicity). -/
theorem signature_eq_charpoly_pos_sub_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    H.signature =
      ((H.charpoly.roots.countP (fun r ↦ decide (0 < r)) : ℤ) -
        (H.charpoly.roots.countP (fun r ↦ decide (r < 0)) : ℤ)) := by
  have hmap : H.map ((↑) : ℝ → ℝ) = H := by ext i j; rfl
  have hH' : (H.map ((↑) : ℝ → ℝ)).IsHermitian := hmap.symm ▸ hH
  have hsig_eq : hH.signature = H.signature := by
    have haux : ∀ {B : Matrix ι ι ℝ} (hB : B.IsHermitian), B = H → hB.signature = hH.signature := by
      rintro B hB rfl; rfl
    exact (haux hH' hmap).symm.trans hH'.signature_map_ofReal
  rw [← hsig_eq, hH.signature_def]
  have hroots : H.charpoly.roots = Multiset.map hH.eigenvalues Finset.univ.val := by
    simpa [Function.comp_def] using hH.roots_charpoly_eq_eigenvalues
  have hpos : (H.charpoly.roots.countP (fun r ↦ decide (0 < r)) : ℤ) =
      ∑ i : ι, if 0 < hH.eigenvalues i then (1 : ℤ) else 0 := by
    rw [hroots, Multiset.countP_map]
    change ((Finset.univ.filter fun i ↦ 0 < hH.eigenvalues i).card : ℤ) = _
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> rfl
  have hneg : (H.charpoly.roots.countP (fun r ↦ decide (r < 0)) : ℤ) =
      ∑ i : ι, if hH.eigenvalues i < 0 then (1 : ℤ) else 0 := by
    rw [hroots, Multiset.countP_map]
    change ((Finset.univ.filter fun i ↦ hH.eigenvalues i < 0).card : ℤ) = _
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> rfl
  rw [hpos, hneg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases lt_trichotomy (hH.eigenvalues i) 0 with hlt | heq | hgt
  · simp [hlt, hlt.not_gt]
  · simp [heq]
  · simp [hgt, hgt.not_gt]

end Matrix.IsHermitian

/-! ### 6. Concrete non-degenerate witnesses -/

namespace MvPolynomial

/-- Witness with two distinct real roots (`X₀² - 1 = 0`): the quotient algebra is
finite-dimensional over `ℝ`, the Hermite matrix has rank `2` and signature `2`, and the ideal
has `2` complex and `2` real zeros. -/
theorem hermiteMatrix_span_X_sq_sub_one :
    let J : Ideal (MvPolynomial (Fin 1) ℝ) := Ideal.span {X (0 : Fin 1) ^ 2 - 1}
    FiniteDimensional ℝ (MvPolynomial (Fin 1) ℝ ⧸ J) ∧
      ∀ {ι : Type*} [Fintype ι]
        (b : Module.Basis ι ℝ (MvPolynomial (Fin 1) ℝ ⧸ J)),
        (Algebra.traceMatrix ℝ b).rank = 2 ∧
          (Algebra.traceMatrix ℝ b).signature = 2 ∧
          (zeroLocus ℂ J).ncard = 2 ∧
          (zeroLocus ℝ J).ncard = 2 := by
  intro J
  have hZC : zeroLocus ℂ J = {fun _ ↦ (1 : ℂ), fun _ ↦ (-1 : ℂ)} := by
    ext x
    simp only [J, zeroLocus_span, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq, map_sub,
      map_pow, aeval_X, map_one, Set.mem_insert_iff, sub_eq_zero, sq_eq_one_iff]
    constructor
    · rintro (h | h)
      · left; ext i; fin_cases i; exact h
      · right; ext i; fin_cases i; exact h
    · rintro (rfl | rfl)
      · left; rfl
      · right; rfl
  have hZR : zeroLocus ℝ J = {fun _ ↦ (1 : ℝ), fun _ ↦ (-1 : ℝ)} := by
    ext x
    simp only [J, zeroLocus_span, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq, map_sub,
      map_pow, aeval_X, map_one, Set.mem_insert_iff, sub_eq_zero, sq_eq_one_iff]
    constructor
    · rintro (h | h)
      · left; ext i; fin_cases i; exact h
      · right; ext i; fin_cases i; exact h
    · rintro (rfl | rfl)
      · left; rfl
      · right; rfl
  have hfinC : (zeroLocus ℂ J).Finite := by
    rw [hZC]; exact Set.toFinite _
  have hfd : FiniteDimensional ℝ (MvPolynomial (Fin 1) ℝ ⧸ J) :=
    (finite_zeroLocus_complex_iff_finiteDimensional J).mp hfinC
  have hncC : (zeroLocus ℂ J).ncard = 2 := by
    rw [hZC, Set.ncard_pair]
    intro h
    have := congrFun h 0
    norm_num at this
  have hncR : (zeroLocus ℝ J).ncard = 2 := by
    rw [hZR, Set.ncard_pair]
    intro h
    have := congrFun h 0
    norm_num at this
  refine ⟨hfd, fun {ι} _ b ↦ ?_⟩
  have hr := rank_hermiteMatrix_eq_ncard_zeroLocus_complex J b
  have hs := signature_hermiteMatrix_eq_ncard_zeroLocus_real J b
  exact ⟨by rw [hr, hncC], by rw [hs, hncR]; rfl, hncC, hncR⟩

/-- Witness with two conjugate non-real roots (`X₀² + 1 = 0`): the quotient algebra is
finite-dimensional over `ℝ`, the Hermite matrix has rank `2` and signature `0`, and the ideal
has `2` complex zeros and `0` real zeros. -/
theorem hermiteMatrix_span_X_sq_add_one :
    let J : Ideal (MvPolynomial (Fin 1) ℝ) := Ideal.span {X (0 : Fin 1) ^ 2 + 1}
    FiniteDimensional ℝ (MvPolynomial (Fin 1) ℝ ⧸ J) ∧
      ∀ {ι : Type*} [Fintype ι]
        (b : Module.Basis ι ℝ (MvPolynomial (Fin 1) ℝ ⧸ J)),
        (Algebra.traceMatrix ℝ b).rank = 2 ∧
          (Algebra.traceMatrix ℝ b).signature = 0 ∧
          (zeroLocus ℂ J).ncard = 2 ∧
          (zeroLocus ℝ J).ncard = 0 := by
  intro J
  have hZC : zeroLocus ℂ J = {fun _ ↦ Complex.I, fun _ ↦ -Complex.I} := by
    ext x
    simp only [J, zeroLocus_span, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq, map_add,
      map_pow, aeval_X, map_one, Set.mem_insert_iff]
    have hiff : x 0 ^ 2 + 1 = 0 ↔ x 0 = Complex.I ∨ x 0 = -Complex.I := by
      constructor
      · intro h
        have hfac : (x 0 - Complex.I) * (x 0 + Complex.I) = 0 := by
          linear_combination h - Complex.I_sq
        rcases mul_eq_zero.mp hfac with h1 | h2
        · left; exact sub_eq_zero.mp h1
        · right; exact eq_neg_of_add_eq_zero_left h2
      · rintro (h | h) <;> rw [h] <;> simp [Complex.I_sq]
    rw [hiff]
    constructor
    · rintro (h | h)
      · left; ext i; fin_cases i; exact h
      · right; ext i; fin_cases i; exact h
    · rintro (rfl | rfl)
      · left; rfl
      · right; rfl
  have hZR : zeroLocus ℝ J = ∅ := by
    ext x
    simp only [J, zeroLocus_span, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq, map_add,
      map_pow, aeval_X, map_one, Set.mem_empty_iff_false, iff_false]
    have hnn : 0 ≤ x 0 ^ 2 := sq_nonneg _
    linarith
  have hfinC : (zeroLocus ℂ J).Finite := by
    rw [hZC]; exact Set.toFinite _
  have hfd : FiniteDimensional ℝ (MvPolynomial (Fin 1) ℝ ⧸ J) :=
    (finite_zeroLocus_complex_iff_finiteDimensional J).mp hfinC
  have hncC : (zeroLocus ℂ J).ncard = 2 := by
    rw [hZC, Set.ncard_pair]
    intro h
    have := congrArg Complex.im (congrFun h 0)
    norm_num at this
  have hncR : (zeroLocus ℝ J).ncard = 0 := by
    rw [hZR, Set.ncard_empty]
  refine ⟨hfd, fun {ι} _ b ↦ ?_⟩
  have hr := rank_hermiteMatrix_eq_ncard_zeroLocus_complex J b
  have hs := signature_hermiteMatrix_eq_ncard_zeroLocus_real J b
  exact ⟨by rw [hr, hncC], by rw [hs, hncR]; rfl, hncC, hncR⟩

/-- Multiplicity witness (`X₀² = 0`): the quotient algebra has dimension `2`, yet the Hermite
matrix has rank `1` and signature `1`, counting the single double real root without
multiplicity. -/
theorem hermiteMatrix_span_X_sq :
    let J : Ideal (MvPolynomial (Fin 1) ℝ) := Ideal.span {X (0 : Fin 1) ^ 2}
    FiniteDimensional ℝ (MvPolynomial (Fin 1) ℝ ⧸ J) ∧
      ∀ {ι : Type*} [Fintype ι]
        (b : Module.Basis ι ℝ (MvPolynomial (Fin 1) ℝ ⧸ J)),
        (Algebra.traceMatrix ℝ b).rank = 1 ∧
          (Algebra.traceMatrix ℝ b).signature = 1 ∧
          (zeroLocus ℂ J).ncard = 1 ∧
          (zeroLocus ℝ J).ncard = 1 := by
  intro J
  have hZC : zeroLocus ℂ J = {fun _ ↦ (0 : ℂ)} := by
    ext x
    simp only [J, zeroLocus_span, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq, map_pow,
      aeval_X, sq_eq_zero_iff]
    constructor
    · intro h; ext i; fin_cases i; exact h
    · rintro rfl; rfl
  have hZR : zeroLocus ℝ J = {fun _ ↦ (0 : ℝ)} := by
    ext x
    simp only [J, zeroLocus_span, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq, map_pow,
      aeval_X, sq_eq_zero_iff]
    constructor
    · intro h; ext i; fin_cases i; exact h
    · rintro rfl; rfl
  have hfinC : (zeroLocus ℂ J).Finite := by
    rw [hZC]; exact Set.finite_singleton _
  have hfd : FiniteDimensional ℝ (MvPolynomial (Fin 1) ℝ ⧸ J) :=
    (finite_zeroLocus_complex_iff_finiteDimensional J).mp hfinC
  have hncC : (zeroLocus ℂ J).ncard = 1 := by
    rw [hZC, Set.ncard_singleton]
  have hncR : (zeroLocus ℝ J).ncard = 1 := by
    rw [hZR, Set.ncard_singleton]
  refine ⟨hfd, fun {ι} _ b ↦ ?_⟩
  have hr := rank_hermiteMatrix_eq_ncard_zeroLocus_complex J b
  have hs := signature_hermiteMatrix_eq_ncard_zeroLocus_real J b
  exact ⟨by rw [hr, hncC], by rw [hs, hncR]; rfl, hncC, hncR⟩

end MvPolynomial
