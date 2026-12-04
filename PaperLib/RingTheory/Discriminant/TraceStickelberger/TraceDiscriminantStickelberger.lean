/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.Algebra.DualNumber.Basic

import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.Algebra.Algebra.Pi
import TauCeti.Algebra.QuadraticAlgebra.Etale
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Trace Discriminants, Stickelberger Congruence, and Separable Criteria

This module develops properties of the trace discriminant `Algebra.discr R b` for finite free
commutative algebras over a commutative ring `R`, complementing `Mathlib.RingTheory.Discriminant`
and `TauCeti.RingTheory.Etale.Discriminant` under standard Lean axioms.

## Main results

* `PaperLib.RingTheory.Discriminant.traceDiscriminant_basisChange_mulSq`,
  `PaperLib.RingTheory.Discriminant.traceDiscriminant_basisChange_exists_unitSq`, and
  `PaperLib.RingTheory.Discriminant.traceDiscriminant_basisChange_isUnit_iff`: basis-change
  transformation law, unit-square relation between bases, and basis invariance of invertibility.
* `PaperLib.RingTheory.Discriminant.traceDiscriminant_baseChange`,
  `PaperLib.RingTheory.Discriminant.traceDiscriminant_prod_eq_mul`, and
  `PaperLib.RingTheory.Discriminant.traceDiscriminant_pi_eq_prod`: compatibility of the trace
  discriminant with `Module.Basis.baseChange` and finite direct products.
* `PaperLib.RingTheory.Discriminant.polyDiscr_monic_splits_eq_vandermonde_sq`,
  `PaperLib.RingTheory.Discriminant.traceDiscriminant_powerBasis_eq_normDeriv`,
  `PaperLib.RingTheory.Discriminant.algebraMap_traceDiscriminant_powerBasis_eq_vandermonde_sq`, and
  `PaperLib.RingTheory.Discriminant.discriminant_vandermonde_eq_resultantDeriv`: exact identities
  relating the power-basis trace discriminant to the signed norm of the derivative of the minimal
  polynomial, the polynomial discriminant, the signed resultant with its derivative, and the
  squared Vandermonde determinant.
* `PaperLib.RingTheory.Discriminant.isSeparable_iff_isUnit_traceDiscriminant`: a finite field
  extension `L / K` is separable if and only if the trace discriminant of any `K`-basis is a unit.
* `PaperLib.RingTheory.Discriminant.det_sq_eq_detp_add_sq_sub_four_mul` and
  `PaperLib.RingTheory.Discriminant.stickelberger_intDiscriminant_modFour`: algebraic
  even/odd determinant-splitting identity via `Matrix.detp` and Stickelberger's congruence
  `Algebra.discr ℤ b % 4 = 0 ∨ Algebra.discr ℤ b % 4 = 1` for every finite free commutative
  `ℤ`-algebra.
* `PaperLib.RingTheory.Discriminant.traceDiscriminant_dualNumber` and
  `PaperLib.RingTheory.Discriminant.not_etale_dualNumber`: vanishing of the trace discriminant
  of `DualNumber R` and failure of étaleness over every nontrivial commutative ring `R`.

## References

* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992] (1999), Springer-Verlag, Berlin 322, Ch. I,
  Sec. 2 (Integrality and Discriminants), doi:10.1007/978-3-662-03983-0, ISBN 3-540-65399-6.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. VI (Galois Theory),
  Sec. 5 (Norm and Trace), doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

discriminant, trace form, Stickelberger congruence, Vandermonde, resultant, separable, dual number
-/

public section

open scoped Matrix Polynomial TensorProduct

namespace PaperLib.RingTheory.Discriminant

/-! ### Section 1: Basis-Change Transformation and Invariance -/

section BasisChange

variable {R : Type*} {S : Type*} {ι : Type*}
variable [CommRing R] [CommRing S] [Algebra R S] [Fintype ι] [DecidableEq ι]

/-- Basis-change transformation law for the trace discriminant: replacing a basis `b` by
`b'` multiplies the trace discriminant by the squared determinant of the change-of-basis
matrix `b.toMatrix b'`. -/
theorem traceDiscriminant_basisChange_mulSq (b b' : Module.Basis ι R S) :
    Algebra.discr R b' = (b.toMatrix b').det ^ 2 * Algebra.discr R b := by
  have hvec : b ᵥ* (b.toMatrix b').map (algebraMap R S) = b' :=
    Module.Basis.toMatrix_map_vecMul b b'
  simpa [hvec] using Algebra.discr_of_matrix_vecMul (b := (b : ι → S)) (P := b.toMatrix b')

/-- Two bases of the same finite free commutative `R`-algebra have trace discriminants
differing by the square of a unit in `R`. -/
theorem traceDiscriminant_basisChange_exists_unitSq (b b' : Module.Basis ι R S) :
    ∃ u : Rˣ, Algebra.discr R b' = (u : R) ^ 2 * Algebra.discr R b := by
  have hu : IsUnit (b.toMatrix b').det := by
    rw [← LinearMap.toMatrix_id_eq_basis_toMatrix b' b]
    exact LinearEquiv.isUnit_det (LinearEquiv.refl R S) b' b
  rcases hu with ⟨u, hu⟩
  exact ⟨u, by rw [traceDiscriminant_basisChange_mulSq b b', hu]⟩

/-- Being a unit is a basis-independent property of the trace discriminant for any two bases
indexed by the same finite type. -/
theorem traceDiscriminant_basisChange_isUnit_iff (b b' : Module.Basis ι R S) :
    IsUnit (Algebra.discr R b') ↔ IsUnit (Algebra.discr R b) := by
  obtain ⟨u, hu⟩ := traceDiscriminant_basisChange_exists_unitSq b b'
  rw [hu, IsUnit.mul_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(u.isUnit).pow 2, h⟩⟩

end BasisChange

/-! ### Section 2: Base-Change and Direct-Product Multiplicativity -/

section Multiplicativity

/-- The trace discriminant commutes with `Module.Basis.baseChange` along any commutative ring
extension `R → S`. -/
theorem traceDiscriminant_baseChange {R S A ι : Type*} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R A) :
    Algebra.discr S (b.baseChange S) = algebraMap R S (Algebra.discr R b) := by
  have : Module.Free R A := Module.Free.of_basis b
  have hb : (⇑(b.baseChange S) : ι → S ⊗[R] A) = fun i ↦ (1 : S) ⊗ₜ[R] b i :=
    funext (Module.Basis.baseChange_apply S b)
  rw [hb]
  exact TauCeti.Algebra.discr_baseChange (R := R) (S := A) (A := S) (b : ι → A)

/-- The trace discriminant of a binary direct product `A × B` with respect to the product
basis `bA.prod bB` equals the product of the trace discriminants of `A` and `B`. -/
theorem traceDiscriminant_prod_eq_mul {R A B ι κ : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (bA : Module.Basis ι R A) (bB : Module.Basis κ R B) :
    Algebra.discr R (bA.prod bB) = Algebra.discr R bA * Algebra.discr R bB := by
  have : Module.Free R A := Module.Free.of_basis bA
  have : Module.Finite R A := Module.Finite.of_basis bA
  have : Module.Free R B := Module.Free.of_basis bB
  have : Module.Finite R B := Module.Finite.of_basis bB
  have hmat : Algebra.traceMatrix R (bA.prod bB) =
      Matrix.fromBlocks (Algebra.traceMatrix R bA) 0 0 (Algebra.traceMatrix R bB) := by
    ext x y
    cases x <;> cases y <;>
      simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Algebra.trace_prod_apply]
  rw [Algebra.discr_def, hmat, Matrix.det_fromBlocks_zero₁₂, Algebra.discr_def, Algebra.discr_def]

/-- The trace discriminant of a finite direct product `∀ k, A k` with respect to the
canonical product basis `Pi.basis b` equals the product of the trace discriminants of the
factors. -/
theorem traceDiscriminant_pi_eq_prod {R κ : Type*} [CommRing R] [Fintype κ] [DecidableEq κ]
    {A : κ → Type*} [∀ k, CommRing (A k)] [∀ k, Algebra R (A k)]
    {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    (b : ∀ k, Module.Basis (ι k) R (A k)) :
    Algebra.discr R (Pi.basis b) = ∏ k, Algebra.discr R (b k) := by
  have : ∀ k, Module.Free R (A k) := fun k ↦ Module.Free.of_basis (b k)
  have : ∀ k, Module.Finite R (A k) := fun k ↦ Module.Finite.of_basis (b k)
  have hmat : Algebra.traceMatrix R (Pi.basis b) =
      Matrix.blockDiagonal' (fun k ↦ Algebra.traceMatrix R (b k)) := by
    ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
    by_cases hk : k₁ = k₂
    · subst hk
      simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Pi.basis_apply,
        Matrix.blockDiagonal'_apply_eq, ← Pi.single_mul]
      rw [TauCeti.Algebra.trace_pi, Finset.sum_eq_single k₁]
      · simp
      · intro k _ hne
        simp [Pi.single_eq_of_ne hne]
      · intro h
        exact absurd (Finset.mem_univ k₁) h
    · simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Pi.basis_apply,
        Matrix.blockDiagonal'_apply_ne _ _ _ hk]
      have hmul : Pi.single (M := A) k₁ (b k₁ i₁) * Pi.single (M := A) k₂ (b k₂ i₂) = 0 := by
        ext k
        by_cases h1 : k = k₁
        · subst h1
          simp [Pi.single_eq_of_ne hk]
        · simp [Pi.single_eq_of_ne h1]
      rw [hmul, map_zero]
  rw [Algebra.discr_def, hmat, Matrix.det_blockDiagonal']
  simp only [Algebra.discr_def]

end Multiplicativity

/-! ### Section 3: Vandermonde, Resultant, and Norm-Derivative Identities -/

section VandermondeResultant

/-- The discriminant of a monic polynomial that splits into linear factors equals the
squared Vandermonde determinant of its roots. -/
theorem polyDiscr_monic_splits_eq_vandermonde_sq {E : Type*} [CommRing E] {n : ℕ}
    (α : Fin n → E) :
    (∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))).discr =
      (Matrix.vandermonde α).det ^ 2 := by
  rw [Polynomial.discr_prod_X_sub_C, Matrix.det_vandermonde, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  ring

/-- The trace discriminant of a power basis equals the signed norm of the derivative of the
minimal polynomial evaluated at the generator. -/
theorem traceDiscriminant_powerBasis_eq_normDeriv {K L : Type*} [Field K] [Field L]
    [Algebra K L] [Algebra.IsSeparable K L] (pb : PowerBasis K L) :
    Algebra.discr K pb.basis =
      (-1) ^ (pb.dim * (pb.dim - 1) / 2) *
        Algebra.norm K (Polynomial.aeval pb.gen (minpoly K pb.gen).derivative) := by
  have : FiniteDimensional K L := pb.finite
  simpa [pb.finrank] using Algebra.discr_powerBasis_eq_norm K pb

/-- The image of the power-basis trace discriminant in an algebraically closed extension `E`
equals the squared Vandermonde determinant of the conjugates of the generator. -/
theorem algebraMap_traceDiscriminant_powerBasis_eq_vandermonde_sq {K L E : Type*}
    [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E] [IsAlgClosed E]
    [Algebra.IsSeparable K L] (pb : PowerBasis K L) (e : Fin pb.dim ≃ (L →ₐ[K] E)) :
    algebraMap K E (Algebra.discr K pb.basis) =
      (Matrix.vandermonde (fun i ↦ e i pb.gen)).det ^ 2 := by
  have : FiniteDimensional K L := pb.finite
  rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two K E pb.basis e,
    Algebra.embeddingsMatrixReindex_eq_vandermonde, Matrix.det_transpose]

/-- Unified comparison linking the power-basis trace discriminant to the signed norm of the
minimal polynomial's derivative, the polynomial discriminant of the minimal polynomial, the
signed resultant of the minimal polynomial with its derivative, and (after embedding into
an algebraically closed field `E`) the squared Vandermonde determinant of its conjugates. -/
theorem discriminant_vandermonde_eq_resultantDeriv {K L E : Type*}
    [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E] [IsAlgClosed E]
    [Algebra.IsSeparable K L] (pb : PowerBasis K L) (e : Fin pb.dim ≃ (L →ₐ[K] E)) :
    Algebra.discr K pb.basis =
      (-1) ^ (pb.dim * (pb.dim - 1) / 2) *
        Algebra.norm K (Polynomial.aeval pb.gen (minpoly K pb.gen).derivative) ∧
    Algebra.discr K pb.basis = (minpoly K pb.gen).discr ∧
    Algebra.discr K pb.basis =
      (-1) ^ (pb.dim * (pb.dim - 1) / 2) *
        (minpoly K pb.gen).resultant (minpoly K pb.gen).derivative pb.dim (pb.dim - 1) ∧
    algebraMap K E (Algebra.discr K pb.basis) =
      (Matrix.vandermonde (fun i ↦ e i pb.gen)).det ^ 2 := by
  have hmonic : (minpoly K pb.gen).Monic := minpoly.monic pb.isIntegral_gen
  have hdeg : (minpoly K pb.gen).natDegree = pb.dim := pb.natDegree_minpoly
  refine ⟨traceDiscriminant_powerBasis_eq_normDeriv pb,
    Algebra.discr_powerBasis_eq_minpoly_discr pb, ?_,
    algebraMap_traceDiscriminant_powerBasis_eq_vandermonde_sq pb e⟩
  rw [Algebra.discr_powerBasis_eq_minpoly_discr pb,
    hmonic.discr_eq_neg_one_pow_mul_resultant_deriv, hdeg]

end VandermondeResultant

/-! ### Section 4: Trace-Discriminant Criterion for Separable Field Extensions -/

section EtaleCriterion

/-- A finite field extension `L / K` is separable if and only if the trace discriminant of
any `K`-basis of `L` is a unit in `K`. -/
theorem isSeparable_iff_isUnit_traceDiscriminant {K L ι : Type*} [Field K] [Field L]
    [Algebra K L] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K L) :
    Algebra.IsSeparable K L ↔ IsUnit (Algebra.discr K b) := by
  have : FiniteDimensional K L := Module.Finite.of_basis b
  rw [isUnit_iff_ne_zero, TauCeti.Algebra.discr_ne_zero_iff_traceForm_nondegenerate b]
  exact (traceForm_nondegenerate_tfae K L).out 1 3

end EtaleCriterion

/-! ### Section 5: Even/Odd Determinant Splitting and Stickelberger's Congruence -/

section Stickelberger

/-- Algebraic Stickelberger identity for any square matrix: `det M ^ 2 = (P + Q) ^ 2 - 4 * (P * Q)`
where `P = M.detp 1` and `Q = M.detp (-1)` are the even- and odd-permutation determinant sums. -/
theorem det_sq_eq_detp_add_sq_sub_four_mul {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (M : Matrix ι ι R) :
    M.det ^ 2 = (M.detp 1 + M.detp (-1)) ^ 2 - 4 * (M.detp 1 * M.detp (-1)) := by
  rw [Matrix.det_eq_detp_sub_detp]
  ring

private lemma detp_submatrix_perm_cases {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (π : Equiv.Perm ι) :
    ((M.submatrix id π).detp 1 = M.detp 1 ∧
      (M.submatrix id π).detp (-1) = M.detp (-1)) ∨
    ((M.submatrix id π).detp 1 = M.detp (-1) ∧
      (M.submatrix id π).detp (-1) = M.detp 1) := by
  change ((M.submatrix (Equiv.refl ι) π).detp 1 = M.detp 1 ∧
      (M.submatrix (Equiv.refl ι) π).detp (-1) = M.detp (-1)) ∨
    ((M.submatrix (Equiv.refl ι) π).detp 1 = M.detp (-1) ∧
      (M.submatrix (Equiv.refl ι) π).detp (-1) = M.detp 1)
  rw [Matrix.detp_submatrix_equiv_equiv, Matrix.detp_submatrix_equiv_equiv]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
  · left; simp [h]
  · right; simp [h]

private lemma detp_add_detp_submatrix_perm {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (π : Equiv.Perm ι) :
    (M.submatrix id π).detp 1 + (M.submatrix id π).detp (-1) = M.detp 1 + M.detp (-1) := by
  rcases detp_submatrix_perm_cases M π with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, add_comm]

private lemma detp_mul_detp_submatrix_perm {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (π : Equiv.Perm ι) :
    (M.submatrix id π).detp 1 * (M.submatrix id π).detp (-1) = M.detp 1 * M.detp (-1) := by
  rcases detp_submatrix_perm_cases M π with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, mul_comm]

private lemma isIntegral_detp {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Fintype ι] [DecidableEq ι] (s : ℤˣ) {M : Matrix ι ι S} (hM : ∀ i j, IsIntegral R (M i j)) :
    IsIntegral R (M.detp s) :=
  IsIntegral.sum _ fun σ _ ↦ IsIntegral.prod _ fun i _ ↦ hM i (σ i)

private lemma exists_int_of_galois_fixed_integral {x : AlgebraicClosure ℚ}
    (hint : IsIntegral ℤ x)
    (hfix : ∀ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, τ x = x) :
    ∃ u : ℤ, algebraMap ℤ (AlgebraicClosure ℚ) u = x := by
  have hmem : x ∈ IntermediateField.fixedField
      (⊤ : Subgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) := by
    intro ⟨τ, _⟩
    exact hfix τ
  have hbot : IntermediateField.fixedField
      (⊤ : Subgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) = ⊥ :=
    InfiniteGalois.fixedField_bot
  rw [hbot] at hmem
  obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hmem
  have hintQ : IsIntegral ℤ r := by
    have : IsIntegral ℤ (algebraMap ℚ (AlgebraicClosure ℚ) r) := by rwa [hr]
    exact (isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := AlgebraicClosure ℚ)).mp this
  obtain ⟨u, hu⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hintQ
  refine ⟨u, ?_⟩
  rw [← hr, ← hu, ← IsScalarTower.algebraMap_apply ℤ ℚ (AlgebraicClosure ℚ)]

private noncomputable def galoisTwistAlgHom {O : Type*} [CommRing O]
    (e : (AlgebraicClosure ℚ ⊗[ℚ] (ℚ ⊗[ℤ] O)) ≃ₐ[AlgebraicClosure ℚ]
      (PrimeSpectrum (AlgebraicClosure ℚ ⊗[ℚ] (ℚ ⊗[ℤ] O)) → AlgebraicClosure ℚ))
    (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (p : PrimeSpectrum (AlgebraicClosure ℚ ⊗[ℚ] (ℚ ⊗[ℤ] O))) :
    (PrimeSpectrum (AlgebraicClosure ℚ ⊗[ℚ] (ℚ ⊗[ℤ] O)) → AlgebraicClosure ℚ) →ₐ[AlgebraicClosure ℚ]
      AlgebraicClosure ℚ where
  toFun g := γ (e (Algebra.TensorProduct.congr γ.symm
    (AlgEquiv.refl : (ℚ ⊗[ℤ] O) ≃ₐ[ℚ] (ℚ ⊗[ℤ] O)) (e.symm g)) p)
  map_one' := by simp
  map_mul' _ _ := by simp
  map_zero' := by simp
  map_add' _ _ := by simp
  commutes' c := by
    have hc : e.symm (algebraMap (AlgebraicClosure ℚ) _ c) = c ⊗ₜ[ℚ] (1 : ℚ ⊗[ℤ] O) := by
      rw [AlgEquiv.commutes]
      rfl
    rw [hc, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
    simp only [AlgEquiv.coe_toAlgHom, map_one]
    have hec : e ((γ.symm c) ⊗ₜ[ℚ] (1 : ℚ ⊗[ℤ] O)) =
        algebraMap (AlgebraicClosure ℚ) _ (γ.symm c) :=
      e.commutes (γ.symm c)
    rw [hec]
    simp

private noncomputable def galoisTwistAct {O : Type*} [CommRing O]
    [Finite (PrimeSpectrum (AlgebraicClosure ℚ ⊗[ℚ] (ℚ ⊗[ℤ] O)))]
    (e : (AlgebraicClosure ℚ ⊗[ℚ] (ℚ ⊗[ℤ] O)) ≃ₐ[AlgebraicClosure ℚ]
      (PrimeSpectrum (AlgebraicClosure ℚ ⊗[ℚ] (ℚ ⊗[ℤ] O)) → AlgebraicClosure ℚ))
    (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (p : PrimeSpectrum (AlgebraicClosure ℚ ⊗[ℚ] (ℚ ⊗[ℤ] O))) :
    PrimeSpectrum (AlgebraicClosure ℚ ⊗[ℚ] (ℚ ⊗[ℤ] O)) :=
  (Pi.evalAlgHomEquiv (AlgebraicClosure ℚ)
    (PrimeSpectrum (AlgebraicClosure ℚ ⊗[ℚ] (ℚ ⊗[ℤ] O)))).symm (galoisTwistAlgHom e γ p)

private lemma galoisTwistAct_spec {O : Type*} [CommRing O]
    [Finite (PrimeSpectrum (AlgebraicClosure ℚ ⊗[ℚ] (ℚ ⊗[ℤ] O)))]
    (e : (AlgebraicClosure ℚ ⊗[ℚ] (ℚ ⊗[ℤ] O)) ≃ₐ[AlgebraicClosure ℚ]
      (PrimeSpectrum (AlgebraicClosure ℚ ⊗[ℚ] (ℚ ⊗[ℤ] O)) → AlgebraicClosure ℚ))
    (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (p : PrimeSpectrum (AlgebraicClosure ℚ ⊗[ℚ] (ℚ ⊗[ℤ] O)))
    (x : AlgebraicClosure ℚ ⊗[ℚ] (ℚ ⊗[ℤ] O)) :
    γ (e (Algebra.TensorProduct.congr γ.symm
      (AlgEquiv.refl : (ℚ ⊗[ℤ] O) ≃ₐ[ℚ] (ℚ ⊗[ℤ] O)) x) p) =
      e x (galoisTwistAct e γ p) := by
  have hev : Pi.evalAlgHom (AlgebraicClosure ℚ)
      (fun _ : PrimeSpectrum (AlgebraicClosure ℚ ⊗[ℚ] (ℚ ⊗[ℤ] O)) ↦ AlgebraicClosure ℚ)
      (galoisTwistAct e γ p) = galoisTwistAlgHom e γ p := by
    rw [← Pi.evalAlgHomEquiv_apply]
    exact (Pi.evalAlgHomEquiv (AlgebraicClosure ℚ)
      (PrimeSpectrum (AlgebraicClosure ℚ ⊗[ℚ] (ℚ ⊗[ℤ] O)))).apply_symm_apply
      (galoisTwistAlgHom e γ p)
  have hpt := AlgHom.congr_fun hev (e x)
  simpa [galoisTwistAlgHom] using hpt.symm

private lemma galoisTwistAct_symm_self {O : Type*} [CommRing O]
    [Finite (PrimeSpectrum (AlgebraicClosure ℚ ⊗[ℚ] (ℚ ⊗[ℤ] O)))]
    (e : (AlgebraicClosure ℚ ⊗[ℚ] (ℚ ⊗[ℤ] O)) ≃ₐ[AlgebraicClosure ℚ]
      (PrimeSpectrum (AlgebraicClosure ℚ ⊗[ℚ] (ℚ ⊗[ℤ] O)) → AlgebraicClosure ℚ))
    (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (p : PrimeSpectrum (AlgebraicClosure ℚ ⊗[ℚ] (ℚ ⊗[ℤ] O))) :
    galoisTwistAct e γ.symm (galoisTwistAct e γ p) = p := by
  let E := AlgebraicClosure ℚ
  let A := ℚ ⊗[ℤ] O
  let AE := E ⊗[ℚ] A
  apply Pi.evalAlgHom_injective (R := E) (ι := PrimeSpectrum AE)
  ext g
  simp only [Pi.evalAlgHom_apply]
  have h1 : γ.symm (e (Algebra.TensorProduct.congr γ.symm.symm
      (AlgEquiv.refl : A ≃ₐ[ℚ] A) (e.symm g)) (galoisTwistAct e γ p)) =
      g (galoisTwistAct e γ.symm (galoisTwistAct e γ p)) := by
    simpa using galoisTwistAct_spec e γ.symm (galoisTwistAct e γ p) (e.symm g)
  have hcomp : Algebra.TensorProduct.congr γ.symm (AlgEquiv.refl : A ≃ₐ[ℚ] A)
      (Algebra.TensorProduct.congr γ.symm.symm (AlgEquiv.refl : A ≃ₐ[ℚ] A) (e.symm g)) =
      e.symm g := by
    have hsymm : Algebra.TensorProduct.congr γ.symm (AlgEquiv.refl : A ≃ₐ[ℚ] A) =
        (Algebra.TensorProduct.congr γ.symm.symm (AlgEquiv.refl : A ≃ₐ[ℚ] A)).symm := by
      rw [← Algebra.TensorProduct.congr_symm]
      rfl
    rw [hsymm, AlgEquiv.symm_apply_apply]
  have h2 := galoisTwistAct_spec e γ p
    (Algebra.TensorProduct.congr γ.symm.symm (AlgEquiv.refl : A ≃ₐ[ℚ] A) (e.symm g))
  rw [hcomp] at h2
  rw [← h1, ← h2]
  simp

private lemma galois_permutes_etale_matrix {O ι : Type*} [CommRing O] [Finite ι]
    (b : Module.Basis ι ℤ O)
    (e : (AlgebraicClosure ℚ ⊗[ℚ] (ℚ ⊗[ℤ] O)) ≃ₐ[AlgebraicClosure ℚ]
      (PrimeSpectrum (AlgebraicClosure ℚ ⊗[ℚ] (ℚ ⊗[ℤ] O)) → AlgebraicClosure ℚ))
    (eqv : ι ≃ PrimeSpectrum (AlgebraicClosure ℚ ⊗[ℚ] (ℚ ⊗[ℤ] O)))
    (τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    ∃ π : Equiv.Perm ι,
      let bE := (b.baseChange ℚ).baseChange (AlgebraicClosure ℚ)
      let N : Matrix ι ι (AlgebraicClosure ℚ) := Matrix.of fun i j ↦ e (bE i) (eqv j)
      N.map τ.toRingHom = N.submatrix id π := by
  let E := AlgebraicClosure ℚ
  let A := ℚ ⊗[ℤ] O
  let AE := E ⊗[ℚ] A
  have : Finite (PrimeSpectrum AE) := eqv.finite_iff.mp inferInstance
  let bE := (b.baseChange ℚ).baseChange E
  let N : Matrix ι ι E := Matrix.of fun i j ↦ e (bE i) (eqv j)
  have hτA_base : ∀ i : ι,
      Algebra.TensorProduct.congr τ.symm (AlgEquiv.refl : A ≃ₐ[ℚ] A) (bE i) = bE i := by
    intro i
    have hbE : bE i = 1 ⊗ₜ[ℚ] (b.baseChange ℚ i) :=
      Module.Basis.baseChange_apply E (b.baseChange ℚ) i
    rw [hbE, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
    simp
  let σ : Equiv.Perm (PrimeSpectrum AE) :=
    { toFun := galoisTwistAct e τ
      invFun := galoisTwistAct e τ.symm
      left_inv := galoisTwistAct_symm_self e τ
      right_inv := galoisTwistAct_symm_self e τ.symm }
  let π : Equiv.Perm ι := eqv.trans (σ.trans eqv.symm)
  refine ⟨π, ?_⟩
  ext i j
  simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.of_apply, id_eq]
  change τ (e (bE i) (eqv j)) = e (bE i) (eqv (π j))
  have hpi : eqv (π j) = galoisTwistAct e τ (eqv j) := by
    dsimp only [π, σ]
    exact Equiv.apply_symm_apply eqv _
  rw [hpi, ← galoisTwistAct_spec e τ (eqv j) (bE i), hτA_base i]

/-- **Stickelberger's Congruence**: for every finite free commutative `ℤ`-algebra `O` and
every `ℤ`-basis `b` of `O`, the trace discriminant `Algebra.discr ℤ b` is congruent to `0`
or `1` modulo `4`. -/
theorem stickelberger_intDiscriminant_modFour {O ι : Type*} [CommRing O] [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι ℤ O) :
    Algebra.discr ℤ b % 4 = 0 ∨ Algebra.discr ℤ b % 4 = 1 := by
  classical
  -- Step 1: Handle vanishing discriminant, then base-change to `E = AlgebraicClosure ℚ`.
  by_cases hd0 : Algebra.discr ℤ b = 0
  · left
    simp [hd0]
  let E := AlgebraicClosure ℚ
  let A := ℚ ⊗[ℤ] O
  let AE := E ⊗[ℚ] A
  let bQ : Module.Basis ι ℚ A := b.baseChange ℚ
  let bE : Module.Basis ι E AE := bQ.baseChange E
  have hdiscrQ : Algebra.discr ℚ bQ = (Algebra.discr ℤ b : ℚ) := by
    simpa [bQ] using traceDiscriminant_baseChange (S := ℚ) b
  have hdiscrE : Algebra.discr E bE = algebraMap ℤ E (Algebra.discr ℤ b) := by
    rw [show Algebra.discr E bE = algebraMap ℚ E (Algebra.discr ℚ bQ) from
      traceDiscriminant_baseChange (S := E) bQ, hdiscrQ]
    exact (IsScalarTower.algebraMap_apply ℤ ℚ E (Algebra.discr ℤ b)).symm
  -- Step 2: Split the étale `E`-algebra `AE` and factor `traceMatrix E bE = N * Nᵀ`.
  have hunitE : IsUnit (Algebra.discr E bE) := by
    rw [hdiscrE, isUnit_iff_ne_zero]
    exact fun h ↦ hd0 (Int.cast_injective (α := E) (by simpa using h))
  have : Algebra.Etale E AE := (TauCeti.Algebra.etale_iff_isUnit_discr bE).mpr hunitE
  let e : AE ≃ₐ[E] (PrimeSpectrum AE → E) := Algebra.FormallyEtale.equivPiOfIsSepClosed E AE
  have : Module.Finite E AE := Module.Finite.of_basis bE
  have : IsArtinianRing AE := IsArtinianRing.of_finite E AE
  let : Fintype (PrimeSpectrum AE) := Fintype.ofFinite (PrimeSpectrum AE)
  have hcard : Fintype.card ι = Fintype.card (PrimeSpectrum AE) := by
    rw [← Module.finrank_eq_card_basis bE, e.toLinearEquiv.finrank_eq, Module.finrank_pi]
  let eqv : ι ≃ PrimeSpectrum AE := Fintype.equivOfCardEq hcard
  let N : Matrix ι ι E := Matrix.of fun i j ↦ e (bE i) (eqv j)
  have htraceMat : Algebra.traceMatrix E bE = N * Nᵀ := by
    ext i k
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, N]
    rw [← Algebra.trace_eq_of_algEquiv e (bE i * bE k), TauCeti.Algebra.trace_pi]
    refine (Fintype.sum_equiv eqv _ _ fun j ↦ ?_).symm
    simp [Algebra.trace_self]
  have hdiscrN : algebraMap ℤ E (Algebra.discr ℤ b) = N.det ^ 2 := by
    rw [← hdiscrE, Algebra.discr_def, htraceMat, Matrix.det_mul, Matrix.det_transpose, sq]
  -- Step 3: Show entries of `N`, and thus `N.detp 1` and `N.detp (-1)`, are `ℤ`-integral.
  have hintN : ∀ i j : ι, IsIntegral ℤ (N i j) := by
    intro i j
    have : Module.Finite ℤ O := Module.Finite.of_basis b
    have hi : IsIntegral ℤ (b i) := IsIntegral.of_finite ℤ (b i)
    let φ : O →ₐ[ℤ] E :=
      ((Pi.evalAlgHom E (fun _ : PrimeSpectrum AE ↦ E) (eqv j)).restrictScalars ℤ).comp
        ((e.toAlgHom.restrictScalars ℤ).comp
          (((Algebra.TensorProduct.includeRight (R := ℚ) (A := E) (B := A)).restrictScalars
            ℤ).comp (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := O))))
    have hval : φ (b i) = N i j := by
      have hbE : bE i = 1 ⊗ₜ[ℚ] (1 ⊗ₜ[ℤ] b i) := by
        dsimp [bE, bQ]
        rw [Module.Basis.baseChange_apply, Module.Basis.baseChange_apply]
      dsimp only [φ, N]
      simp only [AlgHom.coe_comp, AlgHom.coe_restrictScalars', Function.comp_apply,
        Algebra.TensorProduct.includeRight_apply, AlgEquiv.coe_toAlgHom, Pi.evalAlgHom_apply,
        Matrix.of_apply]
      rw [Algebra.TensorProduct.includeRight_apply, ← hbE]
    rw [← hval]
    exact hi.map φ
  have hintP : IsIntegral ℤ (N.detp 1) := isIntegral_detp 1 hintN
  have hintQ : IsIntegral ℤ (N.detp (-1)) := isIntegral_detp (-1) hintN
  -- Step 4: Descend `N.detp 1 + N.detp (-1)` and `N.detp 1 * N.detp (-1)` to `ℤ`.
  have hfixAdd : ∀ τ : E ≃ₐ[ℚ] E,
      τ (N.detp 1 + N.detp (-1)) = N.detp 1 + N.detp (-1) := by
    intro τ
    obtain ⟨π, hπ⟩ := galois_permutes_etale_matrix b e eqv τ
    rw [map_add]
    change τ.toRingHom (N.detp 1) + τ.toRingHom (N.detp (-1)) = _
    rw [← Matrix.detp_map, ← Matrix.detp_map, hπ]
    exact detp_add_detp_submatrix_perm N π
  have hfixMul : ∀ τ : E ≃ₐ[ℚ] E,
      τ (N.detp 1 * N.detp (-1)) = N.detp 1 * N.detp (-1) := by
    intro τ
    obtain ⟨π, hπ⟩ := galois_permutes_etale_matrix b e eqv τ
    rw [map_mul]
    change τ.toRingHom (N.detp 1) * τ.toRingHom (N.detp (-1)) = _
    rw [← Matrix.detp_map, ← Matrix.detp_map, hπ]
    exact detp_mul_detp_submatrix_perm N π
  obtain ⟨u, hu⟩ := exists_int_of_galois_fixed_integral (hintP.add hintQ) hfixAdd
  obtain ⟨v, hv⟩ := exists_int_of_galois_fixed_integral (hintP.mul hintQ) hfixMul
  -- Step 5: Conclude `Algebra.discr ℤ b = u ^ 2 - 4 * v`, whence residue `0` or `1` mod `4`.
  have hEq : Algebra.discr ℤ b = u ^ 2 - 4 * v := by
    apply Int.cast_injective (α := E)
    have hcast : algebraMap ℤ E (Algebra.discr ℤ b) = algebraMap ℤ E (u ^ 2 - 4 * v) := by
      rw [hdiscrN, det_sq_eq_detp_add_sq_sub_four_mul N, ← hu, ← hv]
      simp
    simpa using hcast
  rw [hEq]
  rcases Int.even_or_odd u with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · left
    have : (k + k) ^ 2 - 4 * v = 4 * (k ^ 2 - v) := by ring
    omega
  · right
    have : (2 * k + 1) ^ 2 - 4 * v = 4 * (k ^ 2 + k - v) + 1 := by ring
    omega

end Stickelberger

/-! ### Section 6: Dual-Number Discriminant and Non-Étaleness -/

section DualNumbers

/-- The trace discriminant of the ring of dual numbers `DualNumber R` in its canonical basis
`TauCeti.dualNumberBasis R` vanishes identically. -/
theorem traceDiscriminant_dualNumber {R : Type*} [CommRing R] :
    Algebra.discr R (TauCeti.dualNumberBasis R) = 0 := by
  rw [Algebra.discr_def]
  apply Matrix.det_eq_zero_of_row_eq_zero (1 : Fin 2)
  intro j
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, TauCeti.dualNumberBasis_one]
  have htr : ∀ x : DualNumber R, Algebra.trace R (DualNumber R) (DualNumber.eps * x) = 0 := by
    intro x
    rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace R (TauCeti.dualNumberBasis R),
      Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Algebra.coe_lmul_eq_mul,
      LinearMap.mul_apply', TauCeti.dualNumberBasis_zero, TauCeti.dualNumberBasis_one,
      DualNumber.dualNumberBasis_repr_zero, DualNumber.dualNumberBasis_repr_one,
      mul_one, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul,
      DualNumber.fst_eps, DualNumber.snd_eps, zero_mul, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_zero, zero_add, add_zero]
  exact htr (TauCeti.dualNumberBasis R j)

/-- Sharpness witness for the étale criterion: over every nontrivial commutative ring `R`,
the dual-number algebra `DualNumber R` fails to be étale, reflecting the vanishing of its
trace discriminant. -/
theorem not_etale_dualNumber {R : Type*} [CommRing R] [Nontrivial R] :
    ¬ Algebra.Etale R (DualNumber R) := by
  rw [TauCeti.Algebra.etale_iff_isUnit_discr (TauCeti.dualNumberBasis R),
    traceDiscriminant_dualNumber]
  exact not_isUnit_zero

/-! #### Sanity Witnesses on Quadratic Algebras -/

example (a b : ℤ) :
    (Algebra.discr ℤ (QuadraticAlgebra.basis a b) % 4 = 0 ∨
      Algebra.discr ℤ (QuadraticAlgebra.basis a b) % 4 = 1) ∧
    Algebra.discr ℤ (QuadraticAlgebra.basis (-1 : ℤ) 0) = -4 ∧
    Algebra.discr ℤ (QuadraticAlgebra.basis (1 : ℤ) 1) = 5 := by
  refine ⟨stickelberger_intDiscriminant_modFour (QuadraticAlgebra.basis a b), ?_, ?_⟩
  · rw [Algebra.discr_quadraticAlgebra, QuadraticAlgebra.discr_def]
    norm_num
  · rw [Algebra.discr_quadraticAlgebra, QuadraticAlgebra.discr_def]
    norm_num

example : Algebra.Etale ℚ (QuadraticAlgebra ℚ (-1) 0) := by
  rw [TauCeti.Algebra.etale_iff_isUnit_discr (QuadraticAlgebra.basis (-1 : ℚ) 0),
    Algebra.discr_quadraticAlgebra, QuadraticAlgebra.discr_def]
  norm_num

end DualNumbers

end PaperLib.RingTheory.Discriminant
