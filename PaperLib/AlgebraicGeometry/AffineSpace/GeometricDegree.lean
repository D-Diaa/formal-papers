/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.AffineSpace.GenericFiberCount
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Polynomial.Quotient
import TauCeti.RingTheory.Ideal.MinimalPrime.Basic
import TauCeti.RingTheory.Ideal.MinimalPrime.Finite
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Quotient

/-!
# Heintz Affine Geometric Degree

This module constructs Heintz's affine geometric degree (`affineGeometricDegree`) for pure
`r`-dimensional radical ideals `I ⊆ K[X₁, ..., X_n]` via the universal linear projection
`universalLinearProj`, establishes its characterizations (uniform arbitrary-characteristic
isolated/finite linear-section upper bounds, characteristic-zero generic linear-section exact count
and `sSup` characterization, additivity over irreducible components, comparison and generic equality
with fixed linear projections, and `GL_n(K)`-invariance), and verifies `affineGeometricDegree = 2`
for the parabola `V(X₁ - X₀²) ⊆ 𝔸²`. All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.AlgebraicGeometry.AffineSpace.linearProj`, `isolatedLinearSection`,
  `universalLinearIdeal`, `universalLinearProj`, `isComponentwiseDominant_universalLinearProj`:
  fixed and universal linear projections from `V(I) ⊆ 𝔸^n` to `𝔸^r`.
* `PaperLib.AlgebraicGeometry.AffineSpace.affineGeometricDegree`, `affineGeometricDegree_def`,
  `affineGeometricDegree_top`: Heintz's affine geometric degree.
* `PaperLib.AlgebraicGeometry.AffineSpace.isolatedLinearSection_ncard_le_affineGeometricDegree`,
  `linearSection_ncard_le_affineGeometricDegree`: arbitrary-characteristic uniform upper bound on
  isolated and finite linear-section points.
* `PaperLib.AlgebraicGeometry.AffineSpace.affineGeometricDegree_eq_sSup`,
`PaperLib.AlgebraicGeometry.AffineSpace.exists_ne_zero_linearSection_ncard_eq_affineGeometricDegree`
  (generic exact linear-section count and `sSup` characterization).
* `PaperLib.AlgebraicGeometry.AffineSpace.affineGeometricDegree_eq_sum_minimalPrimes`: additivity
  over irreducible components.
* `PaperLib.AlgebraicGeometry.AffineSpace.morphismDegree_linearProj_le_affineGeometricDegree`,
  `exists_ne_zero_morphismDegree_linearProj_eq_affineGeometricDegree`: comparison and generic
  equality with fixed linear projections.
* `PaperLib.AlgebraicGeometry.AffineSpace.linearCoordEquiv`,
  `affineGeometricDegree_linearChange`: invariance under `GL_n(K)`.
* `PaperLib.AlgebraicGeometry.AffineSpace.parabolaIdeal_affineGeometricDegree`: degree-2 parabola
  witness.

## References

* J. Heintz, *Definability and fast quantifier elimination in algebraically closed fields* (1983),
  Theoretical Computer Science 24(3), 239--277, doi:10.1016/0304-3975(83)90002-6.
* W. Fulton, *Intersection Theory* (1998), 2nd ed., Springer, doi:10.1007/978-1-4612-1700-8.
* [D. Eisenbud, *Commutative algebra*][Eisenbud1995] (1995), Graduate Texts in Mathematics 150,
  Springer, ISBN 978-0-387-94268-1, doi:10.1007/978-1-4612-5350-1.
-/

public section

open MvPolynomial Ideal
open scoped nonZeroDivisors

namespace PaperLib.AlgebraicGeometry.AffineSpace

/-- Combine point `x : Fin n → R` and matrix `L : Matrix (Fin r) (Fin n) R` into a point of
`Fin (n + r * n) → R`. -/
def pointMatrixVec {R : Type*} {n r : ℕ} (x : Fin n → R) (L : Matrix (Fin r) (Fin n) R) :
    Fin (n + r * n) → R := fun k ↦ match finSumFinEquiv.symm k with
  | Sum.inl j => x j
  | Sum.inr m => L (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2

/-- Combine matrix `L : Matrix (Fin r) (Fin n) R` and target `y : Fin r → R` into a point of
`Fin (r * n + r) → R`. -/
def projTargetVec {R : Type*} {n r : ℕ} (L : Matrix (Fin r) (Fin n) R) (y : Fin r → R) :
    Fin (r * n + r) → R := fun k ↦ match finSumFinEquiv.symm k with
  | Sum.inl m => L (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2
  | Sum.inr i => y i

private theorem pointMatrixVec_injective {R : Type*} {n r : ℕ} (L : Matrix (Fin r) (Fin n) R) :
    Function.Injective (fun x : Fin n → R ↦ pointMatrixVec x L) := fun x₁ x₂ h ↦ funext fun j ↦ by
  simpa [pointMatrixVec, finSumFinEquiv_symm_apply_castAdd] using
    congrFun h (Fin.castAdd (r * n) j)

section HeintzDegree

variable {K : Type*} [Field K]

/-- Fixed linear projection `K[Y₁, ..., Y_r] →ₐ[K] K[X₁, ..., X_n] ⧸ I` sending `Y_i` to the
linear form `∑_j L_{i,j} X_j` modulo `I`. -/
noncomputable def linearProj {n r : ℕ} (I : Ideal (MvPolynomial (Fin n) K))
    (L : Matrix (Fin r) (Fin n) K) : MvPolynomial (Fin r) K →ₐ[K] MvPolynomial (Fin n) K ⧸ I :=
  MvPolynomial.aeval fun i : Fin r ↦ Ideal.Quotient.mk I (∑ j : Fin n, C (L i j) * X j)

@[simp]
theorem linearProj_X {n r : ℕ} (I : Ideal (MvPolynomial (Fin n) K))
    (L : Matrix (Fin r) (Fin n) K) (i : Fin r) :
    linearProj I L (X i) = Ideal.Quotient.mk I (∑ j : Fin n, C (L i j) * X j) :=
  MvPolynomial.aeval_X _ i

/-- The linear section `V(I) ∩ {x | L x = y}` coincides with `fiberSet I (linearProj I L) y`. -/
theorem fiberSet_linearProj_eq {n r : ℕ} (I : Ideal (MvPolynomial (Fin n) K))
    (L : Matrix (Fin r) (Fin n) K) (y : Fin r → K) :
    fiberSet I (linearProj I L) y =
      MvPolynomial.zeroLocus K I ∩ {x : Fin n → K | L.mulVec x = y} := by
  ext x; rw [mem_fiberSet_iff_evalQuot, Set.mem_inter_iff]; constructor
  · rintro ⟨hxI, h⟩; refine ⟨hxI, funext fun i ↦ ?_⟩
    have hi := h (X i); rw [linearProj_X, evalQuot_mk, eval_X, map_sum] at hi
    simpa [Matrix.mulVec, dotProduct] using hi
  · rintro ⟨hxI, h⟩; refine ⟨hxI, fun p ↦ ?_⟩
    have hhom : (evalQuot hxI).comp (linearProj I L) = MvPolynomial.aeval y := by
      ext i; rw [AlgHom.comp_apply, linearProj_X, evalQuot_mk, MvPolynomial.aeval_X, map_sum]
      simpa [Matrix.mulVec, dotProduct] using congrFun h i
    simpa [MvPolynomial.aeval_eq_eval] using DFunLike.congr_fun hhom p

/-- Isolated points of the linear section `V(I) ∩ {x | L x = y}`. -/
noncomputable def isolatedLinearSection {n r : ℕ} (I : Ideal (MvPolynomial (Fin n) K))
    (L : Matrix (Fin r) (Fin n) K) (y : Fin r → K) : Set (Fin n → K) :=
  isolatedFiberPoints I (linearProj I L) y

/-- Definitional unfolding of `isolatedLinearSection`. -/
theorem isolatedLinearSection_def {n r : ℕ} (I : Ideal (MvPolynomial (Fin n) K))
    (L : Matrix (Fin r) (Fin n) K) (y : Fin r → K) :
    isolatedLinearSection I L y = isolatedFiberPoints I (linearProj I L) y := by rfl

/-- Extension of `I ⊆ K[X₁, ..., X_n]` to `K[X₁, ..., X_n, L₁₁, ..., L_rn]`. -/
noncomputable def universalLinearIdeal {n : ℕ} (I : Ideal (MvPolynomial (Fin n) K)) (r : ℕ) :
    Ideal (MvPolynomial (Fin (n + r * n)) K) :=
  I.map (MvPolynomial.rename (Fin.castAdd (r * n))).toRingHom

/-- Universal linear projection `K[L, Y] →ₐ[K] K[X, L] ⧸ I_ext`, sending `L_{i,j} ↦ L_{i,j}` and
`Y_i ↦ ∑_j L_{i,j} X_j`. -/
noncomputable def universalLinearProj {n : ℕ} (I : Ideal (MvPolynomial (Fin n) K)) (r : ℕ) :
    MvPolynomial (Fin (r * n + r)) K →ₐ[K]
      MvPolynomial (Fin (n + r * n)) K ⧸ universalLinearIdeal I r :=
  MvPolynomial.aeval fun k : Fin (r * n + r) ↦ match finSumFinEquiv.symm k with
    | Sum.inl m => Ideal.Quotient.mk (universalLinearIdeal I r) (X (Fin.natAdd n m))
    | Sum.inr i => Ideal.Quotient.mk (universalLinearIdeal I r)
        (∑ j : Fin n, X (Fin.natAdd n (finProdFinEquiv (i, j))) * X (Fin.castAdd (r * n) j))

private noncomputable def universalQuotEquiv {n : ℕ} (I : Ideal (MvPolynomial (Fin n) K)) (r : ℕ) :
    (MvPolynomial (Fin (n + r * n)) K ⧸ universalLinearIdeal I r) ≃ₐ[K]
      MvPolynomial (Fin (r * n)) (MvPolynomial (Fin n) K ⧸ I) := by
  let e1 : MvPolynomial (Fin (n + r * n)) K ≃ₐ[K]
      MvPolynomial (Fin (r * n)) (MvPolynomial (Fin n) K) :=
    (MvPolynomial.renameEquiv K (finSumFinEquiv.symm.trans (Equiv.sumComm _ _))).trans
      (MvPolynomial.sumAlgEquiv K (Fin (r * n)) (Fin n))
  have hmap : Ideal.map (MvPolynomial.C : MvPolynomial (Fin n) K →+*
      MvPolynomial (Fin (r * n)) (MvPolynomial (Fin n) K)) I =
      (universalLinearIdeal I r).map e1.toRingHom := by
    rw [universalLinearIdeal, Ideal.map_map]; congr 1
    apply MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun j ↦ ?_)
    · change C (C c) = e1 (rename (Fin.castAdd (r * n)) (C c)); simp [e1]
    · change C (X j) = e1 (rename (Fin.castAdd (r * n)) (X j))
      simp [e1, finSumFinEquiv_symm_apply_castAdd]
  exact (Ideal.quotientEquivAlg (universalLinearIdeal I r) (Ideal.map MvPolynomial.C I) e1
    hmap).trans ((MvPolynomial.quotientEquivQuotientMvPolynomial (σ := Fin (r * n))
      I).symm.restrictScalars K)

private theorem quotientEquivQuotientMvPolynomial_symm_mk {R σ : Type*} [CommRing R]
    (I : Ideal R) (p : MvPolynomial σ R) :
    (MvPolynomial.quotientEquivQuotientMvPolynomial (σ := σ) I).symm
      (Ideal.Quotient.mk (Ideal.map C I) p) = p.map (Ideal.Quotient.mk I) := by
  apply (MvPolynomial.quotientEquivQuotientMvPolynomial (σ := σ) I).injective
  rw [AlgEquiv.apply_symm_apply]
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.map_C]; simp [MvPolynomial.quotientEquivQuotientMvPolynomial]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp, MvPolynomial.map_X]; congr 1
    simp [MvPolynomial.quotientEquivQuotientMvPolynomial]

private theorem universalQuotEquiv_mk_castAdd {n : ℕ} (I : Ideal (MvPolynomial (Fin n) K)) (r : ℕ)
    (j : Fin n) : universalQuotEquiv I r (Ideal.Quotient.mk (universalLinearIdeal I r)
      (X (Fin.castAdd (r * n) j))) = C (Ideal.Quotient.mk I (X j)) := by
  change (MvPolynomial.quotientEquivQuotientMvPolynomial (σ := Fin (r * n)) I).symm
    (Ideal.Quotient.mk _ (MvPolynomial.sumAlgEquiv K (Fin (r * n)) (Fin n)
      (MvPolynomial.renameEquiv K (finSumFinEquiv.symm.trans (Equiv.sumComm _ _))
        (X (Fin.castAdd (r * n) j))))) = C (Ideal.Quotient.mk I (X j))
  rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, Equiv.trans_apply,
    finSumFinEquiv_symm_apply_castAdd, Equiv.sumComm_apply, Sum.swap_inl,
    MvPolynomial.sumAlgEquiv_X_inr, quotientEquivQuotientMvPolynomial_symm_mk, MvPolynomial.map_C]

private theorem universalQuotEquiv_mk_natAdd {n : ℕ} (I : Ideal (MvPolynomial (Fin n) K)) (r : ℕ)
    (m : Fin (r * n)) : universalQuotEquiv I r (Ideal.Quotient.mk (universalLinearIdeal I r)
      (X (Fin.natAdd n m))) = X m := by
  change (MvPolynomial.quotientEquivQuotientMvPolynomial (σ := Fin (r * n)) I).symm
    (Ideal.Quotient.mk _ (MvPolynomial.sumAlgEquiv K (Fin (r * n)) (Fin n)
      (MvPolynomial.renameEquiv K (finSumFinEquiv.symm.trans (Equiv.sumComm _ _))
        (X (Fin.natAdd n m))))) = X m
  rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, Equiv.trans_apply,
    finSumFinEquiv_symm_apply_natAdd, Equiv.sumComm_apply, Sum.swap_inr,
    MvPolynomial.sumAlgEquiv_X_inl, quotientEquivQuotientMvPolynomial_symm_mk, MvPolynomial.map_X]

private theorem map_mem_minimalPrimes_iff_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (Q : Ideal A) : Q.map e.toRingHom ∈ minimalPrimes B ↔ Q ∈ minimalPrimes A := by
  have he : ∀ R : Ideal A, (R.map e.toRingHom).comap e.toRingHom = R :=
    fun R ↦ Ideal.comap_map_of_bijective e.toRingHom e.bijective
  constructor
  · intro hQ; have : (Q.map e.toRingHom).IsPrime := hQ.1.1
    refine ⟨⟨by rw [← he Q]; exact Ideal.comap_isPrime e.toRingHom _, bot_le⟩,
      fun R ⟨hRp, _⟩ hRle ↦ ?_⟩
    have : R.IsPrime := hRp
    have hle := hQ.2 ⟨Ideal.map_isPrime_of_equiv e, bot_le⟩ (Ideal.map_mono hRle)
    intro x hx; rw [← he R]; exact hle (Ideal.mem_map_of_mem _ hx)
  · intro hQ; have : Q.IsPrime := hQ.1.1
    refine ⟨⟨Ideal.map_isPrime_of_equiv e, bot_le⟩, fun R' ⟨hR'p, _⟩ hR'le ↦ ?_⟩
    have : R'.IsPrime := hR'p
    have hle : R'.comap e.toRingHom ≤ Q := fun x hx ↦ by rw [← he Q]; exact hR'le hx
    exact Ideal.map_le_iff_le_comap.mpr (hQ.2 ⟨Ideal.comap_isPrime e.toRingHom R', bot_le⟩ hle)

private theorem minimalPrimes_mvPolynomial {A σ : Type*} [CommRing A]
    (Q : Ideal (MvPolynomial σ A)) :
    Q ∈ minimalPrimes (MvPolynomial σ A) ↔ ∃ P ∈ minimalPrimes A, Q = P.map MvPolynomial.C := by
  have hisPrime_map : ∀ P : Ideal A, P.IsPrime → (P.map (C : A →+* MvPolynomial σ A)).IsPrime :=
    fun P hP ↦ by
      have : P.IsPrime := hP; rw [← Ideal.Quotient.isDomain_iff_prime]
      exact MulEquiv.isDomain (MvPolynomial σ (A ⧸ P))
        (MvPolynomial.quotientEquivQuotientMvPolynomial (σ := σ) P).symm.toRingEquiv
  constructor
  · intro hQ; have : Q.IsPrime := hQ.1.1
    obtain ⟨P, hPmin, hP_le⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ Q.comap C)
    have hPC_le : P.map C ≤ Q := Ideal.map_le_iff_le_comap.mpr hP_le
    exact ⟨P, hPmin, (le_antisymm hPC_le (hQ.2 ⟨hisPrime_map P hPmin.1.1, bot_le⟩ hPC_le)).symm⟩
  · rintro ⟨P, hPmin, rfl⟩
    refine ⟨⟨hisPrime_map P hPmin.1.1, bot_le⟩, fun Q ⟨hQprime, _⟩ hQle ↦ ?_⟩
    have : Q.IsPrime := hQprime
    have hcomap_le : Q.comap C ≤ P := fun a ha ↦ by
      simpa [MvPolynomial.coeff_C] using (MvPolynomial.mem_map_C_iff.mp (hQle ha)) 0
    exact Ideal.map_le_iff_le_comap.mpr (hPmin.2 ⟨Ideal.comap_isPrime C Q, bot_le⟩ hcomap_le)

private theorem isPureDimensional_comap_minimalPrime {n r : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K))
    (hpure : TauCeti.IsPureDimensional r (PrimeSpectrum (MvPolynomial (Fin n) K ⧸ I)))
    {P : Ideal (MvPolynomial (Fin n) K ⧸ I)}
    (hPm : P ∈ minimalPrimes (MvPolynomial (Fin n) K ⧸ I)) :
    TauCeti.IsPureDimensional r
      (PrimeSpectrum (MvPolynomial (Fin n) K ⧸ P.comap (Ideal.Quotient.mk I))) := by
  have : P.IsPrime := hPm.1.1
  have : (P.comap (Ideal.Quotient.mk I)).IsPrime := Ideal.comap_isPrime _ P
  rw [TauCeti.isPureDimensional_primeSpectrum_iff]; intro R hR
  rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hR; subst hR
  rw [ringKrullDim_eq_of_ringEquiv ((RingEquiv.quotientBot _).trans
    (doubleQuotComapEquiv I P).symm.toRingEquiv)]
  exact TauCeti.isPureDimensional_primeSpectrum_iff.mp hpure P hPm

/-- `universalLinearIdeal I r` is radical whenever `I` is radical. -/
theorem universalLinearIdeal_isRadical {n : ℕ} (I : Ideal (MvPolynomial (Fin n) K))
    (hI : I.IsRadical) (r : ℕ) : (universalLinearIdeal I r).IsRadical := by
  rw [Ideal.isRadical_iff_quotient_reduced] at hI ⊢
  exact isReduced_of_injective (universalQuotEquiv I r).toRingHom (universalQuotEquiv I r).injective

/-- `K[X, L] ⧸ universalLinearIdeal I r` is pure-dimensional of dimension `r * n + r` whenever
`K[X] ⧸ I` is pure-dimensional of dimension `r`. -/
theorem isPureDimensional_universalLinearIdeal {n r : ℕ} (I : Ideal (MvPolynomial (Fin n) K))
    (hpure : TauCeti.IsPureDimensional r (PrimeSpectrum (MvPolynomial (Fin n) K ⧸ I))) :
    TauCeti.IsPureDimensional (r * n + r)
      (PrimeSpectrum (MvPolynomial (Fin (n + r * n)) K ⧸ universalLinearIdeal I r)) := by
  let A := MvPolynomial (Fin n) K ⧸ I; let e := universalQuotEquiv I r
  rw [TauCeti.isPureDimensional_primeSpectrum_iff]; intro Q hQ
  obtain ⟨P, hPmin, hQ'eq⟩ := (minimalPrimes_mvPolynomial _).mp
    ((map_mem_minimalPrimes_iff_of_ringEquiv e.toRingEquiv Q).mpr hQ)
  have hPdim : ringKrullDim (A ⧸ P) = r :=
    TauCeti.isPureDimensional_primeSpectrum_iff.mp hpure P hPmin
  let eqQ : ((MvPolynomial (Fin (n + r * n)) K ⧸ universalLinearIdeal I r) ⧸ Q) ≃+*
      MvPolynomial (Fin (r * n)) (A ⧸ P) :=
    (Ideal.quotientEquiv Q (Q.map e.toRingHom) e.toRingEquiv rfl).trans <|
      (Ideal.quotientEquivAlgOfEq K hQ'eq).toRingEquiv.trans
        (MvPolynomial.quotientEquivQuotientMvPolynomial (σ := Fin (r * n)) P).toRingEquiv.symm
  rw [ringKrullDim_eq_of_ringEquiv eqQ, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    hPdim, Nat.card_eq_fintype_card, Fintype.card_fin]; norm_cast; omega

private noncomputable def matrixSub {F : Type*} [CommRing F] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) F) : MvPolynomial (Fin r) F →ₐ[F] MvPolynomial (Fin r) F :=
  MvPolynomial.aeval fun i : Fin r ↦ ∑ k : Fin r, C (M i k) * X k

private theorem matrixSub_comp {F : Type*} [CommRing F] {r : ℕ}
    (M N : Matrix (Fin r) (Fin r) F) : (matrixSub N).comp (matrixSub M) = matrixSub (M * N) := by
  apply MvPolynomial.algHom_ext; intro i
  simp only [AlgHom.comp_apply, matrixSub, MvPolynomial.aeval_X, map_sum, map_mul,
    MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Finset.mul_sum]
  calc ∑ k : Fin r, ∑ l : Fin r, C (M i k) * (C (N k l) * X l)
      = ∑ l : Fin r, ∑ k : Fin r, C (M i k * N k l) * X l := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by
          rw [map_mul, mul_assoc]
    _ = ∑ l : Fin r, C ((M * N) i l) * X l :=
        Finset.sum_congr rfl fun l _ ↦ by rw [← Finset.sum_mul, ← map_sum, Matrix.mul_apply]

private theorem matrixSub_one {F : Type*} [CommRing F] {r : ℕ} :
    matrixSub (1 : Matrix (Fin r) (Fin r) F) = AlgHom.id F _ := by
  apply MvPolynomial.algHom_ext; intro i; simp [matrixSub, Matrix.one_apply]

/-- Core algebraic injectivity lemma: if `x : Fin n → B` has `r` algebraically independent entries
`x ∘ σ` in a `K`-domain `B`, then the universal linear map `K[L, Y] → B[L]` is injective. -/
private theorem injective_universalLinear_on_domain {B : Type*} [CommRing B]
    [Algebra K B] {n r : ℕ} (x : Fin n → B) (σ : Fin r ↪ Fin n)
    (hind : AlgebraicIndependent K (x ∘ σ)) :
    Function.Injective (MvPolynomial.aeval (R := K) (S₁ := MvPolynomial (Fin (r * n)) B)
      fun k : Fin (r * n + r) ↦ match finSumFinEquiv.symm k with
        | Sum.inl m => X m
        | Sum.inr i => ∑ j : Fin n, C (x j) * X (finProdFinEquiv (i, j))) := by
  classical
  let φ : MvPolynomial (Fin (r * n + r)) K →ₐ[K] MvPolynomial (Fin (r * n)) B :=
    MvPolynomial.aeval fun k ↦ match finSumFinEquiv.symm k with
      | Sum.inl m => X m
      | Sum.inr i => ∑ j : Fin n, C (x j) * X (finProdFinEquiv (i, j))
  let isS (m : Fin (r * n)) : Prop := (finProdFinEquiv.symm m).2 ∈ Set.range σ
  let S_idx := {m : Fin (r * n) // isS m}; let T_idx := {m : Fin (r * n) // ¬isS m}
  let eSplit : Fin (r * n) ≃ T_idx ⊕ S_idx :=
    (Equiv.sumCompl (fun m ↦ ¬isS m)).symm.trans (Equiv.sumCongr (Equiv.refl _)
      (Equiv.subtypeEquivRight fun _ ↦ not_not))
  let eDom : Fin (r * n + r) ≃ T_idx ⊕ (S_idx ⊕ Fin r) :=
    finSumFinEquiv.symm.trans <| (Equiv.sumCongr eSplit (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _)
  let eDomAlg : MvPolynomial (Fin (r * n + r)) K ≃ₐ[K]
      MvPolynomial T_idx (MvPolynomial (S_idx ⊕ Fin r) K) :=
    (MvPolynomial.renameEquiv K eDom).trans (MvPolynomial.sumAlgEquiv K T_idx (S_idx ⊕ Fin r))
  let eCodAlg : MvPolynomial (Fin (r * n)) B ≃ₐ[B] MvPolynomial T_idx (MvPolynomial S_idx B) :=
    (MvPolynomial.renameEquiv B eSplit).trans (MvPolynomial.sumAlgEquiv B T_idx S_idx)
  have hisS : ∀ (i k : Fin r), isS (finProdFinEquiv (i, σ k)) := fun i k ↦ by
    change (finProdFinEquiv.symm (finProdFinEquiv (i, σ k))).2 ∈ Set.range σ
    rw [Equiv.symm_apply_apply]; exact ⟨k, rfl⟩
  let yS (i : Fin r) : MvPolynomial S_idx B :=
    ∑ k : Fin r, C (x (σ k)) * X ⟨finProdFinEquiv (i, σ k), hisS i k⟩
  let baseHom : MvPolynomial (S_idx ⊕ Fin r) K →ₐ[K] MvPolynomial S_idx B :=
    MvPolynomial.aeval (Sum.elim (fun s : S_idx ↦ X s) yS)
  have hbase_inj : Function.Injective baseHom := by
    let eS : Fin r × Fin r ≃ S_idx :=
      { toFun := fun ⟨i, k⟩ ↦ ⟨finProdFinEquiv (i, σ k), hisS i k⟩
        invFun := fun s ↦ ((finProdFinEquiv.symm s.1).1,
          Classical.choose (show ∃ k, σ k = (finProdFinEquiv.symm s.1).2 from s.2))
        left_inv := fun ⟨i, k⟩ ↦ by
          simp only [Equiv.symm_apply_apply]
          exact Prod.ext rfl (σ.injective (Classical.choose_spec
            (show ∃ k', σ k' = σ k from ⟨k, rfl⟩)))
        right_inv := fun s ↦ by
          ext; dsimp
          rw [Classical.choose_spec (show ∃ k, σ k = (finProdFinEquiv.symm s.1).2 from s.2),
            Prod.mk.eta, Equiv.apply_symm_apply] }
    let F := FractionRing (MvPolynomial S_idx K)
    let embX : MvPolynomial (Fin r) (MvPolynomial S_idx K) →ₐ[K] MvPolynomial S_idx B :=
      ((MvPolynomial.mapAlgHom (MvPolynomial.aeval (R := K) (x ∘ σ))).comp
        (MvPolynomial.sumAlgEquiv K S_idx (Fin r)).toAlgHom).comp
          ((MvPolynomial.renameEquiv K (Equiv.sumComm (Fin r) S_idx)).toAlgHom.comp
            (MvPolynomial.sumAlgEquiv K (Fin r) S_idx).symm.toAlgHom)
    have haeval_inj : Function.Injective (MvPolynomial.aeval (R := K) (x ∘ σ)) :=
      (injective_iff_map_eq_zero _).mpr fun p hp ↦ hind.eq_zero_of_aeval_eq_zero p hp
    have hembX_inj : Function.Injective embX :=
      (MvPolynomial.map_injective _ haeval_inj).comp <|
        (MvPolynomial.sumAlgEquiv K S_idx (Fin r)).injective.comp <|
          (MvPolynomial.renameEquiv K (Equiv.sumComm (Fin r) S_idx)).injective.comp
            (MvPolynomial.sumAlgEquiv K (Fin r) S_idx).symm.injective
    let M0 : Matrix (Fin r) (Fin r) (MvPolynomial S_idx K) := Matrix.of fun i k ↦ X (eS (i, k))
    let M : Matrix (Fin r) (Fin r) F := M0.map (algebraMap (MvPolynomial S_idx K) F)
    have hdet_ne : M.det ≠ 0 := by
      have hmap_det : M.det = algebraMap (MvPolynomial S_idx K) F M0.det :=
        (RingHom.map_det (algebraMap (MvPolynomial S_idx K) F) M0).symm
      rw [hmap_det]
      apply (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr; intro h0
      let evId : S_idx → K := fun s ↦ if (eS.symm s).1 = (eS.symm s).2 then 1 else 0
      have h1 := congrArg (MvPolynomial.eval evId) h0; rw [map_zero, RingHom.map_det] at h1
      have hM1 : (MvPolynomial.eval evId).mapMatrix M0 = (1 : Matrix (Fin r) (Fin r) K) := by
        ext i k; simp [M0, evId, Matrix.one_apply]
      rw [hM1, Matrix.det_one] at h1; exact one_ne_zero h1
    let Minv : Matrix (Fin r) (Fin r) F := (M.det)⁻¹ • M.adjugate
    have hM_mul : M * Minv = 1 := by
      simp only [Minv, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet_ne,
        one_smul]
    let linSub : MvPolynomial (Fin r) (MvPolynomial S_idx K) →ₐ[MvPolynomial S_idx K]
        MvPolynomial (Fin r) (MvPolynomial S_idx K) := matrixSub M0
    have hlinSub_inj : Function.Injective linSub := by
      have hcomm : ∀ p : MvPolynomial (Fin r) (MvPolynomial S_idx K),
          (linSub p).map (algebraMap (MvPolynomial S_idx K) F) =
            matrixSub M (p.map (algebraMap (MvPolynomial S_idx K) F)) := fun p ↦ by
        induction p using MvPolynomial.induction_on with
        | C a => simp [linSub, matrixSub]
        | add a b ha hb => simp [map_add, ha, hb]
        | mul_X a i ha =>
          rw [map_mul, map_mul, ha, map_mul, map_mul]; congr 1; simp [linSub, matrixSub, M]
      intro p q hpq
      apply MvPolynomial.map_injective (algebraMap (MvPolynomial S_idx K) F)
        (IsFractionRing.injective _ _)
      have h1 : matrixSub M (p.map (algebraMap _ F)) = matrixSub M (q.map (algebraMap _ F)) := by
        rw [← hcomm p, ← hcomm q, hpq]
      have h2 := congrArg (matrixSub Minv) h1
      have hcomp := matrixSub_comp M Minv; rw [hM_mul, matrixSub_one] at hcomp
      simpa [AlgHom.comp_apply] using
        (DFunLike.congr_fun hcomp _).symm.trans (h2.trans (DFunLike.congr_fun hcomp _))
    have hfac : baseHom = (embX.comp (linSub.restrictScalars K)).comp
        ((MvPolynomial.sumAlgEquiv K (Fin r) S_idx).toAlgHom.comp
          (MvPolynomial.renameEquiv K (Equiv.sumComm S_idx (Fin r))).toAlgHom) := by
      have hembX_C : ∀ p : MvPolynomial S_idx K, embX (C p) = p.map (algebraMap K B) := fun p ↦ by
        induction p using MvPolynomial.induction_on with
        | C a => simp [embX]
        | add a b ha hb => simp [map_add, ha, hb]
        | mul_X a s ha => simp [embX, map_mul, ha]
      have hembX_X : ∀ k : Fin r, embX (X k) = C (x (σ k)) := fun k ↦ by simp [embX]
      apply MvPolynomial.algHom_ext; rintro (s | i)
      · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgHom.coe_restrictScalars',
          baseHom, MvPolynomial.aeval_X, Sum.elim_inl, MvPolynomial.renameEquiv_apply,
          MvPolynomial.rename_X, Equiv.sumComm_apply, Sum.swap_inl,
          MvPolynomial.sumAlgEquiv_X_inr, linSub, matrixSub, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq, hembX_C, MvPolynomial.map_X]
      · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgHom.coe_restrictScalars',
          baseHom, MvPolynomial.aeval_X, Sum.elim_inr, MvPolynomial.renameEquiv_apply,
          MvPolynomial.rename_X, Equiv.sumComm_apply, Sum.swap_inr,
          MvPolynomial.sumAlgEquiv_X_inl, linSub, matrixSub, map_sum, map_mul, hembX_C, hembX_X,
          M0, Matrix.of_apply, MvPolynomial.map_X, yS, eS, Equiv.coe_fn_mk]
        exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hfac]
    exact hembX_inj.comp (hlinSub_inj.comp
      ((MvPolynomial.sumAlgEquiv K (Fin r) S_idx).injective.comp
        (MvPolynomial.renameEquiv K (Equiv.sumComm S_idx (Fin r))).injective))
  intro p q hpq
  suffices ∀ f : MvPolynomial T_idx (MvPolynomial (S_idx ⊕ Fin r) K),
      eCodAlg (φ (eDomAlg.symm f)) = 0 → f = 0 by
    have h0 : eCodAlg (φ (p - q)) = 0 := by rw [map_sub, hpq, sub_self, map_zero]
    exact sub_eq_zero.mp (eDomAlg.injective
      ((this (eDomAlg (p - q)) (by simpa using h0)).trans (map_zero eDomAlg).symm))
  intro f hf; by_contra hf_ne
  obtain ⟨m₀, hm₀, hm₀_min⟩ := Finset.exists_min_image f.support
    (fun m ↦ m.sum fun _ k ↦ k) (MvPolynomial.support_nonempty.mpr hf_ne)
  let ψ : MvPolynomial (S_idx ⊕ Fin r) K →ₐ[K] MvPolynomial T_idx (MvPolynomial S_idx B) :=
    ((eCodAlg.restrictScalars K).toAlgHom.comp φ).comp
      (eDomAlg.symm.toAlgHom.comp (IsScalarTower.toAlgHom K (MvPolynomial (S_idx ⊕ Fin r) K) _))
  have hψ_const : ∀ c : MvPolynomial (S_idx ⊕ Fin r) K, (ψ c).coeff 0 = baseHom c := fun c ↦ by
    have hring : MvPolynomial.constantCoeff.comp ψ.toRingHom = baseHom.toRingHom := by
      apply MvPolynomial.ringHom_ext (fun a ↦ ?_) (fun u ↦ ?_)
      · change (ψ (C a)).coeff 0 = baseHom (C a)
        simp [ψ, baseHom, eCodAlg, eDomAlg, φ, eDom, eSplit]
      · cases u with
        | inl s =>
          change (ψ (X (Sum.inl s))).coeff 0 = baseHom (X (Sum.inl s))
          have h1 : eDomAlg.symm (C (X (Sum.inl s))) = X (Fin.castAdd r s.1) := by
            simp [eDomAlg, eDom, eSplit, finSumFinEquiv_apply_left]; rfl
          have h2 : eSplit s.1 = Sum.inr s := by simp [eSplit, s.2]; rfl
          simp [ψ, baseHom, h1, φ, finSumFinEquiv_symm_apply_castAdd, eCodAlg, h2]
        | inr i =>
          change (ψ (X (Sum.inr i))).coeff 0 = baseHom (X (Sum.inr i))
          have h1 : eDomAlg.symm (C (X (Sum.inr i))) = X (Fin.natAdd (r * n) i) := by
            simp [eDomAlg, eDom, finSumFinEquiv_apply_right]
          have hψi : ψ (X (Sum.inr i)) =
              ∑ j : Fin n, C (C (x j)) * eCodAlg (X (finProdFinEquiv (i, j))) := by
            simp only [ψ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.restrictScalars_apply,
              IsScalarTower.coe_toAlgHom', MvPolynomial.algebraMap_eq, h1, φ, MvPolynomial.aeval_X,
              finSumFinEquiv_symm_apply_natAdd, map_sum, map_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by congr 1; simp [eCodAlg]
          rw [hψi, coeff_sum]
          have hterm : ∀ j : Fin n,
              (C (C (x j)) * eCodAlg (X (finProdFinEquiv (i, j)))).coeff 0 =
                if h : isS (finProdFinEquiv (i, j)) then C (x j) * X ⟨finProdFinEquiv (i, j), h⟩
                else 0 := fun j ↦ by
            rw [coeff_C_mul]
            by_cases h : isS (finProdFinEquiv (i, j))
            · rw [dite_eq_left_of_eq_true (eq_true h)]
              have he : eSplit (finProdFinEquiv (i, j)) = Sum.inr ⟨finProdFinEquiv (i, j), h⟩ := by
                simp [eSplit, h]; rfl
              have hcod : eCodAlg (X (finProdFinEquiv (i, j))) =
                  C (X ⟨finProdFinEquiv (i, j), h⟩) := by simp [eCodAlg, he]
              rw [hcod, coeff_C]; simp
            · rw [dite_eq_right_of_eq_false (eq_false h)]
              have he : eSplit (finProdFinEquiv (i, j)) = Sum.inl ⟨finProdFinEquiv (i, j), h⟩ := by
                simp [eSplit, h]
              have hcod : eCodAlg (X (finProdFinEquiv (i, j))) =
                  X ⟨finProdFinEquiv (i, j), h⟩ := by simp [eCodAlg, he]
              rw [hcod, MvPolynomial.coeff_X, ite_eq_right_iff.mpr fun h0 ↦
                absurd h0 (Finsupp.single_ne_zero.mpr one_ne_zero), mul_zero]
          simp_rw [hterm]; simp only [baseHom, MvPolynomial.aeval_X, Sum.elim_inr, yS]
          rw [← Finset.sum_subset (Finset.filter_subset (fun j ↦ isS (finProdFinEquiv (i, j)))
            Finset.univ) (fun j _ hj ↦ dite_eq_right_of_eq_false (eq_false (by simpa using hj)))]
          have hisS_iff : ∀ j : Fin n, isS (finProdFinEquiv (i, j)) → ∃ k, σ k = j := fun j h ↦ by
            change (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 ∈ Set.range σ at h
            rwa [Equiv.symm_apply_apply] at h
          refine Finset.sum_bij (fun j hj ↦ Classical.choose (hisS_iff j
            (Finset.mem_filter.mp hj).2)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
          · intro j₁ hj₁ j₂ hj₂ h
            have h1 := Classical.choose_spec (hisS_iff j₁ (Finset.mem_filter.mp hj₁).2)
            have h2 := Classical.choose_spec (hisS_iff j₂ (Finset.mem_filter.mp hj₂).2)
            rw [← h1, ← h2, h]
          · intro k _
            exact ⟨σ k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hisS i k⟩,
              σ.injective (Classical.choose_spec (show ∃ k', σ k' = σ k from ⟨k, rfl⟩))⟩
          · intro j hj
            have hjs : isS (finProdFinEquiv (i, j)) := (Finset.mem_filter.mp hj).2
            rw [dite_eq_left_of_eq_true (eq_true hjs)]
            have hspec := Classical.choose_spec (hisS_iff j hjs)
            congr 1; · rw [hspec]
            · congr 1; apply Subtype.ext; simp [hspec]
    exact DFunLike.congr_fun hring c
  have hcoeff_m₀ : (eCodAlg (φ (eDomAlg.symm f))).coeff m₀ = baseHom (f.coeff m₀) := by
    have hexpand : eCodAlg (φ (eDomAlg.symm f)) =
        ∑ m ∈ f.support, ψ (f.coeff m) * monomial m 1 := by
      conv_lhs => rw [f.as_sum]
      rw [map_sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_mul]; congr 1
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod, map_prod, map_prod]
      have hX : ∀ t : T_idx, eCodAlg (φ (eDomAlg.symm (X t))) = X t := fun t ↦ by
        have h1 : eDomAlg.symm (X t) = X (Fin.castAdd r t.1) := by
          simp [eDomAlg, eDom, eSplit, finSumFinEquiv_apply_left]; rfl
        have h2 : eSplit t.1 = Sum.inl t := by simp [eSplit, t.2]
        simp [h1, φ, finSumFinEquiv_symm_apply_castAdd, eCodAlg, h2]
      simp_rw [map_pow, hX]
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    rw [hexpand, coeff_sum, Finset.sum_eq_single m₀]
    · rw [MvPolynomial.coeff_mul_monomial', ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
        tsub_self, mul_one]
      exact hψ_const (f.coeff m₀)
    · intro m hm hne
      rw [MvPolynomial.coeff_mul_monomial', ite_eq_right_iff.mpr fun hle ↦ by
        exfalso
        have hsum_ge : (∑ u : T_idx, m₀ u) ≤ ∑ u : T_idx, m u := by
          have := hm₀_min m hm
          rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at this
        apply hne; ext t; by_contra hlt
        have hstrict : (∑ u : T_idx, m u) < ∑ u : T_idx, m₀ u :=
          Finset.sum_lt_sum (fun u _ ↦ hle u) ⟨t, Finset.mem_univ t, lt_of_le_of_ne (hle t) hlt⟩
        omega]
    · intro h; exact absurd hm₀ h
  have hzero : baseHom (f.coeff m₀) = 0 := by rw [← hcoeff_m₀, hf]; simp
  exact (MvPolynomial.mem_support_iff.mp hm₀) (hbase_inj (hzero.trans (map_zero baseHom).symm))

/-- The universal linear projection is componentwise dominant for every pure `r`-dimensional ideal
`I ⊆ K[X₁, ..., X_n]`. -/
theorem isComponentwiseDominant_universalLinearProj {n r : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K))
    (hpure : TauCeti.IsPureDimensional r (PrimeSpectrum (MvPolynomial (Fin n) K ⧸ I))) :
    IsComponentwiseDominant (universalLinearProj I r) := by
  classical
  let A := MvPolynomial (Fin n) K ⧸ I; let e := universalQuotEquiv I r
  rw [isComponentwiseDominant_iff]; intro Q hQ
  obtain ⟨P, hPmin, hQ'eq⟩ := (minimalPrimes_mvPolynomial _).mp
    ((map_mem_minimalPrimes_iff_of_ringEquiv e.toRingEquiv Q).mpr hQ)
  have : P.IsPrime := hPmin.1.1
  let B := A ⧸ P
  have hPdim : ringKrullDim B = r := TauCeti.isPureDimensional_primeSpectrum_iff.mp hpure P hPmin
  let x : Fin n → B := fun j ↦ Ideal.Quotient.mk P (Ideal.Quotient.mk I (X j))
  have hadj_top : Algebra.adjoin K (Set.range x) = ⊤ := by
    rw [eq_top_iff]; intro b hb; clear hb
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    induction p using MvPolynomial.induction_on with
    | C c =>
      change Ideal.Quotient.mk P (Ideal.Quotient.mk I (algebraMap K _ c)) ∈ _
      exact Subalgebra.algebraMap_mem _ c
    | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
    | mul_X p j hp => rw [map_mul, map_mul]; exact mul_mem hp (Algebra.subset_adjoin ⟨j, rfl⟩)
  have : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range x)) B := ⟨fun b ↦ by
    have hb : b ∈ Algebra.adjoin K (Set.range x) := by rw [hadj_top]; trivial
    exact (isIntegral_algebraMap (R := Algebra.adjoin K (Set.range x)) (x := ⟨b, hb⟩)).isAlgebraic⟩
  obtain ⟨t, _, ht_sub, ht_basis⟩ := exists_isTranscendenceBasis_between (R := K) (A := B)
    ∅ (Set.range x) (Set.empty_subset _)
    ((algebraicIndependent_empty_iff K B).mpr (algebraMap K B).injective)
  have htrdeg : (Algebra.trdeg K B).toNat = r := by
    have h := TauCeti.ringKrullDim_eq_toNat_trdeg K B; rw [hPdim] at h
    exact WithBot.coe_injective (WithTop.coe_injective h.symm)
  have ht_fin : t.Finite := (Set.finite_range x).subset ht_sub
  let : Fintype t := ht_fin.fintype
  have ht_card : ht_fin.toFinset.card = r := by
    rw [← htrdeg, ← ht_basis.cardinalMk_eq_trdeg, Cardinal.mk_fintype, Cardinal.toNat_natCast]
    exact Set.Finite.card_toFinset ht_fin
  let σ_aux : Fin r ≃ ht_fin.toFinset :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, ht_card])).symm
  choose σFun hσFun using fun k : Fin r ↦ ht_sub (ht_fin.mem_toFinset.mp (σ_aux k).2)
  let σ : Fin r ↪ Fin n := ⟨σFun, fun k₁ k₂ h ↦ σ_aux.injective <| Subtype.ext <| by
    rw [← hσFun k₁, ← hσFun k₂, h]⟩
  have hind : AlgebraicIndependent K (x ∘ σ) := by
    have hcomp : x ∘ σ = (fun u : t ↦ u.1) ∘
        (fun k : Fin r ↦ ⟨(σ_aux k).1, ht_fin.mem_toFinset.mp (σ_aux k).2⟩) := funext hσFun
    rw [hcomp]; exact ht_basis.1.comp _ fun k₁ k₂ h ↦
      σ_aux.injective (Subtype.ext (congrArg (Subtype.val : t → B) h))
  let eqQ : ((MvPolynomial (Fin (n + r * n)) K ⧸ universalLinearIdeal I r) ⧸ Q) ≃ₐ[K]
      MvPolynomial (Fin (r * n)) B :=
    (Ideal.quotientEquivAlg Q (Q.map e.toRingHom) e rfl).trans <|
      (Ideal.quotientEquivAlgOfEq K hQ'eq).trans
        ((MvPolynomial.quotientEquivQuotientMvPolynomial (σ := Fin (r * n)) P).symm.restrictScalars
          K)
  have heqQ_mk : ∀ a : MvPolynomial (Fin (n + r * n)) K ⧸ universalLinearIdeal I r,
      eqQ (Ideal.Quotient.mk Q a) = (e a).map (Ideal.Quotient.mk P) := fun a ↦
    quotientEquivQuotientMvPolynomial_symm_mk P (e a)
  have hcomp_eq : eqQ.toAlgHom.comp ((Ideal.Quotient.mkₐ K Q).comp (universalLinearProj I r)) =
      MvPolynomial.aeval (R := K) (S₁ := MvPolynomial (Fin (r * n)) B)
        (fun k : Fin (r * n + r) ↦ match finSumFinEquiv.symm k with
          | Sum.inl m => X m
          | Sum.inr i => ∑ j : Fin n, C (x j) * X (finProdFinEquiv (i, j))) := by
    apply MvPolynomial.algHom_ext; intro k
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgEquiv.coe_toAlgHom,
      universalLinearProj, MvPolynomial.aeval_X]
    cases finSumFinEquiv.symm k with
    | inl m => dsimp only; rw [heqQ_mk, universalQuotEquiv_mk_natAdd, MvPolynomial.map_X]
    | inr i =>
      dsimp only; rw [heqQ_mk, map_sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, map_mul, map_mul, universalQuotEquiv_mk_natAdd, universalQuotEquiv_mk_castAdd,
        MvPolynomial.map_X, MvPolynomial.map_C]
      exact mul_comm _ _
  intro p q hpq
  exact injective_universalLinear_on_domain x σ hind
    (by simpa [← hcomp_eq] using congrArg eqQ hpq)

/-- **Heintz's affine geometric degree** of a pure `r`-dimensional radical ideal
`I ⊆ K[X₁, ..., X_n]`: `0` if `I = ⊤` (or not radical pure `r`-dimensional), and otherwise the
morphism degree of `universalLinearProj I r`. -/
noncomputable def affineGeometricDegree {n : ℕ} (I : Ideal (MvPolynomial (Fin n) K)) (r : ℕ) : ℕ :=
  @dite _ (I ≠ ⊤ ∧ I.IsRadical ∧
      TauCeti.IsPureDimensional r (PrimeSpectrum (MvPolynomial (Fin n) K ⧸ I)))
    (Classical.propDecidable _)
    (fun h ↦
      have : IsReduced (MvPolynomial (Fin (n + r * n)) K ⧸ universalLinearIdeal I r) :=
        (Ideal.isRadical_iff_quotient_reduced _).mp (universalLinearIdeal_isRadical I h.2.1 r)
      morphismDegree (isComponentwiseDominant_universalLinearProj I h.2.2))
    (fun _ ↦ 0)

/-- Definitional unfolding of `affineGeometricDegree` for a proper pure `r`-dimensional radical
ideal `I`. -/
theorem affineGeometricDegree_def {n r : ℕ} (I : Ideal (MvPolynomial (Fin n) K))
    (hI_top : I ≠ ⊤) (hI : I.IsRadical)
    (hpure : TauCeti.IsPureDimensional r (PrimeSpectrum (MvPolynomial (Fin n) K ⧸ I))) :
    have : IsReduced (MvPolynomial (Fin (n + r * n)) K ⧸ universalLinearIdeal I r) :=
      (Ideal.isRadical_iff_quotient_reduced _).mp (universalLinearIdeal_isRadical I hI r)
    affineGeometricDegree I r =
      morphismDegree (isComponentwiseDominant_universalLinearProj I hpure) := by
  simp only [affineGeometricDegree]
  exact dite_eq_left_of_eq_true (eq_true ⟨hI_top, hI, hpure⟩)

@[simp]
theorem affineGeometricDegree_top {n : ℕ} (r : ℕ) :
    affineGeometricDegree (⊤ : Ideal (MvPolynomial (Fin n) K)) r = 0 := by
  simp only [affineGeometricDegree, ne_eq, not_true_eq_false, false_and, ↓reduceDIte]

private theorem fiberSet_universalLinearProj_eq {n r : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (L : Matrix (Fin r) (Fin n) K) (y : Fin r → K) :
    fiberSet (universalLinearIdeal I r) (universalLinearProj I r) (projTargetVec L y) =
      (fun x : Fin n → K ↦ pointMatrixVec x L) ''
        (MvPolynomial.zeroLocus K I ∩ {x : Fin n → K | L.mulVec x = y}) := by
  ext z; rw [mem_fiberSet_iff_evalQuot]; constructor
  · rintro ⟨hzI, hev⟩
    let x : Fin n → K := fun j ↦ z (Fin.castAdd (r * n) j)
    have hz_mat : ∀ m : Fin (r * n), z (Fin.natAdd n m) =
        L (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2 := fun m ↦ by
      simpa only [universalLinearProj, MvPolynomial.aeval_X, finSumFinEquiv_symm_apply_castAdd,
        evalQuot_mk, eval_X, projTargetVec] using hev (X (Fin.castAdd r m))
    have hz_eq : pointMatrixVec x L = z := by
      funext k; simp only [pointMatrixVec]
      cases hk : finSumFinEquiv.symm k with
      | inl j =>
        have hk' : k = Fin.castAdd (r * n) j := by
          rw [← Equiv.apply_symm_apply finSumFinEquiv k, hk]; exact finSumFinEquiv_apply_left j
        rw [hk']
      | inr m =>
        have hk' : k = Fin.natAdd n m := by
          rw [← Equiv.apply_symm_apply finSumFinEquiv k, hk]; exact finSumFinEquiv_apply_right m
        rw [hk', hz_mat m]
    refine ⟨x, ⟨fun p hp ↦ ?_, funext fun i ↦ ?_⟩, hz_eq⟩
    · simpa [MvPolynomial.aeval_eq_eval, MvPolynomial.eval_rename, Function.comp_def, x] using
        hzI (MvPolynomial.rename (Fin.castAdd (r * n)) p) (Ideal.mem_map_of_mem _ hp)
    · have hi := hev (X (Fin.natAdd (r * n) i))
      simp only [universalLinearProj, MvPolynomial.aeval_X, finSumFinEquiv_symm_apply_natAdd,
        evalQuot_mk, eval_X, map_sum, map_mul, projTargetVec] at hi
      simp only [Matrix.mulVec, dotProduct]; convert hi using 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hz_mat (finProdFinEquiv (i, j)), Equiv.symm_apply_apply]
  · rintro ⟨x, ⟨hxI, hLx⟩, rfl⟩
    have hzI : pointMatrixVec x L ∈ MvPolynomial.zeroLocus K (universalLinearIdeal I r) := by
      intro p hp; change p ∈ RingHom.ker (MvPolynomial.aeval (pointMatrixVec x L)).toRingHom
      refine (Ideal.map_le_iff_le_comap.mpr fun q hq ↦ ?_) hp
      change MvPolynomial.aeval (pointMatrixVec x L)
        (MvPolynomial.rename (Fin.castAdd (r * n)) q) = 0
      simpa [MvPolynomial.aeval_eq_eval, MvPolynomial.eval_rename, Function.comp_def,
        pointMatrixVec, finSumFinEquiv_symm_apply_castAdd] using hxI q hq
    refine ⟨hzI, fun p ↦ ?_⟩
    have hhom : (evalQuot hzI).comp (universalLinearProj I r) =
        MvPolynomial.aeval (projTargetVec L y) := by
      ext k; simp only [AlgHom.comp_apply, universalLinearProj, MvPolynomial.aeval_X, projTargetVec]
      cases hk : finSumFinEquiv.symm k with
      | inl m => simp [evalQuot_mk, pointMatrixVec, finSumFinEquiv_symm_apply_natAdd]
      | inr i =>
        simp only [evalQuot_mk, map_sum, map_mul, eval_X, pointMatrixVec,
          finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_castAdd,
          Equiv.symm_apply_apply]
        simpa [Matrix.mulVec, dotProduct] using congrFun hLx i
    simpa [MvPolynomial.aeval_eq_eval] using DFunLike.congr_fun hhom p

/-- **Heintz Characterization 1(a) (Uniform isolated linear-section bound, arbitrary
characteristic)**: For every `L : Matrix (Fin r) (Fin n) K` and `y : Fin r → K`, the isolated points
of `V(I) ∩ {x | L x = y}` have cardinality at most `affineGeometricDegree I r`. -/
theorem isolatedLinearSection_ncard_le_affineGeometricDegree {n r : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (hI : I.IsRadical)
    (hpure : TauCeti.IsPureDimensional r (PrimeSpectrum (MvPolynomial (Fin n) K ⧸ I)))
    (L : Matrix (Fin r) (Fin n) K) (y : Fin r → K) :
    (isolatedLinearSection I L y).ncard ≤ affineGeometricDegree I r := by
  by_cases hI_top : I = ⊤
  · subst hI_top
    have hempty : isolatedLinearSection (⊤ : Ideal (MvPolynomial (Fin n) K)) L y = ∅ := by
      ext x; simp only [Set.mem_empty_iff_false, iff_false]; intro hx
      have hxI := (mem_fiberSet_iff_evalQuot.mp (mem_isolatedFiberPoints_iff.mp hx).1).1
      have h1 := hxI 1 Submodule.mem_top; simp at h1
    rw [hempty, Set.ncard_empty]; exact Nat.zero_le _
  · have hIext_rad := universalLinearIdeal_isRadical I hI r
    have hIext_pure := isPureDimensional_universalLinearIdeal I hpure
    have hdom := isComponentwiseDominant_universalLinearProj I hpure
    have : IsReduced (MvPolynomial (Fin (n + r * n)) K ⧸ universalLinearIdeal I r) :=
      (Ideal.isRadical_iff_quotient_reduced _).mp hIext_rad
    rw [affineGeometricDegree_def I hI_top hI hpure]
    have hbound := isolatedFiberPoints_ncard_le_morphismDegree (universalLinearIdeal I r)
      hIext_rad hIext_pure (universalLinearProj I r) hdom (projTargetVec L y)
    have hsub : (fun x ↦ pointMatrixVec x L) '' isolatedLinearSection I L y ⊆
        isolatedFiberPoints (universalLinearIdeal I r) (universalLinearProj I r)
          (projTargetVec L y) := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨hx_fib, hx_min⟩ := mem_isolatedFiberPoints_iff.mp hx
      have hx_zero : x ∈ MvPolynomial.zeroLocus K I := (mem_fiberSet_iff_evalQuot.mp hx_fib).1
      have hMx_fib : pointMatrixVec x L ∈
          fiberSet (universalLinearIdeal I r) (universalLinearProj I r) (projTargetVec L y) := by
        rw [fiberSet_universalLinearProj_eq]
        exact ⟨x, (fiberSet_linearProj_eq I L y) ▸ hx_fib, rfl⟩
      have hMx_zero := (mem_fiberSet_iff_evalQuot.mp hMx_fib).1
      have hMx_le := (mem_fiberSet_iff.mp hMx_fib).2
      rw [mem_isolatedFiberPoints_iff]; refine ⟨hMx_fib, ?_⟩
      let evL : MvPolynomial (Fin (n + r * n)) K →ₐ[K] MvPolynomial (Fin n) K :=
        MvPolynomial.aeval fun k ↦ match finSumFinEquiv.symm k with
          | Sum.inl j => X j
          | Sum.inr m => C (L (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2)
      let specPre : MvPolynomial (Fin (n + r * n)) K →ₐ[K] (MvPolynomial (Fin n) K ⧸ I) :=
        (Ideal.Quotient.mkₐ K I).comp evL
      have hcomp_ren : evL.comp (MvPolynomial.rename (Fin.castAdd (r * n))) = AlgHom.id K _ := by
        ext j; simp [evL, finSumFinEquiv_symm_apply_castAdd]
      have hspec_ker : ∀ p ∈ universalLinearIdeal I r, specPre p = 0 := fun p hp ↦ by
        change p ∈ RingHom.ker specPre.toRingHom
        refine (Ideal.map_le_iff_le_comap.mpr fun q hq ↦ ?_) hp
        change Ideal.Quotient.mk I (evL (MvPolynomial.rename (Fin.castAdd (r * n)) q)) = 0
        rw [show evL (MvPolynomial.rename (Fin.castAdd (r * n)) q) = q from
          DFunLike.congr_fun hcomp_ren q]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hq
      let spec := Ideal.Quotient.liftₐ (universalLinearIdeal I r) specPre hspec_ker
      have hspec_surj : Function.Surjective spec := fun a ↦ by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
        refine ⟨Ideal.Quotient.mk _ (MvPolynomial.rename (Fin.castAdd (r * n)) p), ?_⟩
        change Ideal.Quotient.mk I (evL (MvPolynomial.rename (Fin.castAdd (r * n)) p)) = _
        rw [show evL (MvPolynomial.rename (Fin.castAdd (r * n)) p) = p from
          DFunLike.congr_fun hcomp_ren p]
      have hMx_prime : ((pointVanishingIdeal (pointMatrixVec x L)).map
          (Ideal.Quotient.mk (universalLinearIdeal I r))).IsPrime := by
        rw [map_pointVanishingIdeal_eq_ker_evalQuot hMx_zero]
        exact (RingHom.ker_isMaximal_of_surjective _ fun c ↦
          ⟨Ideal.Quotient.mk _ (C c), by simp⟩).isPrime
      refine ⟨⟨hMx_prime, hMx_le⟩, fun Q ⟨hQprime, hJQ⟩ hQM ↦ ?_⟩
      have hker_le : RingHom.ker spec.toRingHom ≤ Q := by
        let J_L : Ideal (MvPolynomial (Fin (n + r * n)) K ⧸ universalLinearIdeal I r) :=
          Ideal.span (Set.range fun m : Fin (r * n) ↦
            Ideal.Quotient.mk (universalLinearIdeal I r)
              (X (Fin.natAdd n m) - C (L (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2)))
        have hJL_le_Q : J_L ≤ Q := by
          rw [Ideal.span_le]; rintro _ ⟨m, rfl⟩
          have hm_mem : X (Fin.castAdd r m) -
              C (L (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2) ∈
              pointVanishingIdeal (projTargetVec L y) := by
            rw [mem_pointVanishingIdeal_iff]
            simp [projTargetVec, finSumFinEquiv_symm_apply_castAdd]
          have hmap := hJQ (Ideal.mem_map_of_mem (universalLinearProj I r).toRingHom hm_mem)
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, universalLinearProj,
            MvPolynomial.aeval_X, finSumFinEquiv_symm_apply_castAdd, MvPolynomial.aeval_C] at hmap
          exact hmap
        have hmod_JL : ∀ p : MvPolynomial (Fin (n + r * n)) K,
            Ideal.Quotient.mk (universalLinearIdeal I r)
              (p - MvPolynomial.rename (Fin.castAdd (r * n)) (evL p)) ∈ J_L := fun p ↦ by
          induction p using MvPolynomial.induction_on with
          | C c => simp [evL]
          | add p q hp hq =>
            have : p + q - rename (Fin.castAdd (r * n)) (evL (p + q)) =
                (p - rename (Fin.castAdd (r * n)) (evL p)) +
                  (q - rename (Fin.castAdd (r * n)) (evL q)) := by simp only [map_add]; ring
            rw [this, map_add]; exact J_L.add_mem hp hq
          | mul_X p k hp =>
            have hX : Ideal.Quotient.mk (universalLinearIdeal I r)
                (X k - rename (Fin.castAdd (r * n)) (evL (X k))) ∈ J_L := by
              simp only [evL, MvPolynomial.aeval_X]
              cases hk : finSumFinEquiv.symm k with
              | inl j =>
                have hk' : k = Fin.castAdd (r * n) j := by
                  rw [← Equiv.apply_symm_apply finSumFinEquiv k, hk]
                  exact finSumFinEquiv_apply_left j
                rw [hk']; simp
              | inr m =>
                have hk' : k = Fin.natAdd n m := by
                  rw [← Equiv.apply_symm_apply finSumFinEquiv k, hk]
                  exact finSumFinEquiv_apply_right m
                rw [hk', MvPolynomial.rename_C]; exact Ideal.subset_span ⟨m, rfl⟩
            have hsplit : p * X k - rename (Fin.castAdd (r * n)) (evL (p * X k)) =
                (p - rename (Fin.castAdd (r * n)) (evL p)) * X k +
                  rename (Fin.castAdd (r * n)) (evL p) *
                    (X k - rename (Fin.castAdd (r * n)) (evL (X k))) := by simp only [map_mul]; ring
            rw [hsplit, map_add, map_mul, map_mul]
            exact J_L.add_mem (J_L.mul_mem_right _ hp) (J_L.mul_mem_left _ hX)
        intro a ha; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
        have hren0 : Ideal.Quotient.mk (universalLinearIdeal I r)
            (rename (Fin.castAdd (r * n)) (evL p)) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.mem_map_of_mem _ (Ideal.Quotient.eq_zero_iff_mem.mp ha))
        simpa [map_sub, hren0] using hJL_le_Q (hmod_JL p)
      have hQspec_prime : (Q.map spec.toRingHom).IsPrime := by
        have hcomap : (Q.map spec.toRingHom).comap spec.toRingHom = Q := by
          rw [Ideal.comap_map_of_surjective spec.toRingHom hspec_surj]
          exact sup_eq_left.mpr hker_le
        refine ⟨fun htop ↦ hQprime.ne_top (by rw [← hcomap, htop, Ideal.comap_top]),
          fun {a b} hab ↦ ?_⟩
        obtain ⟨a', rfl⟩ := hspec_surj a; obtain ⟨b', rfl⟩ := hspec_surj b
        have hmem : a' * b' ∈ Q := by
          rw [← hcomap]; exact (Ideal.mem_comap).mpr (by simpa using hab)
        exact (hQprime.mem_or_mem hmem).imp (Ideal.mem_map_of_mem _) (Ideal.mem_map_of_mem _)
      have hJy_le : (pointVanishingIdeal y).map (linearProj I L).toRingHom ≤
          Q.map spec.toRingHom := by
        rw [Ideal.map_le_iff_le_comap]; intro q hq
        have hq_ext : MvPolynomial.rename (Fin.natAdd (r * n)) q ∈
            pointVanishingIdeal (projTargetVec L y) := by
          rw [mem_pointVanishingIdeal_iff] at hq ⊢
          simpa [MvPolynomial.eval_rename, Function.comp_def, projTargetVec,
            finSumFinEquiv_symm_apply_natAdd] using hq
        have hmemQ := hJQ (Ideal.mem_map_of_mem (universalLinearProj I r).toRingHom hq_ext)
        have hcomm : spec (universalLinearProj I r (MvPolynomial.rename (Fin.natAdd (r * n)) q)) =
            linearProj I L q := by
          have hhom : (spec.comp (universalLinearProj I r)).comp
              (MvPolynomial.rename (Fin.natAdd (r * n))) = linearProj I L := by
            apply MvPolynomial.algHom_ext; intro i
            simp only [AlgHom.comp_apply, MvPolynomial.rename_X, universalLinearProj, linearProj,
              MvPolynomial.aeval_X, finSumFinEquiv_symm_apply_natAdd, map_sum, map_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hspec_mk : ∀ p, spec (Ideal.Quotient.mk (universalLinearIdeal I r) p) =
                Ideal.Quotient.mk I (evL p) := fun _ ↦ rfl
            rw [hspec_mk, hspec_mk]
            simp only [evL, MvPolynomial.aeval_X, finSumFinEquiv_symm_apply_natAdd,
              finSumFinEquiv_symm_apply_castAdd, Equiv.symm_apply_apply]
          exact DFunLike.congr_fun hhom q
        rw [Ideal.mem_comap]; change (linearProj I L) q ∈ Q.map spec.toRingHom
        rw [← hcomm]; exact Ideal.mem_map_of_mem spec.toRingHom hmemQ
      have hspec_eval : ∀ a, evalQuot hx_zero (spec a) = evalQuot hMx_zero a := fun a ↦ by
        have hhom : (evalQuot hx_zero).comp spec = evalQuot hMx_zero := by
          apply Ideal.Quotient.algHom_ext; apply MvPolynomial.algHom_ext; intro k
          change evalQuot hx_zero (Ideal.Quotient.mk I (evL (X k))) =
            evalQuot hMx_zero (Ideal.Quotient.mk (universalLinearIdeal I r) (X k))
          simp only [evalQuot_mk, evL, MvPolynomial.aeval_X, eval_X, pointMatrixVec]
          cases finSumFinEquiv.symm k <;> simp
        exact DFunLike.congr_fun hhom a
      have hQspec_le : Q.map spec.toRingHom ≤
          (pointVanishingIdeal x).map (Ideal.Quotient.mk I) := by
        rw [Ideal.map_le_iff_le_comap, map_pointVanishingIdeal_eq_ker_evalQuot hx_zero]; intro a ha
        have haM : a ∈ RingHom.ker (evalQuot hMx_zero).toRingHom := by
          rw [← map_pointVanishingIdeal_eq_ker_evalQuot hMx_zero]; exact hQM ha
        rw [Ideal.mem_comap, RingHom.mem_ker]
        change evalQuot hx_zero (spec a) = 0; rw [hspec_eval a]; exact haM
      have heq_spec := hx_min.2 ⟨hQspec_prime, hJy_le⟩ hQspec_le
      intro a ha
      have ha' : spec a ∈ Q.map spec.toRingHom := heq_spec <| by
        rw [map_pointVanishingIdeal_eq_ker_evalQuot hx_zero, RingHom.mem_ker]
        change evalQuot hx_zero (spec a) = 0; rw [hspec_eval a]
        rwa [map_pointVanishingIdeal_eq_ker_evalQuot hMx_zero] at ha
      obtain ⟨b, hbQ, hba⟩ := (Ideal.mem_map_iff_of_surjective _ hspec_surj).mp ha'
      have hsub_mem : a - b ∈ Q := hker_le (by
        change spec (a - b) = 0; rw [map_sub, hba, sub_self])
      simpa using Q.add_mem hsub_mem hbQ
    calc (isolatedLinearSection I L y).ncard
        = ((fun x ↦ pointMatrixVec x L) '' isolatedLinearSection I L y).ncard :=
          ((pointMatrixVec_injective L).injOn.ncard_image).symm
      _ ≤ (isolatedFiberPoints (universalLinearIdeal I r) (universalLinearProj I r)
            (projTargetVec L y)).ncard :=
          Set.ncard_le_ncard hsub (isolatedFiberPoints_finite _ _ _)
      _ ≤ morphismDegree hdom := hbound

/-- **Heintz Characterization 1(b) (Uniform finite linear-section bound, arbitrary
characteristic)**: Over an algebraically closed field `K`, every finite linear section
`V(I) ∩ {x | L x = y}` has cardinality at most `affineGeometricDegree I r`. -/
theorem linearSection_ncard_le_affineGeometricDegree [IsAlgClosed K] {n r : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (hI : I.IsRadical)
    (hpure : TauCeti.IsPureDimensional r (PrimeSpectrum (MvPolynomial (Fin n) K ⧸ I)))
    (L : Matrix (Fin r) (Fin n) K) (y : Fin r → K)
    (hfin : (MvPolynomial.zeroLocus K I ∩ {x : Fin n → K | L.mulVec x = y}).Finite) :
    (MvPolynomial.zeroLocus K I ∩ {x : Fin n → K | L.mulVec x = y}).ncard ≤
      affineGeometricDegree I r := by
  have hfib_fin : (fiberSet I (linearProj I L) y).Finite := by rwa [fiberSet_linearProj_eq]
  rw [← fiberSet_linearProj_eq, ← isolatedFiberPoints_eq_fiberSet_of_finite I (linearProj I L) y
    hfib_fin]
  exact isolatedLinearSection_ncard_le_affineGeometricDegree I hI hpure L y

/-- **Heintz Characterization 2 (Generic linear-section exact count in characteristic zero)**:
There exists `H ≠ 0` in `K[L, Y]` such that whenever `H(L, y) ≠ 0`, the linear section
`V(I) ∩ {x | L x = y}` is finite of exact cardinality `affineGeometricDegree I r`. -/
theorem exists_ne_zero_linearSection_ncard_eq_affineGeometricDegree [IsAlgClosed K] [CharZero K]
    {n r : ℕ} (I : Ideal (MvPolynomial (Fin n) K)) (hI : I.IsRadical)
    (hpure : TauCeti.IsPureDimensional r (PrimeSpectrum (MvPolynomial (Fin n) K ⧸ I))) :
    ∃ H : MvPolynomial (Fin (r * n + r)) K, H ≠ 0 ∧
      ∀ (L : Matrix (Fin r) (Fin n) K) (y : Fin r → K), eval (projTargetVec L y) H ≠ 0 →
        (MvPolynomial.zeroLocus K I ∩ {x : Fin n → K | L.mulVec x = y}).Finite ∧
        (MvPolynomial.zeroLocus K I ∩ {x : Fin n → K | L.mulVec x = y}).ncard =
          affineGeometricDegree I r := by
  by_cases hI_top : I = ⊤
  · subst hI_top; refine ⟨1, one_ne_zero, fun L y _ ↦ ?_⟩
    have hempty : MvPolynomial.zeroLocus K (⊤ : Ideal (MvPolynomial (Fin n) K)) ∩
        {x : Fin n → K | L.mulVec x = y} = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hx _; have h1 := hx 1 Submodule.mem_top; simp at h1
    rw [hempty, affineGeometricDegree_top]; exact ⟨Set.finite_empty, Set.ncard_empty _⟩
  · obtain ⟨H, hH, hspec⟩ := exists_ne_zero_fiberSet_ncard_eq_morphismDegree
      (universalLinearIdeal I r) (universalLinearIdeal_isRadical I hI r)
      (isPureDimensional_universalLinearIdeal I hpure) (universalLinearProj I r)
      (isComponentwiseDominant_universalLinearProj I hpure)
    refine ⟨H, hH, fun L y hy ↦ ?_⟩
    obtain ⟨hfin, hcard⟩ := hspec (projTargetVec L y) hy
    rw [fiberSet_universalLinearProj_eq] at hfin hcard
    rw [affineGeometricDegree_def I hI_top hI hpure]
    exact ⟨Set.Finite.of_finite_image hfin (pointMatrixVec_injective L).injOn, by
      rwa [(pointMatrixVec_injective L).injOn.ncard_image] at hcard⟩

/-- **Heintz Characterization 3 (`sSup` characterization in characteristic zero)**:
`affineGeometricDegree I r` equals the supremum of cardinalities of all finite linear sections. -/
theorem affineGeometricDegree_eq_sSup [IsAlgClosed K] [CharZero K] {n r : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (hI : I.IsRadical)
    (hpure : TauCeti.IsPureDimensional r (PrimeSpectrum (MvPolynomial (Fin n) K ⧸ I))) :
    affineGeometricDegree I r =
      sSup {d : ℕ | ∃ (L : Matrix (Fin r) (Fin n) K) (y : Fin r → K),
        (MvPolynomial.zeroLocus K I ∩ {x : Fin n → K | L.mulVec x = y}).Finite ∧
        (MvPolynomial.zeroLocus K I ∩ {x : Fin n → K | L.mulVec x = y}).ncard = d} := by
  let S : Set ℕ := {d : ℕ | ∃ (L : Matrix (Fin r) (Fin n) K) (y : Fin r → K),
    (MvPolynomial.zeroLocus K I ∩ {x : Fin n → K | L.mulVec x = y}).Finite ∧
    (MvPolynomial.zeroLocus K I ∩ {x : Fin n → K | L.mulVec x = y}).ncard = d}
  obtain ⟨H, hH, hspec⟩ := exists_ne_zero_linearSection_ncard_eq_affineGeometricDegree I hI hpure
  have hex : ∃ z : Fin (r * n + r) → K, eval z H ≠ 0 := by
    by_contra hall; push Not at hall
    exact hH (MvPolynomial.funext fun z ↦ by rw [hall z, map_zero])
  obtain ⟨z, hz⟩ := hex
  let L₀ : Matrix (Fin r) (Fin n) K :=
    Matrix.of fun i j ↦ z (Fin.castAdd r (finProdFinEquiv (i, j)))
  let y₀ : Fin r → K := fun i ↦ z (Fin.natAdd (r * n) i)
  have hz_eq : projTargetVec L₀ y₀ = z := by
    funext k; simp only [projTargetVec]
    cases hk : finSumFinEquiv.symm k with
    | inl m =>
      have hk' : k = Fin.castAdd r m := by
        rw [← Equiv.apply_symm_apply finSumFinEquiv k, hk]; exact finSumFinEquiv_apply_left m
      rw [hk']; simp only [L₀, Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]
    | inr i =>
      have hk' : k = Fin.natAdd (r * n) i := by
        rw [← Equiv.apply_symm_apply finSumFinEquiv k, hk]; exact finSumFinEquiv_apply_right i
      simp [y₀, hk']
  obtain ⟨hfin₀, hcard₀⟩ := hspec L₀ y₀ (hz_eq.symm ▸ hz)
  have hmem : affineGeometricDegree I r ∈ S := ⟨L₀, y₀, hfin₀, hcard₀⟩
  have hub : ∀ d ∈ S, d ≤ affineGeometricDegree I r := fun d ⟨L, y, hfin, hd⟩ ↦
    hd ▸ linearSection_ncard_le_affineGeometricDegree I hI hpure L y hfin
  exact le_antisymm (le_csSup ⟨affineGeometricDegree I r, hub⟩ hmem) (csSup_le ⟨_, hmem⟩ hub)

/-- **Heintz Characterization 4 (Additivity over irreducible components)**:
`affineGeometricDegree I r` equals the sum of `affineGeometricDegree (P.comap (mk I)) r` over all
minimal primes `P ∈ minimalPrimes (K[X] ⧸ I)`. -/
theorem affineGeometricDegree_eq_sum_minimalPrimes {n r : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (hI : I.IsRadical)
    (hpure : TauCeti.IsPureDimensional r (PrimeSpectrum (MvPolynomial (Fin n) K ⧸ I))) :
    affineGeometricDegree I r =
      ∑ P ∈ (minimalPrimes.finite_of_isNoetherianRing (MvPolynomial (Fin n) K ⧸ I)).toFinset,
        affineGeometricDegree (P.comap (Ideal.Quotient.mk I)) r := by
  classical
  let A := MvPolynomial (Fin n) K ⧸ I; let hfinA := minimalPrimes.finite_of_isNoetherianRing A
  by_cases hI_top : I = ⊤
  · subst hI_top
    have hempty : hfinA.toFinset = ∅ := by
      ext P; simp only [Set.Finite.mem_toFinset, Finset.notMem_empty, iff_false]; intro hP
      have : Subsingleton A := Ideal.Quotient.subsingleton_iff.mpr rfl
      exact hP.1.1.ne_top (Subsingleton.elim P ⊤)
    rw [hempty, Finset.sum_empty, affineGeometricDegree_top]
  · have hIext_rad := universalLinearIdeal_isRadical I hI r
    have hIext_pure := isPureDimensional_universalLinearIdeal I hpure
    have hdom := isComponentwiseDominant_universalLinearProj I hpure
    have : IsReduced (MvPolynomial (Fin (n + r * n)) K ⧸ universalLinearIdeal I r) :=
      (Ideal.isRadical_iff_quotient_reduced _).mp hIext_rad
    rw [affineGeometricDegree_def I hI_top hI hpure,
      morphismDegree_eq_sum_minimalPrimes hIext_pure hdom]
    let e := universalQuotEquiv I r
    let toQ : hfinA.toFinset → (minimalPrimes.finite_of_isNoetherianRing
        (MvPolynomial (Fin (n + r * n)) K ⧸ universalLinearIdeal I r)).toFinset :=
      fun P ↦ ⟨(P.1.map (C : A →+* MvPolynomial (Fin (r * n)) A)).comap e.toRingHom, by
        rw [Set.Finite.mem_toFinset, ← map_mem_minimalPrimes_iff_of_ringEquiv e.toRingEquiv,
          Ideal.map_comap_of_surjective e.toRingEquiv.toRingHom e.surjective]
        exact (minimalPrimes_mvPolynomial _).mpr ⟨P.1, hfinA.mem_toFinset.mp P.2, rfl⟩⟩
    have htoQ_bij : Function.Bijective toQ := by
      constructor
      · intro P₁ P₂ h; apply Subtype.ext
        have hmap := congrArg (fun Q : Ideal _ ↦ Q.map e.toRingHom) (congrArg Subtype.val h)
        change ((P₁.1.map C).comap e.toRingEquiv.toRingHom).map e.toRingEquiv.toRingHom =
          ((P₂.1.map C).comap e.toRingEquiv.toRingHom).map e.toRingEquiv.toRingHom at hmap
        rw [Ideal.map_comap_of_surjective e.toRingEquiv.toRingHom e.surjective,
          Ideal.map_comap_of_surjective e.toRingEquiv.toRingHom e.surjective] at hmap
        ext a; have hiff := SetLike.ext_iff.mp hmap (C a); constructor <;> intro ha
        · simpa [MvPolynomial.coeff_C] using
            (MvPolynomial.mem_map_C_iff.mp (hiff.mp (Ideal.mem_map_of_mem _ ha))) 0
        · simpa [MvPolynomial.coeff_C] using
            (MvPolynomial.mem_map_C_iff.mp (hiff.mpr (Ideal.mem_map_of_mem _ ha))) 0
      · intro Q
        have hQmin := (minimalPrimes.finite_of_isNoetherianRing _).mem_toFinset.mp Q.2
        obtain ⟨P, hPmin, hQ'eq⟩ := (minimalPrimes_mvPolynomial _).mp
          ((map_mem_minimalPrimes_iff_of_ringEquiv e.toRingEquiv Q.1).mpr hQmin)
        refine ⟨⟨P, hfinA.mem_toFinset.mpr hPmin⟩, Subtype.ext ?_⟩
        change (P.map C).comap e.toRingHom = Q.1
        rw [← hQ'eq, Ideal.comap_map_of_bijective e.toRingHom e.bijective]
    rw [← Finset.sum_attach (s := hfinA.toFinset)]
    refine (Fintype.sum_bijective toQ htoQ_bij _ _ fun P ↦ ?_).symm
    have hPm : P.1 ∈ minimalPrimes A := hfinA.mem_toFinset.mp P.2
    have : P.1.IsPrime := hPm.1.1
    let PK := P.1.comap (Ideal.Quotient.mk I)
    have : PK.IsPrime := Ideal.comap_isPrime _ P.1
    have hPK_top : PK ≠ ⊤ := Ideal.IsPrime.ne_top ‹_›
    have hPK_rad : PK.IsRadical := Ideal.IsPrime.isRadical ‹_›
    have hPK_pure := isPureDimensional_comap_minimalPrime I hpure hPm
    rw [affineGeometricDegree_def PK hPK_top hPK_rad hPK_pure]
    have hPKext_rad := universalLinearIdeal_isRadical PK hPK_rad r
    have hPKext_pure := isPureDimensional_universalLinearIdeal PK hPK_pure
    let A_PK := MvPolynomial (Fin (n + r * n)) K ⧸ universalLinearIdeal PK r
    have : IsReduced A_PK := (Ideal.isRadical_iff_quotient_reduced _).mp hPKext_rad
    have : IsDomain A_PK :=
      MulEquiv.isDomain (MvPolynomial (Fin (r * n)) (MvPolynomial (Fin n) K ⧸ PK))
        (universalQuotEquiv PK r).toRingEquiv
    rw [morphismDegree_eq_sum_minimalPrimes hPKext_pure
      (isComponentwiseDominant_universalLinearProj PK hPK_pure)]
    have hbot_m : (⊥ : Ideal A_PK) ∈ minimalPrimes A_PK := by
      rw [IsDomain.minimalPrimes_eq_singleton_bot]; rfl
    let finPK := minimalPrimes.finite_of_isNoetherianRing A_PK
    have huniq : ∀ R : finPK.toFinset, R = ⟨⊥, finPK.mem_toFinset.mpr hbot_m⟩ := fun R ↦
      Subtype.ext <| by
        have hR : R.1 ∈ minimalPrimes A_PK := finPK.mem_toFinset.mp R.2
        have hsing : minimalPrimes A_PK = {⊥} := IsDomain.minimalPrimes_eq_singleton_bot A_PK
        exact Set.mem_singleton_iff.mp (hsing ▸ hR)
    rw [Finset.sum_eq_single (⟨⊥, finPK.mem_toFinset.mpr hbot_m⟩ : finPK.toFinset)
      (fun R _ hne ↦ absurd (huniq R) hne) (fun h ↦ absurd (Finset.mem_univ _) h)]
    let Q := (toQ P).1
    have hQm := (minimalPrimes.finite_of_isNoetherianRing _).mem_toFinset.mp (toQ P).2
    have : Q.IsPrime := hQm.1.1
    have hker1 := hdom.ker_eq_bot hQm
    have hker2 := (isComponentwiseDominant_universalLinearProj PK hPK_pure).ker_eq_bot hbot_m
    symm
    change componentDegree (universalLinearProj I r) Q hker1 =
      componentDegree (universalLinearProj PK r) (⊥ : Ideal A_PK) hker2
    rw [componentDegree_def, componentDegree_def]
    let eQ1 : ((MvPolynomial (Fin (n + r * n)) K ⧸ universalLinearIdeal I r) ⧸ Q) ≃ₐ[K]
        MvPolynomial (Fin (r * n)) (A ⧸ P.1) :=
      (Ideal.quotientEquivAlg Q (Q.map e.toRingHom) e rfl).trans <|
        (Ideal.quotientEquivAlgOfEq K (Ideal.map_comap_of_surjective _ e.surjective _)).trans
          ((MvPolynomial.quotientEquivQuotientMvPolynomial (σ := Fin (r * n))
            P.1).symm.restrictScalars K)
    let eQ2 : (A_PK ⧸ (⊥ : Ideal A_PK)) ≃ₐ[K] MvPolynomial (Fin (r * n)) (A ⧸ P.1) :=
      (AlgEquiv.quotientBot K A_PK).trans <| (universalQuotEquiv PK r).trans
        (MvPolynomial.mapAlgEquiv (Fin (r * n)) (doubleQuotComapEquiv I P.1).symm)
    have heQ1_mk : ∀ a, eQ1 (Ideal.Quotient.mk Q a) = (e a).map (Ideal.Quotient.mk P.1) :=
      fun a ↦ quotientEquivQuotientMvPolynomial_symm_mk P.1 (e a)
    have heQ2_mk : ∀ a, eQ2 (Ideal.Quotient.mk (⊥ : Ideal A_PK) a) =
        (universalQuotEquiv PK r a).map (doubleQuotComapEquiv I P.1).symm.toRingHom := fun _ ↦ rfl
    have hdq_symm : ∀ p : MvPolynomial (Fin n) K,
        (doubleQuotComapEquiv I P.1).symm (Ideal.Quotient.mk PK p) =
          Ideal.Quotient.mk P.1 (Ideal.Quotient.mk I p) := fun p ↦ by
      apply (doubleQuotComapEquiv I P.1).injective
      rw [AlgEquiv.apply_symm_apply, doubleQuotComapEquiv_mk]
    let eComp := eQ1.trans eQ2.symm
    have heComp_comm : ∀ p : MvPolynomial (Fin (r * n + r)) K,
        eComp (Ideal.Quotient.mk Q (universalLinearProj I r p)) =
          Ideal.Quotient.mk (⊥ : Ideal A_PK) (universalLinearProj PK r p) := fun p ↦ by
      apply eQ2.injective
      have hhom : eQ1.toAlgHom.comp ((Ideal.Quotient.mkₐ K Q).comp (universalLinearProj I r)) =
          eQ2.toAlgHom.comp ((Ideal.Quotient.mkₐ K (⊥ : Ideal A_PK)).comp
            (universalLinearProj PK r)) := by
        apply MvPolynomial.algHom_ext; intro k
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Ideal.Quotient.mkₐ_eq_mk,
          universalLinearProj, MvPolynomial.aeval_X]
        cases finSumFinEquiv.symm k with
        | inl m =>
          rw [heQ1_mk, heQ2_mk, universalQuotEquiv_mk_natAdd, universalQuotEquiv_mk_natAdd,
            MvPolynomial.map_X, MvPolynomial.map_X]
        | inr i =>
          dsimp only; rw [heQ1_mk, heQ2_mk, map_sum, map_sum, map_sum, map_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, universalQuotEquiv_mk_natAdd,
            universalQuotEquiv_mk_natAdd, universalQuotEquiv_mk_castAdd,
            universalQuotEquiv_mk_castAdd, MvPolynomial.map_X, MvPolynomial.map_X,
            MvPolynomial.map_C, MvPolynomial.map_C]
          have hxj : (doubleQuotComapEquiv I P.1).symm.toRingHom (Ideal.Quotient.mk PK (X j)) =
              Ideal.Quotient.mk P.1 (Ideal.Quotient.mk I (X j)) := hdq_symm (X j)
          rw [hxj]
      simpa [eComp] using DFunLike.congr_fun hhom p
    let F := FractionRing (MvPolynomial (Fin (r * n + r)) K)
    let L₁ := FractionRing ((MvPolynomial (Fin (n + r * n)) K ⧸ universalLinearIdeal I r) ⧸ Q)
    let L₂ := FractionRing (A_PK ⧸ (⊥ : Ideal A_PK))
    let : Algebra F L₁ :=
      (fractionRingToComponent (universalLinearProj I r) Q hker1).toRingHom.toAlgebra
    let : Algebra F L₂ :=
      (fractionRingToComponent (universalLinearProj PK r) (⊥ : Ideal A_PK)
        hker2).toRingHom.toAlgebra
    let eFrac : L₁ ≃+* L₂ := IsFractionRing.ringEquivOfRingEquiv eComp.toRingEquiv
    have heFrac_F : ∀ z : F, eFrac (algebraMap F L₁ z) = algebraMap F L₂ z := fun z ↦ by
      obtain ⟨a, b, _, rfl⟩ :=
        IsFractionRing.div_surjective (A := MvPolynomial (Fin (r * n + r)) K) z
      simp only [map_div₀]; congr 1 <;>
      · change eFrac (fractionRingToComponent (universalLinearProj I r) Q hker1
            (algebraMap _ F _)) =
          fractionRingToComponent (universalLinearProj PK r) (⊥ : Ideal A_PK) hker2
            (algebraMap _ F _)
        rw [fractionRingToComponent_algebraMap, fractionRingToComponent_algebraMap]
        change IsFractionRing.ringEquivOfRingEquiv eComp.toRingEquiv
          (algebraMap _ L₁ _) = algebraMap _ L₂ _
        rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
        exact congrArg (algebraMap (A_PK ⧸ (⊥ : Ideal A_PK)) L₂) (heComp_comm _)
    let eLin : L₁ ≃ₗ[F] L₂ :=
      { toFun := eFrac, invFun := eFrac.symm, left_inv := eFrac.left_inv,
        right_inv := eFrac.right_inv, map_add' := eFrac.map_add,
        map_smul' := fun c z ↦ by
          simp only [Algebra.smul_def, RingHom.id_apply, map_mul, heFrac_F] }
    exact eLin.finrank_eq

/-- **Heintz Characterization 5(a) (Comparison with fixed linear projections, char 0)**:
For every `L` whose `linearProj I L` is componentwise dominant,
`morphismDegree hL ≤ affineGeometricDegree I r`. -/
theorem morphismDegree_linearProj_le_affineGeometricDegree [IsAlgClosed K] [CharZero K] {n r : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (hI : I.IsRadical)
    (hpure : TauCeti.IsPureDimensional r (PrimeSpectrum (MvPolynomial (Fin n) K ⧸ I)))
    (L : Matrix (Fin r) (Fin n) K) (hL : IsComponentwiseDominant (linearProj I L)) :
    have : IsReduced (MvPolynomial (Fin n) K ⧸ I) := (Ideal.isRadical_iff_quotient_reduced I).mp hI
    morphismDegree hL ≤ affineGeometricDegree I r := by
  have : IsReduced (MvPolynomial (Fin n) K ⧸ I) := (Ideal.isRadical_iff_quotient_reduced I).mp hI
  dsimp only
  obtain ⟨h, hh, hspec⟩ := exists_ne_zero_fiberSet_ncard_eq_morphismDegree I hI hpure
    (linearProj I L) hL
  have hex : ∃ y : Fin r → K, eval y h ≠ 0 := by
    by_contra hall; push Not at hall
    exact hh (MvPolynomial.funext fun y ↦ by rw [hall y, map_zero])
  obtain ⟨y, hy⟩ := hex; obtain ⟨hfin, hcard⟩ := hspec y hy
  rw [← hcard, fiberSet_linearProj_eq] at *
  exact linearSection_ncard_le_affineGeometricDegree I hI hpure L y hfin

/-- **Heintz Characterization 5(b) (Generic fixed linear projection attains `affineGeometricDegree`,
char 0)**: There exists `g ≠ 0` in `K[L]` such that whenever `g(L) ≠ 0`, `linearProj I L` is
componentwise dominant with `morphismDegree = affineGeometricDegree I r`. -/
theorem exists_ne_zero_morphismDegree_linearProj_eq_affineGeometricDegree [IsAlgClosed K]
    [CharZero K] {n r : ℕ} (I : Ideal (MvPolynomial (Fin n) K)) (hI : I.IsRadical)
    (hpure : TauCeti.IsPureDimensional r (PrimeSpectrum (MvPolynomial (Fin n) K ⧸ I))) :
    have : IsReduced (MvPolynomial (Fin n) K ⧸ I) := (Ideal.isRadical_iff_quotient_reduced I).mp hI
    ∃ g : MvPolynomial (Fin (r * n)) K, g ≠ 0 ∧
      ∀ L : Matrix (Fin r) (Fin n) K,
        eval (fun m ↦ L (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2) g ≠ 0 →
          ∃ hL : IsComponentwiseDominant (linearProj I L),
            morphismDegree hL = affineGeometricDegree I r := by
  classical
  have : IsReduced (MvPolynomial (Fin n) K ⧸ I) := (Ideal.isRadical_iff_quotient_reduced I).mp hI
  dsimp only
  let A := MvPolynomial (Fin n) K ⧸ I; let hfinA := minimalPrimes.finite_of_isNoetherianRing A
  have hcomp : ∀ P : hfinA.toFinset, ∃ H : MvPolynomial (Fin (r * n + r)) K, H ≠ 0 ∧
      ∀ (L : Matrix (Fin r) (Fin n) K) (y : Fin r → K), eval (projTargetVec L y) H ≠ 0 →
        (MvPolynomial.zeroLocus K (P.1.comap (Ideal.Quotient.mk I)) ∩
          {x : Fin n → K | L.mulVec x = y}).Nonempty := fun P ↦ by
    have hPm : P.1 ∈ minimalPrimes A := hfinA.mem_toFinset.mp P.2
    have : P.1.IsPrime := hPm.1.1
    let PK := P.1.comap (Ideal.Quotient.mk I)
    have : PK.IsPrime := Ideal.comap_isPrime _ P.1
    have hPK_top : PK ≠ ⊤ := Ideal.IsPrime.ne_top ‹_›
    have hPK_rad : PK.IsRadical := Ideal.IsPrime.isRadical ‹_›
    have hPK_pure := isPureDimensional_comap_minimalPrime I hpure hPm
    obtain ⟨HP, hHP, hspec⟩ :=
      exists_ne_zero_linearSection_ncard_eq_affineGeometricDegree PK hPK_rad hPK_pure
    have hdeg_pos : 0 < affineGeometricDegree PK r := by
      rw [affineGeometricDegree_def PK hPK_top hPK_rad hPK_pure]
      have hdom := isComponentwiseDominant_universalLinearProj PK hPK_pure
      let A_PK := MvPolynomial (Fin (n + r * n)) K ⧸ universalLinearIdeal PK r
      have : IsReduced A_PK :=
        (Ideal.isRadical_iff_quotient_reduced _).mp (universalLinearIdeal_isRadical PK hPK_rad r)
      have : IsDomain A_PK :=
        MulEquiv.isDomain (MvPolynomial (Fin (r * n)) (MvPolynomial (Fin n) K ⧸ PK))
          (universalQuotEquiv PK r).toRingEquiv
      rw [morphismDegree_eq_sum_minimalPrimes (isPureDimensional_universalLinearIdeal PK hPK_pure)
        hdom]
      have hbot_m : (⊥ : Ideal A_PK) ∈ minimalPrimes A_PK := by
        rw [IsDomain.minimalPrimes_eq_singleton_bot]; rfl
      refine (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ (⟨⊥, (minimalPrimes.finite_of_isNoetherianRing A_PK).mem_toFinset.mpr
          hbot_m⟩ : (minimalPrimes.finite_of_isNoetherianRing A_PK).toFinset))).trans_lt' ?_
      have hker := hdom.ker_eq_bot hbot_m
      change 0 < componentDegree (universalLinearProj PK r) (⊥ : Ideal A_PK) hker
      rw [componentDegree_def]
      let : Algebra (FractionRing (MvPolynomial (Fin (r * n + r)) K))
          (FractionRing (A_PK ⧸ (⊥ : Ideal A_PK))) :=
        (fractionRingToComponent (universalLinearProj PK r) (⊥ : Ideal A_PK)
          hker).toRingHom.toAlgebra
      have : Module.Finite (FractionRing (MvPolynomial (Fin (r * n + r)) K))
          (FractionRing (A_PK ⧸ (⊥ : Ideal A_PK))) :=
        finiteDimensional_fractionRing_component (universalLinearProj PK r) (⊥ : Ideal A_PK) hker
          (TauCeti.isPureDimensional_primeSpectrum_iff.mp
            (isPureDimensional_universalLinearIdeal PK hPK_pure) ⊥ hbot_m)
      exact Module.finrank_pos
    exact ⟨HP, hHP, fun L y hy ↦
      Set.nonempty_of_ncard_ne_zero ((hspec L y hy).2.symm ▸ hdeg_pos.ne')⟩
  choose HP hHP hPspec using hcomp
  obtain ⟨H0, hH0, h0spec⟩ :=
    exists_ne_zero_linearSection_ncard_eq_affineGeometricDegree I hI hpure
  let Hall : MvPolynomial (Fin (r * n + r)) K := H0 * ∏ P : hfinA.toFinset, HP P
  have hHall : Hall ≠ 0 := mul_ne_zero hH0 (Finset.prod_ne_zero_iff.mpr fun P _ ↦ hHP P)
  let eLY : MvPolynomial (Fin (r * n + r)) K ≃ₐ[K]
      MvPolynomial (Fin r) (MvPolynomial (Fin (r * n)) K) :=
    (MvPolynomial.renameEquiv K (finSumFinEquiv.symm.trans (Equiv.sumComm _ _))).trans
      (MvPolynomial.sumAlgEquiv K (Fin r) (Fin (r * n)))
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr
    (fun h0 ↦ hHall (eLY.injective (h0.trans (map_zero eLY).symm)))
  refine ⟨(eLY Hall).coeff m₀, MvPolynomial.mem_support_iff.mp hm₀, fun L hLg ↦ ?_⟩
  let Lvec : Fin (r * n) → K := fun m ↦ L (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2
  let HL : MvPolynomial (Fin r) K := (eLY Hall).map (MvPolynomial.eval Lvec)
  have hHL_ne : HL ≠ 0 := fun h0 ↦ hLg <| by
    have hcoeff : HL.coeff m₀ = 0 := by rw [h0]; simp
    simpa only [HL, MvPolynomial.coeff_map] using hcoeff
  have hHL_eval : ∀ y : Fin r → K, eval y HL = eval (projTargetVec L y) Hall := fun y ↦ by
    have hhom : ((MvPolynomial.aeval y).comp
        (MvPolynomial.mapAlgHom (MvPolynomial.aeval Lvec))).comp eLY.toAlgHom =
        MvPolynomial.aeval (projTargetVec L y) := by
      ext k; simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, eLY]
      cases hk : finSumFinEquiv.symm k <;> simp [Lvec, projTargetVec, hk]
    simpa [HL, MvPolynomial.aeval_eq_eval] using DFunLike.congr_fun hhom Hall
  have hL_dom : IsComponentwiseDominant (linearProj I L) := by
    rw [isComponentwiseDominant_iff]; intro P hP
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]; intro q hq
    have hprod0 : q * HL = 0 := by
      apply MvPolynomial.funext; intro y; rw [map_zero, map_mul]
      by_cases hy : eval y HL = 0
      · rw [hy, mul_zero]
      · have hyP : eval (projTargetVec L y) (HP ⟨P, hfinA.mem_toFinset.mpr hP⟩) ≠ 0 :=
          fun h0 ↦ hy <| by
            rw [hHL_eval y]; simp only [Hall, map_mul, map_prod]
            rw [Finset.prod_eq_zero (Finset.mem_univ (⟨P, hfinA.mem_toFinset.mpr hP⟩ :
              hfinA.toFinset)) h0, mul_zero]
        obtain ⟨x, hxPK, hxL⟩ := hPspec ⟨P, hfinA.mem_toFinset.mpr hP⟩ L y hyP
        have hIP : I ≤ P.comap (Ideal.Quotient.mk I) := fun p hp ↦ by
          change Ideal.Quotient.mk I p ∈ P
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp]; exact P.zero_mem
        have hxfib : x ∈ fiberSet I (linearProj I L) y := by
          rw [fiberSet_linearProj_eq]; exact ⟨MvPolynomial.zeroLocus_anti_mono hIP hxPK, hxL⟩
        have hq0 : eval y q = 0 := by
          rw [← (mem_fiberSet_iff_evalQuot.mp hxfib).2 q]
          obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (linearProj I L q)
          rw [← hp, evalQuot_mk]
          have hpP : p ∈ P.comap (Ideal.Quotient.mk I) := by
            change Ideal.Quotient.mk I p ∈ P
            rw [hp, ← Ideal.Quotient.eq_zero_iff_mem]; exact hq
          simpa [MvPolynomial.aeval_eq_eval] using hxPK p hpP
        rw [hq0, zero_mul]
    exact (mul_eq_zero.mp hprod0).resolve_right hHL_ne
  refine ⟨hL_dom, ?_⟩
  obtain ⟨hL_poly, hhL_poly, hL_spec⟩ := exists_ne_zero_fiberSet_ncard_eq_morphismDegree
    I hI hpure (linearProj I L) hL_dom
  have hex : ∃ y : Fin r → K, eval y (hL_poly * HL) ≠ 0 := by
    by_contra hall; push Not at hall
    exact (mul_ne_zero hhL_poly hHL_ne) (MvPolynomial.funext fun y ↦ by rw [hall y, map_zero])
  obtain ⟨y, hy⟩ := hex; rw [map_mul] at hy
  have hc1 := (hL_spec y (left_ne_zero_of_mul hy)).2
  have hc2 := (h0spec L y fun h0 ↦ (right_ne_zero_of_mul hy) (by
    rw [hHL_eval y]; simp [Hall, h0])).2
  rw [fiberSet_linearProj_eq] at hc1; exact hc1.symm.trans hc2

/-- Linear change of coordinates `MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K` induced by
`M ∈ GL_n(K)` via `X j ↦ ∑ k, M j k • X k`. -/
noncomputable def linearCoordEquiv {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) K) :
    MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K :=
  AlgEquiv.ofAlgHom (matrixSub M.1) (matrixSub M⁻¹.1)
    (by rw [matrixSub_comp, show M⁻¹.1 * M.1 = 1 from by simp, matrixSub_one])
    (by rw [matrixSub_comp, show M.1 * M⁻¹.1 = 1 from by simp, matrixSub_one])

/-- **Heintz Characterization 6 (`GL_n(K)`-invariance in characteristic zero)**:
Applying `M ∈ GL_n(K)` preserves `affineGeometricDegree`. -/
theorem affineGeometricDegree_linearChange [IsAlgClosed K] [CharZero K] {n r : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (hI : I.IsRadical)
    (hpure : TauCeti.IsPureDimensional r (PrimeSpectrum (MvPolynomial (Fin n) K ⧸ I)))
    (M : Matrix.GeneralLinearGroup (Fin n) K) :
    affineGeometricDegree (I.map (linearCoordEquiv M).toRingHom) r =
      affineGeometricDegree I r := by
  let J := I.map (linearCoordEquiv M).toRingHom
  let eq := Ideal.quotientEquivAlg I J (linearCoordEquiv M) rfl
  have hJ_rad : J.IsRadical := by
    rw [Ideal.isRadical_iff_quotient_reduced] at hI ⊢
    exact isReduced_of_injective eq.symm.toRingHom eq.symm.injective
  have hJ_pure : TauCeti.IsPureDimensional r (PrimeSpectrum (MvPolynomial (Fin n) K ⧸ J)) := by
    rw [TauCeti.isPureDimensional_primeSpectrum_iff]; intro Q hQ
    have hQ'_min := (map_mem_minimalPrimes_iff_of_ringEquiv eq.symm.toRingEquiv Q).mpr hQ
    rw [ringKrullDim_eq_of_ringEquiv
      (Ideal.quotientEquiv Q (Q.map eq.symm.toRingHom) eq.symm.toRingEquiv rfl),
      TauCeti.isPureDimensional_primeSpectrum_iff.mp hpure _ hQ'_min]
  rw [affineGeometricDegree_eq_sSup J hJ_rad hJ_pure, affineGeometricDegree_eq_sSup I hI hpure]
  congr 1; ext d
  have hzero : ∀ x : Fin n → K,
      x ∈ MvPolynomial.zeroLocus K J ↔ M.1.mulVec x ∈ MvPolynomial.zeroLocus K I := fun x ↦ by
    have hev : ∀ p, eval x (linearCoordEquiv M p) = eval (M.1.mulVec x) p := fun p ↦ by
      have hhom : (MvPolynomial.aeval x).comp (linearCoordEquiv M).toAlgHom =
          MvPolynomial.aeval (M.1.mulVec x) := by
        ext j; simp [linearCoordEquiv, matrixSub, Matrix.mulVec, dotProduct]
      simpa [MvPolynomial.aeval_eq_eval] using DFunLike.congr_fun hhom p
    refine ⟨fun hx p hp ↦ by
      simpa [MvPolynomial.aeval_eq_eval, hev p] using
        hx (linearCoordEquiv M p) (Ideal.mem_map_of_mem _ hp), fun hx q hq ↦ ?_⟩
    obtain ⟨p, hp, rfl⟩ :=
      (Ideal.mem_map_iff_of_surjective _ (linearCoordEquiv M).surjective).mp hq
    simpa [MvPolynomial.aeval_eq_eval, hev p] using hx p hp
  have hmul1 : M⁻¹.1 * M.1 = 1 := by simp
  have hmul2 : M.1 * M⁻¹.1 = 1 := by simp
  have hbij : Function.Bijective (fun x : Fin n → K ↦ M.1.mulVec x) :=
    ⟨fun x₁ x₂ h ↦ by simpa [Matrix.mulVec_mulVec, hmul1] using congrArg M⁻¹.1.mulVec h,
     fun z ↦ ⟨M⁻¹.1.mulVec z, by simp [Matrix.mulVec_mulVec]⟩⟩
  have himg_eq : ∀ (L : Matrix (Fin r) (Fin n) K) (y : Fin r → K),
      (fun x ↦ M.1.mulVec x) '' (MvPolynomial.zeroLocus K J ∩ {x | L.mulVec x = y}) =
        MvPolynomial.zeroLocus K I ∩ {z | (L * M⁻¹.1).mulVec z = y} := fun L y ↦ by
    ext z; refine ⟨?_, ?_⟩
    · rintro ⟨x, ⟨hxJ, hxL⟩, rfl⟩
      exact ⟨(hzero x).mp hxJ, by simpa [Matrix.mulVec_mulVec, Matrix.mul_assoc, hmul1] using hxL⟩
    · rintro ⟨hzI, hzL⟩
      exact ⟨M⁻¹.1.mulVec z, ⟨(hzero _).mpr (by simpa [Matrix.mulVec_mulVec, hmul2] using hzI),
        by simpa [Matrix.mulVec_mulVec] using hzL⟩, by simp [Matrix.mulVec_mulVec]⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨L, y, hfin, rfl⟩
    refine ⟨L * M⁻¹.1, y, himg_eq L y ▸ hfin.image _, ?_⟩
    rw [← himg_eq L y, hbij.1.injOn.ncard_image]
  · rintro ⟨L, y, hfin, rfl⟩
    have himg' : (fun x ↦ M.1.mulVec x) ''
        (MvPolynomial.zeroLocus K J ∩ {x | (L * M.1).mulVec x = y}) =
        MvPolynomial.zeroLocus K I ∩ {z | L.mulVec z = y} := by
      simpa [Matrix.mul_assoc, hmul2] using himg_eq (L * M.1) y
    exact ⟨L * M.1, y, Set.Finite.of_finite_image (himg' ▸ hfin) hbij.1.injOn, by
      rw [← himg', hbij.1.injOn.ncard_image]⟩

end HeintzDegree

/-! ### Parabola Affine Geometric Degree Witness -/

/-- For the parabola `V(X₁ - X₀²) ⊆ 𝔸²` over an algebraically closed field of characteristic zero,
`affineGeometricDegree (parabolaIdeal K) 1 = 2`. -/
theorem parabolaIdeal_affineGeometricDegree (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] :
    affineGeometricDegree (parabolaIdeal K) 1 = 2 := by
  classical
  have : (parabolaIdeal K).IsPrime := parabolaIdeal_isPrime K
  have hrad : (parabolaIdeal K).IsRadical := Ideal.IsPrime.isRadical ‹_›
  have hpure := parabolaIdeal_isPureDimensional K
  have hle : 2 ≤ affineGeometricDegree (parabolaIdeal K) 1 := by
    let L0 : Matrix (Fin 1) (Fin 2) K := Matrix.of ![![0, 1]]
    have hL0_eq : linearProj (parabolaIdeal K) L0 = parabolaProj K := by
      ext i; fin_cases i; simp [linearProj_X, parabolaProj_X, L0, Fin.sum_univ_two]
    have hcard : (MvPolynomial.zeroLocus K (parabolaIdeal K) ∩
        {x : Fin 2 → K | L0.mulVec x = ![1]}).ncard = 2 := by
      rw [← fiberSet_linearProj_eq, hL0_eq]
      exact (parabolaIdeal_fiberSet_ncard K ![1]).1 one_ne_zero
    have hfin : (MvPolynomial.zeroLocus K (parabolaIdeal K) ∩
        {x : Fin 2 → K | L0.mulVec x = ![1]}).Finite :=
      Set.finite_of_ncard_ne_zero (hcard.symm ▸ by decide)
    exact hcard.symm.trans_le
      (linearSection_ncard_le_affineGeometricDegree (parabolaIdeal K) hrad hpure L0 ![1] hfin)
  have hge : affineGeometricDegree (parabolaIdeal K) 1 ≤ 2 := by
    rw [affineGeometricDegree_eq_sSup (parabolaIdeal K) hrad hpure]
    refine csSup_le ?_ ?_
    · have heq : MvPolynomial.zeroLocus K (parabolaIdeal K) ∩
          {x : Fin 2 → K | (Matrix.of ![![0, 1]]).mulVec x = fun _ ↦ 0} = {0} := by
        ext x; rw [Set.mem_inter_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨hxI, hxL⟩ ↦ ?_, fun hx ↦ ?_⟩
        · have hpar : x 1 = x 0 ^ 2 := (mem_zeroLocus_parabolaIdeal_iff x).mp hxI
          have h1 : x 1 = 0 := by
            simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hxL 0
          have h0 : x 0 = 0 := sq_eq_zero_iff.mp (hpar.symm.trans h1)
          funext i; fin_cases i <;> assumption
        · subst hx; exact ⟨(mem_zeroLocus_parabolaIdeal_iff 0).mpr (by simp),
            funext fun i ↦ by fin_cases i; simp [Matrix.mulVec, dotProduct]⟩
      exact ⟨1, Matrix.of ![![0, 1]], fun _ ↦ 0, heq ▸ Set.finite_singleton 0,
        by rw [heq, Set.ncard_singleton]⟩
    · rintro d ⟨L, y, hfin, rfl⟩
      let a := L 0 0; let b := L 0 1; let c := y 0
      let q : Polynomial K :=
        Polynomial.C b * Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X - Polynomial.C c
      have hq_ne : q ≠ 0 := fun hq0 ↦ by
        have hb0 : b = 0 := by simpa [q] using congrArg (fun p : Polynomial K ↦ p.coeff 2) hq0
        have ha0 : a = 0 := by simpa [q] using congrArg (fun p : Polynomial K ↦ p.coeff 1) hq0
        have hc0 : c = 0 := by simpa [q] using congrArg (fun p : Polynomial K ↦ p.coeff 0) hq0
        refine (Set.Infinite.mono (s := (fun t : K ↦ ![t, t ^ 2]) '' Set.univ) ?_
          (Set.infinite_univ.image fun t₁ _ t₂ _ h ↦ by simpa using congrFun h 0)) hfin
        rintro _ ⟨t, -, rfl⟩
        exact ⟨(mem_zeroLocus_parabolaIdeal_iff _).mpr rfl, funext fun i ↦ by
          fin_cases i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, a, b, c, ha0, hb0, hc0]⟩
      have hsub : (fun x : Fin 2 → K ↦ x 0) ''
          (MvPolynomial.zeroLocus K (parabolaIdeal K) ∩ {x : Fin 2 → K | L.mulVec x = y}) ⊆
          (q.roots.toFinset : Set K) := by
        rintro _ ⟨x, ⟨hxI, hxL⟩, rfl⟩
        have hpar : x 1 = x 0 ^ 2 := (mem_zeroLocus_parabolaIdeal_iff x).mp hxI
        have hlin : a * x 0 + b * x 1 = c := by
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, a, b, c] using congrFun hxL 0
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq_ne,
          Polynomial.IsRoot.def]
        simp only [q, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        rw [← hpar]; linear_combination hlin
      have hinj : Set.InjOn (fun x : Fin 2 → K ↦ x 0)
          (MvPolynomial.zeroLocus K (parabolaIdeal K) ∩ {x : Fin 2 → K | L.mulVec x = y}) := by
        intro x₁ hx₁ x₂ hx₂ h0; dsimp only at h0
        have hp1 := (mem_zeroLocus_parabolaIdeal_iff x₁).mp hx₁.1
        have hp2 := (mem_zeroLocus_parabolaIdeal_iff x₂).mp hx₂.1
        funext i; fin_cases i
        · exact h0
        · change x₁ 1 = x₂ 1; rw [hp1, hp2, h0]
      have hdeg_le : q.natDegree ≤ 2 := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
        have hdeg_lin : (Polynomial.C a * Polynomial.X).natDegree ≤ 1 := by
          simpa [pow_one] using Polynomial.natDegree_C_mul_X_pow_le a 1
        exact (Polynomial.natDegree_add_le _ _).trans (max_le
          (Polynomial.natDegree_C_mul_X_pow_le _ _) (hdeg_lin.trans (by omega)))
      calc (MvPolynomial.zeroLocus K (parabolaIdeal K) ∩ {x | L.mulVec x = y}).ncard
          = ((fun x : Fin 2 → K ↦ x 0) ''
              (MvPolynomial.zeroLocus K (parabolaIdeal K) ∩ {x | L.mulVec x = y})).ncard :=
            (hinj.ncard_image).symm
        _ ≤ (q.roots.toFinset : Set K).ncard :=
          Set.ncard_le_ncard hsub q.roots.toFinset.finite_toSet
        _ = q.roots.toFinset.card := Set.ncard_coe_finset _
        _ ≤ q.roots.card := Multiset.toFinset_card_le _
        _ ≤ q.natDegree := Polynomial.card_roots' q
        _ ≤ 2 := hdeg_le
  exact le_antisymm hge hle

end PaperLib.AlgebraicGeometry.AffineSpace
