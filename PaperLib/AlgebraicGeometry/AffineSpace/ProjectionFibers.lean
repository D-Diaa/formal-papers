/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.AffineSpace.CumulativeDegree
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import TauCeti.LinearAlgebra.Basis.SumExtend
import TauCeti.RingTheory.FiniteType.FaithfullyFlatPoints
import TauCeti.RingTheory.Ideal.MinimalPrime.Basic
import TauCeti.RingTheory.Ideal.MinimalPrime.Finite
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.Spectrum.Prime.Topology
import TauCeti.Topology.Constructible.Basic

/-!
# Translation Invariance, Linear Noether Normalization, and Dominant Linear Pullbacks

This module develops three geometric tools for affine varieties `X ⊆ K^n`, all proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. Translation invariance of `affineGeometricDegree`, `affineCumulativeDegree`,
   `affineSetDegree`, and `affineSetDim` under affine translations `transCoordEquiv`.
2. Linear Noether normalization over an infinite field (`exists_gl_linearProj_isIntegral`): every
   prime ideal `P ⊆ K[X₁, ..., X_n]` admits a `GL_n(K)` change of coordinates making projection
   onto the first `primeComponentDim P` coordinates injective and integral.
3. Monotonicity of prime component dimension and affine geometric degree under pullbacks along
   arbitrary linear maps (`primeComponentDim_comap_linear_le`,
   `affineGeometricDegree_comap_linear_le`).

## Main definitions

* `PaperLib.AlgebraicGeometry.AffineSpace.transCoordEquiv`: translation `K`-algebra automorphism
  `X j ↦ X j + C (z₀ j)` of `K[X₁, ..., X_n]`.

## Main results

* `PaperLib.AlgebraicGeometry.AffineSpace.affineGeometricDegree_map_transCoordEquiv`,
  `affineCumulativeDegree_map_transCoordEquiv`, `affineSetDegree_vadd`, and
  `affineSetDim_vadd`: translation invariance of geometric degree, cumulative degree, and
  dimension.
* `PaperLib.AlgebraicGeometry.AffineSpace.exists_gl_linearProj_isIntegral`: Linear Noether
  Normalization over an infinite field.
* `PaperLib.AlgebraicGeometry.AffineSpace.primeComponentDim_comap_linear_le`: monotonicity of
  prime component dimension under linear pullbacks.
* `PaperLib.AlgebraicGeometry.AffineSpace.affineGeometricDegree_comap_linear_le`: monotonicity of
  affine geometric degree under linear pullbacks.

## References

* J. Heintz, *Definability and fast quantifier elimination in algebraically closed fields*
  (1983), Theoretical Computer Science 24(3), 239--277.
* D. Eisenbud, *Commutative Algebra* (1995), Graduate Texts in Mathematics 150, Springer,
  ISBN 978-0-387-94268-1, doi:10.1007/978-1-4612-5350-1.
* H. Matsumura, *Commutative Ring Theory* (1987), Cambridge Studies in Advanced Mathematics 8,
  Cambridge University Press, doi:10.1017/cbo9781139171762.
-/

public section

open MvPolynomial Ideal
open scoped nonZeroDivisors Pointwise

namespace PaperLib.AlgebraicGeometry.AffineSpace

section TranslationInvariance

variable {K : Type*} [Field K]

private theorem totalDegree_sum_le {ι σ : Type*} (s : Finset ι) (f : ι → MvPolynomial σ K)
    {B : ℕ} (hB : ∀ i ∈ s, (f i).totalDegree ≤ B) : (∑ i ∈ s, f i).totalDegree ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hB a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hB i (Finset.mem_insert_of_mem hi)))

private theorem totalDegree_aeval_le_of_forall_le_one {σ τ : Type*}
    (g : σ → MvPolynomial τ K) (hg : ∀ i, (g i).totalDegree ≤ 1) (f : MvPolynomial σ K) :
    (MvPolynomial.aeval g f).totalDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum]
  rw [map_sum]; refine totalDegree_sum_le f.support _ fun m hm ↦ ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add, Finsupp.prod]
  have hprod : ∀ s : Finset σ, (∏ i ∈ s, g i ^ m i).totalDegree ≤ ∑ i ∈ s, m i := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hpow : (g a ^ m a).totalDegree ≤ m a :=
        (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m a) (hg a))
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hpow ih)
  exact (hprod m.support).trans (MvPolynomial.le_totalDegree hm)

private noncomputable def transAlgHom {n : ℕ} (z₀ : Fin n → K) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval fun j : Fin n ↦ X j + C (z₀ j)

private theorem transAlgHom_comp {n : ℕ} (z₁ z₂ : Fin n → K) :
    (transAlgHom z₂).comp (transAlgHom z₁) = transAlgHom (z₁ + z₂) := by
  apply MvPolynomial.algHom_ext; intro j
  simp only [AlgHom.comp_apply, transAlgHom, MvPolynomial.aeval_X, map_add,
    MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Pi.add_apply]
  ring

private theorem transAlgHom_zero {n : ℕ} :
    (transAlgHom (0 : Fin n → K)) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext; intro j; simp [transAlgHom]

/-- Translation `K`-algebra automorphism `X j ↦ X j + C (z₀ j)` of `K[X₁, ..., X_n]`. -/
noncomputable def transCoordEquiv {n : ℕ} (z₀ : Fin n → K) :
    MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K :=
  AlgEquiv.ofAlgHom (transAlgHom z₀) (transAlgHom (-z₀))
    (by rw [transAlgHom_comp, neg_add_cancel, transAlgHom_zero])
    (by rw [transAlgHom_comp, add_neg_cancel, transAlgHom_zero])

/-- Unapplied unfolding of `transCoordEquiv`. -/
theorem transCoordEquiv_apply {n : ℕ} (z₀ : Fin n → K) (f : MvPolynomial (Fin n) K) :
    transCoordEquiv z₀ f = MvPolynomial.aeval (fun j : Fin n ↦ X j + C (z₀ j)) f := by
  rw [transCoordEquiv, AlgEquiv.ofAlgHom_apply, transAlgHom]

@[simp]
theorem transCoordEquiv_X {n : ℕ} (z₀ : Fin n → K) (j : Fin n) :
    transCoordEquiv z₀ (X j) = X j + C (z₀ j) := by
  simp [transCoordEquiv_apply]

@[simp]
theorem transCoordEquiv_symm {n : ℕ} (z₀ : Fin n → K) :
    (transCoordEquiv z₀).symm = transCoordEquiv (-z₀) := by
  ext f; simp [transCoordEquiv, transAlgHom]

@[simp]
theorem eval_transCoordEquiv {n : ℕ} (x z₀ : Fin n → K) (f : MvPolynomial (Fin n) K) :
    eval x (transCoordEquiv z₀ f) = eval (x + z₀) f := by
  have hhom : (MvPolynomial.aeval x).comp (transCoordEquiv z₀).toAlgHom =
      MvPolynomial.aeval (x + z₀) := by
    ext j; simp [transCoordEquiv_X]
  simpa [MvPolynomial.aeval_eq_eval] using DFunLike.congr_fun hhom f

@[simp]
theorem totalDegree_transCoordEquiv {n : ℕ} (z₀ : Fin n → K) (f : MvPolynomial (Fin n) K) :
    (transCoordEquiv z₀ f).totalDegree = f.totalDegree := by
  have hle : ∀ (w : Fin n → K) (p : MvPolynomial (Fin n) K),
      (transCoordEquiv w p).totalDegree ≤ p.totalDegree := fun w p ↦ by
    rw [transCoordEquiv_apply]
    refine totalDegree_aeval_le_of_forall_le_one _ (fun j ↦ ?_) p
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (by simp))
  exact le_antisymm (hle z₀ f)
    (by simpa [← transCoordEquiv_symm] using hle (-z₀) (transCoordEquiv z₀ f))

/-- Zero locus of `I.map (transCoordEquiv z₀)` is the preimage of `V(I)` under `x ↦ x + z₀`. -/
theorem zeroLocus_map_transCoordEquiv {n : ℕ} (z₀ : Fin n → K)
    (I : Ideal (MvPolynomial (Fin n) K)) :
    MvPolynomial.zeroLocus K (I.map (transCoordEquiv z₀).toRingHom) =
      (fun x : Fin n → K ↦ x + z₀) ⁻¹' MvPolynomial.zeroLocus K I := by
  ext x; simp only [MvPolynomial.mem_zeroLocus_iff, Set.mem_preimage]; constructor
  · intro hx p hp
    simpa [MvPolynomial.aeval_eq_eval] using
      hx (transCoordEquiv z₀ p) (Ideal.mem_map_of_mem _ hp)
  · intro hx q hq
    obtain ⟨p, hp, rfl⟩ :=
      (Ideal.mem_map_iff_of_surjective _ (transCoordEquiv z₀).surjective).mp hq
    simpa [MvPolynomial.aeval_eq_eval] using hx p hp

/-- Vanishing ideal of `(fun x ↦ x + z₀) ⁻¹' X` equals
`(vanishingIdeal K X).map (transCoordEquiv z₀)`. -/
theorem vanishingIdeal_preimage_add {n : ℕ} (z₀ : Fin n → K) (X : Set (Fin n → K)) :
    MvPolynomial.vanishingIdeal K ((fun x : Fin n → K ↦ x + z₀) ⁻¹' X) =
      (MvPolynomial.vanishingIdeal K X).map (transCoordEquiv z₀).toRingHom := by
  let e := (transCoordEquiv z₀).toRingEquiv
  change MvPolynomial.vanishingIdeal K ((fun x : Fin n → K ↦ x + z₀) ⁻¹' X) =
    (MvPolynomial.vanishingIdeal K X).map e.toRingHom
  ext f; rw [MvPolynomial.mem_vanishingIdeal_iff,
    Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
  constructor
  · intro hf; refine ⟨transCoordEquiv (-z₀) f, ?_, by simp [e, ← transCoordEquiv_symm]⟩
    rw [MvPolynomial.mem_vanishingIdeal_iff]; intro z hz
    have hxz := hf (z - z₀) (by simpa [sub_add_cancel] using hz)
    simpa [MvPolynomial.aeval_eq_eval, sub_eq_add_neg] using hxz
  · rintro ⟨p, hp, rfl⟩ x hx
    rw [MvPolynomial.mem_vanishingIdeal_iff] at hp
    simpa [e, MvPolynomial.aeval_eq_eval] using hp (x + z₀) hx

/-- Vanishing ideal of `(fun x ↦ x + z₀) '' X` equals
`(vanishingIdeal K X).map (transCoordEquiv (-z₀))`. -/
theorem vanishingIdeal_image_add {n : ℕ} (z₀ : Fin n → K) (X : Set (Fin n → K)) :
    MvPolynomial.vanishingIdeal K ((fun x : Fin n → K ↦ x + z₀) '' X) =
      (MvPolynomial.vanishingIdeal K X).map (transCoordEquiv (-z₀)).toRingHom := by
  have heq : (fun x : Fin n → K ↦ x + z₀) '' X =
      (fun x : Fin n → K ↦ x + (-z₀)) ⁻¹' X := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hy; exact ⟨y + (-z₀), hy, by simp⟩
  rw [heq, vanishingIdeal_preimage_add]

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

/-- **Translation invariance of `affineGeometricDegree`** (characteristic zero). -/
theorem affineGeometricDegree_map_transCoordEquiv [IsAlgClosed K] [CharZero K] {n r : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (hI : I.IsRadical)
    (hpure : TauCeti.IsPureDimensional r (PrimeSpectrum (MvPolynomial (Fin n) K ⧸ I)))
    (z₀ : Fin n → K) :
    affineGeometricDegree (I.map (transCoordEquiv z₀).toRingHom) r =
      affineGeometricDegree I r := by
  let J := I.map (transCoordEquiv z₀).toRingHom
  let eq := Ideal.quotientEquivAlg I J (transCoordEquiv z₀) rfl
  have hJ_rad : J.IsRadical := by
    rw [Ideal.isRadical_iff_quotient_reduced] at hI ⊢
    exact isReduced_of_injective eq.symm.toRingHom eq.symm.injective
  have hJ_pure : TauCeti.IsPureDimensional r (PrimeSpectrum (MvPolynomial (Fin n) K ⧸ J)) := by
    rw [TauCeti.isPureDimensional_primeSpectrum_iff]; intro Q hQ
    have hQ'_min := (map_mem_minimalPrimes_iff_of_ringEquiv eq.symm.toRingEquiv Q).mpr hQ
    have hdimQ : ringKrullDim ((MvPolynomial (Fin n) K ⧸ J) ⧸ Q) =
        ringKrullDim ((MvPolynomial (Fin n) K ⧸ I) ⧸ Q.map eq.symm.toRingHom) :=
      ringKrullDim_eq_of_ringEquiv
        (Ideal.quotientEquiv Q (Q.map eq.symm.toRingHom) eq.symm.toRingEquiv rfl)
    rw [hdimQ, TauCeti.isPureDimensional_primeSpectrum_iff.mp hpure _ hQ'_min]
  rw [affineGeometricDegree_eq_sSup J hJ_rad hJ_pure, affineGeometricDegree_eq_sSup I hI hpure]
  congr 1; ext d
  have hbij : Function.Bijective (fun x : Fin n → K ↦ x + z₀) :=
    ⟨fun x₁ x₂ h ↦ add_right_cancel h, fun z ↦ ⟨z - z₀, sub_add_cancel z z₀⟩⟩
  have himg : ∀ (L : Matrix (Fin r) (Fin n) K) (y : Fin r → K),
      (fun x : Fin n → K ↦ x + z₀) '' (MvPolynomial.zeroLocus K J ∩ {x | L.mulVec x = y}) =
        MvPolynomial.zeroLocus K I ∩ {z | L.mulVec z = y + L.mulVec z₀} := fun L y ↦ by
    ext z; rw [zeroLocus_map_transCoordEquiv]; constructor
    · rintro ⟨x, ⟨hxI, hxL⟩, rfl⟩
      exact ⟨hxI, by simpa [Matrix.mulVec_add] using congrArg (· + L.mulVec z₀) hxL⟩
    · rintro ⟨hzI, hzL⟩
      refine ⟨z - z₀, ⟨by simpa [sub_add_cancel] using hzI, ?_⟩, sub_add_cancel z z₀⟩
      change L.mulVec (z - z₀) = y
      rw [Matrix.mulVec_sub, hzL, add_sub_cancel_right]
  refine ⟨?_, ?_⟩
  · rintro ⟨L, y, hfin, rfl⟩
    refine ⟨L, y + L.mulVec z₀, himg L y ▸ hfin.image _, ?_⟩
    rw [← himg L y, hbij.1.injOn.ncard_image]
  · rintro ⟨L, y, hfin, rfl⟩
    have himg' : (fun x : Fin n → K ↦ x + z₀) ''
        (MvPolynomial.zeroLocus K J ∩ {x | L.mulVec x = y - L.mulVec z₀}) =
        MvPolynomial.zeroLocus K I ∩ {z | L.mulVec z = y} := by
      simpa [sub_add_cancel] using himg L (y - L.mulVec z₀)
    exact ⟨L, y - L.mulVec z₀, Set.Finite.of_finite_image (himg' ▸ hfin) hbij.1.injOn, by
      rw [← himg', hbij.1.injOn.ncard_image]⟩

/-- Translation invariance of `affineCumulativeDegree`. -/
theorem affineCumulativeDegree_map_transCoordEquiv [IsAlgClosed K] [CharZero K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (z₀ : Fin n → K) :
    affineCumulativeDegree (I.map (transCoordEquiv z₀).toRingHom) = affineCumulativeDegree I := by
  classical
  let e := (transCoordEquiv z₀).toRingEquiv
  let J := I.map e.toRingHom
  change affineCumulativeDegree J = affineCumulativeDegree I
  rw [affineCumulativeDegree_eq_sum_minimalPrimes J, affineCumulativeDegree_eq_sum_minimalPrimes I]
  have he_mem : ∀ P : Ideal (MvPolynomial (Fin n) K),
      P ∈ I.minimalPrimes ↔ P.map e.toRingHom ∈ J.minimalPrimes := fun P ↦ by
    have heP : ∀ R : Ideal (MvPolynomial (Fin n) K),
        (R.map e.toRingHom).comap e.toRingHom = R :=
      fun R ↦ Ideal.comap_map_of_bijective e.toRingHom e.bijective
    constructor <;> rintro ⟨⟨hPp, hle⟩, hmin⟩
    · refine ⟨⟨Ideal.map_isPrime_of_equiv e, Ideal.map_mono hle⟩, fun Q ⟨hQp, hJQ⟩ hQP ↦ ?_⟩
      have hPQ : P ≤ Q.comap e.toRingHom :=
        hmin ⟨Ideal.comap_isPrime e.toRingHom Q, Ideal.map_le_iff_le_comap.mp hJQ⟩
          (fun x hx ↦ (heP P) ▸ Ideal.mem_comap.mpr (hQP hx))
      exact Ideal.map_le_iff_le_comap.mpr hPQ
    · refine ⟨⟨heP P ▸ Ideal.comap_isPrime e.toRingHom _, ?_⟩, fun Q ⟨hQp, hIQ⟩ hQP ↦ ?_⟩
      · rw [← heP P]; exact Ideal.map_le_iff_le_comap.mp hle
      · have hle' := hmin ⟨Ideal.map_isPrime_of_equiv e, Ideal.map_mono hIQ⟩ (Ideal.map_mono hQP)
        intro x hx
        rw [← heP Q]; exact Ideal.mem_comap.mpr (hle' (Ideal.mem_map_of_mem e.toRingHom hx))
  refine Finset.sum_bij (fun Q _ ↦ Q.comap e.toRingHom)
    (fun Q hQ ↦ ?_)
    (fun Q₁ _ Q₂ _ h ↦ by
      have h' := congrArg (Ideal.map e.toRingHom) h
      rwa [Ideal.map_comap_of_surjective e.toRingHom e.surjective,
        Ideal.map_comap_of_surjective e.toRingHom e.surjective] at h')
    (fun P hP ↦ ⟨P.map e.toRingHom, ?_, Ideal.comap_map_of_bijective e.toRingHom e.bijective⟩)
    (fun Q hQ ↦ ?_)
  · rw [Set.Finite.mem_toFinset] at hQ ⊢
    refine (he_mem _).mpr ?_
    rwa [Ideal.map_comap_of_surjective e.toRingHom e.surjective]
  · rw [Set.Finite.mem_toFinset] at hP ⊢; exact (he_mem P).mp hP
  · have hQm : Q ∈ J.minimalPrimes := by rwa [Set.Finite.mem_toFinset] at hQ
    have hQp : Q.IsPrime := hQm.1.1
    have hQc : (Q.comap e.toRingHom).IsPrime := Ideal.comap_isPrime e.toRingHom Q
    have hdim : primeComponentDim Q = primeComponentDim (Q.comap e.toRingHom) := by
      refine primeComponentDim_eq_of_ringKrullDim_eq ?_
      have hmap : Q = (Q.comap e.toRingHom).map e.toRingHom :=
        (Ideal.map_comap_of_surjective e.toRingHom e.surjective Q).symm
      rw [ringKrullDim_eq_of_ringEquiv
        (Ideal.quotientEquiv (Q.comap e.toRingHom) Q e hmap).symm]
      exact ringKrullDim_quotient_eq_primeComponentDim (Q.comap e.toRingHom)
    have heqQ : Q = (Q.comap e.toRingHom).map (transCoordEquiv z₀).toRingHom :=
      (Ideal.map_comap_of_surjective e.toRingHom e.surjective Q).symm
    have h1 := affineGeometricDegree_map_transCoordEquiv (Q.comap e.toRingHom) hQc.isRadical
      (isPureDimensional_primeComponentDim (Q.comap e.toRingHom)) z₀
    rw [← heqQ] at h1
    rw [hdim]
    exact h1

/-- Translation invariance of `affineSetDegree` under preimage. -/
theorem affineSetDegree_preimage_add [IsAlgClosed K] [CharZero K] {n : ℕ}
    (z₀ : Fin n → K) (X : Set (Fin n → K)) :
    affineSetDegree K ((fun x : Fin n → K ↦ x + z₀) ⁻¹' X) = affineSetDegree K X := by
  rw [affineSetDegree_def, affineSetDegree_def, vanishingIdeal_preimage_add,
    affineCumulativeDegree_map_transCoordEquiv]

/-- Translation invariance of `affineSetDegree` under image. -/
theorem affineSetDegree_image_add [IsAlgClosed K] [CharZero K] {n : ℕ}
    (z₀ : Fin n → K) (X : Set (Fin n → K)) :
    affineSetDegree K ((fun x : Fin n → K ↦ x + z₀) '' X) = affineSetDegree K X := by
  rw [affineSetDegree_def, affineSetDegree_def, vanishingIdeal_image_add,
    affineCumulativeDegree_map_transCoordEquiv]

/-- Translation invariance of `affineSetDegree` under pointwise set translation `z₀ +ᵥ X`. -/
theorem affineSetDegree_vadd [IsAlgClosed K] [CharZero K] {n : ℕ}
    (z₀ : Fin n → K) (X : Set (Fin n → K)) :
    affineSetDegree K (z₀ +ᵥ X) = affineSetDegree K X := by
  have heq : (z₀ +ᵥ X : Set (Fin n → K)) = (fun x : Fin n → K ↦ x + z₀) '' X := by
    ext y; simp only [Set.mem_vadd_set, Set.mem_image, vadd_eq_add, add_comm z₀]
  rw [heq, affineSetDegree_image_add]

/-- Translation invariance of `affineSetDim` under preimage. -/
theorem affineSetDim_preimage_add {n : ℕ} (z₀ : Fin n → K) (X : Set (Fin n → K)) :
    affineSetDim K ((fun x : Fin n → K ↦ x + z₀) ⁻¹' X) = affineSetDim K X := by
  rw [affineSetDim_def, affineSetDim_def, vanishingIdeal_preimage_add]
  exact ringKrullDim_eq_of_ringEquiv
    (Ideal.quotientEquiv _ _ (transCoordEquiv z₀).toRingEquiv rfl).symm

/-- Translation invariance of `affineSetDim` under image. -/
theorem affineSetDim_image_add {n : ℕ} (z₀ : Fin n → K) (X : Set (Fin n → K)) :
    affineSetDim K ((fun x : Fin n → K ↦ x + z₀) '' X) = affineSetDim K X := by
  rw [affineSetDim_def, affineSetDim_def, vanishingIdeal_image_add]
  exact ringKrullDim_eq_of_ringEquiv
    (Ideal.quotientEquiv _ _ (transCoordEquiv (-z₀)).toRingEquiv rfl).symm

/-- Translation invariance of `affineSetDim` under pointwise set translation `z₀ +ᵥ X`. -/
theorem affineSetDim_vadd {n : ℕ} (z₀ : Fin n → K) (X : Set (Fin n → K)) :
    affineSetDim K (z₀ +ᵥ X) = affineSetDim K X := by
  have heq : (z₀ +ᵥ X : Set (Fin n → K)) = (fun x : Fin n → K ↦ x + z₀) '' X := by
    ext y; simp only [Set.mem_vadd_set, Set.mem_image, vadd_eq_add, add_comm z₀]
  rw [heq, affineSetDim_image_add]

end TranslationInvariance

section LinearNoetherNormalization

variable {K : Type*} [Field K]

private theorem exists_gl_col_zero_eq {m : ℕ} {v : Fin (m + 1) → K} (hv : v ≠ 0) :
    ∃ N : Matrix.GeneralLinearGroup (Fin (m + 1)) K, ∀ i : Fin (m + 1), N.1 i 0 = v i := by
  classical
  have hex : ∃ i₀ : Fin (m + 1), v i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex; let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i₀
  let T : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
    Matrix.of fun i j ↦ if j = 0 then v (σ i) else if i = j then 1 else 0
  have hT_low : T.IsLowerTriangular := fun i j hij ↦ by
    have hij' : i < j := hij; have hj0 : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij')
    simp only [T, Matrix.of_apply, hj0, hij'.ne, ↓reduceIte]
  have hT_det : T.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular T hT_low]; refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    by_cases hi : i = 0
    · subst hi; simpa [T, σ] using hi₀
    · simp [T, hi]
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) K := T.submatrix σ id
  have hA_det : A.det ≠ 0 := by
    rw [Matrix.det_permute]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs, hT_det]
  exact ⟨Matrix.GeneralLinearGroup.mk'' A (isUnit_iff_ne_zero.mpr hA_det),
    fun i ↦ by change T (σ i) 0 = v i; simp [T, σ]⟩

private theorem eval_zero_eq_coeff_zero {σ : Type*} (g : MvPolynomial σ K) :
    eval (0 : σ → K) g = g.coeff 0 := by
  classical
  conv_lhs => rw [g.as_sum]
  rw [map_sum, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm0
    obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
      by_contra hall; push Not at hall; exact hm0 (Finsupp.ext hall)
    rw [MvPolynomial.eval_monomial, Finsupp.prod]
    exact mul_eq_zero_of_right _
      (Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hj) (zero_pow hj))
  · intro h0; rw [MvPolynomial.notMem_support_iff.mp h0, map_zero, map_zero]

private theorem poly_coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (d : ℕ) : (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private noncomputable def matSub {m : ℕ} (M : Matrix (Fin m) (Fin m) K) :
    MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin m) K :=
  MvPolynomial.aeval fun i : Fin m ↦ ∑ k : Fin m, C (M i k) * X k

private theorem matSub_comp {m : ℕ} (M N : Matrix (Fin m) (Fin m) K) :
    (matSub N).comp (matSub M) = matSub (M * N) := by
  apply MvPolynomial.algHom_ext; intro i
  simp only [AlgHom.comp_apply, matSub, MvPolynomial.aeval_X, map_sum, map_mul,
    MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Finset.mul_sum]
  calc ∑ k : Fin m, ∑ l : Fin m, C (M i k) * (C (N k l) * X l)
      = ∑ l : Fin m, ∑ k : Fin m, C (M i k * N k l) * X l := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          rw [map_mul, mul_assoc]
    _ = ∑ l : Fin m, C ((M * N) i l) * X l :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_mul, ← map_sum, Matrix.mul_apply]

private noncomputable def glSub {m : ℕ} (M : Matrix.GeneralLinearGroup (Fin m) K) :
    MvPolynomial (Fin m) K ≃ₐ[K] MvPolynomial (Fin m) K :=
  AlgEquiv.ofAlgHom (matSub M.1) (matSub M⁻¹.1)
    (by rw [matSub_comp, show M⁻¹.1 * M.1 = 1 from by simp]; ext i; simp [matSub, Matrix.one_apply])
    (by rw [matSub_comp, show M.1 * M⁻¹.1 = 1 from by simp]; ext i; simp [matSub, Matrix.one_apply])

private theorem glSub_inv_apply {m : ℕ} (M : Matrix.GeneralLinearGroup (Fin m) K)
    (f : MvPolynomial (Fin m) K) : glSub M⁻¹ f = (glSub M).symm f := rfl

private theorem glSub_X {m : ℕ} (M : Matrix.GeneralLinearGroup (Fin m) K) (j : Fin m) :
    glSub M (X j) = ∑ k : Fin m, C (M.1 j k) * X k := by
  simp [glSub, matSub]

private theorem totalDegree_glSub {m : ℕ} (M : Matrix.GeneralLinearGroup (Fin m) K)
    (f : MvPolynomial (Fin m) K) : (glSub M f).totalDegree = f.totalDegree := by
  have hle : ∀ (N : Matrix.GeneralLinearGroup (Fin m) K) (p : MvPolynomial (Fin m) K),
      (glSub N p).totalDegree ≤ p.totalDegree := fun N p ↦ by
    refine totalDegree_aeval_le_of_forall_le_one _ (fun j ↦ ?_) p
    exact totalDegree_sum_le Finset.univ _ fun _ _ ↦ (MvPolynomial.totalDegree_mul _ _).trans
      (by simp)
  exact le_antisymm (hle M f) (by simpa [glSub_inv_apply] using hle M⁻¹ (glSub M f))

private theorem coeff_single_zero_glSub [Infinite K] {r : ℕ}
    {H : MvPolynomial (Fin (r + 1)) K} {D : ℕ} (hD : H.totalDegree = D) (hD_pos : 1 ≤ D) :
    ∃ N : Matrix.GeneralLinearGroup (Fin (r + 1)) K,
      (glSub N H).coeff (Finsupp.single 0 D) ≠ 0 := by
  classical
  have hH_ne : H ≠ 0 := fun h0 ↦ by simp [h0] at hD; omega
  obtain ⟨m₀, hm₀, hm₀_deg⟩ :=
    Finset.exists_mem_eq_sup H.support (MvPolynomial.support_nonempty.mpr hH_ne)
      (fun s ↦ s.sum fun _ e ↦ e)
  have hm₀_eq : m₀.degree = D := hm₀_deg.symm.trans hD
  let HD := MvPolynomial.homogeneousComponent D H
  have hHD_ne : HD ≠ 0 := fun h0 ↦ (MvPolynomial.mem_support_iff.mp hm₀) <| by
    have hc : HD.coeff m₀ = 0 := by rw [h0]; rfl
    rwa [MvPolynomial.coeff_homogeneousComponent,
      ite_eq_left_iff.mpr fun h ↦ absurd hm₀_eq h] at hc
  have hex_v : ∃ v : Fin (r + 1) → K, eval v HD ≠ 0 := by
    by_contra hall; push Not at hall
    exact hHD_ne (MvPolynomial.funext fun v ↦ by rw [hall v, map_zero])
  obtain ⟨v, hv⟩ := hex_v
  have hv_ne : v ≠ 0 := fun hv0 ↦ hv <| by
    subst hv0
    simpa [zero_pow (by omega : D ≠ 0)] using
      (MvPolynomial.homogeneousComponent_isHomogeneous D H).eval_smul 0 (0 : Fin (r + 1) → K)
  obtain ⟨N, hN⟩ := exists_gl_col_zero_eq hv_ne; refine ⟨N, ?_⟩
  let H' := glSub N H
  let toPoly : MvPolynomial (Fin (r + 1)) K →+* Polynomial K :=
    (Polynomial.mapRingHom (eval (0 : Fin r → K))).comp
      (MvPolynomial.finSuccEquiv K r).toAlgHom.toRingHom
  let p₂ : Polynomial K := ∑ k ∈ Finset.range (D + 1),
    Polynomial.C (eval v (MvPolynomial.homogeneousComponent k H)) * Polynomial.X ^ k
  have hp_eq : toPoly H' = p₂ := by
    apply Polynomial.funext; intro t
    have hlhs : (toPoly H').eval t = eval (t • Pi.single 0 (1 : K)) H' := by
      have hhom : (Polynomial.evalRingHom t).comp toPoly = eval (t • Pi.single 0 (1 : K)) := by
        apply MvPolynomial.ringHom_ext (fun a ↦ ?_) (fun j ↦ ?_)
        · change ((MvPolynomial.finSuccEquiv K r (C a)).map (eval 0)).eval t = _
          have heC : MvPolynomial.finSuccEquiv K r (C a) = Polynomial.C (C a) := by
            rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]; rfl
          rw [heC]; simp
        · cases j using Fin.cases with
          | zero =>
            change ((MvPolynomial.finSuccEquiv K r (X 0)).map (eval 0)).eval t = _
            rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X, Polynomial.eval_X]; simp
          | succ j =>
            change ((MvPolynomial.finSuccEquiv K r (X j.succ)).map (eval 0)).eval t = _
            rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]; simp
      exact DFunLike.congr_fun hhom H'
    have hevN : eval (t • Pi.single 0 (1 : K)) H' = eval (t • v) H := by
      have hhom : (MvPolynomial.aeval (t • Pi.single 0 (1 : K))).comp (glSub N).toAlgHom =
          MvPolynomial.aeval (t • v) := by
        ext i; simp [glSub, matSub, Pi.single_apply, hN i, mul_comm t (v i)]
      simpa [H', MvPolynomial.aeval_eq_eval] using DFunLike.congr_fun hhom H
    have hrhs : p₂.eval t = eval (t • v) H := by
      change Polynomial.evalRingHom t p₂ = eval (t • v) H
      conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent H, hD]
      rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      change (Polynomial.C _ * Polynomial.X ^ k).eval t = _
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        (MvPolynomial.homogeneousComponent_isHomogeneous k H).eval_smul, mul_comm]
    rw [hlhs, hevN, hrhs]
  have htoPoly_coeff : (toPoly H').coeff D = H'.coeff (Finsupp.single 0 D) := by
    change ((MvPolynomial.finSuccEquiv K r H').map (eval (0 : Fin r → K))).coeff D = _
    rw [Polynomial.coeff_map, eval_zero_eq_coeff_zero, MvPolynomial.finSuccEquiv_coeff_coeff]
    congr 1; ext j; cases j using Fin.cases <;> simp
  rw [← htoPoly_coeff, hp_eq, poly_coeff_finset_sum, Finset.sum_eq_single D]
  · simpa [HD] using hv
  · intro k _ hk
    rw [Polynomial.coeff_C_mul_X_pow]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hk
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self D)) h

private theorem monic_finSuccEquiv_of_coeff_single_zero {r D : ℕ}
    {H' : MvPolynomial (Fin (r + 1)) K} (hdeg : H'.totalDegree = D)
    (hc_ne : H'.coeff (Finsupp.single 0 D) ≠ 0) :
    let c := H'.coeff (Finsupp.single 0 D)
    let p₀ : Polynomial (MvPolynomial (Fin r) K) :=
      Polynomial.C (C c⁻¹) * MvPolynomial.finSuccEquiv K r H'
    p₀.Monic ∧ p₀.natDegree = D := by
  let c := H'.coeff (Finsupp.single 0 D); let e := MvPolynomial.finSuccEquiv K r
  have he_gt : ∀ k > D, (e H').coeff k = 0 := fun k hk ↦ by
    ext m; rw [MvPolynomial.finSuccEquiv_coeff_coeff]; change H'.coeff _ = 0; by_contra hne
    have hle := (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)).trans hdeg.le
    rw [Finsupp.sum_cons] at hle; omega
  have he_D : (e H').coeff D = C c := by
    ext m; rw [MvPolynomial.finSuccEquiv_coeff_coeff]
    by_cases hm0 : m = 0
    · subst hm0
      have hcons : (Finsupp.cons D (0 : Fin r →₀ ℕ) : Fin (r + 1) →₀ ℕ) = Finsupp.single 0 D := by
        ext j; cases j using Fin.cases <;> simp
      rw [hcons, MvPolynomial.coeff_C, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · rw [MvPolynomial.coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hm0]; by_contra hne
      have hle := (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)).trans hdeg.le
      obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
        by_contra hall; push Not at hall; exact hm0 (Finsupp.ext hall)
      have hm_pos : 0 < (m.sum fun _ s ↦ s) := lt_of_lt_of_le (Nat.pos_of_ne_zero hj)
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hj))
      rw [Finsupp.sum_cons] at hle; omega
  let p₀ : Polynomial (MvPolynomial (Fin r) K) := Polynomial.C (C c⁻¹) * e H'
  have hp₀_D : p₀.coeff D = 1 := by
    rw [Polynomial.coeff_C_mul, he_D, ← map_mul, inv_mul_cancel₀ hc_ne, map_one]
  have hp₀_deg : p₀.natDegree = D :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
        rw [Polynomial.coeff_C_mul, he_gt k hk, mul_zero]) (hp₀_D ▸ one_ne_zero)
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hp₀_deg, hp₀_D], hp₀_deg⟩

private theorem totalDegree_eq_zero_iff_mem_range_C {σ : Type*} (F : MvPolynomial σ K) :
    F.totalDegree = 0 ↔ F ∈ Set.range (C : K → MvPolynomial σ K) := by
  classical
  constructor
  · intro h0; refine ⟨F.coeff 0, (?_ : F = C (F.coeff 0)).symm⟩; ext m
    by_cases hm0 : m = 0
    · subst hm0; simp
    · rw [MvPolynomial.coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hm0]; by_contra hne
      have hle := (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)).trans h0.le
      obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
        by_contra hall; push Not at hall; exact hm0 (Finsupp.ext hall)
      have hpos : 0 < (m.sum fun _ s ↦ s) := lt_of_lt_of_le (Nat.pos_of_ne_zero hj)
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hj))
      omega
  · rintro ⟨c, rfl⟩; exact MvPolynomial.totalDegree_C c

private noncomputable def blockLiftGL {m : ℕ} (M' : Matrix.GeneralLinearGroup (Fin m) K) :
    Matrix.GeneralLinearGroup (Fin (m + 1)) K :=
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) K := Matrix.of fun i j ↦
    Fin.lastCases (if j = 0 then 1 else 0)
      (fun i₀ ↦ Fin.cases 0 (fun k ↦ M'.1 i₀ k) j) i
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) K := Matrix.of fun i j ↦
    Fin.cases (if j = Fin.last m then 1 else 0)
      (fun i₀ ↦ Fin.lastCases 0 (fun k ↦ M'⁻¹.1 i₀ k) j) i
  have hAB : A * B = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.sum_univ_succ]
      simp only [A, B, Matrix.of_apply, Fin.lastCases_last, ↓reduceIte, one_mul, Fin.cases_zero,
        Fin.succ_ne_zero, zero_mul, Finset.sum_const_zero, add_zero]
      cases j using Fin.lastCases with
      | last => simp
      | cast j₀ => simp [Fin.castSucc_ne_last, Ne.symm (Fin.castSucc_ne_last j₀)]
    | cast i₀ =>
      rw [Fin.sum_univ_succ]
      simp only [A, B, Matrix.of_apply, Fin.lastCases_castSucc, Fin.cases_zero, zero_mul,
        Fin.cases_succ, zero_add]
      cases j using Fin.lastCases with
      | last => simp [Fin.lastCases_last]
      | cast j₀ =>
        simp only [Fin.lastCases_castSucc, Fin.castSucc_inj]
        have hM := congrFun (congrFun (show M'.1 * M'⁻¹.1 = 1 by simp) i₀) j₀
        simpa [Matrix.mul_apply, Matrix.one_apply] using hM
  have hBA : B * A = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    cases i using Fin.cases with
    | zero =>
      rw [Fin.sum_univ_castSucc]
      simp only [A, B, Matrix.of_apply, Fin.cases_zero, Fin.lastCases_last, ↓reduceIte, one_mul,
        Fin.castSucc_ne_last, zero_mul, Finset.sum_const_zero, zero_add]
      cases j using Fin.cases with
      | zero => simp
      | succ j₀ => simp [Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero j₀)]
    | succ i₀ =>
      rw [Fin.sum_univ_castSucc]
      simp only [A, B, Matrix.of_apply, Fin.cases_succ, Fin.lastCases_castSucc,
        Fin.lastCases_last]
      cases j using Fin.cases with
      | zero => simp [Fin.cases_zero]
      | succ j₀ =>
        simp only [Fin.cases_succ, Fin.succ_inj]
        have hM := congrFun (congrFun (show M'⁻¹.1 * M'.1 = 1 by simp) i₀) j₀
        simpa [Matrix.mul_apply, Matrix.one_apply] using hM
  { val := A, inv := B, val_inv := hAB, inv_val := hBA }

/-- **Linear Noether Normalization** over an infinite field: for any prime ideal
`P ⊆ K[X₁, ..., X_n]` with `r := primeComponentDim P`, there exists `M ∈ GL_n(K)` such that the
coordinate projection onto the first `r` coordinates of `M`-transformed space is injective and
integral. -/
theorem exists_gl_linearProj_isIntegral [Infinite K] :
    ∀ {n : ℕ} (P : Ideal (MvPolynomial (Fin n) K)) [P.IsPrime],
      ∃ M : Matrix.GeneralLinearGroup (Fin n) K,
        let hr := primeComponentDim_le P
        let L : Matrix (Fin (primeComponentDim P)) (Fin n) K :=
          Matrix.of fun i j ↦ M.val (Fin.castLE hr i) j
        Function.Injective (linearProj P L) ∧ (linearProj P L).toRingHom.IsIntegral := by
  intro n
  induction n with
  | zero =>
    intro P hP
    have hdim : primeComponentDim P = 0 := Nat.le_zero.mp (primeComponentDim_le P)
    refine ⟨1, ?_⟩
    intro hr L
    have : IsEmpty (Fin (primeComponentDim P)) :=
      ⟨fun i ↦ absurd (i.isLt.trans_le hdim.le) (Nat.not_lt_zero _)⟩
    have hinj : Function.Injective (linearProj P L) := by
      rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]; intro p hp
      change (linearProj P L) p = 0 at hp
      have hp0 : p = C (p.coeff 0) := MvPolynomial.eq_C_of_isEmpty p
      rw [hp0, ← MvPolynomial.algebraMap_eq, AlgHom.commutes] at hp
      by_contra hne
      have hc0 : p.coeff 0 ≠ 0 := fun h ↦ hne (by rw [hp0, h, map_zero]; exact Ideal.zero_mem ⊥)
      have h1 : (1 : MvPolynomial (Fin 0) K ⧸ P) = 0 := by
        have hmul := congrArg (algebraMap K (MvPolynomial (Fin 0) K ⧸ P) (p.coeff 0)⁻¹ * ·) hp
        simp [← map_mul, inv_mul_cancel₀ hc0] at hmul
      exact one_ne_zero h1
    have hint : (linearProj P L).toRingHom.IsIntegral := by
      intro x; obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
      let c : K := q.coeff 0
      have hq : q = algebraMap K _ c := by
        rw [MvPolynomial.eq_C_of_isEmpty q, MvPolynomial.algebraMap_eq]
      refine ⟨Polynomial.X - Polynomial.C (C c), Polynomial.monic_X_sub_C _, ?_⟩
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
      change Ideal.Quotient.mk P q - (linearProj P L) (algebraMap K _ c) = 0
      rw [hq, AlgHom.commutes]
      change algebraMap K (MvPolynomial (Fin 0) K ⧸ P) c -
        algebraMap K (MvPolynomial (Fin 0) K ⧸ P) c = 0
      rw [sub_self]
    exact ⟨hinj, hint⟩
  | succ m ih =>
    intro P hP
    by_cases hbot : P = ⊥
    · subst hbot
      have hdim : primeComponentDim (⊥ : Ideal (MvPolynomial (Fin (m + 1)) K)) = m + 1 := by
        refine primeComponentDim_eq_of_ringKrullDim_eq ?_
        rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
          MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
          zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]
      refine ⟨1, ?_⟩
      intro hr L
      have heq_alg : linearProj (⊥ : Ideal (MvPolynomial (Fin (m + 1)) K)) L =
          (Ideal.Quotient.mkₐ K ⊥).comp (MvPolynomial.rename (Fin.castLE hr)) := by
        apply MvPolynomial.algHom_ext; intro i
        simp [L, linearProj_X, Matrix.one_apply]
      have hsurj_cast : Function.Surjective (Fin.castLE hr :
          Fin (primeComponentDim (⊥ : Ideal (MvPolynomial (Fin (m + 1)) K))) → Fin (m + 1)) :=
        fun j ↦ ⟨⟨j.1, by omega⟩, rfl⟩
      have hbij_cast : Function.Bijective (Fin.castLE hr :
          Fin (primeComponentDim (⊥ : Ideal (MvPolynomial (Fin (m + 1)) K))) → Fin (m + 1)) :=
        ⟨Fin.castLE_injective hr, hsurj_cast⟩
      have hsurj_mk : Function.Surjective (linearProj (⊥ : Ideal _) L) := by
        rw [heq_alg]
        exact (Ideal.Quotient.mkₐ_surjective K _).comp
          (MvPolynomial.rename_surjective _ hsurj_cast)
      have hinj_mk : Function.Injective (linearProj (⊥ : Ideal _) L) := by
        rw [heq_alg]
        exact (RingEquiv.quotientBot _).symm.injective.comp
          (MvPolynomial.rename_injective _ hbij_cast.1)
      exact ⟨hinj_mk, RingHom.isIntegral_of_surjective _ hsurj_mk⟩
    · obtain ⟨H, hH_mem, hH_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hD_pos : 1 ≤ H.totalDegree := by
        by_contra hlt
        have h0 : H.totalDegree = 0 := by omega
        obtain ⟨c, rfl⟩ := (totalDegree_eq_zero_iff_mem_range_C H).mp h0
        have hc0 : c ≠ 0 := fun hc ↦ hH_ne (by simp [hc])
        exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P hH_mem
          (IsUnit.map C (isUnit_iff_ne_zero.mpr hc0)))
      obtain ⟨N, hc_ne⟩ := coeff_single_zero_glSub (rfl : H.totalDegree = H.totalDegree) hD_pos
      let H' := glSub N H
      let P₁ : Ideal (MvPolynomial (Fin (m + 1)) K) := P.map (glSub N).toRingHom
      have : P₁.IsPrime := Ideal.map_isPrime_of_equiv (glSub N).toRingEquiv
      have hH'_mem : H' ∈ P₁ := Ideal.mem_map_of_mem _ hH_mem
      let ι : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin (m + 1)) K :=
        MvPolynomial.rename Fin.succ
      let P' : Ideal (MvPolynomial (Fin m) K) := P₁.comap ι.toRingHom
      have : P'.IsPrime := Ideal.comap_isPrime ι.toRingHom P₁
      let φ : MvPolynomial (Fin m) K ⧸ P' →ₐ[K] MvPolynomial (Fin (m + 1)) K ⧸ P₁ :=
        Ideal.quotientMapₐ P₁ ι le_rfl
      have hφ_inj : Function.Injective φ :=
        Ideal.quotientMap_injective' (I := P₁) (f := ι.toRingHom) (H := le_rfl) le_rfl
      have hφ_mk : ∀ p : MvPolynomial (Fin m) K,
          φ (Ideal.Quotient.mk P' p) = Ideal.Quotient.mk P₁ (ι p) := fun p ↦
        DFunLike.congr_fun (Ideal.quotient_map_comp_mkₐ P₁ ι le_rfl) p
      have hφ_int : φ.toRingHom.IsIntegral := by
        let c := H'.coeff (Finsupp.single 0 H.totalDegree)
        obtain ⟨hp₀_monic, _⟩ := monic_finSuccEquiv_of_coeff_single_zero
          (totalDegree_glSub N H) hc_ne
        let p₀ := Polynomial.C (C c⁻¹) * MvPolynomial.finSuccEquiv K m H'
        let pBar : Polynomial (MvPolynomial (Fin m) K ⧸ P') :=
          p₀.map (Ideal.Quotient.mk P')
        have hpBar_monic : pBar.Monic := hp₀_monic.map (Ideal.Quotient.mk P')
        have hpBar_root : Polynomial.eval₂ φ.toRingHom (Ideal.Quotient.mk P₁ (X 0)) pBar = 0 := by
          rw [Polynomial.eval₂_map]
          have hhom : φ.toRingHom.comp (Ideal.Quotient.mk P') =
              (Ideal.Quotient.mk P₁).comp ι.toRingHom := by
            apply MvPolynomial.ringHom_ext (fun a ↦ ?_) (fun i ↦ ?_)
            · change φ ((Ideal.Quotient.mk P') (C a)) = (Ideal.Quotient.mk P₁) (ι (C a))
              rw [hφ_mk (C a)]
            · exact hφ_mk (X i)
          rw [hhom, ← Polynomial.hom_eval₂]
          have heval_p₀ : Polynomial.eval₂ ι.toRingHom (X 0) p₀ = C c⁻¹ * H' := by
            let ev : Polynomial (MvPolynomial (Fin m) K) →+* MvPolynomial (Fin (m + 1)) K :=
              Polynomial.eval₂RingHom ι.toRingHom (X 0)
            have hev_eq : ∀ q : MvPolynomial (Fin (m + 1)) K,
                ev (MvPolynomial.finSuccEquiv K m q) = q := fun q ↦ by
              have hhom2 : ev.comp (MvPolynomial.finSuccEquiv K m).toRingHom = RingHom.id _ := by
                apply MvPolynomial.ringHom_ext (fun a ↦ ?_) (fun j ↦ ?_)
                · have heC : MvPolynomial.finSuccEquiv K m (C a) = Polynomial.C (C a) := by
                    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]; rfl
                  change ev (MvPolynomial.finSuccEquiv K m (C a)) = C a
                  rw [heC]; simp [ev]
                · cases j using Fin.cases with
                  | zero =>
                    change ev (MvPolynomial.finSuccEquiv K m (X 0)) = X 0
                    rw [MvPolynomial.finSuccEquiv_X_zero]; simp [ev]
                  | succ k =>
                    change ev (MvPolynomial.finSuccEquiv K m (X k.succ)) = X k.succ
                    rw [MvPolynomial.finSuccEquiv_X_succ]; simp [ev, ι]
              exact DFunLike.congr_fun hhom2 q
            change ev p₀ = C c⁻¹ * H'
            rw [show p₀ = Polynomial.C (C c⁻¹) * MvPolynomial.finSuccEquiv K m H' from rfl,
              map_mul, hev_eq H']
            simp [ev, ι]
          rw [heval_p₀, Ideal.Quotient.eq_zero_iff_mem]
          exact P₁.mul_mem_left _ hH'_mem
        algebraize [φ.toRingHom]
        have hX0_int : IsIntegral (MvPolynomial (Fin m) K ⧸ P') (Ideal.Quotient.mk P₁ (X 0)) :=
          ⟨pBar, hpBar_monic, hpBar_root⟩
        have hgen_int : ∀ j : Fin (m + 1),
            IsIntegral (MvPolynomial (Fin m) K ⧸ P') (Ideal.Quotient.mk P₁ (X j)) := fun j ↦ by
          cases j using Fin.cases with
          | zero => exact hX0_int
          | succ k =>
            have heq : Ideal.Quotient.mk P₁ (X k.succ) =
                algebraMap (MvPolynomial (Fin m) K ⧸ P') (MvPolynomial (Fin (m + 1)) K ⧸ P₁)
                  (Ideal.Quotient.mk P' (X k)) := by
              change Ideal.Quotient.mk P₁ (X k.succ) = φ (Ideal.Quotient.mk P' (X k))
              rw [hφ_mk]; simp [ι]
            rw [heq]; exact isIntegral_algebraMap
        have hall : ∀ q : MvPolynomial (Fin (m + 1)) K,
            IsIntegral (MvPolynomial (Fin m) K ⧸ P') (Ideal.Quotient.mk P₁ q) := fun q ↦ by
          induction q using MvPolynomial.induction_on with
          | C a =>
            have heq : Ideal.Quotient.mk P₁ (C a) =
                algebraMap _ _ (Ideal.Quotient.mk P' (C a)) := by
              change Ideal.Quotient.mk P₁ (C a) = φ (Ideal.Quotient.mk P' (C a))
              rw [hφ_mk]; simp [ι]
            rw [heq]; exact isIntegral_algebraMap
          | add a b ha hb => rw [map_add]; exact ha.add hb
          | mul_X a j ha =>
            rw [map_mul]; exact ha.mul (hgen_int j)
        intro x; obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x; exact hall q
      have hdim_eq : primeComponentDim P' = primeComponentDim P := by
        algebraize [φ.toRingHom]
        have : Algebra.IsIntegral (MvPolynomial (Fin m) K ⧸ P')
            (MvPolynomial (Fin (m + 1)) K ⧸ P₁) := ⟨hφ_int⟩
        have : FaithfulSMul (MvPolynomial (Fin m) K ⧸ P')
            (MvPolynomial (Fin (m + 1)) K ⧸ P₁) :=
          (faithfulSMul_iff_algebraMap_injective _ _).mpr hφ_inj
        have h1 := TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul
          (R := MvPolynomial (Fin m) K ⧸ P') (S := MvPolynomial (Fin (m + 1)) K ⧸ P₁)
        have h2 : ringKrullDim (MvPolynomial (Fin (m + 1)) K ⧸ P₁) =
            ringKrullDim (MvPolynomial (Fin (m + 1)) K ⧸ P) :=
          ringKrullDim_eq_of_ringEquiv
            (Ideal.quotientEquiv P P₁ (glSub N).toRingEquiv rfl).symm
        rw [ringKrullDim_quotient_eq_primeComponentDim P] at h2
        exact primeComponentDim_eq_of_ringKrullDim_eq (h1.symm.trans h2)
      obtain ⟨M', hM'_inj, hM'_int⟩ := ih P'
      let eN : (MvPolynomial (Fin (m + 1)) K ⧸ P₁) ≃ₐ[K]
          (MvPolynomial (Fin (m + 1)) K ⧸ P) :=
        (Ideal.quotientEquivAlg P P₁ (glSub N) rfl).symm
      let M_block := blockLiftGL M'
      let M := M_block * N⁻¹
      refine ⟨M, ?_⟩
      dsimp only
      let hr := primeComponentDim_le P
      let L : Matrix (Fin (primeComponentDim P)) (Fin (m + 1)) K :=
        Matrix.of fun i j ↦ M.1 (Fin.castLE hr i) j
      have hr' : primeComponentDim P' ≤ m := primeComponentDim_le P'
      let L' : Matrix (Fin (primeComponentDim P')) (Fin m) K :=
        Matrix.of fun i j ↦ M'.1 (Fin.castLE hr' i) j
      have hcast_eq : ∀ i : Fin (primeComponentDim P),
          (Fin.castLE hr i : Fin (m + 1)) =
            Fin.castSucc (Fin.castLE hr' (finCongr hdim_eq.symm i)) := fun i ↦ by
        ext; simp
      have hL_row : ∀ (i : Fin (primeComponentDim P)) (j : Fin (m + 1)),
          L i j = ∑ k : Fin m, L' (finCongr hdim_eq.symm i) k * N⁻¹.1 k.succ j := fun i j ↦ by
        dsimp only [L]
        rw [Matrix.of_apply, hcast_eq i]
        change (M_block.1 * N⁻¹.1) (Fin.castSucc (Fin.castLE hr' (finCongr hdim_eq.symm i))) j = _
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [M_block, blockLiftGL, Matrix.of_apply, Fin.lastCases_castSucc, Fin.cases_zero,
          zero_mul, Fin.cases_succ, zero_add, L']
      let eFin : MvPolynomial (Fin (primeComponentDim P)) K ≃ₐ[K]
          MvPolynomial (Fin (primeComponentDim P')) K :=
        MvPolynomial.renameEquiv K (finCongr hdim_eq.symm)
      have hcomp_eq : linearProj P L =
          (eN.toAlgHom.comp (φ.comp (linearProj P' L'))).comp eFin.toAlgHom := by
        apply MvPolynomial.algHom_ext; intro i
        rw [linearProj_X, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply]
        have heFin_X : eFin.toAlgHom (X i) = X (finCongr hdim_eq.symm i) := by
          simp [eFin]
        rw [heFin_X, linearProj_X]
        have hlin' : φ (Ideal.Quotient.mk P'
            (∑ j : Fin m, C (L' (finCongr hdim_eq.symm i) j) * X j)) =
            Ideal.Quotient.mk P₁ (∑ k : Fin m, C (L' (finCongr hdim_eq.symm i) k) * X k.succ) := by
          rw [hφ_mk]; simp [ι]
        rw [hlin']
        have hrhs : eN.toAlgHom (Ideal.Quotient.mk P₁
            (∑ k : Fin m, C (L' (finCongr hdim_eq.symm i) k) * X k.succ)) =
            Ideal.Quotient.mk P (glSub N⁻¹
              (∑ k : Fin m, C (L' (finCongr hdim_eq.symm i) k) * X k.succ)) := rfl
        rw [hrhs]
        congr 1
        rw [map_sum]
        have hterm : ∀ k : Fin m, glSub N⁻¹ (C (L' (finCongr hdim_eq.symm i) k) *
            X k.succ) =
            ∑ j : Fin (m + 1), C (L' (finCongr hdim_eq.symm i) k * N⁻¹.1 k.succ j) * X j :=
          fun k ↦ by
            rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
              MvPolynomial.algebraMap_eq, glSub_X, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← mul_assoc, ← map_mul]
        rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hL_row i j, map_sum, Finset.sum_mul]
      rw [hcomp_eq]
      refine ⟨eN.injective.comp (hφ_inj.comp (hM'_inj.comp eFin.injective)), ?_⟩
      change ((eN.toAlgHom.toRingHom.comp (φ.toRingHom.comp (linearProj P' L').toRingHom)).comp
        eFin.toAlgHom.toRingHom).IsIntegral
      have heFin_int : eFin.toAlgHom.toRingHom.IsIntegral :=
        RingHom.isIntegral_of_surjective _ eFin.surjective
      have heN_int : eN.toAlgHom.toRingHom.IsIntegral :=
        RingHom.isIntegral_of_surjective _ eN.surjective
      exact heFin_int.trans _ _ (hM'_int.trans _ _ (hφ_int.trans _ _ heN_int))

end LinearNoetherNormalization

section DominantLinearMap

variable {K : Type*} [Field K]

/-- Pulling back a prime ideal `P ⊆ K[X₁, ..., X_n]` along `L : Matrix (Fin r) (Fin n) K`
gives a prime ideal `Q` whose component dimension is at most `primeComponentDim P`. -/
theorem primeComponentDim_comap_linear_le {n r : ℕ}
    (P : Ideal (MvPolynomial (Fin n) K)) [hP : P.IsPrime]
    (L : Matrix (Fin r) (Fin n) K) :
    let ι : MvPolynomial (Fin r) K →ₐ[K] MvPolynomial (Fin n) K :=
      MvPolynomial.aeval fun i : Fin r ↦ ∑ j : Fin n, C (L i j) * X j
    let Q := P.comap ι.toRingHom
    primeComponentDim Q ≤ primeComponentDim P := by
  classical
  dsimp only
  let ι : MvPolynomial (Fin r) K →ₐ[K] MvPolynomial (Fin n) K :=
    MvPolynomial.aeval fun i : Fin r ↦ ∑ j : Fin n, C (L i j) * X j
  let Q := P.comap ι.toRingHom
  have hQ : Q.IsPrime := Ideal.comap_isPrime ι.toRingHom P
  let A_Q := MvPolynomial (Fin r) K ⧸ Q
  let A_P := MvPolynomial (Fin n) K ⧸ P
  let φ : A_Q →ₐ[K] A_P := Ideal.quotientMapₐ P ι le_rfl
  have hφ_inj : Function.Injective φ :=
    Ideal.quotientMap_injective' (I := P) (f := ι.toRingHom) (H := le_rfl) le_rfl
  let F_Q := FractionRing A_Q
  let F_P := FractionRing A_P
  let g : A_Q →ₐ[K] F_P := (IsScalarTower.toAlgHom K A_P F_P).comp φ
  have hg_inj : Function.Injective g :=
    (IsFractionRing.injective A_P F_P).comp hφ_inj
  let f : F_Q →ₐ[K] F_P := IsFractionRing.liftAlgHom hg_inj
  have hf_inj : Function.Injective f := f.toRingHom.injective
  have htr_le : Algebra.trdeg K F_Q ≤ Algebra.trdeg K F_P := trdeg_le_of_injective f hf_inj
  have htr_P : Algebra.trdeg K A_P = Algebra.trdeg K F_P := by
    have : IsDomain A_P := inferInstance
    have : FaithfulSMul A_P F_P :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsFractionRing.injective A_P F_P)
    have : Algebra.IsAlgebraic A_P F_P := IsLocalization.isAlgebraic F_P A_P⁰
    have h := trdeg_add_eq K A_P (A := F_P)
    rw [trdeg_eq_zero (R := A_P) (A := F_P), add_zero] at h
    exact h
  have hlt : Algebra.trdeg K F_P < Cardinal.aleph0 := by
    have : Algebra.FiniteType K A_P :=
      Algebra.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective K P)
    rw [← htr_P]
    exact trdeg_lt_aleph0_of_finiteType (R := K) (S := A_P)
  have hdimQ : ringKrullDim A_Q = (Algebra.trdeg K F_Q).toNat :=
    TauCeti.ringKrullDim_eq_toNat_trdeg_of_isFractionRing K A_Q F_Q
  have hdimP : ringKrullDim A_P = (Algebra.trdeg K F_P).toNat :=
    TauCeti.ringKrullDim_eq_toNat_trdeg_of_isFractionRing K A_P F_P
  change primeComponentDim Q ≤ primeComponentDim P
  rw [primeComponentDim_eq_of_ringKrullDim_eq hdimQ, primeComponentDim_eq_of_ringKrullDim_eq hdimP]
  exact Cardinal.toNat_le_toNat htr_le hlt

private noncomputable def mvPolyMapHom {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) : MvPolynomial σ R →+* MvPolynomial σ S := MvPolynomial.map f

private theorem finrank_and_finite_of_ringEquiv {F L₁ L₂ : Type*}
    [Field F] [Field L₁] [Field L₂] [Algebra F L₁] [Algebra F L₂]
    (e : L₁ ≃+* L₂) (he : ∀ c : F, e (algebraMap F L₁ c) = algebraMap F L₂ c) :
    Module.finrank F L₁ = Module.finrank F L₂ ∧ (Module.Finite F L₁ → Module.Finite F L₂) := by
  let eLin : L₁ ≃ₗ[F] L₂ :=
    { e with map_smul' := fun c x ↦ by simp [Algebra.smul_def, map_mul, he c] }
  exact ⟨eLin.finrank_eq, fun _ ↦ Module.Finite.equiv eLin⟩

private theorem componentDegree_bot_eq_finrank {A : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [Algebra K A] [Algebra.FiniteType K A] {r : ℕ}
    {φ : MvPolynomial (Fin r) K →ₐ[K] A} (hφ : IsComponentwiseDominant φ)
    (hdim : ringKrullDim A = r) (eF : FractionRing (MvPolynomial (Fin r) K) →ₐ[K] FractionRing A)
    (heF : ∀ p, eF (algebraMap _ _ p) = algebraMap A _ (φ p)) :
    let : Algebra (FractionRing (MvPolynomial (Fin r) K)) (FractionRing A) :=
      eF.toRingHom.toAlgebra
    (TauCeti.IsPureDimensional r (PrimeSpectrum A) →
      morphismDegree hφ = Module.finrank (FractionRing (MvPolynomial (Fin r) K)) (FractionRing A)) ∧
    Module.Finite (FractionRing (MvPolynomial (Fin r) K)) (FractionRing A) := by
  classical
  let F_r := FractionRing (MvPolynomial (Fin r) K)
  let F_A := FractionRing A
  let : Algebra F_r F_A := eF.toRingHom.toAlgebra
  have hbot : (⊥ : Ideal A) ∈ minimalPrimes A := by
    rw [IsDomain.minimalPrimes_eq_singleton_bot]; rfl
  have hker : RingHom.ker ((Ideal.Quotient.mk (⊥ : Ideal A)).comp φ.toRingHom) = ⊥ :=
    hφ.ker_eq_bot hbot
  let : Algebra F_r (FractionRing (A ⧸ (⊥ : Ideal A))) :=
    (fractionRingToComponent φ ⊥ hker).toRingHom.toAlgebra
  let eBot : FractionRing (A ⧸ (⊥ : Ideal A)) ≃+* F_A :=
    IsFractionRing.ringEquivOfRingEquiv (RingEquiv.quotientBot A)
  have heBot : ∀ c : F_r, eBot (algebraMap F_r _ c) = algebraMap F_r F_A c := fun c ↦ by
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin r) K) c
    simp only [map_div₀]; congr 1 <;>
    · change eBot (fractionRingToComponent φ ⊥ hker (algebraMap _ F_r _)) =
        eF (algebraMap _ F_r _)
      rw [fractionRingToComponent_algebraMap, heF]
      change IsFractionRing.ringEquivOfRingEquiv (RingEquiv.quotientBot A)
        (algebraMap _ _ _) = algebraMap A F_A _
      rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]; rfl
  obtain ⟨hfin_eq, hfin_imp⟩ := finrank_and_finite_of_ringEquiv eBot heBot
  have hfin_bot : Module.Finite F_r (FractionRing (A ⧸ (⊥ : Ideal A))) := by
    refine finiteDimensional_fractionRing_component φ ⊥ hker ?_
    rwa [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot A)]
  refine ⟨fun hpure ↦ ?_, hfin_imp hfin_bot⟩
  have hsing : (minimalPrimes.finite_of_isNoetherianRing A).toFinset = {⊥} := by
    ext R; simp [IsDomain.minimalPrimes_eq_singleton_bot]
  rw [morphismDegree_eq_sum_minimalPrimes hpure hφ, Finset.sum_coe_sort_eq_attach]
  have hsum : (∑ i ∈ (minimalPrimes.finite_of_isNoetherianRing A).toFinset.attach,
      have hP : i.1 ∈ minimalPrimes A :=
        (minimalPrimes.finite_of_isNoetherianRing A).mem_toFinset.mp i.2
      have : i.1.IsPrime := hP.1.1
      componentDegree φ i.1 (hφ.ker_eq_bot hP)) =
      componentDegree φ ⊥ hker := by
    have hbot_mem : (⟨⊥, hsing ▸ Finset.mem_singleton_self ⊥⟩ :
        ↥(minimalPrimes.finite_of_isNoetherianRing A).toFinset) ∈
        (minimalPrimes.finite_of_isNoetherianRing A).toFinset.attach := Finset.mem_attach _ _
    refine Finset.sum_eq_single_of_mem _ hbot_mem fun R _ hne ↦ absurd (Subtype.ext ?_) hne
    exact Finset.mem_singleton.mp (hsing ▸ R.2)
  rw [hsum, componentDegree_def]
  exact hfin_eq

private theorem trdeg_quotient_fractionRing {m : ℕ} (J : Ideal (MvPolynomial (Fin m) K))
    [J.IsPrime] :
    Algebra.trdeg K (FractionRing (MvPolynomial (Fin m) K ⧸ J)) =
      (primeComponentDim J : Cardinal) := by
  let A_J := MvPolynomial (Fin m) K ⧸ J
  let F_J := FractionRing A_J
  have h := TauCeti.ringKrullDim_eq_toNat_trdeg_of_isFractionRing K A_J F_J
  have hfin : Algebra.trdeg K F_J < Cardinal.aleph0 := by
    have htr_eq : Algebra.trdeg K A_J = Algebra.trdeg K F_J := by
      have : FaithfulSMul A_J F_J :=
        (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsFractionRing.injective A_J F_J)
      have : Algebra.IsAlgebraic A_J F_J := IsLocalization.isAlgebraic F_J A_J⁰
      have h1 := trdeg_add_eq K A_J (A := F_J)
      rwa [trdeg_eq_zero (R := A_J) (A := F_J), add_zero] at h1
    have : Algebra.FiniteType K A_J :=
      Algebra.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective K J)
    rw [← htr_eq]; exact trdeg_lt_aleph0_of_finiteType (R := K) (S := A_J)
  have h_eq : primeComponentDim J = (Algebra.trdeg K F_J).toNat := by
    rw [← primeComponentDim_eq_of_ringKrullDim_eq h]
  rw [h_eq]; exact (Cardinal.cast_toNat_of_lt_aleph0 hfin).symm

private noncomputable def linearComapFracHom {n r : ℕ}
    (P : Ideal (MvPolynomial (Fin n) K)) [P.IsPrime] (L : Matrix (Fin r) (Fin n) K) :
    let ι : MvPolynomial (Fin r) K →ₐ[K] MvPolynomial (Fin n) K :=
      MvPolynomial.aeval fun i : Fin r ↦ ∑ j : Fin n, C (L i j) * X j
    let Q := P.comap ι.toRingHom
    have : Q.IsPrime := Ideal.comap_isPrime ι.toRingHom P
    FractionRing (MvPolynomial (Fin r) K ⧸ Q) →ₐ[K]
      FractionRing (MvPolynomial (Fin n) K ⧸ P) :=
  let ι : MvPolynomial (Fin r) K →ₐ[K] MvPolynomial (Fin n) K :=
    MvPolynomial.aeval fun i : Fin r ↦ ∑ j : Fin n, C (L i j) * X j
  let Q := P.comap ι.toRingHom
  let : Q.IsPrime := Ideal.comap_isPrime ι.toRingHom P
  let A_Q := MvPolynomial (Fin r) K ⧸ Q; let A_P := MvPolynomial (Fin n) K ⧸ P
  let φ : A_Q →ₐ[K] A_P := Ideal.quotientMapₐ P ι le_rfl
  have hφ : Function.Injective φ :=
    Ideal.quotientMap_injective' (I := P) (f := ι.toRingHom) (H := le_rfl) le_rfl
  let emb : A_Q →ₐ[K] FractionRing A_P := (IsScalarTower.toAlgHom K A_P (FractionRing A_P)).comp φ
  have hemb : Function.Injective emb := (IsFractionRing.injective A_P _).comp hφ
  IsFractionRing.liftAlgHom hemb

private theorem linearComapFracHom_mk {n r : ℕ}
    (P : Ideal (MvPolynomial (Fin n) K)) [P.IsPrime] (L : Matrix (Fin r) (Fin n) K)
    (p : MvPolynomial (Fin r) K) :
    let ι : MvPolynomial (Fin r) K →ₐ[K] MvPolynomial (Fin n) K :=
      MvPolynomial.aeval fun i : Fin r ↦ ∑ j : Fin n, C (L i j) * X j
    let Q := P.comap ι.toRingHom
    have : Q.IsPrime := Ideal.comap_isPrime ι.toRingHom P
    linearComapFracHom P L (algebraMap (MvPolynomial (Fin r) K ⧸ Q) _ (Ideal.Quotient.mk Q p)) =
      algebraMap (MvPolynomial (Fin n) K ⧸ P) _ (Ideal.Quotient.mk P (ι p)) := by
  let ι : MvPolynomial (Fin r) K →ₐ[K] MvPolynomial (Fin n) K :=
    MvPolynomial.aeval fun i : Fin r ↦ ∑ j : Fin n, C (L i j) * X j
  let Q := P.comap ι.toRingHom
  let : Q.IsPrime := Ideal.comap_isPrime ι.toRingHom P
  let A_Q := MvPolynomial (Fin r) K ⧸ Q; let A_P := MvPolynomial (Fin n) K ⧸ P
  let φ : A_Q →ₐ[K] A_P := Ideal.quotientMapₐ P ι le_rfl
  have hφ : Function.Injective φ :=
    Ideal.quotientMap_injective' (I := P) (f := ι.toRingHom) (H := le_rfl) le_rfl
  let emb : A_Q →ₐ[K] FractionRing A_P := (IsScalarTower.toAlgHom K A_P (FractionRing A_P)).comp φ
  have hemb : Function.Injective emb := (IsFractionRing.injective A_P _).comp hφ
  change IsFractionRing.lift hemb (algebraMap A_Q _ (Ideal.Quotient.mk Q p)) = _
  rw [IsFractionRing.lift_algebraMap]; rfl

private theorem exists_linear_transcendence_basis {n r : ℕ}
    (P : Ideal (MvPolynomial (Fin n) K)) [hP : P.IsPrime]
    (L : Matrix (Fin r) (Fin n) K) :
    let ι : MvPolynomial (Fin r) K →ₐ[K] MvPolynomial (Fin n) K :=
      MvPolynomial.aeval fun i : Fin r ↦ ∑ j : Fin n, C (L i j) * X j
    let Q := P.comap ι.toRingHom
    let s := primeComponentDim Q; let r₁ := primeComponentDim P
    have : Q.IsPrime := Ideal.comap_isPrime ι.toRingHom P
    s ≤ r₁ ∧ ∃ σ : Fin (r₁ - s) ↪ Fin n,
      let : Algebra (FractionRing (MvPolynomial (Fin r) K ⧸ Q))
          (FractionRing (MvPolynomial (Fin n) K ⧸ P)) :=
        (linearComapFracHom P L).toRingHom.toAlgebra
      AlgebraicIndependent (FractionRing (MvPolynomial (Fin r) K ⧸ Q))
        fun w : Fin (r₁ - s) ↦ algebraMap (MvPolynomial (Fin n) K ⧸ P)
          (FractionRing (MvPolynomial (Fin n) K ⧸ P)) (Ideal.Quotient.mk P (X (σ w))) := by
  classical
  dsimp only
  let ι : MvPolynomial (Fin r) K →ₐ[K] MvPolynomial (Fin n) K :=
    MvPolynomial.aeval fun i : Fin r ↦ ∑ j : Fin n, C (L i j) * X j
  let Q := P.comap ι.toRingHom
  have hQ : Q.IsPrime := Ideal.comap_isPrime ι.toRingHom P
  let s := primeComponentDim Q; let r₁ := primeComponentDim P
  have hs_le : s ≤ r₁ := primeComponentDim_comap_linear_le P L
  let A_Q := MvPolynomial (Fin r) K ⧸ Q; let A_P := MvPolynomial (Fin n) K ⧸ P
  let F_Q := FractionRing A_Q; let F_P := FractionRing A_P
  let fQ : F_Q →ₐ[K] F_P := linearComapFracHom P L
  let : Algebra F_Q F_P := fQ.toRingHom.toAlgebra
  have : IsScalarTower K F_Q F_P := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap K F_P c = fQ (algebraMap K F_Q c); rw [AlgHom.commutes]
  let x : Fin n → F_P := fun j ↦ algebraMap A_P F_P (Ideal.Quotient.mk P (X j))
  have hx_alg : Algebra.IsAlgebraic (Algebra.adjoin F_Q (Set.range x)) F_P := by
    refine ⟨fun z ↦ ?_⟩
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective A_P z
    have hsub : ∀ c : A_P, algebraMap A_P F_P c ∈ Algebra.adjoin F_Q (Set.range x) := fun c ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
      induction p using MvPolynomial.induction_on with
      | C α =>
        change algebraMap A_P F_P (algebraMap K A_P α) ∈ _
        rw [← IsScalarTower.algebraMap_apply K A_P F_P α, IsScalarTower.algebraMap_apply K F_Q F_P]
        exact Subalgebra.algebraMap_mem _ _
      | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
      | mul_X p j hp => rw [map_mul, map_mul]; exact mul_mem hp (Algebra.subset_adjoin ⟨j, rfl⟩)
    rw [div_eq_mul_inv]
    exact ((Algebra.IsAlgebraic.isAlgebraic
      (x := (⟨_, hsub a⟩ : Algebra.adjoin F_Q (Set.range x)))).algebraMap).mul
      ((Algebra.IsAlgebraic.isAlgebraic
        (x := (⟨_, hsub b⟩ : Algebra.adjoin F_Q (Set.range x)))).algebraMap).inv
  obtain ⟨t, _, ht_sub, ht_basis⟩ := exists_isTranscendenceBasis_between (R := F_Q) (A := F_P)
    ∅ (Set.range x) (Set.empty_subset _)
    ((algebraicIndependent_empty_iff F_Q F_P).mpr (algebraMap F_Q F_P).injective)
  have htr_rel : Algebra.trdeg F_Q F_P = ((r₁ - s : ℕ) : Cardinal) := by
    have : FaithfulSMul K F_Q :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap K F_Q).injective
    have : FaithfulSMul F_Q F_P :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap F_Q F_P).injective
    have hadd := trdeg_add_eq K F_Q (A := F_P)
    rw [trdeg_quotient_fractionRing Q, trdeg_quotient_fractionRing P] at hadd
    have hfin : Algebra.trdeg F_Q F_P < Cardinal.aleph0 := by
      by_contra hinf
      have hle : Cardinal.aleph0 ≤ (r₁ : Cardinal) := by
        rw [← hadd]; exact (not_lt.mp hinf).trans le_add_self
      exact not_lt_of_ge hle (Cardinal.natCast_lt_aleph0 (n := r₁))
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hfin
    rw [hm, ← Nat.cast_add, Nat.cast_inj] at hadd
    rw [hm]; congr 1; omega
  have ht_fin : t.Finite := (Set.finite_range x).subset ht_sub
  let : Fintype t := ht_fin.fintype
  have ht_card : ht_fin.toFinset.card = r₁ - s := by
    have hmk := ht_basis.cardinalMk_eq_trdeg
    rw [htr_rel, Cardinal.mk_fintype, Nat.cast_inj] at hmk
    exact (Set.Finite.card_toFinset ht_fin).trans hmk
  let σ_aux : Fin (r₁ - s) ≃ ht_fin.toFinset :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, ht_card])).symm
  choose σFun hσFun using fun k : Fin (r₁ - s) ↦ ht_sub (ht_fin.mem_toFinset.mp (σ_aux k).2)
  let σ : Fin (r₁ - s) ↪ Fin n := ⟨σFun, fun k₁ k₂ h ↦ σ_aux.injective <| Subtype.ext <| by
    rw [← hσFun k₁, ← hσFun k₂, h]⟩
  refine ⟨hs_le, σ, ?_⟩
  have hcomp : x ∘ σ = (fun u : t ↦ u.1) ∘
      (fun k : Fin (r₁ - s) ↦ ⟨(σ_aux k).1, ht_fin.mem_toFinset.mp (σ_aux k).2⟩) :=
    funext hσFun
  rw [show (fun w : Fin (r₁ - s) ↦ algebraMap A_P F_P (Ideal.Quotient.mk P (X (σ w)))) = x ∘ σ
    from rfl, hcomp]
  exact ht_basis.1.comp _ fun k₁ k₂ h ↦
    σ_aux.injective (Subtype.ext (congrArg (Subtype.val : t → F_P) h))

/-- Pulling back a prime ideal `P ⊆ K[X₁, ..., X_n]` along a linear map
`L : Matrix (Fin r) (Fin n) K` preserves the degree upper bound: if `Q = P.comap L*` has
`primeComponentDim Q = s` and `primeComponentDim P = r₁`, then
`affineGeometricDegree Q s ≤ affineGeometricDegree P r₁`. -/
theorem affineGeometricDegree_comap_linear_le [IsAlgClosed K] [CharZero K] {n r : ℕ}
    (P : Ideal (MvPolynomial (Fin n) K)) [hP : P.IsPrime]
    (L : Matrix (Fin r) (Fin n) K) :
    let ι : MvPolynomial (Fin r) K →ₐ[K] MvPolynomial (Fin n) K :=
      MvPolynomial.aeval fun i : Fin r ↦ ∑ j : Fin n, C (L i j) * X j
    let Q := P.comap ι.toRingHom
    affineGeometricDegree Q (primeComponentDim Q) ≤
      affineGeometricDegree P (primeComponentDim P) := by
  classical
  let ι : MvPolynomial (Fin r) K →ₐ[K] MvPolynomial (Fin n) K :=
    MvPolynomial.aeval fun i : Fin r ↦ ∑ j : Fin n, C (L i j) * X j
  let Q := P.comap ι.toRingHom
  have hQ : Q.IsPrime := Ideal.comap_isPrime ι.toRingHom P
  let s := primeComponentDim Q; let r₁ := primeComponentDim P
  change affineGeometricDegree Q s ≤ affineGeometricDegree P r₁
  obtain ⟨hs_le, σ, hind_σ⟩ := exists_linear_transcendence_basis P L
  let k := r₁ - s
  let Z : Matrix (Fin k) (Fin n) K := Matrix.of fun u j ↦ if j = σ u then 1 else 0
  obtain ⟨gQ, hgQ_ne, hgQ_spec⟩ :=
    exists_ne_zero_morphismDegree_linearProj_eq_affineGeometricDegree Q hQ.isRadical
      (isPureDimensional_primeComponentDim Q)
  have hex_MQ : ∃ v : Fin (s * r) → K, eval v gQ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hgQ_ne (MvPolynomial.funext fun v ↦ by rw [hall v, map_zero])
  obtain ⟨vMQ, hvMQ⟩ := hex_MQ
  let MQ : Matrix (Fin s) (Fin r) K := Matrix.of fun i j ↦ vMQ (finProdFinEquiv (i, j))
  have hvMQ_eq : (fun m ↦ MQ (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2) = vMQ := by
    funext m; simp only [MQ, Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]
  obtain ⟨hMQ_dom, hMQ_deg⟩ := hgQ_spec MQ (hvMQ_eq.symm ▸ hvMQ)
  have hr1_eq : r₁ = s + k := (Nat.add_sub_of_le hs_le).symm
  let MP : Matrix (Fin r₁) (Fin n) K := Matrix.of fun u j ↦
    match finSumFinEquiv.symm (finCongr hr1_eq u) with
    | Sum.inl i => (MQ * L) i j
    | Sum.inr w => Z w j
  let A_Q := MvPolynomial (Fin r) K ⧸ Q; let A_P := MvPolynomial (Fin n) K ⧸ P
  let F_Q := FractionRing A_Q; let F_P := FractionRing A_P
  let fQ : F_Q →ₐ[K] F_P := linearComapFracHom P L
  let : Algebra F_Q F_P := fQ.toRingHom.toAlgebra
  have hst_K : IsScalarTower K F_Q F_P := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap K F_P c = fQ (algebraMap K F_Q c); rw [AlgHom.commutes]
  let x_vec : Fin n → F_P := fun j ↦ algebraMap A_P F_P (Ideal.Quotient.mk P (X j))
  have hx_inl : ∀ i : Fin r, fQ (algebraMap A_Q F_Q (Ideal.Quotient.mk Q (X i))) =
      algebraMap A_P F_P (Ideal.Quotient.mk P (∑ j : Fin n, C (L i j) * X j)) := fun i ↦ by
    have h := linearComapFracHom_mk P L (X i)
    dsimp only at h
    simpa only [MvPolynomial.aeval_X] using h
  let eSK : MvPolynomial (Fin r₁) K ≃ₐ[K] MvPolynomial (Fin k) (MvPolynomial (Fin s) K) :=
    (MvPolynomial.renameEquiv K ((finCongr hr1_eq).trans
      (finSumFinEquiv.symm.trans (Equiv.sumComm _ _)))).trans
      (MvPolynomial.sumAlgEquiv K (Fin k) (Fin s))
  let mapQ : MvPolynomial (Fin s) K →ₐ[K] A_Q := linearProj Q MQ
  have hcomp_MP : ∀ p : MvPolynomial (Fin r₁) K,
      algebraMap A_P F_P (linearProj P MP p) =
        MvPolynomial.aeval (fun w ↦ x_vec (σ w))
          (((eSK p).map mapQ.toRingHom).map (algebraMap A_Q F_Q)) := fun p ↦ by
    have hhom : ((MvPolynomial.aeval (fun w ↦ x_vec (σ w))).toRingHom.comp
        ((mvPolyMapHom (algebraMap A_Q F_Q)).comp
          (mvPolyMapHom mapQ.toRingHom))).comp eSK.toRingHom =
        (algebraMap A_P F_P).comp (linearProj P MP).toRingHom := by
      apply MvPolynomial.ringHom_ext (fun α ↦ ?_) (fun u ↦ ?_)
      · change MvPolynomial.aeval (fun w ↦ x_vec (σ w))
            (MvPolynomial.map (algebraMap A_Q F_Q)
              (MvPolynomial.map mapQ.toRingHom (eSK (C α)))) =
          algebraMap A_P F_P (linearProj P MP (C α))
        rw [show eSK (C α) = C (C α) from by
          rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]; rfl]
        rw [MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.aeval_C,
          ← MvPolynomial.algebraMap_eq, ← MvPolynomial.algebraMap_eq]
        change algebraMap F_Q F_P (algebraMap A_Q F_Q (mapQ (algebraMap K _ α))) =
          algebraMap A_P F_P (linearProj P MP (algebraMap K _ α))
        rw [AlgHom.commutes, AlgHom.commutes,
          ← IsScalarTower.algebraMap_apply K A_Q F_Q,
          ← IsScalarTower.algebraMap_apply K F_Q F_P,
          ← IsScalarTower.algebraMap_apply K A_P F_P]
      · cases hs0 : finSumFinEquiv.symm (finCongr hr1_eq u) with
        | inl i =>
          have hex : eSK (X u) = MvPolynomial.C (X i) := by
            simp only [eSK, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
              MvPolynomial.rename_X, Equiv.trans_apply, hs0, Equiv.sumComm_apply, Sum.swap_inl,
              MvPolynomial.sumAlgEquiv_X_inr]
          change MvPolynomial.aeval (fun w ↦ x_vec (σ w))
              (MvPolynomial.map (algebraMap A_Q F_Q)
                (MvPolynomial.map mapQ.toRingHom (eSK (X u)))) =
            algebraMap A_P F_P (linearProj P MP (X u))
          rw [hex, MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.aeval_C]
          change algebraMap F_Q F_P (algebraMap A_Q F_Q (linearProj Q MQ (X i))) =
            algebraMap A_P F_P (linearProj P MP (X u))
          rw [linearProj_X, linearProj_X]
          have hterm : ∀ j : Fin r, fQ (algebraMap A_Q F_Q
              (Ideal.Quotient.mk Q (C (MQ i j) * X j))) =
              algebraMap A_P F_P (Ideal.Quotient.mk P (C (MQ i j) *
                (∑ l : Fin n, C (L j l) * X l))) := fun j ↦ by
            have hC_Q : Ideal.Quotient.mk Q (C (MQ i j)) = algebraMap K A_Q (MQ i j) := by
              rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
            have hC_P : Ideal.Quotient.mk P (C (MQ i j)) = algebraMap K A_P (MQ i j) := by
              rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
            rw [map_mul, map_mul, hC_Q, ← IsScalarTower.algebraMap_apply K A_Q F_Q, map_mul,
              AlgHom.commutes, hx_inl j]
            conv_rhs =>
              rw [map_mul, map_mul, hC_P, ← IsScalarTower.algebraMap_apply K A_P F_P]
          have hmk_sum_Q : Ideal.Quotient.mk Q (∑ j : Fin r, C (MQ i j) * X j) =
              ∑ j : Fin r, Ideal.Quotient.mk Q (C (MQ i j) * X j) := map_sum _ _ _
          rw [hmk_sum_Q, map_sum, map_sum,
            show (algebraMap F_Q F_P : F_Q → F_P) = fQ from rfl]
          simp_rw [hterm]
          rw [← map_sum]
          congr 2
          rw [← map_sum]
          congr 1
          simp only [MP, Matrix.of_apply, hs0, Matrix.mul_apply, map_sum, Finset.sum_mul,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [← mul_assoc, ← map_mul]
        | inr w =>
          have hex : eSK (X u) = X w := by
            simp only [eSK, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
              MvPolynomial.rename_X, Equiv.trans_apply, hs0, Equiv.sumComm_apply, Sum.swap_inr,
              MvPolynomial.sumAlgEquiv_X_inl]
          change MvPolynomial.aeval (fun w ↦ x_vec (σ w))
              (MvPolynomial.map (algebraMap A_Q F_Q)
                (MvPolynomial.map mapQ.toRingHom (eSK (X u)))) =
            algebraMap A_P F_P (linearProj P MP (X u))
          rw [hex, MvPolynomial.map_X, MvPolynomial.map_X, MvPolynomial.aeval_X, linearProj_X]
          simp only [MP, Matrix.of_apply, hs0, x_vec]
          rw [Finset.sum_eq_single (σ w)]
          · simp [Z]
          · intro j _ hj; simp only [Z, Matrix.of_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hj,
              map_zero, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
    exact (DFunLike.congr_fun hhom p).symm
  have hMP_dom : IsComponentwiseDominant (linearProj P MP) := by
    rw [isComponentwiseDominant_iff]; intro R0 hR0
    rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hR0; subst hR0
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]; intro f hf
    have h0 : MvPolynomial.aeval (fun w ↦ x_vec (σ w))
        (((eSK f).map mapQ.toRingHom).map (algebraMap A_Q F_Q)) = 0 := by
      rw [← hcomp_MP f]
      have hf' : linearProj P MP f = 0 :=
        (RingEquiv.quotientBot A_P).symm.injective (by simpa [map_zero] using hf)
      rw [hf', map_zero]
    have hind_eval : ((eSK f).map mapQ.toRingHom).map (algebraMap A_Q F_Q) = 0 :=
      hind_σ.eq_zero_of_aeval_eq_zero _ h0
    have h2 : (eSK f).map mapQ.toRingHom = 0 := MvPolynomial.map_injective _
      (IsFractionRing.injective A_Q F_Q) (by rw [hind_eval, map_zero])
    have hMQ_inj : Function.Injective mapQ := by
      have hbot : (⊥ : Ideal A_Q) ∈ minimalPrimes A_Q := by
        rw [IsDomain.minimalPrimes_eq_singleton_bot]; rfl
      have h' := (isComponentwiseDominant_iff mapQ).mp hMQ_dom ⊥ hbot
      exact Function.Injective.of_comp (f := Ideal.Quotient.mk (⊥ : Ideal A_Q)) h'
    exact eSK.injective ((MvPolynomial.map_injective _ hMQ_inj
      (by simpa [map_zero] using h2)).trans (map_zero eSK).symm)
  let F_s := FractionRing (MvPolynomial (Fin s) K)
  let F_r1 := FractionRing (MvPolynomial (Fin r₁) K)
  have hkerQ_bot : RingHom.ker ((Ideal.Quotient.mk (⊥ : Ideal A_Q)).comp
      (linearProj Q MQ).toRingHom) = ⊥ :=
    hMQ_dom.ker_eq_bot (by rw [IsDomain.minimalPrimes_eq_singleton_bot]; rfl)
  have hkerP_bot : RingHom.ker ((Ideal.Quotient.mk (⊥ : Ideal A_P)).comp
      (linearProj P MP).toRingHom) = ⊥ :=
    hMP_dom.ker_eq_bot (by rw [IsDomain.minimalPrimes_eq_singleton_bot]; rfl)
  have hinjQ : Function.Injective ((IsScalarTower.toAlgHom K A_Q F_Q).comp (linearProj Q MQ)) :=
    (IsFractionRing.injective A_Q F_Q).comp ((RingHom.injective_iff_ker_eq_bot _).mpr <| by
      rw [RingHom.ker_eq_bot_iff_eq_zero]; intro q hq
      exact (RingHom.ker_eq_bot_iff_eq_zero _).mp hkerQ_bot q
        (by change Ideal.Quotient.mk ⊥ (linearProj Q MQ q) = 0; rw [hq, map_zero]))
  have hinjP : Function.Injective ((IsScalarTower.toAlgHom K A_P F_P).comp (linearProj P MP)) :=
    (IsFractionRing.injective A_P F_P).comp ((RingHom.injective_iff_ker_eq_bot _).mpr <| by
      rw [RingHom.ker_eq_bot_iff_eq_zero]; intro q hq
      exact (RingHom.ker_eq_bot_iff_eq_zero _).mp hkerP_bot q
        (by change Ideal.Quotient.mk ⊥ (linearProj P MP q) = 0; rw [hq, map_zero]))
  let emb_sQ : F_s →ₐ[K] F_Q := IsFractionRing.liftAlgHom hinjQ
  let emb_rP : F_r1 →ₐ[K] F_P := IsFractionRing.liftAlgHom hinjP
  let : Algebra F_s F_Q := emb_sQ.toRingHom.toAlgebra
  let : Algebra F_r1 F_P := emb_rP.toRingHom.toAlgebra
  have hQ_info := componentDegree_bot_eq_finrank hMQ_dom
    (ringKrullDim_quotient_eq_primeComponentDim Q) emb_sQ fun p ↦ by
      change IsFractionRing.lift hinjQ (algebraMap (MvPolynomial (Fin s) K) F_s p) = _
      rw [IsFractionRing.lift_algebraMap]; rfl
  have hP_info := componentDegree_bot_eq_finrank hMP_dom
    (ringKrullDim_quotient_eq_primeComponentDim P) emb_rP fun p ↦ by
      change IsFractionRing.lift hinjP (algebraMap (MvPolynomial (Fin r₁) K) F_r1 p) = _
      rw [IsFractionRing.lift_algebraMap]; rfl
  have hdeg_Q : affineGeometricDegree Q s = Module.finrank F_s F_Q := by
    rw [← hMQ_deg]; exact hQ_info.1 (isPureDimensional_primeComponentDim Q)
  have hdeg_P : Module.finrank F_r1 F_P ≤ affineGeometricDegree P r₁ := by
    rw [← hP_info.1 (isPureDimensional_primeComponentDim P)]
    exact morphismDegree_linearProj_le_affineGeometricDegree P hP.isRadical
      (isPureDimensional_primeComponentDim P) MP hMP_dom
  have : Module.Finite F_s F_Q := hQ_info.2
  have : Module.Finite F_r1 F_P := hP_info.2
  let d := Module.finrank F_s F_Q
  let b : Module.Basis (Fin d) F_s F_Q := Module.finBasisOfFinrankEq F_s F_Q rfl
  have hli : LinearIndependent F_r1 (fun i : Fin d ↦ fQ (b i)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc i₀; by_contra hc0
    let num : Fin d → MvPolynomial (Fin r₁) K := fun i ↦
      (IsFractionRing.div_surjective (MvPolynomial (Fin r₁) K) (c i)).choose
    let den : Fin d → MvPolynomial (Fin r₁) K := fun i ↦
      (IsFractionRing.div_surjective (MvPolynomial (Fin r₁) K) (c i)).choose_spec.choose
    have hden_nz : ∀ i, den i ∈ (MvPolynomial (Fin r₁) K)⁰ := fun i ↦
      (IsFractionRing.div_surjective (MvPolynomial (Fin r₁) K) (c i)).choose_spec.choose_spec.1
    have hdiv_eq : ∀ i, c i = algebraMap _ F_r1 (num i) / algebraMap _ F_r1 (den i) := fun i ↦
      (IsFractionRing.div_surjective (MvPolynomial (Fin r₁) K) (c i)).choose_spec.choose_spec.2.symm
    let D : MvPolynomial (Fin r₁) K := ∏ i : Fin d, den i
    let p : Fin d → MvPolynomial (Fin r₁) K := fun i ↦
      num i * ∏ j ∈ Finset.univ.erase i, den j
    have hsum_clear : ∑ i : Fin d, algebraMap A_P F_P (linearProj P MP (p i)) * fQ (b i) = 0 := by
      have hlhs : (emb_rP (algebraMap _ F_r1 D)) * (∑ i : Fin d, c i • fQ (b i)) =
          ∑ i : Fin d, algebraMap A_P F_P (linearProj P MP (p i)) * fQ (b i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        change emb_rP (algebraMap _ F_r1 D) * (emb_rP (c i) * fQ (b i)) = _
        rw [← mul_assoc, ← map_mul, hdiv_eq i]
        have hD_split : D = den i * ∏ j ∈ Finset.univ.erase i, den j :=
          (Finset.mul_prod_erase Finset.univ den (Finset.mem_univ i)).symm
        have hden_ne : algebraMap (MvPolynomial (Fin r₁) K) F_r1 (den i) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective _ F_r1)).mpr
            (nonZeroDivisors.ne_zero (hden_nz i))
        have hfrac : algebraMap _ F_r1 D *
            (algebraMap _ F_r1 (num i) / algebraMap _ F_r1 (den i)) =
            algebraMap _ F_r1 (p i) := by
          rw [hD_split]
          dsimp only [p]
          simp only [map_mul, map_prod]
          field_simp [hden_ne]
        rw [hfrac]; congr 1
        change IsFractionRing.lift hinjP (algebraMap _ F_r1 (p i)) = _
        rw [IsFractionRing.lift_algebraMap]; rfl
      rw [← hlhs]; change emb_rP (algebraMap _ F_r1 D) * ∑ i : Fin d, c i • fQ (b i) = 0
      rw [hc, mul_zero]
    let S : Finset (Fin k →₀ ℕ) := Finset.univ.biUnion fun i : Fin d ↦ (eSK (p i)).support
    let G : MvPolynomial (Fin k) F_Q :=
      ∑ m ∈ S, MvPolynomial.monomial m
        (∑ i : Fin d, emb_sQ (algebraMap (MvPolynomial (Fin s) K) F_s
          ((eSK (p i)).coeff m)) * b i)
    have haev_G : MvPolynomial.aeval (fun w ↦ x_vec (σ w)) G = 0 := by
      rw [← hsum_clear]
      have hG_eq : MvPolynomial.aeval (fun w ↦ x_vec (σ w)) G =
          ∑ i : Fin d, MvPolynomial.aeval (fun w ↦ x_vec (σ w))
            (((eSK (p i)).map mapQ.toRingHom).map (algebraMap A_Q F_Q)) * fQ (b i) := by
        simp only [G, map_sum, MvPolynomial.aeval_monomial, Finsupp.prod]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hpi_sum : (((eSK (p i)).map mapQ.toRingHom).map (algebraMap A_Q F_Q)) =
            ∑ m ∈ S, MvPolynomial.monomial m
              (algebraMap A_Q F_Q (mapQ ((eSK (p i)).coeff m))) := by
          ext m; rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
          simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
          split_ifs with hm
          · rfl
          · have hm0 : (eSK (p i)).coeff m = 0 := by
              by_contra hne
              exact hm (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
                MvPolynomial.mem_support_iff.mpr hne⟩)
            rw [hm0, map_zero, map_zero]
        rw [hpi_sum, map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [MvPolynomial.aeval_monomial, Finsupp.prod, map_mul]
        have heq_coeff : emb_sQ (algebraMap (MvPolynomial (Fin s) K) F_s ((eSK (p i)).coeff m)) =
            algebraMap A_Q F_Q (mapQ ((eSK (p i)).coeff m)) := by
          change IsFractionRing.lift hinjQ (algebraMap _ F_s _) = _
          rw [IsFractionRing.lift_algebraMap]; rfl
        rw [heq_coeff, map_mul, show (algebraMap F_Q F_P : F_Q → F_P) = fQ from rfl]
        ring
      rw [hG_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hcomp_MP (p i)]
    have hG0 : G = 0 := hind_σ.eq_zero_of_aeval_eq_zero G haev_G
    have hp_zero : p i₀ = 0 := by
      apply eSK.injective; rw [map_zero]; apply MvPolynomial.ext; intro m
      rw [show (0 : MvPolynomial (Fin k) (MvPolynomial (Fin s) K)).coeff m = 0 from rfl]
      by_cases hm : m ∈ S
      · have hmG : G.coeff m = 0 := by
          rw [hG0]; rfl
        have hcoeff_m : G.coeff m =
            ∑ i : Fin d, (algebraMap (MvPolynomial (Fin s) K) F_s
              ((eSK (p i)).coeff m)) • b i := by
          simp only [G, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
          rw [Finset.sum_eq_single m]
          · simp [Algebra.smul_def]; rfl
          · intro m' _ hm'; exact ite_eq_right_iff.mpr fun h ↦ absurd h hm'
          · intro h; exact absurd hm h
        rw [hcoeff_m] at hmG
        have hli_b := Fintype.linearIndependent_iff.mp b.linearIndependent
          (fun i ↦ algebraMap (MvPolynomial (Fin s) K) F_s ((eSK (p i)).coeff m)) hmG i₀
        exact (IsFractionRing.injective (MvPolynomial (Fin s) K) F_s)
          (by simpa [map_zero] using hli_b)
      · by_contra hne
        exact hm (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _,
          MvPolynomial.mem_support_iff.mpr hne⟩)
    have hc_num : num i₀ = 0 := by
      have hprod_ne : ∏ j ∈ Finset.univ.erase i₀, den j ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ nonZeroDivisors.ne_zero (hden_nz j)
      exact (mul_eq_zero.mp hp_zero).resolve_right hprod_ne
    exact hc0 (by rw [hdiv_eq i₀, hc_num, map_zero, zero_div])
  have hle_rank : d ≤ Module.finrank F_r1 F_P := by
    simpa [Fintype.card_fin] using hli.fintype_card_le_finrank
  rw [hdeg_Q]; exact hle_rank.trans hdeg_P

end DominantLinearMap

end PaperLib.AlgebraicGeometry.AffineSpace
