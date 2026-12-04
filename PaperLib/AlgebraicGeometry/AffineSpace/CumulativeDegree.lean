/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.AffineSpace.GeometricDegree
public import TauCeti.RingTheory.MvPolynomial.ZariskiClosure

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneIntersection
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Cumulative Affine Degree, Hypersurface Degree, and Coprime Complete Intersections

This module extends Heintz's pure-dimensional `affineGeometricDegree` to arbitrary affine ideals
and subsets of `K^n` (`affineCumulativeDegree`, `affineSetDegree`), and over an algebraically
closed field of characteristic zero establishes the projection-hypersurface degree bound, exact
hypersurface degree formulas, pure codimension-one squarefree defining equations, and the
codimension-two coprime Bézout bound, unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions
* `PaperLib.AlgebraicGeometry.AffineSpace.primeComponentDim`, `affineCumulativeDegree`,
  `affineSetDegree`, `affineSetDim`.

## Main results
* `PaperLib.AlgebraicGeometry.AffineSpace.affineCumulativeDegree_eq_sum_minimalPrimes`,
  `affineSetDegree_union_le`, `totalDegree_le_affineGeometricDegree_of_comap_eq_span`,
  `affineGeometricDegree_span_singleton_irreducible`,
  `affineSetDegree_zeroLocus_span_singleton_le`,
  `affineSetDegree_zeroLocus_span_singleton_eq_of_squarefree`,
  `exists_squarefree_zeroLocus_of_pure_codim_one`, `affineSetDegree_zeroLocus_pair_le_mul`.

## References
* J. Heintz, *Definability and fast quantifier elimination in algebraically closed fields*
  (1983), Theoretical Computer Science 24(3), 239--277.
* W. Fulton, *Intersection Theory* (1998), 2nd ed., Springer, doi:10.1007/978-1-4612-1700-8.
* D. Eisenbud, *Commutative Algebra* (1995), GTM 150, Springer, doi:10.1007/978-1-4612-5350-1.
-/

public section

open MvPolynomial Ideal
open scoped nonZeroDivisors

namespace PaperLib.AlgebraicGeometry.AffineSpace

section CumulativeDegree
variable {K : Type*} [Field K]

/-- Intrinsic dimension of `K[X₁, ..., X_n] ⧸ P`, extracted as a natural number. -/
noncomputable def primeComponentDim {n : ℕ} (P : Ideal (MvPolynomial (Fin n) K)) : ℕ :=
  ENat.toNat ((ringKrullDim (MvPolynomial (Fin n) K ⧸ P)).unbotD 0)

/-- Definitional unfolding of `primeComponentDim`. -/
theorem primeComponentDim_def {n : ℕ} (P : Ideal (MvPolynomial (Fin n) K)) :
    primeComponentDim P = ENat.toNat ((ringKrullDim (MvPolynomial (Fin n) K ⧸ P)).unbotD 0) := by
  rfl

/-- If `ringKrullDim (K[X] ⧸ P) = r` for `r : ℕ`, then `primeComponentDim P = r`. -/
theorem primeComponentDim_eq_of_ringKrullDim_eq {n r : ℕ} {P : Ideal (MvPolynomial (Fin n) K)}
    (h : ringKrullDim (MvPolynomial (Fin n) K ⧸ P) = r) : primeComponentDim P = r := by
  rw [primeComponentDim_def, h]; rfl

/-- For any prime ideal `P ⊆ K[X₁, ..., X_n]`, `ringKrullDim (K[X] ⧸ P) = primeComponentDim P`. -/
theorem ringKrullDim_quotient_eq_primeComponentDim {n : ℕ}
    (P : Ideal (MvPolynomial (Fin n) K)) [P.IsPrime] :
    ringKrullDim (MvPolynomial (Fin n) K ⧸ P) = primeComponentDim P := by
  have h := TauCeti.ringKrullDim_eq_toNat_trdeg K (MvPolynomial (Fin n) K ⧸ P)
  rw [primeComponentDim_eq_of_ringKrullDim_eq h]; exact h

/-- `primeComponentDim P` never exceeds the ambient dimension `n`. -/
theorem primeComponentDim_le {n : ℕ} (P : Ideal (MvPolynomial (Fin n) K)) :
    primeComponentDim P ≤ n := by
  have hle : ringKrullDim (MvPolynomial (Fin n) K ⧸ P) ≤ (n : WithBot ℕ∞) :=
    (ringKrullDim_quotient_le P).trans <| by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
        zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [primeComponentDim_def]
  cases h : ringKrullDim (MvPolynomial (Fin n) K ⧸ P) with
  | bot => simp
  | coe a =>
    rw [h] at hle; have ha := WithBot.coe_le_coe.mp hle
    cases a with
    | top => exact absurd (top_le_iff.mp ha) (ENat.natCast_ne_top n)
    | coe m => simpa using ENat.natCast_le_natCast.mp ha

/-- For a prime ideal `P ⊆ K[X₁, ..., X_n]`, `P.height + primeComponentDim P = n` in `ℕ∞`. -/
theorem height_add_primeComponentDim {n : ℕ} (P : Ideal (MvPolynomial (Fin n) K)) [P.IsPrime] :
    P.height + primeComponentDim P = n := by
  have h := Ideal.height_add_ringKrullDim_quotient_of_finiteType (k := K) P
  rw [ringKrullDim_quotient_eq_primeComponentDim,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  exact WithBot.coe_injective (by simpa using h)

private theorem primeComponentDim_eq_sub_of_height_eq {n h : ℕ}
    (P : Ideal (MvPolynomial (Fin n) K)) [P.IsPrime] (hht : P.height = h) :
    primeComponentDim P = n - h := by
  have hsum := height_add_primeComponentDim P; rw [hht] at hsum
  have heq := ENat.natCast_inj.mp (by simpa using hsum :
    ((h + primeComponentDim P : ℕ) : ℕ∞) = (n : ℕ∞))
  omega

/-- For any prime `P ⊆ K[X₁, ..., X_n]`, `Spec (K[X] ⧸ P)` is pure `primeComponentDim P`-dim. -/
theorem isPureDimensional_primeComponentDim {n : ℕ}
    (P : Ideal (MvPolynomial (Fin n) K)) [P.IsPrime] :
    TauCeti.IsPureDimensional (primeComponentDim P)
      (PrimeSpectrum (MvPolynomial (Fin n) K ⧸ P)) := by
  rw [TauCeti.isPureDimensional_primeSpectrum_iff]; intro Q hQ
  rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hQ; subst hQ
  rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _)]
  exact ringKrullDim_quotient_eq_primeComponentDim P

/-- Cumulative affine degree of `I ⊆ K[X₁, ..., X_n]`, summing component geometric degrees. -/
noncomputable def affineCumulativeDegree {n : ℕ} (I : Ideal (MvPolynomial (Fin n) K)) : ℕ :=
  ∑ P ∈ (minimalPrimes.finite_of_isNoetherianRing (MvPolynomial (Fin n) K ⧸ I)).toFinset,
    affineGeometricDegree (P.comap (Ideal.Quotient.mk I))
      (primeComponentDim (P.comap (Ideal.Quotient.mk I)))

/-- Definitional unfolding of `affineCumulativeDegree`. -/
theorem affineCumulativeDegree_def {n : ℕ} (I : Ideal (MvPolynomial (Fin n) K)) :
    affineCumulativeDegree I =
      ∑ P ∈ (minimalPrimes.finite_of_isNoetherianRing (MvPolynomial (Fin n) K ⧸ I)).toFinset,
        affineGeometricDegree (P.comap (Ideal.Quotient.mk I))
          (primeComponentDim (P.comap (Ideal.Quotient.mk I))) := by rfl

private theorem minimalPrimes_radical_eq {R : Type*} [CommSemiring R] (I : Ideal R) :
    I.radical.minimalPrimes = I.minimalPrimes := by
  ext P; constructor <;> rintro ⟨⟨hP, hle⟩, hmin⟩
  · exact ⟨⟨hP, Ideal.le_radical.trans hle⟩, fun Q ⟨hQ, hIQ⟩ ↦ hmin ⟨hQ, hQ.radical_le_iff.mpr hIQ⟩⟩
  · exact ⟨⟨hP, hP.radical_le_iff.mpr hle⟩, fun Q ⟨hQ, hIQ⟩ ↦ hmin ⟨hQ, Ideal.le_radical.trans hIQ⟩⟩

private theorem comap_mem_minimalPrimes_iff {R : Type*} [CommRing R] (I : Ideal R)
    (Q : Ideal (R ⧸ I)) :
    Q.comap (Ideal.Quotient.mk I) ∈ I.minimalPrimes ↔ Q ∈ minimalPrimes (R ⧸ I) := by
  have hI_le : I ≤ Q.comap (Ideal.Quotient.mk I) := fun x hx ↦ by
    change Ideal.Quotient.mk I x ∈ Q; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact Q.zero_mem
  constructor
  · intro hQ; have : (Q.comap (Ideal.Quotient.mk I)).IsPrime := hQ.1.1
    have hQprime : Q.IsPrime := by
      rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Q]
      exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rw [Ideal.mk_ker]; exact hI_le)
    refine ⟨⟨hQprime, bot_le⟩, fun R' ⟨hR'p, _⟩ hR'le ↦ ?_⟩
    have : R'.IsPrime := hR'p
    have hR'I : I ≤ R'.comap (Ideal.Quotient.mk I) := fun x hx ↦ by
      change Ideal.Quotient.mk I x ∈ R'
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact R'.zero_mem
    have hle := hQ.2 ⟨Ideal.comap_isPrime _ R', hR'I⟩ (Ideal.comap_mono hR'le)
    intro a ha; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a; exact hle ha
  · intro hQ; have : Q.IsPrime := hQ.1.1
    refine ⟨⟨Ideal.comap_isPrime _ Q, hI_le⟩, fun P ⟨hPp, hIP⟩ hPle ↦ ?_⟩
    have : P.IsPrime := hPp
    have hPprime : (P.map (Ideal.Quotient.mk I)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hIP)
    have hQle := hQ.2 ⟨hPprime, bot_le⟩ (Ideal.map_le_iff_le_comap.mpr hPle)
    intro x hx; rw [← Ideal.comap_map_mk hIP]; exact hQle hx

/-- `affineCumulativeDegree I` equals the sum over `P ∈ I.minimalPrimes`. -/
theorem affineCumulativeDegree_eq_sum_minimalPrimes {n : ℕ} (I : Ideal (MvPolynomial (Fin n) K)) :
    affineCumulativeDegree I =
      ∑ P ∈ I.finite_minimalPrimes_of_isNoetherianRing.toFinset,
        affineGeometricDegree P (primeComponentDim P) := by
  classical
  rw [affineCumulativeDegree_def]
  refine Finset.sum_bij (fun Q _ ↦ Q.comap (Ideal.Quotient.mk I))
    (fun Q hQ ↦ ?_) (fun Q₁ _ Q₂ _ h ↦ ?_) (fun P hP ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Set.Finite.mem_toFinset, comap_mem_minimalPrimes_iff]
    exact (minimalPrimes.finite_of_isNoetherianRing _).mem_toFinset.mp hQ
  · rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Q₁,
      ← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Q₂, h]
  · have hPm := I.finite_minimalPrimes_of_isNoetherianRing.mem_toFinset.mp hP
    refine ⟨P.map (Ideal.Quotient.mk I), ?_, Ideal.comap_map_mk hPm.1.2⟩
    rw [Set.Finite.mem_toFinset, ← comap_mem_minimalPrimes_iff, Ideal.comap_map_mk hPm.1.2]
    exact hPm

@[simp] theorem affineCumulativeDegree_top {n : ℕ} :
    affineCumulativeDegree (⊤ : Ideal (MvPolynomial (Fin n) K)) = 0 := by
  rw [affineCumulativeDegree_eq_sum_minimalPrimes]
  convert Finset.sum_empty; ext P; simp [Ideal.minimalPrimes_top]

@[simp] theorem affineCumulativeDegree_radical {n : ℕ} (I : Ideal (MvPolynomial (Fin n) K)) :
    affineCumulativeDegree I.radical = affineCumulativeDegree I := by
  rw [affineCumulativeDegree_eq_sum_minimalPrimes, affineCumulativeDegree_eq_sum_minimalPrimes]
  congr 1; ext P; simp only [Set.Finite.mem_toFinset, minimalPrimes_radical_eq]

/-- For a prime `P`, `affineCumulativeDegree P = affineGeometricDegree P (primeComponentDim P)`. -/
theorem affineCumulativeDegree_of_isPrime {n : ℕ}
    (P : Ideal (MvPolynomial (Fin n) K)) [hP : P.IsPrime] :
    affineCumulativeDegree P = affineGeometricDegree P (primeComponentDim P) := by
  rw [affineCumulativeDegree_eq_sum_minimalPrimes]
  have hmem := P.finite_minimalPrimes_of_isNoetherianRing.mem_toFinset.mpr
    ⟨⟨hP, le_rfl⟩, fun _ ⟨_, hPQ⟩ _ ↦ hPQ⟩
  rw [Finset.sum_eq_single P]
  · intro Q hQ hQP; have hQm := P.finite_minimalPrimes_of_isNoetherianRing.mem_toFinset.mp hQ
    exact absurd (le_antisymm (hQm.2 ⟨hP, le_rfl⟩ hQm.1.2) hQm.1.2) hQP
  · exact fun h ↦ absurd hmem h

end CumulativeDegree

/-- Cumulative degree of a subset `X ⊆ K^n`, defined via `MvPolynomial.vanishingIdeal K X`. -/
noncomputable def affineSetDegree (K : Type*) [Field K] {n : ℕ} (X : Set (Fin n → K)) : ℕ :=
  affineCumulativeDegree (MvPolynomial.vanishingIdeal K X)

/-- Definitional unfolding of `affineSetDegree`. -/
theorem affineSetDegree_def (K : Type*) [Field K] {n : ℕ} (X : Set (Fin n → K)) :
    affineSetDegree K X = affineCumulativeDegree (MvPolynomial.vanishingIdeal K X) := by rfl

@[simp] theorem affineSetDegree_empty (K : Type*) [Field K] {n : ℕ} :
    affineSetDegree K (∅ : Set (Fin n → K)) = 0 := by
  rw [affineSetDegree_def, MvPolynomial.vanishingIdeal_empty, affineCumulativeDegree_top]

@[simp] theorem affineSetDegree_zariskiClosure (K : Type*) [Field K] {n : ℕ}
    (X : Set (Fin n → K)) :
    affineSetDegree K (MvPolynomial.zariskiClosure K X) = affineSetDegree K X := by
  rw [affineSetDegree_def, affineSetDegree_def, MvPolynomial.vanishingIdeal_zariskiClosure]

/-- Krull dimension of `X ⊆ K^n`, defined as `ringKrullDim (K[X] ⧸ vanishingIdeal K X)`. -/
noncomputable def affineSetDim (K : Type*) [Field K] {n : ℕ}
    (X : Set (Fin n → K)) : WithBot ℕ∞ :=
  ringKrullDim (MvPolynomial (Fin n) K ⧸ MvPolynomial.vanishingIdeal K X)

/-- Definitional unfolding of `affineSetDim`. -/
theorem affineSetDim_def (K : Type*) [Field K] {n : ℕ} (X : Set (Fin n → K)) :
    affineSetDim K X =
      ringKrullDim (MvPolynomial (Fin n) K ⧸ MvPolynomial.vanishingIdeal K X) := by rfl

@[simp] theorem affineSetDim_empty (K : Type*) [Field K] {n : ℕ} :
    affineSetDim K (∅ : Set (Fin n → K)) = ⊥ := by
  rw [affineSetDim_def, MvPolynomial.vanishingIdeal_empty]
  have : Subsingleton (MvPolynomial (Fin n) K ⧸ (⊤ : Ideal (MvPolynomial (Fin n) K))) :=
    Ideal.Quotient.subsingleton_iff.mpr rfl
  exact ringKrullDim_eq_bot_of_subsingleton

@[simp] theorem affineSetDim_zariskiClosure (K : Type*) [Field K] {n : ℕ}
    (X : Set (Fin n → K)) :
    affineSetDim K (MvPolynomial.zariskiClosure K X) = affineSetDim K X := by
  rw [affineSetDim_def, affineSetDim_def, MvPolynomial.vanishingIdeal_zariskiClosure]

section VarietyComponents
variable {K : Type*} [Field K]

/-! ### Pure-Dimensional Agreement, Irreducible Component Decomposition & Union Bound -/

/-- On a pure `r`-dimensional radical ideal `I`, `affineCumulativeDegree` agrees with
`affineGeometricDegree`. -/
theorem affineCumulativeDegree_eq_affineGeometricDegree_of_isPureDimensional {n r : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (hI : I.IsRadical)
    (hpure : TauCeti.IsPureDimensional r (PrimeSpectrum (MvPolynomial (Fin n) K ⧸ I))) :
    affineCumulativeDegree I = affineGeometricDegree I r := by
  rw [affineCumulativeDegree_def, affineGeometricDegree_eq_sum_minimalPrimes I hI hpure]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  have hPm := (minimalPrimes.finite_of_isNoetherianRing _).mem_toFinset.mp hP
  have : P.IsPrime := hPm.1.1
  have hdim : ringKrullDim (MvPolynomial (Fin n) K ⧸ P.comap (Ideal.Quotient.mk I)) = r := by
    have heq := @ringKrullDim_eq_of_ringEquiv ((MvPolynomial (Fin n) K ⧸ I) ⧸ P)
      (MvPolynomial (Fin n) K ⧸ P.comap (Ideal.Quotient.mk I))
      (Ideal.Quotient.commRing P).toCommSemiring _ (doubleQuotComapEquiv I P).toRingEquiv
    rw [← heq]
    exact TauCeti.isPureDimensional_primeSpectrum_iff.mp hpure P hPm
  rw [primeComponentDim_eq_of_ringKrullDim_eq hdim]

/-- Every affine zero locus `V(I)` is the finite union of `V(P)` over `P ∈ I.minimalPrimes`. -/
theorem zeroLocus_eq_biUnion_minimalPrimes {n : ℕ} (I : Ideal (MvPolynomial (Fin n) K)) :
    MvPolynomial.zeroLocus K I =
      ⋃ P ∈ I.finite_minimalPrimes_of_isNoetherianRing.toFinset, MvPolynomial.zeroLocus K P := by
  ext x; simp only [Set.mem_iUnion, Set.Finite.mem_toFinset]; constructor
  · intro hx
    have hIle : I ≤ pointVanishingIdeal x := fun p hp ↦
      (mem_pointVanishingIdeal_iff x p).mpr (by simpa [MvPolynomial.aeval_eq_eval] using hx p hp)
    obtain ⟨P, hPm, hPx⟩ := Ideal.exists_minimalPrimes_le hIle
    exact ⟨P, hPm, fun p hp ↦ by
      simpa [MvPolynomial.aeval_eq_eval] using (mem_pointVanishingIdeal_iff x p).mp (hPx hp)⟩
  · rintro ⟨P, hPm, hxP⟩; exact MvPolynomial.zeroLocus_anti_mono hPm.1.2 hxP

/-- Every Zariski-closed `X ⊆ K^n` is the union of `V(P)` over minimal primes of
`vanishingIdeal K X`. -/
theorem eq_biUnion_zeroLocus_minimalPrimes_of_isClosed {n : ℕ} {X : Set (Fin n → K)}
    (hX : (MvPolynomial.zariskiClosure K).IsClosed X) :
    X = ⋃ P ∈ (MvPolynomial.vanishingIdeal K X).finite_minimalPrimes_of_isNoetherianRing.toFinset,
      MvPolynomial.zeroLocus K P := by
  have hXeq : X = MvPolynomial.zeroLocus K (MvPolynomial.vanishingIdeal K X) := by
    rw [← MvPolynomial.zariskiClosure_apply]; exact hX.closure_eq.symm
  conv_lhs => rw [hXeq]
  exact zeroLocus_eq_biUnion_minimalPrimes (MvPolynomial.vanishingIdeal K X)

/-- Over `[IsAlgClosed K]`, `affineSetDegree K (zeroLocus K I) = affineCumulativeDegree I`. -/
theorem affineSetDegree_zeroLocus [IsAlgClosed K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) :
    affineSetDegree K (MvPolynomial.zeroLocus K I) = affineCumulativeDegree I := by
  rw [affineSetDegree_def, MvPolynomial.vanishingIdeal_zeroLocus_eq_radical,
    affineCumulativeDegree_radical]

/-- Over `[IsAlgClosed K]`, `affineSetDim K (zeroLocus K I) = ringKrullDim (K[X] ⧸ I)`. -/
theorem affineSetDim_zeroLocus [IsAlgClosed K] {n : ℕ} (I : Ideal (MvPolynomial (Fin n) K)) :
    affineSetDim K (MvPolynomial.zeroLocus K I) =
      ringKrullDim (MvPolynomial (Fin n) K ⧸ I) := by
  rw [affineSetDim_def, MvPolynomial.vanishingIdeal_zeroLocus_eq_radical,
    ringKrullDim_quotient, ringKrullDim_quotient, PrimeSpectrum.zeroLocus_radical]

/-- `affineSetDegree K X` sums `affineSetDegree K (zeroLocus K P)` over minimal primes. -/
theorem affineSetDegree_eq_sum_minimalPrimes [IsAlgClosed K] {n : ℕ} (X : Set (Fin n → K)) :
    affineSetDegree K X =
      ∑ P ∈ (MvPolynomial.vanishingIdeal K X).finite_minimalPrimes_of_isNoetherianRing.toFinset,
        affineSetDegree K (MvPolynomial.zeroLocus K P) := by
  rw [affineSetDegree_def, affineCumulativeDegree_eq_sum_minimalPrimes]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  have hPm :=
    (MvPolynomial.vanishingIdeal K X).finite_minimalPrimes_of_isNoetherianRing.mem_toFinset.mp hP
  have : P.IsPrime := hPm.1.1
  rw [affineSetDegree_zeroLocus, affineCumulativeDegree_of_isPrime]

/-- For any prime `P ⊆ K[X₁, ..., X_n]` (`[IsAlgClosed K] [CharZero K]`),
`0 < affineGeometricDegree P (primeComponentDim P)`. -/
theorem affineGeometricDegree_pos_of_isPrime [IsAlgClosed K] [CharZero K] {n : ℕ}
    (P : Ideal (MvPolynomial (Fin n) K)) [hP : P.IsPrime] :
    0 < affineGeometricDegree P (primeComponentDim P) := by
  classical
  have hrad := hP.isRadical; have hpure := isPureDimensional_primeComponentDim P
  obtain ⟨g, hg, hgspec⟩ :=
    exists_ne_zero_morphismDegree_linearProj_eq_affineGeometricDegree P hrad hpure
  have hexL : ∃ v : Fin (primeComponentDim P * n) → K, eval v g ≠ 0 := by
    by_contra hall; push Not at hall
    exact hg (MvPolynomial.funext fun v ↦ by rw [hall v, map_zero])
  obtain ⟨v, hv⟩ := hexL
  let L : Matrix (Fin (primeComponentDim P)) (Fin n) K :=
    Matrix.of fun i j ↦ v (finProdFinEquiv (i, j))
  have hv_eq : (fun m ↦ L (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2) = v := by
    funext m; simp only [L, Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]
  obtain ⟨hL, hdeg⟩ := hgspec L (hv_eq.symm ▸ hv)
  have : IsReduced (MvPolynomial (Fin n) K ⧸ P) := (Ideal.isRadical_iff_quotient_reduced P).mp hrad
  rw [← hdeg, morphismDegree_eq_sum_minimalPrimes hpure hL]
  have hbot : (⊥ : Ideal (MvPolynomial (Fin n) K ⧸ P)) ∈
      minimalPrimes (MvPolynomial (Fin n) K ⧸ P) := by
    rw [IsDomain.minimalPrimes_eq_singleton_bot]; rfl
  let finP := minimalPrimes.finite_of_isNoetherianRing (MvPolynomial (Fin n) K ⧸ P)
  refine (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ (⟨⊥, finP.mem_toFinset.mpr hbot⟩ : finP.toFinset))).trans_lt' ?_
  have hker := hL.ker_eq_bot hbot
  change 0 < componentDegree (linearProj P L) (⊥ : Ideal (MvPolynomial (Fin n) K ⧸ P)) hker
  rw [componentDegree_def]
  let : Algebra (FractionRing (MvPolynomial (Fin (primeComponentDim P)) K))
      (FractionRing ((MvPolynomial (Fin n) K ⧸ P) ⧸ (⊥ : Ideal _))) :=
    (fractionRingToComponent (linearProj P L) ⊥ hker).toRingHom.toAlgebra
  have : Module.Finite (FractionRing (MvPolynomial (Fin (primeComponentDim P)) K))
      (FractionRing ((MvPolynomial (Fin n) K ⧸ P) ⧸ (⊥ : Ideal _))) :=
    finiteDimensional_fractionRing_component (linearProj P L) ⊥ hker
      (TauCeti.isPureDimensional_primeSpectrum_iff.mp hpure ⊥ hbot)
  exact Module.finrank_pos

/-- Every irreducible affine component `V(P)` (`P` prime) has strictly positive degree. -/
theorem affineSetDegree_zeroLocus_pos_of_isPrime [IsAlgClosed K] [CharZero K] {n : ℕ}
    (P : Ideal (MvPolynomial (Fin n) K)) [P.IsPrime] :
    0 < affineSetDegree K (MvPolynomial.zeroLocus K P) := by
  rw [affineSetDegree_zeroLocus, affineCumulativeDegree_of_isPrime]
  exact affineGeometricDegree_pos_of_isPrime P

/-- `affineSetDim K X` equals the `Finset.sup` of component dimensions over minimal primes. -/
theorem affineSetDim_eq_sup_minimalPrimes [IsAlgClosed K] {n : ℕ} (X : Set (Fin n → K)) :
    affineSetDim K X =
      (MvPolynomial.vanishingIdeal K X).finite_minimalPrimes_of_isNoetherianRing.toFinset.sup
        (fun P ↦ affineSetDim K (MvPolynomial.zeroLocus K P)) := by
  classical
  let I := MvPolynomial.vanishingIdeal K X
  let s := I.finite_minimalPrimes_of_isNoetherianRing.toFinset
  apply le_antisymm
  · rw [affineSetDim_def]
    by_cases htop : I = ⊤
    · have : Subsingleton (MvPolynomial (Fin n) K ⧸ I) := Ideal.Quotient.subsingleton_iff.mpr htop
      rw [ringKrullDim_eq_bot_of_subsingleton]; exact bot_le
    · rw [ringKrullDim_quotient]; refine iSup_le fun c ↦ ?_
      obtain ⟨P, hPm, hP_le⟩ := Ideal.exists_minimalPrimes_le (c 0).2
      have hPs : P ∈ s := I.finite_minimalPrimes_of_isNoetherianRing.mem_toFinset.mpr hPm
      refine le_trans ?_
        (Finset.le_sup (f := fun Q ↦ affineSetDim K (MvPolynomial.zeroLocus K Q)) hPs)
      rw [affineSetDim_zeroLocus, ringKrullDim_quotient]
      exact le_iSup
        (fun d : LTSeries (PrimeSpectrum.zeroLocus (P : Set (MvPolynomial (Fin n) K))) ↦
          (d.length : WithBot ℕ∞))
        ⟨c.length, fun k ↦ ⟨(c k).1, hP_le.trans (c.monotone (Fin.zero_le k))⟩, c.step⟩
  · refine Finset.sup_le fun P hP ↦ ?_
    have hPm := I.finite_minimalPrimes_of_isNoetherianRing.mem_toFinset.mp hP
    rw [affineSetDim_zeroLocus, affineSetDim_def]
    exact ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hPm.1.2)

/-- For nonempty `X ⊆ K^n`, `affineSetDim K X` equals `Finset.sup'` over minimal primes. -/
theorem affineSetDim_eq_sup'_minimalPrimes [IsAlgClosed K] {n : ℕ}
    {X : Set (Fin n → K)} (hX : X.Nonempty) :
    ∃ hne : (MvPolynomial.vanishingIdeal K X
        ).finite_minimalPrimes_of_isNoetherianRing.toFinset.Nonempty,
      affineSetDim K X =
        (MvPolynomial.vanishingIdeal K X).finite_minimalPrimes_of_isNoetherianRing.toFinset.sup'
          hne (fun P ↦ affineSetDim K (MvPolynomial.zeroLocus K P)) := by
  obtain ⟨x, hx⟩ := hX
  have hle : MvPolynomial.vanishingIdeal K X ≤ pointVanishingIdeal x := fun p hp ↦
    (mem_pointVanishingIdeal_iff x p).mpr
      (by simpa [MvPolynomial.aeval_eq_eval] using MvPolynomial.mem_vanishingIdeal_iff.mp hp x hx)
  obtain ⟨P, hPm, _⟩ := Ideal.exists_minimalPrimes_le hle
  let finI := (MvPolynomial.vanishingIdeal K X).finite_minimalPrimes_of_isNoetherianRing
  have hne : finI.toFinset.Nonempty := ⟨P, finI.mem_toFinset.mpr hPm⟩
  exact ⟨hne, by rw [affineSetDim_eq_sup_minimalPrimes, ← Finset.sup'_eq_sup]⟩

/-- Subadditivity of `affineCumulativeDegree` under intersection of ideals. -/
theorem affineCumulativeDegree_inf_le {n : ℕ} (I J : Ideal (MvPolynomial (Fin n) K)) :
    affineCumulativeDegree (I ⊓ J) ≤ affineCumulativeDegree I + affineCumulativeDegree J := by
  classical
  rw [affineCumulativeDegree_eq_sum_minimalPrimes, affineCumulativeDegree_eq_sum_minimalPrimes,
    affineCumulativeDegree_eq_sum_minimalPrimes]
  set sI := I.finite_minimalPrimes_of_isNoetherianRing.toFinset
  set sJ := J.finite_minimalPrimes_of_isNoetherianRing.toFinset
  set sIJ := (I ⊓ J).finite_minimalPrimes_of_isNoetherianRing.toFinset
  have hsub : sIJ ⊆ sI ∪ sJ := fun P hP ↦ by
    have hPm := (I ⊓ J).finite_minimalPrimes_of_isNoetherianRing.mem_toFinset.mp hP
    have hPp : P.IsPrime := hPm.1.1
    rcases hPp.mul_le.mp (Ideal.mul_le_inf.trans hPm.1.2) with hIP | hJP
    · obtain ⟨Q, hQm, hQP⟩ := Ideal.exists_minimalPrimes_le hIP
      have hQP_eq : P = Q := le_antisymm (hPm.2 ⟨hQm.1.1, inf_le_left.trans hQm.1.2⟩ hQP) hQP
      subst hQP_eq; exact Finset.mem_union_left _
        (I.finite_minimalPrimes_of_isNoetherianRing.mem_toFinset.mpr hQm)
    · obtain ⟨Q, hQm, hQP⟩ := Ideal.exists_minimalPrimes_le hJP
      have hQP_eq : P = Q := le_antisymm (hPm.2 ⟨hQm.1.1, inf_le_right.trans hQm.1.2⟩ hQP) hQP
      subst hQP_eq; exact Finset.mem_union_right _
        (J.finite_minimalPrimes_of_isNoetherianRing.mem_toFinset.mpr hQm)
  have h := Finset.sum_union_inter (s₁ := sI) (s₂ := sJ)
    (f := fun P ↦ affineGeometricDegree P (primeComponentDim P))
  exact (Finset.sum_le_sum_of_subset hsub).trans (by omega)

/-- Subadditivity of `affineSetDegree` under union of subsets of `K^n`. -/
theorem affineSetDegree_union_le {n : ℕ} (X Y : Set (Fin n → K)) :
    affineSetDegree K (X ∪ Y) ≤ affineSetDegree K X + affineSetDegree K Y := by
  have hvan : MvPolynomial.vanishingIdeal K (X ∪ Y) =
      MvPolynomial.vanishingIdeal K X ⊓ MvPolynomial.vanishingIdeal K Y := by
    ext p; simp only [MvPolynomial.mem_vanishingIdeal_iff, Set.mem_union, Submodule.mem_inf]
    exact ⟨fun h ↦ ⟨fun x hx ↦ h x (Or.inl hx), fun y hy ↦ h y (Or.inr hy)⟩,
      fun ⟨hx, hy⟩ z hz ↦ hz.elim (hx z) (hy z)⟩
  rw [affineSetDegree_def, affineSetDegree_def, affineSetDegree_def, hvan]
  exact affineCumulativeDegree_inf_le _ _

/-! ### Finite Zero Loci, Affine Subspace Pullbacks & Projection-Hypersurface Degree Bound -/

private theorem nat_sSup_le {S : Set ℕ} {B : ℕ} (h : ∀ d ∈ S, d ≤ B) : sSup S ≤ B := by
  by_cases hS : S.Nonempty
  · exact csSup_le hS h
  · rw [Set.not_nonempty_iff_eq_empty.mp hS]; simp

private theorem zeroLocus_radical_eq {n : ℕ} (I : Ideal (MvPolynomial (Fin n) K)) :
    MvPolynomial.zeroLocus K I.radical = MvPolynomial.zeroLocus K I := by
  ext x; simp only [MvPolynomial.mem_zeroLocus_iff]
  exact ⟨fun h p hp ↦ h p (Ideal.le_radical hp),
    fun h p ⟨m, hm⟩ ↦ eq_zero_of_pow_eq_zero (by rw [← map_pow]; exact h _ hm)⟩

private theorem isMaximal_and_height_eq_of_zeroLocus_finite [IsAlgClosed K] {n : ℕ}
    (P : Ideal (MvPolynomial (Fin n) K)) [hP : P.IsPrime]
    (hfin : (MvPolynomial.zeroLocus K P).Finite) :
    P.IsMaximal ∧ P.height = n ∧ ∃ z : Fin n → K, P = pointVanishingIdeal z := by
  classical
  let S : Finset (Fin n → K) := hfin.toFinset
  have hns : MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K P) = P :=
    MvPolynomial.IsPrime.vanishingIdeal_zeroLocus P
  have hP_eq : P = S.inf pointVanishingIdeal := by
    rw [Finset.inf_eq_iInf]; ext p; rw [← hns]
    simp only [S, MvPolynomial.mem_vanishingIdeal_iff, Ideal.mem_iInf, Set.Finite.mem_toFinset,
      mem_pointVanishingIdeal_iff, MvPolynomial.aeval_eq_eval]
  obtain ⟨z, _, hzP⟩ := hP.inf_le'.mp (le_of_eq hP_eq.symm)
  have hPz := ((pointVanishingIdeal_isMaximal z).eq_of_le hP.ne_top hzP).symm
  have hmax : P.IsMaximal := hPz ▸ pointVanishingIdeal_isMaximal z
  have hht : P.height = n := by
    have : P.IsMaximal := hmax
    rw [MvPolynomial.height_eq_natCard_of_isMaximal (k := K) P]
    simp [Nat.card_eq_fintype_card, Fintype.card_fin]
  exact ⟨hmax, hht, z, hPz⟩

private theorem exists_minimalPrime_height_eq_of_zeroLocus_finite [IsAlgClosed K] {n : ℕ}
    {I : Ideal (MvPolynomial (Fin n) K)} {x₀ : Fin n → K}
    (hx₀ : x₀ ∈ MvPolynomial.zeroLocus K I) (hfin : (MvPolynomial.zeroLocus K I).Finite) :
    ∃ P ∈ I.minimalPrimes, P.height = n ∧ P = pointVanishingIdeal x₀ := by
  have hle : I ≤ pointVanishingIdeal x₀ := fun p hp ↦
    (mem_pointVanishingIdeal_iff x₀ p).mpr (by simpa [MvPolynomial.aeval_eq_eval] using hx₀ p hp)
  obtain ⟨P, hPm, hPx₀⟩ := Ideal.exists_minimalPrimes_le hle
  have : P.IsPrime := hPm.1.1
  obtain ⟨hPmax, hPht, _, _⟩ := isMaximal_and_height_eq_of_zeroLocus_finite P
    (hfin.subset (MvPolynomial.zeroLocus_anti_mono hPm.1.2))
  exact ⟨P, hPm, hPht, hPmax.eq_of_le (pointVanishingIdeal_isMaximal x₀).ne_top hPx₀⟩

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

private theorem totalDegree_C_add_linear_le_one {τ : Type*} [Fintype τ] (c : K) (w : τ → K) :
    (C c + ∑ i : τ, C (w i) * X i : MvPolynomial τ K).totalDegree ≤ 1 :=
  (MvPolynomial.totalDegree_add _ _).trans <| max_le (by simp) <|
    totalDegree_sum_le Finset.univ _ fun _ _ ↦ (MvPolynomial.totalDegree_mul _ _).trans (by simp)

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

private theorem totalDegree_glSub {m : ℕ} (M : Matrix.GeneralLinearGroup (Fin m) K)
    (f : MvPolynomial (Fin m) K) : (glSub M f).totalDegree = f.totalDegree := by
  have hle : ∀ (N : Matrix.GeneralLinearGroup (Fin m) K) (p : MvPolynomial (Fin m) K),
      (glSub N p).totalDegree ≤ p.totalDegree := fun N p ↦
    totalDegree_aeval_le_of_forall_le_one _
      (fun j ↦ by simpa using totalDegree_C_add_linear_le_one 0 (N.1 j)) p
  exact le_antisymm (hle M f) (by simpa [glSub_inv_apply] using hle M⁻¹ (glSub M f))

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

private theorem finSuccEquiv_rename_succ {R : Type*} [CommSemiring R] {r : ℕ}
    (g : MvPolynomial (Fin r) R) :
    MvPolynomial.finSuccEquiv R r (MvPolynomial.rename Fin.succ g) = Polynomial.C g := by
  induction g using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]; rfl
  | add g₁ g₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, Polynomial.C_add]
  | mul_X g₁ k h₁ =>
    rw [map_mul, map_mul, h₁, MvPolynomial.rename_X, MvPolynomial.finSuccEquiv_X_succ,
      Polynomial.C_mul]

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

/-- **Projection-Hypersurface Degree Bound**: if `P ⊆ K[X₁, ..., X_n]` is prime of dimension `r`
and the pullback of `P` along `A : Matrix (Fin (r + 1)) (Fin n) K` is generated by an irreducible
polynomial `H`, then `H.totalDegree ≤ affineGeometricDegree P r`. -/
theorem totalDegree_le_affineGeometricDegree_of_comap_eq_span [IsAlgClosed K] [CharZero K]
    {n r : ℕ} (P : Ideal (MvPolynomial (Fin n) K)) [hP : P.IsPrime]
    (hdim : primeComponentDim P = r) (A : Matrix (Fin (r + 1)) (Fin n) K)
    {H : MvPolynomial (Fin (r + 1)) K} (hH : Irreducible H)
    (hcomap : P.comap (MvPolynomial.aeval
        (fun i : Fin (r + 1) ↦ ∑ j : Fin n, C (A i j) * X j)).toRingHom = Ideal.span {H}) :
    H.totalDegree ≤ affineGeometricDegree P r := by
  classical
  let D := H.totalDegree
  by_cases hD0 : D = 0
  · rw [show H.totalDegree = 0 from hD0]; exact Nat.zero_le _
  obtain ⟨N, hc_ne⟩ := coeff_single_zero_glSub (rfl : H.totalDegree = D) (Nat.pos_of_ne_zero hD0)
  let H' := glSub N H
  have hH'_deg : H'.totalDegree = D := totalDegree_glSub N H
  have hH'_irr : Irreducible H' := (MulEquiv.irreducible_iff (glSub N).toMulEquiv).mpr hH
  let φ : MvPolynomial (Fin (r + 1)) K →ₐ[K] MvPolynomial (Fin n) K :=
    MvPolynomial.aeval fun i : Fin (r + 1) ↦ ∑ j : Fin n, C (A i j) * X j
  let A' : Matrix (Fin (r + 1)) (Fin n) K := N⁻¹.1 * A
  let φ' : MvPolynomial (Fin (r + 1)) K →ₐ[K] MvPolynomial (Fin n) K :=
    MvPolynomial.aeval fun i : Fin (r + 1) ↦ ∑ j : Fin n, C (A' i j) * X j
  have hφ'_eq : φ' = φ.comp (glSub N⁻¹).toAlgHom := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [φ', φ, A', glSub, AlgEquiv.ofAlgHom_apply, matSub, AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom, MvPolynomial.aeval_X, map_sum, map_mul, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hH'_mem_P : φ' H' ∈ P := by
    rw [hφ'_eq, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, glSub_inv_apply,
      (glSub N).symm_apply_apply H]
    have : H ∈ P.comap φ.toRingHom := by rw [hcomap]; exact Ideal.mem_span_singleton_self H
    exact this
  have hcomap' : ∀ q : MvPolynomial (Fin (r + 1)) K, φ' q ∈ P ↔ H' ∣ q := fun q ↦ by
    rw [hφ'_eq, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    change glSub N⁻¹ q ∈ P.comap φ.toRingHom ↔ H' ∣ q
    rw [hcomap, Ideal.mem_span_singleton]
    refine ⟨fun ⟨w, hw⟩ ↦ ⟨glSub N w, ?_⟩, fun ⟨w, hw⟩ ↦ ⟨glSub N⁻¹ w, ?_⟩⟩
    · have h1 := congrArg (glSub N) hw
      rwa [glSub_inv_apply, (glSub N).apply_symm_apply q, map_mul] at h1
    · rw [hw, map_mul]; congr 1; rw [glSub_inv_apply, (glSub N).symm_apply_apply H]
  let c := H'.coeff (Finsupp.single 0 D); have hc_ne' : c ≠ 0 := hc_ne
  let e := MvPolynomial.finSuccEquiv K r
  let p₀ : Polynomial (MvPolynomial (Fin r) K) := Polynomial.C (C c⁻¹) * e H'
  obtain ⟨hp₀_monic, hp₀_deg⟩ := monic_finSuccEquiv_of_coeff_single_zero hH'_deg hc_ne
  have hu : IsUnit (Polynomial.C (C c⁻¹) : Polynomial (MvPolynomial (Fin r) K)) :=
    ⟨⟨Polynomial.C (C c⁻¹), Polynomial.C (C c),
      by rw [← Polynomial.C_mul, ← map_mul, inv_mul_cancel₀ hc_ne', map_one, Polynomial.C_1],
      by rw [← Polynomial.C_mul, ← map_mul, mul_inv_cancel₀ hc_ne', map_one, Polynomial.C_1]⟩, rfl⟩
  have hp₀_irr : Irreducible p₀ :=
    (associated_unit_mul_left (e H') _ hu).symm.irreducible
      ((MulEquiv.irreducible_iff e.toMulEquiv).mpr hH'_irr)
  let F_base := FractionRing (MvPolynomial (Fin r) K)
  let q₀ : Polynomial F_base := p₀.map (algebraMap (MvPolynomial (Fin r) K) F_base)
  have hq₀_monic : q₀.Monic := hp₀_monic.map _
  have hq₀_deg : q₀.natDegree = D := (hp₀_monic.natDegree_map _).trans hp₀_deg
  have hq₀_irr : Irreducible q₀ :=
    (hp₀_monic.irreducible_iff_irreducible_map_fraction_map (K := F_base)).mp hp₀_irr
  let L : Matrix (Fin r) (Fin n) K := Matrix.of fun k j ↦ A' k.succ j
  have hL_comm : ∀ g : MvPolynomial (Fin r) K,
      linearProj P L g = Ideal.Quotient.mk P (φ' (MvPolynomial.rename Fin.succ g)) := fun g ↦ by
    have hhom : linearProj P L =
        ((Ideal.Quotient.mkₐ K P).comp φ').comp (MvPolynomial.rename Fin.succ) := by
      ext k; simp [linearProj_X, φ', L]
    exact DFunLike.congr_fun hhom g
  have hL_dom : IsComponentwiseDominant (linearProj P L) := by
    rw [isComponentwiseDominant_iff]; intro Q hQ
    rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hQ; subst hQ
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]; intro g hg
    have hg0 : linearProj P L g = 0 := Ideal.mem_bot.mp (Ideal.Quotient.eq_zero_iff_mem.mp hg)
    rw [hL_comm g, Ideal.Quotient.eq_zero_iff_mem, hcomap'] at hg0; obtain ⟨w, hw⟩ := hg0
    have hdvd : p₀ ∣ Polynomial.C g := by
      refine ⟨Polynomial.C (C c) * e w, ?_⟩
      have hunit1 : (Polynomial.C (C c⁻¹) * Polynomial.C (C c) :
          Polynomial (MvPolynomial (Fin r) K)) = 1 := by
        rw [← Polynomial.C_mul, ← map_mul, inv_mul_cancel₀ hc_ne', map_one, Polynomial.C_1]
      calc Polynomial.C g = e (MvPolynomial.rename Fin.succ g) := (finSuccEquiv_rename_succ g).symm
        _ = e H' * e w := by rw [hw, map_mul]
        _ = (Polynomial.C (C c⁻¹) * Polynomial.C (C c)) * (e H' * e w) := by rw [hunit1, one_mul]
        _ = p₀ * (Polynomial.C (C c) * e w) := by simp [p₀]; ring
    by_contra hg_ne
    have hle := Polynomial.natDegree_le_of_dvd hdvd (Polynomial.C_ne_zero.mpr hg_ne)
    rw [hp₀_deg, Polynomial.natDegree_C] at hle; omega
  have hrad := hP.isRadical
  have hpure : TauCeti.IsPureDimensional r (PrimeSpectrum (MvPolynomial (Fin n) K ⧸ P)) :=
    hdim ▸ isPureDimensional_primeComponentDim P
  have : IsReduced (MvPolynomial (Fin n) K ⧸ P) := (Ideal.isRadical_iff_quotient_reduced P).mp hrad
  have hbound : morphismDegree hL_dom ≤ affineGeometricDegree P r :=
    morphismDegree_linearProj_le_affineGeometricDegree P hrad hpure L hL_dom
  rw [morphismDegree_eq_sum_minimalPrimes hpure hL_dom] at hbound
  have hbot : (⊥ : Ideal (MvPolynomial (Fin n) K ⧸ P)) ∈
      minimalPrimes (MvPolynomial (Fin n) K ⧸ P) := by
    rw [IsDomain.minimalPrimes_eq_singleton_bot]; rfl
  let finP := minimalPrimes.finite_of_isNoetherianRing (MvPolynomial (Fin n) K ⧸ P)
  have hcomp_le : componentDegree (linearProj P L) ⊥ (hL_dom.ker_eq_bot hbot) ≤
      affineGeometricDegree P r :=
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (⟨⊥, finP.mem_toFinset.mpr hbot⟩ : finP.toFinset))).trans hbound
  rw [componentDegree_def] at hcomp_le
  let B := (MvPolynomial (Fin n) K ⧸ P) ⧸ (⊥ : Ideal (MvPolynomial (Fin n) K ⧸ P))
  let E₂ := FractionRing B; have hker := hL_dom.ker_eq_bot hbot
  let : Algebra F_base E₂ := (fractionRingToComponent (linearProj P L) ⊥ hker).toRingHom.toAlgebra
  have : Module.Finite F_base E₂ :=
    finiteDimensional_fractionRing_component (linearProj P L) ⊥ hker
      (TauCeti.isPureDimensional_primeSpectrum_iff.mp hpure ⊥ hbot)
  let mkB : MvPolynomial (Fin n) K →ₐ[K] E₂ :=
    (IsScalarTower.toAlgHom K B E₂).comp
      ((Ideal.Quotient.mkₐ K (⊥ : Ideal _)).comp (Ideal.Quotient.mkₐ K P))
  let β : E₂ := mkB (φ' (X 0))
  have hψ_eq : ∀ g : MvPolynomial (Fin r) K,
      algebraMap F_base E₂ (algebraMap (MvPolynomial (Fin r) K) F_base g) =
        mkB (φ' (MvPolynomial.rename Fin.succ g)) := fun g ↦ by
    change fractionRingToComponent (linearProj P L) ⊥ hker (algebraMap _ F_base g) = _
    rw [fractionRingToComponent_algebraMap, hL_comm g]; rfl
  have haeval_zero : Polynomial.aeval β q₀ = 0 := by
    let evHom : Polynomial (MvPolynomial (Fin r) K) →+* E₂ :=
      Polynomial.eval₂RingHom (mkB.toRingHom.comp
        (φ'.toRingHom.comp (MvPolynomial.rename Fin.succ).toRingHom)) β
    have hev_e : ∀ f : MvPolynomial (Fin (r + 1)) K, evHom (e f) = mkB (φ' f) := fun f ↦ by
      have hhom : evHom.comp e.toAlgHom.toRingHom = mkB.toRingHom.comp φ'.toRingHom := by
        apply MvPolynomial.ringHom_ext (fun a ↦ ?_) (fun i ↦ ?_)
        · change evHom (e (C a)) = mkB (φ' (C a))
          have heC : e (C a) = Polynomial.C (C a) := by
            rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]; rfl
          rw [heC]; simp [evHom]
        · cases i using Fin.cases with
          | zero =>
            change evHom (MvPolynomial.finSuccEquiv K r (X 0)) = mkB (φ' (X 0))
            rw [MvPolynomial.finSuccEquiv_X_zero]; simp [evHom, β]
          | succ k =>
            change evHom (MvPolynomial.finSuccEquiv K r (X k.succ)) = mkB (φ' (X k.succ))
            rw [MvPolynomial.finSuccEquiv_X_succ]; simp [evHom]
      exact DFunLike.congr_fun hhom f
    have hB0 : mkB (φ' H') = 0 := by
      change (IsScalarTower.toAlgHom K B E₂)
        (Ideal.Quotient.mk (⊥ : Ideal _) (Ideal.Quotient.mk P (φ' H'))) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hH'_mem_P, map_zero, map_zero]
    have hhom_eq : (algebraMap F_base E₂).comp (algebraMap (MvPolynomial (Fin r) K) F_base) =
        mkB.toRingHom.comp (φ'.toRingHom.comp (MvPolynomial.rename Fin.succ).toRingHom) :=
      RingHom.ext hψ_eq
    have haeval_eq : Polynomial.aeval β q₀ = evHom p₀ := by
      simp only [q₀, Polynomial.aeval_def, Polynomial.eval₂_map, hhom_eq]; rfl
    rw [haeval_eq]; change evHom (Polynomial.C (C c⁻¹) * e H') = 0
    rw [map_mul, hev_e H', hB0, mul_zero]
  have hmin : q₀ = minpoly F_base β :=
    minpoly.eq_of_irreducible_of_monic hq₀_irr haeval_zero hq₀_monic
  have hli : LinearIndependent F_base (fun i : Fin D ↦ β ^ (i : ℕ)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    let rPoly : Polynomial F_base := ∑ j : Fin D, Polynomial.C (g j) * Polynomial.X ^ (j : ℕ)
    have hr_aeval : Polynomial.aeval β rPoly = 0 := by
      simp only [rPoly, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        Algebra.smul_def] at hg ⊢; exact hg
    have hdvd : q₀ ∣ rPoly := hmin ▸ minpoly.dvd F_base β hr_aeval
    have hr0 : rPoly = 0 := by
      by_contra hr_ne
      have hlt : rPoly.natDegree < D := by
        refine (Polynomial.natDegree_sum_le_of_forall_le (s := Finset.univ) _
          (n := D - 1) fun j _ ↦ ?_).trans_lt (by omega)
        exact (Polynomial.natDegree_C_mul_X_pow_le (g j) (j : ℕ)).trans (by omega)
      have hle := Polynomial.natDegree_le_of_dvd hdvd hr_ne; rw [hq₀_deg] at hle; omega
    have hc0 : rPoly.coeff (i : ℕ) = 0 := by rw [hr0, Polynomial.coeff_zero]
    rw [poly_coeff_finset_sum, Finset.sum_eq_single i] at hc0
    · simpa using hc0
    · intro j _ hji; rw [Polynomial.coeff_C_mul_X_pow]
      exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hji
    · intro hi; exact absurd (Finset.mem_univ i) hi
  exact (by simpa using hli.fintype_card_le_finrank : D ≤ Module.finrank F_base E₂).trans hcomp_le

private theorem exists_affine_subspace_pullback {n r : ℕ}
    (L : Matrix (Fin r) (Fin n) K) (y : Fin r → K) {x₀ : Fin n → K} (hx₀ : L.mulVec x₀ = y) :
    ∃ (k : ℕ) (affMap : (Fin k → K) → (Fin n → K))
      (affPull : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin k) K),
      n - r ≤ k ∧ affMap 0 = x₀ ∧ Function.Injective affMap ∧
      Set.range affMap = {x : Fin n → K | L.mulVec x = y} ∧
      (∀ (t : Fin k → K) (f : MvPolynomial (Fin n) K), eval t (affPull f) = eval (affMap t) f) ∧
      (∀ f : MvPolynomial (Fin n) K, (affPull f).totalDegree ≤ f.totalDegree) := by
  classical
  have hk_ge : n - r ≤ Module.finrank K (LinearMap.ker L.mulVecLin) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L.mulVecLin
    have hdom : Module.finrank K (Fin n → K) = n := Module.finrank_fin_fun K
    have hran : Module.finrank K (LinearMap.range L.mulVecLin) ≤ r :=
      (Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun K])
    omega
  let kerL := LinearMap.ker L.mulVecLin; let k := Module.finrank K kerL
  let b : Module.Basis (Fin k) K kerL := Module.finBasis K kerL
  let affMap : (Fin k → K) → (Fin n → K) := fun t ↦ x₀ + ∑ i : Fin k, t i • (b i).1
  let affPull : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin k) K :=
    MvPolynomial.aeval fun j : Fin n ↦ C (x₀ j) + ∑ i : Fin k, C ((b i).1 j) * X i
  refine ⟨k, affMap, affPull, hk_ge, by simp [affMap], ?_, ?_, ?_, ?_⟩
  · intro t₁ t₂ h
    have hsub : (∑ i : Fin k, t₁ i • (b i) : kerL) = ∑ i : Fin k, t₂ i • (b i) :=
      Subtype.ext (by simpa [affMap, Submodule.coe_sum, Submodule.coe_smul] using add_left_cancel h)
    exact b.equivFun.symm.injective (by simpa [Module.Basis.equivFun_symm_apply] using hsub)
  · ext x; constructor
    · rintro ⟨t, rfl⟩; change L.mulVecLin (x₀ + ∑ i : Fin k, t i • (b i).1) = y
      rw [map_add, map_sum, Finset.sum_eq_zero fun i _ ↦ by
        rw [map_smul, LinearMap.mem_ker.mp (b i).2, smul_zero], add_zero]; exact hx₀
    · intro hx
      have hmem : x - x₀ ∈ kerL := by
        rw [LinearMap.mem_ker]; change L.mulVec (x - x₀) = 0
        rw [Matrix.mulVec_sub, hx, hx₀, sub_self]
      refine ⟨fun i ↦ b.repr ⟨x - x₀, hmem⟩ i, ?_⟩
      have hval := congrArg Subtype.val (b.sum_repr ⟨x - x₀, hmem⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at hval; simp [affMap, hval]
  · intro t f
    have hhom : (MvPolynomial.aeval t).comp affPull = MvPolynomial.aeval (affMap t) := by
      ext j; simp [affPull, affMap, mul_comm]
    simpa [MvPolynomial.aeval_eq_eval] using DFunLike.congr_fun hhom f
  · exact fun f ↦ totalDegree_aeval_le_of_forall_le_one _
      (fun j ↦ totalDegree_C_add_linear_le_one _ _) f

private theorem exists_affine_subspace_finite_pullback [IsAlgClosed K] {n r : ℕ}
    {s : Set (MvPolynomial (Fin n) K)} (hs : s.Finite)
    (L : Matrix (Fin r) (Fin n) K) (y : Fin r → K)
    (hfin : (MvPolynomial.zeroLocus K (Ideal.span s) ∩ {x | L.mulVec x = y}).Finite)
    (hne : (MvPolynomial.zeroLocus K (Ideal.span s) ∩ {x | L.mulVec x = y}).Nonempty) :
    ∃ (k : ℕ) (affPull : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin k) K),
      n - r ≤ k ∧ k ≤ s.ncard ∧
      (MvPolynomial.zeroLocus K (Ideal.span (affPull '' s))).Finite ∧
      (MvPolynomial.zeroLocus K (Ideal.span s) ∩ {x | L.mulVec x = y}).ncard =
        (MvPolynomial.zeroLocus K (Ideal.span (affPull '' s))).ncard ∧
      (∀ f : MvPolynomial (Fin n) K, (affPull f).totalDegree ≤ f.totalDegree) := by
  obtain ⟨x₀, hx₀S, hx₀L⟩ := hne
  obtain ⟨k, affMap, affPull, hk_ge, haff0, haff_inj, haff_range, haff_eval, haff_deg⟩ :=
    exists_affine_subspace_pullback L y hx₀L
  have hpre : affMap ⁻¹' (MvPolynomial.zeroLocus K (Ideal.span s) ∩ {x | L.mulVec x = y}) =
      MvPolynomial.zeroLocus K (Ideal.span (affPull '' s)) := by
    ext t; have htL : L.mulVec (affMap t) = y := by
      have : affMap t ∈ Set.range affMap := ⟨t, rfl⟩; rwa [haff_range] at this
    simp [htL, MvPolynomial.zeroLocus_span, MvPolynomial.aeval_eq_eval, haff_eval]
  have h0_mem : (0 : Fin k → K) ∈ MvPolynomial.zeroLocus K (Ideal.span (affPull '' s)) := by
    rw [← hpre]; exact ⟨haff0.symm ▸ hx₀S, haff0.symm ▸ hx₀L⟩
  have hg_fin : (MvPolynomial.zeroLocus K (Ideal.span (affPull '' s))).Finite := by
    rw [← hpre]; exact hfin.preimage haff_inj.injOn
  obtain ⟨Q, hQm, hQht, _⟩ := exists_minimalPrime_height_eq_of_zeroLocus_finite h0_mem hg_fin
  have hQle : Q.height ≤ s.ncard :=
    (Ideal.height_le_ncard_of_mem_minimalPrimes_span (hs.image affPull) hQm).trans
      (by exact_mod_cast Set.ncard_image_le hs)
  rw [hQht] at hQle
  have hS_img : affMap '' MvPolynomial.zeroLocus K (Ideal.span (affPull '' s)) =
      MvPolynomial.zeroLocus K (Ideal.span s) ∩ {x | L.mulVec x = y} := by
    rw [← hpre, Set.image_preimage_eq_iff, haff_range]; exact Set.inter_subset_right
  exact ⟨k, affPull, hk_ge, by exact_mod_cast hQle, hg_fin,
    by rw [← hS_img, haff_inj.injOn.ncard_image], haff_deg⟩

/-! ### Hypersurfaces & Pure Codimension-One Varieties -/

private theorem height_eq_one_of_irreducible {n : ℕ} {F : MvPolynomial (Fin n) K}
    (hF : Irreducible F) : (Ideal.span {F}).IsPrime ∧ (Ideal.span {F}).height = 1 := by
  have hP := (Ideal.span_singleton_prime hF.ne_zero).mpr
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hF)
  have : (Ideal.span {F}).IsPrime := hP
  have hmin : Ideal.span {F} ∈ (Ideal.span ({F} : Set (MvPolynomial (Fin n) K))).minimalPrimes :=
    ⟨⟨hP, le_rfl⟩, fun _ ⟨_, hle⟩ _ ↦ hle⟩
  have hle1 : (Ideal.span {F}).height ≤ 1 := by
    simpa using Ideal.height_le_ncard_of_mem_minimalPrimes_span (Set.finite_singleton F) hmin
  have hne0 : (Ideal.span {F}).height ≠ 0 := by
    rw [ne_eq, Ideal.height_eq_zero_iff, IsDomain.minimalPrimes_eq_singleton_bot,
      Set.mem_singleton_iff]
    exact fun hbot ↦ hF.ne_zero (Ideal.span_singleton_eq_bot.mp hbot)
  exact ⟨hP, le_antisymm hle1 (Order.one_le_iff_ne_zero.mpr hne0)⟩

private theorem exists_irreducible_span_of_height_eq_one {n : ℕ}
    (P : Ideal (MvPolynomial (Fin n) K)) [hP : P.IsPrime] (h1 : P.height = 1) :
    ∃ F : MvPolynomial (Fin n) K, Irreducible F ∧ P = Ideal.span {F} := by
  obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Ideal.ne_bot_of_height_eq_one h1)
  have hfac_mem : (UniqueFactorizationMonoid.factors x).prod ∈ P := by
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hx0; rw [← hu] at hxP
    simpa [mul_assoc] using P.mul_mem_right (↑u⁻¹ : MvPolynomial (Fin n) K) hxP
  obtain ⟨F, hFM, hFP⟩ := (hP.multiset_prod_mem_iff_exists_mem _).mp hfac_mem
  have hF_irr : Irreducible F := UniqueFactorizationMonoid.irreducible_of_factor F hFM
  exact ⟨F, hF_irr, Ideal.eq_span_singleton_of_height_eq_one h1 hFP
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hF_irr)⟩

/-- For an irreducible `F ∈ K[X₁, ..., X_n]` (`1 ≤ n`), `Ideal.span {F}` is prime, pure
`(n - 1)`-dimensional, and `affineGeometricDegree (Ideal.span {F}) (n - 1) = F.totalDegree`. -/
theorem affineGeometricDegree_span_singleton_irreducible [IsAlgClosed K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) {F : MvPolynomial (Fin n) K} (hF : Irreducible F) :
    (Ideal.span {F}).IsPrime ∧
    TauCeti.IsPureDimensional (n - 1)
      (PrimeSpectrum (MvPolynomial (Fin n) K ⧸ Ideal.span {F})) ∧
    affineGeometricDegree (Ideal.span {F}) (n - 1) = F.totalDegree := by
  classical
  obtain ⟨hP, hht⟩ := height_eq_one_of_irreducible hF; have : (Ideal.span {F}).IsPrime := hP
  have hdim_nat := primeComponentDim_eq_sub_of_height_eq (Ideal.span {F}) hht
  have hpure : TauCeti.IsPureDimensional (n - 1)
      (PrimeSpectrum (MvPolynomial (Fin n) K ⧸ Ideal.span {F})) :=
    hdim_nat ▸ isPureDimensional_primeComponentDim (Ideal.span {F})
  refine ⟨hP, hpure, le_antisymm ?_ ?_⟩
  · rw [affineGeometricDegree_eq_sSup (Ideal.span {F}) hP.isRadical hpure]
    refine nat_sSup_le ?_; rintro d ⟨L, y, hfin, rfl⟩
    by_cases hS :
        (MvPolynomial.zeroLocus K (Ideal.span {F}) ∩ {x : Fin n → K | L.mulVec x = y}).Nonempty
    · obtain ⟨k, affPull, hk_ge, hk_le, hg_fin, hncard, haff_deg⟩ :=
        exists_affine_subspace_finite_pullback (Set.finite_singleton F) L y hfin hS
      rw [Set.ncard_singleton] at hk_le
      have hk_eq : k = 1 := by omega
      subst hk_eq; rw [Set.image_singleton] at hg_fin hncard
      let g : MvPolynomial (Fin 1) K := affPull F
      let uMap : MvPolynomial (Fin 1) K →ₐ[K] Polynomial K :=
        MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial K))
      let u : Polynomial K := uMap g
      have hu_eval : ∀ t : Fin 1 → K, u.eval (t 0) = eval t g := fun t ↦ by
        have hhom : (Polynomial.aeval (t 0)).comp uMap = MvPolynomial.aeval t := by
          ext i; fin_cases i; simp [uMap]
        simpa [u, MvPolynomial.aeval_eq_eval] using DFunLike.congr_fun hhom g
      have hu_deg : u.natDegree ≤ g.totalDegree := by
        change (uMap g).natDegree ≤ g.totalDegree; conv in (occs := 1) g => rw [g.as_sum]
        rw [map_sum]
        refine Polynomial.natDegree_sum_le_of_forall_le (s := g.support) _ fun m hm ↦ ?_
        rw [MvPolynomial.aeval_monomial]; change (Polynomial.C (g.coeff m) * _).natDegree ≤ _
        rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_one]
        refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
        have hle := MvPolynomial.le_totalDegree hm
        rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_one] at hle
      have hu_ne : u ≠ 0 := fun hu0 ↦ hg_fin.not_infinite <| by
        have huniv : MvPolynomial.zeroLocus K (Ideal.span {g}) = Set.univ := by
          ext t; simp [MvPolynomial.zeroLocus_span, MvPolynomial.aeval_eq_eval, ← hu_eval t, hu0]
        rw [huniv]; exact Set.infinite_univ
      have hsub : (fun t : Fin 1 → K ↦ t 0) '' MvPolynomial.zeroLocus K (Ideal.span {g}) ⊆
          (u.roots.toFinset : Set K) := by
        rintro _ ⟨t, ht, rfl⟩
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hu_ne,
          Polynomial.IsRoot.def, hu_eval t]
        simpa [MvPolynomial.zeroLocus_span, MvPolynomial.aeval_eq_eval] using ht
      have hinj1 : Function.Injective (fun t : Fin 1 → K ↦ t 0) :=
        fun t₁ t₂ h ↦ funext fun i ↦ by fin_cases i; exact h
      rw [hncard, ← hinj1.injOn.ncard_image]
      have hroots_card : (u.roots.toFinset : Set K).ncard ≤ u.natDegree := by
        rw [Set.ncard_coe_finset]
        exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' u)
      exact (Set.ncard_le_ncard hsub u.roots.toFinset.finite_toSet).trans <|
        hroots_card.trans (hu_deg.trans (haff_deg F))
    · rw [Set.not_nonempty_iff_eq_empty.mp hS, Set.ncard_empty]; exact Nat.zero_le _
  · let eFin : Fin (n - 1 + 1) ≃ Fin n := finCongr (by omega)
    let H : MvPolynomial (Fin (n - 1 + 1)) K := MvPolynomial.renameEquiv K eFin.symm F
    have hH_irr : Irreducible H :=
      (MulEquiv.irreducible_iff (MvPolynomial.renameEquiv K eFin.symm).toMulEquiv).mpr hF
    let A : Matrix (Fin (n - 1 + 1)) (Fin n) K :=
      Matrix.of fun i j ↦ if eFin i = j then 1 else 0
    have haeval_eq : MvPolynomial.aeval (fun i : Fin (n - 1 + 1) ↦ ∑ j : Fin n, C (A i j) * X j) =
        MvPolynomial.rename eFin := by ext i; simp [A]
    have hcomap : (Ideal.span {F}).comap
        (MvPolynomial.aeval (fun i : Fin (n - 1 + 1) ↦ ∑ j : Fin n, C (A i j) * X j)).toRingHom =
        Ideal.span {H} := by
      rw [haeval_eq]; ext q
      rw [Ideal.mem_comap, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
      refine ⟨fun ⟨w, hw⟩ ↦ ⟨MvPolynomial.rename eFin.symm w, ?_⟩,
        fun ⟨w, hw⟩ ↦ ⟨MvPolynomial.rename eFin w, ?_⟩⟩
      · simpa [H, MvPolynomial.rename_rename] using congrArg (MvPolynomial.rename eFin.symm) hw
      · simpa [H, MvPolynomial.rename_rename] using congrArg (MvPolynomial.rename eFin) hw
    rw [← MvPolynomial.totalDegree_renameEquiv eFin.symm F]
    exact totalDegree_le_affineGeometricDegree_of_comap_eq_span
      (Ideal.span {F}) hdim_nat A hH_irr hcomap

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

private theorem totalDegree_eq_sum_factors {σ : Type*} {F : MvPolynomial σ K} (hF_ne : F ≠ 0) :
    F.totalDegree = ((UniqueFactorizationMonoid.factors F).map MvPolynomial.totalDegree).sum := by
  have hmult : ∀ M : Multiset (MvPolynomial σ K), (∀ p ∈ M, p ≠ 0) →
      M.prod.totalDegree = (M.map MvPolynomial.totalDegree).sum ∧ M.prod ≠ 0 := fun M ↦ by
    induction M using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      intro hM; have ha := hM a (Multiset.mem_cons_self a s)
      obtain ⟨hd, hs⟩ := ih (fun p hp ↦ hM p (Multiset.mem_cons_of_mem hp))
      exact ⟨by rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
        MvPolynomial.totalDegree_mul_of_isDomain ha hs, hd],
        by rw [Multiset.prod_cons]; exact mul_ne_zero ha hs⟩
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hF_ne
  obtain ⟨hM_deg, hM_ne⟩ := hmult _
    (fun p hp ↦ (UniqueFactorizationMonoid.irreducible_of_factor p hp).ne_zero)
  have hu_deg : (u : MvPolynomial σ K).totalDegree = 0 := by
    have h1 := MvPolynomial.totalDegree_mul_of_isDomain u.ne_zero (Units.ne_zero u⁻¹)
    rw [Units.mul_inv, MvPolynomial.totalDegree_one] at h1; omega
  conv_lhs => rw [← hu]
  rw [MvPolynomial.totalDegree_mul_of_isDomain hM_ne u.ne_zero, hu_deg, add_zero, hM_deg]

private theorem zeroLocus_span_mul {n : ℕ} (p q : MvPolynomial (Fin n) K) :
    MvPolynomial.zeroLocus K (Ideal.span {p * q}) =
      MvPolynomial.zeroLocus K (Ideal.span {p}) ∪ MvPolynomial.zeroLocus K (Ideal.span {q}) := by
  ext x; simp [MvPolynomial.zeroLocus_span, mul_eq_zero]

/-- For nonconstant `F ∈ K[X₁, ..., X_n]` (`1 ≤ n`), `affineSetDim K V(F) = n - 1`. -/
theorem affineSetDim_zeroLocus_span_singleton [IsAlgClosed K] {n : ℕ} (hn : 1 ≤ n)
    {F : MvPolynomial (Fin n) K} (hF : F ∉ Set.range (C : K → MvPolynomial (Fin n) K)) :
    affineSetDim K (MvPolynomial.zeroLocus K (Ideal.span {F})) = (n - 1 : ℕ) := by
  classical
  have hF_ne : F ≠ 0 := fun h0 ↦ hF ⟨0, by simp [h0]⟩
  have hM_ne : UniqueFactorizationMonoid.factors F ≠ 0 := fun h0 ↦ hF <| by
    have hs := totalDegree_eq_sum_factors hF_ne; rw [h0, Multiset.map_zero, Multiset.sum_zero] at hs
    exact (totalDegree_eq_zero_iff_mem_range_C F).mp hs
  obtain ⟨p₀, hp₀⟩ := Multiset.exists_mem_of_ne_zero hM_ne
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hF_ne
  obtain ⟨hp₀_prime, hp₀_ht⟩ :=
    height_eq_one_of_irreducible (UniqueFactorizationMonoid.irreducible_of_factor p₀ hp₀)
  have : (Ideal.span {p₀}).IsPrime := hp₀_prime
  apply le_antisymm
  · rw [affineSetDim_eq_sup_minimalPrimes]; refine Finset.sup_le fun P hPS ↦ ?_
    have hPm := (MvPolynomial.vanishingIdeal K _
      ).finite_minimalPrimes_of_isNoetherianRing.mem_toFinset.mp hPS
    rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, minimalPrimes_radical_eq] at hPm
    have : P.IsPrime := hPm.1.1
    have hne0 : P.height ≠ 0 := by
      rw [ne_eq, Ideal.height_eq_zero_iff, IsDomain.minimalPrimes_eq_singleton_bot,
        Set.mem_singleton_iff]
      exact fun hbot ↦ hF_ne (by simpa [hbot] using hPm.1.2 (Ideal.mem_span_singleton_self F))
    have hsum := height_add_primeComponentDim P
    have hge1 : 1 ≤ P.height := Order.one_le_iff_ne_zero.mpr hne0
    have hdim_le : primeComponentDim P ≤ n - 1 := by
      cases hh : P.height with
      | top => rw [hh] at hsum; simp at hsum
      | coe m =>
        rw [hh] at hsum hge1; have hm1 : 1 ≤ m := by exact_mod_cast hge1
        have heq := ENat.natCast_inj.mp (by simpa using hsum :
          ((m + primeComponentDim P : ℕ) : ℕ∞) = (n : ℕ∞))
        omega
    rw [affineSetDim_zeroLocus, ringKrullDim_quotient_eq_primeComponentDim]
    exact_mod_cast hdim_le
  · rw [affineSetDim_zeroLocus]
    have hdvd : p₀ ∣ F := by rw [← hu]; exact dvd_mul_of_dvd_left (Multiset.dvd_prod hp₀) _
    have hle := ringKrullDim_le_of_surjective _
      (Ideal.Quotient.factor_surjective (Ideal.span_singleton_le_span_singleton.mpr hdvd))
    rwa [ringKrullDim_quotient_eq_primeComponentDim,
      primeComponentDim_eq_sub_of_height_eq (Ideal.span {p₀}) hp₀_ht] at hle

/-- For nonconstant `F ∈ K[X₁, ..., X_n]` (`1 ≤ n`),
`affineSetDegree K V(F) ≤ F.totalDegree`. -/
theorem affineSetDegree_zeroLocus_span_singleton_le [IsAlgClosed K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) {F : MvPolynomial (Fin n) K}
    (hF : F ∉ Set.range (C : K → MvPolynomial (Fin n) K)) :
    affineSetDegree K (MvPolynomial.zeroLocus K (Ideal.span {F})) ≤ F.totalDegree := by
  have hF_ne : F ≠ 0 := fun h0 ↦ hF ⟨0, by simp [h0]⟩
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hF_ne
  have hprod : ∀ M : Multiset (MvPolynomial (Fin n) K), (∀ p ∈ M, Irreducible p) →
      affineSetDegree K (MvPolynomial.zeroLocus K (Ideal.span {M.prod})) ≤
        (M.map MvPolynomial.totalDegree).sum := fun M ↦ by
    induction M using Multiset.induction_on with
    | empty =>
      intro _; simp only [Multiset.prod_zero, Multiset.map_zero, Multiset.sum_zero]
      have hemp : MvPolynomial.zeroLocus K (Ideal.span {(1 : MvPolynomial (Fin n) K)}) = ∅ := by
        ext x; simp
      rw [hemp, affineSetDegree_empty]
    | cons p s ih =>
      intro hM; have hp_irr := hM p (Multiset.mem_cons_self p s)
      obtain ⟨hp_prime, hp_ht⟩ := height_eq_one_of_irreducible hp_irr
      have : (Ideal.span {p}).IsPrime := hp_prime
      rw [Multiset.prod_cons, zeroLocus_span_mul, Multiset.map_cons, Multiset.sum_cons]
      refine (affineSetDegree_union_le _ _).trans (Nat.add_le_add ?_
        (ih fun q hq ↦ hM q (Multiset.mem_cons_of_mem hq)))
      rw [affineSetDegree_zeroLocus, affineCumulativeDegree_of_isPrime,
        primeComponentDim_eq_sub_of_height_eq _ hp_ht,
        (affineGeometricDegree_span_singleton_irreducible hn hp_irr).2.2]
  have hspan_eq : Ideal.span {F} = Ideal.span {(UniqueFactorizationMonoid.factors F).prod} :=
    Ideal.span_singleton_eq_span_singleton.mpr
      ⟨u⁻¹, by rw [Units.mul_inv_eq_iff_eq_mul]; exact hu.symm⟩
  rw [hspan_eq, totalDegree_eq_sum_factors hF_ne]
  exact hprod _ (fun p hp ↦ UniqueFactorizationMonoid.irreducible_of_factor p hp)

/-- When nonconstant `F ∈ K[X₁, ..., X_n]` (`1 ≤ n`) is squarefree,
`affineSetDegree K V(F) = F.totalDegree`. -/
theorem affineSetDegree_zeroLocus_span_singleton_eq_of_squarefree
    [IsAlgClosed K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) {F : MvPolynomial (Fin n) K}
    (hF : F ∉ Set.range (C : K → MvPolynomial (Fin n) K)) (hsq : Squarefree F) :
    affineSetDegree K (MvPolynomial.zeroLocus K (Ideal.span {F})) = F.totalDegree := by
  classical
  refine le_antisymm (affineSetDegree_zeroLocus_span_singleton_le hn hF) ?_
  have hF_ne : F ≠ 0 := fun h0 ↦ hF ⟨0, by simp [h0]⟩
  let M := UniqueFactorizationMonoid.factors F
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hF_ne
  have hM_nodup : M.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]; intro p; by_contra hgt
    have hc2 : 2 ≤ Multiset.count p M := Nat.lt_of_not_ge hgt
    have hp_irr := UniqueFactorizationMonoid.irreducible_of_factor p
      (Multiset.count_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) hc2))
    have hrep : Multiset.replicate 2 p ≤ M := Multiset.le_count_iff_replicate_le.mp hc2
    have hdvd2 : p * p ∣ M.prod := by simpa [sq] using Multiset.prod_dvd_prod_of_le hrep
    exact hp_irr.not_isUnit (hsq p (by rw [← hu]; exact dvd_mul_of_dvd_left hdvd2 _))
  have hspan_inj : ∀ p₁ ∈ M.toFinset, ∀ p₂ ∈ M.toFinset,
      Ideal.span {p₁} = Ideal.span {p₂} → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ hsp; by_contra hne
    have hp₁M := Multiset.mem_toFinset.mp hp₁; have hp₂M := Multiset.mem_toFinset.mp hp₂
    have hp₁_irr := UniqueFactorizationMonoid.irreducible_of_factor p₁ hp₁M
    obtain ⟨v, hv⟩ := Ideal.span_singleton_eq_span_singleton.mp hsp
    have hp₂_er : p₂ ∈ M.erase p₁ := (Multiset.mem_erase_of_ne (Ne.symm hne)).mpr hp₂M
    have hprod_dvd : p₁ * p₂ ∣ M.prod := by
      rw [← Multiset.cons_erase hp₁M, Multiset.prod_cons]
      exact mul_dvd_mul_left p₁ (Multiset.dvd_prod hp₂_er)
    have hdvdF : p₁ * p₁ ∣ F := by
      have h1 : p₁ * p₁ ∣ p₁ * p₂ := ⟨↑v, by rw [← hv]; ring⟩
      rw [← hu]; exact h1.trans (dvd_mul_of_dvd_left hprod_dvd _)
    exact hp₁_irr.not_isUnit (hsq p₁ hdvdF)
  let S := (Ideal.span {F}).finite_minimalPrimes_of_isNoetherianRing.toFinset
  have hmem_S : ∀ p ∈ M.toFinset, Ideal.span {p} ∈ S := fun p hp ↦ by
    have hpM := Multiset.mem_toFinset.mp hp
    have hp_irr := UniqueFactorizationMonoid.irreducible_of_factor p hpM
    obtain ⟨hp_prime, _⟩ := height_eq_one_of_irreducible hp_irr
    have hdvd : p ∣ F := by rw [← hu]; exact dvd_mul_of_dvd_left (Multiset.dvd_prod hpM) _
    rw [Set.Finite.mem_toFinset]
    refine ⟨⟨hp_prime, Ideal.span_singleton_le_span_singleton.mpr hdvd⟩,
      fun Q ⟨hQp, hFQ⟩ hQle ↦ ?_⟩
    have hM_Q : M.prod ∈ Q := by
      have h1 := Q.mul_mem_right (↑u⁻¹ : _) (hu ▸ hFQ (Ideal.mem_span_singleton_self F))
      simpa [mul_assoc] using h1
    obtain ⟨q, hqM, hqQ⟩ := (hQp.multiset_prod_mem_iff_exists_mem M).mp hM_Q
    have hq_irr := UniqueFactorizationMonoid.irreducible_of_factor q hqM
    have hassoc := hp_irr.associated_of_dvd hq_irr (Ideal.mem_span_singleton.mp (hQle hqQ))
    exact (Ideal.span_singleton_eq_span_singleton.mpr hassoc).trans_le
      (Q.span_singleton_le_iff_mem.mpr hqQ)
  rw [affineSetDegree_zeroLocus, affineCumulativeDegree_eq_sum_minimalPrimes,
    totalDegree_eq_sum_factors hF_ne]
  have hdeg_eq : (M.map MvPolynomial.totalDegree).sum = ∑ p ∈ M.toFinset, p.totalDegree := by
    change (M.map MvPolynomial.totalDegree).sum = (M.dedup.map MvPolynomial.totalDegree).sum
    rw [Multiset.dedup_eq_self.mpr hM_nodup]
  rw [hdeg_eq]
  let degFn : Ideal (MvPolynomial (Fin n) K) → ℕ :=
    fun P ↦ affineGeometricDegree P (primeComponentDim P)
  calc ∑ p ∈ M.toFinset, p.totalDegree
      = ∑ p ∈ M.toFinset, degFn (Ideal.span {p}) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp_irr := UniqueFactorizationMonoid.irreducible_of_factor p
          (Multiset.mem_toFinset.mp hp)
        obtain ⟨hp_prime, hp_ht⟩ := height_eq_one_of_irreducible hp_irr
        have : (Ideal.span {p}).IsPrime := hp_prime; dsimp only [degFn]
        rw [primeComponentDim_eq_sub_of_height_eq _ hp_ht,
          (affineGeometricDegree_span_singleton_irreducible hn hp_irr).2.2]
    _ = ∑ P ∈ M.toFinset.image (fun p ↦ Ideal.span {p}), degFn P :=
        (Finset.sum_image (f := degFn) fun p₁ hp₁ p₂ hp₂ h ↦ hspan_inj p₁ hp₁ p₂ hp₂ h).symm
    _ ≤ ∑ P ∈ S, degFn P :=
        Finset.sum_le_sum_of_subset fun _ hP ↦ by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hP; exact hmem_S p hp

/-- For any nonzero constant `F ∈ Set.range C`, `V(F) = ∅` and `affineSetDegree K V(F) = 0`. -/
theorem affineSetDegree_zeroLocus_span_singleton_of_mem_range_C
    {n : ℕ} {F : MvPolynomial (Fin n) K}
    (hF : F ∈ Set.range (C : K → MvPolynomial (Fin n) K)) (hF0 : F ≠ 0) :
    MvPolynomial.zeroLocus K (Ideal.span {F}) = ∅ ∧
    affineSetDegree K (MvPolynomial.zeroLocus K (Ideal.span {F})) = 0 := by
  obtain ⟨c, rfl⟩ := hF; have hc0 : c ≠ 0 := fun h ↦ hF0 (by simp [h])
  have hempty : MvPolynomial.zeroLocus K (Ideal.span {C c}) = (∅ : Set (Fin n → K)) := by
    ext x; simp [MvPolynomial.zeroLocus_span, hc0]
  exact ⟨hempty, by rw [hempty, affineSetDegree_empty]⟩

/-- Every nonempty pure codimension-one Zariski-closed `X ⊆ K^n` (`1 ≤ n`) is cut out by a
nonconstant squarefree polynomial `F` with `F.totalDegree = affineSetDegree K X`. -/
theorem exists_squarefree_zeroLocus_of_pure_codim_one [IsAlgClosed K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) {X : Set (Fin n → K)}
    (hX_closed : (MvPolynomial.zariskiClosure K).IsClosed X) (hX_ne : X.Nonempty)
    (hpure : ∀ P ∈ (MvPolynomial.vanishingIdeal K X).minimalPrimes,
      ringKrullDim (MvPolynomial (Fin n) K ⧸ P) = (n - 1 : ℕ)) :
    ∃ F : MvPolynomial (Fin n) K,
      F ∉ Set.range (C : K → MvPolynomial (Fin n) K) ∧ Squarefree F ∧
      X = MvPolynomial.zeroLocus K (Ideal.span {F}) ∧
      F.totalDegree = affineSetDegree K X := by
  classical
  let I := MvPolynomial.vanishingIdeal K X
  let S := I.finite_minimalPrimes_of_isNoetherianRing.toFinset
  obtain ⟨x₀, hx₀⟩ := hX_ne
  have hIle : I ≤ pointVanishingIdeal x₀ := fun p hp ↦
    (mem_pointVanishingIdeal_iff x₀ p).mpr
      (by simpa [MvPolynomial.aeval_eq_eval] using MvPolynomial.mem_vanishingIdeal_iff.mp hp x₀ hx₀)
  obtain ⟨P₀, hP₀m, _⟩ := Ideal.exists_minimalPrimes_le hIle
  have hP₀S : P₀ ∈ S := I.finite_minimalPrimes_of_isNoetherianRing.mem_toFinset.mpr hP₀m
  have hex_gen : ∀ P : S, ∃ f : MvPolynomial (Fin n) K, Irreducible f ∧ P.1 = Ideal.span {f} :=
    fun P ↦ by
      have hPm := I.finite_minimalPrimes_of_isNoetherianRing.mem_toFinset.mp P.2
      have : P.1.IsPrime := hPm.1.1
      have hdim := primeComponentDim_eq_of_ringKrullDim_eq (hpure P.1 hPm)
      have hsum := height_add_primeComponentDim P.1; rw [hdim] at hsum
      have hht : P.1.height = 1 := by
        cases hh : P.1.height with
        | top => rw [hh] at hsum; simp at hsum
        | coe m =>
          rw [hh] at hsum
          have heq := ENat.natCast_inj.mp
            (by simpa using hsum : ((m + (n - 1) : ℕ) : ℕ∞) = (n : ℕ∞))
          exact congrArg Nat.cast (by omega : m = 1)
      exact exists_irreducible_span_of_height_eq_one P.1 hht
  choose fGen hf_irr hf_span using hex_gen
  let F : MvPolynomial (Fin n) K := ∏ P : S, fGen P
  have hF_ne : F ≠ 0 := Finset.prod_ne_zero_iff.mpr fun P _ ↦ (hf_irr P).ne_zero
  have hF_nconst : F ∉ Set.range (C : K → MvPolynomial (Fin n) K) := by
    rintro ⟨c, hc⟩; have hc0 : c ≠ 0 := fun h ↦ hF_ne (by rw [← hc, h, map_zero])
    have hu : IsUnit F := ⟨⟨C c, C c⁻¹, by rw [← map_mul, mul_inv_cancel₀ hc0, map_one],
      by rw [← map_mul, inv_mul_cancel₀ hc0, map_one]⟩, hc⟩
    exact (hf_irr ⟨P₀, hP₀S⟩).not_isUnit (isUnit_of_dvd_unit
      (Finset.dvd_prod_of_mem fGen (Finset.mem_univ (⟨P₀, hP₀S⟩ : S))) hu)
  have hF_sq : Squarefree F := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime
      (fun P₁ _ P₂ _ hne d hd₁ hd₂ ↦ ?_) (fun P _ ↦ (hf_irr P).squarefree)
    by_contra hnu
    rcases (hf_irr P₁).dvd_iff.mp hd₁ with hd | ha₁
    · exact hnu hd
    · rcases (hf_irr P₂).dvd_iff.mp hd₂ with hd | ha₂
      · exact hnu hd
      · refine hne (Subtype.ext ?_)
        rw [hf_span P₁, hf_span P₂, Ideal.span_singleton_eq_span_singleton]
        exact ha₁.trans ha₂.symm
  have hX_eq : X = MvPolynomial.zeroLocus K (Ideal.span {F}) := by
    rw [eq_biUnion_zeroLocus_minimalPrimes_of_isClosed hX_closed]
    ext x; simp only [Set.mem_iUnion, MvPolynomial.zeroLocus_span, Set.mem_singleton_iff,
      forall_eq, Set.mem_ofPred_eq, MvPolynomial.aeval_eq_eval]
    constructor
    · rintro ⟨P, hPS, hxP⟩
      have hxP' : x ∈ MvPolynomial.zeroLocus K (⟨P, hPS⟩ : S).1 := hxP
      rw [hf_span ⟨P, hPS⟩] at hxP'
      have hf0 : eval x (fGen ⟨P, hPS⟩) = 0 := by
        simpa [MvPolynomial.aeval_eq_eval] using
          hxP' (fGen ⟨P, hPS⟩) (Ideal.mem_span_singleton_self _)
      change eval x (∏ Q : S, fGen Q) = 0; rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨P, hPS⟩ : S)) hf0
    · intro hxF; change eval x (∏ Q : S, fGen Q) = 0 at hxF
      rw [map_prod, Finset.prod_eq_zero_iff] at hxF; obtain ⟨P, _, hxP⟩ := hxF
      refine ⟨P.1, P.2, ?_⟩
      rw [hf_span P, MvPolynomial.zeroLocus_span]; simpa [MvPolynomial.aeval_eq_eval] using hxP
  exact ⟨F, hF_nconst, hF_sq, hX_eq, by
    rw [hX_eq, affineSetDegree_zeroLocus_span_singleton_eq_of_squarefree hn hF_nconst hF_sq]⟩

/-! ### Codimension-Two Coprime Complete Intersection Bound -/

/-- For coprime `g₁, g₂ ∈ K[X₁, ..., X_n]` (`2 ≤ n`), every minimal prime `P` over
`Ideal.span {g₁, g₂}` has height `2` and `ringKrullDim (K[X] ⧸ P) = n - 2`. -/
theorem ringKrullDim_quotient_eq_of_mem_minimalPrimes_span_pair
    {n : ℕ} (hn : 2 ≤ n) {g₁ g₂ : MvPolynomial (Fin n) K} (hcop : _root_.IsRelPrime g₁ g₂)
    {P : Ideal (MvPolynomial (Fin n) K)} (hPm : P ∈ (Ideal.span {g₁, g₂}).minimalPrimes) :
    P.height = 2 ∧ ringKrullDim (MvPolynomial (Fin n) K ⧸ P) = (n - 2 : ℕ) := by
  have : P.IsPrime := hPm.1.1
  have hle2 : P.height ≤ 2 := by
    have hfin : ({g₁, g₂} : Set (MvPolynomial (Fin n) K)).Finite :=
      (Set.finite_singleton g₂).insert g₁
    have hcard : ({g₁, g₂} : Set (MvPolynomial (Fin n) K)).ncard ≤ 2 :=
      (Set.ncard_insert_le g₁ {g₂}).trans (by simp)
    exact (Ideal.height_le_ncard_of_mem_minimalPrimes_span hfin hPm).trans
      (by exact_mod_cast hcard)
  have hne0 : P.height ≠ 0 := by
    rw [ne_eq, Ideal.height_eq_zero_iff, IsDomain.minimalPrimes_eq_singleton_bot,
      Set.mem_singleton_iff]; intro hbot
    have hg₁ : g₁ = 0 :=
      by simpa [hbot] using hPm.1.2 (Ideal.subset_span (Set.mem_insert g₁ {g₂}))
    have hg₂ : g₂ = 0 :=
      by simpa [hbot] using hPm.1.2 (Ideal.subset_span (Set.mem_insert_of_mem g₁ rfl))
    obtain ⟨u, hu⟩ := (hcop (hg₁ ▸ dvd_zero _) (hg₂ ▸ dvd_zero _) :
      IsUnit (X (⟨0, by omega⟩ : Fin n) : MvPolynomial (Fin n) K))
    have hdeg := MvPolynomial.totalDegree_mul_of_isDomain u.ne_zero (Units.ne_zero u⁻¹)
    rw [Units.mul_inv, MvPolynomial.totalDegree_one, hu, MvPolynomial.totalDegree_X] at hdeg
    omega
  have hne1 : P.height ≠ 1 := by
    intro h1; obtain ⟨h, hh_irr, hP_eq⟩ := exists_irreducible_span_of_height_eq_one P h1
    have hdvd₁ : h ∣ g₁ := by
      rw [← Ideal.mem_span_singleton, ← hP_eq]
      exact hPm.1.2 (Ideal.subset_span (Set.mem_insert g₁ {g₂}))
    have hdvd₂ : h ∣ g₂ := by
      rw [← Ideal.mem_span_singleton, ← hP_eq]
      exact hPm.1.2 (Ideal.subset_span (Set.mem_insert_of_mem g₁ rfl))
    exact hh_irr.not_isUnit (hcop hdvd₁ hdvd₂)
  have hht2 : P.height = 2 := by
    cases hh : P.height with
    | top => rw [hh] at hle2; exact absurd (top_le_iff.mp hle2) (by decide)
    | coe m =>
      rw [hh] at hle2 hne0 hne1; have hm_le : m ≤ 2 := by exact_mod_cast hle2
      have hm0 : m ≠ 0 := fun h ↦ hne0 (by simp [h])
      have hm1 : m ≠ 1 := fun h ↦ hne1 (by simp [h])
      exact congrArg Nat.cast (by omega : m = 2)
  exact ⟨hht2, by
    rw [ringKrullDim_quotient_eq_primeComponentDim, primeComponentDim_eq_sub_of_height_eq P hht2]⟩

/-- **Codimension-Two Coprime Complete Intersection Bound**: for `2 ≤ n` and coprime polynomials
`g₁, g₂ ∈ K[X₁, ..., X_n]`, `V(g₁, g₂)` has dimension `≤ n - 2` (equality when nonempty) and
`affineSetDegree K (zeroLocus K (Ideal.span {g₁, g₂})) ≤ g₁.totalDegree * g₂.totalDegree`. -/
theorem affineSetDegree_zeroLocus_pair_le_mul [IsAlgClosed K] [CharZero K]
    {n : ℕ} (hn : 2 ≤ n) {g₁ g₂ : MvPolynomial (Fin n) K} (hcop : _root_.IsRelPrime g₁ g₂) :
    affineSetDim K (MvPolynomial.zeroLocus K (Ideal.span {g₁, g₂})) ≤ (n - 2 : ℕ) ∧
    ((MvPolynomial.zeroLocus K (Ideal.span {g₁, g₂})).Nonempty →
      affineSetDim K (MvPolynomial.zeroLocus K (Ideal.span {g₁, g₂})) = (n - 2 : ℕ)) ∧
    affineSetDegree K (MvPolynomial.zeroLocus K (Ideal.span {g₁, g₂})) ≤
      g₁.totalDegree * g₂.totalDegree := by
  classical
  let I := Ideal.span {g₁, g₂}
  let S := (MvPolynomial.vanishingIdeal K
    (MvPolynomial.zeroLocus K I)).finite_minimalPrimes_of_isNoetherianRing.toFinset
  have hmem_iff : ∀ P, P ∈ S ↔ P ∈ I.minimalPrimes := fun P ↦ by
    rw [Set.Finite.mem_toFinset, MvPolynomial.vanishingIdeal_zeroLocus_eq_radical,
      minimalPrimes_radical_eq]
  have hdim_le : affineSetDim K (MvPolynomial.zeroLocus K I) ≤ (n - 2 : ℕ) := by
    rw [affineSetDim_eq_sup_minimalPrimes]; refine Finset.sup_le fun P hPS ↦ ?_
    rw [affineSetDim_zeroLocus]
    exact
      (ringKrullDim_quotient_eq_of_mem_minimalPrimes_span_pair hn hcop ((hmem_iff P).mp hPS)).2.le
  have hdim_eq : (MvPolynomial.zeroLocus K I).Nonempty →
      affineSetDim K (MvPolynomial.zeroLocus K I) = (n - 2 : ℕ) := fun hne ↦ by
    obtain ⟨⟨P₀, hP₀S⟩, _⟩ := affineSetDim_eq_sup'_minimalPrimes hne
    apply le_antisymm hdim_le; rw [affineSetDim_eq_sup_minimalPrimes]
    refine le_trans ?_
      (Finset.le_sup (f := fun Q ↦ affineSetDim K (MvPolynomial.zeroLocus K Q)) hP₀S)
    rw [affineSetDim_zeroLocus]
    exact
      (ringKrullDim_quotient_eq_of_mem_minimalPrimes_span_pair hn hcop ((hmem_iff P₀).mp hP₀S)).2.ge
  refine ⟨hdim_le, hdim_eq, ?_⟩
  by_cases hrad_top : I.radical = ⊤
  · rw [affineSetDegree_zeroLocus, ← affineCumulativeDegree_radical, hrad_top,
      affineCumulativeDegree_top]; exact Nat.zero_le _
  · have hpure : TauCeti.IsPureDimensional (n - 2)
        (PrimeSpectrum (MvPolynomial (Fin n) K ⧸ I.radical)) := by
      rw [TauCeti.isPureDimensional_primeSpectrum_iff]; intro Q hQm
      have : Q.IsPrime := hQm.1.1
      have hI_m : Q.comap (Ideal.Quotient.mk I.radical) ∈ I.minimalPrimes := by
        rw [← minimalPrimes_radical_eq]; exact (comap_mem_minimalPrimes_iff I.radical Q).mpr hQm
      rw [ringKrullDim_eq_of_ringEquiv (doubleQuotComapEquiv I.radical Q).toRingEquiv]
      exact (ringKrullDim_quotient_eq_of_mem_minimalPrimes_span_pair hn hcop hI_m).2
    have hrad_rad : I.radical.IsRadical := Ideal.radical_isRadical I
    rw [affineSetDegree_zeroLocus, ← affineCumulativeDegree_radical,
      affineCumulativeDegree_eq_affineGeometricDegree_of_isPureDimensional I.radical hrad_rad hpure,
      affineGeometricDegree_eq_sSup I.radical hrad_rad hpure]
    refine nat_sSup_le ?_; rintro d ⟨L, y, hfin, rfl⟩
    rw [zeroLocus_radical_eq] at hfin ⊢
    by_cases hT : (MvPolynomial.zeroLocus K I ∩ {x : Fin n → K | L.mulVec x = y}).Nonempty
    · obtain ⟨k, affPull, hk_ge, hk_le, hh_fin, hncard, haff_deg⟩ :=
        exists_affine_subspace_finite_pullback ((Set.finite_singleton g₂).insert g₁) L y hfin hT
      have hcard2 : ({g₁, g₂} : Set (MvPolynomial (Fin n) K)).ncard ≤ 2 :=
        (Set.ncard_insert_le g₁ {g₂}).trans (by simp)
      have hk_eq : k = 2 := by omega
      subst hk_eq
      rw [Set.image_insert_eq, Set.image_singleton] at hh_fin hncard
      let h₁ : MvPolynomial (Fin 2) K := affPull g₁; let h₂ : MvPolynomial (Fin 2) K := affPull g₂
      have hh_cop : _root_.IsRelPrime h₁ h₂ := by
        intro u hu₁ hu₂; by_contra hnot_unit
        by_cases hu0 : u = 0
        · subst hu0; have hh₁0 := zero_dvd_iff.mp hu₁; have hh₂0 := zero_dvd_iff.mp hu₂
          have huniv : MvPolynomial.zeroLocus K (Ideal.span {h₁, h₂}) = Set.univ := by
            ext t; simp [hh₁0, hh₂0]
          exact hh_fin.not_infinite (huniv ▸ Set.infinite_univ)
        · obtain ⟨w, hw⟩ := UniqueFactorizationMonoid.factors_prod hu0
          have hM_ne : UniqueFactorizationMonoid.factors u ≠ 0 := fun h0 ↦ hnot_unit <| by
            rw [h0, Multiset.prod_zero, one_mul] at hw; exact hw ▸ w.isUnit
          obtain ⟨p, hpM⟩ := Multiset.exists_mem_of_ne_zero hM_ne
          obtain ⟨hp_prime, hp_ht⟩ :=
            height_eq_one_of_irreducible (UniqueFactorizationMonoid.irreducible_of_factor p hpM)
          have : (Ideal.span {p}).IsPrime := hp_prime
          have hp_dvd_u : p ∣ u := by rw [← hw]; exact dvd_mul_of_dvd_left (Multiset.dvd_prod hpM) _
          have hspan_le : Ideal.span {h₁, h₂} ≤ Ideal.span {p} := by
            rw [Ideal.span_le]; rintro q (rfl | rfl)
            · exact Ideal.mem_span_singleton.mpr (hp_dvd_u.trans hu₁)
            · exact Ideal.mem_span_singleton.mpr (hp_dvd_u.trans hu₂)
          obtain ⟨_, hp_ht2, _, _⟩ := isMaximal_and_height_eq_of_zeroLocus_finite (Ideal.span {p})
            (hh_fin.subset (MvPolynomial.zeroLocus_anti_mono hspan_le))
          rw [hp_ht] at hp_ht2; exact absurd hp_ht2 (by decide)
      have hZ_eq : MvPolynomial.zeroLocus K (Ideal.span {h₁, h₂}) =
          {t : Fin 2 → K | aeval t h₁ = 0 ∧ aeval t h₂ = 0} := by
        ext t; simp [MvPolynomial.zeroLocus_span]
      rw [hncard, hZ_eq, ← Nat.card_coe_set_eq]
      exact (hh_cop.natCard_commonAffineZeros_le K).trans
        (Nat.mul_le_mul (haff_deg g₁) (haff_deg g₂))
    · rw [Set.not_nonempty_iff_eq_empty.mp hT, Set.ncard_empty]; exact Nat.zero_le _

end VarietyComponents

end PaperLib.AlgebraicGeometry.AffineSpace
