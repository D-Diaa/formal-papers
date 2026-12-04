/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Length
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.EisensteinCongruenceRank
public import PaperLib.NumberTheory.Automorphic.HeckeTraceSubfield.DistinctKernelGrouping
public import PaperLib.NumberTheory.Automorphic.UnitaryCosetMass3
public import PaperLib.NumberTheory.GaloisDeformation.ThornePatching.RogawskiSatakeBound
public import PaperLib.NumberTheory.GaloisDeformation.ThornePatching.UnitaryHeckeAlgebra

import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Effective Polynomial Rank Bounds and Eigenfield Decompositions for Definite $U(3)$ Modular Forms

Effective polynomial dimension bounds, commutative semisimple Hecke-algebra eigenfield
decompositions, prime-ideal length additivity, and archimedean $SU(3)$-trace criteria for
Ramanujan-temperedness of algebraic modular forms on definite $U(3)$ over abelian CM number fields
$E / \mathbb{Q}$:

1. **Semisimple $\mathbb{Q}$-Hecke Decomposition & Length Additivity**: `eigenfieldFamily`,
   `semisimpleCommAlgEquivPiEigenfields`, `finrank_le_of_faithful_reduced`,
   `integralOrderEigenvalues`, `exists_heightOneSpectrum_over_maximal_of_integralOrder`,
   `length_eq_sum_eigenFiltration_graded`, `length_quot_piIdeal_eq_sum`,
   `pow_sum_dvd_prod_natAbs_norm`, and Schur's $5$-dim non-reduced counterexample.
2. **Congruence Indices, Weyl Dimensions & Polynomial Bounds**: `gl3FqCard_le_pow_nine`,
   `u3Fq2Card_le_two_mul_pow_nine`, `stdLevelIndex_principalLevel_natRadical_le`,
   `card_basisTableau_fin3_eq_weylDim3`, `card_weylIndex_fin3_le_poly`,
   `card_doubleCosets_le_mul_relIndex`, `finite_and_card_bounded_ringOfIntegers_le`,
   and degree-dependence sharpness.
3. **Steiner Deltoid Criterion & Temperedness**: `isSU3Trace_of_norm_le_one`,
   `isSU3Trace_ofReal_iff`, `isSU3Trace_iff_cubic_roots_norm_one`,
   `isTemperedU3HeckeEigenvalues_of_norm_le_pow`, `isTemperedU3HeckeEigenvalues_of_real_Icc`,
   `isTemperedU3HeckeEigenvalues_of_isTemperedSatake3`,
   `isTemperedU3HeckeEigenvalues_descendIntegralTrace`, and triangle-bound sharpness at $-2 q^e$.

## References
* Atiyah–Macdonald (1969); Gross, *Israel J. Math.* **113** (1999); Rogawski (1990); Shimura (1971);
* Bellaïche–Chenevier, *Astérisque* **324** (2009); Clozel–Harris–Taylor, *IHÉS* **108** (2008);
  Thorne, *J. Inst. Math. Jussieu* **11** (2012).
-/

public noncomputable section

open Complex IsDedekindDomain Matrix NumberField Polynomial PaperLib
open PaperLib.NumberTheory.Automorphic.CongruenceIdeal
open PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
open PaperLib.NumberTheory.Automorphic.HeckeTraceSubfield
open PaperLib.NumberTheory.GaloisDeformation.ThornePatching.RogawskiSatakeBound
open PaperLib.NumberTheory.GaloisDeformation.ThornePatching.UnitaryHeckeAlgebra
open PaperLib.NumberTheory.Iwasawa.CongruenceIdeal
open NumberTheory.Automorphic.UnitaryCosetMass3 NumberTheory.Automorphic.ConjugateDualBc3
open scoped BigOperators NumberField

namespace PaperLib.NumberTheory.GaloisDeformation.ThornePatching.DefiniteRankBound

/-! ## Section 1: Semisimple Commutative `ℚ`-Hecke Algebra Decomposition & Length Additivity -/

section SemisimpleHeckeDecomposition

/-- Number of maximal ideals (eigenfield components) of a commutative ring `T`. -/
@[expose] def eigenfieldCount (T : Type*) [CommRing T] : ℕ :=
  Nat.card (MaximalSpectrum T)

/-- Canonical enumeration `Fin (eigenfieldCount T) ≃ MaximalSpectrum T`. -/
@[expose] def maxSpecEquivFin (T : Type*) [CommRing T] [Algebra ℚ T] [FiniteDimensional ℚ T] :
    Fin (eigenfieldCount T) ≃ MaximalSpectrum T :=
  let _ : IsArtinianRing T := IsArtinianRing.of_finite ℚ T
  let _ : Fintype (MaximalSpectrum T) := Fintype.ofFinite _
  (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card (α := MaximalSpectrum T)).symm).symm

/-- Chosen `ℚ`-algebra embedding `(T ⧸ 𝔪.asIdeal) →ₐ[ℚ] AlgebraicClosure ℚ`. -/
@[expose] def eigenfieldQuotEmbed (T : Type*) [CommRing T] [Algebra ℚ T] [FiniteDimensional ℚ T]
    (𝔪 : MaximalSpectrum T) : (T ⧸ 𝔪.asIdeal) →ₐ[ℚ] AlgebraicClosure ℚ :=
  let _ : 𝔪.asIdeal.IsMaximal := 𝔪.isMaximal
  let _ : Field (T ⧸ 𝔪.asIdeal) := Ideal.Quotient.field 𝔪.asIdeal
  let _ : FiniteDimensional ℚ (T ⧸ 𝔪.asIdeal) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℚ 𝔪.asIdeal).toLinearMap
      Ideal.Quotient.mk_surjective
  let _ : Algebra.IsAlgebraic ℚ (T ⧸ 𝔪.asIdeal) := Algebra.IsAlgebraic.of_finite ℚ _
  IsAlgClosed.lift (R := ℚ) (S := T ⧸ 𝔪.asIdeal) (M := AlgebraicClosure ℚ)

/-- Indexed family of embedded Hecke eigenfields
`Fin (eigenfieldCount T) → IntermediateField ℚ (AlgebraicClosure ℚ)`. -/
@[expose] def eigenfieldFamily (T : Type*) [CommRing T] [Algebra ℚ T] [FiniteDimensional ℚ T] :
    Fin (eigenfieldCount T) → IntermediateField ℚ (AlgebraicClosure ℚ) := fun i ↦
  let 𝔪 := maxSpecEquivFin T i
  let _ : 𝔪.asIdeal.IsMaximal := 𝔪.isMaximal
  let _ : Field (T ⧸ 𝔪.asIdeal) := Ideal.Quotient.field 𝔪.asIdeal
  (eigenfieldQuotEmbed T 𝔪).fieldRange

/-- Every eigenfield `eigenfieldFamily T i` is finite-dimensional over `ℚ`. -/
instance instFiniteDimensionalEigenfieldFamily (T : Type*) [CommRing T] [Algebra ℚ T]
    [FiniteDimensional ℚ T] (i : Fin (eigenfieldCount T)) :
    FiniteDimensional ℚ (eigenfieldFamily T i) :=
  let 𝔪 := maxSpecEquivFin T i
  let _ : 𝔪.asIdeal.IsMaximal := 𝔪.isMaximal
  let _ : Field (T ⧸ 𝔪.asIdeal) := Ideal.Quotient.field 𝔪.asIdeal
  let _ : FiniteDimensional ℚ (T ⧸ 𝔪.asIdeal) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℚ 𝔪.asIdeal).toLinearMap
      Ideal.Quotient.mk_surjective
  LinearEquiv.finiteDimensional (eigenfieldQuotEmbed T 𝔪).equivFieldRange.toLinearEquiv

/-- Every eigenfield `eigenfieldFamily T i` is a `NumberField`. -/
instance instNumberFieldEigenfieldFamily (T : Type*) [CommRing T] [Algebra ℚ T]
    [FiniteDimensional ℚ T] (i : Fin (eigenfieldCount T)) :
    NumberField (eigenfieldFamily T i) := numberField_of_finiteDimensional _

/-- **Semisimple Commutative `ℚ`-Algebra Eigenfield Decomposition**: any finite-dimensional
reduced commutative `ℚ`-algebra `T` is `ℚ`-algebra isomorphic to the product of its embedded
number fields `∏ i : Fin (eigenfieldCount T), eigenfieldFamily T i`. -/
@[expose] def semisimpleCommAlgEquivPiEigenfields (T : Type*) [CommRing T] [Algebra ℚ T]
    [FiniteDimensional ℚ T] [IsReduced T] :
    T ≃ₐ[ℚ] ∀ i : Fin (eigenfieldCount T), eigenfieldFamily T i :=
  let _ : IsArtinianRing T := IsArtinianRing.of_finite ℚ T
  let e := maxSpecEquivFin T
  let hnil1 : nilradical T ^ 1 = ⊥ := (pow_one _).trans <|
    Ideal.ext fun _ ↦ ⟨IsNilpotent.eq_zero, fun hx ↦ hx ▸ IsNilpotent.zero⟩
  let eSpec : T ≃ₐ[ℚ] ∀ 𝔪 : MaximalSpectrum T, (T ⧸ 𝔪.asIdeal) :=
    (((AlgEquiv.quotientBot T T).symm.trans (Ideal.quotientEquivAlgOfEq T hnil1.symm)).trans
      ((IsArtinianRing.quotNilradicalPowEquivPi T 1).trans
        (AlgEquiv.piCongrRight fun 𝔪 ↦
          Ideal.quotientEquivAlgOfEq T (pow_one 𝔪.asIdeal)))).restrictScalars ℚ
  let eReindex : (∀ 𝔪 : MaximalSpectrum T, (T ⧸ 𝔪.asIdeal)) ≃ₐ[ℚ]
      ∀ i : Fin (eigenfieldCount T), (T ⧸ (e i).asIdeal) :=
    { toFun := fun f i ↦ f (e i)
      invFun := fun g 𝔪 ↦ cast (by rw [e.apply_symm_apply]) (g (e.symm 𝔪))
      left_inv := fun f ↦ funext fun 𝔪 ↦ eq_of_heq <| (cast_heq _ _).trans <|
        (fun {a b : MaximalSpectrum T} (h : a = b) ↦ (by subst h; rfl : f a ≍ f b))
          (e.apply_symm_apply 𝔪)
      right_inv := fun g ↦ funext fun i ↦ eq_of_heq <| (cast_heq _ _).trans <|
        (fun {a b : Fin (eigenfieldCount T)} (h : a = b) ↦ (by subst h; rfl : g a ≍ g b))
          (e.symm_apply_apply i)
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  let eFields : (∀ i : Fin (eigenfieldCount T), (T ⧸ (e i).asIdeal)) ≃ₐ[ℚ]
      ∀ i : Fin (eigenfieldCount T), eigenfieldFamily T i :=
    AlgEquiv.piCongrRight fun i ↦
      let _ : (e i).asIdeal.IsMaximal := (e i).isMaximal
      let _ : Field (T ⧸ (e i).asIdeal) := Ideal.Quotient.field (e i).asIdeal
      (eigenfieldQuotEmbed T (e i)).equivFieldRange
  (eSpec.trans eReindex).trans eFields

/-- Exact eigenfield degree-sum identity: `∑ i, [eigenfieldFamily T i : ℚ] = [T : ℚ]`. -/
theorem sum_finrank_eigenfieldFamily_eq (T : Type*) [CommRing T] [Algebra ℚ T]
    [FiniteDimensional ℚ T] [IsReduced T] :
    (∑ i : Fin (eigenfieldCount T), Module.finrank ℚ (eigenfieldFamily T i)) =
      Module.finrank ℚ T := by
  rw [← Module.finrank_pi_fintype (R := ℚ),
    ← (semisimpleCommAlgEquivPiEigenfields T).toLinearEquiv.finrank_eq]

/-- **Faithful Reduced Module Rank Bound**: if a finite-dimensional commutative reduced
`ℚ`-algebra `T` acts faithfully on a finite-dimensional `ℚ`-vector space `V`, then
`Module.finrank ℚ T ≤ Module.finrank ℚ V`. -/
theorem finrank_le_of_faithful_reduced (T V : Type*) [CommRing T] [Algebra ℚ T]
    [FiniteDimensional ℚ T] [IsReduced T] [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] [Module T V] [IsScalarTower ℚ T V] [FaithfulSMul T V] :
    Module.finrank ℚ T ≤ Module.finrank ℚ V := by
  classical
  let Φ := semisimpleCommAlgEquivPiEigenfields T
  let r := eigenfieldCount T
  let e (i : Fin r) : T := Φ.symm (Pi.single i 1)
  have hex_v : ∀ i : Fin r, ∃ v : V, e i • v ≠ 0 := fun i ↦ by
    by_contra h; simp only [not_exists, not_ne_iff] at h
    have h0 : e i = 0 := eq_of_smul_eq_smul (α := V) fun v ↦ by rw [h v, zero_smul]
    have h1 := congrFun (congrArg Φ h0) i; simp [e, Φ] at h1
  choose v hv using hex_v
  let Ψ : (∀ i : Fin r, eigenfieldFamily T i) →ₗ[ℚ] V :=
    { toFun := fun x ↦ ∑ i : Fin r, (Φ.symm (Pi.single i (x i))) • v i
      map_add' := fun x y ↦ (Finset.sum_congr rfl fun i _ ↦ by
        rw [Pi.add_apply, Pi.single_add, map_add, add_smul]).trans Finset.sum_add_distrib
      map_smul' := fun c x ↦ (Finset.sum_congr rfl fun i _ ↦ by
        rw [Pi.smul_apply, Pi.single_smul, map_smul, smul_assoc, RingHom.id_apply]).trans
          Finset.smul_sum.symm }
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]; intro x hx; funext j
    have hmul : ∀ i : Fin r, e j * Φ.symm (Pi.single i (x i)) =
        if i = j then Φ.symm (Pi.single j (x j)) else 0 := fun i ↦ by
      apply Φ.injective; funext k; simp only [e, map_mul, AlgEquiv.apply_symm_apply, Pi.mul_apply]
      split_ifs with hij
      · subst hij; by_cases hki : k = i
        · subst hki; simp
        · simp [hki]
      · simp only [map_zero, Pi.zero_apply]; by_cases hkj : k = j <;> simp [hkj, Ne.symm hij]
    have h0 : (Φ.symm (Pi.single j (x j))) • v j = 0 := by
      have h1 : e j • ∑ i : Fin r, (Φ.symm (Pi.single i (x i))) • v i = 0 := by
        simpa [Ψ] using congrArg (e j • ·) hx
      rw [Finset.smul_sum] at h1
      calc (Φ.symm (Pi.single j (x j))) • v j
          = ∑ i : Fin r, (if i = j then Φ.symm (Pi.single j (x j)) else 0) • v i := by simp
        _ = ∑ i : Fin r, e j • (Φ.symm (Pi.single i (x i)) • v i) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [← mul_smul, hmul i]
        _ = 0 := h1
    by_contra hxj
    have hprod : Φ.symm (Pi.single j (x j)⁻¹) * Φ.symm (Pi.single j (x j)) = e j := by
      apply Φ.injective; funext k; simp only [e, map_mul, AlgEquiv.apply_symm_apply, Pi.mul_apply]
      by_cases hkj : k = j
      · subst hkj; simp [inv_mul_cancel₀ hxj]
      · simp [hkj]
    exact hv j (by rw [← hprod, mul_smul, h0, smul_zero])
  rw [Φ.toLinearEquiv.finrank_eq]
  exact LinearMap.finrank_le_finrank_of_injective hΨ_inj

/-- Eigenfield degree-sum bound for any faithful finite-dimensional `ℚ`-representation of `T`. -/
theorem sum_finrank_eigenfieldFamily_le_of_faithful (T V : Type*) [CommRing T] [Algebra ℚ T]
    [FiniteDimensional ℚ T] [IsReduced T] [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [Module T V] [IsScalarTower ℚ T V] [FaithfulSMul T V] :
    (∑ i : Fin (eigenfieldCount T), Module.finrank ℚ (eigenfieldFamily T i)) ≤ Module.finrank ℚ V :=
  (sum_finrank_eigenfieldFamily_eq T).le.trans (finrank_le_of_faithful_reduced T V)

section IntegralOrder
variable {𝕋 T : Type*} [CommRing 𝕋] [Module.Finite ℤ 𝕋] [CommRing T] [Algebra ℚ T]
  [FiniteDimensional ℚ T] [IsReduced T]

/-- Canonical integral eigencharacter `𝕋 →+* 𝓞 (eigenfieldFamily T i)` of a finite `ℤ`-order. -/
@[expose] def integralOrderEigenHom (ι : 𝕋 →+* T) (i : Fin (eigenfieldCount T)) :
    𝕋 →+* 𝓞 (eigenfieldFamily T i) where
  toFun t := ⟨semisimpleCommAlgEquivPiEigenfields T (ι t) i, by
    let f : 𝕋 →+* eigenfieldFamily T i := (Pi.evalRingHom (fun j ↦ eigenfieldFamily T j) i).comp
      ((semisimpleCommAlgEquivPiEigenfields T).toRingHom.comp ι)
    exact IsIntegral.map f.toIntAlgHom ((Algebra.IsIntegral.of_finite ℤ 𝕋).isIntegral t)⟩
  map_one' := Subtype.ext (by simp; rfl)
  map_mul' _ _ := Subtype.ext (by simp; rfl)
  map_zero' := Subtype.ext (by simp; rfl)
  map_add' _ _ := Subtype.ext (by simp; rfl)

/-- Evaluation of `integralOrderEigenHom ι i` in `eigenfieldFamily T i` matches the `i`-th
coordinate of `semisimpleCommAlgEquivPiEigenfields T (ι t)`. -/
@[simp] theorem algebraMap_integralOrderEigenHom (ι : 𝕋 →+* T) (i : Fin (eigenfieldCount T))
    (t : 𝕋) :
    algebraMap (𝓞 (eigenfieldFamily T i)) (eigenfieldFamily T i) (integralOrderEigenHom ι i t) =
      semisimpleCommAlgEquivPiEigenfields T (ι t) i := rfl

/-- Integral Hecke eigenvalue maps `Fin (eigenfieldCount T) → ℕ → 𝓞 (eigenfieldFamily T i)`
attached to an operator sequence `T_op : ℕ → 𝕋`. -/
@[expose] def integralOrderEigenvalues (ι : 𝕋 →+* T) (T_op : ℕ → 𝕋)
    (i : Fin (eigenfieldCount T)) (q : ℕ) : 𝓞 (eigenfieldFamily T i) :=
  integralOrderEigenHom ι i (T_op q)

/-- When `ι : 𝕋 →+* T` is injective, both the intersection and product of the eigencharacter
kernels `RingHom.ker (integralOrderEigenHom ι i)` vanish. -/
theorem iInf_and_prod_ker_integralOrderEigenHom_eq_bot {ι : 𝕋 →+* T}
    (hι : Function.Injective ι) :
    (⨅ i : Fin (eigenfieldCount T), RingHom.ker (integralOrderEigenHom ι i)) = ⊥ ∧
      (∏ i : Fin (eigenfieldCount T), RingHom.ker (integralOrderEigenHom ι i)) = ⊥ := by
  have hinf : (⨅ i : Fin (eigenfieldCount T), RingHom.ker (integralOrderEigenHom ι i)) = ⊥ := by
    rw [eq_bot_iff]; intro t ht; rw [Ideal.mem_iInf] at ht; rw [Ideal.mem_bot]
    apply hι; apply (semisimpleCommAlgEquivPiEigenfields T).injective; funext i
    have hi : integralOrderEigenHom ι i t = 0 := RingHom.mem_ker.mp (ht i)
    rw [← algebraMap_integralOrderEigenHom ι i t, hi, map_zero, map_zero, map_zero, Pi.zero_apply]
  refine ⟨hinf, eq_bot_iff.mpr (le_trans ?_ hinf.le)⟩
  exact le_iInf fun i ↦ Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ i))

/-- Degree-sum compatibility with `HeckeTraceSubfield.generatedCoeffField`: descending each
eigenfield to the subfield generated by `integralOrderEigenvalues ι T_op i` on any locus `L`
preserves the faithful-module dimension upper bound. -/
theorem sum_finrank_generatedCoeffField_le_of_faithful {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] [Module T V] [IsScalarTower ℚ T V] [FaithfulSMul T V]
    (ι : 𝕋 →+* T) (T_op : ℕ → 𝕋) (L : ℕ → Prop) :
    (∑ i : Fin (eigenfieldCount T),
      Module.finrank ℚ (generatedCoeffField L (integralOrderEigenvalues ι T_op i))) ≤
        Module.finrank ℚ V :=
  (Finset.sum_le_sum fun i _ ↦
    finrank_generatedCoeffField_le L (integralOrderEigenvalues ι T_op i)).trans
    (sum_finrank_eigenfieldFamily_le_of_faithful T V)

/-- **Going-Up Height-One Prime Lift Over a Maximal Ideal of `𝕋`**: given a maximal ideal
`𝔪 : Ideal 𝕋` containing a rational prime `ℓ` and containing
`RingHom.ker (integralOrderEigenHom ι i)`, there exists a height-one prime `𝔭` of
`𝓞 (eigenfieldFamily T i)` contracting to `𝔪` and containing `(ℓ)`. -/
theorem exists_heightOneSpectrum_over_maximal_of_integralOrder (ι : 𝕋 →+* T)
    (i : Fin (eigenfieldCount T)) {ℓ : ℕ} (hℓ : ℓ.Prime) (𝔪 : Ideal 𝕋)
    [𝔪.IsMaximal] (hℓ𝔪 : (ℓ : 𝕋) ∈ 𝔪)
    (hker : RingHom.ker (integralOrderEigenHom ι i) ≤ 𝔪) :
    ∃ 𝔭 : HeightOneSpectrum (𝓞 (eigenfieldFamily T i)),
      𝔭.asIdeal.comap (integralOrderEigenHom ι i) = 𝔪 ∧
        (ℓ : 𝓞 (eigenfieldFamily T i)) ∈ 𝔭.asIdeal := by
  let S := 𝓞 (eigenfieldFamily T i)
  let _ : Algebra 𝕋 S := (integralOrderEigenHom ι i).toAlgebra
  have _ : Algebra.IsIntegral 𝕋 S :=
    ⟨fun x ↦ ((Algebra.IsIntegral.of_finite ℤ S).isIntegral x).tower_top⟩
  obtain ⟨Q, hQmax, hQunder⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral (R := 𝕋) (S := S) 𝔪 hker
  have hQcomap : Q.comap (integralOrderEigenHom ι i) = 𝔪 := hQunder
  have hℓQ : (ℓ : S) ∈ Q := by
    have hmem : (ℓ : 𝕋) ∈ Q.comap (integralOrderEigenHom ι i) := hQcomap.symm ▸ hℓ𝔪
    rwa [Ideal.mem_comap, map_natCast] at hmem
  have hQne : Q ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Ideal.mem_bot] at hℓQ; exact Nat.cast_ne_zero.mpr hℓ.ne_zero hℓQ
  exact ⟨⟨Q, hQmax.isPrime, hQne⟩, hQcomap, hℓQ⟩

end IntegralOrder

/-- **Existence of a Height-One Prime Above `ℓ`**: for every number field `K` and rational prime
`ℓ`, there exists `𝔭 : HeightOneSpectrum (𝓞 K)` with `(ℓ : 𝓞 K) ∈ 𝔭.asIdeal`. -/
theorem exists_heightOneSpectrum_above_prime (K : Type*) [Field K] [NumberField K] {ℓ : ℕ}
    (hℓ : ℓ.Prime) :
    ∃ 𝔭 : HeightOneSpectrum (𝓞 K), (ℓ : 𝓞 K) ∈ 𝔭.asIdeal := by
  have hne_top : Ideal.span ({(ℓ : 𝓞 K)} : Set (𝓞 K)) ≠ ⊤ := fun htop ↦ by
    have hnorm := congrArg Ideal.absNorm htop
    rw [Ideal.absNorm_span_natCast, Ideal.absNorm_top, NumberField.RingOfIntegers.rank K] at hnorm
    have h1 : ℓ ≤ ℓ ^ Module.finrank ℚ K :=
      (pow_one ℓ).symm.trans_le (Nat.pow_le_pow_right hℓ.pos Module.finrank_pos)
    have h2 : 2 ≤ ℓ := hℓ.two_le; omega
  obtain ⟨𝔭, h𝔭⟩ :=
    (HeightOneSpectrum.ideal_ne_top_iff_exists (RingOfIntegers.not_isField K) _).mp hne_top
  exact ⟨𝔭, h𝔭 (Ideal.subset_span (Set.mem_singleton _))⟩

/-! ### Canonical Eigenfield Filtration and Exact Module-Length Additivity -/

section EigenFiltrationLength

variable (𝒪 : Type*) [CommRing 𝒪] {𝕋 M : Type*} [CommRing 𝕋] [AddCommGroup M]
  [Module 𝒪 M] [Module 𝕋 M] [SMulCommClass 𝒪 𝕋 M]

/-- Partial-product ideal `∏_{j < k} I j` attached to `I : Fin r → Ideal 𝕋`. -/
@[expose] def eigenPartialProdIdeal {r : ℕ} (I : Fin r → Ideal 𝕋) (k : ℕ) : Ideal 𝕋 :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ j.1 < k), I j

/-- Descending `𝒪`-submodule filtration `F_k(M) = (∏_{j < k} I_j) • M` on `M`. -/
@[expose] def eigenFiltration {r : ℕ} (I : Fin r → Ideal 𝕋) (k : ℕ) :
    Submodule 𝒪 M where
  carrier := ((eigenPartialProdIdeal I k • (⊤ : Submodule 𝕋 M) : Submodule 𝕋 M) : Set M)
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  smul_mem' c x hx := by
    change x ∈ eigenPartialProdIdeal I k • (⊤ : Submodule 𝕋 M) at hx
    change c • x ∈ eigenPartialProdIdeal I k • (⊤ : Submodule 𝕋 M)
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro a ha m _; rw [smul_comm]; exact Submodule.smul_mem_smul ha Submodule.mem_top
    · intro m₁ m₂ hm₁ hm₂; rw [smul_add]; exact Submodule.add_mem _ hm₁ hm₂

/-- At `k = 0`, `eigenFiltration 𝒪 I 0 = ⊤`. -/
theorem eigenFiltration_zero {r : ℕ} (I : Fin r → Ideal 𝕋) :
    eigenFiltration 𝒪 (M := M) I 0 = ⊤ := by
  ext m; simp only [Submodule.mem_top, iff_true]
  change m ∈ eigenPartialProdIdeal I 0 • (⊤ : Submodule 𝕋 M)
  rw [show eigenPartialProdIdeal I 0 = ⊤ by simp [eigenPartialProdIdeal, Ideal.one_eq_top]]
  exact one_smul 𝕋 m ▸ Submodule.smul_mem_smul Submodule.mem_top Submodule.mem_top

/-- When `∏ j, I j = ⊥`, `eigenFiltration 𝒪 I r = ⊥`. -/
theorem eigenFiltration_last_eq_bot {r : ℕ} {I : Fin r → Ideal 𝕋}
    (hprod : (∏ j : Fin r, I j) = ⊥) : eigenFiltration 𝒪 (M := M) I r = ⊥ := by
  ext m; simp only [Submodule.mem_bot]
  change m ∈ eigenPartialProdIdeal I r • (⊤ : Submodule 𝕋 M) ↔ m = 0
  rw [show eigenPartialProdIdeal I r = ⊥ by
    rw [eigenPartialProdIdeal, show Finset.univ.filter (fun j : Fin r ↦ j.1 < r) = Finset.univ by
      ext j; simp]; exact hprod, Submodule.bot_smul, Submodule.mem_bot]

/-- Step relation `eigenPartialProdIdeal I (k + 1) = I ⟨k, hk⟩ * eigenPartialProdIdeal I k`. -/
theorem eigenPartialProdIdeal_succ {r : ℕ} (I : Fin r → Ideal 𝕋) {k : ℕ} (hk : k < r) :
    eigenPartialProdIdeal I (k + 1) = I ⟨k, hk⟩ * eigenPartialProdIdeal I k := by
  unfold eigenPartialProdIdeal
  rw [show Finset.univ.filter (fun j : Fin r ↦ j.1 < k + 1) =
    insert (⟨k, hk⟩ : Fin r) (Finset.univ.filter (fun j : Fin r ↦ j.1 < k)) by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega, Finset.prod_insert (by simp)]

/-- Step inclusion `F_{k+1} ≤ F_k` and annihilation of the `k`-th graded quotient by `I k`. -/
theorem eigenFiltration_step_le_and_annihilated {r : ℕ} (I : Fin r → Ideal 𝕋) {k : ℕ}
    (hk : k < r) :
    eigenFiltration 𝒪 (M := M) I (k + 1) ≤ eigenFiltration 𝒪 (M := M) I k ∧
      ∀ t ∈ I ⟨k, hk⟩, ∀ m ∈ eigenFiltration 𝒪 (M := M) I k,
        t • m ∈ eigenFiltration 𝒪 (M := M) I (k + 1) := by
  have hmul := eigenPartialProdIdeal_succ I hk
  refine ⟨fun m hm ↦ ?_, fun t ht m hm ↦ ?_⟩
  · change m ∈ eigenPartialProdIdeal I (k + 1) • (⊤ : Submodule 𝕋 M) at hm
    change m ∈ eigenPartialProdIdeal I k • (⊤ : Submodule 𝕋 M)
    exact Submodule.smul_mono_left (hmul ▸ Ideal.mul_le_right) hm
  · change m ∈ eigenPartialProdIdeal I k • (⊤ : Submodule 𝕋 M) at hm
    change t • m ∈ eigenPartialProdIdeal I (k + 1) • (⊤ : Submodule 𝕋 M)
    rw [hmul, mul_smul]; exact Submodule.smul_mem_smul ht hm

/-- **Exact Eigenfield Filtration Length Additivity**: for ideals `I : Fin r → Ideal 𝕋` with
`∏ i, I i = ⊥`, `Module.length 𝒪 M` equals the sum of the lengths of the graded quotients. -/
theorem length_eq_sum_eigenFiltration_graded {r : ℕ} {I : Fin r → Ideal 𝕋}
    (hprod : (∏ j : Fin r, I j) = ⊥) :
    Module.length 𝒪 M = ∑ k : Fin r, Module.length 𝒪
      (eigenFiltration 𝒪 (M := M) I k.1 ⧸
        (eigenFiltration 𝒪 (M := M) I (k.1 + 1)).comap
          (eigenFiltration 𝒪 (M := M) I k.1).subtype) := by
  let F := eigenFiltration 𝒪 (M := M) I
  have hstep (k : ℕ) (hk : k < r) : Module.length 𝒪 (F k) = Module.length 𝒪 (F (k + 1)) +
      Module.length 𝒪 (F k ⧸ (F (k + 1)).comap (F k).subtype) := by
    have hle := (eigenFiltration_step_le_and_annihilated 𝒪 (M := M) I hk).1
    let N := (F (k + 1)).comap (F k).subtype
    let eN : N ≃ₗ[𝒪] F (k + 1) :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩, invFun := fun y ↦ ⟨⟨y.1, hle y.2⟩, y.2⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    rw [← eN.length_eq]
    exact Module.length_eq_add_of_exact N.subtype N.mkQ (Submodule.subtype_injective N)
      (Submodule.mkQ_surjective N) (LinearMap.exact_subtype_mkQ N)
  have hprefix : ∀ (n : ℕ) (_ : n ≤ r), Module.length 𝒪 M = Module.length 𝒪 (F n) +
      ∑ k : Fin n, Module.length 𝒪 (F k.1 ⧸ (F (k.1 + 1)).comap (F k.1).subtype) := by
    intro n; induction n with
    | zero =>
      intro _; simp only [Fin.sum_univ_zero, add_zero]
      rw [show F 0 = ⊤ from eigenFiltration_zero 𝒪 (M := M) I]
      exact Submodule.topEquiv.symm.length_eq
    | succ n ih =>
      intro hn
      rw [ih (Nat.le_of_succ_le hn), hstep n (Nat.lt_of_succ_le hn), Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]; ac_rfl
  have hfinal := hprefix r le_rfl
  rwa [show F r = ⊥ from eigenFiltration_last_eq_bot 𝒪 (M := M) hprod,
    Module.length_bot, zero_add] at hfinal

/-- Exact `𝒪`-length additivity along the eigenfield filtration of an injective `ℤ`-order. -/
theorem length_eq_sum_integralOrder_graded {T : Type*} [Module.Finite ℤ 𝕋] [CommRing T]
    [Algebra ℚ T] [FiniteDimensional ℚ T] [IsReduced T] {ι : 𝕋 →+* T}
    (hι : Function.Injective ι) :
    let I := fun i : Fin (eigenfieldCount T) ↦ RingHom.ker (integralOrderEigenHom ι i)
    Module.length 𝒪 M = ∑ k : Fin (eigenfieldCount T), Module.length 𝒪
      (eigenFiltration 𝒪 (M := M) I k.1 ⧸
        (eigenFiltration 𝒪 (M := M) I (k.1 + 1)).comap
          (eigenFiltration 𝒪 (M := M) I k.1).subtype) :=
  length_eq_sum_eigenFiltration_graded 𝒪 (M := M)
    (iInf_and_prod_ker_integralOrderEigenHom_eq_bot hι).2

end EigenFiltrationLength

/-- Product ideal `∏ i, J i` inside a finite product of rings `∀ i : Fin r, R i`. -/
@[expose] def piIdeal {r : ℕ} {R : Fin r → Type*} [∀ i, CommRing (R i)]
    (J : ∀ i : Fin r, Ideal (R i)) : Ideal (∀ i : Fin r, R i) where
  carrier := {x | ∀ i, x i ∈ J i}
  add_mem' ha hb i := (J i).add_mem (ha i) (hb i)
  zero_mem' i := (J i).zero_mem
  smul_mem' c _ hx i := (J i).mul_mem_left (c i) (hx i)

/-- **Product-Ideal Quotient Length Additivity**: `(∏ i, R i) ⧸ piIdeal J` is `𝒪`-linearly
isomorphic to `∏ i, R i ⧸ J i` and has length `∑ i, Module.length 𝒪 (R i ⧸ J i)`. -/
theorem length_quot_piIdeal_eq_sum (𝒪 : Type*) [CommRing 𝒪] {r : ℕ} (R : Fin r → Type*)
    [∀ i, CommRing (R i)] [∀ i, Algebra 𝒪 (R i)] (J : ∀ i : Fin r, Ideal (R i)) :
    Module.length 𝒪 ((∀ i : Fin r, R i) ⧸ piIdeal J) =
      ∑ i : Fin r, Module.length 𝒪 (R i ⧸ J i) := by
  let f : (∀ i : Fin r, R i) →ₗ[𝒪] (∀ i : Fin r, R i ⧸ J i) :=
    { toFun := fun x i ↦ Ideal.Quotient.mk (J i) (x i)
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun c x ↦ funext fun i ↦ by
        simp only [RingHom.id_apply, Pi.smul_apply, Algebra.smul_def, map_mul]; rfl }
  have hsurj : Function.Surjective f := fun y ↦
    ⟨fun i ↦ Quotient.out (y i), funext fun i ↦ Ideal.Quotient.mk_out (y i)⟩
  have hker : LinearMap.ker f = (piIdeal J).restrictScalars 𝒪 := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.restrictScalars_mem, funext_iff, Pi.zero_apply, f,
      LinearMap.coe_mk, AddHom.coe_mk, Ideal.Quotient.eq_zero_iff_mem]
    rfl
  let e : ((∀ i : Fin r, R i) ⧸ piIdeal J) ≃ₗ[𝒪] (∀ i : Fin r, R i ⧸ J i) :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective f hsurj)
  rw [e.length_eq, Module.length_pi_of_fintype]

/-- **Multi-Eigenfield Norm-Power Divisibility**: if `𝔭 i` lies above a rational prime `ℓ` and
`α i ∈ (𝔭 i).asIdeal ^ m i` for every `i : Fin r`, then `ℓ ^ (∑ i, m i)` divides
`∏ i, (Algebra.norm ℤ (α i)).natAbs`. -/
theorem pow_sum_dvd_prod_natAbs_norm {r ℓ : ℕ} (hℓ : ℓ.Prime)
    (K_f : Fin r → IntermediateField ℚ (AlgebraicClosure ℚ))
    (hK : ∀ i : Fin r, FiniteDimensional ℚ (K_f i))
    (𝔭 : (i : Fin r) → HeightOneSpectrum (𝓞 (K_f i)))
    (h𝔭 : ∀ i : Fin r, (ℓ : 𝓞 (K_f i)) ∈ (𝔭 i).asIdeal)
    (m : Fin r → ℕ) (α : (i : Fin r) → 𝓞 (K_f i))
    (hα : ∀ i : Fin r, α i ∈ (𝔭 i).asIdeal ^ m i) :
    ℓ ^ (∑ i : Fin r, m i) ∣ ∏ i : Fin r, (Algebra.norm ℤ (α i)).natAbs := by
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ ?_
  let _ : FiniteDimensional ℚ (K_f i) := hK i
  let _ : NumberField (K_f i) := numberField_of_finiteDimensional (K_f i)
  exact pow_dvd_natAbs_norm_of_mem_pow_ideal hℓ (h𝔭 i) (hα i)

private abbrev SchurT := TrivSqZeroExt ℚ (Matrix (Fin 2) (Fin 2) ℚ)
private abbrev SchurV := (Fin 2 → ℚ) × (Fin 2 → ℚ)

/-- **Sharpness of Reducedness (Schur's $5$-Dimensional Commutative Subalgebra of
$\mathrm{End}_{\mathbb{Q}}(\mathbb{Q}^4)$)**: dropping `[IsReduced T]` breaks
`finrank ℚ T ≤ finrank ℚ V`; `TrivSqZeroExt ℚ (Matrix (Fin 2) (Fin 2) ℚ)` has dimension `5` and
acts faithfully on `(Fin 2 → ℚ) × (Fin 2 → ℚ)` of dimension `4`. -/
theorem exists_faithful_nonreduced_commAlg_finrank_gt :
    ∃ (T V : Type) (_ : CommRing T) (_ : Algebra ℚ T) (_ : FiniteDimensional ℚ T)
      (_ : AddCommGroup V) (_ : Module ℚ V) (_ : FiniteDimensional ℚ V)
      (_ : Module T V) (_ : IsScalarTower ℚ T V),
      FaithfulSMul T V ∧ ¬ IsReduced T ∧ Module.finrank ℚ V < Module.finrank ℚ T := by
  let eT : SchurT ≃ₗ[ℚ] ℚ × Matrix (Fin 2) (Fin 2) ℚ :=
    { toFun := fun a ↦ (a.fst, a.snd)
      invFun := fun p ↦ TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
      left_inv := fun _ ↦ TrivSqZeroExt.ext (by simp) (by simp)
      right_inv := fun _ ↦ Prod.ext (by simp) (by simp)
      map_add' := fun _ _ ↦ Prod.ext rfl rfl, map_smul' := fun _ _ ↦ Prod.ext rfl rfl }
  let act (a : SchurT) (v : SchurV) : SchurV := (a.fst • v.1 + a.snd.mulVec v.2, a.fst • v.2)
  let instMod : Module SchurT SchurV :=
    { smul := act
      one_smul := fun ⟨u, w⟩ ↦ Prod.ext (by ext i; change (act 1 (u, w)).1 i = _; simp [act])
        (by ext i; change (act 1 (u, w)).2 i = _; simp [act])
      mul_smul := fun a b ⟨u, w⟩ ↦ Prod.ext
        (by ext i; change (act (a * b) (u, w)).1 i = (act a (act b (u, w))).1 i
            simp only [act, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, Pi.add_apply,
              Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
              Matrix.add_apply, Matrix.smul_apply, op_smul_eq_smul]; ring)
        (by ext i; change (act (a * b) (u, w)).2 i = (act a (act b (u, w))).2 i
            simp only [act, TrivSqZeroExt.fst_mul, Pi.smul_apply, smul_eq_mul]; ring)
      smul_zero := fun a ↦ Prod.ext (by ext i; change (act a 0).1 i = _; simp [act])
        (by ext i; change (act a 0).2 i = _; simp [act])
      smul_add := fun a p q ↦ Prod.ext
        (by ext i; change (act a (p + q)).1 i = (act a p).1 i + (act a q).1 i
            simp only [act, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Matrix.mulVec_add]; ring)
        (by ext i; change (act a (p + q)).2 i = (act a p).2 i + (act a q).2 i
            simp only [act, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
      add_smul := fun a b ⟨u, w⟩ ↦ Prod.ext
        (by ext i; change (act (a + b) (u, w)).1 i = (act a (u, w)).1 i + (act b (u, w)).1 i
            simp only [act, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, Pi.add_apply,
              Pi.smul_apply, smul_eq_mul, Matrix.add_mulVec]; ring)
        (by ext i; change (act (a + b) (u, w)).2 i = (act a (u, w)).2 i + (act b (u, w)).2 i
            simp only [act, TrivSqZeroExt.fst_add, Pi.smul_apply, smul_eq_mul]; ring)
      zero_smul := fun v ↦ Prod.ext (by ext i; change (act 0 v).1 i = _; simp [act])
        (by ext i; change (act 0 v).2 i = _; simp [act]) }
  let instTower : IsScalarTower ℚ SchurT SchurV := ⟨fun q a ⟨u, w⟩ ↦ Prod.ext
    (by ext i
        change ((q * a.fst) • u + (q • a.snd).mulVec w) i = q * (a.fst • u + a.snd.mulVec w) i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_mulVec]; ring)
    (by ext i; change (q * a.fst) • w i = q * (a.fst • w i); simp only [smul_eq_mul]; ring)⟩
  have hFaith : FaithfulSMul SchurT SchurV := ⟨fun {a b} hab ↦ by
    have hfst : a.fst = b.fst := by
      have h := congrArg (fun p : SchurV ↦ p.1 0) (hab (fun _ ↦ 1, 0))
      change (act a (fun _ ↦ 1, 0)).1 0 = (act b (fun _ ↦ 1, 0)).1 0 at h; simpa [act] using h
    have hsnd : a.snd = b.snd := by
      ext i j; have h := congrArg (fun p : SchurV ↦ p.1 i) (hab (0, Pi.single j 1))
      change (act a (0, Pi.single j 1)).1 i = (act b (0, Pi.single j 1)).1 i at h
      simpa [act, Matrix.mulVec_single, hfst] using h
    exact TrivSqZeroExt.ext hfst hsnd⟩
  have hNotRed : ¬ IsReduced SchurT := fun _ ↦ by
    have h0 : (TrivSqZeroExt.inr (1 : Matrix (Fin 2) (Fin 2) ℚ) : SchurT) = 0 :=
      IsNilpotent.eq_zero ⟨2, by rw [sq]; exact TrivSqZeroExt.inr_mul_inr ℚ 1 1⟩
    have h10 : (1 : Matrix (Fin 2) (Fin 2) ℚ) = 0 := by simpa using congrArg TrivSqZeroExt.snd h0
    have h00 := congrFun (congrFun h10 0) 0; norm_num at h00
  have hdimT : Module.finrank ℚ SchurT = 5 := by
    rw [eT.finrank_eq, Module.finrank_prod, Module.finrank_self, Module.finrank_matrix]; norm_num
  have hdimV : Module.finrank ℚ SchurV = 4 := by
    rw [Module.finrank_prod, Module.finrank_pi]; norm_num
  exact ⟨SchurT, SchurV, inferInstance, inferInstance, LinearEquiv.finiteDimensional eT.symm,
    inferInstance, inferInstance, inferInstance, instMod, instTower, hFaith, hNotRed, by omega⟩

end SemisimpleHeckeDecomposition

/-! ## Section 2: Effective Congruence Indices, Weyl Dimensions, and Polynomial Rank Bounds -/

section CongruenceIndicesAndWeylBounds

/-- Local split congruence index bound: `#GL_3(𝔽_q) ≤ q^9` for `2 ≤ q`. -/
theorem gl3FqCard_le_pow_nine {q : ℕ} (hq : 2 ≤ q) : gl3FqCard q ≤ q ^ 9 := by
  rw [(gl3FqCard_and_u3Fq2Card_pos q hq).2.1]
  calc (q - 1) * (q ^ 2 - 1) * (q ^ 3 - 1) * q ^ 3
      ≤ q * q ^ 2 * q ^ 3 * q ^ 3 := by gcongr <;> exact Nat.sub_le _ 1
    _ = q ^ 9 := by ring

/-- Local inert congruence index bound: `#U_3(𝔽_{q²}) ≤ 2 * q^9` for `2 ≤ q`. -/
theorem u3Fq2Card_le_two_mul_pow_nine {q : ℕ} (hq : 2 ≤ q) : u3Fq2Card q ≤ 2 * q ^ 9 := by
  obtain ⟨_, _, heuler, hquot⟩ := inertLocalFactor_identities q hq
  have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have h1 : 1 + (q : ℚ)⁻¹ ≤ 3 / 2 := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2) hq2; rw [← inv_eq_one_div] at this
    linarith
  have h2 : 1 - ((q : ℚ) ^ 2)⁻¹ ≤ 1 := sub_le_self _ (inv_nonneg.mpr (sq_nonneg _))
  have h2_nn : 0 ≤ 1 - ((q : ℚ) ^ 2)⁻¹ :=
    sub_nonneg.mpr ((inv_eq_one_div ((q : ℚ) ^ 2)).symm ▸
      div_le_one_of_le₀ (by nlinarith) (by positivity))
  have h3 : 1 + ((q : ℚ) ^ 3)⁻¹ ≤ 9 / 8 := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 8) (by nlinarith : (8 : ℚ) ≤ q ^ 3)
    rw [← inv_eq_one_div] at this; linarith
  have hle2 : inertLocalFactor q ≤ 2 := by
    rw [heuler]
    linarith [mul_le_mul (mul_le_mul h1 h2 h2_nn (by norm_num)) h3 (by positivity) (by norm_num)]
  exact_mod_cast (div_le_iff₀ (pow_pos (by linarith : (0 : ℚ) < q) 9)).mp (hquot ▸ hle2)

/-- Product-over-primes local congruence index bound:
`∏_{p ∈ (2N).primeFactors} (2 * p ^ k) ≤ natRadical (2 * N) ^ (k + 1)`. -/
theorem prod_local_congruence_index_le (N k : ℕ) :
    (∏ p ∈ (2 * N).primeFactors, (2 * p ^ k)) ≤ natRadical (2 * N) ^ (k + 1) := by
  rw [natRadical_def, ← Finset.prod_pow]
  refine Finset.prod_le_prod fun p hp ↦ ?_
  simpa [id_eq, pow_succ'] using
    Nat.mul_le_mul_right (p ^ k) (Nat.prime_of_mem_primeFactors hp).two_le


/-- **Abelian Cyclotomic Conductor Degree Bound**: if `E →ₐ[ℚ] CyclotomicField M ℚ` (`1 ≤ M`),
then `[E : ℚ] ∣ φ(M)` and `[E : ℚ] ≤ M`. -/
theorem finrank_dvd_totient_and_le_of_cyclotomicEmbed (E : Type*) [Field E] [NumberField E]
    {M : ℕ} (hM : 1 ≤ M) (φ : E →ₐ[ℚ] CyclotomicField M ℚ) :
    Module.finrank ℚ E ∣ M.totient ∧ Module.finrank ℚ E ≤ M := by
  have _ : NeZero M := ⟨by omega⟩
  have _ : IsCyclotomicExtension {M} ℚ (CyclotomicField M ℚ) :=
    CyclotomicField.isCyclotomicExtension M ℚ
  let _ : Algebra E (CyclotomicField M ℚ) := φ.toRingHom.toAlgebra
  have _ : IsScalarTower ℚ E (CyclotomicField M ℚ) :=
    IsScalarTower.of_algebraMap_eq fun q ↦ (φ.commutes q).symm
  have hdvd : Module.finrank ℚ E ∣ M.totient := by
    rw [← IsCyclotomicExtension.finrank (CyclotomicField M ℚ)
      (Polynomial.cyclotomic.irreducible_rat (by omega : 0 < M))]
    exact ⟨_, (Module.finrank_mul_finrank ℚ E (CyclotomicField M ℚ)).symm⟩
  exact ⟨hdvd, (Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hdvd).trans (Nat.totient_le M)⟩

/-- Every CM number field `E` satisfies `2 * |InfinitePlace E| = [E : ℚ]`. -/
theorem two_mul_card_infinitePlace_eq_finrank_of_isCMField (E : Type*) [Field E] [NumberField E]
    [IsCMField E] : 2 * Fintype.card (InfinitePlace E) = Module.finrank ℚ E := by
  classical
  have hreal0 : InfinitePlace.nrRealPlaces E = 0 :=
    Fintype.card_eq_zero_iff.mpr ⟨fun ⟨w, hw⟩ ↦
      InfinitePlace.not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w) hw⟩
  have hcard := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces E
  have hrank := InfinitePlace.card_add_two_mul_card_eq_rank E; omega

/-- Discriminant radical monotonicity: if `(discr E).natAbs ∣ N` (`1 ≤ N`), every prime dividing
`(discr E).natAbs` divides `natRadical (2 * N)` and `rad(discr E) ≤ rad(2 * N)`. -/
theorem natRadical_discr_le_natRadical_two_mul (E : Type*) [Field E] [NumberField E] {N : ℕ}
    (hN : 1 ≤ N) (hdiscr : (NumberField.discr E).natAbs ∣ N) :
    (∀ p : ℕ, p.Prime → p ∣ (NumberField.discr E).natAbs → p ∣ natRadical (2 * N)) ∧
      natRadical (NumberField.discr E).natAbs ≤ natRadical (2 * N) :=
  let h2N : 2 * N ≠ 0 := by omega
  ⟨fun _ hp hpd ↦ (prime_dvd_natRadical_iff hp h2N).mpr
      (hpd.trans (hdiscr.trans (dvd_mul_left N 2))),
   natRadical_le_of_prime_dvd_imp h2N fun _ _ hpd ↦ hpd.trans (hdiscr.trans (dvd_mul_left N 2))⟩

/-! ### Weyl Representation Dimension Formulas and Polynomial Bounds -/

/-- Standard odd-weight $U(3)$ algebraic weight `(e, 0, -e)`. -/
@[expose] def u3OddWeight (e : ℕ) : Fin 3 → ℤ := ![(e : ℤ), 0, -(e : ℤ)]

/-- Exact Weyl dimension of `u3OddWeight e`: `weylDim3 (u3OddWeight e) = (e + 1)^3`, and for
`e ≥ 1` it is strictly regular with `(weylDim3 (u3OddWeight e)).toNat ≤ 8 * e ^ 3`. -/
theorem weylDim3_u3OddWeight (e : ℕ) :
    weylDim3 (u3OddWeight e) = ((e : ℤ) + 1) ^ 3 ∧
      (1 ≤ e → IsStrictlyRegularWeight3 (u3OddWeight e) ∧
        (weylDim3 (u3OddWeight e)).toNat ≤ 8 * e ^ 3) := by
  have h2 := two_mul_weylDim3 (u3OddWeight e)
  simp only [u3OddWeight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h2
  have heq : weylDim3 (u3OddWeight e) = ((e : ℤ) + 1) ^ 3 := by
    change weylDim3 ![(e : ℤ), 0, -(e : ℤ)] = _
    linarith [show ((e : ℤ) - 0 + 1) * (0 - -(e : ℤ) + 1) * ((e : ℤ) - -(e : ℤ) + 2) =
      2 * ((e : ℤ) + 1) ^ 3 by ring]
  refine ⟨heq, fun he ↦ ⟨⟨by change -(e : ℤ) < 0; omega, by change (0 : ℤ) < e; omega⟩, ?_⟩⟩
  rw [heq, show ((e : ℤ) + 1) ^ 3 = (((e + 1) ^ 3 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  calc (e + 1) ^ 3 ≤ (2 * e) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ = 8 * e ^ 3 := by ring

/-- **Cubic Weyl Dimension Upper Bound**: any dominant `U(3)` weight `wt` with spread
`wt 0 - wt 2 ≤ c * e` (`1 ≤ e`) satisfies `(weylDim3 wt).toNat ≤ (c + 2) ^ 3 * e ^ 3`. -/
theorem weylDim3_toNat_le_cubic {wt : Fin 3 → ℤ} (hdom : IsDominantWeight3 wt) {c e : ℕ}
    (he : 1 ≤ e) (hspread : wt 0 - wt 2 ≤ (c : ℤ) * (e : ℤ)) :
    (weylDim3 wt).toNat ≤ (c + 2) ^ 3 * e ^ 3 := by
  have h2 := two_mul_weylDim3 wt
  set x : ℤ := wt 0 - wt 1 + 1; set y : ℤ := wt 1 - wt 2 + 1
  have hx : 1 ≤ x := by dsimp [x]; linarith [hdom.2]
  have hy : 1 ≤ y := by dsimp [y]; linarith [hdom.1]
  have hxy : x + y = wt 0 - wt 2 + 2 := by dsimp [x, y]; ring
  have hsum_le : x + y ≤ ((c + 2 : ℕ) : ℤ) * (e : ℤ) := by
    have he1 : (1 : ℤ) ≤ e := by exact_mod_cast he
    push_cast; linarith
  have h8 : 8 * weylDim3 wt ≤ (x + y) ^ 3 := by
    have : 2 * weylDim3 wt = x * y * (x + y) := by rw [h2, hxy]
    nlinarith [sq_nonneg (x - y)]
  have hcube : (x + y) ^ 3 ≤ (((c + 2) ^ 3 * e ^ 3 : ℕ) : ℤ) :=
    (pow_le_pow_left₀ (by linarith) hsum_le 3).trans_eq (by push_cast; ring)
  exact Int.toNat_le.mpr (by linarith)

private theorem det_vandermonde_fin3 (u v w : ℂ) :
    Matrix.det (Matrix.of fun i j : Fin 3 ↦ (![u, v, w] j) ^ (i : ℕ)) =
      (v - u) * (w - u) * (w - v) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]; ring


/-! ### Double-Coset Refinement Scaling & Elementary Lattice-Point Counting -/

/-- **General Double-Coset Cardinality Refinement Bound**: for `K' ≤ K ≤ G` of finite relative
index, `#(Γ \ G / K') ≤ #(Γ \ G / K) * [K : K']`. -/
theorem card_doubleCosets_le_mul_relIndex {G : Type*} [Group G] (Γ K K' : Subgroup G)
    (hKK' : K' ≤ K) [Finite (K ⧸ K'.subgroupOf K)]
    [Fintype (DoubleCoset.Quotient (Γ : Set G) K)]
    [Fintype (DoubleCoset.Quotient (Γ : Set G) K')] :
    Fintype.card (DoubleCoset.Quotient (Γ : Set G) K') ≤
      Fintype.card (DoubleCoset.Quotient (Γ : Set G) K) * K'.relIndex K := by
  classical
  let _ : Fintype (K ⧸ K'.subgroupOf K) := Fintype.ofFinite _
  let _ : ∀ q : DoubleCoset.Quotient (Γ : Set G) K,
      Fintype (MulAction.orbitRel.Quotient (pullbackStab Γ K q.out) (K ⧸ K'.subgroupOf K)) :=
    fun _ ↦ Fintype.ofFinite _
  rw [← Fintype.card_congr (doubleCosetRefinementEquiv Γ K K' hKK'), Fintype.card_sigma]
  exact (Finset.sum_le_sum fun _ _ ↦
    Fintype.card_le_of_surjective Quotient.mk'' Quotient.mk''_surjective).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Subgroup.relIndex,
        Subgroup.index, Nat.card_eq_fintype_card])

/-- **Algebraic Modular Form Space Dimension Bound**:
`dim_ℂ (AlgModFormSpace I Γ ρ) ≤ |I| * dim_ℂ V`. -/
theorem finrank_algModFormSpace_le_card_mul (I : Type*) [Fintype I] (Γ : I → Type*)
    [∀ i, Group (Γ i)] {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : ∀ i, Γ i →* (V →ₗ[ℂ] V)) :
    Module.finrank ℂ (AlgModFormSpace I Γ ρ) ≤ Fintype.card I * Module.finrank ℂ V := by
  rw [finrank_algModFormSpace_eq_sum_fiber_finrank]
  exact (Finset.sum_le_sum fun _ _ ↦ Submodule.finrank_le _).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul])

private theorem floor_box_coord_bounds {x : ℝ} {B : ℕ} (hx : |x| ≤ (B : ℝ)) :
    0 ≤ ⌊2 * x⌋ + 2 * (B : ℤ) ∧ ⌊2 * x⌋ + 2 * (B : ℤ) < (4 * B + 1 : ℕ) := by
  have hf1 : -(2 * (B : ℤ)) ≤ ⌊2 * x⌋ :=
    Int.le_floor.mpr (by push_cast; linarith [(abs_le.mp hx).1])
  have hf2 : ⌊2 * x⌋ ≤ 2 * (B : ℤ) :=
    Int.floor_le_iff.mpr (by push_cast; linarith [(abs_le.mp hx).2])
  exact ⟨by omega, by push_cast; omega⟩

/-- **Elementary Pigeonhole Integral Lattice-Point Bound**: in any number field `E`, the set of
integers `a ∈ 𝓞 E` with `‖φ a‖ ≤ B` for every `φ : E →+* ℂ` is finite of cardinality at most
`(4 * B + 1) ^ (2 * [E : ℚ])`. -/
theorem finite_and_card_bounded_ringOfIntegers_le (E : Type*) [Field E] [NumberField E] (B : ℕ) :
    let S := {a : 𝓞 E | ∀ φ : E →+* ℂ, ‖φ (algebraMap (𝓞 E) E a)‖ ≤ (B : ℝ)}
    S.Finite ∧ Nat.card S ≤ (4 * B + 1) ^ (2 * Module.finrank ℚ E) := by
  classical
  intro S
  let Box := (E →+* ℂ) → Fin (4 * B + 1) × Fin (4 * B + 1)
  have hre (a : S) (φ : E →+* ℂ) :=
    floor_box_coord_bounds ((Complex.abs_re_le_norm _).trans (a.2 φ))
  have him (a : S) (φ : E →+* ℂ) :=
    floor_box_coord_bounds ((Complex.abs_im_le_norm _).trans (a.2 φ))
  let f : S → Box := fun a φ ↦
    (⟨(⌊2 * (φ (algebraMap (𝓞 E) E a.1)).re⌋ + 2 * (B : ℤ)).toNat,
      (Int.toNat_lt (hre a φ).1).mpr (hre a φ).2⟩,
     ⟨(⌊2 * (φ (algebraMap (𝓞 E) E a.1)).im⌋ + 2 * (B : ℤ)).toNat,
      (Int.toNat_lt (him a φ).1).mpr (him a φ).2⟩)
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    apply Subtype.ext; by_contra hne
    have hsub_ne : a.1 - b.1 ≠ 0 := sub_ne_zero.mpr hne
    have hhalf {x y : ℝ} (h : ⌊2 * x⌋ = ⌊2 * y⌋) : |x - y| < 1 / 2 := by
      have hx1 := Int.floor_le (2 * x); have hx2 := Int.lt_floor_add_one (2 * x)
      have hy1 := Int.floor_le (2 * y); have hy2 := Int.lt_floor_add_one (2 * y)
      rw [h] at hx1 hx2; exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hnorm_lt (φ : E →+* ℂ) : ‖φ (algebraMap (𝓞 E) E (a.1 - b.1))‖ < 1 := by
      have hφ := congrFun hab φ
      have hre_eq : ⌊2 * (φ (algebraMap (𝓞 E) E a.1)).re⌋ =
          ⌊2 * (φ (algebraMap (𝓞 E) E b.1)).re⌋ := by
        have h := congrArg (fun p : Fin (4 * B + 1) × Fin (4 * B + 1) ↦ (p.1.1 : ℤ)) hφ
        dsimp only [f] at h
        rw [Int.toNat_of_nonneg (hre a φ).1, Int.toNat_of_nonneg (hre b φ).1] at h; omega
      have him_eq : ⌊2 * (φ (algebraMap (𝓞 E) E a.1)).im⌋ =
          ⌊2 * (φ (algebraMap (𝓞 E) E b.1)).im⌋ := by
        have h := congrArg (fun p : Fin (4 * B + 1) × Fin (4 * B + 1) ↦ (p.2.1 : ℤ)) hφ
        dsimp only [f] at h
        rw [Int.toNat_of_nonneg (him a φ).1, Int.toNat_of_nonneg (him b φ).1] at h; omega
      set z := φ (algebraMap (𝓞 E) E (a.1 - b.1))
      nlinarith [norm_nonneg z, Complex.sq_norm z, Complex.normSq_apply z,
        abs_lt.mp (by simpa [z] using hhalf hre_eq : |z.re| < 1 / 2),
        abs_lt.mp (by simpa [z] using hhalf him_eq : |z.im| < 1 / 2)]
    obtain ⟨φ₀⟩ := (inferInstance : Nonempty (E →+* ℂ))
    have hprod_lt : (∏ φ : E →+* ℂ, ‖φ (algebraMap (𝓞 E) E (a.1 - b.1))‖) < 1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ φ₀)]
      have hrest : (∏ φ ∈ Finset.univ.erase φ₀, ‖φ (algebraMap (𝓞 E) E (a.1 - b.1))‖) ≤ 1 := by
        refine Finset.induction_on (Finset.univ.erase φ₀) (by simp) fun ψ s hψ ih ↦ ?_
        rw [Finset.prod_insert hψ]
        have hs0 : 0 ≤ ∏ φ ∈ s, ‖φ (algebraMap (𝓞 E) E (a.1 - b.1))‖ :=
          Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
        nlinarith [hnorm_lt ψ, norm_nonneg (ψ (algebraMap (𝓞 E) E (a.1 - b.1)))]
      have hrest_nn : 0 ≤ ∏ φ ∈ Finset.univ.erase φ₀, ‖φ (algebraMap (𝓞 E) E (a.1 - b.1))‖ :=
        Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
      nlinarith [hnorm_lt φ₀, norm_nonneg (φ₀ (algebraMap (𝓞 E) E (a.1 - b.1)))]
    have hnorm_eq : (((Algebra.norm ℤ (a.1 - b.1)).natAbs : ℕ) : ℝ) =
        ∏ φ : E →+* ℂ, ‖φ (algebraMap (𝓞 E) E (a.1 - b.1))‖ := by
      have h1 := congrArg norm (Algebra.norm_eq_prod_embeddings ℚ ℂ
        (algebraMap (𝓞 E) E (a.1 - b.1)))
      rw [norm_prod, ← Fintype.prod_equiv (RingHom.equivRatAlgHom E ℂ)
        (fun φ : E →+* ℂ ↦ ‖φ (algebraMap (𝓞 E) E (a.1 - b.1))‖) _ fun _ ↦ rfl] at h1
      exact (by rw [Complex.norm_ratCast, ← Algebra.coe_norm_int, Rat.cast_intCast, ← Int.cast_abs,
        ← Int.natCast_natAbs]; rfl : ‖(Algebra.norm ℚ (algebraMap (𝓞 E) E (a.1 - b.1)) : ℂ)‖ =
        (((Algebra.norm ℤ (a.1 - b.1)).natAbs : ℕ) : ℝ)).symm.trans h1
    have hpos : 1 ≤ (Algebra.norm ℤ (a.1 - b.1)).natAbs :=
      Int.natAbs_pos.mpr fun h0 ↦ RingOfIntegers.coe_ne_zero_iff.mpr hsub_ne
        (Algebra.norm_eq_zero_iff.mp (by rw [← Algebra.coe_norm_int, h0, Int.cast_zero]))
    linarith [(by exact_mod_cast hpos : (1 : ℝ) ≤ (((Algebra.norm ℤ (a.1 - b.1)).natAbs : ℕ) : ℝ))]
  exact ⟨Set.finite_coe_iff.mp (Finite.of_injective f hf_inj),
    (Nat.card_le_card_of_injective f hf_inj).trans_eq (by
      rw [Nat.card_eq_fintype_card, Fintype.card_pi]
      simp only [Fintype.card_prod, Fintype.card_fin, Finset.prod_const, Finset.card_univ,
        Embeddings.card E ℂ, ← sq, ← pow_mul])⟩

/-- **Sharpness of Degree Dependence**: the weight-$1$ Weyl dimension product `8^f` across `f`
infinite places cannot be bounded by any polynomial `C * (2 * f)^B` uniformly in `f ≥ 1`. -/
theorem not_exists_uniform_poly_bound_weylDim_in_degree :
    ¬ ∃ C B : ℕ, ∀ f : ℕ, 1 ≤ f →
      (∏ _τ : Fin f, (weylDim3 (u3OddWeight 1)).toNat) ≤ C * (2 * f) ^ B := by
  rintro ⟨C, B, hCB⟩
  refine not_exists_poly_bound_compositum_two_pow ⟨C * 2 ^ B, B, fun f hf ↦ ?_⟩
  have h1 := hCB f hf
  have hw1 : (weylDim3 (u3OddWeight 1)).toNat = 8 := by rw [(weylDim3_u3OddWeight 1).1]; norm_num
  simp only [hw1, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1 ⊢
  calc 2 ^ f ≤ 8 ^ f := Nat.pow_le_pow_left (by omega) f
    _ ≤ C * (2 * f) ^ B := h1
    _ = C * 2 ^ B * f ^ B := by rw [mul_pow]; ring

end CongruenceIndicesAndWeylBounds

/-! ## Section 3: Complex Embeddings, Steiner Deltoid Criterion, and Temperedness -/

section SU3TraceAndTemperedBridge

/-- Predicate asserting that `z : ℂ` lies in the trace image of `SU(3)` (the Steiner deltoid):
`z = α₀ + α₁ + α₂` for unit-circle numbers `αᵢ` with `α₀ α₁ α₂ = 1`. -/
@[expose] def IsSU3Trace (z : ℂ) : Prop :=
  ∃ α : Fin 3 → ℂ,
    (∏ i : Fin 3, α i = 1) ∧ (∀ i : Fin 3, ‖α i‖ = 1) ∧ ∑ i : Fin 3, α i = z

/-- The monic reciprocal cubic `X³ - z X² + star z · X - 1 ∈ ℂ[X]`. -/
@[expose] def su3ReciprocalCubic (z : ℂ) : Polynomial ℂ :=
  X ^ 3 - C z * X ^ 2 + C (star z) * X - 1

/-- **Unit-Disk Inclusion into the Steiner Deltoid**: `‖z‖ ≤ 1 → IsSU3Trace z`. -/
theorem isSU3Trace_of_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) : IsSU3Trace z := by
  let cis (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)
  have hcis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
    simp only [cis, ← Complex.exp_add]; congr 1; push_cast; ring
  let g : ℝ → ℝ := fun s ↦ (z * cis (-s)).im + Real.sin (3 * s)
  have him_le (s : ℝ) : |(z * cis (-s)).im| ≤ 1 := (Complex.abs_im_le_norm _).trans <| by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hz
  have hg_lo : 0 ≤ g (Real.pi / 6) := by
    dsimp only [g]; rw [show 3 * (Real.pi / 6) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    linarith [(abs_le.mp (him_le (Real.pi / 6))).1]
  have hg_hi : g (Real.pi / 2) ≤ 0 := by
    dsimp only [g]
    rw [show 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
    linarith [(abs_le.mp (him_le (Real.pi / 2))).2]
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc'
    (by linarith [Real.pi_pos] : Real.pi / 6 ≤ Real.pi / 2)
    (by unfold g cis; fun_prop : Continuous g).continuousOn ⟨hg_hi, hg_lo⟩
  let w : ℂ := z * cis (-s) - cis (-3 * s)
  have hw_im : w.im = 0 := by
    dsimp only [w, cis]
    rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im, show -3 * s = -(3 * s) by ring, Real.sin_neg]
    linarith [hs]
  have hw_norm : |w.re| ≤ 2 := (Complex.abs_re_le_norm w).trans <| (norm_sub_le _ _).trans <| by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one]; linarith
  let d : ℝ := Real.arccos (w.re / 2)
  have hcos_d : Real.cos d = w.re / 2 :=
    Real.cos_arccos (by linarith [(abs_le.mp hw_norm).1]) (by linarith [(abs_le.mp hw_norm).2])
  have hsum_d : cis d + cis (-d) = w := by
    rw [← (Complex.ext rfl (by simp [hw_im]) : (w.re : ℂ) = w)]
    exact Complex.ext
      (by simp only [cis, Complex.add_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
            Complex.ofReal_re, hcos_d]; ring)
      (by simp only [cis, Complex.add_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg,
            Complex.ofReal_im]; ring)
  refine ⟨![cis (s + d), cis (s - d), cis (-2 * s)], ?_,
    fun i ↦ by fin_cases i <;> exact Complex.norm_exp_ofReal_mul_I _, ?_⟩
  · rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← hcis_add]
    rw [show s + d + (s - d) + -2 * s = 0 by ring]; simp [cis]
  · rw [Fin.sum_univ_three]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hcis_add s d, show s - d = s + (-d) by ring, hcis_add s (-d),
      show -2 * s = s + (-3 * s) by ring, hcis_add s (-3 * s), ← mul_add, ← mul_add, hsum_d]
    dsimp only [w]
    rw [sub_add_cancel, ← mul_assoc, mul_comm (cis s) z, mul_assoc, ← hcis_add, add_neg_cancel]
    simp [cis]

private theorem norm_eq_one_inv_eq_star {u : ℂ} (hu : ‖u‖ = 1) : u⁻¹ = star u :=
  inv_eq_of_mul_eq_one_right (by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num)

private theorem su3_esymm2_eq_star {α : Fin 3 → ℂ} {z : ℂ} (hprod : ∏ i : Fin 3, α i = 1)
    (hnorm : ∀ i : Fin 3, ‖α i‖ = 1) (hsum : ∑ i : Fin 3, α i = z) :
    α 0 * α 1 + α 1 * α 2 + α 2 * α 0 = star z := by
  rw [Fin.prod_univ_three] at hprod; rw [Fin.sum_univ_three] at hsum
  have h01 : α 0 * α 1 = star (α 2) :=
    (norm_eq_one_inv_eq_star (hnorm 2)) ▸ eq_inv_of_mul_eq_one_left (by linear_combination hprod)
  have h12 : α 1 * α 2 = star (α 0) :=
    (norm_eq_one_inv_eq_star (hnorm 0)) ▸ eq_inv_of_mul_eq_one_right (by linear_combination hprod)
  have h20 : α 2 * α 0 = star (α 1) :=
    (norm_eq_one_inv_eq_star (hnorm 1)) ▸ eq_inv_of_mul_eq_one_right (by linear_combination hprod)
  rw [h01, h12, h20, ← star_add, ← star_add, show α 2 + α 0 + α 1 = z by linear_combination hsum]

/-- **Exact Real-Axis Steiner Deltoid Characterization**:
`IsSU3Trace (x : ℂ) ↔ -1 ≤ x ∧ x ≤ 3`. -/
theorem isSU3Trace_ofReal_iff (x : ℝ) : IsSU3Trace (x : ℂ) ↔ -1 ≤ x ∧ x ≤ 3 := by
  constructor
  · rintro ⟨α, hprod, hnorm, hsum⟩
    have hstar : α 0 * α 1 + α 1 * α 2 + α 2 * α 0 = (x : ℂ) := by
      simpa using su3_esymm2_eq_star hprod hnorm hsum
    rw [Fin.prod_univ_three] at hprod; rw [Fin.sum_univ_three] at hsum
    have hfac : (1 - α 0) * (1 - α 1) * (1 - α 2) = 0 := by linear_combination -hsum + hstar - hprod
    have h1_pair {a b : ℂ} (hab : a * b = 1) (ha : ‖a‖ = 1) (hsum' : 1 + a + b = (x : ℂ)) :
        -1 ≤ x ∧ x ≤ 3 := by
      have hre := congrArg Complex.re
        (((norm_eq_one_inv_eq_star ha) ▸ eq_inv_of_mul_eq_one_right hab : b = star a) ▸ hsum')
      simp only [Complex.add_re, Complex.one_re, Complex.star_def, Complex.conj_re,
        Complex.ofReal_re] at hre
      have ha_re := abs_le.mp ((Complex.abs_re_le_norm a).trans ha.le)
      exact ⟨by linarith [ha_re.1], by linarith [ha_re.2]⟩
    rcases mul_eq_zero.mp hfac with h01 | h2
    · rcases mul_eq_zero.mp h01 with h0 | h1
      · have ha0 : α 0 = 1 := (sub_eq_zero.mp h0).symm
        exact h1_pair (by rw [ha0, one_mul] at hprod; exact hprod) (hnorm 1) (ha0 ▸ hsum)
      · have ha1 : α 1 = 1 := (sub_eq_zero.mp h1).symm
        exact h1_pair (by rw [ha1, mul_one] at hprod; exact hprod) (hnorm 0)
          (by rw [ha1] at hsum; linear_combination hsum)
    · have ha2 : α 2 = 1 := (sub_eq_zero.mp h2).symm
      exact h1_pair (by rw [ha2, mul_one] at hprod; exact hprod) (hnorm 0)
        (by rw [ha2] at hsum; linear_combination hsum)
  · rintro ⟨hlo, hhi⟩
    let d : ℝ := Real.arccos ((x - 1) / 2)
    have hcos : Real.cos d = (x - 1) / 2 := Real.cos_arccos (by linarith) (by linarith)
    refine ⟨![1, Complex.exp ((d : ℂ) * Complex.I),
        Complex.exp (((-d : ℝ) : ℂ) * Complex.I)], ?_, ?_, ?_⟩
    · rw [Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul,
        ← Complex.exp_add]
      rw [show (d : ℂ) * Complex.I + ((-d : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring,
        Complex.exp_zero]
    · intro i; fin_cases i
      · exact norm_one
      · exact Complex.norm_exp_ofReal_mul_I d
      · exact Complex.norm_exp_ofReal_mul_I (-d)
    · rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact Complex.ext
        (by simp only [Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
              Complex.ofReal_re, hcos]; ring)
        (by simp only [Complex.add_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg,
              Complex.ofReal_im]; ring)

private theorem su3ReciprocalCubic_monic_natDegree (z : ℂ) :
    (su3ReciprocalCubic z).Monic ∧ (su3ReciprocalCubic z).natDegree = 3 := by
  have h1 : (-C z * X ^ 2 : Polynomial ℂ).natDegree ≤ 2 := natDegree_mul_le.trans (by simp)
  have h2 : (C (star z) * X : Polynomial ℂ).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
  have hdeg_lo : (-C z * X ^ 2 + C (star z) * X - 1 : Polynomial ℂ).natDegree < 3 := by
    have h12 := (natDegree_add_le (-C z * X ^ 2) (C (star z) * X)).trans (max_le h1 (by omega))
    have h123 := (natDegree_sub_le _ (1 : Polynomial ℂ)).trans (max_le h12 (by simp)); omega
  rw [show su3ReciprocalCubic z = X ^ 3 + (-C z * X ^ 2 + C (star z) * X - 1) by
    unfold su3ReciprocalCubic; ring]
  have hdegX3 : (X ^ 3 : Polynomial ℂ).natDegree = 3 := natDegree_X_pow 3
  have hlt : (-C z * X ^ 2 + C (star z) * X - 1 : Polynomial ℂ).natDegree <
      (X ^ 3 : Polynomial ℂ).natDegree := hdegX3.symm ▸ hdeg_lo
  exact ⟨(monic_X_pow 3).add_of_left (degree_lt_degree hlt),
    (natDegree_add_eq_left_of_natDegree_lt hlt).trans hdegX3⟩

/-- **Exact Reciprocal-Cubic Characterization of `IsSU3Trace`**: `z : ℂ` lies in the `SU(3)`
trace image iff every root `w : ℂ` of `su3ReciprocalCubic z` satisfies `‖w‖ = 1`. -/
theorem isSU3Trace_iff_cubic_roots_norm_one (z : ℂ) :
    IsSU3Trace z ↔ ∀ w : ℂ, (su3ReciprocalCubic z).IsRoot w → ‖w‖ = 1 := by
  constructor
  · rintro ⟨α, hprod, hnorm, hsum⟩ w hw
    have hstar := su3_esymm2_eq_star hprod hnorm hsum
    rw [Fin.prod_univ_three] at hprod; rw [Fin.sum_univ_three] at hsum
    have hfac : su3ReciprocalCubic z = (X - C (α 0)) * (X - C (α 1)) * (X - C (α 2)) := by
      unfold su3ReciprocalCubic; rw [← C_1, ← hstar, ← hsum, ← hprod]
      simp only [map_add, map_mul]; ring
    rw [Polynomial.IsRoot, hfac, eval_mul, eval_mul, eval_sub, eval_sub, eval_sub, eval_X,
      eval_C, eval_C, eval_C] at hw
    rcases mul_eq_zero.mp hw with h01 | h2
    · rcases mul_eq_zero.mp h01 with h0 | h1
      · exact (sub_eq_zero.mp h0).symm ▸ hnorm 0
      · exact (sub_eq_zero.mp h1).symm ▸ hnorm 1
    · exact (sub_eq_zero.mp h2).symm ▸ hnorm 2
  · intro hroots
    obtain ⟨hmon, hdeg⟩ := su3ReciprocalCubic_monic_natDegree z
    have hsplits : (su3ReciprocalCubic z).Splits := IsAlgClosed.splits _
    obtain ⟨a, b, c, hroots_eq⟩ := Multiset.card_eq_three.mp
      (Polynomial.Splits.natDegree_eq_card_roots hsplits ▸ hdeg)
    have hfac : su3ReciprocalCubic z = (X - C a) * (X - C b) * (X - C c) := by
      simpa [hroots_eq, mul_assoc] using hsplits.eq_prod_roots_of_monic hmon
    have hmem_norm : ∀ u ∈ ({a, b, c} : Multiset ℂ), ‖u‖ = 1 := fun u hu ↦
      hroots u ((Polynomial.mem_roots hmon.ne_zero).mp (hroots_eq.symm ▸ hu))
    have hR : (X - C a) * (X - C b) * (X - C c) =
        X ^ 3 - C (a + b + c) * X ^ 2 + C (a * b + b * c + c * a) * X - C (a * b * c) := by
      simp only [map_add, map_mul]; ring
    have hc2 := congrArg (fun p : Polynomial ℂ ↦ p.coeff 2) (hfac.trans hR)
    have hc0 := congrArg (fun p : Polynomial ℂ ↦ p.coeff 0) (hfac.trans hR)
    unfold su3ReciprocalCubic at hc2 hc0
    simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C,
      coeff_one] at hc2 hc0
    norm_num at hc2 hc0
    refine ⟨![a, b, c], ?_, fun i ↦ by fin_cases i <;> exact hmem_norm _ (by simp), ?_⟩
    · rw [Fin.prod_univ_three]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; exact hc0.symm
    · rw [Fin.sum_univ_three]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; linear_combination hc2

/-- Equivalent reformulation of `IsTemperedU3HeckeEigenvalues N e A` via `IsSU3Trace`. -/
theorem isTemperedU3HeckeEigenvalues_iff_isSU3Trace {K : Type*} [Field K] (N e : ℕ)
    (A : ℕ → 𝓞 K) :
    IsTemperedU3HeckeEigenvalues N e A ↔
      ∀ (φ : K →+* ℂ) {q : ℕ}, q.Prime → ¬ (q ∣ 2 * N) →
        IsSU3Trace (φ (algebraMap (𝓞 K) K (A q)) / (q : ℂ) ^ e) := by
  rw [isTemperedU3HeckeEigenvalues_def]
  refine forall_congr' fun _ ↦ forall_congr' fun q ↦ imp_congr_right fun hq ↦
    imp_congr_right fun _ ↦ ?_
  have hqe_ne : (q : ℂ) ^ e ≠ 0 := pow_ne_zero e (Nat.cast_ne_zero.mpr hq.ne_zero)
  refine exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [eq_div_iff hqe_ne, mul_comm, eq_comm]

/-- **Bounded Complex Embeddings ⇒ `IsTemperedU3HeckeEigenvalues`**: `‖φ (A q)‖ ≤ q ^ e`
for all `φ : K →+* ℂ` and primes `q ∤ 2 N` implies `IsTemperedU3HeckeEigenvalues N e A`. -/
theorem isTemperedU3HeckeEigenvalues_of_norm_le_pow {K : Type*} [Field K] {N e : ℕ}
    {A : ℕ → 𝓞 K}
    (hbnd : ∀ (φ : K →+* ℂ) {q : ℕ}, q.Prime → ¬ (q ∣ 2 * N) →
      ‖φ (algebraMap (𝓞 K) K (A q))‖ ≤ (q : ℝ) ^ e) :
    IsTemperedU3HeckeEigenvalues N e A := by
  rw [isTemperedU3HeckeEigenvalues_iff_isSU3Trace]; intro φ q hq hqN
  refine isSU3Trace_of_norm_le_one ?_
  rw [norm_div, norm_pow, Complex.norm_natCast]
  exact div_le_one_of_le₀ (hbnd φ hq hqN) (by positivity)

/-- **Real Bounded Embeddings ⇒ `IsTemperedU3HeckeEigenvalues`**: real `φ (A q) ∈ [-q^e, 3 q^e]`
for all `φ` and primes `q ∤ 2 N` implies `IsTemperedU3HeckeEigenvalues N e A`. -/
theorem isTemperedU3HeckeEigenvalues_of_real_Icc {K : Type*} [Field K] {N e : ℕ} {A : ℕ → 𝓞 K}
    (hreal : ∀ (φ : K →+* ℂ) {q : ℕ}, q.Prime → ¬ (q ∣ 2 * N) →
      (φ (algebraMap (𝓞 K) K (A q))).im = 0 ∧
        -((q : ℝ) ^ e) ≤ (φ (algebraMap (𝓞 K) K (A q))).re ∧
          (φ (algebraMap (𝓞 K) K (A q))).re ≤ 3 * (q : ℝ) ^ e) :
    IsTemperedU3HeckeEigenvalues N e A := by
  rw [isTemperedU3HeckeEigenvalues_iff_isSU3Trace]; intro φ q hq hqN
  obtain ⟨him, hlo, hhi⟩ := hreal φ hq hqN
  have hqe_pos : (0 : ℝ) < (q : ℝ) ^ e := pow_pos (by exact_mod_cast hq.pos) e
  have hcast : φ (algebraMap (𝓞 K) K (A q)) / (q : ℂ) ^ e =
      (((φ (algebraMap (𝓞 K) K (A q))).re / (q : ℝ) ^ e : ℝ) : ℂ) := by
    conv_lhs => rw [(Complex.ext rfl (by simp [him]) :
      φ (algebraMap (𝓞 K) K (A q)) = (((φ (algebraMap (𝓞 K) K (A q))).re : ℝ) : ℂ))]
    rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [hcast, isSU3Trace_ofReal_iff]
  exact ⟨(le_div_iff₀ hqe_pos).mpr (by linarith), (div_le_iff₀ hqe_pos).mpr (by linarith)⟩

/-- **Exact Reciprocal-Cubic Criterion for `IsTemperedU3HeckeEigenvalues`**: `A` is tempered iff
every root of `su3ReciprocalCubic (φ (A q) / q ^ e)` lies on the unit circle. -/
theorem isTemperedU3HeckeEigenvalues_iff_cubic_roots_norm_one {K : Type*} [Field K] (N e : ℕ)
    (A : ℕ → 𝓞 K) :
    IsTemperedU3HeckeEigenvalues N e A ↔
      ∀ (φ : K →+* ℂ) {q : ℕ}, q.Prime → ¬ (q ∣ 2 * N) → ∀ w : ℂ,
        (su3ReciprocalCubic (φ (algebraMap (𝓞 K) K (A q)) / (q : ℂ) ^ e)).IsRoot w → ‖w‖ = 1 := by
  rw [isTemperedU3HeckeEigenvalues_iff_isSU3Trace]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ isSU3Trace_iff_cubic_roots_norm_one _

/-- **Bridge from `RogawskiSatakeBound.IsTemperedSatake3`**: if `φ (A q) = q^e * heckeElem1 α`
for a unit-circle Satake triple with `heckeElem3 α = 1`, then `IsTemperedU3HeckeEigenvalues`. -/
theorem isTemperedU3HeckeEigenvalues_of_isTemperedSatake3 {K : Type*} [Field K] {N e : ℕ}
    {A : ℕ → 𝓞 K}
    (hsat : ∀ (φ : K →+* ℂ) {q : ℕ}, q.Prime → ¬ (q ∣ 2 * N) →
      ∃ α : Fin 3 → ℂˣ, IsTemperedSatake3 1 α ∧ heckeElem3 α = 1 ∧
        φ (algebraMap (𝓞 K) K (A q)) = (q : ℂ) ^ e * heckeElem1 α) :
    IsTemperedU3HeckeEigenvalues N e A := by
  rw [isTemperedU3HeckeEigenvalues_def]; intro φ q hq hqN
  obtain ⟨α, htemp, hdet, htr⟩ := hsat φ hq hqN
  refine ⟨fun i ↦ (α i : ℂ), ?_, fun i ↦ htemp i, by rw [htr, heckeElem1_eq_sum]⟩
  have h3 := congrArg Units.val (heckeElem3_eq_prod α)
  rw [hdet, Units.val_one] at h3; simpa [Units.val_mul, Fin.prod_univ_three] using h3.symm

/-- **Descent Preservation of Temperedness**: `IsTemperedU3HeckeEigenvalues N e A` descends to
`HeckeTraceSubfield.descendIntegralTrace L A` whenever `L` contains all primes `q ∤ 2 N`. -/
theorem isTemperedU3HeckeEigenvalues_descendIntegralTrace
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} [FiniteDimensional ℚ K] {N e : ℕ}
    {L : ℕ → Prop} (hL : ∀ q : ℕ, q.Prime → ¬ (q ∣ 2 * N) → L q)
    {A : ℕ → 𝓞 K} (hA : IsTemperedU3HeckeEigenvalues N e A) :
    IsTemperedU3HeckeEigenvalues N e (descendIntegralTrace L A) := by
  rw [isTemperedU3HeckeEigenvalues_def]; intro φ₀ q hq hqN
  let K₀ := generatedCoeffField L A
  let _ : Algebra K₀ K := (coeffFieldInclusion L A).toRingHom.toAlgebra
  have _ : IsScalarTower ℚ K₀ K :=
    IsScalarTower.of_algebraMap_eq fun r ↦ ((coeffFieldInclusion L A).commutes r).symm
  have _ : Module.Finite K₀ K := Module.Finite.of_restrictScalars_finite ℚ K₀ K
  have _ : Algebra.IsAlgebraic K₀ K := Algebra.IsAlgebraic.of_finite K₀ K
  let _ : Algebra K₀ ℂ := φ₀.toAlgebra
  let φ : K →+* ℂ := (IsAlgClosed.lift (R := K₀) (S := K) (M := ℂ)).toRingHom
  have hcomp : ∀ x : K₀, φ (coeffFieldInclusion L A x) = φ₀ x :=
    (IsAlgClosed.lift (R := K₀) (S := K) (M := ℂ)).commutes
  obtain ⟨α, hprod, hnorm, hmap⟩ := (isTemperedU3HeckeEigenvalues_def N e A).mp hA φ hq hqN
  refine ⟨α, hprod, hnorm, ?_⟩
  rw [← hcomp, ← coe_ringOfIntegersInclusion L A,
    ringOfIntegersInclusion_descendIntegralTrace L A (hL q hq hqN)]
  exact hmap

/-- **Sharpness Counterexample Refuting Naive Triangle-Bound Relaxation**: for `1 ≤ N`,
`A(q) = -2 * q^e` satisfies `‖φ (A q)‖ = 2 * q^e ≤ 3 * q^e` yet fails temperedness. -/
theorem not_isTemperedU3HeckeEigenvalues_neg_two_mul_pow {N : ℕ} (hN : 1 ≤ N) (e : ℕ) :
    let A : ℕ → 𝓞 ℚ := fun q ↦ -(2 : 𝓞 ℚ) * (q : 𝓞 ℚ) ^ e
    (∀ (φ : ℚ →+* ℂ) (q : ℕ), ‖φ (algebraMap (𝓞 ℚ) ℚ (A q))‖ = 2 * (q : ℝ) ^ e) ∧
      ¬ IsTemperedU3HeckeEigenvalues N e A := by
  intro A; refine ⟨fun φ q ↦ ?_, fun htemp ↦ ?_⟩
  · dsimp only [A]
    rw [map_mul, map_neg, map_ofNat, map_pow, map_natCast, map_mul, map_neg, map_ofNat, map_pow,
      map_natCast, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow, Complex.norm_natCast]
  · obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (2 * N + 1)
    have hqN : ¬ (q ∣ 2 * N) := fun hdvd ↦ by
      have := Nat.le_of_dvd (by omega : 0 < 2 * N) hdvd; omega
    have hsu3 := (isTemperedU3HeckeEigenvalues_iff_isSU3Trace N e A).mp htemp
      (algebraMap ℚ ℂ) hq_prime hqN
    have hval : algebraMap ℚ ℂ (algebraMap (𝓞 ℚ) ℚ (A q)) / (q : ℂ) ^ e = ((-2 : ℝ) : ℂ) := by
      dsimp only [A]; simp only [map_mul, map_neg, map_ofNat, map_pow, map_natCast]
      rw [mul_div_cancel_right₀ _ (pow_ne_zero e (Nat.cast_ne_zero.mpr hq_prime.ne_zero))]; norm_num
    rw [hval, isSU3Trace_ofReal_iff] at hsu3; linarith

end SU3TraceAndTemperedBridge

end PaperLib.NumberTheory.GaloisDeformation.ThornePatching.DefiniteRankBound
