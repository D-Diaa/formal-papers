/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteIdeal

import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MulVolume
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralIdeal

/-!
# Adelic Harmonic Analysis over a Number Field

This module establishes the measure-theoretic and lattice foundations of harmonic analysis on the
adele ring `AdeleRing (𝓞 K) K = InfiniteAdeleRing K × FiniteAdeleRing (𝓞 K) K` of a number field
`K`:

* Scoped second-countability of the infinite, finite, and full adele rings, as well as the idele
  group and the idele class group.
* Scoped Borel measurable space structures on `InfiniteAdeleRing K`, `FiniteAdeleRing (𝓞 K) K`,
  and `AdeleRing (𝓞 K) K`.
* Fractional-ideal adele lattices `finiteIdealSubgroup K I` in `FiniteAdeleRing (𝓞 K) K`,
  forming a neighborhood basis of `0` and exhausting compact sets.
* The canonical self-dual global additive Haar measure
  `adelicHaar K = (infAdeleHaar K).prod (finAdeleHaar K)`, together with its exact scaling under
  idele multiplication.
-/

@[expose] public section

open Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Measure
  NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Set Topology
open scoped ENNReal NNReal Pointwise nonZeroDivisors NumberField.AdeleRing

namespace NumberField.AdelicTheta.Global

variable (K : Type*) [Field K] [NumberField K]

/-- Classical `Fintype` instance on real infinite places of `K`. -/
noncomputable local instance instFintypeIsReal :
    Fintype {w : InfinitePlace K // w.IsReal} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-- Classical `Fintype` instance on complex infinite places of `K`. -/
noncomputable local instance instFintypeIsComplex :
    Fintype {w : InfinitePlace K // w.IsComplex} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-! ### 1. Second-countability instances -/

/-- The infinite adele ring of a number field is second countable, being homeomorphic to the
finite-dimensional Minkowski mixed space. -/
scoped instance instSecondCountableTopologyInfiniteAdeleRing :
    SecondCountableTopology (InfiniteAdeleRing K) :=
  (InfiniteAdeleRing.homeomorphMixedSpace K).secondCountableTopology

private lemma countable_ringOfIntegers : Countable (𝓞 K) :=
  Countable.of_moduleFinite (R := ℤ)

private lemma countable_heightOneSpectrum : Countable (HeightOneSpectrum (𝓞 K)) := by
  have : Countable (𝓞 K) := countable_ringOfIntegers K
  have hfg (v : HeightOneSpectrum (𝓞 K)) : ∃ S : Finset (𝓞 K), Ideal.span (S : Set (𝓞 K)) =
      v.asIdeal := by
    obtain ⟨S, hS⟩ := IsNoetherian.noetherian v.asIdeal
    exact ⟨S, hS⟩
  choose S hS using hfg
  refine Function.Injective.countable (f := S) fun v w hvw ↦ HeightOneSpectrum.ext ?_
  rw [← hS v, ← hS w, hvw]

/-- The finite adele ring of a number field is second countable: it is covered by the countably
many open `S`-integral subalgebras (`S` finite), each embedding into a countable product of
nonarchimedean local fields. -/
scoped instance instSecondCountableTopologyFiniteAdeleRing :
    SecondCountableTopology (FiniteAdeleRing (𝓞 K) K) := by
  have : Countable (HeightOneSpectrum (𝓞 K)) := countable_heightOneSpectrum K
  have : ∀ v : HeightOneSpectrum (𝓞 K),
      SecondCountableTopology (v.adicCompletion K) := fun v ↦
    TauCeti.instSecondCountableTopologyOfIsNonarchimedeanLocalField
  have hsub (S : Finset (HeightOneSpectrum (𝓞 K))) :
      SecondCountableTopology
        (FiniteAdeleRing.sIntegralAdeles (𝓞 K) K (S : Set _) :
          Set (FiniteAdeleRing (𝓞 K) K)) :=
    (FiniteAdeleRing.isEmbedding_coe_sIntegralAdeles
      (R := 𝓞 K) (K := K) S.finite_toSet).secondCountableTopology
  refine TopologicalSpace.secondCountableTopology_of_countable_cover
    (U := fun S : Finset (HeightOneSpectrum (𝓞 K)) ↦
      (FiniteAdeleRing.sIntegralAdeles (𝓞 K) K (S : Set _) :
        Set (FiniteAdeleRing (𝓞 K) K))) ?_ ?_
  · intro S
    exact FiniteAdeleRing.isOpen_sIntegralAdeles (𝓞 K) K (S : Set _)
  · refine Set.eq_univ_of_forall fun a ↦ Set.mem_iUnion.mpr ?_
    obtain ⟨S, hS⟩ := FiniteAdeleRing.exists_finset_mem_sIntegralAdeles a
    exact ⟨S, hS⟩

/-- The full adele ring of a number field is second countable. -/
scoped instance instSecondCountableTopologyAdeleRing :
    SecondCountableTopology (AdeleRing (𝓞 K) K) :=
  inferInstanceAs <| SecondCountableTopology (InfiniteAdeleRing K × FiniteAdeleRing (𝓞 K) K)

/-- The idele group of a number field is second countable, as it embeds into `𝔸[K] × 𝔸[K]ᵐᵒᵖ`. -/
scoped instance instSecondCountableTopologyIdeleGroup :
    SecondCountableTopology (IdeleGroup (𝓞 K) K) := by
  have : SecondCountableTopology (AdeleRing (𝓞 K) K)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

/-- The idele class group of a number field is second countable, being an open quotient of the
second-countable idele group. -/
scoped instance instSecondCountableTopologyIdeleClassGroup :
    SecondCountableTopology (IdeleClassGroup (𝓞 K) K) :=
  (QuotientGroup.isOpenQuotientMap_mk).secondCountableTopology

/-! ### Borel measurable spaces on adele rings -/

/-- The Borel measurable space on `InfiniteAdeleRing K`. -/
noncomputable scoped instance instMeasurableSpaceInfiniteAdeleRing :
    MeasurableSpace (InfiniteAdeleRing K) :=
  borel (InfiniteAdeleRing K)

/-- `InfiniteAdeleRing K` is a Borel space with respect to its scoped measurable space. -/
scoped instance instBorelSpaceInfiniteAdeleRing : BorelSpace (InfiniteAdeleRing K) := ⟨rfl⟩

/-- The Borel measurable space on `FiniteAdeleRing (𝓞 K) K`. -/
noncomputable scoped instance instMeasurableSpaceFiniteAdeleRing :
    MeasurableSpace (FiniteAdeleRing (𝓞 K) K) :=
  borel (FiniteAdeleRing (𝓞 K) K)

/-- `FiniteAdeleRing (𝓞 K) K` is a Borel space with respect to its scoped measurable space. -/
scoped instance instBorelSpaceFiniteAdeleRing : BorelSpace (FiniteAdeleRing (𝓞 K) K) := ⟨rfl⟩

/-- The product measurable space on `AdeleRing (𝓞 K) K` (which agrees with the Borel σ-algebra
by second-countability). -/
noncomputable scoped instance instMeasurableSpaceAdeleRing :
    MeasurableSpace (AdeleRing (𝓞 K) K) :=
  inferInstanceAs <| MeasurableSpace (InfiniteAdeleRing K × FiniteAdeleRing (𝓞 K) K)

/-- `AdeleRing (𝓞 K) K` is a Borel space with respect to its product measurable space. -/
scoped instance instBorelSpaceAdeleRing : BorelSpace (AdeleRing (𝓞 K) K) :=
  inferInstanceAs <| BorelSpace (InfiniteAdeleRing K × FiniteAdeleRing (𝓞 K) K)

/-! ### 2. Fractional-ideal adele lattices -/

/-- The compact open additive subgroup of `FiniteAdeleRing (𝓞 K) K` associated to an invertible
fractional ideal `I`: elements `a` satisfying `v(a_v) ≤ exp (-count_v I)` at every finite place. -/
noncomputable def finiteIdealSubgroup (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    AddSubgroup (FiniteAdeleRing (𝓞 K) K) where
  carrier := {a | ∀ v : HeightOneSpectrum (𝓞 K),
    Valued.v (a v) ≤ WithZero.exp (-FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K))}
  zero_mem' v := by
    rw [FiniteAdeleRing.zero_apply, map_zero]
    exact zero_le
  add_mem' {a b} ha hb v := by
    rw [FiniteAdeleRing.add_apply]
    exact le_trans (Valuation.map_add _ _ _) (max_le (ha v) (hb v))
  neg_mem' {a} ha v := by
    change Valued.v (-(a v)) ≤ _
    rw [Valuation.map_neg]
    exact ha v

/-- Membership in `finiteIdealSubgroup K I` is characterized by placewise valuation bounds. -/
@[simp]
theorem mem_finiteIdealSubgroup {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    {a : FiniteAdeleRing (𝓞 K) K} :
    a ∈ finiteIdealSubgroup K I ↔
      ∀ v : HeightOneSpectrum (𝓞 K),
        Valued.v (a v) ≤
          WithZero.exp (-FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K)) :=
  Iff.rfl

/-- For `I = 1`, `finiteIdealSubgroup K 1` is the ring of integral finite adeles. -/
theorem finiteIdealSubgroup_one :
    (finiteIdealSubgroup K 1 : Set (FiniteAdeleRing (𝓞 K) K)) =
      (FiniteAdeleRing.integralAdeles (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)) := by
  ext a
  simp only [SetLike.mem_coe, mem_finiteIdealSubgroup, Units.val_one,
    FractionalIdeal.count_one, neg_zero, WithZero.exp_zero,
    FiniteAdeleRing.mem_integralAdeles, mem_adicCompletionIntegers]

private lemma valued_coe_units_eq_exp_neg_count (b : (FiniteAdeleRing (𝓞 K) K)ˣ)
    (v : HeightOneSpectrum (𝓞 K)) :
    Valued.v ((b : FiniteAdeleRing (𝓞 K) K) v) =
      WithZero.exp (-FractionalIdeal.count K v
        (FiniteAdeleRing.toFractionalIdeal b : FractionalIdeal (𝓞 K)⁰ K)) := by
  rw [FiniteAdeleRing.count_coe_toFractionalIdeal, FiniteAdeleRing.adicOrd_def, neg_neg,
    WithZero.exp_log (FiniteAdeleRing.valued_coe_units_apply_ne_zero b v)]

/-- Left multiplication by a finite idele `b` sends the integral finite adeles onto
`finiteIdealSubgroup K (toFractionalIdeal b)`. -/
theorem mul_integralAdeles_eq_finiteIdealSubgroup (b : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    (fun x ↦ (b : FiniteAdeleRing (𝓞 K) K) * x) ''
      (FiniteAdeleRing.integralAdeles (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)) =
      (finiteIdealSubgroup K (FiniteAdeleRing.toFractionalIdeal b) :
        Set (FiniteAdeleRing (𝓞 K) K)) := by
  ext a
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, mem_finiteIdealSubgroup]
    intro v
    rw [FiniteAdeleRing.mul_apply, map_mul, valued_coe_units_eq_exp_neg_count K b v]
    have hxv : Valued.v (x v) ≤ 1 := (mem_adicCompletionIntegers (𝓞 K) K v).mp
      (FiniteAdeleRing.mem_integralAdeles.mp hx v)
    simpa only [mul_one] using mul_le_mul_right hxv _
  · intro ha
    refine ⟨(b⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) * a, ?_, ?_⟩
    · rw [SetLike.mem_coe, FiniteAdeleRing.mem_integralAdeles]
      intro v
      rw [mem_adicCompletionIntegers, FiniteAdeleRing.mul_apply, map_mul,
        FiniteAdeleRing.valued_coe_units_inv_apply, valued_coe_units_eq_exp_neg_count K b v]
      have hav := (mem_finiteIdealSubgroup K).mp ha v
      have hpos : (0 : WithZero (Multiplicative ℤ)) <
          WithZero.exp (-FractionalIdeal.count K v
            (FiniteAdeleRing.toFractionalIdeal b : FractionalIdeal (𝓞 K)⁰ K)) :=
        WithZero.exp_pos
      calc
        (WithZero.exp _)⁻¹ * Valued.v (a v)
            ≤ (WithZero.exp _)⁻¹ * WithZero.exp _ :=
          mul_le_mul_right hav _
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    · dsimp only
      rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

/-- Left multiplication by a finite idele `b` shifts `finiteIdealSubgroup K I` to
`finiteIdealSubgroup K (toFractionalIdeal b * I)`. -/
theorem mul_finiteIdealSubgroup (b : (FiniteAdeleRing (𝓞 K) K)ˣ)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (fun x ↦ (b : FiniteAdeleRing (𝓞 K) K) * x) ''
      (finiteIdealSubgroup K I : Set (FiniteAdeleRing (𝓞 K) K)) =
      (finiteIdealSubgroup K (FiniteAdeleRing.toFractionalIdeal b * I) :
        Set (FiniteAdeleRing (𝓞 K) K)) := by
  obtain ⟨c, rfl⟩ := FiniteAdeleRing.toFractionalIdeal_surjective (R := 𝓞 K) (K := K) I
  rw [← mul_integralAdeles_eq_finiteIdealSubgroup K c, ← Set.image_comp,
    ← map_mul, ← mul_integralAdeles_eq_finiteIdealSubgroup K (b * c)]
  congr 1
  ext x
  simp [mul_assoc]

private lemma exists_units_mul_integralAdeles_eq (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ b : (FiniteAdeleRing (𝓞 K) K)ˣ,
      (fun x ↦ (b : FiniteAdeleRing (𝓞 K) K) * x) ''
        (FiniteAdeleRing.integralAdeles (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)) =
        (finiteIdealSubgroup K I : Set (FiniteAdeleRing (𝓞 K) K)) := by
  obtain ⟨b, rfl⟩ := FiniteAdeleRing.toFractionalIdeal_surjective (R := 𝓞 K) (K := K) I
  exact ⟨b, mul_integralAdeles_eq_finiteIdealSubgroup K b⟩

/-- Every `finiteIdealSubgroup K I` is open in `FiniteAdeleRing (𝓞 K) K`. -/
theorem isOpen_finiteIdealSubgroup (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    IsOpen (finiteIdealSubgroup K I : Set (FiniteAdeleRing (𝓞 K) K)) := by
  obtain ⟨b, hb⟩ := exists_units_mul_integralAdeles_eq K I
  rw [← hb]
  exact (ContinuousAddEquiv.mulLeft b).toHomeomorph.isOpenMap _
    (FiniteAdeleRing.isOpen_integralAdeles (𝓞 K) K)

/-- Every `finiteIdealSubgroup K I` is compact in `FiniteAdeleRing (𝓞 K) K`. -/
theorem isCompact_finiteIdealSubgroup (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    IsCompact (finiteIdealSubgroup K I : Set (FiniteAdeleRing (𝓞 K) K)) := by
  obtain ⟨b, hb⟩ := exists_units_mul_integralAdeles_eq K I
  have : ∀ v : HeightOneSpectrum (𝓞 K), CompactSpace (v.adicCompletionIntegers K) := fun _ ↦
    inferInstance
  rw [← hb]
  exact (FiniteAdeleRing.isCompact_integralAdeles (R := 𝓞 K) (K := K)).image
    (continuous_const.mul continuous_id)

/-- Every `finiteIdealSubgroup K I` is closed in `FiniteAdeleRing (𝓞 K) K`. -/
theorem isClosed_finiteIdealSubgroup (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    IsClosed (finiteIdealSubgroup K I : Set (FiniteAdeleRing (𝓞 K) K)) :=
  (isCompact_finiteIdealSubgroup K I).isClosed

/-- Every `finiteIdealSubgroup K I` is Borel measurable in `FiniteAdeleRing (𝓞 K) K`. -/
theorem measurableSet_finiteIdealSubgroup (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    MeasurableSet (finiteIdealSubgroup K I : Set (FiniteAdeleRing (𝓞 K) K)) :=
  (isOpen_finiteIdealSubgroup K I).measurableSet

/-- A field element `q : K` lies in `finiteIdealSubgroup K I` (via the diagonal embedding) if and
only if `q ∈ I`. -/
theorem algebraMap_mem_finiteIdealSubgroup_iff (q : K) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    algebraMap K (FiniteAdeleRing (𝓞 K) K) q ∈ finiteIdealSubgroup K I ↔ q ∈ (I : Set K) := by
  rw [mem_finiteIdealSubgroup]
  by_cases hq : q = 0
  · subst hq
    simp only [map_zero, FiniteAdeleRing.zero_apply, zero_le, implies_true, true_iff]
    exact (I : FractionalIdeal (𝓞 K)⁰ K).zero_mem
  · have hq0 : FractionalIdeal.spanSingleton (𝓞 K)⁰ q ≠ 0 :=
      FractionalIdeal.spanSingleton_ne_zero_iff.mpr hq
    have hval (v : HeightOneSpectrum (𝓞 K)) :
        Valued.v (algebraMap K (FiniteAdeleRing (𝓞 K) K) q v) =
          WithZero.exp (-FractionalIdeal.count K v
            (FractionalIdeal.spanSingleton (𝓞 K)⁰ q)) := by
      have h1 : Valued.v (algebraMap K (FiniteAdeleRing (𝓞 K) K) q v) = v.valuation K q := by
        rw [FiniteAdeleRing.algebraMap_apply, valuedAdicCompletion_eq_valuation']
      have h2 := FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation K v (Units.mk0 q hq)
      rw [coe_toPrincipalIdeal, Units.val_mk0] at h2
      rw [h1, h2, neg_neg, WithZero.exp_log ((v.valuation K).ne_zero_iff.mpr hq)]
    simp_rw [hval, WithZero.exp_le_exp, neg_le_neg_iff]
    constructor
    · intro h
      have hJ :
          FractionalIdeal.spanSingleton (𝓞 K)⁰ q * (I : FractionalIdeal (𝓞 K)⁰ K)⁻¹ ≤ 1 := by
        have hprod := FractionalIdeal.finprod_heightOneSpectrum_factorization'
          (K := K) (mul_ne_zero hq0 (inv_ne_zero I.ne_zero))
        rw [← hprod]
        apply finprod_induction (fun J : FractionalIdeal (𝓞 K)⁰ K ↦ J ≤ 1) le_rfl
          (fun _ _ ha hb ↦ (mul_le_mul' ha hb).trans_eq (one_mul _))
        intro v
        have hcnt : 0 ≤ FractionalIdeal.count K v
            (FractionalIdeal.spanSingleton (𝓞 K)⁰ q * (I : FractionalIdeal (𝓞 K)⁰ K)⁻¹) := by
          rw [FractionalIdeal.count_mul K v hq0 (inv_ne_zero I.ne_zero),
            FractionalIdeal.count_inv K v (I : FractionalIdeal (𝓞 K)⁰ K)]
          linarith [h v]
        rw [← Int.toNat_of_nonneg hcnt, zpow_natCast]
        exact pow_le_one' FractionalIdeal.coeIdeal_le_one _
      have hle : FractionalIdeal.spanSingleton (𝓞 K)⁰ q ≤ (I : FractionalIdeal (𝓞 K)⁰ K) := by
        have hmul := mul_le_mul_left hJ (I : FractionalIdeal (𝓞 K)⁰ K)
        rwa [mul_assoc, inv_mul_cancel₀ I.ne_zero, mul_one, one_mul] at hmul
      exact FractionalIdeal.spanSingleton_le_iff_mem.mp hle
    · intro hmem v
      exact FractionalIdeal.count_mono K v hq0
        (FractionalIdeal.spanSingleton_le_iff_mem.mpr hmem)

/-- `finiteIdealSubgroup K` is monotone in the fractional ideal `I`. -/
theorem finiteIdealSubgroup_mono {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (h : (I : FractionalIdeal (𝓞 K)⁰ K) ≤ J) :
    finiteIdealSubgroup K I ≤ finiteIdealSubgroup K J := by
  intro a ha v
  refine (ha v).trans (WithZero.exp_le_exp.mpr (neg_le_neg ?_))
  exact FractionalIdeal.count_mono K v I.ne_zero h

/-- Every neighborhood of `0` in `FiniteAdeleRing (𝓞 K) K` contains `finiteIdealSubgroup K I`
for some invertible fractional ideal `I`. -/
theorem exists_finiteIdealSubgroup_subset_of_mem_nhds_zero
    {U : Set (FiniteAdeleRing (𝓞 K) K)} (hU : U ∈ 𝓝 (0 : FiniteAdeleRing (𝓞 K) K)) :
    ∃ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ,
      (finiteIdealSubgroup K I : Set (FiniteAdeleRing (𝓞 K) K)) ⊆ U := by
  classical
  obtain ⟨S, n, hSn⟩ := FiniteAdeleRing.exists_finset_forall_mem_of_mem_nhds_zero hU
  set I : (FractionalIdeal (𝓞 K)⁰ K)ˣ := ∏ v ∈ S, v.unitOfPrime K ^ (n v)
  refine ⟨I, fun a ha ↦ ?_⟩
  have hcount (v : HeightOneSpectrum (𝓞 K)) :
      FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K) =
        if v ∈ S then (n v : ℤ) else 0 := by
    have hcoe : (I : FractionalIdeal (𝓞 K)⁰ K) =
        ∏ w ∈ S, ((w.unitOfPrime K ^ (n w) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
          FractionalIdeal (𝓞 K)⁰ K) := by
      simp [I]
    rw [hcoe, FractionalIdeal.count_prod K v S
      (fun w ↦ ((w.unitOfPrime K ^ (n w) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K)) (fun w _ ↦ Units.ne_zero _)]
    simp only [Units.val_pow_eq_pow_val, HeightOneSpectrum.coe_unitOfPrime,
      FractionalIdeal.count_pow, FractionalIdeal.count_maximal, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq']
  have hint : a ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K := by
    rw [FiniteAdeleRing.mem_integralAdeles]
    intro v
    rw [mem_adicCompletionIntegers]
    have hv := (mem_finiteIdealSubgroup K).mp ha v
    rw [hcount v] at hv
    refine hv.trans ?_
    split_ifs <;> simp [WithZero.exp_le_one_iff]
  refine hSn a hint fun v hv ↦ ?_
  have hav := (mem_finiteIdealSubgroup K).mp ha v
  simpa [hcount v, hv] using hav

/-- Every compact subset of `FiniteAdeleRing (𝓞 K) K` is contained in `finiteIdealSubgroup K J`
for some invertible fractional ideal `J`. -/
theorem exists_subset_finiteIdealSubgroup_of_isCompact
    {C : Set (FiniteAdeleRing (𝓞 K) K)} (hC : IsCompact C) :
    ∃ J : (FractionalIdeal (𝓞 K)⁰ K)ˣ,
      C ⊆ (finiteIdealSubgroup K J : Set (FiniteAdeleRing (𝓞 K) K)) := by
  classical
  have hcov : C ⊆ ⋃ a ∈ C, (a +ᵥ (FiniteAdeleRing.integralAdeles (𝓞 K) K :
      Set (FiniteAdeleRing (𝓞 K) K))) := by
    intro a ha
    exact Set.mem_biUnion ha ⟨0, (FiniteAdeleRing.integralAdeles (𝓞 K) K).zero_mem, by simp⟩
  obtain ⟨F, -, hFfin, hFcov⟩ := hC.elim_finite_subcover_image
    (fun a _ ↦ (FiniteAdeleRing.isOpen_integralAdeles (𝓞 K) K).vadd a) hcov
  let _ : Fintype F := hFfin.fintype
  choose d hd0 hd using fun a : F ↦
    FiniteAdeleRing.mul_nonZeroDivisor_mem_integralAdeles (a : FiniteAdeleRing (𝓞 K) K)
  set D : 𝓞 K := ∏ a : F, d a
  have hD0 : D ∈ (𝓞 K)⁰ := prod_mem fun a _ ↦ hd0 a
  have hD_ne : algebraMap (𝓞 K) K D ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hD0
  set J : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
    (toPrincipalIdeal (𝓞 K) K (Units.mk0 (algebraMap (𝓞 K) K D) hD_ne))⁻¹
  refine ⟨J, fun x hx ↦ ?_⟩
  obtain ⟨a, haF, y, hy, rfl⟩ := Set.mem_iUnion₂.mp (hFcov hx)
  have hD_fin : ∀ v : HeightOneSpectrum (𝓞 K),
      Valued.v (algebraMap (𝓞 K) (FiniteAdeleRing (𝓞 K) K) D v) =
        WithZero.exp (FractionalIdeal.count K v (J : FractionalIdeal (𝓞 K)⁰ K)) := by
    intro v
    have h1 : Valued.v (algebraMap (𝓞 K) (FiniteAdeleRing (𝓞 K) K) D v) =
        v.valuation K (algebraMap (𝓞 K) K D) := by
      rw [IsScalarTower.algebraMap_apply (𝓞 K) K (FiniteAdeleRing (𝓞 K) K),
        FiniteAdeleRing.algebraMap_apply, valuedAdicCompletion_eq_valuation']
    have h2 : FractionalIdeal.count K v (J : FractionalIdeal (𝓞 K)⁰ K) =
        WithZero.log (v.valuation K (algebraMap (𝓞 K) K D)) := by
      rw [Units.val_inv_eq_inv_val, FractionalIdeal.count_inv K v,
        FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation K v
          (Units.mk0 (algebraMap (𝓞 K) K D) hD_ne), Units.val_mk0, neg_neg]
    rw [h1, h2, WithZero.exp_log ((v.valuation K).ne_zero_iff.mpr hD_ne)]
  have hDa : a * algebraMap (𝓞 K) (FiniteAdeleRing (𝓞 K) K) D ∈
      FiniteAdeleRing.integralAdeles (𝓞 K) K := by
    let a' : F := ⟨a, haF⟩
    have hsplit : D = d a' * ∏ b ∈ Finset.univ.erase a', d b :=
      (Finset.mul_prod_erase Finset.univ d (Finset.mem_univ a')).symm
    rw [hsplit, map_mul, ← mul_assoc]
    exact mul_mem (hd a') ((FiniteAdeleRing.integralAdeles (𝓞 K) K).algebraMap_mem _)
  have hDsum : (a + y) * algebraMap (𝓞 K) (FiniteAdeleRing (𝓞 K) K) D ∈
      FiniteAdeleRing.integralAdeles (𝓞 K) K := by
    rw [add_mul]
    exact add_mem hDa (mul_mem hy ((FiniteAdeleRing.integralAdeles (𝓞 K) K).algebraMap_mem D))
  rw [SetLike.mem_coe, mem_finiteIdealSubgroup]
  intro v
  have hle1 : Valued.v (((a + y) * algebraMap (𝓞 K) (FiniteAdeleRing (𝓞 K) K) D) v) ≤ 1 :=
    (mem_adicCompletionIntegers (𝓞 K) K v).mp (FiniteAdeleRing.mem_integralAdeles.mp hDsum v)
  rw [FiniteAdeleRing.mul_apply, map_mul, hD_fin v] at hle1
  have hmul := mul_le_mul_left hle1
    (WithZero.exp (-FractionalIdeal.count K v (J : FractionalIdeal (𝓞 K)⁰ K)))
  simpa only [vadd_eq_add, mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero,
    mul_one, one_mul] using hmul

/-! ### 3. Self-dual global Haar measure -/

/-! #### 3a. Infinite-adele Haar measure -/

/-- The canonical additive Haar measure on `InfiniteAdeleRing K`, obtained by pushing forward
Lebesgue measure on `mixedSpace K` along `(InfiniteAdeleRing.homeomorphMixedSpace K).symm` and
scaling by `2 ^ nrComplexPlaces K`. -/
noncomputable def infAdeleHaar : Measure (InfiniteAdeleRing K) :=
  ((2 ^ nrComplexPlaces K : ℝ≥0) : ℝ≥0∞) •
    Measure.map (InfiniteAdeleRing.homeomorphMixedSpace K).symm volume

/-- `infAdeleHaar K` is an additive Haar measure on `InfiniteAdeleRing K`. -/
instance instIsAddHaarMeasureInfAdeleHaar : IsAddHaarMeasure (infAdeleHaar K) := by
  let e : mixedSpace K ≃+ InfiniteAdeleRing K :=
    (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm.toAddEquiv
  have he_eq : (InfiniteAdeleRing.homeomorphMixedSpace K).symm = ⇑e :=
    funext fun u ↦ InfiniteAdeleRing.homeomorphMixedSpace_symm_apply K u
  have : IsAddHaarMeasure
      (Measure.map (InfiniteAdeleRing.homeomorphMixedSpace K).symm volume) := by
    rw [he_eq]
    exact AddEquiv.isAddHaarMeasure_map (volume : Measure (mixedSpace K)) e
      (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace_symm K)
      (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace K)
  have hc0 : ((2 ^ nrComplexPlaces K : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
    simp
  exact IsAddHaarMeasure.smul _ hc0 ENNReal.coe_ne_top

/-- Transport of Bochner integrals from `infAdeleHaar K` to Lebesgue measure on `mixedSpace K`. -/
theorem integral_infAdeleHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : InfiniteAdeleRing K → E) :
    ∫ x, f x ∂(infAdeleHaar K) =
      (2 ^ nrComplexPlaces K : ℝ) •
        ∫ u : mixedSpace K, f ((InfiniteAdeleRing.homeomorphMixedSpace K).symm u) := by
  rw [infAdeleHaar, integral_smul_measure, ENNReal.coe_toReal, NNReal.coe_pow, NNReal.coe_ofNat,
    (InfiniteAdeleRing.homeomorphMixedSpace K).symm.measurableEmbedding.integral_map]

/-- Scaling of `infAdeleHaar K` under multiplication by an infinite idele. -/
theorem map_mul_right_infAdeleHaar (u : (InfiniteAdeleRing K)ˣ) :
    Measure.map (fun x : InfiniteAdeleRing K ↦ x * (u : InfiniteAdeleRing K)) (infAdeleHaar K) =
      ENNReal.ofReal
        (mixedEmbedding.norm (InfiniteAdeleRing.ringEquiv_mixedSpace K (u : InfiniteAdeleRing K)))⁻¹
        • infAdeleHaar K := by
  set c : mixedSpace K := InfiniteAdeleRing.ringEquiv_mixedSpace K (u : InfiniteAdeleRing K)
  have hc_unit : IsUnit c := u.isUnit.map (InfiniteAdeleRing.ringEquiv_mixedSpace K)
  have hc_norm : mixedEmbedding.norm c ≠ 0 :=
    TauCeti.NumberField.mixedEmbedding.isUnit_iff_norm_ne_zero.mp hc_unit
  have hdet : LinearMap.det (Algebra.lmul ℝ (mixedSpace K) c) ≠ 0 := by
    rw [← Algebra.norm_apply, ← abs_ne_zero, abs_algebraNorm]
    exact hc_norm
  have hvol : Measure.map (c * ·) (volume : Measure (mixedSpace K)) =
      ENNReal.ofReal (mixedEmbedding.norm c)⁻¹ • (volume : Measure (mixedSpace K)) := by
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (mixedSpace K)) hdet
    rwa [abs_inv, ← Algebra.norm_apply, abs_algebraNorm] at h
  let h := (InfiniteAdeleRing.homeomorphMixedSpace K).symm
  have hcomm : (fun x : InfiniteAdeleRing K ↦ x * (u : InfiniteAdeleRing K)) ∘ h =
      h ∘ (c * ·) := by
    ext x
    simp only [Function.comp_apply, h, InfiniteAdeleRing.homeomorphMixedSpace_symm_apply]
    apply (InfiniteAdeleRing.ringEquiv_mixedSpace K).injective
    rw [map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, mul_comm]
  have hmul_meas : Measurable (fun x : InfiniteAdeleRing K ↦ x * (u : InfiniteAdeleRing K)) :=
    (continuous_mul_const _).measurable
  rw [infAdeleHaar, Measure.map_smul _ hmul_meas.aemeasurable,
    Measure.map_map hmul_meas h.continuous.measurable, hcomm,
    ← Measure.map_map h.continuous.measurable (continuous_const_mul _).measurable,
    hvol, Measure.map_smul _ h.continuous.measurable.aemeasurable, smul_comm]

/-- Change of variables in a Bochner integral with respect to `infAdeleHaar K` under multiplication
by an infinite idele. -/
theorem integral_comp_mul_right_infAdeleHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : InfiniteAdeleRing K → E) (u : (InfiniteAdeleRing K)ˣ) :
    ∫ x, f (x * (u : InfiniteAdeleRing K)) ∂(infAdeleHaar K) =
      (mixedEmbedding.norm
        (InfiniteAdeleRing.ringEquiv_mixedSpace K (u : InfiniteAdeleRing K)))⁻¹ •
        ∫ x, f x ∂(infAdeleHaar K) := by
  set c : mixedSpace K := InfiniteAdeleRing.ringEquiv_mixedSpace K (u : InfiniteAdeleRing K)
  have hc_norm : mixedEmbedding.norm c ≠ 0 :=
    TauCeti.NumberField.mixedEmbedding.isUnit_iff_norm_ne_zero.mp
      (u.isUnit.map (InfiniteAdeleRing.ringEquiv_mixedSpace K))
  rw [integral_infAdeleHaar, integral_infAdeleHaar]
  have harg (w : mixedSpace K) :
      (InfiniteAdeleRing.homeomorphMixedSpace K).symm w * (u : InfiniteAdeleRing K) =
        (InfiniteAdeleRing.homeomorphMixedSpace K).symm (c * w) := by
    apply (InfiniteAdeleRing.ringEquiv_mixedSpace K).injective
    simp only [InfiniteAdeleRing.homeomorphMixedSpace_symm_apply, map_mul,
      RingEquiv.apply_symm_apply]
    exact mul_comm w c
  simp_rw [harg]
  rw [mixedEmbedding.integral_comp_mul_left
    (fun w ↦ f ((InfiniteAdeleRing.homeomorphMixedSpace K).symm w)) hc_norm, smul_comm]

/-! #### 3b. Finite-adele Haar measure -/

/-- The compact open positive compact set of integral finite adeles. -/
noncomputable def integralAdelesPositiveCompacts :
    TopologicalSpace.PositiveCompacts (FiniteAdeleRing (𝓞 K) K) where
  carrier := (FiniteAdeleRing.integralAdeles (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K))
  isCompact' := by
    have : ∀ v : HeightOneSpectrum (𝓞 K), CompactSpace (v.adicCompletionIntegers K) := fun _ ↦
      inferInstance
    exact FiniteAdeleRing.isCompact_integralAdeles (R := 𝓞 K) (K := K)
  interior_nonempty' := by
    rw [(FiniteAdeleRing.isOpen_integralAdeles (𝓞 K) K).interior_eq]
    exact ⟨0, (FiniteAdeleRing.integralAdeles (𝓞 K) K).zero_mem⟩

/-- The canonical additive Haar measure on `FiniteAdeleRing (𝓞 K) K`, normalized so that the
integral finite adeles have measure `|discr K| ^ (-1/2)`. -/
noncomputable def finAdeleHaar : Measure (FiniteAdeleRing (𝓞 K) K) :=
  ENNReal.ofReal ((Real.sqrt ((NumberField.discr K).natAbs : ℝ))⁻¹) •
    Measure.addHaarMeasure (integralAdelesPositiveCompacts K)

private lemma sqrt_natAbs_discr_pos : 0 < Real.sqrt ((NumberField.discr K).natAbs : ℝ) := by
  apply Real.sqrt_pos.mpr
  exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)

/-- `finAdeleHaar K` is an additive Haar measure on `FiniteAdeleRing (𝓞 K) K`. -/
instance instIsAddHaarMeasureFinAdeleHaar : IsAddHaarMeasure (finAdeleHaar K) := by
  have hc0 : ENNReal.ofReal ((Real.sqrt ((NumberField.discr K).natAbs : ℝ))⁻¹) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (sqrt_natAbs_discr_pos K))).ne'
  exact IsAddHaarMeasure.smul _ hc0 ENNReal.ofReal_ne_top

/-- The measure of the integral finite adeles under `finAdeleHaar K` is `|discr K| ^ (-1/2)`. -/
theorem finAdeleHaar_integralAdeles :
    finAdeleHaar K (FiniteAdeleRing.integralAdeles (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)) =
      ENNReal.ofReal ((Real.sqrt ((NumberField.discr K).natAbs : ℝ))⁻¹) := by
  rw [finAdeleHaar, _root_.smul_apply, smul_eq_mul]
  change _ * Measure.addHaarMeasure (integralAdelesPositiveCompacts K)
    (integralAdelesPositiveCompacts K) = _
  rw [Measure.addHaarMeasure_self, mul_one]

/-- For any nonzero integral ideal `I`, the quotient `𝓞 K ⧸ I` is additively isomorphic to the
quotient of the integral finite adeles by `finiteIdealSubgroup K (FractionalIdeal.mk0 K I)`. -/
private noncomputable def quotientRingOfIntegersEquivFiniteIdeal (I : (Ideal (𝓞 K))⁰) :
    (𝓞 K ⧸ (I : Ideal (𝓞 K)).toAddSubgroup) ≃+
      (FiniteAdeleRing.integralAdeles (𝓞 K) K) ⧸
        (finiteIdealSubgroup K (FractionalIdeal.mk0 K I)).addSubgroupOf
          (FiniteAdeleRing.integralAdeles (𝓞 K) K).toSubring.toAddSubgroup := by
  let L := (finiteIdealSubgroup K (FractionalIdeal.mk0 K I)).addSubgroupOf
    (FiniteAdeleRing.integralAdeles (𝓞 K) K).toSubring.toAddSubgroup
  let φ : 𝓞 K →+ (FiniteAdeleRing.integralAdeles (𝓞 K) K) ⧸ L :=
    (QuotientAddGroup.mk' L).comp
      (algebraMap (𝓞 K) (FiniteAdeleRing.integralAdeles (𝓞 K) K)).toAddMonoidHom
  have hL_open : IsOpen (L : Set (FiniteAdeleRing.integralAdeles (𝓞 K) K)) :=
    (isOpen_finiteIdealSubgroup K (FractionalIdeal.mk0 K I)).preimage continuous_subtype_val
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
    have hU : IsOpen (a +ᵥ (L : Set (FiniteAdeleRing.integralAdeles (𝓞 K) K))) := hL_open.vadd a
    have haU : a ∈ a +ᵥ (L : Set (FiniteAdeleRing.integralAdeles (𝓞 K) K)) :=
      ⟨0, L.zero_mem, by simp⟩
    obtain ⟨r, hr⟩ := (FiniteAdeleRing.denseRange_algebraMap_integralAdeles (𝓞 K) K).exists_mem_open
      hU ⟨a, haU⟩
    rcases hr with ⟨z, hzL, hza⟩
    refine ⟨r, ?_⟩
    change QuotientAddGroup.mk (algebraMap (𝓞 K) _ r) = QuotientAddGroup.mk a
    rw [QuotientAddGroup.eq]
    have hsub : -algebraMap (𝓞 K) (FiniteAdeleRing.integralAdeles (𝓞 K) K) r + a = -z := by
      have hza' : a + z = algebraMap (𝓞 K) _ r := hza
      rw [← hza']
      abel
    rw [hsub]
    exact L.neg_mem hzL
  have hker : φ.ker = (I : Ideal (𝓞 K)).toAddSubgroup := by
    ext r
    simp only [AddMonoidHom.mem_ker, φ, AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_ofClass, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf, L, Subalgebra.coe_algebraMap, Submodule.mem_toAddSubgroup]
    change algebraMap K (FiniteAdeleRing (𝓞 K) K) (algebraMap (𝓞 K) K r) ∈ _ ↔ _
    rw [algebraMap_mem_finiteIdealSubgroup_iff, SetLike.mem_coe, FractionalIdeal.coe_mk0,
      FractionalIdeal.mem_coeIdeal]
    exact ⟨fun ⟨s, hs, hsr⟩ ↦ FaithfulSMul.algebraMap_injective (𝓞 K) K hsr ▸ hs,
      fun hr ↦ ⟨r, hr, rfl⟩⟩
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)

/-- For a nonzero integral ideal `I`, the measure of `finiteIdealSubgroup K (mk0 K I)` is
`(Ideal.absNorm I)⁻¹ * |discr K| ^ (-1/2)`. -/
theorem finAdeleHaar_finiteIdealSubgroup_mk0 (I : (Ideal (𝓞 K))⁰) :
    finAdeleHaar K (finiteIdealSubgroup K (FractionalIdeal.mk0 K I) :
        Set (FiniteAdeleRing (𝓞 K) K)) =
      ENNReal.ofReal ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)⁻¹ *
        (Real.sqrt ((NumberField.discr K).natAbs : ℝ))⁻¹) := by
  let H := finiteIdealSubgroup K (FractionalIdeal.mk0 K I)
  let G := (FiniteAdeleRing.integralAdeles (𝓞 K) K).toSubring.toAddSubgroup
  have hHG : H ≤ G := by
    have h1 : (finiteIdealSubgroup K (FractionalIdeal.mk0 K I) :
        Set (FiniteAdeleRing (𝓞 K) K)) ⊆
        (finiteIdealSubgroup K 1 : Set (FiniteAdeleRing (𝓞 K) K)) :=
      finiteIdealSubgroup_mono K (by simpa using FractionalIdeal.coeIdeal_le_one)
    rwa [finiteIdealSubgroup_one] at h1
  let L : AddSubgroup G := H.addSubgroupOf G
  have hcard : Nat.card (G ⧸ L) = Ideal.absNorm (I : Ideal (𝓞 K)) := by
    change Nat.card ((FiniteAdeleRing.integralAdeles (𝓞 K) K) ⧸
      (finiteIdealSubgroup K (FractionalIdeal.mk0 K I)).addSubgroupOf
        (FiniteAdeleRing.integralAdeles (𝓞 K) K).toSubring.toAddSubgroup) = _
    rw [← Nat.card_congr (quotientRingOfIntegersEquivFiniteIdeal K I).toEquiv,
      Ideal.absNorm_apply]
    rfl
  have hI_ne : (I : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero I
  have hnorm_pos : 0 < Ideal.absNorm (I : Ideal (𝓞 K)) :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI_ne)
  have hfin_idx : L.FiniteIndex := ⟨by rw [AddSubgroup.index, hcard]; exact hnorm_pos.ne'⟩
  let μG : Measure G := (finAdeleHaar K).comap Subtype.val
  have hG_emb : MeasurableEmbedding (Subtype.val : G → FiniteAdeleRing (𝓞 K) K) :=
    MeasurableEmbedding.subtype_coe (FiniteAdeleRing.isOpen_integralAdeles (𝓞 K) K).measurableSet
  have : IsAddLeftInvariant μG := by
    refine ⟨fun g ↦ ?_⟩
    ext s hs
    have h2 : MeasurableSet ((g + ·) ⁻¹' s) := (measurable_const_add g) hs
    rw [Measure.map_apply (measurable_const_add g) hs,
      Measure.comap_apply Subtype.val Subtype.val_injective
        (fun t ht ↦ hG_emb.measurableSet_image.mpr ht) _ h2,
      Measure.comap_apply Subtype.val Subtype.val_injective
        (fun t ht ↦ hG_emb.measurableSet_image.mpr ht) _ hs]
    have himg : Subtype.val '' ((g + ·) ⁻¹' s) =
        ((g : FiniteAdeleRing (𝓞 K) K) + ·) ⁻¹' (Subtype.val '' s) := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨g + y, hy, rfl⟩
      · rintro ⟨y, hy, hxy⟩
        have hxmem : x ∈ G := by
          have hx : x = -(g : FiniteAdeleRing (𝓞 K) K) + y := by rw [hxy]; abel
          rw [hx]
          exact G.add_mem (G.neg_mem g.2) y.2
        refine ⟨⟨x, hxmem⟩, ?_, rfl⟩
        have hgy : g + ⟨x, hxmem⟩ = y := Subtype.ext hxy.symm
        rwa [hgy]
    rw [himg, measure_preimage_add]
  have hL_meas : MeasurableSet (L : Set G) :=
    (measurableSet_finiteIdealSubgroup K (FractionalIdeal.mk0 K I)).preimage measurable_subtype_coe
  have hidx_eq := AddSubgroup.index_mul_measure L hL_meas μG
  have hμG_univ : μG Set.univ = finAdeleHaar K (G : Set (FiniteAdeleRing (𝓞 K) K)) := by
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ ht ↦ hG_emb.measurableSet_image.mpr ht) _ MeasurableSet.univ, Subtype.coe_image_univ]
  have hμG_L : μG (L : Set G) = finAdeleHaar K (H : Set (FiniteAdeleRing (𝓞 K) K)) := by
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ ht ↦ hG_emb.measurableSet_image.mpr ht) _ hL_meas]
    congr 1; ext x
    simp only [Set.mem_image, SetLike.mem_coe, AddSubgroup.mem_addSubgroupOf, L, Subtype.exists]
    exact ⟨fun ⟨_, _, hxH, hxeq⟩ ↦ hxeq ▸ hxH, fun hxH ↦ ⟨x, hHG hxH, hxH, rfl⟩⟩
  rw [hμG_univ, hμG_L, AddSubgroup.index, hcard] at hidx_eq
  rw [show (G : Set (FiniteAdeleRing (𝓞 K) K)) =
      (FiniteAdeleRing.integralAdeles (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)) from rfl,
    finAdeleHaar_integralAdeles K] at hidx_eq
  have hN_ne0 : ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℕ) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast hnorm_pos.ne'
  have hmul := congrArg (((Ideal.absNorm (I : Ideal (𝓞 K)) : ℕ) : ℝ≥0∞)⁻¹ * ·) hidx_eq
  rw [← mul_assoc, ENNReal.inv_mul_cancel hN_ne0 (ENNReal.natCast_ne_top _), one_mul] at hmul
  rw [hmul, ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
    ENNReal.ofReal_inv_of_pos (show (0 : ℝ) < (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) by
      exact_mod_cast hnorm_pos), ENNReal.ofReal_natCast]

/-- The idele norm of `ofFiniteIdele (𝓞 K) K b` equals
`(FractionalIdeal.absNorm (toFractionalIdeal b))⁻¹`. -/
theorem coe_ideleNorm_ofFiniteIdele (b : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    ((TauCeti.GlobalNumberFields.ideleNorm
      (IdeleGroup.ofFiniteIdele (𝓞 K) K b) : ℝ≥0) : ℝ) =
      ((FractionalIdeal.absNorm
        (FiniteAdeleRing.toFractionalIdeal b : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ)⁻¹ := by
  have h1 : ((TauCeti.GlobalNumberFields.ideleNorm
      (IdeleGroup.ofFiniteIdele (𝓞 K) K b) : ℝ≥0) : ℝ) =
      ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        (v.asIdeal.absNorm : ℝ) ^ (-FiniteAdeleRing.adicOrd b v) := by
    rw [TauCeti.GlobalNumberFields.coe_ideleNorm]
    have hinf : ∏ w : InfinitePlace K,
        completionNormalizedAbsValue w
          (w.ideleInfiniteCoord (IdeleGroup.ofFiniteIdele (𝓞 K) K b)) = 1 := by
      refine Finset.prod_eq_one fun w _ ↦ ?_
      simp
    rw [hinf, one_mul]
    refine finprod_congr fun v ↦ ?_
    have hne : (v.ideleFiniteCoord (IdeleGroup.ofFiniteIdele (𝓞 K) K b) :
        v.adicCompletion K) ≠ 0 := Units.ne_zero _
    rw [FinitePlace.norm_adicCompletion_eq_absNorm_zpow v hne,
      HeightOneSpectrum.coe_ideleFiniteCoord, IdeleGroup.coe_ofFiniteIdele,
      FiniteAdeleRing.adicOrd_def, neg_neg]
  have h2 : ((FractionalIdeal.absNorm
      (FiniteAdeleRing.toFractionalIdeal b : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ) =
      ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        (v.asIdeal.absNorm : ℝ) ^ (FiniteAdeleRing.adicOrd b v) := by
    let φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* ℝ :=
      (Rat.castHom ℝ).toMonoidHom.comp
        (FractionalIdeal.absNorm.toMonoidHom.comp (Units.coeHom (FractionalIdeal (𝓞 K)⁰ K)))
    change φ (FiniteAdeleRing.toFractionalIdeal b) = _
    rw [FiniteAdeleRing.toFractionalIdeal_apply,
      MonoidHom.map_finprod φ (FiniteAdeleRing.hasFiniteMulSupport_unitOfPrime_zpow_adicOrd b)]
    refine finprod_congr fun v ↦ ?_
    simp [φ, Units.val_zpow_eq_zpow_val, HeightOneSpectrum.coe_unitOfPrime,
      FractionalIdeal.coeIdeal_absNorm]
  rw [h1, h2, ← finprod_inv_distrib]
  refine finprod_congr fun v ↦ ?_
  rw [zpow_neg]

private lemma finAdeleHaar_integralAdeles_ne_zero :
    finAdeleHaar K (FiniteAdeleRing.integralAdeles (𝓞 K) K :
      Set (FiniteAdeleRing (𝓞 K) K)) ≠ 0 := by
  rw [finAdeleHaar_integralAdeles K]
  exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr (sqrt_natAbs_discr_pos K))).ne'

private lemma finAdeleHaar_integralAdeles_ne_top :
    finAdeleHaar K (FiniteAdeleRing.integralAdeles (𝓞 K) K :
      Set (FiniteAdeleRing (𝓞 K) K)) ≠ ∞ := by
  rw [finAdeleHaar_integralAdeles K]
  exact ENNReal.ofReal_ne_top

private lemma absNorm_pos_real (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (0 : ℝ) < ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ) := by
  have hpos : (0 : ℚ) < FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) :=
    lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr I.ne_zero))
  exact_mod_cast hpos

private lemma finAdeleHaar_map_mulRight_of_measure (b : (FiniteAdeleRing (𝓞 K) K)ˣ)
    {r : ℝ≥0∞} (hr0 : r ≠ 0) (hrtop : r ≠ ∞)
    (hmeas_eq : finAdeleHaar K (finiteIdealSubgroup K (FiniteAdeleRing.toFractionalIdeal b) :
        Set (FiniteAdeleRing (𝓞 K) K)) =
      r * finAdeleHaar K (FiniteAdeleRing.integralAdeles (𝓞 K) K :
        Set (FiniteAdeleRing (𝓞 K) K))) :
    Measure.map (fun x : FiniteAdeleRing (𝓞 K) K ↦ x * (b : FiniteAdeleRing (𝓞 K) K))
      (finAdeleHaar K) = r⁻¹ • finAdeleHaar K := by
  let e : FiniteAdeleRing (𝓞 K) K ≃+ FiniteAdeleRing (𝓞 K) K :=
    (ContinuousAddEquiv.mulRight b).toAddEquiv
  have : IsAddHaarMeasure (Measure.map
      (fun x : FiniteAdeleRing (𝓞 K) K ↦ x * (b : FiniteAdeleRing (𝓞 K) K))
      (finAdeleHaar K)) :=
    AddEquiv.isAddHaarMeasure_map (finAdeleHaar K) e
      (continuous_mul_const _) (continuous_mul_const _)
  set c : ℝ≥0 := addHaarScalarFactor
    (Measure.map (fun x : FiniteAdeleRing (𝓞 K) K ↦ x * (b : FiniteAdeleRing (𝓞 K) K))
      (finAdeleHaar K)) (finAdeleHaar K)
  have hc : Measure.map (fun x : FiniteAdeleRing (𝓞 K) K ↦ x * (b : FiniteAdeleRing (𝓞 K) K))
      (finAdeleHaar K) = (c : ℝ≥0∞) • finAdeleHaar K :=
    isAddLeftInvariant_eq_smul _ _
  have hpre : (fun x : FiniteAdeleRing (𝓞 K) K ↦ x * (b : FiniteAdeleRing (𝓞 K) K)) ⁻¹'
      (finiteIdealSubgroup K (FiniteAdeleRing.toFractionalIdeal b) :
        Set (FiniteAdeleRing (𝓞 K) K)) =
      (FiniteAdeleRing.integralAdeles (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)) := by
    have himg : (fun x : FiniteAdeleRing (𝓞 K) K ↦ x * (b : FiniteAdeleRing (𝓞 K) K)) ''
        (FiniteAdeleRing.integralAdeles (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)) =
        (finiteIdealSubgroup K (FiniteAdeleRing.toFractionalIdeal b) :
          Set (FiniteAdeleRing (𝓞 K) K)) := by
      simpa only [mul_comm] using mul_integralAdeles_eq_finiteIdealSubgroup K b
    rw [← himg]
    exact Set.preimage_image_eq _ (ContinuousAddEquiv.mulRight b).injective
  have heval := congrArg (fun μ : Measure (FiniteAdeleRing (𝓞 K) K) ↦
      μ (finiteIdealSubgroup K (FiniteAdeleRing.toFractionalIdeal b) :
        Set (FiniteAdeleRing (𝓞 K) K))) hc
  rw [Measure.map_apply (continuous_mul_const _).measurable (measurableSet_finiteIdealSubgroup K _),
    hpre, _root_.smul_apply, smul_eq_mul, hmeas_eq] at heval
  have h1 : (1 : ℝ≥0∞) = (c : ℝ≥0∞) * r :=
    (ENNReal.mul_left_inj (finAdeleHaar_integralAdeles_ne_zero K)
      (finAdeleHaar_integralAdeles_ne_top K)).mp (by rw [one_mul, mul_assoc]; exact heval)
  have hc_eq : (c : ℝ≥0∞) = r⁻¹ := by
    have := congrArg (· * r⁻¹) h1
    rw [one_mul, mul_assoc, ENNReal.mul_inv_cancel hr0 hrtop, mul_one] at this
    exact this.symm
  rwa [hc_eq] at hc

/-- The measure of `finiteIdealSubgroup K I` equals `(FractionalIdeal.absNorm I)⁻¹` times the
measure of the integral finite adeles. -/
theorem finAdeleHaar_finiteIdealSubgroup (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    finAdeleHaar K (finiteIdealSubgroup K I : Set (FiniteAdeleRing (𝓞 K) K)) =
      ENNReal.ofReal (((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ)⁻¹) *
        finAdeleHaar K (FiniteAdeleRing.integralAdeles (𝓞 K) K :
          Set (FiniteAdeleRing (𝓞 K) K)) := by
  have hint_case (c : (FiniteAdeleRing (𝓞 K) K)ˣ)
      (hc : (FiniteAdeleRing.toFractionalIdeal c : FractionalIdeal (𝓞 K)⁰ K) ≤ 1) :
      finAdeleHaar K (finiteIdealSubgroup K (FiniteAdeleRing.toFractionalIdeal c) :
          Set (FiniteAdeleRing (𝓞 K) K)) =
        ENNReal.ofReal
          (((FractionalIdeal.absNorm
            (FiniteAdeleRing.toFractionalIdeal c : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ)⁻¹) *
          finAdeleHaar K (FiniteAdeleRing.integralAdeles (𝓞 K) K :
            Set (FiniteAdeleRing (𝓞 K) K)) := by
    obtain ⟨J, hJ⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hc
    have hJ_ne : J ≠ 0 := fun h ↦ by
      rw [h, Submodule.zero_eq_bot, FractionalIdeal.coeIdeal_bot] at hJ
      exact Units.ne_zero _ hJ.symm
    let J0 : (Ideal (𝓞 K))⁰ := ⟨J, mem_nonZeroDivisors_of_ne_zero hJ_ne⟩
    have hJe : FiniteAdeleRing.toFractionalIdeal c = FractionalIdeal.mk0 K J0 :=
      Units.ext (by simpa [J0] using hJ.symm)
    rw [hJe, finAdeleHaar_finiteIdealSubgroup_mk0 K J0, finAdeleHaar_integralAdeles K,
      FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast,
      ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _))]
  obtain ⟨b, rfl⟩ := FiniteAdeleRing.toFractionalIdeal_surjective (R := 𝓞 K) (K := K) I
  obtain ⟨d, hd0, hbd⟩ := FiniteAdeleRing.mul_nonZeroDivisor_mem_integralAdeles
    (b : FiniteAdeleRing (𝓞 K) K)
  have hd_ne : algebraMap (𝓞 K) K d ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd0
  let c₂ : (FiniteAdeleRing (𝓞 K) K)ˣ :=
    FiniteAdeleRing.unitEmbedding (𝓞 K) K (Units.mk0 (algebraMap (𝓞 K) K d) hd_ne)
  let c₁ : (FiniteAdeleRing (𝓞 K) K)ˣ := b * c₂
  have hc₂_int : (FiniteAdeleRing.toFractionalIdeal c₂ : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 := by
    rw [FiniteAdeleRing.toFractionalIdeal_le_one_iff]
    change algebraMap K (FiniteAdeleRing (𝓞 K) K) (algebraMap (𝓞 K) K d) ∈ _
    rw [← IsScalarTower.algebraMap_apply (𝓞 K) K (FiniteAdeleRing (𝓞 K) K)]
    exact (FiniteAdeleRing.integralAdeles (𝓞 K) K).algebraMap_mem d
  have hc₁_int : (FiniteAdeleRing.toFractionalIdeal c₁ : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 := by
    rw [FiniteAdeleRing.toFractionalIdeal_le_one_iff]
    change (b : FiniteAdeleRing (𝓞 K) K) *
      algebraMap K (FiniteAdeleRing (𝓞 K) K) (algebraMap (𝓞 K) K d) ∈ _
    rw [← IsScalarTower.algebraMap_apply (𝓞 K) K (FiniteAdeleRing (𝓞 K) K)]
    exact hbd
  have hN₂_pos := absNorm_pos_real K (FiniteAdeleRing.toFractionalIdeal c₂)
  have hmap_c₂ := finAdeleHaar_map_mulRight_of_measure K c₂
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr hN₂_pos)).ne' ENNReal.ofReal_ne_top (hint_case c₂ hc₂_int)
  rw [ENNReal.ofReal_inv_of_pos hN₂_pos, inv_inv] at hmap_c₂
  have hpre_c₂ : (fun x : FiniteAdeleRing (𝓞 K) K ↦ x * (c₂ : FiniteAdeleRing (𝓞 K) K)) ⁻¹'
      (finiteIdealSubgroup K (FiniteAdeleRing.toFractionalIdeal c₁) :
        Set (FiniteAdeleRing (𝓞 K) K)) =
      (finiteIdealSubgroup K (FiniteAdeleRing.toFractionalIdeal b) :
        Set (FiniteAdeleRing (𝓞 K) K)) := by
    have himg : (fun x : FiniteAdeleRing (𝓞 K) K ↦ x * (c₂ : FiniteAdeleRing (𝓞 K) K)) ''
        (finiteIdealSubgroup K (FiniteAdeleRing.toFractionalIdeal b) :
          Set (FiniteAdeleRing (𝓞 K) K)) =
        (finiteIdealSubgroup K (FiniteAdeleRing.toFractionalIdeal c₁) :
          Set (FiniteAdeleRing (𝓞 K) K)) := by
      have h := mul_finiteIdealSubgroup K c₂ (FiniteAdeleRing.toFractionalIdeal b)
      rw [← map_mul, mul_comm c₂ b] at h
      simpa only [mul_comm] using h
    rw [← himg]
    exact Set.preimage_image_eq _ (ContinuousAddEquiv.mulRight c₂).injective
  have heval := congrArg (fun μ : Measure (FiniteAdeleRing (𝓞 K) K) ↦
      μ (finiteIdealSubgroup K (FiniteAdeleRing.toFractionalIdeal c₁) :
        Set (FiniteAdeleRing (𝓞 K) K))) hmap_c₂
  rw [Measure.map_apply (continuous_mul_const _).measurable (measurableSet_finiteIdealSubgroup K _),
    hpre_c₂, _root_.smul_apply, smul_eq_mul, hint_case c₁ hc₁_int] at heval
  have hnorm_prod : ((FractionalIdeal.absNorm
      (FiniteAdeleRing.toFractionalIdeal c₁ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ) =
      ((FractionalIdeal.absNorm
        (FiniteAdeleRing.toFractionalIdeal b : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ) *
      ((FractionalIdeal.absNorm
        (FiniteAdeleRing.toFractionalIdeal c₂ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ) := by
    change ((FractionalIdeal.absNorm
      ((FiniteAdeleRing.toFractionalIdeal (b * c₂) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ) = _
    rw [map_mul, Units.val_mul, map_mul, Rat.cast_mul]
  rw [heval, ← mul_assoc, ← ENNReal.ofReal_mul hN₂_pos.le, hnorm_prod, mul_inv,
    mul_comm ((FractionalIdeal.absNorm _ : ℚ) : ℝ)⁻¹, ← mul_assoc,
    mul_inv_cancel₀ hN₂_pos.ne', one_mul]

/-- The measure of `finiteIdealSubgroup K (toFractionalIdeal b)` equals the idele norm of
`ofFiniteIdele (𝓞 K) K b` times the measure of the integral finite adeles. -/
theorem finAdeleHaar_finiteIdealSubgroup_toFractionalIdeal (b : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    finAdeleHaar K (finiteIdealSubgroup K (FiniteAdeleRing.toFractionalIdeal b) :
        Set (FiniteAdeleRing (𝓞 K) K)) =
      ((TauCeti.GlobalNumberFields.ideleNorm
        (IdeleGroup.ofFiniteIdele (𝓞 K) K b) : ℝ≥0) : ℝ≥0∞) *
        finAdeleHaar K (FiniteAdeleRing.integralAdeles (𝓞 K) K :
          Set (FiniteAdeleRing (𝓞 K) K)) := by
  rw [finAdeleHaar_finiteIdealSubgroup K (FiniteAdeleRing.toFractionalIdeal b),
    ← coe_ideleNorm_ofFiniteIdele K b, ENNReal.ofReal_coe_nnreal]

/-- Scaling of `finAdeleHaar K` under right multiplication by a finite idele. -/
theorem map_mul_right_finAdeleHaar (b : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    Measure.map (fun x : FiniteAdeleRing (𝓞 K) K ↦ x * (b : FiniteAdeleRing (𝓞 K) K))
      (finAdeleHaar K) =
      ((TauCeti.GlobalNumberFields.ideleNorm
        (IdeleGroup.ofFiniteIdele (𝓞 K) K b) : ℝ≥0) : ℝ≥0∞)⁻¹ • finAdeleHaar K :=
  finAdeleHaar_map_mulRight_of_measure K b (by simp [Units.ne_zero]) ENNReal.coe_ne_top
    (finAdeleHaar_finiteIdealSubgroup_toFractionalIdeal K b)

/-- Change of variables in a Bochner integral with respect to `finAdeleHaar K` under right
multiplication by a finite idele. -/
theorem integral_comp_mul_right_finAdeleHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : FiniteAdeleRing (𝓞 K) K → E) (b : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    ∫ x, f (x * (b : FiniteAdeleRing (𝓞 K) K)) ∂(finAdeleHaar K) =
      (((TauCeti.GlobalNumberFields.ideleNorm
        (IdeleGroup.ofFiniteIdele (𝓞 K) K b) : ℝ≥0) : ℝ)⁻¹) •
        ∫ x, f x ∂(finAdeleHaar K) := by
  have h := (ContinuousAddEquiv.mulRight b).toHomeomorph.measurableEmbedding.integral_map
    (μ := finAdeleHaar K) f
  have hmap := map_mul_right_finAdeleHaar K b
  change ∫ y, f y ∂Measure.map (fun x ↦ x * (b : FiniteAdeleRing (𝓞 K) K)) (finAdeleHaar K) =
    ∫ x, f (x * (b : FiniteAdeleRing (𝓞 K) K)) ∂(finAdeleHaar K) at h
  rw [hmap, integral_smul_measure, ENNReal.toReal_inv, ENNReal.coe_toReal] at h
  exact h.symm

/-! #### 3c. Global adelic Haar measure -/

/-- The canonical self-dual additive Haar measure on `AdeleRing (𝓞 K) K`, defined as the product
of `infAdeleHaar K` and `finAdeleHaar K`. -/
noncomputable def adelicHaar : Measure (AdeleRing (𝓞 K) K) :=
  (infAdeleHaar K).prod (finAdeleHaar K)

/-- `adelicHaar K` is an additive Haar measure on `AdeleRing (𝓞 K) K`. -/
instance instIsAddHaarMeasureAdelicHaar : IsAddHaarMeasure (adelicHaar K) := by
  have : SigmaFinite (finAdeleHaar K) := inferInstance
  exact Measure.prod.instIsAddHaarMeasure (infAdeleHaar K) (finAdeleHaar K)

private lemma ideleNorm_eq_inf_mul_fin (g : IdeleGroup (𝓞 K) K) :
    ((TauCeti.GlobalNumberFields.ideleNorm g : ℝ≥0) : ℝ) =
      mixedEmbedding.norm (InfiniteAdeleRing.ringEquiv_mixedSpace K (g : AdeleRing (𝓞 K) K).1) *
        ((TauCeti.GlobalNumberFields.ideleNorm
          (IdeleGroup.ofFiniteIdele (𝓞 K) K
            (IdeleGroup.toFiniteIdele (𝓞 K) K g)) : ℝ≥0) : ℝ) := by
  let u : (InfiniteAdeleRing K)ˣ :=
    Units.map (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)) g
  let b : (FiniteAdeleRing (𝓞 K) K)ˣ := IdeleGroup.toFiniteIdele (𝓞 K) K g
  have hg :
      g = IdeleGroup.ofInfiniteIdele (𝓞 K) K u * IdeleGroup.ofFiniteIdele (𝓞 K) K b := by
    apply Units.ext
    rw [Units.val_mul, IdeleGroup.coe_ofInfiniteIdele, IdeleGroup.coe_ofFiniteIdele]
    apply Prod.ext
    · change (g : AdeleRing (𝓞 K) K).1 = (g : AdeleRing (𝓞 K) K).1 * 1
      simp
    · rw [Prod.snd_mul, one_mul, IdeleGroup.coe_toFiniteIdele]
  have hinf_unit : IdeleGroup.toFiniteIdele (𝓞 K) K (IdeleGroup.ofInfiniteIdele (𝓞 K) K u) ∈
      FiniteAdeleRing.integralUnits (𝓞 K) K := by
    rw [IdeleGroup.toFiniteIdele_ofInfiniteIdele]
    exact (FiniteAdeleRing.integralUnits (𝓞 K) K).one_mem
  have hinf_norm := TauCeti.GlobalNumberFields.mixedEmbedding_norm_eq_ideleNorm hinf_unit
  have hcoe_inf : (IdeleGroup.ofInfiniteIdele (𝓞 K) K u : AdeleRing (𝓞 K) K).1 =
      (g : AdeleRing (𝓞 K) K).1 := by
    rw [IdeleGroup.coe_ofInfiniteIdele]
    rfl
  rw [hcoe_inf] at hinf_norm
  conv_lhs => rw [hg]
  rw [map_mul, Units.val_mul, NNReal.coe_mul, hinf_norm]

/-- Scaling of `adelicHaar K` under right multiplication by a global idele `g`. -/
theorem map_mul_right_adelicHaar (g : IdeleGroup (𝓞 K) K) :
    Measure.map (fun x : AdeleRing (𝓞 K) K ↦ x * (g : AdeleRing (𝓞 K) K)) (adelicHaar K) =
      ((TauCeti.GlobalNumberFields.ideleNorm g : ℝ≥0) : ℝ≥0∞)⁻¹ • adelicHaar K := by
  let u : (InfiniteAdeleRing K)ˣ :=
    Units.map (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)) g
  let b : (FiniteAdeleRing (𝓞 K) K)ˣ := IdeleGroup.toFiniteIdele (𝓞 K) K g
  have hprod_map : (fun x : AdeleRing (𝓞 K) K ↦ x * (g : AdeleRing (𝓞 K) K)) =
      Prod.map (fun x : InfiniteAdeleRing K ↦ x * (u : InfiniteAdeleRing K))
        (fun y : FiniteAdeleRing (𝓞 K) K ↦ y * (b : FiniteAdeleRing (𝓞 K) K)) := by
    funext x
    exact Prod.ext rfl (by
      rw [Prod.map_snd, IdeleGroup.coe_toFiniteIdele]
      rfl)
  have : SFinite (finAdeleHaar K) := inferInstance
  have h1 := Measure.map_prod_map (infAdeleHaar K) (finAdeleHaar K)
    (continuous_mul_const (u : InfiniteAdeleRing K)).measurable
    (continuous_mul_const (b : FiniteAdeleRing (𝓞 K) K)).measurable
  change Measure.map (fun x : AdeleRing (𝓞 K) K ↦ x * (g : AdeleRing (𝓞 K) K))
    ((infAdeleHaar K).prod (finAdeleHaar K)) = _
  rw [hprod_map, ← h1, map_mul_right_infAdeleHaar K u, map_mul_right_finAdeleHaar K b,
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  congr 1
  have hnorm := ideleNorm_eq_inf_mul_fin K g
  have hN_pos : (0 : ℝ) < ((TauCeti.GlobalNumberFields.ideleNorm g : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.mpr (Units.ne_zero _).bot_lt
  have hinf_pos : (0 : ℝ) <
      mixedEmbedding.norm
        (InfiniteAdeleRing.ringEquiv_mixedSpace K (g : AdeleRing (𝓞 K) K).1) :=
    lt_of_le_of_ne (mixedEmbedding.norm_nonneg _)
      (Ne.symm (TauCeti.NumberField.mixedEmbedding.isUnit_iff_norm_ne_zero.mp
        (u.isUnit.map (InfiniteAdeleRing.ringEquiv_mixedSpace K))))
  have hfin_pos : (0 : ℝ) < ((TauCeti.GlobalNumberFields.ideleNorm
      (IdeleGroup.ofFiniteIdele (𝓞 K) K b) : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.mpr (Units.ne_zero _).bot_lt
  have hcoe_u : (u : InfiniteAdeleRing K) = (g : AdeleRing (𝓞 K) K).1 := rfl
  rw [hcoe_u, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_inv_of_pos hfin_pos,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hinf_pos.le), ← mul_inv, ← hnorm,
    ENNReal.ofReal_inv_of_pos hN_pos, ENNReal.ofReal_coe_nnreal]

/-- Change of variables in a Bochner integral with respect to `adelicHaar K` under right
multiplication by a global idele `g`. -/
theorem integral_comp_mul_right_adelicHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : AdeleRing (𝓞 K) K → E) (g : IdeleGroup (𝓞 K) K) :
    ∫ x : AdeleRing (𝓞 K) K, f (x * (g : AdeleRing (𝓞 K) K)) ∂(adelicHaar K) =
      (((TauCeti.GlobalNumberFields.ideleNorm g : ℝ≥0) : ℝ)⁻¹) •
        ∫ x : AdeleRing (𝓞 K) K, f x ∂(adelicHaar K) := by
  have h := (ContinuousAddEquiv.mulRight g).toHomeomorph.measurableEmbedding.integral_map
    (μ := adelicHaar K) f
  have hmap := map_mul_right_adelicHaar K g
  change ∫ y, f y ∂Measure.map (fun x ↦ x * (g : AdeleRing (𝓞 K) K)) (adelicHaar K) =
    ∫ x, f (x * (g : AdeleRing (𝓞 K) K)) ∂(adelicHaar K) at h
  rw [hmap, integral_smul_measure, ENNReal.toReal_inv, ENNReal.coe_toReal] at h
  exact h.symm

end NumberField.AdelicTheta.Global
