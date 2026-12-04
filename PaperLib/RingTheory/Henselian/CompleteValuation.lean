/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Topology.Algebra.Valued.NormedValued

import PaperLib.RingTheory.Henselian.LocalAlgebra.Characterization
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Henselianity of Valuation Subrings of Complete Ultrametric Fields

This module proves under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that
any valuation subring `V` of a complete, nontrivially normed ultrametric field `K` satisfying
`x ∈ V ↔ ‖x‖ ≤ 1` is a Henselian local ring, and deduces this in particular for the valuation
subring of `NormedField.valuation (K := K)`.

## Main results

* `PaperLib.NormedField.henselianLocalRing_of_mem_iff_norm_le_one`: any valuation subring `V` of a
  complete nontrivially normed ultrametric field `K` whose underlying set is `{x : K | ‖x‖ ≤ 1}`
  is a Henselian local ring.
* `PaperLib.NormedField.henselianLocalRing_valuationSubring`: the valuation subring
  `(NormedField.valuation (K := K)).valuationSubring` of a complete nontrivially normed ultrametric
  field `K` is a Henselian local ring.

## References

* S. Bosch, U. Güntzer, and R. Remmert, *Non-Archimedean Analysis*, Grundlehren der
  mathematischen Wissenschaften 261, Springer, 1984, DOI `10.1007/978-3-642-52229-1`.
* M. Raynaud, *Anneaux locaux henséliens*, Lecture Notes in Mathematics 169, Springer, 1970,
  DOI `10.1007/bfb0069571`.
-/

public section

open Polynomial IsLocalRing

namespace PaperLib.NormedField

universe u

private lemma exists_pow_eq_mul_of_norm_le_one {K : Type u} [NormedField K]
    (V : ValuationSubring K) (hV : ∀ x : K, x ∈ V ↔ ‖x‖ ≤ 1) {a b : V}
    (ha : a ≠ 0) (hb : b ∈ maximalIdeal V) :
    ∃ (n : ℕ) (c : V), b ^ n = c * a := by
  have hb_nonunit : ¬ IsUnit b := mem_nonunits_iff.mp ((mem_maximalIdeal b).mp hb)
  have hb_lt : ‖(b : K)‖ < 1 := by
    refine lt_of_le_of_ne ((hV b).mp b.2) fun heq ↦ hb_nonunit ?_
    have hb0 : (b : K) ≠ 0 := fun h ↦ by
      rw [h, norm_zero] at heq
      exact zero_ne_one heq
    refine isUnit_iff_exists_inv.mpr ⟨⟨(b : K)⁻¹, (hV _).mpr (by rw [norm_inv, heq, inv_one])⟩,
      Subtype.ext ?_⟩
    exact mul_inv_cancel₀ hb0
  have ha0 : (a : K) ≠ 0 := fun h ↦ ha (Subtype.ext h)
  have ha_pos : 0 < ‖(a : K)‖ := norm_pos_iff.mpr ha0
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one ha_pos hb_lt
  have hdiv_le : ‖(b : K) ^ n / (a : K)‖ ≤ 1 := by
    rw [norm_div, norm_pow, div_le_one ha_pos]
    exact hn.le
  refine ⟨n, ⟨(b : K) ^ n / (a : K), (hV _).mpr hdiv_le⟩, Subtype.ext ?_⟩
  exact (div_mul_cancel₀ _ ha0).symm

private lemma ker_eq_bot_or_maximalIdeal {K : Type u} [NormedField K]
    (V : ValuationSubring K) (hV : ∀ x : K, x ∈ V ↔ ‖x‖ ≤ 1)
    (S : Type u) [CommRing S] [Algebra V S] [IsDomain S] :
    RingHom.ker (algebraMap V S) = ⊥ ∨ RingHom.ker (algebraMap V S) = maximalIdeal V := by
  by_cases hbot : RingHom.ker (algebraMap V S) = ⊥
  · exact Or.inl hbot
  · right
    have hprime : (RingHom.ker (algebraMap V S)).IsPrime := RingHom.ker_isPrime (algebraMap V S)
    have hle : RingHom.ker (algebraMap V S) ≤ maximalIdeal V :=
      le_maximalIdeal (Ideal.IsPrime.ne_top hprime)
    refine le_antisymm hle fun b hb ↦ ?_
    obtain ⟨a, ha_mem, ha_ne⟩ := (Submodule.ne_bot_iff _).mp hbot
    obtain ⟨n, c, hpow⟩ := exists_pow_eq_mul_of_norm_le_one V hV ha_ne hb
    have hpow_mem : b ^ n ∈ RingHom.ker (algebraMap V S) := by
      rw [hpow]
      exact Ideal.mul_mem_left _ c ha_mem
    exact hprime.mem_of_pow_mem n hpow_mem

private lemma isLocalRing_of_ker_eq_maximalIdeal {K : Type u} [Field K] (V : ValuationSubring K)
    (S : Type u) [CommRing S] [Algebra V S] [Module.Finite V S] [IsDomain S]
    (hker : RingHom.ker (algebraMap V S) = maximalIdeal V) :
    IsLocalRing S := by
  have : Algebra.IsIntegral V S := Algebra.IsIntegral.of_finite V S
  have hker_le : maximalIdeal V ≤ RingHom.ker (algebraMap V S) := hker.ge
  let f : ResidueField V →+* S :=
    Ideal.Quotient.lift (maximalIdeal V) (algebraMap V S) fun _ hx ↦ hker_le hx
  let _ : Algebra (ResidueField V) S := f.toAlgebra
  have hf_inj : Function.Injective (algebraMap (ResidueField V) S) := f.injective
  have : IsScalarTower V (ResidueField V) S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsIntegral (ResidueField V) S := Algebra.IsIntegral.tower_top V
  have hfield : IsField S :=
    (Algebra.IsIntegral.isField_iff_isField hf_inj).mp (Field.toIsField (ResidueField V))
  let _ : Field S := hfield.toField
  infer_instance

private lemma isUnit_of_spectralNorm_eq_one {K : Type u} [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] (V : ValuationSubring K)
    (hV : ∀ x : K, x ∈ V ↔ ‖x‖ ≤ 1)
    {S L : Type u} [CommRing S] [Algebra V S] [Module.Finite V S]
    [Field L] [Algebra V L] [Algebra S L] [Algebra K L] [IsScalarTower V S L]
    [IsScalarTower V K L] [Algebra.IsAlgebraic K L]
    (hmin : ∀ y : S, minpoly K (algebraMap S L y) = (minpoly V y).map (algebraMap V K))
    {y : S} (hy_spec : spectralNorm K L (algebraMap S L y) = 1) :
    IsUnit y := by
  have hy_int : IsIntegral V y := (Algebra.IsIntegral.of_finite V S).isIntegral y
  let p : V[X] := minpoly V y
  have hspec_eq : ‖algebraMap V K (p.coeff 0)‖ ^
      (1 / ((minpoly K (algebraMap S L y)).natDegree : ℝ)) = 1 := by
    rw [← coeff_map (algebraMap V K), ← hmin y,
      ← spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow K L (algebraMap S L y)]
    exact hy_spec
  have hyL_int : IsIntegral K (algebraMap S L y) :=
    (hy_int.map (IsScalarTower.toAlgHom V S L)).tower_top
  have hpow_pos : (0 : ℝ) < 1 / (minpoly K (algebraMap S L y)).natDegree := by
    have hdeg_pos : 0 < (minpoly K (algebraMap S L y)).natDegree := minpoly.natDegree_pos hyL_int
    positivity
  have hcoeff0_norm : ‖((p.coeff 0 : V) : K)‖ = 1 := by
    refine le_antisymm ((hV _).mp (p.coeff 0).2) ?_
    by_contra! hlt
    have h1 : ‖algebraMap V K (p.coeff 0)‖ ^
        (1 / ((minpoly K (algebraMap S L y)).natDegree : ℝ)) < 1 :=
      Real.rpow_lt_one (norm_nonneg _) hlt hpow_pos
    exact h1.ne hspec_eq
  have hc0_unit : IsUnit (p.coeff 0) := by
    have h0 : ((p.coeff 0 : V) : K) ≠ 0 := fun h ↦ by
      rw [h, norm_zero] at hcoeff0_norm
      exact zero_ne_one hcoeff0_norm
    refine isUnit_iff_exists_inv.mpr ⟨⟨((p.coeff 0 : V) : K)⁻¹,
      (hV _).mpr (by rw [norm_inv, hcoeff0_norm, inv_one])⟩, Subtype.ext ?_⟩
    exact mul_inv_cancel₀ h0
  obtain ⟨u, hu⟩ := hc0_unit.exists_left_inv
  have hev := congrArg (aeval y) (divX_mul_X_add p)
  rw [minpoly.aeval V y, map_add, map_mul, aeval_X, aeval_C] at hev
  refine isUnit_iff_exists_inv.mpr ⟨-(algebraMap V S u * aeval y p.divX), ?_⟩
  calc
    y * -(algebraMap V S u * aeval y p.divX)
        = -(algebraMap V S u * (aeval y p.divX * y)) := by ring
    _ = -(algebraMap V S u * -algebraMap V S (p.coeff 0)) := by
      rw [eq_neg_of_add_eq_zero_left hev]
    _ = algebraMap V S (u * p.coeff 0) := by
      rw [mul_neg, neg_neg, map_mul]
    _ = 1 := by
      rw [hu, map_one]

private lemma isLocalRing_of_ker_eq_bot {K : Type u} [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] (V : ValuationSubring K)
    (hV : ∀ x : K, x ∈ V ↔ ‖x‖ ≤ 1)
    (S : Type u) [CommRing S] [Algebra V S] [Module.Finite V S] [IsDomain S]
    (hker : RingHom.ker (algebraMap V S) = ⊥) :
    IsLocalRing S := by
  classical
  let L : Type u := FractionRing S
  have hinj_VS : Function.Injective (algebraMap V S) :=
    (RingHom.injective_iff_ker_eq_bot _).mpr hker
  have hinj_VL : Function.Injective (algebraMap V L) := by
    rw [IsScalarTower.algebraMap_eq V S L]
    exact (IsFractionRing.injective S L).comp hinj_VS
  let fKL : K →+* L := IsFractionRing.lift hinj_VL
  let _ : Algebra K L := fKL.toAlgebra
  have hscalar_VKL : IsScalarTower V K L := by
    refine IsScalarTower.of_algebraMap_eq fun x ↦ ?_
    change algebraMap V L x = fKL (algebraMap V K x)
    exact (IsFractionRing.lift_algebraMap hinj_VL x).symm
  have h_alg : Algebra.IsAlgebraic K L := by
    have hS_alg : ∀ s : S, IsAlgebraic K (algebraMap S L s) := fun s ↦ by
      have hs_int_V : IsIntegral V s := (Algebra.IsIntegral.of_finite V S).isIntegral s
      have hs_int_VL : IsIntegral V (algebraMap S L s) :=
        hs_int_V.map (IsScalarTower.toAlgHom V S L)
      have hs_int_KL : IsIntegral K (algebraMap S L s) := hs_int_VL.tower_top
      exact hs_int_KL.isAlgebraic
    refine ⟨fun z ↦ ?_⟩
    obtain ⟨s, t, _, rfl⟩ := IsFractionRing.div_surjective (A := S) z
    exact (hS_alg s).mul (hS_alg t).inv
  have hminpoly_eq : ∀ y : S, minpoly K (algebraMap S L y) =
      (minpoly V y).map (algebraMap V K) := fun y ↦
    minpoly.isIntegrallyClosed_eq_field_fractions K L
      ((Algebra.IsIntegral.of_finite V S).isIntegral y)
  have hspec_le : ∀ y : S, spectralNorm K L (algebraMap S L y) ≤ 1 := fun y ↦ by
    rw [spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow K L, hminpoly_eq y, coeff_map]
    have h0 : ‖algebraMap V K ((minpoly V y).coeff 0)‖ ≤ 1 := (hV _).mp ((minpoly V y).coeff 0).2
    exact Real.rpow_le_one (norm_nonneg _) h0 (by positivity)
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x ↦ ?_
  rcases (hspec_le x).eq_or_lt with h1 | hlt
  · exact Or.inl (isUnit_of_spectralNorm_eq_one V hV hminpoly_eq h1)
  · right
    refine isUnit_of_spectralNorm_eq_one V hV hminpoly_eq ?_
    have hnonarch : IsNonarchimedean (spectralNorm K L) := isNonarchimedean_spectralNorm
    have hne : spectralNorm K L (1 : L) ≠ spectralNorm K L (-(algebraMap S L x)) := by
      rw [spectralNorm_one, spectralNorm_neg (h_alg.isAlgebraic _)]
      exact ne_of_gt hlt
    have heq := IsNonarchimedean.add_eq_max_of_ne
      (fun z ↦ spectralNorm_neg (h_alg.isAlgebraic z)) hnonarch hne
    rw [show algebraMap S L (1 - x) = (1 : L) + -(algebraMap S L x) by
      rw [map_sub, map_one, sub_eq_add_neg]]
    rw [heq, spectralNorm_one, spectralNorm_neg (h_alg.isAlgebraic _)]
    exact max_eq_left hlt.le

/-- Any valuation subring `V` of a complete, nontrivially normed ultrametric field `K` whose
underlying set equals `{x : K | ‖x‖ ≤ 1}` is a Henselian local ring. -/
theorem henselianLocalRing_of_mem_iff_norm_le_one {K : Type u} [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] (V : ValuationSubring K)
    (hV : ∀ x : K, x ∈ V ↔ ‖x‖ ≤ 1) : HenselianLocalRing V := by
  refine TauCeti.HenselianLocalRing.henselianLocalRing_of_forall_finite_isDomain_isLocalRing
    fun S _ _ _ _ ↦ ?_
  rcases ker_eq_bot_or_maximalIdeal V hV S with hker | hker
  · exact isLocalRing_of_ker_eq_bot V hV S hker
  · exact isLocalRing_of_ker_eq_maximalIdeal V S hker

/-- The valuation subring `(NormedField.valuation (K := K)).valuationSubring` of a complete,
nontrivially normed ultrametric field `K` is a Henselian local ring. -/
theorem henselianLocalRing_valuationSubring (K : Type u) [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] :
    HenselianLocalRing (NormedField.valuation (K := K)).valuationSubring :=
  henselianLocalRing_of_mem_iff_norm_le_one _ fun x ↦ by
    rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply]
    exact NNReal.coe_le_one.symm

end PaperLib.NormedField
