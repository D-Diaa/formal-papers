/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.MultiplicativeIdeal.KrullType
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Height-One Prime Localizations of Krull Domains

This module establishes the classical theorem that localizing a Krull domain (in the defining-family
formulation `Ring.IsKrullDomain`) at any prime ideal of Krull height one yields a discrete valuation
ring, without assuming that the base ring is Noetherian. All results are proved under standard Lean
axioms.

## Main results

* `PaperLib.Krull.isDiscreteValuationRing_of_isLocalization_atPrime_of_isKrullDomain`:
  Every height-one prime localization `O` of a Krull domain `Λ` is a discrete valuation ring.
* `PaperLib.Krull.isDiscreteValuationRing_atPrime_of_isKrullDomain`:
  Specialization to the canonical localization `Localization.AtPrime P`.

## References

* Malcolm Griffin, *Rings of Krull type*, J. Reine Angew. Math. **229** (1968), 1–27,
  doi:10.1515/crll.1968.229.1.
* Nicolas Bourbaki, *Commutative Algebra. Chapters 1–7*, Elements of Mathematics, Springer, 1989,
  Chapter VII, §1, ISBN 3-540-19371-5.
* Hideyuki Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics **8**,
  Cambridge University Press, 1987, §12, doi:10.1017/cbo9781139171762.
-/

namespace PaperLib.Krull

private lemma center_ne_bot_of_isDiscreteRankOne {Λ : Type*} [CommRing Λ] [IsDomain Λ]
    (ℱ : Ring.DefiningFamily Λ (FractionRing Λ)) (hD : ℱ.IsDiscreteRankOne) (ω : ℱ.Index) :
    ℱ.center ω ≠ ⊥ := by
  intro hbot
  have hPrime : (ℱ.center ω).IsPrime := ℱ.isPrime_center ω
  have hDVR : IsDiscreteValuationRing (ℱ.subring ω) :=
    (Ring.DefiningFamily.isDiscreteRankOne_def ℱ).mp hD ω
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (ℱ.subring ω)
  have hloc := ℱ.isLocalization_center ω
  obtain ⟨⟨a, s⟩, ha⟩ :=
    @IsLocalization.mk'_surjective _ _ (ℱ.center ω).primeCompl (ℱ.subring ω) _ _ hloc ϖ
  have ha0 : a ≠ 0 := by
    intro h0
    apply hϖ.ne_zero
    rw [← ha, h0]
    exact @IsLocalization.mk'_zero _ _ (ℱ.center ω).primeCompl (ℱ.subring ω) _ _ hloc s
  have ha_not : a ∉ ℱ.center ω := by
    rw [hbot, Submodule.mem_bot]
    exact ha0
  have hunit : IsUnit (algebraMap Λ (ℱ.subring ω) a) := by
    simpa only [Ring.DefiningFamily.mem_center_iff, not_not] using ha_not
  have hs_unit : IsUnit (algebraMap Λ (ℱ.subring ω) (s : Λ)) :=
    @IsLocalization.map_units _ _ (ℱ.center ω).primeCompl (ℱ.subring ω) _ _ hloc s
  obtain ⟨u, hu⟩ := hunit
  obtain ⟨v, hv⟩ := hs_unit
  have hmul : algebraMap Λ (ℱ.subring ω) (s : Λ) * ϖ = algebraMap Λ (ℱ.subring ω) a := by
    rw [← ha]
    exact @IsLocalization.mk'_spec' _ _ (ℱ.center ω).primeCompl (ℱ.subring ω) _ _ hloc a s
  have heq : ϖ = ↑(v⁻¹ * u) := by
    rw [Units.val_mul, hu, ← hmul, ← mul_assoc, ← hv, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_mul]
  exact hϖ.not_isUnit (heq ▸ Units.isUnit _)

private lemma exists_center_le_of_isDiscreteRankOne {Λ : Type*} [CommRing Λ] [IsDomain Λ]
    (ℱ : Ring.DefiningFamily Λ (FractionRing Λ)) (hD : ℱ.IsDiscreteRankOne)
    {P : Ideal Λ} [P.IsPrime] (hPne : P ≠ ⊥) :
    ∃ ω : ℱ.Index, ℱ.center ω ≤ P := by
  classical
  have hDR1 : ∀ ω : ℱ.Index, IsDiscreteValuationRing (ℱ.subring ω) :=
    (Ring.DefiningFamily.isDiscreteRankOne_def ℱ).mp hD
  obtain ⟨a, haP, ha0⟩ := (Submodule.ne_bot_iff _).mp hPne
  let S : Finset ℱ.Index := (ℱ.finite_setOf_mem_center ha0).toFinset
  by_contra hnone
  have hx : ∀ ω : S, ∃ x : Λ, x ∈ ℱ.center ω.val ∧ x ∉ P := fun ω ↦
    Set.not_subset.mp fun hle ↦ hnone ⟨ω.val, hle⟩
  choose x hx_c hx_P using hx
  have hk : ∀ ω : S, ∃ k : ℕ, algebraMap Λ (ℱ.subring ω.val) a ∣
      (algebraMap Λ (ℱ.subring ω.val) (x ω)) ^ k := fun ω ↦ by
    have hDVR : IsDiscreteValuationRing (ℱ.subring ω.val) := hDR1 ω.val
    have hLoc : IsLocalRing (ℱ.subring ω.val) := ℱ.isLocalRing ω.val
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (ℱ.subring ω.val)
    have ha_sub : algebraMap Λ (ℱ.subring ω.val) a ≠ 0 := fun h0 ↦ by
      apply ha0
      apply IsFractionRing.injective Λ (FractionRing Λ)
      simpa only [SubalgebraClass.coe_algebraMap, ZeroMemClass.coe_zero, map_zero] using
        congrArg Subtype.val h0
    obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha_sub hϖ
    have hx_mem : algebraMap Λ (ℱ.subring ω.val) (x ω) ∈
        IsLocalRing.maximalIdeal (ℱ.subring ω.val) := by
      have hc := hx_c ω
      rw [ℱ.center_eq_comap_maximalIdeal] at hc
      exact hc
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hx_mem
    obtain ⟨c, hc⟩ := pow_dvd_pow_of_dvd hx_mem k
    refine ⟨k, (↑u⁻¹ : ℱ.subring ω.val) * c, ?_⟩
    calc (algebraMap Λ (ℱ.subring ω.val) (x ω)) ^ k = ϖ ^ k * c := hc
      _ = (u : ℱ.subring ω.val) * ϖ ^ k * ((↑u⁻¹ : ℱ.subring ω.val) * c) := by
        rw [mul_assoc, mul_left_comm (ϖ ^ k), ← mul_assoc _ (↑u⁻¹ : ℱ.subring ω.val),
          Units.mul_inv, one_mul]
      _ = algebraMap Λ (ℱ.subring ω.val) a * ((↑u⁻¹ : ℱ.subring ω.val) * c) := by rw [← hu]
  choose k hk_dvd using hk
  let X : Λ := ∏ ω : S, x ω ^ k ω
  have hX_notP : X ∉ P := fun hXP ↦ by
    obtain ⟨ω, -, hmem⟩ := (inferInstance : P.IsPrime).prod_mem_iff.mp hXP
    exact hx_P ω ((inferInstance : P.IsPrime).mem_of_pow_mem (k ω) hmem)
  have haK : algebraMap Λ (FractionRing Λ) a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Λ (FractionRing Λ))).mpr ha0
  let q : FractionRing Λ := algebraMap Λ (FractionRing Λ) X / algebraMap Λ (FractionRing Λ) a
  have hq_mem : ∀ ω : ℱ.Index, q ∈ ℱ.subring ω := fun ω ↦ by
    by_cases hω : ω ∈ S
    · have hdvdX : (x ⟨ω, hω⟩) ^ k ⟨ω, hω⟩ ∣ X :=
        Finset.dvd_prod_of_mem (fun w : S ↦ x w ^ k w) (Finset.mem_univ (⟨ω, hω⟩ : S))
      have hdvd_sub : algebraMap Λ (ℱ.subring ω) a ∣ algebraMap Λ (ℱ.subring ω) X :=
        (hk_dvd ⟨ω, hω⟩).trans (by rw [← map_pow]; exact map_dvd _ hdvdX)
      obtain ⟨c, hc⟩ := hdvd_sub
      have hcK : algebraMap Λ (FractionRing Λ) X = algebraMap Λ (FractionRing Λ) a * c.val := by
        simpa only [SubalgebraClass.coe_algebraMap, MulMemClass.coe_mul] using
          congrArg Subtype.val hc
      have hqc : q = c.val := by
        simp only [q, hcK]
        exact mul_div_cancel_left₀ _ haK
      exact hqc ▸ c.property
    · have ha_not : a ∉ ℱ.center ω := fun hac ↦
        hω ((ℱ.finite_setOf_mem_center ha0).mem_toFinset.mpr hac)
      have ha_unit : IsUnit (algebraMap Λ (ℱ.subring ω) a) := by
        simpa only [Ring.DefiningFamily.mem_center_iff, not_not] using ha_not
      obtain ⟨u, hu⟩ := ha_unit
      have huK : (u : ℱ.subring ω).val = algebraMap Λ (FractionRing Λ) a := by
        simpa only [SubalgebraClass.coe_algebraMap] using congrArg Subtype.val hu
      have hinvK : (↑u⁻¹ : ℱ.subring ω).val = (algebraMap Λ (FractionRing Λ) a)⁻¹ := by
        apply mul_left_cancel₀ haK
        have h1 : (u : ℱ.subring ω).val * (↑u⁻¹ : ℱ.subring ω).val = 1 :=
          congrArg Subtype.val u.mul_inv
        rw [mul_inv_cancel₀ haK, ← huK, h1]
      have hqeq : q = (algebraMap Λ (ℱ.subring ω) X * (↑u⁻¹ : ℱ.subring ω)).val := by
        change q = algebraMap Λ (FractionRing Λ) X * (↑u⁻¹ : ℱ.subring ω).val
        dsimp only [q]
        rw [div_eq_mul_inv, ← hinvK]
      rw [hqeq]
      exact (algebraMap Λ (ℱ.subring ω) X * (↑u⁻¹ : ℱ.subring ω)).property
  obtain ⟨r, hr⟩ := (ℱ.mem_range_iff_forall_mem q).mp hq_mem
  have hmul : a * r = X := IsFractionRing.injective Λ (FractionRing Λ) (by
    rw [map_mul, hr]
    simp only [q]
    exact mul_div_cancel₀ _ haK)
  exact hX_notP (hmul ▸ P.mul_mem_right r haP)

/-- Every height-one prime localization `O` of a Krull domain `Λ` (`Ring.IsKrullDomain Λ`) is a
discrete valuation ring, without assuming `Λ` is Noetherian. -/
public theorem isDiscreteValuationRing_of_isLocalization_atPrime_of_isKrullDomain {Λ : Type*}
    [CommRing Λ] [IsDomain Λ] (hKrull : Ring.IsKrullDomain Λ) {P : Ideal Λ} [P.IsPrime]
    (hP : P.height = 1) (O : Type*) [CommRing O] [IsDomain O] [Algebra Λ O]
    [IsLocalization.AtPrime O P] :
    IsDiscreteValuationRing O := by
  obtain ⟨ℱ, _, hD⟩ := (Ring.isKrullDomain_def Λ).mp hKrull
  have hPne : P ≠ ⊥ := Ideal.ne_bot_of_height_eq_one hP
  obtain ⟨ω, hω_le⟩ := exists_center_le_of_isDiscreteRankOne ℱ hD hPne
  have hPrime : (ℱ.center ω).IsPrime := ℱ.isPrime_center ω
  have hFinP : P.FiniteHeight :=
    Ideal.finiteHeight_iff_lt.mpr (Or.inr (by rw [hP]; exact ENat.natCast_lt_top 1))
  have hFinC : (ℱ.center ω).FiniteHeight :=
    Ideal.finiteHeight_of_le hω_le (inferInstance : P.IsPrime).ne_top
  have hbot_lt : (⊥ : Ideal Λ) < ℱ.center ω :=
    bot_lt_iff_ne_bot.mpr (center_ne_bot_of_isDiscreteRankOne ℱ hD ω)
  have hht_ge : 1 ≤ (ℱ.center ω).height := by
    have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hbot_lt
    simpa only [Ideal.height_bot, zero_add] using h1
  have hEq : ℱ.center ω = P :=
    Ideal.eq_of_le_of_height_le (ℱ.center ω) hω_le (by rw [hP]; exact hht_ge)
  have hlocP : IsLocalization P.primeCompl (ℱ.subring ω) := hEq ▸ ℱ.isLocalization_center ω
  have hDVR : IsDiscreteValuationRing (ℱ.subring ω) :=
    (Ring.DefiningFamily.isDiscreteRankOne_def ℱ).mp hD ω
  let e : ℱ.subring ω ≃ₐ[Λ] O := IsLocalization.algEquiv P.primeCompl (ℱ.subring ω) O
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.toRingEquiv

/-- Concrete `Localization.AtPrime P` specialization of
`isDiscreteValuationRing_of_isLocalization_atPrime_of_isKrullDomain`. -/
public theorem isDiscreteValuationRing_atPrime_of_isKrullDomain {Λ : Type*} [CommRing Λ]
    [IsDomain Λ] (hKrull : Ring.IsKrullDomain Λ) {P : Ideal Λ} [P.IsPrime] (hP : P.height = 1) :
    IsDiscreteValuationRing (Localization.AtPrime P) :=
  isDiscreteValuationRing_of_isLocalization_atPrime_of_isKrullDomain hKrull hP
    (Localization.AtPrime P)

end PaperLib.Krull
