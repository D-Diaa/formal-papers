/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.CurveDeltaAlgebra

import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.RingTheory.KrullDimension.Integral

/-!
# Strict Drop of the `δ`-Invariant under Point Blowups of Regular Surfaces

This file proves `sum_delta_affineBlowup_lt`: for a singular height-1 N-1 prime `p` in a
2-dimensional regular local ring `(R, 𝔪)` with `𝔪 = Ideal.span {x, t}`, the strict transform
primes `p₁ ⊂ B₁ = affineBlowup 𝔪 x` and `p₂ ⊂ B₂ = affineBlowup 𝔪 t` have finitely many primes
over `𝔪` (`S₁` on `B₁` and `S₂` capturing the point at infinity on `B₂`), and the sum of their
local `δ`-invariants is strictly smaller than `deltaInvariant (R ⧸ p)`.
-/

@[expose] public section

universe u

open IsLocalRing
open TauCeti TauCeti.Localization

namespace AlgebraicGeometry

section DeltaBlowupDrop

/-- On `B₁ = affineBlowup 𝔪 x`, the strict transform prime `p₁` of a nonzero prime `p ⊂ R` is not
contained in `Ideal.span {algebraMap R B₁ x}`. -/
private theorem not_strictTransformPrime_le_span_param {R : Type u} [CommRing R]
    [IsRegularLocalRing R] (hdim : ringKrullDim R = 2) {x t : R}
    (hxt : Ideal.span {x, t} = maximalIdeal R) (p : Ideal R) [p.IsPrime]
    (hp0 : p ≠ ⊥) (hxp : x ∉ p) :
    let B₁ := (maximalIdeal R).affineBlowup x (Localization.Away x)
    ¬ affineBlowupStrictTransformPrime p hxp ≤ Ideal.span {algebraMap R B₁ x} := by
  intro B₁ hle
  obtain ⟨f, hfp, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp0
  have hpow : ∀ k : ℕ, algebraMap R B₁ f ∈ Ideal.span {algebraMap R B₁ x ^ k} := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ih
      have hbp₁ : b ∈ affineBlowupStrictTransformPrime p hxp := by
        have hfp₁ : algebraMap R B₁ f ∈ affineBlowupStrictTransformPrime p hxp :=
          (affineBlowupStrictTransformPrime_comap p hxp).ge hfp
        rw [hb] at hfp₁
        exact ((affineBlowupStrictTransformPrime_isPrime p hxp).mem_or_mem hfp₁).resolve_left
          (fun hxpow ↦ notMem_affineBlowupStrictTransformPrime_param p hxp
            ((affineBlowupStrictTransformPrime_isPrime p hxp).mem_of_pow_mem m hxpow))
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hle hbp₁)
      refine Ideal.mem_span_singleton.mpr ⟨c, ?_⟩
      rw [hb, hc, pow_succ, mul_assoc]
  have hf_inf : f ∈ ⨅ k : ℕ, maximalIdeal R ^ k :=
    Ideal.mem_iInf.mpr fun k ↦
      mem_maximalIdeal_pow_of_mem_span_pow_affineBlowup hdim hxt k (hpow k)
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R)
    (IsLocalRing.maximalIdeal.isMaximal R).ne_top] at hf_inf
  exact hf0 hf_inf

/-- Existence of a homogeneous element `G ∈ 𝔪^d \ p` (`d ≥ 1`) whose strict transforms `h₁ ∈ B₁`
and `h₂ ∈ B₂` avoid every closed point of the strict transform over `𝔪` on both charts. -/
private theorem exists_good_homog_element {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (hdim : ringKrullDim R = 2) {x t : R} (hxt : Ideal.span {x, t} = maximalIdeal R)
    (p : Ideal R) [p.IsPrime] (hp0 : p ≠ ⊥) (hxp : x ∉ p) (htp : t ∉ p) :
    let hxm : x ∈ maximalIdeal R := hxt ▸ Ideal.subset_span (by simp)
    let B₁ := (maximalIdeal R).affineBlowup x (Localization.Away x)
    let B₂ := (maximalIdeal R).affineBlowup t (Localization.Away t)
    let p₁ := affineBlowupStrictTransformPrime p hxp
    let p₂ := affineBlowupStrictTransformPrime p htp
    ∃ (d : ℕ) (G : R) (h₁ : B₁) (h₂ : B₂),
      1 ≤ d ∧ G ∈ maximalIdeal R ^ d ∧ G ∉ p ∧
      algebraMap R B₁ G = algebraMap R B₁ x ^ d * h₁ ∧
      algebraMap R B₂ G = algebraMap R B₂ t ^ d * h₂ ∧
      (∀ Q : PrimeSpectrum B₁, p₁ ≤ Q.asIdeal → algebraMap R B₁ x ∈ Q.asIdeal → h₁ ∉ Q.asIdeal) ∧
      (∀ Q : PrimeSpectrum B₂, p₂ ≤ Q.asIdeal → algebraMap R B₂ t ∈ Q.asIdeal →
        (⟨divBy x t, Ideal.divBy_mem_affineBlowup hxm⟩ : B₂) ∈ Q.asIdeal → h₂ ∉ Q.asIdeal) := by
  classical
  intro hxm B₁ B₂ p₁ p₂
  have htm : t ∈ maximalIdeal R := hxt ▸ Ideal.subset_span (by simp)
  let e₁ := affineBlowupQuotSpanEquivPolynomial hdim hxt
  let π₁ : B₁ →+* Polynomial (ResidueField R) :=
    e₁.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {algebraMap R B₁ x}))
  have hπ₁_surj : Function.Surjective π₁ := e₁.surjective.comp Ideal.Quotient.mk_surjective
  have hπ₁_ker : RingHom.ker π₁ = Ideal.span {algebraMap R B₁ x} := by
    ext b
    simp only [π₁, RingHom.mem_ker, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, map_eq_zero_iff e₁ e₁.injective, Ideal.Quotient.eq_zero_iff_mem]
  let J₁ : Ideal (Polynomial (ResidueField R)) := p₁.map π₁
  by_cases hJ₁_top : J₁ = ⊤
  · refine ⟨1, t, ⟨divBy t x, Ideal.divBy_mem_affineBlowup htm⟩, 1, le_rfl, by simpa using htm,
      htp, ?_, by simp, ?_, fun Q _ _ _ h1 ↦ Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1
        isUnit_one)⟩
    · ext
      change algebraMap R (Localization.Away x) t =
        algebraMap R (Localization.Away x) x ^ 1 * divBy t x
      rw [pow_one, algebraMap_mul_divBy t x]
    · intro Q hp₁Q hxQ
      exfalso
      have hQ_map : Q.asIdeal.map π₁ = ⊤ := eq_top_iff.mpr (hJ₁_top ▸ Ideal.map_mono hp₁Q)
      obtain ⟨b, hbQ, hb1⟩ := (Ideal.mem_map_iff_of_surjective π₁ hπ₁_surj).mp
        (hQ_map ▸ Submodule.mem_top : (1 : Polynomial (ResidueField R)) ∈ Q.asIdeal.map π₁)
      have hsub : b - 1 ∈ RingHom.ker π₁ := by rw [RingHom.mem_ker, map_sub, hb1, map_one, sub_self]
      rw [hπ₁_ker] at hsub
      have h1Q : (1 : B₁) ∈ Q.asIdeal := by
        have : (1 : B₁) = b - (b - 1) := by ring
        rw [this]
        exact Q.asIdeal.sub_mem hbQ ((Ideal.span_singleton_le_iff_mem _).mpr hxQ hsub)
      exact Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1Q isUnit_one)
  · have hJ₁_ne_bot : J₁ ≠ ⊥ := by
      intro hbot
      apply not_strictTransformPrime_le_span_param hdim hxt p hp0 hxp
      intro b hb
      have h0 : π₁ b = 0 := by
        have hm : π₁ b ∈ J₁ := Ideal.mem_map_of_mem π₁ hb
        rwa [hbot, Ideal.mem_bot] at hm
      rwa [← hπ₁_ker]
    obtain ⟨F, hFJ₁⟩ := IsPrincipalIdealRing.principal J₁
    have hF0 : F ≠ 0 := fun h0 ↦ hJ₁_ne_bot (by simp [hFJ₁, h0])
    let F₀ : Polynomial (ResidueField R) := Polynomial.C F.leadingCoeff⁻¹ * F
    have hF₀_monic : F₀.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hF0)]
    have hF₀_deg : F₀.natDegree = F.natDegree := by
      rw [Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hF0))]
    let H : Polynomial (ResidueField R) := 1 + Polynomial.X * F₀
    let d : ℕ := F.natDegree + 1
    have hdeg1 : (1 : Polynomial (ResidueField R)).degree < (Polynomial.X * F₀).degree := by
      rw [Polynomial.degree_one, Polynomial.degree_mul, Polynomial.degree_X,
        Polynomial.degree_eq_natDegree hF₀_monic.ne_zero]
      exact WithBot.coe_lt_coe.mpr (by change (0 : ℕ) < 1 + F₀.natDegree; omega)
    have hH_monic : H.Monic := by
      have hXF₀ : (Polynomial.X * F₀).Monic := Polynomial.monic_X.mul hF₀_monic
      simpa [H, add_comm] using hXF₀.add_of_left hdeg1
    have hH_natDeg : H.natDegree = d := by
      dsimp only [H, d]
      rw [add_comm, Polynomial.natDegree_add_eq_left_of_degree_lt hdeg1,
        Polynomial.natDegree_X_mul hF₀_monic.ne_zero, hF₀_deg]
    have hH_coeff_d : H.coeff d = 1 := by
      rw [← hH_natDeg]; exact hH_monic.coeff_natDegree
    let u₁ : B₁ := ⟨divBy t x, Ideal.divBy_mem_affineBlowup htm⟩
    have hxt₁ : algebraMap R B₁ t = algebraMap R B₁ x * u₁ :=
      Subtype.ext (algebraMap_mul_divBy t x).symm
    have hπ₁_u₁ : π₁ u₁ = Polynomial.X := affineBlowupQuotSpanEquivPolynomial_mk_divBy hdim hxt
    have hπ₁_const : ∀ a : R, ∃ α : ResidueField R, π₁ (algebraMap R B₁ a) = Polynomial.C α := by
      intro a
      by_cases ha : a ∈ maximalIdeal R
      · refine ⟨0, ?_⟩
        rw [map_zero]
        have hx0 : π₁ (algebraMap R B₁ x) = 0 := hπ₁_ker.ge (Ideal.mem_span_singleton_self _)
        have hle : maximalIdeal R ≤ RingHom.ker (π₁.comp (algebraMap R B₁)) := by
          rw [← hxt, Ideal.span_le]
          rintro w (hw | hw)
          · rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, hw]; exact hx0
          · rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, hw, hxt₁, map_mul,
              hx0, zero_mul]
        exact hle ha
      · obtain ⟨α, _, hα⟩ := Polynomial.isUnit_iff.mp
          ((IsLocalRing.notMem_maximalIdeal.mp ha).map (π₁.comp (algebraMap R B₁)))
        exact ⟨α, hα.symm⟩
    have hπ₁_surj_C : ∀ α : ResidueField R, ∃ r : R, π₁ (algebraMap R B₁ r) = Polynomial.C α := by
      intro α
      obtain ⟨b, hb⟩ := hπ₁_surj (Polynomial.C α)
      have hgen : B₁ = Algebra.adjoin R {divBy t x} := affineBlowup_eq_adjoin_singleton hxt
      have hcoeff0 : ∀ y : Localization.Away x,
          (hy : y ∈ Algebra.adjoin R ({divBy t x} : Set (Localization.Away x))) →
          ∃ r : R, (π₁ ⟨y, hgen.symm ▸ hy⟩).coeff 0 = (π₁ (algebraMap R B₁ r)).coeff 0 := by
        intro y hy
        refine Algebra.adjoin_induction
          (p := fun y hy ↦ ∃ r : R,
            (π₁ ⟨y, hgen.symm ▸ hy⟩).coeff 0 = (π₁ (algebraMap R B₁ r)).coeff 0)
          ?_ ?_ ?_ ?_ hy
        · rintro _ rfl
          refine ⟨0, ?_⟩
          change (π₁ u₁).coeff 0 = (π₁ (algebraMap R B₁ 0)).coeff 0
          rw [hπ₁_u₁, Polynomial.coeff_X_zero]; simp only [RingHom.map_zero, Polynomial.coeff_zero]
        · intro r; exact ⟨r, rfl⟩
        · intro y₁ y₂ hy₁ hy₂ ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩
          refine ⟨r₁ + r₂, ?_⟩
          change (π₁ (⟨y₁, hgen.symm ▸ hy₁⟩ + ⟨y₂, hgen.symm ▸ hy₂⟩)).coeff 0 = _
          rw [map_add, map_add, map_add, Polynomial.coeff_add, Polynomial.coeff_add, hr₁, hr₂]
        · intro y₁ y₂ hy₁ hy₂ ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩
          refine ⟨r₁ * r₂, ?_⟩
          change (π₁ (⟨y₁, hgen.symm ▸ hy₁⟩ * ⟨y₂, hgen.symm ▸ hy₂⟩)).coeff 0 = _
          rw [map_mul, map_mul, map_mul, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero,
            hr₁, hr₂]
      obtain ⟨r, hr⟩ := hcoeff0 b.1 (hgen ▸ b.2)
      obtain ⟨β, hβ⟩ := hπ₁_const r
      have hαβ : α = β :=
        (by rw [hb, Polynomial.coeff_C_zero] : (π₁ b).coeff 0 = α).symm.trans
          (hr.trans (by rw [hβ, Polynomial.coeff_C_zero]))
      exact ⟨r, hβ.trans (congrArg Polynomial.C hαβ.symm)⟩
    have hlift : ∀ k : ℕ, ∃ r : R, π₁ (algebraMap R B₁ r) = Polynomial.C (H.coeff k) ∧
        (k = d → r = 1) := fun k ↦ by
      by_cases hkd : k = d
      · exact ⟨1, by rw [hkd, hH_coeff_d, map_one, map_one, map_one], fun _ ↦ rfl⟩
      · obtain ⟨r, hr⟩ := hπ₁_surj_C (H.coeff k); exact ⟨r, hr, fun h ↦ absurd h hkd⟩
    choose r hr_res hr_d using hlift
    let G : R := ∑ k ∈ Finset.range (d + 1), r k * x ^ (d - k) * t ^ k
    have hG_pow : G ∈ maximalIdeal R ^ d := Ideal.sum_mem _ fun k hk ↦ by
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h3 : x ^ (d - k) * t ^ k ∈ maximalIdeal R ^ d := by
        have h3' : x ^ (d - k) * t ^ k ∈ maximalIdeal R ^ (d - k + k) := by
          rw [pow_add]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hxm _) (Ideal.pow_mem_pow htm _)
        rwa [Nat.sub_add_cancel hkd] at h3'
      rw [mul_assoc]; exact Ideal.mul_mem_left _ _ h3
    let u₂ : B₂ := ⟨divBy x t, Ideal.divBy_mem_affineBlowup hxm⟩
    let h₁ : B₁ := ∑ k ∈ Finset.range (d + 1), algebraMap R B₁ (r k) * u₁ ^ k
    let h₂ : B₂ := ∑ k ∈ Finset.range (d + 1), algebraMap R B₂ (r k) * u₂ ^ (d - k)
    have hG_B₁ : algebraMap R B₁ G = algebraMap R B₁ x ^ d * h₁ := by
      simp only [G, h₁, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [map_mul, map_mul, map_pow, map_pow, hxt₁, mul_pow]
      rw [show algebraMap R B₁ (r k) * algebraMap R B₁ x ^ (d - k) *
          (algebraMap R B₁ x ^ k * u₁ ^ k) = (algebraMap R B₁ x ^ (d - k) *
          algebraMap R B₁ x ^ k) * (algebraMap R B₁ (r k) * u₁ ^ k) by ring,
        ← pow_add, Nat.sub_add_cancel hkd]
    have hG_B₂ : algebraMap R B₂ G = algebraMap R B₂ t ^ d * h₂ := by
      simp only [G, h₂, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hxt₂ : algebraMap R B₂ x = algebraMap R B₂ t * u₂ := Subtype.ext
        (algebraMap_mul_divBy x t).symm
      rw [map_mul, map_mul, map_pow, map_pow, hxt₂, mul_pow]
      rw [show algebraMap R B₂ (r k) * (algebraMap R B₂ t ^ (d - k) * u₂ ^ (d - k)) *
          algebraMap R B₂ t ^ k = (algebraMap R B₂ t ^ (d - k) *
          algebraMap R B₂ t ^ k) * (algebraMap R B₂ (r k) * u₂ ^ (d - k)) by ring,
        ← pow_add, Nat.sub_add_cancel hkd]
    have hπ₁_h₁ : π₁ h₁ = H := by
      simp only [h₁, map_sum, map_mul, map_pow, hπ₁_u₁]
      rw [Polynomial.as_sum_range_C_mul_X_pow H, hH_natDeg]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hr_res k]
    have hH_not_J₁ : H ∉ J₁ := by
      intro hHJ₁
      have hXF₀_mem : Polynomial.X * F₀ ∈ J₁ := by
        rw [hFJ₁]
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self F))
      have h1_mem : (1 : Polynomial (ResidueField R)) ∈ J₁ := by
        have : (1 : Polynomial (ResidueField R)) = H - Polynomial.X * F₀ := by simp [H]
        rw [this]
        exact J₁.sub_mem hHJ₁ hXF₀_mem
      exact hJ₁_top (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
    have hG_not_p : G ∉ p := by
      intro hGp
      have hGB₁ : algebraMap R B₁ G ∈ p₁ :=
        (affineBlowupStrictTransformPrime_comap p hxp).ge hGp
      rw [hG_B₁] at hGB₁
      have hh₁_p₁ : h₁ ∈ p₁ :=
        ((affineBlowupStrictTransformPrime_isPrime p hxp).mem_or_mem hGB₁).resolve_left
          (fun hxpow ↦ notMem_affineBlowupStrictTransformPrime_param p hxp
            ((affineBlowupStrictTransformPrime_isPrime p hxp).mem_of_pow_mem d hxpow))
      exact hH_not_J₁ (hπ₁_h₁ ▸ Ideal.mem_map_of_mem π₁ hh₁_p₁)
    refine ⟨d, G, h₁, h₂, Nat.succ_pos _, hG_pow, hG_not_p, hG_B₁, hG_B₂, ?_, ?_⟩
    · intro Q hp₁Q hxQ hh₁Q
      have hH_Q : H ∈ Q.asIdeal.map π₁ := hπ₁_h₁ ▸ Ideal.mem_map_of_mem π₁ hh₁Q
      have hXF₀_Q : Polynomial.X * F₀ ∈ Q.asIdeal.map π₁ := by
        have hle : J₁ ≤ Q.asIdeal.map π₁ := Ideal.map_mono hp₁Q
        exact hle (hFJ₁ ▸ Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _
          (Ideal.mem_span_singleton_self F)))
      have h1_Q : (1 : Polynomial (ResidueField R)) ∈ Q.asIdeal.map π₁ := by
        have : (1 : Polynomial (ResidueField R)) = H - Polynomial.X * F₀ := by simp [H]
        rw [this]
        exact (Q.asIdeal.map π₁).sub_mem hH_Q hXF₀_Q
      obtain ⟨b, hbQ, hb1⟩ := (Ideal.mem_map_iff_of_surjective π₁ hπ₁_surj).mp h1_Q
      have hsub : b - 1 ∈ RingHom.ker π₁ := by rw [RingHom.mem_ker, map_sub, hb1, map_one, sub_self]
      rw [hπ₁_ker] at hsub
      have h1B : (1 : B₁) ∈ Q.asIdeal := by
        have : (1 : B₁) = b - (b - 1) := by ring
        rw [this]
        exact Q.asIdeal.sub_mem hbQ ((Ideal.span_singleton_le_iff_mem _).mpr hxQ hsub)
      exact Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1B isUnit_one)
    · intro Q _ _ hu₂Q hh₂Q
      have hsum_split : h₂ = (∑ k ∈ Finset.range d, algebraMap R B₂ (r k) * u₂ ^ (d - k)) + 1 := by
        dsimp only [h₂]
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, hr_d d rfl, map_one]
      have hsum_mem : (∑ k ∈ Finset.range d, algebraMap R B₂ (r k) * u₂ ^ (d - k)) ∈ Q.asIdeal := by
        refine Ideal.sum_mem _ fun k hk ↦ ?_
        have hkd : k < d := Finset.mem_range.mp hk
        have hpos : 1 ≤ d - k := by omega
        have hpow : u₂ ^ (d - k) ∈ Q.asIdeal := by
          rw [← Nat.sub_add_cancel hpos, pow_succ]
          exact Q.asIdeal.mul_mem_left _ hu₂Q
        exact Q.asIdeal.mul_mem_left _ hpow
      have h1_Q : (1 : B₂) ∈ Q.asIdeal := by
        have : (1 : B₂) = h₂ - ∑ k ∈ Finset.range d, algebraMap R B₂ (r k) * u₂ ^ (d - k) := by
          rw [hsum_split]; ring
        rw [this]
        exact Q.asIdeal.sub_mem hh₂Q hsum_mem
      exact Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1_Q isUnit_one)

/-- Step 3 helper: the intermediate subalgebra `R' = A[𝔪^d / g]` lies inside `integralClosure A K`
whenever `g = G mod p` has strict transforms avoiding all closed points over `𝔪` on both charts. -/
private theorem blowupSubalgebra_le_integralClosure {R : Type u} [CommRing R]
    [IsRegularLocalRing R] {x t : R} (hxt : Ideal.span {x, t} = maximalIdeal R)
    (p : Ideal R) [p.IsPrime] (hp_dim : ringKrullDim (R ⧸ p) = 1)
    [TauCeti.Ring.IsN1 (R ⧸ p)] (hx_not_p : x ∉ p) (ht_not_p : t ∉ p)
    {d : ℕ} {G : R}
    {h₁ : (maximalIdeal R).affineBlowup x (Localization.Away x)}
    {h₂ : (maximalIdeal R).affineBlowup t (Localization.Away t)}
    (hG_not_p : G ∉ p)
    (hG_B₁ : algebraMap R _ G = algebraMap R _ x ^ d * h₁)
    (hG_B₂ : algebraMap R _ G = algebraMap R _ t ^ d * h₂)
    (hh₁_avoid : ∀ Q : PrimeSpectrum ((maximalIdeal R).affineBlowup x (Localization.Away x)),
      affineBlowupStrictTransformPrime p hx_not_p ≤ Q.asIdeal →
      algebraMap R _ x ∈ Q.asIdeal → h₁ ∉ Q.asIdeal)
    (hh₂_avoid : ∀ Q : PrimeSpectrum ((maximalIdeal R).affineBlowup t (Localization.Away t)),
      affineBlowupStrictTransformPrime p ht_not_p ≤ Q.asIdeal →
      algebraMap R _ t ∈ Q.asIdeal →
      (⟨divBy x t, Ideal.divBy_mem_affineBlowup
        (hxt ▸ Ideal.subset_span (by simp))⟩ :
          (maximalIdeal R).affineBlowup t (Localization.Away t)) ∈ Q.asIdeal →
      h₂ ∉ Q.asIdeal) :
    let A := R ⧸ p
    have _ : IsLocalRing A := IsLocalRing.of_surjective' (Ideal.Quotient.mk p)
      Ideal.Quotient.mk_surjective
    let K := FractionRing A
    let gA : A := Ideal.Quotient.mk p G
    Algebra.adjoin A { z : K | ∃ a ∈ maximalIdeal A ^ d,
        z = algebraMap A K a / algebraMap A K gA } ≤ integralClosure A K := by
  classical
  intro A _ K gA
  have hxm : x ∈ maximalIdeal R := hxt ▸ Ideal.subset_span (by simp)
  have htm : t ∈ maximalIdeal R := hxt ▸ Ideal.subset_span (by simp)
  have htx : Ideal.span {t, x} = maximalIdeal R := by rw [Set.pair_comm]; exact hxt
  let B₁ := (maximalIdeal R).affineBlowup x (Localization.Away x)
  let B₂ := (maximalIdeal R).affineBlowup t (Localization.Away t)
  let p₁ := affineBlowupStrictTransformPrime p hx_not_p
  let p₂ := affineBlowupStrictTransformPrime p ht_not_p
  let φ₁ : B₁ →+* K := affineBlowupToFractionRing p hx_not_p
  let φ₂ : B₂ →+* K := affineBlowupToFractionRing p ht_not_p
  let xA : A := Ideal.Quotient.mk p x
  let tA : A := Ideal.Quotient.mk p t
  have hxA0 : xA ≠ 0 := fun h0 ↦ hx_not_p (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have htA0 : tA ≠ 0 := fun h0 ↦ ht_not_p (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hgA0 : gA ≠ 0 := fun h0 ↦ hG_not_p (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hxK0 : algebraMap A K xA ≠ 0 := fun h0 ↦
    hxA0 (IsFractionRing.injective A K (h0.trans (map_zero _).symm))
  have htK0 : algebraMap A K tA ≠ 0 := fun h0 ↦
    htA0 (IsFractionRing.injective A K (h0.trans (map_zero _).symm))
  have hgK0 : algebraMap A K gA ≠ 0 := fun h0 ↦
    hgA0 (IsFractionRing.injective A K (h0.trans (map_zero _).symm))
  have hmaxA_eq : maximalIdeal A = Ideal.span {xA, tA} := by
    have hm := IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk p)
      Ideal.Quotient.mk_surjective
    rw [← hm, ← hxt, Ideal.map_span]
    simp [xA, tA]; rfl
  let A_ic := integralClosure A K
  have _ : Module.Finite A A_ic := TauCeti.Ring.IsN1.finite_integralClosure K
  have _ : IsNoetherianRing A_ic := IsNoetherianRing.of_finite A A_ic
  have _ : IsFractionRing A_ic K := integralClosure.isFractionRing_of_finite_extension K K
  have _ : Algebra.IsIntegral A A_ic := Algebra.IsIntegral.of_finite A A_ic
  have _ : FaithfulSMul A A_ic :=
    (faithfulSMul_iff_algebraMap_injective A A_ic).mpr fun a₁ a₂ h ↦
      IsFractionRing.injective A K (congrArg Subtype.val h)
  have hAic_dim : ringKrullDim A_ic = 1 := by
    rw [TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := A) (S := A_ic)]
    exact hp_dim
  have hAic_dimLE : Ring.DimensionLEOne A_ic := by
    refine ⟨fun {q} hq0 hq_prime ↦ ?_⟩
    by_contra hnot
    obtain ⟨m, hm_max, hqm⟩ := Ideal.exists_le_maximal q hq_prime.ne_top
    have hlt1 : (⊥ : Ideal A_ic) < q := bot_lt_iff_ne_bot.mpr hq0
    have hlt2 : q < m := lt_of_le_of_ne hqm fun h ↦ hnot (h ▸ hm_max)
    let ser : LTSeries (PrimeSpectrum A_ic) :=
      { length := 2
        toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨q, hq_prime⟩, ⟨m, hm_max.isPrime⟩]
        step := fun i ↦ by fin_cases i <;> assumption }
    have h2 : (2 : WithBot ℕ∞) ≤ ringKrullDim A_ic := by
      rw [ringKrullDim, Order.krullDim_eq_iSup_length]
      exact WithBot.coe_le_coe.mpr
        (le_iSup (fun s : LTSeries (PrimeSpectrum A_ic) ↦ (s.length : ℕ∞)) ser)
    rw [hAic_dim] at h2; exact absurd h2 (by decide)
  have _ : IsDedekindDomain A_ic :=
    (isDedekindDomain_iff A_ic K).mpr ⟨inferInstance, inferInstance, hAic_dimLE,
      fun {_} hx ↦ IsIntegrallyClosedIn.isIntegral_iff.mp hx⟩
  rw [Algebra.adjoin_le_iff]
  rintro z ⟨a, ha_pow, rfl⟩
  suffices hmem : ∃ w : A_ic, algebraMap A_ic K w = algebraMap A K a / algebraMap A K gA by
    obtain ⟨w, hw⟩ := hmem
    exact hw ▸ w.2
  refine mem_of_forall_maximal_mem_localization fun M hM ↦ ?_
  have _ : M.IsMaximal := hM
  have hM0 : M ≠ ⊥ := fun h0 ↦ by
    have h0' : (⊥ : Ideal A_ic).IsMaximal := h0 ▸ hM
    have hf' : IsField A_ic :=
      (RingEquiv.quotientBot A_ic).symm.toMulEquiv.isField
        ((Ideal.Quotient.maximal_ideal_iff_isField_quotient ⊥).mp h0')
    have hdim0 : ringKrullDim A_ic = 0 := ringKrullDim_eq_zero_of_isField hf'
    rw [hdim0] at hAic_dim; exact absurd hAic_dim (by decide)
  let V : Subalgebra A_ic K :=
    Localization.subalgebra.ofField K M.primeCompl (primeCompl_le_nonZeroDivisors M)
  have _ : IsDiscreteValuationRing V :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A_ic hM0 V
  let toV : A →+* V := (algebraMap A_ic V).comp (algebraMap A A_ic)
  have htoV_val : ∀ c : A, (toV c : K) = algebraMap A K c := fun _ ↦ rfl
  have hV_dom_A : ∀ c ∈ maximalIdeal A, toV c ∈ maximalIdeal V := fun c hc ↦ by
    have hM_over : M.comap (algebraMap A A_ic) = maximalIdeal A :=
      IsLocalRing.eq_maximalIdeal
        (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap A A_ic)
          (Algebra.IsIntegral.isIntegral (R := A)) M)
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff V M _).mpr (hM_over.ge hc)
  suffices hVmem : algebraMap A K a / algebraMap A K gA ∈ V by
    obtain ⟨w, s, hs, hsw⟩ := hVmem
    have hs0 : (s : K) ≠ 0 := fun h0 ↦ hs (by
      have h : s = 0 := Subtype.ext h0; rw [h]; exact M.zero_mem)
    refine ⟨s, hs, w, ?_⟩
    change (s : K) * (algebraMap A K a / algebraMap A K gA) = (w : K)
    rw [hsw]
    change (s : K) * ((w : K) * (s : K)⁻¹) = (w : K)
    rw [mul_comm (w : K), ← mul_assoc, mul_inv_cancel₀ hs0, one_mul]
  have hV_of_chart : ∀ (u₀ v₀ : R) (huv : Ideal.span {u₀, v₀} = maximalIdeal R)
      (hu₀p : u₀ ∉ p) (hv₀m : v₀ ∈ maximalIdeal R)
      (h_u : (maximalIdeal R).affineBlowup u₀ (Localization.Away u₀)),
      algebraMap R _ G = algebraMap R _ u₀ ^ d * h_u →
      algebraMap A K (Ideal.Quotient.mk p v₀) / algebraMap A K (Ideal.Quotient.mk p u₀) ∈ V →
      (∀ (ψ : (maximalIdeal R).affineBlowup u₀ (Localization.Away u₀) →+* V),
        (∀ b, (ψ b : K) = affineBlowupToFractionRing p hu₀p b) →
        h_u ∉ (maximalIdeal V).comap ψ) →
      algebraMap A K a / algebraMap A K gA ∈ V := by
    intro u₀ v₀ huv hu₀p hv₀m h_u hG_eq hr_V hh_avoid
    let Bu := (maximalIdeal R).affineBlowup u₀ (Localization.Away u₀)
    let φu : Bu →+* K := affineBlowupToFractionRing p hu₀p
    let uA : A := Ideal.Quotient.mk p u₀
    let vA : A := Ideal.Quotient.mk p v₀
    have huK0 : algebraMap A K uA ≠ 0 := fun h0 ↦
      hu₀p (Ideal.Quotient.eq_zero_iff_mem.mp
        (IsFractionRing.injective A K (h0.trans (map_zero _).symm)))
    have hφu_V : ∀ b : Bu, φu b ∈ V := by
      have hgen : Bu = Algebra.adjoin R {divBy v₀ u₀} := affineBlowup_eq_adjoin_singleton huv
      intro b
      let lift : Localization.Away u₀ →+* K :=
        IsLocalization.Away.lift u₀ (g := (algebraMap A K).comp (Ideal.Quotient.mk p))
          (isUnit_iff_ne_zero.mpr huK0)
      change lift b.1 ∈ V
      have hb : b.1 ∈ Algebra.adjoin R ({divBy v₀ u₀} : Set (Localization.Away u₀)) := hgen ▸ b.2
      refine Algebra.adjoin_induction (p := fun y _ ↦ lift y ∈ V) ?_ ?_
        (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact add_mem h1 h2)
        (fun _ _ _ _ h1 h2 ↦ by rw [map_mul]; exact mul_mem h1 h2) hb
      · rintro _ rfl
        have : lift (divBy v₀ u₀) = algebraMap A K vA / algebraMap A K uA :=
          affineBlowupToFractionRing_divBy p hu₀p hv₀m
        rw [this]; exact hr_V
      · intro r
        have : lift (algebraMap R (Localization.Away u₀) r) =
            algebraMap A K (Ideal.Quotient.mk p r) :=
          IsLocalization.Away.lift_eq (x := u₀) (S := Localization.Away u₀) _ _
        rw [this]; exact (toV (Ideal.Quotient.mk p r)).2
    let ψV : Bu →+* V :=
      { toFun := fun b ↦ ⟨φu b, hφu_V b⟩
        map_one' := Subtype.ext (map_one φu)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul φu _ _)
        map_zero' := Subtype.ext (map_zero φu)
        map_add' := fun _ _ ↦ Subtype.ext (map_add φu _ _) }
    have hψh_unit : IsUnit (ψV h_u) :=
      IsLocalRing.notMem_maximalIdeal.mp (hh_avoid ψV fun _ ↦ rfl)
    have hφh_eq : φu h_u = algebraMap A K gA / algebraMap A K uA ^ d := by
      apply mul_left_cancel₀ (pow_ne_zero d huK0)
      rw [mul_div_cancel₀ _ (pow_ne_zero d huK0)]
      have hmap := congrArg φu hG_eq
      rw [map_mul, map_pow, affineBlowupToFractionRing_algebraMap,
        affineBlowupToFractionRing_algebraMap] at hmap
      exact hmap.symm
    have hinv_V : (algebraMap A K gA / algebraMap A K uA ^ d)⁻¹ ∈ V := by
      have hinv_eq : ((hψh_unit.unit⁻¹ : Vˣ) : K) =
          (algebraMap A K gA / algebraMap A K uA ^ d)⁻¹ := by
        have h1 : ((hψh_unit.unit : V) : K) * ((hψh_unit.unit⁻¹ : Vˣ) : K) = 1 :=
          congrArg Subtype.val (Units.mul_inv hψh_unit.unit)
        rw [show ((hψh_unit.unit : V) : K) = algebraMap A K gA / algebraMap A K uA ^ d from
          hφh_eq] at h1
        exact mul_left_cancel₀ (div_ne_zero hgK0 (pow_ne_zero d huK0))
          (h1.trans (mul_inv_cancel₀ (div_ne_zero hgK0 (pow_ne_zero d huK0))).symm)
      exact hinv_eq ▸ (hψh_unit.unit⁻¹ : Vˣ).1.2
    have hmaxA_uv : maximalIdeal A = Ideal.span {uA, vA} := by
      have hm := IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk p)
        Ideal.Quotient.mk_surjective
      rw [← hm, ← huv, Ideal.map_span]; simp [uA, vA]; rfl
    have ha_div_V : algebraMap A K a / algebraMap A K uA ^ d ∈ V :=
      div_pow_mem_of_mem_span_pair_pow V.toSubring (fun c ↦ (toV c).2) huK0 hr_V
        (hmaxA_uv ▸ ha_pow)
    have heq : algebraMap A K a / algebraMap A K gA =
        (algebraMap A K a / algebraMap A K uA ^ d) *
          (algebraMap A K gA / algebraMap A K uA ^ d)⁻¹ := by field_simp [huK0, hgK0]
    exact heq ▸ mul_mem ha_div_V hinv_V
  let r₁ : K := algebraMap A K tA / algebraMap A K xA
  let r₂ : K := algebraMap A K xA / algebraMap A K tA
  have hV_of_r₁ : r₁ ∈ V → algebraMap A K a / algebraMap A K gA ∈ V := fun hr₁ ↦
    hV_of_chart x t hxt hx_not_p htm h₁ hG_B₁ hr₁ fun ψV hψV ↦
      hh₁_avoid ⟨(maximalIdeal V).comap ψV, Ideal.comap_isPrime _ _⟩
        (fun b hb ↦ by
          change ψV b ∈ maximalIdeal V
          have h0 : ψV b = 0 := Subtype.ext ((hψV b).trans hb)
          rw [h0]; exact zero_mem _)
        (by
          change ψV (algebraMap R B₁ x) ∈ maximalIdeal V
          have : ψV (algebraMap R B₁ x) = toV xA := Subtype.ext
            ((hψV _).trans (affineBlowupToFractionRing_algebraMap p hx_not_p x))
          rw [this]; exact hV_dom_A xA (hmaxA_eq ▸ Ideal.subset_span (by simp)))
  have hr_dichot : r₁ ∈ V ∨ r₂ ∈ V := by
    obtain ⟨c, hc | hc⟩ := ValuationRing.cond (toV xA) (toV tA)
    · left
      have hcK : algebraMap A K xA * (c : K) = algebraMap A K tA := by
        simpa [htoV_val] using congrArg Subtype.val hc
      exact (mul_left_cancel₀ hxK0 ((mul_div_cancel₀ _ hxK0).trans hcK.symm) : r₁ = c) ▸ c.2
    · right
      have hcK : algebraMap A K tA * (c : K) = algebraMap A K xA := by
        simpa [htoV_val] using congrArg Subtype.val hc
      exact (mul_left_cancel₀ htK0 ((mul_div_cancel₀ _ htK0).trans hcK.symm) : r₂ = c) ▸ c.2
  rcases hr_dichot with hr₁ | hr₂
  · exact hV_of_r₁ hr₁
  · by_cases hr₂_unit : IsUnit (⟨r₂, hr₂⟩ : V)
    · refine hV_of_r₁ ?_
      have hinv_eq : ((hr₂_unit.unit⁻¹ : Vˣ) : K) = r₁ := by
        have h1 : r₂ * ((hr₂_unit.unit⁻¹ : Vˣ) : K) = 1 :=
          congrArg Subtype.val (Units.mul_inv hr₂_unit.unit)
        apply mul_left_cancel₀ (div_ne_zero hxK0 htK0)
        rw [h1]; dsimp only [r₁, r₂]; field_simp [hxK0, htK0]
      exact hinv_eq ▸ (hr₂_unit.unit⁻¹ : Vˣ).1.2
    · exact hV_of_chart t x htx ht_not_p hxm h₂ hG_B₂ hr₂ fun ψV hψV ↦
        hh₂_avoid ⟨(maximalIdeal V).comap ψV, Ideal.comap_isPrime _ _⟩
          (fun b hb ↦ by
            change ψV b ∈ maximalIdeal V
            have h0 : ψV b = 0 := Subtype.ext ((hψV b).trans hb)
            rw [h0]; exact zero_mem _)
          (by
            change ψV (algebraMap R B₂ t) ∈ maximalIdeal V
            have : ψV (algebraMap R B₂ t) = toV tA := Subtype.ext
              ((hψV _).trans (affineBlowupToFractionRing_algebraMap p ht_not_p t))
            rw [this]; exact hV_dom_A tA (hmaxA_eq ▸ Ideal.subset_span (by simp)))
          (by
            change ψV ⟨divBy x t, Ideal.divBy_mem_affineBlowup hxm⟩ ∈ maximalIdeal V
            have : ψV ⟨divBy x t, Ideal.divBy_mem_affineBlowup hxm⟩ = ⟨r₂, hr₂⟩ := Subtype.ext
              ((hψV _).trans (affineBlowupToFractionRing_divBy p ht_not_p hxm))
            rw [this]; exact (IsLocalRing.mem_maximalIdeal _).mpr hr₂_unit)

private theorem length_le_of_addEquiv_smul {A B M N : Type u} [CommRing A] [CommRing B]
    [AddCommGroup M] [AddCommGroup N] [Module B M] [Module A N]
    (f : A →+* B) (e : M ≃+ N) (he : ∀ a m, e (f a • m) = a • e m) :
    Module.length B M ≤ Module.length A N := by
  rw [← WithBot.coe_le_coe, Module.coe_length, Module.coe_length]
  exact Order.krullDim_le_of_orderEmbedding
    { toFun := fun S : Submodule B M ↦
        { carrier := e '' (S : Set M)
          add_mem' := by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
                         exact ⟨x + y, S.add_mem hx hy, map_add e x y⟩
          zero_mem' := ⟨0, S.zero_mem, map_zero e⟩
          smul_mem' := by rintro a _ ⟨x, hx, rfl⟩
                          exact ⟨f a • x, S.smul_mem (f a) hx, he a x⟩ }
      inj' := fun S₁ S₂ h ↦ Submodule.ext fun x ↦ by
        have h1 : e x ∈ e '' (S₁ : Set M) ↔ e x ∈ e '' (S₂ : Set M) :=
          eq_iff_iff.mp (congrArg (fun P : Submodule A N ↦ e x ∈ P) h)
        rwa [e.injective.mem_set_image, e.injective.mem_set_image] at h1
      map_rel_iff' := fun {S₁ S₂} ↦ by
        change e '' (S₁ : Set M) ⊆ e '' (S₂ : Set M) ↔ (S₁ : Set M) ⊆ (S₂ : Set M)
        exact Set.image_subset_image_iff e.injective }

/-- Steps 4–5 helper: for a singular 1-dimensional N-1 local domain `A` and `g ∈ 𝔪^d \ {0}`
(`d ≥ 1`) with `R' = A[𝔪^d / g] ≤ Ã`, we have strict length drop
`Module.length R' (Ã ⧸ R') < Module.length A (Ã ⧸ A)`. -/
private theorem blowupSubalgebra_strict_length_drop {A : Type u} [CommRing A] [IsDomain A]
    [IsLocalRing A] [IsNoetherianRing A] [TauCeti.Ring.IsN1 A]
    (hdim : ringKrullDim A = 1) (hsing : ¬ IsRegularLocalRing A)
    {d : ℕ} (hd_pos : 1 ≤ d) {gA : A} (hgA_pow : gA ∈ maximalIdeal A ^ d) (hgA0 : gA ≠ 0)
    (R' : Subalgebra A (FractionRing A))
    (hR'_eq : R' = Algebra.adjoin A { z : FractionRing A | ∃ a ∈ maximalIdeal A ^ d,
        z = algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) gA })
    (hR'_le_ic : R' ≤ integralClosure A (FractionRing A)) :
    let K := FractionRing A
    let Q_A := integralClosure A K ⧸ LinearMap.range (Algebra.linearMap A (integralClosure A K))
    let Q_R' := integralClosure R' K ⧸
      LinearMap.range (Algebra.linearMap R' (integralClosure R' K))
    Module.length R' Q_R' < Module.length A Q_A := by
  intro K Q_A Q_R'
  have hgK0 : algebraMap A K gA ≠ 0 := fun h0 ↦
    hgA0 (IsFractionRing.injective A K (h0.trans (map_zero _).symm))
  obtain ⟨u, hu_not_A, hu_end⟩ := exists_endomorphism_maximalIdeal_notMem hdim hsing K
  have hu_pow : ∀ k : ℕ, 1 ≤ k → ∀ m ∈ maximalIdeal A ^ k, ∃ m' ∈ maximalIdeal A ^ k,
      u * algebraMap A K m = algebraMap A K m' := by
    intro k hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
    clear hk
    induction n with
    | zero => simpa using hu_end
    | succ r ih =>
      intro m hm
      rw [show r + 1 + 1 = (r + 1) + 1 from rfl, pow_succ] at hm
      refine Submodule.mul_induction_on (C := fun m ↦ ∃ m' ∈ maximalIdeal A ^ (r + 1) *
          maximalIdeal A, u * algebraMap A K m = algebraMap A K m') hm ?_ ?_
      · intro a₁ ha₁ a₂ ha₂
        obtain ⟨a₁', ha₁', hu₁⟩ := ih a₁ ha₁
        refine ⟨a₁' * a₂, Ideal.mul_mem_mul ha₁' ha₂, ?_⟩
        rw [map_mul, map_mul, ← mul_assoc, hu₁]
      · intro b₁ b₂ ⟨b₁', hb₁', h₁⟩ ⟨b₂', hb₂', h₂⟩
        refine ⟨b₁' + b₂', Ideal.add_mem _ hb₁' hb₂', ?_⟩
        rw [map_add, mul_add, h₁, h₂, map_add]
  have hu_R' : u ∈ R' := by
    obtain ⟨a', ha', hua'⟩ := hu_pow d hd_pos gA hgA_pow
    rw [show u = algebraMap A K a' / algebraMap A K gA by rw [← hua', mul_div_cancel_right₀ _ hgK0]]
    exact hR'_eq.symm ▸ Algebra.subset_adjoin ⟨a', ha', rfl⟩
  let A_ic := integralClosure A K
  have hIC_eq : (integralClosure R' K : Set K) = (A_ic : Set K) :=
    integralClosure_subalgebra_eq_of_le_integralClosure R' hR'_le_ic
  let L_A : Submodule A A_ic := LinearMap.range (Algebra.linearMap A A_ic)
  let L_R' : Submodule A A_ic :=
    { carrier := { z : A_ic | z.1 ∈ R' }
      add_mem' := fun {x y} hx hy ↦ R'.add_mem hx hy
      zero_mem' := zero_mem R'
      smul_mem' := fun a z hz ↦ by
        change (a • z : A_ic).1 ∈ R'
        rw [Subalgebra.coe_smul, Algebra.smul_def]
        exact mul_mem (R'.algebraMap_mem a) hz }
  have hLA_lt_LR' : L_A < L_R' := by
    refine lt_of_le_of_ne (fun z ⟨a, ha⟩ ↦ ha ▸ R'.algebraMap_mem a) fun heq ↦ ?_
    have hmem : (⟨u, hR'_le_ic hu_R'⟩ : A_ic) ∈ L_A := heq ▸ hu_R'
    obtain ⟨a, ha⟩ := hmem
    exact hu_not_A ⟨a, congrArg Subtype.val ha⟩
  let Q_R'_A := A_ic ⧸ L_R'
  have hlen_QA_ne : Module.length A Q_A ≠ ⊤ := length_integralClosure_quot_ne_top hdim.le K
  let subLR' : Submodule A Q_A := L_R'.map L_A.mkQ
  have hsub_ne : subLR' ≠ ⊥ := fun hbot ↦ by
    have hmem : L_A.mkQ ⟨u, hR'_le_ic hu_R'⟩ ∈ subLR' :=
      Submodule.mem_map_of_mem (show (⟨u, hR'_le_ic hu_R'⟩ : A_ic) ∈ L_R' from hu_R')
    rw [hbot, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmem
    obtain ⟨a, ha⟩ := hmem
    exact hu_not_A ⟨a, congrArg Subtype.val ha⟩
  have hlt_A : Module.length A (Q_A ⧸ subLR') < Module.length A Q_A := by
    have hadd : Module.length A Q_A = Module.length A subLR' + Module.length A (Q_A ⧸ subLR') :=
      Module.length_eq_add_of_exact subLR'.subtype subLR'.mkQ (Submodule.subtype_injective _)
        (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ subLR')
    have hpos : 0 < Module.length A subLR' := by
      rw [Module.length_pos_iff]
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hsub_ne
      exact ⟨⟨⟨x, hx⟩, 0, fun h ↦ hx0 (congrArg Subtype.val h)⟩⟩
    have hne : Module.length A (Q_A ⧸ subLR') ≠ ⊤ := fun htop ↦
      hlen_QA_ne (by rw [hadd, htop, add_top])
    have hne1 : Module.length A subLR' ≠ ⊤ := fun htop ↦
      hlen_QA_ne (by rw [hadd, htop, top_add])
    rw [hadd]
    exact lt_of_le_of_ne le_add_self fun heq ↦ by
      rw [← ENat.natCast_toNat hne, ← ENat.natCast_toNat hne1, ← Nat.cast_add, Nat.cast_inj] at heq
      have hposN : 0 < (Module.length A subLR').toNat := by
        rwa [← Nat.cast_lt (α := ℕ∞), Nat.cast_zero, ENat.natCast_toNat hne1]
      omega
  let eQ_A : (Q_A ⧸ subLR') ≃ₗ[A] Q_R'_A :=
    Submodule.quotientQuotientEquivQuotient L_A L_R' hLA_lt_LR'.le
  have hlt_QR'A : Module.length A Q_R'_A < Module.length A Q_A := by
    rwa [eQ_A.length_eq] at hlt_A
  let eIC : integralClosure R' K ≃+ A_ic :=
    { toFun := fun x ↦ ⟨x.1, (Set.ext_iff.mp hIC_eq x.1).mp x.2⟩
      invFun := fun y ↦ ⟨y.1, (Set.ext_iff.mp hIC_eq y.1).mpr y.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl }
  let N_R' : Submodule R' (integralClosure R' K) :=
    LinearMap.range (Algebra.linearMap R' (integralClosure R' K))
  let toFunQ : Q_R' → Q_R'_A :=
    Quotient.lift (fun x : integralClosure R' K ↦ L_R'.mkQ (eIC x)) fun x y hxy ↦
      Quotient.sound (QuotientAddGroup.leftRel_apply.mpr (by
        obtain ⟨r, hr⟩ := QuotientAddGroup.leftRel_apply.mp hxy
        change (-eIC x + eIC y).1 ∈ R'
        rw [show (-eIC x + eIC y).1 = (-x + y).1 from rfl, ← hr]; exact r.2))
  let invFunQ : Q_R'_A → Q_R' :=
    Quotient.lift (fun y : A_ic ↦ N_R'.mkQ (eIC.symm y)) fun y₁ y₂ hy ↦
      Quotient.sound (QuotientAddGroup.leftRel_apply.mpr
        ⟨⟨(-y₁ + y₂).1, QuotientAddGroup.leftRel_apply.mp hy⟩, Subtype.ext rfl⟩)
  let eIdent : Q_R' ≃+ Q_R'_A :=
    { toFun := toFunQ
      invFun := invFunQ
      left_inv := fun z ↦ Quotient.inductionOn' z fun _ ↦ rfl
      right_inv := fun z ↦ Quotient.inductionOn' z fun _ ↦ rfl
      map_add' := fun z₁ z₂ ↦ Quotient.inductionOn₂' z₁ z₂ fun _ _ ↦ rfl }
  have heIdent_smul : ∀ (a : A) (z : Q_R'), eIdent (algebraMap A R' a • z) = a • eIdent z :=
    fun a z ↦ Quotient.inductionOn' z fun x ↦ congrArg L_R'.mkQ (Subtype.ext (by
      change (algebraMap A R' a) • (x : K) = a • (x : K)
      rw [Algebra.smul_def, Algebra.smul_def]; rfl))
  refine lt_of_le_of_lt ?_ hlt_QR'A
  exact length_le_of_addEquiv_smul (algebraMap A R') eIdent heIdent_smul

private theorem deltaAtQuotient_eq_of_ofField_eq {B D K : Type u} [CommRing B] [CommRing D]
    [IsDomain D] [Field K] [Algebra D K] [IsFractionRing D K] (φ : B →+* K)
    [IsFractionRing φ.range K] (Q : Ideal B) [Q.IsPrime] [(Q.map φ.rangeRestrict).IsPrime]
    (hker : RingHom.ker φ ≤ Q) (𝔫 : Ideal D) [𝔫.IsPrime]
    (hEq : (Localization.subalgebra.ofField K 𝔫.primeCompl (primeCompl_le_nonZeroDivisors 𝔫) :
        Set K) =
      (Localization.subalgebra.ofField K (Q.map φ.rangeRestrict).primeCompl
        (primeCompl_le_nonZeroDivisors (Q.map φ.rangeRestrict)) : Set K)) :
    deltaAtQuotient (RingHom.ker φ) Q = deltaInvariant (Localization.AtPrime 𝔫) := by
  obtain ⟨eLocQ⟩ := localization_quotient_equiv_subalgebra φ Q hker
  have _ : IsDomain (Localization.AtPrime Q ⧸ (RingHom.ker φ).map _) := eLocQ.injective.isDomain
  let eSub : Localization.subalgebra.ofField K (Q.map φ.rangeRestrict).primeCompl
      (primeCompl_le_nonZeroDivisors _) ≃+*
      Localization.subalgebra.ofField K 𝔫.primeCompl (primeCompl_le_nonZeroDivisors 𝔫) :=
    { toFun := fun y ↦ ⟨y.1, (Set.ext_iff.mp hEq y.1).mpr y.2⟩
      invFun := fun y ↦ ⟨y.1, (Set.ext_iff.mp hEq y.1).mp y.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl, map_add' := fun _ _ ↦ Subtype.ext rfl }
  exact deltaInvariant_eq_of_ringEquiv
    ((eLocQ.trans eSub).trans (IsLocalization.algEquiv 𝔫.primeCompl
      (Localization.AtPrime 𝔫) _).symm.toRingEquiv)

/-- Step 6 helper: local comparison on any affine chart `B = affineBlowup 𝔪 u₀` between the
quotient delta invariant at `Q` and `deltaInvariant (Localization.AtPrime 𝔫)` for a maximal prime
`𝔫` of `R'`. -/
private theorem chart_loc_delta_eq_localizedModule_length {R : Type u} [CommRing R]
    [IsRegularLocalRing R] (p : Ideal R) [p.IsPrime] (hp_dim : ringKrullDim (R ⧸ p) = 1)
    {d : ℕ} (hd_pos : 1 ≤ d) {G : R} (hG_not_p : G ∉ p)
    (R' : Subalgebra (R ⧸ p) (FractionRing (R ⧸ p)))
    (hR'_eq :
      have _ : IsLocalRing (R ⧸ p) := IsLocalRing.of_surjective' (Ideal.Quotient.mk p)
        Ideal.Quotient.mk_surjective
      R' = Algebra.adjoin (R ⧸ p) { z : FractionRing (R ⧸ p) |
        ∃ a ∈ maximalIdeal (R ⧸ p) ^ d,
          z = algebraMap (R ⧸ p) (FractionRing (R ⧸ p)) a /
            algebraMap (R ⧸ p) (FractionRing (R ⧸ p)) (Ideal.Quotient.mk p G) })
    (hR'_le_ic : R' ≤ integralClosure (R ⧸ p) (FractionRing (R ⧸ p)))
    (u₀ v₀ : R) (huv : Ideal.span {u₀, v₀} = maximalIdeal R)
    (hu₀p : u₀ ∉ p) (hv₀m : v₀ ∈ maximalIdeal R)
    (h_u : (maximalIdeal R).affineBlowup u₀ (Localization.Away u₀))
    (hG_eq : algebraMap R _ G = algebraMap R _ u₀ ^ d * h_u)
    (Q : PrimeSpectrum ((maximalIdeal R).affineBlowup u₀ (Localization.Away u₀)))
    (hpQ : affineBlowupStrictTransformPrime p hu₀p ≤ Q.asIdeal)
    (huQ : algebraMap R _ u₀ ∈ Q.asIdeal) (hhQ : h_u ∉ Q.asIdeal) :
    let A := R ⧸ p
    let K := FractionRing A
    have _ : FaithfulSMul R' K :=
      (faithfulSMul_iff_algebraMap_injective R' K).mpr Subtype.val_injective
    let B := (maximalIdeal R).affineBlowup u₀ (Localization.Away u₀)
    let φ : B →+* K := affineBlowupToFractionRing p hu₀p
    have _ : FaithfulSMul φ.range K :=
      (faithfulSMul_iff_algebraMap_injective φ.range K).mpr Subtype.val_injective
    have _ : IsFractionRing φ.range K := IsFractionRing.of_field _ K fun z ↦ by
      obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective A z
      obtain ⟨ra, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨rb, rfl⟩ := Ideal.Quotient.mk_surjective b
      refine ⟨⟨algebraMap A K (Ideal.Quotient.mk p ra),
        ⟨algebraMap R _ ra, affineBlowupToFractionRing_algebraMap p hu₀p ra⟩⟩,
        ⟨algebraMap A K (Ideal.Quotient.mk p rb),
        ⟨algebraMap R _ rb, affineBlowupToFractionRing_algebraMap p hu₀p rb⟩⟩, rfl⟩
    let q : Ideal φ.range := Q.asIdeal.map φ.rangeRestrict
    have _ : q.IsPrime := Ideal.map_isPrime_of_surjective φ.rangeRestrict_surjective
      (fun _ hb ↦ hpQ (RingHom.mem_ker.mpr (congrArg Subtype.val hb)))
    let Aq : Subalgebra φ.range K :=
      Localization.subalgebra.ofField K q.primeCompl (primeCompl_le_nonZeroDivisors q)
    ∃ (𝔫 : PrimeSpectrum R'),
      𝔫.asIdeal.IsMaximal ∧
      (Localization.subalgebra.ofField K 𝔫.asIdeal.primeCompl
        (primeCompl_le_nonZeroDivisors 𝔫.asIdeal) : Set K) = (Aq : Set K) ∧
      deltaAtQuotient (affineBlowupStrictTransformPrime p hu₀p) Q.asIdeal =
        deltaInvariant (Localization.AtPrime 𝔫.asIdeal) := by
  classical
  intro A K _ B φ _ hfracφ q hq Aq
  have _ : IsLocalRing A := IsLocalRing.of_surjective' (Ideal.Quotient.mk p)
    Ideal.Quotient.mk_surjective
  let uA : A := Ideal.Quotient.mk p u₀
  let vA : A := Ideal.Quotient.mk p v₀
  let gA : A := Ideal.Quotient.mk p G
  have huA0 : uA ≠ 0 := fun h0 ↦ hu₀p (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hgA0 : gA ≠ 0 := fun h0 ↦ hG_not_p (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have huK0 : algebraMap A K uA ≠ 0 := fun h0 ↦
    huA0 (IsFractionRing.injective A K (h0.trans (map_zero _).symm))
  have hgK0 : algebraMap A K gA ≠ 0 := fun h0 ↦
    hgA0 (IsFractionRing.injective A K (h0.trans (map_zero _).symm))
  have hmaxA_uv : maximalIdeal A = Ideal.span {uA, vA} := by
    have hm := IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk p)
      Ideal.Quotient.mk_surjective
    rw [← hm, ← huv, Ideal.map_span]
    simp [uA, vA]; rfl
  have hA_le_Aq : ∀ a : A, algebraMap A K a ∈ Aq := fun a ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Aq.algebraMap_mem
      ⟨_, ⟨algebraMap R B r, affineBlowupToFractionRing_algebraMap p hu₀p r⟩⟩
  have hr_Aq : algebraMap A K vA / algebraMap A K uA ∈ Aq :=
    Aq.algebraMap_mem ⟨_, ⟨⟨divBy v₀ u₀, Ideal.divBy_mem_affineBlowup hv₀m⟩,
      affineBlowupToFractionRing_divBy p hu₀p hv₀m⟩⟩
  have hq_comap : q.comap φ.rangeRestrict = Q.asIdeal := by
    rw [Ideal.comap_map_of_surjective _ φ.rangeRestrict_surjective, ← RingHom.ker_eq_comap_bot]
    exact sup_eq_left.mpr fun _ hb ↦ hpQ (RingHom.mem_ker.mpr (congrArg Subtype.val hb))
  have hφh_not_q : φ.rangeRestrict h_u ∈ q.primeCompl := fun hm ↦ hhQ (hq_comap.le hm)
  have hφh_eq : φ h_u = algebraMap A K gA / algebraMap A K uA ^ d := by
    apply mul_left_cancel₀ (pow_ne_zero d huK0)
    rw [mul_div_cancel₀ _ (pow_ne_zero d huK0)]
    have hmap := congrArg φ hG_eq
    rw [map_mul, map_pow, affineBlowupToFractionRing_algebraMap,
      affineBlowupToFractionRing_algebraMap] at hmap
    exact hmap.symm
  have hinv_Aq : (algebraMap A K gA / algebraMap A K uA ^ d)⁻¹ ∈ Aq :=
    ⟨1, φ.rangeRestrict h_u, hφh_not_q, by
      change (algebraMap A K gA / algebraMap A K uA ^ d)⁻¹ = 1 * (φ h_u)⁻¹
      rw [hφh_eq, one_mul]⟩
  have hR'_sub_Aq : (R' : Set K) ⊆ (Aq : Set K) := by
    intro z hz
    have hz' : z ∈ Algebra.adjoin A { z : K | ∃ a ∈ maximalIdeal A ^ d,
        z = algebraMap A K a / algebraMap A K gA } := hR'_eq ▸ hz
    refine Algebra.adjoin_induction (p := fun y _ ↦ y ∈ Aq) ?_ hA_le_Aq
      (fun _ _ _ _ h1 h2 ↦ add_mem h1 h2) (fun _ _ _ _ h1 h2 ↦ mul_mem h1 h2) hz'
    rintro _ ⟨a, ha_pow, rfl⟩
    have ha_div := div_pow_mem_of_mem_span_pair_pow Aq.toSubring hA_le_Aq huK0 hr_Aq
      (hmaxA_uv ▸ ha_pow)
    have heq : algebraMap A K a / algebraMap A K gA =
        (algebraMap A K a / algebraMap A K uA ^ d) *
          (algebraMap A K gA / algebraMap A K uA ^ d)⁻¹ := by field_simp [huK0, hgK0]
    exact heq ▸ mul_mem ha_div hinv_Aq
  let inc : R' →+* Aq :=
    { toFun := fun r ↦ ⟨r.1, hR'_sub_Aq r.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl }
  have _ : IsLocalRing Aq := IsLocalization.AtPrime.isLocalRing Aq q
  let 𝔫 : PrimeSpectrum R' := ⟨(maximalIdeal Aq).comap inc, Ideal.comap_isPrime _ _⟩
  have h𝔫_max : 𝔫.asIdeal.IsMaximal := by
    have _ : Algebra.IsIntegral A R' := ⟨fun r ↦
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom A R' K) Subtype.val_injective).mp
        (hR'_le_ic r.2)⟩
    have hcomap_A : 𝔫.asIdeal.comap (algebraMap A R') = maximalIdeal A := by
      have hne_bot : 𝔫.asIdeal.comap (algebraMap A R') ≠ ⊥ := fun h0 ↦ by
        have hu_in : uA ∈ 𝔫.asIdeal.comap (algebraMap A R') := by
          change (⟨algebraMap A K uA, hA_le_Aq uA⟩ : Aq) ∈ maximalIdeal Aq
          have hu_q : φ.rangeRestrict (algebraMap R B u₀) ∈ q := Ideal.mem_map_of_mem _ huQ
          have hmem := (IsLocalization.AtPrime.to_map_mem_maximal_iff Aq q _).mpr hu_q
          convert hmem using 1
          exact Subtype.ext (affineBlowupToFractionRing_algebraMap p hu₀p u₀).symm
        rw [h0, Ideal.mem_bot] at hu_in; exact huA0 hu_in
      by_contra hne
      have hlt1 : (⊥ : Ideal A) < 𝔫.asIdeal.comap (algebraMap A R') :=
        bot_lt_iff_ne_bot.mpr hne_bot
      have hlt2 : 𝔫.asIdeal.comap (algebraMap A R') < maximalIdeal A :=
        lt_of_le_of_ne (IsLocalRing.le_maximalIdeal (Ideal.comap_isPrime _ _).ne_top) hne
      let ser : LTSeries (PrimeSpectrum A) :=
        { length := 2
          toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨_, Ideal.comap_isPrime _ _⟩,
            ⟨maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩]
          step := fun i ↦ by fin_cases i <;> assumption }
      have h2 : (2 : WithBot ℕ∞) ≤ ringKrullDim A := by
        rw [ringKrullDim, Order.krullDim_eq_iSup_length]
        exact WithBot.coe_le_coe.mpr
          (le_iSup (fun s : LTSeries (PrimeSpectrum A) ↦ (s.length : ℕ∞)) ser)
      rw [hp_dim] at h2; exact absurd h2 (by decide)
    exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap A R')
      (Algebra.IsIntegral.isIntegral (R := A)) 𝔫.asIdeal
      (hcomap_A ▸ IsLocalRing.maximalIdeal.isMaximal A)
  let R'n : Subalgebra R' K :=
    Localization.subalgebra.ofField K 𝔫.asIdeal.primeCompl
      (primeCompl_le_nonZeroDivisors 𝔫.asIdeal)
  have hR'n_eq_Aq : (R'n : Set K) = (Aq : Set K) := by
    apply Set.Subset.antisymm
    · intro z hz
      obtain ⟨r, s, hs, hsr⟩ := hz
      have hs_unit : IsUnit (inc s) := IsLocalRing.notMem_maximalIdeal.mp hs
      have hs0 : (inc s : K) ≠ 0 := fun h0 ↦ hs (by
        have : inc s = 0 := Subtype.ext h0
        change inc s ∈ maximalIdeal Aq; rw [this]; exact zero_mem _)
      have hinv_eq : ((hs_unit.unit⁻¹ : Aqˣ) : K) = (s : K)⁻¹ := by
        have hmul : (s : K) * ((hs_unit.unit⁻¹ : Aqˣ) : K) = 1 :=
          congrArg Subtype.val (Units.mul_inv hs_unit.unit)
        exact mul_left_cancel₀ hs0 (hmul.trans (mul_inv_cancel₀ hs0).symm)
      have hz_eq : z = (inc r : K) * ((hs_unit.unit⁻¹ : Aqˣ) : K) := by
        rw [hinv_eq]; exact hsr
      exact hz_eq ▸ mul_mem (inc r).2 (hs_unit.unit⁻¹ : Aqˣ).1.2
    · have huA_pow : uA ^ d ∈ maximalIdeal A ^ d :=
        Ideal.pow_mem_pow (hmaxA_uv ▸ Ideal.subset_span (by simp)) d
      have huv_pow : uA ^ (d - 1) * vA ∈ maximalIdeal A ^ d := by
        have huv_pow' : uA ^ (d - 1) * vA ∈ maximalIdeal A ^ (d - 1 + 1) := by
          rw [pow_add, pow_one]
          exact Ideal.mul_mem_mul
            (Ideal.pow_mem_pow (hmaxA_uv ▸ Ideal.subset_span (by simp)) (d - 1))
            (hmaxA_uv ▸ Ideal.subset_span (by simp))
        rwa [Nat.sub_add_cancel hd_pos] at huv_pow'
      let w₀ : R' := ⟨algebraMap A K (uA ^ d) / algebraMap A K gA,
        hR'_eq.symm ▸ Algebra.subset_adjoin ⟨uA ^ d, huA_pow, rfl⟩⟩
      let w₁ : R' := ⟨algebraMap A K (uA ^ (d - 1) * vA) / algebraMap A K gA,
        hR'_eq.symm ▸ Algebra.subset_adjoin ⟨uA ^ (d - 1) * vA, huv_pow, rfl⟩⟩
      have hw₀_not_n : w₀ ∈ 𝔫.asIdeal.primeCompl := by
        intro hw₀_mem
        have hprod : inc w₀ * algebraMap φ.range Aq (φ.rangeRestrict h_u) = 1 := by
          apply Subtype.ext
          change (algebraMap A K (uA ^ d) / algebraMap A K gA) * φ h_u = 1
          rw [hφh_eq, map_pow]; field_simp [huK0, hgK0]
        exact (IsLocalRing.maximalIdeal.isMaximal Aq).ne_top
          (Ideal.eq_top_of_isUnit_mem _ (hprod ▸ Ideal.mul_mem_right _ _ hw₀_mem) isUnit_one)
      have hr_in_R'n : algebraMap A K vA / algebraMap A K uA ∈ R'n := by
        refine ⟨w₁, w₀, hw₀_not_n, ?_⟩
        change algebraMap A K vA / algebraMap A K uA =
          (algebraMap A K (uA ^ (d - 1) * vA) / algebraMap A K gA) *
            (algebraMap A K (uA ^ d) / algebraMap A K gA)⁻¹
        rw [show uA ^ d = uA ^ (d - 1) * uA by rw [← pow_succ, Nat.sub_add_cancel hd_pos],
          map_mul, map_mul]
        field_simp [huK0, hgK0]
      have hφ_in_R'n : ∀ b : B, φ b ∈ R'n := by
        have hgen : B = Algebra.adjoin R {divBy v₀ u₀} := affineBlowup_eq_adjoin_singleton huv
        intro b
        have hb : b.1 ∈ Algebra.adjoin R ({divBy v₀ u₀} : Set (Localization.Away u₀)) := hgen ▸ b.2
        let lift : Localization.Away u₀ →+* K :=
          IsLocalization.Away.lift u₀ (g := (algebraMap A K).comp (Ideal.Quotient.mk p))
            (isUnit_iff_ne_zero.mpr huK0)
        change lift b.1 ∈ R'n
        refine Algebra.adjoin_induction (p := fun y _ ↦ lift y ∈ R'n)
          (by rintro _ rfl; rw [show lift (divBy v₀ u₀) = _ from
            affineBlowupToFractionRing_divBy p hu₀p hv₀m]; exact hr_in_R'n)
          (fun r ↦ by rw [show lift _ = _ from IsLocalization.Away.lift_eq (x := u₀)
            (S := Localization.Away u₀) _ _]; exact R'n.algebraMap_mem (algebraMap A R' _))
          (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact add_mem h1 h2)
          (fun _ _ _ _ h1 h2 ↦ by rw [map_mul]; exact mul_mem h1 h2) hb
      intro z hz
      obtain ⟨a, s, hs, hsa⟩ := hz
      obtain ⟨b, hb⟩ := s.2
      obtain ⟨c, hc⟩ := a.2
      have hs_R'n : (s : K) ∈ R'n := hb ▸ hφ_in_R'n b
      have ha_R'n : (a : K) ∈ R'n := hc ▸ hφ_in_R'n c
      obtain ⟨r₁, t₁, ht₁, hr₁⟩ := hs_R'n
      have ht₁0 : (t₁ : K) ≠ 0 := fun h0 ↦ ht₁ (by
        have : t₁ = 0 := Subtype.ext h0; rw [this]; exact 𝔫.asIdeal.zero_mem)
      have hr₁_not_n : r₁ ∈ 𝔫.asIdeal.primeCompl := fun hr₁_mem ↦ by
        have hmul : inc t₁ * algebraMap φ.range Aq s = inc r₁ := Subtype.ext (by
          change (t₁ : K) * (s : K) = (r₁ : K)
          rw [hr₁]; change (t₁ : K) * ((r₁ : K) * (t₁ : K)⁻¹) = (r₁ : K)
          rw [mul_comm (r₁ : K), ← mul_assoc, mul_inv_cancel₀ ht₁0, one_mul])
        exact (IsLocalRing.maximalIdeal.isMaximal Aq).ne_top
          (Ideal.eq_top_of_isUnit_mem _ hr₁_mem
            (hmul ▸ (IsLocalRing.notMem_maximalIdeal.mp ht₁).mul
              (IsLocalization.map_units Aq ⟨s, hs⟩)))
      have hsinv_R'n : (s : K)⁻¹ ∈ R'n := ⟨t₁, r₁, hr₁_not_n, by
        change (s : K)⁻¹ = (t₁ : K) * (r₁ : K)⁻¹; rw [hr₁]
        change ((r₁ : K) * (t₁ : K)⁻¹)⁻¹ = (t₁ : K) * (r₁ : K)⁻¹
        rw [mul_inv, inv_inv, mul_comm]⟩
      exact hsa ▸ mul_mem ha_R'n hsinv_R'n
  have _ : IsFractionRing R' K := IsFractionRing.of_field R' K fun z ↦ by
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective A z
    exact ⟨algebraMap A R' a, algebraMap A R' b, rfl⟩
  exact ⟨𝔫, h𝔫_max, hR'n_eq_Aq,
    deltaAtQuotient_eq_of_ofField_eq φ Q.asIdeal hpQ 𝔫.asIdeal hR'n_eq_Aq⟩

/-- Step 7 helper: given `S₁`, `S₂`, `G ∈ 𝔪^d \ p`, and `R' = A[𝔪^d / g]` as a free subalgebra
parameter, assemble the disjoint embeddings into `PrimeSpectrum R'` and conclude the strict
`δ`-drop. -/
private theorem sum_delta_affineBlowup_of_good_homog {R : Type u} [CommRing R]
    [IsRegularLocalRing R] {x t : R} (hxt : Ideal.span {x, t} = maximalIdeal R)
    (p : Ideal R) [p.IsPrime] (hp_dim : ringKrullDim (R ⧸ p) = 1)
    [TauCeti.Ring.IsN1 (R ⧸ p)] (hp_sing : ¬ IsRegularLocalRing (R ⧸ p))
    (hx_not_p : x ∉ p) (ht_not_p : t ∉ p)
    {d : ℕ} (hd_pos : 1 ≤ d) {G : R} (hG_pow : G ∈ maximalIdeal R ^ d) (hG_not_p : G ∉ p)
    {h₁ : (maximalIdeal R).affineBlowup x (Localization.Away x)}
    {h₂ : (maximalIdeal R).affineBlowup t (Localization.Away t)}
    (hG_B₁ : algebraMap R _ G = algebraMap R _ x ^ d * h₁)
    (hG_B₂ : algebraMap R _ G = algebraMap R _ t ^ d * h₂)
    (hh₁_avoid : ∀ Q : PrimeSpectrum ((maximalIdeal R).affineBlowup x (Localization.Away x)),
      affineBlowupStrictTransformPrime p hx_not_p ≤ Q.asIdeal →
      algebraMap R _ x ∈ Q.asIdeal → h₁ ∉ Q.asIdeal)
    (hh₂_avoid : ∀ Q : PrimeSpectrum ((maximalIdeal R).affineBlowup t (Localization.Away t)),
      affineBlowupStrictTransformPrime p ht_not_p ≤ Q.asIdeal →
      algebraMap R _ t ∈ Q.asIdeal →
      (⟨divBy x t, Ideal.divBy_mem_affineBlowup (hxt ▸ Ideal.subset_span (by simp))⟩ :
        (maximalIdeal R).affineBlowup t (Localization.Away t)) ∈ Q.asIdeal → h₂ ∉ Q.asIdeal)
    (R' : Subalgebra (R ⧸ p) (FractionRing (R ⧸ p)))
    (hR'_eq :
      have _ : IsLocalRing (R ⧸ p) := IsLocalRing.of_surjective' (Ideal.Quotient.mk p)
        Ideal.Quotient.mk_surjective
      R' = Algebra.adjoin (R ⧸ p) { z : FractionRing (R ⧸ p) | ∃ a ∈ maximalIdeal (R ⧸ p) ^ d,
        z = algebraMap (R ⧸ p) (FractionRing (R ⧸ p)) a /
          algebraMap (R ⧸ p) (FractionRing (R ⧸ p)) (Ideal.Quotient.mk p G) })
    (S₁ : Finset { Q : PrimeSpectrum ((maximalIdeal R).affineBlowup x (Localization.Away x)) //
      affineBlowupStrictTransformPrime p hx_not_p ≤ Q.asIdeal })
    (S₂ : Finset { Q : PrimeSpectrum ((maximalIdeal R).affineBlowup t (Localization.Away t)) //
      affineBlowupStrictTransformPrime p ht_not_p ≤ Q.asIdeal })
    (hS₁_mem : ∀ Q, Q ∈ S₁ ↔ algebraMap R _ x ∈ Q.1.asIdeal)
    (hS₂_mem : ∀ Q, Q ∈ S₂ ↔ algebraMap R _ t ∈ Q.1.asIdeal ∧
      (⟨divBy x t, Ideal.divBy_mem_affineBlowup (hxt ▸ Ideal.subset_span (by simp))⟩ :
        (maximalIdeal R).affineBlowup t (Localization.Away t)) ∈ Q.1.asIdeal) :
    (∑ Q ∈ S₁, deltaAtQuotient (affineBlowupStrictTransformPrime p hx_not_p) Q.1.asIdeal) +
    (∑ Q ∈ S₂, deltaAtQuotient (affineBlowupStrictTransformPrime p ht_not_p) Q.1.asIdeal) <
      deltaInvariant (R ⧸ p) := by
  classical
  have hxm : x ∈ maximalIdeal R := hxt ▸ Ideal.subset_span (by simp)
  have htm : t ∈ maximalIdeal R := hxt ▸ Ideal.subset_span (by simp)
  have htx : Ideal.span {t, x} = maximalIdeal R := by rw [Set.pair_comm]; exact hxt
  let A := R ⧸ p
  let K := FractionRing A
  have _ : IsLocalRing A := IsLocalRing.of_surjective' (Ideal.Quotient.mk p)
    Ideal.Quotient.mk_surjective
  let B₁ := (maximalIdeal R).affineBlowup x (Localization.Away x)
  let B₂ := (maximalIdeal R).affineBlowup t (Localization.Away t)
  let φ₁ : B₁ →+* K := affineBlowupToFractionRing p hx_not_p
  let φ₂ : B₂ →+* K := affineBlowupToFractionRing p ht_not_p
  let xA : A := Ideal.Quotient.mk p x
  let tA : A := Ideal.Quotient.mk p t
  let gA : A := Ideal.Quotient.mk p G
  have hxK0 : algebraMap A K xA ≠ 0 := fun h0 ↦
    hx_not_p (Ideal.Quotient.eq_zero_iff_mem.mp
      (IsFractionRing.injective A K (h0.trans (map_zero _).symm)))
  have htK0 : algebraMap A K tA ≠ 0 := fun h0 ↦
    ht_not_p (Ideal.Quotient.eq_zero_iff_mem.mp
      (IsFractionRing.injective A K (h0.trans (map_zero _).symm)))
  have hgA0 : gA ≠ 0 := fun h0 ↦ hG_not_p (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hgA_pow : gA ∈ maximalIdeal A ^ d := by
    have hm := IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk p)
      Ideal.Quotient.mk_surjective
    rw [← hm, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hG_pow
  have hR'_le_ic : R' ≤ integralClosure A K := hR'_eq.symm ▸
    blowupSubalgebra_le_integralClosure hxt p hp_dim hx_not_p ht_not_p hG_not_p hG_B₁ hG_B₂
      hh₁_avoid hh₂_avoid
  let Q_A := integralClosure A K ⧸ LinearMap.range (Algebra.linearMap A (integralClosure A K))
  have hlen_QA_ne : Module.length A Q_A ≠ ⊤ := length_integralClosure_quot_ne_top hp_dim.le K
  have hlen_strict := blowupSubalgebra_strict_length_drop hp_dim hp_sing hd_pos hgA_pow hgA0
    R' hR'_eq hR'_le_ic
  have hfrac_range : ∀ (u₀ : R) (hu₀p : u₀ ∉ p),
      IsFractionRing (affineBlowupToFractionRing p hu₀p).range K := fun u₀ hu₀p ↦
    have _ : FaithfulSMul (affineBlowupToFractionRing p hu₀p).range K :=
      (faithfulSMul_iff_algebraMap_injective _ K).mpr Subtype.val_injective
    IsFractionRing.of_field _ K fun z ↦ by
      obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective A z
      obtain ⟨ra, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨rb, rfl⟩ := Ideal.Quotient.mk_surjective b
      refine ⟨⟨algebraMap A K (Ideal.Quotient.mk p ra),
        ⟨algebraMap R _ ra, affineBlowupToFractionRing_algebraMap p hu₀p ra⟩⟩,
        ⟨algebraMap A K (Ideal.Quotient.mk p rb),
        ⟨algebraMap R _ rb, affineBlowupToFractionRing_algebraMap p hu₀p rb⟩⟩, rfl⟩
  have _ : FaithfulSMul R' K :=
    (faithfulSMul_iff_algebraMap_injective R' K).mpr Subtype.val_injective
  have _ : FaithfulSMul φ₁.range K :=
    (faithfulSMul_iff_algebraMap_injective φ₁.range K).mpr Subtype.val_injective
  have _ : FaithfulSMul φ₂.range K :=
    (faithfulSMul_iff_algebraMap_injective φ₂.range K).mpr Subtype.val_injective
  have _ : IsFractionRing φ₁.range K := hfrac_range x hx_not_p
  have _ : IsFractionRing φ₂.range K := hfrac_range t ht_not_p
  choose f₁ hf₁_max hf₁_eq hf₁_d using fun Q : { Q // Q ∈ S₁ } ↦
    chart_loc_delta_eq_localizedModule_length p hp_dim hd_pos hG_not_p R' hR'_eq hR'_le_ic
      x t hxt hx_not_p htm h₁ hG_B₁ Q.1.1 Q.1.2 ((hS₁_mem Q.1).mp Q.2)
      (hh₁_avoid Q.1.1 Q.1.2 ((hS₁_mem Q.1).mp Q.2))
  choose f₂ hf₂_max hf₂_eq hf₂_d using fun Q : { Q // Q ∈ S₂ } ↦
    chart_loc_delta_eq_localizedModule_length p hp_dim hd_pos hG_not_p R' hR'_eq hR'_le_ic
      t x htx ht_not_p hxm h₂ hG_B₂ Q.1.1 Q.1.2 ((hS₂_mem Q.1).mp Q.2).1
      (hh₂_avoid Q.1.1 Q.1.2 ((hS₂_mem Q.1).mp Q.2).1 ((hS₂_mem Q.1).mp Q.2).2)
  have hQ_eq_of_loc : ∀ (u₀ : R) (hu₀p : u₀ ∉ p)
      (Q Q' : { Q : PrimeSpectrum ((maximalIdeal R).affineBlowup u₀ (Localization.Away u₀)) //
        affineBlowupStrictTransformPrime p hu₀p ≤ Q.asIdeal }),
      let φ := affineBlowupToFractionRing p hu₀p
      have _ : FaithfulSMul φ.range K :=
        (faithfulSMul_iff_algebraMap_injective φ.range K).mpr Subtype.val_injective
      have _ : IsFractionRing φ.range K := hfrac_range u₀ hu₀p
      have _ : (Q.1.asIdeal.map φ.rangeRestrict).IsPrime :=
        Ideal.map_isPrime_of_surjective φ.rangeRestrict_surjective
          (fun _ hb ↦ Q.2 (RingHom.mem_ker.mpr (congrArg Subtype.val hb)))
      have _ : (Q'.1.asIdeal.map φ.rangeRestrict).IsPrime :=
        Ideal.map_isPrime_of_surjective φ.rangeRestrict_surjective
          (fun _ hb ↦ Q'.2 (RingHom.mem_ker.mpr (congrArg Subtype.val hb)))
      (Localization.subalgebra.ofField K (Q.1.asIdeal.map φ.rangeRestrict).primeCompl
        (primeCompl_le_nonZeroDivisors _) : Set K) =
      (Localization.subalgebra.ofField K (Q'.1.asIdeal.map φ.rangeRestrict).primeCompl
        (primeCompl_le_nonZeroDivisors _) : Set K) → Q = Q' := by
    intro u₀ hu₀p Q Q' φ _ hfr hqP hq'P hset
    have hq_eq : Q.1.asIdeal.map φ.rangeRestrict = Q'.1.asIdeal.map φ.rangeRestrict :=
      prime_eq_of_ofField_eq _ _ hset
    have hQ_comap : ∀ X : { Q : PrimeSpectrum ((maximalIdeal R).affineBlowup u₀
        (Localization.Away u₀)) // affineBlowupStrictTransformPrime p hu₀p ≤ Q.asIdeal },
        (X.1.asIdeal.map φ.rangeRestrict).comap φ.rangeRestrict = X.1.asIdeal := fun X ↦ by
      rw [Ideal.comap_map_of_surjective _ φ.rangeRestrict_surjective, ← RingHom.ker_eq_comap_bot]
      exact sup_eq_left.mpr fun _ hb ↦ X.2 (RingHom.mem_ker.mpr (congrArg Subtype.val hb))
    exact Subtype.ext (PrimeSpectrum.ext (by rw [← hQ_comap Q, ← hQ_comap Q', hq_eq]))
  have hf₁_inj : Function.Injective f₁ := fun Q₁ Q₂ heq ↦
    Subtype.ext (hQ_eq_of_loc x hx_not_p Q₁.1 Q₂.1
      ((hf₁_eq Q₁).symm.trans (by rw [heq]; exact hf₁_eq Q₂)))
  have hf₂_inj : Function.Injective f₂ := fun Q₁ Q₂ heq ↦
    Subtype.ext (hQ_eq_of_loc t ht_not_p Q₁.1 Q₂.1
      ((hf₂_eq Q₁).symm.trans (by rw [heq]; exact hf₂_eq Q₂)))
  have hdisj : Disjoint (Finset.univ.image f₁) (Finset.univ.image f₂) := by
    rw [Finset.disjoint_left]
    intro 𝔫 h₁m h₂m
    obtain ⟨Q₁, _, rfl⟩ := Finset.mem_image.mp h₁m
    obtain ⟨Q₂, _, heq⟩ := Finset.mem_image.mp h₂m
    have _ : (Q₁.1.1.asIdeal.map φ₁.rangeRestrict).IsPrime :=
      Ideal.map_isPrime_of_surjective φ₁.rangeRestrict_surjective
        (fun _ hb ↦ Q₁.1.2 (RingHom.mem_ker.mpr (congrArg Subtype.val hb)))
    have _ : (Q₂.1.1.asIdeal.map φ₂.rangeRestrict).IsPrime :=
      Ideal.map_isPrime_of_surjective φ₂.rangeRestrict_surjective
        (fun _ hb ↦ Q₂.1.2 (RingHom.mem_ker.mpr (congrArg Subtype.val hb)))
    have hset2 := hf₂_eq Q₂
    rw [heq] at hset2
    have hset := (hf₁_eq Q₁).symm.trans hset2
    have hr₁_mem : algebraMap A K tA / algebraMap A K xA ∈
        Localization.subalgebra.ofField K (Q₁.1.1.asIdeal.map φ₁.rangeRestrict).primeCompl
          (primeCompl_le_nonZeroDivisors _) :=
      Subalgebra.algebraMap_mem _
        (⟨algebraMap A K tA / algebraMap A K xA,
          ⟨⟨divBy t x, Ideal.divBy_mem_affineBlowup htm⟩,
            affineBlowupToFractionRing_divBy p hx_not_p htm⟩⟩ : φ₁.range)
    obtain ⟨r, s, hs, hsr⟩ := (Set.ext_iff.mp hset _).mp hr₁_mem
    have hs0 : (s : K) ≠ 0 := fun h0 ↦ hs (by
      have : s = 0 := Subtype.ext h0; rw [this]
      exact (Q₂.1.1.asIdeal.map φ₂.rangeRestrict).zero_mem)
    let u₂ : B₂ := ⟨divBy x t, Ideal.divBy_mem_affineBlowup hxm⟩
    have hu₂_q : φ₂.rangeRestrict u₂ ∈ Q₂.1.1.asIdeal.map φ₂.rangeRestrict :=
      Ideal.mem_map_of_mem _ ((hS₂_mem Q₂.1).mp Q₂.2).2
    have hs_eq : s = r * φ₂.rangeRestrict u₂ := Subtype.ext (by
      change (s : K) = (r : K) * φ₂ u₂
      rw [affineBlowupToFractionRing_divBy p ht_not_p hxm]
      have hsr' : algebraMap A K tA / algebraMap A K xA = (r : K) * (s : K)⁻¹ := hsr
      have h1 := congrArg (fun z : K ↦ z * (s : K) * (algebraMap A K xA / algebraMap A K tA)) hsr'
      rw [mul_assoc (r : K), inv_mul_cancel₀ hs0, mul_one] at h1
      have hcancel : (algebraMap A K tA / algebraMap A K xA) * (s : K) *
          (algebraMap A K xA / algebraMap A K tA) = (s : K) := by field_simp [hxK0, htK0]
      rwa [hcancel] at h1)
    exact hs (hs_eq ▸ (Q₂.1.1.asIdeal.map φ₂.rangeRestrict).mul_mem_left r hu₂_q)
  let S_all : Finset (PrimeSpectrum R') := Finset.univ.image f₁ ∪ Finset.univ.image f₂
  have hS_all_max : ∀ 𝔫 ∈ S_all, 𝔫.asIdeal.IsMaximal := fun 𝔫 h𝔫 ↦ by
    rcases Finset.mem_union.mp h𝔫 with h1 | h2
    · obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp h1; exact hf₁_max Q
    · obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp h2; exact hf₂_max Q
  have _ : IsFractionRing R' K := IsFractionRing.of_field R' K fun z ↦ by
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective A z
    exact ⟨algebraMap A R' a, algebraMap A R' b, rfl⟩
  have hlt_Nat : ∑ 𝔫 ∈ S_all, deltaInvariant (Localization.AtPrime 𝔫.asIdeal) <
      deltaInvariant A :=
    sum_deltaInvariant_atPrime_lt (D := ↥R') (K := K)
      (by
        change _ < ((Module.length A Q_A).toNat : ℕ∞)
        rwa [ENat.natCast_toNat hlen_QA_ne])
      S_all hS_all_max
  have hsum_eq :
      (∑ Q ∈ S₁, deltaAtQuotient (affineBlowupStrictTransformPrime p hx_not_p) Q.1.asIdeal) +
      (∑ Q ∈ S₂, deltaAtQuotient (affineBlowupStrictTransformPrime p ht_not_p) Q.1.asIdeal) =
      ∑ 𝔫 ∈ S_all, deltaInvariant (Localization.AtPrime 𝔫.asIdeal) := by
    rw [Finset.sum_union hdisj, Finset.sum_image (fun Q₁ _ Q₂ _ h ↦ hf₁_inj h),
      Finset.sum_image (fun Q₁ _ Q₂ _ h ↦ hf₂_inj h)]
    congr 1
    · rw [← Finset.sum_coe_sort S₁]; exact Finset.sum_congr rfl fun Q _ ↦ hf₁_d Q
    · rw [← Finset.sum_coe_sort S₂]; exact Finset.sum_congr rfl fun Q _ ↦ hf₂_d Q
  exact hsum_eq ▸ hlt_Nat

/-- Core `δ`-drop theorem on the two affine blowup charts `B₁ = affineBlowup 𝔪 x` and
`B₂ = affineBlowup 𝔪 t` of a 2-dimensional regular local ring `(R, 𝔪)` along a singular height-1
N-1 prime `p`. -/
theorem sum_delta_affineBlowup_lt {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (hdim : ringKrullDim R = 2) {x t : R} (hxt : Ideal.span {x, t} = maximalIdeal R)
    (p : Ideal R) [p.IsPrime] (hp_dim : ringKrullDim (R ⧸ p) = 1)
    [TauCeti.Ring.IsN1 (R ⧸ p)] (hp_sing : ¬ IsRegularLocalRing (R ⧸ p)) :
    let hxm : x ∈ maximalIdeal R := hxt ▸ Ideal.subset_span (by simp)
    let htm : t ∈ maximalIdeal R := hxt ▸ Ideal.subset_span (by simp)
    let htx : Ideal.span {t, x} = maximalIdeal R := by rw [Set.pair_comm]; exact hxt
    let hprin : ¬ (maximalIdeal R).IsPrincipal :=
      IsLocalRing.not_isPrincipal_maximalIdeal_of_one_lt_ringKrullDim (hdim ▸ by decide)
    let hx_not_p : x ∉ p := notMem_singular_prime_of_notMem_sq hdim hxm
      (TauCeti.IsLocalRing.notMem_sq_of_span_pair_eq_maximalIdeal hprin hxt) p hp_dim hp_sing
    let ht_not_p : t ∉ p := notMem_singular_prime_of_notMem_sq hdim htm
      (TauCeti.IsLocalRing.notMem_sq_of_span_pair_eq_maximalIdeal hprin htx) p hp_dim hp_sing
    let B₁ := (maximalIdeal R).affineBlowup x (Localization.Away x)
    let B₂ := (maximalIdeal R).affineBlowup t (Localization.Away t)
    let p₁ := affineBlowupStrictTransformPrime p hx_not_p
    let p₂ := affineBlowupStrictTransformPrime p ht_not_p
    ∃ (S₁ : Finset { Q : PrimeSpectrum B₁ // p₁ ≤ Q.asIdeal })
      (S₂ : Finset { Q : PrimeSpectrum B₂ // p₂ ≤ Q.asIdeal }),
      (∀ Q, Q ∈ S₁ ↔ algebraMap R B₁ x ∈ Q.1.asIdeal) ∧
      (∀ Q, Q ∈ S₂ ↔ algebraMap R B₂ t ∈ Q.1.asIdeal ∧
        (⟨divBy x t, Ideal.divBy_mem_affineBlowup hxm⟩ : B₂) ∈ Q.1.asIdeal) ∧
      (∑ Q ∈ S₁, deltaAtQuotient p₁ Q.1.asIdeal) +
      (∑ Q ∈ S₂, deltaAtQuotient p₂ Q.1.asIdeal) <
        deltaInvariant (R ⧸ p) := by
  classical
  intro hxm htm htx hprin hx_not_p ht_not_p B₁ B₂ p₁ p₂
  let A := R ⧸ p
  let K := FractionRing A
  have hp0 : p ≠ ⊥ := fun h0 ↦ by
    have he : ringKrullDim A = ringKrullDim R :=
      ringKrullDim_eq_of_ringEquiv ((Ideal.quotEquivOfEq h0).trans (RingEquiv.quotientBot R))
    rw [he, hdim] at hp_dim
    exact absurd hp_dim (by decide)
  have _ : IsLocalRing A :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
  -- Step 1: Finiteness of `S₁` and `S₂`.
  let e₁ := affineBlowupQuotSpanEquivPolynomial hdim hxt
  let π₁ : B₁ →+* Polynomial (ResidueField R) :=
    e₁.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {algebraMap R B₁ x}))
  have hπ₁_surj : Function.Surjective π₁ := e₁.surjective.comp Ideal.Quotient.mk_surjective
  have hπ₁_ker : RingHom.ker π₁ = Ideal.span {algebraMap R B₁ x} := by
    ext b
    simp only [π₁, RingHom.mem_ker, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, map_eq_zero_iff e₁ e₁.injective, Ideal.Quotient.eq_zero_iff_mem]
  let J₁ : Ideal (Polynomial (ResidueField R)) := p₁.map π₁
  have hJ₁_ne_bot : J₁ ≠ ⊥ := by
    intro hbot
    apply not_strictTransformPrime_le_span_param hdim hxt p hp0 hx_not_p
    intro b hb
    have h0 : π₁ b = 0 := by
      have hm : π₁ b ∈ J₁ := Ideal.mem_map_of_mem π₁ hb
      rwa [hbot, Ideal.mem_bot] at hm
    rwa [← hπ₁_ker]
  have hfin₁ : Set.Finite { Q : { Q : PrimeSpectrum B₁ // p₁ ≤ Q.asIdeal } |
      algebraMap R B₁ x ∈ Q.1.asIdeal } := by
    have hdimJ : Ring.KrullDimLE 0 (Polynomial (ResidueField R) ⧸ J₁) := by
      rw [Ring.krullDimLE_zero_iff]
      intro P hP
      let q : Ideal (Polynomial (ResidueField R)) := P.comap (Ideal.Quotient.mk J₁)
      have hq_prime : q.IsPrime := P.comap_isPrime _
      have hJ₁_le : J₁ ≤ q := fun a ha ↦ by
        change Ideal.Quotient.mk J₁ a ∈ P
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
        exact P.zero_mem
      have hq_ne_bot : q ≠ ⊥ := fun h0 ↦ hJ₁_ne_bot (le_bot_iff.mp (h0 ▸ hJ₁_le))
      have hq_max : q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hq_ne_bot hq_prime
      have hP_eq : P = q.map (Ideal.Quotient.mk J₁) :=
        (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective P).symm
      rw [hP_eq]
      let e := DoubleQuot.quotQuotEquivQuotOfLE hJ₁_le
      have hf : IsField (Polynomial (ResidueField R) ⧸ q) :=
        (Ideal.Quotient.maximal_ideal_iff_isField_quotient q).mp hq_max
      obtain ⟨a₀, b₀, hab₀⟩ := hf.exists_pair_ne
      exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr
        ⟨⟨e.symm a₀, e.symm b₀, fun h ↦ hab₀ (e.symm.injective h)⟩, mul_comm, fun {z} hz ↦ by
          obtain ⟨w, hw⟩ := hf.mul_inv_cancel (show e z ≠ 0 from fun h0 ↦
            hz (by rw [← e.symm_apply_apply z, h0, map_zero]))
          exact ⟨e.symm w, by rw [← e.symm_apply_apply z, ← map_mul, hw, map_one]⟩⟩
    have : IsArtinianRing (Polynomial (ResidueField R) ⧸ J₁) :=
      isArtinianRing_iff_krullDimLE_zero.mpr hdimJ
    have hfinP : Finite (PrimeSpectrum (Polynomial (ResidueField R) ⧸ J₁)) :=
      (PrimeSpectrum.discreteTopology_iff_finite_and_krullDimLE_zero.mp inferInstance).1
    let ψ : B₁ →+* (Polynomial (ResidueField R) ⧸ J₁) := (Ideal.Quotient.mk J₁).comp π₁
    have hψ_surj : Function.Surjective ψ := Ideal.Quotient.mk_surjective.comp hπ₁_surj
    have hker_le : ∀ Q : { Q : { Q : PrimeSpectrum B₁ // p₁ ≤ Q.asIdeal } |
        algebraMap R B₁ x ∈ Q.1.asIdeal },
        RingHom.ker ψ ≤ Q.1.1.asIdeal := fun Q b hb ↦ by
      rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem] at hb
      obtain ⟨a, ha, hab⟩ := (Ideal.mem_map_iff_of_surjective π₁ hπ₁_surj).mp hb
      have hsub : b - a ∈ RingHom.ker π₁ := by rw [RingHom.mem_ker, map_sub, hab, sub_self]
      rw [hπ₁_ker] at hsub
      have : b = (b - a) + a := by ring
      rw [this]
      exact Q.1.1.asIdeal.add_mem ((Ideal.span_singleton_le_iff_mem _).mpr Q.2 hsub) (Q.1.2 ha)
    let g : { Q : { Q : PrimeSpectrum B₁ // p₁ ≤ Q.asIdeal } |
        algebraMap R B₁ x ∈ Q.1.asIdeal } → PrimeSpectrum (Polynomial (ResidueField R) ⧸ J₁) :=
      fun Q ↦
        have _ : Q.1.1.asIdeal.IsPrime := Q.1.1.isPrime
        ⟨Q.1.1.asIdeal.map ψ, Ideal.map_isPrime_of_surjective hψ_surj (hker_le Q)⟩
    have hg_inj : Function.Injective g := fun Q₁ Q₂ h ↦ by
      have hmap : Q₁.1.1.asIdeal.map ψ = Q₂.1.1.asIdeal.map ψ := congrArg PrimeSpectrum.asIdeal h
      have h1 : (Q₁.1.1.asIdeal.map ψ).comap ψ = Q₁.1.1.asIdeal := by
        rw [Ideal.comap_map_of_surjective ψ hψ_surj, ← RingHom.ker_eq_comap_bot]
        exact sup_eq_left.mpr (hker_le Q₁)
      have h2 : (Q₂.1.1.asIdeal.map ψ).comap ψ = Q₂.1.1.asIdeal := by
        rw [Ideal.comap_map_of_surjective ψ hψ_surj, ← RingHom.ker_eq_comap_bot]
        exact sup_eq_left.mpr (hker_le Q₂)
      exact Subtype.ext (Subtype.ext (PrimeSpectrum.ext (by rw [← h1, ← h2, hmap])))
    exact Set.finite_coe_iff.mp (Finite.of_injective g hg_inj)
  let e₂ := affineBlowupQuotSpanEquivPolynomial hdim htx
  let π₂ : B₂ →+* Polynomial (ResidueField R) :=
    e₂.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {algebraMap R B₂ t}))
  have hπ₂_surj : Function.Surjective π₂ := e₂.surjective.comp Ideal.Quotient.mk_surjective
  have hπ₂_ker : RingHom.ker π₂ = Ideal.span {algebraMap R B₂ t} := by
    ext b
    simp only [π₂, RingHom.mem_ker, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, map_eq_zero_iff e₂ e₂.injective, Ideal.Quotient.eq_zero_iff_mem]
  have hS₂_sub : Set.Subsingleton { Q : { Q : PrimeSpectrum B₂ // p₂ ≤ Q.asIdeal } |
      algebraMap R B₂ t ∈ Q.1.asIdeal ∧
      (⟨divBy x t, Ideal.divBy_mem_affineBlowup hxm⟩ : B₂) ∈ Q.1.asIdeal } := by
    intro Q₁ hQ₁ Q₂ hQ₂
    have hX_max : (Ideal.span {Polynomial.X} : Ideal (Polynomial (ResidueField R))).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
    have hEqX : ∀ (Q : { Q : PrimeSpectrum B₂ // p₂ ≤ Q.asIdeal }),
        algebraMap R B₂ t ∈ Q.1.asIdeal →
        (⟨divBy x t, Ideal.divBy_mem_affineBlowup hxm⟩ : B₂) ∈ Q.1.asIdeal →
        Q.1.asIdeal = (Ideal.span {Polynomial.X}).comap π₂ := fun Q htQ huQ ↦ by
      have hker : RingHom.ker π₂ ≤ Q.1.asIdeal := by
        rw [hπ₂_ker]; exact (Ideal.span_singleton_le_iff_mem _).mpr htQ
      have hprime : (Q.1.asIdeal.map π₂).IsPrime := Ideal.map_isPrime_of_surjective hπ₂_surj hker
      have hX_mem : Polynomial.X ∈ Q.1.asIdeal.map π₂ := by
        rw [← affineBlowupQuotSpanEquivPolynomial_mk_divBy hdim htx]
        exact Ideal.mem_map_of_mem π₂ huQ
      have hmap_eq : Q.1.asIdeal.map π₂ = Ideal.span {Polynomial.X} :=
        (hX_max.eq_of_le hprime.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hX_mem)).symm
      rw [← hmap_eq, Ideal.comap_map_of_surjective π₂ hπ₂_surj, ← RingHom.ker_eq_comap_bot]
      exact (sup_eq_left.mpr hker).symm
    exact Subtype.ext (PrimeSpectrum.ext ((hEqX Q₁ hQ₁.1 hQ₁.2).trans (hEqX Q₂ hQ₂.1 hQ₂.2).symm))
  let S₁ : Finset { Q : PrimeSpectrum B₁ // p₁ ≤ Q.asIdeal } := hfin₁.toFinset
  let S₂ : Finset { Q : PrimeSpectrum B₂ // p₂ ≤ Q.asIdeal } := hS₂_sub.finite.toFinset
  have hS₁_mem : ∀ Q, Q ∈ S₁ ↔ algebraMap R B₁ x ∈ Q.1.asIdeal := fun Q ↦ by simp [S₁]
  have hS₂_mem : ∀ Q, Q ∈ S₂ ↔ algebraMap R B₂ t ∈ Q.1.asIdeal ∧
      (⟨divBy x t, Ideal.divBy_mem_affineBlowup hxm⟩ : B₂) ∈ Q.1.asIdeal := fun Q ↦ by simp [S₂]
  refine ⟨S₁, S₂, hS₁_mem, hS₂_mem, ?_⟩
  obtain ⟨d, G, h₁, h₂, hd_pos, hG_pow, hG_not_p, hG_B₁, hG_B₂, hh₁_avoid, hh₂_avoid⟩ :=
    exists_good_homog_element hdim hxt p hp0 hx_not_p ht_not_p
  exact sum_delta_affineBlowup_of_good_homog hxt p hp_dim hp_sing hx_not_p ht_not_p hd_pos
    hG_pow hG_not_p hG_B₁ hG_B₂ hh₁_avoid hh₂_avoid
    (Algebra.adjoin (R ⧸ p) { z : FractionRing (R ⧸ p) | ∃ a ∈ maximalIdeal (R ⧸ p) ^ d,
      z = algebraMap (R ⧸ p) (FractionRing (R ⧸ p)) a /
        algebraMap (R ⧸ p) (FractionRing (R ⧸ p)) (Ideal.Quotient.mk p G) })
    rfl S₁ S₂ hS₁_mem hS₂_mem

/-- Abstract helper for `regularCurve_strictTransform_regular`: if `B ⧸ I ≃+* A` for a
1-dimensional regular local ring `A`, then for every prime `Q ≥ I` properly containing `I`, the
quotient `Localization.AtPrime Q ⧸ I.map _` is a regular local ring. -/
private theorem isRegularLocalRing_localization_quotient_of_ringEquiv
    {B A : Type u} [CommRing B] [CommRing A] [IsRegularLocalRing A]
    (hdimA : ringKrullDim A = 1) (I : Ideal B) (eQuot : A ≃+* (B ⧸ I))
    (Q : Ideal B) [Q.IsPrime] (hIQ : I ≤ Q) (htQ : ∃ t ∈ Q, t ∉ I) :
    IsRegularLocalRing
      (Localization.AtPrime Q ⧸ I.map (algebraMap B (Localization.AtPrime Q))) := by
  have _ : IsDomain (B ⧸ I) := eQuot.symm.injective.isDomain
  have _ : IsLocalRing (B ⧸ I) := IsLocalRing.of_surjective' eQuot.toRingHom eQuot.surjective
  let ψ : B →+* (B ⧸ I) := Ideal.Quotient.mk I
  let q : Ideal (B ⧸ I) := Q.map ψ
  have hq_prime : q.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by simpa [ψ, Ideal.mk_ker] using hIQ)
  have hq_ne_bot : q ≠ ⊥ := fun h0 ↦ by
    obtain ⟨t, htQ', htI⟩ := htQ
    have htm_q : ψ t ∈ q := Ideal.mem_map_of_mem ψ htQ'
    rw [h0, Ideal.mem_bot] at htm_q
    exact htI (Ideal.Quotient.eq_zero_iff_mem.mp htm_q)
  have hdim_BI : ringKrullDim (B ⧸ I) = 1 :=
    (ringKrullDim_eq_of_ringEquiv eQuot.symm).trans hdimA
  have hq_max : q = maximalIdeal (B ⧸ I) := by
    by_contra hne
    have hlt1 : (⊥ : Ideal (B ⧸ I)) < q := bot_lt_iff_ne_bot.mpr hq_ne_bot
    have hlt2 : q < maximalIdeal (B ⧸ I) :=
      lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hq_prime.ne_top) hne
    let ser : LTSeries (PrimeSpectrum (B ⧸ I)) :=
      { length := 2
        toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨q, hq_prime⟩,
          ⟨maximalIdeal _, (IsLocalRing.maximalIdeal.isMaximal _).isPrime⟩]
        step := fun i ↦ by fin_cases i <;> assumption }
    have h2 : (2 : WithBot ℕ∞) ≤ ringKrullDim (B ⧸ I) := by
      rw [ringKrullDim, Order.krullDim_eq_iSup_length]
      exact WithBot.coe_le_coe.mpr
        (le_iSup (fun s : LTSeries (PrimeSpectrum _) ↦ (s.length : ℕ∞)) ser)
    rw [hdim_BI] at h2; exact absurd h2 (by decide)
  have hunit : ∀ s : Q.primeCompl, IsUnit (ψ s.1) := fun s ↦ by
    apply IsLocalRing.notMem_maximalIdeal.mp
    rw [← hq_max]
    intro hmem
    obtain ⟨b, hbQ, hbe⟩ := (Ideal.mem_map_iff_of_surjective ψ Ideal.Quotient.mk_surjective).mp hmem
    have hsub : s.1 - b ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hbe, sub_self])
    have : s.1 = (s.1 - b) + b := by ring
    exact s.2 (this ▸ Q.add_mem (hIQ hsub) hbQ)
  let g : Localization.AtPrime Q →+* (B ⧸ I) := IsLocalization.lift hunit
  have hg_surj : Function.Surjective g := fun y ↦ by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨algebraMap B (Localization.AtPrime Q) b, IsLocalization.lift_eq _ b⟩
  have hg_ker : RingHom.ker g = I.map (algebraMap B (Localization.AtPrime Q)) := by
    apply le_antisymm
    · intro z hz
      obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.mk'_surjective Q.primeCompl z
      subst hbs
      rw [RingHom.mem_ker] at hz
      have hb0 : ψ b = 0 := by
        have hmul : g (IsLocalization.mk' (Localization.AtPrime Q) b s *
            algebraMap B (Localization.AtPrime Q) s.1) = 0 := by rw [map_mul, hz, zero_mul]
        rw [mul_comm, IsLocalization.mk'_spec', IsLocalization.lift_eq] at hmul
        exact hmul
      have hbI : b ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hb0
      have hmk : IsLocalization.mk' (Localization.AtPrime Q) b s =
          IsLocalization.mk' (Localization.AtPrime Q) 1 s *
            algebraMap B (Localization.AtPrime Q) b := by
        rw [mul_comm, ← IsLocalization.mk'_eq_mul_mk'_one]
      change IsLocalization.mk' (Localization.AtPrime Q) b s ∈ _
      rw [hmk]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hbI)
    · rw [Ideal.map_le_iff_le_comap]
      intro b hb
      rw [Ideal.mem_comap, RingHom.mem_ker, IsLocalization.lift_eq]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hb
  let eFin : (Localization.AtPrime Q ⧸ I.map (algebraMap B (Localization.AtPrime Q))) ≃+* A :=
    ((Ideal.quotEquivOfEq hg_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hg_surj)).trans
      eQuot.symm
  exact IsRegularLocalRing.of_ringEquiv eFin.symm

/-- Regular-curve strict transform stability: for `p = Ideal.span {f}` with
`Ideal.span {f, t} = maximalIdeal R`, no prime of `B_f` outside `V(f)` contracts to `p`,
and on `B_t` the strict transform prime is `Ideal.span {f / t}` whose localization at every prime
over `𝔪` has a regular local quotient isomorphic to `R ⧸ p`. -/
theorem regularCurve_strictTransform_regular {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (hdim : ringKrullDim R = 2) {f t : R} (hft : Ideal.span {f, t} = maximalIdeal R) :
    let hfm : f ∈ maximalIdeal R := hft ▸ Ideal.subset_span (by simp)
    let _htm : t ∈ maximalIdeal R := hft ▸ Ideal.subset_span (by simp)
    let hprin : ¬ (maximalIdeal R).IsPrincipal :=
      IsLocalRing.not_isPrincipal_maximalIdeal_of_one_lt_ringKrullDim (hdim ▸ by decide)
    let hf2 : f ∉ maximalIdeal R ^ 2 :=
      TauCeti.IsLocalRing.notMem_sq_of_span_pair_eq_maximalIdeal hprin hft
    let p : Ideal R := Ideal.span {f}
    have _ : p.IsPrime := IsRegularLocalRing.span_singleton_isPrime_of_notMem_sq hfm hf2
    let htp : t ∉ p := fun ht_mem ↦ by
      have hmax : maximalIdeal R = Ideal.span {f} := by
        rw [← hft]
        apply le_antisymm
        · rw [Ideal.span_le]
          rintro a (rfl | rfl)
          · exact Ideal.mem_span_singleton_self a
          · exact ht_mem
        · exact Ideal.span_mono (by simp)
      exact hprin ⟨f, hmax⟩
    let B_f := (maximalIdeal R).affineBlowup f (Localization.Away f)
    let B_t := (maximalIdeal R).affineBlowup t (Localization.Away t)
    let x' : B_t := ⟨divBy f t, Ideal.divBy_mem_affineBlowup hfm⟩
    (∀ P : Ideal B_f, P.IsPrime → P.comap (algebraMap R B_f) = p → algebraMap R B_f f ∈ P) ∧
    affineBlowupStrictTransformPrime p htp = Ideal.span {x'} ∧
    Nonempty ((R ⧸ p) ≃+* (B_t ⧸ Ideal.span {x'})) ∧
    (∀ (Q : Ideal B_t) [Q.IsPrime], Ideal.span {x'} ≤ Q → algebraMap R B_t t ∈ Q →
      IsRegularLocalRing (Localization.AtPrime Q ⧸
        (Ideal.span {x'}).map (algebraMap B_t (Localization.AtPrime Q)))) := by
  intro hfm htm hprin hf2 p hp_prime htp B_f B_t x'
  have htf : Ideal.span {t, f} = maximalIdeal R := by rw [Set.pair_comm]; exact hft
  have h1 : ∀ P : Ideal B_f, P.IsPrime → P.comap (algebraMap R B_f) = p →
      algebraMap R B_f f ∈ P := fun P _ hcomap ↦ by
    change f ∈ P.comap (algebraMap R B_f)
    rw [hcomap]
    exact Ideal.mem_span_singleton_self f
  have hf_eq : algebraMap R B_t f = algebraMap R B_t t * x' := by
    ext
    change algebraMap R (Localization.Away t) f =
      algebraMap R (Localization.Away t) t * divBy f t
    symm
    exact algebraMap_mul_divBy f t
  have hker_map : (Ideal.span {x'}).comap (algebraMap R B_t) = p := by
    ext r
    simp only [Ideal.mem_comap, p, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨k, w, _, hbk⟩ := (Ideal.mem_affineBlowup_iff (S := Localization.Away t) htm).mp b.2
      have hbkB : algebraMap R B_t t ^ k * b = algebraMap R B_t w := Subtype.ext (by
        simpa [Subalgebra.coe_mul, Subalgebra.coe_pow] using hbk)
      have hmul : algebraMap R B_t (t ^ (k + 1) * r) = algebraMap R B_t (f * w) := by
        rw [map_mul, map_mul, map_pow, pow_succ, mul_assoc, hb, hf_eq]
        calc algebraMap R B_t t ^ k * (algebraMap R B_t t * (x' * b))
            = algebraMap R B_t t * x' * (algebraMap R B_t t ^ k * b) := by ring
          _ = algebraMap R B_t t * x' * algebraMap R B_t w := by rw [hbkB]
      have ht0 : t ≠ 0 := fun h0 ↦ htp (h0 ▸ zero_mem p)
      have hpow_nzd : Submonoid.powers t ≤ nonZeroDivisors R := by
        rintro _ ⟨n, rfl⟩
        exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n ht0)
      have hinj : Function.Injective (algebraMap R B_t) := fun a₁ a₂ ha ↦
        IsLocalization.injective (M := Submonoid.powers t) (Localization.Away t) hpow_nzd
          (congrArg Subtype.val ha)
      have heqR : t ^ (k + 1) * r = f * w := hinj hmul
      have hmem : t ^ (k + 1) * r ∈ p := Ideal.mem_span_singleton.mpr ⟨w, heqR⟩
      exact Ideal.mem_span_singleton.mp ((hp_prime.mem_or_mem hmem).resolve_left
        (fun hpow ↦ htp (hp_prime.mem_of_pow_mem (k + 1) hpow)))
    · rintro ⟨c, rfl⟩
      refine ⟨algebraMap R B_t t * algebraMap R B_t c, ?_⟩
      rw [map_mul, hf_eq]; ring
  let mkB : B_t →+* (B_t ⧸ Ideal.span {x'}) := Ideal.Quotient.mk (Ideal.span {x'})
  have hsurj_quot : Function.Surjective (mkB.comp (algebraMap R B_t)) := fun z ↦ by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hgen : B_t = Algebra.adjoin R {divBy f t} := affineBlowup_eq_adjoin_singleton htf
    have hex : ∀ y : Localization.Away t,
        (hy : y ∈ Algebra.adjoin R ({divBy f t} : Set (Localization.Away t))) →
        ∃ r : R, mkB ⟨y, hgen.symm ▸ hy⟩ = mkB (algebraMap R B_t r) := fun y hy ↦
      Algebra.adjoin_induction
        (p := fun y hy ↦ ∃ r : R, mkB ⟨y, hgen.symm ▸ hy⟩ = mkB (algebraMap R B_t r))
        (by rintro _ rfl; refine ⟨0, ?_⟩; rw [map_zero, mkB.map_zero]
            exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x'))
        (fun r ↦ ⟨r, rfl⟩)
        (fun y₁ y₂ hy₁ hy₂ ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ ↦ ⟨r₁ + r₂, by
          change mkB (⟨y₁, hgen.symm ▸ hy₁⟩ + ⟨y₂, hgen.symm ▸ hy₂⟩) = _
          rw [mkB.map_add, hr₁, hr₂, ← mkB.map_add, ← map_add]⟩)
        (fun y₁ y₂ hy₁ hy₂ ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ ↦ ⟨r₁ * r₂, by
          change mkB (⟨y₁, hgen.symm ▸ hy₁⟩ * ⟨y₂, hgen.symm ▸ hy₂⟩) = _
          rw [mkB.map_mul, hr₁, hr₂, ← mkB.map_mul, ← map_mul]⟩) hy
    obtain ⟨r, hr⟩ := hex b.1 (hgen ▸ b.2)
    exact ⟨r, hr.symm⟩
  have hker_comp : RingHom.ker (mkB.comp (algebraMap R B_t)) = p := by
    ext r
    simp only [RingHom.mem_ker, RingHom.comp_apply, mkB, Ideal.Quotient.eq_zero_iff_mem]
    exact SetLike.ext_iff.mp hker_map r
  let eQuot : (R ⧸ p) ≃+* (B_t ⧸ Ideal.span {x'}) :=
    (Ideal.quotEquivOfEq hker_comp.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj_quot)
  have _ : IsDomain (B_t ⧸ Ideal.span {x'}) := eQuot.symm.injective.isDomain
  have _ : (Ideal.span {x'}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
  have ht_not_x' : algebraMap R B_t t ∉ Ideal.span {x'} := fun ht_mem ↦
    htp (hker_map ▸ ht_mem)
  have hp_eq : affineBlowupStrictTransformPrime p htp = Ideal.span {x'} :=
    (eq_affineBlowupStrictTransformPrime_of_comap p htm htp (Ideal.span {x'}) hker_map
      ht_not_x').symm
  refine ⟨h1, hp_eq, ⟨eQuot⟩, fun Q _ hx'Q htQ ↦ ?_⟩
  have _ : IsRegularLocalRing (R ⧸ p) := IsRegularLocalRing.quotient_span_singleton hfm hf2
  have hdim_Rp : ringKrullDim (R ⧸ p) = 1 :=
    TauCeti.ringKrullDim_quotient_span_singleton_eq_one hdim hfm
      (mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hf2 (h0 ▸ zero_mem _))
  exact isRegularLocalRing_localization_quotient_of_ringEquiv hdim_Rp (Ideal.span {x'}) eQuot
    Q hx'Q ⟨algebraMap R B_t t, htQ, ht_not_x'⟩

end DeltaBlowupDrop

end AlgebraicGeometry
