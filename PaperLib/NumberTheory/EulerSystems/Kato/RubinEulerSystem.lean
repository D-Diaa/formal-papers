/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Tactic.Ring

/-!
# Kolyvagin--Sah Commutator Extraction and DVR Valuation Polarization

Establishes the one-dimensional discrete valuation ring Kolyvagin--Sah commutator extraction
criterion and simultaneous uniformizer-power valuation polarization for twisted group 1-cocycles:

* **Commutator restriction and antisymmetric twisted bracket formula**:
  `cocycle_on_commutator` proves that any multiplicative character `χ : G →* Rˣ` into the units of
  a commutative ring `R` is trivial on `_root_.commutator G`, every `χ`-twisted 1-cocycle
  `c : G → R` acts additively under left multiplication by elements of `_root_.commutator G`, and
  `c ⁅g, σ⁆ = ((χ g : R) - 1) * c σ - ((χ σ : R) - 1) * c g`.
* **Sah coboundary criterion over an integral domain**:
  `coboundary_of_comm_zero` proves that if `χ g₀ ≠ 1` and `c ⁅g₀, σ⁆ = 0` for all `σ : G`,
  then `c` becomes a coboundary over `FractionRing R`.
* **Uniformizer-power intersection vanishing in a discrete valuation ring**:
  `eq_zero_of_mem_span_pow` proves that if `ϖ_E` is irreducible in a discrete valuation ring `O_E`
  and `ϖ_E ^ e * x ∈ Ideal.span {ϖ_E ^ n}` for all `n : ℕ`, then `x = 0`.
* **Simultaneous valuation polarization and coboundary deduction**:
  `exists_rational_coboundary_of_dvr_reciprocity` combines non-coboundary commutator extraction for
  `c₁` with arbitrary-depth
  uniformizer divisibility on `_root_.commutator G` to prove that `z` is a `FractionRing O_E`
  coboundary.

## References

* K. Rubin, *Euler Systems*, Annals of Mathematics Studies, vol. 147, Princeton University Press,
  2000, Theorem 2.2.2 and Section 3.2.
-/

public section

open scoped commutatorElement

namespace PaperLib.NumberTheory.EulerSystems.Kato.RubinEulerSystem

/-- For a commutative ring `R`, a group `G`, a multiplicative character `χ : G →* Rˣ`, and a
1-cocycle `c : G → R` satisfying `c (σ * τ) = c σ + (χ σ : R) * c τ`:
1. `χ` vanishes trivially (`χ h = 1`) on every element `h ∈ _root_.commutator G`,
2. `c (h * τ) = c h + c τ` for every `h ∈ _root_.commutator G` and `τ : G`, and
3. `c ⁅g, σ⁆ = ((χ g : R) - 1) * c σ - ((χ σ : R) - 1) * c g` for all `g, σ : G`. -/
theorem cocycle_on_commutator {R : Type*} [CommRing R] {G : Type*} [Group G] (χ : G →* Rˣ)
    (c : G → R) (hc : ∀ σ τ : G, c (σ * τ) = c σ + (χ σ : R) * c τ) :
    (∀ h ∈ _root_.commutator G, χ h = 1) ∧
      (∀ ⦃h : G⦄, h ∈ _root_.commutator G → ∀ τ : G, c (h * τ) = c h + c τ) ∧
      (∀ g σ : G, c ⁅g, σ⁆ = ((χ g : R) - 1) * c σ - ((χ σ : R) - 1) * c g) := by
  have hker : _root_.commutator G ≤ χ.ker := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    intro x hx
    rcases mem_commutatorSet_iff.mp hx with ⟨g₁, g₂, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul,
      map_inv, map_inv]
    rw [mul_right_comm (χ g₁) (χ g₂) (χ g₁)⁻¹, mul_inv_cancel, one_mul, mul_inv_cancel]
  have htriv : ∀ h ∈ _root_.commutator G, χ h = 1 := fun h hh ↦ hker hh
  have hadd : ∀ ⦃h : G⦄, h ∈ _root_.commutator G → ∀ τ : G, c (h * τ) = c h + c τ := by
    intro h hh τ
    rw [hc h τ, htriv h hh, Units.val_one, one_mul]
  refine ⟨htriv, hadd, fun g σ ↦ ?_⟩
  have hmem : ⁅g, σ⁆ ∈ _root_.commutator G := by
    rw [commutator_eq_closure]
    exact Subgroup.subset_closure (commutator_mem_commutatorSet g σ)
  have hgrp : ⁅g, σ⁆ * (σ * g) = g * σ := by
    rw [commutatorElement_def]
    calc g * σ * g⁻¹ * σ⁻¹ * (σ * g)
        = g * σ * g⁻¹ * (σ⁻¹ * (σ * g)) := by simp only [mul_assoc]
      _ = g * σ * (g⁻¹ * g) := by rw [inv_mul_cancel_left, mul_assoc]
      _ = g * σ := by rw [inv_mul_cancel, mul_one]
  have hexp : c (g * σ) = c ⁅g, σ⁆ + (c σ + (χ σ : R) * c g) := by
    calc c (g * σ)
        = c (⁅g, σ⁆ * (σ * g)) := by rw [hgrp]
      _ = c ⁅g, σ⁆ + c (σ * g) := hadd hmem (σ * g)
      _ = c ⁅g, σ⁆ + (c σ + (χ σ : R) * c g) := by rw [hc σ g]
  rw [hc g σ] at hexp
  calc c ⁅g, σ⁆
      = (c ⁅g, σ⁆ + (c σ + (χ σ : R) * c g)) - (c σ + (χ σ : R) * c g) := by ring
    _ = (c g + (χ g : R) * c σ) - (c σ + (χ σ : R) * c g) := by rw [← hexp]
    _ = ((χ g : R) - 1) * c σ - ((χ σ : R) - 1) * c g := by ring

/-- Sah coboundary criterion for twisted 1-cocycles over an integral domain `R`: if `χ g₀ ≠ 1`
and `c ⁅g₀, σ⁆ = 0` for every `σ : G`, then `c` is a coboundary after scalar extension along
`algebraMap R (FractionRing R)`. -/
theorem coboundary_of_comm_zero {R : Type*} [CommRing R] [IsDomain R] {G : Type*} [Group G]
    (χ : G →* Rˣ) (c : G → R) (hc : ∀ σ τ : G, c (σ * τ) = c σ + (χ σ : R) * c τ)
    {g₀ : G} (hg₀ : χ g₀ ≠ 1) (hcomm : ∀ σ : G, c ⁅g₀, σ⁆ = 0) :
    ∃ b : FractionRing R, ∀ σ : G,
      algebraMap R (FractionRing R) (c σ) =
        (algebraMap R (FractionRing R) (χ σ : R) - 1) * b := by
  have hden : algebraMap R (FractionRing R) (χ g₀ : R) - 1 ≠ 0 := by
    intro hzero
    apply hg₀
    apply Units.ext
    apply IsFractionRing.injective R (FractionRing R)
    rw [Units.val_one, map_one]
    exact sub_eq_zero.mp hzero
  refine ⟨algebraMap R (FractionRing R) (c g₀) /
    (algebraMap R (FractionRing R) (χ g₀ : R) - 1), fun σ ↦ ?_⟩
  have hrel : ((χ g₀ : R) - 1) * c σ = ((χ σ : R) - 1) * c g₀ := by
    have h0 : ((χ g₀ : R) - 1) * c σ - ((χ σ : R) - 1) * c g₀ = 0 := by
      rw [← (cocycle_on_commutator χ c hc).2.2 g₀ σ, hcomm σ]
    exact sub_eq_zero.mp h0
  have hmap := congrArg (algebraMap R (FractionRing R)) hrel
  simp only [map_mul, map_sub, map_one] at hmap
  rw [← mul_div_assoc, eq_div_iff hden, mul_comm, hmap]

/-- In a discrete valuation ring `O_E` with irreducible uniformizer `ϖ_E`, if `ϖ_E ^ e * x` lies
in `Ideal.span {ϖ_E ^ n}` for every `n : ℕ`, then `x = 0`. -/
theorem eq_zero_of_mem_span_pow {O_E : Type*} [CommRing O_E] [IsDomain O_E]
    [IsDiscreteValuationRing O_E] {ϖ_E : O_E} (hϖ_E : Irreducible ϖ_E) (e : ℕ) {x : O_E}
    (hmem : ∀ n : ℕ, ϖ_E ^ e * x ∈ Ideal.span {ϖ_E ^ n}) :
    x = 0 := by
  have hy_zero : ϖ_E ^ e * x = 0 := by
    apply IsDiscreteValuationRing.addVal_eq_top_iff.mp
    cases hval : IsDiscreteValuationRing.addVal O_E (ϖ_E ^ e * x) with
    | top => rfl
    | coe m =>
      exfalso
      have hdvd : ϖ_E ^ (m + 1) ∣ ϖ_E ^ e * x := Ideal.mem_span_singleton.mp (hmem (m + 1))
      have hle : IsDiscreteValuationRing.addVal O_E (ϖ_E ^ (m + 1)) ≤
          IsDiscreteValuationRing.addVal O_E (ϖ_E ^ e * x) :=
        IsDiscreteValuationRing.addVal_le_iff_dvd.mpr hdvd
      rw [hϖ_E.addVal_pow (m + 1), hval, ENat.natCast_le_natCast] at hle
      omega
  rcases mul_eq_zero.mp hy_zero with hpow | hx
  · exact False.elim (pow_ne_zero e hϖ_E.ne_zero hpow)
  · exact hx

/-- One-dimensional discrete valuation ring Kolyvagin--Sah commutator extraction and simultaneous
valuation polarization (Rubin, *Euler Systems*, 2000, Theorem 2.2.2): if `g₀ ∈ G` acts
nontrivially through both `ψ_dual` and `ψ`, the `ψ_dual`-cocycle `c₁` is not a `FractionRing O_E`
coboundary, and `ϖ_E ^ e_fs * c₁ h * z h ∈ Ideal.span {ϖ_E ^ n}` whenever both character twists
are congruent to `1` modulo `ϖ_E ^ n`, then the `ψ`-cocycle `z` is a `FractionRing O_E`
coboundary. -/
theorem exists_rational_coboundary_of_dvr_reciprocity {O_E : Type} [CommRing O_E] [IsDomain O_E]
    [IsDiscreteValuationRing O_E] {G : Type} [Group G] (ψ_dual ψ : G →* O_Eˣ) {ϖ_E : O_E}
    (hϖ_E : Irreducible ϖ_E) (hsah : ∃ g₀ : G, ψ_dual g₀ ≠ 1 ∧ ψ g₀ ≠ 1)
    (c₁ z : G → O_E)
    (hc₁ : ∀ σ τ : G, c₁ (σ * τ) = c₁ σ + (ψ_dual σ : O_E) * c₁ τ)
    (hz : ∀ σ τ : G, z (σ * τ) = z σ + (ψ σ : O_E) * z τ)
    (hc₁_noncob : ¬ ∃ b : FractionRing O_E, ∀ σ : G,
      algebraMap O_E (FractionRing O_E) (c₁ σ) =
        (algebraMap O_E (FractionRing O_E) (ψ_dual σ : O_E) - 1) * b)
    (hrec : ∃ e_fs : ℕ, ∀ (n : ℕ) (h : G),
      (ψ_dual h : O_E) - 1 ∈ Ideal.span {ϖ_E ^ n} →
      (ψ h : O_E) - 1 ∈ Ideal.span {ϖ_E ^ n} →
      ϖ_E ^ e_fs * c₁ h * z h ∈ Ideal.span {ϖ_E ^ n}) :
    ∃ b : FractionRing O_E, ∀ σ : G,
      algebraMap O_E (FractionRing O_E) (z σ) =
        (algebraMap O_E (FractionRing O_E) (ψ σ : O_E) - 1) * b := by
  rcases hsah with ⟨g₀, hg₀_dual, hg₀⟩
  rcases hrec with ⟨e_fs, hrec_fs⟩
  by_cases hz_comm : ∀ σ : G, z ⁅g₀, σ⁆ = 0
  · exact coboundary_of_comm_zero ψ z hz hg₀ hz_comm
  · exfalso
    rcases not_forall.mp hz_comm with ⟨σ₂, hσ₂⟩
    have hc₁_comm_not : ¬ ∀ σ : G, c₁ ⁅g₀, σ⁆ = 0 := fun hall ↦
      hc₁_noncob (coboundary_of_comm_zero ψ_dual c₁ hc₁ hg₀_dual hall)
    rcases not_forall.mp hc₁_comm_not with ⟨σ₁, hσ₁⟩
    have hc₁_props := cocycle_on_commutator ψ_dual c₁ hc₁
    have hz_props := cocycle_on_commutator ψ z hz
    have hh₁ : ⁅g₀, σ₁⁆ ∈ _root_.commutator G := by
      rw [commutator_eq_closure]
      exact Subgroup.subset_closure (commutator_mem_commutatorSet g₀ σ₁)
    have hh₂ : ⁅g₀, σ₂⁆ ∈ _root_.commutator G := by
      rw [commutator_eq_closure]
      exact Subgroup.subset_closure (commutator_mem_commutatorSet g₀ σ₂)
    have horth : ∀ h ∈ _root_.commutator G, c₁ h * z h = 0 := by
      intro h hh
      apply eq_zero_of_mem_span_pow hϖ_E e_fs
      intro n
      rw [← mul_assoc]
      apply hrec_fs n h
      · rw [hc₁_props.1 h hh, Units.val_one, sub_self]
        exact Ideal.zero_mem _
      · rw [hz_props.1 h hh, Units.val_one, sub_self]
        exact Ideal.zero_mem _
    have hz_h₁ : z ⁅g₀, σ₁⁆ = 0 := by
      rcases mul_eq_zero.mp (horth ⁅g₀, σ₁⁆ hh₁) with hc₁_zero | hz_zero
      · exact False.elim (hσ₁ hc₁_zero)
      · exact hz_zero
    have hc₁_h₂ : c₁ ⁅g₀, σ₂⁆ = 0 := by
      rcases mul_eq_zero.mp (horth ⁅g₀, σ₂⁆ hh₂) with hc₁_zero | hz_zero
      · exact hc₁_zero
      · exact False.elim (hσ₂ hz_zero)
    have hprod_zero : c₁ (⁅g₀, σ₁⁆ * ⁅g₀, σ₂⁆) * z (⁅g₀, σ₁⁆ * ⁅g₀, σ₂⁆) = 0 :=
      horth (⁅g₀, σ₁⁆ * ⁅g₀, σ₂⁆) (Subgroup.mul_mem _ hh₁ hh₂)
    rw [hc₁_props.2.1 hh₁ ⁅g₀, σ₂⁆, hz_props.2.1 hh₁ ⁅g₀, σ₂⁆, hc₁_h₂, hz_h₁, add_zero,
      zero_add] at hprod_zero
    rcases mul_eq_zero.mp hprod_zero with hc₁_zero | hz_zero
    · exact hσ₁ hc₁_zero
    · exact hσ₂ hz_zero

end PaperLib.NumberTheory.EulerSystems.Kato.RubinEulerSystem
