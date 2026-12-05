/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.GlobalBessel.BesselSubgroup
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.MeasureTheory.Group.Integral

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Unitary Bessel Bruhat Double-Coset Unfolding and Non-Identity Orbital Decay

Bruhat double-coset unfolding over $R_0(F) \backslash U(V)(F) / R_0(F)$ and two-sided
Harish-Chandra / matrix-coefficient decay bounds on non-identity orbital integrals over
$(N_0 \cap w^{-1} N_0 w) \backslash U(V)$, following H. Jacquet and S. Rallis (2011), W. Zhang
(*Ann. of Math.* (2) **180**, 2014), E. Lapid and Z. Mao (*J. Number Theory* **146**, 2015), and
Y. Liu (*J. Reine Angew. Math.* **717**, 2016).
-/

public section

open MeasureTheory Set
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix

namespace PaperLib.GlobalBessel

/-! ### 1. Conjugated Subgroups, Stabilizers, and Character Relevance on `R₀ \ G / R₀` -/
section StabilizersAndFibers
variable {G : Type*} [Group G]
/-- Conjugated subgroup `w⁻¹ K w = {g ∈ G | w * g * w⁻¹ ∈ K}`. -/
@[expose] def conjSubgroup (w : G) (K : Subgroup G) : Subgroup G where
  carrier := {g : G | w * g * w⁻¹ ∈ K}
  mul_mem' {a b} ha hb := by
    change w * (a * b) * w⁻¹ ∈ K
    rw [show w * (a * b) * w⁻¹ = (w * a * w⁻¹) * (w * b * w⁻¹) by group]; exact K.mul_mem ha hb
  one_mem' := by change w * 1 * w⁻¹ ∈ K; simp
  inv_mem' {a} ha := by
    change w * a⁻¹ * w⁻¹ ∈ K
    rw [show w * a⁻¹ * w⁻¹ = (w * a * w⁻¹)⁻¹ by group]; exact K.inv_mem ha

/-- Membership characterization for `conjSubgroup w K`. -/
@[simp] theorem mem_conjSubgroup_iff {w : G} {K : Subgroup G} {g : G} :
    g ∈ conjSubgroup w K ↔ w * g * w⁻¹ ∈ K := Iff.rfl

/-- Conjugation by `1` leaves every subgroup unchanged. -/
@[simp] theorem conjSubgroup_one (K : Subgroup G) : conjSubgroup (1 : G) K = K := by ext g; simp

/-- Bessel stabilizer intersection `R ∩ w⁻¹ R w` attached to `w : G`. -/
@[expose] def besselStabilizer (R : Subgroup G) (w : G) : Subgroup G := R ⊓ conjSubgroup w R

/-- Unipotent stabilizer intersection `N₀ ∩ w⁻¹ N₀ w` attached to `w : G`. -/
@[expose] def unipotentIntersection (N₀ : Subgroup G) (w : G) : Subgroup G :=
  N₀ ⊓ conjSubgroup w N₀

/-- Membership characterization for `besselStabilizer R w`. -/
theorem mem_besselStabilizer_iff {R : Subgroup G} {w g : G} :
    g ∈ besselStabilizer R w ↔ g ∈ R ∧ w * g * w⁻¹ ∈ R := Iff.rfl

/-- Membership characterization for `unipotentIntersection N₀ w`. -/
theorem mem_unipotentIntersection_iff {N₀ : Subgroup G} {w g : G} :
    g ∈ unipotentIntersection N₀ w ↔ g ∈ N₀ ∧ w * g * w⁻¹ ∈ N₀ := Iff.rfl

/-- At `w = 1`, `besselStabilizer R 1 = R`. -/
@[simp] theorem besselStabilizer_one (R : Subgroup G) : besselStabilizer R (1 : G) = R := by
  simp [besselStabilizer]

/-- Unipotent stabilizer intersection embeds in `besselStabilizer` of `besselSubgroupAmbient`. -/
theorem unipotentIntersection_le_besselStabilizer {N H : Type*} [Group N] [Group H]
    (ι : H →* G) (φ : H →* MulAut N) (embN : N →* G)
    (hconj : ∀ (h : H) (n : N), embN (φ h n) = ι h * embN n * (ι h)⁻¹) (w : G) :
    unipotentIntersection embN.range w ≤
      besselStabilizer (_root_.GlobalBessel.besselSubgroupAmbient ι φ embN hconj) w := by
  have hsub : embN.range ≤ _root_.GlobalBessel.besselSubgroupAmbient ι φ embN hconj := by
    rintro _ ⟨n, rfl⟩; exact _root_.GlobalBessel.mem_besselSubgroupAmbient_iff.mpr ⟨n, 1, by simp⟩
  exact fun _ hg ↦ ⟨hsub hg.1, hsub hg.2⟩

/-- Right-coset space `K \ G`, modeled as `Quotient (QuotientGroup.rightRel K)`. -/
abbrev RightCosetSpace (K : Subgroup G) : Type _ := Quotient (QuotientGroup.rightRel K)

/-- Bruhat orbital quotient `(N₀ ∩ w⁻¹ N₀ w) \ G`. -/
abbrev OrbitalQuotient (N₀ : Subgroup G) (w : G) : Type _ :=
  RightCosetSpace (unipotentIntersection N₀ w)

/-- Canonical projection `R \ G → R \ G / R` from right cosets to double cosets. -/
@[expose] def doubleCosetOfRightCoset (R : Subgroup G) :
    RightCosetSpace R → DoubleCoset.Quotient (R : Set G) R :=
  Quotient.lift (DoubleCoset.mk R R) fun a b hab ↦ by
    simpa [mul_assoc] using (DoubleCoset.mk_mem_mul (H := R) (K := R)
      ⟨b * a⁻¹, QuotientGroup.rightRel_apply.mp hab⟩ a).symm

private lemma rightRel_besselStabilizer_iff (R : Subgroup G) (w : G) (r₁ r₂ : R) :
    QuotientGroup.rightRel ((besselStabilizer R w).subgroupOf R) r₁ r₂ ↔
      QuotientGroup.rightRel R (w * (r₁ : G)) (w * (r₂ : G)) := by
  rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply, Subgroup.mem_subgroupOf]
  simp only [Subgroup.coe_mul, InvMemClass.coe_inv, mem_besselStabilizer_iff]
  rw [show w * (r₂ : G) * (w * (r₁ : G))⁻¹ = w * ((r₂ : G) * (r₁ : G)⁻¹) * w⁻¹ by group]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨R.mul_mem r₂.2 (R.inv_mem r₁.2), h⟩⟩

/-- Canonical bijection `(R ∩ w⁻¹ R w) \ R ≃ {q ∈ R \ G | R q R = R w R}` sending `r ↦ R w r`. -/
@[expose] noncomputable def besselCellQuotientEquiv (R : Subgroup G) (w : G) :
    RightCosetSpace ((besselStabilizer R w).subgroupOf R) ≃
      {q : RightCosetSpace R // doubleCosetOfRightCoset R q = DoubleCoset.mk R R w} :=
  Equiv.ofBijective
    (Quotient.lift (fun r : R ↦ ⟨Quotient.mk'' (w * (r : G)), DoubleCoset.mk_mul_mem r w⟩)
      fun r₁ r₂ hr ↦ by exact Subtype.ext (Quotient.sound
        ((rightRel_besselStabilizer_iff R w r₁ r₂).mp hr)))
    ⟨fun q₁ q₂ hq ↦ by exact Quotient.inductionOn₂' q₁ q₂ (fun r₁ r₂ hq ↦
      Quotient.sound ((rightRel_besselStabilizer_iff R w r₁ r₂).mpr
        (Quotient.exact (congrArg Subtype.val hq)))) hq,
     fun ⟨q, hq⟩ ↦ Quotient.inductionOn' q (fun g hg ↦ by
      rcases DoubleCoset.eq.mp hg with ⟨r₁, hr₁, r₂, hr₂, hw⟩
      refine ⟨Quotient.mk'' ⟨r₂⁻¹, R.inv_mem hr₂⟩, Subtype.ext (Quotient.sound
        (QuotientGroup.rightRel_apply.mpr ?_))⟩
      exact (show g * (w * r₂⁻¹)⁻¹ = r₁⁻¹ by
        rw [show g * (w * r₂⁻¹)⁻¹ = r₁⁻¹ * (r₁ * g * r₂) * w⁻¹ by group, ← hw]; group).symm ▸
        R.inv_mem hr₁) hq⟩

/-- Global double-coset bijection `(Σ c : R \ G / R, (R ∩ c.out⁻¹ R c.out) \ R) ≃ R \ G`. -/
@[expose] noncomputable def bruhatCosetSigmaEquiv (R : Subgroup G) :
    (Σ c : DoubleCoset.Quotient (R : Set G) R,
        RightCosetSpace ((besselStabilizer R c.out).subgroupOf R)) ≃ RightCosetSpace R :=
  Equiv.ofBijective (fun p ↦ (besselCellQuotientEquiv R p.1.out p.2).1)
    ⟨fun ⟨c₁, δ₁⟩ ⟨c₂, δ₂⟩ h ↦ by
      dsimp only at h
      have hc : c₁ = c₂ := by
        rw [← (besselCellQuotientEquiv R c₁.out δ₁).2.trans (DoubleCoset.out_eq' c₁),
          ← (besselCellQuotientEquiv R c₂.out δ₂).2.trans (DoubleCoset.out_eq' c₂), h]
      cases hc; exact congrArg (Sigma.mk c₁) ((besselCellQuotientEquiv R c₁.out).injective
        (Subtype.ext h)),
     fun q ↦ ⟨⟨doubleCosetOfRightCoset R q, (besselCellQuotientEquiv R
        (doubleCosetOfRightCoset R q).out).symm ⟨q, (DoubleCoset.out_eq' _).symm⟩⟩,
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)⟩⟩

/-- Character-relevance predicate: `ψ` is invariant under `w`-conjugation on `R ∩ w⁻¹ R w`. -/
@[expose] def IsCharRelevant (R : Subgroup G) (ψ : R →* ℂˣ) (w : G) : Prop :=
  ∀ r : R, (hw : w * (r : G) * w⁻¹ ∈ R) → ψ ⟨w * (r : G) * w⁻¹, hw⟩ = ψ r

private lemma psi_conj_eq (R : Subgroup G) (ψ : R →* ℂˣ) (a b : R) : ψ (a * b * a⁻¹) = ψ b := by
  rw [map_mul, map_mul, map_inv, mul_comm (ψ a) (ψ b), mul_assoc, mul_inv_cancel, mul_one]

/-- Character relevance depends only on the double coset `R w R`. -/
theorem isCharRelevant_of_mem_doubleCoset {R : Subgroup G} {ψ : R →* ℂˣ} {w g : G}
    (hg : g ∈ DoubleCoset.doubleCoset w (R : Set G) (R : Set G)) :
    IsCharRelevant R ψ w ↔ IsCharRelevant R ψ g := by
  have himp : ∀ {x y : G}, y ∈ DoubleCoset.doubleCoset x (R : Set G) (R : Set G) →
      IsCharRelevant R ψ x → IsCharRelevant R ψ y := by
    intro x y hy hrel r hr; rcases DoubleCoset.mem_doubleCoset.mp hy with ⟨a, ha, b, hb, rfl⟩
    let aR : R := ⟨a, ha⟩; let bR : R := ⟨b, hb⟩; let r' : R := bR * r * bR⁻¹
    have hwr' : x * (r' : G) * x⁻¹ ∈ R :=
      (show x * (b * (r : G) * b⁻¹) * x⁻¹ = a⁻¹ * (a * x * b * (r : G) * (a * x * b)⁻¹) * a by
        group).symm ▸ R.mul_mem (R.mul_mem (R.inv_mem ha) hr) ha
    rw [show (⟨a * x * b * (r : G) * (a * x * b)⁻¹, hr⟩ : R) =
        aR * ⟨x * (r' : G) * x⁻¹, hwr'⟩ * aR⁻¹ by
      ext; change a * x * b * (r : G) * (a * x * b)⁻¹ =
        a * (x * (b * (r : G) * b⁻¹) * x⁻¹) * a⁻¹; group, psi_conj_eq, hrel r' hwr']
    exact psi_conj_eq R ψ bR r
  exact ⟨himp hg, himp (DoubleCoset.doubleCoset_eq_of_mem hg ▸
    DoubleCoset.mem_doubleCoset_self _ _ w)⟩

/-- **Character-Irrelevance Vanishing Theorem**: for character-irrelevant `w`, left-`(R, ψ)`-
equivariant `f`, and left-invariant `μ`, the orbital integral over `R` vanishes. -/
theorem besselCharIrrelevant_orbital_eq_zero {R : Subgroup G} [MeasurableSpace R] [MeasurableMul R]
    {ψ : R →* ℂˣ} {w : G} (hirrel : ¬ IsCharRelevant R ψ w)
    {f : G → ℂ} (hf : ∀ (u : R) (g : G), f ((u : G) * g) = (ψ u : ℂ) * f g)
    (μ : Measure R) [μ.IsMulLeftInvariant] :
    ∫ r : R, f (w * (r : G)) * ((ψ r : ℂˣ) : ℂ)⁻¹ ∂μ = 0 := by
  unfold IsCharRelevant at hirrel; push Not at hirrel; rcases hirrel with ⟨u₀, hu₀w, hne⟩
  let v₀ : R := ⟨w * (u₀ : G) * w⁻¹, hu₀w⟩
  have hEq : ((ψ v₀ : ℂˣ) : ℂ) * ((ψ u₀ : ℂˣ) : ℂ)⁻¹ *
      (∫ r : R, f (w * (r : G)) * ((ψ r : ℂˣ) : ℂ)⁻¹ ∂μ) =
      ∫ r : R, f (w * (r : G)) * ((ψ r : ℂˣ) : ℂ)⁻¹ ∂μ := by
    rw [← integral_const_mul, ← integral_mul_left_eq_self
      (fun r : R ↦ f (w * (r : G)) * ((ψ r : ℂˣ) : ℂ)⁻¹) u₀]
    congr 1; ext r
    rw [show w * ((u₀ * r : R) : G) = (v₀ : G) * (w * (r : G)) by
      change w * ((u₀ : G) * (r : G)) = (w * (u₀ : G) * w⁻¹) * (w * (r : G)); group,
      hf v₀, map_mul, Units.val_mul, mul_inv]; ring
  exact (mul_eq_zero.mp (show (((ψ v₀ : ℂˣ) : ℂ) * ((ψ u₀ : ℂˣ) : ℂ)⁻¹ - 1) *
      (∫ r : R, f (w * (r : G)) * ((ψ r : ℂˣ) : ℂ)⁻¹ ∂μ) = 0 by
    rw [sub_mul, one_mul, hEq, sub_self])).resolve_left fun h0 ↦ hne (Units.ext (by
      rw [← mul_one ((ψ v₀ : ℂˣ) : ℂ), ← inv_mul_cancel₀ (Units.ne_zero (ψ u₀)), ← mul_assoc,
        sub_eq_zero.mp h0, one_mul]))
end StabilizersAndFibers

/-! ### 2. Three-Stratum Bruhat Partition and `bruhat_doubleCoset_unfolding` -/
section BruhatUnfolding
variable {G : Type*} [Group G]

/-- The three strata of a Bruhat double-coset decomposition over `R₀ \ G / R₀`. -/
inductive BruhatStratum
  /-- Identity double coset `R₀ · 1 · R₀`. -/
  | identity
  /-- Non-identity non-open (degenerate) double cosets. -/
  | degenerate
  /-- Non-identity open Bruhat double cosets. -/
  | openCell
  deriving DecidableEq

variable (R₀ : Subgroup G) (isOpen : DoubleCoset.Quotient (R₀ : Set G) R₀ → Prop)

/-- Assigns each double coset `c ∈ R₀ \ G / R₀` to its Bruhat stratum relative to `isOpen`. -/
@[expose] noncomputable def bruhatStratumOf (c : DoubleCoset.Quotient (R₀ : Set G) R₀) :
    BruhatStratum := by
  classical exact if c = DoubleCoset.mk R₀ R₀ 1 then .identity
    else if isOpen c then .openCell else .degenerate

/-- The identity double coset `R₀ · 1 · R₀` lies in `BruhatStratum.identity`. -/
@[simp] theorem bruhatStratumOf_identity :
    bruhatStratumOf R₀ isOpen (DoubleCoset.mk R₀ R₀ 1) = .identity := by
  classical simp [bruhatStratumOf]

/-- Characterization of the identity stratum. -/
theorem bruhatStratumOf_eq_identity_iff (c : DoubleCoset.Quotient (R₀ : Set G) R₀) :
    bruhatStratumOf R₀ isOpen c = .identity ↔ c = DoubleCoset.mk R₀ R₀ 1 := by
  classical unfold bruhatStratumOf
  by_cases h1 : c = DoubleCoset.mk R₀ R₀ 1 <;> by_cases h2 : isOpen c <;> simp [h1, h2]

/-- Characterization of the open Bruhat stratum. -/
theorem bruhatStratumOf_eq_openCell_iff (c : DoubleCoset.Quotient (R₀ : Set G) R₀) :
    bruhatStratumOf R₀ isOpen c = .openCell ↔ c ≠ DoubleCoset.mk R₀ R₀ 1 ∧ isOpen c := by
  classical unfold bruhatStratumOf
  by_cases h1 : c = DoubleCoset.mk R₀ R₀ 1 <;> by_cases h2 : isOpen c <;> simp [h1, h2]

/-- Characterization of the degenerate Bruhat strata. -/
theorem bruhatStratumOf_eq_degenerate_iff (c : DoubleCoset.Quotient (R₀ : Set G) R₀) :
    bruhatStratumOf R₀ isOpen c = .degenerate ↔ c ≠ DoubleCoset.mk R₀ R₀ 1 ∧ ¬ isOpen c := by
  classical unfold bruhatStratumOf
  by_cases h1 : c = DoubleCoset.mk R₀ R₀ 1 <;> by_cases h2 : isOpen c <;> simp [h1, h2]

/-- Stabilizer-quotient orbital sum on `c ∈ R₀ \ G / R₀`. -/
@[expose] noncomputable def bruhatCellOrbitalSum (Φ : RightCosetSpace R₀ → ℂ)
    (c : DoubleCoset.Quotient (R₀ : Set G) R₀) : ℂ :=
  ∑' δ : RightCosetSpace ((besselStabilizer R₀ c.out).subgroupOf R₀),
    Φ (bruhatCosetSigmaEquiv R₀ ⟨c, δ⟩)

/-- Unfolding formula for `bruhatCellOrbitalSum` as a `tsum` over `(R₀ ∩ w⁻¹ R₀ w) \ R₀`. -/
theorem bruhatCellOrbitalSum_eq_tsum (Φ : RightCosetSpace R₀ → ℂ)
    (c : DoubleCoset.Quotient (R₀ : Set G) R₀) :
    bruhatCellOrbitalSum R₀ Φ c =
      ∑' δ : RightCosetSpace ((besselStabilizer R₀ c.out).subgroupOf R₀),
        Φ (bruhatCosetSigmaEquiv R₀ ⟨c, δ⟩) := rfl

/-- At `c = [1]`, `bruhatCellOrbitalSum` collapses to `Φ (R₀ · 1)`. -/
theorem bruhatCellOrbitalSum_identity (Φ : RightCosetSpace R₀ → ℂ) :
    bruhatCellOrbitalSum R₀ Φ (DoubleCoset.mk R₀ R₀ 1) = Φ (Quotient.mk'' (1 : G)) := by
  let c₀ : DoubleCoset.Quotient (R₀ : Set G) R₀ := DoubleCoset.mk R₀ R₀ 1
  have hout : c₀.out ∈ R₀ := by
    rcases DoubleCoset.eq.mp (DoubleCoset.out_eq' c₀) with ⟨a, ha, b, hb, h1⟩
    exact (show c₀.out = a⁻¹ * b⁻¹ by
      rw [show c₀.out = a⁻¹ * (a * c₀.out * b) * b⁻¹ by group, ← h1]; group).symm ▸
      R₀.mul_mem (R₀.inv_mem ha) (R₀.inv_mem hb)
  have huniq : ∀ δ : RightCosetSpace ((besselStabilizer R₀ c₀.out).subgroupOf R₀),
      δ = Quotient.mk'' (1 : R₀) := fun δ ↦ Quotient.inductionOn' δ fun r ↦
    Quotient.sound (QuotientGroup.rightRel_apply.mpr ⟨(1 * r⁻¹ : R₀).2,
      R₀.mul_mem (R₀.mul_mem hout (1 * r⁻¹ : R₀).2) (R₀.inv_mem hout)⟩)
  rw [bruhatCellOrbitalSum, tsum_eq_single (Quotient.mk'' (1 : R₀))
    (fun δ hne ↦ absurd (huniq δ) hne)]
  exact congrArg Φ (Quotient.sound (QuotientGroup.rightRel_apply.mpr
    (by simpa using R₀.inv_mem hout)))

/-- **Bruhat Double-Coset Unfolding Theorem**: unfolds `∑' γ : R₀ \ G, Φ γ` into the identity
cell, degenerate strata, and open Bruhat cells. -/
theorem bruhat_doubleCoset_unfolding {Φ : RightCosetSpace R₀ → ℂ} (hΦ : Summable Φ) :
    ∑' γ : RightCosetSpace R₀, Φ γ =
      Φ (Quotient.mk'' (1 : G)) +
        (∑' c : {c : DoubleCoset.Quotient (R₀ : Set G) R₀ //
            bruhatStratumOf R₀ isOpen c = .degenerate}, bruhatCellOrbitalSum R₀ Φ c.1) +
        (∑' c : {c : DoubleCoset.Quotient (R₀ : Set G) R₀ //
            bruhatStratumOf R₀ isOpen c = .openCell}, bruhatCellOrbitalSum R₀ Φ c.1) := by
  have hcomp := (bruhatCosetSigmaEquiv R₀).summable_iff.mpr hΦ
  have houter : Summable (bruhatCellOrbitalSum R₀ Φ) := hcomp.sigma
  let eStrat : (Unit ⊕ {c // bruhatStratumOf R₀ isOpen c = .degenerate}) ⊕
      {c // bruhatStratumOf R₀ isOpen c = .openCell} ≃ DoubleCoset.Quotient (R₀ : Set G) R₀ :=
    Equiv.ofBijective (fun x ↦ match x with
        | Sum.inl (Sum.inl ()) => DoubleCoset.mk R₀ R₀ 1 | Sum.inl (Sum.inr c) | Sum.inr c => c.1)
      ⟨fun x y h ↦ by
        rcases x with (⟨⟩ | ⟨c₁, h₁⟩) | ⟨c₁, h₁⟩ <;> rcases y with (⟨⟩ | ⟨c₂, h₂⟩) | ⟨c₂, h₂⟩ <;>
          dsimp only at h
        all_goals (first
          | rfl
          | (cases h; rfl)
          | (rw [← h, bruhatStratumOf_identity] at h₂; cases h₂)
          | (rw [h, bruhatStratumOf_identity] at h₁; cases h₁)
          | (rw [h] at h₁; rw [h₁] at h₂; cases h₂)),
       fun c ↦ by
        cases h : bruhatStratumOf R₀ isOpen c
        · exact ⟨Sum.inl (Sum.inl ()), ((bruhatStratumOf_eq_identity_iff R₀ isOpen c).mp h).symm⟩
        · exact ⟨Sum.inl (Sum.inr ⟨c, h⟩), rfl⟩
        · exact ⟨Sum.inr ⟨c, h⟩, rfl⟩⟩
  have h1 : HasSum (fun _ : Unit ↦ bruhatCellOrbitalSum R₀ Φ (DoubleCoset.mk R₀ R₀ 1))
      (Φ (Quotient.mk'' (1 : G))) := by rw [bruhatCellOrbitalSum_identity]; exact hasSum_unique _
  have hsum : HasSum (bruhatCellOrbitalSum R₀ Φ ∘ eStrat) _ :=
    (h1.sum (houter.subtype (fun c ↦ bruhatStratumOf R₀ isOpen c = .degenerate)).hasSum).sum
      (houter.subtype (fun c ↦ bruhatStratumOf R₀ isOpen c = .openCell)).hasSum
  have hstep1 : ∑' γ : RightCosetSpace R₀, Φ γ =
      ∑' c : DoubleCoset.Quotient (R₀ : Set G) R₀, bruhatCellOrbitalSum R₀ Φ c := by
    rw [← (bruhatCosetSigmaEquiv R₀).tsum_eq Φ]; exact hcomp.tsum_sigma
  rw [hstep1]; exact (eStrat.hasSum_iff.mp hsum).tsum_eq

/-- **Bruhat Double-Coset Unfolding (Vanishing Degenerate Strata)**. -/
theorem bruhat_doubleCoset_unfolding_of_degenerate_zero {Φ : RightCosetSpace R₀ → ℂ}
    (hΦ : Summable Φ)
    (hdeg : ∀ c, bruhatStratumOf R₀ isOpen c = .degenerate → bruhatCellOrbitalSum R₀ Φ c = 0) :
    ∑' γ : RightCosetSpace R₀, Φ γ = Φ (Quotient.mk'' (1 : G)) +
        ∑' c : {c // bruhatStratumOf R₀ isOpen c = .openCell}, bruhatCellOrbitalSum R₀ Φ c.1 := by
  rw [bruhat_doubleCoset_unfolding R₀ isOpen hΦ, show (∑' c : {c //
      bruhatStratumOf R₀ isOpen c = .degenerate}, bruhatCellOrbitalSum R₀ Φ c.1) = 0 by
    convert tsum_zero with c; exact hdeg c.1 c.2, add_zero]
end BruhatUnfolding

/-! ### 3. Harish-Chandra Heights, `Ξ`-Envelopes, and Quotient Orbital Descent -/
section HeightAndXi
variable {G : Type*} [Group G]

/-- Subadditive symmetric height function `σ : G → ℝ` (modeling the Cartan log-norm). -/
@[expose] def IsSubadditiveHeight (σ : G → ℝ) : Prop :=
  (∀ g, 0 ≤ σ g) ∧ σ 1 = 0 ∧ (∀ g, σ g⁻¹ = σ g) ∧ (∀ g h, σ (g * h) ≤ σ g + σ h)

/-- Bruhat separation inequality `σ(w) ≤ σ(w * g) + σ(g)`. -/
theorem IsSubadditiveHeight.bruhat_sep {σ : G → ℝ} (hσ : IsSubadditiveHeight σ) (w g : G) :
    σ w ≤ σ (w * g) + σ g := by
  simpa [mul_inv_cancel_right, hσ.2.2.1] using hσ.2.2.2 (w * g) g⁻¹

/-- Two-sided shifted Bruhat separation `σ(w) ≤ σ(w * g * x) + σ(g * y) + σ(x) + σ(y)`. -/
theorem IsSubadditiveHeight.twoSided_bruhat_sep {σ : G → ℝ} (hσ : IsSubadditiveHeight σ)
    (w g x y : G) : σ w ≤ σ (w * g * x) + σ (g * y) + σ x + σ y := by
  linarith [hσ.bruhat_sep w g, hσ.bruhat_sep (w * g) x, hσ.bruhat_sep g y]

/-- Harish-Chandra spherical envelope profile `Ξ_{ρ, d}(t) = (1 + t)^d * exp (-ρ * t)`. -/
@[expose] noncomputable def harishChandraXi (ρ : ℝ) (d : ℕ) (t : ℝ) : ℝ :=
  (1 + t) ^ d * Real.exp (-ρ * t)

/-- Explicit Taylor-envelope constant `A(ε, d) = d! * exp ε / ε^d`. -/
@[expose] noncomputable def harishChandraConst (ε : ℝ) (d : ℕ) : ℝ :=
  (d.factorial : ℝ) * Real.exp ε / ε ^ d

/-- **Two-Sided Harish-Chandra `Ξ`-Envelope**:
`exp (-ρ * t) ≤ Ξ_{ρ, d}(t) ≤ A(ε, d) * exp (-(ρ - ε) * t)` for `t ≥ 0`, `ε > 0`. -/
theorem harishChandraXi_two_sided_bounds {ρ ε t : ℝ} (d : ℕ) (ht : 0 ≤ t) (hε : 0 < ε) :
    Real.exp (-ρ * t) ≤ harishChandraXi ρ d t ∧
      harishChandraXi ρ d t ≤ harishChandraConst ε d * Real.exp (-(ρ - ε) * t) := by
  refine ⟨?_, ?_⟩
  · unfold harishChandraXi
    simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ (by linarith : (1 : ℝ) ≤ 1 + t))
      (Real.exp_pos (-ρ * t)).le
  unfold harishChandraXi harishChandraConst
  have h1 : (1 + t) ^ d ≤ (d.factorial : ℝ) * Real.exp (ε * (1 + t)) / ε ^ d := by
    rw [le_div_iff₀ (pow_pos hε d), mul_comm ((1 + t) ^ d), ← mul_pow]
    exact ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos d))).mp
      (Real.pow_div_factorial_le_exp (ε * (1 + t)) (mul_nonneg hε.le (by linarith)) d)).trans
      (by rw [mul_comm])
  rw [mul_add, mul_one, Real.exp_add] at h1
  have h2 : (1 + t) ^ d ≤ ((d.factorial : ℝ) * Real.exp ε / ε ^ d) * Real.exp (ε * t) :=
    h1.trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-ρ * t)).le).trans_eq
    (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)

/-- Quotient height `σ_w(N_w g) = inf_{u ∈ N₀ ∩ w⁻¹ N₀ w} σ(u * g)` on `OrbitalQuotient N₀ w`. -/
@[expose] noncomputable def quotientHeight (N₀ : Subgroup G) (w : G) (σ : G → ℝ) :
    OrbitalQuotient N₀ w → ℝ :=
  Quotient.lift (fun g : G ↦ sInf {r : ℝ | ∃ u ∈ unipotentIntersection N₀ w, r = σ (u * g)})
    fun a b hab ↦ by
      have hm : b * a⁻¹ ∈ unipotentIntersection N₀ w := QuotientGroup.rightRel_apply.mp hab
      congr 1; ext r
      exact ⟨fun ⟨u, hu, hr⟩ ↦ ⟨u * (b * a⁻¹)⁻¹,
        (unipotentIntersection N₀ w).mul_mem hu ((unipotentIntersection N₀ w).inv_mem hm),
        hr ▸ by congr 1; group⟩,
        fun ⟨u, hu, hr⟩ ↦ ⟨u * (b * a⁻¹), (unipotentIntersection N₀ w).mul_mem hu hm,
          hr ▸ by congr 1; group⟩⟩

/-- Coset evaluation formula for `quotientHeight`. -/
theorem quotientHeight_mk (N₀ : Subgroup G) (w : G) (σ : G → ℝ) (g : G) :
    quotientHeight N₀ w σ (Quotient.mk'' g) =
      sInf {r : ℝ | ∃ u ∈ unipotentIntersection N₀ w, r = σ (u * g)} := rfl

/-- Nonnegativity of `quotientHeight` for any subadditive height `σ`. -/
theorem quotientHeight_nonneg {N₀ : Subgroup G} {w : G} {σ : G → ℝ}
    (hσ : IsSubadditiveHeight σ) (q : OrbitalQuotient N₀ w) : 0 ≤ quotientHeight N₀ w σ q :=
  Quotient.inductionOn' q fun _ ↦ Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ hσ.1 _

/-- Representative upper bound `quotientHeight N₀ w σ (N_w g) ≤ σ g` for every `g : G`. -/
theorem quotientHeight_le {N₀ : Subgroup G} {w : G} {σ : G → ℝ}
    (hσ : IsSubadditiveHeight σ) (g : G) : quotientHeight N₀ w σ (Quotient.mk'' g) ≤ σ g :=
  csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ hσ.1 _⟩ ⟨1, (unipotentIntersection N₀ w).one_mem, by simp⟩

/-- For the trivial unipotent subgroup `⊥ ≤ G`, `quotientHeight ⊥ w σ (mk'' g) = σ g`. -/
theorem quotientHeight_bot (w : G) (σ : G → ℝ) (g : G) :
    quotientHeight (⊥ : Subgroup G) w σ (Quotient.mk'' g) = σ g := by
  rw [quotientHeight_mk, show {r : ℝ | ∃ u ∈ unipotentIntersection (⊥ : Subgroup G) w,
      r = σ (u * g)} = {σ g} by
    ext r; simp only [mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun ⟨u, hu, hr⟩ ↦ by rw [hr, Subgroup.mem_bot.mp hu.1, one_mul],
      fun hr ↦ ⟨1, (unipotentIntersection _ _).one_mem, by simp [hr]⟩⟩, csInf_singleton]
end HeightAndXi

/-! ### 4. Unipotent Equivariance, Quotient Descent, and `nonIdentity_bruhat_orbital_decay` -/
section OrbitalDecay
variable {G : Type*} [Group G]
/-- Left-`(N₀, ψ)`-equivariance `Φ(u * g) = ψ(u) * Φ(g)` for all `u ∈ N₀`, `g ∈ G`. -/
@[expose] def IsUnipotentEquivariant (N₀ : Subgroup G) (ψ : N₀ →* ℂˣ) (Φ : G → ℂ) : Prop :=
  ∀ (u : N₀) (g : G), Φ ((u : G) * g) = (ψ u : ℂ) * Φ g

/-- Unitarity of a character `ψ : N₀ →* ℂˣ`: `‖(ψ u : ℂ)‖ = 1` for all `u ∈ N₀`. -/
@[expose] def IsUnitaryChar (N₀ : Subgroup G) (ψ : N₀ →* ℂˣ) : Prop :=
  ∀ u : N₀, ‖((ψ u : ℂˣ) : ℂ)‖ = 1

/-- Unipotent `(N₀, ψ)`-eigenvector predicate for a unitary representation `π`. -/
@[expose] def IsUnipotentEigenvec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (N₀ : Subgroup G) (ψ : N₀ →* ℂˣ) (π : G →* (E →ₗᵢ[ℂ] E)) (v : E) : Prop :=
  ∀ u : N₀, π (u : G) v = ((ψ u : ℂˣ) : ℂ) • v

private lemma unitaryChar_mul_star {N₀ : Subgroup G} {ψ : N₀ →* ℂˣ}
    (hψ : IsUnitaryChar N₀ ψ) (u : N₀) : ((ψ u : ℂˣ) : ℂ) * star ((ψ u : ℂˣ) : ℂ) = 1 := by
  have h1 := Complex.mul_conj ((ψ u : ℂˣ) : ℂ)
  rw [Complex.normSq_eq_norm_sq, hψ u] at h1; simpa using h1

private lemma unitaryChar_inv_eq_star {N₀ : Subgroup G} {ψ : N₀ →* ℂˣ}
    (hψ : IsUnitaryChar N₀ ψ) (u : N₀) : ((ψ u⁻¹ : ℂˣ) : ℂ) = star ((ψ u : ℂˣ) : ℂ) := by
  apply mul_left_cancel₀ (Units.ne_zero (ψ u))
  rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  exact (unitaryChar_mul_star hψ u).symm

/-- Matrix coefficients `g ↦ ⟪v, π g u₀⟫_ℂ` at an `(N₀, ψ)`-eigenvector `v` are equivariant. -/
theorem isUnipotentEquivariant_matrixCoeff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {N₀ : Subgroup G} {ψ : N₀ →* ℂˣ} (hψ : IsUnitaryChar N₀ ψ)
    {π : G →* (E →ₗᵢ[ℂ] E)} {v : E} (hv : IsUnipotentEigenvec N₀ ψ π v) (u₀ : E) :
    IsUnipotentEquivariant N₀ ψ (fun g ↦ ⟪v, π g u₀⟫_ℂ) := fun n g ↦ by
  dsimp only
  have hcomp : π (n : G) (π (n⁻¹ : N₀) v) = v := by
    change (π (n : G) * π (n⁻¹ : N₀)) v = v
    rw [← map_mul]; change π ((n : G) * (n : G)⁻¹) v = v; simp
  have h1 : ⟪v, π ((n : G) * g) u₀⟫_ℂ = ⟪π (n⁻¹ : N₀) v, π g u₀⟫_ℂ :=
    (by rw [hcomp, map_mul]; rfl : ⟪v, π ((n : G) * g) u₀⟫_ℂ =
      ⟪π (n : G) (π (n⁻¹ : N₀) v), π (n : G) (π g u₀)⟫_ℂ).trans ((π (n : G)).inner_map_map _ _)
  rw [h1, hv n⁻¹, unitaryChar_inv_eq_star hψ n, inner_smul_left]; simp

/-- Two-sided shifted Bruhat orbital kernel `Φ₁(w * g * x) * star (Φ₂(g * y))`. -/
@[expose] def bruhatOrbitalKernel (w x y : G) (Φ₁ Φ₂ : G → ℂ) (g : G) : ℂ :=
  Φ₁ (w * g * x) * star (Φ₂ (g * y))
section OrbitalIntegrals
variable {N₀ : Subgroup G} {ψ : N₀ →* ℂˣ} (hψ : IsUnitaryChar N₀ ψ) {w : G}
  (hrel : IsCharRelevant N₀ ψ w) {Φ₁ Φ₂ : G → ℂ} (hΦ₁ : IsUnipotentEquivariant N₀ ψ Φ₁)
  (hΦ₂ : IsUnipotentEquivariant N₀ ψ Φ₂)
include hψ hrel hΦ₁ hΦ₂
/-- **Quotient Descent Invariance**: `bruhatOrbitalKernel w x y Φ₁ Φ₂` is left-invariant under
`N₀ ∩ w⁻¹ N₀ w` for unitary `(N₀, ψ)`-equivariant `Φ₁, Φ₂` and relevant `w`. -/
theorem bruhatOrbitalKernel_left_invariant (x y : G) {u : G}
    (hu : u ∈ unipotentIntersection N₀ w) (g : G) :
    bruhatOrbitalKernel w x y Φ₁ Φ₂ (u * g) = bruhatOrbitalKernel w x y Φ₁ Φ₂ g := by
  unfold bruhatOrbitalKernel; let uN : N₀ := ⟨u, hu.1⟩; let vN : N₀ := ⟨w * u * w⁻¹, hu.2⟩
  rw [show w * (u * g) * x = (vN : G) * (w * g * x) by
      change w * (u * g) * x = (w * u * w⁻¹) * (w * g * x); group,
    show u * g * y = (uN : G) * (g * y) by change u * g * y = u * (g * y); group,
    hΦ₁ vN, hΦ₂ uN, star_mul, hrel uN hu.2]
  calc ((ψ uN : ℂˣ) : ℂ) * Φ₁ (w * g * x) * (star (Φ₂ (g * y)) * star ((ψ uN : ℂˣ) : ℂ))
      = (((ψ uN : ℂˣ) : ℂ) * star ((ψ uN : ℂˣ) : ℂ)) * (Φ₁ (w * g * x) * star (Φ₂ (g * y))) := by
          ring
    _ = _ := by rw [unitaryChar_mul_star hψ uN, one_mul]

/-- Canonically descended Bruhat orbital integrand on `(N₀ ∩ w⁻¹ N₀ w) \ G`. -/
@[expose] def bruhatOrbitalIntegrand (x y : G) : OrbitalQuotient N₀ w → ℂ :=
  Quotient.lift (bruhatOrbitalKernel w x y Φ₁ Φ₂) fun a b hab ↦ by
    have hcalc : b = (b * a⁻¹) * a := by group
    conv_rhs => rw [hcalc]
    exact (bruhatOrbitalKernel_left_invariant hψ hrel hΦ₁ hΦ₂ x y
      (QuotientGroup.rightRel_apply.mp hab) a).symm

/-- Coset evaluation formula for `bruhatOrbitalIntegrand`. -/
@[simp] theorem bruhatOrbitalIntegrand_mk (x y g : G) :
    bruhatOrbitalIntegrand hψ hrel hΦ₁ hΦ₂ x y (Quotient.mk'' g) =
      bruhatOrbitalKernel w x y Φ₁ Φ₂ g := rfl

/-- Non-identity Bruhat orbital integral over `(N₀ ∩ w⁻¹ N₀ w) \ G` against `μ_w`. -/
@[expose] noncomputable def bruhatOrbitalIntegral [MeasurableSpace (OrbitalQuotient N₀ w)]
    (μ_w : Measure (OrbitalQuotient N₀ w)) (x y : G) : ℂ :=
  ∫ q : OrbitalQuotient N₀ w, bruhatOrbitalIntegrand hψ hrel hΦ₁ hΦ₂ x y q ∂μ_w

/-- Unfolding formula for `bruhatOrbitalIntegral` as a Bochner integral. -/
theorem bruhatOrbitalIntegral_eq_integral [MeasurableSpace (OrbitalQuotient N₀ w)]
    (μ_w : Measure (OrbitalQuotient N₀ w)) (x y : G) :
    bruhatOrbitalIntegral hψ hrel hΦ₁ hΦ₂ μ_w x y =
      ∫ q : OrbitalQuotient N₀ w, bruhatOrbitalIntegrand hψ hrel hΦ₁ hΦ₂ x y q ∂μ_w := rfl
end OrbitalIntegrals
/-- Harish-Chandra pointwise decay predicate `‖Φ g‖ ≤ C * Ξ_{ρ, d}(σ g)` with `C ≥ 0`, `ρ > 0`. -/
@[expose] def HasHarishChandraDecay (σ : G → ℝ) (C ρ : ℝ) (d : ℕ) (Φ : G → ℂ) : Prop :=
  0 ≤ C ∧ 0 < ρ ∧ ∀ g : G, ‖Φ g‖ ≤ C * harishChandraXi ρ d (σ g)

private lemma norm_bruhatOrbitalKernel_le_exp {σ : G → ℝ} (hσ : IsSubadditiveHeight σ)
    {C₁ C₂ ρ₁ ρ₂ ε₁ ε₂ : ℝ} {d₁ d₂ : ℕ} {Φ₁ Φ₂ : G → ℂ}
    (hHC₁ : HasHarishChandraDecay σ C₁ ρ₁ d₁ Φ₁) (hHC₂ : HasHarishChandraDecay σ C₂ ρ₂ d₂ Φ₂)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (w g x y : G) :
    ‖bruhatOrbitalKernel w x y Φ₁ Φ₂ g‖ ≤
      C₁ * C₂ * harishChandraConst ε₁ d₁ * harishChandraConst ε₂ d₂ *
        Real.exp (-(ρ₁ - ε₁) * σ (w * g * x) + -(ρ₂ - ε₂) * σ (g * y)) := by
  unfold bruhatOrbitalKernel; rw [norm_mul, norm_star, Real.exp_add]
  have hb₁ := (hHC₁.2.2 (w * g * x)).trans
    (mul_le_mul_of_nonneg_left (harishChandraXi_two_sided_bounds d₁ (hσ.1 _) hε₁).2 hHC₁.1)
  have hb₂ := (hHC₂.2.2 (g * y)).trans
    (mul_le_mul_of_nonneg_left (harishChandraXi_two_sided_bounds d₂ (hσ.1 _) hε₂).2 hHC₂.1)
  linarith [mul_le_mul hb₁ hb₂ (norm_nonneg _) (by
    have := hHC₁.1; unfold harishChandraConst; positivity)]
section DecayTheorems
variable {N₀ : Subgroup G} {ψ : N₀ →* ℂˣ} {w : G} {Φ₁ Φ₂ : G → ℂ} {σ : G → ℝ}
  {C₁ C₂ ρ₁ ρ₂ ε₁ ε₂ α : ℝ} {d₁ d₂ : ℕ}
  (hψ : IsUnitaryChar N₀ ψ) (hrel : IsCharRelevant N₀ ψ w)
  (hΦ₁ : IsUnipotentEquivariant N₀ ψ Φ₁) (hΦ₂ : IsUnipotentEquivariant N₀ ψ Φ₂)
/-- **Pointwise Quotient Harish-Chandra Decay Bound** on `(N₀ ∩ w⁻¹ N₀ w) \ G`. -/
theorem bruhatOrbitalIntegrand_norm_bound (hσ : IsSubadditiveHeight σ)
    (hHC₁ : HasHarishChandraDecay σ C₁ ρ₁ d₁ Φ₁) (hHC₂ : HasHarishChandraDecay σ C₂ ρ₂ d₂ Φ₂)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hα0 : 0 < α) (hα1 : α ≤ ρ₁ - ε₁) (hα2 : α < ρ₂ - ε₂)
    (x y : G) (q : OrbitalQuotient N₀ w) :
    ‖bruhatOrbitalIntegrand hψ hrel hΦ₁ hΦ₂ x y q‖ ≤
      C₁ * C₂ * harishChandraConst ε₁ d₁ * harishChandraConst ε₂ d₂ *
        Real.exp (-α * σ w) * Real.exp (α * σ x + (ρ₂ - ε₂) * σ y) *
        Real.exp (-((ρ₂ - ε₂) - α) * quotientHeight N₀ w σ q) := by
  refine Quotient.inductionOn' q fun g ↦ ?_
  have hexp : -(ρ₁ - ε₁) * σ (w * g * x) + -(ρ₂ - ε₂) * σ (g * y) ≤
      -α * σ w + (α * σ x + (ρ₂ - ε₂) * σ y) +
        -((ρ₂ - ε₂) - α) * quotientHeight N₀ w σ (Quotient.mk'' g) := by
    have h0 : 0 ≤ ((ρ₁ - ε₁) - α) * σ (w * g * x) := mul_nonneg (by linarith) (hσ.1 _)
    have h1 := mul_le_mul_of_nonneg_left (hσ.twoSided_bruhat_sep w g x y) hα0.le
    have h2 := mul_le_mul_of_nonneg_left (by linarith [hσ.bruhat_sep g y] : σ g - σ y ≤ σ (g * y))
      (by linarith : 0 ≤ (ρ₂ - ε₂) - α)
    have h3 := mul_le_mul_of_nonneg_left (quotientHeight_le (N₀ := N₀) (w := w) hσ g)
      (by linarith : 0 ≤ (ρ₂ - ε₂) - α)
    linarith
  exact (norm_bruhatOrbitalKernel_le_exp hσ hHC₁ hHC₂ hε₁ hε₂ w g x y).trans
    ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by
      have := hHC₁.1; have := hHC₂.1; unfold harishChandraConst; positivity)).trans_eq
      (by rw [Real.exp_add, Real.exp_add]; ring))

/-- **Non-Identity Bruhat Orbital Decay Theorem**: integrability, two-sided Harish-Chandra decay
bounds, and strict exponential suppression `exp (-α * σ w) < 1` over `(N₀ ∩ w⁻¹ N₀ w) \ G`. -/
theorem nonIdentity_bruhat_orbital_decay (hσ : IsSubadditiveHeight σ) (hw_pos : 0 < σ w)
    (hHC₁ : HasHarishChandraDecay σ C₁ ρ₁ d₁ Φ₁) (hHC₂ : HasHarishChandraDecay σ C₂ ρ₂ d₂ Φ₂)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hα0 : 0 < α) (hα1 : α ≤ ρ₁ - ε₁) (hα2 : α < ρ₂ - ε₂)
    [MeasurableSpace (OrbitalQuotient N₀ w)] (μ_w : Measure (OrbitalQuotient N₀ w)) (x y : G)
    (hmeas : AEStronglyMeasurable (bruhatOrbitalIntegrand hψ hrel hΦ₁ hΦ₂ x y) μ_w)
    (hvol : Integrable (fun q ↦ Real.exp (-((ρ₂ - ε₂) - α) * quotientHeight N₀ w σ q)) μ_w) :
    Integrable (bruhatOrbitalIntegrand hψ hrel hΦ₁ hΦ₂ x y) μ_w ∧
      ‖bruhatOrbitalIntegral hψ hrel hΦ₁ hΦ₂ μ_w x y‖ ≤
        C₁ * C₂ * harishChandraConst ε₁ d₁ * harishChandraConst ε₂ d₂ *
          Real.exp (-α * σ w) * Real.exp (α * σ x + (ρ₂ - ε₂) * σ y) *
          ∫ q, Real.exp (-((ρ₂ - ε₂) - α) * quotientHeight N₀ w σ q) ∂μ_w ∧
      Real.exp (-α * σ w) < 1 := by
  let K : ℝ := C₁ * C₂ * harishChandraConst ε₁ d₁ * harishChandraConst ε₂ d₂ *
    Real.exp (-α * σ w) * Real.exp (α * σ x + (ρ₂ - ε₂) * σ y)
  have hb := bruhatOrbitalIntegrand_norm_bound hψ hrel hΦ₁ hΦ₂ hσ hHC₁ hHC₂ hε₁ hε₂ hα0 hα1 hα2 x y
  have hint := (hvol.const_mul K).mono' hmeas (Filter.Eventually.of_forall hb)
  refine ⟨hint, (norm_integral_le_integral_norm _).trans
    ((integral_mono hint.norm (hvol.const_mul K) hb).trans_eq (integral_const_mul K _)),
    Real.exp_lt_one_iff.mpr (by nlinarith)⟩

/-- **Unitary Matrix-Coefficient Specialization of `nonIdentity_bruhat_orbital_decay`**. -/
theorem nonIdentity_bruhat_orbital_decay_matrixCoeff
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] {π₁ : G →* (E₁ →ₗᵢ[ℂ] E₁)}
    {π₂ : G →* (E₂ →ₗᵢ[ℂ] E₂)} {v₁ : E₁} {v₂ : E₂} (hv₁ : IsUnipotentEigenvec N₀ ψ π₁ v₁)
    (hv₂ : IsUnipotentEigenvec N₀ ψ π₂ v₂) (u₁ : E₁) (u₂ : E₂) (hσ : IsSubadditiveHeight σ)
    (hw_pos : 0 < σ w) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hmc₁ : ∀ g : G, ‖⟪v₁, π₁ g u₁⟫_ℂ‖ ≤ c₁ * ‖v₁‖ * ‖u₁‖ * harishChandraXi ρ₁ d₁ (σ g))
    (hmc₂ : ∀ g : G, ‖⟪v₂, π₂ g u₂⟫_ℂ‖ ≤ c₂ * ‖v₂‖ * ‖u₂‖ * harishChandraXi ρ₂ d₂ (σ g))
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hα0 : 0 < α) (hα1 : α ≤ ρ₁ - ε₁) (hα2 : α < ρ₂ - ε₂)
    [MeasurableSpace (OrbitalQuotient N₀ w)] (μ_w : Measure (OrbitalQuotient N₀ w)) (x y : G)
    (hmeas : AEStronglyMeasurable (bruhatOrbitalIntegrand hψ hrel
      (isUnipotentEquivariant_matrixCoeff hψ hv₁ u₁) (isUnipotentEquivariant_matrixCoeff hψ hv₂ u₂)
      x y) μ_w)
    (hvol : Integrable (fun q ↦ Real.exp (-((ρ₂ - ε₂) - α) * quotientHeight N₀ w σ q)) μ_w) :
    Integrable (bruhatOrbitalIntegrand hψ hrel (isUnipotentEquivariant_matrixCoeff hψ hv₁ u₁)
        (isUnipotentEquivariant_matrixCoeff hψ hv₂ u₂) x y) μ_w ∧
      ‖bruhatOrbitalIntegral hψ hrel (isUnipotentEquivariant_matrixCoeff hψ hv₁ u₁)
        (isUnipotentEquivariant_matrixCoeff hψ hv₂ u₂) μ_w x y‖ ≤
        (c₁ * ‖v₁‖ * ‖u₁‖) * (c₂ * ‖v₂‖ * ‖u₂‖) * harishChandraConst ε₁ d₁ *
          harishChandraConst ε₂ d₂ * Real.exp (-α * σ w) * Real.exp (α * σ x + (ρ₂ - ε₂) * σ y) *
          ∫ q, Real.exp (-((ρ₂ - ε₂) - α) * quotientHeight N₀ w σ q) ∂μ_w ∧
      Real.exp (-α * σ w) < 1 :=
  nonIdentity_bruhat_orbital_decay hψ hrel (isUnipotentEquivariant_matrixCoeff hψ hv₁ u₁)
    (isUnipotentEquivariant_matrixCoeff hψ hv₂ u₂) hσ hw_pos ⟨by positivity, hρ₁, hmc₁⟩
    ⟨by positivity, hρ₂, hmc₂⟩ hε₁ hε₂ hα0 hα1 hα2 μ_w x y hmeas hvol

/-- **Two-Sided Lower and Upper Exponential Envelope** on `(N₀ ∩ w⁻¹ N₀ w) \ G`, directly via
`quotientHeight N₀ w σ` (valid for bounded or unbounded stabilizers) with `exp (-α * σ w) < 1`. -/
theorem nonIdentity_bruhat_orbital_twoSided_envelope (hσ : IsSubadditiveHeight σ) (hw_pos : 0 < σ w)
    {c_low ρ_up : ℝ} (hHC₁ : HasHarishChandraDecay σ C₁ ρ₁ d₁ Φ₁)
    (hHC₂ : HasHarishChandraDecay σ C₂ ρ₂ d₂ Φ₂) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hα0 : 0 < α)
    (hα1 : α ≤ ρ₁ - ε₁) (hα2 : α < ρ₂ - ε₂) (hclow : 0 ≤ c_low) (hρup : 0 < ρ_up)
    (hlower : ∀ g : G, c_low * Real.exp (-ρ_up * (σ (w * g) + σ g)) ≤
      (Φ₁ (w * g) * star (Φ₂ g)).re)
    [MeasurableSpace (OrbitalQuotient N₀ w)] (μ_w : Measure (OrbitalQuotient N₀ w))
    (hmeas : AEStronglyMeasurable (bruhatOrbitalIntegrand hψ hrel hΦ₁ hΦ₂ 1 1) μ_w)
    (hvol : Integrable (fun q ↦ Real.exp (-((ρ₂ - ε₂) - α) * quotientHeight N₀ w σ q)) μ_w)
    (hvol_low : Integrable (fun q ↦ Real.exp (-(2 * ρ_up) * quotientHeight N₀ w σ q)) μ_w) :
    c_low * Real.exp (-ρ_up * σ w) *
        ∫ q, Real.exp (-(2 * ρ_up) * quotientHeight N₀ w σ q) ∂μ_w ≤
      (bruhatOrbitalIntegral hψ hrel hΦ₁ hΦ₂ μ_w 1 1).re ∧
      (bruhatOrbitalIntegral hψ hrel hΦ₁ hΦ₂ μ_w 1 1).re ≤
        ‖bruhatOrbitalIntegral hψ hrel hΦ₁ hΦ₂ μ_w 1 1‖ ∧
      ‖bruhatOrbitalIntegral hψ hrel hΦ₁ hΦ₂ μ_w 1 1‖ ≤
        C₁ * C₂ * harishChandraConst ε₁ d₁ * harishChandraConst ε₂ d₂ * Real.exp (-α * σ w) *
          ∫ q, Real.exp (-((ρ₂ - ε₂) - α) * quotientHeight N₀ w σ q) ∂μ_w ∧
      Real.exp (-α * σ w) < 1 := by
  have hmain := nonIdentity_bruhat_orbital_decay hψ hrel hΦ₁ hΦ₂ hσ hw_pos hHC₁ hHC₂
    hε₁ hε₂ hα0 hα1 hα2 μ_w 1 1 hmeas hvol
  refine ⟨?_, Complex.re_le_norm _, by
    have h1 := hmain.2.1; rwa [hσ.2.1, mul_zero, mul_zero, add_zero, Real.exp_zero, mul_one] at h1,
    hmain.2.2⟩
  rw [bruhatOrbitalIntegral_eq_integral]
  change _ ≤ RCLike.re (∫ q, bruhatOrbitalIntegrand hψ hrel hΦ₁ hΦ₂ 1 1 q ∂μ_w)
  rw [← integral_re hmain.1, ← integral_const_mul]
  refine integral_mono (hvol_low.const_mul _) (Complex.reCLM.integrable_comp hmain.1)
    fun q ↦ Quotient.inductionOn' q fun g ↦ ?_
  rw [bruhatOrbitalIntegrand_mk, quotientHeight_mk]
  let S : Set ℝ := {r : ℝ | ∃ u ∈ unipotentIntersection N₀ w, r = σ (u * g)}
  let A : ℝ := c_low * Real.exp (-ρ_up * σ w); let M : ℝ := (bruhatOrbitalKernel w 1 1 Φ₁ Φ₂ g).re
  have hu_le : ∀ u ∈ unipotentIntersection N₀ w, A * Real.exp (-(2 * ρ_up) * σ (u * g)) ≤ M :=
    fun u hu ↦ by
      change c_low * Real.exp (-ρ_up * σ w) * Real.exp (-(2 * ρ_up) * σ (u * g)) ≤
        (bruhatOrbitalKernel w 1 1 Φ₁ Φ₂ g).re
      rw [← bruhatOrbitalKernel_left_invariant hψ hrel hΦ₁ hΦ₂ 1 1 hu g, bruhatOrbitalKernel,
        mul_one, mul_one, mul_assoc, ← Real.exp_add]
      exact (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [hσ.2.2.2 w (u * g)])) hclow).trans (hlower (u * g))
  change A * Real.exp (-(2 * ρ_up) * sInf S) ≤ M; by_contra hlt; push Not at hlt
  have hA : 0 < A := by
    rcases hclow.eq_or_lt with rfl | hpos
    · exfalso; have := hu_le 1 (unipotentIntersection N₀ w).one_mem; simp [A] at this hlt; linarith
    · exact mul_pos hpos (Real.exp_pos _)
  have hM : 0 < M :=
    (mul_pos hA (Real.exp_pos _)).trans_le (hu_le 1 (unipotentIntersection _ _).one_mem)
  have hlog : Real.log (M / A) < -(2 * ρ_up) * sInf S := by
    rw [← Real.log_exp (-(2 * ρ_up) * sInf S)]
    exact Real.log_lt_log (div_pos hM hA) ((div_lt_iff₀' hA).mpr hlt)
  obtain ⟨_, ⟨u, hu, rfl⟩, hult⟩ := exists_lt_of_csInf_lt
    (⟨σ g, 1, (unipotentIntersection N₀ w).one_mem, by simp⟩ : S.Nonempty)
    ((lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ρ_up)).mpr (by linarith) :
      sInf S < -Real.log (M / A) / (2 * ρ_up))
  exact not_le_of_gt ((div_lt_iff₀' hA).mp (Real.exp_log (div_pos hM hA) ▸ Real.exp_lt_exp.mpr
    (by linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ρ_up)).mp hult]))) (hu_le u hu)
end DecayTheorems
end OrbitalDecay

/-! ### 5. Concrete Unitary Realizations and Ground Evaluations -/
section ConcreteUnitaryTwo
/-- Corank-`1` unitary Bessel subgroup `R₀ = im(diagBesselUnitaryEmbed) ≤ U(2)`. -/
@[expose] noncomputable def unitaryTwoBesselSubgroup :
    Subgroup (Matrix.unitaryGroup (Fin 2) ℂ) := _root_.GlobalBessel.diagBesselUnitaryEmbed.range

/-- Degenerate non-identity diagonal element `diag(1, -1) ∈ U(2)`. -/
@[expose] noncomputable def unitaryTwoDegenerateElem : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.diagonal ![(1 : ℂ), (-1 : ℂ)], by
    rw [Matrix.diagonal_mem_unitary, Unitary.mem_iff]
    have h : star ![(1 : ℂ), (-1 : ℂ)] * ![(1 : ℂ), (-1 : ℂ)] = 1 :=
      funext fun i ↦ by fin_cases i <;> simp
    exact ⟨h, mul_comm (star ![(1 : ℂ), (-1 : ℂ)]) _ ▸ h⟩⟩

/-- Open-cell Bruhat Weyl involution `w₀ = [[0, 1], [1, 0]] ∈ U(2)`. -/
@[expose] noncomputable def unitaryTwoWeylSwap : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℂ) else 1, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

private lemma re_mul_star_eq_normSq (z : ℂ) : (z * star z).re = Complex.normSq z := by
  rw [Complex.star_def, Complex.mul_conj]; simp

/-- Exact characterization `g ∈ unitaryTwoBesselSubgroup ↔ g 1 1 = 1` in `U(2)`. -/
theorem mem_unitaryTwoBesselSubgroup_iff (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    g ∈ unitaryTwoBesselSubgroup ↔ (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := by
  refine ⟨fun ⟨u, hu⟩ ↦ by subst hu; change Matrix.diagonal ![(u : ℂ), 1] 1 1 = 1; simp,
    fun h11 ↦ ?_⟩
  have h01 : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
    have h := congrArg Complex.re (congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff'.mp g.2) 1) 1)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, h11, star_one, mul_one,
      Matrix.one_apply_eq, Complex.add_re, Complex.one_re, mul_comm (star _),
      re_mul_star_eq_normSq] at h; exact Complex.normSq_eq_zero.mp (by linarith)
  have h10 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
    have h := congrArg Complex.re (congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff.mp g.2) 1) 1)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, h11, star_one, mul_one,
      Matrix.one_apply_eq, Complex.add_re, Complex.one_re, re_mul_star_eq_normSq] at h
    exact Complex.normSq_eq_zero.mp (by linarith)
  have h00 : ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ = 1 := by
    have h := congrArg Complex.re (congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff.mp g.2) 0) 0)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, h01, zero_mul, add_zero,
      Matrix.one_apply_eq, re_mul_star_eq_normSq, Complex.one_re, Complex.normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0)]
  exact ⟨⟨(g : Matrix (Fin 2) (Fin 2) ℂ) 0 0, mem_sphere_zero_iff_norm.mpr h00⟩, by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [_root_.GlobalBessel.diagBesselUnitaryEmbed, h01, h10, h11]⟩

/-- **Three-Stratum Bruhat Classification in `U(2)`** (`0`-binder): `1`, `diag(1, -1)`, and `w₀`
occupy all three strata with stabilizers `R₀`, `R₀`, and `⊥`. -/
theorem unitaryTwo_bruhat_tripartition :
    let R₀ : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ) := unitaryTwoBesselSubgroup
    let isOpen : DoubleCoset.Quotient (R₀ : Set (Matrix.unitaryGroup (Fin 2) ℂ)) R₀ → Prop :=
      fun c ↦ (c.out : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0
    bruhatStratumOf R₀ isOpen (DoubleCoset.mk R₀ R₀ 1) = .identity ∧
      bruhatStratumOf R₀ isOpen (DoubleCoset.mk R₀ R₀ unitaryTwoDegenerateElem) = .degenerate ∧
      bruhatStratumOf R₀ isOpen (DoubleCoset.mk R₀ R₀ unitaryTwoWeylSwap) = .openCell ∧
      besselStabilizer R₀ 1 = R₀ ∧ besselStabilizer R₀ unitaryTwoDegenerateElem = R₀ ∧
      besselStabilizer R₀ unitaryTwoWeylSwap = ⊥ := by
  intro R₀ isOpen
  have h10_bi : ∀ g₁ g₂ : Matrix.unitaryGroup (Fin 2) ℂ,
      DoubleCoset.mk R₀ R₀ g₁ = DoubleCoset.mk R₀ R₀ g₂ →
        ((g₁ : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 ↔ (g₂ : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0) := by
    rintro g₁ g₂ heq; rcases DoubleCoset.eq.mp heq with ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
    change (g₁ : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 ↔
      (Matrix.diagonal ![(u : ℂ), 1] * (g₁ : Matrix (Fin 2) (Fin 2) ℂ) *
        Matrix.diagonal ![(v : ℂ), 1]) 1 0 = 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Fin.isValue, one_ne_zero,
      ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add, one_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact ⟨fun h ↦ by simp [h], fun h ↦ (mul_eq_zero.mp h).resolve_right (Circle.coe_ne_zero v)⟩
  have hinv_d : unitaryTwoDegenerateElem⁻¹ = unitaryTwoDegenerateElem :=
    inv_eq_of_mul_eq_one_right (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [unitaryTwoDegenerateElem])
  have hinv_w : unitaryTwoWeylSwap⁻¹ = unitaryTwoWeylSwap :=
    inv_eq_of_mul_eq_one_right (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [unitaryTwoWeylSwap, Matrix.mul_apply, Fin.sum_univ_two])
  refine ⟨bruhatStratumOf_identity R₀ isOpen,
    (bruhatStratumOf_eq_degenerate_iff R₀ isOpen _).mpr ⟨fun h ↦ by
      rcases DoubleCoset.eq.mp h with ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, h1⟩
      have h11 := congr_fun (congr_fun (congrArg Subtype.val h1) 1) 1
      simp only [Submonoid.coe_one, Submonoid.coe_mul, _root_.GlobalBessel.diagBesselUnitaryEmbed,
        unitaryTwoDegenerateElem, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.one_apply_eq,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Fin.isValue, one_ne_zero,
        ↓reduceIte, zero_mul, zero_add, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h11
      norm_num at h11, by
      dsimp only [isOpen]; push Not; rw [h10_bi _ _ (DoubleCoset.out_eq' _)]
      change Matrix.diagonal ![(1 : ℂ), (-1 : ℂ)] 1 0 = 0; simp⟩,
    (bruhatStratumOf_eq_openCell_iff R₀ isOpen _).mpr ⟨fun h ↦ by
      have h0 := (h10_bi _ _ h).mpr (by simp)
      change (if (1 : Fin 2) = 0 then (0 : ℂ) else 1) = 0 at h0; norm_num at h0, fun h0 ↦ by
      have h1 := (h10_bi _ _ (DoubleCoset.out_eq' _)).mp h0
      change (if (1 : Fin 2) = 0 then (0 : ℂ) else 1) = 0 at h1; norm_num at h1⟩,
    besselStabilizer_one R₀, by
      ext g; simp only [mem_besselStabilizer_iff, and_iff_left_iff_imp]; rintro ⟨u, rfl⟩
      rw [mem_unitaryTwoBesselSubgroup_iff, hinv_d]
      simp [unitaryTwoDegenerateElem, _root_.GlobalBessel.diagBesselUnitaryEmbed], by
      rw [eq_bot_iff]; rintro g ⟨⟨u, rfl⟩, hw⟩
      change _ ∈ conjSubgroup unitaryTwoWeylSwap R₀ at hw
      rw [mem_conjSubgroup_iff, mem_unitaryTwoBesselSubgroup_iff, hinv_w] at hw
      have hu : u = 1 := Circle.ext (by
        simpa [unitaryTwoWeylSwap, _root_.GlobalBessel.diagBesselUnitaryEmbed,
          Matrix.mul_apply, Fin.sum_univ_two] using hw)
      rw [hu, map_one]; exact Subgroup.one_mem ⊥⟩
end ConcreteUnitaryTwo

section SplitUnitaryGroup
/-- Anti-diagonal Hermitian form `J = [[0, 1], [1, 0]]` defining `U(1, 1)(ℂ)`. -/
@[expose] def splitUnitaryForm : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1

/-- Split indefinite unitary group `U(1, 1)(ℂ) = {g ∈ GL₂(ℂ) | gᴴ J g = J}`. -/
@[expose] def splitUnitaryGroup : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℂ) where
  carrier := {g | g.1ᴴ * splitUnitaryForm * g.1 = splitUnitaryForm}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change (a.1 * b.1)ᴴ * splitUnitaryForm * (a.1 * b.1) = splitUnitaryForm
    rw [Matrix.conjTranspose_mul, show b.1ᴴ * a.1ᴴ * splitUnitaryForm * (a.1 * b.1) =
      b.1ᴴ * (a.1ᴴ * splitUnitaryForm * a.1) * b.1 by simp only [Matrix.mul_assoc], ha, hb]
  inv_mem' {a} ha := by
    change a.invᴴ * splitUnitaryForm * a.inv = splitUnitaryForm
    have h1 : a.invᴴ * (a.1ᴴ * splitUnitaryForm * a.1) * a.inv =
        (a.1 * a.inv)ᴴ * splitUnitaryForm * (a.1 * a.inv) := by
      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [ha] at h1; rw [h1, a.val_inv]; simp

/-- Upper unipotent subgroup embedding `t ↦ [[1, i t], [0, 1]]` into `U(1, 1)(ℂ)`. -/
@[expose] def splitUnitaryUnipHom : Multiplicative ℝ →* splitUnitaryGroup where
  toFun t :=
    ⟨{ val := !![1, (t.toAdd : ℂ) * Complex.I; 0, 1], inv := !![1, -(t.toAdd : ℂ) * Complex.I; 0, 1]
       val_inv := by ext i j; fin_cases i <;> fin_cases j <;>
         simp [Matrix.mul_apply, Fin.sum_univ_two]
       inv_val := by ext i j; fin_cases i <;> fin_cases j <;>
         simp [Matrix.mul_apply, Fin.sum_univ_two] },
      by change (!![1, (t.toAdd : ℂ) * Complex.I; 0, 1])ᴴ * splitUnitaryForm *
           !![1, (t.toAdd : ℂ) * Complex.I; 0, 1] = splitUnitaryForm
         ext i j; fin_cases i <;> fin_cases j <;>
           simp [splitUnitaryForm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]⟩
  map_one' := Subtype.ext (Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp))
  map_mul' s t := Subtype.ext (Units.ext (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, add_mul, add_comm]))

/-- Explicit matrix formula for `splitUnitaryUnipHom`. -/
@[simp] theorem coe_splitUnitaryUnipHom (t : Multiplicative ℝ) :
    (splitUnitaryUnipHom t).1.1 = !![1, (t.toAdd : ℂ) * Complex.I; 0, 1] := rfl

/-- Unipotent radical `N₀ = {[[1, i t], [0, 1]] : t ∈ ℝ} ≤ U(1, 1)(ℂ)`. -/
@[expose] def splitUnitaryUnipSubgroup : Subgroup splitUnitaryGroup := splitUnitaryUnipHom.range

/-- Bruhat Weyl involution `w₀ = [[0, 1], [1, 0]] ∈ U(1, 1)(ℂ)`. -/
@[expose] def splitUnitaryWeylElem : splitUnitaryGroup :=
  ⟨{ val := splitUnitaryForm, inv := splitUnitaryForm
     val_inv := by ext i j; fin_cases i <;> fin_cases j <;>
       simp [splitUnitaryForm, Matrix.mul_apply, Fin.sum_univ_two]
     inv_val := by ext i j; fin_cases i <;> fin_cases j <;>
       simp [splitUnitaryForm, Matrix.mul_apply, Fin.sum_univ_two] }, by
    change splitUnitaryFormᴴ * splitUnitaryForm * splitUnitaryForm = splitUnitaryForm
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [splitUnitaryForm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]⟩

/-- Real split diagonal torus element `a_λ = diag(λ, λ⁻¹) ∈ U(1, 1)(ℂ)`. -/
@[expose] noncomputable def splitUnitaryDiagElem (lam : ℝ) (hlam : lam ≠ 0) : splitUnitaryGroup :=
  ⟨{ val := Matrix.diagonal ![(lam : ℂ), ((lam⁻¹ : ℝ) : ℂ)]
     inv := Matrix.diagonal ![((lam⁻¹ : ℝ) : ℂ), (lam : ℂ)]
     val_inv := by ext i j; fin_cases i <;> fin_cases j <;>
       simp [Matrix.mul_apply, Fin.sum_univ_two, hlam]
     inv_val := by ext i j; fin_cases i <;> fin_cases j <;>
       simp [Matrix.mul_apply, Fin.sum_univ_two, hlam] },
    by change (Matrix.diagonal ![(lam : ℂ), ((lam⁻¹ : ℝ) : ℂ)])ᴴ * splitUnitaryForm *
         Matrix.diagonal ![(lam : ℂ), ((lam⁻¹ : ℝ) : ℂ)] = splitUnitaryForm
       ext i j; fin_cases i <;> fin_cases j <;>
         simp [splitUnitaryForm, Matrix.mul_apply, Fin.sum_univ_two, hlam]⟩

/-- Standard unitary additive character `n(t) ↦ exp (i * t)` on `splitUnitaryUnipSubgroup`. -/
@[expose] noncomputable def splitUnitaryUnipChar : splitUnitaryUnipSubgroup →* ℂˣ where
  toFun u :=
    { val := Complex.exp (u.1.1.1 0 1), inv := Complex.exp (-(u.1.1.1 0 1))
      val_inv := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      inv_val := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero] }
  map_one' := Units.ext (by change Complex.exp ((1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1) = 1; simp)
  map_mul' a b := Units.ext (by
    rcases a.2 with ⟨sa, hsa⟩; rcases b.2 with ⟨sb, hsb⟩
    change Complex.exp ((a.1.1.1 * b.1.1.1) 0 1) =
      Complex.exp (a.1.1.1 0 1) * Complex.exp (b.1.1.1 0 1)
    rw [← hsa, ← hsb, coe_splitUnitaryUnipHom, coe_splitUnitaryUnipHom]
    simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.exp_add, add_comm])

/-- Evaluation formula for `splitUnitaryUnipChar`. -/
@[simp] theorem splitUnitaryUnipChar_apply (u : splitUnitaryUnipSubgroup) :
    ((splitUnitaryUnipChar u : ℂˣ) : ℂ) = Complex.exp (u.1.1.1 0 1) := rfl

/-- **Open Bruhat Cell Trivial Unipotent Intersection in `U(1, 1)(ℂ)`** (`0`-binder). -/
theorem splitUnitary_unipotentIntersection_weyl_eq_bot :
    unipotentIntersection splitUnitaryUnipSubgroup splitUnitaryWeylElem = ⊥ := by
  rw [eq_bot_iff]; rintro g ⟨⟨t, rfl⟩, ⟨s, hs⟩⟩
  have h10 := congr_fun (congr_fun (congrArg (fun x : splitUnitaryGroup ↦ x.1.1) hs) 1) 0
  rw [coe_splitUnitaryUnipHom s, show (splitUnitaryWeylElem * splitUnitaryUnipHom t *
    splitUnitaryWeylElem⁻¹).1.1 = splitUnitaryForm * !![1, (t.toAdd : ℂ) * Complex.I; 0, 1] *
      splitUnitaryForm from rfl] at h10
  simp only [splitUnitaryForm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, one_ne_zero, ↓reduceIte,
    zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one] at h10
  have ht1 : t = 1 := Multiplicative.toAdd.injective (by
    simpa using Complex.ofReal_eq_zero.mp
      ((mul_eq_zero.mp h10.symm).resolve_right Complex.I_ne_zero))
  rw [ht1, map_one]; exact Subgroup.one_mem ⊥

/-- Diagonal torus elements `a_λ ∈ U(1, 1)(ℂ)` normalize `N₀` with `a_λ n(t) a_λ⁻¹ = n(λ² t)`. -/
theorem splitUnitary_unipotentIntersection_diag_eq_self (lam : ℝ) (hlam : lam ≠ 0) :
    unipotentIntersection splitUnitaryUnipSubgroup (splitUnitaryDiagElem lam hlam) =
      splitUnitaryUnipSubgroup ∧
      ∀ t : ℝ, splitUnitaryDiagElem lam hlam * splitUnitaryUnipHom (Multiplicative.ofAdd t) *
        (splitUnitaryDiagElem lam hlam)⁻¹ =
        splitUnitaryUnipHom (Multiplicative.ofAdd (lam ^ 2 * t)) := by
  have hconj : ∀ t : ℝ, splitUnitaryDiagElem lam hlam *
      splitUnitaryUnipHom (Multiplicative.ofAdd t) * (splitUnitaryDiagElem lam hlam)⁻¹ =
      splitUnitaryUnipHom (Multiplicative.ofAdd (lam ^ 2 * t)) := fun t ↦ by
    refine Subtype.ext (Units.ext ?_)
    change Matrix.diagonal ![(lam : ℂ), ((lam⁻¹ : ℝ) : ℂ)] * !![1, (t : ℂ) * Complex.I; 0, 1] *
      Matrix.diagonal ![((lam⁻¹ : ℝ) : ℂ), (lam : ℂ)] =
      !![1, ((lam ^ 2 * t : ℝ) : ℂ) * Complex.I; 0, 1]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hlam, sq, mul_assoc, mul_left_comm, mul_comm]
  refine ⟨?_, hconj⟩
  ext g; simp only [mem_unipotentIntersection_iff, and_iff_left_iff_imp]
  rintro ⟨t, rfl⟩; exact ⟨Multiplicative.ofAdd (lam ^ 2 * t.toAdd), (hconj t.toAdd).symm⟩

private lemma exp_four_thirds_pi_I :
    Complex.exp (((2 ^ 2 * (Real.pi / 3) : ℝ) : ℂ) * Complex.I) =
      -Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
  rw [show (((2 ^ 2 * (Real.pi / 3) : ℝ) : ℂ) * Complex.I) =
    (Real.pi : ℂ) * Complex.I + (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]

/-- **Character-Relevance Dichotomy in `U(1, 1)(ℂ)`** (`0`-binder): `w₀` is relevant, while
`a₂ = diag(2, 1/2)` is character-irrelevant. -/
theorem splitUnitary_weyl_charRelevant_and_diag_charIrrelevant :
    IsCharRelevant splitUnitaryUnipSubgroup splitUnitaryUnipChar splitUnitaryWeylElem ∧
      ¬ IsCharRelevant splitUnitaryUnipSubgroup splitUnitaryUnipChar
        (splitUnitaryDiagElem 2 two_ne_zero) := by
  refine ⟨fun r hr ↦ ?_, fun hrel ↦ ?_⟩
  · have hmem : (r : splitUnitaryGroup) ∈
        unipotentIntersection splitUnitaryUnipSubgroup splitUnitaryWeylElem := ⟨r.2, hr⟩
    rw [splitUnitary_unipotentIntersection_weyl_eq_bot, Subgroup.mem_bot] at hmem
    have hr1 : r = 1 := Subtype.ext hmem; subst hr1; congr 1; ext; simp
  · let u₀ : splitUnitaryUnipSubgroup :=
      ⟨splitUnitaryUnipHom (Multiplicative.ofAdd (Real.pi / 3)), ⟨_, rfl⟩⟩
    have hconj := (splitUnitary_unipotentIntersection_diag_eq_self 2 two_ne_zero).2 (Real.pi / 3)
    have hw : splitUnitaryDiagElem 2 two_ne_zero * (u₀ : splitUnitaryGroup) *
        (splitUnitaryDiagElem 2 two_ne_zero)⁻¹ ∈ splitUnitaryUnipSubgroup := by
      rw [show (u₀ : splitUnitaryGroup) = _ from rfl, hconj]; exact ⟨_, rfl⟩
    have heq := congrArg Units.val (hrel u₀ hw)
    change Complex.exp ((splitUnitaryDiagElem 2 two_ne_zero * (u₀ : splitUnitaryGroup) *
        (splitUnitaryDiagElem 2 two_ne_zero)⁻¹).1.1 0 1) = Complex.exp (u₀.1.1.1 0 1) at heq
    rw [show (u₀ : splitUnitaryGroup) = _ from rfl, hconj, coe_splitUnitaryUnipHom,
      coe_splitUnitaryUnipHom] at heq
    simp only [toAdd_ofAdd, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      exp_four_thirds_pi_I] at heq
    exact (mul_eq_zero.mp (show (2 : ℂ) * Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) = 0 by
      linear_combination -heq)).elim (by norm_num) (Complex.exp_ne_zero _)
end SplitUnitaryGroup

section DihedralGroundEval
/-- Reflection subgroup `R₀ = {1, s} ≤ D₄` of order `2`. -/
@[expose] def dihedralFourSubgroup : Subgroup (DihedralGroup 4) where
  carrier := {g | g = DihedralGroup.r 0 ∨ g = DihedralGroup.sr 0}; one_mem' := Or.inl rfl
  mul_mem' {a b} ha hb := by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  inv_mem' {a} ha := by rcases ha with rfl | rfl <;> decide

private instance (g : DihedralGroup 4) : Decidable (g ∈ dihedralFourSubgroup) :=
  inferInstanceAs (Decidable (g = DihedralGroup.r 0 ∨ g = DihedralGroup.sr 0))

/-- Explicit right-coset kernel on `R₀ \ D₄` taking values `1, 5, 3, 7` on `r 0, r 1, r 2, r 3`. -/
@[expose] def dihedralFourKernel : RightCosetSpace dihedralFourSubgroup → ℂ :=
  Quotient.lift (fun g : DihedralGroup 4 ↦ match g with
      | DihedralGroup.r i | DihedralGroup.sr i =>
          if i = 0 then (1 : ℂ) else if i = 1 then 5 else if i = 2 then 3 else 7)
    fun a b hab ↦ by
      have hmem := QuotientGroup.rightRel_apply.mp hab
      rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
        first | rfl | (exfalso; revert hmem; decide)

/-- **Closed Numerical Bruhat Double-Coset Unfolding on `D₄`** (`0`-binder): evaluates
`bruhat_doubleCoset_unfolding` identically to `1 + 3 + 12 = 16`. -/
theorem dihedralFour_bruhat_unfolding_eval :
    let R₀ : Subgroup (DihedralGroup 4) := dihedralFourSubgroup
    let isOpen : DoubleCoset.Quotient (R₀ : Set (DihedralGroup 4)) R₀ → Prop :=
      fun c ↦ c = DoubleCoset.mk R₀ R₀ (DihedralGroup.r 1)
    (∑' γ : RightCosetSpace R₀, dihedralFourKernel γ = 16) ∧
      dihedralFourKernel (Quotient.mk'' (1 : DihedralGroup 4)) = 1 ∧
      (∑' c : {c // bruhatStratumOf R₀ isOpen c = .degenerate},
          bruhatCellOrbitalSum R₀ dihedralFourKernel c.1) = 3 ∧
      (∑' c : {c // bruhatStratumOf R₀ isOpen c = .openCell},
          bruhatCellOrbitalSum R₀ dihedralFourKernel c.1) = 12 := by
  intro R₀ isOpen
  let eCoset : ZMod 4 ≃ RightCosetSpace R₀ :=
    Equiv.ofBijective (fun k : ZMod 4 ↦ Quotient.mk'' (DihedralGroup.r k))
      ⟨fun a b h ↦ by
        have hm := QuotientGroup.rightRel_apply.mp (Quotient.exact h)
        fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert hm; decide),
       fun q ↦ Quotient.inductionOn' q fun g ↦ by
        rcases g with i | i; · exact ⟨i, rfl⟩
        · exact ⟨i, Quotient.sound (QuotientGroup.rightRel_apply.mpr
            (Or.inr (by simp [DihedralGroup.inv_r, DihedralGroup.sr_mul_r])))⟩⟩
  have htot : ∑' γ : RightCosetSpace R₀, dihedralFourKernel γ = 16 := by
    rw [← eCoset.tsum_eq dihedralFourKernel, tsum_fintype]
    change ∑ k : Fin 4, dihedralFourKernel (eCoset k) = 16
    rw [Fin.sum_univ_four]; change (1 : ℂ) + 5 + 3 + 7 = 16; norm_num
  have hid : dihedralFourKernel (Quotient.mk'' (1 : DihedralGroup 4)) = 1 := rfl
  let c0 := DoubleCoset.mk R₀ R₀ (DihedralGroup.r 0)
  let c1 := DoubleCoset.mk R₀ R₀ (DihedralGroup.r 1)
  let c2 := DoubleCoset.mk R₀ R₀ (DihedralGroup.r 2)
  have hne : c2 ≠ c0 ∧ c2 ≠ c1 := by
    constructor <;> (intro h; rcases DoubleCoset.eq.mp h with ⟨_, rfl | rfl, _, rfl | rfl, hab⟩ <;>
      (revert hab; decide))
  have h31 : DoubleCoset.mk R₀ R₀ (DihedralGroup.r 3) = c1 :=
    DoubleCoset.eq.mpr ⟨_, Or.inr rfl, _, Or.inr rfl, by decide⟩
  have hall : ∀ c : DoubleCoset.Quotient (R₀ : Set (DihedralGroup 4)) R₀,
      c = c0 ∨ c = c1 ∨ c = c2 := fun c ↦ Quotient.inductionOn' c fun g ↦ by
    have hr : ∀ i : ZMod 4, (Quotient.mk'' (DihedralGroup.r i) :
        DoubleCoset.Quotient (R₀ : Set (DihedralGroup 4)) R₀) = c0 ∨
        Quotient.mk'' (DihedralGroup.r i) = c1 ∨ Quotient.mk'' (DihedralGroup.r i) = c2 := by
      intro i; fin_cases i
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inr (Or.inl h31)]
    rcases g with i | i; · exact hr i
    · rw [show (Quotient.mk'' (DihedralGroup.sr i) : DoubleCoset.Quotient (R₀ : Set _) R₀) =
          Quotient.mk'' (DihedralGroup.r i) from DoubleCoset.eq.mpr
        ⟨DihedralGroup.sr 0, Or.inr rfl, DihedralGroup.r 0, Or.inl rfl,
          by simp [DihedralGroup.sr_mul_sr]⟩]; exact hr i
  have hfib : ∀ p : RightCosetSpace ((besselStabilizer R₀ c2.out).subgroupOf R₀),
      bruhatCosetSigmaEquiv R₀ ⟨c2, p⟩ = Quotient.mk'' (DihedralGroup.r 2) := fun p ↦ by
    have hproj : doubleCosetOfRightCoset R₀ (bruhatCosetSigmaEquiv R₀ ⟨c2, p⟩) = c2 :=
      (besselCellQuotientEquiv R₀ c2.out p).2.trans (DoubleCoset.out_eq' c2)
    obtain ⟨k, hk⟩ := eCoset.surjective (bruhatCosetSigmaEquiv R₀ ⟨c2, p⟩)
    rw [← hk] at hproj ⊢; fin_cases k
    exacts [absurd hproj.symm hne.1, absurd hproj.symm hne.2, rfl,
      absurd (hproj.symm.trans h31) hne.2]
  have hdeg_sum : (∑' c : {c // bruhatStratumOf R₀ isOpen c = .degenerate},
      bruhatCellOrbitalSum R₀ dihedralFourKernel c.1) = 3 := by
    rw [tsum_eq_single ⟨c2, (bruhatStratumOf_eq_degenerate_iff R₀ isOpen c2).mpr hne⟩
      (fun x hne' ↦ by
        have hx := (bruhatStratumOf_eq_degenerate_iff R₀ isOpen x.1).mp x.2
        rcases hall x.1 with h | h | h
        exacts [absurd h hx.1, absurd h hx.2, absurd (Subtype.ext h) hne']), bruhatCellOrbitalSum,
      tsum_eq_single (Quotient.mk'' (1 : R₀)) (fun p hne' ↦ absurd (eq_of_heq (Sigma.mk.inj
        ((bruhatCosetSigmaEquiv R₀).injective ((hfib p).trans (hfib _).symm))).2) hne'), hfib]; rfl
  have hunfold := bruhat_doubleCoset_unfolding R₀ isOpen (Φ := dihedralFourKernel)
    ((eCoset.summable_iff).mp (hasSum_fintype _).summable)
  rw [htot, hid, hdeg_sum] at hunfold; exact ⟨htot, hid, hdeg_sum, by linear_combination -hunfold⟩

/-- **Integrable Non-Zero Evaluation of `besselCharIrrelevant_orbital_eq_zero` on `D₄`**
(`0`-binder): on `R_rot = ⟨r⟩ ≤ D₄` with `ψ(r^k) = i^k`, `s = sr 0` is character-irrelevant, the
integrand is `L¹` with constant norm `1` (value `1` at `1`), and the orbital integral is `0`. -/
theorem dihedralFour_charIrrelevant_orbital_vanishing_eval :
    let R_rot : Subgroup (DihedralGroup 4) :=
      { carrier := {g | ∃ i : ZMod 4, g = DihedralGroup.r i}, one_mem' := ⟨0, rfl⟩
        mul_mem' := fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ ⟨i + j, by subst hi hj; exact DihedralGroup.r_mul_r i j⟩
        inv_mem' := fun ⟨i, hi⟩ ↦ ⟨-i, by subst hi; exact DihedralGroup.inv_r i⟩ }
    let uI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
    let rotPow : ZMod 4 → ℂˣ := fun i ↦ uI ^ i.val
    let ψ : R_rot →* ℂˣ :=
      { toFun := fun g ↦ match g.1 with | DihedralGroup.r i => rotPow i | DihedralGroup.sr _ => 1
        map_one' := by change uI ^ (0 : ZMod 4).val = 1; simp
        map_mul' := fun a b ↦ by
          have huI4 : uI ^ 4 = 1 := Units.ext (by simp [uI])
          rcases a with ⟨_, ⟨i, rfl⟩⟩; rcases b with ⟨_, ⟨j, rfl⟩⟩
          change (match DihedralGroup.r i * DihedralGroup.r j with
            | DihedralGroup.r k => uI ^ k.val | _ => 1) = uI ^ i.val * uI ^ j.val
          rw [DihedralGroup.r_mul_r]; dsimp only; rw [ZMod.val_add, ← pow_add]
          conv_rhs => rw [← Nat.div_add_mod (i.val + j.val) 4, pow_add, pow_mul, huI4, one_pow,
            one_mul] }
    let f : DihedralGroup 4 → ℂ := fun g ↦ match g with
      | DihedralGroup.r k => (rotPow k : ℂ) | DihedralGroup.sr k => (rotPow (-k) : ℂ)
    let _ : MeasurableSpace R_rot := ⊤
    let F : R_rot → ℂ := fun r ↦ f (DihedralGroup.sr 0 * (r : DihedralGroup 4)) * ((ψ r : ℂˣ) : ℂ)⁻¹
    ¬ IsCharRelevant R_rot ψ (DihedralGroup.sr 0) ∧ Integrable F Measure.count ∧
      (∀ r : R_rot, ‖F r‖ = 1) ∧ F 1 = 1 ∧ ∫ r : R_rot, F r ∂Measure.count = 0 := by
  intro R_rot uI rotPow ψ f _ F; have : DiscreteMeasurableSpace R_rot := ⟨fun _ ↦ trivial⟩
  have : (Measure.count : Measure R_rot).IsMulLeftInvariant := ⟨fun g ↦ Measure.ext fun s hs ↦ by
    rw [Measure.map_apply Measurable.of_discrete hs, Measure.count_apply hs,
      Measure.count_apply (Measurable.of_discrete hs),
      show (fun x ↦ g * x) ⁻¹' s = (Equiv.mulLeft g) ⁻¹' s from rfl,
      ← (Equiv.mulLeft g).image_symm_eq_preimage, (Equiv.mulLeft g).symm.injective.encard_image]⟩
  have huI4 : uI ^ 4 = 1 := Units.ext (by simp [uI])
  have hadd : ∀ a b : ZMod 4, rotPow (a + b) = rotPow a * rotPow b := fun a b ↦ by
    dsimp only [rotPow]; rw [ZMod.val_add, ← pow_add]
    conv_rhs => rw [← Nat.div_add_mod (a.val + b.val) 4, pow_add, pow_mul, huI4, one_pow, one_mul]
  have hirrel : ¬ IsCharRelevant R_rot ψ (DihedralGroup.sr 0) := fun hrel ↦ by
    have hconj : (DihedralGroup.sr 0 * DihedralGroup.r 1 * (DihedralGroup.sr 0)⁻¹ :
        DihedralGroup 4) = DihedralGroup.r 3 := by decide
    have heq := congrArg Units.val (hrel ⟨DihedralGroup.r 1, ⟨1, rfl⟩⟩ ⟨3, hconj⟩)
    change ((match DihedralGroup.sr 0 * DihedralGroup.r 1 * (DihedralGroup.sr 0)⁻¹ with
      | DihedralGroup.r i => rotPow i | _ => 1 : ℂˣ) : ℂ) = (rotPow 1 : ℂ) at heq
    rw [hconj] at heq
    simp only [rotPow, Units.val_pow_eq_pow_val, uI, Units.val_mk0,
      show (3 : ZMod 4).val = 3 from rfl, show (1 : ZMod 4).val = 1 from rfl, pow_one,
      show (Complex.I : ℂ) ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring] at heq
    exact Complex.I_ne_zero (by linear_combination -heq / 2)
  have hf : ∀ (u : R_rot) (g : DihedralGroup 4), f ((u : DihedralGroup 4) * g) = (ψ u : ℂ) * f g :=
    fun u g ↦ by
      rcases u with ⟨_, ⟨i, rfl⟩⟩; rcases g with k | k
      · change f (DihedralGroup.r i * DihedralGroup.r k) = (rotPow i : ℂ) * f (DihedralGroup.r k)
        rw [DihedralGroup.r_mul_r]; exact congrArg Units.val (hadd i k)
      · change f (DihedralGroup.r i * DihedralGroup.sr k) = (rotPow i : ℂ) * f (DihedralGroup.sr k)
        rw [DihedralGroup.r_mul_sr]; dsimp only [f]
        rw [show -(k - i) = i + (-k) by ring, hadd, Units.val_mul]
  refine ⟨hirrel, integrable_count_iff.mpr .of_finite, fun r ↦ ?_, ?_,
    besselCharIrrelevant_orbital_eq_zero hirrel hf Measure.count⟩
  · rcases r with ⟨_, ⟨k, rfl⟩⟩
    change ‖f (DihedralGroup.sr 0 * DihedralGroup.r k) * ((rotPow k : ℂ))⁻¹‖ = 1
    rw [DihedralGroup.sr_mul_r]; simp [f, rotPow, uI]
  · change f (DihedralGroup.sr 0 * DihedralGroup.r 0) * ((rotPow 0 : ℂ))⁻¹ = 1
    rw [DihedralGroup.sr_mul_r]; simp [f, rotPow, uI]
end DihedralGroundEval

section IntShiftGroundEval
/-- The trivial character on `⊥ ≤ G` is unitary. -/
theorem isUnitaryChar_bot (G : Type*) [Group G] : IsUnitaryChar (⊥ : Subgroup G) 1 :=
  fun _ ↦ by simp

/-- Every `w : G` is character-relevant for the trivial subgroup `⊥ ≤ G`. -/
theorem isCharRelevant_bot (G : Type*) [Group G] (w : G) : IsCharRelevant (⊥ : Subgroup G) 1 w :=
  fun _ _ ↦ rfl

/-- Every function `Φ : G → ℂ` is left-`(⊥, 1)`-equivariant. -/
theorem isUnipotentEquivariant_bot (G : Type*) [Group G] (Φ : G → ℂ) :
    IsUnipotentEquivariant (⊥ : Subgroup G) 1 Φ := fun u _ ↦ by simp [Subgroup.mem_bot.mp u.2]

private lemma summable_int_pow_natAbs {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℤ ↦ r ^ k.natAbs) :=
  Summable.of_nat_of_neg (by simpa using summable_geometric_of_lt_one hr0 hr1)
    (by simpa using summable_geometric_of_lt_one hr0 hr1)

/-- Unitary translation representation `π : Multiplicative ℤ →* (ℓ²(ℤ) →ₗᵢ[ℂ] ℓ²(ℤ))`. -/
@[expose] noncomputable def intShiftUnitaryAction :
    Multiplicative ℤ →* (lp (fun _ : ℤ ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) where
  toFun m :=
    { toFun := fun f ↦ ⟨fun k ↦ f (k - m.toAdd), by
        change Memℓp (fun k ↦ f (k - m.toAdd)) 2
        rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
        exact (Equiv.subRight m.toAdd).summable_iff.mpr
          ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp (lp.memℓp f))⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      norm_map' := fun f ↦ by
        simp only [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
        congr 1; exact (Equiv.subRight m.toAdd).tsum_eq (fun k ↦ ‖f k‖ ^ (2 : ENNReal).toReal) }
  map_one' := LinearIsometry.ext fun _ ↦ lp.ext (funext fun _ ↦ by simp)
  map_mul' m₁ m₂ := LinearIsometry.ext fun f ↦ lp.ext (funext fun k ↦ by
    change f (k - (m₁.toAdd + m₂.toAdd)) = f ((k - m₁.toAdd) - m₂.toAdd); rw [sub_sub])

/-- One-sided Hardy base vector `v(k) = 1_{k ≥ 0} * 2^(-k)` in `ℓ²(ℤ)`. -/
@[expose] noncomputable def intShiftBaseVec : lp (fun _ : ℤ ↦ ℂ) 2 :=
  ⟨fun k ↦ if 0 ≤ k then (((2 : ℝ)⁻¹ ^ k.natAbs : ℝ) : ℂ) else 0, by
    change Memℓp (fun k : ℤ ↦ if 0 ≤ k then (((2 : ℝ)⁻¹ ^ k.natAbs : ℝ) : ℂ) else 0) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    refine Summable.of_nat_of_neg_add_one ?_ (summable_zero.congr fun n ↦ by
      simp only [show ¬ (0 : ℤ) ≤ -(n + 1 : ℤ) by omega, ↓reduceIte, norm_zero,
        ENNReal.toReal_ofNat, Real.rpow_two, sq, mul_zero])
    rw [show (fun n : ℕ ↦ ‖if (0 : ℤ) ≤ n then (((2 : ℝ)⁻¹ ^ (n : ℤ).natAbs : ℝ) : ℂ) else 0‖ ^
        (2 : ENNReal).toReal) = fun n : ℕ ↦ ((4 : ℝ)⁻¹) ^ n from funext fun n ↦ by
      simp only [Nat.cast_nonneg, ↓reduceIte, Int.natAbs_natCast, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n), ENNReal.toReal_ofNat,
        Real.rpow_two]; rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    exact summable_geometric_of_lt_one (by positivity) (by norm_num)⟩

/-- Canonical subadditive symmetric height `σ(m) = |m|` on `Multiplicative ℤ`. -/
@[expose] def intShiftHeight (m : Multiplicative ℤ) : ℝ := (m.toAdd.natAbs : ℝ)

private lemma isSubadditiveHeight_intShift : IsSubadditiveHeight intShiftHeight :=
  ⟨fun _ ↦ Nat.cast_nonneg _, by simp [intShiftHeight], fun _ ↦ by simp [intShiftHeight],
    fun _ _ ↦ by simp only [intShiftHeight, toAdd_mul]; exact_mod_cast Int.natAbs_add_le _ _⟩

private noncomputable def orbitalQuotient_bot_equiv {G : Type*} [Group G] (w : G) :
    G ≃ OrbitalQuotient (⊥ : Subgroup G) w :=
  Equiv.ofBijective Quotient.mk'' ⟨fun _ _ h ↦ (mul_inv_eq_one.mp (Subgroup.mem_bot.mp
      (QuotientGroup.rightRel_apply.mp (Quotient.exact h)).1)).symm,
    fun q ↦ Quotient.inductionOn' q fun a ↦ ⟨a, rfl⟩⟩

private lemma tsum_hardy_shift_nat (n : ℕ) :
    ∑' k : ℤ, (if 0 ≤ k then (2 : ℝ)⁻¹ ^ k.natAbs else 0) *
      (if 0 ≤ k - (n : ℤ) then (2 : ℝ)⁻¹ ^ (k - (n : ℤ)).natAbs else 0) =
      (4 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ n := by
  let f : ℤ → ℝ := fun k ↦ (if 0 ≤ k then (2 : ℝ)⁻¹ ^ k.natAbs else 0) *
    (if 0 ≤ k - (n : ℤ) then (2 : ℝ)⁻¹ ^ (k - (n : ℤ)).natAbs else 0)
  have htail : HasSum (fun j : ℕ ↦ f ((j + n : ℕ) : ℤ)) ((4 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ n) := by
    have h4 := (summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 4⁻¹) (by norm_num)).hasSum
    rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)] at h4
    refine (show HasSum (fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ n * ((4 : ℝ)⁻¹) ^ j)
        ((4 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ n) by
      convert h4.mul_left ((2 : ℝ)⁻¹ ^ n) using 1; ring_nf).congr_fun fun j ↦ by
      dsimp only [f]
      simp only [show (0 : ℤ) ≤ ((j + n : ℕ) : ℤ) by omega,
        show (0 : ℤ) ≤ ((j + n : ℕ) : ℤ) - (n : ℤ) by omega, ↓reduceIte, Int.natAbs_natCast,
        show (((j + n : ℕ) : ℤ) - (n : ℤ)).natAbs = j by omega]
      rw [pow_add, show ((4 : ℝ)⁻¹) ^ j = (2 : ℝ)⁻¹ ^ j * (2 : ℝ)⁻¹ ^ j by
        rw [← mul_pow]; congr 1; norm_num]; ring
  have hnat : HasSum (fun k : ℕ ↦ f (k : ℤ)) ((4 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ n) := by
    rw [← hasSum_nat_add_iff' n, Finset.sum_eq_zero fun k hk ↦ by
      simp only [f, show ¬ (0 : ℤ) ≤ (k : ℤ) - (n : ℤ) by
        have := Finset.mem_range.mp hk; omega, ↓reduceIte, mul_zero], sub_zero]; exact htail
  have hneg : HasSum (fun j : ℕ ↦ f (-(j + 1 : ℤ))) 0 := hasSum_zero.congr_fun fun j ↦ by
    simp only [f, show ¬ (0 : ℤ) ≤ -(j + 1 : ℤ) by omega, ↓reduceIte, zero_mul]
  exact ((hnat.of_nat_of_neg_add_one hneg).tsum_eq).trans (add_zero _)

/-- **Exact Closed Matrix-Coefficient Formula on `ℓ²(ℤ)`** (`0`-binder):
`⟪v, π(m) v⟫_ℂ = (4/3) * 2^(-|m|)`. -/
theorem intShift_matrixCoeff_eq :
    (∀ m : Multiplicative ℤ, ⟪intShiftBaseVec, intShiftUnitaryAction m intShiftBaseVec⟫_ℂ =
        (((4 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ m.toAdd.natAbs : ℝ) : ℂ)) ∧
      ⟪intShiftBaseVec, intShiftUnitaryAction (Multiplicative.ofAdd 0) intShiftBaseVec⟫_ℂ =
        (4 / 3 : ℂ) ∧
      ⟪intShiftBaseVec, intShiftUnitaryAction (Multiplicative.ofAdd 1) intShiftBaseVec⟫_ℂ =
        (2 / 3 : ℂ) ∧
      ⟪intShiftBaseVec, intShiftUnitaryAction (Multiplicative.ofAdd 2) intShiftBaseVec⟫_ℂ =
        (1 / 3 : ℂ) := by
  have hall : ∀ m : Multiplicative ℤ,
      ⟪intShiftBaseVec, intShiftUnitaryAction m intShiftBaseVec⟫_ℂ =
        (((4 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ m.toAdd.natAbs : ℝ) : ℂ) := fun m ↦ by
    rw [lp.inner_eq_tsum]
    have hterm : ∀ k : ℤ, ⟪intShiftBaseVec k, (intShiftUnitaryAction m intShiftBaseVec) k⟫_ℂ =
        (((if 0 ≤ k then (2 : ℝ)⁻¹ ^ k.natAbs else 0) *
          (if 0 ≤ k - m.toAdd then (2 : ℝ)⁻¹ ^ (k - m.toAdd).natAbs else 0) : ℝ) : ℂ) := fun k ↦ by
      rw [RCLike.inner_apply]
      change (if 0 ≤ k - m.toAdd then (((2 : ℝ)⁻¹ ^ (k - m.toAdd).natAbs : ℝ) : ℂ) else 0) *
        (starRingEnd ℂ) (if 0 ≤ k then (((2 : ℝ)⁻¹ ^ k.natAbs : ℝ) : ℂ) else 0) = _
      split_ifs; · rw [Complex.conj_ofReal, ← Complex.ofReal_mul, mul_comm]
      all_goals simp
    simp_rw [hterm]; rw [← Complex.ofReal_tsum]; congr 1
    by_cases hm : 0 ≤ m.toAdd
    · rw [← Int.natAbs_of_nonneg hm]; exact tsum_hardy_shift_nat m.toAdd.natAbs
    · rw [← (Equiv.addRight m.toAdd).tsum_eq]
      have hsym (k : ℤ) : (if 0 ≤ k + m.toAdd then (2 : ℝ)⁻¹ ^ (k + m.toAdd).natAbs else 0) *
          (if 0 ≤ k + m.toAdd - m.toAdd then (2 : ℝ)⁻¹ ^ (k + m.toAdd - m.toAdd).natAbs else 0) =
          (if 0 ≤ k then (2 : ℝ)⁻¹ ^ k.natAbs else 0) * (if 0 ≤ k - (m.toAdd.natAbs : ℤ) then
            (2 : ℝ)⁻¹ ^ (k - (m.toAdd.natAbs : ℤ)).natAbs else 0) := by
        rw [add_sub_cancel_right, mul_comm, show k + m.toAdd = k - (m.toAdd.natAbs : ℤ) by omega]
      exact (tsum_congr hsym).trans (tsum_hardy_shift_nat m.toAdd.natAbs)
  refine ⟨hall, ?_, ?_, ?_⟩ <;> (rw [hall]; norm_num)

private lemma inv_two_pow_eq_exp (n : ℕ) : (2 : ℝ)⁻¹ ^ n = Real.exp (-Real.log 2 * (n : ℝ)) := by
  rw [neg_mul, Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num), inv_pow]

private lemma hasHC_intShift :
    HasHarishChandraDecay intShiftHeight (4 / 3) (Real.log 2) 0
      (fun g ↦ ⟪intShiftBaseVec, intShiftUnitaryAction g intShiftBaseVec⟫_ℂ) :=
  ⟨by norm_num, Real.log_pos (by norm_num), fun g ↦ by
    dsimp only; rw [intShift_matrixCoeff_eq.1 g, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    unfold harishChandraXi intShiftHeight; rw [pow_zero, one_mul, inv_two_pow_eq_exp]⟩

private lemma integrable_count_exp_intShiftHeight (w : Multiplicative ℤ) {c : ℝ} (hc : 0 < c) :
    let _ : MeasurableSpace (OrbitalQuotient (⊥ : Subgroup (Multiplicative ℤ)) w) := ⊤
    Integrable (fun q ↦ Real.exp (-c *
      quotientHeight (⊥ : Subgroup (Multiplicative ℤ)) w intShiftHeight q)) Measure.count := by
  intro _; rw [integrable_count_iff, ← (orbitalQuotient_bot_equiv w).summable_iff]
  rw [show ((fun q ↦ ‖Real.exp (-c *
      quotientHeight (⊥ : Subgroup (Multiplicative ℤ)) w intShiftHeight q)‖) ∘
      orbitalQuotient_bot_equiv w) = fun m : Multiplicative ℤ ↦ Real.exp (-c) ^ m.toAdd.natAbs from
    funext fun m ↦ by
      change ‖Real.exp (-c * quotientHeight (⊥ : Subgroup (Multiplicative ℤ)) w intShiftHeight
        (Quotient.mk'' m))‖ = _
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, quotientHeight_bot, ← Real.exp_nat_mul]
      congr 1; simp only [intShiftHeight]; ring]
  exact (Multiplicative.ofAdd.summable_iff).mp (summable_int_pow_natAbs (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by linarith)))

/-- **Closed Non-Identity Orbital Decay Evaluation on `ℓ²(ℤ)`** (`0`-binder): instantiates
`nonIdentity_bruhat_orbital_decay` on `intShiftUnitaryAction` at `w = ofAdd 2`. -/
theorem intShift_nonIdentity_orbital_decay_eval :
    let w : Multiplicative ℤ := Multiplicative.ofAdd 2
    let Φ : Multiplicative ℤ → ℂ :=
      fun g ↦ ⟪intShiftBaseVec, intShiftUnitaryAction g intShiftBaseVec⟫_ℂ
    let _ : MeasurableSpace (OrbitalQuotient (⊥ : Subgroup (Multiplicative ℤ)) w) := ⊤
    Integrable (bruhatOrbitalIntegrand (isUnitaryChar_bot _) (isCharRelevant_bot _ w)
        (isUnipotentEquivariant_bot _ Φ) (isUnipotentEquivariant_bot _ Φ) 1 1) Measure.count ∧
      ‖bruhatOrbitalIntegral (isUnitaryChar_bot _) (isCharRelevant_bot _ w)
        (isUnipotentEquivariant_bot _ Φ) (isUnipotentEquivariant_bot _ Φ) Measure.count 1 1‖ ≤
        (4 / 3) * (4 / 3) * harishChandraConst (Real.log 2 / 2) 0 *
          harishChandraConst (Real.log 2 / 2) 0 * Real.exp (-(Real.log 2 / 4) * intShiftHeight w) *
          Real.exp ((Real.log 2 / 4) * intShiftHeight 1 +
            (Real.log 2 - Real.log 2 / 2) * intShiftHeight 1) *
          ∫ q, Real.exp (-((Real.log 2 - Real.log 2 / 2) - Real.log 2 / 4) *
            quotientHeight (⊥ : Subgroup (Multiplicative ℤ)) w intShiftHeight q) ∂Measure.count ∧
      Real.exp (-(Real.log 2 / 4) * intShiftHeight w) < 1 := by
  intro w Φ _; have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact nonIdentity_bruhat_orbital_decay (isUnitaryChar_bot _) (isCharRelevant_bot _ w)
    (isUnipotentEquivariant_bot _ Φ) (isUnipotentEquivariant_bot _ Φ) isSubadditiveHeight_intShift
    (by norm_num [w, intShiftHeight]) hasHC_intShift hasHC_intShift (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) Measure.count 1 1
    (Measurable.of_discrete).aestronglyMeasurable
    (integrable_count_exp_intShiftHeight w (by linarith))

/-- **Closed Two-Sided Envelope Evaluation on `ℓ²(ℤ)`** (`0`-binder): instantiates
`nonIdentity_bruhat_orbital_twoSided_envelope` directly using `quotientHeight` at `w = ofAdd 2`. -/
theorem intShift_nonIdentity_orbital_twoSided_envelope_eval :
    let w : Multiplicative ℤ := Multiplicative.ofAdd 2
    let Φ : Multiplicative ℤ → ℂ :=
      fun g ↦ ⟪intShiftBaseVec, intShiftUnitaryAction g intShiftBaseVec⟫_ℂ
    let _ : MeasurableSpace (OrbitalQuotient (⊥ : Subgroup (Multiplicative ℤ)) w) := ⊤
    let I : ℂ := bruhatOrbitalIntegral (isUnitaryChar_bot _) (isCharRelevant_bot _ w)
      (isUnipotentEquivariant_bot _ Φ) (isUnipotentEquivariant_bot _ Φ) Measure.count 1 1
    (16 / 9 : ℝ) * Real.exp (-Real.log 2 * intShiftHeight w) *
        ∫ q, Real.exp (-(2 * Real.log 2) *
          quotientHeight (⊥ : Subgroup (Multiplicative ℤ)) w intShiftHeight q) ∂Measure.count ≤
      I.re ∧ I.re ≤ ‖I‖ ∧
      ‖I‖ ≤ (4 / 3) * (4 / 3) * harishChandraConst (Real.log 2 / 2) 0 *
          harishChandraConst (Real.log 2 / 2) 0 * Real.exp (-(Real.log 2 / 4) * intShiftHeight w) *
          ∫ q, Real.exp (-((Real.log 2 - Real.log 2 / 2) - Real.log 2 / 4) *
            quotientHeight (⊥ : Subgroup (Multiplicative ℤ)) w intShiftHeight q) ∂Measure.count ∧
      Real.exp (-(Real.log 2 / 4) * intShiftHeight w) < 1 := by
  intro w Φ _ I; have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine nonIdentity_bruhat_orbital_twoSided_envelope (isUnitaryChar_bot _) (isCharRelevant_bot _ w)
    (isUnipotentEquivariant_bot _ Φ) (isUnipotentEquivariant_bot _ Φ) isSubadditiveHeight_intShift
    (by norm_num [w, intShiftHeight]) hasHC_intShift hasHC_intShift (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by norm_num) hlog2 (fun g ↦ ?_) Measure.count
    (Measurable.of_discrete).aestronglyMeasurable
    (integrable_count_exp_intShiftHeight w (by linarith))
    (integrable_count_exp_intShiftHeight w (by linarith))
  dsimp only [Φ]
  rw [intShift_matrixCoeff_eq.1 (w * g), intShift_matrixCoeff_eq.1 g, Complex.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re, inv_two_pow_eq_exp,
    inv_two_pow_eq_exp]; unfold intShiftHeight; rw [mul_add, Real.exp_add]; apply le_of_eq; ring
end IntShiftGroundEval

/-! ### 6. Drop-One Sharpness Counterexamples -/
section SharpnessCounterexamples
/-- **Sharpness 1**: omitting the degenerate stratum in `bruhat_doubleCoset_unfolding` fails on
`D₄` with `R₀ = {1, s}` (`16 ≠ 1 + 12 = 13`). -/
theorem sharpness_bruhat_unfolding_omitting_degenerate :
    let R₀ : Subgroup (DihedralGroup 4) := dihedralFourSubgroup
    let isOpen : DoubleCoset.Quotient (R₀ : Set (DihedralGroup 4)) R₀ → Prop :=
      fun c ↦ c = DoubleCoset.mk R₀ R₀ (DihedralGroup.r 1)
    ∑' γ : RightCosetSpace R₀, dihedralFourKernel γ ≠
      dihedralFourKernel (Quotient.mk'' (1 : DihedralGroup 4)) +
        ∑' c : {c : DoubleCoset.Quotient (R₀ : Set (DihedralGroup 4)) R₀ //
          bruhatStratumOf R₀ isOpen c = .openCell},
          bruhatCellOrbitalSum R₀ dihedralFourKernel c.1 := by
  intro R₀ isOpen; obtain ⟨htot, hid, _, hopen⟩ := dihedralFour_bruhat_unfolding_eval
  rw [htot, hid, hopen]; norm_num

/-- **Sharpness 2**: dropping `σ w > 0` at `w = 1` eliminates Bruhat suppression while the identity
orbital mass stays strictly positive. -/
theorem sharpness_orbital_decay_identity_no_suppression :
    intShiftHeight (1 : Multiplicative ℤ) = 0 ∧
      (∀ α : ℝ, Real.exp (-α * intShiftHeight (1 : Multiplicative ℤ)) = 1) ∧
      0 < (⟪intShiftBaseVec, intShiftUnitaryAction (1 : Multiplicative ℤ) intShiftBaseVec⟫_ℂ *
        star ⟪intShiftBaseVec,
          intShiftUnitaryAction (1 : Multiplicative ℤ) intShiftBaseVec⟫_ℂ).re := by
  refine ⟨by simp [intShiftHeight], fun _ ↦ by simp [intShiftHeight], ?_⟩
  change 0 < (⟪intShiftBaseVec, intShiftUnitaryAction (Multiplicative.ofAdd 0) intShiftBaseVec⟫_ℂ *
    star ⟪intShiftBaseVec, intShiftUnitaryAction (Multiplicative.ofAdd 0) intShiftBaseVec⟫_ℂ).re
  rw [intShift_matrixCoeff_eq.2.1]; norm_num

/-- **Sharpness 3**: dropping `ρ > 0` (the non-tempered trivial representation `Φ = 1`) destroys
both orbital integrability on `⊥ \ Multiplicative ℤ` and every exponential decay bound. -/
theorem sharpness_orbital_decay_nontempered_diverges :
    let w : Multiplicative ℤ := Multiplicative.ofAdd 2
    let Φ : Multiplicative ℤ → ℂ := fun _ ↦ 1
    let _ : MeasurableSpace (OrbitalQuotient (⊥ : Subgroup (Multiplicative ℤ)) w) := ⊤
    ¬ Integrable (bruhatOrbitalIntegrand (isUnitaryChar_bot _) (isCharRelevant_bot _ w)
        (isUnipotentEquivariant_bot _ Φ) (isUnipotentEquivariant_bot _ Φ) 1 1) Measure.count ∧
      ∀ C : ℝ, 0 ≤ C → ∀ δ : ℝ, 0 < δ →
        ∃ g : Multiplicative ℤ, ¬ (‖Φ g‖ ≤ C * Real.exp (-δ * intShiftHeight g)) := by
  intro w Φ _; refine ⟨fun hint ↦ ?_, fun C hC δ hδ ↦ ?_⟩
  · have hconst : bruhatOrbitalIntegrand (isUnitaryChar_bot _) (isCharRelevant_bot _ w)
        (isUnipotentEquivariant_bot _ Φ) (isUnipotentEquivariant_bot _ Φ) 1 1 = fun _ ↦ (1 : ℂ) :=
      funext fun q ↦ Quotient.inductionOn' q fun _ ↦ by change (1 : ℂ) * star (1 : ℂ) = 1; simp
    rw [hconst, integrable_count_iff] at hint
    have _ : Infinite (OrbitalQuotient (⊥ : Subgroup (Multiplicative ℤ)) w) :=
      Infinite.of_injective _ (orbitalQuotient_bot_equiv w).injective
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds
      (by simpa using hint.tendsto_cofinite_zero : Filter.Tendsto
        (fun _ : OrbitalQuotient (⊥ : Subgroup (Multiplicative ℤ)) w ↦ (1 : ℝ))
        Filter.cofinite (nhds 0)))
  · obtain ⟨N, hN⟩ := exists_nat_gt (Real.log (C + 1) / δ)
    refine ⟨Multiplicative.ofAdd (N : ℤ), fun hle ↦ ?_⟩
    simp only [Φ, norm_one, intShiftHeight, toAdd_ofAdd, Int.natAbs_natCast] at hle
    have h2 : C + 1 < Real.exp (δ * (N : ℝ)) := (Real.exp_log (by linarith)).symm.trans_lt
      (Real.exp_lt_exp.mpr (by linarith [(div_lt_iff₀ hδ).mp hN]))
    linarith [(mul_lt_mul_of_pos_right (by linarith : C < Real.exp (δ * (N : ℝ)))
      (Real.exp_pos (-δ * (N : ℝ)))).trans_eq
      (by rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero])]

/-- **Sharpness 4**: dropping quotient volume integrability (weighted measure `μ_grow({q}) = 4^σ`)
causes orbital divergence even for strictly decaying `Φ(g) = 2^(-|g|)` (`ρ = log 2 > 0`). -/
theorem sharpness_orbital_decay_excess_volume_diverges :
    let w : Multiplicative ℤ := Multiplicative.ofAdd 2
    let Φ : Multiplicative ℤ → ℂ := fun g ↦ (((2 : ℝ)⁻¹ ^ g.toAdd.natAbs : ℝ) : ℂ)
    let _ : MeasurableSpace (OrbitalQuotient (⊥ : Subgroup (Multiplicative ℤ)) w) := ⊤
    let μ_grow : Measure (OrbitalQuotient (⊥ : Subgroup (Multiplicative ℤ)) w) :=
      Measure.count.withDensity fun q ↦
        ENNReal.ofReal (Real.exp (Real.log 4 * quotientHeight (⊥ : Subgroup _) w intShiftHeight q))
    HasHarishChandraDecay intShiftHeight 1 (Real.log 2) 0 Φ ∧
      ¬ Integrable (bruhatOrbitalIntegrand (isUnitaryChar_bot _) (isCharRelevant_bot _ w)
        (isUnipotentEquivariant_bot _ Φ) (isUnipotentEquivariant_bot _ Φ) 1 1) μ_grow := by
  intro w Φ _ μ_grow
  refine ⟨⟨by norm_num, Real.log_pos (by norm_num), fun g ↦ by
    dsimp only [Φ]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    unfold harishChandraXi intShiftHeight; rw [pow_zero, one_mul, one_mul, inv_two_pow_eq_exp]⟩,
    fun hint ↦ ?_⟩
  have hnorm := hint.norm
  rw [integrable_withDensity_iff (Measurable.of_discrete)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), integrable_count_iff] at hnorm
  have hnat := hnorm.comp_injective ((orbitalQuotient_bot_equiv w).injective.comp
    (Multiplicative.ofAdd.injective.comp Int.ofNat_injective))
  refine absurd (le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := (4 : ℝ)⁻¹))
    hnat.tendsto_atTop_zero fun k ↦ ?_) (by norm_num)
  change (4 : ℝ)⁻¹ ≤ ‖‖Φ (w * Multiplicative.ofAdd (k : ℤ) * 1) *
    star (Φ (Multiplicative.ofAdd (k : ℤ) * 1))‖ *
    (ENNReal.ofReal (Real.exp (Real.log 4 * quotientHeight (⊥ : Subgroup _) w intShiftHeight
      (Quotient.mk'' (Multiplicative.ofAdd (k : ℤ)))))).toReal‖
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, quotientHeight_bot,
    Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le),
    mul_one, mul_one, norm_mul, norm_star]; dsimp only [Φ, w, intShiftHeight]
  rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity),
    show (Multiplicative.toAdd (Multiplicative.ofAdd (2 : ℤ) *
      Multiplicative.ofAdd (k : ℤ))).natAbs = k + 2 by simp only [toAdd_mul, toAdd_ofAdd]; omega,
    show (Multiplicative.toAdd (Multiplicative.ofAdd (k : ℤ))).natAbs = k by simp, ← pow_add,
    mul_comm (Real.log 4), Real.exp_nat_mul, Real.exp_log (by norm_num),
    show k + 2 + k = 2 + 2 * k by omega, pow_add, pow_mul,
    show ((2 : ℝ)⁻¹) ^ 2 = (4 : ℝ)⁻¹ by norm_num, mul_assoc, ← mul_pow]; norm_num

private noncomputable def splitUnipEquivInd (g₀ g : splitUnitaryGroup) : ℂ := by
  classical exact if hg : g * g₀⁻¹ ∈ splitUnitaryUnipSubgroup then
    (splitUnitaryUnipChar ⟨g * g₀⁻¹, hg⟩ : ℂ) else 0

private lemma splitUnipEquivInd_of_mem {g₀ g : splitUnitaryGroup}
    (h : g * g₀⁻¹ ∈ splitUnitaryUnipSubgroup) :
    splitUnipEquivInd g₀ g = Complex.exp ((g * g₀⁻¹).1.1 0 1) := by
  classical unfold splitUnipEquivInd; simp only [h, ↓reduceDIte]; rfl

private lemma isUnipotentEquivariant_splitUnipEquivInd (g₀ : splitUnitaryGroup) :
    IsUnipotentEquivariant splitUnitaryUnipSubgroup splitUnitaryUnipChar
      (splitUnipEquivInd g₀) := by
  classical intro u g; unfold splitUnipEquivInd
  by_cases hg : g * g₀⁻¹ ∈ splitUnitaryUnipSubgroup
  · have hug : (u : splitUnitaryGroup) * g * g₀⁻¹ ∈ splitUnitaryUnipSubgroup :=
      mul_assoc (u : splitUnitaryGroup) g g₀⁻¹ ▸ splitUnitaryUnipSubgroup.mul_mem u.2 hg
    simp only [hug, hg, ↓reduceDIte]
    rw [show (⟨(u : splitUnitaryGroup) * g * g₀⁻¹, hug⟩ : splitUnitaryUnipSubgroup) =
      u * ⟨g * g₀⁻¹, hg⟩ by ext; simp [mul_assoc], map_mul, Units.val_mul]
  · simp only [show ¬ ((u : splitUnitaryGroup) * g * g₀⁻¹ ∈ splitUnitaryUnipSubgroup) from
      fun h ↦ hg ((show g * g₀⁻¹ = (u : splitUnitaryGroup)⁻¹ * ((u : splitUnitaryGroup) * g * g₀⁻¹)
        by group).symm ▸ splitUnitaryUnipSubgroup.mul_mem (splitUnitaryUnipSubgroup.inv_mem u.2) h),
      hg, ↓reduceDIte, mul_zero]

/-- **Sharpness 5**: dropping `IsCharRelevant` breaks quotient descent to
`(N₀ ∩ w⁻¹ N₀ w) \ U(1, 1)(ℂ)` at the character-irrelevant element `a₂ = diag(2, 1/2)`. -/
theorem sharpness_charIrrelevant_fails_descent :
    let a₂ := splitUnitaryDiagElem 2 two_ne_zero
    ∃ (Φ₁ Φ₂ : splitUnitaryGroup → ℂ),
      IsUnipotentEquivariant splitUnitaryUnipSubgroup splitUnitaryUnipChar Φ₁ ∧
      IsUnipotentEquivariant splitUnitaryUnipSubgroup splitUnitaryUnipChar Φ₂ ∧
      ∃ u ∈ unipotentIntersection splitUnitaryUnipSubgroup a₂,
        bruhatOrbitalKernel a₂ 1 1 Φ₁ Φ₂ (u * 1) ≠ bruhatOrbitalKernel a₂ 1 1 Φ₁ Φ₂ 1 := by
  intro a₂; let u₀ := splitUnitaryUnipHom (Multiplicative.ofAdd (Real.pi / 3))
  refine ⟨splitUnipEquivInd a₂, splitUnipEquivInd 1, isUnipotentEquivariant_splitUnipEquivInd a₂,
    isUnipotentEquivariant_splitUnipEquivInd 1, u₀,
    by rw [(splitUnitary_unipotentIntersection_diag_eq_self 2 two_ne_zero).1]; exact ⟨_, rfl⟩, ?_⟩
  unfold bruhatOrbitalKernel; simp only [mul_one]
  have hconj := (splitUnitary_unipotentIntersection_diag_eq_self 2 two_ne_zero).2 (Real.pi / 3)
  have hdiag : ∀ g₀ : splitUnitaryGroup, splitUnipEquivInd g₀ g₀ = 1 := fun g₀ ↦ by
    rw [splitUnipEquivInd_of_mem (by rw [mul_inv_cancel]; exact splitUnitaryUnipSubgroup.one_mem),
      mul_inv_cancel]; change Complex.exp ((1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1) = 1; simp
  rw [hdiag a₂, hdiag 1, splitUnipEquivInd_of_mem (by rw [hconj]; exact ⟨_, rfl⟩), hconj,
    coe_splitUnitaryUnipHom,
    splitUnipEquivInd_of_mem (by rw [inv_one, mul_one]; exact ⟨_, rfl⟩),
    inv_one, mul_one, coe_splitUnitaryUnipHom, star_one, mul_one]
  change Complex.exp (((2 ^ 2 * (Real.pi / 3) : ℝ) : ℂ) * Complex.I) *
    star (Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I)) ≠ 1
  rw [exp_four_thirds_pi_I, show star (Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I)) =
    Complex.exp (-(((Real.pi / 3 : ℝ) : ℂ) * Complex.I)) by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring_nf, neg_mul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]; norm_num
end SharpnessCounterexamples
end PaperLib.GlobalBessel
end
