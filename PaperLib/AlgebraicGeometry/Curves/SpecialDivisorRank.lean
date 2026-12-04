/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Curves.DualGraphBridge

import PaperLib.AlgebraicGeometry.Curves.SubdivisionRank
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Degree-1 Rank Bounds, Clutching Uniqueness, and Cut-Valence Inequalities

This module develops combinatorial bounds for special divisors on finite dual graphs
`TauCeti.DualGraph`: degree-`1` Baker–Norine rank bounds on loopless genus-`0` graphs of
positive arithmetic genus, uniqueness of `g¹₂` divisors on bridge-clutched dual graphs,
cut-valence lower bounds on 2-edge-connected (bridge-free) dual graphs, and a pigeonhole
valence inequality for rank-`1` degree-`2` divisors supported on two distinct vertices. All
results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.DualGraph.bakerNorineRank_deg1_le_zero`: every degree-`1` divisor on a loopless
  genus-`0` dual graph of positive arithmetic genus has Baker–Norine rank `≤ 0`.
* `PaperLib.DualGraph.linearlyEquiv_two_single_of_clutch_hyperelliptic`: on a loopless
  genus-`0` bridge-clutched graph `G₁.clutch G₂` where both sides have positive arithmetic
  genus, every divisor of degree `2` and Baker–Norine rank `1` is linearly equivalent to
  `2 • Pi.single (.inl (G₁.marking none)) 1`.
* `PaperLib.DualGraph.two_le_cutValence_of_isBridgeFree`: every proper nonempty vertex cut of a
  bridge-free dual graph has cut valence `≥ 2`.
* `PaperLib.DualGraph.valence_le_of_bakerNorineRank_eq_one_add_single`: if `J` is loopless and
  bridge-free and `[u₀] + [u₁]` (`u₀ ≠ u₁`) has Baker–Norine rank `1`, then
  `J.valence u₀ ≤ J.valence u₁`.

## References

* M. H. Baker and S. Norine, *Riemann–Roch and Abel–Jacobi theory on a finite graph*, Adv. Math.
  **215** (2007), no. 2, 766–788, doi:10.1016/j.aim.2007.04.012.
* M. Baker and S. Norine, *Harmonic morphisms and hyperelliptic graphs*, Int. Math. Res. Not.
  IMRN (2009), no. 15, 2914–2955, doi:10.1093/imrn/rnp037.
* O. Amini and L. Caporaso, *Riemann–Roch theory for weighted graphs and tropical curves*, Adv.
  Math. **240** (2013), 1–23, doi:10.1016/j.aim.2013.03.003.
* E. Arbarello, M. Cornalba, P. A. Griffiths, and J. Harris, *Geometry of Algebraic Curves:
  Volume I*, Springer-Verlag, New York, 1985, doi:10.1007/978-1-4757-5323-3.
-/

public section

namespace PaperLib.DualGraph

open Finset TauCeti TauCeti.DualGraph

universe u v w

section BridgeClutchingRank

/-- On a loopless genus-`0` dual graph of positive arithmetic genus, every degree-`1` divisor has
Baker–Norine rank `≤ 0`. -/
theorem bakerNorineRank_deg1_le_zero {κ : Type v} (H : DualGraph.{u, v} κ)
    (hloop : ∀ v, H.halfEdgeLink v v = 0) (hgen : H.genus = 0) (hg : 1 ≤ H.arithmeticGenus)
    {E : H.Vertex → ℤ} (hdE : divDeg E = 1) : H.bakerNorineRank E ≤ 0 := by
  by_contra hpos
  have hle1 : H.bakerNorineRank E ≤ 1 := (H.bakerNorineRank_le_divDeg (by omega)).trans hdE.le
  have hb0 := H.firstBetti_eq_zero_of_bakerNorineRank_eq_one_of_divDeg_eq_one hloop hdE (by omega)
  have hga : H.arithmeticGenus = 0 := by
    rw [H.arithmeticGenus_def, hb0, add_zero, hgen]; simp
  omega

private lemma clutch_not_hasEffective_of_reducedDiv_eq_zero
    {κ₁ : Type v} {κ₂ : Type w}
    (G₁ : DualGraph.{u, v} (Option κ₁)) (G₂ : DualGraph.{u, w} (Option κ₂))
    {D₁ : G₁.Vertex → ℤ} {D₂ : G₂.Vertex → ℤ}
    (hD₁_neff : ¬ G₁.HasEffectiveLinearlyEquiv D₁)
    (hr₂_zero : G₂.reducedDiv (G₂.marking none) D₂ (G₂.marking none) = 0) :
    ¬ (G₁.clutch G₂).HasEffectiveLinearlyEquiv (Sum.elim D₁ D₂) := by
  intro heff
  let p₁ := G₁.marking none
  let p₂ := G₂.marking none
  let r₁ := G₁.reducedDiv p₁ D₁
  let r₂ := G₂.reducedDiv p₂ D₂
  have hlin_comb : (G₁.clutch G₂).LinearlyEquiv (Sum.elim D₁ D₂) (Sum.elim r₁ r₂) :=
    (G₁.reducedDiv_linearlyEquiv p₁ D₁).clutch_sumElim (G₂.reducedDiv_linearlyEquiv p₂ D₂)
  have hred_comb : (G₁.clutch G₂).IsReducedDiv (.inl p₁) (Sum.elim r₁ r₂) := by
    have h := G₁.isReducedDiv_clutch_shift
      (G₁.reducedDiv_isReducedDiv p₁ D₁) (G₂.reducedDiv_isReducedDiv p₂ D₂)
    simpa [p₁, p₂, r₁, r₂, hr₂_zero] using h
  have hr₁_neg : r₁ p₁ < 0 := by
    by_contra hge; push Not at hge
    have hr₁_nn : 0 ≤ r₁ := fun x ↦ by
      by_cases hx : x = p₁
      · subst hx; exact hge
      · exact (G₁.reducedDiv_isReducedDiv p₁ D₁).1 x hx
    exact hD₁_neff ⟨r₁, hr₁_nn, G₁.reducedDiv_linearlyEquiv p₁ D₁⟩
  have hw : 0 ≤ (G₁.clutch G₂).bakerNorineRank (Sum.elim D₁ D₂) :=
    ((G₁.clutch G₂).bakerNorineRank_nonneg_iff _).mpr heff
  have hnn := ((G₁.clutch G₂).bakerNorineRank_nonneg_iff_reducedDiv_nonneg (.inl p₁) _).mp hw
  rw [(G₁.clutch G₂).reducedDiv_eq_of_isReducedDiv hlin_comb hred_comb] at hnn
  have h0 : (0 : ℤ) ≤ r₁ p₁ := hnn (.inl p₁)
  omega

private lemma isReducedDiv_single_of_clutch_reduced_left
    {κ₁ : Type v} {κ₂ : Type w}
    (G₁ : DualGraph.{u, v} (Option κ₁)) (G₂ : DualGraph.{u, w} (Option κ₂))
    {v₁ : G₁.Vertex}
    (hred : (G₁.clutch G₂).IsReducedDiv (.inl (G₁.marking none))
      (Pi.single (.inl (G₁.marking none)) 1 + Pi.single (.inl v₁) 1)) :
    G₁.IsReducedDiv (G₁.marking none) (Pi.single v₁ 1) := by
  let p₁ := G₁.marking none
  refine ⟨fun x _ ↦ by by_cases hx : x = v₁ <;> simp [hx], fun A hA hp₁A ↦ ?_⟩
  obtain ⟨x, hxA, hlt⟩ := hred.2 (A.image Sum.inl) (hA.image Sum.inl) (by simp [hp₁A])
  obtain ⟨z, hzA, rfl⟩ := mem_image.mp hxA
  have hzp₁ : z ≠ p₁ := by rintro rfl; exact hp₁A hzA
  have hRz : (Pi.single (.inl p₁) 1 + Pi.single (.inl v₁) 1 :
      (G₁.clutch G₂).Vertex → ℤ) (.inl z) = (Pi.single v₁ 1 : G₁.Vertex → ℤ) z := by
    rw [Pi.add_apply, Pi.single_eq_of_ne (mt Sum.inl.inj hzp₁), zero_add]
    by_cases hzv : z = v₁
    · subst hzv; simp
    · rw [Pi.single_eq_of_ne (mt Sum.inl.inj hzv), Pi.single_eq_of_ne hzv]
  have hcompl : (A.image (Sum.inl : G₁.Vertex → (G₁.clutch G₂).Vertex))ᶜ =
      (Aᶜ.image (Sum.inl : G₁.Vertex → (G₁.clutch G₂).Vertex)) ∪
        (univ.image (Sum.inr : G₂.Vertex → (G₁.clutch G₂).Vertex)) := by
    ext (w₁ | w₂) <;> simp
  have hout : ∑ w ∈ (A.image Sum.inl)ᶜ, ((G₁.clutch G₂).halfEdgeLink (.inl z) w : ℤ) =
      ∑ w ∈ Aᶜ, (G₁.halfEdgeLink z w : ℤ) := by
    have hzero : ∑ x ∈ (univ : Finset G₂.Vertex),
        ((G₁.clutch G₂).halfEdgeLink (.inl z) (.inr x) : ℤ) = 0 :=
      sum_eq_zero fun w₂ _ ↦ by simp [G₁.halfEdgeLink_clutch_inl_inr G₂, hzp₁, p₁]
    rw [hcompl, sum_union (Finset.disjoint_left.mpr fun x h1 h2 ↦ by
        obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, h⟩ := mem_image.mp h2; cases h),
      sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h),
      sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h), hzero, add_zero]
    exact sum_congr rfl fun w₁ _ ↦ by rw [G₁.halfEdgeLink_clutch_inl_inl G₂]
  rw [hRz, hout] at hlt
  exact ⟨z, hzA, hlt⟩

private lemma isReducedDiv_single_of_clutch_reduced_right
    {κ₁ : Type v} {κ₂ : Type w}
    (G₁ : DualGraph.{u, v} (Option κ₁)) (G₂ : DualGraph.{u, w} (Option κ₂))
    {v₂ : G₂.Vertex}
    (hred : (G₁.clutch G₂).IsReducedDiv (.inl (G₁.marking none))
      (Pi.single (.inl (G₁.marking none)) 1 + Pi.single (.inr v₂) 1)) :
    G₂.IsReducedDiv (G₂.marking none) (Pi.single v₂ 1) := by
  let p₂ := G₂.marking none
  refine ⟨fun x _ ↦ by by_cases hx : x = v₂ <;> simp [hx], fun A hA hp₂A ↦ ?_⟩
  obtain ⟨x, hxA, hlt⟩ := hred.2 (A.image Sum.inr) (hA.image Sum.inr) (by simp)
  obtain ⟨z, hzA, rfl⟩ := mem_image.mp hxA
  have hzp₂ : z ≠ p₂ := by rintro rfl; exact hp₂A hzA
  have hcompl : (A.image (Sum.inr : G₂.Vertex → (G₁.clutch G₂).Vertex))ᶜ =
      (univ.image (Sum.inl : G₁.Vertex → (G₁.clutch G₂).Vertex)) ∪
        (Aᶜ.image (Sum.inr : G₂.Vertex → (G₁.clutch G₂).Vertex)) := by ext (_ | _) <;> simp
  have hout : ∑ w ∈ (A.image Sum.inr)ᶜ, ((G₁.clutch G₂).halfEdgeLink (.inr z) w : ℤ) =
      ∑ w ∈ Aᶜ, (G₂.halfEdgeLink z w : ℤ) := by
    rw [hcompl, sum_union (Finset.disjoint_left.mpr fun x h1 h2 ↦ by
        obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, h⟩ := mem_image.mp h2; cases h),
      sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h), sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h),
      sum_eq_zero (fun _ _ ↦ by simp [G₁.halfEdgeLink_clutch_inr_inl G₂, hzp₂, p₂]), zero_add]
    exact sum_congr rfl fun _ _ ↦ by rw [G₁.halfEdgeLink_clutch_inr_inr G₂]
  refine ⟨z, hzA, ?_⟩
  rw [hout] at hlt
  by_cases hzv : z = v₂ <;> simpa [hzv, Pi.single_eq_of_ne] using hlt

private lemma exists_not_hasEffective_single_sub {κ' : Type v} (K : DualGraph.{u, v} κ')
    (hloopK : ∀ v, K.halfEdgeLink v v = 0)
    (hgenK : K.genus = 0) (hgK : 1 ≤ K.arithmeticGenus) (p : K.Vertex) :
    ∃ y : K.Vertex, ¬ K.HasEffectiveLinearlyEquiv (Pi.single p 1 - Pi.single y 1) := by
  have hle := bakerNorineRank_deg1_le_zero K hloopK hgenK hgK (divDeg_single p 1)
  have hnot : ¬ (1 ≤ K.bakerNorineRank (Pi.single p 1)) := by omega
  rw [K.le_bakerNorineRank_iff _ zero_le_one] at hnot
  push Not at hnot
  obtain ⟨E, hE, hdE, hneff⟩ := hnot
  obtain ⟨y, rfl⟩ := exists_single_of_nonneg_of_divDeg_eq_one hE hdE
  exact ⟨y, hneff⟩

/-- On a loopless genus-`0` dual graph `G₁.clutch G₂` where both sides have `arithmeticGenus ≥ 1`,
any divisor `D` of degree `2` and Baker–Norine rank `1` is linearly equivalent to `2[p₁]`. -/
theorem linearlyEquiv_two_single_of_clutch_hyperelliptic
    {κ₁ : Type v} {κ₂ : Type w}
    (G₁ : DualGraph.{u, v} (Option κ₁)) (G₂ : DualGraph.{u, w} (Option κ₂))
    (hloop₁ : ∀ v, G₁.halfEdgeLink v v = 0) (hloop₂ : ∀ v, G₂.halfEdgeLink v v = 0)
    (hg₁ : 1 ≤ G₁.arithmeticGenus) (hg₂ : 1 ≤ G₂.arithmeticGenus)
    (hgen₁ : G₁.genus = 0) (hgen₂ : G₂.genus = 0)
    {D : (G₁.clutch G₂).Vertex → ℤ} (hdeg : divDeg D = 2)
    (hr : (G₁.clutch G₂).bakerNorineRank D = 1) :
    (G₁.clutch G₂).LinearlyEquiv D (2 • Pi.single (.inl (G₁.marking none)) 1) := by
  let p₁ := G₁.marking none
  let p₂ := G₂.marking none
  let R := (G₁.clutch G₂).reducedDiv (.inl p₁) D
  have hlinR : (G₁.clutch G₂).LinearlyEquiv D R := (G₁.clutch G₂).reducedDiv_linearlyEquiv _ D
  have hredR : (G₁.clutch G₂).IsReducedDiv (.inl p₁) R :=
    (G₁.clutch G₂).reducedDiv_isReducedDiv _ D
  have hdegR : divDeg R = 2 := by rw [← hlinR.divDeg_eq, hdeg]
  have hrR : (G₁.clutch G₂).bakerNorineRank R = 1 := by rw [← hlinR.bakerNorineRank_eq, hr]
  have hR_p1_ge : 1 ≤ R (.inl p₁) := by
    have hw : 0 ≤ (G₁.clutch G₂).bakerNorineRank (R - Pi.single (.inl p₁) 1) := by
      have := (G₁.clutch G₂).bakerNorineRank_sub_one_le_sub_single R (.inl p₁); omega
    have hred_sub : (G₁.clutch G₂).IsReducedDiv (.inl p₁) (R - Pi.single (.inl p₁) 1) := by
      refine ⟨fun x hx ↦ ?_, fun A hA hpA ↦ ?_⟩
      · simpa [Pi.single_eq_of_ne hx] using hredR.1 x hx
      · obtain ⟨u, huA, hlt⟩ := hredR.2 A hA hpA
        have hne : u ≠ .inl p₁ := fun h ↦ hpA (h ▸ huA)
        exact ⟨u, huA, by simpa [Pi.single_eq_of_ne hne] using hlt⟩
    have hnn := ((G₁.clutch G₂).bakerNorineRank_nonneg_iff_reducedDiv_nonneg (.inl p₁) _).mp hw
    rw [(G₁.clutch G₂).reducedDiv_eq_of_isReducedDiv (LinearlyEquiv.refl _ _) hred_sub] at hnn
    have := hnn (.inl p₁); simp at this; omega
  have hS_nn : 0 ≤ R - Pi.single (.inl p₁) 1 := fun x ↦ by
    by_cases hx : x = .inl p₁
    · subst hx; simp; omega
    · simpa [Pi.single_eq_of_ne hx] using hredR.1 x hx
  have hS_deg : divDeg (R - Pi.single (.inl p₁) 1) = 1 := by
    rw [divDeg_sub, hdegR, divDeg_single]; omega
  obtain ⟨u, huS⟩ := exists_single_of_nonneg_of_divDeg_eq_one hS_nn hS_deg
  have hu : R = Pi.single (.inl p₁) 1 + Pi.single u 1 := by rw [← huS]; abel
  have hnot_eff_right : ∀ (D₁ : G₁.Vertex → ℤ) (D₂ : G₂.Vertex → ℤ),
      G₁.reducedDiv p₁ D₁ p₁ = 0 → ¬ G₂.HasEffectiveLinearlyEquiv D₂ →
      ¬ (G₁.clutch G₂).HasEffectiveLinearlyEquiv (Sum.elim D₁ D₂) := by
    intro D₁ D₂ hr₁_zero hD₂_neff heff
    have hswap := (clutchSwapIso G₁ G₂).bakerNorineRank_comp (Sum.elim D₂ D₁)
    rw [(G₁.clutch G₂).bakerNorineRank_reindex, (G₂.clutch G₁).bakerNorineRank_reindex,
      show (Sum.elim D₂ D₁) ∘ (clutchSwapIso G₁ G₂).vertexEquiv = Sum.elim D₁ D₂ by
        ext (_ | _) <;> rfl] at hswap
    exact clutch_not_hasEffective_of_reducedDiv_eq_zero G₂ G₁ hD₂_neff hr₁_zero
      (((G₂.clutch G₁).bakerNorineRank_nonneg_iff _).mp
        (hswap ▸ ((G₁.clutch G₂).bakerNorineRank_nonneg_iff _).mpr heff))
  rcases u with v₁ | v₂
  · by_cases hv₁ : v₁ = p₁
    · subst hv₁; exact hlinR.trans (by rw [hu, two_smul])
    · obtain ⟨y₂, hy₂⟩ := exists_not_hasEffective_single_sub G₂ hloop₂ hgen₂ hg₂ p₂
      have hred_v₁ := isReducedDiv_single_of_clutch_reduced_left G₁ G₂ (hu ▸ hredR)
      have hr₁_zero : G₁.reducedDiv p₁ (Pi.single v₁ 1) p₁ = 0 := by
        rw [G₁.reducedDiv_eq_of_isReducedDiv (LinearlyEquiv.refl G₁ _) hred_v₁,
          Pi.single_eq_of_ne (Ne.symm hv₁)]
      have heff_R : (G₁.clutch G₂).HasEffectiveLinearlyEquiv (R - Pi.single (.inr y₂) 1) :=
        ((G₁.clutch G₂).le_bakerNorineRank_iff R zero_le_one).mp (by omega)
          (Pi.single (.inr y₂) 1) (fun z ↦ by by_cases hz : z = .inr y₂ <;> simp [hz])
          (divDeg_single _ 1)
      have hshift : (G₁.clutch G₂).LinearlyEquiv (R - Pi.single (.inr y₂) 1)
          (Sum.elim (Pi.single v₁ 1) (Pi.single p₂ 1 - Pi.single y₂ 1)) := by
        have h1 : R - Pi.single (.inr y₂) 1 =
            Sum.elim (Pi.single v₁ 1 + (1 : ℤ) • Pi.single p₁ 1)
              ((Pi.single p₂ 1 - Pi.single y₂ 1) - (1 : ℤ) • Pi.single p₂ 1) := by
          rw [hu]; ext (x | x) <;> simp only [Pi.sub_apply, Pi.add_apply, Sum.elim_inl,
            Sum.elim_inr, one_smul, Pi.single_apply, Sum.inl.injEq, Sum.inr.injEq,
            reduceCtorEq, ↓reduceIte] <;> split_ifs <;> omega
        rw [h1]
        exact (G₁.clutch_linearlyEquiv_shift G₂ (Pi.single v₁ 1)
          (Pi.single p₂ 1 - Pi.single y₂ 1) 1).symm
      obtain ⟨F, hF, hlinF⟩ := heff_R
      exact absurd ⟨F, hF, hshift.symm.trans hlinF⟩
        (hnot_eff_right (Pi.single v₁ 1) (Pi.single p₂ 1 - Pi.single y₂ 1) hr₁_zero hy₂)
  · by_cases hv₂ : v₂ = p₂
    · subst hv₂
      have hshift : (G₁.clutch G₂).LinearlyEquiv R (2 • Pi.single (.inl p₁) 1) := by
        have h1 : R = Sum.elim (Pi.single p₁ 1) (Pi.single p₂ 1) := by
          rw [hu]; ext (x | x) <;> simp [Pi.single_apply]
        have h2 : (2 : ℕ) • (Pi.single (.inl p₁) 1 : (G₁.clutch G₂).Vertex → ℤ) =
            Sum.elim (Pi.single p₁ 1 + (1 : ℤ) • Pi.single p₁ 1)
              (Pi.single p₂ 1 - (1 : ℤ) • Pi.single p₂ 1) := by
          ext (x | x) <;> simp only [Pi.smul_apply, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
            Pi.sub_apply, one_smul, Pi.single_apply, Sum.inl.injEq, reduceCtorEq, ↓reduceIte,
            nsmul_eq_mul, Nat.cast_ofNat] <;> split_ifs <;> omega
        rw [h1, h2]
        exact G₁.clutch_linearlyEquiv_shift G₂ (Pi.single p₁ 1) (Pi.single p₂ 1) 1
      exact hlinR.trans hshift
    · obtain ⟨y₁, hy₁⟩ := exists_not_hasEffective_single_sub G₁ hloop₁ hgen₁ hg₁ p₁
      have hred_v₂ := isReducedDiv_single_of_clutch_reduced_right G₁ G₂ (hu ▸ hredR)
      have hr₂_zero : G₂.reducedDiv p₂ (Pi.single v₂ 1) p₂ = 0 := by
        rw [G₂.reducedDiv_eq_of_isReducedDiv (LinearlyEquiv.refl G₂ _) hred_v₂,
          Pi.single_eq_of_ne (Ne.symm hv₂)]
      have heff_R : (G₁.clutch G₂).HasEffectiveLinearlyEquiv (R - Pi.single (.inl y₁) 1) :=
        ((G₁.clutch G₂).le_bakerNorineRank_iff R zero_le_one).mp (by omega)
          (Pi.single (.inl y₁) 1) (fun z ↦ by by_cases hz : z = .inl y₁ <;> simp [hz])
          (divDeg_single _ 1)
      have hEq : R - Pi.single (.inl y₁) 1 =
          Sum.elim (Pi.single p₁ 1 - Pi.single y₁ 1) (Pi.single v₂ 1) := by
        rw [hu]; ext (x | x) <;> simp only [Pi.sub_apply, Pi.add_apply, Sum.elim_inl,
          Sum.elim_inr, Pi.single_apply, Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq, ↓reduceIte] <;> split_ifs <;> omega
      rw [hEq] at heff_R
      exact absurd heff_R (clutch_not_hasEffective_of_reducedDiv_eq_zero G₁ G₂ hy₁ hr₂_zero)

end BridgeClutchingRank

section CutValence

/-- Every proper nonempty cut of a bridge-free dual graph has cut valence `≥ 2`. -/
theorem two_le_cutValence_of_isBridgeFree {κ : Type v} (H : DualGraph.{u, v} κ)
    (hbf : H.IsBridgeFree) {S : Finset H.Vertex} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    2 ≤ H.cutValence S := by
  have hpos := H.cutValence_pos_of_nonempty_of_compl_nonempty hS hSc
  by_contra hlt
  have h1 : H.cutValence S = 1 := by omega
  have hcard : (univ.filter fun p : H.Edge × Fin 2 ↦
      H.endpoint p.1 p.2 ∈ S ∧ H.endpoint p.1 p.2.rev ∈ Sᶜ).card = 1 := by
    have hEq : H.cutValence S = (univ.filter fun p : H.Edge × Fin 2 ↦
        H.endpoint p.1 p.2 ∈ S ∧ H.endpoint p.1 p.2.rev ∈ Sᶜ).card := by
      rw [H.cutValence_def]
      simp_rw [halfEdgeLink_def]
      have hbi : ∑ u ∈ S, ∑ w ∈ Sᶜ,
            (univ.filter fun p : H.Edge × Fin 2 ↦
              H.endpoint p.1 p.2 = u ∧ H.endpoint p.1 p.2.rev = w).card =
          ((S ×ˢ Sᶜ).biUnion fun uw ↦ univ.filter fun p : H.Edge × Fin 2 ↦
              H.endpoint p.1 p.2 = uw.1 ∧ H.endpoint p.1 p.2.rev = uw.2).card := by
        rw [← sum_product', card_biUnion]
        intro uw₁ _ uw₂ _ hne
        exact Finset.disjoint_left.mpr fun p h1 h2 ↦ hne (Prod.ext
          ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1)
          ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2))
      rw [hbi]; congr 1; ext p
      simp only [mem_biUnion, mem_product, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨⟨u, w⟩, ⟨hu, hw⟩, h1, h2⟩ ↦ ⟨h1 ▸ hu, h2 ▸ hw⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨_, _⟩, ⟨h1, h2⟩, rfl, rfl⟩⟩
    omega
  obtain ⟨⟨e, i⟩, hmem⟩ := Finset.card_eq_one.mp hcard
  have hmem' : (e, i) ∈ univ.filter (fun p : H.Edge × Fin 2 ↦
      H.endpoint p.1 p.2 ∈ S ∧ H.endpoint p.1 p.2.rev ∈ Sᶜ) := by
    rw [hmem]; exact mem_singleton_self _
  have ⟨hiS, hiSc⟩ := (mem_filter.mp hmem').2
  apply hbf e
  rw [H.isBridge_iff_exists_sep e]
  refine ⟨fun v ↦ decide (v ∈ S), ?_, fun e' he' ↦ ?_⟩
  · fin_cases i
    · change H.endpoint e 0 ∈ S at hiS
      have h1 : H.endpoint e 1 ∉ S := mem_compl.mp hiSc
      simp [hiS, h1]
    · change H.endpoint e 1 ∈ S at hiS
      have h0 : H.endpoint e 0 ∉ S := mem_compl.mp hiSc
      simp [hiS, h0]
  · by_contra hne
    have hcases : (H.endpoint e' 0 ∈ S ∧ H.endpoint e' 1 ∈ Sᶜ) ∨
        (H.endpoint e' 1 ∈ S ∧ H.endpoint e' 0 ∈ Sᶜ) := by
      by_cases h0 : H.endpoint e' 0 ∈ S <;> by_cases h1 : H.endpoint e' 1 ∈ S <;>
        simp [h0, h1] at hne ⊢
    rcases hcases with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · have hp : (e', (0 : Fin 2)) ∈ ({(e, i)} : Finset _) := by
        rw [← hmem]; exact mem_filter.mpr ⟨mem_univ _, h0, h1⟩
      exact he' (congrArg Prod.fst (mem_singleton.mp hp))
    · have hp : (e', (1 : Fin 2)) ∈ ({(e, i)} : Finset _) := by
        rw [← hmem]; exact mem_filter.mpr ⟨mem_univ _, h1, h0⟩
      exact he' (congrArg Prod.fst (mem_singleton.mp hp))

private lemma exists_cut_of_bakerNorineRank_eq_one_add_single {κ : Type v}
    (J : DualGraph.{u, v} κ) (hbf : J.IsBridgeFree) {u₀ u₁ : J.Vertex} (hne : u₀ ≠ u₁)
    (hr : J.bakerNorineRank (Pi.single u₀ 1 + Pi.single u₁ 1) = 1)
    {w : J.Vertex} (hwu₀ : w ≠ u₀) (hwu₁ : w ≠ u₁) :
    ∃ A : Finset J.Vertex, w ∉ A ∧ u₀ ∈ A ∧ u₁ ∈ A ∧
      (∑ z ∈ Aᶜ, J.halfEdgeLink u₀ z = 1) ∧
      (∑ z ∈ Aᶜ, J.halfEdgeLink u₁ z = 1) ∧
      (∀ x ∈ A, x ≠ u₀ → x ≠ u₁ → ∑ z ∈ Aᶜ, J.halfEdgeLink x z = 0) := by
  let R : J.Vertex → ℤ := Pi.single u₀ 1 + Pi.single u₁ 1
  have hnot_red : ¬ J.IsReducedDiv w R := by
    intro hred
    have hsub_red : J.IsReducedDiv w (R - Pi.single w 1) := by
      refine ⟨fun x hx ↦ ?_, fun A hA hwA ↦ ?_⟩
      · simp only [Pi.sub_apply, Pi.single_eq_of_ne hx, sub_zero, R, Pi.add_apply]
        have h1 : (0 : ℤ) ≤ (Pi.single u₀ 1 : J.Vertex → ℤ) x := by
          by_cases h : x = u₀ <;> simp [h]
        have h2 : (0 : ℤ) ≤ (Pi.single u₁ 1 : J.Vertex → ℤ) x := by
          by_cases h : x = u₁ <;> simp [h]
        omega
      · obtain ⟨x, hxA, hlt⟩ := hred.2 A hA hwA
        have hxw : x ≠ w := fun h ↦ hwA (h ▸ hxA)
        exact ⟨x, hxA, by simpa [Pi.single_eq_of_ne hxw] using hlt⟩
    have hw_nn : 0 ≤ J.bakerNorineRank (R - Pi.single w 1) := by
      have := J.bakerNorineRank_sub_one_le_sub_single R w
      have hrR : J.bakerNorineRank R = 1 := hr
      omega
    have hnn := (J.bakerNorineRank_nonneg_iff_reducedDiv_nonneg w _).mp hw_nn
    rw [J.reducedDiv_eq_of_isReducedDiv (LinearlyEquiv.refl J _) hsub_red] at hnn
    have hw0 := hnn w
    simp [R, Pi.single_eq_of_ne hwu₀, Pi.single_eq_of_ne hwu₁] at hw0
  have hR_nn : ∀ x, x ≠ w → 0 ≤ R x := fun x _ ↦ by
    simp only [R, Pi.add_apply]
    have h1 : (0 : ℤ) ≤ (Pi.single u₀ 1 : J.Vertex → ℤ) x := by
      by_cases h : x = u₀ <;> simp [h]
    have h2 : (0 : ℤ) ≤ (Pi.single u₁ 1 : J.Vertex → ℤ) x := by
      by_cases h : x = u₁ <;> simp [h]
    omega
  have hfail : ¬ ∀ A : Finset J.Vertex, A.Nonempty → w ∉ A →
      ∃ x ∈ A, R x < ∑ z ∈ Aᶜ, (J.halfEdgeLink x z : ℤ) :=
    fun h ↦ hnot_red ⟨hR_nn, h⟩
  push Not at hfail
  obtain ⟨A, hA_ne, hwA, hle_all⟩ := hfail
  have hAc_ne : Aᶜ.Nonempty := ⟨w, mem_compl.mpr hwA⟩
  have hcut_ge2 : 2 ≤ J.cutValence A := two_le_cutValence_of_isBridgeFree J hbf hA_ne hAc_ne
  have hsum_le : (J.cutValence A : ℤ) ≤ ∑ x ∈ A, R x := by
    rw [J.cutValence_def, Nat.cast_sum]
    exact sum_le_sum fun x hx ↦ by rw [Nat.cast_sum]; exact hle_all x hx
  have hsum_R : ∑ x ∈ A, R x =
      (if u₀ ∈ A then (1 : ℤ) else 0) + (if u₁ ∈ A then (1 : ℤ) else 0) := by
    simp only [R, Pi.add_apply, sum_add_distrib, Pi.single_apply, Finset.sum_ite_eq']
  have hu₀A : u₀ ∈ A := by
    by_contra h; simp [h] at hsum_R
    by_cases h1 : u₁ ∈ A <;> simp [h1] at hsum_R <;> omega
  have hu₁A : u₁ ∈ A := by
    by_contra h; simp [h, hu₀A] at hsum_R; omega
  have hcut_eq2 : J.cutValence A = 2 := by simp [hu₀A, hu₁A] at hsum_R; omega
  have hle_nat : ∀ x ∈ A, ((∑ z ∈ Aᶜ, J.halfEdgeLink x z : ℕ) : ℤ) ≤ R x := fun x hx ↦ by
    rw [Nat.cast_sum]; exact hle_all x hx
  have hu₀_le : ∑ z ∈ Aᶜ, J.halfEdgeLink u₀ z ≤ 1 := by
    have h0 : ((∑ z ∈ Aᶜ, J.halfEdgeLink u₀ z : ℕ) : ℤ) ≤ 1 := by
      simpa only [R, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne, add_zero] using
        hle_nat u₀ hu₀A
    exact_mod_cast h0
  have hu₁_le : ∑ z ∈ Aᶜ, J.halfEdgeLink u₁ z ≤ 1 := by
    have h1 : ((∑ z ∈ Aᶜ, J.halfEdgeLink u₁ z : ℕ) : ℤ) ≤ 1 := by
      simpa only [R, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne.symm,
        zero_add] using hle_nat u₁ hu₁A
    exact_mod_cast h1
  have hother_eq0 : ∀ x ∈ A, x ≠ u₀ → x ≠ u₁ → ∑ z ∈ Aᶜ, J.halfEdgeLink x z = 0 := by
    intro x hx h0 h1
    have hle0 : ((∑ z ∈ Aᶜ, J.halfEdgeLink x z : ℕ) : ℤ) ≤ 0 := by
      simpa only [R, Pi.add_apply, Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1,
        add_zero] using hle_nat x hx
    have hnat : ∑ z ∈ Aᶜ, J.halfEdgeLink x z ≤ 0 := by exact_mod_cast hle0
    omega
  have hsplit : J.cutValence A =
      (∑ z ∈ Aᶜ, J.halfEdgeLink u₀ z) + (∑ z ∈ Aᶜ, J.halfEdgeLink u₁ z) := by
    rw [J.cutValence_def, ← sum_subset
      (Finset.insert_subset hu₀A (Finset.singleton_subset_iff.mpr hu₁A))
      (fun x hx hnot ↦ hother_eq0 x hx
        (fun h ↦ hnot (by simp [h])) (fun h ↦ hnot (by simp [h]))),
      sum_pair hne]
  exact ⟨A, hwA, hu₀A, hu₁A, by omega, by omega, hother_eq0⟩

/-- **Pigeonhole valence inequality for a hyperelliptic degree-`2` reduced divisor on a loopless
2-edge-connected graph:** if `J` is loopless and bridge-free, and `R = [u₀] + [u₁]` (`u₀ ≠ u₁`)
has `J.bakerNorineRank R = 1`, then `J.valence u₀ ≤ J.valence u₁`. -/
theorem valence_le_of_bakerNorineRank_eq_one_add_single {κ : Type v}
    (J : DualGraph.{u, v} κ) (hloop : ∀ u, J.halfEdgeLink u u = 0)
    (hbf : J.IsBridgeFree) {u₀ u₁ : J.Vertex} (hne : u₀ ≠ u₁)
    (hr : J.bakerNorineRank (Pi.single u₀ 1 + Pi.single u₁ 1) = 1) :
    J.valence u₀ ≤ J.valence u₁ := by
  have hex_cut : ∀ w : J.Vertex, w ≠ u₀ → w ≠ u₁ →
      ∃ A : Finset J.Vertex, w ∉ A ∧ u₀ ∈ A ∧ u₁ ∈ A ∧
        (∑ z ∈ Aᶜ, J.halfEdgeLink u₀ z = 1) ∧
        (∑ z ∈ Aᶜ, J.halfEdgeLink u₁ z = 1) ∧
        (∀ x ∈ A, x ≠ u₀ → x ≠ u₁ → ∑ z ∈ Aᶜ, J.halfEdgeLink x z = 0) :=
    fun _ hwu₀ hwu₁ ↦ exists_cut_of_bakerNorineRank_eq_one_add_single J hbf hne hr hwu₀ hwu₁
  have hlink_le1 : ∀ w : J.Vertex, w ≠ u₁ → 0 < J.halfEdgeLink u₀ w →
      J.halfEdgeLink u₀ w = 1 := by
    intro w hwu₁ hpos
    have hwu₀ : w ≠ u₀ := fun h ↦ by subst h; rw [hloop] at hpos; omega
    obtain ⟨A, hwA, _, _, hout₀, _, _⟩ := hex_cut w hwu₀ hwu₁
    have hle := Finset.single_le_sum (f := fun z ↦ J.halfEdgeLink u₀ z)
      (fun _ _ ↦ Nat.zero_le _) (mem_compl.mpr hwA)
    omega
  let N₀ : Finset J.Vertex := univ.filter fun w ↦ w ≠ u₁ ∧ 0 < J.halfEdgeLink u₀ w
  have hval₀ : J.valence u₀ = J.halfEdgeLink u₀ u₁ + N₀.card := by
    rw [← J.sum_halfEdgeLink_eq_valence u₀, ← Finset.add_sum_erase univ _ (mem_univ u₁)]
    congr 1
    rw [← sum_filter_add_sum_filter_not (univ.erase u₁)
      (fun w ↦ 0 < J.halfEdgeLink u₀ w)]
    have hzero : ∑ w ∈ (univ.erase u₁).filter (fun w ↦ ¬ 0 < J.halfEdgeLink u₀ w),
        J.halfEdgeLink u₀ w = 0 :=
      sum_eq_zero fun w hw ↦ Nat.eq_zero_of_not_pos (mem_filter.mp hw).2
    rw [hzero, add_zero]
    have hfilt : (univ.erase u₁).filter (fun w ↦ 0 < J.halfEdgeLink u₀ w) = N₀ := by
      ext w; simp [N₀]
    rw [hfilt, Finset.card_eq_sum_ones]
    exact sum_congr rfl fun w hw ↦ hlink_le1 w (mem_filter.mp hw).2.1 (mem_filter.mp hw).2.2
  let H₁ : Finset (J.Edge × Fin 2) :=
    univ.filter fun p ↦ J.endpoint p.1 p.2 = u₁ ∧ J.endpoint p.1 p.2.rev ≠ u₀
  have hval₁ : J.valence u₁ = J.halfEdgeLink u₀ u₁ + H₁.card := by
    rw [J.halfEdgeLink_comm u₀ u₁, J.valence_def, halfEdgeLink_def,
      ← card_filter_add_card_filter_not (s := univ.filter fun p : J.Edge × Fin 2 ↦
        J.endpoint p.1 p.2 = u₁) (fun p ↦ J.endpoint p.1 p.2.rev = u₀)]
    congr 1
    · congr 1; ext p; simp
    · congr 1; ext p; simp [H₁]
  have hex_cut_N₀ : ∀ w ∈ N₀, ∃ A : Finset J.Vertex,
      w ∉ A ∧ u₀ ∈ A ∧ u₁ ∈ A ∧
      (∑ z ∈ Aᶜ, J.halfEdgeLink u₀ z = 1) ∧
      (∑ z ∈ Aᶜ, J.halfEdgeLink u₁ z = 1) ∧
      (∀ x ∈ A, x ≠ u₀ → x ≠ u₁ → ∑ z ∈ Aᶜ, J.halfEdgeLink x z = 0) := fun w hw ↦
    hex_cut w
      (fun h ↦ by subst h; have := (mem_filter.mp hw).2.2; rw [hloop] at this; omega)
      (mem_filter.mp hw).2.1
  choose A hA_w hA_u₀ hA_u₁ hA_out₀ hA_out₁ hA_other using hex_cut_N₀
  have hex_edge : ∀ (w : J.Vertex) (hw : w ∈ N₀),
      ∃ p ∈ H₁, J.endpoint p.1 p.2.rev ∈ (A w hw)ᶜ := by
    intro w hw
    have hpos : 0 < ∑ z ∈ (A w hw)ᶜ, J.halfEdgeLink u₁ z := by rw [hA_out₁ w hw]; omega
    obtain ⟨z, hzAc, hlink_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    have hcard_pos : 0 < (univ.filter fun p : J.Edge × Fin 2 ↦
        J.endpoint p.1 p.2 = u₁ ∧ J.endpoint p.1 p.2.rev = z).card := by
      rw [← halfEdgeLink_def]; exact Nat.pos_of_ne_zero hlink_pos
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard_pos
    have ⟨hp1, hp2⟩ := (mem_filter.mp hp).2
    have hz_ne_u₀ : z ≠ u₀ := fun h ↦ (mem_compl.mp hzAc) (h ▸ hA_u₀ w hw)
    exact ⟨p, mem_filter.mpr ⟨mem_univ _, hp1, hp2.symm ▸ hz_ne_u₀⟩, hp2 ▸ hzAc⟩
  choose φ hφ_mem hφ_Ac using hex_edge
  have hcard_le : N₀.card ≤ H₁.card := by
    let ψ : N₀ → H₁ := fun x ↦ ⟨φ x.1 x.2, hφ_mem x.1 x.2⟩
    have hinj : Function.Injective ψ := by
      rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ hEq
      have hφ_eq : φ w₁ hw₁ = φ w₂ hw₂ := congrArg Subtype.val hEq
      apply Subtype.ext
      by_contra hw_ne
      let A₁ := A w₁ hw₁
      let A₂ := A w₂ hw₂
      have hw₂_A₁ : w₂ ∈ A₁ := by
        by_contra hnot
        have hsum_ge : J.halfEdgeLink u₀ w₁ + J.halfEdgeLink u₀ w₂ ≤
            ∑ z ∈ A₁ᶜ, J.halfEdgeLink u₀ z := by
          rw [← sum_pair hw_ne]
          exact sum_le_sum_of_subset (Finset.insert_subset (mem_compl.mpr (hA_w w₁ hw₁))
            (Finset.singleton_subset_iff.mpr (mem_compl.mpr hnot)))
        have h1 := (mem_filter.mp hw₁).2.2
        have h2 := (mem_filter.mp hw₂).2.2
        have hout := hA_out₀ w₁ hw₁
        change ∑ z ∈ A₁ᶜ, J.halfEdgeLink u₀ z = 1 at hout
        omega
      let S : Finset J.Vertex := A₁ \ A₂
      have hS_ne : S.Nonempty := ⟨w₂, mem_sdiff.mpr ⟨hw₂_A₁, hA_w w₂ hw₂⟩⟩
      have hSc_ne : Sᶜ.Nonempty :=
        ⟨u₀, mem_compl.mpr fun h ↦ (mem_sdiff.mp h).2 (hA_u₀ w₂ hw₂)⟩
      have hcut_ge2 : 2 ≤ J.cutValence S := two_le_cutValence_of_isBridgeFree J hbf hS_ne hSc_ne
      have hcut_le1 : J.cutValence S ≤ 1 := by
        rw [J.cutValence_def]
        have hzero_ne_u₀ : ∀ x ∈ S, ∀ z ∈ Sᶜ, z ≠ u₀ → J.halfEdgeLink x z = 0 := by
          intro x hx z hz hzu₀
          have hxA₁ : x ∈ A₁ := (mem_sdiff.mp hx).1
          have hxA₂ : x ∉ A₂ := (mem_sdiff.mp hx).2
          have hxu₀ : x ≠ u₀ := fun h ↦ hxA₂ (h ▸ hA_u₀ w₂ hw₂)
          have hxu₁ : x ≠ u₁ := fun h ↦ hxA₂ (h ▸ hA_u₁ w₂ hw₂)
          by_cases hzA₁ : z ∈ A₁
          · have hzA₂ : z ∈ A₂ := by
              by_contra hnot; exact (mem_compl.mp hz) (mem_sdiff.mpr ⟨hzA₁, hnot⟩)
            by_cases hzu₁ : z = u₁
            · let a := J.endpoint (φ w₂ hw₂).1 (φ w₂ hw₂).2.rev
              have ha_A₂c : a ∈ A₂ᶜ := hφ_Ac w₂ hw₂
              have ha_A₁c : a ∈ A₁ᶜ := by
                dsimp only [a]; rw [← hφ_eq]; exact hφ_Ac w₁ hw₁
              have hax : a ≠ x := fun h ↦ (mem_compl.mp ha_A₁c) (h ▸ hxA₁)
              have ha_pos : 0 < J.halfEdgeLink u₁ a := by
                rw [halfEdgeLink_def]
                exact Finset.card_pos.mpr ⟨φ w₂ hw₂,
                  mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (hφ_mem w₂ hw₂)).2.1, rfl⟩⟩
              have hsum_ge : J.halfEdgeLink u₁ a + J.halfEdgeLink u₁ x ≤
                  ∑ y ∈ A₂ᶜ, J.halfEdgeLink u₁ y := by
                rw [← sum_pair hax]
                exact sum_le_sum_of_subset (Finset.insert_subset ha_A₂c
                  (Finset.singleton_subset_iff.mpr (mem_compl.mpr hxA₂)))
              have hout := hA_out₁ w₂ hw₂
              change ∑ y ∈ A₂ᶜ, J.halfEdgeLink u₁ y = 1 at hout
              rw [hzu₁, J.halfEdgeLink_comm]; omega
            · have h0 : ∑ y ∈ A₂ᶜ, J.halfEdgeLink z y = 0 :=
                hA_other w₂ hw₂ z hzA₂ hzu₀ hzu₁
              have hle := Finset.single_le_sum (f := fun y ↦ J.halfEdgeLink z y)
                (fun _ _ ↦ Nat.zero_le _) (mem_compl.mpr hxA₂)
              rw [J.halfEdgeLink_comm]; omega
          · have h0 : ∑ y ∈ A₁ᶜ, J.halfEdgeLink x y = 0 :=
              hA_other w₁ hw₁ x hxA₁ hxu₀ hxu₁
            have hle := Finset.single_le_sum (f := fun y ↦ J.halfEdgeLink x y)
              (fun _ _ ↦ Nat.zero_le _) (mem_compl.mpr hzA₁)
            omega
        calc ∑ x ∈ S, ∑ z ∈ Sᶜ, J.halfEdgeLink x z
            = ∑ x ∈ S, J.halfEdgeLink x u₀ :=
              sum_congr rfl fun x hx ↦ by
                rw [sum_eq_single u₀ (fun z hz hne0 ↦ hzero_ne_u₀ x hx z hz hne0)
                  (fun h ↦ False.elim (h (mem_compl.mpr fun h' ↦
                    (mem_sdiff.mp h').2 (hA_u₀ w₂ hw₂))))]
          _ = ∑ x ∈ S, J.halfEdgeLink u₀ x :=
              sum_congr rfl fun x _ ↦ J.halfEdgeLink_comm x u₀
          _ ≤ ∑ x ∈ A₂ᶜ, J.halfEdgeLink u₀ x :=
              sum_le_sum_of_subset fun x hx ↦ mem_compl.mpr (mem_sdiff.mp hx).2
          _ = 1 := hA_out₀ w₂ hw₂
      omega
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective ψ hinj
  omega

end CutValence

example : 2 ≤ thetaGraph.cutValence ({(0 : Fin 2)} : Finset thetaGraph.Vertex) :=
  two_le_cutValence_of_isBridgeFree thetaGraph isBridgeFree_thetaGraph
    (singleton_nonempty 0) ⟨1, mem_compl.mpr (by decide)⟩

end PaperLib.DualGraph
