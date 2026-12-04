/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.PositiveSphere.Basic
public import PaperLib.Analysis.Normed.PositiveSphere.LpComplex
public import PaperLib.Topology.Homeomorph.CompactOpen
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Ordered

import PaperLib.Topology.ContinuousMap.BanachStone
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Topology.UrysohnsLemma

/-!
# Tingley-Type Isometric Extension on Positive Unit Spheres of $C(K, \mathbb{R})$ and $L^\infty$

This module proves that every surjective isometry between the positive unit spheres of spaces of
real continuous functions on compact Hausdorff spaces is induced by a unique homeomorphism of the
underlying compact spaces, and hence extends uniquely to a real-linear isometric order isomorphism.
Transporting via the Gelfand transform on commutative $C^*$-algebras yields the corresponding
positive-sphere extension theorem on complex $L^\infty$ spaces for arbitrary measures.

1. **Positive-sphere extension on `C(K, ℝ)` (`namespace ContinuousMap`)**:
   - `ContinuousMap.existsUnique_homeomorph_of_positiveUnitSphere`: every surjective isometry
     `Δ : NormedSpace.positiveUnitSphere C(K₁, ℝ) → NormedSpace.positiveUnitSphere C(K₂, ℝ)`
     is given by composition `(Δ f).1 = f.1.comp φ.toContinuousMap` along a unique homeomorphism
     `φ : K₂ ≃ₜ K₁`.
   - `ContinuousMap.existsUnique_linearIsometryEquiv_of_positiveUnitSphere`: `Δ` extends uniquely
     to a surjective real-linear isometric order isomorphism `T : C(K₁, ℝ) ≃ₗᵢ[ℝ] C(K₂, ℝ)`.
2. **Transport to `Lp ℂ ∞ μ` (`namespace MeasureTheory.Lp`)**:
   - `MeasureTheory.Lp.existsUnique_starAlgEquiv_of_positiveUnitSphere`: every surjective isometry
     between the positive unit spheres of `Lp ℂ ∞ μ` and `Lp ℂ ∞ ν` extends uniquely to a
     `ℂ`-algebra `*`-isomorphism `Lp ℂ ∞ μ ≃⋆ₐ[ℂ] Lp ℂ ∞ ν`.
   - `MeasureTheory.Lp.existsUnique_isComplexLinearIsometricOrderIso_of_positiveUnitSphere_top`:
     unique extension to a complex-linear isometric order isomorphism
     `Lp ℂ ∞ μ ≃ₗᵢ[ℂ] Lp ℂ ∞ ν`.

## Main declarations

* `ContinuousMap.existsUnique_homeomorph_of_positiveUnitSphere`
* `ContinuousMap.existsUnique_linearIsometryEquiv_of_positiveUnitSphere`
* `MeasureTheory.Lp.existsUnique_starAlgEquiv_of_positiveUnitSphere`
* `MeasureTheory.Lp.existsUnique_isComplexLinearIsometricOrderIso_of_positiveUnitSphere_top`
-/

public section

open Set

namespace ContinuousMap

private def zeroMinSet (X : Type*) [TopologicalSpace X] : Set C(X, ℝ) :=
  {g : C(X, ℝ) | (∀ x : X, g x ∈ Icc (0 : ℝ) 1) ∧ ∃ x : X, g x = 0}

private def halfZeroMinSet (X : Type*) [TopologicalSpace X] : Set C(X, ℝ) :=
  {g : C(X, ℝ) | (∀ x : X, g x ∈ Icc (0 : ℝ) (2⁻¹ : ℝ)) ∧ ∃ x : X, g x = 0}

private noncomputable def zeroMemZeroMinSet (X : Type*) [TopologicalSpace X] [Nonempty X] :
    zeroMinSet X :=
  ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, Classical.arbitrary X, rfl⟩

private noncomputable def zeroMemHalfZeroMinSet (X : Type*) [TopologicalSpace X] [Nonempty X] :
    halfZeroMinSet X :=
  ⟨0, fun _ ↦ ⟨le_rfl, by norm_num⟩, Classical.arbitrary X, rfl⟩

private def halfToZeroMin {X : Type*} [TopologicalSpace X] (u : halfZeroMinSet X) :
    zeroMinSet X :=
  ⟨u.1, fun x ↦ ⟨(u.2.1 x).1, (u.2.1 x).2.trans (by norm_num)⟩, u.2.2⟩

private lemma exists_upperBound_halfZeroMinSet_iff {X : Type*} [TopologicalSpace X] [Nonempty X]
    (s : Finset (halfZeroMinSet X)) :
    (∃ w : halfZeroMinSet X, ∀ g ∈ s, g ≤ w) ↔ ∃ x : X, ∀ g ∈ s, g.1 x = 0 := by
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨x₀, hx₀⟩ ↦ ?_⟩
  · obtain ⟨x₀, hx₀⟩ := w.2.2
    refine ⟨x₀, fun g hg ↦ le_antisymm ?_ (g.2.1 x₀).1⟩
    have hgx : g.1 x₀ ≤ w.1 x₀ := hw g hg x₀
    rwa [hx₀] at hgx
  · rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨zeroMemHalfZeroMinSet X, fun _ hg ↦ (Finset.notMem_empty _ hg).elim⟩
    · let w₀ : C(X, ℝ) := s.sup' hs Subtype.val
      have hw_bdd : ∀ x : X, w₀ x ∈ Icc (0 : ℝ) 2⁻¹ := by
        refine Finset.sup'_induction (p := fun u : C(X, ℝ) ↦ ∀ x : X, u x ∈ Icc (0 : ℝ) 2⁻¹)
          hs Subtype.val (fun a ha b hb x ↦ ?_) fun g _ ↦ g.2.1
        rw [ContinuousMap.sup_apply]
        exact ⟨le_max_of_le_left (ha x).1, max_le (ha x).2 (hb x).2⟩
      have hw_zero : w₀ x₀ = 0 := by
        refine Finset.sup'_induction (p := fun u : C(X, ℝ) ↦ u x₀ = 0)
          hs Subtype.val (fun a ha b hb ↦ ?_) fun g hg ↦ hx₀ g hg
        rw [ContinuousMap.sup_apply, ha, hb, max_self]
      exact ⟨⟨w₀, hw_bdd, x₀, hw_zero⟩, fun g hg ↦ Finset.le_sup' (f := Subtype.val) hg⟩

section SingleCompact

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

private lemma urysohn_zero_one [T2Space K] {A B : Set K}
    (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B) :
    ∃ η : C(K, ℝ), (∀ x ∈ A, η x = 0) ∧ (∀ x ∈ B, η x = 1) ∧ ∀ x : K, η x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨η, hA0, hB1, hbdd⟩ := exists_continuous_zero_one_of_isClosed hA hB hd
  exact ⟨η, fun x hx ↦ hA0 hx, fun x hx ↦ hB1 hx, hbdd⟩

private lemma mem_positiveUnitSphere_continuousMap_iff [Nonempty K] {f : C(K, ℝ)} :
    f ∈ NormedSpace.positiveUnitSphere C(K, ℝ) ↔
      (∀ x : K, f x ∈ Icc (0 : ℝ) 1) ∧ ∃ x : K, f x = 1 := by
  rw [NormedSpace.mem_positiveUnitSphere_iff]
  refine ⟨fun ⟨hnorm, hnonneg⟩ ↦ ⟨fun x ↦ ⟨hnonneg x, ?_⟩, ?_⟩,
    fun ⟨hbdd, x₀, hx₀⟩ ↦ ⟨?_, fun x ↦ (hbdd x).1⟩⟩
  · exact (Real.le_norm_self (f x)).trans (hnorm ▸ f.norm_coe_le_norm x)
  · obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty f.continuous.continuousOn
    refine ⟨x₀, le_antisymm ((Real.le_norm_self _).trans (hnorm ▸ f.norm_coe_le_norm x₀)) ?_⟩
    rw [← hnorm]
    refine (ContinuousMap.norm_le f (hnonneg x₀)).mpr fun x ↦ ?_
    change ‖f x‖ ≤ f x₀
    have hfx : 0 ≤ f x := hnonneg x
    rw [Real.norm_of_nonneg hfx]
    exact hx₀ (mem_univ x)
  · refine le_antisymm ((ContinuousMap.norm_le f zero_le_one).mpr fun x ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (hbdd x).1]; exact (hbdd x).2
    · simpa only [hx₀, norm_one] using f.norm_coe_le_norm x₀

private lemma eq_one_iff_forall_Ioo_exists_dist_le [T2Space K] [Nonempty K]
    (u : NormedSpace.positiveUnitSphere C(K, ℝ)) :
    u.1 = 1 ↔ ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ f : NormedSpace.positiveUnitSphere C(K, ℝ),
      ∃ z : NormedSpace.positiveUnitSphere C(K, ℝ), dist u z ≤ ε ∧ dist z f ≤ 1 - ε := by
  refine ⟨fun hu ε ⟨hε0, hε1⟩ f ↦ ?_, fun hprop ↦ ?_⟩
  · obtain ⟨hf_bdd, x₁, hx₁⟩ := mem_positiveUnitSphere_continuousMap_iff.mp f.2
    let z₀ : C(K, ℝ) := (1 - ε) • (1 : C(K, ℝ)) + ε • f.1
    have hz_mem : z₀ ∈ NormedSpace.positiveUnitSphere C(K, ℝ) := by
      refine mem_positiveUnitSphere_continuousMap_iff.mpr ⟨fun x ↦ ?_, x₁, ?_⟩
      · change (1 - ε) * 1 + ε * f.1 x ∈ Icc 0 1
        exact ⟨by nlinarith [(hf_bdd x).1], by nlinarith [(hf_bdd x).2]⟩
      · change (1 - ε) * 1 + ε * f.1 x₁ = 1; rw [hx₁]; ring
    refine ⟨⟨z₀, hz_mem⟩, ?_, ?_⟩
    · rw [Subtype.dist_eq, dist_eq_norm, hu]
      refine (ContinuousMap.norm_le _ hε0.le).mpr fun x ↦ ?_
      have hval : (1 - z₀) x = ε * (1 - f.1 x) := by
        change 1 - ((1 - ε) * 1 + ε * f.1 x) = ε * (1 - f.1 x); ring
      rw [hval, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [(hf_bdd x).2])]
      nlinarith [(hf_bdd x).1]
    · rw [Subtype.dist_eq, dist_eq_norm]
      refine (ContinuousMap.norm_le _ (sub_nonneg.mpr hε1.le)).mpr fun x ↦ ?_
      have hval : (z₀ - f.1) x = (1 - ε) * (1 - f.1 x) := by
        change ((1 - ε) * 1 + ε * f.1 x) - f.1 x = (1 - ε) * (1 - f.1 x); ring
      rw [hval, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [(hf_bdd x).2])]
      nlinarith [(hf_bdd x).1]
  · obtain ⟨hu_bdd, -⟩ := mem_positiveUnitSphere_continuousMap_iff.mp u.2
    by_contra hu_ne
    have hex : ∃ x₀ : K, u.1 x₀ < 1 := by
      by_contra hno; push Not at hno
      exact hu_ne (ContinuousMap.ext fun x ↦ le_antisymm (hu_bdd x).2 (hno x))
    obtain ⟨x₀, hx₀⟩ := hex
    set ε : ℝ := (1 - u.1 x₀) / 2 with hε_def
    have hε : ε ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [(hu_bdd x₀).1]⟩
    let B : Set K := {x : K | 1 - ε ≤ u.1 x}
    have hdisj : Disjoint B ({x₀} : Set K) := by
      rw [disjoint_singleton_right]; change ¬ (1 - ε ≤ u.1 x₀); linarith
    obtain ⟨f₀, hf₀B, hf₀x₀, hf₀_bdd⟩ :=
      urysohn_zero_one (isClosed_le continuous_const u.1.continuous) isClosed_singleton hdisj
    let f : NormedSpace.positiveUnitSphere C(K, ℝ) :=
      ⟨f₀, mem_positiveUnitSphere_continuousMap_iff.mpr ⟨hf₀_bdd, x₀, hf₀x₀ x₀ rfl⟩⟩
    obtain ⟨z, huz, hzf⟩ := hprop ε hε f
    obtain ⟨-, xz, hxz⟩ := mem_positiveUnitSphere_continuousMap_iff.mp z.2
    have hxz_in_B : xz ∈ B := by
      have hle : |u.1 xz - z.1 xz| ≤ ε :=
        ((Real.norm_eq_abs _).symm.trans_le ((u.1 - z.1).norm_coe_le_norm xz)).trans
          ((dist_eq_norm u.1 z.1).symm.trans_le huz)
      rw [hxz, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hu_bdd xz).2)] at hle
      change 1 - ε ≤ u.1 xz; linarith
    have hdist_ge : (1 : ℝ) ≤ dist z f := by
      have hpt : ‖(z.1 - f₀) xz‖ = 1 := by
        change ‖z.1 xz - f₀ xz‖ = 1; rw [hxz, hf₀B xz hxz_in_B, sub_zero, norm_one]
      exact (hpt ▸ (z.1 - f₀).norm_coe_le_norm xz).trans_eq (dist_eq_norm z.1 f₀).symm
    linarith [hε.1]

private lemma one_sub_mem_positiveUnitSphere_iff [Nonempty K] {g : C(K, ℝ)} :
    1 - g ∈ NormedSpace.positiveUnitSphere C(K, ℝ) ↔ g ∈ zeroMinSet K := by
  rw [mem_positiveUnitSphere_continuousMap_iff]
  refine ⟨fun ⟨hbdd, x₀, hx₀⟩ ↦ ⟨fun x ↦ ?_, x₀, ?_⟩, fun ⟨hbdd, x₀, hx₀⟩ ↦ ⟨fun x ↦ ?_, x₀, ?_⟩⟩
  · have hx : 1 - g x ∈ Icc 0 1 := hbdd x
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · change 1 - g x₀ = 1 at hx₀; linarith
  · change 1 - g x ∈ Icc 0 1
    exact ⟨by linarith [(hbdd x).2], by linarith [(hbdd x).1]⟩
  · change 1 - g x₀ = 1; linarith

private def oneSubPosSphere [Nonempty K] (g : zeroMinSet K) :
    NormedSpace.positiveUnitSphere C(K, ℝ) :=
  ⟨1 - g.1, one_sub_mem_positiveUnitSphere_iff.mpr g.2⟩

private def oneSubZeroMin [Nonempty K] (f : NormedSpace.positiveUnitSphere C(K, ℝ)) :
    zeroMinSet K :=
  ⟨1 - f.1, one_sub_mem_positiveUnitSphere_iff.mp (by rw [sub_sub_cancel]; exact f.2)⟩

private lemma oneSubPosSphere_oneSubZeroMin [Nonempty K]
    (f : NormedSpace.positiveUnitSphere C(K, ℝ)) :
    oneSubPosSphere (oneSubZeroMin f) = f := Subtype.ext (sub_sub_cancel 1 f.1)

private lemma oneSubZeroMin_oneSubPosSphere [Nonempty K] (g : zeroMinSet K) :
    oneSubZeroMin (oneSubPosSphere g) = g := Subtype.ext (sub_sub_cancel 1 g.1)

private lemma mem_halfZeroMinSet_iff_dist_zero_le [Nonempty K] (g : zeroMinSet K) :
    g.1 ∈ halfZeroMinSet K ↔ dist g (zeroMemZeroMinSet K) ≤ 2⁻¹ := by
  refine ⟨fun ⟨hbdd, _⟩ ↦ ?_, fun hdist ↦ ⟨fun x ↦ ⟨(g.2.1 x).1, ?_⟩, g.2.2⟩⟩
  · change dist g.1 0 ≤ 2⁻¹
    rw [dist_zero_right]
    refine (ContinuousMap.norm_le g.1 (by norm_num)).mpr fun x ↦ ?_
    rw [Real.norm_of_nonneg (hbdd x).1]; exact (hbdd x).2
  · exact ((Real.le_norm_self _).trans (g.1.norm_coe_le_norm x)).trans
      ((dist_zero_right g.1).symm.trans_le hdist)

private lemma le_iff_forall_zeroMinSet_dist_le [T2Space K]
    (u v : halfZeroMinSet K) :
    u ≤ v ↔ ∀ h : zeroMinSet K, dist h.1 u.1 ≤ 2⁻¹ → dist h.1 v.1 ≤ 2⁻¹ := by
  refine ⟨fun huv h hdu ↦ ?_, fun himp ↦ ?_⟩
  · rw [dist_eq_norm] at hdu ⊢
    refine (ContinuousMap.norm_le _ (by norm_num)).mpr fun x ↦ ?_
    change ‖h.1 x - v.1 x‖ ≤ 2⁻¹
    rw [Real.norm_eq_abs, abs_le]
    have hux : h.1 x - u.1 x ≤ 2⁻¹ :=
      (Real.le_norm_self _).trans (((h.1 - u.1).norm_coe_le_norm x).trans hdu)
    have huvx : u.1 x ≤ v.1 x := huv x
    exact ⟨by linarith [(v.2.1 x).2, (h.2.1 x).1], by linarith⟩
  · by_contra hnotle
    have hex : ∃ x₀ : K, v.1 x₀ < u.1 x₀ := by
      by_contra hno; push Not at hno; exact hnotle fun x ↦ hno x
    obtain ⟨x₀, hx₀⟩ := hex
    obtain ⟨x₁, hx₁⟩ := u.2.2
    have hx_ne : x₁ ≠ x₀ := fun heq ↦ by subst heq; linarith [(v.2.1 x₁).1]
    obtain ⟨η, hη1, hη0, hη_bdd⟩ := urysohn_zero_one
      isClosed_singleton isClosed_singleton (disjoint_singleton.mpr hx_ne)
    let h₀ : C(K, ℝ) := u.1 + (2⁻¹ : ℝ) • η
    have hh₀_mem : h₀ ∈ zeroMinSet K := ⟨fun x ↦ by
      change u.1 x + 2⁻¹ * η x ∈ Icc 0 1
      exact ⟨by linarith [(u.2.1 x).1, (hη_bdd x).1], by linarith [(u.2.1 x).2, (hη_bdd x).2]⟩,
      x₁, by change u.1 x₁ + 2⁻¹ * η x₁ = 0; rw [hx₁, hη1 x₁ rfl, mul_zero, add_zero]⟩
    have hdu : dist h₀ u.1 ≤ 2⁻¹ := by
      rw [dist_eq_norm, add_sub_cancel_left]
      refine (ContinuousMap.norm_le _ (by norm_num)).mpr fun x ↦ ?_
      change ‖2⁻¹ * η x‖ ≤ 2⁻¹
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hη_bdd x).1])]
      linarith [(hη_bdd x).2]
    have hpt : h₀ x₀ - v.1 x₀ ≤ 2⁻¹ :=
      ((Real.le_norm_self _).trans ((h₀ - v.1).norm_coe_le_norm x₀)).trans
        ((dist_eq_norm h₀ v.1).symm.trans_le (himp ⟨h₀, hh₀_mem⟩ hdu))
    have hval : h₀ x₀ = u.1 x₀ + 2⁻¹ := by
      change u.1 x₀ + 2⁻¹ * η x₀ = u.1 x₀ + 2⁻¹; rw [hη0 x₀ rfl, mul_one]
    linarith

private lemma eq_one_iff_forall_halfZeroMinSet_dist_eq_one [T2Space K] [Nonempty K]
    (h : zeroMinSet K) (x : K) :
    h.1 x = 1 ↔ ∀ w : halfZeroMinSet K, w.1 x = 0 → dist h.1 w.1 = 1 := by
  refine ⟨fun hhx w hwx ↦ ?_, fun hall ↦ ?_⟩
  · rw [dist_eq_norm]
    refine le_antisymm ((ContinuousMap.norm_le _ zero_le_one).mpr fun t ↦ ?_) ?_
    · change ‖h.1 t - w.1 t‖ ≤ 1; rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(h.2.1 t).1, (w.2.1 t).2], by linarith [(h.2.1 t).2, (w.2.1 t).1]⟩
    · have hpt : ‖(h.1 - w.1) x‖ = 1 := by
        change ‖h.1 x - w.1 x‖ = 1; rw [hhx, hwx, sub_zero, norm_one]
      exact hpt ▸ (h.1 - w.1).norm_coe_le_norm x
  · by_contra hhx_ne
    have hhx_lt : h.1 x < 1 := lt_of_le_of_ne (h.2.1 x).2 hhx_ne
    set r : ℝ := (1 + h.1 x) / 2 with hr_def
    have hr_lt : r < 1 := by linarith
    have hr_nonneg : 0 ≤ r := by linarith [(h.2.1 x).1]
    let B : Set K := {t : K | r ≤ h.1 t}
    rcases B.eq_empty_or_nonempty with hB_empty | _
    · have hdist_le : dist h.1 (zeroMemHalfZeroMinSet K).1 ≤ r := by
        change dist h.1 0 ≤ r; rw [dist_zero_right]
        refine (ContinuousMap.norm_le h.1 hr_nonneg).mpr fun t ↦ ?_
        have ht : t ∉ B := hB_empty ▸ notMem_empty t
        change ¬ (r ≤ h.1 t) at ht
        rw [Real.norm_of_nonneg (h.2.1 t).1]; linarith
      linarith [hall (zeroMemHalfZeroMinSet K) rfl]
    · have hdisj : Disjoint ({x} : Set K) B := by
        rw [disjoint_singleton_left]; change ¬ (r ≤ h.1 x); linarith
      obtain ⟨η, hηx, hηB, hη_bdd⟩ :=
        urysohn_zero_one isClosed_singleton (isClosed_le continuous_const h.1.continuous) hdisj
      let w : halfZeroMinSet K := ⟨(2⁻¹ : ℝ) • η, fun t ↦ by
        change 2⁻¹ * η t ∈ Icc 0 2⁻¹
        exact ⟨by linarith [(hη_bdd t).1], by linarith [(hη_bdd t).2]⟩,
        x, by change 2⁻¹ * η x = 0; rw [hηx x rfl, mul_zero]⟩
      have hwx : w.1 x = 0 := by change 2⁻¹ * η x = 0; rw [hηx x rfl, mul_zero]
      have hdist_le : dist h.1 w.1 ≤ max r 2⁻¹ := by
        rw [dist_eq_norm]
        refine (ContinuousMap.norm_le _ (le_max_of_le_right (by norm_num))).mpr fun t ↦ ?_
        change ‖h.1 t - w.1 t‖ ≤ max r 2⁻¹; rw [Real.norm_eq_abs, abs_le]
        by_cases htB : t ∈ B
        · have hwt : w.1 t = 2⁻¹ := by change 2⁻¹ * η t = 2⁻¹; rw [hηB t htB, mul_one]
          rw [hwt]
          exact ⟨by linarith [(h.2.1 t).1, le_max_right r 2⁻¹],
            by linarith [(h.2.1 t).2, le_max_right r 2⁻¹]⟩
        · change ¬ (r ≤ h.1 t) at htB
          exact ⟨by linarith [(h.2.1 t).1, (w.2.1 t).2, le_max_right r 2⁻¹],
            by linarith [(w.2.1 t).1, le_max_left r 2⁻¹]⟩
      linarith [hall w hwx, max_lt hr_lt (by norm_num : (2⁻¹ : ℝ) < 1)]

private lemma one_sub_le_dist_of_eq_one (u h : zeroMinSet K) {x : K} (hh : h.1 x = 1) :
    1 - u.1 x ≤ dist u.1 h.1 := by
  calc 1 - u.1 x = h.1 x - u.1 x := by rw [hh]
    _ ≤ ‖(h.1 - u.1) x‖ := Real.le_norm_self _
    _ ≤ ‖h.1 - u.1‖ := (h.1 - u.1).norm_coe_le_norm x
    _ = dist u.1 h.1 := by rw [dist_eq_norm, norm_sub_rev]

private lemma exists_eq_one_and_dist_le_one_sub [T2Space K] [Nontrivial K]
    (u : zeroMinSet K) (x : K) :
    ∃ h : zeroMinSet K, h.1 x = 1 ∧ dist u.1 h.1 ≤ 1 - u.1 x := by
  by_cases hux : u.1 x = 0
  · obtain ⟨x₀, hx₀⟩ := exists_ne x
    obtain ⟨η, hη0, hηx, hη_bdd⟩ := urysohn_zero_one
      isClosed_singleton isClosed_singleton (disjoint_singleton.mpr hx₀)
    refine ⟨⟨η, hη_bdd, x₀, hη0 x₀ rfl⟩, hηx x rfl, ?_⟩
    rw [hux, sub_zero, dist_eq_norm]
    refine (ContinuousMap.norm_le _ zero_le_one).mpr fun t ↦ ?_
    change ‖u.1 t - η t‖ ≤ 1; rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(u.2.1 t).1, (hη_bdd t).2], by linarith [(u.2.1 t).2, (hη_bdd t).1]⟩
  · obtain ⟨x₀, hx₀⟩ := u.2.2
    have hx_ne : x₀ ≠ x := fun heq ↦ hux (heq ▸ hx₀)
    obtain ⟨η, hη0, hηx, hη_bdd⟩ := urysohn_zero_one
      isClosed_singleton isClosed_singleton (disjoint_singleton.mpr hx_ne)
    let h₀ : C(K, ℝ) := (1 : C(K, ℝ)) ⊓ (u.1 + (1 - u.1 x) • η)
    have hh₀_mem : h₀ ∈ zeroMinSet K := ⟨fun t ↦ by
      change min 1 (u.1 t + (1 - u.1 x) * η t) ∈ Icc 0 1
      exact ⟨le_min zero_le_one (by nlinarith [(u.2.1 t).1, (u.2.1 x).2, (hη_bdd t).1]),
        min_le_left _ _⟩,
      x₀, by
        change min 1 (u.1 x₀ + (1 - u.1 x) * η x₀) = 0
        rw [hx₀, hη0 x₀ rfl, mul_zero, add_zero, min_eq_right zero_le_one]⟩
    have hh₀_x : h₀ x = 1 := by
      change min 1 (u.1 x + (1 - u.1 x) * η x) = 1
      rw [hηx x rfl, mul_one, add_sub_cancel, min_self]
    refine ⟨⟨h₀, hh₀_mem⟩, hh₀_x, ?_⟩
    rw [dist_eq_norm]
    refine (ContinuousMap.norm_le _ (sub_nonneg.mpr (u.2.1 x).2)).mpr fun t ↦ ?_
    have hle1 : u.1 t ≤ h₀ t := by
      change u.1 t ≤ min 1 (u.1 t + (1 - u.1 x) * η t)
      exact le_min (u.2.1 t).2 (by nlinarith [(u.2.1 x).2, (hη_bdd t).1])
    have hle2 : h₀ t ≤ u.1 t + (1 - u.1 x) := by
      change min 1 (u.1 t + (1 - u.1 x) * η t) ≤ u.1 t + (1 - u.1 x)
      exact (min_le_right _ _).trans (by nlinarith [(u.2.1 x).2, (hη_bdd t).2])
    change ‖u.1 t - h₀ t‖ ≤ 1 - u.1 x; rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩

private lemma eq_of_eqOn_positiveUnitSphere_continuousMap
    {E : Type*} [NormedAddCommGroup E] [Module ℝ E] (T₁ T₂ : C(K, ℝ) →ₗ[ℝ] E)
    (h : ∀ u : NormedSpace.positiveUnitSphere C(K, ℝ), T₁ u.1 = T₂ u.1) : T₁ = T₂ := by
  have hnonneg : ∀ g : C(K, ℝ), 0 ≤ g → T₁ g = T₂ g := fun g hg ↦ by
    by_cases hg0 : g = 0
    · simp [hg0]
    · have hn : 0 < ‖g‖ := norm_pos_iff.mpr hg0
      let u : NormedSpace.positiveUnitSphere C(K, ℝ) := ⟨‖g‖⁻¹ • g, by
        rw [NormedSpace.mem_positiveUnitSphere_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
        exact ⟨rfl, fun x ↦ mul_nonneg (inv_nonneg.mpr hn.le) (hg x)⟩⟩
      have hgu : g = ‖g‖ • u.1 := (smul_inv_smul₀ hn.ne' g).symm
      rw [congrArg T₁ hgu, T₁.map_smul, h u, ← T₂.map_smul, congrArg T₂ hgu.symm]
  ext f
  have hf_eq : f = (f ⊔ 0) - ((-f) ⊔ 0) := by
    ext x; change f x = max (f x) 0 - max (-f x) 0
    rcases le_total 0 (f x) with hfx | hfx
    · rw [max_eq_left hfx, max_eq_right (neg_nonpos.mpr hfx), sub_zero]
    · rw [max_eq_right hfx, max_eq_left (neg_nonneg.mpr hfx), zero_sub, neg_neg]
  rw [hf_eq, map_sub, map_sub, hnonneg _ le_sup_right, hnonneg _ le_sup_right]

end SingleCompact

private noncomputable def onePositiveUnitSphere (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] : NormedSpace.positiveUnitSphere C(X, ℝ) :=
  ⟨1, mem_positiveUnitSphere_continuousMap_iff.mpr
    ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, Classical.arbitrary X, rfl⟩⟩

private lemma exists_common_zero_of_orderIso {X₁ X₂ : Type*}
    [TopologicalSpace X₁] [CompactSpace X₁] [TopologicalSpace X₂]
    (L : halfZeroMinSet X₁ ≃o halfZeroMinSet X₂) (y : X₂) :
    ∃ x : X₁, ∀ h : halfZeroMinSet X₂, h.1 y = 0 → (L.symm h).1 x = 0 := by
  classical
  have : Nonempty X₂ := ⟨y⟩
  let ι := {h : halfZeroMinSet X₂ // h.1 y = 0}
  let F : ι → Set X₁ := fun h ↦ {x : X₁ | (L.symm h.1).1 x = 0}
  have hF_closed : ∀ h : ι, IsClosed (F h) := fun h ↦
    isClosed_eq (L.symm h.1).1.continuous continuous_const
  by_contra hno; push Not at hno
  have hdisj : Disjoint univ (⋂ h : ι, F h) := Set.disjoint_left.mpr fun x _ hx ↦ by
    obtain ⟨h, hh0, hhx⟩ := hno x; exact hhx (mem_iInter.mp hx ⟨h, hh0⟩)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subfamily_closed F hF_closed hdisj
  let s₂ : Finset (halfZeroMinSet X₂) := t.image Subtype.val
  have hy_zero : ∃ y' : X₂, ∀ h ∈ s₂, h.1 y' = 0 := ⟨y, fun h hh ↦ by
    obtain ⟨h', _, rfl⟩ := Finset.mem_image.mp hh; exact h'.2⟩
  obtain ⟨w₂, hw₂⟩ := (exists_upperBound_halfZeroMinSet_iff s₂).mpr hy_zero
  obtain ⟨x₁, hx₁⟩ := (L.symm w₂).2.2
  refine Set.disjoint_left.mp ht (mem_univ x₁) (mem_iInter₂.mpr fun h hh ↦ ?_)
  have hle_pt : (L.symm h.1).1 x₁ ≤ (L.symm w₂).1 x₁ :=
    L.symm.monotone (hw₂ h.1 (Finset.mem_image_of_mem _ hh)) x₁
  rw [hx₁] at hle_pt
  exact le_antisymm hle_pt ((L.symm h.1).2.1 x₁).1

private noncomputable def commonZeroPt {X₁ X₂ : Type*}
    [TopologicalSpace X₁] [CompactSpace X₁] [TopologicalSpace X₂]
    (L : halfZeroMinSet X₁ ≃o halfZeroMinSet X₂) (y : X₂) : X₁ :=
  (exists_common_zero_of_orderIso L y).choose

private lemma commonZeroPt_spec {X₁ X₂ : Type*}
    [TopologicalSpace X₁] [CompactSpace X₁] [TopologicalSpace X₂]
    (L : halfZeroMinSet X₁ ≃o halfZeroMinSet X₂) (y : X₂) (h : halfZeroMinSet X₂)
    (hy : h.1 y = 0) : (L.symm h).1 (commonZeroPt L y) = 0 :=
  (exists_common_zero_of_orderIso L y).choose_spec h hy

section PairCompact

variable {K₁ K₂ : Type*}
  [TopologicalSpace K₁] [CompactSpace K₁] [T2Space K₁]
  [TopologicalSpace K₂] [CompactSpace K₂] [T2Space K₂]

private lemma map_one_of_isometryEquiv [Nonempty K₁] [Nonempty K₂]
    (e : NormedSpace.positiveUnitSphere C(K₁, ℝ) ≃ᵢ NormedSpace.positiveUnitSphere C(K₂, ℝ)) :
    (e (onePositiveUnitSphere K₁)).1 = 1 := by
  rw [eq_one_iff_forall_Ioo_exists_dist_le]
  intro ε hε f'
  obtain ⟨z, hz1, hz2⟩ :=
    (eq_one_iff_forall_Ioo_exists_dist_le (onePositiveUnitSphere K₁)).mp rfl ε hε (e.symm f')
  refine ⟨e z, (e.dist_eq _ _).trans_le hz1, ?_⟩
  calc dist (e z) f' = dist (e z) (e (e.symm f')) := by rw [e.apply_symm_apply]
    _ = dist z (e.symm f') := e.dist_eq z (e.symm f')
    _ ≤ 1 - ε := hz2

private noncomputable def zeroMinIsometryEquiv [Nonempty K₁] [Nonempty K₂]
    (e : NormedSpace.positiveUnitSphere C(K₁, ℝ) ≃ᵢ NormedSpace.positiveUnitSphere C(K₂, ℝ)) :
    zeroMinSet K₁ ≃ᵢ zeroMinSet K₂ where
  toFun g := oneSubZeroMin (e (oneSubPosSphere g))
  invFun h := oneSubZeroMin (e.symm (oneSubPosSphere h))
  left_inv g := by
    dsimp only
    rw [oneSubPosSphere_oneSubZeroMin, e.symm_apply_apply, oneSubZeroMin_oneSubPosSphere]
  right_inv h := by
    dsimp only
    rw [oneSubPosSphere_oneSubZeroMin, e.apply_symm_apply, oneSubZeroMin_oneSubPosSphere]
  isometry_toFun := isometry_iff_dist_eq.mpr fun g₁ g₂ ↦ by
    rw [Subtype.dist_eq, Subtype.dist_eq]
    change dist (1 - (e (oneSubPosSphere g₁)).1) (1 - (e (oneSubPosSphere g₂)).1) = dist g₁.1 g₂.1
    rw [dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev, ← dist_eq_norm, ← Subtype.dist_eq,
      e.dist_eq, Subtype.dist_eq]
    change dist (1 - g₁.1) (1 - g₂.1) = dist g₁.1 g₂.1
    rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]

private lemma zeroMinIsometryEquiv_zero [Nonempty K₁] [Nonempty K₂]
    (e : NormedSpace.positiveUnitSphere C(K₁, ℝ) ≃ᵢ NormedSpace.positiveUnitSphere C(K₂, ℝ)) :
    zeroMinIsometryEquiv e (zeroMemZeroMinSet K₁) = zeroMemZeroMinSet K₂ := by
  apply Subtype.ext
  change 1 - (e (oneSubPosSphere (zeroMemZeroMinSet K₁))).1 = 0
  have h1 : oneSubPosSphere (zeroMemZeroMinSet K₁) = onePositiveUnitSphere K₁ :=
    Subtype.ext (sub_zero 1)
  rw [h1, map_one_of_isometryEquiv e, sub_self]

private noncomputable def halfZeroMinMap [Nonempty K₁] [Nonempty K₂]
    (e : NormedSpace.positiveUnitSphere C(K₁, ℝ) ≃ᵢ NormedSpace.positiveUnitSphere C(K₂, ℝ))
    (u : halfZeroMinSet K₁) : halfZeroMinSet K₂ :=
  ⟨(zeroMinIsometryEquiv e (halfToZeroMin u)).1,
    (mem_halfZeroMinSet_iff_dist_zero_le _).mpr (by
      rw [← zeroMinIsometryEquiv_zero e, (zeroMinIsometryEquiv e).dist_eq]
      exact (mem_halfZeroMinSet_iff_dist_zero_le (halfToZeroMin u)).mp u.2)⟩

private noncomputable def halfZeroMinOrderIso [Nonempty K₁] [Nonempty K₂]
    (e : NormedSpace.positiveUnitSphere C(K₁, ℝ) ≃ᵢ NormedSpace.positiveUnitSphere C(K₂, ℝ)) :
    halfZeroMinSet K₁ ≃o halfZeroMinSet K₂ where
  toFun := halfZeroMinMap e
  invFun := halfZeroMinMap e.symm
  left_inv u := by
    apply Subtype.ext
    change (zeroMinIsometryEquiv e.symm (halfToZeroMin (halfZeroMinMap e u))).1 = u.1
    have heq : halfToZeroMin (halfZeroMinMap e u) = zeroMinIsometryEquiv e (halfToZeroMin u) :=
      Subtype.ext rfl
    have hsymm : zeroMinIsometryEquiv e.symm = (zeroMinIsometryEquiv e).symm := rfl
    rw [heq, hsymm, (zeroMinIsometryEquiv e).symm_apply_apply]; rfl
  right_inv v := by
    apply Subtype.ext
    change (zeroMinIsometryEquiv e (halfToZeroMin (halfZeroMinMap e.symm v))).1 = v.1
    have heq : halfToZeroMin (halfZeroMinMap e.symm v) =
        (zeroMinIsometryEquiv e).symm (halfToZeroMin v) := Subtype.ext rfl
    rw [heq, (zeroMinIsometryEquiv e).apply_symm_apply]; rfl
  map_rel_iff' {u v} := by
    let G := zeroMinIsometryEquiv e
    change halfZeroMinMap e u ≤ halfZeroMinMap e v ↔ u ≤ v
    rw [le_iff_forall_zeroMinSet_dist_le (halfZeroMinMap e u) (halfZeroMinMap e v),
      le_iff_forall_zeroMinSet_dist_le u v]
    refine ⟨fun h₂ h₁ hd₁ ↦ ?_, fun h₁ h₂ hd₂ ↦ ?_⟩
    · have hd₂ : dist (G h₁).1 (halfZeroMinMap e u).1 ≤ 2⁻¹ := by
        change dist (G h₁).1 (G (halfToZeroMin u)).1 ≤ 2⁻¹
        exact (G.dist_eq h₁ (halfToZeroMin u)).trans_le hd₁
      exact (G.dist_eq h₁ (halfToZeroMin v)).symm.trans_le (h₂ (G h₁) hd₂)
    · have hd₁ : dist (G.symm h₂).1 u.1 ≤ 2⁻¹ := by
        have heq : dist (G.symm h₂).1 u.1 = dist h₂.1 (halfZeroMinMap e u).1 :=
          (G.dist_eq (G.symm h₂) (halfToZeroMin u)).symm.trans
            (by rw [G.apply_symm_apply]; rfl)
        exact heq.trans_le hd₂
      have heqv : dist h₂.1 (halfZeroMinMap e v).1 = dist (G.symm h₂).1 v.1 :=
        ((G.dist_eq (G.symm h₂) (halfToZeroMin v)).symm.trans
          (by rw [G.apply_symm_apply]; rfl)).symm
      exact heqv.trans_le (h₁ (G.symm h₂) hd₁)

omit [T2Space K₂] in
private lemma commonZeroPt_comp_symm
    (L : halfZeroMinSet K₁ ≃o halfZeroMinSet K₂) (x : K₁) :
    commonZeroPt L (commonZeroPt L.symm x) = x := by
  by_contra hne
  obtain ⟨η, hηx, hηφ, hη_bdd⟩ := urysohn_zero_one
    (A := ({x} : Set K₁)) (B := {commonZeroPt L (commonZeroPt L.symm x)})
    isClosed_singleton isClosed_singleton (disjoint_singleton.mpr (Ne.symm hne))
  let g : halfZeroMinSet K₁ := ⟨(2⁻¹ : ℝ) • η, fun t ↦ by
    change 2⁻¹ * η t ∈ Icc 0 2⁻¹
    exact ⟨by linarith [(hη_bdd t).1], by linarith [(hη_bdd t).2]⟩,
    x, by change 2⁻¹ * η x = 0; rw [hηx x rfl, mul_zero]⟩
  have h1 : (L g).1 (commonZeroPt L.symm x) = 0 :=
    commonZeroPt_spec L.symm x g (by change 2⁻¹ * η x = 0; rw [hηx x rfl, mul_zero])
  have h2 : g.1 (commonZeroPt L (commonZeroPt L.symm x)) = 0 := by
    simpa only [L.symm_apply_apply] using commonZeroPt_spec L (commonZeroPt L.symm x) (L g) h1
  have h3 : g.1 (commonZeroPt L (commonZeroPt L.symm x)) = 2⁻¹ := by
    change 2⁻¹ * η (commonZeroPt L (commonZeroPt L.symm x)) = 2⁻¹; rw [hηφ _ rfl, mul_one]
  linarith

omit [T2Space K₁] in
private lemma commonZeroPt_zero_iff
    (L : halfZeroMinSet K₁ ≃o halfZeroMinSet K₂) (g : halfZeroMinSet K₁) (y : K₂) :
    (L g).1 y = 0 ↔ g.1 (commonZeroPt L y) = 0 := by
  refine ⟨fun hy ↦ by simpa only [L.symm_apply_apply] using commonZeroPt_spec L y (L g) hy,
    fun hx ↦ ?_⟩
  have h1 : (L g).1 (commonZeroPt L.symm (commonZeroPt L y)) = 0 :=
    commonZeroPt_spec L.symm (commonZeroPt L y) g hx
  have hcomp : commonZeroPt L.symm (commonZeroPt L y) = y := by
    simpa only [OrderIso.symm_symm] using commonZeroPt_comp_symm L.symm y
  rwa [hcomp] at h1

private noncomputable def homeomorphOfHalfZeroMinOrderIso
    (L : halfZeroMinSet K₁ ≃o halfZeroMinSet K₂) : K₂ ≃ₜ K₁ := by
  have hcont : Continuous (commonZeroPt L) := by
    rw [continuous_iff_isClosed]
    intro C hC
    rcases C.eq_empty_or_nonempty with rfl | ⟨xc, hxc⟩
    · exact isClosed_empty
    · have hpre : commonZeroPt L ⁻¹' C =
          ⋂ p : {g : halfZeroMinSet K₁ // ∀ x ∈ C, g.1 x = 0}, {y : K₂ | (L p.1).1 y = 0} := by
        ext y; simp only [mem_preimage, mem_iInter, mem_ofPred_eq]
        refine ⟨fun hy p ↦ (commonZeroPt_zero_iff L p.1 y).mpr (p.2 _ hy), fun hall ↦ ?_⟩
        by_contra hyC
        obtain ⟨η, hηC, hηy, hη_bdd⟩ := urysohn_zero_one hC
          isClosed_singleton (disjoint_singleton_right.mpr hyC)
        let g : halfZeroMinSet K₁ := ⟨(2⁻¹ : ℝ) • η, fun t ↦ by
          change 2⁻¹ * η t ∈ Icc 0 2⁻¹
          exact ⟨by linarith [(hη_bdd t).1], by linarith [(hη_bdd t).2]⟩,
          xc, by change 2⁻¹ * η xc = 0; rw [hηC xc hxc, mul_zero]⟩
        have hgC : ∀ t ∈ C, g.1 t = 0 := fun t ht ↦ by
          change 2⁻¹ * η t = 0; rw [hηC t ht, mul_zero]
        have hz : g.1 (commonZeroPt L y) = 0 :=
          (commonZeroPt_zero_iff L g y).mp (hall ⟨g, hgC⟩)
        have hnz : g.1 (commonZeroPt L y) = 2⁻¹ := by
          change 2⁻¹ * η (commonZeroPt L y) = 2⁻¹; rw [hηy _ rfl, mul_one]
        linarith
      rw [hpre]
      exact isClosed_iInter fun p ↦ isClosed_eq (L p.1).1.continuous continuous_const
  exact Continuous.homeoOfEquivCompactToT2
    (f := ⟨commonZeroPt L, commonZeroPt L.symm,
      fun y ↦ by simpa only [OrderIso.symm_symm] using commonZeroPt_comp_symm L.symm y,
      commonZeroPt_comp_symm L⟩) hcont

private lemma zeroMinIsometryEquiv_eq_one_iff [Nonempty K₁] [Nonempty K₂]
    (e : NormedSpace.positiveUnitSphere C(K₁, ℝ) ≃ᵢ NormedSpace.positiveUnitSphere C(K₂, ℝ))
    (h : zeroMinSet K₁) (y : K₂) :
    (zeroMinIsometryEquiv e h).1 y = 1 ↔
      h.1 (homeomorphOfHalfZeroMinOrderIso (halfZeroMinOrderIso e) y) = 1 := by
  let G := zeroMinIsometryEquiv e
  let L := halfZeroMinOrderIso e
  let φ := homeomorphOfHalfZeroMinOrderIso L
  rw [eq_one_iff_forall_halfZeroMinSet_dist_eq_one (G h) y,
    eq_one_iff_forall_halfZeroMinSet_dist_eq_one h (φ y)]
  refine ⟨fun h₂ w₁ hw₁ ↦ ?_, fun h₁ w₂ hw₂ ↦ ?_⟩
  · exact (G.dist_eq h (halfToZeroMin w₁)) ▸ h₂ (L w₁) ((commonZeroPt_zero_iff L w₁ y).mpr hw₁)
  · have hw₁ : (L.symm w₂).1 (φ y) = 0 := by
      change (L.symm w₂).1 (commonZeroPt L y) = 0
      rw [← commonZeroPt_zero_iff L (L.symm w₂) y, L.apply_symm_apply]; exact hw₂
    have hLw : (G (halfToZeroMin (L.symm w₂))).1 = w₂.1 :=
      congrArg Subtype.val (L.apply_symm_apply w₂)
    rw [← hLw]
    exact (G.dist_eq h (halfToZeroMin (L.symm w₂))).trans (h₁ (L.symm w₂) hw₁)

private lemma zeroMinIsometryEquiv_apply_eq_comp [Nonempty K₁] [Nonempty K₂]
    (e : NormedSpace.positiveUnitSphere C(K₁, ℝ) ≃ᵢ NormedSpace.positiveUnitSphere C(K₂, ℝ))
    (u : zeroMinSet K₁) (y : K₂) :
    (zeroMinIsometryEquiv e u).1 y =
      u.1 (homeomorphOfHalfZeroMinOrderIso (halfZeroMinOrderIso e) y) := by
  let G := zeroMinIsometryEquiv e
  let φ := homeomorphOfHalfZeroMinOrderIso (halfZeroMinOrderIso e)
  rcases subsingleton_or_nontrivial K₁ with hsub₁ | hnontriv₁
  · have hsub₂ : Subsingleton K₂ := φ.injective.subsingleton
    obtain ⟨x₀, hx₀⟩ := u.2.2; obtain ⟨y₀, hy₀⟩ := (G u).2.2
    rw [Subsingleton.elim y y₀, hy₀, Subsingleton.elim (φ y₀) x₀, hx₀]
  · have hnontriv₂ : Nontrivial K₂ := φ.symm.injective.nontrivial
    have hle₁ : 1 - (G u).1 y ≤ 1 - u.1 (φ y) := by
      obtain ⟨h, hh1, hdist⟩ := exists_eq_one_and_dist_le_one_sub u (φ y)
      exact (one_sub_le_dist_of_eq_one (G u) (G h)
        ((zeroMinIsometryEquiv_eq_one_iff e h y).mpr hh1)).trans ((G.dist_eq u h).trans_le hdist)
    have hle₂ : 1 - u.1 (φ y) ≤ 1 - (G u).1 y := by
      obtain ⟨h', hh'1, hdist'⟩ := exists_eq_one_and_dist_le_one_sub (G u) y
      let h : zeroMinSet K₁ := G.symm h'
      have hh1 : h.1 (φ y) = 1 := by
        rw [← zeroMinIsometryEquiv_eq_one_iff e h y]
        change (G (G.symm h')).1 y = 1; rw [G.apply_symm_apply]; exact hh'1
      calc 1 - u.1 (φ y) ≤ dist u.1 h.1 := one_sub_le_dist_of_eq_one u h hh1
        _ = dist (G u).1 (G h).1 := (G.dist_eq u h).symm
        _ = dist (G u).1 h'.1 := by simp only [h, G.apply_symm_apply]
        _ ≤ 1 - (G u).1 y := hdist'
    linarith

/-- Every surjective isometry between the positive unit spheres of `C(K₁, ℝ)` and `C(K₂, ℝ)` on
compact Hausdorff spaces is given by composition with a unique homeomorphism `φ : K₂ ≃ₜ K₁`. -/
theorem existsUnique_homeomorph_of_positiveUnitSphere
    {Δ : NormedSpace.positiveUnitSphere C(K₁, ℝ) → NormedSpace.positiveUnitSphere C(K₂, ℝ)}
    (hsurj : Function.Surjective Δ) (hiso : Isometry Δ) :
    ∃! φ : K₂ ≃ₜ K₁,
      ∀ f : NormedSpace.positiveUnitSphere C(K₁, ℝ), (Δ f).1 = f.1.comp φ.toContinuousMap := by
  rcases isEmpty_or_nonempty K₁ with hempty₁ | hne₁
  · have hempty_sph₁ : IsEmpty (NormedSpace.positiveUnitSphere C(K₁, ℝ)) := ⟨fun f ↦ by
      have hf0 : f.1 = 0 := ContinuousMap.ext fun x ↦ isEmptyElim x
      have hn : ‖f.1‖ = 1 := f.2.1; rw [hf0, norm_zero] at hn; exact zero_ne_one hn⟩
    have hempty₂ : IsEmpty K₂ := ⟨fun y₀ ↦ by
      have hne₂ : Nonempty K₂ := ⟨y₀⟩
      obtain ⟨f, -⟩ := hsurj (onePositiveUnitSphere K₂)
      exact hempty_sph₁.false f⟩
    let φ₀ : K₂ ≃ₜ K₁ :=
      { toEquiv := Equiv.equivOfIsEmpty K₂ K₁
        continuous_toFun := continuous_iff_continuousAt.mpr fun y ↦ isEmptyElim y
        continuous_invFun := continuous_iff_continuousAt.mpr fun x ↦ isEmptyElim x }
    exact ⟨φ₀, fun f ↦ hempty_sph₁.elim f, fun φ' _ ↦ Homeomorph.ext fun y ↦ isEmptyElim y⟩
  · have hne₂ : Nonempty K₂ := by
      by_contra hempty₂; rw [not_nonempty_iff] at hempty₂
      let g := Δ (onePositiveUnitSphere K₁)
      have hg0 : g.1 = 0 := ContinuousMap.ext fun y ↦ isEmptyElim y
      have hn : ‖g.1‖ = 1 := g.2.1; rw [hg0, norm_zero] at hn; exact zero_ne_one hn
    let e : NormedSpace.positiveUnitSphere C(K₁, ℝ) ≃ᵢ
        NormedSpace.positiveUnitSphere C(K₂, ℝ) :=
      { toEquiv := Equiv.ofBijective Δ ⟨hiso.injective, hsurj⟩, isometry_toFun := hiso }
    let φ : K₂ ≃ₜ K₁ := homeomorphOfHalfZeroMinOrderIso (halfZeroMinOrderIso e)
    have hφ_comp : ∀ f : NormedSpace.positiveUnitSphere C(K₁, ℝ),
        (Δ f).1 = f.1.comp φ.toContinuousMap := fun f ↦ by
      ext y; rw [comp_apply, Homeomorph.toContinuousMap_apply]
      have hGu : (zeroMinIsometryEquiv e (oneSubZeroMin f)).1 = 1 - (Δ f).1 := by
        change (oneSubZeroMin (e (oneSubPosSphere (oneSubZeroMin f)))).1 = 1 - (Δ f).1
        rw [oneSubPosSphere_oneSubZeroMin]; rfl
      have hpt := zeroMinIsometryEquiv_apply_eq_comp e (oneSubZeroMin f) y
      rw [hGu] at hpt
      change 1 - (Δ f).1 y = 1 - f.1 (φ y) at hpt; linarith
    refine ⟨φ, hφ_comp, fun φ' hφ' ↦ Homeomorph.ext fun y ↦ ?_⟩
    by_contra hne
    obtain ⟨f₀, hf₀1, hf₀0, hf₀_bdd⟩ := urysohn_zero_one
      isClosed_singleton isClosed_singleton (disjoint_singleton.mpr hne)
    let f : NormedSpace.positiveUnitSphere C(K₁, ℝ) :=
      ⟨f₀, mem_positiveUnitSphere_continuousMap_iff.mpr ⟨hf₀_bdd, φ y, hf₀0 (φ y) rfl⟩⟩
    have heq : f₀ (φ' y) = f₀ (φ y) := by
      have h12 := (congrArg (fun g : C(K₂, ℝ) ↦ g y) (hφ' f)).symm.trans
        (congrArg (fun g : C(K₂, ℝ) ↦ g y) (hφ_comp f))
      simpa only [comp_apply, Homeomorph.toContinuousMap_apply] using h12
    rw [hf₀1 (φ' y) rfl, hf₀0 (φ y) rfl] at heq
    exact zero_ne_one heq

/-- Every surjective isometry between the positive unit spheres of `C(K₁, ℝ)` and `C(K₂, ℝ)` on
compact Hausdorff spaces extends uniquely to a surjective real-linear isometric order isomorphism
`C(K₁, ℝ) ≃ₗᵢ[ℝ] C(K₂, ℝ)`. -/
theorem existsUnique_linearIsometryEquiv_of_positiveUnitSphere
    {Δ : NormedSpace.positiveUnitSphere C(K₁, ℝ) → NormedSpace.positiveUnitSphere C(K₂, ℝ)}
    (hsurj : Function.Surjective Δ) (hiso : Isometry Δ) :
    ∃! T : C(K₁, ℝ) ≃ₗᵢ[ℝ] C(K₂, ℝ),
      (∀ f : C(K₁, ℝ), 0 ≤ T f ↔ 0 ≤ f) ∧
        ∀ f : NormedSpace.positiveUnitSphere C(K₁, ℝ), T f.1 = (Δ f).1 := by
  obtain ⟨φ, hφ, -⟩ := existsUnique_homeomorph_of_positiveUnitSphere hsurj hiso
  let T₀ : C(K₁, ℝ) ≃ₗᵢ[ℝ] C(K₂, ℝ) :=
    weightedCompLinearIsometryEquiv φ (1 : C(K₂, ℝ))
      (fun y ↦ by rw [ContinuousMap.one_apply]; exact norm_one)
  have hT₀_comp : ∀ f : C(K₁, ℝ), T₀ f = f.comp φ.toContinuousMap := fun f ↦ by
    ext y; dsimp only [T₀]
    rw [weightedCompLinearIsometryEquiv_apply, comp_apply, Homeomorph.toContinuousMap_apply,
      ContinuousMap.one_apply, one_mul]
  refine ⟨T₀, ⟨fun f ↦ ?_, fun f ↦ ?_⟩, fun T' ⟨_, hT'⟩ ↦ ?_⟩
  · rw [hT₀_comp]
    refine ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
    · have hy : 0 ≤ (f.comp φ.toContinuousMap) (φ.symm x) := h (φ.symm x)
      rwa [comp_apply, Homeomorph.toContinuousMap_apply, φ.apply_symm_apply] at hy
    · change 0 ≤ (f.comp φ.toContinuousMap) y
      rw [comp_apply, Homeomorph.toContinuousMap_apply]; exact h (φ y)
  · rw [hT₀_comp, hφ]
  · have hlin : T'.toLinearEquiv.toLinearMap = T₀.toLinearEquiv.toLinearMap :=
      eq_of_eqOn_positiveUnitSphere_continuousMap _ _ fun f ↦
        (hT' f).trans ((hT₀_comp f.1).trans (hφ f).symm).symm
    exact LinearIsometryEquiv.ext fun f ↦ LinearMap.congr_fun hlin f

end PairCompact

end ContinuousMap

namespace MeasureTheory.Lp

section LinftyPositiveSphereExtension

open MeasureTheory WeakDual
open scoped ComplexOrder ENNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

private def ofRealContinuousMap (K : Type*) [TopologicalSpace K] : C(K, ℝ) → C(K, ℂ) :=
  fun u ↦ ⟨fun x ↦ (u x : ℂ), Complex.continuous_ofReal.comp u.continuous⟩

private def reContinuousMap (K : Type*) [TopologicalSpace K] : C(K, ℂ) → C(K, ℝ) :=
  fun F ↦ ⟨fun x ↦ (F x).re, Complex.continuous_re.comp F.continuous⟩

private lemma re_ofRealContinuousMap {K : Type*} [TopologicalSpace K] (u : C(K, ℝ)) :
    reContinuousMap K (ofRealContinuousMap K u) = u := by
  ext x; exact Complex.ofReal_re (u x)

private lemma ofReal_reContinuousMap_of_nonneg {K : Type*} [TopologicalSpace K] {F : C(K, ℂ)}
    (hF : 0 ≤ F) : ofRealContinuousMap K (reContinuousMap K F) = F := by
  ext x
  exact Complex.ext (Complex.ofReal_re _)
    ((Complex.ofReal_im _).trans (Complex.nonneg_iff.mp (hF x)).2)

private lemma isometry_ofRealContinuousMap {K : Type*} [TopologicalSpace K] [CompactSpace K] :
    Isometry (ofRealContinuousMap K) := by
  refine isometry_iff_dist_eq.mpr fun u₁ u₂ ↦ le_antisymm ?_ ?_
  · refine (ContinuousMap.dist_le dist_nonneg).mpr fun x ↦ ?_
    change dist (u₁ x : ℂ) (u₂ x : ℂ) ≤ dist u₁ u₂
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← Real.dist_eq]
    exact ContinuousMap.dist_apply_le_dist x
  · refine (ContinuousMap.dist_le dist_nonneg).mpr fun x ↦ ?_
    have hpt : dist (u₁ x) (u₂ x) =
        dist (ofRealContinuousMap K u₁ x) (ofRealContinuousMap K u₂ x) := by
      change dist (u₁ x) (u₂ x) = dist (u₁ x : ℂ) (u₂ x : ℂ)
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        ← Real.dist_eq]
    exact hpt.trans_le (ContinuousMap.dist_apply_le_dist x)

private lemma norm_ofRealContinuousMap {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (u : C(K, ℝ)) : ‖ofRealContinuousMap K u‖ = ‖u‖ :=
  isometry_ofRealContinuousMap.norm_map_of_map_zero (by ext; simp [ofRealContinuousMap]) u

private lemma ofRealContinuousMap_nonneg_iff {K : Type*} [TopologicalSpace K] {u : C(K, ℝ)} :
    0 ≤ ofRealContinuousMap K u ↔ 0 ≤ u :=
  ⟨fun h x ↦ (Complex.nonneg_iff.mp (h x)).1,
    fun h x ↦ Complex.nonneg_iff.mpr ⟨h x, (Complex.ofReal_im (u x)).symm⟩⟩

private noncomputable def lpTopPosSphereEquiv (μ : Measure α) :
    NormedSpace.positiveUnitSphere (Lp ℂ ∞ μ) ≃ᵢ
      NormedSpace.positiveUnitSphere C(characterSpace ℂ (Lp ℂ ∞ μ), ℝ) where
  toFun f := ⟨reContinuousMap _ (gelfandStarTransform (Lp ℂ ∞ μ) f.1), by
    have hnonneg : 0 ≤ gelfandStarTransform (Lp ℂ ∞ μ) f.1 := (gelfand_nonneg_iff f.1).mpr f.2.2
    have hnormG : ‖gelfandStarTransform (Lp ℂ ∞ μ) f.1‖ = ‖f.1‖ :=
      (gelfandTransform_isometry (Lp ℂ ∞ μ)).norm_map_of_map_zero (map_zero _) f.1
    rw [NormedSpace.mem_positiveUnitSphere_iff, ← norm_ofRealContinuousMap,
      ofReal_reContinuousMap_of_nonneg hnonneg, hnormG, f.2.1]
    exact ⟨rfl, fun φ ↦ (Complex.nonneg_iff.mp (hnonneg φ)).1⟩⟩
  invFun u := ⟨(gelfandStarTransform (Lp ℂ ∞ μ)).symm (ofRealContinuousMap _ u.1), by
    let g₁ := gelfandStarTransform (Lp ℂ ∞ μ)
    let x : Lp ℂ ∞ μ := g₁.symm (ofRealContinuousMap _ u.1)
    have happly : g₁ x = ofRealContinuousMap _ u.1 := g₁.apply_symm_apply _
    have hnormG : ‖g₁ x‖ = ‖x‖ :=
      (gelfandTransform_isometry (Lp ℂ ∞ μ)).norm_map_of_map_zero (map_zero _) x
    rw [NormedSpace.mem_positiveUnitSphere_iff, ← hnormG, ← gelfand_nonneg_iff, happly,
      norm_ofRealContinuousMap, ofRealContinuousMap_nonneg_iff]
    exact u.2⟩
  left_inv f := Subtype.ext (by
    dsimp only
    rw [ofReal_reContinuousMap_of_nonneg ((gelfand_nonneg_iff f.1).mpr f.2.2),
      (gelfandStarTransform (Lp ℂ ∞ μ)).symm_apply_apply])
  right_inv u := Subtype.ext (by
    dsimp only; rw [(gelfandStarTransform (Lp ℂ ∞ μ)).apply_symm_apply, re_ofRealContinuousMap])
  isometry_toFun := isometry_iff_dist_eq.mpr fun f₁ f₂ ↦ by
    let g₁ := gelfandStarTransform (Lp ℂ ∞ μ)
    change dist (reContinuousMap _ (g₁ f₁.1)) (reContinuousMap _ (g₁ f₂.1)) = dist f₁.1 f₂.1
    rw [← isometry_ofRealContinuousMap.dist_eq,
      ofReal_reContinuousMap_of_nonneg ((gelfand_nonneg_iff f₁.1).mpr f₁.2.2),
      ofReal_reContinuousMap_of_nonneg ((gelfand_nonneg_iff f₂.1).mpr f₂.2.2)]
    exact (gelfandTransform_isometry (Lp ℂ ∞ μ)).dist_eq f₁.1 f₂.1

private noncomputable def compStarAlgEquivOfHomeomorph {K₁ K₂ : Type*}
    [TopologicalSpace K₁] [TopologicalSpace K₂] (φ : K₂ ≃ₜ K₁) :
    C(K₁, ℂ) ≃⋆ₐ[ℂ] C(K₂, ℂ) where
  toFun F := F.comp φ.toContinuousMap
  invFun G := G.comp φ.symm.toContinuousMap
  left_inv F := by
    ext x
    simp only [ContinuousMap.comp_apply, Homeomorph.toContinuousMap_apply, φ.apply_symm_apply]
  right_inv G := by
    ext y
    simp only [ContinuousMap.comp_apply, Homeomorph.toContinuousMap_apply, φ.symm_apply_apply]
  map_mul' _ _ := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  map_star' _ := by ext; rfl

/-- Every surjective isometry between the positive unit spheres of `Lp ℂ ∞ μ` and `Lp ℂ ∞ ν`
extends uniquely to a `ℂ`-algebra `*`-isomorphism `Lp ℂ ∞ μ ≃⋆ₐ[ℂ] Lp ℂ ∞ ν`. -/
theorem existsUnique_starAlgEquiv_of_positiveUnitSphere
    {Δ : NormedSpace.positiveUnitSphere (Lp ℂ ∞ μ) → NormedSpace.positiveUnitSphere (Lp ℂ ∞ ν)}
    (hsurj : Function.Surjective Δ) (hiso : Isometry Δ) :
    ∃! e : Lp ℂ ∞ μ ≃⋆ₐ[ℂ] Lp ℂ ∞ ν,
      ∀ f : NormedSpace.positiveUnitSphere (Lp ℂ ∞ μ), e f.1 = (Δ f).1 := by
  let E₁ := lpTopPosSphereEquiv μ
  let E₂ := lpTopPosSphereEquiv ν
  let Δ_real : NormedSpace.positiveUnitSphere C(characterSpace ℂ (Lp ℂ ∞ μ), ℝ) →
      NormedSpace.positiveUnitSphere C(characterSpace ℂ (Lp ℂ ∞ ν), ℝ) :=
    fun u ↦ E₂ (Δ (E₁.symm u))
  obtain ⟨φ, hφ, -⟩ := ContinuousMap.existsUnique_homeomorph_of_positiveUnitSphere
    (E₂.surjective.comp (hsurj.comp E₁.symm.surjective))
    (E₂.isometry.comp (hiso.comp E₁.symm.isometry))
  let g₁ := gelfandStarTransform (Lp ℂ ∞ μ)
  let g₂ := gelfandStarTransform (Lp ℂ ∞ ν)
  let e : Lp ℂ ∞ μ ≃⋆ₐ[ℂ] Lp ℂ ∞ ν :=
    g₁.trans ((compStarAlgEquivOfHomeomorph φ).trans g₂.symm)
  have he_ext : ∀ f : NormedSpace.positiveUnitSphere (Lp ℂ ∞ μ), e f.1 = (Δ f).1 := fun f ↦ by
    have hre : reContinuousMap _ (g₂ (Δ f).1) = (E₁ f).1.comp φ.toContinuousMap := by
      have h1 : (E₂ (Δ (E₁.symm (E₁ f)))).1 = (E₁ f).1.comp φ.toContinuousMap := hφ (E₁ f)
      rwa [E₁.symm_apply_apply] at h1
    have hg₂_eq : g₂ (Δ f).1 = compStarAlgEquivOfHomeomorph φ (g₁ f.1) := by
      calc g₂ (Δ f).1
          = ofRealContinuousMap _ (reContinuousMap _ (g₂ (Δ f).1)) :=
            (ofReal_reContinuousMap_of_nonneg ((gelfand_nonneg_iff (Δ f).1).mpr (Δ f).2.2)).symm
        _ = ofRealContinuousMap _ ((E₁ f).1.comp φ.toContinuousMap) := by rw [hre]
        _ = (ofRealContinuousMap _ (reContinuousMap _ (g₁ f.1))).comp φ.toContinuousMap := rfl
        _ = compStarAlgEquivOfHomeomorph φ (g₁ f.1) := by
          rw [ofReal_reContinuousMap_of_nonneg ((gelfand_nonneg_iff f.1).mpr f.2.2)]; rfl
    apply g₂.injective
    change g₂ (g₂.symm (compStarAlgEquivOfHomeomorph φ (g₁ f.1))) = g₂ (Δ f).1
    rw [g₂.apply_symm_apply, hg₂_eq]
  refine ⟨e, he_ext, fun e' he' ↦ ?_⟩
  have hlin : e'.toAlgEquiv.toLinearMap = e.toAlgEquiv.toLinearMap :=
    eq_of_eqOn_positiveUnitSphere _ _ fun u hu ↦ (he' ⟨u, hu⟩).trans (he_ext ⟨u, hu⟩).symm
  exact StarAlgEquiv.ext fun x ↦ LinearMap.congr_fun hlin x

/-- Every surjective isometry between the positive unit spheres of `Lp ℂ ∞ μ` and `Lp ℂ ∞ ν`
extends uniquely to a complex-linear isometric order isomorphism `Lp ℂ ∞ μ ≃ₗᵢ[ℂ] Lp ℂ ∞ ν`. -/
theorem existsUnique_isComplexLinearIsometricOrderIso_of_positiveUnitSphere_top
    {Δ : NormedSpace.positiveUnitSphere (Lp ℂ ∞ μ) → NormedSpace.positiveUnitSphere (Lp ℂ ∞ ν)}
    (hsurj : Function.Surjective Δ) (hiso : Isometry Δ) :
    ∃! Φ : Lp ℂ ∞ μ ≃ₗᵢ[ℂ] Lp ℂ ∞ ν,
      NormedSpace.IsComplexLinearIsometricOrderIso Φ ∧
        ∀ f : NormedSpace.positiveUnitSphere (Lp ℂ ∞ μ), Φ f.1 = (Δ f).1 := by
  obtain ⟨e, he, -⟩ := existsUnique_starAlgEquiv_of_positiveUnitSphere hsurj hiso
  let Φ : Lp ℂ ∞ μ ≃ₗᵢ[ℂ] Lp ℂ ∞ ν := linearIsometryEquivOfStarAlgEquiv e
  refine ⟨Φ, ⟨isComplexLinearIsometricOrderIso_of_starAlgEquiv e, he⟩, fun Φ' ⟨_, hΦ'⟩ ↦ ?_⟩
  have hlin : Φ'.toLinearEquiv.toLinearMap = Φ.toLinearEquiv.toLinearMap :=
    eq_of_eqOn_positiveUnitSphere _ _ fun u hu ↦ (hΦ' ⟨u, hu⟩).trans (he ⟨u, hu⟩).symm
  exact LinearIsometryEquiv.ext fun x ↦ LinearMap.congr_fun hlin x

end LinftyPositiveSphereExtension

end MeasureTheory.Lp
