/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.GaussianTail.SzarekWerner
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Quantile

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FinCases

/-!
# Convex Affine Constraint Screening and Gaussian Chance-Constraint Reformulations

This module develops two reusable pillars for convex and stochastic optimization:

1. **Convex affine constraint screening and projection invariance
   (`namespace PaperLib.Optimization`)**:
   symmetric box-constrained feasible sets `PaperLib.Optimization.symmBoxFeasible` over a convex
   domain `Q`, the screened active constraint index set `PaperLib.Optimization.screenedActiveSet`,
   exact feasible-set invariance `PaperLib.Optimization.symmBoxFeasible_eq_univ_of_subset`
   whenever `Q` is convex, the full constraint system is feasible, and all screened active indices
   are retained, domain and projection monotonicity
   (`PaperLib.Optimization.screenedActiveSet_mono_domain`,
   `PaperLib.Optimization.screenedActiveSet_subset_of_proj`), and pullback invariance for
   arbitrary multi-indexed constraint families
   (`PaperLib.Optimization.family_pullback_feasible_eq_of_subset`,
   `PaperLib.Optimization.pullback_feasible_eq_of_subset`).
2. **Exact Gaussian linear and reserve chance-constraint reformulations
   (`namespace PaperLib.ProbabilityTheory`)**: directional projection variance
   `PaperLib.ProbabilityTheory.gaussianProjVar` and standard deviation
   `PaperLib.ProbabilityTheory.gaussianProjStd` for multivariate Gaussian vectors, exact
   deterministic quantile reformulations for upper and lower affine chance constraints
   (`PaperLib.ProbabilityTheory.prob_add_inner_le_iff_of_hasLaw`,
   `PaperLib.ProbabilityTheory.prob_le_add_inner_iff_of_hasLaw`), and symmetric two-sided reserve
   chance-constraint reformulation
   (`PaperLib.ProbabilityTheory.prob_symm_inner_le_iff_of_hasLaw`), together with private
   non-vacuity and sharpness witnesses on `Fin 2 → ℝ`.

## Main declarations

- `PaperLib.Optimization.symmBoxFeasible`, `PaperLib.Optimization.symmBoxFeasible_def`,
  `PaperLib.Optimization.mem_symmBoxFeasible_iff`, `PaperLib.Optimization.symmBoxFeasible_antitone`,
  `PaperLib.Optimization.symmBoxFeasible_empty`, `PaperLib.Optimization.convex_symmBoxFeasible`.
- `PaperLib.Optimization.screenedActiveSet`, `PaperLib.Optimization.screenedActiveSet_def`,
  `PaperLib.Optimization.mem_screenedActiveSet_iff`,
  `PaperLib.Optimization.mem_screenedActiveSet_iff_exists`.
- `PaperLib.Optimization.symmBoxFeasible_eq_univ_of_subset`,
  `PaperLib.Optimization.symmBoxFeasible_screenedActiveSet_eq_univ`,
  `PaperLib.Optimization.screenedActiveSet_mono_domain`,
  `PaperLib.Optimization.screenedActiveSet_subset_of_proj`,
  `PaperLib.Optimization.family_pullback_feasible_eq_of_subset`,
  `PaperLib.Optimization.pullback_feasible_eq_of_subset`.
- `PaperLib.ProbabilityTheory.gaussianProjVar`, `PaperLib.ProbabilityTheory.gaussianProjVar_def`,
  `PaperLib.ProbabilityTheory.gaussianProjVar_apply`,
  `PaperLib.ProbabilityTheory.gaussianProjStd`, `PaperLib.ProbabilityTheory.gaussianProjStd_def`,
  `PaperLib.ProbabilityTheory.gaussianProjStd_apply`,
  `PaperLib.ProbabilityTheory.gaussianProjVar_nonneg`,
  `PaperLib.ProbabilityTheory.gaussianProjStd_nonneg`,
  `PaperLib.ProbabilityTheory.gaussianProjVar_eq_sum`,
  `PaperLib.ProbabilityTheory.gaussianProjVar_neg`,
  `PaperLib.ProbabilityTheory.gaussianProjStd_neg`,
  `PaperLib.ProbabilityTheory.gaussianProjVar_smul`,
  `PaperLib.ProbabilityTheory.gaussianProjStd_smul`.
- `PaperLib.ProbabilityTheory.quantile_gaussianReal_zero_one_one_sub_nonneg`,
  `PaperLib.ProbabilityTheory.prob_add_inner_le_iff_of_hasLaw`,
  `PaperLib.ProbabilityTheory.prob_le_add_inner_iff_of_hasLaw`,
  `PaperLib.ProbabilityTheory.prob_symm_inner_le_iff_of_hasLaw`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix NNReal RealInnerProductSpace

namespace PaperLib.Optimization

/-! ### Part 1: Convex Affine Constraint Screening and Projection Invariance -/

section SymmBoxFeasible

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Symmetric box-constrained feasible region `{z ∈ Q | ∀ k ∈ S, -b k ≤ f k z ∧ f k z ≤ b k}`
for an indexed family of real-valued affine maps `f : ι → E →ᵃ[ℝ] ℝ` over a domain `Q : Set E`. -/
@[expose]
def symmBoxFeasible (Q : Set E) (f : ι → E →ᵃ[ℝ] ℝ) (b : ι → ℝ) (S : Finset ι) : Set E :=
  {z ∈ Q | ∀ k ∈ S, -b k ≤ f k z ∧ f k z ≤ b k}

/-- Definitional expansion of `PaperLib.Optimization.symmBoxFeasible`. -/
theorem symmBoxFeasible_def (Q : Set E) (f : ι → E →ᵃ[ℝ] ℝ) (b : ι → ℝ) (S : Finset ι) :
    symmBoxFeasible Q f b S = {z ∈ Q | ∀ k ∈ S, -b k ≤ f k z ∧ f k z ≤ b k} :=
  rfl

/-- Membership characterization for `PaperLib.Optimization.symmBoxFeasible`. -/
@[grind =]
theorem mem_symmBoxFeasible_iff {Q : Set E} {f : ι → E →ᵃ[ℝ] ℝ} {b : ι → ℝ} {S : Finset ι}
    {z : E} :
    z ∈ symmBoxFeasible Q f b S ↔ z ∈ Q ∧ ∀ k ∈ S, -b k ≤ f k z ∧ f k z ≤ b k :=
  Iff.rfl

/-- Enlarging the retained constraint set shrinks `PaperLib.Optimization.symmBoxFeasible`. -/
theorem symmBoxFeasible_antitone (Q : Set E) (f : ι → E →ᵃ[ℝ] ℝ) (b : ι → ℝ) :
    Antitone (symmBoxFeasible Q f b) :=
  fun _ _ hsub _ hz ↦ ⟨hz.1, fun k hk ↦ hz.2 k (hsub hk)⟩

/-- Retaining no box constraints leaves the base domain `Q` unchanged. -/
@[simp]
theorem symmBoxFeasible_empty (Q : Set E) (f : ι → E →ᵃ[ℝ] ℝ) (b : ι → ℝ) :
    symmBoxFeasible Q f b ∅ = Q := by
  ext z
  simp [mem_symmBoxFeasible_iff]

/-- If `Q` is convex, then `PaperLib.Optimization.symmBoxFeasible Q f b S` is convex for
every `S`. -/
theorem convex_symmBoxFeasible {Q : Set E} (hQ : Convex ℝ Q) (f : ι → E →ᵃ[ℝ] ℝ) (b : ι → ℝ)
    (S : Finset ι) : Convex ℝ (symmBoxFeasible Q f b S) := by
  intro z₀ hz₀ z₁ hz₁ t₀ t₁ ht₀ ht₁ hsum
  refine ⟨hQ hz₀.1 hz₁.1 ht₀ ht₁ hsum, fun k hk ↦ ?_⟩
  have hlin : f k (t₀ • z₀ + t₁ • z₁) = t₀ * f k z₀ + t₁ * f k z₁ := by
    have hsmul : t₀ • z₀ + t₁ • z₁ = AffineMap.lineMap z₀ z₁ t₁ := by
      rw [AffineMap.lineMap_apply_module, ← hsum, add_sub_cancel_right]
    rw [hsmul, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring, ← hsum, add_sub_cancel_right]
  rw [hlin]
  constructor
  · calc
      -b k = t₀ * (-b k) + t₁ * (-b k) := by
        rw [← add_mul, hsum, one_mul]
      _ ≤ t₀ * f k z₀ + t₁ * f k z₁ :=
        add_le_add (mul_le_mul_of_nonneg_left (hz₀.2 k hk).1 ht₀)
          (mul_le_mul_of_nonneg_left (hz₁.2 k hk).1 ht₁)
  · calc
      t₀ * f k z₀ + t₁ * f k z₁ ≤ t₀ * b k + t₁ * b k :=
        add_le_add (mul_le_mul_of_nonneg_left (hz₀.2 k hk).2 ht₀)
          (mul_le_mul_of_nonneg_left (hz₁.2 k hk).2 ht₁)
      _ = b k := by
        rw [← add_mul, hsum, one_mul]

end SymmBoxFeasible

section ScreenedActiveSet

variable {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]

/-- The finite set of indices `j : ι` that are not strictly redundant on `Q`: an index `j` is
screened out (omitted from `screenedActiveSet Q f b`) precisely when every `z ∈ Q` satisfying
`-b k ≤ f k z ≤ b k` for all `k ≠ j` automatically satisfies `-b j < f j z < b j`. -/
@[expose]
noncomputable def screenedActiveSet (Q : Set E) (f : ι → E →ᵃ[ℝ] ℝ) (b : ι → ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter fun j ↦
    ¬ (∀ z ∈ Q, (∀ k ≠ j, -b k ≤ f k z ∧ f k z ≤ b k) → -b j < f j z ∧ f j z < b j)

/-- Definitional expansion of `PaperLib.Optimization.screenedActiveSet`. -/
theorem screenedActiveSet_def (Q : Set E) (f : ι → E →ᵃ[ℝ] ℝ) (b : ι → ℝ) :
    screenedActiveSet Q f b =
      (by classical exact Finset.univ.filter fun j ↦
        ¬ (∀ z ∈ Q, (∀ k ≠ j, -b k ≤ f k z ∧ f k z ≤ b k) → -b j < f j z ∧ f j z < b j)) :=
  rfl

/-- Membership characterization for `PaperLib.Optimization.screenedActiveSet`. -/
@[grind =]
theorem mem_screenedActiveSet_iff {Q : Set E} {f : ι → E →ᵃ[ℝ] ℝ} {b : ι → ℝ} {j : ι} :
    j ∈ screenedActiveSet Q f b ↔
      ¬ (∀ z ∈ Q, (∀ k ≠ j, -b k ≤ f k z ∧ f k z ≤ b k) → -b j < f j z ∧ f j z < b j) := by
  classical simp [screenedActiveSet]

/-- Existential witness characterization for membership in
`PaperLib.Optimization.screenedActiveSet`: `j ∈ screenedActiveSet Q f b` iff there exists `z ∈ Q`
satisfying all other box constraints `k ≠ j` while reaching or violating `-b j` or `b j`. -/
theorem mem_screenedActiveSet_iff_exists {Q : Set E} {f : ι → E →ᵃ[ℝ] ℝ} {b : ι → ℝ} {j : ι} :
    j ∈ screenedActiveSet Q f b ↔
      ∃ z ∈ Q, (∀ k ≠ j, -b k ≤ f k z ∧ f k z ≤ b k) ∧ (f j z ≤ -b j ∨ b j ≤ f j z) := by
  rw [mem_screenedActiveSet_iff]
  push Not
  simp only [imp_iff_not_or, not_lt]

private lemma lineMap_mem_box_of_le_crossing {f : E →ᵃ[ℝ] ℝ} {b : ℝ} {z₀ z₁ : E}
    (hz₀ : -b ≤ f z₀ ∧ f z₀ ≤ b) (hz₁ : ¬ (-b ≤ f z₁ ∧ f z₁ ≤ b)) :
    let t := if b < f z₁ then (b - f z₀) / (f z₁ - f z₀) else (f z₀ + b) / (f z₀ - f z₁)
    (0 ≤ t ∧ t < 1) ∧
      (∀ s, 0 ≤ s → s ≤ t →
        -b ≤ f (AffineMap.lineMap z₀ z₁ s) ∧ f (AffineMap.lineMap z₀ z₁ s) ≤ b) ∧
      ¬ (-b < f (AffineMap.lineMap z₀ z₁ t) ∧ f (AffineMap.lineMap z₀ z₁ t) < b) := by
  intro t
  by_cases hgt : b < f z₁
  · have ht_eq : t = (b - f z₀) / (f z₁ - f z₀) := by simp [t, hgt]
    have hden : 0 < f z₁ - f z₀ := sub_pos.mpr (hz₀.2.trans_lt hgt)
    have ht0 : 0 ≤ t := ht_eq ▸ div_nonneg (sub_nonneg.mpr hz₀.2) hden.le
    have ht1 : t < 1 := ht_eq ▸ (div_lt_one hden).mpr (sub_lt_sub_right hgt (f z₀))
    refine ⟨⟨ht0, ht1⟩, fun s hs0 hst ↦ ?_, fun hstrict ↦ ?_⟩
    · rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring']
      have hs_le_num : s * (f z₁ - f z₀) ≤ b - f z₀ := by
        rw [ht_eq] at hst
        exact (le_div_iff₀ hden).mp hst
      exact ⟨by nlinarith [hz₀.1], by linarith⟩
    · have hval : f (AffineMap.lineMap z₀ z₁ t) = b := by
        rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring', ht_eq,
          div_mul_cancel₀ _ hden.ne', sub_add_cancel]
      exact hstrict.2.ne hval
  · have hlt : f z₁ < -b := by
      push Not at hgt
      by_contra hge
      push Not at hge
      exact hz₁ ⟨hge, hgt⟩
    have ht_eq : t = (f z₀ + b) / (f z₀ - f z₁) := by simp [t, hgt]
    have hden : 0 < f z₀ - f z₁ := sub_pos.mpr (hlt.trans_le hz₀.1)
    have ht0 : 0 ≤ t := ht_eq ▸ div_nonneg (by linarith [hz₀.1]) hden.le
    have ht1 : t < 1 := ht_eq ▸ (div_lt_one hden).mpr (by linarith)
    refine ⟨⟨ht0, ht1⟩, fun s hs0 hst ↦ ?_, fun hstrict ↦ ?_⟩
    · rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring']
      have hs_le_num : s * (f z₀ - f z₁) ≤ f z₀ + b := by
        rw [ht_eq] at hst
        exact (le_div_iff₀ hden).mp hst
      have hlin_eq : s * (f z₁ - f z₀) + f z₀ = f z₀ - s * (f z₀ - f z₁) := by ring
      rw [hlin_eq]
      exact ⟨by linarith, by nlinarith [hz₀.2]⟩
    · have hval : f (AffineMap.lineMap z₀ z₁ t) = -b := by
        rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring', ht_eq]
        have hlin_eq :
            (f z₀ + b) / (f z₀ - f z₁) * (f z₁ - f z₀) + f z₀ =
              f z₀ - (f z₀ + b) / (f z₀ - f z₁) * (f z₀ - f z₁) := by ring
        rw [hlin_eq, div_mul_cancel₀ _ hden.ne']
        ring
      exact hstrict.1.ne' hval

/-- **Convex Affine Screening Invariance**: if `Q` is convex, the full box-constrained region
`symmBoxFeasible Q f b Finset.univ` is nonempty, and `S` contains `screenedActiveSet Q f b`, then
dropping all constraints outside `S` preserves the feasible region identically. -/
theorem symmBoxFeasible_eq_univ_of_subset {Q : Set E} {f : ι → E →ᵃ[ℝ] ℝ} {b : ι → ℝ}
    {S : Finset ι} (hQ : Convex ℝ Q) (hne : (symmBoxFeasible Q f b Finset.univ).Nonempty)
    (hsub : screenedActiveSet Q f b ⊆ S) :
    symmBoxFeasible Q f b S = symmBoxFeasible Q f b Finset.univ := by
  classical
  refine Subset.antisymm (fun z₁ hz₁ ↦ ?_)
    (symmBoxFeasible_antitone Q f b (Finset.subset_univ S))
  by_contra hz₁_univ
  obtain ⟨z₀, hz₀⟩ := hne
  let V : Finset ι := Finset.univ.filter fun k ↦ ¬ (-b k ≤ f k z₁ ∧ f k z₁ ≤ b k)
  have hVne : V.Nonempty := by
    by_contra hVempty
    rw [Finset.not_nonempty_iff_eq_empty] at hVempty
    apply hz₁_univ
    refine ⟨hz₁.1, fun k _ ↦ ?_⟩
    by_contra hk
    have hmem : k ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    rw [hVempty] at hmem
    exact Finset.notMem_empty k hmem
  let t : ι → ℝ := fun k ↦
    if b k < f k z₁ then (b k - f k z₀) / (f k z₁ - f k z₀)
    else (f k z₀ + b k) / (f k z₀ - f k z₁)
  obtain ⟨j, hjV, hjmin⟩ := Finset.exists_min_image V t hVne
  have hj_viol : ¬ (-b j ≤ f j z₁ ∧ f j z₁ ≤ b j) := (Finset.mem_filter.mp hjV).2
  have hj_spec := lineMap_mem_box_of_le_crossing (hz₀.2 j (Finset.mem_univ j)) hj_viol
  have htj0 : 0 ≤ t j := hj_spec.1.1
  have htj1 : t j < 1 := hj_spec.1.2
  let zStar : E := AffineMap.lineMap z₀ z₁ (t j)
  have hzStar_Q : zStar ∈ Q := by
    rw [show zStar = (1 - t j) • z₀ + t j • z₁ from AffineMap.lineMap_apply_module z₀ z₁ (t j)]
    exact hQ hz₀.1 hz₁.1 (sub_nonneg.mpr htj1.le) htj0 (sub_add_cancel 1 (t j))
  have hzStar_other : ∀ k ≠ j, -b k ≤ f k zStar ∧ f k zStar ≤ b k := by
    intro k _
    by_cases hkV : k ∈ V
    · have hk_viol : ¬ (-b k ≤ f k z₁ ∧ f k z₁ ≤ b k) := (Finset.mem_filter.mp hkV).2
      have hk_spec := lineMap_mem_box_of_le_crossing (hz₀.2 k (Finset.mem_univ k)) hk_viol
      exact hk_spec.2.1 (t j) htj0 (hjmin k hkV)
    · have hk_feas : -b k ≤ f k z₁ ∧ f k z₁ ≤ b k := by
        by_contra hnot
        exact hkV (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hnot⟩)
      have hk_base := hz₀.2 k (Finset.mem_univ k)
      have hlin : f k zStar = (1 - t j) * f k z₀ + t j * f k z₁ := by
        rw [show zStar = AffineMap.lineMap z₀ z₁ (t j) from rfl,
          AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring]
      rw [hlin]
      have h1tj : 0 ≤ 1 - t j := sub_nonneg.mpr htj1.le
      constructor
      · calc
          -b k = (1 - t j) * (-b k) + t j * (-b k) := by ring
          _ ≤ (1 - t j) * f k z₀ + t j * f k z₁ :=
            add_le_add (mul_le_mul_of_nonneg_left hk_base.1 h1tj)
              (mul_le_mul_of_nonneg_left hk_feas.1 htj0)
      · calc
          (1 - t j) * f k z₀ + t j * f k z₁ ≤ (1 - t j) * b k + t j * b k :=
            add_le_add (mul_le_mul_of_nonneg_left hk_base.2 h1tj)
              (mul_le_mul_of_nonneg_left hk_feas.2 htj0)
          _ = b k := by ring
  have hj_active : j ∈ screenedActiveSet Q f b :=
    mem_screenedActiveSet_iff.mpr fun hred ↦
      hj_spec.2.2 (hred zStar hzStar_Q hzStar_other)
  exact hj_viol (hz₁.2 j (hsub hj_active))

/-- Retaining exactly `screenedActiveSet Q f b` recovers `symmBoxFeasible Q f b Finset.univ`. -/
theorem symmBoxFeasible_screenedActiveSet_eq_univ {Q : Set E} {f : ι → E →ᵃ[ℝ] ℝ} {b : ι → ℝ}
    (hQ : Convex ℝ Q) (hne : (symmBoxFeasible Q f b Finset.univ).Nonempty) :
    symmBoxFeasible Q f b (screenedActiveSet Q f b) = symmBoxFeasible Q f b Finset.univ :=
  symmBoxFeasible_eq_univ_of_subset hQ hne Subset.rfl

/-- Shrinking the convex domain shrinks the screened active set (domain monotonicity). -/
theorem screenedActiveSet_mono_domain {Q₁ Q₂ : Set E} {f : ι → E →ᵃ[ℝ] ℝ} {b : ι → ℝ}
    (hQ : Q₁ ⊆ Q₂) : screenedActiveSet Q₁ f b ⊆ screenedActiveSet Q₂ f b := by
  intro j hj
  rw [mem_screenedActiveSet_iff_exists] at hj ⊢
  obtain ⟨z, hzQ, hother, hviol⟩ := hj
  exact ⟨z, hQ hzQ, hother, hviol⟩

end ScreenedActiveSet

section PullbackScreening

variable {ι E₁ E₂ : Type*} [Fintype ι] [AddCommGroup E₁] [Module ℝ E₁]
  [AddCommGroup E₂] [Module ℝ E₂]

/-- **Projection Monotonicity of Screened Active Sets**: if a map `π : E₁ → E₂` sends `Q₁` into
`Q₂` and intertwines `f₁` with `f₂`, then
`screenedActiveSet Q₁ f₁ b ⊆ screenedActiveSet Q₂ f₂ b`. -/
theorem screenedActiveSet_subset_of_proj {Q₁ : Set E₁} {Q₂ : Set E₂}
    {f₁ : ι → E₁ →ᵃ[ℝ] ℝ} {f₂ : ι → E₂ →ᵃ[ℝ] ℝ} {b : ι → ℝ} {π : E₁ → E₂}
    (hπ : ∀ z ∈ Q₁, π z ∈ Q₂ ∧ ∀ k, f₁ k z = f₂ k (π z)) :
    screenedActiveSet Q₁ f₁ b ⊆ screenedActiveSet Q₂ f₂ b := by
  intro j hj
  rw [mem_screenedActiveSet_iff_exists] at hj ⊢
  obtain ⟨z, hzQ, hother, hviol⟩ := hj
  obtain ⟨hπQ, hπf⟩ := hπ z hzQ
  refine ⟨π z, hπQ, fun k hk ↦ ?_, ?_⟩
  · rw [← hπf k]
    exact hother k hk
  · rw [← hπf j]
    exact hviol

end PullbackScreening

section FamilyPullbackScreening

/-- **Multi-Family Pullback Screening Invariance**: for any decision space `X`, subset `P : Set X`,
index type `α`, and constraint family `g : α → X → ι → ℝ` factoring through affine maps
`f : ι → E →ᵃ[ℝ] ℝ` on a convex domain `Q : Set E` via `π : α → X → E`, retaining any
`S ⊇ screenedActiveSet Q f b` preserves the exact pullback feasible region on `P` whenever
`symmBoxFeasible Q f b Finset.univ` is nonempty. -/
theorem family_pullback_feasible_eq_of_subset {X E ι α : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] {P : Set X} {g : α → X → ι → ℝ} {Q : Set E}
    {f : ι → E →ᵃ[ℝ] ℝ} {b : ι → ℝ} {π : α → X → E} {S : Finset ι}
    (hπ : ∀ a x, x ∈ P → π a x ∈ Q ∧ ∀ k, g a x k = f k (π a x))
    (hQ : Convex ℝ Q) (hne : (symmBoxFeasible Q f b Finset.univ).Nonempty)
    (hsub : screenedActiveSet Q f b ⊆ S) :
    {x ∈ P | ∀ a, ∀ k ∈ S, -b k ≤ g a x k ∧ g a x k ≤ b k} =
      {x ∈ P | ∀ a, ∀ k, -b k ≤ g a x k ∧ g a x k ≤ b k} := by
  have heq : symmBoxFeasible Q f b S = symmBoxFeasible Q f b Finset.univ :=
    symmBoxFeasible_eq_univ_of_subset hQ hne hsub
  ext x
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨hxP, hxS⟩ ↦ ⟨hxP, fun a k ↦ ?_⟩,
    fun ⟨hxP, hxall⟩ ↦ ⟨hxP, fun a k _ ↦ hxall a k⟩⟩
  obtain ⟨hπQ, hπf⟩ := hπ a x hxP
  have hmemS : π a x ∈ symmBoxFeasible Q f b S := by
    refine mem_symmBoxFeasible_iff.mpr ⟨hπQ, fun j hj ↦ ?_⟩
    rw [← hπf j]
    exact hxS a j hj
  have hmemUniv : π a x ∈ symmBoxFeasible Q f b Finset.univ := heq ▸ hmemS
  rw [hπf k]
  exact (mem_symmBoxFeasible_iff.mp hmemUniv).2 k (Finset.mem_univ k)

/-- **Single-Map Pullback Screening Invariance**: specialization of
`PaperLib.Optimization.family_pullback_feasible_eq_of_subset` to a single projection map
`π : X → E`. -/
theorem pullback_feasible_eq_of_subset {X E ι : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] {P : Set X} {g : X → ι → ℝ} {Q : Set E}
    {f : ι → E →ᵃ[ℝ] ℝ} {b : ι → ℝ} {π : X → E} {S : Finset ι}
    (hπ : ∀ x ∈ P, π x ∈ Q ∧ ∀ k, g x k = f k (π x))
    (hQ : Convex ℝ Q) (hne : (symmBoxFeasible Q f b Finset.univ).Nonempty)
    (hsub : screenedActiveSet Q f b ⊆ S) :
    {x ∈ P | ∀ k ∈ S, -b k ≤ g x k ∧ g x k ≤ b k} =
      {x ∈ P | ∀ k, -b k ≤ g x k ∧ g x k ≤ b k} := by
  have hfam := family_pullback_feasible_eq_of_subset (α := Unit) (g := fun _ ↦ g)
    (π := fun _ ↦ π) (fun _ x hx ↦ hπ x hx) hQ hne hsub
  simpa using hfam

end FamilyPullbackScreening

end PaperLib.Optimization

/-! ### Part 2: Exact Gaussian Linear and Reserve Chance-Constraint Reformulations -/

namespace PaperLib.ProbabilityTheory

section GaussianProjection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Directional projection variance `⟪q, S q⟫` of a covariance matrix `S : Matrix ι ι ℝ` along
direction `q : EuclideanSpace ℝ ι`. -/
@[expose]
noncomputable def gaussianProjVar (S : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) : ℝ :=
  ⟪q, S.toEuclideanLin q⟫

/-- Definitional expansion of `PaperLib.ProbabilityTheory.gaussianProjVar`. -/
theorem gaussianProjVar_def (S : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) :
    gaussianProjVar S q = ⟪q, S.toEuclideanLin q⟫ :=
  rfl

/-- Evaluation formula for `PaperLib.ProbabilityTheory.gaussianProjVar`. -/
@[simp, grind =]
theorem gaussianProjVar_apply (S : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) :
    gaussianProjVar S q = ⟪q, S.toEuclideanLin q⟫ :=
  rfl

/-- Directional projection standard deviation `√(gaussianProjVar S q)` along direction `q`. -/
@[expose]
noncomputable def gaussianProjStd (S : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) : ℝ :=
  √(gaussianProjVar S q)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.gaussianProjStd`. -/
theorem gaussianProjStd_def (S : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) :
    gaussianProjStd S q = √(gaussianProjVar S q) :=
  rfl

/-- Evaluation formula for `PaperLib.ProbabilityTheory.gaussianProjStd`. -/
@[simp, grind =]
theorem gaussianProjStd_apply (S : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) :
    gaussianProjStd S q = √(gaussianProjVar S q) :=
  rfl

/-- For a positive-semidefinite covariance matrix `S`, `gaussianProjVar S q` is nonnegative. -/
theorem gaussianProjVar_nonneg {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (q : EuclideanSpace ℝ ι) : 0 ≤ gaussianProjVar S q :=
  (Matrix.isPositive_toEuclideanLin_iff.mpr hS).inner_nonneg_right q

/-- `gaussianProjStd S q` is always nonnegative. -/
theorem gaussianProjStd_nonneg (S : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) :
    0 ≤ gaussianProjStd S q :=
  Real.sqrt_nonneg _

/-- Double-sum coordinate expansion of `gaussianProjVar S q`. -/
theorem gaussianProjVar_eq_sum (S : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) :
    gaussianProjVar S q = ∑ i, ∑ j, q i * S i j * q j := by
  simp only [gaussianProjVar_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Sign invariance of `gaussianProjVar` under negation of the direction vector. -/
theorem gaussianProjVar_neg (S : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) :
    gaussianProjVar S (-q) = gaussianProjVar S q := by
  simp only [gaussianProjVar_apply, map_neg, inner_neg_left, inner_neg_right, neg_neg]

/-- Sign invariance of `gaussianProjStd` under negation of the direction vector. -/
theorem gaussianProjStd_neg (S : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) :
    gaussianProjStd S (-q) = gaussianProjStd S q := by
  simp only [gaussianProjStd_apply, gaussianProjVar_neg]

/-- Quadratic scaling of `gaussianProjVar` under scalar multiplication of the direction vector. -/
theorem gaussianProjVar_smul (S : Matrix ι ι ℝ) (c : ℝ) (q : EuclideanSpace ℝ ι) :
    gaussianProjVar S (c • q) = c ^ 2 * gaussianProjVar S q := by
  simp only [gaussianProjVar_apply, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
  ring

/-- Positive homogeneity of `gaussianProjStd` under scalar multiplication of the direction
vector. -/
theorem gaussianProjStd_smul (S : Matrix ι ι ℝ) (c : ℝ) (q : EuclideanSpace ℝ ι) :
    gaussianProjStd S (c • q) = |c| * gaussianProjStd S q := by
  rw [gaussianProjStd_apply, gaussianProjVar_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, gaussianProjStd_apply]

end GaussianProjection

section ChanceConstraintReformulations

/-- For `ε ∈ Set.Ioc 0 (1 / 2)`, the standard Gaussian quantile at level `1 - ε` is nonnegative. -/
theorem quantile_gaussianReal_zero_one_one_sub_nonneg {ε : ℝ} (hε : ε ∈ Set.Ioc 0 (1 / 2)) :
    0 ≤ (gaussianReal 0 1).quantile (1 - ε) := by
  rcases eq_or_lt_of_le hε.2 with rfl | hlt
  · norm_num [quantile_gaussianReal_zero_one_half]
  · have hε01 : ε ∈ Set.Ioo 0 1 := ⟨hε.1, lt_trans hlt (by norm_num)⟩
    rw [quantile_gaussianReal_zero_one_one_sub hε01, neg_nonneg]
    exact (quantile_gaussianReal_zero_one_lt_zero ⟨hε.1, hlt⟩).le

/-- **Exact Upper Gaussian Linear Chance-Constraint Reformulation**: for a random vector `ω` with
multivariate Gaussian law `multivariateGaussian μ S` (`S` positive semidefinite) and risk level
`ε ∈ Set.Ioo 0 1`, `P.real {ω' | b + ⟪q, ω ω'⟫ ≤ c} ≥ 1 - ε` holds if and only if
`b + ⟪q, μ⟫ + gaussianProjStd S q * (gaussianReal 0 1).quantile (1 - ε) ≤ c`. -/
theorem prob_add_inner_le_iff_of_hasLaw {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι]
    {ω : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hω : HasLaw ω (multivariateGaussian μ S) P)
    (q : EuclideanSpace ℝ ι) (b c : ℝ) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    P.real {ω' | b + ⟪q, ω ω'⟫ ≤ c} ≥ 1 - ε ↔
      b + ⟪q, μ⟫ + gaussianProjStd S q * (gaussianReal 0 1).quantile (1 - ε) ≤ c := by
  have h1ε : 1 - ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hε.2, sub_lt_self 1 hε.1⟩
  have hcont : Continuous (fun x : EuclideanSpace ℝ ι ↦ ⟪q, x⟫) := by fun_prop
  have hevent : {ω' : Ω | b + ⟪q, ω ω'⟫ ≤ c} = {ω' : Ω | (fun x ↦ ⟪q, x⟫) (ω ω') ≤ c - b} := by
    ext ω'
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  let ν : Measure ℝ := (multivariateGaussian μ S).map (fun x : EuclideanSpace ℝ ι ↦ ⟪q, x⟫)
  have hprob : P.real {ω' | b + ⟪q, ω ω'⟫ ≤ c} = cdf ν (c - b) := by
    rw [hevent, hω.measureReal_eq (p := fun x : EuclideanSpace ℝ ι ↦ ⟪q, x⟫ ≤ c - b)
      (measurableSet_Iic.preimage hcont.measurable), cdf_eq_real,
      MeasureTheory.map_measureReal_apply hcont.measurable measurableSet_Iic]
    rfl
  have hq : ν.quantile (1 - ε) =
      ⟪q, μ⟫ + gaussianProjStd S q * (gaussianReal 0 1).quantile (1 - ε) := by
    rw [EuclideanSpace.quantile_map_inner_multivariateGaussian μ q hS h1ε,
      gaussianProjStd_apply, gaussianProjVar_apply]
  rw [ge_iff_le, hprob, ← Measure.quantile_le_iff ν h1ε.1 h1ε.2, hq]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Exact Lower Gaussian Linear Chance-Constraint Reformulation**: for a random vector `ω` with
multivariate Gaussian law `multivariateGaussian μ S` (`S` positive semidefinite) and risk level
`ε ∈ Set.Ioo 0 1`, `P.real {ω' | c ≤ b + ⟪q, ω ω'⟫} ≥ 1 - ε` holds if and only if
`c + gaussianProjStd S q * (gaussianReal 0 1).quantile (1 - ε) ≤ b + ⟪q, μ⟫`. -/
theorem prob_le_add_inner_iff_of_hasLaw {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι]
    {ω : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hω : HasLaw ω (multivariateGaussian μ S) P)
    (q : EuclideanSpace ℝ ι) (b c : ℝ) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    P.real {ω' | c ≤ b + ⟪q, ω ω'⟫} ≥ 1 - ε ↔
      c + gaussianProjStd S q * (gaussianReal 0 1).quantile (1 - ε) ≤ b + ⟪q, μ⟫ := by
  have hevent : {ω' : Ω | c ≤ b + ⟪q, ω ω'⟫} = {ω' : Ω | (-b) + ⟪-q, ω ω'⟫ ≤ -c} := by
    ext ω'
    simp only [Set.mem_ofPred_eq, inner_neg_left]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hevent, prob_add_inner_le_iff_of_hasLaw hS hω (-q) (-b) (-c) hε,
    gaussianProjStd_neg, inner_neg_left]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Symmetric Reserve Gaussian Chance-Constraint Reformulation**: for a centered multivariate
Gaussian vector `ω` with law `multivariateGaussian 0 S` (`S` positive semidefinite) and risk level
`ε ∈ Set.Ioc 0 (1 / 2)`, both one-sided reserve chance constraints
`P.real {ω' | -r ≤ ⟪q, ω ω'⟫} ≥ 1 - ε` and `P.real {ω' | ⟪q, ω ω'⟫ ≤ r} ≥ 1 - ε` hold
simultaneously if and only if `gaussianProjStd S q * (gaussianReal 0 1).quantile (1 - ε) ≤ r`. -/
theorem prob_symm_inner_le_iff_of_hasLaw {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι]
    {ω : Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hω : HasLaw ω (multivariateGaussian 0 S) P)
    (q : EuclideanSpace ℝ ι) (r : ℝ) {ε : ℝ} (hε : ε ∈ Set.Ioc 0 (1 / 2)) :
    (P.real {ω' | -r ≤ ⟪q, ω ω'⟫} ≥ 1 - ε ∧ P.real {ω' | ⟪q, ω ω'⟫ ≤ r} ≥ 1 - ε) ↔
      gaussianProjStd S q * (gaussianReal 0 1).quantile (1 - ε) ≤ r := by
  have hε01 : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε.1, lt_of_le_of_lt hε.2 (by norm_num)⟩
  have hlo : P.real {ω' | -r ≤ ⟪q, ω ω'⟫} ≥ 1 - ε ↔
      gaussianProjStd S q * (gaussianReal 0 1).quantile (1 - ε) ≤ r := by
    have h := prob_le_add_inner_iff_of_hasLaw hS hω q 0 (-r) hε01
    simp only [zero_add, inner_zero_right] at h
    rw [h]
    exact ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩
  have hhi : P.real {ω' | ⟪q, ω ω'⟫ ≤ r} ≥ 1 - ε ↔
      gaussianProjStd S q * (gaussianReal 0 1).quantile (1 - ε) ≤ r := by
    have h := prob_add_inner_le_iff_of_hasLaw hS hω q 0 r hε01
    simp only [zero_add, inner_zero_right] at h
    exact h
  rw [hlo, hhi, and_self]

end ChanceConstraintReformulations

end PaperLib.ProbabilityTheory

/-! ### Part 3: Private Non-Vacuity and Sharpness Witnesses on `Fin 2 → ℝ` -/

namespace PaperLib.Optimization

/-- **Non-Vacuity Witness on `Fin 2 → ℝ`**: on the convex unit square `Q = [0, 1]² ⊆ Fin 2 → ℝ`
with `f 0 z = z 0 + z 1` (`b 0 = 1`) and `f 1 z = z 0 - z 1` (`b 1 = 2`), the base feasible region
is nonempty, `screenedActiveSet Q f b = {0}` strictly screens out index `1`, retaining `{0}`
preserves the exact feasible region (`symmBoxFeasible Q f b {0} = symmBoxFeasible Q f b univ`),
while retaining `{1}` strictly enlarges it (`![1, 1]` violates constraint `0`). -/
private theorem screening_invariance_witness :
    ∃ (Q : Set (Fin 2 → ℝ)) (f : Fin 2 → (Fin 2 → ℝ) →ᵃ[ℝ] ℝ) (b : Fin 2 → ℝ),
      Convex ℝ Q ∧
      (symmBoxFeasible Q f b Finset.univ).Nonempty ∧
      screenedActiveSet Q f b = {0} ∧
      symmBoxFeasible Q f b {0} = symmBoxFeasible Q f b Finset.univ ∧
      symmBoxFeasible Q f b {1} ≠ symmBoxFeasible Q f b Finset.univ := by
  let Q : Set (Fin 2 → ℝ) := {z | 0 ≤ z 0 ∧ z 0 ≤ 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ 1}
  let f0 : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ :=
    { toFun := fun z ↦ z 0 + z 1
      linear :=
        { toFun := fun z ↦ z 0 + z 1
          map_add' := fun x y ↦ by simp; ring
          map_smul' := fun c x ↦ by simp; ring }
      map_vadd' := fun p v ↦ by simp; ring }
  let f1 : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ :=
    { toFun := fun z ↦ z 0 - z 1
      linear :=
        { toFun := fun z ↦ z 0 - z 1
          map_add' := fun x y ↦ by simp; ring
          map_smul' := fun c x ↦ by simp; ring }
      map_vadd' := fun p v ↦ by simp; ring }
  let f : Fin 2 → (Fin 2 → ℝ) →ᵃ[ℝ] ℝ := ![f0, f1]
  let b : Fin 2 → ℝ := ![1, 2]
  have hQ : Convex ℝ Q := by
    intro x hx y hy a b0 ha hb0 hab
    dsimp only [Q, Set.mem_ofPred_eq] at hx hy ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨by nlinarith [hx.1, hy.1], ?_, by nlinarith [hx.2.2.1, hy.2.2.1], ?_⟩
    · nlinarith [hx.2.1, hy.2.1, show a * 1 + b0 * 1 = 1 by linarith]
    · nlinarith [hx.2.2.2, hy.2.2.2, show a * 1 + b0 * 1 = 1 by linarith]
  have hne : (symmBoxFeasible Q f b Finset.univ).Nonempty := by
    refine ⟨![0, 0], mem_symmBoxFeasible_iff.mpr ⟨⟨by norm_num, by norm_num, by norm_num,
      by norm_num⟩, fun k _ ↦ ?_⟩⟩
    fin_cases k <;> simp [f, f0, f1, b]
  have hact : screenedActiveSet Q f b = {0} := by
    ext j
    rw [mem_screenedActiveSet_iff_exists, Finset.mem_singleton]
    fin_cases j
    · constructor
      · intro _
        rfl
      · intro _
        refine ⟨![1, 0], ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
          fun k hk ↦ ?_, Or.inr ?_⟩
        · fin_cases k
          · exact absurd rfl hk
          · simp [f, f1, b]; norm_num
        · simp [f, f0, b]
    · constructor
      · rintro ⟨z, hz, _, hviol⟩
        dsimp only [Q, Set.mem_ofPred_eq] at hz
        have hviol' : f 1 z ≤ -b 1 ∨ b 1 ≤ f 1 z := hviol
        simp only [f, f1, b, Matrix.cons_val_one, Matrix.cons_val_zero, AffineMap.coe_mk] at hviol'
        rcases hviol' with h1 | h2 <;> linarith [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]
      · intro h
        exact absurd h (by decide)
  have heq0 : symmBoxFeasible Q f b {0} = symmBoxFeasible Q f b Finset.univ :=
    symmBoxFeasible_eq_univ_of_subset hQ hne (by rw [hact])
  have hne1 : symmBoxFeasible Q f b {1} ≠ symmBoxFeasible Q f b Finset.univ := by
    intro heq1
    have hmem1 : (![1, 1] : Fin 2 → ℝ) ∈ symmBoxFeasible Q f b {1} := by
      refine mem_symmBoxFeasible_iff.mpr ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
        fun k hk ↦ ?_⟩
      obtain rfl := Finset.mem_singleton.mp hk
      simp [f, f1, b]
    have hmemUniv : (![1, 1] : Fin 2 → ℝ) ∈ symmBoxFeasible Q f b Finset.univ := heq1 ▸ hmem1
    have h0 := (mem_symmBoxFeasible_iff.mp hmemUniv).2 0 (Finset.mem_univ 0)
    simp [f, f0, b] at h0
    norm_num at h0
  exact ⟨Q, f, b, hQ, hne, hact, heq0, hne1⟩

/-- **Base-Feasibility Sharpness Witness on `Fin 2 → ℝ`**: when `Q = [-4, 4]² ⊆ Fin 2 → ℝ` is
convex and nonempty, if four affine constraints `f : Fin 4 → (Fin 2 → ℝ) →ᵃ[ℝ] ℝ` have mutually
inconsistent pairs (`-1 ≤ z 0 ≤ 1`, `-1 ≤ z 0 - 3 ≤ 1`, `-1 ≤ z 1 ≤ 1`, `-1 ≤ z 1 - 3 ≤ 1`), then
`symmBoxFeasible Q f b Finset.univ = ∅`, every index is vacuously screened out
(`screenedActiveSet Q f b = ∅`), and
`symmBoxFeasible Q f b (screenedActiveSet Q f b) ≠ symmBoxFeasible Q f b Finset.univ`. -/
private theorem not_symmBoxFeasible_eq_of_infeasible_base_witness :
    ∃ (Q : Set (Fin 2 → ℝ)) (f : Fin 4 → (Fin 2 → ℝ) →ᵃ[ℝ] ℝ) (b : Fin 4 → ℝ),
      Convex ℝ Q ∧
      Q.Nonempty ∧
      symmBoxFeasible Q f b Finset.univ = ∅ ∧
      screenedActiveSet Q f b = ∅ ∧
      symmBoxFeasible Q f b (screenedActiveSet Q f b) ≠ symmBoxFeasible Q f b Finset.univ := by
  let Q : Set (Fin 2 → ℝ) := {z | -4 ≤ z 0 ∧ z 0 ≤ 4 ∧ -4 ≤ z 1 ∧ z 1 ≤ 4}
  let mkCoordShift : Fin 2 → ℝ → (Fin 2 → ℝ) →ᵃ[ℝ] ℝ := fun i c ↦
    { toFun := fun z ↦ z i - c
      linear :=
        { toFun := fun z ↦ z i
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_vadd' := fun p v ↦ by simp; ring }
  let f : Fin 4 → (Fin 2 → ℝ) →ᵃ[ℝ] ℝ :=
    ![mkCoordShift 0 0, mkCoordShift 0 3, mkCoordShift 1 0, mkCoordShift 1 3]
  let b : Fin 4 → ℝ := ![1, 1, 1, 1]
  have hQ : Convex ℝ Q := by
    intro x hx y hy a b0 ha hb0 hab
    dsimp only [Q, Set.mem_ofPred_eq] at hx hy ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith [hx.1, hy.1, show a * (-4) + b0 * (-4) = -4 by linarith]
    · nlinarith [hx.2.1, hy.2.1, show a * 4 + b0 * 4 = 4 by linarith]
    · nlinarith [hx.2.2.1, hy.2.2.1, show a * (-4) + b0 * (-4) = -4 by linarith]
    · nlinarith [hx.2.2.2, hy.2.2.2, show a * 4 + b0 * 4 = 4 by linarith]
  have hQne : Q.Nonempty := ⟨![0, 0], by norm_num [Q]⟩
  have hEmpty : symmBoxFeasible Q f b Finset.univ = ∅ := by
    ext z
    simp only [mem_symmBoxFeasible_iff, Finset.mem_univ, forall_true_left, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro _ hbox
    have h0 := (hbox 0).2
    have h1 := (hbox 1).1
    simp [f, mkCoordShift, b] at h0 h1
    linarith
  have hact : screenedActiveSet Q f b = ∅ := by
    ext j
    rw [mem_screenedActiveSet_iff_exists]
    simp only [Finset.notMem_empty, iff_false, not_exists, not_and]
    intro z _ hother _
    fin_cases j
    · have h2 := (hother 2 (by decide)).2
      have h3 := (hother 3 (by decide)).1
      simp [f, mkCoordShift, b] at h2 h3
      linarith
    · have h2 := (hother 2 (by decide)).2
      have h3 := (hother 3 (by decide)).1
      simp [f, mkCoordShift, b] at h2 h3
      linarith
    · have h0 := (hother 0 (by decide)).2
      have h1 := (hother 1 (by decide)).1
      simp [f, mkCoordShift, b] at h0 h1
      linarith
    · have h0 := (hother 0 (by decide)).2
      have h1 := (hother 1 (by decide)).1
      simp [f, mkCoordShift, b] at h0 h1
      linarith
  have hne :
      symmBoxFeasible Q f b (screenedActiveSet Q f b) ≠ symmBoxFeasible Q f b Finset.univ := by
    rw [hact, symmBoxFeasible_empty, hEmpty]
    exact hQne.ne_empty
  exact ⟨Q, f, b, hQ, hQne, hEmpty, hact, hne⟩

end PaperLib.Optimization

namespace PaperLib.ProbabilityTheory

/-- **Non-Vacuity and Sharpness Witness for Gaussian Chance Constraints**: on
`EuclideanSpace ℝ (Fin 2)` with positive-definite non-diagonal covariance
`S = ![![5, 6], ![6, 8]]`, nonzero mean `μ = !₂[2, -1]`, direction `q = !₂[1, -1]`, and risk level
`ε = 1 - cdf (gaussianReal 0 1) 1 ∈ (0, 1/2]`, we have `gaussianProjVar S q = 1`,
`gaussianProjStd S q = 1`, exact upper chance-constraint feasibility at threshold `c = 4` and
infeasibility at `c = 3`, and (when centered at `μ = 0`) exact two-sided reserve chance-constraint
feasibility at margin `r = 1` and infeasibility at `r = 1 / 2`. -/
private theorem gaussian_linear_chance_witness :
    ∃ (S : Matrix (Fin 2) (Fin 2) ℝ) (μ q : EuclideanSpace ℝ (Fin 2)) (ε : ℝ),
      S.PosSemidef ∧
      ε ∈ Set.Ioc (0 : ℝ) (1 / 2) ∧
      gaussianProjVar S q = 1 ∧
      gaussianProjStd S q = 1 ∧
      (multivariateGaussian μ S).real {ω' | ⟪q, ω'⟫ ≤ 4} ≥ 1 - ε ∧
      ¬ ((multivariateGaussian μ S).real {ω' | ⟪q, ω'⟫ ≤ 3} ≥ 1 - ε) ∧
      ((multivariateGaussian 0 S).real {ω' | -1 ≤ ⟪q, ω'⟫} ≥ 1 - ε ∧
        (multivariateGaussian 0 S).real {ω' | ⟪q, ω'⟫ ≤ 1} ≥ 1 - ε) ∧
      ¬ ((multivariateGaussian 0 S).real {ω' | -(1 / 2 : ℝ) ≤ ⟪q, ω'⟫} ≥ 1 - ε ∧
        (multivariateGaussian 0 S).real {ω' | ⟪q, ω'⟫ ≤ 1 / 2} ≥ 1 - ε) := by
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![2, 2]]
  let S : Matrix (Fin 2) (Fin 2) ℝ := Lᵀ * L
  let μ : EuclideanSpace ℝ (Fin 2) := !₂[2, -1]
  let q : EuclideanSpace ℝ (Fin 2) := !₂[1, -1]
  let ε : ℝ := 1 - cdf (gaussianReal 0 1) 1
  have hS : S.PosSemidef := by
    simpa [S, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self L
  have hcdf_pos : 0 < cdf (gaussianReal 0 1) 1 :=
    TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero 1
  have hcdf_lt : cdf (gaussianReal 0 1) 1 < 1 :=
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero 1
  have hcdf_half : (1 / 2 : ℝ) < cdf (gaussianReal 0 1) 1 := by
    have hmono := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
      (by norm_num : (0 : ℝ) < 1)
    rwa [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hmono
  have hεIoc : ε ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
    ⟨sub_pos.mpr hcdf_lt, by linarith⟩
  have hεIoo : ε ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hεIoc.1, lt_of_le_of_lt hεIoc.2 (by norm_num)⟩
  have hqval : (gaussianReal 0 1).quantile (1 - ε) = 1 := by
    have h1ε : 1 - ε = cdf (gaussianReal 0 1) 1 := by ring
    rw [h1ε]
    exact Measure.quantile_cdf (gaussianReal 0 1)
      ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _)
      ⟨hcdf_pos, hcdf_lt⟩
  have hvar : gaussianProjVar S q = 1 := by
    rw [gaussianProjVar_eq_sum]
    simp [S, L, q, Fin.sum_univ_two, Matrix.mul_apply]
    norm_num
  have hstd : gaussianProjStd S q = 1 := by
    rw [gaussianProjStd_apply, hvar, Real.sqrt_one]
  have hinner : ⟪q, μ⟫ = 3 := by
    simp [PiLp.inner_apply, q, μ, Fin.sum_univ_two]
    norm_num
  have h4 : (multivariateGaussian μ S).real {ω' | ⟪q, ω'⟫ ≤ 4} ≥ 1 - ε := by
    have h := (prob_add_inner_le_iff_of_hasLaw hS (HasLaw.id (μ := multivariateGaussian μ S))
      q 0 4 hεIoo).mpr (by rw [zero_add, hinner, hstd, hqval]; norm_num)
    simpa only [zero_add, id_eq] using h
  have h3 : ¬ ((multivariateGaussian μ S).real {ω' | ⟪q, ω'⟫ ≤ 3} ≥ 1 - ε) := by
    intro h3'
    have h := (prob_add_inner_le_iff_of_hasLaw hS (HasLaw.id (μ := multivariateGaussian μ S))
      q 0 3 hεIoo).mp (by simpa only [zero_add, id_eq] using h3')
    rw [hinner, hstd, hqval] at h
    norm_num at h
  have hsymm1 : (multivariateGaussian 0 S).real {ω' | -1 ≤ ⟪q, ω'⟫} ≥ 1 - ε ∧
      (multivariateGaussian 0 S).real {ω' | ⟪q, ω'⟫ ≤ 1} ≥ 1 - ε := by
    have h := (prob_symm_inner_le_iff_of_hasLaw hS (HasLaw.id (μ := multivariateGaussian 0 S))
      q 1 hεIoc).mpr (by rw [hstd, hqval]; norm_num)
    simpa only [id_eq] using h
  have hsymmHalf : ¬ ((multivariateGaussian 0 S).real {ω' | -(1 / 2 : ℝ) ≤ ⟪q, ω'⟫} ≥ 1 - ε ∧
      (multivariateGaussian 0 S).real {ω' | ⟪q, ω'⟫ ≤ 1 / 2} ≥ 1 - ε) := by
    intro hHalf'
    have h := (prob_symm_inner_le_iff_of_hasLaw hS (HasLaw.id (μ := multivariateGaussian 0 S))
      q (1 / 2) hεIoc).mp (by simpa only [id_eq] using hHalf')
    rw [hstd, hqval] at h
    norm_num at h
  exact ⟨S, μ, q, ε, hS, hεIoc, hvar, hstd, h4, h3, hsymm1, hsymmHalf⟩

end PaperLib.ProbabilityTheory
