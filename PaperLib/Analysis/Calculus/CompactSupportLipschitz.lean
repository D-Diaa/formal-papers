/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Boundedness and Global Lipschitz Regularity of Compactly Supported $C^1$ Maps

This module proves that any $C^1$ map `g : E → F` with compact support between real normed
vector spaces has a uniformly bounded Fréchet derivative, is globally Lipschitz continuous, and is
uniformly bounded in norm. Both empty and nonempty topological supports `tsupport g` are handled
cleanly via extreme values on compact sets (`IsCompact.exists_isMaxOn`) and the mean value
inequality on convex sets (`Convex.lipschitzOnWith_of_nnNorm_fderiv_le`).

## Main declarations

* `PaperLib.Analysis.Calculus.exists_nnNorm_fderiv_le_of_contDiff1_compactSupport`: uniform
  operator-norm bound on `fderiv ℝ g` for a compactly supported $C^1$ map `g : E → F`.
* `PaperLib.Analysis.Calculus.exists_lipschitzWith_of_contDiff1_compactSupport`: global
  `LipschitzWith` regularity of a compactly supported $C^1$ map `g : E → F`.
* `PaperLib.Analysis.Calculus.exists_bounded_lip_of_contDiff1_compactSupport`: simultaneous
  nonnegative uniform norm bound and global `LipschitzWith` constant for a compactly supported
  $C^1$ map `g : E → F`.

## References

* J. Dieudonné, *Foundations of Modern Analysis*, Academic Press / Elsevier, 1969,
  DOI `10.1016/s0079-8169(08)x6009-x`.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, 2nd ed., Springer,
  2003, DOI `10.1007/978-3-642-61497-2`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Set
open scoped NNReal

namespace PaperLib.Analysis.Calculus

section CompactSupportLipschitz

private lemma exists_nonneg_norm_le_of_continuous_compactSupport {E F : Type*}
    [TopologicalSpace E] [NormedAddCommGroup F] {g : E → F}
    (hg : Continuous g) (hsupp : HasCompactSupport g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : E, ‖g x‖ ≤ M := by
  rcases Set.eq_empty_or_nonempty (tsupport g) with h_empty | h_ne
  · refine ⟨0, le_rfl, fun x ↦ ?_⟩
    have hx : x ∉ tsupport g := by rw [h_empty]; exact notMem_empty x
    have hgx : g x = 0 := by
      by_contra hne
      exact hx (subset_tsupport g hne)
    simp [hgx]
  · obtain ⟨x₀, -, hx₀⟩ :=
      hsupp.isCompact.exists_isMaxOn h_ne hg.norm.continuousOn
    refine ⟨‖g x₀‖, norm_nonneg _, fun x ↦ ?_⟩
    by_cases hx : x ∈ tsupport g
    · exact hx₀ hx
    · have hgx : g x = 0 := by
        by_contra hne
        exact hx (subset_tsupport g hne)
      simp [hgx]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma fderiv_eq_zero_of_notMem_tsupport {g : E → F} {x : E}
    (hx : x ∉ tsupport g) :
    fderiv ℝ g x = 0 := by
  have h_open : IsOpen (tsupport g)ᶜ := (isClosed_tsupport g).isOpen_compl
  have h_ev : g =ᶠ[nhds x] fun _ ↦ (0 : F) := by
    refine Filter.eventually_of_mem (h_open.mem_nhds hx) ?_
    intro y hy
    by_contra hgy
    exact hy (subset_tsupport g hgy)
  rw [h_ev.fderiv_eq, fderiv_const_apply]

/-- Any $C^1$ map `g : E → F` with compact support between real normed spaces has uniformly
bounded Fréchet derivative operator norm. -/
theorem exists_nnNorm_fderiv_le_of_contDiff1_compactSupport {g : E → F}
    (hg : ContDiff ℝ 1 g) (hsupp : HasCompactSupport g) :
    ∃ L : ℝ≥0, ∀ x : E, ‖fderiv ℝ g x‖₊ ≤ L := by
  rcases Set.eq_empty_or_nonempty (tsupport g) with h_empty | h_ne
  · refine ⟨0, fun x ↦ ?_⟩
    have hx : x ∉ tsupport g := by rw [h_empty]; exact notMem_empty x
    simp [fderiv_eq_zero_of_notMem_tsupport hx]
  · have h_cont : Continuous (fun x : E ↦ ‖fderiv ℝ g x‖₊) :=
      (hg.continuous_fderiv one_ne_zero).nnNorm
    obtain ⟨x₁, -, hx₁⟩ := hsupp.isCompact.exists_isMaxOn h_ne h_cont.continuousOn
    refine ⟨‖fderiv ℝ g x₁‖₊, fun x ↦ ?_⟩
    by_cases hx : x ∈ tsupport g
    · exact hx₁ hx
    · simp [fderiv_eq_zero_of_notMem_tsupport hx]

/-- Any $C^1$ map `g : E → F` with compact support between real normed spaces is globally
Lipschitz continuous. -/
theorem exists_lipschitzWith_of_contDiff1_compactSupport {g : E → F}
    (hg : ContDiff ℝ 1 g) (hsupp : HasCompactSupport g) :
    ∃ L : ℝ≥0, LipschitzWith L g := by
  obtain ⟨L, hL⟩ := exists_nnNorm_fderiv_le_of_contDiff1_compactSupport hg hsupp
  refine ⟨L, ?_⟩
  rw [← lipschitzOnWith_univ]
  exact convex_univ.lipschitzOnWith_of_nnNorm_fderiv_le
    (fun x _ ↦ hg.differentiable one_ne_zero x) (fun x _ ↦ hL x)

/-- Any $C^1$ map `g : E → F` with compact support between real normed spaces is uniformly bounded
in norm by a nonnegative constant and globally Lipschitz continuous. -/
theorem exists_bounded_lip_of_contDiff1_compactSupport {g : E → F}
    (hg : ContDiff ℝ 1 g) (hsupp : HasCompactSupport g) :
    ∃ (M : ℝ) (L : ℝ≥0), 0 ≤ M ∧ (∀ x : E, ‖g x‖ ≤ M) ∧ LipschitzWith L g := by
  obtain ⟨M, hM₀, hM⟩ :=
    exists_nonneg_norm_le_of_continuous_compactSupport hg.continuous hsupp
  obtain ⟨L, hL⟩ := exists_lipschitzWith_of_contDiff1_compactSupport hg hsupp
  exact ⟨M, L, hM₀, hM, hL⟩

end CompactSupportLipschitz

example :
    ∃ φ : ℝ → ℝ,
      φ 0 = 1 ∧ ∃ (M : ℝ) (L : ℝ≥0), 0 ≤ M ∧ (∀ x : ℝ, ‖φ x‖ ≤ M) ∧ LipschitzWith L φ := by
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := 1
      rOut := 2
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  have h0 : (b : ℝ → ℝ) 0 = 1 :=
    b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  have h1 : ContDiff ℝ 1 (b : ℝ → ℝ) := b.contDiff
  have h2 : HasCompactSupport (b : ℝ → ℝ) := b.hasCompactSupport
  exact ⟨b, h0, exists_bounded_lip_of_contDiff1_compactSupport h1 h2⟩

end PaperLib.Analysis.Calculus
