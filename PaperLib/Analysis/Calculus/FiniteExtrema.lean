/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# Local Selection and Differentiation of Finite Pointwise Extrema

This module establishes local equality, Fréchet differentiability, and Hilbert-space gradient
formulas for finite pointwise infima (`Finset.inf'`) and suprema (`Finset.sup'`) of real-valued
functions at points away from ties.

When a single active index `i₀ ∈ s` attains the strict minimum (respectively, strict maximum)
at `x₀` among all indices `j ∈ s`, and every branch `f j` (`j ∈ s`) is continuous at `x₀`, the
pointwise extremum agrees with `f i₀` on a neighborhood of `x₀`. Consequently, the pointwise
extremum inherits Fréchet differentiability and Hilbert-space gradients from `f i₀` at `x₀`
without requiring differentiability of the inactive branches `f j` (`j ≠ i₀`).

## Main results

- `PaperLib.Analysis.eventuallyEq_finset_inf'_of_strict_lt`,
  `PaperLib.Analysis.eventuallyEq_finset_sup'_of_strict_gt`: local agreement of `Finset.inf'` and
  `Finset.sup'` with the unique active branch near a strict extremum.
- `PaperLib.Analysis.hasFDerivAt_finset_inf'_of_strict_lt`,
  `PaperLib.Analysis.hasFDerivAt_finset_sup'_of_strict_gt`: Fréchet differentiability of
  `Finset.inf'` and `Finset.sup'` away from ties.
- `PaperLib.Analysis.hasGradientAt_finset_inf'_of_strict_lt`,
  `PaperLib.Analysis.hasGradientAt_finset_sup'_of_strict_gt`: Hilbert-space gradient formulas for
  `Finset.inf'` and `Finset.sup'` away from ties.
- `PaperLib.Analysis.eventuallyEq_univ_inf'_of_strict_lt`,
  `PaperLib.Analysis.eventuallyEq_univ_sup'_of_strict_gt`,
  `PaperLib.Analysis.hasFDerivAt_univ_inf'_of_strict_lt`,
  `PaperLib.Analysis.hasGradientAt_univ_inf'_of_strict_lt`,
  `PaperLib.Analysis.hasFDerivAt_univ_sup'_of_strict_gt`,
  `PaperLib.Analysis.hasGradientAt_univ_sup'_of_strict_gt`: corollaries over `Finset.univ` for
  finite index types `[Fintype ι]`.

All results are proved unconditionally under standard Lean axioms.

## References

- J. M. Danskin, *The Theory of Max-Min, with Applications*, SIAM Journal on Applied Mathematics
  14 (1966), 641–664, DOI `10.1137/0114053`.
- C. P. Niculescu and L.-E. Persson, *Convex Functions and Their Applications*, 2nd ed., Springer,
  Cham, 2018, DOI `10.1007/978-3-319-78337-6`.
- S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  DOI `10.1017/cbo9780511804441`.
-/

public section

open Filter
open scoped Topology

namespace PaperLib.Analysis

section FinsetExtrema

variable {E ι : Type*}

/-- If `i₀ ∈ s` strictly minimizes `j ↦ f j x₀` over `s` and every branch `f j` (`j ∈ s`) is
continuous at `x₀`, then `x ↦ s.inf' hs (fun j ↦ f j x)` agrees with `f i₀` on a neighborhood of
`x₀`. -/
theorem eventuallyEq_finset_inf'_of_strict_lt [TopologicalSpace E]
    {s : Finset ι} {i₀ : ι} {f : ι → E → ℝ} {x₀ : E} (hi₀ : i₀ ∈ s)
    (hf : ∀ j ∈ s, ContinuousAt (f j) x₀)
    (hstrict : ∀ j ∈ s, j ≠ i₀ → f i₀ x₀ < f j x₀)
    (hs : s.Nonempty := ⟨i₀, hi₀⟩) :
    (fun x ↦ s.inf' hs fun j ↦ f j x) =ᶠ[𝓝 x₀] f i₀ := by
  have hev : ∀ j ∈ s, ∀ᶠ x in 𝓝 x₀, f i₀ x ≤ f j x := by
    intro j hj
    by_cases hji : j = i₀
    · subst hji
      exact Eventually.of_forall fun _ ↦ le_rfl
    · exact ((hf i₀ hi₀).eventually_lt (hf j hj) (hstrict j hj hji)).mono fun _ h ↦ h.le
  refine ((Filter.eventually_all_finset s).mpr hev).mono fun x hx ↦ ?_
  exact le_antisymm (Finset.inf'_le _ hi₀) ((Finset.le_inf'_iff hs _).mpr hx)

/-- If `i₀ ∈ s` strictly maximizes `j ↦ f j x₀` over `s` and every branch `f j` (`j ∈ s`) is
continuous at `x₀`, then `x ↦ s.sup' hs (fun j ↦ f j x)` agrees with `f i₀` on a neighborhood of
`x₀`. -/
theorem eventuallyEq_finset_sup'_of_strict_gt [TopologicalSpace E]
    {s : Finset ι} {i₀ : ι} {f : ι → E → ℝ} {x₀ : E} (hi₀ : i₀ ∈ s)
    (hf : ∀ j ∈ s, ContinuousAt (f j) x₀)
    (hstrict : ∀ j ∈ s, j ≠ i₀ → f j x₀ < f i₀ x₀)
    (hs : s.Nonempty := ⟨i₀, hi₀⟩) :
    (fun x ↦ s.sup' hs fun j ↦ f j x) =ᶠ[𝓝 x₀] f i₀ := by
  have hev : ∀ j ∈ s, ∀ᶠ x in 𝓝 x₀, f j x ≤ f i₀ x := by
    intro j hj
    by_cases hji : j = i₀
    · subst hji
      exact Eventually.of_forall fun _ ↦ le_rfl
    · exact ((hf j hj).eventually_lt (hf i₀ hi₀) (hstrict j hj hji)).mono fun _ h ↦ h.le
  refine ((Filter.eventually_all_finset s).mpr hev).mono fun x hx ↦ ?_
  exact le_antisymm ((Finset.sup'_le_iff hs _).mpr hx) (Finset.le_sup' (fun j ↦ f j x) hi₀)

/-- If `i₀ ∈ s` strictly minimizes `j ↦ f j x₀` over `s`, `f i₀` has Fréchet derivative `f'` at
`x₀`, and all other branches `f j` (`j ∈ s`, `j ≠ i₀`) are continuous at `x₀`, then
`x ↦ s.inf' hs (fun j ↦ f j x)` has Fréchet derivative `f'` at `x₀`. -/
theorem hasFDerivAt_finset_inf'_of_strict_lt [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset ι} {i₀ : ι} {f : ι → E → ℝ} {f' : E →L[ℝ] ℝ} {x₀ : E} (hi₀ : i₀ ∈ s)
    (hf_cont : ∀ j ∈ s, j ≠ i₀ → ContinuousAt (f j) x₀)
    (hf_deriv : HasFDerivAt (f i₀) f' x₀)
    (hstrict : ∀ j ∈ s, j ≠ i₀ → f i₀ x₀ < f j x₀)
    (hs : s.Nonempty := ⟨i₀, hi₀⟩) :
    HasFDerivAt (fun x ↦ s.inf' hs fun j ↦ f j x) f' x₀ := by
  have hcont : ∀ j ∈ s, ContinuousAt (f j) x₀ := by
    intro j hj
    by_cases hji : j = i₀
    · subst hji
      exact hf_deriv.continuousAt
    · exact hf_cont j hj hji
  exact hf_deriv.congr_of_eventuallyEq
    (eventuallyEq_finset_inf'_of_strict_lt hi₀ hcont hstrict hs)

/-- If `i₀ ∈ s` strictly minimizes `j ↦ f j x₀` over `s`, `f i₀` has Hilbert-space gradient `g`
at `x₀`, and all other branches `f j` (`j ∈ s`, `j ≠ i₀`) are continuous at `x₀`, then
`x ↦ s.inf' hs (fun j ↦ f j x)` has gradient `g` at `x₀`. -/
theorem hasGradientAt_finset_inf'_of_strict_lt [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {s : Finset ι} {i₀ : ι} {f : ι → E → ℝ} {g : E} {x₀ : E} (hi₀ : i₀ ∈ s)
    (hf_cont : ∀ j ∈ s, j ≠ i₀ → ContinuousAt (f j) x₀)
    (hf_grad : HasGradientAt (f i₀) g x₀)
    (hstrict : ∀ j ∈ s, j ≠ i₀ → f i₀ x₀ < f j x₀)
    (hs : s.Nonempty := ⟨i₀, hi₀⟩) :
    HasGradientAt (fun x ↦ s.inf' hs fun j ↦ f j x) g x₀ :=
  hasFDerivAt_finset_inf'_of_strict_lt hi₀ hf_cont hf_grad.hasFDerivAt hstrict hs

/-- If `i₀ ∈ s` strictly maximizes `j ↦ f j x₀` over `s`, `f i₀` has Fréchet derivative `f'` at
`x₀`, and all other branches `f j` (`j ∈ s`, `j ≠ i₀`) are continuous at `x₀`, then
`x ↦ s.sup' hs (fun j ↦ f j x)` has Fréchet derivative `f'` at `x₀`. -/
theorem hasFDerivAt_finset_sup'_of_strict_gt [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset ι} {i₀ : ι} {f : ι → E → ℝ} {f' : E →L[ℝ] ℝ} {x₀ : E} (hi₀ : i₀ ∈ s)
    (hf_cont : ∀ j ∈ s, j ≠ i₀ → ContinuousAt (f j) x₀)
    (hf_deriv : HasFDerivAt (f i₀) f' x₀)
    (hstrict : ∀ j ∈ s, j ≠ i₀ → f j x₀ < f i₀ x₀)
    (hs : s.Nonempty := ⟨i₀, hi₀⟩) :
    HasFDerivAt (fun x ↦ s.sup' hs fun j ↦ f j x) f' x₀ := by
  have hcont : ∀ j ∈ s, ContinuousAt (f j) x₀ := by
    intro j hj
    by_cases hji : j = i₀
    · subst hji
      exact hf_deriv.continuousAt
    · exact hf_cont j hj hji
  exact hf_deriv.congr_of_eventuallyEq
    (eventuallyEq_finset_sup'_of_strict_gt hi₀ hcont hstrict hs)

/-- If `i₀ ∈ s` strictly maximizes `j ↦ f j x₀` over `s`, `f i₀` has Hilbert-space gradient `g`
at `x₀`, and all other branches `f j` (`j ∈ s`, `j ≠ i₀`) are continuous at `x₀`, then
`x ↦ s.sup' hs (fun j ↦ f j x)` has gradient `g` at `x₀`. -/
theorem hasGradientAt_finset_sup'_of_strict_gt [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {s : Finset ι} {i₀ : ι} {f : ι → E → ℝ} {g : E} {x₀ : E} (hi₀ : i₀ ∈ s)
    (hf_cont : ∀ j ∈ s, j ≠ i₀ → ContinuousAt (f j) x₀)
    (hf_grad : HasGradientAt (f i₀) g x₀)
    (hstrict : ∀ j ∈ s, j ≠ i₀ → f j x₀ < f i₀ x₀)
    (hs : s.Nonempty := ⟨i₀, hi₀⟩) :
    HasGradientAt (fun x ↦ s.sup' hs fun j ↦ f j x) g x₀ :=
  hasFDerivAt_finset_sup'_of_strict_gt hi₀ hf_cont hf_grad.hasFDerivAt hstrict hs

end FinsetExtrema

section UnivExtrema

variable {E ι : Type*} [Fintype ι]

/-- Finite-index-type corollary of `eventuallyEq_finset_inf'_of_strict_lt` over `Finset.univ`. -/
theorem eventuallyEq_univ_inf'_of_strict_lt [TopologicalSpace E]
    {i₀ : ι} {f : ι → E → ℝ} {x₀ : E}
    (hf : ∀ j : ι, ContinuousAt (f j) x₀)
    (hstrict : ∀ j : ι, j ≠ i₀ → f i₀ x₀ < f j x₀)
    (huniv : (Finset.univ : Finset ι).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩) :
    (fun x ↦ Finset.univ.inf' huniv fun j ↦ f j x) =ᶠ[𝓝 x₀] f i₀ :=
  eventuallyEq_finset_inf'_of_strict_lt (Finset.mem_univ i₀) (fun j _ ↦ hf j)
    (fun j _ hji ↦ hstrict j hji) huniv

/-- Finite-index-type corollary of `eventuallyEq_finset_sup'_of_strict_gt` over `Finset.univ`. -/
theorem eventuallyEq_univ_sup'_of_strict_gt [TopologicalSpace E]
    {i₀ : ι} {f : ι → E → ℝ} {x₀ : E}
    (hf : ∀ j : ι, ContinuousAt (f j) x₀)
    (hstrict : ∀ j : ι, j ≠ i₀ → f j x₀ < f i₀ x₀)
    (huniv : (Finset.univ : Finset ι).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩) :
    (fun x ↦ Finset.univ.sup' huniv fun j ↦ f j x) =ᶠ[𝓝 x₀] f i₀ :=
  eventuallyEq_finset_sup'_of_strict_gt (Finset.mem_univ i₀) (fun j _ ↦ hf j)
    (fun j _ hji ↦ hstrict j hji) huniv

/-- Finite-index-type corollary of `hasFDerivAt_finset_inf'_of_strict_lt` over `Finset.univ`. -/
theorem hasFDerivAt_univ_inf'_of_strict_lt [NormedAddCommGroup E] [NormedSpace ℝ E]
    {i₀ : ι} {f : ι → E → ℝ} {f' : E →L[ℝ] ℝ} {x₀ : E}
    (hf_cont : ∀ j : ι, j ≠ i₀ → ContinuousAt (f j) x₀)
    (hf_deriv : HasFDerivAt (f i₀) f' x₀)
    (hstrict : ∀ j : ι, j ≠ i₀ → f i₀ x₀ < f j x₀)
    (huniv : (Finset.univ : Finset ι).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩) :
    HasFDerivAt (fun x ↦ Finset.univ.inf' huniv fun j ↦ f j x) f' x₀ :=
  hasFDerivAt_finset_inf'_of_strict_lt (Finset.mem_univ i₀) (fun j _ hji ↦ hf_cont j hji)
    hf_deriv (fun j _ hji ↦ hstrict j hji) huniv

/-- Finite-index-type corollary of `hasGradientAt_finset_inf'_of_strict_lt` over `Finset.univ`. -/
theorem hasGradientAt_univ_inf'_of_strict_lt [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {i₀ : ι} {f : ι → E → ℝ} {g : E} {x₀ : E}
    (hf_cont : ∀ j : ι, j ≠ i₀ → ContinuousAt (f j) x₀)
    (hf_grad : HasGradientAt (f i₀) g x₀)
    (hstrict : ∀ j : ι, j ≠ i₀ → f i₀ x₀ < f j x₀)
    (huniv : (Finset.univ : Finset ι).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩) :
    HasGradientAt (fun x ↦ Finset.univ.inf' huniv fun j ↦ f j x) g x₀ :=
  hasGradientAt_finset_inf'_of_strict_lt (Finset.mem_univ i₀) (fun j _ hji ↦ hf_cont j hji)
    hf_grad (fun j _ hji ↦ hstrict j hji) huniv

/-- Finite-index-type corollary of `hasFDerivAt_finset_sup'_of_strict_gt` over `Finset.univ`. -/
theorem hasFDerivAt_univ_sup'_of_strict_gt [NormedAddCommGroup E] [NormedSpace ℝ E]
    {i₀ : ι} {f : ι → E → ℝ} {f' : E →L[ℝ] ℝ} {x₀ : E}
    (hf_cont : ∀ j : ι, j ≠ i₀ → ContinuousAt (f j) x₀)
    (hf_deriv : HasFDerivAt (f i₀) f' x₀)
    (hstrict : ∀ j : ι, j ≠ i₀ → f j x₀ < f i₀ x₀)
    (huniv : (Finset.univ : Finset ι).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩) :
    HasFDerivAt (fun x ↦ Finset.univ.sup' huniv fun j ↦ f j x) f' x₀ :=
  hasFDerivAt_finset_sup'_of_strict_gt (Finset.mem_univ i₀) (fun j _ hji ↦ hf_cont j hji)
    hf_deriv (fun j _ hji ↦ hstrict j hji) huniv

/-- Finite-index-type corollary of `hasGradientAt_finset_sup'_of_strict_gt` over `Finset.univ`. -/
theorem hasGradientAt_univ_sup'_of_strict_gt [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {i₀ : ι} {f : ι → E → ℝ} {g : E} {x₀ : E}
    (hf_cont : ∀ j : ι, j ≠ i₀ → ContinuousAt (f j) x₀)
    (hf_grad : HasGradientAt (f i₀) g x₀)
    (hstrict : ∀ j : ι, j ≠ i₀ → f j x₀ < f i₀ x₀)
    (huniv : (Finset.univ : Finset ι).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩) :
    HasGradientAt (fun x ↦ Finset.univ.sup' huniv fun j ↦ f j x) g x₀ :=
  hasGradientAt_finset_sup'_of_strict_gt (Finset.mem_univ i₀) (fun j _ hji ↦ hf_cont j hji)
    hf_grad (fun j _ hji ↦ hstrict j hji) huniv

end UnivExtrema

section NonVacuity

example :
    HasGradientAt
      (fun x : ℝ ↦
        (Finset.univ : Finset (Fin 2)).inf' ⟨0, Finset.mem_univ 0⟩ fun j ↦
          if j = 0 then x else x ^ 2 + 1)
      (1 : ℝ) 0 := by
  refine hasGradientAt_univ_inf'_of_strict_lt (i₀ := (0 : Fin 2)) ?_ ?_ ?_
  · intro j hj
    fin_cases j
    · exact absurd rfl hj
    · dsimp
      fun_prop
  · dsimp
    rw [hasGradientAt_iff_hasFDerivAt]
    have hdual : (InnerProductSpace.toDual ℝ ℝ) (1 : ℝ) = ContinuousLinearMap.id ℝ ℝ := by
      ext
      simp
    rw [hdual]
    exact hasFDerivAt_id (0 : ℝ)
  · intro j hj
    fin_cases j
    · exact absurd rfl hj
    · norm_num

end NonVacuity

end PaperLib.Analysis
