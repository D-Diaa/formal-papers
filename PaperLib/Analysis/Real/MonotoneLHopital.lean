/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.Analysis.Calculus.MonotoneRatio.LHopital
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Open-Interval Right-Limit Monotone L'Hôpital's Rule

This module extends the compact-interval monotone L'Hôpital theorems in
`PaperLib.Analysis.Calculus.MonotoneRatio.LHopital` to open intervals `(α, β)` where the numerator
and denominator are only known to be differentiable on `(α, β)` and to converge from the left at
`β`:
if `Tendsto f (𝓝[<] β) (𝓝 Lf)` and `Tendsto g (𝓝[<] β) (𝓝 Lg)` with `deriv g x ≠ 0` on
`(α, β)`, then strict monotonicity (respectively strict antitonicity) of
`x ↦ deriv f x / deriv g x` on `(α, β)` implies the same property on `(α, β)` for
`x ↦ (f x - Lf) / (g x - Lg)`.

## Main declarations

* `Real.strictMonoOn_div_sub_tendsto_right`, `Real.strictAntiOn_div_sub_tendsto_right`:
  open-interval right-limit versions for `x ↦ (f x - Lf) / (g x - Lg)` on `Set.Ioo α β` when
  `Tendsto f (𝓝[<] β) (𝓝 Lf)` and `Tendsto g (𝓝[<] β) (𝓝 Lg)`.
-/

public section

open Filter Set
open scoped Topology

namespace Real

private lemma continuousOn_update_Icc_of_tendsto_nhdsLT {f : ℝ → ℝ} {a b L : ℝ}
    (hf : ContinuousOn f (Set.Ico a b)) (hfL : Tendsto f (𝓝[<] b) (𝓝 L)) :
    ContinuousOn (Function.update f b L) (Set.Icc a b) := by
  classical
  intro x hx
  rcases eq_or_lt_of_le hx.2 with rfl | hxb
  · rw [← continuousWithinAt_sdiff_self, ContinuousWithinAt, Function.update_self]
    have hsub : Set.Icc a x \ {x} ⊆ Set.Iio x := fun y hy ↦ lt_of_le_of_ne hy.1.2 hy.2
    refine (hfL.congr' (eventually_nhdsWithin_of_forall fun y (hy : y < x) ↦
      (Function.update_of_ne hy.ne L f).symm)).mono_left (nhdsWithin_mono x hsub)
  · have hnhds : 𝓝[Set.Icc a b] x = 𝓝[Set.Ico a b] x := by
      refine nhdsWithin_eq_nhdsWithin' (Iio_mem_nhds hxb) ?_
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iio, Set.mem_Ico]
      grind
    have hcont_co : ContinuousWithinAt (Function.update f b L) (Set.Ico a b) x :=
      (hf x ⟨hx.1, hxb⟩).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun y hy ↦ Function.update_of_ne hy.2.ne L f)
        (Function.update_of_ne hxb.ne L f)
    rwa [ContinuousWithinAt, hnhds]

/-! ### Open-Interval Right-Limit Monotone L'Hôpital's Rule -/

section TendstoRight

/-- **Monotone L'Hôpital's rule (right-limit version, strictly monotone case)**: if `f, g : ℝ → ℝ`
are differentiable on `Set.Ioo α β` with `deriv g x ≠ 0` on `Set.Ioo α β`, satisfy
`Tendsto f (𝓝[<] β) (𝓝 Lf)` and `Tendsto g (𝓝[<] β) (𝓝 Lg)`, and `x ↦ deriv f x / deriv g x` is
strictly monotone on `Set.Ioo α β`, then `x ↦ (f x - Lf) / (g x - Lg)` is strictly monotone on
`Set.Ioo α β`. -/
theorem strictMonoOn_div_sub_tendsto_right {f g : ℝ → ℝ} {α β Lf Lg : ℝ}
    (hfd : DifferentiableOn ℝ f (Set.Ioo α β)) (hgd : DifferentiableOn ℝ g (Set.Ioo α β))
    (hg' : ∀ x ∈ Set.Ioo α β, deriv g x ≠ 0)
    (hfβ : Tendsto f (𝓝[<] β) (𝓝 Lf)) (hgβ : Tendsto g (𝓝[<] β) (𝓝 Lg))
    (hmono : StrictMonoOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo α β)) :
    StrictMonoOn (fun x ↦ (f x - Lf) / (g x - Lg)) (Set.Ioo α β) := by
  classical
  intro x hx y hy hxy
  let a : ℝ := (α + x) / 2
  have hαa : α < a := by dsimp [a]; linarith [hx.1]
  have hax : a < x := by dsimp [a]; linarith [hx.1]
  have hsub_oo : Set.Ioo a β ⊆ Set.Ioo α β := Set.Ioo_subset_Ioo_left hαa.le
  have hsub_co : Set.Ico a β ⊆ Set.Ioo α β := Set.Ico_subset_Ioo_left hαa
  let f₁ : ℝ → ℝ := Function.update f β Lf
  let g₁ : ℝ → ℝ := Function.update g β Lg
  have hf₁_cont : ContinuousOn f₁ (Set.Icc a β) :=
    continuousOn_update_Icc_of_tendsto_nhdsLT (hfd.mono hsub_co).continuousOn hfβ
  have hg₁_cont : ContinuousOn g₁ (Set.Icc a β) :=
    continuousOn_update_Icc_of_tendsto_nhdsLT (hgd.mono hsub_co).continuousOn hgβ
  have hf₁_eq : ∀ t ∈ Set.Ioo a β, deriv f₁ t = deriv f t := fun t ht ↦
    Filter.EventuallyEq.deriv_eq (eventually_nhds_iff.mpr
      ⟨Set.Iio β, fun u hu ↦ Function.update_of_ne hu.ne Lf f, isOpen_Iio, ht.2⟩)
  have hg₁_eq : ∀ t ∈ Set.Ioo a β, deriv g₁ t = deriv g t := fun t ht ↦
    Filter.EventuallyEq.deriv_eq (eventually_nhds_iff.mpr
      ⟨Set.Iio β, fun u hu ↦ Function.update_of_ne hu.ne Lg g, isOpen_Iio, ht.2⟩)
  have hf₁_diff : DifferentiableOn ℝ f₁ (Set.Ioo a β) :=
    (hfd.mono hsub_oo).congr fun t ht ↦ Function.update_of_ne ht.2.ne Lf f
  have hg₁_diff : DifferentiableOn ℝ g₁ (Set.Ioo a β) :=
    (hgd.mono hsub_oo).congr fun t ht ↦ Function.update_of_ne ht.2.ne Lg g
  have hres :=
    PaperLib.Real.strictMonoOn_div_sub_right_of_deriv_div hf₁_cont hg₁_cont hf₁_diff hg₁_diff
    (fun t ht ↦ by rw [hg₁_eq t ht]; exact hg' t (hsub_oo ht))
    (fun s hs t ht hst ↦ by
      dsimp only
      rw [hf₁_eq s hs, hg₁_eq s hs, hf₁_eq t ht, hg₁_eq t ht]
      exact hmono (hsub_oo hs) (hsub_oo ht) hst)
  have hlt := hres ⟨hax, hx.2⟩ ⟨hax.trans hxy, hy.2⟩ hxy
  simpa only [f₁, g₁, Function.update_self, Function.update_of_ne hx.2.ne Lf f,
    Function.update_of_ne hy.2.ne Lf f, Function.update_of_ne hx.2.ne Lg g,
    Function.update_of_ne hy.2.ne Lg g] using hlt

/-- **Monotone L'Hôpital's rule (right-limit version, strictly antitone case)**: if `f, g : ℝ → ℝ`
are differentiable on `Set.Ioo α β` with `deriv g x ≠ 0` on `Set.Ioo α β`, satisfy
`Tendsto f (𝓝[<] β) (𝓝 Lf)` and `Tendsto g (𝓝[<] β) (𝓝 Lg)`, and `x ↦ deriv f x / deriv g x` is
strictly antitone on `Set.Ioo α β`, then `x ↦ (f x - Lf) / (g x - Lg)` is strictly antitone on
`Set.Ioo α β`. -/
theorem strictAntiOn_div_sub_tendsto_right {f g : ℝ → ℝ} {α β Lf Lg : ℝ}
    (hfd : DifferentiableOn ℝ f (Set.Ioo α β)) (hgd : DifferentiableOn ℝ g (Set.Ioo α β))
    (hg' : ∀ x ∈ Set.Ioo α β, deriv g x ≠ 0)
    (hfβ : Tendsto f (𝓝[<] β) (𝓝 Lf)) (hgβ : Tendsto g (𝓝[<] β) (𝓝 Lg))
    (hanti : StrictAntiOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo α β)) :
    StrictAntiOn (fun x ↦ (f x - Lf) / (g x - Lg)) (Set.Ioo α β) := by
  have hmono_neg : StrictMonoOn (fun x ↦ deriv (-f) x / deriv g x) (Set.Ioo α β) := by
    intro x hx y hy hxy
    simp only [deriv.neg', neg_div]
    exact neg_lt_neg (hanti hx hy hxy)
  have hres := strictMonoOn_div_sub_tendsto_right hfd.neg hgd hg' hfβ.neg hgβ hmono_neg
  intro x hx y hy hxy
  have hlt := hres hx hy hxy
  simp only [Pi.neg_apply] at hlt
  have hrew : ∀ z, (-f z - -Lf) / (g z - Lg) = -((f z - Lf) / (g z - Lg)) := fun z ↦ by ring
  rw [hrew x, hrew y] at hlt
  exact neg_lt_neg_iff.mp hlt

end TendstoRight

end Real
