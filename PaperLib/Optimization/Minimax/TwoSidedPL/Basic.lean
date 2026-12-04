/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# One-Dimensional and Two-Sided Polyak–Łojasiewicz Conditions on Compact Intervals

This module develops the one-dimensional and two-sided Polyak–Łojasiewicz (PL) inequalities on
real intervals and compact rectangles, together with complete $C^2$ second-derivative criteria and
concrete active and sharpness witnesses.

## Main declarations

* **One-dimensional PL condition on sets**:
  `PaperLib.Optimization.SatisfiesPLOn`, `PaperLib.Optimization.satisfiesPLOn_def`,
  `PaperLib.Optimization.satisfiesPLOn_iff`, `PaperLib.Optimization.SatisfiesPLOn.le_mul_sq`,
  `PaperLib.Optimization.SatisfiesPLOn.mono_const`,
  `PaperLib.Optimization.SatisfiesPLOn.const_pos_of_not_const`,
  `PaperLib.Optimization.SatisfiesPLOn.eq_sInf_of_derivWithin_eq_zero`.
* **One-dimensional $C^2$ PL criterion**:
  `PaperLib.Optimization.one_div_two_mul_le_iteratedDerivWithin_two_of_satisfiesPLOn`,
  `PaperLib.Optimization.iteratedDerivWithin_two_pos_of_satisfiesPLOn`,
  `PaperLib.Optimization.exists_satisfiesPLOn_Icc_of_second_deriv_pos`,
  `PaperLib.Optimization.satisfiesPLOn_Icc_iff`,
  `PaperLib.Optimization.satisfiesPLOn_Icc_iff_deriv`.
* **Two-sided PL condition on product domains**:
  `PaperLib.Optimization.SatisfiesTwoSidedPLOn`,
  `PaperLib.Optimization.satisfiesTwoSidedPLOn_def`,
  `PaperLib.Optimization.satisfiesTwoSidedPLOn_iff`,
  `PaperLib.Optimization.SatisfiesTwoSidedPLOn.mono_const`,
  `PaperLib.Optimization.SatisfiesTwoSidedPLOn.pl_fst`,
  `PaperLib.Optimization.SatisfiesTwoSidedPLOn.pl_snd`,
  `PaperLib.Optimization.SatisfiesTwoSidedPLOn.saddle_point_of_critical`.
* **Two-dimensional $C^2$ two-sided PL criterion**:
  `PaperLib.Optimization.exists_satisfiesTwoSidedPLOn_of_second_partial`,
  `PaperLib.Optimization.exists_satisfiesTwoSidedPLOn_of_contDiff`.
* **Active and sharpness witnesses**:
  `PaperLib.Optimization.satisfiesPLOn_sq_Icc`, `PaperLib.Optimization.satisfiesPLOn_id_Icc`,
  `PaperLib.Optimization.not_exists_satisfiesPLOn_pow_four`,
  `PaperLib.Optimization.not_exists_satisfiesTwoSidedPLOn_quartic`.
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.Optimization

/-! ### One-dimensional PL condition on sets -/

section OneDimDefs

/-- A function `f : ℝ → ℝ` satisfies the Polyak–Łojasiewicz (PL) condition on `I : Set ℝ` with
constant `C : ℝ` when `f x - sInf (f '' I) ≤ C * (derivWithin f I x) ^ 2` for every `x ∈ I`. -/
@[expose] def SatisfiesPLOn (f : ℝ → ℝ) (I : Set ℝ) (C : ℝ) : Prop :=
  ∀ x ∈ I, f x - sInf (f '' I) ≤ C * (derivWithin f I x) ^ 2

/-- Defining formula for `PaperLib.Optimization.SatisfiesPLOn`. -/
theorem satisfiesPLOn_def (f : ℝ → ℝ) (I : Set ℝ) (C : ℝ) :
    SatisfiesPLOn f I C =
      (∀ x ∈ I, f x - sInf (f '' I) ≤ C * (derivWithin f I x) ^ 2) := rfl

/-- Unfolding equivalence for `PaperLib.Optimization.SatisfiesPLOn`. -/
@[grind =]
theorem satisfiesPLOn_iff {f : ℝ → ℝ} {I : Set ℝ} {C : ℝ} :
    SatisfiesPLOn f I C ↔
      ∀ x ∈ I, f x - sInf (f '' I) ≤ C * (derivWithin f I x) ^ 2 := Iff.rfl

namespace SatisfiesPLOn

/-- Pointwise PL gradient dominance inequality at `x ∈ I`. -/
theorem le_mul_sq {f : ℝ → ℝ} {I : Set ℝ} {C : ℝ} (h : SatisfiesPLOn f I C)
    {x : ℝ} (hx : x ∈ I) :
    f x - sInf (f '' I) ≤ C * (derivWithin f I x) ^ 2 :=
  h x hx

/-- Monotonicity of `SatisfiesPLOn` in the constant `C ≤ C'`. -/
theorem mono_const {f : ℝ → ℝ} {I : Set ℝ} {C C' : ℝ} (h : SatisfiesPLOn f I C) (hCC' : C ≤ C') :
    SatisfiesPLOn f I C' := fun _ hx ↦
  (h.le_mul_sq hx).trans (mul_le_mul_of_nonneg_right hCC' (sq_nonneg _))

/-- Any PL constant `C` for a bounded-below non-constant function on `I` is strictly positive. -/
theorem const_pos_of_not_const {f : ℝ → ℝ} {I : Set ℝ} {C : ℝ} (h : SatisfiesPLOn f I C)
    (hbdd : BddBelow (f '' I)) (hnc : ∃ x ∈ I, ∃ y ∈ I, f x ≠ f y) : 0 < C := by
  rcases hnc with ⟨x, hx, y, hy, hne⟩
  have hlt : ∃ z ∈ I, sInf (f '' I) < f z := by
    rcases ne_iff_lt_or_gt.1 hne with hxy | hyx
    · exact ⟨y, hy, (csInf_le hbdd (mem_image_of_mem f hx)).trans_lt hxy⟩
    · exact ⟨x, hx, (csInf_le hbdd (mem_image_of_mem f hy)).trans_lt hyx⟩
  rcases hlt with ⟨z, hz, hsz⟩
  have hpl := h.le_mul_sq hz
  by_contra! hC
  linarith [mul_nonpos_of_nonpos_of_nonneg hC (sq_nonneg (derivWithin f I z))]

/-- Under `SatisfiesPLOn f I C` and `BddBelow (f '' I)`, every `I`-stationary point attains
`sInf (f '' I)`. -/
theorem eq_sInf_of_derivWithin_eq_zero {f : ℝ → ℝ} {I : Set ℝ} {C : ℝ} (h : SatisfiesPLOn f I C)
    (hbdd : BddBelow (f '' I)) {x : ℝ} (hx : x ∈ I) (hdx : derivWithin f I x = 0) :
    f x = sInf (f '' I) := by
  have hle : f x - sInf (f '' I) ≤ 0 := by simpa [hdx] using h.le_mul_sq hx
  linarith [csInf_le hbdd (mem_image_of_mem f hx)]

end SatisfiesPLOn

end OneDimDefs

/-! ### Private calculus helpers on compact intervals -/

section CompactIntervalHelpers

private lemma Icc_nonempty_of_lt {a b : ℝ} (hab : a < b) : (Icc a b).Nonempty :=
  ⟨a, left_mem_Icc.2 hab.le⟩

private lemma derivWithin_Icc_eq_deriv {a b x : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : DifferentiableAt ℝ f x) (hx : x ∈ Icc a b) :
    derivWithin f (Icc a b) x = deriv f x :=
  hf.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab x hx)

private lemma hasDerivWithinAt_Icc_of_contDiffOn {a b x : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (hx : x ∈ Icc a b) :
    HasDerivWithinAt f (derivWithin f (Icc a b) x) (Icc a b) x :=
  (hf.differentiableOn (by norm_num) x hx).hasDerivWithinAt

private lemma hasDerivAt_Ioo_of_contDiffOn {a b x : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (hx : x ∈ Ioo a b) :
    HasDerivAt f (derivWithin f (Icc a b) x) x :=
  (hasDerivWithinAt_Icc_of_contDiffOn hf (Ioo_subset_Icc_self hx)).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

private lemma contDiffOn_derivWithin_Icc {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 2 f (Icc a b)) :
    ContDiffOn ℝ 1 (derivWithin f (Icc a b)) (Icc a b) := by
  have hf' : ContDiffOn ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) f (Icc a b) := by norm_num; exact hf
  have h := (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin
    (uniqueDiffOn_Icc hab)).1 hf'
  simpa [iteratedDerivWithin_one] using h.2

private lemma continuousOn_derivWithin_Icc {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 2 f (Icc a b)) :
    ContinuousOn (derivWithin f (Icc a b)) (Icc a b) :=
  (contDiffOn_derivWithin_Icc hab hf).continuousOn

private lemma continuousOn_iteratedDerivWithin_two_Icc {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 2 f (Icc a b)) :
    ContinuousOn (iteratedDerivWithin 2 f (Icc a b)) (Icc a b) :=
  hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)

private lemma hasDerivWithinAt_derivWithin_Icc {a b x : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (hx : x ∈ Icc a b) :
    HasDerivWithinAt (derivWithin f (Icc a b)) (iteratedDerivWithin 2 f (Icc a b) x)
      (Icc a b) x := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
  exact ((contDiffOn_derivWithin_Icc hab hf).differentiableOn one_ne_zero x hx).hasDerivWithinAt

private lemma neg_comp_contDiffOn_Icc {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b)) :
    ContDiffOn ℝ 2 (fun t ↦ f (-t)) (Icc (-b) (-a)) :=
  hf.comp contDiff_neg.contDiffOn fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩

private lemma derivWithin_comp_neg_Icc {a b t : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : DifferentiableOn ℝ f (Icc a b)) (ht : t ∈ Icc (-b) (-a)) :
    derivWithin (fun s ↦ f (-s)) (Icc (-b) (-a)) t = -derivWithin f (Icc a b) (-t) := by
  have hnt : -t ∈ Icc a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hmaps : MapsTo (fun s : ℝ ↦ -s) (Icc (-b) (-a)) (Icc a b) :=
    fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hcomp : HasDerivWithinAt (fun s ↦ f (-s)) (derivWithin f (Icc a b) (-t) * (-1))
      (Icc (-b) (-a)) t :=
    (hf (-t) hnt).hasDerivWithinAt.comp t (hasDerivAt_neg' t).hasDerivWithinAt hmaps
  rw [hcomp.derivWithin (uniqueDiffOn_Icc (neg_lt_neg hab) t ht)]
  ring

private lemma iteratedDerivWithin_two_comp_neg_Icc {a b t : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (ht : t ∈ Icc (-b) (-a)) :
    iteratedDerivWithin 2 (fun s ↦ f (-s)) (Icc (-b) (-a)) t =
      iteratedDerivWithin 2 f (Icc a b) (-t) := by
  have hnt : -t ∈ Icc a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have heq : EqOn (derivWithin (fun s ↦ f (-s)) (Icc (-b) (-a)))
      (fun s ↦ -derivWithin f (Icc a b) (-s)) (Icc (-b) (-a)) :=
    fun _ hs ↦ derivWithin_comp_neg_Icc hab (hf.differentiableOn (by norm_num)) hs
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one,
    derivWithin_congr heq (heq ht)]
  have hmaps : MapsTo (fun s : ℝ ↦ -s) (Icc (-b) (-a)) (Icc a b) :=
    fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hd : HasDerivWithinAt (fun s ↦ -derivWithin f (Icc a b) (-s))
      (-(iteratedDerivWithin 2 f (Icc a b) (-t) * (-1))) (Icc (-b) (-a)) t :=
    ((hasDerivWithinAt_derivWithin_Icc hab hf hnt).comp t (hasDerivAt_neg' t).hasDerivWithinAt
      hmaps).neg
  rw [hd.derivWithin (uniqueDiffOn_Icc (neg_lt_neg hab) t ht)]
  ring

private lemma sInf_comp_neg_Icc {a b : ℝ} {f : ℝ → ℝ} :
    sInf ((fun s ↦ f (-s)) '' Icc (-b) (-a)) = sInf (f '' Icc a b) := by
  congr 1
  ext y
  exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, h⟩,
    fun ⟨x, hx, h⟩ ↦ ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, by simpa⟩⟩

private lemma exists_pl_on_compact_of_ne_zero {α : Type*} [TopologicalSpace α]
    {K I : Set α} {f g : α → ℝ} {m : ℝ}
    (hK : IsCompact K) (hKI : K ⊆ I) (hI : IsCompact I)
    (hf : ContinuousOn f I) (hlow : ∀ x ∈ I, m ≤ f x)
    (hg : ContinuousOn g K) (hg_ne : ∀ x ∈ K, g x ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, f x - m ≤ C * (g x) ^ 2 := by
  by_cases hKne : K.Nonempty
  · obtain ⟨xMax, hxMaxI, hxMax⟩ := hI.exists_isMaxOn (hKne.mono hKI) hf
    obtain ⟨xMin, hxMinK, hxMin⟩ := hK.exists_isMinOn hKne (hg.pow 2)
    have hμ : 0 < (g xMin) ^ 2 := sq_pos_of_ne_zero (hg_ne xMin hxMinK)
    have hnum : 0 ≤ f xMax - m := sub_nonneg.2 (hlow xMax hxMaxI)
    refine ⟨(f xMax - m) / (g xMin) ^ 2, div_nonneg hnum hμ.le, fun x hx ↦ ?_⟩
    calc f x - m ≤ f xMax - m := sub_le_sub_right (hxMax (hKI hx)) m
      _ = ((f xMax - m) / (g xMin) ^ 2) * (g xMin) ^ 2 := (div_mul_cancel₀ _ hμ.ne').symm
      _ ≤ ((f xMax - m) / (g xMin) ^ 2) * (g x) ^ 2 :=
        mul_le_mul_of_nonneg_left (hxMin hx) (div_nonneg hnum hμ.le)
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    exact ⟨0, le_rfl, fun _ hx ↦ False.elim hx⟩

private lemma taylor_remainder_Icc {a b x₀ x : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (hx₀ : x₀ ∈ Icc a b) (hx : x ∈ Icc a b) (hne : x₀ ≠ x) :
    ∃ ξ ∈ uIoo x₀ x,
      f x - (f x₀ + derivWithin f (Icc a b) x₀ * (x - x₀)) =
        iteratedDerivWithin 2 f (Icc a b) ξ * (x - x₀) ^ 2 / 2 := by
  have hsub : uIcc x₀ x ⊆ Icc a b := uIcc_subset_Icc hx₀ hx
  have hf_sub : ContDiffOn ℝ 2 f (uIcc x₀ x) := hf.mono hsub
  have hd_sub : DifferentiableOn ℝ (iteratedDerivWithin 1 f (uIcc x₀ x)) (uIoo x₀ x) :=
    (hf_sub.differentiableOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_uIcc hne)).mono
      Ioo_subset_Icc_self
  obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange hne hf_sub.of_succ hd_sub
  have hξ_ab : ξ ∈ Ioo a b :=
    ⟨lt_of_le_of_lt (le_min hx₀.1 hx.1) hξ.1, lt_of_lt_of_le hξ.2 (max_le hx₀.2 hx.2)⟩
  have hcat : ContDiffAt ℝ 2 f ξ :=
    (hf ξ (Ioo_subset_Icc_self hξ_ab)).contDiffAt (Icc_mem_nhds hξ_ab.1 hξ_ab.2)
  have hdd_eq : iteratedDerivWithin 2 f (uIcc x₀ x) ξ = iteratedDerivWithin 2 f (Icc a b) ξ := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne) hcat (Ioo_subset_Icc_self hξ),
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hcat (Ioo_subset_Icc_self hξ_ab)]
  have hd0_eq : derivWithin f (uIcc x₀ x) x₀ = derivWithin f (Icc a b) x₀ :=
    ((hasDerivWithinAt_Icc_of_contDiffOn hf hx₀).mono hsub).derivWithin
      (uniqueDiffOn_uIcc hne x₀ left_mem_uIcc)
  have htay : taylorWithinEval f 1 (uIcc x₀ x) x₀ x =
      f x₀ + derivWithin f (Icc a b) x₀ * (x - x₀) := by
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one,
      smul_eq_mul, zero_add, Nat.factorial_zero, Nat.cast_one, mul_one, pow_one]
    rw [hd0_eq]
    ring
  refine ⟨ξ, hξ, ?_⟩
  rw [htay, hdd_eq] at hrem
  simpa [Nat.factorial] using hrem

private lemma derivWithin_mvt_uIcc {a b x₀ x : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (hx₀ : x₀ ∈ Icc a b) (hx : x ∈ Icc a b) (hne : x₀ ≠ x) :
    ∃ ξ ∈ uIoo x₀ x,
      derivWithin f (Icc a b) x - derivWithin f (Icc a b) x₀ =
        iteratedDerivWithin 2 f (Icc a b) ξ * (x - x₀) := by
  have hsub : uIcc x₀ x ⊆ Icc a b := uIcc_subset_Icc hx₀ hx
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (derivWithin f (Icc a b))
    (iteratedDerivWithin 2 f (Icc a b)) (min_lt_max.2 hne)
    ((continuousOn_derivWithin_Icc hab hf).mono hsub) (fun t ht ↦ by
      have ht_ab : t ∈ Ioo a b :=
        ⟨lt_of_le_of_lt (le_min hx₀.1 hx.1) ht.1, lt_of_lt_of_le ht.2 (max_le hx₀.2 hx.2)⟩
      exact (hasDerivWithinAt_derivWithin_Icc hab hf (Ioo_subset_Icc_self ht_ab)).hasDerivAt
        (Icc_mem_nhds ht_ab.1 ht_ab.2))
  refine ⟨ξ, hξ, ?_⟩
  rcases lt_or_gt_of_ne hne with hlt' | hgt'
  · rw [min_eq_left hlt'.le, max_eq_right hlt'.le] at hslope
    rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.2 hlt'.ne')]
  · rw [min_eq_right hgt'.le, max_eq_left hgt'.le] at hslope
    have hmul := (eq_div_iff (sub_pos.2 hgt').ne').1 hslope
    linarith

private lemma quadratic_pl_bound_on_uIcc {a b xStar x c₀ M₂ : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hxStar : xStar ∈ Icc a b) (hmin : IsMinOn f (Icc a b) xStar)
    (hx : x ∈ Icc a b) (hc₀ : 0 < c₀)
    (hlow : ∀ ξ ∈ uIoo xStar x, c₀ ≤ iteratedDerivWithin 2 f (Icc a b) ξ)
    (hupp : ∀ ξ ∈ uIoo xStar x, iteratedDerivWithin 2 f (Icc a b) ξ ≤ M₂) :
    f x - f xStar ≤ max (1 / (2 * c₀)) (M₂ / (2 * c₀ ^ 2)) * (derivWithin f (Icc a b) x) ^ 2 := by
  set C : ℝ := max (1 / (2 * c₀)) (M₂ / (2 * c₀ ^ 2))
  have hC1 : 1 / (2 * c₀) ≤ C := le_max_left _ _
  have hC2 : M₂ / (2 * c₀ ^ 2) ≤ C := le_max_right _ _
  have hCnn : 0 ≤ C := le_trans (by positivity) hC1
  by_cases hxeq : x = xStar
  · subst hxeq; simp only [sub_self]; exact mul_nonneg hCnn (sq_nonneg _)
  have hne : xStar ≠ x := Ne.symm hxeq
  have hfderiv_nn := hmin.isLocalMinOn.fderivWithin_nonneg
    (sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc a b).segment_subset hxStar hx))
  have hA : 0 ≤ derivWithin f (Icc a b) xStar * (x - xStar) := by
    have hsmul : x - xStar = (x - xStar) • (1 : ℝ) := by simp
    rw [hsmul, map_smul, smul_eq_mul, mul_comm] at hfderiv_nn
    exact hfderiv_nn
  obtain ⟨ξ₁, hξ₁, hrem⟩ := taylor_remainder_Icc hab hf hxStar hx hne
  obtain ⟨ξ₂, hξ₂, hslope⟩ := derivWithin_mvt_uIcc hab hf hxStar hx hne
  have hf_ub : f x - f xStar ≤
      derivWithin f (Icc a b) xStar * (x - xStar) + M₂ / 2 * (x - xStar) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right (hupp ξ₁ hξ₁) (sq_nonneg (x - xStar))
    linarith
  set A : ℝ := derivWithin f (Icc a b) xStar * (x - xStar)
  set B : ℝ := (x - xStar) ^ 2
  set D : ℝ := derivWithin f (Icc a b) xStar
  set β : ℝ := iteratedDerivWithin 2 f (Icc a b) ξ₂
  have hsq : 2 * c₀ * A + c₀ ^ 2 * B ≤ (derivWithin f (Icc a b) x) ^ 2 := by
    have hexp : (derivWithin f (Icc a b) x) ^ 2 = D ^ 2 + 2 * β * A + β ^ 2 * B := by
      have hdx : derivWithin f (Icc a b) x = D + β * (x - xStar) := by linarith
      rw [hdx]; dsimp [A, B]; ring
    have hcross := mul_le_mul_of_nonneg_right (by linarith [hlow ξ₂ hξ₂] : 2 * c₀ ≤ 2 * β) hA
    have hquad := mul_le_mul_of_nonneg_right
      (sq_le_sq' (by linarith [hlow ξ₂ hξ₂]) (hlow ξ₂ hξ₂)) (sq_nonneg (x - xStar))
    have hD2 : 0 ≤ D ^ 2 := sq_nonneg _
    linarith
  have hCmul : A + M₂ / 2 * B ≤ C * (2 * c₀ * A + c₀ ^ 2 * B) := by
    have h1 : A ≤ C * (2 * c₀ * A) := by
      calc A = (1 / (2 * c₀)) * (2 * c₀ * A) := by field_simp [hc₀.ne']
        _ ≤ C * (2 * c₀ * A) := mul_le_mul_of_nonneg_right hC1 (mul_nonneg (by positivity) hA)
    have h2 : M₂ / 2 * B ≤ C * (c₀ ^ 2 * B) := by
      calc M₂ / 2 * B = (M₂ / (2 * c₀ ^ 2)) * (c₀ ^ 2 * B) := by field_simp [hc₀.ne']
        _ ≤ C * (c₀ ^ 2 * B) :=
          mul_le_mul_of_nonneg_right hC2 (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    linarith
  exact hf_ub.trans (hCmul.trans (mul_le_mul_of_nonneg_left hsq hCnn))

end CompactIntervalHelpers

/-! ### One-dimensional $C^2$ PL criterion -/

section OneDimCriterion

private lemma derivWithin_pos_of_gt_sInf_right {a b C w : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hpl : SatisfiesPLOn f (Icc a b) C) (hw : w ∈ Icc a b) (hwb : w < b)
    (hw_min : f w = sInf (f '' Icc a b))
    (hgt : ∀ x ∈ Ioc w b, sInf (f '' Icc a b) < f x) :
    ∀ x ∈ Ioc w b, 0 < derivWithin f (Icc a b) x := by
  have hsub_wb : Icc w b ⊆ Icc a b := Icc_subset_Icc_left hw.1
  obtain ⟨c, hc_mem, hc_slope⟩ := exists_hasDerivAt_eq_slope f (derivWithin f (Icc a b)) hwb
    (hf.continuousOn.mono hsub_wb)
    (fun t ht ↦ hasDerivAt_Ioo_of_contDiffOn hf ⟨lt_of_le_of_lt hw.1 ht.1, ht.2⟩)
  have hc_pos : 0 < derivWithin f (Icc a b) c := by
    rw [hc_slope, hw_min]
    exact div_pos (sub_pos.2 (hgt b ⟨hwb, le_rfl⟩)) (sub_pos.2 hwb)
  intro x hx
  have hbdd := isCompact_Icc.bddBelow_image hf.continuousOn
  by_contra! hxle
  have hxne : derivWithin f (Icc a b) x ≠ 0 := fun h0 ↦
    (ne_of_lt (hgt x hx)).symm (hpl.eq_sInf_of_derivWithin_eq_zero hbdd
      (hsub_wb (Ioc_subset_Icc_self hx)) h0)
  have hxlt : derivWithin f (Icc a b) x < 0 := lt_of_le_of_ne hxle hxne
  have hu_sub : uIcc c x ⊆ Ioc w b := fun t ht ↦
    ⟨lt_of_lt_of_le (lt_min hc_mem.1 hx.1) ht.1, le_trans ht.2 (max_le hc_mem.2.le hx.2)⟩
  obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_uIcc
    ((continuousOn_derivWithin_Icc hab hf).mono (hu_sub.trans (Ioc_subset_Icc_self.trans hsub_wb)))
    ⟨min_le_of_right_le hxlt.le, le_max_of_le_left hc_pos.le⟩
  have hz_eq := hpl.eq_sInf_of_derivWithin_eq_zero hbdd
    (hsub_wb (Ioc_subset_Icc_self (hu_sub hz_mem))) hz0
  linarith [hgt z (hu_sub hz_mem)]

private lemma one_div_two_mul_le_iteratedDerivWithin_two_right {a b C w : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hC : 0 < C) (hpl : SatisfiesPLOn f (Icc a b) C)
    (hw : w ∈ Icc a b) (hwb : w < b)
    (hw_min : f w = sInf (f '' Icc a b)) (hdw : derivWithin f (Icc a b) w = 0)
    (hgt : ∀ x ∈ Ioc w b, sInf (f '' Icc a b) < f x) :
    1 / (2 * C) ≤ iteratedDerivWithin 2 f (Icc a b) w := by
  set m : ℝ := sInf (f '' Icc a b)
  have hderiv_pos := derivWithin_pos_of_gt_sInf_right hab hf hpl hw hwb hw_min hgt
  have hquad : ∀ x ∈ Ioc w b, (x - w) ^ 2 / (4 * C) ≤ f x - m := by
    intro x hx
    have hwx : w < x := hx.1
    have hsub_wx : Icc w x ⊆ Icc a b := Icc_subset_Icc hw.1 hx.2
    obtain ⟨t, ht_mem, ht_slope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ Real.sqrt (f t - m))
      (fun t ↦ derivWithin f (Icc a b) t / (2 * Real.sqrt (f t - m))) hwx
      (((hf.continuousOn.mono hsub_wx).sub continuousOn_const).sqrt)
      (fun t ht ↦ by
        have hd := ((hasDerivAt_Ioo_of_contDiffOn hf
          ⟨lt_of_le_of_lt hw.1 ht.1, lt_of_lt_of_le ht.2 hx.2⟩).sub_const m).sqrt
          (ne_of_gt (sub_pos.2 (hgt t ⟨ht.1, ht.2.le.trans hx.2⟩)))
        simpa [div_eq_inv_mul] using hd)
    have ht_wb : t ∈ Ioc w b := ⟨ht_mem.1, ht_mem.2.le.trans hx.2⟩
    have hdt_pos : 0 < derivWithin f (Icc a b) t := hderiv_pos t ht_wb
    have hsqrt_le : Real.sqrt (f t - m) ≤ Real.sqrt C * derivWithin f (Icc a b) t := by
      calc Real.sqrt (f t - m)
          ≤ Real.sqrt (C * (derivWithin f (Icc a b) t) ^ 2) :=
            Real.sqrt_le_sqrt (hpl.le_mul_sq (hsub_wx (Ioo_subset_Icc_self ht_mem)))
        _ = Real.sqrt C * Real.sqrt ((derivWithin f (Icc a b) t) ^ 2) := Real.sqrt_mul hC.le _
        _ = Real.sqrt C * derivWithin f (Icc a b) t := by rw [Real.sqrt_sq hdt_pos.le]
    have hsqrt_pos : 0 < Real.sqrt (f t - m) := Real.sqrt_pos.2 (sub_pos.2 (hgt t ht_wb))
    have hslope_ge : 1 / (2 * Real.sqrt C) ≤
        (Real.sqrt (f x - m) - Real.sqrt (f w - m)) / (x - w) := by
      rw [← ht_slope, le_div_iff₀ (by positivity)]
      calc 1 / (2 * Real.sqrt C) * (2 * Real.sqrt (f t - m))
          = Real.sqrt (f t - m) / Real.sqrt C := by field_simp [Real.sqrt_pos.2 hC]
        _ ≤ (Real.sqrt C * derivWithin f (Icc a b) t) / Real.sqrt C :=
            div_le_div_of_nonneg_right hsqrt_le (Real.sqrt_nonneg C)
        _ = derivWithin f (Icc a b) t := by field_simp [Real.sqrt_pos.2 hC]
    have hgw : Real.sqrt (f w - m) = 0 := by simp [hw_min]
    rw [hgw, sub_zero, le_div_iff₀ (sub_pos.2 hwx)] at hslope_ge
    have hsq := pow_le_pow_left₀ (by positivity) hslope_ge 2
    rw [Real.sq_sqrt (sub_pos.2 (hgt x hx)).le] at hsq
    refine le_trans ?_ hsq
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hC.le]; ring_nf; exact le_rfl
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hball⟩ :=
    (Metric.continuousWithinAt_iff.1 ((continuousOn_iteratedDerivWithin_two_Icc hab hf) w hw)) ε hε
  set x : ℝ := min b (w + δ / 2)
  have hwx : w < x := lt_min hwb (by linarith)
  have hxb : x ≤ b := min_le_left _ _
  obtain ⟨ξ, hξ, hrem⟩ := taylor_remainder_Icc hab hf hw ⟨hw.1.trans hwx.le, hxb⟩ hwx.ne
  rw [uIoo_of_lt hwx] at hξ
  have hξ_dist : dist ξ w < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 hξ.1)]
    have : x ≤ w + δ / 2 := min_le_right _ _
    linarith [hξ.2]
  have hξ_lt : iteratedDerivWithin 2 f (Icc a b) ξ <
      iteratedDerivWithin 2 f (Icc a b) w + ε := by
    have hd := hball ⟨hw.1.trans hξ.1.le, hξ.2.le.trans hxb⟩ hξ_dist
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  have hquad_x := hquad x ⟨hwx, hxb⟩
  rw [hdw, zero_mul, add_zero] at hrem
  have halg : 1 / (2 * C) * ((x - w) ^ 2 / 2) = (x - w) ^ 2 / (4 * C) := by ring
  have hrem' : f x - m = iteratedDerivWithin 2 f (Icc a b) ξ * ((x - w) ^ 2 / 2) := by
    rw [← hw_min]; linarith
  have hhalf_ge : 1 / (2 * C) ≤ iteratedDerivWithin 2 f (Icc a b) ξ :=
    (mul_le_mul_iff_left₀ (by positivity : 0 < (x - w) ^ 2 / 2)).1 (by linarith)
  linarith

private lemma one_div_two_mul_le_iteratedDerivWithin_two_left {a b C w : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hC : 0 < C) (hpl : SatisfiesPLOn f (Icc a b) C)
    (hw : w ∈ Icc a b) (haw : a < w)
    (hw_min : f w = sInf (f '' Icc a b)) (hdw : derivWithin f (Icc a b) w = 0)
    (hgt : ∀ x ∈ Ico a w, sInf (f '' Icc a b) < f x) :
    1 / (2 * C) ≤ iteratedDerivWithin 2 f (Icc a b) w := by
  have hnw : -w ∈ Icc (-b) (-a) := ⟨by linarith [hw.2], by linarith [hw.1]⟩
  have hpl_neg : SatisfiesPLOn (fun s ↦ f (-s)) (Icc (-b) (-a)) C := fun t ht ↦ by
    rw [sInf_comp_neg_Icc, derivWithin_comp_neg_Icc hab (hf.differentiableOn (by norm_num)) ht,
      neg_sq]
    exact hpl.le_mul_sq ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hdnw : derivWithin (fun s ↦ f (-s)) (Icc (-b) (-a)) (-w) = 0 := by
    rw [derivWithin_comp_neg_Icc hab (hf.differentiableOn (by norm_num)) hnw, neg_neg, hdw,
      neg_zero]
  have hres := one_div_two_mul_le_iteratedDerivWithin_two_right (neg_lt_neg hab)
    (neg_comp_contDiffOn_Icc hf) hC hpl_neg hnw (neg_lt_neg haw)
    (by rw [neg_neg, sInf_comp_neg_Icc, hw_min]) hdnw
    fun t ht ↦ by rw [sInf_comp_neg_Icc]; exact hgt (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rwa [iteratedDerivWithin_two_comp_neg_Icc hab hf hnw, neg_neg] at hres

private lemma min_set_interval_of_satisfiesPLOn {a b C : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (hpl : SatisfiesPLOn f (Icc a b) C) :
    ∀ u ∈ {x ∈ Icc a b | f x = sInf (f '' Icc a b)},
      ∀ v ∈ {x ∈ Icc a b | f x = sInf (f '' Icc a b)},
        ∀ w ∈ Icc u v, w ∈ {x ∈ Icc a b | f x = sInf (f '' Icc a b)} := by
  intro u hu v hv w hw
  have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1.1 hv.1.2
  refine ⟨hsub hw, ?_⟩
  by_contra hne
  have hbdd := isCompact_Icc.bddBelow_image hf.continuousOn
  have hm_lt : sInf (f '' Icc a b) < f w :=
    lt_of_le_of_ne (csInf_le hbdd (mem_image_of_mem f (hsub hw))) (Ne.symm hne)
  obtain ⟨c, hc_mem, hc_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨w, hw⟩ (hf.continuousOn.mono hsub)
  have hcm : sInf (f '' Icc a b) < f c := lt_of_lt_of_le hm_lt (hc_max hw)
  have hcu : u < c := lt_of_le_of_ne hc_mem.1 (by rintro rfl; linarith [hu.2])
  have hcv : c < v := lt_of_le_of_ne hc_mem.2 (by rintro rfl; linarith [hv.2])
  have hloc : IsLocalMax f c := mem_of_superset (Icc_mem_nhds hcu hcv) fun _ hy ↦ hc_max hy
  have hdc : derivWithin f (Icc a b) c = 0 :=
    hloc.hasDerivAt_eq_zero (hasDerivAt_Ioo_of_contDiffOn hf
      ⟨lt_of_le_of_lt hu.1.1 hcu, lt_of_lt_of_le hcv hv.1.2⟩)
  linarith [hpl.eq_sInf_of_derivWithin_eq_zero hbdd (hsub hc_mem) hdc]

/-- **Quantitative 1D $C^2$ PL necessity:** if a non-constant $C^2$ function `f` on `[a, b]`
(`a < b`) satisfies `SatisfiesPLOn f (Icc a b) C`, then `1 / (2 * C) ≤ f''(x)` at every point
`x ∈ Icc a b` where `derivWithin f (Icc a b) x = 0`. -/
theorem one_div_two_mul_le_iteratedDerivWithin_two_of_satisfiesPLOn {a b C : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hnc : ∃ x ∈ Icc a b, ∃ y ∈ Icc a b, f x ≠ f y)
    (hpl : SatisfiesPLOn f (Icc a b) C) {x : ℝ} (hx : x ∈ Icc a b)
    (hdx : derivWithin f (Icc a b) x = 0) :
    1 / (2 * C) ≤ iteratedDerivWithin 2 f (Icc a b) x := by
  have hbdd := isCompact_Icc.bddBelow_image hf.continuousOn
  have hC : 0 < C := hpl.const_pos_of_not_const hbdd hnc
  set m : ℝ := sInf (f '' Icc a b)
  set Z : Set ℝ := {t ∈ Icc a b | f t = m}
  have hZ_compact : IsCompact Z := isCompact_Icc.of_isClosed_subset
    (hf.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
    fun _ ht ↦ ht.1
  have hxZ : x ∈ Z := ⟨hx, hpl.eq_sInf_of_derivWithin_eq_zero hbdd hx hdx⟩
  set u₀ : ℝ := sInf Z
  set v₀ : ℝ := sSup Z
  have hu₀Z : u₀ ∈ Z := hZ_compact.sInf_mem ⟨x, hxZ⟩
  have hv₀Z : v₀ ∈ Z := hZ_compact.sSup_mem ⟨x, hxZ⟩
  have hZ_eq_Icc : Z = Icc u₀ v₀ := by
    ext t
    exact ⟨fun ht ↦ ⟨csInf_le (isCompact_Icc.bddBelow.mono fun _ h ↦ h.1) ht,
        le_csSup (isCompact_Icc.bddAbove.mono fun _ h ↦ h.1) ht⟩,
      fun ht ↦ min_set_interval_of_satisfiesPLOn hf hpl u₀ hu₀Z v₀ hv₀Z t ht⟩
  have huv_eq : u₀ = v₀ := by
    by_contra huv_ne
    have huv_lt : u₀ < v₀ := lt_of_le_of_ne (by
      have := hZ_eq_Icc ▸ hxZ; exact this.1.trans this.2) huv_ne
    have hsub_uv : Icc u₀ v₀ ⊆ Icc a b := Icc_subset_Icc hu₀Z.1.1 hv₀Z.1.2
    have hconst_uv : ∀ t ∈ Icc u₀ v₀, f t = m := fun t ht ↦ (hZ_eq_Icc ▸ ht).2
    have hd_uv : ∀ t ∈ Icc u₀ v₀, derivWithin f (Icc a b) t = 0 := fun t ht ↦ by
      have h1 := ((hasDerivWithinAt_Icc_of_contDiffOn hf (hsub_uv ht)).mono hsub_uv).derivWithin
        (uniqueDiffOn_Icc huv_lt t ht)
      have h2 := ((hasDerivAt_const t m).hasDerivWithinAt.congr
        (fun s hs ↦ hconst_uv s hs) (hconst_uv t ht)).derivWithin (uniqueDiffOn_Icc huv_lt t ht)
      linarith
    have hdd_uv : ∀ t ∈ Icc u₀ v₀, iteratedDerivWithin 2 f (Icc a b) t = 0 := fun t ht ↦ by
      have h1 := ((hasDerivWithinAt_derivWithin_Icc hab hf
        (hsub_uv ht)).mono hsub_uv).derivWithin (uniqueDiffOn_Icc huv_lt t ht)
      have h2 := ((hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt.congr
        (fun s hs ↦ hd_uv s hs) (hd_uv t ht)).derivWithin (uniqueDiffOn_Icc huv_lt t ht)
      linarith
    have hnot_all : ∃ z ∈ Icc a b, m < f z := by
      rcases hnc with ⟨p, hp, q, hq, hne⟩
      rcases ne_iff_lt_or_gt.1 hne with hpq | hqp
      · exact ⟨q, hq, (csInf_le hbdd (mem_image_of_mem f hp)).trans_lt hpq⟩
      · exact ⟨p, hp, (csInf_le hbdd (mem_image_of_mem f hq)).trans_lt hqp⟩
    rcases hnot_all with ⟨z, hz, hmz⟩
    have hz_notZ : z ∉ Icc u₀ v₀ := fun hm ↦ by linarith [hconst_uv z hm]
    rcases lt_or_ge z u₀ with hzu | huz
    · have hgt : ∀ t ∈ Ico a u₀, m < f t := fun t ht ↦ lt_of_le_of_ne
        (csInf_le hbdd (mem_image_of_mem f ⟨ht.1, ht.2.le.trans hu₀Z.1.2⟩))
        fun heq ↦ by
          have htZ : t ∈ Icc u₀ v₀ :=
            hZ_eq_Icc ▸ ⟨⟨ht.1, ht.2.le.trans hu₀Z.1.2⟩, heq.symm⟩
          linarith [ht.2, htZ.1]
      have hge := one_div_two_mul_le_iteratedDerivWithin_two_left hab hf hC hpl hu₀Z.1
        (lt_of_le_of_lt hz.1 hzu) hu₀Z.2 (hd_uv u₀ (left_mem_Icc.2 huv_lt.le)) hgt
      rw [hdd_uv u₀ (left_mem_Icc.2 huv_lt.le)] at hge
      linarith [show (0 : ℝ) < 1 / (2 * C) by positivity]
    · have hvz : v₀ < z := by by_contra! hzv; exact hz_notZ ⟨huz, hzv⟩
      have hgt : ∀ t ∈ Ioc v₀ b, m < f t := fun t ht ↦ lt_of_le_of_ne
        (csInf_le hbdd (mem_image_of_mem f ⟨hv₀Z.1.1.trans ht.1.le, ht.2⟩))
        fun heq ↦ by
          have htZ : t ∈ Icc u₀ v₀ :=
            hZ_eq_Icc ▸ ⟨⟨hv₀Z.1.1.trans ht.1.le, ht.2⟩, heq.symm⟩
          linarith [ht.1, htZ.2]
      have hge := one_div_two_mul_le_iteratedDerivWithin_two_right hab hf hC hpl hv₀Z.1
        (lt_of_lt_of_le hvz hz.2) hv₀Z.2 (hd_uv v₀ (right_mem_Icc.2 huv_lt.le)) hgt
      rw [hdd_uv v₀ (right_mem_Icc.2 huv_lt.le)] at hge
      linarith [show (0 : ℝ) < 1 / (2 * C) by positivity]
  have hxu : x = u₀ := by
    have hx_mem : x ∈ Icc u₀ v₀ := hZ_eq_Icc ▸ hxZ
    rw [← huv_eq] at hx_mem
    exact le_antisymm hx_mem.2 hx_mem.1
  rcases lt_or_ge x b with hxb | hbx
  · refine one_div_two_mul_le_iteratedDerivWithin_two_right hab hf hC hpl hx hxb hxZ.2 hdx
      fun t ht ↦ lt_of_le_of_ne (csInf_le hbdd (mem_image_of_mem f ⟨hx.1.trans ht.1.le, ht.2⟩))
        fun heq ↦ by
          have htZ : t ∈ Icc u₀ v₀ := hZ_eq_Icc ▸ ⟨⟨hx.1.trans ht.1.le, ht.2⟩, heq.symm⟩
          linarith [ht.1, htZ.2, huv_eq, hxu]
  · refine one_div_two_mul_le_iteratedDerivWithin_two_left hab hf hC hpl hx (lt_of_lt_of_le hab hbx)
      hxZ.2 hdx fun t ht ↦ lt_of_le_of_ne
        (csInf_le hbdd (mem_image_of_mem f ⟨ht.1, ht.2.le.trans hx.2⟩)) fun heq ↦ by
          have htZ : t ∈ Icc u₀ v₀ := hZ_eq_Icc ▸ ⟨⟨ht.1, ht.2.le.trans hx.2⟩, heq.symm⟩
          linarith [ht.2, htZ.1, hxu]

/-- **1D $C^2$ PL necessity (positivity form):** if a non-constant $C^2$ function `f` on `[a, b]`
(`a < b`) satisfies `SatisfiesPLOn f (Icc a b) C`, then `0 < iteratedDerivWithin 2 f (Icc a b) x`
at every point `x ∈ Icc a b` where `derivWithin f (Icc a b) x = 0`. -/
theorem iteratedDerivWithin_two_pos_of_satisfiesPLOn {a b C : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hnc : ∃ x ∈ Icc a b, ∃ y ∈ Icc a b, f x ≠ f y)
    (hpl : SatisfiesPLOn f (Icc a b) C) {x : ℝ} (hx : x ∈ Icc a b)
    (hdx : derivWithin f (Icc a b) x = 0) :
    0 < iteratedDerivWithin 2 f (Icc a b) x := by
  have hC : 0 < C := hpl.const_pos_of_not_const (isCompact_Icc.bddBelow_image hf.continuousOn) hnc
  exact lt_of_lt_of_le (by positivity)
    (one_div_two_mul_le_iteratedDerivWithin_two_of_satisfiesPLOn hab hf hnc hpl hx hdx)

private lemma derivWithin_sign_near_zero {a b x₀ : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hx₀ : x₀ ∈ Icc a b) (hdx₀ : derivWithin f (Icc a b) x₀ = 0)
    (hddx₀ : 0 < iteratedDerivWithin 2 f (Icc a b) x₀) :
    ∃ r > 0, (∀ t ∈ Icc a b, x₀ < t → t < x₀ + r → 0 < derivWithin f (Icc a b) t) ∧
      (∀ t ∈ Icc a b, x₀ - r < t → t < x₀ → derivWithin f (Icc a b) t < 0) := by
  have hd := (hasDerivWithinAt_iff_tendsto_slope.1
    (hasDerivWithinAt_derivWithin_Icc hab hf hx₀)).eventually (Ioi_mem_nhds hddx₀)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hd
  obtain ⟨r, hr, hball⟩ := hd
  refine ⟨r, hr, fun t ht hxt htr ↦ ?_, fun t ht htx htr ↦ ?_⟩
  · have hpos := hball (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 hxt)]; linarith)
      ⟨ht, ne_of_gt hxt⟩
    rw [slope_def_field, hdx₀, sub_zero, div_pos_iff] at hpos
    rcases hpos with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · linarith [h2, hxt]
  · have hpos := hball (by rw [Real.dist_eq, abs_of_neg (sub_neg.2 htr)]; linarith)
      ⟨ht, ne_of_lt htr⟩
    rw [slope_def_field, hdx₀, sub_zero, div_pos_iff] at hpos
    rcases hpos with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith

private lemma derivWithin_unique_zero_of_second_deriv_pos {a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hcrit : ∀ x ∈ Icc a b, derivWithin f (Icc a b) x = 0 →
      0 < iteratedDerivWithin 2 f (Icc a b) x) :
    ∀ x₀ ∈ Icc a b, ∀ x₁ ∈ Icc a b,
      derivWithin f (Icc a b) x₀ = 0 → derivWithin f (Icc a b) x₁ = 0 → x₀ = x₁ := by
  have hright : ∀ x₀ ∈ Icc a b, ∀ x₁ ∈ Icc a b,
      derivWithin f (Icc a b) x₀ = 0 → derivWithin f (Icc a b) x₁ = 0 → ¬ x₀ < x₁ := by
    intro x₀ hx₀ x₁ hx₁ hdx₀ hdx₁ hlt
    obtain ⟨r₀, hr₀, hpos₀, _⟩ :=
      derivWithin_sign_near_zero hab hf hx₀ hdx₀ (hcrit x₀ hx₀ hdx₀)
    have hr_le : x₀ + r₀ ≤ x₁ := by by_contra! h1; linarith [hpos₀ x₁ hx₁ hlt h1, hdx₁]
    set m₀ : ℝ := x₀ + r₀ / 2
    have hm₀_lt : m₀ < x₁ := by dsimp [m₀]; linarith
    have hm₀_ab : m₀ ∈ Icc a b := ⟨hx₀.1.trans (by dsimp [m₀]; linarith), hm₀_lt.le.trans hx₁.2⟩
    have hm₀_pos : 0 < derivWithin f (Icc a b) m₀ :=
      hpos₀ m₀ hm₀_ab (by dsimp [m₀]; linarith) (by dsimp [m₀]; linarith)
    set S : Set ℝ := {t ∈ Icc m₀ x₁ | derivWithin f (Icc a b) t = 0}
    have hS_compact : IsCompact S := isCompact_Icc.of_isClosed_subset
      (((continuousOn_derivWithin_Icc hab hf).mono
        (Icc_subset_Icc hm₀_ab.1 hx₁.2)).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_singleton) fun _ ht ↦ ht.1
    set z : ℝ := sInf S
    have hzS : z ∈ S := hS_compact.sInf_mem ⟨x₁, ⟨hm₀_lt.le, le_rfl⟩, hdx₁⟩
    have hz_ab : z ∈ Icc a b := Icc_subset_Icc hm₀_ab.1 hx₁.2 hzS.1
    have hm₀_lt_z : m₀ < z := lt_of_le_of_ne hzS.1.1 fun heq ↦ by
      rw [← heq] at hzS; linarith [hm₀_pos, hzS.2]
    obtain ⟨r₁, hr₁, _, hneg₁⟩ :=
      derivWithin_sign_near_zero hab hf hz_ab hzS.2 (hcrit z hz_ab hzS.2)
    set t₁ : ℝ := max ((m₀ + z) / 2) (z - r₁ / 2)
    have ht₁_gt : m₀ < t₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have ht₁_lt : t₁ < z := max_lt (by linarith) (by linarith)
    have ht₁_ab : t₁ ∈ Icc a b := ⟨hm₀_ab.1.trans ht₁_gt.le, ht₁_lt.le.trans hz_ab.2⟩
    have ht₁_neg : derivWithin f (Icc a b) t₁ < 0 :=
      hneg₁ t₁ ht₁_ab (lt_of_lt_of_le (by linarith) (le_max_right _ _)) ht₁_lt
    obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc' ht₁_gt.le
      ((continuousOn_derivWithin_Icc hab hf).mono (Icc_subset_Icc hm₀_ab.1 ht₁_ab.2))
      ⟨ht₁_neg.le, hm₀_pos.le⟩
    have hzc : z ≤ c := csInf_le (isCompact_Icc.bddBelow.mono fun _ ht ↦ ht.1)
      ⟨⟨hc_mem.1, hc_mem.2.trans (ht₁_lt.le.trans hzS.1.2)⟩, hc0⟩
    linarith [hc_mem.2, ht₁_lt, hzc]
  intro x₀ hx₀ x₁ hx₁ hdx₀ hdx₁
  rcases lt_trichotomy x₀ x₁ with hlt | rfl | hgt
  · exact False.elim (hright x₀ hx₀ x₁ hx₁ hdx₀ hdx₁ hlt)
  · rfl
  · exact False.elim (hright x₁ hx₁ x₀ hx₀ hdx₁ hdx₀ hgt)

private lemma isMinOn_of_derivWithin_eq_zero {a b x₀ : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hcrit : ∀ x ∈ Icc a b, derivWithin f (Icc a b) x = 0 →
      0 < iteratedDerivWithin 2 f (Icc a b) x)
    (hx₀ : x₀ ∈ Icc a b) (hdx₀ : derivWithin f (Icc a b) x₀ = 0) :
    IsMinOn f (Icc a b) x₀ := by
  have huniq := derivWithin_unique_zero_of_second_deriv_pos hab hf hcrit
  obtain ⟨r, hr, hpos, hneg⟩ := derivWithin_sign_near_zero hab hf hx₀ hdx₀ (hcrit x₀ hx₀ hdx₀)
  have hleft_neg : ∀ x ∈ Ico a x₀, derivWithin f (Icc a b) x < 0 := fun x hx ↦ by
    have hne : derivWithin f (Icc a b) x ≠ 0 := fun h0 ↦
      (ne_of_lt hx.2) (huniq x ⟨hx.1, hx.2.le.trans hx₀.2⟩ x₀ hx₀ h0 hdx₀)
    by_contra! hle
    have hge : 0 < derivWithin f (Icc a b) x := lt_of_le_of_ne hle hne.symm
    set t₀ : ℝ := max a (x₀ - r / 2)
    have ht₀_lt : t₀ < x₀ := max_lt (lt_of_le_of_lt hx.1 hx.2) (by linarith)
    have ht₀_neg := hneg t₀ ⟨le_max_left _ _, ht₀_lt.le.trans hx₀.2⟩
      (lt_of_lt_of_le (by linarith) (le_max_right _ _)) ht₀_lt
    have hu_sub : uIcc t₀ x ⊆ Ico a x₀ := fun z hz ↦
      ⟨le_trans (le_min (le_max_left _ _) hx.1) hz.1, lt_of_le_of_lt hz.2 (max_lt ht₀_lt hx.2)⟩
    obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_uIcc ((continuousOn_derivWithin_Icc hab hf).mono
      (hu_sub.trans (Ico_subset_Icc_self.trans (Icc_subset_Icc_right hx₀.2))))
      ⟨min_le_of_left_le ht₀_neg.le, le_max_of_le_right hge.le⟩
    exact (ne_of_lt (hu_sub hc_mem).2)
      (huniq c ⟨(hu_sub hc_mem).1, (hu_sub hc_mem).2.le.trans hx₀.2⟩ x₀ hx₀ hc0 hdx₀)
  have hright_pos : ∀ x ∈ Ioc x₀ b, 0 < derivWithin f (Icc a b) x := fun x hx ↦ by
    have hne : derivWithin f (Icc a b) x ≠ 0 := fun h0 ↦
      (ne_of_gt hx.1) (huniq x ⟨hx₀.1.trans hx.1.le, hx.2⟩ x₀ hx₀ h0 hdx₀)
    by_contra! hle
    have hlt : derivWithin f (Icc a b) x < 0 := lt_of_le_of_ne hle hne
    set t₀ : ℝ := min b (x₀ + r / 2)
    have ht₀_gt : x₀ < t₀ := lt_min (lt_of_lt_of_le hx.1 hx.2) (by linarith)
    have ht₀_pos := hpos t₀ ⟨hx₀.1.trans ht₀_gt.le, min_le_left _ _⟩ ht₀_gt
      (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    have hu_sub : uIcc x t₀ ⊆ Ioc x₀ b := fun z hz ↦
      ⟨lt_of_lt_of_le (lt_min hx.1 ht₀_gt) hz.1, le_trans hz.2 (max_le hx.2 (min_le_left _ _))⟩
    obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_uIcc ((continuousOn_derivWithin_Icc hab hf).mono
      (hu_sub.trans (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hx₀.1))))
      ⟨min_le_of_left_le hlt.le, le_max_of_le_right ht₀_pos.le⟩
    exact (ne_of_gt (hu_sub hc_mem).1)
      (huniq c ⟨hx₀.1.trans (hu_sub hc_mem).1.le, (hu_sub hc_mem).2⟩ x₀ hx₀ hc0 hdx₀)
  intro x hx
  rcases le_total x x₀ with hxx₀ | hx₀x
  · rcases eq_or_lt_of_le hxx₀ with rfl | hlt
    · exact le_rfl
    have hanti := strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc a x₀)
      (hf.continuousOn.mono (Icc_subset_Icc_right hx₀.2))
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hasDerivAt_Ioo_of_contDiffOn hf ⟨ht.1, lt_of_lt_of_le ht.2 hx₀.2⟩).hasDerivWithinAt)
      (fun t ht ↦ by rw [interior_Icc] at ht; exact hleft_neg t ⟨ht.1.le, ht.2⟩)
    exact (hanti ⟨hx.1, hlt.le⟩ (right_mem_Icc.2 hx₀.1) hlt).le
  · rcases eq_or_lt_of_le hx₀x with rfl | hlt
    · exact le_rfl
    have hmono := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc x₀ b)
      (hf.continuousOn.mono (Icc_subset_Icc_left hx₀.1))
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hasDerivAt_Ioo_of_contDiffOn hf ⟨lt_of_le_of_lt hx₀.1 ht.1, ht.2⟩).hasDerivWithinAt)
      (fun t ht ↦ by rw [interior_Icc] at ht; exact hright_pos t ⟨ht.1, ht.2.le⟩)
    exact (hmono (left_mem_Icc.2 hx₀.2) ⟨hlt.le, hx.2⟩ hlt).le

/-- **1D $C^2$ PL sufficiency (without assuming non-constancy):** if `a < b`, `f` is $C^2$ on
`Icc a b`, and `0 < iteratedDerivWithin 2 f (Icc a b) x` whenever `derivWithin f (Icc a b) x = 0`
for `x ∈ Icc a b`, then there exists `C ≥ 0` such that `SatisfiesPLOn f (Icc a b) C`. -/
theorem exists_satisfiesPLOn_Icc_of_second_deriv_pos {a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hcrit : ∀ x ∈ Icc a b, derivWithin f (Icc a b) x = 0 →
      0 < iteratedDerivWithin 2 f (Icc a b) x) :
    ∃ C : ℝ, 0 ≤ C ∧ SatisfiesPLOn f (Icc a b) C := by
  have hbdd := isCompact_Icc.bddBelow_image hf.continuousOn
  by_cases hex : ∃ x₀ ∈ Icc a b, derivWithin f (Icc a b) x₀ = 0
  · obtain ⟨x₀, hx₀, hdx₀⟩ := hex
    have hmin := isMinOn_of_derivWithin_eq_zero hab hf hcrit hx₀ hdx₀
    have hinf : sInf (f '' Icc a b) = f x₀ := le_antisymm
      (csInf_le hbdd (mem_image_of_mem f hx₀))
      (le_csInf ((Icc_nonempty_of_lt hab).image f) (by rintro _ ⟨y, hy, rfl⟩; exact hmin hy))
    set c₀ : ℝ := iteratedDerivWithin 2 f (Icc a b) x₀ / 2
    have hc₀ : 0 < c₀ := div_pos (hcrit x₀ hx₀ hdx₀) two_pos
    obtain ⟨δ, hδ, hball⟩ := (Metric.continuousWithinAt_iff.1
      ((continuousOn_iteratedDerivWithin_two_Icc hab hf) x₀ hx₀)) c₀ hc₀
    obtain ⟨xMax2, _, hxMax2⟩ := isCompact_Icc.exists_isMaxOn (Icc_nonempty_of_lt hab)
      (continuousOn_iteratedDerivWithin_two_Icc hab hf)
    set M₂ : ℝ := iteratedDerivWithin 2 f (Icc a b) xMax2
    set C₁ : ℝ := max (1 / (2 * c₀)) (M₂ / (2 * c₀ ^ 2))
    have hC₁ : 0 ≤ C₁ := le_trans (by positivity) (le_max_left _ _)
    set K : Set ℝ := Icc a b \ Ioo (x₀ - δ) (x₀ + δ)
    have hK_compact : IsCompact K := isCompact_Icc.diff isOpen_Ioo
    obtain ⟨C₂, _, hfar⟩ := exists_pl_on_compact_of_ne_zero hK_compact
      sdiff_subset isCompact_Icc hf.continuousOn (fun x hx ↦ hmin hx)
      ((continuousOn_derivWithin_Icc hab hf).mono sdiff_subset)
      fun x hx h0 ↦ by
        have heq := derivWithin_unique_zero_of_second_deriv_pos hab hf hcrit x hx.1 x₀ hx₀ h0 hdx₀
        rw [heq] at hx
        exact hx.2 ⟨by linarith, by linarith⟩
    refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun x hx ↦ ?_⟩
    rw [hinf]
    by_cases hx_nb : x ∈ Ioo (x₀ - δ) (x₀ + δ)
    · refine (quadratic_pl_bound_on_uIcc hab hf hx₀ hmin hx hc₀ (fun ξ hξ ↦ ?_)
        fun ξ hξ ↦ hxMax2 (uIcc_subset_Icc hx₀ hx (Ioo_subset_Icc_self hξ))).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      have hξ_ab := uIcc_subset_Icc hx₀ hx (Ioo_subset_Icc_self hξ)
      have hξ_dist : dist ξ x₀ < δ := by
        have h1 : x₀ - δ < min x₀ x := lt_min (by linarith) hx_nb.1
        have h2 : max x₀ x < x₀ + δ := max_lt (by linarith) hx_nb.2
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
      have hd := hball hξ_ab hξ_dist
      rw [Real.dist_eq, abs_lt] at hd
      dsimp [c₀] at hd ⊢
      linarith
    · exact (hfar x ⟨hx, hx_nb⟩).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  · push Not at hex
    obtain ⟨xMin, hxMin, hxMin_is⟩ :=
      isCompact_Icc.exists_isMinOn (Icc_nonempty_of_lt hab) hf.continuousOn
    have hinf : sInf (f '' Icc a b) = f xMin := le_antisymm
      (csInf_le hbdd (mem_image_of_mem f hxMin))
      (le_csInf ((Icc_nonempty_of_lt hab).image f) (by rintro _ ⟨y, hy, rfl⟩; exact hxMin_is hy))
    obtain ⟨C, hC, hpl⟩ := exists_pl_on_compact_of_ne_zero isCompact_Icc Subset.rfl isCompact_Icc
      hf.continuousOn (fun x hx ↦ hxMin_is hx) (continuousOn_derivWithin_Icc hab hf) hex
    exact ⟨C, hC, fun x hx ↦ by rw [hinf]; exact hpl x hx⟩

/-- **1D $C^2$ PL characterization on compact intervals:** a non-constant $C^2$ function `f` on
`Icc a b` (`a < b`) satisfies the PL condition for some constant `C` if and only if every zero
of `derivWithin f (Icc a b)` in `Icc a b` has strictly positive second derivative. -/
theorem satisfiesPLOn_Icc_iff {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hnc : ∃ x ∈ Icc a b, ∃ y ∈ Icc a b, f x ≠ f y) :
    (∃ C : ℝ, SatisfiesPLOn f (Icc a b) C) ↔
      ∀ x ∈ Icc a b, derivWithin f (Icc a b) x = 0 →
        0 < iteratedDerivWithin 2 f (Icc a b) x :=
  ⟨fun ⟨_, hpl⟩ _ hx hdx ↦
    iteratedDerivWithin_two_pos_of_satisfiesPLOn hab hf hnc hpl hx hdx,
   fun hcrit ↦
    let ⟨C, _, hpl⟩ := exists_satisfiesPLOn_Icc_of_second_deriv_pos hab hf hcrit
    ⟨C, hpl⟩⟩

/-- **1D global $C^2$ PL characterization:** specialization of
`PaperLib.Optimization.satisfiesPLOn_Icc_iff` for globally `ContDiff ℝ 2` functions using
ordinary `deriv` and `iteratedDeriv 2`. -/
theorem satisfiesPLOn_Icc_iff_deriv {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : ContDiff ℝ 2 f)
    (hnc : ∃ x ∈ Icc a b, ∃ y ∈ Icc a b, f x ≠ f y) :
    (∃ C : ℝ, SatisfiesPLOn f (Icc a b) C) ↔
      ∀ x ∈ Icc a b, deriv f x = 0 → 0 < iteratedDeriv 2 f x := by
  have hu := uniqueDiffOn_Icc hab
  have hd : ∀ x ∈ Icc a b, derivWithin f (Icc a b) x = deriv f x := fun x hx ↦
    derivWithin_Icc_eq_deriv hab (hf.differentiable (by norm_num) x) hx
  have hdd : ∀ x ∈ Icc a b, iteratedDerivWithin 2 f (Icc a b) x = iteratedDeriv 2 f x :=
    fun x hx ↦ iteratedDerivWithin_eq_iteratedDeriv hu hf.contDiffAt hx
  rw [satisfiesPLOn_Icc_iff hab hf.contDiffOn hnc]
  exact ⟨fun h x hx hdx ↦ by rw [← hdd x hx]; exact h x hx (by rwa [hd x hx]),
    fun h x hx hdx ↦ by rw [hdd x hx]; exact h x hx (by rwa [← hd x hx])⟩

end OneDimCriterion

/-! ### Two-sided PL condition on product domains -/

section TwoSidedDefs

/-- A function `f : ℝ × ℝ → ℝ` satisfies the two-sided Polyak–Łojasiewicz (PL) condition on
`I ×ˢ J` with uniform constant `C : ℝ` when each `x`-slice `f (·, y)` satisfies the PL condition
on `I` and each negated `y`-slice `-f (x, ·)` satisfies the PL condition on `J` with constant `C`.
-/
@[expose] def SatisfiesTwoSidedPLOn (f : ℝ × ℝ → ℝ) (I J : Set ℝ) (C : ℝ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ J,
    (f (x, y) - sInf ((fun x' ↦ f (x', y)) '' I) ≤
        C * (derivWithin (fun x' ↦ f (x', y)) I x) ^ 2) ∧
      (sSup ((fun y' ↦ f (x, y')) '' J) - f (x, y) ≤
        C * (derivWithin (fun y' ↦ f (x, y')) J y) ^ 2)

/-- Defining formula for `PaperLib.Optimization.SatisfiesTwoSidedPLOn`. -/
theorem satisfiesTwoSidedPLOn_def (f : ℝ × ℝ → ℝ) (I J : Set ℝ) (C : ℝ) :
    SatisfiesTwoSidedPLOn f I J C =
      (∀ x ∈ I, ∀ y ∈ J,
        (f (x, y) - sInf ((fun x' ↦ f (x', y)) '' I) ≤
            C * (derivWithin (fun x' ↦ f (x', y)) I x) ^ 2) ∧
          (sSup ((fun y' ↦ f (x, y')) '' J) - f (x, y) ≤
            C * (derivWithin (fun y' ↦ f (x, y')) J y) ^ 2)) := rfl

/-- Unfolding equivalence for `PaperLib.Optimization.SatisfiesTwoSidedPLOn`. -/
@[grind =]
theorem satisfiesTwoSidedPLOn_iff {f : ℝ × ℝ → ℝ} {I J : Set ℝ} {C : ℝ} :
    SatisfiesTwoSidedPLOn f I J C ↔
      ∀ x ∈ I, ∀ y ∈ J,
        (f (x, y) - sInf ((fun x' ↦ f (x', y)) '' I) ≤
            C * (derivWithin (fun x' ↦ f (x', y)) I x) ^ 2) ∧
          (sSup ((fun y' ↦ f (x, y')) '' J) - f (x, y) ≤
            C * (derivWithin (fun y' ↦ f (x, y')) J y) ^ 2) := Iff.rfl

namespace SatisfiesTwoSidedPLOn

/-- Monotonicity of `SatisfiesTwoSidedPLOn` in the constant `C ≤ C'`. -/
theorem mono_const {f : ℝ × ℝ → ℝ} {I J : Set ℝ} {C C' : ℝ}
    (h : SatisfiesTwoSidedPLOn f I J C) (hCC' : C ≤ C') :
    SatisfiesTwoSidedPLOn f I J C' := fun x hx y hy ↦
  let ⟨h1, h2⟩ := h x hx y hy
  ⟨h1.trans (mul_le_mul_of_nonneg_right hCC' (sq_nonneg _)),
    h2.trans (mul_le_mul_of_nonneg_right hCC' (sq_nonneg _))⟩

/-- Every `x`-slice `fun x' ↦ f (x', y)` satisfies `SatisfiesPLOn` on `I` with constant `C`. -/
theorem pl_fst {f : ℝ × ℝ → ℝ} {I J : Set ℝ} {C : ℝ}
    (h : SatisfiesTwoSidedPLOn f I J C) {y : ℝ} (hy : y ∈ J) :
    SatisfiesPLOn (fun x' ↦ f (x', y)) I C := fun x hx ↦
  (h x hx y hy).1

open scoped Pointwise in
/-- Every negated `y`-slice `fun y' ↦ -f (x, y')` satisfies `SatisfiesPLOn` on `J` with constant
`C`. -/
theorem pl_snd {f : ℝ × ℝ → ℝ} {I J : Set ℝ} {C : ℝ}
    (h : SatisfiesTwoSidedPLOn f I J C) {x : ℝ} (hx : x ∈ I) :
    SatisfiesPLOn (fun y' ↦ -f (x, y')) J C := by
  intro y hy
  have h2 := (h x hx y hy).2
  have himg : (fun y' ↦ -f (x, y')) '' J = -((fun y' ↦ f (x, y')) '' J) := by
    ext z
    simp only [mem_image, Set.mem_neg]
    exact ⟨fun ⟨y', hy', h⟩ ↦ ⟨y', hy', by linarith⟩, fun ⟨y', hy', h⟩ ↦ ⟨y', hy', by linarith⟩⟩
  rw [himg, Real.sInf_neg, derivWithin.fun_neg, neg_sq]
  linarith

/-- Any critical point `(x₀, y₀) ∈ I ×ˢ J` of a two-sided PL function is a saddle point on
`I ×ˢ J`, provided the `x`-slice is bounded below on `I` and the `y`-slice is bounded above on
`J`. -/
theorem saddle_point_of_critical {f : ℝ × ℝ → ℝ} {I J : Set ℝ} {C x₀ y₀ : ℝ}
    (h : SatisfiesTwoSidedPLOn f I J C) (hx₀ : x₀ ∈ I) (hy₀ : y₀ ∈ J)
    (hbddx : BddBelow ((fun x' ↦ f (x', y₀)) '' I))
    (hbddy : BddAbove ((fun y' ↦ f (x₀, y')) '' J))
    (hdx : derivWithin (fun x' ↦ f (x', y₀)) I x₀ = 0)
    (hdy : derivWithin (fun y' ↦ f (x₀, y')) J y₀ = 0) :
    ∀ x ∈ I, ∀ y ∈ J, f (x₀, y) ≤ f (x₀, y₀) ∧ f (x₀, y₀) ≤ f (x, y₀) := by
  obtain ⟨h1, h2⟩ := h x₀ hx₀ y₀ hy₀
  rw [hdx, zero_pow two_ne_zero, mul_zero] at h1
  rw [hdy, zero_pow two_ne_zero, mul_zero] at h2
  intro x hx y hy
  exact ⟨by linarith [le_csSup hbddy (mem_image_of_mem _ hy)],
    by linarith [csInf_le hbddx (mem_image_of_mem _ hx)]⟩

end SatisfiesTwoSidedPLOn

end TwoSidedDefs

/-! ### Two-dimensional $C^2$ two-sided PL criterion -/

section TwoDimCriterion

private lemma slice_fst_contDiffOn {a b c d y : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b ×ˢ Icc c d)) (hy : y ∈ Icc c d) :
    ContDiffOn ℝ 2 (fun x' ↦ f (x', y)) (Icc a b) :=
  hf.comp (contDiff_prodMk_left y).contDiffOn fun _ hx ↦ ⟨hx, hy⟩

private lemma partial_derivs_eq_fderivWithin {a b c d x y : ℝ} {f : ℝ × ℝ → ℝ}
    (hab : a < b) (hcd : c < d) (hf : ContDiffOn ℝ 2 f (Icc a b ×ˢ Icc c d))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc c d) :
    derivWithin (fun x' ↦ f (x', y)) (Icc a b) x =
        fderivWithin ℝ f (Icc a b ×ˢ Icc c d) (x, y) (1, 0) ∧
      iteratedDerivWithin 2 (fun x' ↦ f (x', y)) (Icc a b) x =
        fderivWithin ℝ (fderivWithin ℝ f (Icc a b ×ˢ Icc c d)) (Icc a b ×ˢ Icc c d)
          (x, y) (1, 0) (1, 0) := by
  have hIJ := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hcd)
  have hf_diff := hf.differentiableOn (by norm_num)
  have hmaps : MapsTo (fun x' : ℝ ↦ (x', y)) (Icc a b) (Icc a b ×ˢ Icc c d) := fun _ hx' ↦ ⟨hx', hy⟩
  have hd_path : ∀ x' : ℝ, HasDerivAt (fun t : ℝ ↦ (t, y)) (1, 0) x' :=
    fun x' ↦ (hasDerivAt_id x').prodMk (hasDerivAt_const x' y)
  have hfst : ∀ x' ∈ Icc a b,
      derivWithin (fun x'' ↦ f (x'', y)) (Icc a b) x' =
        fderivWithin ℝ f (Icc a b ×ˢ Icc c d) (x', y) (1, 0) := fun x' hx' ↦
    ((hf_diff (x', y) ⟨hx', hy⟩).hasFDerivWithinAt.comp_hasDerivWithinAt x'
      (hd_path x').hasDerivWithinAt hmaps).derivWithin (uniqueDiffOn_Icc hab x' hx')
  refine ⟨hfst x hx, ?_⟩
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one,
    derivWithin_congr hfst (hfst x hx)]
  have hg := (hf.fderivWithin (m := 1) hIJ (by norm_num)).differentiableOn one_ne_zero (x, y)
    ⟨hx, hy⟩
  have happ := (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp_hasFDerivWithinAt
    (x, y) hg.hasFDerivWithinAt
  exact (happ.comp_hasDerivWithinAt x (hd_path x).hasDerivWithinAt hmaps).derivWithin
    (uniqueDiffOn_Icc hab x hx)

private lemma continuousOn_partial_derivs_Icc_prod {a b c d : ℝ} {f : ℝ × ℝ → ℝ}
    (hab : a < b) (hcd : c < d) (hf : ContDiffOn ℝ 2 f (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun x' ↦ f (x', p.2)) (Icc a b) p.1)
        (Icc a b ×ˢ Icc c d) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDerivWithin 2 (fun x' ↦ f (x', p.2)) (Icc a b) p.1)
        (Icc a b ×ˢ Icc c d) := by
  have hIJ := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hcd)
  have hg1 := (hf.continuousOn_fderivWithin hIJ (by norm_num)).clm_apply
    (continuousOn_const (c := ((1, 0) : ℝ × ℝ)))
  have hg := hf.fderivWithin (m := 1) hIJ (by norm_num)
  have hg2 := ((hg.continuousOn_fderivWithin hIJ le_rfl).clm_apply
    (continuousOn_const (c := ((1, 0) : ℝ × ℝ)))).clm_apply
    (continuousOn_const (c := ((1, 0) : ℝ × ℝ)))
  exact ⟨hg1.congr fun p hp ↦ (partial_derivs_eq_fderivWithin hab hcd hf hp.1 hp.2).1,
    hg2.congr fun p hp ↦ (partial_derivs_eq_fderivWithin hab hcd hf hp.1 hp.2).2⟩

private lemma existsUnique_isMinOn_fst {a b c d y : ℝ} {f : ℝ × ℝ → ℝ}
    (hab : a < b) (hf : ContDiffOn ℝ 2 f (Icc a b ×ˢ Icc c d))
    (hx : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d,
      derivWithin (fun x' ↦ f (x', y)) (Icc a b) x = 0 →
        0 < iteratedDerivWithin 2 (fun x' ↦ f (x', y)) (Icc a b) x)
    (hy : y ∈ Icc c d) :
    ∃! xStar : ℝ, xStar ∈ Icc a b ∧ IsMinOn (fun x' ↦ f (x', y)) (Icc a b) xStar := by
  have hslice := slice_fst_contDiffOn hf hy
  obtain ⟨x₁, hx₁, hx₁_min⟩ :=
    isCompact_Icc.exists_isMinOn (Icc_nonempty_of_lt hab) hslice.continuousOn
  have hno_lt : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
      IsMinOn (fun x' ↦ f (x', y)) (Icc a b) u →
      IsMinOn (fun x' ↦ f (x', y)) (Icc a b) v → ¬ u < v := by
    intro u hu v hv hu_min hv_min huv
    have heq : f (u, y) = f (v, y) := le_antisymm (hu_min hv) (hv_min hu)
    have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1 hv.2
    obtain ⟨x₀, hx₀_mem, hx₀_zero⟩ := exists_hasDerivAt_eq_zero huv
      (hslice.continuousOn.mono hsub) heq
      fun t ht ↦ hasDerivAt_Ioo_of_contDiffOn hslice ⟨lt_of_le_of_lt hu.1 ht.1,
        lt_of_lt_of_le ht.2 hv.2⟩
    have hx₀_ab : x₀ ∈ Icc a b := hsub (Ioo_subset_Icc_self hx₀_mem)
    have hmin₀ := isMinOn_of_derivWithin_eq_zero hab hslice (fun x hxa ↦ hx x hxa y hy)
      hx₀_ab hx₀_zero
    have heq₀ : f (x₀, y) = f (u, y) := le_antisymm (hmin₀ hu) (hu_min hx₀_ab)
    have hsub2 : Icc u x₀ ⊆ Icc a b := Icc_subset_Icc hu.1 hx₀_ab.2
    obtain ⟨c, hc_mem, hc0⟩ := exists_hasDerivAt_eq_zero hx₀_mem.1
      (hslice.continuousOn.mono hsub2) heq₀.symm
      fun t ht ↦ hasDerivAt_Ioo_of_contDiffOn hslice ⟨lt_of_le_of_lt hu.1 ht.1,
        lt_of_lt_of_le ht.2 hx₀_ab.2⟩
    have huniq := derivWithin_unique_zero_of_second_deriv_pos hab hslice
      (fun x hxa ↦ hx x hxa y hy)
    linarith [hc_mem.2, huniq c (hsub2 (Ioo_subset_Icc_self hc_mem)) x₀ hx₀_ab hc0 hx₀_zero]
  refine ⟨x₁, ⟨hx₁, hx₁_min⟩, fun x₂ ⟨hx₂, hx₂_min⟩ ↦ ?_⟩
  rcases lt_trichotomy x₂ x₁ with h21 | rfl | h12
  · exact False.elim (hno_lt x₂ hx₂ x₁ hx₁ hx₂_min hx₁_min h21)
  · rfl
  · exact False.elim (hno_lt x₁ hx₁ x₂ hx₂ hx₁_min hx₂_min h12)

private lemma continuousOn_xStar_fst {a b c d : ℝ} {f : ℝ × ℝ → ℝ} {xStar : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b ×ˢ Icc c d))
    (hxStar_spec : ∀ y ∈ Icc c d,
      xStar y ∈ Icc a b ∧ IsMinOn (fun x' ↦ f (x', y)) (Icc a b) (xStar y))
    (hxStar_uniq : ∀ y ∈ Icc c d, ∀ x' ∈ Icc a b, IsMinOn (fun t ↦ f (t, y)) (Icc a b) x' →
      x' = xStar y) :
    ContinuousOn xStar (Icc c d) := by
  intro y₀ hy₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set K : Set ℝ := Icc a b \ Ioo (xStar y₀ - ε) (xStar y₀ + ε)
  by_cases hKne : K.Nonempty
  · have hslice₀ : ContinuousOn (fun x' ↦ f (x', y₀)) K :=
      hf.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ hx' ↦ ⟨hx'.1, hy₀⟩
    obtain ⟨xK, hxK, hxK_min⟩ := (isCompact_Icc.diff isOpen_Ioo).exists_isMinOn hKne hslice₀
    have hδ_pos : 0 < f (xK, y₀) - f (xStar y₀, y₀) := by
      refine lt_of_le_of_ne (sub_nonneg.2 ((hxStar_spec y₀ hy₀).2 hxK.1)) ?_
      intro heq
      have hxK_eq := hxStar_uniq y₀ hy₀ xK hxK.1 fun t ht ↦ by
        have hle : f (xStar y₀, y₀) ≤ f (t, y₀) := (hxStar_spec y₀ hy₀).2 ht
        change f (xK, y₀) ≤ f (t, y₀)
        linarith
      rw [hxK_eq] at hxK
      exact hxK.2 ⟨by linarith, by linarith⟩
    set δ : ℝ := f (xK, y₀) - f (xStar y₀, y₀)
    obtain ⟨r, hr, hball⟩ := (Metric.uniformContinuousOn_iff.1
      ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hf.continuousOn))
      (δ / 3) (by positivity)
    refine ⟨r, hr, fun y hy hydist ↦ ?_⟩
    have hf1 : dist (f (xStar y₀, y)) (f (xStar y₀, y₀)) < δ / 3 :=
      hball (xStar y₀, y) ⟨(hxStar_spec y₀ hy₀).1, hy⟩
        (xStar y₀, y₀) ⟨(hxStar_spec y₀ hy₀).1, hy₀⟩
        (by rw [Prod.dist_eq, dist_self]; exact max_lt hr hydist)
    have hlt_K : ∀ x' ∈ K, f (xStar y₀, y) < f (x', y) := fun x' hx' ↦ by
      have hf2 := hball (x', y) ⟨hx'.1, hy⟩ (x', y₀) ⟨hx'.1, hy₀⟩
        (by rw [Prod.dist_eq, dist_self]; exact max_lt hr hydist)
      rw [Real.dist_eq, abs_lt] at hf1 hf2
      have hxK_le : f (xK, y₀) ≤ f (x', y₀) := hxK_min hx'
      have hδ_eq : δ = f (xK, y₀) - f (xStar y₀, y₀) := rfl
      linarith
    have hnotK : xStar y ∉ K := fun hxK_mem ↦ by
      have hle : f (xStar y, y) ≤ f (xStar y₀, y) := (hxStar_spec y hy).2 (hxStar_spec y₀ hy₀).1
      linarith [hlt_K (xStar y) hxK_mem]
    have hx_nb : xStar y ∈ Ioo (xStar y₀ - ε) (xStar y₀ + ε) := by
      by_contra hnot; exact hnotK ⟨(hxStar_spec y hy).1, hnot⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hx_nb.1], by linarith [hx_nb.2]⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    refine ⟨1, one_pos, fun y hy _ ↦ ?_⟩
    have hx_nb : xStar y ∈ Ioo (xStar y₀ - ε) (xStar y₀ + ε) := by
      by_contra hnot
      have : xStar y ∈ K := ⟨(hxStar_spec y hy).1, hnot⟩
      rw [hKne] at this
      exact this
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hx_nb.1], by linarith [hx_nb.2]⟩

private lemma exists_eta_near_zero_set {I J : Set ℝ} {fx : ℝ × ℝ → ℝ} {Z : Set (ℝ × ℝ)}
    (hIJ : IsCompact (I ×ˢ J)) (hcont_fx : ContinuousOn fx (I ×ˢ J))
    (hZ_sub : Z = {p ∈ I ×ˢ J | fx p = 0}) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ p ∈ I ×ˢ J, |fx p| < η → ∃ z ∈ Z, dist p z < δ := by
  set K_far : Set (ℝ × ℝ) := (I ×ˢ J) ∩ ⋂ z ∈ Z, {p : ℝ × ℝ | δ ≤ dist p z}
  have hclosed_ball : IsClosed (⋂ z ∈ Z, {p : ℝ × ℝ | δ ≤ dist p z}) :=
    isClosed_biInter fun _ _ ↦ isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hK_far_compact : IsCompact K_far :=
    hIJ.of_isClosed_subset (hIJ.isClosed.inter hclosed_ball) inter_subset_left
  by_cases hKne : K_far.Nonempty
  · obtain ⟨pMin, hpMin, hpMin_is⟩ :=
      hK_far_compact.exists_isMinOn hKne (hcont_fx.abs.mono inter_subset_left)
    have hne0 : fx pMin ≠ 0 := fun h0 ↦ by
      have hpZ : pMin ∈ Z := by rw [hZ_sub]; exact ⟨hpMin.1, h0⟩
      have hle : δ ≤ dist pMin pMin := mem_iInter₂.1 hpMin.2 pMin hpZ
      rw [dist_self] at hle
      linarith
    refine ⟨|fx pMin|, abs_pos.2 hne0, fun p hp hlt ↦ ?_⟩
    by_contra! hnot
    have hp_far : p ∈ K_far := ⟨hp, mem_iInter₂.2 hnot⟩
    have hle : |fx pMin| ≤ |fx p| := hpMin_is hp_far
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    refine ⟨1, one_pos, fun p hp _ ↦ ?_⟩
    by_contra! hnot
    have hp_far : p ∈ K_far := ⟨hp, mem_iInter₂.2 hnot⟩
    rw [hKne] at hp_far
    exact hp_far

private lemma uniform_fst_pl_of_nonempty_zero_set {a b c d : ℝ} {f : ℝ × ℝ → ℝ}
    (hab : a < b) (hcd : c < d) (hf : ContDiffOn ℝ 2 f (Icc a b ×ˢ Icc c d))
    (hx : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d,
      derivWithin (fun x' ↦ f (x', y)) (Icc a b) x = 0 →
        0 < iteratedDerivWithin 2 (fun x' ↦ f (x', y)) (Icc a b) x)
    (hcont_fx : ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun x' ↦ f (x', p.2)) (Icc a b) p.1)
      (Icc a b ×ˢ Icc c d))
    (hcont_fxx : ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDerivWithin 2 (fun x' ↦ f (x', p.2)) (Icc a b) p.1)
      (Icc a b ×ˢ Icc c d))
    (xStar : ℝ → ℝ)
    (hxStar_spec : ∀ y ∈ Icc c d,
      xStar y ∈ Icc a b ∧ IsMinOn (fun x' ↦ f (x', y)) (Icc a b) (xStar y))
    (hxStar_uniq : ∀ y ∈ Icc c d, ∀ x' ∈ Icc a b, IsMinOn (fun t ↦ f (t, y)) (Icc a b) x' →
      x' = xStar y)
    (hcont_xStar : ContinuousOn xStar (Icc c d))
    (hZne : ({p ∈ Icc a b ×ˢ Icc c d |
      derivWithin (fun x' ↦ f (x', p.2)) (Icc a b) p.1 = 0}).Nonempty) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Icc c d, ∀ x ∈ Icc a b,
      f (x, y) - f (xStar y, y) ≤ C * (derivWithin (fun x' ↦ f (x', y)) (Icc a b) x) ^ 2 := by
  let fx : ℝ × ℝ → ℝ := fun p ↦ derivWithin (fun x' ↦ f (x', p.2)) (Icc a b) p.1
  let fxx : ℝ × ℝ → ℝ := fun p ↦ iteratedDerivWithin 2 (fun x' ↦ f (x', p.2)) (Icc a b) p.1
  let Z : Set (ℝ × ℝ) := {p ∈ Icc a b ×ˢ Icc c d | fx p = 0}
  have hIJ_compact : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
  have hZ_compact : IsCompact Z := hIJ_compact.of_isClosed_subset
    (hcont_fx.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) isClosed_singleton)
    fun _ hp ↦ hp.1
  obtain ⟨zMin, hzMin, hzMin_is⟩ :=
    hZ_compact.exists_isMinOn hZne (hcont_fxx.mono fun _ hp ↦ hp.1)
  set c₀ : ℝ := fxx zMin / 2
  have hc₀ : 0 < c₀ := div_pos (hx zMin.1 hzMin.1.1 zMin.2 hzMin.1.2 hzMin.2) two_pos
  obtain ⟨δ₁, hδ₁, hball_fxx⟩ := (Metric.uniformContinuousOn_iff.1
    (hIJ_compact.uniformContinuousOn_of_continuous hcont_fxx)) c₀ hc₀
  obtain ⟨δ₂, hδ₂, hball_xStar⟩ := (Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hcont_xStar)) δ₁ hδ₁
  obtain ⟨η, hη, hnear_Z⟩ :=
    exists_eta_near_zero_set hIJ_compact hcont_fx rfl (lt_min hδ₁ hδ₂)
  obtain ⟨pMax2, _, hpMax2⟩ := hIJ_compact.exists_isMaxOn
    ((Icc_nonempty_of_lt hab).prod (Icc_nonempty_of_lt hcd)) hcont_fxx
  set M₂ : ℝ := fxx pMax2
  set C₁ : ℝ := max (1 / (2 * c₀)) (M₂ / (2 * c₀ ^ 2))
  have hC₁ : 0 ≤ C₁ := le_trans (by positivity) (le_max_left _ _)
  obtain ⟨pMax0, _, hpMax0⟩ := hIJ_compact.exists_isMaxOn
    ((Icc_nonempty_of_lt hab).prod (Icc_nonempty_of_lt hcd)) hf.continuousOn
  obtain ⟨pMin0, _, hpMin0⟩ := hIJ_compact.exists_isMinOn
    ((Icc_nonempty_of_lt hab).prod (Icc_nonempty_of_lt hcd)) hf.continuousOn
  set M₀ : ℝ := max 0 (f pMax0 - f pMin0)
  set C₂ : ℝ := M₀ / η ^ 2
  have hC₂ : 0 ≤ C₂ := div_nonneg (le_max_left _ _) (sq_nonneg _)
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun y hy x hx_mem ↦ ?_⟩
  by_cases hfx_lt : |fx (x, y)| < η
  · obtain ⟨⟨x', y'⟩, hz, hdist⟩ := hnear_Z (x, y) ⟨hx_mem, hy⟩ hfx_lt
    have hx'_eq : x' = xStar y' := hxStar_uniq y' hz.1.2 x' hz.1.1
      (isMinOn_of_derivWithin_eq_zero hab (slice_fst_contDiffOn hf hz.1.2)
        (fun t ht ↦ hx t ht y' hz.1.2) hz.1.1 hz.2)
    rw [Prod.dist_eq, max_lt_iff] at hdist
    have hdx' : dist x x' < δ₁ := hdist.1.trans_le (min_le_left _ _)
    have hdy' : dist y y' < δ₁ := hdist.2.trans_le (min_le_left _ _)
    have hdxStar : dist (xStar y) x' < δ₁ := by
      rw [hx'_eq]; exact hball_xStar y hy y' hz.1.2 (hdist.2.trans_le (min_le_right _ _))
    have hlow : ∀ ξ ∈ uIoo (xStar y) x,
        c₀ ≤ iteratedDerivWithin 2 (fun x'' ↦ f (x'', y)) (Icc a b) ξ := fun ξ hξ ↦ by
      have hξ_I := uIcc_subset_Icc (hxStar_spec y hy).1 hx_mem (Ioo_subset_Icc_self hξ)
      rw [Real.dist_eq, abs_lt] at hdx' hdxStar
      have hlo : x' - δ₁ < min (xStar y) x := lt_min (by linarith) (by linarith)
      have hhi : max (xStar y) x < x' + δ₁ := max_lt (by linarith) (by linarith)
      have hdist_ξ : dist (ξ, y) (x', y') < δ₁ := by
        rw [Prod.dist_eq]
        exact max_lt (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩)
          hdy'
      have hfxx_diff := hball_fxx (ξ, y) ⟨hξ_I, hy⟩ (x', y') hz.1 hdist_ξ
      rw [Real.dist_eq, abs_lt] at hfxx_diff
      have hmin_z : fxx zMin ≤ fxx (x', y') := hzMin_is hz
      dsimp [c₀, fxx] at hfxx_diff hmin_z ⊢
      linarith
    have hupp : ∀ ξ ∈ uIoo (xStar y) x,
        iteratedDerivWithin 2 (fun x'' ↦ f (x'', y)) (Icc a b) ξ ≤ M₂ := fun ξ hξ ↦ by
      have hmax : fxx (ξ, y) ≤ fxx pMax2 :=
        hpMax2 ⟨uIcc_subset_Icc (hxStar_spec y hy).1 hx_mem (Ioo_subset_Icc_self hξ), hy⟩
      exact hmax
    have hbound := quadratic_pl_bound_on_uIcc hab (slice_fst_contDiffOn hf hy)
      (hxStar_spec y hy).1 (hxStar_spec y hy).2 hx_mem hc₀ hlow hupp
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · push Not at hfx_lt
    have hgap : f (x, y) - f (xStar y, y) ≤ M₀ := by
      have h1 : f (x, y) ≤ f pMax0 := hpMax0 ⟨hx_mem, hy⟩
      have h2 : f pMin0 ≤ f (xStar y, y) := hpMin0 ⟨(hxStar_spec y hy).1, hy⟩
      exact (by linarith : f (x, y) - f (xStar y, y) ≤ f pMax0 - f pMin0).trans
        (le_max_right _ _)
    have hsq_ge : η ^ 2 ≤ (fx (x, y)) ^ 2 := by
      calc η ^ 2 ≤ |fx (x, y)| ^ 2 := pow_le_pow_left₀ hη.le hfx_lt 2
        _ = (fx (x, y)) ^ 2 := sq_abs _
    calc f (x, y) - f (xStar y, y) ≤ M₀ := hgap
      _ = C₂ * η ^ 2 := (div_mul_cancel₀ _ (sq_pos_of_pos hη).ne').symm
      _ ≤ C₂ * (fx (x, y)) ^ 2 := mul_le_mul_of_nonneg_left hsq_ge hC₂
      _ ≤ max C₁ C₂ * (fx (x, y)) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

private lemma exists_uniform_fst_pl_of_second_partial {a b c d : ℝ} {f : ℝ × ℝ → ℝ}
    (hab : a < b) (hcd : c < d) (hf : ContDiffOn ℝ 2 f (Icc a b ×ˢ Icc c d))
    (hx : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d,
      derivWithin (fun x' ↦ f (x', y)) (Icc a b) x = 0 →
        0 < iteratedDerivWithin 2 (fun x' ↦ f (x', y)) (Icc a b) x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Icc c d, SatisfiesPLOn (fun x' ↦ f (x', y)) (Icc a b) C := by
  classical
  obtain ⟨hcont_fx, hcont_fxx⟩ := continuousOn_partial_derivs_Icc_prod hab hcd hf
  have hIJ_compact : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
  let xStar : ℝ → ℝ := fun y ↦
    if hy : y ∈ Icc c d then (existsUnique_isMinOn_fst hab hf hx hy).choose else a
  have hxStar_spec : ∀ y ∈ Icc c d,
      xStar y ∈ Icc a b ∧ IsMinOn (fun x' ↦ f (x', y)) (Icc a b) (xStar y) := fun y hy ↦ by
    dsimp only [xStar]
    split_ifs
    exact (existsUnique_isMinOn_fst hab hf hx hy).choose_spec.1
  have hxStar_uniq : ∀ y ∈ Icc c d, ∀ x' ∈ Icc a b, IsMinOn (fun t ↦ f (t, y)) (Icc a b) x' →
      x' = xStar y := fun y hy x' hx' hmin' ↦ by
    dsimp only [xStar]
    split_ifs
    exact (existsUnique_isMinOn_fst hab hf hx hy).choose_spec.2 x' ⟨hx', hmin'⟩
  have hcont_xStar := continuousOn_xStar_fst hf hxStar_spec hxStar_uniq
  have hinf_eq : ∀ y ∈ Icc c d,
      sInf ((fun x' ↦ f (x', y)) '' Icc a b) = f (xStar y, y) := fun y hy ↦ by
    have hbdd := isCompact_Icc.bddBelow_image (slice_fst_contDiffOn hf hy).continuousOn
    exact le_antisymm (csInf_le hbdd (mem_image_of_mem _ (hxStar_spec y hy).1))
      (le_csInf ((Icc_nonempty_of_lt hab).image _)
        (by rintro _ ⟨x', _, rfl⟩; exact (hxStar_spec y hy).2 ‹_›))
  by_cases hZne : ({p ∈ Icc a b ×ˢ Icc c d |
      derivWithin (fun x' ↦ f (x', p.2)) (Icc a b) p.1 = 0}).Nonempty
  · obtain ⟨C, hC, hpl⟩ := uniform_fst_pl_of_nonempty_zero_set hab hcd hf hx hcont_fx hcont_fxx
      xStar hxStar_spec hxStar_uniq hcont_xStar hZne
    exact ⟨C, hC, fun y hy x hx_mem ↦ by rw [hinf_eq y hy]; exact hpl y hy x hx_mem⟩
  · have hfx_ne : ∀ p ∈ Icc a b ×ˢ Icc c d,
        derivWithin (fun x' ↦ f (x', p.2)) (Icc a b) p.1 ≠ 0 := fun p hp h0 ↦
      hZne ⟨p, hp, h0⟩
    obtain ⟨pMin, _, hpMin_is⟩ := hIJ_compact.exists_isMinOn
      ((Icc_nonempty_of_lt hab).prod (Icc_nonempty_of_lt hcd)) hf.continuousOn
    obtain ⟨C, hC, hpl⟩ := exists_pl_on_compact_of_ne_zero hIJ_compact Subset.rfl hIJ_compact
      hf.continuousOn (fun p hp ↦ hpMin_is hp) hcont_fx hfx_ne
    refine ⟨C, hC, fun y hy x hx_mem ↦ ?_⟩
    have hle_inf : f pMin ≤ sInf ((fun x' ↦ f (x', y)) '' Icc a b) :=
      le_csInf ((Icc_nonempty_of_lt hab).image _)
        fun _ ⟨x', hx', hfx'⟩ ↦ hfx' ▸ hpMin_is ⟨hx', hy⟩
    linarith [hpl (x, y) ⟨hx_mem, hy⟩]

open scoped Pointwise in
/-- **2D $C^2$ two-sided PL criterion:** if `a < b`, `c < d`, `f : ℝ × ℝ → ℝ` is $C^2$ on
`Icc a b ×ˢ Icc c d`, every `x`-critical point in `Icc a b ×ˢ Icc c d` has positive second
`x`-partial derivative, and every `y`-critical point has negative second `y`-partial derivative,
then `f` satisfies `SatisfiesTwoSidedPLOn f (Icc a b) (Icc c d) C` for some `C ≥ 0`. -/
theorem exists_satisfiesTwoSidedPLOn_of_second_partial {a b c d : ℝ} {f : ℝ × ℝ → ℝ}
    (hab : a < b) (hcd : c < d) (hf : ContDiffOn ℝ 2 f (Icc a b ×ˢ Icc c d))
    (hx : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d,
      derivWithin (fun x' ↦ f (x', y)) (Icc a b) x = 0 →
        0 < iteratedDerivWithin 2 (fun x' ↦ f (x', y)) (Icc a b) x)
    (hy : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d,
      derivWithin (fun y' ↦ f (x, y')) (Icc c d) y = 0 →
        iteratedDerivWithin 2 (fun y' ↦ f (x, y')) (Icc c d) y < 0) :
    ∃ C : ℝ, 0 ≤ C ∧ SatisfiesTwoSidedPLOn f (Icc a b) (Icc c d) C := by
  obtain ⟨C₁, hC₁, hpl₁⟩ := exists_uniform_fst_pl_of_second_partial hab hcd hf hx
  set g : ℝ × ℝ → ℝ := fun q ↦ -f (q.2, q.1)
  have hg : ContDiffOn ℝ 2 g (Icc c d ×ˢ Icc a b) :=
    (hf.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
      fun q (hq : q ∈ Icc c d ×ˢ Icc a b) ↦ ⟨hq.2, hq.1⟩).neg
  have hg_crit : ∀ y' ∈ Icc c d, ∀ x' ∈ Icc a b,
      derivWithin (fun s ↦ g (s, x')) (Icc c d) y' = 0 →
        0 < iteratedDerivWithin 2 (fun s ↦ g (s, x')) (Icc c d) y' := by
    intro y' hy' x' hx' hdg
    have hneg_d : derivWithin (fun s ↦ g (s, x')) (Icc c d) y' =
        -derivWithin (fun s ↦ f (x', s)) (Icc c d) y' := by
      simp only [g]; exact derivWithin.fun_neg
    have hneg_dd : iteratedDerivWithin 2 (fun s ↦ g (s, x')) (Icc c d) y' =
        -iteratedDerivWithin 2 (fun s ↦ f (x', s)) (Icc c d) y' := by
      have heq : EqOn (derivWithin (fun s ↦ -f (x', s)) (Icc c d))
          (fun s ↦ -derivWithin (fun t ↦ f (x', t)) (Icc c d) s) (Icc c d) :=
        fun _ _ ↦ derivWithin.fun_neg
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one,
        iteratedDerivWithin_succ, iteratedDerivWithin_one]
      dsimp only [g]
      rw [derivWithin_congr heq (heq hy'), derivWithin.fun_neg]
    rw [hneg_d, neg_eq_zero] at hdg
    rw [hneg_dd, neg_pos]
    exact hy x' hx' y' hy' hdg
  obtain ⟨C₂, _, hpl₂⟩ := exists_uniform_fst_pl_of_second_partial hcd hab hg hg_crit
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun x hx' y hy' ↦ ⟨?_, ?_⟩⟩
  · exact ((hpl₁ y hy').mono_const (le_max_left _ _)).le_mul_sq hx'
  · have h2 := (hpl₂ x hx').le_mul_sq hy'
    have himg : (fun y' ↦ -f (x, y')) '' Icc c d = -((fun y' ↦ f (x, y')) '' Icc c d) := by
      ext z
      simp only [mem_image, Set.mem_neg]
      exact ⟨fun ⟨y', hy', h⟩ ↦ ⟨y', hy', by linarith⟩,
        fun ⟨y', hy', h⟩ ↦ ⟨y', hy', by linarith⟩⟩
    dsimp only [g] at h2
    rw [himg, Real.sInf_neg, derivWithin.fun_neg, neg_sq] at h2
    have h2' : sSup ((fun y' ↦ f (x, y')) '' Icc c d) - f (x, y) ≤
        C₂ * (derivWithin (fun y' ↦ f (x, y')) (Icc c d) y) ^ 2 := by linarith
    exact h2'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

/-- **2D global $C^2$ two-sided PL criterion:** specialization of
`PaperLib.Optimization.exists_satisfiesTwoSidedPLOn_of_second_partial` for globally
`ContDiff ℝ 2` functions using ordinary `deriv` and `iteratedDeriv 2`. -/
theorem exists_satisfiesTwoSidedPLOn_of_contDiff {a b c d : ℝ} {f : ℝ × ℝ → ℝ}
    (hab : a < b) (hcd : c < d) (hf : ContDiff ℝ 2 f)
    (hx : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d,
      deriv (fun x' ↦ f (x', y)) x = 0 → 0 < iteratedDeriv 2 (fun x' ↦ f (x', y)) x)
    (hy : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d,
      deriv (fun y' ↦ f (x, y')) y = 0 → iteratedDeriv 2 (fun y' ↦ f (x, y')) y < 0) :
    ∃ C : ℝ, 0 ≤ C ∧ SatisfiesTwoSidedPLOn f (Icc a b) (Icc c d) C := by
  refine exists_satisfiesTwoSidedPLOn_of_second_partial hab hcd hf.contDiffOn ?_ ?_
  · intro x hx_ab y hy_cd hdx
    have hfx : ContDiff ℝ 2 (fun x' ↦ f (x', y)) := hf.comp (contDiff_prodMk_left y)
    have hdx_eq := derivWithin_Icc_eq_deriv hab (hfx.differentiable (by norm_num) x) hx_ab
    have hdd_eq := iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) (n := 2)
      hfx.contDiffAt hx_ab
    rw [hdd_eq]
    exact hx x hx_ab y hy_cd (by rwa [← hdx_eq])
  · intro x hx_ab y hy_cd hdy
    have hfy : ContDiff ℝ 2 (fun y' ↦ f (x, y')) := hf.comp (contDiff_prodMk_right x)
    have hdy_eq := derivWithin_Icc_eq_deriv hcd (hfy.differentiable (by norm_num) y) hy_cd
    have hdd_eq := iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hcd) (n := 2)
      hfy.contDiffAt hy_cd
    rw [hdd_eq]
    exact hy x hx_ab y hy_cd (by rwa [← hdy_eq])

end TwoDimCriterion

/-! ### Active and sharpness witnesses -/

section Witnesses

/-- **Active quadratic 1D PL witness:** `x ↦ x ^ 2` satisfies `SatisfiesPLOn` on every compact
interval `Icc a b` (`a < b`) with constant `1 / 4`. -/
theorem satisfiesPLOn_sq_Icc {a b : ℝ} (hab : a < b) :
    SatisfiesPLOn (fun x : ℝ ↦ x ^ 2) (Icc a b) (1 / 4) := by
  intro x hx
  have hinf : 0 ≤ sInf ((fun t : ℝ ↦ t ^ 2) '' Icc a b) :=
    le_csInf ((Icc_nonempty_of_lt hab).image _) (by rintro _ ⟨t, _, rfl⟩; exact sq_nonneg t)
  have hder : derivWithin (fun t : ℝ ↦ t ^ 2) (Icc a b) x = 2 * x := by
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab x hx)
  rw [hder]
  linarith [show x ^ 2 = 1 / 4 * (2 * x) ^ 2 by ring]

/-- **Vacuous-critical-point 1D PL witness:** `id` has identically zero second derivative yet
satisfies `SatisfiesPLOn id (Icc a b) (b - a)` for all `a < b` because `derivWithin id` never
vanishes. -/
theorem satisfiesPLOn_id_Icc {a b : ℝ} (hab : a < b) :
    SatisfiesPLOn id (Icc a b) (b - a) := by
  intro x hx
  have hinf : sInf (id '' Icc a b) = a := by rw [image_id]; exact csInf_Icc hab.le
  have hder : derivWithin id (Icc a b) x = 1 :=
    (hasDerivAt_id x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab x hx)
  rw [hinf, hder, id_eq, one_pow, mul_one]
  exact sub_le_sub_right hx.2 a

/-- **Sharpness counterexample for degenerate critical point (`x ^ 4`):** whenever `a < 0 < b`,
no constant `C` satisfies `SatisfiesPLOn (fun x ↦ x ^ 4) (Icc a b) C`. -/
theorem not_exists_satisfiesPLOn_pow_four {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    ¬ ∃ C : ℝ, SatisfiesPLOn (fun x : ℝ ↦ x ^ 4) (Icc a b) C := by
  rintro ⟨C, hpl⟩
  have hab : a < b := ha.trans hb
  have hf : ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 4) := by fun_prop
  have hnc : ∃ x ∈ Icc a b, ∃ y ∈ Icc a b, x ^ 4 ≠ y ^ 4 := by
    refine ⟨0, ⟨ha.le, hb.le⟩, b, right_mem_Icc.2 hab.le, ?_⟩
    have hb4 : 0 < b ^ 4 := pow_pos hb 4
    linarith [show (0 : ℝ) ^ 4 = 0 by norm_num]
  have hd0 : derivWithin (fun x : ℝ ↦ x ^ 4) (Icc a b) 0 = 0 := by
    rw [derivWithin_Icc_eq_deriv hab (hf.differentiable (by norm_num) 0) ⟨ha.le, hb.le⟩]
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * (0 : ℝ) ^ 3) 0 := hasDerivAt_pow 4 0
    simp [hd.deriv]
  have hdd0 : iteratedDerivWithin 2 (fun x : ℝ ↦ x ^ 4) (Icc a b) 0 = 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) (n := 2) hf.contDiffAt
      ⟨ha.le, hb.le⟩, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have hfun : deriv (fun x : ℝ ↦ x ^ 4) = fun x : ℝ ↦ 4 * x ^ 3 := by
      ext t; simp [(hasDerivAt_pow 4 t).deriv]
    rw [hfun]
    simp [((hasDerivAt_pow 3 (0 : ℝ)).const_mul 4).deriv]
  have hpos := iteratedDerivWithin_two_pos_of_satisfiesPLOn hab hf.contDiffOn hnc hpl
    ⟨ha.le, hb.le⟩ hd0
  linarith

/-- **Active coupled two-sided PL saddle witness:** `f (x, y) = x ^ 2 / 2 + x * y - y ^ 2 / 2`
satisfies `SatisfiesTwoSidedPLOn` on `[-1, 1] × [-1, 1]` with exact constant `1 / 2`. -/
private theorem satisfiesTwoSidedPLOn_saddle_witness :
    SatisfiesTwoSidedPLOn (fun p : ℝ × ℝ ↦ p.1 ^ 2 / 2 + p.1 * p.2 - p.2 ^ 2 / 2)
      (Icc (-1) 1) (Icc (-1) 1) (1 / 2) := by
  have h11 : (-1 : ℝ) < 1 := by norm_num
  intro x hx y hy
  have hinf : -y ^ 2 ≤ sInf ((fun x' : ℝ ↦ x' ^ 2 / 2 + x' * y - y ^ 2 / 2) '' Icc (-1) 1) :=
    le_csInf ((Icc_nonempty_of_lt h11).image _)
      (by rintro _ ⟨x', _, rfl⟩; nlinarith [sq_nonneg (x' + y)])
  have hsup : sSup ((fun y' : ℝ ↦ x ^ 2 / 2 + x * y' - y' ^ 2 / 2) '' Icc (-1) 1) ≤ x ^ 2 :=
    csSup_le ((Icc_nonempty_of_lt h11).image _)
      (by rintro _ ⟨y', _, rfl⟩; nlinarith [sq_nonneg (x - y')])
  have hdx : derivWithin (fun x' : ℝ ↦ x' ^ 2 / 2 + x' * y - y ^ 2 / 2) (Icc (-1) 1) x =
      x + y := by
    have hd : HasDerivAt (fun x' : ℝ ↦ x' ^ 2 / 2 + x' * y - y ^ 2 / 2) (x + y) x :=
      ((((hasDerivAt_pow 2 x).div_const 2).add ((hasDerivAt_id x).mul_const y)).sub_const
        (y ^ 2 / 2)).congr_deriv (by norm_num)
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc h11 x hx)
  have hdy : derivWithin (fun y' : ℝ ↦ x ^ 2 / 2 + x * y' - y' ^ 2 / 2) (Icc (-1) 1) y =
      x - y := by
    have hd : HasDerivAt (fun y' : ℝ ↦ x ^ 2 / 2 + x * y' - y' ^ 2 / 2) (x - y) y :=
      ((((hasDerivAt_const y (x ^ 2 / 2)).add ((hasDerivAt_id y).const_mul x)).sub
        ((hasDerivAt_pow 2 y).div_const 2))).congr_deriv (by norm_num)
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc h11 y hy)
  rw [hdx, hdy]
  exact ⟨by linarith [show x ^ 2 / 2 + x * y - y ^ 2 / 2 - (-y ^ 2) = 1 / 2 * (x + y) ^ 2 by ring],
    by linarith [show x ^ 2 - (x ^ 2 / 2 + x * y - y ^ 2 / 2) = 1 / 2 * (x - y) ^ 2 by ring]⟩

/-- **Sharpness counterexample for quartic saddle `(x, y) ↦ x ^ 4 - y ^ 4`:** whenever
`a < 0 < b` and `c ≤ d`, no constant `C` satisfies `SatisfiesTwoSidedPLOn` on
`Icc a b ×ˢ Icc c d`. -/
theorem not_exists_satisfiesTwoSidedPLOn_quartic {a b c d : ℝ}
    (ha : a < 0) (hb : 0 < b) (hcd : c ≤ d) :
    ¬ ∃ C : ℝ, SatisfiesTwoSidedPLOn (fun p : ℝ × ℝ ↦ p.1 ^ 4 - p.2 ^ 4)
      (Icc a b) (Icc c d) C := by
  rintro ⟨C, h2pl⟩
  have h1 := h2pl.pl_fst (left_mem_Icc.2 hcd)
  apply not_exists_satisfiesPLOn_pow_four ha hb
  refine ⟨C, fun x hx ↦ ?_⟩
  have hx1 := h1.le_mul_sq hx
  have hbdd : BddBelow ((fun x' : ℝ ↦ x' ^ 4) '' Icc a b) :=
    ⟨0, by rintro _ ⟨t, _, rfl⟩; positivity⟩
  have hbdd_sub : BddBelow ((fun x' : ℝ ↦ x' ^ 4 - c ^ 4) '' Icc a b) :=
    ⟨-c ^ 4, by rintro _ ⟨s, _, rfl⟩; nlinarith [sq_nonneg (s ^ 2)]⟩
  have hinf : sInf ((fun x' : ℝ ↦ x' ^ 4 - c ^ 4) '' Icc a b) =
      sInf ((fun x' : ℝ ↦ x' ^ 4) '' Icc a b) - c ^ 4 := by
    refine le_antisymm ?_ ?_
    · rw [le_sub_iff_add_le]
      refine le_csInf ((Icc_nonempty_of_lt (ha.trans hb)).image (fun x' : ℝ ↦ x' ^ 4)) ?_
      rintro _ ⟨t, ht, rfl⟩
      linarith [csInf_le hbdd_sub (mem_image_of_mem (fun x' : ℝ ↦ x' ^ 4 - c ^ 4) ht)]
    · refine le_csInf ((Icc_nonempty_of_lt (ha.trans hb)).image (fun x' : ℝ ↦ x' ^ 4 - c ^ 4)) ?_
      rintro _ ⟨t, ht, rfl⟩
      linarith [csInf_le hbdd (mem_image_of_mem (fun x' : ℝ ↦ x' ^ 4) ht)]
  have hder : derivWithin (fun x' : ℝ ↦ x' ^ 4 - c ^ 4) (Icc a b) x =
      derivWithin (fun x' : ℝ ↦ x' ^ 4) (Icc a b) x := by
    rw [show (fun x' : ℝ ↦ x' ^ 4 - c ^ 4) = (fun x' : ℝ ↦ -c ^ 4 + x' ^ 4) by ext; ring,
      derivWithin_const_add]
  rw [hinf, hder] at hx1
  linarith

end Witnesses

end PaperLib.Optimization
