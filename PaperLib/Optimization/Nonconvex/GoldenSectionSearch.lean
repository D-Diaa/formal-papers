/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Topology.Algebra.Order.Field

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Golden Section Search for Unimodal Optimization

This module formalizes Kiefer's golden section search (`Real.goldenRatio`) for maximizing a
unimodal real-valued function on a closed interval `[a, b]`:

1. **Golden interior probes and exact reuse identities**: `goldenLeft`, `goldenRight`, affine
   convex-combination representations, strict ordering `a < x_L < x_R < b`, exact `φ⁻¹` width
   contraction, and the single-evaluation reuse identities `goldenRight a (goldenRight a b) =
   goldenLeft a b` and `goldenLeft (goldenLeft a b) b = goldenRight a b`.
2. **Bracket iteration and termination**: `Bracket`, `leftSub`, `rightSub`, `stepMax`, `iterMax`,
   nestedness, exact geometric width `width / φ^n`, convergence `width → 0`, and finite
   termination under both absolute (`right - left < ε`) and relative
   (`(right - left) / right < ε`) stopping criteria.
3. **Strict unimodality and convergence to the maximizer**: `IsStrictlyUnimodalOn`, uniqueness of
   the maximizer on `[a, b]`, one-step and multi-step bracket containment of the mode `xstar`,
   quantitative `φ⁻ⁿ` error bounds, and convergence of endpoints and interior probes to `xstar`.
4. **Concrete witnesses**: quadratic unimodal convergence witness `x ↦ -(x - c) ^ 2` and a
   bimodal sharpness counterexample showing unimodality is required for bracket invariance.

## Main declarations

* `PaperLib.Optimization.GoldenSection.goldenLeft`,
  `PaperLib.Optimization.GoldenSection.goldenRight`,
  `PaperLib.Optimization.GoldenSection.goldenLeft_eq_add_div_sq`,
  `PaperLib.Optimization.GoldenSection.goldenRight_eq_add_div`,
  `PaperLib.Optimization.GoldenSection.goldenRight_goldenRight`,
  `PaperLib.Optimization.GoldenSection.goldenLeft_goldenLeft`.
* `PaperLib.Optimization.GoldenSection.Bracket`,
  `PaperLib.Optimization.GoldenSection.Bracket.stepMax`,
  `PaperLib.Optimization.GoldenSection.Bracket.iterMax`,
  `PaperLib.Optimization.GoldenSection.Bracket.width_iterMax`,
  `PaperLib.Optimization.GoldenSection.Bracket.tendsto_width_iterMax`,
  `PaperLib.Optimization.GoldenSection.Bracket.exists_width_lt`,
  `PaperLib.Optimization.GoldenSection.Bracket.exists_relWidth_lt`.
* `PaperLib.Optimization.GoldenSection.IsStrictlyUnimodalOn`,
  `PaperLib.Optimization.GoldenSection.isMaxOn_of_isStrictlyUnimodalOn`,
  `PaperLib.Optimization.GoldenSection.mem_Icc_stepMax_of_isStrictlyUnimodalOn`,
  `PaperLib.Optimization.GoldenSection.mem_Icc_iterMax_of_isStrictlyUnimodalOn`,
  `PaperLib.Optimization.GoldenSection.abs_sub_le_of_isStrictlyUnimodalOn`,
  `PaperLib.Optimization.GoldenSection.tendsto_leftProbe_iterMax_of_isStrictlyUnimodalOn`,
  `PaperLib.Optimization.GoldenSection.tendsto_rightProbe_iterMax_of_isStrictlyUnimodalOn`.
-/

public section

open Filter Topology
open scoped goldenRatio

namespace PaperLib.Optimization.GoldenSection

/-! ### Section 1: Golden Interior Probes and Exact Reuse Identities -/

section Probes

private lemma one_add_phi_eq_sq : (1 : ℝ) + φ = φ ^ 2 := by
  linarith [Real.goldenRatio_sq]

private lemma one_lt_phi : (1 : ℝ) < φ := Real.one_lt_goldenRatio

/-- Left golden interior probe `(b + φ * a) / (1 + φ)` of the interval `[a, b]`. -/
noncomputable def goldenLeft (a b : ℝ) : ℝ := (b + φ * a) / (1 + φ)

/-- Definitional unfolding of `PaperLib.Optimization.GoldenSection.goldenLeft`. -/
theorem goldenLeft_def (a b : ℝ) : goldenLeft a b = (b + φ * a) / (1 + φ) := by rfl

/-- Right golden interior probe `a + (b - goldenLeft a b)` of the interval `[a, b]`. -/
noncomputable def goldenRight (a b : ℝ) : ℝ := a + (b - goldenLeft a b)

/-- Definitional unfolding of `PaperLib.Optimization.GoldenSection.goldenRight`. -/
theorem goldenRight_def (a b : ℝ) : goldenRight a b = a + (b - goldenLeft a b) := by rfl

/-- Affine representation `goldenLeft a b = a + (b - a) / φ ^ 2`. -/
theorem goldenLeft_eq_add_div_sq (a b : ℝ) : goldenLeft a b = a + (b - a) / φ ^ 2 := by
  rw [goldenLeft_def, one_add_phi_eq_sq]
  have hsq : φ ^ 2 ≠ 0 := pow_ne_zero 2 Real.goldenRatio_ne_zero
  have hphi2 : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  apply mul_right_cancel₀ hsq
  rw [div_mul_cancel₀ _ hsq, add_mul, div_mul_cancel₀ _ hsq, hphi2]
  ring

/-- Affine representation `goldenLeft a b = b - (b - a) / φ`. -/
theorem goldenLeft_eq_sub_div (a b : ℝ) : goldenLeft a b = b - (b - a) / φ := by
  rw [goldenLeft_eq_add_div_sq]
  have hne : φ ≠ 0 := Real.goldenRatio_ne_zero
  have hsq : φ ^ 2 ≠ 0 := pow_ne_zero 2 hne
  have hphi2 : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  apply mul_right_cancel₀ hsq
  rw [add_mul, div_mul_cancel₀ _ hsq, sub_mul,
    show (b - a) / φ * φ ^ 2 = (b - a) * φ by rw [sq, ← mul_assoc, div_mul_cancel₀ _ hne], hphi2]
  ring

/-- Affine representation `goldenRight a b = a + (b - a) / φ`. -/
theorem goldenRight_eq_add_div (a b : ℝ) : goldenRight a b = a + (b - a) / φ := by
  rw [goldenRight_def, goldenLeft_eq_sub_div]
  ring

/-- Symmetry of the two golden probes around the midpoint of `[a, b]`. -/
theorem goldenLeft_add_goldenRight (a b : ℝ) : goldenLeft a b + goldenRight a b = a + b := by
  rw [goldenRight_def]
  ring

theorem lt_goldenLeft {a b : ℝ} (h : a < b) : a < goldenLeft a b := by
  rw [goldenLeft_eq_add_div_sq]
  have hpos : 0 < (b - a) / φ ^ 2 := div_pos (sub_pos.mpr h) (sq_pos_of_pos Real.goldenRatio_pos)
  linarith

theorem goldenLeft_lt_goldenRight {a b : ℝ} (h : a < b) : goldenLeft a b < goldenRight a b := by
  rw [goldenLeft_eq_add_div_sq, goldenRight_eq_add_div]
  have hphi := one_lt_phi
  have hsq : φ < φ ^ 2 := by nlinarith
  have hdiv : (b - a) / φ ^ 2 < (b - a) / φ :=
    div_lt_div_of_pos_left (sub_pos.mpr h) Real.goldenRatio_pos hsq
  linarith

theorem goldenRight_lt {a b : ℝ} (h : a < b) : goldenRight a b < b := by
  rw [goldenRight_eq_add_div]
  have hdiv : (b - a) / φ < b - a :=
    (div_lt_iff₀ Real.goldenRatio_pos).mpr (by nlinarith [one_lt_phi, sub_pos.mpr h])
  linarith

/-- Exact reuse identity on the left golden subbracket `[a, goldenRight a b]`: its right probe is
precisely `goldenLeft a b`. -/
theorem goldenRight_goldenRight (a b : ℝ) : goldenRight a (goldenRight a b) = goldenLeft a b := by
  rw [goldenRight_eq_add_div, goldenRight_eq_add_div, goldenLeft_eq_add_div_sq]
  have hsub : a + (b - a) / φ - a = (b - a) / φ := by ring
  rw [hsub, div_div, sq]

/-- Exact reuse identity on the right golden subbracket `[goldenLeft a b, b]`: its left probe is
precisely `goldenRight a b`. -/
theorem goldenLeft_goldenLeft (a b : ℝ) : goldenLeft (goldenLeft a b) b = goldenRight a b := by
  rw [goldenLeft_eq_sub_div, goldenLeft_eq_sub_div, goldenRight_eq_add_div]
  have hsub : b - (b - (b - a) / φ) = (b - a) / φ := by ring
  rw [hsub, div_div, ← sq]
  have hne : φ ≠ 0 := Real.goldenRatio_ne_zero
  have hsq : φ ^ 2 ≠ 0 := pow_ne_zero 2 hne
  have hphi2 : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  apply mul_right_cancel₀ hsq
  rw [sub_mul, div_mul_cancel₀ _ hsq, add_mul,
    show (b - a) / φ * φ ^ 2 = (b - a) * φ by rw [sq, ← mul_assoc, div_mul_cancel₀ _ hne], hphi2]
  ring

/-- Width of the left golden subbracket `[a, goldenRight a b]`. -/
theorem goldenRight_sub_left (a b : ℝ) : goldenRight a b - a = (b - a) / φ := by
  rw [goldenRight_eq_add_div]; ring

/-- Width of the right golden subbracket `[goldenLeft a b, b]`. -/
theorem right_sub_goldenLeft (a b : ℝ) : b - goldenLeft a b = (b - a) / φ := by
  rw [goldenLeft_eq_sub_div]; ring

end Probes

/-! ### Section 2: Bracket State, Iteration, Contraction, and Termination -/

/-- A search bracket `[left, right]` in `ℝ`. -/
@[ext]
structure Bracket where
  /-- Left endpoint of the search bracket. -/
  left : ℝ
  /-- Right endpoint of the search bracket. -/
  right : ℝ

namespace Bracket

/-- Width `I.right - I.left` of a search bracket `I`. -/
def width (I : Bracket) : ℝ := I.right - I.left

/-- Definitional unfolding of `Bracket.width`. -/
theorem width_def (I : Bracket) : I.width = I.right - I.left := by rfl

/-- Left golden interior probe of `I`. -/
noncomputable def leftProbe (I : Bracket) : ℝ := goldenLeft I.left I.right

/-- Definitional unfolding of `Bracket.leftProbe`. -/
theorem leftProbe_def (I : Bracket) : I.leftProbe = goldenLeft I.left I.right := by rfl

/-- Right golden interior probe of `I`. -/
noncomputable def rightProbe (I : Bracket) : ℝ := goldenRight I.left I.right

/-- Definitional unfolding of `Bracket.rightProbe`. -/
theorem rightProbe_def (I : Bracket) : I.rightProbe = goldenRight I.left I.right := by rfl

/-- Left golden subbracket `[I.left, I.rightProbe]`. -/
noncomputable def leftSub (I : Bracket) : Bracket := ⟨I.left, I.rightProbe⟩

/-- Right golden subbracket `[I.leftProbe, I.right]`. -/
noncomputable def rightSub (I : Bracket) : Bracket := ⟨I.leftProbe, I.right⟩

@[simp, grind =]
theorem leftSub_left (I : Bracket) : I.leftSub.left = I.left := by rfl

@[simp, grind =]
theorem leftSub_right (I : Bracket) : I.leftSub.right = I.rightProbe := by rfl

@[simp, grind =]
theorem rightSub_left (I : Bracket) : I.rightSub.left = I.leftProbe := by rfl

@[simp, grind =]
theorem rightSub_right (I : Bracket) : I.rightSub.right = I.right := by rfl

@[simp, grind =]
theorem rightProbe_leftSub (I : Bracket) : I.leftSub.rightProbe = I.leftProbe :=
  goldenRight_goldenRight I.left I.right

@[simp, grind =]
theorem leftProbe_rightSub (I : Bracket) : I.rightSub.leftProbe = I.rightProbe :=
  goldenLeft_goldenLeft I.left I.right

@[simp, grind =]
theorem width_leftSub (I : Bracket) : I.leftSub.width = I.width / φ :=
  goldenRight_sub_left I.left I.right

@[simp, grind =]
theorem width_rightSub (I : Bracket) : I.rightSub.width = I.width / φ :=
  right_sub_goldenLeft I.left I.right

/-- One maximization step of golden section search for `f : ℝ → ℝ`: retain `I.leftSub` when
`f I.leftProbe > f I.rightProbe` and `I.rightSub` otherwise. -/
noncomputable def stepMax (f : ℝ → ℝ) (I : Bracket) : Bracket :=
  if f I.leftProbe > f I.rightProbe then I.leftSub else I.rightSub

/-- Definitional unfolding of `Bracket.stepMax`. -/
theorem stepMax_def (f : ℝ → ℝ) (I : Bracket) :
    I.stepMax f = if f I.leftProbe > f I.rightProbe then I.leftSub else I.rightSub := by rfl

/-- The `n`-th bracket produced by iterating `Bracket.stepMax f` from `I`. -/
noncomputable def iterMax (f : ℝ → ℝ) (I : Bracket) (n : ℕ) : Bracket :=
  (stepMax f)^[n] I

/-- Definitional unfolding of `Bracket.iterMax`. -/
theorem iterMax_def (f : ℝ → ℝ) (I : Bracket) (n : ℕ) :
    I.iterMax f n = (stepMax f)^[n] I := by rfl

@[simp, grind =]
theorem iterMax_zero (f : ℝ → ℝ) (I : Bracket) : I.iterMax f 0 = I := by rfl

@[simp, grind =]
theorem iterMax_succ (f : ℝ → ℝ) (I : Bracket) (n : ℕ) :
    I.iterMax f (n + 1) = (I.iterMax f n).stepMax f :=
  Function.iterate_succ_apply' (stepMax f) n I

theorem width_stepMax (f : ℝ → ℝ) (I : Bracket) : (I.stepMax f).width = I.width / φ := by
  rw [stepMax_def]
  split_ifs <;> simp

/-- Exact geometric contraction of bracket width: `(I.iterMax f n).width = I.width / φ ^ n`. -/
theorem width_iterMax (f : ℝ → ℝ) (I : Bracket) (n : ℕ) :
    (I.iterMax f n).width = I.width / φ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterMax_succ, width_stepMax, ih, div_div, pow_succ]

theorem left_lt_right_stepMax (f : ℝ → ℝ) {I : Bracket} (h : I.left < I.right) :
    (I.stepMax f).left < (I.stepMax f).right := by
  rw [stepMax_def]
  split_ifs
  · exact (lt_goldenLeft h).trans (goldenLeft_lt_goldenRight h)
  · exact (goldenLeft_lt_goldenRight h).trans (goldenRight_lt h)

theorem left_le_stepMax_left (f : ℝ → ℝ) {I : Bracket} (h : I.left < I.right) :
    I.left ≤ (I.stepMax f).left := by
  rw [stepMax_def]
  split_ifs
  · exact le_rfl
  · exact (lt_goldenLeft h).le

theorem stepMax_right_le_right (f : ℝ → ℝ) {I : Bracket} (h : I.left < I.right) :
    (I.stepMax f).right ≤ I.right := by
  rw [stepMax_def]
  split_ifs
  · exact (goldenRight_lt h).le
  · exact le_rfl

/-- Strict non-degeneracy is preserved at every iteration. -/
theorem left_lt_right_iterMax (f : ℝ → ℝ) {I : Bracket} (h : I.left < I.right) (n : ℕ) :
    (I.iterMax f n).left < (I.iterMax f n).right := by
  induction n with
  | zero => exact h
  | succ n ih => rw [iterMax_succ]; exact left_lt_right_stepMax f ih

/-- The left endpoints form a monotone nondecreasing sequence. -/
theorem left_iterMax_mono (f : ℝ → ℝ) {I : Bracket} (h : I.left < I.right) :
    Monotone fun n ↦ (I.iterMax f n).left :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [iterMax_succ]
    exact left_le_stepMax_left f (left_lt_right_iterMax f h n)

/-- The right endpoints form an antitone nonincreasing sequence. -/
theorem right_iterMax_anti (f : ℝ → ℝ) {I : Bracket} (h : I.left < I.right) :
    Antitone fun n ↦ (I.iterMax f n).right :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [iterMax_succ]
    exact stepMax_right_le_right f (left_lt_right_iterMax f h n)

/-- Every iterate bracket is contained in the initial bracket `[I.left, I.right]`. -/
theorem Icc_iterMax_subset (f : ℝ → ℝ) {I : Bracket} (h : I.left < I.right) (n : ℕ) :
    Set.Icc (I.iterMax f n).left (I.iterMax f n).right ⊆ Set.Icc I.left I.right :=
  Set.Icc_subset_Icc (left_iterMax_mono f h (Nat.zero_le n))
    (right_iterMax_anti f h (Nat.zero_le n))

/-- The bracket width converges geometrically to `0`. -/
theorem tendsto_width_iterMax (f : ℝ → ℝ) (I : Bracket) :
    Tendsto (fun n ↦ (I.iterMax f n).width) atTop (𝓝 0) := by
  have hrew : (fun n ↦ (I.iterMax f n).width) = fun n ↦ I.width * (φ⁻¹) ^ n := by
    ext n
    rw [width_iterMax, div_eq_mul_inv, inv_pow]
  rw [hrew]
  have hinv_lt : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ one_lt_phi
  have hpow : Tendsto (fun n : ℕ ↦ (φ⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr Real.goldenRatio_pos.le) hinv_lt
  simpa using hpow.const_mul I.width

/-- Finite termination under an absolute width tolerance `ε > 0`. -/
theorem exists_width_lt (f : ℝ → ℝ) (I : Bracket) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (I.iterMax f n).width < ε := by
  have hev := (tendsto_width_iterMax f I).eventually (gt_mem_nhds hε)
  exact Filter.eventually_atTop.mp hev

/-- Finite termination under the relative width tolerance `(right - left) / right < ε` when
`0 < I.left < I.right` and `0 < ε`. -/
theorem exists_relWidth_lt (f : ℝ → ℝ) {I : Bracket} (hpos : 0 < I.left) (h : I.left < I.right)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      ((I.iterMax f n).right - (I.iterMax f n).left) / (I.iterMax f n).right < ε := by
  obtain ⟨N, hN⟩ := exists_width_lt f I (mul_pos hε hpos)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hleft_le : I.left ≤ (I.iterMax f n).left := left_iterMax_mono f h (Nat.zero_le n)
  have hright_pos : 0 < (I.iterMax f n).right :=
    hpos.trans_le (hleft_le.trans (left_lt_right_iterMax f h n).le)
  have hle_right : I.left ≤ (I.iterMax f n).right :=
    hleft_le.trans (left_lt_right_iterMax f h n).le
  rw [div_lt_iff₀ hright_pos]
  calc (I.iterMax f n).right - (I.iterMax f n).left
      = (I.iterMax f n).width := rfl
    _ < ε * I.left := hN n hn
    _ ≤ ε * (I.iterMax f n).right := mul_le_mul_of_nonneg_left hle_right hε.le

end Bracket

/-! ### Section 3: Strict Unimodality and Convergence to the Maximizer -/

section Unimodal

/-- A real-valued function `f` is *strictly unimodal on `[a, b]` with mode `xstar`* if
`xstar ∈ [a, b]`, `f` is strictly increasing on `[a, xstar]`, and `f` is strictly decreasing on
`[xstar, b]`. -/
def IsStrictlyUnimodalOn (f : ℝ → ℝ) (a b xstar : ℝ) : Prop :=
  xstar ∈ Set.Icc a b ∧ StrictMonoOn f (Set.Icc a xstar) ∧ StrictAntiOn f (Set.Icc xstar b)

/-- Definitional unfolding of `PaperLib.Optimization.GoldenSection.IsStrictlyUnimodalOn`. -/
theorem isStrictlyUnimodalOn_def (f : ℝ → ℝ) (a b xstar : ℝ) :
    IsStrictlyUnimodalOn f a b xstar ↔
      xstar ∈ Set.Icc a b ∧ StrictMonoOn f (Set.Icc a xstar) ∧ StrictAntiOn f (Set.Icc xstar b) :=
  Iff.rfl

/-- The mode of a strictly unimodal function is a global maximizer on `[a, b]`. -/
theorem isMaxOn_of_isStrictlyUnimodalOn {f : ℝ → ℝ} {a b xstar : ℝ}
    (hf : IsStrictlyUnimodalOn f a b xstar) :
    IsMaxOn f (Set.Icc a b) xstar := by
  intro y hy
  rcases le_total y xstar with hle | hle
  · rcases hle.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (hf.2.1 ⟨hy.1, hle⟩ ⟨hf.1.1, le_rfl⟩ hlt).le
  · rcases hle.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (hf.2.2 ⟨le_rfl, hf.1.2⟩ ⟨hle, hy.2⟩ hlt).le

/-- The mode of a strictly unimodal function is the unique maximizer on `[a, b]`. -/
theorem eq_of_isMaxOn_of_isStrictlyUnimodalOn {f : ℝ → ℝ} {a b xstar y : ℝ}
    (hf : IsStrictlyUnimodalOn f a b xstar) (hy : y ∈ Set.Icc a b)
    (hmax : IsMaxOn f (Set.Icc a b) y) :
    y = xstar := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hltf : f y < f xstar := hf.2.1 ⟨hy.1, hlt.le⟩ ⟨hf.1.1, le_rfl⟩ hlt
    have hge : f xstar ≤ f y := hmax hf.1
    linarith
  · have hltf : f y < f xstar := hf.2.2 ⟨le_rfl, hf.1.2⟩ ⟨hgt.le, hy.2⟩ hgt
    have hge : f xstar ≤ f y := hmax hf.1
    linarith

/-- One golden section step preserves membership of the mode `xstar` in the bracket. -/
theorem mem_Icc_stepMax_of_isStrictlyUnimodalOn {f : ℝ → ℝ} {I : Bracket} {xstar : ℝ}
    (h : I.left < I.right) (hf : IsStrictlyUnimodalOn f I.left I.right xstar) :
    xstar ∈ Set.Icc (I.stepMax f).left (I.stepMax f).right := by
  have hx2_gt : I.left < I.leftProbe := lt_goldenLeft h
  have hx23 : I.leftProbe < I.rightProbe := goldenLeft_lt_goldenRight h
  have hx3_lt : I.rightProbe < I.right := goldenRight_lt h
  rw [Bracket.stepMax_def]
  split_ifs with hcmp
  · refine ⟨hf.1.1, ?_⟩
    by_contra hgt
    push Not at hgt
    have hlt : f I.leftProbe < f I.rightProbe :=
      hf.2.1 ⟨hx2_gt.le, (hx23.trans hgt).le⟩ ⟨(hx2_gt.trans hx23).le, hgt.le⟩ hx23
    linarith
  · refine ⟨?_, hf.1.2⟩
    by_contra hlt
    push Not at hlt
    have hgt : f I.rightProbe < f I.leftProbe :=
      hf.2.2 ⟨hlt.le, (hx23.trans hx3_lt).le⟩ ⟨(hlt.trans hx23).le, hx3_lt.le⟩ hx23
    linarith

/-- Restriction of strict unimodality to a subbracket containing `xstar`. -/
theorem isStrictlyUnimodalOn_of_subset {f : ℝ → ℝ} {a b a' b' xstar : ℝ}
    (hf : IsStrictlyUnimodalOn f a b xstar) (ha : a ≤ a') (hb : b' ≤ b)
    (hx : xstar ∈ Set.Icc a' b') :
    IsStrictlyUnimodalOn f a' b' xstar :=
  ⟨hx, hf.2.1.mono (Set.Icc_subset_Icc ha le_rfl), hf.2.2.mono (Set.Icc_subset_Icc le_rfl hb)⟩

/-- Every iterate bracket contains the mode `xstar` of a strictly unimodal function. -/
theorem mem_Icc_iterMax_of_isStrictlyUnimodalOn {f : ℝ → ℝ} {I : Bracket} {xstar : ℝ}
    (h : I.left < I.right) (hf : IsStrictlyUnimodalOn f I.left I.right xstar) (n : ℕ) :
    xstar ∈ Set.Icc (I.iterMax f n).left (I.iterMax f n).right := by
  induction n with
  | zero => exact hf.1
  | succ n ih =>
    rw [Bracket.iterMax_succ]
    have hsub := isStrictlyUnimodalOn_of_subset hf
      (Bracket.left_iterMax_mono f h (Nat.zero_le n))
      (Bracket.right_iterMax_anti f h (Nat.zero_le n)) ih
    exact mem_Icc_stepMax_of_isStrictlyUnimodalOn (Bracket.left_lt_right_iterMax f h n) hsub

/-- Quantitative error bound: any point `y` inside the `n`-th iterate bracket satisfies
`|y - xstar| ≤ (I.right - I.left) / φ ^ n`. -/
theorem abs_sub_le_of_isStrictlyUnimodalOn {f : ℝ → ℝ} {I : Bracket} {xstar y : ℝ}
    (h : I.left < I.right) (hf : IsStrictlyUnimodalOn f I.left I.right xstar) (n : ℕ)
    (hy : y ∈ Set.Icc (I.iterMax f n).left (I.iterMax f n).right) :
    |y - xstar| ≤ (I.right - I.left) / φ ^ n := by
  have hx := mem_Icc_iterMax_of_isStrictlyUnimodalOn h hf n
  have hwid := Bracket.width_iterMax f I n
  rw [Bracket.width_def, Bracket.width_def] at hwid
  rw [abs_le]
  constructor <;> linarith [hy.1, hy.2, hx.1, hx.2, hwid]

/-- Convergence of any sequence `x n ∈ [(I.iterMax f n).left, (I.iterMax f n).right]` to the mode
`xstar`. -/
theorem tendsto_of_mem_Icc_iterMax {f : ℝ → ℝ} {I : Bracket} {xstar : ℝ}
    (h : I.left < I.right) (hf : IsStrictlyUnimodalOn f I.left I.right xstar)
    {x : ℕ → ℝ} (hx : ∀ n, x n ∈ Set.Icc (I.iterMax f n).left (I.iterMax f n).right) :
    Tendsto x atTop (𝓝 xstar) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Bracket.exists_width_lt f I hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have hle := abs_sub_le_of_isStrictlyUnimodalOn h hf n (hx n)
  have hlt := hN n hn
  rw [Bracket.width_iterMax, Bracket.width_def] at hlt
  linarith

/-- The left endpoints converge to the mode `xstar`. -/
theorem tendsto_left_iterMax_of_isStrictlyUnimodalOn {f : ℝ → ℝ} {I : Bracket} {xstar : ℝ}
    (h : I.left < I.right) (hf : IsStrictlyUnimodalOn f I.left I.right xstar) :
    Tendsto (fun n ↦ (I.iterMax f n).left) atTop (𝓝 xstar) :=
  tendsto_of_mem_Icc_iterMax h hf fun n ↦ ⟨le_rfl, (Bracket.left_lt_right_iterMax f h n).le⟩

/-- The right endpoints converge to the mode `xstar`. -/
theorem tendsto_right_iterMax_of_isStrictlyUnimodalOn {f : ℝ → ℝ} {I : Bracket} {xstar : ℝ}
    (h : I.left < I.right) (hf : IsStrictlyUnimodalOn f I.left I.right xstar) :
    Tendsto (fun n ↦ (I.iterMax f n).right) atTop (𝓝 xstar) :=
  tendsto_of_mem_Icc_iterMax h hf fun n ↦ ⟨(Bracket.left_lt_right_iterMax f h n).le, le_rfl⟩

/-- The left golden interior probes converge to the mode `xstar`. -/
theorem tendsto_leftProbe_iterMax_of_isStrictlyUnimodalOn {f : ℝ → ℝ} {I : Bracket} {xstar : ℝ}
    (h : I.left < I.right) (hf : IsStrictlyUnimodalOn f I.left I.right xstar) :
    Tendsto (fun n ↦ (I.iterMax f n).leftProbe) atTop (𝓝 xstar) :=
  tendsto_of_mem_Icc_iterMax h hf fun n ↦
    have hn := Bracket.left_lt_right_iterMax f h n
    ⟨(lt_goldenLeft hn).le, ((goldenLeft_lt_goldenRight hn).trans (goldenRight_lt hn)).le⟩

/-- The right golden interior probes converge to the mode `xstar`. -/
theorem tendsto_rightProbe_iterMax_of_isStrictlyUnimodalOn {f : ℝ → ℝ} {I : Bracket} {xstar : ℝ}
    (h : I.left < I.right) (hf : IsStrictlyUnimodalOn f I.left I.right xstar) :
    Tendsto (fun n ↦ (I.iterMax f n).rightProbe) atTop (𝓝 xstar) :=
  tendsto_of_mem_Icc_iterMax h hf fun n ↦
    have hn := Bracket.left_lt_right_iterMax f h n
    ⟨((lt_goldenLeft hn).trans (goldenLeft_lt_goldenRight hn)).le, (goldenRight_lt hn).le⟩

end Unimodal

/-! ### Section 4: Concrete Witnesses and Sharpness Counterexample -/

section Witnesses

/-- Positive witness: `x ↦ -(x - c) ^ 2` is strictly unimodal on `[a, b]` with mode `c` whenever
`c ∈ [a, b]`. -/
theorem isStrictlyUnimodalOn_neg_sq_sub {a b c : ℝ} (hc : c ∈ Set.Icc a b) :
    IsStrictlyUnimodalOn (fun x ↦ -(x - c) ^ 2) a b c := by
  refine ⟨hc, ?_, ?_⟩
  · intro x hx y hy hxy
    nlinarith [hx.2, hy.2]
  · intro x hx y hy hxy
    nlinarith [hx.1, hy.1]

/-- Sharpness counterexample: without unimodality, one golden section step can discard the global
maximizer on `[0, 1]`. -/
theorem exists_not_mem_stepMax_globalMax :
    ∃ (f : ℝ → ℝ) (I : Bracket) (xstar : ℝ),
      I.left < I.right ∧ IsMaxOn f (Set.Icc I.left I.right) xstar ∧
      xstar ∈ Set.Icc I.left I.right ∧
      xstar ∉ Set.Icc (I.stepMax f).left (I.stepMax f).right := by
  let f : ℝ → ℝ := fun x ↦ if x = 0 then 10 else if x = goldenRight 0 1 then 1 else 0
  refine ⟨f, ⟨0, 1⟩, 0, zero_lt_one, ?_, ⟨le_rfl, zero_le_one⟩, ?_⟩
  · intro y _
    change f y ≤ f 0
    have h0 : f 0 = 10 := by simp [f]
    rw [h0]
    dsimp only [f]
    split_ifs <;> norm_num
  · have hL_ne0 : goldenLeft 0 1 ≠ 0 := (lt_goldenLeft zero_lt_one).ne'
    have hR_ne0 : goldenRight 0 1 ≠ 0 :=
      ((lt_goldenLeft zero_lt_one).trans (goldenLeft_lt_goldenRight zero_lt_one)).ne'
    have hLR : goldenLeft 0 1 ≠ goldenRight 0 1 := (goldenLeft_lt_goldenRight zero_lt_one).ne
    have hstep : (Bracket.mk 0 1).stepMax f = (Bracket.mk 0 1).rightSub := by
      rw [Bracket.stepMax_def, ite_eq_right]
      intro hgt
      simp [Bracket.leftProbe_def, Bracket.rightProbe_def, f, hL_ne0, hR_ne0, hLR] at hgt
      linarith
    rw [hstep]
    simp only [Bracket.rightSub_left, Bracket.leftProbe_def, Set.mem_Icc, not_and_or, not_le]
    exact Or.inl (lt_goldenLeft zero_lt_one)

end Witnesses

end PaperLib.Optimization.GoldenSection
