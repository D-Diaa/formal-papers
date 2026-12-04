/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Nevanlinna.Counting
public import PaperLib.Analysis.SeveralComplexVariables.SphericalDerivative
public import Mathlib.Analysis.Meromorphic.Divisor
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.PosLog
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Nevanlinna Characteristics on the Closed Upper Half-Plane

This module formalizes Nevanlinna's characteristic functions for functions meromorphic on the
closed upper half-plane (i.e., `MeromorphicOn f G` on a domain `G ⊇ {z : ℂ | 0 ≤ z.im}`),
including the pole counting functions, the real-axis and semicircular proximity functions, the
total characteristic, and the Ahlfors–Shimizu geometric form, together with nonnegativity,
monotonicity, constant evaluations, and subadditivity under products and sums.

## Main declarations

* `PaperLib.ValueDistribution.uhpPoleMult`, `PaperLib.ValueDistribution.uhpPoleMult_def`,
  `PaperLib.ValueDistribution.uhpPoleMult_const`,
  `PaperLib.ValueDistribution.uhpPoleMult_eq_zero_of_analyticAt`,
  `PaperLib.ValueDistribution.uhpPoleMult_mul_le`, `PaperLib.ValueDistribution.uhpPoleMult_add_le`:
  upper half-plane pole multiplicity on `G`.
* `PaperLib.ValueDistribution.uhpCountingUnint`, `PaperLib.ValueDistribution.uhpCountingUnint_def`,
  `PaperLib.ValueDistribution.uhpCountingUnint_eq_finsum_sin_arg`,
  `PaperLib.ValueDistribution.uhpCountingUnint_nonneg`,
  `PaperLib.ValueDistribution.uhpCountingUnint_mono`:
  unintegrated upper half-plane pole counting function `c(r; f)`.
* `PaperLib.ValueDistribution.uhpCounting`, `PaperLib.ValueDistribution.uhpCounting_def`,
  `PaperLib.ValueDistribution.uhpCounting_eq_finsum`,
  `PaperLib.ValueDistribution.uhpCounting_nonneg`, `PaperLib.ValueDistribution.uhpCounting_const`,
  `PaperLib.ValueDistribution.monotoneOn_uhpCounting`:
  integrated upper half-plane pole counting function `C(r; f)`.
* `PaperLib.ValueDistribution.uhpProximityReal`, `PaperLib.ValueDistribution.uhpProximityArc`,
  `PaperLib.ValueDistribution.uhpCharacteristic`, nonnegativity, and constant evaluations/bounds
  (`PaperLib.ValueDistribution.uhpCharacteristic_const`,
  `PaperLib.ValueDistribution.uhpCharacteristic_const_le`).
* `PaperLib.ValueDistribution.uhpAhlforsShimizu`,
  `PaperLib.ValueDistribution.uhpAhlforsShimizu_nonneg`,
  `PaperLib.ValueDistribution.monotoneOn_uhpAhlforsShimizu`,
  `PaperLib.ValueDistribution.monotoneOn_uhpAhlforsShimizu_of_meromorphicOn`:
  Ahlfors–Shimizu characteristic `S_o(r; f)` with true `2 / π` normalization and monotonicity.
* Subadditivity of `uhpProximityReal`, `uhpProximityArc`, `uhpCounting`, and `uhpCharacteristic`
  under products and sums.

## Source correspondence

* R. Nevanlinna, *Über die Eigenschaften meromorpher Funktionen in einem Winkelraum*, Acta Soc.
  Sci. Fenn. 50 (1925); A. A. Gol'dberg and I. V. Ostrovskii, *Value Distribution of Meromorphic
  Functions*, Chapter I, Section 5.
-/

public section

open Complex Filter MeasureTheory MeromorphicOn Metric Real Set Topology ValueDistribution
open scoped Interval

namespace PaperLib.ValueDistribution

/-! ### Section 1: Pole Multiplicity and Upper Half-Plane Counting Functions -/

section PoleMultiplicity

/-- Pole multiplicity of `f : ℂ → ℂ` at `w : ℂ` relative to a domain `G ⊆ ℂ`. -/
@[expose] noncomputable def uhpPoleMult (f : ℂ → ℂ) (G : Set ℂ) (w : ℂ) : ℕ :=
  (-(divisor f G w)).toNat

/-- Definitional formula for `PaperLib.ValueDistribution.uhpPoleMult`. -/
theorem uhpPoleMult_def (f : ℂ → ℂ) (G : Set ℂ) (w : ℂ) :
    uhpPoleMult f G w = (-(divisor f G w)).toNat := rfl

/-- A constant function has zero upper half-plane pole multiplicity everywhere. -/
@[simp]
theorem uhpPoleMult_const (c : ℂ) (G : Set ℂ) (w : ℂ) :
    uhpPoleMult (fun _ ↦ c) G w = 0 := by
  simp [uhpPoleMult_def, divisor_const]

/-- Outside the domain `G`, `uhpPoleMult` vanishes. -/
theorem uhpPoleMult_eq_zero_of_notMem {f : ℂ → ℂ} {G : Set ℂ} {w : ℂ} (hw : w ∉ G) :
    uhpPoleMult f G w = 0 := by
  simp [uhpPoleMult_def, Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hw]

/-- If `f` is not meromorphic on `G`, `uhpPoleMult` vanishes everywhere. -/
theorem uhpPoleMult_eq_zero_of_not_meromorphicOn {f : ℂ → ℂ} {G : Set ℂ}
    (hf : ¬ MeromorphicOn f G) (w : ℂ) : uhpPoleMult f G w = 0 := by
  simp [uhpPoleMult_def, divisor_eq_zero_of_not_meromorphicOn hf]

/-- If `f` is analytic at `w`, its pole multiplicity `uhpPoleMult f G w` is `0`. -/
theorem uhpPoleMult_eq_zero_of_analyticAt {f : ℂ → ℂ} {G : Set ℂ} {w : ℂ}
    (hw : AnalyticAt ℂ f w) : uhpPoleMult f G w = 0 := by
  rw [uhpPoleMult_def]
  by_cases hf : MeromorphicOn f G
  · by_cases hmem : w ∈ G
    · rw [divisor_apply hf hmem]
      have hnn : 0 ≤ (meromorphicOrderAt f w).untop₀ :=
        WithTop.untop₀_nonneg.mpr hw.meromorphicOrderAt_nonneg
      omega
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hmem]
      simp
  · rw [divisor_eq_zero_of_not_meromorphicOn hf]
    simp

/-- Negating `f` preserves `uhpPoleMult`. -/
@[simp]
theorem uhpPoleMult_neg (f : ℂ → ℂ) (G : Set ℂ) (w : ℂ) :
    uhpPoleMult (-f) G w = uhpPoleMult f G w := by
  have hneg : divisor (-f) G = divisor f G := by
    simpa only [neg_one_smul] using divisor_const_smul (f := f) (U := G) (s := (-1 : ℂ))
      (by norm_num)
  simp [uhpPoleMult_def, hneg]

/-- On `Set.univ`, `uhpPoleMult` agrees with `ValueDistribution.poleMultiplicity`. -/
theorem uhpPoleMult_univ (f : ℂ → ℂ) (w : ℂ) :
    uhpPoleMult f univ w = poleMultiplicity f w := by
  rw [uhpPoleMult_def, poleMultiplicity_def]

/-- For a globally meromorphic function, `uhpPoleMult f G w` agrees with `poleMultiplicity f w`
at every `w ∈ G`. -/
theorem uhpPoleMult_eq_poleMultiplicity {f : ℂ → ℂ} {G : Set ℂ} {w : ℂ}
    (hm : Meromorphic f) (hw : w ∈ G) :
    uhpPoleMult f G w = poleMultiplicity f w := by
  rw [uhpPoleMult_def, poleMultiplicity_def,
    divisor_apply (hm.meromorphicOn.mono_set (subset_univ G)) hw,
    divisor_apply hm.meromorphicOn (mem_univ w)]

/-- Subadditivity of `uhpPoleMult` under pointwise multiplication. -/
theorem uhpPoleMult_mul_le {f₁ f₂ : ℂ → ℂ} {G : Set ℂ}
    (hf₁ : MeromorphicOn f₁ G) (hf₂ : MeromorphicOn f₂ G) (w : ℂ) :
    uhpPoleMult (f₁ * f₂) G w ≤ uhpPoleMult f₁ G w + uhpPoleMult f₂ G w := by
  by_cases hw : w ∈ G
  · by_cases h12 : meromorphicOrderAt (f₁ * f₂) w = ⊤
    · have hdiv : divisor (f₁ * f₂) G w = 0 := by
        rw [divisor_apply (hf₁.mul hf₂) hw, h12]
        rfl
      rw [uhpPoleMult_def, hdiv]
      simp
    · have hord := meromorphicOrderAt_mul (hf₁ w hw) (hf₂ w hw)
      lift meromorphicOrderAt f₁ w to ℤ using
        fun h ↦ h12 (by rw [hord, h, WithTop.top_add]) with a ha
      lift meromorphicOrderAt f₂ w to ℤ using
        fun h ↦ h12 (by rw [hord, h, WithTop.add_top]) with b hb
      have hdiv_12 : divisor (f₁ * f₂) G w = a + b := by
        rw [divisor_apply (hf₁.mul hf₂) hw, hord]
        rfl
      have hdiv_1 : divisor f₁ G w = a := by
        rw [divisor_apply hf₁ hw, ← ha]
        rfl
      have hdiv_2 : divisor f₂ G w = b := by
        rw [divisor_apply hf₂ hw, ← hb]
        rfl
      rw [uhpPoleMult_def, uhpPoleMult_def, uhpPoleMult_def, hdiv_12, hdiv_1, hdiv_2]
      omega
  · simp [uhpPoleMult_eq_zero_of_notMem hw]

/-- Subadditivity of `uhpPoleMult` under pointwise addition. -/
theorem uhpPoleMult_add_le {f₁ f₂ : ℂ → ℂ} {G : Set ℂ}
    (hf₁ : MeromorphicOn f₁ G) (hf₂ : MeromorphicOn f₂ G) (w : ℂ) :
    uhpPoleMult (f₁ + f₂) G w ≤ uhpPoleMult f₁ G w + uhpPoleMult f₂ G w := by
  by_cases hw : w ∈ G
  · by_cases h12 : meromorphicOrderAt (f₁ + f₂) w = ⊤
    · have hdiv : divisor (f₁ + f₂) G w = 0 := by
        rw [divisor_apply (hf₁.add hf₂) hw, h12]
        rfl
      rw [uhpPoleMult_def, hdiv]
      simp
    · have hord := meromorphicOrderAt_add (hf₁ w hw) (hf₂ w hw)
      by_cases h1 : meromorphicOrderAt f₁ w = ⊤
      · rw [h1, min_top_left] at hord
        have h2 : meromorphicOrderAt f₂ w ≠ ⊤ := fun h2_top ↦
          h12 (top_le_iff.mp (by simpa [h2_top] using hord))
        lift meromorphicOrderAt f₂ w to ℤ using h2 with b hb
        lift meromorphicOrderAt (f₁ + f₂) w to ℤ using h12 with c hc
        have hbc : b ≤ c := by exact_mod_cast hord
        have hdiv_12 : divisor (f₁ + f₂) G w = c := by
          rw [divisor_apply (hf₁.add hf₂) hw, ← hc]; rfl
        have hdiv_2 : divisor f₂ G w = b := by
          rw [divisor_apply hf₂ hw, ← hb]; rfl
        simp only [uhpPoleMult_def, hdiv_12, hdiv_2]
        omega
      · by_cases h2 : meromorphicOrderAt f₂ w = ⊤
        · rw [h2, min_top_right] at hord
          lift meromorphicOrderAt f₁ w to ℤ using h1 with a ha
          lift meromorphicOrderAt (f₁ + f₂) w to ℤ using h12 with c hc
          have hac : a ≤ c := by exact_mod_cast hord
          have hdiv_12 : divisor (f₁ + f₂) G w = c := by
            rw [divisor_apply (hf₁.add hf₂) hw, ← hc]; rfl
          have hdiv_1 : divisor f₁ G w = a := by
            rw [divisor_apply hf₁ hw, ← ha]; rfl
          simp only [uhpPoleMult_def, hdiv_12, hdiv_1]
          omega
        · lift meromorphicOrderAt f₁ w to ℤ using h1 with a ha
          lift meromorphicOrderAt f₂ w to ℤ using h2 with b hb
          lift meromorphicOrderAt (f₁ + f₂) w to ℤ using h12 with c hc
          have hmin : min a b ≤ c := by
            have : (↑(min a b) : WithTop ℤ) ≤ (c : WithTop ℤ) := by
              simpa only [WithTop.coe_min] using hord
            exact WithTop.coe_le_coe.mp this
          have hdiv_12 : divisor (f₁ + f₂) G w = c := by
            rw [divisor_apply (hf₁.add hf₂) hw, ← hc]; rfl
          have hdiv_1 : divisor f₁ G w = a := by
            rw [divisor_apply hf₁ hw, ← ha]; rfl
          have hdiv_2 : divisor f₂ G w = b := by
            rw [divisor_apply hf₂ hw, ← hb]; rfl
          rw [uhpPoleMult_def, uhpPoleMult_def, uhpPoleMult_def, hdiv_12, hdiv_1, hdiv_2]
          omega
  · simp [uhpPoleMult_eq_zero_of_notMem hw]

end PoleMultiplicity

section Counting

/-- Unintegrated upper half-plane pole counting function `c(r; f)`, summing
`(uhpPoleMult f G w : ℝ) * (w.im / ‖w‖)` over poles `w` with `0 < w.im` and `1 < ‖w‖ ≤ r`. -/
@[expose] noncomputable def uhpCountingUnint (f : ℂ → ℂ) (G : Set ℂ) (r : ℝ) : ℝ :=
  ∑ᶠ w : ℂ, if 0 < w.im ∧ 1 < ‖w‖ ∧ ‖w‖ ≤ r
    then (uhpPoleMult f G w : ℝ) * (w.im / ‖w‖) else 0

/-- Definitional formula for `PaperLib.ValueDistribution.uhpCountingUnint`. -/
theorem uhpCountingUnint_def (f : ℂ → ℂ) (G : Set ℂ) (r : ℝ) :
    uhpCountingUnint f G r =
      ∑ᶠ w : ℂ, if 0 < w.im ∧ 1 < ‖w‖ ∧ ‖w‖ ≤ r
        then (uhpPoleMult f G w : ℝ) * (w.im / ‖w‖) else 0 := rfl

/-- Rewriting `uhpCountingUnint` in terms of `Real.sin (Complex.arg w)`. -/
theorem uhpCountingUnint_eq_finsum_sin_arg (f : ℂ → ℂ) (G : Set ℂ) (r : ℝ) :
    uhpCountingUnint f G r =
      ∑ᶠ w : ℂ, if 0 < w.im ∧ 1 < ‖w‖ ∧ ‖w‖ ≤ r
        then (uhpPoleMult f G w : ℝ) * Real.sin (Complex.arg w) else 0 := by
  simp_rw [uhpCountingUnint_def, ← Complex.sin_arg]

private lemma finite_uhpPoles_in_closedBall (f : ℂ → ℂ) {G : Set ℂ}
    (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (r : ℝ) :
    {w : ℂ | 0 < w.im ∧ 1 < ‖w‖ ∧ ‖w‖ ≤ r ∧ 0 < uhpPoleMult f G w}.Finite := by
  by_cases hf : MeromorphicOn f G
  · let K : Set ℂ := closedBall (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}
    have hK : IsCompact K :=
      (isCompact_closedBall (0 : ℂ) r).inter_right
        (isClosed_le continuous_const Complex.continuous_im)
    have hfK : MeromorphicOn f K := hf.mono_set fun z hz ↦ hG hz.2
    refine ((divisor f K).finiteSupport hK).subset fun w hw ↦ ?_
    have hwK : w ∈ K := ⟨by simpa [mem_closedBall, dist_zero_right] using hw.2.2.1, hw.1.le⟩
    have hwG : w ∈ G := hG hwK.2
    rw [Function.mem_support, divisor_apply hfK hwK]
    have hpm := hw.2.2.2
    rw [uhpPoleMult_def, divisor_apply hf hwG] at hpm
    intro h0
    simp [h0] at hpm
  · refine Set.finite_empty.subset fun w hw ↦ ?_
    simp [uhpPoleMult_eq_zero_of_not_meromorphicOn hf w] at hw

private lemma uhpCountingUnint_eq_sum_of_subset (f : ℂ → ℂ) (G : Set ℂ) (r : ℝ) {s : Finset ℂ}
    (hs : {w : ℂ | 0 < w.im ∧ 1 < ‖w‖ ∧ ‖w‖ ≤ r ∧ 0 < uhpPoleMult f G w} ⊆ s) :
    uhpCountingUnint f G r =
      ∑ w ∈ s, if 0 < w.im ∧ 1 < ‖w‖ ∧ ‖w‖ ≤ r
        then (uhpPoleMult f G w : ℝ) * (w.im / ‖w‖) else 0 := by
  rw [uhpCountingUnint_def]
  refine finsum_eq_sum_of_support_subset _ fun w hw ↦ ?_
  rw [Function.mem_support] at hw
  split_ifs at hw with hcond
  · exact hs ⟨hcond.1, hcond.2.1, hcond.2.2,
      Nat.pos_of_ne_zero fun h0 ↦ hw (by simp [h0])⟩
  · exact absurd rfl hw

/-- A constant function has `uhpCountingUnint` identically `0`. -/
@[simp]
theorem uhpCountingUnint_const (c : ℂ) (G : Set ℂ) (r : ℝ) :
    uhpCountingUnint (fun _ ↦ c) G r = 0 := by
  simp [uhpCountingUnint_def]

/-- For `r ≤ 1`, `uhpCountingUnint f G r` vanishes. -/
theorem uhpCountingUnint_eq_zero_of_le_one (f : ℂ → ℂ) (G : Set ℂ) {r : ℝ} (hr : r ≤ 1) :
    uhpCountingUnint f G r = 0 := by
  rw [uhpCountingUnint_def]
  refine finsum_eq_zero_of_forall_eq_zero fun w ↦ ?_
  split_ifs with h
  · linarith [h.2.1, h.2.2]
  · rfl

/-- `uhpCountingUnint f G r` is always nonnegative. -/
theorem uhpCountingUnint_nonneg (f : ℂ → ℂ) (G : Set ℂ) (r : ℝ) :
    0 ≤ uhpCountingUnint f G r := by
  refine finsum_nonneg fun w ↦ ?_
  split_ifs with h
  · exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg h.1.le (norm_nonneg w))
  · rfl

/-- When `G` contains the closed upper half-plane, `uhpCountingUnint f G` is monotone in `r`. -/
theorem uhpCountingUnint_mono (f : ℂ → ℂ) {G : Set ℂ} (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) :
    Monotone (uhpCountingUnint f G) := by
  intro r₁ r₂ hr
  have hfin := finite_uhpPoles_in_closedBall f hG r₂
  rw [uhpCountingUnint_eq_sum_of_subset f G r₁ (s := hfin.toFinset) fun w hw ↦
      hfin.mem_toFinset.mpr ⟨hw.1, hw.2.1, hw.2.2.1.trans hr, hw.2.2.2⟩,
    uhpCountingUnint_eq_sum_of_subset f G r₂ (s := hfin.toFinset) fun w hw ↦
      hfin.mem_toFinset.mpr hw]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exfalso; exact h2 ⟨h1.1, h1.2.1, h1.2.2.trans hr⟩
  · exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg h2.1.le (norm_nonneg w))
  · exact le_rfl

private lemma uhpCountingUnint_le_add_of_poleMult_le {f₀ f₁ f₂ : ℂ → ℂ} {G : Set ℂ}
    (hG : {z : ℂ | 0 ≤ z.im} ⊆ G)
    (hpm : ∀ w, uhpPoleMult f₀ G w ≤ uhpPoleMult f₁ G w + uhpPoleMult f₂ G w) (r : ℝ) :
    uhpCountingUnint f₀ G r ≤ uhpCountingUnint f₁ G r + uhpCountingUnint f₂ G r := by
  classical
  have h0 := finite_uhpPoles_in_closedBall f₀ hG r
  have h1 := finite_uhpPoles_in_closedBall f₁ hG r
  have h2 := finite_uhpPoles_in_closedBall f₂ hG r
  let s : Finset ℂ := h0.toFinset ∪ (h1.toFinset ∪ h2.toFinset)
  rw [uhpCountingUnint_eq_sum_of_subset f₀ G r (s := s) fun w hw ↦
      Finset.mem_coe.mpr (Finset.mem_union_left _ (h0.mem_toFinset.mpr hw)),
    uhpCountingUnint_eq_sum_of_subset f₁ G r (s := s) fun w hw ↦
      Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_union_left _ (h1.mem_toFinset.mpr hw))),
    uhpCountingUnint_eq_sum_of_subset f₂ G r (s := s) fun w hw ↦
      Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_union_right _ (h2.mem_toFinset.mpr hw))),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  split_ifs with h
  · have hpm' : (uhpPoleMult f₀ G w : ℝ) ≤
        (uhpPoleMult f₁ G w : ℝ) + (uhpPoleMult f₂ G w : ℝ) := by exact_mod_cast hpm w
    nlinarith [div_nonneg h.1.le (norm_nonneg w)]
  · norm_num

/-- Subadditivity of `uhpCountingUnint` under multiplication. -/
theorem uhpCountingUnint_mul_le {f₁ f₂ : ℂ → ℂ} {G : Set ℂ}
    (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf₁ : MeromorphicOn f₁ G) (hf₂ : MeromorphicOn f₂ G)
    (r : ℝ) :
    uhpCountingUnint (f₁ * f₂) G r ≤ uhpCountingUnint f₁ G r + uhpCountingUnint f₂ G r :=
  uhpCountingUnint_le_add_of_poleMult_le hG (uhpPoleMult_mul_le hf₁ hf₂) r

/-- Subadditivity of `uhpCountingUnint` under addition. -/
theorem uhpCountingUnint_add_le {f₁ f₂ : ℂ → ℂ} {G : Set ℂ}
    (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf₁ : MeromorphicOn f₁ G) (hf₂ : MeromorphicOn f₂ G)
    (r : ℝ) :
    uhpCountingUnint (f₁ + f₂) G r ≤ uhpCountingUnint f₁ G r + uhpCountingUnint f₂ G r :=
  uhpCountingUnint_le_add_of_poleMult_le hG (uhpPoleMult_add_le hf₁ hf₂) r

/-- Integrated upper half-plane pole counting function `C(r; f)`. -/
@[expose] noncomputable def uhpCounting (f : ℂ → ℂ) (G : Set ℂ) (r : ℝ) : ℝ :=
  2 * ∫ t in (1 : ℝ)..r, uhpCountingUnint f G t * (1 / t ^ 2 + 1 / r ^ 2)

/-- Definitional formula for `PaperLib.ValueDistribution.uhpCounting`. -/
theorem uhpCounting_def (f : ℂ → ℂ) (G : Set ℂ) (r : ℝ) :
    uhpCounting f G r =
      2 * ∫ t in (1 : ℝ)..r, uhpCountingUnint f G t * (1 / t ^ 2 + 1 / r ^ 2) := rfl

/-- A constant function has `uhpCounting` identically `0`. -/
@[simp]
theorem uhpCounting_const (c : ℂ) (G : Set ℂ) (r : ℝ) :
    uhpCounting (fun _ ↦ c) G r = 0 := by
  simp [uhpCounting_def]

/-- At `r = 1`, `uhpCounting f G 1` vanishes. -/
@[simp]
theorem uhpCounting_one (f : ℂ → ℂ) (G : Set ℂ) : uhpCounting f G 1 = 0 := by
  simp [uhpCounting_def]

/-- For `1 ≤ r`, `uhpCounting f G r` is nonnegative. -/
theorem uhpCounting_nonneg (f : ℂ → ℂ) (G : Set ℂ) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ uhpCounting f G r := by
  rw [uhpCounting_def]
  refine mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hr fun t _ ↦ ?_)
  exact mul_nonneg (uhpCountingUnint_nonneg f G t) (by positivity)

private lemma continuousOn_uhpKernel_of_le {a b r : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (fun t : ℝ ↦ 1 / t ^ 2 + 1 / r ^ 2) (uIcc a b) := by
  refine ContinuousOn.add ?_ continuousOn_const
  refine continuousOn_const.div (continuous_pow 2).continuousOn fun t ht ↦ ?_
  rw [uIcc_of_le hab] at ht
  exact pow_ne_zero 2 (ha.trans_le ht.1).ne'

/-- When `G` contains `{z : ℂ | 0 ≤ z.im}` and `1 ≤ r`, the integrand of `uhpCounting` is
interval integrable on `[1, r]`. -/
theorem intervalIntegrable_uhpCounting_integrand (f : ℂ → ℂ) {G : Set ℂ}
    (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) {r : ℝ} (hr : 1 ≤ r) :
    IntervalIntegrable (fun t : ℝ ↦ uhpCountingUnint f G t * (1 / t ^ 2 + 1 / r ^ 2))
      volume 1 r :=
  ((uhpCountingUnint_mono f hG).monotoneOn (uIcc 1 r)).intervalIntegrable.mul_continuousOn
    (continuousOn_uhpKernel_of_le zero_lt_one hr)

private lemma intervalIntegrable_indicator_uhpKernel {c r : ℝ} (hc : 1 < c) (hr : 1 ≤ r) :
    IntervalIntegrable
      (fun t : ℝ ↦ (if c ≤ t then (1 : ℝ) else 0) * (1 / t ^ 2 + 1 / r ^ 2)) volume 1 r := by
  rcases lt_or_ge c r with hcr | hrc
  · refine IntervalIntegrable.trans (b := c) ?_ ?_
    · refine (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo fun t ht ↦ ?_
      rw [uIoo_of_le hc.le] at ht
      simp [not_le.mpr ht.2]
    · refine (continuousOn_uhpKernel_of_le (r := r) (zero_lt_one.trans hc)
          hcr.le).intervalIntegrable.congr_uIoo fun t ht ↦ ?_
      rw [uIoo_of_le hcr.le] at ht
      simp [ht.1.le]
  · refine (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo fun t ht ↦ ?_
    rw [uIoo_of_le hr] at ht
    simp [not_le.mpr (ht.2.trans_le hrc)]

private lemma intervalIntegral_indicator_uhpKernel {c r : ℝ} (hc : 1 < c) (hr : 1 ≤ r) :
    ∫ t in (1 : ℝ)..r, (if c ≤ t then (1 : ℝ) else 0) * (1 / t ^ 2 + 1 / r ^ 2) =
      if c < r then 1 / c - c / r ^ 2 else 0 := by
  have hc_pos : 0 < c := zero_lt_one.trans hc
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  rcases lt_or_ge c r with hcr | hrc
  · rw [ite_eq_left hcr]
    have hi1 : IntervalIntegrable
        (fun t : ℝ ↦ (if c ≤ t then (1 : ℝ) else 0) * (1 / t ^ 2 + 1 / r ^ 2)) volume 1 c := by
      refine (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo fun t ht ↦ ?_
      rw [uIoo_of_le hc.le] at ht
      simp [not_le.mpr ht.2]
    have hi2 : IntervalIntegrable
        (fun t : ℝ ↦ (if c ≤ t then (1 : ℝ) else 0) * (1 / t ^ 2 + 1 / r ^ 2)) volume c r := by
      refine (continuousOn_uhpKernel_of_le (r := r) hc_pos hcr.le).intervalIntegrable.congr_uIoo
        fun t ht ↦ ?_
      rw [uIoo_of_le hcr.le] at ht
      simp [ht.1.le]
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hzero :
        ∫ t in (1 : ℝ)..c, (if c ≤ t then (1 : ℝ) else 0) * (1 / t ^ 2 + 1 / r ^ 2) = 0 := by
      rw [intervalIntegral.integral_congr_uIoo (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_,
        intervalIntegral.integral_zero]
      rw [uIoo_of_le hc.le] at ht
      simp [not_le.mpr ht.2]
    rw [hzero, zero_add, intervalIntegral.integral_congr_uIoo
      (g := fun t : ℝ ↦ 1 / t ^ 2 + 1 / r ^ 2) fun t ht ↦ ?_]
    swap
    · rw [uIoo_of_le hcr.le] at ht
      simp [ht.1.le]
    have hderiv : ∀ t ∈ uIcc c r,
        HasDerivAt (fun x : ℝ ↦ -x⁻¹ + x / r ^ 2) (1 / t ^ 2 + 1 / r ^ 2) t := by
      intro t ht
      rw [uIcc_of_le hcr.le] at ht
      have ht_ne : t ≠ 0 := (hc_pos.trans_le ht.1).ne'
      have hd := (hasDerivAt_inv ht_ne).fun_neg.fun_add ((hasDerivAt_id t).div_const (r ^ 2))
      rwa [show -(-(t ^ 2)⁻¹) + 1 / r ^ 2 = 1 / t ^ 2 + 1 / r ^ 2 by simp [one_div] ] at hd
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (continuousOn_uhpKernel_of_le (r := r) hc_pos hcr.le).intervalIntegrable]
    field_simp [hc_pos.ne', hr_pos.ne']
    ring
  · rw [ite_eq_right (not_lt.mpr hrc)]
    rw [intervalIntegral.integral_congr_uIoo (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_,
      intervalIntegral.integral_zero]
    rw [uIoo_of_le hr] at ht
    simp [not_le.mpr (ht.2.trans_le hrc)]

/-- Finite-sum representation of `uhpCounting f G r` for `1 ≤ r` when `{z : ℂ | 0 ≤ z.im} ⊆ G`
(valid in particular for functions meromorphic on an open neighborhood of the closed upper
half-plane). -/
theorem uhpCounting_eq_finsum (f : ℂ → ℂ) {G : Set ℂ} (hG : {z : ℂ | 0 ≤ z.im} ⊆ G)
    {r : ℝ} (hr : 1 ≤ r) :
    uhpCounting f G r =
      2 * ∑ᶠ w : ℂ, if 0 < w.im ∧ 1 < ‖w‖ ∧ ‖w‖ < r
        then (uhpPoleMult f G w : ℝ) * ((1 / ‖w‖ - ‖w‖ / r ^ 2) * (w.im / ‖w‖)) else 0 := by
  have hfin := finite_uhpPoles_in_closedBall f hG r
  let s : Finset ℂ := hfin.toFinset
  have hsub_t : ∀ t ∈ uIcc 1 r,
      {w : ℂ | 0 < w.im ∧ 1 < ‖w‖ ∧ ‖w‖ ≤ t ∧ 0 < uhpPoleMult f G w} ⊆ s := by
    intro t ht w hw
    rw [uIcc_of_le hr] at ht
    exact hfin.mem_toFinset.mpr ⟨hw.1, hw.2.1, hw.2.2.1.trans ht.2, hw.2.2.2⟩
  have hcongr : (uIcc 1 r).EqOn
      (fun t : ℝ ↦ uhpCountingUnint f G t * (1 / t ^ 2 + 1 / r ^ 2))
      (fun t : ℝ ↦ ∑ w ∈ s,
        (if 0 < w.im ∧ 1 < ‖w‖ then (uhpPoleMult f G w : ℝ) * (w.im / ‖w‖) else 0) *
          ((if ‖w‖ ≤ t then (1 : ℝ) else 0) * (1 / t ^ 2 + 1 / r ^ 2))) := by
    intro t ht
    dsimp only
    rw [uhpCountingUnint_eq_sum_of_subset f G t (hsub_t t ht), Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases h1 : 0 < w.im ∧ 1 < ‖w‖
    · by_cases h2 : ‖w‖ ≤ t <;> simp [h1, h2]
    · rw [ite_eq_right (fun hc ↦ h1 ⟨hc.1, hc.2.1⟩), ite_eq_right h1, zero_mul, zero_mul]
  have hint : ∀ w ∈ s, IntervalIntegrable (fun t : ℝ ↦
      (if 0 < w.im ∧ 1 < ‖w‖ then (uhpPoleMult f G w : ℝ) * (w.im / ‖w‖) else 0) *
        ((if ‖w‖ ≤ t then (1 : ℝ) else 0) * (1 / t ^ 2 + 1 / r ^ 2))) volume 1 r := by
    intro w _
    by_cases hw : 0 < w.im ∧ 1 < ‖w‖
    · simpa [hw] using (intervalIntegrable_indicator_uhpKernel hw.2 hr).const_mul _
    · simp [hw]
  have hrhs_supp : Function.support (fun w : ℂ ↦
      if 0 < w.im ∧ 1 < ‖w‖ ∧ ‖w‖ < r
        then (uhpPoleMult f G w : ℝ) * ((1 / ‖w‖ - ‖w‖ / r ^ 2) * (w.im / ‖w‖)) else 0) ⊆ s := by
    intro w hw
    rw [Function.mem_support] at hw
    split_ifs at hw with hcond
    · refine hfin.mem_toFinset.mpr ⟨hcond.1, hcond.2.1, hcond.2.2.le,
        Nat.pos_of_ne_zero fun h0 ↦ hw (by simp [h0])⟩
    · exact absurd rfl hw
  rw [uhpCounting_def, intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_finsetSum hint, finsum_eq_sum_of_support_subset _ hrhs_supp]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [intervalIntegral.integral_const_mul]
  by_cases hw : 0 < w.im ∧ 1 < ‖w‖
  · rw [ite_eq_left hw, intervalIntegral_indicator_uhpKernel hw.2 hr]
    by_cases hwr : ‖w‖ < r
    · simp only [hw, hwr, and_self, ↓reduceIte]
      ring
    · simp [hw, hwr]
  · rw [ite_eq_right hw, ite_eq_right (fun hc ↦ hw ⟨hc.1, hc.2.1⟩), zero_mul]

/-- Rewriting `uhpCounting_eq_finsum` with `Real.sin (Complex.arg w)`. -/
theorem uhpCounting_eq_finsum_sin_arg (f : ℂ → ℂ) {G : Set ℂ} (hG : {z : ℂ | 0 ≤ z.im} ⊆ G)
    {r : ℝ} (hr : 1 ≤ r) :
    uhpCounting f G r =
      2 * ∑ᶠ w : ℂ, if 0 < w.im ∧ 1 < ‖w‖ ∧ ‖w‖ < r
        then (uhpPoleMult f G w : ℝ) *
          ((1 / ‖w‖ - ‖w‖ / r ^ 2) * Real.sin (Complex.arg w)) else 0 := by
  rw [uhpCounting_eq_finsum f hG hr]
  simp_rw [← Complex.sin_arg]

/-- When `G` contains `{z : ℂ | 0 ≤ z.im}`, `uhpCounting f G` is nondecreasing on `[1, ∞)`. -/
theorem monotoneOn_uhpCounting (f : ℂ → ℂ) {G : Set ℂ} (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) :
    MonotoneOn (uhpCounting f G) (Set.Ici 1) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  rw [uhpCounting_eq_finsum f hG hr₁, uhpCounting_eq_finsum f hG hr₂]
  have hfin := finite_uhpPoles_in_closedBall f hG r₂
  let s : Finset ℂ := hfin.toFinset
  have hsupp1 : Function.support (fun w : ℂ ↦
      if 0 < w.im ∧ 1 < ‖w‖ ∧ ‖w‖ < r₁
        then (uhpPoleMult f G w : ℝ) * ((1 / ‖w‖ - ‖w‖ / r₁ ^ 2) * (w.im / ‖w‖))
        else 0) ⊆ s := by
    intro w hw
    rw [Function.mem_support] at hw
    split_ifs at hw with hc
    · exact hfin.mem_toFinset.mpr ⟨hc.1, hc.2.1, hc.2.2.le.trans hr₁₂,
        Nat.pos_of_ne_zero fun h0 ↦ hw (by simp [h0])⟩
    · exact absurd rfl hw
  have hsupp2 : Function.support (fun w : ℂ ↦
      if 0 < w.im ∧ 1 < ‖w‖ ∧ ‖w‖ < r₂
        then (uhpPoleMult f G w : ℝ) * ((1 / ‖w‖ - ‖w‖ / r₂ ^ 2) * (w.im / ‖w‖))
        else 0) ⊆ s := by
    intro w hw
    rw [Function.mem_support] at hw
    split_ifs at hw with hc
    · exact hfin.mem_toFinset.mpr ⟨hc.1, hc.2.1, hc.2.2.le,
        Nat.pos_of_ne_zero fun h0 ↦ hw (by simp [h0])⟩
    · exact absurd rfl hw
  rw [finsum_eq_sum_of_support_subset _ hsupp1, finsum_eq_sum_of_support_subset _ hsupp2]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ ↦ ?_) (by norm_num)
  by_cases hw : 0 < w.im ∧ 1 < ‖w‖
  · have hw_pos : 0 < ‖w‖ := zero_lt_one.trans hw.2
    have hsin_nn : 0 ≤ w.im / ‖w‖ := div_nonneg hw.1.le hw_pos.le
    by_cases h1 : ‖w‖ < r₁
    · have h2 : ‖w‖ < r₂ := h1.trans_le hr₁₂
      simp only [hw, h1, h2, and_self, ↓reduceIte]
      have hr₁_pos : 0 < r₁ := zero_lt_one.trans_le hr₁
      have hdiv : ‖w‖ / r₂ ^ 2 ≤ ‖w‖ / r₁ ^ 2 := by gcongr
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (uhpPoleMult f G w)) hsin_nn]
    · simp only [hw, h1, and_false, ↓reduceIte]
      split_ifs with h2
      · have hr₂_pos : 0 < r₂ := zero_lt_one.trans_le hr₂
        have hdiff : 0 ≤ 1 / ‖w‖ - ‖w‖ / r₂ ^ 2 := by
          rw [sub_nonneg, div_le_div_iff₀ (sq_pos_of_pos hr₂_pos) hw_pos]
          nlinarith [h2.2]
        exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hdiff hsin_nn)
      · exact le_rfl
  · rw [ite_eq_right (fun hc ↦ hw ⟨hc.1, hc.2.1⟩), ite_eq_right (fun hc ↦ hw ⟨hc.1, hc.2.1⟩)]

private lemma uhpCounting_le_add_of_unint_le {f₀ f₁ f₂ : ℂ → ℂ} {G : Set ℂ}
    (hG : {z : ℂ | 0 ≤ z.im} ⊆ G)
    (hunint : ∀ t, uhpCountingUnint f₀ G t ≤ uhpCountingUnint f₁ G t + uhpCountingUnint f₂ G t)
    {r : ℝ} (hr : 1 ≤ r) :
    uhpCounting f₀ G r ≤ uhpCounting f₁ G r + uhpCounting f₂ G r := by
  rw [uhpCounting_def, uhpCounting_def, uhpCounting_def, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hi0 := intervalIntegrable_uhpCounting_integrand f₀ hG hr
  have hi1 := intervalIntegrable_uhpCounting_integrand f₁ hG hr
  have hi2 := intervalIntegrable_uhpCounting_integrand f₂ hG hr
  rw [← intervalIntegral.integral_add hi1 hi2]
  refine intervalIntegral.integral_mono_on hr hi0 (hi1.add hi2) fun t _ ↦ ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (hunint t) (by positivity)

/-- Subadditivity of `uhpCounting` under multiplication. -/
theorem uhpCounting_mul_le {f₁ f₂ : ℂ → ℂ} {G : Set ℂ}
    (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf₁ : MeromorphicOn f₁ G) (hf₂ : MeromorphicOn f₂ G)
    {r : ℝ} (hr : 1 ≤ r) :
    uhpCounting (f₁ * f₂) G r ≤ uhpCounting f₁ G r + uhpCounting f₂ G r :=
  uhpCounting_le_add_of_unint_le hG (uhpCountingUnint_mul_le hG hf₁ hf₂) hr

/-- Subadditivity of `uhpCounting` under addition. -/
theorem uhpCounting_add_le {f₁ f₂ : ℂ → ℂ} {G : Set ℂ}
    (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf₁ : MeromorphicOn f₁ G) (hf₂ : MeromorphicOn f₂ G)
    {r : ℝ} (hr : 1 ≤ r) :
    uhpCounting (f₁ + f₂) G r ≤ uhpCounting f₁ G r + uhpCounting f₂ G r :=
  uhpCounting_le_add_of_unint_le hG (uhpCountingUnint_add_le hG hf₁ hf₂) hr

end Counting

/-! ### Section 2: Proximity Functions and Total Characteristic -/

section ProximityAndCharacteristic

/-- Upper half-plane real-axis proximity function `A(r; f)`. -/
@[expose] noncomputable def uhpProximityReal (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ t in (1 : ℝ)..r,
    (1 / t ^ 2 - 1 / r ^ 2) * (Real.posLog ‖f (t : ℂ)‖ + Real.posLog ‖f ((-t : ℝ) : ℂ)‖)

/-- Definitional formula for `PaperLib.ValueDistribution.uhpProximityReal`. -/
theorem uhpProximityReal_def (f : ℂ → ℂ) (r : ℝ) :
    uhpProximityReal f r = (1 / Real.pi) * ∫ t in (1 : ℝ)..r,
      (1 / t ^ 2 - 1 / r ^ 2) * (Real.posLog ‖f (t : ℂ)‖ + Real.posLog ‖f ((-t : ℝ) : ℂ)‖) :=
  rfl

/-- At `r = 1`, `uhpProximityReal f 1` vanishes. -/
@[simp]
theorem uhpProximityReal_one (f : ℂ → ℂ) : uhpProximityReal f 1 = 0 := by
  simp [uhpProximityReal_def]

/-- For `1 ≤ r`, `uhpProximityReal f r` is nonnegative. -/
theorem uhpProximityReal_nonneg (f : ℂ → ℂ) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ uhpProximityReal f r := by
  rw [uhpProximityReal_def]
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hr fun t ht ↦ ?_)
  have ht_pos : 0 < t := zero_lt_one.trans_le ht.1
  have hker : 0 ≤ 1 / t ^ 2 - 1 / r ^ 2 := by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (sq_pos_of_pos ht_pos) (sq_le_sq' (by linarith) ht.2)
  exact mul_nonneg hker (add_nonneg Real.posLog_nonneg Real.posLog_nonneg)

private lemma continuousOn_uhpRealKernel {r : ℝ} (hr : 1 ≤ r) :
    ContinuousOn (fun t : ℝ ↦ 1 / t ^ 2 - 1 / r ^ 2) (uIcc 1 r) := by
  refine ContinuousOn.sub ?_ continuousOn_const
  refine continuousOn_const.div (continuous_pow 2).continuousOn fun t ht ↦ ?_
  rw [uIcc_of_le hr] at ht
  exact pow_ne_zero 2 (zero_lt_one.trans_le ht.1).ne'

private lemma integral_uhpRealKernel {r : ℝ} (hr : 1 ≤ r) :
    ∫ t in (1 : ℝ)..r, (1 / t ^ 2 - 1 / r ^ 2) = (1 - 1 / r) ^ 2 := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hderiv : ∀ t ∈ uIcc 1 r,
      HasDerivAt (fun x : ℝ ↦ -x⁻¹ - x / r ^ 2) (1 / t ^ 2 - 1 / r ^ 2) t := by
    intro t ht
    rw [uIcc_of_le hr] at ht
    have ht_ne : t ≠ 0 := (zero_lt_one.trans_le ht.1).ne'
    have hd := (hasDerivAt_inv ht_ne).fun_neg.fun_sub ((hasDerivAt_id t).div_const (r ^ 2))
    rwa [show -(-(t ^ 2)⁻¹) - 1 / r ^ 2 = 1 / t ^ 2 - 1 / r ^ 2 by simp [one_div] ] at hd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (continuousOn_uhpRealKernel hr).intervalIntegrable]
  field_simp [hr_pos.ne']
  ring

/-- Evaluation of `uhpProximityReal` on a constant function for `1 ≤ r`. -/
theorem uhpProximityReal_const (c : ℂ) {r : ℝ} (hr : 1 ≤ r) :
    uhpProximityReal (fun _ ↦ c) r = (2 / Real.pi) * (1 - 1 / r) ^ 2 * Real.posLog ‖c‖ := by
  rw [uhpProximityReal_def]
  simp_rw [← two_mul, mul_comm _ (2 * Real.posLog ‖c‖),
    intervalIntegral.integral_const_mul, integral_uhpRealKernel hr]
  ring

/-- Upper half-plane semicircular arc proximity function `B(r; f)`. -/
@[expose] noncomputable def uhpProximityArc (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  (2 / (Real.pi * r)) * ∫ θ in (0 : ℝ)..Real.pi,
    Real.posLog ‖f ((r : ℂ) * Complex.exp (θ * Complex.I))‖ * Real.sin θ

/-- Definitional formula for `PaperLib.ValueDistribution.uhpProximityArc`. -/
theorem uhpProximityArc_def (f : ℂ → ℂ) (r : ℝ) :
    uhpProximityArc f r = (2 / (Real.pi * r)) * ∫ θ in (0 : ℝ)..Real.pi,
      Real.posLog ‖f ((r : ℂ) * Complex.exp (θ * Complex.I))‖ * Real.sin θ := rfl

/-- At `r = 0`, `uhpProximityArc f 0` vanishes. -/
@[simp]
theorem uhpProximityArc_zero (f : ℂ → ℂ) : uhpProximityArc f 0 = 0 := by
  simp [uhpProximityArc_def]

/-- For `0 ≤ r`, `uhpProximityArc f r` is nonnegative. -/
theorem uhpProximityArc_nonneg (f : ℂ → ℂ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ uhpProximityArc f r := by
  rw [uhpProximityArc_def]
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg Real.pi_pos.le fun θ hθ ↦ ?_)
  exact mul_nonneg Real.posLog_nonneg (Real.sin_nonneg_of_mem_Icc hθ)

/-- Evaluation of `uhpProximityArc` on a constant function. -/
theorem uhpProximityArc_const (c : ℂ) (r : ℝ) :
    uhpProximityArc (fun _ ↦ c) r = (4 / (Real.pi * r)) * Real.posLog ‖c‖ := by
  rw [uhpProximityArc_def, intervalIntegral.integral_const_mul, integral_sin]
  simp only [Real.cos_zero, Real.cos_pi, sub_neg_eq_add]
  ring

/-- Upper half-plane Nevanlinna characteristic function `S(r; f) = A(r; f) + B(r; f) + C(r; f)`.
-/
@[expose] noncomputable def uhpCharacteristic (f : ℂ → ℂ) (G : Set ℂ) (r : ℝ) : ℝ :=
  uhpProximityReal f r + uhpProximityArc f r + uhpCounting f G r

/-- Definitional formula for `PaperLib.ValueDistribution.uhpCharacteristic`. -/
theorem uhpCharacteristic_def (f : ℂ → ℂ) (G : Set ℂ) (r : ℝ) :
    uhpCharacteristic f G r =
      uhpProximityReal f r + uhpProximityArc f r + uhpCounting f G r := rfl

/-- For `1 ≤ r`, `uhpCharacteristic f G r` is nonnegative. -/
theorem uhpCharacteristic_nonneg (f : ℂ → ℂ) (G : Set ℂ) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ uhpCharacteristic f G r :=
  add_nonneg (add_nonneg (uhpProximityReal_nonneg f hr)
    (uhpProximityArc_nonneg f (zero_le_one.trans hr))) (uhpCounting_nonneg f G hr)

/-- Exact formula for `uhpCharacteristic` of a constant function for `1 ≤ r`. -/
theorem uhpCharacteristic_const (c : ℂ) (G : Set ℂ) {r : ℝ} (hr : 1 ≤ r) :
    uhpCharacteristic (fun _ ↦ c) G r =
      (2 / Real.pi) * (1 + 1 / r ^ 2) * Real.posLog ‖c‖ := by
  have hr_ne : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  rw [uhpCharacteristic_def, uhpProximityReal_const c hr, uhpProximityArc_const c r,
    uhpCounting_const, add_zero]
  field_simp [hr_ne, Real.pi_ne_zero]
  ring

/-- Uniform upper bound for `uhpCharacteristic` of a constant function on `[1, ∞)`. -/
theorem uhpCharacteristic_const_le (c : ℂ) (G : Set ℂ) {r : ℝ} (hr : 1 ≤ r) :
    uhpCharacteristic (fun _ ↦ c) G r ≤ (4 / Real.pi) * Real.posLog ‖c‖ := by
  rw [uhpCharacteristic_const c G hr]
  have h1 : 1 + 1 / r ^ 2 ≤ 2 := by
    have hsq : 1 ≤ r ^ 2 := one_le_pow₀ hr
    linarith [one_div_le_one_div_of_le zero_lt_one hsq, show (1 : ℝ) / 1 = 1 from one_div_one]
  calc (2 / Real.pi) * (1 + 1 / r ^ 2) * Real.posLog ‖c‖
      ≤ (2 / Real.pi) * 2 * Real.posLog ‖c‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 (div_nonneg (by norm_num) Real.pi_pos.le))
          Real.posLog_nonneg
    _ = (4 / Real.pi) * Real.posLog ‖c‖ := by ring

end ProximityAndCharacteristic

/-! ### Section 3: Ahlfors–Shimizu Characteristic on the Upper Half-Plane -/

section AhlforsShimizu

/-- Ahlfors–Shimizu geometric characteristic `S_o(r; f)` on the closed upper half-plane, with
the true `2 / π` normalization matching `S(r; f) = S_o(r; f) + O(1)`. -/
@[expose] noncomputable def uhpAhlforsShimizu (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  (2 / Real.pi) * ∫ t in (1 : ℝ)..r, (1 / t - t / r ^ 2) *
    (∫ θ in (0 : ℝ)..Real.pi,
      Complex.sphericalDeriv f ((t : ℂ) * Complex.exp (θ * Complex.I)) ^ 2 * Real.sin θ) * t

/-- Definitional formula for `PaperLib.ValueDistribution.uhpAhlforsShimizu`. -/
theorem uhpAhlforsShimizu_def (f : ℂ → ℂ) (r : ℝ) :
    uhpAhlforsShimizu f r = (2 / Real.pi) * ∫ t in (1 : ℝ)..r, (1 / t - t / r ^ 2) *
      (∫ θ in (0 : ℝ)..Real.pi,
        Complex.sphericalDeriv f ((t : ℂ) * Complex.exp (θ * Complex.I)) ^ 2 * Real.sin θ) *
        t := rfl

/-- Constant functions have vanishing `uhpAhlforsShimizu`. -/
@[simp]
theorem uhpAhlforsShimizu_const (c : ℂ) (r : ℝ) :
    uhpAhlforsShimizu (fun _ ↦ c) r = 0 := by
  simp [uhpAhlforsShimizu_def, Complex.sphericalDeriv_complex_eq]

/-- At `r = 1`, `uhpAhlforsShimizu f 1` vanishes. -/
@[simp]
theorem uhpAhlforsShimizu_one (f : ℂ → ℂ) : uhpAhlforsShimizu f 1 = 0 := by
  simp [uhpAhlforsShimizu_def]

private lemma uhpAhlforsShimizu_inner_nonneg (f : ℂ → ℂ) (t : ℝ) :
    0 ≤ ∫ θ in (0 : ℝ)..Real.pi,
      Complex.sphericalDeriv f ((t : ℂ) * Complex.exp (θ * Complex.I)) ^ 2 * Real.sin θ := by
  refine intervalIntegral.integral_nonneg Real.pi_pos.le fun θ hθ ↦ ?_
  exact mul_nonneg (sq_nonneg _) (Real.sin_nonneg_of_mem_Icc hθ)

/-- For `1 ≤ r`, `uhpAhlforsShimizu f r` is nonnegative. -/
theorem uhpAhlforsShimizu_nonneg (f : ℂ → ℂ) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ uhpAhlforsShimizu f r := by
  rw [uhpAhlforsShimizu_def]
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hr fun t ht ↦ ?_)
  have ht_pos : 0 < t := zero_lt_one.trans_le ht.1
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hker : 0 ≤ 1 / t - t / r ^ 2 := by
    rw [sub_nonneg, div_le_div_iff₀ (sq_pos_of_pos hr_pos) ht_pos]
    nlinarith [ht.2]
  exact mul_nonneg (mul_nonneg hker (uhpAhlforsShimizu_inner_nonneg f t)) ht_pos.le

/-- Monotonicity of `uhpAhlforsShimizu f` on `[1, ∞)` whenever the defining outer integrals are
interval integrable for all `r ≥ 1`. -/
theorem monotoneOn_uhpAhlforsShimizu (f : ℂ → ℂ)
    (hf : ∀ r ≥ 1, IntervalIntegrable (fun t : ℝ ↦ (1 / t - t / r ^ 2) *
      (∫ θ in (0 : ℝ)..Real.pi,
        Complex.sphericalDeriv f ((t : ℂ) * Complex.exp (θ * Complex.I)) ^ 2 * Real.sin θ) *
      t) volume 1 r) :
    MonotoneOn (uhpAhlforsShimizu f) (Set.Ici 1) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  let I : ℝ → ℝ := fun t ↦ ∫ θ in (0 : ℝ)..Real.pi,
    Complex.sphericalDeriv f ((t : ℂ) * Complex.exp (θ * Complex.I)) ^ 2 * Real.sin θ
  have hr₁_pos : 0 < r₁ := zero_lt_one.trans_le hr₁
  have hr₂_pos : 0 < r₂ := zero_lt_one.trans_le hr₂
  let R : ℝ := r₂ + 1
  have hR_ge : 1 ≤ R := by linarith [show 1 ≤ r₂ from hr₂]
  have h_int_R : IntervalIntegrable (fun t : ℝ ↦ (1 / t - t / R ^ 2) * I t * t) volume 1 R :=
    hf R hR_ge
  have h_int_R_r2 :
      IntervalIntegrable (fun t : ℝ ↦ (1 / t - t / R ^ 2) * I t * t) volume 1 r₂ :=
    h_int_R.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hR_ge]; exact ⟨hr₂, by linarith⟩))
  have hcont_inv : ContinuousOn (fun t : ℝ ↦ (1 - t ^ 2 / R ^ 2)⁻¹) (uIcc 1 r₂) := by
    refine ContinuousOn.inv₀ (continuous_const.sub (continuous_pow 2 |>.div_const _)).continuousOn
      fun t ht ↦ ?_
    rw [uIcc_of_le hr₂] at ht
    have hlt : t ^ 2 < R ^ 2 := sq_lt_sq' (by linarith [ht.1]) (by linarith [ht.2])
    have hR2 : 0 < R ^ 2 := sq_pos_of_pos (by linarith)
    exact sub_ne_zero.mpr ((div_lt_one hR2).mpr hlt).ne'
  have h_int_I_r2 : IntervalIntegrable I volume 1 r₂ := by
    refine (h_int_R_r2.continuousOn_mul hcont_inv).congr_uIoo fun t ht ↦ ?_
    rw [uIoo_of_le hr₂] at ht
    have ht_ne : t ≠ 0 := (zero_lt_one.trans ht.1).ne'
    have hden_ne : 1 - t ^ 2 / R ^ 2 ≠ 0 := by
      have hlt : t ^ 2 < R ^ 2 := sq_lt_sq' (by linarith [ht.1]) (by linarith [ht.2])
      exact sub_ne_zero.mpr ((div_lt_one (sq_pos_of_pos (by linarith))).mpr hlt).ne'
    have hid : (1 / t - t / R ^ 2) * I t * t = (1 - t ^ 2 / R ^ 2) * I t := by
      field_simp [ht_ne]
    dsimp only
    rw [hid, ← mul_assoc, inv_mul_cancel₀ hden_ne, one_mul]
  have h_int_I_r1 : IntervalIntegrable I volume 1 r₁ :=
    h_int_I_r2.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hr₂]; exact ⟨hr₁, hr₁₂⟩))
  have h_int_r1_1 : IntervalIntegrable (fun t : ℝ ↦ (1 / t - t / r₁ ^ 2) * I t * t) volume 1 r₁ :=
    hf r₁ hr₁
  have h_int_r2_1 :
      IntervalIntegrable (fun t : ℝ ↦ (1 / t - t / r₂ ^ 2) * I t * t) volume 1 r₁ := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (1 / t - t / r₂ ^ 2) * t) (uIcc 1 r₁) := by
      refine ContinuousOn.mul (ContinuousOn.sub ?_ (continuous_id.div_const _).continuousOn)
        continuousOn_id
      exact continuousOn_const.div continuousOn_id fun t ht ↦ by
        rw [uIcc_of_le hr₁] at ht
        exact (zero_lt_one.trans_le ht.1).ne'
    simpa [mul_assoc, mul_comm, mul_left_comm] using h_int_I_r1.continuousOn_mul hcont
  have h_int_r2_2 :
      IntervalIntegrable (fun t : ℝ ↦ (1 / t - t / r₂ ^ 2) * I t * t) volume r₁ r₂ :=
    (hf r₂ hr₂).mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le hr₂]; exact ⟨hr₁, hr₁₂⟩))
  rw [uhpAhlforsShimizu_def, uhpAhlforsShimizu_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∫ t in (1 : ℝ)..r₁, (1 / t - t / r₁ ^ 2) * I t * t
      ≤ ∫ t in (1 : ℝ)..r₁, (1 / t - t / r₂ ^ 2) * I t * t := by
        refine intervalIntegral.integral_mono_on hr₁ h_int_r1_1 h_int_r2_1 fun t ht ↦ ?_
        have ht_pos : 0 < t := zero_lt_one.trans_le ht.1
        have hI_nn : 0 ≤ I t := uhpAhlforsShimizu_inner_nonneg f t
        have hdiv : t / r₂ ^ 2 ≤ t / r₁ ^ 2 := by gcongr
        nlinarith [mul_nonneg hI_nn ht_pos.le]
    _ ≤ (∫ t in (1 : ℝ)..r₁, (1 / t - t / r₂ ^ 2) * I t * t) +
          ∫ t in r₁..r₂, (1 / t - t / r₂ ^ 2) * I t * t := by
        refine le_add_of_nonneg_right (intervalIntegral.integral_nonneg hr₁₂ fun t ht ↦ ?_)
        have ht_pos : 0 < t := hr₁_pos.trans_le ht.1
        have hker : 0 ≤ 1 / t - t / r₂ ^ 2 := by
          rw [sub_nonneg, div_le_div_iff₀ (sq_pos_of_pos hr₂_pos) ht_pos]
          nlinarith [ht.2]
        exact mul_nonneg (mul_nonneg hker (uhpAhlforsShimizu_inner_nonneg f t)) ht_pos.le
    _ = ∫ t in (1 : ℝ)..r₂, (1 / t - t / r₂ ^ 2) * I t * t :=
        intervalIntegral.integral_add_adjacent_intervals h_int_r2_1 h_int_r2_2

private lemma continuousOn_sphericalDeriv_analyticAt (f : ℂ → ℂ) :
    ContinuousOn (Complex.sphericalDeriv f) {z : ℂ | AnalyticAt ℂ f z} := by
  intro z hz
  have hf_cont : ContinuousAt f z := hz.continuousAt
  have hdf_cont : ContinuousAt (deriv f) z := hz.deriv.continuousAt
  have hnorm : ContinuousAt (fun w : ℂ ↦ ‖deriv f w‖ / (1 + ‖f w‖ ^ 2)) z :=
    hdf_cont.norm.div (continuousAt_const.add (hf_cont.norm.pow 2)) (by positivity)
  simpa only [← Complex.sphericalDeriv_complex_eq] using hnorm.continuousWithinAt

private lemma measurable_sphericalDeriv_on_uhp {f : ℂ → ℂ} {G : Set ℂ}
    (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf : MeromorphicOn f G) :
    Measurable (fun z : ℂ ↦
      if z ∈ {z : ℂ | 0 ≤ z.im} then Complex.sphericalDeriv f z else 0) := by
  let H : Set ℂ := {z : ℂ | 0 ≤ z.im}
  let U : Set ℂ := {z : ℂ | AnalyticAt ℂ f z} ∩ H
  let C : Set ℂ := {z : ℂ | AnalyticAt ℂ f z}ᶜ ∩ H
  let D : Set ℂ := Hᶜ
  have hH_closed : IsClosed H := isClosed_le continuous_const Complex.continuous_im
  have hU_meas : MeasurableSet U :=
    (isOpen_analyticAt ℂ f).measurableSet.inter hH_closed.measurableSet
  have hC_count : C.Countable := (hf.mono_set hG).countable_compl_analyticAt_inter
  have hC_meas : MeasurableSet C := hC_count.measurableSet
  have hD_meas : MeasurableSet D := hH_closed.measurableSet.compl
  have hcover : (univ : Set ℂ) ⊆
      range (Subtype.val : U → ℂ) ∪ range (Subtype.val : C → ℂ) ∪
        range (Subtype.val : D → ℂ) := by
    intro z _
    by_cases hzH : z ∈ H
    · by_cases hza : AnalyticAt ℂ f z
      · exact Or.inl (Or.inl ⟨⟨z, hza, hzH⟩, rfl⟩)
      · exact Or.inl (Or.inr ⟨⟨z, hza, hzH⟩, rfl⟩)
    · exact Or.inr ⟨⟨z, hzH⟩, rfl⟩
  have hU_cont : ContinuousOn (fun z : ℂ ↦ if z ∈ H then Complex.sphericalDeriv f z else 0) U :=
    ((continuousOn_sphericalDeriv_analyticAt f).mono inter_subset_left).congr
      fun z hz ↦ by simp [hz.2]
  have : Countable C := hC_count.to_subtype
  have hD_const : ((fun z : ℂ ↦ if z ∈ H then Complex.sphericalDeriv f z else 0) ∘
      (Subtype.val : D → ℂ)) = fun _ ↦ 0 := by
    ext ⟨z, hz⟩
    simp [D] at hz
    simp [hz]
  exact Measurable.of_union₃_range_cover (.subtype_coe hU_meas) (.subtype_coe hC_meas)
    (.subtype_coe hD_meas) hcover hU_cont.domRestrict.measurable (measurable_of_countable _)
    (hD_const ▸ measurable_const)

private lemma locally_bdd_of_eventually_sphericalDeriv_eq {f g : ℂ → ℂ} {z₀ : ℂ}
    (hg_an : AnalyticAt ℂ g z₀)
    (hsd : ∀ᶠ z in 𝓝[≠] z₀, Complex.sphericalDeriv f z = Complex.sphericalDeriv g z) :
    ∃ U ∈ 𝓝 z₀, ∃ M : ℝ, ∀ z ∈ U, Complex.sphericalDeriv f z ≤ M := by
  have hg_cont : ContinuousAt (Complex.sphericalDeriv g) z₀ :=
    (continuousOn_sphericalDeriv_analyticAt g).continuousAt
      ((isOpen_analyticAt ℂ g).mem_nhds hg_an)
  obtain ⟨V₁, hV₁_mem, hV₁_bdd⟩ :=
    (hg_cont.eventually (Metric.ball_mem_nhds _ zero_lt_one)).exists_mem
  rw [eventually_nhdsWithin_iff] at hsd
  refine ⟨V₁ ∩ {z | z ≠ z₀ → Complex.sphericalDeriv f z = Complex.sphericalDeriv g z},
    inter_mem hV₁_mem hsd,
    max (Complex.sphericalDeriv f z₀) (Complex.sphericalDeriv g z₀ + 1), fun z hz ↦ ?_⟩
  by_cases hzz : z = z₀
  · subst hzz; exact le_max_left _ _
  · have hdist : dist (Complex.sphericalDeriv g z) (Complex.sphericalDeriv g z₀) < 1 :=
      hV₁_bdd z hz.1
    rw [Real.dist_eq, abs_lt] at hdist
    exact (hz.2 hzz) ▸ le_trans (by linarith) (le_max_right _ _)

private lemma locally_bdd_sphericalDeriv_of_meromorphicAt {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : MeromorphicAt f z₀) :
    ∃ U ∈ 𝓝 z₀, ∃ M : ℝ, ∀ z ∈ U, Complex.sphericalDeriv f z ≤ M := by
  by_cases htop : meromorphicOrderAt f z₀ = ⊤
  · have hev : ∀ᶠ z in 𝓝[≠] z₀, f z = 0 := meromorphicOrderAt_eq_top_iff.mp htop
    rw [eventually_nhdsWithin_iff, _root_.eventually_nhds_iff] at hev
    obtain ⟨V, hV_sub, hV_open, hz₀V⟩ := hev
    refine locally_bdd_of_eventually_sphericalDeriv_eq (g := 0) analyticAt_const ?_
    rw [eventually_nhdsWithin_iff, _root_.eventually_nhds_iff]
    refine ⟨V, fun z hzV hzz ↦ ?_, hV_open, hz₀V⟩
    have hfeq : f =ᶠ[𝓝 z] 0 :=
      Filter.eventually_of_mem ((hV_open.sdiff isClosed_singleton).mem_nhds ⟨hzV, hzz⟩)
        fun w hw ↦ hV_sub w hw.1 hw.2
    simp [Complex.sphericalDeriv_complex_eq, hfeq.deriv_eq]
  · rcases le_or_gt 0 (meromorphicOrderAt f z₀) with hnn | hneg
    · obtain ⟨g, hg_an, hfg⟩ := hf.meromorphicOrderAt_nonneg_iff.mp hnn
      refine locally_bdd_of_eventually_sphericalDeriv_eq hg_an ?_
      rw [EventuallyEq, eventually_nhdsWithin_iff, _root_.eventually_nhds_iff] at hfg
      obtain ⟨V₀, hV₀_sub, hV₀_open, hz₀V₀⟩ := hfg
      rw [eventually_nhdsWithin_iff, _root_.eventually_nhds_iff]
      refine ⟨V₀, fun z hzV hzz ↦ ?_, hV₀_open, hz₀V₀⟩
      have hfeq : f =ᶠ[𝓝 z] g :=
        Filter.eventually_of_mem ((hV₀_open.sdiff isClosed_singleton).mem_nhds ⟨hzV, hzz⟩)
          fun w hw ↦ hV₀_sub w hw.1 hw.2
      rw [Complex.sphericalDeriv_complex_eq, Complex.sphericalDeriv_complex_eq,
        hfeq.deriv_eq, hfeq.eq_of_nhds]
    · have hne0 : ∀ᶠ z in 𝓝[≠] z₀, f z ≠ 0 :=
        (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hf).mp htop
      lift meromorphicOrderAt f z₀ to ℤ using htop with m hm
      have hinv_nn : 0 ≤ meromorphicOrderAt f⁻¹ z₀ := by
        rw [meromorphicOrderAt_inv, ← hm]
        have hm_neg : m < 0 := WithTop.coe_lt_zero.mp (by simpa [hm] using hneg)
        exact_mod_cast (neg_nonneg.mpr hm_neg.le : (0 : ℤ) ≤ -m)
      obtain ⟨φ, hφ_an, hf_inv⟩ := hf.inv.meromorphicOrderAt_nonneg_iff.mp hinv_nn
      refine locally_bdd_of_eventually_sphericalDeriv_eq hφ_an ?_
      have hcomb := hf_inv.and (hne0.and hf.eventually_analyticAt)
      rw [eventually_nhdsWithin_iff, _root_.eventually_nhds_iff] at hcomb
      obtain ⟨V₀, hV₀_sub, hV₀_open, hz₀V₀⟩ := hcomb
      rw [eventually_nhdsWithin_iff, _root_.eventually_nhds_iff]
      refine ⟨V₀, fun z hzV hzz ↦ ?_, hV₀_open, hz₀V₀⟩
      have hz := hV₀_sub z hzV hzz
      have hφ_eq : φ =ᶠ[𝓝 z] fun w ↦ (f w)⁻¹ :=
        Filter.eventually_of_mem ((hV₀_open.sdiff isClosed_singleton).mem_nhds ⟨hzV, hzz⟩)
          fun w hw ↦ (hV₀_sub w hw.1 hw.2).1.symm
      have hderiv_φ : deriv φ z = -deriv f z / f z ^ 2 := by
        rw [hφ_eq.deriv_eq, deriv_fun_inv'' hz.2.2.differentiableAt hz.2.1]
      rw [Complex.sphericalDeriv_complex_eq, Complex.sphericalDeriv_complex_eq, hderiv_φ,
        ← hz.1, Pi.inv_apply, norm_div, norm_neg, norm_pow, norm_inv]
      have hnz : ‖f z‖ ≠ 0 := norm_ne_zero_iff.mpr hz.2.1
      field_simp [hnz]
      ring

private lemma exists_bound_sphericalDeriv_on_compact {f : ℂ → ℂ} {G K : Set ℂ}
    (hK : IsCompact K) (hKG : K ⊆ G) (hf : MeromorphicOn f G) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ K, Complex.sphericalDeriv f z ≤ M := by
  classical
  have hloc : ∀ z : ℂ, ∃ U ∈ 𝓝 z, ∃ M : ℝ,
      z ∈ G → ∀ w ∈ U, Complex.sphericalDeriv f w ≤ M := by
    intro z
    by_cases hz : z ∈ G
    · obtain ⟨U, hU_mem, M, hM⟩ := locally_bdd_sphericalDeriv_of_meromorphicAt (hf z hz)
      exact ⟨U, hU_mem, M, fun _ ↦ hM⟩
    · exact ⟨univ, Filter.univ_mem, 0, fun h ↦ absurd h hz⟩
  choose U hU_mem M hM using hloc
  obtain ⟨t, ht_K, ht_cover⟩ := hK.elim_nhds_subcover U fun z _ ↦ hU_mem z
  refine ⟨∑ z ∈ t, max 0 (M z), Finset.sum_nonneg fun _ _ ↦ le_max_left _ _, fun w hw ↦ ?_⟩
  obtain ⟨z, hz_t, hwU⟩ := mem_iUnion₂.mp (ht_cover hw)
  have hle : Complex.sphericalDeriv f w ≤ max 0 (M z) :=
    (hM z (hKG (ht_K z hz_t)) w hwU).trans (le_max_right _ _)
  exact hle.trans (Finset.single_le_sum (fun x _ ↦ le_max_left 0 (M x)) hz_t)

/-- When `f` is meromorphic on `G ⊇ {z : ℂ | 0 ≤ z.im}`, the angular inner integral of
`uhpAhlforsShimizu` is interval integrable in `t` on `[1, r]`. -/
theorem intervalIntegrable_uhpAhlforsShimizu_inner {f : ℂ → ℂ} {G : Set ℂ}
    (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf : MeromorphicOn f G) {r : ℝ} (hr : 1 ≤ r) :
    IntervalIntegrable (fun t : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi,
      Complex.sphericalDeriv f ((t : ℂ) * Complex.exp (θ * Complex.I)) ^ 2 * Real.sin θ)
      volume 1 r := by
  let K : Set ℂ := closedBall (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) r).inter_right
      (isClosed_le continuous_const Complex.continuous_im)
  have hKG : K ⊆ G := fun z hz ↦ hG hz.2
  obtain ⟨M, _, hM⟩ := exists_bound_sphericalDeriv_on_compact hK hKG hf
  let g : ℂ → ℝ := fun z ↦ if z ∈ {z : ℂ | 0 ≤ z.im} then Complex.sphericalDeriv f z else 0
  have hg_meas : Measurable g := measurable_sphericalDeriv_on_uhp hG hf
  let F : ℝ × ℝ → ℝ := fun p ↦
    Complex.sphericalDeriv f ((p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) ^ 2 * Real.sin p.2
  let Fm : ℝ × ℝ → ℝ := fun p ↦
    g ((p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) ^ 2 * Real.sin p.2
  have hmap_cont : Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) :=
    (Complex.continuous_ofReal.comp continuous_fst).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul
        continuous_const))
  have hFm_meas : Measurable Fm :=
    ((hg_meas.comp hmap_cont.measurable).pow_const 2).mul
      (Real.continuous_sin.measurable.comp measurable_snd)
  let S₁ : Set ℝ := Icc 1 r
  let S₂ : Set ℝ := Icc 0 Real.pi
  have hS_fin : (volume.prod volume) (S₁ ×ˢ S₂) ≠ ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne
  have hmem_K : ∀ p ∈ S₁ ×ˢ S₂, (p.1 : ℂ) * Complex.exp (p.2 * Complex.I) ∈ K := by
    intro ⟨t, θ⟩ ⟨ht, hθ⟩
    have ht0 : 0 ≤ t := zero_le_one.trans ht.1
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right, norm_mul, Complex.norm_of_nonneg ht0,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ht.2
    · rw [mem_ofPred_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]
      exact mul_nonneg ht0 (Real.sin_nonneg_of_mem_Icc hθ)
  have hFm_bdd : ∀ᵐ p ∂((volume.prod volume).restrict (S₁ ×ˢ S₂)), ‖Fm p‖ ≤ M ^ 2 := by
    refine ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Icc) fun p hp ↦ ?_
    have hzK := hmem_K p hp
    have hg_eq : g ((p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) =
        Complex.sphericalDeriv f ((p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) := by
      dsimp only [g]
      exact ite_eq_left hzK.2
    rw [show Fm p = F p from by dsimp only [Fm, F]; rw [hg_eq] ]
    have hsd_nn : 0 ≤ Complex.sphericalDeriv f ((p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) :=
      Complex.sphericalDeriv_nonneg _ _
    have hsd_le : Complex.sphericalDeriv f ((p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) ≤ M :=
      hM _ hzK
    have hsin_nn : 0 ≤ Real.sin p.2 := Real.sin_nonneg_of_mem_Icc hp.2
    have hsin_le : Real.sin p.2 ≤ 1 := Real.sin_le_one p.2
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hsin_nn)]
    calc Complex.sphericalDeriv f ((p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) ^ 2 * Real.sin p.2
        ≤ M ^ 2 * 1 := by gcongr
      _ = M ^ 2 := mul_one _
  have hFm_int : IntegrableOn Fm (S₁ ×ˢ S₂) (volume.prod volume) :=
    Measure.integrableOn_of_bounded hS_fin hFm_meas.aestronglyMeasurable hFm_bdd
  have hF_int : IntegrableOn F (S₁ ×ˢ S₂) (volume.prod volume) := by
    refine hFm_int.congr_fun (fun p hp ↦ ?_) (measurableSet_Icc.prod measurableSet_Icc)
    have hzK := hmem_K p hp
    dsimp only [Fm, F, g]
    rw [ite_eq_left hzK.2]
  rw [IntegrableOn, ← Measure.prod_restrict] at hF_int
  have hprod : IntegrableOn (fun t : ℝ ↦ ∫ θ in S₂, F (t, θ)) S₁ volume :=
    hF_int.integral_prod_left
  have h_eq : ∀ t : ℝ, (∫ θ in S₂, F (t, θ)) = ∫ θ in (0 : ℝ)..Real.pi, F (t, θ) := fun t ↦ by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Icc_eq_integral_Ioc]
  simp_rw [h_eq] at hprod
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr]
  exact hprod.mono_set Ioc_subset_Icc_self

/-- When `f` is meromorphic on `G ⊇ {z : ℂ | 0 ≤ z.im}`, the outer integrand of
`uhpAhlforsShimizu` is interval integrable on `[1, r]`. -/
theorem intervalIntegrable_uhpAhlforsShimizu {f : ℂ → ℂ} {G : Set ℂ}
    (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf : MeromorphicOn f G) {r : ℝ} (hr : 1 ≤ r) :
    IntervalIntegrable (fun t : ℝ ↦ (1 / t - t / r ^ 2) *
      (∫ θ in (0 : ℝ)..Real.pi,
        Complex.sphericalDeriv f ((t : ℂ) * Complex.exp (θ * Complex.I)) ^ 2 * Real.sin θ) *
      t) volume 1 r := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 / t - t / r ^ 2) * t) (uIcc 1 r) := by
    refine ContinuousOn.mul (ContinuousOn.sub ?_ (continuous_id.div_const _).continuousOn)
      continuousOn_id
    exact continuousOn_const.div continuousOn_id fun t ht ↦ by
      rw [uIcc_of_le hr] at ht
      exact (zero_lt_one.trans_le ht.1).ne'
  simpa [mul_assoc, mul_comm, mul_left_comm] using
    (intervalIntegrable_uhpAhlforsShimizu_inner hG hf hr).continuousOn_mul hcont

/-- Monotonicity of `uhpAhlforsShimizu f` on `[1, ∞)` for any function meromorphic on a domain
`G ⊇ {z : ℂ | 0 ≤ z.im}`. -/
theorem monotoneOn_uhpAhlforsShimizu_of_meromorphicOn {f : ℂ → ℂ} {G : Set ℂ}
    (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf : MeromorphicOn f G) :
    MonotoneOn (uhpAhlforsShimizu f) (Set.Ici 1) :=
  monotoneOn_uhpAhlforsShimizu f fun _ hr ↦ intervalIntegrable_uhpAhlforsShimizu hG hf hr

end AhlforsShimizu

/-! ### Section 4: Integrability and Subadditivity Properties -/

section Subadditivity

/-- Restriction of a meromorphic function on `G ⊇ {z : ℂ | 0 ≤ z.im}` to `ℝ` has
interval integrable `posLog ‖f (t : ℂ)‖` over any compact interval. -/
theorem intervalIntegrable_posLog_norm_ofReal {f : ℂ → ℂ} {G : Set ℂ}
    (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf : MeromorphicOn f G) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.posLog ‖f (t : ℂ)‖) volume a b := by
  have hm : MeromorphicOn (fun t : ℝ ↦ f (t : ℂ)) [[a, b]] := fun t _ ↦
    (hf (t : ℂ) (hG (by simp))).comp_analyticAt (Complex.ofRealCLM.analyticAt t)
  exact hm.intervalIntegrable_posLog_norm

/-- Restriction of `t ↦ f ((-t : ℝ) : ℂ)` for `f` meromorphic on `G ⊇ {z : ℂ | 0 ≤ z.im}` has
interval integrable `posLog ‖f ((-t : ℝ) : ℂ)‖` over any compact interval. -/
theorem intervalIntegrable_posLog_norm_neg_ofReal {f : ℂ → ℂ} {G : Set ℂ}
    (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf : MeromorphicOn f G) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.posLog ‖f ((-t : ℝ) : ℂ)‖) volume a b := by
  have hm : MeromorphicOn (f ∘ fun s : ℝ ↦ -(s : ℂ)) [[a, b]] := fun t _ ↦
    MeromorphicAt.comp_analyticAt (f := f) (g := fun s : ℝ ↦ -(s : ℂ))
      (hf (-(t : ℂ)) (hG (by simp))) ((Complex.ofRealCLM.analyticAt t).neg)
  simpa [Function.comp_def] using hm.intervalIntegrable_posLog_norm

/-- Interval integrability of the integrand of `uhpProximityReal f r` for `1 ≤ r` when `f` is
meromorphic on `G ⊇ {z : ℂ | 0 ≤ z.im}`. -/
theorem intervalIntegrable_uhpProximityReal {f : ℂ → ℂ} {G : Set ℂ}
    (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf : MeromorphicOn f G) {r : ℝ} (hr : 1 ≤ r) :
    IntervalIntegrable (fun t : ℝ ↦
      (1 / t ^ 2 - 1 / r ^ 2) * (Real.posLog ‖f (t : ℂ)‖ + Real.posLog ‖f ((-t : ℝ) : ℂ)‖))
      volume 1 r :=
  ((intervalIntegrable_posLog_norm_ofReal hG hf 1 r).add
    (intervalIntegrable_posLog_norm_neg_ofReal hG hf 1 r)).continuousOn_mul
    (continuousOn_uhpRealKernel hr)

/-- Interval integrability of `θ ↦ Real.posLog ‖f ((r : ℂ) * Complex.exp (θ * Complex.I))‖` on
`[0, π]` for `0 ≤ r` when `f` is meromorphic on `G ⊇ {z : ℂ | 0 ≤ z.im}`. -/
theorem intervalIntegrable_posLog_norm_upperArc {f : ℂ → ℂ} {G : Set ℂ}
    (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf : MeromorphicOn f G) {r : ℝ} (hr : 0 ≤ r) :
    IntervalIntegrable
      (fun θ : ℝ ↦ Real.posLog ‖f ((r : ℂ) * Complex.exp (θ * Complex.I))‖)
      volume 0 Real.pi := by
  have hm : MeromorphicOn (f ∘ circleMap 0 r) [[0, Real.pi]] := by
    intro θ hθ
    rw [uIcc_of_le Real.pi_pos.le] at hθ
    have hz_mem : circleMap 0 r θ ∈ G := by
      refine hG ?_
      rw [mem_ofPred_eq, circleMap, zero_add, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
      exact mul_nonneg hr (Real.sin_nonneg_of_mem_Icc hθ)
    exact (hf _ hz_mem).comp_analyticAt (f := f) (analyticOnNhd_circleMap 0 r θ (mem_univ θ))
  simpa [Function.comp_def, circleMap] using hm.intervalIntegrable_posLog_norm

/-- Interval integrability of the integrand of `uhpProximityArc f r` for `0 ≤ r` when `f` is
meromorphic on `G ⊇ {z : ℂ | 0 ≤ z.im}`. -/
theorem intervalIntegrable_uhpProximityArc {f : ℂ → ℂ} {G : Set ℂ}
    (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf : MeromorphicOn f G) {r : ℝ} (hr : 0 ≤ r) :
    IntervalIntegrable
      (fun θ : ℝ ↦ Real.posLog ‖f ((r : ℂ) * Complex.exp (θ * Complex.I))‖ * Real.sin θ)
      volume 0 Real.pi :=
  (intervalIntegrable_posLog_norm_upperArc hG hf hr).mul_continuousOn continuousOn_sin

private lemma uhpProximityReal_le_add_const_of_integrable {f₀ f₁ f₂ : ℂ → ℂ} {r c : ℝ}
    (hr : 1 ≤ r)
    (hi0 : IntervalIntegrable (fun t : ℝ ↦ (1 / t ^ 2 - 1 / r ^ 2) *
      (Real.posLog ‖f₀ (t : ℂ)‖ + Real.posLog ‖f₀ ((-t : ℝ) : ℂ)‖)) volume 1 r)
    (hi1 : IntervalIntegrable (fun t : ℝ ↦ (1 / t ^ 2 - 1 / r ^ 2) *
      (Real.posLog ‖f₁ (t : ℂ)‖ + Real.posLog ‖f₁ ((-t : ℝ) : ℂ)‖)) volume 1 r)
    (hi2 : IntervalIntegrable (fun t : ℝ ↦ (1 / t ^ 2 - 1 / r ^ 2) *
      (Real.posLog ‖f₂ (t : ℂ)‖ + Real.posLog ‖f₂ ((-t : ℝ) : ℂ)‖)) volume 1 r)
    (hpw : ∀ z : ℂ, Real.posLog ‖f₀ z‖ ≤ Real.posLog ‖f₁ z‖ + Real.posLog ‖f₂ z‖ + c) :
    uhpProximityReal f₀ r ≤
      uhpProximityReal f₁ r + uhpProximityReal f₂ r + (2 / Real.pi) * (1 - 1 / r) ^ 2 * c := by
  have hi_const : IntervalIntegrable
      (fun t : ℝ ↦ (1 / t ^ 2 - 1 / r ^ 2) * (2 * c)) volume 1 r :=
    (continuousOn_uhpRealKernel hr).intervalIntegrable.mul_const _
  have hconst_eval :
      (1 / Real.pi) * ∫ t in (1 : ℝ)..r, (1 / t ^ 2 - 1 / r ^ 2) * (2 * c) =
        (2 / Real.pi) * (1 - 1 / r) ^ 2 * c := by
    rw [intervalIntegral.integral_mul_const, integral_uhpRealKernel hr]
    ring
  rw [← hconst_eval, uhpProximityReal_def, uhpProximityReal_def, uhpProximityReal_def,
    ← mul_add, ← mul_add, ← intervalIntegral.integral_add hi1 hi2,
    ← intervalIntegral.integral_add (hi1.add hi2) hi_const]
  refine mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on hr hi0 ((hi1.add hi2).add hi_const) fun t ht ↦ ?_)
    (by positivity)
  have ht_pos : 0 < t := zero_lt_one.trans_le ht.1
  have hker : 0 ≤ 1 / t ^ 2 - 1 / r ^ 2 := by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (sq_pos_of_pos ht_pos) (sq_le_sq' (by linarith) ht.2)
  nlinarith [hpw (t : ℂ), hpw ((-t : ℝ) : ℂ)]

/-- Subadditivity of `uhpProximityReal` under multiplication, assuming interval integrability. -/
theorem uhpProximityReal_mul_le_of_integrable {f₁ f₂ : ℂ → ℂ} {r : ℝ} (hr : 1 ≤ r)
    (hi12 : IntervalIntegrable (fun t : ℝ ↦ (1 / t ^ 2 - 1 / r ^ 2) *
      (Real.posLog ‖(f₁ * f₂) (t : ℂ)‖ + Real.posLog ‖(f₁ * f₂) ((-t : ℝ) : ℂ)‖)) volume 1 r)
    (hi1 : IntervalIntegrable (fun t : ℝ ↦ (1 / t ^ 2 - 1 / r ^ 2) *
      (Real.posLog ‖f₁ (t : ℂ)‖ + Real.posLog ‖f₁ ((-t : ℝ) : ℂ)‖)) volume 1 r)
    (hi2 : IntervalIntegrable (fun t : ℝ ↦ (1 / t ^ 2 - 1 / r ^ 2) *
      (Real.posLog ‖f₂ (t : ℂ)‖ + Real.posLog ‖f₂ ((-t : ℝ) : ℂ)‖)) volume 1 r) :
    uhpProximityReal (f₁ * f₂) r ≤ uhpProximityReal f₁ r + uhpProximityReal f₂ r := by
  have h := uhpProximityReal_le_add_const_of_integrable (c := 0) hr hi12 hi1 hi2 fun z ↦ by
    simpa [Pi.mul_apply, norm_mul] using Real.posLog_mul (x := ‖f₁ z‖) (y := ‖f₂ z‖)
  simpa using h

/-- Subadditivity of `uhpProximityReal` under multiplication for functions meromorphic on
`G ⊇ {z : ℂ | 0 ≤ z.im}`. -/
theorem uhpProximityReal_mul_le {f₁ f₂ : ℂ → ℂ} {G : Set ℂ}
    (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf₁ : MeromorphicOn f₁ G) (hf₂ : MeromorphicOn f₂ G)
    {r : ℝ} (hr : 1 ≤ r) :
    uhpProximityReal (f₁ * f₂) r ≤ uhpProximityReal f₁ r + uhpProximityReal f₂ r :=
  uhpProximityReal_mul_le_of_integrable hr
    (intervalIntegrable_uhpProximityReal hG (hf₁.mul hf₂) hr)
    (intervalIntegrable_uhpProximityReal hG hf₁ hr)
    (intervalIntegrable_uhpProximityReal hG hf₂ hr)

/-- Subadditivity of `uhpProximityReal` under addition for `1 ≤ r`, assuming interval
integrability. -/
theorem uhpProximityReal_add_le_of_integrable {f₁ f₂ : ℂ → ℂ} {r : ℝ} (hr : 1 ≤ r)
    (hi12 : IntervalIntegrable (fun t : ℝ ↦ (1 / t ^ 2 - 1 / r ^ 2) *
      (Real.posLog ‖(f₁ + f₂) (t : ℂ)‖ + Real.posLog ‖(f₁ + f₂) ((-t : ℝ) : ℂ)‖)) volume 1 r)
    (hi1 : IntervalIntegrable (fun t : ℝ ↦ (1 / t ^ 2 - 1 / r ^ 2) *
      (Real.posLog ‖f₁ (t : ℂ)‖ + Real.posLog ‖f₁ ((-t : ℝ) : ℂ)‖)) volume 1 r)
    (hi2 : IntervalIntegrable (fun t : ℝ ↦ (1 / t ^ 2 - 1 / r ^ 2) *
      (Real.posLog ‖f₂ (t : ℂ)‖ + Real.posLog ‖f₂ ((-t : ℝ) : ℂ)‖)) volume 1 r) :
    uhpProximityReal (f₁ + f₂) r ≤
      uhpProximityReal f₁ r + uhpProximityReal f₂ r + Real.log 2 := by
  have h := uhpProximityReal_le_add_const_of_integrable hr hi12 hi1 hi2 fun z ↦
    Real.posLog_norm_add_le (f₁ z) (f₂ z)
  refine h.trans ?_
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have h01 : 0 ≤ 1 - 1 / r := sub_nonneg.mpr ((div_le_one hr_pos).mpr hr)
  have h10 : 1 - 1 / r ≤ 1 := by linarith [div_nonneg zero_le_one hr_pos.le]
  have hsq : (1 - 1 / r) ^ 2 ≤ 1 := by nlinarith
  have hpi : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr Real.two_le_pi
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hcoeff : (2 / Real.pi) * (1 - 1 / r) ^ 2 ≤ 1 :=
    (mul_le_mul hpi hsq (sq_nonneg _) (by positivity)).trans_eq (mul_one _)
  nlinarith

/-- Subadditivity of `uhpProximityReal` under addition for `1 ≤ r` and functions meromorphic on
`G ⊇ {z : ℂ | 0 ≤ z.im}`. -/
theorem uhpProximityReal_add_le {f₁ f₂ : ℂ → ℂ} {G : Set ℂ}
    (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf₁ : MeromorphicOn f₁ G) (hf₂ : MeromorphicOn f₂ G)
    {r : ℝ} (hr : 1 ≤ r) :
    uhpProximityReal (f₁ + f₂) r ≤
      uhpProximityReal f₁ r + uhpProximityReal f₂ r + Real.log 2 :=
  uhpProximityReal_add_le_of_integrable hr
    (intervalIntegrable_uhpProximityReal hG (hf₁.add hf₂) hr)
    (intervalIntegrable_uhpProximityReal hG hf₁ hr)
    (intervalIntegrable_uhpProximityReal hG hf₂ hr)

private lemma uhpProximityArc_le_add_const_of_integrable {f₀ f₁ f₂ : ℂ → ℂ} {r c : ℝ}
    (hr : 0 ≤ r)
    (hi0 : IntervalIntegrable (fun θ : ℝ ↦
      Real.posLog ‖f₀ ((r : ℂ) * Complex.exp (θ * Complex.I))‖ * Real.sin θ) volume 0 Real.pi)
    (hi1 : IntervalIntegrable (fun θ : ℝ ↦
      Real.posLog ‖f₁ ((r : ℂ) * Complex.exp (θ * Complex.I))‖ * Real.sin θ) volume 0 Real.pi)
    (hi2 : IntervalIntegrable (fun θ : ℝ ↦
      Real.posLog ‖f₂ ((r : ℂ) * Complex.exp (θ * Complex.I))‖ * Real.sin θ) volume 0 Real.pi)
    (hpw : ∀ z : ℂ, Real.posLog ‖f₀ z‖ ≤ Real.posLog ‖f₁ z‖ + Real.posLog ‖f₂ z‖ + c) :
    uhpProximityArc f₀ r ≤
      uhpProximityArc f₁ r + uhpProximityArc f₂ r + (4 / (Real.pi * r)) * c := by
  have hi_const : IntervalIntegrable (fun θ : ℝ ↦ c * Real.sin θ) volume 0 Real.pi :=
    (continuous_const.mul Real.continuous_sin).intervalIntegrable _ _
  have hconst_eval :
      (2 / (Real.pi * r)) * ∫ θ in (0 : ℝ)..Real.pi, c * Real.sin θ =
        (4 / (Real.pi * r)) * c := by
    rw [intervalIntegral.integral_const_mul, integral_sin]
    simp only [Real.cos_zero, Real.cos_pi, sub_neg_eq_add]
    ring
  rw [← hconst_eval, uhpProximityArc_def, uhpProximityArc_def, uhpProximityArc_def,
    ← mul_add, ← mul_add, ← intervalIntegral.integral_add hi1 hi2,
    ← intervalIntegral.integral_add (hi1.add hi2) hi_const]
  refine mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on Real.pi_pos.le hi0 ((hi1.add hi2).add hi_const)
      fun θ hθ ↦ ?_)
    (by positivity)
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
  nlinarith [hpw ((r : ℂ) * Complex.exp (θ * Complex.I))]

/-- Subadditivity of `uhpProximityArc` under multiplication for `0 ≤ r`, assuming interval
integrability. -/
theorem uhpProximityArc_mul_le_of_integrable {f₁ f₂ : ℂ → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hi12 : IntervalIntegrable (fun θ : ℝ ↦
      Real.posLog ‖(f₁ * f₂) ((r : ℂ) * Complex.exp (θ * Complex.I))‖ * Real.sin θ)
      volume 0 Real.pi)
    (hi1 : IntervalIntegrable (fun θ : ℝ ↦
      Real.posLog ‖f₁ ((r : ℂ) * Complex.exp (θ * Complex.I))‖ * Real.sin θ) volume 0 Real.pi)
    (hi2 : IntervalIntegrable (fun θ : ℝ ↦
      Real.posLog ‖f₂ ((r : ℂ) * Complex.exp (θ * Complex.I))‖ * Real.sin θ) volume 0 Real.pi) :
    uhpProximityArc (f₁ * f₂) r ≤ uhpProximityArc f₁ r + uhpProximityArc f₂ r := by
  have h := uhpProximityArc_le_add_const_of_integrable (c := 0) hr hi12 hi1 hi2 fun z ↦ by
    simpa [Pi.mul_apply, norm_mul] using Real.posLog_mul (x := ‖f₁ z‖) (y := ‖f₂ z‖)
  simpa using h

/-- Subadditivity of `uhpProximityArc` under multiplication for `0 ≤ r` and functions meromorphic
on `G ⊇ {z : ℂ | 0 ≤ z.im}`. -/
theorem uhpProximityArc_mul_le {f₁ f₂ : ℂ → ℂ} {G : Set ℂ}
    (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf₁ : MeromorphicOn f₁ G) (hf₂ : MeromorphicOn f₂ G)
    {r : ℝ} (hr : 0 ≤ r) :
    uhpProximityArc (f₁ * f₂) r ≤ uhpProximityArc f₁ r + uhpProximityArc f₂ r :=
  uhpProximityArc_mul_le_of_integrable hr
    (intervalIntegrable_uhpProximityArc hG (hf₁.mul hf₂) hr)
    (intervalIntegrable_uhpProximityArc hG hf₁ hr)
    (intervalIntegrable_uhpProximityArc hG hf₂ hr)

/-- Subadditivity of `uhpProximityArc` under addition for `4 / Real.pi ≤ r`, assuming interval
integrability. (The lower bound `4 / π ≤ r` is sharp, since `B(r; 1 + 1) = (4 / (π r)) log 2`.)
-/
theorem uhpProximityArc_add_le_of_integrable {f₁ f₂ : ℂ → ℂ} {r : ℝ} (hr : 4 / Real.pi ≤ r)
    (hi12 : IntervalIntegrable (fun θ : ℝ ↦
      Real.posLog ‖(f₁ + f₂) ((r : ℂ) * Complex.exp (θ * Complex.I))‖ * Real.sin θ)
      volume 0 Real.pi)
    (hi1 : IntervalIntegrable (fun θ : ℝ ↦
      Real.posLog ‖f₁ ((r : ℂ) * Complex.exp (θ * Complex.I))‖ * Real.sin θ) volume 0 Real.pi)
    (hi2 : IntervalIntegrable (fun θ : ℝ ↦
      Real.posLog ‖f₂ ((r : ℂ) * Complex.exp (θ * Complex.I))‖ * Real.sin θ) volume 0 Real.pi) :
    uhpProximityArc (f₁ + f₂) r ≤
      uhpProximityArc f₁ r + uhpProximityArc f₂ r + Real.log 2 := by
  have hr0 : 0 ≤ r := (div_nonneg (by norm_num) Real.pi_pos.le).trans hr
  have h := uhpProximityArc_le_add_const_of_integrable hr0 hi12 hi1 hi2 fun z ↦
    Real.posLog_norm_add_le (f₁ z) (f₂ z)
  refine h.trans ?_
  have hpr_pos : 0 < Real.pi * r :=
    mul_pos Real.pi_pos ((div_pos (by norm_num) Real.pi_pos).trans_le hr)
  have hdiv : 4 / (Real.pi * r) ≤ 1 := (div_le_one hpr_pos).mpr ((div_le_iff₀' Real.pi_pos).mp hr)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  nlinarith

/-- Subadditivity of `uhpProximityArc` under addition for `4 / Real.pi ≤ r` and functions
meromorphic on `G ⊇ {z : ℂ | 0 ≤ z.im}`. -/
theorem uhpProximityArc_add_le {f₁ f₂ : ℂ → ℂ} {G : Set ℂ}
    (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf₁ : MeromorphicOn f₁ G) (hf₂ : MeromorphicOn f₂ G)
    {r : ℝ} (hr : 4 / Real.pi ≤ r) :
    uhpProximityArc (f₁ + f₂) r ≤
      uhpProximityArc f₁ r + uhpProximityArc f₂ r + Real.log 2 :=
  have hr0 : 0 ≤ r := (div_nonneg (by norm_num) Real.pi_pos.le).trans hr
  uhpProximityArc_add_le_of_integrable hr
    (intervalIntegrable_uhpProximityArc hG (hf₁.add hf₂) hr0)
    (intervalIntegrable_uhpProximityArc hG hf₁ hr0)
    (intervalIntegrable_uhpProximityArc hG hf₂ hr0)

/-- Subadditivity of `uhpCharacteristic` under multiplication for `1 ≤ r`. -/
theorem uhpCharacteristic_mul_le {f₁ f₂ : ℂ → ℂ} {G : Set ℂ}
    (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf₁ : MeromorphicOn f₁ G) (hf₂ : MeromorphicOn f₂ G)
    {r : ℝ} (hr : 1 ≤ r) :
    uhpCharacteristic (f₁ * f₂) G r ≤
      uhpCharacteristic f₁ G r + uhpCharacteristic f₂ G r := by
  have hA := uhpProximityReal_mul_le hG hf₁ hf₂ hr
  have hB := uhpProximityArc_mul_le hG hf₁ hf₂ (zero_le_one.trans hr)
  have hC := uhpCounting_mul_le hG hf₁ hf₂ hr
  simp only [uhpCharacteristic_def]
  linarith

/-- Subadditivity of `uhpCharacteristic` under addition for `1 ≤ r` (in particular for
`4 / Real.pi ≤ r`), with error bound `+ 2 * Real.log 2`. -/
theorem uhpCharacteristic_add_le {f₁ f₂ : ℂ → ℂ} {G : Set ℂ}
    (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf₁ : MeromorphicOn f₁ G) (hf₂ : MeromorphicOn f₂ G)
    {r : ℝ} (hr : 1 ≤ r) :
    uhpCharacteristic (f₁ + f₂) G r ≤
      uhpCharacteristic f₁ G r + uhpCharacteristic f₂ G r + 2 * Real.log 2 := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hr_ne : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have hA := uhpProximityReal_le_add_const_of_integrable hr
    (intervalIntegrable_uhpProximityReal hG (hf₁.add hf₂) hr)
    (intervalIntegrable_uhpProximityReal hG hf₁ hr)
    (intervalIntegrable_uhpProximityReal hG hf₂ hr)
    (fun z ↦ Real.posLog_norm_add_le (f₁ z) (f₂ z))
  have hB := uhpProximityArc_le_add_const_of_integrable hr0
    (intervalIntegrable_uhpProximityArc hG (hf₁.add hf₂) hr0)
    (intervalIntegrable_uhpProximityArc hG hf₁ hr0)
    (intervalIntegrable_uhpProximityArc hG hf₂ hr0)
    (fun z ↦ Real.posLog_norm_add_le (f₁ z) (f₂ z))
  have hC := uhpCounting_add_le hG hf₁ hf₂ hr
  have hid : (2 / Real.pi) * (1 - 1 / r) ^ 2 * Real.log 2 + (4 / (Real.pi * r)) * Real.log 2 =
      (2 / Real.pi) * (1 + 1 / r ^ 2) * Real.log 2 := by
    field_simp [hr_ne, Real.pi_ne_zero]
    ring
  have h1 : 1 + 1 / r ^ 2 ≤ 2 := by
    have hsq : 1 ≤ r ^ 2 := one_le_pow₀ hr
    linarith [one_div_le_one_div_of_le zero_lt_one hsq, show (1 : ℝ) / 1 = 1 from one_div_one]
  have h4pi : 4 / Real.pi ≤ 2 := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith [Real.two_le_pi]
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have herr : (2 / Real.pi) * (1 + 1 / r ^ 2) * Real.log 2 ≤ 2 * Real.log 2 := by
    calc (2 / Real.pi) * (1 + 1 / r ^ 2) * Real.log 2
        ≤ (2 / Real.pi) * 2 * Real.log 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1 (div_nonneg (by norm_num) Real.pi_pos.le)) hlog2
      _ = (4 / Real.pi) * Real.log 2 := by ring
      _ ≤ 2 * Real.log 2 := mul_le_mul_of_nonneg_right h4pi hlog2
  simp only [uhpCharacteristic_def]
  linarith [hA, hB, hC, hid, herr]

/-- Subadditivity of `uhpCharacteristic` under addition for `1 ≤ r` (in particular for
`4 / Real.pi ≤ r`), with error bound `+ 3 * Real.log 2`. -/
theorem uhpCharacteristic_add_le_three_log_two {f₁ f₂ : ℂ → ℂ} {G : Set ℂ}
    (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) (hf₁ : MeromorphicOn f₁ G) (hf₂ : MeromorphicOn f₂ G)
    {r : ℝ} (hr : 1 ≤ r) :
    uhpCharacteristic (f₁ + f₂) G r ≤
      uhpCharacteristic f₁ G r + uhpCharacteristic f₂ G r + 3 * Real.log 2 := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  linarith [uhpCharacteristic_add_le hG hf₁ hf₂ hr]

end Subadditivity

/-! ### Section 5: Canonical Benchmark Example -/

section Benchmark

/-- On the open neighborhood `G = {z : ℂ | -1 < z.im}` of `{z : ℂ | 0 ≤ z.im}`, the function
`z ↦ (z - 2 * I)⁻¹` has pole multiplicity `1` at `2 * I` and `0` elsewhere. -/
theorem uhpPoleMult_inv_sub_two_I (w : ℂ) :
    uhpPoleMult (fun z : ℂ ↦ (z - 2 * Complex.I)⁻¹) {z : ℂ | -1 < z.im} w =
      if w = 2 * Complex.I then 1 else 0 := by
  let f : ℂ → ℂ := fun z ↦ (z - 2 * Complex.I)⁻¹
  let G : Set ℂ := {z : ℂ | -1 < z.im}
  by_cases hw : w = 2 * Complex.I
  · subst hw
    have hf : MeromorphicOn f G := (MeromorphicOn.id.sub (MeromorphicOn.const _)).inv
    have hmem : (2 * Complex.I) ∈ G := by simp [G]; norm_num
    have hord1 : meromorphicOrderAt (fun z : ℂ ↦ z - 2 * Complex.I) (2 * Complex.I) = (1 : ℤ) :=
      (meromorphicOrderAt_eq_int_iff (by fun_prop)).mpr
        ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero, Filter.Eventually.of_forall fun z ↦ by simp⟩
    have hord : meromorphicOrderAt f (2 * Complex.I) = (-1 : ℤ) := by
      change meromorphicOrderAt (fun z : ℂ ↦ z - 2 * Complex.I)⁻¹ (2 * Complex.I) = (-1 : ℤ)
      rw [meromorphicOrderAt_inv, hord1]
      rfl
    have hdiv : divisor f G (2 * Complex.I) = -1 := by
      rw [divisor_apply hf hmem, hord]
      rfl
    simp only [↓reduceIte]
    change uhpPoleMult f G (2 * Complex.I) = 1
    rw [uhpPoleMult_def, hdiv]
    norm_num
  · rw [ite_eq_right hw]
    exact uhpPoleMult_eq_zero_of_analyticAt
      ((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hw))

/-- Unintegrated counting function of `z ↦ (z - 2 * I)⁻¹` on `{z : ℂ | -1 < z.im}`. -/
theorem uhpCountingUnint_inv_sub_two_I (r : ℝ) :
    uhpCountingUnint (fun z : ℂ ↦ (z - 2 * Complex.I)⁻¹) {z : ℂ | -1 < z.im} r =
      if 2 ≤ r then 1 else 0 := by
  let f : ℂ → ℂ := fun z ↦ (z - 2 * Complex.I)⁻¹
  let G : Set ℂ := {z : ℂ | -1 < z.im}
  rw [uhpCountingUnint_eq_sum_of_subset f G r (s := {2 * Complex.I}) fun w hw ↦ ?_]
  · have him : (2 * Complex.I).im = 2 := by simp
    have hpm : uhpPoleMult f G (2 * Complex.I) = 1 := by
      simpa [f, G] using uhpPoleMult_inv_sub_two_I (2 * Complex.I)
    simp [him, hpm]
  · simp only [Finset.mem_coe, Finset.mem_singleton]
    by_contra hne
    have h0 := uhpPoleMult_inv_sub_two_I w
    rw [ite_eq_right hne] at h0
    exact hw.2.2.2.ne' h0

/-- Exact evaluation of `uhpCounting` for `z ↦ (z - 2 * I)⁻¹` on `{z : ℂ | -1 < z.im}` and
`1 ≤ r`. -/
theorem uhpCounting_inv_sub_two_I {r : ℝ} (hr : 1 ≤ r) :
    uhpCounting (fun z : ℂ ↦ (z - 2 * Complex.I)⁻¹) {z : ℂ | -1 < z.im} r =
      if 2 < r then 1 - 4 / r ^ 2 else 0 := by
  let f : ℂ → ℂ := fun z ↦ (z - 2 * Complex.I)⁻¹
  let G : Set ℂ := {z : ℂ | -1 < z.im}
  have hG : {z : ℂ | 0 ≤ z.im} ⊆ G := fun z hz ↦ by
    rw [mem_ofPred_eq] at hz ⊢
    linarith
  rw [uhpCounting_eq_finsum f hG hr, finsum_eq_sum_of_support_subset _ (s := {2 * Complex.I})]
  · have him : (2 * Complex.I).im = 2 := by simp
    have hpm : uhpPoleMult f G (2 * Complex.I) = 1 := by
      simpa [f, G] using uhpPoleMult_inv_sub_two_I (2 * Complex.I)
    simp only [Finset.sum_singleton, him, hpm, Nat.cast_one, one_mul,
      show (0 : ℝ) < 2 from by norm_num, show (1 : ℝ) < 2 from by norm_num, true_and, norm_mul,
      Complex.norm_ofNat, Complex.norm_I, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      div_self]
    split_ifs <;> ring
  · intro w hw
    simp only [Finset.coe_singleton, mem_singleton_iff, Function.mem_support] at hw ⊢
    by_contra hne
    have h0 := uhpPoleMult_inv_sub_two_I w
    rw [ite_eq_right hne] at h0
    simp [f, G, h0] at hw

end Benchmark

end PaperLib.ValueDistribution
