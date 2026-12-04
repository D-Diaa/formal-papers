/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Sobolev Integral Peano Remainders for Time Discretizations

Banach-valued integral Peano representations and $L^1$ truncation bounds on nonuniform temporal
meshes for curves $g \colon \mathbb{R} \to F$ with integrable weak derivatives
(`TauCeti.HasWeakLineDerivOn` in direction `1`): $W^{1,1}$ fundamental-theorem-of-calculus bounds,
$W^{2,1}$ Backward Euler divided-difference and midpoint-average Peano bounds, $W^{3,1}$
Crank–Nicolson divided-difference Peano bounds, $W^{2,1}$ nonuniform two-step linear extrapolation
bounds, and exact nonuniform mesh integral telescoping.

## Main declarations

* `NumericalAnalysis.SobolevTruncation.sub_eq_intervalIntegral_of_hasWeakLineDerivOn`,
  `NumericalAnalysis.SobolevTruncation.norm_sub_le_setIntegral_of_hasWeakLineDerivOn`.
* `NumericalAnalysis.SobolevTruncation.diffQuot_sub_right_eq_peano`,
  `NumericalAnalysis.SobolevTruncation.norm_diffQuot_sub_right_le`.
* `NumericalAnalysis.SobolevTruncation.midpointAvg_sub_eval_eq_peano`,
  `NumericalAnalysis.SobolevTruncation.norm_midpointAvg_sub_eval_le`.
* `NumericalAnalysis.SobolevTruncation.diffQuot_sub_midpoint_eq_peano`,
  `NumericalAnalysis.SobolevTruncation.norm_diffQuot_sub_midpoint_le`.
* `NumericalAnalysis.SobolevTruncation.nonuniformExtrap_sub_midpoint_eq_peano`,
  `NumericalAnalysis.SobolevTruncation.norm_nonuniformExtrap_sub_midpoint_le`.
* `NumericalAnalysis.SobolevTruncation.sum_setIntegral_Ioo_mesh_eq`.
-/

public section

open MeasureTheory Set Filter intervalIntegral
open scoped BigOperators Interval

namespace NumericalAnalysis.SobolevTruncation

/-! ### 1. Exact Sobolev Peano Integral Identities and $L^1$ Bounds -/

section PeanoBounds

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma mono_hasWeakLineDerivOn_Ioo {a b c d : ℝ} {u u' : ℝ → F}
    (h : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u u' 1)
    (hac : a ≤ c) (hdb : d ≤ b) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo c d, isOpen_Ioo⟩ u u' 1 :=
  h.mono (Ω' := ⟨Ioo c d, isOpen_Ioo⟩) (Ioo_subset_Ioo hac hdb)

private lemma norm_intervalIntegral_weight_le {a b C : ℝ} {w : ℝ → ℝ} {g : ℝ → F}
    (hab : a ≤ b) (hw_nn : ∀ s ∈ Icc a b, 0 ≤ w s)
    (hw_le : ∀ s ∈ Icc a b, w s ≤ C) (hg : IntegrableOn g (Ioo a b)) :
    ‖∫ s in a..b, w s • g s‖ ≤ C * ∫ s in Ioo a b, ‖g s‖ := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  have hgi : Integrable (fun s ↦ ‖g s‖) (volume.restrict (Ioo a b)) := hg.norm
  refine (MeasureTheory.norm_integral_le_of_norm_le (hgi.const_mul C) ?_).trans_eq
    (integral_const_mul C _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hsIcc : s ∈ Icc a b := Ioo_subset_Icc_self hs
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nn s hsIcc)]
  exact mul_le_mul_of_nonneg_right (hw_le s hsIcc) (norm_nonneg _)

private lemma setIntegral_Ioo_split {a m b : ℝ} {f : ℝ → ℝ}
    (ham : a ≤ m) (hmb : m ≤ b) (hf : IntegrableOn f (Ioo a b)) :
    (∫ s in Ioo a m, f s) + (∫ s in Ioo m b, f s) = ∫ s in Ioo a b, f s := by
  have h1 : IntervalIntegrable f volume a m :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ham).2
      (hf.mono_set (Ioo_subset_Ioo_right hmb))
  have h2 : IntervalIntegrable f volume m b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hmb).2
      (hf.mono_set (Ioo_subset_Ioo_left ham))
  have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
  rwa [intervalIntegral.integral_of_le ham, intervalIntegral.integral_of_le hmb,
    intervalIntegral.integral_of_le (ham.trans hmb),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo] at hadj

/-- Fundamental theorem of calculus for a continuous $W^{1,1}((a, b); F)$ curve:
`g t - g s = ∫ r in s..t, g₁ r` for all `s, t ∈ Icc a b`. -/
theorem sub_eq_intervalIntegral_of_hasWeakLineDerivOn {a b : ℝ} {g g₁ : ℝ → F}
    (hg : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ g g₁ 1)
    (hg₁ : IntegrableOn g₁ (Ioo a b)) (hgc : ContinuousOn g (Icc a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    g t - g s = ∫ r in s..t, g₁ r :=
  (hg.integral_eq_sub hg₁ hgc EventuallyEq.rfl hs ht).symm

/-- Pointwise $W^{1,1}((a, b); F)$ difference bound: `‖g t - g s‖ ≤ ∫ r in Ioo a b, ‖g₁ r‖`
for all `s, t ∈ Icc a b`. -/
theorem norm_sub_le_setIntegral_of_hasWeakLineDerivOn {a b : ℝ} {g g₁ : ℝ → F}
    (hg : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ g g₁ 1)
    (hg₁ : IntegrableOn g₁ (Ioo a b)) (hgc : ContinuousOn g (Icc a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖g t - g s‖ ≤ ∫ r in Ioo a b, ‖g₁ r‖ := by
  rw [sub_eq_intervalIntegral_of_hasWeakLineDerivOn hg hg₁ hgc hs ht,
    ← integral_Icc_eq_integral_Ioo]
  refine norm_integral_le_integral_norm_uIoc.trans (setIntegral_mono_set
    ((integrableOn_Icc_iff_integrableOn_Ioo (f := g₁) (a := a) (b := b)).2 hg₁).norm
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall ?_))
  exact uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)

private lemma expand_right_peano {a b : ℝ} {g g₁ g₂ : ℝ → F} (hab : a ≤ b)
    (hg : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ g g₁ 1)
    (hg₁_w : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ g₁ g₂ 1)
    (hg₁_int : IntegrableOn g₁ (Ioo a b)) (hg₂_int : IntegrableOn g₂ (Ioo a b))
    (hgc : ContinuousOn g (Icc a b)) (hg₁c : ContinuousOn g₁ (Icc a b)) :
    g b - g a = (b - a) • g₁ b - ∫ s in a..b, (s - a) • g₂ s := by
  have hftc := sub_eq_intervalIntegral_of_hasWeakLineDerivOn hg hg₁_int hgc
    (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  have hφ : ContDiff ℝ 1 (fun s : ℝ ↦ s - a) := contDiff_id.sub contDiff_const
  have hdφ : ∀ s, deriv (fun r : ℝ ↦ r - a) s = 1 := fun s ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ r - a) 1 s := (hasDerivAt_id s).sub_const a
    exact h1.deriv
  have hibp := hg₁_w.integral_deriv_smul_eq_sub hg₂_int hg₁c EventuallyEq.rfl hab hφ
  simp only [hdφ, one_smul, sub_self, zero_smul, sub_zero] at hibp
  exact hftc.trans hibp

private lemma expand_left_peano {a b : ℝ} {g g₁ g₂ : ℝ → F} (hab : a ≤ b)
    (hg : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ g g₁ 1)
    (hg₁_w : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ g₁ g₂ 1)
    (hg₁_int : IntegrableOn g₁ (Ioo a b)) (hg₂_int : IntegrableOn g₂ (Ioo a b))
    (hgc : ContinuousOn g (Icc a b)) (hg₁c : ContinuousOn g₁ (Icc a b)) :
    g b - g a = (b - a) • g₁ a + ∫ s in a..b, (b - s) • g₂ s := by
  have hftc := sub_eq_intervalIntegral_of_hasWeakLineDerivOn hg hg₁_int hgc
    (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  have hφ : ContDiff ℝ 1 (fun s : ℝ ↦ b - s) := contDiff_const.sub contDiff_id
  have hdφ : ∀ s, deriv (fun r : ℝ ↦ b - r) s = -1 := fun s ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ b - r) (0 - 1) s :=
      (hasDerivAt_const s b).sub (hasDerivAt_id s)
    rw [h1.deriv, zero_sub]
  have hibp := hg₁_w.integral_deriv_smul_eq_sub hg₂_int hg₁c EventuallyEq.rfl hab hφ
  simp only [hdφ, neg_one_smul, intervalIntegral.integral_neg, sub_self, zero_smul, zero_sub]
    at hibp
  rw [hftc]
  have hneg := congrArg Neg.neg hibp
  simpa [neg_neg, sub_eq_add_neg, add_comm] using hneg

/-- Exact $W^{2,1}((a, b); F)$ Peano representation of the Backward Euler divided-difference
defect: `(b - a)⁻¹ • (g b - g a) - g₁ b = -(b - a)⁻¹ • ∫ s in a..b, (s - a) • g₂ s`. -/
theorem diffQuot_sub_right_eq_peano {a b : ℝ} {g g₁ g₂ : ℝ → F} (hab : a < b)
    (hg : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ g g₁ 1)
    (hg₁_w : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ g₁ g₂ 1)
    (hg₁_int : IntegrableOn g₁ (Ioo a b)) (hg₂_int : IntegrableOn g₂ (Ioo a b))
    (hgc : ContinuousOn g (Icc a b)) (hg₁c : ContinuousOn g₁ (Icc a b)) :
    (b - a)⁻¹ • (g b - g a) - g₁ b = -(b - a)⁻¹ • ∫ s in a..b, (s - a) • g₂ s := by
  have hne : b - a ≠ 0 := (sub_pos.2 hab).ne'
  rw [expand_right_peano hab.le hg hg₁_w hg₁_int hg₂_int hgc hg₁c, smul_sub,
    inv_smul_smul₀ hne, sub_sub_cancel_left, neg_smul]

/-- $W^{2,1}((a, b); F)$ Backward Euler divided-difference truncation bound:
`‖(b - a)⁻¹ • (g b - g a) - g₁ b‖ ≤ ∫ s in Ioo a b, ‖g₂ s‖`. -/
theorem norm_diffQuot_sub_right_le {a b : ℝ} {g g₁ g₂ : ℝ → F} (hab : a < b)
    (hg : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ g g₁ 1)
    (hg₁_w : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ g₁ g₂ 1)
    (hg₁_int : IntegrableOn g₁ (Ioo a b)) (hg₂_int : IntegrableOn g₂ (Ioo a b))
    (hgc : ContinuousOn g (Icc a b)) (hg₁c : ContinuousOn g₁ (Icc a b)) :
    ‖(b - a)⁻¹ • (g b - g a) - g₁ b‖ ≤ ∫ s in Ioo a b, ‖g₂ s‖ := by
  have hpos : 0 < b - a := sub_pos.2 hab
  rw [diffQuot_sub_right_eq_peano hab hg hg₁_w hg₁_int hg₂_int hgc hg₁c, neg_smul, norm_neg,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hpos.le)]
  have hint := norm_intervalIntegral_weight_le (C := b - a) (w := fun s ↦ s - a) hab.le
    (fun s hs ↦ sub_nonneg.2 hs.1) (fun s hs ↦ sub_le_sub_right hs.2 a) hg₂_int
  exact (mul_le_mul_of_nonneg_left hint (inv_nonneg.2 hpos.le)).trans_eq
    (inv_mul_cancel_left₀ hpos.ne' _)

/-- Exact $W^{2,1}((a, b); F)$ Peano representation of the midpoint-average defect around
`m = (a + b) / 2`. -/
theorem midpointAvg_sub_eval_eq_peano {a b : ℝ} {g g₁ g₂ : ℝ → F} (hab : a < b)
    (hg : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ g g₁ 1)
    (hg₁_w : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ g₁ g₂ 1)
    (hg₁_int : IntegrableOn g₁ (Ioo a b)) (hg₂_int : IntegrableOn g₂ (Ioo a b))
    (hgc : ContinuousOn g (Icc a b)) (hg₁c : ContinuousOn g₁ (Icc a b)) :
    let m := (a + b) / 2
    (2 : ℝ)⁻¹ • (g b + g a) - g m =
      (2 : ℝ)⁻¹ • ((∫ s in m..b, (b - s) • g₂ s) + ∫ s in a..m, (s - a) • g₂ s) := by
  intro m
  have ham : a ≤ m := by dsimp [m]; linarith
  have hmb : m ≤ b := by dsimp [m]; linarith
  have hR := expand_left_peano hmb (mono_hasWeakLineDerivOn_Ioo hg ham le_rfl)
    (mono_hasWeakLineDerivOn_Ioo hg₁_w ham le_rfl)
    (hg₁_int.mono_set (Ioo_subset_Ioo_left ham))
    (hg₂_int.mono_set (Ioo_subset_Ioo_left ham))
    (hgc.mono (Icc_subset_Icc_left ham)) (hg₁c.mono (Icc_subset_Icc_left ham))
  have hL := expand_right_peano ham (mono_hasWeakLineDerivOn_Ioo hg le_rfl hmb)
    (mono_hasWeakLineDerivOn_Ioo hg₁_w le_rfl hmb)
    (hg₁_int.mono_set (Ioo_subset_Ioo_right hmb))
    (hg₂_int.mono_set (Ioo_subset_Ioo_right hmb))
    (hgc.mono (Icc_subset_Icc_right hmb)) (hg₁c.mono (Icc_subset_Icc_right hmb))
  have hlen : b - m = m - a := by dsimp [m]; ring
  have halg : (2 : ℝ)⁻¹ • (g b + g a) - g m = (2 : ℝ)⁻¹ • ((g b - g m) - (g m - g a)) := by
    module
  rw [halg, hR, hL, hlen]
  module

/-- $W^{2,1}((a, b); F)$ midpoint-average truncation bound:
`‖2⁻¹ • (g b + g a) - g ((a + b) / 2)‖ ≤ ((b - a) / 4) * ∫ s in Ioo a b, ‖g₂ s‖`. -/
theorem norm_midpointAvg_sub_eval_le {a b : ℝ} {g g₁ g₂ : ℝ → F} (hab : a < b)
    (hg : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ g g₁ 1)
    (hg₁_w : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ g₁ g₂ 1)
    (hg₁_int : IntegrableOn g₁ (Ioo a b)) (hg₂_int : IntegrableOn g₂ (Ioo a b))
    (hgc : ContinuousOn g (Icc a b)) (hg₁c : ContinuousOn g₁ (Icc a b)) :
    ‖(2 : ℝ)⁻¹ • (g b + g a) - g ((a + b) / 2)‖ ≤
      ((b - a) / 4) * ∫ s in Ioo a b, ‖g₂ s‖ := by
  have ham : a ≤ (a + b) / 2 := by linarith
  have hmb : (a + b) / 2 ≤ b := by linarith
  rw [midpointAvg_sub_eval_eq_peano hab hg hg₁_w hg₁_int hg₂_int hgc hg₁c, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  have h1 := norm_intervalIntegral_weight_le (C := (b - a) / 2) (w := fun s ↦ b - s) hmb
    (fun s hs ↦ sub_nonneg.2 hs.2) (fun s hs ↦ by linarith [hs.1])
    (hg₂_int.mono_set (Ioo_subset_Ioo_left ham))
  have h2 := norm_intervalIntegral_weight_le (C := (b - a) / 2) (w := fun s ↦ s - a) ham
    (fun s hs ↦ sub_nonneg.2 hs.1) (fun s hs ↦ by linarith [hs.2])
    (hg₂_int.mono_set (Ioo_subset_Ioo_right hmb))
  have hsum := (norm_add_le _ _).trans (add_le_add h1 h2)
  have hsplit := setIntegral_Ioo_split ham hmb hg₂_int.norm
  calc 2⁻¹ * ‖(∫ s in (a + b) / 2..b, (b - s) • g₂ s) + ∫ s in a..(a + b) / 2, (s - a) • g₂ s‖
      ≤ 2⁻¹ * (((b - a) / 2) * (∫ s in Ioo ((a + b) / 2) b, ‖g₂ s‖) +
          ((b - a) / 2) * ∫ s in Ioo a ((a + b) / 2), ‖g₂ s‖) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((b - a) / 4) * ((∫ s in Ioo a ((a + b) / 2), ‖g₂ s‖) +
          ∫ s in Ioo ((a + b) / 2) b, ‖g₂ s‖) := by ring
    _ = ((b - a) / 4) * ∫ s in Ioo a b, ‖g₂ s‖ := by rw [hsplit]

/-- Exact $W^{3,1}((a, b); F)$ Peano representation of the Crank–Nicolson divided-difference
defect around `m = (a + b) / 2`. -/
theorem diffQuot_sub_midpoint_eq_peano {a b : ℝ} {g g₁ g₂ g₃ : ℝ → F} (hab : a < b)
    (hg : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ g g₁ 1)
    (hg₁_w : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ g₁ g₂ 1)
    (hg₂_w : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ g₂ g₃ 1)
    (hg₁_int : IntegrableOn g₁ (Ioo a b)) (hg₂_int : IntegrableOn g₂ (Ioo a b))
    (hg₃_int : IntegrableOn g₃ (Ioo a b))
    (hgc : ContinuousOn g (Icc a b)) (hg₁c : ContinuousOn g₁ (Icc a b))
    (hg₂c : ContinuousOn g₂ (Icc a b)) :
    let m := (a + b) / 2
    (b - a)⁻¹ • (g b - g a) - g₁ m =
      (2 * (b - a))⁻¹ •
        ((∫ s in m..b, (b - s) ^ 2 • g₃ s) + ∫ s in a..m, (s - a) ^ 2 • g₃ s) := by
  intro m
  have ham : a ≤ m := by dsimp [m]; linarith
  have hmb : m ≤ b := by dsimp [m]; linarith
  have hne : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have hR := expand_left_peano hmb (mono_hasWeakLineDerivOn_Ioo hg ham le_rfl)
    (mono_hasWeakLineDerivOn_Ioo hg₁_w ham le_rfl)
    (hg₁_int.mono_set (Ioo_subset_Ioo_left ham))
    (hg₂_int.mono_set (Ioo_subset_Ioo_left ham))
    (hgc.mono (Icc_subset_Icc_left ham)) (hg₁c.mono (Icc_subset_Icc_left ham))
  have hL := expand_right_peano ham (mono_hasWeakLineDerivOn_Ioo hg le_rfl hmb)
    (mono_hasWeakLineDerivOn_Ioo hg₁_w le_rfl hmb)
    (hg₁_int.mono_set (Ioo_subset_Ioo_right hmb))
    (hg₂_int.mono_set (Ioo_subset_Ioo_right hmb))
    (hgc.mono (Icc_subset_Icc_right hmb)) (hg₁c.mono (Icc_subset_Icc_right hmb))
  have hφR : ContDiff ℝ 1 (fun s : ℝ ↦ -((b - s) ^ 2 / 2)) := by fun_prop
  have hdφR : ∀ s, deriv (fun r : ℝ ↦ -((b - r) ^ 2 / 2)) s = b - s := fun s ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ b - r) (0 - 1) s :=
      (hasDerivAt_const s b).sub (hasDerivAt_id s)
    have h2 : HasDerivAt (fun r : ℝ ↦ (b - r) ^ 2) ((2 : ℕ) * (b - s) ^ (2 - 1) * (0 - 1)) s :=
      h1.pow 2
    have h3 : HasDerivAt (fun r : ℝ ↦ -((b - r) ^ 2 / 2))
        (-(((2 : ℕ) * (b - s) ^ (2 - 1) * (0 - 1)) / 2)) s :=
      (h2.div_const 2).neg
    rw [h3.deriv]
    push_cast
    ring
  have hibpR := (mono_hasWeakLineDerivOn_Ioo hg₂_w ham le_rfl).integral_deriv_smul_eq_sub
    (hg₃_int.mono_set (Ioo_subset_Ioo_left ham)) (hg₂c.mono (Icc_subset_Icc_left ham))
    EventuallyEq.rfl hmb hφR
  simp only [hdφR, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    neg_zero, zero_smul, zero_add, neg_smul, intervalIntegral.integral_neg,
    sub_neg_eq_add] at hibpR
  have hφL : ContDiff ℝ 1 (fun s : ℝ ↦ (s - a) ^ 2 / 2) := by fun_prop
  have hdφL : ∀ s, deriv (fun r : ℝ ↦ (r - a) ^ 2 / 2) s = s - a := fun s ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ r - a) (1 - 0) s :=
      (hasDerivAt_id s).sub (hasDerivAt_const s a)
    have h2 : HasDerivAt (fun r : ℝ ↦ (r - a) ^ 2) ((2 : ℕ) * (s - a) ^ (2 - 1) * (1 - 0)) s :=
      h1.pow 2
    have h3 : HasDerivAt (fun r : ℝ ↦ (r - a) ^ 2 / 2)
        (((2 : ℕ) * (s - a) ^ (2 - 1) * (1 - 0)) / 2) s :=
      h2.div_const 2
    rw [h3.deriv]
    push_cast
    ring
  have hibpL := (mono_hasWeakLineDerivOn_Ioo hg₂_w le_rfl hmb).integral_deriv_smul_eq_sub
    (hg₃_int.mono_set (Ioo_subset_Ioo_right hmb)) (hg₂c.mono (Icc_subset_Icc_right hmb))
    EventuallyEq.rfl ham hφL
  simp only [hdφL, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    zero_smul, sub_zero] at hibpL
  have hsplit : g b - g a = (g b - g m) + (g m - g a) := (sub_add_sub_cancel _ _ _).symm
  have hlen1 : (b - m) + (m - a) = b - a := by ring
  have hlen2 : (b - m) ^ 2 / 2 = (m - a) ^ 2 / 2 := by dsimp [m]; ring
  have hpullR : ∫ x in m..b, ((b - x) ^ 2 / 2) • g₃ x =
      (2 : ℝ)⁻¹ • ∫ x in m..b, (b - x) ^ 2 • g₃ x := by
    rw [← intervalIntegral.integral_smul]
    exact intervalIntegral.integral_congr fun x _ ↦ by rw [smul_smul]; ring_nf
  have hpullL : ∫ x in a..m, ((x - a) ^ 2 / 2) • g₃ x =
      (2 : ℝ)⁻¹ • ∫ x in a..m, (x - a) ^ 2 • g₃ x := by
    rw [← intervalIntegral.integral_smul]
    exact intervalIntegral.integral_congr fun x _ ↦ by rw [smul_smul]; ring_nf
  rw [hsplit, hR, hL, hibpR, hibpL, hpullR, hpullL, hlen2]
  have hcomb :
      (b - m) • g₁ m + (((m - a) ^ 2 / 2) • g₂ m + (2 : ℝ)⁻¹ • ∫ x in m..b, (b - x) ^ 2 • g₃ x) +
        ((m - a) • g₁ m - (((m - a) ^ 2 / 2) • g₂ m -
          (2 : ℝ)⁻¹ • ∫ x in a..m, (x - a) ^ 2 • g₃ x)) =
      (b - a) • g₁ m + (2 : ℝ)⁻¹ •
        ((∫ x in m..b, (b - x) ^ 2 • g₃ x) + ∫ x in a..m, (x - a) ^ 2 • g₃ x) := by
    rw [← hlen1, add_smul]
    module
  rw [hcomb, smul_add, inv_smul_smul₀ hne, add_sub_cancel_left, smul_smul, ← mul_inv, mul_comm]

/-- $W^{3,1}((a, b); F)$ Crank–Nicolson divided-difference truncation bound:
`‖(b - a)⁻¹ • (g b - g a) - g₁ ((a + b) / 2)‖ ≤ ((b - a) / 8) * ∫ s in Ioo a b, ‖g₃ s‖`. -/
theorem norm_diffQuot_sub_midpoint_le {a b : ℝ} {g g₁ g₂ g₃ : ℝ → F} (hab : a < b)
    (hg : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ g g₁ 1)
    (hg₁_w : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ g₁ g₂ 1)
    (hg₂_w : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ g₂ g₃ 1)
    (hg₁_int : IntegrableOn g₁ (Ioo a b)) (hg₂_int : IntegrableOn g₂ (Ioo a b))
    (hg₃_int : IntegrableOn g₃ (Ioo a b))
    (hgc : ContinuousOn g (Icc a b)) (hg₁c : ContinuousOn g₁ (Icc a b))
    (hg₂c : ContinuousOn g₂ (Icc a b)) :
    ‖(b - a)⁻¹ • (g b - g a) - g₁ ((a + b) / 2)‖ ≤
      ((b - a) / 8) * ∫ s in Ioo a b, ‖g₃ s‖ := by
  have ham : a ≤ (a + b) / 2 := by linarith
  have hmb : (a + b) / 2 ≤ b := by linarith
  have hpos : 0 < b - a := sub_pos.2 hab
  rw [diffQuot_sub_midpoint_eq_peano hab hg hg₁_w hg₂_w hg₁_int hg₂_int hg₃_int hgc hg₁c hg₂c,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 := norm_intervalIntegral_weight_le (C := ((b - a) / 2) ^ 2)
    (w := fun s ↦ (b - s) ^ 2) hmb (fun s _ ↦ sq_nonneg _)
    (fun s hs ↦ by
      have h1s : 0 ≤ b - s := sub_nonneg.2 hs.2
      have h2s : b - s ≤ (b - a) / 2 := by linarith [hs.1]
      nlinarith)
    (hg₃_int.mono_set (Ioo_subset_Ioo_left ham))
  have h2 := norm_intervalIntegral_weight_le (C := ((b - a) / 2) ^ 2)
    (w := fun s ↦ (s - a) ^ 2) ham (fun s _ ↦ sq_nonneg _)
    (fun s hs ↦ by
      have h1s : 0 ≤ s - a := sub_nonneg.2 hs.1
      have h2s : s - a ≤ (b - a) / 2 := by linarith [hs.2]
      nlinarith)
    (hg₃_int.mono_set (Ioo_subset_Ioo_right hmb))
  have hsum := (norm_add_le _ _).trans (add_le_add h1 h2)
  have hsplit := setIntegral_Ioo_split ham hmb hg₃_int.norm
  have hsum' :
      ‖(∫ s in (a + b) / 2..b, (b - s) ^ 2 • g₃ s) + ∫ s in a..(a + b) / 2, (s - a) ^ 2 • g₃ s‖ ≤
        ((b - a) / 2) ^ 2 * ∫ s in Ioo a b, ‖g₃ s‖ := by
    refine hsum.trans_eq ?_
    rw [← hsplit, mul_add, add_comm]
  refine (mul_le_mul_of_nonneg_left hsum' (by positivity)).trans_eq ?_
  have hne : b - a ≠ 0 := hpos.ne'
  field_simp [hne]
  ring

/-- Exact $W^{2,1}((t₀, m₂); F)$ Peano representation of the nonuniform two-step linear
extrapolation defect at `m₂ = (t₁ + t₂) / 2` with step-ratio `r = (t₂ - t₁) / (t₁ - t₀)`. -/
theorem nonuniformExtrap_sub_midpoint_eq_peano {t₀ t₁ t₂ : ℝ} {g g₁ g₂ : ℝ → F}
    (ht01 : t₀ < t₁) (ht12 : t₁ < t₂)
    (hg : TauCeti.HasWeakLineDerivOn volume ⟨Ioo t₀ ((t₁ + t₂) / 2), isOpen_Ioo⟩ g g₁ 1)
    (hg₁_w : TauCeti.HasWeakLineDerivOn volume ⟨Ioo t₀ ((t₁ + t₂) / 2), isOpen_Ioo⟩ g₁ g₂ 1)
    (hg₁_int : IntegrableOn g₁ (Ioo t₀ ((t₁ + t₂) / 2)))
    (hg₂_int : IntegrableOn g₂ (Ioo t₀ ((t₁ + t₂) / 2)))
    (hgc : ContinuousOn g (Icc t₀ ((t₁ + t₂) / 2)))
    (hg₁c : ContinuousOn g₁ (Icc t₀ ((t₁ + t₂) / 2))) :
    let m₂ := (t₁ + t₂) / 2
    let r := (t₂ - t₁) / (t₁ - t₀)
    g m₂ - (1 + r / 2) • g t₁ + (r / 2) • g t₀ =
      (∫ s in t₁..m₂, (m₂ - s) • g₂ s) + (r / 2) • ∫ s in t₀..t₁, (s - t₀) • g₂ s := by
  intro m₂ r
  have ht1m : t₁ ≤ m₂ := by dsimp [m₂]; linarith
  have hne1 : t₁ - t₀ ≠ 0 := (sub_pos.2 ht01).ne'
  have hR := expand_left_peano ht1m (mono_hasWeakLineDerivOn_Ioo hg ht01.le le_rfl)
    (mono_hasWeakLineDerivOn_Ioo hg₁_w ht01.le le_rfl)
    (hg₁_int.mono_set (Ioo_subset_Ioo_left ht01.le))
    (hg₂_int.mono_set (Ioo_subset_Ioo_left ht01.le))
    (hgc.mono (Icc_subset_Icc_left ht01.le)) (hg₁c.mono (Icc_subset_Icc_left ht01.le))
  have hL := expand_right_peano ht01.le (mono_hasWeakLineDerivOn_Ioo hg le_rfl ht1m)
    (mono_hasWeakLineDerivOn_Ioo hg₁_w le_rfl ht1m)
    (hg₁_int.mono_set (Ioo_subset_Ioo_right ht1m))
    (hg₂_int.mono_set (Ioo_subset_Ioo_right ht1m))
    (hgc.mono (Icc_subset_Icc_right ht1m)) (hg₁c.mono (Icc_subset_Icc_right ht1m))
  have halg : g m₂ - (1 + r / 2) • g t₁ + (r / 2) • g t₀ =
      (g m₂ - g t₁) - (r / 2) • (g t₁ - g t₀) := by
    rw [add_smul, one_smul]
    module
  have hcancel : m₂ - t₁ = (r / 2) * (t₁ - t₀) := by
    dsimp [m₂, r]
    field_simp [hne1]
    ring
  rw [halg, hR, hL, smul_sub, smul_smul, ← hcancel]
  module

/-- $W^{2,1}((t₀, (t₁ + t₂) / 2); F)$ nonuniform two-step linear extrapolation bound:
`‖g m₂ - (1 + r / 2) • g t₁ + (r / 2) • g t₀‖ ≤ ((t₂ - t₁) / 2) * ∫ s in Ioo t₀ m₂, ‖g₂ s‖`. -/
theorem norm_nonuniformExtrap_sub_midpoint_le {t₀ t₁ t₂ : ℝ} {g g₁ g₂ : ℝ → F}
    (ht01 : t₀ < t₁) (ht12 : t₁ < t₂)
    (hg : TauCeti.HasWeakLineDerivOn volume ⟨Ioo t₀ ((t₁ + t₂) / 2), isOpen_Ioo⟩ g g₁ 1)
    (hg₁_w : TauCeti.HasWeakLineDerivOn volume ⟨Ioo t₀ ((t₁ + t₂) / 2), isOpen_Ioo⟩ g₁ g₂ 1)
    (hg₁_int : IntegrableOn g₁ (Ioo t₀ ((t₁ + t₂) / 2)))
    (hg₂_int : IntegrableOn g₂ (Ioo t₀ ((t₁ + t₂) / 2)))
    (hgc : ContinuousOn g (Icc t₀ ((t₁ + t₂) / 2)))
    (hg₁c : ContinuousOn g₁ (Icc t₀ ((t₁ + t₂) / 2))) :
    let m₂ := (t₁ + t₂) / 2
    let r := (t₂ - t₁) / (t₁ - t₀)
    ‖g m₂ - (1 + r / 2) • g t₁ + (r / 2) • g t₀‖ ≤
      ((t₂ - t₁) / 2) * ∫ s in Ioo t₀ m₂, ‖g₂ s‖ := by
  intro m₂ r
  have ht1m : t₁ ≤ m₂ := by dsimp [m₂]; linarith
  have hτ1 : 0 < t₁ - t₀ := sub_pos.2 ht01
  have hr2 : 0 ≤ r / 2 := by dsimp [r]; positivity
  rw [nonuniformExtrap_sub_midpoint_eq_peano ht01 ht12 hg hg₁_w hg₁_int hg₂_int hgc hg₁c]
  have h1 := norm_intervalIntegral_weight_le (C := (t₂ - t₁) / 2)
    (w := fun s ↦ (t₁ + t₂) / 2 - s) ht1m
    (fun s hs ↦ by have := hs.2; dsimp [m₂] at this; linarith)
    (fun s hs ↦ by linarith [hs.1])
    (hg₂_int.mono_set (Ioo_subset_Ioo_left ht01.le))
  have h2 := norm_intervalIntegral_weight_le (C := t₁ - t₀) (w := fun s ↦ s - t₀) ht01.le
    (fun s hs ↦ sub_nonneg.2 hs.1)
    (fun s hs ↦ sub_le_sub_right hs.2 t₀)
    (hg₂_int.mono_set (Ioo_subset_Ioo_right ht1m))
  have h2' : ‖(((t₂ - t₁) / (t₁ - t₀)) / 2) • ∫ s in t₀..t₁, (s - t₀) • g₂ s‖ ≤
      ((t₂ - t₁) / 2) * ∫ s in Ioo t₀ t₁, ‖g₂ s‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr2]
    refine (mul_le_mul_of_nonneg_left h2 hr2).trans_eq ?_
    have hmul : (((t₂ - t₁) / (t₁ - t₀)) / 2) * (t₁ - t₀) = (t₂ - t₁) / 2 := by
      field_simp [hτ1.ne']
    rw [← mul_assoc, hmul]
  have hsum := (norm_add_le _ _).trans (add_le_add h1 h2')
  have hsplit := setIntegral_Ioo_split ht01.le ht1m hg₂_int.norm
  refine hsum.trans_eq ?_
  rw [← hsplit, mul_add, add_comm]

end PeanoBounds

/-! ### 2. Nonuniform Mesh Telescoping -/

section MeshTelescoping

private lemma sum_setIntegral_Ioo_mesh_eq_aux {N : ℕ} {t : ℕ → ℝ} {w : ℝ → ℝ}
    (ht : ∀ k < N, t k ≤ t (k + 1)) (hw : IntegrableOn w (Ioo (t 0) (t N))) :
    ∑ k ∈ Finset.range N, (∫ s in Ioo (t k) (t (k + 1)), w s) = ∫ s in Ioo (t 0) (t N), w s := by
  induction N with
  | zero => simp
  | succ n ih =>
    have h0n : t 0 ≤ t n := by
      clear ih hw
      induction n with
      | zero => exact le_rfl
      | succ m ihm => exact (ihm (fun k hk ↦ ht k (by omega))).trans (ht m (by omega))
    have hnn1 : t n ≤ t (n + 1) := ht n (Nat.lt_succ_self n)
    have htn : IntegrableOn w (Ioo (t 0) (t n)) := hw.mono_set (Ioo_subset_Ioo_right hnn1)
    rw [Finset.sum_range_succ, ih (fun k hk ↦ ht k (Nat.lt_succ_of_lt hk)) htn,
      setIntegral_Ioo_split h0n hnn1 hw]

/-- Exact telescoping of set integrals of an $L^1(t_0, t_N)$ scalar weight across any monotone
nonuniform temporal mesh `t 0 ≤ t 1 ≤ … ≤ t N`. -/
theorem sum_setIntegral_Ioo_mesh_eq {N : ℕ} {t : ℕ → ℝ} {w : ℝ → ℝ}
    (ht : ∀ k < N, t k ≤ t (k + 1)) (hw : IntegrableOn w (Ioo (t 0) (t N))) :
    (∀ k < N, IntegrableOn w (Ioo (t k) (t (k + 1)))) ∧
      ∑ k ∈ Finset.range N, (∫ s in Ioo (t k) (t (k + 1)), w s) = ∫ s in Ioo (t 0) (t N), w s := by
  have hmono : ∀ {i j}, i ≤ j → j ≤ N → t i ≤ t j := by
    intro i j hij hjN
    induction hij with
    | refl => exact le_rfl
    | @step m _ ih => exact (ih (Nat.le_of_succ_le hjN)).trans (ht m (Nat.lt_of_succ_le hjN))
  exact ⟨fun k hk ↦ hw.mono_set
    (Ioo_subset_Ioo (hmono (Nat.zero_le k) hk.le) (hmono (Nat.succ_le_of_lt hk) le_rfl)),
    sum_setIntegral_Ioo_mesh_eq_aux ht hw⟩

end MeshTelescoping

end NumericalAnalysis.SobolevTruncation
