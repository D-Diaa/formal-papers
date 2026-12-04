/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.RelaxationOscillation.CaptureRegions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Basin Capture to a Transverse Poincaré Section for Relaxation Oscillators

Global trapping and basin-capture analysis for domain-localized planar slow-fast relaxation
oscillators `ODE.IsRelaxationOscillatorOn`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

Starting from any point in a uniform neighborhood of the closed singular relaxation cycle
`singularCycleClosure φ xA xm xM xC`, every forward trajectory of any globally Lipschitz
extension agreeing with `slowFastField ε f g` on a closed thickening of the singular cycle remains
inside `Metric.cthickening (2 * B.δW) (singularCycleClosure φ xA xm xM xC)` and hits the
transverse horizontal Poincaré section `[B.x₀ - δ_s, B.x₀ + δ_s] × {B.y₀}` in finite nonnegative
time for all sufficiently small `ε > 0`.

## Main declarations

- `PaperLib.ODE.exists_basin_capture_to_section`: uniform neighborhood and singular-perturbation
  threshold
  guaranteeing forward capture to the left-branch Poincaré section inside the `2 * B.δW` closed
  thickening of the singular cycle.
-/

public section

open Filter Metric Set Topology
open scoped NNReal

open ODE

namespace PaperLib.ODE

/-! ## 1. Local Comparison and Left-Branch Helpers -/

section LocalHelpers

variable {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
  {h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC}

private lemma add_half_mul_sq_le_of_deriv_ge_mul {u u' : ℝ → ℝ} {T c : ℝ} (hT : 0 ≤ T)
    (hc : ContinuousOn u (Icc 0 T)) (hd : ∀ s ∈ Ioo 0 T, HasDerivAt u (u' s) s)
    (hge : ∀ s ∈ Ioo 0 T, c * s ≤ u' s) : u 0 + (c / 2) * T ^ 2 ≤ u T := by
  have hd2 : ∀ s : ℝ, HasDerivAt (fun t ↦ (c / 2) * t ^ 2) (c * s) s := fun s ↦ by
    have h1 := (hasDerivAt_pow 2 s).const_mul (c / 2)
    convert h1 using 1; ring
  have h0T := mono_Icc_of_hasDerivAt (g := fun s ↦ u s - (c / 2) * s ^ 2)
    (hc.sub (continuousOn_const.mul (continuousOn_pow 2)))
    (fun s hs ↦ (hd s hs).fun_sub (hd2 s))
    (fun s hs ↦ by linarith [hge s hs]) ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] at h0T
  linarith

private lemma hasDerivAt_lower_drift {u : ℝ → ℝ} {d s c M r : ℝ} (hu : HasDerivAt u d s) :
    HasDerivAt (fun t ↦ u t - (c - M * t - r)) (d + M) s := by
  convert hu.fun_sub (((hasDerivAt_const s c).fun_sub ((hasDerivAt_id' s).const_mul M)).fun_sub
    (hasDerivAt_const s r)) using 1; ring

private lemma mul_sq_le_of_le_sqrt {c r x : ℝ} (hc : 0 < c) (hr : 0 ≤ r) (hx0 : 0 ≤ x)
    (hx : x ≤ Real.sqrt (r / c)) : c * x ^ 2 ≤ r := by
  have := mul_le_mul_of_nonneg_left
    ((sq_le_sq' (by linarith) hx).trans_eq (Real.sq_sqrt (div_nonneg hr hc.le))) hc.le
  rwa [mul_div_cancel₀ r hc.ne'] at this

private lemma f_eq_zero_left (C : CaptureBounds h) {x : ℝ}
    (hx : x ∈ Icc (xA - C.δ₀) (xm + C.δ₀)) : f x (φ x) = 0 :=
  le_antisymm (by simpa using C.hleft_f_above x hx (φ x) le_rfl (by linarith [C.hδ₀_pos]))
    (by simpa using C.hleft_f_below x hx (φ x) le_rfl (by linarith [C.hδ₀_pos]))

private lemma phi_lip_left (C : CaptureBounds h) {a b : ℝ}
    (ha : a ∈ Icc (xA - C.δ₀) xm) (hb : b ∈ Icc (xA - C.δ₀) xm) :
    |φ a - φ b| ≤ C.C₁ * (xm - xA + C.δ₀) * |a - b| :=
  CaptureBounds.phi_lip_of_neg_deriv h
    (fun u hu ↦ C.mem_I_left ⟨hu.1, hu.2.trans (by linarith [C.hδ₀_pos])⟩)
    (fun u hu ↦ ⟨by nlinarith [(C.hleft_dphi u hu).1, C.hc₁, hu.2],
      by nlinarith [(C.hleft_dphi u hu).2, C.hC₁_pos, hu.1]⟩) ha hb

private lemma phi_ge_phi_xm (C : CaptureBounds h) {x : ℝ}
    (hx : x ∈ Icc (xA - C.δ₀) (xm + C.δ₁)) : φ xm ≤ φ x := by
  rcases le_total x xm with hle | hle
  · exact C.phi_strictAntiOn_left.antitoneOn ⟨hx.1, hle⟩
      ⟨by linarith [h.xA_lt_xm, C.hδ₀_pos], le_rfl⟩ hle
  · nlinarith [(C.hfold_m_phi x ⟨by linarith [C.hδ₁_pos], hx.2⟩).1, sq_nonneg (x - xm), C.hc_φ]

private lemma x_mono_left_below (C : CaptureBounds h) {ε : ℝ} (hε : 0 < ε)
    {Vtilde : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0} (hLip : LipschitzWith L Vtilde)
    (hVt : ∀ p ∈ Metric.cthickening (3 * C.δW) (singularCycleClosure φ xA xm xM xC),
      Vtilde p = slowFastField ε f g p) {p₀ : ℝ × ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hmem : ∀ r ∈ Icc 0 t, (globalSolution Vtilde hLip p₀ r).1 ∈ Icc (xA - C.δ₀) (xm + C.δ₀) ∧
      |(globalSolution Vtilde hLip p₀ r).2 - φ (globalSolution Vtilde hLip p₀ r).1| ≤ C.δ₀ ∧
      (globalSolution Vtilde hLip p₀ r).2 ≤ φ (globalSolution Vtilde hLip p₀ r).1) :
    p₀.1 ≤ (globalSolution Vtilde hLip p₀ t).1 := by
  simpa only [globalSolution_zero] using mono_Icc_of_hasDerivAt
    (g := fun r ↦ (globalSolution Vtilde hLip p₀ r).1)
    (g' := fun r ↦ f (globalSolution Vtilde hLip p₀ r).1 (globalSolution Vtilde hLip p₀ r).2 / ε)
    (continuous_globalSolution_apply Vtilde hLip p₀).fst.continuousOn
    (fun r hr ↦ C.hasDerivAt_fst_of_mem_K2 hLip hVt
      (C.hleft_box_K _ (hmem r (Ioo_subset_Icc_self hr)).1 _ (hmem r (Ioo_subset_Icc_self hr)).2.1))
    (fun r hr ↦ by
      have hm := hmem r (Ioo_subset_Icc_self hr)
      have hf := C.hleft_f_below _ hm.1 _ hm.2.2 (by linarith [(abs_le.mp hm.2.1).1])
      exact div_nonneg (by nlinarith [hf, C.hm_y, hm.2.2]) hε.le) ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht

private lemma x_anti_left_above (C : CaptureBounds h) {ε : ℝ} (hε : 0 < ε)
    {Vtilde : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0} (hLip : LipschitzWith L Vtilde)
    (hVt : ∀ p ∈ Metric.cthickening (3 * C.δW) (singularCycleClosure φ xA xm xM xC),
      Vtilde p = slowFastField ε f g p) {p₀ : ℝ × ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hmem : ∀ r ∈ Icc 0 t, (globalSolution Vtilde hLip p₀ r).1 ∈ Icc (xA - C.δ₀) (xm + C.δ₀) ∧
      |(globalSolution Vtilde hLip p₀ r).2 - φ (globalSolution Vtilde hLip p₀ r).1| ≤ C.δ₀ ∧
      φ (globalSolution Vtilde hLip p₀ r).1 ≤ (globalSolution Vtilde hLip p₀ r).2) :
    (globalSolution Vtilde hLip p₀ t).1 ≤ p₀.1 := by
  simpa only [globalSolution_zero] using anti_Icc_of_hasDerivAt
    (g := fun r ↦ (globalSolution Vtilde hLip p₀ r).1)
    (g' := fun r ↦ f (globalSolution Vtilde hLip p₀ r).1 (globalSolution Vtilde hLip p₀ r).2 / ε)
    (continuous_globalSolution_apply Vtilde hLip p₀).fst.continuousOn
    (fun r hr ↦ C.hasDerivAt_fst_of_mem_K2 hLip hVt
      (C.hleft_box_K _ (hmem r (Ioo_subset_Icc_self hr)).1 _ (hmem r (Ioo_subset_Icc_self hr)).2.1))
    (fun r hr ↦ by
      have hm := hmem r (Ioo_subset_Icc_self hr)
      have hf := C.hleft_f_above _ hm.1 _ hm.2.2 (by linarith [(abs_le.mp hm.2.1).2])
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [hf, C.hm_y, hm.2.2]) hε.le)
    ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht

private lemma fold_box_mem_left (C : CaptureBounds h) (P : SectionParams C) {p : ℝ × ℝ}
    (hx : p.1 ∈ Icc (xm - 2 * P.ηFold) (xm + P.η₁)) (hy : |p.2 - φ xm| ≤ P.δStrip / 2) :
    p.1 ∈ Icc (xA - C.δ₀) (xm + C.δ₀) ∧ |p.2 - φ p.1| ≤ C.δ₀ ∧
    φ xm ≤ φ p.1 ∧ φ p.1 - φ xm ≤ C.δ₀ / 8 := by
  have hxm : p.1 ∈ Icc (xm - C.δ₁) (xm + C.δ₁) :=
    ⟨by linarith [hx.1, P.hη_fold_η₁, P.hη₁_δ₁, C.hδ₁_pos], by linarith [hx.2, P.hη₁_δ₁, C.hδ₁_pos]⟩
  have hφ := C.hfold_m_phi p.1 hxm
  have habs : |p.1 - xm| ≤ P.η₁ := abs_le.mpr ⟨by linarith [hx.1, P.hη_fold_η₁], by linarith [hx.2]⟩
  have hsq : (p.1 - xm) ^ 2 ≤ P.η₁ ^ 2 := by
    nlinarith [sq_abs (p.1 - xm), P.hη₁_pos, habs, abs_nonneg (p.1 - xm)]
  have hφ_le := hφ.2.trans ((mul_le_mul_of_nonneg_left hsq C.hC_φ_pos.le).trans P.hη₁_δ₀)
  have hφ_ge : φ xm ≤ φ p.1 := by nlinarith [hφ.1, sq_nonneg (p.1 - xm), C.hc_φ]
  exact ⟨⟨by linarith [hxm.1, h.xA_lt_xm, C.hδ₁_le, C.hδ₀_pos], by linarith [hxm.2, C.hδ₁_le]⟩,
    abs_le.mpr ⟨by linarith [(abs_le.mp hy).1, P.hδ_strip_δ₀, C.hδ₀_pos],
      by linarith [(abs_le.mp hy).2, P.hδ_strip_δ₀, C.hδ₀_pos]⟩, hφ_ge, hφ_le⟩

end LocalHelpers

/-! ## 2. Lower-Left Branch and Fold-Box Capture -/

section LowerLeftAndFold

variable {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
  {h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC}

/-- Lower-left above slow manifold → hits the critical curve `y = φ x`. -/
private lemma capture_lower_left_above_to_curve (C : CaptureBounds h) (P : SectionParams C) :
    Captures C (fun p ↦ p.1 ∈ Icc (C.x₀ - P.δSec) (xm + P.ηFold) ∧ p.2 ≤ C.y₀ ∧
        0 < p.2 - φ p.1 ∧ p.2 - φ p.1 ≤ P.δTube)
      (fun p ↦ p.1 ∈ Icc C.x₀ (xm + P.ηFold) ∧ p.2 = φ p.1) := by
  refine ⟨1, one_pos, fun ε hε Vtilde L hLip hVt p₀ ⟨hp₀x, hp₀y, hgt, hle⟩ ↦ ?_⟩
  have hx0_lt : C.x₀ < p₀.1 := by
    by_contra! hle_x
    have := C.phi_strictAntiOn_left.antitoneOn
      ⟨by linarith [hp₀x.1, C.hx₀.1, P.hδ_sec_L2, C.hδ₀_pos], hle_x.trans C.hx₀.2.le⟩
      ⟨by linarith [C.hx₀.1, C.hδ₀_pos], C.hx₀.2.le⟩ hle_x
    linarith [C.hφx₀]
  set L_l : ℝ := C.C₁ * (xm - xA + C.δ₀)
  have hL_l : 0 < L_l := mul_pos C.hC₁_pos (by linarith [h.xA_lt_xm, C.hδ₀_pos])
  set δ_t : ℝ := min (P.η₁ - P.ηFold) (C.δ₀ / (2 * (L_l + 1)))
  have hδ_t_pos : 0 < δ_t :=
    lt_min (by linarith [P.hη_fold_η₁, P.hη₁_pos]) (div_pos C.hδ₀_pos (by positivity))
  have hLδ : L_l * δ_t ≤ C.δ₀ / 2 := by
    have := (le_div_iff₀ (by positivity : 0 < 2 * (L_l + 1))).mp (min_le_right _ _ : δ_t ≤ _)
    nlinarith [hδ_t_pos]
  set z := globalSolution Vtilde hLip p₀
  have hz_cont := continuous_globalSolution_apply Vtilde hLip p₀
  have hz0 : z 0 = p₀ := globalSolution_zero Vtilde hLip p₀
  set T : ℝ := (C.y₀ - φ xm) / C.mG + 1
  have hT_pos : 0 < T := by
    have : 0 < C.y₀ - φ xm := by
      rw [C.hy₀]; linarith [(IsRelaxationOscillatorOn.phi_xm_lt_phi_xM h)]
    have := C.hm_g; positivity
  let ψ : ℝ → ℝ := fun t ↦ (z t).2 - C.phiClamp (z t).1
  let hb : Fin 3 → ℝ → ℝ
    | ⟨0, _⟩ => fun t ↦ (z t).1 - C.x₀
    | ⟨1, _⟩ => fun t ↦ p₀.1 + δ_t - (z t).1
    | ⟨2, _⟩ => fun t ↦ p₀.2 - (z t).2
  have hx_oo : ∀ {x}, x ∈ Icc C.x₀ (xm + P.η₁) → x ∈ Ioo (xA - 4 * C.δW) (xC + 4 * C.δW) :=
    fun hx ↦ ⟨by linarith [hx.1, C.hx₀.1, C.hδW_pos],
      by linarith [hx.2, P.hη₁_δ₁, C.hδ₁_le, C.hδ₀_W, h.xm_lt_xM, h.xM_lt_xC, C.hδW_pos]⟩
  have hmem : ∀ {s}, 0 ≤ ψ s → (∀ i, 0 ≤ hb i s) →
      (z s).1 ∈ Icc (xA - C.δ₀) (xm + C.δ₀) ∧ |(z s).2 - φ (z s).1| ≤ C.δ₀ ∧
      φ (z s).1 ≤ (z s).2 ∧ (z s).1 ∈ Icc C.x₀ (xm + P.η₁) := fun {s} hψs hbi ↦ by
    have h0 := hbi 0; have h1 := hbi 1; have h2 := hbi 2; dsimp [ψ, hb] at hψs h0 h1 h2
    have hx : (z s).1 ∈ Icc C.x₀ (xm + P.η₁) :=
      ⟨by linarith, by linarith [hp₀x.2, min_le_left (P.η₁ - P.ηFold) (C.δ₀ / (2 * (L_l + 1)))]⟩
    have hpc := C.phiClamp_eq (Ioo_subset_Icc_self (hx_oo hx))
    have hφ_ge : φ xm ≤ φ (z s).1 := phi_ge_phi_xm C
      ⟨by linarith [hx.1, C.hx₀.1, C.hδ₀_pos], by linarith [hx.2, P.hη₁_δ₁, C.hδ₁_pos]⟩
    have hy_diff : (z s).2 - φ (z s).1 ≤ C.δ₀ := by
      rcases le_total p₀.1 xm with hpx | hpx
      · rcases le_total (z s).1 p₀.1 with hzx | hzx
        · have := C.phi_strictAntiOn_left.antitoneOn
            ⟨by linarith [hx.1, C.hx₀.1, C.hδ₀_pos], hzx.trans hpx⟩
            ⟨by linarith [C.hx₀.1, C.hδ₀_pos], hpx⟩ hzx
          linarith [P.hδ_tube_δ₀, C.hδ₀_pos]
        · have hlip : |φ (min (z s).1 xm) - φ p₀.1| ≤ C.δ₀ / 2 :=
            (phi_lip_left C ⟨le_min (by linarith [hx.1, C.hx₀.1, C.hδ₀_pos])
                (by linarith [h.xA_lt_xm, C.hδ₀_pos]), min_le_right _ _⟩
              ⟨by linarith [C.hx₀.1, C.hδ₀_pos], hpx⟩).trans
              ((mul_le_mul_of_nonneg_left (by
                rw [abs_of_nonneg (sub_nonneg.mpr (le_min hzx hpx))]
                linarith [min_le_left (z s).1 xm]) hL_l.le).trans hLδ)
          have hφ_m : φ (min (z s).1 xm) ≤ φ (z s).1 := by
            rcases le_total (z s).1 xm with hm | hm
            · rw [min_eq_left hm]
            · rw [min_eq_right hm]; exact hφ_ge
          linarith [(abs_le.mp hlip).1, P.hδ_tube_δ₀, C.hδ₀_pos]
      · have hfold := (C.hfold_m_phi p₀.1 ⟨by linarith [C.hδ₁_pos],
          by linarith [hp₀x.2, P.hη_fold_η₁, P.hη₁_δ₁, C.hδ₁_pos]⟩).2
        have hsq : (p₀.1 - xm) ^ 2 ≤ P.ηFold ^ 2 := by nlinarith [hp₀x.2, P.hη_fold_pos]
        have : φ p₀.1 - φ xm ≤ P.δStrip / 32 := by nlinarith [P.hη_fold_strip, C.hC_φ_pos]
        linarith [P.hδ_tube_strip, P.hδ_strip_δ₀, C.hδ₀_pos]
    exact ⟨⟨by linarith [hx.1, C.hx₀.1, C.hδ₀_pos],
        by linarith [hx.2, P.hη₁_δ₁, C.hδ₁_le, C.hδ₁_pos]⟩,
      abs_le.mpr ⟨by linarith [C.hδ₀_pos], hy_diff⟩, by linarith, hx⟩
  have hpc0 : C.phiClamp (z 0).1 = φ p₀.1 := by
    rw [hz0]; exact C.phiClamp_eq (Ioo_subset_Icc_self (hx_oo ⟨hx0_lt.le,
      by linarith [hp₀x.2, P.hη_fold_η₁, P.hη₁_pos]⟩))
  obtain ⟨t_hit, ht_hit, hψ_hit, hgood_hit⟩ :=
    exists_first_hit_in_trapping_box (ψ := ψ) (hb := hb) hT_pos
    (hz_cont.snd.sub (C.continuous_phiClamp.comp hz_cont.fst))
    (fun i ↦ by fin_cases i <;> [exact hz_cont.fst.sub continuous_const;
      exact continuous_const.sub hz_cont.fst; exact continuous_const.sub hz_cont.snd])
    (by dsimp [ψ]; rw [hpc0, hz0]; linarith)
    (fun i ↦ by fin_cases i <;> (dsimp [hb]; rw [hz0]; linarith [hδ_t_pos]))
    (fun s hs hgood i ↦ by
      have hgs := hgood s ⟨hs.1, le_rfl⟩; have hm := hmem hgs.1 hgs.2
      have hK := C.hleft_box_K _ hm.1 _ hm.2.1; have hg := C.hleft_g _ hm.1 _ hm.2.1
      have hd1 := C.hasDerivAt_fst_of_mem_K2 hLip hVt hK
      have hd2 := C.hasDerivAt_snd_of_mem_K2 hLip hVt hK
      fin_cases i
      · refine ⟨_, hd1.sub_const _, fun h0 ↦ False.elim ?_⟩
        have hxs : (z s).1 = C.x₀ := by dsimp [hb] at h0; linarith
        rcases hs.1.eq_or_lt with rfl | hsp
        · rw [hz0] at hxs; linarith
        · have hdec := C.y_le_sub_mul_left hLip hVt hs.1 fun r hr ↦
            ⟨(hmem (hgood r hr).1 (hgood r hr).2).1, (hmem (hgood r hr).1 (hgood r hr).2).2.1⟩
          have hpc := C.phiClamp_eq (Ioo_subset_Icc_self (hx_oo hm.2.2.2))
          have hψs := hgs.1; dsimp [ψ] at hψs; rw [hpc, hxs, C.hφx₀] at hψs; nlinarith [C.hm_g, hsp]
      · refine ⟨_, (hasDerivAt_const _ _).fun_sub hd1, fun h0 ↦ False.elim ?_⟩
        have hxs : (z s).1 = p₀.1 + δ_t := by dsimp [hb] at h0; linarith
        have ha := x_anti_left_above C hε.1 hLip hVt hs.1 fun r hr ↦
          let m := hmem (hgood r hr).1 (hgood r hr).2; ⟨m.1, m.2.1, m.2.2.1⟩
        linarith [hδ_t_pos]
      · exact ⟨_, (hasDerivAt_const _ _).fun_sub hd2, fun _ ↦ by linarith [hg.2, C.hm_g]⟩)
    (fun hfull ↦ by
      have hdec := C.y_le_sub_mul_left hLip hVt hT_pos.le fun r hr ↦
        ⟨(hmem (hfull r hr).1.le (hfull r hr).2).1, (hmem (hfull r hr).1.le (hfull r hr).2).2.1⟩
      have hT := hfull T ⟨hT_pos.le, le_rfl⟩; have hmT := hmem hT.1.le hT.2
      have hpcT := C.phiClamp_eq (Ioo_subset_Icc_self (hx_oo hmT.2.2.2))
      have hφT : φ xm ≤ φ (z T).1 := phi_ge_phi_xm C ⟨by linarith [hmT.2.2.2.1, C.hx₀.1, C.hδ₀_pos],
        by linarith [hmT.2.2.2.2, P.hη₁_δ₁, C.hδ₁_pos]⟩
      have hcalc : C.mG * T = (C.y₀ - φ xm) + C.mG := by dsimp [T]; field_simp [C.hm_g.ne']
      have hψT := hT.1; dsimp [ψ] at hψT; linarith [C.hm_g])
  have hm_h := hmem (hgood_hit t_hit ⟨ht_hit.1, le_rfl⟩).1 (hgood_hit t_hit ⟨ht_hit.1, le_rfl⟩).2
  have hpc_h := C.phiClamp_eq (Ioo_subset_Icc_self (hx_oo hm_h.2.2.2))
  have ha := x_anti_left_above C hε.1 hLip hVt ht_hit.1 fun r hr ↦
    let m := hmem (hgood_hit r hr).1 (hgood_hit r hr).2; ⟨m.1, m.2.1, m.2.2.1⟩
  exact ⟨t_hit, ht_hit.1, fun s hs ↦
      let hm := hmem (hgood_hit s hs).1 (hgood_hit s hs).2; C.hleft_box_K _ hm.1 _ hm.2.1,
    ⟨⟨hm_h.2.2.2.1, ha.trans hp₀x.2⟩, by dsimp [ψ] at hψ_hit; linarith⟩⟩

/-- Lower-left below slow manifold → hits `x = xm - ηFold`. -/
private lemma capture_lower_left_below_to_fold (C : CaptureBounds h) (P : SectionParams C) :
    Captures C (fun p ↦ p.1 ∈ Icc (C.x₀ - P.δSec) (xm - P.ηFold) ∧
        p.2 ≤ φ p.1 ∧ φ p.1 - p.2 ≤ P.δTube)
      (fun p ↦ p.1 = xm - P.ηFold ∧ p.2 ≤ φ p.1 ∧ φ p.1 - p.2 ≤ P.δTube) := by
  refine ⟨C.c₁ * P.ηFold * C.mY * P.δTube / (2 * C.MG),
    by have := C.hc₁; have := P.hη_fold_pos; have := C.hm_y; have := P.hδ_tube_pos
       have := C.hMg_pos; positivity,
    fun ε hε Vtilde L hLip hVt p₀ ⟨hp₀x, hp₀_le, hp₀_d⟩ ↦ ?_⟩
  rcases hp₀x.2.eq_or_lt with hx_eq | hx_lt
  · exact ⟨0, le_rfl, fun t ht ↦ by
      rw [le_antisymm ht.2 ht.1, globalSolution_zero]
      exact C.hleft_box_K _ ⟨by linarith [hp₀x.1, C.hx₀.1, P.hδ_sec_L2, C.hδ₀_pos],
        by linarith [hp₀x.2, P.hη_fold_pos, C.hδ₀_pos]⟩ _
        (abs_le.mpr ⟨by linarith [P.hδ_tube_δ₀, C.hδ₀_pos], by linarith [C.hδ₀_pos]⟩),
     by rw [globalSolution_zero]; exact ⟨hx_eq, hp₀_le, hp₀_d⟩⟩
  · set z := globalSolution Vtilde hLip p₀
    have hz_cont := continuous_globalSolution_apply Vtilde hLip p₀
    have hz0 : z 0 = p₀ := globalSolution_zero Vtilde hLip p₀
    set T : ℝ := (φ xA - φ xm + P.δTube) / C.mG + 1
    have hT_pos : 0 < T := by
      have : 0 < φ xA - φ xm + P.δTube := by
        rw [h.anchor_left]; linarith [(IsRelaxationOscillatorOn.phi_xm_lt_phi_xM h), P.hδ_tube_pos]
      have := C.hm_g; positivity
    let ψ : ℝ → ℝ := fun t ↦ (xm - P.ηFold) - (z t).1
    let hb : Fin 3 → ℝ → ℝ
      | ⟨0, _⟩ => fun t ↦ C.phiClamp (z t).1 - (z t).2
      | ⟨1, _⟩ => fun t ↦ P.δTube - (C.phiClamp (z t).1 - (z t).2)
      | ⟨2, _⟩ => fun t ↦ (z t).1 - (C.x₀ - 2 * P.δSec)
    have hx_oo : ∀ {x}, x ∈ Icc (C.x₀ - 2 * P.δSec) (xm - P.ηFold) →
        x ∈ Ioo (xA - 4 * C.δW) (xC + 4 * C.δW) := fun hx ↦
      ⟨by linarith [hx.1, C.hx₀.1, P.hδ_sec_L2, C.hδW_pos],
       by linarith [hx.2, P.hη_fold_pos, h.xm_lt_xM, h.xM_lt_xC, C.hδW_pos]⟩
    have hmem : ∀ {s}, 0 ≤ ψ s → (∀ i, 0 ≤ hb i s) →
        (z s).1 ∈ Icc (xA - C.δ₀) (xm + C.δ₀) ∧ |(z s).2 - φ (z s).1| ≤ C.δ₀ ∧
        (z s).1 ∈ Icc (C.x₀ - 2 * P.δSec) (xm - P.ηFold) ∧
        (z s).2 ≤ φ (z s).1 ∧ φ (z s).1 - (z s).2 ≤ P.δTube := fun {s} hψs hbi ↦ by
      have h0 := hbi 0; have h1 := hbi 1; have h2 := hbi 2; dsimp [ψ, hb] at hψs h0 h1 h2
      have hx : (z s).1 ∈ Icc (C.x₀ - 2 * P.δSec) (xm - P.ηFold) := ⟨by linarith, by linarith⟩
      have hpc := C.phiClamp_eq (Ioo_subset_Icc_self (hx_oo hx))
      exact ⟨⟨by linarith [hx.1, C.hx₀.1, P.hδ_sec_L2, C.hδ₀_pos],
          by linarith [hx.2, P.hη_fold_pos, C.hδ₀_pos]⟩,
        abs_le.mpr ⟨by linarith [P.hδ_tube_δ₀, C.hδ₀_pos], by linarith [C.hδ₀_pos]⟩,
        hx, by linarith, by linarith⟩
    have hpc0 : C.phiClamp p₀.1 = φ p₀.1 := C.phiClamp_eq (Ioo_subset_Icc_self (hx_oo
      ⟨by linarith [hp₀x.1, P.hδ_sec_pos], hp₀x.2⟩))
    obtain ⟨t_hit, ht_hit, hψ_hit, hgood_hit⟩ :=
      exists_first_hit_in_trapping_box (ψ := ψ) (hb := hb) hT_pos (continuous_const.sub hz_cont.fst)
      (fun i ↦ by
        have hcp := C.continuous_phiClamp.comp hz_cont.fst
        fin_cases i <;> [exact hcp.sub hz_cont.snd;
          exact continuous_const.sub (hcp.sub hz_cont.snd); exact hz_cont.fst.sub continuous_const])
      (by dsimp [ψ]; rw [hz0]; linarith)
      (fun i ↦ by fin_cases i <;> (dsimp [hb]; rw [hz0]; linarith [hpc0, hp₀x.1, P.hδ_sec_pos]))
      (fun s hs hgood i ↦ by
        have hm := hmem (hgood s ⟨hs.1, le_rfl⟩).1 (hgood s ⟨hs.1, le_rfl⟩).2
        have hK := C.hleft_box_K _ hm.1 _ hm.2.1; have hg := C.hleft_g _ hm.1 _ hm.2.1
        have hd1 := C.hasDerivAt_fst_of_mem_K2 hLip hVt hK
        have hd2 := C.hasDerivAt_snd_of_mem_K2 hLip hVt hK
        have hdp := C.hasDerivAt_phiClamp_fst hLip hVt hK (hx_oo hm.2.2.1)
        have hpc := C.phiClamp_eq (Ioo_subset_Icc_self (hx_oo hm.2.2.1))
        fin_cases i
        · refine ⟨_, hdp.fun_sub hd2, fun h0 ↦ ?_⟩
          have heq : (z s).2 = φ (z s).1 := by dsimp [hb] at h0; linarith
          have hg2 := hg.2; rw [heq] at hg2
          rw [heq, f_eq_zero_left C hm.1, zero_div, mul_zero]; linarith [hg2, C.hm_g]
        · refine ⟨_, (hasDerivAt_const _ _).fun_sub (hdp.fun_sub hd2), fun h0 ↦ ?_⟩
          have hval : φ (z s).1 - (z s).2 = P.δTube := by dsimp [hb] at h0; linarith
          have hf := C.hleft_f_below (z s).1 hm.1 (z s).2 (by linarith [P.hδ_tube_pos])
            (by linarith [P.hδ_tube_δ₀, C.hδ₀_pos])
          rw [hval] at hf
          have hd_ge : C.c₁ * P.ηFold ≤ -deriv φ (z s).1 := by
            have := (C.hleft_dphi (z s).1 ⟨hm.1.1, by linarith [hm.2.2.1.2, P.hη_fold_pos]⟩).1
            nlinarith [C.hc₁, hm.2.2.1.2]
          have hmul := mul_le_mul hd_ge (div_le_div_of_nonneg_right hf hε.1.le)
            (div_nonneg (mul_nonneg C.hm_y.le P.hδ_tube_pos.le) hε.1.le)
            ((mul_nonneg C.hc₁.le P.hη_fold_pos.le).trans hd_ge)
          have hbig : 2 * C.MG < (C.c₁ * P.ηFold) * (C.mY * P.δTube / ε) := by
            rw [show (C.c₁ * P.ηFold) * (C.mY * P.δTube / ε) =
              (C.c₁ * P.ηFold * C.mY * P.δTube) / ε by ring, lt_div_iff₀ hε.1]
            have := C.hMg_pos; linarith [(lt_div_iff₀ (by positivity : 0 < 2 * C.MG)).mp hε.2]
          linarith [show -(deriv φ (z s).1 * (f (z s).1 (z s).2 / ε) - g (z s).1 (z s).2) =
            (-deriv φ (z s).1) * (f (z s).1 (z s).2 / ε) + g (z s).1 (z s).2 by ring,
            hg.1, C.hm_g, C.hMg]
        · refine ⟨_, hd1.sub_const _, fun h0 ↦ False.elim ?_⟩
          have hxs : (z s).1 = C.x₀ - 2 * P.δSec := by dsimp [hb] at h0; linarith
          have hmo := x_mono_left_below C hε.1 hLip hVt hs.1 fun r hr ↦
            let m := hmem (hgood r hr).1 (hgood r hr).2; ⟨m.1, m.2.1, m.2.2.2.1⟩
          linarith [hp₀x.1, P.hδ_sec_pos])
      (fun hfull ↦ by
        have hdec := C.y_le_sub_mul_left hLip hVt hT_pos.le fun r hr ↦
          ⟨(hmem (hfull r hr).1.le (hfull r hr).2).1, (hmem (hfull r hr).1.le (hfull r hr).2).2.1⟩
        have hT := hfull T ⟨hT_pos.le, le_rfl⟩; have hmT := hmem hT.1.le hT.2
        have hφT : φ xm ≤ φ (z T).1 := phi_ge_phi_xm C
          ⟨hmT.1.1, by linarith [hmT.2.2.1.2, P.hη_fold_pos, C.hδ₁_pos]⟩
        have hφ0 : φ p₀.1 ≤ φ xA := C.phi_strictAntiOn_left.antitoneOn
          ⟨by linarith [C.hδ₀_pos], h.xA_lt_xm.le⟩
          ⟨by linarith [hp₀x.1, C.hx₀.1, P.hδ_sec_L2, C.hδ₀_pos],
            by linarith [hp₀x.2, P.hη_fold_pos]⟩
          (by linarith [hp₀x.1, C.hx₀.1, P.hδ_sec_L2])
        have hcalc : C.mG * T = (φ xA - φ xm + P.δTube) + C.mG := by
          dsimp [T]; field_simp [C.hm_g.ne']
        linarith [hmT.2.2.2.2, C.hm_g])
    have hm_h := hmem (hgood_hit t_hit ⟨ht_hit.1, le_rfl⟩).1 (hgood_hit t_hit ⟨ht_hit.1, le_rfl⟩).2
    exact ⟨t_hit, ht_hit.1, fun s hs ↦
        let hm := hmem (hgood_hit s hs).1 (hgood_hit s hs).2; C.hleft_box_K _ hm.1 _ hm.2.1,
      ⟨by dsimp [ψ] at hψ_hit; linarith, hm_h.2.2.2.1, hm_h.2.2.2.2⟩⟩

/-- Fold box below `φ xm` → exits `x = xm + η₁` in time `O(√ε)`. -/
private lemma capture_fold_below_xm (C : CaptureBounds h) (P : SectionParams C) :
    Captures C (fun p ↦ p.1 ∈ Icc (xm - P.ηFold) (xm + P.η₁) ∧
        p.2 ≤ φ xm ∧ |p.2 - φ xm| ≤ P.δStrip / 4)
      (fun p ↦ p.1 = xm + P.η₁ ∧ |p.2 - φ xm| ≤ P.δStrip / 2) := by
  set c_f : ℝ := 8 * P.η₁ / (C.mY * C.mG)
  have hc_f : 0 < c_f := div_pos (by linarith [P.hη₁_pos]) (mul_pos C.hm_y C.hm_g)
  set B_t : ℝ := P.δStrip / (8 * (C.MG + 1))
  have hBt : 0 < B_t := div_pos P.hδ_strip_pos (by have := C.hMg_pos; positivity)
  refine ⟨min (B_t / 2) ((B_t / 2) ^ 2 / c_f),
    lt_min (half_pos hBt) (div_pos (sq_pos_of_pos (half_pos hBt)) hc_f),
    fun ε hε Vtilde L hLip hVt p₀ ⟨hp₀x, hp₀_le, hp₀_d⟩ ↦ ?_⟩
  rcases hp₀x.2.eq_or_lt with hx_eq | hx_lt
  · exact ⟨0, le_rfl, fun t ht ↦ by
      rw [le_antisymm ht.2 ht.1, globalSolution_zero]
      have hm := fold_box_mem_left C P ⟨by linarith [hp₀x.1, P.hη_fold_pos], hp₀x.2⟩
        (by linarith [P.hδ_strip_pos])
      exact C.hleft_box_K _ hm.1 _ hm.2.1,
     ⟨by rw [globalSolution_zero, hx_eq], by rw [globalSolution_zero]; linarith [P.hδ_strip_pos]⟩⟩
  · set z := globalSolution Vtilde hLip p₀
    have hz_cont := continuous_globalSolution_apply Vtilde hLip p₀
    have hz0 : z 0 = p₀ := globalSolution_zero Vtilde hLip p₀
    set T : ℝ := Real.sqrt (c_f * ε) + ε
    have hT_pos : 0 < T := by have := Real.sqrt_nonneg (c_f * ε); linarith [hε.1]
    have hMT : (C.MG + 1) * T ≤ P.δStrip / 8 := by
      have hT_le : T ≤ B_t := by
        have h1 : ε ≤ B_t / 2 := hε.2.le.trans (min_le_left _ _)
        have h2 : c_f * ε ≤ (B_t / 2) ^ 2 :=
          (le_div_iff₀' hc_f).mp (hε.2.le.trans (min_le_right _ _))
        have h3 : Real.sqrt (c_f * ε) ≤ B_t / 2 := by
          simpa [Real.sqrt_sq (half_pos hBt).le] using Real.sqrt_le_sqrt h2
        linarith
      have := mul_le_mul_of_nonneg_left hT_le (by have := C.hMg_pos; positivity : 0 ≤ C.MG + 1)
      rwa [show (C.MG + 1) * B_t = P.δStrip / 8 by
        dsimp [B_t]; field_simp [(by have := C.hMg_pos; positivity : C.MG + 1 ≠ 0)]] at this
    let ψ : ℝ → ℝ := fun t ↦ (xm + P.η₁) - (z t).1
    let hb : Fin 3 → ℝ → ℝ
      | ⟨0, _⟩ => fun t ↦ (z t).1 - (xm - 2 * P.ηFold)
      | ⟨1, _⟩ => fun t ↦ φ xm - (z t).2
      | ⟨2, _⟩ => fun t ↦ (z t).2 - (p₀.2 - (C.MG + 1) * t - P.δStrip / 8)
    have hmem : ∀ {s}, s ∈ Icc 0 T → 0 ≤ ψ s → (∀ i, 0 ≤ hb i s) →
        (z s).1 ∈ Icc (xA - C.δ₀) (xm + C.δ₀) ∧ |(z s).2 - φ (z s).1| ≤ C.δ₀ ∧
        (z s).2 ≤ φ xm ∧ |(z s).2 - φ xm| ≤ P.δStrip / 2 ∧ φ xm ≤ φ (z s).1 :=
      fun {s} hs hψs hbi ↦ by
        have h0 := hbi 0; have h1 := hbi 1; have h2 := hbi 2; dsimp [ψ, hb] at hψs h0 h1 h2
        have hMs := (mul_le_mul_of_nonneg_left hs.2
          (by have := C.hMg_pos; positivity : 0 ≤ C.MG + 1)).trans hMT
        have hy_abs : |(z s).2 - φ xm| ≤ P.δStrip / 2 :=
          abs_le.mpr ⟨by linarith [(abs_le.mp hp₀_d).1], by linarith [P.hδ_strip_pos]⟩
        have hf := fold_box_mem_left C P ⟨by linarith, by linarith⟩ hy_abs
        exact ⟨hf.1, hf.2.1, by linarith, hy_abs, hf.2.2.1⟩
    obtain ⟨t_hit, ht_hit, hψ_hit, hgood_hit⟩ :=
      exists_first_hit_in_trapping_box (ψ := ψ) (hb := hb) hT_pos (continuous_const.sub hz_cont.fst)
      (fun i ↦ by fin_cases i <;> [exact hz_cont.fst.sub continuous_const;
        exact continuous_const.sub hz_cont.snd;
        exact hz_cont.snd.sub ((continuous_const.sub
          (continuous_const.mul continuous_id)).sub continuous_const)])
      (by dsimp [ψ]; rw [hz0]; linarith)
      (fun i ↦ by fin_cases i <;> (dsimp [hb]; rw [hz0]; linarith [hp₀x.1, P.hη_fold_pos,
        P.hδ_strip_pos]))
      (fun s hs hgood i ↦ by
        have hm := hmem hs (hgood s ⟨hs.1, le_rfl⟩).1 (hgood s ⟨hs.1, le_rfl⟩).2
        have hK := C.hleft_box_K _ hm.1 _ hm.2.1; have hg := C.hleft_g _ hm.1 _ hm.2.1
        have hd1 := C.hasDerivAt_fst_of_mem_K2 hLip hVt hK
        have hd2 := C.hasDerivAt_snd_of_mem_K2 hLip hVt hK
        fin_cases i
        · refine ⟨_, hd1.sub_const _, fun h0 ↦ False.elim ?_⟩
          have hxs : (z s).1 = xm - 2 * P.ηFold := by dsimp [hb] at h0; linarith
          have hmo := x_mono_left_below C hε.1 hLip hVt hs.1 fun r hr ↦
            let m := hmem ⟨hr.1, hr.2.trans hs.2⟩ (hgood r hr).1 (hgood r hr).2
            ⟨m.1, m.2.1, m.2.2.1.trans m.2.2.2.2⟩
          linarith [hp₀x.1, P.hη_fold_pos]
        · exact ⟨_, (hasDerivAt_const _ _).fun_sub hd2, fun _ ↦ by linarith [hg.2, C.hm_g]⟩
        · exact ⟨_, hasDerivAt_lower_drift hd2, fun _ ↦ by linarith [hg.1]⟩)
      (fun hfull ↦ by
        have hinc := add_half_mul_sq_le_of_deriv_ge_mul (u := fun r ↦ (z r).1)
          (u' := fun r ↦ f (z r).1 (z r).2 / ε) (c := C.mY * C.mG / ε)
          hT_pos.le hz_cont.fst.continuousOn
          (fun r hr ↦
            let hm := hmem (Ioo_subset_Icc_self hr) (hfull r (Ioo_subset_Icc_self hr)).1.le
              (hfull r (Ioo_subset_Icc_self hr)).2
            C.hasDerivAt_fst_of_mem_K2 hLip hVt (C.hleft_box_K _ hm.1 _ hm.2.1))
          (fun r hr ↦ by
            have hm := hmem (Ioo_subset_Icc_self hr) (hfull r (Ioo_subset_Icc_self hr)).1.le
              (hfull r (Ioo_subset_Icc_self hr)).2
            have hy_r := C.y_le_sub_mul_left hLip hVt hr.1.le fun t ht ↦
              let m := hmem ⟨ht.1, ht.2.trans hr.2.le⟩ (hfull t ⟨ht.1, ht.2.trans hr.2.le⟩).1.le
                (hfull t ⟨ht.1, ht.2.trans hr.2.le⟩).2
              ⟨m.1, m.2.1⟩
            have hf := C.hleft_f_below (z r).1 hm.1 (z r).2 (hm.2.2.1.trans hm.2.2.2.2)
              (by linarith [(abs_le.mp hm.2.1).1])
            rw [show C.mY * C.mG / ε * r = (C.mY * (C.mG * r)) / ε by ring]
            exact div_le_div_of_nonneg_right (by nlinarith [C.hm_y, hm.2.2.2.2]) hε.1.le)
        have hTsq : c_f * ε ≤ T ^ 2 := by
          have hs := Real.sqrt_nonneg (c_f * ε)
          calc c_f * ε = (Real.sqrt (c_f * ε)) ^ 2 := (Real.sq_sqrt (mul_pos hc_f hε.1).le).symm
            _ ≤ T ^ 2 := sq_le_sq' (by dsimp [T]; linarith [hε.1]) (by dsimp [T]; linarith [hε.1])
        have hprod : 4 * P.η₁ ≤ (C.mY * C.mG / ε / 2) * T ^ 2 := by
          have := mul_le_mul_of_nonneg_left hTsq
            (div_nonneg (div_nonneg (mul_nonneg C.hm_y.le C.hm_g.le) hε.1.le) two_pos.le)
          rwa [show C.mY * C.mG / ε / 2 * (c_f * ε) = 4 * P.η₁ by
            dsimp [c_f]; field_simp [C.hm_y.ne', C.hm_g.ne', hε.1.ne']; ring] at this
        have hψT := (hfull T ⟨hT_pos.le, le_rfl⟩).1; dsimp [ψ] at hψT
        rw [hz0] at hinc; linarith [hp₀x.1, P.hη_fold_η₁, P.hη₁_pos])
    have hm_h := hmem ht_hit (hgood_hit t_hit ⟨ht_hit.1, le_rfl⟩).1
      (hgood_hit t_hit ⟨ht_hit.1, le_rfl⟩).2
    exact ⟨t_hit, ht_hit.1, fun s hs ↦
        let hm := hmem ⟨hs.1, hs.2.trans ht_hit.2⟩ (hgood_hit s hs).1 (hgood_hit s hs).2
        C.hleft_box_K _ hm.1 _ hm.2.1,
      ⟨by dsimp [ψ] at hψ_hit; linarith, hm_h.2.2.2.1⟩⟩

/-- Fold box `y ≤ φ x` → exits `x = xm + η₁` into the bottom fast-jump strip. -/
private lemma capture_fold_to_strip (C : CaptureBounds h) (P : SectionParams C) :
    Captures C (fun p ↦ p.1 ∈ Icc (xm - P.ηFold) (xm + P.η₁) ∧
        p.2 ≤ φ p.1 ∧ |p.2 - φ xm| ≤ P.δStrip / 4)
      (fun p ↦ p.1 = xm + P.η₁ ∧ |p.2 - φ xm| ≤ P.δStrip / 2) := by
  have hbelow := capture_fold_below_xm C P
  have habove : Captures C (fun p ↦ p.1 ∈ Icc (xm - P.ηFold) (xm + P.η₁) ∧
      p.2 ≤ φ p.1 ∧ φ xm < p.2 ∧ |p.2 - φ xm| ≤ P.δStrip / 4)
    (fun p ↦ (p.1 = xm + P.η₁ ∧ |p.2 - φ xm| ≤ P.δStrip / 2) ∨
      (p.1 ∈ Icc (xm - P.ηFold) (xm + P.η₁) ∧ p.2 ≤ φ xm ∧ |p.2 - φ xm| ≤ P.δStrip / 4)) := by
    refine ⟨1, one_pos, fun ε hε Vtilde L hLip hVt p₀ ⟨hp₀x, hp₀_le, hy_gt, hp₀_d⟩ ↦ ?_⟩
    rcases hp₀x.2.eq_or_lt with hx_eq | hx_lt
    · exact ⟨0, le_rfl, fun t ht ↦ by
        rw [le_antisymm ht.2 ht.1, globalSolution_zero]
        have hm := fold_box_mem_left C P ⟨by linarith [hp₀x.1, P.hη_fold_pos], hp₀x.2⟩
          (by linarith [P.hδ_strip_pos])
        exact C.hleft_box_K _ hm.1 _ hm.2.1,
       Or.inl ⟨by rw [globalSolution_zero, hx_eq],
        by rw [globalSolution_zero]; linarith [P.hδ_strip_pos]⟩⟩
    · set z := globalSolution Vtilde hLip p₀
      have hz_cont := continuous_globalSolution_apply Vtilde hLip p₀
      have hz0 : z 0 = p₀ := globalSolution_zero Vtilde hLip p₀
      set T : ℝ := (P.δStrip / 4) / C.mG + 1
      have hT_pos : 0 < T := by have := P.hδ_strip_pos; have := C.hm_g; positivity
      let ψ : ℝ → ℝ := fun t ↦ min ((xm + P.η₁) - (z t).1) ((z t).2 - φ xm)
      let hb : Fin 3 → ℝ → ℝ
        | ⟨0, _⟩ => fun t ↦ C.phiClamp (z t).1 - (z t).2
        | ⟨1, _⟩ => fun t ↦ (z t).1 - (xm - 2 * P.ηFold)
        | ⟨2, _⟩ => fun t ↦ (φ xm + P.δStrip / 4) - (z t).2
      have hx_oo : ∀ {x}, x ∈ Icc (xm - 2 * P.ηFold) (xm + P.η₁) →
          x ∈ Ioo (xA - 4 * C.δW) (xC + 4 * C.δW) := fun hx ↦
        ⟨by linarith [hx.1, h.xA_lt_xm, P.hη_fold_η₁, P.hη₁_δ₁, C.hδ₁_le, C.hδ₀_W, C.hδW_pos],
         by linarith [hx.2, P.hη₁_δ₁, C.hδ₁_le, C.hδ₀_W, h.xm_lt_xM, h.xM_lt_xC, C.hδW_pos]⟩
      have hmem : ∀ {s}, 0 ≤ ψ s → (∀ i, 0 ≤ hb i s) →
          (z s).1 ∈ Icc (xA - C.δ₀) (xm + C.δ₀) ∧ |(z s).2 - φ (z s).1| ≤ C.δ₀ ∧
          (z s).1 ∈ Icc (xm - 2 * P.ηFold) (xm + P.η₁) ∧
          (z s).2 ∈ Icc (φ xm) (φ xm + P.δStrip / 4) ∧ (z s).2 ≤ φ (z s).1 :=
        fun {s} hψs hbi ↦ by
          have h0 := hbi 0; have h1 := hbi 1; have h2 := hbi 2; dsimp [ψ, hb] at hψs h0 h1 h2
          have hx : (z s).1 ∈ Icc (xm - 2 * P.ηFold) (xm + P.η₁) :=
            ⟨by linarith, by linarith [(le_min_iff.mp hψs).1]⟩
          have hpc := C.phiClamp_eq (Ioo_subset_Icc_self (hx_oo hx))
          have hy_abs : |(z s).2 - φ xm| ≤ P.δStrip / 2 := abs_le.mpr
            ⟨by linarith [(le_min_iff.mp hψs).2, P.hδ_strip_pos], by linarith [P.hδ_strip_pos]⟩
          have hf := fold_box_mem_left C P hx hy_abs
          exact ⟨hf.1, hf.2.1, hx, ⟨by linarith [(le_min_iff.mp hψs).2], by linarith⟩, by linarith⟩
      have hpc0 : C.phiClamp p₀.1 = φ p₀.1 := C.phiClamp_eq (Ioo_subset_Icc_self (hx_oo
        ⟨by linarith [hp₀x.1, P.hη_fold_pos], hp₀x.2⟩))
      obtain ⟨t₁, ht₁, hψ₁, hgood₁⟩ :=
        exists_first_hit_in_trapping_box (ψ := ψ) (hb := hb) hT_pos
        ((continuous_const.sub hz_cont.fst).min (hz_cont.snd.sub continuous_const))
        (fun i ↦ by fin_cases i <;>
          [exact (C.continuous_phiClamp.comp hz_cont.fst).sub hz_cont.snd;
           exact hz_cont.fst.sub continuous_const; exact continuous_const.sub hz_cont.snd])
        (by dsimp [ψ]; rw [hz0]; exact le_min (by linarith) (by linarith))
        (fun i ↦ by fin_cases i <;> (dsimp [hb]; rw [hz0]; linarith [hpc0, hp₀x.1, P.hη_fold_pos,
          (abs_le.mp hp₀_d).2]))
        (fun s hs hgood i ↦ by
          have hm := hmem (hgood s ⟨hs.1, le_rfl⟩).1 (hgood s ⟨hs.1, le_rfl⟩).2
          have hK := C.hleft_box_K _ hm.1 _ hm.2.1; have hg := C.hleft_g _ hm.1 _ hm.2.1
          have hd1 := C.hasDerivAt_fst_of_mem_K2 hLip hVt hK
          have hd2 := C.hasDerivAt_snd_of_mem_K2 hLip hVt hK
          have hdp := C.hasDerivAt_phiClamp_fst hLip hVt hK (hx_oo hm.2.2.1)
          have hpc := C.phiClamp_eq (Ioo_subset_Icc_self (hx_oo hm.2.2.1))
          fin_cases i
          · refine ⟨_, hdp.fun_sub hd2, fun h0 ↦ ?_⟩
            have heq : (z s).2 = φ (z s).1 := by dsimp [hb] at h0; linarith
            have hg2 := hg.2; rw [heq] at hg2
            rw [heq, f_eq_zero_left C hm.1, zero_div, mul_zero]; linarith [hg2, C.hm_g]
          · refine ⟨_, hd1.sub_const _, fun h0 ↦ False.elim ?_⟩
            have hxs : (z s).1 = xm - 2 * P.ηFold := by dsimp [hb] at h0; linarith
            have hmo := x_mono_left_below C hε.1 hLip hVt hs.1 fun r hr ↦
              let m := hmem (hgood r hr).1 (hgood r hr).2; ⟨m.1, m.2.1, m.2.2.2.2⟩
            linarith [hp₀x.1, P.hη_fold_pos]
          · exact ⟨_, (hasDerivAt_const _ _).fun_sub hd2, fun _ ↦ by linarith [hg.2, C.hm_g]⟩)
        (fun hfull ↦ by
          have hdec := C.y_le_sub_mul_left hLip hVt hT_pos.le fun r hr ↦
            ⟨(hmem (hfull r hr).1.le (hfull r hr).2).1, (hmem (hfull r hr).1.le (hfull r hr).2).2.1⟩
          have hψT := (hfull T ⟨hT_pos.le, le_rfl⟩).1; dsimp [ψ] at hψT
          have hcalc : C.mG * T = P.δStrip / 4 + C.mG := by dsimp [T]; field_simp [C.hm_g.ne']
          linarith [(lt_min_iff.mp hψT).2, (abs_le.mp hp₀_d).2, C.hm_g])
      have hm₁ := hmem (hgood₁ t₁ ⟨ht₁.1, le_rfl⟩).1 (hgood₁ t₁ ⟨ht₁.1, le_rfl⟩).2
      refine ⟨t₁, ht₁.1, fun s hs ↦
        let hm := hmem (hgood₁ s hs).1 (hgood₁ s hs).2; C.hleft_box_K _ hm.1 _ hm.2.1, ?_⟩
      dsimp [ψ] at hψ₁
      rcases min_cases ((xm + P.η₁) - (z t₁).1) ((z t₁).2 - φ xm) with ⟨heq, _⟩ | ⟨heq, _⟩
      · exact Or.inl ⟨by linarith, abs_le.mpr
          ⟨by linarith [hm₁.2.2.2.1.1, P.hδ_strip_pos],
           by linarith [hm₁.2.2.2.1.2, P.hδ_strip_pos]⟩⟩
      · have hy₁ : (z t₁).2 = φ xm := by linarith
        have hmo := x_mono_left_below C hε.1 hLip hVt ht₁.1 fun r hr ↦
          let m := hmem (hgood₁ r hr).1 (hgood₁ r hr).2; ⟨m.1, m.2.1, m.2.2.2.2⟩
        exact Or.inr ⟨⟨hp₀x.1.trans hmo, hm₁.2.2.1.2⟩, hy₁.le,
          by rw [hy₁, sub_self, abs_zero]; linarith [P.hδ_strip_pos]⟩
  have hdone : Captures C (fun p ↦ p.1 = xm + P.η₁ ∧ |p.2 - φ xm| ≤ P.δStrip / 2)
      (fun p ↦ p.1 = xm + P.η₁ ∧ |p.2 - φ xm| ≤ P.δStrip / 2) :=
    Captures.zero_of_mem fun p hp ↦
      let hm := fold_box_mem_left C P ⟨by linarith [hp.1, P.hη_fold_pos, P.hη₁_pos], hp.1.le⟩ hp.2
      ⟨C.hleft_box_K _ hm.1 _ hm.2.1, hp⟩
  exact (hbelow.or_left (habove.trans (hdone.or_left hbelow))).mono
    (fun p hp ↦ (le_or_gt p.2 (φ xm)).imp (fun hle ↦ ⟨hp.1, hle, hp.2.2⟩)
      (fun hgt ↦ ⟨hp.1, hp.2.1, hgt, hp.2.2⟩)) (fun _ h ↦ h)

end LowerLeftAndFold

/-! ## 3. Assembly and Global Basin-Capture Theorem -/

section Assembly

variable {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
  {h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC}

/-- Landing box near `xC` → right Poincaré section `Σ_R`. -/
private lemma capture_landing_box_to_right_section (C : CaptureBounds h) (P : SectionParams C) :
    Captures C (fun p ↦ p.1 ∈ Icc (xC - C.δ₂ / 2) (xC + C.δ₂ / 2) ∧ |p.2 - φ xC| ≤ P.δLand)
      P.InRightSection :=
  (capture_landing_box_to_lower_right_tube C P).trans
    ((capture_upper_left_tube_to_section C.reflect P.reflect).reflect.mono
      (fun p hp ↦ (P.inUpperLeftTube_reflect p).mpr hp)
      (fun p hp ↦ (P.inLeftSection_reflect p).mp hp))

/-- Full lower-left & fold-to-right-section capture. -/
private lemma capture_lower_left_to_right_section (C : CaptureBounds h) (P : SectionParams C) :
    Captures C (fun p ↦ p.1 ∈ Icc (C.x₀ - P.δSec) (xm + P.ηFold) ∧ p.2 ≤ C.y₀ ∧
        |p.2 - φ p.1| ≤ P.δTube) P.InRightSection := by
  let Below (p : ℝ × ℝ) : Prop :=
    p.1 ∈ Icc (C.x₀ - P.δSec) (xm + P.ηFold) ∧ p.2 ≤ φ p.1 ∧ φ p.1 - p.2 ≤ P.δTube
  let InFold (p : ℝ × ℝ) : Prop :=
    p.1 ∈ Icc (xm - P.ηFold) (xm + P.ηFold) ∧ p.2 ≤ φ p.1 ∧ φ p.1 - p.2 ≤ P.δTube
  have hmemK : ∀ p : ℝ × ℝ, p.1 ∈ Icc (C.x₀ - P.δSec) (xm + P.ηFold) → |p.2 - φ p.1| ≤ P.δTube →
      p ∈ Metric.cthickening (2 * C.δW) (singularCycleClosure φ xA xm xM xC) := fun p hx hd ↦
    C.hleft_box_K _ ⟨by linarith [hx.1, C.hx₀.1, P.hδ_sec_L2, C.hδ₀_pos],
      by linarith [hx.2, P.hη_fold_η₁, P.hη₁_δ₁, C.hδ₁_le, C.hδ₀_pos]⟩ _
      (hd.trans (by linarith [P.hδ_tube_δ₀, C.hδ₀_pos]))
  have h1a : Captures C (fun p ↦ p.1 ∈ Icc (C.x₀ - P.δSec) (xm + P.ηFold) ∧ p.2 ≤ φ p.1 ∧
      |p.2 - φ p.1| ≤ P.δTube) Below :=
    Captures.zero_of_mem fun p hp ↦
      ⟨hmemK p hp.1 hp.2.2, hp.1, hp.2.1, by linarith [(abs_le.mp hp.2.2).1]⟩
  have h1 : Captures C (fun p ↦ p.1 ∈ Icc (C.x₀ - P.δSec) (xm + P.ηFold) ∧ p.2 ≤ C.y₀ ∧
      |p.2 - φ p.1| ≤ P.δTube) Below :=
    (h1a.or_left ((capture_lower_left_above_to_curve C P).mono (fun _ h ↦ h) fun p hp ↦
      ⟨⟨by linarith [hp.1.1, P.hδ_sec_pos], hp.1.2⟩, hp.2.le, by linarith [P.hδ_tube_pos]⟩)).mono
      (fun p hp ↦ (le_or_gt p.2 (φ p.1)).imp (fun hle ↦ ⟨hp.1, hle, hp.2.2⟩)
        (fun hgt ↦ ⟨hp.1, hp.2.1, sub_pos.mpr hgt, by linarith [(abs_le.mp hp.2.2).2]⟩))
      (fun _ h ↦ h)
  have h2b : Captures C (fun p ↦ (C.x₀ - P.δSec ≤ p.1 ∧ xm - P.ηFold < p.1 ∧
      p.1 ≤ xm + P.ηFold) ∧ p.2 ≤ φ p.1 ∧ φ p.1 - p.2 ≤ P.δTube) InFold :=
    Captures.zero_of_mem fun p hp ↦
      ⟨hmemK p ⟨hp.1.1, hp.1.2.2⟩ (abs_le.mpr ⟨by linarith [hp.2.2], by linarith [hp.2.1,
        P.hδ_tube_pos]⟩), ⟨hp.1.2.1.le, hp.1.2.2⟩, hp.2⟩
  have h2 : Captures C Below InFold :=
    (((capture_lower_left_below_to_fold C P).mono (fun _ h ↦ h) fun p hp ↦
      ⟨⟨by linarith [hp.1], by linarith [hp.1, P.hη_fold_pos]⟩, hp.2⟩).or_left h2b).mono
      (fun p hp ↦ (le_or_gt p.1 (xm - P.ηFold)).imp (fun hle ↦ ⟨⟨hp.1.1, hle⟩, hp.2⟩)
        (fun hgt ↦ ⟨⟨hp.1.1, hgt, hp.1.2⟩, hp.2⟩)) (fun _ h ↦ h)
  have h3 : Captures C InFold (fun p ↦ p.1 = xm + P.η₁ ∧ |p.2 - φ xm| ≤ P.δStrip / 2) :=
    (capture_fold_to_strip C P).mono (fun p hp ↦ by
      have hxm : p.1 ∈ Icc (xm - C.δ₁) (xm + C.δ₁) :=
        ⟨by linarith [hp.1.1, P.hη_fold_η₁, P.hη₁_δ₁, C.hδ₁_pos],
         by linarith [hp.1.2, P.hη_fold_η₁, P.hη₁_δ₁, C.hδ₁_pos]⟩
      have hφ := C.hfold_m_phi p.1 hxm
      have habs : |p.1 - xm| ≤ P.ηFold := abs_le.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
      have hsq : (p.1 - xm) ^ 2 ≤ P.ηFold ^ 2 := by
        nlinarith [sq_abs (p.1 - xm), P.hη_fold_pos, habs, abs_nonneg (p.1 - xm)]
      have hφ_le := hφ.2.trans ((mul_le_mul_of_nonneg_left hsq C.hC_φ_pos.le).trans P.hη_fold_strip)
      have hφ_ge : φ xm ≤ φ p.1 := by nlinarith [hφ.1, sq_nonneg (p.1 - xm), C.hc_φ]
      exact ⟨⟨hp.1.1, by linarith [hp.1.2, P.hη_fold_η₁, P.hη₁_pos]⟩, hp.2.1,
        abs_le.mpr ⟨by linarith [hp.2.2, P.hδ_tube_strip, P.hδ_strip_pos],
          by linarith [hp.2.1, P.hδ_strip_pos]⟩⟩) (fun _ h ↦ h)
  have h4 : Captures C (fun p ↦ p.1 = xm + P.η₁ ∧ |p.2 - φ xm| ≤ P.δStrip / 2)
      (fun p ↦ p.1 = xC - C.δ₂ / 2 ∧ |p.2 - φ xC| ≤ P.δLand) :=
    (capture_bottom_jump_strip_to_landing_box C P).mono (fun p hp ↦
      ⟨⟨hp.1.ge, by linarith [hp.1, P.hη₁_δ₁, C.hδ₁_le, C.hδ₂_le, C.hδ₀_M, C.hδ₀_R1,
        C.hx₀_R.1, C.hx₀_R.2, C.hδ₀_pos, h.xm_lt_xM]⟩, hp.2⟩) (fun _ h ↦ h)
  have h5 : Captures C (fun p ↦ p.1 = xC - C.δ₂ / 2 ∧ |p.2 - φ xC| ≤ P.δLand) P.InRightSection :=
    (capture_landing_box_to_right_section C P).mono
      (fun p hp ↦ ⟨⟨hp.1.ge, by linarith [hp.1, C.hδ₂_pos]⟩, hp.2⟩) (fun _ h ↦ h)
  exact (((h1.trans h2).trans h3).trans h4).trans h5

private lemma phi_section_hi {C : CaptureBounds h} (P : SectionParams C) :
    φ (C.x₀ + P.δSec) ≤ C.y₀ - 2 * P.δTube := by
  have h1 := P.phi_sub_y₀_lower (u := C.x₀ + P.δSec)
    ⟨by linarith [C.hx₀.1, C.hδ₂_pos, P.hδ_sec_pos], le_rfl⟩
  rw [show C.x₀ + P.δSec - C.x₀ = P.δSec by ring, abs_of_pos P.hδ_sec_pos] at h1
  have hanti : φ (C.x₀ + P.δSec) ≤ C.y₀ := by
    rw [← C.hφx₀]; exact C.phi_strictAntiOn_left.antitoneOn
      ⟨by linarith [C.hx₀.1, C.hδ₀_pos], C.hx₀.2.le⟩
      ⟨by linarith [C.hx₀.1, C.hδ₀_pos, P.hδ_sec_pos], by linarith [C.hx₀.2, P.hδ_sec_L1]⟩
      (by linarith [P.hδ_sec_pos])
  rw [abs_of_nonpos (sub_nonpos.mpr hanti)] at h1; linarith [P.hδ_tube_sL]

private lemma phi_section_lo {C : CaptureBounds h} (P : SectionParams C) :
    C.y₀ + 2 * P.δTube ≤ φ (C.x₀ - P.δSec) := by
  have h1 := P.phi_sub_y₀_lower (u := C.x₀ - P.δSec)
    ⟨by linarith [C.hx₀.1, P.hδ_sec_L2, C.hδ₂_pos], by linarith [P.hδ_sec_pos]⟩
  rw [show C.x₀ - P.δSec - C.x₀ = -P.δSec by ring, abs_neg, abs_of_pos P.hδ_sec_pos] at h1
  have hanti : C.y₀ ≤ φ (C.x₀ - P.δSec) := by
    rw [← C.hφx₀]; exact C.phi_strictAntiOn_left.antitoneOn
      ⟨by linarith [C.hx₀.1, P.hδ_sec_L2, C.hδ₀_pos], by linarith [C.hx₀.2, P.hδ_sec_pos]⟩
      ⟨by linarith [C.hx₀.1, C.hδ₀_pos], C.hx₀.2.le⟩ (by linarith [P.hδ_sec_pos])
  rw [abs_of_nonneg (sub_nonneg.mpr hanti)] at h1; linarith [P.hδ_tube_sL]

/-- Left-branch neighborhood capture (`q.1 ∈ [xA, xm]`, `q.2 = φ q.1`) → hits `Σ_L ∨ Σ_R`. -/
private lemma capture_left_branch_nbhd (C : CaptureBounds h) (P : SectionParams C) :
    ∃ δ > 0, δ ≤ C.δW ∧ Captures C
      (fun p ↦ ∃ q : ℝ × ℝ, q.1 ∈ Icc xA xm ∧ q.2 = φ q.1 ∧ dist p q < δ)
      (fun p ↦ P.InLeftSection p ∨ P.InRightSection p) := by
  set L_l : ℝ := C.C₁ * (xm - xA + C.δ₀)
  have hL_l : 0 < L_l := mul_pos C.hC₁_pos (by linarith [h.xA_lt_xm, C.hδ₀_pos])
  have h4C : 0 < 4 * C.Cφ := by have := C.hC_φ_pos; positivity
  have hδ_ex : ∃ δ > 0, δ ≤ C.δW ∧ δ ≤ C.δ₂ / 2 ∧ δ ≤ P.ηFold / 2 ∧
      (L_l + 1) * δ ≤ P.δTube / 4 ∧ C.Cφ * δ ^ 2 ≤ P.δTube / 4 ∧ δ ≤ P.δLand / 2 := by
    let δ := min C.δW (min (C.δ₂ / 2) (min (P.ηFold / 2) (min (P.δTube / (4 * (L_l + 1)))
      (min (Real.sqrt (P.δTube / (4 * C.Cφ))) (P.δLand / 2)))))
    have hδp : 0 < δ :=
      lt_min C.hδW_pos (lt_min (half_pos C.hδ₂_pos) (lt_min (half_pos P.hη_fold_pos)
      (lt_min (div_pos P.hδ_tube_pos (by positivity))
        (lt_min (Real.sqrt_pos.mpr (div_pos P.hδ_tube_pos h4C)) (half_pos P.hδ_land_pos)))))
    have hle : δ ≤ C.δW ∧ δ ≤ C.δ₂ / 2 ∧ δ ≤ P.ηFold / 2 ∧ δ ≤ P.δTube / (4 * (L_l + 1)) ∧
        δ ≤ Real.sqrt (P.δTube / (4 * C.Cφ)) ∧ δ ≤ P.δLand / 2 := by
      simp only [δ, min_le_iff, le_refl, true_or, or_true, and_self]
    exact ⟨δ, hδp, hle.1, hle.2.1, hle.2.2.1,
      by linarith [(le_div_iff₀ (by positivity : 0 < 4 * (L_l + 1))).mp hle.2.2.2.1],
      by linarith [mul_sq_le_of_le_sqrt h4C P.hδ_tube_pos.le hδp.le hle.2.2.2.2.1], hle.2.2.2.2.2⟩
  obtain ⟨δ, hδ_pos, hδ_W, hδ_2, hδ_f, hδ_lip, hδ_Cφ, hδ_la⟩ := hδ_ex
  refine ⟨δ, hδ_pos, hδ_W,
    (((capture_upper_left_tube_to_section C P).mono (fun _ h ↦ h) fun _ h ↦ Or.inl h).or_left
      ((capture_lower_left_to_right_section C P).mono (fun _ h ↦ h) fun _ h ↦ Or.inr h)).mono
      (fun p₀ ⟨q, hqx, hqy, hdist⟩ ↦ ?_) (fun _ h ↦ h)⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hdist
  have hpx : p₀.1 ∈ Icc (xA - C.δ₂ / 2) (xm + P.ηFold) :=
    ⟨by linarith [(abs_lt.mp hdist.1).1, hqx.1],
     by linarith [(abs_lt.mp hdist.1).2, hqx.2, P.hη_fold_pos]⟩
  have hpd : |p₀.2 - φ p₀.1| ≤ P.δTube := by
    have htri := abs_sub_le p₀.2 (φ q.1) (φ p₀.1); rw [abs_sub_comm (φ q.1)] at htri
    rcases le_total p₀.1 xm with hle | hgt
    · have hlip := phi_lip_left C ⟨by linarith [hpx.1, C.hδ₂_le, C.hδ₂_pos], hle⟩
        ⟨by linarith [hqx.1, C.hδ₀_pos], hqx.2⟩
      have := mul_le_mul_of_nonneg_left hdist.1.le hL_l.le
      rw [hqy] at hdist; linarith [P.hδ_tube_pos]
    · have hpφ := C.hfold_m_phi p₀.1 ⟨by linarith [C.hδ₁_pos],
        by linarith [hpx.2, P.hη_fold_η₁, P.hη₁_δ₁, C.hδ₁_pos]⟩
      have hqφ := C.hfold_m_phi q.1 ⟨by linarith [(abs_lt.mp hdist.1).2, P.hη_fold_η₁, P.hη₁_δ₁,
        C.hδ₁_pos], by linarith [hqx.2, C.hδ₁_pos]⟩
      have hsq1 : (p₀.1 - xm) ^ 2 ≤ δ ^ 2 := by nlinarith [(abs_lt.mp hdist.1).2, hqx.2, hδ_pos]
      have hsq2 : (q.1 - xm) ^ 2 ≤ δ ^ 2 := by nlinarith [(abs_lt.mp hdist.1).2, hqx.2, hδ_pos]
      have : |φ p₀.1 - φ q.1| ≤ P.δTube / 2 := abs_le.mpr
        ⟨by nlinarith [hpφ.1, hqφ.2, sq_nonneg (p₀.1 - xm), C.hc_φ, C.hC_φ_pos],
         by nlinarith [hqφ.1, hpφ.2, sq_nonneg (q.1 - xm), C.hc_φ, C.hC_φ_pos]⟩
      rw [hqy] at hdist; nlinarith [hL_l, hδ_pos]
  rcases le_or_gt C.y₀ p₀.2 with hy_ge | hy_lt
  · refine Or.inl ⟨⟨hpx.1, ?_⟩, ⟨hy_ge, ?_⟩, hpd⟩
    · by_contra! hgt_x
      have hφ_hi : φ p₀.1 ≤ C.y₀ - 2 * P.δTube := by
        rcases le_total p₀.1 xm with hle | hgt
        · have := C.phi_strictAntiOn_left.antitoneOn
            ⟨by linarith [C.hx₀.1, C.hδ₀_pos, P.hδ_sec_pos], by linarith [C.hx₀.2, P.hδ_sec_L1]⟩
            ⟨by linarith [hpx.1, C.hδ₂_le, C.hδ₂_pos], hle⟩ hgt_x.le
          linarith [phi_section_hi P]
        · have hpφ := (C.hfold_m_phi p₀.1 ⟨by linarith [C.hδ₁_pos],
            by linarith [hpx.2, P.hη_fold_η₁, P.hη₁_δ₁, C.hδ₁_pos]⟩).2
          have hsq : (p₀.1 - xm) ^ 2 ≤ P.ηFold ^ 2 := by nlinarith [hpx.2, P.hη_fold_pos]
          have : φ p₀.1 - φ xm ≤ P.δStrip / 32 := by nlinarith [P.hη_fold_strip, C.hC_φ_pos]
          rw [C.hy₀]; linarith [P.hδ_strip_land, P.hδ_land_eq, P.hδ_y_gap, P.hδ_tube_gap,
            (IsRelaxationOscillatorOn.phi_xm_lt_phi_xM h)]
      linarith [(abs_le.mp hpd).2, P.hδ_tube_pos]
    · have hφq := C.phi_strictAntiOn_left.antitoneOn ⟨by linarith [C.hδ₀_pos], h.xA_lt_xm.le⟩
        ⟨by linarith [hqx.1, C.hδ₀_pos], hqx.2⟩ hqx.1
      linarith [(abs_lt.mp hdist.2).2, hqy, hδ_la, P.hδ_land_eq, P.hδ_y_pos]
  · refine Or.inr ⟨⟨?_, hpx.2⟩, hy_lt.le, hpd⟩
    by_contra! hlt_x
    have := C.phi_strictAntiOn_left.antitoneOn
      ⟨by linarith [hpx.1, C.hδ₂_le, C.hδ₂_pos], by linarith [C.hx₀.2, P.hδ_sec_pos]⟩
      ⟨by linarith [C.hx₀.1, P.hδ_sec_L2, C.hδ₀_pos], by linarith [C.hx₀.2, P.hδ_sec_pos]⟩ hlt_x.le
    linarith [(abs_le.mp hpd).1, phi_section_lo P, P.hδ_tube_pos]

/-- Bottom-jump neighborhood capture (`q.1 ∈ [xm, xC]`, `q.2 = φ xm`) → hits `Σ_R`. -/
private lemma capture_bottom_jump_nbhd (C : CaptureBounds h) (P : SectionParams C) :
    ∃ δ > 0, δ ≤ C.δW ∧ Captures C
      (fun p ↦ ∃ q : ℝ × ℝ, q.1 ∈ Icc xm xC ∧ q.2 = φ xm ∧ dist p q < δ) P.InRightSection := by
  have hδ_ex : ∃ δ > 0, δ ≤ C.δW ∧ δ ≤ C.δ₂ / 2 ∧ δ ≤ P.ηFold / 2 ∧ δ ≤ P.δTube / 2 ∧
      δ ≤ P.δStrip / 4 ∧ δ ≤ P.δLand / 2 ∧ δ ≤ C.cφ * P.ηFold ^ 2 := by
    let δ := min C.δW (min (C.δ₂ / 2) (min (P.ηFold / 2) (min (P.δTube / 2)
      (min (P.δStrip / 4) (min (P.δLand / 2) (C.cφ * P.ηFold ^ 2))))))
    have hδp : 0 < δ :=
      lt_min C.hδW_pos (lt_min (half_pos C.hδ₂_pos) (lt_min (half_pos P.hη_fold_pos)
      (lt_min (half_pos P.hδ_tube_pos) (lt_min (by linarith [P.hδ_strip_pos])
        (lt_min (half_pos P.hδ_land_pos) (mul_pos C.hc_φ (sq_pos_of_pos P.hη_fold_pos)))))))
    exact ⟨δ, hδp, by simp only [δ, min_le_iff, le_refl, true_or, or_true, and_self]⟩
  obtain ⟨δ, hδ_pos, hδ_W, hδ_2, hδ_f, hδ_tb, hδ_st, hδ_la, hδ_cf⟩ := hδ_ex
  have h2R := capture_landing_box_to_right_section C P
  have h3R : Captures C (fun p ↦ p.1 ∈ Icc (xm + P.η₁) (xC - C.δ₂ / 2) ∧
    |p.2 - φ xm| ≤ P.δStrip / 2)
      P.InRightSection :=
    (capture_bottom_jump_strip_to_landing_box C P).trans
      (h2R.mono (fun p hp ↦ ⟨⟨hp.1.ge, by linarith [hp.1, C.hδ₂_pos]⟩, hp.2⟩) fun _ h ↦ h)
  have h4cR : Captures C (fun p ↦ p.1 ∈ Icc (xm - P.ηFold) (xm + P.η₁) ∧ p.2 ≤ φ p.1 ∧
      |p.2 - φ xm| ≤ P.δStrip / 4) P.InRightSection :=
    (capture_fold_to_strip C P).trans
      (h3R.mono (fun p hp ↦ ⟨⟨hp.1.ge, by linarith [hp.1, P.hη₁_δ₁, C.hδ₁_le, C.hδ₂_le,
        C.hδ₀_M, C.hδ₀_R1, C.hx₀_R.1, C.hx₀_R.2, C.hδ₀_pos, h.xm_lt_xM]⟩, hp.2⟩) fun _ h ↦ h)
  refine ⟨δ, hδ_pos, hδ_W,
    (((h4cR.or_left (capture_lower_left_to_right_section C P)).or_left (h3R.or_left h2R))).mono
      (fun p₀ ⟨q, hqx, hqy, hdist⟩ ↦ ?_) (fun _ h ↦ h)⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, hqy] at hdist
  have hpx_lo : xm - P.ηFold ≤ p₀.1 := by linarith [(abs_lt.mp hdist.1).1, hqx.1, P.hη_fold_pos]
  have hpx_hi : p₀.1 ≤ xC + C.δ₂ / 2 := by linarith [(abs_lt.mp hdist.1).2, hqx.2]
  rcases le_or_gt p₀.1 (xm + P.η₁) with hx1 | hx1
  · rcases le_or_gt p₀.2 (φ p₀.1) with hle_φ | hgt_φ
    · exact Or.inl (Or.inl ⟨⟨hpx_lo, hx1⟩, hle_φ, hdist.2.le.trans hδ_st⟩)
    · have hx_fold : p₀.1 ≤ xm + P.ηFold := by
        by_contra! hgt_f
        have hφ := (C.hfold_m_phi p₀.1 ⟨by linarith [C.hδ₁_pos],
          by linarith [hx1, P.hη₁_δ₁, C.hδ₁_pos]⟩).1
        have hsq : P.ηFold ^ 2 ≤ (p₀.1 - xm) ^ 2 := by nlinarith [P.hη_fold_pos]
        nlinarith [(abs_lt.mp hdist.2).2, C.hc_φ, hδ_cf]
      have hφ_ge := phi_ge_phi_xm C (x := p₀.1)
        ⟨by linarith [hpx_lo, h.xA_lt_xm, P.hη_fold_η₁, P.hη₁_δ₁, C.hδ₁_le, C.hδ₀_pos],
         by linarith [hx1, P.hη₁_δ₁, C.hδ₁_pos]⟩
      exact Or.inl (Or.inr ⟨⟨by linarith [hpx_lo, C.hx₀.2, P.hδ_sec_pos, P.hη_fold_η₁, P.hη₁_δ₁,
          C.hδ₁_le, C.hδ₀_L1], hx_fold⟩,
        by rw [C.hy₀]; linarith [(abs_lt.mp hdist.2).2, hδ_la, P.hδ_land_eq, P.hδ_y_gap,
          (IsRelaxationOscillatorOn.phi_xm_lt_phi_xM h)],
        abs_le.mpr ⟨by linarith [P.hδ_tube_pos], by linarith [(abs_lt.mp hdist.2).2,
          P.hδ_tube_pos]⟩⟩)
  · rcases le_or_gt p₀.1 (xC - C.δ₂ / 2) with hx2 | hx2
    · exact Or.inr (Or.inl ⟨⟨hx1.le, hx2⟩, by linarith [hdist.2, hδ_st, P.hδ_strip_pos]⟩)
    · exact Or.inr (Or.inr ⟨⟨hx2.le, hpx_hi⟩, by rw [h.anchor_right]; linarith [hdist.2, hδ_la,
        P.hδ_land_pos]⟩)

/-- Every trajectory starting sufficiently close to the singular relaxation cycle
`singularCycleClosure φ xA xm xM xC` remains inside the closed `2 * B.δW`-thickening of the
singular cycle and hits the transverse horizontal Poincaré section `[B.x₀ - δ_s, B.x₀ + δ_s] ×
{B.y₀}` in finite nonnegative time for all sufficiently small `ε > 0`. -/
theorem exists_basin_capture_to_section
    {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
    (h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC)
    {W : Set (ℝ × ℝ)} (hW_sub : W ⊆ I ×ˢ J)
    (B : RelaxationBounds h W)
    {δ_s : ℝ} (hδ_s_pos : 0 < δ_s) :
    ∃ δ_U ε_cap : ℝ, 0 < δ_U ∧ δ_U ≤ B.δW ∧ 0 < ε_cap ∧
      ∀ ε ∈ Set.Ioo 0 ε_cap,
        ∀ (Vtilde : ℝ × ℝ → ℝ × ℝ) (L : ℝ≥0) (hLip : LipschitzWith L Vtilde),
          (∀ p ∈ Metric.cthickening (3 * B.δW) (singularCycleClosure φ xA xm xM xC),
            Vtilde p = slowFastField ε f g p) →
          ∀ p₀ ∈ Metric.thickening δ_U (singularCycleClosure φ xA xm xM xC),
            ∃ t_hit : ℝ, 0 ≤ t_hit ∧
              (∀ t ∈ Set.Icc 0 t_hit,
                globalSolution Vtilde hLip p₀ t ∈
                  Metric.cthickening (2 * B.δW) (singularCycleClosure φ xA xm xM xC)) ∧
              (globalSolution Vtilde hLip p₀ t_hit).1 ∈ Set.Icc (B.x₀ - δ_s) (B.x₀ + δ_s) ∧
              (globalSolution Vtilde hLip p₀ t_hit).2 = B.y₀ := by
  let C : CaptureBounds h := CaptureBounds.ofRelaxationBounds hW_sub B
  obtain ⟨hCx₀, hCy₀, hCδW⟩ := CaptureBounds.ofRelaxationBounds_proj hW_sub B
  have h8C : 0 < 8 * C.Cφ := by have := C.hC_φ_pos; positivity
  have h32C : 0 < 32 * C.Cφ := by have := C.hC_φ_pos; positivity
  let δSec := min δ_s (min (C.δ₀ / 4) (min ((xm - C.x₀) / 8)
    (min ((C.x₀ - xA) / 8) (min ((xC - C.x₀R) / 8) ((C.x₀R - xM) / 8)))))
  have hδ_sec_pos : 0 < δSec := lt_min hδ_s_pos (lt_min (by linarith [C.hδ₀_pos])
    (lt_min (by linarith [C.hx₀.2]) (lt_min (by linarith [C.hx₀.1])
      (lt_min (by linarith [C.hx₀_R.2]) (by linarith [C.hx₀_R.1])))))
  let δY := min (C.c₃ * C.δ₂ / 16) (min (C.δ₀ / 8)
    (min ((φ xM - φ xm) / 16) ((C.C₃ + 2) * C.δ₂ / 2)))
  have hδ_y_pos : 0 < δY := lt_min (by have := C.hc₃; have := C.hδ₂_pos; positivity)
    (lt_min (by linarith [C.hδ₀_pos])
      (lt_min (by linarith [(IsRelaxationOscillatorOn.phi_xm_lt_phi_xM h)])
      (by have := C.hC₃_pos; have := C.hδ₂_pos; positivity)))
  let δLand := δY / 2; have hδ_land_pos : 0 < δLand := half_pos hδ_y_pos
  let η₁ := min (C.δ₁ / 4)
    (min (Real.sqrt (C.δ₀ / (8 * C.Cφ))) (Real.sqrt (δLand / (8 * C.Cφ))))
  have hη₁_pos : 0 < η₁ := lt_min (by linarith [C.hδ₁_pos]) (lt_min
    (Real.sqrt_pos.mpr (div_pos C.hδ₀_pos h8C)) (Real.sqrt_pos.mpr (div_pos hδ_land_pos h8C)))
  let δStrip := min (C.cφ * η₁ ^ 2 / 2) (min (δLand / 2) (min (C.δ₀ / 4) C.δW))
  have hδ_strip_pos : 0 < δStrip := lt_min (by have := C.hc_φ; positivity)
    (lt_min (half_pos hδ_land_pos) (lt_min (by linarith [C.hδ₀_pos]) C.hδW_pos))
  let ηFold := min (η₁ / 2) (Real.sqrt (δStrip / (32 * C.Cφ)))
  have hη_fold_pos : 0 < ηFold := lt_min (half_pos hη₁_pos)
    (Real.sqrt_pos.mpr (div_pos hδ_strip_pos h32C))
  let δTube := min (δStrip / 8) (min (C.δ₀ / 4) (min (C.c₃ * C.δ₂ / 16)
    (min (C.c₁ * ((xm - C.x₀) / 2) * δSec / 2)
      (min (C.c₁ * ((C.x₀R - xM) / 2) * δSec / 2) ((φ xM - φ xm) / 16)))))
  have hδ_tube_pos : 0 < δTube := lt_min (by linarith [hδ_strip_pos])
    (lt_min (by linarith [C.hδ₀_pos]) (lt_min (by have := C.hc₃; have := C.hδ₂_pos; positivity)
      (lt_min (by have := C.hc₁; have : 0 < xm - C.x₀ := sub_pos.mpr C.hx₀.2; positivity)
        (lt_min (by have := C.hc₁; have : 0 < C.x₀R - xM := sub_pos.mpr C.hx₀_R.1; positivity)
          (by linarith [(IsRelaxationOscillatorOn.phi_xm_lt_phi_xM h)])))))
  let P : SectionParams C :=
    { δSec, δY, δLand, η₁, δStrip, ηFold, δTube, hδ_sec_pos, hδ_y_pos, hδ_land_pos,
      hη₁_pos, hδ_strip_pos, hη_fold_pos, hδ_tube_pos, hδ_land_eq := rfl
      hδ_sec_δ₀ := by simp only [δSec, min_le_iff, le_refl, true_or, or_true]
      hδ_sec_L1 := by simp only [δSec, min_le_iff, le_refl, true_or, or_true]
      hδ_sec_L2 := by simp only [δSec, min_le_iff, le_refl, true_or, or_true]
      hδ_sec_R1 := by simp only [δSec, min_le_iff, le_refl, true_or, or_true]
      hδ_sec_R2 := by simp only [δSec, min_le_iff, le_refl, or_true]
      hδ_y_c₃ := min_le_left _ _, hδ_y_δ₀ := (min_le_right _ _).trans (min_le_left _ _)
      hδ_y_gap := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
      hδ_y_C₃ := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
      hη₁_δ₁ := min_le_left _ _
      hη₁_δ₀ := by
        linarith [mul_sq_le_of_le_sqrt h8C C.hδ₀_pos.le hη₁_pos.le
          ((min_le_right _ _).trans (min_le_left _ _))]
      hη₁_land := by
        linarith [mul_sq_le_of_le_sqrt h8C hδ_land_pos.le hη₁_pos.le
          ((min_le_right _ _).trans (min_le_right _ _))]
      hδ_strip_cφ := min_le_left _ _, hδ_strip_land := (min_le_right _ _).trans (min_le_left _ _)
      hδ_strip_δ₀ := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
      hδ_strip_W := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
      hη_fold_η₁ := min_le_left _ _
      hη_fold_strip := by
        linarith [mul_sq_le_of_le_sqrt h32C hδ_strip_pos.le hη_fold_pos.le (min_le_right _ _)]
      hδ_tube_strip := min_le_left _ _, hδ_tube_δ₀ := (min_le_right _ _).trans (min_le_left _ _)
      hδ_tube_c₃ := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
      hδ_tube_sL := (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
        (min_le_left _ _)
      hδ_tube_sR := ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
        (min_le_right _ _)).trans (min_le_left _ _)
      hδ_tube_gap := ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
        (min_le_right _ _)).trans (min_le_right _ _) }
  have hδ_sec_le_s : P.δSec ≤ δ_s := min_le_left _ _
  obtain ⟨δ₁, hδ₁, hδ₁W, hc₁⟩ := capture_left_branch_nbhd C P
  obtain ⟨δ₂, hδ₂, _, hc₂⟩ := capture_bottom_jump_nbhd C P
  obtain ⟨δ₃, hδ₃, _, hc₃⟩ := capture_left_branch_nbhd C.reflect P.reflect
  obtain ⟨δ₄, hδ₄, _, hc₄⟩ := capture_bottom_jump_nbhd C.reflect P.reflect
  have hδU : 0 < min δ₁ (min δ₂ (min δ₃ δ₄)) := lt_min hδ₁ (lt_min hδ₂ (lt_min hδ₃ hδ₄))
  have h12 := hc₁.or_left (hc₂.mono (fun _ h ↦ h) fun _ h ↦ Or.inr h)
  have h34 := (hc₃.reflect.mono (fun _ h ↦ h) fun p hp ↦ by
    rw [P.inLeftSection_reflect, P.inRightSection_reflect] at hp; exact hp.symm).or_left
    (hc₄.reflect.mono (fun _ h ↦ h) fun p hp ↦ Or.inl ((P.inRightSection_reflect p).mp hp))
  have heither : Captures C (fun p ↦ p ∈ Metric.thickening (min δ₁ (min δ₂ (min δ₃ δ₄)))
      (singularCycleClosure φ xA xm xM xC))
      (fun p ↦ P.InLeftSection p ∨ P.InRightSection p) :=
    (h12.or_left h34).mono (fun p₀ hp₀ ↦ by
      obtain ⟨q, hqΓ, hdist⟩ := Metric.mem_thickening_iff.mp hp₀
      rcases hqΓ with ((h1 | h2) | h3) | h4
      · exact Or.inl (Or.inl ⟨q, h1.1, h1.2, hdist.trans_le (min_le_left _ _)⟩)
      · exact Or.inl (Or.inr ⟨q, h2.1, h2.2,
          hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩)
      · exact Or.inr (Or.inl ⟨-q, ⟨by simp [h3.1.2], by simp [h3.1.1]⟩, by simp [h3.2],
          by rw [dist_neg_neg]; exact hdist.trans_le ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_left _ _)))⟩)
      · exact Or.inr (Or.inr ⟨-q, ⟨by simp [h4.1.2], by simp [h4.1.1]⟩, by simp [h4.2],
          by rw [dist_neg_neg]; exact hdist.trans_le ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_right _ _)))⟩)) (fun _ h ↦ h)
  have hback : Captures C (fun p ↦ P.InLeftSection p ∨ P.InRightSection p) P.InLeftSection :=
    (Captures.zero_of_mem (A := P.InLeftSection) fun p hp ↦ ⟨C.hleft_box_K _
      ⟨by linarith [hp.1.1, C.hx₀.1, P.hδ_sec_L2, C.hδ₀_pos],
       by linarith [hp.1.2, C.hx₀.2, P.hδ_sec_L1, C.hδ₀_pos]⟩ _
      (hp.2.2.trans (by linarith [P.hδ_tube_δ₀, C.hδ₀_pos])), hp⟩).or_left
    ((capture_lower_left_to_right_section C.reflect P.reflect).reflect.mono
      (fun p hp ↦ let hR := (P.inLeftSection_reflect p).mpr hp
        ⟨⟨hR.1.1, by linarith [hR.1.2, P.reflect.hδ_sec_L1, C.reflect.hx₀.2,
          P.reflect.hη_fold_pos]⟩,
         hR.2.1.le, hR.2.2⟩)
      (fun p hp ↦ (P.inRightSection_reflect p).mp hp))
  obtain ⟨ε_cap, hε_cap, hcap⟩ := heither.trans hback
  refine ⟨min δ₁ (min δ₂ (min δ₃ δ₄)), ε_cap, hδU, (min_le_left _ _).trans (hCδW ▸ hδ₁W), hε_cap,
    fun ε hε Vtilde L hLip hVt p₀ hp₀ ↦ ?_⟩
  obtain ⟨t_hit, ht_hit, hK, hL⟩ := hcap ε hε Vtilde L hLip (by rwa [hCδW]) p₀ hp₀
  exact ⟨t_hit, ht_hit, by rwa [hCδW] at hK,
    ⟨by linarith [hL.1.1, hCx₀], by linarith [hL.1.2, hCx₀]⟩, hCy₀ ▸ hL.2.1⟩

end Assembly

end PaperLib.ODE
