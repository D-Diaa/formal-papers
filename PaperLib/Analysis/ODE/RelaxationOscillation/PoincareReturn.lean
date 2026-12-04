/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.RelaxationOscillation.HalfCycle
public import PaperLib.Analysis.ODE.RelaxationOscillation.PlanarFlow
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.IntermediateValue

/-!
# Contracting Poincaré Return Map, Relaxation Limit Cycle, and Slow-Manifold Graphs

Constructs the contracting horizontal Poincaré return map, Liouville divergence contraction
estimate, unique fixed-point relaxation limit cycle, $O(\varepsilon^{2/3})$ Hausdorff convergence
to `ODE.singularCycleClosure`, and $O(\varepsilon^{2/3})$ global $C^1$ slow-manifold graphs for
`ODE.IsRelaxationOscillatorOn`, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `PaperLib.ODE.exists_contracting_poincare_limitCycle`: given `PaperLib.ODE.RelaxationBounds h W`,
  constructs a
  $1/2$-contracting horizontal Poincaré return map on `[B.x₀ - δ_S, B.x₀ + δ_S]`, a fixed-point
  minimal-period limit cycle `γ` within Hausdorff distance `C_H * ε ^ (2 / 3)` of the closed
  singular cycle, and global $C^1$ slow-manifold offset functions `ψ₁, ψ₂`.
-/

public section

open Filter Matrix Metric Set Topology
open scoped ContDiff NNReal

open ODE

namespace PaperLib.ODE

/-! ## 1. Global `C¹` Slow-Manifold Graph Extension Helper -/

section C1Graph

private lemma exists_c1_graph_of_strictMono_fst {γ : ℝ → ℝ × ℝ} {φ : ℝ → ℝ} {I : Set ℝ}
    {t₁ t₂ a b M : ℝ} (hγ : ContDiff ℝ 1 γ) (hI : IsOpen I) (hφ : ContDiffOn ℝ 1 φ I)
    (hIcc_I : Icc a b ⊆ I) (ht : t₁ < t₂) (hM : 0 < M) (hx₁ : (γ t₁).1 = a) (hx₂ : (γ t₂).1 = b)
    (hdx : ∀ t ∈ Icc t₁ t₂, 0 < deriv (fun s ↦ (γ s).1) t)
    (hlo : ∀ t ∈ Icc t₁ t₂, 0 < φ (γ t).1 - (γ t).2)
    (hhi : ∀ t ∈ Icc t₁ t₂, φ (γ t).1 - (γ t).2 < M) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ ∧ (∀ x : ℝ, 0 < ψ x ∧ ψ x ≤ M) ∧
      ∀ t ∈ Icc t₁ t₂, (γ t).2 = φ (γ t).1 - ψ (γ t).1 := by
  let X : ℝ → ℝ := fun s ↦ (γ s).1; let Y : ℝ → ℝ := fun s ↦ (γ s).2
  have hX_c1 : ContDiff ℝ 1 X := contDiff_fst.comp hγ
  have hY_c1 : ContDiff ℝ 1 Y := contDiff_snd.comp hγ
  have hdX_cont : Continuous (deriv X) := hX_c1.continuous_deriv (by simp)
  have hmono_Icc : StrictMonoOn X (Icc t₁ t₂) :=
    strictMonoOn_of_deriv_pos (convex_Icc t₁ t₂) hX_c1.continuous.continuousOn fun t ht' ↦
      hdx t (Ioo_subset_Icc_self (interior_Icc (a := t₁) (b := t₂) ▸ ht'))
  let U_good : Set ℝ := {t | X t ∈ I ∧ 0 < deriv X t ∧ 0 < φ (X t) - Y t ∧ φ (X t) - Y t < M}
  have hU_open : IsOpen U_good := by
    have h3 := ((hφ.continuousOn.comp hX_c1.continuous.continuousOn (mapsTo_preimage X I)).sub
      hY_c1.continuous.continuousOn).isOpen_inter_preimage (hI.preimage hX_c1.continuous)
      (isOpen_Ioo (a := (0 : ℝ)) (b := M))
    rw [show U_good = {t ∈ X ⁻¹' I | 0 < φ (X t) - Y t ∧ φ (X t) - Y t < M} ∩
      {t | 0 < deriv X t} by ext t; simp [U_good, and_assoc, and_left_comm, and_comm]]
    exact h3.inter (isOpen_lt continuous_const hdX_cont)
  obtain ⟨η, hη_pos, hη_sub⟩ := isCompact_Icc.exists_thickening_subset_open hU_open fun t ht' ↦
    ⟨hIcc_I ⟨hx₁ ▸ hmono_Icc.monotoneOn ⟨le_rfl, ht.le⟩ ht' ht'.1,
      hx₂ ▸ hmono_Icc.monotoneOn ht' ⟨ht.le, le_rfl⟩ ht'.2⟩, hdx t ht', hlo t ht', hhi t ht'⟩
  set η' := η / 2; have hη'_pos : 0 < η' := half_pos hη_pos
  have hIcc_good : Icc (t₁ - η') (t₂ + η') ⊆ U_good := fun t ht' ↦
    hη_sub (Metric.mem_thickening_iff.mpr <| if h1 : t < t₁ then
      ⟨t₁, ⟨le_rfl, ht.le⟩, by
        rw [Real.dist_eq, abs_of_neg (by linarith)]; dsimp [η'] at ht'; linarith [ht'.1]⟩
    else if h2 : t₂ < t then
      ⟨t₂, ⟨ht.le, le_rfl⟩, by
        rw [Real.dist_eq, abs_of_pos (by linarith)]; dsimp [η'] at ht'; linarith [ht'.2]⟩
    else ⟨t, ⟨not_lt.mp h1, not_lt.mp h2⟩, by simp [hη_pos]⟩)
  have hmono_ext : StrictMonoOn X (Icc (t₁ - η') (t₂ + η')) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hX_c1.continuous.continuousOn fun t ht' ↦
      (hIcc_good (Ioo_subset_Icc_self (interior_Icc (a := t₁ - η') (b := t₂ + η') ▸ ht'))).2.1
  set δ := min (a - X (t₁ - η')) (X (t₂ + η') - b)
  have hδ_pos : 0 < δ := lt_min
    (sub_pos.mpr (hx₁ ▸ hmono_ext ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)))
    (sub_pos.mpr (hx₂ ▸ hmono_ext ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)))
  have hsurj : ∀ x ∈ Ioo (a - δ) (b + δ), ∃ s ∈ Ioo (t₁ - η') (t₂ + η'), X s = x := fun x hx ↦
    intermediate_value_Ioo (by linarith) hX_c1.continuous.continuousOn
      ⟨by linarith [hx.1, min_le_left (a - X (t₁ - η')) (X (t₂ + η') - b)],
       by linarith [hx.2, min_le_right (a - X (t₁ - η')) (X (t₂ + η') - b)]⟩
  classical
  let invX : ℝ → ℝ := fun x ↦
    if hx : x ∈ Ioo (a - δ) (b + δ) then Classical.choose (hsurj x hx) else t₁
  have hinv_mem : ∀ x ∈ Ioo (a - δ) (b + δ), invX x ∈ Ioo (t₁ - η') (t₂ + η') := fun x hx ↦ by
    simp only [invX, hx, ↓reduceDIte]; exact (Classical.choose_spec (hsurj x hx)).1
  have hinv_eq : ∀ x ∈ Ioo (a - δ) (b + δ), X (invX x) = x := fun x hx ↦ by
    simp only [invX, hx, ↓reduceDIte]; exact (Classical.choose_spec (hsurj x hx)).2
  have hinv_cont : ContinuousOn invX (Ioo (a - δ) (b + δ)) := by
    intro x₀ hx₀; rw [Metric.continuousWithinAt_iff]; intro r hr
    set s₀ := invX x₀; have hs₀ := hinv_mem x₀ hx₀
    set r' := min (r / 2) (min (s₀ - (t₁ - η')) ((t₂ + η') - s₀)) / 2
    have hr' : 0 < r' :=
      half_pos (lt_min (half_pos hr) (lt_min (sub_pos.mpr hs₀.1) (sub_pos.mpr hs₀.2)))
    have hr'_le : r' ≤ r / 4 ∧ r' ≤ (s₀ - (t₁ - η')) / 2 ∧ r' ≤ ((t₂ + η') - s₀) / 2 := by
      have hm := min_le_right (r / 2) (min (s₀ - (t₁ - η')) ((t₂ + η') - s₀)); dsimp [r']
      exact ⟨by linarith [min_le_left (r / 2) (min (s₀ - (t₁ - η')) ((t₂ + η') - s₀))],
        by linarith [hm, min_le_left (s₀ - (t₁ - η')) ((t₂ + η') - s₀)],
        by linarith [hm, min_le_right (s₀ - (t₁ - η')) ((t₂ + η') - s₀)]⟩
    have hs_lo : s₀ - r' ∈ Icc (t₁ - η') (t₂ + η') := ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩
    have hs_hi : s₀ + r' ∈ Icc (t₁ - η') (t₂ + η') := ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩
    refine ⟨min (x₀ - X (s₀ - r')) (X (s₀ + r') - x₀), lt_min
      (sub_pos.mpr (hinv_eq x₀ hx₀ ▸ hmono_ext hs_lo (Ioo_subset_Icc_self hs₀) (by linarith)))
      (sub_pos.mpr (hinv_eq x₀ hx₀ ▸ hmono_ext (Ioo_subset_Icc_self hs₀) hs_hi (by linarith))),
      fun x hx hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hdist ⊢
    have hlt1 : s₀ - r' < invX x := not_le.mp fun hle ↦
      (show X (s₀ - r') < X (invX x) by
        rw [hinv_eq x hx]; linarith [hdist.1, min_le_left (x₀ - X (s₀ - r')) (X (s₀ + r') - x₀)]
      ).not_ge (hmono_ext.monotoneOn (Ioo_subset_Icc_self (hinv_mem x hx)) hs_lo hle)
    have hlt2 : invX x < s₀ + r' := not_le.mp fun hle ↦
      (show X (invX x) < X (s₀ + r') by
        rw [hinv_eq x hx]; linarith [hdist.2, min_le_right (x₀ - X (s₀ - r')) (X (s₀ + r') - x₀)]
      ).not_ge (hmono_ext.monotoneOn hs_hi (Ioo_subset_Icc_self (hinv_mem x hx)) hle)
    exact ⟨by linarith, by linarith⟩
  have hinv_deriv : ∀ x ∈ Ioo (a - δ) (b + δ), HasDerivAt invX (deriv X (invX x))⁻¹ x :=
    fun x hx ↦ HasDerivAt.of_local_left_inverse
      ((hinv_cont x hx).continuousAt (isOpen_Ioo.mem_nhds hx))
      (hX_c1.differentiable (by simp) (invX x)).hasDerivAt
      (hIcc_good (Ioo_subset_Icc_self (hinv_mem x hx))).2.1.ne'
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) hinv_eq)
  have hinv_c1 : ContDiffOn ℝ 1 invX (Ioo (a - δ) (b + δ)) :=
    (contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn).mpr
      ⟨fun x hx ↦ (hinv_deriv x hx).differentiableAt.differentiableWithinAt,
       ContinuousOn.congr ((hdX_cont.continuousOn.comp hinv_cont (mapsTo_univ _ _)).inv₀ fun x hx ↦
         (hIcc_good (Ioo_subset_Icc_self (hinv_mem x hx))).2.1.ne')
         fun x hx ↦ by rw [derivWithin_of_isOpen isOpen_Ioo hx, (hinv_deriv x hx).deriv]; rfl⟩
  obtain ⟨ψ, hψ_c1, hψ_bds, hψ_eq⟩ := exists_contDiff_one_extension_Icc hδ_pos hM
    ((hφ.mono fun x hx ↦ hinv_eq x hx ▸ (hIcc_good (Ioo_subset_Icc_self (hinv_mem x hx))).1).sub
      (hY_c1.contDiffOn.comp hinv_c1 (mapsTo_univ _ _)))
    (fun x hx ↦ by
      have hg := (hIcc_good (Ioo_subset_Icc_self (hinv_mem x hx))).2.2.1; rwa [hinv_eq x hx] at hg)
    (fun x hx ↦ by
      have hg := (hIcc_good (Ioo_subset_Icc_self (hinv_mem x hx))).2.2.2.le
      rwa [hinv_eq x hx] at hg)
  refine ⟨ψ, hψ_c1, hψ_bds, fun t ht' ↦ ?_⟩
  have hXt_Icc : X t ∈ Icc a b := ⟨hx₁ ▸ hmono_Icc.monotoneOn ⟨le_rfl, ht.le⟩ ht' ht'.1,
    hx₂ ▸ hmono_Icc.monotoneOn ht' ⟨ht.le, le_rfl⟩ ht'.2⟩
  have hleft : invX (X t) = t := hmono_ext.injOn
    (Ioo_subset_Icc_self (hinv_mem (X t) ⟨by linarith [hXt_Icc.1], by linarith [hXt_Icc.2]⟩))
    ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
    (hinv_eq (X t) ⟨by linarith [hXt_Icc.1], by linarith [hXt_Icc.2]⟩)
  have heq := hψ_eq (X t) hXt_Icc
  simp only [Function.comp_apply, hleft] at heq; dsimp [X, Y] at heq; linarith

private lemma exists_c1_graph_of_strictAnti_fst {γ : ℝ → ℝ × ℝ} {φ : ℝ → ℝ} {I : Set ℝ}
    {t₁ t₂ a b M : ℝ} (hγ : ContDiff ℝ 1 γ) (hI : IsOpen I) (hφ : ContDiffOn ℝ 1 φ I)
    (hIcc_I : Icc a b ⊆ I) (ht : t₁ < t₂) (hM : 0 < M) (hx₁ : (γ t₁).1 = b) (hx₂ : (γ t₂).1 = a)
    (hdx : ∀ t ∈ Icc t₁ t₂, deriv (fun s ↦ (γ s).1) t < 0)
    (hlo : ∀ t ∈ Icc t₁ t₂, 0 < (γ t).2 - φ (γ t).1)
    (hhi : ∀ t ∈ Icc t₁ t₂, (γ t).2 - φ (γ t).1 < M) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ ∧ (∀ x : ℝ, 0 < ψ x ∧ ψ x ≤ M) ∧
      ∀ t ∈ Icc t₁ t₂, (γ t).2 = φ (γ t).1 + ψ (γ t).1 := by
  let γ' : ℝ → ℝ × ℝ := fun s ↦ ((γ (-s)).1, -(γ (-s)).2)
  obtain ⟨ψ, hψ_c1, hψ_bds, hψ_eq⟩ := exists_c1_graph_of_strictMono_fst (γ := γ')
    (φ := fun x ↦ -φ x) (I := I) (t₁ := -t₂) (t₂ := -t₁) (a := a) (b := b) (M := M)
    ((contDiff_fst.comp (hγ.comp contDiff_neg)).prodMk
      (contDiff_snd.comp (hγ.comp contDiff_neg)).neg)
    hI hφ.neg hIcc_I (by linarith) hM (by simp [γ', hx₂]) (by simp [γ', hx₁])
    (fun s hs ↦ by
      have h1 : HasDerivAt (fun u ↦ (γ (-u)).1) (-(deriv (fun u ↦ (γ u).1) (-s))) s := by
        simpa [Function.comp_def] using
          ((contDiff_fst.comp hγ).differentiable (by simp)
            (-s)).hasDerivAt.comp s (hasDerivAt_neg s)
      rw [show (fun u ↦ (γ' u).1) = (fun u ↦ (γ (-u)).1) from rfl, h1.deriv]
      linarith [hdx (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩])
    (fun s hs ↦ by simp only [γ']; linarith [hlo (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩])
    (fun s hs ↦ by simp only [γ']; linarith [hhi (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩])
  exact ⟨ψ, hψ_c1, hψ_bds, fun t ht' ↦ by
    have h := hψ_eq (-t) ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
    simp only [γ', neg_neg] at h; linarith⟩

end C1Graph

/-! ## 2. Analytic, Integral, Lipschitz, and Smooth Extension Helpers -/

section AnalyticHelpers

private lemma one_add_log_inv_le_four_rpow {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    1 + Real.log (1 / ε) ≤ 4 * ε ^ (-(1 : ℝ) / 3) := by
  have hrp : (1 / ε) ^ ((1 : ℝ) / 3) = ε ^ (-(1 : ℝ) / 3) := by
    rw [one_div, Real.inv_rpow hε.le, ← Real.rpow_neg hε.le, neg_div]
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hε) ((1 : ℝ) / 3))
  rw [Real.log_rpow (one_div_pos.mpr hε), hrp] at hlog
  have hone : 1 ≤ ε ^ (-(1 : ℝ) / 3) := by
    rw [neg_div, Real.rpow_neg hε.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hε _)).mpr (Real.rpow_le_one hε.le hε1 (by norm_num))
  linarith

private lemma integral_le_const_mul_sub {F : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn F (Icc a b)) (hbd : ∀ s ∈ Icc a b, F s ≤ C) :
    ∫ s in a..b, F s ≤ C * (b - a) := by
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
    intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab
      (hcont.intervalIntegrable_of_Icc hab) intervalIntegrable_const hbd

private lemma lipschitz_Icc_of_hasDerivAt_abs_le {P : ℝ → ℝ} {a b K : ℝ}
    (hcont : ContinuousOn P (Icc a b)) (hderiv : ∀ x ∈ Ioo a b, ∃ d, HasDerivAt P d x ∧ |d| ≤ K)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : |P x - P y| ≤ K * |x - y| := by
  rcases eq_or_ne x y with rfl | hne; · simp
  wlog hxy : x < y generalizing x y
  · rw [abs_sub_comm (P x), abs_sub_comm x y]
    exact this hy hx hne.symm (lt_of_le_of_ne (not_lt.mp hxy) hne.symm)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope P (fun t ↦ deriv P t) hxy
    (hcont.mono fun t ht ↦ ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩)
    (fun t ht ↦ let ⟨_, hd, _⟩ := hderiv t ⟨lt_of_le_of_lt hx.1 ht.1, lt_of_lt_of_le ht.2 hy.2⟩
      hd.deriv ▸ hd)
  obtain ⟨d, hd, hdb⟩ := hderiv c ⟨lt_of_le_of_lt hx.1 hc.1, lt_of_lt_of_le hc.2 hy.2⟩
  rw [hd.deriv, eq_div_iff (sub_pos.mpr hxy).ne'] at hslope
  rw [abs_sub_comm (P x), abs_sub_comm x y, ← hslope, abs_mul, abs_of_pos (sub_pos.mpr hxy)]
  exact mul_le_mul_of_nonneg_right hdb (sub_pos.mpr hxy).le

private lemma exists_smooth_ext_for_bounds {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    {xA xm xM xC : ℝ} (h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC)
    {W : Set (ℝ × ℝ)} (hW_open : IsOpen W) (hW_sub : W ⊆ I ×ˢ J)
    (B : RelaxationBounds h W) (ε : ℝ) :
    let K := singularCycleClosure φ xA xm xM xC; let δW_max := max B.δW B.toLeftOneSided.δW
    ∃ (Vtilde : ℝ × ℝ → ℝ × ℝ) (L : ℝ≥0) (U_ext : Set (ℝ × ℝ)),
      IsOpen U_ext ∧ Metric.cthickening (3 * δW_max) K ⊆ U_ext ∧ U_ext ⊆ W ∧
      ContDiff ℝ ∞ Vtilde ∧ LipschitzWith L Vtilde ∧
      (∀ p ∈ U_ext, Vtilde p = slowFastField ε f g p) ∧
      (∀ p ∈ Metric.cthickening (3 * δW_max) K,
        planarDiv Vtilde p = partialX f p.1 p.2 / ε + partialY g p.1 p.2) := by
  intro K δW_max
  have hK3_sub_W : Metric.cthickening (3 * δW_max) K ⊆ W := (le_total B.δW B.toLeftOneSided.δW).elim
    (fun hle ↦ by rw [show δW_max = B.toLeftOneSided.δW from max_eq_right hle]
                  exact (Metric.cthickening_mono (by linarith [B.toLeftOneSided.hδW_pos]) K).trans
                    B.toLeftOneSided.hK_sub_W)
    (fun hle ↦ by rw [show δW_max = B.δW from max_eq_left hle]
                  exact (Metric.cthickening_mono (by linarith [B.hδW_pos]) K).trans B.hK_sub_W)
  obtain ⟨Vtilde, L, U_ext, hU_open, hK3_U, hU_W, hV_cinf, hLip, hV_eq⟩ :=
    exists_smooth_globalLipschitz_ext hW_open (Metric.isCompact_of_isClosed_isBounded
      Metric.isClosed_cthickening
        (IsRelaxationOscillatorOn.isCompact_singularCycleClosure h).isBounded.cthickening)
      hK3_sub_W ((((h.smooth_f.mono hW_sub).of_le (by simp)).div_const ε).prodMk
        ((h.smooth_g.mono hW_sub).of_le (by simp)))
  refine ⟨Vtilde, L, U_ext, hU_open, hK3_U, hU_W, hV_cinf, hLip, hV_eq, fun p hp ↦ ?_⟩
  have hev : Vtilde =ᶠ[𝓝 p] slowFastField ε f g :=
    Filter.eventually_of_mem (hU_open.mem_nhds (hK3_U hp)) hV_eq
  rw [planarDiv_def, hev.fderiv_eq, ← planarDiv_def]
  exact planarDiv_slowFastField h.open_I h.open_J (h.smooth_f.of_le (by simp))
    (h.smooth_g.of_le (by simp))
    (hW_sub (hU_W (hK3_U hp))).1 (hW_sub (hU_W (hK3_U hp))).2

private lemma strictAntiOn_phi_left {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    {xA xm xM xC : ℝ} (h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC) :
    StrictAntiOn φ (Icc xA xm) :=
  strictAntiOn_of_deriv_neg (convex_Icc xA xm)
    (h.continuousOn_phi.mono fun _ hx ↦ h.mem_I_of_Icc_left hx.1 hx.2) fun u hu ↦ by
      rw [interior_Icc] at hu; exact h.deriv_neg_left (h.mem_I_of_Icc_left hu.1.le hu.2.le) hu.2

private lemma phi_sub_ge_left {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    {xA xm xM xC : ℝ} (h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC)
    {W : Set (ℝ × ℝ)} (B : RelaxationBounds h W) {u v : ℝ}
    (hu : u ∈ Icc xA xm) (hv : v ∈ Icc xA xm) (huv : u ≤ v) :
    B.c₁ * (xm - v) * (v - u) ≤ φ u - φ v := by
  have hsub : Icc u v ⊆ I := fun t ht ↦ h.mem_I_of_Icc_left (hu.1.trans ht.1) (ht.2.trans hv.2)
  have hanti := antitoneOn_of_deriv_nonpos (f := fun t ↦ φ t + B.c₁ * (xm - v) * t) (convex_Icc u v)
    ((h.continuousOn_phi.mono hsub).fun_add (continuousOn_id.const_mul _))
    (fun t ht ↦ ((h.differentiableAt_phi (hsub (Ioo_subset_Icc_self
      (interior_Icc (a := u) (b := v) ▸ ht)))).hasDerivAt.fun_add
      ((hasDerivAt_id' t).const_mul _)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      rw [((h.differentiableAt_phi (hsub (Ioo_subset_Icc_self ht))).hasDerivAt.fun_add
        ((hasDerivAt_id' t).const_mul (B.c₁ * (xm - v)))).deriv, mul_one]
      have hdp := B.hleft_dphi t ⟨by linarith [B.hδ₀_pos, hu.1, ht.1], ht.2.le.trans hv.2⟩
      nlinarith [B.hc₁, ht.2])
  have hle := hanti ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv; dsimp only at hle; linarith

end AnalyticHelpers

/-! ## 3. Unified Cycle Data, Return-Time Continuity, and Divergence Bound -/

section CycleTheory

variable {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
  {h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC} {W : Set (ℝ × ℝ)}

private structure CycleData (z : ℝ → ℝ × ℝ) (φ : ℝ → ℝ)
    (xA xm xM xC x₀ y₀ δ_S δW A ε c_core τ_max C_jump C_y C_H_j : ℝ) where
  (t_c1 t_c2 t_m t_turn_b t_C t_M t_turn_t t_A τ : ℝ)
  htimes : 0 ≤ t_c1 ∧ t_c1 < t_c2 ∧ t_c2 ≤ t_m ∧ t_m < t_turn_b ∧
    t_turn_b < t_C ∧ t_C < t_M ∧ t_M < t_turn_t ∧ t_turn_t < t_A ∧ t_A < τ
  hcore_time : c_core ≤ t_c2 - t_c1
  htau_max : τ ≤ τ_max
  hC_len : t_C - t_m ≤ C_jump * ε ^ ((2 : ℝ) / 3)
  hA_len : t_A - t_M ≤ C_jump * ε ^ ((2 : ℝ) / 3)
  hpts : (z t_m).1 = xm ∧ (z t_C).1 = xC ∧ (z t_M).1 = xM ∧ (z t_A).1 = xA
  hK2 : ∀ s ∈ Icc 0 τ, z s ∈ Metric.cthickening (2 * δW) (singularCycleClosure φ xA xm xM xC)
  hleft1 : ∀ s ∈ Icc 0 t_m, (z s).1 ∈ Icc xA xm ∧
    0 ≤ φ (z s).1 - (z s).2 ∧ φ (z s).1 - (z s).2 < channelRadius A ε xm (z s).1
  hleft1_pos : 0 < φ (z 0).1 - (z 0).2 → ∀ s ∈ Icc 0 t_m, 0 < φ (z s).1 - (z s).2
  hcore : ∀ s ∈ Icc t_c1 t_c2, (z s).1 ∈ Icc (x₀ + (xm - x₀) / 4) (xm - (xm - x₀) / 4)
  hjump_b : (∀ s ∈ Icc t_m t_C,
      Metric.infDist (z s) (singularCycleClosure φ xA xm xM xC) ≤ C_H_j * ε ^ ((2 : ℝ) / 3)) ∧
    (∀ s ∈ Icc t_m t_turn_b, |(z s).2 - φ xm| ≤ C_y * ε ^ ((2 : ℝ) / 3)) ∧ xC < (z t_turn_b).1
  hright : ∀ s ∈ Icc t_C t_M, (z s).1 ∈ Icc xM xC ∧
    0 < (z s).2 - φ (z s).1 ∧ (z s).2 - φ (z s).1 < channelRadius A ε (-xM) (-(z s).1)
  hjump_t : (∀ s ∈ Icc t_M t_A,
      Metric.infDist (z s) (singularCycleClosure φ xA xm xM xC) ≤ C_H_j * ε ^ ((2 : ℝ) / 3)) ∧
    (∀ s ∈ Icc t_M t_turn_t, |(z s).2 - φ xM| ≤ C_y * ε ^ ((2 : ℝ) / 3)) ∧ (z t_turn_t).1 < xA
  hleft5 : ∀ s ∈ Icc t_A τ, (z s).1 ∈ Icc xA xm ∧
    0 < φ (z s).1 - (z s).2 ∧ φ (z s).1 - (z s).2 < channelRadius A ε xm (z s).1
  hret : (z τ).1 ∈ Ioo (x₀ - δ_S / 2) x₀ ∧ (z τ).2 = y₀
  hfirst : ∀ s ∈ Ioo 0 τ, ¬ ((z s).1 ≤ xm ∧ (z s).2 = y₀)

private lemma first_return_unique {z : ℝ → ℝ × ℝ} {xm y₀ τ₁ τ₂ : ℝ}
    (h1_pos : 0 < τ₁) (h2_pos : 0 < τ₂)
    (h1_hit : (z τ₁).1 ≤ xm ∧ (z τ₁).2 = y₀) (h2_hit : (z τ₂).1 ≤ xm ∧ (z τ₂).2 = y₀)
    (h1_first : ∀ s ∈ Ioo 0 τ₁, ¬ ((z s).1 ≤ xm ∧ (z s).2 = y₀))
    (h2_first : ∀ s ∈ Ioo 0 τ₂, ¬ ((z s).1 ≤ xm ∧ (z s).2 = y₀)) : τ₁ = τ₂ :=
  (lt_trichotomy τ₁ τ₂).elim (fun h ↦ absurd h1_hit (h2_first τ₁ ⟨h1_pos, h⟩)) fun h ↦
    h.elim id fun h ↦ absurd h2_hit (h1_first τ₂ ⟨h2_pos, h⟩)

private lemma continuousOn_returnTime {ε : ℝ} {Vtilde : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0}
    (hLip : LipschitzWith L Vtilde) {U_ext : Set (ℝ × ℝ)} (hU_open : IsOpen U_ext)
    (hU_sub : U_ext ⊆ I ×ˢ J) (hV_eq : ∀ p ∈ U_ext, Vtilde p = slowFastField ε f g p)
    {a b xm y₀ τ_max : ℝ} {τ : ℝ → ℝ}
    (hτ_pos : ∀ x ∈ Icc a b, 0 < τ x) (hτ_le : ∀ x ∈ Icc a b, τ x ≤ τ_max)
    (hstart_U : ∀ x ∈ Icc a b, (x, y₀) ∈ U_ext ∧ x < xm ∧ g x y₀ < 0)
    (hend_U : ∀ x ∈ Icc a b,
      let p := globalSolution Vtilde hLip (x, y₀) (τ x)
      p ∈ U_ext ∧ p.1 < xm ∧ p.2 = y₀ ∧ g p.1 y₀ < 0)
    (hfirst : ∀ x ∈ Icc a b, ∀ s ∈ Ioo 0 (τ x),
      ¬ ((globalSolution Vtilde hLip (x, y₀) s).1 ≤ xm ∧
        (globalSolution Vtilde hLip (x, y₀) s).2 = y₀))
    (hg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (I ×ˢ J)) :
    ContinuousOn τ (Icc a b) := by
  let G_neg : Set (ℝ × ℝ) := {p | p ∈ U_ext ∧ p.1 < xm ∧ g p.1 p.2 < 0}
  have hG_open : IsOpen G_neg := by
    have h1 := hU_open.inter (isOpen_lt continuous_fst (continuous_const (y := xm)))
    have h3 := (hg_cont.mono (inter_subset_left.trans hU_sub)).isOpen_inter_preimage h1
      (isOpen_Iio (a := (0 : ℝ)))
    rwa [show G_neg = {p ∈ U_ext ∩ {p : ℝ × ℝ | p.1 < xm} | g p.1 p.2 < 0} by
      ext p; simp [G_neg, and_assoc]]
  let Φ : ℝ × ℝ → ℝ × ℝ := fun q ↦ globalSolution Vtilde hLip (q.1, y₀) q.2
  have hΦ_cont : Continuous Φ := (continuous_globalSolution Vtilde hLip).comp
    (continuous_snd.prodMk (continuous_fst.prodMk continuous_const))
  have hanti_of_G : ∀ (x t₁ t₂ : ℝ),
      (∀ s ∈ Icc t₁ t₂, Φ (x, s) ∈ G_neg) → StrictAntiOn (fun s ↦ (Φ (x, s)).2) (Icc t₁ t₂) :=
    fun x t₁ t₂ hG ↦ strictAntiOn_of_deriv_neg (convex_Icc t₁ t₂)
      (continuous_snd.comp (continuous_globalSolution_apply Vtilde hLip (x, y₀))).continuousOn
      fun s hs ↦ by
        have hd : HasDerivAt (fun u ↦ (Φ (x, u)).2) (Vtilde (Φ (x, s))).2 s :=
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
            (hasDerivAt_globalSolution Vtilde hLip (x, y₀) s)
        have hm := hG s (Ioo_subset_Icc_self (interior_Icc (a := t₁) (b := t₂) ▸ hs))
        rw [hd.deriv, hV_eq _ hm.1, slowFastField_apply]; exact hm.2.2
  intro x₁ hx₁; rw [Metric.continuousWithinAt_iff]; intro η hη; have hτ₁_pos := hτ_pos x₁ hx₁
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp (hG_open.preimage hΦ_cont) (x₁, 0) (by
    change Φ (x₁, 0) ∈ G_neg; dsimp [Φ]; rw [globalSolution_zero]; exact hstart_U x₁ hx₁)
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp (hG_open.preimage hΦ_cont) (x₁, τ x₁) (by
    obtain ⟨h1, h2, h3, h4⟩ := hend_U x₁ hx₁; exact ⟨h1, h2, by dsimp [Φ]; rw [h3]; exact h4⟩)
  set η₁ := min (min (η / 2) (τ x₁ / 4)) (min (r₀ / 2) (r₁ / 2))
  have hη₁_pos : 0 < η₁ :=
    lt_min (lt_min (half_pos hη) (by positivity)) (lt_min (half_pos hr₀_pos) (half_pos hr₁_pos))
  have hη₁_b : η₁ ≤ η / 2 ∧ η₁ ≤ τ x₁ / 4 ∧ η₁ < r₀ ∧ η₁ < r₁ :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
     lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hr₀_pos),
     lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hr₁_pos)⟩
  have hy_anti1 := hanti_of_G x₁ (τ x₁ - η₁) (τ x₁ + η₁) fun s hs ↦
    hr₁_sub (show (x₁, s) ∈ Metric.ball (x₁, τ x₁) r₁ by
      simp only [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_lt hr₁_pos (by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2, hη₁_b.2.2.2]))
  have hy_m : y₀ < (Φ (x₁, τ x₁ - η₁)).2 :=
    (hend_U x₁ hx₁).2.2.1 ▸ hy_anti1 ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hy_p : (Φ (x₁, τ x₁ + η₁)).2 < y₀ :=
    (hend_U x₁ hx₁).2.2.1 ▸ hy_anti1 ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hcont_t : ∀ t : ℝ, Continuous fun x : ℝ ↦ (Φ (x, t)).2 := fun _ ↦
    continuous_snd.comp (hΦ_cont.comp (continuous_id.prodMk continuous_const))
  obtain ⟨r₂, hr₂_pos, hr₂_m⟩ := Metric.continuousAt_iff.mp
    ((hcont_t (τ x₁ - η₁)).continuousAt (x := x₁))
    ((Φ (x₁, τ x₁ - η₁)).2 - y₀) (sub_pos.mpr hy_m)
  obtain ⟨r₃, hr₃_pos, hr₃_p⟩ := Metric.continuousAt_iff.mp
    ((hcont_t (τ x₁ + η₁)).continuousAt (x := x₁))
    (y₀ - (Φ (x₁, τ x₁ + η₁)).2) (sub_pos.mpr hy_p)
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ :=
    (isCompact_Icc.image (continuous_globalSolution_apply Vtilde hLip (x₁, y₀))
      : IsCompact (_ '' Icc η₁ (τ x₁ - η₁))).exists_thickening_subset_open
      ((isClosed_le continuous_fst continuous_const).inter
        (isClosed_eq continuous_snd continuous_const)).isOpen_compl
    (by rintro _ ⟨s, hs, rfl⟩
        exact hfirst x₁ hx₁ s ⟨lt_of_lt_of_le hη₁_pos hs.1, lt_of_le_of_lt hs.2 (by linarith)⟩)
  set r₄ := ρ / (2 * Real.exp ((L : ℝ) * (|τ_max| + 1))); have hr₄_pos : 0 < r₄ := by positivity
  refine ⟨min (min r₀ r₁) (min (min r₂ r₃) r₄),
    lt_min (lt_min hr₀_pos hr₁_pos) (lt_min (lt_min hr₂_pos hr₃_pos) hr₄_pos), fun x hx hdist ↦ ?_⟩
  simp only [lt_min_iff] at hdist
  have hgt_eta1 : η₁ < τ x := not_le.mp fun hle ↦ by
    have hlt := hanti_of_G x 0 η₁ (fun s hs ↦ hr₀_sub (show (x, s) ∈ Metric.ball (x₁, 0) r₀ by
      simp only [Metric.mem_ball, Prod.dist_eq]
      exact max_lt hdist.1.1 (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; exact lt_of_le_of_lt hs.2 hη₁_b.2.2.1)))
      ⟨le_rfl, hη₁_pos.le⟩ ⟨(hτ_pos x hx).le, hle⟩ (hτ_pos x hx)
    dsimp only [Φ] at hlt; rw [globalSolution_zero] at hlt; exact hlt.ne (hend_U x hx).2.2.1
  have hgt_mid : τ x₁ - η₁ < τ x := not_le.mp fun hle ↦ by
    have hd1 := dist_globalSolution_le Vtilde hLip (x, y₀) (x₁, y₀) (τ x)
    rw [show dist (x, y₀) (x₁, y₀) = dist x x₁ by simp [Prod.dist_eq]] at hd1
    have hexp : Real.exp ((L : ℝ) * |τ x|) ≤ Real.exp ((L : ℝ) * (|τ_max| + 1)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by
        rw [abs_of_pos (hτ_pos x hx)]
        exact (hτ_le x hx).trans (by linarith [le_abs_self τ_max])) L.coe_nonneg)
    exact hρ_sub (Metric.mem_thickening_iff.mpr ⟨_, mem_image_of_mem _ ⟨hgt_eta1.le, hle⟩,
      (hd1.trans (mul_le_mul_of_nonneg_left hexp dist_nonneg)).trans_lt
        ((mul_lt_mul_of_pos_right hdist.2.2 (Real.exp_pos _)).trans_le (by
          dsimp [r₄]; field_simp [(Real.exp_pos _).ne']; linarith))⟩)
      ⟨(hend_U x hx).2.1.le, (hend_U x hx).2.2.1⟩
  have hlt_plus : τ x < τ x₁ + η₁ := by
    have h1 := hr₂_m hdist.2.1.1; have h2 := hr₃_p hdist.2.1.2
    rw [Real.dist_eq, abs_lt] at h1 h2; dsimp only [Φ, Function.comp_apply] at h1 h2
    obtain ⟨s_x, hs_x, hy_sx⟩ := intermediate_value_Ioo' (show τ x₁ - η₁ ≤ τ x₁ + η₁ by linarith)
      (continuous_snd.comp (continuous_globalSolution_apply Vtilde hLip (x, y₀))).continuousOn
      (show y₀ ∈ Ioo (globalSolution Vtilde hLip (x, y₀) (τ x₁ + η₁)).2
          (globalSolution Vtilde hLip (x, y₀) (τ x₁ - η₁)).2 from
        ⟨by linarith [h2.2], by linarith [h1.1]⟩)
    have hs_G : Φ (x, s_x) ∈ G_neg := hr₁_sub (show (x, s_x) ∈ Metric.ball (x₁, τ x₁) r₁ by
      simp only [Metric.mem_ball, Prod.dist_eq]
      exact max_lt hdist.1.2 (by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs_x.1, hs_x.2, hη₁_b.2.2.2]))
    exact not_le.mp fun hge ↦ hfirst x hx s_x
      ⟨by linarith [hs_x.1, hη₁_b.2.1, hτ₁_pos], lt_of_lt_of_le hs_x.2 hge⟩ ⟨hs_G.2.1.le, hy_sx⟩
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hgt_mid, hη₁_b.1], by linarith [hlt_plus, hη₁_b.1]⟩

private lemma divergence_integral_bound (B : RelaxationBounds h W) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) {Vtilde : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0} (hLip : LipschitzWith L Vtilde)
    (hV_cinf : ContDiff ℝ ∞ Vtilde)
    (hdiv_eq : ∀ p ∈ Metric.cthickening (3 * B.δW) (singularCycleClosure φ xA xm xM xC),
      planarDiv Vtilde p = partialX f p.1 p.2 / ε + partialY g p.1 p.2)
    {A c_core τ_15 τ_max C_jump C_y C_H_j C_log δ_S x t_ent : ℝ}
    (hA : 0 < A) (hClog : 0 < C_log) (hA_rad : A * ε ^ ((2 : ℝ) / 3) ≤ B.δ₀)
    (h0e : 0 ≤ t_ent) (ht_ent_log : t_ent ≤ C_log * ε * (1 + Real.log (1 / ε)))
    (hK2_ent : ∀ s ∈ Icc 0 t_ent, globalSolution Vtilde hLip (x, B.y₀) s ∈
      Metric.cthickening (2 * B.δW) (singularCycleClosure φ xA xm xM xC))
    (S : CycleData (globalSolution Vtilde hLip (globalSolution Vtilde hLip (x, B.y₀) t_ent)) φ
      xA xm xM xC B.x₀ B.y₀ δ_S B.δW A ε c_core τ_15 C_jump C_y C_H_j)
    (htau_le : t_ent + S.τ ≤ τ_max) :
    ∫ s in (0 : ℝ)..(t_ent + S.τ), planarDiv Vtilde (globalSolution Vtilde hLip (x, B.y₀) s) ≤
      -(B.cFx * c_core) / ε + (B.LFx * A * τ_max + 2 * B.MFx * C_jump +
        4 * B.MFx * C_log + B.MGy * τ_max) * ε ^ (-(1 : ℝ) / 3) := by
  let z0 := globalSolution Vtilde hLip (x, B.y₀); let z := globalSolution Vtilde hLip (z0 t_ent)
  let F0 : ℝ → ℝ := fun s ↦ planarDiv Vtilde (z0 s); let F : ℝ → ℝ := fun s ↦ planarDiv Vtilde (z s)
  have hdiv_cont : Continuous (planarDiv Vtilde) :=
    (continuous_fst.comp ((hV_cinf.continuous_fderiv (by simp)).clm_apply continuous_const)).add
      (continuous_snd.comp ((hV_cinf.continuous_fderiv (by simp)).clm_apply continuous_const))
  have hF0_cont : Continuous F0 := hdiv_cont.comp (continuous_globalSolution_apply Vtilde hLip _)
  have hF_cont : Continuous F := hdiv_cont.comp (continuous_globalSolution_apply Vtilde hLip _)
  have hI : ∀ a b, IntervalIntegrable F MeasureTheory.volume a b := hF_cont.intervalIntegrable
  have hK3_of : ∀ p ∈ Metric.cthickening (2 * B.δW) (singularCycleClosure φ xA xm xM xC),
      p ∈ Metric.cthickening (3 * B.δW) (singularCycleClosure φ xA xm xM xC) :=
    fun _ hp ↦ Metric.cthickening_mono (by linarith [B.hδW_pos]) _ hp
  have hall_pt : ∀ p ∈ Metric.cthickening (2 * B.δW) (singularCycleClosure φ xA xm xM xC),
      planarDiv Vtilde p ≤ B.MFx / ε + B.MGy := fun p hp ↦ by
    rw [hdiv_eq p (hK3_of p hp)]
    linarith [div_le_div_of_nonneg_right (abs_le.mp (B.hK3_fx p (hK3_of p hp))).2 hε.le,
      (abs_le.mp (B.hK3_gy p (hK3_of p hp))).2]
  have hrpow_div : ε ^ ((2 : ℝ) / 3) / ε = ε ^ (-(1 : ℝ) / 3) := by
    rw [show ε ^ ((2 : ℝ) / 3) / ε = ε ^ ((2 : ℝ) / 3) * ε ^ (-(1 : ℝ)) by
      rw [Real.rpow_neg_one, div_eq_mul_inv], ← Real.rpow_add hε]; norm_num
  have hch_div : ∀ {s}, s ∈ Icc 0 S.τ →
      partialX f (z s).1 (z s).2 ≤ B.LFx * (A * ε ^ ((2 : ℝ) / 3)) →
      F s ≤ B.LFx * A * ε ^ (-(1 : ℝ) / 3) + B.MGy := fun {s} hs hfx ↦ by
    have h1 := div_le_div_of_nonneg_right hfx hε.le
    rw [show B.LFx * (A * ε ^ ((2 : ℝ) / 3)) / ε = B.LFx * A * (ε ^ ((2 : ℝ) / 3) / ε) by ring,
      hrpow_div] at h1
    rw [show F s = _ from hdiv_eq (z s) (hK3_of _ (S.hK2 s hs))]
    linarith [(abs_le.mp (B.hK3_gy (z s) (hK3_of _ (S.hK2 s hs)))).2]
  have hleft_bd : ∀ s ∈ Icc 0 S.τ, (z s).1 ∈ Icc xA xm → 0 ≤ φ (z s).1 - (z s).2 →
      φ (z s).1 - (z s).2 < channelRadius A ε xm (z s).1 →
      F s ≤ B.LFx * A * ε ^ (-(1 : ℝ) / 3) + B.MGy := fun s hs h1 h2 h3 ↦ by
    have hrad : |(z s).2 - φ (z s).1| ≤ A * ε ^ ((2 : ℝ) / 3) := by
      rw [abs_sub_comm, abs_of_nonneg h2]; exact h3.le.trans (channelRadius_le hA hε h1.2)
    exact hch_div hs ((B.hleft_fx_lip (z s).1 ⟨by linarith [B.hδ₀_pos, h1.1], h1.2⟩ (z s).2
      (hrad.trans hA_rad)).trans (mul_le_mul_of_nonneg_left hrad B.hL_fx.le))
  rcases S.htimes with ⟨h0c1, hc1c2, hc2m, hmtb, htbC, hCM, hMtt, httA, hAτ⟩
  have hsplit : ∫ s in (0 : ℝ)..(t_ent + S.τ), F0 s = (∫ s in (0 : ℝ)..t_ent, F0 s) +
      ((∫ s in (0 : ℝ)..S.t_c1, F s) + (∫ s in S.t_c1..S.t_c2, F s) +
      (∫ s in S.t_c2..S.t_m, F s) + (∫ s in S.t_m..S.t_C, F s) +
      (∫ s in S.t_C..S.t_M, F s) + (∫ s in S.t_M..S.t_A, F s) + (∫ s in S.t_A..S.τ, F s)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hI 0 S.t_c1) (hI S.t_c1 S.t_c2),
      intervalIntegral.integral_add_adjacent_intervals (hI 0 S.t_c2) (hI S.t_c2 S.t_m),
      intervalIntegral.integral_add_adjacent_intervals (hI 0 S.t_m) (hI S.t_m S.t_C),
      intervalIntegral.integral_add_adjacent_intervals (hI 0 S.t_C) (hI S.t_C S.t_M),
      intervalIntegral.integral_add_adjacent_intervals (hI 0 S.t_M) (hI S.t_M S.t_A),
      intervalIntegral.integral_add_adjacent_intervals (hI 0 S.t_A) (hI S.t_A S.τ),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hF0_cont.intervalIntegrable 0 t_ent) (hF0_cont.intervalIntegrable t_ent (t_ent + S.τ))]
    congr 1; rw [show ∫ s in (0 : ℝ)..S.τ, F s = ∫ s in (0 : ℝ)..S.τ, F0 (t_ent + s) from
      intervalIntegral.integral_congr fun s _ ↦ by
        dsimp only [F, F0, z, z0]; rw [globalSolution_add],
      intervalIntegral.integral_comp_add_left F0 t_ent, add_zero]
  have hI0 := integral_le_const_mul_sub h0e hF0_cont.continuousOn
    fun s hs ↦ hall_pt _ (hK2_ent s hs)
  have hI1 := integral_le_const_mul_sub h0c1 hF_cont.continuousOn fun s hs ↦
    let hl := S.hleft1 s ⟨hs.1, by linarith [hs.2]⟩
    hleft_bd s ⟨hs.1, by linarith [hs.2]⟩ hl.1 hl.2.1 hl.2.2
  have hI2 := integral_le_const_mul_sub (C := -B.cFx / ε + B.MGy) hc1c2.le
    hF_cont.continuousOn fun s hs ↦ by
      have hs0 : s ∈ Icc 0 S.τ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hl := S.hleft1 s ⟨h0c1.trans hs.1, hs.2.trans hc2m⟩
      have hrad : |(z s).2 - φ (z s).1| ≤ B.δ₀ := by
        rw [abs_sub_comm, abs_of_nonneg hl.2.1]
        exact (hl.2.2.le.trans (channelRadius_le hA hε hl.1.2)).trans hA_rad
      rw [show F s = _ from hdiv_eq (z s) (hK3_of _ (S.hK2 s hs0))]
      linarith [div_le_div_of_nonneg_right (B.hcore_fx (z s).1 (S.hcore s hs) (z s).2 hrad) hε.le,
        (abs_le.mp (B.hK3_gy (z s) (hK3_of _ (S.hK2 s hs0)))).2]
  have hI3 := integral_le_const_mul_sub hc2m hF_cont.continuousOn fun s hs ↦
    let hl := S.hleft1 s ⟨by linarith [hs.1], hs.2⟩
    hleft_bd s ⟨by linarith [hs.1], by linarith [hs.2]⟩ hl.1 hl.2.1 hl.2.2
  have hI4 := integral_le_const_mul_sub (show S.t_m ≤ S.t_C by linarith) hF_cont.continuousOn
    fun s hs ↦ hall_pt _ (S.hK2 s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have hI5 := integral_le_const_mul_sub hCM.le hF_cont.continuousOn fun s hs ↦ by
    have hr := S.hright s hs
    have hrad : |(z s).2 - φ (z s).1| ≤ A * ε ^ ((2 : ℝ) / 3) := by
      rw [abs_of_pos hr.2.1]; exact hr.2.2.le.trans (channelRadius_le hA hε (by linarith [hr.1.1]))
    exact hch_div ⟨by linarith [hs.1], by linarith [hs.2]⟩
      ((B.hright_fx_lip (z s).1 ⟨hr.1.1, by linarith [B.hδ₀_pos, hr.1.2]⟩ (z s).2
        (hrad.trans hA_rad)).trans (mul_le_mul_of_nonneg_left hrad B.hL_fx.le))
  have hI6 := integral_le_const_mul_sub (show S.t_M ≤ S.t_A by linarith) hF_cont.continuousOn
    fun s hs ↦ hall_pt _ (S.hK2 s ⟨by linarith [hs.1], hs.2.trans hAτ.le⟩)
  have hI7 := integral_le_const_mul_sub hAτ.le hF_cont.continuousOn fun s hs ↦
    let hl := S.hleft5 s hs; hleft_bd s ⟨by linarith [hs.1], hs.2⟩ hl.1 hl.2.1.le hl.2.2
  have hone_le : 1 ≤ ε ^ (-(1 : ℝ) / 3) := by
    rw [neg_div, Real.rpow_neg hε.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hε _)).mpr (Real.rpow_le_one hε.le hε1 (by norm_num))
  have hterm0 : (B.MFx / ε) * t_ent ≤ 4 * B.MFx * C_log * ε ^ (-(1 : ℝ) / 3) := by
    have h1 := mul_le_mul_of_nonneg_left ht_ent_log (div_pos B.hM_fx hε).le
    rw [show (B.MFx / ε) * (C_log * ε * (1 + Real.log (1 / ε))) =
      B.MFx * C_log * (1 + Real.log (1 / ε)) by field_simp [hε.ne']] at h1
    linarith only [h1, mul_le_mul_of_nonneg_left (one_add_log_inv_le_four_rpow hε hε1)
      (mul_pos B.hM_fx hClog).le]
  have hterm2 : (-B.cFx / ε) * (S.t_c2 - S.t_c1) ≤ -(B.cFx * c_core) / ε := by
    linarith only [mul_le_mul_of_nonpos_left S.hcore_time
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr B.hc_fx.le) hε.le),
      show (-B.cFx / ε) * c_core = -(B.cFx * c_core) / ε by ring]
  have hmul_j : ∀ {d : ℝ}, d ≤ C_jump * ε ^ ((2 : ℝ) / 3) →
      (B.MFx / ε) * d ≤ B.MFx * C_jump * ε ^ (-(1 : ℝ) / 3) := fun hle ↦ by
    have h1 := mul_le_mul_of_nonneg_left hle (div_pos B.hM_fx hε).le
    rwa [show (B.MFx / ε) * (C_jump * ε ^ ((2 : ℝ) / 3)) =
      B.MFx * C_jump * (ε ^ ((2 : ℝ) / 3) / ε) by ring, hrpow_div] at h1
  have hterm_ch : B.LFx * A * ε ^ (-(1 : ℝ) / 3) *
      (S.t_c1 + (S.t_m - S.t_c2) + (S.t_M - S.t_C) + (S.τ - S.t_A)) ≤
      B.LFx * A * τ_max * ε ^ (-(1 : ℝ) / 3) := by
    linarith only [mul_le_mul_of_nonneg_left
      (show S.t_c1 + (S.t_m - S.t_c2) + (S.t_M - S.t_C) + (S.τ - S.t_A) ≤ τ_max by
        linarith only [h0e, hc1c2, hmtb, htbC, hMtt, httA, htau_le])
      (mul_pos (mul_pos B.hL_fx hA) (Real.rpow_pos_of_pos hε (-(1 : ℝ) / 3))).le,
      show B.LFx * A * ε ^ (-(1 : ℝ) / 3) * τ_max =
        B.LFx * A * τ_max * ε ^ (-(1 : ℝ) / 3) by ring]
  have hterm_gy : B.MGy * (t_ent + S.τ) ≤ B.MGy * τ_max * ε ^ (-(1 : ℝ) / 3) :=
    (mul_le_mul_of_nonneg_left htau_le B.hM_gy.le).trans (by
      simpa [mul_one] using mul_le_mul_of_nonneg_left hone_le (mul_nonneg B.hM_gy.le
        (by linarith only [h0e, h0c1, hc1c2, hc2m, hmtb, htbC, hCM, hMtt, httA, hAτ, htau_le])))
  have hcomb : (B.MFx / ε + B.MGy) * (t_ent - 0) +
      (B.LFx * A * ε ^ (-(1 : ℝ) / 3) + B.MGy) * (S.t_c1 - 0) +
      (-B.cFx / ε + B.MGy) * (S.t_c2 - S.t_c1) +
      (B.LFx * A * ε ^ (-(1 : ℝ) / 3) + B.MGy) * (S.t_m - S.t_c2) +
      (B.MFx / ε + B.MGy) * (S.t_C - S.t_m) +
      (B.LFx * A * ε ^ (-(1 : ℝ) / 3) + B.MGy) * (S.t_M - S.t_C) +
      (B.MFx / ε + B.MGy) * (S.t_A - S.t_M) +
      (B.LFx * A * ε ^ (-(1 : ℝ) / 3) + B.MGy) * (S.τ - S.t_A) =
      (B.MFx / ε) * t_ent + (-B.cFx / ε) * (S.t_c2 - S.t_c1) + (B.MFx / ε) * (S.t_C - S.t_m) +
      (B.MFx / ε) * (S.t_A - S.t_M) + B.LFx * A * ε ^ (-(1 : ℝ) / 3) *
        (S.t_c1 + (S.t_m - S.t_c2) + (S.t_M - S.t_C) + (S.τ - S.t_A)) +
      B.MGy * (t_ent + S.τ) := by ring
  have hrhs_eq : (B.LFx * A * τ_max + 2 * B.MFx * C_jump + 4 * B.MFx * C_log +
      B.MGy * τ_max) * ε ^ (-(1 : ℝ) / 3) =
      4 * B.MFx * C_log * ε ^ (-(1 : ℝ) / 3) + 2 * (B.MFx * C_jump * ε ^ (-(1 : ℝ) / 3)) +
      B.LFx * A * τ_max * ε ^ (-(1 : ℝ) / 3) + B.MGy * τ_max * ε ^ (-(1 : ℝ) / 3) := by ring
  change ∫ s in (0 : ℝ)..(t_ent + S.τ), F0 s ≤ _
  linarith only [hsplit, hI0, hI1, hI2, hI3, hI4, hI5, hI6, hI7, hcomb,
    hterm0, hterm2, hmul_j S.hC_len, hmul_j S.hA_len, hterm_ch, hterm_gy, hrhs_eq]

end CycleTheory

/-! ## 4. Gluing Stages 1–5 and Limit-Cycle Asymptotics -/

section StageGluingAndAsymptotics

variable {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
  {h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC} {W : Set (ℝ × ℝ)}

private lemma leftChannel_core_time (B : RelaxationBounds h W) {ε : ℝ}
    {Vtilde : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0} (hLip : LipschitzWith L Vtilde) (hε_pos : 0 < ε)
    (hA_dW : B.toLeftOneSided.channelConst * ε ^ ((2 : ℝ) / 3) ≤ B.δW)
    (hA_d0 : B.toLeftOneSided.channelConst * ε ^ ((2 : ℝ) / 3) ≤ B.δ₀ / 2)
    (hA_core : B.toLeftOneSided.channelConst * ε ^ ((2 : ℝ) / 3) ≤
      (φ (B.x₀ + (xm - B.x₀) / 4) - φ (xm - (xm - B.x₀) / 4)) / 2)
    (hV_eq_B : ∀ p ∈ Metric.cthickening (3 * B.δW) (singularCycleClosure φ xA xm xM xC),
      Vtilde p = slowFastField ε f g p)
    {x_s y_s t_m : ℝ} (hxs : x_s ∈ Icc xA (B.x₀ + (xm - B.x₀) / 4)) (htm_nn : 0 ≤ t_m)
    (hzm_x : (globalSolution Vtilde hLip (x_s, y_s) t_m).1 = xm)
    (hst1_on : ∀ t ∈ Icc 0 t_m,
      let p := globalSolution Vtilde hLip (x_s, y_s) t
      p.1 ∈ Icc x_s xm ∧ 0 ≤ φ p.1 - p.2 ∧
        φ p.1 - p.2 < channelRadius B.toLeftOneSided.channelConst ε xm p.1)
    (hst1_mono : StrictMonoOn (fun t ↦ (globalSolution Vtilde hLip (x_s, y_s) t).1) (Icc 0 t_m)) :
    let z := globalSolution Vtilde hLip (x_s, y_s)
    ∃ t_c1 t_c2 : ℝ, 0 ≤ t_c1 ∧ t_c1 < t_c2 ∧ t_c2 ≤ t_m ∧
      (∀ s ∈ Icc t_c1 t_c2, (z s).1 ∈ Icc (B.x₀ + (xm - B.x₀) / 4) (xm - (xm - B.x₀) / 4)) ∧
      (φ (B.x₀ + (xm - B.x₀) / 4) - φ (xm - (xm - B.x₀) / 4)) / (2 * B.MG) ≤ t_c2 - t_c1 := by
  intro z; set K := singularCycleClosure φ xA xm xM xC
  set A := B.toLeftOneSided.channelConst; have hA : 0 < A := B.toLeftOneSided.channelConst_pos
  have hxm0 : 0 < xm - B.x₀ := sub_pos.mpr B.hx₀.2
  have hMg_pos : 0 < B.MG := lt_of_lt_of_le B.hm_g B.hMg
  set x_a := B.x₀ + (xm - B.x₀) / 4; set x_b := xm - (xm - B.x₀) / 4
  have hxa_lt_xb : x_a < x_b := by dsimp [x_a, x_b]; linarith only [hxm0]
  have hx_cont : Continuous (fun s ↦ (z s).1) :=
    continuous_fst.comp (continuous_globalSolution_apply Vtilde hLip (x_s, y_s))
  obtain ⟨t_c1, htc1_mem, htc1_x⟩ := intermediate_value_Icc htm_nn hx_cont.continuousOn
    (show x_a ∈ Icc (z 0).1 (z t_m).1 by
      dsimp [z]; rw [globalSolution_zero, hzm_x]
      exact ⟨hxs.2, by dsimp [x_a]; linarith only [hxm0]⟩)
  obtain ⟨t_c2, htc2_mem, htc2_x⟩ := intermediate_value_Icc htm_nn hx_cont.continuousOn
    (show x_b ∈ Icc (z 0).1 (z t_m).1 by
      dsimp [z]; rw [globalSolution_zero, hzm_x]
      exact ⟨hxs.2.trans hxa_lt_xb.le, by dsimp [x_b]; linarith only [hxm0]⟩)
  have htc1_x' : (z t_c1).1 = x_a := htc1_x; have htc2_x' : (z t_c2).1 = x_b := htc2_x
  have htc1_lt_c2 : t_c1 < t_c2 := not_le.mp fun hle ↦
    hxa_lt_xb.not_ge (htc1_x' ▸ htc2_x' ▸ hst1_mono.monotoneOn htc2_mem htc1_mem hle)
  refine ⟨t_c1, t_c2, htc1_mem.1, htc1_lt_c2, htc2_mem.2, fun s hs ↦
    ⟨htc1_x' ▸ hst1_mono.monotoneOn htc1_mem ⟨htc1_mem.1.trans hs.1, hs.2.trans htc2_mem.2⟩ hs.1,
     htc2_x' ▸ hst1_mono.monotoneOn ⟨htc1_mem.1.trans hs.1, hs.2.trans htc2_mem.2⟩ htc2_mem hs.2⟩,
    ?_⟩
  have hy1 : φ x_a - A * ε ^ ((2 : ℝ) / 3) < (z t_c1).2 := by
    have h1 := hst1_on t_c1 htc1_mem
    have h' := h1.2.2.trans_le (channelRadius_le hA hε_pos h1.1.2); rw [htc1_x'] at h'; linarith
  have hy2 : (z t_c2).2 ≤ φ x_b := by
    have h' := (hst1_on t_c2 htc2_mem).2.1; rw [htc2_x'] at h'; linarith
  have hy_mono : MonotoneOn (fun s ↦ (z s).2 + B.MG * s) (Icc t_c1 t_c2) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      ((continuous_snd.comp (continuous_globalSolution_apply Vtilde hLip (x_s, y_s)))
        |>.continuousOn.add (continuousOn_const.mul continuousOn_id))
      (fun s _ ↦ (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_globalSolution Vtilde hLip (x_s, y_s) s)).fun_add
        ((hasDerivAt_id' s).const_mul B.MG)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        have hs_Icc := Ioo_subset_Icc_self (interior_Icc (a := t_c1) (b := t_c2) ▸ hs)
        have hst := hst1_on s ⟨htc1_mem.1.trans hs_Icc.1, hs_Icc.2.trans htc2_mem.2⟩
        have hradA : |(z s).2 - φ (z s).1| ≤ A * ε ^ ((2 : ℝ) / 3) := by
          rw [abs_sub_comm, abs_of_nonneg hst.2.1]
          exact hst.2.2.le.trans (channelRadius_le hA hε_pos hst.1.2)
        have hK3 : z s ∈ Metric.cthickening (3 * B.δW) K :=
          Metric.mem_cthickening_of_dist_le (z s) ((z s).1, φ (z s).1) (3 * B.δW) K
            (Or.inl (Or.inl (Or.inl ⟨⟨hxs.1.trans hst.1.1, hst.1.2⟩, rfl⟩)))
            (by rw [Prod.dist_eq, dist_self, Real.dist_eq]
                exact max_le (by linarith [B.hδW_pos])
                  (hradA.trans (by linarith [hA_dW, B.hδW_pos])))
        have hd : HasDerivAt (fun u ↦ (z u).2 + B.MG * u) ((Vtilde (z s)).2 + B.MG) s := by
          simpa [z, Function.comp_def, mul_one] using
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
              (hasDerivAt_globalSolution Vtilde hLip (x_s, y_s) s)).fun_add
              ((hasDerivAt_id' s).const_mul B.MG)
        rw [hd.deriv, hV_eq_B (z s) hK3, slowFastField_apply]
        linarith [(B.hleft_g (z s).1 ⟨by linarith [B.hδ₀_pos, hxs.1, hst.1.1],
          by linarith [B.hδ₀_pos, hst.1.2]⟩ (z s).2 (hradA.trans (by linarith [B.hδ₀_pos]))).1])
  have hge := hy_mono ⟨le_rfl, htc1_lt_c2.le⟩ ⟨htc1_lt_c2.le, le_rfl⟩ htc1_lt_c2.le
  dsimp only at hge; rw [div_le_iff₀ (mul_pos two_pos hMg_pos)]; linarith [hA_core]

private lemma exists_stages_1to5 (B : RelaxationBounds h W) (hW_sub : W ⊆ I ×ˢ J) :
    ∃ (ε_15 C_jump C_y C_H_j : ℝ), 0 < ε_15 ∧ 0 < C_jump ∧ 0 < C_y ∧ 0 < C_H_j ∧
      ∀ {ε δ_S τ_15 : ℝ} {Vtilde : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0} (hLip : LipschitzWith L Vtilde),
        ε ∈ Ioo 0 ε_15 → 0 < δ_S → δ_S ≤ (B.x₀ - xA) / 8 →
        2 * (φ xA - φ xm + B.δ₀) / B.toLeftOneSided.mG +
          (φ xM - φ xm + B.δ₀) / B.mG + 2 * C_jump * ε ^ ((2 : ℝ) / 3) ≤ τ_15 →
        B.toLeftOneSided.channelConst * ε ^ ((2 : ℝ) / 3) ≤ min (B.δ₀ / 2) B.δW →
        B.toLeftOneSided.channelConst * ε ^ ((2 : ℝ) / 3) ≤
          (φ (B.x₀ + (xm - B.x₀) / 4) - φ (xm - (xm - B.x₀) / 4)) / 2 →
        C_H_j * ε ^ ((2 : ℝ) / 3) ≤ 2 * B.δW →
        C_y * ε ^ ((2 : ℝ) / 3) < (φ xM - φ xm) / 4 →
        B.toLeftOneSided.channelConst * ε ^ ((2 : ℝ) / 3) < B.c₁ * (xm - B.x₀) * (δ_S / 2) →
        (∀ p ∈ Metric.cthickening (3 * max B.δW B.toLeftOneSided.δW)
          (singularCycleClosure φ xA xm xM xC), Vtilde p = slowFastField ε f g p) →
        ∀ {x_s y_s : ℝ}, x_s ∈ Icc xA (B.x₀ + (xm - B.x₀) / 4) → 0 ≤ φ x_s - y_s →
          φ x_s - y_s < channelRadius B.toLeftOneSided.channelConst ε xm x_s → y_s ≤ B.y₀ →
          Nonempty (CycleData (globalSolution Vtilde hLip (x_s, y_s)) φ
            xA xm xM xC B.x₀ B.y₀ δ_S B.δW B.toLeftOneSided.channelConst ε
            ((φ (B.x₀ + (xm - B.x₀) / 4) - φ (xm - (xm - B.x₀) / 4)) / (2 * B.MG))
            τ_15 C_jump C_y C_H_j) := by
  set K := singularCycleClosure φ xA xm xM xC
  set S_L := B.toLeftOneSided; set A := S_L.channelConst; have hA : 0 < A := S_L.channelConst_pos
  obtain ⟨ε₁_L, hε₁L, hst1⟩ := leftChannel_traverse S_L hW_sub
  obtain ⟨ε₂_b, C_jb, _, C_yb, C_Hb, hε₂b, hCjb, _, hCyb, hCHb, hst2⟩ :=
    halfCycle_fold_jump_turnaround S_L hW_sub
  obtain ⟨ε₁_R, hε₁R, hst3⟩ := rightChannel_traverse B hW_sub
  obtain ⟨ε₂_t, C_jt, _, C_yt, C_Ht, hε₂t, _, _, _, _, hst4⟩ :=
    halfCycle_top_fold_jump_turnaround B hW_sub
  refine ⟨min ε₁_L (min ε₂_b (min ε₁_R ε₂_t)), max C_jb C_jt, max C_yb C_yt, max C_Hb C_Ht,
    lt_min hε₁L (lt_min hε₂b (lt_min hε₁R hε₂t)), lt_of_lt_of_le hCjb (le_max_left _ _),
    lt_of_lt_of_le hCyb (le_max_left _ _), lt_of_lt_of_le hCHb (le_max_left _ _), ?_⟩
  intro ε δ_S τ_15 Vtilde L hLip hε hδS_pos hδS_le hτ15 hA_min hA_core hCH_dW hCy_gap hA_ret
    hV_big x_s y_s hxs hw0_nn hw0_lt hy_le
  have hε_pos : 0 < ε := hε.1; have hε_lt := hε.2; simp only [lt_min_iff] at hε_lt
  have hε23_nn : 0 ≤ ε ^ ((2 : ℝ) / 3) := (Real.rpow_pos_of_pos hε_pos _).le
  have hA_d0 : A * ε ^ ((2 : ℝ) / 3) ≤ B.δ₀ / 2 := hA_min.trans (min_le_left _ _)
  have hA_dW : A * ε ^ ((2 : ℝ) / 3) ≤ B.δW := hA_min.trans (min_le_right _ _)
  have hV_eq_B : ∀ p ∈ Metric.cthickening (3 * B.δW) K, Vtilde p = slowFastField ε f g p :=
    fun p hp ↦ hV_big p (Metric.cthickening_mono
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) K hp)
  have hV_eq_L : ∀ p ∈ Metric.cthickening (3 * S_L.δW) K, Vtilde p = slowFastField ε f g p :=
    fun p hp ↦ hV_big p (Metric.cthickening_mono
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) K hp)
  have hK_ne : K.Nonempty := ⟨(xA, φ xA), Or.inl (Or.inl (Or.inl ⟨⟨le_rfl, h.xA_lt_xm.le⟩, rfl⟩))⟩
  have hphi_anti := strictAntiOn_phi_left h
  have hxm0 : 0 < xm - B.x₀ := sub_pos.mpr B.hx₀.2; have hx0A : 0 < B.x₀ - xA := sub_pos.mpr B.hx₀.1
  have hphi_gap : 0 < φ xM - φ xm := sub_pos.mpr (IsRelaxationOscillatorOn.phi_xm_lt_phi_xM h)
  have hxs_Icc : x_s ∈ Icc xA xm := ⟨hxs.1, by linarith only [hxs.2, hxm0]⟩
  set z := globalSolution Vtilde hLip (x_s, y_s)
  have hleft_K2 : ∀ p : ℝ × ℝ, p.1 ∈ Icc xA xm → |p.2 - φ p.1| ≤ A * ε ^ ((2 : ℝ) / 3) →
      p ∈ Metric.cthickening (2 * B.δW) K := fun p hp1 hp2 ↦
    Metric.mem_cthickening_of_dist_le p (p.1, φ p.1) (2 * B.δW) K
      (Or.inl (Or.inl (Or.inl ⟨hp1, rfl⟩)))
      (by rw [Prod.dist_eq, dist_self, Real.dist_eq]
          exact max_le (by linarith only [B.hδW_pos])
            (hp2.trans (by linarith only [hA_dW, B.hδW_pos])))
  obtain ⟨t_m, htm_nn, htm_le, hzm_x, hst1_raw, hst1_pos_Ioc, hst1_pos_Icc, hst1_mono, hst1_anti⟩ :=
    hst1 ε ⟨hε_pos, hε_lt.1⟩ hLip hV_eq_L
      ⟨by linarith only [S_L.hδ₀_pos, hxs.1], hxs_Icc.2⟩ hw0_nn hw0_lt
  have hst1_on := fun t ht ↦ (hst1_raw t ht).2
  have htm_pos : 0 < t_m := htm_nn.lt_of_ne' fun h0 ↦ by
    have := hzm_x; rw [h0, globalSolution_zero] at this; linarith only [this, hxs.2, hxm0]
  have htm_le' : t_m ≤ (φ xA - φ xm + B.δ₀) / S_L.mG := htm_le.trans (div_le_div_of_nonneg_right
    (by linarith only [hphi_anti.antitoneOn ⟨le_rfl, h.xA_lt_xm.le⟩ hxs_Icc hxs.1, hA_d0,
      B.hδ₀_pos]) S_L.hm_g.le)
  obtain ⟨t_c1, t_c2, htc1_nn, htc1_lt_c2, htc2_le, hcore_on, hcore_time⟩ :=
    leftChannel_core_time B hLip hε_pos hA_dW hA_d0 hA_core hV_eq_B hxs htm_nn hzm_x hst1_on
      hst1_mono
  set y_m := (z t_m).2
  have hz_st2 : ∀ s, globalSolution Vtilde hLip (xm, y_m) s = z (t_m + s) := fun s ↦ by
    rw [show (xm, y_m) = z t_m from Prod.ext hzm_x.symm rfl, ← globalSolution_add]
  obtain ⟨Δt_tb, Δt_C, htb_pos, htb_lt_C, hΔC_raw, hst2_raw, hst2_traw, hxtb_raw, hst2_at_C,
    hst2_araw⟩ := hst2 ε ⟨hε_pos, hε_lt.2.1⟩ hLip hV_eq_L
      (by have := hst1_pos_Ioc t_m ⟨htm_pos, le_rfl⟩; rwa [hzm_x] at this)
      (by have h1 := (hst1_on t_m ⟨htm_nn, le_rfl⟩).2.2; rw [hzm_x] at h1
          exact h1.trans_le (channelRadius_le hA hε_pos le_rfl))
  have hΔC_le := hΔC_raw.trans (mul_le_mul_of_nonneg_right (le_max_left C_jb C_jt) hε23_nn)
  have hst2_inf := fun t ht ↦
    (hst2_raw t ht).2.trans (mul_le_mul_of_nonneg_right (le_max_left C_Hb C_Ht) hε23_nn)
  have hst2_turn := fun t ht ↦
    (hst2_traw t ht).2.trans (mul_le_mul_of_nonneg_right (le_max_left C_yb C_yt) hε23_nn)
  have hst2_after := fun t ht ↦
    (hst2_araw t ht).2.2.2.trans (mul_le_mul_of_nonneg_right (le_max_left C_yb C_yt) hε23_nn)
  set t_turn_b := t_m + Δt_tb; set t_C := t_m + Δt_C; set y_C := (z t_C).2
  have hzC_x : (z t_C).1 = xC := hz_st2 Δt_C ▸ hst2_at_C.1
  have hyC_pos : 0 < y_C - φ xC := by dsimp [y_C]; rw [← hz_st2 Δt_C]; exact hst2_at_C.2.1
  have hz_st3 : ∀ s, globalSolution Vtilde hLip (xC, y_C) s = z (t_C + s) := fun s ↦ by
    rw [show (xC, y_C) = z t_C from Prod.ext hzC_x.symm rfl, ← globalSolution_add]
  obtain ⟨Δt_M, hΔM_nn, hΔM_le, hzM_x', hst3_on, _, hst3_pos_Icc, _, _⟩ := hst3 ε
    ⟨hε_pos, hε_lt.2.2.1⟩ hLip hV_eq_B ⟨h.xM_lt_xC.le, by linarith only [B.hδ₀_pos]⟩ hyC_pos.le
    (by dsimp [y_C]; rw [← hz_st2 Δt_C]; exact hst2_at_C.2.2)
  set t_M := t_C + Δt_M
  have hΔM_pos : 0 < Δt_M := hΔM_nn.lt_of_ne' fun h0 ↦ by
    have := hzM_x'; rw [h0, globalSolution_zero] at this; linarith only [this, h.xM_lt_xC]
  have hzM_x : (z t_M).1 = xM := hz_st3 Δt_M ▸ hzM_x'
  have hΔM_le' : Δt_M ≤ (φ xM - φ xm + B.δ₀) / B.mG := by
    rw [h.anchor_right] at hΔM_le
    exact hΔM_le.trans (div_le_div_of_nonneg_right (by linarith only [hA_d0, B.hδ₀_pos]) B.hm_g.le)
  set y_M := (z t_M).2
  have hz_st4 : ∀ s, globalSolution Vtilde hLip (xM, y_M) s = z (t_M + s) := fun s ↦ by
    rw [show (xM, y_M) = z t_M from Prod.ext hzM_x.symm rfl, ← globalSolution_add]
  obtain ⟨Δt_tt, Δt_A, htt_pos, htt_lt_A, hΔA_raw, hst4_raw, hst4_traw, hxtt_raw, hst4_at_A,
    hst4_araw⟩ := hst4 ε ⟨hε_pos, hε_lt.2.2.2⟩ hLip hV_eq_B
      (by have := hst3_pos_Icc hyC_pos Δt_M ⟨hΔM_nn, le_rfl⟩; rwa [hz_st3 Δt_M, hzM_x] at this)
      (by have h1 := (hst3_on Δt_M ⟨hΔM_nn, le_rfl⟩).2.2.2; rw [hz_st3 Δt_M, hzM_x] at h1
          exact h1.trans_le (channelRadius_le hA hε_pos le_rfl))
  have hΔA_le := hΔA_raw.trans (mul_le_mul_of_nonneg_right (le_max_right C_jb C_jt) hε23_nn)
  have hst4_inf := fun t ht ↦ And.intro (hst4_raw t ht).1
    ((hst4_raw t ht).2.trans (mul_le_mul_of_nonneg_right (le_max_right C_Hb C_Ht) hε23_nn))
  have hst4_turn := fun t ht ↦
    (hst4_traw t ht).2.trans (mul_le_mul_of_nonneg_right (le_max_right C_yb C_yt) hε23_nn)
  have hst4_after := fun t ht ↦
    (hst4_araw t ht).2.2.2.trans (mul_le_mul_of_nonneg_right (le_max_right C_yb C_yt) hε23_nn)
  set t_turn_t := t_M + Δt_tt; set t_A := t_M + Δt_A; set y_A := (z t_A).2
  have hzA_x : (z t_A).1 = xA := hz_st4 Δt_A ▸ hst4_at_A.1
  have hyA_pos : 0 < φ xA - y_A := by dsimp [y_A]; rw [← hz_st4 Δt_A]; exact hst4_at_A.2.1
  have hz_st5 : ∀ s, globalSolution Vtilde hLip (xA, y_A) s = z (t_A + s) := fun s ↦ by
    rw [show (xA, y_A) = z t_A from Prod.ext hzA_x.symm rfl, ← globalSolution_add]
  obtain ⟨Δt_end, hΔend_nn, hΔend_le, hzend_x, hst5_raw, _, hst5_pos_Icc, _, hst5_anti⟩ :=
    hst1 ε ⟨hε_pos, hε_lt.1⟩ hLip hV_eq_L ⟨by linarith only [S_L.hδ₀_pos], h.xA_lt_xm.le⟩ hyA_pos.le
      (by dsimp [y_A]; rw [← hz_st4 Δt_A]; exact hst4_at_A.2.2)
  have hst5_on := fun t ht ↦ (hst5_raw t ht).2
  have hyA_gt_y0 : B.y₀ < y_A := by
    have h1 := hst4_after Δt_A ⟨htt_lt_A, le_rfl⟩; rw [hz_st4 Δt_A, h.anchor_left] at h1
    linarith only [(abs_le.mp h1).1, B.hy₀, hCy_gap, hphi_gap]
  have hyend_lt_y0 : (globalSolution Vtilde hLip (xA, y_A) Δt_end).2 < B.y₀ := by
    have h1 := hst5_pos_Icc hyA_pos Δt_end ⟨hΔend_nn, le_rfl⟩
    rw [hzend_x] at h1; linarith only [h1, B.hy₀, hphi_gap]
  obtain ⟨Δτ, hΔτ_Ioo, hΔτ_y⟩ := intermediate_value_Ioo' hΔend_nn
    (continuous_snd.comp (continuous_globalSolution_apply Vtilde hLip (xA, y_A))).continuousOn
    ⟨hyend_lt_y0, by simp only [Function.comp_apply, globalSolution_zero]; exact hyA_gt_y0⟩
  set τ_r := t_A + Δτ
  have hτr_y : (z τ_r).2 = B.y₀ := hz_st5 Δτ ▸ hΔτ_y
  have hτr_st5 := hst5_on Δτ (Ioo_subset_Icc_self hΔτ_Ioo)
  have hτr_pos := hst5_pos_Icc hyA_pos Δτ (Ioo_subset_Icc_self hΔτ_Ioo)
  rw [hz_st5 Δτ] at hτr_st5 hτr_pos
  have hτr_x_Ioo : (z τ_r).1 ∈ Ioo (B.x₀ - δ_S / 2) B.x₀ := by
    have h1 : φ B.x₀ < φ (z τ_r).1 := by linarith only [B.hφx₀, hτr_y, hτr_pos]
    refine ⟨not_le.mp fun hle ↦ ?_, not_le.mp fun hge ↦
      h1.not_ge (hphi_anti.antitoneOn ⟨B.hx₀.1.le, B.hx₀.2.le⟩ hτr_st5.1 hge)⟩
    have hlo_Icc : B.x₀ - δ_S / 2 ∈ Icc xA xm :=
      ⟨by linarith only [hδS_le, hx0A], by linarith only [hδS_pos, B.hx₀.2]⟩
    have hphi1 := hphi_anti.antitoneOn hτr_st5.1 hlo_Icc hle
    have hphi2 : B.c₁ * (xm - B.x₀) * (δ_S / 2) ≤ φ (B.x₀ - δ_S / 2) - φ B.x₀ := by
      simpa [sub_sub_cancel] using
        phi_sub_ge_left h B hlo_Icc ⟨B.hx₀.1.le, B.hx₀.2.le⟩ (by linarith only [hδS_pos])
    have hphi3 : φ (z τ_r).1 - B.y₀ < A * ε ^ ((2 : ℝ) / 3) :=
      hτr_y ▸ hτr_st5.2.2.trans_le (channelRadius_le hA hε_pos hτr_st5.1.2)
    linarith only [hphi1, hphi2, hphi3, B.hφx₀, hA_ret]
  have hΔτ_le' : Δτ ≤ (φ xA - φ xm + B.δ₀) / S_L.mG := hΔτ_Ioo.2.le.trans (hΔend_le.trans
    (div_le_div_of_nonneg_right (by linarith only [hA_d0, B.hδ₀_pos]) S_L.hm_g.le))
  have h2s : ∀ s, globalSolution Vtilde hLip (xm, y_m) (s - t_m) = z s :=
    fun s ↦ by rw [hz_st2, add_sub_cancel]
  have h3s : ∀ s, globalSolution Vtilde hLip (xC, y_C) (s - t_C) = z s :=
    fun s ↦ by rw [hz_st3, add_sub_cancel]
  have h4s : ∀ s, globalSolution Vtilde hLip (xM, y_M) (s - t_M) = z s :=
    fun s ↦ by rw [hz_st4, add_sub_cancel]
  have h5s : ∀ s, globalSolution Vtilde hLip (xA, y_A) (s - t_A) = z s :=
    fun s ↦ by rw [hz_st5, add_sub_cancel]
  refine ⟨{
    t_c1 := t_c1, t_c2 := t_c2, t_m := t_m, t_turn_b := t_turn_b, t_C := t_C,
    t_M := t_M, t_turn_t := t_turn_t, t_A := t_A, τ := τ_r,
    htimes := ⟨htc1_nn, htc1_lt_c2, htc2_le, by dsimp [t_turn_b]; linarith only [htb_pos],
      by dsimp [t_turn_b, t_C]; linarith only [htb_lt_C], by dsimp [t_M]; linarith only [hΔM_pos],
      by dsimp [t_turn_t]; linarith only [htt_pos],
      by dsimp [t_turn_t, t_A]; linarith only [htt_lt_A],
      by dsimp [τ_r]; linarith only [hΔτ_Ioo.1]⟩,
    hcore_time := hcore_time,
    htau_max := by
      have h2m : 2 * (φ xA - φ xm + B.δ₀) / S_L.mG =
          (φ xA - φ xm + B.δ₀) / S_L.mG + (φ xA - φ xm + B.δ₀) / S_L.mG := by ring
      dsimp [τ_r, t_A, t_M, t_C]
      linarith only [h2m, htm_le', hΔM_le', hΔτ_le', hΔC_le, hΔA_le, hτ15],
    hC_len := by dsimp [t_C]; linarith only [hΔC_le],
    hA_len := by dsimp [t_A]; linarith only [hΔA_le],
    hpts := ⟨hzm_x, hzC_x, hzM_x, hzA_x⟩,
    hK2 := fun s hs ↦ by
      rcases le_or_gt s t_m with h1 | h1
      · have hst := hst1_on s ⟨hs.1, h1⟩
        exact hleft_K2 (z s) ⟨hxs.1.trans hst.1.1, hst.1.2⟩ (by
          rw [abs_sub_comm, abs_of_nonneg hst.2.1]
          exact hst.2.2.le.trans (channelRadius_le hA hε_pos hst.1.2))
      · rcases le_or_gt s t_C with h2 | h2
        · have hinf := hst2_inf (s - t_m)
            ⟨by linarith only [h1], by dsimp only [t_C] at h2; linarith only [h2]⟩
          rw [h2s s] at hinf
          obtain ⟨q, hq, hd⟩ :=
            (IsRelaxationOscillatorOn.isCompact_singularCycleClosure h).exists_infDist_eq_dist
              hK_ne (z s)
          exact Metric.mem_cthickening_of_dist_le (z s) q (2 * B.δW) K hq (hd ▸ hinf.trans hCH_dW)
        · rcases le_or_gt s t_M with h3 | h3
          · have hst := (hst3_on (s - t_C)
              ⟨by linarith only [h2], by dsimp only [t_M] at h3; linarith only [h3]⟩).1
            rwa [h3s s] at hst
          · rcases le_or_gt s t_A with h4 | h4
            · have hst := (hst4_inf (s - t_M)
                ⟨by linarith only [h3], by dsimp only [t_A] at h4; linarith only [h4]⟩).1
              rwa [h4s s] at hst
            · have hst := hst5_on (s - t_A)
                ⟨by linarith only [h4],
                  by dsimp only [τ_r] at hs; linarith only [hs.2, hΔτ_Ioo.2]⟩
              rw [h5s s] at hst; exact hleft_K2 (z s) hst.1 (by
                rw [abs_sub_comm, abs_of_nonneg hst.2.1]
                exact hst.2.2.le.trans (channelRadius_le hA hε_pos hst.1.2)),
    hleft1 := fun s hs ↦
      let hst := hst1_on s hs; ⟨⟨hxs.1.trans hst.1.1, hst.1.2⟩, hst.2.1, hst.2.2⟩,
    hleft1_pos := fun h0 s hs ↦
      hst1_pos_Icc (by dsimp only [z] at h0; rwa [globalSolution_zero] at h0) s hs,
    hcore := hcore_on,
    hjump_b := ⟨fun s hs ↦ by
        have := hst2_inf (s - t_m)
          ⟨by linarith only [hs.1], by dsimp only [t_C] at hs; linarith only [hs.2]⟩
        rwa [h2s s] at this,
      fun s hs ↦ by
        have := hst2_turn (s - t_m)
          ⟨by linarith only [hs.1], by dsimp only [t_turn_b] at hs; linarith only [hs.2]⟩
        rwa [h2s s] at this,
      by have := hxtb_raw.1.1; rwa [hz_st2 Δt_tb] at this⟩,
    hright := fun s hs ↦ by
      have hu : s - t_C ∈ Icc 0 Δt_M :=
        ⟨by linarith only [hs.1], by dsimp only [t_M] at hs; linarith only [hs.2]⟩
      have hst := hst3_on (s - t_C) hu; have hpos := hst3_pos_Icc hyC_pos (s - t_C) hu
      rw [h3s s] at hst hpos; exact ⟨hst.2.1, hpos, hst.2.2.2⟩,
    hjump_t := ⟨fun s hs ↦ by
        have := (hst4_inf (s - t_M)
          ⟨by linarith only [hs.1], by dsimp only [t_A] at hs; linarith only [hs.2]⟩).2
        rwa [h4s s] at this,
      fun s hs ↦ by
        have := hst4_turn (s - t_M)
          ⟨by linarith only [hs.1], by dsimp only [t_turn_t] at hs; linarith only [hs.2]⟩
        rwa [h4s s] at this,
      by have := hxtt_raw.1.2; rwa [hz_st4 Δt_tt] at this⟩,
    hleft5 := fun s hs ↦ by
      have hu : s - t_A ∈ Icc 0 Δt_end :=
        ⟨by linarith only [hs.1], by dsimp only [τ_r] at hs; linarith only [hs.2, hΔτ_Ioo.2]⟩
      have hst := hst5_on (s - t_A) hu; have hpos := hst5_pos_Icc hyA_pos (s - t_A) hu
      rw [h5s s] at hst hpos; exact ⟨hst.1, hpos, hst.2.2⟩,
    hret := ⟨hτr_x_Ioo, hτr_y⟩,
    hfirst := fun s hs hhit ↦ by
      rcases le_or_gt s t_m with h1 | h1
      · have hlt := hst1_anti ⟨le_rfl, htm_nn⟩ ⟨hs.1.le, h1⟩ hs.1
        dsimp only at hlt; rw [globalSolution_zero] at hlt; linarith only [hlt, hy_le, hhit.2]
      · rcases le_or_gt s t_C with h2 | h2
        · rcases le_or_gt s t_turn_b with h2a | h2a
          · have hy := hst2_turn (s - t_m)
              ⟨by linarith only [h1], by dsimp only [t_turn_b] at h2a; linarith only [h2a]⟩
            rw [h2s s] at hy; linarith only [(abs_le.mp hy).2, B.hy₀, hCy_gap, hphi_gap, hhit.2]
          · have hy := hst2_after (s - t_m)
              ⟨by dsimp only [t_turn_b] at h2a; linarith only [h2a],
                by dsimp only [t_C] at h2; linarith only [h2]⟩
            rw [h2s s, h.anchor_right] at hy
            linarith only [(abs_le.mp hy).2, B.hy₀, hCy_gap, hphi_gap, hhit.2]
        · rcases le_or_gt s t_M with h3 | h3
          · have hx := (hst3_on (s - t_C)
              ⟨by linarith only [h2], by dsimp only [t_M] at h3; linarith only [h3]⟩).2.1.1
            rw [h3s s] at hx; linarith only [hx, h.xm_lt_xM, hhit.1]
          · rcases le_or_gt s t_A with h4 | h4
            · rcases le_or_gt s t_turn_t with h4a | h4a
              · have hy := hst4_turn (s - t_M)
                  ⟨by linarith only [h3], by dsimp only [t_turn_t] at h4a; linarith only [h4a]⟩
                rw [h4s s] at hy
                linarith only [(abs_le.mp hy).1, B.hy₀, hCy_gap, hphi_gap, hhit.2]
              · have hy := hst4_after (s - t_M)
                  ⟨by dsimp only [t_turn_t] at h4a; linarith only [h4a],
                    by dsimp only [t_A] at h4; linarith only [h4]⟩
                rw [h4s s, h.anchor_left] at hy
                linarith only [(abs_le.mp hy).1, B.hy₀, hCy_gap, hphi_gap, hhit.2]
            · have hlt := hst5_anti (a := s - t_A) (b := Δτ)
                ⟨by linarith only [h4],
                  by dsimp only [τ_r] at hs; linarith only [hs.2, hΔτ_Ioo.2]⟩
                (Ioo_subset_Icc_self hΔτ_Ioo) (by dsimp only [τ_r] at hs; linarith only [hs.2])
              dsimp only at hlt; rw [h5s s, hz_st5 Δτ] at hlt
              dsimp only [τ_r] at hτr_y; linarith only [hlt, hτr_y, hhit.2] }⟩

private lemma limitCycle_asymptotics_of_fixedPoint (B : RelaxationBounds h W) (hW_sub : W ⊆ I ×ˢ J)
    {ε δ_S τ_max C_jump C_y C_H_j c_core x_star T : ℝ}
    {Vtilde : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0} (hLip : LipschitzWith L Vtilde)
    (hV_cinf : ContDiff ℝ ∞ Vtilde) (hε_pos : 0 < ε) (hT_pos : 0 < T)
    (hA_d0 : B.toLeftOneSided.channelConst * ε ^ ((2 : ℝ) / 3) ≤ B.δ₀ / 2)
    (hγ_per : Function.Periodic (globalSolution Vtilde hLip (x_star, B.y₀)) T)
    (hγ_orb : IsPlanarPeriodicOrbit (slowFastField ε f g) T
      (globalSolution Vtilde hLip (x_star, B.y₀))) (hch_pos : 0 < φ x_star - B.y₀)
    (S : CycleData (globalSolution Vtilde hLip (x_star, B.y₀)) φ
      xA xm xM xC B.x₀ B.y₀ δ_S B.δW B.toLeftOneSided.channelConst ε c_core τ_max
      C_jump C_y C_H_j) (hτr_eq : S.τ = T) :
    let γ := globalSolution Vtilde hLip (x_star, B.y₀)
    ∃ (ψ₁ ψ₂ : ℝ → ℝ) (t₁ t₂ t₃ t₄ : ℝ),
      Metric.hausdorffDist (Set.range γ) (singularCycleClosure φ xA xm xM xC) ≤
        max C_H_j (max B.toLeftOneSided.channelConst C_y) * ε ^ ((2 : ℝ) / 3) ∧
      ContDiff ℝ 1 ψ₁ ∧ ContDiff ℝ 1 ψ₂ ∧
      (∀ x : ℝ, 0 < ψ₁ x ∧ ψ₁ x ≤ 2 * B.toLeftOneSided.channelConst * ε ^ ((2 : ℝ) / 3)) ∧
      (∀ x : ℝ, 0 < ψ₂ x ∧ ψ₂ x ≤ 2 * B.toLeftOneSided.channelConst * ε ^ ((2 : ℝ) / 3)) ∧
      StrictMono ![t₁, t₂, t₃, t₄, t₁ + T] ∧
      ![(γ t₁).1, (γ t₂).1, (γ t₃).1, (γ t₄).1] = ![xA, xm, xC, xM] ∧
      T - ((t₂ - t₁) + (t₄ - t₃)) ≤ 2 * C_jump * ε ^ ((2 : ℝ) / 3) ∧
      (∀ t ∈ Icc t₁ t₂, (γ t).1 ∈ Icc xA xm ∧ (γ t).2 = φ (γ t).1 - ψ₁ (γ t).1) ∧
      (∀ t ∈ Icc t₃ t₄, (γ t).1 ∈ Icc xM xC ∧ (γ t).2 = φ (γ t).1 + ψ₂ (γ t).1) := by
  intro γ; let K := singularCycleClosure φ xA xm xM xC
  let A := B.toLeftOneSided.channelConst; have hA : 0 < A := B.toLeftOneSided.channelConst_pos
  let C_H := max C_H_j (max A C_y); let C_psi := 2 * A
  have hK_ne : K.Nonempty := ⟨(xA, φ xA), Or.inl (Or.inl (Or.inl ⟨⟨le_rfl, h.xA_lt_xm.le⟩, rfl⟩))⟩
  rcases S.htimes with ⟨h0c1, hc1c2, hc2m, hmtb, htbC, hCM, hMtt, httA, hAτ⟩
  have htm_pos : 0 < S.t_m := by linarith only [h0c1, hc1c2, hc2m]
  set t₁ := S.t_A; set t₂ := S.t_m + T; set t₃ := S.t_C + T; set t₄ := S.t_M + T
  have ht1_x : (γ t₁).1 = xA := S.hpts.2.2.2
  have ht2_x : (γ t₂).1 = xm := by rw [show γ t₂ = γ S.t_m from hγ_per S.t_m]; exact S.hpts.1
  have ht3_x : (γ t₃).1 = xC := by rw [show γ t₃ = γ S.t_C from hγ_per S.t_C]; exact S.hpts.2.1
  have ht4_x : (γ t₄).1 = xM := by rw [show γ t₄ = γ S.t_M from hγ_per S.t_M]; exact S.hpts.2.2.1
  have ht_mono : StrictMono ![t₁, t₂, t₃, t₄, t₁ + T] := by
    rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i <;> dsimp [t₁, t₂, t₃, t₄] <;>
      linarith only [hAτ, hτr_eq, htm_pos, hmtb, htbC, hCM, hMtt, httA]
  have ht_vals : ![(γ t₁).1, (γ t₂).1, (γ t₃).1, (γ t₄).1] = ![xA, xm, xC, xM] := by
    ext i; fin_cases i <;> assumption
  have hrem_bd : T - ((t₂ - t₁) + (t₄ - t₃)) ≤ 2 * C_jump * ε ^ ((2 : ℝ) / 3) := by
    have h1 : T - ((t₂ - t₁) + (t₄ - t₃)) = (S.t_C - S.t_m) + (S.t_A - S.t_M) := by
      dsimp [t₁, t₂, t₃, t₄]; ring
    linarith only [h1, S.hC_len, S.hA_len]
  have hleft_arc : ∀ t ∈ Icc t₁ t₂, (γ t).1 ∈ Icc xA xm ∧ 0 < φ (γ t).1 - (γ t).2 ∧
      φ (γ t).1 - (γ t).2 < A * ε ^ ((2 : ℝ) / 3) := fun t ht ↦ (le_or_gt t T).elim
    (fun hle ↦ let h5 := S.hleft5 t ⟨ht.1, by linarith only [hle, hτr_eq]⟩
      ⟨h5.1, h5.2.1, h5.2.2.trans_le (channelRadius_le hA hε_pos h5.1.2)⟩)
    (fun hgt ↦ by
      rw [show γ t = γ (t - T) by simpa [sub_add_cancel] using hγ_per (t - T)]
      have hs : t - T ∈ Icc 0 S.t_m := ⟨by linarith only [hgt], by linarith only [ht.2]⟩
      have h1 := S.hleft1 (t - T) hs
      exact ⟨h1.1, S.hleft1_pos (by rw [globalSolution_zero]; exact hch_pos) (t - T) hs,
        h1.2.2.trans_le (channelRadius_le hA hε_pos h1.1.2)⟩)
  have hright_arc : ∀ t ∈ Icc t₃ t₄, (γ t).1 ∈ Icc xM xC ∧ 0 < (γ t).2 - φ (γ t).1 ∧
      (γ t).2 - φ (γ t).1 < A * ε ^ ((2 : ℝ) / 3) := fun t ht ↦ by
    rw [show γ t = γ (t - T) by simpa [sub_add_cancel] using hγ_per (t - T)]
    have h3 := S.hright (t - T) ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
    exact ⟨h3.1, h3.2.1, h3.2.2.trans_le (channelRadius_le hA hε_pos (by linarith [h3.1.1]))⟩
  have hhaus : Metric.hausdorffDist (Set.range γ) K ≤ C_H * ε ^ ((2 : ℝ) / 3) := by
    have hε23_nn : 0 ≤ ε ^ ((2 : ℝ) / 3) := (Real.rpow_pos_of_pos hε_pos _).le
    have hr_nn : 0 ≤ C_H * ε ^ ((2 : ℝ) / 3) :=
      mul_nonneg (lt_of_lt_of_le hA ((le_max_left A C_y).trans (le_max_right C_H_j _))).le hε23_nn
    have hCHj_le := mul_le_mul_of_nonneg_right (le_max_left C_H_j (max A C_y)) hε23_nn
    have hA_le := mul_le_mul_of_nonneg_right
      ((le_max_left A C_y).trans (le_max_right C_H_j _)) hε23_nn
    have hCy_le := mul_le_mul_of_nonneg_right
      ((le_max_right A C_y).trans (le_max_right C_H_j _)) hε23_nn
    refine Metric.hausdorffDist_le_of_mem_dist hr_nn ?_ ?_
    · rintro _ ⟨t, rfl⟩; let n : ℤ := Int.floor (t / T); set s := t - (n : ℝ) * T
      rw [show γ t = γ s by simpa [s, sub_add_cancel] using hγ_per.int_mul n s]
      have hs : s ∈ Icc 0 T :=
        ⟨by have := Int.floor_le (t / T); rw [le_div_iff₀ hT_pos] at this; linarith,
         by have := Int.lt_floor_add_one (t / T); rw [div_lt_iff₀ hT_pos] at this; linarith⟩
      rcases le_or_gt s S.t_m with h1 | h1
      · have hs1 := S.hleft1 s ⟨hs.1, h1⟩
        refine ⟨((γ s).1, φ (γ s).1), Or.inl (Or.inl (Or.inl ⟨hs1.1, rfl⟩)), ?_⟩
        rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_sub_comm, abs_of_nonneg hs1.2.1]
        exact max_le hr_nn ((hs1.2.2.le.trans (channelRadius_le hA hε_pos hs1.1.2)).trans hA_le)
      · rcases le_or_gt s S.t_C with h2 | h2
        · obtain ⟨q, hq, hd⟩ :=
            (IsRelaxationOscillatorOn.isCompact_singularCycleClosure h).exists_infDist_eq_dist
              hK_ne (γ s)
          exact ⟨q, hq, hd ▸ (S.hjump_b.1 s ⟨h1.le, h2⟩).trans hCHj_le⟩
        · rcases le_or_gt s S.t_M with h3 | h3
          · have hs3 := S.hright s ⟨h2.le, h3⟩
            refine ⟨((γ s).1, φ (γ s).1), Or.inl (Or.inr ⟨hs3.1, rfl⟩), ?_⟩
            rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_of_pos hs3.2.1]
            exact max_le hr_nn
              ((hs3.2.2.le.trans (channelRadius_le hA hε_pos (by linarith [hs3.1.1]))).trans hA_le)
          · rcases le_or_gt s S.t_A with h4 | h4
            · obtain ⟨q, hq, hd⟩ :=
                (IsRelaxationOscillatorOn.isCompact_singularCycleClosure h).exists_infDist_eq_dist
                  hK_ne (γ s)
              exact ⟨q, hq, hd ▸ (S.hjump_t.1 s ⟨h3.le, h4⟩).trans hCHj_le⟩
            · have hs5 := S.hleft5 s ⟨h4.le, by linarith only [hs.2, hτr_eq]⟩
              refine ⟨((γ s).1, φ (γ s).1), Or.inl (Or.inl (Or.inl ⟨hs5.1, rfl⟩)), ?_⟩
              rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_sub_comm, abs_of_pos hs5.2.1]
              exact max_le hr_nn
                ((hs5.2.2.le.trans (channelRadius_le hA hε_pos hs5.1.2)).trans hA_le)
    · have hγx_cont : Continuous (fun t ↦ (γ t).1) :=
        continuous_fst.comp (continuous_globalSolution_apply Vtilde hLip (x_star, B.y₀))
      rintro ⟨u, v⟩ (((⟨hu, hv⟩ | ⟨hu, hv⟩) | ⟨hu, hv⟩) | ⟨hu, hv⟩) <;> dsimp only at hu hv <;>
        subst hv
      · obtain ⟨t, ht, htx⟩ := intermediate_value_Icc
          (show t₁ ≤ t₂ by linarith only [hAτ, hτr_eq, htm_pos]) hγx_cont.continuousOn
          (by rw [ht1_x, ht2_x]; exact hu)
        dsimp only at htx; have ha := hleft_arc t ht; rw [htx] at ha
        exact ⟨γ t, mem_range_self t, by
          rw [Prod.dist_eq, htx, dist_self, Real.dist_eq, abs_of_pos ha.2.1]
          exact max_le hr_nn (ha.2.2.le.trans hA_le)⟩
      · obtain ⟨t, ht, htx⟩ := intermediate_value_Icc hmtb.le hγx_cont.continuousOn
          (by change u ∈ Icc (γ S.t_m).1 (γ S.t_turn_b).1; rw [S.hpts.1]
              exact ⟨hu.1, hu.2.trans S.hjump_b.2.2.le⟩)
        dsimp only at htx; exact ⟨γ t, mem_range_self t, by
          rw [Prod.dist_eq, htx, dist_self, Real.dist_eq, abs_sub_comm]
          exact max_le hr_nn ((S.hjump_b.2.1 t ht).trans hCy_le)⟩
      · obtain ⟨t, ht, htx⟩ := intermediate_value_Icc' (show t₃ ≤ t₄ by linarith only [hCM])
          hγx_cont.continuousOn (by rw [ht3_x, ht4_x]; exact hu)
        dsimp only at htx; have ha := hright_arc t ht; rw [htx] at ha
        exact ⟨γ t, mem_range_self t, by
          rw [Prod.dist_eq, htx, dist_self, Real.dist_eq, abs_sub_comm, abs_of_pos ha.2.1]
          exact max_le hr_nn (ha.2.2.le.trans hA_le)⟩
      · obtain ⟨t, ht, htx⟩ := intermediate_value_Icc' hMtt.le hγx_cont.continuousOn
          (by change u ∈ Icc (γ S.t_turn_t).1 (γ S.t_M).1; rw [S.hpts.2.2.1]
              exact ⟨S.hjump_t.2.2.le.trans hu.1, hu.2⟩)
        dsimp only at htx; exact ⟨γ t, mem_range_self t, by
          rw [Prod.dist_eq, htx, dist_self, Real.dist_eq, abs_sub_comm]
          exact max_le hr_nn ((S.hjump_t.2.1 t ht).trans hCy_le)⟩
  have hγ_c1 : ContDiff ℝ 1 γ := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hasDerivAt_globalSolution Vtilde hLip (x_star, B.y₀) t).differentiableAt, by
      rw [show deriv γ = fun t ↦ Vtilde (γ t) from
        funext fun t ↦ (hasDerivAt_globalSolution Vtilde hLip (x_star, B.y₀) t).deriv]
      exact hV_cinf.continuous.comp (continuous_globalSolution_apply Vtilde hLip (x_star, B.y₀))⟩
  have hγx_deriv_eq : ∀ t : ℝ, deriv (fun s ↦ (γ s).1) t = f (γ t).1 (γ t).2 / ε := fun t ↦
    (show HasDerivAt (fun s ↦ (γ s).1) (f (γ t).1 (γ t).2 / ε) t by
      simpa [γ, Function.comp_def, slowFastField_apply] using
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
          ((isPlanarPeriodicOrbit_iff.mp hγ_orb).2.2.1 t)).deriv
  obtain ⟨ψ₁, hψ₁_c1, hψ₁_bds, hψ₁_eq⟩ := exists_c1_graph_of_strictMono_fst
    (γ := γ) (φ := φ) (I := I) (t₁ := t₁) (t₂ := t₂) (a := xA) (b := xm)
    (M := C_psi * ε ^ ((2 : ℝ) / 3)) hγ_c1 h.open_I (h.smooth_phi.of_le (by simp))
    (fun u hu ↦ h.mem_I_of_Icc_left hu.1 hu.2) (by linarith only [hAτ, hτr_eq, htm_pos])
    (by dsimp [C_psi]; positivity) ht1_x ht2_x
    (fun t ht ↦ by
      have ha := hleft_arc t ht; rw [hγx_deriv_eq t]
      have hf := B.f_ge_of_left_below hW_sub ⟨by linarith [B.hδ₀_pos, ha.1.1],
        by linarith [B.hδ₀_pos, ha.1.2]⟩ (by linarith [ha.2.1])
        (ha.2.2.le.trans (by linarith [hA_d0, B.hδ₀_pos]))
      exact div_pos (lt_of_lt_of_le (mul_pos B.hm_y ha.2.1) hf.1) hε_pos)
    (fun t ht ↦ (hleft_arc t ht).2.1) (fun t ht ↦ (hleft_arc t ht).2.2.trans (by
      dsimp [C_psi]; linarith [mul_pos hA (Real.rpow_pos_of_pos hε_pos ((2 : ℝ) / 3))]))
  obtain ⟨ψ₂, hψ₂_c1, hψ₂_bds, hψ₂_eq⟩ := exists_c1_graph_of_strictAnti_fst
    (γ := γ) (φ := φ) (I := I) (t₁ := t₃) (t₂ := t₄) (a := xM) (b := xC)
    (M := C_psi * ε ^ ((2 : ℝ) / 3)) hγ_c1 h.open_I (h.smooth_phi.of_le (by simp))
    (fun u hu ↦ h.mem_I_of_Icc_right hu.1 hu.2) (by linarith only [hCM])
    (by dsimp [C_psi]; positivity) ht3_x ht4_x
    (fun t ht ↦ by
      have ha := hright_arc t ht; rw [hγx_deriv_eq t]
      have hf := B.f_le_of_right_above hW_sub ⟨by linarith [B.hδ₀_pos, ha.1.1],
        by linarith [B.hδ₀_pos, ha.1.2]⟩ (by linarith [ha.2.1])
        (ha.2.2.le.trans (by linarith [hA_d0, B.hδ₀_pos]))
      exact div_neg_of_neg_of_pos (lt_of_le_of_lt hf.2 (by nlinarith [B.hm_y, ha.2.1])) hε_pos)
    (fun t ht ↦ (hright_arc t ht).2.1) (fun t ht ↦ (hright_arc t ht).2.2.trans (by
      dsimp [C_psi]; linarith [mul_pos hA (Real.rpow_pos_of_pos hε_pos ((2 : ℝ) / 3))]))
  exact ⟨ψ₁, ψ₂, t₁, t₂, t₃, t₄, hhaus, hψ₁_c1, hψ₂_c1, hψ₁_bds, hψ₂_bds, ht_mono, ht_vals,
    hrem_bd, fun t ht ↦ ⟨(hleft_arc t ht).1, hψ₁_eq t ht⟩,
    fun t ht ↦ ⟨(hright_arc t ht).1, hψ₂_eq t ht⟩⟩

end StageGluingAndAsymptotics

/-! ## 5. Main Contracting Poincaré Return Map and Limit Cycle Theorem -/

section MainTheorem

/-- **Contracting Poincaré return map, relaxation limit cycle, and $C^1$ slow-manifold graphs**:
for any domain-localized planar relaxation oscillator `IsRelaxationOscillatorOn I J f g φ xA xm xM
xC` and `RelaxationBounds h W`, there exist uniform positive constants `δ_S, ε₀, C_psi, C_rem,
C_H, τ_min, τ_max` such that for every `ε ∈ Ioo 0 ε₀`, a globally Lipschitz smooth extension
`Vtilde` of `slowFastField ε f g` admits a $1/2$-contracting horizontal Poincaré return map on
`[B.x₀ - δ_S, B.x₀ + δ_S]`, a fixed-point minimal-period periodic orbit `γ` converging at rate
$O(\varepsilon^{2/3})$ in Hausdorff distance to `singularCycleClosure φ xA xm xM xC`, and global
$C^1$ slow-manifold offset functions `ψ₁, ψ₂` satisfying $O(\varepsilon^{2/3})$ bounds and
jump-time remainder. -/
theorem exists_contracting_poincare_limitCycle
    {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
    (h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC)
    {W : Set (ℝ × ℝ)} (hW_open : IsOpen W) (hW_sub : W ⊆ I ×ˢ J)
    (B : RelaxationBounds h W) :
    ∃ (δ_S ε₀ C_psi C_rem C_H τ_min τ_max : ℝ),
      0 < δ_S ∧ 0 < ε₀ ∧ 0 < C_psi ∧ 0 < C_rem ∧ 0 < C_H ∧ 0 < τ_min ∧ 0 < τ_max ∧
      δ_S ≤ min (B.δ₀ / 4) (min ((xm - B.x₀) / 8) ((B.x₀ - xA) / 8)) ∧
      ∀ ε ∈ Set.Ioo 0 ε₀,
        ∃ (Vtilde : ℝ × ℝ → ℝ × ℝ) (L : ℝ≥0) (hLip : LipschitzWith L Vtilde)
          (τ P : ℝ → ℝ) (x_star : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (t₁ t₂ t₃ t₄ : ℝ),
          ContDiff ℝ ∞ Vtilde ∧
          (∀ p ∈ Metric.cthickening (3 * B.δW) (singularCycleClosure φ xA xm xM xC),
            Vtilde p = slowFastField ε f g p) ∧
          x_star ∈ Set.Icc (B.x₀ - δ_S) (B.x₀ + δ_S) ∧
          P x_star = x_star ∧
          (∀ x ∈ Set.Icc (B.x₀ - δ_S) (B.x₀ + δ_S),
            τ x ∈ Set.Icc τ_min τ_max ∧
            P x ∈ Set.Icc (B.x₀ - δ_S) (B.x₀ + δ_S) ∧
            globalSolution Vtilde hLip (x, B.y₀) (τ x) = (P x, B.y₀) ∧
            (∀ t ∈ Set.Icc 0 (τ x),
              globalSolution Vtilde hLip (x, B.y₀) t ∈
                Metric.cthickening (2 * B.δW) (singularCycleClosure φ xA xm xM xC)) ∧
            |P x - x_star| ≤ (1 / 2) * |x - x_star|) ∧
          let γ : ℝ → ℝ × ℝ := globalSolution Vtilde hLip (x_star, B.y₀)
          let T : ℝ := τ x_star
          IsPlanarPeriodicOrbit (slowFastField ε f g) T γ ∧
          (∀ s ∈ Set.Ioo 0 T, γ s ≠ γ 0) ∧
          Set.range γ ⊆ Metric.cthickening (2 * B.δW) (singularCycleClosure φ xA xm xM xC) ∧
          Metric.hausdorffDist (Set.range γ) (singularCycleClosure φ xA xm xM xC) ≤
            C_H * ε ^ ((2 : ℝ) / 3) ∧
          ContDiff ℝ 1 ψ₁ ∧ ContDiff ℝ 1 ψ₂ ∧
          (∀ x : ℝ, 0 < ψ₁ x ∧ ψ₁ x ≤ C_psi * ε ^ ((2 : ℝ) / 3)) ∧
          (∀ x : ℝ, 0 < ψ₂ x ∧ ψ₂ x ≤ C_psi * ε ^ ((2 : ℝ) / 3)) ∧
          StrictMono ![t₁, t₂, t₃, t₄, t₁ + T] ∧
          ![(γ t₁).1, (γ t₂).1, (γ t₃).1, (γ t₄).1] = ![xA, xm, xC, xM] ∧
          T - ((t₂ - t₁) + (t₄ - t₃)) ≤ C_rem * ε ^ ((2 : ℝ) / 3) ∧
          (∀ t ∈ Set.Icc t₁ t₂, (γ t).1 ∈ Set.Icc xA xm ∧ (γ t).2 = φ (γ t).1 - ψ₁ (γ t).1) ∧
          (∀ t ∈ Set.Icc t₃ t₄, (γ t).1 ∈ Set.Icc xM xC ∧ (γ t).2 = φ (γ t).1 + ψ₂ (γ t).1) := by
  set K := singularCycleClosure φ xA xm xM xC
  set S_L := B.toLeftOneSided; set A := S_L.channelConst; have hA : 0 < A := S_L.channelConst_pos
  obtain ⟨δ_S, ε₃, C_log, hδS_pos, hε₃_pos, hClog_pos, hδS_le, hstage0⟩ :=
    section_approach_to_leftChannel B hW_sub
  obtain ⟨ε_15, C_jump, C_y, C_H_j, hε15_pos, hCj_pos, hCy_pos, hCHj_pos, h1to5_raw⟩ :=
    exists_stages_1to5 B hW_sub
  have hδS_b := hδS_le; simp only [le_min_iff] at hδS_b
  set C_H := max C_H_j (max A C_y); set C_rem := 2 * C_jump; set C_psi := 2 * A
  have hCH_pos : 0 < C_H := lt_of_lt_of_le hCHj_pos (le_max_left _ _)
  have hxm0 : 0 < xm - B.x₀ := sub_pos.mpr B.hx₀.2; have hx0A : 0 < B.x₀ - xA := sub_pos.mpr B.hx₀.1
  set x_a := B.x₀ + (xm - B.x₀) / 4; set x_b := xm - (xm - B.x₀) / 4
  have hcore_gap : 0 < φ x_a - φ x_b := sub_pos.mpr (strictAntiOn_phi_left h
    ⟨by dsimp [x_a]; linarith, by dsimp [x_a]; linarith⟩
    ⟨by dsimp [x_b]; linarith, by dsimp [x_b]; linarith⟩ (by dsimp [x_a, x_b]; linarith))
  have hMg_pos : 0 < B.MG := lt_of_lt_of_le B.hm_g B.hMg
  set c_core := (φ x_a - φ x_b) / (2 * B.MG); have hc_core_pos : 0 < c_core := by positivity
  have hphi_gap : 0 < φ xM - φ xm := sub_pos.mpr (IsRelaxationOscillatorOn.phi_xm_lt_phi_xM h)
  have hphi_xA_xm : 0 < φ xA - φ xm := by rw [h.anchor_left]; exact hphi_gap
  set τ_15 := 2 * (φ xA - φ xm + B.δ₀) / S_L.mG + (φ xM - φ xm + B.δ₀) / B.mG + 2 * C_jump
  set τ_max := 2 * C_log + τ_15
  have hτmax_pos : 0 < τ_max := by
    have := S_L.hm_g; have := B.hm_g; have := B.hδ₀_pos; dsimp [τ_max, τ_15]; positivity
  set c_ret := B.c₁ * (xm - B.x₀) * (δ_S / 2)
  have hc_ret_pos : 0 < c_ret := mul_pos (mul_pos B.hc₁ hxm0) (half_pos hδS_pos)
  set c_neg := B.cFx * c_core; have hc_neg_pos : 0 < c_neg := mul_pos B.hc_fx hc_core_pos
  set C_div := B.LFx * A * τ_max + 2 * B.MFx * C_jump + 4 * B.MFx * C_log + B.MGy * τ_max
  have hC_div_pos : 0 < C_div := by
    have := B.hL_fx; have := B.hM_fx; have := B.hM_gy; dsimp [C_div]; positivity
  have hlog_ratio_pos : 0 < Real.log (2 * B.MG / B.mG) :=
    Real.log_pos ((one_lt_div B.hm_g).mpr (by linarith [B.hMg, B.hm_g]))
  set r_23 := min (min (min (B.δ₀ / 2) B.δW / A) ((φ x_a - φ x_b) / (2 * A)))
    (min (min (2 * B.δW / C_H_j) ((φ xM - φ xm) / (5 * C_y)))
      (min (c_ret / (2 * A)) (c_neg / (2 * C_div))))
  have hr23_pos : 0 < r_23 := by
    have := B.hδ₀_pos; have := B.hδW_pos; dsimp [r_23]; simp only [lt_min_iff]
    exact ⟨⟨div_pos (lt_min (half_pos ‹_›) ‹_›) hA, by positivity⟩,
      ⟨⟨by positivity, by positivity⟩, ⟨by positivity, by positivity⟩⟩⟩
  set ε_up := min 1 (min ε₃ ε_15)
  have hεup_pos : 0 < ε_up := lt_min one_pos (lt_min hε₃_pos hε15_pos)
  set ε₀ := min ε_up (min (r_23 ^ ((3 : ℝ) / 2)) (c_neg / (2 * Real.log (2 * B.MG / B.mG))))
  refine ⟨δ_S, ε₀, C_psi, C_rem, C_H, c_core, τ_max, hδS_pos,
    lt_min hεup_pos (lt_min (Real.rpow_pos_of_pos hr23_pos _) (by positivity)),
    by positivity, by positivity, hCH_pos, hc_core_pos, hτmax_pos, hδS_le, ?_⟩
  intro ε hε; have hε_pos : 0 < ε := hε.1
  have hε_lt := hε.2; dsimp only [ε₀] at hε_lt; simp only [lt_min_iff] at hε_lt
  have hε_up := hε_lt.1; dsimp only [ε_up] at hε_up; simp only [lt_min_iff] at hε_up
  have hε1 : ε ≤ 1 := hε_up.1.le
  have hr : ε ^ ((2 : ℝ) / 3) ≤ r_23 :=
    (Real.rpow_le_rpow hε_pos.le hε_lt.2.1.le (by norm_num)).trans_eq
      (by rw [← Real.rpow_mul hr23_pos.le]; norm_num)
  dsimp only [r_23] at hr; simp only [le_min_iff] at hr
  have hA_min : A * ε ^ ((2 : ℝ) / 3) ≤ min (B.δ₀ / 2) B.δW :=
    (mul_le_mul_of_nonneg_left hr.1.1 hA.le).trans_eq (mul_div_cancel₀ _ hA.ne')
  have hA_d0 : A * ε ^ ((2 : ℝ) / 3) ≤ B.δ₀ / 2 := hA_min.trans (min_le_left _ _)
  have hA_core : A * ε ^ ((2 : ℝ) / 3) ≤ (φ x_a - φ x_b) / 2 :=
    (mul_le_mul_of_nonneg_left hr.1.2 hA.le).trans_eq (by field_simp [hA.ne'])
  have hCHj_dW : C_H_j * ε ^ ((2 : ℝ) / 3) ≤ 2 * B.δW :=
    (mul_le_mul_of_nonneg_left hr.2.1.1 hCHj_pos.le).trans_eq (mul_div_cancel₀ _ hCHj_pos.ne')
  have hCy_gap : C_y * ε ^ ((2 : ℝ) / 3) < (φ xM - φ xm) / 4 := by
    linarith only [(mul_le_mul_of_nonneg_left hr.2.1.2 hCy_pos.le).trans_eq
      (show C_y * ((φ xM - φ xm) / (5 * C_y)) = (φ xM - φ xm) / 5 by field_simp [hCy_pos.ne']),
      hphi_gap]
  have hA_ret : A * ε ^ ((2 : ℝ) / 3) < c_ret := by
    linarith only [(mul_le_mul_of_nonneg_left hr.2.2.1 hA.le).trans_eq
      (show A * (c_ret / (2 * A)) = c_ret / 2 by field_simp [hA.ne']), hc_ret_pos]
  have hdiv_small : C_div * ε ^ ((2 : ℝ) / 3) ≤ c_neg / 2 :=
    (mul_le_mul_of_nonneg_left hr.2.2.2 hC_div_pos.le).trans_eq (by field_simp [hC_div_pos.ne'])
  have hε_exp : Real.log (2 * B.MG / B.mG) ≤ c_neg / (2 * ε) := by
    have h1 := hε_lt.2.2.le; rw [le_div_iff₀ (mul_pos two_pos hlog_ratio_pos)] at h1
    rw [le_div_iff₀ (mul_pos two_pos hε_pos)]; linarith only [h1]
  have hτ15_bd : 2 * (φ xA - φ xm + B.δ₀) / S_L.mG + (φ xM - φ xm + B.δ₀) / B.mG +
      2 * C_jump * ε ^ ((2 : ℝ) / 3) ≤ τ_15 := by
    have h2 : 2 * C_jump * ε ^ ((2 : ℝ) / 3) ≤ 2 * C_jump := by
      nlinarith only [Real.rpow_le_one hε_pos.le hε1 (by norm_num : (0 : ℝ) ≤ 2 / 3), hCj_pos]
    dsimp [τ_15]; linarith only [h2]
  obtain ⟨Vtilde, L, U_ext, hU_open, hK3_U, hU_W, hV_cinf, hLip, hV_eq_U, hdiv_eq_big⟩ :=
    exists_smooth_ext_for_bounds h hW_open hW_sub B ε
  have hV_eq_B : ∀ p ∈ Metric.cthickening (3 * B.δW) K, Vtilde p = slowFastField ε f g p :=
    fun p hp ↦ hV_eq_U p (hK3_U (Metric.cthickening_mono
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) K hp))
  have hdiv_eq_B : ∀ p ∈ Metric.cthickening (3 * B.δW) K,
      planarDiv Vtilde p = partialX f p.1 p.2 / ε + partialY g p.1 p.2 :=
    fun p hp ↦ hdiv_eq_big p (Metric.cthickening_mono
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) K hp)
  have h1to5 := fun {x_s y_s : ℝ} hxs hw0_nn hw0_lt hy_le ↦
    h1to5_raw hLip ⟨hε_pos, hε_up.2.2⟩ hδS_pos hδS_b.2.2 hτ15_bd hA_min hA_core hCHj_dW
      hCy_gap hA_ret (fun p hp ↦ hV_eq_U p (hK3_U hp)) (x_s := x_s) (y_s := y_s)
      hxs hw0_nn hw0_lt hy_le
  have hfull_exists : ∀ x ∈ Icc (B.x₀ - δ_S) (B.x₀ + δ_S),
      let z := globalSolution Vtilde hLip (x, B.y₀)
      ∃ t_ent : ℝ, ∃ _ : CycleData (globalSolution Vtilde hLip (z t_ent)) φ
        xA xm xM xC B.x₀ B.y₀ δ_S B.δW A ε c_core τ_15 C_jump C_y C_H_j,
        0 ≤ t_ent ∧ t_ent ≤ 2 * C_log ∧ t_ent ≤ C_log * ε * (1 + Real.log (1 / ε)) ∧
        (∀ s ∈ Icc 0 t_ent, z s ∈ Metric.cthickening (2 * B.δW) K) ∧
        (∀ s ∈ Ioc 0 t_ent, (z s).2 < B.y₀) ∧ |B.y₀ - φ x| ≤ B.δ₀ / 2 := by
    intro x hx; set z := globalSolution Vtilde hLip (x, B.y₀)
    obtain ⟨t_ent, htent_nn, htent_le, hst0_on, hst0_ylt, hst0_wnn, hst0_wlt⟩ :=
      hstage0 ε ⟨hε_pos, hε_up.2.1⟩ hLip hV_eq_B x hx
    have htent_2 : t_ent ≤ 2 * C_log := by
      have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (one_div_pos.mpr hε_pos))
        hε_pos.le
      rw [show ε * (1 / ε - 1) = 1 - ε by field_simp [hε_pos.ne']] at h1
      nlinarith only [htent_le, show ε * (1 + Real.log (1 / ε)) ≤
        2 by linarith only [h1, hε_pos, hε1],
        hClog_pos]
    have hye_le : (z t_ent).2 ≤ B.y₀ := htent_nn.eq_or_lt.elim
      (fun h0 ↦ by dsimp [z]; rw [← h0, globalSolution_zero]) (fun h ↦ (hst0_ylt t_ent ⟨h,
        le_rfl⟩).le)
    obtain ⟨S⟩ := h1to5 ⟨by linarith only [(hst0_on t_ent ⟨htent_nn, le_rfl⟩).2.1.1,
      hδS_b.2.2, hx0A], (hst0_on t_ent ⟨htent_nn, le_rfl⟩).2.1.2⟩ hst0_wnn hst0_wlt hye_le
    exact ⟨t_ent, S, htent_nn, htent_2, htent_le, fun s hs ↦ (hst0_on s hs).1, hst0_ylt,
      by simpa [z, globalSolution_zero] using (hst0_on 0 ⟨le_rfl, htent_nn⟩).2.2⟩
  classical
  let tE : ∀ x, x ∈ Icc (B.x₀ - δ_S) (B.x₀ + δ_S) → ℝ := fun x hx ↦
    Classical.choose (hfull_exists x hx)
  let cS : ∀ x (hx : x ∈ Icc (B.x₀ - δ_S) (B.x₀ + δ_S)),
      CycleData (globalSolution Vtilde hLip (globalSolution Vtilde hLip (x, B.y₀) (tE x hx))) φ
        xA xm xM xC B.x₀ B.y₀ δ_S B.δW A ε c_core τ_15 C_jump C_y C_H_j := fun x hx ↦
    Classical.choose (Classical.choose_spec (hfull_exists x hx))
  let τ : ℝ → ℝ := fun x ↦
    if hx : x ∈ Icc (B.x₀ - δ_S) (B.x₀ + δ_S) then tE x hx + (cS x hx).τ else 0
  let P : ℝ → ℝ := fun x ↦ (globalSolution Vtilde hLip (x, B.y₀) (τ x)).1
  have hD_spec : ∀ x (hx : x ∈ Icc (B.x₀ - δ_S) (B.x₀ + δ_S)),
      let z := globalSolution Vtilde hLip (x, B.y₀)
      τ x = tE x hx + (cS x hx).τ ∧ c_core ≤ τ x ∧ τ x ≤ τ_max ∧
      ((z (τ x)).1 ∈ Ioo (B.x₀ - δ_S / 2) B.x₀ ∧ (z (τ x)).2 = B.y₀) ∧
      (∀ s ∈ Icc 0 (τ x), z s ∈ Metric.cthickening (2 * B.δW) K) ∧
      (∀ s ∈ Ioo 0 (τ x), ¬ ((z s).1 ≤ xm ∧ (z s).2 = B.y₀)) ∧
      ((z (τ x)).1 ∈ Icc xA xm ∧ 0 < φ (z (τ x)).1 - (z (τ x)).2 ∧
        φ (z (τ x)).1 - (z (τ x)).2 < channelRadius A ε xm (z (τ x)).1) ∧
      |B.y₀ - φ x| ≤ B.δ₀ / 2 := fun x hx ↦ by
    set te := tE x hx; set S := cS x hx
    obtain ⟨h0e, hte2, _, hK2e, hylt, hdist0⟩ :=
      Classical.choose_spec (Classical.choose_spec (hfull_exists x hx))
    have hτx : τ x = te + S.τ := by simp only [τ, hx, ↓reduceDIte]; rfl
    have hsh : ∀ s, globalSolution Vtilde hLip (globalSolution Vtilde hLip (x, B.y₀) te) s =
        globalSolution Vtilde hLip (x, B.y₀) (te + s) := fun s ↦
      (globalSolution_add Vtilde hLip (x, B.y₀) te s).symm
    have hsub : ∀ s, globalSolution Vtilde hLip (globalSolution Vtilde hLip (x, B.y₀) te) (s - te) =
        globalSolution Vtilde hLip (x, B.y₀) s := fun s ↦ by rw [hsh, add_sub_cancel]
    rcases S.htimes with ⟨h0c1, hc1c2, hc2m, hmtb, htbC, hCM, hMtt, httA, hAτ⟩
    refine ⟨hτx, by linarith only [hτx, h0e, h0c1, hc1c2, hc2m, hmtb, htbC, hCM, hMtt, httA, hAτ,
      S.hcore_time], by dsimp [τ_max]; linarith only [hτx, hte2, S.htau_max],
      by rw [hτx, ← hsh S.τ]; exact S.hret,
      fun s hs ↦ (le_or_gt s te).elim (fun hle ↦ hK2e s ⟨hs.1, hle⟩) fun hgt ↦ by
        rw [← hsub s]; exact S.hK2 (s - te) ⟨by linarith only [hgt], by linarith only [hτx, hs.2]⟩,
      fun s hs hhit ↦ (le_or_gt s te).elim (fun hle ↦ (hylt s ⟨hs.1, hle⟩).ne hhit.2) fun hgt ↦
        S.hfirst (s - te) ⟨by linarith only [hgt], by linarith only [hτx, hs.2]⟩ (by rwa [hsub s]),
      by rw [hτx, ← hsh S.τ]; exact S.hleft5 S.τ ⟨hAτ.le, le_rfl⟩, hdist0⟩
  have hK2_U : ∀ p ∈ Metric.cthickening (2 * B.δW) K, p ∈ U_ext := fun p hp ↦
    hK3_U (Metric.cthickening_mono (by linarith only [B.hδW_pos, le_max_left B.δW S_L.δW]) K hp)
  have hg_at_sec : ∀ x (hx : x ∈ Icc (B.x₀ - δ_S) (B.x₀ + δ_S)),
      -B.MG ≤ g x B.y₀ ∧ g x B.y₀ ≤ -B.mG ∧
      -B.MG ≤ g (globalSolution Vtilde hLip (x, B.y₀) (τ x)).1 B.y₀ ∧
      g (globalSolution Vtilde hLip (x, B.y₀) (τ x)).1 B.y₀ ≤ -B.mG := fun x hx ↦ by
    obtain ⟨_, _, _, hret, _, _, hl5, hdist0⟩ := hD_spec x hx
    have hg0 := B.hleft_g x ⟨by linarith only [B.hδ₀_pos, hδS_b.2.2, hx.1, hx0A],
      by linarith only [B.hδ₀_pos, hδS_b.2.1, hx.2, hxm0]⟩ B.y₀
      (hdist0.trans (by linarith only [B.hδ₀_pos]))
    have hg1 := B.hleft_g (globalSolution Vtilde hLip (x, B.y₀) (τ x)).1
      ⟨by linarith only [B.hδ₀_pos, hl5.1.1], by linarith only [B.hδ₀_pos, hl5.1.2]⟩ B.y₀ (by
        have hrad : |(globalSolution Vtilde hLip (x, B.y₀) (τ x)).2 -
            φ (globalSolution Vtilde hLip (x, B.y₀) (τ x)).1| ≤ B.δ₀ := by
          rw [abs_sub_comm, abs_of_pos hl5.2.1]
          exact (hl5.2.2.le.trans (channelRadius_le hA hε_pos hl5.1.2)).trans
            (by linarith only [hA_d0, B.hδ₀_pos])
        rwa [hret.2] at hrad)
    exact ⟨hg0.1, hg0.2, hg1.1, hg1.2⟩
  have hτ_cont : ContinuousOn τ (Icc (B.x₀ - δ_S) (B.x₀ + δ_S)) :=
    continuousOn_returnTime hLip hU_open (hU_W.trans hW_sub) hV_eq_U (τ_max := τ_max)
      (fun x hx ↦ lt_of_lt_of_le hc_core_pos (hD_spec x hx).2.1) (fun x hx ↦ (hD_spec x hx).2.2.1)
      (fun x hx ↦ by
        have h0 := (hD_spec x hx).2.2.2.2.1 0
          ⟨le_rfl, (lt_of_lt_of_le hc_core_pos (hD_spec x hx).2.1).le⟩
        rw [globalSolution_zero] at h0
        exact ⟨hK2_U _ h0, by linarith only [hx.2, hδS_b.2.1, hxm0],
          lt_of_le_of_lt (hg_at_sec x hx).2.1 (by linarith only [B.hm_g])⟩)
      (fun x hx ↦ ⟨hK2_U _ ((hD_spec x hx).2.2.2.2.1 (τ x)
          ⟨(lt_of_lt_of_le hc_core_pos (hD_spec x hx).2.1).le, le_rfl⟩),
        lt_trans (hD_spec x hx).2.2.2.1.1.2 B.hx₀.2, (hD_spec x hx).2.2.2.1.2,
        lt_of_le_of_lt (hg_at_sec x hx).2.2.2 (by linarith only [B.hm_g])⟩)
      (fun x hx ↦ (hD_spec x hx).2.2.2.2.2.1) h.smooth_g.continuousOn
  have hP_cont : ContinuousOn P (Icc (B.x₀ - δ_S) (B.x₀ + δ_S)) :=
    (continuous_fst.comp ((continuous_globalSolution Vtilde hLip).comp
      (continuous_snd.prodMk (continuous_fst.prodMk continuous_const)))).continuousOn.comp
      (continuousOn_id.prodMk hτ_cont) (mapsTo_univ _ _)
  have hP_deriv : ∀ x ∈ Ioo (B.x₀ - δ_S) (B.x₀ + δ_S),
      ∃ d, HasDerivAt P d x ∧ |d| ≤ (1 : ℝ) / 2 := by
    intro x hx; have hx_Icc := Ioo_subset_Icc_self hx
    obtain ⟨hτe, hτ_ge, hτ_le, hret, hK2, _, _, _⟩ := hD_spec x hx_Icc
    obtain ⟨h0e, _, htent_log, hK2e, _, _⟩ :=
      Classical.choose_spec (Classical.choose_spec (hfull_exists x hx_Icc))
    have hg := hg_at_sec x hx_Icc; have hτ_pos : 0 < τ x := lt_of_lt_of_le hc_core_pos hτ_ge
    have hV0_eq : (Vtilde (x, B.y₀)).2 = g x B.y₀ := by
      have h0 := hK2 0 ⟨le_rfl, hτ_pos.le⟩; rw [globalSolution_zero] at h0
      rw [hV_eq_B _ (Metric.cthickening_mono (by linarith only [B.hδW_pos]) K h0),
        slowFastField_apply]
    have hV1_eq : (Vtilde (globalSolution Vtilde hLip (x, B.y₀) (τ x))).2 =
        g (globalSolution Vtilde hLip (x, B.y₀) (τ x)).1 B.y₀ := by
      rw [hV_eq_B _ (Metric.cthickening_mono (by linarith only [B.hδW_pos]) K
        (hK2 (τ x) ⟨hτ_pos.le, le_rfl⟩)), slowFastField_apply, hret.2]
    refine ⟨_, hasDerivAt_horizontalPoincare hLip (hV_cinf.of_le (by simp)) rfl
      ((hτ_cont x hx_Icc).continuousAt (Icc_mem_nhds hx.1 hx.2))
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun u hu ↦
        (hD_spec u (Ioo_subset_Icc_self hu)).2.2.2.1.2)
      (by rw [hV1_eq]; linarith only [hg.2.2.2, B.hm_g]), ?_⟩
    have hdiv_bd := hτe ▸ divergence_integral_bound B hε_pos hε1 hLip hV_cinf hdiv_eq_B hA hClog_pos
      (by linarith only [hA_d0, B.hδ₀_pos]) h0e htent_log hK2e (cS x hx_Icc) (hτe ▸ hτ_le)
    have hdiv_le : ∫ s in (0 : ℝ)..τ x, planarDiv Vtilde (globalSolution Vtilde hLip (x, B.y₀) s) ≤
        -Real.log (2 * B.MG / B.mG) := by
      have hsp : ε ^ (-(1 : ℝ) / 3) = ε ^ ((2 : ℝ) / 3) / ε := by
        rw [show ε ^ ((2 : ℝ) / 3) / ε = ε ^ ((2 : ℝ) / 3) * ε ^ (-(1 : ℝ)) by
          rw [Real.rpow_neg_one, div_eq_mul_inv], ← Real.rpow_add hε_pos]; norm_num
      have h1 : C_div * ε ^ (-(1 : ℝ) / 3) ≤ (c_neg / 2) / ε := by
        rw [hsp, ← mul_div_assoc]; exact div_le_div_of_nonneg_right hdiv_small hε_pos.le
      have h2 : -c_neg / ε + (c_neg / 2) / ε = -(c_neg / (2 * ε)) := by ring
      dsimp only [c_neg, C_div] at h1 h2 hε_exp ⊢; linarith only [hdiv_bd, h1, h2, hε_exp]
    have hexp_le : Real.exp (∫ s in (0 : ℝ)..τ x,
        planarDiv Vtilde (globalSolution Vtilde hLip (x, B.y₀) s)) ≤ B.mG / (2 * B.MG) :=
      (Real.exp_le_exp.mpr hdiv_le).trans_eq (by
        rw [Real.exp_neg, Real.exp_log (div_pos (mul_pos two_pos hMg_pos) B.hm_g), inv_div])
    have hratio_pos : 0 < (Vtilde (x, B.y₀)).2 /
        (Vtilde (globalSolution Vtilde hLip (x, B.y₀) (τ x))).2 := by
      rw [hV0_eq, hV1_eq]
      exact div_pos_of_neg_of_neg (lt_of_le_of_lt hg.2.1 (by linarith only [B.hm_g]))
        (lt_of_le_of_lt hg.2.2.2 (by linarith only [B.hm_g]))
    rw [abs_of_pos (mul_pos hratio_pos (Real.exp_pos _))]
    exact (mul_le_mul (by
        rw [hV0_eq, hV1_eq, ← neg_div_neg_eq]
        exact div_le_div₀ hMg_pos.le (by linarith only [hg.1]) B.hm_g (by linarith only [hg.2.2.2]))
      hexp_le (Real.exp_pos _).le (div_pos hMg_pos B.hm_g).le).trans_eq
      (by field_simp [B.hm_g.ne', hMg_pos.ne'])
  have hP_range : ∀ x ∈ Icc (B.x₀ - δ_S) (B.x₀ + δ_S), P x ∈ Ioo (B.x₀ - δ_S / 2) B.x₀ :=
    fun x hx ↦ (hD_spec x hx).2.2.2.1.1
  obtain ⟨x_star, hxstar_mem, hxstar_zero⟩ := intermediate_value_Icc'
    (f := fun u ↦ P u - u) (show B.x₀ - δ_S ≤ B.x₀ + δ_S by linarith only [hδS_pos])
    (hP_cont.fun_sub continuousOn_id)
    (show (0 : ℝ) ∈ Icc (P (B.x₀ + δ_S) - (B.x₀ + δ_S)) (P (B.x₀ - δ_S) - (B.x₀ - δ_S)) from
      ⟨by linarith only [(hP_range (B.x₀ + δ_S) ⟨by linarith only [hδS_pos], le_rfl⟩).2, hδS_pos],
       by linarith only [(hP_range (B.x₀ - δ_S) ⟨le_rfl, by linarith only [hδS_pos]⟩).1, hδS_pos]⟩)
  have hP_fix : P x_star = x_star := sub_eq_zero.mp hxstar_zero
  let γ : ℝ → ℝ × ℝ := globalSolution Vtilde hLip (x_star, B.y₀); let T : ℝ := τ x_star
  obtain ⟨_, hT_ge, _, hret_s, hK2_s, hfirst_s, hl5_s, _⟩ := hD_spec x_star hxstar_mem
  have hT_pos : 0 < T := lt_of_lt_of_le hc_core_pos hT_ge
  have hγ_T : γ T = (x_star, B.y₀) := Prod.ext hP_fix hret_s.2
  have hγ_per : Function.Periodic γ T := fun t ↦ by
    dsimp [γ]; rw [add_comm,
      globalSolution_add]; exact congrArg (globalSolution Vtilde hLip · t) hγ_T
  have hγ_K2 : Set.range γ ⊆ Metric.cthickening (2 * B.δW) K := by
    rintro _ ⟨t, rfl⟩; let n : ℤ := Int.floor (t / T)
    rw [show γ t = γ (t - (n : ℝ) * T) by
      simpa [sub_add_cancel] using hγ_per.int_mul n (t - (n : ℝ) * T)]
    exact hK2_s _ ⟨by have := Int.floor_le (t / T); rw [le_div_iff₀ hT_pos] at this; linarith,
      by have := Int.lt_floor_add_one (t / T); rw [div_lt_iff₀ hT_pos] at this; linarith⟩
  have hγ_min : ∀ s ∈ Ioo 0 T, γ s ≠ γ 0 := fun s hs heq ↦ by
    have h0 : γ 0 = (x_star, B.y₀) := globalSolution_zero _ _ _
    have hx_lt : x_star < xm := (hP_fix ▸ (hP_range x_star hxstar_mem).2).trans B.hx₀.2
    exact hfirst_s s hs (show (γ s).1 ≤ xm ∧ (γ s).2 = B.y₀ from
      ⟨by rw [heq, h0]; exact hx_lt.le, by rw [heq, h0]⟩)
  have hγ_orb : IsPlanarPeriodicOrbit (slowFastField ε f g) T γ := isPlanarPeriodicOrbit_iff.mpr
    ⟨hT_pos, hγ_per, fun t ↦ by
      rw [← hV_eq_B (γ t) (Metric.cthickening_mono (by linarith only [B.hδW_pos]) K
        (hγ_K2 (mem_range_self t)))]
      exact hasDerivAt_globalSolution Vtilde hLip (x_star, B.y₀) t,
      fun hconst ↦ hγ_min (T / 2) ⟨half_pos hT_pos, half_lt_self hT_pos⟩ (hconst (T / 2))⟩
  have hxstar_ch : x_star ∈ Icc xA x_a ∧
      0 < φ x_star - B.y₀ ∧ φ x_star - B.y₀ < channelRadius A ε xm x_star := by
    rw [show globalSolution Vtilde hLip (x_star, B.y₀) (τ x_star) = (x_star, B.y₀) from hγ_T]
      at hl5_s
    have hx_lt : x_star < B.x₀ := hP_fix ▸ (hP_range x_star hxstar_mem).2
    exact ⟨⟨hl5_s.1.1, by dsimp [x_a]; linarith only [hx_lt, hxm0]⟩, hl5_s.2.1, hl5_s.2.2⟩
  obtain ⟨S_star⟩ := h1to5 hxstar_ch.1 hxstar_ch.2.1.le hxstar_ch.2.2 le_rfl
  have hτr_eq : S_star.τ = T := by
    rcases S_star.htimes with ⟨h0c1, hc1c2, hc2m, hmtb, htbC, hCM, hMtt, httA, hAτ⟩
    exact first_return_unique
      (by linarith only [h0c1, hc1c2, hc2m, hmtb, htbC, hCM, hMtt, httA, hAτ]) hT_pos
      ⟨(S_star.hret.1.2.trans B.hx₀.2).le, S_star.hret.2⟩
      (show (γ T).1 ≤ xm ∧ (γ T).2 = B.y₀ from
        ⟨by rw [hγ_T]; exact ((hP_fix ▸ (hP_range x_star hxstar_mem).2).trans B.hx₀.2).le,
         by rw [hγ_T]⟩) S_star.hfirst hfirst_s
  obtain ⟨ψ₁, ψ₂, t₁, t₂, t₃, t₄, hhaus, hψ₁_c1, hψ₂_c1, hψ₁_bds, hψ₂_bds, ht_mono, ht_vals,
    hrem_bd, hleft_g, hright_g⟩ := limitCycle_asymptotics_of_fixedPoint B hW_sub hLip hV_cinf
      hε_pos hT_pos hA_d0 hγ_per hγ_orb hxstar_ch.2.1 S_star hτr_eq
  refine ⟨Vtilde, L, hLip, τ, P, x_star, ψ₁, ψ₂, t₁, t₂, t₃, t₄, hV_cinf, hV_eq_B, hxstar_mem,
    hP_fix, fun x hx ↦ ?_, hγ_orb, hγ_min, hγ_K2, hhaus, hψ₁_c1, hψ₂_c1, hψ₁_bds, hψ₂_bds,
    ht_mono, ht_vals, hrem_bd, hleft_g, hright_g⟩
  refine ⟨⟨(hD_spec x hx).2.1, (hD_spec x hx).2.2.1⟩,
    ⟨by linarith only [(hP_range x hx).1, hδS_pos], by linarith only [(hP_range x hx).2, hδS_pos]⟩,
    Prod.ext rfl (hD_spec x hx).2.2.2.1.2, (hD_spec x hx).2.2.2.2.1, ?_⟩
  simpa only [hP_fix] using lipschitz_Icc_of_hasDerivAt_abs_le hP_cont hP_deriv hx hxstar_mem

end MainTheorem

end PaperLib.ODE
