/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.NonlinearGoursat.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Topology.Compactness.Compact

/-!
# Linear Volterra ODEs with Parameter Dependence in Banach Spaces

This module establishes existence, Grönwall uniqueness, global extension on
open rectangles `I ×ˢ J`, and inductive `C^k` / `C^∞` parameter-and-state
regularity for linear Banach-space Volterra integral equations:
$$
  Y(x, y) = v_0(x) + \int_{l_0}^y \bigl(A(x, s)(Y(x, s)) + B(x, s)\bigr)\,ds.
$$

## Main declarations

* `TauCeti.PDE.exists_linear_volterra_rect`: weighted Banach contraction
  existence on `[a, b] ×ˢ [c, d]` centered at any `l₀ ∈ [c, d]`.
* `TauCeti.PDE.eqOn_linear_volterra_of_gronwall`: Grönwall uniqueness on a vertical fiber.
* `TauCeti.PDE.linear_volterra_global_extension`: global unique extension on `I ×ˢ J` (`I, J` open,
  `J` convex, `l₀ ∈ J`).
* `TauCeti.PDE.contDiffOn_linear_volterra`: inductive `C^k` regularity (`k : ℕ`) of the Volterra
  solution `Y` on `I ×ˢ J` when `A, B` are `C^k` on `I ×ˢ J` and `v₀` is `C^k` on `I`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval NNReal

section LinearVolterra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Grönwall uniqueness for two continuous solutions of a linear Volterra equation on `[c, d]`
anchored at `l₀ ∈ [c, d]`. -/
theorem eqOn_linear_volterra_of_gronwall {c d l₀ : ℝ} (hl₀ : l₀ ∈ Icc c d)
    {A : ℝ → E →L[ℝ] E} {Y₁ Y₂ : ℝ → E}
    (hA : ContinuousOn A (Icc c d))
    (hY₁ : ContinuousOn Y₁ (Icc c d)) (hY₂ : ContinuousOn Y₂ (Icc c d))
    (hdiff : ∀ y ∈ Icc c d,
      Y₁ y - Y₂ y = ∫ s in l₀..y, A s (Y₁ s - Y₂ s)) :
    EqOn Y₁ Y₂ (Icc c d) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  let MA : ℝ := max M 0 + 1
  have hMA : 0 ≤ MA := by dsimp [MA]; positivity
  let φ : ℝ → ℝ := fun y ↦ ‖Y₁ y - Y₂ y‖
  have hφ_c : ContinuousOn φ (Icc c d) := (hY₁.sub hY₂).norm
  have hpos : ∀ y ∈ Icc l₀ d, φ y = 0 := by
    have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral
      (hφ_c.mono (Icc_subset_Icc_left hl₀.1)) hMA (c := 0) fun y hy ↦ by
        have hsub : Icc l₀ y ⊆ Icc c d := Icc_subset_Icc hl₀.1 hy.2
        have hnorm : φ y ≤ ∫ s in l₀..y, ‖A s (Y₁ s - Y₂ s)‖ := by
          dsimp [φ]
          rw [hdiff y (Icc_subset_Icc_left hl₀.1 hy)]
          exact intervalIntegral.norm_integral_le_integral_norm hy.1
        have hint : ∫ s in l₀..y, ‖A s (Y₁ s - Y₂ s)‖ ≤ MA * ∫ s in l₀..y, φ s := by
          have hi1 : IntervalIntegrable (fun s ↦ ‖A s (Y₁ s - Y₂ s)‖) volume l₀ y :=
            ((hA.clm_apply (hY₁.sub hY₂)).norm.mono
              (by rwa [uIcc_of_le hy.1])).intervalIntegrable (μ := volume)
          have hi2 : IntervalIntegrable (fun s ↦ MA * φ s) volume l₀ y :=
            ((hφ_c.mono (by rwa [uIcc_of_le hy.1])).intervalIntegrable (μ := volume)).const_mul MA
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on (μ := volume) hy.1 hi1 hi2 fun s hs ↦ ?_
          have hs' := hsub hs
          exact ((A s).le_opNorm _).trans (mul_le_mul_of_nonneg_right
            ((hM s hs').trans (le_trans (le_max_left _ _) (le_add_of_nonneg_right zero_le_one)))
            (norm_nonneg _))
        linarith
    intro y hy
    exact le_antisymm (by simpa using hgr y hy) (norm_nonneg _)
  have hneg : ∀ y ∈ Icc c l₀, φ y = 0 := by
    let ψ : ℝ → ℝ := fun u ↦ φ (2 * l₀ - u)
    have hS : Continuous (fun u : ℝ ↦ 2 * l₀ - u) := continuous_const.sub continuous_id
    have hmap : ∀ u ∈ Icc l₀ (2 * l₀ - c), 2 * l₀ - u ∈ Icc c d :=
      fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1, hl₀.2]⟩
    have hψ_c : ContinuousOn ψ (Icc l₀ (2 * l₀ - c)) := hφ_c.comp hS.continuousOn hmap
    have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral hψ_c hMA (c := 0) fun u hu ↦ by
      have hu_map : 2 * l₀ - u ∈ Icc c l₀ := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hsub : Icc (2 * l₀ - u) l₀ ⊆ Icc c d := Icc_subset_Icc hu_map.1 hl₀.2
      have hnorm : ψ u ≤ ∫ s in (2 * l₀ - u)..l₀, ‖A s (Y₁ s - Y₂ s)‖ := by
        dsimp [ψ, φ]
        rw [hdiff (2 * l₀ - u) (Icc_subset_Icc_right hl₀.2 hu_map),
          intervalIntegral.integral_symm (2 * l₀ - u) l₀, norm_neg]
        exact intervalIntegral.norm_integral_le_integral_norm hu_map.2
      have hint1 : ∫ s in (2 * l₀ - u)..l₀, ‖A s (Y₁ s - Y₂ s)‖ ≤
          MA * ∫ s in (2 * l₀ - u)..l₀, φ s := by
        have hi1 : IntervalIntegrable (fun s ↦ ‖A s (Y₁ s - Y₂ s)‖) volume (2 * l₀ - u) l₀ :=
          ((hA.clm_apply (hY₁.sub hY₂)).norm.mono
            (by rwa [uIcc_of_le hu_map.2])).intervalIntegrable (μ := volume)
        have hi2 : IntervalIntegrable (fun s ↦ MA * φ s) volume (2 * l₀ - u) l₀ :=
          ((hφ_c.mono (by rwa [uIcc_of_le hu_map.2])).intervalIntegrable
            (μ := volume)).const_mul MA
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (μ := volume) hu_map.2 hi1 hi2 fun s hs ↦ ?_
        have hs' := hsub hs
        exact ((A s).le_opNorm _).trans (mul_le_mul_of_nonneg_right
          ((hM s hs').trans (le_trans (le_max_left _ _) (le_add_of_nonneg_right zero_le_one)))
          (norm_nonneg _))
      have hint2 : (∫ s in (2 * l₀ - u)..l₀, φ s) = ∫ t in l₀..u, ψ t := by
        have hchg := intervalIntegral.integral_comp_sub_left φ (2 * l₀) (a := l₀) (b := u)
        simp only [show 2 * l₀ - l₀ = l₀ by ring] at hchg
        exact hchg.symm
      rw [← hint2]
      calc ψ u ≤ ∫ s in (2 * l₀ - u)..l₀, ‖A s (Y₁ s - Y₂ s)‖ := hnorm
        _ ≤ MA * ∫ s in (2 * l₀ - u)..l₀, φ s := hint1
        _ = 0 + MA * ∫ s in (2 * l₀ - u)..l₀, φ s := by ring
    intro y hy
    have hu : 2 * l₀ - y ∈ Icc l₀ (2 * l₀ - c) := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have h0 := hgr (2 * l₀ - y) hu
    simp only [ψ, show 2 * l₀ - (2 * l₀ - y) = y by ring, zero_mul] at h0
    exact le_antisymm h0 (norm_nonneg _)
  intro y hy
  rcases le_total y l₀ with hyl | hly
  · exact sub_eq_zero.mp (norm_eq_zero.mp (hneg y ⟨hy.1, hyl⟩))
  · exact sub_eq_zero.mp (norm_eq_zero.mp (hpos y ⟨hly, hy.2⟩))

section CompleteSpaceVolterra

variable [CompleteSpace E]

private lemma exists_linear_volterra_pos {a b l₀ d : ℝ} (hl₀d : l₀ ≤ d)
    {A : ℝ × ℝ → E →L[ℝ] E} {B : ℝ × ℝ → E} {v₀ : ℝ → E}
    (hA : ContinuousOn A (Icc a b ×ˢ Icc l₀ d))
    (hB : ContinuousOn B (Icc a b ×ˢ Icc l₀ d))
    (hv₀ : ContinuousOn v₀ (Icc a b)) :
    ∃ Y : ℝ × ℝ → E, ContinuousOn Y (Icc a b ×ˢ Icc l₀ d) ∧
      ∀ p ∈ Icc a b ×ˢ Icc l₀ d,
        Y p = v₀ p.1 + ∫ s in l₀..p.2, (A (p.1, s) (Y (p.1, s)) + B (p.1, s)) := by
  classical
  let R := Icc a b ×ˢ Icc l₀ d
  have hR_comp : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have : CompactSpace R := isCompact_iff_compactSpace.mp hR_comp
  obtain ⟨M, hM⟩ := hR_comp.exists_bound_of_continuousOn hA
  let MA : ℝ := max M 0 + 1
  have hMA : 0 < MA := by dsimp [MA]; positivity
  let lam : ℝ := 3 * MA
  have hlam : 0 < lam := by dsimp [lam]; linarith
  have hA_bd : ∀ p ∈ R, ‖A p‖ ≤ MA := fun p hp ↦
    (hM p hp).trans (le_trans (le_max_left _ _) (le_add_of_nonneg_right zero_le_one))
  let extR (W : C(R, E)) (p : ℝ × ℝ) : E := if hp : p ∈ R then W ⟨p, hp⟩ else 0
  have hext : ∀ W : C(R, E), ContinuousOn (extR W) R := fun W ↦ by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : R.domRestrict (extR W) = fun q : R ↦ W q := by funext q; simp [extR, q.2]
    rw [heq]; exact W.continuous
  have hl₀_mem : l₀ ∈ Icc l₀ d := ⟨le_rfl, hl₀d⟩
  let TW (W : C(R, E)) (p : ℝ × ℝ) : E :=
    Real.exp (-lam * (p.2 - l₀)) •
      (v₀ p.1 + ∫ s in l₀..p.2, (A (p.1, s) (Real.exp (lam * (s - l₀)) • extR W (p.1, s)) +
        B (p.1, s)))
  have hTW_cont : ∀ W : C(R, E), ContinuousOn (TW W) R := fun W ↦ by
    have hint_g : ContinuousOn (fun p : ℝ × ℝ ↦
        A p (Real.exp (lam * (p.2 - l₀)) • extR W p) + B p) R :=
      (hA.clm_apply (((by fun_prop : Continuous fun p : ℝ × ℝ ↦
        Real.exp (lam * (p.2 - l₀))).continuousOn).smul (hext W))).add hB
    have hint := continuousOn_verticalIntegral_rect_banach hl₀_mem hint_g
    exact ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
      Real.exp (-lam * (p.2 - l₀))).continuousOn).smul
      ((hv₀.comp (continuous_fst.continuousOn (s := R)) (fun _ hp ↦ hp.1)).add hint)
  let T : C(R, E) → C(R, E) := fun W ↦
    ⟨fun q ↦ TW W q.1, (hTW_cont W).comp_continuous continuous_subtype_val fun q ↦ q.2⟩
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun W₁ W₂ ↦ ?_⟩
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, ContinuousMap.dist_le (by positivity)]
    intro q
    have hqR : q.1 ∈ R := q.2
    have hsub : Icc l₀ q.1.2 ⊆ Icc l₀ d := Icc_subset_Icc_right hqR.2.2
    have hi : ∀ W : C(R, E), IntervalIntegrable (fun s ↦
        A (q.1.1, s) (Real.exp (lam * (s - l₀)) • extR W (q.1.1, s)) + B (q.1.1, s))
        volume l₀ q.1.2 := fun W ↦ by
      have hc : ContinuousOn (fun p : ℝ × ℝ ↦
          A p (Real.exp (lam * (p.2 - l₀)) • extR W p) + B p) R :=
        (hA.clm_apply (((by fun_prop : Continuous fun p : ℝ × ℝ ↦
          Real.exp (lam * (p.2 - l₀))).continuousOn).smul (hext W))).add hB
      exact (uIcc_of_le hqR.2.1 ▸ hc.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs ↦ ⟨hqR.1, hsub hs⟩).intervalIntegrable (μ := volume)
    have hdiff : TW W₁ q.1 - TW W₂ q.1 =
        Real.exp (-lam * (q.1.2 - l₀)) • ∫ s in l₀..q.1.2,
          A (q.1.1, s) (Real.exp (lam * (s - l₀)) • (extR W₁ (q.1.1, s) - extR W₂ (q.1.1, s))) := by
      dsimp only [TW]
      rw [← smul_sub, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hi W₁) (hi W₂)]
      congr 1
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [add_sub_add_right_eq_sub, ← map_sub, ← smul_sub]
    rw [dist_eq_norm]
    change ‖TW W₁ q.1 - TW W₂ q.1‖ ≤ 1 / 2 * dist W₁ W₂
    rw [hdiff, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hbound : IntervalIntegrable (fun s ↦
        (MA * dist W₁ W₂) * Real.exp (lam * (s - l₀))) volume l₀ q.1.2 :=
      ((by fun_prop : Continuous fun s ↦
        (MA * dist W₁ W₂) * Real.exp (lam * (s - l₀))).intervalIntegrable (μ := volume) _ _)
    have hint_n : IntervalIntegrable (fun s ↦
        ‖A (q.1.1, s) (Real.exp (lam * (s - l₀)) •
          (extR W₁ (q.1.1, s) - extR W₂ (q.1.1, s)))‖) volume l₀ q.1.2 := by
      have hc : ContinuousOn (fun p : ℝ × ℝ ↦
          ‖A p (Real.exp (lam * (p.2 - l₀)) • (extR W₁ p - extR W₂ p))‖) R :=
        (hA.clm_apply (((by fun_prop : Continuous fun p : ℝ × ℝ ↦
          Real.exp (lam * (p.2 - l₀))).continuousOn).smul ((hext W₁).sub (hext W₂)))).norm
      exact (uIcc_of_le hqR.2.1 ▸ hc.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs ↦ ⟨hqR.1, hsub hs⟩).intervalIntegrable (μ := volume)
    have hnorm_le : ‖∫ s in l₀..q.1.2,
        A (q.1.1, s) (Real.exp (lam * (s - l₀)) • (extR W₁ (q.1.1, s) - extR W₂ (q.1.1, s)))‖ ≤
        (MA * dist W₁ W₂) * ∫ s in l₀..q.1.2, Real.exp (lam * (s - l₀)) := by
      calc ‖∫ s in l₀..q.1.2,
              A (q.1.1, s) (Real.exp (lam * (s - l₀)) •
                (extR W₁ (q.1.1, s) - extR W₂ (q.1.1, s)))‖
          ≤ ∫ s in l₀..q.1.2, ‖A (q.1.1, s) (Real.exp (lam * (s - l₀)) •
              (extR W₁ (q.1.1, s) - extR W₂ (q.1.1, s)))‖ :=
            intervalIntegral.norm_integral_le_integral_norm hqR.2.1
        _ ≤ ∫ s in l₀..q.1.2, (MA * dist W₁ W₂) * Real.exp (lam * (s - l₀)) := by
            refine intervalIntegral.integral_mono_on (μ := volume) hqR.2.1
              hint_n hbound fun s hs ↦ ?_
            have hsR : (q.1.1, s) ∈ R := ⟨hqR.1, hsub hs⟩
            have hW_le : ‖extR W₁ (q.1.1, s) - extR W₂ (q.1.1, s)‖ ≤ dist W₁ W₂ := by
              have h1 : extR W₁ (q.1.1, s) = W₁ ⟨(q.1.1, s), hsR⟩ := dite_eq_left hsR
              have h2 : extR W₂ (q.1.1, s) = W₂ ⟨(q.1.1, s), hsR⟩ := dite_eq_left hsR
              rw [h1, h2, ← dist_eq_norm]
              exact ContinuousMap.dist_apply_le_dist (f := W₁) (g := W₂) ⟨(q.1.1, s), hsR⟩
            calc ‖A (q.1.1, s) (Real.exp (lam * (s - l₀)) •
                    (extR W₁ (q.1.1, s) - extR W₂ (q.1.1, s)))‖
                ≤ ‖A (q.1.1, s)‖ * ‖Real.exp (lam * (s - l₀)) •
                    (extR W₁ (q.1.1, s) - extR W₂ (q.1.1, s))‖ :=
                  (A (q.1.1, s)).le_opNorm _
              _ = ‖A (q.1.1, s)‖ * (Real.exp (lam * (s - l₀)) *
                    ‖extR W₁ (q.1.1, s) - extR W₂ (q.1.1, s)‖) := by
                  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
              _ ≤ MA * (Real.exp (lam * (s - l₀)) * dist W₁ W₂) := by
                  gcongr; exact hA_bd _ hsR
              _ = (MA * dist W₁ W₂) * Real.exp (lam * (s - l₀)) := by ring
        _ = (MA * dist W₁ W₂) * ∫ s in l₀..q.1.2, Real.exp (lam * (s - l₀)) :=
            intervalIntegral.integral_const_mul _ _
    have hint_exp : ∫ s in l₀..q.1.2, Real.exp (lam * (s - l₀)) ≤
        Real.exp (lam * (q.1.2 - l₀)) / lam := by
      have hconst : ∀ s : ℝ,
          Real.exp (lam * (s - l₀)) = Real.exp (-lam * l₀) * Real.exp (lam * s) :=
        fun s ↦ by rw [← Real.exp_add]; congr 1; ring
      simp_rw [hconst, intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_comp_mul_left (fun r ↦ Real.exp r) hlam.ne', integral_exp]
      simp only [smul_eq_mul]
      have hle_e : Real.exp (lam * q.1.2) - Real.exp (lam * l₀) ≤ Real.exp (lam * q.1.2) := by
        linarith [Real.exp_pos (lam * l₀)]
      have hdiv : (Real.exp (lam * q.1.2) - Real.exp (lam * l₀)) / lam ≤
          Real.exp (lam * q.1.2) / lam := div_le_div_of_nonneg_right hle_e hlam.le
      rw [inv_mul_eq_div]
      exact (mul_le_mul_of_nonneg_left hdiv (Real.exp_pos _).le).trans_eq (by
        rw [mul_div_assoc', ← Real.exp_add,
          show -lam * l₀ + lam * q.1.2 = lam * (q.1.2 - l₀) by ring])
    calc Real.exp (-lam * (q.1.2 - l₀)) * ‖∫ s in l₀..q.1.2,
            A (q.1.1, s) (Real.exp (lam * (s - l₀)) • (extR W₁ (q.1.1, s) - extR W₂ (q.1.1, s)))‖
        ≤ Real.exp (-lam * (q.1.2 - l₀)) *
            ((MA * dist W₁ W₂) * (Real.exp (lam * (q.1.2 - l₀)) / lam)) := by
          gcongr; exact hnorm_le.trans (mul_le_mul_of_nonneg_left hint_exp (by positivity))
      _ = (MA / lam) * dist W₁ W₂ *
            (Real.exp (-lam * (q.1.2 - l₀)) * Real.exp (lam * (q.1.2 - l₀))) := by ring
      _ = (MA / lam) * dist W₁ W₂ := by
          rw [← Real.exp_add, show -lam * (q.1.2 - l₀) + lam * (q.1.2 - l₀) = 0 by ring,
            Real.exp_zero, mul_one]
      _ ≤ (1 / 2) * dist W₁ W₂ := by
          have hMA_lam : MA / lam ≤ 1 / 2 := by rw [div_le_iff₀ hlam]; dsimp [lam]; linarith
          exact mul_le_mul_of_nonneg_right hMA_lam dist_nonneg
  have : Nonempty C(R, E) := ⟨ContinuousMap.const R 0⟩
  let Wstar : C(R, E) := ContractingWith.fixedPoint T hcontr
  have hfix : T Wstar = Wstar := ContractingWith.fixedPoint_isFixedPt hcontr
  let Y : ℝ × ℝ → E := fun p ↦ Real.exp (lam * (p.2 - l₀)) • extR Wstar p
  refine ⟨Y, ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
    Real.exp (lam * (p.2 - l₀))).continuousOn).smul (hext Wstar), fun p hp ↦ ?_⟩
  have hpt : TW Wstar p = extR Wstar p := by
    have h1 := DFunLike.congr_fun hfix ⟨p, hp⟩
    dsimp [T] at h1
    change TW Wstar p = Wstar ⟨p, hp⟩ at h1
    have h2 : extR Wstar p = Wstar ⟨p, hp⟩ := dite_eq_left hp
    exact h1.trans h2.symm
  dsimp only [Y]
  rw [← hpt]
  dsimp only [TW]
  rw [smul_smul, ← Real.exp_add, show lam * (p.2 - l₀) + -lam * (p.2 - l₀) = 0 by ring,
    Real.exp_zero, one_smul]

/-- Existence of a continuous solution on `[a, b] ×ˢ [c, d]` to the linear Volterra equation
with initial condition `Y (x, l₀) = v₀ x` at any `l₀ ∈ [c, d]`. -/
theorem exists_linear_volterra_rect {a b c d l₀ : ℝ} (hl₀ : l₀ ∈ Icc c d)
    {A : ℝ × ℝ → E →L[ℝ] E} {B : ℝ × ℝ → E} {v₀ : ℝ → E}
    (hA : ContinuousOn A (Icc a b ×ˢ Icc c d))
    (hB : ContinuousOn B (Icc a b ×ˢ Icc c d))
    (hv₀ : ContinuousOn v₀ (Icc a b)) :
    ∃ Y : ℝ × ℝ → E, ContinuousOn Y (Icc a b ×ˢ Icc c d) ∧
      ∀ p ∈ Icc a b ×ˢ Icc c d,
        Y p = v₀ p.1 + ∫ s in l₀..p.2, (A (p.1, s) (Y (p.1, s)) + B (p.1, s)) := by
  have hpos := exists_linear_volterra_pos hl₀.2
    (hA.mono (Set.prod_mono Subset.rfl (Icc_subset_Icc_left hl₀.1)))
    (hB.mono (Set.prod_mono Subset.rfl (Icc_subset_Icc_left hl₀.1))) hv₀
  obtain ⟨Yp, hYp_c, hYp_eq⟩ := hpos
  let S_neg : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, 2 * l₀ - q.2)
  have hS_map : ∀ q ∈ Icc a b ×ˢ Icc l₀ (2 * l₀ - c), S_neg q ∈ Icc a b ×ˢ Icc c d :=
    fun q hq ↦ ⟨hq.1, ⟨by linarith [hq.2.2], by linarith [hq.2.1, hl₀.2]⟩⟩
  have hS_cont : Continuous S_neg := continuous_fst.prodMk (continuous_const.sub continuous_snd)
  have hneg' := exists_linear_volterra_pos (by linarith [hl₀.1] : l₀ ≤ 2 * l₀ - c)
    ((ContinuousOn.neg (hA.comp hS_cont.continuousOn hS_map)).mono (fun q hq ↦ hq))
    ((ContinuousOn.neg (hB.comp hS_cont.continuousOn hS_map)).mono (fun q hq ↦ hq)) hv₀
  obtain ⟨Yn, hYn_c, hYn_eq⟩ := hneg'
  classical
  let Y : ℝ × ℝ → E := fun p ↦ if l₀ ≤ p.2 then Yp p else Yn (p.1, 2 * l₀ - p.2)
  have hYn_glued : ContinuousOn (fun p : ℝ × ℝ ↦ Yn (p.1, 2 * l₀ - p.2)) (Icc a b ×ˢ Icc c l₀) :=
    hYn_c.comp hS_cont.continuousOn fun q hq ↦
      ⟨hq.1, ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩⟩
  have hY_cont : ContinuousOn Y (Icc a b ×ˢ Icc c d) := by
    have hcl1 : ContinuousOn Y (Icc a b ×ˢ Icc l₀ d) :=
      hYp_c.congr fun p hp ↦ by simp [Y, hp.2.1]
    have hcl2 : ContinuousOn Y (Icc a b ×ˢ Icc c l₀) := by
      refine hYn_glued.congr fun p hp ↦ ?_
      by_cases hl : l₀ ≤ p.2
      · have hpeq : p.2 = l₀ := le_antisymm hp.2.2 hl
        have hp1 : (p.1, l₀) ∈ Icc a b ×ˢ Icc l₀ d := ⟨hp.1, ⟨le_rfl, hl₀.2⟩⟩
        have hp2 : (p.1, l₀) ∈ Icc a b ×ˢ Icc l₀ (2 * l₀ - c) :=
          ⟨hp.1, ⟨le_rfl, by linarith [hl₀.1]⟩⟩
        have he1 : Yp (p.1, l₀) = v₀ p.1 := by simpa using hYp_eq (p.1, l₀) hp1
        have he2 : Yn (p.1, l₀) = v₀ p.1 := by simpa using hYn_eq (p.1, l₀) hp2
        have hpeq' : p = (p.1, l₀) := Prod.ext rfl hpeq
        rw [hpeq']
        simp only [Y, le_refl, ↓reduceIte, show 2 * l₀ - l₀ = l₀ by ring, he1, he2]
      · simp [Y, hl]
    have hunion : Icc a b ×ˢ Icc c d = (Icc a b ×ˢ Icc c l₀) ∪ (Icc a b ×ˢ Icc l₀ d) := by
      ext p; simp only [mem_prod, mem_Icc, mem_union]
      constructor
      · rintro ⟨hx, hy1, hy2⟩
        rcases le_total p.2 l₀ with h | h
        · left; exact ⟨hx, hy1, h⟩
        · right; exact ⟨hx, h, hy2⟩
      · rintro (⟨hx, hy1, hy2⟩ | ⟨hx, hy1, hy2⟩)
        · exact ⟨hx, hy1, hy2.trans hl₀.2⟩
        · exact ⟨hx, hl₀.1.trans hy1, hy2⟩
    rw [hunion, continuousOn_union_iff_of_isClosed (isClosed_Icc.prod isClosed_Icc)
      (isClosed_Icc.prod isClosed_Icc)]
    exact ⟨hcl2, hcl1⟩
  refine ⟨Y, hY_cont, fun p hp ↦ ?_⟩
  by_cases hl : l₀ ≤ p.2
  · have hp' : p ∈ Icc a b ×ˢ Icc l₀ d := ⟨hp.1, ⟨hl, hp.2.2⟩⟩
    have hYp_p := hYp_eq p hp'
    have heq_s : ∀ s ∈ uIcc l₀ p.2, Y (p.1, s) = Yp (p.1, s) := fun s hs ↦ by
      rw [uIcc_of_le hl] at hs
      simp [Y, hs.1]
    change Y p = _
    simp only [Y, hl, ↓reduceIte]
    rw [hYp_p]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    change A (p.1, s) (Yp (p.1, s)) + B (p.1, s) = A (p.1, s) (Y (p.1, s)) + B (p.1, s)
    rw [heq_s s hs]
  · have hp_lt : p.2 ≤ l₀ := le_of_not_ge hl
    have hq_mem : (p.1, 2 * l₀ - p.2) ∈ Icc a b ×ˢ Icc l₀ (2 * l₀ - c) :=
      ⟨hp.1, ⟨by linarith, by linarith [hp.2.1]⟩⟩
    have hYn_p := hYn_eq (p.1, 2 * l₀ - p.2) hq_mem
    have hYp_l0 : Yp (p.1, l₀) = v₀ p.1 := by
      simpa using hYp_eq (p.1, l₀) ⟨hp.1, ⟨le_rfl, hl₀.2⟩⟩
    have hYn_l0 : Yn (p.1, l₀) = v₀ p.1 := by
      simpa using hYn_eq (p.1, l₀) ⟨hp.1, ⟨le_rfl, by linarith [hl₀.1]⟩⟩
    have heq_s : ∀ s ∈ uIcc l₀ (2 * l₀ - p.2),
        ((-A ∘ S_neg) (p.1, s)) (Yn (p.1, s)) + (-B ∘ S_neg) (p.1, s) =
          -(A (p.1, 2 * l₀ - s) (Y (p.1, 2 * l₀ - s)) + B (p.1, 2 * l₀ - s)) := by
      intro s hs
      rw [uIcc_of_le (by linarith : l₀ ≤ 2 * l₀ - p.2)] at hs
      have hYs : Y (p.1, 2 * l₀ - s) = Yn (p.1, s) := by
        by_cases hls : l₀ ≤ 2 * l₀ - s
        · have heq_sl : s = l₀ := by linarith [hs.1]
          rw [heq_sl, show 2 * l₀ - l₀ = l₀ by ring]
          simp only [Y, le_refl, ↓reduceIte, hYp_l0, hYn_l0]
        · simp [Y, hls, show 2 * l₀ - (2 * l₀ - s) = s by ring]
      change (-A (p.1, 2 * l₀ - s)) (Yn (p.1, s)) + (-B (p.1, 2 * l₀ - s)) = _
      rw [hYs, neg_apply, neg_add_rev]; abel
    have hint_sub : (∫ s in l₀..(2 * l₀ - p.2),
        (-(A (p.1, 2 * l₀ - s) (Y (p.1, 2 * l₀ - s)) + B (p.1, 2 * l₀ - s)))) =
        ∫ u in l₀..p.2, (A (p.1, u) (Y (p.1, u)) + B (p.1, u)) := by
      have hchg := intervalIntegral.integral_comp_sub_left
        (fun u ↦ A (p.1, u) (Y (p.1, u)) + B (p.1, u)) (2 * l₀) (a := l₀) (b := 2 * l₀ - p.2)
      simp only [show 2 * l₀ - l₀ = l₀ by ring, show 2 * l₀ - (2 * l₀ - p.2) = p.2 by ring] at hchg
      rw [intervalIntegral.integral_neg, hchg, intervalIntegral.integral_symm p.2 l₀]
    change Y p = _
    simp only [Y, hl, ↓reduceIte]
    rw [hYn_p]
    dsimp only
    rw [intervalIntegral.integral_congr heq_s, hint_sub]

/-- Global existence and continuity of the linear Volterra solution on an open rectangle `I ×ˢ J`
when `I, J` are open and `J` is convex with `l₀ ∈ J`. -/
theorem linear_volterra_global_extension {I J : Set ℝ}
    (hI : IsOpen I) (hJ : IsOpen J) (hJc : Convex ℝ J)
    {l₀ : ℝ} (hl₀ : l₀ ∈ J) {A : ℝ × ℝ → E →L[ℝ] E} {B : ℝ × ℝ → E} {v₀ : ℝ → E}
    (hA : ContinuousOn A (I ×ˢ J)) (hB : ContinuousOn B (I ×ˢ J)) (hv₀ : ContinuousOn v₀ I) :
    ∃ Y : ℝ × ℝ → E, ContinuousOn Y (I ×ˢ J) ∧
      ∀ p ∈ I ×ˢ J, Y p = v₀ p.1 + ∫ s in l₀..p.2, (A (p.1, s) (Y (p.1, s)) + B (p.1, s)) := by
  classical
  have hrect_sol : ∀ p ∈ I ×ˢ J, ∃ Y_loc : ℝ × ℝ → E,
      ContinuousOn Y_loc (Icc p.1 p.1 ×ˢ Icc (min l₀ p.2) (max l₀ p.2)) ∧
      ∀ q ∈ Icc p.1 p.1 ×ˢ Icc (min l₀ p.2) (max l₀ p.2),
        Y_loc q = v₀ q.1 + ∫ s in l₀..q.2, (A (q.1, s) (Y_loc (q.1, s)) + B (q.1, s)) := by
    intro p hp
    have hsub : Icc p.1 p.1 ×ˢ Icc (min l₀ p.2) (max l₀ p.2) ⊆ I ×ˢ J := fun q hq ↦
      ⟨(le_antisymm hq.1.2 hq.1.1) ▸ hp.1,
        hJc.ordConnected.out (min_rec' (· ∈ J) hl₀ hp.2) (max_rec' (· ∈ J) hl₀ hp.2) hq.2⟩
    exact exists_linear_volterra_rect ⟨min_le_left _ _, le_max_left _ _⟩
      (hA.mono hsub) (hB.mono hsub) (hv₀.mono (fun x hx ↦ (le_antisymm hx.2 hx.1) ▸ hp.1))
  let Y : ℝ × ℝ → E := fun p ↦
    if hp : p ∈ I ×ˢ J then (Classical.choose (hrect_sol p hp)) p else 0
  have hY_agrees : ∀ (a b c d : ℝ), Icc a b ⊆ I → l₀ ∈ Icc c d → Icc c d ⊆ J →
      ∃ Y_R : ℝ × ℝ → E, ContinuousOn Y_R (Icc a b ×ˢ Icc c d) ∧
        EqOn Y Y_R (Icc a b ×ˢ Icc c d) ∧
        ∀ p ∈ Icc a b ×ˢ Icc c d,
          Y_R p = v₀ p.1 + ∫ s in l₀..p.2, (A (p.1, s) (Y_R (p.1, s)) + B (p.1, s)) := by
    intro a b c d hIsub hl₀cd hJsub
    obtain ⟨Y_R, hYR_c, hYR_eq⟩ := exists_linear_volterra_rect hl₀cd
      (hA.mono (Set.prod_mono hIsub hJsub)) (hB.mono (Set.prod_mono hIsub hJsub)) (hv₀.mono hIsub)
    refine ⟨Y_R, hYR_c, fun p hp ↦ ?_, hYR_eq⟩
    have hpIJ : p ∈ I ×ˢ J := ⟨hIsub hp.1, hJsub hp.2⟩
    let Y_loc := Classical.choose (hrect_sol p hpIJ)
    obtain ⟨hYloc_c, hYloc_eq⟩ := Classical.choose_spec (hrect_sol p hpIJ)
    have hsub_seg : Icc (min l₀ p.2) (max l₀ p.2) ⊆ Icc c d :=
      (convex_Icc c d).ordConnected.out (min_rec' (· ∈ Icc c d) hl₀cd hp.2)
        (max_rec' (· ∈ Icc c d) hl₀cd hp.2)
    have huniq := eqOn_linear_volterra_of_gronwall ⟨min_le_left _ _, le_max_left _ _⟩
      (A := fun s ↦ A (p.1, s)) (Y₁ := fun y ↦ Y_loc (p.1, y)) (Y₂ := fun y ↦ Y_R (p.1, y))
      (hA.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦
        ⟨hIsub hp.1, hJsub (hsub_seg hs)⟩)
      (hYloc_c.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs ↦ ⟨⟨le_rfl, le_rfl⟩, hs⟩)
      (hYR_c.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs ↦ ⟨hp.1, hsub_seg hs⟩)
      fun y hy ↦ by
        have h1 : Y_loc (p.1, y) =
            v₀ p.1 + ∫ s in l₀..y, (A (p.1, s) (Y_loc (p.1, s)) + B (p.1, s)) :=
          hYloc_eq (p.1, y) ⟨⟨le_rfl, le_rfl⟩, hy⟩
        have h2 : Y_R (p.1, y) =
            v₀ p.1 + ∫ s in l₀..y, (A (p.1, s) (Y_R (p.1, s)) + B (p.1, s)) :=
          hYR_eq (p.1, y) ⟨hp.1, hsub_seg hy⟩
        have hi1 : IntervalIntegrable
            (fun s ↦ A (p.1, s) (Y_loc (p.1, s)) + B (p.1, s)) volume l₀ y := by
          have hc : ContinuousOn (fun s ↦ A (p.1, s) (Y_loc (p.1, s)) + B (p.1, s))
              (Icc (min l₀ p.2) (max l₀ p.2)) :=
            ((hA.comp (continuous_const.prodMk continuous_id).continuousOn
              fun s hs ↦ ⟨hIsub hp.1, hJsub (hsub_seg hs)⟩).clm_apply
              (hYloc_c.comp (continuous_const.prodMk continuous_id).continuousOn
                fun s hs ↦ ⟨⟨le_rfl, le_rfl⟩, hs⟩)).add
              (hB.comp (continuous_const.prodMk continuous_id).continuousOn
                fun s hs ↦ ⟨hIsub hp.1, hJsub (hsub_seg hs)⟩)
          exact (hc.mono ((convex_Icc _ _).ordConnected.uIcc_subset
            ⟨min_le_left _ _, le_max_left _ _⟩ hy)).intervalIntegrable (μ := volume)
        have hi2 : IntervalIntegrable
            (fun s ↦ A (p.1, s) (Y_R (p.1, s)) + B (p.1, s)) volume l₀ y := by
          have hc : ContinuousOn (fun s ↦ A (p.1, s) (Y_R (p.1, s)) + B (p.1, s)) (Icc c d) :=
            ((hA.comp (continuous_const.prodMk continuous_id).continuousOn
              fun s hs ↦ ⟨hIsub hp.1, hJsub hs⟩).clm_apply
              (hYR_c.comp (continuous_const.prodMk continuous_id).continuousOn
                fun s hs ↦ ⟨hp.1, hs⟩)).add
              (hB.comp (continuous_const.prodMk continuous_id).continuousOn
                fun s hs ↦ ⟨hIsub hp.1, hJsub hs⟩)
          exact (hc.mono ((convex_Icc c d).ordConnected.uIcc_subset
            hl₀cd (hsub_seg hy))).intervalIntegrable (μ := volume)
        rw [h1, h2, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi1 hi2]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [add_sub_add_right_eq_sub, ← map_sub]
    have hp_seg : p.2 ∈ Icc (min l₀ p.2) (max l₀ p.2) := ⟨min_le_right _ _, le_max_right _ _⟩
    change (if hp' : p ∈ I ×ˢ J then (Classical.choose (hrect_sol p hp')) p else 0) = Y_R p
    rw [dite_eq_left hpIJ]
    exact huniq hp_seg
  refine ⟨Y, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨ε, hε, hIball⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds hp.1)
    obtain ⟨η, hη, hJball⟩ := Metric.mem_nhds_iff.mp (hJ.mem_nhds hp.2)
    let a := p.1 - ε / 2; let b := p.1 + ε / 2
    let c := min l₀ (p.2 - η / 2); let d := max l₀ (p.2 + η / 2)
    have hIsub : Icc a b ⊆ I := fun x hx ↦ hIball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; dsimp [a, b] at hx
      constructor <;> linarith [hx.1, hx.2, hε])
    have hJsub : Icc c d ⊆ J := hJc.ordConnected.out
      (min_rec' (· ∈ J) hl₀ (hJball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hη])))
      (max_rec' (· ∈ J) hl₀ (hJball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hη])))
    obtain ⟨Y_R, hYR_c, hY_eq, _⟩ := hY_agrees a b c d hIsub
      ⟨min_le_left _ _, le_max_left _ _⟩ hJsub
    have hp_oo : p ∈ Ioo a b ×ˢ Ioo c d :=
      ⟨⟨by dsimp [a]; linarith [hε], by dsimp [b]; linarith [hε]⟩,
        ⟨lt_of_le_of_lt (min_le_right _ _) (by linarith [hη]),
         lt_of_lt_of_le (by linarith [hη]) (le_max_right _ _)⟩⟩
    have hcont_at : ContinuousAt Y_R p := hYR_c.continuousAt (Filter.mem_of_superset
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp_oo)
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
    have hev : Y =ᶠ[𝓝 p] Y_R := Filter.eventuallyEq_of_mem
      (Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp_oo)
        (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)) hY_eq
    exact (hcont_at.congr hev.symm).continuousWithinAt
  · obtain ⟨Y_R, _, hY_eq, hYR_eq⟩ := hY_agrees p.1 p.1 (min l₀ p.2) (max l₀ p.2)
      (fun x hx ↦ (le_antisymm hx.2 hx.1) ▸ hp.1) ⟨min_le_left _ _, le_max_left _ _⟩
      (hJc.ordConnected.out (min_rec' (· ∈ J) hl₀ hp.2) (max_rec' (· ∈ J) hl₀ hp.2))
    have hp_mem : p ∈ Icc p.1 p.1 ×ˢ Icc (min l₀ p.2) (max l₀ p.2) :=
      ⟨⟨le_rfl, le_rfl⟩, ⟨min_le_right _ _, le_max_right _ _⟩⟩
    rw [hY_eq hp_mem, hYR_eq p hp_mem]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs_mem : (p.1, s) ∈ Icc p.1 p.1 ×ˢ Icc (min l₀ p.2) (max l₀ p.2) :=
      ⟨⟨le_rfl, le_rfl⟩, (convex_Icc _ _).ordConnected.uIcc_subset
        ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩ hs⟩
    rw [hY_eq hs_mem]

/-- Signed Grönwall inequality around an interior or endpoint base `l₀ ∈ [c, d]`:
if `φ ≥ 0` (continuous on `[c, d]`) satisfies `φ s ≤ C₀ + MA * ∫ τ in l₀..s, φ τ` on `[l₀, d]`
and `φ s ≤ C₀ + MA * ∫ τ in s..l₀, φ τ` on `[c, l₀]`, then `φ s ≤ C₀ * exp (MA * |s - l₀|)`
everywhere on `[c, d]`. -/
theorem linear_volterra_gronwall_signed {c d l₀ MA C₀ : ℝ} (hl₀ : l₀ ∈ Icc c d)
    (hMA : 0 ≤ MA) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc c d))
    (hle_pos : ∀ s ∈ Icc l₀ d, φ s ≤ C₀ + MA * ∫ τ in l₀..s, φ τ)
    (hle_neg : ∀ s ∈ Icc c l₀, φ s ≤ C₀ + MA * ∫ τ in s..l₀, φ τ) :
    ∀ s ∈ Icc c d, φ s ≤ C₀ * Real.exp (MA * |s - l₀|) := by
  have hpos : ∀ s ∈ Icc l₀ d, φ s ≤ C₀ * Real.exp (MA * (s - l₀)) :=
    TauCeti.le_mul_exp_of_le_add_mul_integral (hφ.mono (Icc_subset_Icc_left hl₀.1)) hMA hle_pos
  have hneg : ∀ s ∈ Icc c l₀, φ s ≤ C₀ * Real.exp (MA * (l₀ - s)) := by
    let ψ : ℝ → ℝ := fun u ↦ φ (2 * l₀ - u)
    have hS : Continuous (fun u : ℝ ↦ 2 * l₀ - u) := continuous_const.sub continuous_id
    have hmap : ∀ u ∈ Icc l₀ (2 * l₀ - c), 2 * l₀ - u ∈ Icc c d :=
      fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1, hl₀.2]⟩
    have hψ_c : ContinuousOn ψ (Icc l₀ (2 * l₀ - c)) := hφ.comp hS.continuousOn hmap
    have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral hψ_c hMA (c := C₀) fun u hu ↦ by
      have hs : 2 * l₀ - u ∈ Icc c l₀ := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hsub := hle_neg (2 * l₀ - u) hs
      have hchg := intervalIntegral.integral_comp_sub_left φ (2 * l₀) (a := l₀) (b := u)
      simp only [show 2 * l₀ - l₀ = l₀ by ring] at hchg
      change φ (2 * l₀ - u) ≤ C₀ + MA * ∫ (τ : ℝ) in 2 * l₀ - u..l₀, φ τ at hsub
      change φ (2 * l₀ - u) ≤ C₀ + MA * ∫ (s : ℝ) in l₀..u, φ (2 * l₀ - s)
      rw [hchg]
      exact hsub
    intro s hs
    have hu : 2 * l₀ - s ∈ Icc l₀ (2 * l₀ - c) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h0 := hgr (2 * l₀ - s) hu
    simp only [ψ, show 2 * l₀ - (2 * l₀ - s) = s by ring,
      show 2 * l₀ - s - l₀ = l₀ - s by ring] at h0
    exact h0
  intro s hs
  rcases le_total s l₀ with hsl | hls
  · rw [abs_of_nonpos (sub_nonpos.mpr hsl), neg_sub]
    exact hneg s ⟨hs.1, hsl⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hls)]
    exact hpos s ⟨hls, hs.2⟩

omit [CompleteSpace E] in
private lemma continuousOn_linear_volterra_rem_integrand {U : Set ℝ} {h : ℝ}
    {A_rh A_r Ax_r : ℝ → E →L[ℝ] E} {B_rh B_r Bx_r Y_rh Y_r Yx_r : ℝ → E}
    (hArh : ContinuousOn A_rh U) (hAr : ContinuousOn A_r U) (hAxr : ContinuousOn Ax_r U)
    (hBrh : ContinuousOn B_rh U) (hBr : ContinuousOn B_r U) (hBxr : ContinuousOn Bx_r U)
    (hYrh : ContinuousOn Y_rh U) (hYr : ContinuousOn Y_r U) (hYxr : ContinuousOn Yx_r U) :
    ContinuousOn (fun τ ↦
      ‖((A_rh τ - A_r τ - h • Ax_r τ) (Y_r τ)) +
        (A_rh τ - A_r τ) (Y_rh τ - Y_r τ) +
        (B_rh τ - B_r τ - h • Bx_r τ) +
        A_r τ (Y_rh τ - Y_r τ - h • Yx_r τ)‖) U := by
  have hc1 := ((hArh.sub hAr).sub ((continuousOn_const (c := h)).smul hAxr)).clm_apply hYr
  have hc2 := (hArh.sub hAr).clm_apply (hYrh.sub hYr)
  have hc3 := (hBrh.sub hBr).sub ((continuousOn_const (c := h)).smul hBxr)
  have hc4 := hAr.clm_apply ((hYrh.sub hYr).sub ((continuousOn_const (c := h)).smul hYxr))
  exact (((hc1.add hc2).add hc3).add hc4).norm

omit [CompleteSpace E] in
private lemma hasDerivAt_linear_volterra_fst {I J : Set ℝ}
    (hI : IsOpen I) (hJc : Convex ℝ J) {l₀ : ℝ} (hl₀ : l₀ ∈ J)
    {A Ax : ℝ × ℝ → E →L[ℝ] E} {B Bx : ℝ × ℝ → E} {v₀ v₀' : ℝ → E} {Y Yx : ℝ × ℝ → E}
    (hA : ContinuousOn A (I ×ˢ J)) (hAx : ContinuousOn Ax (I ×ˢ J))
    (hB : ContinuousOn B (I ×ˢ J)) (hBx : ContinuousOn Bx (I ×ˢ J))
    (hv₀' : ContinuousOn v₀' I)
    (hY : ContinuousOn Y (I ×ˢ J)) (hYx : ContinuousOn Yx (I ×ˢ J))
    (hA_diff : ∀ p ∈ I ×ˢ J, HasDerivAt (fun x ↦ A (x, p.2)) (Ax p) p.1)
    (hB_diff : ∀ p ∈ I ×ˢ J, HasDerivAt (fun x ↦ B (x, p.2)) (Bx p) p.1)
    (hv₀_diff : ∀ r ∈ I, HasDerivAt v₀ (v₀' r) r)
    (hY_eq : ∀ p ∈ I ×ˢ J, Y p = v₀ p.1 + ∫ s in l₀..p.2, (A (p.1, s) (Y (p.1, s)) + B (p.1, s)))
    (hYx_eq : ∀ p ∈ I ×ˢ J,
      Yx p = v₀' p.1 + ∫ s in l₀..p.2, (A (p.1, s) (Yx (p.1, s)) + Ax (p.1, s) (Y (p.1, s)) +
        Bx (p.1, s))) :
    ∀ p ∈ I ×ˢ J, HasDerivAt (fun x ↦ Y (x, p.2)) (Yx p) p.1 := by
  rintro ⟨r, l⟩ ⟨hr, hl⟩
  dsimp only at hr hl ⊢
  obtain ⟨δ₀, hδ₀, hballI⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds hr)
  let δ := δ₀ / 2
  have hδ : 0 < δ := half_pos hδ₀
  let K_I := Icc (r - δ) (r + δ)
  let K_J := Icc (min l₀ l) (max l₀ l)
  have hr_KI : r ∈ K_I := ⟨by linarith, by linarith⟩
  have hl₀_KJ : l₀ ∈ K_J := ⟨min_le_left _ _, le_max_left _ _⟩
  have hKI_sub : K_I ⊆ I := fun x hx ↦ hballI (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; dsimp [K_I] at hx
    have hδeq : δ = δ₀ / 2 := rfl
    constructor <;> linarith [hx.1, hx.2, hδ₀])
  have hKJ_sub : K_J ⊆ J :=
    hJc.ordConnected.out (min_rec' (· ∈ J) hl₀ hl) (max_rec' (· ∈ J) hl₀ hl)
  have hK_sub : K_I ×ˢ K_J ⊆ I ×ˢ J := Set.prod_mono hKI_sub hKJ_sub
  have hK_comp : IsCompact (K_I ×ˢ K_J) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M_A, hM_A⟩ := hK_comp.exists_bound_of_continuousOn (hA.mono hK_sub)
  let MA : ℝ := max M_A 0 + 1
  have hMA : 0 ≤ MA := by dsimp [MA]; positivity
  obtain ⟨M_Ax, hM_Ax⟩ := hK_comp.exists_bound_of_continuousOn (hAx.mono hK_sub)
  obtain ⟨M_Y, hM_Y⟩ := hK_comp.exists_bound_of_continuousOn (hY.mono hK_sub)
  obtain ⟨M_Bx, hM_Bx⟩ := hK_comp.exists_bound_of_continuousOn (hBx.mono hK_sub)
  have hv₀_lip : ∃ C_v : ℝ, 0 ≤ C_v ∧ ∀ x ∈ K_I, ‖v₀ x - v₀ r‖ ≤ C_v * |x - r| := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hv₀'.mono hKI_sub)
    refine ⟨max C 0, le_max_right _ _, fun x hx ↦ ?_⟩
    have hmvt := (convex_Icc (r - δ) (r + δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hv₀_diff t (hKI_sub ht)).hasDerivWithinAt)
      (fun t ht ↦ (hC t ht).trans (le_max_left C 0)) hr_KI hx
    simpa [Real.norm_eq_abs] using hmvt
  obtain ⟨C_v, hCv0, hCv⟩ := hv₀_lip
  have hAB_lip : ∃ C_AB : ℝ, 0 ≤ C_AB ∧ ∀ s ∈ K_J, ∀ x ∈ K_I,
      ‖A (x, s) - A (r, s)‖ ≤ C_AB * |x - r| ∧ ‖B (x, s) - B (r, s)‖ ≤ C_AB * |x - r| := by
    let C := max M_Ax 0 + max M_Bx 0
    refine ⟨C, by dsimp [C]; positivity, fun s hs x hx ↦ ?_⟩
    have hm1 := (convex_Icc (r - δ) (r + δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t ↦ A (t, s)) (f' := fun t ↦ Ax (t, s))
      (fun t ht ↦ (hA_diff (t, s) ⟨hKI_sub ht, hKJ_sub hs⟩).hasDerivWithinAt)
      (fun t ht ↦ (hM_Ax (t, s) ⟨ht, hs⟩).trans
        ((le_max_left M_Ax 0).trans (le_add_of_nonneg_right (le_max_right M_Bx 0))))
      hr_KI hx
    have hm2 := (convex_Icc (r - δ) (r + δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t ↦ B (t, s)) (f' := fun t ↦ Bx (t, s))
      (fun t ht ↦ (hB_diff (t, s) ⟨hKI_sub ht, hKJ_sub hs⟩).hasDerivWithinAt)
      (fun t ht ↦ (hM_Bx (t, s) ⟨ht, hs⟩).trans
        ((le_max_left M_Bx 0).trans (le_add_of_nonneg_left (le_max_right M_Ax 0))))
      hr_KI hx
    exact ⟨by simpa [Real.norm_eq_abs] using hm1, by simpa [Real.norm_eq_abs] using hm2⟩
  obtain ⟨C_AB, hCAB0, hCAB⟩ := hAB_lip
  let M_len : ℝ := max l₀ l - min l₀ l
  have hMlen0 : 0 ≤ M_len := by dsimp [M_len]; linarith [min_le_max (a := l₀) (b := l)]
  have hY_lip : ∃ C_Y : ℝ, 0 ≤ C_Y ∧ ∀ q ∈ K_I ×ˢ K_J, ‖Y q - Y (r, q.2)‖ ≤ C_Y * |q.1 - r| := by
    let MY0 : ℝ := max M_Y 0
    have hMY0 : 0 ≤ MY0 := le_max_right _ _
    let c₀ : ℝ := C_v + M_len * (C_AB * MY0 + C_AB)
    have hc₀0 : 0 ≤ c₀ := by dsimp [c₀]; positivity
    refine ⟨c₀ * Real.exp (MA * M_len), by positivity, fun q hq ↦ ?_⟩
    let φ : ℝ → ℝ := fun s ↦ ‖Y (q.1, s) - Y (r, s)‖
    have hφ_c : ContinuousOn φ K_J :=
      ((hY.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs ↦ ⟨hKI_sub hq.1, hKJ_sub hs⟩).sub
        (hY.comp (continuous_const.prodMk continuous_id).continuousOn
          fun s hs ↦ ⟨hr, hKJ_sub hs⟩)).norm
    have hint_diff : ∀ s ∈ K_J,
        Y (q.1, s) - Y (r, s) = (v₀ q.1 - v₀ r) + ∫ τ in l₀..s,
          ((A (q.1, τ) - A (r, τ)) (Y (r, τ)) + (B (q.1, τ) - B (r, τ)) +
            A (q.1, τ) (Y (q.1, τ) - Y (r, τ))) := by
      intro s hs
      have hsub_uIcc : uIcc l₀ s ⊆ K_J := (convex_Icc _ _).ordConnected.uIcc_subset hl₀_KJ hs
      have hq_s := hY_eq (q.1, s) ⟨hKI_sub hq.1, hKJ_sub hs⟩
      have hr_s := hY_eq (r, s) ⟨hr, hKJ_sub hs⟩
      dsimp only at hq_s hr_s
      have hi1 : IntervalIntegrable (fun τ ↦ A (q.1, τ) (Y (q.1, τ)) + B (q.1, τ)) volume l₀ s :=
        ((((hA.mono hK_sub).clm_apply (hY.mono hK_sub)).add (hB.mono hK_sub)).comp
          (continuous_const.prodMk continuous_id).continuousOn
          fun τ hτ ↦ ⟨hq.1, hsub_uIcc hτ⟩).intervalIntegrable (μ := volume)
      have hi2 : IntervalIntegrable (fun τ ↦ A (r, τ) (Y (r, τ)) + B (r, τ)) volume l₀ s :=
        ((((hA.mono hK_sub).clm_apply (hY.mono hK_sub)).add (hB.mono hK_sub)).comp
          (continuous_const.prodMk continuous_id).continuousOn
          fun τ hτ ↦ ⟨hr_KI, hsub_uIcc hτ⟩).intervalIntegrable (μ := volume)
      rw [hq_s, hr_s, add_sub_add_comm, ← intervalIntegral.integral_sub hi1 hi2]
      congr 1
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      simp only [sub_apply, map_sub]; abel
    have hstep_bd : ∀ τ ∈ K_J,
        ‖(A (q.1, τ) - A (r, τ)) (Y (r, τ)) + (B (q.1, τ) - B (r, τ)) +
          A (q.1, τ) (Y (q.1, τ) - Y (r, τ))‖ ≤
        (C_AB * MY0 + C_AB) * |q.1 - r| + MA * φ τ := by
      intro τ hτ
      have h1 : ‖(A (q.1, τ) - A (r, τ)) (Y (r, τ))‖ ≤ C_AB * |q.1 - r| * MY0 :=
        ((A (q.1, τ) - A (r, τ)).le_opNorm _).trans
          (mul_le_mul (hCAB τ hτ q.1 hq.1).1
            ((hM_Y (r, τ) ⟨hr_KI, hτ⟩).trans (le_max_left _ _)) (norm_nonneg _) (by positivity))
      have h2 := (hCAB τ hτ q.1 hq.1).2
      have h3 : ‖A (q.1, τ) (Y (q.1, τ) - Y (r, τ))‖ ≤ MA * φ τ :=
        ((A (q.1, τ)).le_opNorm _).trans (mul_le_mul_of_nonneg_right
          ((hM_A (q.1, τ) ⟨hq.1, hτ⟩).trans
            ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))) (norm_nonneg _))
      have hsum : ‖(A (q.1, τ) - A (r, τ)) (Y (r, τ)) + (B (q.1, τ) - B (r, τ)) +
            A (q.1, τ) (Y (q.1, τ) - Y (r, τ))‖ ≤
          C_AB * |q.1 - r| * MY0 + C_AB * |q.1 - r| + MA * φ τ :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
      linarith
    have hint_c : ∀ a₁ b₁ : ℝ, a₁ ≤ b₁ → Icc a₁ b₁ ⊆ K_J →
        ‖∫ τ in a₁..b₁, ((A (q.1, τ) - A (r, τ)) (Y (r, τ)) + (B (q.1, τ) - B (r, τ)) +
          A (q.1, τ) (Y (q.1, τ) - Y (r, τ)))‖ ≤
        (C_AB * MY0 + C_AB) * |q.1 - r| * (b₁ - a₁) + MA * ∫ τ in a₁..b₁, φ τ := by
      intro a₁ b₁ hab₁ hsub₁
      have hu1 : uIcc a₁ b₁ ⊆ K_J := (uIcc_of_le hab₁).symm ▸ hsub₁
      have hAq : ContinuousOn (fun τ ↦ A (q.1, τ)) (uIcc a₁ b₁) :=
        (hA.mono hK_sub).comp (continuous_const.prodMk continuous_id).continuousOn
          fun τ hτ ↦ ⟨hq.1, hu1 hτ⟩
      have hAr : ContinuousOn (fun τ ↦ A (r, τ)) (uIcc a₁ b₁) :=
        (hA.mono hK_sub).comp (continuous_const.prodMk continuous_id).continuousOn
          fun τ hτ ↦ ⟨hr_KI, hu1 hτ⟩
      have hBq : ContinuousOn (fun τ ↦ B (q.1, τ)) (uIcc a₁ b₁) :=
        (hB.mono hK_sub).comp (continuous_const.prodMk continuous_id).continuousOn
          fun τ hτ ↦ ⟨hq.1, hu1 hτ⟩
      have hBr : ContinuousOn (fun τ ↦ B (r, τ)) (uIcc a₁ b₁) :=
        (hB.mono hK_sub).comp (continuous_const.prodMk continuous_id).continuousOn
          fun τ hτ ↦ ⟨hr_KI, hu1 hτ⟩
      have hYq : ContinuousOn (fun τ ↦ Y (q.1, τ)) (uIcc a₁ b₁) :=
        (hY.mono hK_sub).comp (continuous_const.prodMk continuous_id).continuousOn
          fun τ hτ ↦ ⟨hq.1, hu1 hτ⟩
      have hYr : ContinuousOn (fun τ ↦ Y (r, τ)) (uIcc a₁ b₁) :=
        (hY.mono hK_sub).comp (continuous_const.prodMk continuous_id).continuousOn
          fun τ hτ ↦ ⟨hr_KI, hu1 hτ⟩
      have hic : IntervalIntegrable (fun τ ↦
          ‖(A (q.1, τ) - A (r, τ)) (Y (r, τ)) + (B (q.1, τ) - B (r, τ)) +
            A (q.1, τ) (Y (q.1, τ) - Y (r, τ))‖) volume a₁ b₁ := by
        have hc' : ContinuousOn (fun τ ↦
            ‖(A (q.1, τ) - A (r, τ)) (Y (r, τ)) + (B (q.1, τ) - B (r, τ)) +
              A (q.1, τ) (Y (q.1, τ) - Y (r, τ))‖) (uIcc a₁ b₁) :=
          (((hAq.sub hAr).clm_apply hYr).add (hBq.sub hBr) |>.add
            (hAq.clm_apply (hYq.sub hYr))).norm
        exact hc'.intervalIntegrable (μ := volume)
      have hir : IntervalIntegrable (fun τ ↦
          (C_AB * MY0 + C_AB) * |q.1 - r| + MA * φ τ) volume a₁ b₁ :=
        intervalIntegrable_const.add
          (((hφ_c.mono hu1).intervalIntegrable (μ := volume)).const_mul MA)
      calc ‖∫ τ in a₁..b₁, _‖
          ≤ ∫ τ in a₁..b₁, ‖(A (q.1, τ) - A (r, τ)) (Y (r, τ)) + (B (q.1, τ) - B (r, τ)) +
              A (q.1, τ) (Y (q.1, τ) - Y (r, τ))‖ :=
            intervalIntegral.norm_integral_le_integral_norm hab₁
        _ ≤ ∫ τ in a₁..b₁, ((C_AB * MY0 + C_AB) * |q.1 - r| + MA * φ τ) :=
            intervalIntegral.integral_mono_on (μ := volume) hab₁ hic hir
              fun τ hτ ↦ hstep_bd τ (hsub₁ hτ)
        _ = (C_AB * MY0 + C_AB) * |q.1 - r| * (b₁ - a₁) + MA * ∫ τ in a₁..b₁, φ τ := by
            rw [intervalIntegral.integral_add intervalIntegrable_const
              (((hφ_c.mono hu1).intervalIntegrable (μ := volume)).const_mul MA),
              intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
            ring
    have hgr := linear_volterra_gronwall_signed hl₀_KJ hMA hφ_c
      (C₀ := c₀ * |q.1 - r|)
      (fun s hs ↦ by
        have hsK : s ∈ K_J := ⟨(min_le_left _ _).trans hs.1, hs.2⟩
        have hlen_s : s - l₀ ≤ M_len := by dsimp [M_len]; linarith [hs.2, min_le_left l₀ l]
        have hmain := (norm_add_le _ _).trans
          (add_le_add (hCv q.1 hq.1) (hint_c l₀ s hs.1 (Icc_subset_Icc (min_le_left _ _) hs.2)))
        rw [← hint_diff s hsK] at hmain
        have : (C_AB * MY0 + C_AB) * |q.1 - r| * (s - l₀) ≤
            (C_AB * MY0 + C_AB) * |q.1 - r| * M_len := by gcongr
        dsimp [φ, c₀] at hmain ⊢; linarith)
      (fun s hs ↦ by
        have hsK : s ∈ K_J := ⟨hs.1, hs.2.trans (le_max_left _ _)⟩
        have hlen_s : l₀ - s ≤ M_len := by dsimp [M_len]; linarith [hs.1, le_max_left l₀ l]
        have hnorm_eq : ‖Y (q.1, s) - Y (r, s)‖ =
            ‖(v₀ q.1 - v₀ r) - ∫ τ in s..l₀,
              ((A (q.1, τ) - A (r, τ)) (Y (r, τ)) + (B (q.1, τ) - B (r, τ)) +
                A (q.1, τ) (Y (q.1, τ) - Y (r, τ)))‖ := by
          rw [hint_diff s hsK, intervalIntegral.integral_symm l₀ s, sub_neg_eq_add]
        have hmain_sub := (norm_sub_le _ _).trans
          (add_le_add (hCv q.1 hq.1) (hint_c s l₀ hs.2 (Icc_subset_Icc hs.1 (le_max_left _ _))))
        rw [← hnorm_eq] at hmain_sub
        have : (C_AB * MY0 + C_AB) * |q.1 - r| * (l₀ - s) ≤
            (C_AB * MY0 + C_AB) * |q.1 - r| * M_len := by gcongr
        dsimp [φ, c₀] at hmain_sub ⊢; linarith)
    have h1 := hgr q.2 hq.2
    have hexp : Real.exp (MA * |q.2 - l₀|) ≤ Real.exp (MA * M_len) := by
      gcongr
      rw [abs_le]
      dsimp [M_len]
      constructor <;> linarith [hq.2.1, hq.2.2, min_le_left l₀ l, le_max_left l₀ l]
    exact h1.trans (by
      calc c₀ * |q.1 - r| * Real.exp (MA * |q.2 - l₀|)
          ≤ c₀ * |q.1 - r| * Real.exp (MA * M_len) := by gcongr
        _ = c₀ * Real.exp (MA * M_len) * |q.1 - r| := by ring)
  obtain ⟨C_Y, hCY0, hCY⟩ := hY_lip
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let ε₀ : ℝ := ε / (Real.exp (MA * M_len) * (1 + M_len) + 1)
  have hε₀ : 0 < ε₀ := div_pos hε (by positivity)
  have hK_Ax_uc := Metric.uniformContinuousOn_iff.mp
    (hK_comp.uniformContinuousOn_of_continuous (hAx.mono hK_sub))
  have hK_Bx_uc := Metric.uniformContinuousOn_iff.mp
    (hK_comp.uniformContinuousOn_of_continuous (hBx.mono hK_sub))
  have hK_A_uc := Metric.uniformContinuousOn_iff.mp
    (hK_comp.uniformContinuousOn_of_continuous (hA.mono hK_sub))
  let MY' : ℝ := max M_Y 0 + 1
  have hMY' : 0 < MY' := by dsimp [MY']; positivity
  obtain ⟨η₁, hη₁, huc1⟩ := hK_Ax_uc (ε₀ / (4 * MY')) (div_pos hε₀ (by positivity))
  obtain ⟨η₂, hη₂, huc2⟩ := hK_Bx_uc (ε₀ / 4) (by positivity)
  have hv₀_ev : ∀ᶠ h in 𝓝 (0 : ℝ), ‖v₀ (r + h) - v₀ r - h • v₀' r‖ ≤ ε₀ * |h| := by
    have ho := (hasDerivAt_iff_isLittleO_nhds_zero.mp (hv₀_diff r hr)).bound hε₀
    filter_upwards [ho] with h hh
    simpa [Real.norm_eq_abs] using hh
  obtain ⟨η_v, hη_v, hball_v⟩ := Metric.mem_nhds_iff.mp hv₀_ev
  obtain ⟨η_A, hη_A, hucA⟩ := hK_A_uc (ε₀ / (4 * (C_Y + 1))) (div_pos hε₀ (by positivity))
  let η := min δ (min η₁ (min η₂ (min η_v η_A)))
  have hη : 0 < η := lt_min hδ (lt_min hη₁ (lt_min hη₂ (lt_min hη_v hη_A)))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hη] with h hh_ball
  have hh_abs : |h| < η := by simpa [Metric.mem_ball, Real.dist_eq] using hh_ball
  have hrh_KI : r + h ∈ K_I := ⟨by linarith [abs_lt.mp (hh_abs.trans_le (min_le_left _ _))],
    by linarith [abs_lt.mp (hh_abs.trans_le (min_le_left _ _))]⟩
  have hmvt_uIcc_op : ∀ (g g' : ℝ → E →L[ℝ] E) (d₀ : E →L[ℝ] E) (c₀ : ℝ),
      (∀ t ∈ uIcc r (r + h), HasDerivAt g (g' t) t) →
      (∀ t ∈ uIcc r (r + h), ‖g' t - d₀‖ ≤ c₀) →
      ‖g (r + h) - g r - h • d₀‖ ≤ c₀ * |h| := fun g g' d₀ c₀ hg hd ↦ by
    have hle := (convex_uIcc r (r + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t ↦ g t - t • d₀) (f' := fun t ↦ g' t - d₀) (C := c₀)
      (fun t ht ↦ ((hg t ht).sub (by simpa using (hasDerivAt_id t).smul_const d₀)).hasDerivWithinAt)
      hd Set.left_mem_uIcc Set.right_mem_uIcc
    have heq : (g (r + h) - (r + h) • d₀) - (g r - r • d₀) = g (r + h) - g r - h • d₀ := by
      rw [add_smul]; abel
    rwa [heq, (show ‖r + h - r‖ = |h| by simp [Real.norm_eq_abs])] at hle
  have hmvt_uIcc_E : ∀ (g g' : ℝ → E) (d₀ : E) (c₀ : ℝ),
      (∀ t ∈ uIcc r (r + h), HasDerivAt g (g' t) t) →
      (∀ t ∈ uIcc r (r + h), ‖g' t - d₀‖ ≤ c₀) →
      ‖g (r + h) - g r - h • d₀‖ ≤ c₀ * |h| := fun g g' d₀ c₀ hg hd ↦ by
    have hle := (convex_uIcc r (r + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t ↦ g t - t • d₀) (f' := fun t ↦ g' t - d₀) (C := c₀)
      (fun t ht ↦ ((hg t ht).sub (by simpa using (hasDerivAt_id t).smul_const d₀)).hasDerivWithinAt)
      hd Set.left_mem_uIcc Set.right_mem_uIcc
    have heq : (g (r + h) - (r + h) • d₀) - (g r - r • d₀) = g (r + h) - g r - h • d₀ := by
      rw [add_smul]; abel
    rwa [heq, (show ‖r + h - r‖ = |h| by simp [Real.norm_eq_abs])] at hle
  have hKI_uIcc : uIcc r (r + h) ⊆ K_I :=
    (convex_Icc (r - δ) (r + δ)).ordConnected.uIcc_subset hr_KI hrh_KI
  have hAx_mvt : ∀ τ ∈ K_J, ‖A (r + h, τ) - A (r, τ) - h • Ax (r, τ)‖ ≤ (ε₀ / (4 * MY')) * |h| :=
    fun τ hτ ↦ hmvt_uIcc_op
      (fun t ↦ A (t, τ)) (fun t ↦ Ax (t, τ)) (Ax (r, τ)) (ε₀ / (4 * MY'))
      (fun t ht ↦ hA_diff (t, τ) ⟨hKI_sub (hKI_uIcc ht), hKJ_sub hτ⟩) fun t ht ↦ by
        have ht_r : |t - r| ≤ |h| := by
          rcases le_total r (r + h) with hle | hle
          · rw [uIcc_of_le hle] at ht
            rw [abs_of_nonneg (by linarith [ht.1]), abs_of_nonneg (by linarith)]
            linarith [ht.2]
          · rw [uIcc_of_ge hle] at ht
            rw [abs_of_nonpos (by linarith [ht.2]), abs_of_nonpos (by linarith)]
            linarith [ht.1]
        have hd : dist (t, τ) (r, τ) < η₁ := by
          rw [Prod.dist_eq]
          refine max_lt ?_ (by simpa using hη₁)
          simpa [Real.dist_eq] using ht_r.trans_lt
            (hh_abs.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
        have hlt := huc1 (t, τ) ⟨hKI_uIcc ht, hτ⟩ (r, τ) ⟨hr_KI, hτ⟩ hd
        rw [dist_eq_norm] at hlt; exact hlt.le
  have hBx_mvt : ∀ τ ∈ K_J, ‖B (r + h, τ) - B (r, τ) - h • Bx (r, τ)‖ ≤ (ε₀ / 4) * |h| :=
    fun τ hτ ↦ hmvt_uIcc_E (fun t ↦ B (t, τ)) (fun t ↦ Bx (t, τ)) (Bx (r, τ)) (ε₀ / 4)
      (fun t ht ↦ hB_diff (t, τ) ⟨hKI_sub (hKI_uIcc ht), hKJ_sub hτ⟩) fun t ht ↦ by
        have ht_r : |t - r| ≤ |h| := by
          rcases le_total r (r + h) with hle | hle
          · rw [uIcc_of_le hle] at ht
            rw [abs_of_nonneg (by linarith [ht.1]), abs_of_nonneg (by linarith)]
            linarith [ht.2]
          · rw [uIcc_of_ge hle] at ht
            rw [abs_of_nonpos (by linarith [ht.2]), abs_of_nonpos (by linarith)]
            linarith [ht.1]
        have hd : dist (t, τ) (r, τ) < η₂ := by
          rw [Prod.dist_eq]
          refine max_lt ?_ (by simpa using hη₂)
          simpa [Real.dist_eq] using ht_r.trans_lt (hh_abs.trans_le
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
        have hlt := huc2 (t, τ) ⟨hKI_uIcc ht, hτ⟩ (r, τ) ⟨hr_KI, hτ⟩ hd
        rw [dist_eq_norm] at hlt; exact hlt.le
  have hA_uc_bd : ∀ τ ∈ K_J, ‖A (r + h, τ) - A (r, τ)‖ ≤ ε₀ / (4 * (C_Y + 1)) := fun τ hτ ↦ by
    have hd : dist (r + h, τ) (r, τ) < η_A := by
      rw [Prod.dist_eq]
      refine max_lt ?_ (by simpa using hη_A)
      simpa [Real.dist_eq] using hh_abs.trans_le
        ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _))))
    have hlt := hucA (r + h, τ) ⟨hrh_KI, hτ⟩ (r, τ) ⟨hr_KI, hτ⟩ hd
    rw [dist_eq_norm] at hlt; exact hlt.le
  have hv₀_bd : ‖v₀ (r + h) - v₀ r - h • v₀' r‖ ≤ ε₀ * |h| :=
    hball_v (by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using
      hh_abs.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))))
  let g : ℝ → ℝ := fun s ↦ ‖Y (r + h, s) - Y (r, s) - h • Yx (r, s)‖
  have hg_c : ContinuousOn g K_J :=
    (((hY.comp (continuous_const.prodMk continuous_id).continuousOn
      fun s hs ↦ ⟨hKI_sub hrh_KI, hKJ_sub hs⟩).sub
      (hY.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs ↦ ⟨hr, hKJ_sub hs⟩)).sub
      (continuousOn_const.smul (hYx.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs ↦ ⟨hr, hKJ_sub hs⟩))).norm
  have hstep_bd : ∀ τ ∈ K_J,
      ‖((A (r + h, τ) - A (r, τ) - h • Ax (r, τ)) (Y (r, τ))) +
        (A (r + h, τ) - A (r, τ)) (Y (r + h, τ) - Y (r, τ)) +
        (B (r + h, τ) - B (r, τ) - h • Bx (r, τ)) +
        A (r, τ) (Y (r + h, τ) - Y (r, τ) - h • Yx (r, τ))‖ ≤
      ε₀ * |h| + MA * g τ := by
    intro τ hτ
    have ht1 : ‖(A (r + h, τ) - A (r, τ) - h • Ax (r, τ)) (Y (r, τ))‖ ≤ (ε₀ / 4) * |h| := by
      have h1 := ((A (r + h, τ) - A (r, τ) - h • Ax (r, τ)).le_opNorm (Y (r, τ))).trans
        (mul_le_mul (hAx_mvt τ hτ) ((hM_Y (r, τ) ⟨hr_KI, hτ⟩).trans
          ((le_max_left M_Y 0).trans (le_add_of_nonneg_right zero_le_one)))
          (norm_nonneg _) (by positivity))
      refine h1.trans_eq ?_
      dsimp only [MY']; field_simp [hMY'.ne']
    have ht2 : ‖(A (r + h, τ) - A (r, τ)) (Y (r + h, τ) - Y (r, τ))‖ ≤ (ε₀ / 4) * |h| := by
      have h2 := ((A (r + h, τ) - A (r, τ)).le_opNorm (Y (r + h, τ) - Y (r, τ))).trans
        (mul_le_mul (hA_uc_bd τ hτ) (hCY (r + h, τ) ⟨hrh_KI, hτ⟩) (norm_nonneg _) (by positivity))
      dsimp only at h2
      rw [add_sub_cancel_left] at h2
      exact h2.trans (by
        calc (ε₀ / (4 * (C_Y + 1))) * (C_Y * |h|)
            ≤ (ε₀ / (4 * (C_Y + 1))) * ((C_Y + 1) * |h|) := by gcongr; linarith
          _ = (ε₀ / 4) * |h| := by field_simp)
    have ht3 := hBx_mvt τ hτ
    have ht4 : ‖A (r, τ) (Y (r + h, τ) - Y (r, τ) - h • Yx (r, τ))‖ ≤ MA * g τ :=
      ((A (r, τ)).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((hM_A (r, τ) ⟨hr_KI, hτ⟩).trans
          ((le_max_left M_A 0).trans (le_add_of_nonneg_right zero_le_one)))
        (norm_nonneg _))
    have hsum : ‖((A (r + h, τ) - A (r, τ) - h • Ax (r, τ)) (Y (r, τ))) +
          (A (r + h, τ) - A (r, τ)) (Y (r + h, τ) - Y (r, τ)) +
          (B (r + h, τ) - B (r, τ) - h • Bx (r, τ)) +
          A (r, τ) (Y (r + h, τ) - Y (r, τ) - h • Yx (r, τ))‖ ≤
        (ε₀ / 4) * |h| + (ε₀ / 4) * |h| + (ε₀ / 4) * |h| + MA * g τ :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ht1 ht2)) ht3)) ht4)
    have h34 : (ε₀ / 4) * |h| + (ε₀ / 4) * |h| + (ε₀ / 4) * |h| ≤ ε₀ * |h| := by
      nlinarith [abs_nonneg h, hε₀.le]
    exact hsum.trans (add_le_add_left h34 _)
  have hint_split : ∀ s ∈ K_J, Y (r + h, s) - Y (r, s) - h • Yx (r, s) =
      (v₀ (r + h) - v₀ r - h • v₀' r) + ∫ τ in l₀..s,
        (((A (r + h, τ) - A (r, τ) - h • Ax (r, τ)) (Y (r, τ))) +
          (A (r + h, τ) - A (r, τ)) (Y (r + h, τ) - Y (r, τ)) +
          (B (r + h, τ) - B (r, τ) - h • Bx (r, τ)) +
          A (r, τ) (Y (r + h, τ) - Y (r, τ) - h • Yx (r, τ))) := by
    intro s hs
    have hu : uIcc l₀ s ⊆ K_J := (convex_Icc _ _).ordConnected.uIcc_subset hl₀_KJ hs
    have h1 := hY_eq (r + h, s) ⟨hKI_sub hrh_KI, hKJ_sub hs⟩
    have h2 := hY_eq (r, s) ⟨hr, hKJ_sub hs⟩
    have h3 := hYx_eq (r, s) ⟨hr, hKJ_sub hs⟩
    dsimp only at h1 h2 h3
    have hi1 : IntervalIntegrable (fun τ ↦
        A (r + h, τ) (Y (r + h, τ)) + B (r + h, τ)) volume l₀ s :=
      ((((hA.mono hK_sub).clm_apply (hY.mono hK_sub)).add (hB.mono hK_sub)).comp
        (continuous_const.prodMk continuous_id).continuousOn
        fun τ hτ ↦ ⟨hrh_KI, hu hτ⟩).intervalIntegrable (μ := volume)
    have hi2 : IntervalIntegrable (fun τ ↦ A (r, τ) (Y (r, τ)) + B (r, τ)) volume l₀ s :=
      ((((hA.mono hK_sub).clm_apply (hY.mono hK_sub)).add (hB.mono hK_sub)).comp
        (continuous_const.prodMk continuous_id).continuousOn
        fun τ hτ ↦ ⟨hr_KI, hu hτ⟩).intervalIntegrable (μ := volume)
    have hi3 : IntervalIntegrable (fun τ ↦ h • (A (r, τ) (Yx (r, τ)) + Ax (r, τ) (Y (r, τ)) +
        Bx (r, τ))) volume l₀ s :=
      ((continuousOn_const.smul ((((hA.mono hK_sub).clm_apply (hYx.mono hK_sub)).add
        ((hAx.mono hK_sub).clm_apply (hY.mono hK_sub))).add (hBx.mono hK_sub))).comp
        (continuous_const.prodMk continuous_id).continuousOn
        fun τ hτ ↦ ⟨hr_KI, hu hτ⟩).intervalIntegrable (μ := volume)
    rw [h1, h2, h3, smul_add, ← intervalIntegral.integral_smul,
      show (v₀ (r + h) + ∫ τ in l₀..s, A (r + h, τ) (Y (r + h, τ)) + B (r + h, τ)) -
        (v₀ r + ∫ τ in l₀..s, A (r, τ) (Y (r, τ)) + B (r, τ)) -
        (h • v₀' r + ∫ τ in l₀..s, h • (A (r, τ) (Yx (r, τ)) + Ax (r, τ) (Y (r, τ)) + Bx (r, τ))) =
        (v₀ (r + h) - v₀ r - h • v₀' r) +
        ((∫ τ in l₀..s, A (r + h, τ) (Y (r + h, τ)) + B (r + h, τ)) -
          (∫ τ in l₀..s, A (r, τ) (Y (r, τ)) + B (r, τ)) -
          ∫ τ in l₀..s, h • (A (r, τ) (Yx (r, τ)) + Ax (r, τ) (Y (r, τ)) + Bx (r, τ))) by abel]
    congr 1
    rw [← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_sub (hi1.sub hi2) hi3]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    simp only [sub_apply, smul_apply, smul_add, map_sub, map_smul]; abel
  have hint_c : ∀ a₁ b₁ : ℝ, a₁ ≤ b₁ → Icc a₁ b₁ ⊆ K_J →
      ‖∫ τ in a₁..b₁, (((A (r + h, τ) - A (r, τ) - h • Ax (r, τ)) (Y (r, τ))) +
        (A (r + h, τ) - A (r, τ)) (Y (r + h, τ) - Y (r, τ)) +
        (B (r + h, τ) - B (r, τ) - h • Bx (r, τ)) +
        A (r, τ) (Y (r + h, τ) - Y (r, τ) - h • Yx (r, τ)))‖ ≤
      ε₀ * |h| * (b₁ - a₁) + MA * ∫ τ in a₁..b₁, g τ := by
    intro a₁ b₁ hab₁ hsub₁
    have hu1 : uIcc a₁ b₁ ⊆ K_J := (uIcc_of_le hab₁).symm ▸ hsub₁
    have hArh : ContinuousOn (fun τ ↦ A (r + h, τ)) (uIcc a₁ b₁) :=
      (hA.mono hK_sub).comp (continuous_const.prodMk continuous_id).continuousOn
        fun τ hτ ↦ ⟨hrh_KI, hu1 hτ⟩
    have hAr : ContinuousOn (fun τ ↦ A (r, τ)) (uIcc a₁ b₁) :=
      (hA.mono hK_sub).comp (continuous_const.prodMk continuous_id).continuousOn
        fun τ hτ ↦ ⟨hr_KI, hu1 hτ⟩
    have hAxr : ContinuousOn (fun τ ↦ Ax (r, τ)) (uIcc a₁ b₁) :=
      (hAx.mono hK_sub).comp (continuous_const.prodMk continuous_id).continuousOn
        fun τ hτ ↦ ⟨hr_KI, hu1 hτ⟩
    have hBrh : ContinuousOn (fun τ ↦ B (r + h, τ)) (uIcc a₁ b₁) :=
      (hB.mono hK_sub).comp (continuous_const.prodMk continuous_id).continuousOn
        fun τ hτ ↦ ⟨hrh_KI, hu1 hτ⟩
    have hBr : ContinuousOn (fun τ ↦ B (r, τ)) (uIcc a₁ b₁) :=
      (hB.mono hK_sub).comp (continuous_const.prodMk continuous_id).continuousOn
        fun τ hτ ↦ ⟨hr_KI, hu1 hτ⟩
    have hBxr : ContinuousOn (fun τ ↦ Bx (r, τ)) (uIcc a₁ b₁) :=
      (hBx.mono hK_sub).comp (continuous_const.prodMk continuous_id).continuousOn
        fun τ hτ ↦ ⟨hr_KI, hu1 hτ⟩
    have hYrh : ContinuousOn (fun τ ↦ Y (r + h, τ)) (uIcc a₁ b₁) :=
      (hY.mono hK_sub).comp (continuous_const.prodMk continuous_id).continuousOn
        fun τ hτ ↦ ⟨hrh_KI, hu1 hτ⟩
    have hYr : ContinuousOn (fun τ ↦ Y (r, τ)) (uIcc a₁ b₁) :=
      (hY.mono hK_sub).comp (continuous_const.prodMk continuous_id).continuousOn
        fun τ hτ ↦ ⟨hr_KI, hu1 hτ⟩
    have hYxr : ContinuousOn (fun τ ↦ Yx (r, τ)) (uIcc a₁ b₁) :=
      (hYx.mono hK_sub).comp (continuous_const.prodMk continuous_id).continuousOn
        fun τ hτ ↦ ⟨hr_KI, hu1 hτ⟩
    have hic : IntervalIntegrable (fun τ ↦
        ‖((A (r + h, τ) - A (r, τ) - h • Ax (r, τ)) (Y (r, τ))) +
          (A (r + h, τ) - A (r, τ)) (Y (r + h, τ) - Y (r, τ)) +
          (B (r + h, τ) - B (r, τ) - h • Bx (r, τ)) +
          A (r, τ) (Y (r + h, τ) - Y (r, τ) - h • Yx (r, τ))‖) volume a₁ b₁ :=
      (continuousOn_linear_volterra_rem_integrand
        hArh hAr hAxr hBrh hBr hBxr hYrh hYr hYxr).intervalIntegrable (μ := volume)
    have hir : IntervalIntegrable (fun τ ↦ ε₀ * |h| + MA * g τ) volume a₁ b₁ :=
      intervalIntegrable_const.add (((hg_c.mono hu1).intervalIntegrable (μ := volume)).const_mul MA)
    calc ‖∫ τ in a₁..b₁, (((A (r + h, τ) - A (r, τ) - h • Ax (r, τ)) (Y (r, τ))) +
          (A (r + h, τ) - A (r, τ)) (Y (r + h, τ) - Y (r, τ)) +
          (B (r + h, τ) - B (r, τ) - h • Bx (r, τ)) +
          A (r, τ) (Y (r + h, τ) - Y (r, τ) - h • Yx (r, τ)))‖
        ≤ ∫ τ in a₁..b₁, ‖((A (r + h, τ) - A (r, τ) - h • Ax (r, τ)) (Y (r, τ))) +
            (A (r + h, τ) - A (r, τ)) (Y (r + h, τ) - Y (r, τ)) +
            (B (r + h, τ) - B (r, τ) - h • Bx (r, τ)) +
            A (r, τ) (Y (r + h, τ) - Y (r, τ) - h • Yx (r, τ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab₁
      _ ≤ ∫ τ in a₁..b₁, (ε₀ * |h| + MA * g τ) :=
          intervalIntegral.integral_mono_on (μ := volume) hab₁ hic hir
            fun τ hτ ↦ hstep_bd τ (hsub₁ hτ)
      _ = ε₀ * |h| * (b₁ - a₁) + MA * ∫ τ in a₁..b₁, g τ := by
          rw [intervalIntegral.integral_add intervalIntegrable_const
            (((hg_c.mono hu1).intervalIntegrable (μ := volume)).const_mul MA),
            intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
          ring
  have hrem := linear_volterra_gronwall_signed hl₀_KJ hMA hg_c
    (C₀ := ε₀ * (1 + M_len) * |h|)
    (fun s hs ↦ by
      have hsK : s ∈ K_J := ⟨(min_le_left _ _).trans hs.1, hs.2⟩
      have hlen_s : s - l₀ ≤ M_len := by dsimp [M_len]; linarith [hs.2, min_le_left l₀ l]
      have hmain := (norm_add_le _ _).trans
        (add_le_add hv₀_bd (hint_c l₀ s hs.1 (Icc_subset_Icc (min_le_left _ _) hs.2)))
      rw [← hint_split s hsK] at hmain
      have : ε₀ * |h| * (s - l₀) ≤ ε₀ * |h| * M_len := by gcongr
      dsimp [g] at hmain ⊢; linarith)
    (fun s hs ↦ by
      have hsK : s ∈ K_J := ⟨hs.1, hs.2.trans (le_max_left _ _)⟩
      have hlen_s : l₀ - s ≤ M_len := by dsimp [M_len]; linarith [hs.1, le_max_left l₀ l]
      have hmain := (norm_sub_le _ _).trans
        (add_le_add hv₀_bd (hint_c s l₀ hs.2 (Icc_subset_Icc hs.1 (le_max_left _ _))))
      rw [intervalIntegral.integral_symm l₀ s, sub_neg_eq_add, ← hint_split s hsK] at hmain
      have : ε₀ * |h| * (l₀ - s) ≤ ε₀ * |h| * M_len := by gcongr
      dsimp [g] at hmain ⊢; linarith)
  have hl_bd : g l ≤ (ε₀ * (1 + M_len) * Real.exp (MA * M_len)) * |h| := by
    have h1 := hrem l ⟨min_le_right _ _, le_max_right _ _⟩
    have hexp : Real.exp (MA * |l - l₀|) ≤ Real.exp (MA * M_len) := by
      gcongr
      rw [abs_le]
      dsimp [M_len]
      constructor <;> linarith [min_le_left l₀ l, min_le_right l₀ l,
        le_max_left l₀ l, le_max_right l₀ l]
    exact h1.trans (by
      calc ε₀ * (1 + M_len) * |h| * Real.exp (MA * |l - l₀|)
          ≤ ε₀ * (1 + M_len) * |h| * Real.exp (MA * M_len) := by gcongr
        _ = ε₀ * (1 + M_len) * Real.exp (MA * M_len) * |h| := by ring)
  have hε₀_le : ε₀ * (1 + M_len) * Real.exp (MA * M_len) ≤ ε := by
    dsimp [ε₀]
    rw [mul_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h1 : (1 + M_len) * Real.exp (MA * M_len) ≤ Real.exp (MA * M_len) * (1 + M_len) + 1 := by
      linarith
    nlinarith [hε.le]
  simpa [Real.norm_eq_abs, g] using hl_bd.trans (mul_le_mul_of_nonneg_right hε₀_le (abs_nonneg _))

/-- Helper for `contDiffOn ℝ k` induction of linear Volterra equations on `I ×ˢ J`:
if `A, B, v₀` are `C^k` on `I ×ˢ J` and `I`, and `Y` satisfies the Volterra integral equation
on `I ×ˢ J`, then `Y` is `C^k` on `I ×ˢ J`. -/
theorem contDiffOn_linear_volterra {k : ℕ} {I J : Set ℝ}
    (hI : IsOpen I) (hJ : IsOpen J) (hJc : Convex ℝ J) {l₀ : ℝ} (hl₀ : l₀ ∈ J)
    {A : ℝ × ℝ → E →L[ℝ] E} {B : ℝ × ℝ → E} {v₀ : ℝ → E} {Y : ℝ × ℝ → E}
    (hA : ContDiffOn ℝ k A (I ×ˢ J)) (hB : ContDiffOn ℝ k B (I ×ˢ J))
    (hv₀ : ContDiffOn ℝ k v₀ I) (hY_cont : ContinuousOn Y (I ×ˢ J))
    (hY_eq : ∀ p ∈ I ×ˢ J,
      Y p = v₀ p.1 + ∫ s in l₀..p.2, (A (p.1, s) (Y (p.1, s)) + B (p.1, s))) :
    ContDiffOn ℝ k Y (I ×ˢ J) := by
  induction k generalizing B v₀ Y with
  | zero => simp only [Nat.cast_zero, contDiffOn_zero] at hY_cont ⊢; exact hY_cont
  | succ k ih =>
    have hk_le : (k : WithTop ℕ∞) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.le_succ k
    have hk1_le : ((k : WithTop ℕ∞) + 1) ≤ ((k + 1 : ℕ) : WithTop ℕ∞) := le_rfl
    have hU : IsOpen (I ×ˢ J) := hI.prod hJ
    have hA_k := hA.of_le hk_le
    have hB_k := hB.of_le hk_le
    have hv₀_k := hv₀.of_le hk_le
    have hY_k : ContDiffOn ℝ k Y (I ×ˢ J) := ih hA_k hB_k hv₀_k hY_cont hY_eq
    let Ax : ℝ × ℝ → E →L[ℝ] E := partialFst A
    let Bx : ℝ × ℝ → E := partialFst B
    let v₀' : ℝ → E := deriv v₀
    have hAx_k : ContDiffOn ℝ k Ax (I ×ˢ J) := hA.partialFst hU
    have hBx_k : ContDiffOn ℝ k Bx (I ×ˢ J) := hB.partialFst hU
    have hv₀'_k : ContDiffOn ℝ k v₀' I := by
      have hv₀_cast : ContDiffOn ℝ ((k : ℕ∞) + 1 : WithTop ℕ∞) v₀ I := by
        rw [show ((k : ℕ∞) + 1 : WithTop ℕ∞) = ((k + 1 : ℕ) : WithTop ℕ∞) from by push_cast; rfl]
        exact hv₀
      have hdrv := (contDiffOn_succ_iff_deriv_of_isOpen hI).mp hv₀_cast
      exact_mod_cast hdrv.2.2
    let B' : ℝ × ℝ → E := fun p ↦ Ax p (Y p) + Bx p
    have hB'_k : ContDiffOn ℝ k B' (I ×ˢ J) := (hAx_k.clm_apply hY_k).add hBx_k
    obtain ⟨Yx, hYx_cont, hYx_eq⟩ := linear_volterra_global_extension hI hJ hJc hl₀
      hA_k.continuousOn hB'_k.continuousOn hv₀'_k.continuousOn
    have hA_diff : ∀ p ∈ I ×ˢ J, HasDerivAt (fun x ↦ A (x, p.2)) (Ax p) p.1 := fun p hp ↦ by
      rw [show Ax p = partialFst A p from rfl, partialFst_def]
      exact (hA.differentiableAt_fst hU (by exact_mod_cast Nat.succ_pos k) hp).hasDerivAt
    have hB_diff : ∀ p ∈ I ×ˢ J, HasDerivAt (fun x ↦ B (x, p.2)) (Bx p) p.1 := fun p hp ↦ by
      rw [show Bx p = partialFst B p from rfl, partialFst_def]
      exact (hB.differentiableAt_fst hU (by exact_mod_cast Nat.succ_pos k) hp).hasDerivAt
    have hv₀_diff : ∀ r ∈ I, HasDerivAt v₀ (v₀' r) r := fun r hr ↦
      ((hv₀.contDiffAt (hI.mem_nhds hr)).differentiableAt
        (by exact_mod_cast (Nat.succ_pos k).ne')).hasDerivAt
    have hY_fst : ∀ p ∈ I ×ˢ J, HasDerivAt (fun x ↦ Y (x, p.2)) (Yx p) p.1 :=
      hasDerivAt_linear_volterra_fst hI hJc hl₀ hA.continuousOn hAx_k.continuousOn
        hB.continuousOn hBx_k.continuousOn hv₀'_k.continuousOn hY_cont hYx_cont
        hA_diff hB_diff hv₀_diff hY_eq fun p hp ↦ by
          simpa only [B', add_assoc] using hYx_eq p hp
    let Q : ℝ × ℝ → E := fun p ↦ A p (Y p) + B p
    have hQ_k : ContDiffOn ℝ k Q (I ×ˢ J) := (hA_k.clm_apply hY_k).add hB_k
    have hY_snd : ∀ p ∈ I ×ˢ J, HasDerivAt (fun y ↦ Y (p.1, y)) (Q p) p.2 := fun p hp ↦ by
      have hslice : ContinuousOn (fun s ↦ Q (p.1, s)) J :=
        hQ_k.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          fun s hs ↦ ⟨hp.1, hs⟩
      have hd := (hasDerivAt_const p.2 (v₀ p.1)).add (intervalIntegral.integral_hasDerivAt_right
        ((hslice.mono (hJc.ordConnected.uIcc_subset hl₀ hp.2)).intervalIntegrable (μ := volume))
        (hslice.stronglyMeasurableAtFilter hJ p.2 hp.2) (hslice.continuousAt (hJ.mem_nhds hp.2)))
      rw [zero_add] at hd
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [hJ.mem_nhds hp.2] with y hy
      exact hY_eq (p.1, y) ⟨hp.1, hy⟩
    have hYx_k : ContDiffOn ℝ k Yx (I ×ˢ J) := ih hA_k hB'_k hv₀'_k hYx_cont hYx_eq
    exact_mod_cast contDiffOn_succ_of_hasDerivAt_slices_banach hU hYx_k hQ_k hY_fst hY_snd

end CompleteSpaceVolterra

end LinearVolterra

end TauCeti.PDE

end
