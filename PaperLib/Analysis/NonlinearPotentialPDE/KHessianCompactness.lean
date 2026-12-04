/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianVague

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hörmander $L^1_{\mathrm{loc}}$ Compactness for Viscosity $k$-Subharmonic Functions

Builds on `KHessianVague` and `KHessianRegularize` to establish Hörmander compactness for
sequences of continuous nonpositive viscosity $k$-subharmonic functions with uniform local $L^1$
bounds:

- `exists_subseq_ae_tendsto_of_isKSubharmonicOn`: extracts a strictly monotone subsequence
  converging almost everywhere on $\Omega$ to a canonical limit $W \in \Phi^k(\Omega)$ with
  $W \le 0$ on $\Omega$, via compact-cutoff mollifier duality, Arzelà–Ascoli diagonalization,
  and `Filter.liminf` regularization.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal

namespace TauCeti.PDE

section KHessianCompactness

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))
/-! ### 3. Hörmander $L^1_{\mathrm{loc}}$ Compactness for $k$-Subharmonic Functions -/

/-- **Hörmander compact-cutoff duality estimate**: on `closedBall c R ⊆ Ω`, any continuous
nonpositive viscosity $k$-subharmonic function `w` obeys
`∫_{B(c, R/6)} |pvMoll ε (Ω.indicator w) - w| ≤ L * ε * ∫_{B(c, R)} |w|` for `0 < ε ≤ R / 6`,
with `L` depending only on `n, c, R`. -/
private theorem hormander_mollify_l1_bound {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω : Set E} (hΩ : IsOpen Ω) {c : E} {R : ℝ} (hR : 0 < R) (hball : closedBall c R ⊆ Ω) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {w : E → ℝ}, ContinuousOn w Ω →
      IsKSubharmonicOn k Ω (fun x => (w x : EReal)) → (∀ x ∈ Ω, w x ≤ 0) →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ R / 6 →
      ∫ x in closedBall c (R / 6), |pvMoll (n := n) ε (Ω.indicator w) x - w x| ≤
        L * ε * ∫ y in closedBall c R, |w y| := by
  classical
  set r₁ : ℝ := R / 6
  set r₂ : ℝ := R / 3
  set r₃ : ℝ := R / 2
  have hr₂ : 0 < r₂ := by positivity
  obtain ⟨L, hL_nn, hL_lip⟩ := exists_lipschitz_radBump_ball c hr₂
  refine ⟨L, hL_nn, fun {w} hw_cont hw_sub hw_nonpos {ε} hε hε_le => ?_⟩
  let χ : E → ℝ := fun x => radBump ‖r₂⁻¹ • (x - c)‖
  let η : E → ℝ := fun y => radBump ‖R⁻¹ • (y - c)‖
  have hχ_cont : Continuous χ :=
    ((contDiff_radBump_norm (n := n)).comp
      ((contDiff_id.sub contDiff_const).const_smul r₂⁻¹)).continuous
  have hη_cont : Continuous η :=
    ((contDiff_radBump_norm (n := n)).comp
      ((contDiff_id.sub contDiff_const).const_smul R⁻¹)).continuous
  have hχ_nn : ∀ x, 0 ≤ χ x := fun x => radBump_nonneg _
  have hχ_le1 : ∀ x, χ x ≤ 1 := fun x => radBump_le_one _
  have hχ_one : ∀ x ∈ closedBall c r₁, χ x = 1 := fun x hx => by
    have hnorm : ‖x - c‖ ≤ r₁ := by simpa only [mem_closedBall, dist_eq_norm] using hx
    refine radBump_eq_one_of_abs_le_half ?_
    rw [abs_of_nonneg (norm_nonneg _), norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₂.le),
      inv_mul_eq_div, div_le_iff₀ hr₂]
    dsimp only [r₁, r₂] at hnorm ⊢; linarith
  have hχ_zero : ∀ x, r₂ ≤ ‖x - c‖ → χ x = 0 := fun x hx => by
    refine radBump_eq_zero_of_one_le_abs ?_
    rw [abs_of_nonneg (norm_nonneg _), norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₂.le),
      inv_mul_eq_div, one_le_div hr₂]
    exact hx
  have hη_nn : ∀ y, 0 ≤ η y := fun y => radBump_nonneg _
  have hη_le1 : ∀ y, η y ≤ 1 := fun y => radBump_le_one _
  have hη_one : ∀ y ∈ closedBall c r₃, η y = 1 := fun y hy => by
    have hnorm : ‖y - c‖ ≤ r₃ := by simpa only [mem_closedBall, dist_eq_norm] using hy
    refine radBump_eq_one_of_abs_le_half ?_
    rw [abs_of_nonneg (norm_nonneg _), norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
      inv_mul_eq_div, div_le_iff₀ hR]
    dsimp only [r₃] at hnorm; linarith
  have hη_zero : ∀ y, R ≤ ‖y - c‖ → η y = 0 := fun y hy => by
    refine radBump_eq_zero_of_one_le_abs ?_
    rw [abs_of_nonneg (norm_nonneg _), norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
      inv_mul_eq_div, one_le_div hR]
    exact hy
  let wCut : E → ℝ := fun y => if y ∈ closedBall c R then η y * w y else 0
  have hwCut_cont : Continuous wCut := by
    have h1 : ContinuousOn wCut (closedBall c R) :=
      (hη_cont.continuousOn.mul (hw_cont.mono hball)).congr fun y hy => by
        simp only [wCut, hy, ↓reduceIte, Pi.mul_apply]
    have h2 : ContinuousOn wCut (ball c R)ᶜ :=
      (continuousOn_const (c := (0 : ℝ))).congr fun y hy => by
        have hge : R ≤ ‖y - c‖ := by
          simpa only [mem_compl_iff, mem_ball, dist_eq_norm, not_lt] using hy
        dsimp only [wCut]
        split_ifs with hmem
        · rw [hη_zero y hge, zero_mul]
        · rfl
    refine continuousOn_univ.mp
      ((h1.union_of_isClosed h2 isClosed_closedBall isOpen_ball.isClosed_compl).mono fun y _ => ?_)
    by_cases h : y ∈ ball c R
    · exact Or.inl (ball_subset_closedBall h)
    · exact Or.inr h
  have hwCut_supp : HasCompactSupport wCut := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c R) fun y hy => ?_
    by_contra hnot
    exact hy (by simp only [wCut, hnot, ↓reduceIte])
  have hwCut_eq : ∀ y ∈ closedBall c r₃, wCut y = w y := fun y hy => by
    have hyR : y ∈ closedBall c R := closedBall_subset_closedBall (by dsimp only [r₃]; linarith) hy
    simp only [wCut, hyR, ↓reduceIte, hη_one y hy, one_mul]
  have hmoll_eq_r₂ : ∀ x ∈ closedBall c r₂,
      pvMoll (n := n) ε (Ω.indicator w) x = pvMoll (n := n) ε wCut x := fun x hx => by
    refine mollify_congr_closedBall hε fun y hy => ?_
    have hy3 : y ∈ closedBall c r₃ := by
      rw [mem_closedBall, dist_eq_norm] at hx hy ⊢
      calc ‖y - c‖ = ‖(y - x) + (x - c)‖ := by abel_nf
        _ ≤ ‖y - x‖ + ‖x - c‖ := norm_add_le _ _
        _ ≤ r₃ := by dsimp only [r₁, r₂, r₃] at hx hε_le ⊢; linarith
    have hyΩ : y ∈ Ω := hball (closedBall_subset_closedBall (by dsimp only [r₃]; linarith) hy3)
    rw [indicator_of_mem hyΩ, hwCut_eq y hy3]
  obtain ⟨Mw, hMw⟩ := (isCompact_closedBall c R).exists_bound_of_continuousOn (hw_cont.mono hball)
  have hmoll_ge : ∀ x ∈ closedBall c r₂, w x ≤ pvMoll (n := n) ε wCut x := fun x hx => by
    have hball_x : ball x (R / 3) ⊆ closedBall c R := fun y hy => by
      rw [mem_closedBall, dist_eq_norm] at hx ⊢
      rw [mem_ball, dist_eq_norm] at hy
      calc ‖y - c‖ = ‖(y - x) + (x - c)‖ := by abel_nf
        _ ≤ ‖y - x‖ + ‖x - c‖ := norm_add_le _ _
        _ ≤ R := by dsimp only [r₂] at hx; linarith
    have hε_lt3 : ε < R / 3 := by dsimp only [r₁] at hε_le; linarith
    have hle := le_mollify_of_isKSubharmonicOn hk1 hkN hΩ hw_sub hε hε_lt3
      (hball_x.trans hball) (fun _ _ => rfl) (fun y hy => hMw y (hball_x hy))
    refine hle.trans_eq ?_
    refine (mollify_congr_closedBall hε fun y hy => ?_).trans (hmoll_eq_r₂ x hx)
    exact (indicator_of_mem (hball (hball_x (closedBall_subset_ball hε_lt3 hy))) w).symm
  have hmoll_cont : Continuous (pvMoll (n := n) ε wCut) :=
    (contDiff_pvMoll hε hwCut_cont.locallyIntegrable).continuous
  have hχ_supp : HasCompactSupport χ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c r₂) fun x hx => ?_
    simp only [Function.mem_support, ne_eq] at hx
    by_contra hnot
    have hgt : r₂ < ‖x - c‖ := by simpa only [mem_closedBall, dist_eq_norm, not_le] using hnot
    exact hx (hχ_zero x hgt.le)
  have h1_int : Integrable (fun x => χ x * pvMoll (n := n) ε wCut x) volume :=
    (hχ_cont.mul hmoll_cont).integrable_of_hasCompactSupport hχ_supp.mul_right
  have h2_int : Integrable (fun x => χ x * wCut x) volume :=
    (hχ_cont.mul hwCut_cont).integrable_of_hasCompactSupport hχ_supp.mul_right
  have hF_swap : ∫ x : E, χ x * pvMoll (n := n) ε wCut x =
      ∫ y : E, pvMoll (n := n) ε χ y * wCut y := by
    let F : E → E → ℝ := fun x y => χ x * radMollifier (n := n) ε (x - y) * wCut y
    have hF_cont : Continuous (Function.uncurry F) :=
      ((hχ_cont.comp continuous_fst).mul
        ((contDiff_radMollifier ε).continuous.comp (continuous_fst.sub continuous_snd))).mul
        (hwCut_cont.comp continuous_snd)
    have hF_supp : HasCompactSupport (Function.uncurry F) := by
      refine HasCompactSupport.of_support_subset_isCompact
        ((isCompact_closedBall c r₂).prod (isCompact_closedBall c R)) fun p hp => ?_
      simp only [Function.mem_support, Function.uncurry, F, ne_eq] at hp
      refine ⟨?_, ?_⟩
      · by_contra hnot
        have hgt : r₂ < ‖p.1 - c‖ := by simpa only [mem_closedBall, dist_eq_norm, not_le] using hnot
        exact hp (by rw [hχ_zero p.1 hgt.le, zero_mul, zero_mul])
      · by_contra hnot
        exact hp (by dsimp only [wCut]; simp only [hnot, ↓reduceIte, mul_zero])
    calc ∫ x : E, χ x * pvMoll (n := n) ε wCut x
        = ∫ x : E, ∫ y : E, F x y := by
            refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            dsimp only
            rw [mollify_eq_integral_sub, ← integral_const_mul]
            refine integral_congr_ae (Eventually.of_forall fun y => ?_)
            dsimp only [F]; ring
      _ = ∫ y : E, ∫ x : E, F x y := integral_integral_swap_of_hasCompactSupport hF_cont hF_supp
      _ = ∫ y : E, pvMoll (n := n) ε χ y * wCut y := by
            refine integral_congr_ae (Eventually.of_forall fun y => ?_)
            dsimp only
            rw [mollify_eq_integral_sub, ← integral_mul_const]
            refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            dsimp only [F]
            have hneg : radMollifier (n := n) ε (x - y) = radMollifier (n := n) ε (y - x) := by
              rw [← radMollifier_neg, neg_sub]
            rw [hneg]; ring
  have hχ_moll_diff : ∀ y : E, |pvMoll (n := n) ε χ y - χ y| ≤ L * ε := fun y => by
    rw [mollify_apply]
    have h1 : χ y = ∫ z : E, radMollifier (n := n) ε z * χ y := by
      rw [integral_mul_const, integral_radMollifier hε, one_mul]
    have hrm_int : Integrable (radMollifier (n := n) ε) volume :=
      (contDiff_radMollifier ε).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_radMollifier hε)
    have hprod_int : Integrable (fun z : E => radMollifier (n := n) ε z * χ (y - z)) volume :=
      ((contDiff_radMollifier ε).continuous.mul
        (hχ_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        (hasCompactSupport_radMollifier hε).mul_right
    rw [h1, ← integral_sub hprod_int (hrm_int.mul_const _)]
    have heq : (fun z : E => radMollifier (n := n) ε z * χ (y - z) -
        radMollifier (n := n) ε z * χ y) =
        fun z => radMollifier (n := n) ε z * (χ (y - z) - χ y) := funext fun z => by ring
    rw [heq]
    calc |∫ z : E, radMollifier (n := n) ε z * (χ (y - z) - χ y)|
        ≤ ∫ z : E, ‖radMollifier (n := n) ε z * (χ (y - z) - χ y)‖ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ z : E, radMollifier (n := n) ε z * (L * ε) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (hrm_int.mul_const _) (Eventually.of_forall fun z => ?_)
          dsimp only
          by_cases hz : ‖z‖ < ε
          · rw [norm_mul, Real.norm_of_nonneg (radMollifier_nonneg hε z), Real.norm_eq_abs]
            refine mul_le_mul_of_nonneg_left ?_ (radMollifier_nonneg hε z)
            have hlip := hL_lip (y - z) y
            rw [sub_sub_cancel_left, norm_neg] at hlip
            exact hlip.trans (mul_le_mul_of_nonneg_left hz.le hL_nn)
          · rw [radMollifier_eq_zero_of_le_norm hε (not_lt.mp hz), zero_mul, norm_zero, zero_mul]
      _ = L * ε := by rw [integral_mul_const, integral_radMollifier hε, one_mul]
  have hχ_moll_cont : Continuous (pvMoll (n := n) ε χ) :=
    (contDiff_pvMoll hε hχ_cont.locallyIntegrable).continuous
  have hdiff_sub_int : Integrable (fun y => (pvMoll (n := n) ε χ y - χ y) * wCut y) volume :=
    ((hχ_moll_cont.sub hχ_cont).mul hwCut_cont).integrable_of_hasCompactSupport hwCut_supp.mul_left
  have hw_abs_int : IntegrableOn (fun y => |w y|) (closedBall c R) volume :=
    (continuous_abs.comp_continuousOn (hw_cont.mono hball)).integrableOn_compact
      (isCompact_closedBall c R)
  calc ∫ x in closedBall c r₁, |pvMoll (n := n) ε (Ω.indicator w) x - w x|
      = ∫ x in closedBall c r₁, χ x * (pvMoll (n := n) ε wCut x - wCut x) := by
          refine setIntegral_congr_fun measurableSet_closedBall fun x hx => ?_
          have hx2 : x ∈ closedBall c r₂ :=
            closedBall_subset_closedBall (by dsimp only [r₁, r₂]; linarith) hx
          have hx3 : x ∈ closedBall c r₃ :=
            closedBall_subset_closedBall (by dsimp only [r₁, r₃]; linarith) hx
          rw [hχ_one x hx, one_mul, hmoll_eq_r₂ x hx2, hwCut_eq x hx3,
            abs_of_nonneg (sub_nonneg.mpr (hmoll_ge x hx2))]
    _ ≤ ∫ x : E, χ x * (pvMoll (n := n) ε wCut x - wCut x) := by
          refine setIntegral_le_integral ?_ (Eventually.of_forall fun x => ?_)
          · have heq : (fun x => χ x * (pvMoll (n := n) ε wCut x - wCut x)) =
                fun x => χ x * pvMoll (n := n) ε wCut x - χ x * wCut x := funext fun x => by ring
            rw [heq]; exact h1_int.sub h2_int
          · dsimp only
            by_cases hx : ‖x - c‖ < r₂
            · have hx2 : x ∈ closedBall c r₂ := by
                rw [mem_closedBall, dist_eq_norm]; exact hx.le
              have hx3 : x ∈ closedBall c r₃ :=
                closedBall_subset_closedBall (by dsimp only [r₂, r₃]; linarith) hx2
              rw [hwCut_eq x hx3]
              exact mul_nonneg (hχ_nn x) (sub_nonneg.mpr (hmoll_ge x hx2))
            · rw [hχ_zero x (not_lt.mp hx), zero_mul]; exact le_rfl
    _ = (∫ x : E, χ x * pvMoll (n := n) ε wCut x) - ∫ x : E, χ x * wCut x := by
          have heq : (fun x => χ x * (pvMoll (n := n) ε wCut x - wCut x)) =
              fun x => χ x * pvMoll (n := n) ε wCut x - χ x * wCut x := funext fun x => by ring
          rw [heq, integral_sub h1_int h2_int]
    _ = ∫ y : E, (pvMoll (n := n) ε χ y - χ y) * wCut y := by
          have hmc_int : Integrable (fun y => pvMoll (n := n) ε χ y * wCut y) volume :=
            (hχ_moll_cont.mul hwCut_cont).integrable_of_hasCompactSupport hwCut_supp.mul_left
          rw [hF_swap, ← integral_sub hmc_int h2_int]
          refine integral_congr_ae (Eventually.of_forall fun y => ?_); dsimp only; ring
    _ ≤ ∫ y : E, ‖(pvMoll (n := n) ε χ y - χ y) * wCut y‖ := by
          exact (le_abs_self _).trans
            (by rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _)
    _ ≤ ∫ y : E, (closedBall c R).indicator (fun z => (L * ε) * |w z|) y := by
          have hind_int : Integrable ((closedBall c R).indicator (fun z => (L * ε) * |w z|))
              volume :=
            IntegrableOn.integrable_indicator (hw_abs_int.const_mul (L * ε))
              measurableSet_closedBall
          refine integral_mono hdiff_sub_int.norm hind_int fun y => ?_
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          by_cases hy : y ∈ closedBall c R
          · rw [indicator_of_mem hy]
            simp only [wCut, hy, ↓reduceIte, abs_mul, abs_of_nonneg (hη_nn y)]
            have h1 : |pvMoll (n := n) ε χ y - χ y| ≤ L * ε := hχ_moll_diff y
            have h2 : η y * |w y| ≤ |w y| := by
              nlinarith [hη_le1 y, abs_nonneg (w y)]
            exact mul_le_mul h1 h2 (mul_nonneg (hη_nn y) (abs_nonneg _))
              (mul_nonneg hL_nn hε.le)
          · simp only [indicator_of_notMem hy, wCut, hy, ↓reduceIte, abs_zero, mul_zero, le_rfl]
    _ = L * ε * ∫ y in closedBall c R, |w y| := by
          rw [integral_indicator measurableSet_closedBall, integral_const_mul]

/-- Uniform equicontinuity and boundedness of mollifications `pvMoll ε (Ω.indicator (WSeq m))`
on `closedBall c (R / 6)` from a uniform `L^1` bound on `closedBall c R`. -/
private lemma mollify_equicontinuous_on_ball {Ω : Set E} {c : E} {R ε C : ℝ}
    (_hR : 0 < R) (hball : closedBall c R ⊆ Ω) (hε : 0 < ε) (hε_le : ε ≤ R / 6)
    {WSeq : ℕ → E → ℝ} (hW_cont : ∀ m, ContinuousOn (WSeq m) Ω)
    (hW_l1 : ∀ m, ∫ y in closedBall c R, |WSeq m y| ≤ C) :
    (∃ M : ℝ, ∀ m, ∀ x ∈ closedBall c (R / 6),
      |pvMoll (n := n) ε (Ω.indicator (WSeq m)) x| ≤ M) ∧
    (∀ x ∈ closedBall c (R / 6), ∀ η > 0, ∃ δ > 0, ∀ m, ∀ y ∈ closedBall c (R / 6),
      ‖y - x‖ < δ →
      |pvMoll (n := n) ε (Ω.indicator (WSeq m)) y -
        pvMoll (n := n) ε (Ω.indicator (WSeq m)) x| < η) := by
  have hC_nn : 0 ≤ C := (setIntegral_nonneg measurableSet_closedBall fun _ _ => abs_nonneg _).trans
    (hW_l1 0)
  have hW_int : ∀ m, IntegrableOn (fun y => |WSeq m y|) (closedBall c R) volume := fun m =>
    (continuous_abs.comp_continuousOn ((hW_cont m).mono hball)).integrableOn_compact
      (isCompact_closedBall c R)
  have hsub_y : ∀ x ∈ closedBall c (R / 6), ∀ y : E, ‖x - y‖ < ε → y ∈ closedBall c R :=
    fun x hx y hy => by
      rw [mem_closedBall, dist_eq_norm] at hx ⊢
      calc ‖y - c‖ = ‖-(x - y) + (x - c)‖ := by abel_nf
        _ ≤ ‖-(x - y)‖ + ‖x - c‖ := norm_add_le _ _
        _ = ‖x - y‖ + ‖x - c‖ := by rw [norm_neg]
        _ ≤ R := by linarith
  have hmoll_eq_set : ∀ m, ∀ x ∈ closedBall c (R / 6),
      pvMoll (n := n) ε (Ω.indicator (WSeq m)) x =
        ∫ y in closedBall c R, radMollifier (n := n) ε (x - y) * WSeq m y := fun m x hx => by
    rw [mollify_eq_integral_sub]
    symm
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).trans
      (integral_congr_ae (Eventually.of_forall fun y => ?_))
    · have hge : ε ≤ ‖x - y‖ := by
        by_contra hlt; push Not at hlt; exact hy (hsub_y x hx y hlt)
      rw [radMollifier_eq_zero_of_le_norm hε hge, zero_mul]
    · dsimp only
      by_cases hy : y ∈ closedBall c R
      · rw [indicator_of_mem (hball hy)]
      · have hge : ε ≤ ‖x - y‖ := by
          by_contra hlt; push Not at hlt; exact hy (hsub_y x hx y hlt)
        rw [radMollifier_eq_zero_of_le_norm hε hge, zero_mul, zero_mul]
  set M_ε : ℝ := (radBumpIntegral n)⁻¹ * ε⁻¹ ^ (n + 1)
  have hM_ε_nn : 0 ≤ M_ε := mul_nonneg (inv_nonneg.mpr (radBumpIntegral_pos n).le)
    (pow_nonneg (inv_nonneg.mpr hε.le) _)
  have hrm_le : ∀ z : E, radMollifier (n := n) ε z ≤ M_ε := fun z => by
    rw [radMollifier_def]
    exact mul_le_of_le_one_right hM_ε_nn (radBump_le_one _)
  obtain ⟨L_ε, hL_ε_nn, hL_ε⟩ := exists_lipschitz_radMollifier (n := n) hε
  constructor
  · refine ⟨M_ε * C, fun m x hx => ?_⟩
    rw [hmoll_eq_set m x hx]
    calc |∫ y in closedBall c R, radMollifier (n := n) ε (x - y) * WSeq m y|
        ≤ ∫ y in closedBall c R, ‖radMollifier (n := n) ε (x - y) * WSeq m y‖ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ y in closedBall c R, M_ε * |WSeq m y| := by
          refine setIntegral_mono_on ?_ ((hW_int m).const_mul M_ε) measurableSet_closedBall
            fun y _ => ?_
          · exact (((contDiff_radMollifier ε).continuous.comp
              (continuous_const.sub continuous_id)).continuousOn.mul
              ((hW_cont m).mono hball)).norm.integrableOn_compact (isCompact_closedBall c R)
          · rw [norm_mul, Real.norm_of_nonneg (radMollifier_nonneg hε _), Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hrm_le _) (abs_nonneg _)
      _ = M_ε * ∫ y in closedBall c R, |WSeq m y| := integral_const_mul _ _
      _ ≤ M_ε * C := mul_le_mul_of_nonneg_left (hW_l1 m) hM_ε_nn
  · intro x hx η hη
    refine ⟨η / (L_ε * C + 1), by positivity, fun m y hy hdist => ?_⟩
    rw [hmoll_eq_set m y hy, hmoll_eq_set m x hx]
    have hint : ∀ z : E, IntegrableOn (fun w => radMollifier (n := n) ε (z - w) * WSeq m w)
        (closedBall c R) volume := fun z =>
      (((contDiff_radMollifier ε).continuous.comp
        (continuous_const.sub continuous_id)).continuousOn.mul
        ((hW_cont m).mono hball)).integrableOn_compact (isCompact_closedBall c R)
    rw [← integral_sub (hint y) (hint x)]
    have heq : (fun w => radMollifier (n := n) ε (y - w) * WSeq m w -
        radMollifier (n := n) ε (x - w) * WSeq m w) =
        fun w => (radMollifier (n := n) ε (y - w) - radMollifier (n := n) ε (x - w)) *
          WSeq m w := funext fun w => by ring
    rw [heq]
    have hbound : |∫ w in closedBall c R,
        (radMollifier (n := n) ε (y - w) - radMollifier (n := n) ε (x - w)) * WSeq m w| ≤
        (L_ε * ‖y - x‖) * C := by
      calc |∫ w in closedBall c R,
            (radMollifier (n := n) ε (y - w) - radMollifier (n := n) ε (x - w)) * WSeq m w|
          ≤ ∫ w in closedBall c R,
              ‖(radMollifier (n := n) ε (y - w) - radMollifier (n := n) ε (x - w)) * WSeq m w‖ := by
            rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
        _ ≤ ∫ w in closedBall c R, (L_ε * ‖y - x‖) * |WSeq m w| := by
            refine setIntegral_mono_on ?_ ((hW_int m).const_mul _) measurableSet_closedBall
              fun w _ => ?_
            · exact ((((contDiff_radMollifier ε).continuous.comp
                (continuous_const.sub continuous_id)).sub
                ((contDiff_radMollifier ε).continuous.comp
                (continuous_const.sub continuous_id))).continuousOn.mul
                ((hW_cont m).mono hball)).norm.integrableOn_compact (isCompact_closedBall c R)
            · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
              have hlip := hL_ε (y - w) (x - w)
              rw [sub_sub_sub_cancel_right] at hlip
              exact mul_le_mul_of_nonneg_right hlip (abs_nonneg _)
        _ = (L_ε * ‖y - x‖) * ∫ w in closedBall c R, |WSeq m w| := integral_const_mul _ _
        _ ≤ (L_ε * ‖y - x‖) * C := mul_le_mul_of_nonneg_left (hW_l1 m) (by positivity)
    have hlt : (L_ε * ‖y - x‖) * C < η := by
      have h1 : (L_ε * C + 1) * ‖y - x‖ < η := by
        rwa [lt_div_iff₀' (by positivity : (0 : ℝ) < L_ε * C + 1)] at hdist
      nlinarith [norm_nonneg (y - x)]
    exact hbound.trans_lt hlt

/-- **Hörmander $L^1_{\mathrm{loc}}$ compactness for viscosity $k$-subharmonic functions**:
any sequence of continuous nonpositive $k$-subharmonic functions on an open nonempty domain
`Ω ⊆ E` that is uniformly bounded in `L^1(K)` for every compact `K ⊆ Ω` admits a strictly
monotone subsequence converging almost everywhere on `Ω` to a function `W ∈ PhiKSubharmonic k Ω`
with `W ≤ 0` on `Ω`. -/
theorem exists_subseq_ae_tendsto_of_isKSubharmonicOn {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩ_ne : Ω.Nonempty) {WSeq : ℕ → E → ℝ}
    (hW_cont : ∀ m, ContinuousOn (WSeq m) Ω)
    (hW_sub : ∀ m, IsKSubharmonicOn k Ω (fun x => (WSeq m x : EReal)))
    (hW_nonpos : ∀ m, ∀ x ∈ Ω, WSeq m x ≤ 0)
    (hW_l1 : ∀ K : Set E, IsCompact K → K ⊆ Ω → ∃ C : ℝ, ∀ m, ∫ x in K, |WSeq m x| ≤ C) :
    ∃ (φ : ℕ → ℕ) (W : E → EReal),
      StrictMono φ ∧ W ∈ PhiKSubharmonic k Ω ∧ (∀ x ∈ Ω, W x ≤ 0) ∧
      ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun m => (WSeq (φ m) x : EReal)) atTop (𝓝 (W x)) := by
  classical
  obtain ⟨c, r, hr_pos, hr_sub, hball_union⟩ :=
    exists_countable_ball_cover hΩ hΩ_ne (by norm_num : (1 : ℝ) < 6)
  let R : ℕ → ℝ := fun p => 6 * r p
  have hR_pos : ∀ p, 0 < R p := fun p => by dsimp only [R]; linarith [hr_pos p]
  have hR_div6 : ∀ p, R p / 6 = r p := fun p => by dsimp only [R]; ring
  let K : ℕ → Set E := fun p => closedBall (c p) (r p)
  have hK_comp : ∀ p, IsCompact (K p) := fun p => isCompact_closedBall _ _
  have hK_sub : ∀ p, K p ⊆ Ω := fun p =>
    (closedBall_subset_closedBall (by linarith [hr_pos p])).trans (hr_sub p)
  choose Cp hCp using fun p => hW_l1 (closedBall (c p) (R p)) (isCompact_closedBall _ _) (hr_sub p)
  have hCp_nn : ∀ p, 0 ≤ Cp p := fun p =>
    (setIntegral_nonneg measurableSet_closedBall fun _ _ => abs_nonneg _).trans (hCp p 0)
  choose Lp hLp_nn hLp using fun p =>
    hormander_mollify_l1_bound hk1 hkN hΩ (hR_pos p) (hr_sub p)
  let eps : ℕ → ℕ → ℝ := fun p q => r p / ((q : ℝ) + 1)
  have heps_pos : ∀ p q, 0 < eps p q := fun p q => div_pos (hr_pos p) (by positivity)
  have heps_le : ∀ p q, eps p q ≤ R p / 6 := fun p q => by
    rw [hR_div6]
    exact div_le_self (hr_pos p).le (by linarith [Nat.cast_nonneg (α := ℝ) q])
  -- Step 1: Diagonal extraction making all `(p, q)` mollifications converge uniformly on `K p`
  have hstep_moll : ∀ (j : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ (τ : ℕ → ℕ) (f : E → ℝ), StrictMono τ ∧
        TendstoUniformlyOn
          (fun m => pvMoll (n := n) (eps (Nat.unpair j).1 (Nat.unpair j).2)
            (Ω.indicator (WSeq (ψ (τ m))))) f atTop (K (Nat.unpair j).1) := fun j ψ _ => by
    set p := (Nat.unpair j).1
    set q := (Nat.unpair j).2
    have heq_eq := mollify_equicontinuous_on_ball (hR_pos p) (hr_sub p) (heps_pos p q)
      (heps_le p q) (fun m => hW_cont (ψ m)) (fun m => hCp p (ψ m))
    rw [hR_div6 p] at heq_eq
    obtain ⟨τ, f, hτ_mono, _, hτ_unif⟩ :=
      exists_subseq_tendstoUniformlyOn_of_equicontinuous (hK_comp p) heq_eq.1 heq_eq.2
    exact ⟨τ, f, hτ_mono, hτ_unif⟩
  let next : ℕ → {p : (ℕ → ℕ) × (E → ℝ) // StrictMono p.1} →
      {p : (ℕ → ℕ) × (E → ℝ) // StrictMono p.1} := fun j s =>
    let h := hstep_moll j s.1.1 s.2
    ⟨(s.1.1 ∘ Classical.choose h, Classical.choose (Classical.choose_spec h)),
      s.2.comp (Classical.choose_spec (Classical.choose_spec h)).1⟩
  let base : {p : (ℕ → ℕ) × (E → ℝ) // StrictMono p.1} :=
    let h := hstep_moll 0 id strictMono_id
    ⟨(Classical.choose h, Classical.choose (Classical.choose_spec h)),
      (Classical.choose_spec (Classical.choose_spec h)).1⟩
  let seq : ℕ → {p : (ℕ → ℕ) × (E → ℝ) // StrictMono p.1} :=
    Nat.rec base (fun j prev => next (j + 1) prev)
  have hseq_sub : ∀ j, ∃ τ : ℕ → ℕ, StrictMono τ ∧ (seq (j + 1)).1.1 = (seq j).1.1 ∘ τ := fun j =>
    ⟨Classical.choose (hstep_moll (j + 1) (seq j).1.1 (seq j).2),
      (Classical.choose_spec (Classical.choose_spec (hstep_moll (j + 1) (seq j).1.1 (seq j).2))).1,
      rfl⟩
  have hsub_le : ∀ i j, i ≤ j →
      ∃ α : ℕ → ℕ, StrictMono α ∧ (seq j).1.1 = (seq i).1.1 ∘ α := by
    intro i j hij
    induction hij with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | step _ ih =>
      obtain ⟨α, hα, heq⟩ := ih
      obtain ⟨τ, hτ, hnext⟩ := hseq_sub _
      exact ⟨α ∘ τ, hα.comp hτ, by rw [hnext, heq]; rfl⟩
  let φ₀ : ℕ → ℕ := fun m => (seq m).1.1 m
  have hφ₀_mono : StrictMono φ₀ := by
    refine strictMono_nat_of_lt_succ fun m => ?_
    obtain ⟨τ, hτ, hnext⟩ := hseq_sub m
    dsimp only [φ₀]
    rw [hnext, Function.comp_apply]
    exact (seq m).2 (lt_of_lt_of_le (Nat.lt_succ_self m) (hτ.id_le (m + 1)))
  have hφ₀_unif : ∀ p q : ℕ, ∃ f : E → ℝ, TendstoUniformlyOn
      (fun m => pvMoll (n := n) (eps p q) (Ω.indicator (WSeq (φ₀ m)))) f atTop (K p) := by
    intro p q
    set j := Nat.pair p q
    have hpq : Nat.unpair j = (p, q) := Nat.unpair_pair p q
    have hj_lim : TendstoUniformlyOn
        (fun m => pvMoll (n := n) (eps (Nat.unpair j).1 (Nat.unpair j).2)
          (Ω.indicator (WSeq ((seq j).1.1 m))))
        (seq j).1.2 atTop (K (Nat.unpair j).1) := by
      cases j with
      | zero =>
        exact (Classical.choose_spec (Classical.choose_spec (hstep_moll 0 id strictMono_id))).2
      | succ k =>
        exact (Classical.choose_spec (Classical.choose_spec
          (hstep_moll (k + 1) (seq k).1.1 (seq k).2))).2
    rw [hpq] at hj_lim
    refine ⟨(seq j).1.2, ?_⟩
    rw [Metric.tendstoUniformlyOn_iff] at hj_lim ⊢
    intro η hη
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hj_lim η hη)
    refine eventually_atTop.mpr ⟨max j N, fun m hm x hx => ?_⟩
    obtain ⟨α, hα, heq⟩ := hsub_le j m (le_of_max_le_left hm)
    dsimp only [φ₀]
    rw [heq, Function.comp_apply]
    exact hN (α m) ((le_of_max_le_right hm).trans (hα.id_le m)) x hx
  -- Step 2: `L^1(K p)` Cauchy property for `WSeq ∘ φ₀`
  have hl1_cauchy : ∀ p : ℕ, ∀ η > 0, ∃ N : ℕ, ∀ a ≥ N, ∀ b ≥ N,
      ∫ x in K p, |WSeq (φ₀ a) x - WSeq (φ₀ b) x| < η := fun p η hη => by
    obtain ⟨q, hq⟩ := exists_nat_gt (3 * Lp p * r p * Cp p / η)
    have hq_bound : Lp p * eps p q * Cp p < η / 3 := by
      dsimp only [eps]
      have hpos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
      have h1 : 3 * Lp p * r p * Cp p / η < (q : ℝ) + 1 := hq.trans (by linarith)
      rw [div_lt_iff₀ hη] at h1
      have h2 : Lp p * (r p / ((q : ℝ) + 1)) * Cp p =
          (Lp p * r p * Cp p) / ((q : ℝ) + 1) := by ring
      rw [h2, div_lt_iff₀ hpos]
      linarith
    obtain ⟨f, hf⟩ := hφ₀_unif p q
    set Vp : ℝ := volume.real (K p)
    have hVp_nn : 0 ≤ Vp := ENNReal.toReal_nonneg
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hf (η / (6 * (Vp + 1))) (by positivity))
    refine ⟨N, fun a ha b hb => ?_⟩
    have hma := hLp p (hW_cont (φ₀ a)) (hW_sub (φ₀ a)) (hW_nonpos (φ₀ a))
      (heps_pos p q) (heps_le p q)
    have hmb := hLp p (hW_cont (φ₀ b)) (hW_sub (φ₀ b)) (hW_nonpos (φ₀ b))
      (heps_pos p q) (heps_le p q)
    rw [hR_div6 p] at hma hmb
    have hma_lt : ∫ x in K p, |pvMoll (n := n) (eps p q) (Ω.indicator (WSeq (φ₀ a))) x -
        WSeq (φ₀ a) x| < η / 3 :=
      (hma.trans (mul_le_mul_of_nonneg_left (hCp p (φ₀ a))
        (mul_nonneg (hLp_nn p) (heps_pos p q).le))).trans_lt hq_bound
    have hmb_lt : ∫ x in K p, |pvMoll (n := n) (eps p q) (Ω.indicator (WSeq (φ₀ b))) x -
        WSeq (φ₀ b) x| < η / 3 :=
      (hmb.trans (mul_le_mul_of_nonneg_left (hCp p (φ₀ b))
        (mul_nonneg (hLp_nn p) (heps_pos p q).le))).trans_lt hq_bound
    have hcont_moll : ∀ m, ContinuousOn
        (pvMoll (n := n) (eps p q) (Ω.indicator (WSeq m))) (K p) := fun m => by
      have hloc : LocallyIntegrable ((closedBall (c p) (R p)).indicator (WSeq m)) volume :=
        (((hW_cont m).mono (hr_sub p)).integrableOn_compact
          (isCompact_closedBall _ _)).integrable_indicator
          measurableSet_closedBall |>.locallyIntegrable
      refine (contDiff_pvMoll (heps_pos p q) hloc).continuous.continuousOn.congr fun x hx => ?_
      refine mollify_congr_closedBall (heps_pos p q) fun y hy => ?_
      have hyR : y ∈ closedBall (c p) (R p) := by
        rw [mem_closedBall, dist_eq_norm] at hx hy ⊢
        have hεr := heps_le p q; rw [hR_div6] at hεr
        calc ‖y - c p‖ = ‖(y - x) + (x - c p)‖ := by abel_nf
          _ ≤ ‖y - x‖ + ‖x - c p‖ := norm_add_le _ _
          _ ≤ R p := by dsimp only [R]; linarith [hr_pos p]
      rw [indicator_of_mem (hr_sub p hyR), indicator_of_mem hyR]
    have hmid_le : ∫ x in K p, |pvMoll (n := n) (eps p q) (Ω.indicator (WSeq (φ₀ a))) x -
        pvMoll (n := n) (eps p q) (Ω.indicator (WSeq (φ₀ b))) x| < η / 3 := by
      have hint_mid : IntegrableOn (fun x =>
          |pvMoll (n := n) (eps p q) (Ω.indicator (WSeq (φ₀ a))) x -
            pvMoll (n := n) (eps p q) (Ω.indicator (WSeq (φ₀ b))) x|) (K p) volume :=
        (continuous_abs.comp_continuousOn
          ((hcont_moll (φ₀ a)).sub (hcont_moll (φ₀ b)))).integrableOn_compact (hK_comp p)
      have hpt : ∀ x ∈ K p,
          |pvMoll (n := n) (eps p q) (Ω.indicator (WSeq (φ₀ a))) x -
            pvMoll (n := n) (eps p q) (Ω.indicator (WSeq (φ₀ b))) x| ≤
          η / (3 * (Vp + 1)) := fun x hx => by
        have h1 : |f x - pvMoll (n := n) (eps p q) (Ω.indicator (WSeq (φ₀ a))) x| <
            η / (6 * (Vp + 1)) := by simpa only [Real.dist_eq] using hN a ha x hx
        have h2 : |f x - pvMoll (n := n) (eps p q) (Ω.indicator (WSeq (φ₀ b))) x| <
            η / (6 * (Vp + 1)) := by simpa only [Real.dist_eq] using hN b hb x hx
        rw [abs_sub_comm (f x)] at h1
        have h3 := abs_sub_le (pvMoll (n := n) (eps p q) (Ω.indicator (WSeq (φ₀ a))) x) (f x)
          (pvMoll (n := n) (eps p q) (Ω.indicator (WSeq (φ₀ b))) x)
        have hsum : η / (6 * (Vp + 1)) + η / (6 * (Vp + 1)) = η / (3 * (Vp + 1)) := by
          field_simp; ring
        linarith
      have hle := setIntegral_mono_on hint_mid (integrableOn_const (hK_comp p).measure_lt_top.ne)
        measurableSet_closedBall hpt
      rw [setIntegral_const, smul_eq_mul] at hle
      have hstrict : Vp * (η / (3 * (Vp + 1))) < η / 3 := by
        rw [mul_div_assoc', div_lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * (Vp + 1)) (by norm_num)]
        nlinarith
      exact hle.trans_lt hstrict
    have hint_diff : IntegrableOn (fun x => |WSeq (φ₀ a) x - WSeq (φ₀ b) x|) (K p) volume :=
      (continuous_abs.comp_continuousOn
        (((hW_cont (φ₀ a)).mono (hK_sub p)).sub
          ((hW_cont (φ₀ b)).mono (hK_sub p)))).integrableOn_compact (hK_comp p)
    have hint_a : IntegrableOn (fun x =>
        |pvMoll (n := n) (eps p q) (Ω.indicator (WSeq (φ₀ a))) x - WSeq (φ₀ a) x|) (K p) volume :=
      (continuous_abs.comp_continuousOn
        ((hcont_moll (φ₀ a)).sub ((hW_cont (φ₀ a)).mono (hK_sub p)))).integrableOn_compact
        (hK_comp p)
    have hint_b : IntegrableOn (fun x =>
        |pvMoll (n := n) (eps p q) (Ω.indicator (WSeq (φ₀ b))) x - WSeq (φ₀ b) x|) (K p) volume :=
      (continuous_abs.comp_continuousOn
        ((hcont_moll (φ₀ b)).sub ((hW_cont (φ₀ b)).mono (hK_sub p)))).integrableOn_compact
        (hK_comp p)
    have hint_ab : IntegrableOn (fun x =>
        |pvMoll (n := n) (eps p q) (Ω.indicator (WSeq (φ₀ a))) x -
          pvMoll (n := n) (eps p q) (Ω.indicator (WSeq (φ₀ b))) x|) (K p) volume :=
      (continuous_abs.comp_continuousOn
        ((hcont_moll (φ₀ a)).sub (hcont_moll (φ₀ b)))).integrableOn_compact (hK_comp p)
    have hint_aab : IntegrableOn (fun x =>
        |pvMoll (n := n) (eps p q) (Ω.indicator (WSeq (φ₀ a))) x - WSeq (φ₀ a) x| +
        |pvMoll (n := n) (eps p q) (Ω.indicator (WSeq (φ₀ a))) x -
          pvMoll (n := n) (eps p q) (Ω.indicator (WSeq (φ₀ b))) x|) (K p) volume :=
      hint_a.add hint_ab
    have htri_int : ∫ x in K p, |WSeq (φ₀ a) x - WSeq (φ₀ b) x| ≤
        ∫ x in K p, ((|pvMoll (n := n) (eps p q) (Ω.indicator (WSeq (φ₀ a))) x -
            WSeq (φ₀ a) x| +
          |pvMoll (n := n) (eps p q) (Ω.indicator (WSeq (φ₀ a))) x -
            pvMoll (n := n) (eps p q) (Ω.indicator (WSeq (φ₀ b))) x|) +
          |pvMoll (n := n) (eps p q) (Ω.indicator (WSeq (φ₀ b))) x - WSeq (φ₀ b) x|) := by
      refine setIntegral_mono_on hint_diff (hint_aab.add hint_b)
        measurableSet_closedBall fun x _ => ?_
      have h1 := abs_sub_le (WSeq (φ₀ a) x)
        (pvMoll (n := n) (eps p q) (Ω.indicator (WSeq (φ₀ a))) x) (WSeq (φ₀ b) x)
      have h2 := abs_sub_le
        (pvMoll (n := n) (eps p q) (Ω.indicator (WSeq (φ₀ a))) x)
        (pvMoll (n := n) (eps p q) (Ω.indicator (WSeq (φ₀ b))) x) (WSeq (φ₀ b) x)
      rw [abs_sub_comm (WSeq (φ₀ a) x)
        (pvMoll (n := n) (eps p q) (Ω.indicator (WSeq (φ₀ a))) x)] at h1
      linarith
    rw [integral_add hint_aab hint_b, integral_add hint_a hint_ab] at htri_int
    linarith
  -- Step 3: Fast subsequence `φ := φ₀ ∘ α` with geometric `L^1(K p)` differences
  have hex_N : ∀ m : ℕ, ∃ Nm : ℕ, ∀ p ≤ m, ∀ a ≥ Nm, ∀ b ≥ Nm,
      ∫ x in K p, |WSeq (φ₀ a) x - WSeq (φ₀ b) x| < (1 / 2 : ℝ) ^ m := fun m => by
    choose Np hNp using fun p => hl1_cauchy p ((1 / 2 : ℝ) ^ m) (by positivity)
    exact ⟨(Finset.range (m + 1)).sup Np, fun p hp a ha b hb =>
      hNp p a ((Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hp))).trans ha)
        b ((Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hp))).trans hb)⟩
  choose Nm hNm using hex_N
  let α : ℕ → ℕ := Nat.rec (Nm 0) (fun m prev => max (prev + 1) (Nm (m + 1)))
  have hα_mono : StrictMono α := strictMono_nat_of_lt_succ fun m => by
    change α m < max (α m + 1) (Nm (m + 1)); omega
  have hα_ge : ∀ m, Nm m ≤ α m := fun m => by
    cases m with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  let φ : ℕ → ℕ := φ₀ ∘ α
  have hφ_mono : StrictMono φ := hφ₀_mono.comp hα_mono
  let V : ℕ → E → ℝ := fun m => WSeq (φ m)
  have hV_geom : ∀ p m, p ≤ m → ∫ x in K p, |V (m + 1) x - V m x| ≤ (1 / 2 : ℝ) ^ m :=
    fun p m hpm => (hNm m p hpm (α (m + 1)) ((hα_ge m).trans (hα_mono (Nat.lt_succ_self m)).le)
      (α m) (hα_ge m)).le
  -- Step 4: A.e. convergence and `L^1` convergence on every `K p`
  let wLim : E → ℝ := fun x => min (limUnder atTop (fun m => V m x)) 0
  have hwLim_nonpos : ∀ x, wLim x ≤ 0 := fun x => min_le_right _ _
  have hKp_ae_and_l1 : ∀ p : ℕ,
      (∀ᵐ x ∂(volume.restrict (K p)), Tendsto (fun m => V m x) atTop (𝓝 (wLim x))) ∧
      IntegrableOn wLim (K p) volume ∧
      Tendsto (fun m => ∫ x in K p, |V m x - wLim x|) atTop (𝓝 0) := fun p => by
    let μp : Measure E := volume.restrict (K p)
    have hV_aem : ∀ m, AEMeasurable (fun x => ENNReal.ofReal |V (m + 1) x - V m x|) μp :=
      fun m => (continuous_abs.comp_continuousOn
        (((hW_cont (φ (m + 1))).mono (hK_sub p)).sub
          ((hW_cont (φ m)).mono (hK_sub p)))).aemeasurable measurableSet_closedBall
        |>.ennreal_ofReal
    have hV_int : ∀ m, IntegrableOn (V m) (K p) volume := fun m =>
      ((hW_cont (φ m)).mono (hK_sub p)).integrableOn_compact (hK_comp p)
    have hV_diff_int : ∀ m l, IntegrableOn (fun x => |V m x - V l x|) (K p) volume := fun m l =>
      (continuous_abs.comp_continuousOn
        (((hW_cont (φ m)).mono (hK_sub p)).sub
          ((hW_cont (φ l)).mono (hK_sub p)))).integrableOn_compact (hK_comp p)
    have htsum_lt : ∫⁻ x, (∑' m : ℕ, ENNReal.ofReal |V (m + 1) x - V m x|) ∂μp < ⊤ := by
      rw [lintegral_tsum hV_aem]
      have hterm : ∀ m : ℕ, ∫⁻ x, ENNReal.ofReal |V (m + 1) x - V m x| ∂μp ≤
          ENNReal.ofReal (if m < p then 2 * Cp p else (1 / 2 : ℝ) ^ m) := fun m => by
        rw [← ofReal_integral_eq_lintegral_ofReal (hV_diff_int (m + 1) m)
          (Eventually.of_forall fun _ => abs_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        split_ifs with hmp
        · have hle_abs : ∫ x in K p, |V (m + 1) x - V m x| ≤
              (∫ x in K p, |V (m + 1) x|) + ∫ x in K p, |V m x| := by
            rw [← integral_add (hV_int (m + 1)).abs (hV_int m).abs]
            exact setIntegral_mono_on (hV_diff_int (m + 1) m)
              ((hV_int (m + 1)).abs.add (hV_int m).abs) measurableSet_closedBall
              fun x _ => abs_sub _ _
          have h1 : ∫ x in K p, |V (m + 1) x| ≤ Cp p :=
            (setIntegral_mono_set (((hW_cont (φ (m + 1))).mono (hr_sub p)).abs.integrableOn_compact
              (isCompact_closedBall _ _)) (Eventually.of_forall fun _ => abs_nonneg _)
              (Eventually.of_forall fun x hx =>
                closedBall_subset_closedBall (by linarith [hr_pos p]) hx)).trans
              (hCp p (φ (m + 1)))
          have h2 : ∫ x in K p, |V m x| ≤ Cp p :=
            (setIntegral_mono_set (((hW_cont (φ m)).mono (hr_sub p)).abs.integrableOn_compact
              (isCompact_closedBall _ _)) (Eventually.of_forall fun _ => abs_nonneg _)
              (Eventually.of_forall fun x hx =>
                closedBall_subset_closedBall (by linarith [hr_pos p]) hx)).trans
              (hCp p (φ m))
          linarith
        · exact hV_geom p m (not_lt.mp hmp)
      refine (CompleteLattice.summable.tsum_le_tsum hterm CompleteLattice.summable).trans_lt ?_
      have hle_sum : ∑' m : ℕ, ENNReal.ofReal (if m < p then 2 * Cp p else (1 / 2 : ℝ) ^ m) ≤
          (∑ m ∈ Finset.range p, ENNReal.ofReal (2 * Cp p)) +
            ∑' m : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
        calc ∑' m : ℕ, ENNReal.ofReal (if m < p then 2 * Cp p else (1 / 2 : ℝ) ^ m)
            ≤ ∑' m : ℕ, ((if m < p then ENNReal.ofReal (2 * Cp p) else 0) +
                ENNReal.ofReal ((1 / 2 : ℝ) ^ m)) := by
              refine CompleteLattice.summable.tsum_le_tsum (fun m => ?_) CompleteLattice.summable
              split_ifs
              · exact le_self_add
              · rw [zero_add]
          _ = (∑' m : ℕ, if m < p then ENNReal.ofReal (2 * Cp p) else 0) +
                ∑' m : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ m) :=
              CompleteLattice.summable.tsum_add CompleteLattice.summable
          _ = (∑ m ∈ Finset.range p, ENNReal.ofReal (2 * Cp p)) +
                ∑' m : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
              congr 1
              rw [tsum_eq_sum (s := Finset.range p)]
              · refine Finset.sum_congr rfl fun m hm => ?_
                simp only [Finset.mem_range.mp hm, ↓reduceIte]
              · intro m hm
                have hge : ¬m < p := by simpa only [Finset.mem_range] using hm
                simp only [hge, ↓reduceIte]
      refine hle_sum.trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
      · exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top
      · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
          (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
        exact ENNReal.ofReal_lt_top
    have hae_tsum_meas : AEMeasurable (fun x => ∑' m : ℕ, ENNReal.ofReal |V (m + 1) x - V m x|)
        μp := by
      have heq : (fun x => ∑' m : ℕ, ENNReal.ofReal |V (m + 1) x - V m x|) =
          fun x => ⨆ N : ℕ,
            (∑ m ∈ Finset.range N, fun y => ENNReal.ofReal |V (m + 1) y - V m y|) x :=
        funext fun x => by
          rw [ENNReal.tsum_eq_iSup_nat]
          refine iSup_congr fun N => by rw [Finset.sum_apply]
      rw [heq]
      exact AEMeasurable.iSup fun N => Finset.aemeasurable_sum _ fun m _ => hV_aem m
    have hae_fin : ∀ᵐ x ∂μp, (∑' m : ℕ, ENNReal.ofReal |V (m + 1) x - V m x|) < ⊤ :=
      ae_lt_top' hae_tsum_meas htsum_lt.ne
    have hae_conv : ∀ᵐ x ∂μp, Tendsto (fun m => V m x) atTop (𝓝 (wLim x)) := by
      filter_upwards [hae_fin, ae_restrict_mem measurableSet_closedBall] with x hx hxK
      have hsumm : Summable (fun m : ℕ => dist (V m x) (V (m + 1) x)) := by
        refine summable_of_sum_range_le
          (c := (∑' m : ℕ, ENNReal.ofReal |V (m + 1) x - V m x|).toReal)
          (fun _ => dist_nonneg) fun N => ?_
        have hsum_le : ENNReal.ofReal (∑ m ∈ Finset.range N, |V (m + 1) x - V m x|) ≤
            ∑' m : ℕ, ENNReal.ofReal |V (m + 1) x - V m x| := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
          exact CompleteLattice.summable.sum_le_tsum (Finset.range N) (fun _ _ => zero_le)
        have h1 := ENNReal.toReal_mono hx.ne hsum_le
        rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h1
        have heq_sum : ∑ m ∈ Finset.range N, dist (V m x) (V (m + 1) x) =
            ∑ m ∈ Finset.range N, |V (m + 1) x - V m x| :=
          Finset.sum_congr rfl fun m _ => by rw [dist_comm, Real.dist_eq]
        rwa [heq_sum]
      obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsumm)
      have ha_nonpos : a ≤ 0 := le_of_tendsto ha (Eventually.of_forall fun m =>
        hW_nonpos (φ m) x (hK_sub p hxK))
      have hlim_eq : wLim x = a := by
        dsimp only [wLim]
        rw [ha.limUnder_eq, min_eq_left ha_nonpos]
      rwa [hlim_eq]
    have hwLim_aesm : AEStronglyMeasurable wLim μp :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun m => (hV_int m).aestronglyMeasurable) hae_conv
    have hfatou : ∀ m ≥ p, ∫⁻ x, ‖V m x - wLim x‖ₑ ∂μp ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) :=
      fun m hm => by
        have hlim_enorm : ∀ᵐ x ∂μp,
            ‖V m x - wLim x‖ₑ = liminf (fun l => ‖V m x - V l x‖ₑ) atTop := by
          filter_upwards [hae_conv] with x hx
          have h1 : Tendsto (fun l => ‖V m x - V l x‖ₑ) atTop (𝓝 ‖V m x - wLim x‖ₑ) :=
            (continuous_eNorm.comp
              (continuous_const.sub continuous_id)).continuousAt.tendsto.comp hx
          exact h1.liminf_eq.symm
        calc ∫⁻ x, ‖V m x - wLim x‖ₑ ∂μp
            = ∫⁻ x, liminf (fun l => ‖V m x - V l x‖ₑ) atTop ∂μp := lintegral_congr_ae hlim_enorm
          _ ≤ liminf (fun l => ∫⁻ x, ‖V m x - V l x‖ₑ ∂μp) atTop :=
              lintegral_liminf_le' fun l =>
                ((hV_int m).aestronglyMeasurable.sub (hV_int l).aestronglyMeasurable).eNorm
          _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
              refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
              obtain ⟨L, hL⟩ := eventually_atTop.mp hb
              set l := max m L
              have h1 := hL l (le_max_right m L)
              have h2 : ∫⁻ x, ‖V m x - V l x‖ₑ ∂μp ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
                have heq : ∫⁻ x, ‖V m x - V l x‖ₑ ∂μp =
                    ENNReal.ofReal (∫ x in K p, |V m x - V l x|) := by
                  rw [ofReal_integral_eq_lintegral_ofReal (hV_diff_int m l)
                    (Eventually.of_forall fun _ => abs_nonneg _)]
                  refine lintegral_congr fun x => by rw [Real.eNorm_eq_ofReal_abs]
                rw [heq]
                exact ENNReal.ofReal_le_ofReal (hNm m p hm (α m) (hα_ge m) (α l)
                  ((hα_ge m).trans (hα_mono.monotone (le_max_left m L)))).le
              exact h1.trans h2
    have hdiff_int_w : ∀ m ≥ p, IntegrableOn (fun x => V m x - wLim x) (K p) volume := fun m hm =>
      ⟨(hV_int m).aestronglyMeasurable.sub hwLim_aesm,
        (hfatou m hm).trans_lt ENNReal.ofReal_lt_top⟩
    have hwLim_int : IntegrableOn wLim (K p) volume := by
      have heq : wLim = fun x => V p x - (V p x - wLim x) := funext fun x => by ring
      rw [heq]; exact (hV_int p).sub (hdiff_int_w p le_rfl)
    have hl1_lim : Tendsto (fun m => ∫ x in K p, |V m x - wLim x|) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ =>
        setIntegral_nonneg measurableSet_closedBall fun _ _ => abs_nonneg _)
        (eventually_atTop.mpr ⟨p, fun m hm => ?_⟩)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
      have h1 := hfatou m hm
      rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m)]
      rw [ofReal_integral_eq_lintegral_ofReal (hdiff_int_w m hm).abs
        (Eventually.of_forall fun _ => abs_nonneg _)]
      exact (lintegral_congr fun x => (Real.eNorm_eq_ofReal_abs _).symm).trans_le h1
    exact ⟨hae_conv, hwLim_int, hl1_lim⟩
  -- Compact-set `L^1` convergence and integrability of `wLim`
  have hcomp_l1 : ∀ K' : Set E, IsCompact K' → K' ⊆ Ω →
      IntegrableOn wLim K' volume ∧
      Tendsto (fun m => ∫ x in K', |V m x - wLim x|) atTop (𝓝 0) := fun K' hK' hK'Ω => by
    obtain ⟨t, ht⟩ := hK'.elim_finite_subcover (fun p => ball (c p) (r p)) (fun _ => isOpen_ball)
      (by rw [hball_union]; exact hK'Ω)
    have hsub : K' ⊆ ⋃ p ∈ t, K p := fun x hx => by
      obtain ⟨p, hpt, hxp⟩ := mem_iUnion₂.mp (ht hx)
      exact mem_iUnion₂.mpr ⟨p, hpt, ball_subset_closedBall hxp⟩
    have hint_u : IntegrableOn wLim (⋃ p ∈ t, K p) volume := by
      clear ht hsub
      induction t using Finset.induction_on with
      | empty => simp [integrableOn_empty]
      | insert a s _ ih =>
        rw [Finset.set_biUnion_insert]
        exact (hKp_ae_and_l1 a).2.1.union ih
    refine ⟨hint_u.mono_set hsub, ?_⟩
    have hsum_lim : Tendsto (fun m => ∑ p ∈ t, ∫ x in K p, |V m x - wLim x|) atTop (𝓝 0) := by
      clear ht hsub hint_u
      induction t using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        simpa only [add_zero] using (hKp_ae_and_l1 a).2.2.add ih
    refine squeeze_zero (fun m => setIntegral_nonneg hK'.measurableSet fun _ _ => abs_nonneg _)
      (fun m => ?_) hsum_lim
    have hV_int_p : ∀ p, IntegrableOn (fun x => |V m x - wLim x|) (K p) volume := fun p =>
      ((((hW_cont (φ m)).mono (hK_sub p)).integrableOn_compact (hK_comp p)).sub
        (hKp_ae_and_l1 p).2.1).abs
    have hV_int_u : IntegrableOn (fun x => |V m x - wLim x|) (⋃ p ∈ t, K p) volume := by
      clear ht hsub hint_u hsum_lim
      induction t using Finset.induction_on with
      | empty => simp [integrableOn_empty]
      | insert a s _ ih =>
        rw [Finset.set_biUnion_insert]
        exact (hV_int_p a).union ih
    have hbiUnion_le : ∫ x in ⋃ p ∈ t, K p, |V m x - wLim x| ≤
        ∑ p ∈ t, ∫ x in K p, |V m x - wLim x| := by
      clear ht hsub hint_u hsum_lim hV_int_u
      induction t using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
        have h_int_s : IntegrableOn (fun x => |V m x - wLim x|) (⋃ p ∈ s, K p) volume := by
          clear ha ih
          induction s using Finset.induction_on with
          | empty => simp [integrableOn_empty]
          | insert b s' _ ih' => rw [Finset.set_biUnion_insert]; exact (hV_int_p b).union ih'
        have hunion : ∫ x in K a ∪ ⋃ p ∈ s, K p, |V m x - wLim x| ≤
            (∫ x in K a, |V m x - wLim x|) + ∫ x in ⋃ p ∈ s, K p, |V m x - wLim x| := by
          have hs_meas : MeasurableSet (⋃ p ∈ s, K p) :=
            Finset.measurableSet_biUnion s fun _ _ => measurableSet_closedBall
          have hsd : (⋃ p ∈ s, K p) \ K a ⊆ ⋃ p ∈ s, K p := sdiff_subset
          have heq_u : K a ∪ ⋃ p ∈ s, K p = K a ∪ ((⋃ p ∈ s, K p) \ K a) :=
            union_sdiff_self.symm
          have hsplit : ∫ x in K a ∪ ⋃ p ∈ s, K p, |V m x - wLim x| =
              (∫ x in K a, |V m x - wLim x|) +
                ∫ x in (⋃ p ∈ s, K p) \ K a, |V m x - wLim x| := by
            rw [heq_u]
            exact setIntegral_union disjoint_sdiff_self_right
              (hs_meas.diff measurableSet_closedBall) (hV_int_p a) (h_int_s.mono_set hsd)
          have hle_diff : ∫ x in (⋃ p ∈ s, K p) \ K a, |V m x - wLim x| ≤
              ∫ x in ⋃ p ∈ s, K p, |V m x - wLim x| :=
            setIntegral_mono_set h_int_s
              (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall hsd)
          linarith
        linarith
    exact (setIntegral_mono_set hV_int_u (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall hsub)).trans hbiUnion_le
  -- Step 5: Canonical `k`-subharmonic limit `W` via `Filter.liminf` of mollifications
  let W : E → EReal := fun x =>
    Filter.liminf (fun j : ℕ =>
      (pvMoll (n := n) (1 / ((j : ℝ) + 1)) (Ω.indicator wLim) x : EReal)) atTop
  have hmoll_ball : ∀ (x₀ : E) (ρ : ℝ), 0 < ρ → closedBall x₀ ρ ⊆ Ω →
      ∃ N : ℕ, 1 / ((N : ℝ) + 1) < ρ / 2 ∧
        IsKSubharmonicOn k (ball x₀ (ρ / 2)) W ∧
        (∀ x ∈ ball x₀ (ρ / 2), W x ≤ 0 ∧
          Tendsto (fun j : ℕ =>
            (pvMoll (n := n) (1 / (((N + j : ℕ) : ℝ) + 1)) (Ω.indicator wLim) x : EReal))
            atTop (𝓝 (W x))) := fun x₀ ρ hρ hcl => by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hρ)
    let ε : ℕ → ℝ := fun j => 1 / (((N + j : ℕ) : ℝ) + 1)
    have hε_pos : ∀ j, 0 < ε j := fun j => by dsimp only [ε]; positivity
    have hε_lt : ∀ j, ε j < ρ / 2 := fun j => by
      have hle : ε j ≤ 1 / ((N : ℝ) + 1) := by
        dsimp only [ε]
        refine one_div_le_one_div_of_le (by positivity) ?_
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
      exact hle.trans_lt hN
    have hε_anti : Antitone ε := fun j₁ j₂ h12 => by
      dsimp only [ε]
      refine one_div_le_one_div_of_le (by positivity) ?_
      push_cast; linarith [Nat.cast_le (α := ℝ).mpr h12]
    have hKρ := hcomp_l1 (closedBall x₀ ρ) (isCompact_closedBall x₀ ρ) hcl
    have hw_loc : LocallyIntegrable ((closedBall x₀ ρ).indicator wLim) volume :=
      (hKρ.1.integrable_indicator measurableSet_closedBall).locallyIntegrable
    have hmoll_unif : ∀ j, TendstoUniformlyOn
        (fun m => pvMoll (n := n) (ε j) (Ω.indicator (V m)))
        (pvMoll (n := n) (ε j) (Ω.indicator wLim)) atTop (ball x₀ (ρ / 2)) := fun j => by
      set Mε : ℝ := (radBumpIntegral n)⁻¹ * (ε j)⁻¹ ^ (n + 1)
      have hMε_nn : 0 ≤ Mε := mul_nonneg (inv_nonneg.mpr (radBumpIntegral_pos n).le)
        (pow_nonneg (inv_nonneg.mpr (hε_pos j).le) _)
      rw [Metric.tendstoUniformlyOn_iff]
      intro η hη
      obtain ⟨M0, hM0⟩ := Metric.tendsto_atTop.mp hKρ.2 (η / (Mε + 1)) (by positivity)
      refine eventually_atTop.mpr ⟨M0, fun m hm x hx => ?_⟩
      have hsub_y : ∀ y : E, ‖x - y‖ < ε j → y ∈ closedBall x₀ ρ := fun y hy => by
        rw [mem_ball, dist_eq_norm] at hx
        rw [mem_closedBall, dist_eq_norm]
        calc ‖y - x₀‖ = ‖-(x - y) + (x - x₀)‖ := by abel_nf
          _ ≤ ‖-(x - y)‖ + ‖x - x₀‖ := norm_add_le _ _
          _ = ‖x - y‖ + ‖x - x₀‖ := by rw [norm_neg]
          _ ≤ ρ := by linarith [hε_lt j]
      have hcongr_set : ∀ f : E → ℝ, pvMoll (n := n) (ε j) (Ω.indicator f) x =
          ∫ y in closedBall x₀ ρ, radMollifier (n := n) (ε j) (x - y) * f y := fun f => by
        rw [mollify_eq_integral_sub]
        symm
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).trans
          (integral_congr_ae (Eventually.of_forall fun y => ?_))
        · have hge : ε j ≤ ‖x - y‖ := by
            by_contra hlt; push Not at hlt; exact hy (hsub_y y hlt)
          rw [radMollifier_eq_zero_of_le_norm (hε_pos j) hge, zero_mul]
        · dsimp only
          by_cases hy : y ∈ closedBall x₀ ρ
          · rw [indicator_of_mem (hcl hy)]
          · have hge : ε j ≤ ‖x - y‖ := by
              by_contra hlt; push Not at hlt; exact hy (hsub_y y hlt)
            rw [radMollifier_eq_zero_of_le_norm (hε_pos j) hge, zero_mul, zero_mul]
      have hint_V : IntegrableOn (fun y => radMollifier (n := n) (ε j) (x - y) * V m y)
          (closedBall x₀ ρ) volume :=
        (((contDiff_radMollifier (ε j)).continuous.comp
          (continuous_const.sub continuous_id)).continuousOn.mul
          ((hW_cont (φ m)).mono hcl)).integrableOn_compact (isCompact_closedBall x₀ ρ)
      have hint_w : IntegrableOn (fun y => radMollifier (n := n) (ε j) (x - y) * wLim y)
          (closedBall x₀ ρ) volume := by
        refine (hKρ.1.norm.const_mul Mε).mono'
          ((((contDiff_radMollifier (ε j)).continuous.comp
            (continuous_const.sub continuous_id)).measurable.aestronglyMeasurable).mul
            hKρ.1.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
        rw [norm_mul, Real.norm_of_nonneg (radMollifier_nonneg (hε_pos j) _)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [radMollifier_def]
        exact mul_le_of_le_one_right hMε_nn (radBump_le_one _)
      rw [Real.dist_eq, hcongr_set wLim, hcongr_set (V m), ← integral_sub hint_w hint_V]
      have heq_sub : (fun y => radMollifier (n := n) (ε j) (x - y) * wLim y -
          radMollifier (n := n) (ε j) (x - y) * V m y) =
          fun y => radMollifier (n := n) (ε j) (x - y) * (wLim y - V m y) := funext fun y => by ring
      rw [heq_sub]
      have hdiff_l1 : ∫ y in closedBall x₀ ρ, |V m y - wLim y| < η / (Mε + 1) := by
        have h1 := hM0 m hm
        rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (setIntegral_nonneg measurableSet_closedBall fun _ _ => abs_nonneg _)] at h1
        exact h1
      have hbound : |∫ y in closedBall x₀ ρ,
          radMollifier (n := n) (ε j) (x - y) * (wLim y - V m y)| ≤
          Mε * ∫ y in closedBall x₀ ρ, |V m y - wLim y| := by
        calc |∫ y in closedBall x₀ ρ, radMollifier (n := n) (ε j) (x - y) * (wLim y - V m y)|
            ≤ ∫ y in closedBall x₀ ρ, ‖radMollifier (n := n) (ε j) (x - y) * (wLim y - V m y)‖ := by
              rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
          _ ≤ ∫ y in closedBall x₀ ρ, Mε * |V m y - wLim y| := by
              refine setIntegral_mono_on ((hint_w.sub hint_V).congr
                (Eventually.of_forall fun y => by simp only [Pi.sub_apply]; ring)).norm
                (((((hW_cont (φ m)).mono hcl).integrableOn_compact (isCompact_closedBall x₀ ρ)).sub
                  hKρ.1).abs.const_mul Mε) measurableSet_closedBall fun y _ => ?_
              rw [norm_mul, Real.norm_of_nonneg (radMollifier_nonneg (hε_pos j) _),
                Real.norm_eq_abs, abs_sub_comm]
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              rw [radMollifier_def]
              exact mul_le_of_le_one_right hMε_nn (radBump_le_one _)
          _ = Mε * ∫ y in closedBall x₀ ρ, |V m y - wLim y| := integral_const_mul _ _
      have hnn_int : 0 ≤ ∫ y in closedBall x₀ ρ, |V m y - wLim y| :=
        setIntegral_nonneg measurableSet_closedBall fun _ _ => abs_nonneg _
      have h1 : (Mε + 1) * ∫ y in closedBall x₀ ρ, |V m y - wLim y| < η := by
        rwa [lt_div_iff₀' (by positivity : (0 : ℝ) < Mε + 1)] at hdiff_l1
      have hlt : Mε * ∫ y in closedBall x₀ ρ, |V m y - wLim y| < η := by linarith
      exact hbound.trans_lt hlt
    have hmoll_w_sub : ∀ j, IsKSubharmonicOn k (ball x₀ (ρ / 2))
        (fun x => (pvMoll (n := n) (ε j) (Ω.indicator wLim) x : EReal)) := fun j => by
      have hw_cont_U : ContinuousOn (pvMoll (n := n) (ε j) (Ω.indicator wLim))
          (ball x₀ (ρ / 2)) := by
        refine (contDiff_pvMoll (hε_pos j) hw_loc).continuous.continuousOn.congr fun x hx => ?_
        refine mollify_congr_closedBall (hε_pos j) fun y hy => ?_
        have hycl : y ∈ closedBall x₀ ρ := by
          rw [mem_ball, dist_eq_norm] at hx
          rw [mem_closedBall, dist_eq_norm] at hy ⊢
          calc ‖y - x₀‖ = ‖(y - x) + (x - x₀)‖ := by abel_nf
            _ ≤ ‖y - x‖ + ‖x - x₀‖ := norm_add_le _ _
            _ ≤ ρ := by linarith [hε_lt j]
        rw [indicator_of_mem (hcl hycl), indicator_of_mem hycl]
      refine isKSubharmonicOn_of_tendstoUniformlyOn hw_cont_U (fun m => ?_)
        (fun K' _ hK'sub => (hmoll_unif j).mono hK'sub)
      have hVm_loc : LocallyIntegrable ((closedBall x₀ ρ).indicator (V m)) volume :=
        (((hW_cont (φ m)).mono hcl).integrableOn_compact
          (isCompact_closedBall x₀ ρ)).integrable_indicator measurableSet_closedBall
          |>.locallyIntegrable
      have hVm_c2 : ContDiffOn ℝ 2 (pvMoll (n := n) (ε j) (Ω.indicator (V m)))
          (ball x₀ (ρ / 2)) := by
        refine ((contDiff_pvMoll (hε_pos j) hVm_loc).of_le (by simp)).contDiffOn.congr
          fun x hx => ?_
        refine mollify_congr_closedBall (hε_pos j) fun y hy => ?_
        have hycl : y ∈ closedBall x₀ ρ := by
          rw [mem_ball, dist_eq_norm] at hx
          rw [mem_closedBall, dist_eq_norm] at hy ⊢
          calc ‖y - x₀‖ = ‖(y - x) + (x - x₀)‖ := by abel_nf
            _ ≤ ‖y - x‖ + ‖x - x₀‖ := norm_add_le _ _
            _ ≤ ρ := by linarith [hε_lt j]
        rw [indicator_of_mem (hcl hycl), indicator_of_mem hycl]
      obtain ⟨MV, hMV⟩ := (isCompact_closedBall x₀ ρ).exists_bound_of_continuousOn
        ((hW_cont (φ m)).mono hcl)
      refine isKSubharmonicOn_of_contDiffOn_isKAdmissible hk1 hkN isOpen_ball hVm_c2 fun x hx => ?_
      have hball_x : ball x (ρ / 2) ⊆ closedBall x₀ ρ := fun y hy => by
        rw [mem_ball, dist_eq_norm] at hx hy
        rw [mem_closedBall, dist_eq_norm]
        calc ‖y - x₀‖ = ‖(y - x) + (x - x₀)‖ := by abel_nf
          _ ≤ ‖y - x‖ + ‖x - x₀‖ := norm_add_le _ _
          _ ≤ ρ := by linarith
      exact pv_isKAdm_hess_moll hk1 hkN hΩ (hW_sub (φ m))
        (hε_pos j) (hε_lt j) (hball_x.trans hcl)
        (fun y hy => by rw [indicator_of_mem (hcl (hball_x hy))])
        (fun y hy => by rw [indicator_of_mem (hcl (hball_x hy))]; exact hMV y (hball_x hy))
    have hmoll_anti : ∀ ⦃j₁ j₂ : ℕ⦄, j₁ ≤ j₂ → ∀ x ∈ ball x₀ (ρ / 2),
        pvMoll (n := n) (ε j₂) (Ω.indicator wLim) x ≤
          pvMoll (n := n) (ε j₁) (Ω.indicator wLim) x := fun j₁ j₂ h12 x hx => by
      have hball_x : ball x (ρ / 2) ⊆ closedBall x₀ ρ := fun y hy => by
        rw [mem_ball, dist_eq_norm] at hx hy
        rw [mem_closedBall, dist_eq_norm]
        calc ‖y - x₀‖ = ‖(y - x) + (x - x₀)‖ := by abel_nf
          _ ≤ ‖y - x‖ + ‖x - x₀‖ := norm_add_le _ _
          _ ≤ ρ := by linarith
      refine le_of_tendsto_of_tendsto ((hmoll_unif j₂).tendsto_at hx)
        ((hmoll_unif j₁).tendsto_at hx) (Eventually.of_forall fun m => ?_)
      obtain ⟨MV, hMV⟩ := (isCompact_closedBall x₀ ρ).exists_bound_of_continuousOn
        ((hW_cont (φ m)).mono hcl)
      exact mollify_mono_of_isKSubharmonicOn hk1 hkN hΩ (hW_sub (φ m))
        (hε_pos j₂) (hε_anti h12) (hε_lt j₁) (hball_x.trans hcl)
        (fun y hy => by rw [indicator_of_mem (hcl (hball_x hy))])
        (fun y hy => by rw [indicator_of_mem (hcl (hball_x hy))]; exact hMV y (hball_x hy))
    have hW_eq_iInf : ∀ x ∈ ball x₀ (ρ / 2),
        W x = ⨅ j : ℕ, (pvMoll (n := n) (ε j) (Ω.indicator wLim) x : EReal) ∧
        Tendsto (fun j : ℕ => (pvMoll (n := n) (ε j) (Ω.indicator wLim) x : EReal))
          atTop (𝓝 (W x)) := fun x hx => by
      have hanti_e : Antitone (fun j : ℕ =>
          (pvMoll (n := n) (ε j) (Ω.indicator wLim) x : EReal)) := fun j₁ j₂ h12 =>
        EReal.coe_le_coe_iff.mpr (hmoll_anti h12 x hx)
      have htend : Tendsto (fun j : ℕ =>
          (pvMoll (n := n) (ε j) (Ω.indicator wLim) x : EReal))
          atTop (𝓝 (⨅ j : ℕ, (pvMoll (n := n) (ε j) (Ω.indicator wLim) x : EReal))) :=
        tendsto_atTop_iInf hanti_e
      have htend_unshifted : Tendsto (fun j : ℕ =>
          (pvMoll (n := n) (1 / ((j : ℝ) + 1)) (Ω.indicator wLim) x : EReal))
          atTop (𝓝 (⨅ j : ℕ, (pvMoll (n := n) (ε j) (Ω.indicator wLim) x : EReal))) := by
        rw [← tendsto_add_atTop_iff_nat N]
        refine htend.congr fun j => ?_
        dsimp only [ε]
        rw [add_comm j N]
      have hWeq : W x = ⨅ j : ℕ, (pvMoll (n := n) (ε j) (Ω.indicator wLim) x : EReal) :=
        htend_unshifted.liminf_eq
      exact ⟨hWeq, hWeq ▸ htend⟩
    refine ⟨N, hN, ?_, fun x hx => ⟨?_, (hW_eq_iInf x hx).2⟩⟩
    · refine (isKSubharmonicOn_congr fun x hx => (hW_eq_iInf x hx).1.symm).mp ?_
      exact isKSubharmonicOn_iInf_of_antitone hmoll_w_sub
        fun j₁ j₂ h12 x hx => EReal.coe_le_coe_iff.mpr (hmoll_anti h12 x hx)
    · rw [(hW_eq_iInf x hx).1]
      refine (iInf_le _ 0).trans (EReal.coe_le_coe_iff.mpr ?_)
      rw [mollify_apply]
      refine integral_nonpos fun y => ?_
      have hind_nonpos : Ω.indicator wLim (x - y) ≤ 0 := by
        by_cases hmem : x - y ∈ Ω
        · rw [indicator_of_mem hmem]; exact hwLim_nonpos _
        · rw [indicator_of_notMem hmem]
      exact mul_nonpos_of_nonneg_of_nonpos (radMollifier_nonneg (hε_pos 0) y) hind_nonpos
  have hW_sub_Ω : IsKSubharmonicOn k Ω W := by
    refine isKSubharmonicOn_of_open_cover hk1 hkN fun x hx => ?_
    obtain ⟨R₁, hR₁, hball₁⟩ := Metric.isOpen_iff.mp hΩ x hx
    have hcl : closedBall x (R₁ / 2) ⊆ Ω := (closedBall_subset_ball (half_lt_self hR₁)).trans hball₁
    obtain ⟨_, _, hsub, _⟩ := hmoll_ball x (R₁ / 2) (half_pos hR₁) hcl
    exact ⟨ball x ((R₁ / 2) / 2), isOpen_ball, mem_ball_self (by positivity),
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hcl, hsub⟩
  have hW_nonpos_Ω : ∀ x ∈ Ω, W x ≤ 0 := fun x hx => by
    obtain ⟨R₁, hR₁, hball₁⟩ := Metric.isOpen_iff.mp hΩ x hx
    have hcl : closedBall x (R₁ / 2) ⊆ Ω := (closedBall_subset_ball (half_lt_self hR₁)).trans hball₁
    obtain ⟨_, _, _, hle⟩ := hmoll_ball x (R₁ / 2) (half_pos hR₁) hcl
    exact (hle x (mem_ball_self (by positivity))).1
  -- Step 6: Identify `W x = (wLim x : EReal)` a.e. on `Ω` via Hörmander + Fatou
  have hW_ae_ball : ∀ p : ℕ, ∀ᵐ x ∂(volume.restrict (ball (c p) (r p))),
      W x = (wLim x : EReal) := fun p => by
    have hcl2 : closedBall (c p) (2 * r p) ⊆ Ω :=
      (closedBall_subset_closedBall (by linarith [hr_pos p])).trans (hr_sub p)
    obtain ⟨N, hN, _, hball_prop⟩ := hmoll_ball (c p) (2 * r p) (by linarith [hr_pos p]) hcl2
    have h2r : (2 * r p) / 2 = r p := by ring
    rw [h2r] at hN hball_prop
    let ε : ℕ → ℝ := fun j => 1 / (((N + j : ℕ) : ℝ) + 1)
    have hε_pos : ∀ j, 0 < ε j := fun j => by dsimp only [ε]; positivity
    have hε_le : ∀ j, ε j ≤ R p / 6 := fun j => by
      rw [hR_div6]
      have h1 : ε j ≤ 1 / ((N : ℝ) + 1) := by
        dsimp only [ε]
        refine one_div_le_one_div_of_le (by positivity) ?_
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
      exact h1.trans hN.le
    have hε_lim : Tendsto ε atTop (𝓝 0) := by
      have h1 : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      rw [← tendsto_add_atTop_iff_nat N] at h1
      exact h1.congr fun j => by dsimp only [ε]; rw [add_comm j N]
    have hhorm_w : ∀ j, ∫ x in ball (c p) (r p),
        |pvMoll (n := n) (ε j) (Ω.indicator wLim) x - wLim x| ≤ Lp p * ε j * Cp p := fun j => by
      have hKR := hcomp_l1 (closedBall (c p) (R p)) (isCompact_closedBall _ _) (hr_sub p)
      set Mε : ℝ := (radBumpIntegral n)⁻¹ * (ε j)⁻¹ ^ (n + 1)
      have hMε_nn : 0 ≤ Mε := mul_nonneg (inv_nonneg.mpr (radBumpIntegral_pos n).le)
        (pow_nonneg (inv_nonneg.mpr (hε_pos j).le) _)
      have hw_moll_int : IntegrableOn (pvMoll (n := n) (ε j) (Ω.indicator wLim)) (K p) volume := by
        have hw_loc : LocallyIntegrable ((closedBall (c p) (R p)).indicator wLim) volume :=
          (hKR.1.integrable_indicator measurableSet_closedBall).locallyIntegrable
        refine ((contDiff_pvMoll (hε_pos j) hw_loc).continuous.continuousOn.congr
          fun x hx => mollify_congr_closedBall (hε_pos j) fun y hy => ?_).integrableOn_compact
          (hK_comp p)
        have hyR : y ∈ closedBall (c p) (R p) := by
          rw [mem_closedBall, dist_eq_norm] at hx hy ⊢
          have hεr := hε_le j; rw [hR_div6] at hεr
          calc ‖y - c p‖ = ‖(y - x) + (x - c p)‖ := by abel_nf
            _ ≤ ‖y - x‖ + ‖x - c p‖ := norm_add_le _ _
            _ ≤ R p := by dsimp only [R]; linarith [hr_pos p]
        rw [indicator_of_mem (hr_sub p hyR), indicator_of_mem hyR]
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      have hKp_lim := (hKp_ae_and_l1 p).2.2
      obtain ⟨M1, hM1⟩ := Metric.tendsto_atTop.mp hKp_lim (δ / 2) (half_pos hδ)
      set Vp : ℝ := volume.real (K p)
      obtain ⟨M2, hM2⟩ := Metric.tendsto_atTop.mp hKR.2 (δ / (2 * (Mε * Vp + 1))) (by positivity)
      set m := max M1 M2
      have hm1 : ∫ x in K p, |V m x - wLim x| < δ / 2 := by
        have h := hM1 m (le_max_left M1 M2)
        rwa [Real.dist_eq, sub_zero,
          abs_of_nonneg (setIntegral_nonneg measurableSet_closedBall fun _ _ => abs_nonneg _)] at h
      have hm2 : ∫ y in closedBall (c p) (R p), |V m y - wLim y| < δ / (2 * (Mε * Vp + 1)) := by
        have h := hM2 m (le_max_right M1 M2)
        rwa [Real.dist_eq, sub_zero,
          abs_of_nonneg (setIntegral_nonneg measurableSet_closedBall fun _ _ => abs_nonneg _)] at h
      have hVm_moll_int : IntegrableOn (pvMoll (n := n) (ε j) (Ω.indicator (V m)))
          (K p) volume := by
        have hV_loc : LocallyIntegrable ((closedBall (c p) (R p)).indicator (V m)) volume :=
          (((hW_cont (φ m)).mono (hr_sub p)).integrableOn_compact
            (isCompact_closedBall _ _)).integrable_indicator measurableSet_closedBall
            |>.locallyIntegrable
        refine ((contDiff_pvMoll (hε_pos j) hV_loc).continuous.continuousOn.congr
          fun x hx => mollify_congr_closedBall (hε_pos j) fun y hy => ?_).integrableOn_compact
          (hK_comp p)
        have hyR : y ∈ closedBall (c p) (R p) := by
          rw [mem_closedBall, dist_eq_norm] at hx hy ⊢
          have hεr := hε_le j; rw [hR_div6] at hεr
          calc ‖y - c p‖ = ‖(y - x) + (x - c p)‖ := by abel_nf
            _ ≤ ‖y - x‖ + ‖x - c p‖ := norm_add_le _ _
            _ ≤ R p := by dsimp only [R]; linarith [hr_pos p]
        rw [indicator_of_mem (hr_sub p hyR), indicator_of_mem hyR]
      have hmoll_diff_pt : ∀ x ∈ K p,
          |pvMoll (n := n) (ε j) (Ω.indicator wLim) x -
            pvMoll (n := n) (ε j) (Ω.indicator (V m)) x| ≤
          Mε * ∫ y in closedBall (c p) (R p), |V m y - wLim y| := fun x hx => by
        have hsub_y : ∀ y : E, ‖x - y‖ < ε j → y ∈ closedBall (c p) (R p) := fun y hy => by
          rw [mem_closedBall, dist_eq_norm] at hx ⊢
          have hεr := hε_le j; rw [hR_div6] at hεr
          calc ‖y - c p‖ = ‖-(x - y) + (x - c p)‖ := by abel_nf
            _ ≤ ‖-(x - y)‖ + ‖x - c p‖ := norm_add_le _ _
            _ = ‖x - y‖ + ‖x - c p‖ := by rw [norm_neg]
            _ ≤ R p := by dsimp only [R]; linarith [hr_pos p]
        have hcongr : ∀ f : E → ℝ, pvMoll (n := n) (ε j) (Ω.indicator f) x =
            ∫ y in closedBall (c p) (R p), radMollifier (n := n) (ε j) (x - y) * f y := fun f => by
          rw [mollify_eq_integral_sub]
          symm
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).trans
            (integral_congr_ae (Eventually.of_forall fun y => ?_))
          · have hge : ε j ≤ ‖x - y‖ := by
              by_contra hlt; push Not at hlt; exact hy (hsub_y y hlt)
            rw [radMollifier_eq_zero_of_le_norm (hε_pos j) hge, zero_mul]
          · dsimp only
            by_cases hy : y ∈ closedBall (c p) (R p)
            · rw [indicator_of_mem (hr_sub p hy)]
            · have hge : ε j ≤ ‖x - y‖ := by
                by_contra hlt; push Not at hlt; exact hy (hsub_y y hlt)
              rw [radMollifier_eq_zero_of_le_norm (hε_pos j) hge, zero_mul, zero_mul]
        have hint_V : IntegrableOn (fun y => radMollifier (n := n) (ε j) (x - y) * V m y)
            (closedBall (c p) (R p)) volume :=
          (((contDiff_radMollifier (ε j)).continuous.comp
            (continuous_const.sub continuous_id)).continuousOn.mul
            ((hW_cont (φ m)).mono (hr_sub p))).integrableOn_compact (isCompact_closedBall _ _)
        have hint_w : IntegrableOn (fun y => radMollifier (n := n) (ε j) (x - y) * wLim y)
            (closedBall (c p) (R p)) volume := by
          refine (hKR.1.norm.const_mul Mε).mono'
            ((((contDiff_radMollifier (ε j)).continuous.comp
              (continuous_const.sub continuous_id)).measurable.aestronglyMeasurable).mul
              hKR.1.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
          rw [norm_mul, Real.norm_of_nonneg (radMollifier_nonneg (hε_pos j) _)]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [radMollifier_def]
          exact mul_le_of_le_one_right hMε_nn (radBump_le_one _)
        rw [hcongr wLim, hcongr (V m), ← integral_sub hint_w hint_V]
        have heq_sub : (fun y => radMollifier (n := n) (ε j) (x - y) * wLim y -
            radMollifier (n := n) (ε j) (x - y) * V m y) =
            fun y => radMollifier (n := n) (ε j) (x - y) * (wLim y - V m y) := funext fun y => by
              ring
        rw [heq_sub]
        calc |∫ y in closedBall (c p) (R p), radMollifier (n := n) (ε j) (x - y) * (wLim y - V m y)|
            ≤ ∫ y in closedBall (c p) (R p),
                ‖radMollifier (n := n) (ε j) (x - y) * (wLim y - V m y)‖ := by
              rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
          _ ≤ ∫ y in closedBall (c p) (R p), Mε * |V m y - wLim y| := by
              refine setIntegral_mono_on ((hint_w.sub hint_V).congr
                (Eventually.of_forall fun y => by simp only [Pi.sub_apply]; ring)).norm
                (((((hW_cont (φ m)).mono (hr_sub p)).integrableOn_compact
                  (isCompact_closedBall _ _)).sub hKR.1).abs.const_mul Mε)
                measurableSet_closedBall fun y _ => ?_
              rw [norm_mul, Real.norm_of_nonneg (radMollifier_nonneg (hε_pos j) _),
                Real.norm_eq_abs, abs_sub_comm]
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              rw [radMollifier_def]
              exact mul_le_of_le_one_right hMε_nn (radBump_le_one _)
          _ = Mε * ∫ y in closedBall (c p) (R p), |V m y - wLim y| := integral_const_mul _ _
      have hmoll_diff_int : ∫ x in K p,
          |pvMoll (n := n) (ε j) (Ω.indicator wLim) x -
            pvMoll (n := n) (ε j) (Ω.indicator (V m)) x| ≤ δ / 2 := by
        have hint_d : IntegrableOn (fun x =>
            |pvMoll (n := n) (ε j) (Ω.indicator wLim) x -
              pvMoll (n := n) (ε j) (Ω.indicator (V m)) x|) (K p) volume :=
          (hw_moll_int.sub hVm_moll_int).abs
        have hle := setIntegral_mono_on hint_d
          (integrableOn_const (C := Mε * ∫ y in closedBall (c p) (R p), |V m y - wLim y|)
            (hs := (hK_comp p).measure_lt_top.ne)) measurableSet_closedBall hmoll_diff_pt
        rw [setIntegral_const, smul_eq_mul] at hle
        have h1 : (Mε * Vp + 1) * ∫ y in closedBall (c p) (R p), |V m y - wLim y| < δ / 2 := by
          have := (lt_div_iff₀' (by positivity : (0 : ℝ) < 2 * (Mε * Vp + 1))).mp hm2
          linarith
        have hnn_int : 0 ≤ ∫ y in closedBall (c p) (R p), |V m y - wLim y| :=
          setIntegral_nonneg measurableSet_closedBall fun _ _ => abs_nonneg _
        have hVp_nn : 0 ≤ Vp := ENNReal.toReal_nonneg
        nlinarith
      have hVm_horm := hLp p (hW_cont (φ m)) (hW_sub (φ m)) (hW_nonpos (φ m))
        (hε_pos j) (hε_le j)
      rw [hR_div6 p] at hVm_horm
      have hVm_horm_le : ∫ x in K p,
          |pvMoll (n := n) (ε j) (Ω.indicator (V m)) x - V m x| ≤ Lp p * ε j * Cp p :=
        hVm_horm.trans (mul_le_mul_of_nonneg_left (hCp p (φ m))
          (mul_nonneg (hLp_nn p) (hε_pos j).le))
      have hball_le : ∫ x in ball (c p) (r p),
          |pvMoll (n := n) (ε j) (Ω.indicator wLim) x - wLim x| ≤
          ∫ x in K p, |pvMoll (n := n) (ε j) (Ω.indicator wLim) x - wLim x| :=
        setIntegral_mono_set (hw_moll_int.sub (hKp_ae_and_l1 p).2.1).abs
          (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall ball_subset_closedBall)
      have hV_int_Kp : IntegrableOn (V m) (K p) volume :=
        ((hW_cont (φ m)).mono (hK_sub p)).integrableOn_compact (hK_comp p)
      have htri_Kp : ∫ x in K p, |pvMoll (n := n) (ε j) (Ω.indicator wLim) x - wLim x| ≤
          ∫ x in K p, ((|pvMoll (n := n) (ε j) (Ω.indicator wLim) x -
              pvMoll (n := n) (ε j) (Ω.indicator (V m)) x| +
            |pvMoll (n := n) (ε j) (Ω.indicator (V m)) x - V m x|) +
            |V m x - wLim x|) := by
        refine setIntegral_mono_on (hw_moll_int.sub (hKp_ae_and_l1 p).2.1).abs
          (((hw_moll_int.sub hVm_moll_int).abs.add (hVm_moll_int.sub hV_int_Kp).abs).add
            (hV_int_Kp.sub (hKp_ae_and_l1 p).2.1).abs) measurableSet_closedBall fun x _ => ?_
        have h1 := abs_sub_le (pvMoll (n := n) (ε j) (Ω.indicator wLim) x)
          (pvMoll (n := n) (ε j) (Ω.indicator (V m)) x) (V m x)
        have h2 := abs_sub_le (pvMoll (n := n) (ε j) (Ω.indicator wLim) x) (V m x) (wLim x)
        linarith
      have hint1 : IntegrableOn (fun x => |pvMoll (n := n) (ε j) (Ω.indicator wLim) x -
          pvMoll (n := n) (ε j) (Ω.indicator (V m)) x|) (K p) volume :=
        (hw_moll_int.sub hVm_moll_int).abs
      have hint2 : IntegrableOn (fun x => |pvMoll (n := n) (ε j) (Ω.indicator (V m)) x -
          V m x|) (K p) volume := (hVm_moll_int.sub hV_int_Kp).abs
      have hint12 : IntegrableOn (fun x =>
          |pvMoll (n := n) (ε j) (Ω.indicator wLim) x -
            pvMoll (n := n) (ε j) (Ω.indicator (V m)) x| +
          |pvMoll (n := n) (ε j) (Ω.indicator (V m)) x - V m x|) (K p) volume :=
        hint1.add hint2
      have hint3 : IntegrableOn (fun x => |V m x - wLim x|) (K p) volume :=
        (hV_int_Kp.sub (hKp_ae_and_l1 p).2.1).abs
      rw [integral_add hint12 hint3, integral_add hint1 hint2] at htri_Kp
      linarith
    -- Fatou on `ball (c p) (r p)`
    let μb : Measure E := volume.restrict (ball (c p) (r p))
    have hfatou_zero : ∫⁻ x, liminf (fun j : ℕ =>
        ENNReal.ofReal |pvMoll (n := n) (ε j) (Ω.indicator wLim) x - wLim x|) atTop ∂μb = 0 := by
      refine le_antisymm ?_ zero_le
      have hae_m : ∀ j, AEMeasurable (fun x =>
          ENNReal.ofReal |pvMoll (n := n) (ε j) (Ω.indicator wLim) x - wLim x|) μb := fun j => by
        have hKR := hcomp_l1 (closedBall (c p) (R p)) (isCompact_closedBall _ _) (hr_sub p)
        have hw_loc : LocallyIntegrable ((closedBall (c p) (R p)).indicator wLim) volume :=
          (hKR.1.integrable_indicator measurableSet_closedBall).locallyIntegrable
        have hm_cont : ContinuousOn (pvMoll (n := n) (ε j) (Ω.indicator wLim))
            (ball (c p) (r p)) :=
          (contDiff_pvMoll (hε_pos j) hw_loc).continuous.continuousOn.congr fun x hx =>
            mollify_congr_closedBall (hε_pos j) fun y hy => by
              have hyR : y ∈ closedBall (c p) (R p) := by
                rw [mem_ball, dist_eq_norm] at hx
                rw [mem_closedBall, dist_eq_norm] at hy ⊢
                have hεr := hε_le j; rw [hR_div6] at hεr
                calc ‖y - c p‖ = ‖(y - x) + (x - c p)‖ := by abel_nf
                  _ ≤ ‖y - x‖ + ‖x - c p‖ := norm_add_le _ _
                  _ ≤ R p := by dsimp only [R]; linarith [hr_pos p]
              rw [indicator_of_mem (hr_sub p hyR), indicator_of_mem hyR]
        have hw_aem : AEMeasurable wLim μb :=
          ((hKp_ae_and_l1 p).2.1.mono_set ball_subset_closedBall).aemeasurable
        exact (continuous_abs.measurable.comp_aemeasurable
          ((hm_cont.aemeasurable isOpen_ball.measurableSet).sub hw_aem)).ennreal_ofReal
      calc ∫⁻ x, liminf (fun j =>
              ENNReal.ofReal |pvMoll (n := n) (ε j) (Ω.indicator wLim) x - wLim x|) atTop ∂μb
          ≤ liminf (fun j => ∫⁻ x,
              ENNReal.ofReal |pvMoll (n := n) (ε j) (Ω.indicator wLim) x - wLim x| ∂μb) atTop :=
            lintegral_liminf_le' hae_m
        _ ≤ liminf (fun j => ENNReal.ofReal (Lp p * ε j * Cp p)) atTop := by
            refine liminf_le_liminf (Eventually.of_forall fun j => ?_) (by isBoundedDefault)
              (by isBoundedDefault)
            have hKR := hcomp_l1 (closedBall (c p) (R p)) (isCompact_closedBall _ _) (hr_sub p)
            have hw_loc : LocallyIntegrable ((closedBall (c p) (R p)).indicator wLim) volume :=
              (hKR.1.integrable_indicator measurableSet_closedBall).locallyIntegrable
            have hm_int : IntegrableOn (pvMoll (n := n) (ε j) (Ω.indicator wLim))
                (ball (c p) (r p)) volume :=
              (((contDiff_pvMoll (hε_pos j) hw_loc).continuous.continuousOn.congr fun x hx =>
                mollify_congr_closedBall (hε_pos j) fun y hy => by
                  have hyR : y ∈ closedBall (c p) (R p) := by
                    rw [mem_closedBall, dist_eq_norm] at hx hy ⊢
                    have hεr := hε_le j; rw [hR_div6] at hεr
                    calc ‖y - c p‖ = ‖(y - x) + (x - c p)‖ := by abel_nf
                      _ ≤ ‖y - x‖ + ‖x - c p‖ := norm_add_le _ _
                      _ ≤ R p := by dsimp only [R]; linarith [hr_pos p]
                  rw [indicator_of_mem (hr_sub p hyR), indicator_of_mem hyR]).integrableOn_compact
                (hK_comp p)).mono_set ball_subset_closedBall
            have hdiff_int : IntegrableOn (fun x =>
                |pvMoll (n := n) (ε j) (Ω.indicator wLim) x - wLim x|)
                (ball (c p) (r p)) volume :=
              (hm_int.sub ((hKp_ae_and_l1 p).2.1.mono_set ball_subset_closedBall)).abs
            rw [← ofReal_integral_eq_lintegral_ofReal hdiff_int
              (Eventually.of_forall fun _ => abs_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (hhorm_w j)
        _ = 0 := by
            have hlim_zero : Tendsto (fun j => ENNReal.ofReal (Lp p * ε j * Cp p)) atTop (𝓝 0) := by
              rw [← ENNReal.ofReal_zero]
              refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
              simpa only [mul_zero, zero_mul] using (hε_lim.const_mul (Lp p)).mul_const (Cp p)
            exact hlim_zero.liminf_eq
    have hae_liminf_zero : ∀ᵐ x ∂μb,
        liminf (fun j => ENNReal.ofReal |pvMoll (n := n) (ε j) (Ω.indicator wLim) x - wLim x|)
          atTop = 0 := by
      have hae_m_li : AEMeasurable (fun x => liminf (fun j =>
          ENNReal.ofReal |pvMoll (n := n) (ε j) (Ω.indicator wLim) x - wLim x|) atTop) μb := by
        refine AEMeasurable.liminf fun j => ?_
        have hKR := hcomp_l1 (closedBall (c p) (R p)) (isCompact_closedBall _ _) (hr_sub p)
        have hw_loc : LocallyIntegrable ((closedBall (c p) (R p)).indicator wLim) volume :=
          (hKR.1.integrable_indicator measurableSet_closedBall).locallyIntegrable
        have hm_cont : ContinuousOn (pvMoll (n := n) (ε j) (Ω.indicator wLim))
            (ball (c p) (r p)) :=
          (contDiff_pvMoll (hε_pos j) hw_loc).continuous.continuousOn.congr fun x hx =>
            mollify_congr_closedBall (hε_pos j) fun y hy => by
              have hyR : y ∈ closedBall (c p) (R p) := by
                rw [mem_ball, dist_eq_norm] at hx
                rw [mem_closedBall, dist_eq_norm] at hy ⊢
                have hεr := hε_le j; rw [hR_div6] at hεr
                calc ‖y - c p‖ = ‖(y - x) + (x - c p)‖ := by abel_nf
                  _ ≤ ‖y - x‖ + ‖x - c p‖ := norm_add_le _ _
                  _ ≤ R p := by dsimp only [R]; linarith [hr_pos p]
              rw [indicator_of_mem (hr_sub p hyR), indicator_of_mem hyR]
        exact (continuous_abs.measurable.comp_aemeasurable
          ((hm_cont.aemeasurable isOpen_ball.measurableSet).sub
            ((hKp_ae_and_l1 p).2.1.mono_set ball_subset_closedBall).aemeasurable)).ennreal_ofReal
      exact (lintegral_eq_zero_iff' hae_m_li).mp hfatou_zero
    filter_upwards [hae_liminf_zero, ae_restrict_mem isOpen_ball.measurableSet] with x hx0 hxB
    have hWx := hball_prop x hxB
    cases hWval : W x using EReal.rec with
    | bot =>
      rw [hWval] at hWx
      have hev : ∀ᶠ j in atTop,
          (pvMoll (n := n) (ε j) (Ω.indicator wLim) x : EReal) <
            ((wLim x - 1 : ℝ) : EReal) :=
        hWx.2.eventually (Iio_mem_nhds (EReal.bot_lt_coe _))
      have hge1 : (1 : ℝ≥0∞) ≤ liminf (fun j =>
          ENNReal.ofReal |pvMoll (n := n) (ε j) (Ω.indicator wLim) x - wLim x|) atTop := by
        refine le_liminf_of_le (by isBoundedDefault) (hev.mono fun j hj => ?_)
        rw [EReal.coe_lt_coe_iff] at hj
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by rw [abs_of_neg (by linarith)]; linarith)
      rw [hx0] at hge1
      exact absurd hge1 (by norm_num)
    | top =>
      rw [hWval] at hWx
      exact absurd hWx.1 (not_le_of_gt (EReal.coe_lt_top 0))
    | coe a =>
      rw [hWval] at hWx
      have ha_lim : Tendsto (fun j => pvMoll (n := n) (ε j) (Ω.indicator wLim) x) atTop (𝓝 a) :=
        EReal.tendsto_coe.mp hWx.2
      have hdiff_lim : Tendsto (fun j =>
          ENNReal.ofReal |pvMoll (n := n) (ε j) (Ω.indicator wLim) x - wLim x|)
          atTop (𝓝 (ENNReal.ofReal |a - wLim x|)) :=
        (ENNReal.continuous_ofReal.comp
          (continuous_abs.comp (continuous_id.sub continuous_const))).continuousAt.tendsto.comp
          ha_lim
      have heq0 : ENNReal.ofReal |a - wLim x| = 0 := hdiff_lim.liminf_eq.symm.trans hx0
      rw [ENNReal.ofReal_eq_zero, abs_nonpos_iff, sub_eq_zero] at heq0
      rw [heq0]
  -- Combine countable balls to conclude on `Ω`
  have hae_W_eq : ∀ᵐ x ∂(volume.restrict Ω), W x = (wLim x : EReal) := by
    rw [← hball_union, ae_restrict_iff' (by rw [hball_union]; exact hΩ.measurableSet), ae_iff]
    have heq : {x | ¬(x ∈ ⋃ p, ball (c p) (r p) → W x = (wLim x : EReal))} =
        ⋃ p, {x | x ∈ ball (c p) (r p) ∧ W x ≠ (wLim x : EReal)} := by
      ext x; simp [not_imp]
    rw [heq, measure_iUnion_null_iff]
    intro p
    have h1 := hW_ae_ball p
    rw [ae_restrict_iff' isOpen_ball.measurableSet, ae_iff] at h1
    simpa only [not_imp] using h1
  have hae_V_lim : ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun m => V m x) atTop (𝓝 (wLim x)) := by
    rw [← hball_union, ae_restrict_iff' (by rw [hball_union]; exact hΩ.measurableSet), ae_iff]
    have heq : {x | ¬(x ∈ ⋃ p, ball (c p) (r p) → Tendsto (fun m => V m x) atTop (𝓝 (wLim x)))} =
        ⋃ p, {x | x ∈ ball (c p) (r p) ∧ ¬Tendsto (fun m => V m x) atTop (𝓝 (wLim x))} := by
      ext x; simp [not_imp]
    rw [heq, measure_iUnion_null_iff]
    intro p
    have h1 := ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall (hKp_ae_and_l1 p).1
    rw [ae_restrict_iff' isOpen_ball.measurableSet, ae_iff] at h1
    simpa only [not_imp] using h1
  have hae_final : ∀ᵐ x ∂(volume.restrict Ω),
      Tendsto (fun m => (WSeq (φ m) x : EReal)) atTop (𝓝 (W x)) := by
    filter_upwards [hae_W_eq, hae_V_lim] with x hxW hxV
    rw [hxW]
    exact EReal.continuous_coe_iff.mpr continuous_id |>.continuousAt.tendsto.comp hxV
  have hW_ne_bot : ∃ x₀ ∈ Ω, W x₀ ≠ ⊥ := by
    have hpos : 0 < (volume.restrict Ω) Ω := by
      rw [Measure.restrict_apply_self]
      exact hΩ.measure_pos volume hΩ_ne
    have hne_ae : ∀ᵐ x ∂(volume.restrict Ω), x ∈ Ω ∧ W x ≠ ⊥ := by
      filter_upwards [ae_restrict_mem hΩ.measurableSet, hae_W_eq] with x hxΩ hxW
      exact ⟨hxΩ, hxW ▸ EReal.coe_ne_bot _⟩
    have hnot_empty : {x | x ∈ Ω ∧ W x ≠ ⊥}.Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      have hzero : (volume.restrict Ω) Ω = 0 := by
        rw [ae_iff] at hne_ae
        have hsub : Ω ⊆ {x | ¬(x ∈ Ω ∧ W x ≠ ⊥)} := fun x hx h =>
          (Set.eq_empty_iff_forall_notMem.mp hemp x) h
        exact measure_mono_null hsub hne_ae
      exact hpos.ne' hzero
    exact hnot_empty
  exact ⟨φ, W, hφ_mono, (mem_phiKSubharmonic_iff W).mpr ⟨hW_sub_Ω, hW_ne_bot⟩, hW_nonpos_Ω,
    hae_final⟩


end KHessianCompactness

end TauCeti.PDE
