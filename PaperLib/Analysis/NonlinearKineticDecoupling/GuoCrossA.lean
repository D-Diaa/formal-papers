/-
Copyright (c) 2026 The PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Authors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoHypoDiff

/-!
# Macroscopic Cross-Term $A$ Differential Estimate

This module proves `hasDerivWithinAt_macroCrossA_single`, differentiating `macroCrossA d α (h s)`
along `IsGuoApproxPdeSolOn` and bounding it via the transport dual identities for `guoBasis d 0`
and `dualZetaA d i = guoBasis d ⟨i + 1⟩`, integration by parts on the torus, and the macroscopic
remainder estimates from `GuoHypoEst`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace Topology BigOperators

namespace MeasureTheory

section MacroCrossAHelpers

private lemma integrable_macroCrossA_div_prod {d : ℕ}
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_bdd : HasPhaseBoundedDerivs d 2 H) :
    ∀ k i : Fin d, Integrable (fun x : UnitAddTorus (Fin d) ↦
      torusOnlyDeriv k (macroB d H k) x * torusOnlyDeriv i (macroB d H i) x) volume := by
  intro k i
  have hm : ∀ r : Fin d, Continuous (torusOnlyDeriv r (macroB d H r)) := fun r ↦ by
    obtain ⟨Cr, _, hbr⟩ := guoBasis_abs_le_qM d ⟨r.1 + 1, by omega⟩
    have hsm := macroPairing_contDiff_two hh_bdd
      (measurable_guoBasis d ⟨r.1 + 1, by omega⟩).aestronglyMeasurable
      (integrable_abs_of_le_qM
        (measurable_guoBasis d ⟨r.1 + 1, by omega⟩).aestronglyMeasurable hbr)
    exact continuous_of_torus fun x₀ ↦ ((torusOnlyDeriv_smooth hsm r) x₀).of_le (by norm_num)
  exact ((hm k).mul (hm i)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integral_macroPairing_guoPdeRhs_guoBasis_split
    {d m : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (α : Fin d → ℕ) (hα : ∑ i, α i + 1 ≤ m) (j : Fin (d + 2)) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable θ →
        ∀ {Mθ : ℝ}, (∀ w, |θ w| ≤ Mθ) →
        (∀ w₁ w₂ : EuclideanSpace ℝ (Fin d),
          ‖w₁‖ = ‖w₂‖ → θ w₁ = θ w₂) →
        ∀ {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          IsPhaseSmooth d ((⊤ : ℕ∞) : WithTop ℕ∞) H →
          (∀ k : ℕ, phaseSobolevENorm k H < ⊤) →
          HasPhaseNuNorm d γ b m H →
          ∀ {u : UnitAddTorus (Fin d) → ℝ}, Continuous u →
            |(∫ x : UnitAddTorus (Fin d),
                u x * macroPairing d (phasePartialDeriv α 0 (guoPdeRhs d γ b θ H))
                  (guoBasis d j) x) +
              (∫ x : UnitAddTorus (Fin d), u x * ∑ k : Fin d,
                ∫ w, w k * guoMacroProj d (torusDeriv k (phasePartialDeriv α 0 H) x) w *
                  guoBasis d j w)| ≤
              K * Real.sqrt (∫ x : UnitAddTorus (Fin d), (u x) ^ 2) *
                Real.sqrt (phaseZeroDissSq d γ b m H) := by
  have hα_s : ∀ k : Fin d, ∑ i, (α + Pi.single k 1 : Fin d → ℕ) i ≤ m := fun k ↦ by
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
      ↓reduceIte]
    omega
  obtain ⟨Cζ, _, hζ_bd⟩ := guoBasis_abs_le_qM d j
  have hζ_m : AEStronglyMeasurable (guoBasis d j) volume :=
    (measurable_guoBasis d j).aestronglyMeasurable
  choose K_t hKt_nn hKt using fun k : Fin d ↦
    torus_coord_sub_proj_sq_le_phaseZeroDissSq hd hγ₀ hγ₁ hb hζ_m hζ_bd k
      (α + Pi.single k 1) (hα_s k)
  let K : ℝ := ∑ k : Fin d, Real.sqrt (K_t k)
  have hK_nn : 0 ≤ K := Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  refine ⟨K, hK_nn,
    fun {θ} hθ_m {Mθ} hθ_bd hθ_rad {H} hh_sm hh_fin hh_nu {u} hu_cont ↦ ?_⟩
  let Hα := phasePartialDeriv α 0 H
  have hu_m : AEStronglyMeasurable u volume := hu_cont.aestronglyMeasurable
  have hu_sq : Integrable (fun x : UnitAddTorus (Fin d) ↦ (u x) ^ 2) volume :=
    (hu_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hhh_bdd : ∀ n : ℕ, HasPhaseBoundedDerivs d n H := fun n ↦
    hasPhaseBoundedDerivs_of_infty hh_sm hh_fin n
  have hae := macroPairing_phasePartialDeriv_torus_guoPdeRhs_guoBasis_ae hd hγ₀ hγ₁ hb hθ_m
    hθ_bd hθ_rad α hh_sm hh_fin (hasPhaseNuNorm_of_le (by omega : ∑ i, α i ≤ m) hh_nu) j
  have hP_cont : ∀ k : Fin d, Continuous (fun x : UnitAddTorus (Fin d) ↦
      ∫ w, w k * guoMacroProj d (torusDeriv k Hα x) w * guoBasis d j w) := fun k ↦ by
    have htd_eq : torusDeriv k Hα = phasePartialDeriv (α + Pi.single k 1) 0 H :=
      (phasePartialDeriv_add_single_left α 0 k (hh_sm.of_infty)).symm
    have hHk_ord :
        0 + (∑ i, (α + Pi.single k 1 : Fin d → ℕ) i + ∑ i, (0 : Fin d → ℕ) i) + 1 ≤
        ∑ i, α i + 2 := by
      simp only [Pi.add_apply, Pi.zero_apply, Finset.sum_const_zero, add_zero,
        Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte]
      omega
    have hHk_bdd0 : HasPhaseBoundedDerivs d 0
        (phasePartialDeriv (α + Pi.single k 1) 0 H) :=
      ((hhh_bdd (∑ i, α i + 2)).of_le hHk_ord).phasePartialDeriv_bdd (α + Pi.single k 1) 0
    let c_l : Fin (d + 2) → ℝ := fun l ↦ ∫ w, w k * guoBasis d l w * guoBasis d j w
    have hint_l : ∀ l : Fin (d + 2),
        Integrable (fun w ↦ w k * guoBasis d l w * guoBasis d j w) volume := fun l ↦ by
      obtain ⟨Cl, _, hbl⟩ := guoBasis_abs_le_qM d l
      have hCζ_nn : 0 ≤ Cζ :=
        nonneg_of_mul_nonneg_left ((abs_nonneg (guoBasis d j 0)).trans (hζ_bd 0)) (qM_pos 0)
      have hCl_nn : 0 ≤ Cl :=
        nonneg_of_mul_nonneg_left ((abs_nonneg (guoBasis d l 0)).trans (hbl 0)) (qM_pos 0)
      have hbase : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
          (2 * Cl * Cζ) * ((1 + ‖w‖ ^ 2) * qM d w)) volume := by
        simpa only [Real.rpow_one] using (integrable_rpow_norm_qM d 1).const_mul (2 * Cl * Cζ)
      have hm : AEStronglyMeasurable (fun w ↦ w k * guoBasis d l w * guoBasis d j w) volume :=
        (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).aestronglyMeasurable.mul
          (measurable_guoBasis d l).aestronglyMeasurable).mul hζ_m)
      refine hbase.mono' hm (.of_forall fun w ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hwk : |w k| ≤ 2 * (1 + ‖w‖ ^ 2) := by
        have h1 : |w k| ≤ ‖w‖ := PiLp.norm_apply_le w k
        nlinarith [sq_nonneg (‖w‖ - 1)]
      have hq2 : qM d w * qM d w ≤ 1 * qM d w :=
        mul_le_mul_of_nonneg_right (qM_le_one w) (qM_pos w).le
      calc |w k| * |guoBasis d l w| * |guoBasis d j w|
          ≤ (2 * (1 + ‖w‖ ^ 2)) * (Cl * qM d w) * (Cζ * qM d w) :=
            mul_le_mul (mul_le_mul hwk (hbl w) (abs_nonneg _) (by positivity))
              (hζ_bd w) (abs_nonneg _)
              (mul_nonneg (by positivity) (mul_nonneg hCl_nn (qM_pos w).le))
        _ = (2 * Cl * Cζ) * ((1 + ‖w‖ ^ 2) * (qM d w * qM d w)) := by ring
        _ ≤ (2 * Cl * Cζ) * ((1 + ‖w‖ ^ 2) * (1 * qM d w)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq2 (by positivity))
              (mul_nonneg (mul_nonneg (by positivity) hCl_nn) hCζ_nn)
        _ = (2 * Cl * Cζ) * ((1 + ‖w‖ ^ 2) * qM d w) := by ring
    have hF_eq : (fun x : UnitAddTorus (Fin d) ↦
          ∫ w, w k * guoMacroProj d (torusDeriv k Hα x) w * guoBasis d j w) =
        fun x ↦ ∑ l : Fin (d + 2),
          c_l l * macroCoord d l (phasePartialDeriv (α + Pi.single k 1) 0 H) x := by
      ext x
      rw [htd_eq]
      have hpt : (fun w ↦ w k *
            guoMacroProj d (phasePartialDeriv (α + Pi.single k 1) 0 H x) w * guoBasis d j w) =
          fun w ↦ ∑ l : Fin (d + 2),
            macroCoord d l (phasePartialDeriv (α + Pi.single k 1) 0 H) x *
              (w k * guoBasis d l w * guoBasis d j w) := by
        ext w
        change w k * (∑ l : Fin (d + 2),
            macroCoord d l (phasePartialDeriv (α + Pi.single k 1) 0 H) x *
              guoBasis d l w) * guoBasis d j w = _
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hpt, integral_finset_sum_macro Finset.univ fun l _ ↦ (hint_l l).const_mul _]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [integral_const_mul, mul_comm]
    rw [hF_eq]
    exact continuous_finset_sum_diff Finset.univ fun l _ ↦
      continuous_const.mul (continuous_macroCoord_diff hHk_bdd0 l)
  have huP_sum_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
      u x * ∑ k : Fin d, ∫ w, w k * guoMacroProj d (torusDeriv k Hα x) w * guoBasis d j w)
      volume := by
    have heq : (fun x : UnitAddTorus (Fin d) ↦
          u x * ∑ k : Fin d,
            ∫ w, w k * guoMacroProj d (torusDeriv k Hα x) w * guoBasis d j w) =
        fun x ↦ ∑ k : Fin d, u x *
          ∫ w, w k * guoMacroProj d (torusDeriv k Hα x) w * guoBasis d j w :=
      funext fun x ↦ Finset.mul_sum _ _ _
    rw [heq]
    exact integrable_finset_sum_macro Finset.univ fun k _ ↦
      (hu_cont.mul (hP_cont k)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hR_info : ∀ k : Fin d,
      Integrable (fun x ↦ u x * ∫ w, w k *
        (phasePartialDeriv (α + Pi.single k 1) 0 H x w -
          guoMacroProj d (phasePartialDeriv (α + Pi.single k 1) 0 H x) w) *
        guoBasis d j w) volume ∧
      |∫ x, u x * ∫ w, w k *
        (phasePartialDeriv (α + Pi.single k 1) 0 H x w -
          guoMacroProj d (phasePartialDeriv (α + Pi.single k 1) 0 H x) w) *
        guoBasis d j w| ≤
        Real.sqrt (K_t k) * Real.sqrt (∫ x, (u x) ^ 2) *
          Real.sqrt (phaseZeroDissSq d γ b m H) := by
    intro k
    let Rk : UnitAddTorus (Fin d) → ℝ := fun x ↦
      ∫ w, w k * (phasePartialDeriv (α + Pi.single k 1) 0 H x w -
        guoMacroProj d (phasePartialDeriv (α + Pi.single k 1) 0 H x) w) * guoBasis d j w
    obtain ⟨hRk_sq, hRk_le⟩ := hKt k hh_sm hh_fin hh_nu
    have hRk_m : AEStronglyMeasurable Rk volume := by
      have hHk_sm := IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) (α + Pi.single k 1) 0
        (hh_sm.of_infty)
      have hHk_bdd0 : HasPhaseBoundedDerivs d 0
          (phasePartialDeriv (α + Pi.single k 1) 0 H) :=
        ((hhh_bdd (∑ i, α i + 2)).of_le (by
          simp only [Pi.add_apply, Pi.zero_apply, Finset.sum_const_zero, add_zero,
            Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte]
          omega)).phasePartialDeriv_bdd (α + Pi.single k 1) 0
      have hPk_cont : Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          guoMacroProj d (phasePartialDeriv (α + Pi.single k 1) 0 H q.1) q.2) := by
        have hsum : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            guoMacroProj d (phasePartialDeriv (α + Pi.single k 1) 0 H q.1) q.2) =
            fun q ↦ ∑ l : Fin (d + 2),
              macroCoord d l (phasePartialDeriv (α + Pi.single k 1) 0 H) q.1 *
                guoBasis d l q.2 := rfl
        rw [hsum]
        exact continuous_finset_sum_diff Finset.univ fun l _ ↦
          ((continuous_macroCoord_diff hHk_bdd0 l).comp continuous_fst).mul
            ((continuous_guoBasis_diff d l).comp continuous_snd)
      exact ((((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).comp continuous_snd).mul
        (hHk_sm.continuous.sub hPk_cont)).aestronglyMeasurable.mul
        (hζ_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
        ).integral_prod_right'
    obtain ⟨hmult, hcs⟩ := abs_integral_mul_le_sq_avg hu_m hRk_m hu_sq hRk_sq
    refine ⟨hmult, hcs.trans ?_⟩
    have hsq : Real.sqrt (∫ x, (Rk x) ^ 2) ≤
        Real.sqrt (K_t k) * Real.sqrt (phaseZeroDissSq d γ b m H) := by
      rw [← Real.sqrt_mul (hKt_nn k)]
      exact Real.sqrt_le_sqrt hRk_le
    calc Real.sqrt (∫ x, (u x) ^ 2) * Real.sqrt (∫ x, (Rk x) ^ 2)
        ≤ Real.sqrt (∫ x, (u x) ^ 2) *
            (Real.sqrt (K_t k) * Real.sqrt (phaseZeroDissSq d γ b m H)) :=
          mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = Real.sqrt (K_t k) * Real.sqrt (∫ x, (u x) ^ 2) *
            Real.sqrt (phaseZeroDissSq d γ b m H) := by ring
  let F1 : UnitAddTorus (Fin d) → ℝ := fun x ↦ -(u x * ∑ k : Fin d,
    ∫ w, w k * guoMacroProj d (torusDeriv k Hα x) w * guoBasis d j w)
  let F2 : UnitAddTorus (Fin d) → ℝ := fun x ↦ ∑ k : Fin d, u x * ∫ w, w k *
    (phasePartialDeriv (α + Pi.single k 1) 0 H x w -
      guoMacroProj d (phasePartialDeriv (α + Pi.single k 1) 0 H x) w) * guoBasis d j w
  have hF1_int : Integrable F1 volume := huP_sum_int.neg
  have hF2_int : Integrable F2 volume :=
    integrable_finset_sum_macro Finset.univ fun k _ ↦ (hR_info k).1
  have h_eq_split : (fun x : UnitAddTorus (Fin d) ↦
        u x * macroPairing d (phasePartialDeriv α 0 (guoPdeRhs d γ b θ H))
          (guoBasis d j) x) =ᵐ[volume]
      fun x ↦ F1 x - F2 x := by
    filter_upwards [hae] with x hx
    rw [hx]
    have hsplit_T : (∑ k : Fin d, ∫ w, w k * torusDeriv k Hα x w * guoBasis d j w) =
        (∑ k : Fin d, ∫ w, w k * guoMacroProj d (torusDeriv k Hα x) w * guoBasis d j w) +
          ∑ k : Fin d, ∫ w, w k *
            (phasePartialDeriv (α + Pi.single k 1) 0 H x w -
              guoMacroProj d (phasePartialDeriv (α + Pi.single k 1) 0 H x) w) *
            guoBasis d j w := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have htd_eq : torusDeriv k Hα = phasePartialDeriv (α + Pi.single k 1) 0 H :=
        (phasePartialDeriv_add_single_left α 0 k (hh_sm.of_infty)).symm
      have hHk_bdd0 : HasPhaseBoundedDerivs d 0
          (phasePartialDeriv (α + Pi.single k 1) 0 H) :=
        ((hhh_bdd (∑ i, α i + 2)).of_le (by
          simp only [Pi.add_apply, Pi.zero_apply, Finset.sum_const_zero, add_zero,
            Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte]
          omega)).phasePartialDeriv_bdd (α + Pi.single k 1) 0
      obtain ⟨Mk, hMk_nn, hMk⟩ := hHk_bdd0.2 0 0 (by simp)
      have hζ_k_l1 : Integrable (fun w ↦ |w k * guoBasis d j w|) volume :=
        integrable_coord_mul_of_le_qM hζ_m hζ_bd k
      have hint_Hk : Integrable (fun w ↦ w k * torusDeriv k Hα x w * guoBasis d j w) volume := by
        rw [htd_eq]
        have hm : AEStronglyMeasurable (fun w ↦
            w k * phasePartialDeriv (α + Pi.single k 1) 0 H x w * guoBasis d j w) volume :=
          (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).aestronglyMeasurable.mul
            (hHk_bdd0.1.continuous.comp (continuous_const.prodMk continuous_id)
              ).aestronglyMeasurable).mul hζ_m)
        refine (hζ_k_l1.const_mul Mk).mono' hm (.of_forall fun w ↦ ?_)
        rw [Real.norm_eq_abs, show w k * phasePartialDeriv (α + Pi.single k 1) 0 H x w *
            guoBasis d j w =
            phasePartialDeriv (α + Pi.single k 1) 0 H x w * (w k * guoBasis d j w) by ring,
          abs_mul]
        have hbd_w : |phasePartialDeriv (α + Pi.single k 1) 0 H x w| ≤ Mk := by
          simpa [phasePartialDeriv_zero_zero] using hMk x w
        exact mul_le_mul hbd_w le_rfl (abs_nonneg _) hMk_nn
      have hint_P : Integrable
          (fun w ↦ w k * guoMacroProj d (torusDeriv k Hα x) w * guoBasis d j w) volume := by
        rw [htd_eq]
        have heq : (fun w ↦
              w k * guoMacroProj d (phasePartialDeriv (α + Pi.single k 1) 0 H x) w *
                guoBasis d j w) =
            fun w ↦ ∑ l : Fin (d + 2),
              macroCoord d l (phasePartialDeriv (α + Pi.single k 1) 0 H) x *
                (w k * guoBasis d l w * guoBasis d j w) := by
          ext w
          change w k * (∑ l : Fin (d + 2),
              macroCoord d l (phasePartialDeriv (α + Pi.single k 1) 0 H) x *
                guoBasis d l w) * guoBasis d j w = _
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
        rw [heq]
        exact integrable_finset_sum_macro Finset.univ fun l _ ↦ by
          obtain ⟨Cl, _, hbl⟩ := guoBasis_abs_le_qM d l
          have hCζ_nn : 0 ≤ Cζ :=
            nonneg_of_mul_nonneg_left ((abs_nonneg (guoBasis d j 0)).trans (hζ_bd 0)) (qM_pos 0)
          have hCl_nn : 0 ≤ Cl :=
            nonneg_of_mul_nonneg_left ((abs_nonneg (guoBasis d l 0)).trans (hbl 0)) (qM_pos 0)
          have hbase : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
              (2 * Cl * Cζ) * ((1 + ‖w‖ ^ 2) * qM d w)) volume := by
            simpa only [Real.rpow_one] using
              (integrable_rpow_norm_qM d 1).const_mul (2 * Cl * Cζ)
          have hm : AEStronglyMeasurable (fun w ↦
              w k * guoBasis d l w * guoBasis d j w) volume :=
            (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).aestronglyMeasurable.mul
              (measurable_guoBasis d l).aestronglyMeasurable).mul hζ_m)
          refine (hbase.mono' hm (.of_forall fun w ↦ ?_)).const_mul _
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have hwk : |w k| ≤ 2 * (1 + ‖w‖ ^ 2) := by
            have h1 : |w k| ≤ ‖w‖ := PiLp.norm_apply_le w k
            nlinarith [sq_nonneg (‖w‖ - 1)]
          have hq2 : qM d w * qM d w ≤ 1 * qM d w :=
            mul_le_mul_of_nonneg_right (qM_le_one w) (qM_pos w).le
          calc |w k| * |guoBasis d l w| * |guoBasis d j w|
              ≤ (2 * (1 + ‖w‖ ^ 2)) * (Cl * qM d w) * (Cζ * qM d w) :=
                mul_le_mul (mul_le_mul hwk (hbl w) (abs_nonneg _) (by positivity))
                  (hζ_bd w) (abs_nonneg _)
                  (mul_nonneg (by positivity) (mul_nonneg hCl_nn (qM_pos w).le))
            _ = (2 * Cl * Cζ) * ((1 + ‖w‖ ^ 2) * (qM d w * qM d w)) := by ring
            _ ≤ (2 * Cl * Cζ) * ((1 + ‖w‖ ^ 2) * (1 * qM d w)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq2 (by positivity))
                  (mul_nonneg (mul_nonneg (by positivity) hCl_nn) hCζ_nn)
            _ = (2 * Cl * Cζ) * ((1 + ‖w‖ ^ 2) * qM d w) := by ring
      have hint_R : Integrable (fun w ↦ w k *
            (phasePartialDeriv (α + Pi.single k 1) 0 H x w -
              guoMacroProj d (phasePartialDeriv (α + Pi.single k 1) 0 H x) w) *
            guoBasis d j w) volume := by
        have heq : (fun w ↦ w k * (phasePartialDeriv (α + Pi.single k 1) 0 H x w -
              guoMacroProj d (phasePartialDeriv (α + Pi.single k 1) 0 H x) w) *
              guoBasis d j w) =
            fun w ↦ w k * torusDeriv k Hα x w * guoBasis d j w -
              w k * guoMacroProj d (torusDeriv k Hα x) w * guoBasis d j w := by
          ext w; rw [htd_eq]; ring
        rw [heq]
        exact hint_Hk.sub hint_P
      have hadd : (fun w ↦ w k * torusDeriv k Hα x w * guoBasis d j w) =
          fun w ↦ w k * guoMacroProj d (torusDeriv k Hα x) w * guoBasis d j w +
            w k * (phasePartialDeriv (α + Pi.single k 1) 0 H x w -
              guoMacroProj d (phasePartialDeriv (α + Pi.single k 1) 0 H x) w) *
            guoBasis d j w := by
        ext w; rw [htd_eq]; ring
      rw [hadd, integral_add hint_P hint_R]
    dsimp only [F1, F2, Hα]
    rw [hsplit_T]
    simp only [mul_neg, mul_add, Finset.mul_sum]
    ring
  rw [integral_congr_ae h_eq_split, integral_sub hF1_int hF2_int]
  have hF1_eq : (∫ x, F1 x) = -(∫ x, u x * ∑ k : Fin d,
      ∫ w, w k * guoMacroProj d (torusDeriv k Hα x) w * guoBasis d j w) := by
    dsimp only [F1]; exact integral_neg _
  have hF2_eq : (∫ x, F2 x) = ∑ k : Fin d, ∫ x, u x * ∫ w, w k *
      (phasePartialDeriv (α + Pi.single k 1) 0 H x w -
        guoMacroProj d (phasePartialDeriv (α + Pi.single k 1) 0 H x) w) * guoBasis d j w := by
    dsimp only [F2]
    exact integral_finset_sum_macro Finset.univ fun k _ ↦ (hR_info k).1
  rw [hF1_eq, hF2_eq]
  have hcancel : (-(∫ x, u x * ∑ k : Fin d,
          ∫ w, w k * guoMacroProj d (torusDeriv k Hα x) w * guoBasis d j w) -
        ∑ k : Fin d, ∫ x, u x * ∫ w, w k *
          (phasePartialDeriv (α + Pi.single k 1) 0 H x w -
            guoMacroProj d (phasePartialDeriv (α + Pi.single k 1) 0 H x) w) *
          guoBasis d j w) +
      (∫ x, u x * ∑ k : Fin d,
        ∫ w, w k * guoMacroProj d (torusDeriv k Hα x) w * guoBasis d j w) =
      -(∑ k : Fin d, ∫ x, u x * ∫ w, w k *
        (phasePartialDeriv (α + Pi.single k 1) 0 H x w -
          guoMacroProj d (phasePartialDeriv (α + Pi.single k 1) 0 H x) w) *
        guoBasis d j w) := by dsimp only [Hα]; ring
  dsimp only [Hα] at hcancel ⊢
  rw [hcancel, abs_neg]
  calc |∑ k : Fin d, ∫ x, u x * ∫ w, w k *
          (phasePartialDeriv (α + Pi.single k 1) 0 H x w -
            guoMacroProj d (phasePartialDeriv (α + Pi.single k 1) 0 H x) w) *
          guoBasis d j w|
      ≤ ∑ k : Fin d, |∫ x, u x * ∫ w, w k *
          (phasePartialDeriv (α + Pi.single k 1) 0 H x w -
            guoMacroProj d (phasePartialDeriv (α + Pi.single k 1) 0 H x) w) *
          guoBasis d j w| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin d, Real.sqrt (K_t k) * Real.sqrt (∫ x, (u x) ^ 2) *
          Real.sqrt (phaseZeroDissSq d γ b m H) :=
        Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ (hR_info k).2
    _ = K * Real.sqrt (∫ x, (u x) ^ 2) * Real.sqrt (phaseZeroDissSq d γ b m H) := by
        dsimp only [K]; simp only [← Finset.sum_mul]

end MacroCrossAHelpers

section MacroCrossADiff

lemma hasDerivWithinAt_macroCrossA_single {d m : ℕ} (hd : 2 ≤ d) (hm1 : 1 ≤ m)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (α : Fin d → ℕ) (hα : ∑ k, α k ≤ m - 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable θ →
        ∀ {Mθ : ℝ}, (∀ w, |θ w| ≤ Mθ) →
        (∀ w₁ w₂ : EuclideanSpace ℝ (Fin d),
          ‖w₁‖ = ‖w₂‖ → θ w₁ = θ w₂) →
        ∀ {T : ℝ} {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          IsGuoApproxPdeSolOn d γ b θ T h →
          ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) T →
            ∃ Da : ℝ, HasDerivWithinAt (fun s ↦ macroCrossA d α (h s)) Da
                (Set.Icc (0 : ℝ) T) t ∧
              Da ≤ -(1 / 2 : ℝ) * (∑ i : Fin d, ∫ x : UnitAddTorus (Fin d),
                  (torusOnlyDeriv i (macroA d (phasePartialDeriv α 0 (h t))) x) ^ 2) +
                (1 / 2 : ℝ) * (∑ i : Fin d, ∫ x : UnitAddTorus (Fin d),
                  (torusOnlyDeriv i (macroC d (phasePartialDeriv α 0 (h t))) x) ^ 2) +
                (d : ℝ) * (∑ i : Fin d, ∑ j : Fin d, ∫ x : UnitAddTorus (Fin d),
                  (torusOnlyDeriv i (macroB d (phasePartialDeriv α 0 (h t)) j) x) ^ 2) +
                K * (Real.sqrt (macroGradSq d (phasePartialDeriv α 0 (h t))) +
                    Real.sqrt (phaseZeroDissSq d γ b m (h t))) *
                  Real.sqrt (phaseZeroDissSq d γ b m (h t)) := by
  have hord_succ : ∑ k, α k + 1 ≤ m := by omega
  choose K_s hKs_nn hKs using fun i : Fin d ↦
    integral_macroPairing_guoPdeRhs_guoBasis_split hd hγ₀ hγ₁ hb α hord_succ
      ⟨i.1 + 1, by omega⟩
  let K : ℝ := ∑ i : Fin d, K_s i
  have hK_nn : 0 ≤ K := Finset.sum_nonneg fun i _ ↦ hKs_nn i
  refine ⟨K, hK_nn, fun {θ} hθ_m {Mθ} hθ_bd hθ_rad {T h} hs {t} ht ↦ ?_⟩
  have hfun_eq : (fun s ↦ macroCrossA d α (h s)) = fun s ↦
      ∑ i : Fin d, ∫ x : UnitAddTorus (Fin d),
        macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 (h s))
            (guoBasis d 0) x *
          macroPairing d (phasePartialDeriv α 0 (h s)) (dualZetaA d i) x :=
    funext fun s ↦ macroCrossA_def d α (h s)
  rw [hfun_eq]
  obtain ⟨_, _, hbd_0⟩ := guoBasis_abs_le_qM d 0
  have h0_m : AEStronglyMeasurable (guoBasis d 0) volume :=
    (measurable_guoBasis d 0).aestronglyMeasurable
  have hpair_deriv : ∀ i : Fin d,
      HasDerivWithinAt
        (fun s ↦ ∫ x : UnitAddTorus (Fin d),
          macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 (h s))
              (guoBasis d 0) x *
            macroPairing d (phasePartialDeriv α 0 (h s)) (dualZetaA d i) x)
        ((∫ x : UnitAddTorus (Fin d),
            macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0
                (guoPdeRhs d γ b θ (h t))) (guoBasis d 0) x *
              macroPairing d (phasePartialDeriv α 0 (h t)) (dualZetaA d i) x) +
          ∫ x : UnitAddTorus (Fin d),
            macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 (h t))
                (guoBasis d 0) x *
              macroPairing d (phasePartialDeriv α 0 (guoPdeRhs d γ b θ (h t)))
                (dualZetaA d i) x)
        (Set.Icc (0 : ℝ) T) t := fun i ↦
    hasDerivWithinAt_integral_macroPairing_mul hd hγ₀ hγ₁ hb hθ_m hθ_bd hs
      h0_m hbd_0 (measurable_dualZetaA d i).aestronglyMeasurable
      (dualZetaA_abs_le_qM d i).choose_spec.2 (α + Pi.single i 1) 0 α 0 ht
  refine ⟨_, hasDerivWithinAt_finset_sum_diff _ (fun i _ ↦ hpair_deriv i), ?_⟩
  have hh_sm := hs.smooth t ht
  have hh_fin := hs.enorm_fin t ht
  have hh_nu : HasPhaseNuNorm d γ b m (h t) := hs.hasPhaseNuNorm hd hγ₀ hγ₁ hb ht m
  let Hα := phasePartialDeriv α 0 (h t)
  have hbdd_sm3 := hs.hasPhaseBoundedDerivs ht (∑ k, α k + 3)
  have hbdd_sm2 : HasPhaseBoundedDerivs d (∑ k, α k + 2) (h t) :=
    hbdd_sm3.of_le (by omega)
  have hHα_ord2 : 2 + (∑ k, α k + ∑ k, (0 : Fin d → ℕ) k) + 1 ≤ ∑ k, α k + 3 := by
    simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero]; omega
  have hHα_bdd2 : HasPhaseBoundedDerivs d 2 Hα :=
    (hbdd_sm3.of_le hHα_ord2).phasePartialDeriv_bdd α 0
  have hHα_bdd1 : HasPhaseBoundedDerivs d 1 Hα := hHα_bdd2.of_le (by norm_num)
  have hdz_eq : ∀ i : Fin d, dualZetaA d i = guoBasis d ⟨i.1 + 1, by omega⟩ := fun i ↦
    funext fun w ↦ by rw [dualZetaA_eq, guoBasis_coord]
  have hI1_eq : ∀ i : Fin d,
      (∫ x : UnitAddTorus (Fin d),
        macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0
            (guoPdeRhs d γ b θ (h t))) (guoBasis d 0) x *
          macroPairing d Hα (dualZetaA d i) x) =
      ∑ k : Fin d, ∫ x : UnitAddTorus (Fin d),
        torusOnlyDeriv k (macroB d Hα k) x * torusOnlyDeriv i (macroB d Hα i) x := by
    intro i
    have hHi_ord_m : ∑ k, (α + Pi.single i 1 : Fin d → ℕ) k ≤ m := by
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
        ↓reduceIte]
      omega
    have hae_i := macroPairing_phasePartialDeriv_torus_guoPdeRhs_guoBasis_ae hd hγ₀ hγ₁ hb
      hθ_m hθ_bd hθ_rad (α + Pi.single i 1) hh_sm hh_fin
      (hasPhaseNuNorm_of_le hHi_ord_m hh_nu) 0
    have hBi_c2 : ∀ x₀ : UnitAddTorus (Fin d), ContDiff ℝ (2 : ℕ)
        (fun u : EuclideanSpace ℝ (Fin d) ↦ macroB d Hα i (x₀ + toUnitAddTorus u)) := by
      obtain ⟨Ci, _, hbi⟩ := guoBasis_abs_le_qM d ⟨i.1 + 1, by omega⟩
      exact macroPairing_contDiff_two hHα_bdd2
        (measurable_guoBasis d ⟨i.1 + 1, by omega⟩).aestronglyMeasurable
        (integrable_abs_of_le_qM
          (measurable_guoBasis d ⟨i.1 + 1, by omega⟩).aestronglyMeasurable hbi)
    have hBi_c1 : ∀ x₀ : UnitAddTorus (Fin d), ContDiff ℝ 1
        (fun u : EuclideanSpace ℝ (Fin d) ↦ macroB d Hα i (x₀ + toUnitAddTorus u)) :=
      fun x₀ ↦ (hBi_c2 x₀).of_le (by norm_num)
    have hterm_eq : ∀ k : Fin d, ∀ x : UnitAddTorus (Fin d),
        (∫ w, w k * torusDeriv k (phasePartialDeriv (α + Pi.single i 1) 0 (h t)) x w *
            guoBasis d 0 w) =
          torusOnlyDeriv i (torusOnlyDeriv k (macroB d Hα k)) x := fun k x ↦ by
      have hw_eq : (fun w ↦ w k *
            torusDeriv k (phasePartialDeriv (α + Pi.single i 1) 0 (h t)) x w * guoBasis d 0 w) =
          fun w ↦ torusDeriv k (phasePartialDeriv (α + Pi.single i 1) 0 (h t)) x w *
            guoBasis d ⟨k.1 + 1, by omega⟩ w := funext fun w ↦ by
        rw [guoBasis_zero, guoBasis_coord]; ring
      have htd_k : torusDeriv k (phasePartialDeriv (α + Pi.single i 1) 0 (h t)) =
          phasePartialDeriv ((α + Pi.single i 1) + Pi.single k 1) 0 (h t) :=
        (phasePartialDeriv_add_single_left (α + Pi.single i 1) 0 k (hh_sm.of_infty)).symm
      obtain ⟨Ck, _, hbk⟩ := guoBasis_abs_le_qM d ⟨k.1 + 1, by omega⟩
      have hk_m : AEStronglyMeasurable (guoBasis d ⟨k.1 + 1, by omega⟩) volume :=
        (measurable_guoBasis d ⟨k.1 + 1, by omega⟩).aestronglyMeasurable
      have hord_i : HasPhaseBoundedDerivs d (∑ r, (α + Pi.single i 1 : Fin d → ℕ) r + 2)
          (h t) := by
        refine hbdd_sm3.of_le ?_
        simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
          ↓reduceIte]
        omega
      have hstep1 : macroPairing d
            (phasePartialDeriv ((α + Pi.single i 1) + Pi.single k 1) 0 (h t))
            (guoBasis d ⟨k.1 + 1, by omega⟩) x =
          torusOnlyDeriv k (macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 (h t))
            (guoBasis d ⟨k.1 + 1, by omega⟩)) x :=
        macroPairing_add_single_eq_torusOnlyDeriv hord_i hk_m hbk k x
      have hstep2 : macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 (h t))
            (guoBasis d ⟨k.1 + 1, by omega⟩) =
          torusOnlyDeriv i (macroB d Hα k) := funext fun y ↦
        macroPairing_add_single_eq_torusOnlyDeriv hbdd_sm2 hk_m hbk i y
      have hBk_c2 : ∀ x₀ : UnitAddTorus (Fin d), ContDiff ℝ (2 : ℕ)
          (fun u : EuclideanSpace ℝ (Fin d) ↦ macroB d Hα k (x₀ + toUnitAddTorus u)) :=
        macroPairing_contDiff_two hHα_bdd2 hk_m (integrable_abs_of_le_qM hk_m hbk)
      have hcomm : torusOnlyDeriv k (torusOnlyDeriv i (macroB d Hα k)) =
          torusOnlyDeriv i (torusOnlyDeriv k (macroB d Hα k)) :=
        torusOnlyDeriv_comm hBk_c2 k i
      rw [hw_eq]
      change macroPairing d (torusDeriv k (phasePartialDeriv (α + Pi.single i 1) 0 (h t)))
          (guoBasis d ⟨k.1 + 1, by omega⟩) x = _
      rw [htd_k, hstep1, hstep2, hcomm]
    have hae_integrand : (fun x : UnitAddTorus (Fin d) ↦
          macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0
              (guoPdeRhs d γ b θ (h t))) (guoBasis d 0) x *
            macroPairing d Hα (dualZetaA d i) x) =ᵐ[volume]
        fun x ↦ ∑ k : Fin d,
          -(torusOnlyDeriv i (torusOnlyDeriv k (macroB d Hα k)) x * macroB d Hα i x) := by
      filter_upwards [hae_i] with x hx
      rw [hx, hdz_eq i]
      have hsum_k : (∑ k : Fin d, ∫ w,
            w k * torusDeriv k (phasePartialDeriv (α + Pi.single i 1) 0 (h t)) x w *
              guoBasis d 0 w) =
          ∑ k : Fin d, torusOnlyDeriv i (torusOnlyDeriv k (macroB d Hα k)) x :=
        Finset.sum_congr rfl fun k _ ↦ hterm_eq k x
      rw [hsum_k]
      change -(∑ k : Fin d, torusOnlyDeriv i (torusOnlyDeriv k (macroB d Hα k)) x) *
          macroB d Hα i x = _
      rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    have hint_ibp : ∀ k : Fin d, Integrable (fun x : UnitAddTorus (Fin d) ↦
        -(torusOnlyDeriv i (torusOnlyDeriv k (macroB d Hα k)) x * macroB d Hα i x)) volume := by
      intro k
      obtain ⟨Ck, _, hbk⟩ := guoBasis_abs_le_qM d ⟨k.1 + 1, by omega⟩
      have hk_m : AEStronglyMeasurable (guoBasis d ⟨k.1 + 1, by omega⟩) volume :=
        (measurable_guoBasis d ⟨k.1 + 1, by omega⟩).aestronglyMeasurable
      have hBk_c2 := macroPairing_contDiff_two hHα_bdd2 hk_m (integrable_abs_of_le_qM hk_m hbk)
      have hBk_1 := torusOnlyDeriv_smooth hBk_c2 k
      have hBk_2 := torusOnlyDeriv_smooth hBk_1 i
      have hc1 : Continuous (torusOnlyDeriv i (torusOnlyDeriv k (macroB d Hα k))) :=
        continuous_of_torus hBk_2
      have hc2 : Continuous (macroB d Hα i) := continuous_of_torus fun x₀ ↦
        (hBi_c1 x₀).of_le (by norm_num)
      exact ((hc1.mul hc2).neg).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_congr_ae hae_integrand,
      integral_finset_sum_macro Finset.univ fun k _ ↦ hint_ibp k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    obtain ⟨Ck, _, hbk⟩ := guoBasis_abs_le_qM d ⟨k.1 + 1, by omega⟩
    have hk_m : AEStronglyMeasurable (guoBasis d ⟨k.1 + 1, by omega⟩) volume :=
      (measurable_guoBasis d ⟨k.1 + 1, by omega⟩).aestronglyMeasurable
    have hBk_c2 : ∀ x₀ : UnitAddTorus (Fin d), ContDiff ℝ (2 : ℕ)
        (fun u : EuclideanSpace ℝ (Fin d) ↦ macroB d Hα k (x₀ + toUnitAddTorus u)) :=
      macroPairing_contDiff_two hHα_bdd2 hk_m (integrable_abs_of_le_qM hk_m hbk)
    have hBk_1 := torusOnlyDeriv_smooth hBk_c2 k
    rw [integral_neg, integral_torusOnlyDeriv_mul_eq_neg hBk_1 hBi_c1 i, neg_neg]
  have hI1_sum_bd : (∑ i : Fin d, ∫ x : UnitAddTorus (Fin d),
        macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0
            (guoPdeRhs d γ b θ (h t))) (guoBasis d 0) x *
          macroPairing d Hα (dualZetaA d i) x) ≤
      (d : ℝ) * (∑ i : Fin d, ∑ j : Fin d, ∫ x : UnitAddTorus (Fin d),
        (torusOnlyDeriv i (macroB d Hα j) x) ^ 2) := by
    have h1 : (∑ i : Fin d, ∫ x : UnitAddTorus (Fin d),
          macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0
              (guoPdeRhs d γ b θ (h t))) (guoBasis d 0) x *
            macroPairing d Hα (dualZetaA d i) x) =
        ∫ x : UnitAddTorus (Fin d),
          (∑ k : Fin d, torusOnlyDeriv k (macroB d Hα k) x) ^ 2 := by
      simp_rw [hI1_eq]
      have h_int_swap : ∀ i : Fin d,
          (∑ k : Fin d, ∫ x : UnitAddTorus (Fin d),
            torusOnlyDeriv k (macroB d Hα k) x * torusOnlyDeriv i (macroB d Hα i) x) =
          ∫ x : UnitAddTorus (Fin d), ∑ k : Fin d,
            torusOnlyDeriv k (macroB d Hα k) x * torusOnlyDeriv i (macroB d Hα i) x := fun i ↦
        (integral_finset_sum_macro Finset.univ fun k _ ↦
          integrable_macroCrossA_div_prod hHα_bdd2 k i).symm
      simp_rw [h_int_swap]
      rw [← integral_finset_sum_macro Finset.univ fun i _ ↦
        integrable_finset_sum_macro Finset.univ fun k _ ↦
          integrable_macroCrossA_div_prod hHα_bdd2 k i]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    have hdiv_sq_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
        (∑ k : Fin d, torusOnlyDeriv k (macroB d Hα k) x) ^ 2) volume := by
      have hc : Continuous (fun x : UnitAddTorus (Fin d) ↦
          ∑ k : Fin d, torusOnlyDeriv k (macroB d Hα k) x) :=
        continuous_finset_sum_diff Finset.univ fun k _ ↦ by
          obtain ⟨Ck, _, hbk⟩ := guoBasis_abs_le_qM d ⟨k.1 + 1, by omega⟩
          have hk_m : AEStronglyMeasurable (guoBasis d ⟨k.1 + 1, by omega⟩) volume :=
            (measurable_guoBasis d ⟨k.1 + 1, by omega⟩).aestronglyMeasurable
          have hBk_c2 := macroPairing_contDiff_two hHα_bdd2 hk_m (integrable_abs_of_le_qM hk_m hbk)
          exact continuous_of_torus fun x₀ ↦
            ((torusOnlyDeriv_smooth hBk_c2 k) x₀).of_le (by norm_num)
      exact (hc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hdiag_int : ∀ k : Fin d, Integrable (fun x : UnitAddTorus (Fin d) ↦
        (torusOnlyDeriv k (macroB d Hα k) x) ^ 2) volume := fun k ↦ by
      simpa only [sq] using integrable_macroCrossA_div_prod hHα_bdd2 k k
    have hpt_sq : ∀ x : UnitAddTorus (Fin d),
        (∑ k : Fin d, torusOnlyDeriv k (macroB d Hα k) x) ^ 2 ≤
        (d : ℝ) * ∑ k : Fin d, (torusOnlyDeriv k (macroB d Hα k) x) ^ 2 := fun x ↦ by
      simpa using sq_sum_le_card_mul_sum_sq_diff (Finset.univ : Finset (Fin d))
        fun k ↦ torusOnlyDeriv k (macroB d Hα k) x
    rw [h1]
    calc ∫ x : UnitAddTorus (Fin d), (∑ k : Fin d, torusOnlyDeriv k (macroB d Hα k) x) ^ 2
        ≤ ∫ x : UnitAddTorus (Fin d),
            (d : ℝ) * ∑ k : Fin d, (torusOnlyDeriv k (macroB d Hα k) x) ^ 2 :=
          integral_mono hdiv_sq_int
            ((integrable_finset_sum_macro Finset.univ fun k _ ↦ hdiag_int k).const_mul _)
            hpt_sq
      _ = (d : ℝ) * ∑ k : Fin d, ∫ x : UnitAddTorus (Fin d),
            (torusOnlyDeriv k (macroB d Hα k) x) ^ 2 := by
          rw [integral_const_mul,
            integral_finset_sum_macro Finset.univ fun k _ ↦ hdiag_int k]
      _ ≤ (d : ℝ) * (∑ i : Fin d, ∑ j : Fin d, ∫ x : UnitAddTorus (Fin d),
            (torusOnlyDeriv i (macroB d Hα j) x) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
          exact Finset.single_le_sum (f := fun j : Fin d ↦
              ∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv k (macroB d Hα j) x) ^ 2)
            (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ k)
  have hI2_bd : ∀ i : Fin d,
      (∫ x : UnitAddTorus (Fin d),
        macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 (h t)) (guoBasis d 0) x *
          macroPairing d (phasePartialDeriv α 0 (guoPdeRhs d γ b θ (h t)))
            (dualZetaA d i) x) ≤
      -(1 / 2 : ℝ) * (∫ x : UnitAddTorus (Fin d),
          (torusOnlyDeriv i (macroA d Hα) x) ^ 2) +
        (1 / 2 : ℝ) * (∫ x : UnitAddTorus (Fin d),
          (torusOnlyDeriv i (macroC d Hα) x) ^ 2) +
        K_s i * (Real.sqrt (macroGradSq d Hα) + Real.sqrt (phaseZeroDissSq d γ b m (h t))) *
          Real.sqrt (phaseZeroDissSq d γ b m (h t)) := by
    intro i
    let Hi := phasePartialDeriv (α + Pi.single i 1) 0 (h t)
    let u : UnitAddTorus (Fin d) → ℝ := macroPairing d Hi (guoBasis d 0)
    have hHi_ord : 0 + (∑ k, (α + Pi.single i 1 : Fin d → ℕ) k +
        ∑ k, (0 : Fin d → ℕ) k) + 1 ≤ ∑ k, α k + 2 := by
      simp only [Pi.add_apply, Pi.zero_apply, Finset.sum_const_zero, add_zero,
        Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte]
      omega
    have hHi_bdd0 : HasPhaseBoundedDerivs d 0 Hi :=
      (hbdd_sm2.of_le hHi_ord).phasePartialDeriv_bdd (α + Pi.single i 1) 0
    have hu_cont : Continuous u := continuous_macroCoord_diff hHi_bdd0 0
    have hu_eq : u = torusOnlyDeriv i (macroA d Hα) := funext fun x ↦
      macroPairing_add_single_eq_torusOnlyDeriv hbdd_sm2 h0_m hbd_0 i x
    have hu_sq_le_grad : (∫ x : UnitAddTorus (Fin d), (u x) ^ 2) ≤ macroGradSq d Hα := by
      rw [hu_eq, macroGradSq_eq_split hHα_bdd1]
      have h1 : (∫ x, (torusOnlyDeriv i (macroA d Hα) x) ^ 2) ≤
          ∑ r : Fin d, ∫ x, (torusOnlyDeriv r (macroA d Hα) x) ^ 2 :=
        Finset.single_le_sum (f := fun r : Fin d ↦
            ∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv r (macroA d Hα) x) ^ 2)
          (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have hb_nn : 0 ≤ ∑ r : Fin d, ∑ j : Fin d,
          ∫ x, (torusOnlyDeriv r (macroB d Hα j) x) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          integral_nonneg fun _ ↦ sq_nonneg _
      have hc_nn : 0 ≤ ∑ r : Fin d, ∫ x, (torusOnlyDeriv r (macroC d Hα) x) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      linarith
    have hsplit := hKs i hθ_m hθ_bd hθ_rad hh_sm hh_fin hh_nu hu_cont
    rw [← hdz_eq i] at hsplit
    have hsplit_val : (∫ x : UnitAddTorus (Fin d), u x * ∑ k : Fin d,
          ∫ w, w k * guoMacroProj d (torusDeriv k Hα x) w * dualZetaA d i w) =
        ∫ x : UnitAddTorus (Fin d),
          torusOnlyDeriv i (macroA d Hα) x *
            (torusOnlyDeriv i (macroA d Hα) x +
              Real.sqrt (2 / (d : ℝ)) * torusOnlyDeriv i (macroC d Hα) x) := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [sum_macroPairing_coord_guoMacroProj_dualZetaA hd hHα_bdd1 i x, ← hu_eq]
    rw [hsplit_val] at hsplit
    have hci_cont : Continuous (torusOnlyDeriv i (macroC d Hα)) := by
      obtain ⟨Cc, _, hbc⟩ := guoBasis_abs_le_qM d ⟨d + 1, by omega⟩
      have hc_m : AEStronglyMeasurable (guoBasis d ⟨d + 1, by omega⟩) volume :=
        (measurable_guoBasis d ⟨d + 1, by omega⟩).aestronglyMeasurable
      have hC_c2 := macroPairing_contDiff_two hHα_bdd2 hc_m (integrable_abs_of_le_qM hc_m hbc)
      exact continuous_of_torus fun x₀ ↦
        ((torusOnlyDeriv_smooth hC_c2 i) x₀).of_le (by norm_num)
    have hai_cont : Continuous (torusOnlyDeriv i (macroA d Hα)) := by rw [← hu_eq]; exact hu_cont
    have hlhs_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
        -(torusOnlyDeriv i (macroA d Hα) x *
          (torusOnlyDeriv i (macroA d Hα) x +
            Real.sqrt (2 / (d : ℝ)) * torusOnlyDeriv i (macroC d Hα) x))) volume :=
      ((hai_cont.mul (hai_cont.add (continuous_const.mul hci_cont))).neg
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hrhs_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
        -(1 / 2 : ℝ) * (torusOnlyDeriv i (macroA d Hα) x) ^ 2 +
          (1 / 2 : ℝ) * (torusOnlyDeriv i (macroC d Hα) x) ^ 2) volume :=
      ((continuous_const.mul (hai_cont.pow 2)).add
        (continuous_const.mul (hci_cont.pow 2))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hai_sq_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
        (torusOnlyDeriv i (macroA d Hα) x) ^ 2) volume :=
      (hai_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hci_sq_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
        (torusOnlyDeriv i (macroC d Hα) x) ^ 2) volume :=
      (hci_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpt_main : ∀ x : UnitAddTorus (Fin d),
        -(torusOnlyDeriv i (macroA d Hα) x *
          (torusOnlyDeriv i (macroA d Hα) x +
            Real.sqrt (2 / (d : ℝ)) * torusOnlyDeriv i (macroC d Hα) x)) ≤
        -(1 / 2 : ℝ) * (torusOnlyDeriv i (macroA d Hα) x) ^ 2 +
          (1 / 2 : ℝ) * (torusOnlyDeriv i (macroC d Hα) x) ^ 2 := fun x ↦ by
      let ax := torusOnlyDeriv i (macroA d Hα) x
      let cx := torusOnlyDeriv i (macroC d Hα) x
      have hsqrt_sq : Real.sqrt (2 / (d : ℝ)) * Real.sqrt (2 / (d : ℝ)) = 2 / (d : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have h2d_le : 2 / (d : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hd2
      have h0 : 0 ≤ (1 / 2 : ℝ) * (ax + Real.sqrt (2 / (d : ℝ)) * cx) ^ 2 := by positivity
      have h1 : (Real.sqrt (2 / (d : ℝ)) * cx) ^ 2 = (2 / (d : ℝ)) * cx ^ 2 := by
        calc (Real.sqrt (2 / (d : ℝ)) * cx) ^ 2
            = (Real.sqrt (2 / (d : ℝ)) * Real.sqrt (2 / (d : ℝ))) * cx ^ 2 := by ring
          _ = (2 / (d : ℝ)) * cx ^ 2 := by rw [hsqrt_sq]
      have h2 : (2 / (d : ℝ)) * cx ^ 2 ≤ 1 * cx ^ 2 :=
        mul_le_mul_of_nonneg_right h2d_le (sq_nonneg _)
      change -(ax * (ax + Real.sqrt (2 / (d : ℝ)) * cx)) ≤ -(1 / 2 : ℝ) * ax ^ 2 +
        (1 / 2 : ℝ) * cx ^ 2
      nlinarith
    have hint_main : -(∫ x : UnitAddTorus (Fin d),
          torusOnlyDeriv i (macroA d Hα) x *
            (torusOnlyDeriv i (macroA d Hα) x +
              Real.sqrt (2 / (d : ℝ)) * torusOnlyDeriv i (macroC d Hα) x)) ≤
        -(1 / 2 : ℝ) * (∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv i (macroA d Hα) x) ^ 2) +
          (1 / 2 : ℝ) *
            (∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv i (macroC d Hα) x) ^ 2) := by
      have hm := integral_mono hlhs_int hrhs_int hpt_main
      rw [integral_neg, integral_add (hai_sq_int.const_mul _) (hci_sq_int.const_mul _),
        integral_const_mul, integral_const_mul] at hm
      exact hm
    have hsqrt_u : Real.sqrt (∫ x, (u x) ^ 2) ≤ Real.sqrt (macroGradSq d Hα) :=
      Real.sqrt_le_sqrt hu_sq_le_grad
    have hD_nn : 0 ≤ Real.sqrt (phaseZeroDissSq d γ b m (h t)) := Real.sqrt_nonneg _
    have hKs_step : K_s i * Real.sqrt (∫ x, (u x) ^ 2) *
          Real.sqrt (phaseZeroDissSq d γ b m (h t)) ≤
        K_s i * (Real.sqrt (macroGradSq d Hα) + Real.sqrt (phaseZeroDissSq d γ b m (h t))) *
          Real.sqrt (phaseZeroDissSq d γ b m (h t)) := by
      have hle_sum : Real.sqrt (∫ x, (u x) ^ 2) ≤
          Real.sqrt (macroGradSq d Hα) + Real.sqrt (phaseZeroDissSq d γ b m (h t)) :=
        hsqrt_u.trans (le_add_of_nonneg_right hD_nn)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hle_sum (hKs_nn i)) hD_nn
    have hup := (abs_le.mp hsplit).2
    dsimp only [u, Hi, Hα] at hup hKs_step hint_main ⊢
    linarith
  have hI2_sum_bd : (∑ i : Fin d, ∫ x : UnitAddTorus (Fin d),
        macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 (h t)) (guoBasis d 0) x *
          macroPairing d (phasePartialDeriv α 0 (guoPdeRhs d γ b θ (h t)))
            (dualZetaA d i) x) ≤
      -(1 / 2 : ℝ) * (∑ i : Fin d, ∫ x : UnitAddTorus (Fin d),
          (torusOnlyDeriv i (macroA d Hα) x) ^ 2) +
        (1 / 2 : ℝ) * (∑ i : Fin d, ∫ x : UnitAddTorus (Fin d),
          (torusOnlyDeriv i (macroC d Hα) x) ^ 2) +
        K * (Real.sqrt (macroGradSq d Hα) + Real.sqrt (phaseZeroDissSq d γ b m (h t))) *
          Real.sqrt (phaseZeroDissSq d γ b m (h t)) := by
    have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hI2_bd i
    refine hs.trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    dsimp only [K]
  rw [Finset.sum_add_distrib]
  dsimp only [Hα] at hI1_sum_bd hI2_sum_bd
  linarith

end MacroCrossADiff

end MeasureTheory
